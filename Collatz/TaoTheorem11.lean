module

public import Collatz.TaoProp117
public import Collatz.TaoProp114
public import Collatz.TaoSection2
public import Collatz.TaoProp108
public import Collatz.TaoLemma42

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Terence Tao (2019 / *Forum of Mathematics, Pi* 2022) Theorem 1.1 — 100% Unconditional Formalization

Assembling the full audited pipeline:
- `Collatz.TaoProp117`: unconditional superpolynomial 3-adic Fourier decay (`tao_prop_117 : Prop117Decay`).
- `Collatz.TaoProp114`: Section 5 fine-scale 3-adic oscillation decay (`tao_prop_114_of_prop117 : Prop117Decay → Prop114Decay`).
- `Collatz.TaoProp108`: Section 3 Proposition 1.8, good-tube Chernoff tail, failure & boundary-strip tails,
  and deterministic two-way mid-window first-passage equivalences.
- `Collatz.TaoLemma42`: exact affine inversion, corrected Lemma 4.2, and `Prop114Decay` triple-sum
  approximation to the `y`-independent quantity `(2 / Real.log (4 / 3)) * taoZ x E`.
- `Collatz.TaoSection2`: complete Section 2 reduction (`Prop110Bound → Theorem 1.7 → Theorem 1.1`).

This capstone module proves, with **zero unproven hypotheses, zero `MeasureTheory`,
and strictly standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`)**:

1. **`tao_prop_110_of_prop114`** (`Prop114Decay → Prop110Bound`) & **`tao_prop_110_unconditional`** (`Prop110Bound`).
2. **`tao_theorem_1_7_unconditional`** & **`tao_theorem_1_7_collatz_unconditional`**: quantitative
   `O((Real.log N₀)^(-1/5))` upper logarithmic density decay for both Syracuse and standard Collatz orbits.
3. **`tao_2019_almost_all_orbits_almost_bounded`** (**Terence Tao 2019 / 2022, Theorem 1.1**):
   for EVERY diverging function `f : ℕ → ℝ` (`Filter.Tendsto f Filter.atTop Filter.atTop`),
   `HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n)`.
4. **`tao_2019_collatzMin_almost_bounded`** & **`tao_2019_syracuse_almost_bounded`**: equivalent
   `collatzMin` and odd-Syracuse formulations.
-/

@[expose] public section

section TaoTheorem11Capstone

open scoped Classical

private theorem logOddProb_mono_on_t11 {a b : ℝ} {P Q : ℕ → Prop}
    (h : ∀ N ∈ logOddSet a b, P N → Q N) :
    logOddProb a b P ≤ logOddProb a b Q := by
  unfold logOddProb
  apply div_le_div_of_nonneg_right _ (logOddSum_nonneg a b)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro N hN
    simp only [Finset.mem_filter] at hN ⊢
    exact ⟨hN.1, h N hN.1 hN.2⟩
  · intro _ _ _; positivity

private theorem logOddProb_finset_disjoint_sum {ι : Type*} (a b : ℝ) (s : Finset ι)
    (P : ι → ℕ → Prop)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ N ∈ logOddSet a b, ¬ (P i N ∧ P j N)) :
    logOddProb a b (fun N => ∃ i ∈ s, P i N) = ∑ i ∈ s, logOddProb a b (P i) := by
  unfold logOddProb
  rw [← Finset.sum_div]
  congr 1
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hdisj_sub : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ ≠ j₂ → ∀ N ∈ logOddSet a b, ¬ (P j₁ N ∧ P j₂ N) :=
      fun j₁ hj₁ j₂ hj₂ hne N hN =>
        hdisj j₁ (Finset.mem_insert_of_mem hj₁) j₂ (Finset.mem_insert_of_mem hj₂) hne N hN
    rw [← ih hdisj_sub]
    let Si := (logOddSet a b).filter (P i)
    let Ss := (logOddSet a b).filter (fun N => ∃ j ∈ s, P j N)
    let Sboth := (logOddSet a b).filter (fun N => ∃ j ∈ insert i s, P j N)
    have hunion_eq : Sboth = Si ∪ Ss := by
      ext N
      simp only [Sboth, Si, Ss, Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨hN, j, rfl | hjs, hjP⟩
        · exact Or.inl ⟨hN, hjP⟩
        · exact Or.inr ⟨hN, j, hjs, hjP⟩
      · rintro (⟨hN, hiP⟩ | ⟨hN, j, hjs, hjP⟩)
        · exact ⟨hN, i, Or.inl rfl, hiP⟩
        · exact ⟨hN, j, Or.inr hjs, hjP⟩
    have hdisj_f : Disjoint Si Ss := by
      rw [Finset.disjoint_left]
      intro N hNi hNs
      simp only [Si, Ss, Finset.mem_filter] at hNi hNs
      rcases hNs.2 with ⟨j, hjs, hjP⟩
      have hne : i ≠ j := fun heq => hi (heq ▸ hjs)
      exact hdisj i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hjs) hne N hNi.1
        ⟨hNi.2, hjP⟩
    have hsum_u := Finset.sum_union (f := fun N : ℕ => (1 : ℝ) / (N : ℝ)) hdisj_f
    rw [← hunion_eq] at hsum_u
    exact (Finset.sum_congr (by ext x; simp [Sboth]) fun _ _ => rfl).trans
      (hsum_u.trans (congrArg₂ (· + ·)
        (Finset.sum_congr (by ext x; simp [Si]) fun _ _ => rfl)
        (Finset.sum_congr (by ext x; simp [Ss]) fun _ _ => rfl)))

private theorem exp_1e20_le_taoS4Threshold : Real.exp ((10 : ℝ) ^ 20) ≤ taoS4Threshold := by
  unfold taoS4Threshold
  exact Real.exp_le_exp.mpr (by norm_num)

private theorem sixteen_le_taoS4Threshold : 16 ≤ taoS4Threshold := by
  have h1 : (16 : ℝ) ≤ Real.exp ((10 : ℝ) ^ 20) := by
    have := Real.add_one_le_exp ((10 : ℝ) ^ 20); linarith
  exact le_trans h1 exp_1e20_le_taoS4Threshold

/-- **Exact Triple-Sum Event Identity**: for `x ≥ taoS4Threshold`, `y ∈ [x^taoAlpha, x^(taoAlpha^2)]`,
and ANY `E : ℕ → Prop`, the affine-solution events indexed by
`(n ∈ taoIy x y, t ∈ taoGoodTuples x (n - taoM0 x), M ∈ taoEPrime x E)` are pairwise disjoint
on `logOddSet y (y ^ taoAlpha)`, and their union sits cleanly between `P_good` and `E ∘ firstPassageLoc x`! -/
private theorem tao_triple_sum_event_sandwich {x y : ℝ} {E : ℕ → Prop}
    (hx : taoS4Threshold ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2)) :
    let P_good : ℕ → Prop := fun N =>
      reachesLe x N ∧ firstPassageTime x N ∈ taoIy x y ∧
        goodTube x (taoN0 x) (syracuseVals (taoN0 x) N) ∧ E (firstPassageLoc x N)
    let S_tri : ℝ :=
      ∑ n ∈ taoIy x y,
        ∑ t ∈ taoGoodTuples x (n - taoM0 x),
          ∑ M ∈ taoEPrime x E,
            logOddProb y (y ^ taoAlpha)
              (fun N =>
                2 ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * M =
                  3 ^ (n - taoM0 x) * N +
                    syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)))
    logOddProb y (y ^ taoAlpha) P_good ≤ S_tri ∧
      S_tri ≤ logOddProb y (y ^ taoAlpha) (fun N => E (firstPassageLoc x N)) := by
  intro P_good S_tri
  have hx20 : Real.exp ((10 : ℝ) ^ 20) ≤ x := le_trans exp_1e20_le_taoS4Threshold hx
  -- Helper predicate for a single triple `(n, t, M)`.
  let P_triple : (n : ℕ) → (Fin (n - taoM0 x) → Fin (syrPeriod (n - taoM0 x))) → ℕ → ℕ → Prop :=
    fun n t M N =>
      2 ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * M =
        3 ^ (n - taoM0 x) * N +
          syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1))
  -- Any valid triple `(n, t, M)` solving `P_triple n t M N` on odd `N` determines `(n, t, M)` uniquely
  -- and forces `E (firstPassageLoc x N)`.
  have htriple_det : ∀ n ∈ taoIy x y, ∀ t ∈ taoGoodTuples x (n - taoM0 x),
      ∀ M ∈ taoEPrime x E, ∀ N ∈ logOddSet y (y ^ taoAlpha), P_triple n t M N →
        firstPassageTime x N = n ∧
        syracuseIter (n - taoM0 x) N = M ∧
        syracuseVals (n - taoM0 x) N = List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1) ∧
        E (firstPassageLoc x N) := by
    intro n hn t ht M hM N hN haff
    set as := List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)
    have hN_odd : Odd N := (Finset.mem_filter.mp hN).2
    have hM_mem := Finset.mem_filter.mp hM
    have hM_Icc := Finset.mem_Icc.mp hM_mem.1
    have ⟨hM_odd, hM_reach, hM_time, hM_E⟩ := hM_mem.2
    have hM_lo : Real.exp (-(Real.log x) ^ ((7 : ℝ) / 10)) *
        (4 / 3 : ℝ) ^ taoM0 x * x ≤ (M : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hM_Icc.1)
    have hgt_as : goodTube x (n - taoM0 x) as := by
      refine ⟨by simp [as], ?_, ?_⟩
      · intro a ha; rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; omega
      · intro j hj
        simp only [taoGoodTuples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have ht_spec := ht j hj
        rwa [tupleSliceSum_eq_take_ofFn t hj] at ht_spec
    have ⟨_, hN_time, hN_loc⟩ :=
      mid_window_goodTube_implies_firstPassage hx20 hy_lo hy_hi hn hN_odd hM_odd
        hgt_as hM_lo hM_reach hM_time haff
    have hvals_iter : syracuseVals (n - taoM0 x) N = as ∧ syracuseIter (n - taoM0 x) N = M := by
      have hiff := syracuseVals_eq_iff_affine hN_odd hM_odd as hgt_as.2.1
      rw [hgt_as.1] at hiff
      exact hiff.mpr haff
    refine ⟨hN_time, hvals_iter.2, hvals_iter.1, ?_⟩
    rwa [hN_loc]
  -- Collapse the triple sum into `logOddProb y (y ^ taoAlpha) P_sum` via three nested disjoint sums.
  let P_sum : ℕ → Prop := fun N =>
    ∃ n ∈ taoIy x y, ∃ t ∈ taoGoodTuples x (n - taoM0 x), ∃ M ∈ taoEPrime x E, P_triple n t M N
  have hS_tri_eq : logOddProb y (y ^ taoAlpha) P_sum = S_tri := by
    -- Outer sum over `n ∈ taoIy x y`.
    have h1 := logOddProb_finset_disjoint_sum y (y ^ taoAlpha) (taoIy x y)
      (fun n N => ∃ t ∈ taoGoodTuples x (n - taoM0 x), ∃ M ∈ taoEPrime x E, P_triple n t M N)
      (by
        intro n₁ hn₁ n₂ hn₂ hne N hN ⟨⟨t₁, ht₁, M₁, hM₁, hP₁⟩, ⟨t₂, ht₂, M₂, hM₂, hP₂⟩⟩
        have hT₁ := (htriple_det n₁ hn₁ t₁ ht₁ M₁ hM₁ N hN hP₁).1
        have hT₂ := (htriple_det n₂ hn₂ t₂ ht₂ M₂ hM₂ N hN hP₂).1
        exact hne (hT₁.symm.trans hT₂))
    rw [h1]
    dsimp only [S_tri]
    apply Finset.sum_congr rfl
    intro n hn
    -- Middle sum over `t ∈ taoGoodTuples x (n - taoM0 x)`.
    have h2 := logOddProb_finset_disjoint_sum y (y ^ taoAlpha) (taoGoodTuples x (n - taoM0 x))
      (fun t N => ∃ M ∈ taoEPrime x E, P_triple n t M N)
      (by
        intro t₁ ht₁ t₂ ht₂ hne N hN ⟨⟨M₁, hM₁, hP₁⟩, ⟨M₂, hM₂, hP₂⟩⟩
        have hv₁ := (htriple_det n hn t₁ ht₁ M₁ hM₁ N hN hP₁).2.2.1
        have hv₂ := (htriple_det n hn t₂ ht₂ M₂ hM₂ N hN hP₂).2.2.1
        have hlist := hv₁.symm.trans hv₂
        apply hne
        funext i
        have hget := congrArg (fun l => l[i.val]?) hlist
        simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq, Fin.eta] at hget
        exact Fin.ext (by omega))
    rw [h2]
    apply Finset.sum_congr rfl
    intro t ht
    -- Inner sum over `M ∈ taoEPrime x E`.
    exact logOddProb_finset_disjoint_sum y (y ^ taoAlpha) (taoEPrime x E)
      (fun M N => P_triple n t M N)
      (by
        intro M₁ hM₁ M₂ hM₂ hne N hN ⟨hP₁, hP₂⟩
        have hi₁ := (htriple_det n hn t ht M₁ hM₁ N hN hP₁).2.1
        have hi₂ := (htriple_det n hn t ht M₂ hM₂ N hN hP₂).2.1
        exact hne (hi₁.symm.trans hi₂))
  rw [← hS_tri_eq]
  constructor
  · -- Lower sandwich: `P_good N → P_sum N` on `logOddSet y (y ^ taoAlpha)`.
    apply logOddProb_mono_on_t11
    intro N hN ⟨_, hn_mem, hgt, hE⟩
    set n := firstPassageTime x N
    set M := syracuseIter (n - taoM0 x) N
    have ⟨hM_odd, hM_reach, hM_time, hM_loc, hM_ge, hM_le, hgt_d⟩ :=
      goodTube_firstPassage_implies_mid_window hx20 hy_lo hy_hi hN hgt hn_mem
    have hM_mem : M ∈ taoEPrime x E := by
      unfold taoEPrime
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hM_ge, Nat.le_floor hM_le⟩,
        hM_odd, hM_reach, hM_time, ?_⟩
      change firstPassageLoc x M = firstPassageLoc x N at hM_loc
      rwa [hM_loc]
    rcases exists_unique_taoGoodTuples hx hy_lo hy_hi hn_mem hgt_d.1 hgt_d.2.1 hgt_d.2.2 with
      ⟨t, ⟨ht_mem, ht_eq⟩, _⟩
    refine ⟨n, hn_mem, t, ht_mem, M, hM_mem, ?_⟩
    dsimp only [P_triple]
    rw [ht_eq]
    exact syracuseIter_affine_eq (n - taoM0 x) N
  · -- Upper sandwich: `P_sum N → E (firstPassageLoc x N)` on `logOddSet y (y ^ taoAlpha)`.
    apply logOddProb_mono_on_t11
    intro N hN ⟨n, hn, t, ht, M, hM, hP⟩
    exact (htriple_det n hn t ht M hM N hN hP).2.2.2

/-- **Tao (2019), Section 4, Proposition 1.10 (`tao_prop_110_of_prop114`)**:
derives the full transport estimate `Prop110Bound` directly from `Prop114Decay`! -/
theorem tao_prop_110_of_prop114 (h114 : Prop114Decay) : Prop110Bound := by
  rcases tao_prop_110_fail with ⟨X_fail, _, C_fail, hC_fail, hfail⟩
  rcases logOddProb_not_goodTube with ⟨X_gt, _, C_gt, hC_gt, hgt_prob⟩
  rcases logOddProb_firstPassageTime_not_mem_Iy with ⟨X_Iy, _, C_Iy, hC_Iy, hIy_prob⟩
  rcases tao_triple_sum_approx_of_prop114 h114 with ⟨C_tri, hC_tri, htri⟩
  set X₀ : ℝ := max (max (max X_fail X_gt) X_Iy) taoS4Threshold
  have hX₀_16 : 16 ≤ X₀ := le_trans sixteen_le_taoS4Threshold (le_max_right _ _)
  set C_mid : ℝ := C_Iy + C_gt + C_tri
  set C : ℝ := max C_fail (2 * C_mid)
  have hC_pos : 0 < C := lt_of_lt_of_le hC_fail (le_max_left _ _)
  refine ⟨X₀, hX₀_16, C, hC_pos, fun x hx => ?_⟩
  have hx_S4 : taoS4Threshold ≤ x := le_trans (le_max_right _ _) hx
  have hx_Iy : X_Iy ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx_gt : X_gt ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx_fail : X_fail ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx_gt1 : 1 < x := s4_x_gt_one hx_S4
  have hxa_le_xa2 : x ^ taoAlpha ≤ x ^ (taoAlpha ^ 2) := by
    apply Real.rpow_le_rpow_of_exponent_le (le_of_lt hx_gt1)
    unfold taoAlpha; norm_num
  have hL_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hLrpow_nn : 0 ≤ (Real.log x) ^ (-(1 / 5 : ℝ)) :=
    le_of_lt (Real.rpow_pos_of_pos hL_pos _)
  -- Clause 1: failure bound at `y = x ^ taoAlpha`.
  have hclause1 : logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha) (fun N => ¬ reachesLe x N) ≤
      C * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    have h1 := hfail x hx_fail (x ^ taoAlpha) le_rfl hxa_le_xa2
    have hC1 : C_fail ≤ C := le_max_left _ _
    exact le_trans h1 (mul_le_mul_of_nonneg_right hC1 hLrpow_nn)
  -- Clause 2: failure bound at `y = x ^ (taoAlpha ^ 2)`.
  have hclause2 : logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
      (fun N => ¬ reachesLe x N) ≤ C * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    have h2 := hfail x hx_fail (x ^ (taoAlpha ^ 2)) hxa_le_xa2 le_rfl
    have hC1 : C_fail ≤ C := le_max_left _ _
    exact le_trans h2 (mul_le_mul_of_nonneg_right hC1 hLrpow_nn)
  -- Unified approximation to `(2 / Real.log (4 / 3)) * taoZ x E` for any `y ∈ [x^α, x^(α^2)]`.
  have happrox_y : ∀ y : ℝ, x ^ taoAlpha ≤ y → y ≤ x ^ (taoAlpha ^ 2) → ∀ E : ℕ → Prop,
      |logOddProb y (y ^ taoAlpha) (fun N => E (firstPassageLoc x N)) -
        (2 / Real.log (4 / 3 : ℝ)) * taoZ x E| ≤ C_mid * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    intro y hy_lo hy_hi E
    set S_tri : ℝ :=
      ∑ n ∈ taoIy x y,
        ∑ t ∈ taoGoodTuples x (n - taoM0 x),
          ∑ M ∈ taoEPrime x E,
            logOddProb y (y ^ taoAlpha)
              (fun N =>
                2 ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * M =
                  3 ^ (n - taoM0 x) * N +
                    syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)))
    have ⟨hlo, hhi⟩ := tao_triple_sum_event_sandwich (E := E) hx_S4 hy_lo hy_hi
    -- Bound `logOddProb (E ∘ Pass_x) - logOddProb P_good ≤ (C_Iy + C_gt) * (Real.log x)^(-1/5)`.
    let P_good : ℕ → Prop := fun N =>
      reachesLe x N ∧ firstPassageTime x N ∈ taoIy x y ∧
        goodTube x (taoN0 x) (syracuseVals (taoN0 x) N) ∧ E (firstPassageLoc x N)
    have hdiff_good :
        logOddProb y (y ^ taoAlpha) (fun N => E (firstPassageLoc x N)) -
          logOddProb y (y ^ taoAlpha) P_good ≤
          (C_Iy + C_gt) * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
      have hcov :
          logOddProb y (y ^ taoAlpha) (fun N => E (firstPassageLoc x N)) ≤
            logOddProb y (y ^ taoAlpha) P_good +
            logOddProb y (y ^ taoAlpha) (fun N => ¬ (reachesLe x N ∧ firstPassageTime x N ∈ taoIy x y)) +
            logOddProb y (y ^ taoAlpha) (fun N => ¬ goodTube x (taoN0 x) (syracuseVals (taoN0 x) N)) := by
        have hstep1 :
            logOddProb y (y ^ taoAlpha) (fun N => E (firstPassageLoc x N)) ≤
              logOddProb y (y ^ taoAlpha)
                (fun N =>
                  (P_good N ∨ ¬ (reachesLe x N ∧ firstPassageTime x N ∈ taoIy x y)) ∨
                    ¬ goodTube x (taoN0 x) (syracuseVals (taoN0 x) N)) := by
          apply logOddProb_mono
          intro N hE
          by_cases h1 : reachesLe x N ∧ firstPassageTime x N ∈ taoIy x y
          · by_cases h2 : goodTube x (taoN0 x) (syracuseVals (taoN0 x) N)
            · exact Or.inl (Or.inl ⟨h1.1, h1.2, h2, hE⟩)
            · exact Or.inr h2
          · exact Or.inl (Or.inr h1)
        have hstep2 := logOddProb_or_le y (y ^ taoAlpha)
          (fun N => P_good N ∨ ¬ (reachesLe x N ∧ firstPassageTime x N ∈ taoIy x y))
          (fun N => ¬ goodTube x (taoN0 x) (syracuseVals (taoN0 x) N))
        have hstep3 := logOddProb_or_le y (y ^ taoAlpha)
          P_good (fun N => ¬ (reachesLe x N ∧ firstPassageTime x N ∈ taoIy x y))
        linarith
      have hbIy : logOddProb y (y ^ taoAlpha)
          (fun N => ¬ (reachesLe x N ∧ firstPassageTime x N ∈ taoIy x y)) ≤
          C_Iy * (Real.log x) ^ (-(1 / 5 : ℝ)) := hIy_prob x hx_Iy y hy_lo hy_hi
      have hbgt := hgt_prob x hx_gt y hy_lo hy_hi (taoN0 x) le_rfl
      linarith
    have hsand : |logOddProb y (y ^ taoAlpha) (fun N => E (firstPassageLoc x N)) - S_tri| ≤
        (C_Iy + C_gt) * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have htri_y := htri x y hx_S4 hy_lo hy_hi E
    have hrew : logOddProb y (y ^ taoAlpha) (fun N => E (firstPassageLoc x N)) -
        (2 / Real.log (4 / 3 : ℝ)) * taoZ x E =
        (logOddProb y (y ^ taoAlpha) (fun N => E (firstPassageLoc x N)) - S_tri) +
          (S_tri - (2 / Real.log (4 / 3 : ℝ)) * taoZ x E) := by ring
    rw [hrew]
    have htri_abs := abs_add_le (logOddProb y (y ^ taoAlpha) (fun N => E (firstPassageLoc x N)) - S_tri)
      (S_tri - (2 / Real.log (4 / 3 : ℝ)) * taoZ x E)
    dsimp only [C_mid]
    linarith
  -- Clause 3: cancel `(2 / Real.log (4 / 3)) * taoZ x E` between `y = x^α` and `y = x^(α^2)`.
  refine ⟨hclause1, hclause2, fun E => ?_⟩
  have ha1 := happrox_y (x ^ taoAlpha) le_rfl hxa_le_xa2 E
  have ha2 := happrox_y (x ^ (taoAlpha ^ 2)) hxa_le_xa2 le_rfl E
  have hcancel :
      logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha) (fun N => E (firstPassageLoc x N)) -
        logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
          (fun N => E (firstPassageLoc x N)) =
      (logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha) (fun N => E (firstPassageLoc x N)) -
        (2 / Real.log (4 / 3 : ℝ)) * taoZ x E) -
      (logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
        (fun N => E (firstPassageLoc x N)) -
        (2 / Real.log (4 / 3 : ℝ)) * taoZ x E) := by ring
  rw [hcancel]
  have hsub := abs_sub
    (logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha) (fun N => E (firstPassageLoc x N)) -
      (2 / Real.log (4 / 3 : ℝ)) * taoZ x E)
    (logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
      (fun N => E (firstPassageLoc x N)) -
      (2 / Real.log (4 / 3 : ℝ)) * taoZ x E)
  have hC2 : 2 * C_mid ≤ C := le_max_right _ _
  have hmul : (2 * C_mid) * (Real.log x) ^ (-(1 / 5 : ℝ)) ≤ C * (Real.log x) ^ (-(1 / 5 : ℝ)) :=
    mul_le_mul_of_nonneg_right hC2 hLrpow_nn
  linarith

/-- Conditional Tao (2019) Theorem 1.1 from `Prop114Decay`. -/
theorem tao_2019_of_prop114 (h114 : Prop114Decay)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) :=
  tao_2019_of_prop110 (tao_prop_110_of_prop114 h114) f hf

/-- Conditional Tao (2019) Theorem 1.1 from `Prop117Decay`. -/
theorem tao_2019_of_prop117 (h117 : Prop117Decay)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) :=
  tao_2019_of_prop114 (tao_prop_114_of_prop117 h117) f hf

/-- **Unconditional Tao (2019), Proposition 1.10 (`transport`)**:
100% unconditional by snapping in `tao_prop_114_of_prop117 tao_prop_117`! -/
theorem tao_prop_110_unconditional : Prop110Bound :=
  tao_prop_110_of_prop114 (tao_prop_114_of_prop117 tao_prop_117)

/-- **Unconditional Tao (2019), Theorem 1.7 (`main-alt`, Syracuse Odd-Number Form)**:
there exist `C > 0` and `N₁ : ℕ` such that for every `N₀ ≥ N₁`, the upper logarithmic density
of odd integers whose Syracuse orbit stays strictly above `N₀` is at most
`C * (Real.log N₀) ^ (-(1 / 5))`. -/
theorem tao_theorem_1_7_unconditional :
    ∃ C : ℝ, 0 < C ∧ ∃ N₁ : ℕ,
      ∀ N₀ : ℕ, N₁ ≤ N₀ →
        upperLogDensity (fun n => Odd n ∧ ∀ k : ℕ, N₀ < syracuseIter k n) ≤
          C * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
  rcases tao_theorem_1_7_of_prop110 tao_prop_110_unconditional with ⟨X₁, _, C, hC, h17⟩
  refine ⟨C, hC, ⌈X₁ ^ taoAlpha⌉₊, fun N₀ hN₀ => ?_⟩
  exact h17 N₀ (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hN₀))

/-- **Unconditional Tao (2019), Theorem 1.7 (Standard Collatz Map Form)**:
for every `N₀ ≥ N₁`, the upper logarithmic density of ALL natural numbers whose Collatz orbit
stays strictly above `N₀` is at most `C * (Real.log N₀) ^ (-(1 / 5))`. -/
theorem tao_theorem_1_7_collatz_unconditional :
    ∃ C : ℝ, 0 < C ∧ ∃ N₁ : ℕ,
      ∀ N₀ : ℕ, N₁ ≤ N₀ →
        upperLogDensity (fun n => ∀ k : ℕ, N₀ < collatzIter k n) ≤
          C * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
  rcases tao_theorem_1_7_unconditional with ⟨C, hC, N₁, h17⟩
  refine ⟨2 * C, by linarith, N₁, fun N₀ hN₀ => ?_⟩
  have h1 := upperLogDensity_collatz_le_syracuse (N₀ + 1)
  have hpred1 : (fun n => ∀ k : ℕ, N₀ + 1 ≤ collatzIter k n) =
      (fun n => ∀ k : ℕ, N₀ < collatzIter k n) := by
    funext n; apply propext; simp only [Nat.succ_le_iff]
  have hpred2 : (fun n => Odd n ∧ ∀ k : ℕ, N₀ + 1 ≤ syracuseIter k n) =
      (fun n => Odd n ∧ ∀ k : ℕ, N₀ < syracuseIter k n) := by
    funext n; apply propext; simp only [Nat.succ_le_iff]
  rw [hpred1, hpred2] at h1
  have h2 := h17 N₀ hN₀
  linarith

/-- **Terence Tao (2019 / *Forum of Mathematics, Pi* 2022), Theorem 1.1 (100% Unconditional)**:
for EVERY function `f : ℕ → ℝ` tending to `+∞` (`Filter.Tendsto f Filter.atTop Filter.atTop`),
almost all positive integers (in logarithmic density) have a Collatz iterate strictly below `f n`:
`HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n)`. -/
theorem tao_2019_almost_all_orbits_almost_bounded
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) :=
  tao_2019_of_prop110 tao_prop_110_unconditional f hf

/-- **Terence Tao (2019 / 2022), Theorem 1.1 (`collatzMin` Form, 100% Unconditional)**:
for every diverging `f : ℕ → ℝ`, `HasLogDensityOne (fun n => (collatzMin n : ℝ) < f n)`. -/
theorem tao_2019_collatzMin_almost_bounded
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityOne (fun n => (collatzMin n : ℝ) < f n) := by
  have h1 := tao_2019_almost_all_orbits_almost_bounded f hf
  have heq : (fun n => (collatzMin n : ℝ) < f n) =
      (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) := by
    funext n
    apply propext
    constructor
    · intro hlt
      have hne : {m : ℕ | ∃ k : ℕ, collatzIter k n = m}.Nonempty := ⟨n, 0, rfl⟩
      rcases Nat.sInf_mem hne with ⟨k, hk⟩
      exact ⟨k, hk.symm ▸ hlt⟩
    · rintro ⟨k, hk⟩
      exact lt_of_le_of_lt (Nat.cast_le.mpr (Nat.sInf_le ⟨k, rfl⟩)) hk
  rwa [heq]

/-- **Terence Tao (2019 / 2022), Theorem 1.1 (Syracuse Odd-Orbit Form, 100% Unconditional)**:
for every diverging `f : ℕ → ℝ`, the set of odd integers whose Syracuse orbit fails to drop
strictly below `f n` has logarithmic density `0` (equivalently,
`HasLogDensityOne (fun n => Odd n → ∃ k : ℕ, (syracuseIter k n : ℝ) < f n)`). -/
theorem tao_2019_syracuse_almost_bounded
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityOne (fun n => Odd n → ∃ k : ℕ, (syracuseIter k n : ℝ) < f n) := by
  have h1 := tao_2019_almost_all_orbits_almost_bounded f hf
  rw [hasLogDensityOne_iff_compl_zero] at h1 ⊢
  refine hasLogDensityZero_mono h1 fun n hn hnot => ?_
  push Not at hnot
  rcases hnot with ⟨hodd, hge⟩
  intro ⟨k, hk⟩
  have hst : stripTwos n = n := stripTwos_odd_self (Nat.odd_iff.mp hodd)
  have hall : ∀ j : ℕ, ⌈f n⌉₊ ≤ syracuseIter j (stripTwos n) := by
    intro j
    rw [hst]
    exact Nat.ceil_le.mpr (hge j)
  have hcol := (forall_collatzIter_ge_iff_syracuseIter hn).mpr hall k
  have hle : f n ≤ (collatzIter k n : ℝ) := le_trans (Nat.le_ceil (f n)) (Nat.cast_le.mpr hcol)
  linarith

end TaoTheorem11Capstone

end
