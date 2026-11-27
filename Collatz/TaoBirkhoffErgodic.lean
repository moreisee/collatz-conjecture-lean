module

public import Collatz.TaoCramerPeak
public import Collatz.TaoReduction
public import Collatz.LagariasWeissLaw
public import Collatz.TaoFLLN
public import Collatz.TaoWeakL2Pushforward
public import Collatz.TaoNaturalDensityCore
public import Collatz.TaoProp108
public import Collatz.TaoProp114
public import Collatz.TaoSection2

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Individual-Orbit `Geom(1/2)` Cylinder Law, Exact `3`-Adic `syrMeasure` Birkhoff
# Equidistribution, and Exact `1/3`–`2/3` Collatz Parity Law

Building unconditionally on `Collatz.TaoCramerPeak`, `Collatz.TaoReduction`,
`Collatz.LagariasWeissLaw`, `Collatz.TaoFLLN`, and `Collatz.TaoWeakL2Pushforward` using
strictly elementary finite `Finset` sums (zero edits to existing audited files, strictly
standard Lean foundations `{propext, Classical.choice, Quot.sound}`), this module proves:

1. **Exact Finite-Sum `L`-Strided Cylinder Chernoff Bound (`CylinderChernoff`)**:
   - Exact additive cylinder counter `cylCount w (a + b) N = cylCount w a N + cylCount w b (syracuseIter a N)`
     with zero boundary overlap.
   - `geomTrunc_cylCount_chernoff` & `geomTrunc_cylCount_max_chernoff`: exact two-sided
     concentration `≤ 2 L exp(-t² / (8 L n))` (zero linear tail) via `L`-strided disjoint
     coordinate factorization and `Real.exp_bound` at `n = 2`.

2. **Individual-Orbit `Geom(1/2)` Cylinder Equidistribution (`CylinderEquidistribution`)**:
   - Scale-invariant weak-`L²` pushforward induction on `BadCyl w θ η` mirroring `TaoFLLN`,
     yielding `tao_cylinder_freq_rpow_superpoly` (`O_{w, ε, δ, A}(X / (log X)^A)` exceptions
     at both `T_ε(n)` and `firstPassageTime (n^ε)`), `tao_cylinder_freq_natDensityOne`
     (in `HasNatDensityOne` down to every diverging `f(n) = o(n^ε)` via `empFreq_tail_stability`),
     and `tao_cylinder_freq_ap_natDensityOne`.

3. **Individual-Orbit Exact `3`-Adic `syrMeasure` Birkhoff Equidistribution (`ThreeAdicBirkhoff`)**:
   - Direct pure-arithmetic deduction from the cylinder law via `syrWalkMod_realizes_syracuseIter`,
     `syrWalkMod_indep_of_le_length`, `sum_bounded_tuples_eq_syrKernel`, and the pairwise-disjoint
     tail bound (`≤ m`), proving empirical visit frequencies modulo `3^m` converge to Tao's exact
     limiting measure `syrMeasure m r` both at `n^ε` (`tao_syrMeasure_birkhoff_rpow_superpoly`)
     and down to every diverging `f(n) = o(n^ε)` (`tao_syrMeasure_birkhoff_natDensityOne`,
     `tao_syrMeasure_birkhoff_ap_natDensityOne`).

4. **Exact `1/3` Odd / `2/3` Even Collatz Parity Law & Average Halving (`CollatzParityLaws`)**:
   - Exact zero-error deterministic hit identity
     `collatzOddSteps (collatzFirstPassageTime B n) n = firstPassageTime B (stripTwos n)`
     valid for every `n ≥ 1` and every cutoff `B` with `reachesLe B (stripTwos n)`.
   - Deterministic `T_0`-anchor control of the final valuation `v_{τ - 1} = o(log n)`
     (`syracuse_last_val_o_log_natDensityOne`), yielding `tao_collatz_parity_law_rpow_superpoly`,
     `tao_collatz_parity_law_natDensityOne`, and `tao_collatz_parity_law_ap_natDensityOne`
     (`collatzOddSteps / τ_C → 1/3`, `collatzEvenSteps / τ_C → 2/3`, `τ_C / τ → 3`,
     and `(syracuseVals τ N).sum / τ → 2`).
-/

@[expose] public section

/-!
## 1. Exact Additive Cylinder Counter & `L`-Strided Finite-Sum Chernoff Bound
-/

section CylinderChernoff

open scoped Classical

private theorem log_two_gt_069_be : (69 / 100 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private theorem log_two_lt_070_be : Real.log 2 < (7 / 10 : ℝ) := by
  linarith [Real.log_two_lt_d9]

private theorem log_four_thirds_eq_be :
    Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num),
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
  ring

private theorem log_four_thirds_gt_quarter_be : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := by
  have h1 : Real.exp (1 / 4 : ℝ) < 4 / 3 := by
    have h := Real.exp_bound (x := (1 / 4 : ℝ)) (n := 3) (by norm_num) (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h
    linarith [(abs_le.mp h).2]
  have h2 := Real.log_lt_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at h2

private theorem log_four_thirds_le_third_be : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  linarith

/-- Number of starting positions `j < m` along the Syracuse orbit of `N` whose length-`w.length`
valuation block equals `w`. -/
def cylCount (w : List ℕ) (m N : ℕ) : ℕ :=
  ((Finset.range m).filter (fun j => syracuseVals w.length (syracuseIter j N) = w)).card

/-- Geometric weight `p_w = (1 / 2)^(w.sum)` of a positive valuation word `w`. -/
noncomputable def cylWeight (w : List ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ w.sum

/-- List-level cylinder counter on an explicit valuation list `as : List ℕ`. -/
def listCylCount (w : List ℕ) (m : ℕ) (as : List ℕ) : ℕ :=
  ((Finset.range m).filter (fun j => (as.drop j).take w.length = w)).card

theorem cylWeight_pos (w : List ℕ) : 0 < cylWeight w := by
  unfold cylWeight; positivity

theorem cylWeight_le_one (w : List ℕ) : cylWeight w ≤ 1 := by
  unfold cylWeight
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem cylCount_zero_eq (w : List ℕ) (N : ℕ) : cylCount w 0 N = 0 := by
  simp [cylCount]

theorem cylCount_step (w : List ℕ) (N t : ℕ) :
    cylCount w t N ≤ cylCount w (t + 1) N ∧ cylCount w (t + 1) N ≤ cylCount w t N + 1 := by
  unfold cylCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
    exact ⟨by omega, le_rfl⟩
  · exact ⟨le_rfl, by omega⟩

/-- **Exact additivity of `cylCount` (zero boundary overlap)**:
`cylCount w (a + b) N = cylCount w a N + cylCount w b (syracuseIter a N)`. -/
theorem cylCount_add (w : List ℕ) (a b N : ℕ) :
    cylCount w (a + b) N = cylCount w a N + cylCount w b (syracuseIter a N) := by
  unfold cylCount
  have hpart :
      (Finset.range (a + b)).filter (fun j => syracuseVals w.length (syracuseIter j N) = w) =
        (Finset.range a).filter (fun j => syracuseVals w.length (syracuseIter j N) = w) ∪
          ((Finset.range b).filter
            (fun j => syracuseVals w.length (syracuseIter j (syracuseIter a N)) = w)).image
            (fun j => a + j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hk, hval⟩
      by_cases hka : k < a
      · exact Or.inl ⟨hka, hval⟩
      · right
        refine ⟨k - a, ⟨by omega, ?_⟩, by omega⟩
        have heq : syracuseIter (k - a) (syracuseIter a N) = syracuseIter k N := by
          rw [← syracuseIter_add]
          congr 1; omega
        rwa [heq]
    · rintro (⟨hka, hval⟩ | ⟨j, ⟨hjb, hval⟩, rfl⟩)
      · exact ⟨by omega, hval⟩
      · refine ⟨by omega, ?_⟩
        have heq : syracuseIter (a + j) N = syracuseIter j (syracuseIter a N) := by
          rw [add_comm, syracuseIter_add]
        rwa [heq]
  have hdisj : Disjoint
      ((Finset.range a).filter (fun j => syracuseVals w.length (syracuseIter j N) = w))
      (((Finset.range b).filter
        (fun j => syracuseVals w.length (syracuseIter j (syracuseIter a N)) = w)).image
        (fun j => a + j)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hk1 hk2
    rcases hk2 with ⟨j, _, rfl⟩
    omega
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun x y h => by omega)]

/-- Prefix locality: for every `j ≤ n`, `cylCount w j N` depends only on
`syracuseVals (n + w.length) N`. -/
theorem cylCount_eq_listCylCount (w : List ℕ) {j n : ℕ} (hj : j ≤ n) (N : ℕ) :
    cylCount w j N = listCylCount w j (syracuseVals (n + w.length) N) := by
  unfold cylCount listCylCount
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  have hi_le : i ≤ n + w.length := by omega
  have hw_le : w.length ≤ n + w.length - i := by omega
  rw [syracuseVals_drop hi_le N, syracuseVals_take hw_le (syracuseIter i N)]

private theorem exp_sub_one_le_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x - 1 ≤ x + x ^ 2 := by
  have h := Real.exp_bound (x := x) (n := 2) hx (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h
  have hhi := (abs_le.mp h).2
  nlinarith [sq_nonneg x]

private theorem single_block_cyl_mgf_le {L P : ℕ} (b_w : Fin L → Fin P) {lam : ℝ}
    (hlam : |lam| ≤ 1) :
    ∑ b : Fin L → Fin P,
        geomTupleWeight b * Real.exp (lam * (if b = b_w then (1 : ℝ) else 0)) ≤
      Real.exp (geomTupleWeight b_w * lam + lam ^ 2) := by
  have hsplit :
      ∑ b : Fin L → Fin P,
          geomTupleWeight b * Real.exp (lam * (if b = b_w then (1 : ℝ) else 0)) =
        (∑ b : Fin L → Fin P, geomTupleWeight b) +
          geomTupleWeight b_w * (Real.exp lam - 1) := by
    have hrew : ∀ b : Fin L → Fin P,
        geomTupleWeight b * Real.exp (lam * (if b = b_w then (1 : ℝ) else 0)) =
          geomTupleWeight b +
            if b = b_w then geomTupleWeight b_w * (Real.exp lam - 1) else 0 := by
      intro b
      by_cases hb : b = b_w
      · subst hb; simp; ring
      · simp [hb]
    simp only [hrew, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsplit, sum_geomTupleWeight L P]
  have hp_le1 : (1 - (1 / 2 : ℝ) ^ P) ^ L ≤ 1 :=
    pow_le_one₀ (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := P)])
      (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) P])
  have hw_nn : 0 ≤ geomTupleWeight b_w := geomTupleWeight_nonneg b_w
  have hw_le1 : geomTupleWeight b_w ≤ 1 := by
    unfold geomTupleWeight
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hexp1 : Real.exp lam - 1 ≤ lam + lam ^ 2 := exp_sub_one_le_add_sq hlam
  have h1 : (1 - (1 / 2 : ℝ) ^ P) ^ L + geomTupleWeight b_w * (Real.exp lam - 1) ≤
      1 + geomTupleWeight b_w * (lam + lam ^ 2) := by
    nlinarith
  have h2 : 1 + geomTupleWeight b_w * (lam + lam ^ 2) ≤
      1 + (geomTupleWeight b_w * lam + lam ^ 2) := by
    nlinarith [sq_nonneg lam]
  have h3 : 1 + (geomTupleWeight b_w * lam + lam ^ 2) ≤
      Real.exp (geomTupleWeight b_w * lam + lam ^ 2) := by
    linarith [Real.add_one_le_exp (geomTupleWeight b_w * lam + lam ^ 2)]
  linarith

private def splitFinEquivBE {N P m : ℕ} (hm : m ≤ N) :
    (Fin m → Fin P) × (Fin (N - m) → Fin P) ≃ (Fin N → Fin P) where
  toFun p i :=
    if h : i.val < m then p.1 ⟨i.val, h⟩
    else p.2 ⟨i.val - m, by omega⟩
  invFun t :=
    (fun i => t ⟨i.val, lt_of_lt_of_le i.isLt hm⟩,
     fun j => t ⟨m + j.val, by omega⟩)
  left_inv p := by
    ext i
    · simp [i.isLt]
    · have hnot : ¬ (m + i.val < m) := by omega
      simp [hnot]
  right_inv t := by
    funext i
    by_cases h : i.val < m
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp; omega

private theorem splitFinEquivBE_weight {N P m : ℕ} (hm : m ≤ N)
    (t₁ : Fin m → Fin P) (t₂ : Fin (N - m) → Fin P) :
    geomTupleWeight (splitFinEquivBE hm (t₁, t₂)) =
      geomTupleWeight t₁ * geomTupleWeight t₂ := by
  unfold geomTupleWeight
  let hsum : m + (N - m) = N := Nat.add_sub_of_le hm
  let eIdx : Fin m ⊕ Fin (N - m) ≃ Fin N := finSumFinEquiv.trans (finCongr hsum)
  have hsum_eq :
      ∑ i : Fin N, ((splitFinEquivBE hm (t₁, t₂) i).val + 1) =
        (∑ i : Fin m, ((t₁ i).val + 1)) + ∑ j : Fin (N - m), ((t₂ j).val + 1) := by
    rw [← Fintype.sum_equiv eIdx
      (fun x => (splitFinEquivBE hm (t₁, t₂) (eIdx x)).val + 1)
      (fun i => (splitFinEquivBE hm (t₁, t₂) i).val + 1)
      (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have he : eIdx (Sum.inl i) = ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ := by ext; simp [eIdx]
      rw [he]; simp [splitFinEquivBE, i.isLt]
    · apply Finset.sum_congr rfl
      intro j _
      have he : eIdx (Sum.inr j) = ⟨m + j.val, by omega⟩ := by ext; simp [eIdx]
      have hnot : ¬ (m + j.val < m) := by omega
      rw [he]; simp [splitFinEquivBE, hnot]
  rw [hsum_eq, pow_add]

private def blockMatch {N L P : ℕ} (start : ℕ) (hbound : start + L ≤ N)
    (b_w : Fin L → Fin P) (t : Fin N → Fin P) : Prop :=
  ∀ r : Fin L, t ⟨start + r.val, by omega⟩ = b_w r

private noncomputable def strideSum {N L P : ℕ} (s K : ℕ) (hbound : s + K * L ≤ N)
    (b_w : Fin L → Fin P) (t : Fin N → Fin P) : ℝ :=
  ∑ q : Fin K, if blockMatch (s + q.val * L) (by
    have hq : q.val + 1 ≤ K := q.isLt
    have hmul : (q.val + 1) * L ≤ K * L := Nat.mul_le_mul_right L hq
    nlinarith) b_w t then (1 : ℝ) else 0

/-- Exact inductive MGF bound for `K` pairwise-disjoint length-`L` blocks starting at
`s, s + L, ..., s + (K - 1) * L` inside `Fin N → Fin P`. -/
private theorem stride_block_mgf_le {L P : ℕ} (b_w : Fin L → Fin P) {lam : ℝ}
    (hlam : |lam| ≤ 1) :
    ∀ (K N s : ℕ) (hbound : s + K * L ≤ N),
      ∑ t : Fin N → Fin P,
          geomTupleWeight t * Real.exp (lam * strideSum s K hbound b_w t) ≤
        Real.exp ((K : ℝ) * (geomTupleWeight b_w * lam + lam ^ 2)) := by
  intro K
  induction K with
  | zero =>
    intro N s hbound
    have h0 : ∀ t : Fin N → Fin P, strideSum s 0 hbound b_w t = 0 := fun _ => by simp [strideSum]
    simp_rw [h0, mul_zero, Real.exp_zero, mul_one, sum_geomTupleWeight N P]
    norm_num
    exact pow_le_one₀ (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := P)])
      (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) P])
  | succ K ih =>
    intro N s hbound
    set M := s + K * L
    have hM_add : M + L ≤ N := by dsimp only [M]; nlinarith
    have hM_le : M ≤ N := by omega
    have hL_le : L ≤ N - M := by omega
    have hL_le0 : 0 + L ≤ N - M := by omega
    let e₁ := splitFinEquivBE (P := P) hM_le
    let e₂ := splitFinEquivBE (P := P) hL_le
    rw [← Fintype.sum_equiv e₁
      (fun p => geomTupleWeight (e₁ p) * Real.exp (lam * strideSum s (K + 1) hbound b_w (e₁ p)))
      (fun t => geomTupleWeight t * Real.exp (lam * strideSum s (K + 1) hbound b_w t))
      (fun _ => rfl), Fintype.sum_prod_type]
    have hsplit_inner : ∀ t₁ : Fin M → Fin P,
        ∑ t₂ : Fin (N - M) → Fin P,
            geomTupleWeight (e₁ (t₁, t₂)) *
              Real.exp (lam * strideSum s (K + 1) hbound b_w (e₁ (t₁, t₂))) =
          (geomTupleWeight t₁ * Real.exp (lam * strideSum s K (le_refl M) b_w t₁)) *
            ∑ t₂ : Fin (N - M) → Fin P,
              geomTupleWeight t₂ *
                Real.exp (lam * (if blockMatch 0 hL_le0 b_w t₂ then (1 : ℝ) else 0)) := by
      intro t₁
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t₂ _
      have hwt : geomTupleWeight (e₁ (t₁, t₂)) = geomTupleWeight t₁ * geomTupleWeight t₂ :=
        splitFinEquivBE_weight hM_le t₁ t₂
      have hstr : strideSum s (K + 1) hbound b_w (e₁ (t₁, t₂)) =
          strideSum s K (le_refl M) b_w t₁ +
            if blockMatch 0 hL_le0 b_w t₂ then (1 : ℝ) else 0 := by
        unfold strideSum
        rw [Fin.sum_univ_castSucc]
        congr 1
        · apply Finset.sum_congr rfl
          intro q _
          have hq_lt_M : s + q.val * L + L ≤ M := by
            have hq1 : q.val + 1 ≤ K := q.isLt
            have hmul : (q.val + 1) * L ≤ K * L := Nat.mul_le_mul_right L hq1
            dsimp only [M]; nlinarith
          have hq_lt_N : s + q.val * L + L ≤ N := le_trans hq_lt_M hM_le
          have hiff : blockMatch (s + q.val * L) hq_lt_N b_w (e₁ (t₁, t₂)) ↔
              blockMatch (s + q.val * L) hq_lt_M b_w t₁ := by
            unfold blockMatch
            apply forall_congr'
            intro r
            have hlt : s + q.val * L + r.val < M := by
              have hr : r.val < L := r.isLt; omega
            change (if h : s + q.val * L + r.val < M then t₁ ⟨s + q.val * L + r.val, h⟩
              else t₂ ⟨s + q.val * L + r.val - M, _⟩) = b_w r ↔ _
            simp only [hlt, ↓reduceDIte]
          simp only [Fin.val_castSucc, hiff]
        · have hiff : blockMatch (s + K * L) hM_add b_w (e₁ (t₁, t₂)) ↔
              blockMatch 0 hL_le0 b_w t₂ := by
            unfold blockMatch
            apply forall_congr'
            intro r
            have hnot : ¬ (s + K * L + r.val < M) := by dsimp only [M]; omega
            change (if h : s + K * L + r.val < M then t₁ ⟨s + K * L + r.val, h⟩
              else t₂ ⟨s + K * L + r.val - M, _⟩) = b_w r ↔ _
            simp only [hnot, ↓reduceDIte]
            have hsub : s + K * L + r.val - M = 0 + r.val := by dsimp only [M]; omega
            simp only [hsub]
          simp only [Fin.val_last, hiff]
      rw [hwt, hstr, mul_add, Real.exp_add]
      ring
    simp_rw [hsplit_inner, ← Finset.sum_mul]
    have hright :
        ∑ t₂ : Fin (N - M) → Fin P,
            geomTupleWeight t₂ *
              Real.exp (lam * (if blockMatch 0 hL_le0 b_w t₂ then (1 : ℝ) else 0)) ≤
          Real.exp (geomTupleWeight b_w * lam + lam ^ 2) := by
      rw [← Fintype.sum_equiv e₂
        (fun p => geomTupleWeight (e₂ p) *
          Real.exp (lam * (if blockMatch 0 hL_le0 b_w (e₂ p) then (1 : ℝ) else 0)))
        (fun t₂ => geomTupleWeight t₂ *
          Real.exp (lam * (if blockMatch 0 hL_le0 b_w t₂ then (1 : ℝ) else 0)))
        (fun _ => rfl), Fintype.sum_prod_type]
      have hfac : ∀ b : Fin L → Fin P, ∀ t₃ : Fin (N - M - L) → Fin P,
          geomTupleWeight (e₂ (b, t₃)) *
              Real.exp (lam * (if blockMatch 0 hL_le0 b_w (e₂ (b, t₃)) then (1 : ℝ) else 0)) =
            (geomTupleWeight b * Real.exp (lam * (if b = b_w then (1 : ℝ) else 0))) *
              geomTupleWeight t₃ := by
        intro b t₃
        rw [splitFinEquivBE_weight hL_le b t₃]
        have hbm : blockMatch 0 hL_le0 b_w (e₂ (b, t₃)) ↔ b = b_w := by
          unfold blockMatch
          constructor
          · intro h; funext r
            have hr := h r
            change (if hlt : 0 + r.val < L then b ⟨0 + r.val, hlt⟩ else _) = b_w r at hr
            simp only [zero_add, r.isLt, ↓reduceDIte, Fin.eta] at hr
            exact hr
          · intro h r; subst h
            change (if hlt : 0 + r.val < L then b ⟨0 + r.val, hlt⟩ else _) = b r
            simp only [zero_add, r.isLt, ↓reduceDIte, Fin.eta]
        simp only [hbm]; ring
      simp_rw [hfac, ← Finset.mul_sum, sum_geomTupleWeight (N - M - L) P, ← Finset.sum_mul]
      have hrem_le1 : (1 - (1 / 2 : ℝ) ^ P) ^ (N - M - L) ≤ 1 :=
        pow_le_one₀ (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := P)])
          (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) P])
      have hrem_nn : 0 ≤ (1 - (1 / 2 : ℝ) ^ P) ^ (N - M - L) :=
        pow_nonneg (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := P)]) _
      have hblk_nn : 0 ≤ ∑ b : Fin L → Fin P,
          geomTupleWeight b * Real.exp (lam * (if b = b_w then (1 : ℝ) else 0)) :=
        Finset.sum_nonneg (fun b _ => mul_nonneg (geomTupleWeight_nonneg b) (le_of_lt (Real.exp_pos _)))
      have hblk := single_block_cyl_mgf_le b_w hlam
      calc
        (∑ b : Fin L → Fin P, geomTupleWeight b * Real.exp (lam * (if b = b_w then (1 : ℝ) else 0))) *
            (1 - (1 / 2 : ℝ) ^ P) ^ (N - M - L)
            ≤ (∑ b : Fin L → Fin P, geomTupleWeight b * Real.exp (lam * (if b = b_w then (1 : ℝ) else 0))) * 1 :=
              mul_le_mul_of_nonneg_left hrem_le1 hblk_nn
        _ ≤ Real.exp (geomTupleWeight b_w * lam + lam ^ 2) := by linarith
    have hleft := ih M s (le_refl M)
    have hleft_nn : 0 ≤ ∑ t₁ : Fin M → Fin P,
        geomTupleWeight t₁ * Real.exp (lam * strideSum s K (le_refl M) b_w t₁) :=
      Finset.sum_nonneg (fun t₁ _ => mul_nonneg (geomTupleWeight_nonneg t₁) (le_of_lt (Real.exp_pos _)))
    have hright_nn : 0 ≤ ∑ t₂ : Fin (N - M) → Fin P,
        geomTupleWeight t₂ * Real.exp (lam * (if blockMatch 0 hL_le0 b_w t₂ then (1 : ℝ) else 0)) :=
      Finset.sum_nonneg (fun t₂ _ => mul_nonneg (geomTupleWeight_nonneg t₂) (le_of_lt (Real.exp_pos _)))
    calc
      (∑ t₁ : Fin M → Fin P, geomTupleWeight t₁ * Real.exp (lam * strideSum s K (le_refl M) b_w t₁)) *
          (∑ t₂ : Fin (N - M) → Fin P,
            geomTupleWeight t₂ * Real.exp (lam * (if blockMatch 0 hL_le0 b_w t₂ then (1 : ℝ) else 0)))
          ≤ Real.exp ((K : ℝ) * (geomTupleWeight b_w * lam + lam ^ 2)) *
              Real.exp (geomTupleWeight b_w * lam + lam ^ 2) :=
            mul_le_mul hleft hright hright_nn (le_of_lt (Real.exp_pos _))
      _ = Real.exp (((K + 1 : ℕ) : ℝ) * (geomTupleWeight b_w * lam + lam ^ 2)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring

private theorem finset_sum_union_le_be {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private theorem finset_sum_biUnion_le_be {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (finset_sum_union_le_be hf) (add_le_add le_rfl ih)

private theorem stride_two_sided_chernoff {N L P : ℕ} {s K : ℕ} (hbound : s + K * L ≤ N)
    (b_w : Fin L → Fin P) {ts : ℝ} (hts : 0 < ts) {Kmax : ℝ} (_hKmax_pos : 0 < Kmax)
    (hK_le : (K : ℝ) ≤ Kmax) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin N → Fin P =>
        ts ≤ |strideSum s K hbound b_w t - (K : ℝ) * geomTupleWeight b_w|),
        geomTupleWeight t ≤
      2 * Real.exp (-(ts ^ 2 / (4 * Kmax))) := by
  set p := geomTupleWeight b_w
  have hp_nn : 0 ≤ p := geomTupleWeight_nonneg b_w
  have hp_le1 : p ≤ 1 := by unfold p geomTupleWeight; exact pow_le_one₀ (by norm_num) (by norm_num)
  by_cases hts_gt : (K : ℝ) < ts
  · -- Deterministic bound `|strideSum - K * p| ≤ K < ts`, so the filter is empty.
    have hempty : Finset.univ.filter (fun t : Fin N → Fin P =>
        ts ≤ |strideSum s K hbound b_w t - (K : ℝ) * p|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t _
      push Not
      have hss_nn : 0 ≤ strideSum s K hbound b_w t :=
        Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      have hss_le : strideSum s K hbound b_w t ≤ (K : ℝ) := by
        calc
          strideSum s K hbound b_w t ≤ ∑ _q : Fin K, (1 : ℝ) :=
            Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
          _ = (K : ℝ) := by simp
      have hKp_nn : 0 ≤ (K : ℝ) * p := mul_nonneg (Nat.cast_nonneg K) hp_nn
      have hKp_le : (K : ℝ) * p ≤ (K : ℝ) := by nlinarith
      rw [abs_lt]; constructor <;> linarith
    rw [hempty, Finset.sum_empty]
    positivity
  · push Not at hts_gt
    have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le hts hts_gt
    set lam := ts / (2 * (K : ℝ))
    have hlam_pos : 0 < lam := div_pos hts (by linarith)
    have hlam_le1 : lam ≤ 1 := by
      dsimp only [lam]; rw [div_le_one (by linarith)]; linarith
    have hlam_abs : |lam| ≤ 1 := by rw [abs_of_pos hlam_pos]; exact hlam_le1
    have hmlam_abs : |-lam| ≤ 1 := by rw [abs_neg]; exact hlam_abs
    -- Upper tail `strideSum - K * p ≥ ts` via Markov at `+lam`.
    have hup :
        ∑ t ∈ Finset.univ.filter (fun t : Fin N → Fin P =>
            ts ≤ strideSum s K hbound b_w t - (K : ℝ) * p), geomTupleWeight t ≤
          Real.exp (-(ts ^ 2 / (4 * (K : ℝ)))) := by
      have hmark :
          Real.exp (lam * (ts + (K : ℝ) * p)) *
              ∑ t ∈ Finset.univ.filter (fun t : Fin N → Fin P =>
                ts ≤ strideSum s K hbound b_w t - (K : ℝ) * p), geomTupleWeight t ≤
            Real.exp ((K : ℝ) * (p * lam + lam ^ 2)) := by
        rw [Finset.mul_sum]
        calc
          ∑ t ∈ Finset.univ.filter (fun t : Fin N → Fin P =>
              ts ≤ strideSum s K hbound b_w t - (K : ℝ) * p),
              Real.exp (lam * (ts + (K : ℝ) * p)) * geomTupleWeight t
              ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin N → Fin P =>
                  ts ≤ strideSum s K hbound b_w t - (K : ℝ) * p),
                  geomTupleWeight t * Real.exp (lam * strideSum s K hbound b_w t) := by
                apply Finset.sum_le_sum
                intro t ht
                have hge : ts + (K : ℝ) * p ≤ strideSum s K hbound b_w t := by
                  have := (Finset.mem_filter.mp ht).2; linarith
                have hexp : Real.exp (lam * (ts + (K : ℝ) * p)) ≤
                    Real.exp (lam * strideSum s K hbound b_w t) :=
                  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge (le_of_lt hlam_pos))
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left hexp (geomTupleWeight_nonneg t)
          _ ≤ ∑ t : Fin N → Fin P,
                geomTupleWeight t * Real.exp (lam * strideSum s K hbound b_w t) :=
                Finset.sum_le_univ_sum_of_nonneg (fun t =>
                  mul_nonneg (geomTupleWeight_nonneg t) (le_of_lt (Real.exp_pos _)))
          _ ≤ Real.exp ((K : ℝ) * (p * lam + lam ^ 2)) :=
                stride_block_mgf_le b_w hlam_abs K N s hbound
      have hdiv := (le_div_iff₀' (Real.exp_pos (lam * (ts + (K : ℝ) * p)))).mpr hmark
      rw [← Real.exp_sub] at hdiv
      have hexp_eq : (K : ℝ) * (p * lam + lam ^ 2) - lam * (ts + (K : ℝ) * p) =
          -(ts ^ 2 / (4 * (K : ℝ))) := by
        dsimp only [lam]; field_simp [ne_of_gt hK_pos]; ring
      rwa [hexp_eq] at hdiv
    -- Lower tail `-(strideSum - K * p) ≥ ts` via Markov at `-lam`.
    have hlo :
        ∑ t ∈ Finset.univ.filter (fun t : Fin N → Fin P =>
            ts ≤ (K : ℝ) * p - strideSum s K hbound b_w t), geomTupleWeight t ≤
          Real.exp (-(ts ^ 2 / (4 * (K : ℝ)))) := by
      have hmark :
          Real.exp (lam * (ts - (K : ℝ) * p)) *
              ∑ t ∈ Finset.univ.filter (fun t : Fin N → Fin P =>
                ts ≤ (K : ℝ) * p - strideSum s K hbound b_w t), geomTupleWeight t ≤
            Real.exp ((K : ℝ) * (p * (-lam) + (-lam) ^ 2)) := by
        rw [Finset.mul_sum]
        calc
          ∑ t ∈ Finset.univ.filter (fun t : Fin N → Fin P =>
              ts ≤ (K : ℝ) * p - strideSum s K hbound b_w t),
              Real.exp (lam * (ts - (K : ℝ) * p)) * geomTupleWeight t
              ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin N → Fin P =>
                  ts ≤ (K : ℝ) * p - strideSum s K hbound b_w t),
                  geomTupleWeight t * Real.exp ((-lam) * strideSum s K hbound b_w t) := by
                apply Finset.sum_le_sum
                intro t ht
                have hge : lam * (ts - (K : ℝ) * p) ≤ (-lam) * strideSum s K hbound b_w t := by
                  have := (Finset.mem_filter.mp ht).2
                  nlinarith
                have hexp : Real.exp (lam * (ts - (K : ℝ) * p)) ≤
                    Real.exp ((-lam) * strideSum s K hbound b_w t) := Real.exp_le_exp.mpr hge
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left hexp (geomTupleWeight_nonneg t)
          _ ≤ ∑ t : Fin N → Fin P,
                geomTupleWeight t * Real.exp ((-lam) * strideSum s K hbound b_w t) :=
                Finset.sum_le_univ_sum_of_nonneg (fun t =>
                  mul_nonneg (geomTupleWeight_nonneg t) (le_of_lt (Real.exp_pos _)))
          _ ≤ Real.exp ((K : ℝ) * (p * (-lam) + (-lam) ^ 2)) :=
                stride_block_mgf_le b_w hmlam_abs K N s hbound
      have hdiv := (le_div_iff₀' (Real.exp_pos (lam * (ts - (K : ℝ) * p)))).mpr hmark
      rw [← Real.exp_sub] at hdiv
      have hexp_eq : (K : ℝ) * (p * (-lam) + (-lam) ^ 2) - lam * (ts - (K : ℝ) * p) =
          -(ts ^ 2 / (4 * (K : ℝ))) := by
        dsimp only [lam]; field_simp [ne_of_gt hK_pos]; ring
      rwa [hexp_eq] at hdiv
    have hsub : Finset.univ.filter (fun t : Fin N → Fin P =>
        ts ≤ |strideSum s K hbound b_w t - (K : ℝ) * p|) ⊆
      Finset.univ.filter (fun t : Fin N → Fin P => ts ≤ strideSum s K hbound b_w t - (K : ℝ) * p) ∪
      Finset.univ.filter (fun t : Fin N → Fin P => ts ≤ (K : ℝ) * p - strideSum s K hbound b_w t) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ht ⊢
      rcases le_abs.mp ht with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by linarith)
    have hcomb :
        ∑ t ∈ Finset.univ.filter (fun t : Fin N → Fin P =>
            ts ≤ |strideSum s K hbound b_w t - (K : ℝ) * p|), geomTupleWeight t ≤
          2 * Real.exp (-(ts ^ 2 / (4 * (K : ℝ)))) := by
      calc
        ∑ t ∈ Finset.univ.filter (fun t : Fin N → Fin P =>
            ts ≤ |strideSum s K hbound b_w t - (K : ℝ) * p|), geomTupleWeight t
            ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin N → Fin P =>
                ts ≤ strideSum s K hbound b_w t - (K : ℝ) * p) ∪
              Finset.univ.filter (fun t : Fin N → Fin P =>
                ts ≤ (K : ℝ) * p - strideSum s K hbound b_w t), geomTupleWeight t :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => geomTupleWeight_nonneg t)
        _ ≤ (∑ t ∈ Finset.univ.filter (fun t : Fin N → Fin P =>
                ts ≤ strideSum s K hbound b_w t - (K : ℝ) * p), geomTupleWeight t) +
            (∑ t ∈ Finset.univ.filter (fun t : Fin N → Fin P =>
                ts ≤ (K : ℝ) * p - strideSum s K hbound b_w t), geomTupleWeight t) :=
              finset_sum_union_le_be (fun t => geomTupleWeight_nonneg t)
        _ ≤ 2 * Real.exp (-(ts ^ 2 / (4 * (K : ℝ)))) := by linarith
    have hexp_mono : Real.exp (-(ts ^ 2 / (4 * (K : ℝ)))) ≤ Real.exp (-(ts ^ 2 / (4 * Kmax))) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      exact div_le_div_of_nonneg_left (sq_nonneg ts) (by positivity) (by linarith)
    linarith

/-- Maximum entry of a list of natural numbers (or `0` for `[]`). -/
def listMax (w : List ℕ) : ℕ :=
  w.foldl max 0

theorem le_listMax_of_mem {w : List ℕ} {v : ℕ} (hv : v ∈ w) : v ≤ listMax w := by
  unfold listMax
  suffices ∀ (acc : ℕ) (l : List ℕ), (v ≤ acc ∨ v ∈ l) → v ≤ l.foldl max acc from
    this 0 w (Or.inr hv)
  intro acc l
  induction l generalizing acc with
  | nil =>
    rintro (h | h)
    · exact h
    · cases h
  | cons a rest ih =>
    rintro (h | h)
    · exact ih (max acc a) (Or.inl (le_trans h (le_max_left _ _)))
    · rw [List.mem_cons] at h
      rcases h with rfl | hrest
      · exact ih (max acc v) (Or.inl (le_max_right _ _))
      · exact ih (max acc a) (Or.inr hrest)

/-- **Exact finite-sum `L`-strided Chernoff bound for `listCylCount`** (zero linear tail):
for every nonempty positive word `w` (`L := w.length ≥ 1`, `∀ v ∈ w, 1 ≤ v`), every
`n ≥ L`, `P ≥ listMax w`, `j ≤ n`, and `t > 0`,
`geomTruncProb (n + L) P (fun as => t ≤ |listCylCount w j as - cylWeight w * j|) ≤ 2 * L * exp(-t² / (8 * L * n))`. -/
theorem geomTrunc_cylCount_chernoff {w : List ℕ} (hL : 1 ≤ w.length)
    (hpos : ∀ v ∈ w, 1 ≤ v) {n P j : ℕ} (hn : w.length ≤ n) (hP : listMax w ≤ P)
    (hj : j ≤ n) {t : ℝ} (ht : 0 < t) :
    geomTruncProb (n + w.length) P
        (fun as => t ≤ |(listCylCount w j as : ℝ) - cylWeight w * (j : ℝ)|) ≤
      2 * (w.length : ℝ) * Real.exp (-(t ^ 2 / (8 * (w.length : ℝ) * (n : ℝ)))) := by
  set L := w.length
  let b_w : Fin L → Fin P := fun i =>
    ⟨w.get i - 1, by
      have hmem : w.get i ∈ w := List.get_mem w i
      have h1 : 1 ≤ w.get i := hpos _ hmem
      have h2 : w.get i ≤ listMax w := le_listMax_of_mem hmem
      omega⟩
  have hbw_weight : geomTupleWeight b_w = cylWeight w := by
    unfold geomTupleWeight cylWeight
    congr 1
    have hsum_eq : ∑ i : Fin L, ((b_w i).val + 1) = ∑ i : Fin L, w.get i := by
      apply Finset.sum_congr rfl
      intro i _
      have h1 : 1 ≤ w.get i := hpos _ (List.get_mem w i)
      dsimp only [b_w]; omega
    rw [hsum_eq, ← List.sum_ofFn, List.ofFn_get]
  -- Define exact per-stride count `Ks s := #{i < j | i % L = s}`.
  let Ks : Fin L → ℕ := fun s => if s.val < j then (j - 1 - s.val) / L + 1 else 0
  have hKs_bound : ∀ s : Fin L, s.val + Ks s * L ≤ n + L := by
    intro s
    dsimp only [Ks]
    split_ifs with hs
    · have hdiv : ((j - 1 - s.val) / L) * L ≤ j - 1 - s.val := Nat.div_mul_le_self _ L
      have hexp : s.val + ((j - 1 - s.val) / L + 1) * L =
          s.val + ((j - 1 - s.val) / L) * L + L := by ring
      omega
    · have := s.isLt; omega
  have hKs_le_max : ∀ s : Fin L, (Ks s : ℝ) ≤ 2 * (n : ℝ) / (L : ℝ) := by
    intro s
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hL_pos]
    have hnat : Ks s * L ≤ 2 * n := by
      dsimp only [Ks]
      split_ifs with hs
      · have hdiv : ((j - 1 - s.val) / L) * L ≤ j - 1 - s.val := Nat.div_mul_le_self _ L
        have hexp : ((j - 1 - s.val) / L + 1) * L = ((j - 1 - s.val) / L) * L + L := by ring
        omega
      · omega
    exact_mod_cast hnat
  -- Exact partition `Finset.range j = ⋃_{s : Fin L} {s + q * L | q < Ks s}`.
  have hsum_Ks : ∑ s : Fin L, Ks s = j := by
    have hbij : ∀ s : Fin L,
        ((Finset.range j).filter (fun i => i % L = s.val)).card = Ks s := by
      intro s
      have heq : (Finset.range j).filter (fun i => i % L = s.val) =
          (Finset.range (Ks s)).image (fun q => s.val + q * L) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hij, hmod⟩
          have hsj : s.val < j := by
            have := Nat.mod_le i L; omega
          refine ⟨(i - s.val) / L, ?_, ?_⟩
          · dsimp only [Ks]; simp only [hsj, ↓reduceIte]
            have hle : (i - s.val) / L ≤ (j - 1 - s.val) / L := Nat.div_le_div_right (by omega)
            omega
          · have hdm := Nat.div_add_mod i L
            have hdiv_eq : (i - s.val) / L = i / L := by
              have hi_eq : i - s.val = (i / L) * L := by
                have := mul_comm L (i / L); omega
              rw [hi_eq, Nat.mul_div_left _ (by omega)]
            rw [hdiv_eq]
            have := mul_comm L (i / L); omega
        · rintro ⟨q, hq, rfl⟩
          dsimp only [Ks] at hq
          split_ifs at hq with hsj
          · have hq_le : q ≤ (j - 1 - s.val) / L := by omega
            have hmul : q * L ≤ j - 1 - s.val :=
              le_trans (Nat.mul_le_mul_right L hq_le) (Nat.div_mul_le_self _ L)
            refine ⟨by omega, ?_⟩
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
          · omega
      rw [heq, Finset.card_image_of_injective _ (fun x y h => by
        have h1 : x * L = y * L := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega) h1), Finset.card_range]
    have hpart :
        (Finset.range j).card =
          ∑ s : Fin L, ((Finset.range j).filter (fun i => i % L = s.val)).card := by
      have hunion : Finset.range j =
          Finset.univ.biUnion (fun s : Fin L => (Finset.range j).filter (fun i => i % L = s.val)) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_filter]
        constructor
        · intro hi
          exact ⟨⟨i % L, Nat.mod_lt i (by omega)⟩, hi, rfl⟩
        · rintro ⟨_, hi, _⟩; exact hi
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L)))
          (fun s : Fin L => (Finset.range j).filter (fun i => i % L = s.val)) := by
        intro s₁ _ s₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter] at hi1 hi2
        exact hne (Fin.ext (hi1.2.symm.trans hi2.2))
      conv_lhs => rw [hunion]
      exact Finset.card_biUnion hdisj
    rw [Finset.card_range] at hpart
    simp_rw [hbij] at hpart
    exact hpart.symm
  -- Identify `listCylCount w j (List.ofFn (fun i => (t i).val + 1))` with `∑ s : Fin L, strideSum ...`.
  have hcount_eq : ∀ u : Fin (n + L) → Fin P,
      (listCylCount w j (List.ofFn (fun i => (u i).val + 1)) : ℝ) =
        ∑ s : Fin L, strideSum s.val (Ks s) (hKs_bound s) b_w u := by
    intro u
    let as : List ℕ := List.ofFn (fun i : Fin (n + L) => (u i).val + 1)
    have hmatch_iff : ∀ (i : ℕ) (hi : i < j),
        (as.drop i).take L = w ↔ blockMatch i (by omega) b_w u := by
      intro i hi
      unfold blockMatch
      constructor
      · intro h r
        have hget : ((as.drop i).take L)[r.val]'(by
            rw [h]; exact r.isLt) = w[r.val]'r.isLt := by simp [h]
        rw [List.getElem_take, List.getElem_drop] at hget
        simp only [as, List.getElem_ofFn] at hget
        apply Fin.ext
        have h1 : 1 ≤ w.get r := hpos _ (List.get_mem w r)
        change (u ⟨i + r.val, _⟩).val = w.get r - 1
        have hw_get : w[r.val]'r.isLt = w.get r := rfl
        rw [hw_get] at hget
        omega
      · intro h
        apply List.ext_getElem
        · simp [as, L]; omega
        · intro r hr1 hr2
          rw [List.getElem_take, List.getElem_drop]
          simp only [as, List.getElem_ofFn]
          have hr_eq := congrArg Fin.val (h ⟨r, hr2⟩)
          dsimp only [b_w] at hr_eq
          have h1 : 1 ≤ w.get ⟨r, hr2⟩ := hpos _ (List.get_mem w ⟨r, hr2⟩)
          have hw_get : w.get ⟨r, hr2⟩ = w[r]'hr2 := rfl
          omega
    -- Partition `listCylCount w j as` by residue `i % L`.
    have hpart_count :
        listCylCount w j as =
          ∑ s : Fin L, ((Finset.range j).filter (fun i => i % L = s.val ∧ (as.drop i).take L = w)).card := by
      unfold listCylCount
      have hunion :
          (Finset.range j).filter (fun i => (as.drop i).take L = w) =
            Finset.univ.biUnion (fun s : Fin L =>
              (Finset.range j).filter (fun i => i % L = s.val ∧ (as.drop i).take L = w)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨hij, hm⟩
          exact ⟨⟨i % L, Nat.mod_lt i (by omega)⟩, hij, rfl, hm⟩
        · rintro ⟨_, hij, _, hm⟩; exact ⟨hij, hm⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L)))
          (fun s : Fin L => (Finset.range j).filter (fun i => i % L = s.val ∧ (as.drop i).take L = w)) := by
        intro s₁ _ s₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter] at hi1 hi2
        exact hne (Fin.ext (hi1.2.1.symm.trans hi2.2.1))
      rw [hunion, Finset.card_biUnion hdisj]
    rw [hpart_count, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro s _
    unfold strideSum
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    -- Bijection between `q : Fin (Ks s)` with `blockMatch` and `i < j` with `i % L = s ∧ match`.
    have hcard_bij :
        ((Finset.range j).filter (fun i => i % L = s.val ∧ (as.drop i).take L = w)).card =
          (Finset.univ.filter (fun q : Fin (Ks s) =>
            blockMatch (s.val + q.val * L) (by
              have hq : q.val + 1 ≤ Ks s := q.isLt
              have hmul : (q.val + 1) * L ≤ Ks s * L := Nat.mul_le_mul_right L hq
              have := hKs_bound s; nlinarith) b_w u)).card := by
      have heq :
          (Finset.range j).filter (fun i => i % L = s.val ∧ (as.drop i).take L = w) =
            (Finset.univ.filter (fun q : Fin (Ks s) =>
              blockMatch (s.val + q.val * L) (by
                have hq : q.val + 1 ≤ Ks s := q.isLt
                have hmul : (q.val + 1) * L ≤ Ks s * L := Nat.mul_le_mul_right L hq
                have := hKs_bound s; nlinarith) b_w u)).image (fun q => s.val + q.val * L) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hij, hmod, hmatch⟩
          have hsj : s.val < j := by have := Nat.mod_le i L; omega
          have hq_lt : (i - s.val) / L < Ks s := by
            dsimp only [Ks]; simp only [hsj, ↓reduceIte]
            have hle : (i - s.val) / L ≤ (j - 1 - s.val) / L := Nat.div_le_div_right (by omega)
            omega
          have hi_eq : s.val + ((i - s.val) / L) * L = i := by
            have hdm := Nat.div_add_mod i L
            have hdiv_eq : (i - s.val) / L = i / L := by
              have h1 : i - s.val = (i / L) * L := by have := mul_comm L (i / L); omega
              rw [h1, Nat.mul_div_left _ (by omega)]
            rw [hdiv_eq]; have := mul_comm L (i / L); omega
          refine ⟨⟨(i - s.val) / L, hq_lt⟩, ?_, hi_eq⟩
          have hbm := (hmatch_iff i hij).mp hmatch
          simpa only [hi_eq] using hbm
        · rintro ⟨q, hbm, rfl⟩
          have hq_lt : q.val < Ks s := q.isLt
          dsimp only [Ks] at hq_lt
          split_ifs at hq_lt with hsj
          · have hq_le : q.val ≤ (j - 1 - s.val) / L := by omega
            have hmul : q.val * L ≤ j - 1 - s.val :=
              le_trans (Nat.mul_le_mul_right L hq_le) (Nat.div_mul_le_self _ L)
            have hij : s.val + q.val * L < j := by omega
            refine ⟨hij, ?_, (hmatch_iff _ hij).mpr hbm⟩
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
          · omega
      rw [heq, Finset.card_image_of_injective _ (fun x y h => by
        apply Fin.ext
        have h1 : x.val * L = y.val * L := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega) h1)]
    exact hcard_bij
  -- Union bound over `s : Fin L` using `stride_two_sided_chernoff` with `ts := t / L`, `Kmax := 2 n / L`.
  have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold geomTruncProb
  have hsub_union :
      Finset.univ.filter (fun u : Fin (n + L) → Fin P =>
          t ≤ |(listCylCount w j (List.ofFn (fun i => (u i).val + 1)) : ℝ) - cylWeight w * (j : ℝ)|) ⊆
        Finset.univ.biUnion (fun s : Fin L =>
          Finset.univ.filter (fun u : Fin (n + L) → Fin P =>
            t / (L : ℝ) ≤ |strideSum s.val (Ks s) (hKs_bound s) b_w u -
              (Ks s : ℝ) * geomTupleWeight b_w|)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hu ⊢
    by_contra hall
    push Not at hall
    have hsum_dev :
        |(listCylCount w j (List.ofFn (fun i => (u i).val + 1)) : ℝ) - cylWeight w * (j : ℝ)| =
          |∑ s : Fin L, (strideSum s.val (Ks s) (hKs_bound s) b_w u -
            (Ks s : ℝ) * geomTupleWeight b_w)| := by
      rw [hcount_eq u, ← hbw_weight, ← hsum_Ks, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; apply Finset.sum_congr rfl; intro s _; ring
    have htri := Finset.abs_sum_le_sum_abs
      (fun s : Fin L => strideSum s.val (Ks s) (hKs_bound s) b_w u - (Ks s : ℝ) * geomTupleWeight b_w)
      Finset.univ
    have hlt : ∑ s : Fin L, |strideSum s.val (Ks s) (hKs_bound s) b_w u -
        (Ks s : ℝ) * geomTupleWeight b_w| < ∑ _s : Fin L, (t / (L : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun s _ => hall s)
    have hrhs : ∑ _s : Fin L, (t / (L : ℝ)) = t := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hL_posR]
    linarith
  have hsum_le :
      ∑ u ∈ Finset.univ.filter (fun u : Fin (n + L) → Fin P =>
          t ≤ |(listCylCount w j (List.ofFn (fun i => (u i).val + 1)) : ℝ) - cylWeight w * (j : ℝ)|),
          geomTupleWeight u ≤
        ∑ s : Fin L,
          ∑ u ∈ Finset.univ.filter (fun u : Fin (n + L) → Fin P =>
            t / (L : ℝ) ≤ |strideSum s.val (Ks s) (hKs_bound s) b_w u -
              (Ks s : ℝ) * geomTupleWeight b_w|), geomTupleWeight u := by
    calc
      ∑ u ∈ Finset.univ.filter (fun u : Fin (n + L) → Fin P =>
          t ≤ |(listCylCount w j (List.ofFn (fun i => (u i).val + 1)) : ℝ) - cylWeight w * (j : ℝ)|),
          geomTupleWeight u
          ≤ ∑ u ∈ Finset.univ.biUnion (fun s : Fin L =>
              Finset.univ.filter (fun u : Fin (n + L) → Fin P =>
                t / (L : ℝ) ≤ |strideSum s.val (Ks s) (hKs_bound s) b_w u -
                  (Ks s : ℝ) * geomTupleWeight b_w|)), geomTupleWeight u :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun u _ _ => geomTupleWeight_nonneg u)
      _ ≤ ∑ s : Fin L,
            ∑ u ∈ Finset.univ.filter (fun u : Fin (n + L) → Fin P =>
              t / (L : ℝ) ≤ |strideSum s.val (Ks s) (hKs_bound s) b_w u -
                (Ks s : ℝ) * geomTupleWeight b_w|), geomTupleWeight u :=
            finset_sum_biUnion_le_be _ _ (fun u => geomTupleWeight_nonneg u)
  have hexp_eq :
      (t / (L : ℝ)) ^ 2 / (4 * (2 * (n : ℝ) / (L : ℝ))) = t ^ 2 / (8 * (L : ℝ) * (n : ℝ)) := by
    field_simp [ne_of_gt hL_posR, ne_of_gt hn_posR]; ring
  calc
    ∑ u ∈ Finset.univ.filter (fun u : Fin (n + L) → Fin P =>
        t ≤ |(listCylCount w j (List.ofFn (fun i => (u i).val + 1)) : ℝ) - cylWeight w * (j : ℝ)|),
        geomTupleWeight u
        ≤ ∑ s : Fin L,
            ∑ u ∈ Finset.univ.filter (fun u : Fin (n + L) → Fin P =>
              t / (L : ℝ) ≤ |strideSum s.val (Ks s) (hKs_bound s) b_w u -
                (Ks s : ℝ) * geomTupleWeight b_w|), geomTupleWeight u := hsum_le
    _ ≤ ∑ _s : Fin L, (2 * Real.exp (-(t ^ 2 / (8 * (L : ℝ) * (n : ℝ))))) := by
          apply Finset.sum_le_sum
          intro s _
          have hch := stride_two_sided_chernoff (hKs_bound s) b_w (div_pos ht hL_posR)
            (by positivity : (0 : ℝ) < 2 * (n : ℝ) / (L : ℝ)) (hKs_le_max s)
          rwa [hexp_eq] at hch
    _ = 2 * (L : ℝ) * Real.exp (-(t ^ 2 / (8 * (L : ℝ) * (n : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Maximal finite-sum cylinder Chernoff bound**: union bound over all `j ≤ n`. -/
theorem geomTrunc_cylCount_max_chernoff {w : List ℕ} (hL : 1 ≤ w.length)
    (hpos : ∀ v ∈ w, 1 ≤ v) {n P : ℕ} (hn : w.length ≤ n) (hP : listMax w ≤ P)
    {C : ℝ} (hC : 0 < C) :
    geomTruncProb (n + w.length) P
        (fun as => ∃ j ≤ n, C * Real.sqrt (n : ℝ) <
          |(listCylCount w j as : ℝ) - cylWeight w * (j : ℝ)|) ≤
      2 * (w.length : ℝ) * (n : ℝ) * Real.exp (-(C ^ 2 / (8 * (w.length : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCn_pos : 0 < C * Real.sqrt (n : ℝ) := mul_pos hC (Real.sqrt_pos.mpr hn_pos)
  unfold geomTruncProb
  dsimp only
  have hsub :
      Finset.univ.filter (fun u : Fin (n + w.length) → Fin P =>
          ∃ j ≤ n, C * Real.sqrt (n : ℝ) <
            |(listCylCount w j (List.ofFn (fun i => (u i).val + 1)) : ℝ) - cylWeight w * (j : ℝ)|) ⊆
        (Finset.Icc 1 n).biUnion (fun j =>
          Finset.univ.filter (fun u : Fin (n + w.length) → Fin P =>
            C * Real.sqrt (n : ℝ) ≤
              |(listCylCount w j (List.ofFn (fun i => (u i).val + 1)) : ℝ) - cylWeight w * (j : ℝ)|)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc] at hu ⊢
    rcases hu with ⟨j, hj_le, hlt⟩
    have hj1 : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      simp [listCylCount] at hlt
      linarith
    exact ⟨j, ⟨hj1, hj_le⟩, le_of_lt hlt⟩
  have hexp_eq :
      (C * Real.sqrt (n : ℝ)) ^ 2 / (8 * (w.length : ℝ) * (n : ℝ)) =
        C ^ 2 / (8 * (w.length : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
    have hL_pos : (0 : ℝ) < (w.length : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp [ne_of_gt hn_pos, ne_of_gt hL_pos]
  have hbound :
      ∑ u ∈ Finset.univ.filter (fun u : Fin (n + w.length) → Fin P =>
          ∃ j ≤ n, C * Real.sqrt (n : ℝ) <
            |(listCylCount w j (List.ofFn (fun i => (u i).val + 1)) : ℝ) - cylWeight w * (j : ℝ)|),
          geomTupleWeight u ≤
        2 * (w.length : ℝ) * (n : ℝ) * Real.exp (-(C ^ 2 / (8 * (w.length : ℝ)))) := by
    calc
      ∑ u ∈ Finset.univ.filter (fun u : Fin (n + w.length) → Fin P =>
          ∃ j ≤ n, C * Real.sqrt (n : ℝ) <
            |(listCylCount w j (List.ofFn (fun i => (u i).val + 1)) : ℝ) - cylWeight w * (j : ℝ)|),
          geomTupleWeight u
          ≤ ∑ u ∈ (Finset.Icc 1 n).biUnion (fun j =>
              Finset.univ.filter (fun u : Fin (n + w.length) → Fin P =>
                C * Real.sqrt (n : ℝ) ≤
                  |(listCylCount w j (List.ofFn (fun i => (u i).val + 1)) : ℝ) - cylWeight w * (j : ℝ)|)),
              geomTupleWeight u :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => geomTupleWeight_nonneg u)
      _ ≤ ∑ j ∈ Finset.Icc 1 n,
            ∑ u ∈ Finset.univ.filter (fun u : Fin (n + w.length) → Fin P =>
              C * Real.sqrt (n : ℝ) ≤
                |(listCylCount w j (List.ofFn (fun i => (u i).val + 1)) : ℝ) - cylWeight w * (j : ℝ)|),
              geomTupleWeight u :=
            finset_sum_biUnion_le_be _ _ (fun u => geomTupleWeight_nonneg u)
      _ ≤ ∑ _j ∈ Finset.Icc 1 n,
            (2 * (w.length : ℝ) * Real.exp (-(C ^ 2 / (8 * (w.length : ℝ))))) := by
            apply Finset.sum_le_sum
            intro j hj
            have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
            have hch := geomTrunc_cylCount_chernoff hL hpos hn hP hj_le hCn_pos
            unfold geomTruncProb at hch
            rwa [hexp_eq] at hch
      _ = 2 * (w.length : ℝ) * (n : ℝ) * Real.exp (-(C ^ 2 / (8 * (w.length : ℝ)))) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hsub1 : n + 1 - 1 = n := by omega
            rw [hsub1]; ring
  exact le_trans (le_of_eq (Finset.sum_congr (by ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]) (fun _ _ => rfl))) hbound

end CylinderChernoff

/-!
## 2. Individual-Orbit `Geom(1/2)` Cylinder Equidistribution Law (Theorem 2A)
-/

section CylinderEquidistribution

open scoped Classical

/-- Scale-invariant cylinder deviation bad event on odd integers `N` up to horizon
`⌊((1 - θ) / log (4/3)) * log N⌋₊`. -/
def BadCyl (w : List ℕ) (θ η : ℝ) (N : ℕ) : Prop :=
  Odd N ∧ ∃ m ≤ ⌊((1 - θ) / Real.log (4 / 3 : ℝ)) * Real.log (N : ℝ)⌋₊,
    η * Real.log (N : ℝ) < |(cylCount w m N : ℝ) - cylWeight w * (m : ℝ)|

private theorem badCyl_mono_theta {w : List ℕ} {θ₁ θ₂ η : ℝ} (hθ : θ₁ ≤ θ₂) {N : ℕ}
    (h : BadCyl w θ₂ η N) : BadCyl w θ₁ η N := by
  rcases h with ⟨hodd, m, hm_le, hdev⟩
  refine ⟨hodd, m, le_trans hm_le (Nat.floor_mono ?_), hdev⟩
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter_be
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
    rcases hodd with ⟨q, hq⟩; exact_mod_cast (by omega : 1 ≤ N))
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (le_of_lt h43_pos)) hlog_nn

private theorem sum_inv_two_pow_le_two_be (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have hg := geom_sum_mul (1 / 2 : ℝ) K
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
  linarith

private theorem rpow_ge_of_log_ge_be {x α M : ℝ} (hx : 0 < x) (hM : M ≤ α * Real.log x) :
    M + 1 ≤ x ^ α := by
  have h1 : Real.exp M ≤ x ^ α := by
    rw [Real.rpow_def_of_pos hx, mul_comm]
    exact Real.exp_le_exp.mpr hM
  linarith [Real.add_one_le_exp M]

private theorem log_pow_le_rpow_be (A : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → (Real.log (X : ℝ)) ^ A ≤ (X : ℝ) ^ α := by
  set c : ℝ := α / (2 * ((A : ℝ) + 1))
  have hc_pos : 0 < c := by positivity
  set K : ℝ := (1 / c) ^ A
  have hK_pos : 0 < K := by positivity
  set X₀ : ℕ := max 16 (Nat.ceil (K ^ (2 / α)) + 1)
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro X hX
  have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog_le_xc : Real.log (X : ℝ) ≤ (1 / c) * (X : ℝ) ^ c := by
    have h1 : Real.log ((X : ℝ) ^ c) ≤ (X : ℝ) ^ c := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos c)]
    rw [Real.log_rpow hX_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / c)
    have hrew : (1 / c) * (c * Real.log (X : ℝ)) = Real.log (X : ℝ) := by
      field_simp [ne_of_gt hc_pos]
    linarith
  have hpow_le : (Real.log (X : ℝ)) ^ A ≤ K * (X : ℝ) ^ (α / 2) := by
    have h1 := pow_le_pow_left₀ (Real.log_nonneg hX1) hlog_le_xc A
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ c) A, ← Real.rpow_mul (le_of_lt hX_pos)] at h1
    have hcA : c * (A : ℝ) ≤ α / 2 := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((A : ℝ) + 1))]
      nlinarith
    have h2 : (X : ℝ) ^ (c * (A : ℝ)) ≤ (X : ℝ) ^ (α / 2) :=
      Real.rpow_le_rpow_of_exponent_le hX1 hcA
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt hK_pos))
  have hK_le : K ≤ (X : ℝ) ^ (α / 2) := by
    have hX_ge : K ^ (2 / α) ≤ (X : ℝ) := by
      have hceil : Nat.ceil (K ^ (2 / α)) ≤ X := by
        have := le_trans (le_max_right 16 _) hX; omega
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hceil)
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hK_pos) _) hX_ge
      (by positivity : (0 : ℝ) ≤ α / 2)
    rw [← Real.rpow_mul (le_of_lt hK_pos)] at h1
    have hmul : (2 / α) * (α / 2) = 1 := by field_simp [ne_of_gt hα]
    rw [hmul, Real.rpow_one] at h1
    exact h1
  calc
    (Real.log (X : ℝ)) ^ A ≤ K * (X : ℝ) ^ (α / 2) := hpow_le
    _ ≤ (X : ℝ) ^ (α / 2) * (X : ℝ) ^ (α / 2) :=
          mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg (le_of_lt hX_pos) _)
    _ = (X : ℝ) ^ α := by rw [← Real.rpow_add hX_pos]; ring_nf

private theorem prefix_superpoly_of_dyadic_odd_be {P : ℕ → Prop} (hodd : ∀ N, P N → Odd N)
    {A : ℕ} {C_d : ℝ} (hCd : 0 < C_d) {X₀ : ℕ} (hX₀ : 4 ≤ X₀)
    (hdyad : ∀ Y : ℕ, X₀ ≤ Y →
      (((dyadicOdd Y).filter P).card : ℝ) / ((Y : ℝ) / 4) ≤ C_d / (Real.log (Y : ℝ)) ^ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter P).card : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨X_sm, _, hXsm⟩ := log_pow_le_rpow_be A (α := 1 / 2) (by norm_num)
  set M_sm : ℕ := max X₀ (max X_sm 4)
  set C_sm : ℝ := ((M_sm : ℝ) + 2) * (Real.log (M_sm : ℝ)) ^ A + (X₀ : ℝ) + 2
  have hCsm_pos : 0 < C_sm := by
    have hlogM : 0 < Real.log (M_sm : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M_sm))
    positivity
  set C_tot : ℝ := C_sm + (2 : ℝ) ^ A * C_d
  refine ⟨C_tot, by positivity, fun X hX => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hX_lt : X < M_sm
  · have hcard : (((Finset.Icc 1 X).filter P).card : ℝ) ≤ (X : ℝ) := by
      have hle : ((Finset.Icc 1 X).filter P).card ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc] at hle; exact_mod_cast (by omega : ((Finset.Icc 1 X).filter P).card ≤ X)
    have hlog_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (M_sm : ℝ)) ^ A :=
      pow_le_pow_left₀ (le_of_lt hlogX_pos)
        (Real.log_le_log hX_pos (Nat.cast_le.mpr (le_of_lt hX_lt))) A
    have h1 : (Real.log (X : ℝ)) ^ A ≤ C_tot := by
      have hM1 : (1 : ℝ) ≤ (M_sm : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) M_sm]
      have hlogM_nn : 0 ≤ (Real.log (M_sm : ℝ)) ^ A := by
        have : 0 ≤ Real.log (M_sm : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M_sm))
        positivity
      have h2 : (Real.log (M_sm : ℝ)) ^ A ≤ C_sm := by dsimp only [C_sm]; nlinarith
      have h3 : 0 ≤ (2 : ℝ) ^ A * C_d := by positivity
      dsimp only [C_tot]; linarith
    rw [le_div_iff₀ (pow_pos hlogX_pos A)]
    have hmul := mul_le_mul hcard h1 (pow_nonneg (le_of_lt hlogX_pos) A) (le_of_lt hX_pos)
    linarith only [hmul, mul_comm (X : ℝ) C_tot]
  push Not at hX_lt
  set B : ℕ := max X₀ (⌊Real.sqrt (X : ℝ)⌋₊ + 1)
  set K : ℕ := Nat.log 2 X + 1
  let goodK : Finset ℕ := (Finset.range K).filter (fun k => B ≤ X / 2 ^ k)
  have hsub :
      (Finset.Icc 1 X).filter P ⊆
        Finset.Icc 1 B ∪ goodK.biUnion (fun k => (dyadicOdd (X / 2 ^ k)).filter P) := by
    intro N hN
    simp only [Finset.mem_filter, Finset.mem_Icc] at hN
    rw [Finset.mem_union]
    by_cases hle : N ≤ B
    · exact Or.inl (Finset.mem_Icc.mpr ⟨hN.1.1, hle⟩)
    · right
      have hhex : ∃ k : ℕ, X / 2 ^ (k + 1) < N := by
        refine ⟨K, ?_⟩
        have hlt : X < 2 ^ K := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
        have hlt1 : X < 2 ^ (K + 1) :=
          lt_trans hlt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self K))
        rw [Nat.div_eq_of_lt hlt1]; omega
      set k := Nat.find hhex
      have hk_lo : X / 2 ^ (k + 1) < N := Nat.find_spec hhex
      have hk_hi : N ≤ X / 2 ^ k := by
        cases hk : k with
        | zero => simpa using hN.1.2
        | succ k' =>
          have hmin := Nat.find_min hhex (by omega : k' < k)
          omega
      have hk_lt_K : k < K := by
        by_contra hge
        have hlt : X < 2 ^ K := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
        have hpow_le : 2 ^ K ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        have hdiv0 : X / 2 ^ k = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hlt hpow_le)
        omega
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt_K, by omega⟩, ?_⟩
      simp only [dyadicOdd, Finset.mem_filter, Finset.mem_Ioc]
      have hdiv_half : (X / 2 ^ k) / 2 = X / 2 ^ (k + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [hdiv_half]
      exact ⟨⟨⟨hk_lo, hk_hi⟩, hodd N hN.2⟩, hN.2⟩
  have hcard_nat :
      ((Finset.Icc 1 X).filter P).card ≤
        B + ∑ k ∈ goodK, ((dyadicOdd (X / 2 ^ k)).filter P).card := by
    have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h2 : (Finset.Icc 1 B).card = B := by rw [Nat.card_Icc]; omega
    have h3 := Finset.card_biUnion_le (s := goodK) (t := fun k => (dyadicOdd (X / 2 ^ k)).filter P)
    omega
  have hcard_R :
      (((Finset.Icc 1 X).filter P).card : ℝ) ≤
        (B : ℝ) + ∑ k ∈ goodK, (((dyadicOdd (X / 2 ^ k)).filter P).card : ℝ) := by
    have h1 := Nat.cast_le (α := ℝ).mpr hcard_nat
    simpa only [Nat.cast_add, Nat.cast_sum] using h1
  have hB_le : (B : ℝ) ≤ C_sm * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hB1 : (B : ℝ) ≤ ((X₀ : ℝ) + 2) * Real.sqrt (X : ℝ) := by
      dsimp only [B]
      have hfl : (⌊Real.sqrt (X : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (X : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ X))
      rcases le_total X₀ (⌊Real.sqrt (X : ℝ)⌋₊ + 1) with hle | hle
      · rw [max_eq_right hle]; push_cast; nlinarith [show (0 : ℝ) ≤ (X₀ : ℝ) by positivity]
      · rw [max_eq_left hle]; nlinarith [Real.sqrt_nonneg (X : ℝ)]
    have hX_sm : X_sm ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX_lt
    have hlog_sq : (Real.log (X : ℝ)) ^ A ≤ Real.sqrt (X : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact hXsm X hX_sm
    have hCsm_ge : (X₀ : ℝ) + 2 ≤ C_sm := by
      dsimp only [C_sm]
      have hlogM_nn : 0 ≤ Real.log (M_sm : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M_sm))
      nlinarith [pow_nonneg hlogM_nn A]
    rw [le_div_iff₀ (pow_pos hlogX_pos A)]
    have hsq_sq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt (le_of_lt hX_pos)
    calc
      (B : ℝ) * (Real.log (X : ℝ)) ^ A
          ≤ (((X₀ : ℝ) + 2) * Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ) :=
            mul_le_mul hB1 hlog_sq (pow_nonneg (le_of_lt hlogX_pos) A) (by positivity)
      _ = ((X₀ : ℝ) + 2) * (X : ℝ) := by rw [mul_assoc, hsq_sq]
      _ ≤ C_sm * (X : ℝ) := mul_le_mul_of_nonneg_right hCsm_ge (le_of_lt hX_pos)
  have hshell : ∀ k ∈ goodK,
      (((dyadicOdd (X / 2 ^ k)).filter P).card : ℝ) ≤
        ((1 / 2 : ℝ) ^ k) * ((2 : ℝ) ^ A * (C_d / 4) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
    intro k hk
    have hBk : B ≤ X / 2 ^ k := (Finset.mem_filter.mp hk).2
    set Y := X / 2 ^ k
    have hY_X0 : X₀ ≤ Y := le_trans (le_max_left _ _) hBk
    have hY_sq : Real.sqrt (X : ℝ) ≤ (Y : ℝ) := by
      have h1 : ⌊Real.sqrt (X : ℝ)⌋₊ + 1 ≤ Y := le_trans (le_max_right _ _) hBk
      have h2 := Nat.lt_floor_add_one (Real.sqrt (X : ℝ))
      have h3 : ((⌊Real.sqrt (X : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (Y : ℝ) := Nat.cast_le.mpr h1
      push_cast at h3; linarith
    have hY_pos : (0 : ℝ) < (Y : ℝ) := lt_of_lt_of_le (Real.sqrt_pos.mpr hX_pos) hY_sq
    have hlogY_ge : Real.log (X : ℝ) / 2 ≤ Real.log (Y : ℝ) := by
      have h := Real.log_le_log (Real.sqrt_pos.mpr hX_pos) hY_sq
      rw [Real.sqrt_eq_rpow, Real.log_rpow hX_pos] at h; linarith
    have hY_le_div : (Y : ℝ) ≤ (X : ℝ) * (1 / 2 : ℝ) ^ k := by
      have hnat : Y * 2 ^ k ≤ X := Nat.div_mul_le_self X (2 ^ k)
      have hR : (Y : ℝ) * (2 : ℝ) ^ k ≤ (X : ℝ) := by exact_mod_cast hnat
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact hR
    have hd_mul : (((dyadicOdd Y).filter P).card : ℝ) ≤
        ((Y : ℝ) / 4) * (C_d / (Real.log (Y : ℝ)) ^ A) :=
      (div_le_iff₀ (by positivity)).mp (hdyad Y hY_X0) |>.trans_eq (mul_comm _ _)
    have hpow_log : (Real.log (X : ℝ) / 2) ^ A ≤ (Real.log (Y : ℝ)) ^ A :=
      pow_le_pow_left₀ (by positivity) hlogY_ge A
    have hinv_log : C_d / (Real.log (Y : ℝ)) ^ A ≤
        (2 : ℝ) ^ A * C_d / (Real.log (X : ℝ)) ^ A := by
      have h1 : C_d / (Real.log (Y : ℝ)) ^ A ≤ C_d / (Real.log (X : ℝ) / 2) ^ A :=
        div_le_div_of_nonneg_left (le_of_lt hCd) (by positivity) hpow_log
      have hrew : C_d / (Real.log (X : ℝ) / 2) ^ A = (2 : ℝ) ^ A * C_d / (Real.log (X : ℝ)) ^ A := by
        rw [div_pow, div_div_eq_mul_div]; ring
      linarith
    calc
      (((dyadicOdd Y).filter P).card : ℝ)
          ≤ ((Y : ℝ) / 4) * (C_d / (Real.log (Y : ℝ)) ^ A) := hd_mul
      _ ≤ (((X : ℝ) * (1 / 2 : ℝ) ^ k) / 4) * ((2 : ℝ) ^ A * C_d / (Real.log (X : ℝ)) ^ A) :=
            mul_le_mul (by linarith) hinv_log (by positivity) (by positivity)
      _ = ((1 / 2 : ℝ) ^ k) * ((2 : ℝ) ^ A * (C_d / 4) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by ring
  have hsum_shells :
      ∑ k ∈ goodK, (((dyadicOdd (X / 2 ^ k)).filter P).card : ℝ) ≤
        (2 : ℝ) ^ A * C_d * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    calc
      ∑ k ∈ goodK, (((dyadicOdd (X / 2 ^ k)).filter P).card : ℝ)
          ≤ ∑ k ∈ goodK,
              ((1 / 2 : ℝ) ^ k) * ((2 : ℝ) ^ A * (C_d / 4) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
            Finset.sum_le_sum hshell
      _ = (∑ k ∈ goodK, (1 / 2 : ℝ) ^ k) *
            ((2 : ℝ) ^ A * (C_d / 4) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
            rw [← Finset.sum_mul]
      _ ≤ (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k) *
            ((2 : ℝ) ^ A * (C_d / 4) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => by positivity))
              (by positivity)
      _ ≤ 2 * ((2 : ℝ) ^ A * (C_d / 4) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
            mul_le_mul_of_nonneg_right (sum_inv_two_pow_le_two_be K) (by positivity)
      _ ≤ (2 : ℝ) ^ A * C_d * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
            have hrew : 2 * ((2 : ℝ) ^ A * (C_d / 4) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) =
                ((2 : ℝ) ^ A * C_d * (X : ℝ) / (Real.log (X : ℝ)) ^ A) / 2 := by ring
            have hnn : 0 ≤ (2 : ℝ) ^ A * C_d * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by positivity
            linarith only [hrew, hnn]
  have hcomb : C_sm * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
      (2 : ℝ) ^ A * C_d * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
      C_tot * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    dsimp only [C_tot]; ring
  linarith only [hcard_R, hB_le, hsum_shells, hcomb]

/-- Extracted single-block dyadic cylinder tail helper (keeps heartbeat usage lean). -/
private theorem single_block_cyl_tail_bound {w : List ℕ} (hL : 1 ≤ w.length)
    (hpos : ∀ v ∈ w, 1 ≤ v) {A X n : ℕ}
    (hX100 : 100 ≤ X) (hn16 : 16 ≤ n) (hn_ge_Lw : w.length ≤ n)
    (hLx_Lw : 15 * (w.length : ℝ) + 15 ≤ Real.log (X : ℝ) / Real.log 2)
    (hn_le_L5 : (n : ℝ) ≤ (Real.log (X : ℝ) / Real.log 2) / 5)
    (hn_ge_quarter : Real.log (X : ℝ) / 4 ≤ (n : ℝ))
    (hinv_X50 : (X : ℝ) ^ (-(1 / 50 : ℝ)) ≤ 1 / (Real.log (X : ℝ)) ^ (A + 1))
    (hn_pow_inv : (1 / (n : ℝ)) ^ (A + 1) ≤ (4 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1)) :
    let C_cyl : ℝ := Real.sqrt ((8 * (w.length : ℝ) * ((A + 2 : ℕ) : ℝ)) * Real.log (n : ℝ))
    let C_blk : ℝ := 16 * (w.length : ℝ) * (4 : ℝ) ^ (A + 1) + 100
    (((dyadicOdd X).filter (fun N =>
        ∃ j ≤ n, C_cyl * Real.sqrt (n : ℝ) <
          |(cylCount w j N : ℝ) - cylWeight w * (j : ℝ)|)).card : ℝ) / ((X : ℝ) / 4) ≤
      C_blk / (Real.log (X : ℝ)) ^ (A + 1) := by
  intro C_cyl C_blk
  set Lw := w.length
  set Lx : ℝ := Real.log (X : ℝ) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069_be
  have hX16 : 16 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set n_tot := n + Lw
  set n' := 3 * n_tot
  set P := max n' (listMax w)
  have h3n'_le : (3 + n' : ℝ) ≤ (4 / 5 : ℝ) * Lx := by
    have h1 : (n' : ℝ) ≤ (3 / 5 : ℝ) * Lx + 3 * (Lw : ℝ) := by
      dsimp only [n', n_tot]; push_cast; linarith only [hn_le_L5]
    linarith only [h1, hLx_Lw]
  have h2n'_le : ((2 ^ n' : ℕ) : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ) / 8 := by
    have hlog_le : Real.log ((8 : ℝ) * ((2 ^ n' : ℕ) : ℝ)) ≤ Real.log ((X : ℝ) ^ (4 / 5 : ℝ)) := by
      rw [Real.log_mul (by norm_num) (by positivity),
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Nat.cast_pow, Nat.cast_ofNat,
        Real.log_pow, Real.log_pow, Real.log_rpow hX_pos]
      have hmul := mul_le_mul_of_nonneg_right h3n'_le (le_of_lt hlog2_pos)
      have hrew : ((4 / 5 : ℝ) * Lx) * Real.log 2 = (4 / 5 : ℝ) * Real.log (X : ℝ) := by
        dsimp only [Lx]; field_simp [ne_of_gt hlog2_pos]
      have hrew2 : (3 + (n' : ℝ)) * Real.log 2 = 3 * Real.log 2 + (n' : ℝ) * Real.log 2 := by ring
      norm_num at hmul hrew2 ⊢
      linarith only [hmul, hrew, hrew2]
    have h8 := (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hX_pos _)).mp hlog_le
    linarith only [h8]
  have h8_2n' : 8 * 2 ^ n' ≤ X := by
    have hX45 : (X : ℝ) ^ (4 / 5 : ℝ) ≤ (X : ℝ) := by
      calc
        (X : ℝ) ^ (4 / 5 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    have hmul : (8 : ℝ) * ((2 ^ n' : ℕ) : ℝ) ≤ (X : ℝ) := by linarith only [h2n'_le, hX45]
    exact_mod_cast hmul
  have htv := dyadicOdd_syracuseVals_tv (P := P) hX16 (by omega : 1 ≤ n_tot) le_rfl (le_max_left n' (listMax w)) h8_2n'
    (fun as => ∃ j ≤ n, C_cyl * Real.sqrt (n : ℝ) < |(listCylCount w j as : ℝ) - cylWeight w * (j : ℝ)|)
  have hLw_pos : (0 : ℝ) < (Lw : ℝ) := Nat.cast_pos.mpr hL
  have hA2_pos : (0 : ℝ) < ((A + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCcyl_pos : 0 < C_cyl :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num) hLw_pos) hA2_pos) hlogn_pos)
  have hch := geomTrunc_cylCount_max_chernoff hL hpos hn_ge_Lw (le_max_right n' (listMax w)) hCcyl_pos
  have hch_bound :
      2 * (Lw : ℝ) * (n : ℝ) * Real.exp (-(C_cyl ^ 2 / (8 * (Lw : ℝ)))) ≤
        2 * (Lw : ℝ) * (4 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1) := by
    have hsq : C_cyl ^ 2 = (8 * (Lw : ℝ) * ((A + 2 : ℕ) : ℝ)) * Real.log (n : ℝ) :=
      Real.sq_sqrt (le_of_lt (mul_pos (mul_pos (mul_pos (by norm_num) hLw_pos) hA2_pos) hlogn_pos))
    have hrew : -(C_cyl ^ 2 / (8 * (Lw : ℝ))) = -(((A + 2 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
      rw [hsq]; field_simp [ne_of_gt hLw_pos]
    rw [hrew, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hn_pos _),
      show A + 2 = (A + 1) + 1 by omega, pow_succ, mul_inv]
    have hcancel : (n : ℝ) * (((n : ℝ) ^ (A + 1))⁻¹ * (n : ℝ)⁻¹) = (1 / (n : ℝ)) ^ (A + 1) := by
      rw [one_div_pow, inv_eq_one_div]; field_simp [ne_of_gt hn_pos]
    calc
      2 * (Lw : ℝ) * (n : ℝ) * (((n : ℝ) ^ (A + 1))⁻¹ * (n : ℝ)⁻¹)
          = 2 * (Lw : ℝ) * ((n : ℝ) * (((n : ℝ) ^ (A + 1))⁻¹ * (n : ℝ)⁻¹)) := by ring
      _ = 2 * (Lw : ℝ) * (1 / (n : ℝ)) ^ (A + 1) := by rw [hcancel]
      _ ≤ 2 * (Lw : ℝ) * ((4 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1)) :=
            mul_le_mul_of_nonneg_left hn_pow_inv (by positivity)
      _ = 2 * (Lw : ℝ) * (4 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1) := by ring
  have htv1 : 24 * ((2 ^ n' : ℕ) : ℝ) / (X : ℝ) ≤ 3 / (Real.log (X : ℝ)) ^ (A + 1) := by
    have h1 : 24 * ((2 ^ n' : ℕ) : ℝ) / (X : ℝ) ≤ 3 * (X : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have hrew : (X : ℝ) ^ (4 / 5 : ℝ) / (X : ℝ) = (X : ℝ) ^ (-(1 / 5 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hX_pos]; norm_num
      have hdiv := div_le_div_of_nonneg_right
        (show 24 * ((2 ^ n' : ℕ) : ℝ) ≤ 3 * (X : ℝ) ^ (4 / 5 : ℝ) by linarith only [h2n'_le]) (le_of_lt hX_pos)
      rw [mul_div_assoc 3, hrew] at hdiv; exact hdiv
    have h2 : (X : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (X : ℝ) ^ (-(1 / 50 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hrew3 : 3 * (1 / (Real.log (X : ℝ)) ^ (A + 1)) = 3 / (Real.log (X : ℝ)) ^ (A + 1) := by ring
    linarith only [h1, h2, hinv_X50, hrew3]
  have h89_bound : (8 / 9 : ℝ) ^ n_tot ≤ (X : ℝ) ^ (-(1 / 50 : ℝ)) := by
    have h89_log : Real.log (8 / 9 : ℝ) ≤ -(1 / 9 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 9 by norm_num)]
    have hntot_ge : (n : ℝ) ≤ (n_tot : ℝ) := by
      dsimp only [n_tot]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) Lw]
    have hlog_le : Real.log ((8 / 9 : ℝ) ^ n_tot) ≤ Real.log ((X : ℝ) ^ (-(1 / 50 : ℝ))) := by
      rw [Real.log_pow, Real.log_rpow hX_pos]
      have h1 : (n_tot : ℝ) * Real.log (8 / 9 : ℝ) ≤ (n_tot : ℝ) * (-(1 / 9 : ℝ)) :=
        mul_le_mul_of_nonneg_left h89_log (Nat.cast_nonneg _)
      linarith only [h1, hntot_ge, hn_ge_quarter]
    exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hX_pos _)).mp hlog_le
  have htv3 : (n_tot : ℝ) * (1 / 2 : ℝ) ^ P ≤ (8 / 9 : ℝ) ^ n_tot := by
    have hP_ge : 3 * n_tot ≤ P := le_max_left _ _
    have hpowP : (1 / 2 : ℝ) ^ P ≤ (1 / 2 : ℝ) ^ (3 * n_tot) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hP_ge
    have hnat : n_tot ≤ 2 ^ n_tot := le_of_lt Nat.lt_two_pow_self
    have hR : (n_tot : ℝ) ≤ (2 : ℝ) ^ n_tot := by exact_mod_cast hnat
    calc
      (n_tot : ℝ) * (1 / 2 : ℝ) ^ P
          ≤ (2 : ℝ) ^ n_tot * (1 / 2 : ℝ) ^ (3 * n_tot) :=
            mul_le_mul hR hpowP (by positivity) (by positivity)
      _ = (1 / 4 : ℝ) ^ n_tot := by
            rw [show 3 * n_tot = n_tot + 2 * n_tot by omega, pow_add (1 / 2 : ℝ) n_tot (2 * n_tot),
              ← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul,
              pow_mul]
            norm_num
      _ ≤ (8 / 9 : ℝ) ^ n_tot := pow_le_pow_left₀ (by norm_num) (by norm_num) n_tot
  have hcard_eq :
      ((dyadicOdd X).filter (fun N =>
          ∃ j ≤ n, C_cyl * Real.sqrt (n : ℝ) <
            |(cylCount w j N : ℝ) - cylWeight w * (j : ℝ)|)).card =
        ((dyadicOdd X).filter (fun N =>
          ∃ j ≤ n, C_cyl * Real.sqrt (n : ℝ) <
            |(listCylCount w j (syracuseVals n_tot N) : ℝ) - cylWeight w * (j : ℝ)|)).card := by
    apply congrArg Finset.card
    ext N
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hN, j, hj, hlt⟩
    · exact ⟨hN, j, hj, by rwa [← cylCount_eq_listCylCount w hj N]⟩
    · exact ⟨hN, j, hj, by rwa [cylCount_eq_listCylCount w hj N]⟩
  have hCX_le : ((dyadicOdd X).card : ℝ) ≤ 2 * ((X : ℝ) / 4) := by
    have h1 := card_dyadicOdd_le X
    have hX100R : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
    linarith only [h1, hX100R]
  have hCX_pos : (0 : ℝ) < ((dyadicOdd X).card : ℝ) := by
    have h1 := (abs_le.mp (dyadicOdd_card_abs_sub_le X (by omega))).1
    have hX100R : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
    linarith only [h1, hX100R]
  have hratio :
      (((dyadicOdd X).filter (fun N =>
          ∃ j ≤ n, C_cyl * Real.sqrt (n : ℝ) <
            |(cylCount w j N : ℝ) - cylWeight w * (j : ℝ)|)).card : ℝ) /
          ((dyadicOdd X).card : ℝ) ≤
        (2 * (Lw : ℝ) * (4 : ℝ) ^ (A + 1) + 6) / (Real.log (X : ℝ)) ^ (A + 1) := by
    have htv_add := sub_le_iff_le_add'.mp (abs_le.mp htv).2
    have htv1' : 24 * ((2 ^ (3 * n_tot) : ℕ) : ℝ) / (X : ℝ) ≤ 3 / (Real.log (X : ℝ)) ^ (A + 1) := htv1
    have hsum_rhs :
        2 * (Lw : ℝ) * (4 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1) +
          3 / (Real.log (X : ℝ)) ^ (A + 1) + 3 * (1 / (Real.log (X : ℝ)) ^ (A + 1)) =
        (2 * (Lw : ℝ) * (4 : ℝ) ^ (A + 1) + 6) / (Real.log (X : ℝ)) ^ (A + 1) := by ring
    have hch' : geomTruncProb n_tot P
        (fun as => ∃ j ≤ n, C_cyl * Real.sqrt (n : ℝ) < |(listCylCount w j as : ℝ) - cylWeight w * (j : ℝ)|) ≤
        2 * (Lw : ℝ) * (4 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1) :=
      le_trans hch hch_bound
    have htv_le :
        (((dyadicOdd X).filter (fun N =>
            ∃ j ≤ n, C_cyl * Real.sqrt (n : ℝ) <
              |(listCylCount w j (syracuseVals n_tot N) : ℝ) - cylWeight w * (j : ℝ)|)).card : ℝ) /
          ((dyadicOdd X).card : ℝ) ≤
        (2 * (Lw : ℝ) * (4 : ℝ) ^ (A + 1) + 6) / (Real.log (X : ℝ)) ^ (A + 1) := by
      refine le_trans (le_trans (le_of_eq (congrArg (fun s : Finset ℕ => (s.card : ℝ) / ((dyadicOdd X).card : ℝ))
        (by ext N; simp only [Finset.mem_filter]))) htv_add) ?_
      linarith only [hch', htv1', h89_bound, htv3, hinv_X50, hsum_rhs]
    refine le_trans (le_of_eq (congrArg (fun s : Finset ℕ => (s.card : ℝ) / ((dyadicOdd X).card : ℝ)) ?_)) htv_le
    ext N
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hN, j, hj, hlt⟩
    · exact ⟨hN, j, hj, by rwa [← cylCount_eq_listCylCount w hj N]⟩
    · exact ⟨hN, j, hj, by rwa [cylCount_eq_listCylCount w hj N]⟩
  have hmul_CX := (div_le_iff₀ hCX_pos).mp hratio
  have hdiv_X4 :
      (((dyadicOdd X).filter (fun N =>
          ∃ j ≤ n, C_cyl * Real.sqrt (n : ℝ) <
            |(cylCount w j N : ℝ) - cylWeight w * (j : ℝ)|)).card : ℝ) / ((X : ℝ) / 4) ≤
        2 * ((2 * (Lw : ℝ) * (4 : ℝ) ^ (A + 1) + 6) / (Real.log (X : ℝ)) ^ (A + 1)) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (X : ℝ) / 4)]
    have hnn : 0 ≤ (2 * (Lw : ℝ) * (4 : ℝ) ^ (A + 1) + 6) / (Real.log (X : ℝ)) ^ (A + 1) := by positivity
    calc
      (((dyadicOdd X).filter (fun N =>
          ∃ j ≤ n, C_cyl * Real.sqrt (n : ℝ) <
            |(cylCount w j N : ℝ) - cylWeight w * (j : ℝ)|)).card : ℝ)
          ≤ ((2 * (Lw : ℝ) * (4 : ℝ) ^ (A + 1) + 6) / (Real.log (X : ℝ)) ^ (A + 1)) *
              ((dyadicOdd X).card : ℝ) := hmul_CX
      _ ≤ ((2 * (Lw : ℝ) * (4 : ℝ) ^ (A + 1) + 6) / (Real.log (X : ℝ)) ^ (A + 1)) *
            (2 * ((X : ℝ) / 4)) := mul_le_mul_of_nonneg_left hCX_le hnn
      _ = 2 * ((2 * (Lw : ℝ) * (4 : ℝ) ^ (A + 1) + 6) / (Real.log (X : ℝ)) ^ (A + 1)) *
            ((X : ℝ) / 4) := by ring
  have hC_ge2 : 2 * (2 * (Lw : ℝ) * (4 : ℝ) ^ (A + 1) + 6) ≤ C_blk := by
    have hnn : 0 ≤ (Lw : ℝ) * (4 : ℝ) ^ (A + 1) := by positivity
    dsimp only [C_blk]; linarith only [hnn]
  have hdiv_final := div_le_div_of_nonneg_right hC_ge2 (pow_nonneg (le_of_lt hlogX_pos) (A + 1))
  have hrew_f : 2 * ((2 * (Lw : ℝ) * (4 : ℝ) ^ (A + 1) + 6) / (Real.log (X : ℝ)) ^ (A + 1)) =
      (2 * (2 * (Lw : ℝ) * (4 : ℝ) ^ (A + 1) + 6)) / (Real.log (X : ℝ)) ^ (A + 1) := by ring
  linarith only [hdiv_X4, hdiv_final, hrew_f]

/-- Single-block superpolynomial bundle for BOTH valuation-sum deviation (`C_sum`) AND
cylinder-count deviation (`C_cyl`) on `dyadicOdd X`. -/
private theorem single_block_cyl_bundle (w : List ℕ) (hL : 1 ≤ w.length)
    (hpos : ∀ v ∈ w, 1 ≤ v) (A : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ X_blk : ℕ, 100 ≤ X_blk ∧ ∃ C_blk : ℝ, 0 < C_blk ∧
      ∀ X : ℕ, X_blk ≤ X →
        let Lx : ℝ := Real.log (X : ℝ) / Real.log 2
        let n : ℕ := ⌊Lx / 5⌋₊
        let C_sum : ℝ := Real.sqrt (12 * ((A + 2 : ℕ) : ℝ) * Real.log (n : ℝ))
        let C_cyl : ℝ := Real.sqrt (8 * (w.length : ℝ) * ((A + 2 : ℕ) : ℝ) * Real.log (n : ℝ))
        200 ≤ Real.log (X : ℝ) ∧
        16 ≤ n ∧
        0 ≤ C_sum ∧
        0 ≤ C_cyl ∧
        C_sum * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * μ * Real.log (X : ℝ) ∧
        C_cyl * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * μ * Real.log (X : ℝ) ∧
        8 * 2 ^ ⌊2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)⌋₊ ≤ X ∧
        2 * (Real.exp (-(C_sum ^ 2 / 12)) + Real.exp (-(C_sum * Real.sqrt (n : ℝ) / 6))) +
            (4 * (2 : ℝ) ^ ⌊2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)⌋₊ + 4) / (X : ℝ) ≤
          C_blk / (Real.log (X : ℝ)) ^ (A + 1) ∧
        (((dyadicOdd X).filter (fun N =>
            ∃ j ≤ n, C_cyl * Real.sqrt (n : ℝ) <
              |(cylCount w j N : ℝ) - cylWeight w * (j : ℝ)|)).card : ℝ) / ((X : ℝ) / 4) ≤
          C_blk / (Real.log (X : ℝ)) ^ (A + 1) := by
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := log_two_gt_069_be
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070_be
  have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2_lo]
  set Lw : ℕ := w.length
  set K_sum : ℝ := 12 * ((A + 2 : ℕ) : ℝ)
  set K_cyl : ℝ := 8 * (Lw : ℝ) * ((A + 2 : ℕ) : ℝ)
  set K_max : ℝ := max K_sum K_cyl
  have hKmax_pos : 0 < K_max := lt_of_lt_of_le (by positivity : 0 < K_sum) (le_max_left _ _)
  set μ0 : ℝ := min 1 μ
  have hμ0_pos : 0 < μ0 := lt_min zero_lt_one hμ
  obtain ⟨X_p1, _, hXp1⟩ := log_pow_le_rpow_be (A + 1) (α := 1 / 50) (by norm_num)
  -- Require `log X` large enough for all linear/power/root comparisons.
  set M_log : ℝ :=
    max 2000
      (max (200 / μ0)
        (max (30 * (Lw : ℝ) + 30)
          (max ((2000 * Real.sqrt (4 * K_max) / μ0 + 1) ^ 3)
            ((48 * ((A + 2 : ℕ) : ℝ) + 1) ^ 4))))
  set X_blk : ℕ := max 100 (max X_p1 (Nat.ceil (Real.exp M_log) + 1))
  set C_blk : ℝ := 16 * (Lw : ℝ) * (4 : ℝ) ^ (A + 1) + 100
  refine ⟨X_blk, le_max_left _ _, C_blk, by positivity, fun X hX => ?_⟩
  intro Lx n C_sum C_cyl
  have hX100 : 100 ≤ X := le_trans (le_max_left _ _) hX
  have hX16 : 16 ≤ X := by omega
  have hXp1_le : X_p1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_ge_M : M_log ≤ Real.log (X : ℝ) := by
    have h1 : Nat.ceil (Real.exp M_log) + 1 ≤ X :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
    have h2 : Real.exp M_log ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h3 := Real.log_le_log (Real.exp_pos M_log) h2
    rwa [Real.log_exp] at h3
  have hlogX_2000 : 2000 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge_M
  have hlogX_200 : 200 ≤ Real.log (X : ℝ) := by linarith only [hlogX_2000]
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_200]
  have hLx_ge : (10 / 7 : ℝ) * Real.log (X : ℝ) ≤ Lx := by
    dsimp only [Lx]; rw [le_div_iff₀ hlog2_pos]; nlinarith only [hlog2_hi, hlogX_pos]
  have hLx_le : Lx ≤ (100 / 69 : ℝ) * Real.log (X : ℝ) := by
    dsimp only [Lx]; rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_lo, hlogX_pos]
  have hn_le_L5 : (n : ℝ) ≤ Lx / 5 := Nat.floor_le (by positivity)
  have hn_gt_L5 : Lx / 5 - 1 < (n : ℝ) := by have := Nat.lt_floor_add_one (Lx / 5); linarith only [this]
  have hn_ge_quarter : Real.log (X : ℝ) / 4 ≤ (n : ℝ) := by linarith only [hLx_ge, hn_gt_L5, hlogX_2000]
  have hn_le_logX : (n : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hLx_le, hn_le_L5, hlogX_2000]
  have hn16 : 16 ≤ n := by
    have : (16 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge_quarter, hlogX_2000]
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLx_Lw : 15 * (Lw : ℝ) + 15 ≤ Lx := by
    have h1 : 30 * (Lw : ℝ) + 30 ≤ Real.log (X : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogX_ge_M))
    linarith only [hLx_ge, h1]
  have hn_ge_Lw : Lw ≤ n := by
    have hR : (Lw : ℝ) ≤ (n : ℝ) := by linarith only [hn_gt_L5, hLx_Lw]
    exact_mod_cast hR
  -- Root bound `√(K * log n) * √n ≤ (1/200) * μ0 * log X` for any `K ≤ K_max`.
  have hroot_bound : ∀ K : ℝ, 0 ≤ K → K ≤ K_max →
      Real.sqrt (K * Real.log (n : ℝ)) * Real.sqrt (n : ℝ) ≤
        (1 / 200 : ℝ) * μ0 * Real.log (X : ℝ) := by
    intro K hK_nn hK_le
    have hlogn_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))]
      rw [Real.log_rpow hn_pos] at h1; linarith
    have hKlog : K * Real.log (n : ℝ) ≤ (4 * K_max) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := mul_le_mul hK_le hlogn_le (le_of_lt hlogn_pos) (le_of_lt hKmax_pos)
      have h2 := mul_le_mul_of_nonneg_left hlogn_le (le_of_lt hKmax_pos)
      linarith only [h1, h2]
    have hsq1 : Real.sqrt (K * Real.log (n : ℝ)) ≤
        Real.sqrt (4 * K_max) * (n : ℝ) ^ (1 / 8 : ℝ) := by
      calc
        Real.sqrt (K * Real.log (n : ℝ))
            ≤ Real.sqrt ((4 * K_max) * (n : ℝ) ^ (1 / 4 : ℝ)) := Real.sqrt_le_sqrt hKlog
        _ = Real.sqrt (4 * K_max) * Real.sqrt ((n : ℝ) ^ (1 / 4 : ℝ)) := Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (4 * K_max) * (n : ℝ) ^ (1 / 8 : ℝ) := by
              rw [Real.sqrt_eq_rpow ((n : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (le_of_lt hn_pos)]
              norm_num
    have hprod_n : (n : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt (n : ℝ) ≤ (Real.log (X : ℝ)) ^ (2 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
      have h1 : (n : ℝ) ^ (1 / 8 + 1 / 2 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      have h2 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (Real.log (X : ℝ)) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hn_pos) hn_le_logX (by norm_num)
      exact le_trans h1 h2
    have hthr : 2000 * Real.sqrt (4 * K_max) / μ0 ≤ (Real.log (X : ℝ)) ^ (1 / 3 : ℝ) := by
      have h1 : (2000 * Real.sqrt (4 * K_max) / μ0 + 1) ^ (3 : ℕ) ≤ Real.log (X : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogX_ge_M)))
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)] at h2
      rw [show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      linarith only [h2]
    have hcoeff : Real.sqrt (4 * K_max) ≤ (1 / 200 : ℝ) * μ0 * (Real.log (X : ℝ)) ^ (1 / 3 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hthr (by positivity : (0 : ℝ) ≤ (1 / 200 : ℝ) * μ0)
      have hrew : ((1 / 200 : ℝ) * μ0) * (2000 * Real.sqrt (4 * K_max) / μ0) =
          10 * Real.sqrt (4 * K_max) := by field_simp [ne_of_gt hμ0_pos]; ring
      linarith [Real.sqrt_nonneg (4 * K_max)]
    calc
      Real.sqrt (K * Real.log (n : ℝ)) * Real.sqrt (n : ℝ)
          ≤ (Real.sqrt (4 * K_max) * (n : ℝ) ^ (1 / 8 : ℝ)) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right hsq1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (4 * K_max) * ((n : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ ≤ ((1 / 200 : ℝ) * μ0 * (Real.log (X : ℝ)) ^ (1 / 3 : ℝ)) *
            (Real.log (X : ℝ)) ^ (2 / 3 : ℝ) :=
            mul_le_mul hcoeff hprod_n (by positivity) (by positivity)
      _ = (1 / 200 : ℝ) * μ0 * Real.log (X : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hlogX_pos]; norm_num
  have hCsum_mu : C_sum * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * μ * Real.log (X : ℝ) := by
    have h1 := hroot_bound K_sum (by positivity) (le_max_left _ _)
    have h2 : μ0 ≤ μ := min_le_right _ _
    nlinarith [hlogX_pos]
  have hCcyl_mu : C_cyl * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * μ * Real.log (X : ℝ) := by
    have h1 := hroot_bound K_cyl (by positivity) (le_max_right _ _)
    have h2 : μ0 ≤ μ := min_le_right _ _
    nlinarith [hlogX_pos]
  have hCsum_1 : C_sum * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * Real.log (X : ℝ) := by
    have h1 := hroot_bound K_sum (by positivity) (le_max_left _ _)
    have h2 : μ0 ≤ 1 := min_le_left _ _
    nlinarith [hlogX_pos]
  -- Power bound `8 * 2 ^ ⌊2 n + C_sum √n⌋₊ ≤ X` and `2 ^ ⌊...⌋₊ / X ≤ X^(-1/2)`.
  have h2pow_le : ((2 ^ ⌊2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    have hfl : (⌊2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)⌋₊ : ℝ) ≤ 2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ) :=
      Nat.floor_le (by positivity)
    have hlog_le : Real.log ((2 : ℝ) ^ ⌊2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)⌋₊) ≤
        Real.log ((X : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [Real.log_pow, Real.log_rpow hX_pos]
      have h1 : (2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)) * Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) := by
        have h2n : 2 * (n : ℝ) * Real.log 2 ≤ (2 / 5 : ℝ) * Real.log (X : ℝ) := by
          have h := mul_le_mul_of_nonneg_right hn_le_L5 (le_of_lt hlog2_pos)
          have hrew : (Lx / 5) * Real.log 2 = Real.log (X : ℝ) / 5 := by
            dsimp only [Lx]; field_simp [ne_of_gt hlog2_pos]
          linarith
        have hcs : (C_sum * Real.sqrt (n : ℝ)) * Real.log 2 ≤ (1 / 200 : ℝ) * Real.log (X : ℝ) := by
          nlinarith [Real.sqrt_nonneg (K_sum * Real.log (n : ℝ)), Real.sqrt_nonneg (n : ℝ), hlog2_hi]
        linarith
      nlinarith [hlog2_pos]
    simpa using (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hX_pos _)).mp hlog_le
  have h8_pow : 8 * 2 ^ ⌊2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)⌋₊ ≤ X := by
    have h8_le : (8 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      linarith [rpow_ge_of_log_ge_be hX_pos (α := 1 / 2) (M := 8) (by linarith)]
    have hmul : (8 : ℝ) * ((2 ^ ⌊2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ (X : ℝ) := by
      calc
        (8 : ℝ) * ((2 ^ ⌊2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)⌋₊ : ℕ) : ℝ)
            ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul h8_le h2pow_le (by positivity) (by positivity)
        _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
    exact_mod_cast hmul
  -- Shared exponential decay `X^(-1/50) ≤ 1 / (log X)^(A+1)` and `n^(-(A+2)) ≤ 4^(A+1) / (log X)^(A+1)`.
  have hinv_X50 : (X : ℝ) ^ (-(1 / 50 : ℝ)) ≤ 1 / (Real.log (X : ℝ)) ^ (A + 1) := by
    rw [Real.rpow_neg (le_of_lt hX_pos), inv_eq_one_div]
    exact one_div_le_one_div_of_le (pow_pos hlogX_pos (A + 1)) (hXp1 X hXp1_le)
  have hn_pow_inv : (1 / (n : ℝ)) ^ (A + 1) ≤ (4 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1) := by
    rw [one_div_pow]
    have h1 : (Real.log (X : ℝ) / 4) ^ (A + 1) ≤ (n : ℝ) ^ (A + 1) :=
      pow_le_pow_left₀ (by positivity) hn_ge_quarter (A + 1)
    have h2 : 1 / (n : ℝ) ^ (A + 1) ≤ 1 / (Real.log (X : ℝ) / 4) ^ (A + 1) :=
      one_div_le_one_div_of_le (by positivity) h1
    have hrew : 1 / (Real.log (X : ℝ) / 4) ^ (A + 1) =
        (4 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [div_pow, one_div_div]
    linarith
  -- Bound `hweak_12` for `C_sum`.
  have hweak_12 :
      2 * (Real.exp (-(C_sum ^ 2 / 12)) + Real.exp (-(C_sum * Real.sqrt (n : ℝ) / 6))) +
          (4 * (2 : ℝ) ^ ⌊2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)⌋₊ + 4) / (X : ℝ) ≤
        C_blk / (Real.log (X : ℝ)) ^ (A + 1) := by
    have hexp1 : Real.exp (-(C_sum ^ 2 / 12)) ≤ (1 / (n : ℝ)) ^ (A + 1) := by
      have hsq : C_sum ^ 2 = K_sum * Real.log (n : ℝ) := Real.sq_sqrt (by positivity)
      have hrew : -(C_sum ^ 2 / 12) = -(((A + 2 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
        rw [hsq]; dsimp only [K_sum]; ring
      rw [hrew, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hn_pos _),
        inv_eq_one_div, ← one_div_pow, show A + 2 = (A + 1) + 1 by omega, pow_succ]
      have hinv1 : (1 : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 1 ≤ n))
      have hpow_nn : 0 ≤ (1 / (n : ℝ)) ^ (A + 1) := pow_nonneg (by positivity) (A + 1)
      nlinarith only [hinv1, hpow_nn]
    have hexp2 : Real.exp (-(C_sum * Real.sqrt (n : ℝ) / 6)) ≤ (1 / (n : ℝ)) ^ (A + 1) := by
      have hge : ((A + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ C_sum * Real.sqrt (n : ℝ) / 6 := by
        have hsqrt_ge : 48 * ((A + 2 : ℕ) : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
          have h1 : (48 * ((A + 2 : ℕ) : ℝ) + 1) ^ (4 : ℕ) ≤ Real.log (X : ℝ) :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogX_ge_M)))
          have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)] at h2
          rw [show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
          linarith only [h2]
        have hn_r4 : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) / 2 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 := Real.rpow_le_rpow (by positivity) hn_ge_quarter (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [Real.div_rpow (le_of_lt hlogX_pos) (by norm_num)] at h1
          have h4r : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
            have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
            rw [← Real.sqrt_eq_rpow] at h
            have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            linarith only [h, hsq4]
          have h2 : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) / 2 ≤
              (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) / (4 : ℝ) ^ (1 / 4 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h4r
          linarith only [h1, h2]
        have hlogn_le_r4 : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))]
          rw [Real.log_rpow hn_pos] at h1; linarith only [h1]
        have hCsum_ge1 : 1 ≤ C_sum := by
          have h1 : 1 ≤ K_sum * Real.log (n : ℝ) := by
            have hlog16 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
              have h2 : Real.exp 1 ≤ (n : ℝ) := by
                have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
                have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
                linarith only [he3, hn16R]
              have h3 := Real.log_le_log (Real.exp_pos 1) h2
              rwa [Real.log_exp] at h3
            have hK1 : (1 : ℝ) ≤ K_sum := by
              dsimp only [K_sum]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) A]
            nlinarith only [hlog16, hK1]
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
        have hsqrtn : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (n : ℝ) := by
          rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]; norm_num
        have hA1_le : ((A + 1 : ℕ) : ℝ) ≤ ((A + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : A + 1 ≤ A + 2)
        have hprod1 : 24 * ((A + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          linarith only [hsqrt_ge, hn_r4]
        have hprod2 : 6 * ((A + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          calc
            6 * ((A + 1 : ℕ) : ℝ) * Real.log (n : ℝ)
                ≤ 6 * ((A + 2 : ℕ) : ℝ) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
                  mul_le_mul (by linarith only [hA1_le]) hlogn_le_r4 (le_of_lt hlogn_pos) (by positivity)
            _ = (24 * ((A + 2 : ℕ) : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
            _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
                  mul_le_mul_of_nonneg_right hprod1 (by positivity)
            _ = Real.sqrt (n : ℝ) := hsqrtn
        have hmul := mul_le_mul_of_nonneg_right hCsum_ge1 (Real.sqrt_nonneg (n : ℝ))
        linarith only [hprod2, hmul]
      calc
        Real.exp (-(C_sum * Real.sqrt (n : ℝ) / 6))
            ≤ Real.exp (-(((A + 1 : ℕ) : ℝ) * Real.log (n : ℝ))) :=
              Real.exp_le_exp.mpr (by linarith only [hge])
        _ = (1 / (n : ℝ)) ^ (A + 1) := by
              rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hn_pos _),
                inv_eq_one_div, ← one_div_pow]
    have hpow_term : (4 * (2 : ℝ) ^ ⌊2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)⌋₊ + 4) / (X : ℝ) ≤
        8 / (Real.log (X : ℝ)) ^ (A + 1) := by
      have hnum : 4 * (2 : ℝ) ^ ⌊2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)⌋₊ + 4 ≤
          8 * (X : ℝ) ^ (1 / 2 : ℝ) := by
        have hX12 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
        push_cast at h2pow_le
        linarith only [h2pow_le, hX12]
      have hdiv : (8 * (X : ℝ) ^ (1 / 2 : ℝ)) / (X : ℝ) = 8 * (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, Real.rpow_neg (le_of_lt hX_pos)]
        have hrew : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ)⁻¹ = ((X : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          have hpos := Real.rpow_pos_of_pos hX_pos (1 / 2 : ℝ)
          field_simp [ne_of_gt hX_pos, ne_of_gt hpos]
          rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (le_of_lt hX_pos)]
        linarith only [hrew]
      have hexp_le : (X : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (X : ℝ) ^ (-(1 / 50 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      calc
        (4 * (2 : ℝ) ^ ⌊2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)⌋₊ + 4) / (X : ℝ)
            ≤ (8 * (X : ℝ) ^ (1 / 2 : ℝ)) / (X : ℝ) :=
              div_le_div_of_nonneg_right hnum (le_of_lt hX_pos)
        _ = 8 * (X : ℝ) ^ (-(1 / 2 : ℝ)) := hdiv
        _ ≤ 8 * (X : ℝ) ^ (-(1 / 50 : ℝ)) := by linarith only [hexp_le]
        _ ≤ 8 * (1 / (Real.log (X : ℝ)) ^ (A + 1)) := by linarith only [hinv_X50]
        _ = 8 / (Real.log (X : ℝ)) ^ (A + 1) := by ring
    have hLw1 : (1 : ℝ) ≤ (Lw : ℝ) := Nat.one_le_cast.mpr hL
    have hC_ge : 4 * (4 : ℝ) ^ (A + 1) + 8 ≤ C_blk := by
      have h4_nn : (0 : ℝ) ≤ (4 : ℝ) ^ (A + 1) := pow_nonneg (by norm_num) (A + 1)
      have hLw_mul : (4 : ℝ) ^ (A + 1) ≤ (Lw : ℝ) * (4 : ℝ) ^ (A + 1) := by
        simpa using mul_le_mul_of_nonneg_right hLw1 h4_nn
      dsimp only [C_blk]; linarith only [hLw_mul, h4_nn]
    have hcomb : (4 * (4 : ℝ) ^ (A + 1) + 8) / (Real.log (X : ℝ)) ^ (A + 1) ≤
        C_blk / (Real.log (X : ℝ)) ^ (A + 1) :=
      div_le_div_of_nonneg_right hC_ge (pow_nonneg (le_of_lt hlogX_pos) (A + 1))
    have hsum_eq :
        2 * ((4 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1) +
            (4 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1)) +
          8 / (Real.log (X : ℝ)) ^ (A + 1) =
        (4 * (4 : ℝ) ^ (A + 1) + 8) / (Real.log (X : ℝ)) ^ (A + 1) := by ring
    linarith only [hexp1, hexp2, hn_pow_inv, hpow_term, hcomb, hsum_eq]
  -- Bound the cylinder maximal deviation on `dyadicOdd X` via `single_block_cyl_tail_bound`.
  have hcyl_tail :
      (((dyadicOdd X).filter (fun N =>
          ∃ j ≤ n, C_cyl * Real.sqrt (n : ℝ) <
            |(cylCount w j N : ℝ) - cylWeight w * (j : ℝ)|)).card : ℝ) / ((X : ℝ) / 4) ≤
        C_blk / (Real.log (X : ℝ)) ^ (A + 1) :=
    single_block_cyl_tail_bound hL hpos hX100 hn16 hn_ge_Lw hLx_Lw hn_le_L5 hn_ge_quarter
      hinv_X50 hn_pow_inv
  exact ⟨hlogX_200, hn16, Real.sqrt_nonneg _, Real.sqrt_nonneg _, hCsum_mu, hCcyl_mu,
    h8_pow, hweak_12, hcyl_tail⟩

/-- Base case `θ ≥ 19 / 20` for `BadCyl`: every `m ≤ ⌊((1 - 19/20) / log(4/3)) log N⌋₊`
already lies within the single block `n = ⌊(log X / log 2) / 5⌋₊`. -/
private theorem badCyl_base_19_20 {w : List ℕ} (hL : 1 ≤ w.length) (hpos : ∀ v ∈ w, 1 ≤ v)
    {η : ℝ} (hη : 0 < η) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (BadCyl w (19 / 20 : ℝ) η)).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨X_blk, hX_blk100, C_blk, hC_blk_pos, hblk⟩ :=
    single_block_cyl_bundle w hL hpos A hη
  apply prefix_superpoly_of_dyadic_odd_be (fun _ h => h.1) hC_blk_pos (X₀ := X_blk) (by omega)
  intro X hX
  rcases hblk X hX with ⟨hlogX200, hn16, _, _, _, hCcyl_mu, _, _, hcyl_tail⟩
  set Lx : ℝ := Real.log (X : ℝ) / Real.log 2
  set n : ℕ := ⌊Lx / 5⌋₊
  set C_cyl : ℝ := Real.sqrt (8 * (w.length : ℝ) * ((A + 2 : ℕ) : ℝ) * Real.log (n : ℝ))
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX200]
  have hsub : (dyadicOdd X).filter (BadCyl w (19 / 20 : ℝ) η) ⊆
      (dyadicOdd X).filter (fun N =>
        ∃ j ≤ n, C_cyl * Real.sqrt (n : ℝ) <
          |(cylCount w j N : ℝ) - cylWeight w * (j : ℝ)|) := by
    intro N hN
    simp only [Finset.mem_filter] at hN ⊢
    refine ⟨hN.1, ?_⟩
    rcases hN.2 with ⟨_, m, hm_le, hdev⟩
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_hi : N ≤ X := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN.1).1).2
    have hN_gt_half : (X : ℝ) / 2 < (N : ℝ) := by
      have h1 : X / 2 < N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN.1).1).1
      have h2 : X < 2 * N := by omega
      have h2R : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast h2
      linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hlogN_le : Real.log (N : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log hN_pos (Nat.cast_le.mpr hN_hi)
    have hlogN_ge : Real.log (X : ℝ) / 2 ≤ Real.log (N : ℝ) := by
      have h1 := Real.log_lt_log (by positivity) hN_gt_half
      rw [Real.log_div (ne_of_gt hX_pos) (by norm_num)] at h1
      linarith [log_two_lt_070_be, hlogX200]
    have hm_le_n : m ≤ n := by
      have h43_gt := log_four_thirds_gt_quarter_be
      have h43_pos : 0 < Real.log (4 / 3 : ℝ) := by linarith
      have hmR : (m : ℝ) ≤ (1 / 5 : ℝ) * Real.log (X : ℝ) := by
        have h1 : (m : ℝ) ≤ ((1 - 19 / 20 : ℝ) / Real.log (4 / 3 : ℝ)) * Real.log (N : ℝ) :=
          le_trans (Nat.cast_le.mpr hm_le) (Nat.floor_le (by positivity))
        have hdiv : (1 - 19 / 20 : ℝ) / Real.log (4 / 3 : ℝ) ≤ 1 / 5 := by
          rw [div_le_iff₀ h43_pos]; linarith
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by linarith [show (100 : ℝ) ≤ (X : ℝ) by exact_mod_cast (le_trans hX_blk100 hX)])]
      have hn_ge : (1 / 4 : ℝ) * Real.log (X : ℝ) ≤ (n : ℝ) := by
        have hfl := Nat.lt_floor_add_one (Lx / 5)
        have hLx_ge : (10 / 7 : ℝ) * Real.log (X : ℝ) ≤ Lx := by
          dsimp only [Lx]; rw [le_div_iff₀ (Real.log_pos (by norm_num))]
          nlinarith [log_two_lt_070_be, hlogX_pos]
        linarith
      have : (m : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨m, hm_le_n, ?_⟩
    have h1 : C_cyl * Real.sqrt (n : ℝ) < η * Real.log (N : ℝ) := by nlinarith
    linarith
  have h1 : (((dyadicOdd X).filter (BadCyl w (19 / 20 : ℝ) η)).card : ℝ) / ((X : ℝ) / 4) ≤
      C_blk / (Real.log (X : ℝ)) ^ (A + 1) := by
    have hcard : (((dyadicOdd X).filter (BadCyl w (19 / 20 : ℝ) η)).card : ℝ) ≤
        (((dyadicOdd X).filter (fun N =>
          ∃ j ≤ n, C_cyl * Real.sqrt (n : ℝ) <
            |(cylCount w j N : ℝ) - cylWeight w * (j : ℝ)|)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hdiv := div_le_div_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ (X : ℝ) / 4)
    exact le_trans hdiv hcyl_tail
  have hpow_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 1) :=
    pow_le_pow_right₀ (by linarith only [hlogX200]) (by omega)
  exact le_trans h1 (div_le_div_of_nonneg_left (le_of_lt hC_blk_pos) (pow_pos hlogX_pos A) hpow_le)

/-- Single-step deterministic pushforward `BadCyl w θ η ∧ ¬ E_cyl_blk → BadCyl w θ' η`
(preserving `η` with zero degradation via exact additivity `cylCount_add`!). -/
private theorem badCyl_pushforward_hstep {w : List ℕ} {θ η C_sum C_cyl : ℝ} {X n : ℕ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 19 / 20) (hη : 0 < η)
    (hX16 : 16 ≤ X) (hlogX200 : 200 ≤ Real.log (X : ℝ)) (hn16 : 16 ≤ n)
    (hCsum_nn : 0 ≤ C_sum)
    (hn_eq : n = ⌊(Real.log (X : ℝ) / Real.log 2) / 5⌋₊)
    (hCsum_mu : C_sum * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * min η θ * Real.log (X : ℝ))
    (hCcyl_mu : C_cyl * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * min η θ * Real.log (X : ℝ))
    (h8_pow : 8 * 2 ^ ⌊2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)⌋₊ ≤ X)
    {N : ℕ} (hN : N ∈ dyadicOdd X) (hBad : BadCyl w θ η N)
    (hnot_cyl : ¬ ∃ j ≤ n, C_cyl * Real.sqrt (n : ℝ) <
      |(cylCount w j N : ℝ) - cylWeight w * (j : ℝ)|)
    (hdev_n : |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| ≤ C_sum * Real.sqrt (n : ℝ)) :
    BadCyl w (min (19 / 20 : ℝ) ((105 / 100 : ℝ) * θ)) η (syracuseIter n N) := by
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := log_two_gt_069_be
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070_be
  have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2_lo]
  have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter_be
  have h43_le : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := log_four_thirds_le_third_be
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := by linarith only [h43_gt]
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX200]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set L : ℝ := Real.log (X : ℝ) / Real.log 2
  have hL_ge : (10 / 7 : ℝ) * Real.log (X : ℝ) ≤ L := by
    dsimp only [L]; rw [le_div_iff₀ hlog2_pos]; nlinarith only [hlog2_hi, hlogX_pos]
  have hL_le : L ≤ (100 / 69 : ℝ) * Real.log (X : ℝ) := by
    dsimp only [L]; rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_lo, hlogX_pos]
  have hn_le_L5 : (n : ℝ) ≤ L / 5 := by rw [hn_eq]; exact Nat.floor_le (by positivity)
  have hn_gt_L5 : L / 5 - 1 < (n : ℝ) := by
    rw [hn_eq]; have := Nat.lt_floor_add_one (L / 5); linarith only [this]
  rcases hBad with ⟨hN_odd, m, hm_le, hdev_m⟩
  set N' := syracuseIter n N
  set θ' : ℝ := min (19 / 20 : ℝ) ((105 / 100 : ℝ) * θ)
  have hN'_odd : Odd N' := by
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    dsimp only [N']; rw [hk, syracuseIter_succ', Nat.odd_iff]
    exact syracuseStep_mod_two _
  have hN_hi : N ≤ X := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).2
  have hN_gt_half : (X : ℝ) / 2 < (N : ℝ) := by
    have h1 : X / 2 < N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).1
    have : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : X < 2 * N)
    linarith only [this]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_gt_half, hX_pos]
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hN_pos (Nat.cast_le.mpr hN_hi)
  have hlogN_ge : Real.log (X : ℝ) - Real.log 2 < Real.log (N : ℝ) := by
    have h1 := Real.log_lt_log (by positivity) hN_gt_half
    rwa [Real.log_div (ne_of_gt hX_pos) (by norm_num)] at h1
  have hlogN_half : Real.log (X : ℝ) / 2 ≤ Real.log (N : ℝ) := by
    linarith only [hlogN_ge, hlog2_hi, hlogX200]
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by linarith only [hlogN_half, hlogX200]
  have hCcyl_eta : C_cyl * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * (η * Real.log (X : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left η θ) (le_of_lt hlogX_pos)
    have hrew : (1 / 200 : ℝ) * min η θ * Real.log (X : ℝ) = (1 / 200 : ℝ) * (min η θ * Real.log (X : ℝ)) := by ring
    linarith only [hCcyl_mu, h1, hrew]
  have hCsum_theta : C_sum * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * (θ * Real.log (X : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right η θ) (le_of_lt hlogX_pos)
    have hrew : (1 / 200 : ℝ) * min η θ * Real.log (X : ℝ) = (1 / 200 : ℝ) * (min η θ * Real.log (X : ℝ)) := by ring
    linarith only [hCsum_mu, h1, hrew]
  have hCsum_1 : C_sum * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * Real.log (X : ℝ) := by
    have h1 : min η θ ≤ 1 := le_trans (min_le_right η θ) (by linarith only [hθ_lt])
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlogX_pos)
    have hrew : (1 / 200 : ℝ) * min η θ * Real.log (X : ℝ) = (1 / 200 : ℝ) * (min η θ * Real.log (X : ℝ)) := by ring
    linarith only [hCsum_mu, h2, hrew]
  have hn_lt_m : n < m := by
    by_contra hle
    have hmn' : m ≤ n := by omega
    have hlt_dev : C_cyl * Real.sqrt (n : ℝ) < |(cylCount w m N : ℝ) - cylWeight w * (m : ℝ)| := by
      have h1 := mul_le_mul_of_nonneg_left hlogN_half (le_of_lt hη)
      have hpos : 0 < η * Real.log (X : ℝ) := mul_pos hη hlogX_pos
      linarith only [hdev_m, hCcyl_eta, h1, hpos]
    exact hnot_cyl ⟨m, hmn', hlt_dev⟩
  have hcyl_n : |(cylCount w n N : ℝ) - cylWeight w * (n : ℝ)| ≤ C_cyl * Real.sqrt (n : ℝ) := by
    by_contra hgt
    exact hnot_cyl ⟨n, le_rfl, lt_of_not_ge hgt⟩
  set m' : ℕ := m - n
  have hm_eq : n + m' = m := by omega
  have ⟨hlogN'_lo, hlogN'_hi⟩ := syracuse_single_block_log_sandwich hN hX16 h8_pow hdev_n
  have hn_43_ge : (7 / 100 : ℝ) * Real.log (X : ℝ) ≤ (n : ℝ) * Real.log (4 / 3 : ℝ) := by
    have h1 : (2 / 7 : ℝ) * Real.log (X : ℝ) - 1 < (n : ℝ) := by linarith only [hL_ge, hn_gt_L5]
    have h3 := mul_le_mul_of_nonneg_right (le_of_lt h1) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h4 := mul_le_mul_of_nonneg_left (le_of_lt h43_gt) (le_of_lt hn_pos)
    linarith only [h3, h4, hlogX200]
  have hn_43_le : (n : ℝ) * Real.log (4 / 3 : ℝ) ≤ (1 / 10 : ℝ) * Real.log (X : ℝ) := by
    have h1 : (n : ℝ) ≤ (20 / 69 : ℝ) * Real.log (X : ℝ) := by linarith only [hL_le, hn_le_L5]
    have h2 := mul_le_mul h1 h43_le (le_of_lt h43_pos) (by positivity)
    linarith only [h2, hlogX_pos]
  have hdev_abs_lo : -(C_sum * Real.sqrt (n : ℝ) * Real.log 2) ≤
      (((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)) * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right (abs_le.mp hdev_n).1 (le_of_lt hlog2_pos)
    linarith only [h1]
  have hdev_abs_hi : (((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)) * Real.log 2 ≤
      C_sum * Real.sqrt (n : ℝ) * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right (abs_le.mp hdev_n).2 (le_of_lt hlog2_pos)
    linarith only [h1]
  have hC_l2_1 : C_sum * Real.sqrt (n : ℝ) * Real.log 2 ≤ (1 / 200 : ℝ) * Real.log (X : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt hlog2_hi) (mul_nonneg hCsum_nn (Real.sqrt_nonneg (n : ℝ)))
    linarith only [h1, hCsum_1, hlogX200]
  have hlogN'_le_95 : Real.log (N' : ℝ) ≤ (95 / 100 : ℝ) * Real.log (N : ℝ) := by
    have hlog2_le : Real.log 2 ≤ (1 / 200 : ℝ) * Real.log (X : ℝ) := by linarith only [hlog2_hi, hlogX200]
    linarith only [hlogN'_hi, hdev_abs_lo, hn_43_ge, hC_l2_1, hlog2_le, hlogN_le, hlogN_half]
  have hlogN'_ge_half : Real.log (X : ℝ) / 2 ≤ Real.log (N' : ℝ) := by
    linarith only [hlogN'_lo, hdev_abs_hi, hn_43_le, hC_l2_1, hlogN_ge, hlog2_hi, hlogX200]
  have hlogN'_nn : 0 ≤ Real.log (N' : ℝ) := by linarith only [hlogN'_ge_half, hlogX200]
  have hdev_m' : η * Real.log (N' : ℝ) < |(cylCount w m' N' : ℝ) - cylWeight w * (m' : ℝ)| := by
    have hsum_add : cylCount w m N = cylCount w n N + cylCount w m' N' := by
      rw [← hm_eq, cylCount_add]
    have hsplit_R : (cylCount w m N : ℝ) - cylWeight w * (m : ℝ) =
        ((cylCount w n N : ℝ) - cylWeight w * (n : ℝ)) +
        ((cylCount w m' N' : ℝ) - cylWeight w * (m' : ℝ)) := by
      rw [hsum_add, ← hm_eq]; push_cast; ring
    have htri : |(cylCount w m N : ℝ) - cylWeight w * (m : ℝ)| ≤
        |(cylCount w n N : ℝ) - cylWeight w * (n : ℝ)| +
        |(cylCount w m' N' : ℝ) - cylWeight w * (m' : ℝ)| := by
      rw [hsplit_R]; exact abs_add_le _ _
    have h1 : η * Real.log (N' : ℝ) ≤ (95 / 100 : ℝ) * (η * Real.log (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlogN'_le_95 (le_of_lt hη); linarith only [this]
    have h2 : η * Real.log (X : ℝ) ≤ 2 * (η * Real.log (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlogN_half (le_of_lt hη); linarith only [this]
    have hnn : 0 ≤ η * Real.log (N : ℝ) := mul_nonneg (le_of_lt hη) hlogN_nn
    linarith only [hdev_m, hcyl_n, htri, h1, h2, hCcyl_eta, hnn]
  have hm'_le : m' ≤ ⌊((1 - θ') / Real.log (4 / 3 : ℝ)) * Real.log (N' : ℝ)⌋₊ := by
    apply Nat.le_floor
    have h1mt_nn : 0 ≤ 1 - θ := by linarith only [hθ_lt]
    have h1mt_le1 : 1 - θ ≤ 1 := by linarith only [hθ_pos]
    have hmR : (m : ℝ) * Real.log (4 / 3 : ℝ) ≤ (1 - θ) * Real.log (N : ℝ) := by
      have h1 : (m : ℝ) ≤ ((1 - θ) / Real.log (4 / 3 : ℝ)) * Real.log (N : ℝ) :=
        le_trans (Nat.cast_le.mpr hm_le) (Nat.floor_le (mul_nonneg (div_nonneg h1mt_nn (le_of_lt h43_pos)) hlogN_nn))
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt h43_pos)
      have hrew : ((1 - θ) / Real.log (4 / 3 : ℝ)) * Real.log (N : ℝ) * Real.log (4 / 3 : ℝ) =
          (1 - θ) * Real.log (N : ℝ) := by field_simp [ne_of_gt h43_pos]
      linarith only [h2, hrew]
    have hlogN_ub : Real.log (N : ℝ) ≤
        Real.log (N' : ℝ) + (n : ℝ) * Real.log (4 / 3 : ℝ) + C_sum * Real.sqrt (n : ℝ) * Real.log 2 := by
      linarith only [hlogN'_lo, hdev_abs_hi]
    have hm'R : (m' : ℝ) = (m : ℝ) - (n : ℝ) := by
      have : (n : ℝ) + (m' : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
      linarith only [this]
    have hmul_ub := mul_le_mul_of_nonneg_left hlogN_ub h1mt_nn
    have hθ'_le : θ' ≤ (105 / 100 : ℝ) * θ := min_le_right _ _
    have hn43_N' : (7 / 100 : ℝ) * Real.log (N' : ℝ) ≤ (n : ℝ) * Real.log (4 / 3 : ℝ) := by
      linarith only [hn_43_ge, hlogN'_le_95, hlogN_le, hlogN_nn]
    have hC_N' : (1 - θ) * (C_sum * Real.sqrt (n : ℝ) * Real.log 2) ≤
        (1 / 100 : ℝ) * (θ * Real.log (N' : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_left (le_of_lt hlog2_hi) (mul_nonneg hCsum_nn (Real.sqrt_nonneg (n : ℝ)))
      have hb := mul_le_mul_of_nonneg_left hlogN'_ge_half (le_of_lt hθ_pos)
      have hnn : 0 ≤ θ * Real.log (X : ℝ) := mul_nonneg (le_of_lt hθ_pos) (le_of_lt hlogX_pos)
      have h1 : C_sum * Real.sqrt (n : ℝ) * Real.log 2 ≤ (1 / 100 : ℝ) * (θ * Real.log (N' : ℝ)) := by
        linarith only [ha, hCsum_theta, hb, hnn]
      have h2 := mul_le_mul_of_nonneg_right h1mt_le1
        (mul_nonneg (mul_nonneg hCsum_nn (Real.sqrt_nonneg (n : ℝ))) (le_of_lt hlog2_pos))
      linarith only [h1, h2]
    have hmain : (m' : ℝ) * Real.log (4 / 3 : ℝ) ≤ (1 - θ') * Real.log (N' : ℝ) := by
      have h1 : (m' : ℝ) * Real.log (4 / 3 : ℝ) ≤
          (1 - θ) * Real.log (N' : ℝ) - θ * ((n : ℝ) * Real.log (4 / 3 : ℝ)) +
          (1 - θ) * (C_sum * Real.sqrt (n : ℝ) * Real.log 2) := by
        have hrew : (m' : ℝ) * Real.log (4 / 3 : ℝ) =
            (m : ℝ) * Real.log (4 / 3 : ℝ) - (n : ℝ) * Real.log (4 / 3 : ℝ) := by
          rw [hm'R]; ring
        have hrew2 : (1 - θ) * (Real.log (N' : ℝ) + (n : ℝ) * Real.log (4 / 3 : ℝ) +
            C_sum * Real.sqrt (n : ℝ) * Real.log 2) - (n : ℝ) * Real.log (4 / 3 : ℝ) =
            (1 - θ) * Real.log (N' : ℝ) - θ * ((n : ℝ) * Real.log (4 / 3 : ℝ)) +
            (1 - θ) * (C_sum * Real.sqrt (n : ℝ) * Real.log 2) := by ring
        linarith only [hmR, hmul_ub, hrew, hrew2]
      have h2 : (7 / 100 : ℝ) * (θ * Real.log (N' : ℝ)) ≤ θ * ((n : ℝ) * Real.log (4 / 3 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hn43_N' (le_of_lt hθ_pos); linarith only [this]
      have h3 : θ' * Real.log (N' : ℝ) ≤ (105 / 100 : ℝ) * (θ * Real.log (N' : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hθ'_le hlogN'_nn; linarith only [this]
      have hrew3 : (1 - θ') * Real.log (N' : ℝ) = Real.log (N' : ℝ) - θ' * Real.log (N' : ℝ) := by ring
      have hrew4 : (1 - θ) * Real.log (N' : ℝ) = Real.log (N' : ℝ) - θ * Real.log (N' : ℝ) := by ring
      have hθN'_nn : 0 ≤ θ * Real.log (N' : ℝ) := mul_nonneg (le_of_lt hθ_pos) hlogN'_nn
      linarith only [h1, h2, h3, hC_N', hrew3, hrew4, hθN'_nn]
    have h4 := div_le_div_of_nonneg_right hmain (le_of_lt h43_pos)
    have h5 : (m' : ℝ) * Real.log (4 / 3 : ℝ) / Real.log (4 / 3 : ℝ) = (m' : ℝ) := by
      field_simp [ne_of_gt h43_pos]
    have h6 : (1 - θ') * Real.log (N' : ℝ) / Real.log (4 / 3 : ℝ) =
        ((1 - θ') / Real.log (4 / 3 : ℝ)) * Real.log (N' : ℝ) := by ring
    linarith only [h4, h5, h6]
  exact ⟨hN'_odd, m', hm'_le, hdev_m'⟩

/-- Weak-`L²` bulk sum helper for `BadCyl` (identical structure to `TaoFLLN.badSum_pushforward_term5`). -/
private theorem badCyl_pushforward_term5 {w : List ℕ} {θ' η C_IH C_dev : ℝ} {A X n m_mix : ℕ}
    (hCIH_pos : 0 < C_IH) (hCdev_nn : 0 ≤ C_dev) (hX_pos : (0 : ℝ) < (X : ℝ))
    (hlogX200 : 200 ≤ Real.log (X : ℝ)) (hn16 : 16 ≤ n) (hm1 : 1 ≤ m_mix)
    (hm_le : (m_mix : ℝ) ≤ Real.log (X : ℝ))
    (hn_le_L5 : (n : ℝ) ≤ (Real.log (X : ℝ) / Real.log 2) / 5)
    (hCdev_1 : C_dev * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * Real.log (X : ℝ))
    (hIH_bound : ∀ Y : ℕ, 2 ≤ Y →
      (((Finset.Icc 1 Y).filter (BadCyl w θ' η)).card : ℝ) ≤
        C_IH * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (2 * A + 6)) :
    (16 * Real.sqrt 2 * (m_mix : ℝ) ^ 2 * ((m_mix : ℝ) ^ (A + 2)) / Real.sqrt (n : ℝ)) *
      ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C_dev * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
          (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C_dev * Real.sqrt (n : ℝ)),
        ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
            (fun M : ℕ => BadCyl w θ' η M ∧ targetScale n S X / 2 < (M : ℝ) ∧
              (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
      (24 * ((2 : ℝ) ^ (2 * A + 7) * C_IH)) / (Real.log (X : ℝ)) ^ (A + 1) := by
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := log_two_gt_069_be
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070_be
  have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2_lo]
  have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter_be
  have h43_le : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := log_four_thirds_le_third_be
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX200]
  have hm_pos : (0 : ℝ) < (m_mix : ℝ) := Nat.cast_pos.mpr hm1
  set L : ℝ := Real.log (X : ℝ) / Real.log 2
  have hL_le : L ≤ (100 / 69 : ℝ) * Real.log (X : ℝ) := by
    dsimp only [L]; rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_lo, hlogX_pos]
  set Smax : ℕ := ⌊2 * (n : ℝ) + C_dev * Real.sqrt (n : ℝ)⌋₊
  set goodS : Finset ℕ :=
    (Finset.range (Smax + 1)).filter
      (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C_dev * Real.sqrt (n : ℝ))
  have hterm5_per_S : ∀ S ∈ goodS,
      ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
          (fun M : ℕ => BadCyl w θ' η M ∧ targetScale n S X / 2 < (M : ℝ) ∧
            (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
        ((2 : ℝ) ^ (2 * A + 7) * C_IH) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by
    intro S hS
    have hS_dev : |(S : ℝ) - 2 * (n : ℝ)| ≤ C_dev * Real.sqrt (n : ℝ) :=
      (Finset.mem_filter.mp hS).2
    set YS : ℝ := targetScale n S X
    have hYS_pos : 0 < YS := by unfold YS targetScale; positivity
    have hlogYS_eq : Real.log YS =
        Real.log (X : ℝ) - (n : ℝ) * Real.log (4 / 3 : ℝ) -
          ((S : ℝ) - 2 * (n : ℝ)) * Real.log 2 := by
      unfold YS targetScale
      rw [Real.log_mul (by positivity) (ne_of_gt hX_pos),
        Real.log_div (by positivity) (by positivity),
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
        Real.log_pow, Real.log_pow, log_four_thirds_eq_be]
      ring
    have hn_43_le : (n : ℝ) * Real.log (4 / 3 : ℝ) ≤ (1 / 10 : ℝ) * Real.log (X : ℝ) := by
      have h1 : (n : ℝ) ≤ (20 / 69 : ℝ) * Real.log (X : ℝ) := by linarith only [hn_le_L5, hL_le]
      have h2 := mul_le_mul h1 h43_le (by linarith only [h43_gt]) (by positivity)
      linarith only [h2, hlogX_pos]
    have hlogYS_ge : Real.log (X : ℝ) / 2 ≤ Real.log YS := by
      have hS_ub : ((S : ℝ) - 2 * (n : ℝ)) * Real.log 2 ≤ C_dev * Real.sqrt (n : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (abs_le.mp hS_dev).2 (le_of_lt hlog2_pos)
      have hC_l2 : C_dev * Real.sqrt (n : ℝ) * Real.log 2 ≤ (1 / 200 : ℝ) * Real.log (X : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left (le_of_lt hlog2_hi)
          (mul_nonneg hCdev_nn (Real.sqrt_nonneg (n : ℝ)))
        linarith only [h1, hCdev_1, hlogX_pos]
      linarith only [hlogYS_eq, hn_43_le, hS_ub, hC_l2, hlogX_pos]
    have hYS_ge4 : 4 ≤ YS := by
      have hlog4 : Real.log (4 : ℝ) ≤ Real.log YS := by
        have h1 : Real.log (4 : ℝ) ≤ 3 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith only [this]
        linarith only [h1, hlogYS_ge, hlogX200]
      exact (Real.log_le_log_iff (by norm_num) hYS_pos).mp hlog4
    set Ynat : ℕ := ⌊2 * YS⌋₊
    have hYnat_ge_YS : YS ≤ (Ynat : ℝ) := by
      have h := Nat.lt_floor_add_one (2 * YS); linarith only [h, hYS_ge4]
    have hYnat_le_2YS : (Ynat : ℝ) ≤ 2 * YS := Nat.floor_le (by positivity)
    have hYnat2 : 2 ≤ Ynat := by
      have : (2 : ℝ) ≤ (Ynat : ℝ) := by linarith only [hYnat_ge_YS, hYS_ge4]
      exact_mod_cast this
    have hsubM :
        (Finset.range (Ynat + 1)).filter
          (fun M : ℕ => BadCyl w θ' η M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS) ⊆
        (Finset.Icc 1 Ynat).filter (BadCyl w θ' η) := by
      intro M hM
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hM ⊢
      have hM1 : 1 ≤ M := by
        have : (1 : ℝ) < (M : ℝ) := by linarith only [hM.2.2.1, hYS_ge4]
        exact_mod_cast le_of_lt this
      exact ⟨⟨hM1, by omega⟩, hM.2.1⟩
    have hcard_le :
        (((Finset.range (Ynat + 1)).filter
            (fun M : ℕ => BadCyl w θ' η M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) ≤
          C_IH * (Ynat : ℝ) / (Real.log (Ynat : ℝ)) ^ (2 * A + 6) := by
      have h1 : (((Finset.range (Ynat + 1)).filter
            (fun M : ℕ => BadCyl w θ' η M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) ≤
          (((Finset.Icc 1 Ynat).filter (BadCyl w θ' η)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubM
      exact le_trans h1 (hIH_bound Ynat hYnat2)
    have hlogYnat_ge : Real.log (X : ℝ) / 2 ≤ Real.log (Ynat : ℝ) :=
      le_trans hlogYS_ge (Real.log_le_log hYS_pos hYnat_ge_YS)
    have hpow_Ynat : (Real.log (X : ℝ) / 2) ^ (2 * A + 6) ≤ (Real.log (Ynat : ℝ)) ^ (2 * A + 6) :=
      pow_le_pow_left₀ (by positivity) hlogYnat_ge (2 * A + 6)
    have hYnat_div : (Ynat : ℝ) / YS ≤ 2 := (div_le_iff₀ hYS_pos).mpr hYnat_le_2YS
    calc
      ((((Finset.range (Ynat + 1)).filter
            (fun M : ℕ => BadCyl w θ' η M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) / YS)
          ≤ (C_IH * (Ynat : ℝ) / (Real.log (Ynat : ℝ)) ^ (2 * A + 6)) / YS :=
            div_le_div_of_nonneg_right hcard_le (le_of_lt hYS_pos)
      _ = C_IH * ((Ynat : ℝ) / YS) / (Real.log (Ynat : ℝ)) ^ (2 * A + 6) := by ring
      _ ≤ (C_IH * 2) / (Real.log (Ynat : ℝ)) ^ (2 * A + 6) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYnat_div (le_of_lt hCIH_pos))
              (by positivity)
      _ ≤ (C_IH * 2) / (Real.log (X : ℝ) / 2) ^ (2 * A + 6) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_Ynat
      _ = ((2 : ℝ) ^ (2 * A + 7) * C_IH) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by
            rw [div_pow, div_div_eq_mul_div, show 2 * A + 7 = (2 * A + 6) + 1 by omega, pow_succ]
            ring
  have hsum_S :
      ∑ S ∈ goodS,
          ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
              (fun M : ℕ => BadCyl w θ' η M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
        (goodS.card : ℝ) * (((2 : ℝ) ^ (2 * A + 7) * C_IH) / (Real.log (X : ℝ)) ^ (2 * A + 6)) := by
    refine le_trans (Finset.sum_le_sum hterm5_per_S) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hgoodS_le : (goodS.card : ℝ) ≤ Real.log (X : ℝ) := by
    have hcard_nat : goodS.card ≤ Smax + 1 := by
      simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.range (Smax + 1)))
    have hcard_R : (goodS.card : ℝ) ≤ (Smax : ℝ) + 1 := by exact_mod_cast hcard_nat
    have hSmax_le : (Smax : ℝ) ≤ 2 * (n : ℝ) + C_dev * Real.sqrt (n : ℝ) :=
      Nat.floor_le (by positivity)
    linarith only [hcard_R, hSmax_le, hn_le_L5, hL_le, hCdev_1, hlogX200]
  have hpref_le :
      16 * Real.sqrt 2 * (m_mix : ℝ) ^ 2 * ((m_mix : ℝ) ^ (A + 2)) / Real.sqrt (n : ℝ) ≤
        24 * (Real.log (X : ℝ)) ^ (A + 4) := by
    have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      have hsq : (Real.sqrt 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [hsq, Real.sqrt_nonneg 2]
    have hsq_n : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
    have hm_pow : (m_mix : ℝ) ^ 2 * (m_mix : ℝ) ^ (A + 2) ≤ (Real.log (X : ℝ)) ^ (A + 4) := by
      have heq : (m_mix : ℝ) ^ 2 * (m_mix : ℝ) ^ (A + 2) = (m_mix : ℝ) ^ (A + 4) := by
        rw [← pow_add]; congr 1; omega
      rw [heq]; exact pow_le_pow_left₀ (le_of_lt hm_pos) hm_le (A + 4)
    have hnum : 16 * Real.sqrt 2 * (m_mix : ℝ) ^ 2 * (m_mix : ℝ) ^ (A + 2) ≤
        24 * (Real.log (X : ℝ)) ^ (A + 4) := by
      have h16 : 16 * Real.sqrt 2 ≤ 24 := by linarith only [hrt2]
      have h1 := mul_le_mul h16 hm_pow (by positivity) (by norm_num)
      have hrew : 16 * Real.sqrt 2 * (m_mix : ℝ) ^ 2 * (m_mix : ℝ) ^ (A + 2) =
          (16 * Real.sqrt 2) * ((m_mix : ℝ) ^ 2 * (m_mix : ℝ) ^ (A + 2)) := by ring
      linarith only [h1, hrew]
    exact le_trans (div_le_self (by positivity) hsq_n) hnum
  have hcomb_S :
      (24 * (Real.log (X : ℝ)) ^ (A + 4)) *
          (Real.log (X : ℝ) * (((2 : ℝ) ^ (2 * A + 7) * C_IH) / (Real.log (X : ℝ)) ^ (2 * A + 6))) =
        (24 * ((2 : ℝ) ^ (2 * A + 7) * C_IH)) / (Real.log (X : ℝ)) ^ (A + 1) := by
    have hexp : (Real.log (X : ℝ)) ^ (2 * A + 6) =
        (Real.log (X : ℝ)) ^ (A + 4) * Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [hexp]; field_simp [ne_of_gt hlogX_pos]
  have hsum_nn : 0 ≤ ∑ S ∈ goodS,
      ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
          (fun M : ℕ => BadCyl w θ' η M ∧ targetScale n S X / 2 < (M : ℝ) ∧
            (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) :=
    Finset.sum_nonneg fun S _ => div_nonneg (Nat.cast_nonneg _) (by unfold targetScale; positivity)
  calc
    (16 * Real.sqrt 2 * (m_mix : ℝ) ^ 2 * (m_mix : ℝ) ^ (A + 2) / Real.sqrt (n : ℝ)) *
        ∑ S ∈ goodS,
          ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
              (fun M : ℕ => BadCyl w θ' η M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X)
        ≤ (24 * (Real.log (X : ℝ)) ^ (A + 4)) *
            (Real.log (X : ℝ) * (((2 : ℝ) ^ (2 * A + 7) * C_IH) / (Real.log (X : ℝ)) ^ (2 * A + 6))) :=
          mul_le_mul hpref_le
            (le_trans hsum_S (mul_le_mul_of_nonneg_right hgoodS_le (by positivity)))
            hsum_nn (by positivity)
    _ = (24 * ((2 : ℝ) ^ (2 * A + 7) * C_IH)) / (Real.log (X : ℝ)) ^ (A + 1) := hcomb_S

/-- Single-block weak-`L²` pushforward step for `BadCyl`. -/
private theorem badCyl_pushforward_step {w : List ℕ} (hL : 1 ≤ w.length) (hpos : ∀ v ∈ w, 1 ≤ v)
    {θ η : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 19 / 20) (hη : 0 < η) (A : ℕ)
    (hIH : ∃ C_IH : ℝ, 0 < C_IH ∧ ∀ Y : ℕ, 2 ≤ Y →
      (((Finset.Icc 1 Y).filter (BadCyl w (min (19 / 20 : ℝ) ((105 / 100 : ℝ) * θ)) η)).card : ℝ) ≤
        C_IH * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (2 * A + 6)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (BadCyl w θ η)).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  set θ' : ℝ := min (19 / 20 : ℝ) ((105 / 100 : ℝ) * θ)
  rcases hIH with ⟨C_IH, hCIH_pos, hIH_bound⟩
  obtain ⟨C_tot, hCtot_pos, hosc_tot⟩ := sum_osc3_syrSumWeight_superpoly (A + 2)
  set μ : ℝ := min η θ
  have hμ_pos : 0 < μ := lt_min hη hθ_pos
  obtain ⟨X_blk, hX_blk100, C_blk, hC_blk_pos, hblk⟩ :=
    single_block_cyl_bundle w hL hpos A hμ_pos
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := log_two_gt_069_be
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070_be
  have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2_lo]
  set C_osc : ℝ := (2 * C_tot + 4) * (32 : ℝ) ^ (A + 2)
  set C_bulk : ℝ := 24 * ((2 : ℝ) ^ (2 * A + 7) * C_IH)
  set C_d : ℝ := 2 * C_blk + C_osc + C_bulk
  apply prefix_superpoly_of_dyadic_odd_be (fun _ h => h.1) (by positivity : 0 < C_d)
    (X₀ := X_blk) (by omega)
  intro X hX
  have hX100 : 100 ≤ X := le_trans hX_blk100 hX
  have hX16 : 16 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hblk X hX with
    ⟨hlogX200, hn16, hCsum_nn, _, hCsum_mu, hCcyl_mu, h8_pow, hweak_12, hcyl_tail⟩
  set L : ℝ := Real.log (X : ℝ) / Real.log 2
  set n : ℕ := ⌊L / 5⌋₊
  set C_sum : ℝ := Real.sqrt (12 * ((A + 2 : ℕ) : ℝ) * Real.log (n : ℝ))
  set C_cyl : ℝ := Real.sqrt (8 * (w.length : ℝ) * ((A + 2 : ℕ) : ℝ) * Real.log (n : ℝ))
  set m_mix : ℕ := n / 4
  have hm1 : 1 ≤ m_mix := by dsimp only [m_mix]; omega
  have h2mn : 2 * m_mix ≤ n := by dsimp only [m_mix]; omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX200]
  have hL_ge : (10 / 7 : ℝ) * Real.log (X : ℝ) ≤ L := by
    dsimp only [L]; rw [le_div_iff₀ hlog2_pos]; nlinarith only [hlog2_hi, hlogX_pos]
  have hL_le : L ≤ (100 / 69 : ℝ) * Real.log (X : ℝ) := by
    dsimp only [L]; rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_lo, hlogX_pos]
  have hn_le_L5 : (n : ℝ) ≤ L / 5 := Nat.floor_le (by positivity)
  have hn_gt_L5 : L / 5 - 1 < (n : ℝ) := by have := Nat.lt_floor_add_one (L / 5); linarith only [this]
  have hn_ge_quarter : Real.log (X : ℝ) / 4 ≤ (n : ℝ) := by linarith only [hL_ge, hn_gt_L5, hlogX200]
  have hn_le_logX : (n : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hL_le, hn_le_L5, hlogX200]
  have hm_ge : Real.log (X : ℝ) / 32 ≤ (m_mix : ℝ) := by
    have hnat : n ≤ 4 * m_mix + 3 := by dsimp only [m_mix]; omega
    have hR : (n : ℝ) ≤ 4 * (m_mix : ℝ) + 3 := by exact_mod_cast hnat
    linarith only [hR, hn_ge_quarter, hlogX200]
  have hm_le : (m_mix : ℝ) ≤ Real.log (X : ℝ) := by
    have : (m_mix : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    linarith only [this, hn_le_logX]
  have hm_pos : (0 : ℝ) < (m_mix : ℝ) := Nat.cast_pos.mpr hm1
  set Λ : ℝ := (m_mix : ℝ) ^ (A + 2)
  have hΛ1 : 1 ≤ Λ := one_le_pow₀ (by exact_mod_cast hm1)
  let E_cyl_blk : ℕ → Prop := fun N =>
    ∃ j ≤ n, C_cyl * Real.sqrt (n : ℝ) < |(cylCount w j N : ℝ) - cylWeight w * (j : ℝ)|
  let E_in : ℕ → Prop := fun N => BadCyl w θ η N ∧ ¬ E_cyl_blk N
  have hsplit_card :
      (((dyadicOdd X).filter (BadCyl w θ η)).card : ℝ) / ((X : ℝ) / 4) ≤
        (((dyadicOdd X).filter E_cyl_blk).card : ℝ) / ((X : ℝ) / 4) +
        (((dyadicOdd X).filter E_in).card : ℝ) / ((X : ℝ) / 4) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsub : (dyadicOdd X).filter (BadCyl w θ η) ⊆
        (dyadicOdd X).filter E_cyl_blk ∪ (dyadicOdd X).filter E_in := by
      intro N hN
      simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
      by_cases hb : E_cyl_blk N
      · exact Or.inl ⟨hN.1, hb⟩
      · exact Or.inr ⟨hN.1, hN.2, hb⟩
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hstep : ∀ N ∈ dyadicOdd X, E_in N →
      |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| ≤ C_sum * Real.sqrt (n : ℝ) →
      BadCyl w θ' η (syracuseIter n N) :=
    fun N hN ⟨hBad, hnot⟩ hdev_n =>
      badCyl_pushforward_hstep hθ_pos hθ_lt hη hX16 hlogX200 hn16 hCsum_nn rfl hCsum_mu hCcyl_mu
        h8_pow hN hBad hnot hdev_n
  set Smax : ℕ := ⌊2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)⌋₊
  have hosc_bound := hosc_tot m_mix n (Smax + 1) hm1 (by omega)
  have hweak := syr_pushforward_dyadic_weakL2_bound (E_in := E_in) (E_out := BadCyl w θ' η)
    hm1 h2mn hCsum_nn hX16 hΛ1 h8_pow hstep hosc_bound
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hlogX200]
  have hpow_log_mono : (Real.log (X : ℝ)) ^ (A + 1) ≤ (Real.log (X : ℝ)) ^ (A + 2) :=
    pow_le_pow_right₀ hlogX_ge1 (by omega)
  have hweak_34 :
      2 * (C_tot * (m_mix : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) + 4 * (m_mix : ℝ) / Λ ≤
        C_osc / (Real.log (X : ℝ)) ^ (A + 1) := by
    have hm_pow2 : (Real.log (X : ℝ) / 32) ^ (A + 2) ≤ (m_mix : ℝ) ^ (A + 2) :=
      pow_le_pow_left₀ (by positivity) hm_ge (A + 2)
    have hm_pow1 : (Real.log (X : ℝ) / 32) ^ (A + 1) ≤ (m_mix : ℝ) ^ (A + 1) :=
      pow_le_pow_left₀ (by positivity) hm_ge (A + 1)
    have hterm3 : 2 * (C_tot * (m_mix : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) ≤
        2 * C_tot * (32 : ℝ) ^ (A + 2) / (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [Real.rpow_neg (le_of_lt hm_pos), Real.rpow_natCast, ← div_eq_mul_inv]
      have h1 : 2 * (C_tot / (m_mix : ℝ) ^ (A + 2)) = (2 * C_tot) / (m_mix : ℝ) ^ (A + 2) := by ring
      rw [h1]
      have h2 : (2 * C_tot) / (m_mix : ℝ) ^ (A + 2) ≤
          (2 * C_tot) / (Real.log (X : ℝ) / 32) ^ (A + 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hm_pow2
      have hrew : (2 * C_tot) / (Real.log (X : ℝ) / 32) ^ (A + 2) =
          2 * C_tot * (32 : ℝ) ^ (A + 2) / (Real.log (X : ℝ)) ^ (A + 2) := by
        rw [div_pow, div_div_eq_mul_div]
      rw [hrew] at h2
      exact le_trans h2 (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_log_mono)
    have hterm4 : 4 * (m_mix : ℝ) / Λ ≤ 4 * (32 : ℝ) ^ (A + 2) / (Real.log (X : ℝ)) ^ (A + 1) := by
      have hrew : 4 * (m_mix : ℝ) / Λ = 4 / (m_mix : ℝ) ^ (A + 1) := by
        dsimp only [Λ]; rw [show A + 2 = (A + 1) + 1 by omega, pow_succ]
        field_simp [ne_of_gt hm_pos]
      rw [hrew]
      have h1 : 4 / (m_mix : ℝ) ^ (A + 1) ≤ 4 / (Real.log (X : ℝ) / 32) ^ (A + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hm_pow1
      have hrew2 : 4 / (Real.log (X : ℝ) / 32) ^ (A + 1) =
          4 * (32 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1) := by
        rw [div_pow, div_div_eq_mul_div]
      rw [hrew2] at h1
      have h32_mono : (32 : ℝ) ^ (A + 1) ≤ (32 : ℝ) ^ (A + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact le_trans h1 (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h32_mono (by norm_num : (0 : ℝ) ≤ 4)) (by positivity))
    have hsum_osc :
        2 * C_tot * (32 : ℝ) ^ (A + 2) / (Real.log (X : ℝ)) ^ (A + 1) +
          4 * (32 : ℝ) ^ (A + 2) / (Real.log (X : ℝ)) ^ (A + 1) =
        C_osc / (Real.log (X : ℝ)) ^ (A + 1) := by dsimp only [C_osc]; ring
    linarith only [hterm3, hterm4, hsum_osc]
  have hCsum_1 : C_sum * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * Real.log (X : ℝ) := by
    have h1 : μ ≤ 1 := le_trans (min_le_right η θ) (by linarith only [hθ_lt])
    have h2 : μ * Real.log (X : ℝ) ≤ 1 * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hlogX_pos)
    have hrew : (1 / 200 : ℝ) * μ * Real.log (X : ℝ) = (1 / 200 : ℝ) * (μ * Real.log (X : ℝ)) := by ring
    linarith only [hCsum_mu, h2, hrew]
  have hweak_5 := badCyl_pushforward_term5 hCIH_pos hCsum_nn hX_pos hlogX200 hn16 hm1 hm_le
    hn_le_L5 hCsum_1 hIH_bound
  have htot_A1 :
      (((dyadicOdd X).filter (BadCyl w θ η)).card : ℝ) / ((X : ℝ) / 4) ≤
        C_d / (Real.log (X : ℝ)) ^ (A + 1) := by
    have hsum_d :
        C_blk / (Real.log (X : ℝ)) ^ (A + 1) +
          (C_blk / (Real.log (X : ℝ)) ^ (A + 1) + C_osc / (Real.log (X : ℝ)) ^ (A + 1) +
            C_bulk / (Real.log (X : ℝ)) ^ (A + 1)) =
        C_d / (Real.log (X : ℝ)) ^ (A + 1) := by dsimp only [C_d]; ring
    have h1 : (((dyadicOdd X).filter E_cyl_blk).card : ℝ) / ((X : ℝ) / 4) ≤
        C_blk / (Real.log (X : ℝ)) ^ (A + 1) := by
      refine le_trans (le_of_eq ?_) hcyl_tail
      congr 2
    have h2 : (((dyadicOdd X).filter E_in).card : ℝ) / ((X : ℝ) / 4) ≤
        C_blk / (Real.log (X : ℝ)) ^ (A + 1) + C_osc / (Real.log (X : ℝ)) ^ (A + 1) +
          C_bulk / (Real.log (X : ℝ)) ^ (A + 1) := by
      dsimp only [Smax, Λ, C_bulk] at hweak_12 hweak_5 hweak
      have hweak' : (((dyadicOdd X).filter E_in).card : ℝ) / ((X : ℝ) / 4) ≤
          2 * (Real.exp (-(C_sum ^ 2 / 12)) + Real.exp (-(C_sum * Real.sqrt (n : ℝ) / 6))) +
            (4 * (2 : ℝ) ^ ⌊2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)⌋₊ + 4) / (X : ℝ) +
            2 * (C_tot * (m_mix : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) + 4 * (m_mix : ℝ) / (m_mix : ℝ) ^ (A + 2) +
            16 * Real.sqrt 2 * (m_mix : ℝ) ^ 2 * (m_mix : ℝ) ^ (A + 2) / Real.sqrt (n : ℝ) *
              ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C_sum * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
                  (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C_sum * Real.sqrt (n : ℝ)),
                ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                    (fun M : ℕ => BadCyl w θ' η M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                      (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) := by
        refine le_trans (le_of_eq ?_) hweak
        congr 2; exact congrArg Finset.card (by ext N; simp only [Finset.mem_filter])
      linarith only [hweak', hweak_12, hweak_34, hweak_5]
    linarith only [hsplit_card, h1, h2, hsum_d]
  have hpow_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 1) :=
    pow_le_pow_right₀ hlogX_ge1 (by omega)
  exact le_trans htot_A1 (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le)

/-- **Master Scale-Invariant Cylinder FLLN on Odd Integers (`syracuse_cyl_flln_odd_superpoly`)**:
for every nonempty positive word `w`, `ε ∈ (0, 1)`, `η > 0`, and `A : ℕ`, there exists `C > 0`
such that for all `X ≥ 2`, `#{N ∈ [1, X] | BadCyl w ε η N} ≤ C * X / (Real.log X)^A`. -/
theorem syracuse_cyl_flln_odd_superpoly {w : List ℕ} (hL : 1 ≤ w.length)
    (hpos : ∀ v ∈ w, 1 ≤ v) {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (BadCyl w ε η)).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  have hind : ∀ r : ℕ, ∀ (θ : ℝ), (19 / 20 : ℝ) * (100 / 105 : ℝ) ^ r ≤ θ →
      ∀ A' : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        (((Finset.Icc 1 X).filter (BadCyl w θ η)).card : ℝ) ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ A' := by
    intro r
    induction r with
    | zero =>
      intro θ hθ A'
      simp only [pow_zero, mul_one] at hθ
      obtain ⟨C, hC, hbase⟩ := badCyl_base_19_20 hL hpos hη A'
      refine ⟨C, hC, fun X hX => le_trans ?_ (hbase X hX)⟩
      exact_mod_cast Finset.card_le_card (fun N hN => by
        simp only [Finset.mem_filter] at hN ⊢
        exact ⟨hN.1, badCyl_mono_theta hθ hN.2⟩)
    | succ r ih =>
      intro θ hθ A'
      by_cases h19 : 19 / 20 ≤ θ
      · obtain ⟨C, hC, hbase⟩ := badCyl_base_19_20 hL hpos hη A'
        refine ⟨C, hC, fun X hX => le_trans ?_ (hbase X hX)⟩
        exact_mod_cast Finset.card_le_card (fun N hN => by
          simp only [Finset.mem_filter] at hN ⊢
          exact ⟨hN.1, badCyl_mono_theta h19 hN.2⟩)
      · push Not at h19
        have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) hθ
        apply badCyl_pushforward_step hL hpos hθ_pos h19 hη A'
        apply ih
        apply le_min
        · exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
        · have h1 : (105 / 100 : ℝ) * ((19 / 20 : ℝ) * (100 / 105 : ℝ) ^ (r + 1)) =
              (19 / 20 : ℝ) * (100 / 105 : ℝ) ^ r := by rw [pow_succ]; ring
          nlinarith
  have hreach : ∃ r : ℕ, (19 / 20 : ℝ) * (100 / 105 : ℝ) ^ r ≤ ε := by
    have ht : Filter.Tendsto (fun r : ℕ => (19 / 20 : ℝ) * (100 / 105 : ℝ) ^ r) Filter.atTop (nhds 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 100 / 105) (by norm_num : (100 / 105 : ℝ) < 1)
      simpa using h1.const_mul (19 / 20 : ℝ)
    have hev := (tendsto_order.mp ht).2 ε hε0
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨r, hr⟩
    exact ⟨r, le_of_lt (hr r le_rfl)⟩
  rcases hreach with ⟨r, hr⟩
  have _ := hε1
  exact hind r ε hr A

private theorem superpoly_Icc2_of_eventually_be {P : ℕ → ℕ → Prop} [∀ X, DecidablePred (P X)]
    {A X₀ : ℕ} {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hev : ∀ X : ℕ, X₀ ≤ X →
      (((Finset.Icc 2 X).filter (P X)).card : ℝ) ≤ C₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (P X)).card : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  set C : ℝ := max C₀ ((Real.log ((max 2 X₀ : ℕ) : ℝ)) ^ A + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  by_cases hbig : X₀ ≤ X
  · exact le_trans (hev X hbig)
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg X))
        (by positivity))
  · have hX_le : X ≤ max 2 X₀ := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hlog_le : Real.log (X : ℝ) ≤ Real.log ((max 2 X₀ : ℕ) : ℝ) :=
      Real.log_le_log hX_pos (Nat.cast_le.mpr hX_le)
    have hpow_le : (Real.log (X : ℝ)) ^ A ≤ C := by
      have h1 : (Real.log (X : ℝ)) ^ A ≤ (Real.log ((max 2 X₀ : ℕ) : ℝ)) ^ A :=
        pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le A
      exact le_trans h1 (le_trans (by linarith) (le_max_right C₀ _))
    have hcard_le : (((Finset.Icc 2 X).filter (P X)).card : ℝ) ≤ (X : ℝ) := by
      have h1 : ((Finset.Icc 2 X).filter (P X)).card ≤ (Finset.Icc 2 X).card :=
        Finset.card_filter_le _ _
      rw [Nat.card_Icc] at h1
      exact_mod_cast (by omega : ((Finset.Icc 2 X).filter (P X)).card ≤ X)
    have hdiv : (X : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hX_pos)).trans_eq (mul_comm _ _)
    exact le_trans hcard_le hdiv

private theorem add_sqrt_le_div_log_pow_be (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      1 + Real.sqrt (X : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨X₀, hX₀, hpow⟩ := log_pow_le_rpow_be A (α := 1 / 2) (by norm_num)
  set C : ℝ := max 2 (2 * (Real.log ((max 2 X₀ : ℕ) : ℝ)) ^ A + 1)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun X hX => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have h1_le_sq : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ X))
  by_cases hbig : X₀ ≤ X
  · have hlp := hpow X hbig
    rw [← Real.sqrt_eq_rpow] at hlp
    rw [le_div_iff₀ (pow_pos hlogX_pos A)]
    have h1 : (1 + Real.sqrt (X : ℝ)) * (Real.log (X : ℝ)) ^ A ≤
        2 * Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := by
      have hsq : 1 + Real.sqrt (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by linarith
      exact mul_le_mul hsq hlp (by positivity) (by positivity)
    rw [mul_assoc, Real.mul_self_sqrt (le_of_lt hX_pos)] at h1
    have hC2 : 2 ≤ C := le_max_left _ _
    nlinarith
  · have hX_le : X ≤ max 2 X₀ := by omega
    have hlog_le : Real.log (X : ℝ) ≤ Real.log ((max 2 X₀ : ℕ) : ℝ) :=
      Real.log_le_log hX_pos (Nat.cast_le.mpr hX_le)
    have hpow_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log ((max 2 X₀ : ℕ) : ℝ)) ^ A :=
      pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le A
    have hsq_le_X : 1 + Real.sqrt (X : ℝ) ≤ 2 * (X : ℝ) := by
      have hsqX : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
        rw [Real.sqrt_le_left (le_of_lt hX_pos)]
        have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
        nlinarith
      linarith
    rw [le_div_iff₀ (pow_pos hlogX_pos A)]
    have hC_ge : 2 * (Real.log ((max 2 X₀ : ℕ) : ℝ)) ^ A ≤ C :=
      le_trans (by linarith) (le_max_right _ _)
    have hmul : (1 + Real.sqrt (X : ℝ)) * (Real.log (X : ℝ)) ^ A ≤
        2 * (X : ℝ) * (Real.log ((max 2 X₀ : ℕ) : ℝ)) ^ A :=
      mul_le_mul hsq_le_X hpow_le (by positivity) (by positivity)
    nlinarith

private theorem log_le_two_sqrt_be {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ 2 * Real.sqrt t := by
  have ht_pos : 0 < t := by linarith
  have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t := by
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)]
  rw [Real.sqrt_eq_rpow, Real.log_rpow ht_pos] at h1
  rw [Real.sqrt_eq_rpow]
  linarith

/-- Lifting `BadCyl` from odd integers to ALL `n ∈ Icc 2 X` via `twoVal n = O(log log X)`. -/
theorem syracuse_cyl_flln_all_superpoly {w : List ℕ} (hL : 1 ≤ w.length)
    (hpos : ∀ v ∈ w, 1 ≤ v) {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
        (twoVal n : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 ∧
        ∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
          |(cylCount w m (stripTwos n) : ℝ) - cylWeight w * (m : ℝ)| ≤ η * Real.log (n : ℝ)))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C_odd, hCodd_pos, hodd_cyl⟩ :=
    syracuse_cyl_flln_odd_superpoly hL hpos (ε := ε / 2) (η := η) (by linarith) (by linarith) hη A
  obtain ⟨C_sq, hCsq_pos, hsq⟩ := add_sqrt_le_div_log_pow_be A
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069_be
  have hlog2_hi : Real.log 2 < 7 / 10 := log_two_lt_070_be
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter_be
  set K_a : ℝ := ((A + 1 : ℕ) : ℝ)
  set c_eps : ℝ := min (1 / 12 : ℝ) (ε / 16)
  have hc_eps_pos : 0 < c_eps := lt_min (by norm_num) (by positivity)
  set L_thr : ℝ := max 100 ((4 * (K_a + 1) / c_eps + 1) ^ 2)
  set X₀ : ℕ := max 100 (⌈Real.exp L_thr⌉₊ + 1)
  set C₀ : ℝ := C_sq + 2 + 2 * (3 : ℝ) ^ A * C_odd
  refine superpoly_Icc2_of_eventually_be
    (P := fun X n => ¬ (
      Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
      (twoVal n : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 ∧
      ∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
        |(cylCount w m (stripTwos n) : ℝ) - cylWeight w * (m : ℝ)| ≤ η * Real.log (n : ℝ)))
    (A := A) (X₀ := X₀) (C₀ := C₀) (by positivity) (fun X hX => ?_)
  have hX100 : 100 ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_ge_thr : L_thr ≤ Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp L_thr⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h3 := Real.log_le_log (Real.exp_pos L_thr) h2
    rwa [Real.log_exp] at h3
  have hlogX_100 : 100 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge_thr
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hloglog_pos : 0 < Real.log (Real.log (X : ℝ)) := Real.log_pos (by linarith)
  set a₀ : ℕ := ⌈K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2)⌉₊ + 1
  have ha0_log2 : (a₀ : ℝ) * Real.log 2 ≤ c_eps * Real.log (X : ℝ) := by
    have hceil_lt : (⌈K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2)⌉₊ : ℝ) <
        K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have ha0_lt : (a₀ : ℝ) * Real.log 2 ≤ K_a * Real.log (Real.log (X : ℝ)) + 2 * Real.log 2 := by
      have h1 : (a₀ : ℝ) ≤ K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 2 := by
        dsimp only [a₀]; push_cast; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2_pos)
      have hrew : (K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 2) * Real.log 2 =
          K_a * Real.log (Real.log (X : ℝ)) + 2 * Real.log 2 := by
        field_simp [ne_of_gt hlog2_pos]
      linarith
    have hloglog_le : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) :=
      log_le_two_sqrt_be (by linarith)
    have hsq_ge : 4 * (K_a + 1) / c_eps ≤ Real.sqrt (Real.log (X : ℝ)) := by
      have h1 : (4 * (K_a + 1) / c_eps + 1) ^ 2 ≤ Real.log (X : ℝ) :=
        le_trans (le_max_right _ _) hlogX_ge_thr
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by positivity)] at h2
      linarith
    have hsq_mul : 4 * (K_a + 1) * Real.sqrt (Real.log (X : ℝ)) ≤ c_eps * Real.log (X : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hsq_ge (le_of_lt hc_eps_pos)
      have hrew : c_eps * (4 * (K_a + 1) / c_eps) = 4 * (K_a + 1) := by
        field_simp [ne_of_gt hc_eps_pos]
      rw [hrew] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log (X : ℝ)))
      rw [mul_assoc c_eps, Real.mul_self_sqrt (le_of_lt hlogX_pos)] at h2
      exact h2
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hK_nn : 0 ≤ K_a := by positivity
    nlinarith
  let Bad := (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
    Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
    (twoVal n : ℝ) ≤ K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 ∧
    ∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
      |(cylCount w m (stripTwos n) : ℝ) - cylWeight w * (m : ℝ)| ≤ η * Real.log (n : ℝ)))
  let B1 := (Finset.Icc 2 X).filter (fun n : ℕ => (n : ℝ) < Real.sqrt (X : ℝ))
  let B2 := (Finset.Icc 2 X).filter (fun n : ℕ => a₀ ≤ twoVal n)
  let B3 := (Finset.Icc 2 X).filter (fun n : ℕ =>
    Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧ twoVal n < a₀ ∧ BadCyl w (ε / 2) η (stripTwos n))
  have hsub : Bad ⊆ B1 ∪ B2 ∪ B3 := by
    intro n hn
    simp only [Bad, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h1 : (n : ℝ) < Real.sqrt (X : ℝ)
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, h1⟩))
    · push Not at h1
      by_cases h2 : a₀ ≤ twoVal n
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, h2⟩))
      · push Not at h2
        right
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, h1, h2, ?_⟩
        have htv_ok : (twoVal n : ℝ) ≤ K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 := by
          have hle : twoVal n ≤ ⌈K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2)⌉₊ := by
            dsimp only [a₀] at h2; omega
          have hlt := Nat.ceil_lt_add_one (by positivity :
            0 ≤ K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2))
          have hR : (twoVal n : ℝ) ≤ (⌈K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2)⌉₊ : ℝ) :=
            Nat.cast_le.mpr hle
          linarith
        have hfail3 : ¬ ∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
            |(cylCount w m (stripTwos n) : ℝ) - cylWeight w * (m : ℝ)| ≤ η * Real.log (n : ℝ) :=
          fun h3 => hn.2 ⟨h1, htv_ok, h3⟩
        push Not at hfail3
        rcases hfail3 with ⟨m, hm_le, hm_dev⟩
        set N := stripTwos n
        have hN_odd : Odd N := Nat.odd_iff.mpr (stripTwos_mod_two (by omega))
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (stripTwos_pos (by omega))
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlogn_ge : Real.log (X : ℝ) / 2 ≤ Real.log (n : ℝ) := by
          have h := Real.log_le_log (Real.sqrt_pos.mpr hX_pos) h1
          rw [Real.sqrt_eq_rpow, Real.log_rpow hX_pos] at h; linarith
        have hlogN_eq : Real.log (N : ℝ) = Real.log (n : ℝ) - (twoVal n : ℝ) * Real.log 2 := by
          have hmul : (2 : ℝ) ^ twoVal n * (N : ℝ) = (n : ℝ) := by
            exact_mod_cast twoVal_mul_stripTwos n
          have h := congrArg Real.log hmul
          rw [Real.log_mul (by positivity) (ne_of_gt hN_pos), Real.log_pow] at h
          linarith
        have hlogN_le_logn : Real.log (N : ℝ) ≤ Real.log (n : ℝ) := by
          have : 0 ≤ (twoVal n : ℝ) * Real.log 2 := by positivity
          linarith
        have htv_log2 : (twoVal n : ℝ) * Real.log 2 ≤ (ε / 8) * Real.log (n : ℝ) := by
          have h1' : (twoVal n : ℝ) ≤ (a₀ : ℝ) := Nat.cast_le.mpr (le_of_lt h2)
          have h2' : (twoVal n : ℝ) * Real.log 2 ≤ c_eps * Real.log (X : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_right h1' (le_of_lt hlog2_pos)) ha0_log2
          have h3' : c_eps ≤ ε / 16 := min_le_right _ _
          nlinarith
        have hm_le_N : m ≤ ⌊((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (N : ℝ)⌋₊ := by
          refine le_trans hm_le (Nat.floor_mono ?_)
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ (le_of_lt h43_pos)
          have hlogN_ge_eps : (1 - ε / 8) * Real.log (n : ℝ) ≤ Real.log (N : ℝ) := by linarith
          have hcoef : 1 - ε ≤ (1 - ε / 2) * (1 - ε / 8) := by nlinarith
          have hmul := mul_le_mul_of_nonneg_left hlogN_ge_eps (by linarith : 0 ≤ 1 - ε / 2)
          nlinarith
        have hdev_N : η * Real.log (N : ℝ) < |(cylCount w m N : ℝ) - cylWeight w * (m : ℝ)| := by
          nlinarith
        exact ⟨hN_odd, m, hm_le_N, hdev_N⟩
  have hcard_union : (Bad.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
    have h1 := le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast h1
  have hB1 : (B1.card : ℝ) ≤ C_sq * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hsub1 : B1 ⊆ Finset.Icc 1 (⌊Real.sqrt (X : ℝ)⌋₊) := by
      intro n hn
      simp only [B1, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨by omega, Nat.le_floor (le_of_lt hn.2)⟩
    have hnat1 : B1.card ≤ ⌊Real.sqrt (X : ℝ)⌋₊ := by
      have h := Finset.card_le_card hsub1; rw [Nat.card_Icc] at h; omega
    have hR1 : (B1.card : ℝ) ≤ 1 + Real.sqrt (X : ℝ) := by
      have h1 : (B1.card : ℝ) ≤ (⌊Real.sqrt (X : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr hnat1
      have h2 : (⌊Real.sqrt (X : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (X : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      linarith
    exact le_trans hR1 (hsq X hX2)
  have hB2 : (B2.card : ℝ) ≤ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hcard_nat : B2.card ≤ X / 2 ^ a₀ := by
      have h1 : B2.card ≤ (Finset.Icc 1 (X / 2 ^ a₀)).card := by
        refine Finset.card_le_card_of_injOn (fun n => n / 2 ^ a₀) ?_ ?_
        · intro n hn
          simp only [B2, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          have hdvd : 2 ^ a₀ ∣ n :=
            dvd_trans (Nat.pow_dvd_pow 2 hn.2) ⟨stripTwos n, (twoVal_mul_stripTwos n).symm⟩
          have hpos' : 1 ≤ n / 2 ^ a₀ := by
            rcases hdvd with ⟨q, hq⟩
            rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos a₀)]
            have : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; omega
            omega
          exact ⟨hpos', Nat.div_le_div_right hn.1.2⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          simp only [B2, Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
          have hd1 : 2 ^ a₀ ∣ n₁ :=
            dvd_trans (Nat.pow_dvd_pow 2 hn₁.2) ⟨stripTwos n₁, (twoVal_mul_stripTwos n₁).symm⟩
          have hd2 : 2 ^ a₀ ∣ n₂ :=
            dvd_trans (Nat.pow_dvd_pow 2 hn₂.2) ⟨stripTwos n₂, (twoVal_mul_stripTwos n₂).symm⟩
          dsimp only at heq
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at h1
    have h2a_ge : (Real.log (X : ℝ)) ^ (A + 1) ≤ (2 : ℝ) ^ a₀ := by
      have hlog : Real.log ((Real.log (X : ℝ)) ^ (A + 1)) ≤ Real.log ((2 : ℝ) ^ a₀) := by
        rw [Real.log_pow, Real.log_pow]
        have hceil : K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) ≤ (a₀ : ℝ) := by
          dsimp only [a₀]
          have h := Nat.le_ceil (K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2))
          push_cast; linarith
        have hmul := mul_le_mul_of_nonneg_right hceil (le_of_lt hlog2_pos)
        have hrew : K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) * Real.log 2 =
            ((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) := by
          dsimp only [K_a]; field_simp [ne_of_gt hlog2_pos]
        linarith
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
    have hdiv_le : ((X / 2 ^ a₀ : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ a₀ := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X (2 ^ a₀)
    have hpow_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [pow_succ]; nlinarith [pow_pos hlogX_pos A]
    have hB2_1 : (B2.card : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
      le_trans (Nat.cast_le.mpr hcard_nat)
        (le_trans hdiv_le (div_le_div_of_nonneg_left (le_of_lt hX_pos) (by positivity)
          (le_trans hpow_le h2a_ge)))
    have hnn : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by positivity
    have h2eq : 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ A = 2 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := by ring
    linarith only [hB2_1, hnn, h2eq]
  have hB3 : (B3.card : ℝ) ≤ 2 * (3 : ℝ) ^ A * C_odd * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hcard_sigma :
        B3.card ≤ ((Finset.range a₀).sigma
          (fun a => (Finset.Icc 1 (X / 2 ^ a)).filter (BadCyl w (ε / 2) η))).card := by
      refine Finset.card_le_card_of_injOn (fun n => (⟨twoVal n, stripTwos n⟩ : Σ _a : ℕ, ℕ)) ?_ ?_
      · intro n hn
        simp only [B3, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_sigma,
          Finset.mem_range] at hn ⊢
        refine ⟨hn.2.2.1, ⟨stripTwos_pos (by omega), ?_⟩, hn.2.2.2⟩
        rw [stripTwos_eq_div]
        exact Nat.div_le_div_right hn.1.2
      · intro n₁ _ n₂ _ heq
        have ha : twoVal n₁ = twoVal n₂ := congrArg Sigma.fst heq
        have hs : stripTwos n₁ = stripTwos n₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        rw [← twoVal_mul_stripTwos n₁, ← twoVal_mul_stripTwos n₂, ha, hs]
    rw [Finset.card_sigma] at hcard_sigma
    have hcast : (B3.card : ℝ) ≤
        ∑ a ∈ Finset.range a₀, (((Finset.Icc 1 (X / 2 ^ a)).filter (BadCyl w (ε / 2) η)).card : ℝ) := by
      exact_mod_cast hcard_sigma
    have hper_a : ∀ a ∈ Finset.range a₀,
        (((Finset.Icc 1 (X / 2 ^ a)).filter (BadCyl w (ε / 2) η)).card : ℝ) ≤
          ((1 / 2 : ℝ) ^ a) * ((3 : ℝ) ^ A * C_odd * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
      intro a ha
      have ha_lt : a < a₀ := Finset.mem_range.mp ha
      set Y := X / 2 ^ a
      have ha_log2 : (a : ℝ) * Real.log 2 ≤ (1 / 12 : ℝ) * Real.log (X : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt ha_lt)) (le_of_lt hlog2_pos))
          (le_trans ha0_log2 (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hlogX_pos)))
      have h2a_le : (2 : ℝ) ^ a ≤ (X : ℝ) ^ ((1 : ℝ) / 12) := by
        have hlog : Real.log ((2 : ℝ) ^ a) ≤ Real.log ((X : ℝ) ^ ((1 : ℝ) / 12)) := by
          rw [Real.log_pow, Real.log_rpow hX_pos]; exact ha_log2
        exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hX_pos _)).mp hlog
      have hY_ge_rpow : (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (Y : ℝ) := by
        have hdiv_ge : (X : ℝ) / (2 : ℝ) ^ a - 1 < (Y : ℝ) := by
          have hnat : X < (Y + 1) * 2 ^ a := by
            dsimp only [Y]
            have h1 := Nat.div_add_mod X (2 ^ a)
            have h2 := Nat.mod_lt X (Nat.two_pow_pos a)
            nlinarith only [h1, h2]
          have hR : (X : ℝ) < ((Y : ℝ) + 1) * (2 : ℝ) ^ a := by exact_mod_cast hnat
          have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ a)).mpr hR
          linarith
        have h1112 : (X : ℝ) ^ ((11 : ℝ) / 12) ≤ (X : ℝ) / (2 : ℝ) ^ a := by
          rw [le_div_iff₀ (by positivity)]
          calc
            (X : ℝ) ^ ((11 : ℝ) / 12) * (2 : ℝ) ^ a
                ≤ (X : ℝ) ^ ((11 : ℝ) / 12) * (X : ℝ) ^ ((1 : ℝ) / 12) :=
                  mul_le_mul_of_nonneg_left h2a_le (by positivity)
            _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
        have hgap : (X : ℝ) ^ ((1 : ℝ) / 3) + 1 ≤ (X : ℝ) ^ ((11 : ℝ) / 12) := by
          have h13_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) :=
            Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
          have h2_le : 2 * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (X : ℝ) ^ ((11 : ℝ) / 12) := by
            have hlog : Real.log (2 * (X : ℝ) ^ ((1 : ℝ) / 3)) ≤ Real.log ((X : ℝ) ^ ((11 : ℝ) / 12)) := by
              rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hX_pos _)),
                Real.log_rpow hX_pos, Real.log_rpow hX_pos]
              linarith
            exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hX_pos _)).mp hlog
          linarith
        linarith
      have hY_ge2 : 2 ≤ Y := by
        have hlog2_le : Real.log 2 ≤ Real.log ((X : ℝ) ^ ((1 : ℝ) / 3)) := by
          rw [Real.log_rpow hX_pos]; linarith
        have h2le := (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hX_pos _)).mp hlog2_le
        have : (2 : ℝ) ≤ (Y : ℝ) := le_trans h2le hY_ge_rpow
        exact_mod_cast this
      have hlogY_ge : Real.log (X : ℝ) / 3 ≤ Real.log (Y : ℝ) := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hY_ge_rpow
        rw [Real.log_rpow hX_pos] at h; linarith
      have hY_le_div : (Y : ℝ) ≤ (X : ℝ) * (1 / 2 : ℝ) ^ a := by
        have hR : (Y : ℝ) * (2 : ℝ) ^ a ≤ (X : ℝ) := by exact_mod_cast Nat.div_mul_le_self X (2 ^ a)
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact hR
      have hpow_log : (Real.log (X : ℝ) / 3) ^ A ≤ (Real.log (Y : ℝ)) ^ A :=
        pow_le_pow_left₀ (by positivity) hlogY_ge A
      calc
        (((Finset.Icc 1 Y).filter (BadCyl w (ε / 2) η)).card : ℝ)
            ≤ C_odd * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A := hodd_cyl Y hY_ge2
        _ ≤ C_odd * ((X : ℝ) * (1 / 2 : ℝ) ^ a) / (Real.log (Y : ℝ)) ^ A :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY_le_div (le_of_lt hCodd_pos))
                (by positivity)
        _ ≤ C_odd * ((X : ℝ) * (1 / 2 : ℝ) ^ a) / (Real.log (X : ℝ) / 3) ^ A :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_log
        _ = ((1 / 2 : ℝ) ^ a) * ((3 : ℝ) ^ A * C_odd * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
              rw [div_pow (Real.log (X : ℝ)) 3 A, div_div_eq_mul_div]; ring
    calc
      (B3.card : ℝ)
          ≤ ∑ a ∈ Finset.range a₀, (((Finset.Icc 1 (X / 2 ^ a)).filter (BadCyl w (ε / 2) η)).card : ℝ) := hcast
      _ ≤ ∑ a ∈ Finset.range a₀,
            ((1 / 2 : ℝ) ^ a) * ((3 : ℝ) ^ A * C_odd * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
            Finset.sum_le_sum hper_a
      _ = (∑ a ∈ Finset.range a₀, (1 / 2 : ℝ) ^ a) *
            ((3 : ℝ) ^ A * C_odd * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * ((3 : ℝ) ^ A * C_odd * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
            mul_le_mul_of_nonneg_right (sum_inv_two_pow_le_two_be a₀) (by positivity)
      _ = 2 * (3 : ℝ) ^ A * C_odd * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
  have hsum_C0 :
      C_sq * (X : ℝ) / (Real.log (X : ℝ)) ^ A + 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
        2 * (3 : ℝ) ^ A * C_odd * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
      C₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by dsimp only [C₀]; ring
  have hBad_eq :
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
        (twoVal n : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 ∧
        ∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
          |(cylCount w m (stripTwos n) : ℝ) - cylWeight w * (m : ℝ)| ≤ η * Real.log (n : ℝ)))).card : ℝ) =
      (Bad.card : ℝ) := rfl
  rw [hBad_eq]
  linarith only [hcard_union, hB1, hB2, hB3, hsum_C0]

/-- **Theorem 2A-1 (`tao_cylinder_freq_rpow_superpoly`)**:
for every nonempty positive valuation word `w` (`w.length ≥ 1`, `∀ v ∈ w, 1 ≤ v`),
every `ε ∈ (0, 1)`, `δ > 0`, and `A : ℕ`, there exists `C > 0` such that for all `X ≥ 2`,
the number of `n ∈ Finset.Icc 2 X` failing
`reachesLe (n^ε) (stripTwos n)` OR cylinder-frequency convergence within `δ` of `cylWeight w`
at BOTH `T_ε(n) := ⌊((1 - ε) / log (4/3)) * log n⌋₊` AND `firstPassageTime (n^ε) (stripTwos n)`
is at most `C * X / (Real.log X)^A`. -/
theorem tao_cylinder_freq_rpow_superpoly {w : List ℕ} (hL : 1 ≤ w.length)
    (hpos : ∀ v ∈ w, 1 ≤ v) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        |(cylCount w ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
            (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - cylWeight w| < δ ∧
        |(cylCount w (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - cylWeight w| < δ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter_be
  set δ_hit : ℝ := min ((ε / 4) / Real.log (4 / 3 : ℝ)) ((1 - ε) / (2 * Real.log (4 / 3 : ℝ)))
  have hδhit_pos : 0 < δ_hit := lt_min (by positivity) (by
    have : 0 < 1 - ε := by linarith
    positivity)
  set η : ℝ := (δ / 4) * ((1 - ε) / Real.log (4 / 3 : ℝ))
  have hη_pos : 0 < η := by
    have : 0 < 1 - ε := by linarith
    positivity
  obtain ⟨C_cyl, hCcyl_pos, hcyl⟩ :=
    syracuse_cyl_flln_all_superpoly hL hpos (ε := ε / 2) (η := η) (by linarith) (by linarith) hη_pos A
  obtain ⟨C_ht, hCht_pos, hht⟩ :=
    tao_hitting_time_rpow_syracuse_superpoly hε0 hε1 hδhit_pos A
  set L_thr : ℝ := max 100 (max (8 * Real.log (4 / 3 : ℝ) / (1 - ε)) (8 * Real.log (4 / 3 : ℝ) / ε))
  set X₀ : ℕ := max 100 (⌈Real.exp L_thr⌉₊ + 1)
  refine superpoly_Icc2_of_eventually_be
    (P := fun _ n => ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      |(cylCount w ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
          (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - cylWeight w| < δ ∧
      |(cylCount w (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - cylWeight w| < δ))
    (A := A) (X₀ := X₀) (C₀ := C_cyl + C_ht) (by positivity) (fun X hX => ?_)
  have hX100 : 100 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_ge : L_thr ≤ Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp L_thr⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h3 := Real.log_le_log (Real.exp_pos L_thr) h2
    rwa [Real.log_exp] at h3
  let BadCylAll := (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
    Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
    (twoVal n : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 ∧
    ∀ m ≤ ⌊((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
      |(cylCount w m (stripTwos n) : ℝ) - cylWeight w * (m : ℝ)| ≤ η * Real.log (n : ℝ)))
  let BadHT := (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
    reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
    |(firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
      (1 - ε) / Real.log (4 / 3 : ℝ)| < δ_hit))
  have hsub :
      (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        |(cylCount w ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
            (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - cylWeight w| < δ ∧
        |(cylCount w (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - cylWeight w| < δ)) ⊆
      BadCylAll ∪ BadHT := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union]
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    have hcyl_ok : Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
        (twoVal n : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 ∧
        ∀ m ≤ ⌊((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
          |(cylCount w m (stripTwos n) : ℝ) - cylWeight w * (m : ℝ)| ≤ η * Real.log (n : ℝ) := by
      by_contra hneg; exact h1 (Finset.mem_filter.mpr ⟨hn.1, hneg⟩)
    have hht_ok : reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        |(firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
          (1 - ε) / Real.log (4 / 3 : ℝ)| < δ_hit := by
      by_contra hneg; exact h2 (Finset.mem_filter.mpr ⟨hn.1, hneg⟩)
    apply hn.2
    have hlogn_ge : Real.log (X : ℝ) / 2 ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (Real.sqrt_pos.mpr hX_pos) hcyl_ok.1
      rw [Real.sqrt_eq_rpow, Real.log_rpow hX_pos] at h; linarith
    have hlogX_100 : 100 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    set T_eps : ℕ := ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊
    set T_half : ℕ := ⌊((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊
    set τ : ℕ := firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)
    have h1me_pos : 0 < 1 - ε := by linarith
    have hlogn_big1 : 4 * Real.log (4 / 3 : ℝ) / (1 - ε) ≤ Real.log (n : ℝ) := by
      have h := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogX_ge
      have hrew : (8 * Real.log (4 / 3 : ℝ) / (1 - ε)) / 2 = 4 * Real.log (4 / 3 : ℝ) / (1 - ε) := by ring
      linarith
    have hlogn_big2 : 4 * Real.log (4 / 3 : ℝ) / ε ≤ Real.log (n : ℝ) := by
      have h := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogX_ge
      have hrew : (8 * Real.log (4 / 3 : ℝ) / ε) / 2 = 4 * Real.log (4 / 3 : ℝ) / ε := by ring
      linarith
    have hTeps_le_Thalf : T_eps ≤ T_half := Nat.floor_mono
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (le_of_lt h43_pos))
        (le_of_lt hlogn_pos))
    have hTeps_lo : (1 / 2 : ℝ) * ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) ≤ (T_eps : ℝ) := by
      have hfl := Nat.lt_floor_add_one (((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ))
      have h1 : (2 : ℝ) ≤ (1 / 2 : ℝ) * ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by
        have hmul := (div_le_iff₀ h1me_pos).mp hlogn_big1
        rw [show (1 / 2 : ℝ) * ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) =
            ((1 - ε) * Real.log (n : ℝ)) / (2 * Real.log (4 / 3 : ℝ)) by ring]
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have htau_lo : (1 / 2 : ℝ) * ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) ≤ (τ : ℝ) := by
      have hlo := (abs_lt.mp hht_ok.2).1
      have hδh : δ_hit ≤ (1 - ε) / (2 * Real.log (4 / 3 : ℝ)) := min_le_right _ _
      have h1 : (1 - ε) / (2 * Real.log (4 / 3 : ℝ)) < (τ : ℝ) / Real.log (n : ℝ) := by
        have hrew : (1 - ε) / Real.log (4 / 3 : ℝ) - (1 - ε) / (2 * Real.log (4 / 3 : ℝ)) =
            (1 - ε) / (2 * Real.log (4 / 3 : ℝ)) := by ring
        linarith
      have h2 := (lt_div_iff₀ hlogn_pos).mp h1
      have hrew : (1 - ε) / (2 * Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) =
          (1 / 2 : ℝ) * ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by ring
      linarith
    have htau_le_Thalf : τ ≤ T_half := by
      have hhi := (abs_lt.mp hht_ok.2).2
      have hδh : δ_hit ≤ (ε / 4) / Real.log (4 / 3 : ℝ) := min_le_left _ _
      have h1 : (τ : ℝ) / Real.log (n : ℝ) < (1 - 3 * ε / 4) / Real.log (4 / 3 : ℝ) := by
        have hrew : (1 - ε) / Real.log (4 / 3 : ℝ) + (ε / 4) / Real.log (4 / 3 : ℝ) =
            (1 - 3 * ε / 4) / Real.log (4 / 3 : ℝ) := by ring
        linarith
      have h2 : (τ : ℝ) < ((1 - 3 * ε / 4) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) :=
        (div_lt_iff₀ hlogn_pos).mp h1
      have h3 : ((1 - 3 * ε / 4) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) ≤
          ((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hlogn_pos)
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h43_pos)
      exact Nat.le_floor (le_trans (le_of_lt h2) h3)
    have hfreq_of_le : ∀ m : ℕ, m ≤ T_half →
        (1 / 2 : ℝ) * ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) ≤ (m : ℝ) →
        |(cylCount w m (stripTwos n) : ℝ) / (m : ℝ) - cylWeight w| < δ := by
      intro m hm_le hm_lo
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lo
      have hdev := hcyl_ok.2.2 m hm_le
      have hrew : (cylCount w m (stripTwos n) : ℝ) / (m : ℝ) - cylWeight w =
          ((cylCount w m (stripTwos n) : ℝ) - cylWeight w * (m : ℝ)) / (m : ℝ) := by
        field_simp [ne_of_gt hm_pos]
      rw [hrew, abs_div, abs_of_pos hm_pos, div_lt_iff₀ hm_pos]
      have h1 : η * Real.log (n : ℝ) =
          (δ / 2) * ((1 / 2 : ℝ) * ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)) := by
        dsimp only [η]; ring
      have h2 : (δ / 2) * ((1 / 2 : ℝ) * ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)) ≤
          (δ / 2) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hm_lo (by positivity)
      linarith [mul_pos hδ hm_pos]
    exact ⟨hht_ok.1, hfreq_of_le T_eps hTeps_le_Thalf hTeps_lo, hfreq_of_le τ htau_le_Thalf htau_lo⟩
  have hcard :
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        |(cylCount w ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
            (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - cylWeight w| < δ ∧
        |(cylCount w (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - cylWeight w| < δ))).card : ℝ) ≤
      (BadCylAll.card : ℝ) + (BadHT.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have h1' : (BadCylAll.card : ℝ) ≤ C_cyl * (X : ℝ) / (Real.log (X : ℝ)) ^ A := hcyl X (by omega)
  have h2' : (BadHT.card : ℝ) ≤ C_ht * (X : ℝ) / (Real.log (X : ℝ)) ^ A := hht X (by omega)
  have hsum : C_cyl * (X : ℝ) / (Real.log (X : ℝ)) ^ A + C_ht * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
      (C_cyl + C_ht) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
  linarith only [hcard, h1', h2', hsum]

/-- **Theorem 2A-2 (`tao_cylinder_freq_natDensityOne`)**:
for every nonempty positive valuation word `w`, every diverging `f : ℕ → ℝ` with
`∀ ε > 0, ∃ N_ε, ∀ n ≥ N_ε, f n ≤ (n : ℝ)^ε`, and every `δ > 0`, the empirical cylinder
frequency along the Syracuse orbit up to `firstPassageTime (f n) (stripTwos n)` converges
to `cylWeight w = (1/2)^(w.sum)` in `HasNatDensityOne`! -/
theorem tao_cylinder_freq_natDensityOne {w : List ℕ} (hL : 1 ≤ w.length)
    (hpos : ∀ v ∈ w, 1 ≤ v) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos n) ∧
      |(cylCount w (firstPassageTime (f n) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime (f n) (stripTwos n) : ℝ) - cylWeight w| < δ) := by
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter_be
  set ε : ℝ := min (1 / 4 : ℝ) (δ / 8)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨C, hC_pos, hcyl⟩ := tao_cylinder_freq_rpow_superpoly hL hpos hε0 hε1 (by positivity : 0 < δ / 4) 1
  have hbase : HasNatDensityOne (fun n : ℕ =>
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      |(cylCount w ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
          (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - cylWeight w| < δ / 4 ∧
      |(cylCount w (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - cylWeight w| < δ / 4) :=
    hasNatDensityOne_of_Icc2_log_saving hC_pos (fun X hX => by
      have hX' := hcyl X hX
      rw [pow_one] at hX'
      refine le_trans (le_of_eq ?_) hX'
      exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext n; simp only [Finset.mem_filter]))
  have hlw := lagarias_weiss_syracuse_natDensityOne hf hf_sub
    (δ := (ε / 2) / Real.log (4 / 3 : ℝ)) (by positivity)
  rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff] at hbase hlw ⊢
  apply le_antisymm _ (upperNatDensity_nonneg _)
  set N₀ : ℕ := max 3 (⌈Real.exp (4 / ε)⌉₊ + 1)
  have hor := upperNatDensity_or_le
    (fun n : ℕ => ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      |(cylCount w ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
          (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - cylWeight w| < δ / 4 ∧
      |(cylCount w (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - cylWeight w| < δ / 4))
    (fun n : ℕ => ¬ (
      reachesLe (f n) (stripTwos n) ∧
      |(firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        1 / Real.log (4 / 3 : ℝ)| < (ε / 2) / Real.log (4 / 3 : ℝ)))
  have hmono : upperNatDensity (fun n : ℕ => ¬ (
      reachesLe (f n) (stripTwos n) ∧
      |(cylCount w (firstPassageTime (f n) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime (f n) (stripTwos n) : ℝ) - cylWeight w| < δ)) ≤
      upperNatDensity (fun n : ℕ =>
        ¬ (reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
          |(cylCount w ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
              (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - cylWeight w| < δ / 4 ∧
          |(cylCount w (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
              (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - cylWeight w| < δ / 4) ∨
        ¬ (reachesLe (f n) (stripTwos n) ∧
          |(firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
            1 / Real.log (4 / 3 : ℝ)| < (ε / 2) / Real.log (4 / 3 : ℝ))) := by
    apply upperNatDensity_mono_eventually (N₀ := N₀)
    intro n hn hfail
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨⟨_, hT_freq, _⟩, ⟨hr_f, htau_abs⟩⟩
    apply hfail
    refine ⟨hr_f, ?_⟩
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
    have hlogn_ge : 4 / ε ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp (4 / ε) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have := le_trans (le_max_right 3 _) hn; omega))
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) hlogn_ge
    set N := stripTwos n
    set T_eps : ℕ := ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊
    set τ : ℕ := firstPassageTime (f n) N
    have hε_le_q : ε ≤ 1 / 4 := min_le_left _ _
    have hε_le_d : ε ≤ δ / 8 := min_le_right _ _
    have hTeps_ge1 : 1 ≤ T_eps := by
      have h1 : (1 : ℝ) ≤ ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by
        have h43_le1 : Real.log (4 / 3 : ℝ) ≤ 1 := le_trans log_four_thirds_le_third_be (by norm_num)
        have h2 : 4 ≤ ε * Real.log (n : ℝ) := by have := (div_le_iff₀ hε0).mp hlogn_ge; linarith
        have h3 : 1 ≤ (1 - ε) * Real.log (n : ℝ) := by nlinarith
        rw [div_mul_eq_mul_div, one_le_div h43_pos]
        linarith
      exact Nat.le_floor (by simpa using h1)
    have htau_lo : ((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) < (τ : ℝ) := by
      have h1 := (abs_lt.mp htau_abs).1
      have h2 : (1 - ε / 2) / Real.log (4 / 3 : ℝ) < (τ : ℝ) / Real.log (n : ℝ) := by
        have hrew : 1 / Real.log (4 / 3 : ℝ) - (ε / 2) / Real.log (4 / 3 : ℝ) =
            (1 - ε / 2) / Real.log (4 / 3 : ℝ) := by ring
        linarith
      exact (lt_div_iff₀ hlogn_pos).mp h2
    have htau_hi : (τ : ℝ) < ((1 + ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by
      have h1 := (abs_lt.mp htau_abs).2
      have h2 : (τ : ℝ) / Real.log (n : ℝ) < (1 + ε / 2) / Real.log (4 / 3 : ℝ) := by
        have hrew : 1 / Real.log (4 / 3 : ℝ) + (ε / 2) / Real.log (4 / 3 : ℝ) =
            (1 + ε / 2) / Real.log (4 / 3 : ℝ) := by ring
        linarith
      exact (div_lt_iff₀ hlogn_pos).mp h2
    have hTeps_le_tau : T_eps ≤ τ := by
      have h1 : (T_eps : ℝ) ≤ ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) :=
        Nat.floor_le (mul_nonneg (div_nonneg (by linarith) (le_of_lt h43_pos)) (le_of_lt hlogn_pos))
      have h2 : ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) ≤
          ((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (le_of_lt h43_pos))
          (le_of_lt hlogn_pos)
      exact Nat.cast_le.mp (le_of_lt (lt_of_le_of_lt (le_trans h1 h2) htau_lo))
    have hstab := empFreq_tail_stability (c := fun t => cylCount w t N)
      (cylCount_zero_eq w N) (cylCount_step w N) hTeps_ge1 hTeps_le_tau
    have hgap_lt : ((τ - T_eps : ℕ) : ℝ) / (τ : ℝ) < 3 * δ / 8 := by
      have htau_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Nat.cast_sub hTeps_le_tau, div_lt_iff₀ htau_pos]
      have hTeps_gt : ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) - 1 < (T_eps : ℝ) := by
        have := Nat.lt_floor_add_one (((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)); linarith
      have h1_le : (1 : ℝ) ≤ ((ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by
        have h43_le1 : Real.log (4 / 3 : ℝ) ≤ 1 := le_trans log_four_thirds_le_third_be (by norm_num)
        have h2 : 4 ≤ ε * Real.log (n : ℝ) := by have := (div_le_iff₀ hε0).mp hlogn_ge; linarith
        rw [div_mul_eq_mul_div, one_le_div h43_pos]; linarith
      have hdiff_lt : (τ : ℝ) - (T_eps : ℝ) < (2 * ε / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by
        have hrew : ((1 + ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) -
            ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) +
            ((ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) =
            (2 * ε / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by ring
        linarith
      have htau_ge : (7 / 8 : ℝ) * (Real.log (n : ℝ) / Real.log (4 / 3 : ℝ)) < (τ : ℝ) := by
        have h1 : (7 / 8 : ℝ) ≤ 1 - ε / 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_right h1 (div_nonneg (le_of_lt hlogn_pos) (le_of_lt h43_pos))
        have hrew : (1 - ε / 2) * (Real.log (n : ℝ) / Real.log (4 / 3 : ℝ)) =
            ((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by ring
        linarith
      have hmul_3e : 2 * ε ≤ (3 * ε) * (7 / 8 : ℝ) := by linarith
      have hmul_pos : 0 < Real.log (n : ℝ) / Real.log (4 / 3 : ℝ) := div_pos hlogn_pos h43_pos
      have h3e_le : (2 * ε / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) < (3 * ε) * (τ : ℝ) := by
        have hrew : (2 * ε / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) =
            (2 * ε) * (Real.log (n : ℝ) / Real.log (4 / 3 : ℝ)) := by ring
        have h1 := mul_le_mul_of_nonneg_right hmul_3e (le_of_lt hmul_pos)
        have h2 := mul_lt_mul_of_pos_left htau_ge (by positivity : 0 < 3 * ε)
        linarith
      have h3d : (3 * ε) * (τ : ℝ) ≤ (3 * δ / 8) * (τ : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt htau_pos)
      linarith
    have htri := abs_add_le
      ((cylCount w τ N : ℝ) / (τ : ℝ) - (cylCount w T_eps N : ℝ) / (T_eps : ℝ))
      ((cylCount w T_eps N : ℝ) / (T_eps : ℝ) - cylWeight w)
    have hrew : ((cylCount w τ N : ℝ) / (τ : ℝ) - (cylCount w T_eps N : ℝ) / (T_eps : ℝ)) +
        ((cylCount w T_eps N : ℝ) / (T_eps : ℝ) - cylWeight w) =
        (cylCount w τ N : ℝ) / (τ : ℝ) - cylWeight w := by ring
    rw [hrew] at htri
    linarith only [htri, hstab, hgap_lt, hT_freq, hδ]
  linarith only [hmono, hor, hbase, hlw]

/-- **Corollary 2A-3 (`tao_cylinder_freq_ap_natDensityOne`)**:
exact `Geom(1/2)` cylinder equidistribution in every arithmetic progression `a * n + b` (`a ≥ 1`)
down to every diverging `f(n) = o(n^ε)` in `HasNatDensityOne`. -/
theorem tao_cylinder_freq_ap_natDensityOne {a : ℕ} (ha : 1 ≤ a) (b : ℕ)
    {w : List ℕ} (hL : 1 ≤ w.length) (hpos : ∀ v ∈ w, 1 ≤ v)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos (a * n + b)) ∧
      |(cylCount w (firstPassageTime (f n) (stripTwos (a * n + b))) (stripTwos (a * n + b)) : ℝ) /
          (firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) - cylWeight w| < δ) := by
  let fTilde : ℕ → ℝ := fun m => f ((m - b) / a)
  have hfTilde : Filter.Tendsto fTilde Filter.atTop Filter.atTop := by
    refine hf.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro K
    refine ⟨a * K + b, fun m hm => ?_⟩
    calc
      K = (a * K) / a := (Nat.mul_div_right K (by omega)).symm
      _ ≤ (m - b) / a := Nat.div_le_div_right (by omega)
  have hfTilde_sub : ∀ ε : ℝ, 0 < ε → ∃ M_ε : ℕ, ∀ m : ℕ, M_ε ≤ m → fTilde m ≤ (m : ℝ) ^ ε := by
    intro ε hε
    obtain ⟨N_ε, hN_ε⟩ := hf_sub ε hε
    refine ⟨a * N_ε + b, fun m hm => ?_⟩
    have hge : N_ε ≤ (m - b) / a := by
      calc
        N_ε = (a * N_ε) / a := (Nat.mul_div_right N_ε (by omega)).symm
        _ ≤ (m - b) / a := Nat.div_le_div_right (by omega)
    have hle : (m - b) / a ≤ m := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
    exact le_trans (hN_ε _ hge) (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) (le_of_lt hε))
  have hmain := hasNatDensityOne_ap_of_hasNatDensityOne
    (tao_cylinder_freq_natDensityOne hL hpos hfTilde hfTilde_sub hδ) ha b
  have heq : (fun n : ℕ =>
      reachesLe (fTilde (a * n + b)) (stripTwos (a * n + b)) ∧
      |(cylCount w (firstPassageTime (fTilde (a * n + b)) (stripTwos (a * n + b)))
            (stripTwos (a * n + b)) : ℝ) /
          (firstPassageTime (fTilde (a * n + b)) (stripTwos (a * n + b)) : ℝ) - cylWeight w| < δ) =
      (fun n : ℕ =>
        reachesLe (f n) (stripTwos (a * n + b)) ∧
        |(cylCount w (firstPassageTime (f n) (stripTwos (a * n + b)))
              (stripTwos (a * n + b)) : ℝ) /
            (firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) - cylWeight w| < δ) := by
    funext n
    have hdiv : (a * n + b - b) / a = n := by
      rw [Nat.add_sub_cancel, Nat.mul_div_right n (by omega)]
    dsimp only [fTilde]
    rw [hdiv]
  rwa [heq] at hmain

end CylinderEquidistribution


/-!
## 3. Individual-Orbit Exact `3`-Adic `syrMeasure` Birkhoff Equidistribution (Theorem 2B)
-/

section ThreeAdicBirkhoff

open scoped Classical

/-- Empirical `3`-adic residue counter along the first `T` Syracuse steps of `N`:
`#{j < T | (syracuseIter j N : ZMod (3^m)) = r}`. -/
def syrModCount (m : ℕ) (r : ZMod (3 ^ m)) (T N : ℕ) : ℕ :=
  ((Finset.range T).filter (fun j => (syracuseIter j N : ZMod (3 ^ m)) = r)).card

theorem syrModCount_zero (m : ℕ) (r : ZMod (3 ^ m)) (N : ℕ) :
    syrModCount m r 0 N = 0 := by
  simp [syrModCount]

theorem syrModCount_step (m : ℕ) (r : ZMod (3 ^ m)) (N t : ℕ) :
    syrModCount m r t N ≤ syrModCount m r (t + 1) N ∧
      syrModCount m r (t + 1) N ≤ syrModCount m r t N + 1 := by
  unfold syrModCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
    exact ⟨by omega, le_rfl⟩
  · exact ⟨le_rfl, by omega⟩

private def syrWord {m B : ℕ} (t : Fin m → Fin B) : List ℕ :=
  List.ofFn (fun i => (t i).val + 1)

private theorem syrWord_length {m B : ℕ} (t : Fin m → Fin B) : (syrWord t).length = m := by
  simp [syrWord]

private theorem syrWord_pos {m B : ℕ} (t : Fin m → Fin B) : ∀ v ∈ syrWord t, 1 ≤ v := by
  intro v hv
  simp only [syrWord, List.mem_ofFn] at hv
  rcases hv with ⟨i, rfl⟩
  omega

private theorem syrWord_injective {m B : ℕ} : Function.Injective (syrWord (m := m) (B := B)) := by
  intro t₁ t₂ h
  funext i
  have hi : (syrWord t₁)[i.val]'(by rw [syrWord_length]; exact i.isLt) =
      (syrWord t₂)[i.val]'(by rw [syrWord_length]; exact i.isLt) := by
    simp [h]
  simp only [syrWord, List.getElem_ofFn, Fin.eta] at hi
  exact Fin.ext (by omega)

private theorem syrMeasure_le_one (m : ℕ) (r : ZMod (3 ^ m)) : syrMeasure m r ≤ 1 := by
  calc
    syrMeasure m r = syrKernel m m 0 r := rfl
    _ ≤ ∑ y : ZMod (3 ^ m), syrKernel m m 0 y :=
          Finset.single_le_sum (fun y _ => syrKernel_nonneg m m 0 y) (Finset.mem_univ r)
    _ = 1 := sum_syrKernel m m 0

private theorem sum_cylWeight_target {m : ℕ} (hm : 1 ≤ m) (Q : ℕ) (r : ZMod (3 ^ m)) :
    ∑ t ∈ (Finset.univ : Finset (Fin m → Fin (Q * syrPeriod m))).filter
        (fun t => syrWalkMod m (syrWord t) 0 = r), cylWeight (syrWord t) =
      (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * syrPeriod m))) ^ m * syrMeasure m r := by
  have hkern := sum_bounded_tuples_eq_syrKernel hm Q m 0 r
  rw [Finset.sum_filter]
  refine Eq.trans ?_ hkern
  apply Finset.sum_congr rfl
  intro t _
  unfold cylWeight syrWord
  split_ifs
  · rw [one_div_pow]
  · rfl

private theorem sum_cylWeight_all {m : ℕ} (hm : 1 ≤ m) (Q : ℕ) :
    ∑ t : Fin m → Fin (Q * syrPeriod m), cylWeight (syrWord t) =
      (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * syrPeriod m))) ^ m := by
  have hpart :
      ∑ r : ZMod (3 ^ m),
        ∑ t ∈ (Finset.univ : Finset (Fin m → Fin (Q * syrPeriod m))).filter
          (fun t => syrWalkMod m (syrWord t) 0 = r), cylWeight (syrWord t) =
      ∑ t : Fin m → Fin (Q * syrPeriod m), cylWeight (syrWord t) := by
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [← hpart]
  calc
    ∑ r : ZMod (3 ^ m),
        ∑ t ∈ (Finset.univ : Finset (Fin m → Fin (Q * syrPeriod m))).filter
          (fun t => syrWalkMod m (syrWord t) 0 = r), cylWeight (syrWord t)
        = ∑ r : ZMod (3 ^ m),
            (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * syrPeriod m))) ^ m * syrMeasure m r := by
          apply Finset.sum_congr rfl
          intro r _
          exact sum_cylWeight_target hm Q r
    _ = (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * syrPeriod m))) ^ m *
          ∑ r : ZMod (3 ^ m), syrKernel m m 0 r := by
          rw [← Finset.mul_sum]; rfl
    _ = (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * syrPeriod m))) ^ m := by
          rw [sum_syrKernel m m 0, mul_one]

private theorem one_sub_pow_le_mul_be {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (1 - x) ^ m ≤ (m : ℝ) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hpow_le : (1 - x) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith

/-- **Exact Pure-`ℕ` Deterministic `3`-Adic Sandwich** (with pairwise-disjoint tail bound `≤ m`
independent of `M = B^m`):
for every `m ≥ 1`, `B : ℕ`, `r : ZMod (3^m)`, `T ≥ m`, and `N : ℕ`:
1. `∑_{t ∈ W_r} cylCount (syrWord t) T N ≤ syrModCount m r T N + m`,
2. `syrModCount m r T N + ∑_t cylCount (syrWord t) T N ≤ m + T + ∑_{t ∈ W_r} cylCount (syrWord t) T N`. -/
private theorem syrModCount_sandwich {m B T : ℕ} (r : ZMod (3 ^ m)) (hT : m ≤ T) (N : ℕ) :
    let W_r := (Finset.univ : Finset (Fin m → Fin B)).filter (fun t => syrWalkMod m (syrWord t) 0 = r)
    (∑ t ∈ W_r, cylCount (syrWord t) T N) ≤ syrModCount m r T N + m ∧
    syrModCount m r T N + (∑ t : Fin m → Fin B, cylCount (syrWord t) T N) ≤
      m + T + (∑ t ∈ W_r, cylCount (syrWord t) T N) := by
  intro W_r
  let S : ℕ → (Fin m → Fin B) → Finset ℕ := fun K t =>
    (Finset.range K).filter (fun i => syracuseVals m (syracuseIter i N) = syrWord t)
  let Tail : (Fin m → Fin B) → Finset ℕ := fun t =>
    (Finset.Ico (T - m) T).filter (fun i => syracuseVals m (syracuseIter i N) = syrWord t)
  have hcyl_eq : ∀ K t, cylCount (syrWord t) K N = (S K t).card := by
    intro K t
    unfold cylCount S
    rw [syrWord_length]
  have hS_disj : ∀ K, Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m → Fin B))) (S K) := by
    intro K t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [S, Finset.mem_filter] at hi₁ hi₂
    exact hne (syrWord_injective (hi₁.2.symm.trans hi₂.2))
  have hTail_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m → Fin B))) Tail := by
    intro t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Tail, Finset.mem_filter] at hi₁ hi₂
    exact hne (syrWord_injective (hi₁.2.symm.trans hi₂.2))
  have hS_split : ∀ t, (S T t).card = (S (T - m) t).card + (Tail t).card := by
    intro t
    have hunion : S T t = S (T - m) t ∪ Tail t := by
      ext i
      simp only [S, Tail, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hi, hw⟩
        by_cases hlt : i < T - m
        · exact Or.inl ⟨hlt, hw⟩
        · exact Or.inr ⟨⟨by omega, hi⟩, hw⟩
      · rintro (⟨hlt, hw⟩ | ⟨⟨_, hi⟩, hw⟩)
        · exact ⟨by omega, hw⟩
        · exact ⟨hi, hw⟩
    have hd : Disjoint (S (T - m) t) (Tail t) := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [S, Tail, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi₁ hi₂
      omega
    rw [hunion, Finset.card_union_of_disjoint hd]
  have hTail_sum_le : ∑ t : Fin m → Fin B, (Tail t).card ≤ m := by
    rw [← Finset.card_biUnion hTail_disj]
    have hsub : Finset.univ.biUnion Tail ⊆ Finset.Ico (T - m) T := by
      intro i hi
      simp only [Finset.mem_biUnion, Tail, Finset.mem_filter] at hi
      rcases hi with ⟨_, _, hi', _⟩
      exact hi'
    calc
      (Finset.univ.biUnion Tail).card ≤ (Finset.Ico (T - m) T).card := Finset.card_le_card hsub
      _ = T - (T - m) := Nat.card_Ico (T - m) T
      _ = m := by omega
  have hTail_Wr_le : ∑ t ∈ W_r, (Tail t).card ≤ m :=
    le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ W_r)) hTail_sum_le
  have hwalk_shift : ∀ i : ℕ,
      (syracuseIter (i + m) N : ZMod (3 ^ m)) =
        syrWalkMod m (syracuseVals m (syracuseIter i N)) 0 := by
    intro i
    rw [add_comm i m, syracuseIter_add, syrWalkMod_realizes_syracuseIter]
    exact syrWalkMod_indep_of_le_length m _ (by rw [syracuseVals_length]) _ 0
  let U_r : Finset ℕ := W_r.biUnion (S (T - m))
  let U_all : Finset ℕ := Finset.univ.biUnion (S (T - m))
  have hUr_card : U_r.card = ∑ t ∈ W_r, (S (T - m) t).card :=
    Finset.card_biUnion (fun t₁ _ t₂ _ hne => hS_disj (T - m) (Finset.mem_univ t₁) (Finset.mem_univ t₂) hne)
  have hUall_card : U_all.card = ∑ t : Fin m → Fin B, (S (T - m) t).card :=
    Finset.card_biUnion (hS_disj (T - m))
  have hUr_le_hit : U_r.card ≤ syrModCount m r T N := by
    have hsub : U_r.image (fun i => i + m) ⊆
        (Finset.range T).filter (fun j => (syracuseIter j N : ZMod (3 ^ m)) = r) := by
      intro j hj
      simp only [Finset.mem_image, U_r, Finset.mem_biUnion, W_r, S, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
      rcases hj with ⟨i, ⟨t, htr, hi_lt, hval⟩, rfl⟩
      refine ⟨by omega, ?_⟩
      rw [hwalk_shift i, hval, htr]
    have himg : (U_r.image (fun i => i + m)).card = U_r.card :=
      Finset.card_image_of_injective U_r (fun _ _ h => Nat.add_right_cancel h)
    rw [← himg]
    exact Finset.card_le_card hsub
  have hB_r_eq : ∑ t ∈ W_r, cylCount (syrWord t) T N = U_r.card + ∑ t ∈ W_r, (Tail t).card := by
    rw [hUr_card, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [hcyl_eq T t, hS_split t]
  have hB_all_eq : ∑ t : Fin m → Fin B, cylCount (syrWord t) T N =
      U_all.card + ∑ t : Fin m → Fin B, (Tail t).card := by
    rw [hUall_card, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [hcyl_eq T t, hS_split t]
  have hlow : (∑ t ∈ W_r, cylCount (syrWord t) T N) ≤ syrModCount m r T N + m := by
    omega
  have hHit_sub :
      (Finset.range T).filter (fun j => (syracuseIter j N : ZMod (3 ^ m)) = r) ⊆
        Finset.range m ∪ U_r.image (fun i => i + m) ∪
          ((Finset.range (T - m)) \ U_all).image (fun i => i + m) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hjm : j < m
    · exact Or.inl (Or.inl (Finset.mem_range.mpr hjm))
    · set i := j - m
      have hij : i + m = j := by omega
      have hi_lt : i < T - m := by omega
      by_cases hi_in : i ∈ U_all
      · left; right
        refine Finset.mem_image.mpr ⟨i, ?_, hij⟩
        simp only [U_all, Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter,
          Finset.mem_range] at hi_in
        rcases hi_in with ⟨t, _, hval⟩
        simp only [U_r, Finset.mem_biUnion, W_r, S, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        refine ⟨t, ?_, hi_lt, hval⟩
        have h1 := hwalk_shift i
        rw [hij, hj.2, hval] at h1
        exact h1.symm
      · right
        refine Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hi_lt, hi_in⟩, hij⟩
  have hUall_sub : U_all ⊆ Finset.range (T - m) := by
    intro i hi
    simp only [U_all, Finset.mem_biUnion, S, Finset.mem_filter] at hi
    rcases hi with ⟨_, _, hi', _⟩
    exact hi'
  have hsdiff_card : ((Finset.range (T - m)) \ U_all).card + U_all.card = T - m := by
    rw [Finset.card_sdiff_add_card_eq_card hUall_sub, Finset.card_range]
  have hHit_le : syrModCount m r T N + U_all.card ≤ T + U_r.card := by
    unfold syrModCount
    have h1 := Finset.card_le_card hHit_sub
    have h2 := Finset.card_union_le (Finset.range m ∪ U_r.image (fun i => i + m))
      (((Finset.range (T - m)) \ U_all).image (fun i => i + m))
    have h3 := Finset.card_union_le (Finset.range m) (U_r.image (fun i => i + m))
    have h4 : (U_r.image (fun i => i + m)).card ≤ U_r.card := Finset.card_image_le
    have h5 : (((Finset.range (T - m)) \ U_all).image (fun i => i + m)).card ≤
        ((Finset.range (T - m)) \ U_all).card := Finset.card_image_le
    rw [Finset.card_range] at h3
    omega
  refine ⟨hlow, ?_⟩
  omega

private theorem superpoly_finset_union_be {α : Type*} (s : Finset α) (P : α → ℕ → Prop)
    (A : ℕ) (hP : ∀ a ∈ s, ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (P a)).card : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n => ∃ a ∈ s, P a n)).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, zero_lt_one, fun X hX => ?_⟩
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.filter_false,
      Finset.card_empty, Nat.cast_zero]
    positivity
  | @insert a s ha ih =>
    obtain ⟨Ca, hCa, hPa⟩ := hP a (Finset.mem_insert_self a s)
    obtain ⟨Cs, hCs, hPs⟩ := ih (fun b hb => hP b (Finset.mem_insert_of_mem hb))
    refine ⟨Ca + Cs, by positivity, fun X hX => ?_⟩
    have hsub : (Finset.Icc 2 X).filter (fun n => ∃ b ∈ insert a s, P b n) ⊆
        (Finset.Icc 2 X).filter (P a) ∪ (Finset.Icc 2 X).filter (fun n => ∃ b ∈ s, P b n) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert] at hn ⊢
      rcases hn.2 with ⟨b, rfl | hb, hpb⟩
      · exact Or.inl ⟨hn.1, hpb⟩
      · exact Or.inr ⟨hn.1, b, hb, hpb⟩
    have hcard :
        (((Finset.Icc 2 X).filter (fun n => ∃ b ∈ insert a s, P b n)).card : ℝ) ≤
          (((Finset.Icc 2 X).filter (P a)).card : ℝ) +
          (((Finset.Icc 2 X).filter (fun n => ∃ b ∈ s, P b n)).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h1 := hPa X hX
    have h2 := hPs X hX
    have hsum : Ca * (X : ℝ) / (Real.log (X : ℝ)) ^ A + Cs * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
        (Ca + Cs) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
    linarith only [hcard, h1, h2, hsum]

/-- **Theorem 2B-1 (`tao_syrMeasure_birkhoff_rpow_superpoly`)**:
for every `m ≥ 1`, `r : ZMod (3^m)`, `ε ∈ (0, 1)`, `δ > 0`, and `A : ℕ`, there exists `C > 0`
such that for all `X ≥ 2`, the number of `n ∈ Finset.Icc 2 X` failing
`reachesLe (n^ε) (stripTwos n)` OR exact `3`-adic empirical frequency convergence within `δ` of
Tao's exact limiting measure `syrMeasure m r` at BOTH `T_ε(n)` AND `firstPassageTime (n^ε) (stripTwos n)`
is at most `C * X / (Real.log X)^A`! -/
theorem tao_syrMeasure_birkhoff_rpow_superpoly {m : ℕ} (hm : 1 ≤ m) (r : ZMod (3 ^ m))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        |(syrModCount m r ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
            (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - syrMeasure m r| < δ ∧
        |(syrModCount m r (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - syrMeasure m r| < δ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter_be
  -- Choose period-aligned cutoff `B := Q * syrPeriod m` with `1 - (1 - 2^{-B})^m < δ / 4`.
  set Q : ℕ := max 1 (Nat.ceil (4 * (m : ℝ) / δ) + 1)
  have hQ1 : 1 ≤ Q := le_max_left _ _
  set B : ℕ := Q * syrPeriod m
  have hP_ge2 : 2 ≤ syrPeriod m := by
    unfold syrPeriod
    have h1 : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hB_ge_Q : Q ≤ B := Nat.le_mul_of_pos_right Q (by omega)
  have h2B_gt : 4 * (m : ℝ) / δ < (2 : ℝ) ^ B := by
    have h1 : (Q : ℝ) < (2 : ℝ) ^ Q := by exact_mod_cast Nat.lt_two_pow_self (n := Q)
    have h2 : (2 : ℝ) ^ Q ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB_ge_Q
    have h3 : 4 * (m : ℝ) / δ < (Q : ℝ) := by
      have hc := Nat.le_ceil (4 * (m : ℝ) / δ)
      have hcast : ((Nat.ceil (4 * (m : ℝ) / δ) : ℝ) + 1) ≤ (Q : ℝ) := by
        dsimp only [Q]
        exact_mod_cast le_max_right 1 (Nat.ceil (4 * (m : ℝ) / δ) + 1)
      linarith
    linarith
  have htail_mass : 1 - (1 - (1 : ℝ) / (2 : ℝ) ^ B) ^ m < δ / 4 := by
    have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
    have hinv_le1 : (1 : ℝ) / (2 : ℝ) ^ B ≤ 1 := by
      rw [div_le_one h2B_pos]
      exact one_le_pow₀ (by norm_num)
    have hbern := one_sub_pow_le_mul_be (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ B) hinv_le1 m
    have hmul : (m : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ B) < δ / 4 := by
      rw [mul_one_div, div_lt_iff₀ h2B_pos]
      have h := (div_lt_iff₀ hδ).mp h2B_gt
      linarith
    linarith
  let W_all : Finset (Fin m → Fin B) := Finset.univ
  let W_r : Finset (Fin m → Fin B) := W_all.filter (fun t => syrWalkMod m (syrWord t) 0 = r)
  set M : ℕ := W_all.card
  have hM_pos : 1 ≤ M := by
    have hB1 : 1 ≤ B := le_trans hQ1 hB_ge_Q
    dsimp only [M, W_all]
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.one_le_pow _ _ hB1
  set δ' : ℝ := δ / (8 * (M : ℝ))
  have hδ'_pos : 0 < δ' := by
    have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    positivity
  -- Finite union of Theorem 2A-1 over all `t ∈ W_all`!
  obtain ⟨C_cyl, hCcyl_pos, hcyl_all⟩ := superpoly_finset_union_be W_all
    (fun t n => ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      |(cylCount (syrWord t) ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
          (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - cylWeight (syrWord t)| < δ' ∧
      |(cylCount (syrWord t) (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - cylWeight (syrWord t)| < δ'))
    A (fun t _ => by
      obtain ⟨C, hC, hb⟩ := tao_cylinder_freq_rpow_superpoly (by rw [syrWord_length]; exact hm) (syrWord_pos t)
        hε0 hε1 hδ'_pos A
      refine ⟨C, hC, fun X hX => le_trans (le_of_eq ?_) (hb X hX)⟩
      exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext n; simp only [Finset.mem_filter]))
  -- Intersect also with `tao_hitting_time_rpow_syracuse_superpoly` and `n ≥ √X` so `T_ε(n), τ ≥ max m (8 m / δ)`.
  have h1me_pos : 0 < 1 - ε := by linarith
  obtain ⟨C_ht, hCht_pos, hht⟩ :=
    tao_hitting_time_rpow_syracuse_superpoly hε0 hε1 (δ := (1 - ε) / (2 * Real.log (4 / 3 : ℝ))) (by positivity) A
  obtain ⟨C_sq, hCsq_pos, hsq⟩ := add_sqrt_le_div_log_pow_be A
  set T_min : ℝ := max (m : ℝ) (8 * (m : ℝ) / δ) + 2
  set L_thr : ℝ := max 100 (4 * T_min * Real.log (4 / 3 : ℝ) / (1 - ε))
  set X₀ : ℕ := max 100 (⌈Real.exp L_thr⌉₊ + 1)
  refine superpoly_Icc2_of_eventually_be
    (P := fun _ n => ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      |(syrModCount m r ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
          (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - syrMeasure m r| < δ ∧
      |(syrModCount m r (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - syrMeasure m r| < δ))
    (A := A) (X₀ := X₀) (C₀ := C_sq + C_cyl + C_ht) (by positivity) (fun X hX => ?_)
  have hX100 : 100 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_ge : L_thr ≤ Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp L_thr⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h3 := Real.log_le_log (Real.exp_pos L_thr) h2
    rwa [Real.log_exp] at h3
  let B_sq := (Finset.Icc 2 X).filter (fun n : ℕ => (n : ℝ) < Real.sqrt (X : ℝ))
  let B_cyl := (Finset.Icc 2 X).filter (fun n : ℕ => ∃ t ∈ W_all, ¬ (
    reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
    |(cylCount (syrWord t) ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
        (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - cylWeight (syrWord t)| < δ' ∧
    |(cylCount (syrWord t) (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
        (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - cylWeight (syrWord t)| < δ'))
  let B_ht := (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
    reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
    |(firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
      (1 - ε) / Real.log (4 / 3 : ℝ)| < (1 - ε) / (2 * Real.log (4 / 3 : ℝ))))
  -- Reusable deterministic deduction from per-word cylinder proximity at ANY `T ≥ T_min`!
  have hdeduce : ∀ N T : ℕ, T_min - 1 ≤ (T : ℝ) →
      (∀ t ∈ W_all, |(cylCount (syrWord t) T N : ℝ) / (T : ℝ) - cylWeight (syrWord t)| < δ') →
      |(syrModCount m r T N : ℝ) / (T : ℝ) - syrMeasure m r| < δ := by
    intro N T hT_ge hwords
    have hm_le_T_R : (m : ℝ) ≤ (T : ℝ) := by
      have : (m : ℝ) ≤ max (m : ℝ) (8 * (m : ℝ) / δ) := le_max_left _ _
      dsimp only [T_min] at hT_ge; linarith
    have hm_le_T : m ≤ T := Nat.cast_le.mp hm_le_T_R
    have hT_gt_8m : 8 * (m : ℝ) / δ < (T : ℝ) := by
      have : 8 * (m : ℝ) / δ ≤ max (m : ℝ) (8 * (m : ℝ) / δ) := le_max_right _ _
      dsimp only [T_min] at hT_ge; linarith
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_div_T : (m : ℝ) / (T : ℝ) < δ / 8 := by
      rw [div_lt_iff₀ hT_pos]
      have h := (div_lt_iff₀ hδ).mp hT_gt_8m
      linarith
    have ⟨hlow_nat, hhi_nat⟩ := syrModCount_sandwich (B := B) r hm_le_T N
    set Br : ℝ := (∑ t ∈ W_r, (cylCount (syrWord t) T N : ℝ)) / (T : ℝ)
    set Ball : ℝ := (∑ t ∈ W_all, (cylCount (syrWord t) T N : ℝ)) / (T : ℝ)
    set Pr : ℝ := ∑ t ∈ W_r, cylWeight (syrWord t)
    set Pall : ℝ := ∑ t ∈ W_all, cylWeight (syrWord t)
    have hPr_eq : Pr = (1 - (1 : ℝ) / (2 : ℝ) ^ B) ^ m * syrMeasure m r :=
      sum_cylWeight_target hm Q r
    have hPall_eq : Pall = (1 - (1 : ℝ) / (2 : ℝ) ^ B) ^ m :=
      sum_cylWeight_all hm Q
    have hBr_err : |Br - Pr| ≤ δ / 8 := by
      have hrew : Br - Pr = ∑ t ∈ W_r, ((cylCount (syrWord t) T N : ℝ) / (T : ℝ) - cylWeight (syrWord t)) := by
        dsimp only [Br, Pr]; rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      rw [hrew]
      calc
        |∑ t ∈ W_r, ((cylCount (syrWord t) T N : ℝ) / (T : ℝ) - cylWeight (syrWord t))|
            ≤ ∑ t ∈ W_r, |(cylCount (syrWord t) T N : ℝ) / (T : ℝ) - cylWeight (syrWord t)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ W_r, δ' := Finset.sum_le_sum (fun t ht => le_of_lt (hwords t (Finset.mem_univ t)))
        _ = (W_r.card : ℝ) * δ' := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * δ' := mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (le_of_lt hδ'_pos)
        _ = δ / 8 := by
              dsimp only [δ']
              have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hM_ne]
    have hBall_err : |Ball - Pall| ≤ δ / 8 := by
      have hrew : Ball - Pall = ∑ t ∈ W_all, ((cylCount (syrWord t) T N : ℝ) / (T : ℝ) - cylWeight (syrWord t)) := by
        dsimp only [Ball, Pall]; rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      rw [hrew]
      calc
        |∑ t ∈ W_all, ((cylCount (syrWord t) T N : ℝ) / (T : ℝ) - cylWeight (syrWord t))|
            ≤ ∑ t ∈ W_all, |(cylCount (syrWord t) T N : ℝ) / (T : ℝ) - cylWeight (syrWord t)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ W_all, δ' := Finset.sum_le_sum (fun t ht => le_of_lt (hwords t ht))
        _ = (M : ℝ) * δ' := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = δ / 8 := by
              dsimp only [δ']
              have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hM_ne]
    have hlowR : Br - (m : ℝ) / (T : ℝ) ≤ (syrModCount m r T N : ℝ) / (T : ℝ) := by
      have h1 : (∑ t ∈ W_r, (cylCount (syrWord t) T N : ℝ)) ≤ (syrModCount m r T N : ℝ) + (m : ℝ) := by
        exact_mod_cast hlow_nat
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hT_pos)
      rw [add_div] at h2
      dsimp only [Br]; linarith
    have hhiR : (syrModCount m r T N : ℝ) / (T : ℝ) ≤ Br + (1 - Ball) + (m : ℝ) / (T : ℝ) := by
      have h1 : (syrModCount m r T N : ℝ) + (∑ t ∈ W_all, (cylCount (syrWord t) T N : ℝ)) ≤
          (m : ℝ) + (T : ℝ) + (∑ t ∈ W_r, (cylCount (syrWord t) T N : ℝ)) := by
        exact_mod_cast hhi_nat
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hT_pos)
      rw [add_div, add_div, add_div, div_self (ne_of_gt hT_pos)] at h2
      dsimp only [Br, Ball]; linarith
    have hμ0 : 0 ≤ syrMeasure m r := syrMeasure_nonneg m r
    have hμ1 : syrMeasure m r ≤ 1 := syrMeasure_le_one m r
    have hPall_le1 : Pall ≤ 1 := by
      rw [hPall_eq]
      exact pow_le_one₀ (by
        have h2B_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
        have : (1 : ℝ) / (2 : ℝ) ^ B ≤ 1 := (div_le_one (by positivity)).mpr h2B_ge1
        linarith) (by linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ B by positivity])
    have hPr_lo : syrMeasure m r - δ / 4 < Pr := by
      rw [hPr_eq]
      have h1 : (1 - (1 - (1 : ℝ) / (2 : ℝ) ^ B) ^ m) * syrMeasure m r ≤
          (1 - (1 - (1 : ℝ) / (2 : ℝ) ^ B) ^ m) * 1 :=
        mul_le_mul_of_nonneg_left hμ1 (by linarith [hPall_eq, hPall_le1])
      linarith
    have hPr_hi : Pr ≤ syrMeasure m r := by
      rw [hPr_eq]
      nlinarith [hPall_eq, hPall_le1, hμ0]
    rw [abs_lt]
    have hBe := abs_le.mp hBr_err
    have hAe := abs_le.mp hBall_err
    constructor
    · linarith
    · linarith
  have hsub :
      (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        |(syrModCount m r ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
            (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - syrMeasure m r| < δ ∧
        |(syrModCount m r (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - syrMeasure m r| < δ)) ⊆
      B_sq ∪ B_cyl ∪ B_ht := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h1 : (n : ℝ) < Real.sqrt (X : ℝ)
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hn.1, h1⟩))
    · push Not at h1
      by_cases h2 : n ∈ B_cyl
      · exact Or.inl (Or.inr h2)
      · by_cases h3 : n ∈ B_ht
        · exact Or.inr h3
        · exfalso
          have hht_ok : reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
              |(firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
                (1 - ε) / Real.log (4 / 3 : ℝ)| < (1 - ε) / (2 * Real.log (4 / 3 : ℝ)) := by
            by_contra hneg; exact h3 (Finset.mem_filter.mpr ⟨hn.1, hneg⟩)
          have hcyl_ok : ∀ t ∈ W_all,
              |(cylCount (syrWord t) ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
                  (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - cylWeight (syrWord t)| < δ' ∧
              |(cylCount (syrWord t) (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
                  (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - cylWeight (syrWord t)| < δ' := by
            intro t ht
            by_contra hneg
            apply h2
            refine Finset.mem_filter.mpr ⟨hn.1, t, ht, fun h => hneg ⟨h.2.1, h.2.2⟩⟩
          have hlogn_ge : Real.log (X : ℝ) / 2 ≤ Real.log (n : ℝ) := by
            have h := Real.log_le_log (Real.sqrt_pos.mpr hX_pos) h1
            rw [Real.sqrt_eq_rpow, Real.log_rpow hX_pos] at h; linarith
          have hlogn_pos : 0 < Real.log (n : ℝ) := by
            have : 100 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge
            linarith
          have hhalf_ge : T_min ≤ ((1 - ε) / (2 * Real.log (4 / 3 : ℝ))) * Real.log (n : ℝ) := by
            have hL : 4 * T_min * Real.log (4 / 3 : ℝ) / (1 - ε) ≤ Real.log (X : ℝ) :=
              le_trans (le_max_right _ _) hlogX_ge
            have hrew : (4 * T_min * Real.log (4 / 3 : ℝ) / (1 - ε)) / 2 =
                2 * T_min * Real.log (4 / 3 : ℝ) / (1 - ε) := by ring
            have hL' : 2 * T_min * Real.log (4 / 3 : ℝ) / (1 - ε) ≤ Real.log (n : ℝ) := by linarith
            have hmul := (div_le_iff₀ h1me_pos).mp hL'
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            linarith
          have hTeps_ge : T_min - 1 ≤ (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) := by
            have hfl := Nat.lt_floor_add_one (((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ))
            have h2x : ((1 - ε) / (2 * Real.log (4 / 3 : ℝ))) * Real.log (n : ℝ) ≤
                ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by
              have hpos' : 0 ≤ ((1 - ε) / (2 * Real.log (4 / 3 : ℝ))) * Real.log (n : ℝ) := by positivity
              have hrew : ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) =
                  2 * (((1 - ε) / (2 * Real.log (4 / 3 : ℝ))) * Real.log (n : ℝ)) := by ring
              linarith
            linarith
          have htau_ge : T_min - 1 ≤ (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) := by
            have hlo := (abs_lt.mp hht_ok.2).1
            have h1' : (1 - ε) / (2 * Real.log (4 / 3 : ℝ)) <
                (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log (n : ℝ) := by
              have hrew : (1 - ε) / Real.log (4 / 3 : ℝ) - (1 - ε) / (2 * Real.log (4 / 3 : ℝ)) =
                  (1 - ε) / (2 * Real.log (4 / 3 : ℝ)) := by ring
              linarith
            have h2' := (lt_div_iff₀ hlogn_pos).mp h1'
            linarith
          exact hn.2 ⟨hht_ok.1,
            hdeduce (stripTwos n) _ hTeps_ge (fun t ht => (hcyl_ok t ht).1),
            hdeduce (stripTwos n) _ htau_ge (fun t ht => (hcyl_ok t ht).2)⟩
  have hcard :
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        |(syrModCount m r ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
            (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - syrMeasure m r| < δ ∧
        |(syrModCount m r (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - syrMeasure m r| < δ))).card : ℝ) ≤
      (B_sq.card : ℝ) + (B_cyl.card : ℝ) + (B_ht.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hBsq : (B_sq.card : ℝ) ≤ C_sq * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hsub1 : B_sq ⊆ Finset.Icc 1 (⌊Real.sqrt (X : ℝ)⌋₊) := by
      intro n hn
      simp only [B_sq, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨by omega, Nat.le_floor (le_of_lt hn.2)⟩
    have hnat1 : B_sq.card ≤ ⌊Real.sqrt (X : ℝ)⌋₊ := by
      have h := Finset.card_le_card hsub1; rw [Nat.card_Icc] at h; omega
    have hR1 : (B_sq.card : ℝ) ≤ 1 + Real.sqrt (X : ℝ) := by
      have h1 : (B_sq.card : ℝ) ≤ (⌊Real.sqrt (X : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr hnat1
      have h2 : (⌊Real.sqrt (X : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (X : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      linarith
    exact le_trans hR1 (hsq X (by omega))
  have hBcyl : (B_cyl.card : ℝ) ≤ C_cyl * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    refine le_trans (le_of_eq ?_) (hcyl_all X (by omega))
    congr 1; exact congrArg Finset.card (by ext n; simp only [B_cyl, Finset.mem_filter])
  have hBht : (B_ht.card : ℝ) ≤ C_ht * (X : ℝ) / (Real.log (X : ℝ)) ^ A := hht X (by omega)
  have hsum :
      C_sq * (X : ℝ) / (Real.log (X : ℝ)) ^ A + C_cyl * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
        C_ht * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
      (C_sq + C_cyl + C_ht) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
  linarith only [hcard, hBsq, hBcyl, hBht, hsum]

/-- **Theorem 2B-2 (`tao_syrMeasure_birkhoff_natDensityOne`)**:
for every `m ≥ 1`, `r : ZMod (3^m)`, every diverging `f : ℕ → ℝ` with
`∀ ε > 0, ∃ N_ε, ∀ n ≥ N_ε, f n ≤ (n : ℝ)^ε`, and every `δ > 0`, the individual-orbit
empirical `3`-adic visit frequency up to `firstPassageTime (f n) (stripTwos n)` converges
to Tao's exact limiting measure `syrMeasure m r` in `HasNatDensityOne`! -/
theorem tao_syrMeasure_birkhoff_natDensityOne {m : ℕ} (hm : 1 ≤ m) (r : ZMod (3 ^ m))
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos n) ∧
      |(syrModCount m r (firstPassageTime (f n) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime (f n) (stripTwos n) : ℝ) - syrMeasure m r| < δ) := by
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter_be
  set ε : ℝ := min (1 / 4 : ℝ) (δ / 8)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨C, hC_pos, hbirk⟩ :=
    tao_syrMeasure_birkhoff_rpow_superpoly hm r hε0 hε1 (by positivity : 0 < δ / 4) 1
  have hbase : HasNatDensityOne (fun n : ℕ =>
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      |(syrModCount m r ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
          (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - syrMeasure m r| < δ / 4 ∧
      |(syrModCount m r (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - syrMeasure m r| < δ / 4) :=
    hasNatDensityOne_of_Icc2_log_saving hC_pos (fun X hX => by
      have hX' := hbirk X hX
      rw [pow_one] at hX'
      refine le_trans (le_of_eq ?_) hX'
      exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext n; simp only [Finset.mem_filter]))
  have hlw := lagarias_weiss_syracuse_natDensityOne hf hf_sub
    (δ := (ε / 2) / Real.log (4 / 3 : ℝ)) (by positivity)
  rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff] at hbase hlw ⊢
  apply le_antisymm _ (upperNatDensity_nonneg _)
  set N₀ : ℕ := max 3 (⌈Real.exp (4 / ε)⌉₊ + 1)
  have hor := upperNatDensity_or_le
    (fun n : ℕ => ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      |(syrModCount m r ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
          (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - syrMeasure m r| < δ / 4 ∧
      |(syrModCount m r (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - syrMeasure m r| < δ / 4))
    (fun n : ℕ => ¬ (
      reachesLe (f n) (stripTwos n) ∧
      |(firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        1 / Real.log (4 / 3 : ℝ)| < (ε / 2) / Real.log (4 / 3 : ℝ)))
  have hmono : upperNatDensity (fun n : ℕ => ¬ (
      reachesLe (f n) (stripTwos n) ∧
      |(syrModCount m r (firstPassageTime (f n) (stripTwos n)) (stripTwos n) : ℝ) /
          (firstPassageTime (f n) (stripTwos n) : ℝ) - syrMeasure m r| < δ)) ≤
      upperNatDensity (fun n : ℕ =>
        ¬ (reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
          |(syrModCount m r ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
              (⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) - syrMeasure m r| < δ / 4 ∧
          |(syrModCount m r (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n) : ℝ) /
              (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - syrMeasure m r| < δ / 4) ∨
        ¬ (reachesLe (f n) (stripTwos n) ∧
          |(firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
            1 / Real.log (4 / 3 : ℝ)| < (ε / 2) / Real.log (4 / 3 : ℝ))) := by
    apply upperNatDensity_mono_eventually (N₀ := N₀)
    intro n hn hfail
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨⟨_, hT_freq, _⟩, ⟨hr_f, htau_abs⟩⟩
    apply hfail
    refine ⟨hr_f, ?_⟩
    have hlogn_ge : 4 / ε ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp (4 / ε) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have := le_trans (le_max_right 3 _) hn; omega))
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) hlogn_ge
    set N := stripTwos n
    set T_eps : ℕ := ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊
    set τ : ℕ := firstPassageTime (f n) N
    have hε_le_q : ε ≤ 1 / 4 := min_le_left _ _
    have hε_le_d : ε ≤ δ / 8 := min_le_right _ _
    have hTeps_ge1 : 1 ≤ T_eps := by
      have h1 : (1 : ℝ) ≤ ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by
        have h43_le1 : Real.log (4 / 3 : ℝ) ≤ 1 := le_trans log_four_thirds_le_third_be (by norm_num)
        have h2 : 4 ≤ ε * Real.log (n : ℝ) := by have := (div_le_iff₀ hε0).mp hlogn_ge; linarith
        have h3 : 1 ≤ (1 - ε) * Real.log (n : ℝ) := by nlinarith
        rw [div_mul_eq_mul_div, one_le_div h43_pos]; linarith
      exact Nat.le_floor (by simpa using h1)
    have htau_lo : ((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) < (τ : ℝ) := by
      have h1 := (abs_lt.mp htau_abs).1
      have h2 : (1 - ε / 2) / Real.log (4 / 3 : ℝ) < (τ : ℝ) / Real.log (n : ℝ) := by
        have hrew : 1 / Real.log (4 / 3 : ℝ) - (ε / 2) / Real.log (4 / 3 : ℝ) =
            (1 - ε / 2) / Real.log (4 / 3 : ℝ) := by ring
        linarith
      exact (lt_div_iff₀ hlogn_pos).mp h2
    have htau_hi : (τ : ℝ) < ((1 + ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by
      have h1 := (abs_lt.mp htau_abs).2
      have h2 : (τ : ℝ) / Real.log (n : ℝ) < (1 + ε / 2) / Real.log (4 / 3 : ℝ) := by
        have hrew : 1 / Real.log (4 / 3 : ℝ) + (ε / 2) / Real.log (4 / 3 : ℝ) =
            (1 + ε / 2) / Real.log (4 / 3 : ℝ) := by ring
        linarith
      exact (div_lt_iff₀ hlogn_pos).mp h2
    have hTeps_le_tau : T_eps ≤ τ := by
      have h1 : (T_eps : ℝ) ≤ ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) :=
        Nat.floor_le (mul_nonneg (div_nonneg (by linarith) (le_of_lt h43_pos)) (le_of_lt hlogn_pos))
      have h2 : ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) ≤
          ((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (le_of_lt h43_pos))
          (le_of_lt hlogn_pos)
      exact Nat.cast_le.mp (le_of_lt (lt_of_le_of_lt (le_trans h1 h2) htau_lo))
    have hstab := empFreq_tail_stability (c := fun t => syrModCount m r t N)
      (syrModCount_zero m r N) (syrModCount_step m r N) hTeps_ge1 hTeps_le_tau
    have hgap_lt : ((τ - T_eps : ℕ) : ℝ) / (τ : ℝ) < 3 * δ / 8 := by
      have htau_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Nat.cast_sub hTeps_le_tau, div_lt_iff₀ htau_pos]
      have hTeps_gt : ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) - 1 < (T_eps : ℝ) := by
        have := Nat.lt_floor_add_one (((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)); linarith
      have h1_le : (1 : ℝ) ≤ ((ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by
        have h43_le1 : Real.log (4 / 3 : ℝ) ≤ 1 := le_trans log_four_thirds_le_third_be (by norm_num)
        have h2 : 4 ≤ ε * Real.log (n : ℝ) := by have := (div_le_iff₀ hε0).mp hlogn_ge; linarith
        rw [div_mul_eq_mul_div, one_le_div h43_pos]; linarith
      have hdiff_lt : (τ : ℝ) - (T_eps : ℝ) < (2 * ε / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by
        have hrew : ((1 + ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) -
            ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) +
            ((ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) =
            (2 * ε / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by ring
        linarith
      have htau_ge : (7 / 8 : ℝ) * (Real.log (n : ℝ) / Real.log (4 / 3 : ℝ)) < (τ : ℝ) := by
        have h1 : (7 / 8 : ℝ) ≤ 1 - ε / 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_right h1 (div_nonneg (le_of_lt hlogn_pos) (le_of_lt h43_pos))
        have hrew : (1 - ε / 2) * (Real.log (n : ℝ) / Real.log (4 / 3 : ℝ)) =
            ((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by ring
        linarith
      have hmul_3e : 2 * ε ≤ (3 * ε) * (7 / 8 : ℝ) := by linarith
      have hmul_pos : 0 < Real.log (n : ℝ) / Real.log (4 / 3 : ℝ) := div_pos hlogn_pos h43_pos
      have h3e_le : (2 * ε / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) < (3 * ε) * (τ : ℝ) := by
        have hrew : (2 * ε / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) =
            (2 * ε) * (Real.log (n : ℝ) / Real.log (4 / 3 : ℝ)) := by ring
        have h1 := mul_le_mul_of_nonneg_right hmul_3e (le_of_lt hmul_pos)
        have h2 := mul_lt_mul_of_pos_left htau_ge (by positivity : 0 < 3 * ε)
        linarith
      have h3d : (3 * ε) * (τ : ℝ) ≤ (3 * δ / 8) * (τ : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt htau_pos)
      linarith
    have htri := abs_add_le
      ((syrModCount m r τ N : ℝ) / (τ : ℝ) - (syrModCount m r T_eps N : ℝ) / (T_eps : ℝ))
      ((syrModCount m r T_eps N : ℝ) / (T_eps : ℝ) - syrMeasure m r)
    have hrew : ((syrModCount m r τ N : ℝ) / (τ : ℝ) - (syrModCount m r T_eps N : ℝ) / (T_eps : ℝ)) +
        ((syrModCount m r T_eps N : ℝ) / (T_eps : ℝ) - syrMeasure m r) =
        (syrModCount m r τ N : ℝ) / (τ : ℝ) - syrMeasure m r := by ring
    rw [hrew] at htri
    linarith only [htri, hstab, hgap_lt, hT_freq, hδ]
  linarith only [hmono, hor, hbase, hlw]

/-- **Corollary 2B-3 (`tao_syrMeasure_birkhoff_ap_natDensityOne`)**:
exact `3`-adic `syrMeasure` Birkhoff equidistribution in every arithmetic progression `a * n + b`
(`a ≥ 1`) down to every diverging `f(n) = o(n^ε)` in `HasNatDensityOne`. -/
theorem tao_syrMeasure_birkhoff_ap_natDensityOne {a : ℕ} (ha : 1 ≤ a) (b : ℕ)
    {m : ℕ} (hm : 1 ≤ m) (r : ZMod (3 ^ m))
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos (a * n + b)) ∧
      |(syrModCount m r (firstPassageTime (f n) (stripTwos (a * n + b))) (stripTwos (a * n + b)) : ℝ) /
          (firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) - syrMeasure m r| < δ) := by
  let fTilde : ℕ → ℝ := fun k => f ((k - b) / a)
  have hfTilde : Filter.Tendsto fTilde Filter.atTop Filter.atTop := by
    refine hf.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro K
    refine ⟨a * K + b, fun k hk => ?_⟩
    calc
      K = (a * K) / a := (Nat.mul_div_right K (by omega)).symm
      _ ≤ (k - b) / a := Nat.div_le_div_right (by omega)
  have hfTilde_sub : ∀ ε : ℝ, 0 < ε → ∃ M_ε : ℕ, ∀ k : ℕ, M_ε ≤ k → fTilde k ≤ (k : ℝ) ^ ε := by
    intro ε hε
    obtain ⟨N_ε, hN_ε⟩ := hf_sub ε hε
    refine ⟨a * N_ε + b, fun k hk => ?_⟩
    have hge : N_ε ≤ (k - b) / a := by
      calc
        N_ε = (a * N_ε) / a := (Nat.mul_div_right N_ε (by omega)).symm
        _ ≤ (k - b) / a := Nat.div_le_div_right (by omega)
    have hle : (k - b) / a ≤ k := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
    exact le_trans (hN_ε _ hge) (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) (le_of_lt hε))
  have hmain := hasNatDensityOne_ap_of_hasNatDensityOne
    (tao_syrMeasure_birkhoff_natDensityOne hm r hfTilde hfTilde_sub hδ) ha b
  have heq : (fun n : ℕ =>
      reachesLe (fTilde (a * n + b)) (stripTwos (a * n + b)) ∧
      |(syrModCount m r (firstPassageTime (fTilde (a * n + b)) (stripTwos (a * n + b)))
            (stripTwos (a * n + b)) : ℝ) /
          (firstPassageTime (fTilde (a * n + b)) (stripTwos (a * n + b)) : ℝ) - syrMeasure m r| < δ) =
      (fun n : ℕ =>
        reachesLe (f n) (stripTwos (a * n + b)) ∧
        |(syrModCount m r (firstPassageTime (f n) (stripTwos (a * n + b)))
              (stripTwos (a * n + b)) : ℝ) /
            (firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) - syrMeasure m r| < δ) := by
    funext n
    have hdiv : (a * n + b - b) / a = n := by
      rw [Nat.add_sub_cancel, Nat.mul_div_right n (by omega)]
    dsimp only [fTilde]
    rw [hdiv]
  rwa [heq] at hmain

end ThreeAdicBirkhoff

/-!
## 4. Exact `1/3` Odd / `2/3` Even Collatz Parity Law & Average Halving (Theorem 3)
-/

section CollatzParityLaws

open scoped Classical

/-- Number of odd (`3k + 1`) Collatz steps among the first `K` iterates starting from `n`. -/
def collatzOddSteps (K n : ℕ) : ℕ :=
  ((Finset.range K).filter (fun k => collatzIter k n % 2 = 1)).card

/-- Number of even (`k / 2`) Collatz steps among the first `K` iterates starting from `n`. -/
def collatzEvenSteps (K n : ℕ) : ℕ :=
  ((Finset.range K).filter (fun k => collatzIter k n % 2 = 0)).card

/-- Exact partition of the first `K` Collatz steps into odd and even steps. -/
theorem collatzOddSteps_add_evenSteps (K n : ℕ) :
    collatzOddSteps K n + collatzEvenSteps K n = K := by
  unfold collatzOddSteps collatzEvenSteps
  have hd : Disjoint
      ((Finset.range K).filter (fun k => collatzIter k n % 2 = 1))
      ((Finset.range K).filter (fun k => collatzIter k n % 2 = 0)) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Finset.mem_filter] at hk₁ hk₂
    omega
  have hunion :
      (Finset.range K).filter (fun k => collatzIter k n % 2 = 1) ∪
      (Finset.range K).filter (fun k => collatzIter k n % 2 = 0) = Finset.range K := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hk
      have hmod := Nat.mod_two_eq_zero_or_one (collatzIter k n)
      rcases hmod with h0 | h1
      · exact Or.inr ⟨hk, h0⟩
      · exact Or.inl ⟨hk, h1⟩
  rw [← Finset.card_union_of_disjoint hd, hunion, Finset.card_range]

private theorem collatzIter_pow_two_mul_be (a m : ℕ) :
    ∀ k ≤ a, collatzIter k (2 ^ a * m) = 2 ^ (a - k) * m := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [collatzIter_succ', ih (by omega)]
    have hsub : a - k = (a - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ', mul_assoc]
    have hev : (2 * (2 ^ (a - (k + 1)) * m)) % 2 = 0 := Nat.mul_mod_right 2 _
    rw [collatzStep_even hev]
    exact Nat.mul_div_cancel_left _ (by omega)

private theorem collatzIter_within_syracuse_step_be {x : ℕ} (hodd : x % 2 = 1) :
    ∀ r ≤ syracuseVal x,
      collatzIter (r + 1) x = 2 ^ (syracuseVal x - r) * syracuseStep x := by
  intro r hr
  have h1 : collatzIter 1 x = 2 ^ syracuseVal x * syracuseStep x := by
    rw [collatzIter_succ, collatzIter_zero, collatzStep_odd hodd]
    exact (syracuseVal_mul_syracuseStep x).symm
  rw [collatzIter_add, h1]
  exact collatzIter_pow_two_mul_be (syracuseVal x) (syracuseStep x) r hr

private theorem syracuseCollatzSteps_succ_right_be (j m : ℕ) :
    syracuseCollatzSteps (j + 1) m =
      syracuseCollatzSteps j m + (1 + syracuseVal (syracuseIter j m)) := by
  rw [syracuseCollatzSteps_add j 1 m]
  simp [syracuseCollatzSteps]
  omega

private theorem syracuseCollatzSteps_strictMono (m : ℕ) :
    StrictMono (fun j => syracuseCollatzSteps j m) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [syracuseCollatzSteps_succ_right_be]
  omega

private theorem syracuseIter_mod_two_be {N : ℕ} (hN : N % 2 = 1) (j : ℕ) :
    syracuseIter j N % 2 = 1 := by
  induction j with
  | zero => simpa [syracuseIter_zero] using hN
  | succ j _ =>
    rw [syracuseIter_succ']
    exact syracuseStep_mod_two _

private theorem collatzIter_mod_two_lt_twoVal {n k : ℕ} (hk : k < twoVal n) :
    collatzIter k n % 2 = 0 := by
  have hn_eq : n = 2 ^ twoVal n * stripTwos n := (twoVal_mul_stripTwos n).symm
  rw [hn_eq, collatzIter_pow_two_mul_be (twoVal n) (stripTwos n) k (le_of_lt hk)]
  have hsub : twoVal n - k = (twoVal n - k - 1) + 1 := by omega
  rw [hsub, pow_succ', mul_assoc]
  exact Nat.mul_mod_right 2 _

private theorem collatzIter_mod_two_checkpoint {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    collatzIter (twoVal n + syracuseCollatzSteps j (stripTwos n)) n % 2 = 1 := by
  rw [add_comm, collatzIter_add, collatzIter_twoVal,
    collatzIter_syracuseCollatzSteps (stripTwos_mod_two hn)]
  exact syracuseIter_mod_two_be (stripTwos_mod_two hn) j

private theorem collatzIter_mod_two_between {n j k : ℕ} (hn : 1 ≤ n)
    (hlo : twoVal n + syracuseCollatzSteps j (stripTwos n) < k)
    (hhi : k < twoVal n + syracuseCollatzSteps (j + 1) (stripTwos n)) :
    collatzIter k n % 2 = 0 := by
  set N := stripTwos n
  set a := twoVal n
  set t_j := a + syracuseCollatzSteps j N
  set r := k - t_j - 1
  have hr_lt : r < syracuseVal (syracuseIter j N) := by
    have hsucc := syracuseCollatzSteps_succ_right_be j N
    dsimp only [r, t_j] at *; omega
  have hk_eq : k = (r + 1) + t_j := by dsimp only [r, t_j]; omega
  have hchk : collatzIter t_j n = syracuseIter j N := by
    dsimp only [t_j]
    rw [add_comm, collatzIter_add, collatzIter_twoVal,
      collatzIter_syracuseCollatzSteps (stripTwos_mod_two hn)]
  rw [hk_eq, collatzIter_add, hchk,
    collatzIter_within_syracuse_step_be (syracuseIter_mod_two_be (stripTwos_mod_two hn) j) r (le_of_lt hr_lt)]
  have hsub : syracuseVal (syracuseIter j N) - r = (syracuseVal (syracuseIter j N) - r - 1) + 1 := by omega
  rw [hsub, pow_succ', mul_assoc]
  exact Nat.mul_mod_right 2 _

private theorem exists_syracuse_block {m N t : ℕ} (ht : t < syracuseCollatzSteps m N) :
    ∃ j < m, syracuseCollatzSteps j N ≤ t ∧ t < syracuseCollatzSteps (j + 1) N := by
  induction m with
  | zero => simp [syracuseCollatzSteps] at ht
  | succ m ih =>
    by_cases hlt : t < syracuseCollatzSteps m N
    · rcases ih hlt with ⟨j, hj, hlo, hhi⟩
      exact ⟨j, by omega, hlo, hhi⟩
    · exact ⟨m, by omega, by omega, ht⟩

theorem collatzOddSteps_le_twoVal {n K : ℕ} (hK : K ≤ twoVal n) :
    collatzOddSteps K n = 0 := by
  unfold collatzOddSteps
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk
  have hk_lt : k < twoVal n := lt_of_lt_of_le (Finset.mem_range.mp hk) hK
  have hev := collatzIter_mod_two_lt_twoVal hk_lt
  omega

theorem collatzOddSteps_of_between {n j K : ℕ} (hn : 1 ≤ n)
    (hlo : twoVal n + syracuseCollatzSteps j (stripTwos n) < K)
    (hhi : K ≤ twoVal n + syracuseCollatzSteps (j + 1) (stripTwos n)) :
    collatzOddSteps K n = j + 1 := by
  unfold collatzOddSteps
  let chk : ℕ → ℕ := fun i => twoVal n + syracuseCollatzSteps i (stripTwos n)
  have hchk_inj : Function.Injective chk := fun i₁ i₂ h =>
    (syracuseCollatzSteps_strictMono (stripTwos n)).injective (Nat.add_left_cancel h)
  have hset : (Finset.range K).filter (fun k => collatzIter k n % 2 = 1) =
      (Finset.range (j + 1)).image chk := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk_lt, hk_odd⟩
      have hka : twoVal n ≤ k := by
        by_contra hlt
        have := collatzIter_mod_two_lt_twoVal (n := n) (k := k) (by omega)
        omega
      have ht_lt : k - twoVal n < syracuseCollatzSteps (j + 1) (stripTwos n) := by omega
      rcases exists_syracuse_block ht_lt with ⟨i, hi_lt, hi_lo, hi_hi⟩
      refine ⟨i, hi_lt, ?_⟩
      by_contra hne
      have hgt : twoVal n + syracuseCollatzSteps i (stripTwos n) < k := by dsimp only [chk] at hne; omega
      have hlt' : k < twoVal n + syracuseCollatzSteps (i + 1) (stripTwos n) := by omega
      have hev := collatzIter_mod_two_between hn hgt hlt'
      omega
    · rintro ⟨i, hi_lt, rfl⟩
      have hi_le : i ≤ j := by omega
      have hmono : syracuseCollatzSteps i (stripTwos n) ≤ syracuseCollatzSteps j (stripTwos n) :=
        (syracuseCollatzSteps_strictMono (stripTwos n)).monotone hi_le
      refine ⟨by dsimp only [chk]; omega, collatzIter_mod_two_checkpoint hn i⟩
  rw [hset, Finset.card_image_of_injective _ hchk_inj, Finset.card_range]

/-- **Exact Zero-Error Deterministic Hit Identity (`collatzOddSteps_collatzFirstPassageTime_eq`)**:
for ALL `n ≥ 1` and EVERY real cutoff `B` with `reachesLe B (stripTwos n)`, the number of odd
(`3k + 1`) Collatz steps taken before first reaching `≤ B` equals `firstPassageTime B (stripTwos n)`
with ZERO approximation error! -/
theorem collatzOddSteps_collatzFirstPassageTime_eq {B : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hr : reachesLe B (stripTwos n)) :
    collatzOddSteps (collatzFirstPassageTime B n) n = firstPassageTime B (stripTwos n) := by
  have hup := collatzFirstPassageTime_le_add_syracuseCollatzSteps hn hr
  cases hτ : firstPassageTime B (stripTwos n) with
  | zero =>
    rw [hτ, syracuseCollatzSteps, add_zero] at hup
    exact collatzOddSteps_le_twoVal hup
  | succ j =>
    have hlo := add_syracuseCollatzSteps_pred_lt_collatzFirstPassageTime hn hr (by omega)
    rw [hτ] at hup hlo
    simp only [Nat.add_sub_cancel] at hlo
    exact collatzOddSteps_of_between hn hlo hup

/-- **Deterministic `T_0`-Anchor Final Valuation Bound (`syracuse_last_val_o_log_natDensityOne`)**:
for every diverging `f : ℕ → ℝ` with `∀ ε > 0, ∃ N_ε, ∀ n ≥ N_ε, f n ≤ (n : ℝ)^ε` and every `δ' > 0`,
the final Syracuse valuation `v_{τ - 1}` at the hitting time `τ = firstPassageTime (f n) (stripTwos n)`
satisfies `v_{τ - 1} < δ' * Real.log n` in `HasNatDensityOne`! -/
theorem syracuse_last_val_o_log_natDensityOne {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ' : ℝ} (hδ' : 0 < δ') :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos n) ∧
      1 ≤ firstPassageTime (f n) (stripTwos n) ∧
      (syracuseVal (syracuseIter (firstPassageTime (f n) (stripTwos n) - 1) (stripTwos n)) : ℝ) <
        δ' * Real.log (n : ℝ)) := by
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter_be
  have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter_be
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := log_two_gt_069_be
  have hlog2_pos : 0 < Real.log 2 := by linarith
  set ε₀ : ℝ := min (1 / 8 : ℝ) (δ' / 12)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le8 : ε₀ ≤ 1 / 8 := min_le_left _ _
  have hε₀_le12 : ε₀ ≤ δ' / 12 := min_le_right _ _
  obtain ⟨C_tr, hCtr_pos, htr⟩ :=
    tao_flln_uniform_trajectory_superpoly (ε := ε₀ / 2) (δ := ε₀ / 4) (by linarith) (by linarith) (by positivity) 1
  have htr_d1 : HasNatDensityOne (fun n : ℕ =>
      (∀ m ≤ ⌊((1 - ε₀ / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
        |Real.log (syracuseIter m (stripTwos n) : ℝ) / Real.log (n : ℝ) -
          (1 - (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (m : ℝ))| < ε₀ / 4) ∧
      (∀ m ≤ ⌊((1 - ε₀ / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
        (syracuseIter m (stripTwos n) : ℝ) ≤ (n : ℝ) ^ (1 + ε₀ / 4))) :=
    hasNatDensityOne_of_Icc2_log_saving hCtr_pos (fun X hX => by
      have hX' := htr X hX
      rw [pow_one] at hX'
      refine le_trans (le_of_eq ?_) hX'
      exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext n; simp only [Finset.mem_filter]))
  have hlw := lagarias_weiss_syracuse_natDensityOne hf hf_sub (δ := ε₀) hε₀_pos
  obtain ⟨N_ε, hN_ε⟩ := hf_sub (ε₀ / 4) (by positivity)
  set N₀ : ℕ := max 3 (max N_ε (⌈Real.exp (max (4 * Real.log (4 / 3 : ℝ) / ε₀) (4 / δ'))⌉₊ + 1))
  rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff] at htr_d1 hlw ⊢
  apply le_antisymm _ (upperNatDensity_nonneg _)
  have hor := upperNatDensity_or_le
    (fun n : ℕ => ¬ (
      (∀ m ≤ ⌊((1 - ε₀ / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
        |Real.log (syracuseIter m (stripTwos n) : ℝ) / Real.log (n : ℝ) -
          (1 - (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (m : ℝ))| < ε₀ / 4) ∧
      (∀ m ≤ ⌊((1 - ε₀ / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
        (syracuseIter m (stripTwos n) : ℝ) ≤ (n : ℝ) ^ (1 + ε₀ / 4))))
    (fun n : ℕ => ¬ (
      reachesLe (f n) (stripTwos n) ∧
      |(firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        1 / Real.log (4 / 3 : ℝ)| < ε₀))
  have hmono : upperNatDensity (fun n : ℕ => ¬ (
      reachesLe (f n) (stripTwos n) ∧
      1 ≤ firstPassageTime (f n) (stripTwos n) ∧
      (syracuseVal (syracuseIter (firstPassageTime (f n) (stripTwos n) - 1) (stripTwos n)) : ℝ) <
        δ' * Real.log (n : ℝ))) ≤
      upperNatDensity (fun n : ℕ =>
        ¬ ((∀ m ≤ ⌊((1 - ε₀ / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
            |Real.log (syracuseIter m (stripTwos n) : ℝ) / Real.log (n : ℝ) -
              (1 - (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (m : ℝ))| < ε₀ / 4) ∧
          (∀ m ≤ ⌊((1 - ε₀ / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
            (syracuseIter m (stripTwos n) : ℝ) ≤ (n : ℝ) ^ (1 + ε₀ / 4))) ∨
        ¬ (reachesLe (f n) (stripTwos n) ∧
          |(firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
            1 / Real.log (4 / 3 : ℝ)| < ε₀)) := by
    apply upperNatDensity_mono_eventually (N₀ := N₀)
    intro n hn hfail
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨⟨htraj, _⟩, ⟨hr_f, htau_abs⟩⟩
    apply hfail
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
    have hfn_le : f n ≤ (n : ℝ) ^ (ε₀ / 4) := hN_ε n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have hlogn_ge : max (4 * Real.log (4 / 3 : ℝ) / ε₀) (4 / δ') ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp (max (4 * Real.log (4 / 3 : ℝ) / ε₀) (4 / δ')) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by
          have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn; omega))
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hlogn_big1 : 4 * Real.log (4 / 3 : ℝ) / ε₀ ≤ Real.log (n : ℝ) :=
      le_trans (le_max_left _ _) hlogn_ge
    have hlogn_big2 : 4 / δ' ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) hlogn_big2
    set N := stripTwos n
    have hN_odd : Odd N := Nat.odd_iff.mpr (stripTwos_mod_two (by omega))
    have hN1 : 1 ≤ N := stripTwos_pos (by omega)
    set T₀ : ℕ := ⌊((1 - ε₀ / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊
    set τ : ℕ := firstPassageTime (f n) N
    -- Step 1: Deterministic strict separation `T₀ < τ` (so `1 ≤ τ` and `T₀ ≤ τ - 1`).
    have hT0_lt_tau : T₀ < τ := by
      by_contra hle
      push Not at hle
      have htr_tau := (abs_lt.mp (htraj τ hle)).1
      have htau_leR : (τ : ℝ) ≤ ((1 - ε₀ / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) :=
        le_trans (Nat.cast_le.mpr hle)
          (Nat.floor_le (mul_nonneg (div_nonneg (by linarith) (le_of_lt h43_pos)) (le_of_lt hlogn_pos)))
      have hmul_le : (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (τ : ℝ) ≤ 1 - ε₀ / 2 := by
        have h1 := mul_le_mul_of_nonneg_left htau_leR (by positivity : 0 ≤ Real.log (4 / 3 : ℝ) / Real.log (n : ℝ))
        have hrew : (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) *
            (((1 - ε₀ / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)) = 1 - ε₀ / 2 := by
          field_simp [ne_of_gt h43_pos, ne_of_gt hlogn_pos]
        linarith
      have hlog_gt : Real.log ((n : ℝ) ^ (ε₀ / 4)) < Real.log (syracuseIter τ N : ℝ) := by
        rw [Real.log_rpow hn_pos]
        have h1 : ε₀ / 4 < Real.log (syracuseIter τ N : ℝ) / Real.log (n : ℝ) := by linarith
        exact (lt_div_iff₀ hlogn_pos).mp h1
      have hiter_pos : (0 : ℝ) < (syracuseIter τ N : ℝ) := by
        have hodd_tau : Odd (syracuseIter τ N) := by
          clear hlog_gt htr_tau hmul_le htau_leR hle
          induction τ with
          | zero => simpa [syracuseIter_zero] using hN_odd
          | succ k _ => rw [syracuseIter_succ', Nat.odd_iff]; exact syracuseStep_mod_two _
        rcases hodd_tau with ⟨q, hq⟩; exact_mod_cast (by omega : 0 < syracuseIter τ N)
      have hgt : (n : ℝ) ^ (ε₀ / 4) < (syracuseIter τ N : ℝ) :=
        (Real.log_lt_log_iff (Real.rpow_pos_of_pos hn_pos _) hiter_pos).mp hlog_gt
      have hhit_le : (syracuseIter τ N : ℝ) ≤ f n := by
        rw [← firstPassageLoc_eq_syracuseIter hr_f]; exact firstPassageLoc_le hr_f
      linarith
    have htau1 : 1 ≤ τ := by omega
    refine ⟨hr_f, htau1, ?_⟩
    -- Step 2: Anchor size bound `syracuseIter T₀ N < n ^ ε₀`.
    have hanchor_lt : (syracuseIter T₀ N : ℝ) < (n : ℝ) ^ ε₀ := by
      have htr_0 := (abs_lt.mp (htraj T₀ le_rfl)).2
      have hT0_gt : ((1 - ε₀ / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) - 1 < (T₀ : ℝ) := by
        have := Nat.lt_floor_add_one (((1 - ε₀ / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)); linarith
      have hmul_gt : 1 - ε₀ / 2 - Real.log (4 / 3 : ℝ) / Real.log (n : ℝ) <
          (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (T₀ : ℝ) := by
        have h1 := mul_lt_mul_of_pos_left hT0_gt (div_pos h43_pos hlogn_pos)
        have hrew : (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) *
            (((1 - ε₀ / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) - 1) =
            1 - ε₀ / 2 - Real.log (4 / 3 : ℝ) / Real.log (n : ℝ) := by
          field_simp [ne_of_gt h43_pos, ne_of_gt hlogn_pos]
        linarith
      have h43_div : Real.log (4 / 3 : ℝ) / Real.log (n : ℝ) ≤ ε₀ / 4 := by
        rw [div_le_iff₀ hlogn_pos]
        have h := (div_le_iff₀ hε₀_pos).mp hlogn_big1
        linarith
      have hlog_lt : Real.log (syracuseIter T₀ N : ℝ) < Real.log ((n : ℝ) ^ ε₀) := by
        rw [Real.log_rpow hn_pos]
        have h1 : Real.log (syracuseIter T₀ N : ℝ) / Real.log (n : ℝ) < ε₀ := by linarith
        exact (div_lt_iff₀ hlogn_pos).mp h1
      have hT0_pos : (0 : ℝ) < (syracuseIter T₀ N : ℝ) := by
        have hodd0 : syracuseIter T₀ N % 2 = 1 := syracuseIter_mod_two_be (stripTwos_mod_two (by omega)) T₀
        exact_mod_cast (by omega : 0 < syracuseIter T₀ N)
      exact (Real.log_lt_log_iff hT0_pos (Real.rpow_pos_of_pos hn_pos _)).mp hlog_lt
    -- Step 3: Step gap `d := (τ - 1) - T₀ < 3 * ε₀ * log n`.
    set d : ℕ := (τ - 1) - T₀
    have hd_lt : (d : ℝ) < 3 * ε₀ * Real.log (n : ℝ) := by
      have hd_eq : (d : ℝ) = (τ : ℝ) - ((T₀ : ℝ) + 1) := by
        have h1 : d + (T₀ + 1) = τ := by dsimp only [d]; omega
        have h2 : (d : ℝ) + ((T₀ : ℝ) + 1) = (τ : ℝ) := by exact_mod_cast h1
        linarith
      have hT0_gt : ((1 - ε₀ / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) < (T₀ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have htau_hi : (τ : ℝ) < (1 / Real.log (4 / 3 : ℝ) + ε₀) * Real.log (n : ℝ) := by
        have h1 := (abs_lt.mp htau_abs).2
        exact (div_lt_iff₀ hlogn_pos).mp (by linarith)
      have hinv43 : 1 / Real.log (4 / 3 : ℝ) < 4 := by
        rw [div_lt_iff₀ h43_pos]; linarith
      have hcoef : (1 / Real.log (4 / 3 : ℝ) + ε₀) - (1 - ε₀ / 2) / Real.log (4 / 3 : ℝ) < 3 * ε₀ := by
        have hrew : (1 / Real.log (4 / 3 : ℝ) + ε₀) - (1 - ε₀ / 2) / Real.log (4 / 3 : ℝ) =
            (ε₀ / 2) * (1 / Real.log (4 / 3 : ℝ)) + ε₀ := by ring
        rw [hrew]
        have hmul := mul_lt_mul_of_pos_left hinv43 (by positivity : 0 < ε₀ / 2)
        linarith
      have hmul := mul_lt_mul_of_pos_right hcoef hlogn_pos
      linarith
    -- Step 4: Exponential bound `S^{τ - 1}(N) ≤ 2^d * S^{T₀}(N)` and valuation bound.
    have hT0_odd : Odd (syracuseIter T₀ N) :=
      Nat.odd_iff.mpr (syracuseIter_mod_two_be (stripTwos_mod_two (by omega)) T₀)
    have hpred_eq : syracuseIter (τ - 1) N = syracuseIter d (syracuseIter T₀ N) := by
      rw [← syracuseIter_add]
      congr 1; dsimp only [d]; omega
    have hpred_le : (syracuseIter (τ - 1) N : ℝ) ≤ (2 : ℝ) ^ d * (syracuseIter T₀ N : ℝ) := by
      rw [hpred_eq]
      exact_mod_cast syracuseIter_le_pow_two_mul hT0_odd d
    set x := syracuseIter (τ - 1) N
    have hx_pos : 1 ≤ x := by
      have hmod : x % 2 = 1 := syracuseIter_mod_two_be (stripTwos_mod_two (by omega)) (τ - 1)
      omega
    have h2v_lt : (2 : ℝ) ^ syracuseVal x < 4 * (2 : ℝ) ^ d * (n : ℝ) ^ ε₀ := by
      have hmul_nat : 2 ^ syracuseVal x ≤ 4 * x := by
        have h1 := syracuseVal_mul_syracuseStep x
        have h2 : 1 ≤ syracuseStep x := syracuseStep_pos x
        have h3 : 2 ^ syracuseVal x ≤ 2 ^ syracuseVal x * syracuseStep x :=
          Nat.le_mul_of_pos_right _ h2
        omega
      have hmulR : (2 : ℝ) ^ syracuseVal x ≤ 4 * (x : ℝ) := by exact_mod_cast hmul_nat
      have h1 : 4 * (x : ℝ) ≤ 4 * ((2 : ℝ) ^ d * (syracuseIter T₀ N : ℝ)) := by linarith
      have h2 : 4 * ((2 : ℝ) ^ d * (syracuseIter T₀ N : ℝ)) < 4 * ((2 : ℝ) ^ d * (n : ℝ) ^ ε₀) := by
        have hpos' : (0 : ℝ) < 4 * (2 : ℝ) ^ d := by positivity
        nlinarith
      linarith
    have hlog_v : (syracuseVal x : ℝ) * Real.log 2 <
        2 * Real.log 2 + (d : ℝ) * Real.log 2 + ε₀ * Real.log (n : ℝ) := by
      have h1 := Real.log_lt_log (by positivity) h2v_lt
      rw [Real.log_pow, Real.log_mul (by positivity) (ne_of_gt (Real.rpow_pos_of_pos hn_pos _)),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_rpow hn_pos,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h1
      norm_num at h1; linarith
    have hv_lt : (syracuseVal x : ℝ) < 2 + (d : ℝ) + (ε₀ / Real.log 2) * Real.log (n : ℝ) := by
      have hdiv := (lt_div_iff₀ hlog2_pos).mpr hlog_v
      have hrew : (2 * Real.log 2 + (d : ℝ) * Real.log 2 + ε₀ * Real.log (n : ℝ)) / Real.log 2 =
          2 + (d : ℝ) + (ε₀ / Real.log 2) * Real.log (n : ℝ) := by
        field_simp [ne_of_gt hlog2_pos]
      linarith
    have h2_le : (2 : ℝ) ≤ (δ' / 2) * Real.log (n : ℝ) := by
      have h := (div_le_iff₀ hδ').mp hlogn_big2; linarith
    have he_log2 : ε₀ / Real.log 2 < 2 * ε₀ := by
      rw [div_lt_iff₀ hlog2_pos]; nlinarith
    have hmul_e : (ε₀ / Real.log 2) * Real.log (n : ℝ) < 2 * ε₀ * Real.log (n : ℝ) :=
      mul_lt_mul_of_pos_right he_log2 hlogn_pos
    have h5e : 5 * ε₀ * Real.log (n : ℝ) ≤ (5 * δ' / 12) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlogn_pos)
    linarith
  linarith only [hmono, hor, htr_d1, hlw]

/-- Elementary ratio concentration helper: from `|τ / L - c| < δ₁` and `|τ_C / L - 3 c| < δ₁`
with `δ₁ ≤ min (c / 2) (δ * c / 24)` (`c > 0`, `L > 0`), deduce `|τ / τ_C - 1/3| < δ`,
`|1 - τ / τ_C - 2/3| < δ`, and `|τ_C / τ - 3| < δ / 3`! -/
private theorem parity_ratios_of_times {τ τ_C L c δ δ₁ : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    (hδ1_c : δ₁ ≤ c / 2) (hδ1_d : δ₁ ≤ δ * c / 24)
    (hτ : |τ / L - c| < δ₁) (hτC : |τ_C / L - 3 * c| < δ₁) :
    0 < τ ∧ 0 < τ_C ∧ |τ / τ_C - 1 / 3| < δ ∧ |(1 - τ / τ_C) - 2 / 3| < δ ∧ |τ_C / τ - 3| < δ / 3 := by
  have hτ_lo : c / 2 < τ / L := by have := (abs_lt.mp hτ).1; linarith
  have hτC_lo : 3 * c / 2 < τ_C / L := by
    have := (abs_lt.mp hτC).1; linarith
  have hτ_pos : 0 < τ := by
    have := (lt_div_iff₀ hL).mp hτ_lo; linarith [mul_pos (by positivity : 0 < c / 2) hL]
  have hτC_pos : 0 < τ_C := by
    have := (lt_div_iff₀ hL).mp hτC_lo; linarith [mul_pos (by positivity : 0 < 3 * c / 2) hL]
  have hdiff4 : |τ_C / L - 3 * (τ / L)| < 4 * δ₁ := by
    have htri := abs_add_le (τ_C / L - 3 * c) (-(3 * (τ / L - c)))
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
    have hrew : (τ_C / L - 3 * c) + -(3 * (τ / L - c)) = τ_C / L - 3 * (τ / L) := by ring
    rw [hrew] at htri
    linarith
  have hratio3 : |τ_C / τ - 3| < δ / 3 := by
    have hrew : τ_C / τ - 3 = (τ_C / L - 3 * (τ / L)) / (τ / L) := by
      field_simp [ne_of_gt hτ_pos, ne_of_gt hL]
    rw [hrew, abs_div, abs_of_pos (div_pos hτ_pos hL), div_lt_iff₀ (div_pos hτ_pos hL)]
    have h1 : 4 * δ₁ ≤ (δ / 3) * (c / 2) := by linarith
    have h2 : (δ / 3) * (c / 2) < (δ / 3) * (τ / L) := mul_lt_mul_of_pos_left hτ_lo (by positivity)
    linarith
  have hratio13 : |τ / τ_C - 1 / 3| < δ := by
    have hrew : τ / τ_C - 1 / 3 = -(τ_C / L - 3 * (τ / L)) / (3 * (τ_C / L)) := by
      field_simp [ne_of_gt hτC_pos, ne_of_gt hL]; ring
    rw [hrew, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 3 * (τ_C / L)),
      div_lt_iff₀ (by positivity : 0 < 3 * (τ_C / L))]
    have h1 : 4 * δ₁ ≤ δ * (3 * (3 * c / 2)) := by
      have hrew2 : δ * (3 * (3 * c / 2)) = (9 / 2 : ℝ) * (δ * c) := by ring
      nlinarith
    have h2 : δ * (3 * (3 * c / 2)) < δ * (3 * (τ_C / L)) := by
      apply mul_lt_mul_of_pos_left _ hδ; linarith
    linarith
  have hratio23 : |(1 - τ / τ_C) - 2 / 3| < δ := by
    have hrew : (1 - τ / τ_C) - 2 / 3 = -(τ / τ_C - 1 / 3) := by ring
    rwa [hrew, abs_neg]
  exact ⟨hτ_pos, hτC_pos, hratio13, hratio23, hratio3⟩

/-- **Theorem 3A (`tao_collatz_parity_law_rpow_superpoly`)**:
for every `ε ∈ (0, 1)`, `δ > 0`, and `A : ℕ`, there exists `C > 0` such that for all `X ≥ 2`,
the number of `n ∈ Finset.Icc 2 X` failing ANY of:
1. `reachesLe (n^ε) N ∧ collatzReachesLe (n^ε) n ∧ 1 ≤ τ ∧ 1 ≤ τ_C`,
2. `|(collatzOddSteps τ_C n : ℝ) / τ_C - 1 / 3| < δ`,
3. `|(collatzEvenSteps τ_C n : ℝ) / τ_C - 2 / 3| < δ`,
4. `|(τ_C : ℝ) / τ - 3| < δ`,
5. `|((syracuseVals τ N).sum : ℝ) / τ - 2| < δ`
(where `N := stripTwos n`, `τ := firstPassageTime (n^ε) N`, `τ_C := collatzFirstPassageTime (n^ε) n`),
is at most `C * X / (Real.log X)^A`! -/
theorem tao_collatz_parity_law_rpow_superpoly {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        1 ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) ∧
        1 ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n ∧
        |(collatzOddSteps (collatzFirstPassageTime ((n : ℝ) ^ ε) n) n : ℝ) /
            (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) - 1 / 3| < δ ∧
        |(collatzEvenSteps (collatzFirstPassageTime ((n : ℝ) ^ ε) n) n : ℝ) /
            (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) - 2 / 3| < δ ∧
        |(collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - 3| < δ ∧
        |((syracuseVals (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n)).sum : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - 2| < δ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter_be
  set c : ℝ := (1 - ε) / Real.log (4 / 3 : ℝ)
  have hc_pos : 0 < c := div_pos (by linarith) h43_pos
  set δ₁ : ℝ := min (c / 2) (min (δ * c / 24) ((ε / 4) / Real.log (4 / 3 : ℝ)))
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set η : ℝ := δ * c / 4
  have hη_pos : 0 < η := by positivity
  obtain ⟨C_ht, hCht_pos, hht⟩ := tao_hitting_time_rpow_superpoly hε0 hε1 hδ₁_pos A
  obtain ⟨C_ps, hCps_pos, hps⟩ :=
    syracuse_partial_sum_flln_all_superpoly (ε := ε / 2) (η := η) (by linarith) (by linarith) hη_pos A
  refine ⟨C_ht + C_ps, by positivity, fun X hX => ?_⟩
  let BadHT := (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
    reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
    collatzReachesLe ((n : ℝ) ^ ε) n ∧
    |(firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
      (1 - ε) / Real.log (4 / 3 : ℝ)| < δ₁ ∧
    |(collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) / Real.log (n : ℝ) -
      3 * (1 - ε) / Real.log (4 / 3 : ℝ)| < δ₁))
  let BadPS := (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
    Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
    (twoVal n : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 ∧
    ∀ m ≤ ⌊((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
      |((syracuseVals m (stripTwos n)).sum : ℝ) - 2 * (m : ℝ)| ≤ η * Real.log (n : ℝ)))
  have hsub :
      (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        1 ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) ∧
        1 ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n ∧
        |(collatzOddSteps (collatzFirstPassageTime ((n : ℝ) ^ ε) n) n : ℝ) /
            (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) - 1 / 3| < δ ∧
        |(collatzEvenSteps (collatzFirstPassageTime ((n : ℝ) ^ ε) n) n : ℝ) /
            (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) - 2 / 3| < δ ∧
        |(collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - 3| < δ ∧
        |((syracuseVals (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n)).sum : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - 2| < δ)) ⊆
      BadHT ∪ BadPS := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union]
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    have hht_ok : reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        |(firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log (n : ℝ) - c| < δ₁ ∧
        |(collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) / Real.log (n : ℝ) - 3 * c| < δ₁ := by
      by_contra hneg
      apply h1
      refine Finset.mem_filter.mpr ⟨hn.1, fun h => hneg ?_⟩
      dsimp only [c]
      have hrew : 3 * ((1 - ε) / Real.log (4 / 3 : ℝ)) = 3 * (1 - ε) / Real.log (4 / 3 : ℝ) := by ring
      rw [hrew]; exact h
    have hps_ok : Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
        (twoVal n : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 ∧
        ∀ m ≤ ⌊((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
          |((syracuseVals m (stripTwos n)).sum : ℝ) - 2 * (m : ℝ)| ≤ η * Real.log (n : ℝ) := by
      by_contra hneg; exact h2 (Finset.mem_filter.mpr ⟨hn.1, hneg⟩)
    apply hn.2
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn.1).1
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    set N := stripTwos n
    set τ := firstPassageTime ((n : ℝ) ^ ε) N
    set τ_C := collatzFirstPassageTime ((n : ℝ) ^ ε) n
    have ⟨hτ_posR, hτC_posR, h13, h23, h3⟩ := parity_ratios_of_times hlogn_pos hc_pos hδ
      (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)) hht_ok.2.2.1 hht_ok.2.2.2
    have hτ1 : 1 ≤ τ := by
      have : 0 < τ := Nat.cast_pos.mp hτ_posR; omega
    have hτC1 : 1 ≤ τ_C := by
      have : 0 < τ_C := Nat.cast_pos.mp hτC_posR; omega
    have hodd_eq : collatzOddSteps τ_C n = τ :=
      collatzOddSteps_collatzFirstPassageTime_eq (by omega) hht_ok.1
    have heven_eq : (collatzEvenSteps τ_C n : ℝ) / (τ_C : ℝ) = 1 - (τ : ℝ) / (τ_C : ℝ) := by
      have hpart : (τ : ℝ) + (collatzEvenSteps τ_C n : ℝ) = (τ_C : ℝ) := by
        have h := collatzOddSteps_add_evenSteps τ_C n
        rw [hodd_eq] at h; exact_mod_cast h
      field_simp [ne_of_gt hτC_posR]; linarith
    have htau_le_Thalf : τ ≤ ⌊((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊ := by
      have hhi := (abs_lt.mp hht_ok.2.2.1).2
      have hδ1_e : δ₁ ≤ (ε / 4) / Real.log (4 / 3 : ℝ) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have h1' : (τ : ℝ) / Real.log (n : ℝ) < (1 - ε / 2) / Real.log (4 / 3 : ℝ) := by
        have hrew : c + (ε / 4) / Real.log (4 / 3 : ℝ) = (1 - 3 * ε / 4) / Real.log (4 / 3 : ℝ) := by
          dsimp only [c]; ring
        have hle : (1 - 3 * ε / 4) / Real.log (4 / 3 : ℝ) ≤ (1 - ε / 2) / Real.log (4 / 3 : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt h43_pos)
        linarith
      exact Nat.le_floor (le_of_lt ((div_lt_iff₀ hlogn_pos).mp h1'))
    have hsum_avg : |((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - 2| < δ := by
      have hdev := hps_ok.2.2 τ htau_le_Thalf
      have hrew : ((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - 2 =
          (((syracuseVals τ N).sum : ℝ) - 2 * (τ : ℝ)) / (τ : ℝ) := by
        field_simp [ne_of_gt hτ_posR]
      rw [hrew, abs_div, abs_of_pos hτ_posR, div_lt_iff₀ hτ_posR]
      have hτ_lo : (c / 2) * Real.log (n : ℝ) < (τ : ℝ) := by
        have h1' := (abs_lt.mp hht_ok.2.2.1).1
        have h2' : c / 2 < (τ : ℝ) / Real.log (n : ℝ) := by
          have : δ₁ ≤ c / 2 := min_le_left _ _; linarith
        exact (lt_div_iff₀ hlogn_pos).mp h2'
      have hη_lt : η * Real.log (n : ℝ) < δ * (τ : ℝ) := by
        have h1' : η * Real.log (n : ℝ) = (δ / 2) * ((c / 2) * Real.log (n : ℝ)) := by
          dsimp only [η]; ring
        have h2' := mul_lt_mul_of_pos_left hτ_lo (by positivity : 0 < δ / 2)
        have h3' : (δ / 2) * (τ : ℝ) < δ * (τ : ℝ) := by nlinarith
        linarith
      linarith
    refine ⟨hht_ok.1, hht_ok.2.1, hτ1, hτC1, ?_, ?_, ?_, hsum_avg⟩
    · rwa [hodd_eq]
    · rwa [heven_eq]
    · linarith
  have hcard :
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        1 ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) ∧
        1 ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n ∧
        |(collatzOddSteps (collatzFirstPassageTime ((n : ℝ) ^ ε) n) n : ℝ) /
            (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) - 1 / 3| < δ ∧
        |(collatzEvenSteps (collatzFirstPassageTime ((n : ℝ) ^ ε) n) n : ℝ) /
            (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) - 2 / 3| < δ ∧
        |(collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - 3| < δ ∧
        |((syracuseVals (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n)) (stripTwos n)).sum : ℝ) /
            (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) - 2| < δ))).card : ℝ) ≤
      (BadHT.card : ℝ) + (BadPS.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have h1 : (BadHT.card : ℝ) ≤ C_ht * (X : ℝ) / (Real.log (X : ℝ)) ^ A := hht X hX
  have h2 : (BadPS.card : ℝ) ≤ C_ps * (X : ℝ) / (Real.log (X : ℝ)) ^ A := hps X hX
  have hsum : C_ht * (X : ℝ) / (Real.log (X : ℝ)) ^ A + C_ps * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
      (C_ht + C_ps) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
  linarith only [hcard, h1, h2, hsum]

/-- **Theorem 3B (`tao_collatz_parity_law_natDensityOne`)**:
for every diverging `f : ℕ → ℝ` with `∀ ε > 0, ∃ N_ε, ∀ n ≥ N_ε, f n ≤ (n : ℝ)^ε` and every `δ > 0`,
on a set of natural density `1`, orbits reach `≤ f(n)` and satisfy simultaneously:
- `collatzOddSteps / τ_C → 1/3`,
- `collatzEvenSteps / τ_C → 2/3`,
- `τ_C / τ → 3`, AND
- `(syracuseVals τ (stripTwos n)).sum / τ → 2`! -/
theorem tao_collatz_parity_law_natDensityOne {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos n) ∧
      collatzReachesLe (f n) n ∧
      1 ≤ firstPassageTime (f n) (stripTwos n) ∧
      1 ≤ collatzFirstPassageTime (f n) n ∧
      |(collatzOddSteps (collatzFirstPassageTime (f n) n) n : ℝ) /
          (collatzFirstPassageTime (f n) n : ℝ) - 1 / 3| < δ ∧
      |(collatzEvenSteps (collatzFirstPassageTime (f n) n) n : ℝ) /
          (collatzFirstPassageTime (f n) n : ℝ) - 2 / 3| < δ ∧
      |(collatzFirstPassageTime (f n) n : ℝ) /
          (firstPassageTime (f n) (stripTwos n) : ℝ) - 3| < δ ∧
      |((syracuseVals (firstPassageTime (f n) (stripTwos n)) (stripTwos n)).sum : ℝ) /
          (firstPassageTime (f n) (stripTwos n) : ℝ) - 2| < δ) := by
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter_be
  have h43_le : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := log_four_thirds_le_third_be
  set c : ℝ := 1 / Real.log (4 / 3 : ℝ)
  have hc_ge3 : 3 ≤ c := by
    dsimp only [c]; rw [le_div_iff₀ h43_pos]; linarith
  have hc_pos : 0 < c := by linarith
  set δ₁ : ℝ := min (c / 2) (δ * c / 24)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have hlw := lagarias_weiss_joint_natDensityOne hf hf_sub hδ₁_pos
  have htv0 := upperNatDensity_twoVal_ge_log_eq_zero (c := δ / 2) (by positivity)
  have hlast := syracuse_last_val_o_log_natDensityOne hf hf_sub (δ' := δ / 2) (by positivity)
  rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff] at hlw hlast ⊢
  apply le_antisymm _ (upperNatDensity_nonneg _)
  let E1 : ℕ → Prop := fun n => ¬ (
    reachesLe (f n) (stripTwos n) ∧
    collatzReachesLe (f n) n ∧
    |(firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
      1 / Real.log (4 / 3 : ℝ)| < δ₁ ∧
    |(collatzFirstPassageTime (f n) n : ℝ) / Real.log (n : ℝ) -
      3 / Real.log (4 / 3 : ℝ)| < δ₁)
  let E2 : ℕ → Prop := fun n => (δ / 2) * Real.log (n : ℝ) ≤ (twoVal n : ℝ)
  let E3 : ℕ → Prop := fun n => ¬ (
    reachesLe (f n) (stripTwos n) ∧
    1 ≤ firstPassageTime (f n) (stripTwos n) ∧
    (syracuseVal (syracuseIter (firstPassageTime (f n) (stripTwos n) - 1) (stripTwos n)) : ℝ) <
      (δ / 2) * Real.log (n : ℝ))
  have hE1 : upperNatDensity E1 = 0 := hlw
  have hE2 : upperNatDensity E2 = 0 := htv0
  have hE3 : upperNatDensity E3 = 0 := hlast
  set N₀ : ℕ := max 3 (⌈Real.exp (4 / δ)⌉₊ + 1)
  have hor12 := upperNatDensity_or_le E1 E2
  have hor123 := upperNatDensity_or_le (fun n => E1 n ∨ E2 n) E3
  have hmono : upperNatDensity (fun n : ℕ => ¬ (
      reachesLe (f n) (stripTwos n) ∧
      collatzReachesLe (f n) n ∧
      1 ≤ firstPassageTime (f n) (stripTwos n) ∧
      1 ≤ collatzFirstPassageTime (f n) n ∧
      |(collatzOddSteps (collatzFirstPassageTime (f n) n) n : ℝ) /
          (collatzFirstPassageTime (f n) n : ℝ) - 1 / 3| < δ ∧
      |(collatzEvenSteps (collatzFirstPassageTime (f n) n) n : ℝ) /
          (collatzFirstPassageTime (f n) n : ℝ) - 2 / 3| < δ ∧
      |(collatzFirstPassageTime (f n) n : ℝ) /
          (firstPassageTime (f n) (stripTwos n) : ℝ) - 3| < δ ∧
      |((syracuseVals (firstPassageTime (f n) (stripTwos n)) (stripTwos n)).sum : ℝ) /
          (firstPassageTime (f n) (stripTwos n) : ℝ) - 2| < δ)) ≤
      upperNatDensity (fun n => (E1 n ∨ E2 n) ∨ E3 n) := by
    apply upperNatDensity_mono_eventually (N₀ := N₀)
    intro n hn hfail
    by_contra hgood
    push Not at hgood
    rcases hgood with ⟨⟨h1, h2⟩, h3⟩
    have ⟨hr_f, hcr_f, hs_abs, hc_abs⟩ :
        reachesLe (f n) (stripTwos n) ∧
        collatzReachesLe (f n) n ∧
        |(firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) - c| < δ₁ ∧
        |(collatzFirstPassageTime (f n) n : ℝ) / Real.log (n : ℝ) - 3 * c| < δ₁ := by
      have hrew : 3 * c = 3 / Real.log (4 / 3 : ℝ) := by dsimp only [c]; ring
      rw [hrew]; exact h1
    have htv_lt : (twoVal n : ℝ) < (δ / 2) * Real.log (n : ℝ) := lt_of_not_ge h2
    have ⟨_, hτ1, hlast_lt⟩ := h3
    apply hfail
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
    have hlogn_ge : 4 / δ ≤ Real.log (n : ℝ) := by
      have h1' : Real.exp (4 / δ) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have := le_trans (le_max_right 3 _) hn; omega))
      have h2' := Real.log_le_log (Real.exp_pos _) h1'
      rwa [Real.log_exp] at h2'
    have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) hlogn_ge
    set N := stripTwos n
    set τ := firstPassageTime (f n) N
    set τ_C := collatzFirstPassageTime (f n) n
    have ⟨hτ_posR, hτC_posR, h13, h23, h3_ratio⟩ := parity_ratios_of_times hlogn_pos hc_pos hδ
      (min_le_left _ _) (min_le_right _ _) hs_abs hc_abs
    have hτC1 : 1 ≤ τ_C := by
      have : 0 < τ_C := Nat.cast_pos.mp hτC_posR; omega
    have hodd_eq : collatzOddSteps τ_C n = τ :=
      collatzOddSteps_collatzFirstPassageTime_eq (by omega) hr_f
    have heven_eq : (collatzEvenSteps τ_C n : ℝ) / (τ_C : ℝ) = 1 - (τ : ℝ) / (τ_C : ℝ) := by
      have hpart : (τ : ℝ) + (collatzEvenSteps τ_C n : ℝ) = (τ_C : ℝ) := by
        have h := collatzOddSteps_add_evenSteps τ_C n
        rw [hodd_eq] at h; exact_mod_cast h
      field_simp [ne_of_gt hτC_posR]; linarith
    -- Exact sandwich on `(syracuseVals τ N).sum` from `t_{τ - 1} < τ_C ≤ t_τ`!
    have hup_nat : τ_C ≤ twoVal n + (τ + (syracuseVals τ N).sum) := by
      have h := collatzFirstPassageTime_le_add_syracuseCollatzSteps (by omega : 1 ≤ n) hr_f
      rwa [syracuseCollatzSteps_eq_add_sum] at h
    have hlo_nat : twoVal n + ((τ - 1) + (syracuseVals (τ - 1) N).sum) < τ_C := by
      have h := add_syracuseCollatzSteps_pred_lt_collatzFirstPassageTime (by omega : 1 ≤ n) hr_f hτ1
      rwa [syracuseCollatzSteps_eq_add_sum] at h
    have hsum_split : (syracuseVals τ N).sum =
        (syracuseVals (τ - 1) N).sum + syracuseVal (syracuseIter (τ - 1) N) := by
      have h1' : τ = (τ - 1) + 1 := by omega
      conv_lhs => rw [h1', syracuseVals_add, List.sum_append]
      simp [syracuseVals]
    have hS_lo_R : (τ_C : ℝ) - (τ : ℝ) - (twoVal n : ℝ) ≤ ((syracuseVals τ N).sum : ℝ) := by
      have hR : (τ_C : ℝ) ≤ (twoVal n : ℝ) + ((τ : ℝ) + ((syracuseVals τ N).sum : ℝ)) := by
        exact_mod_cast hup_nat
      linarith
    have hS_hi_R : ((syracuseVals τ N).sum : ℝ) <
        (τ_C : ℝ) - (τ : ℝ) + 1 + (syracuseVal (syracuseIter (τ - 1) N) : ℝ) := by
      have hnat : (syracuseVals τ N).sum + τ < τ_C + 1 + syracuseVal (syracuseIter (τ - 1) N) := by
        omega
      have hR : ((syracuseVals τ N).sum : ℝ) + (τ : ℝ) <
          (τ_C : ℝ) + 1 + (syracuseVal (syracuseIter (τ - 1) N) : ℝ) := by exact_mod_cast hnat
      linarith
    have hτ_ge_32 : (3 / 2 : ℝ) * Real.log (n : ℝ) < (τ : ℝ) := by
      have h1' := (abs_lt.mp hs_abs).1
      have h2' : c / 2 < (τ : ℝ) / Real.log (n : ℝ) := by
        have : δ₁ ≤ c / 2 := min_le_left _ _; linarith
      have h3' := (lt_div_iff₀ hlogn_pos).mp h2'
      nlinarith
    have htv_div : (twoVal n : ℝ) / (τ : ℝ) < δ / 3 := by
      rw [div_lt_iff₀ hτ_posR]
      have h1' : (δ / 2) * Real.log (n : ℝ) = (δ / 3) * ((3 / 2 : ℝ) * Real.log (n : ℝ)) := by ring
      have h2' := mul_lt_mul_of_pos_left hτ_ge_32 (by positivity : 0 < δ / 3)
      linarith
    have hlast_div : (1 + (syracuseVal (syracuseIter (τ - 1) N) : ℝ)) / (τ : ℝ) < δ / 2 := by
      rw [div_lt_iff₀ hτ_posR]
      have h1_le : (1 : ℝ) ≤ (δ / 4) * Real.log (n : ℝ) := by
        have h := (div_le_iff₀ hδ).mp hlogn_ge; linarith
      have hnum : 1 + (syracuseVal (syracuseIter (τ - 1) N) : ℝ) < (3 * δ / 4) * Real.log (n : ℝ) := by
        linarith
      have h1' : (3 * δ / 4) * Real.log (n : ℝ) = (δ / 2) * ((3 / 2 : ℝ) * Real.log (n : ℝ)) := by ring
      have h2' := mul_lt_mul_of_pos_left hτ_ge_32 (by positivity : 0 < δ / 2)
      linarith
    have hsum_avg : |((syracuseVals τ N).sum : ℝ) / (τ : ℝ) - 2| < δ := by
      have hlo_div : (τ_C : ℝ) / (τ : ℝ) - 1 - (twoVal n : ℝ) / (τ : ℝ) ≤
          ((syracuseVals τ N).sum : ℝ) / (τ : ℝ) := by
        have h := div_le_div_of_nonneg_right hS_lo_R (le_of_lt hτ_posR)
        rw [sub_div, sub_div, div_self (ne_of_gt hτ_posR)] at h; exact h
      have hhi_div : ((syracuseVals τ N).sum : ℝ) / (τ : ℝ) <
          (τ_C : ℝ) / (τ : ℝ) - 1 + (1 + (syracuseVal (syracuseIter (τ - 1) N) : ℝ)) / (τ : ℝ) := by
        have h := div_lt_div_of_pos_right hS_hi_R hτ_posR
        have hrew : ((τ_C : ℝ) - (τ : ℝ) + 1 + (syracuseVal (syracuseIter (τ - 1) N) : ℝ)) / (τ : ℝ) =
            (τ_C : ℝ) / (τ : ℝ) - 1 + (1 + (syracuseVal (syracuseIter (τ - 1) N) : ℝ)) / (τ : ℝ) := by
          field_simp [ne_of_gt hτ_posR]; ring
        linarith
      have h3' := abs_lt.mp h3_ratio
      rw [abs_lt]
      constructor <;> linarith
    refine ⟨hr_f, hcr_f, hτ1, hτC1, ?_, ?_, ?_, hsum_avg⟩
    · rwa [hodd_eq]
    · rwa [heven_eq]
    · linarith
  linarith only [hmono, hor123, hor12, hE1, hE2, hE3]

/-- **Corollary 3C (`tao_collatz_parity_law_ap_natDensityOne`)**:
exact `1/3` odd / `2/3` even Collatz parity law, `τ_C / τ → 3`, and average halving `S_τ / τ → 2`
in EVERY arithmetic progression `a * n + b` (`a ≥ 1`) down to every diverging `f(n) = o(n^ε)`
in `HasNatDensityOne`! -/
theorem tao_collatz_parity_law_ap_natDensityOne {a : ℕ} (ha : 1 ≤ a) (b : ℕ)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos (a * n + b)) ∧
      collatzReachesLe (f n) (a * n + b) ∧
      1 ≤ firstPassageTime (f n) (stripTwos (a * n + b)) ∧
      1 ≤ collatzFirstPassageTime (f n) (a * n + b) ∧
      |(collatzOddSteps (collatzFirstPassageTime (f n) (a * n + b)) (a * n + b) : ℝ) /
          (collatzFirstPassageTime (f n) (a * n + b) : ℝ) - 1 / 3| < δ ∧
      |(collatzEvenSteps (collatzFirstPassageTime (f n) (a * n + b)) (a * n + b) : ℝ) /
          (collatzFirstPassageTime (f n) (a * n + b) : ℝ) - 2 / 3| < δ ∧
      |(collatzFirstPassageTime (f n) (a * n + b) : ℝ) /
          (firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) - 3| < δ ∧
      |((syracuseVals (firstPassageTime (f n) (stripTwos (a * n + b))) (stripTwos (a * n + b))).sum : ℝ) /
          (firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) - 2| < δ) := by
  let fTilde : ℕ → ℝ := fun k => f ((k - b) / a)
  have hfTilde : Filter.Tendsto fTilde Filter.atTop Filter.atTop := by
    refine hf.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro K
    refine ⟨a * K + b, fun k hk => ?_⟩
    calc
      K = (a * K) / a := (Nat.mul_div_right K (by omega)).symm
      _ ≤ (k - b) / a := Nat.div_le_div_right (by omega)
  have hfTilde_sub : ∀ ε : ℝ, 0 < ε → ∃ M_ε : ℕ, ∀ k : ℕ, M_ε ≤ k → fTilde k ≤ (k : ℝ) ^ ε := by
    intro ε hε
    obtain ⟨N_ε, hN_ε⟩ := hf_sub ε hε
    refine ⟨a * N_ε + b, fun k hk => ?_⟩
    have hge : N_ε ≤ (k - b) / a := by
      calc
        N_ε = (a * N_ε) / a := (Nat.mul_div_right N_ε (by omega)).symm
        _ ≤ (k - b) / a := Nat.div_le_div_right (by omega)
    have hle : (k - b) / a ≤ k := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
    exact le_trans (hN_ε _ hge) (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) (le_of_lt hε))
  have hmain := hasNatDensityOne_ap_of_hasNatDensityOne
    (tao_collatz_parity_law_natDensityOne hfTilde hfTilde_sub hδ) ha b
  have heq : (fun n : ℕ =>
      reachesLe (fTilde (a * n + b)) (stripTwos (a * n + b)) ∧
      collatzReachesLe (fTilde (a * n + b)) (a * n + b) ∧
      1 ≤ firstPassageTime (fTilde (a * n + b)) (stripTwos (a * n + b)) ∧
      1 ≤ collatzFirstPassageTime (fTilde (a * n + b)) (a * n + b) ∧
      |(collatzOddSteps (collatzFirstPassageTime (fTilde (a * n + b)) (a * n + b)) (a * n + b) : ℝ) /
          (collatzFirstPassageTime (fTilde (a * n + b)) (a * n + b) : ℝ) - 1 / 3| < δ ∧
      |(collatzEvenSteps (collatzFirstPassageTime (fTilde (a * n + b)) (a * n + b)) (a * n + b) : ℝ) /
          (collatzFirstPassageTime (fTilde (a * n + b)) (a * n + b) : ℝ) - 2 / 3| < δ ∧
      |(collatzFirstPassageTime (fTilde (a * n + b)) (a * n + b) : ℝ) /
          (firstPassageTime (fTilde (a * n + b)) (stripTwos (a * n + b)) : ℝ) - 3| < δ ∧
      |((syracuseVals (firstPassageTime (fTilde (a * n + b)) (stripTwos (a * n + b)))
            (stripTwos (a * n + b))).sum : ℝ) /
          (firstPassageTime (fTilde (a * n + b)) (stripTwos (a * n + b)) : ℝ) - 2| < δ) =
      (fun n : ℕ =>
        reachesLe (f n) (stripTwos (a * n + b)) ∧
        collatzReachesLe (f n) (a * n + b) ∧
        1 ≤ firstPassageTime (f n) (stripTwos (a * n + b)) ∧
        1 ≤ collatzFirstPassageTime (f n) (a * n + b) ∧
        |(collatzOddSteps (collatzFirstPassageTime (f n) (a * n + b)) (a * n + b) : ℝ) /
            (collatzFirstPassageTime (f n) (a * n + b) : ℝ) - 1 / 3| < δ ∧
        |(collatzEvenSteps (collatzFirstPassageTime (f n) (a * n + b)) (a * n + b) : ℝ) /
            (collatzFirstPassageTime (f n) (a * n + b) : ℝ) - 2 / 3| < δ ∧
        |(collatzFirstPassageTime (f n) (a * n + b) : ℝ) /
            (firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) - 3| < δ ∧
        |((syracuseVals (firstPassageTime (f n) (stripTwos (a * n + b)))
              (stripTwos (a * n + b))).sum : ℝ) /
            (firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) - 2| < δ) := by
    funext n
    have hdiv : (a * n + b - b) / a = n := by
      rw [Nat.add_sub_cancel, Nat.mul_div_right n (by omega)]
    dsimp only [fTilde]
    rw [hdiv]
  rwa [heq] at hmain

end CollatzParityLaws

end
