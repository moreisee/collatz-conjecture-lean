module

public import Collatz.TaoProp114
public import Collatz.TaoSection2

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tao (2019) Section 3 Proposition 1.8, Good-Tube Tails, and Section 4 First-Passage Bounds

Building directly on `Collatz.TaoProp114` (finite-truncation Chernoff bounds) and
`Collatz.TaoSection2` (pure-`ℕ` Syracuse affine form & log-odd AP bounds), this file formalizes:

1. **Tao Section 3 — Proposition 1.8 (`syracuseVals_tv_le_of_mod_two_pow_tv`, `logOddProb_syracuseVals_tv`)**:
   - Exact finite-truncation total-variation comparison between `syracuseVals n N` under ANY
     odd-supported probability weight `w` on a `Finset ℕ` and the truncated `Geom(2)^n` law
     `geomTruncProb n P`, using `TaoReduction.exists_unique_mod_of_syracuseVals` and
     `TaoProp114.geomTrunc_upper_three_mul` (zero Stirling's formula, zero `MeasureTheory`).
   - Instantiation on `logOddProb a b` via `TaoSection2.logOddProb_mod_two_pow_tv`.
2. **Good-Tube Event & Chernoff Tail Bound (`goodTube`, `logOddProb_not_goodTube`)**:
   - Uniformly for `x ≥ Real.exp (10 ^ 20)`, `y ∈ [x^taoAlpha, x^(taoAlpha^2)]`, and every
     `n' ≤ ⌊Real.log x / (10 * Real.log 2)⌋₊`, the bad-tube probability decays as
     `≤ C * (Real.log x)^(-1/5)` (via passing to `n₀ = ⌊Real.log x / (10 * Real.log 2)⌋₊`
     and applying `logOddProb_syracuseVals_tv` + `TaoProp114.geomTrunc_slice_chernoff`).
3. **Section 4 First-Passage Failure & Boundary-Strip Bounds (`tao_prop_110_fail`,
   `logOddProb_firstPassageTime_not_mem_Iy`)**:
   - Proves the first two clauses of `Prop110Bound` (`¬ reachesLe x N` tail `≤ C * (Real.log x)^(-1/5)`).
   - Proves the multiplicative boundary-strip bound for `firstPassageTime x N ∉ I_y`.
4. **Deterministic Good-Tube First-Passage Window Equivalences**:
   - `goodTube_firstPassage_implies_mid_window` & `mid_window_goodTube_implies_firstPassage`,
     providing the exact two-way event sandwich between `E (firstPassageLoc x N)` and the
     `(n, a, M)` decomposition for `Collatz/TaoProp110.lean`.
-/

@[expose] public section

/-!
## 1. Tao Section 3: Proposition 1.8 (Exact Finite-Truncation Total-Variation Bound)
-/

section TaoProp108TV

open scoped Classical

/-- Finite-truncation `Geom(2)^n` probability of a predicate `Q : List ℕ → Prop` on
`Fin n → Fin P` (with positive valuations `(t i).val + 1 ∈ {1, ..., P}`). -/
noncomputable def geomTruncProb (n P : ℕ) (Q : List ℕ → Prop) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => Q (List.ofFn (fun i => (t i).val + 1))),
    geomTupleWeight t

theorem geomTruncProb_nonneg (n P : ℕ) (Q : List ℕ → Prop) :
    0 ≤ geomTruncProb n P Q :=
  Finset.sum_nonneg fun t _ => geomTupleWeight_nonneg t

theorem geomTruncProb_mono (n P : ℕ) {Q₁ Q₂ : List ℕ → Prop} (h : ∀ as, Q₁ as → Q₂ as) :
    geomTruncProb n P Q₁ ≤ geomTruncProb n P Q₂ := by
  unfold geomTruncProb
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact h _ ht
  · intro t _ _; exact geomTupleWeight_nonneg t

private theorem list_ofFn_sum_eq {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private theorem one_sub_pow_ge_bernoulli {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hmul : (1 - (n : ℝ) * u) * (1 - u) ≤ (1 - u) ^ n * (1 - u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hquad : 1 - ((n : ℝ) + 1) * u ≤ (1 - (n : ℝ) * u) * (1 - u) := by
      have hnn : 0 ≤ (n : ℝ) * u ^ 2 := by positivity
      nlinarith
    linarith

/-- Residue cylinder `{r < 2^n' | r % 2^(1 + s) = u}` has cardinality `2 ^ (n' - 1 - s)`. -/
private theorem card_residue_lift_pow_two {s n' u : ℕ} (hle : 1 + s ≤ n')
    (hu : u < 2 ^ (1 + s)) :
    ((Finset.range (2 ^ n')).filter (fun r => r % 2 ^ (1 + s) = u)).card = 2 ^ (n' - (1 + s)) := by
  set M := 2 ^ (1 + s)
  set K := 2 ^ (n' - (1 + s))
  have hMK : M * K = 2 ^ n' := by
    dsimp only [M, K]; rw [← pow_add]; congr 1; omega
  have heq : (Finset.range (2 ^ n')).filter (fun r => r % M = u) =
      (Finset.range K).image (fun j => u + j * M) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hr_lt, hr_mod⟩
      refine ⟨r / M, ?_, ?_⟩
      · have hdiv : r / M < K := by
          by_contra hge; push Not at hge
          have h1 : M * K ≤ M * (r / M) := Nat.mul_le_mul_left M hge
          have h2 : M * (r / M) ≤ r := Nat.mul_div_le r M
          omega
        exact hdiv
      · have hdm := Nat.div_add_mod r M
        rw [hr_mod] at hdm
        linarith [mul_comm M (r / M)]
    · rintro ⟨j, hj_lt, rfl⟩
      refine ⟨?_, ?_⟩
      · have h1 : j + 1 ≤ K := hj_lt
        have h2 : (j + 1) * M ≤ K * M := Nat.mul_le_mul_right M h1
        have h3 : (j + 1) * M = M + j * M := by ring
        rw [mul_comm K M, hMK] at h2
        omega
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  rw [heq, Finset.card_image_of_injective _ (fun x y hxy => by
    have hM : 0 < M := Nat.two_pow_pos (1 + s)
    have hmul : x * M = y * M := by omega
    exact Nat.eq_of_mul_eq_mul_right hM hmul), Finset.card_range]

/-- **Core Small-Sum Cylinder Discrepancy**: for any odd-supported weight `w` on `S`, any
`n ≥ 1`, `n' ≥ 1`, `P ≥ n'`, and any predicate `Q : List ℕ → Prop`, the small-sum (`sum < n'`)
component of `P_w(Q (syracuseVals n x))` differs from the small-sum component of `geomTruncProb n P Q`
by at most the mod-`2^n'` total-variation error `D`. -/
private theorem small_sum_tv_bound {S : Finset ℕ} {w : ℕ → ℝ}
    (hw_odd : ∀ x ∈ S, Odd x)
    {n n' P : ℕ} (_hn : 1 ≤ n) (hn' : 1 ≤ n') (hP : n' ≤ P)
    (Q : List ℕ → Prop) :
    let SmallQ : Finset (Fin n → Fin P) :=
      Finset.univ.filter (fun t : Fin n → Fin P =>
        (∑ i : Fin n, ((t i).val + 1)) < n' ∧ Q (List.ofFn (fun i => (t i).val + 1)))
    |(∑ x ∈ S.filter (fun x => (syracuseVals n x).sum < n' ∧ Q (syracuseVals n x)), w x) -
      (∑ t ∈ SmallQ, geomTupleWeight t)| ≤
      ∑ r ∈ (Finset.range (2 ^ n')).filter Odd,
        |(∑ x ∈ S.filter (fun x => x % 2 ^ n' = r), w x) - (2 : ℝ) ^ (-((n' : ℤ) - 1))| := by
  intro SmallQ
  -- Helper: canonical list and residue cylinder `cyl t ⊆ (range (2^n')).filter Odd` for each `t ∈ SmallQ`.
  let toList : (Fin n → Fin P) → List ℕ := fun t => List.ofFn (fun i => (t i).val + 1)
  have htoList_len : ∀ t, (toList t).length = n := fun t => by simp [toList]
  have htoList_sum : ∀ t, (toList t).sum = ∑ i : Fin n, ((t i).val + 1) :=
    fun t => list_ofFn_sum_eq _
  have htoList_pos : ∀ t, ∀ a ∈ toList t, 1 ≤ a := by
    intro t a ha
    rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
    omega
  have htoList_inj : Function.Injective toList := by
    intro t₁ t₂ heq
    funext i
    have hget := congrArg (fun l => l[i.val]?) heq
    simp only [toList, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
    have hi_eq : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.eta i i.isLt
    rw [hi_eq] at hget
    exact Fin.ext (by omega)
  let cyl : (Fin n → Fin P) → Finset ℕ := fun t =>
    (Finset.range (2 ^ n')).filter (fun r => Odd r ∧ syracuseVals n r = toList t)
  -- For every `t ∈ SmallQ`, `cyl t` equals `{r < 2^n' | r % 2^(1 + sum t) = u}` and has card `2^(n' - 1 - sum t)`.
  have hcyl_props : ∀ t ∈ SmallQ,
      (∀ x ∈ S, syracuseVals n x = toList t ↔ x % 2 ^ n' ∈ cyl t) ∧
      ((cyl t).card : ℝ) * (2 : ℝ) ^ (-((n' : ℤ) - 1)) = geomTupleWeight t := by
    intro t ht
    have hlt_n' : (toList t).sum < n' := by
      rw [htoList_sum]; exact (Finset.mem_filter.mp ht).2.1
    have h1s_le : 1 + (toList t).sum ≤ n' := by omega
    rcases exists_unique_mod_of_syracuseVals (toList t) (htoList_pos t) with
      ⟨u, hu_lt, hu_odd, hu_iff⟩
    rw [htoList_len] at hu_iff
    have hdvd : 2 ^ (1 + (toList t).sum) ∣ 2 ^ n' := Nat.pow_dvd_pow 2 h1s_le
    have hcyl_eq : cyl t = (Finset.range (2 ^ n')).filter (fun r => r % 2 ^ (1 + (toList t).sum) = u) := by
      ext r
      simp only [cyl, Finset.mem_filter, hu_iff r]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [hcyl_eq]
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mod_lt x (Nat.two_pow_pos n'), true_and]
      rw [Nat.mod_mod_of_dvd x hdvd, ← hu_iff x]
      exact ⟨fun h => ⟨hw_odd x hx, h⟩, fun h => h.2⟩
    · rw [hcyl_eq, card_residue_lift_pow_two h1s_le hu_lt]
      unfold geomTupleWeight
      rw [← htoList_sum t]
      have hzpow : (2 : ℝ) ^ (-((n' : ℤ) - 1)) = ((2 : ℝ) ^ (n' - 1))⁻¹ := by
        have hsub : -((n' : ℤ) - 1) = -((n' - 1 : ℕ) : ℤ) := by omega
        rw [hsub, zpow_neg, zpow_natCast]
      rw [hzpow, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
      have hsplit : n' - 1 = (n' - (1 + (toList t).sum)) + (toList t).sum := by omega
      have h2pos : (2 : ℝ) ^ (n' - (1 + (toList t).sum)) ≠ 0 := by positivity
      have h2spos : (2 : ℝ) ^ (toList t).sum ≠ 0 := by positivity
      conv_lhs => rw [hsplit, pow_add, mul_inv]
      field_simp [h2pos, h2spos]
  -- Pairwise disjointness of `cyl t` for `t₁ ≠ t₂`.
  have hcyl_disj : Set.PairwiseDisjoint (SmallQ : Set (Fin n → Fin P)) cyl := by
    intro t₁ _ t₂ _ hne
    show Disjoint (cyl t₁) (cyl t₂)
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    have h1 := (Finset.mem_filter.mp hr₁).2.2
    have h2 := (Finset.mem_filter.mp hr₂).2.2
    exact hne (htoList_inj (h1.symm.trans h2))
  -- Every `x ∈ S` with `(syracuseVals n x).sum < n' ∧ Q (syracuseVals n x)` maps uniquely to `t ∈ SmallQ`.
  have hS_split :
      ∑ x ∈ S.filter (fun x => (syracuseVals n x).sum < n' ∧ Q (syracuseVals n x)), w x =
        ∑ t ∈ SmallQ, ∑ r ∈ cyl t, ∑ x ∈ S.filter (fun x => x % 2 ^ n' = r), w x := by
    -- Express LHS as fiber sum over `r ∈ SmallQ.biUnion cyl` of `x % 2^n' = r`.
    have hfilt_eq : S.filter (fun x => (syracuseVals n x).sum < n' ∧ Q (syracuseVals n x)) =
        S.filter (fun x => x % 2 ^ n' ∈ SmallQ.biUnion cyl) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hxS, hsum, hQ⟩
        refine ⟨hxS, ?_⟩
        have hlen : (syracuseVals n x).length = n := syracuseVals_length n x
        have hpos := syracuseVals_pos_of_odd (k := n) (hw_odd x hxS)
        let t : Fin n → Fin P := fun i =>
          ⟨(syracuseVals n x)[i.val]'(by omega) - 1, by
            have hmem : (syracuseVals n x)[i.val]'(by omega) ∈ syracuseVals n x := List.getElem_mem _
            have h1 := hpos _ hmem
            have hle_sum : (syracuseVals n x)[i.val]'(by omega) ≤ (syracuseVals n x).sum :=
              List.le_sum_of_mem hmem
            omega⟩
        have ht_list : toList t = syracuseVals n x := by
          apply List.ext_getElem
          · simp [toList, hlen]
          · intro i hi1 hi2
            simp only [toList, List.getElem_ofFn, t]
            have hmem : (syracuseVals n x)[i]'hi2 ∈ syracuseVals n x := List.getElem_mem _
            have h1 := hpos _ hmem
            omega
        have ht_mem : t ∈ SmallQ := by
          simp only [SmallQ, Finset.mem_filter, Finset.mem_univ, true_and]
          change (∑ i : Fin n, ((t i).val + 1)) < n' ∧ Q (toList t)
          rw [← htoList_sum, ht_list]
          exact ⟨hsum, hQ⟩
        exact ⟨t, ht_mem, (hcyl_props t ht_mem).1 x hxS |>.mp ht_list.symm⟩
      · rintro ⟨hxS, t, ht, hr_mem⟩
        have hvals : syracuseVals n x = toList t := (hcyl_props t ht).1 x hxS |>.mpr hr_mem
        have ht' := (Finset.mem_filter.mp ht).2
        refine ⟨hxS, ?_, ?_⟩
        · rw [hvals, htoList_sum]; exact ht'.1
        · rw [hvals]; exact ht'.2
    rw [hfilt_eq, ← Finset.sum_biUnion hcyl_disj]
    -- Fiber sum of `x ∈ S` with `x % 2^n' ∈ SmallQ.biUnion cyl` by `g x = x % 2^n'`.
    symm
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := S.filter (fun x => x % 2 ^ n' ∈ SmallQ.biUnion cyl))
      (t := SmallQ.biUnion cyl)
      (g := fun x => x % 2 ^ n')
      (fun x hx => (Finset.mem_filter.mp hx).2)]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxS, hmod⟩; exact ⟨⟨hxS, hmod.symm ▸ hr⟩, hmod⟩
    · rintro ⟨⟨hxS, _⟩, hmod⟩; exact ⟨hxS, hmod⟩
  have hG_split :
      ∑ t ∈ SmallQ, geomTupleWeight t =
        ∑ t ∈ SmallQ, ∑ _r ∈ cyl t, (2 : ℝ) ^ (-((n' : ℤ) - 1)) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.sum_const, nsmul_eq_mul, (hcyl_props t ht).2]
  rw [hS_split, hG_split, ← Finset.sum_sub_distrib]
  have hsub_inner :
      ∑ t ∈ SmallQ,
        ((∑ r ∈ cyl t, ∑ x ∈ S.filter (fun x => x % 2 ^ n' = r), w x) -
          (∑ _r ∈ cyl t, (2 : ℝ) ^ (-((n' : ℤ) - 1)))) =
      ∑ r ∈ SmallQ.biUnion cyl,
        ((∑ x ∈ S.filter (fun x => x % 2 ^ n' = r), w x) - (2 : ℝ) ^ (-((n' : ℤ) - 1))) := by
    rw [Finset.sum_biUnion hcyl_disj]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_sub_distrib]
  rw [hsub_inner]
  have htri := Finset.abs_sum_le_sum_abs
    (fun r => (∑ x ∈ S.filter (fun x => x % 2 ^ n' = r), w x) - (2 : ℝ) ^ (-((n' : ℤ) - 1)))
    (SmallQ.biUnion cyl)
  have hsub_odd : SmallQ.biUnion cyl ⊆ (Finset.range (2 ^ n')).filter Odd := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨t, _, hrt⟩
    simp only [cyl, Finset.mem_filter] at hrt ⊢
    exact ⟨hrt.1, hrt.2.1⟩
  exact le_trans htri (Finset.sum_le_sum_of_subset_of_nonneg hsub_odd (fun _ _ _ => abs_nonneg _))

/-- **Tao (2019), Section 3, Proposition 1.8 (`syracuseVals_tv_le_of_mod_two_pow_tv`)**:
for ANY probability distribution `w` supported on odd integers in a finite set `S`, any `n ≥ 1`,
`n' ≥ 3 * n`, `P ≥ n'`, and ANY valuation predicate `Q : List ℕ → Prop`, the probability of
`Q (syracuseVals n x)` under `w` differs from `geomTruncProb n P Q` by at most
`2 * D + 2 * (8 / 9)^n + n * (1 / 2)^P`, where `D` is the mod-`2^n'` total-variation distance
of `w` from uniform on odd residues! -/
theorem syracuseVals_tv_le_of_mod_two_pow_tv {S : Finset ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ x ∈ S, 0 ≤ w x)
    (hw_sum : ∑ x ∈ S, w x = 1)
    (hw_odd : ∀ x ∈ S, Odd x)
    {n n' P : ℕ} (hn : 1 ≤ n) (hn' : 3 * n ≤ n') (hP : n' ≤ P)
    (Q : List ℕ → Prop) :
    |(∑ x ∈ S.filter (fun x => Q (syracuseVals n x)), w x) - geomTruncProb n P Q| ≤
      2 * (∑ r ∈ (Finset.range (2 ^ n')).filter Odd,
        |(∑ x ∈ S.filter (fun x => x % 2 ^ n' = r), w x) - (2 : ℝ) ^ (-((n' : ℤ) - 1))|) +
      2 * (8 / 9 : ℝ) ^ n + (n : ℝ) * (1 / 2 : ℝ) ^ P := by
  set D : ℝ := ∑ r ∈ (Finset.range (2 ^ n')).filter Odd,
    |(∑ x ∈ S.filter (fun x => x % 2 ^ n' = r), w x) - (2 : ℝ) ^ (-((n' : ℤ) - 1))|
  have hn'1 : 1 ≤ n' := by omega
  -- Split `w`-side and `geom`-side into `sum < n'` vs `n' ≤ sum`.
  set A := ∑ x ∈ S.filter (fun x => (syracuseVals n x).sum < n' ∧ Q (syracuseVals n x)), w x
  set B := ∑ x ∈ S.filter (fun x => ¬ ((syracuseVals n x).sum < n') ∧ Q (syracuseVals n x)), w x
  have hW_split : ∑ x ∈ S.filter (fun x => Q (syracuseVals n x)), w x = A + B := by
    have h := (Finset.sum_filter_add_sum_filter_not (S.filter (fun x => Q (syracuseVals n x)))
      (fun x => (syracuseVals n x).sum < n') w).symm
    refine h.trans (congrArg₂ (· + ·) ?_ ?_)
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter]; tauto
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter]; tauto
  set C := ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P =>
      (∑ i : Fin n, ((t i).val + 1)) < n' ∧ Q (List.ofFn (fun i => (t i).val + 1))),
    geomTupleWeight t
  set E := ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P =>
      ¬ ((∑ i : Fin n, ((t i).val + 1)) < n') ∧ Q (List.ofFn (fun i => (t i).val + 1))),
    geomTupleWeight t
  have hG_split : geomTruncProb n P Q = C + E := by
    unfold geomTruncProb
    have h := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun t : Fin n → Fin P => Q (List.ofFn (fun i => (t i).val + 1))))
      (fun t : Fin n → Fin P => (∑ i : Fin n, ((t i).val + 1)) < n') geomTupleWeight).symm
    refine h.trans (congrArg₂ (· + ·) ?_ ?_)
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  -- Small-sum discrepancy `|A - C| ≤ D`.
  have hAC : |A - C| ≤ D := small_sum_tv_bound hw_odd hn hn'1 hP Q
  -- Tail of `geom`: `0 ≤ E ≤ (8/9)^n`.
  have hG_tail_all :
      ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => ¬ ((∑ i : Fin n, ((t i).val + 1)) < n')),
        geomTupleWeight t ≤ (8 / 9 : ℝ) ^ n := by
    refine le_trans ?_ (geomTrunc_upper_three_mul n P)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ht ⊢
      omega
    · intro t _ _; exact geomTupleWeight_nonneg t
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun t _ => geomTupleWeight_nonneg t
  have hE_le : E ≤ (8 / 9 : ℝ) ^ n := by
    refine le_trans ?_ hG_tail_all
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.1
    · intro t _ _; exact geomTupleWeight_nonneg t
  -- Tail of `w`: `0 ≤ B ≤ D + (8/9)^n + n * (1/2)^P`.
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun x hx => hw_nn x (Finset.mem_filter.mp hx).1
  have hB_le : B ≤ D + (8 / 9 : ℝ) ^ n + (n : ℝ) * (1 / 2 : ℝ) ^ P := by
    have hB_le_all : B ≤ ∑ x ∈ S.filter (fun x => ¬ ((syracuseVals n x).sum < n')), w x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
      · intro x hx _; exact hw_nn x (Finset.mem_filter.mp hx).1
    have hW_all :
        (∑ x ∈ S.filter (fun x => (syracuseVals n x).sum < n'), w x) +
          (∑ x ∈ S.filter (fun x => ¬ ((syracuseVals n x).sum < n')), w x) = 1 := by
      rw [← hw_sum]
      exact Finset.sum_filter_add_sum_filter_not S (fun x => (syracuseVals n x).sum < n') w
    have hG_all :
        (∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => (∑ i : Fin n, ((t i).val + 1)) < n'),
          geomTupleWeight t) +
        (∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => ¬ ((∑ i : Fin n, ((t i).val + 1)) < n')),
          geomTupleWeight t) = (1 - (1 / 2 : ℝ) ^ P) ^ n := by
      rw [← sum_geomTupleWeight n P]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun t : Fin n → Fin P => (∑ i : Fin n, ((t i).val + 1)) < n') geomTupleWeight
    have htrue := small_sum_tv_bound (w := w) hw_odd hn hn'1 hP (fun _ => True)
    dsimp only at htrue
    have htrue' :
        |(∑ x ∈ S.filter (fun x => (syracuseVals n x).sum < n'), w x) -
          (∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => (∑ i : Fin n, ((t i).val + 1)) < n'),
            geomTupleWeight t)| ≤ D := by
      refine le_trans (le_of_eq ?_) htrue
      congr 1; congr 1
      · exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl
      · exact Finset.sum_congr (by ext t; simp) fun _ _ => rfl
    have hbern := one_sub_pow_ge_bernoulli (u := (1 / 2 : ℝ) ^ P) (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) n
    have hdiff := (abs_le.mp htrue').1
    linarith
  -- Combine via triangle inequality.
  rw [hW_split, hG_split]
  have hrew : (A + B) - (C + E) = (A - C) + (B - E) := by ring
  rw [hrew]
  have htri : |(A - C) + (B - E)| ≤ |A - C| + |B - E| := abs_add_le _ _
  have hBE : |B - E| ≤ B + E := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-- **Proposition 1.8 Instantiated on `logOddProb a b`**:
for `a ≥ 4`, `b ≥ 2 * a`, `n ≥ 1`, `n' ≥ 3 * n`, `P ≥ n'`, `2^n' ≤ a / 4`, and ANY `Q : List ℕ → Prop`,
`|logOddProb a b (fun N => Q (syracuseVals n N)) - geomTruncProb n P Q| ≤
  12 * 2^n' / (a * Real.log (b / a)) + 2 * (8/9)^n + n * (1/2)^P`. -/
theorem logOddProb_syracuseVals_tv {a b : ℝ} {n n' P : ℕ}
    (ha : 4 ≤ a) (hab : 2 * a ≤ b)
    (hn : 1 ≤ n) (hn' : 3 * n ≤ n') (hP : n' ≤ P)
    (hq : ((2 ^ n' : ℕ) : ℝ) ≤ a / 4)
    (Q : List ℕ → Prop) :
    |logOddProb a b (fun N => Q (syracuseVals n N)) - geomTruncProb n P Q| ≤
      12 * ((2 ^ n' : ℕ) : ℝ) / (a * Real.log (b / a)) +
        2 * (8 / 9 : ℝ) ^ n + (n : ℝ) * (1 / 2 : ℝ) ^ P := by
  have hS_pos : 0 < logOddSum a b := logOddSum_pos_of_ge_four ha hab
  let w : ℕ → ℝ := fun x => ((1 : ℝ) / (x : ℝ)) / logOddSum a b
  have hw_nn : ∀ x ∈ logOddSet a b, 0 ≤ w x := fun _ _ => by dsimp only [w]; positivity
  have hw_sum : ∑ x ∈ logOddSet a b, w x = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hS_pos)
  have hw_odd : ∀ x ∈ logOddSet a b, Odd x := fun x hx => (Finset.mem_filter.mp hx).2
  have hprob_eq : ∀ (R : ℕ → Prop) [DecidablePred R],
      ∑ x ∈ (logOddSet a b).filter R, w x = logOddProb a b R := by
    intro R _
    dsimp only [w]
    rw [← Finset.sum_div]
    unfold logOddProb
    congr 1
    exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
  have htv := syracuseVals_tv_le_of_mod_two_pow_tv hw_nn hw_sum hw_odd hn hn' hP Q
  rw [hprob_eq] at htv
  have hD_eq :
      ∑ r ∈ (Finset.range (2 ^ n')).filter Odd,
        |(∑ x ∈ (logOddSet a b).filter (fun x => x % 2 ^ n' = r), w x) -
          (2 : ℝ) ^ (-((n' : ℤ) - 1))| =
      ∑ r ∈ (Finset.range (2 ^ n')).filter Odd,
        |logOddProb a b (fun x => x % 2 ^ n' = r) - (2 : ℝ) ^ (-((n' : ℤ) - 1))| := by
    apply Finset.sum_congr rfl
    intro r _
    rw [hprob_eq (fun x => x % 2 ^ n' = r)]
  rw [hD_eq] at htv
  have hmod := logOddProb_mod_two_pow_tv ha hab (by omega : 1 ≤ n') hq
  have h12 : 2 * (6 * ((2 ^ n' : ℕ) : ℝ) / (a * Real.log (b / a))) =
      12 * ((2 ^ n' : ℕ) : ℝ) / (a * Real.log (b / a)) := by ring
  linarith

end TaoProp108TV

/-!
## 2. Good-Tube Event, Chernoff Tail Bound, and Section 4 First-Passage Bounds
-/

section GoodTubeAndSection4

open scoped Classical

/-- Good-tube valuation condition: `as` has length `n'`, all entries `≥ 1`, and every prefix sum
stays within `(Real.log x)^(3/5)` of its expectation `2 * j`. -/
def goodTube (x : ℝ) (n' : ℕ) (as : List ℕ) : Prop :=
  as.length = n' ∧ (∀ a ∈ as, 1 ≤ a) ∧
    ∀ j ≤ n', |((as.take j).sum : ℝ) - 2 * (j : ℝ)| < (Real.log x) ^ ((3 : ℝ) / 5)

/-- Prefix compatibility of `syracuseVals`: `(syracuseVals n N).take k = syracuseVals k N` for `k ≤ n`. -/
theorem syracuseVals_take {k n : ℕ} (h : k ≤ n) (N : ℕ) :
    (syracuseVals n N).take k = syracuseVals k N := by
  induction k generalizing n N with
  | zero => simp [syracuseVals]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [syracuseVals, List.take_succ_cons, ih (by omega : k ≤ n)]

/-- Suffix compatibility of `syracuseVals`:
`(syracuseVals n N).drop k = syracuseVals (n - k) (syracuseIter k N)` for `k ≤ n`. -/
theorem syracuseVals_drop {k n : ℕ} (h : k ≤ n) (N : ℕ) :
    (syracuseVals n N).drop k = syracuseVals (n - k) (syracuseIter k N) := by
  induction k generalizing n N with
  | zero => simp [syracuseIter_zero]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [syracuseVals, List.drop_succ_cons, syracuseIter_succ, Nat.succ_sub_succ_eq_sub]
      exact ih (by omega : k ≤ n) (syracuseStep N)

/-- Append decomposition `syracuseVals (a + b) N = syracuseVals a N ++ syracuseVals b (syracuseIter a N)`. -/
theorem syracuseVals_add (a b N : ℕ) :
    syracuseVals (a + b) N = syracuseVals a N ++ syracuseVals b (syracuseIter a N) := by
  induction a generalizing N with
  | zero => simp [syracuseVals, syracuseIter_zero]
  | succ a ih =>
    rw [Nat.succ_add, syracuseVals, syracuseVals, syracuseIter_succ, List.cons_append, ih]

/-- Prefix sum of `List.ofFn (fun i => (t i).val + 1)` equals `tupleSliceSum t 0 j`. -/
theorem tupleSliceSum_zero_eq_take_sum {n P : ℕ} (t : Fin n → Fin P) {j : ℕ} (hj : j ≤ n) :
    ((List.ofFn (fun i : Fin n => (t i).val + 1)).take j).sum = tupleSliceSum t 0 j := by
  induction j with
  | zero =>
    simp [tupleSliceSum_zero_zero]
  | succ j ih =>
    have hj_lt : j < n := by omega
    have hlen : j < (List.ofFn (fun i : Fin n => (t i).val + 1)).length := by simpa using hj_lt
    rw [List.take_succ_eq_append_getElem hlen, List.sum_append, List.sum_singleton,
      ih (le_of_lt hj_lt), List.getElem_ofFn, tupleSliceSum_succ_right t hj_lt]

/-- Prefix monotonicity of `goodTube`: `goodTube x n₀ (syracuseVals n₀ N)` implies
`goodTube x n' (syracuseVals n' N)` for all `n' ≤ n₀`. -/
theorem goodTube_prefix {x : ℝ} {n' n₀ N : ℕ} (h : n' ≤ n₀)
    (hgt : goodTube x n₀ (syracuseVals n₀ N)) :
    goodTube x n' (syracuseVals n' N) := by
  rcases hgt with ⟨_, hpos, hdev⟩
  refine ⟨syracuseVals_length n' N, ?_, ?_⟩
  · intro a ha
    rw [← syracuseVals_take h N] at ha
    exact hpos a (List.mem_of_mem_take ha)
  · intro j hj
    rw [← syracuseVals_take h N, List.take_take, Nat.min_eq_left hj]
    exact hdev j (le_trans hj h)

/-! ### Elementary Numerical & Exponential Comparison Lemmas for `L = Real.log x ≥ 10^20` -/

private theorem log_four_thirds_le_third : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  linarith

private theorem ten_rpow_eq {a : ℕ} {q : ℝ} (h : (20 : ℝ) * q = (a : ℝ)) :
    (10 : ℝ) ^ a = ((10 : ℝ) ^ (20 : ℕ)) ^ q := by
  rw [← Real.rpow_natCast (10 : ℝ) 20, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, h,
    Real.rpow_natCast]

private theorem rpow_ge_of_log_ge_1e20 {L : ℝ} (hL : (10 : ℝ) ^ 20 ≤ L) :
    (10 : ℝ) ^ 4 ≤ L ^ ((1 : ℝ) / 5) ∧
    (10 : ℝ) ^ 2 ≤ L ^ ((1 : ℝ) / 10) ∧
    (10 : ℝ) ^ 6 ≤ L ^ ((3 : ℝ) / 10) ∧
    (10 : ℝ) ^ 8 ≤ L ^ ((2 : ℝ) / 5) := by
  have h1 : (10 : ℝ) ^ 4 ≤ L ^ ((1 : ℝ) / 5) :=
    (ten_rpow_eq (a := 4) (q := (1 : ℝ) / 5) (by norm_num)).trans_le
      (Real.rpow_le_rpow (by positivity) hL (by norm_num))
  have h2 : (10 : ℝ) ^ 2 ≤ L ^ ((1 : ℝ) / 10) :=
    (ten_rpow_eq (a := 2) (q := (1 : ℝ) / 10) (by norm_num)).trans_le
      (Real.rpow_le_rpow (by positivity) hL (by norm_num))
  have h3 : (10 : ℝ) ^ 6 ≤ L ^ ((3 : ℝ) / 10) :=
    (ten_rpow_eq (a := 6) (q := (3 : ℝ) / 10) (by norm_num)).trans_le
      (Real.rpow_le_rpow (by positivity) hL (by norm_num))
  have h4 : (10 : ℝ) ^ 8 ≤ L ^ ((2 : ℝ) / 5) :=
    (ten_rpow_eq (a := 8) (q := (2 : ℝ) / 5) (by norm_num)).trans_le
      (Real.rpow_le_rpow (by positivity) hL (by norm_num))
  exact ⟨h1, h2, h3, h4⟩

private theorem rpow_hierarchy_of_ge_1e20 {L : ℝ} (hL : (10 : ℝ) ^ 20 ≤ L) :
    L ^ ((4 : ℝ) / 5) * (10 : ℝ) ^ 4 ≤ L ∧
    L ^ ((7 : ℝ) / 10) * (10 : ℝ) ^ 6 ≤ L ∧
    L ^ ((3 : ℝ) / 5) * (10 : ℝ) ^ 2 ≤ L ^ ((7 : ℝ) / 10) ∧
    L ^ ((3 : ℝ) / 5) * (10 : ℝ) ^ 8 ≤ L ∧
    L ^ ((3 : ℝ) / 5) * (10 : ℝ) ^ 4 ≤ L ^ ((4 : ℝ) / 5) := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have ⟨h15, h110, h310, h25⟩ := rpow_ge_of_log_ge_1e20 hL
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      L ^ ((4 : ℝ) / 5) * (10 : ℝ) ^ 4
          ≤ L ^ ((4 : ℝ) / 5) * L ^ ((1 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_left h15 (le_of_lt (Real.rpow_pos_of_pos hL_pos _))
      _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
  · calc
      L ^ ((7 : ℝ) / 10) * (10 : ℝ) ^ 6
          ≤ L ^ ((7 : ℝ) / 10) * L ^ ((3 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left h310 (le_of_lt (Real.rpow_pos_of_pos hL_pos _))
      _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
  · calc
      L ^ ((3 : ℝ) / 5) * (10 : ℝ) ^ 2
          ≤ L ^ ((3 : ℝ) / 5) * L ^ ((1 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left h110 (le_of_lt (Real.rpow_pos_of_pos hL_pos _))
      _ = L ^ ((7 : ℝ) / 10) := by rw [← Real.rpow_add hL_pos]; norm_num
  · calc
      L ^ ((3 : ℝ) / 5) * (10 : ℝ) ^ 8
          ≤ L ^ ((3 : ℝ) / 5) * L ^ ((2 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_left h25 (le_of_lt (Real.rpow_pos_of_pos hL_pos _))
      _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
  · calc
      L ^ ((3 : ℝ) / 5) * (10 : ℝ) ^ 4
          ≤ L ^ ((3 : ℝ) / 5) * L ^ ((1 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_left h15 (le_of_lt (Real.rpow_pos_of_pos hL_pos _))
      _ = L ^ ((4 : ℝ) / 5) := by rw [← Real.rpow_add hL_pos]; norm_num

/-- Elementary polynomial-vs-exponential bound: for ALL `u > 0`, `u ^ 6 * exp (-u) ≤ 6 ^ 6`. -/
private theorem pow_six_mul_exp_neg_le {u : ℝ} (hu : 0 ≤ u) :
    u ^ 6 * Real.exp (-u) ≤ (6 : ℝ) ^ 6 := by
  have h1 : u / 6 ≤ Real.exp (u / 6) := by
    have := Real.add_one_le_exp (u / 6); linarith
  have h6 : (u / 6) ^ 6 ≤ Real.exp u := by
    calc
      (u / 6) ^ 6 ≤ (Real.exp (u / 6)) ^ 6 := pow_le_pow_left₀ (by positivity) h1 6
      _ = Real.exp ((6 : ℕ) * (u / 6)) := (Real.exp_nat_mul (u / 6) 6).symm
      _ = Real.exp u := by congr 1; norm_num; ring
  have hmul := mul_le_mul_of_nonneg_right h6 (le_of_lt (Real.exp_pos (-u)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, div_pow] at hmul
  have hpos6 : (0 : ℝ) < (6 : ℝ) ^ 6 := by positivity
  have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt hpos6)
  have hcancel : (6 : ℝ) ^ 6 * (u ^ 6 / (6 : ℝ) ^ 6 * Real.exp (-u)) = u ^ 6 * Real.exp (-u) := by
    field_simp [ne_of_gt hpos6]
  linarith

/-- For ALL `L > 0`, `L * exp (-(1/2) * L^(1/5)) ≤ 3000000 * L^(-1/5)`. -/
private theorem mul_exp_neg_half_fifth_le {L : ℝ} (hL : 0 < L) :
    L * Real.exp (-((1 / 2 : ℝ) * L ^ ((1 : ℝ) / 5))) ≤ 3000000 * L ^ (-(1 / 5 : ℝ)) := by
  set u : ℝ := (1 / 2 : ℝ) * L ^ ((1 : ℝ) / 5)
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have h6 := pow_six_mul_exp_neg_le hu
  have hu6_eq : u ^ 6 = (1 / 64 : ℝ) * L ^ ((6 : ℝ) / 5) := by
    dsimp only [u]
    rw [mul_pow, ← Real.rpow_natCast (L ^ ((1 : ℝ) / 5)) 6, ← Real.rpow_mul (le_of_lt hL)]
    norm_num
  rw [hu6_eq] at h6
  have hL65 : L ^ ((6 : ℝ) / 5) * Real.exp (-u) ≤ 3000000 := by
    have hnum : (64 : ℝ) * (6 : ℝ) ^ 6 ≤ 3000000 := by norm_num
    nlinarith
  have hL15_pos : 0 < L ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hL _
  have hmul := mul_le_mul_of_nonneg_right hL65 (le_of_lt (Real.rpow_pos_of_pos hL (-(1 / 5 : ℝ))))
  have hrew : L ^ ((6 : ℝ) / 5) * Real.exp (-u) * L ^ (-(1 / 5 : ℝ)) = L * Real.exp (-u) := by
    calc
      L ^ ((6 : ℝ) / 5) * Real.exp (-u) * L ^ (-(1 / 5 : ℝ))
          = (L ^ ((6 : ℝ) / 5) * L ^ (-(1 / 5 : ℝ))) * Real.exp (-u) := by ring
      _ = L ^ ((6 : ℝ) / 5 + -(1 / 5 : ℝ)) * Real.exp (-u) := by rw [← Real.rpow_add hL]
      _ = L * Real.exp (-u) := by norm_num
  linarith

/-- Elementary `exp(-u) ≤ 1 / u` for all `u > 0`. -/
private theorem exp_neg_le_inv {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 1 / u := by
  have h1 : u ≤ Real.exp u := by have := Real.add_one_le_exp u; linarith
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-u)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  rw [le_div_iff₀ hu]; linarith

/-- Elementary `(2 : ℝ) ^ (3 * n₀) ≤ x ^ (3 / 10)` and `(3 : ℝ) ^ n₀ ≤ x ^ (4 / 25)` for
`n₀ = ⌊Real.log x / (10 * Real.log 2)⌋₊`. -/
private theorem pow_n0_bounds {x : ℝ} (hx : Real.exp ((10 : ℝ) ^ 20) ≤ x) :
    let n₀ := ⌊Real.log x / (10 * Real.log 2)⌋₊
    let L := Real.log x
    (10 : ℝ) ^ 20 ≤ L ∧
    L / 10 ≤ (n₀ : ℝ) ∧
    (n₀ : ℝ) ≤ L / (10 * Real.log 2) ∧
    (n₀ : ℝ) ≤ L / 6 ∧
    ((2 ^ (3 * n₀) : ℕ) : ℝ) ≤ x ^ ((3 : ℝ) / 10) ∧
    ((3 ^ n₀ : ℕ) : ℝ) ≤ x ^ ((4 : ℝ) / 25) ∧
    ((3 ^ n₀ : ℕ) : ℝ) < x / 2 := by
  intro n₀ L
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : (10 : ℝ) ^ 20 ≤ L := by
    dsimp only [L]
    have h := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := log_two_gt_069
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070
  have hn0_le : (n₀ : ℝ) ≤ L / (10 * Real.log 2) :=
    Nat.floor_le (by positivity)
  have hn0_gt : L / (10 * Real.log 2) - 1 < (n₀ : ℝ) := by
    have := Nat.lt_floor_add_one (L / (10 * Real.log 2))
    linarith
  have hn0_ge : L / 10 ≤ (n₀ : ℝ) := by
    have hdiv : L / 7 ≤ L / (10 * Real.log 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    linarith
  have hn0_le6 : (n₀ : ℝ) ≤ L / 6 := by
    have hdiv : L / (10 * Real.log 2) ≤ L / 6 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    linarith
  have h2pow : ((2 ^ (3 * n₀) : ℕ) : ℝ) ≤ x ^ ((3 : ℝ) / 10) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have hlog : Real.log ((2 : ℝ) ^ (3 * n₀)) ≤ Real.log (x ^ ((3 : ℝ) / 10)) := by
      rw [Real.log_pow, Real.log_rpow hx_pos, Nat.cast_mul, Nat.cast_ofNat]
      have hmul := mul_le_mul_of_nonneg_right hn0_le (le_of_lt hlog2_pos)
      have hrew : L / (10 * Real.log 2) * Real.log 2 = L / 10 := by
        field_simp [ne_of_gt hlog2_pos]
      rw [hrew] at hmul
      linarith
    exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hx_pos _)).mp hlog
  have h3pow : ((3 ^ n₀ : ℕ) : ℝ) ≤ x ^ ((4 : ℝ) / 25) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have hlog3_lt : Real.log 3 < (8 / 5 : ℝ) * Real.log 2 := by
      have := log_three_div_log_two_lt
      rwa [div_lt_iff₀ hlog2_pos] at this
    have hlog : Real.log ((3 : ℝ) ^ n₀) ≤ Real.log (x ^ ((4 : ℝ) / 25)) := by
      rw [Real.log_pow, Real.log_rpow hx_pos]
      have h1 : (n₀ : ℝ) * Real.log 3 ≤ (n₀ : ℝ) * ((8 / 5 : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left (le_of_lt hlog3_lt) (Nat.cast_nonneg n₀)
      have h2 : (n₀ : ℝ) * Real.log 2 ≤ L / 10 := by
        have hmul := mul_le_mul_of_nonneg_right hn0_le (le_of_lt hlog2_pos)
        have hrew : L / (10 * Real.log 2) * Real.log 2 = L / 10 := by
          field_simp [ne_of_gt hlog2_pos]
        rwa [hrew] at hmul
      linarith
    exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hx_pos _)).mp hlog
  have h3lt_half : ((3 ^ n₀ : ℕ) : ℝ) < x / 2 := by
    have hlog : Real.log (x ^ ((4 : ℝ) / 25)) < Real.log (x / 2) := by
      rw [Real.log_rpow hx_pos, Real.log_div (ne_of_gt hx_pos) (by norm_num)]
      linarith
    have hlt := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hx_pos _) (by positivity)).mp hlog
    exact lt_of_le_of_lt h3pow hlt
  exact ⟨hL, hn0_ge, hn0_le, hn0_le6, h2pow, h3pow, h3lt_half⟩

/-- Basic geometric inequalities for `x ≥ exp(10^20)` and `y ∈ [x^taoAlpha, x^(taoAlpha^2)]`. -/
private theorem xy_scale_bounds {x y : ℝ} (hx : Real.exp ((10 : ℝ) ^ 20) ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2)) :
    4 ≤ y ∧ 2 * y ≤ y ^ taoAlpha ∧ x < y ∧
    Real.log x ≤ Real.log y ∧
    (1 / 1000 : ℝ) * Real.log x ≤ Real.log (y ^ taoAlpha / y) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : (10 : ℝ) ^ 20 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at h
  have hx_gt1 : 1 < x := by
    have h : Real.log 1 < Real.log x := by rw [Real.log_one]; linarith
    exact (Real.log_lt_log_iff (by norm_num) hx_pos).mp h
  have hx_lt_xa : x < x ^ taoAlpha := by
    calc
      x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ < x ^ taoAlpha := Real.rpow_lt_rpow_of_exponent_lt hx_gt1 taoAlpha_gt_one
  have hx_lt_y : x < y := lt_of_lt_of_le hx_lt_xa hy_lo
  have hy_pos : 0 < y := lt_trans hx_pos hx_lt_y
  have hy4 : 4 ≤ y := by
    have hlog4 : Real.log (4 : ℝ) < Real.log x := by
      have h4 : (4 : ℝ) < Real.exp ((10 : ℝ) ^ 20) := by
        have := Real.add_one_le_exp ((10 : ℝ) ^ 20); linarith
      have := Real.log_lt_log (by norm_num) h4
      rw [Real.log_exp] at this; linarith
    have hx4 : (4 : ℝ) < x := (Real.log_lt_log_iff (by norm_num) hx_pos).mp hlog4
    linarith
  have hlogx_le_logy : Real.log x ≤ Real.log y :=
    Real.log_le_log hx_pos (le_of_lt hx_lt_y)
  have h2y_le : 2 * y ≤ y ^ taoAlpha := by
    have hlog_pow : Real.log (2 * y) ≤ Real.log (y ^ taoAlpha) := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hy_pos), Real.log_rpow hy_pos]
      have hta : taoAlpha = 1 + 1 / 1000 := by unfold taoAlpha; norm_num
      have hlog2 : Real.log 2 < 1 := by linarith [log_two_lt_070]
      rw [hta]; nlinarith
    exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hy_pos _)).mp hlog_pow
  have hlog_ratio : (1 / 1000 : ℝ) * Real.log x ≤ Real.log (y ^ taoAlpha / y) := by
    rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt hy_pos),
      Real.log_rpow hy_pos]
    have hta : taoAlpha - 1 = 1 / 1000 := by unfold taoAlpha; norm_num
    nlinarith
  have _ := hy_hi
  exact ⟨hy4, h2y_le, hx_lt_y, hlogx_le_logy, hlog_ratio⟩

/-- **Good-Tube Tail Bound (`logOddProb_not_goodTube`)**:
there exist explicit `X₀ ≥ 16` (`Real.exp (10^20)`) and `C > 0` such that for all `x ≥ X₀`,
all `y ∈ [x^taoAlpha, x^(taoAlpha^2)]`, and ALL `n' ≤ ⌊Real.log x / (10 * Real.log 2)⌋₊`,
`logOddProb y (y ^ taoAlpha) (fun N => ¬ goodTube x n' (syracuseVals n' N)) ≤ C * (Real.log x)^(-1/5)`. -/
theorem logOddProb_not_goodTube :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∀ y : ℝ, x ^ taoAlpha ≤ y → y ≤ x ^ (taoAlpha ^ 2) →
          ∀ n' : ℕ, n' ≤ ⌊Real.log x / (10 * Real.log 2)⌋₊ →
            logOddProb y (y ^ taoAlpha) (fun N => ¬ goodTube x n' (syracuseVals n' N)) ≤
              C * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
  refine ⟨Real.exp ((10 : ℝ) ^ 20), ?_, 12000010, by norm_num, fun x hx y hy_lo hy_hi n' hn' => ?_⟩
  · have := Real.add_one_le_exp ((10 : ℝ) ^ 20); linarith
  set L : ℝ := Real.log x
  set n₀ : ℕ := ⌊L / (10 * Real.log 2)⌋₊
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have ⟨hL, hn0_ge, hn0_le, hn0_le6, h2pow, _, _⟩ := pow_n0_bounds hx
  have ⟨hy4, h2y_le, hx_lt_y, _, hlog_ratio⟩ := xy_scale_bounds hx hy_lo hy_hi
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hy_pos : 0 < y := lt_trans hx_pos hx_lt_y
  have hn0_pos : 1 ≤ n₀ := by
    have h1 : (1 : ℝ) ≤ (n₀ : ℝ) := by linarith
    exact_mod_cast h1
  -- Reduce `n' ≤ n₀` to `n₀` via `goodTube_prefix`.
  have hmono :
      logOddProb y (y ^ taoAlpha) (fun N => ¬ goodTube x n' (syracuseVals n' N)) ≤
        logOddProb y (y ^ taoAlpha) (fun N => ¬ goodTube x n₀ (syracuseVals n₀ N)) :=
    logOddProb_mono _ _ (fun N hnot hgt => hnot (goodTube_prefix hn' hgt))
  refine le_trans hmono ?_
  -- Apply `logOddProb_syracuseVals_tv` with `n = n₀`, `n_mod = 3 * n₀`, `P = 3 * n₀`.
  have hq_le : ((2 ^ (3 * n₀) : ℕ) : ℝ) ≤ y / 4 := by
    have hx03 : x ^ ((3 : ℝ) / 10) ≤ x / 4 := by
      have hlog : Real.log (x ^ ((3 : ℝ) / 10)) ≤ Real.log (x / 4) := by
        rw [Real.log_rpow hx_pos, Real.log_div (ne_of_gt hx_pos) (by norm_num)]
        have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
        linarith
      exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hx_pos _) (by positivity)).mp hlog
    linarith
  have htv := logOddProb_syracuseVals_tv hy4 h2y_le hn0_pos (le_rfl : 3 * n₀ ≤ 3 * n₀)
    (le_rfl : 3 * n₀ ≤ 3 * n₀) hq_le (fun as => ¬ goodTube x n₀ as)
  have hprob_le :
      logOddProb y (y ^ taoAlpha) (fun N => ¬ goodTube x n₀ (syracuseVals n₀ N)) ≤
        geomTruncProb n₀ (3 * n₀) (fun as => ¬ goodTube x n₀ as) +
          12 * ((2 ^ (3 * n₀) : ℕ) : ℝ) / (y * Real.log (y ^ taoAlpha / y)) +
          2 * (8 / 9 : ℝ) ^ n₀ + (n₀ : ℝ) * (1 / 2 : ℝ) ^ (3 * n₀) := by
    have := (abs_le.mp htv).2; linarith
  -- Bound Term 1 (mod-2^(3 n₀) TV error): `≤ 1 * L^(-1/5)`.
  have hL_m15_pos : 0 < L ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hL_pos _
  have hinvL_le : 1 / L ≤ L ^ (-(1 / 5 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hterm1 : 12 * ((2 ^ (3 * n₀) : ℕ) : ℝ) / (y * Real.log (y ^ taoAlpha / y)) ≤
      L ^ (-(1 / 5 : ℝ)) := by
    have hlog_pos : 0 < Real.log (y ^ taoAlpha / y) := by linarith
    have hx07 : 12000 * x ^ ((3 : ℝ) / 10) ≤ x := by
      have hlog : Real.log (12000 * x ^ ((3 : ℝ) / 10)) ≤ Real.log x := by
        rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hx_pos _)),
          Real.log_rpow hx_pos]
        have h12k : Real.log (12000 : ℝ) ≤ 12000 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12000); linarith
        linarith
      exact (Real.log_le_log_iff (by positivity) hx_pos).mp hlog
    have hnum_le : 12 * ((2 ^ (3 * n₀) : ℕ) : ℝ) ≤ (1 / 1000 : ℝ) * y := by linarith
    have hden_ge : y * ((1 / 1000 : ℝ) * L) ≤ y * Real.log (y ^ taoAlpha / y) :=
      mul_le_mul_of_nonneg_left hlog_ratio (le_of_lt hy_pos)
    have hdiv_le : 12 * ((2 ^ (3 * n₀) : ℕ) : ℝ) / (y * Real.log (y ^ taoAlpha / y)) ≤ 1 / L := by
      rw [div_le_div_iff₀ (mul_pos hy_pos hlog_pos) hL_pos]
      nlinarith
    exact le_trans hdiv_le hinvL_le
  -- Bound Term 2 (`2 * (8/9)^n₀`): `≤ 2 * L^(-1/5)`.
  have h89_le : (8 / 9 : ℝ) ^ n₀ ≤ L ^ (-(1 / 5 : ℝ)) := by
    have hstep : (8 / 9 : ℝ) ≤ Real.exp (-(1 / 9 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 9 : ℝ)); linarith
    have hpow : (8 / 9 : ℝ) ^ n₀ ≤ Real.exp (-(L / 90)) := by
      calc
        (8 / 9 : ℝ) ^ n₀ ≤ (Real.exp (-(1 / 9 : ℝ))) ^ n₀ :=
          pow_le_pow_left₀ (by norm_num) hstep n₀
        _ = Real.exp ((n₀ : ℝ) * (-(1 / 9 : ℝ))) := (Real.exp_nat_mul _ n₀).symm
        _ ≤ Real.exp (-(L / 90)) := Real.exp_le_exp.mpr (by linarith)
    have hexp := exp_neg_le_inv (u := L / 90) (by positivity)
    have h90 : 1 / (L / 90) ≤ L ^ (-(1 / 5 : ℝ)) := by
      have h1 : 1 / (L / 90) = 90 / L := by field_simp [ne_of_gt hL_pos]
      rw [h1]
      have h2 : 90 / L ≤ L ^ (-(1 / 5 : ℝ)) := by
        rw [div_le_iff₀ hL_pos]
        have h45 := (rpow_hierarchy_of_ge_1e20 hL).1
        have hrew : L ^ (-(1 / 5 : ℝ)) * L = L ^ ((4 : ℝ) / 5) := by
          conv_lhs => arg 2; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL_pos]; norm_num
        rw [hrew]
        have h104 : (10 : ℝ) ^ 4 ≤ L ^ ((4 : ℝ) / 5) := by
          have h16 : (10 : ℝ) ^ 16 ≤ L ^ ((4 : ℝ) / 5) :=
            (ten_rpow_eq (a := 16) (q := (4 : ℝ) / 5) (by norm_num)).trans_le
              (Real.rpow_le_rpow (by positivity) hL (by norm_num))
          linarith
        linarith
      exact h2
    exact le_trans hpow (le_trans hexp h90)
  -- Bound Term 3 (`n₀ * (1/2)^(3 n₀)`): `≤ L^(-1/5)`.
  have hterm3 : (n₀ : ℝ) * (1 / 2 : ℝ) ^ (3 * n₀) ≤ L ^ (-(1 / 5 : ℝ)) := by
    have hhalf_pow : (1 / 2 : ℝ) ^ (3 * n₀) = (1 / 8 : ℝ) ^ n₀ := by
      rw [pow_mul]; norm_num
    rw [hhalf_pow]
    have hlin : (n₀ : ℝ) ≤ (2 : ℝ) ^ n₀ := by
      have : n₀ < 2 ^ n₀ := Nat.lt_two_pow_self
      exact_mod_cast le_of_lt this
    have hmul : (n₀ : ℝ) * (1 / 8 : ℝ) ^ n₀ ≤ (1 / 4 : ℝ) ^ n₀ := by
      calc
        (n₀ : ℝ) * (1 / 8 : ℝ) ^ n₀ ≤ (2 : ℝ) ^ n₀ * (1 / 8 : ℝ) ^ n₀ :=
          mul_le_mul_of_nonneg_right hlin (by positivity)
        _ = (1 / 4 : ℝ) ^ n₀ := by rw [← mul_pow]; norm_num
    have h14_89 : (1 / 4 : ℝ) ^ n₀ ≤ (8 / 9 : ℝ) ^ n₀ :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n₀
    exact le_trans hmul (le_trans h14_89 h89_le)
  -- Bound Term 0 (`geomTruncProb n₀ (3 * n₀) (¬ goodTube x n₀)`) via `geomTrunc_slice_chernoff`.
  have hterm0 : geomTruncProb n₀ (3 * n₀) (fun as => ¬ goodTube x n₀ as) ≤
      12000000 * L ^ (-(1 / 5 : ℝ)) := by
    unfold geomTruncProb
    set lam : ℝ := L ^ ((3 : ℝ) / 5)
    have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hL_pos _
    let badJ : ℕ → Finset (Fin n₀ → Fin (3 * n₀)) := fun j =>
      Finset.univ.filter (fun t : Fin n₀ → Fin (3 * n₀) =>
        lam ≤ |((tupleSliceSum t 0 j : ℕ) : ℝ) - 2 * ((j - 0 : ℕ) : ℝ)|)
    have hsub :
        Finset.univ.filter (fun t : Fin n₀ → Fin (3 * n₀) =>
          ¬ goodTube x n₀ (List.ofFn (fun i => (t i).val + 1))) ⊆
        (Finset.Icc 1 n₀).biUnion badJ := by
      intro t ht
      have hnot := (Finset.mem_filter.mp ht).2
      have hlen : (List.ofFn (fun i : Fin n₀ => (t i).val + 1)).length = n₀ := by simp
      have hpos : ∀ a ∈ List.ofFn (fun i : Fin n₀ => (t i).val + 1), 1 ≤ a := by
        intro a ha; rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; omega
      have hex : ∃ j ≤ n₀, ¬ |(((List.ofFn (fun i : Fin n₀ => (t i).val + 1)).take j).sum : ℝ) -
          2 * (j : ℝ)| < lam := by
        by_contra hall; push Not at hall
        exact hnot ⟨hlen, hpos, hall⟩
      rcases hex with ⟨j, hj_le, hj_bad⟩
      have hj_pos : 1 ≤ j := by
        by_contra hj0
        have hjz : j = 0 := by omega
        subst hjz
        simp only [List.take_zero, List.sum_nil, Nat.cast_zero, mul_zero, sub_zero, abs_zero] at hj_bad
        exact hj_bad hlam_pos
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj_pos, hj_le⟩, ?_⟩
      simp only [badJ, Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero]
      rw [← tupleSliceSum_zero_eq_take_sum t hj_le]
      exact not_lt.mp hj_bad
    -- Sum over `biUnion` bounded by sum of individual slice Chernoff bounds.
    have hbiUnion_le : ∀ (s : Finset ℕ) (f : ℕ → Finset (Fin n₀ → Fin (3 * n₀))),
        ∑ t ∈ s.biUnion f, geomTupleWeight t ≤ ∑ j ∈ s, ∑ t ∈ f j, geomTupleWeight t := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hui := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := geomTupleWeight)
        have hinter : 0 ≤ ∑ t ∈ f a ∩ s.biUnion f, geomTupleWeight t :=
          Finset.sum_nonneg fun t _ => geomTupleWeight_nonneg t
        linarith
    have hper_j : ∀ j ∈ Finset.Icc 1 n₀,
        ∑ t ∈ badJ j, geomTupleWeight t ≤ 4 * Real.exp (-((1 / 2 : ℝ) * L ^ ((1 : ℝ) / 5))) := by
      intro j hj
      have ⟨hj1, hjn0⟩ := Finset.mem_Icc.mp hj
      have hch := geomTrunc_slice_chernoff (n := n₀) (P := 3 * n₀) (i := 0) (j := j)
        (by omega) hjn0 (le_of_lt hlam_pos)
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj_le_L6 : (j : ℝ) ≤ L / 6 := le_trans (Nat.cast_le.mpr hjn0) hn0_le6
      have hterm_g : (1 / 2 : ℝ) * L ^ ((1 : ℝ) / 5) ≤ lam ^ 2 / (12 * ((j - 0 : ℕ) : ℝ)) := by
        rw [Nat.sub_zero, le_div_iff₀ (by positivity)]
        have hlam2 : lam ^ 2 = L ^ ((6 : ℝ) / 5) := by
          dsimp only [lam]
          rw [← Real.rpow_natCast (L ^ ((3 : ℝ) / 5)) 2, ← Real.rpow_mul (le_of_lt hL_pos)]
          norm_num
        rw [hlam2]
        have hprod : (1 / 2 : ℝ) * L ^ ((1 : ℝ) / 5) * (12 * (j : ℝ)) ≤ L ^ ((1 : ℝ) / 5) * L := by
          nlinarith [Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 5)]
        have hL65 : L ^ ((1 : ℝ) / 5) * L = L ^ ((6 : ℝ) / 5) := by
          conv_lhs => arg 2; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL_pos]; norm_num
        linarith
      have hterm_e : (1 / 2 : ℝ) * L ^ ((1 : ℝ) / 5) ≤ lam / 6 := by
        have h15_ge : (10 : ℝ) ^ 8 ≤ L ^ ((2 : ℝ) / 5) := (rpow_ge_of_log_ge_1e20 hL).2.2.2
        have hlam_eq : lam = L ^ ((1 : ℝ) / 5) * L ^ ((2 : ℝ) / 5) := by
          dsimp only [lam]; rw [← Real.rpow_add hL_pos]; norm_num
        rw [hlam_eq]
        nlinarith [Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 5)]
      have he1 := Real.exp_le_exp.mpr (neg_le_neg hterm_g)
      have he2 := Real.exp_le_exp.mpr (neg_le_neg hterm_e)
      exact le_trans hch (by linarith)
    have hcard_le : ((Finset.Icc 1 n₀).card : ℝ) ≤ L := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      linarith
    have hexp_le := mul_exp_neg_half_fifth_le hL_pos
    refine le_trans (le_of_eq (Finset.sum_congr
      (s₂ := Finset.univ.filter (fun t : Fin n₀ → Fin (3 * n₀) =>
        ¬ goodTube x n₀ (List.ofFn (fun i => (t i).val + 1))))
      (by ext t; simp) fun _ _ => rfl)) ?_
    calc
      ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin (3 * n₀) =>
            ¬ goodTube x n₀ (List.ofFn (fun i => (t i).val + 1))), geomTupleWeight t
          ≤ ∑ t ∈ (Finset.Icc 1 n₀).biUnion badJ, geomTupleWeight t :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => geomTupleWeight_nonneg t)
      _ ≤ ∑ j ∈ Finset.Icc 1 n₀, ∑ t ∈ badJ j, geomTupleWeight t := hbiUnion_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 n₀, 4 * Real.exp (-((1 / 2 : ℝ) * L ^ ((1 : ℝ) / 5))) :=
            Finset.sum_le_sum hper_j
      _ = ((Finset.Icc 1 n₀).card : ℝ) * (4 * Real.exp (-((1 / 2 : ℝ) * L ^ ((1 : ℝ) / 5)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L * (4 * Real.exp (-((1 / 2 : ℝ) * L ^ ((1 : ℝ) / 5)))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 4 * (L * Real.exp (-((1 / 2 : ℝ) * L ^ ((1 : ℝ) / 5)))) := by ring
      _ ≤ 4 * (3000000 * L ^ (-(1 / 5 : ℝ))) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
      _ = 12000000 * L ^ (-(1 / 5 : ℝ)) := by ring
  linarith

/-- Deterministic descent on `goodTube x n₀`: for `x ≥ exp(10^20)`, `y ∈ [x^taoAlpha, x^(taoAlpha^2)]`,
and `N ∈ logOddSet y (y^taoAlpha)`, `goodTube x n₀ (syracuseVals n₀ N)` implies
`(syracuseIter n₀ N : ℝ) ≤ x` (hence `reachesLe x N` and `firstPassageTime x N ≤ n₀`). -/
theorem syracuseIter_n0_le_of_goodTube {x y : ℝ} {N : ℕ}
    (hx : Real.exp ((10 : ℝ) ^ 20) ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    (hN : N ∈ logOddSet y (y ^ taoAlpha))
    (hgt : goodTube x ⌊Real.log x / (10 * Real.log 2)⌋₊
      (syracuseVals ⌊Real.log x / (10 * Real.log 2)⌋₊ N)) :
    (syracuseIter ⌊Real.log x / (10 * Real.log 2)⌋₊ N : ℝ) ≤ x := by
  set L : ℝ := Real.log x
  set n₀ : ℕ := ⌊L / (10 * Real.log 2)⌋₊
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have ⟨hL, _, _, _, _, _, h3lt_half⟩ := pow_n0_bounds hx
  have ⟨_, _, hx_lt_y, _, _⟩ := xy_scale_bounds hx hy_lo hy_hi
  have hN_le_ya : (N : ℝ) ≤ y ^ taoAlpha :=
    le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).2)
      (Nat.floor_le (by positivity))
  have hN_le_x3 : (N : ℝ) ≤ x ^ (taoAlpha ^ 3) := by
    have hya : y ^ taoAlpha ≤ (x ^ (taoAlpha ^ 2)) ^ taoAlpha :=
      Real.rpow_le_rpow (by linarith) hy_hi (le_of_lt taoAlpha_pos)
    rw [← Real.rpow_mul (le_of_lt hx_pos), show taoAlpha ^ 2 * taoAlpha = taoAlpha ^ 3 by ring] at hya
    exact le_trans hN_le_ya hya
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have hge : y ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil y) (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1)
    linarith
  set as := syracuseVals n₀ N
  have haff : (2 : ℝ) ^ as.sum * (syracuseIter n₀ N : ℝ) <
      (3 : ℝ) ^ n₀ * (N : ℝ) + (3 : ℝ) ^ n₀ * (2 : ℝ) ^ as.sum := by
    have heq : 2 ^ as.sum * syracuseIter n₀ N = 3 ^ n₀ * N + syrAffineConst as :=
      syracuseIter_affine_eq n₀ N
    have hlt := syrAffineConst_lt as
    rw [syracuseVals_length] at hlt
    have hnat : 2 ^ as.sum * syracuseIter n₀ N < 3 ^ n₀ * N + 3 ^ n₀ * 2 ^ as.sum := by omega
    exact_mod_cast hnat
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ as.sum := by positivity
  have hdiv : (syracuseIter n₀ N : ℝ) <
      (3 : ℝ) ^ n₀ / (2 : ℝ) ^ as.sum * (N : ℝ) + (3 : ℝ) ^ n₀ := by
    have h := (div_lt_div_iff_of_pos_right h2_pos).mpr haff
    have hLrew : (2 : ℝ) ^ as.sum * (syracuseIter n₀ N : ℝ) / (2 : ℝ) ^ as.sum =
        (syracuseIter n₀ N : ℝ) := mul_div_cancel_left₀ _ (ne_of_gt h2_pos)
    have hRrew : ((3 : ℝ) ^ n₀ * (N : ℝ) + (3 : ℝ) ^ n₀ * (2 : ℝ) ^ as.sum) / (2 : ℝ) ^ as.sum =
        (3 : ℝ) ^ n₀ / (2 : ℝ) ^ as.sum * (N : ℝ) + (3 : ℝ) ^ n₀ := by
      field_simp [ne_of_gt h2_pos]
    linarith
  -- Show `(3^n₀ / 2^as.sum) * N < x / 2` by taking logs.
  have hfirst_lt : (3 : ℝ) ^ n₀ / (2 : ℝ) ^ as.sum * (N : ℝ) < x / 2 := by
    have hdev := hgt.2.2 n₀ le_rfl
    have htake : as.take n₀ = as := List.take_of_length_le (le_of_eq (syracuseVals_length n₀ N))
    rw [htake] at hdev
    have hsum_gt : 2 * (n₀ : ℝ) - L ^ ((3 : ℝ) / 5) < (as.sum : ℝ) := by
      have := (abs_lt.mp hdev).1; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070
    have hn0_gt : L / 7 - 1 < (n₀ : ℝ) := by
      have hfl := Nat.lt_floor_add_one (L / (10 * Real.log 2))
      have hdiv_ge : L / 7 ≤ L / (10 * Real.log 2) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
      linarith
    have h43_eq : 2 * Real.log 2 - Real.log 3 = Real.log (4 / 3 : ℝ) := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.log_pow]
      push_cast; ring
    have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter
    have hL35_le : L ^ ((3 : ℝ) / 5) * (10 : ℝ) ^ 8 ≤ L := (rpow_hierarchy_of_ge_1e20 hL).2.2.2.1
    have hta3 : taoAlpha ^ 3 < (1004 / 1000 : ℝ) := by unfold taoAlpha; norm_num
    have hlog_N : Real.log (N : ℝ) ≤ taoAlpha ^ 3 * L := by
      have h := Real.log_le_log hN_pos hN_le_x3
      rwa [Real.log_rpow hx_pos] at h
    have hlog_lhs : Real.log ((3 : ℝ) ^ n₀ / (2 : ℝ) ^ as.sum * (N : ℝ)) < Real.log (x / 2) := by
      rw [Real.log_mul (by positivity) (ne_of_gt hN_pos),
        Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow,
        Real.log_div (ne_of_gt hx_pos) (by norm_num)]
      have hmul_sum : (2 * (n₀ : ℝ) - L ^ ((3 : ℝ) / 5)) * Real.log 2 < (as.sum : ℝ) * Real.log 2 :=
        mul_lt_mul_of_pos_right hsum_gt hlog2_pos
      have hn0_43 : (L / 7 - 1) * (1 / 4 : ℝ) < (n₀ : ℝ) * Real.log (4 / 3 : ℝ) := by
        have h1 : (L / 7 - 1) * (1 / 4 : ℝ) < (n₀ : ℝ) * (1 / 4 : ℝ) := by linarith
        have h2 : (n₀ : ℝ) * (1 / 4 : ℝ) ≤ (n₀ : ℝ) * Real.log (4 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left (le_of_lt h43_gt) (Nat.cast_nonneg n₀)
        linarith
      have hL35_log2 : L ^ ((3 : ℝ) / 5) * Real.log 2 ≤ L ^ ((3 : ℝ) / 5) := by
        nlinarith [Real.rpow_pos_of_pos (lt_of_lt_of_le (by positivity) hL) ((3 : ℝ) / 5)]
      have hcoeff : (n₀ : ℝ) * Real.log 3 - (2 * (n₀ : ℝ)) * Real.log 2 =
          -((n₀ : ℝ) * Real.log (4 / 3 : ℝ)) := by
        rw [← h43_eq]; ring
      nlinarith
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lhs
  have h3lt_R : (3 : ℝ) ^ n₀ < x / 2 := by
    simpa [Nat.cast_pow, Nat.cast_ofNat] using h3lt_half
  linarith

/-- **Tao (2019), Section 4 Failure Bound (`tao_prop_110_fail`)**:
proves the first two clauses of `Prop110Bound` uniformly for all `y ∈ [x^taoAlpha, x^(taoAlpha^2)]`:
`logOddProb y (y ^ taoAlpha) (fun N => ¬ reachesLe x N) ≤ C * (Real.log x)^(-1/5)`. -/
theorem tao_prop_110_fail :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∀ y : ℝ, x ^ taoAlpha ≤ y → y ≤ x ^ (taoAlpha ^ 2) →
          logOddProb y (y ^ taoAlpha) (fun N => ¬ reachesLe x N) ≤
            C * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
  rcases logOddProb_not_goodTube with ⟨X₁, _, C, hC, hgt_prob⟩
  set X₀ : ℝ := max X₁ (Real.exp ((10 : ℝ) ^ 20))
  have hX₀_16 : 16 ≤ X₀ := le_trans (by have := Real.add_one_le_exp ((10 : ℝ) ^ 20); linarith)
    (le_max_right _ _)
  refine ⟨X₀, hX₀_16, C, hC, fun x hx y hy_lo hy_hi => ?_⟩
  have hx_X₁ : X₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx_exp : Real.exp ((10 : ℝ) ^ 20) ≤ x := le_trans (le_max_right _ _) hx
  set n₀ : ℕ := ⌊Real.log x / (10 * Real.log 2)⌋₊
  have hsub_prob :
      logOddProb y (y ^ taoAlpha) (fun N => ¬ reachesLe x N) ≤
        logOddProb y (y ^ taoAlpha) (fun N => ¬ goodTube x n₀ (syracuseVals n₀ N)) := by
    unfold logOddProb
    apply div_le_div_of_nonneg_right _ (logOddSum_nonneg _ _)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro N hN
      simp only [Finset.mem_filter] at hN ⊢
      refine ⟨hN.1, fun hgt => hN.2 ⟨n₀, ?_⟩⟩
      exact syracuseIter_n0_le_of_goodTube hx_exp hy_lo hy_hi hN.1 hgt
    · intro _ _ _; positivity
  exact le_trans hsub_prob (hgt_prob x hx_X₁ y hy_lo hy_hi n₀ le_rfl)

/-- Deterministic interior-strip implication: if `N ∈ logOddSet y (y^taoAlpha)` lies in the
multiplicative interior `[y * exp(2 L^(4/5)), y^taoAlpha * exp(-2 L^(4/5))]` and satisfies
`goodTube x n₀ (syracuseVals n₀ N)`, then `reachesLe x N` and `firstPassageTime x N ∈ I_y(x, y)`. -/
private theorem firstPassageTime_mem_Iy_of_goodTube_strip {x y : ℝ} {N : ℕ}
    (hx : Real.exp ((10 : ℝ) ^ 20) ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    (hN : N ∈ logOddSet y (y ^ taoAlpha))
    (hgt : goodTube x ⌊Real.log x / (10 * Real.log 2)⌋₊
      (syracuseVals ⌊Real.log x / (10 * Real.log 2)⌋₊ N))
    (hN_lo : y * Real.exp (2 * (Real.log x) ^ ((4 : ℝ) / 5)) ≤ (N : ℝ))
    (hN_hi : (N : ℝ) ≤ y ^ taoAlpha * Real.exp (-(2 * (Real.log x) ^ ((4 : ℝ) / 5)))) :
    reachesLe x N ∧
      firstPassageTime x N ∈ Finset.Icc
        ⌈Real.log (y / x) / Real.log (4 / 3 : ℝ) + (Real.log x) ^ ((4 : ℝ) / 5)⌉₊
        ⌊Real.log (y ^ taoAlpha / x) / Real.log (4 / 3 : ℝ) - (Real.log x) ^ ((4 : ℝ) / 5)⌋₊ := by
  set L : ℝ := Real.log x
  set n₀ : ℕ := ⌊L / (10 * Real.log 2)⌋₊
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have ⟨hL, _, _, _, _, _, h3lt_half⟩ := pow_n0_bounds hx
  have ⟨_, _, hx_lt_y, _, _⟩ := xy_scale_bounds hx hy_lo hy_hi
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hy_pos : 0 < y := lt_trans hx_pos hx_lt_y
  have ⟨_, _, _, _, hL35_le_L45⟩ := rpow_hierarchy_of_ge_1e20 hL
  have hL45_pos : 0 < L ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos hL_pos _
  have hL45_ge10 : 10 ≤ L ^ ((4 : ℝ) / 5) := by
    have h16 : (10 : ℝ) ^ 16 ≤ L ^ ((4 : ℝ) / 5) :=
      (ten_rpow_eq (a := 16) (q := (4 : ℝ) / 5) (by norm_num)).trans_le
        (Real.rpow_le_rpow (by positivity) hL (by norm_num))
    linarith
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := by linarith [log_four_thirds_gt_quarter]
  have h43_le : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := log_four_thirds_le_third
  have h43_eq : 2 * Real.log 2 - Real.log 3 = Real.log (4 / 3 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_pow]
    push_cast; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070
  have hreach : reachesLe x N := ⟨n₀, syracuseIter_n0_le_of_goodTube hx hy_lo hy_hi hN hgt⟩
  refine ⟨hreach, ?_⟩
  set T := firstPassageTime x N
  have hT_le_n0 : T ≤ n₀ := by
    dsimp only [T, firstPassageTime]; rw [dite_eq_left hreach]
    exact Nat.find_min' hreach (syracuseIter_n0_le_of_goodTube hx hy_lo hy_hi hN hgt)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_lo
  -- Left bound: `⌈Real.log (y / x) / Real.log (4 / 3) + L^(4/5)⌉₊ ≤ T`.
  have hT_lo : ⌈Real.log (y / x) / Real.log (4 / 3 : ℝ) + L ^ ((4 : ℝ) / 5)⌉₊ ≤ T := by
    apply Nat.ceil_le.mpr
    set asT := syracuseVals T N
    have hiter_le : (syracuseIter T N : ℝ) ≤ x := by
      rw [← firstPassageLoc_eq_syracuseIter hreach]; exact firstPassageLoc_le hreach
    have haff_ge : (3 : ℝ) ^ T * (N : ℝ) ≤ (2 : ℝ) ^ asT.sum * x := by
      have heq : 2 ^ asT.sum * syracuseIter T N = 3 ^ T * N + syrAffineConst asT :=
        syracuseIter_affine_eq T N
      have hnat : 3 ^ T * N ≤ 2 ^ asT.sum * syracuseIter T N := by omega
      have hR : (3 : ℝ) ^ T * (N : ℝ) ≤ (2 : ℝ) ^ asT.sum * (syracuseIter T N : ℝ) := by
        exact_mod_cast hnat
      exact le_trans hR (mul_le_mul_of_nonneg_left hiter_le (by positivity))
    have hlog_ineq := Real.log_le_log (by positivity) haff_ge
    rw [Real.log_mul (by positivity) (ne_of_gt hN_pos),
      Real.log_mul (by positivity) (ne_of_gt hx_pos),
      Real.log_pow, Real.log_pow] at hlog_ineq
    have hdevT := hgt.2.2 T hT_le_n0
    rw [syracuseVals_take hT_le_n0 N] at hdevT
    have hsum_lt : (asT.sum : ℝ) < 2 * (T : ℝ) + L ^ ((3 : ℝ) / 5) := by
      have := (abs_lt.mp hdevT).2; linarith
    have hmul_sum : (asT.sum : ℝ) * Real.log 2 < (2 * (T : ℝ) + L ^ ((3 : ℝ) / 5)) * Real.log 2 :=
      mul_lt_mul_of_pos_right hsum_lt hlog2_pos
    have hlog_N_ge : Real.log y + 2 * L ^ ((4 : ℝ) / 5) ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (by positivity) hN_lo
      rwa [Real.log_mul (ne_of_gt hy_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h
    have hlog_yx : Real.log (y / x) = Real.log y - L :=
      Real.log_div (ne_of_gt hy_pos) (ne_of_gt hx_pos)
    have hL35_log2 : L ^ ((3 : ℝ) / 5) * Real.log 2 ≤ L ^ ((4 : ℝ) / 5) := by
      have h1 : L ^ ((3 : ℝ) / 5) * Real.log 2 ≤ L ^ ((3 : ℝ) / 5) :=
        mul_le_of_le_one_right (le_of_lt (Real.rpow_pos_of_pos hL_pos _)) (by linarith)
      linarith
    have hT_43 : Real.log (y / x) + L ^ ((4 : ℝ) / 5) ≤ (T : ℝ) * Real.log (4 / 3 : ℝ) := by
      rw [hlog_yx, ← h43_eq]; linarith
    have hdiv_le : Real.log (y / x) / Real.log (4 / 3 : ℝ) +
        L ^ ((4 : ℝ) / 5) / Real.log (4 / 3 : ℝ) ≤ (T : ℝ) := by
      rw [← add_div, div_le_iff₀ h43_pos]; exact hT_43
    have hgap : L ^ ((4 : ℝ) / 5) ≤ L ^ ((4 : ℝ) / 5) / Real.log (4 / 3 : ℝ) := by
      rw [le_div_iff₀ h43_pos]; nlinarith only [hL45_pos, h43_le]
    linarith only [hdiv_le, hgap]
  -- Right bound: `T ≤ ⌊Real.log (y^taoAlpha / x) / Real.log (4 / 3) - L^(4/5)⌋₊`.
  have hT_hi : T ≤ ⌊Real.log (y ^ taoAlpha / x) / Real.log (4 / 3 : ℝ) - L ^ ((4 : ℝ) / 5)⌋₊ := by
    apply Nat.le_floor
    have hT_pos : 1 ≤ T := by
      by_contra hT0
      have hTz : T = 0 := by omega
      have hiter0 : (syracuseIter 0 N : ℝ) ≤ x := by
        have := firstPassageLoc_le hreach
        rwa [firstPassageLoc_eq_syracuseIter hreach, show firstPassageTime x N = 0 from hTz] at this
      rw [syracuseIter_zero] at hiter0
      have hN_ge_y : y ≤ (N : ℝ) :=
        le_trans (Nat.le_ceil y) (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1)
      linarith
    set T' := T - 1
    have hT'_lt : T' < T := by omega
    have hT'_le_n0 : T' ≤ n₀ := by omega
    have hiter_gt : x < (syracuseIter T' N : ℝ) := by
      have hnot : ¬ ((syracuseIter T' N : ℝ) ≤ x) := by
        dsimp only [T, firstPassageTime] at hT'_lt
        rw [dite_eq_left hreach] at hT'_lt
        exact Nat.find_min hreach hT'_lt
      exact not_le.mp hnot
    set asT' := syracuseVals T' N
    have haff_lt : (2 : ℝ) ^ asT'.sum * (syracuseIter T' N : ℝ) <
        (3 : ℝ) ^ T' * (N : ℝ) + (3 : ℝ) ^ T' * (2 : ℝ) ^ asT'.sum := by
      have heq : 2 ^ asT'.sum * syracuseIter T' N = 3 ^ T' * N + syrAffineConst asT' :=
        syracuseIter_affine_eq T' N
      have hlt := syrAffineConst_lt asT'
      rw [syracuseVals_length] at hlt
      have hnat : 2 ^ asT'.sum * syracuseIter T' N < 3 ^ T' * N + 3 ^ T' * 2 ^ asT'.sum := by omega
      exact_mod_cast hnat
    have h3T'_lt : (3 : ℝ) ^ T' < x / 2 := by
      have hpow_le : (3 : ℝ) ^ T' ≤ (3 : ℝ) ^ n₀ :=
        pow_le_pow_right₀ (by norm_num) hT'_le_n0
      have h3R : (3 : ℝ) ^ n₀ < x / 2 := by simpa [Nat.cast_pow, Nat.cast_ofNat] using h3lt_half
      linarith
    have hhalf_lt : (x / 2) * (2 : ℝ) ^ asT'.sum < (3 : ℝ) ^ T' * (N : ℝ) := by
      have h1 : x * (2 : ℝ) ^ asT'.sum < (2 : ℝ) ^ asT'.sum * (syracuseIter T' N : ℝ) := by
        rw [mul_comm]; exact mul_lt_mul_of_pos_left hiter_gt (by positivity)
      have h2 : (3 : ℝ) ^ T' * (2 : ℝ) ^ asT'.sum < (x / 2) * (2 : ℝ) ^ asT'.sum :=
        mul_lt_mul_of_pos_right h3T'_lt (by positivity)
      linarith
    have hlog_ineq := Real.log_lt_log (by positivity) hhalf_lt
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (ne_of_gt hx_pos) (by norm_num),
      Real.log_pow,
      Real.log_mul (by positivity) (ne_of_gt hN_pos),
      Real.log_pow] at hlog_ineq
    have hdevT' := hgt.2.2 T' hT'_le_n0
    rw [syracuseVals_take hT'_le_n0 N] at hdevT'
    have hsum_gt : 2 * (T' : ℝ) - L ^ ((3 : ℝ) / 5) < (asT'.sum : ℝ) := by
      have := (abs_lt.mp hdevT').1; linarith
    have hmul_sum : (2 * (T' : ℝ) - L ^ ((3 : ℝ) / 5)) * Real.log 2 < (asT'.sum : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_right hsum_gt hlog2_pos
    have hlog_N_le : Real.log (N : ℝ) ≤ Real.log (y ^ taoAlpha) - 2 * L ^ ((4 : ℝ) / 5) := by
      have h := Real.log_le_log hN_pos hN_hi
      rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp] at h
      linarith
    have hlog_yax : Real.log (y ^ taoAlpha / x) = Real.log (y ^ taoAlpha) - L :=
      Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt hx_pos)
    have hT_eq : (T : ℝ) = (T' : ℝ) + 1 := by
      have : T = T' + 1 := by omega
      exact_mod_cast this
    have hL35_log2 : L ^ ((3 : ℝ) / 5) * Real.log 2 ≤ (1 / 2 : ℝ) * L ^ ((4 : ℝ) / 5) := by
      have h1 : L ^ ((3 : ℝ) / 5) * Real.log 2 ≤ L ^ ((3 : ℝ) / 5) :=
        mul_le_of_le_one_right (le_of_lt (Real.rpow_pos_of_pos hL_pos _)) (by linarith)
      linarith
    have hT_43 : (T : ℝ) * Real.log (4 / 3 : ℝ) ≤
        Real.log (y ^ taoAlpha / x) - L ^ ((4 : ℝ) / 5) := by
      have h43_b : 2 * Real.log 2 - Real.log 3 ≤ 1 / 3 := by rw [h43_eq]; exact h43_le
      rw [hT_eq, hlog_yax, ← h43_eq]
      linarith only [hlog_ineq, hmul_sum, hlog_N_le, hL35_log2, hlog2_hi, h43_b, hL45_ge10]
    have hdiv_le : (T : ℝ) ≤ Real.log (y ^ taoAlpha / x) / Real.log (4 / 3 : ℝ) -
        L ^ ((4 : ℝ) / 5) / Real.log (4 / 3 : ℝ) := by
      rw [← sub_div, le_div_iff₀ h43_pos]; exact hT_43
    have hgap : L ^ ((4 : ℝ) / 5) ≤ L ^ ((4 : ℝ) / 5) / Real.log (4 / 3 : ℝ) := by
      rw [le_div_iff₀ h43_pos]; nlinarith only [hL45_pos, h43_le]
    linarith only [hdiv_le, hgap]
  exact Finset.mem_Icc.mpr ⟨hT_lo, hT_hi⟩

private theorem logOddProb_mono_on {a b : ℝ} {P Q : ℕ → Prop}
    (h : ∀ N ∈ logOddSet a b, P N → Q N) :
    logOddProb a b P ≤ logOddProb a b Q := by
  unfold logOddProb
  apply div_le_div_of_nonneg_right _ (logOddSum_nonneg a b)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro N hN
    simp only [Finset.mem_filter] at hN ⊢
    exact ⟨hN.1, h N hN.1 hN.2⟩
  · intro _ _ _; positivity

/-- **Section 4 Boundary-Strip Tail Bound (`logOddProb_firstPassageTime_not_mem_Iy`)**:
with `I_y(x, y) := Finset.Icc ⌈Real.log (y / x) / Real.log (4 / 3) + (Real.log x)^(4/5)⌉₊
⌊Real.log (y ^ taoAlpha / x) / Real.log (4 / 3) - (Real.log x)^(4/5)⌋₊`,
the logarithmic probability on `[y, y^taoAlpha]` that `N` either fails to reach `≤ x` or hits
`≤ x` outside `I_y(x, y)` is bounded by `C * (Real.log x)^(-1/5)`! -/
theorem logOddProb_firstPassageTime_not_mem_Iy :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∀ y : ℝ, x ^ taoAlpha ≤ y → y ≤ x ^ (taoAlpha ^ 2) →
          let Iy := Finset.Icc
            ⌈Real.log (y / x) / Real.log (4 / 3 : ℝ) + (Real.log x) ^ ((4 : ℝ) / 5)⌉₊
            ⌊Real.log (y ^ taoAlpha / x) / Real.log (4 / 3 : ℝ) - (Real.log x) ^ ((4 : ℝ) / 5)⌋₊
          logOddProb y (y ^ taoAlpha) (fun N => ¬ (reachesLe x N ∧ firstPassageTime x N ∈ Iy)) ≤
            C * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
  rcases logOddProb_not_goodTube with ⟨X₁, _, C₁, hC₁, hgt_prob⟩
  set X₀ : ℝ := max X₁ (Real.exp ((10 : ℝ) ^ 20))
  have hX₀_16 : 16 ≤ X₀ := le_trans (by have := Real.add_one_le_exp ((10 : ℝ) ^ 20); linarith)
    (le_max_right _ _)
  refine ⟨X₀, hX₀_16, C₁ + 16000, by linarith, fun x hx y hy_lo hy_hi => ?_⟩
  intro Iy
  have hx_X₁ : X₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx_exp : Real.exp ((10 : ℝ) ^ 20) ≤ x := le_trans (le_max_right _ _) hx
  set L : ℝ := Real.log x
  set n₀ : ℕ := ⌊L / (10 * Real.log 2)⌋₊
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_exp
  have ⟨hL, _, _, _, _, _, _⟩ := pow_n0_bounds hx_exp
  have ⟨hy4, h2y_le, hx_lt_y, hlogx_le_logy, hlog_ratio⟩ := xy_scale_bounds hx_exp hy_lo hy_hi
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hy_pos : 0 < y := lt_trans hx_pos hx_lt_y
  have ⟨hL45_le, _, _, _, _⟩ := rpow_hierarchy_of_ge_1e20 hL
  have hL45_pos : 0 < L ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos hL_pos _
  have hL45_ge10 : 10 ≤ L ^ ((4 : ℝ) / 5) := by
    have h16 : (10 : ℝ) ^ 16 ≤ L ^ ((4 : ℝ) / 5) :=
      (ten_rpow_eq (a := 16) (q := (4 : ℝ) / 5) (by norm_num)).trans_le
        (Real.rpow_le_rpow (by positivity) hL (by norm_num))
    linarith
  set yL : ℝ := y * Real.exp (2 * L ^ ((4 : ℝ) / 5))
  set yR : ℝ := y ^ taoAlpha * Real.exp (-(2 * L ^ ((4 : ℝ) / 5)))
  -- Union bound over `¬ goodTube x n₀`, left strip `N < yL`, and right strip `yR < N`.
  have hunion_prob :
      logOddProb y (y ^ taoAlpha) (fun N => ¬ (reachesLe x N ∧ firstPassageTime x N ∈ Iy)) ≤
        logOddProb y (y ^ taoAlpha) (fun N => ¬ goodTube x n₀ (syracuseVals n₀ N)) +
        logOddProb y (y ^ taoAlpha) (fun N => (N : ℝ) < yL) +
        logOddProb y (y ^ taoAlpha) (fun N => yR < (N : ℝ)) := by
    have hstep1 :
        logOddProb y (y ^ taoAlpha) (fun N => ¬ (reachesLe x N ∧ firstPassageTime x N ∈ Iy)) ≤
          logOddProb y (y ^ taoAlpha)
            (fun N => (¬ goodTube x n₀ (syracuseVals n₀ N) ∨ (N : ℝ) < yL) ∨ yR < (N : ℝ)) := by
      apply logOddProb_mono_on
      intro N hN_mem hN_bad
      by_contra hnot
      push Not at hnot
      exact hN_bad (firstPassageTime_mem_Iy_of_goodTube_strip hx_exp hy_lo hy_hi hN_mem
        hnot.1.1 hnot.1.2 hnot.2)
    have hstep2 := logOddProb_or_le y (y ^ taoAlpha)
      (fun N => ¬ goodTube x n₀ (syracuseVals n₀ N) ∨ (N : ℝ) < yL) (fun N => yR < (N : ℝ))
    have hstep3 := logOddProb_or_le y (y ^ taoAlpha)
      (fun N => ¬ goodTube x n₀ (syracuseVals n₀ N)) (fun N => (N : ℝ) < yL)
    linarith
  -- Bound denominator `logOddSum y (y^taoAlpha) ≥ (1 / 4000) * L`.
  have hS_ge : (1 / 4000 : ℝ) * L ≤ logOddSum y (y ^ taoAlpha) := by
    have hlo := (abs_le.mp (logOddSum_approx_sharp hy4 h2y_le)).1
    have h1y : 1 / y ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hy4
    linarith
  have hS_pos : 0 < logOddSum y (y ^ taoAlpha) := lt_of_lt_of_le (by positivity) hS_ge
  -- Bound left strip `∑_{N ∈ logOddSet y (y^taoAlpha), N < yL} 1/N ≤ 2 * L^(4/5)`.
  have hleft_num :
      ∑ N ∈ (logOddSet y (y ^ taoAlpha)).filter (fun N : ℕ => (N : ℝ) < yL), (1 : ℝ) / (N : ℝ) ≤
        2 * L ^ ((4 : ℝ) / 5) := by
    have hsub : (logOddSet y (y ^ taoAlpha)).filter (fun N : ℕ => (N : ℝ) < yL) ⊆
        (Finset.Icc ⌈y⌉₊ ⌊yL⌋₊).filter (fun N => N % 2 = 1) := by
      intro N hN
      simp only [logOddSet, Finset.mem_filter, Finset.mem_Icc] at hN ⊢
      exact ⟨⟨hN.1.1.1, Nat.le_floor (le_of_lt hN.2)⟩, Nat.odd_iff.mp hN.1.2⟩
    have h1 : ∑ N ∈ (logOddSet y (y ^ taoAlpha)).filter (fun N : ℕ => (N : ℝ) < yL), (1 : ℝ) / (N : ℝ) ≤
        ∑ N ∈ (Finset.Icc ⌈y⌉₊ ⌊yL⌋₊).filter (fun N => N % 2 = 1), (1 : ℝ) / (N : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hy_le_yL : y ≤ yL := by
      dsimp only [yL]
      have hexp1 : 1 ≤ Real.exp (2 * L ^ ((4 : ℝ) / 5)) := Real.one_le_exp (by positivity)
      nlinarith
    have hup := sum_inv_ap_Icc_le (a := y) (b := yL) (q := 2) (r := 1)
      (by linarith) hy_le_yL (by omega) (by omega)
    rw [Nat.cast_ofNat] at hup
    have hlog_div : Real.log (yL / y) = 2 * L ^ ((4 : ℝ) / 5) := by
      dsimp only [yL]
      rw [mul_div_cancel_left₀ _ (ne_of_gt hy_pos), Real.log_exp]
    rw [hlog_div] at hup
    have h1y : 1 / y ≤ 1 := by rw [div_le_one hy_pos]; linarith
    linarith
  -- Bound right strip `∑_{N ∈ logOddSet y (y^taoAlpha), yR < N} 1/N ≤ 2 * L^(4/5)`.
  have hright_num :
      ∑ N ∈ (logOddSet y (y ^ taoAlpha)).filter (fun N : ℕ => yR < (N : ℝ)), (1 : ℝ) / (N : ℝ) ≤
        2 * L ^ ((4 : ℝ) / 5) := by
    have hsub : (logOddSet y (y ^ taoAlpha)).filter (fun N : ℕ => yR < (N : ℝ)) ⊆
        (Finset.Icc ⌈yR⌉₊ ⌊y ^ taoAlpha⌋₊).filter (fun N => N % 2 = 1) := by
      intro N hN
      simp only [logOddSet, Finset.mem_filter, Finset.mem_Icc] at hN ⊢
      exact ⟨⟨Nat.ceil_le.mpr (le_of_lt hN.2), hN.1.1.2⟩, Nat.odd_iff.mp hN.1.2⟩
    have h1 : ∑ N ∈ (logOddSet y (y ^ taoAlpha)).filter (fun N : ℕ => yR < (N : ℝ)), (1 : ℝ) / (N : ℝ) ≤
        ∑ N ∈ (Finset.Icc ⌈yR⌉₊ ⌊y ^ taoAlpha⌋₊).filter (fun N => N % 2 = 1), (1 : ℝ) / (N : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hy_le_yR : y ≤ yR := by
      have hlog : Real.log y ≤ Real.log yR := by
        dsimp only [yR]
        rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt (Real.exp_pos _)),
          Real.log_rpow hy_pos, Real.log_exp]
        have hta : taoAlpha = 1 + 1 / 1000 := by unfold taoAlpha; norm_num
        rw [hta]; nlinarith
      exact (Real.log_le_log_iff hy_pos (by dsimp only [yR]; positivity)).mp hlog
    have hyR_le_ya : yR ≤ y ^ taoAlpha := by
      dsimp only [yR]
      have hexp1 : Real.exp (-(2 * L ^ ((4 : ℝ) / 5))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hya_pos : 0 < y ^ taoAlpha := Real.rpow_pos_of_pos hy_pos _
      nlinarith
    have hup := sum_inv_ap_Icc_le (a := yR) (b := y ^ taoAlpha) (q := 2) (r := 1)
      (by linarith) hyR_le_ya (by omega) (by omega)
    rw [Nat.cast_ofNat] at hup
    have hlog_div : Real.log (y ^ taoAlpha / yR) = 2 * L ^ ((4 : ℝ) / 5) := by
      dsimp only [yR]
      have hya_ne : y ^ taoAlpha ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hy_pos _)
      have hrew : y ^ taoAlpha / (y ^ taoAlpha * Real.exp (-(2 * L ^ ((4 : ℝ) / 5)))) =
          Real.exp (2 * L ^ ((4 : ℝ) / 5)) := by
        rw [div_mul_eq_div_div, div_self hya_ne, one_div, ← Real.exp_neg, neg_neg]
      rw [hrew, Real.log_exp]
    rw [hlog_div] at hup
    have h1yR : 1 / yR ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hstrips :
      logOddProb y (y ^ taoAlpha) (fun N : ℕ => (N : ℝ) < yL) +
        logOddProb y (y ^ taoAlpha) (fun N : ℕ => yR < (N : ℝ)) ≤
        16000 * L ^ (-(1 / 5 : ℝ)) := by
    unfold logOddProb
    rw [← add_div]
    have hnum_sum :
        (∑ N ∈ (logOddSet y (y ^ taoAlpha)).filter (fun N : ℕ => (N : ℝ) < yL), (1 : ℝ) / (N : ℝ)) +
        (∑ N ∈ (logOddSet y (y ^ taoAlpha)).filter (fun N : ℕ => yR < (N : ℝ)), (1 : ℝ) / (N : ℝ)) ≤
        4 * L ^ ((4 : ℝ) / 5) := by
      linarith
    calc
      ((∑ N ∈ (logOddSet y (y ^ taoAlpha)).filter (fun N : ℕ => (N : ℝ) < yL), (1 : ℝ) / (N : ℝ)) +
        (∑ N ∈ (logOddSet y (y ^ taoAlpha)).filter (fun N : ℕ => yR < (N : ℝ)), (1 : ℝ) / (N : ℝ))) /
        logOddSum y (y ^ taoAlpha)
          ≤ (4 * L ^ ((4 : ℝ) / 5)) / ((1 / 4000 : ℝ) * L) :=
            div_le_div₀ (by positivity) hnum_sum (by positivity) hS_ge
      _ = 16000 * L ^ (-(1 / 5 : ℝ)) := by
            have hLpow : L ^ ((4 : ℝ) / 5) / L = L ^ (-(1 / 5 : ℝ)) := by
              conv_lhs => arg 2; rw [← Real.rpow_one L]
              rw [← Real.rpow_sub hL_pos]; norm_num
            rw [← hLpow]; field_simp [ne_of_gt hL_pos]; ring
  have hgt_b := hgt_prob x hx_X₁ y hy_lo hy_hi n₀ le_rfl
  linarith

/-!
## 3. Deterministic Good-Tube First-Passage Window Equivalences (for `TaoProp110.lean`)
-/

/-- Every `n ∈ I_y(x, y)` satisfies `m₀ + 1 ≤ n ≤ n₀` (for `x ≥ exp(10^20)` and
`y ∈ [x^taoAlpha, x^(taoAlpha^2)]`). -/
theorem mem_Iy_bounds {x y : ℝ} {n : ℕ}
    (hx : Real.exp ((10 : ℝ) ^ 20) ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    (hn : n ∈ Finset.Icc
      ⌈Real.log (y / x) / Real.log (4 / 3 : ℝ) + (Real.log x) ^ ((4 : ℝ) / 5)⌉₊
      ⌊Real.log (y ^ taoAlpha / x) / Real.log (4 / 3 : ℝ) - (Real.log x) ^ ((4 : ℝ) / 5)⌋₊) :
    ⌊((taoAlpha - 1) / 100) * Real.log x⌋₊ + 1 ≤ n ∧
      n ≤ ⌊Real.log x / (10 * Real.log 2)⌋₊ := by
  set L := Real.log x
  set m₀ := ⌊((taoAlpha - 1) / 100) * L⌋₊
  set n₀ := ⌊L / (10 * Real.log 2)⌋₊
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have ⟨hL, hn0_ge, _, _, _, _, _⟩ := pow_n0_bounds hx
  have ⟨_, _, hx_lt_y, _, _⟩ := xy_scale_bounds hx hy_lo hy_hi
  have hy_pos : 0 < y := lt_trans hx_pos hx_lt_y
  have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter
  have h43_le : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := log_four_thirds_le_third
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := by linarith
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hL45_pos : 0 < L ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos hL_pos _
  have ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
  constructor
  · have hlog_yx : (1 / 1000 : ℝ) * L ≤ Real.log (y / x) := by
      rw [Real.log_div (ne_of_gt hy_pos) (ne_of_gt hx_pos)]
      have h := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hy_lo
      rw [Real.log_rpow hx_pos] at h
      have hta : taoAlpha - 1 = 1 / 1000 := by unfold taoAlpha; norm_num
      nlinarith
    have hdiv_ge : (3 / 1000 : ℝ) * L ≤ Real.log (y / x) / Real.log (4 / 3 : ℝ) := by
      rw [le_div_iff₀ h43_pos]; nlinarith
    have hm0_le : (m₀ : ℝ) ≤ (1 / 100000 : ℝ) * L := by
      have h1 : (m₀ : ℝ) ≤ ((taoAlpha - 1) / 100) * L := Nat.floor_le (by unfold taoAlpha; positivity)
      have hta : (taoAlpha - 1) / 100 = 1 / 100000 := by unfold taoAlpha; norm_num
      rwa [hta] at h1
    have hn_ge_R : Real.log (y / x) / Real.log (4 / 3 : ℝ) + L ^ ((4 : ℝ) / 5) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn_lo)
    have hR : ((m₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp hR
  · have hlog_yax : Real.log (y ^ taoAlpha / x) ≤ (4 / 1000 : ℝ) * L := by
      rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt hx_pos),
        Real.log_rpow hy_pos]
      have h := Real.log_le_log hy_pos hy_hi
      rw [Real.log_rpow hx_pos] at h
      have hta3 : taoAlpha * taoAlpha ^ 2 - 1 ≤ 4 / 1000 := by unfold taoAlpha; norm_num
      nlinarith [taoAlpha_pos]
    have hdiv_le : Real.log (y ^ taoAlpha / x) / Real.log (4 / 3 : ℝ) ≤ (16 / 1000 : ℝ) * L := by
      rw [div_le_iff₀ h43_pos]; nlinarith
    have hn_le_R : (n : ℝ) ≤ Real.log (y ^ taoAlpha / x) / Real.log (4 / 3 : ℝ) - L ^ ((4 : ℝ) / 5) :=
      le_trans (Nat.cast_le.mpr hn_hi) (Nat.floor_le (by
        have hpos_fl : 0 ≤ Real.log (y ^ taoAlpha / x) / Real.log (4 / 3 : ℝ) - L ^ ((4 : ℝ) / 5) := by
          have h1 : (1 / 1000 : ℝ) * L ≤ Real.log (y ^ taoAlpha / x) := by
            rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt hx_pos),
              Real.log_rpow hy_pos]
            have h := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hy_lo
            rw [Real.log_rpow hx_pos] at h
            have hta2 : taoAlpha * taoAlpha - 1 ≥ 1 / 1000 := by unfold taoAlpha; norm_num
            nlinarith [taoAlpha_pos]
          have h2 : (3 / 1000 : ℝ) * L ≤ Real.log (y ^ taoAlpha / x) / Real.log (4 / 3 : ℝ) := by
            rw [le_div_iff₀ h43_pos]; nlinarith
          have hL45 := (rpow_hierarchy_of_ge_1e20 hL).1
          linarith
        exact hpos_fl))
    have hR : (n : ℝ) ≤ (n₀ : ℝ) := by linarith
    exact Nat.cast_le.mp hR

/-- **Forward Event Inclusion (`goodTube_firstPassage_implies_mid_window`)**:
if `x ≥ exp(10^20)`, `y ∈ [x^taoAlpha, x^(taoAlpha^2)]`, `N ∈ logOddSet y (y^taoAlpha)` satisfies
`goodTube x n₀ (syracuseVals n₀ N)` and `n := firstPassageTime x N ∈ I_y(x, y)`, then
`M := syracuseIter (n - m₀) N` satisfies all conditions of Tao's mid-window set `E'`:
`Odd M`, `reachesLe x M`, `firstPassageTime x M = m₀`, `firstPassageLoc x M = firstPassageLoc x N`,
`exp(-L^(7/10)) * (4/3)^m₀ * x ≤ M ≤ exp(L^(7/10)) * (4/3)^m₀ * x`,
`goodTube x (n - m₀) (syracuseVals (n - m₀) N)`, and the exact affine equation! -/
theorem goodTube_firstPassage_implies_mid_window {x y : ℝ} {N : ℕ}
    (hx : Real.exp ((10 : ℝ) ^ 20) ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    (hN : N ∈ logOddSet y (y ^ taoAlpha))
    (hgt : goodTube x ⌊Real.log x / (10 * Real.log 2)⌋₊
      (syracuseVals ⌊Real.log x / (10 * Real.log 2)⌋₊ N))
    (hn_mem : firstPassageTime x N ∈ Finset.Icc
      ⌈Real.log (y / x) / Real.log (4 / 3 : ℝ) + (Real.log x) ^ ((4 : ℝ) / 5)⌉₊
      ⌊Real.log (y ^ taoAlpha / x) / Real.log (4 / 3 : ℝ) - (Real.log x) ^ ((4 : ℝ) / 5)⌋₊) :
    let m₀ := ⌊((taoAlpha - 1) / 100) * Real.log x⌋₊
    let n := firstPassageTime x N
    let M := syracuseIter (n - m₀) N
    Odd M ∧ reachesLe x M ∧ firstPassageTime x M = m₀ ∧
      firstPassageLoc x M = firstPassageLoc x N ∧
      Real.exp (-(Real.log x) ^ ((7 : ℝ) / 10)) * (4 / 3 : ℝ) ^ m₀ * x ≤ (M : ℝ) ∧
      (M : ℝ) ≤ Real.exp ((Real.log x) ^ ((7 : ℝ) / 10)) * (4 / 3 : ℝ) ^ m₀ * x ∧
      goodTube x (n - m₀) (syracuseVals (n - m₀) N) := by
  intro m₀ n M
  set L := Real.log x
  set n₀ := ⌊L / (10 * Real.log 2)⌋₊
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have ⟨hL, _, _, _, _, _, h3lt_half⟩ := pow_n0_bounds hx
  have ⟨_, _, hL35_le_L710, _, _⟩ := rpow_hierarchy_of_ge_1e20 hL
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hreach : reachesLe x N := ⟨n₀, syracuseIter_n0_le_of_goodTube hx hy_lo hy_hi hN hgt⟩
  have ⟨hm0_lt_n, hn_le_n0⟩ := mem_Iy_bounds hx hy_lo hy_hi hn_mem
  change m₀ + 1 ≤ n at hm0_lt_n
  change n ≤ n₀ at hn_le_n0
  have hm0_pos : 1 ≤ m₀ := by
    have hfl : ((taoAlpha - 1) / 100) * L < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hta : (taoAlpha - 1) / 100 = 1 / 100000 := by unfold taoAlpha; norm_num
    rw [hta] at hfl
    have h1 : (1 : ℝ) ≤ (m₀ : ℝ) := by linarith
    exact_mod_cast h1
  have hN_odd : Odd N := (Finset.mem_filter.mp hN).2
  have hM_odd : Odd M := Nat.odd_iff.mpr (syracuseIter_mod_two (Nat.odd_iff.mp hN_odd) (n - m₀))
  have hM_iter_m0 : syracuseIter m₀ M = syracuseIter n N := by
    dsimp only [M]
    rw [← syracuseIter_add, show m₀ + (n - m₀) = n by omega]
  have hM_reach : reachesLe x M := by
    refine ⟨m₀, ?_⟩
    rw [hM_iter_m0, ← firstPassageLoc_eq_syracuseIter hreach]
    exact firstPassageLoc_le hreach
  have hM_time : firstPassageTime x M = m₀ := by
    unfold firstPassageTime
    rw [dite_eq_left hM_reach]
    apply le_antisymm
    · apply Nat.find_min' hM_reach
      rw [hM_iter_m0, ← firstPassageLoc_eq_syracuseIter hreach]
      exact firstPassageLoc_le hreach
    · by_contra hlt; push Not at hlt
      have hspec := Nat.find_spec hM_reach
      dsimp only [M] at hspec
      rw [← syracuseIter_add] at hspec
      have hmin : Nat.find hreach ≤ Nat.find hM_reach + (n - m₀) := Nat.find_min' hreach hspec
      have hn_eq : n = Nat.find hreach := by
        dsimp only [n, firstPassageTime]; rw [dite_eq_left hreach]
      omega
  have hM_loc : firstPassageLoc x M = firstPassageLoc x N := by
    rw [firstPassageLoc_eq_syracuseIter hM_reach, hM_time, hM_iter_m0,
      firstPassageLoc_eq_syracuseIter hreach]
  -- Bound `M` above using `b := syracuseVals m₀ M`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070
  have hL710_ge10 : 10 ≤ L ^ ((7 : ℝ) / 10) := by
    have h14 : (10 : ℝ) ^ 14 ≤ L ^ ((7 : ℝ) / 10) :=
      (ten_rpow_eq (a := 14) (q := (7 : ℝ) / 10) (by norm_num)).trans_le
        (Real.rpow_le_rpow (by positivity) hL (by norm_num))
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by
    rcases hM_odd with ⟨t, ht⟩; omega)
  have hM_le : (M : ℝ) ≤ Real.exp (L ^ ((7 : ℝ) / 10)) * (4 / 3 : ℝ) ^ m₀ * x := by
    set b := syracuseVals m₀ M
    have hb_sum_eq : (syracuseVals (n - m₀) N).sum + b.sum = (syracuseVals n N).sum := by
      have hadd := syracuseVals_add (n - m₀) m₀ N
      rw [show n - m₀ + m₀ = n by omega] at hadd
      rw [hadd, List.sum_append]
    have hdev_n := hgt.2.2 n hn_le_n0
    have hdev_d := hgt.2.2 (n - m₀) (by omega)
    rw [syracuseVals_take hn_le_n0 N] at hdev_n
    rw [syracuseVals_take (by omega : n - m₀ ≤ n₀) N] at hdev_d
    have hb_sum_lt : (b.sum : ℝ) < 2 * (m₀ : ℝ) + 2 * L ^ ((3 : ℝ) / 5) := by
      have h1 := (abs_lt.mp hdev_n).2
      have h2 := (abs_lt.mp hdev_d).1
      have hsumR : ((syracuseVals (n - m₀) N).sum : ℝ) + (b.sum : ℝ) = ((syracuseVals n N).sum : ℝ) := by
        exact_mod_cast hb_sum_eq
      have hsubR : ((n - m₀ : ℕ) : ℝ) + (m₀ : ℝ) = (n : ℝ) := by
        have : n - m₀ + m₀ = n := by omega
        exact_mod_cast this
      linarith
    have haff : 2 ^ b.sum * syracuseIter m₀ M = 3 ^ m₀ * M + syrAffineConst b :=
      syracuseIter_affine_eq m₀ M
    have hiter_le : (syracuseIter m₀ M : ℝ) ≤ x := by
      rw [← hM_time, ← firstPassageLoc_eq_syracuseIter hM_reach]; exact firstPassageLoc_le hM_reach
    have h3M_le : (3 : ℝ) ^ m₀ * (M : ℝ) ≤ (2 : ℝ) ^ b.sum * x := by
      have hnat : 3 ^ m₀ * M ≤ 2 ^ b.sum * syracuseIter m₀ M := by omega
      have hR : (3 : ℝ) ^ m₀ * (M : ℝ) ≤ (2 : ℝ) ^ b.sum * (syracuseIter m₀ M : ℝ) := by
        exact_mod_cast hnat
      exact le_trans hR (mul_le_mul_of_nonneg_left hiter_le (by positivity))
    have hlog := Real.log_le_log (by positivity) h3M_le
    rw [Real.log_mul (by positivity) (ne_of_gt hM_pos),
      Real.log_mul (by positivity) (ne_of_gt hx_pos),
      Real.log_pow, Real.log_pow] at hlog
    have hlog_goal : Real.log (M : ℝ) ≤
        Real.log (Real.exp (L ^ ((7 : ℝ) / 10)) * (4 / 3 : ℝ) ^ m₀ * x) := by
      rw [Real.log_mul (by positivity) (ne_of_gt hx_pos),
        Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity),
        Real.log_exp, Real.log_pow,
        Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast
      have hmul : (b.sum : ℝ) * Real.log 2 < (2 * (m₀ : ℝ) + 2 * L ^ ((3 : ℝ) / 5)) * Real.log 2 :=
        mul_lt_mul_of_pos_right hb_sum_lt hlog2_pos
      have h35_710 : 2 * L ^ ((3 : ℝ) / 5) * Real.log 2 ≤ L ^ ((7 : ℝ) / 10) := by
        have h1 : 2 * L ^ ((3 : ℝ) / 5) * Real.log 2 ≤ 2 * L ^ ((3 : ℝ) / 5) := by
          nlinarith [Real.rpow_pos_of_pos hL_pos ((3 : ℝ) / 5)]
        linarith
      linarith
    exact (Real.log_le_log_iff hM_pos (by positivity)).mp hlog_goal
  -- Bound `M` below using `b' := syracuseVals (m₀ - 1) M` and `syracuseIter (m₀ - 1) M > x`.
  have hM_ge : Real.exp (-L ^ ((7 : ℝ) / 10)) * (4 / 3 : ℝ) ^ m₀ * x ≤ (M : ℝ) := by
    set m' := m₀ - 1
    set b' := syracuseVals m' M
    have hb'_sum_eq : (syracuseVals (n - m₀) N).sum + b'.sum = (syracuseVals (n - 1) N).sum := by
      have hadd := syracuseVals_add (n - m₀) m' N
      rw [show n - m₀ + m' = n - 1 by omega] at hadd
      rw [hadd, List.sum_append]
    have hdev_n1 := hgt.2.2 (n - 1) (by omega)
    have hdev_d := hgt.2.2 (n - m₀) (by omega)
    rw [syracuseVals_take (by omega : n - 1 ≤ n₀) N] at hdev_n1
    rw [syracuseVals_take (by omega : n - m₀ ≤ n₀) N] at hdev_d
    have hb'_sum_gt : 2 * (m' : ℝ) - 2 * L ^ ((3 : ℝ) / 5) < (b'.sum : ℝ) := by
      have h1 := (abs_lt.mp hdev_n1).1
      have h2 := (abs_lt.mp hdev_d).2
      have hsumR : ((syracuseVals (n - m₀) N).sum : ℝ) + (b'.sum : ℝ) =
          ((syracuseVals (n - 1) N).sum : ℝ) := by exact_mod_cast hb'_sum_eq
      have hsubR : ((n - m₀ : ℕ) : ℝ) + (m' : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        have : n - m₀ + m' = n - 1 := by omega
        exact_mod_cast this
      linarith
    have hiter_gt : x < (syracuseIter m' M : ℝ) := by
      have hnot : ¬ ((syracuseIter m' M : ℝ) ≤ x) := by
        have hm'_lt : m' < Nat.find hM_reach := by
          have : Nat.find hM_reach = m₀ := by
            simpa [firstPassageTime, dite_eq_left hM_reach] using hM_time
          omega
        exact Nat.find_min hM_reach hm'_lt
      exact not_le.mp hnot
    have haff_lt : (2 : ℝ) ^ b'.sum * (syracuseIter m' M : ℝ) <
        (3 : ℝ) ^ m' * (M : ℝ) + (3 : ℝ) ^ m' * (2 : ℝ) ^ b'.sum := by
      have heq : 2 ^ b'.sum * syracuseIter m' M = 3 ^ m' * M + syrAffineConst b' :=
        syracuseIter_affine_eq m' M
      have hlt := syrAffineConst_lt b'
      rw [syracuseVals_length] at hlt
      have hnat : 2 ^ b'.sum * syracuseIter m' M < 3 ^ m' * M + 3 ^ m' * 2 ^ b'.sum := by omega
      exact_mod_cast hnat
    have h3m'_lt : (3 : ℝ) ^ m' < x / 2 := by
      have hle : (3 : ℝ) ^ m' ≤ (3 : ℝ) ^ n₀ := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3R : (3 : ℝ) ^ n₀ < x / 2 := by simpa [Nat.cast_pow, Nat.cast_ofNat] using h3lt_half
      linarith
    have hhalf_lt : (x / 2) * (2 : ℝ) ^ b'.sum < (3 : ℝ) ^ m' * (M : ℝ) := by
      have h1 : x * (2 : ℝ) ^ b'.sum < (2 : ℝ) ^ b'.sum * (syracuseIter m' M : ℝ) := by
        rw [mul_comm]; exact mul_lt_mul_of_pos_left hiter_gt (by positivity)
      have h2 : (3 : ℝ) ^ m' * (2 : ℝ) ^ b'.sum < (x / 2) * (2 : ℝ) ^ b'.sum :=
        mul_lt_mul_of_pos_right h3m'_lt (by positivity)
      linarith
    have hlog := Real.log_lt_log (by positivity) hhalf_lt
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (ne_of_gt hx_pos) (by norm_num),
      Real.log_pow,
      Real.log_mul (by positivity) (ne_of_gt hM_pos),
      Real.log_pow] at hlog
    have hlog_goal : Real.log (Real.exp (-L ^ ((7 : ℝ) / 10)) * (4 / 3 : ℝ) ^ m₀ * x) ≤
        Real.log (M : ℝ) := by
      rw [Real.log_mul (by positivity) (ne_of_gt hx_pos),
        Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity),
        Real.log_exp, Real.log_pow,
        Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast
      have hm0_eq : (m₀ : ℝ) = (m' : ℝ) + 1 := by
        have : m₀ = m' + 1 := by omega
        exact_mod_cast this
      have hmul : (2 * (m' : ℝ) - 2 * L ^ ((3 : ℝ) / 5)) * Real.log 2 < (b'.sum : ℝ) * Real.log 2 :=
        mul_lt_mul_of_pos_right hb'_sum_gt hlog2_pos
      have h35_710 : 2 * L ^ ((3 : ℝ) / 5) * Real.log 2 ≤ (1 / 2 : ℝ) * L ^ ((7 : ℝ) / 10) := by
        have h1 : 2 * L ^ ((3 : ℝ) / 5) * Real.log 2 ≤ 2 * L ^ ((3 : ℝ) / 5) := by
          nlinarith [Real.rpow_pos_of_pos hL_pos ((3 : ℝ) / 5)]
        linarith
      have hlog3_le : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      rw [hm0_eq]; linarith
    exact (Real.log_le_log_iff (by positivity) hM_pos).mp hlog_goal
  exact ⟨hM_odd, hM_reach, hM_time, hM_loc, hM_ge, hM_le, goodTube_prefix (by omega) hgt⟩

/-- **Converse Event Inclusion (`mid_window_goodTube_implies_firstPassage`, `#112` Note 3)**:
if `x ≥ exp(10^20)`, `y ∈ [x^taoAlpha, x^(taoAlpha^2)]`, `n ∈ I_y(x, y)`, `d = n - m₀`,
`Odd N`, `Odd M`, `goodTube x d as`, `M ≥ exp(-L^(7/10)) * (4/3)^m₀ * x`,
`reachesLe x M`, `firstPassageTime x M = m₀`, and `2 ^ as.sum * M = 3 ^ d * N + syrAffineConst as`,
then every intermediate iterate `j < d` stays strictly above `x`, so `reachesLe x N`,
`firstPassageTime x N = n`, and `firstPassageLoc x N = firstPassageLoc x M`! -/
theorem mid_window_goodTube_implies_firstPassage {x y : ℝ} {n N M : ℕ} {as : List ℕ}
    (hx : Real.exp ((10 : ℝ) ^ 20) ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    (hn_mem : n ∈ Finset.Icc
      ⌈Real.log (y / x) / Real.log (4 / 3 : ℝ) + (Real.log x) ^ ((4 : ℝ) / 5)⌉₊
      ⌊Real.log (y ^ taoAlpha / x) / Real.log (4 / 3 : ℝ) - (Real.log x) ^ ((4 : ℝ) / 5)⌋₊)
    (hN_odd : Odd N) (hM_odd : Odd M)
    (hgt : goodTube x (n - ⌊((taoAlpha - 1) / 100) * Real.log x⌋₊) as)
    (hM_lo : Real.exp (-(Real.log x) ^ ((7 : ℝ) / 10)) *
      (4 / 3 : ℝ) ^ ⌊((taoAlpha - 1) / 100) * Real.log x⌋₊ * x ≤ (M : ℝ))
    (hM_reach : reachesLe x M)
    (hM_time : firstPassageTime x M = ⌊((taoAlpha - 1) / 100) * Real.log x⌋₊)
    (haff : 2 ^ as.sum * M =
      3 ^ (n - ⌊((taoAlpha - 1) / 100) * Real.log x⌋₊) * N + syrAffineConst as) :
    reachesLe x N ∧ firstPassageTime x N = n ∧ firstPassageLoc x N = firstPassageLoc x M := by
  set L := Real.log x
  set m₀ := ⌊((taoAlpha - 1) / 100) * L⌋₊
  set n₀ := ⌊L / (10 * Real.log 2)⌋₊
  set d := n - m₀
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have ⟨hL, _, _, _, _, _, h3lt_half⟩ := pow_n0_bounds hx
  have ⟨_, hL710_le, _, hL35_le, _⟩ := rpow_hierarchy_of_ge_1e20 hL
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have ⟨hm0_lt_n, hn_le_n0⟩ := mem_Iy_bounds hx hy_lo hy_hi hn_mem
  change m₀ + 1 ≤ n at hm0_lt_n
  change n ≤ n₀ at hn_le_n0
  have hd_eq : as.length = d := hgt.1
  have hvals_iter : syracuseVals d N = as ∧ syracuseIter d N = M := by
    have hiff := syracuseVals_eq_iff_affine hN_odd hM_odd as hgt.2.1
    rw [hd_eq] at hiff
    exact hiff.mpr haff
  -- Show `M ≥ 2 * (2 ^ (2 * L^(3/5))) * x` (huge margin from `(4/3)^m₀` dominating `exp(L^(7/10))`).
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070
  have hM_big : 2 * (2 : ℝ) ^ (2 * L ^ ((3 : ℝ) / 5)) * x ≤ (M : ℝ) := by
    have hlog_cmp :
        Real.log (2 * (2 : ℝ) ^ (2 * L ^ ((3 : ℝ) / 5)) * x) ≤
          Real.log (Real.exp (-L ^ ((7 : ℝ) / 10)) * (4 / 3 : ℝ) ^ m₀ * x) := by
      rw [Real.log_mul (by positivity) (ne_of_gt hx_pos),
        Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)),
        Real.log_rpow (by norm_num : (0 : ℝ) < 2),
        Real.log_mul (by positivity) (ne_of_gt hx_pos),
        Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity),
        Real.log_exp, Real.log_pow]
      have hm0_gt : (1 / 100000 : ℝ) * L - 1 < (m₀ : ℝ) := by
        have hfl : ((taoAlpha - 1) / 100) * L < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hta : (taoAlpha - 1) / 100 = 1 / 100000 := by unfold taoAlpha; norm_num
        rw [hta] at hfl; linarith
      have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter
      have hm0_43 : ((1 / 100000 : ℝ) * L - 1) * (1 / 4 : ℝ) < (m₀ : ℝ) * Real.log (4 / 3 : ℝ) := by
        have h1 : ((1 / 100000 : ℝ) * L - 1) * (1 / 4 : ℝ) < (m₀ : ℝ) * (1 / 4 : ℝ) := by linarith
        have h2 : (m₀ : ℝ) * (1 / 4 : ℝ) ≤ (m₀ : ℝ) * Real.log (4 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left (le_of_lt h43_gt) (Nat.cast_nonneg m₀)
        linarith
      have h35_log2 : 2 * L ^ ((3 : ℝ) / 5) * Real.log 2 ≤ 2 * L ^ ((3 : ℝ) / 5) := by
        nlinarith [Real.rpow_pos_of_pos hL_pos ((3 : ℝ) / 5)]
      linarith
    have hle := (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_cmp
    exact le_trans hle hM_lo
  have h2x_le_M : 2 * x ≤ (M : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * L ^ ((3 : ℝ) / 5)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    nlinarith
  -- Every `j < d` satisfies `x < syracuseIter j N`.
  have hpre_gt : ∀ j < d, x < (syracuseIter j N : ℝ) := by
    intro j hj
    set u := syracuseIter j N
    set r := d - j
    set c := syracuseVals r u
    have hiter_r : syracuseIter r u = M := by
      dsimp only [u, r]
      rw [← syracuseIter_add, show d - j + j = d by omega, hvals_iter.2]
    have hc_sum_eq : (as.take j).sum + c.sum = as.sum := by
      have hadd := syracuseVals_add j r N
      rw [show j + r = d by omega, hvals_iter.1, ← syracuseVals_take (le_of_lt hj) N,
        hvals_iter.1] at hadd
      have h := congrArg List.sum hadd
      rw [List.sum_append] at h
      exact h.symm
    have hdev_d := hgt.2.2 d le_rfl
    rw [List.take_of_length_le (le_of_eq hd_eq)] at hdev_d
    have hdev_j := hgt.2.2 j (le_of_lt hj)
    have hc_sum_gt : 2 * (r : ℝ) - 2 * L ^ ((3 : ℝ) / 5) < (c.sum : ℝ) := by
      have h1 := (abs_lt.mp hdev_d).1
      have h2 := (abs_lt.mp hdev_j).2
      have hsumR : ((as.take j).sum : ℝ) + (c.sum : ℝ) = (as.sum : ℝ) := by exact_mod_cast hc_sum_eq
      have hsubR : (j : ℝ) + (r : ℝ) = (d : ℝ) := by
        have : j + r = d := by omega
        exact_mod_cast this
      linarith
    have haff_c : (2 : ℝ) ^ c.sum * (M : ℝ) <
        (3 : ℝ) ^ r * (u : ℝ) + (3 : ℝ) ^ r * (2 : ℝ) ^ c.sum := by
      have heq : 2 ^ c.sum * syracuseIter r u = 3 ^ r * u + syrAffineConst c :=
        syracuseIter_affine_eq r u
      rw [hiter_r] at heq
      have hlt := syrAffineConst_lt c
      rw [syracuseVals_length] at hlt
      have hnat : 2 ^ c.sum * M < 3 ^ r * u + 3 ^ r * 2 ^ c.sum := by omega
      exact_mod_cast hnat
    have h3r_lt_M2 : (3 : ℝ) ^ r < (M : ℝ) / 2 := by
      have hle : (3 : ℝ) ^ r ≤ (3 : ℝ) ^ n₀ := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3R : (3 : ℝ) ^ n₀ < x / 2 := by simpa [Nat.cast_pow, Nat.cast_ofNat] using h3lt_half
      linarith
    have hhalf_M : ((M : ℝ) / 2) * (2 : ℝ) ^ c.sum < (3 : ℝ) ^ r * (u : ℝ) := by
      have h1 : (3 : ℝ) ^ r * (2 : ℝ) ^ c.sum < ((M : ℝ) / 2) * (2 : ℝ) ^ c.sum :=
        mul_lt_mul_of_pos_right h3r_lt_M2 (by positivity)
      linarith
    -- Show `x * 3^r ≤ (M / 2) * 2^c.sum` using `hM_big` and `hc_sum_gt`.
    have hM2_ge : x * (3 : ℝ) ^ r ≤ ((M : ℝ) / 2) * (2 : ℝ) ^ c.sum := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
      have hlog : Real.log (x * (3 : ℝ) ^ r) ≤ Real.log (((M : ℝ) / 2) * (2 : ℝ) ^ c.sum) := by
        rw [Real.log_mul (ne_of_gt hx_pos) (by positivity), Real.log_pow,
          Real.log_mul (by positivity) (by positivity), Real.log_div (ne_of_gt hM_pos) (by norm_num),
          Real.log_pow]
        have hlogM_ge : Real.log 2 + 2 * L ^ ((3 : ℝ) / 5) * Real.log 2 + L ≤ Real.log (M : ℝ) := by
          have h := Real.log_le_log (by positivity) hM_big
          rw [Real.log_mul (by positivity) (ne_of_gt hx_pos),
            Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)),
            Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
          exact h
        have hmul_c : (2 * (r : ℝ) - 2 * L ^ ((3 : ℝ) / 5)) * Real.log 2 < (c.sum : ℝ) * Real.log 2 :=
          mul_lt_mul_of_pos_right hc_sum_gt hlog2_pos
        have hr_43 : (0 : ℝ) ≤ (r : ℝ) * (2 * Real.log 2 - Real.log 3) := by
          have h43_eq : 2 * Real.log 2 - Real.log 3 = Real.log (4 / 3 : ℝ) := by
            rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
              Real.log_pow]
            push_cast; ring
          rw [h43_eq]
          exact mul_nonneg (Nat.cast_nonneg r) (by linarith [log_four_thirds_gt_quarter])
        linarith
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
    have hlt_u : x * (3 : ℝ) ^ r < (3 : ℝ) ^ r * (u : ℝ) := lt_of_le_of_lt hM2_ge hhalf_M
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) r]
  -- Now prove `reachesLe x N`, `firstPassageTime x N = n`, and `firstPassageLoc x N = firstPassageLoc x M`.
  have hiter_n : syracuseIter n N = firstPassageLoc x M := by
    rw [show n = m₀ + d by omega, syracuseIter_add, hvals_iter.2, ← hM_time,
      ← firstPassageLoc_eq_syracuseIter hM_reach]
  have hN_reach : reachesLe x N := by
    refine ⟨n, ?_⟩
    rw [hiter_n]; exact firstPassageLoc_le hM_reach
  have hN_time : firstPassageTime x N = n := by
    unfold firstPassageTime
    rw [dite_eq_left hN_reach]
    apply le_antisymm
    · apply Nat.find_min' hN_reach
      rw [hiter_n]; exact firstPassageLoc_le hM_reach
    · by_contra hlt; push Not at hlt
      set k := Nat.find hN_reach
      have hk_le : (syracuseIter k N : ℝ) ≤ x := Nat.find_spec hN_reach
      by_cases hkd : k < d
      · exact not_le.mpr (hpre_gt k hkd) hk_le
      · have hkm : k - d < m₀ := by omega
        have hk_eq : syracuseIter k N = syracuseIter (k - d) M := by
          conv_lhs => rw [show k = (k - d) + d by omega]
          rw [syracuseIter_add, hvals_iter.2]
        rw [hk_eq] at hk_le
        have hmin_M : m₀ ≤ k - d := by
          rw [← hM_time]
          unfold firstPassageTime; rw [dite_eq_left hM_reach]
          exact Nat.find_min' hM_reach hk_le
        omega
  have hN_loc : firstPassageLoc x N = firstPassageLoc x M := by
    rw [firstPassageLoc_eq_syracuseIter hN_reach, hN_time, hiter_n]
  exact ⟨hN_reach, hN_time, hN_loc⟩

end GoodTubeAndSection4

end
