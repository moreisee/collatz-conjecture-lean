module

public import Collatz.TaoProp117Theta
public import Collatz.TaoProp114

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
# Sum-Conditioned Fine-Scale `3`-Adic Mixing for the Syracuse Walk

This module proves superpolynomial fine-scale `3`-adic mixing for the sum-conditioned
Syracuse probability distribution `syrCondMeasure n S` on `ZMod (3 ^ n)` uniformly across
the central window `|S - 2 n| ≤ C √n`, resolving the mixing bottleneck needed to upgrade
Tao (2019), Theorem 1.1 from logarithmic density to natural density `1` (Remark 1.16).

Everything is formalized on pure finite spaces (`Fin n → Fin S`, `Fin K`, and `ZMod (3 ^ n)`)
with zero measure theory, zero integrals, and zero infinite series:

1. **Pure Finite Definitions & Zero-Stirling Binomial Bounds**:
   - `syrSumProb`, `syrSumWeight`, `syrCondMeasure` (exact finite sums via `syrPrefixMod`).
   - Stars-and-bars total mass `sum_syrSumWeight_eq_syrSumProb`, `sum_syrSumProb_le_one`,
     `sum_syrCondMeasure_eq_one`.
   - Universal peak bound `syrSumProb_le_inv_sqrt` (`≤ 1 / √n`), central-window lower bound
     `syrSumProb_ge_of_window` (`≥ exp(-2 C² - 1) / (4 √n)`), pure-rational tail
     `syrSumProb_tail_four_mul` (`≤ (16 / 27)^k`), and two-sided Chernoff tail
     `syrSumProb_two_sided_chernoff`.
2. **Pure Finite Discrete Fourier Inversion (`norm_dft3_syrSumWeight_le`)**:
   - Exact roots-of-unity orthogonality on `Fin (d * M + 1)` with `M = max S' d * syrPeriod d`,
     combining `TaoProp117Theta.syrCharTheta_period_scale` and `(1 + 1/(2 d))^d ≤ exp(1/2) < 2`
     to yield `‖dft3 d (syrSumWeight d S') η‖ ≤ 2 * sup_θ ‖syrCharTheta d θ η‖`.
3. **Exact Projection Marginal Identity & General `osc3` Telescoping**:
   - `projPush3`, `projPush3_trans`, `osc3_telescope_general`, and
     `projThreePow_syrSumWeight`.
4. **Uniform-in-`S` Close-Regime Mixing (`osc3_syrSumWeight_close_regime`)**:
   - Stopping-time decomposition, prefix–suffix DFT factorization, `3`-adic separation
     (`TaoProp114.syrPrefixMod_inj_of_good`), discrete Fourier inversion, and uniform
     `TaoProp117Theta.tao_prop_117_theta`.
5. **Full-Range Sum-Conditioned Mixing (`osc3_syrCondMeasure_superpoly`)**:
   - Two-regime close step (`k > n / 2` and `k ≤ n / 2`) plus geometric telescoping
     (`m ↦ 10 * m / 9`) down to all `1 ≤ m ≤ n`.
-/

@[expose] public section

/-!
## 1. Pure Finite Definitions & Elementary Zero-Stirling Binomial Bounds
-/

/-- Exact `Geom(1/2)^n` probability that `n` positive geometric steps sum to `S`:
`p_{n, S} = C(S - 1, n - 1) * 2^(-S)` for `1 ≤ n ≤ S`, `1` at `(0, 0)`, and `0` otherwise. -/
noncomputable def syrSumProb (n S : ℕ) : ℝ :=
  if n = 0 then (if S = 0 then 1 else 0)
  else if S < n then 0
  else ((Nat.choose (S - 1) (n - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ S

/-- Unnormalized sum-conditioned `3`-adic Syracuse weight on `ZMod (3 ^ n)` at total sum `S`. -/
noncomputable def syrSumWeight (n S : ℕ) (Y : ZMod (3 ^ n)) : ℝ :=
  if n = 0 then (if S = 0 then 1 else 0)
  else
    ∑ _u ∈ Finset.univ.filter (fun u : Fin n → Fin S =>
        (∑ i : Fin n, ((u i).val + 1)) = S ∧ syrPrefixMod n u = Y),
      (1 / 2 : ℝ) ^ S

/-- Conditional `3`-adic Syracuse probability measure on `ZMod (3 ^ n)` given total sum `S`. -/
noncomputable def syrCondMeasure (n S : ℕ) (Y : ZMod (3 ^ n)) : ℝ :=
  syrSumWeight n S Y / syrSumProb n S

section BasicBinomial

open scoped Classical

theorem syrSumProb_nonneg (n S : ℕ) : 0 ≤ syrSumProb n S := by
  unfold syrSumProb
  split_ifs <;> positivity

theorem syrSumWeight_nonneg (n S : ℕ) (Y : ZMod (3 ^ n)) : 0 ≤ syrSumWeight n S Y := by
  unfold syrSumWeight
  split_ifs
  · norm_num
  · norm_num
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem syrCondMeasure_nonneg (n S : ℕ) (Y : ZMod (3 ^ n)) : 0 ≤ syrCondMeasure n S Y :=
  div_nonneg (syrSumWeight_nonneg n S Y) (syrSumProb_nonneg n S)

theorem syrSumProb_pos {n S : ℕ} (hn : 1 ≤ n) (hnS : n ≤ S) : 0 < syrSumProb n S := by
  unfold syrSumProb
  simp only [show n ≠ 0 by omega, show ¬ S < n by omega, ↓reduceIte]
  have hch : 0 < Nat.choose (S - 1) (n - 1) := Nat.choose_pos (by omega)
  have hchR : (0 : ℝ) < ((Nat.choose (S - 1) (n - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hch
  positivity

/-- Pure finite stars-and-bars cardinality via Pascal bijection on the last coordinate:
for any truncation `P ≥ S`, the number of `u : Fin n → Fin P` with `∑ ((u i).val + 1) = S`
equals `Nat.choose (S - 1) (n - 1)` when `1 ≤ n ≤ S`. -/
theorem card_pos_tuples_sum_eq (S : ℕ) :
    ∀ (n P : ℕ), S ≤ P →
      (Finset.univ.filter (fun u : Fin n → Fin P => (∑ i : Fin n, ((u i).val + 1)) = S)).card =
        if n = 0 then (if S = 0 then 1 else 0)
        else if S < n then 0
        else Nat.choose (S - 1) (n - 1) := by
  induction S with
  | zero =>
    intro n P _
    cases n with
    | zero =>
      simp only [↓reduceIte]
      have h : Finset.univ.filter (fun u : Fin 0 → Fin P => (∑ i : Fin 0, ((u i).val + 1)) = 0) =
          Finset.univ := by
        ext u; simp
      rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]
    | succ n' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.zero_lt_succ]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _
      have hge : n' + 1 ≤ ∑ i : Fin (n' + 1), ((u i).val + 1) := by
        calc
          n' + 1 = ∑ _i : Fin (n' + 1), 1 := by simp
          _ ≤ ∑ i : Fin (n' + 1), ((u i).val + 1) := Finset.sum_le_sum (fun _ _ => by omega)
      omega
  | succ S ih =>
    intro n P hSP
    cases n with
    | zero =>
      simp only [↓reduceIte, Nat.succ_ne_zero]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _
      simp
    | succ n' =>
      cases n' with
      | zero =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ (S + 1 < 1) by omega, Nat.add_sub_cancel,
          Nat.choose_zero_right]
        let u₀ : Fin 1 → Fin P := fun _ => ⟨S, by omega⟩
        have hsing :
            Finset.univ.filter (fun u : Fin 1 → Fin P => (∑ i : Fin 1, ((u i).val + 1)) = S + 1) =
              {u₀} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.sum_univ_one]
          constructor
          · intro h
            funext i
            have hi : i = 0 := Fin.eq_zero i
            subst hi
            apply Fin.ext; dsimp only [u₀]; omega
          · rintro rfl; rfl
        rw [hsing, Finset.card_singleton]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        by_cases hlt : S + 1 < m + 2
        · simp only [hlt, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u _ hEq
          have hge : m + 2 ≤ ∑ i : Fin (m + 2), ((u i).val + 1) := by
            calc
              m + 2 = ∑ _i : Fin (m + 2), 1 := by simp
              _ ≤ ∑ i : Fin (m + 2), ((u i).val + 1) := Finset.sum_le_sum (fun _ _ => by omega)
          have hEq' : (∑ i : Fin (m + 2), ((u i).val + 1)) = S + 1 := hEq
          omega
        · simp only [hlt, ↓reduceIte]
          -- Split tuples by whether the last coordinate has `.val = 0` or `.val ≥ 1`
          let A := Finset.univ.filter (fun u : Fin (m + 2) → Fin P =>
              (∑ i : Fin (m + 2), ((u i).val + 1)) = S + 1)
          let A0 := A.filter (fun u => (u (Fin.last (m + 1))).val = 0)
          let A1 := A.filter (fun u => ¬ ((u (Fin.last (m + 1))).val = 0))
          have hpart : A.card = A0.card + A1.card := by
            have h := (Finset.sum_filter_add_sum_filter_not A (fun u => (u (Fin.last (m + 1))).val = 0)
              (fun _ => (1 : ℕ))).symm
            simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h
          have hA0 : A0.card =
              (Finset.univ.filter (fun v : Fin (m + 1) → Fin P =>
                (∑ i : Fin (m + 1), ((v i).val + 1)) = S)).card := by
            refine Finset.card_bij (fun u _ => fun i : Fin (m + 1) => u i.castSucc) ?_ ?_ ?_
            · intro u hu
              have huA := (Finset.mem_filter.mp hu).1
              have hlast := (Finset.mem_filter.mp hu).2
              have hsum := (Finset.mem_filter.mp huA).2
              rw [Fin.sum_univ_castSucc] at hsum
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              dsimp only; omega
            · intro u₁ hu₁ u₂ hu₂ heq
              have hl1 := (Finset.mem_filter.mp hu₁).2
              have hl2 := (Finset.mem_filter.mp hu₂).2
              funext i
              refine Fin.lastCases ?_ ?_ i
              · exact Fin.ext (by omega)
              · intro j; exact congrFun heq j
            · intro v hv
              have hvsum := (Finset.mem_filter.mp hv).2
              let u : Fin (m + 2) → Fin P := Fin.snoc v ⟨0, by omega⟩
              refine ⟨u, ?_, ?_⟩
              · have hu_sum : (∑ i : Fin (m + 2), ((u i).val + 1)) = S + 1 := by
                  rw [Fin.sum_univ_castSucc]
                  have hinit : ∀ j : Fin (m + 1), u j.castSucc = v j := by
                    intro j; dsimp only [u]; simp
                  simp_rw [hinit]
                  have hlast : u (Fin.last (m + 1)) = ⟨0, by omega⟩ := by dsimp only [u]; simp
                  rw [hlast]
                  dsimp only; omega
                have hu_last : (u (Fin.last (m + 1))).val = 0 := by simp [u]
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_sum⟩, hu_last⟩
              · funext j; dsimp only [u]; simp
          have hA1 : A1.card =
              (Finset.univ.filter (fun v : Fin (m + 2) → Fin P =>
                (∑ i : Fin (m + 2), ((v i).val + 1)) = S)).card := by
            refine Finset.card_bij
              (fun u _ => fun i : Fin (m + 2) =>
                if i = Fin.last (m + 1) then ⟨(u i).val - 1, by have := (u i).isLt; omega⟩ else u i)
              ?_ ?_ ?_
            · intro u hu
              have huA := (Finset.mem_filter.mp hu).1
              have hlast := (Finset.mem_filter.mp hu).2
              have hsum := (Finset.mem_filter.mp huA).2
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [Fin.sum_univ_castSucc] at hsum ⊢
              have hcast : ∀ j : Fin (m + 1), j.castSucc ≠ Fin.last (m + 1) :=
                fun j => Fin.castSucc_ne_last j
              have h1 :
                  ∑ j : Fin (m + 1),
                      ((if j.castSucc = Fin.last (m + 1) then
                          (⟨(u j.castSucc).val - 1, by have := (u j.castSucc).isLt; omega⟩ : Fin P)
                        else u j.castSucc).val + 1) =
                    ∑ j : Fin (m + 1), ((u j.castSucc).val + 1) := by
                apply Finset.sum_congr rfl; intro j _
                simp [hcast j]
              rw [h1]
              simp only [↓reduceIte]
              omega
            · intro u₁ hu₁ u₂ hu₂ heq
              have hl1 := (Finset.mem_filter.mp hu₁).2
              have hl2 := (Finset.mem_filter.mp hu₂).2
              funext i
              by_cases hi : i = Fin.last (m + 1)
              · subst hi
                have h0 := congrArg Fin.val (congrFun heq (Fin.last (m + 1)))
                simp only [↓reduceIte] at h0
                exact Fin.ext (by omega)
              · have h0 := congrFun heq i
                simp only [hi, ↓reduceIte] at h0
                exact h0
            · intro v hv
              have hvsum := (Finset.mem_filter.mp hv).2
              have hlast_lt : (v (Fin.last (m + 1))).val + 1 < P := by
                have hle : (v (Fin.last (m + 1))).val + 1 ≤ ∑ i : Fin (m + 2), ((v i).val + 1) :=
                  Finset.single_le_sum (f := fun i : Fin (m + 2) => (v i).val + 1)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
                omega
              let u : Fin (m + 2) → Fin P := fun i =>
                if hi : i = Fin.last (m + 1) then ⟨(v i).val + 1, by rw [hi]; exact hlast_lt⟩ else v i
              refine ⟨u, ?_, ?_⟩
              · have hu_sum : (∑ i : Fin (m + 2), ((u i).val + 1)) = S + 1 := by
                  rw [Fin.sum_univ_castSucc] at hvsum ⊢
                  have h1 : ∑ j : Fin (m + 1), ((u j.castSucc).val + 1) =
                      ∑ j : Fin (m + 1), ((v j.castSucc).val + 1) := by
                    apply Finset.sum_congr rfl; intro j _
                    dsimp only [u]; simp [Fin.castSucc_ne_last j]
                  rw [h1]
                  dsimp only [u]; simp only [↓reduceDIte]; omega
                have hu_last : ¬ ((u (Fin.last (m + 1))).val = 0) := by
                  dsimp only [u]; simp
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_sum⟩, hu_last⟩
              · funext i
                by_cases hi : i = Fin.last (m + 1)
                · subst hi; apply Fin.ext; dsimp only [u]; simp
                · dsimp only [u]; simp [hi]
          have hih0 := ih (m + 1) P (by omega)
          have hih1 := ih (m + 2) P (by omega)
          simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ (S < m + 1) by omega, Nat.add_sub_cancel] at hih0
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hih1
          have hih1' :
              (Finset.univ.filter (fun v : Fin (m + 2) → Fin P =>
                (∑ i : Fin (m + 2), ((v i).val + 1)) = S)).card = Nat.choose (S - 1) (m + 1) := by
            rw [hih1]
            split_ifs with hSlt
            · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
            · rfl
          have hS_pos : 1 ≤ S := by omega
          have hS_eq : S = (S - 1) + 1 := (Nat.sub_add_cancel hS_pos).symm
          change A.card = Nat.choose (S + 1 - 1) (m + 2 - 1)
          rw [hpart, hA0, hA1, hih0, hih1']
          have hsub1 : S + 1 - 1 = (S - 1) + 1 := by omega
          have hsub2 : m + 2 - 1 = m + 1 := by omega
          rw [hsub1, hsub2, Nat.choose_succ_succ]

/-- Truncation-invariance of `syrSumWeight`: for any `1 ≤ n` and `S ≤ P`, summing over
`Fin n → Fin P` with `geomTupleWeight` produces the exact same value as `syrSumWeight n S Y`. -/
theorem syrSumWeight_eq_trunc {n S P : ℕ} (hn : 1 ≤ n) (hSP : S ≤ P) (Y : ZMod (3 ^ n)) :
    syrSumWeight n S Y =
      ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin P =>
          (∑ i : Fin n, ((u i).val + 1)) = S ∧ syrPrefixMod n u = Y),
        geomTupleWeight u := by
  unfold syrSumWeight
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  refine Finset.sum_bij
    (fun (u : Fin n → Fin S) _ => fun i : Fin n => (⟨(u i).val, lt_of_lt_of_le (u i).isLt hSP⟩ : Fin P))
    ?_ ?_ ?_ ?_
  · intro u hu
    have h := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, ?_⟩
    rw [← h.2]
    unfold syrPrefixMod tupleSliceSum
    rfl
  · intro u₁ _ u₂ _ heq
    funext i
    exact Fin.ext (congrArg (Fin.val (n := P)) (congrFun heq i))
  · intro v hv
    have h := (Finset.mem_filter.mp hv).2
    have hlt : ∀ i : Fin n, (v i).val < S := by
      intro i
      have hle : (v i).val + 1 ≤ ∑ j : Fin n, ((v j).val + 1) :=
        Finset.single_le_sum (f := fun j : Fin n => (v j).val + 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    let u : Fin n → Fin S := fun i => ⟨(v i).val, hlt i⟩
    refine ⟨u, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, ?_⟩
      rw [← h.2]
      unfold syrPrefixMod tupleSliceSum
      rfl
    · funext i; exact Fin.ext rfl
  · intro u hu
    have hsum := (Finset.mem_filter.mp hu).2.1
    unfold geomTupleWeight
    dsimp only
    rw [hsum]

/-- Exact total mass of `syrSumWeight n S` over `ZMod (3 ^ n)` equals `syrSumProb n S`. -/
theorem sum_syrSumWeight_eq_syrSumProb (n S : ℕ) :
    ∑ Y : ZMod (3 ^ n), syrSumWeight n S Y = syrSumProb n S := by
  cases n with
  | zero =>
    unfold syrSumWeight syrSumProb
    simp only [↓reduceIte]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, pow_zero, nsmul_eq_mul, Nat.cast_one, one_mul]
  | succ n' =>
    have hn : 1 ≤ n' + 1 := Nat.succ_pos n'
    unfold syrSumWeight
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hfib :
        ∑ Y : ZMod (3 ^ (n' + 1)),
          ∑ _u ∈ Finset.univ.filter (fun u : Fin (n' + 1) → Fin S =>
              (∑ i : Fin (n' + 1), ((u i).val + 1)) = S ∧ syrPrefixMod (n' + 1) u = Y),
            (1 / 2 : ℝ) ^ S =
        ∑ _u ∈ Finset.univ.filter (fun u : Fin (n' + 1) → Fin S =>
            (∑ i : Fin (n' + 1), ((u i).val + 1)) = S),
          (1 / 2 : ℝ) ^ S := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ (n' + 1)))))
        (g := syrPrefixMod (n' + 1)) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro Y _
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfib, Finset.sum_const, nsmul_eq_mul, card_pos_tuples_sum_eq S (n' + 1) S le_rfl]
    unfold syrSumProb
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    split_ifs <;> simp

theorem sum_syrCondMeasure_eq_one {n S : ℕ} (hpos : 0 < syrSumProb n S) :
    ∑ Y : ZMod (3 ^ n), syrCondMeasure n S Y = 1 := by
  unfold syrCondMeasure
  rw [← Finset.sum_div, sum_syrSumWeight_eq_syrSumProb, div_self (ne_of_gt hpos)]

/-- Exact truncation identity for `syrSumProb`: for `1 ≤ n` and `S ≤ P`,
`syrSumProb n S` is the `geomTupleWeight` mass of sum-`S` tuples in `Fin n → Fin P`. -/
theorem syrSumProb_eq_trunc {n S P : ℕ} (hn : 1 ≤ n) (hSP : S ≤ P) :
    syrSumProb n S =
      ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin P => (∑ i : Fin n, ((u i).val + 1)) = S),
        geomTupleWeight u := by
  have hwt :
      ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin P => (∑ i : Fin n, ((u i).val + 1)) = S),
        geomTupleWeight u =
      ((Finset.univ.filter (fun u : Fin n → Fin P => (∑ i : Fin n, ((u i).val + 1)) = S)).card : ℝ) *
        (1 / 2 : ℝ) ^ S := by
    have hcongr :
        ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin P => (∑ i : Fin n, ((u i).val + 1)) = S),
          geomTupleWeight u =
        ∑ _u ∈ Finset.univ.filter (fun u : Fin n → Fin P => (∑ i : Fin n, ((u i).val + 1)) = S),
          (1 / 2 : ℝ) ^ S := by
      apply Finset.sum_congr rfl; intro u hu
      unfold geomTupleWeight
      rw [(Finset.mem_filter.mp hu).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hwt, card_pos_tuples_sum_eq S n P hSP]
  unfold syrSumProb
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  split_ifs <;> simp

/-- Any finite prefix sum of `syrSumProb n S` is at most `1`. -/
theorem sum_syrSumProb_le_one (n L : ℕ) :
    ∑ S ∈ Finset.range L, syrSumProb n S ≤ 1 := by
  cases n with
  | zero =>
    cases L with
    | zero => simp
    | succ L' =>
      rw [Finset.sum_range_succ']
      have h0 : syrSumProb 0 0 = 1 := by simp [syrSumProb]
      have hrest : ∑ k ∈ Finset.range L', syrSumProb 0 (k + 1) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        simp [syrSumProb]
      linarith
  | succ n' =>
    have hn : 1 ≤ n' + 1 := Nat.succ_pos n'
    have hrew :
        ∑ S ∈ Finset.range L, syrSumProb (n' + 1) S =
          ∑ S ∈ Finset.range L,
            ∑ u ∈ Finset.univ.filter (fun u : Fin (n' + 1) → Fin L =>
                (∑ i : Fin (n' + 1), ((u i).val + 1)) = S),
              geomTupleWeight u := by
      apply Finset.sum_congr rfl; intro S hS
      exact syrSumProb_eq_trunc hn (le_of_lt (Finset.mem_range.mp hS))
    rw [hrew, ← Finset.sum_biUnion]
    · calc
        _ ≤ ∑ u : Fin (n' + 1) → Fin L, geomTupleWeight u :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun u _ _ => geomTupleWeight_nonneg u)
        _ = (1 - (1 / 2 : ℝ) ^ L) ^ (n' + 1) := sum_geomTupleWeight (n' + 1) L
        _ ≤ 1 := pow_le_one₀
              (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := L)])
              (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L by positivity])
    · intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)

theorem syrSumProb_le_one (n S : ℕ) : syrSumProb n S ≤ 1 := by
  have h := sum_syrSumProb_le_one n (S + 1)
  have hsingle : syrSumProb n S ≤ ∑ S' ∈ Finset.range (S + 1), syrSumProb n S' :=
    Finset.single_le_sum (f := syrSumProb n) (fun S' _ => syrSumProb_nonneg n S')
      (Finset.mem_range.mpr (Nat.lt_succ_self S))
  linarith

/-- **Lemma 2.2(2) (Universal Peak Upper Bound)**: for all `n ≥ 1` and all `S`,
`syrSumProb n S ≤ 1 / √n`. Zero Stirling — proved directly from `TaoProp117.binomProb`. -/
theorem syrSumProb_le_inv_sqrt {n : ℕ} (hn : 1 ≤ n) (S : ℕ) :
    syrSumProb n S ≤ 1 / Real.sqrt (n : ℝ) := by
  by_cases hSn : S < n
  · unfold syrSumProb
    simp only [show n ≠ 0 by omega, hSn, ↓reduceIte]
    positivity
  · push Not at hSn
    have hch_max : ∀ t k : ℕ, Nat.choose (2 * t) k ≤ Nat.choose (2 * t) t := by
      intro t k
      have hb := binomProb_le_central t k
      unfold binomProb at hb
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ t := by positivity
      have hR : ((Nat.choose (2 * t) k : ℕ) : ℝ) ≤ ((Nat.choose (2 * t) t : ℕ) : ℝ) := by
        exact (div_le_div_iff_of_pos_right h4pos).mp hb
      exact_mod_cast hR
    set N := S - 1
    have hS_eq : S = N + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ S)).symm
    have hp_eq : syrSumProb n S = (1 / 2 : ℝ) * (((Nat.choose N (n - 1) : ℕ) : ℝ) / (2 : ℝ) ^ N) := by
      unfold syrSumProb
      simp only [show n ≠ 0 by omega, show ¬ S < n by omega, ↓reduceIte]
      have hpow : (1 / 2 : ℝ) ^ S = (1 / 2 : ℝ) * ((2 : ℝ) ^ N)⁻¹ := by
        rw [hS_eq, pow_succ, one_div_pow]; ring
      rw [hpow]; ring
    set t := N / 2
    have hbound_t : syrSumProb n S ≤ (1 / 2 : ℝ) * binomProb t t := by
      rw [hp_eq]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rcases Nat.even_or_odd N with ⟨t', ht'⟩ | ⟨t', ht'⟩
      · have htt : t' = t := by omega
        subst htt
        have hN : N = 2 * t := by omega
        rw [hN]
        have h4 : (2 : ℝ) ^ (2 * t) = (4 : ℝ) ^ t := by rw [pow_mul]; norm_num
        rw [h4]
        exact binomProb_le_central t (n - 1)
      · have htt : t' = t := by omega
        subst htt
        have hN : N = 2 * t + 1 := by omega
        rw [hN]
        have hch_odd : Nat.choose (2 * t + 1) (n - 1) ≤ 2 * Nat.choose (2 * t) t := by
          cases hnm : n - 1 with
          | zero =>
            rw [Nat.choose_zero_right]
            have h1 : 1 ≤ Nat.choose (2 * t) t := Nat.choose_pos (by omega)
            omega
          | succ k =>
            rw [Nat.choose_succ_succ]
            have h1 := hch_max t k
            have h2 := hch_max t (k + 1)
            linarith
        have h4 : (2 : ℝ) ^ (2 * t + 1) = 2 * (4 : ℝ) ^ t := by
          rw [pow_succ, pow_mul]; norm_num; ring
        rw [h4]
        unfold binomProb
        have hR : ((Nat.choose (2 * t + 1) (n - 1) : ℕ) : ℝ) ≤ 2 * ((Nat.choose (2 * t) t : ℕ) : ℝ) := by
          exact_mod_cast hch_odd
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ t := by positivity
        rw [div_le_div_iff₀ (by positivity) h4pos]
        nlinarith
    have hsq : ((1 / 2 : ℝ) * binomProb t t) ^ 2 ≤ (1 / Real.sqrt (n : ℝ)) ^ 2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hcsq := binomProb_central_sq_le t
      have h12t : (n : ℝ) ≤ 4 * (3 * (t : ℝ) + 1) := by
        have hnat : n ≤ 12 * t + 4 := by omega
        have hR : (n : ℝ) ≤ ((12 * t + 4 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR; linarith
      calc
        ((1 / 2 : ℝ) * binomProb t t) ^ 2
            = (1 / 4 : ℝ) * (binomProb t t) ^ 2 := by ring
        _ ≤ (1 / 4 : ℝ) * (1 / (3 * (t : ℝ) + 1)) := by nlinarith
        _ = 1 / (4 * (3 * (t : ℝ) + 1)) := by
              have hne : (3 * (t : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hne]
        _ ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos h12t
        _ = (1 / Real.sqrt (n : ℝ)) ^ 2 := by rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hn_pos)]
    have hnn1 : 0 ≤ syrSumProb n S := syrSumProb_nonneg n S
    have hnn2 : 0 ≤ (1 / 2 : ℝ) * binomProb t t := mul_nonneg (by norm_num) (binomProb_nonneg t t)
    have hnn3 : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
    have h2 : (1 / 2 : ℝ) * binomProb t t ≤ 1 / Real.sqrt (n : ℝ) := by nlinarith
    exact le_trans hbound_t h2

private theorem binomProb_central_sq_ge {n : ℕ} (hn : 1 ≤ n) :
    1 / (4 * (n : ℝ)) ≤ (binomProb n n) ^ 2 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      unfold binomProb
      norm_num
    | succ m =>
      have hm : 1 ≤ m + 1 := Nat.succ_pos m
      have hih := ih hm
      rw [binomProb_central_step, mul_pow]
      have hstep :
          1 / (4 * ((m + 2 : ℕ) : ℝ)) ≤
            ((2 * ((m + 1 : ℕ) : ℝ) + 1) / (2 * ((m + 1 : ℕ) : ℝ) + 2)) ^ 2 *
              (1 / (4 * ((m + 1 : ℕ) : ℝ))) := by
        push_cast
        rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      exact le_trans hstep (mul_le_mul_of_nonneg_left hih (by positivity))

private theorem syrSumProb_two_mul {n : ℕ} (hn : 1 ≤ n) :
    syrSumProb n (2 * n) = (1 / 2 : ℝ) * binomProb n n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  unfold syrSumProb binomProb
  simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ (2 * (k + 1) < k + 1) by omega]
  have h2k : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hk1 : k + 1 - 1 = k := by omega
  rw [h2k, hk1]
  have hch : Nat.choose (2 * (k + 1)) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
    have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [heq, Nat.choose_succ_succ]
    have hsym := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at hsym
    rw [← hsym]; ring
  rw [hch]
  have h4 : (1 / 2 : ℝ) ^ (2 * (k + 1)) = ((4 : ℝ) ^ (k + 1))⁻¹ := by
    rw [pow_mul, show ((1 / 2 : ℝ) ^ 2) = (4 : ℝ)⁻¹ by norm_num, inv_pow]
  rw [h4]
  push_cast
  ring

private theorem syrSumProb_two_mul_ge {n : ℕ} (hn : 1 ≤ n) :
    1 / (4 * Real.sqrt (n : ℝ)) ≤ syrSumProb n (2 * n) := by
  rw [syrSumProb_two_mul hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : (1 / (4 * Real.sqrt (n : ℝ))) ^ 2 ≤ ((1 / 2 : ℝ) * binomProb n n) ^ 2 := by
    rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
    have hb := binomProb_central_sq_ge hn
    calc
      1 / (4 ^ 2 * (n : ℝ)) = (1 / 4 : ℝ) * (1 / (4 * (n : ℝ))) := by ring
      _ ≤ (1 / 4 : ℝ) * (binomProb n n) ^ 2 := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = (1 / 2 : ℝ) ^ 2 * (binomProb n n) ^ 2 := by ring
  have hnn1 : 0 ≤ 1 / (4 * Real.sqrt (n : ℝ)) := by positivity
  have hnn2 : 0 ≤ (1 / 2 : ℝ) * binomProb n n := mul_nonneg (by norm_num) (binomProb_nonneg n n)
  nlinarith

private theorem syrSumProb_step_ratio {n S : ℕ} (hn : 1 ≤ n) (hnS : n ≤ S) :
    syrSumProb n (S + 1) =
      ((S : ℝ) / (2 * ((S - n + 1 : ℕ) : ℝ))) * syrSumProb n S := by
  unfold syrSumProb
  simp only [show n ≠ 0 by omega, show ¬ (S + 1 < n) by omega, show ¬ (S < n) by omega, ↓reduceIte]
  have hnat : Nat.choose S (n - 1) * (S - n + 1) = S * Nat.choose (S - 1) (n - 1) := by
    set m := S - 1
    set r := S - n
    have hm1 : m + 1 = S := Nat.sub_add_cancel (by omega)
    have hmr : m - r = n - 1 := by omega
    have hr1 : r + 1 = S - n + 1 := by omega
    have hch1 : Nat.choose (m + 1) (m - r) = Nat.choose (m + 1) (r + 1) := by
      have hs := Nat.choose_symm (n := m + 1) (k := r + 1) (by omega)
      have hsub : m + 1 - (r + 1) = m - r := by omega
      rwa [hsub] at hs
    have hch2 : Nat.choose m (m - r) = Nat.choose m r := by
      have hs := Nat.choose_symm (n := m) (k := r) (by omega)
      exact hs
    have hmul := Nat.add_one_mul_choose_eq m r
    rw [← hm1, ← hmr, ← hr1, hch1, hch2]
    linarith [Nat.add_sub_cancel m 1]
  have hcast : ((Nat.choose S (n - 1) : ℕ) : ℝ) * ((S - n + 1 : ℕ) : ℝ) =
      (S : ℝ) * ((Nat.choose (S - 1) (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hsub : S + 1 - 1 = S := by omega
  rw [hsub, pow_succ]
  have hne : ((S - n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]
  nlinarith

private theorem exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have hpoly : 1 + 2 * u + 2 * u ^ 2 ≤ Real.exp (2 * u) := by
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * u) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hmul : 1 ≤ (1 + 2 * u + 2 * u ^ 2) * (1 - u) := by
    have hcube : 0 ≤ u * (1 - 2 * u ^ 2) := mul_nonneg hu0 (by nlinarith)
    nlinarith
  have hexp_mul : 1 ≤ Real.exp (2 * u) * (1 - u) :=
    le_trans hmul (mul_le_mul_of_nonneg_right hpoly (by linarith))
  have hpos : 0 < Real.exp (2 * u) := Real.exp_pos _
  rw [show -2 * u = -(2 * u) by ring, Real.exp_neg]
  calc
    (Real.exp (2 * u))⁻¹ = (Real.exp (2 * u))⁻¹ * 1 := (mul_one _).symm
    _ ≤ (Real.exp (2 * u))⁻¹ * (Real.exp (2 * u) * (1 - u)) :=
          mul_le_mul_of_nonneg_left hexp_mul (le_of_lt (inv_pos.mpr hpos))
    _ = 1 - u := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]

/-- **Lemma 2.2(3) (Central-Window Lower Bound — Zero Stirling)**:
for `C ≥ 0`, `4 * (C + 2)^2 + 1 ≤ n`, and `|S - 2 n| ≤ C √n`,
`exp(-2 C² - 1) / (4 √n) ≤ syrSumProb n S`. -/
theorem syrSumProb_ge_of_window {C : ℝ} (hC : 0 ≤ C) {n S : ℕ}
    (hn_big : 4 * (C + 2) ^ 2 + 1 ≤ (n : ℝ))
    (hwin : |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)) :
    Real.exp (-2 * C ^ 2 - 1) / (4 * Real.sqrt (n : ℝ)) ≤ syrSumProb n S := by
  have hn17 : 17 ≤ n := by
    have hR : (17 : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast hR
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqrt_ge : 2 * (C + 2) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * (C + 2))]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hCsqrt_lt : C * Real.sqrt (n : ℝ) + 2 < (n : ℝ) / 2 := by
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    nlinarith
  have h2n_ge : 1 / (4 * Real.sqrt (n : ℝ)) ≤ syrSumProb n (2 * n) := syrSumProb_two_mul_ge hn1
  have hratio : Real.exp (-2 * C ^ 2 - 1) * syrSumProb n (2 * n) ≤ syrSumProb n S := by
    by_cases hge : 2 * n ≤ S
    · set Δ := S - 2 * n
      have hS_eq : S = 2 * n + Δ := (Nat.add_sub_of_le hge).symm
      have hΔ_le : (Δ : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
        have hhi := (abs_le.mp hwin).2
        have hcast : (S : ℝ) = 2 * (n : ℝ) + (Δ : ℝ) := by exact_mod_cast hS_eq
        linarith
      have hΔ_lt : (Δ : ℝ) + 2 < (n : ℝ) / 2 := by linarith
      have hind : ∀ d : ℕ, d ≤ Δ →
          Real.exp (-((d : ℝ) * ((d : ℝ) + 3)) / (2 * (n : ℝ))) * syrSumProb n (2 * n) ≤
            syrSumProb n (2 * n + d) := by
        intro d
        induction d with
        | zero =>
          intro _
          simp
        | succ d ih =>
          intro hd
          have hd_le : d ≤ Δ := by omega
          have hih := ih hd_le
          have hstep := syrSumProb_step_ratio hn1 (by omega : n ≤ 2 * n + d)
          have hsub_eq : 2 * n + d - n + 1 = n + d + 1 := by omega
          rw [show 2 * n + (d + 1) = (2 * n + d) + 1 by omega, hstep, hsub_eq]
          have hu_le : ((d : ℝ) + 2) / (2 * (n : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hdR : (d : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hd_le
            linarith
          have hrat_ge : Real.exp (-2 * (((d : ℝ) + 2) / (2 * (n : ℝ)))) ≤
              ((2 * n + d : ℕ) : ℝ) / (2 * ((n + d + 1 : ℕ) : ℝ)) := by
            refine le_trans (exp_neg_two_mul_le_one_sub (by positivity) hu_le) ?_
            push_cast
            have h1 : 1 - ((d : ℝ) + 2) / (2 * (n : ℝ)) ≤
                1 - ((d : ℝ) + 2) / (2 * ((n : ℝ) + (d : ℝ) + 1)) := by
              have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ (d : ℝ) + 2)
                (by positivity : 0 < 2 * (n : ℝ))
                (by linarith [Nat.cast_nonneg (α := ℝ) d] : 2 * (n : ℝ) ≤ 2 * ((n : ℝ) + (d : ℝ) + 1))
              linarith
            have heq : 1 - ((d : ℝ) + 2) / (2 * ((n : ℝ) + (d : ℝ) + 1)) =
                (2 * (n : ℝ) + (d : ℝ)) / (2 * ((n : ℝ) + (d : ℝ) + 1)) := by
              field_simp [show (n : ℝ) + (d : ℝ) + 1 ≠ 0 by positivity]
              ring
            linarith
          have hexp_eq :
              Real.exp (-(((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + 3)) / (2 * (n : ℝ))) =
                Real.exp (-2 * (((d : ℝ) + 2) / (2 * (n : ℝ)))) *
                  Real.exp (-((d : ℝ) * ((d : ℝ) + 3)) / (2 * (n : ℝ))) := by
            rw [← Real.exp_add]
            congr 1; push_cast
            field_simp [ne_of_gt hn_pos]; ring
          rw [hexp_eq, mul_assoc]
          exact mul_le_mul hrat_ge hih
            (mul_nonneg (le_of_lt (Real.exp_pos _)) (syrSumProb_nonneg _ _)) (by positivity)
      have hfin := hind Δ le_rfl
      rw [← hS_eq] at hfin
      refine le_trans ?_ hfin
      apply mul_le_mul_of_nonneg_right _ (syrSumProb_nonneg _ _)
      apply Real.exp_le_exp.mpr
      have hΔsq : (Δ : ℝ) ^ 2 ≤ C ^ 2 * (n : ℝ) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg Δ) hΔ_le 2
        rwa [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)] at h1
      have h3Δ : 3 * (Δ : ℝ) ≤ 2 * (n : ℝ) := by linarith
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    · push Not at hge
      set d := 2 * n - S
      have hS_eq : S = 2 * n - d := by omega
      have hd_le : (d : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
        have hlo := (abs_le.mp hwin).1
        have hcast : (2 * (n : ℝ)) - (S : ℝ) = (d : ℝ) := by
          have : S + d = 2 * n := by omega
          have hR : (S : ℝ) + (d : ℝ) = 2 * (n : ℝ) := by exact_mod_cast this
          linarith
        linarith
      have hd_lt : (d : ℝ) + 2 < (n : ℝ) / 2 := by linarith
      have hd_lt_n : d < n := by
        have : (d : ℝ) < (n : ℝ) := by linarith
        exact_mod_cast this
      have hind : ∀ r : ℕ, r ≤ d →
          Real.exp (-((r : ℝ) * ((r : ℝ) + 1)) / (n : ℝ)) * syrSumProb n (2 * n) ≤
            syrSumProb n (2 * n - r) := by
        intro r
        induction r with
        | zero =>
          intro _; simp
        | succ r ih =>
          intro hr
          have hr_le : r ≤ d := by omega
          have hih := ih hr_le
          have hstep := syrSumProb_step_ratio hn1 (by omega : n ≤ 2 * n - (r + 1))
          have hadd1 : 2 * n - (r + 1) + 1 = 2 * n - r := by omega
          have hsub_eq : 2 * n - (r + 1) - n + 1 = n - r := by omega
          rw [hadd1, hsub_eq] at hstep
          have hnum_pos : (0 : ℝ) < ((2 * n - (r + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hden_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hinv : syrSumProb n (2 * n - (r + 1)) =
              ((2 * ((n - r : ℕ) : ℝ)) / ((2 * n - (r + 1) : ℕ) : ℝ)) * syrSumProb n (2 * n - r) := by
            rw [hstep]
            field_simp [ne_of_gt hnum_pos, ne_of_gt hden_pos]
          rw [hinv]
          have hu_le : ((r : ℝ) + 1) / (n : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hn_pos (by norm_num)]
            have hrR : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr_le
            linarith
          have hrat_ge : Real.exp (-2 * (((r : ℝ) + 1) / (n : ℝ))) ≤
              (2 * ((n - r : ℕ) : ℝ)) / ((2 * n - (r + 1) : ℕ) : ℝ) := by
            refine le_trans (exp_neg_two_mul_le_one_sub (by positivity) hu_le) ?_
            have hcast1 : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
            have hcast2 : ((2 * n - (r + 1) : ℕ) : ℝ) = 2 * (n : ℝ) - ((r : ℝ) + 1) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [hcast1, hcast2, le_div_iff₀ (by linarith [hcast2])]
            rw [sub_mul, one_mul, div_mul_eq_mul_div]
            have hgoal : ((r : ℝ) + 1) * (2 * (n : ℝ) - ((r : ℝ) + 1)) / (n : ℝ) ≥
                (r : ℝ) - 1 := by
              rw [ge_iff_le, le_div_iff₀ hn_pos]
              have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
              have hr_half : (r : ℝ) + 1 ≤ (n : ℝ) / 2 := by
                have hrR : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr_le
                linarith
              nlinarith
            linarith
          have hexp_eq :
              Real.exp (-(((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1)) / (n : ℝ)) =
                Real.exp (-2 * (((r : ℝ) + 1) / (n : ℝ))) *
                  Real.exp (-((r : ℝ) * ((r : ℝ) + 1)) / (n : ℝ)) := by
            rw [← Real.exp_add]
            congr 1; push_cast
            field_simp [ne_of_gt hn_pos]; ring
          rw [hexp_eq, mul_assoc]
          exact mul_le_mul hrat_ge hih
            (mul_nonneg (le_of_lt (Real.exp_pos _)) (syrSumProb_nonneg _ _)) (by positivity)
      have hfin := hind d le_rfl
      rw [← hS_eq] at hfin
      refine le_trans ?_ hfin
      apply mul_le_mul_of_nonneg_right _ (syrSumProb_nonneg _ _)
      apply Real.exp_le_exp.mpr
      have hdsq : (d : ℝ) ^ 2 ≤ C ^ 2 * (n : ℝ) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le 2
        rwa [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)] at h1
      rw [le_div_iff₀ hn_pos]
      nlinarith
  calc
    Real.exp (-2 * C ^ 2 - 1) / (4 * Real.sqrt (n : ℝ))
        = Real.exp (-2 * C ^ 2 - 1) * (1 / (4 * Real.sqrt (n : ℝ))) := by ring
    _ ≤ Real.exp (-2 * C ^ 2 - 1) * syrSumProb n (2 * n) :=
          mul_le_mul_of_nonneg_left h2n_ge (by positivity)
    _ ≤ syrSumProb n S := hratio

/-- **Lemma 2.2(4) (Pure-Rational Upper Tail)**: for all `k ≥ 1` and `L : ℕ`,
`∑ S ∈ Icc (4 * k) L, syrSumProb k S ≤ (16 / 27)^k`. -/
theorem syrSumProb_tail_four_mul {k : ℕ} (hk : 1 ≤ k) (L : ℕ) :
    ∑ S ∈ Finset.Icc (4 * k) L, syrSumProb k S ≤ (16 / 27 : ℝ) ^ k := by
  let P := L + 1
  have hrew :
      ∑ S ∈ Finset.Icc (4 * k) L, syrSumProb k S =
        ∑ S ∈ Finset.Icc (4 * k) L,
          ∑ u ∈ Finset.univ.filter (fun u : Fin k → Fin P => (∑ i : Fin k, ((u i).val + 1)) = S),
            geomTupleWeight u := by
    apply Finset.sum_congr rfl; intro S hS
    exact syrSumProb_eq_trunc hk (by have := (Finset.mem_Icc.mp hS).2; dsimp only [P]; omega)
  rw [hrew, ← Finset.sum_biUnion]
  · have hsub :
        (Finset.Icc (4 * k) L).biUnion
          (fun S => Finset.univ.filter (fun u : Fin k → Fin P => (∑ i : Fin k, ((u i).val + 1)) = S)) ⊆
        Finset.univ.filter (fun u : Fin k → Fin P => 4 * k ≤ ∑ i : Fin k, ((u i).val + 1)) := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨S, hS, huS⟩
      have hge := (Finset.mem_Icc.mp hS).1
      have heq := (Finset.mem_filter.mp huS).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    calc
      _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin k → Fin P => 4 * k ≤ ∑ i : Fin k, ((u i).val + 1)),
            geomTupleWeight u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => geomTupleWeight_nonneg u)
      _ ≤ (2 / 3 : ℝ) ^ (4 * k) * (3 : ℝ) ^ k := geomTrunc_upper_three_halves k P (4 * k)
      _ = (16 / 27 : ℝ) ^ k := by rw [pow_mul, ← mul_pow]; norm_num
  · intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)

/-- **Lemma 2.2(5) (Two-Sided Chernoff Tail for `syrSumProb`)**:
for all `n ≥ 1`, `lam ≥ 0`, and any upper cutoff `M` with `2 * n + lam < M`,
`1 - ∑_{|S - 2 n| ≤ lam} syrSumProb n S ≤ 2 * (exp(-lam² / (12 n)) + exp(-lam / 6))`. -/
theorem syrSumProb_two_sided_chernoff {n M : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam)
    (hM : 2 * (n : ℝ) + lam < (M : ℝ)) :
    1 - ∑ S ∈ (Finset.range M).filter (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam), syrSumProb n S ≤
      2 * (Real.exp (-(lam ^ 2 / (12 * (n : ℝ)))) + Real.exp (-(lam / 6))) := by
  have hP_bound : ∀ P : ℕ, M ≤ P →
      1 - ∑ S ∈ (Finset.range M).filter (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam), syrSumProb n S ≤
        2 * (Real.exp (-(lam ^ 2 / (12 * (n : ℝ)))) + Real.exp (-(lam / 6))) +
          (n : ℝ) * (1 / 2 : ℝ) ^ P := by
    intro P hMP
    have hsum_eq :
        ∑ S ∈ (Finset.range M).filter (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam), syrSumProb n S =
          ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin P =>
              |((∑ i : Fin n, ((u i).val + 1) : ℕ) : ℝ) - 2 * (n : ℝ)| ≤ lam),
            geomTupleWeight u := by
      have h1 :
          ∑ S ∈ (Finset.range M).filter (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam), syrSumProb n S =
            ∑ S ∈ (Finset.range M).filter (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam),
              ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin P =>
                  (∑ i : Fin n, ((u i).val + 1)) = S),
                geomTupleWeight u := by
        apply Finset.sum_congr rfl; intro S hS
        have hlt : S < M := Finset.mem_range.mp (Finset.mem_filter.mp hS).1
        exact syrSumProb_eq_trunc hn (by omega)
      rw [h1, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨S, ⟨_, hS⟩, hu⟩; rwa [hu]
        · intro hu
          refine ⟨∑ i : Fin n, ((u i).val + 1), ⟨?_, hu⟩, rfl⟩
          have hhi := (abs_le.mp hu).2
          have hltR : ((∑ i : Fin n, ((u i).val + 1) : ℕ) : ℝ) < (M : ℝ) := by linarith
          exact_mod_cast hltR
      · intro S₁ _ S₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
    rw [hsum_eq]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Fin P))
      (fun u => |((∑ i : Fin n, ((u i).val + 1) : ℕ) : ℝ) - 2 * (n : ℝ)| ≤ lam) geomTupleWeight
    rw [sum_geomTupleWeight n P] at hsplit
    have hcompl :
        ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin P =>
            ¬ |((∑ i : Fin n, ((u i).val + 1) : ℕ) : ℝ) - 2 * (n : ℝ)| ≤ lam),
          geomTupleWeight u ≤
        2 * (Real.exp (-(lam ^ 2 / (12 * (n : ℝ)))) + Real.exp (-(lam / 6))) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => geomTupleWeight_nonneg u))
        (geomTrunc_two_sided_chernoff hn P hlam)
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu ⊢
      exact le_of_lt hu
    have hbern : 1 - (n : ℝ) * (1 / 2 : ℝ) ^ P ≤ (1 - (1 / 2 : ℝ) ^ P) ^ n := by
      have hge : (-2 : ℝ) ≤ -((1 / 2 : ℝ) ^ P) := by
        have hle1 : (1 / 2 : ℝ) ^ P ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hb := one_add_mul_le_pow hge n
      simpa [sub_eq_add_neg, mul_neg] using hb
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt ((n : ℝ) / ε)
  let P := max M K
  have h1 := hP_bound P (le_max_left M K)
  have htail : (n : ℝ) * (1 / 2 : ℝ) ^ P ≤ ε := by
    have hKP : (K : ℝ) ≤ (2 : ℝ) ^ P := by
      have hnat : K ≤ 2 ^ P := le_trans (le_max_right M K) (le_of_lt Nat.lt_two_pow_self)
      exact_mod_cast hnat
    have hdiv : (n : ℝ) / ε < (2 : ℝ) ^ P := lt_of_lt_of_le hK hKP
    have hmul : (n : ℝ) < (2 : ℝ) ^ P * ε := (div_lt_iff₀ hε).mp hdiv
    rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

end BasicBinomial

/-!
## 2. Pure Finite Discrete Fourier Inversion (`norm_dft3_syrSumWeight_le`)
-/

section DiscreteFourierInversion

open scoped Classical

/-- Exact finite roots-of-unity orthogonality on `Fin K`:
for `a, b < K`, `K⁻¹ * ∑_{j < K} exp(2πi (a - b) j / K) = δ_{a, b}`. -/
private theorem roots_of_unity_orthog {K a b : ℕ} (ha : a < K) (hb : b < K) :
    ((K : ℂ))⁻¹ *
        ∑ j : Fin K,
          Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (j.val : ℂ) / (K : ℂ)) =
      if a = b then 1 else 0 := by
  have hKpos : 0 < K := by omega
  have hKne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hKne
  · simp only [hab, ↓reduceIte]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (K : ℂ))
    have hterm : ∀ j : Fin K,
        Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (j.val : ℂ) / (K : ℂ)) =
          ζ ^ j.val := by
      intro j
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    simp_rw [hterm]
    have hsum_range : ∑ j : Fin K, ζ ^ j.val = ∑ j ∈ Finset.range K, ζ ^ j :=
      Fin.sum_univ_eq_sum_range (fun j => ζ ^ j) K
    rw [hsum_range]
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
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
      have hmul : (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) = (m : ℂ) * (K : ℂ) := by
        have h1' : (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (K : ℂ) = (m : ℂ) := by
          apply mul_left_cancel₀ h2pi_ne
          have hl : 2 * (Real.pi : ℂ) * Complex.I * ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (K : ℂ)) =
              2 * (Real.pi : ℂ) * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (K : ℂ) := by ring
          rw [hl, hm]; ring
        exact (div_eq_iff hKne).mp h1'
      have hint : (a : ℤ) - (b : ℤ) = m * (K : ℤ) := by
        exact_mod_cast hmul
      have hab_ne : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
      have hlt_K : |(a : ℤ) - (b : ℤ)| < (K : ℤ) := by
        rw [abs_lt]; omega
      have hm_ne : m ≠ 0 := by
        intro hm0; rw [hm0, zero_mul] at hint; exact hab_ne hint
      have hge_K : (K : ℤ) ≤ |m * (K : ℤ)| := by
        rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (K : ℤ))]
        have hm1 : 1 ≤ |m| := Int.one_le_abs hm_ne
        nlinarith
      rw [← hint] at hge_K
      omega
    have hgeom := geom_sum_mul ζ K
    have h0 : (∑ j ∈ Finset.range K, ζ ^ j) * (ζ - 1) = 0 := by
      rw [hgeom, hζ_pow, sub_self]
    have hsum0 : ∑ j ∈ Finset.range K, ζ ^ j = 0 :=
      (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hζ_ne1)
    rw [hsum0, mul_zero]

/-- **Lemma 2.3 (Pure Finite Discrete Fourier Inversion)**:
for `d ≥ 1`, `S' : ℕ`, `η : ZMod (3 ^ d)`, and `B ≥ 0`, if `‖syrCharTheta d θ η‖ ≤ B` for all
`θ : ℝ`, then `‖dft3 d (syrSumWeight d S') η‖ ≤ 2 * B`. Zero integrals, zero `tsum`. -/
theorem norm_dft3_syrSumWeight_le {d : ℕ} (hd : 1 ≤ d) (S' : ℕ) (η : ZMod (3 ^ d))
    {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ θ : ℝ, ‖syrCharTheta d θ η‖ ≤ B) :
    ‖dft3 d (fun Y => (syrSumWeight d S' Y : ℂ)) η‖ ≤ 2 * B := by
  by_cases hlt : S' < d
  · have hzero : ∀ Y : ZMod (3 ^ d), syrSumWeight d S' Y = 0 := by
      intro Y
      unfold syrSumWeight
      simp only [show d ≠ 0 by omega, ↓reduceIte]
      apply Finset.sum_eq_zero; intro u hu
      have hsum := (Finset.mem_filter.mp hu).2.1
      have hge : d ≤ ∑ i : Fin d, ((u i).val + 1) := by
        calc
          d = ∑ _i : Fin d, 1 := by simp
          _ ≤ ∑ i : Fin d, ((u i).val + 1) := Finset.sum_le_sum (fun _ _ => by omega)
      omega
    have hdft0 : dft3 d (fun Y => (syrSumWeight d S' Y : ℂ)) η = 0 := by
      unfold dft3
      apply Finset.sum_eq_zero; intro Y _
      dsimp only
      rw [hzero Y, Complex.ofReal_zero, zero_mul]
    rw [hdft0, norm_zero]
    linarith
  · push Not at hlt
    let Q := S'
    have hQ : 1 ≤ Q := by omega
    let P := syrPeriod d
    have hP_ge2 : 2 ≤ P := by
      dsimp only [P]; unfold syrPeriod
      have : 1 ≤ 3 ^ (d - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    let M := Q * P
    have hS'_le_M : S' ≤ M := by
      dsimp only [M, Q]
      exact Nat.le_mul_of_pos_right S' (by omega)
    have h2d_le_M : 2 * d ≤ M := by
      dsimp only [M, Q]; nlinarith
    let K := d * M + 1
    have hK_pos : 0 < K := by dsimp only [K]; omega
    have hS'_lt_K : S' < K := by
      dsimp only [K]; nlinarith
    -- Rewrite `dft3 d (syrSumWeight d S') η` as a sum over `v : Fin d → Fin M`
    have hdft_eq :
        dft3 d (fun Y => (syrSumWeight d S' Y : ℂ)) η =
          ∑ v ∈ Finset.univ.filter (fun v : Fin d → Fin M => (∑ i : Fin d, ((v i).val + 1)) = S'),
            (geomTupleWeight v : ℂ) * e3 d (η * syrPrefixMod d v) := by
      unfold dft3
      have hpush : ∀ Y : ZMod (3 ^ d),
          (syrSumWeight d S' Y : ℂ) * e3 d (η * Y) =
            ∑ v ∈ Finset.univ.filter (fun v : Fin d → Fin M =>
                (∑ i : Fin d, ((v i).val + 1)) = S' ∧ syrPrefixMod d v = Y),
              (geomTupleWeight v : ℂ) * e3 d (η * syrPrefixMod d v) := by
        intro Y
        rw [syrSumWeight_eq_trunc hd hS'_le_M Y, Complex.ofReal_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro v hv
        rw [(Finset.mem_filter.mp hv).2.2]
      simp_rw [hpush]
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ d))))
        (g := syrPrefixMod d) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro Y _
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    -- Exact finite Fourier inversion identity on `Fin K`
    have hinv_id :
        dft3 d (fun Y => (syrSumWeight d S' Y : ℂ)) η =
          ((K : ℂ))⁻¹ *
            ∑ j : Fin K,
              Complex.exp (-2 * Real.pi * Complex.I * (S' : ℂ) * (j.val : ℂ) / (K : ℂ)) *
                (1 - (tiltZ ((j.val : ℝ) / (K : ℝ)) / 2) ^ M) ^ d *
                syrCharTheta d ((j.val : ℝ) / (K : ℝ)) η := by
      rw [hdft_eq, Finset.sum_filter]
      have hv_lt : ∀ v : Fin d → Fin M, (∑ i : Fin d, ((v i).val + 1)) < K := by
        intro v
        have hle : ∑ i : Fin d, ((v i).val + 1) ≤ d * M := by
          calc
            ∑ i : Fin d, ((v i).val + 1) ≤ ∑ _i : Fin d, M :=
              Finset.sum_le_sum (fun i _ => (v i).isLt)
            _ = d * M := by simp
        dsimp only [K]; omega
      have horth : ∀ v : Fin d → Fin M,
          (if (∑ i : Fin d, ((v i).val + 1)) = S' then
              (geomTupleWeight v : ℂ) * e3 d (η * syrPrefixMod d v)
            else 0) =
          ((K : ℂ))⁻¹ *
            ∑ j : Fin K,
              Complex.exp (-2 * Real.pi * Complex.I * (S' : ℂ) * (j.val : ℂ) / (K : ℂ)) *
                ((tiltZ ((j.val : ℝ) / (K : ℝ)) / 2) ^ (∑ i : Fin d, ((v i).val + 1)) *
                  e3 d (η * syrPrefixMod d v)) := by
        intro v
        have ho := roots_of_unity_orthog (hv_lt v) hS'_lt_K
        have hite :
            (if (∑ i : Fin d, ((v i).val + 1)) = S' then
                (geomTupleWeight v : ℂ) * e3 d (η * syrPrefixMod d v)
              else 0) =
            (if (∑ i : Fin d, ((v i).val + 1)) = S' then (1 : ℂ) else 0) *
              ((geomTupleWeight v : ℂ) * e3 d (η * syrPrefixMod d v)) := by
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
      rw [← Finset.mul_sum, syrCharTheta_period_scale hd hQ ((j.val : ℝ) / (K : ℝ)) η]
      ring
    -- Bound `(1 + (1/2)^M)^d ≤ exp(1/2) ≤ 2`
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
        calc
          (1 + 1 / (2 * (d : ℝ))) ^ d ≤ (Real.exp (1 / (2 * (d : ℝ)))) ^ d :=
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
    -- Apply finite triangle inequality over `Fin K`
    rw [hinv_id, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le :
        ‖∑ j : Fin K,
            Complex.exp (-2 * Real.pi * Complex.I * (S' : ℂ) * (j.val : ℂ) / (K : ℂ)) *
              (1 - (tiltZ ((j.val : ℝ) / (K : ℝ)) / 2) ^ M) ^ d *
              syrCharTheta d ((j.val : ℝ) / (K : ℝ)) η‖ ≤
          (K : ℝ) * (2 * B) := by
      refine le_trans (norm_sum_le _ _) ?_
      calc
        ∑ j : Fin K,
            ‖Complex.exp (-2 * Real.pi * Complex.I * (S' : ℂ) * (j.val : ℂ) / (K : ℂ)) *
              (1 - (tiltZ ((j.val : ℝ) / (K : ℝ)) / 2) ^ M) ^ d *
              syrCharTheta d ((j.val : ℝ) / (K : ℝ)) η‖
            ≤ ∑ _j : Fin K, (2 * B) := by
              apply Finset.sum_le_sum; intro j _
              rw [norm_mul, norm_mul]
              have hphase :
                  ‖Complex.exp (-2 * Real.pi * Complex.I * (S' : ℂ) * (j.val : ℂ) / (K : ℂ))‖ = 1 := by
                have harg :
                    -2 * Real.pi * Complex.I * (S' : ℂ) * (j.val : ℂ) / (K : ℂ) =
                      ((-(2 * Real.pi * (S' : ℝ) * (j.val : ℝ) / (K : ℝ)) : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                rw [harg, Complex.norm_exp_ofReal_mul_I]
              rw [hphase, one_mul]
              exact mul_le_mul (hpow_le2 _) (hF _) (norm_nonneg _) (by norm_num)
        _ = (K : ℝ) * (2 * B) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    calc
      ((K : ℝ))⁻¹ * _ ≤ ((K : ℝ))⁻¹ * ((K : ℝ) * (2 * B)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * B := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hKposR), one_mul]

end DiscreteFourierInversion

/-!
## 3. Exact Projection Marginal Identity & General `osc3` Telescoping
-/

/-- Pushforward (marginal) of `f : ZMod (3 ^ n) → ℝ` along `projThreePow k n h`. -/
noncomputable def projPush3 (k n : ℕ) (h : k ≤ n) (f : ZMod (3 ^ n) → ℝ) (Z : ZMod (3 ^ k)) : ℝ :=
  ∑ Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ n) => projThreePow k n h Y = Z), f Y

section MarginalAndTelescope

open scoped Classical

theorem projPush3_refl (n : ℕ) (f : ZMod (3 ^ n) → ℝ) :
    projPush3 n n le_rfl f = f := by
  funext Z
  unfold projPush3
  have hflt : Finset.univ.filter (fun Y : ZMod (3 ^ n) => projThreePow n n le_rfl Y = Z) = {Z} := by
    ext Y; simp [projThreePow_refl]
  rw [hflt, Finset.sum_singleton]

theorem projPush3_trans {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) (f : ZMod (3 ^ n) → ℝ) :
    projPush3 m k hmk (projPush3 k n hkn f) = projPush3 m n (le_trans hmk hkn) f := by
  funext Z
  unfold projPush3
  symm
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := Finset.univ.filter (fun W : ZMod (3 ^ k) => projThreePow m k hmk W = Z))
    (g := projThreePow k n hkn)]
  · apply Finset.sum_congr rfl; intro W hW
    have hWZ : projThreePow m k hmk W = Z := (Finset.mem_filter.mp hW).2
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext Y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hYW⟩; exact hYW
    · intro hYW
      exact ⟨by rw [← projThreePow_trans hmk hkn, hYW, hWZ], hYW⟩
  · intro Y hY
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
    rwa [projThreePow_trans]

theorem sum_projPush3 {k n : ℕ} (h : k ≤ n) (f : ZMod (3 ^ n) → ℝ) :
    ∑ Z : ZMod (3 ^ k), projPush3 k n h f Z = ∑ Y : ZMod (3 ^ n), f Y := by
  unfold projPush3
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

theorem projPush3_nonneg {k n : ℕ} (h : k ≤ n) {f : ZMod (3 ^ n) → ℝ}
    (hf : ∀ Y, 0 ≤ f Y) (Z : ZMod (3 ^ k)) :
    0 ≤ projPush3 k n h f Z :=
  Finset.sum_nonneg (fun Y _ => hf Y)

theorem projPush3_div {k n : ℕ} (h : k ≤ n) (f : ZMod (3 ^ n) → ℝ) (c : ℝ) (Z : ZMod (3 ^ k)) :
    projPush3 k n h (fun Y => f Y / c) Z = projPush3 k n h f Z / c := by
  unfold projPush3
  rw [← Finset.sum_div]

/-- **General Subadditive Telescoping of `osc3`**:
for ANY `f : ZMod (3 ^ n) → ℝ` and `m ≤ k ≤ n`,
`osc3 m n f ≤ osc3 k n f + osc3 m k (projPush3 k n f)`. -/
theorem osc3_telescope_general {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n)
    (f : ZMod (3 ^ n) → ℝ) :
    osc3 m n (le_trans hmk hkn) f ≤
      osc3 k n hkn f + osc3 m k hmk (projPush3 k n hkn f) := by
  have havg_eq : ∀ {a b : ℕ} (hab : a ≤ b) (g : ZMod (3 ^ b) → ℝ) (Y : ZMod (3 ^ b)),
      avg3 a b hab g Y = (((3 ^ (b - a) : ℕ) : ℝ))⁻¹ * projPush3 a b hab g (projThreePow a b hab Y) :=
    fun _ _ _ => rfl
  have hmid :
      ∑ Y : ZMod (3 ^ n),
        |avg3 k n hkn f Y - avg3 m n (le_trans hmk hkn) f Y| =
      osc3 m k hmk (projPush3 k n hkn f) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ k))))
      (g := projThreePow k n hkn) (fun _ _ => Finset.mem_univ _)]
    unfold osc3
    apply Finset.sum_congr rfl; intro W _
    have hconst : ∀ Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ n) => projThreePow k n hkn Y = W),
        |avg3 k n hkn f Y - avg3 m n (le_trans hmk hkn) f Y| =
          (((3 ^ (n - k) : ℕ) : ℝ))⁻¹ *
            |projPush3 k n hkn f W - avg3 m k hmk (projPush3 k n hkn f) W| := by
      intro Y hY
      have hYW : projThreePow k n hkn Y = W := (Finset.mem_filter.mp hY).2
      rw [havg_eq hkn f Y, havg_eq (le_trans hmk hkn) f Y, havg_eq hmk (projPush3 k n hkn f) W,
        projPush3_trans hmk hkn f, hYW, ← projThreePow_trans hmk hkn Y, hYW]
      have hpow : ((3 ^ (n - m) : ℕ) : ℝ) = ((3 ^ (n - k) : ℕ) : ℝ) * ((3 ^ (k - m) : ℕ) : ℝ) := by
        have : 3 ^ (n - m) = 3 ^ (n - k) * 3 ^ (k - m) := by
          rw [← pow_add]; congr 1; omega
        exact_mod_cast this
      rw [hpow, mul_inv, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_projThreePow_fiber hkn W,
      nsmul_eq_mul, ← mul_assoc]
    have hne : ((3 ^ (n - k) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (Nat.pow_pos (by decide)))
    rw [mul_inv_cancel₀ hne, one_mul]
  rw [← hmid]
  unfold osc3
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun Y _ => abs_sub_le _ _ _)

private theorem projThreePow_syrPrefixMod_eq_prefix {k n P : ℕ} (h : k ≤ n) (u : Fin n → Fin P) :
    projThreePow k n h (syrPrefixMod n u) =
      syrPrefixMod k (fun i : Fin k => u ⟨i.val, lt_of_lt_of_le i.isLt h⟩) := by
  rw [projThreePow_syrPrefixMod]
  unfold syrPrefixMod
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun r => r.val < k)
    (fun r => (3 : ZMod (3 ^ k)) ^ r.val * inv2ModThreePow k ^ tupleSliceSum u 0 (r.val + 1))).symm
  rw [hpart]
  have hhi :
      ∑ r ∈ Finset.univ.filter (fun r : Fin n => ¬ r.val < k),
          (3 : ZMod (3 ^ k)) ^ r.val * inv2ModThreePow k ^ tupleSliceSum u 0 (r.val + 1) = 0 := by
    apply Finset.sum_eq_zero; intro r hr
    have hge : k ≤ r.val := Nat.le_of_not_lt (Finset.mem_filter.mp hr).2
    have h30 : (3 : ZMod (3 ^ k)) ^ r.val = 0 := by
      have hpow : 3 ^ r.val = 3 ^ k * 3 ^ (r.val - k) := by rw [← pow_add, Nat.add_sub_of_le hge]
      have hcast : ((3 ^ r.val : ℕ) : ZMod (3 ^ k)) = (3 : ZMod (3 ^ k)) ^ r.val := by push_cast; rfl
      rw [← hcast, hpow, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [h30, zero_mul]
  rw [hhi, add_zero]
  symm
  refine Finset.sum_bij (fun (i : Fin k) _ => (⟨i.val, lt_of_lt_of_le i.isLt h⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
  · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
  · intro r hr
    exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    congr 2
    unfold tupleSliceSum
    refine Finset.sum_bij (fun (j : Fin k) _ => (⟨j.val, lt_of_lt_of_le j.isLt h⟩ : Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨⟨r.val, by have := i.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        Fin.ext rfl⟩

/-- **Lemma 2.4 (Exact Projection Marginal Identity)**:
for `1 ≤ k ≤ n`, `S : ℕ`, and `Z : ZMod (3 ^ k)`,
`projPush3 k n h (syrSumWeight n S) Z = ∑_{S₂ ≤ S} syrSumProb (n - k) (S - S₂) * syrSumWeight k S₂ Z`. -/
theorem projThreePow_syrSumWeight {k n : ℕ} (hk : 1 ≤ k) (h : k ≤ n) (S : ℕ) (Z : ZMod (3 ^ k)) :
    projPush3 k n h (syrSumWeight n S) Z =
      ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - k) (S - S2) * syrSumWeight k S2 Z := by
  by_cases hkn : k = n
  · subst hkn
    rw [projPush3_refl]
    have hsub : k - k = 0 := Nat.sub_self k
    rw [hsub]
    symm
    rw [Finset.sum_range_succ]
    have hrest :
        ∑ S2 ∈ Finset.range S, syrSumProb 0 (S - S2) * syrSumWeight k S2 Z = 0 := by
      apply Finset.sum_eq_zero; intro S2 hS2
      have hlt : S2 < S := Finset.mem_range.mp hS2
      unfold syrSumProb
      simp [show S - S2 ≠ 0 by omega]
    rw [hrest, zero_add, Nat.sub_self]
    simp [syrSumProb]
  · have hlt : k < n := lt_of_le_of_ne h hkn
    have hnk : 1 ≤ n - k := by omega
    have hn : 1 ≤ n := by omega
    -- Express LHS as a single sum over `u : Fin n → Fin S`
    have hlhs :
        projPush3 k n h (syrSumWeight n S) Z =
          ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin S =>
              (∑ i : Fin n, ((u i).val + 1)) = S ∧
              projThreePow k n h (syrPrefixMod n u) = Z),
            (1 / 2 : ℝ) ^ S := by
      unfold projPush3 syrSumWeight
      simp only [show n ≠ 0 by omega, ↓reduceIte]
      rw [← Finset.sum_fiberwise_of_maps_to
        (t := Finset.univ.filter (fun Y : ZMod (3 ^ n) => projThreePow k n h Y = Z))
        (g := syrPrefixMod n)]
      · apply Finset.sum_congr rfl; intro Y hY
        have hYZ := (Finset.mem_filter.mp hY).2
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, by rw [h2, hYZ]⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩
    rw [hlhs]
    -- Split `Fin n → Fin S` into `(Fin k → Fin S) × (Fin (n - k) → Fin S)`
    let eSplit : (Fin n → Fin S) ≃ (Fin k → Fin S) × (Fin (n - k) → Fin S) :=
      { toFun := fun u =>
          (fun i => u ⟨i.val, by omega⟩, fun j => u ⟨k + j.val, by omega⟩)
        invFun := fun p r =>
          if hr : r.val < k then p.1 ⟨r.val, hr⟩ else p.2 ⟨r.val - k, by omega⟩
        left_inv := fun u => by
          funext r; by_cases hr : r.val < k
          · simp only [hr, ↓reduceDIte]
          · simp only [hr, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp only; omega)
        right_inv := fun ⟨u1, u2⟩ => by
          apply Prod.ext
          · funext i; simp [i.isLt]
          · funext j
            have hj : ¬ (k + j.val < k) := by omega
            simp only [hj, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp only; omega) }
    have hsum_split : ∀ u : Fin n → Fin S,
        ∑ r : Fin n, ((u r).val + 1) =
          (∑ i : Fin k, (((eSplit u).1 i).val + 1)) +
            (∑ j : Fin (n - k), (((eSplit u).2 j).val + 1)) := by
      intro u
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun r => r.val < k) (fun r => ((u r).val + 1))).symm
      rw [hpart]
      congr 1
      · symm
        refine Finset.sum_bij (fun (i : Fin k) _ => (⟨i.val, by omega⟩ : Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
        · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
        · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · symm
        refine Finset.sum_bij (fun (j : Fin (n - k)) _ => (⟨k + j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · intro a _ b _ hab
          have hv := congrArg (Fin.val : Fin n → ℕ) hab; dsimp only at hv; exact Fin.ext (by omega)
        · intro r hr
          have hge : k ≤ r.val := Nat.le_of_not_lt (Finset.mem_filter.mp hr).2
          exact ⟨⟨r.val - k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    rw [Finset.sum_filter]
    have hreidx :=
      Fintype.sum_equiv eSplit
        (fun u =>
          if (∑ r : Fin n, ((u r).val + 1)) = S ∧ projThreePow k n h (syrPrefixMod n u) = Z then
            (1 / 2 : ℝ) ^ S
          else 0)
        (fun p =>
          if (∑ i : Fin k, ((p.1 i).val + 1)) + (∑ j : Fin (n - k), ((p.2 j).val + 1)) = S ∧
              syrPrefixMod k p.1 = Z then
            (1 / 2 : ℝ) ^ S
          else 0)
        (fun u => by
          rw [hsum_split u, projThreePow_syrPrefixMod_eq_prefix h u]
          rfl)
    rw [hreidx, Fintype.sum_prod_type]
    -- Group `u1` by its sum `S2 ∈ range (S + 1)`
    have hrhs_term : ∀ S2 ∈ Finset.range (S + 1),
        syrSumProb (n - k) (S - S2) * syrSumWeight k S2 Z =
          ∑ u1 ∈ Finset.univ.filter (fun u1 : Fin k → Fin S =>
              (∑ i : Fin k, ((u1 i).val + 1)) = S2 ∧ syrPrefixMod k u1 = Z),
            ∑ _u2 ∈ Finset.univ.filter (fun u2 : Fin (n - k) → Fin S =>
                (∑ j : Fin (n - k), ((u2 j).val + 1)) = S - (∑ i : Fin k, ((u1 i).val + 1))),
              (1 / 2 : ℝ) ^ S := by
      intro S2 hS2
      have hS2_le : S2 ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hS2)
      rw [syrSumProb_eq_trunc hnk (Nat.sub_le S S2), syrSumWeight_eq_trunc hk hS2_le Z]
      rw [mul_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u1 hu1
      have hu1_sum := (Finset.mem_filter.mp hu1).2.1
      rw [hu1_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u2 hu2
      unfold geomTupleWeight
      rw [hu1_sum, (Finset.mem_filter.mp hu2).2, ← pow_add,
        Nat.add_sub_of_le hS2_le]
    symm
    rw [Finset.sum_congr rfl hrhs_term, ← Finset.sum_biUnion]
    · have hinner :
          ∀ u1 : Fin k → Fin S,
            (∑ u2 : Fin (n - k) → Fin S,
                if (∑ i : Fin k, ((u1 i).val + 1)) + (∑ j : Fin (n - k), ((u2 j).val + 1)) = S ∧
                    syrPrefixMod k u1 = Z then
                  (1 / 2 : ℝ) ^ S
                else 0) =
            if (∑ i : Fin k, ((u1 i).val + 1)) ≤ S ∧ syrPrefixMod k u1 = Z then
              ∑ u2 ∈ Finset.univ.filter (fun u2 : Fin (n - k) → Fin S =>
                  (∑ j : Fin (n - k), ((u2 j).val + 1)) = S - (∑ i : Fin k, ((u1 i).val + 1))),
                (1 / 2 : ℝ) ^ S
            else 0 := by
        intro u1
        by_cases h1 : (∑ i : Fin k, ((u1 i).val + 1)) ≤ S ∧ syrPrefixMod k u1 = Z
        · simp only [h1, and_self, ↓reduceIte, and_true]
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro u2 _
          by_cases h2 : (∑ i : Fin k, ((u1 i).val + 1)) + (∑ j : Fin (n - k), ((u2 j).val + 1)) = S
          · have h2' : (∑ j : Fin (n - k), ((u2 j).val + 1)) = S - (∑ i : Fin k, ((u1 i).val + 1)) := by omega
            simp only [h2, ↓reduceIte]; simp only [h2', ↓reduceIte]
          · have h2' : ¬ ((∑ j : Fin (n - k), ((u2 j).val + 1)) = S - (∑ i : Fin k, ((u1 i).val + 1))) := by omega
            simp only [h2, ↓reduceIte]; simp only [h2', ↓reduceIte]
        · simp only [h1, ↓reduceIte]
          apply Finset.sum_eq_zero; intro u2 _
          split_ifs with h2
          · exfalso; exact h1 ⟨by omega, h2.2⟩
          · rfl
      simp_rw [hinner, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun u1 hu1 => ?_)
      · ext u1
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨S2, hS2, hsum, hZ⟩; exact ⟨by omega, hZ⟩
        · rintro ⟨hle, hZ⟩; exact ⟨∑ i : Fin k, ((u1 i).val + 1), by omega, rfl, hZ⟩
      · rfl
    · intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u1 hu1 hu2
      exact hne ((Finset.mem_filter.mp hu1).2.1.symm.trans (Finset.mem_filter.mp hu2).2.1)

end MarginalAndTelescope

/-!
## 4. Uniform-in-`S` Close-Regime Mixing (`osc3_syrSumWeight_close_regime`)
-/

section CloseRegimeSumWeight

open scoped Classical

/-- Local copy of the elementary `log n ≤ 4 n^(1/4)` growth bound from `TaoProp114`. -/
private theorem log_le_sqrt_div_sc (C : ℝ) (hC : 0 < C) :
    ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      C * Real.log (n : ℝ) ≤ (n : ℝ) / 100 ∧
      C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) / 100 := by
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
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rwa [hpow] at h1
  have h400C : 400 * C ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
  have hn14_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
  have hn_eq4 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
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
        have hrhs : (2 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3) ^ 2 =
            4 * (n : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
          have : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 6 =
              ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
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

private theorem sum_biUnion_le_nonneg_sc {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hui := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg (fun b _ => hf b)
    linarith

/-- Local copy of the Chernoff union bound on the complement of the good slice event `E` on
`Fin n → Fin P` for arbitrary truncation `P : ℕ` (uses public `TaoProp114.geomTrunc_slice_chernoff`). -/
private theorem goodEvent_compl_weight_le_sc {A C_A n P : ℕ}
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
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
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
    refine le_trans (geomTrunc_slice_chernoff (n := n) (P := P) hp_lt hp_le hlam_nn) ?_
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
        sum_biUnion_le_nonneg_sc pairs _ geomTupleWeight geomTupleWeight_nonneg
    _ ≤ ∑ _p ∈ pairs, (4 * (n : ℝ) ^ (-((A + 4 : ℕ) : ℝ))) := Finset.sum_le_sum hpair_bound
    _ = (pairs.card : ℝ) * (4 * (n : ℝ) ^ (-((A + 4 : ℕ) : ℝ))) := by simp
    _ ≤ ((n * n : ℕ) : ℝ) * (4 * (n : ℝ) ^ (-((A + 4 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
    _ = 4 * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
        have hnn : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
          rw [Nat.cast_mul, ← sq, ← Real.rpow_natCast (n : ℝ) 2]; norm_num
        rw [hnn]
        have hadd : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-((A + 4 : ℕ) : ℝ)) =
            (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; congr 1; push_cast; ring
        linarith

/-- Uniform-in-`θ` high-frequency decay of `syrCharTheta` obtained by factoring out the
`3`-adic valuation `j < n - m` via `norm_syrCharTheta_three_pow_mul_le` and applying
`tao_prop_117_theta`. -/
private theorem syrCharTheta_high_freq_bound (A' : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ {m n k l : ℕ}, 1 ≤ m → m ≤ n → n - m + (k + 1) < n →
        ∀ (θ : ℝ) (ξ : ZMod (3 ^ n)),
        ¬ ((3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ) →
        ‖syrCharTheta (n - (k + 1)) θ
            (projThreePow (n - (k + 1)) n (Nat.sub_le n (k + 1))
              (ξ * inv2ModThreePow n ^ l))‖ ≤
          C' * ((n - (k + 1) - (n - m) : ℕ) : ℝ) ^ (-(A' : ℝ)) := by
  obtain ⟨C', hC'_pos, hdec⟩ := tao_prop_117_theta A'
  refine ⟨C', hC'_pos, fun {m n k l} _hm hmn hk θ ξ hndvd => ?_⟩
  set d := n - (k + 1)
  have hd_le : d ≤ n := Nat.sub_le n (k + 1)
  have hnm_lt_d : n - m < d := by omega
  let η : ZMod (3 ^ d) := projThreePow d n hd_le (ξ * inv2ModThreePow n ^ l)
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
  have hex : ∃ j : ℕ, ¬ (3 ^ (j + 1) ∣ η.val) := by
    by_cases hnm0 : n - m = 0
    · exfalso; apply hndvd_η; simp [hnm0]
    · exact ⟨n - m - 1, by rwa [Nat.sub_add_cancel (by omega)]⟩
  let j := Nat.find hex
  have hj_not : ¬ (3 ^ (j + 1) ∣ η.val) := Nat.find_spec hex
  have hj_lt : j < n - m := by
    by_contra hge
    have hprev : 3 ^ (n - m) ∣ η.val := by
      by_cases hnm0 : n - m = 0
      · simp [hnm0]
      · have hspec := Nat.find_min hex (show n - m - 1 < j by omega)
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
  change ‖syrCharTheta d θ η‖ ≤ C' * ((d - (n - m) : ℕ) : ℝ) ^ (-(A' : ℝ))
  rw [hη_eq]
  refine le_trans (norm_syrCharTheta_three_pow_mul_le hj_le_d θ (u : ZMod (3 ^ d))) ?_
  let ξ' : ZMod (3 ^ (d - j)) := projThreePow (d - j) d (Nat.sub_le d j) (u : ZMod (3 ^ d))
  have hprim : ¬ ((3 : ZMod (3 ^ (d - j))) ∣ ξ') := by
    rw [not_three_dvd_iff hdj_pos]
    have hval : ξ'.val = u % 3 ^ (d - j) := by
      dsimp only [ξ']; rw [map_natCast, ZMod.val_natCast]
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
  refine le_trans (hdec θ (d - j) hdj_pos ξ' hprim) ?_
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hC'_pos)
  have hpos_lo : (0 : ℝ) < ((d - (n - m) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle_R : ((d - (n - m) : ℕ) : ℝ) ≤ ((d - j : ℕ) : ℝ) := by exact_mod_cast hdj_ge
  exact Real.rpow_le_rpow_of_nonpos hpos_lo hle_R (by linarith [Nat.cast_nonneg (α := ℝ) A'])

/-- Exact prefix–suffix DFT factorization for sum-conditioned `(k, l)` slices on `Fin n → Fin S`. -/
private theorem prefix_suffix_dft3_factor_sum {n k l S : ℕ} (hk : k + 1 < n) (hlS : l ≤ S)
    (P_pre : (Fin (k + 1) → Fin S) → Prop)
    (hl_fix : ∀ t_pre, P_pre t_pre → tupleSliceSum t_pre 0 (k + 1) = l)
    (ξ : ZMod (3 ^ n)) :
    dft3 n (fun Y =>
      ((∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
            (∑ i : Fin n, ((t i).val + 1)) = S ∧
            syrPrefixMod n t = Y ∧ P_pre (fun i => t ⟨i.val, by omega⟩)),
          geomTupleWeight t : ℝ) : ℂ)) ξ =
      dft3 n (fun Y =>
        ((∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin S =>
              syrPrefixMod n t_pre = Y ∧ P_pre t_pre),
            geomTupleWeight t_pre : ℝ) : ℂ)) ξ *
      dft3 (n - (k + 1)) (fun Z => (syrSumWeight (n - (k + 1)) (S - l) Z : ℂ))
        (projThreePow (n - (k + 1)) n (Nat.sub_le n (k + 1)) (ξ * inv2ModThreePow n ^ l)) := by
  set d := n - (k + 1)
  have hd_pos : 1 ≤ d := by omega
  have hd_le : d ≤ n := Nat.sub_le n (k + 1)
  let g : ZMod (3 ^ n) → ℝ := fun Y =>
    ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
        (∑ i : Fin n, ((t i).val + 1)) = S ∧
        syrPrefixMod n t = Y ∧ P_pre (fun i => t ⟨i.val, by omega⟩)),
      geomTupleWeight t
  let g_pre : ZMod (3 ^ n) → ℝ := fun Y =>
    ∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin S =>
        syrPrefixMod n t_pre = Y ∧ P_pre t_pre),
      geomTupleWeight t_pre
  let e_split : (Fin n → Fin S) ≃ (Fin (k + 1) → Fin S) × (Fin d → Fin S) :=
    { toFun := fun t => (fun i => t ⟨i.val, by omega⟩, fun j => t ⟨(k + 1) + j.val, by omega⟩)
      invFun := fun p r =>
        if hr : r.val < k + 1 then p.1 ⟨r.val, hr⟩ else p.2 ⟨r.val - (k + 1), by omega⟩
      left_inv := fun t => by
        funext r; by_cases hr : r.val < k + 1
        · simp only [hr, ↓reduceDIte]
        · simp only [hr, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun p => by
        apply Prod.ext
        · funext i; simp [i.isLt]
        · funext j
          have hj : ¬ ((k + 1) + j.val < k + 1) := by omega
          simp only [hj, ↓reduceDIte]
          apply congrArg p.2; exact Fin.ext (by dsimp only; omega) }
  have hdft_g :
      dft3 n (fun Y => (g Y : ℂ)) ξ =
        ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
            (∑ i : Fin n, ((t i).val + 1)) = S ∧ P_pre (e_split t).1),
          (geomTupleWeight t : ℂ) * e3 n (ξ * syrPrefixMod n t) := by
    unfold dft3 g
    have hpush : ∀ Y : ZMod (3 ^ n),
        ((∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
              (∑ i : Fin n, ((t i).val + 1)) = S ∧
              syrPrefixMod n t = Y ∧ P_pre (fun i => t ⟨i.val, by omega⟩)),
            geomTupleWeight t : ℝ) : ℂ) * e3 n (ξ * Y) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
              (∑ i : Fin n, ((t i).val + 1)) = S ∧
              syrPrefixMod n t = Y ∧ P_pre (fun i => t ⟨i.val, by omega⟩)),
          (geomTupleWeight t : ℂ) * e3 n (ξ * syrPrefixMod n t) := by
      intro Y
      rw [Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t ht
      rw [(Finset.mem_filter.mp ht).2.2.1]
    simp_rw [hpush]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ n))))
      (g := syrPrefixMod n) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro Y _
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, e_split, Equiv.coe_fn_mk]; tauto
  have hdft_pre :
      dft3 n (fun Y => (g_pre Y : ℂ)) ξ =
        ∑ t_pre ∈ Finset.univ.filter P_pre,
          (geomTupleWeight t_pre : ℂ) * e3 n (ξ * syrPrefixMod n t_pre) := by
    unfold dft3 g_pre
    have hpush : ∀ Y : ZMod (3 ^ n),
        ((∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin S =>
              syrPrefixMod n t_pre = Y ∧ P_pre t_pre),
            geomTupleWeight t_pre : ℝ) : ℂ) * e3 n (ξ * Y) =
        ∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin S =>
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
    ext t_pre; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hsum_split : ∀ t : Fin n → Fin S,
      ∑ r : Fin n, ((t r).val + 1) =
        (∑ i : Fin (k + 1), (((e_split t).1 i).val + 1)) +
          (∑ j : Fin d, (((e_split t).2 j).val + 1)) := by
    intro t
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun r => r.val < k + 1) (fun r => ((t r).val + 1))).symm
    rw [hpart]
    congr 1
    · symm
      refine Finset.sum_bij (fun (i : Fin (k + 1)) _ => (⟨i.val, by omega⟩ : Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
      · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · symm
      refine Finset.sum_bij (fun (j : Fin d) _ => (⟨(k + 1) + j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro a _ b _ hab
        have hv := congrArg (Fin.val : Fin n → ℕ) hab; dsimp only at hv; exact Fin.ext (by omega)
      · intro r hr
        have hge : k + 1 ≤ r.val := Nat.le_of_not_lt (Finset.mem_filter.mp hr).2
        exact ⟨⟨r.val - (k + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  have hwt_split : ∀ t : Fin n → Fin S,
      geomTupleWeight t = geomTupleWeight (e_split t).1 * geomTupleWeight (e_split t).2 := by
    intro t; unfold geomTupleWeight; rw [hsum_split t, pow_add]
  have hpre_slice : ∀ (t : Fin n → Fin S) (j : ℕ), j ≤ k + 1 →
      tupleSliceSum t 0 j = tupleSliceSum (e_split t).1 0 j := by
    intro t j hj
    unfold tupleSliceSum
    symm
    refine Finset.sum_bij (fun (i : Fin (k + 1)) _ => (⟨i.val, by omega⟩ : Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨⟨r.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, Fin.ext rfl⟩
  have hsuf_slice : ∀ (t : Fin n → Fin S) (s : ℕ), s ≤ d →
      tupleSliceSum t (k + 1) ((k + 1) + s) = tupleSliceSum (e_split t).2 0 s := by
    intro t s hs
    unfold tupleSliceSum
    symm
    refine Finset.sum_bij (fun (j : Fin d) _ => (⟨(k + 1) + j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
    · intro a _ b _ hab
      have hv := congrArg (Fin.val : Fin n → ℕ) hab; dsimp only at hv; exact Fin.ext (by omega)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨⟨r.val - (k + 1), by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
  have hsyr_split : ∀ t : Fin n → Fin S, P_pre (e_split t).1 →
      syrPrefixMod n t =
        syrPrefixMod n (e_split t).1 +
          (3 : ZMod (3 ^ n)) ^ (k + 1) * inv2ModThreePow n ^ l * syrPrefixMod n (e_split t).2 := by
    intro t hP
    have hl_t : tupleSliceSum t 0 (k + 1) = l := by
      rw [hpre_slice t (k + 1) le_rfl]; exact hl_fix (e_split t).1 hP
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
      · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro i _; dsimp only; rw [hpre_slice t (i.val + 1) (Nat.succ_le_of_lt i.isLt)]
    · rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun (j : Fin d) _ => (⟨(k + 1) + j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro a _ b _ hab
        have hv := congrArg (Fin.val : Fin n → ℕ) hab; dsimp only at hv; exact Fin.ext (by omega)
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
        rw [hadd, pow_add, pow_add]; ring
  -- Suffix DFT rewritten over `Fin d → Fin S`
  let η : ZMod (3 ^ d) := projThreePow d n hd_le (ξ * inv2ModThreePow n ^ l)
  have hdft_suf :
      dft3 d (fun Z => (syrSumWeight d (S - l) Z : ℂ)) η =
        ∑ t_suf ∈ Finset.univ.filter (fun t_suf : Fin d → Fin S =>
            (∑ j : Fin d, ((t_suf j).val + 1)) = S - l),
          (geomTupleWeight t_suf : ℂ) * e3 d (η * syrPrefixMod d t_suf) := by
    unfold dft3
    have hpush : ∀ Z : ZMod (3 ^ d),
        (syrSumWeight d (S - l) Z : ℂ) * e3 d (η * Z) =
          ∑ t_suf ∈ Finset.univ.filter (fun t_suf : Fin d → Fin S =>
              (∑ j : Fin d, ((t_suf j).val + 1)) = S - l ∧ syrPrefixMod d t_suf = Z),
            (geomTupleWeight t_suf : ℂ) * e3 d (η * syrPrefixMod d t_suf) := by
      intro Z
      rw [syrSumWeight_eq_trunc hd_pos (Nat.sub_le S l) Z, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t_suf ht
      rw [(Finset.mem_filter.mp ht).2.2]
    simp_rw [hpush]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ d))))
      (g := syrPrefixMod d) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro Z _
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t_suf; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change dft3 n (fun Y => (g Y : ℂ)) ξ =
    dft3 n (fun Y => (g_pre Y : ℂ)) ξ * dft3 d (fun Z => (syrSumWeight d (S - l) Z : ℂ)) η
  rw [hdft_g, hdft_pre, hdft_suf, Finset.sum_filter]
  have hreidx :=
    Fintype.sum_equiv e_split
      (fun t =>
        if (∑ i : Fin n, ((t i).val + 1)) = S ∧ P_pre (e_split t).1 then
          (geomTupleWeight t : ℂ) * e3 n (ξ * syrPrefixMod n t)
        else 0)
      (fun p =>
        (if P_pre p.1 then (geomTupleWeight p.1 : ℂ) * e3 n (ξ * syrPrefixMod n p.1) else 0) *
        (if (∑ j : Fin d, ((p.2 j).val + 1)) = S - l then
            (geomTupleWeight p.2 : ℂ) * e3 d (η * syrPrefixMod d p.2)
          else 0))
      (fun t => by
        by_cases hP : P_pre (e_split t).1
        · have hl1 : ∑ i : Fin (k + 1), (((e_split t).1 i).val + 1) = l := by
            rw [← tupleSliceSum_zero_self]; exact hl_fix (e_split t).1 hP
          have hiff : (∑ i : Fin n, ((t i).val + 1)) = S ↔
              (∑ j : Fin d, (((e_split t).2 j).val + 1)) = S - l := by
            rw [hsum_split t, hl1]; omega
          by_cases hS : (∑ i : Fin n, ((t i).val + 1)) = S
          · have hS' := hiff.mp hS
            simp only [hP, hS, hS', and_self, ↓reduceIte]
            rw [hwt_split t, hsyr_split t hP, mul_add, e3_add]
            push_cast
            have hchar :
                e3 n (ξ * ((3 : ZMod (3 ^ n)) ^ (k + 1) * inv2ModThreePow n ^ l * syrPrefixMod n (e_split t).2)) =
                  e3 d (η * syrPrefixMod d (e_split t).2) := by
              have hre :
                  ξ * ((3 : ZMod (3 ^ n)) ^ (k + 1) * inv2ModThreePow n ^ l * syrPrefixMod n (e_split t).2) =
                    (3 : ZMod (3 ^ n)) ^ (k + 1) * (ξ * inv2ModThreePow n ^ l * syrPrefixMod n (e_split t).2) := by
                ring
              rw [hre, e3_three_pow_mul (le_of_lt hk), map_mul, projThreePow_syrPrefixMod]
            rw [hchar]; ring
          · have hS' : ¬ ((∑ j : Fin d, (((e_split t).2 j).val + 1)) = S - l) := mt hiff.mpr hS
            simp only [hP, hS, hS', false_and, ↓reduceIte, mul_zero]
        · simp only [hP, and_false, ↓reduceIte, zero_mul])
  rw [hreidx, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_filter]

/-- Single `(k, l)` slice oscillation bound for `syrSumWeight n S` combining high-frequency
Plancherel, prefix–suffix DFT factorization, `norm_dft3_syrSumWeight_le`, `syrCharTheta_high_freq_bound`,
and `TaoProp114.syrPrefixMod_inj_of_good`. -/
private theorem single_kl_osc3_sum_le
    {A C_A A' m n k l S : ℕ} {C' : ℝ}
    (hC'_pos : 0 < C') (hCA_30 : 30 ≤ C_A) (hA'_eq : A' = 3 * C_A ^ 2 + A + 6)
    (_hm : 1 ≤ m) (hmn : m ≤ n) (hn100 : 100 ≤ n)
    (hk_lt_n : k + 1 < n) (_hnm_k_lt : n - m + (k + 1) < n)
    (hd_ge_n25 : n ≤ 25 * (n - (k + 1) - (n - m)))
    (hhf : ∀ (θ : ℝ) (ξ : ZMod (3 ^ n)), ¬ ((3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ) →
        ‖syrCharTheta (n - (k + 1)) θ
            (projThreePow (n - (k + 1)) n (Nat.sub_le n (k + 1))
              (ξ * inv2ModThreePow n ^ l))‖ ≤
          C' * ((n - (k + 1) - (n - m) : ℕ) : ℝ) ^ (-(A' : ℝ))) :
    let T : ℝ := (n : ℝ) * (Real.log 3 / Real.log 2) - 3 * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ)
    let goodPre : (Fin (k + 1) → Fin S) → Prop := fun t_pre =>
      (∀ i j : ℕ, i < j → j ≤ k + 1 →
        |((tupleSliceSum t_pre i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| ≤
          (C_A : ℝ) * (Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ))) ∧
      ((tupleSliceSum t_pre 0 k : ℕ) : ℝ) ≤ T ∧
      T < ((tupleSliceSum t_pre 0 (k + 1) : ℕ) : ℝ) ∧
      tupleSliceSum t_pre 0 (k + 1) = l
    let g_kl : ZMod (3 ^ n) → ℝ := fun Y =>
      ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
          (∑ i : Fin n, ((t i).val + 1)) = S ∧
          syrPrefixMod n t = Y ∧ goodPre (fun i => t ⟨i.val, by omega⟩)),
        geomTupleWeight t
    osc3 m n hmn g_kl ≤ (2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
  intro T goodPre g_kl
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_ge4 : (4 : ℝ) ≤ Real.log (n : ℝ) := log_nat_ge_four hn100
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  by_cases hne_l : ∃ t : Fin n → Fin S,
      (∑ i : Fin n, ((t i).val + 1)) = S ∧ goodPre (fun i => t ⟨i.val, by omega⟩)
  · rcases hne_l with ⟨t_full, ht_sum, ht₀⟩
    set t₀ : Fin (k + 1) → Fin S := fun i => t_full ⟨i.val, by omega⟩
    have hlS : l ≤ S := by
      have hsub : tupleSliceSum t₀ 0 (k + 1) ≤ ∑ i : Fin n, ((t_full i).val + 1) := by
        rw [← tupleSliceSum_zero_self t_full]
        have hpre : tupleSliceSum t₀ 0 (k + 1) = tupleSliceSum t_full 0 (k + 1) := by
          unfold tupleSliceSum
          refine Finset.sum_bij (fun (i : Fin (k + 1)) _ => (⟨i.val, by omega⟩ : Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
          · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            exact ⟨⟨r.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
              Fin.ext rfl⟩
        rw [hpre]
        unfold tupleSliceSum
        apply Finset.sum_le_sum_of_subset
        intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
      calc
        l = tupleSliceSum t₀ 0 (k + 1) := ht₀.2.2.2.symm
        _ ≤ ∑ i : Fin n, ((t_full i).val + 1) := hsub
        _ = S := ht_sum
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
        push_cast at hhi hsq; nlinarith only [hhi, hsq, hCA_R]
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
      ∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin S =>
          syrPrefixMod n t_pre = Y ∧ goodPre t_pre),
        geomTupleWeight t_pre
    have hsq_osc :
        (osc3 m n hmn g_kl) ^ 2 ≤
          ((2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) ^ 2 *
            (((3 ^ n : ℕ) : ℝ) * ∑ Y : ZMod (3 ^ n), (g_pre Y) ^ 2) := by
      refine le_trans (osc3_sq_le_high_freq_dft3 hmn g_kl) ?_
      have hterm_le :
          ∀ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ n) => ¬ ((3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ)),
            ‖dft3 n (fun Y => (g_kl Y : ℂ)) ξ‖ ^ 2 ≤
              ((2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) ^ 2 *
                ‖dft3 n (fun Y => (g_pre Y : ℂ)) ξ‖ ^ 2 := by
        intro ξ hξ
        have hndvd : ¬ ((3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ) := (Finset.mem_filter.mp hξ).2
        have hfac := prefix_suffix_dft3_factor_sum hk_lt_n hlS goodPre (fun _ h => h.2.2.2) ξ
        change ‖dft3 n (fun Y => (g_kl Y : ℂ)) ξ‖ ^ 2 ≤ _
        have hfac' :
            dft3 n (fun Y => (g_kl Y : ℂ)) ξ =
              dft3 n (fun Y => (g_pre Y : ℂ)) ξ *
                dft3 (n - (k + 1)) (fun Z => (syrSumWeight (n - (k + 1)) (S - l) Z : ℂ))
                  (projThreePow (n - (k + 1)) n (Nat.sub_le n (k + 1)) (ξ * inv2ModThreePow n ^ l)) := by
          convert hfac using 2
          · funext Y; exact congrArg Complex.ofReal (Finset.sum_congr (by ext t; simp) (fun _ _ => rfl))
          · congr 2; funext Y; exact congrArg Complex.ofReal (Finset.sum_congr (by ext t; simp) (fun _ _ => rfl))
        rw [hfac', norm_mul]
        have hsuf_le :
            ‖dft3 (n - (k + 1)) (fun Z => (syrSumWeight (n - (k + 1)) (S - l) Z : ℂ))
                (projThreePow (n - (k + 1)) n (Nat.sub_le n (k + 1)) (ξ * inv2ModThreePow n ^ l))‖ ≤
              (2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ)) := by
          have hB_nn : 0 ≤ C' * ((n - (k + 1) - (n - m) : ℕ) : ℝ) ^ (-(A' : ℝ)) := by positivity
          have hinv := norm_dft3_syrSumWeight_le (by omega : 1 ≤ n - (k + 1)) (S - l)
            (projThreePow (n - (k + 1)) n (Nat.sub_le n (k + 1)) (ξ * inv2ModThreePow n ^ l))
            hB_nn (fun θ => hhf θ ξ hndvd)
          refine le_trans hinv ?_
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
            2 * (C' * (((n - (k + 1) - (n - m) : ℕ) : ℝ)) ^ (-(A' : ℝ)))
                ≤ 2 * (C' * (((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ)))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow (le_of_lt hC'_pos)) (by norm_num)
            _ = (2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ)) := by ring
        have hnorm_le :
            ‖dft3 n (fun Y => (g_pre Y : ℂ)) ξ‖ *
              ‖dft3 (n - (k + 1)) (fun Z => (syrSumWeight (n - (k + 1)) (S - l) Z : ℂ))
                (projThreePow (n - (k + 1)) n (Nat.sub_le n (k + 1)) (ξ * inv2ModThreePow n ^ l))‖ ≤
            ((2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) *
              ‖dft3 n (fun Y => (g_pre Y : ℂ)) ξ‖ := by
          have := mul_le_mul_of_nonneg_left hsuf_le (norm_nonneg (dft3 n (fun Y => (g_pre Y : ℂ)) ξ))
          linarith
        exact le_trans (pow_le_pow_left₀ (by positivity) hnorm_le 2) (le_of_eq (mul_pow _ _ 2))
      calc
        ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ n) => ¬ ((3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ)),
            ‖dft3 n (fun Y => (g_kl Y : ℂ)) ξ‖ ^ 2
            ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ n) => ¬ ((3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ)),
                ((2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) ^ 2 *
                  ‖dft3 n (fun Y => (g_pre Y : ℂ)) ξ‖ ^ 2 := Finset.sum_le_sum hterm_le
        _ ≤ ∑ ξ : ZMod (3 ^ n),
              ((2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) ^ 2 *
                ‖dft3 n (fun Y => (g_pre Y : ℂ)) ξ‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = ((2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) ^ 2 *
              ∑ ξ : ZMod (3 ^ n), ‖dft3 n (fun Y => (g_pre Y : ℂ)) ξ‖ ^ 2 := by rw [← Finset.mul_sum]
        _ = ((2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) ^ 2 *
              (((3 ^ n : ℕ) : ℝ) * ∑ Y : ZMod (3 ^ n), (g_pre Y) ^ 2) := by
              rw [dft3_plancherel]; congr 2
              apply Finset.sum_congr rfl; intro Y _
              rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hg_pre_le : ∀ Y : ZMod (3 ^ n), g_pre Y ≤ (1 / 2 : ℝ) ^ l := by
      intro Y
      let S_Y := Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin S =>
          syrPrefixMod n t_pre = Y ∧ goodPre t_pre)
      have hcard1 : S_Y.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro t₁ ht₁ t₂ ht₂
        have h1 := (Finset.mem_filter.mp ht₁).2
        have h2 := (Finset.mem_filter.mp ht₂).2
        have hg_of : ∀ t_pre : Fin (k + 1) → Fin S, goodPre t_pre →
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
            ∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin S =>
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
            ≤ ∑ t_pre : Fin (k + 1) → Fin S, geomTupleWeight t_pre :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun t _ _ => geomTupleWeight_nonneg t)
        _ = (1 - (1 / 2 : ℝ) ^ S) ^ (k + 1) := sum_geomTupleWeight (k + 1) S
        _ ≤ 1 := pow_le_one₀
              (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := S)])
              (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ S by positivity])
    have hcoll :
        ((3 ^ n : ℕ) : ℝ) * ∑ Y : ZMod (3 ^ n), (g_pre Y) ^ 2 ≤ (n : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ) := by
      have hsum_sq : ∑ Y : ZMod (3 ^ n), (g_pre Y) ^ 2 ≤ (1 / 2 : ℝ) ^ l := by
        calc
          ∑ Y : ZMod (3 ^ n), (g_pre Y) ^ 2
              ≤ ∑ Y : ZMod (3 ^ n), (1 / 2 : ℝ) ^ l * g_pre Y := by
                apply Finset.sum_le_sum; intro Y _
                have hnn : 0 ≤ g_pre Y := Finset.sum_nonneg (fun _ _ => geomTupleWeight_nonneg _)
                rw [sq]; exact mul_le_mul_of_nonneg_right (hg_pre_le Y) hnn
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
          dsimp only [T] at h1; linarith
        have hnn_3CA : 0 ≤ 3 * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ) := by positivity
        push_cast; nlinarith only [hT_mul, hlog2_lt1, hnn_3CA]
      exact le_trans (mul_le_mul_of_nonneg_left hsum_sq (by positivity)) h3n_2l
    have hsq_final :
        (osc3 m n hmn g_kl) ^ 2 ≤
          ((2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) ^ 2 := by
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
        rw [hA'_eq]; push_cast; linarith [sq_nonneg (C_A : ℝ)]
      calc
        ((2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) ^ 2 * (n : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ)
            = ((2 * C') * ((25 : ℝ) ^ A')) ^ 2 *
                (((n : ℝ) ^ (-(A' : ℝ))) ^ 2 * (n : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ)) := by ring
        _ ≤ ((2 * C') * ((25 : ℝ) ^ A')) ^ 2 * ((n : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) ^ 2 :=
              mul_le_mul_of_nonneg_left hpow_comb (sq_nonneg _)
        _ = ((2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) ^ 2 := by ring
    have hnn_l : 0 ≤ osc3 m n hmn g_kl := osc3_nonneg hmn _
    have hnn_r : 0 ≤ (2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by positivity
    nlinarith only [hsq_final, hnn_l, hnn_r]
  · push Not at hne_l
    have hg0 : g_kl = fun _ => 0 := by
      funext Y
      dsimp only [g_kl]
      apply Finset.sum_eq_zero; intro t ht
      have h := (Finset.mem_filter.mp ht).2
      exact absurd h.2.2 (hne_l t h.1)
    rw [hg0]
    have h0 : osc3 m n hmn (fun _ => (0 : ℝ)) = 0 := by simp [osc3, avg3]
    rw [h0]; positivity

/-- **Lemma 2.5 (Uniform-in-`S` Close-Regime Oscillation Bound)**:
for every `A : ℕ`, there exists `C > 0` such that for ALL `1 ≤ m ≤ n` with `9 * n ≤ 10 * m`
and ALL `S : ℕ`, `osc3 m n h (syrSumWeight n S) ≤ C * n ^ (-A)`. -/
theorem osc3_syrSumWeight_close_regime (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ m n S : ℕ, 1 ≤ m → (h : m ≤ n) → 9 * n ≤ 10 * m →
        osc3 m n h (syrSumWeight n S) ≤ C * (n : ℝ) ^ (-(A : ℝ)) := by
  let C_A : ℕ := max 30 (12 * (A + 4))
  have hCA_30 : 30 ≤ C_A := le_max_left _ _
  have hCA_12 : 12 * (A + 4) ≤ C_A := le_max_right _ _
  let A' : ℕ := 3 * C_A ^ 2 + A + 6
  obtain ⟨C', hC'_pos, hhf⟩ := syrCharTheta_high_freq_bound A'
  obtain ⟨N₀, hN₀_100, hN₀_bound⟩ := log_le_sqrt_div_sc (3 * ((C_A : ℝ) ^ 2) + (C_A : ℝ) + 4) (by positivity)
  let C_small : ℝ := 2 * ((N₀ : ℝ) ^ A)
  let C_big : ℝ := 16 + (2 * C') * ((25 : ℝ) ^ A')
  refine ⟨max C_small C_big + 1, by positivity, fun m n S hm hmn hclose => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans hm hmn)
  by_cases hsmall : n < N₀
  · have hosc2 : osc3 m n hmn (syrSumWeight n S) ≤ 2 := by
      refine le_trans (osc3_le_two_mul_l1 hmn (syrSumWeight n S)) ?_
      have hsum : ∑ Y : ZMod (3 ^ n), |syrSumWeight n S Y| = syrSumProb n S := by
        have habs : ∑ Y : ZMod (3 ^ n), |syrSumWeight n S Y| = ∑ Y : ZMod (3 ^ n), syrSumWeight n S Y :=
          Finset.sum_congr rfl (fun Y _ => abs_of_nonneg (syrSumWeight_nonneg n S Y))
        rw [habs, sum_syrSumWeight_eq_syrSumProb]
      rw [hsum]; linarith [syrSumProb_le_one n S]
    have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hsmall
    have hpow : (n : ℝ) ^ A ≤ (N₀ : ℝ) ^ A := pow_le_pow_left₀ (le_of_lt hn_pos) hn_le A
    have hmul : (n : ℝ) ^ (-(A : ℝ)) * (n : ℝ) ^ A = 1 := by
      rw [← Real.rpow_natCast (n : ℝ) A, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    have h2_le : (2 : ℝ) ≤ C_small * (n : ℝ) ^ (-(A : ℝ)) := by
      dsimp only [C_small]
      have h1 : 2 * (n : ℝ) ^ A ≤ 2 * (N₀ : ℝ) ^ A := by linarith
      have h2' := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.rpow_pos_of_pos hn_pos (-(A : ℝ))))
      calc
        (2 : ℝ) = 2 * ((n : ℝ) ^ (-(A : ℝ)) * (n : ℝ) ^ A) := by rw [hmul, mul_one]
        _ = 2 * (n : ℝ) ^ A * (n : ℝ) ^ (-(A : ℝ)) := by ring
        _ ≤ 2 * (N₀ : ℝ) ^ A * (n : ℝ) ^ (-(A : ℝ)) := h2'
    have hle_max : C_small ≤ max C_small C_big + 1 := by linarith [le_max_left C_small C_big]
    exact le_trans hosc2 (le_trans h2_le
      (mul_le_mul_of_nonneg_right hle_max (le_of_lt (Real.rpow_pos_of_pos hn_pos _))))
  · push Not at hsmall
    have hn100 : 100 ≤ n := le_trans hN₀_100 hsmall
    have hlogn_ge4 : (4 : ℝ) ≤ Real.log (n : ℝ) := log_nat_ge_four hn100
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    have hgrowth := hN₀_bound n hsmall
    -- Represent `syrSumWeight n S` directly on `Fin n → Fin S` with `geomTupleWeight`
    let W_fun : ZMod (3 ^ n) → ℝ := fun Y =>
      ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
          (∑ i : Fin n, ((t i).val + 1)) = S ∧ syrPrefixMod n t = Y),
        geomTupleWeight t
    have hW_eq : syrSumWeight n S = W_fun :=
      funext (fun Y => syrSumWeight_eq_trunc (by omega : 1 ≤ n) le_rfl Y)
    rw [hW_eq]
    -- Good slice event `E` on `Fin n → Fin S`
    let goodSlice (t : Fin n → Fin S) (i j : ℕ) : Prop :=
      |((tupleSliceSum t i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| ≤
        (C_A : ℝ) * (Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ))
    let E (t : Fin n → Fin S) : Prop :=
      ∀ i j : ℕ, i < j → j ≤ n → goodSlice t i j
    have hnotE_bound :
        ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
            (∑ i : Fin n, ((t i).val + 1)) = S ∧ ¬ E t),
          geomTupleWeight t ≤ 4 * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => geomTupleWeight_nonneg t))
        (goodEvent_compl_weight_le_sc hCA_12 hn100)
      intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.2
    -- Stopping time `T` and `B_k`
    let T : ℝ := (n : ℝ) * (Real.log 3 / Real.log 2) - 3 * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ)
    let Kmax : ℕ := 17 * n / 20
    have hT_pos : (0 : ℝ) < T := by
      have h32 := log_three_div_log_two_gt
      have h3CA : 3 * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ) ≤ (n : ℝ) / 100 := by
        have h1 := hgrowth.1; nlinarith
      dsimp only [T]; nlinarith
    let B_k (k : ℕ) (t : Fin n → Fin S) : Prop :=
      ((tupleSliceSum t 0 k : ℕ) : ℝ) ≤ T ∧ T < ((tupleSliceSum t 0 (k + 1) : ℕ) : ℝ)
    have hBk_disj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → ∀ t : Fin n → Fin S, ¬ (B_k k₁ t ∧ B_k k₂ t) := by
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
    have hE_has_k : ∀ t : Fin n → Fin S, E t → ∃ k ∈ Finset.range (Kmax + 1), B_k k t := by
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
        dsimp only [T]; linarith
      have hTn : T < ((tupleSliceSum t 0 n : ℕ) : ℝ) := by
        have hgn := hEt 0 n (by omega) le_rfl
        simp only [goodSlice, Nat.sub_zero] at hgn
        linarith [(abs_le.mp hgn).1]
      have hex : ∃ j : ℕ, T < ((tupleSliceSum t 0 j : ℕ) : ℝ) := ⟨n, hTn⟩
      let j₀ := Nat.find hex
      have hj₀_spec : T < ((tupleSliceSum t 0 j₀ : ℕ) : ℝ) := Nat.find_spec hex
      have hj₀_pos : 1 ≤ j₀ := by
        by_contra h0
        have hj0 : j₀ = 0 := by omega
        rw [hj0, tupleSliceSum_zero_zero] at hj₀_spec
        simp only [Nat.cast_zero] at hj₀_spec; linarith
      let k := j₀ - 1
      have hk_succ : k + 1 = j₀ := Nat.sub_add_cancel hj₀_pos
      have hk_leT : ((tupleSliceSum t 0 k : ℕ) : ℝ) ≤ T := by
        have hnot := Nat.find_min hex (show k < j₀ by omega); linarith
      have hk_le_n : k ≤ n := by have hle_j0 : j₀ ≤ n := Nat.find_min' hex hTn; omega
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
          dsimp only [Kmax]; omega
      refine ⟨k, Finset.mem_range.mpr (by omega), hk_leT, ?_⟩
      rwa [hk_succ]
    -- Decompose `W_fun` into `μ_EkBk` + `μ_notE` + `μ_diff`
    let E_k (k : ℕ) (t : Fin n → Fin S) : Prop :=
      ∀ i j : ℕ, i < j → j ≤ k + 1 → goodSlice t i j
    let μ_EkBk (k : ℕ) (Y : ZMod (3 ^ n)) : ℝ :=
      ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
          (∑ i : Fin n, ((t i).val + 1)) = S ∧ syrPrefixMod n t = Y ∧ E_k k t ∧ B_k k t),
        geomTupleWeight t
    have hosc_decomp :
        osc3 m n hmn W_fun ≤
          (∑ k ∈ Finset.range (Kmax + 1), osc3 m n hmn (μ_EkBk k)) +
            16 * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
      let μ_E : ZMod (3 ^ n) → ℝ := fun Y =>
        ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
            (∑ i : Fin n, ((t i).val + 1)) = S ∧ syrPrefixMod n t = Y ∧ E t),
          geomTupleWeight t
      let μ_notE : ZMod (3 ^ n) → ℝ := fun Y =>
        ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
            (∑ i : Fin n, ((t i).val + 1)) = S ∧ syrPrefixMod n t = Y ∧ ¬ E t),
          geomTupleWeight t
      have hsplit_E : W_fun = fun Y => μ_E Y + μ_notE Y := by
        funext Y
        dsimp only [W_fun, μ_E, μ_notE]
        have h1 := (Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun t : Fin n → Fin S =>
            (∑ i : Fin n, ((t i).val + 1)) = S ∧ syrPrefixMod n t = Y))
          E geomTupleWeight).symm
        rw [Finset.filter_filter, Finset.filter_filter] at h1
        rw [h1]; congr 1 <;> refine Finset.sum_congr ?_ (fun _ _ => rfl) <;>
          (ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto)
      have hosc_notE : osc3 m n hmn μ_notE ≤ 8 * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
        refine le_trans (osc3_le_two_mul_l1 hmn μ_notE) ?_
        have hl1 : ∑ Y : ZMod (3 ^ n), |μ_notE Y| =
            ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
                (∑ i : Fin n, ((t i).val + 1)) = S ∧ ¬ E t),
              geomTupleWeight t := by
          have habs : ∀ Y : ZMod (3 ^ n), |μ_notE Y| = μ_notE Y :=
            fun Y => abs_of_nonneg (Finset.sum_nonneg (fun t _ => geomTupleWeight_nonneg t))
          simp_rw [habs]; dsimp only [μ_notE]
          rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ n))))
            (g := syrPrefixMod n) (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro Y _
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hl1]; linarith
      let μ_EBk (k : ℕ) (Y : ZMod (3 ^ n)) : ℝ :=
        ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
            (∑ i : Fin n, ((t i).val + 1)) = S ∧ syrPrefixMod n t = Y ∧ E t ∧ B_k k t),
          geomTupleWeight t
      let μ_diff (Y : ZMod (3 ^ n)) : ℝ :=
        ∑ k ∈ Finset.range (Kmax + 1), (μ_EkBk k Y - μ_EBk k Y)
      have hμ_E_sum : ∀ Y : ZMod (3 ^ n), μ_E Y = ∑ k ∈ Finset.range (Kmax + 1), μ_EBk k Y := by
        intro Y
        dsimp only [μ_E, μ_EBk]
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · rintro ⟨hS, hY, hEt⟩
            obtain ⟨k, hk, hBk⟩ := hE_has_k t hEt
            exact ⟨k, hk, hS, hY, hEt, hBk⟩
          · rintro ⟨_, _, hS, hY, hEt, _⟩; exact ⟨hS, hY, hEt⟩
        · intro k₁ _ k₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro t ht1 ht2
          exact hBk_disj k₁ k₂ hne t
            ⟨(Finset.mem_filter.mp ht1).2.2.2.2, (Finset.mem_filter.mp ht2).2.2.2.2⟩
      have hμ_E_rew : μ_E = fun Y => (∑ k ∈ Finset.range (Kmax + 1), μ_EkBk k Y) - μ_diff Y := by
        funext Y; dsimp only [μ_diff]; rw [Finset.sum_sub_distrib, ← hμ_E_sum Y]; ring
      have hosc_diff : osc3 m n hmn μ_diff ≤ 8 * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
        refine le_trans (osc3_le_two_mul_l1 hmn μ_diff) ?_
        have hdiff_eq : ∀ k ∈ Finset.range (Kmax + 1), ∀ Y : ZMod (3 ^ n),
            μ_EkBk k Y - μ_EBk k Y =
              ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
                  (∑ i : Fin n, ((t i).val + 1)) = S ∧
                  syrPrefixMod n t = Y ∧ E_k k t ∧ ¬ E t ∧ B_k k t),
                geomTupleWeight t := by
          intro k hk Y
          have hk_lt : k + 1 ≤ n := by
            have : k ≤ Kmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            dsimp only [Kmax] at this; omega
          have himp : ∀ t : Fin n → Fin S, E t → E_k k t :=
            fun t hEt i j hij hjk => hEt i j hij (le_trans hjk hk_lt)
          dsimp only [μ_EkBk, μ_EBk]
          have h1 := (Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun t : Fin n → Fin S =>
              (∑ i : Fin n, ((t i).val + 1)) = S ∧ syrPrefixMod n t = Y ∧ E_k k t ∧ B_k k t))
            E geomTupleWeight).symm
          rw [Finset.filter_filter, Finset.filter_filter] at h1
          have hleft :
              ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
                  ((∑ i : Fin n, ((t i).val + 1)) = S ∧ syrPrefixMod n t = Y ∧ E_k k t ∧ B_k k t) ∧ E t),
                geomTupleWeight t =
              ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
                  (∑ i : Fin n, ((t i).val + 1)) = S ∧ syrPrefixMod n t = Y ∧ E t ∧ B_k k t),
                geomTupleWeight t := by
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨⟨hS, hY, _, hBk⟩, hEt⟩ => ⟨hS, hY, hEt, hBk⟩,
              fun ⟨hS, hY, hEt, hBk⟩ => ⟨⟨hS, hY, himp t hEt, hBk⟩, hEt⟩⟩
          have hright :
              ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
                  ((∑ i : Fin n, ((t i).val + 1)) = S ∧ syrPrefixMod n t = Y ∧ E_k k t ∧ B_k k t) ∧ ¬ E t),
                geomTupleWeight t =
              ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
                  (∑ i : Fin n, ((t i).val + 1)) = S ∧ syrPrefixMod n t = Y ∧ E_k k t ∧ ¬ E t ∧ B_k k t),
                geomTupleWeight t := by
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          linarith
        have hdiff_nn : ∀ Y : ZMod (3 ^ n), 0 ≤ μ_diff Y := by
          intro Y; dsimp only [μ_diff]
          apply Finset.sum_nonneg; intro k hk
          rw [hdiff_eq k hk Y]
          exact Finset.sum_nonneg (fun t _ => geomTupleWeight_nonneg t)
        have hl1_le : ∑ Y : ZMod (3 ^ n), |μ_diff Y| ≤
            ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
                (∑ i : Fin n, ((t i).val + 1)) = S ∧ ¬ E t),
              geomTupleWeight t := by
          have habs : ∑ Y : ZMod (3 ^ n), |μ_diff Y| = ∑ Y : ZMod (3 ^ n), μ_diff Y :=
            Finset.sum_congr rfl (fun Y _ => abs_of_nonneg (hdiff_nn Y))
          rw [habs]; dsimp only [μ_diff]; rw [Finset.sum_comm]
          have hsum_k : ∀ k ∈ Finset.range (Kmax + 1),
              ∑ Y : ZMod (3 ^ n), (μ_EkBk k Y - μ_EBk k Y) ≤
                ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
                    (∑ i : Fin n, ((t i).val + 1)) = S ∧ ¬ E t ∧ B_k k t),
                  geomTupleWeight t := by
            intro k hk
            simp_rw [hdiff_eq k hk]
            have hfib :
                ∑ Y : ZMod (3 ^ n),
                  ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
                      (∑ i : Fin n, ((t i).val + 1)) = S ∧
                      syrPrefixMod n t = Y ∧ E_k k t ∧ ¬ E t ∧ B_k k t),
                    geomTupleWeight t =
                ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
                    (∑ i : Fin n, ((t i).val + 1)) = S ∧ E_k k t ∧ ¬ E t ∧ B_k k t),
                  geomTupleWeight t := by
              rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ n))))
                (g := syrPrefixMod n) (fun _ _ => Finset.mem_univ _)]
              apply Finset.sum_congr rfl; intro Y _
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
            rw [hfib]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; tauto
            · intro t _ _; exact geomTupleWeight_nonneg t
          refine le_trans (Finset.sum_le_sum hsum_k) ?_
          rw [← Finset.sum_biUnion]
          · apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro t ht
              rcases Finset.mem_biUnion.mp ht with ⟨_, _, ht'⟩
              have h := (Finset.mem_filter.mp ht').2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩
            · intro t _ _; exact geomTupleWeight_nonneg t
          · intro k₁ _ k₂ _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro t ht1 ht2
            exact hBk_disj k₁ k₂ hne t
              ⟨(Finset.mem_filter.mp ht1).2.2.2, (Finset.mem_filter.mp ht2).2.2.2⟩
        linarith
      have h1 : osc3 m n hmn W_fun ≤ osc3 m n hmn μ_E + osc3 m n hmn μ_notE := by
        rw [hsplit_E]; exact osc3_add_le hmn μ_E μ_notE
      have h2 : osc3 m n hmn μ_E ≤
          osc3 m n hmn (fun Y => ∑ k ∈ Finset.range (Kmax + 1), μ_EkBk k Y) + osc3 m n hmn μ_diff := by
        rw [hμ_E_rew]; exact osc3_sub_le hmn _ _
      have h3 := osc3_sum_le (Finset.range (Kmax + 1)) hmn μ_EkBk
      linarith
    -- Bound each `osc3 m n hmn (μ_EkBk k)` via `l`-slicing + `single_kl_osc3_sum_le`
    have hEkBk_bound : ∀ k ∈ Finset.range (Kmax + 1),
        osc3 m n hmn (μ_EkBk k) ≤ (2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) := by
      intro k hk_mem
      have hk_le : k ≤ Kmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      have hk_lt_n : k + 1 < n := by dsimp only [Kmax] at hk_le; omega
      have hnm_k_lt : n - m + (k + 1) < n := by dsimp only [Kmax] at hk_le; omega
      have hd_ge_n25 : n ≤ 25 * (n - (k + 1) - (n - m)) := by dsimp only [Kmax] at hk_le; omega
      let L0 : ℕ := ⌊T⌋₊
      have hl_range : ∀ t : Fin n → Fin S, E_k k t → B_k k t →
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
          push_cast at hhi hsq; nlinarith only [hhi, hsq, hCA_nn]
        have hl_gt_L0 : L0 + 1 ≤ tupleSliceSum t 0 (k + 1) := by
          have hL0_le : (L0 : ℝ) ≤ T := Nat.floor_le (le_of_lt hT_pos)
          have hlt : (L0 : ℝ) < ((tupleSliceSum t 0 (k + 1) : ℕ) : ℝ) := lt_of_le_of_lt hL0_le hBk.2
          have hlt_nat : L0 < tupleSliceSum t 0 (k + 1) := by exact_mod_cast hlt
          omega
        have hl_le_L0n : tupleSliceSum t 0 (k + 1) ≤ L0 + n := by
          have hL0_gt : T - 1 < (L0 : ℝ) := Nat.sub_one_lt_floor T
          have hsmall_n : (2 : ℝ) + 2 * (C_A : ℝ) * Real.log (n : ℝ) + 1 ≤ (n : ℝ) := by
            have hCA_R : (30 : ℝ) ≤ (C_A : ℝ) := by exact_mod_cast hCA_30
            have hCA_le : 2 * (C_A : ℝ) ≤ 3 * ((C_A : ℝ) ^ 2) + (C_A : ℝ) + 4 := by nlinarith only [hCA_R]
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
      let goodPre (l : ℕ) (t_pre : Fin (k + 1) → Fin S) : Prop :=
        (∀ i j : ℕ, i < j → j ≤ k + 1 →
          |((tupleSliceSum t_pre i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| ≤
            (C_A : ℝ) * (Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ))) ∧
        ((tupleSliceSum t_pre 0 k : ℕ) : ℝ) ≤ T ∧
        T < ((tupleSliceSum t_pre 0 (k + 1) : ℕ) : ℝ) ∧
        tupleSliceSum t_pre 0 (k + 1) = l
      let g_kl (l : ℕ) (Y : ZMod (3 ^ n)) : ℝ :=
        ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin S =>
            (∑ i : Fin n, ((t i).val + 1)) = S ∧
            syrPrefixMod n t = Y ∧ goodPre l (fun i => t ⟨i.val, by omega⟩)),
          geomTupleWeight t
      have hslice_pre : ∀ (t : Fin n → Fin S) (i j : ℕ), j ≤ k + 1 →
          tupleSliceSum (fun r : Fin (k + 1) => t ⟨r.val, by omega⟩) i j = tupleSliceSum t i j := by
        intro t i j hj
        unfold tupleSliceSum
        refine Finset.sum_bij (fun (r : Fin (k + 1)) _ => (⟨r.val, by omega⟩ : Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
        · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨⟨r.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, Fin.ext rfl⟩
      have hμ_l_sum : μ_EkBk k = fun Y => ∑ l ∈ Finset.Icc (L0 + 1) (L0 + n), g_kl l Y := by
        funext Y; dsimp only [μ_EkBk, g_kl]
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · rintro ⟨hS, hY, hEk, hBk⟩
            refine ⟨tupleSliceSum t 0 (k + 1), hl_range t hEk hBk, hS, hY, ?_⟩
            refine ⟨fun i j hij hjk => ?_, ?_, ?_, ?_⟩
            · rw [hslice_pre t i j hjk]; exact hEk i j hij hjk
            · rw [hslice_pre t 0 k (Nat.le_succ k)]; exact hBk.1
            · rw [hslice_pre t 0 (k + 1) le_rfl]; exact hBk.2
            · exact hslice_pre t 0 (k + 1) le_rfl
          · rintro ⟨l, _, hS, hY, hgp, hBk1, hBk2, _⟩
            refine ⟨hS, hY, fun i j hij hjk => ?_, ?_, ?_⟩
            · have := hgp i j hij hjk; rwa [hslice_pre t i j hjk] at this
            · rwa [hslice_pre t 0 k (Nat.le_succ k)] at hBk1
            · rwa [hslice_pre t 0 (k + 1) le_rfl] at hBk2
        · intro l₁ _ l₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro t ht1 ht2
          have h1 := (Finset.mem_filter.mp ht1).2.2.2.2.2.2
          have h2 := (Finset.mem_filter.mp ht2).2.2.2.2.2.2
          exact hne (h1.symm.trans h2)
      have hg_kl_bound : ∀ l ∈ Finset.Icc (L0 + 1) (L0 + n),
          osc3 m n hmn (g_kl l) ≤ (2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) :=
        fun l _ => single_kl_osc3_sum_le hC'_pos hCA_30 rfl hm hmn hn100 hk_lt_n hnm_k_lt hd_ge_n25
          (fun θ ξ hndvd => hhf hm hmn hnm_k_lt θ ξ hndvd)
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
        (n : ℝ) * ((2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)))
            = (2 * C') * ((25 : ℝ) ^ A') * ((n : ℝ) * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) := by ring
        _ = (2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) := by rw [hmul]
    have hsum_k :
        ∑ k ∈ Finset.range (Kmax + 1), osc3 m n hmn (μ_EkBk k) ≤
          (2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A : ℝ)) := by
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
        ((Kmax + 1 : ℕ) : ℝ) * ((2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ)))
            ≤ (n : ℝ) * ((2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hK_le_n (by positivity)
        _ = (2 * C') * ((25 : ℝ) ^ A') * ((n : ℝ) * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) := by ring
        _ = (2 * C') * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A : ℝ)) := by rw [hmul]
    have hn_le_n : (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) ≤ (n : ℝ) ^ (-(A : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by push_cast; linarith)
    have hfin : osc3 m n hmn W_fun ≤ C_big * (n : ℝ) ^ (-(A : ℝ)) := by
      dsimp only [C_big]; linarith
    have hle_max : C_big ≤ max C_small C_big + 1 := by linarith [le_max_right C_small C_big]
    exact le_trans hfin (mul_le_mul_of_nonneg_right hle_max (by positivity))

end CloseRegimeSumWeight

/-!
## 5. Full-Range Sum-Conditioned Mixing (`osc3_syrCondMeasure_superpoly`)
-/

section FullRangeSumCondMixing

open scoped Classical

private theorem exp_decay_pow_le_rpow (A : ℕ) :
    ∃ Cexp : ℝ, 0 < Cexp ∧ ∀ k : ℕ, 1 ≤ k →
      (16 / 27 : ℝ) ^ k ≤ Cexp * (k : ℝ) ^ (-(A : ℝ)) := by
  let δ : ℝ := 11 / 27
  have hδ_pos : 0 < δ := by norm_num [δ]
  let Cexp : ℝ := (Nat.factorial A : ℝ) / δ ^ A
  refine ⟨Cexp, by positivity, fun k hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h16_le : (16 / 27 : ℝ) ≤ Real.exp (-δ) := by
    have h1 := Real.add_one_le_exp (-δ)
    dsimp only [δ] at h1 ⊢
    linarith
  have hpow_le : (16 / 27 : ℝ) ^ k ≤ Real.exp (-(δ * (k : ℝ))) := by
    calc
      (16 / 27 : ℝ) ^ k ≤ (Real.exp (-δ)) ^ k := pow_le_pow_left₀ (by norm_num) h16_le k
      _ = Real.exp ((k : ℝ) * (-δ)) := (Real.exp_nat_mul (-δ) k).symm
      _ = Real.exp (-(δ * (k : ℝ))) := by congr 1; ring
  have hfact := Real.pow_div_factorial_le_exp (δ * (k : ℝ)) (by positivity) A
  have hinv_exp : Real.exp (-(δ * (k : ℝ))) ≤ (Nat.factorial A : ℝ) / (δ * (k : ℝ)) ^ A := by
    rw [Real.exp_neg, div_eq_mul_inv]
    have hpos_dk : 0 < (δ * (k : ℝ)) ^ A := by positivity
    have hpos_f : 0 < (Nat.factorial A : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos A)
    have hmul : (δ * (k : ℝ)) ^ A ≤ (Nat.factorial A : ℝ) * Real.exp (δ * (k : ℝ)) := by
      have := (div_le_iff₀ hpos_f).mp hfact; linarith
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h1 : 1 ≤ ((Nat.factorial A : ℝ) * Real.exp (δ * (k : ℝ))) / (δ * (k : ℝ)) ^ A :=
      (le_div_iff₀ hpos_dk).mpr (by linarith)
    calc
      1 ≤ ((Nat.factorial A : ℝ) * Real.exp (δ * (k : ℝ))) / (δ * (k : ℝ)) ^ A := h1
      _ = (Nat.factorial A : ℝ) * ((δ * (k : ℝ)) ^ A)⁻¹ * Real.exp (δ * (k : ℝ)) := by ring
  refine le_trans hpow_le (le_trans hinv_exp ?_)
  apply le_of_eq
  rw [mul_pow, Real.rpow_neg (le_of_lt hk_pos), Real.rpow_natCast]
  dsimp only [Cexp]; ring

theorem osc3_syrCondMeasure_le_two {m n S : ℕ} (h : m ≤ n) (hpos : 0 < syrSumProb n S) :
    osc3 m n h (syrCondMeasure n S) ≤ 2 := by
  refine le_trans (osc3_le_two_mul_l1 h (syrCondMeasure n S)) ?_
  have h1 : ∑ Y : ZMod (3 ^ n), |syrCondMeasure n S Y| = 1 := by
    have heq : ∑ Y : ZMod (3 ^ n), |syrCondMeasure n S Y| = ∑ Y : ZMod (3 ^ n), syrCondMeasure n S Y :=
      Finset.sum_congr rfl (fun Y _ => abs_of_nonneg (syrCondMeasure_nonneg n S Y))
    rw [heq, sum_syrCondMeasure_eq_one hpos]
  linarith

private theorem osc3_projPush3_syrCondMeasure_le_two {a b n S : ℕ}
    (hab : a ≤ b) (hbn : b ≤ n) (hpos : 0 < syrSumProb n S) :
    osc3 a b hab (projPush3 b n hbn (syrCondMeasure n S)) ≤ 2 := by
  refine le_trans (osc3_le_two_mul_l1 hab _) ?_
  have h1 : ∑ Z : ZMod (3 ^ b), |projPush3 b n hbn (syrCondMeasure n S) Z| = 1 := by
    have heq : ∑ Z : ZMod (3 ^ b), |projPush3 b n hbn (syrCondMeasure n S) Z| =
        ∑ Z : ZMod (3 ^ b), projPush3 b n hbn (syrCondMeasure n S) Z :=
      Finset.sum_congr rfl (fun Z _ => abs_of_nonneg (projPush3_nonneg hbn (syrCondMeasure_nonneg n S) Z))
    rw [heq, sum_projPush3 hbn, sum_syrCondMeasure_eq_one hpos]
  linarith

/-- **Theorem 2 (`rpow` form)**: full-range superpolynomial fine-scale `3`-adic mixing for
`syrCondMeasure n S` uniformly over `|S - 2 n| ≤ C √n` and all `1 ≤ m ≤ n`. -/
theorem osc3_syrCondMeasure_superpoly_rpow (A : ℕ) (hA : 1 ≤ A) (C : ℝ) (hC : 0 ≤ C) :
    ∃ Cmix > 0, ∃ Nmix : ℕ, ∀ n ≥ Nmix, ∀ m, 1 ≤ m → (hmn : m ≤ n) →
      ∀ S : ℕ, |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
        osc3 m n hmn (syrCondMeasure n S) ≤ Cmix * (m : ℝ) ^ (-(A : ℝ)) := by
  obtain ⟨CA1, hCA1_pos, hcloseW⟩ := osc3_syrSumWeight_close_regime (A + 1)
  obtain ⟨Cexp, hCexp_pos, hdecay_exp⟩ := exp_decay_pow_le_rpow A
  let cC : ℝ := Real.exp (-2 * C ^ 2 - 1) / 4
  have hcC_pos : 0 < cC := by dsimp only [cC]; positivity
  let KC : ℝ := 2 / cC
  have hKC_pos : 0 < KC := div_pos (by norm_num) hcC_pos
  let C0 : ℝ := max (2 * CA1 / cC) (4 * KC * CA1 + 2 * KC * Cexp) + 1
  have hC0_pos : 0 < C0 := by positivity
  let r : ℝ := (18 / 19 : ℝ) ^ A
  have hr_lt1 : r < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  let C1 : ℝ := C0 / (1 - r)
  have hC1_pos : 0 < C1 := div_pos hC0_pos h1r_pos
  have hC0_le_C1 : C0 ≤ C1 := by
    dsimp only [C1]; rw [le_div_iff₀ h1r_pos]
    have hr_pos : 0 < r := pow_pos (by norm_num) A
    nlinarith
  let Cmix : ℝ := 2 * ((18 : ℝ) ^ A) + C1
  let Nmix : ℕ := Nat.ceil (4 * (C + 2) ^ 2) + 2
  refine ⟨Cmix, by positivity, Nmix, fun n hn m hm hmn S hwin => ?_⟩
  have hn_big : 4 * (C + 2) ^ 2 + 1 ≤ (n : ℝ) := by
    have hceil : 4 * (C + 2) ^ 2 ≤ ((Nat.ceil (4 * (C + 2) ^ 2) : ℕ) : ℝ) := Nat.le_ceil _
    have hnR : ((Nat.ceil (4 * (C + 2) ^ 2) + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at hnR; linarith
  have hn_ge2 : 2 ≤ n := by dsimp only [Nmix] at hn; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_lb : cC / Real.sqrt (n : ℝ) ≤ syrSumProb n S := by
    have h := syrSumProb_ge_of_window hC hn_big hwin
    dsimp only [cC]; convert h using 1; ring
  have hp_pos : 0 < syrSumProb n S := lt_of_lt_of_le (by positivity) hp_lb
  have hinv_p_le : (syrSumProb n S)⁻¹ ≤ Real.sqrt (n : ℝ) / cC := by
    have h1 := inv_anti₀ (by positivity : 0 < cC / Real.sqrt (n : ℝ)) hp_lb
    rwa [inv_div] at h1
  -- Key two-regime single close-step bound on `projPush3 k n hkn (syrCondMeasure n S)`
  have hclose_step : ∀ {k' k : ℕ}, 1 ≤ k' → (hk'k : k' ≤ k) → (hkn : k ≤ n) → 9 * k ≤ 10 * k' →
      osc3 k' k hk'k (projPush3 k n hkn (syrCondMeasure n S)) ≤ C0 * (k' : ℝ) ^ (-(A : ℝ)) := by
    intro k' k hk' hk'k hkn h9k
    have hk : 1 ≤ k := le_trans hk' hk'k
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hproj_eq : projPush3 k n hkn (syrCondMeasure n S) =
        fun Z => (syrSumProb n S)⁻¹ *
          ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - k) (S - S2) * syrSumWeight k S2 Z := by
      funext Z
      unfold syrCondMeasure
      rw [projPush3_div hkn, projThreePow_syrSumWeight hk hkn S Z, div_eq_inv_mul]
    have hosc_sum :
        osc3 k' k hk'k (projPush3 k n hkn (syrCondMeasure n S)) ≤
          (syrSumProb n S)⁻¹ *
            ∑ S2 ∈ Finset.range (S + 1),
              syrSumProb (n - k) (S - S2) * osc3 k' k hk'k (syrSumWeight k S2) := by
      rw [hproj_eq, osc3_smul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hp_pos))]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hp_pos))
      refine le_trans (osc3_sum_le (Finset.range (S + 1)) hk'k
        (fun S2 Z => syrSumProb (n - k) (S - S2) * syrSumWeight k S2 Z)) ?_
      apply Finset.sum_le_sum; intro S2 _
      rw [osc3_smul, abs_of_nonneg (syrSumProb_nonneg _ _)]
    have hk_to_k' : (k : ℝ) ^ (-(A : ℝ)) ≤ (k' : ℝ) ^ (-(A : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hk'_pos (by exact_mod_cast hk'k)
        (by linarith [Nat.cast_nonneg (α := ℝ) A])
    have hk_mul_pow : (k : ℝ) * (k : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) = (k : ℝ) ^ (-(A : ℝ)) := by
      rw [show (k : ℝ) * (k : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) =
            (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add hk_pos]
      congr 1; push_cast; ring
    by_cases hreg : n < 2 * k
    · -- Regime 1: `k > n / 2`
      have hsqrt_le_2k : Real.sqrt (n : ℝ) ≤ 2 * (k : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (k : ℝ))]
        apply Real.sqrt_le_sqrt
        have hnat : n ≤ 4 * k * k := by
          have hk1 : 1 ≤ k := hk
          nlinarith
        have hR : (n : ℝ) ≤ ((4 * k * k : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR; nlinarith
      have hsum_prob : ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - k) (S - S2) ≤ 1 := by
        have hrev :
            ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - k) (S - S2) =
              ∑ S1 ∈ Finset.range (S + 1), syrSumProb (n - k) S1 := by
          refine Finset.sum_bij (fun S2 _ => S - S2) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro S2 hS2; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hS2; omega)
          · intro a ha b hb hab
            have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
          · intro S1 hS1
            have := Finset.mem_range.mp hS1
            exact ⟨S - S1, Finset.mem_range.mpr (by omega), by omega⟩
        rw [hrev]
        exact sum_syrSumProb_le_one (n - k) (S + 1)
      have hstep :
          osc3 k' k hk'k (projPush3 k n hkn (syrCondMeasure n S)) ≤
            (2 * CA1 / cC) * (k : ℝ) ^ (-(A : ℝ)) := by
        refine le_trans hosc_sum ?_
        have hsum_le :
            ∑ S2 ∈ Finset.range (S + 1),
                syrSumProb (n - k) (S - S2) * osc3 k' k hk'k (syrSumWeight k S2) ≤
              CA1 * (k : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) := by
          calc
            _ ≤ ∑ S2 ∈ Finset.range (S + 1),
                  syrSumProb (n - k) (S - S2) * (CA1 * (k : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) :=
                Finset.sum_le_sum (fun S2 _ =>
                  mul_le_mul_of_nonneg_left (hcloseW k' k S2 hk' hk'k h9k) (syrSumProb_nonneg _ _))
            _ = (∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - k) (S - S2)) *
                  (CA1 * (k : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) := by rw [← Finset.sum_mul]
            _ ≤ 1 * (CA1 * (k : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_right hsum_prob (by positivity)
            _ = CA1 * (k : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) := one_mul _
        calc
          (syrSumProb n S)⁻¹ * _
              ≤ (Real.sqrt (n : ℝ) / cC) * (CA1 * (k : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) :=
                mul_le_mul hinv_p_le hsum_le (Finset.sum_nonneg (fun _ _ =>
                  mul_nonneg (syrSumProb_nonneg _ _) (osc3_nonneg _ _))) (by positivity)
          _ ≤ ((2 * (k : ℝ)) / cC) * (CA1 * (k : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hsqrt_le_2k (le_of_lt hcC_pos)) (by positivity)
          _ = (2 * CA1 / cC) * ((k : ℝ) * (k : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) := by ring
          _ = (2 * CA1 / cC) * (k : ℝ) ^ (-(A : ℝ)) := by rw [hk_mul_pow]
      have hC_le : 2 * CA1 / cC ≤ C0 := by dsimp only [C0]; linarith [le_max_left (2 * CA1 / cC) (4 * KC * CA1 + 2 * KC * Cexp)]
      exact le_trans hstep (le_trans (mul_le_mul_of_nonneg_left hk_to_k' (by positivity))
        (mul_le_mul_of_nonneg_right hC_le (by positivity)))
    · -- Regime 2: `1 ≤ k ≤ n / 2`
      push Not at hreg
      have hnk : 1 ≤ n - k := by omega
      have hratio_le : ∀ S1 : ℕ, (syrSumProb n S)⁻¹ * syrSumProb (n - k) S1 ≤ KC := by
        intro S1
        have hup := syrSumProb_le_inv_sqrt hnk S1
        have hsqrt_nk : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt ((n - k : ℕ) : ℝ) := by
          have hsq : Real.sqrt (n : ℝ) ^ 2 ≤ (2 * Real.sqrt ((n - k : ℕ) : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt (le_of_lt hn_pos), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            have hnat : n ≤ 4 * (n - k) := by omega
            have hR : (n : ℝ) ≤ ((4 * (n - k) : ℕ) : ℝ) := by exact_mod_cast hnat
            push_cast at hR; linarith
          have hnn1 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
          have hnn2 : 0 ≤ 2 * Real.sqrt ((n - k : ℕ) : ℝ) := by positivity
          nlinarith
        have hsqrt_nk_pos : 0 < Real.sqrt ((n - k : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnk)
        calc
          (syrSumProb n S)⁻¹ * syrSumProb (n - k) S1
              ≤ (Real.sqrt (n : ℝ) / cC) * (1 / Real.sqrt ((n - k : ℕ) : ℝ)) :=
                mul_le_mul hinv_p_le hup (syrSumProb_nonneg _ _) (by positivity)
          _ ≤ (2 * Real.sqrt ((n - k : ℕ) : ℝ) / cC) * (1 / Real.sqrt ((n - k : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hsqrt_nk (le_of_lt hcC_pos)) (by positivity)
          _ = KC := by
                dsimp only [KC]
                field_simp [ne_of_gt hsqrt_nk_pos, ne_of_gt hcC_pos]
      -- Split `range (S + 1)` into `S2 < 4 * k` and `4 * k ≤ S2`
      rw [Finset.mul_sum] at hosc_sum
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (S + 1)) (fun S2 => S2 < 4 * k)
        (fun S2 => (syrSumProb n S)⁻¹ * (syrSumProb (n - k) (S - S2) * osc3 k' k hk'k (syrSumWeight k S2)))).symm
      have hlow :
          ∑ S2 ∈ (Finset.range (S + 1)).filter (fun S2 => S2 < 4 * k),
              (syrSumProb n S)⁻¹ * (syrSumProb (n - k) (S - S2) * osc3 k' k hk'k (syrSumWeight k S2)) ≤
            (4 * KC * CA1) * (k : ℝ) ^ (-(A : ℝ)) := by
        have hcard : ((Finset.range (S + 1)).filter (fun S2 => S2 < 4 * k)).card ≤ 4 * k := by
          calc
            _ ≤ (Finset.range (4 * k)).card := Finset.card_le_card (fun S2 hS2 =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hS2).2)
            _ = 4 * k := Finset.card_range _
        calc
          _ ≤ ∑ _S2 ∈ (Finset.range (S + 1)).filter (fun S2 => S2 < 4 * k),
                KC * (CA1 * (k : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) := by
              apply Finset.sum_le_sum; intro S2 _
              rw [← mul_assoc]
              exact mul_le_mul (hratio_le (S - S2)) (hcloseW k' k S2 hk' hk'k h9k)
                (osc3_nonneg _ _) (le_of_lt hKC_pos)
          _ = (((Finset.range (S + 1)).filter (fun S2 => S2 < 4 * k)).card : ℝ) *
                (KC * (CA1 * (k : ℝ) ^ (-((A + 1 : ℕ) : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((4 * k : ℕ) : ℝ) * (KC * (CA1 * (k : ℝ) ^ (-((A + 1 : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = (4 * KC * CA1) * ((k : ℝ) * (k : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) := by push_cast; ring
          _ = (4 * KC * CA1) * (k : ℝ) ^ (-(A : ℝ)) := by rw [hk_mul_pow]
      have hhigh :
          ∑ S2 ∈ (Finset.range (S + 1)).filter (fun S2 => ¬ S2 < 4 * k),
              (syrSumProb n S)⁻¹ * (syrSumProb (n - k) (S - S2) * osc3 k' k hk'k (syrSumWeight k S2)) ≤
            (2 * KC * Cexp) * (k : ℝ) ^ (-(A : ℝ)) := by
        have hsub : (Finset.range (S + 1)).filter (fun S2 => ¬ S2 < 4 * k) ⊆ Finset.Icc (4 * k) S := by
          intro S2 hS2
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hS2).1
          have h2 := (Finset.mem_filter.mp hS2).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        calc
          _ ≤ ∑ S2 ∈ (Finset.range (S + 1)).filter (fun S2 => ¬ S2 < 4 * k),
                (2 * KC) * syrSumProb k S2 := by
              apply Finset.sum_le_sum; intro S2 _
              rw [← mul_assoc]
              have hosc2 : osc3 k' k hk'k (syrSumWeight k S2) ≤ 2 * syrSumProb k S2 := by
                refine le_trans (osc3_le_two_mul_l1 hk'k _) ?_
                have h1 : ∑ Z : ZMod (3 ^ k), |syrSumWeight k S2 Z| = syrSumProb k S2 := by
                  have habs : ∑ Z : ZMod (3 ^ k), |syrSumWeight k S2 Z| = ∑ Z : ZMod (3 ^ k), syrSumWeight k S2 Z :=
                    Finset.sum_congr rfl (fun Z _ => abs_of_nonneg (syrSumWeight_nonneg k S2 Z))
                  rw [habs, sum_syrSumWeight_eq_syrSumProb]
                rw [h1]
              have hm := mul_le_mul (hratio_le (S - S2)) hosc2 (osc3_nonneg _ _) (le_of_lt hKC_pos)
              linarith
          _ ≤ ∑ S2 ∈ Finset.Icc (4 * k) S, (2 * KC) * syrSumProb k S2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun S2 _ _ => mul_nonneg (by positivity) (syrSumProb_nonneg _ _))
          _ = (2 * KC) * ∑ S2 ∈ Finset.Icc (4 * k) S, syrSumProb k S2 := by rw [← Finset.mul_sum]
          _ ≤ (2 * KC) * (16 / 27 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left (syrSumProb_tail_four_mul hk S) (by positivity)
          _ ≤ (2 * KC) * (Cexp * (k : ℝ) ^ (-(A : ℝ))) :=
              mul_le_mul_of_nonneg_left (hdecay_exp k hk) (by positivity)
          _ = (2 * KC * Cexp) * (k : ℝ) ^ (-(A : ℝ)) := by ring
      have hcomb : osc3 k' k hk'k (projPush3 k n hkn (syrCondMeasure n S)) ≤
          (4 * KC * CA1 + 2 * KC * Cexp) * (k : ℝ) ^ (-(A : ℝ)) := by
        rw [hsplit] at hosc_sum; linarith
      have hC_le : 4 * KC * CA1 + 2 * KC * Cexp ≤ C0 := by
        dsimp only [C0]; linarith [le_max_right (2 * CA1 / cC) (4 * KC * CA1 + 2 * KC * Cexp)]
      exact le_trans hcomb (le_trans (mul_le_mul_of_nonneg_left hk_to_k' (by positivity))
        (mul_le_mul_of_nonneg_right hC_le (by positivity)))
  -- Geometric telescoping induction on `d = k - a` for `18 ≤ a ≤ k ≤ n`
  have hge18 : ∀ (d a k : ℕ), k - a = d → 18 ≤ a → (hak : a ≤ k) → (hkn : k ≤ n) →
      osc3 a k hak (projPush3 k n hkn (syrCondMeasure n S)) ≤ C1 * (a : ℝ) ^ (-(A : ℝ)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a k hd ha18 hak hkn
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
      by_cases hcl : 9 * k ≤ 10 * a
      · exact le_trans (hclose_step (by omega) hak hkn hcl)
          (mul_le_mul_of_nonneg_right hC0_le_C1 (by positivity))
      · let j : ℕ := 10 * a / 9
        have haj : a ≤ j := by dsimp only [j]; omega
        have ha_lt_j : a < j := by dsimp only [j]; omega
        have hjk : j ≤ k := by dsimp only [j]; omega
        have h9j : 9 * j ≤ 10 * a := by dsimp only [j]; omega
        have h19a : 19 * a ≤ 18 * j := by dsimp only [j]; omega
        have hjn : j ≤ n := le_trans hjk hkn
        have htele := osc3_telescope_general haj hjk (projPush3 k n hkn (syrCondMeasure n S))
        rw [projPush3_trans hjk hkn] at htele
        have hstep1 := hclose_step (by omega) haj hjn h9j
        have hstep2 := ih (k - j) (by omega) j k rfl (by omega) hjk hkn
        have hj_pow : (j : ℝ) ^ (-(A : ℝ)) ≤ r * (a : ℝ) ^ (-(A : ℝ)) := by
          have hj_ge : (19 / 18 : ℝ) * (a : ℝ) ≤ (j : ℝ) := by
            have hR : (19 * a : ℝ) ≤ (18 * j : ℝ) := by exact_mod_cast h19a
            linarith
          have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hj_ge
            (by linarith [Nat.cast_nonneg (α := ℝ) A] : -(A : ℝ) ≤ 0)
          have hrew : ((19 / 18 : ℝ) * (a : ℝ)) ^ (-(A : ℝ)) = r * (a : ℝ) ^ (-(A : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) (le_of_lt ha_pos), Real.rpow_neg (by norm_num),
              Real.rpow_natCast, ← inv_pow, inv_div]
          rwa [hrew] at h1
        have hcomb : C0 + C1 * r = C1 := by
          dsimp only [C1]; field_simp [ne_of_gt h1r_pos]; ring
        calc
          osc3 a k hak (projPush3 k n hkn (syrCondMeasure n S))
              ≤ osc3 j k hjk (projPush3 k n hkn (syrCondMeasure n S)) +
                  osc3 a j haj (projPush3 j n hjn (syrCondMeasure n S)) := htele
          _ ≤ C1 * (j : ℝ) ^ (-(A : ℝ)) + C0 * (a : ℝ) ^ (-(A : ℝ)) := add_le_add hstep2 hstep1
          _ ≤ C1 * (r * (a : ℝ) ^ (-(A : ℝ))) + C0 * (a : ℝ) ^ (-(A : ℝ)) :=
                add_le_add (mul_le_mul_of_nonneg_left hj_pow (le_of_lt hC1_pos)) le_rfl
          _ = (C0 + C1 * r) * (a : ℝ) ^ (-(A : ℝ)) := by ring
          _ = C1 * (a : ℝ) ^ (-(A : ℝ)) := by rw [hcomb]
  -- Finish for all `1 ≤ m ≤ n`
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  by_cases hm18 : 18 ≤ m
  · have h := hge18 (n - m) m n rfl hm18 hmn le_rfl
    rw [projPush3_refl] at h
    exact le_trans h
      (mul_le_mul_of_nonneg_right
        (by dsimp only [Cmix]; linarith [show (0 : ℝ) ≤ 2 * ((18 : ℝ) ^ A) by positivity]) (by positivity))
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
    · have h2 := osc3_syrCondMeasure_le_two hmn hp_pos
      have hle_all : 2 * ((18 : ℝ) ^ A) ≤ Cmix := by dsimp only [Cmix]; linarith
      exact le_trans h2 (le_trans h18_pow (mul_le_mul_of_nonneg_right hle_all (by positivity)))
    · have h18_le_n : 18 ≤ n := by omega
      have htele := osc3_telescope_general hm_lt18 h18_le_n (syrCondMeasure n S)
      have hpart1 := osc3_projPush3_syrCondMeasure_le_two hm_lt18 h18_le_n hp_pos
      have hpart2 := hge18 (n - 18) 18 n rfl le_rfl h18_le_n le_rfl
      rw [projPush3_refl] at hpart2
      have h18_mono : (18 : ℝ) ^ (-(A : ℝ)) ≤ (m : ℝ) ^ (-(A : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast hm_lt18)
          (by linarith [Nat.cast_nonneg (α := ℝ) A])
      have hpart2' : osc3 18 n h18_le_n (syrCondMeasure n S) ≤ C1 * (m : ℝ) ^ (-(A : ℝ)) :=
        le_trans hpart2 (mul_le_mul_of_nonneg_left h18_mono (le_of_lt hC1_pos))
      dsimp only [Cmix]; linarith

/-- **Theorem 2 (Sum-Conditioned Fine-Scale `3`-Adic Mixing)**:
for every `A ≥ 1` and `C ≥ 0`, there exist `Cmix > 0` and `Nmix : ℕ` such that for all
`n ≥ Nmix`, all `1 ≤ m ≤ n`, and all `S` with `|S - 2 n| ≤ C √n`,
`osc3 m n hmn (syrCondMeasure n S) ≤ Cmix * (m : ℝ) ^ (-(A : ℤ))`. -/
theorem osc3_syrCondMeasure_superpoly (A : ℕ) (hA : 1 ≤ A) (C : ℝ) (hC : 0 ≤ C) :
    ∃ Cmix > 0, ∃ Nmix : ℕ, ∀ n ≥ Nmix, ∀ m, 1 ≤ m → (hmn : m ≤ n) →
      ∀ S : ℕ, |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
        osc3 m n hmn (syrCondMeasure n S) ≤ Cmix * (m : ℝ) ^ (-(A : ℤ)) := by
  obtain ⟨Cmix, hCmix, Nmix, hbound⟩ := osc3_syrCondMeasure_superpoly_rpow A hA C hC
  refine ⟨Cmix, hCmix, Nmix, fun n hn m hm hmn S hwin => ?_⟩
  have h := hbound n hn m hm hmn S hwin
  have hpow : (m : ℝ) ^ (-(A : ℝ)) = (m : ℝ) ^ (-(A : ℤ)) := by
    rw [show (-(A : ℝ)) = ((-(A : ℤ) : ℤ) : ℝ) by push_cast; rfl, Real.rpow_intCast]
  rwa [← hpow]

end FullRangeSumCondMixing

end
