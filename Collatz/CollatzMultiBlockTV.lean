module

public import Collatz.TaoShiftedMixing

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Block Total-Variation i.i.d. Coupling for Collatz / Syracuse Dynamics

Building unconditionally on `Collatz.TaoShiftedMixing` using pure finite `Finset` sums and
order-theoretic `sSup` on `ℝ` (zero infinite series, zero measure-theoretic machinery, strictly
standard Lean foundations `{propext, Classical.choice, Quot.sound}`), this module breaks `4.82×`
past the classical Terras/Korec `2^S = X` barrier (`c_T = 1/(2 log 2) ≈ 0.72135`) all the way to
the full Lagarias–Weiss horizon `c < 1 / log(4/3) ≈ 3.47606` and dynamic horizon
`Y_final = exp(ω(X) √(log X log log X))`:

1. **Pure-Order i.i.d. Negative-Binomial Law (`syrSumLaw`) & Exact Vandermonde Convolution**:
   - `syrSumLaw m E` defined as `sSup` of finite-range `Finset` sums of `syrSumProb m S`.
   - Exact rational `4/3`-tilt tail bound `syrSumProb_tail_four_thirds` / `syrSumLaw_tail_four_thirds`.
   - Exact additivity `syrSumLaw_add_compl`, `syrSumProb_add`, `syrSumLaw_add_trunc`, and
     `syracuseVals_add`.
2. **Base-Case Power-Saving TV Coupling (`tv_base_dyadicOddMod3`, Lemma 5.1)**:
   - Using `S_max := ⌊(3 / 5) * log₂ X⌋` and the rational `4/3` tilt (`(27/32)^5 < 1/2`), proves
     uniform power-saving TV error `≤ 34 * X^(-1/100)` for all `0 ≤ m ≤ ⌊(1/5) log₂ X⌋`,
     `m₀ ≤ ⌊√(log X)⌋`, `Z₀ : ZMod (3 ^ m₀)`, and ALL `E : ℕ → Prop`.
3. **Single-Block Transfer, Dynamic-Horizon TV Coupling, Fixed-Horizon TV Coupling, & Donsker**:
   - `tv_one_block_step`: single-block pushforward using `S₀`-independent `m₁ = ⌊√(0.90 log X)⌋`.
   - `tv_dynamic_dyadicOddMod3` (Corollary 5.3) & `tv_fixed_horizon_dyadicOddMod3` (Theorem 5.2,
     zero exponent loss `A ↦ A` for all `0 < c < 1 / log(4/3)`).
   - `dynamic_pushforward_transfer` (Corollary 5.3b, with penultimate half-split at `17/10`).
   - `tv_donsker_fin_dim` (Theorem 5.4, finite-dimensional Donsker process coupling).
4. **Log-Orbit Approximation, Natural-Density `[1, X]` Lift, and `2^u 3^v`-AP Lift**:
   - `log_syracuseIter_eq`, `log_syracuseIter_approx`, `probDyadicOddMod3_min_orbit_ge`,
     `probDyadicOddMod3_log_orbit_approx`.
   - `tv_fixed_horizon_odd_Icc` (all odd `N ∈ [1, X]`) and `tv_fixed_horizon_ap_two_three_pow`
     (post-`u` tail TV on every `2^u 3^v`-AP `2^u * 3^v * k + b`, `Odd b`).
-/

@[expose] public section

/-!
## 1. Pure-Order `sSup` i.i.d. Negative-Binomial Law & Vandermonde Convolution
-/

section IidNegBinomLaw

open scoped Classical

/-- Partial-range i.i.d. probability `∑_{S < L, E S} p_{m, S}`. -/
noncomputable def syrSumLawTrunc (m : ℕ) (E : ℕ → Prop) (L : ℕ) : ℝ :=
  ∑ S ∈ (Finset.range L).filter E, syrSumProb m S

/-- Exact i.i.d. `Geom(1/2)^m` probability of an arbitrary predicate `E : ℕ → Prop`, defined
purely order-theoretically as `sSup` of monotone finite-range prefix sums. -/
noncomputable def syrSumLaw (m : ℕ) (E : ℕ → Prop) : ℝ :=
  sSup (Set.range (syrSumLawTrunc m E))

theorem syrSumLawTrunc_nonneg (m : ℕ) (E : ℕ → Prop) (L : ℕ) :
    0 ≤ syrSumLawTrunc m E L :=
  Finset.sum_nonneg fun S _ => syrSumProb_nonneg m S

theorem syrSumLawTrunc_le_sum_range (m : ℕ) (E : ℕ → Prop) (L : ℕ) :
    syrSumLawTrunc m E L ≤ ∑ S ∈ Finset.range L, syrSumProb m S :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun S _ _ => syrSumProb_nonneg m S)

theorem syrSumLawTrunc_le_one (m : ℕ) (E : ℕ → Prop) (L : ℕ) :
    syrSumLawTrunc m E L ≤ 1 :=
  le_trans (syrSumLawTrunc_le_sum_range m E L) (sum_syrSumProb_le_one m L)

theorem syrSumLawTrunc_mono_L (m : ℕ) (E : ℕ → Prop) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    syrSumLawTrunc m E L₁ ≤ syrSumLawTrunc m E L₂ := by
  unfold syrSumLawTrunc
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_range] at hS ⊢
    exact ⟨lt_of_lt_of_le hS.1 h, hS.2⟩
  · intro S _ _; exact syrSumProb_nonneg m S

theorem syrSumLawTrunc_mono_pred (m : ℕ) {E F : ℕ → Prop} (hEF : ∀ S, E S → F S) (L : ℕ) :
    syrSumLawTrunc m E L ≤ syrSumLawTrunc m F L := by
  unfold syrSumLawTrunc
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [Finset.mem_filter] at hS ⊢
    exact ⟨hS.1, hEF S hS.2⟩
  · intro S _ _; exact syrSumProb_nonneg m S

theorem syrSumLawTrunc_bddAbove (m : ℕ) (E : ℕ → Prop) :
    BddAbove (Set.range (syrSumLawTrunc m E)) :=
  ⟨1, by rintro _ ⟨L, rfl⟩; exact syrSumLawTrunc_le_one m E L⟩

theorem syrSumLawTrunc_le_syrSumLaw (m : ℕ) (E : ℕ → Prop) (L : ℕ) :
    syrSumLawTrunc m E L ≤ syrSumLaw m E :=
  le_csSup (syrSumLawTrunc_bddAbove m E) ⟨L, rfl⟩

theorem syrSumLaw_nonneg (m : ℕ) (E : ℕ → Prop) : 0 ≤ syrSumLaw m E :=
  le_trans (syrSumLawTrunc_nonneg m E 0) (syrSumLawTrunc_le_syrSumLaw m E 0)

theorem syrSumLaw_le_one (m : ℕ) (E : ℕ → Prop) : syrSumLaw m E ≤ 1 := by
  unfold syrSumLaw
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  exact syrSumLawTrunc_le_one m E L

theorem syrSumLaw_mono (m : ℕ) {E F : ℕ → Prop} (hEF : ∀ S, E S → F S) :
    syrSumLaw m E ≤ syrSumLaw m F := by
  unfold syrSumLaw
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  exact le_trans (syrSumLawTrunc_mono_pred m hEF L) (syrSumLawTrunc_le_syrSumLaw m F L)

theorem syrSumLaw_congr (m : ℕ) {E F : ℕ → Prop} (hEF : ∀ S, E S ↔ F S) :
    syrSumLaw m E = syrSumLaw m F :=
  le_antisymm (syrSumLaw_mono m fun S h => (hEF S).mp h)
    (syrSumLaw_mono m fun S h => (hEF S).mpr h)

theorem syrSumLaw_eq_trunc_of_bdd {m L : ℕ} {E : ℕ → Prop} (hE : ∀ S, E S → S < L) :
    syrSumLaw m E = syrSumLawTrunc m E L := by
  apply le_antisymm
  · unfold syrSumLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨M, rfl⟩
    unfold syrSumLawTrunc
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_range] at hS ⊢
      exact ⟨hE S hS.2, hS.2⟩
    · intro S _ _; exact syrSumProb_nonneg m S
  · exact syrSumLawTrunc_le_syrSumLaw m E L

theorem syrSumLaw_zero (E : ℕ → Prop) : syrSumLaw 0 E = if E 0 then 1 else 0 := by
  have hL : ∀ L : ℕ, syrSumLawTrunc 0 E L = if 0 < L ∧ E 0 then 1 else 0 := by
    intro L
    unfold syrSumLawTrunc
    by_cases h0 : 0 < L ∧ E 0
    · simp only [h0]
      rw [Finset.sum_eq_single 0]
      · simp [syrSumProb]
      · intro S _ hS0; simp [syrSumProb, hS0]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h0.1, h0.2⟩) hnot
    · simp only [h0, ↓reduceIte]
      apply Finset.sum_eq_zero; intro S hS
      by_cases hS0 : S = 0
      · subst hS0
        simp only [Finset.mem_filter, Finset.mem_range] at hS
        exact absurd hS h0
      · simp [syrSumProb, hS0]
  apply le_antisymm
  · unfold syrSumLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    rw [hL L]
    by_cases hE0 : E 0 <;> by_cases hL0 : 0 < L <;> simp [hE0, hL0]
  · have h1 := syrSumLawTrunc_le_syrSumLaw 0 E 1
    rw [hL 1] at h1
    simpa using h1

theorem syrSumLaw_trunc_sub_le (m : ℕ) (E : ℕ → Prop) (L : ℕ) :
    syrSumLaw m E - syrSumLawTrunc m E L ≤ 1 - ∑ S ∈ Finset.range L, syrSumProb m S := by
  have hle : syrSumLaw m E ≤ syrSumLawTrunc m E L + (1 - ∑ S ∈ Finset.range L, syrSumProb m S) := by
    unfold syrSumLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨M, rfl⟩
    set K := max L M
    have hM_le : syrSumLawTrunc m E M ≤ syrSumLawTrunc m E K :=
      syrSumLawTrunc_mono_L m E (le_max_right L M)
    have hsplit : syrSumLawTrunc m E K - syrSumLawTrunc m E L ≤
        (∑ S ∈ Finset.range K, syrSumProb m S) - (∑ S ∈ Finset.range L, syrSumProb m S) := by
      unfold syrSumLawTrunc
      have hsub1 : (Finset.range L).filter E ⊆ (Finset.range K).filter E := by
        intro S hS; simp only [Finset.mem_filter, Finset.mem_range] at hS ⊢
        exact ⟨lt_of_lt_of_le hS.1 (le_max_left L M), hS.2⟩
      have hsub2 : Finset.range L ⊆ Finset.range K :=
        Finset.range_mono (le_max_left L M)
      rw [← Finset.sum_sdiff hsub1, ← Finset.sum_sdiff hsub2]
      have hsdiff_sub : (Finset.range K).filter E \ (Finset.range L).filter E ⊆
          Finset.range K \ Finset.range L := by
        intro S hS
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hS ⊢
        exact ⟨hS.1.1, fun h => hS.2 ⟨h, hS.1.2⟩⟩
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub (fun S _ _ => syrSumProb_nonneg m S)
      linarith
    have hK_le1 := sum_syrSumProb_le_one m K
    linarith
  linarith

private theorem sum_two_thirds_pow_le_two (P : ℕ) :
    ∑ a : Fin P, (2 / 3 : ℝ) ^ (a.val + 1) ≤ 2 := by
  have h1 : ∑ a : Fin P, (2 / 3 : ℝ) ^ (a.val + 1) = ∑ a ∈ Finset.range P, (2 / 3 : ℝ) ^ (a + 1) :=
    Fin.sum_univ_eq_sum_range (fun a : ℕ => (2 / 3 : ℝ) ^ (a + 1)) P
  rw [h1]
  have hgeom : ∀ k : ℕ, ∑ a ∈ Finset.range k, (2 / 3 : ℝ) ^ (a + 1) = 2 * (1 - (2 / 3 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hgeom P]
  have hnn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ P := by positivity
  linarith

/-- **Exact Rational `4/3`-Tilt Tail Bound for `syrSumProb`**:
for ALL `m ≥ 1`, ALL `S_max L : ℕ`,
`∑_{S < L, S_max < S} syrSumProb m S ≤ 2 ^ m * (3 / 4) ^ (S_max + 1)`. -/
theorem syrSumProb_tail_four_thirds {m : ℕ} (hm : 1 ≤ m) (S_max L : ℕ) :
    ∑ S ∈ (Finset.range L).filter (fun S => S_max < S), syrSumProb m S ≤
      (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ (S_max + 1) := by
  set P := max L (S_max + 1)
  have hmgf :
      ∑ S ∈ Finset.range L, (4 / 3 : ℝ) ^ S * syrSumProb m S ≤ (2 : ℝ) ^ m := by
    have hterm : ∀ S ∈ Finset.range L,
        (4 / 3 : ℝ) ^ S * syrSumProb m S =
          ∑ u ∈ (Finset.univ : Finset (Fin m → Fin P)).filter
              (fun u => (∑ i : Fin m, ((u i).val + 1)) = S),
            ∏ i : Fin m, (2 / 3 : ℝ) ^ ((u i).val + 1) := by
      intro S hS
      have hSP : S ≤ P := le_trans (le_of_lt (Finset.mem_range.mp hS)) (le_max_left L (S_max + 1))
      rw [syrSumProb_eq_trunc hm hSP, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u hu
      have hsum : (∑ i : Fin m, ((u i).val + 1)) = S := (Finset.mem_filter.mp hu).2
      unfold geomTupleWeight
      rw [hsum, ← mul_pow, show (4 / 3 : ℝ) * (1 / 2 : ℝ) = (2 / 3 : ℝ) by norm_num, ← hsum,
        Finset.prod_pow_eq_pow_sum]
    rw [Finset.sum_congr rfl hterm]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin m → Fin P)).filter
        (fun u => (∑ i : Fin m, ((u i).val + 1)) < L))
      (t := Finset.range L)
      (g := fun u : Fin m → Fin P => ∑ i : Fin m, ((u i).val + 1))
      (f := fun u : Fin m → Fin P => ∏ i : Fin m, (2 / 3 : ℝ) ^ ((u i).val + 1))
      (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
    have hcongr :
        ∑ S ∈ Finset.range L,
          ∑ u ∈ (Finset.univ : Finset (Fin m → Fin P)).filter
              (fun u => (∑ i : Fin m, ((u i).val + 1)) = S),
            ∏ i : Fin m, (2 / 3 : ℝ) ^ ((u i).val + 1) =
        ∑ u ∈ (Finset.univ : Finset (Fin m → Fin P)).filter
            (fun u => (∑ i : Fin m, ((u i).val + 1)) < L),
          ∏ i : Fin m, (2 / 3 : ℝ) ^ ((u i).val + 1) := by
      rw [← hfib]
      apply Finset.sum_congr rfl; intro S hS
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hSL : S < L := Finset.mem_range.mp hS
      exact ⟨fun h => ⟨h ▸ hSL, h⟩, fun h => h.2⟩
    rw [hcongr]
    calc
      ∑ u ∈ (Finset.univ : Finset (Fin m → Fin P)).filter
            (fun u => (∑ i : Fin m, ((u i).val + 1)) < L),
          ∏ i : Fin m, (2 / 3 : ℝ) ^ ((u i).val + 1)
          ≤ ∑ u : Fin m → Fin P, ∏ i : Fin m, (2 / 3 : ℝ) ^ ((u i).val + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (∑ a : Fin P, (2 / 3 : ℝ) ^ (a.val + 1)) ^ m := by
            rw [Fintype.sum_pow]
      _ ≤ (2 : ℝ) ^ m :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (sum_two_thirds_pow_le_two P) m
  have hmarkov :
      (4 / 3 : ℝ) ^ (S_max + 1) * ∑ S ∈ (Finset.range L).filter (fun S => S_max < S), syrSumProb m S ≤
        (2 : ℝ) ^ m := by
    rw [Finset.mul_sum]
    calc
      ∑ S ∈ (Finset.range L).filter (fun S => S_max < S), (4 / 3 : ℝ) ^ (S_max + 1) * syrSumProb m S
          ≤ ∑ S ∈ (Finset.range L).filter (fun S => S_max < S), (4 / 3 : ℝ) ^ S * syrSumProb m S := by
            apply Finset.sum_le_sum; intro S hS
            have hge : S_max + 1 ≤ S := (Finset.mem_filter.mp hS).2
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hge) (syrSumProb_nonneg m S)
      _ ≤ ∑ S ∈ Finset.range L, (4 / 3 : ℝ) ^ S * syrSumProb m S :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun S _ _ => mul_nonneg (by positivity) (syrSumProb_nonneg m S))
      _ ≤ (2 : ℝ) ^ m := hmgf
  have hinv : (3 / 4 : ℝ) ^ (S_max + 1) * (4 / 3 : ℝ) ^ (S_max + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hmarkov (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (S_max + 1))
  calc
    ∑ S ∈ (Finset.range L).filter (fun S => S_max < S), syrSumProb m S
        = ((3 / 4 : ℝ) ^ (S_max + 1) * (4 / 3 : ℝ) ^ (S_max + 1)) *
            ∑ S ∈ (Finset.range L).filter (fun S => S_max < S), syrSumProb m S := by rw [hinv, one_mul]
    _ = (3 / 4 : ℝ) ^ (S_max + 1) *
          ((4 / 3 : ℝ) ^ (S_max + 1) * ∑ S ∈ (Finset.range L).filter (fun S => S_max < S), syrSumProb m S) := by ring
    _ ≤ (3 / 4 : ℝ) ^ (S_max + 1) * (2 : ℝ) ^ m := hmul
    _ = (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ (S_max + 1) := by ring

theorem syrSumLaw_tail_four_thirds {m : ℕ} (hm : 1 ≤ m) (S_max : ℕ) :
    syrSumLaw m (fun S => S_max < S) ≤ (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ (S_max + 1) := by
  unfold syrSumLaw
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  unfold syrSumLawTrunc
  convert syrSumProb_tail_four_thirds hm S_max L using 2
  ext S; simp

theorem one_sub_sum_syrSumProb_le_four_thirds {m : ℕ} (hm : 1 ≤ m) (S_max : ℕ) :
    1 - ∑ S ∈ Finset.range (S_max + 1), syrSumProb m S ≤
      (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ (S_max + 1) := by
  -- Use `syrSumProb_two_sided_chernoff` for arbitrarily large `L` to pass from `Finset.range L` to `1`.
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 * (Real.exp (-((6 * (K : ℝ) * (m : ℝ)) ^ 2 / (12 * (m : ℝ)))) +
      Real.exp (-((6 * (K : ℝ) * (m : ℝ)) / 6))) ≤ ε := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    obtain ⟨K, hK⟩ := exists_nat_gt (Real.log (4 / ε) + 1)
    refine ⟨max K 1, ?_⟩
    set K' := max K 1
    have hK'1 : (1 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast le_max_right K 1
    have hK'_gt : Real.log (4 / ε) < (K' : ℝ) := by
      have : (K : ℝ) ≤ (K' : ℝ) := by exact_mod_cast le_max_left K 1
      linarith
    have h1 : Real.exp (-(K' : ℝ)) ≤ ε / 4 := by
      have hpos : 0 < 4 / ε := by positivity
      have hexp := Real.exp_lt_exp.mpr (show -(K' : ℝ) < -Real.log (4 / ε) by linarith)
      rw [Real.exp_neg (Real.log (4 / ε)), Real.exp_log hpos, inv_div] at hexp
      exact le_of_lt hexp
    have h2 : Real.exp (-((6 * (K' : ℝ) * (m : ℝ)) / 6)) ≤ Real.exp (-(K' : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have h3 : Real.exp (-((6 * (K' : ℝ) * (m : ℝ)) ^ 2 / (12 * (m : ℝ)))) ≤ Real.exp (-(K' : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have heq : (6 * (K' : ℝ) * (m : ℝ)) ^ 2 / (12 * (m : ℝ)) = 3 * (K' : ℝ) ^ 2 * (m : ℝ) := by
        field_simp [ne_of_gt hm_pos]; ring
      rw [heq]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    linarith
  set lam : ℝ := 6 * (K : ℝ) * (m : ℝ)
  set L : ℕ := max (S_max + 1) (⌊2 * (m : ℝ) + lam⌋₊ + 1)
  have hL_gt : 2 * (m : ℝ) + lam < (L : ℝ) := by
    have h1 : 2 * (m : ℝ) + lam < (⌊2 * (m : ℝ) + lam⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((⌊2 * (m : ℝ) + lam⌋₊ + 1 : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    push_cast at h2; linarith
  have hch := syrSumProb_two_sided_chernoff (M := L) hm (by positivity : 0 ≤ lam) hL_gt
  have hsum_L : 1 - ∑ S ∈ Finset.range L, syrSumProb m S ≤ ε := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun S : ℕ => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam) (Finset.range L))
      (fun S _ _ => syrSumProb_nonneg m S)
    linarith
  have hsplit : ∑ S ∈ Finset.range L, syrSumProb m S =
      (∑ S ∈ Finset.range (S_max + 1), syrSumProb m S) +
      ∑ S ∈ (Finset.range L).filter (fun S => S_max < S), syrSumProb m S := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range L) (fun S => S ≤ S_max)]
    congr 1
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext S; simp only [Finset.mem_filter, Finset.mem_range]; have : S_max + 1 ≤ L := le_max_left _ _; omega
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext S; simp only [Finset.mem_filter, Finset.mem_range, not_le]
  have htail := syrSumProb_tail_four_thirds hm S_max L
  linarith

theorem syrSumLaw_true (m : ℕ) : syrSumLaw m (fun _ => True) = 1 := by
  by_cases hm0 : m = 0
  · subst hm0; simp [syrSumLaw_zero]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    apply le_antisymm (syrSumLaw_le_one m _)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨S_max, hS⟩ : ∃ S_max : ℕ, (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ (S_max + 1) ≤ ε := by
      have h34_lt : (3 / 4 : ℝ) < 1 := by norm_num
      have hlim : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ (k + 1)) Filter.atTop (nhds 0) := by
        have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) h34_lt
        have h2 := h1.comp (Filter.tendsto_add_atTop_nat 1)
        simpa using h2.const_mul ((2 : ℝ) ^ m)
      rcases (Metric.tendsto_atTop.mp hlim ε hε) with ⟨S_max, hS⟩
      have hS0 := hS S_max le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hS0
      exact ⟨S_max, le_of_lt hS0⟩
    have h1 := one_sub_sum_syrSumProb_le_four_thirds hm S_max
    have h2 : ∑ S ∈ Finset.range (S_max + 1), syrSumProb m S = syrSumLawTrunc m (fun _ => True) (S_max + 1) := by
      unfold syrSumLawTrunc; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext S; simp
    have h3 := syrSumLawTrunc_le_syrSumLaw m (fun _ => True) (S_max + 1)
    linarith

theorem syrSumLaw_add_compl (m : ℕ) (E : ℕ → Prop) :
    syrSumLaw m E + syrSumLaw m (fun S => ¬ E S) = 1 := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨L₁, hL₁⟩ : ∃ L₁, syrSumLaw m E - ε / 2 < syrSumLawTrunc m E L₁ := by
      have hlt := lt_csSup_iff (syrSumLawTrunc_bddAbove m E) (Set.range_nonempty _) |>.mp
        (show syrSumLaw m E - ε / 2 < syrSumLaw m E by linarith)
      rcases hlt with ⟨_, ⟨L₁, rfl⟩, h⟩; exact ⟨L₁, h⟩
    obtain ⟨L₂, hL₂⟩ : ∃ L₂, syrSumLaw m (fun S => ¬ E S) - ε / 2 < syrSumLawTrunc m (fun S => ¬ E S) L₂ := by
      have hlt := lt_csSup_iff (syrSumLawTrunc_bddAbove m (fun S => ¬ E S)) (Set.range_nonempty _) |>.mp
        (show syrSumLaw m (fun S => ¬ E S) - ε / 2 < syrSumLaw m (fun S => ¬ E S) by linarith)
      rcases hlt with ⟨_, ⟨L₂, rfl⟩, h⟩; exact ⟨L₂, h⟩
    set L := max L₁ L₂
    have h1 : syrSumLawTrunc m E L₁ ≤ syrSumLawTrunc m E L := syrSumLawTrunc_mono_L m E (le_max_left _ _)
    have h2 : syrSumLawTrunc m (fun S => ¬ E S) L₂ ≤ syrSumLawTrunc m (fun S => ¬ E S) L :=
      syrSumLawTrunc_mono_L m _ (le_max_right _ _)
    have hsum : syrSumLawTrunc m E L + syrSumLawTrunc m (fun S => ¬ E S) L =
        ∑ S ∈ Finset.range L, syrSumProb m S := by
      unfold syrSumLawTrunc
      convert Finset.sum_filter_add_sum_filter_not (Finset.range L) E (syrSumProb m) using 2
      apply Finset.sum_congr _ (fun _ _ => rfl); ext S; simp
    have hle1 := sum_syrSumProb_le_one m L
    linarith
  · rw [← syrSumLaw_true m]
    unfold syrSumLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    have hsplit : syrSumLawTrunc m (fun _ => True) L =
        syrSumLawTrunc m E L + syrSumLawTrunc m (fun S => ¬ E S) L := by
      unfold syrSumLawTrunc
      trans (∑ S ∈ Finset.range L, syrSumProb m S)
      · refine Finset.sum_congr ?_ (fun _ _ => rfl); ext S; simp
      · convert (Finset.sum_filter_add_sum_filter_not (Finset.range L) E (syrSumProb m)).symm using 2
        refine Finset.sum_congr ?_ (fun _ _ => rfl); ext S; simp
    rw [hsplit]
    exact add_le_add (syrSumLawTrunc_le_syrSumLaw m E L) (syrSumLawTrunc_le_syrSumLaw m _ L)

theorem syrSumLaw_tail_eq_one_sub (m L : ℕ) :
    syrSumLaw m (fun S => L ≤ S) = 1 - ∑ S ∈ Finset.range L, syrSumProb m S := by
  have h1 := syrSumLaw_add_compl m (fun S => S < L)
  have h2 : syrSumLaw m (fun S => S < L) = ∑ S ∈ Finset.range L, syrSumProb m S := by
    rw [syrSumLaw_eq_trunc_of_bdd (L := L) (fun _ h => h)]
    unfold syrSumLawTrunc; refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S; simp
  have h3 : syrSumLaw m (fun S => ¬ S < L) = syrSumLaw m (fun S => L ≤ S) :=
    syrSumLaw_congr m fun S => not_lt
  linarith

/-- **Exact Vandermonde Convolution for `syrSumProb`**:
`p_{n₀ + m', S} = ∑_{S₀ = 0}^S p_{n₀, S₀} * p_{m', S - S₀}` for ALL `n₀ m' S : ℕ`. -/
theorem syrSumProb_add (n₀ m' S : ℕ) :
    syrSumProb (n₀ + m') S = ∑ S₀ ∈ Finset.range (S + 1), syrSumProb n₀ S₀ * syrSumProb m' (S - S₀) := by
  by_cases hn₀ : n₀ = 0
  · subst hn₀
    rw [zero_add, Finset.sum_eq_single 0]
    · simp [syrSumProb]
    · intro S₀ _ hne; simp [syrSumProb, hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos S)) hnot
  · by_cases hm' : m' = 0
    · subst hm'
      rw [add_zero, Finset.sum_eq_single S]
      · simp [syrSumProb]
      · intro S₀ hS₀ hne
        have hlt : S₀ < S := by have := Finset.mem_range.mp hS₀; omega
        have hsub : S - S₀ ≠ 0 := by omega
        simp [syrSumProb, hsub]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self S)) hnot
    · have hn1 : 1 ≤ n₀ := Nat.pos_of_ne_zero hn₀
      have hm1 : 1 ≤ m' := Nat.pos_of_ne_zero hm'
      have hnm1 : 1 ≤ n₀ + m' := by omega
      rw [syrSumProb_eq_trunc hnm1 (le_refl S)]
      let e : (Fin (n₀ + m') → Fin S) ≃ (Fin n₀ → Fin S) × (Fin m' → Fin S) :=
        { toFun := fun u => (fun i => u ⟨i.val, by omega⟩, fun j => u ⟨n₀ + j.val, by omega⟩)
          invFun := fun p r =>
            if h : r.val < n₀ then p.1 ⟨r.val, h⟩ else p.2 ⟨r.val - n₀, by omega⟩
          left_inv := fun u => by
            funext r; dsimp only; split_ifs with h
            · rfl
            · congr 1; exact Fin.ext (by dsimp only; omega)
          right_inv := fun ⟨p1, p2⟩ => by
            ext i
            · dsimp only; simp [i.isLt]
            · dsimp only
              have hnot : ¬ (n₀ + i.val < n₀) := by omega
              simp only [hnot, ↓reduceDIte]
              exact congrArg (fun j => (p2 j).val) (Fin.ext (Nat.add_sub_cancel_left n₀ i.val)) }
      have hsum_split : ∀ u : Fin (n₀ + m') → Fin S,
          (∑ r : Fin (n₀ + m'), ((u r).val + 1)) =
            (∑ i : Fin n₀, (((e u).1 i).val + 1)) + (∑ j : Fin m', (((e u).2 j).val + 1)) := by
        intro u
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n₀ + m')))
          (fun r => r.val < n₀) (fun r => (u r).val + 1)).symm
        rw [hpart]; congr 1
        · symm
          refine Finset.sum_bij (fun (i : Fin n₀) _ => (⟨i.val, by omega⟩ : Fin (n₀ + m'))) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
          · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin (n₀ + m') → ℕ) hab)
          · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · symm
          refine Finset.sum_bij (fun (j : Fin m') _ => (⟨n₀ + j.val, by omega⟩ : Fin (n₀ + m'))) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
          · intro a _ b _ hab; exact Fin.ext (by have := congrArg (Fin.val : Fin (n₀ + m') → ℕ) hab; dsimp only at this; omega)
          · intro r hr
            have hge : n₀ ≤ r.val := not_lt.mp (Finset.mem_filter.mp hr).2
            exact ⟨⟨r.val - n₀, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
      have hwt_split : ∀ u : Fin (n₀ + m') → Fin S,
          geomTupleWeight u = geomTupleWeight (e u).1 * geomTupleWeight (e u).2 := by
        intro u; unfold geomTupleWeight; rw [hsum_split u, pow_add]
      have hreidx :
          ∑ u ∈ (Finset.univ : Finset (Fin (n₀ + m') → Fin S)).filter
              (fun u => (∑ r : Fin (n₀ + m'), ((u r).val + 1)) = S),
            geomTupleWeight u =
          ∑ p : (Fin n₀ → Fin S) × (Fin m' → Fin S),
            if (∑ i : Fin n₀, ((p.1 i).val + 1)) + (∑ j : Fin m', ((p.2 j).val + 1)) = S then
              geomTupleWeight p.1 * geomTupleWeight p.2
            else 0 := by
        rw [Finset.sum_filter]
        refine Fintype.sum_equiv e _ _ fun u => ?_
        rw [hsum_split u, hwt_split u]
      rw [hreidx, Fintype.sum_prod_type]
      have hfib_S0 :
          ∑ p1 : Fin n₀ → Fin S, ∑ p2 : Fin m' → Fin S,
              (if (∑ i : Fin n₀, ((p1 i).val + 1)) + (∑ j : Fin m', ((p2 j).val + 1)) = S then
                geomTupleWeight p1 * geomTupleWeight p2 else 0) =
          ∑ S₀ ∈ Finset.range (S + 1),
            (∑ p1 ∈ (Finset.univ : Finset (Fin n₀ → Fin S)).filter
                (fun p1 => (∑ i : Fin n₀, ((p1 i).val + 1)) = S₀), geomTupleWeight p1) *
            (∑ p2 ∈ (Finset.univ : Finset (Fin m' → Fin S)).filter
                (fun p2 => (∑ j : Fin m', ((p2 j).val + 1)) = S - S₀), geomTupleWeight p2) := by
        have hstep : ∀ p1 : Fin n₀ → Fin S,
            (∑ p2 : Fin m' → Fin S,
              if (∑ i : Fin n₀, ((p1 i).val + 1)) + (∑ j : Fin m', ((p2 j).val + 1)) = S then
                geomTupleWeight p1 * geomTupleWeight p2 else 0) =
            ∑ S₀ ∈ Finset.range (S + 1),
              if (∑ i : Fin n₀, ((p1 i).val + 1)) = S₀ then
                geomTupleWeight p1 *
                  ∑ p2 ∈ (Finset.univ : Finset (Fin m' → Fin S)).filter
                    (fun p2 => (∑ j : Fin m', ((p2 j).val + 1)) = S - S₀), geomTupleWeight p2
              else 0 := by
          intro p1
          by_cases hle : (∑ i : Fin n₀, ((p1 i).val + 1)) ≤ S
          · rw [Finset.sum_ite_eq (Finset.range (S + 1)) (∑ i : Fin n₀, ((p1 i).val + 1))]
            have hmem : (∑ i : Fin n₀, ((p1 i).val + 1)) ∈ Finset.range (S + 1) :=
              Finset.mem_range.mpr (by omega)
            simp only [hmem, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
            apply Finset.sum_congr rfl; intro p2 _
            by_cases heq : (∑ j : Fin m', ((p2 j).val + 1)) = S - ∑ i : Fin n₀, ((p1 i).val + 1)
            · have heq' : (∑ i : Fin n₀, ((p1 i).val + 1)) + (∑ j : Fin m', ((p2 j).val + 1)) = S := by omega
              simp only [heq', ↓reduceIte]; simp only [heq, ↓reduceIte]
            · have heq' : ¬ ((∑ i : Fin n₀, ((p1 i).val + 1)) + (∑ j : Fin m', ((p2 j).val + 1)) = S) := by omega
              simp only [heq', ↓reduceIte]; simp only [heq, ↓reduceIte, mul_zero]
          · have hgt : S < ∑ i : Fin n₀, ((p1 i).val + 1) := by omega
            have hlhs0 : ∀ p2 : Fin m' → Fin S,
                ¬ ((∑ i : Fin n₀, ((p1 i).val + 1)) + (∑ j : Fin m', ((p2 j).val + 1)) = S) := fun _ => by omega
            simp only [hlhs0, ↓reduceIte, Finset.sum_const_zero]
            symm; apply Finset.sum_eq_zero; intro S₀ hS₀
            have hS₀_le : S₀ ≤ S := by have := Finset.mem_range.mp hS₀; omega
            have hne : ¬ ((∑ i : Fin n₀, ((p1 i).val + 1)) = S₀) := by omega
            simp [hne]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro S₀ _
        rw [← Finset.sum_filter, ← Finset.sum_mul]
      rw [hfib_S0]
      apply Finset.sum_congr rfl; intro S₀ hS₀
      have hS₀_le : S₀ ≤ S := by have := Finset.mem_range.mp hS₀; omega
      rw [← syrSumProb_eq_trunc hn1 hS₀_le, ← syrSumProb_eq_trunc hm1 (Nat.sub_le S S₀)]

/-- **Truncated Convolution Identity for `syrSumLaw`**:
for ALL `n₀ m' L : ℕ` and ALL `E : ℕ → Prop`,
`|syrSumLaw (n₀ + m') E - ∑_{S₀ < L} syrSumProb n₀ S₀ * syrSumLaw m' (fun S₁ => E (S₀ + S₁))| ≤ 1 - ∑_{S₀ < L} syrSumProb n₀ S₀`. -/
theorem syrSumLaw_add_trunc (n₀ m' L : ℕ) (E : ℕ → Prop) :
    |syrSumLaw (n₀ + m') E -
        ∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀ * syrSumLaw m' (fun S₁ => E (S₀ + S₁))| ≤
      1 - ∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀ := by
  have hconv_M : ∀ M : ℕ, L ≤ M →
      syrSumLawTrunc (n₀ + m') E M =
        ∑ S₀ ∈ Finset.range M, syrSumProb n₀ S₀ * syrSumLawTrunc m' (fun S₁ => E (S₀ + S₁)) (M - S₀) := by
    intro M _
    unfold syrSumLawTrunc
    simp_rw [syrSumProb_add]
    have h1 :
        ∑ S ∈ (Finset.range M).filter E,
          ∑ S₀ ∈ Finset.range (S + 1), syrSumProb n₀ S₀ * syrSumProb m' (S - S₀) =
        ∑ S ∈ Finset.range M, ∑ S₀ ∈ Finset.range M,
          if E S ∧ S₀ ≤ S then syrSumProb n₀ S₀ * syrSumProb m' (S - S₀) else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro S hS
      have hSM : S < M := Finset.mem_range.mp hS
      by_cases hES : E S
      · simp only [hES, true_and, ↓reduceIte]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext S₀; simp only [Finset.mem_filter, Finset.mem_range]; omega
      · simp [hES]
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S₀ hS₀
    have hS₀M : S₀ < M := Finset.mem_range.mp hS₀
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun S _ => S - S₀) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_range] at hS ⊢
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_of_le hS.2.2]
      exact hS.2.1
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      omega
    · intro S₁ hS₁
      simp only [Finset.mem_filter, Finset.mem_range] at hS₁ ⊢
      exact ⟨S₀ + S₁, ⟨by omega, hS₁.2, by omega⟩, by omega⟩
    · intro S hS; rfl
  -- Lower bound: `∑_{S₀ < L} p_{n₀, S₀} * syrSumLaw m' (E(S₀ + ·)) ≤ syrSumLaw (n₀ + m') E`.
  have hlower :
      ∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀ * syrSumLaw m' (fun S₁ => E (S₀ + S₁)) ≤
        syrSumLaw (n₀ + m') E := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hK_each : ∀ S₀ ∈ Finset.range L,
        ∃ K : ℕ, syrSumLaw m' (fun S₁ => E (S₀ + S₁)) - ε / ((L + 1 : ℕ) : ℝ) ≤
          syrSumLawTrunc m' (fun S₁ => E (S₀ + S₁)) K := by
      intro S₀ _
      have hpos : 0 < ε / ((L + 1 : ℕ) : ℝ) := by positivity
      have hlt := (lt_csSup_iff (syrSumLawTrunc_bddAbove m' (fun S₁ => E (S₀ + S₁))) (Set.range_nonempty _)).mp
        (show syrSumLaw m' (fun S₁ => E (S₀ + S₁)) - ε / ((L + 1 : ℕ) : ℝ) <
          syrSumLaw m' (fun S₁ => E (S₀ + S₁)) by linarith)
      rcases hlt with ⟨_, ⟨K, rfl⟩, h⟩
      exact ⟨K, le_of_lt h⟩
    choose Kf hKf using hK_each
    let Kmax : ℕ := (Finset.range L).sup (fun S₀ => if h : S₀ ∈ Finset.range L then Kf S₀ h else 0)
    set M := L + Kmax
    have hM_ge : ∀ S₀ (hS₀ : S₀ ∈ Finset.range L), Kf S₀ hS₀ ≤ M - S₀ := by
      intro S₀ hS₀
      have hle : Kf S₀ hS₀ ≤ Kmax := by
        have hsup := Finset.le_sup (f := fun S₀ => if h : S₀ ∈ Finset.range L then Kf S₀ h else 0) hS₀
        simpa only [hS₀, ↓reduceDIte] using hsup
      have hS₀L : S₀ < L := Finset.mem_range.mp hS₀
      dsimp only [M]; omega
    have hstep1 :
        ∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀ * syrSumLawTrunc m' (fun S₁ => E (S₀ + S₁)) (M - S₀) ≤
          syrSumLaw (n₀ + m') E := by
      calc
        ∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀ * syrSumLawTrunc m' (fun S₁ => E (S₀ + S₁)) (M - S₀)
            ≤ ∑ S₀ ∈ Finset.range M, syrSumProb n₀ S₀ * syrSumLawTrunc m' (fun S₁ => E (S₀ + S₁)) (M - S₀) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                (fun S₀ _ _ => mul_nonneg (syrSumProb_nonneg n₀ S₀) (syrSumLawTrunc_nonneg m' _ _))
        _ = syrSumLawTrunc (n₀ + m') E M := (hconv_M M (by omega)).symm
        _ ≤ syrSumLaw (n₀ + m') E := syrSumLawTrunc_le_syrSumLaw (n₀ + m') E M
    have hstep2 :
        ∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀ * syrSumLaw m' (fun S₁ => E (S₀ + S₁)) -
          ∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀ * syrSumLawTrunc m' (fun S₁ => E (S₀ + S₁)) (M - S₀) ≤ ε := by
      rw [← Finset.sum_sub_distrib]
      calc
        ∑ S₀ ∈ Finset.range L,
            (syrSumProb n₀ S₀ * syrSumLaw m' (fun S₁ => E (S₀ + S₁)) -
              syrSumProb n₀ S₀ * syrSumLawTrunc m' (fun S₁ => E (S₀ + S₁)) (M - S₀))
            ≤ ∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀ * (ε / ((L + 1 : ℕ) : ℝ)) := by
              apply Finset.sum_le_sum; intro S₀ hS₀
              rw [← mul_sub]
              apply mul_le_mul_of_nonneg_left _ (syrSumProb_nonneg n₀ S₀)
              have h1 := hKf S₀ hS₀
              have h2 := syrSumLawTrunc_mono_L m' (fun S₁ => E (S₀ + S₁)) (hM_ge S₀ hS₀)
              linarith
        _ = (∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀) * (ε / ((L + 1 : ℕ) : ℝ)) := by rw [← Finset.sum_mul]
        _ ≤ 1 * (ε / ((L + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right (sum_syrSumProb_le_one n₀ L) (by positivity)
        _ ≤ ε := by
              rw [one_mul, div_le_iff₀ (by positivity)]
              have hge1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos L
              nlinarith
    linarith
  -- Upper bound: `syrSumLaw (n₀ + m') E ≤ ∑_{S₀ < L} p_{n₀, S₀} * syrSumLaw m' (E(S₀ + ·)) + (1 - ∑_{S₀ < L} p_{n₀, S₀})`.
  have hupper :
      syrSumLaw (n₀ + m') E ≤
        (∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀ * syrSumLaw m' (fun S₁ => E (S₀ + S₁))) +
        (1 - ∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀) := by
    unfold syrSumLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨M₀, rfl⟩
    set M := max L M₀
    calc
      syrSumLawTrunc (n₀ + m') E M₀
          ≤ syrSumLawTrunc (n₀ + m') E M := syrSumLawTrunc_mono_L (n₀ + m') E (le_max_right L M₀)
      _ = ∑ S₀ ∈ Finset.range M, syrSumProb n₀ S₀ * syrSumLawTrunc m' (fun S₁ => E (S₀ + S₁)) (M - S₀) :=
            hconv_M M (le_max_left L M₀)
      _ = (∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀ * syrSumLawTrunc m' (fun S₁ => E (S₀ + S₁)) (M - S₀)) +
          ∑ S₀ ∈ Finset.range M \ Finset.range L,
            syrSumProb n₀ S₀ * syrSumLawTrunc m' (fun S₁ => E (S₀ + S₁)) (M - S₀) := by
            rw [add_comm, Finset.sum_sdiff (Finset.range_mono (le_max_left L M₀))]
      _ ≤ (∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀ * syrSumLaw m' (fun S₁ => E (S₀ + S₁))) +
          ∑ S₀ ∈ Finset.range M \ Finset.range L, syrSumProb n₀ S₀ := by
            refine add_le_add ?_ ?_
            · apply Finset.sum_le_sum; intro S₀ _
              exact mul_le_mul_of_nonneg_left (syrSumLawTrunc_le_syrSumLaw m' _ _) (syrSumProb_nonneg n₀ S₀)
            · apply Finset.sum_le_sum; intro S₀ _
              have hle1 := syrSumLawTrunc_le_one m' (fun S₁ => E (S₀ + S₁)) (M - S₀)
              have hpnn := syrSumProb_nonneg n₀ S₀
              nlinarith
      _ = (∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀ * syrSumLaw m' (fun S₁ => E (S₀ + S₁))) +
          ((∑ S₀ ∈ Finset.range M, syrSumProb n₀ S₀) - ∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀) := by
            congr 1
            have := Finset.sum_sdiff (Finset.range_mono (le_max_left L M₀)) (f := syrSumProb n₀)
            linarith
      _ ≤ (∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀ * syrSumLaw m' (fun S₁ => E (S₀ + S₁))) +
          (1 - ∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀) := by
            have := sum_syrSumProb_le_one n₀ M; linarith
  have htail_nn : 0 ≤ 1 - ∑ S₀ ∈ Finset.range L, syrSumProb n₀ S₀ := by
    linarith [sum_syrSumProb_le_one n₀ L]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem syracuseVals_sum_add (n₀ m' N : ℕ) :
    (syracuseVals (n₀ + m') N).sum =
      (syracuseVals n₀ N).sum + (syracuseVals m' (syracuseIter n₀ N)).sum := by
  rw [syracuseVals_add, List.sum_append]

end IidNegBinomLaw

/-!
## 2. Base-Case Power-Saving Total-Variation Coupling (Lemma 5.1)
-/

section BaseCaseTV

open scoped Classical

private theorem log_three_lt_two_tv : Real.log 3 < 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have h2 : (3 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hlog := Real.log_lt_log (by norm_num) h2
  rwa [Real.log_exp] at hlog

private theorem log_two_pos_tv : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

private theorem three_pow_le_rpow_tenth {X m₀ : ℕ} (hlogX : 400 ≤ Real.log (X : ℝ))
    (hm₀ : m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊) :
    ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    by_contra h
    have hX0 : X = 0 := by
      have : (X : ℝ) ≤ 0 := not_lt.mp h
      exact_mod_cast le_antisymm this (Nat.cast_nonneg X)
    subst hX0; simp at hlogX; linarith
  have hrt : (20 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) := by
    have h := Real.sqrt_le_sqrt hlogX
    rwa [show (400 : ℝ) = (20 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hm₀R : (m₀ : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) :=
    le_trans (Nat.cast_le.mpr hm₀) (Nat.floor_le (Real.sqrt_nonneg _))
  have hsq : Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
    Real.mul_self_sqrt (by linarith)
  have hexp_le : (m₀ : ℝ) * Real.log 3 ≤ (1 / 10 : ℝ) * Real.log (X : ℝ) := by
    have h3 := log_three_lt_two_tv
    have h1 : (m₀ : ℝ) * Real.log 3 ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m₀, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
    have h2 : 2 * Real.sqrt (Real.log (X : ℝ)) ≤ (1 / 10 : ℝ) * Real.log (X : ℝ) := by nlinarith
    linarith
  have hcast : ((3 ^ m₀ : ℕ) : ℝ) = Real.exp ((m₀ : ℝ) * Real.log 3) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hcast, Real.rpow_def_of_pos hX_pos]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem two_pow_Smax_le_rpow {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 ≤ α) :
    ((2 ^ ⌊α * Real.log (X : ℝ) / Real.log 2⌋₊ : ℕ) : ℝ) ≤ (X : ℝ) ^ α := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  set S := ⌊α * Real.log (X : ℝ) / Real.log 2⌋₊
  have hS : (S : ℝ) ≤ α * Real.log (X : ℝ) / Real.log 2 := Nat.floor_le (by positivity)
  have hexp : (S : ℝ) * Real.log 2 ≤ α * Real.log (X : ℝ) := by
    have := (le_div_iff₀ log_two_pos_tv).mp hS
    linarith
  have hcast : ((2 ^ S : ℕ) : ℝ) = Real.exp ((S : ℝ) * Real.log 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hcast, Real.rpow_def_of_pos hX_pos]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem tail_four_thirds_le_rpow_neg_hundredth {X m : ℕ} (hX : 1 ≤ X)
    (hm : m ≤ ⌊(1 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊) :
    (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ (⌊(3 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ + 1) ≤
      (X : ℝ) ^ (-(1 / 100 : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  set S_max := ⌊(3 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊
  have hm_le : (m : ℝ) * Real.log 2 ≤ (1 / 5 : ℝ) * Real.log (X : ℝ) := by
    have h1 : (m : ℝ) ≤ (1 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2 :=
      le_trans (Nat.cast_le.mpr hm) (Nat.floor_le (by positivity))
    exact (le_div_iff₀ log_two_pos_tv).mp h1
  have hS_ge : (3 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2 < ((S_max + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one ((3 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2)
    push_cast; exact this
  have hlog34_neg : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hrat : (1 / 5 : ℝ) * Real.log 2 + (3 / 5 : ℝ) * Real.log (3 / 4 : ℝ) ≤ -(1 / 25 : ℝ) * Real.log 2 := by
    have hpow : ((27 / 32 : ℝ) ^ (5 : ℕ)) < 1 / 2 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, one_div, Real.log_inv] at hlog
    have h27 : Real.log (27 / 32 : ℝ) = Real.log 2 + 3 * Real.log (3 / 4 : ℝ) := by
      have h1 : (27 / 32 : ℝ) = 2 * (3 / 4 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h1, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    push_cast at hlog; rw [h27] at hlog; linarith
  have hexp_lhs :
      (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ (S_max + 1) =
        Real.exp ((m : ℝ) * Real.log 2 + ((S_max + 1 : ℕ) : ℝ) * Real.log (3 / 4 : ℝ)) := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  rw [hexp_lhs, Real.rpow_def_of_pos hX_pos]
  apply Real.exp_le_exp.mpr
  have h34_mul : ((S_max + 1 : ℕ) : ℝ) * Real.log (3 / 4 : ℝ) ≤
      ((3 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2) * Real.log (3 / 4 : ℝ) :=
    mul_le_mul_of_nonpos_right (le_of_lt hS_ge) (le_of_lt hlog34_neg)
  have hcomb :
      (1 / 5 : ℝ) * Real.log (X : ℝ) +
          ((3 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2) * Real.log (3 / 4 : ℝ) ≤
        -(1 / 25 : ℝ) * Real.log (X : ℝ) := by
    have hl2_ne : Real.log 2 ≠ 0 := ne_of_gt log_two_pos_tv
    have hrew :
        (1 / 5 : ℝ) * Real.log (X : ℝ) +
            ((3 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2) * Real.log (3 / 4 : ℝ) =
          (Real.log (X : ℝ) / Real.log 2) *
            ((1 / 5 : ℝ) * Real.log 2 + (3 / 5 : ℝ) * Real.log (3 / 4 : ℝ)) := by
      field_simp [hl2_ne]
    rw [hrew]
    calc
      (Real.log (X : ℝ) / Real.log 2) * ((1 / 5 : ℝ) * Real.log 2 + (3 / 5 : ℝ) * Real.log (3 / 4 : ℝ))
          ≤ (Real.log (X : ℝ) / Real.log 2) * (-(1 / 25 : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left hrat (div_nonneg hlogX_nn (le_of_lt log_two_pos_tv))
      _ = -(1 / 25 : ℝ) * Real.log (X : ℝ) := by field_simp [hl2_ne]
  linarith

/-- **Lemma 5.1 (`tv_base_dyadicOddMod3`) — Base-Case Power-Saving Total-Variation Coupling**:
For EVERY `X m m₀ : ℕ` with `400 ≤ Real.log (X : ℝ)`, `m ≤ ⌊(1 / 5) * log X / log 2⌋₊`,
`m₀ ≤ ⌊√(log X)⌋₊`, EVERY `Z₀ : ZMod (3 ^ m₀)`, and EVERY predicate `E : ℕ → Prop`,
`|probDyadicOddMod3 X m₀ Z₀ (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤ 34 * X^(-1/100)`. -/
theorem tv_base_dyadicOddMod3 {X m m₀ : ℕ}
    (hlogX : 400 ≤ Real.log (X : ℝ))
    (hm : m ≤ ⌊(1 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊)
    (hm₀ : m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊)
    (Z₀ : ZMod (3 ^ m₀)) (E : ℕ → Prop) :
    |probDyadicOddMod3 X m₀ Z₀ (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤
      34 * (X : ℝ) ^ (-(1 / 100 : ℝ)) := by
  have hX1 : 1 ≤ X := by
    by_contra h
    have hX0 : X = 0 := by omega
    subst hX0; simp at hlogX; linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge_e400 : Real.exp 400 ≤ (X : ℝ) := by
    have := Real.exp_le_exp.mpr hlogX; rwa [Real.exp_log hX_pos] at this
  have h3m₀_le : ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := three_pow_le_rpow_tenth hlogX hm₀
  have hX_8m : 8 * 3 ^ m₀ ≤ X := by
    have h1 : (8 : ℝ) * ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) := by
      have hX_910 : (8 : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) := by
        have h1 : (8 : ℝ) ≤ Real.exp 360 := by
          have := Real.add_one_le_exp (360 : ℝ); linarith
        have h2 : Real.exp 360 ≤ (X : ℝ) ^ (9 / 10 : ℝ) := by
          rw [Real.rpow_def_of_pos hX_pos]; apply Real.exp_le_exp.mpr; linarith
        linarith
      calc
        (8 : ℝ) * ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) :=
          mul_le_mul hX_910 h3m₀_le (by positivity) (by positivity)
        _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hcast : ((8 * 3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]; exact h1
    exact_mod_cast hcast
  have hcard_pos : 0 < (dyadicOddMod3 X m₀ Z₀).card := card_dyadicOddMod3_pos hX_8m Z₀
  -- Edge case `m = 0`: exact equality (`0 ≤ RHS`).
  by_cases hm0 : m = 0
  · subst hm0
    rw [syrSumLaw_zero]
    have hprob0 : probDyadicOddMod3 X m₀ Z₀ (fun N => E (syracuseVals 0 N).sum) = if E 0 then 1 else 0 := by
      by_cases hE0 : E 0
      · simp only [hE0, ↓reduceIte]
        rw [probDyadicOddMod3_congr X m₀ Z₀ (F := fun _ => True) (fun _ _ => by simp [syracuseVals, hE0])]
        exact probDyadicOddMod3_true hcard_pos
      · simp only [hE0, ↓reduceIte]; unfold probDyadicOddMod3
        rw [div_eq_zero_iff]; left
        rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro N hN
        have hmem := (Finset.mem_filter.mp hN).2
        simp only [syracuseVals, List.sum_nil] at hmem
        exact hE0 hmem
    rw [hprob0, sub_self, abs_zero]
    positivity
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    set S_max := ⌊(3 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊
    set ε_crt : ℝ := 16 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (X : ℝ)
    have hε_crt_le : ε_crt ≤ 16 * (X : ℝ) ^ (-(1 / 100 : ℝ)) := by
      dsimp only [ε_crt]
      have h2S : ((2 ^ S_max : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 / 5 : ℝ) :=
        two_pow_Smax_le_rpow hX1 (by norm_num)
      have hmul : ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) ≤ (X : ℝ) ^ (7 / 10 : ℝ) := by
        calc
          ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ)
              ≤ (X : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (3 / 5 : ℝ) :=
                mul_le_mul h3m₀_le h2S (by positivity) (by positivity)
          _ = (X : ℝ) ^ (7 / 10 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      have hdiv : ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (X : ℝ) ≤ (X : ℝ) ^ (-(3 / 10 : ℝ)) := by
        rw [div_le_iff₀ hX_pos]
        calc
          ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) ≤ (X : ℝ) ^ (7 / 10 : ℝ) := hmul
          _ = (X : ℝ) ^ (-(3 / 10 : ℝ)) * (X : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
          _ = (X : ℝ) ^ (-(3 / 10 : ℝ)) * (X : ℝ) := by rw [Real.rpow_one]
      have hpow_le : (X : ℝ) ^ (-(3 / 10 : ℝ)) ≤ (X : ℝ) ^ (-(1 / 100 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by norm_num)
      calc
        16 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (X : ℝ)
            = 16 * (((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (X : ℝ)) := by ring
        _ ≤ 16 * (X : ℝ) ^ (-(3 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ ≤ 16 * (X : ℝ) ^ (-(1 / 100 : ℝ)) := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
    -- For ANY predicate `F : ℕ → Prop`, bound the truncated sum `S ≤ S_max`.
    have htrunc_diff : ∀ F : ℕ → Prop,
        |probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals m N).sum ≤ S_max ∧ F (syracuseVals m N).sum) -
          syrSumLawTrunc m F (S_max + 1)| ≤ ε_crt := by
      intro F
      have hprob_sum :
          probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals m N).sum ≤ S_max ∧ F (syracuseVals m N).sum) =
            ∑ S ∈ (Finset.range (S_max + 1)).filter F,
              probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals m N).sum = S) := by
        unfold probDyadicOddMod3
        rw [← Finset.sum_div]
        congr 1
        have hdisj : Set.PairwiseDisjoint (((Finset.range (S_max + 1)).filter F) : Set ℕ)
            (fun S => (dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals m N).sum = S)) := by
          intro S₁ _ S₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro N h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hbiU :
            ((Finset.range (S_max + 1)).filter F).biUnion
                (fun S => (dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals m N).sum = S)) =
              (dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals m N).sum ≤ S_max ∧ F (syracuseVals m N).sum) := by
          ext N
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨S, ⟨hS, hFS⟩, hN, hsum⟩; exact ⟨hN, by omega, hsum ▸ hFS⟩
          · rintro ⟨hN, hle, hF⟩; exact ⟨(syracuseVals m N).sum, ⟨by omega, hF⟩, hN, rfl⟩
        have hcard_eq :
            ((dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals m N).sum ≤ S_max ∧ F (syracuseVals m N).sum)).card =
              ∑ S ∈ (Finset.range (S_max + 1)).filter F,
                ((dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals m N).sum = S)).card := by
          rw [← hbiU, Finset.card_biUnion hdisj]
        have hcardR :
            (((dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals m N).sum ≤ S_max ∧ F (syracuseVals m N).sum)).card : ℝ) =
              ∑ S ∈ (Finset.range (S_max + 1)).filter F,
                (((dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals m N).sum = S)).card : ℝ) := by
          exact_mod_cast hcard_eq
        convert hcardR using 2
        · congr 1; ext N; simp
        · congr 2; ext N; simp
      rw [hprob_sum]; unfold syrSumLawTrunc
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ S ∈ (Finset.range (S_max + 1)).filter F,
            (probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals m N).sum = S) - syrSumProb m S)|
            ≤ ∑ S ∈ (Finset.range (S_max + 1)).filter F,
                |probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals m N).sum = S) - syrSumProb m S| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ S ∈ (Finset.range (S_max + 1)).filter F,
              syrSumProb m S * ε_crt := by
              apply Finset.sum_le_sum; intro S hS
              have hSle : S ≤ S_max := by have := Finset.mem_range.mp (Finset.mem_filter.mp hS).1; omega
              refine le_trans (probDyadicOddMod3_syrSum_approx hm1 hX_8m Z₀ S) ?_
              have h2le : ((2 ^ S : ℕ) : ℝ) ≤ ((2 ^ S_max : ℕ) : ℝ) := by
                exact_mod_cast Nat.pow_le_pow_right (by decide) hSle
              dsimp only [ε_crt]
              have hfac : 16 * syrSumProb m S * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) / (X : ℝ) =
                  (16 * syrSumProb m S * ((3 ^ m₀ : ℕ) : ℝ) / (X : ℝ)) * ((2 ^ S : ℕ) : ℝ) := by ring
              have hfac2 : syrSumProb m S * (16 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (X : ℝ)) =
                  (16 * syrSumProb m S * ((3 ^ m₀ : ℕ) : ℝ) / (X : ℝ)) * ((2 ^ S_max : ℕ) : ℝ) := by ring
              rw [hfac, hfac2]
              have hp_nn : 0 ≤ 16 * syrSumProb m S * ((3 ^ m₀ : ℕ) : ℝ) / (X : ℝ) :=
                div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (syrSumProb_nonneg m S)) (by positivity))
                  (le_of_lt hX_pos)
              exact mul_le_mul_of_nonneg_left h2le hp_nn
        _ = (∑ S ∈ (Finset.range (S_max + 1)).filter F, syrSumProb m S) * ε_crt := by rw [← Finset.sum_mul]
        _ ≤ 1 * ε_crt := mul_le_mul_of_nonneg_right (syrSumLawTrunc_le_one m F (S_max + 1)) (by positivity)
        _ = ε_crt := one_mul _
    -- Bound the empirical tail `P(S_m > S_max)` via `F = fun _ => True`.
    have htail_iid : 1 - ∑ S ∈ Finset.range (S_max + 1), syrSumProb m S ≤ (X : ℝ) ^ (-(1 / 100 : ℝ)) :=
      le_trans (one_sub_sum_syrSumProb_le_four_thirds hm1 S_max) (tail_four_thirds_le_rpow_neg_hundredth hX1 hm)
    have htail_emp :
        probDyadicOddMod3 X m₀ Z₀ (fun N => S_max < (syracuseVals m N).sum) ≤
          ε_crt + (X : ℝ) ^ (-(1 / 100 : ℝ)) := by
      have h1 := htrunc_diff (fun _ => True)
      have hadd := probDyadicOddMod3_add_compl hcard_pos (fun N => (syracuseVals m N).sum ≤ S_max)
      have hcongr1 :
          probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals m N).sum ≤ S_max ∧ True) =
            probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals m N).sum ≤ S_max) :=
        probDyadicOddMod3_congr X m₀ Z₀ fun _ _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
      have hcongr2 :
          probDyadicOddMod3 X m₀ Z₀ (fun N => ¬ (syracuseVals m N).sum ≤ S_max) =
            probDyadicOddMod3 X m₀ Z₀ (fun N => S_max < (syracuseVals m N).sum) :=
        probDyadicOddMod3_congr X m₀ Z₀ fun _ _ => not_le
      have htr : syrSumLawTrunc m (fun _ => True) (S_max + 1) = ∑ S ∈ Finset.range (S_max + 1), syrSumProb m S := by
        unfold syrSumLawTrunc; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext S; simp
      rw [hcongr1, htr] at h1
      rw [hcongr2] at hadd
      linarith [(abs_le.mp h1).1]
    -- Split `probDyadicOddMod3 ... (E (S_m N))` into `≤ S_max` and `> S_max`.
    have hprob_split :
        probDyadicOddMod3 X m₀ Z₀ (fun N => E (syracuseVals m N).sum) =
          probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals m N).sum ≤ S_max ∧ E (syracuseVals m N).sum) +
          probDyadicOddMod3 X m₀ Z₀ (fun N => S_max < (syracuseVals m N).sum ∧ E (syracuseVals m N).sum) := by
      unfold probDyadicOddMod3
      rw [← add_div]
      congr 1
      have hdisj : Disjoint
          ((dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals m N).sum ≤ S_max ∧ E (syracuseVals m N).sum))
          ((dyadicOddMod3 X m₀ Z₀).filter (fun N => S_max < (syracuseVals m N).sum ∧ E (syracuseVals m N).sum)) := by
        rw [Finset.disjoint_left]
        intro N h1 h2
        have a1 := (Finset.mem_filter.mp h1).2.1
        have a2 := (Finset.mem_filter.mp h2).2.1
        omega
      have hunion :
          (dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals m N).sum ≤ S_max ∧ E (syracuseVals m N).sum) ∪
          (dyadicOddMod3 X m₀ Z₀).filter (fun N => S_max < (syracuseVals m N).sum ∧ E (syracuseVals m N).sum) =
          (dyadicOddMod3 X m₀ Z₀).filter (fun N => E (syracuseVals m N).sum) := by
        ext N; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hN, _, hE⟩ | ⟨hN, _, hE⟩) <;> exact ⟨hN, hE⟩
        · rintro ⟨hN, hE⟩
          by_cases hle : (syracuseVals m N).sum ≤ S_max
          · exact Or.inl ⟨hN, hle, hE⟩
          · exact Or.inr ⟨hN, lt_of_not_ge hle, hE⟩
      have hcard_eq :
          ((dyadicOddMod3 X m₀ Z₀).filter (fun N => E (syracuseVals m N).sum)).card =
            ((dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals m N).sum ≤ S_max ∧ E (syracuseVals m N).sum)).card +
            ((dyadicOddMod3 X m₀ Z₀).filter (fun N => S_max < (syracuseVals m N).sum ∧ E (syracuseVals m N).sum)).card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hcardR :
          (((dyadicOddMod3 X m₀ Z₀).filter (fun N => E (syracuseVals m N).sum)).card : ℝ) =
            (((dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals m N).sum ≤ S_max ∧ E (syracuseVals m N).sum)).card : ℝ) +
            (((dyadicOddMod3 X m₀ Z₀).filter (fun N => S_max < (syracuseVals m N).sum ∧ E (syracuseVals m N).sum)).card : ℝ) := by
        exact_mod_cast hcard_eq
      convert hcardR using 2
      · congr 2; ext N; simp
      · congr 2; ext N; simp
    have htail_E_nn : 0 ≤ probDyadicOddMod3 X m₀ Z₀ (fun N => S_max < (syracuseVals m N).sum ∧ E (syracuseVals m N).sum) :=
      probDyadicOddMod3_nonneg _ _ _ _
    have htail_E_le : probDyadicOddMod3 X m₀ Z₀ (fun N => S_max < (syracuseVals m N).sum ∧ E (syracuseVals m N).sum) ≤
        ε_crt + (X : ℝ) ^ (-(1 / 100 : ℝ)) :=
      le_trans (probDyadicOddMod3_mono X m₀ Z₀ fun _ _ h => h.1) htail_emp
    have hiid_sub_nn : 0 ≤ syrSumLaw m E - syrSumLawTrunc m E (S_max + 1) :=
      sub_nonneg.mpr (syrSumLawTrunc_le_syrSumLaw m E (S_max + 1))
    have hiid_sub_le : syrSumLaw m E - syrSumLawTrunc m E (S_max + 1) ≤ (X : ℝ) ^ (-(1 / 100 : ℝ)) :=
      le_trans (syrSumLaw_trunc_sub_le m E (S_max + 1)) htail_iid
    have hmid := htrunc_diff E
    rw [hprob_split]
    have hrew :
        (probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals m N).sum ≤ S_max ∧ E (syracuseVals m N).sum) +
          probDyadicOddMod3 X m₀ Z₀ (fun N => S_max < (syracuseVals m N).sum ∧ E (syracuseVals m N).sum)) -
          syrSumLaw m E =
        (probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals m N).sum ≤ S_max ∧ E (syracuseVals m N).sum) -
          syrSumLawTrunc m E (S_max + 1)) +
        (probDyadicOddMod3 X m₀ Z₀ (fun N => S_max < (syracuseVals m N).sum ∧ E (syracuseVals m N).sum) -
          (syrSumLaw m E - syrSumLawTrunc m E (S_max + 1))) := by ring
    rw [hrew]
    have habs2 :
        |probDyadicOddMod3 X m₀ Z₀ (fun N => S_max < (syracuseVals m N).sum ∧ E (syracuseVals m N).sum) -
          (syrSumLaw m E - syrSumLawTrunc m E (S_max + 1))| ≤ ε_crt + (X : ℝ) ^ (-(1 / 100 : ℝ)) := by
      have hε_nn : 0 ≤ ε_crt := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |(probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals m N).sum ≤ S_max ∧ E (syracuseVals m N).sum) -
            syrSumLawTrunc m E (S_max + 1)) +
          (probDyadicOddMod3 X m₀ Z₀ (fun N => S_max < (syracuseVals m N).sum ∧ E (syracuseVals m N).sum) -
            (syrSumLaw m E - syrSumLawTrunc m E (S_max + 1)))|
          ≤ |probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals m N).sum ≤ S_max ∧ E (syracuseVals m N).sum) -
              syrSumLawTrunc m E (S_max + 1)| +
            |probDyadicOddMod3 X m₀ Z₀ (fun N => S_max < (syracuseVals m N).sum ∧ E (syracuseVals m N).sum) -
              (syrSumLaw m E - syrSumLawTrunc m E (S_max + 1))| := abs_add_le _ _
      _ ≤ ε_crt + (ε_crt + (X : ℝ) ^ (-(1 / 100 : ℝ))) := add_le_add hmid habs2
      _ ≤ 34 * (X : ℝ) ^ (-(1 / 100 : ℝ)) := by linarith

end BaseCaseTV


/-!
## 3. Single-Block Transfer, Dynamic-Horizon & Fixed-Horizon TV Coupling, and Donsker Process
-/

section MultiBlockTV

open scoped Classical

/-- Finite-range i.i.d. expectation `∑_{S < L} p_{m, S} * v S`. -/
noncomputable def syrSumExpTrunc (m : ℕ) (v : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ S ∈ Finset.range L, syrSumProb m S * v S

/-- Pure-order `sSup` i.i.d. expectation `𝔼[v(S_m)]` for any bounded `[0, 1]` function `v : ℕ → ℝ`
(zero infinite series, zero measure-theoretic machinery). -/
noncomputable def syrSumExp (m : ℕ) (v : ℕ → ℝ) : ℝ :=
  sSup (Set.range (syrSumExpTrunc m v))

theorem syrSumExpTrunc_nonneg (m : ℕ) {v : ℕ → ℝ} (hv0 : ∀ S, 0 ≤ v S) (L : ℕ) :
    0 ≤ syrSumExpTrunc m v L :=
  Finset.sum_nonneg fun S _ => mul_nonneg (syrSumProb_nonneg m S) (hv0 S)

theorem syrSumExpTrunc_le_one (m : ℕ) {v : ℕ → ℝ} (hv1 : ∀ S, v S ≤ 1) (L : ℕ) :
    syrSumExpTrunc m v L ≤ 1 := by
  calc
    syrSumExpTrunc m v L ≤ ∑ S ∈ Finset.range L, syrSumProb m S := by
      apply Finset.sum_le_sum; intro S _
      have hp := syrSumProb_nonneg m S; have h1 := hv1 S; nlinarith
    _ ≤ 1 := sum_syrSumProb_le_one m L

theorem syrSumExpTrunc_mono_L (m : ℕ) {v : ℕ → ℝ} (hv0 : ∀ S, 0 ≤ v S) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    syrSumExpTrunc m v L₁ ≤ syrSumExpTrunc m v L₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun S _ _ => mul_nonneg (syrSumProb_nonneg m S) (hv0 S))

theorem syrSumExpTrunc_bddAbove (m : ℕ) {v : ℕ → ℝ} (hv1 : ∀ S, v S ≤ 1) :
    BddAbove (Set.range (syrSumExpTrunc m v)) :=
  ⟨1, by rintro _ ⟨L, rfl⟩; exact syrSumExpTrunc_le_one m hv1 L⟩

theorem syrSumExpTrunc_le_syrSumExp (m : ℕ) {v : ℕ → ℝ} (hv1 : ∀ S, v S ≤ 1) (L : ℕ) :
    syrSumExpTrunc m v L ≤ syrSumExp m v :=
  le_csSup (syrSumExpTrunc_bddAbove m hv1) ⟨L, rfl⟩

theorem syrSumExp_nonneg (m : ℕ) {v : ℕ → ℝ} (hv0 : ∀ S, 0 ≤ v S) (hv1 : ∀ S, v S ≤ 1) :
    0 ≤ syrSumExp m v :=
  le_trans (syrSumExpTrunc_nonneg m hv0 0) (syrSumExpTrunc_le_syrSumExp m hv1 0)

theorem syrSumExp_le_one (m : ℕ) {v : ℕ → ℝ} (hv1 : ∀ S, v S ≤ 1) :
    syrSumExp m v ≤ 1 := by
  unfold syrSumExp
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩; exact syrSumExpTrunc_le_one m hv1 L

theorem syrSumExp_zero {v : ℕ → ℝ} (hv0 : ∀ S, 0 ≤ v S) :
    syrSumExp 0 v = v 0 := by
  have hL : ∀ L : ℕ, syrSumExpTrunc 0 v L = if 0 < L then v 0 else 0 := by
    intro L; unfold syrSumExpTrunc
    by_cases h0 : 0 < L
    · simp only [h0, ↓reduceIte]
      rw [Finset.sum_eq_single 0]
      · simp [syrSumProb]
      · intro S _ hS0; simp [syrSumProb, hS0]
      · intro hnot; exact absurd (Finset.mem_range.mpr h0) hnot
    · simp only [h0, ↓reduceIte]
      have hL0 : L = 0 := by omega
      subst hL0; simp
  apply le_antisymm
  · unfold syrSumExp
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    rw [hL L]; split_ifs <;> linarith [hv0 0]
  · have hbdd : BddAbove (Set.range (syrSumExpTrunc 0 v)) := by
      refine ⟨v 0, ?_⟩
      rintro _ ⟨L, rfl⟩; rw [hL L]; split_ifs <;> linarith [hv0 0]
    have h1 := le_csSup hbdd (show syrSumExpTrunc 0 v 1 ∈ Set.range (syrSumExpTrunc 0 v) from ⟨1, rfl⟩)
    unfold syrSumExp
    simpa [hL 1] using h1

theorem syrSumExp_indicator (m : ℕ) (E : ℕ → Prop) :
    syrSumExp m (fun S => if E S then 1 else 0) = syrSumLaw m E := by
  unfold syrSumExp syrSumLaw
  congr 1; ext x; constructor
  · rintro ⟨L, rfl⟩; refine ⟨L, ?_⟩
    unfold syrSumLawTrunc syrSumExpTrunc
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro S _
    by_cases h : E S <;> simp [h]
  · rintro ⟨L, rfl⟩; refine ⟨L, ?_⟩
    unfold syrSumLawTrunc syrSumExpTrunc
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro S _
    by_cases h : E S <;> simp [h]

theorem syrSumExp_const (m : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    syrSumExp m (fun _ => c) = c := by
  have h1 : ∀ L : ℕ, syrSumExpTrunc m (fun _ => c) L = (∑ S ∈ Finset.range L, syrSumProb m S) * c := by
    intro L; unfold syrSumExpTrunc; rw [← Finset.sum_mul]
  apply le_antisymm
  · unfold syrSumExp
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩; rw [h1 L]
    have := sum_syrSumProb_le_one m L; nlinarith
  · apply le_of_forall_pos_le_add; intro ε hε
    have htrue := syrSumLaw_true m
    have hlt := (lt_csSup_iff (syrSumLawTrunc_bddAbove m (fun _ => True)) (Set.range_nonempty _)).mp
      (show 1 - ε < syrSumLaw m (fun _ => True) by linarith)
    rcases hlt with ⟨_, ⟨L, rfl⟩, hL⟩
    have htr : syrSumLawTrunc m (fun _ => True) L = ∑ S ∈ Finset.range L, syrSumProb m S := by
      unfold syrSumLawTrunc; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext S; simp
    rw [htr] at hL
    have hle := syrSumExpTrunc_le_syrSumExp m (fun _ => hc1) L
    rw [h1 L] at hle
    nlinarith

/-- Truncated convolution identity for `syrSumExp` on ANY finite subset `typS : Finset ℕ`. -/
theorem syrSumExp_add_finset (n₀ m' : ℕ) (typS : Finset ℕ) {v : ℕ → ℝ}
    (hv0 : ∀ S, 0 ≤ v S) (hv1 : ∀ S, v S ≤ 1) :
    |syrSumExp (n₀ + m') v -
        ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * syrSumExp m' (fun S₁ => v (S₀ + S₁))| ≤
      1 - ∑ S₀ ∈ typS, syrSumProb n₀ S₀ := by
  let L : ℕ := typS.sup id + 1
  have htyp_sub : typS ⊆ Finset.range L := by
    intro S₀ hS₀
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hS₀))
  have hconv_M : ∀ M : ℕ, L ≤ M →
      syrSumExpTrunc (n₀ + m') v M =
        ∑ S₀ ∈ Finset.range M, syrSumProb n₀ S₀ * syrSumExpTrunc m' (fun S₁ => v (S₀ + S₁)) (M - S₀) := by
    intro M _
    unfold syrSumExpTrunc
    simp_rw [syrSumProb_add]
    have h1 :
        ∑ S ∈ Finset.range M, (∑ S₀ ∈ Finset.range (S + 1), syrSumProb n₀ S₀ * syrSumProb m' (S - S₀)) * v S =
        ∑ S ∈ Finset.range M, ∑ S₀ ∈ Finset.range M,
          if S₀ ≤ S then syrSumProb n₀ S₀ * (syrSumProb m' (S - S₀) * v S) else 0 := by
      apply Finset.sum_congr rfl; intro S hS
      have hSM : S < M := Finset.mem_range.mp hS
      rw [Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => by ring)
      ext S₀; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S₀ hS₀
    have hS₀M : S₀ < M := Finset.mem_range.mp hS₀
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun S _ => S - S₀) ?_ ?_ ?_ ?_
    · intro S hS; simp only [Finset.mem_filter, Finset.mem_range] at hS ⊢; omega
    · intro S₁ hS₁ S₂ hS₂ heq; simp only [Finset.mem_filter] at hS₁ hS₂; omega
    · intro S₁ hS₁; simp only [Finset.mem_filter, Finset.mem_range] at hS₁ ⊢
      exact ⟨S₀ + S₁, ⟨by omega, by omega⟩, by omega⟩
    · intro S hS
      have hle : S₀ ≤ S := (Finset.mem_filter.mp hS).2
      rw [Nat.add_sub_of_le hle]
  have hlower :
      ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * syrSumExp m' (fun S₁ => v (S₀ + S₁)) ≤
        syrSumExp (n₀ + m') v := by
    apply le_of_forall_pos_le_add; intro ε hε
    have hK_each : ∀ S₀ ∈ typS,
        ∃ K : ℕ, syrSumExp m' (fun S₁ => v (S₀ + S₁)) - ε / ((typS.card + 1 : ℕ) : ℝ) ≤
          syrSumExpTrunc m' (fun S₁ => v (S₀ + S₁)) K := by
      intro S₀ _
      have hpos : 0 < ε / ((typS.card + 1 : ℕ) : ℝ) := by positivity
      have hlt := (lt_csSup_iff (syrSumExpTrunc_bddAbove m' (fun S₁ => hv1 (S₀ + S₁)))
        (Set.range_nonempty _)).mp (show syrSumExp m' (fun S₁ => v (S₀ + S₁)) -
          ε / ((typS.card + 1 : ℕ) : ℝ) < syrSumExp m' (fun S₁ => v (S₀ + S₁)) by linarith)
      rcases hlt with ⟨_, ⟨K, rfl⟩, h⟩; exact ⟨K, le_of_lt h⟩
    choose Kf hKf using hK_each
    let Kmax : ℕ := typS.sup (fun S₀ => if h : S₀ ∈ typS then Kf S₀ h else 0)
    set M := L + Kmax
    have hM_ge : ∀ S₀ (hS₀ : S₀ ∈ typS), Kf S₀ hS₀ ≤ M - S₀ := by
      intro S₀ hS₀
      have hle : Kf S₀ hS₀ ≤ Kmax := by
        have hsup := Finset.le_sup (f := fun S₀ => if h : S₀ ∈ typS then Kf S₀ h else 0) hS₀
        simpa only [hS₀, ↓reduceDIte] using hsup
      have hS₀L : S₀ < L := Finset.mem_range.mp (htyp_sub hS₀)
      dsimp only [M]; omega
    have hstep1 :
        ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * syrSumExpTrunc m' (fun S₁ => v (S₀ + S₁)) (M - S₀) ≤
          syrSumExp (n₀ + m') v := by
      calc
        ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * syrSumExpTrunc m' (fun S₁ => v (S₀ + S₁)) (M - S₀)
            ≤ ∑ S₀ ∈ Finset.range M, syrSumProb n₀ S₀ * syrSumExpTrunc m' (fun S₁ => v (S₀ + S₁)) (M - S₀) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Subset.trans htyp_sub (Finset.range_mono (by omega)))
                (fun S₀ _ _ => mul_nonneg (syrSumProb_nonneg n₀ S₀) (syrSumExpTrunc_nonneg m' (fun _ => hv0 _) _))
        _ = syrSumExpTrunc (n₀ + m') v M := (hconv_M M (by omega)).symm
        _ ≤ syrSumExp (n₀ + m') v := syrSumExpTrunc_le_syrSumExp (n₀ + m') hv1 M
    have hstep2 :
        ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * syrSumExp m' (fun S₁ => v (S₀ + S₁)) -
          ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * syrSumExpTrunc m' (fun S₁ => v (S₀ + S₁)) (M - S₀) ≤ ε := by
      rw [← Finset.sum_sub_distrib]
      calc
        ∑ S₀ ∈ typS, (syrSumProb n₀ S₀ * syrSumExp m' (fun S₁ => v (S₀ + S₁)) -
            syrSumProb n₀ S₀ * syrSumExpTrunc m' (fun S₁ => v (S₀ + S₁)) (M - S₀))
            ≤ ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * (ε / ((typS.card + 1 : ℕ) : ℝ)) := by
              apply Finset.sum_le_sum; intro S₀ hS₀
              rw [← mul_sub]
              apply mul_le_mul_of_nonneg_left _ (syrSumProb_nonneg n₀ S₀)
              have h1 := hKf S₀ hS₀
              have h2 := syrSumExpTrunc_mono_L m' (fun S₁ => hv0 (S₀ + S₁)) (hM_ge S₀ hS₀)
              linarith
        _ = (∑ S₀ ∈ typS, syrSumProb n₀ S₀) * (ε / ((typS.card + 1 : ℕ) : ℝ)) := by rw [← Finset.sum_mul]
        _ ≤ 1 * (ε / ((typS.card + 1 : ℕ) : ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg htyp_sub fun _ _ _ => syrSumProb_nonneg n₀ _)
                (sum_syrSumProb_le_one n₀ L)
        _ ≤ ε := by
              rw [one_mul, div_le_iff₀ (by positivity)]
              have h1 : (1 : ℝ) ≤ ((typS.card + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
              nlinarith
    linarith
  have hupper :
      syrSumExp (n₀ + m') v ≤
        (∑ S₀ ∈ typS, syrSumProb n₀ S₀ * syrSumExp m' (fun S₁ => v (S₀ + S₁))) +
        (1 - ∑ S₀ ∈ typS, syrSumProb n₀ S₀) := by
    unfold syrSumExp
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨M₀, rfl⟩
    set M := max L M₀
    have hsubM : typS ⊆ Finset.range M := Finset.Subset.trans htyp_sub (Finset.range_mono (le_max_left L M₀))
    calc
      syrSumExpTrunc (n₀ + m') v M₀
          ≤ syrSumExpTrunc (n₀ + m') v M := syrSumExpTrunc_mono_L (n₀ + m') hv0 (le_max_right L M₀)
      _ = ∑ S₀ ∈ Finset.range M, syrSumProb n₀ S₀ * syrSumExpTrunc m' (fun S₁ => v (S₀ + S₁)) (M - S₀) :=
            hconv_M M (le_max_left L M₀)
      _ = (∑ S₀ ∈ typS, syrSumProb n₀ S₀ * syrSumExpTrunc m' (fun S₁ => v (S₀ + S₁)) (M - S₀)) +
          ∑ S₀ ∈ Finset.range M \ typS,
            syrSumProb n₀ S₀ * syrSumExpTrunc m' (fun S₁ => v (S₀ + S₁)) (M - S₀) := by
            rw [add_comm, Finset.sum_sdiff hsubM]
      _ ≤ (∑ S₀ ∈ typS, syrSumProb n₀ S₀ * syrSumExp m' (fun S₁ => v (S₀ + S₁))) +
          ∑ S₀ ∈ Finset.range M \ typS, syrSumProb n₀ S₀ := by
            refine add_le_add ?_ ?_
            · apply Finset.sum_le_sum; intro S₀ _
              exact mul_le_mul_of_nonneg_left (syrSumExpTrunc_le_syrSumExp m' (fun _ => hv1 _) _)
                (syrSumProb_nonneg n₀ S₀)
            · apply Finset.sum_le_sum; intro S₀ _
              have hle1 := syrSumExpTrunc_le_one m' (fun S₁ => hv1 (S₀ + S₁)) (M - S₀)
              have hpnn := syrSumProb_nonneg n₀ S₀; nlinarith
      _ = (∑ S₀ ∈ typS, syrSumProb n₀ S₀ * syrSumExp m' (fun S₁ => v (S₀ + S₁))) +
          ((∑ S₀ ∈ Finset.range M, syrSumProb n₀ S₀) - ∑ S₀ ∈ typS, syrSumProb n₀ S₀) := by
            congr 1; have := Finset.sum_sdiff hsubM (f := syrSumProb n₀); linarith
      _ ≤ (∑ S₀ ∈ typS, syrSumProb n₀ S₀ * syrSumExp m' (fun S₁ => v (S₀ + S₁))) +
          (1 - ∑ S₀ ∈ typS, syrSumProb n₀ S₀) := by
            have := sum_syrSumProb_le_one n₀ M; linarith
  have htail_nn : 0 ≤ 1 - ∑ S₀ ∈ typS, syrSumProb n₀ S₀ := by
    have := le_trans (Finset.sum_le_sum_of_subset_of_nonneg htyp_sub fun _ _ _ => syrSumProb_nonneg n₀ _)
      (sum_syrSumProb_le_one n₀ L)
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Block-length ratio `β = 1 / (5 log 2) ≈ 0.288539`. -/
noncomputable def tvBeta : ℝ := (1 / 5 : ℝ) / Real.log 2

private theorem log_two_bounds_tv : (3 / 5 : ℝ) < Real.log 2 ∧ Real.log 2 < 4 / 5 := by
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  exact ⟨by linarith, by linarith⟩

private theorem tvBeta_bounds : (1 / 4 : ℝ) ≤ tvBeta ∧ tvBeta ≤ 1 / 3 := by
  unfold tvBeta
  have ⟨hlo, hhi⟩ := log_two_bounds_tv
  constructor
  · rw [le_div_iff₀ log_two_pos_tv]; linarith
  · rw [div_le_iff₀ log_two_pos_tv]; linarith

private theorem log_four_thirds_bounds_tv :
    (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) ∧ Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
  constructor
  · have he : Real.exp 1 < (4 / 3 : ℝ) ^ (4 : ℕ) := by
      have h1 := Real.exp_one_lt_d9
      norm_num at h1 ⊢; linarith
    have hlog := Real.log_lt_log (Real.exp_pos 1) he
    rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; linarith
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    linarith

private theorem log_four_thirds_pos_tv : 0 < Real.log (4 / 3 : ℝ) := by
  linarith [log_four_thirds_bounds_tv.1]

private theorem tvBeta_mul_log_four_thirds_bounds :
    (8 / 100 : ℝ) < tvBeta * Real.log (4 / 3 : ℝ) ∧
      tvBeta * Real.log (4 / 3 : ℝ) < 9 / 100 := by
  unfold tvBeta
  have h1 : (2 / 5 : ℝ) * Real.log 2 < Real.log (4 / 3 : ℝ) := by
    have hpow : (2 : ℝ) ^ (2 : ℕ) < (4 / 3 : ℝ) ^ (5 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
  have h2 : Real.log (4 / 3 : ℝ) < (3 / 7 : ℝ) * Real.log 2 := by
    have hpow : (4 / 3 : ℝ) ^ (7 : ℕ) < (2 : ℝ) ^ (3 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
  have hl2 := log_two_pos_tv
  constructor
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hl2]; linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hl2]; linarith

private theorem log_le_rpow_quarter_tv {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hpow : (x ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx_pos)]; norm_num
  have hlog : Real.log x = 4 * Real.log (x ^ (1 / 4 : ℝ)) := by
    conv_lhs => rw [← hpow]
    rw [Real.log_pow]; push_cast; ring
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ))
  linarith

private theorem exp_neg_mul_le_rpow_neg_tv (A : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x → Real.exp (-(c * x)) ≤ K * x ^ (-(A : ℝ)) := by
  by_cases hA : A = 0
  · subst hA
    refine ⟨1, by norm_num, fun x hx => ?_⟩
    rw [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA)
    refine ⟨((A : ℝ) / c) ^ A, by positivity, fun x hx => ?_⟩
    have hx_pos : 0 < x := by linarith
    have hstep : (c / (A : ℝ)) * x ≤ Real.exp ((c / (A : ℝ)) * x) := by
      have := Real.add_one_le_exp ((c / (A : ℝ)) * x); linarith
    have hpow := pow_le_pow_left₀ (by positivity) hstep A
    have hexp_eq : (Real.exp ((c / (A : ℝ)) * x)) ^ A = Real.exp (c * x) := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [ne_of_gt hA_pos]
    rw [hexp_eq, mul_pow] at hpow
    rw [Real.exp_neg, Real.rpow_neg (le_of_lt hx_pos), Real.rpow_natCast]
    have hinv := (inv_le_inv₀ (Real.exp_pos (c * x)) (by positivity)).mpr hpow
    have hrhs : ((c / (A : ℝ)) ^ A * x ^ A)⁻¹ = ((A : ℝ) / c) ^ A * (x ^ A)⁻¹ := by
      rw [mul_inv, ← inv_pow, inv_div]
    rwa [hrhs] at hinv

/-- Typical single-block valuation-sum window `typS_window A n₀`. -/
noncomputable def typSWindow (A n₀ : ℕ) : Finset ℕ :=
  let lam : ℝ := Real.sqrt (12 * ((A + 2 : ℕ) : ℝ) * Real.log (n₀ : ℝ)) * Real.sqrt (n₀ : ℝ)
  (Finset.range (⌊2 * (n₀ : ℝ) + lam⌋₊ + 1)).filter
    (fun S₀ => |(S₀ : ℝ) - 2 * (n₀ : ℝ)| ≤ lam)

/-- Uniform scale bounds on `⌊targetScale n₀ S₀ X⌋₊` across every `S₀ ∈ typSWindow A n₀`,
using the single `S₀`-independent output modulus `m₁ = ⌊√(0.90 * c_m * log X)⌋₊` (Report S Note 3). -/
private theorem typSWindow_scale_bounds (A : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρle : ρ ≤ tvBeta / 2) :
    ∃ L_sc : ℝ, 400 ≤ L_sc ∧
      ∀ {X n₀ m₀ : ℕ}, L_sc ≤ Real.log (X : ℝ) →
        ρ * Real.log (X : ℝ) ≤ (n₀ : ℝ) → (n₀ : ℝ) ≤ tvBeta * Real.log (X : ℝ) →
        m₀ ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (X : ℝ))⌋₊ →
        let c_m := min 1 (100 * ρ)
        let m₁ := ⌊Real.sqrt ((9 / 10 : ℝ) * c_m * Real.log (X : ℝ))⌋₊
        let lam := Real.sqrt (12 * ((A + 2 : ℕ) : ℝ) * Real.log (n₀ : ℝ)) * Real.sqrt (n₀ : ℝ)
        1 ≤ m₁ ∧ m₁ ≤ n₀ ∧ m₀ ^ 2 ≤ 100 * n₀ ∧ 1 ≤ n₀ ∧
        (∀ S₀ ∈ typSWindow A n₀,
          8 * 3 ^ m₀ * 2 ^ S₀ ≤ X ∧
          ((2 ^ S₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (45 / 100 : ℝ) ∧
          (9 / 10 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((⌊targetScale n₀ S₀ X⌋₊ : ℕ) : ℝ) ∧
          Real.log ((⌊targetScale n₀ S₀ X⌋₊ : ℕ) : ℝ) ≤
            (1 - (1 / 2) * ρ * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ) ∧
          m₁ ≤ ⌊Real.sqrt (c_m * Real.log ((⌊targetScale n₀ S₀ X⌋₊ : ℕ) : ℝ))⌋₊ ∧
          |Real.log ((⌊targetScale n₀ S₀ X⌋₊ : ℕ) : ℝ) -
            (Real.log (X : ℝ) - (n₀ : ℝ) * Real.log (4 / 3 : ℝ))| ≤ lam * Real.log 2 + 1) := by
  set c_m : ℝ := min 1 (100 * ρ)
  have hc_m_pos : 0 < c_m := lt_min (by norm_num) (by positivity)
  have hc_m_le1 : c_m ≤ 1 := min_le_left _ _
  have hc_m_le100 : c_m ≤ 100 * ρ := min_le_right _ _
  -- Choose `L_sc` large enough so that `lam ≤ min (1/1000) ((1/8) * ρ * log(4/3)) * log X` and `m₁ ≥ 1, m₁ ≤ n₀`.
  set δ : ℝ := min (1 / 1000 : ℝ) ((1 / 8 : ℝ) * ρ * Real.log (4 / 3 : ℝ))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (mul_pos (mul_pos (by norm_num) hρ0) log_four_thirds_pos_tv)
  have hδ_le1 : δ ≤ 1 / 1000 := min_le_left _ _
  have hδ_le2 : δ ≤ (1 / 8 : ℝ) * ρ * Real.log (4 / 3 : ℝ) := min_le_right _ _
  set L_sc : ℝ := max 400 (max (10 / c_m) (max (10 / ρ ^ 2) ((48 * ((A + 2 : ℕ) : ℝ) / δ ^ 2) ^ (4 : ℕ))))
  refine ⟨L_sc, le_max_left _ _, fun {X n₀ m₀} hlogX hn₀_lo hn₀_hi hm₀ => ?_⟩
  have hL400 : (400 : ℝ) ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX
  have hLcm : 10 / c_m ≤ Real.log (X : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogX
  have hLρ : 10 / ρ ^ 2 ≤ Real.log (X : ℝ) :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hlogX
  have hLδ : (48 * ((A + 2 : ℕ) : ℝ) / δ ^ 2) ^ (4 : ℕ) ≤ Real.log (X : ℝ) :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hlogX
  have hX1 : 1 ≤ X := by
    by_contra h; have hX0 : X = 0 := by omega
    subst hX0; simp at hL400; linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hρ_le_1 : ρ ≤ 1 := by linarith [tvBeta_bounds.2]
  have h10_le_ρsq : (10 : ℝ) ≤ ρ ^ 2 * Real.log (X : ℝ) := by
    have h := (div_le_iff₀ (show (0 : ℝ) < ρ ^ 2 by positivity)).mp hLρ
    linarith
  have h10_le_cm : (10 : ℝ) ≤ c_m * Real.log (X : ℝ) := by
    have h := (div_le_iff₀ hc_m_pos).mp hLcm
    linarith
  have hn₀_ge1 : (1 : ℝ) ≤ (n₀ : ℝ) := by
    have hsq_le : ρ ^ 2 ≤ ρ := by
      have := mul_le_mul_of_nonneg_left hρ_le_1 (le_of_lt hρ0)
      linarith [sq ρ]
    have h2 : ρ ^ 2 * Real.log (X : ℝ) ≤ ρ * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right hsq_le (le_of_lt hlogX_pos)
    linarith
  have hn₀_1 : 1 ≤ n₀ := by exact_mod_cast hn₀_ge1
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by linarith
  set m₁ := ⌊Real.sqrt ((9 / 10 : ℝ) * c_m * Real.log (X : ℝ))⌋₊
  have hm₁_ge1 : 1 ≤ m₁ := by
    apply Nat.le_floor
    have h2 : (1 : ℝ) ^ 2 ≤ (9 / 10 : ℝ) * c_m * Real.log (X : ℝ) := by linarith
    have hrt := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (by norm_num)] at hrt
    exact_mod_cast hrt
  have hm₁_le_n₀ : m₁ ≤ n₀ := by
    have hm1R : (m₁ : ℝ) ≤ Real.sqrt ((9 / 10 : ℝ) * c_m * Real.log (X : ℝ)) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hsq : (9 / 10 : ℝ) * c_m * Real.log (X : ℝ) ≤ (ρ * Real.log (X : ℝ)) ^ 2 := by
      have h1 : (9 / 10 : ℝ) * c_m * Real.log (X : ℝ) ≤ Real.log (X : ℝ) := by
        have hcm9 : (9 / 10 : ℝ) * c_m ≤ 1 := by linarith
        have := mul_le_mul_of_nonneg_right hcm9 (le_of_lt hlogX_pos)
        linarith
      have h2 : Real.log (X : ℝ) ≤ (ρ ^ 2 * Real.log (X : ℝ)) * Real.log (X : ℝ) := by
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ ρ ^ 2 * Real.log (X : ℝ) by linarith) (le_of_lt hlogX_pos)
        linarith
      have heq : (ρ ^ 2 * Real.log (X : ℝ)) * Real.log (X : ℝ) = (ρ * Real.log (X : ℝ)) ^ 2 := by ring
      linarith
    have hrt : Real.sqrt ((9 / 10 : ℝ) * c_m * Real.log (X : ℝ)) ≤ ρ * Real.log (X : ℝ) := by
      calc
        Real.sqrt ((9 / 10 : ℝ) * c_m * Real.log (X : ℝ))
            ≤ Real.sqrt ((ρ * Real.log (X : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ρ * Real.log (X : ℝ) := Real.sqrt_sq (by positivity)
    have hR : (m₁ : ℝ) ≤ (n₀ : ℝ) := by linarith
    exact_mod_cast hR
  have hm₀_sq : m₀ ^ 2 ≤ 100 * n₀ := by
    have hm₀R : (m₀ : ℝ) ≤ Real.sqrt (c_m * Real.log (X : ℝ)) :=
      le_trans (Nat.cast_le.mpr hm₀) (Nat.floor_le (Real.sqrt_nonneg _))
    have hsq : (m₀ : ℝ) ^ 2 ≤ c_m * Real.log (X : ℝ) := by
      calc
        (m₀ : ℝ) ^ 2 ≤ (Real.sqrt (c_m * Real.log (X : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hm₀R 2
        _ = c_m * Real.log (X : ℝ) := Real.sq_sqrt (by positivity)
    have h100 : c_m * Real.log (X : ℝ) ≤ 100 * (n₀ : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hc_m_le100 (le_of_lt hlogX_pos)
      linarith
    have hcast : ((m₀ ^ 2 : ℕ) : ℝ) ≤ ((100 * n₀ : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hcast
  -- Bound `lam ≤ δ * log X`.
  set lam : ℝ := Real.sqrt (12 * ((A + 2 : ℕ) : ℝ) * Real.log (n₀ : ℝ)) * Real.sqrt (n₀ : ℝ)
  have hlam_le : lam ≤ δ * Real.log (X : ℝ) := by
    have hn₀_le_logX : (n₀ : ℝ) ≤ Real.log (X : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right tvBeta_bounds.2 (le_of_lt hlogX_pos)
      linarith
    have hlog_n₀ : Real.log (n₀ : ℝ) ≤ 4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) :=
      le_trans (Real.log_le_log hn₀_pos hn₀_le_logX) (log_le_rpow_quarter_tv (by linarith))
    have hlam_sq : lam ^ 2 ≤ (δ * Real.log (X : ℝ)) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (n₀ : ℝ) := Real.log_nonneg hn₀_ge1
      dsimp only [lam]
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have h1 : 12 * ((A + 2 : ℕ) : ℝ) * Real.log (n₀ : ℝ) * (n₀ : ℝ) ≤
          48 * ((A + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * Real.log (X : ℝ) := by
        have hstep1 : 12 * ((A + 2 : ℕ) : ℝ) * Real.log (n₀ : ℝ) ≤
            48 * ((A + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlog_n₀ (show (0 : ℝ) ≤ 12 * ((A + 2 : ℕ) : ℝ) by positivity)
          linarith
        exact mul_le_mul hstep1 hn₀_le_logX (le_of_lt hn₀_pos) (by positivity)
      have h2 : 48 * ((A + 2 : ℕ) : ℝ) / δ ^ 2 ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
        have hq := Real.rpow_le_rpow (by positivity) hLδ (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hq
        exact hq
      have h3 : 48 * ((A + 2 : ℕ) : ℝ) ≤ δ ^ 2 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
        have h := (div_le_iff₀ (show (0 : ℝ) < δ ^ 2 by positivity)).mp h2
        linarith
      have hhalf : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (X : ℝ) := by
        rw [← Real.rpow_add hlogX_pos]
        calc
          (Real.log (X : ℝ)) ^ (1 / 4 + 1 / 4 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = Real.log (X : ℝ) := Real.rpow_one _
      have h4 : 48 * ((A + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * Real.log (X : ℝ) ≤
          δ ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
        have hrp_nn : 0 ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by positivity
        calc
          48 * ((A + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * Real.log (X : ℝ)
              ≤ (δ ^ 2 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * Real.log (X : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hrp_nn) (le_of_lt hlogX_pos)
          _ = δ ^ 2 * ((Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) * Real.log (X : ℝ) := by
                ring
          _ ≤ δ ^ 2 * Real.log (X : ℝ) * Real.log (X : ℝ) := by
                have := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ δ ^ 2)
                exact mul_le_mul_of_nonneg_right this (le_of_lt hlogX_pos)
          _ = δ ^ 2 * (Real.log (X : ℝ)) ^ 2 := by ring
      linarith
    have hlam_nn : 0 ≤ lam := by positivity
    have hrhs_nn : 0 ≤ δ * Real.log (X : ℝ) := by positivity
    have hrt := Real.sqrt_le_sqrt hlam_sq
    rwa [Real.sqrt_sq hlam_nn, Real.sqrt_sq hrhs_nn] at hrt
  refine ⟨hm₁_ge1, hm₁_le_n₀, hm₀_sq, hn₀_1, fun S₀ hS₀ => ?_⟩
  have hS₀_abs : |(S₀ : ℝ) - 2 * (n₀ : ℝ)| ≤ lam := (Finset.mem_filter.mp hS₀).2
  have hS₀_hi : (S₀ : ℝ) ≤ 2 * (n₀ : ℝ) + lam := by linarith [(abs_le.mp hS₀_abs).2]
  have hS₀_lo : 2 * (n₀ : ℝ) - lam ≤ (S₀ : ℝ) := by linarith [(abs_le.mp hS₀_abs).1]
  have hlam_1000 : lam ≤ (1 / 1000 : ℝ) * Real.log (X : ℝ) :=
    le_trans hlam_le (mul_le_mul_of_nonneg_right hδ_le1 (le_of_lt hlogX_pos))
  have hlam_ρ8 : lam ≤ (1 / 8 : ℝ) * ρ * Real.log (4 / 3 : ℝ) * Real.log (X : ℝ) :=
    le_trans hlam_le (mul_le_mul_of_nonneg_right hδ_le2 (le_of_lt hlogX_pos))
  have h2S₀_le : ((2 ^ S₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (45 / 100 : ℝ) := by
    have hexp : (S₀ : ℝ) * Real.log 2 ≤ (45 / 100 : ℝ) * Real.log (X : ℝ) := by
      have h1 : 2 * (n₀ : ℝ) * Real.log 2 ≤ (2 / 5 : ℝ) * Real.log (X : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hn₀_hi (le_of_lt log_two_pos_tv)
        have hβ : tvBeta * Real.log 2 = 1 / 5 := by unfold tvBeta; field_simp [ne_of_gt log_two_pos_tv]
        calc
          2 * (n₀ : ℝ) * Real.log 2 = 2 * ((n₀ : ℝ) * Real.log 2) := by ring
          _ ≤ 2 * ((tvBeta * Real.log (X : ℝ)) * Real.log 2) := by linarith
          _ = 2 * ((tvBeta * Real.log 2) * Real.log (X : ℝ)) := by ring
          _ = (2 / 5 : ℝ) * Real.log (X : ℝ) := by rw [hβ]; ring
      have h2 : lam * Real.log 2 ≤ (1 / 1000 : ℝ) * Real.log (X : ℝ) := by
        have h2a := mul_le_mul_of_nonneg_right hlam_1000 (le_of_lt log_two_pos_tv)
        have h2b := mul_le_mul_of_nonneg_left (le_of_lt log_two_bounds_tv.2)
          (show (0 : ℝ) ≤ (1 / 1000 : ℝ) * Real.log (X : ℝ) by positivity)
        linarith
      have h3 := mul_le_mul_of_nonneg_right hS₀_hi (le_of_lt log_two_pos_tv)
      linarith
    have hcast : ((2 ^ S₀ : ℕ) : ℝ) = Real.exp ((S₀ : ℝ) * Real.log 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hcast, Real.rpow_def_of_pos hX_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hm₀_le_sqrt : m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊ :=
    le_trans hm₀ (Nat.floor_mono (Real.sqrt_le_sqrt (by
      have := mul_le_mul_of_nonneg_right hc_m_le1 (le_of_lt hlogX_pos); linarith)))
  have h3m₀_le : ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) :=
    three_pow_le_rpow_tenth hL400 hm₀_le_sqrt
  have hX_8m2S : 8 * 3 ^ m₀ * 2 ^ S₀ ≤ X := by
    have h8 : (8 : ℝ) ≤ (X : ℝ) ^ (45 / 100 : ℝ) := by
      have h1 : (8 : ℝ) ≤ Real.exp 180 := by have := Real.add_one_le_exp (180 : ℝ); linarith
      have h2 : Real.exp 180 ≤ (X : ℝ) ^ (45 / 100 : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr (by linarith)
      linarith
    have hR : (8 : ℝ) * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) ≤ (X : ℝ) := by
      calc
        (8 : ℝ) * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ)
            ≤ (X : ℝ) ^ (45 / 100 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (45 / 100 : ℝ) := by
              have h1 := mul_le_mul h8 h3m₀_le (by positivity) (by positivity)
              exact mul_le_mul h1 h2S₀_le (by positivity) (by positivity)
        _ = (X : ℝ) ^ (45 / 100 + 1 / 10 + 45 / 100 : ℝ) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        _ = (X : ℝ) := by norm_num
    have hcast : ((8 * 3 ^ m₀ * 2 ^ S₀ : ℕ) : ℝ) ≤ (X : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; exact hR
    exact_mod_cast hcast
  -- Exact log of `YS = targetScale n₀ S₀ X` and its floor `Y_nat = ⌊YS⌋₊`.
  set YS : ℝ := targetScale n₀ S₀ X
  set Y_nat : ℕ := ⌊YS⌋₊
  have hYS_pos : 0 < YS := by dsimp only [YS]; unfold targetScale; positivity
  have hlog_YS :
      Real.log YS = Real.log (X : ℝ) - (n₀ : ℝ) * Real.log (4 / 3 : ℝ) - ((S₀ : ℝ) - 2 * (n₀ : ℝ)) * Real.log 2 := by
    dsimp only [YS]; unfold targetScale
    rw [Real.log_mul (by positivity) (ne_of_gt hX_pos), Real.log_div (by positivity) (by positivity),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow,
      Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hlogYS_lo : (905 / 1000 : ℝ) * Real.log (X : ℝ) ≤ Real.log YS := by
    rw [hlog_YS]
    have h1 : (n₀ : ℝ) * Real.log (4 / 3 : ℝ) ≤ (9 / 100 : ℝ) * Real.log (X : ℝ) := by
      have ha := mul_le_mul_of_nonneg_right hn₀_hi (le_of_lt log_four_thirds_pos_tv)
      have hb := mul_le_mul_of_nonneg_right (le_of_lt tvBeta_mul_log_four_thirds_bounds.2) (le_of_lt hlogX_pos)
      linarith
    have h2 : ((S₀ : ℝ) - 2 * (n₀ : ℝ)) * Real.log 2 ≤ (1 / 1000 : ℝ) * Real.log (X : ℝ) := by
      have hle : (S₀ : ℝ) - 2 * (n₀ : ℝ) ≤ lam := (abs_le.mp hS₀_abs).2
      have h2a := mul_le_mul_of_nonneg_right (le_trans hle hlam_1000) (le_of_lt log_two_pos_tv)
      have h2b := mul_le_mul_of_nonneg_left (le_of_lt log_two_bounds_tv.2)
        (show (0 : ℝ) ≤ (1 / 1000 : ℝ) * Real.log (X : ℝ) by positivity)
      linarith
    linarith
  have hYS_ge_200 : (200 : ℝ) ≤ YS := by
    have h1 : (200 : ℝ) ≤ Real.exp 360 := by have := Real.add_one_le_exp (360 : ℝ); linarith
    have h2 : Real.exp 360 ≤ YS := by
      have := Real.exp_le_exp.mpr (show (360 : ℝ) ≤ Real.log YS by linarith)
      rwa [Real.exp_log hYS_pos] at this
    linarith
  have hYnat_ge_100 : (100 : ℝ) ≤ (Y_nat : ℝ) := by
    have := Nat.lt_floor_add_one YS; linarith
  have hYnat_pos : (0 : ℝ) < (Y_nat : ℝ) := by linarith
  have hYnat_le_YS : (Y_nat : ℝ) ≤ YS := Nat.floor_le (le_of_lt hYS_pos)
  have hlog_Ynat_le : Real.log (Y_nat : ℝ) ≤ Real.log YS := Real.log_le_log hYnat_pos hYnat_le_YS
  have hlog_Ynat_ge : Real.log YS - 1 / 100 ≤ Real.log (Y_nat : ℝ) := by
    have hdiv : YS / (Y_nat : ℝ) ≤ 1 + 1 / 100 := by
      rw [div_le_iff₀ hYnat_pos]
      have := Nat.lt_floor_add_one YS; linarith
    have hlog := Real.log_le_log (div_pos hYS_pos hYnat_pos) hdiv
    rw [Real.log_div (ne_of_gt hYS_pos) (ne_of_gt hYnat_pos)] at hlog
    have hle1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 100)
    linarith
  have hlogY_lo : (9 / 10 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Y_nat : ℝ) := by linarith
  have hlogY_hi : Real.log (Y_nat : ℝ) ≤ (1 - (1 / 2) * ρ * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ) := by
    have h1 : ρ * Real.log (4 / 3 : ℝ) * Real.log (X : ℝ) ≤ (n₀ : ℝ) * Real.log (4 / 3 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hn₀_lo (le_of_lt log_four_thirds_pos_tv); linarith
    have h2 : -((S₀ : ℝ) - 2 * (n₀ : ℝ)) * Real.log 2 ≤ (1 / 8 : ℝ) * ρ * Real.log (4 / 3 : ℝ) * Real.log (X : ℝ) := by
      have hge : -((S₀ : ℝ) - 2 * (n₀ : ℝ)) ≤ lam := by linarith [(abs_le.mp hS₀_abs).1]
      have h2a := mul_le_mul_of_nonneg_right (le_trans hge hlam_ρ8) (le_of_lt log_two_pos_tv)
      have h2b := mul_le_mul_of_nonneg_left (le_of_lt log_two_bounds_tv.2)
        (show (0 : ℝ) ≤ (1 / 8 : ℝ) * ρ * Real.log (4 / 3 : ℝ) * Real.log (X : ℝ) by positivity)
      linarith
    linarith
  have hm₁_le_Y : m₁ ≤ ⌊Real.sqrt (c_m * Real.log (Y_nat : ℝ))⌋₊ := by
    apply Nat.floor_mono
    apply Real.sqrt_le_sqrt
    have := mul_le_mul_of_nonneg_left hlogY_lo (le_of_lt hc_m_pos)
    linarith
  have hlog_abs :
      |Real.log (Y_nat : ℝ) - (Real.log (X : ℝ) - (n₀ : ℝ) * Real.log (4 / 3 : ℝ))| ≤ lam * Real.log 2 + 1 := by
    have habs_S : |((S₀ : ℝ) - 2 * (n₀ : ℝ)) * Real.log 2| ≤ lam * Real.log 2 := by
      rw [abs_mul, abs_of_pos log_two_pos_tv]
      exact mul_le_mul_of_nonneg_right hS₀_abs (le_of_lt log_two_pos_tv)
    have h1 := (abs_le.mp habs_S).1
    have h2 := (abs_le.mp habs_S).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨hX_8m2S, h2S₀_le, hlogY_lo, hlogY_hi, hm₁_le_Y, hlog_abs⟩

/-- **Single-Block Master Transfer Lemma (`tv_one_block_step`)**:
Pushes `probDyadicOddMod3 X m₀ Z₀` forward by `n₀ ∈ [ρ log X, tvBeta log X]` Syracuse steps
using `syr_pushforward_dyadicOddMod3_two_sided` and `sum_osc3_two_tier_decoupled`, with
`S₀`-independent output modulus `m₁ = ⌊√(0.90 * min(1, 100 ρ) * log X)⌋₊` and factor-`1`
convex error propagation. -/
private theorem tv_one_block_step (A : ℕ) (hA : 1 ≤ A) {ρ : ℝ} (hρ0 : 0 < ρ) (hρle : ρ ≤ tvBeta / 2) :
    ∃ (L_step K_step : ℝ), 400 ≤ L_step ∧ 0 < K_step ∧
      ∀ {X n₀ m₀ : ℕ}, L_step ≤ Real.log (X : ℝ) →
        ρ * Real.log (X : ℝ) ≤ (n₀ : ℝ) → (n₀ : ℝ) ≤ tvBeta * Real.log (X : ℝ) →
        m₀ ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (X : ℝ))⌋₊ →
        ∀ (Z₀ : ZMod (3 ^ m₀)) (F : ℕ → ℕ → Prop) (v err_next : ℕ → ℝ),
          (∀ S₀, 0 ≤ v S₀ ∧ v S₀ ≤ 1) →
          (∀ S₀, 0 ≤ err_next S₀) →
          (∀ S₀ ∈ typSWindow A n₀, ∀ Z₁ : ZMod (3 ^ ⌊Real.sqrt ((9 / 10 : ℝ) * min 1 (100 * ρ) * Real.log (X : ℝ))⌋₊),
            |probDyadicOddMod3 ⌊targetScale n₀ S₀ X⌋₊
                ⌊Real.sqrt ((9 / 10 : ℝ) * min 1 (100 * ρ) * Real.log (X : ℝ))⌋₊ Z₁ (F S₀) - v S₀| ≤ err_next S₀) →
          (1 - ∑ S₀ ∈ typSWindow A n₀, syrSumProb n₀ S₀ ≤ K_step * (Real.log (X : ℝ)) ^ (-(A : ℝ))) ∧
          |probDyadicOddMod3 X m₀ Z₀ (fun N => F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) -
            ∑ S₀ ∈ typSWindow A n₀, syrSumProb n₀ S₀ * v S₀| ≤
            K_step * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + ∑ S₀ ∈ typSWindow A n₀, syrSumProb n₀ S₀ * err_next S₀ := by
  set c_m : ℝ := min 1 (100 * ρ)
  have hc_m_pos : 0 < c_m := lt_min (by norm_num) (by positivity)
  obtain ⟨L_sc, hL_sc400, hsc⟩ := typSWindow_scale_bounds A hρ0 hρle
  obtain ⟨C_osc, hC_osc_pos, hosc_dec⟩ := sum_osc3_two_tier_decoupled (2 * A)
  obtain ⟨K_exp, hK_exp_pos, hexp_bound⟩ := exp_neg_mul_le_rpow_neg_tv A (c := 1 / 100) (by norm_num)
  -- Also bound `exp(-sqrt(log X)/6) ≤ K_rt * (log X)^(-A)`.
  obtain ⟨K_rt, hK_rt_pos, hrt_bound⟩ := exp_neg_mul_le_rpow_neg_tv (2 * A) (c := (1 / 6 : ℝ) * Real.sqrt ρ) (by positivity)
  set L_step : ℝ := max L_sc (max (10 / ρ) (10 / c_m))
  -- Total step constant `K_step`.
  set K_tail : ℝ := 4 * ρ ^ (-(A : ℝ)) + 2 * K_rt
  set K_osc_eff : ℝ := 2 * C_osc * (ρ ^ (-((2 * A : ℕ) : ℝ)) + ((2 / 5 : ℝ) * c_m) ^ (-(A : ℝ)))
  set K_crt_eff : ℝ := 82 * K_exp
  set K_step : ℝ := 2 * K_tail + K_osc_eff + K_crt_eff
  have hK_step_pos : 0 < K_step := by positivity
  refine ⟨L_step, K_step, le_trans hL_sc400 (le_max_left _ _), hK_step_pos,
    fun {X n₀ m₀} hlogX hn₀_lo hn₀_hi hm₀ Z₀ F v err_next hv herr hnext => ?_⟩
  have hlogX_sc : L_sc ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX
  have hlogX_400 : 400 ≤ Real.log (X : ℝ) := le_trans hL_sc400 hlogX_sc
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hX1 : 1 ≤ X := by
    by_contra h; have hX0 : X = 0 := by omega
    subst hX0; simp at hlogX_400; linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  obtain ⟨hm₁_ge1, hm₁_le_n₀, hm₀_sq, hn₀_1, htyp_props⟩ := hsc hlogX_sc hn₀_lo hn₀_hi hm₀
  set m₁ := ⌊Real.sqrt ((9 / 10 : ℝ) * c_m * Real.log (X : ℝ))⌋₊
  set lam := Real.sqrt (12 * ((A + 2 : ℕ) : ℝ) * Real.log (n₀ : ℝ)) * Real.sqrt (n₀ : ℝ)
  set typS := typSWindow A n₀
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_1
  -- Step 1: Chernoff tail `1 - ∑_{S₀ ∈ typS} p_{n₀, S₀} ≤ K_tail * (log X)^(-A)`.
  have htail_iid : 1 - ∑ S₀ ∈ typS, syrSumProb n₀ S₀ ≤ K_tail * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
    have hM_gt : 2 * (n₀ : ℝ) + lam < ((⌊2 * (n₀ : ℝ) + lam⌋₊ + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one (2 * (n₀ : ℝ) + lam); push_cast; exact this
    have hch := syrSumProb_two_sided_chernoff (M := ⌊2 * (n₀ : ℝ) + lam⌋₊ + 1) hn₀_1 (by positivity : 0 ≤ lam) hM_gt
    have hlog_n₀_nn : 0 ≤ Real.log (n₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hn₀_1)
    have hexp1 : Real.exp (-(lam ^ 2 / (12 * (n₀ : ℝ)))) ≤ (n₀ : ℝ) ^ (-(A : ℝ)) := by
      have hlam_sq : lam ^ 2 / (12 * (n₀ : ℝ)) = ((A + 2 : ℕ) : ℝ) * Real.log (n₀ : ℝ) := by
        dsimp only [lam]
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [ne_of_gt hn₀_pos]
      rw [hlam_sq, Real.rpow_def_of_pos hn₀_pos]
      apply Real.exp_le_exp.mpr
      push_cast; nlinarith
    have hn₀_rpow : (n₀ : ℝ) ^ (-(A : ℝ)) ≤ ρ ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ρ * Real.log (X : ℝ)) hn₀_lo
        (by linarith [Nat.cast_nonneg (α := ℝ) A] : -(A : ℝ) ≤ 0)
      rw [Real.mul_rpow (le_of_lt hρ0) (le_of_lt hlogX_pos)] at h
      exact h
    have hexp2 : Real.exp (-(lam / 6)) ≤ K_rt * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) := by
        have := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ Real.log (X : ℝ) by linarith)
        rwa [Real.sqrt_sq (by norm_num)] at this
      have hn₀_ge10 : (10 : ℝ) ≤ (n₀ : ℝ) := by
        have h1 : 10 / ρ ≤ Real.log (X : ℝ) :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogX
        have h2 : (10 : ℝ) ≤ Real.log (X : ℝ) * ρ := (div_le_iff₀ hρ0).mp h1
        linarith
      have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n₀ : ℝ) := by
        have he : Real.exp 1 ≤ (n₀ : ℝ) := by have := Real.exp_one_lt_d9; linarith
        have := Real.log_le_log (Real.exp_pos 1) he
        rwa [Real.log_exp] at this
      have hlam_ge : Real.sqrt ρ * Real.sqrt (Real.log (X : ℝ)) ≤ lam := by
        dsimp only [lam]
        have h1 : (1 : ℝ) ≤ Real.sqrt (12 * ((A + 2 : ℕ) : ℝ) * Real.log (n₀ : ℝ)) := by
          have hA2 : (1 : ℝ) ≤ ((A + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ A + 2 by omega)
          have := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ 12 * ((A + 2 : ℕ) : ℝ) * Real.log (n₀ : ℝ) by nlinarith)
          rwa [Real.sqrt_sq (by norm_num)] at this
        have h2 : Real.sqrt ρ * Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (n₀ : ℝ) := by
          rw [← Real.sqrt_mul (le_of_lt hρ0)]
          exact Real.sqrt_le_sqrt hn₀_lo
        nlinarith [Real.sqrt_nonneg (n₀ : ℝ)]
      have hrt_exp : Real.exp (-(lam / 6)) ≤ Real.exp (-(((1 / 6 : ℝ) * Real.sqrt ρ) * Real.sqrt (Real.log (X : ℝ)))) :=
        Real.exp_le_exp.mpr (by linarith)
      have hrt_b := hrt_bound (Real.sqrt (Real.log (X : ℝ))) hsqrt_ge1
      have hrpow_eq : (Real.sqrt (Real.log (X : ℝ))) ^ (-((2 * A : ℕ) : ℝ)) = (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hlogX_pos)]
        congr 1; push_cast; ring
      rw [hrpow_eq] at hrt_b
      exact le_trans hrt_exp hrt_b
    have htyp_eq : ∑ S₀ ∈ typS, syrSumProb n₀ S₀ =
        ∑ S₀ ∈ (Finset.range (⌊2 * (n₀ : ℝ) + lam⌋₊ + 1)).filter
          (fun S₀ : ℕ => |(S₀ : ℝ) - 2 * (n₀ : ℝ)| ≤ lam), syrSumProb n₀ S₀ := rfl
    rw [htyp_eq]
    have hK_ge : 2 * (ρ ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) +
        K_rt * (Real.log (X : ℝ)) ^ (-(A : ℝ))) ≤ K_tail * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      dsimp only [K_tail]
      have hnn : 0 ≤ ρ ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by positivity
      linarith
    linarith
  -- Step 2: `X ^ (-1/100) ≤ K_exp * (log X) ^ (-A)`.
  have hX_pow_le : (X : ℝ) ^ (-(1 / 100 : ℝ)) ≤ K_exp * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
    rw [Real.rpow_def_of_pos hX_pos, show Real.log (X : ℝ) * -(1 / 100 : ℝ) = -((1 / 100 : ℝ) * Real.log (X : ℝ)) by ring]
    exact hexp_bound (Real.log (X : ℝ)) (by linarith)
  -- Step 3: Empirical atypical tail `prob(S_{n₀} ∉ typS)` via `tv_base_dyadicOddMod3`.
  have htail_emp :
      probDyadicOddMod3 X m₀ Z₀ (fun N => ¬ ((syracuseVals n₀ N).sum ∈ typS)) ≤
        (K_tail + 34 * K_exp) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
    have hm₀_sqrt : m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊ :=
      le_trans hm₀ (Nat.floor_mono (Real.sqrt_le_sqrt (by
        have : min 1 (100 * ρ) ≤ 1 := min_le_left _ _; nlinarith)))
    have hn₀_floor : n₀ ≤ ⌊(1 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ := by
      apply Nat.le_floor
      have : tvBeta * Real.log (X : ℝ) = (1 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2 := by
        unfold tvBeta; ring
      linarith
    have hbase := tv_base_dyadicOddMod3 hlogX_400 hn₀_floor hm₀_sqrt Z₀ (fun S => ¬ (S ∈ typS))
    have hlaw_compl : syrSumLaw n₀ (fun S => ¬ (S ∈ typS)) = 1 - ∑ S₀ ∈ typS, syrSumProb n₀ S₀ := by
      have h1 := syrSumLaw_add_compl n₀ (fun S => S ∈ typS)
      have h2 : syrSumLaw n₀ (fun S => S ∈ typS) = ∑ S₀ ∈ typS, syrSumProb n₀ S₀ := by
        let L0 := ⌊2 * (n₀ : ℝ) + lam⌋₊ + 1
        have htr := syrSumLaw_eq_trunc_of_bdd (m := n₀) (E := fun S => S ∈ typS) (L := L0)
          (fun S hS => Finset.mem_range.mp (Finset.mem_filter.mp hS).1)
        rw [htr]
        unfold syrSumLawTrunc
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext S; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp (Finset.mem_filter.mp h).1, h⟩⟩
      linarith
    rw [hlaw_compl] at hbase
    linarith [(abs_le.mp hbase).2]
  -- Step 4: Two-tier oscillation sum over `typS`.
  have hosc_sum :
      2 * ∑ S₀ ∈ typS, osc3 m₁ (n₀ + m₀) (le_trans hm₁_le_n₀ (Nat.le_add_right n₀ m₀))
          (syrSumWeightLifted n₀ (n₀ + m₀) S₀) ≤
        K_osc_eff * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
    let L0 := ⌊2 * (n₀ : ℝ) + lam⌋₊ + 1
    have hsub : ∑ S₀ ∈ typS, osc3 m₁ (n₀ + m₀) (le_trans hm₁_le_n₀ (Nat.le_add_right n₀ m₀))
          (syrSumWeightLifted n₀ (n₀ + m₀) S₀) ≤
        ∑ S₀ ∈ Finset.range L0, osc3 m₁ (n₀ + m₀) (le_trans hm₁_le_n₀ (Nat.le_add_right n₀ m₀))
          (syrSumWeightLifted n₀ (n₀ + m₀) S₀) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => osc3_nonneg _ _)
    have hdec := hosc_dec n₀ m₀ m₁ L0 hm₁_ge1 hm₁_le_n₀ hm₀_sq
    have hn₀_pow2A : (n₀ : ℝ) ^ (-((2 * A : ℕ) : ℝ)) ≤
        ρ ^ (-((2 * A : ℕ) : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ρ * Real.log (X : ℝ)) hn₀_lo
        (by linarith [Nat.cast_nonneg (α := ℝ) (2 * A)] : -((2 * A : ℕ) : ℝ) ≤ 0)
      rw [Real.mul_rpow (le_of_lt hρ0) (le_of_lt hlogX_pos)] at h1
      have h2 : (Real.log (X : ℝ)) ^ (-((2 * A : ℕ) : ℝ)) ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hm₁_pow2A : (m₁ : ℝ) ^ (-((2 * A : ℕ) : ℝ)) ≤
        ((2 / 5 : ℝ) * c_m) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hge_rt : Real.sqrt ((2 / 5 : ℝ) * c_m * Real.log (X : ℝ)) ≤ (m₁ : ℝ) := by
        have h1 : 10 / c_m ≤ Real.log (X : ℝ) :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogX
        have h2 : (10 : ℝ) ≤ Real.log (X : ℝ) * c_m := (div_le_iff₀ hc_m_pos).mp h1
        have hfl := Nat.lt_floor_add_one (Real.sqrt ((9 / 10 : ℝ) * c_m * Real.log (X : ℝ)))
        have hrt3 : (3 : ℝ) ≤ Real.sqrt ((9 / 10 : ℝ) * c_m * Real.log (X : ℝ)) := by
          have := Real.sqrt_le_sqrt (show (3 : ℝ) ^ 2 ≤ (9 / 10 : ℝ) * c_m * Real.log (X : ℝ) by linarith)
          rwa [Real.sqrt_sq (by norm_num)] at this
        have hratio : Real.sqrt ((2 / 5 : ℝ) * c_m * Real.log (X : ℝ)) ≤
            (2 / 3 : ℝ) * Real.sqrt ((9 / 10 : ℝ) * c_m * Real.log (X : ℝ)) := by
          rw [show (2 / 5 : ℝ) * c_m * Real.log (X : ℝ) = (2 / 3 : ℝ) ^ 2 * ((9 / 10 : ℝ) * c_m * Real.log (X : ℝ)) by ring,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        linarith
      have h1 := Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr (by positivity)) hge_rt
        (by linarith [Nat.cast_nonneg (α := ℝ) (2 * A)] : -((2 * A : ℕ) : ℝ) ≤ 0)
      have hrw : (Real.sqrt ((2 / 5 : ℝ) * c_m * Real.log (X : ℝ))) ^ (-((2 * A : ℕ) : ℝ)) =
          ((2 / 5 : ℝ) * c_m) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
          show (1 / 2 : ℝ) * -((2 * A : ℕ) : ℝ) = -(A : ℝ) by push_cast; ring,
          Real.mul_rpow (by positivity) (le_of_lt hlogX_pos)]
      rwa [hrw] at h1
    have hcomb : C_osc * ((n₀ : ℝ) ^ (-((2 * A : ℕ) : ℝ)) + (m₁ : ℝ) ^ (-((2 * A : ℕ) : ℝ))) ≤
        C_osc * (ρ ^ (-((2 * A : ℕ) : ℝ)) + ((2 / 5 : ℝ) * c_m) ^ (-(A : ℝ))) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (add_le_add hn₀_pow2A hm₁_pow2A) (le_of_lt hC_osc_pos)
      linarith
    dsimp only [K_osc_eff]; linarith
  -- Step 5: Sum `syr_pushforward_dyadicOddMod3_two_sided` over `S₀ ∈ typS`.
  have htyp_prob_split :
      probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals n₀ N).sum ∈ typS ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) =
        ∑ S₀ ∈ typS, probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals n₀ N).sum = S₀ ∧ F S₀ (syracuseIter n₀ N)) := by
    unfold probDyadicOddMod3
    rw [← Finset.sum_div]; congr 1
    have hdisj : Set.PairwiseDisjoint (typS : Set ℕ)
        (fun S₀ => (dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals n₀ N).sum = S₀ ∧ F S₀ (syracuseIter n₀ N))) := by
      intro S₁ _ S₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro N h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    have hbiU :
        typS.biUnion (fun S₀ => (dyadicOddMod3 X m₀ Z₀).filter
            (fun N => (syracuseVals n₀ N).sum = S₀ ∧ F S₀ (syracuseIter n₀ N))) =
          (dyadicOddMod3 X m₀ Z₀).filter
            (fun N => (syracuseVals n₀ N).sum ∈ typS ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) := by
      ext N; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨S₀, hS₀, hN, hsum, hF⟩; exact ⟨hN, hsum ▸ hS₀, hsum ▸ hF⟩
      · rintro ⟨hN, hmem, hF⟩; exact ⟨(syracuseVals n₀ N).sum, hmem, hN, rfl, hF⟩
    have hcard : ((dyadicOddMod3 X m₀ Z₀).filter
        (fun N => (syracuseVals n₀ N).sum ∈ typS ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N))).card =
        ∑ S₀ ∈ typS, ((dyadicOddMod3 X m₀ Z₀).filter
          (fun N => (syracuseVals n₀ N).sum = S₀ ∧ F S₀ (syracuseIter n₀ N))).card := by
      rw [← hbiU, Finset.card_biUnion hdisj]
    have hcardR : (((dyadicOddMod3 X m₀ Z₀).filter
        (fun N => (syracuseVals n₀ N).sum ∈ typS ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N))).card : ℝ) =
        ∑ S₀ ∈ typS, (((dyadicOddMod3 X m₀ Z₀).filter
          (fun N => (syracuseVals n₀ N).sum = S₀ ∧ F S₀ (syracuseIter n₀ N))).card : ℝ) := by
      exact_mod_cast hcard
    convert hcardR using 2
    · congr 1; ext N; simp
    · congr 2; ext N; simp
  have htyp_main :
      |probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals n₀ N).sum ∈ typS ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) -
        ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * v S₀| ≤
      (K_osc_eff + 48 * K_exp) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) +
        ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * err_next S₀ := by
    rw [htyp_prob_split, ← Finset.sum_sub_distrib]
    have hterm : ∀ S₀ ∈ typS,
        |probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals n₀ N).sum = S₀ ∧ F S₀ (syracuseIter n₀ N)) -
          syrSumProb n₀ S₀ * v S₀| ≤
        2 * osc3 m₁ (n₀ + m₀) (le_trans hm₁_le_n₀ (Nat.le_add_right n₀ m₀))
              (syrSumWeightLifted n₀ (n₀ + m₀) S₀) +
        48 * syrSumProb n₀ S₀ * (X : ℝ) ^ (-(1 / 100 : ℝ)) +
        syrSumProb n₀ S₀ * err_next S₀ := by
      intro S₀ hS₀
      obtain ⟨hX8, h2S₀_le, _, _, _, _⟩ := htyp_props S₀ hS₀
      have hpf := syr_pushforward_dyadicOddMod3_two_sided hm₁_ge1 hm₁_le_n₀ hX8 Z₀ (F S₀)
      set q : ZMod (3 ^ m₁) → ℝ := projPush3 m₁ n₀ hm₁_le_n₀ (syrSumWeight n₀ S₀)
      have hq_nn : ∀ Z₁, 0 ≤ q Z₁ := fun Z₁ => Finset.sum_nonneg fun _ _ => syrSumWeight_nonneg n₀ S₀ _
      have hq_sum : ∑ Z₁ : ZMod (3 ^ m₁), q Z₁ = syrSumProb n₀ S₀ := by
        dsimp only [q]; unfold projPush3
        rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := projThreePow m₁ n₀ hm₁_le_n₀) (f := syrSumWeight n₀ S₀) (fun _ _ => Finset.mem_univ _)]
        exact sum_syrSumWeight_eq_syrSumProb n₀ S₀
      have hq_next :
          |∑ Z₁ : ZMod (3 ^ m₁), q Z₁ * probDyadicOddMod3 ⌊targetScale n₀ S₀ X⌋₊ m₁ Z₁ (F S₀) -
            syrSumProb n₀ S₀ * v S₀| ≤ syrSumProb n₀ S₀ * err_next S₀ := by
        calc
          |∑ Z₁ : ZMod (3 ^ m₁), q Z₁ * probDyadicOddMod3 ⌊targetScale n₀ S₀ X⌋₊ m₁ Z₁ (F S₀) -
              syrSumProb n₀ S₀ * v S₀|
              = |∑ Z₁ : ZMod (3 ^ m₁), (q Z₁ * probDyadicOddMod3 ⌊targetScale n₀ S₀ X⌋₊ m₁ Z₁ (F S₀) - q Z₁ * v S₀)| := by
                rw [← hq_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          _ ≤ ∑ Z₁ : ZMod (3 ^ m₁), |q Z₁ * probDyadicOddMod3 ⌊targetScale n₀ S₀ X⌋₊ m₁ Z₁ (F S₀) - q Z₁ * v S₀| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ Z₁ : ZMod (3 ^ m₁), q Z₁ * err_next S₀ := by
                apply Finset.sum_le_sum; intro Z₁ _
                rw [← mul_sub, abs_mul, abs_of_nonneg (hq_nn Z₁)]
                exact mul_le_mul_of_nonneg_left (hnext S₀ hS₀ Z₁) (hq_nn Z₁)
          _ = (∑ Z₁ : ZMod (3 ^ m₁), q Z₁) * err_next S₀ := by rw [← Finset.sum_mul]
          _ = syrSumProb n₀ S₀ * err_next S₀ := by rw [hq_sum]
      have h3m₀_le : ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) :=
        three_pow_le_rpow_tenth hlogX_400
          (le_trans hm₀ (Nat.floor_mono (Real.sqrt_le_sqrt (by have : c_m ≤ 1 := min_le_left _ _; nlinarith))))
      have h48_le :
          48 * syrSumProb n₀ S₀ * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) ≤
            48 * syrSumProb n₀ S₀ * (X : ℝ) ^ (-(1 / 100 : ℝ)) := by
        have hprod : ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) ≤ (X : ℝ) ^ (-(1 / 100 : ℝ)) := by
          have hm : ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (55 / 100 : ℝ) := by
            calc
              ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ)
                  ≤ (X : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (45 / 100 : ℝ) :=
                    mul_le_mul h3m₀_le h2S₀_le (by positivity) (by positivity)
              _ = (X : ℝ) ^ (55 / 100 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
          have hd : ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) ≤ (X : ℝ) ^ (-(45 / 100 : ℝ)) := by
            rw [div_le_iff₀ hX_pos]
            calc
              ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (55 / 100 : ℝ) := hm
              _ = (X : ℝ) ^ (-(45 / 100 : ℝ)) * (X : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
              _ = (X : ℝ) ^ (-(45 / 100 : ℝ)) * (X : ℝ) := by rw [Real.rpow_one]
          exact le_trans hd (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by norm_num))
        have hrew : 48 * syrSumProb n₀ S₀ * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) =
            (48 * syrSumProb n₀ S₀) * (((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ)) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hprod (mul_nonneg (by norm_num) (syrSumProb_nonneg n₀ S₀))
      have htri := abs_sub_le
        (probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals n₀ N).sum = S₀ ∧ F S₀ (syracuseIter n₀ N)))
        (∑ Z₁ : ZMod (3 ^ m₁), q Z₁ * probDyadicOddMod3 ⌊targetScale n₀ S₀ X⌋₊ m₁ Z₁ (F S₀))
        (syrSumProb n₀ S₀ * v S₀)
      linarith
    calc
      |∑ S₀ ∈ typS, (probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals n₀ N).sum = S₀ ∧ F S₀ (syracuseIter n₀ N)) -
            syrSumProb n₀ S₀ * v S₀)|
          ≤ ∑ S₀ ∈ typS, |probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals n₀ N).sum = S₀ ∧ F S₀ (syracuseIter n₀ N)) -
              syrSumProb n₀ S₀ * v S₀| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S₀ ∈ typS, (2 * osc3 m₁ (n₀ + m₀) (le_trans hm₁_le_n₀ (Nat.le_add_right n₀ m₀))
              (syrSumWeightLifted n₀ (n₀ + m₀) S₀) +
            48 * syrSumProb n₀ S₀ * (X : ℝ) ^ (-(1 / 100 : ℝ)) +
            syrSumProb n₀ S₀ * err_next S₀) := Finset.sum_le_sum hterm
      _ = 2 * (∑ S₀ ∈ typS, osc3 m₁ (n₀ + m₀) (le_trans hm₁_le_n₀ (Nat.le_add_right n₀ m₀))
              (syrSumWeightLifted n₀ (n₀ + m₀) S₀)) +
          48 * (∑ S₀ ∈ typS, syrSumProb n₀ S₀) * (X : ℝ) ^ (-(1 / 100 : ℝ)) +
          ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * err_next S₀ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ K_osc_eff * (Real.log (X : ℝ)) ^ (-(A : ℝ)) +
          48 * 1 * (K_exp * (Real.log (X : ℝ)) ^ (-(A : ℝ))) +
          ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * err_next S₀ := by
            have hsum_le1 : ∑ S₀ ∈ typS, syrSumProb n₀ S₀ ≤ 1 :=
              le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => syrSumProb_nonneg n₀ _)) (sum_syrSumProb_le_one n₀ _)
            have h48_bound : 48 * (∑ S₀ ∈ typS, syrSumProb n₀ S₀) * (X : ℝ) ^ (-(1 / 100 : ℝ)) ≤
                48 * 1 * (K_exp * (Real.log (X : ℝ)) ^ (-(A : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsum_le1 (by norm_num)) hX_pow_le (by positivity) (by norm_num)
            linarith
      _ = (K_osc_eff + 48 * K_exp) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) +
          ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * err_next S₀ := by ring
  -- Step 6: Recombine typical + atypical events on `dyadicOddMod3 X m₀ Z₀`.
  have hprob_split :
      probDyadicOddMod3 X m₀ Z₀ (fun N => F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) =
        probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals n₀ N).sum ∈ typS ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) +
        probDyadicOddMod3 X m₀ Z₀ (fun N => ¬ ((syracuseVals n₀ N).sum ∈ typS) ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) := by
    unfold probDyadicOddMod3; rw [← add_div]; congr 1
    have hdisj : Disjoint
        ((dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals n₀ N).sum ∈ typS ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)))
        ((dyadicOddMod3 X m₀ Z₀).filter (fun N => ¬ ((syracuseVals n₀ N).sum ∈ typS) ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N))) := by
      rw [Finset.disjoint_left]; intro N h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hunion :
        (dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals n₀ N).sum ∈ typS ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) ∪
        (dyadicOddMod3 X m₀ Z₀).filter (fun N => ¬ ((syracuseVals n₀ N).sum ∈ typS) ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) =
        (dyadicOddMod3 X m₀ Z₀).filter (fun N => F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) := by
      ext N; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hN, _, hF⟩ | ⟨hN, _, hF⟩) <;> exact ⟨hN, hF⟩
      · rintro ⟨hN, hF⟩
        by_cases hmem : (syracuseVals n₀ N).sum ∈ typS
        · exact Or.inl ⟨hN, hmem, hF⟩
        · exact Or.inr ⟨hN, hmem, hF⟩
    have hc : ((dyadicOddMod3 X m₀ Z₀).filter (fun N => F (syracuseVals n₀ N).sum (syracuseIter n₀ N))).card =
        ((dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals n₀ N).sum ∈ typS ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N))).card +
        ((dyadicOddMod3 X m₀ Z₀).filter (fun N => ¬ ((syracuseVals n₀ N).sum ∈ typS) ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N))).card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hcR : (((dyadicOddMod3 X m₀ Z₀).filter (fun N => F (syracuseVals n₀ N).sum (syracuseIter n₀ N))).card : ℝ) =
        (((dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals n₀ N).sum ∈ typS ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N))).card : ℝ) +
        (((dyadicOddMod3 X m₀ Z₀).filter (fun N => ¬ ((syracuseVals n₀ N).sum ∈ typS) ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N))).card : ℝ) := by
      exact_mod_cast hc
    convert hcR using 2 <;> (congr 2; ext N; simp)
  have hatyp_nn : 0 ≤ probDyadicOddMod3 X m₀ Z₀ (fun N => ¬ ((syracuseVals n₀ N).sum ∈ typS) ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) :=
    probDyadicOddMod3_nonneg _ _ _ _
  have hatyp_le : probDyadicOddMod3 X m₀ Z₀ (fun N => ¬ ((syracuseVals n₀ N).sum ∈ typS) ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) ≤
      (K_tail + 34 * K_exp) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
    le_trans (probDyadicOddMod3_mono X m₀ Z₀ fun _ _ h => h.1) htail_emp
  refine ⟨?_, ?_⟩
  · have hK_le : K_tail ≤ K_step := by
      dsimp only [K_step]
      have h1 : 0 ≤ K_tail := by positivity
      have h2 : 0 ≤ K_osc_eff := by positivity
      have h3 : 0 ≤ K_crt_eff := by positivity
      linarith
    exact le_trans htail_iid (mul_le_mul_of_nonneg_right hK_le (by positivity))
  · rw [hprob_split]
    have hrew :
        (probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals n₀ N).sum ∈ typS ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) +
          probDyadicOddMod3 X m₀ Z₀ (fun N => ¬ ((syracuseVals n₀ N).sum ∈ typS) ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N))) -
          ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * v S₀ =
        (probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals n₀ N).sum ∈ typS ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) -
          ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * v S₀) +
        probDyadicOddMod3 X m₀ Z₀ (fun N => ¬ ((syracuseVals n₀ N).sum ∈ typS) ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) := by ring
    rw [hrew]
    calc
      |(probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals n₀ N).sum ∈ typS ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) -
            ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * v S₀) +
          probDyadicOddMod3 X m₀ Z₀ (fun N => ¬ ((syracuseVals n₀ N).sum ∈ typS) ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N))|
          ≤ |probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals n₀ N).sum ∈ typS ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) -
              ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * v S₀| +
            |probDyadicOddMod3 X m₀ Z₀ (fun N => ¬ ((syracuseVals n₀ N).sum ∈ typS) ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N))| :=
            abs_add_le _ _
      _ = |probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals n₀ N).sum ∈ typS ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) -
              ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * v S₀| +
            probDyadicOddMod3 X m₀ Z₀ (fun N => ¬ ((syracuseVals n₀ N).sum ∈ typS) ∧ F (syracuseVals n₀ N).sum (syracuseIter n₀ N)) := by
            rw [abs_of_nonneg hatyp_nn]
      _ ≤ ((K_osc_eff + 48 * K_exp) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) +
            ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * err_next S₀) +
          (K_tail + 34 * K_exp) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
            add_le_add htyp_main hatyp_le
      _ ≤ K_step * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + ∑ S₀ ∈ typS, syrSumProb n₀ S₀ * err_next S₀ := by
            dsimp only [K_step, K_crt_eff]
            have hKtail_nn : 0 ≤ K_tail * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by positivity
            linarith

/-- **Master Dynamic Pushforward Transfer Theorem (`dynamic_pushforward_transfer_general`)**:
Unifies Corollary 5.3, Theorem 5.2, Corollary 5.3b, and Theorem 5.4 via strong induction on `m`
with the penultimate half-split (`17/10`) and Lyapunov geometric-series potential
`B(X) = (2 K_step / (1 - c)) * (L_cur^(-A) - c * (log X)^(-A))`. -/
theorem dynamic_pushforward_transfer_general (A : ℕ) (hA : 1 ≤ A) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta) :
    ∃ (D_A L_0 C_dyn : ℝ), 0 < D_A ∧ 400 ≤ L_0 ∧ 0 < C_dyn ∧
      ∀ {L_cur : ℝ}, L_0 ≤ L_cur →
      ∀ {X m m₀ : ℕ},
        L_cur + D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
          Real.log (X : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ) →
        (m = 0 ∨ ρ * Real.log (X : ℝ) ≤ (m : ℝ)) →
        m₀ ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (X : ℝ))⌋₊ →
        ∀ (Z₀ : ZMod (3 ^ m₀)) (G : ℕ → ℕ → Prop) (v : ℕ → ℝ) (ε_term : ℝ),
          (∀ S, 0 ≤ v S ∧ v S ≤ 1) →
          0 ≤ ε_term →
          (∀ (Y m' : ℕ) (Z' : ZMod (3 ^ m')) (S : ℕ),
            L_cur ≤ Real.log (Y : ℝ) →
            Real.log (Y : ℝ) ≤ Real.log (X : ℝ) →
            m' ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊ →
            |probDyadicOddMod3 Y m' Z' (G S) - v S| ≤ ε_term) →
          |probDyadicOddMod3 X m₀ Z₀ (fun N => G (syracuseVals m N).sum (syracuseIter m N)) -
            syrSumExp m v| ≤ C_dyn * L_cur ^ (-(A : ℝ)) + ε_term := by
  have hρ_half : ρ ≤ tvBeta / 2 := by linarith [tvBeta_bounds.1]
  obtain ⟨L_sc, hL_sc400, hsc⟩ := typSWindow_scale_bounds A hρ0 hρ_half
  obtain ⟨L_step, K_step, hL_step400, hK_step_pos, hstep⟩ := tv_one_block_step A hA hρ0 hρ_half
  set c_m : ℝ := min 1 (100 * ρ)
  set θ : ℝ := 1 - (1 / 2 : ℝ) * ρ * Real.log (4 / 3 : ℝ)
  have hθ_lt1 : θ < 1 := by
    dsimp only [θ]
    have := mul_pos hρ0 log_four_thirds_pos_tv
    linarith
  have hθ_ge : (9 / 10 : ℝ) ≤ θ := by
    dsimp only [θ]
    have h1 : ρ * Real.log (4 / 3 : ℝ) ≤ tvBeta * Real.log (4 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [tvBeta_bounds.1]) (le_of_lt log_four_thirds_pos_tv)
    have h2 := tvBeta_mul_log_four_thirds_bounds.2
    linarith
  have hθ_pos : 0 < θ := by linarith
  set c : ℝ := θ ^ A
  have hc_lt1 : c < 1 := pow_lt_one₀ (le_of_lt hθ_pos) hθ_lt1 (by omega)
  have hc_pos : 0 < c := pow_pos hθ_pos A
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
  set γ_rt : ℝ := 1 - Real.sqrt θ
  have hγ_rt_pos : 0 < γ_rt := by
    dsimp only [γ_rt]
    have h : Real.sqrt θ < 1 := by
      have := Real.sqrt_lt_sqrt (le_of_lt hθ_pos) hθ_lt1
      rwa [Real.sqrt_one] at this
    linarith
  set D_A : ℝ := (2 * Real.sqrt (12 * ((A + 2 : ℕ) : ℝ))) / γ_rt
  have hD_A_pos : 0 < D_A := by positivity
  set L_0 : ℝ := max (max L_sc L_step) (max 400 (max (40 / tvBeta) (4 / γ_rt ^ 2)))
  set C_dyn : ℝ := 2 * K_step / (1 - c)
  have hC_dyn_pos : 0 < C_dyn := by positivity
  refine ⟨D_A, L_0, C_dyn, hD_A_pos, le_trans (le_max_left _ _) (le_max_right _ _), hC_dyn_pos, ?_⟩
  intro L_cur hL_cur
  -- Stronger inductive bound with Lyapunov potential `B(X) := C_dyn * (L_cur^(-A) - c * (log X)^(-A))`.
  suffices hstrong : ∀ (m X m₀ : ℕ),
      L_cur + D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
        Real.log (X : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ) →
      (m = 0 ∨ ρ * Real.log (X : ℝ) ≤ (m : ℝ)) →
      m₀ ≤ ⌊Real.sqrt (c_m * Real.log (X : ℝ))⌋₊ →
      ∀ (Z₀ : ZMod (3 ^ m₀)) (G : ℕ → ℕ → Prop) (v : ℕ → ℝ) (ε_term : ℝ),
        (∀ S, 0 ≤ v S ∧ v S ≤ 1) →
        0 ≤ ε_term →
        (∀ (Y m' : ℕ) (Z' : ZMod (3 ^ m')) (S : ℕ),
          L_cur ≤ Real.log (Y : ℝ) →
          Real.log (Y : ℝ) ≤ Real.log (X : ℝ) →
          m' ≤ ⌊Real.sqrt (c_m * Real.log (Y : ℝ))⌋₊ →
          |probDyadicOddMod3 Y m' Z' (G S) - v S| ≤ ε_term) →
        |probDyadicOddMod3 X m₀ Z₀ (fun N => G (syracuseVals m N).sum (syracuseIter m N)) -
          syrSumExp m v| ≤
          C_dyn * (L_cur ^ (-(A : ℝ)) - c * (Real.log (X : ℝ)) ^ (-(A : ℝ))) + ε_term by
    intro X m m₀ hslack hm_case hm₀ Z₀ G v ε_term hv hε hterm
    have h1 := hstrong m X m₀ hslack hm_case hm₀ Z₀ G v ε_term hv hε hterm
    have hX_ge : L_cur ≤ Real.log (X : ℝ) := by
      have hmnn : 0 ≤ (m : ℝ) * Real.log (4 / 3 : ℝ) :=
        mul_nonneg (Nat.cast_nonneg m) (le_of_lt log_four_thirds_pos_tv)
      have hrt : 0 ≤ D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by positivity
      linarith
    have hlogX_pos : 0 < Real.log (X : ℝ) := by
      have : 400 ≤ L_cur := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_cur
      linarith
    have hsub_le : C_dyn * (L_cur ^ (-(A : ℝ)) - c * (Real.log (X : ℝ)) ^ (-(A : ℝ))) ≤
        C_dyn * L_cur ^ (-(A : ℝ)) := by
      have hnn : 0 ≤ C_dyn * (c * (Real.log (X : ℝ)) ^ (-(A : ℝ))) := by positivity
      linarith
    linarith
  -- Prove `hstrong` by strong induction on `m`!
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro X m₀ hslack hm_case hm₀ Z₀ G v ε_term hv hε hterm
    have hL_400 : 400 ≤ L_cur := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_cur
    have hL_sc_le : L_sc ≤ L_cur := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_cur
    have hL_step_le : L_step ≤ L_cur := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_cur
    have hL_β : 40 / tvBeta ≤ L_cur :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hL_cur
    have hL_γ : 4 / γ_rt ^ 2 ≤ L_cur :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hL_cur
    have hlogX_ge_Lcur : L_cur ≤ Real.log (X : ℝ) := by
      have hmnn : 0 ≤ (m : ℝ) * Real.log (4 / 3 : ℝ) :=
        mul_nonneg (Nat.cast_nonneg m) (le_of_lt log_four_thirds_pos_tv)
      have hrt : 0 ≤ D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by positivity
      linarith
    have hlogX_400 : 400 ≤ Real.log (X : ℝ) := by linarith
    have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
    have hLcur_pos : 0 < L_cur := by linarith
    -- Base case `m = 0`: immediate from `hterm`!
    by_cases hm0 : m = 0
    · subst hm0
      rw [syrSumExp_zero (fun S => (hv S).1)]
      have hcongr : probDyadicOddMod3 X m₀ Z₀ (fun N => G (syracuseVals 0 N).sum (syracuseIter 0 N)) =
          probDyadicOddMod3 X m₀ Z₀ (G 0) :=
        probDyadicOddMod3_congr X m₀ Z₀ fun _ _ => by simp [syracuseVals, syracuseIter_zero]
      rw [hcongr]
      have h0 := hterm X m₀ Z₀ 0 hlogX_ge_Lcur le_rfl hm₀
      have hB_nn : 0 ≤ C_dyn * (L_cur ^ (-(A : ℝ)) - c * (Real.log (X : ℝ)) ^ (-(A : ℝ))) := by
        have hrpow : (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ L_cur ^ (-(A : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hLcur_pos hlogX_ge_Lcur (by linarith [Nat.cast_nonneg (α := ℝ) A])
        have h1 : c * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ 1 * L_cur ^ (-(A : ℝ)) :=
          mul_le_mul (le_of_lt hc_lt1) hrpow (by positivity) (by norm_num)
        exact mul_nonneg (le_of_lt hC_dyn_pos) (by linarith)
      linarith
    · -- Inductive step `m ≥ 1` (`ρ * log X ≤ m`): choose `n₀` with penultimate half-split at `17/10` (Report S Fix 2).
      have hm_ge_ρ : ρ * Real.log (X : ℝ) ≤ (m : ℝ) := hm_case.resolve_left hm0
      let n₀ : ℕ :=
        if (m : ℝ) ≤ tvBeta * Real.log (X : ℝ) then m
        else if (m : ℝ) ≤ (17 / 10 : ℝ) * tvBeta * Real.log (X : ℝ) then m / 2
        else ⌊tvBeta * Real.log (X : ℝ)⌋₊
      have hβlog_ge40 : (40 : ℝ) ≤ tvBeta * Real.log (X : ℝ) := by
        have h1 : (40 : ℝ) ≤ L_cur * tvBeta := (div_le_iff₀ (by linarith [tvBeta_bounds.1])).mp hL_β
        have h2 := mul_le_mul_of_nonneg_left hlogX_ge_Lcur (by linarith [tvBeta_bounds.1] : (0 : ℝ) ≤ tvBeta)
        linarith
      have hρX_le_twofifths : ρ * Real.log (X : ℝ) ≤ (2 / 5 : ℝ) * tvBeta * Real.log (X : ℝ) := by
        have := mul_le_mul_of_nonneg_right hρle (le_of_lt hlogX_pos)
        linarith
      have hn₀_lo : ρ * Real.log (X : ℝ) ≤ (n₀ : ℝ) := by
        dsimp only [n₀]
        split_ifs with h1 h2
        · exact hm_ge_ρ
        · have hm_gt : tvBeta * Real.log (X : ℝ) < (m : ℝ) := not_le.mp h1
          have h2div : (m : ℝ) - 1 ≤ 2 * ((m / 2 : ℕ) : ℝ) := by
            have : m - 1 ≤ 2 * (m / 2) := by omega
            have hcast : ((m - 1 : ℕ) : ℝ) ≤ ((2 * (m / 2) : ℕ) : ℝ) := by exact_mod_cast this
            have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
            rw [Nat.cast_sub hm1, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
            exact hcast
          linarith
        · have hfl := Nat.lt_floor_add_one (tvBeta * Real.log (X : ℝ))
          linarith
      have hn₀_hi : (n₀ : ℝ) ≤ tvBeta * Real.log (X : ℝ) := by
        dsimp only [n₀]
        split_ifs with h1 h2
        · exact h1
        · have h2div : 2 * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
            have : 2 * (m / 2) ≤ m := by omega
            have hcast : ((2 * (m / 2) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
            push_cast at hcast; exact hcast
          linarith
        · exact Nat.floor_le (by positivity)
      have hn₀_le_m : n₀ ≤ m := by
        dsimp only [n₀]
        split_ifs with h1 h2
        · exact le_rfl
        · exact Nat.div_le_self m 2
        · have hm_gt : (17 / 10 : ℝ) * tvBeta * Real.log (X : ℝ) < (m : ℝ) := not_le.mp h2
          have hfl : (⌊tvBeta * Real.log (X : ℝ)⌋₊ : ℝ) ≤ tvBeta * Real.log (X : ℝ) := Nat.floor_le (by positivity)
          have : (⌊tvBeta * Real.log (X : ℝ)⌋₊ : ℝ) ≤ (m : ℝ) := by linarith
          exact_mod_cast this
      obtain ⟨hm₁_ge1, hm₁_le_n₀, hm₀_sq, hn₀_1, htyp_props⟩ :=
        hsc (le_trans hL_sc_le hlogX_ge_Lcur) hn₀_lo hn₀_hi hm₀
      set m' : ℕ := m - n₀
      have hm'_lt : m' < m := by omega
      have hm_eq_add : n₀ + m' = m := Nat.add_sub_of_le hn₀_le_m
      have hm'_case : ∀ S₀ ∈ typSWindow A n₀,
          m' = 0 ∨ ρ * Real.log ((⌊targetScale n₀ S₀ X⌋₊ : ℕ) : ℝ) ≤ (m' : ℝ) := by
        intro S₀ hS₀
        obtain ⟨_, _, _, hlogY_hi, _, _⟩ := htyp_props S₀ hS₀
        have hlogY_le_X : Real.log ((⌊targetScale n₀ S₀ X⌋₊ : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
          have := mul_le_mul_of_nonneg_right (le_of_lt hθ_lt1) (le_of_lt hlogX_pos)
          linarith
        have hρY_le : ρ * Real.log ((⌊targetScale n₀ S₀ X⌋₊ : ℕ) : ℝ) ≤ (2 / 5 : ℝ) * tvBeta * Real.log (X : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hlogY_le_X (le_of_lt hρ0)) hρX_le_twofifths
        by_cases h1 : (m : ℝ) ≤ tvBeta * Real.log (X : ℝ)
        · left
          have hn₀_eq : n₀ = m := by dsimp only [n₀]; simp [h1]
          dsimp only [m']; omega
        · by_cases h2 : (m : ℝ) ≤ (17 / 10 : ℝ) * tvBeta * Real.log (X : ℝ)
          · right
            have hn₀_eq : n₀ = m / 2 := by dsimp only [n₀]; simp [h1, h2]
            have hm_gt : tvBeta * Real.log (X : ℝ) < (m : ℝ) := not_le.mp h1
            have hsub : (m : ℝ) / 2 ≤ (m' : ℝ) := by
              have : m ≤ 2 * (m - m / 2) := by omega
              have hcast : (m : ℝ) ≤ 2 * ((m - m / 2 : ℕ) : ℝ) := by exact_mod_cast this
              have hm'_eq : m' = m - m / 2 := by dsimp only [m']; rw [hn₀_eq]
              rw [hm'_eq]; linarith
            linarith
          · right
            have hn₀_eq : n₀ = ⌊tvBeta * Real.log (X : ℝ)⌋₊ := by dsimp only [n₀]; simp [h1, h2]
            have hm_gt : (17 / 10 : ℝ) * tvBeta * Real.log (X : ℝ) < (m : ℝ) := not_le.mp h2
            have hfl : (⌊tvBeta * Real.log (X : ℝ)⌋₊ : ℝ) ≤ tvBeta * Real.log (X : ℝ) := Nat.floor_le (by positivity)
            have hle_nat : ⌊tvBeta * Real.log (X : ℝ)⌋₊ ≤ m := by
              have : (⌊tvBeta * Real.log (X : ℝ)⌋₊ : ℝ) ≤ (m : ℝ) := by linarith
              exact_mod_cast this
            have hsub : (m' : ℝ) = (m : ℝ) - (⌊tvBeta * Real.log (X : ℝ)⌋₊ : ℝ) := by
              have hm'_eq : m' = m - ⌊tvBeta * Real.log (X : ℝ)⌋₊ := by dsimp only [m']; rw [hn₀_eq]
              rw [hm'_eq]; exact Nat.cast_sub hle_nat
            linarith
      -- Apply the IH to every `S₀ ∈ typSWindow A n₀` and every `Z₁ : ZMod (3 ^ m₁)`!
      set m₁ := ⌊Real.sqrt ((9 / 10 : ℝ) * c_m * Real.log (X : ℝ))⌋₊
      set lam := Real.sqrt (12 * ((A + 2 : ℕ) : ℝ) * Real.log (n₀ : ℝ)) * Real.sqrt (n₀ : ℝ)
      let F_step : ℕ → ℕ → Prop := fun S₀ M => G (S₀ + (syracuseVals m' M).sum) (syracuseIter m' M)
      let v_step : ℕ → ℝ := fun S₀ => syrSumExp m' (fun S₁ => v (S₀ + S₁))
      let err_next : ℕ → ℝ := fun S₀ =>
        if S₀ ∈ typSWindow A n₀ then
          C_dyn * (L_cur ^ (-(A : ℝ)) - c * (Real.log ((⌊targetScale n₀ S₀ X⌋₊ : ℕ) : ℝ)) ^ (-(A : ℝ))) + ε_term
        else 0
      have hnext_ih : ∀ S₀ ∈ typSWindow A n₀, ∀ Z₁ : ZMod (3 ^ m₁),
          |probDyadicOddMod3 ⌊targetScale n₀ S₀ X⌋₊ m₁ Z₁ (F_step S₀) - v_step S₀| ≤ err_next S₀ := by
        intro S₀ hS₀ Z₁
        dsimp only [err_next]
        simp only [hS₀, ↓reduceIte]
        obtain ⟨_, _, hlogY_lo, hlogY_hi, hm₁_le_Y, hlog_abs⟩ := htyp_props S₀ hS₀
        set Y_nat := ⌊targetScale n₀ S₀ X⌋₊
        have hlogY_pos : 0 < Real.log (Y_nat : ℝ) := by linarith
        -- Key slack preservation: `slack(Y_nat, m') ≥ slack(X, m) ≥ L_cur`!
        have hslack_Y :
            L_cur + D_A * Real.sqrt (Real.log (Y_nat : ℝ) * Real.log (Real.log (Y_nat : ℝ))) ≤
              Real.log (Y_nat : ℝ) - (m' : ℝ) * Real.log (4 / 3 : ℝ) := by
          have hlogY_le_θX : Real.log (Y_nat : ℝ) ≤ θ * Real.log (X : ℝ) := hlogY_hi
          have hlogY_le_X : Real.log (Y_nat : ℝ) ≤ Real.log (X : ℝ) := by
            have := mul_le_mul_of_nonneg_right (le_of_lt hθ_lt1) (le_of_lt hlogX_pos)
            linarith
          have hlogX_ge_e : Real.exp 1 ≤ Real.log (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
          have hloglogX_ge1 : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
            have := Real.log_le_log (Real.exp_pos 1) hlogX_ge_e; rwa [Real.log_exp] at this
          have hloglogY_le : Real.log (Real.log (Y_nat : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
            Real.log_le_log hlogY_pos hlogY_le_X
          have hrt_shrink :
              Real.sqrt (Real.log (Y_nat : ℝ) * Real.log (Real.log (Y_nat : ℝ))) ≤
                Real.sqrt θ * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
            rw [← Real.sqrt_mul (le_of_lt hθ_pos)]
            apply Real.sqrt_le_sqrt
            have h1 : Real.log (Y_nat : ℝ) * Real.log (Real.log (Y_nat : ℝ)) ≤
                (θ * Real.log (X : ℝ)) * Real.log (Real.log (X : ℝ)) :=
              mul_le_mul hlogY_le_θX hloglogY_le (Real.log_nonneg (by linarith)) (by positivity)
            linarith
          have hgain :
              2 * Real.sqrt (12 * ((A + 2 : ℕ) : ℝ)) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
                D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) -
                  D_A * Real.sqrt (Real.log (Y_nat : ℝ) * Real.log (Real.log (Y_nat : ℝ))) := by
            have h1 : D_A * γ_rt = 2 * Real.sqrt (12 * ((A + 2 : ℕ) : ℝ)) := by
              dsimp only [D_A]; field_simp [ne_of_gt hγ_rt_pos]
            have h2 := mul_le_mul_of_nonneg_left hrt_shrink (le_of_lt hD_A_pos)
            have h3 : D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) -
                D_A * (Real.sqrt θ * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) =
                (D_A * γ_rt) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
              dsimp only [γ_rt]; ring
            rw [h1] at h3
            linarith
          have hloss : lam * Real.log 2 + 1 ≤
              2 * Real.sqrt (12 * ((A + 2 : ℕ) : ℝ)) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
            have hn₀_le_logX : (n₀ : ℝ) ≤ Real.log (X : ℝ) := by
              have := mul_le_mul_of_nonneg_right tvBeta_bounds.2 (le_of_lt hlogX_pos)
              linarith
            have hlogn_le : Real.log (n₀ : ℝ) ≤ Real.log (Real.log (X : ℝ)) :=
              Real.log_le_log (Nat.cast_pos.mpr hn₀_1) hn₀_le_logX
            have hlam_le_rt : lam ≤ Real.sqrt (12 * ((A + 2 : ℕ) : ℝ)) *
                Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
              dsimp only [lam]
              rw [Real.sqrt_mul (by positivity), mul_assoc, ← Real.sqrt_mul (Real.log_nonneg (by exact_mod_cast hn₀_1))]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.sqrt_le_sqrt
              have := mul_le_mul hlogn_le hn₀_le_logX (by positivity) (by linarith)
              linarith
            have hrt_ge20 : (20 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
              have hsq : (20 : ℝ) ^ 2 ≤ Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) := by
                have h1 := mul_le_mul hlogX_400 hloglogX_ge1 (by norm_num) (by linarith)
                linarith
              have := Real.sqrt_le_sqrt hsq
              rwa [Real.sqrt_sq (by norm_num)] at this
            have hA_ge1 : (1 : ℝ) ≤ Real.sqrt (12 * ((A + 2 : ℕ) : ℝ)) := by
              have hA2 : (1 : ℝ) ≤ ((A + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ A + 2 by omega)
              have := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ 12 * ((A + 2 : ℕ) : ℝ) by linarith)
              rwa [Real.sqrt_sq (by norm_num)] at this
            have hlam_log2 : lam * Real.log 2 ≤ Real.sqrt (12 * ((A + 2 : ℕ) : ℝ)) *
                Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
              have hrt_nn : 0 ≤ Real.sqrt (12 * ((A + 2 : ℕ) : ℝ)) *
                  Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by positivity
              have h1 := mul_le_mul_of_nonneg_right hlam_le_rt (le_of_lt log_two_pos_tv)
              have h2 := mul_le_mul_of_nonneg_left (le_of_lt log_two_bounds_tv.2) hrt_nn
              linarith
            have hone_le : (1 : ℝ) ≤ Real.sqrt (12 * ((A + 2 : ℕ) : ℝ)) *
                Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
              have := mul_le_mul hA_ge1 hrt_ge20 (by norm_num) (by positivity)
              linarith
            linarith
          have hm'_cast : (m' : ℝ) = (m : ℝ) - (n₀ : ℝ) := Nat.cast_sub hn₀_le_m
          have hlogY_diff := (abs_le.mp hlog_abs).1
          rw [hm'_cast]
          linarith
        have hlogY_le_X_ih : Real.log (Y_nat : ℝ) ≤ Real.log (X : ℝ) := by
          have := mul_le_mul_of_nonneg_right (le_of_lt hθ_lt1) (le_of_lt hlogX_pos)
          linarith
        exact ih m' hm'_lt Y_nat m₁ hslack_Y (hm'_case S₀ hS₀) hm₁_le_Y Z₁
          (fun S₁ M => G (S₀ + S₁) M) (fun S₁ => v (S₀ + S₁)) ε_term
          (fun S₁ => hv (S₀ + S₁)) hε
          (fun Y' m'' Z'' S₁ hY' hY'le hm'' =>
            hterm Y' m'' Z'' (S₀ + S₁) hY' (le_trans hY'le hlogY_le_X_ih) hm'')
      have hv_step_bounds : ∀ S₀, 0 ≤ v_step S₀ ∧ v_step S₀ ≤ 1 := fun S₀ =>
        ⟨syrSumExp_nonneg m' (fun S₁ => (hv (S₀ + S₁)).1) (fun S₁ => (hv (S₀ + S₁)).2),
         syrSumExp_le_one m' (fun S₁ => (hv (S₀ + S₁)).2)⟩
      have herr_next_nn : ∀ S₀, 0 ≤ err_next S₀ := by
        intro S₀
        by_cases hS₀ : S₀ ∈ typSWindow A n₀
        · exact le_trans (abs_nonneg _) (hnext_ih S₀ hS₀ 0)
        · dsimp only [err_next]; simp [hS₀]
      -- Apply the single-block transfer lemma `hstep`!
      have ⟨htail_step, hmain_step⟩ :=
        hstep (le_trans hL_step_le hlogX_ge_Lcur) hn₀_lo hn₀_hi hm₀ Z₀ F_step v_step err_next
          hv_step_bounds herr_next_nn hnext_ih
      -- Lyapunov contraction on every `S₀ ∈ typSWindow A n₀`!
      have herr_lyap : ∀ S₀ ∈ typSWindow A n₀,
          err_next S₀ ≤
            C_dyn * (L_cur ^ (-(A : ℝ)) - c * (Real.log (X : ℝ)) ^ (-(A : ℝ))) -
              2 * K_step * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + ε_term := by
        intro S₀ hS₀
        dsimp only [err_next]
        simp only [hS₀, ↓reduceIte]
        obtain ⟨_, _, hlogY_lo, hlogY_hi, _, _⟩ := htyp_props S₀ hS₀
        set Y_nat := ⌊targetScale n₀ S₀ X⌋₊
        have hlogY_pos : 0 < Real.log (Y_nat : ℝ) := by linarith
        have hrpow_Y :
            (θ * Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ (Real.log (Y_nat : ℝ)) ^ (-(A : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hlogY_pos hlogY_hi (by linarith [Nat.cast_nonneg (α := ℝ) A])
        have hc_mul_Y : (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ c * (Real.log (Y_nat : ℝ)) ^ (-(A : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hrpow_Y (le_of_lt hc_pos)
          have hmul : c * (θ * Real.log (X : ℝ)) ^ (-(A : ℝ)) = (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
            rw [Real.mul_rpow (le_of_lt hθ_pos) (le_of_lt hlogX_pos), ← mul_assoc]
            have hc_cancel : c * θ ^ (-(A : ℝ)) = 1 := by
              dsimp only [c]
              rw [← Real.rpow_natCast θ A, ← Real.rpow_add hθ_pos]
              simp
            rw [hc_cancel, one_mul]
          linarith
        have hCdyn_id : C_dyn * (1 - c) = 2 * K_step := by
          dsimp only [C_dyn]; field_simp [ne_of_gt h1c_pos]
        have hmono : C_dyn * (L_cur ^ (-(A : ℝ)) - c * (Real.log (Y_nat : ℝ)) ^ (-(A : ℝ))) ≤
            C_dyn * (L_cur ^ (-(A : ℝ)) - (Real.log (X : ℝ)) ^ (-(A : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hC_dyn_pos)
        have hident : C_dyn * (L_cur ^ (-(A : ℝ)) - (Real.log (X : ℝ)) ^ (-(A : ℝ))) =
            C_dyn * (L_cur ^ (-(A : ℝ)) - c * (Real.log (X : ℝ)) ^ (-(A : ℝ))) -
              (C_dyn * (1 - c)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by ring
        rw [hCdyn_id] at hident
        linarith
      have hlyap_rhs_nn :
          0 ≤ C_dyn * (L_cur ^ (-(A : ℝ)) - c * (Real.log (X : ℝ)) ^ (-(A : ℝ))) -
                2 * K_step * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + ε_term := by
        have hCdyn_id : C_dyn * (1 - c) = 2 * K_step := by
          dsimp only [C_dyn]; field_simp [ne_of_gt h1c_pos]
        have hrpow : (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ L_cur ^ (-(A : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hLcur_pos hlogX_ge_Lcur (by linarith [Nat.cast_nonneg (α := ℝ) A])
        have h1 : C_dyn * (L_cur ^ (-(A : ℝ)) - (Real.log (X : ℝ)) ^ (-(A : ℝ))) =
            C_dyn * (L_cur ^ (-(A : ℝ)) - c * (Real.log (X : ℝ)) ^ (-(A : ℝ))) -
              (C_dyn * (1 - c)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by ring
        rw [hCdyn_id] at h1
        have h2 : 0 ≤ C_dyn * (L_cur ^ (-(A : ℝ)) - (Real.log (X : ℝ)) ^ (-(A : ℝ))) :=
          mul_nonneg (le_of_lt hC_dyn_pos) (by linarith)
        linarith
      have hsum_err_le :
          ∑ S₀ ∈ typSWindow A n₀, syrSumProb n₀ S₀ * err_next S₀ ≤
            C_dyn * (L_cur ^ (-(A : ℝ)) - c * (Real.log (X : ℝ)) ^ (-(A : ℝ))) -
              2 * K_step * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + ε_term := by
        calc
          ∑ S₀ ∈ typSWindow A n₀, syrSumProb n₀ S₀ * err_next S₀
              ≤ ∑ S₀ ∈ typSWindow A n₀, syrSumProb n₀ S₀ *
                  (C_dyn * (L_cur ^ (-(A : ℝ)) - c * (Real.log (X : ℝ)) ^ (-(A : ℝ))) -
                    2 * K_step * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + ε_term) := by
                apply Finset.sum_le_sum; intro S₀ hS₀
                exact mul_le_mul_of_nonneg_left (herr_lyap S₀ hS₀) (syrSumProb_nonneg n₀ S₀)
          _ = (∑ S₀ ∈ typSWindow A n₀, syrSumProb n₀ S₀) *
                (C_dyn * (L_cur ^ (-(A : ℝ)) - c * (Real.log (X : ℝ)) ^ (-(A : ℝ))) -
                  2 * K_step * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + ε_term) := by
                rw [← Finset.sum_mul]
          _ ≤ 1 * (C_dyn * (L_cur ^ (-(A : ℝ)) - c * (Real.log (X : ℝ)) ^ (-(A : ℝ))) -
                2 * K_step * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + ε_term) := by
                have hsum_le1 : ∑ S₀ ∈ typSWindow A n₀, syrSumProb n₀ S₀ ≤ 1 :=
                  le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ => syrSumProb_nonneg n₀ _)) (sum_syrSumProb_le_one n₀ _)
                exact mul_le_mul_of_nonneg_right hsum_le1 hlyap_rhs_nn
          _ = C_dyn * (L_cur ^ (-(A : ℝ)) - c * (Real.log (X : ℝ)) ^ (-(A : ℝ))) -
                2 * K_step * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + ε_term := one_mul _
      -- Match `probDyadicOddMod3` event via `syracuseVals_sum_add` + `syracuseIter_add` and `syrSumExp_add_finset`.
      have hprob_eq :
          probDyadicOddMod3 X m₀ Z₀ (fun N => G (syracuseVals m N).sum (syracuseIter m N)) =
            probDyadicOddMod3 X m₀ Z₀ (fun N => F_step (syracuseVals n₀ N).sum (syracuseIter n₀ N)) := by
        apply probDyadicOddMod3_congr; intro N _
        dsimp only [F_step]
        rw [← syracuseVals_sum_add n₀ m' N, ← syracuseIter_add m' n₀ N, Nat.add_comm m' n₀, hm_eq_add]
      have hconv := syrSumExp_add_finset n₀ m' (typSWindow A n₀) (fun S => (hv S).1) (fun S => (hv S).2)
      rw [hm_eq_add] at hconv
      rw [hprob_eq]
      have htri := abs_sub_le
        (probDyadicOddMod3 X m₀ Z₀ (fun N => F_step (syracuseVals n₀ N).sum (syracuseIter n₀ N)))
        (∑ S₀ ∈ typSWindow A n₀, syrSumProb n₀ S₀ * v_step S₀)
        (syrSumExp m v)
      have hconv_symm :
          |∑ S₀ ∈ typSWindow A n₀, syrSumProb n₀ S₀ * v_step S₀ - syrSumExp m v| ≤
            1 - ∑ S₀ ∈ typSWindow A n₀, syrSumProb n₀ S₀ := by
        rw [abs_sub_comm]; exact hconv
      linarith

/-- On any sufficiently large dyadic residue class (`400 ≤ log Y`, `m' ≤ ⌊√(log Y)⌋₊`),
`dyadicOddMod3 Y m' Z'` is nonempty, so the probability of a constant predicate `P` is `1` or `0`. -/
private theorem probDyadicOddMod3_const_prop {Y m' : ℕ} (hlogY : 400 ≤ Real.log (Y : ℝ))
    (hm' : m' ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊) (Z' : ZMod (3 ^ m')) (P : Prop) :
    probDyadicOddMod3 Y m' Z' (fun _ => P) = if P then 1 else 0 := by
  have hY1 : 1 ≤ Y := by
    by_contra h; have hY0 : Y = 0 := by omega
    subst hY0; simp at hlogY; linarith
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
  have h3m' : ((3 ^ m' : ℕ) : ℝ) ≤ (Y : ℝ) ^ (1 / 10 : ℝ) :=
    three_pow_le_rpow_tenth hlogY hm'
  have h8 : (8 : ℝ) ≤ (Y : ℝ) ^ (9 / 10 : ℝ) := by
    have h1 : (8 : ℝ) ≤ Real.exp 360 := by have := Real.add_one_le_exp (360 : ℝ); linarith
    have h2 : Real.exp 360 ≤ (Y : ℝ) ^ (9 / 10 : ℝ) := by
      rw [Real.rpow_def_of_pos hY_pos]; exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have h8_3m' : 8 * 3 ^ m' ≤ Y := by
    have hR : (8 : ℝ) * ((3 ^ m' : ℕ) : ℝ) ≤ (Y : ℝ) := by
      calc
        (8 : ℝ) * ((3 ^ m' : ℕ) : ℝ)
            ≤ (Y : ℝ) ^ (9 / 10 : ℝ) * (Y : ℝ) ^ (1 / 10 : ℝ) :=
              mul_le_mul h8 h3m' (by positivity) (by positivity)
        _ = (Y : ℝ) ^ (9 / 10 + 1 / 10 : ℝ) := by rw [← Real.rpow_add hY_pos]
        _ = (Y : ℝ) := by norm_num
    have hcast : ((8 * 3 ^ m' : ℕ) : ℝ) ≤ (Y : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; exact hR
    exact_mod_cast hcast
  have hpos : 0 < (dyadicOddMod3 Y m' Z').card := card_dyadicOddMod3_pos h8_3m' Z'
  by_cases hP : P
  · simp only [hP, ↓reduceIte]
    exact probDyadicOddMod3_true hpos
  · simp only [hP, ↓reduceIte]
    unfold probDyadicOddMod3
    simp

/-- **Corollary 5.3 (`tv_dynamic_dyadicOddMod3`) — Dynamic-Horizon Multi-Block TV Coupling**:
For every `A ≥ 1`, all `L_cur ≥ L_0`, all `X, m, m₀` satisfying the dynamic slack condition
`L_cur + D_A √(log X log log X) ≤ log X - m log(4/3)` and `m₀ ≤ ⌊√(log X)⌋₊`, and EVERY
event `E : ℕ → Prop` on `S_m(N) = (syracuseVals m N).sum`,
`|probDyadicOddMod3 X m₀ Z₀ (E ∘ S_m) - syrSumLaw m E| ≤ C_dyn * L_cur^(-A)`. -/
theorem tv_dynamic_dyadicOddMod3 (A : ℕ) (hA : 1 ≤ A) :
    ∃ (D_A L_0 C_dyn : ℝ), 0 < D_A ∧ 400 ≤ L_0 ∧ 0 < C_dyn ∧
      ∀ {L_cur : ℝ}, L_0 ≤ L_cur →
      ∀ {X m m₀ : ℕ},
        L_cur + D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
          Real.log (X : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ) →
        m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊ →
        ∀ (Z₀ : ZMod (3 ^ m₀)) (E : ℕ → Prop),
          |probDyadicOddMod3 X m₀ Z₀ (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤
            C_dyn * L_cur ^ (-(A : ℝ)) := by
  set ρ : ℝ := (2 / 5 : ℝ) * tvBeta
  have hρ0 : 0 < ρ := mul_pos (by norm_num) (by linarith [tvBeta_bounds.1])
  have hcm_eq : min 1 (100 * ρ) = 1 := by
    apply min_eq_left
    dsimp only [ρ]
    linarith [tvBeta_bounds.1]
  obtain ⟨D_A, L_0, C_dyn0, hD_A_pos, hL_0_400, hC_dyn0_pos, hmaster⟩ :=
    dynamic_pushforward_transfer_general A hA hρ0 le_rfl
  obtain ⟨K_exp, hK_exp_pos, hexp_bound⟩ := exp_neg_mul_le_rpow_neg_tv A (c := 1 / 100) (by norm_num)
  set C_dyn : ℝ := max C_dyn0 (34 * K_exp)
  refine ⟨D_A, L_0, C_dyn, hD_A_pos, hL_0_400, lt_of_lt_of_le hC_dyn0_pos (le_max_left _ _), ?_⟩
  intro L_cur hL_cur X m m₀ hslack hm₀ Z₀ E
  have hLcur_400 : 400 ≤ L_cur := le_trans hL_0_400 hL_cur
  have hLcur_pos : 0 < L_cur := by linarith
  have hlogX_ge_Lcur : L_cur ≤ Real.log (X : ℝ) := by
    have hmnn : 0 ≤ (m : ℝ) * Real.log (4 / 3 : ℝ) :=
      mul_nonneg (Nat.cast_nonneg m) (le_of_lt log_four_thirds_pos_tv)
    have hrt : 0 ≤ D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by positivity
    linarith
  have hlogX_400 : 400 ≤ Real.log (X : ℝ) := by linarith
  have hX1 : 1 ≤ X := by
    by_contra h; have hX0 : X = 0 := by omega
    subst hX0; simp at hlogX_400; linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  by_cases hm_small : (m : ℝ) < ρ * Real.log (X : ℝ)
  · -- Small `m < ρ log X ≤ tvBeta log X`: direct base case `tv_base_dyadicOddMod3`!
    have hm_floor : m ≤ ⌊(1 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ := by
      apply Nat.le_floor
      have hρ_le_β : ρ ≤ tvBeta := by dsimp only [ρ]; linarith [tvBeta_bounds.1]
      have h1 := mul_le_mul_of_nonneg_right hρ_le_β (show 0 ≤ Real.log (X : ℝ) by linarith)
      have h2 : tvBeta * Real.log (X : ℝ) = (1 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2 := by
        unfold tvBeta; ring
      linarith
    have hbase := tv_base_dyadicOddMod3 hlogX_400 hm_floor hm₀ Z₀ E
    have hX_pow : (X : ℝ) ^ (-(1 / 100 : ℝ)) ≤ K_exp * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [Real.rpow_def_of_pos hX_pos,
        show Real.log (X : ℝ) * -(1 / 100 : ℝ) = -((1 / 100 : ℝ) * Real.log (X : ℝ)) by ring]
      exact hexp_bound (Real.log (X : ℝ)) (by linarith)
    have hrpow : (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ L_cur ^ (-(A : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hLcur_pos hlogX_ge_Lcur (by linarith [Nat.cast_nonneg (α := ℝ) A])
    have hC : 34 * K_exp ≤ C_dyn := le_max_right _ _
    have hstep1 : 34 * (X : ℝ) ^ (-(1 / 100 : ℝ)) ≤ (34 * K_exp) * L_cur ^ (-(A : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_left hX_pow (by norm_num : (0 : ℝ) ≤ 34)
      have hb := mul_le_mul_of_nonneg_left hrpow (by positivity : (0 : ℝ) ≤ 34 * K_exp)
      linarith
    have hstep2 : (34 * K_exp) * L_cur ^ (-(A : ℝ)) ≤ C_dyn * L_cur ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    linarith
  · -- Large `m ≥ ρ log X`: direct application of `dynamic_pushforward_transfer_general`!
    have hm_ge : ρ * Real.log (X : ℝ) ≤ (m : ℝ) := not_lt.mp hm_small
    have hm₀' : m₀ ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (X : ℝ))⌋₊ := by
      rwa [hcm_eq, one_mul]
    have hres := hmaster hL_cur hslack (Or.inr hm_ge) hm₀' Z₀
      (fun S _ => E S) (fun S => if E S then 1 else 0) 0
      (fun S => by by_cases h : E S <;> simp [h])
      le_rfl
      (fun Y m' Z' S hlogY _ hm' => by
        rw [hcm_eq, one_mul] at hm'
        rw [probDyadicOddMod3_const_prop (le_trans hLcur_400 hlogY) hm' Z' (E S), sub_self, abs_zero])
    rw [syrSumExp_indicator, add_zero] at hres
    have hC : C_dyn0 ≤ C_dyn := le_max_left _ _
    exact le_trans hres (mul_le_mul_of_nonneg_right hC (by positivity))

/-- **Theorem 5.2 (`tv_fixed_horizon_dyadicOddMod3`) — Fixed-Horizon Multi-Block TV Coupling
with ZERO Exponent Loss (`A ↦ A`) up to the Critical Horizon `c < 1 / log(4/3) ≈ 3.47606`**:
For every `A ≥ 1` and every `0 < c < 1 / log(4/3)`, there exists `K_{c, A} > 0` such that
for ALL `X ≥ 2`, ALL `m ≤ ⌊c * log X⌋₊`, ALL `m₀ ≤ ⌊√(log X)⌋₊`, ALL `Z₀ : ZMod (3^m₀)`,
and EVERY predicate `E : ℕ → Prop`,
`|probDyadicOddMod3 X m₀ Z₀ (E ∘ S_m) - syrSumLaw m E| ≤ K_{c, A} * (log X)^(-A)`. -/
theorem tv_fixed_horizon_dyadicOddMod3 (A : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K_cA : ℝ, 0 < K_cA ∧
      ∀ {X m m₀ : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊ →
        ∀ (Z₀ : ZMod (3 ^ m₀)) (E : ℕ → Prop),
          |probDyadicOddMod3 X m₀ Z₀ (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤
            K_cA * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  obtain ⟨D_A, L_0, C_dyn, hD_A_pos, hL_0_400, hC_dyn_pos, hdyn⟩ := tv_dynamic_dyadicOddMod3 A hA
  set δ : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have h := (lt_div_iff₀ log_four_thirds_pos_tv).mp hclt
    linarith
  set L_thr : ℝ := max (2 * L_0 / δ) (max 400 ((4 * D_A / δ) ^ (4 : ℕ)))
  have hL_thr_pos : 0 < L_thr := by
    have : 400 ≤ L_thr := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  set K_cA : ℝ := max (L_thr ^ (A : ℝ)) (C_dyn * (δ / 2) ^ (-(A : ℝ)))
  have hK_cA_pos : 0 < K_cA := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_thr_pos _) (le_max_left _ _)
  refine ⟨K_cA, hK_cA_pos, fun {X m m₀} hX2 hm hm₀ Z₀ E => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_thr ≤ Real.log (X : ℝ)
  · -- Large `X` (`log X ≥ L_thr`): apply `tv_dynamic_dyadicOddMod3` at `L_cur = (δ / 2) * log X`!
    have hL_400 : 400 ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
    have hL_2L0 : 2 * L_0 / δ ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlarge
    have hL_DA : (4 * D_A / δ) ^ (4 : ℕ) ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlarge
    set L_cur : ℝ := (δ / 2) * Real.log (X : ℝ)
    have hL_cur_ge : L_0 ≤ L_cur := by
      have h := (div_le_iff₀ hδ_pos).mp hL_2L0
      dsimp only [L_cur]; linarith
    have hrt_le : D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
        (δ / 2) * Real.log (X : ℝ) := by
      have hloglog : Real.log (Real.log (X : ℝ)) ≤ 4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) :=
        log_le_rpow_quarter_tv (by linarith)
      have hq : 4 * D_A / δ ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hL_DA (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
        exact h
      have h4DA : 4 * D_A ≤ δ * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
        have := (div_le_iff₀ hδ_pos).mp hq; linarith
      have hrt_sq : Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) ≤
          (2 * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) ^ 2 := by
        have h1 : Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) ≤
            Real.log (X : ℝ) * (4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hloglog (le_of_lt hlogX_pos)
        have h2 : Real.log (X : ℝ) * (4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) =
            4 * (Real.log (X : ℝ)) ^ (5 / 4 : ℝ) := by
          have : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) = (Real.log (X : ℝ)) ^ (5 / 4 : ℝ) := by
            rw [← Real.rpow_one_add' (le_of_lt hlogX_pos) (by norm_num)]; norm_num
          linarith
        have h3 : (2 * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) ^ 2 = 4 * (Real.log (X : ℝ)) ^ (3 / 2 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) 2,
            ← Real.rpow_mul (le_of_lt hlogX_pos)]
          norm_num
        have h4 : (Real.log (X : ℝ)) ^ (5 / 4 : ℝ) ≤ (Real.log (X : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith
      have hrt_bound : Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
          2 * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) := by
        calc
          Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))
              ≤ Real.sqrt ((2 * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hrt_sq
          _ = 2 * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) := Real.sqrt_sq (by positivity)
      calc
        D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))
            ≤ D_A * (2 * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hrt_bound (le_of_lt hD_A_pos)
        _ = (1 / 2 : ℝ) * (4 * D_A) * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * (δ * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) := by
              have := mul_le_mul_of_nonneg_left h4DA (by norm_num : (0 : ℝ) ≤ 1 / 2)
              exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = (δ / 2) * ((Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) := by ring
        _ = (δ / 2) * Real.log (X : ℝ) := by
              rw [← Real.rpow_add hlogX_pos]; norm_num
    have hm_le_R : (m : ℝ) ≤ c * Real.log (X : ℝ) :=
      le_trans (Nat.cast_le.mpr hm) (Nat.floor_le (by positivity))
    have hslack : L_cur + D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
        Real.log (X : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ) := by
      have hm_log : (m : ℝ) * Real.log (4 / 3 : ℝ) ≤ c * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hm_le_R (le_of_lt log_four_thirds_pos_tv)
      dsimp only [L_cur, δ] at *
      linarith
    have hres := hdyn hL_cur_ge hslack hm₀ Z₀ E
    have hrw : C_dyn * L_cur ^ (-(A : ℝ)) = (C_dyn * (δ / 2) ^ (-(A : ℝ))) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      dsimp only [L_cur]
      rw [Real.mul_rpow (by positivity) (le_of_lt hlogX_pos), mul_assoc]
    rw [hrw] at hres
    exact le_trans hres (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · -- Small `X` (`log X < L_thr`): trivial `|p - q| ≤ 1 ≤ L_thr^A * (log X)^(-A)`!
    have hlt : Real.log (X : ℝ) < L_thr := not_le.mp hlarge
    have habs_le1 : |probDyadicOddMod3 X m₀ Z₀ (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤ 1 := by
      have hp0 := probDyadicOddMod3_nonneg X m₀ Z₀ (fun N => E (syracuseVals m N).sum)
      have hp1 := probDyadicOddMod3_le_one X m₀ Z₀ (fun N => E (syracuseVals m N).sum)
      have hq0 := syrSumLaw_nonneg m E
      have hq1 := syrSumLaw_le_one m E
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hone_le : (1 : ℝ) ≤ L_thr ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow : (Real.log (X : ℝ)) ^ (A : ℝ) ≤ L_thr ^ (A : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rw [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hK_le : L_thr ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ K_cA * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith

/-- **Corollary 5.3b (`dynamic_pushforward_transfer`) — Dynamic Pushforward Transfer for Terminal Events**:
Specialization of `dynamic_pushforward_transfer_general` at `ρ = (2/5) * tvBeta` (`c_m = 1`) for an
arbitrary terminal predicate `E_term : ℕ → Prop` evaluated at `syracuseIter m N` (Report S Fix 2). -/
theorem dynamic_pushforward_transfer (A : ℕ) (hA : 1 ≤ A) :
    ∃ (D_A L_0 C_dyn : ℝ), 0 < D_A ∧ 400 ≤ L_0 ∧ 0 < C_dyn ∧
      ∀ {L_cur : ℝ}, L_0 ≤ L_cur →
      ∀ {X m m₀ : ℕ},
        L_cur + D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
          Real.log (X : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ) →
        (m = 0 ∨ (2 / 5 : ℝ) * tvBeta * Real.log (X : ℝ) ≤ (m : ℝ)) →
        m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊ →
        ∀ (Z₀ : ZMod (3 ^ m₀)) (E_term : ℕ → Prop) (p_term ε_term : ℝ),
          0 ≤ p_term → p_term ≤ 1 → 0 ≤ ε_term →
          (∀ (Y m' : ℕ) (Z' : ZMod (3 ^ m')),
            L_cur ≤ Real.log (Y : ℝ) →
            Real.log (Y : ℝ) ≤ Real.log (X : ℝ) →
            m' ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ →
            |probDyadicOddMod3 Y m' Z' E_term - p_term| ≤ ε_term) →
          |probDyadicOddMod3 X m₀ Z₀ (fun N => E_term (syracuseIter m N)) - p_term| ≤
            C_dyn * L_cur ^ (-(A : ℝ)) + ε_term := by
  set ρ : ℝ := (2 / 5 : ℝ) * tvBeta
  have hρ0 : 0 < ρ := mul_pos (by norm_num) (by linarith [tvBeta_bounds.1])
  have hcm_eq : min 1 (100 * ρ) = 1 := by
    apply min_eq_left; dsimp only [ρ]; linarith [tvBeta_bounds.1]
  obtain ⟨D_A, L_0, C_dyn, hD_A_pos, hL_0_400, hC_dyn_pos, hmaster⟩ :=
    dynamic_pushforward_transfer_general A hA hρ0 le_rfl
  refine ⟨D_A, L_0, C_dyn, hD_A_pos, hL_0_400, hC_dyn_pos, ?_⟩
  intro L_cur hL_cur X m m₀ hslack hm_case hm₀ Z₀ E_term p_term ε_term hp0 hp1 hε hterm
  have hm₀' : m₀ ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (X : ℝ))⌋₊ := by rwa [hcm_eq, one_mul]
  have hres := hmaster hL_cur hslack hm_case hm₀' Z₀ (fun _ M => E_term M) (fun _ => p_term) ε_term
    (fun _ => ⟨hp0, hp1⟩) hε
    (fun Y m' Z' _ hY_lo hY_hi hm' => by
      rw [hcm_eq, one_mul] at hm'
      exact hterm Y m' Z' hY_lo hY_hi hm')
  rwa [syrSumExp_const m hp0 hp1] at hres

/-- Recursive multi-block i.i.d. expectation `𝔼[f(Δ_0, ..., Δ_{K-1})]` for independent
negative-binomial increments `Δ_j ~ syrSumLaw d_j` (zero measure theory, zero infinite series). -/
noncomputable def syrProcessExp : List ℕ → (List ℕ → ℝ) → ℝ
  | [], f => f []
  | d :: ds, f => syrSumExp d (fun s => syrProcessExp ds (fun rest => f (s :: rest)))

/-- Multi-block i.i.d. probability law `ℙ[(Δ_0, ..., Δ_{K-1}) ∈ E]` on increment lists. -/
noncomputable def syrProcessLaw (ds : List ℕ) (E : List ℕ → Prop) : ℝ :=
  syrProcessExp ds (fun xs => if E xs then 1 else 0)

theorem syrProcessExp_bounds : ∀ (ds : List ℕ) (f : List ℕ → ℝ),
    (∀ xs, 0 ≤ f xs ∧ f xs ≤ 1) → 0 ≤ syrProcessExp ds f ∧ syrProcessExp ds f ≤ 1
  | [], f, hf => hf []
  | d :: ds, f, hf => by
      have hih : ∀ s, 0 ≤ syrProcessExp ds (fun rest => f (s :: rest)) ∧
          syrProcessExp ds (fun rest => f (s :: rest)) ≤ 1 :=
        fun s => syrProcessExp_bounds ds (fun rest => f (s :: rest)) (fun rest => hf (s :: rest))
      exact ⟨syrSumExp_nonneg d (fun s => (hih s).1) (fun s => (hih s).2),
        syrSumExp_le_one d (fun s => (hih s).2)⟩

theorem syrProcessLaw_nonneg (ds : List ℕ) (E : List ℕ → Prop) : 0 ≤ syrProcessLaw ds E :=
  (syrProcessExp_bounds ds _ (fun xs => by by_cases h : E xs <;> simp [h])).1

theorem syrProcessLaw_le_one (ds : List ℕ) (E : List ℕ → Prop) : syrProcessLaw ds E ≤ 1 :=
  (syrProcessExp_bounds ds _ (fun xs => by by_cases h : E xs <;> simp [h])).2

/-- Empirical Syracuse valuation-sum increments `[S_{d_0}(N), S_{d_1}(S^{d_0} N), ...]`. -/
def syracuseIncrements : List ℕ → ℕ → List ℕ
  | [], _ => []
  | d :: ds, N => (syracuseVals d N).sum :: syracuseIncrements ds (syracuseIter d N)

/-- Running prefix sums of a `List ℕ` starting from accumulator `acc`. -/
def listPrefixSumsAcc (acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (acc + x) :: listPrefixSumsAcc (acc + x) xs

/-- Cumulative prefix sums `[x_0, x_0 + x_1, ...]` of a `List ℕ`. -/
def listPrefixSums (xs : List ℕ) : List ℕ := listPrefixSumsAcc 0 xs

private theorem listPrefixSumsAcc_syracuseIncrements (ds : List ℕ) :
    ∀ (m₀ N : ℕ),
      listPrefixSumsAcc (syracuseVals m₀ N).sum (syracuseIncrements ds (syracuseIter m₀ N)) =
        (listPrefixSumsAcc m₀ ds).map (fun m => (syracuseVals m N).sum) := by
  induction ds with
  | nil => intro m₀ N; rfl
  | cons d ds ih =>
      intro m₀ N
      simp only [syracuseIncrements, listPrefixSumsAcc, List.map_cons]
      have hsum : (syracuseVals m₀ N).sum + (syracuseVals d (syracuseIter m₀ N)).sum =
          (syracuseVals (m₀ + d) N).sum := (syracuseVals_sum_add m₀ d N).symm
      have hiter : syracuseIter d (syracuseIter m₀ N) = syracuseIter (m₀ + d) N := by
        rw [← syracuseIter_add d m₀ N, Nat.add_comm d m₀]
      rw [hsum, hiter, ih (m₀ + d) N]

/-- Prefix sums of `syracuseIncrements ds N` equal the cumulative valuation sums at `listPrefixSums ds`. -/
theorem listPrefixSums_syracuseIncrements (ds : List ℕ) (N : ℕ) :
    listPrefixSums (syracuseIncrements ds N) =
      (listPrefixSums ds).map (fun m => (syracuseVals m N).sum) := by
  unfold listPrefixSums
  have h := listPrefixSumsAcc_syracuseIncrements ds 0 N
  simpa [syracuseVals, syracuseIter_zero] using h

/-- **Multi-Time Increment TV Coupling (`tv_donsker_increments`)**:
Inductive multi-block total-variation coupling for any finite sequence of block lengths `ds : List ℕ`. -/
theorem tv_donsker_increments (A : ℕ) (hA : 1 ≤ A) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta) :
    ∃ (D_A L_0 C_dyn : ℝ), 0 < D_A ∧ 400 ≤ L_0 ∧ 0 < C_dyn ∧
      ∀ {L_end : ℝ}, L_0 ≤ L_end →
      ∀ (ds : List ℕ) {X m₀ : ℕ},
        L_end + (ds.sum : ℝ) * Real.log (4 / 3 : ℝ) +
            (ds.length : ℝ) * D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
          Real.log (X : ℝ) →
        (∀ d ∈ ds, d = 0 ∨ ρ * Real.log (X : ℝ) ≤ (d : ℝ)) →
        m₀ ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (X : ℝ))⌋₊ →
        ∀ (Z₀ : ZMod (3 ^ m₀)) (E : List ℕ → Prop),
          |probDyadicOddMod3 X m₀ Z₀ (fun N => E (syracuseIncrements ds N)) - syrProcessLaw ds E| ≤
            (ds.length : ℝ) * C_dyn * L_end ^ (-(A : ℝ)) := by
  obtain ⟨D_A, L_0, C_dyn, hD_A_pos, hL_0_400, hC_dyn_pos, hmaster⟩ :=
    dynamic_pushforward_transfer_general A hA hρ0 hρle
  refine ⟨D_A, L_0, C_dyn, hD_A_pos, hL_0_400, hC_dyn_pos, ?_⟩
  intro L_end hL_end ds
  induction ds with
  | nil =>
      intro X m₀ hslack _ hm₀ Z₀ E
      simp only [List.sum_nil, Nat.cast_zero, zero_mul, add_zero, List.length_nil] at hslack ⊢
      have hlogX_400 : 400 ≤ Real.log (X : ℝ) := le_trans hL_0_400 (le_trans hL_end hslack)
      have hm₀_sqrt : m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊ :=
        le_trans hm₀ (Nat.floor_mono (Real.sqrt_le_sqrt (by
          have : min 1 (100 * ρ) ≤ 1 := min_le_left _ _
          have := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log (X : ℝ) by linarith)
          linarith)))
      simp only [syracuseIncrements, syrProcessLaw, syrProcessExp]
      rw [probDyadicOddMod3_const_prop hlogX_400 hm₀_sqrt Z₀ (E []), sub_self, abs_zero]
  | cons d ds ih =>
      intro X m₀ hslack hd_cond hm₀ Z₀ E
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at hslack ⊢
      have hd_head : d = 0 ∨ ρ * Real.log (X : ℝ) ≤ (d : ℝ) := hd_cond d List.mem_cons_self
      have hlogX_ge_Lend : L_end ≤ Real.log (X : ℝ) := by
        have h1 : 0 ≤ ((d : ℝ) + (ds.sum : ℝ)) * Real.log (4 / 3 : ℝ) :=
          mul_nonneg (by positivity) (le_of_lt log_four_thirds_pos_tv)
        have h2 : 0 ≤ ((ds.length : ℝ) + 1) * D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
          positivity
        linarith
      have hlogX_400 : 400 ≤ Real.log (X : ℝ) := le_trans hL_0_400 (le_trans hL_end hlogX_ge_Lend)
      have hLend_pos : 0 < L_end := by linarith
      set L_cur : ℝ := L_end + (ds.sum : ℝ) * Real.log (4 / 3 : ℝ) +
        (ds.length : ℝ) * D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))
      have hL_cur_ge_Lend : L_end ≤ L_cur := by
        dsimp only [L_cur]
        have h1 : 0 ≤ (ds.sum : ℝ) * Real.log (4 / 3 : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt log_four_thirds_pos_tv)
        have h2 : 0 ≤ (ds.length : ℝ) * D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
          positivity
        linarith
      have hL_cur_ge_L0 : L_0 ≤ L_cur := le_trans hL_end hL_cur_ge_Lend
      have hslack_head :
          L_cur + D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
            Real.log (X : ℝ) - (d : ℝ) * Real.log (4 / 3 : ℝ) := by
        dsimp only [L_cur]; linarith
      let G : ℕ → ℕ → Prop := fun S M => E (S :: syracuseIncrements ds M)
      let v : ℕ → ℝ := fun S => syrProcessLaw ds (fun rest => E (S :: rest))
      let ε_term : ℝ := (ds.length : ℝ) * C_dyn * L_end ^ (-(A : ℝ))
      have hv_bounds : ∀ S, 0 ≤ v S ∧ v S ≤ 1 := fun S =>
        ⟨syrProcessLaw_nonneg ds _, syrProcessLaw_le_one ds _⟩
      have hε_nn : 0 ≤ ε_term := by dsimp only [ε_term]; positivity
      have hterm : ∀ (Y m' : ℕ) (Z' : ZMod (3 ^ m')) (S : ℕ),
          L_cur ≤ Real.log (Y : ℝ) →
          Real.log (Y : ℝ) ≤ Real.log (X : ℝ) →
          m' ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊ →
          |probDyadicOddMod3 Y m' Z' (G S) - v S| ≤ ε_term := by
        intro Y m' Z' S hY_lo hY_hi hm'
        have hY_400 : 400 ≤ Real.log (Y : ℝ) := le_trans hL_0_400 (le_trans hL_cur_ge_L0 hY_lo)
        have hrt_le : Real.sqrt (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) ≤
            Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
          apply Real.sqrt_le_sqrt
          exact mul_le_mul hY_hi (Real.log_le_log (by linarith) hY_hi)
            (Real.log_nonneg (by linarith)) (by linarith)
        have hslack_tail :
            L_end + (ds.sum : ℝ) * Real.log (4 / 3 : ℝ) +
              (ds.length : ℝ) * D_A * Real.sqrt (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) ≤
              Real.log (Y : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hrt_le (show 0 ≤ (ds.length : ℝ) * D_A by positivity)
          dsimp only [L_cur] at hY_lo
          linarith
        have hd_tail : ∀ d' ∈ ds, d' = 0 ∨ ρ * Real.log (Y : ℝ) ≤ (d' : ℝ) := by
          intro d' hd'
          rcases hd_cond d' (List.mem_cons_of_mem d hd') with h0 | hge
          · exact Or.inl h0
          · exact Or.inr (le_trans (mul_le_mul_of_nonneg_left hY_hi (le_of_lt hρ0)) hge)
        exact ih hslack_tail hd_tail hm' Z' (fun rest => E (S :: rest))
      have hres := hmaster hL_cur_ge_L0 hslack_head hd_head hm₀ Z₀ G v ε_term hv_bounds hε_nn hterm
      have hrpow_le : L_cur ^ (-(A : ℝ)) ≤ L_end ^ (-(A : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hLend_pos hL_cur_ge_Lend (by linarith [Nat.cast_nonneg (α := ℝ) A])
      have hC_le : C_dyn * L_cur ^ (-(A : ℝ)) ≤ C_dyn * L_end ^ (-(A : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hC_dyn_pos)
      have hrhs : C_dyn * L_end ^ (-(A : ℝ)) + ε_term =
          ((ds.length : ℝ) + 1) * C_dyn * L_end ^ (-(A : ℝ)) := by
        dsimp only [ε_term]; ring
      have hlaw_eq : syrSumExp d v = syrProcessLaw (d :: ds) E := rfl
      have hprob_eq : probDyadicOddMod3 X m₀ Z₀ (fun N => G (syracuseVals d N).sum (syracuseIter d N)) =
          probDyadicOddMod3 X m₀ Z₀ (fun N => E (syracuseIncrements (d :: ds) N)) := rfl
      rw [hprob_eq, hlaw_eq] at hres
      linarith

/-- Block-increment list `[⌊t_0 log X⌋₊, ⌊t_1 log X⌋₊ - ⌊t_0 log X⌋₊, ...]` for Theorem 5.4. -/
noncomputable def donskerIncrements {K : ℕ} (t : Fin K → ℝ) (X : ℕ) : List ℕ :=
  (List.finRange K).map fun j =>
    if h : j.val = 0 then ⌊t j * Real.log (X : ℝ)⌋₊
    else ⌊t j * Real.log (X : ℝ)⌋₊ - ⌊t ⟨j.val - 1, by omega⟩ * Real.log (X : ℝ)⌋₊

private theorem listPrefixSums_donskerIncrements {K : ℕ} {t : Fin K → ℝ}
    (hmono : StrictMono t) {X : ℕ} (hlogX : 0 ≤ Real.log (X : ℝ)) :
    listPrefixSums (donskerIncrements t X) =
      (List.finRange K).map (fun j => ⌊t j * Real.log (X : ℝ)⌋₊) := by
  have hrec : ∀ (n : ℕ) (hn : n ≤ K) (acc : ℕ),
      (∀ (hpos : 0 < n), acc = ⌊t ⟨n - 1, by omega⟩ * Real.log (X : ℝ)⌋₊) →
      (n = 0 → acc = 0) →
      listPrefixSumsAcc acc
        (((List.finRange K).drop n).map fun j =>
          if h : j.val = 0 then ⌊t j * Real.log (X : ℝ)⌋₊
          else ⌊t j * Real.log (X : ℝ)⌋₊ - ⌊t ⟨j.val - 1, by omega⟩ * Real.log (X : ℝ)⌋₊) =
      ((List.finRange K).drop n).map (fun j => ⌊t j * Real.log (X : ℝ)⌋₊) := by
    intro n
    induction hrem : K - n generalizing n with
    | zero =>
        intro hn acc _ _
        have hge : K ≤ n := by omega
        have hdrop : (List.finRange K).drop n = [] := by
          rw [List.drop_eq_nil_iff, List.length_finRange]; exact hge
        simp [hdrop, listPrefixSumsAcc]
    | succ r ih =>
        intro hn acc hacc_pos hacc_zero
        have hn_lt : n < K := by omega
        have hdrop : (List.finRange K).drop n = ⟨n, hn_lt⟩ :: (List.finRange K).drop (n + 1) := by
          have hlen : n < (List.finRange K).length := by simp [hn_lt]
          rw [List.drop_eq_getElem_cons hlen]
          simp
        rw [hdrop, List.map_cons, List.map_cons, listPrefixSumsAcc]
        have hhead :
            acc + (if h : n = 0 then ⌊t ⟨n, hn_lt⟩ * Real.log (X : ℝ)⌋₊
              else ⌊t ⟨n, hn_lt⟩ * Real.log (X : ℝ)⌋₊ - ⌊t ⟨n - 1, by omega⟩ * Real.log (X : ℝ)⌋₊) =
            ⌊t ⟨n, hn_lt⟩ * Real.log (X : ℝ)⌋₊ := by
          by_cases hn0 : n = 0
          · simp only [hn0, ↓reduceDIte, hacc_zero hn0, zero_add]
          · simp only [hn0, ↓reduceDIte]
            rw [hacc_pos (Nat.pos_of_ne_zero hn0)]
            have hle : ⌊t ⟨n - 1, by omega⟩ * Real.log (X : ℝ)⌋₊ ≤ ⌊t ⟨n, hn_lt⟩ * Real.log (X : ℝ)⌋₊ := by
              apply Nat.floor_mono
              exact mul_le_mul_of_nonneg_right
                (le_of_lt (hmono (show (⟨n - 1, by omega⟩ : Fin K) < ⟨n, hn_lt⟩ by simp; omega)))
                hlogX
            exact Nat.add_sub_of_le hle
        rw [hhead]
        congr 1
        exact ih (n + 1) (by omega) (by omega) ⌊t ⟨n, hn_lt⟩ * Real.log (X : ℝ)⌋₊
          (fun _ => rfl) (fun h => absurd h (Nat.succ_ne_zero n))
  unfold listPrefixSums donskerIncrements
  simpa using hrec 0 (Nat.zero_le K) 0 (fun h => absurd h (lt_irrefl 0)) (fun _ => rfl)

/-- **Theorem 5.4 (`tv_donsker_fin_dim`) — Multi-Time Donsker Finite-Dimensional TV Coupling**:
For every `K ≥ 1`, every `A ≥ 1`, and every strictly increasing time vector `0 < t_0 < ... < t_{K-1} < 1/log(4/3)`,
the joint distribution of `[S_{⌊t_0 log X⌋}(N), ..., S_{⌊t_{K-1} log X⌋}(N)]` on `dyadicOddMod3 X m₀ Z₀`
couples in total variation to the i.i.d. cumulative negative-binomial process with superpolynomial error
`O_{t, A}((log X)^(-A))`. -/
theorem tv_donsker_fin_dim {K : ℕ} (hK : 1 ≤ K) (A : ℕ) (hA : 1 ≤ A)
    (t : Fin K → ℝ) (hmono : StrictMono t)
    (ht0 : 0 < t ⟨0, hK⟩) (htlast : t ⟨K - 1, by omega⟩ < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ (c_t K_tA : ℝ), 0 < c_t ∧ 0 < K_tA ∧
      ∀ {X m₀ : ℕ}, 2 ≤ X → m₀ ≤ ⌊Real.sqrt (c_t * Real.log (X : ℝ))⌋₊ →
        ∀ (Z₀ : ZMod (3 ^ m₀)) (E : List ℕ → Prop),
          |probDyadicOddMod3 X m₀ Z₀
              (fun N => E ((List.finRange K).map (fun j => (syracuseVals ⌊t j * Real.log (X : ℝ)⌋₊ N).sum))) -
            syrProcessLaw (donskerIncrements t X) (fun incs => E (listPrefixSums incs))| ≤
            K_tA * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  -- Minimum positive gap `g_min = min(t_0, min_{j>0}(t_j - t_{j-1}))`.
  let gaps : Finset ℝ :=
    (Finset.univ : Finset (Fin K)).image fun j =>
      if h : j.val = 0 then t j else t j - t ⟨j.val - 1, by omega⟩
  have hgaps_ne : gaps.Nonempty := ⟨t ⟨0, hK⟩, Finset.mem_image.mpr ⟨⟨0, hK⟩, Finset.mem_univ _, by simp⟩⟩
  set g_min : ℝ := gaps.min' hgaps_ne
  have hg_pos : 0 < g_min := by
    have hmem : g_min ∈ gaps := Finset.min'_mem gaps hgaps_ne
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    rw [← hj]
    split_ifs with h0
    · have : j = ⟨0, hK⟩ := Fin.ext h0; subst this; exact ht0
    · exact sub_pos.mpr (hmono (show (⟨j.val - 1, by omega⟩ : Fin K) < j by simp [Fin.lt_def]; omega))
  have hg_le : ∀ j : Fin K, g_min ≤ (if h : j.val = 0 then t j else t j - t ⟨j.val - 1, by omega⟩) :=
    fun j => Finset.min'_le gaps _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  set ρ : ℝ := min ((2 / 5 : ℝ) * tvBeta) ((1 / 2 : ℝ) * g_min)
  have hρ0 : 0 < ρ := lt_min (mul_pos (by norm_num) (by linarith [tvBeta_bounds.1])) (by positivity)
  have hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta := min_le_left _ _
  have hρ_gap : ρ ≤ (1 / 2 : ℝ) * g_min := min_le_right _ _
  set c_t : ℝ := min 1 (100 * ρ)
  have hc_t_pos : 0 < c_t := lt_min (by norm_num) (by positivity)
  obtain ⟨D_A, L_0, C_dyn, hD_A_pos, hL_0_400, hC_dyn_pos, hinc⟩ :=
    tv_donsker_increments A hA hρ0 hρle
  set δ : ℝ := 1 - t ⟨K - 1, by omega⟩ * Real.log (4 / 3 : ℝ)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have h := (lt_div_iff₀ log_four_thirds_pos_tv).mp htlast
    linarith
  set L_thr : ℝ := max (2 * L_0 / δ) (max (4 / g_min) (max 400 ((4 * (K : ℝ) * D_A / δ) ^ (4 : ℕ))))
  have hL_thr_pos : 0 < L_thr := by
    have : 400 ≤ L_thr := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  set K_tA : ℝ := max (L_thr ^ (A : ℝ)) ((K : ℝ) * C_dyn * (δ / 2) ^ (-(A : ℝ)))
  have hK_tA_pos : 0 < K_tA := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_thr_pos _) (le_max_left _ _)
  refine ⟨c_t, K_tA, hc_t_pos, hK_tA_pos, fun {X m₀} hX2 hm₀ Z₀ E => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_thr ≤ Real.log (X : ℝ)
  · have hL_2L0 : 2 * L_0 / δ ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlarge
    have hL_gap : 4 / g_min ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
    have hL_400 : 400 ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlarge
    have hL_DA : (4 * (K : ℝ) * D_A / δ) ^ (4 : ℕ) ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlarge
    set ds := donskerIncrements t X
    have hds_len : ds.length = K := by dsimp only [ds, donskerIncrements]; simp
    have hds_sum : ds.sum = ⌊t ⟨K - 1, by omega⟩ * Real.log (X : ℝ)⌋₊ := by
      have hps := listPrefixSums_donskerIncrements hmono (le_of_lt hlogX_pos)
      -- The last element of `listPrefixSums xs` equals `xs.sum`.
      have hlast_sum : ∀ (xs : List ℕ) (acc : ℕ),
          (listPrefixSumsAcc acc xs).getLast? = if xs = [] then none else some (acc + xs.sum) := by
        intro xs
        induction xs with
        | nil => intro acc; simp [listPrefixSumsAcc]
        | cons x xs ih =>
            intro acc
            cases xs with
            | nil => simp [listPrefixSumsAcc]
            | cons y ys =>
                simp only [listPrefixSumsAcc, List.getLast?_cons_cons]
                have h1 := ih (acc + x)
                simp only [reduceCtorEq, ↓reduceIte] at h1
                simp only [List.sum_cons]
                rw [show acc + (x + (y + ys.sum)) = acc + x + (y + ys.sum) by omega]
                simpa [listPrefixSumsAcc] using h1
      have h1 := hlast_sum ds 0
      have hds_ne : ds ≠ [] := by intro h; rw [h] at hds_len; simp at hds_len; omega
      simp only [hds_ne, ↓reduceIte, zero_add] at h1
      have h2 : (listPrefixSums ds).getLast? = some ⌊t ⟨K - 1, by omega⟩ * Real.log (X : ℝ)⌋₊ := by
        rw [hps]
        have hne : ((List.finRange K).map (fun j => ⌊t j * Real.log (X : ℝ)⌋₊)) ≠ [] := by
          simp; omega
        rw [List.getLast?_eq_some_getLast hne]
        congr 1
        rw [List.getLast_eq_getElem]
        simp
      unfold listPrefixSums at h2
      rw [h1] at h2
      exact Option.some.inj h2
    have hds_mem : ∀ d ∈ ds, d = 0 ∨ ρ * Real.log (X : ℝ) ≤ (d : ℝ) := by
      intro d hd
      right
      rcases List.mem_map.mp hd with ⟨j, _, rfl⟩
      have h4_le : 4 ≤ g_min * Real.log (X : ℝ) := by
        have := (div_le_iff₀ hg_pos).mp hL_gap; linarith
      have hρX : ρ * Real.log (X : ℝ) ≤ (1 / 2 : ℝ) * g_min * Real.log (X : ℝ) := by
        have := mul_le_mul_of_nonneg_right hρ_gap (le_of_lt hlogX_pos); linarith
      split_ifs with h0
      · have hgj := hg_le j; simp only [h0, ↓reduceDIte] at hgj
        have hfl := Nat.lt_floor_add_one (t j * Real.log (X : ℝ))
        have hmul := mul_le_mul_of_nonneg_right hgj (le_of_lt hlogX_pos)
        linarith
      · have hgj := hg_le j; simp only [h0, ↓reduceDIte] at hgj
        have hle : ⌊t ⟨j.val - 1, by omega⟩ * Real.log (X : ℝ)⌋₊ ≤ ⌊t j * Real.log (X : ℝ)⌋₊ := by
          apply Nat.floor_mono
          exact mul_le_mul_of_nonneg_right
            (le_of_lt (hmono (show (⟨j.val - 1, by omega⟩ : Fin K) < j by simp [Fin.lt_def]; omega)))
            (le_of_lt hlogX_pos)
        have hsub : ((⌊t j * Real.log (X : ℝ)⌋₊ - ⌊t ⟨j.val - 1, by omega⟩ * Real.log (X : ℝ)⌋₊ : ℕ) : ℝ) =
            (⌊t j * Real.log (X : ℝ)⌋₊ : ℝ) - (⌊t ⟨j.val - 1, by omega⟩ * Real.log (X : ℝ)⌋₊ : ℝ) :=
          Nat.cast_sub hle
        rw [hsub]
        have hfl1 := Nat.lt_floor_add_one (t j * Real.log (X : ℝ))
        have hfl2 : (⌊t ⟨j.val - 1, by omega⟩ * Real.log (X : ℝ)⌋₊ : ℝ) ≤
            t ⟨j.val - 1, by omega⟩ * Real.log (X : ℝ) := by
          have ht_nn : 0 ≤ t ⟨j.val - 1, by omega⟩ := by
            have h0le : (⟨0, hK⟩ : Fin K) ≤ ⟨j.val - 1, by omega⟩ := by simp [Fin.le_def]
            linarith [hmono.monotone h0le]
          exact Nat.floor_le (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hgj (le_of_lt hlogX_pos)
        linarith
    set L_end : ℝ := (δ / 2) * Real.log (X : ℝ)
    have hL_end_ge : L_0 ≤ L_end := by
      have := (div_le_iff₀ hδ_pos).mp hL_2L0
      dsimp only [L_end]; linarith
    have hrt_le : (K : ℝ) * D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
        (δ / 2) * Real.log (X : ℝ) := by
      have hloglog : Real.log (Real.log (X : ℝ)) ≤ 4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) :=
        log_le_rpow_quarter_tv (by linarith)
      have hq : 4 * (K : ℝ) * D_A / δ ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hL_DA (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
        exact h
      have h4KDA : 4 * (K : ℝ) * D_A ≤ δ * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
        have := (div_le_iff₀ hδ_pos).mp hq; linarith
      have hrt_sq : Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) ≤
          (2 * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) ^ 2 := by
        have h1 : Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) ≤
            Real.log (X : ℝ) * (4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hloglog (le_of_lt hlogX_pos)
        have h2 : Real.log (X : ℝ) * (4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) =
            4 * (Real.log (X : ℝ)) ^ (5 / 4 : ℝ) := by
          have : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) = (Real.log (X : ℝ)) ^ (5 / 4 : ℝ) := by
            rw [← Real.rpow_one_add' (le_of_lt hlogX_pos) (by norm_num)]; norm_num
          linarith
        have h3 : (2 * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) ^ 2 = 4 * (Real.log (X : ℝ)) ^ (3 / 2 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) 2,
            ← Real.rpow_mul (le_of_lt hlogX_pos)]
          norm_num
        have h4 : (Real.log (X : ℝ)) ^ (5 / 4 : ℝ) ≤ (Real.log (X : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith
      have hrt_bound : Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
          2 * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) := by
        calc
          Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))
              ≤ Real.sqrt ((2 * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hrt_sq
          _ = 2 * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) := Real.sqrt_sq (by positivity)
      calc
        (K : ℝ) * D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))
            ≤ (K : ℝ) * D_A * (2 * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hrt_bound (by positivity)
        _ = (1 / 2 : ℝ) * (4 * (K : ℝ) * D_A) * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * (δ * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) := by
              have := mul_le_mul_of_nonneg_left h4KDA (by norm_num : (0 : ℝ) ≤ 1 / 2)
              exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = (δ / 2) * ((Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) := by ring
        _ = (δ / 2) * Real.log (X : ℝ) := by
              rw [← Real.rpow_add hlogX_pos]; norm_num
    have hslack : L_end + (ds.sum : ℝ) * Real.log (4 / 3 : ℝ) +
        (ds.length : ℝ) * D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
        Real.log (X : ℝ) := by
      rw [hds_len, hds_sum]
      have ht_nn : 0 ≤ t ⟨K - 1, by omega⟩ := by
        have h0le : (⟨0, hK⟩ : Fin K) ≤ ⟨K - 1, by omega⟩ := by simp [Fin.le_def]
        linarith [hmono.monotone h0le]
      have hfl : (⌊t ⟨K - 1, by omega⟩ * Real.log (X : ℝ)⌋₊ : ℝ) ≤ t ⟨K - 1, by omega⟩ * Real.log (X : ℝ) :=
        Nat.floor_le (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hfl (le_of_lt log_four_thirds_pos_tv)
      dsimp only [L_end, δ] at *
      linarith
    have hres := hinc hL_end_ge ds hslack hds_mem hm₀ Z₀ (fun incs => E (listPrefixSums incs))
    have hprob_congr :
        probDyadicOddMod3 X m₀ Z₀ (fun N => E (listPrefixSums (syracuseIncrements ds N))) =
        probDyadicOddMod3 X m₀ Z₀
          (fun N => E ((List.finRange K).map (fun j => (syracuseVals ⌊t j * Real.log (X : ℝ)⌋₊ N).sum))) := by
      apply probDyadicOddMod3_congr; intro N _
      rw [listPrefixSums_syracuseIncrements ds N, listPrefixSums_donskerIncrements hmono (le_of_lt hlogX_pos),
        List.map_map]
      rfl
    rw [hprob_congr, hds_len] at hres
    have hrw : (K : ℝ) * C_dyn * L_end ^ (-(A : ℝ)) =
        ((K : ℝ) * C_dyn * (δ / 2) ^ (-(A : ℝ))) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      dsimp only [L_end]
      rw [Real.mul_rpow (by positivity) (le_of_lt hlogX_pos)]
      ring
    rw [hrw] at hres
    exact le_trans hres (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have hlt : Real.log (X : ℝ) < L_thr := not_le.mp hlarge
    have habs_le1 :
        |probDyadicOddMod3 X m₀ Z₀
            (fun N => E ((List.finRange K).map (fun j => (syracuseVals ⌊t j * Real.log (X : ℝ)⌋₊ N).sum))) -
          syrProcessLaw (donskerIncrements t X) (fun incs => E (listPrefixSums incs))| ≤ 1 := by
      have hp0 := probDyadicOddMod3_nonneg X m₀ Z₀
        (fun N => E ((List.finRange K).map (fun j => (syracuseVals ⌊t j * Real.log (X : ℝ)⌋₊ N).sum)))
      have hp1 := probDyadicOddMod3_le_one X m₀ Z₀
        (fun N => E ((List.finRange K).map (fun j => (syracuseVals ⌊t j * Real.log (X : ℝ)⌋₊ N).sum)))
      have hq0 := syrProcessLaw_nonneg (donskerIncrements t X) (fun incs => E (listPrefixSums incs))
      have hq1 := syrProcessLaw_le_one (donskerIncrements t X) (fun incs => E (listPrefixSums incs))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hone_le : (1 : ℝ) ≤ L_thr ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow : (Real.log (X : ℝ)) ^ (A : ℝ) ≤ L_thr ^ (A : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rw [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hK_le : L_thr ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ K_tA * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith

end MultiBlockTV


/-!
## 4. Log-Orbit Linearization, Odd `[1, X]` Shell Lift, and `2^u 3^v`-AP Post-`u` TV Coupling
-/

section LogOrbitAndLifts

open scoped Classical

/-! ### 4A. Exact Log-Orbit Identity, Minimum Orbit Lower Bound, and Linearization -/

theorem syracuseIter_pos_of_odd {k N : ℕ} (hodd : Odd N) : 0 < syracuseIter k N := by
  rcases syracuseIter_odd hodd k with ⟨t, ht⟩
  omega

theorem log_syracuseStep_eq {N : ℕ} (hodd : Odd N) :
    Real.log (syracuseStep N : ℝ) =
      Real.log (N : ℝ) + Real.log 3 - (syracuseVal N : ℝ) * Real.log 2 +
        Real.log (1 + 1 / (3 * (N : ℝ))) := by
  have hN_pos_nat : 0 < N := by rcases hodd with ⟨t, ht⟩; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hS_pos : (0 : ℝ) < (syracuseStep N : ℝ) := Nat.cast_pos.mpr (syracuseStep_pos N)
  have h2_pos : (0 : ℝ) < ((2 ^ syracuseVal N : ℕ) : ℝ) := by positivity
  have hmul : 2 ^ syracuseVal N * syracuseStep N = 3 * N + 1 := syracuseVal_mul_syracuseStep N
  have hmulR : ((2 ^ syracuseVal N : ℕ) : ℝ) * (syracuseStep N : ℝ) =
      (3 * (N : ℝ)) * (1 + 1 / (3 * (N : ℝ))) := by
    have hcast : ((2 ^ syracuseVal N : ℕ) : ℝ) * (syracuseStep N : ℝ) = 3 * (N : ℝ) + 1 := by
      exact_mod_cast hmul
    rw [hcast]; field_simp [ne_of_gt hN_pos]
  have hlog := congrArg Real.log hmulR
  rw [Real.log_mul (ne_of_gt h2_pos) (ne_of_gt hS_pos),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (ne_of_gt hN_pos),
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  linarith

theorem syracuseVals_sum_succ (k N : ℕ) :
    (syracuseVals (k + 1) N).sum = (syracuseVals k N).sum + syracuseVal (syracuseIter k N) := by
  have h := syracuseVals_sum_add k 1 N
  simpa [syracuseVals] using h

/-- Exact stepwise logarithm identity for the Syracuse orbit `S^k(N)`. -/
theorem log_syracuseIter_eq {k N : ℕ} (hodd : Odd N) :
    Real.log (syracuseIter k N : ℝ) =
      Real.log (N : ℝ) + (k : ℝ) * Real.log 3 - ((syracuseVals k N).sum : ℝ) * Real.log 2 +
        ∑ j ∈ Finset.range k, Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ))) := by
  induction k with
  | zero => simp [syracuseIter_zero, syracuseVals]
  | succ k ih =>
      rw [syracuseIter_succ', log_syracuseStep_eq (syracuseIter_odd hodd k), ih,
        syracuseVals_sum_succ, Finset.sum_range_succ]
      push_cast; ring

theorem log_syracuseIter_ge_linear {k N : ℕ} (hodd : Odd N) :
    Real.log (N : ℝ) + (k : ℝ) * Real.log 3 - ((syracuseVals k N).sum : ℝ) * Real.log 2 ≤
      Real.log (syracuseIter k N : ℝ) := by
  rw [log_syracuseIter_eq hodd]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ))) := by
    apply Finset.sum_nonneg; intro j _
    apply Real.log_nonneg
    have hpos : (0 : ℝ) < (syracuseIter j N : ℝ) := Nat.cast_pos.mpr (syracuseIter_pos_of_odd hodd)
    have : 0 ≤ 1 / (3 * (syracuseIter j N : ℝ)) := by positivity
    linarith
  linarith

/-- Deterministic linearization bound: if `S^j(N) ≥ B > 0` for all `j < k`, then
`0 ≤ log S^k(N) - (log N + k log 3 - S_k(N) log 2) ≤ k / (3 B)`. -/
theorem log_syracuseIter_approx {k N : ℕ} (hodd : Odd N) {B : ℝ} (hB : 0 < B)
    (hmin : ∀ j < k, B ≤ (syracuseIter j N : ℝ)) :
    0 ≤ Real.log (syracuseIter k N : ℝ) -
        (Real.log (N : ℝ) + (k : ℝ) * Real.log 3 - ((syracuseVals k N).sum : ℝ) * Real.log 2) ∧
      Real.log (syracuseIter k N : ℝ) -
        (Real.log (N : ℝ) + (k : ℝ) * Real.log 3 - ((syracuseVals k N).sum : ℝ) * Real.log 2) ≤
        (k : ℝ) / (3 * B) := by
  have hdiff : Real.log (syracuseIter k N : ℝ) -
      (Real.log (N : ℝ) + (k : ℝ) * Real.log 3 - ((syracuseVals k N).sum : ℝ) * Real.log 2) =
      ∑ j ∈ Finset.range k, Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ))) := by
    rw [log_syracuseIter_eq hodd]; ring
  rw [hdiff]
  constructor
  · apply Finset.sum_nonneg; intro j _
    apply Real.log_nonneg
    have hpos : (0 : ℝ) < (syracuseIter j N : ℝ) := Nat.cast_pos.mpr (syracuseIter_pos_of_odd hodd)
    have : 0 ≤ 1 / (3 * (syracuseIter j N : ℝ)) := by positivity
    linarith
  · calc
      ∑ j ∈ Finset.range k, Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ)))
          ≤ ∑ j ∈ Finset.range k, (1 / (3 * B)) := by
            apply Finset.sum_le_sum; intro j hj
            have hBj : B ≤ (syracuseIter j N : ℝ) := hmin j (Finset.mem_range.mp hj)
            have hpos : (0 : ℝ) < (syracuseIter j N : ℝ) := by linarith
            have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * (syracuseIter j N : ℝ)) by positivity)
            have hdiv : 1 / (3 * (syracuseIter j N : ℝ)) ≤ 1 / (3 * B) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
            linarith
      _ = (k : ℝ) * (1 / (3 * B)) := by simp
      _ = (k : ℝ) / (3 * B) := by ring

private theorem probDyadicOddMod3_exists_le_sum (X m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀))
    (m : ℕ) (P : ℕ → ℕ → Prop) :
    probDyadicOddMod3 X m₀ Z₀ (fun N => ∃ j ≤ m, P j N) ≤
      ∑ j ∈ Finset.range (m + 1), probDyadicOddMod3 X m₀ Z₀ (fun N => P j N) := by
  unfold probDyadicOddMod3
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub :
      (dyadicOddMod3 X m₀ Z₀).filter (fun N => ∃ j ≤ m, P j N) ⊆
        (Finset.range (m + 1)).biUnion (fun j => (dyadicOddMod3 X m₀ Z₀).filter (fun N => P j N)) := by
    intro N hN
    rcases Finset.mem_filter.mp hN with ⟨hN_d, ⟨j, hjm, hPj⟩⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hN_d, hPj⟩⟩
  have hcard : ((dyadicOddMod3 X m₀ Z₀).filter (fun N => ∃ j ≤ m, P j N)).card ≤
      ∑ j ∈ Finset.range (m + 1), ((dyadicOddMod3 X m₀ Z₀).filter (fun N => P j N)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcast : (((dyadicOddMod3 X m₀ Z₀).filter (fun N => ∃ j ≤ m, P j N)).card : ℝ) ≤
      ∑ j ∈ Finset.range (m + 1), (((dyadicOddMod3 X m₀ Z₀).filter (fun N => P j N)).card : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hcard
  refine le_trans (le_of_eq ?_) (le_trans hcast (le_of_eq ?_))
  · congr 2; ext N; simp
  · apply Finset.sum_congr rfl; intro j _; congr 2

/-- **Minimum Orbit Lower Bound on `dyadicOddMod3` (`probDyadicOddMod3_min_orbit_ge`)**:
For every `A ≥ 1` and `0 < c < 1 / log(4/3)` with `ε = 1 - c * log(4/3) > 0`, outside probability
`O_{c, A}((log X)^(-A))`, every `N ∈ dyadicOddMod3 X m₀ Z₀` satisfies `S^j(N) ≥ X^(ε/2)` for ALL `j ≤ m ≤ ⌊c log X⌋₊`. -/
theorem probDyadicOddMod3_min_orbit_ge (A : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m m₀ : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊ →
        ∀ Z₀ : ZMod (3 ^ m₀),
          probDyadicOddMod3 X m₀ Z₀
              (fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < (X : ℝ) ^ ((1 - c * Real.log (4 / 3 : ℝ)) / 2)) ≤
            K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set ε : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hε_pos : 0 < ε := by
    dsimp only [ε]; have := (lt_div_iff₀ log_four_thirds_pos_tv).mp hclt; linarith
  have hε_lt1 : ε < 1 := by
    dsimp only [ε]; have := mul_pos hc0 log_four_thirds_pos_tv; linarith
  obtain ⟨K_tv, hK_tv_pos, htv⟩ := tv_fixed_horizon_dyadicOddMod3 (A + 1) (by omega) hc0 hclt
  set α : ℝ := ε / (3 * Real.log 2)
  have hα_pos : 0 < α := div_pos hε_pos (mul_pos (by norm_num) log_two_pos_tv)
  set c_ch : ℝ := min (α ^ 2 / (12 * c)) (α / 6)
  have hc_ch_pos : 0 < c_ch := lt_min (by positivity) (by positivity)
  obtain ⟨K_ch, hK_ch_pos, hch_exp⟩ := exp_neg_mul_le_rpow_neg_tv (A + 1) hc_ch_pos
  set L_min : ℝ := max 4 (max (12 / ε) (6 * Real.log 2 / ε))
  have hL_min_pos : 0 < L_min := by have : 4 ≤ L_min := le_max_left _ _; linarith
  set K : ℝ := max (L_min ^ (A : ℝ)) ((c + 1) * (K_tv + 4 * K_ch))
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_min_pos _) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {X m m₀} hX2 hm hm₀ Z₀ => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_min ≤ Real.log (X : ℝ)
  · have hL4 : 4 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlarge
    have hL12 : 12 / ε ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
    have hL6 : 6 * Real.log 2 / ε ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlarge
    have hlog2_le : Real.log 2 ≤ (ε / 6) * Real.log (X : ℝ) := by
      have := (div_le_iff₀ hε_pos).mp hL6; linarith
    have hm_le_R : (m : ℝ) ≤ c * Real.log (X : ℝ) :=
      le_trans (Nat.cast_le.mpr hm) (Nat.floor_le (by positivity))
    -- Union bound over `j ∈ Finset.range (m + 1)`.
    calc
      probDyadicOddMod3 X m₀ Z₀ (fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < (X : ℝ) ^ (ε / 2))
          ≤ ∑ j ∈ Finset.range (m + 1),
              probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseIter j N : ℝ) < (X : ℝ) ^ (ε / 2)) :=
            probDyadicOddMod3_exists_le_sum X m₀ Z₀ m (fun j N => (syracuseIter j N : ℝ) < (X : ℝ) ^ (ε / 2))
      _ ≤ ∑ j ∈ Finset.range (m + 1), (K_tv + 4 * K_ch) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by
            apply Finset.sum_le_sum; intro j hj
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            by_cases hj0 : j = 0
            · -- At `j = 0`, `N > X / 2 ≥ X ^ (ε / 2)` for all `N ∈ dyadicOddMod3 X m₀ Z₀`!
              subst hj0
              have hemp : probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseIter 0 N : ℝ) < (X : ℝ) ^ (ε / 2)) = 0 := by
                unfold probDyadicOddMod3
                have hf : (dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseIter 0 N : ℝ) < (X : ℝ) ^ (ε / 2)) = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]; intro N hN
                  rcases Finset.mem_filter.mp hN with ⟨hNd, hlt⟩
                  rw [syracuseIter_zero] at hlt
                  have hN_lo : X / 2 < N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hNd).1).1
                  have hX2N : (X : ℝ) / 2 < (N : ℝ) := by
                    have : X < 2 * N := by omega
                    have hR : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast this
                    linarith
                  have hX_ge : (X : ℝ) ^ (ε / 2) ≤ (X : ℝ) / 2 := by
                    have hlog_half : Real.log ((X : ℝ) ^ (ε / 2)) ≤ Real.log ((X : ℝ) / 2) := by
                      rw [Real.log_rpow hX_pos, Real.log_div (ne_of_gt hX_pos) (by norm_num)]
                      have : (ε / 2) * Real.log (X : ℝ) ≤ (1 / 2) * Real.log (X : ℝ) := by nlinarith
                      have : Real.log 2 ≤ (1 / 2) * Real.log (X : ℝ) := by linarith [log_two_bounds_tv.2]
                      linarith
                    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hX_pos _) (by positivity)).mp hlog_half
                  linarith
                rw [hf]; simp
              rw [hemp]; positivity
            · -- For `1 ≤ j ≤ m`, `S^j(N) < X^(ε/2)` forces `S_j(N) - 2 j > α * log X`!
              have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
              have hj_le_cX : (j : ℝ) ≤ c * Real.log (X : ℝ) :=
                le_trans (Nat.cast_le.mpr hjm) hm_le_R
              let E_j : ℕ → Prop := fun S => α * Real.log (X : ℝ) < (S : ℝ) - 2 * (j : ℝ)
              have hmono :
                  probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseIter j N : ℝ) < (X : ℝ) ^ (ε / 2)) ≤
                    probDyadicOddMod3 X m₀ Z₀ (fun N => E_j (syracuseVals j N).sum) := by
                apply probDyadicOddMod3_mono; intro N hNd hlt
                have hN_odd : Odd N := (Finset.mem_filter.mp hNd).2.1
                have hN_lo : X / 2 < N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hNd).1).1
                have hX2N : (X : ℝ) / 2 < (N : ℝ) := by
                  have : X < 2 * N := by omega
                  have hR : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast this
                  linarith
                have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
                have hlogN_ge : Real.log (X : ℝ) - Real.log 2 ≤ Real.log (N : ℝ) := by
                  have h := Real.log_le_log (by positivity) (le_of_lt hX2N)
                  rwa [Real.log_div (ne_of_gt hX_pos) (by norm_num)] at h
                have hlogSj_lt : Real.log (syracuseIter j N : ℝ) < (ε / 2) * Real.log (X : ℝ) := by
                  have h := Real.log_lt_log (Nat.cast_pos.mpr (syracuseIter_pos_of_odd hN_odd)) hlt
                  rwa [Real.log_rpow hX_pos] at h
                have hlin := log_syracuseIter_ge_linear (k := j) hN_odd
                have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
                  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
                    Real.log_pow]; push_cast; ring
                have hj43 : (j : ℝ) * Real.log (4 / 3 : ℝ) ≤ (1 - ε) * Real.log (X : ℝ) := by
                  have h := mul_le_mul_of_nonneg_right hj_le_cX (le_of_lt log_four_thirds_pos_tv)
                  dsimp only [ε]; linarith
                have hS_log2 : (ε / 3) * Real.log (X : ℝ) <
                    (((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)) * Real.log 2 := by
                  have hident :
                      Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2 =
                      Real.log (N : ℝ) - (j : ℝ) * Real.log (4 / 3 : ℝ) -
                        (((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)) * Real.log 2 := by
                    rw [hlog43]; ring
                  linarith
                dsimp only [E_j, α]
                have hrew : ε / (3 * Real.log 2) * Real.log (X : ℝ) =
                    ((ε / 3) * Real.log (X : ℝ)) / Real.log 2 := by ring
                rw [hrew, div_lt_iff₀ log_two_pos_tv]
                exact hS_log2
              have htv_j := htv hX2 (le_trans hjm hm) hm₀ Z₀ E_j
              -- Bound `syrSumLaw j E_j ≤ 4 * K_ch * (log X)^(-(A+1))` via `syrSumProb_two_sided_chernoff`!
              set lam : ℝ := α * Real.log (X : ℝ)
              have hlam_pos : 0 < lam := mul_pos hα_pos hlogX_pos
              have hlaw_le : syrSumLaw j E_j ≤ 4 * K_ch * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by
                have hcompl : syrSumLaw j E_j ≤ 1 - syrSumLaw j (fun S => |(S : ℝ) - 2 * (j : ℝ)| ≤ lam) := by
                  have h1 := syrSumLaw_add_compl j (fun S => |(S : ℝ) - 2 * (j : ℝ)| ≤ lam)
                  have h2 : syrSumLaw j E_j ≤ syrSumLaw j (fun S => ¬ (|(S : ℝ) - 2 * (j : ℝ)| ≤ lam)) := by
                    apply syrSumLaw_mono; intro S hS hle
                    have := (abs_le.mp hle).2
                    dsimp only [E_j, lam] at hS
                    linarith
                  linarith
                let M0 := ⌊2 * (j : ℝ) + lam⌋₊ + 1
                have hM0_gt : 2 * (j : ℝ) + lam < (M0 : ℝ) := by
                  have := Nat.lt_floor_add_one (2 * (j : ℝ) + lam)
                  dsimp only [M0]; push_cast; exact this
                have hch := syrSumProb_two_sided_chernoff (M := M0) hj1 (le_of_lt hlam_pos) hM0_gt
                have htr_le : ∑ S ∈ (Finset.range M0).filter (fun S : ℕ => |(S : ℝ) - 2 * (j : ℝ)| ≤ lam), syrSumProb j S ≤
                    syrSumLaw j (fun S => |(S : ℝ) - 2 * (j : ℝ)| ≤ lam) :=
                  syrSumLawTrunc_le_syrSumLaw j (fun S => |(S : ℝ) - 2 * (j : ℝ)| ≤ lam) M0
                have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
                have hexp1 : Real.exp (-(lam ^ 2 / (12 * (j : ℝ)))) ≤ K_ch * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by
                  have hdiv : c_ch * Real.log (X : ℝ) ≤ lam ^ 2 / (12 * (j : ℝ)) := by
                    rw [le_div_iff₀ (by positivity)]
                    have hc1 : c_ch ≤ α ^ 2 / (12 * c) := min_le_left _ _
                    have hmul1 : c_ch * (12 * (j : ℝ)) ≤ (α ^ 2 / (12 * c)) * (12 * (c * Real.log (X : ℝ))) :=
                      mul_le_mul hc1 (by linarith) (by positivity) (by positivity)
                    have hsimp : (α ^ 2 / (12 * c)) * (12 * (c * Real.log (X : ℝ))) = α ^ 2 * Real.log (X : ℝ) := by
                      field_simp [ne_of_gt hc0]
                    have hmul2 := mul_le_mul_of_nonneg_left (by linarith : c_ch * (12 * (j : ℝ)) ≤ α ^ 2 * Real.log (X : ℝ))
                      (le_of_lt hlogX_pos)
                    dsimp only [lam]; linarith
                  exact le_trans (Real.exp_le_exp.mpr (by linarith)) (hch_exp (Real.log (X : ℝ)) (by linarith))
                have hexp2 : Real.exp (-(lam / 6)) ≤ K_ch * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by
                  have hle : c_ch * Real.log (X : ℝ) ≤ lam / 6 := by
                    have hc2 : c_ch ≤ α / 6 := min_le_right _ _
                    have := mul_le_mul_of_nonneg_right hc2 (le_of_lt hlogX_pos)
                    dsimp only [lam]; linarith
                  exact le_trans (Real.exp_le_exp.mpr (by linarith)) (hch_exp (Real.log (X : ℝ)) (by linarith))
                linarith
              linarith [(abs_le.mp htv_j).2]
      _ = ((m + 1 : ℕ) : ℝ) * ((K_tv + 4 * K_ch) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) := by simp
      _ ≤ ((c + 1) * Real.log (X : ℝ)) * ((K_tv + 4 * K_ch) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            push_cast; linarith
      _ = ((c + 1) * (K_tv + 4 * K_ch)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
            have hrpow : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) =
                (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
              rw [← Real.rpow_one_add' (le_of_lt hlogX_pos)]
              · congr 1; push_cast; ring
              · have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
                push_cast; linarith
            calc
              (c + 1) * Real.log (X : ℝ) * ((K_tv + 4 * K_ch) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)))
                  = ((c + 1) * (K_tv + 4 * K_ch)) * (Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) := by ring
              _ = ((c + 1) * (K_tv + 4 * K_ch)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by rw [hrpow]
      _ ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hlt : Real.log (X : ℝ) < L_min := not_le.mp hlarge
    have hp1 := probDyadicOddMod3_le_one X m₀ Z₀
      (fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < (X : ℝ) ^ (ε / 2))
    have hone_le : (1 : ℝ) ≤ L_min ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow : (Real.log (X : ℝ)) ^ (A : ℝ) ≤ L_min ^ (A : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rw [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hK_le : L_min ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith

/-- **Log-Orbit Linearization on `dyadicOddMod3` (`probDyadicOddMod3_log_orbit_approx`)**:
Outside probability `O_{c, A}((log X)^(-A))`, every `N ∈ dyadicOddMod3 X m₀ Z₀` satisfies
`0 ≤ log S^j(N) - (log N + j log 3 - S_j(N) log 2) ≤ X^(-ε/3)` for ALL `j ≤ m ≤ ⌊c log X⌋₊`,
where `ε = 1 - c * log(4/3) > 0`. -/
theorem probDyadicOddMod3_log_orbit_approx (A : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m m₀ : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊ →
        ∀ Z₀ : ZMod (3 ^ m₀),
          probDyadicOddMod3 X m₀ Z₀
              (fun N => ∃ j ≤ m,
                (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 3)) <
                  Real.log (syracuseIter j N : ℝ) -
                    (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
            K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set ε : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hε_pos : 0 < ε := by
    dsimp only [ε]; have := (lt_div_iff₀ log_four_thirds_pos_tv).mp hclt; linarith
  obtain ⟨K_min, hK_min_pos, hmin⟩ := probDyadicOddMod3_min_orbit_ge A hA hc0 hclt
  -- Choose `L_lin` large enough so `c * log X / 3 ≤ X ^ (ε / 6)` whenever `L_lin ≤ log X`.
  set L_lin : ℝ := max 4 (24 * c / ε ^ 2)
  have hL_lin_pos : 0 < L_lin := by have : 4 ≤ L_lin := le_max_left _ _; linarith
  set K : ℝ := max (L_lin ^ (A : ℝ)) K_min
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_lin_pos _) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {X m m₀} hX2 hm hm₀ Z₀ => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_lin ≤ Real.log (X : ℝ)
  · have hL24 : 24 * c / ε ^ 2 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlarge
    have hbound_c : c * Real.log (X : ℝ) / 3 ≤ (X : ℝ) ^ (ε / 6) := by
      have hsq : ((ε / 6) * Real.log (X : ℝ)) ^ 2 / 2 ≤ (X : ℝ) ^ (ε / 6) := by
        rw [Real.rpow_def_of_pos hX_pos, mul_comm (Real.log (X : ℝ))]
        have h2 := Real.sum_le_exp_of_nonneg (show 0 ≤ (ε / 6) * Real.log (X : ℝ) by positivity) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h2
        have ht_nn : 0 ≤ (ε / 6) * Real.log (X : ℝ) := by positivity
        linarith
      have h1 : 24 * c ≤ Real.log (X : ℝ) * ε ^ 2 := (div_le_iff₀ (by positivity)).mp hL24
      have h2 : c / 3 ≤ (ε / 6) ^ 2 * Real.log (X : ℝ) / 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hlogX_pos)
      have h4 : (ε / 6) ^ 2 * Real.log (X : ℝ) / 2 * Real.log (X : ℝ) = ((ε / 6) * Real.log (X : ℝ)) ^ 2 / 2 := by ring
      linarith
    have hmono :
        probDyadicOddMod3 X m₀ Z₀
            (fun N => ∃ j ≤ m, (X : ℝ) ^ (-(ε / 3)) <
              Real.log (syracuseIter j N : ℝ) -
                (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
          probDyadicOddMod3 X m₀ Z₀ (fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < (X : ℝ) ^ (ε / 2)) := by
      apply probDyadicOddMod3_mono; intro N hNd ⟨j, hjm, hgt⟩
      by_contra hall
      push Not at hall
      have hodd : Odd N := (Finset.mem_filter.mp hNd).2.1
      have happrox := log_syracuseIter_approx (k := j) hodd (Real.rpow_pos_of_pos hX_pos (ε / 2))
        (fun i hi => hall i (by omega))
      have hj_le : (j : ℝ) ≤ c * Real.log (X : ℝ) :=
        le_trans (Nat.cast_le.mpr (le_trans hjm hm)) (Nat.floor_le (by positivity))
      have hdiv_le : (j : ℝ) / (3 * (X : ℝ) ^ (ε / 2)) ≤ (X : ℝ) ^ (-(ε / 3)) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : (j : ℝ) / 3 ≤ (X : ℝ) ^ (ε / 6) := by linarith
        have h2 : (X : ℝ) ^ (-(ε / 3)) * (3 * (X : ℝ) ^ (ε / 2)) = 3 * (X : ℝ) ^ (ε / 6) := by
          calc
            (X : ℝ) ^ (-(ε / 3)) * (3 * (X : ℝ) ^ (ε / 2))
                = 3 * ((X : ℝ) ^ (-(ε / 3)) * (X : ℝ) ^ (ε / 2)) := by ring
            _ = 3 * (X : ℝ) ^ (-(ε / 3) + ε / 2) := by rw [← Real.rpow_add hX_pos]
            _ = 3 * (X : ℝ) ^ (ε / 6) := by congr 2; ring
        linarith
      linarith [happrox.2]
    exact le_trans hmono (le_trans (hmin hX2 hm hm₀ Z₀)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · have hlt : Real.log (X : ℝ) < L_lin := not_le.mp hlarge
    have hp1 := probDyadicOddMod3_le_one X m₀ Z₀
      (fun N => ∃ j ≤ m, (X : ℝ) ^ (-(ε / 3)) <
        Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))
    have hone_le : (1 : ℝ) ≤ L_lin ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow : (Real.log (X : ℝ)) ^ (A : ℝ) ≤ L_lin ^ (A : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rw [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hK_le : L_lin ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith

/-! ### 4B. Odd `[1, X]` Dyadic Shell Lifting -/

/-- All odd positive integers in `[1, X]`. -/
def oddIcc (X : ℕ) : Finset ℕ := (Finset.Icc 1 X).filter Odd

/-- Empirical uniform probability on odd integers in `[1, X]`. -/
noncomputable def probOddIcc (X : ℕ) (P : ℕ → Prop) : ℝ :=
  (((oddIcc X).filter P).card : ℝ) / ((oddIcc X).card : ℝ)

theorem probOddIcc_nonneg (X : ℕ) (P : ℕ → Prop) : 0 ≤ probOddIcc X P :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem probOddIcc_le_one (X : ℕ) (P : ℕ → Prop) : probOddIcc X P ≤ 1 := by
  unfold probOddIcc
  by_cases h0 : (oddIcc X).card = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact_mod_cast Finset.card_filter_le (oddIcc X) P

theorem probOddIcc_mono (X : ℕ) {P Q : ℕ → Prop} (h : ∀ N ∈ oddIcc X, P N → Q N) :
    probOddIcc X P ≤ probOddIcc X Q := by
  unfold probOddIcc
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun N hN => by
    rcases Finset.mem_filter.mp hN with ⟨hNd, hP⟩
    exact Finset.mem_filter.mpr ⟨hNd, h N hNd hP⟩)

theorem probOddIcc_congr (X : ℕ) {P Q : ℕ → Prop} (h : ∀ N ∈ oddIcc X, P N ↔ Q N) :
    probOddIcc X P = probOddIcc X Q := by
  unfold probOddIcc; congr 3
  ext N; simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (h N h1).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (h N h1).mpr h2⟩⟩

theorem oddIcc_card_eq (X : ℕ) : (oddIcc X).card = (X + 1) / 2 := by
  induction X with
  | zero => simp [oddIcc]
  | succ X ih =>
      have hsplit : Finset.Icc 1 (X + 1) = insert (X + 1) (Finset.Icc 1 X) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : X + 1 ∉ Finset.Icc 1 X := by simp
      unfold oddIcc at ih ⊢
      rw [hsplit, Finset.filter_insert]
      by_cases hodd : Odd (X + 1)
      · simp only [hodd, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1), ih]
        rcases hodd with ⟨k, hk⟩; omega
      · simp only [hodd, ↓reduceIte, ih]
        have hev : Even (X + 1) := Nat.not_odd_iff_even.mp hodd
        rcases hev with ⟨k, hk⟩; omega

/-- Exact dyadic partition of `oddIcc X` into `oddIcc (X / 2^K)` plus `K` disjoint dyadic shells
`dyadicOddMod3 (X / 2^k) 0 0` (`k < K`). -/
private theorem oddIcc_dyadic_partition (X K : ℕ) :
    oddIcc X = oddIcc (X / 2 ^ K) ∪ (Finset.range K).biUnion (fun k => dyadicOddMod3 (X / 2 ^ k) 0 0) ∧
      Disjoint (oddIcc (X / 2 ^ K)) ((Finset.range K).biUnion (fun k => dyadicOddMod3 (X / 2 ^ k) 0 0)) ∧
      Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun k => dyadicOddMod3 (X / 2 ^ k) 0 0) := by
  have hmem_dyad : ∀ Y N, N ∈ dyadicOddMod3 Y 0 0 ↔ (Y / 2 < N ∧ N ≤ Y ∧ Odd N) := by
    intro Y N
    unfold dyadicOddMod3
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, _⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, h3, ?_⟩
      change (N : ZMod 1) = (0 : ZMod 1)
      exact Subsingleton.elim _ _
  have hdiv_step : ∀ k, (X / 2 ^ k) / 2 = X / 2 ^ (k + 1) := by
    intro k; rw [Nat.div_div_eq_div_mul, pow_succ]
  have hpart : oddIcc X = oddIcc (X / 2 ^ K) ∪ (Finset.range K).biUnion (fun k => dyadicOddMod3 (X / 2 ^ k) 0 0) := by
    induction K with
    | zero => simp [oddIcc]
    | succ K ih =>
        have hbi : (Finset.range (K + 1)).biUnion (fun k => dyadicOddMod3 (X / 2 ^ k) 0 0) =
            (Finset.range K).biUnion (fun k => dyadicOddMod3 (X / 2 ^ k) 0 0) ∪ dyadicOddMod3 (X / 2 ^ K) 0 0 := by
          rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        have hcore : oddIcc (X / 2 ^ K) = oddIcc (X / 2 ^ (K + 1)) ∪ dyadicOddMod3 (X / 2 ^ K) 0 0 := by
          ext N; simp only [oddIcc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, hmem_dyad]
          rw [← hdiv_step K]
          constructor
          · rintro ⟨⟨h1, h2⟩, hodd⟩
            by_cases hle : N ≤ (X / 2 ^ K) / 2
            · exact Or.inl ⟨⟨h1, hle⟩, hodd⟩
            · exact Or.inr ⟨by omega, h2, hodd⟩
          · rintro (⟨⟨h1, h2⟩, hodd⟩ | ⟨h1, h2, hodd⟩)
            · exact ⟨⟨h1, le_trans h2 (Nat.div_le_self _ 2)⟩, hodd⟩
            · exact ⟨⟨by omega, h2⟩, hodd⟩
        rw [ih, hbi, hcore, Finset.union_assoc, Finset.union_comm (dyadicOddMod3 (X / 2 ^ K) 0 0)]
  have hpair : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun k => dyadicOddMod3 (X / 2 ^ k) 0 0) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro N h1 h2
    rw [hmem_dyad] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : X / 2 ^ k₂ ≤ X / 2 ^ (k₁ + 1) := Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      rw [← hdiv_step k₁] at hle; omega
    · have hle : X / 2 ^ k₁ ≤ X / 2 ^ (k₂ + 1) := Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      rw [← hdiv_step k₂] at hle; omega
  have hdisj : Disjoint (oddIcc (X / 2 ^ K)) ((Finset.range K).biUnion (fun k => dyadicOddMod3 (X / 2 ^ k) 0 0)) := by
    rw [Finset.disjoint_left]; intro N h1 h2
    have hN_le : N ≤ X / 2 ^ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    rcases Finset.mem_biUnion.mp h2 with ⟨k, hk, hNk⟩
    have hk_lt : k < K := Finset.mem_range.mp hk
    rw [hmem_dyad] at hNk
    have hle : X / 2 ^ K ≤ X / 2 ^ (k + 1) := Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
    rw [← hdiv_step k] at hle; omega
  exact ⟨hpart, hdisj, hpair⟩

/-- **Universal Dyadic Shell Lifting Lemma (`probOddIcc_sub_le_of_dyadic`)**:
If `|probDyadicOddMod3 (X / 2^k) 0 0 P - p| ≤ ε` on every shell `k < K`, then
`|probOddIcc X P - p| ≤ ε + (oddIcc (X / 2^K)).card / (oddIcc X).card`. -/
theorem probOddIcc_sub_le_of_dyadic {X K : ℕ} (hX1 : 1 ≤ X) (P : ℕ → Prop) {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hshells : ∀ k < K, |probDyadicOddMod3 (X / 2 ^ k) 0 0 P - p| ≤ ε) :
    |probOddIcc X P - p| ≤ ε + ((oddIcc (X / 2 ^ K)).card : ℝ) / ((oddIcc X).card : ℝ) := by
  obtain ⟨hpart, hdisj, hpair⟩ := oddIcc_dyadic_partition X K
  set S_all := oddIcc X
  set S_core := oddIcc (X / 2 ^ K)
  set S_sh : ℕ → Finset ℕ := fun k => dyadicOddMod3 (X / 2 ^ k) 0 0
  have hS_pos : (0 : ℝ) < (S_all.card : ℝ) := by
    dsimp only [S_all]; rw [oddIcc_card_eq]; exact_mod_cast (show 0 < (X + 1) / 2 by omega)
  have hcard_total : (S_all.card : ℝ) = (S_core.card : ℝ) + ∑ k ∈ Finset.range K, ((S_sh k).card : ℝ) := by
    have hnat : S_all.card = S_core.card + ∑ k ∈ Finset.range K, (S_sh k).card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair]
    exact_mod_cast hnat
  have hcard_P : ((S_all.filter P).card : ℝ) =
      ((S_core.filter P).card : ℝ) + ∑ k ∈ Finset.range K, (((S_sh k).filter P).card : ℝ) := by
    have hdisjP : Disjoint (S_core.filter P) (((Finset.range K).biUnion S_sh).filter P) :=
      Finset.disjoint_filter_filter hdisj
    have hpairP : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun k => (S_sh k).filter P) := by
      intro k₁ hk₁ k₂ hk₂ hne
      exact Finset.disjoint_filter_filter (hpair hk₁ hk₂ hne)
    have hpartP : S_all.filter P = S_core.filter P ∪ (Finset.range K).biUnion (fun k => (S_sh k).filter P) := by
      rw [hpart, Finset.filter_union, Finset.filter_biUnion]
    have hnat : (S_all.filter P).card = (S_core.filter P).card + ∑ k ∈ Finset.range K, ((S_sh k).filter P).card := by
      rw [hpartP, Finset.card_union_of_disjoint (by rw [← Finset.filter_biUnion]; exact hdisjP),
        Finset.card_biUnion hpairP]
    exact_mod_cast hnat
  have hnum :
      |((S_all.filter P).card : ℝ) - p * (S_all.card : ℝ)| ≤
        ε * (S_all.card : ℝ) + (S_core.card : ℝ) := by
    rw [hcard_P, hcard_total]
    have hrew :
        (((S_core.filter P).card : ℝ) + ∑ k ∈ Finset.range K, (((S_sh k).filter P).card : ℝ)) -
          p * ((S_core.card : ℝ) + ∑ k ∈ Finset.range K, ((S_sh k).card : ℝ)) =
        (((S_core.filter P).card : ℝ) - p * (S_core.card : ℝ)) +
          ∑ k ∈ Finset.range K, ((((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ)) := by
      rw [mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [hrew]
    have hcore_abs : |((S_core.filter P).card : ℝ) - p * (S_core.card : ℝ)| ≤ (S_core.card : ℝ) := by
      have hf_le : ((S_core.filter P).card : ℝ) ≤ (S_core.card : ℝ) := by
        exact_mod_cast Finset.card_filter_le S_core P
      have hf_nn : (0 : ℝ) ≤ ((S_core.filter P).card : ℝ) := Nat.cast_nonneg _
      have hp_le : p * (S_core.card : ℝ) ≤ (S_core.card : ℝ) := by
        have := mul_le_mul_of_nonneg_right hp1 (Nat.cast_nonneg (α := ℝ) S_core.card); linarith
      have hp_nn : 0 ≤ p * (S_core.card : ℝ) := mul_nonneg hp0 (Nat.cast_nonneg _)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsh_abs : ∀ k ∈ Finset.range K,
        |(((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ)| ≤ ε * ((S_sh k).card : ℝ) := by
      intro k hk
      by_cases h0 : (S_sh k).card = 0
      · have hf0 : ((S_sh k).filter P).card = 0 :=
          Nat.eq_zero_of_le_zero (by rw [← h0]; exact Finset.card_filter_le _ _)
        simp [h0, hf0]
      · have hpos : (0 : ℝ) < ((S_sh k).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hsh := hshells k (Finset.mem_range.mp hk)
        unfold probDyadicOddMod3 at hsh
        have hmul := mul_le_mul_of_nonneg_right hsh (le_of_lt hpos)
        have hident :
            |((((S_sh k).filter P).card : ℝ) / ((S_sh k).card : ℝ) - p)| * ((S_sh k).card : ℝ) =
            |(((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ)| := by
          conv_lhs => arg 2; rw [← abs_of_pos hpos]
          rw [← abs_mul, sub_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]
        exact hident ▸ hmul
    calc
      |(((S_core.filter P).card : ℝ) - p * (S_core.card : ℝ)) +
            ∑ k ∈ Finset.range K, ((((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ))|
          ≤ |((S_core.filter P).card : ℝ) - p * (S_core.card : ℝ)| +
            |∑ k ∈ Finset.range K, ((((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ))| := abs_add_le _ _
      _ ≤ (S_core.card : ℝ) + ∑ k ∈ Finset.range K, |(((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ)| :=
            add_le_add hcore_abs (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (S_core.card : ℝ) + ∑ k ∈ Finset.range K, ε * ((S_sh k).card : ℝ) :=
            add_le_add le_rfl (Finset.sum_le_sum hsh_abs)
      _ = (S_core.card : ℝ) + ε * (∑ k ∈ Finset.range K, ((S_sh k).card : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ ε * ((S_core.card : ℝ) + ∑ k ∈ Finset.range K, ((S_sh k).card : ℝ)) + (S_core.card : ℝ) := by
            have hnn : 0 ≤ ε * (S_core.card : ℝ) := mul_nonneg hε (Nat.cast_nonneg _)
            linarith
  have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hS_pos)
  have hlhs : |((S_all.filter P).card : ℝ) - p * (S_all.card : ℝ)| / (S_all.card : ℝ) = |probOddIcc X P - p| := by
    conv_lhs => arg 2; rw [← abs_of_pos hS_pos]
    rw [← abs_div, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hS_pos)]
    rfl
  have hrhs : (ε * (S_all.card : ℝ) + (S_core.card : ℝ)) / (S_all.card : ℝ) =
      ε + (S_core.card : ℝ) / (S_all.card : ℝ) := by
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hS_pos)]
  linarith

/-- **Fixed-Horizon Multi-Block TV Coupling on Odd `[1, X]` (`tv_fixed_horizon_odd_Icc`)**:
For every `A ≥ 1`, `0 < c < 1 / log(4/3)`, all `X ≥ 2`, all `m ≤ ⌊c log X⌋₊`, and EVERY `E : ℕ → Prop`,
`|probOddIcc X (E ∘ S_m) - syrSumLaw m E| ≤ K_{c, A} * (log X)^(-A)`. -/
theorem tv_fixed_horizon_odd_Icc (A : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ E : ℕ → Prop,
          |probOddIcc X (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤
            K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith
  set η : ℝ := 1 - c / c'
  have hη_pos : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one hc'_pos]; exact hc'_gt
  obtain ⟨K_dy, hK_dy_pos, hdy⟩ := tv_fixed_horizon_dyadicOddMod3 A hA hc'_pos hc'_lt
  -- Choose `L_sh` so `K_sh = ⌈A * log(log X) / log 2⌉₊ + 1` satisfies `(K_sh * log 2 + 2) ≤ (η / 2) * log X`.
  set L_sh : ℝ := max 400 ((16 * (A : ℝ) / η) ^ (4 : ℕ))
  have hL_sh_pos : 0 < L_sh := by have : 400 ≤ L_sh := le_max_left _ _; linarith
  set K : ℝ := max (L_sh ^ (A : ℝ)) (K_dy * (1 - η / 2) ^ (-(A : ℝ)) + 4)
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_sh_pos _) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {X m} hX2 hm E => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_sh ≤ Real.log (X : ℝ)
  · have hL400 : 400 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlarge
    have hLη : (16 * (A : ℝ) / η) ^ (4 : ℕ) ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlarge
    set K_sh : ℕ := ⌊(A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1
    have hKsh_log2_ge : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (K_sh : ℝ) * Real.log 2 := by
      have hfl := Nat.lt_floor_add_one ((A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2)
      have h1 : (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 ≤ (K_sh : ℝ) := by
        dsimp only [K_sh]; push_cast; linarith
      have := (div_le_iff₀ log_two_pos_tv).mp h1
      linarith
    have hKsh_log2_le : (K_sh : ℝ) * Real.log 2 + 2 ≤ (η / 2) * Real.log (X : ℝ) := by
      have hloglog : Real.log (Real.log (X : ℝ)) ≤ 4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) :=
        log_le_rpow_quarter_tv (by linarith)
      have hq : 16 * (A : ℝ) / η ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hLη (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
        exact h
      have h16A : 16 * (A : ℝ) ≤ η * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
        have := (div_le_iff₀ hη_pos).mp hq; linarith
      have hA_term : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (η / 4) * Real.log (X : ℝ) := by
        have h1 : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤
            (A : ℝ) * (4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hloglog (Nat.cast_nonneg A)
        have h2 : (A : ℝ) * (4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) =
            (1 / 4 : ℝ) * (16 * (A : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by ring
        have h3 : (1 / 4 : ℝ) * (16 * (A : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤
            (1 / 4 : ℝ) * (η * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
          have := mul_le_mul_of_nonneg_left h16A (by norm_num : (0 : ℝ) ≤ 1 / 4)
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have hhalf : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (X : ℝ) := by
          rw [← Real.rpow_add hlogX_pos]
          calc
            (Real.log (X : ℝ)) ^ (1 / 4 + 1 / 4 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = Real.log (X : ℝ) := Real.rpow_one _
        have h4 : (1 / 4 : ℝ) * (η * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤
            (η / 4) * Real.log (X : ℝ) := by
          have := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ η / 4 by positivity)
          linarith
        linarith
      have hK_fl : ((⌊(A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ : ℕ) : ℝ) ≤
          (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 := Nat.floor_le (by
            have : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg (by linarith)
            positivity)
      have hK_mul : (K_sh : ℝ) * Real.log 2 ≤ (A : ℝ) * Real.log (Real.log (X : ℝ)) + Real.log 2 := by
        have h1 := mul_le_mul_of_nonneg_right hK_fl (le_of_lt log_two_pos_tv)
        rw [div_mul_cancel₀ _ (ne_of_gt log_two_pos_tv)] at h1
        dsimp only [K_sh]; push_cast; linarith
      have hηX : 16 ≤ η * Real.log (X : ℝ) := by
        have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
        have hr1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        have hle1 : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (X : ℝ) := by
          calc
            (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = Real.log (X : ℝ) := Real.rpow_one _
        have := mul_le_mul_of_nonneg_left hle1 (le_of_lt hη_pos)
        linarith
      linarith [log_two_bounds_tv.2]
    have hη_lt1 : η < 1 := by dsimp only [η]; have : 0 < c / c' := div_pos hc0 hc'_pos; linarith
    have h1η2_pos : 0 < 1 - η / 2 := by linarith
    -- Check EVERY shell `k < K_sh`:
    have hshells : ∀ k < K_sh,
        |probDyadicOddMod3 (X / 2 ^ k) 0 0 (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤
          K_dy * (1 - η / 2) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      intro k hk
      set Xk := X / 2 ^ k
      have hk_log2 : (k : ℝ) * Real.log 2 ≤ (K_sh : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hk)) (le_of_lt log_two_pos_tv)
      have hdiv_ge : (X : ℝ) / ((2 ^ k : ℕ) : ℝ) - 1 ≤ (Xk : ℝ) := by
        have hnat : X < 2 ^ k * (Xk + 1) := by
          dsimp only [Xk]; have := Nat.lt_div_mul_add (a := X) (b := 2 ^ k) (by positivity)
          linarith [Nat.mul_comm (X / 2 ^ k) (2 ^ k)]
        have hR : (X : ℝ) < ((2 ^ k : ℕ) : ℝ) * ((Xk : ℝ) + 1) := by exact_mod_cast hnat
        have h2k : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
        have hlt : (X : ℝ) / ((2 ^ k : ℕ) : ℝ) < (Xk : ℝ) + 1 := (div_lt_iff₀ h2k).mpr (by linarith)
        linarith
      have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ Real.exp ((η / 2) * Real.log (X : ℝ) - 2) := by
        have hcast : ((2 ^ k : ℕ) : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [hcast]; exact Real.exp_le_exp.mpr (by linarith)
      have hratio_ge : Real.exp ((1 - η / 2) * Real.log (X : ℝ) + 2) ≤ (X : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        calc
          Real.exp ((1 - η / 2) * Real.log (X : ℝ) + 2) * ((2 ^ k : ℕ) : ℝ)
              ≤ Real.exp ((1 - η / 2) * Real.log (X : ℝ) + 2) * Real.exp ((η / 2) * Real.log (X : ℝ) - 2) :=
                mul_le_mul_of_nonneg_left h2k_le (le_of_lt (Real.exp_pos _))
          _ = Real.exp (Real.log (X : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          _ = (X : ℝ) := Real.exp_log hX_pos
      have hXk_ge : Real.exp ((1 - η / 2) * Real.log (X : ℝ)) ≤ (Xk : ℝ) := by
        have hexp2 : (2 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
        have he1 : (1 : ℝ) ≤ Real.exp ((1 - η / 2) * Real.log (X : ℝ)) :=
          Real.one_le_exp (by positivity)
        have hmul : Real.exp ((1 - η / 2) * Real.log (X : ℝ) + 2) =
            Real.exp ((1 - η / 2) * Real.log (X : ℝ)) * Real.exp 2 := Real.exp_add _ _
        have h2e : 2 * Real.exp ((1 - η / 2) * Real.log (X : ℝ)) ≤
            Real.exp ((1 - η / 2) * Real.log (X : ℝ)) * Real.exp 2 :=
          by nlinarith
        linarith
      have hXk_ge2 : 2 ≤ Xk := by
        have hhalf : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ (1 - η / 2) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlogX_pos)
        have h1 : (2 : ℝ) ≤ Real.exp ((1 - η / 2) * Real.log (X : ℝ)) := by
          have := Real.add_one_le_exp ((1 - η / 2) * Real.log (X : ℝ)); linarith
        have h2 : (2 : ℝ) ≤ (Xk : ℝ) := by linarith
        exact_mod_cast h2
      have hlogXk_ge : (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log (Xk : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos _) hXk_ge
        rwa [Real.log_exp] at h
      have hm_le_c' : m ≤ ⌊c' * Real.log (Xk : ℝ)⌋₊ := by
        apply Nat.le_floor
        have hmR : (m : ℝ) ≤ c * Real.log (X : ℝ) :=
          le_trans (Nat.cast_le.mpr hm) (Nat.floor_le (by positivity))
        have hc_eq : c = (1 - η) * c' := by dsimp only [η]; field_simp [ne_of_gt hc'_pos]; ring
        have h1 : (1 - η) * Real.log (X : ℝ) ≤ (1 - η / 2) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlogX_pos)
        have h2 := mul_le_mul_of_nonneg_left (le_trans h1 hlogXk_ge) (le_of_lt hc'_pos)
        rw [hc_eq] at hmR
        linarith
      have hres := hdy hXk_ge2 hm_le_c' (Nat.zero_le _) 0 E
      have hrpow : (Real.log (Xk : ℝ)) ^ (-(A : ℝ)) ≤
          ((1 - η / 2) * Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlogXk_ge (by linarith [Nat.cast_nonneg (α := ℝ) A])
      rw [Real.mul_rpow (le_of_lt h1η2_pos) (le_of_lt hlogX_pos)] at hrpow
      have := mul_le_mul_of_nonneg_left hrpow (le_of_lt hK_dy_pos)
      linarith
    -- Core fraction `card(oddIcc (X / 2^K_sh)) / card(oddIcc X) ≤ 4 * (log X)^(-A)`.
    have hcore_le : ((oddIcc (X / 2 ^ K_sh)).card : ℝ) / ((oddIcc X).card : ℝ) ≤
        4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [oddIcc_card_eq, oddIcc_card_eq]
      have h2K_ge : (Real.log (X : ℝ)) ^ (A : ℝ) ≤ ((2 ^ K_sh : ℕ) : ℝ) := by
        have hcast : ((2 ^ K_sh : ℕ) : ℝ) = Real.exp ((K_sh : ℝ) * Real.log 2) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [hcast, Real.rpow_def_of_pos hlogX_pos]
        exact Real.exp_le_exp.mpr (by linarith)
      have hX_ge_4_2K : 4 * ((2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) := by
        have h2K_le : ((2 ^ K_sh : ℕ) : ℝ) ≤ Real.exp ((η / 2) * Real.log (X : ℝ) - 2) := by
          have hcast : ((2 ^ K_sh : ℕ) : ℝ) = Real.exp ((K_sh : ℝ) * Real.log 2) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
          rw [hcast]; exact Real.exp_le_exp.mpr (by linarith)
        have h1 : 4 * Real.exp ((η / 2) * Real.log (X : ℝ) - 2) ≤ Real.exp (Real.log (X : ℝ)) := by
          have h4 : (4 : ℝ) ≤ Real.exp 200 := by have := Real.add_one_le_exp (200 : ℝ); linarith
          have hhalf : (η / 2) * Real.log (X : ℝ) ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlogX_pos)
          have h200 : 200 + ((η / 2) * Real.log (X : ℝ) - 2) ≤ Real.log (X : ℝ) := by linarith
          calc
            4 * Real.exp ((η / 2) * Real.log (X : ℝ) - 2)
                ≤ Real.exp 200 * Real.exp ((η / 2) * Real.log (X : ℝ) - 2) :=
                  mul_le_mul_of_nonneg_right h4 (le_of_lt (Real.exp_pos _))
            _ = Real.exp (200 + ((η / 2) * Real.log (X : ℝ) - 2)) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (Real.log (X : ℝ)) := Real.exp_le_exp.mpr h200
        rw [Real.exp_log hX_pos] at h1
        linarith
      have hnum_le : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
        have hdiv : ((X / 2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          have : X / 2 ^ K_sh * 2 ^ K_sh ≤ X := Nat.div_mul_le_self X (2 ^ K_sh)
          exact_mod_cast this
        have h2 : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ (((X / 2 ^ K_sh : ℕ) : ℝ) + 1) / 2 := by
          have : 2 * ((X / 2 ^ K_sh + 1) / 2) ≤ X / 2 ^ K_sh + 1 := by omega
          have hR : 2 * (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ K_sh : ℕ) : ℝ) + 1 := by
            exact_mod_cast this
          linarith
        have hge2 : (1 : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      have hden_ge : (X : ℝ) / 4 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
        have : X ≤ 2 * ((X + 1) / 2) := by omega
        have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hden_pos : (0 : ℝ) < (((X + 1) / 2 : ℕ) : ℝ) := by linarith
      rw [div_le_iff₀ hden_pos]
      have hinv : 1 / ((2 ^ K_sh : ℕ) : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hlogX_pos), one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlogX_pos _) h2K_ge
      calc
        (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ)
            ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := hnum_le
        _ = (X : ℝ) * (1 / ((2 ^ K_sh : ℕ) : ℝ)) := by ring
        _ ≤ (X : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_left hinv (le_of_lt hX_pos)
        _ = 4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) * ((X : ℝ) / 4) := by ring
        _ ≤ 4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) * (((X + 1) / 2 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)
    have hlift := probOddIcc_sub_le_of_dyadic hX1 (fun N => E (syracuseVals m N).sum)
      (syrSumLaw_nonneg m E) (syrSumLaw_le_one m E) (by positivity) hshells
    have hK_le : (K_dy * (1 - η / 2) ^ (-(A : ℝ)) + 4) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤
        K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  · have hlt : Real.log (X : ℝ) < L_sh := not_le.mp hlarge
    have habs_le1 : |probOddIcc X (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤ 1 := by
      have hp0 := probOddIcc_nonneg X (fun N => E (syracuseVals m N).sum)
      have hp1 := probOddIcc_le_one X (fun N => E (syracuseVals m N).sum)
      have hq0 := syrSumLaw_nonneg m E
      have hq1 := syrSumLaw_le_one m E
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hone_le : (1 : ℝ) ≤ L_sh ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow : (Real.log (X : ℝ)) ^ (A : ℝ) ≤ L_sh ^ (A : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rw [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hK_le : L_sh ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith

/-- Minimum orbit lower bound lifted to ALL odd `N ∈ [1, X]` via `probOddIcc_sub_le_of_dyadic`. -/
theorem probOddIcc_min_orbit_ge (A : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        probOddIcc X
            (fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < (X : ℝ) ^ ((1 - c * Real.log (4 / 3 : ℝ)) / 3)) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  -- Use `c' ∈ (c, 1 / log(4/3))` so `ε' = 1 - c' * log(4/3) = (3/4) * ε`, and `(X / 2^k)^(ε'/2) ≥ X^(ε/3)` on every shell!
  set ε : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hε_pos : 0 < ε := by
    dsimp only [ε]; have := (lt_div_iff₀ log_four_thirds_pos_tv).mp hclt; linarith
  set c' : ℝ := c + ε / (4 * Real.log (4 / 3 : ℝ))
  have hc'_gt : c < c' := by
    have hpos : 0 < ε / (4 * Real.log (4 / 3 : ℝ)) := div_pos hε_pos (mul_pos (by norm_num) log_four_thirds_pos_tv)
    dsimp only [c']; linarith
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hε'_eq : 1 - c' * Real.log (4 / 3 : ℝ) = (3 / 4 : ℝ) * ε := by
    dsimp only [c', ε]; field_simp [ne_of_gt log_four_thirds_pos_tv]; ring
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by
    rw [lt_div_iff₀ log_four_thirds_pos_tv]; linarith
  set η : ℝ := min (1 - c / c') (1 / 9 : ℝ)
  have hη_pos : 0 < η := lt_min (by rw [sub_pos, div_lt_one hc'_pos]; exact hc'_gt) (by norm_num)
  have hη_le1 : η ≤ 1 - c / c' := min_le_left _ _
  have hη_le9 : η ≤ 1 / 9 := min_le_right _ _
  obtain ⟨K_dy, hK_dy_pos, hdy⟩ := probDyadicOddMod3_min_orbit_ge A hA hc'_pos hc'_lt
  set L_sh : ℝ := max 400 ((16 * (A : ℝ) / η) ^ (4 : ℕ))
  have hL_sh_pos : 0 < L_sh := by have : 400 ≤ L_sh := le_max_left _ _; linarith
  set K : ℝ := max (L_sh ^ (A : ℝ)) (K_dy * (1 - η / 2) ^ (-(A : ℝ)) + 4)
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_sh_pos _) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {X m} hX2 hm => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_sh ≤ Real.log (X : ℝ)
  · have hL400 : 400 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlarge
    have hLη : (16 * (A : ℝ) / η) ^ (4 : ℕ) ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlarge
    set K_sh : ℕ := ⌊(A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1
    have hKsh_log2_ge : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (K_sh : ℝ) * Real.log 2 := by
      have hfl := Nat.lt_floor_add_one ((A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2)
      have h1 : (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 ≤ (K_sh : ℝ) := by
        dsimp only [K_sh]; push_cast; linarith
      have := (div_le_iff₀ log_two_pos_tv).mp h1; linarith
    have hKsh_log2_le : (K_sh : ℝ) * Real.log 2 + 2 ≤ (η / 2) * Real.log (X : ℝ) := by
      have hloglog : Real.log (Real.log (X : ℝ)) ≤ 4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) :=
        log_le_rpow_quarter_tv (by linarith)
      have hq : 16 * (A : ℝ) / η ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hLη (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
        exact h
      have h16A : 16 * (A : ℝ) ≤ η * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
        have := (div_le_iff₀ hη_pos).mp hq; linarith
      have hA_term : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (η / 4) * Real.log (X : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hloglog (Nat.cast_nonneg A)
        have h2 : (A : ℝ) * (4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) =
            (1 / 4 : ℝ) * (16 * (A : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by ring
        have h3 : (1 / 4 : ℝ) * (16 * (A : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤
            (1 / 4 : ℝ) * (η * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
          have := mul_le_mul_of_nonneg_left h16A (by norm_num : (0 : ℝ) ≤ 1 / 4)
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have hhalf : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (X : ℝ) := by
          rw [← Real.rpow_add hlogX_pos]
          calc
            (Real.log (X : ℝ)) ^ (1 / 4 + 1 / 4 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = Real.log (X : ℝ) := Real.rpow_one _
        have h4 : (1 / 4 : ℝ) * (η * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤
            (η / 4) * Real.log (X : ℝ) := by
          have := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ η / 4 by positivity); linarith
        linarith
      have hK_fl : ((⌊(A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ : ℕ) : ℝ) ≤
          (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 := Nat.floor_le (by
            have : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg (by linarith); positivity)
      have hK_mul : (K_sh : ℝ) * Real.log 2 ≤ (A : ℝ) * Real.log (Real.log (X : ℝ)) + Real.log 2 := by
        have h1 := mul_le_mul_of_nonneg_right hK_fl (le_of_lt log_two_pos_tv)
        rw [div_mul_cancel₀ _ (ne_of_gt log_two_pos_tv)] at h1
        dsimp only [K_sh]; push_cast; linarith
      have hηX : 16 ≤ η * Real.log (X : ℝ) := by
        have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
        have hle1 : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (X : ℝ) := by
          calc
            (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = Real.log (X : ℝ) := Real.rpow_one _
        have := mul_le_mul_of_nonneg_left hle1 (le_of_lt hη_pos)
        linarith
      linarith [log_two_bounds_tv.2]
    have h1η2_pos : 0 < 1 - η / 2 := by linarith
    have hshells : ∀ k < K_sh,
        |probDyadicOddMod3 (X / 2 ^ k) 0 0
            (fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < (X : ℝ) ^ (ε / 3)) - 0| ≤
          K_dy * (1 - η / 2) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      intro k hk
      rw [sub_zero, abs_of_nonneg (probDyadicOddMod3_nonneg _ _ _ _)]
      set Xk := X / 2 ^ k
      have hk_log2 : (k : ℝ) * Real.log 2 ≤ (K_sh : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hk)) (le_of_lt log_two_pos_tv)
      have hdiv_ge : (X : ℝ) / ((2 ^ k : ℕ) : ℝ) - 1 ≤ (Xk : ℝ) := by
        have hnat : X < 2 ^ k * (Xk + 1) := by
          dsimp only [Xk]; have := Nat.lt_div_mul_add (a := X) (b := 2 ^ k) (by positivity)
          linarith [Nat.mul_comm (X / 2 ^ k) (2 ^ k)]
        have hR : (X : ℝ) < ((2 ^ k : ℕ) : ℝ) * ((Xk : ℝ) + 1) := by exact_mod_cast hnat
        have hlt : (X : ℝ) / ((2 ^ k : ℕ) : ℝ) < (Xk : ℝ) + 1 :=
          (div_lt_iff₀ (show (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) by positivity)).mpr (by linarith)
        linarith
      have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ Real.exp ((η / 2) * Real.log (X : ℝ) - 2) := by
        have hcast : ((2 ^ k : ℕ) : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [hcast]; exact Real.exp_le_exp.mpr (by linarith)
      have hratio_ge : Real.exp ((1 - η / 2) * Real.log (X : ℝ) + 2) ≤ (X : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        calc
          Real.exp ((1 - η / 2) * Real.log (X : ℝ) + 2) * ((2 ^ k : ℕ) : ℝ)
              ≤ Real.exp ((1 - η / 2) * Real.log (X : ℝ) + 2) * Real.exp ((η / 2) * Real.log (X : ℝ) - 2) :=
                mul_le_mul_of_nonneg_left h2k_le (le_of_lt (Real.exp_pos _))
          _ = Real.exp (Real.log (X : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          _ = (X : ℝ) := Real.exp_log hX_pos
      have hXk_ge : Real.exp ((1 - η / 2) * Real.log (X : ℝ)) ≤ (Xk : ℝ) := by
        have hexp2 : (2 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
        have he1 : (1 : ℝ) ≤ Real.exp ((1 - η / 2) * Real.log (X : ℝ)) := Real.one_le_exp (by positivity)
        have hmul : Real.exp ((1 - η / 2) * Real.log (X : ℝ) + 2) =
            Real.exp ((1 - η / 2) * Real.log (X : ℝ)) * Real.exp 2 := Real.exp_add _ _
        nlinarith
      have hXk_ge2 : 2 ≤ Xk := by
        have hhalf : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ (1 - η / 2) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlogX_pos)
        have h1 : (2 : ℝ) ≤ Real.exp ((1 - η / 2) * Real.log (X : ℝ)) := by
          have := Real.add_one_le_exp ((1 - η / 2) * Real.log (X : ℝ)); linarith
        have h2 : (2 : ℝ) ≤ (Xk : ℝ) := by linarith
        exact_mod_cast h2
      have hXk_pos : (0 : ℝ) < (Xk : ℝ) := by exact_mod_cast (show 0 < Xk by omega)
      have hlogXk_ge : (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log (Xk : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos _) hXk_ge; rwa [Real.log_exp] at h
      have hm_le_c' : m ≤ ⌊c' * Real.log (Xk : ℝ)⌋₊ := by
        apply Nat.le_floor
        have hmR : (m : ℝ) ≤ c * Real.log (X : ℝ) :=
          le_trans (Nat.cast_le.mpr hm) (Nat.floor_le (by positivity))
        have hc_le : c ≤ (1 - η) * c' := by
          have := mul_le_mul_of_nonneg_right hη_le1 (le_of_lt hc'_pos)
          have : (1 - c / c') * c' = c' - c := by field_simp [ne_of_gt hc'_pos]
          linarith
        have h1 : c * Real.log (X : ℝ) ≤ c' * ((1 - η / 2) * Real.log (X : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hc_le (le_of_lt hlogX_pos)
          have h2 : 0 ≤ (η / 2) * c' * Real.log (X : ℝ) := by positivity
          linarith
        have h2 := mul_le_mul_of_nonneg_left hlogXk_ge (le_of_lt hc'_pos)
        linarith
      -- Compare `(X : ℝ) ^ (ε / 3) ≤ (Xk : ℝ) ^ ((3/4 * ε) / 2)` (since `1 - η/2 ≥ 17/18 > 8/9`!).
      have hpow_cmp : (X : ℝ) ^ (ε / 3) ≤ (Xk : ℝ) ^ ((1 - c' * Real.log (4 / 3 : ℝ)) / 2) := by
        rw [hε'_eq, Real.rpow_def_of_pos hX_pos, Real.rpow_def_of_pos hXk_pos]
        apply Real.exp_le_exp.mpr
        have h1 : (3 / 8 : ℝ) * (1 - η / 2) ≥ 1 / 3 := by linarith
        have h2 := mul_le_mul_of_nonneg_left hlogXk_ge (show 0 ≤ (3 / 4 : ℝ) * ε / 2 by positivity)
        have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (le_of_lt hε_pos) (le_of_lt hlogX_pos))
        linarith
      have hmono :
          probDyadicOddMod3 Xk 0 0 (fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < (X : ℝ) ^ (ε / 3)) ≤
            probDyadicOddMod3 Xk 0 0 (fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < (Xk : ℝ) ^ ((1 - c' * Real.log (4 / 3 : ℝ)) / 2)) :=
        probDyadicOddMod3_mono Xk 0 0 (fun N _ ⟨j, hjm, hlt⟩ => ⟨j, hjm, lt_of_lt_of_le hlt hpow_cmp⟩)
      have hres := hdy hXk_ge2 hm_le_c' (Nat.zero_le _) 0
      have hrpow : (Real.log (Xk : ℝ)) ^ (-(A : ℝ)) ≤
          ((1 - η / 2) * Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlogXk_ge (by linarith [Nat.cast_nonneg (α := ℝ) A])
      rw [Real.mul_rpow (le_of_lt h1η2_pos) (le_of_lt hlogX_pos)] at hrpow
      have := mul_le_mul_of_nonneg_left hrpow (le_of_lt hK_dy_pos)
      linarith
    have hcore_le : ((oddIcc (X / 2 ^ K_sh)).card : ℝ) / ((oddIcc X).card : ℝ) ≤
        4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [oddIcc_card_eq, oddIcc_card_eq]
      have h2K_ge : (Real.log (X : ℝ)) ^ (A : ℝ) ≤ ((2 ^ K_sh : ℕ) : ℝ) := by
        have hcast : ((2 ^ K_sh : ℕ) : ℝ) = Real.exp ((K_sh : ℝ) * Real.log 2) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [hcast, Real.rpow_def_of_pos hlogX_pos]
        exact Real.exp_le_exp.mpr (by linarith)
      have hX_ge_4_2K : 4 * ((2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) := by
        have h2K_le : ((2 ^ K_sh : ℕ) : ℝ) ≤ Real.exp ((η / 2) * Real.log (X : ℝ) - 2) := by
          have hcast : ((2 ^ K_sh : ℕ) : ℝ) = Real.exp ((K_sh : ℝ) * Real.log 2) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
          rw [hcast]; exact Real.exp_le_exp.mpr (by linarith)
        have h1 : 4 * Real.exp ((η / 2) * Real.log (X : ℝ) - 2) ≤ Real.exp (Real.log (X : ℝ)) := by
          have h4 : (4 : ℝ) ≤ Real.exp 200 := by have := Real.add_one_le_exp (200 : ℝ); linarith
          have hhalf : (η / 2) * Real.log (X : ℝ) ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlogX_pos)
          calc
            4 * Real.exp ((η / 2) * Real.log (X : ℝ) - 2)
                ≤ Real.exp 200 * Real.exp ((η / 2) * Real.log (X : ℝ) - 2) :=
                  mul_le_mul_of_nonneg_right h4 (le_of_lt (Real.exp_pos _))
            _ = Real.exp (200 + ((η / 2) * Real.log (X : ℝ) - 2)) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (Real.log (X : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_log hX_pos] at h1; linarith
      have hnum_le : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
        have hdiv : ((X / 2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          have : X / 2 ^ K_sh * 2 ^ K_sh ≤ X := Nat.div_mul_le_self X (2 ^ K_sh)
          exact_mod_cast this
        have h2 : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ (((X / 2 ^ K_sh : ℕ) : ℝ) + 1) / 2 := by
          have : 2 * ((X / 2 ^ K_sh + 1) / 2) ≤ X / 2 ^ K_sh + 1 := by omega
          have hR : 2 * (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ K_sh : ℕ) : ℝ) + 1 := by exact_mod_cast this
          linarith
        have hge2 : (1 : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      have hden_ge : (X : ℝ) / 4 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
        have : X ≤ 2 * ((X + 1) / 2) := by omega
        have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hden_pos : (0 : ℝ) < (((X + 1) / 2 : ℕ) : ℝ) := by linarith
      rw [div_le_iff₀ hden_pos]
      have hinv : 1 / ((2 ^ K_sh : ℕ) : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hlogX_pos), one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlogX_pos _) h2K_ge
      calc
        (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := hnum_le
        _ = (X : ℝ) * (1 / ((2 ^ K_sh : ℕ) : ℝ)) := by ring
        _ ≤ (X : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_left hinv (le_of_lt hX_pos)
        _ = 4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) * ((X : ℝ) / 4) := by ring
        _ ≤ 4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) * (((X + 1) / 2 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)
    have hlift := probOddIcc_sub_le_of_dyadic hX1
      (fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < (X : ℝ) ^ (ε / 3))
      le_rfl (by norm_num) (by positivity) hshells
    rw [sub_zero, abs_of_nonneg (probOddIcc_nonneg _ _)] at hlift
    have hK_le : (K_dy * (1 - η / 2) ^ (-(A : ℝ)) + 4) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤
        K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  · have hlt : Real.log (X : ℝ) < L_sh := not_le.mp hlarge
    have hp1 := probOddIcc_le_one X (fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < (X : ℝ) ^ (ε / 3))
    have hone_le : (1 : ℝ) ≤ L_sh ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow : (Real.log (X : ℝ)) ^ (A : ℝ) ≤ L_sh ^ (A : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rw [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hK_le : L_sh ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith

/-- Log-orbit linearization lifted to ALL odd `N ∈ [1, X]` (`probOddIcc_log_orbit_approx`). -/
theorem probOddIcc_log_orbit_approx (A : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        probOddIcc X
            (fun N => ∃ j ≤ m,
              (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) <
                Real.log (syracuseIter j N : ℝ) -
                  (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set ε : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hε_pos : 0 < ε := by
    dsimp only [ε]; have := (lt_div_iff₀ log_four_thirds_pos_tv).mp hclt; linarith
  obtain ⟨K_min, hK_min_pos, hmin⟩ := probOddIcc_min_orbit_ge A hA hc0 hclt
  -- We need `c * log X / 3 ≤ X ^ (ε / 12)`, i.e. `2 * c / 3 ≤ (ε/12)^2 * log X`, i.e. `96 * c / ε^2 ≤ log X`.
  set L_lin : ℝ := max 4 (96 * c / ε ^ 2)
  have hL_lin_pos : 0 < L_lin := by have : 4 ≤ L_lin := le_max_left _ _; linarith
  set K : ℝ := max (L_lin ^ (A : ℝ)) K_min
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_lin_pos _) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {X m} hX2 hm => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_lin ≤ Real.log (X : ℝ)
  · have hL96 : 96 * c / ε ^ 2 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlarge
    have hbound_c : c * Real.log (X : ℝ) / 3 ≤ (X : ℝ) ^ (ε / 12) := by
      have hsq : ((ε / 12) * Real.log (X : ℝ)) ^ 2 / 2 ≤ (X : ℝ) ^ (ε / 12) := by
        rw [Real.rpow_def_of_pos hX_pos, mul_comm (Real.log (X : ℝ))]
        have h2 := Real.sum_le_exp_of_nonneg (show 0 ≤ (ε / 12) * Real.log (X : ℝ) by positivity) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h2
        have ht_nn : 0 ≤ (ε / 12) * Real.log (X : ℝ) := by positivity
        linarith
      have h1 : 96 * c ≤ Real.log (X : ℝ) * ε ^ 2 := (div_le_iff₀ (by positivity)).mp hL96
      have h2 : c / 3 ≤ (ε / 12) ^ 2 * Real.log (X : ℝ) / 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hlogX_pos)
      have h4 : (ε / 12) ^ 2 * Real.log (X : ℝ) / 2 * Real.log (X : ℝ) = ((ε / 12) * Real.log (X : ℝ)) ^ 2 / 2 := by ring
      linarith
    have hmono :
        probOddIcc X
            (fun N => ∃ j ≤ m, (X : ℝ) ^ (-(ε / 4)) <
              Real.log (syracuseIter j N : ℝ) -
                (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
          probOddIcc X (fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < (X : ℝ) ^ (ε / 3)) := by
      apply probOddIcc_mono; intro N hNd ⟨j, hjm, hgt⟩
      by_contra hall
      push Not at hall
      have hodd : Odd N := (Finset.mem_filter.mp hNd).2
      have happrox := log_syracuseIter_approx (k := j) hodd (Real.rpow_pos_of_pos hX_pos (ε / 3))
        (fun i hi => hall i (by omega))
      have hj_le : (j : ℝ) ≤ c * Real.log (X : ℝ) :=
        le_trans (Nat.cast_le.mpr (le_trans hjm hm)) (Nat.floor_le (by positivity))
      have hdiv_le : (j : ℝ) / (3 * (X : ℝ) ^ (ε / 3)) ≤ (X : ℝ) ^ (-(ε / 4)) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : (j : ℝ) / 3 ≤ (X : ℝ) ^ (ε / 12) := by linarith
        have h2 : (X : ℝ) ^ (-(ε / 4)) * (3 * (X : ℝ) ^ (ε / 3)) = 3 * (X : ℝ) ^ (ε / 12) := by
          calc
            (X : ℝ) ^ (-(ε / 4)) * (3 * (X : ℝ) ^ (ε / 3))
                = 3 * ((X : ℝ) ^ (-(ε / 4)) * (X : ℝ) ^ (ε / 3)) := by ring
            _ = 3 * (X : ℝ) ^ (-(ε / 4) + ε / 3) := by rw [← Real.rpow_add hX_pos]
            _ = 3 * (X : ℝ) ^ (ε / 12) := by congr 2; ring
        linarith
      linarith [happrox.2]
    exact le_trans hmono (le_trans (hmin hX2 hm)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · have hlt : Real.log (X : ℝ) < L_lin := not_le.mp hlarge
    have hp1 := probOddIcc_le_one X
      (fun N => ∃ j ≤ m, (X : ℝ) ^ (-(ε / 4)) <
        Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))
    have hone_le : (1 : ℝ) ≤ L_lin ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow : (Real.log (X : ℝ)) ^ (A : ℝ) ≤ L_lin ^ (A : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rw [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hK_le : L_lin ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith

/-! ### 4C. Arithmetic-Progression Dominance and `2^u 3^v`-AP Post-`u` TV Coupling (Report S Fix 3) -/

/-- Integers in `[1, X]` lying in the residue class `b (mod a)`. -/
def apIcc (X a b : ℕ) : Finset ℕ := (Finset.Icc 1 X).filter (fun N => N % a = b % a)

/-- Empirical uniform probability on the residue class `b (mod a)` in `[1, X]`. -/
noncomputable def probApIcc (X a b : ℕ) (P : ℕ → Prop) : ℝ :=
  (((apIcc X a b).filter P).card : ℝ) / ((apIcc X a b).card : ℝ)

/-- Dyadic interval `(X / 2, X]` intersected with `b (mod a)`. -/
def dyadicAP (X a b : ℕ) : Finset ℕ := (Finset.Ioc (X / 2) X).filter (fun N => N % a = b % a)

/-- Empirical uniform probability on `dyadicAP X a b`. -/
noncomputable def probDyadicAP (X a b : ℕ) (P : ℕ → Prop) : ℝ :=
  (((dyadicAP X a b).filter P).card : ℝ) / ((dyadicAP X a b).card : ℝ)

theorem probApIcc_nonneg (X a b : ℕ) (P : ℕ → Prop) : 0 ≤ probApIcc X a b P :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem probApIcc_le_one (X a b : ℕ) (P : ℕ → Prop) : probApIcc X a b P ≤ 1 := by
  unfold probApIcc
  by_cases h0 : (apIcc X a b).card = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact_mod_cast Finset.card_filter_le (apIcc X a b) P

theorem probApIcc_mono (X a b : ℕ) {P Q : ℕ → Prop} (h : ∀ N ∈ apIcc X a b, P N → Q N) :
    probApIcc X a b P ≤ probApIcc X a b Q := by
  unfold probApIcc
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun N hN => by
    rcases Finset.mem_filter.mp hN with ⟨hNd, hP⟩
    exact Finset.mem_filter.mpr ⟨hNd, h N hNd hP⟩)

theorem probDyadicAP_nonneg (X a b : ℕ) (P : ℕ → Prop) : 0 ≤ probDyadicAP X a b P :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem probDyadicAP_le_one (X a b : ℕ) (P : ℕ → Prop) : probDyadicAP X a b P ≤ 1 := by
  unfold probDyadicAP
  by_cases h0 : (dyadicAP X a b).card = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact_mod_cast Finset.card_filter_le (dyadicAP X a b) P

/-- Exact cardinality count of a residue class `b (mod a)` in any half-open interval `(L, R]`:
within `±1` of `(R - L) / a`. -/
theorem card_Ioc_mod_bounds {a : ℕ} (ha : 1 ≤ a) (L R b : ℕ) (hLR : L ≤ R) :
    ((R - L : ℕ) : ℝ) / (a : ℝ) - 1 ≤ (((Finset.Ioc L R).filter (fun N => N % a = b % a)).card : ℝ) ∧
      (((Finset.Ioc L R).filter (fun N => N % a = b % a)).card : ℝ) ≤ ((R - L : ℕ) : ℝ) / (a : ℝ) + 1 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  -- Helper: any block of `a` consecutive integers contains exactly `1` element `≡ b (mod a)`.
  have hblock : ∀ M : ℕ, ((Finset.Ioc M (M + a)).filter (fun N => N % a = b % a)).card = 1 := by
    intro M
    let r : ℕ := (b + a - (M + 1) % a) % a
    have hr_lt : r < a := Nat.mod_lt _ ha
    have hmem_eq : (Finset.Ioc M (M + a)).filter (fun N => N % a = b % a) = {M + 1 + r} := by
      ext N; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, hmod⟩
        set k := N - (M + 1)
        have hk_lt : k < a := by omega
        have hN_eq : N = M + 1 + k := by omega
        have hk_mod : ((M + 1) % a + k) % a = b % a := by
          rw [Nat.mod_add_mod, ← hN_eq, hmod]
        have hrem_lt : (M + 1) % a < a := Nat.mod_lt _ ha
        have hr_eq : r = (b % a + a - (M + 1) % a) % a := by
          dsimp only [r]
          have h1' : b + a - (M + 1) % a = b + (a - (M + 1) % a) := by omega
          have h2' : b % a + a - (M + 1) % a = b % a + (a - (M + 1) % a) := by omega
          rw [h1', h2', Nat.mod_add_mod]
        have hk_eq_r : k = r := by
          rw [hr_eq, ← hk_mod]
          have hsub : ((M + 1) % a + k) % a + a - (M + 1) % a =
              if (M + 1) % a + k < a then a + k else k := by
            split_ifs with hlt
            · rw [Nat.mod_eq_of_lt hlt]; omega
            · have hle2 : (M + 1) % a + k < 2 * a := by omega
              have hmod2 : ((M + 1) % a + k) % a = (M + 1) % a + k - a := by
                have := Nat.mod_eq_sub_mod (show a ≤ (M + 1) % a + k by omega)
                rw [this, Nat.mod_eq_of_lt (by omega)]
              rw [hmod2]; omega
          rw [hsub]
          split_ifs
          · rw [Nat.add_mod_left, Nat.mod_eq_of_lt hk_lt]
          · exact (Nat.mod_eq_of_lt hk_lt).symm
        omega
      · rintro rfl
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hrem_lt : (M + 1) % a < a := Nat.mod_lt _ ha
        have hsum : (M + 1 + r) % a = ((M + 1) % a + (b + a - (M + 1) % a)) % a := by
          dsimp only [r]
          rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
        rw [hsum]
        have hadd : (M + 1) % a + (b + a - (M + 1) % a) = b + a := by omega
        rw [hadd, Nat.add_mod_right]
    rw [hmem_eq, Finset.card_singleton]
  -- Strong induction on `d = R - L`.
  suffices hall : ∀ d L R : ℕ, L ≤ R → R - L = d →
      (d : ℝ) / (a : ℝ) - 1 ≤ (((Finset.Ioc L R).filter (fun N => N % a = b % a)).card : ℝ) ∧
        (((Finset.Ioc L R).filter (fun N => N % a = b % a)).card : ℝ) ≤ (d : ℝ) / (a : ℝ) + 1 by
    exact hall (R - L) L R hLR rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
      intro L R hLR hd
      by_cases hlt : d < a
      · have hd_div : (d : ℝ) / (a : ℝ) ≤ 1 := by
          rw [div_le_one ha_pos]; exact_mod_cast (le_of_lt hlt)
        have hcard_le1 : ((Finset.Ioc L R).filter (fun N => N % a = b % a)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx y hy
          rcases Finset.mem_filter.mp hx with ⟨hxI, hxM⟩
          rcases Finset.mem_filter.mp hy with ⟨hyI, hyM⟩
          rcases Finset.mem_Ioc.mp hxI with ⟨hx1, hx2⟩
          rcases Finset.mem_Ioc.mp hyI with ⟨hy1, hy2⟩
          have hdiff : x % a = y % a := hxM.trans hyM.symm
          have hxy : x ≤ y ∨ y ≤ x := le_total x y
          rcases hxy with hle | hle
          · have hlt_a : y - x < a := by omega
            have hdvd : a ∣ (y - x) := (Nat.modEq_iff_dvd' hle).mp hdiff
            rcases hdvd with ⟨q, hq⟩
            have hq0 : q = 0 := by nlinarith
            subst hq0; omega
          · have hlt_a : x - y < a := by omega
            have hdvd : a ∣ (x - y) := (Nat.modEq_iff_dvd' hle).mp hdiff.symm
            rcases hdvd with ⟨q, hq⟩
            have hq0 : q = 0 := by nlinarith
            subst hq0; omega
        have hcardR : (((Finset.Ioc L R).filter (fun N => N % a = b % a)).card : ℝ) ≤ 1 := by exact_mod_cast hcard_le1
        have hcard0 : (0 : ℝ) ≤ (((Finset.Ioc L R).filter (fun N => N % a = b % a)).card : ℝ) := Nat.cast_nonneg _
        have hdiv0 : 0 ≤ (d : ℝ) / (a : ℝ) := by positivity
        exact ⟨by linarith, by linarith⟩
      · have hge : a ≤ d := not_lt.mp hlt
        set R' := R - a
        have hLR' : L ≤ R' := by omega
        have hR'a : R' + a = R := by omega
        have hsplit : Finset.Ioc L R = Finset.Ioc L R' ∪ Finset.Ioc R' (R' + a) := by
          ext N; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Ioc L R') (Finset.Ioc R' (R' + a)) := by
          rw [Finset.disjoint_left]; intro N h1 h2
          simp only [Finset.mem_Ioc] at h1 h2; omega
        have hcard_add : ((Finset.Ioc L R).filter (fun N => N % a = b % a)).card =
            ((Finset.Ioc L R').filter (fun N => N % a = b % a)).card + 1 := by
          rw [hsplit, Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), hblock R']
        have hih := ih (d - a) (by omega) L R' hLR' (by omega)
        have hd_sub : ((d - a : ℕ) : ℝ) / (a : ℝ) + 1 = (d : ℝ) / (a : ℝ) := by
          rw [Nat.cast_sub hge]; field_simp [ne_of_gt ha_pos]; ring
        rw [hcard_add, Nat.cast_add, Nat.cast_one]
        exact ⟨by linarith, by linarith⟩

theorem card_apIcc_bounds {a : ℕ} (ha : 1 ≤ a) (X b : ℕ) :
    (X : ℝ) / (a : ℝ) - 1 ≤ ((apIcc X a b).card : ℝ) ∧
      ((apIcc X a b).card : ℝ) ≤ (X : ℝ) / (a : ℝ) + 1 := by
  have heq : apIcc X a b = (Finset.Ioc 0 X).filter (fun N => N % a = b % a) := by
    unfold apIcc
    ext N; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [heq]
  simpa using card_Ioc_mod_bounds ha 0 X b (Nat.zero_le X)

theorem card_dyadicAP_bounds {a : ℕ} (ha : 1 ≤ a) (X b : ℕ) :
    (X : ℝ) / (2 * (a : ℝ)) - 1 ≤ ((dyadicAP X a b).card : ℝ) ∧
      ((dyadicAP X a b).card : ℝ) ≤ (X : ℝ) / (2 * (a : ℝ)) + 2 := by
  have h := card_Ioc_mod_bounds ha (X / 2) X b (Nat.div_le_self X 2)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hlo : (X : ℝ) / 2 ≤ ((X - X / 2 : ℕ) : ℝ) := by
    have : X ≤ 2 * (X - X / 2) := by omega
    have hR : (X : ℝ) ≤ 2 * ((X - X / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hhi : ((X - X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 + 1 := by
    have : 2 * (X - X / 2) ≤ X + 1 := by omega
    have hR : 2 * ((X - X / 2 : ℕ) : ℝ) ≤ (X : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hd_lo : (X : ℝ) / (2 * (a : ℝ)) ≤ ((X - X / 2 : ℕ) : ℝ) / (a : ℝ) := by
    rw [show (X : ℝ) / (2 * (a : ℝ)) = ((X : ℝ) / 2) / (a : ℝ) by ring]
    exact div_le_div_of_nonneg_right hlo (le_of_lt ha_pos)
  have hd_hi : ((X - X / 2 : ℕ) : ℝ) / (a : ℝ) ≤ (X : ℝ) / (2 * (a : ℝ)) + 1 := by
    have h1 : ((X - X / 2 : ℕ) : ℝ) / (a : ℝ) ≤ ((X : ℝ) / 2 + 1) / (a : ℝ) :=
      div_le_div_of_nonneg_right hhi (le_of_lt ha_pos)
    have h2 : 1 / (a : ℝ) ≤ 1 := by rw [div_le_one ha_pos]; exact_mod_cast ha
    have h3 : ((X : ℝ) / 2 + 1) / (a : ℝ) = (X : ℝ) / (2 * (a : ℝ)) + 1 / (a : ℝ) := by ring
    linarith
  unfold dyadicAP
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Odd-AP Dominance Lemma (`probApIcc_le_of_probOddIcc`)**:
For EVERY even modulus `a` (`1 ≤ a`, `2 ∣ a`) and odd residue `b` (`Odd b`), whenever `4 * a ≤ X`,
`probApIcc X a b P ≤ 2 * a * probOddIcc X P` for EVERY predicate `P : ℕ → Prop`! -/
theorem probApIcc_le_of_probOddIcc {a b X : ℕ} (ha : 1 ≤ a) (h2a : 2 ∣ a) (hb : Odd b)
    (hX : 4 * a ≤ X) (P : ℕ → Prop) :
    probApIcc X a b P ≤ (2 * (a : ℝ)) * probOddIcc X P := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hsub : apIcc X a b ⊆ oddIcc X := by
    intro N hN
    rcases Finset.mem_filter.mp hN with ⟨hIcc, hmod⟩
    refine Finset.mem_filter.mpr ⟨hIcc, ?_⟩
    rcases h2a with ⟨k, rfl⟩
    have h2mod : N % 2 = b % 2 := by
      calc
        N % 2 = (N % (2 * k)) % 2 := (Nat.mod_mul_right_mod N 2 k).symm
        _ = (b % (2 * k)) % 2 := by rw [hmod]
        _ = b % 2 := Nat.mod_mul_right_mod b 2 k
    exact Nat.odd_iff.mpr (by rw [h2mod]; exact Nat.odd_iff.mp hb)
  have hnum_le : (((apIcc X a b).filter P).card : ℝ) ≤ (((oddIcc X).filter P).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter P hsub)
  have hcard_ap : (X : ℝ) / (2 * (a : ℝ)) ≤ ((apIcc X a b).card : ℝ) := by
    have h := (card_apIcc_bounds ha X b).1
    have h4a : 4 * (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have h1 : (1 : ℝ) ≤ (X : ℝ) / (2 * (a : ℝ)) := by
      rw [one_le_div (by positivity)]; linarith
    have h2 : (X : ℝ) / (a : ℝ) = 2 * ((X : ℝ) / (2 * (a : ℝ))) := by ring
    linarith
  have hcard_odd : ((oddIcc X).card : ℝ) ≤ (X : ℝ) := by
    rw [oddIcc_card_eq]
    have : (X + 1) / 2 ≤ X := by omega
    exact_mod_cast this
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hap_pos : (0 : ℝ) < ((apIcc X a b).card : ℝ) := lt_of_lt_of_le (by positivity) hcard_ap
  have hodd_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
    rw [oddIcc_card_eq]; exact_mod_cast (show 0 < (X + 1) / 2 by omega)
  unfold probApIcc probOddIcc
  calc
    (((apIcc X a b).filter P).card : ℝ) / ((apIcc X a b).card : ℝ)
        ≤ (((oddIcc X).filter P).card : ℝ) / ((X : ℝ) / (2 * (a : ℝ))) :=
          div_le_div₀ (Nat.cast_nonneg _) hnum_le (by positivity) hcard_ap
    _ = (2 * (a : ℝ)) * ((((oddIcc X).filter P).card : ℝ) / (X : ℝ)) := by
          field_simp [ne_of_gt ha_pos, ne_of_gt hX_pos]
    _ ≤ (2 * (a : ℝ)) * ((((oddIcc X).filter P).card : ℝ) / ((oddIcc X).card : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hodd_pos hcard_odd) (by positivity)

/-- Minimum orbit lower bound on EVERY odd arithmetic progression `a k + b` (`2 ∣ a`, `Odd b`). -/
theorem probApIcc_min_orbit_ge (A : ℕ) (hA : 1 ≤ A) {a b : ℕ} (ha : 1 ≤ a) (h2a : 2 ∣ a) (hb : Odd b)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        probApIcc X a b
            (fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < (X : ℝ) ^ ((1 - c * Real.log (4 / 3 : ℝ)) / 3)) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  obtain ⟨K_odd, hK_odd_pos, hodd⟩ := probOddIcc_min_orbit_ge A hA hc0 hclt
  set L_ap : ℝ := max 4 (Real.log ((4 * a : ℕ) : ℝ) + 1)
  have hL_ap_pos : 0 < L_ap := by have : 4 ≤ L_ap := le_max_left _ _; linarith
  set K : ℝ := max (L_ap ^ (A : ℝ)) (2 * (a : ℝ) * K_odd)
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_ap_pos _) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {X m} hX2 hm => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_ap ≤ Real.log (X : ℝ)
  · have hX_ge : 4 * a ≤ X := by
      have hlog : Real.log ((4 * a : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
        have := le_trans (le_max_right _ _) hlarge; linarith
      have hR := (Real.log_le_log_iff (by positivity) (by exact_mod_cast (show 0 < X by omega))).mp hlog
      exact_mod_cast hR
    have hdom := probApIcc_le_of_probOddIcc ha h2a hb hX_ge
      (fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < (X : ℝ) ^ ((1 - c * Real.log (4 / 3 : ℝ)) / 3))
    have h1 := mul_le_mul_of_nonneg_left (hodd hX2 hm) (show (0 : ℝ) ≤ 2 * (a : ℝ) by positivity)
    have h2 : 2 * (a : ℝ) * (K_odd * (Real.log (X : ℝ)) ^ (-(A : ℝ))) ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  · have hlt : Real.log (X : ℝ) < L_ap := not_le.mp hlarge
    have hp1 := probApIcc_le_one X a b
      (fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < (X : ℝ) ^ ((1 - c * Real.log (4 / 3 : ℝ)) / 3))
    have hone_le : (1 : ℝ) ≤ L_ap ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow := Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rw [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hK_le := mul_le_mul_of_nonneg_right (le_max_left (L_ap ^ (A : ℝ)) (2 * (a : ℝ) * K_odd))
      (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
    linarith

/-- Log-orbit linearization on EVERY odd arithmetic progression `a k + b` (`2 ∣ a`, `Odd b`). -/
theorem probApIcc_log_orbit_approx (A : ℕ) (hA : 1 ≤ A) {a b : ℕ} (ha : 1 ≤ a) (h2a : 2 ∣ a) (hb : Odd b)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        probApIcc X a b
            (fun N => ∃ j ≤ m,
              (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) <
                Real.log (syracuseIter j N : ℝ) -
                  (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  obtain ⟨K_odd, hK_odd_pos, hodd⟩ := probOddIcc_log_orbit_approx A hA hc0 hclt
  set L_ap : ℝ := max 4 (Real.log ((4 * a : ℕ) : ℝ) + 1)
  have hL_ap_pos : 0 < L_ap := by have : 4 ≤ L_ap := le_max_left _ _; linarith
  set K : ℝ := max (L_ap ^ (A : ℝ)) (2 * (a : ℝ) * K_odd)
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_ap_pos _) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {X m} hX2 hm => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_ap ≤ Real.log (X : ℝ)
  · have hX_ge : 4 * a ≤ X := by
      have hlog : Real.log ((4 * a : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
        have := le_trans (le_max_right _ _) hlarge; linarith
      have hR := (Real.log_le_log_iff (by positivity) (by exact_mod_cast (show 0 < X by omega))).mp hlog
      exact_mod_cast hR
    have hdom := probApIcc_le_of_probOddIcc ha h2a hb hX_ge
      (fun N => ∃ j ≤ m, (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) <
        Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))
    have h1 := mul_le_mul_of_nonneg_left (hodd hX2 hm) (show (0 : ℝ) ≤ 2 * (a : ℝ) by positivity)
    have h2 : 2 * (a : ℝ) * (K_odd * (Real.log (X : ℝ)) ^ (-(A : ℝ))) ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  · have hlt : Real.log (X : ℝ) < L_ap := not_le.mp hlarge
    have hp1 := probApIcc_le_one X a b
      (fun N => ∃ j ≤ m, (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) <
        Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))
    have hone_le : (1 : ℝ) ≤ L_ap ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow := Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rw [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hK_le := mul_le_mul_of_nonneg_right (le_max_left (L_ap ^ (A : ℝ)) (2 * (a : ℝ) * K_odd))
      (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
    linarith

/-- Initial `u`-step valuation sum tail on ANY odd AP `a k + b`:
`(syracuseVals u N).sum ≤ C_{u, A} * log(log X)` outside probability `O((log X)^(-A))`. -/
theorem probApIcc_syrVals_u_tail (A u : ℕ) (hA : 1 ≤ A) {a b : ℕ} (ha : 1 ≤ a) (h2a : 2 ∣ a) (hb : Odd b) :
    ∃ (C_u K : ℝ), 0 < C_u ∧ 0 < K ∧
      ∀ {X : ℕ}, 3 ≤ X →
        probApIcc X a b (fun N => C_u * Real.log (Real.log (X : ℝ)) < ((syracuseVals u N).sum : ℝ)) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  obtain ⟨K_odd, hK_odd_pos, hodd⟩ := tv_fixed_horizon_odd_Icc A hA (c := 1) (by norm_num) (by
    rw [lt_div_iff₀ log_four_thirds_pos_tv]; linarith [log_four_thirds_bounds_tv.2])
  set C_u : ℝ := ((A : ℝ) + 1) / Real.log (4 / 3 : ℝ)
  have hC_u_pos : 0 < C_u := div_pos (by positivity) log_four_thirds_pos_tv
  set L_u : ℝ := max 4 (max ((u : ℝ) + 1) (Real.log ((4 * a : ℕ) : ℝ) + 1))
  have hL_u_pos : 0 < L_u := by have : 4 ≤ L_u := le_max_left _ _; linarith
  set K : ℝ := max (L_u ^ (A : ℝ)) (2 * (a : ℝ) * (K_odd + ((2 ^ u : ℕ) : ℝ)))
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_u_pos _) (le_max_left _ _)
  refine ⟨C_u, K, hC_u_pos, hK_pos, fun {X} hX3 => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_u ≤ Real.log (X : ℝ)
  · have hL4 : 4 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlarge
    have hLu : (u : ℝ) + 1 ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
    have hX_ge : 4 * a ≤ X := by
      have hlog : Real.log ((4 * a : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
        have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlarge; linarith
      have hR := (Real.log_le_log_iff (by positivity) (by exact_mod_cast (show 0 < X by omega))).mp hlog
      exact_mod_cast hR
    have hu_fl : u ≤ ⌊(1 : ℝ) * Real.log (X : ℝ)⌋₊ := Nat.le_floor (by linarith)
    set L_cut : ℕ := ⌊C_u * Real.log (Real.log (X : ℝ))⌋₊ + 1
    have hLcut_ge : C_u * Real.log (Real.log (X : ℝ)) ≤ (L_cut : ℝ) := by
      have := Nat.lt_floor_add_one (C_u * Real.log (Real.log (X : ℝ)))
      dsimp only [L_cut]; push_cast; linarith
    have hmono_odd :
        probOddIcc X (fun N => C_u * Real.log (Real.log (X : ℝ)) < ((syracuseVals u N).sum : ℝ)) ≤
          probOddIcc X (fun N => L_cut ≤ (syracuseVals u N).sum) := by
      apply probOddIcc_mono; intro N _ hgt
      have hfl : ⌊C_u * Real.log (Real.log (X : ℝ))⌋₊ < (syracuseVals u N).sum := by
        have hle := Nat.floor_le (show 0 ≤ C_u * Real.log (Real.log (X : ℝ)) by
          have : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg (by linarith); positivity)
        have hlt : (⌊C_u * Real.log (Real.log (X : ℝ))⌋₊ : ℝ) < ((syracuseVals u N).sum : ℝ) := by linarith
        exact_mod_cast hlt
      dsimp only [L_cut]; omega
    have htv := hodd hX2 hu_fl (fun S => L_cut ≤ S)
    have htail : syrSumLaw u (fun S => L_cut ≤ S) ≤ (2 : ℝ) ^ u * (3 / 4 : ℝ) ^ L_cut := by
      by_cases hu0 : u = 0
      · subst hu0
        rw [syrSumLaw_zero]
        have hLpos : 0 < L_cut := Nat.succ_pos _
        have hnot : ¬ (L_cut ≤ 0) := by omega
        simp only [hnot, ↓reduceIte]; positivity
      · have h1 := syrSumLaw_tail_four_thirds (Nat.pos_of_ne_zero hu0) (L_cut - 1)
        have hsub : L_cut - 1 + 1 = L_cut := by dsimp only [L_cut]; omega
        rw [hsub] at h1
        have heq : syrSumLaw u (fun S => L_cut ≤ S) = syrSumLaw u (fun S => L_cut - 1 < S) :=
          syrSumLaw_congr u (fun S => by dsimp only [L_cut]; omega)
        rwa [heq]
    have h34_le : (3 / 4 : ℝ) ^ L_cut ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hlog34 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
        rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
      have hpow_exp : (3 / 4 : ℝ) ^ L_cut = Real.exp (-((L_cut : ℝ) * Real.log (4 / 3 : ℝ))) := by
        rw [← Real.exp_log (show (0 : ℝ) < (3 / 4 : ℝ) ^ L_cut by positivity), Real.log_pow, hlog34]; ring_nf
      rw [hpow_exp, Real.rpow_def_of_pos hlogX_pos]
      apply Real.exp_le_exp.mpr
      have h1 : ((A : ℝ) + 1) * Real.log (Real.log (X : ℝ)) ≤ (L_cut : ℝ) * Real.log (4 / 3 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hLcut_ge (le_of_lt log_four_thirds_pos_tv)
        have hsimp : C_u * Real.log (Real.log (X : ℝ)) * Real.log (4 / 3 : ℝ) =
            ((A : ℝ) + 1) * Real.log (Real.log (X : ℝ)) := by
          dsimp only [C_u]; field_simp [ne_of_gt log_four_thirds_pos_tv]
        linarith
      have hll : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg (by linarith)
      linarith
    have h2u_tail : ((2 ^ u : ℕ) : ℝ) * (3 / 4 : ℝ) ^ L_cut ≤ ((2 ^ u : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_left h34_le (by positivity)
    have hodd_le : probOddIcc X (fun N => C_u * Real.log (Real.log (X : ℝ)) < ((syracuseVals u N).sum : ℝ)) ≤
        (K_odd + ((2 ^ u : ℕ) : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have h1 := (abs_le.mp htv).2
      have hcast : (2 : ℝ) ^ u = ((2 ^ u : ℕ) : ℝ) := by norm_cast
      rw [hcast] at htail
      linarith
    have hdom := probApIcc_le_of_probOddIcc ha h2a hb hX_ge
      (fun N => C_u * Real.log (Real.log (X : ℝ)) < ((syracuseVals u N).sum : ℝ))
    have h1 := mul_le_mul_of_nonneg_left hodd_le (show (0 : ℝ) ≤ 2 * (a : ℝ) by positivity)
    have h2 : 2 * (a : ℝ) * ((K_odd + ((2 ^ u : ℕ) : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ))) ≤
        K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  · have hlt : Real.log (X : ℝ) < L_u := not_le.mp hlarge
    have hp1 := probApIcc_le_one X a b
      (fun N => C_u * Real.log (Real.log (X : ℝ)) < ((syracuseVals u N).sum : ℝ))
    have hone_le : (1 : ℝ) ≤ L_u ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow := Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rw [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hK_le := mul_le_mul_of_nonneg_right (le_max_left (L_u ^ (A : ℝ)) (2 * (a : ℝ) * (K_odd + ((2 ^ u : ℕ) : ℝ))))
      (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
    linarith

/-- Dyadic partition of `apIcc X a b` into `apIcc (X / 2^K) a b` plus `K` disjoint dyadic AP shells. -/
private theorem apIcc_dyadic_partition (X a b K : ℕ) :
    apIcc X a b = apIcc (X / 2 ^ K) a b ∪ (Finset.range K).biUnion (fun k => dyadicAP (X / 2 ^ k) a b) ∧
      Disjoint (apIcc (X / 2 ^ K) a b) ((Finset.range K).biUnion (fun k => dyadicAP (X / 2 ^ k) a b)) ∧
      Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun k => dyadicAP (X / 2 ^ k) a b) := by
  have hdiv_step : ∀ k, (X / 2 ^ k) / 2 = X / 2 ^ (k + 1) := by
    intro k; rw [Nat.div_div_eq_div_mul, pow_succ]
  have hpart : apIcc X a b = apIcc (X / 2 ^ K) a b ∪ (Finset.range K).biUnion (fun k => dyadicAP (X / 2 ^ k) a b) := by
    induction K with
    | zero => simp [apIcc]
    | succ K ih =>
        have hbi : (Finset.range (K + 1)).biUnion (fun k => dyadicAP (X / 2 ^ k) a b) =
            (Finset.range K).biUnion (fun k => dyadicAP (X / 2 ^ k) a b) ∪ dyadicAP (X / 2 ^ K) a b := by
          rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        have hcore : apIcc (X / 2 ^ K) a b = apIcc (X / 2 ^ (K + 1)) a b ∪ dyadicAP (X / 2 ^ K) a b := by
          ext N; simp only [apIcc, dyadicAP, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          rw [← hdiv_step K]
          constructor
          · rintro ⟨⟨h1, h2⟩, hmod⟩
            by_cases hle : N ≤ (X / 2 ^ K) / 2
            · exact Or.inl ⟨⟨h1, hle⟩, hmod⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hmod⟩
          · rintro (⟨⟨h1, h2⟩, hmod⟩ | ⟨⟨h1, h2⟩, hmod⟩)
            · exact ⟨⟨h1, le_trans h2 (Nat.div_le_self _ 2)⟩, hmod⟩
            · exact ⟨⟨by omega, h2⟩, hmod⟩
        rw [ih, hbi, hcore, Finset.union_assoc, Finset.union_comm (dyadicAP (X / 2 ^ K) a b)]
  have hpair : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun k => dyadicAP (X / 2 ^ k) a b) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro N h1 h2
    simp only [dyadicAP, Finset.mem_filter, Finset.mem_Ioc] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : X / 2 ^ k₂ ≤ X / 2 ^ (k₁ + 1) :=
        Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      rw [← hdiv_step k₁] at hle; omega
    · have hle : X / 2 ^ k₁ ≤ X / 2 ^ (k₂ + 1) :=
        Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      rw [← hdiv_step k₂] at hle; omega
  have hdisj : Disjoint (apIcc (X / 2 ^ K) a b) ((Finset.range K).biUnion (fun k => dyadicAP (X / 2 ^ k) a b)) := by
    rw [Finset.disjoint_left]; intro N h1 h2
    have hN_le : N ≤ X / 2 ^ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    rcases Finset.mem_biUnion.mp h2 with ⟨k, hk, hNk⟩
    have hk_lt : k < K := Finset.mem_range.mp hk
    simp only [dyadicAP, Finset.mem_filter, Finset.mem_Ioc] at hNk
    have hle : X / 2 ^ K ≤ X / 2 ^ (k + 1) :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
    rw [← hdiv_step k] at hle; omega
  exact ⟨hpart, hdisj, hpair⟩

/-- Universal dyadic shell lifting lemma for `probApIcc`. -/
private theorem probApIcc_sub_le_of_dyadic {X a b K : ℕ} (hcard_pos : 0 < (apIcc X a b).card)
    (P : ℕ → Prop) {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hshells : ∀ k < K, |probDyadicAP (X / 2 ^ k) a b P - p| ≤ ε) :
    |probApIcc X a b P - p| ≤ ε + ((apIcc (X / 2 ^ K) a b).card : ℝ) / ((apIcc X a b).card : ℝ) := by
  obtain ⟨hpart, hdisj, hpair⟩ := apIcc_dyadic_partition X a b K
  set S_all := apIcc X a b
  set S_core := apIcc (X / 2 ^ K) a b
  set S_sh : ℕ → Finset ℕ := fun k => dyadicAP (X / 2 ^ k) a b
  have hS_pos : (0 : ℝ) < (S_all.card : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hcard_total : (S_all.card : ℝ) = (S_core.card : ℝ) + ∑ k ∈ Finset.range K, ((S_sh k).card : ℝ) := by
    have hnat : S_all.card = S_core.card + ∑ k ∈ Finset.range K, (S_sh k).card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair]
    exact_mod_cast hnat
  have hcard_P : ((S_all.filter P).card : ℝ) =
      ((S_core.filter P).card : ℝ) + ∑ k ∈ Finset.range K, (((S_sh k).filter P).card : ℝ) := by
    have hdisjP : Disjoint (S_core.filter P) (((Finset.range K).biUnion S_sh).filter P) :=
      Finset.disjoint_filter_filter hdisj
    have hpairP : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun k => (S_sh k).filter P) := by
      intro k₁ hk₁ k₂ hk₂ hne
      exact Finset.disjoint_filter_filter (hpair hk₁ hk₂ hne)
    have hpartP : S_all.filter P = S_core.filter P ∪ (Finset.range K).biUnion (fun k => (S_sh k).filter P) := by
      rw [hpart, Finset.filter_union, Finset.filter_biUnion]
    have hnat : (S_all.filter P).card = (S_core.filter P).card + ∑ k ∈ Finset.range K, ((S_sh k).filter P).card := by
      rw [hpartP, Finset.card_union_of_disjoint (by rw [← Finset.filter_biUnion]; exact hdisjP),
        Finset.card_biUnion hpairP]
    exact_mod_cast hnat
  have hnum : |((S_all.filter P).card : ℝ) - p * (S_all.card : ℝ)| ≤ ε * (S_all.card : ℝ) + (S_core.card : ℝ) := by
    rw [hcard_P, hcard_total]
    have hrew :
        (((S_core.filter P).card : ℝ) + ∑ k ∈ Finset.range K, (((S_sh k).filter P).card : ℝ)) -
          p * ((S_core.card : ℝ) + ∑ k ∈ Finset.range K, ((S_sh k).card : ℝ)) =
        (((S_core.filter P).card : ℝ) - p * (S_core.card : ℝ)) +
          ∑ k ∈ Finset.range K, ((((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ)) := by
      rw [mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [hrew]
    have hcore_abs : |((S_core.filter P).card : ℝ) - p * (S_core.card : ℝ)| ≤ (S_core.card : ℝ) := by
      have hf_le : ((S_core.filter P).card : ℝ) ≤ (S_core.card : ℝ) := by
        exact_mod_cast Finset.card_filter_le S_core P
      have hf_nn : (0 : ℝ) ≤ ((S_core.filter P).card : ℝ) := Nat.cast_nonneg _
      have hp_le : p * (S_core.card : ℝ) ≤ (S_core.card : ℝ) := by
        have := mul_le_mul_of_nonneg_right hp1 (Nat.cast_nonneg (α := ℝ) S_core.card); linarith
      have hp_nn : 0 ≤ p * (S_core.card : ℝ) := mul_nonneg hp0 (Nat.cast_nonneg _)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsh_abs : ∀ k ∈ Finset.range K,
        |(((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ)| ≤ ε * ((S_sh k).card : ℝ) := by
      intro k hk
      by_cases h0 : (S_sh k).card = 0
      · have hf0 : ((S_sh k).filter P).card = 0 :=
          Nat.eq_zero_of_le_zero (by rw [← h0]; exact Finset.card_filter_le _ _)
        simp [h0, hf0]
      · have hpos : (0 : ℝ) < ((S_sh k).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hsh := hshells k (Finset.mem_range.mp hk)
        unfold probDyadicAP at hsh
        have hmul := mul_le_mul_of_nonneg_right hsh (le_of_lt hpos)
        have hident :
            |((((S_sh k).filter P).card : ℝ) / ((S_sh k).card : ℝ) - p)| * ((S_sh k).card : ℝ) =
            |(((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ)| := by
          conv_lhs => arg 2; rw [← abs_of_pos hpos]
          rw [← abs_mul, sub_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]
        exact hident ▸ hmul
    calc
      |(((S_core.filter P).card : ℝ) - p * (S_core.card : ℝ)) +
            ∑ k ∈ Finset.range K, ((((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ))|
          ≤ |((S_core.filter P).card : ℝ) - p * (S_core.card : ℝ)| +
            |∑ k ∈ Finset.range K, ((((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ))| := abs_add_le _ _
      _ ≤ (S_core.card : ℝ) + ∑ k ∈ Finset.range K, |(((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ)| :=
            add_le_add hcore_abs (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (S_core.card : ℝ) + ∑ k ∈ Finset.range K, ε * ((S_sh k).card : ℝ) :=
            add_le_add le_rfl (Finset.sum_le_sum hsh_abs)
      _ = (S_core.card : ℝ) + ε * (∑ k ∈ Finset.range K, ((S_sh k).card : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ ε * ((S_core.card : ℝ) + ∑ k ∈ Finset.range K, ((S_sh k).card : ℝ)) + (S_core.card : ℝ) := by
            have hnn : 0 ≤ ε * (S_core.card : ℝ) := mul_nonneg hε (Nat.cast_nonneg _)
            linarith
  have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hS_pos)
  have hlhs : |((S_all.filter P).card : ℝ) - p * (S_all.card : ℝ)| / (S_all.card : ℝ) = |probApIcc X a b P - p| := by
    conv_lhs => arg 2; rw [← abs_of_pos hS_pos]
    rw [← abs_div, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hS_pos)]
    rfl
  have hrhs : (ε * (S_all.card : ℝ) + (S_core.card : ℝ)) / (S_all.card : ℝ) =
      ε + (S_core.card : ℝ) / (S_all.card : ℝ) := by
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hS_pos)]
  linarith

/-- Target `ZMod (3^(u + v))` residue of `syracuseIter u N` on a fixed length-`u` valuation tuple `as`
starting from `N ≡ b (mod 2^u * 3^v)`. -/
private def apTargetMod3 (u v b : ℕ) (as : List ℕ) : ZMod (3 ^ (u + v)) :=
  inv2ModThreePow (u + v) ^ as.sum *
    ((3 : ZMod (3 ^ (u + v))) ^ u * ((b % 3 ^ v : ℕ) : ZMod (3 ^ (u + v))) +
      (syrAffineConst as : ZMod (3 ^ (u + v))))

/-- **Single-Cylinder `2^u 3^v`-AP Pushforward Bijection (`ap_single_cylinder_card_approx`)**:
For any `u ≥ 1`, `v, b, X` (`Odd b`, `1 ≤ X`) and any length-`u` valuation tuple `as` whose fiber
inside `dyadicAP X (2^u * 3^v) b` is nonempty, `M = syracuseIter u N` consumes ALL `u` bits of `2^u`
and maps the fiber onto `dyadicOddMod3 ⌊targetScale u as.sum X⌋₊ (u + v) (apTargetMod3 u v b as)`
up to `≤ 3^u + 1` boundary elements (Report S Fix 3)! -/
private theorem ap_single_cylinder_card_approx {u v b X : ℕ} (hu : 1 ≤ u) (hb : Odd b) (hX1 : 1 ≤ X)
    {as : List ℕ} (hlen : as.length = u) (hpos_as : ∀ a ∈ as, 1 ≤ a)
    (hnonempty : ((dyadicAP X (2 ^ u * 3 ^ v) b).filter (fun N => syracuseVals u N = as)).Nonempty)
    (E_out : ℕ → Prop) :
    let Fiber := (dyadicAP X (2 ^ u * 3 ^ v) b).filter (fun N => syracuseVals u N = as)
    let Y_nat := ⌊targetScale u as.sum X⌋₊
    let Z' := apTargetMod3 u v b as
    |(((Fiber.filter (fun N => E_out (syracuseIter u N))).card : ℝ) -
        (((dyadicOddMod3 Y_nat (u + v) Z').filter E_out).card : ℝ))| ≤ ((3 ^ u + 1 : ℕ) : ℝ) := by
  intro Fiber Y_nat Z'
  set S₀ := as.sum
  have hu_le_S₀ : u ≤ S₀ := by
    have hle : as.length ≤ as.sum := by
      clear hlen hnonempty Fiber Y_nat Z' S₀
      induction as with
      | nil => simp
      | cons a tl ih =>
          simp only [List.length_cons, List.sum_cons]
          have h1 : 1 ≤ a := hpos_as a List.mem_cons_self
          have h2 : tl.length ≤ tl.sum := ih (fun x hx => hpos_as x (List.mem_cons_of_mem a hx))
          omega
    omega
  have hS1 : 1 ≤ S₀ := by omega
  have hne_as : as ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have haff_lt : syrAffineConst as < 3 ^ u * 2 ^ S₀ := by
    have h := syrAffineConst_lt as; rwa [hlen] at h
  have haff_odd : syrAffineConst as % 2 = 1 := syrAffineConst_odd hne_as hpos_as
  set YS : ℝ := targetScale u S₀ X
  have hYS_pos : 0 < YS := by dsimp only [YS]; unfold targetScale; positivity
  have h2S_pos : (0 : ℝ) < ((2 ^ S₀ : ℕ) : ℝ) := by positivity
  have h3u_pos : (0 : ℝ) < ((3 ^ u : ℕ) : ℝ) := by positivity
  have h2cancel : inv2ModThreePow (u + v) ^ S₀ * (2 : ZMod (3 ^ (u + v))) ^ S₀ = 1 := by
    rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
  have h2cancel' : (2 : ZMod (3 ^ (u + v))) ^ S₀ * inv2ModThreePow (u + v) ^ S₀ = 1 := by
    rw [mul_comm]; exact h2cancel
  -- Helper: `N % (2^u * 3^v) = b % (2^u * 3^v)` implies `N % 3^v = b % 3^v` and `Odd N`.
  have hap_mod3 : ∀ N ∈ dyadicAP X (2 ^ u * 3 ^ v) b, N % 3 ^ v = b % 3 ^ v := by
    intro N hN
    have hm := (Finset.mem_filter.mp hN).2
    calc
      N % 3 ^ v = (N % (2 ^ u * 3 ^ v)) % 3 ^ v := (Nat.mod_mul_left_mod N (2 ^ u) (3 ^ v)).symm
      _ = (b % (2 ^ u * 3 ^ v)) % 3 ^ v := by rw [hm]
      _ = b % 3 ^ v := Nat.mod_mul_left_mod b (2 ^ u) (3 ^ v)
  have hap_mod2u : ∀ N ∈ dyadicAP X (2 ^ u * 3 ^ v) b, N % 2 ^ u = b % 2 ^ u := by
    intro N hN
    have hm := (Finset.mem_filter.mp hN).2
    calc
      N % 2 ^ u = (N % (2 ^ u * 3 ^ v)) % 2 ^ u := (Nat.mod_mul_right_mod N (2 ^ u) (3 ^ v)).symm
      _ = (b % (2 ^ u * 3 ^ v)) % 2 ^ u := by rw [hm]
      _ = b % 2 ^ u := Nat.mod_mul_right_mod b (2 ^ u) (3 ^ v)
  have hap_odd : ∀ N ∈ dyadicAP X (2 ^ u * 3 ^ v) b, Odd N := by
    intro N hN
    have h2u := hap_mod2u N hN
    have h2dvd : 2 ∣ 2 ^ u := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨k, hk⟩
    have h2m : N % 2 = b % 2 := by
      rw [hk] at h2u
      calc
        N % 2 = (N % (2 * k)) % 2 := (Nat.mod_mul_right_mod N 2 k).symm
        _ = (b % (2 * k)) % 2 := by rw [h2u]
        _ = b % 2 := Nat.mod_mul_right_mod b 2 k
    exact Nat.odd_iff.mpr (by rw [h2m]; exact Nat.odd_iff.mp hb)
  -- (1) Upper bound: `Fiber.filter (E_out ∘ S^u)` injects into `dyad.filter E_out ∪ Ioc Y_nat (Y_nat + 3^u)`.
  have hupper : (Fiber.filter (fun N => E_out (syracuseIter u N))).card ≤
      ((dyadicOddMod3 Y_nat (u + v) Z').filter E_out).card + 3 ^ u := by
    let target : Finset ℕ := (dyadicOddMod3 Y_nat (u + v) Z').filter E_out ∪ Finset.Ioc Y_nat (Y_nat + 3 ^ u)
    have hinj : (Fiber.filter (fun N => E_out (syracuseIter u N))).card ≤ target.card := by
      refine Finset.card_le_card_of_injOn (syracuseIter u) ?_ ?_
      · intro N hN
        simp only [Finset.mem_coe] at hN ⊢
        rcases Finset.mem_filter.mp hN with ⟨hNF, hEM⟩
        rcases Finset.mem_filter.mp hNF with ⟨hNap, hvals⟩
        have hN_Ioc := (Finset.mem_filter.mp hNap).1
        have hN_lo : X / 2 < N := (Finset.mem_Ioc.mp hN_Ioc).1
        have hN_hi : N ≤ X := (Finset.mem_Ioc.mp hN_Ioc).2
        have hN_odd : Odd N := hap_odd N hNap
        set M := syracuseIter u N
        have hM_odd : Odd M := syracuseIter_odd hN_odd u
        have haff := syracuseIter_affine_eq u N
        rw [hvals] at haff
        have haffR : ((2 ^ S₀ : ℕ) : ℝ) * (M : ℝ) = ((3 ^ u : ℕ) : ℝ) * (N : ℝ) + (syrAffineConst as : ℝ) := by
          exact_mod_cast haff
        have hN_gt_half : (X : ℝ) / 2 < (N : ℝ) := by
          have : X < 2 * N := by omega
          have hR : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast this
          linarith
        have hM_loR : YS / 2 < (M : ℝ) := by
          have hc_nn : (0 : ℝ) ≤ (syrAffineConst as : ℝ) := Nat.cast_nonneg _
          have hmul : ((2 ^ S₀ : ℕ) : ℝ) * (YS / 2) = ((3 ^ u : ℕ) : ℝ) * ((X : ℝ) / 2) := by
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
        have hM_hi : M ≤ Y_nat + 3 ^ u := by
          have hc_ltR : (syrAffineConst as : ℝ) < ((3 ^ u : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) := by exact_mod_cast haff_lt
          have hNR : (N : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hN_hi
          have hmul : ((2 ^ S₀ : ℕ) : ℝ) * (YS + ((3 ^ u : ℕ) : ℝ)) =
              ((3 ^ u : ℕ) : ℝ) * (X : ℝ) + ((3 ^ u : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) := by
            dsimp only [YS]; unfold targetScale; field_simp [ne_of_gt h2S_pos]
          have hM_ltR : (M : ℝ) < YS + ((3 ^ u : ℕ) : ℝ) := by nlinarith
          have hYS_lt : YS < (Y_nat : ℝ) + 1 := Nat.lt_floor_add_one YS
          have hM_lt2 : (M : ℝ) < ((Y_nat + 3 ^ u : ℕ) : ℝ) + 1 := by rw [Nat.cast_add]; linarith
          have hM_lt_nat : M < Y_nat + 3 ^ u + 1 := by exact_mod_cast hM_lt2
          omega
        -- Show `(M : ZMod (3^(u + v))) = Z'`.
        have hM_mod : (M : ZMod (3 ^ (u + v))) = Z' := by
          have h3N : ((3 ^ u * N : ℕ) : ZMod (3 ^ (u + v))) =
              (3 : ZMod (3 ^ (u + v))) ^ u * ((b % 3 ^ v : ℕ) : ZMod (3 ^ (u + v))) := by
            have hNmod := hap_mod3 N hNap
            have hdiv := Nat.div_add_mod N (3 ^ v)
            rw [hNmod] at hdiv
            have hpow : 3 ^ (u + v) = 3 ^ u * 3 ^ v := pow_add 3 u v
            have hmul : 3 ^ u * N = 3 ^ (u + v) * (N / 3 ^ v) + 3 ^ u * (b % 3 ^ v) := by
              calc
                3 ^ u * N = 3 ^ u * (3 ^ v * (N / 3 ^ v) + b % 3 ^ v) := by rw [hdiv]
                _ = (3 ^ u * 3 ^ v) * (N / 3 ^ v) + 3 ^ u * (b % 3 ^ v) := by ring
                _ = 3 ^ (u + v) * (N / 3 ^ v) + 3 ^ u * (b % 3 ^ v) := by rw [← hpow]
            rw [hmul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
            push_cast; rfl
          have hcast : ((2 ^ S₀ * M : ℕ) : ZMod (3 ^ (u + v))) =
              ((3 ^ u * N + syrAffineConst as : ℕ) : ZMod (3 ^ (u + v))) := by rw [haff]
          rw [Nat.cast_add, h3N] at hcast
          have hmul_inv := congrArg (fun z => inv2ModThreePow (u + v) ^ S₀ * z) hcast
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, h2cancel, one_mul] at hmul_inv
          exact hmul_inv
        dsimp only [target]
        rw [Finset.mem_union]
        by_cases hleY : M ≤ Y_nat
        · left
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hM_lo, hleY⟩, hM_odd, hM_mod⟩, hEM⟩
        · right
          exact Finset.mem_Ioc.mpr ⟨by omega, hM_hi⟩
      · intro N₁ hN₁ N₂ hN₂ heq
        simp only [Finset.mem_coe] at hN₁ hN₂
        have hv1 : syracuseVals u N₁ = as := (Finset.mem_filter.mp (Finset.mem_filter.mp hN₁).1).2
        have hv2 : syracuseVals u N₂ = as := (Finset.mem_filter.mp (Finset.mem_filter.mp hN₂).1).2
        have ha1 := syracuseIter_affine_eq u N₁
        have ha2 := syracuseIter_affine_eq u N₂
        rw [hv1, heq] at ha1; rw [hv2] at ha2
        have h3eq : 3 ^ u * N₁ = 3 ^ u * N₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left (by positivity) h3eq
    calc
      (Fiber.filter (fun N => E_out (syracuseIter u N))).card ≤ target.card := hinj
      _ ≤ ((dyadicOddMod3 Y_nat (u + v) Z').filter E_out).card + (Finset.Ioc Y_nat (Y_nat + 3 ^ u)).card :=
            Finset.card_union_le _ _
      _ = ((dyadicOddMod3 Y_nat (u + v) Z').filter E_out).card + 3 ^ u := by
            rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
  -- (2) Lower bound: `I_in = (dyad.filter (YS/2 + 3^u < M)).filter E_out` injects into `Fiber.filter (E_out ∘ S^u)`.
  have hlower : ((dyadicOddMod3 Y_nat (u + v) Z').filter E_out).card ≤
      (Fiber.filter (fun N => E_out (syracuseIter u N))).card + (3 ^ u + 1) := by
    rcases hnonempty with ⟨N₀, hN₀⟩
    rcases Finset.mem_filter.mp hN₀ with ⟨hN₀_ap, hN₀_vals⟩
    have hN₀_mod2u : N₀ % 2 ^ u = b % 2 ^ u := hap_mod2u N₀ hN₀_ap
    have hN₀_aff := syracuseIter_affine_eq u N₀
    rw [hN₀_vals] at hN₀_aff
    let I_in : Finset ℕ := ((dyadicOddMod3 Y_nat (u + v) Z').filter E_out).filter
      (fun M => YS / 2 + ((3 ^ u : ℕ) : ℝ) < (M : ℝ))
    let invMap : ℕ → ℕ := fun M => (2 ^ S₀ * M - syrAffineConst as) / 3 ^ u
    have hinj : I_in.card ≤ (Fiber.filter (fun N => E_out (syracuseIter u N))).card := by
      refine Finset.card_le_card_of_injOn invMap ?_ ?_
      · intro M hM
        simp only [Finset.mem_coe, I_in, Finset.mem_filter] at hM ⊢
        rcases hM with ⟨⟨hM_dyad, hEM⟩, hM_in⟩
        rcases Finset.mem_filter.mp hM_dyad with ⟨hM_Ioc, hM_odd, hM_mod⟩
        have hM_le_YS : (M : ℝ) ≤ YS :=
          le_trans (Nat.cast_le.mpr (Finset.mem_Ioc.mp hM_Ioc).2) (Nat.floor_le (le_of_lt hYS_pos))
        have hmul_lo : 3 ^ u * (X / 2) + syrAffineConst as < 2 ^ S₀ * M := by
          have haff_ltR : (syrAffineConst as : ℝ) < ((3 ^ u : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) := by exact_mod_cast haff_lt
          have hX2_le : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by
            have : 2 * (X / 2) ≤ X := by omega
            have hR : 2 * ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
            linarith
          have hmul : ((2 ^ S₀ : ℕ) : ℝ) * (YS / 2 + ((3 ^ u : ℕ) : ℝ)) =
              ((3 ^ u : ℕ) : ℝ) * ((X : ℝ) / 2) + ((3 ^ u : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) := by
            dsimp only [YS]; unfold targetScale; field_simp [ne_of_gt h2S_pos]
          have hR : ((3 ^ u : ℕ) : ℝ) * ((X / 2 : ℕ) : ℝ) + (syrAffineConst as : ℝ) <
              ((2 ^ S₀ : ℕ) : ℝ) * (M : ℝ) := by nlinarith
          have hcast : ((3 ^ u * (X / 2) + syrAffineConst as : ℕ) : ℝ) < ((2 ^ S₀ * M : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; linarith
          exact_mod_cast hcast
        have hmul_hi : 2 ^ S₀ * M ≤ 3 ^ u * X := by
          have hmul : ((2 ^ S₀ : ℕ) : ℝ) * YS = ((3 ^ u : ℕ) : ℝ) * (X : ℝ) := by
            dsimp only [YS]; unfold targetScale; field_simp [ne_of_gt h2S_pos]
          have hR : ((2 ^ S₀ : ℕ) : ℝ) * (M : ℝ) ≤ ((3 ^ u : ℕ) : ℝ) * (X : ℝ) := by nlinarith
          have hcast : ((2 ^ S₀ * M : ℕ) : ℝ) ≤ ((3 ^ u * X : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_mul]; linarith
          exact_mod_cast hcast
        set D := 2 ^ S₀ * M - syrAffineConst as
        have hD_add : D + syrAffineConst as = 2 ^ S₀ * M := Nat.sub_add_cancel (by omega)
        have hD_mod : (D : ZMod (3 ^ (u + v))) = ((3 ^ u * (b % 3 ^ v) : ℕ) : ZMod (3 ^ (u + v))) := by
          have h2M : (2 : ZMod (3 ^ (u + v))) ^ S₀ * (M : ZMod (3 ^ (u + v))) =
              (3 : ZMod (3 ^ (u + v))) ^ u * ((b % 3 ^ v : ℕ) : ZMod (3 ^ (u + v))) +
                (syrAffineConst as : ZMod (3 ^ (u + v))) := by
            rw [hM_mod]; dsimp only [Z', apTargetMod3]
            rw [← mul_assoc, h2cancel', one_mul]
          have hcast_sum : ((D + syrAffineConst as : ℕ) : ZMod (3 ^ (u + v))) =
              ((2 ^ S₀ * M : ℕ) : ZMod (3 ^ (u + v))) := by rw [hD_add]
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h2M] at hcast_sum
          push_cast at hcast_sum ⊢
          linear_combination hcast_sum
        have hprod_lt : 3 ^ u * (b % 3 ^ v) < 3 ^ (u + v) := by
          rw [pow_add]
          exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt b (by positivity)) (by positivity)
        have hD_rem : D % 3 ^ (u + v) = 3 ^ u * (b % 3 ^ v) := by
          have h := (ZMod.natCast_eq_natCast_iff' D (3 ^ u * (b % 3 ^ v)) (3 ^ (u + v))).mp hD_mod
          rwa [Nat.mod_eq_of_lt hprod_lt] at h
        set q := D / 3 ^ (u + v)
        have hD_eq : D = 3 ^ u * (3 ^ v * q + b % 3 ^ v) := by
          have hdiv := Nat.div_add_mod D (3 ^ (u + v))
          rw [hD_rem] at hdiv
          calc
            D = 3 ^ (u + v) * q + 3 ^ u * (b % 3 ^ v) := hdiv.symm
            _ = (3 ^ u * 3 ^ v) * q + 3 ^ u * (b % 3 ^ v) := by rw [pow_add]
            _ = 3 ^ u * (3 ^ v * q + b % 3 ^ v) := by ring
        set N := 3 ^ v * q + b % 3 ^ v
        have hinv_eq : invMap M = N := by
          dsimp only [invMap]
          change D / 3 ^ u = N
          rw [hD_eq, Nat.mul_div_cancel_left N (by positivity)]
        have haff_N : 2 ^ S₀ * M = 3 ^ u * N + syrAffineConst as := by omega
        have hN_lo : X / 2 < N := Nat.lt_of_mul_lt_mul_left (show 3 ^ u * (X / 2) < 3 ^ u * N by omega)
        have hN_hi : N ≤ X := Nat.le_of_mul_le_mul_left (show 3 ^ u * N ≤ 3 ^ u * X by omega) (by positivity)
        have hN_odd : Odd N := by
          have h2_ev : (2 ^ S₀ * M) % 2 = 0 := by
            rcases dvd_pow_self 2 (by omega : S₀ ≠ 0) with ⟨t, ht⟩
            rw [ht, mul_assoc]; exact Nat.mul_mod_right 2 _
          have h3_odd : 3 ^ u % 2 = 1 := by
            have : Odd (3 ^ u) := Odd.pow (by decide)
            exact Nat.odd_iff.mp this
          have hm : (3 ^ u * N + syrAffineConst as) % 2 = 0 := by rw [← haff_N]; exact h2_ev
          rw [Nat.add_mod, Nat.mul_mod, h3_odd, haff_odd] at hm
          exact Nat.odd_iff.mpr (by omega)
        have hN_mod3v : N % 3 ^ v = b % 3 ^ v := by
          dsimp only [N]; rw [Nat.mul_add_mod, Nat.mod_mod]
        -- Key `2`-adic elimination: `2^u ∣ 2^S₀` forces `N ≡ N₀ ≡ b [MOD 2^u]`!
        have hN_mod2u : N % 2 ^ u = b % 2 ^ u := by
          have h2u_dvd : 2 ^ u ∣ 2 ^ S₀ := Nat.pow_dvd_pow 2 hu_le_S₀
          have h1 : (3 ^ u * N + syrAffineConst as) % 2 ^ u = 0 := by
            rw [← haff_N]; exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left h2u_dvd M)
          have h2 : (3 ^ u * N₀ + syrAffineConst as) % 2 ^ u = 0 := by
            rw [← hN₀_aff]; exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left h2u_dvd _)
          have hmod_sum : Nat.ModEq (2 ^ u) (3 ^ u * N + syrAffineConst as) (3 ^ u * N₀ + syrAffineConst as) := by
            change (3 ^ u * N + syrAffineConst as) % 2 ^ u = (3 ^ u * N₀ + syrAffineConst as) % 2 ^ u
            rw [h1, h2]
          have hmod_3N : Nat.ModEq (2 ^ u) (3 ^ u * N) (3 ^ u * N₀) :=
            Nat.ModEq.add_right_cancel' (syrAffineConst as) hmod_sum
          have hcop : Nat.Coprime (2 ^ u) (3 ^ u) := Nat.Coprime.pow u u (by decide)
          have hmod_N : Nat.ModEq (2 ^ u) N N₀ :=
            Nat.ModEq.cancel_left_of_coprime hcop hmod_3N
          exact hmod_N.trans hN₀_mod2u
        have hN_mod_ap : N % (2 ^ u * 3 ^ v) = b % (2 ^ u * 3 ^ v) := by
          have hcop : Nat.Coprime (2 ^ u) (3 ^ v) := Nat.Coprime.pow u v (by decide)
          exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hN_mod2u, hN_mod3v⟩
        have hsyr := (syracuseVals_eq_iff_affine hN_odd hM_odd as hpos_as).mpr (by rwa [hlen])
        rw [hlen] at hsyr
        rw [hinv_eq]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hN_lo, hN_hi⟩, hN_mod_ap⟩, hsyr.1⟩,
          by rw [hsyr.2]; exact hEM⟩
      · intro M₁ hM₁ M₂ hM₂ heq
        have hM₁_mem : M₁ ∈ I_in := Finset.mem_coe.mp hM₁
        have hM₂_mem : M₂ ∈ I_in := Finset.mem_coe.mp hM₂
        -- Both `invMap M₁` and `invMap M₂` satisfy `syracuseIter u (invMap M) = M`!
        have hrec : ∀ M ∈ I_in, syracuseIter u (invMap M) = M := by
          intro M hM
          simp only [I_in, Finset.mem_filter] at hM
          rcases hM with ⟨⟨hM_dyad, _⟩, hM_in⟩
          rcases Finset.mem_filter.mp hM_dyad with ⟨hM_Ioc, hM_odd, hM_mod⟩
          have hM_le_YS : (M : ℝ) ≤ YS :=
            le_trans (Nat.cast_le.mpr (Finset.mem_Ioc.mp hM_Ioc).2) (Nat.floor_le (le_of_lt hYS_pos))
          have hmul_lo : 3 ^ u * (X / 2) + syrAffineConst as < 2 ^ S₀ * M := by
            have haff_ltR : (syrAffineConst as : ℝ) < ((3 ^ u : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) := by exact_mod_cast haff_lt
            have hX2_le : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by
              have : 2 * (X / 2) ≤ X := by omega
              have hR : 2 * ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
              linarith
            have hmul : ((2 ^ S₀ : ℕ) : ℝ) * (YS / 2 + ((3 ^ u : ℕ) : ℝ)) =
                ((3 ^ u : ℕ) : ℝ) * ((X : ℝ) / 2) + ((3 ^ u : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) := by
              dsimp only [YS]; unfold targetScale; field_simp [ne_of_gt h2S_pos]
            have hR : ((3 ^ u : ℕ) : ℝ) * ((X / 2 : ℕ) : ℝ) + (syrAffineConst as : ℝ) <
                ((2 ^ S₀ : ℕ) : ℝ) * (M : ℝ) := by nlinarith
            have hcast : ((3 ^ u * (X / 2) + syrAffineConst as : ℕ) : ℝ) < ((2 ^ S₀ * M : ℕ) : ℝ) := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; linarith
            exact_mod_cast hcast
          set D := 2 ^ S₀ * M - syrAffineConst as
          have hD_add : D + syrAffineConst as = 2 ^ S₀ * M := Nat.sub_add_cancel (by omega)
          have hD_mod : (D : ZMod (3 ^ (u + v))) = ((3 ^ u * (b % 3 ^ v) : ℕ) : ZMod (3 ^ (u + v))) := by
            have h2M : (2 : ZMod (3 ^ (u + v))) ^ S₀ * (M : ZMod (3 ^ (u + v))) =
                (3 : ZMod (3 ^ (u + v))) ^ u * ((b % 3 ^ v : ℕ) : ZMod (3 ^ (u + v))) +
                  (syrAffineConst as : ZMod (3 ^ (u + v))) := by
              rw [hM_mod]; dsimp only [Z', apTargetMod3]
              rw [← mul_assoc, h2cancel', one_mul]
            have hcast_sum : ((D + syrAffineConst as : ℕ) : ZMod (3 ^ (u + v))) =
                ((2 ^ S₀ * M : ℕ) : ZMod (3 ^ (u + v))) := by rw [hD_add]
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h2M] at hcast_sum
            push_cast at hcast_sum ⊢
            linear_combination hcast_sum
          have hprod_lt : 3 ^ u * (b % 3 ^ v) < 3 ^ (u + v) := by
            rw [pow_add]
            exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt b (by positivity)) (by positivity)
          have hD_rem : D % 3 ^ (u + v) = 3 ^ u * (b % 3 ^ v) := by
            have h := (ZMod.natCast_eq_natCast_iff' D (3 ^ u * (b % 3 ^ v)) (3 ^ (u + v))).mp hD_mod
            rwa [Nat.mod_eq_of_lt hprod_lt] at h
          have h3u_dvd : 3 ^ u ∣ D := by
            have hdiv := Nat.div_add_mod D (3 ^ (u + v))
            rw [hD_rem] at hdiv
            refine ⟨3 ^ v * (D / 3 ^ (u + v)) + b % 3 ^ v, ?_⟩
            calc
              D = 3 ^ (u + v) * (D / 3 ^ (u + v)) + 3 ^ u * (b % 3 ^ v) := hdiv.symm
              _ = (3 ^ u * 3 ^ v) * (D / 3 ^ (u + v)) + 3 ^ u * (b % 3 ^ v) := by rw [pow_add]
              _ = 3 ^ u * (3 ^ v * (D / 3 ^ (u + v)) + b % 3 ^ v) := by ring
          have haff_inv : 2 ^ S₀ * M = 3 ^ u * invMap M + syrAffineConst as := by
            dsimp only [invMap]
            change 2 ^ S₀ * M = 3 ^ u * (D / 3 ^ u) + syrAffineConst as
            rw [Nat.mul_div_cancel' h3u_dvd]; omega
          have hN_odd : Odd (invMap M) := by
            have h2_ev : (2 ^ S₀ * M) % 2 = 0 := by
              rcases dvd_pow_self 2 (by omega : S₀ ≠ 0) with ⟨t, ht⟩
              rw [ht, mul_assoc]; exact Nat.mul_mod_right 2 _
            have h3_odd : 3 ^ u % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
            have hm : (3 ^ u * invMap M + syrAffineConst as) % 2 = 0 := by rw [← haff_inv]; exact h2_ev
            rw [Nat.add_mod, Nat.mul_mod, h3_odd, haff_odd] at hm
            exact Nat.odd_iff.mpr (by omega)
          have hsyr := (syracuseVals_eq_iff_affine hN_odd hM_odd as hpos_as).mpr (by rwa [hlen])
          rw [hlen] at hsyr; exact hsyr.2
        have h1 := hrec M₁ hM₁_mem
        have h2 := hrec M₂ hM₂_mem
        rw [← h1, heq, h2]
    have hdiff_sub : ((dyadicOddMod3 Y_nat (u + v) Z').filter E_out) \ I_in ⊆
        Finset.Ioc (Y_nat / 2) (Y_nat / 2 + (3 ^ u + 1)) := by
      intro M hM
      rw [Finset.mem_sdiff] at hM
      rcases hM with ⟨hM_f, hM_not⟩
      have hM_Ioc := (Finset.mem_filter.mp (Finset.mem_filter.mp hM_f).1).1
      have hM_lo : Y_nat / 2 < M := (Finset.mem_Ioc.mp hM_Ioc).1
      have hM_le : (M : ℝ) ≤ YS / 2 + ((3 ^ u : ℕ) : ℝ) := by
        by_contra hgt; push Not at hgt
        exact hM_not (Finset.mem_filter.mpr ⟨hM_f, hgt⟩)
      have hYS_lt : YS < (Y_nat : ℝ) + 1 := Nat.lt_floor_add_one YS
      have hY_half : (Y_nat : ℝ) / 2 ≤ ((Y_nat / 2 : ℕ) : ℝ) + 1 / 2 := by
        have : Y_nat ≤ 2 * (Y_nat / 2) + 1 := by omega
        have hR : (Y_nat : ℝ) ≤ 2 * ((Y_nat / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hM_lt : (M : ℝ) < ((Y_nat / 2 + (3 ^ u + 1) + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        linarith
      have hM_nat : M < Y_nat / 2 + (3 ^ u + 1) + 1 := by exact_mod_cast hM_lt
      exact Finset.mem_Ioc.mpr ⟨hM_lo, by omega⟩
    have hcard_sdiff : (((dyadicOddMod3 Y_nat (u + v) Z').filter E_out) \ I_in).card ≤ 3 ^ u + 1 := by
      calc
        (((dyadicOddMod3 Y_nat (u + v) Z').filter E_out) \ I_in).card
            ≤ (Finset.Ioc (Y_nat / 2) (Y_nat / 2 + (3 ^ u + 1))).card := Finset.card_le_card hdiff_sub
        _ = 3 ^ u + 1 := by rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
    have hI_sub : I_in ⊆ (dyadicOddMod3 Y_nat (u + v) Z').filter E_out := Finset.filter_subset _ _
    have hpart_card := Finset.card_sdiff_add_card_eq_card hI_sub
    omega
  have hupR : ((Fiber.filter (fun N => E_out (syracuseIter u N))).card : ℝ) ≤
      (((dyadicOddMod3 Y_nat (u + v) Z').filter E_out).card : ℝ) + ((3 ^ u + 1 : ℕ) : ℝ) := by
    have : (Fiber.filter (fun N => E_out (syracuseIter u N))).card ≤
        ((dyadicOddMod3 Y_nat (u + v) Z').filter E_out).card + (3 ^ u + 1) := by omega
    exact_mod_cast this
  have hloR : (((dyadicOddMod3 Y_nat (u + v) Z').filter E_out).card : ℝ) ≤
      ((Fiber.filter (fun N => E_out (syracuseIter u N))).card : ℝ) + ((3 ^ u + 1 : ℕ) : ℝ) := by
    exact_mod_cast hlower
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Finite set of all length-`u` valuation tuples of positive integers with sum `≤ S_cap`. -/
private def valTuplesLe (u S_cap : ℕ) : Finset (List ℕ) :=
  ((Finset.univ : Finset (Fin u → Fin (S_cap + 1))).image
    (fun t => List.ofFn (fun i : Fin u => (t i).val + 1))).filter (fun as => as.sum ≤ S_cap)

private theorem card_valTuplesLe (u S_cap : ℕ) : (valTuplesLe u S_cap).card ≤ (S_cap + 1) ^ u := by
  calc
    (valTuplesLe u S_cap).card
        ≤ ((Finset.univ : Finset (Fin u → Fin (S_cap + 1))).image _).card := Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (Fin u → Fin (S_cap + 1))).card := Finset.card_image_le
    _ = (S_cap + 1) ^ u := by simp

private theorem mem_valTuplesLe_props {u S_cap : ℕ} {as : List ℕ} (h : as ∈ valTuplesLe u S_cap) :
    as.length = u ∧ (∀ a ∈ as, 1 ≤ a) ∧ as.sum ≤ S_cap := by
  rcases Finset.mem_filter.mp h with ⟨himg, hsum⟩
  rcases Finset.mem_image.mp himg with ⟨t, _, rfl⟩
  refine ⟨List.length_ofFn, ?_, hsum⟩
  intro a ha; rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; omega

private theorem syracuseVals_mem_valTuplesLe {u S_cap N : ℕ} (hodd : Odd N)
    (hsum : (syracuseVals u N).sum ≤ S_cap) :
    syracuseVals u N ∈ valTuplesLe u S_cap := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, hsum⟩
  have hlen : (syracuseVals u N).length = u := syracuseVals_length u N
  have hpos : ∀ a ∈ syracuseVals u N, 1 ≤ a := syracuseVals_pos_of_odd hodd
  have hlt : ∀ i : Fin u, (syracuseVals u N)[i.val]'(by rw [hlen]; exact i.isLt) - 1 < S_cap + 1 := by
    intro i
    have hmem := List.getElem_mem (show i.val < (syracuseVals u N).length by rw [hlen]; exact i.isLt)
    have hle : (syracuseVals u N)[i.val]'(by rw [hlen]; exact i.isLt) ≤ (syracuseVals u N).sum :=
      List.le_sum_of_mem hmem
    omega
  refine ⟨fun i : Fin u => ⟨(syracuseVals u N)[i.val]'(by rw [hlen]; exact i.isLt) - 1, hlt i⟩,
    Finset.mem_univ _, ?_⟩
  refine List.ext_getElem (by rw [List.length_ofFn, hlen]) ?_
  intro i hi1 hi2
  rw [List.getElem_ofFn]
  dsimp only
  have h1 : 1 ≤ (syracuseVals u N)[i]'hi2 := hpos _ (List.getElem_mem hi2)
  omega

/-- **Dyadic `2^u 3^v`-AP Post-`u` Tail TV Coupling (`tv_fixed_horizon_dyadicAP_two_three_pow`)**:
For every `u ≥ 1`, `v, b` (`Odd b`), `A ≥ 1`, and `0 < c < 1 / log(4/3)`, the post-`u` valuation sum
`S_{m - u}(S^u(N))` on `dyadicAP X (2^u * 3^v) b` couples in total variation to `syrSumLaw (m - u)`
with error `O_{u, v, c, A}((log X)^(-A))`. -/
theorem tv_fixed_horizon_dyadicAP_two_three_pow (A u v b : ℕ) (hA : 1 ≤ A) (hu : 1 ≤ u) (hb : Odd b)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → u ≤ m → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ E : ℕ → Prop,
          |probDyadicAP X (2 ^ u * 3 ^ v) b (fun N => E (syracuseVals (m - u) (syracuseIter u N)).sum) -
            syrSumLaw (m - u) E| ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set a : ℕ := 2 ^ u * 3 ^ v
  have ha1 : 1 ≤ a := by dsimp only [a]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  set δ : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ]; have := (lt_div_iff₀ log_four_thirds_pos_tv).mp hclt; linarith
  set c' : ℝ := (1 - δ / 2) / Real.log (4 / 3 : ℝ)
  have hc'_pos : 0 < c' := by
    dsimp only [c']; apply div_pos _ log_four_thirds_pos_tv
    have : δ < 1 := by dsimp only [δ]; have := mul_pos hc0 log_four_thirds_pos_tv; linarith
    linarith
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c']; apply div_lt_div_of_pos_right _ log_four_thirds_pos_tv; linarith
  obtain ⟨K_tv, hK_tv_pos, htv⟩ := tv_fixed_horizon_dyadicOddMod3 A hA hc'_pos hc'_lt
  -- Exponential decay helpers for `X^(-c_tail)` and `(log X)^u / X` vs `(log X)^(-A)`.
  set c_tail : ℝ := min (1 / 100 : ℝ) ((δ / 10) * Real.log (4 / 3 : ℝ) / Real.log 2)
  have hc_tail_pos : 0 < c_tail := lt_min (by norm_num) (by
    have := log_four_thirds_pos_tv; have := log_two_pos_tv; positivity)
  obtain ⟨K_tail, hK_tail_pos, htail_exp⟩ := exp_neg_mul_le_rpow_neg_tv A hc_tail_pos
  obtain ⟨K_bdy, hK_bdy_pos, hbdy_exp⟩ := exp_neg_mul_le_rpow_neg_tv (A + u) (c := 1) (by norm_num)
  set L_thr : ℝ := max 400 (max ((4 * (u + v + 1 : ℕ) : ℝ) ^ 2)
    (max (Real.log ((8 * a : ℕ) : ℝ) + 1) (max (100 / δ) (5 * (u : ℝ) * Real.log 2 + 1))))
  have hL_thr_pos : 0 < L_thr := by have : 400 ≤ L_thr := le_max_left _ _; linarith
  set K_main : ℝ := K_tv * (1 - δ / 5) ^ (-(A : ℝ)) +
    4 * (a : ℝ) * (2 + K_tv) * ((3 ^ u + 1 : ℕ) : ℝ) * (2 ^ u : ℝ) * K_bdy +
    4 * (a : ℝ) * (((2 ^ u : ℕ) : ℝ) + 34) * K_tail
  set K : ℝ := max (L_thr ^ (A : ℝ)) K_main
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_thr_pos _) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {X m} hX2 hum hm E => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; have := mul_pos hc0 log_four_thirds_pos_tv; linarith
  by_cases hlarge : L_thr ≤ Real.log (X : ℝ)
  · have hL400 : 400 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlarge
    have hLuv : ((4 * (u + v + 1 : ℕ) : ℝ) ^ 2) ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
    have hL8a : Real.log ((8 * a : ℕ) : ℝ) + 1 ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlarge
    have hLδ : 100 / δ ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) hlarge
    have hLu : 5 * (u : ℝ) * Real.log 2 + 1 ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) hlarge
    have hX_ge_8a : 8 * a ≤ X := by
      have hR := (Real.log_le_log_iff (by positivity) hX_pos).mp (by linarith : Real.log ((8 * a : ℕ) : ℝ) ≤ Real.log (X : ℝ))
      exact_mod_cast hR
    have hcard_ap_lo : (X : ℝ) / (4 * (a : ℝ)) ≤ ((dyadicAP X a b).card : ℝ) := by
      have h := (card_dyadicAP_bounds ha1 X b).1
      have h8aR : 8 * (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_8a
      have h1 : (1 : ℝ) ≤ (X : ℝ) / (4 * (a : ℝ)) := by rw [one_le_div (by positivity)]; linarith
      have h2 : (X : ℝ) / (2 * (a : ℝ)) = 2 * ((X : ℝ) / (4 * (a : ℝ))) := by ring
      linarith
    have hcard_ap_pos : (0 : ℝ) < ((dyadicAP X a b).card : ℝ) := lt_of_lt_of_le (by positivity) hcard_ap_lo
    set S_cap : ℕ := ⌊(δ / 10) * Real.log (X : ℝ) / Real.log 2⌋₊
    set E_out : ℕ → Prop := fun M => E (syracuseVals (m - u) M).sum
    set p_law : ℝ := syrSumLaw (m - u) E
    have hp0 : 0 ≤ p_law := syrSumLaw_nonneg _ _
    have hp1 : p_law ≤ 1 := syrSumLaw_le_one _ _
    set D_ap : Finset ℕ := dyadicAP X a b
    have hap_odd_all : ∀ N ∈ D_ap, Odd N := by
      intro N hN
      have hm_eq := (Finset.mem_filter.mp hN).2
      have h2dvd : 2 ∣ a := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) (3 ^ v)
      rcases h2dvd with ⟨k, hk⟩
      have h2m : N % 2 = b % 2 := by
        rw [hk] at hm_eq
        calc
          N % 2 = (N % (2 * k)) % 2 := (Nat.mod_mul_right_mod N 2 k).symm
          _ = (b % (2 * k)) % 2 := by rw [hm_eq]
          _ = b % 2 := Nat.mod_mul_right_mod b 2 k
      exact Nat.odd_iff.mpr (by rw [h2m]; exact Nat.odd_iff.mp hb)
    -- Step 1: Bound the tail `#{N ∈ D_ap : S_cap < (syracuseVals u N).sum}` via `tv_base_dyadicOddMod3` on `dyadicOddMod3 X 0 0`!
    set D_tail : Finset ℕ := D_ap.filter (fun N => S_cap < (syracuseVals u N).sum)
    have htail_card : (D_tail.card : ℝ) ≤
        (((2 ^ u : ℕ) : ℝ) + 34) * K_tail * (Real.log (X : ℝ)) ^ (-(A : ℝ)) * (X : ℝ) := by
      have hsub_dyad : D_tail ⊆ (dyadicOddMod3 X 0 0).filter (fun N => S_cap < (syracuseVals u N).sum) := by
        intro N hN
        rcases Finset.mem_filter.mp hN with ⟨hNap, hgt⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hNap).1, hap_odd_all N hNap, ?_⟩, hgt⟩
        change (N : ZMod 1) = (0 : ZMod 1); exact Subsingleton.elim _ _
      have hcard_le1 : (D_tail.card : ℝ) ≤
          (((dyadicOddMod3 X 0 0).filter (fun N => S_cap < (syracuseVals u N).sum)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_dyad
      have hu_fl : u ≤ ⌊(1 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ := by
        apply Nat.le_floor
        rw [le_div_iff₀ log_two_pos_tv]; linarith
      have hbase := tv_base_dyadicOddMod3 hL400 hu_fl (Nat.zero_le _) (0 : ZMod (3 ^ 0)) (fun S => S_cap < S)
      have hlaw_tail : syrSumLaw u (fun S => S_cap < S) ≤ ((2 ^ u : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (S_cap + 1) := by
        have h43 := syrSumLaw_tail_four_thirds hu S_cap
        have hcast : (2 : ℝ) ^ u = ((2 ^ u : ℕ) : ℝ) := by norm_cast
        rwa [hcast] at h43
      have h34_le : (3 / 4 : ℝ) ^ (S_cap + 1) ≤ K_tail * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        have hlog34 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
          rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
        have hpow : (3 / 4 : ℝ) ^ (S_cap + 1) = Real.exp (-(((S_cap + 1 : ℕ) : ℝ) * Real.log (4 / 3 : ℝ))) := by
          rw [← Real.exp_log (show (0 : ℝ) < (3 / 4 : ℝ) ^ (S_cap + 1) by positivity), Real.log_pow, hlog34]; ring_nf
        have hS1_ge : (δ / 10) * Real.log (X : ℝ) / Real.log 2 ≤ ((S_cap + 1 : ℕ) : ℝ) := by
          have := Nat.lt_floor_add_one ((δ / 10) * Real.log (X : ℝ) / Real.log 2)
          dsimp only [S_cap]; push_cast; linarith
        have hexp_ge : c_tail * Real.log (X : ℝ) ≤ ((S_cap + 1 : ℕ) : ℝ) * Real.log (4 / 3 : ℝ) := by
          have hc2 : c_tail ≤ (δ / 10) * Real.log (4 / 3 : ℝ) / Real.log 2 := min_le_right _ _
          have h1 := mul_le_mul_of_nonneg_right hc2 (le_of_lt hlogX_pos)
          have h2 := mul_le_mul_of_nonneg_right hS1_ge (le_of_lt log_four_thirds_pos_tv)
          have h3 : (δ / 10) * Real.log (4 / 3 : ℝ) / Real.log 2 * Real.log (X : ℝ) =
              (δ / 10) * Real.log (X : ℝ) / Real.log 2 * Real.log (4 / 3 : ℝ) := by ring
          linarith
        rw [hpow]
        exact le_trans (Real.exp_le_exp.mpr (by linarith)) (htail_exp (Real.log (X : ℝ)) (by linarith))
      have hX_100 : (X : ℝ) ^ (-(1 / 100 : ℝ)) ≤ K_tail * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        rw [Real.rpow_def_of_pos hX_pos]
        have hc1 : c_tail ≤ 1 / 100 := min_le_left _ _
        have h1 := mul_le_mul_of_nonneg_right hc1 (le_of_lt hlogX_pos)
        exact le_trans (Real.exp_le_exp.mpr (by linarith)) (htail_exp (Real.log (X : ℝ)) (by linarith))
      have hprob_le : probDyadicOddMod3 X 0 0 (fun N => S_cap < (syracuseVals u N).sum) ≤
          (((2 ^ u : ℕ) : ℝ) + 34) * K_tail * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        have h1 := (abs_le.mp hbase).2
        have h2 := mul_le_mul_of_nonneg_left h34_le (show (0 : ℝ) ≤ ((2 ^ u : ℕ) : ℝ) by positivity)
        linarith
      have hdyad_card_le : ((dyadicOddMod3 X 0 0).card : ℝ) ≤ (X : ℝ) := by
        have hsub : dyadicOddMod3 X 0 0 ⊆ Finset.Ioc (X / 2) X := Finset.filter_subset _ _
        have hle : (dyadicOddMod3 X 0 0).card ≤ X := by
          calc
            (dyadicOddMod3 X 0 0).card ≤ (Finset.Ioc (X / 2) X).card := Finset.card_le_card hsub
            _ = X - X / 2 := Nat.card_Ioc _ _
            _ ≤ X := Nat.sub_le X _
        exact_mod_cast hle
      have hdyad_pos : (0 : ℝ) < ((dyadicOddMod3 X 0 0).card : ℝ) := by
        have h8 : 8 * 3 ^ 0 ≤ X := by
          have : 8 * 1 ≤ 8 * a := Nat.mul_le_mul_left 8 ha1; omega
        exact Nat.cast_pos.mpr (card_dyadicOddMod3_pos h8 0)
      unfold probDyadicOddMod3 at hprob_le
      have hnum_le := (div_le_iff₀ hdyad_pos).mp hprob_le
      have hcard_le1' : (D_tail.card : ℝ) ≤
          (((2 ^ u : ℕ) : ℝ) + 34) * K_tail * (Real.log (X : ℝ)) ^ (-(A : ℝ)) * ((dyadicOddMod3 X 0 0).card : ℝ) := by
        refine le_trans hcard_le1 (le_trans (le_of_eq ?_) hnum_le)
        congr 2; ext N; simp
      have hmul_le := mul_le_mul_of_nonneg_left hdyad_card_le
        (show 0 ≤ (((2 ^ u : ℕ) : ℝ) + 34) * K_tail * (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      linarith
    -- Step 2: Partition `D_ap \ D_tail` by `as ∈ valTuplesLe u S_cap` and sum `ap_single_cylinder_card_approx` + `tv_fixed_horizon_dyadicOddMod3`!
    set D_good : Finset ℕ := D_ap.filter (fun N => (syracuseVals u N).sum ≤ S_cap)
    set Fiber : List ℕ → Finset ℕ := fun as => D_ap.filter (fun N => syracuseVals u N = as)
    have hD_part : D_ap = D_good ∪ D_tail ∧ Disjoint D_good D_tail := by
      constructor
      · ext N; simp only [D_good, D_tail, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hN
          by_cases hle : (syracuseVals u N).sum ≤ S_cap
          · exact Or.inl ⟨hN, hle⟩
          · exact Or.inr ⟨hN, by omega⟩
        · rintro (⟨hN, _⟩ | ⟨hN, _⟩) <;> exact hN
      · rw [Finset.disjoint_left]; intro N h1 h2
        simp only [D_good, D_tail, Finset.mem_filter] at h1 h2; omega
    have hgood_part : D_good = (valTuplesLe u S_cap).biUnion Fiber ∧
        Set.PairwiseDisjoint (↑(valTuplesLe u S_cap) : Set (List ℕ)) Fiber := by
      constructor
      · ext N; simp only [D_good, Fiber, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨hNap, hle⟩
          exact ⟨syracuseVals u N, syracuseVals_mem_valTuplesLe (hap_odd_all N hNap) hle, hNap, rfl⟩
        · rintro ⟨as, has, hNap, hvals⟩
          exact ⟨hNap, hvals ▸ (mem_valTuplesLe_props has).2.2⟩
      · intro as₁ _ as₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro N h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hfiber_err : ∀ as ∈ valTuplesLe u S_cap,
        |(((Fiber as).filter (fun N => E_out (syracuseIter u N))).card : ℝ) - p_law * ((Fiber as).card : ℝ)| ≤
          K_tv * (1 - δ / 5) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) * ((Fiber as).card : ℝ) +
          (2 + K_tv) * ((3 ^ u + 1 : ℕ) : ℝ) := by
      intro as has
      by_cases hne : (Fiber as).Nonempty
      · obtain ⟨hlen, hpos_as, hsum_le⟩ := mem_valTuplesLe_props has
        set Y_nat := ⌊targetScale u as.sum X⌋₊
        set Z' := apTargetMod3 u v b as
        set D_y := dyadicOddMod3 Y_nat (u + v) Z'
        have happ_E :
            |(((Fiber as).filter (fun N => E_out (syracuseIter u N))).card : ℝ) -
                ((D_y.filter E_out).card : ℝ)| ≤ ((3 ^ u + 1 : ℕ) : ℝ) := by
          have h := ap_single_cylinder_card_approx hu hb hX1 hlen hpos_as hne E_out
          dsimp only at h
          exact h
        have happ_T : |((Fiber as).card : ℝ) - (D_y.card : ℝ)| ≤ ((3 ^ u + 1 : ℕ) : ℝ) := by
          have h := ap_single_cylinder_card_approx hu hb hX1 hlen hpos_as hne (fun _ => True)
          dsimp only at h
          refine le_trans (le_of_eq ?_) h
          congr 2
          · congr 2; ext N; simp [Fiber, D_ap, a]
          · congr 2; ext N; simp [D_y, Y_nat, Z']
        -- Scale lower bound `log Y_nat ≥ (1 - δ / 5) * log X`.
        have hYS_pos : 0 < targetScale u as.sum X := by unfold targetScale; positivity
        have hlogYS_ge : (1 - δ / 10) * Real.log (X : ℝ) ≤ Real.log (targetScale u as.sum X) := by
          unfold targetScale
          rw [Real.log_mul (by positivity) (ne_of_gt hX_pos), Real.log_div (by positivity) (by positivity),
            Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow]
          have hS_le : (as.sum : ℝ) * Real.log 2 ≤ (δ / 10) * Real.log (X : ℝ) := by
            have hfl : (S_cap : ℝ) ≤ (δ / 10) * Real.log (X : ℝ) / Real.log 2 := Nat.floor_le (by positivity)
            have h1 : (as.sum : ℝ) ≤ (S_cap : ℝ) := by exact_mod_cast hsum_le
            have h2 := mul_le_mul_of_nonneg_right (le_trans h1 hfl) (le_of_lt log_two_pos_tv)
            rwa [div_mul_cancel₀ _ (ne_of_gt log_two_pos_tv)] at h2
          have h3_nn : 0 ≤ (u : ℝ) * Real.log 3 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
          linarith
        have hYS_ge_200 : (200 : ℝ) ≤ targetScale u as.sum X := by
          have h9 : (9 / 10 : ℝ) * Real.log (X : ℝ) ≤ (1 - δ / 10) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlogX_pos)
          have h1 : (200 : ℝ) ≤ Real.exp 360 := by have := Real.add_one_le_exp (360 : ℝ); linarith
          have h2 : Real.exp 360 ≤ targetScale u as.sum X := by
            have := Real.exp_le_exp.mpr (show (360 : ℝ) ≤ Real.log (targetScale u as.sum X) by linarith)
            rwa [Real.exp_log hYS_pos] at this
          linarith
        have hYnat_ge_100 : (100 : ℝ) ≤ (Y_nat : ℝ) := by
          have := Nat.lt_floor_add_one (targetScale u as.sum X); linarith
        have hYnat_ge2 : 2 ≤ Y_nat := by exact_mod_cast (show (2 : ℝ) ≤ (Y_nat : ℝ) by linarith)
        have hYnat_pos : (0 : ℝ) < (Y_nat : ℝ) := by linarith
        have hlogY_ge : (1 - δ / 5) * Real.log (X : ℝ) ≤ Real.log (Y_nat : ℝ) := by
          have hdiv : targetScale u as.sum X / (Y_nat : ℝ) ≤ 1 + 1 / 100 := by
            rw [div_le_iff₀ hYnat_pos]
            have := Nat.lt_floor_add_one (targetScale u as.sum X); linarith
          have hlog := Real.log_le_log (div_pos hYS_pos hYnat_pos) hdiv
          rw [Real.log_div (ne_of_gt hYS_pos) (ne_of_gt hYnat_pos)] at hlog
          have hle1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 100)
          have hδX : (100 : ℝ) ≤ δ * Real.log (X : ℝ) := by
            have := (div_le_iff₀ hδ_pos).mp hLδ; linarith
          linarith
        have hm_u_fl : m - u ≤ ⌊c' * Real.log (Y_nat : ℝ)⌋₊ := by
          apply Nat.le_floor
          have hmR : ((m - u : ℕ) : ℝ) ≤ c * Real.log (X : ℝ) := by
            have h1 : m - u ≤ m := Nat.sub_le m u
            exact le_trans (Nat.cast_le.mpr (le_trans h1 hm)) (Nat.floor_le (by positivity))
          have h1 : c ≤ c' * (1 - δ / 5) := by
            have hmul : c' * Real.log (4 / 3 : ℝ) = 1 - δ / 2 := by
              dsimp only [c']; field_simp [ne_of_gt log_four_thirds_pos_tv]
            have h2 : c * Real.log (4 / 3 : ℝ) = 1 - δ := by dsimp only [δ]; ring
            have h3 : 1 - δ ≤ (1 - δ / 2) * (1 - δ / 5) := by
              have hdiff : (1 - δ / 2) * (1 - δ / 5) - (1 - δ) = δ * (3 / 10 + δ / 10) := by ring
              have hnn : 0 ≤ δ * (3 / 10 + δ / 10) := by positivity
              linarith
            have h4 : c * Real.log (4 / 3 : ℝ) ≤ c' * (1 - δ / 5) * Real.log (4 / 3 : ℝ) := by
              rw [show c' * (1 - δ / 5) * Real.log (4 / 3 : ℝ) = (c' * Real.log (4 / 3 : ℝ)) * (1 - δ / 5) by ring,
                hmul, h2]
              exact h3
            exact le_of_mul_le_mul_right h4 log_four_thirds_pos_tv
          have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlogX_pos)
          have h3 := mul_le_mul_of_nonneg_left hlogY_ge (le_of_lt hc'_pos)
          linarith
        have huv_fl : u + v ≤ ⌊Real.sqrt (Real.log (Y_nat : ℝ))⌋₊ := by
          apply Nat.le_floor
          have h1 : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Y_nat : ℝ) := by
            have := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - δ / 5 by linarith) (le_of_lt hlogX_pos)
            linarith
          have h2 : ((u + v : ℕ) : ℝ) ^ 2 ≤ Real.log (Y_nat : ℝ) := by
            have h3 : ((u + v : ℕ) : ℝ) ≤ ((u + v + 1 : ℕ) : ℝ) := by exact_mod_cast (show u + v ≤ u + v + 1 by omega)
            have hsq : ((u + v : ℕ) : ℝ) ^ 2 ≤ ((u + v + 1 : ℕ) : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
            have h16 : (1 / 2 : ℝ) * (4 * ((u + v + 1 : ℕ) : ℝ)) ^ 2 = 8 * ((u + v + 1 : ℕ) : ℝ) ^ 2 := by ring
            have hsq_nn : (0 : ℝ) ≤ ((u + v + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
            linarith
          have hrt := Real.sqrt_le_sqrt h2
          rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at hrt
        have htv_y := htv hYnat_ge2 hm_u_fl huv_fl Z' E
        have h1δ5_pos : 0 < 1 - δ / 5 := by linarith
        have hrpow_y : (Real.log (Y_nat : ℝ)) ^ (-(A : ℝ)) ≤
            (1 - δ / 5) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
          have h := Real.rpow_le_rpow_of_nonpos (z := -(A : ℝ)) (by positivity) hlogY_ge
            (by linarith [Nat.cast_nonneg (α := ℝ) A])
          rwa [Real.mul_rpow (le_of_lt h1δ5_pos) (le_of_lt hlogX_pos)] at h
        have hε_y : K_tv * (Real.log (Y_nat : ℝ)) ^ (-(A : ℝ)) ≤
            K_tv * (1 - δ / 5) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hrpow_y (le_of_lt hK_tv_pos); linarith
        -- Also `K_tv * (1 - δ / 5)^(-A) * (log X)^(-A) ≤ K_tv` since `(1 - δ/5) * log X ≥ 1`!
        have hε_le_Ktv : K_tv * (1 - δ / 5) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ K_tv := by
          have hge1 : (1 : ℝ) ≤ (1 - δ / 5) * Real.log (X : ℝ) := by
            have := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - δ / 5 by linarith) (le_of_lt hlogX_pos)
            linarith
          have hr1 : ((1 - δ / 5) * Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ 1 := by
            have h := Real.rpow_le_rpow_of_nonpos (z := -(A : ℝ)) (by norm_num) hge1
              (by linarith [Nat.cast_nonneg (α := ℝ) A])
            rwa [Real.one_rpow] at h
          rw [Real.mul_rpow (le_of_lt h1δ5_pos) (le_of_lt hlogX_pos)] at hr1
          have := mul_le_mul_of_nonneg_left hr1 (le_of_lt hK_tv_pos)
          linarith
        -- Convert `htv_y` into cardinality form `|#(D_y ∩ E_out) - p_law * #D_y| ≤ ε_y * #D_y`.
        have hDy_err : |((D_y.filter E_out).card : ℝ) - p_law * (D_y.card : ℝ)| ≤
            K_tv * (1 - δ / 5) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) * (D_y.card : ℝ) := by
          by_cases hD0 : D_y.card = 0
          · have hf0 : (D_y.filter E_out).card = 0 :=
              Nat.eq_zero_of_le_zero (by rw [← hD0]; exact Finset.card_filter_le _ _)
            simp [hD0, hf0]
          · have hDpos : (0 : ℝ) < (D_y.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
            have hle := le_trans htv_y hε_y
            unfold probDyadicOddMod3 at hle
            have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hDpos)
            have hident :
                |((D_y.filter E_out).card : ℝ) / (D_y.card : ℝ) - p_law| * (D_y.card : ℝ) =
                |((D_y.filter E_out).card : ℝ) - p_law * (D_y.card : ℝ)| := by
              conv_lhs => arg 2; rw [← abs_of_pos hDpos]
              rw [← abs_mul, sub_mul, div_mul_cancel₀ _ (ne_of_gt hDpos)]
            exact hident ▸ hmul
        -- Combine `happ_E`, `hDy_err`, and `happ_T` via triangle inequality!
        have hDy_le_F : (D_y.card : ℝ) ≤ ((Fiber as).card : ℝ) + ((3 ^ u + 1 : ℕ) : ℝ) := by
          linarith [(abs_le.mp happ_T).1]
        have htri :
            |(((Fiber as).filter (fun N => E_out (syracuseIter u N))).card : ℝ) - p_law * ((Fiber as).card : ℝ)| ≤
              |(((Fiber as).filter (fun N => E_out (syracuseIter u N))).card : ℝ) - ((D_y.filter E_out).card : ℝ)| +
              |((D_y.filter E_out).card : ℝ) - p_law * (D_y.card : ℝ)| +
              p_law * |((D_y.card : ℝ) - ((Fiber as).card : ℝ))| := by
          have hrew :
              (((Fiber as).filter (fun N => E_out (syracuseIter u N))).card : ℝ) - p_law * ((Fiber as).card : ℝ) =
              ((((Fiber as).filter (fun N => E_out (syracuseIter u N))).card : ℝ) - ((D_y.filter E_out).card : ℝ)) +
              (((D_y.filter E_out).card : ℝ) - p_law * (D_y.card : ℝ)) +
              p_law * ((D_y.card : ℝ) - ((Fiber as).card : ℝ)) := by ring
          rw [hrew]
          have h1 := abs_add_le
            ((((Fiber as).filter (fun N => E_out (syracuseIter u N))).card : ℝ) - ((D_y.filter E_out).card : ℝ) +
              (((D_y.filter E_out).card : ℝ) - p_law * (D_y.card : ℝ)))
            (p_law * ((D_y.card : ℝ) - ((Fiber as).card : ℝ)))
          have h2 := abs_add_le
            ((((Fiber as).filter (fun N => E_out (syracuseIter u N))).card : ℝ) - ((D_y.filter E_out).card : ℝ))
            (((D_y.filter E_out).card : ℝ) - p_law * (D_y.card : ℝ))
          rw [abs_mul, abs_of_nonneg hp0] at h1
          linarith
        have h3_le : p_law * |(D_y.card : ℝ) - ((Fiber as).card : ℝ)| ≤ ((3 ^ u + 1 : ℕ) : ℝ) := by
          rw [abs_sub_comm]
          calc
            p_law * |((Fiber as).card : ℝ) - (D_y.card : ℝ)|
                ≤ 1 * ((3 ^ u + 1 : ℕ) : ℝ) := mul_le_mul hp1 happ_T (abs_nonneg _) (by norm_num)
            _ = ((3 ^ u + 1 : ℕ) : ℝ) := one_mul _
        have hDy_mul :
            K_tv * (1 - δ / 5) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) * (D_y.card : ℝ) ≤
              K_tv * (1 - δ / 5) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) * ((Fiber as).card : ℝ) +
              K_tv * ((3 ^ u + 1 : ℕ) : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hDy_le_F
            (show 0 ≤ K_tv * (1 - δ / 5) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
          have h2 := mul_le_mul_of_nonneg_right hε_le_Ktv (show (0 : ℝ) ≤ ((3 ^ u + 1 : ℕ) : ℝ) by positivity)
          linarith
        linarith
      · have hemp : Fiber as = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hemp]
        simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, abs_zero, zero_add]
        positivity
    -- Step 3: Sum `hfiber_err` over `as ∈ valTuplesLe u S_cap` and add `D_tail`!
    have hcard_D_ap : (D_ap.card : ℝ) = (D_tail.card : ℝ) + ∑ as ∈ valTuplesLe u S_cap, ((Fiber as).card : ℝ) := by
      have h1 : D_ap.card = D_good.card + D_tail.card := by
        rw [hD_part.1, Finset.card_union_of_disjoint hD_part.2]
      have h2 : D_good.card = ∑ as ∈ valTuplesLe u S_cap, (Fiber as).card := by
        rw [hgood_part.1, Finset.card_biUnion hgood_part.2]
      have hnat : D_ap.card = D_tail.card + ∑ as ∈ valTuplesLe u S_cap, (Fiber as).card := by omega
      exact_mod_cast hnat
    have hcard_D_ap_E : ((D_ap.filter (fun N => E_out (syracuseIter u N))).card : ℝ) =
        ((D_tail.filter (fun N => E_out (syracuseIter u N))).card : ℝ) +
          ∑ as ∈ valTuplesLe u S_cap, (((Fiber as).filter (fun N => E_out (syracuseIter u N))).card : ℝ) := by
      have h1 : (D_ap.filter (fun N => E_out (syracuseIter u N))).card =
          (D_good.filter (fun N => E_out (syracuseIter u N))).card +
            (D_tail.filter (fun N => E_out (syracuseIter u N))).card := by
        rw [hD_part.1, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hD_part.2)]
      have hpairE : Set.PairwiseDisjoint (↑(valTuplesLe u S_cap) : Set (List ℕ))
          (fun as => (Fiber as).filter (fun N => E_out (syracuseIter u N))) := by
        intro as₁ h₁ as₂ h₂ hne
        exact Finset.disjoint_filter_filter (hgood_part.2 h₁ h₂ hne)
      have h2 : (D_good.filter (fun N => E_out (syracuseIter u N))).card =
          ∑ as ∈ valTuplesLe u S_cap, ((Fiber as).filter (fun N => E_out (syracuseIter u N))).card := by
        rw [hgood_part.1, Finset.filter_biUnion, Finset.card_biUnion hpairE]
      have hnat : (D_ap.filter (fun N => E_out (syracuseIter u N))).card =
          (D_tail.filter (fun N => E_out (syracuseIter u N))).card +
            ∑ as ∈ valTuplesLe u S_cap, ((Fiber as).filter (fun N => E_out (syracuseIter u N))).card := by omega
      exact_mod_cast hnat
    have hnum_total :
        |((D_ap.filter (fun N => E_out (syracuseIter u N))).card : ℝ) - p_law * (D_ap.card : ℝ)| ≤
          K_tv * (1 - δ / 5) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) * (D_ap.card : ℝ) +
          ((valTuplesLe u S_cap).card : ℝ) * ((2 + K_tv) * ((3 ^ u + 1 : ℕ) : ℝ)) +
          (D_tail.card : ℝ) := by
      rw [hcard_D_ap_E, hcard_D_ap]
      have hrew :
          (((D_tail.filter (fun N => E_out (syracuseIter u N))).card : ℝ) +
              ∑ as ∈ valTuplesLe u S_cap, (((Fiber as).filter (fun N => E_out (syracuseIter u N))).card : ℝ)) -
            p_law * ((D_tail.card : ℝ) + ∑ as ∈ valTuplesLe u S_cap, ((Fiber as).card : ℝ)) =
          (((D_tail.filter (fun N => E_out (syracuseIter u N))).card : ℝ) - p_law * (D_tail.card : ℝ)) +
            ∑ as ∈ valTuplesLe u S_cap,
              ((((Fiber as).filter (fun N => E_out (syracuseIter u N))).card : ℝ) - p_law * ((Fiber as).card : ℝ)) := by
        rw [mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring
      rw [hrew]
      have htail_abs : |((D_tail.filter (fun N => E_out (syracuseIter u N))).card : ℝ) - p_law * (D_tail.card : ℝ)| ≤
          (D_tail.card : ℝ) := by
        have hf_le : ((D_tail.filter (fun N => E_out (syracuseIter u N))).card : ℝ) ≤ (D_tail.card : ℝ) := by
          exact_mod_cast Finset.card_filter_le D_tail _
        have hf_nn : (0 : ℝ) ≤ ((D_tail.filter (fun N => E_out (syracuseIter u N))).card : ℝ) := Nat.cast_nonneg _
        have hp_le := mul_le_mul_of_nonneg_right hp1 (Nat.cast_nonneg (α := ℝ) D_tail.card)
        have hp_nn := mul_nonneg hp0 (Nat.cast_nonneg (α := ℝ) D_tail.card)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc
        |(((D_tail.filter (fun N => E_out (syracuseIter u N))).card : ℝ) - p_law * (D_tail.card : ℝ)) +
              ∑ as ∈ valTuplesLe u S_cap,
                ((((Fiber as).filter (fun N => E_out (syracuseIter u N))).card : ℝ) - p_law * ((Fiber as).card : ℝ))|
            ≤ |((D_tail.filter (fun N => E_out (syracuseIter u N))).card : ℝ) - p_law * (D_tail.card : ℝ)| +
              |∑ as ∈ valTuplesLe u S_cap,
                ((((Fiber as).filter (fun N => E_out (syracuseIter u N))).card : ℝ) - p_law * ((Fiber as).card : ℝ))| :=
              abs_add_le _ _
        _ ≤ (D_tail.card : ℝ) + ∑ as ∈ valTuplesLe u S_cap,
              |(((Fiber as).filter (fun N => E_out (syracuseIter u N))).card : ℝ) - p_law * ((Fiber as).card : ℝ)| :=
              add_le_add htail_abs (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ (D_tail.card : ℝ) + ∑ as ∈ valTuplesLe u S_cap,
              (K_tv * (1 - δ / 5) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) * ((Fiber as).card : ℝ) +
                (2 + K_tv) * ((3 ^ u + 1 : ℕ) : ℝ)) :=
              add_le_add le_rfl (Finset.sum_le_sum hfiber_err)
        _ = (D_tail.card : ℝ) +
              K_tv * (1 - δ / 5) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) *
                (∑ as ∈ valTuplesLe u S_cap, ((Fiber as).card : ℝ)) +
              ((valTuplesLe u S_cap).card : ℝ) * ((2 + K_tv) * ((3 ^ u + 1 : ℕ) : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ K_tv * (1 - δ / 5) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) *
              ((D_tail.card : ℝ) + ∑ as ∈ valTuplesLe u S_cap, ((Fiber as).card : ℝ)) +
            ((valTuplesLe u S_cap).card : ℝ) * ((2 + K_tv) * ((3 ^ u + 1 : ℕ) : ℝ)) +
            (D_tail.card : ℝ) := by
              have hnn : 0 ≤ K_tv * (1 - δ / 5) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) * (D_tail.card : ℝ) :=
                mul_nonneg
                  (mul_nonneg (mul_nonneg (le_of_lt hK_tv_pos) (Real.rpow_nonneg (by linarith) _))
                    (Real.rpow_nonneg (le_of_lt hlogX_pos) _))
                  (Nat.cast_nonneg _)
              linarith
    -- Step 4: Divide by `D_ap.card ≥ X / (4 a)` and bound the boundary & tail terms!
    have hdiv_total := div_le_div_of_nonneg_right hnum_total (le_of_lt hcard_ap_pos)
    have hlhs_eq :
        |((D_ap.filter (fun N => E_out (syracuseIter u N))).card : ℝ) - p_law * (D_ap.card : ℝ)| / (D_ap.card : ℝ) =
        |probDyadicAP X a b (fun N => E_out (syracuseIter u N)) - p_law| := by
      conv_lhs => arg 2; rw [← abs_of_pos hcard_ap_pos]
      rw [← abs_div, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hcard_ap_pos)]
      rfl
    have hbdy_term :
        ((valTuplesLe u S_cap).card : ℝ) * ((2 + K_tv) * ((3 ^ u + 1 : ℕ) : ℝ)) / (D_ap.card : ℝ) ≤
          4 * (a : ℝ) * (2 + K_tv) * ((3 ^ u + 1 : ℕ) : ℝ) * (2 ^ u : ℝ) * K_bdy * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hScap_le : (S_cap : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by
        have hfl : (S_cap : ℝ) ≤ (δ / 10) * Real.log (X : ℝ) / Real.log 2 := Nat.floor_le (by positivity)
        have hl2 := log_two_bounds_tv.1
        have h1 : (δ / 10) / Real.log 2 ≤ 1 := by
          rw [div_le_one log_two_pos_tv]; linarith
        have h2 : (δ / 10) * Real.log (X : ℝ) / Real.log 2 = ((δ / 10) / Real.log 2) * Real.log (X : ℝ) := by ring
        have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlogX_pos)
        linarith
      have hcard_tup : ((valTuplesLe u S_cap).card : ℝ) ≤ (2 ^ u : ℝ) * (Real.log (X : ℝ)) ^ (u : ℕ) := by
        have h1 : ((valTuplesLe u S_cap).card : ℝ) ≤ (((S_cap + 1) ^ u : ℕ) : ℝ) := by
          exact_mod_cast card_valTuplesLe u S_cap
        rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one] at h1
        have h2 := pow_le_pow_left₀ (by positivity) hScap_le u
        rw [mul_pow] at h2
        exact le_trans h1 h2
      have hX_inv : (Real.log (X : ℝ)) ^ (u : ℕ) / (X : ℝ) ≤ K_bdy * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        have h1 : (1 : ℝ) / (X : ℝ) ≤ K_bdy * (Real.log (X : ℝ)) ^ (-((A + u : ℕ) : ℝ)) := by
          have hexp := hbdy_exp (Real.log (X : ℝ)) (by linarith)
          rw [one_mul, Real.exp_neg, Real.exp_log hX_pos, ← one_div] at hexp
          exact hexp
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (Real.log (X : ℝ)) ^ (u : ℕ) by positivity)
        have hpow : (Real.log (X : ℝ)) ^ (u : ℕ) * (Real.log (X : ℝ)) ^ (-((A + u : ℕ) : ℝ)) =
            (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hlogX_pos]
          congr 1; push_cast; ring
        have hrhs : (Real.log (X : ℝ)) ^ (u : ℕ) * (K_bdy * (Real.log (X : ℝ)) ^ (-((A + u : ℕ) : ℝ))) =
            K_bdy * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by rw [← mul_assoc, mul_comm _ K_bdy, mul_assoc, hpow]
        have hlhs : (Real.log (X : ℝ)) ^ (u : ℕ) * (1 / (X : ℝ)) = (Real.log (X : ℝ)) ^ (u : ℕ) / (X : ℝ) := by ring
        linarith
      calc
        ((valTuplesLe u S_cap).card : ℝ) * ((2 + K_tv) * ((3 ^ u + 1 : ℕ) : ℝ)) / (D_ap.card : ℝ)
            ≤ ((2 ^ u : ℝ) * (Real.log (X : ℝ)) ^ (u : ℕ)) * ((2 + K_tv) * ((3 ^ u + 1 : ℕ) : ℝ)) /
                ((X : ℝ) / (4 * (a : ℝ))) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right hcard_tup (by positivity)) (by positivity) hcard_ap_lo
        _ = (4 * (a : ℝ) * (2 + K_tv) * ((3 ^ u + 1 : ℕ) : ℝ) * (2 ^ u : ℝ)) *
              ((Real.log (X : ℝ)) ^ (u : ℕ) / (X : ℝ)) := by
              have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
              field_simp [ne_of_gt ha_pos, ne_of_gt hX_pos]
        _ ≤ (4 * (a : ℝ) * (2 + K_tv) * ((3 ^ u + 1 : ℕ) : ℝ) * (2 ^ u : ℝ)) *
              (K_bdy * (Real.log (X : ℝ)) ^ (-(A : ℝ))) :=
              mul_le_mul_of_nonneg_left hX_inv (by positivity)
        _ = 4 * (a : ℝ) * (2 + K_tv) * ((3 ^ u + 1 : ℕ) : ℝ) * (2 ^ u : ℝ) * K_bdy *
              (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by ring
    have htail_term :
        (D_tail.card : ℝ) / (D_ap.card : ℝ) ≤
          4 * (a : ℝ) * (((2 ^ u : ℕ) : ℝ) + 34) * K_tail * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      calc
        (D_tail.card : ℝ) / (D_ap.card : ℝ)
            ≤ ((((2 ^ u : ℕ) : ℝ) + 34) * K_tail * (Real.log (X : ℝ)) ^ (-(A : ℝ)) * (X : ℝ)) /
                ((X : ℝ) / (4 * (a : ℝ))) :=
              div_le_div₀ (by positivity) htail_card (by positivity) hcard_ap_lo
        _ = 4 * (a : ℝ) * (((2 ^ u : ℕ) : ℝ) + 34) * K_tail * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
              field_simp [ne_of_gt hX_pos]
    have hsplit_div :
        (K_tv * (1 - δ / 5) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) * (D_ap.card : ℝ) +
            ((valTuplesLe u S_cap).card : ℝ) * ((2 + K_tv) * ((3 ^ u + 1 : ℕ) : ℝ)) +
            (D_tail.card : ℝ)) / (D_ap.card : ℝ) =
          K_tv * (1 - δ / 5) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) +
          ((valTuplesLe u S_cap).card : ℝ) * ((2 + K_tv) * ((3 ^ u + 1 : ℕ) : ℝ)) / (D_ap.card : ℝ) +
          (D_tail.card : ℝ) / (D_ap.card : ℝ) := by
      rw [add_div, add_div, mul_div_cancel_right₀ _ (ne_of_gt hcard_ap_pos)]
    have hK_le : K_main * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    dsimp only [K_main] at hK_le
    linarith
  · have hlt : Real.log (X : ℝ) < L_thr := not_le.mp hlarge
    have habs_le1 : |probDyadicAP X a b (fun N => E (syracuseVals (m - u) (syracuseIter u N)).sum) -
        syrSumLaw (m - u) E| ≤ 1 := by
      have hp0 := probDyadicAP_nonneg X a b (fun N => E (syracuseVals (m - u) (syracuseIter u N)).sum)
      have hp1 := probDyadicAP_le_one X a b (fun N => E (syracuseVals (m - u) (syracuseIter u N)).sum)
      have hq0 := syrSumLaw_nonneg (m - u) E
      have hq1 := syrSumLaw_le_one (m - u) E
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hone_le : (1 : ℝ) ≤ L_thr ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow := Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rw [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hK_le := mul_le_mul_of_nonneg_right (le_max_left (L_thr ^ (A : ℝ)) K_main)
      (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
    linarith

/-- **Full `[1, X]` `2^u 3^v`-AP Post-`u` Tail TV Coupling (`tv_fixed_horizon_ap_two_three_pow`) — Report S Fix 3**:
For EVERY `u ≥ 1`, `v, b : ℕ` (`Odd b`), `A ≥ 1`, and `0 < c < 1 / log(4/3)`, the post-`u` valuation sum
`S_{m - u}(S^u(N))` on `apIcc X (2^u * 3^v) b` couples in total variation to `syrSumLaw (m - u)` with
superpolynomial error `O_{u, v, c, A}((log X)^(-A))`. -/
theorem tv_fixed_horizon_ap_two_three_pow (A u v b : ℕ) (hA : 1 ≤ A) (hu : 1 ≤ u) (hb : Odd b)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → u ≤ m → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ E : ℕ → Prop,
          |probApIcc X (2 ^ u * 3 ^ v) b (fun N => E (syracuseVals (m - u) (syracuseIter u N)).sum) -
            syrSumLaw (m - u) E| ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set a : ℕ := 2 ^ u * 3 ^ v
  have ha1 : 1 ≤ a := by dsimp only [a]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith
  set η : ℝ := 1 - c / c'
  have hη_pos : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one hc'_pos]; exact hc'_gt
  have hη_lt1 : η < 1 := by dsimp only [η]; have : 0 < c / c' := div_pos hc0 hc'_pos; linarith
  obtain ⟨K_dy, hK_dy_pos, hdy⟩ := tv_fixed_horizon_dyadicAP_two_three_pow A u v b hA hu hb hc'_pos hc'_lt
  set L_sh : ℝ := max 400 (max ((16 * (A : ℝ) / η) ^ (4 : ℕ)) (2 * Real.log ((4 * a : ℕ) : ℝ) + 10))
  have hL_sh_pos : 0 < L_sh := by have : 400 ≤ L_sh := le_max_left _ _; linarith
  set K : ℝ := max (L_sh ^ (A : ℝ)) (K_dy * (1 - η / 2) ^ (-(A : ℝ)) + 4)
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_sh_pos _) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {X m} hX2 hum hm E => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_sh ≤ Real.log (X : ℝ)
  · have hL400 : 400 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlarge
    have hLη : (16 * (A : ℝ) / η) ^ (4 : ℕ) ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
    have hLa : 2 * Real.log ((4 * a : ℕ) : ℝ) + 10 ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlarge
    set K_sh : ℕ := ⌊(A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1
    have hKsh_log2_ge : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (K_sh : ℝ) * Real.log 2 := by
      have hfl := Nat.lt_floor_add_one ((A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2)
      have h1 : (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 ≤ (K_sh : ℝ) := by
        dsimp only [K_sh]; push_cast; linarith
      have := (div_le_iff₀ log_two_pos_tv).mp h1; linarith
    have hKsh_log2_le : (K_sh : ℝ) * Real.log 2 + 2 ≤ (η / 2) * Real.log (X : ℝ) := by
      have hloglog : Real.log (Real.log (X : ℝ)) ≤ 4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) :=
        log_le_rpow_quarter_tv (by linarith)
      have hq : 16 * (A : ℝ) / η ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hLη (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
        exact h
      have h16A : 16 * (A : ℝ) ≤ η * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
        have := (div_le_iff₀ hη_pos).mp hq; linarith
      have hA_term : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (η / 4) * Real.log (X : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hloglog (Nat.cast_nonneg A)
        have h2 : (A : ℝ) * (4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) =
            (1 / 4 : ℝ) * (16 * (A : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by ring
        have h3 : (1 / 4 : ℝ) * (16 * (A : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤
            (1 / 4 : ℝ) * (η * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
          have := mul_le_mul_of_nonneg_left h16A (by norm_num : (0 : ℝ) ≤ 1 / 4)
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have hhalf : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (X : ℝ) := by
          rw [← Real.rpow_add hlogX_pos]
          calc
            (Real.log (X : ℝ)) ^ (1 / 4 + 1 / 4 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = Real.log (X : ℝ) := Real.rpow_one _
        have h4 : (1 / 4 : ℝ) * (η * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤
            (η / 4) * Real.log (X : ℝ) := by
          have := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ η / 4 by positivity); linarith
        linarith
      have hK_fl : ((⌊(A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ : ℕ) : ℝ) ≤
          (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 := Nat.floor_le (by
            have : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg (by linarith); positivity)
      have hK_mul : (K_sh : ℝ) * Real.log 2 ≤ (A : ℝ) * Real.log (Real.log (X : ℝ)) + Real.log 2 := by
        have h1 := mul_le_mul_of_nonneg_right hK_fl (le_of_lt log_two_pos_tv)
        rw [div_mul_cancel₀ _ (ne_of_gt log_two_pos_tv)] at h1
        dsimp only [K_sh]; push_cast; linarith
      have hηX : 16 ≤ η * Real.log (X : ℝ) := by
        have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
        have hle1 : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (X : ℝ) := by
          calc
            (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = Real.log (X : ℝ) := Real.rpow_one _
        have := mul_le_mul_of_nonneg_left hle1 (le_of_lt hη_pos)
        linarith
      linarith [log_two_bounds_tv.2]
    have h1η2_pos : 0 < 1 - η / 2 := by linarith
    have hshells : ∀ k < K_sh,
        |probDyadicAP (X / 2 ^ k) a b (fun N => E (syracuseVals (m - u) (syracuseIter u N)).sum) -
          syrSumLaw (m - u) E| ≤ K_dy * (1 - η / 2) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      intro k hk
      set Xk := X / 2 ^ k
      have hk_log2 : (k : ℝ) * Real.log 2 ≤ (K_sh : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hk)) (le_of_lt log_two_pos_tv)
      have hdiv_ge : (X : ℝ) / ((2 ^ k : ℕ) : ℝ) - 1 ≤ (Xk : ℝ) := by
        have hnat : X < 2 ^ k * (Xk + 1) := by
          dsimp only [Xk]; have := Nat.lt_div_mul_add (a := X) (b := 2 ^ k) (by positivity)
          linarith [Nat.mul_comm (X / 2 ^ k) (2 ^ k)]
        have hR : (X : ℝ) < ((2 ^ k : ℕ) : ℝ) * ((Xk : ℝ) + 1) := by exact_mod_cast hnat
        have hlt : (X : ℝ) / ((2 ^ k : ℕ) : ℝ) < (Xk : ℝ) + 1 :=
          (div_lt_iff₀ (show (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) by positivity)).mpr (by linarith)
        linarith
      have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ Real.exp ((η / 2) * Real.log (X : ℝ) - 2) := by
        have hcast : ((2 ^ k : ℕ) : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [hcast]; exact Real.exp_le_exp.mpr (by linarith)
      have hratio_ge : Real.exp ((1 - η / 2) * Real.log (X : ℝ) + 2) ≤ (X : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        calc
          Real.exp ((1 - η / 2) * Real.log (X : ℝ) + 2) * ((2 ^ k : ℕ) : ℝ)
              ≤ Real.exp ((1 - η / 2) * Real.log (X : ℝ) + 2) * Real.exp ((η / 2) * Real.log (X : ℝ) - 2) :=
                mul_le_mul_of_nonneg_left h2k_le (le_of_lt (Real.exp_pos _))
          _ = Real.exp (Real.log (X : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          _ = (X : ℝ) := Real.exp_log hX_pos
      have hXk_ge : Real.exp ((1 - η / 2) * Real.log (X : ℝ)) ≤ (Xk : ℝ) := by
        have hexp2 : (2 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
        have he1 : (1 : ℝ) ≤ Real.exp ((1 - η / 2) * Real.log (X : ℝ)) := Real.one_le_exp (by positivity)
        have hmul : Real.exp ((1 - η / 2) * Real.log (X : ℝ) + 2) =
            Real.exp ((1 - η / 2) * Real.log (X : ℝ)) * Real.exp 2 := Real.exp_add _ _
        nlinarith
      have hXk_ge2 : 2 ≤ Xk := by
        have hhalf : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ (1 - η / 2) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlogX_pos)
        have h1 : (2 : ℝ) ≤ Real.exp ((1 - η / 2) * Real.log (X : ℝ)) := by
          have := Real.add_one_le_exp ((1 - η / 2) * Real.log (X : ℝ)); linarith
        have h2 : (2 : ℝ) ≤ (Xk : ℝ) := by linarith
        exact_mod_cast h2
      have hlogXk_ge : (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log (Xk : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos _) hXk_ge; rwa [Real.log_exp] at h
      have hm_le_c' : m ≤ ⌊c' * Real.log (Xk : ℝ)⌋₊ := by
        apply Nat.le_floor
        have hmR : (m : ℝ) ≤ c * Real.log (X : ℝ) :=
          le_trans (Nat.cast_le.mpr hm) (Nat.floor_le (by positivity))
        have hc_eq : c = (1 - η) * c' := by dsimp only [η]; field_simp [ne_of_gt hc'_pos]; ring
        have h1 : (1 - η) * Real.log (X : ℝ) ≤ (1 - η / 2) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlogX_pos)
        have h2 := mul_le_mul_of_nonneg_left (le_trans h1 hlogXk_ge) (le_of_lt hc'_pos)
        rw [hc_eq] at hmR; linarith
      have hres := hdy hXk_ge2 hum hm_le_c' E
      have hrpow : (Real.log (Xk : ℝ)) ^ (-(A : ℝ)) ≤
          ((1 - η / 2) * Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlogXk_ge (by linarith [Nat.cast_nonneg (α := ℝ) A])
      rw [Real.mul_rpow (le_of_lt h1η2_pos) (le_of_lt hlogX_pos)] at hrpow
      have := mul_le_mul_of_nonneg_left hrpow (le_of_lt hK_dy_pos)
      linarith
    -- Core fraction `card(apIcc (X / 2^K_sh) a b) / card(apIcc X a b) ≤ 4 * (log X)^(-A)`.
    have hX_ge_4a_2K : 4 * (a : ℝ) * ((2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) := by
      have h2K_le : ((2 ^ K_sh : ℕ) : ℝ) ≤ Real.exp ((η / 2) * Real.log (X : ℝ) - 2) := by
        have hcast : ((2 ^ K_sh : ℕ) : ℝ) = Real.exp ((K_sh : ℝ) * Real.log 2) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [hcast]; exact Real.exp_le_exp.mpr (by linarith)
      have h4a_exp : 4 * (a : ℝ) = Real.exp (Real.log ((4 * a : ℕ) : ℝ)) := by
        rw [Real.exp_log (by positivity)]; push_cast; rfl
      have hhalf : (η / 2) * Real.log (X : ℝ) ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlogX_pos)
      calc
        4 * (a : ℝ) * ((2 ^ K_sh : ℕ) : ℝ)
            ≤ Real.exp (Real.log ((4 * a : ℕ) : ℝ)) * Real.exp ((η / 2) * Real.log (X : ℝ) - 2) := by
              rw [← h4a_exp]; exact mul_le_mul_of_nonneg_left h2K_le (by positivity)
        _ = Real.exp (Real.log ((4 * a : ℕ) : ℝ) + ((η / 2) * Real.log (X : ℝ) - 2)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (Real.log (X : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (X : ℝ) := Real.exp_log hX_pos
    have hcard_ap_lo : (X : ℝ) / (2 * (a : ℝ)) ≤ ((apIcc X a b).card : ℝ) := by
      have h := (card_apIcc_bounds ha1 X b).1
      have h2K_ge1 : (1 : ℝ) ≤ ((2 ^ K_sh : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow K_sh 2 (by norm_num)
      have h4a : 4 * (a : ℝ) ≤ (X : ℝ) := by
        have := mul_le_mul_of_nonneg_left h2K_ge1 (show (0 : ℝ) ≤ 4 * (a : ℝ) by positivity); linarith
      have h1 : (1 : ℝ) ≤ (X : ℝ) / (2 * (a : ℝ)) := by rw [one_le_div (by positivity)]; linarith
      have h2 : (X : ℝ) / (a : ℝ) = 2 * ((X : ℝ) / (2 * (a : ℝ))) := by ring
      linarith
    have hcard_ap_pos : 0 < (apIcc X a b).card := by
      have hpos : (0 : ℝ) < ((apIcc X a b).card : ℝ) := lt_of_lt_of_le (by positivity) hcard_ap_lo
      exact_mod_cast hpos
    have hcore_le : ((apIcc (X / 2 ^ K_sh) a b).card : ℝ) / ((apIcc X a b).card : ℝ) ≤
        4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have h2K_ge : (Real.log (X : ℝ)) ^ (A : ℝ) ≤ ((2 ^ K_sh : ℕ) : ℝ) := by
        have hcast : ((2 ^ K_sh : ℕ) : ℝ) = Real.exp ((K_sh : ℝ) * Real.log 2) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [hcast, Real.rpow_def_of_pos hlogX_pos]
        exact Real.exp_le_exp.mpr (by linarith)
      have hnum_le : ((apIcc (X / 2 ^ K_sh) a b).card : ℝ) ≤ 2 * (X : ℝ) / ((a : ℝ) * ((2 ^ K_sh : ℕ) : ℝ)) := by
        have h := (card_apIcc_bounds ha1 (X / 2 ^ K_sh) b).2
        have hdiv : ((X / 2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          have : X / 2 ^ K_sh * 2 ^ K_sh ≤ X := Nat.div_mul_le_self X (2 ^ K_sh)
          exact_mod_cast this
        have h1 : ((X / 2 ^ K_sh : ℕ) : ℝ) / (a : ℝ) ≤ (X : ℝ) / ((a : ℝ) * ((2 ^ K_sh : ℕ) : ℝ)) := by
          rw [show (X : ℝ) / ((a : ℝ) * ((2 ^ K_sh : ℕ) : ℝ)) = ((X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ)) / (a : ℝ) by ring]
          exact div_le_div_of_nonneg_right hdiv (by positivity)
        have h2 : (1 : ℝ) ≤ (X : ℝ) / ((a : ℝ) * ((2 ^ K_sh : ℕ) : ℝ)) := by
          rw [one_le_div (by positivity)]; linarith
        have h2eq : 2 * (X : ℝ) / ((a : ℝ) * ((2 ^ K_sh : ℕ) : ℝ)) =
            (X : ℝ) / ((a : ℝ) * ((2 ^ K_sh : ℕ) : ℝ)) + (X : ℝ) / ((a : ℝ) * ((2 ^ K_sh : ℕ) : ℝ)) := by ring
        linarith
      have hinv : 1 / ((2 ^ K_sh : ℕ) : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hlogX_pos), one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlogX_pos _) h2K_ge
      calc
        ((apIcc (X / 2 ^ K_sh) a b).card : ℝ) / ((apIcc X a b).card : ℝ)
            ≤ (2 * (X : ℝ) / ((a : ℝ) * ((2 ^ K_sh : ℕ) : ℝ))) / ((X : ℝ) / (2 * (a : ℝ))) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hcard_ap_lo
        _ = 4 * (1 / ((2 ^ K_sh : ℕ) : ℝ)) := by field_simp [ne_of_gt hX_pos]; norm_num
        _ ≤ 4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_left hinv (by norm_num)
    have hlift := probApIcc_sub_le_of_dyadic hcard_ap_pos
      (fun N => E (syracuseVals (m - u) (syracuseIter u N)).sum)
      (syrSumLaw_nonneg _ _) (syrSumLaw_le_one _ _) (by positivity) hshells
    have hK_le : (K_dy * (1 - η / 2) ^ (-(A : ℝ)) + 4) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤
        K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  · have hlt : Real.log (X : ℝ) < L_sh := not_le.mp hlarge
    have habs_le1 : |probApIcc X a b (fun N => E (syracuseVals (m - u) (syracuseIter u N)).sum) -
        syrSumLaw (m - u) E| ≤ 1 := by
      have hp0 := probApIcc_nonneg X a b (fun N => E (syracuseVals (m - u) (syracuseIter u N)).sum)
      have hp1 := probApIcc_le_one X a b (fun N => E (syracuseVals (m - u) (syracuseIter u N)).sum)
      have hq0 := syrSumLaw_nonneg (m - u) E
      have hq1 := syrSumLaw_le_one (m - u) E
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hone_le : (1 : ℝ) ≤ L_sh ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow := Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rw [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hK_le := mul_le_mul_of_nonneg_right (le_max_left (L_sh ^ (A : ℝ)) (K_dy * (1 - η / 2) ^ (-(A : ℝ)) + 4))
      (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
    linarith

end LogOrbitAndLifts
