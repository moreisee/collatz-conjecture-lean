module

public import Collatz.CollatzDonskerReflection

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Unconditional Collatz Asymmetric Joint `(min, max)` Strip Exit Law & Feller (1951) Brownian Range Law

This module builds directly on `Collatz.CollatzDonskerReflection` to establish TWO fundamental
joint-extremal Brownian invariance principles for the Collatz dynamics — unconditionally across
Syracuse odd orbits (`oddIcc X`), Compressed Collatz orbits on ALL `[1, X]` (`probIcc X`), and
Standard Collatz orbits on ALL `[1, X]` (`probIcc X`), completely elementary with zero infinite
series, zero abstract measure machinery, and zero smoothing:

1. **§1. Exact Asymmetric Two-Sided SSRW Reflection & Elementary `bmStripCDF a b`**:
   - Exact finite inclusion-exclusion & reflection formula for arbitrary asymmetric strip `(-A, B)`
     (`A, B ≥ 1`, `L = A + B`):
     - `ssrw_asymmetric_reflection_max`:
       `P(∀ k ≤ N, -A < W_k < B) = 1 + ∑_{r=1}^N (-1)^r [P(M_N ≥ B + (r-1)L) + P(M_N ≥ A + (r-1)L)]`.
     - `ssrw_asymmetric_two_sided_reflection`:
       `P(∀ k ≤ N, -A < W_k < B) = ∑_{k=-N}^N [P(2kL - A < W_N < 2kL + B) - P(2kL + B < W_N < 2kL + B + L)]`.
   - Zero-infinite-series order-theoretic `bmStripCDF a b` via strictly-alternating finite prefix
     sums `bmStripCDFTrunc a b R` (`bmStripTerm_strictAnti`, `bmStripCDF_sandwich`), exact diagonal
     reduction `bmStripCDF_diag_eq_bmSupCDF`, exact SSRW convergence `ssrw_asymmetric_strip_tendsto`,
     and global `1`-Lipschitz regularity in both `a` and `b`.

2. **§2. Exact Feller (1951) Discrete & Continuous Range CDF (`bmRangeCDF z`)**:
   - Exact finite telescoping identity (`ssrw_range_eq_telescope`) and 1-line triangular-tent formula
     (`ssrw_range_eq_tent_sum`) for `P(∀ i j ≤ N, W_i - W_j < L)`.
   - Zero-infinite-series order-theoretic Feller (1951) range CDF `bmRangeCDF z` from
     `1 - 8 ∑_{k=1}^M (-1)^{k-1} k (1 - Φ(k z))` past threshold `⌈1 / z⌉₊ + 1` (strict alternation
     proved via elementary Mills ratio `1 - Φ(x) < φ(x) / x`), exact SSRW convergence
     `ssrw_range_tendsto`, monotonicity, local Lipschitzness, and global uniform continuity.

3. **§3. `IsCoordInterval` Verification & Zero-Smoothing Lindeberg Grid Transfer**:
   - Exact coordinate-interval characterizations `isCoordInterval_asymmetric_strip` and
     `isCoordInterval_range`, plus Lindeberg invariance transfer from `ssrwGridProb` to `syrGridProb`.

4. **§4. Unconditional Syracuse, Compressed, & Standard Collatz Strip & Range Laws**:
   - Syracuse (`oddIcc X`, `0 < c < 1 / log(4/3)`): `syracuse_asymmetric_strip_clt`, `syracuse_range_clt`.
   - Compressed (`probIcc X`, `0 < c_T < 2 / log(4/3)`): `compressed_asymmetric_strip_clt`, `compressed_range_clt`.
   - Standard (`probIcc X`, `0 < c_C < 3 / log(4/3)`): `standard_asymmetric_strip_clt`, `standard_range_clt`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

/-! ## §1. Exact Asymmetric Two-Sided SSRW Reflection & Zero-Infinite-Series `bmStripCDF a b` -/

section AsymmetricStripAndBmStripCDF

/-! #### Elementary SSRW Discrete IVT & Reflection Utilities -/

private theorem ssrwPos_step_abs_le_one_rj {N : ℕ} (w : Fin N → Bool) {k : ℕ} (hk : k < N) :
    |ssrwPos (k + 1) w - ssrwPos k w| ≤ 1 := by
  rw [ssrwPos_succ hk w, add_sub_cancel_left]
  unfold ssrwStep; cases w ⟨k, hk⟩ <;> norm_num

private theorem ssrwPos_ivt_up_rj {N : ℕ} (w : Fin N → Bool) :
    ∀ {a b : ℕ} {y : ℤ}, a ≤ b → b ≤ N → ssrwPos a w ≤ y → y ≤ ssrwPos b w →
      ∃ t, a ≤ t ∧ t ≤ b ∧ ssrwPos t w = y := by
  intro a b y hab hbN hay hyb
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, le_antisymm hay hyb⟩
  | succ b hab ih =>
      by_cases hy : y ≤ ssrwPos b w
      · rcases ih (by omega) hy with ⟨t, hat, htb, hty⟩
        exact ⟨t, hat, by omega, hty⟩
      · have hstep := ssrwPos_step_abs_le_one_rj w (by omega : b < N)
        have hlt : ssrwPos b w < y := not_le.mp hy
        have hle : ssrwPos (b + 1) w - ssrwPos b w ≤ 1 := (abs_le.mp hstep).2
        exact ⟨b + 1, by omega, le_rfl, by omega⟩

private theorem ssrwPos_ivt_down_rj {N : ℕ} (w : Fin N → Bool) {a b : ℕ} {y : ℤ}
    (hab : a ≤ b) (hbN : b ≤ N) (hby : ssrwPos b w ≤ y) (hya : y ≤ ssrwPos a w) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ ssrwPos t w = y := by
  have h1 : ssrwPos a (fun i => !(w i)) ≤ -y := by rw [ssrwPos_neg]; omega
  have h2 : -y ≤ ssrwPos b (fun i => !(w i)) := by rw [ssrwPos_neg]; omega
  rcases ssrwPos_ivt_up_rj (fun i => !(w i)) hab hbN h1 h2 with ⟨t, hat, htb, ht⟩
  rw [ssrwPos_neg] at ht
  exact ⟨t, hat, htb, by omega⟩

private theorem ssrwReflectAt_invol_rj {N : ℕ} (τ : ℕ) (w : Fin N → Bool) :
    ssrwReflectAt τ (ssrwReflectAt τ w) = w := by
  ext i; unfold ssrwReflectAt; by_cases h : i.1 < τ <;> simp [h]

private theorem ssrwPos_reflectAt_le_rj {N : ℕ} {τ k : ℕ} (hk : k ≤ τ) (w : Fin N → Bool) :
    ssrwPos k (ssrwReflectAt τ w) = ssrwPos k w := by
  unfold ssrwPos
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i.1 < k := (Finset.mem_filter.mp hi).2
  unfold ssrwReflectAt; simp [show i.1 < τ by omega]

private theorem ssrwPos_reflectAt_ge_rj {N : ℕ} {τ k : ℕ} (hτk : τ ≤ k) (hkN : k ≤ N) (w : Fin N → Bool) :
    ssrwPos k (ssrwReflectAt τ w) = 2 * ssrwPos τ w - ssrwPos k w := by
  induction k, hτk using Nat.le_induction with
  | base => rw [ssrwPos_reflectAt_le_rj le_rfl]; ring
  | succ k hτk ih =>
      rw [ssrwPos_succ (by omega) (ssrwReflectAt τ w), ssrwPos_succ (by omega) w, ih (by omega)]
      have hnot : ¬ k < τ := by omega
      have hstep : ssrwStep (ssrwReflectAt τ w ⟨k, by omega⟩) = -ssrwStep (w ⟨k, by omega⟩) := by
        unfold ssrwReflectAt; simp only [hnot, ↓reduceIte]
        unfold ssrwStep; cases w ⟨k, by omega⟩ <;> norm_num
      rw [hstep]; ring

private theorem ssrwPos_abs_le_rj {N : ℕ} (k : ℕ) (w : Fin N → Bool) :
    |ssrwPos k w| ≤ (N : ℤ) := by
  have hk : ∀ m ≤ N, |ssrwPos m w| ≤ (m : ℤ) := by
    intro m; induction m with
    | zero => intro _; rw [ssrwPos_zero]; simp
    | succ m ih =>
        intro hm
        have h1 := ssrwPos_step_abs_le_one_rj w (by omega : m < N)
        have h2 := ih (by omega)
        have htri := abs_add_le (ssrwPos m w) (ssrwPos (m + 1) w - ssrwPos m w)
        rw [add_sub_cancel] at htri
        have hle : |ssrwPos (m + 1) w| ≤ (m : ℤ) + 1 := by linarith
        exact_mod_cast hle
  by_cases hle : k ≤ N
  · exact le_trans (hk k hle) (by omega)
  · rw [ssrwPos_of_ge (by omega : N ≤ k), ← ssrwPos_of_ge le_rfl w]; exact hk N le_rfl

private theorem ssrwProb_sum_indicator_rj (N : ℕ) (E : (Fin N → Bool) → Prop) [DecidablePred E] :
    ssrwProb N E = (∑ w : Fin N → Bool, if E w then (1 : ℝ) else 0) / (2 : ℝ) ^ N := by
  rw [← ssrwExp_indicator]; unfold ssrwExp
  congr 1; apply Finset.sum_congr rfl; intro w _
  by_cases h : E w <;> simp [h]

private theorem ssrwExp_add_rj (N : ℕ) (f g : (Fin N → Bool) → ℝ) :
    ssrwExp N (fun w => f w + g w) = ssrwExp N f + ssrwExp N g := by
  unfold ssrwExp; rw [Finset.sum_add_distrib, add_div]

private theorem ssrwExp_sub_rj (N : ℕ) (f g : (Fin N → Bool) → ℝ) :
    ssrwExp N (fun w => f w - g w) = ssrwExp N f - ssrwExp N g := by
  unfold ssrwExp; rw [Finset.sum_sub_distrib, sub_div]

private theorem ssrwExp_const_mul_rj (N : ℕ) (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    ssrwExp N (fun w => c * f w) = c * ssrwExp N f := by
  unfold ssrwExp; rw [← Finset.mul_sum, mul_div_assoc]

private theorem ssrwExp_finset_sum_rj {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → (Fin N → Bool) → ℝ) :
    ssrwExp N (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, ssrwExp N (f i) := by
  unfold ssrwExp; rw [Finset.sum_comm, Finset.sum_div]

private theorem ssrwExp_congr_rj (N : ℕ) {f g : (Fin N → Bool) → ℝ} (h : ∀ w, f w = g w) :
    ssrwExp N f = ssrwExp N g := by
  unfold ssrwExp; congr 1; exact Finset.sum_congr rfl fun w _ => h w

private theorem ssrwExp_mono_rj (N : ℕ) {f g : (Fin N → Bool) → ℝ} (h : ∀ w, f w ≤ g w) :
    ssrwExp N f ≤ ssrwExp N g := by
  unfold ssrwExp
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => h w) (by positivity)

private theorem abs_ssrwExp_le_rj (N : ℕ) (f : (Fin N → Bool) → ℝ) :
    |ssrwExp N f| ≤ ssrwExp N (fun w => |f w|) := by
  unfold ssrwExp
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private theorem ssrwExp_neg_walk_rj (N : ℕ) (f : (Fin N → Bool) → ℝ) :
    ssrwExp N (fun w => f (fun i => !(w i))) = ssrwExp N f := by
  unfold ssrwExp; congr 1
  refine Finset.sum_bij (fun w _ => fun i => !(w i)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro w₁ _ w₂ _ h; ext i; have hi := congrFun h i; cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all
  · intro w _; refine ⟨fun i => !(w i), Finset.mem_univ _, ?_⟩; ext i; simp

/-! #### Asymmetric Target-Sequence Reflection Collapse -/

private def HasTargetSeq_rj {N : ℕ} : ℕ → List ℤ → (Fin N → Bool) → Prop
  | _, [], _ => True
  | t₀, L :: Ls, w => ∃ τ, t₀ ≤ τ ∧ τ ≤ N ∧ ssrwPos τ w = L ∧ HasTargetSeq_rj τ Ls w

private theorem hasTargetSeq_mono_time_rj {N : ℕ} :
    ∀ {Ls : List ℤ} {t₁ t₂ : ℕ} {w : Fin N → Bool}, t₁ ≤ t₂ → HasTargetSeq_rj t₂ Ls w → HasTargetSeq_rj t₁ Ls w
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, _, _, h12, ⟨τ, hτ, hτN, hL, hrest⟩ => ⟨τ, le_trans h12 hτ, hτN, hL, hrest⟩

private theorem hasTargetSeq_reflectAt_rj {N : ℕ} {τ : ℕ} {L₀ : ℤ} {w : Fin N → Bool}
    (hτL : ssrwPos τ w = L₀) :
    ∀ (Ls : List ℤ) {t : ℕ}, τ ≤ t →
      (HasTargetSeq_rj t Ls w ↔ HasTargetSeq_rj t (Ls.map (fun x => 2 * L₀ - x)) (ssrwReflectAt τ w))
  | [], _, _ => Iff.rfl
  | _ :: Ls, t, hτt => by
      simp only [List.map_cons, HasTargetSeq_rj]
      constructor
      · rintro ⟨σ, htσ, hσN, hσL, hrest⟩
        refine ⟨σ, htσ, hσN, ?_, (hasTargetSeq_reflectAt_rj hτL Ls (le_trans hτt htσ)).mp hrest⟩
        rw [ssrwPos_reflectAt_ge_rj (le_trans hτt htσ) hσN w, hτL, hσL]
      · rintro ⟨σ, htσ, hσN, hσL, hrest⟩
        refine ⟨σ, htσ, hσN, ?_, (hasTargetSeq_reflectAt_rj hτL Ls (le_trans hτt htσ)).mpr hrest⟩
        rw [ssrwPos_reflectAt_ge_rj (le_trans hτt htσ) hσN w, hτL] at hσL; omega

private theorem ssrwProb_reflect_targetSeq_rj (N : ℕ) (L₀ : ℤ) (Ls : List ℤ) :
    ssrwProb N (HasTargetSeq_rj 0 (L₀ :: Ls)) =
      ssrwProb N (HasTargetSeq_rj 0 (L₀ :: Ls.map (fun x => 2 * L₀ - x))) := by
  classical
  let τOf : (Fin N → Bool) → ℕ := fun w =>
    if hw : ∃ k, k ≤ N ∧ ssrwPos k w = L₀ then Nat.find hw else N
  have hτ_spec : ∀ w : Fin N → Bool, (∃ k, k ≤ N ∧ ssrwPos k w = L₀) →
      τOf w ≤ N ∧ ssrwPos (τOf w) w = L₀ ∧ ∀ j < τOf w, ssrwPos j w ≠ L₀ := by
    intro w hw; dsimp only [τOf]; simp only [hw, ↓reduceDIte]
    have hs := Nat.find_spec hw
    exact ⟨hs.1, hs.2, fun j hj hEq => Nat.find_min hw hj ⟨by omega, hEq⟩⟩
  have hτ_refl : ∀ w : Fin N → Bool, (∃ k, k ≤ N ∧ ssrwPos k w = L₀) →
      τOf (ssrwReflectAt (τOf w) w) = τOf w := by
    intro w hw
    rcases hτ_spec w hw with ⟨hτN, hτL, hτmin⟩
    have hw' : ∃ k, k ≤ N ∧ ssrwPos k (ssrwReflectAt (τOf w) w) = L₀ :=
      ⟨τOf w, hτN, by rw [ssrwPos_reflectAt_le_rj le_rfl w]; exact hτL⟩
    rcases hτ_spec (ssrwReflectAt (τOf w) w) hw' with ⟨_, hτ'L, hτ'min⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ssrwPos_reflectAt_le_rj (le_of_lt hlt) w] at hτ'L; exact hτmin _ hlt hτ'L
    · have h1 := hτ'min (τOf w) hgt; rw [ssrwPos_reflectAt_le_rj le_rfl w] at h1; exact h1 hτL
  have hiff_first : ∀ (Ms : List ℤ) (w : Fin N → Bool),
      HasTargetSeq_rj 0 (L₀ :: Ms) w ↔ (∃ k, k ≤ N ∧ ssrwPos k w = L₀) ∧ HasTargetSeq_rj (τOf w) Ms w := by
    intro Ms w; constructor
    · rintro ⟨σ, _, hσN, hσL, hrest⟩
      have hw : ∃ k, k ≤ N ∧ ssrwPos k w = L₀ := ⟨σ, hσN, hσL⟩
      rcases hτ_spec w hw with ⟨_, _, hτmin⟩
      have hle : τOf w ≤ σ := by by_contra hgt; push Not at hgt; exact hτmin σ hgt hσL
      exact ⟨hw, hasTargetSeq_mono_time_rj hle hrest⟩
    · rintro ⟨hw, hrest⟩
      rcases hτ_spec w hw with ⟨hτN, hτL, _⟩
      exact ⟨τOf w, Nat.zero_le _, hτN, hτL, hrest⟩
  unfold ssrwProb; congr 1
  exact_mod_cast (show
    ((Finset.univ : Finset (Fin N → Bool)).filter (HasTargetSeq_rj 0 (L₀ :: Ls))).card =
      ((Finset.univ : Finset (Fin N → Bool)).filter (HasTargetSeq_rj 0 (L₀ :: Ls.map (fun x => 2 * L₀ - x)))).card by
    refine Finset.card_bij (fun w _ => ssrwReflectAt (τOf w) w) ?_ ?_ ?_
    · intro w hw
      rcases (hiff_first Ls w).mp (Finset.mem_filter.mp hw).2 with ⟨hhit, hrest⟩
      rcases hτ_spec w hhit with ⟨hτN, hτL, _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff_first _ _).mpr ?_⟩
      have hhit' : ∃ k, k ≤ N ∧ ssrwPos k (ssrwReflectAt (τOf w) w) = L₀ :=
        ⟨τOf w, hτN, by rw [ssrwPos_reflectAt_le_rj le_rfl w]; exact hτL⟩
      refine ⟨hhit', ?_⟩
      rw [hτ_refl w hhit]
      exact (hasTargetSeq_reflectAt_rj hτL Ls le_rfl).mp hrest
    · intro w₁ h1 w₂ h2 heq
      have hhit1 := ((hiff_first Ls w₁).mp (Finset.mem_filter.mp h1).2).1
      have hhit2 := ((hiff_first Ls w₂).mp (Finset.mem_filter.mp h2).2).1
      have hτeq : τOf w₁ = τOf w₂ := by rw [← hτ_refl w₁ hhit1, ← hτ_refl w₂ hhit2, heq]
      have hinv := congrArg (ssrwReflectAt (τOf w₁)) heq
      rw [ssrwReflectAt_invol_rj, hτeq, ssrwReflectAt_invol_rj] at hinv; exact hinv
    · intro w' hw'
      rcases (hiff_first _ w').mp (Finset.mem_filter.mp hw').2 with ⟨hhit', hrest'⟩
      rcases hτ_spec w' hhit' with ⟨hτN, hτL, _⟩
      set w : Fin N → Bool := ssrwReflectAt (τOf w') w'
      have hτ_eq : τOf w = τOf w' := hτ_refl w' hhit'
      have hhit : ∃ k, k ≤ N ∧ ssrwPos k w = L₀ :=
        ⟨τOf w', hτN, by dsimp only [w]; rw [ssrwPos_reflectAt_le_rj le_rfl w']; exact hτL⟩
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff_first Ls w).mpr ⟨hhit, ?_⟩⟩, ?_⟩
      · rw [hτ_eq]
        have hτLw : ssrwPos (τOf w') w = L₀ := by dsimp only [w]; rw [ssrwPos_reflectAt_le_rj le_rfl w']; exact hτL
        have h1 := (hasTargetSeq_reflectAt_rj hτLw Ls le_rfl).mpr
        dsimp only [w] at h1; rw [ssrwReflectAt_invol_rj] at h1; exact h1 hrest'
      · dsimp only [w]; rw [hτ_eq, ssrwReflectAt_invol_rj])

private def zigzag_rj : ℤ → ℤ → ℕ → List ℤ
  | _, _, 0 => []
  | a, b, r + 1 => a :: zigzag_rj b a r

private theorem zigzag_map_rj (f : ℤ → ℤ) : ∀ (a b : ℤ) (r : ℕ),
    (zigzag_rj a b r).map f = zigzag_rj (f a) (f b) r
  | _, _, 0 => rfl
  | a, b, r + 1 => by simp [zigzag_rj, zigzag_map_rj f b a r]

/-- General asymmetric iterated reflection collapse: for ANY `L ≥ 1` and `a ≥ 0`,
visiting `[a, a - L, a, a - L, ...]` (`m + 1` steps) has the exact same probability as visiting
the single level `a + m * L`! -/
private theorem ssrwProb_zigzag_general_rj (N : ℕ) {L : ℤ} (hL : 1 ≤ L) :
    ∀ (m : ℕ) (a : ℤ), 0 ≤ a →
      ssrwProb N (HasTargetSeq_rj 0 (zigzag_rj a (a - L) (m + 1))) =
        ssrwProb N (HasTargetSeq_rj 0 [a + (m : ℤ) * L])
  | 0, a, _ => by simp [zigzag_rj]
  | m + 1, a, ha => by
      rw [zigzag_rj, ssrwProb_reflect_targetSeq_rj N a, zigzag_map_rj]
      have h1 : 2 * a - (a - L) = a + L := by ring
      have h2 : 2 * a - a = (a + L) - L := by ring
      rw [h1, h2]
      have hdrop : ssrwProb N (HasTargetSeq_rj 0 (a :: zigzag_rj (a + L) ((a + L) - L) (m + 1))) =
          ssrwProb N (HasTargetSeq_rj 0 (zigzag_rj (a + L) ((a + L) - L) (m + 1))) := by
        apply ssrwProb_congr; intro w; simp only [zigzag_rj, HasTargetSeq_rj]; constructor
        · rintro ⟨_, _, _, _, τ₂, _, h2N, h2L, hrest⟩
          exact ⟨τ₂, Nat.zero_le _, h2N, h2L, hrest⟩
        · rintro ⟨τ₂, _, h2N, h2L, hrest⟩
          have hlo : ssrwPos 0 w ≤ a := by rw [ssrwPos_zero]; exact ha
          have hhi : a ≤ ssrwPos τ₂ w := by rw [h2L]; omega
          rcases ssrwPos_ivt_up_rj w (Nat.zero_le τ₂) h2N hlo hhi with ⟨τ₁, _, h12, h1L⟩
          exact ⟨τ₁, Nat.zero_le _, le_trans h12 h2N, h1L, τ₂, h12, h2N, h2L, hrest⟩
      rw [hdrop, ssrwProb_zigzag_general_rj N hL m (a + L) (by omega)]
      congr 2; congr 1; push_cast; ring

/-- **Theorem 1.1 (`ssrw_asymmetric_reflection_max`) — Exact Asymmetric Two-Sided Reflection via Running Maxima**:
For every `N : ℕ` and arbitrary asymmetric thresholds `A ≥ 1, B ≥ 1` (`L = A + B`),
`P(∀ k ≤ N, -A < W_k < B) = 1 + ∑_{r = 1}^N (-1)^r [P(∃ k ≤ N, B + (r-1) L ≤ W_k) + P(∃ k ≤ N, A + (r-1) L ≤ W_k)]`. -/
theorem ssrw_asymmetric_reflection_max (N : ℕ) {A B : ℤ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ssrwProb N (fun w => ∀ k ≤ N, -A < ssrwPos k w ∧ ssrwPos k w < B) =
      1 + ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r *
        (ssrwProb N (fun w => ∃ k ≤ N, B + ((r - 1 : ℕ) : ℤ) * (A + B) ≤ ssrwPos k w) +
         ssrwProb N (fun w => ∃ k ≤ N, A + ((r - 1 : ℕ) : ℤ) * (A + B) ≤ ssrwPos k w)) := by
  classical
  let Apos : ℕ → (Fin N → Bool) → Prop := fun r w => HasTargetSeq_rj 0 (zigzag_rj B (-A) r) w
  let Aneg : ℕ → (Fin N → Bool) → Prop := fun r w => HasTargetSeq_rj 0 (zigzag_rj (-A) B r) w
  have hsteps_aux : ∀ (r : ℕ) (a b : ℤ) (t₀ : ℕ) (w : Fin N → Bool),
      t₀ ≤ N → ssrwPos t₀ w ≠ a → a ≠ b → HasTargetSeq_rj t₀ (zigzag_rj a b r) w → t₀ + r ≤ N := by
    intro r; induction r with
    | zero => intro _ _ _ _ htN _ _ _; omega
    | succ r ih =>
        intro a b t₀ w _ hne0 hab ⟨τ, htτ, hτN, hτa, hrest⟩
        have hlt : t₀ < τ := by
          by_contra hle; have heq : t₀ = τ := by omega
          subst heq; exact hne0 hτa
        have hsub := ih b a τ w hτN (by rw [hτa]; exact hab) hab.symm hrest
        omega
  have hlen_le_N : ∀ (r : ℕ) (a b : ℤ) (w : Fin N → Bool),
      a ≠ 0 → a ≠ b → HasTargetSeq_rj 0 (zigzag_rj a b r) w → r ≤ N := by
    intro r a b w ha0 hab hseq
    have h := hsteps_aux r a b 0 w (Nat.zero_le N) (by rw [ssrwPos_zero]; exact ha0.symm) hab hseq
    omega
  have hdrop_last : ∀ (r : ℕ) (a b : ℤ) (t₀ : ℕ) (w : Fin N → Bool),
      HasTargetSeq_rj t₀ (zigzag_rj a b (r + 1)) w → HasTargetSeq_rj t₀ (zigzag_rj a b r) w := by
    intro r; induction r with
    | zero => intro _ _ _ _ _; trivial
    | succ r ih =>
        intro a b t₀ w ⟨τ, htτ, hτN, hτa, hrest⟩
        exact ⟨τ, htτ, hτN, hτa, ih b a τ w hrest⟩
  have hpos_to_neg : ∀ (r : ℕ) (w : Fin N → Bool), Apos (r + 1) w → Aneg r w := by
    intro r w ⟨τ, _, _, _, hrest⟩; exact hasTargetSeq_mono_time_rj (Nat.zero_le τ) hrest
  have hneg_to_pos : ∀ (r : ℕ) (w : Fin N → Bool), Aneg (r + 1) w → Apos r w := by
    intro r w ⟨τ, _, _, _, hrest⟩; exact hasTargetSeq_mono_time_rj (Nat.zero_le τ) hrest
  have hboth_imp_succ : ∀ (r : ℕ) (w : Fin N → Bool), 1 ≤ r → Apos r w → Aneg r w →
      Apos (r + 1) w ∨ Aneg (r + 1) w := by
    intro r w hr hP hN
    cases r with
    | zero => omega
    | succ r' =>
        rcases hP with ⟨τ₁, _, hτ₁N, hτ₁h, hrestP⟩
        rcases hN with ⟨τ₂, _, hτ₂N, hτ₂h, hrestN⟩
        have hne : τ₁ ≠ τ₂ := by intro heq; subst heq; omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left; exact ⟨τ₁, Nat.zero_le _, hτ₁N, hτ₁h, τ₂, le_of_lt hlt, hτ₂N, hτ₂h, hrestN⟩
        · right; exact ⟨τ₂, Nat.zero_le _, hτ₂N, hτ₂h, τ₁, le_of_lt hgt, hτ₁N, hτ₁h, hrestP⟩
  have hpt : ∀ w : Fin N → Bool,
      (if ∀ k ≤ N, -A < ssrwPos k w ∧ ssrwPos k w < B then (1 : ℝ) else 0) =
        1 + ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Apos r w then (1 : ℝ) else 0) +
            ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Aneg r w then (1 : ℝ) else 0) := by
    intro w
    have halt_sum : ∀ m : ℕ, 1 ≤ m →
        1 + (∑ r ∈ Finset.Icc 1 m, (-1 : ℝ) ^ r) + (∑ r ∈ Finset.Icc 1 (m - 1), (-1 : ℝ) ^ r) = 0 := by
      intro m hm; induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
          have hI1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hI2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot1 : m + 1 ∉ Finset.Icc 1 m := by simp
          have hnot2 : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
          rw [show m + 1 - 1 = m by omega, hI1, Finset.sum_insert hnot1, hI2, Finset.sum_insert hnot2,
            pow_succ]
          rw [hI2, Finset.sum_insert hnot2] at ih
          linarith
    have hdown_sum : ∀ (Q : ℕ → Prop), (∀ r, Q (r + 1) → Q r) →
        let m := ((Finset.Icc 1 N).filter Q).card
        (∀ r ∈ Finset.Icc 1 N, Q r ↔ r ≤ m) ∧
          ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Q r then (1 : ℝ) else 0) =
            ∑ r ∈ Finset.Icc 1 m, (-1 : ℝ) ^ r := by
      intro Q hQ m
      have hQmono : ∀ {a b : ℕ}, a ≤ b → Q b → Q a := by
        intro a b hab; induction b, hab using Nat.le_induction with
        | base => exact id
        | succ b hab ih => intro h; exact ih (hQ b h)
      have hflt : (Finset.Icc 1 N).filter Q = Finset.Icc 1 m := by
        by_cases hem : ((Finset.Icc 1 N).filter Q).Nonempty
        · set M := ((Finset.Icc 1 N).filter Q).max' hem
          have hM_mem := Finset.max'_mem _ hem
          have hM_leN : M ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).2
          have hQM : Q M := (Finset.mem_filter.mp hM_mem).2
          have heqM : (Finset.Icc 1 N).filter Q = Finset.Icc 1 M := by
            ext r; simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨h1, hN⟩, hQr⟩
              exact ⟨h1, Finset.le_max' _ r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hN⟩, hQr⟩)⟩
            · rintro ⟨h1, hrM⟩; exact ⟨⟨h1, le_trans hrM hM_leN⟩, hQmono hrM hQM⟩
          have hmM : m = M := by dsimp only [m]; rw [heqM, Nat.card_Icc, Nat.add_sub_cancel]
          rw [hmM]; exact heqM
        · rw [Finset.not_nonempty_iff_eq_empty] at hem
          have hm0 : m = 0 := by dsimp only [m]; rw [hem]; simp
          rw [hm0, hem]; simp
      have hiff : ∀ r ∈ Finset.Icc 1 N, Q r ↔ r ≤ m := by
        intro r hr
        have h1 : r ∈ (Finset.Icc 1 N).filter Q ↔ r ∈ Finset.Icc 1 m := by rw [hflt]
        simp only [Finset.mem_filter, hr, true_and, Finset.mem_Icc] at h1
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        exact h1.trans ⟨fun h => h.2, fun h => ⟨hr1, h⟩⟩
      refine ⟨hiff, ?_⟩
      have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 N := by rw [← hflt]; exact Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub (fun r hr hrm => by
        have hnot : ¬ Q r := fun hQr => hrm (by rw [← hflt]; exact Finset.mem_filter.mpr ⟨hr, hQr⟩)
        simp [hnot])]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hQr : Q r := (Finset.mem_filter.mp (hflt.symm ▸ hr)).2
      simp [hQr]
    have hP := hdown_sum (fun r => Apos r w) (fun r => hdrop_last r B (-A) 0 w)
    have hN := hdown_sum (fun r => Aneg r w) (fun r => hdrop_last r (-A) B 0 w)
    set mp := ((Finset.Icc 1 N).filter (fun r => Apos r w)).card
    set mn := ((Finset.Icc 1 N).filter (fun r => Aneg r w)).card
    rw [hP.2, hN.2]
    have hmp_le : mp ≤ N := by
      calc mp ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
        _ = N := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hmn_le : mn ≤ N := by
      calc mn ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
        _ = N := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    split_ifs with hstay
    · have hmp0 : mp = 0 := by
        by_contra h0; have h1 : 1 ≤ mp := Nat.pos_of_ne_zero h0
        have hA1 : Apos 1 w := (hP.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).mpr h1
        rcases hA1 with ⟨τ, _, hτN, hτh, _⟩
        have := (hstay τ hτN).2; omega
      have hmn0 : mn = 0 := by
        by_contra h0; have h1 : 1 ≤ mn := Nat.pos_of_ne_zero h0
        have hA1 : Aneg 1 w := (hN.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).mpr h1
        rcases hA1 with ⟨τ, _, hτN, hτh, _⟩
        have := (hstay τ hτN).1; omega
      rw [hmp0, hmn0]; simp
    · have hge1 : 1 ≤ mp ∨ 1 ≤ mn := by
        push Not at hstay; rcases hstay with ⟨k, hkN, hkh⟩
        by_cases hlo : ssrwPos k w ≤ -A
        · rcases ssrwPos_ivt_down_rj w (Nat.zero_le k) hkN hlo (by rw [ssrwPos_zero]; omega) with ⟨τ, _, hτk, hτh⟩
          have hA1 : Aneg 1 w := ⟨τ, Nat.zero_le _, le_trans hτk hkN, hτh, trivial⟩
          have hN1 : 1 ≤ N := hlen_le_N 1 (-A) B w (by omega) (by omega) hA1
          exact Or.inr ((hN.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩)).mp hA1)
        · have hhi : B ≤ ssrwPos k w := hkh (by omega)
          rcases ssrwPos_ivt_up_rj w (Nat.zero_le k) hkN (by rw [ssrwPos_zero]; omega) hhi with ⟨τ, _, hτk, hτh⟩
          have hA1 : Apos 1 w := ⟨τ, Nat.zero_le _, le_trans hτk hkN, hτh, trivial⟩
          have hN1 : 1 ≤ N := hlen_le_N 1 B (-A) w (by omega) (by omega) hA1
          exact Or.inl ((hP.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩)).mp hA1)
      have hmp_le_mn1 : mp ≤ mn + 1 := by
        by_cases h2 : mp ≤ 1
        · omega
        · have hAmp : Apos mp w := (hP.1 mp (Finset.mem_Icc.mpr ⟨by omega, hmp_le⟩)).mpr le_rfl
          have hAneg : Aneg (mp - 1) w := hpos_to_neg (mp - 1) w (by rwa [show mp - 1 + 1 = mp by omega])
          have hle := (hN.1 (mp - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mp hAneg
          omega
      have hmn_le_mp1 : mn ≤ mp + 1 := by
        by_cases h2 : mn ≤ 1
        · omega
        · have hAmn : Aneg mn w := (hN.1 mn (Finset.mem_Icc.mpr ⟨by omega, hmn_le⟩)).mpr le_rfl
          have hApos : Apos (mn - 1) w := hneg_to_pos (mn - 1) w (by rwa [show mn - 1 + 1 = mn by omega])
          have hle := (hP.1 (mn - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mp hApos
          omega
      have hne_m : mp ≠ mn := by
        intro heq
        have hm1 : 1 ≤ mp := by omega
        have hAP : Apos mp w := (hP.1 mp (Finset.mem_Icc.mpr ⟨hm1, hmp_le⟩)).mpr le_rfl
        have hAN : Aneg mp w := (hN.1 mp (Finset.mem_Icc.mpr ⟨hm1, hmp_le⟩)).mpr (by omega)
        rcases hboth_imp_succ mp w hm1 hAP hAN with hP1 | hN1
        · have hleN : mp + 1 ≤ N := hlen_le_N (mp + 1) B (-A) w (by omega) (by omega) hP1
          have := (hP.1 (mp + 1) (Finset.mem_Icc.mpr ⟨by omega, hleN⟩)).mp hP1; omega
        · have hleN : mp + 1 ≤ N := hlen_le_N (mp + 1) (-A) B w (by omega) (by omega) hN1
          have := (hN.1 (mp + 1) (Finset.mem_Icc.mpr ⟨by omega, hleN⟩)).mp hN1; omega
      rcases lt_or_gt_of_ne hne_m with hlt | hgt
      · have heq : mp = mn - 1 := by omega
        have hmn1 : 1 ≤ mn := by omega
        rw [heq]; linarith [halt_sum mn hmn1]
      · have heq : mn = mp - 1 := by omega
        have hmp1 : 1 ≤ mp := by omega
        rw [heq]; linarith [halt_sum mp hmp1]
  have havg : ssrwProb N (fun w => ∀ k ≤ N, -A < ssrwPos k w ∧ ssrwPos k w < B) =
      1 + ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (ssrwProb N (Apos r) + ssrwProb N (Aneg r)) := by
    rw [ssrwProb_sum_indicator_rj]
    simp_rw [ssrwProb_sum_indicator_rj]
    have hsum_pt :
        ∑ w : Fin N → Bool, (if ∀ k ≤ N, -A < ssrwPos k w ∧ ssrwPos k w < B then (1 : ℝ) else 0) =
          (2 : ℝ) ^ N +
            ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r *
              ((∑ w : Fin N → Bool, if Apos r w then (1 : ℝ) else 0) +
               (∑ w : Fin N → Bool, if Aneg r w then (1 : ℝ) else 0)) := by
      calc ∑ w : Fin N → Bool, (if ∀ k ≤ N, -A < ssrwPos k w ∧ ssrwPos k w < B then (1 : ℝ) else 0)
          = ∑ w : Fin N → Bool,
              (1 + ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Apos r w then (1 : ℝ) else 0) +
                ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Aneg r w then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl fun w _ => hpt w
        _ = (∑ _w : Fin N → Bool, (1 : ℝ)) +
              (∑ r ∈ Finset.Icc 1 N, ∑ w : Fin N → Bool, (-1 : ℝ) ^ r * (if Apos r w then (1 : ℝ) else 0)) +
              (∑ r ∈ Finset.Icc 1 N, ∑ w : Fin N → Bool, (-1 : ℝ) ^ r * (if Aneg r w then (1 : ℝ) else 0)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            congr 1; · congr 1; exact Finset.sum_comm
            · exact Finset.sum_comm
        _ = (2 : ℝ) ^ N +
              ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r *
                ((∑ w : Fin N → Bool, if Apos r w then (1 : ℝ) else 0) +
                 (∑ w : Fin N → Bool, if Aneg r w then (1 : ℝ) else 0)) := by
            rw [add_assoc, ← Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
            · refine Finset.sum_congr rfl fun r _ => ?_
              rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    rw [hsum_pt, add_div, div_self (by positivity), Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_div_assoc, add_div]
  rw [havg]
  have hsingle_iff : ∀ (M : ℤ), 0 ≤ M →
      ssrwProb N (HasTargetSeq_rj 0 [M]) = ssrwProb N (fun w => ∃ k ≤ N, M ≤ ssrwPos k w) := by
    intro M hM; apply ssrwProb_congr; intro w; simp only [HasTargetSeq_rj, and_true]; constructor
    · rintro ⟨τ, _, hτN, hτM⟩; exact ⟨τ, hτN, le_of_eq hτM.symm⟩
    · rintro ⟨k, hkN, hkM⟩
      rcases ssrwPos_ivt_up_rj w (Nat.zero_le k) hkN (by rw [ssrwPos_zero]; exact hM) hkM with ⟨τ, _, hτk, hτM⟩
      exact ⟨τ, Nat.zero_le _, le_trans hτk hkN, hτM⟩
  have hApos_eq : ∀ r ∈ Finset.Icc 1 N,
      ssrwProb N (Apos r) = ssrwProb N (fun w => ∃ k ≤ N, B + ((r - 1 : ℕ) : ℤ) * (A + B) ≤ ssrwPos k w) := by
    intro r hr; have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hzig := ssrwProb_zigzag_general_rj N (L := A + B) (by omega) (r - 1) B (by omega)
    rw [show B - (A + B) = -A by ring, show r - 1 + 1 = r by omega] at hzig
    change ssrwProb N (HasTargetSeq_rj 0 (zigzag_rj B (-A) r)) = _
    rw [hzig, hsingle_iff _ (by nlinarith)]
  have hAneg_eq : ∀ r ∈ Finset.Icc 1 N,
      ssrwProb N (Aneg r) = ssrwProb N (fun w => ∃ k ≤ N, A + ((r - 1 : ℕ) : ℤ) * (A + B) ≤ ssrwPos k w) := by
    intro r hr; have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hflip : ssrwProb N (Aneg r) = ssrwProb N (HasTargetSeq_rj 0 (zigzag_rj A (-B) r)) := by
      rw [← ssrwProb_neg]; apply ssrwProb_congr; intro w
      have haux : ∀ (m : ℕ) (a b : ℤ) (t₀ : ℕ),
          HasTargetSeq_rj t₀ (zigzag_rj a b m) (fun i => !(w i)) ↔ HasTargetSeq_rj t₀ (zigzag_rj (-a) (-b) m) w := by
        intro m; induction m with
        | zero => intro _ _ _; exact Iff.rfl
        | succ m ih =>
            intro a b t₀; simp only [zigzag_rj, HasTargetSeq_rj]
            constructor <;> rintro ⟨τ, htτ, hτN, hτ, hrest⟩
            · rw [ssrwPos_neg] at hτ
              exact ⟨τ, htτ, hτN, by omega, (ih b a τ).mp hrest⟩
            · exact ⟨τ, htτ, hτN, by rw [ssrwPos_neg]; omega, (ih b a τ).mpr hrest⟩
      simpa only [Aneg, neg_neg] using haux r (-A) B 0
    rw [hflip]
    have hzig := ssrwProb_zigzag_general_rj N (L := A + B) (by omega) (r - 1) A (by omega)
    rw [show A - (A + B) = -B by ring, show r - 1 + 1 = r by omega] at hzig
    rw [hzig, hsingle_iff _ (by nlinarith)]
  congr 1; refine Finset.sum_congr rfl fun r hr => ?_
  rw [hApos_eq r hr, hAneg_eq r hr]

/-- Pointwise integer inclusion-exclusion identity used in `ssrw_asymmetric_signed_intervals_rj`. -/
private theorem ssrw_asymmetric_pt_int_rj (N : ℕ) {A B : ℤ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (x : ℤ) (hx : |x| ≤ (N : ℤ)) :
    (1 : ℝ) + ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r *
        ((if B + ((r - 1 : ℕ) : ℤ) * (A + B) ≤ x then (1 : ℝ) else 0) +
         (if B + ((r - 1 : ℕ) : ℤ) * (A + B) < x then (1 : ℝ) else 0) +
         (if x ≤ -(A + ((r - 1 : ℕ) : ℤ) * (A + B)) then (1 : ℝ) else 0) +
         (if x < -(A + ((r - 1 : ℕ) : ℤ) * (A + B)) then (1 : ℝ) else 0)) =
      ∑ j ∈ Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * (N : ℤ) + 1),
        (-1 : ℝ) ^ (Int.natAbs j) * (if j * (A + B) - A < x ∧ x < (j + 1) * (A + B) - A then (1 : ℝ) else 0) := by
  set L : ℤ := A + B
  have hL2 : 2 ≤ L := by omega
  have hL_pos : 0 < L := by omega
  have halt_val : ∀ m : ℕ, ∑ r ∈ Finset.Icc 1 m, (-1 : ℝ) ^ r =
      if m % 2 = 0 then (0 : ℝ) else -1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ih]
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have h1 : (k + k) % 2 = 0 := by omega
          have h2 : (k + k + 1) % 2 ≠ 0 := by omega
          have hp : (-1 : ℝ) ^ (k + k + 1) = -1 := by
            rw [pow_succ, show k + k = 2 * k by omega, pow_mul]; norm_num
          simp [h1, h2, hp]
        · have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
          have h2 : (2 * k + 1 + 1) % 2 = 0 := by omega
          have hp : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
            rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
          simp [h2, hp]
  have hsum_le : ∀ m : ℕ, m ≤ N →
      ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if r ≤ m then (1 : ℝ) else 0) =
        if m % 2 = 0 then (0 : ℝ) else -1 := by
    intro m hm
    have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hm
    rw [← Finset.sum_subset hsub (fun r hrN hr => by
      simp only [Finset.mem_Icc] at hrN hr; simp [show ¬ r ≤ m by omega])]
    have hcg : ∑ r ∈ Finset.Icc 1 m, (-1 : ℝ) ^ r * (if r ≤ m then (1 : ℝ) else 0) =
        ∑ r ∈ Finset.Icc 1 m, (-1 : ℝ) ^ r :=
      Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_Icc.mp hr).2]
    rw [hcg, halt_val m]
  set q : ℤ := (x + A) / L
  set rem : ℤ := (x + A) % L
  have hdiv_eq : x + A = q * L + rem := by
    have := (Int.mul_ediv_add_emod (x + A) L).symm
    dsimp only [q, rem]; linarith only [this, mul_comm L ((x + A) / L)]
  have hrem_lo : 0 ≤ rem := Int.emod_nonneg (x + A) (ne_of_gt hL_pos)
  have hrem_hi : rem < L := Int.emod_lt_of_pos (x + A) hL_pos
  have hq_bd : -(2 * (N : ℤ) + 1) ≤ q ∧ q ≤ 2 * (N : ℤ) + 1 := by
    have h1 : -(N : ℤ) ≤ x ∧ x ≤ (N : ℤ) := abs_le.mp hx
    constructor
    · by_contra hlt; push Not at hlt
      have : q * L ≤ (-(2 * (N : ℤ) + 2)) * L := mul_le_mul_of_nonneg_right (by omega) (by omega)
      nlinarith only [hdiv_eq, hrem_hi, h1.1, this, hA, hB, hL2]
    · by_contra hgt; push Not at hgt
      have : (2 * (N : ℤ) + 2) * L ≤ q * L := mul_le_mul_of_nonneg_right (by omega) (by omega)
      nlinarith only [hdiv_eq, hrem_lo, h1.2, this, hA, hB, hL2]
  have hrhs : ∑ j ∈ Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * (N : ℤ) + 1),
        (-1 : ℝ) ^ (Int.natAbs j) * (if j * L - A < x ∧ x < (j + 1) * L - A then (1 : ℝ) else 0) =
      if rem = 0 then (0 : ℝ) else (-1 : ℝ) ^ (Int.natAbs q) := by
    have hmem : q ∈ Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * (N : ℤ) + 1) := Finset.mem_Icc.mpr hq_bd
    rw [Finset.sum_eq_single q]
    · by_cases hr0 : rem = 0
      · simp [hr0, show q * L - A = x by linarith only [hdiv_eq, hr0]]
      · have hrem_pos : 1 ≤ rem := by omega
        have hcond : q * L - A < x ∧ x < (q + 1) * L - A := by
          constructor
          · linarith only [hdiv_eq, hrem_pos]
          · nlinarith only [hdiv_eq, hrem_hi]
        simp [hr0, hcond]
    · intro j _ hjq
      have hnot : ¬ (j * L - A < x ∧ x < (j + 1) * L - A) := by
        rintro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hjq with hlt | hgt
        · have : (j + 1) * L ≤ q * L := mul_le_mul_of_nonneg_right (by omega) (by omega)
          linarith only [hdiv_eq, hrem_lo, h2, this]
        · have : (q + 1) * L ≤ j * L := mul_le_mul_of_nonneg_right (by omega) (by omega)
          nlinarith only [hdiv_eq, hrem_hi, h1, this]
      simp [hnot]
    · intro hnot; exact absurd hmem hnot
  rw [hrhs]
  have hsplit : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r *
        ((if B + ((r - 1 : ℕ) : ℤ) * L ≤ x then (1 : ℝ) else 0) +
         (if B + ((r - 1 : ℕ) : ℤ) * L < x then (1 : ℝ) else 0) +
         (if x ≤ -(A + ((r - 1 : ℕ) : ℤ) * L) then (1 : ℝ) else 0) +
         (if x < -(A + ((r - 1 : ℕ) : ℤ) * L) then (1 : ℝ) else 0)) =
      (∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if B + ((r - 1 : ℕ) : ℤ) * L ≤ x then (1 : ℝ) else 0)) +
      (∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if B + ((r - 1 : ℕ) : ℤ) * L < x then (1 : ℝ) else 0)) +
      (∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if x ≤ -(A + ((r - 1 : ℕ) : ℤ) * L) then (1 : ℝ) else 0)) +
      (∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if x < -(A + ((r - 1 : ℕ) : ℤ) * L) then (1 : ℝ) else 0)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsplit]
  by_cases hq_pos : 1 ≤ q
  · have hx_ge_B : B ≤ x := by
      have : L ≤ q * L := by nlinarith only [hq_pos, hL_pos]
      have hLdef : L = A + B := rfl
      linarith only [hdiv_eq, hrem_lo, this, hLdef]
    have hneg1 : ∀ r ∈ Finset.Icc 1 N, ¬ x ≤ -(A + ((r - 1 : ℕ) : ℤ) * L) := fun r _ => by
      have hnn : 0 ≤ ((r - 1 : ℕ) : ℤ) * L := mul_nonneg (by omega) (by omega)
      linarith only [hx_ge_B, hA, hB, hnn]
    have hneg2 : ∀ r ∈ Finset.Icc 1 N, ¬ x < -(A + ((r - 1 : ℕ) : ℤ) * L) := fun r hr => by
      have := hneg1 r hr; omega
    have hzn1 : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if x ≤ -(A + ((r - 1 : ℕ) : ℤ) * L) then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr => by have h := hneg1 r hr; simp only [h, ↓reduceIte, mul_zero]
    have hzn2 : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if x < -(A + ((r - 1 : ℕ) : ℤ) * L) then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr => by have h := hneg2 r hr; simp only [h, ↓reduceIte, mul_zero]
    rw [hzn1, hzn2, add_zero, add_zero]
    set qn : ℕ := Int.natAbs q
    have hqn_eq : (qn : ℤ) = q := Int.natAbs_of_nonneg (by omega)
    have hdiv_qn : x + A = (qn : ℤ) * L + rem := by rw [hqn_eq]; exact hdiv_eq
    have hqn_leN : qn ≤ N := by
      have hxN : x ≤ (N : ℤ) := (abs_le.mp hx).2
      have hLdef : L = A + B := rfl
      have h1 : (qn : ℤ) * L ≤ x + A := by linarith only [hdiv_qn, hrem_lo]
      nlinarith only [h1, hxN, hA, hB, hLdef, hqn_eq, hq_pos]
    have hiff1 : ∀ r ∈ Finset.Icc 1 N, (B + ((r - 1 : ℕ) : ℤ) * L ≤ x) ↔ r ≤ qn := by
      intro r hr; have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrew : B + ((r - 1 : ℕ) : ℤ) * L = (r : ℤ) * L - A := by
        have : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
        rw [this]; dsimp only [L]; ring
      rw [hrew]; constructor
      · intro hle
        by_contra hgt; push Not at hgt
        have : ((qn : ℤ) + 1) * L ≤ (r : ℤ) * L := mul_le_mul_of_nonneg_right (by omega) (by omega)
        nlinarith only [hdiv_qn, hrem_hi, hle, this]
      · intro hle
        have : (r : ℤ) * L ≤ (qn : ℤ) * L := mul_le_mul_of_nonneg_right (by omega) (by omega)
        linarith only [hdiv_qn, hrem_lo, this]
    have hiff2 : ∀ r ∈ Finset.Icc 1 N, (B + ((r - 1 : ℕ) : ℤ) * L < x) ↔ r ≤ (if rem = 0 then qn - 1 else qn) := by
      intro r hr; have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrew : B + ((r - 1 : ℕ) : ℤ) * L = (r : ℤ) * L - A := by
        have : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
        rw [this]; dsimp only [L]; ring
      rw [hrew]; split_ifs with hr0
      · constructor
        · intro hlt
          by_contra hgt; push Not at hgt
          have : (qn : ℤ) * L ≤ (r : ℤ) * L := mul_le_mul_of_nonneg_right (by omega) (by omega)
          linarith only [hdiv_qn, hr0, hlt, this]
        · intro hle
          have : (r : ℤ) * L ≤ ((qn : ℤ) - 1) * L := mul_le_mul_of_nonneg_right (by omega) (by omega)
          nlinarith only [hdiv_qn, hr0, this, hL_pos]
      · have hrem_pos : 1 ≤ rem := by omega
        constructor
        · intro hlt
          by_contra hgt; push Not at hgt
          have : ((qn : ℤ) + 1) * L ≤ (r : ℤ) * L := mul_le_mul_of_nonneg_right (by omega) (by omega)
          nlinarith only [hdiv_qn, hrem_hi, hlt, this]
        · intro hle
          have : (r : ℤ) * L ≤ (qn : ℤ) * L := mul_le_mul_of_nonneg_right (by omega) (by omega)
          linarith only [hdiv_qn, hrem_pos, this]
    have hcg1 : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if B + ((r - 1 : ℕ) : ℤ) * L ≤ x then (1 : ℝ) else 0) =
        ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if r ≤ qn then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun r hr => by simp only [hiff1 r hr]
    have hcg2 : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if B + ((r - 1 : ℕ) : ℤ) * L < x then (1 : ℝ) else 0) =
        ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if r ≤ (if rem = 0 then qn - 1 else qn) then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun r hr => by simp only [hiff2 r hr]
    rw [hcg1, hcg2, hsum_le qn hqn_leN, hsum_le _ (by split_ifs <;> omega)]
    by_cases hr0 : rem = 0
    · simp only [hr0, ↓reduceIte]
      rcases Nat.even_or_odd qn with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h1 : qn % 2 = 0 := by omega
        have h2 : (qn - 1) % 2 ≠ 0 := by omega
        simp [h1, h2]
      · have h1 : qn % 2 ≠ 0 := by omega
        have h2 : (qn - 1) % 2 = 0 := by omega
        simp [h1, h2]
    · simp only [hr0, ↓reduceIte]
      rcases Nat.even_or_odd qn with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h1 : qn % 2 = 0 := by omega
        have hp : (-1 : ℝ) ^ qn = 1 := by rw [show qn = 2 * k by omega, pow_mul]; norm_num
        simp [h1, hp]
      · have h1 : qn % 2 ≠ 0 := by omega
        have hp : (-1 : ℝ) ^ qn = -1 := by rw [hk, pow_succ, pow_mul]; norm_num
        simp [h1, hp]
  · by_cases hq0 : q = 0
    · have hLdef : L = A + B := rfl
      have hdiv0 : x + A = rem := by rw [hq0, zero_mul, zero_add] at hdiv_eq; exact hdiv_eq
      have hpos1 : ∀ r ∈ Finset.Icc 1 N, ¬ B + ((r - 1 : ℕ) : ℤ) * L ≤ x := fun r _ => by
        have hnn : 0 ≤ ((r - 1 : ℕ) : ℤ) * L := mul_nonneg (by omega) (by omega)
        linarith only [hdiv0, hrem_hi, hLdef, hnn]
      have hpos2 : ∀ r ∈ Finset.Icc 1 N, ¬ B + ((r - 1 : ℕ) : ℤ) * L < x := fun r hr => by
        have := hpos1 r hr; omega
      have hzp1 : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if B + ((r - 1 : ℕ) : ℤ) * L ≤ x then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by have h := hpos1 r hr; simp only [h, ↓reduceIte, mul_zero]
      have hzp2 : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if B + ((r - 1 : ℕ) : ℤ) * L < x then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by have h := hpos2 r hr; simp only [h, ↓reduceIte, mul_zero]
      have hneg2 : ∀ r ∈ Finset.Icc 1 N, ¬ x < -(A + ((r - 1 : ℕ) : ℤ) * L) := fun r _ => by
        have hnn : 0 ≤ ((r - 1 : ℕ) : ℤ) * L := mul_nonneg (by omega) (by omega)
        linarith only [hdiv0, hrem_lo, hnn]
      have hzn2 : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if x < -(A + ((r - 1 : ℕ) : ℤ) * L) then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by have h := hneg2 r hr; simp only [h, ↓reduceIte, mul_zero]
      rw [hzp1, hzp2, hzn2, zero_add, zero_add, add_zero]
      by_cases hr0 : rem = 0
      · have hxA : x = -A := by linarith only [hdiv0, hr0]
        have hN1 : 1 ≤ N := by have := (abs_le.mp hx).1; omega
        have hiff1 : ∀ r ∈ Finset.Icc 1 N, (x ≤ -(A + ((r - 1 : ℕ) : ℤ) * L)) ↔ r ≤ 1 := by
          intro r hr; have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          rw [hxA]; constructor
          · intro hle; by_contra hgt; have : (1 : ℤ) ≤ ((r - 1 : ℕ) : ℤ) := by omega
            nlinarith only [hle, this, hL_pos]
          · intro hle; have : r - 1 = 0 := by omega
            simp [this]
        have hcg1 : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if x ≤ -(A + ((r - 1 : ℕ) : ℤ) * L) then (1 : ℝ) else 0) =
            ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if r ≤ 1 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun r hr => by simp only [hiff1 r hr]
        rw [hcg1, hsum_le 1 hN1]; simp [hr0]
      · have hrem_pos : 1 ≤ rem := by omega
        have hneg1 : ∀ r ∈ Finset.Icc 1 N, ¬ x ≤ -(A + ((r - 1 : ℕ) : ℤ) * L) := fun r _ => by
          have hnn : 0 ≤ ((r - 1 : ℕ) : ℤ) * L := mul_nonneg (by omega) (by omega)
          linarith only [hdiv0, hrem_pos, hnn]
        have hzn1 : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if x ≤ -(A + ((r - 1 : ℕ) : ℤ) * L) then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => by have h := hneg1 r hr; simp only [h, ↓reduceIte, mul_zero]
        rw [hzn1]; simp [hr0, hq0]
    · have hq_neg : q ≤ -1 := by omega
      have hpos1 : ∀ r ∈ Finset.Icc 1 N, ¬ B + ((r - 1 : ℕ) : ℤ) * L ≤ x := fun r _ => by
        have hnn : 0 ≤ ((r - 1 : ℕ) : ℤ) * L := mul_nonneg (by omega) (by omega)
        have : q * L ≤ -L := by nlinarith only [hq_neg, hL_pos]
        nlinarith only [hdiv_eq, hrem_hi, this, hnn, hA, hB]
      have hpos2 : ∀ r ∈ Finset.Icc 1 N, ¬ B + ((r - 1 : ℕ) : ℤ) * L < x := fun r hr => by
        have := hpos1 r hr; omega
      have hzp1 : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if B + ((r - 1 : ℕ) : ℤ) * L ≤ x then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by have h := hpos1 r hr; simp only [h, ↓reduceIte, mul_zero]
      have hzp2 : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if B + ((r - 1 : ℕ) : ℤ) * L < x then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by have h := hpos2 r hr; simp only [h, ↓reduceIte, mul_zero]
      rw [hzp1, hzp2, zero_add, zero_add]
      set qn : ℕ := Int.natAbs q
      have hqn_eq : -(qn : ℤ) = q := by dsimp only [qn]; omega
      have hdiv_qn : x + A = -(qn : ℤ) * L + rem := by rw [hqn_eq]; exact hdiv_eq
      have hqn1 : 1 ≤ qn := by omega
      have hqn_leN : (if rem = 0 then qn + 1 else qn) ≤ N := by
        have hxlo : -(N : ℤ) ≤ x := (abs_le.mp hx).1
        split_ifs with hr0
        · have : x = -(qn : ℤ) * L - A := by linarith only [hdiv_qn, hr0]
          nlinarith only [this, hxlo, hA, hL2, hqn1]
        · have : x < -(qn - 1 : ℤ) * L - A := by nlinarith only [hdiv_qn, hrem_hi]
          nlinarith only [this, hxlo, hA, hL2, hqn1]
      have hiff2 : ∀ r ∈ Finset.Icc 1 N, (x < -(A + ((r - 1 : ℕ) : ℤ) * L)) ↔ r ≤ qn := by
        intro r hr; have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrew : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
        rw [hrew]; constructor
        · intro hlt; by_contra hgt; push Not at hgt
          have : (qn : ℤ) * L ≤ ((r : ℤ) - 1) * L := mul_le_mul_of_nonneg_right (by omega) (by omega)
          nlinarith only [hdiv_qn, hrem_lo, hlt, this]
        · intro hle
          have : ((r : ℤ) - 1) * L ≤ ((qn : ℤ) - 1) * L := mul_le_mul_of_nonneg_right (by omega) (by omega)
          nlinarith only [hdiv_qn, hrem_hi, this]
      have hiff1 : ∀ r ∈ Finset.Icc 1 N, (x ≤ -(A + ((r - 1 : ℕ) : ℤ) * L)) ↔ r ≤ (if rem = 0 then qn + 1 else qn) := by
        intro r hr; have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrew : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
        rw [hrew]; split_ifs with hr0
        · constructor
          · intro hle; by_contra hgt; push Not at hgt
            have : ((qn : ℤ) + 1) * L ≤ ((r : ℤ) - 1) * L := mul_le_mul_of_nonneg_right (by omega) (by omega)
            nlinarith only [hdiv_qn, hr0, hle, this, hL_pos]
          · intro hle
            have : ((r : ℤ) - 1) * L ≤ (qn : ℤ) * L := mul_le_mul_of_nonneg_right (by omega) (by omega)
            nlinarith only [hdiv_qn, hr0, this]
        · have hrem_pos : 1 ≤ rem := by omega
          constructor
          · intro hle; by_contra hgt; push Not at hgt
            have : (qn : ℤ) * L ≤ ((r : ℤ) - 1) * L := mul_le_mul_of_nonneg_right (by omega) (by omega)
            nlinarith only [hdiv_qn, hrem_pos, hle, this]
          · intro hle
            have : ((r : ℤ) - 1) * L ≤ ((qn : ℤ) - 1) * L := mul_le_mul_of_nonneg_right (by omega) (by omega)
            nlinarith only [hdiv_qn, hrem_hi, this]
      have hcg1 : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if x ≤ -(A + ((r - 1 : ℕ) : ℤ) * L) then (1 : ℝ) else 0) =
          ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if r ≤ (if rem = 0 then qn + 1 else qn) then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun r hr => by simp only [hiff1 r hr]
      have hcg2 : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if x < -(A + ((r - 1 : ℕ) : ℤ) * L) then (1 : ℝ) else 0) =
          ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if r ≤ qn then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun r hr => by simp only [hiff2 r hr]
      rw [hcg1, hcg2, hsum_le _ hqn_leN, hsum_le qn (by split_ifs at hqn_leN <;> omega)]
      by_cases hr0 : rem = 0
      · simp only [hr0, ↓reduceIte]
        rcases Nat.even_or_odd qn with ⟨k, hk⟩ | ⟨k, hk⟩
        · have h1 : (qn + 1) % 2 ≠ 0 := by omega
          have h2 : qn % 2 = 0 := by omega
          simp [h1, h2]
        · have h1 : (qn + 1) % 2 = 0 := by omega
          have h2 : qn % 2 ≠ 0 := by omega
          simp [h1, h2]
      · simp only [hr0, ↓reduceIte]
        rcases Nat.even_or_odd qn with ⟨k, hk⟩ | ⟨k, hk⟩
        · have h1 : qn % 2 = 0 := by omega
          have hp : (-1 : ℝ) ^ qn = 1 := by rw [show qn = 2 * k by omega, pow_mul]; norm_num
          simp [h1, hp]
        · have h1 : qn % 2 ≠ 0 := by omega
          have hp : (-1 : ℝ) ^ qn = -1 := by rw [hk, pow_succ, pow_mul]; norm_num
          simp [h1, hp]

/-- Compact single-index signed interval identity (helper uniting even/odd blocks `j ∈ [-2N-1, 2N+1]`):
`P(∀ k ≤ N, -A < W_k < B) = ∑_{j ∈ [-2N-1, 2N+1]} (-1)^j P(j L - A < W_N < (j+1) L - A)` (`L = A + B`). -/
private theorem ssrw_asymmetric_signed_intervals_rj (N : ℕ) {A B : ℤ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ssrwProb N (fun w => ∀ k ≤ N, -A < ssrwPos k w ∧ ssrwPos k w < B) =
      ∑ j ∈ Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * (N : ℤ) + 1),
        (-1 : ℝ) ^ (Int.natAbs j) *
          ssrwProb N (fun w => j * (A + B) - A < ssrwPos N w ∧ ssrwPos N w < (j + 1) * (A + B) - A) := by
  classical
  rw [ssrw_asymmetric_reflection_max N hA hB]
  set L : ℤ := A + B
  have hpos_ref : ∀ r ∈ Finset.Icc 1 N,
      ssrwProb N (fun w => ∃ k ≤ N, B + ((r - 1 : ℕ) : ℤ) * L ≤ ssrwPos k w) =
        ssrwProb N (fun w => B + ((r - 1 : ℕ) : ℤ) * L ≤ ssrwPos N w) +
        ssrwProb N (fun w => B + ((r - 1 : ℕ) : ℤ) * L < ssrwPos N w) := fun r _ =>
    ssrw_reflection_max_ge N (by nlinarith)
  have hneg_ref : ∀ r ∈ Finset.Icc 1 N,
      ssrwProb N (fun w => ∃ k ≤ N, A + ((r - 1 : ℕ) : ℤ) * L ≤ ssrwPos k w) =
        ssrwProb N (fun w => ssrwPos N w ≤ -(A + ((r - 1 : ℕ) : ℤ) * L)) +
        ssrwProb N (fun w => ssrwPos N w < -(A + ((r - 1 : ℕ) : ℤ) * L)) := by
    intro r _
    rw [ssrw_reflection_max_ge N (by nlinarith)]
    congr 1
    · rw [← ssrwProb_neg]; apply ssrwProb_congr; intro w; rw [ssrwPos_neg]; omega
    · rw [← ssrwProb_neg]; apply ssrwProb_congr; intro w; rw [ssrwPos_neg]; omega
  -- Average `ssrw_asymmetric_pt_int_rj` over all `w : Fin N → Bool`!
  have hL_avg :
      1 + ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r *
          (ssrwProb N (fun w => ∃ k ≤ N, B + ((r - 1 : ℕ) : ℤ) * L ≤ ssrwPos k w) +
           ssrwProb N (fun w => ∃ k ≤ N, A + ((r - 1 : ℕ) : ℤ) * L ≤ ssrwPos k w)) =
        ssrwExp N (fun w =>
          (1 : ℝ) + ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r *
            ((if B + ((r - 1 : ℕ) : ℤ) * L ≤ ssrwPos N w then (1 : ℝ) else 0) +
             (if B + ((r - 1 : ℕ) : ℤ) * L < ssrwPos N w then (1 : ℝ) else 0) +
             (if ssrwPos N w ≤ -(A + ((r - 1 : ℕ) : ℤ) * L) then (1 : ℝ) else 0) +
             (if ssrwPos N w < -(A + ((r - 1 : ℕ) : ℤ) * L) then (1 : ℝ) else 0))) := by
    have h1 : ssrwExp N (fun _ => (1 : ℝ)) = 1 := by
      unfold ssrwExp
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
    rw [ssrwExp_add_rj, h1, ssrwExp_finset_sum_rj]
    congr 1; refine Finset.sum_congr rfl fun r hr => ?_
    rw [ssrwExp_const_mul_rj, hpos_ref r hr, hneg_ref r hr]
    congr 1
    rw [ssrwExp_add_rj, ssrwExp_add_rj, ssrwExp_add_rj]
    simp_rw [ssrwProb_sum_indicator_rj]; unfold ssrwExp
    ring
  rw [hL_avg]
  have hR_avg :
      ∑ j ∈ Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * (N : ℤ) + 1),
          (-1 : ℝ) ^ (Int.natAbs j) *
            ssrwProb N (fun w => j * L - A < ssrwPos N w ∧ ssrwPos N w < (j + 1) * L - A) =
        ssrwExp N (fun w =>
          ∑ j ∈ Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * (N : ℤ) + 1),
            (-1 : ℝ) ^ (Int.natAbs j) * (if j * L - A < ssrwPos N w ∧ ssrwPos N w < (j + 1) * L - A then (1 : ℝ) else 0)) := by
    rw [ssrwExp_finset_sum_rj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ssrwExp_const_mul_rj, ssrwProb_sum_indicator_rj]; rfl
  rw [hR_avg]
  exact ssrwExp_congr_rj N fun w => ssrw_asymmetric_pt_int_rj N hA hB (ssrwPos N w) (ssrwPos_abs_le_rj N w)

/-- **Theorem 1.2 (`ssrw_asymmetric_two_sided_reflection`) — Exact Asymmetric Endpoint-Interval Reflection Identity**:
For every `N : ℕ` and `A ≥ 1, B ≥ 1` (`L = A + B`),
`P(∀ k ≤ N, -A < W_k < B) = ∑_{k = -N}^N [P(2kL - A < W_N < 2kL + B) - P(2kL + B < W_N < 2kL + B + L)]`. -/
theorem ssrw_asymmetric_two_sided_reflection (N : ℕ) {A B : ℤ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ssrwProb N (fun w => ∀ k ≤ N, -A < ssrwPos k w ∧ ssrwPos k w < B) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (ssrwProb N (fun w => 2 * k * (A + B) - A < ssrwPos N w ∧ ssrwPos N w < 2 * k * (A + B) + B) -
         ssrwProb N (fun w => 2 * k * (A + B) + B < ssrwPos N w ∧ ssrwPos N w < 2 * k * (A + B) + B + (A + B))) := by
  classical
  rw [ssrw_asymmetric_signed_intervals_rj N hA hB]
  set L : ℤ := A + B
  let f : ℤ → ℝ := fun j =>
    (-1 : ℝ) ^ (Int.natAbs j) *
      ssrwProb N (fun w => j * L - A < ssrwPos N w ∧ ssrwPos N w < (j + 1) * L - A)
  -- Split `Finset.Icc (-(2N+1)) (2N+1)` into `j = -(2N+1)` (which vanishes!) + pairs `(2k, 2k+1)` for `k ∈ [-N, N]`!
  have hleft_zero : f (-(2 * (N : ℤ) + 1)) = 0 := by
    dsimp only [f]
    have hp0 : ssrwProb N (fun w => (-(2 * (N : ℤ) + 1)) * L - A < ssrwPos N w ∧
        ssrwPos N w < (-(2 * (N : ℤ) + 1) + 1) * L - A) = 0 := by
      have hfalse : ssrwProb N (fun w => (-(2 * (N : ℤ) + 1)) * L - A < ssrwPos N w ∧
          ssrwPos N w < (-(2 * (N : ℤ) + 1) + 1) * L - A) = ssrwProb N (fun _ => False) := by
        apply ssrwProb_congr; intro w; simp only [iff_false]; rintro ⟨_, h2⟩
        have hlo : -(N : ℤ) ≤ ssrwPos N w := (abs_le.mp (ssrwPos_abs_le_rj N w)).1
        nlinarith
      rw [hfalse, ssrwProb_sum_indicator_rj]; simp
    rw [hp0, mul_zero]
  have hIcc_split : Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * (N : ℤ) + 1) =
      insert (-(2 * (N : ℤ) + 1)) (Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ) + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  change ∑ j ∈ Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * (N : ℤ) + 1), f j = _
  rw [hIcc_split, Finset.sum_insert (by simp), hleft_zero, zero_add]
  have hpair_set : Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ) + 1) =
      (Finset.Icc (-(N : ℤ)) (N : ℤ)).biUnion (fun k => ({2 * k, 2 * k + 1} : Finset ℤ)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨j / 2, ⟨by omega, by omega⟩, ?_⟩
      omega
    · rintro ⟨k, ⟨h1, h2⟩, rfl | rfl⟩ <;> omega
  rw [hpair_set, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_pair (by omega : (2 * k : ℤ) ≠ 2 * k + 1)]
    dsimp only [f]
    have heven : (-1 : ℝ) ^ (Int.natAbs (2 * k)) = 1 := by
      have h2 : Int.natAbs (2 * k) = 2 * Int.natAbs k := by
        rw [Int.natAbs_mul]; norm_num
      rw [h2, pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (Int.natAbs (2 * k + 1)) = -1 := by
      have hpar : Int.natAbs (2 * k + 1) % 2 = 1 := by omega
      have hdecomp : Int.natAbs (2 * k + 1) = 2 * (Int.natAbs (2 * k + 1) / 2) + 1 := by omega
      rw [hdecomp, pow_succ, pow_mul]; norm_num
    rw [heven, hodd, one_mul, neg_one_mul, ← sub_eq_add_neg]
    congr 1
    · apply ssrwProb_congr; intro w
      have h1 : (2 * k + 1) * L - A = 2 * k * L + B := by dsimp only [L]; ring
      rw [h1]
    · apply ssrwProb_congr; intro w
      have h1 : (2 * k + 1) * L - A = 2 * k * L + B := by dsimp only [L]; ring
      have h2 : (2 * k + 1 + 1) * L - A = 2 * k * L + B + L := by dsimp only [L]; ring
      rw [h1, h2]
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> omega

/-! #### Zero-Infinite-Series Brownian Asymmetric Strip CDF `bmStripCDF a b` -/

/-- The `m`-th strictly decreasing positive term (`m ≥ 1`) in the alternating expansion of
`bmStripCDF a b`: `T_m(a, b) = (Φ(b + mL) - Φ(b + (m-1)L)) + (Φ(a + mL) - Φ(a + (m-1)L))`, `L = a + b`. -/
noncomputable def bmStripTerm (a b : ℝ) (m : ℕ) : ℝ :=
  (gaussianCDF (b + (m : ℝ) * (a + b)) - gaussianCDF (b + ((m - 1 : ℕ) : ℝ) * (a + b))) +
  (gaussianCDF (a + (m : ℝ) * (a + b)) - gaussianCDF (a + ((m - 1 : ℕ) : ℝ) * (a + b)))

/-- Finite alternating truncation `(Φ(b) - Φ(-a)) + ∑_{m=1}^R (-1)^m bmStripTerm a b m` of the
asymmetric Brownian strip exit CDF `P(∀ t ∈ [0, 1], -a ≤ B_t ≤ b)`. -/
noncomputable def bmStripCDFTrunc (a b : ℝ) (R : ℕ) : ℝ :=
  (gaussianCDF b - gaussianCDF (-a)) +
    ∑ m ∈ Finset.Icc 1 R, (-1 : ℝ) ^ m * bmStripTerm a b m

/-- Canonical zero-infinite-series Brownian asymmetric strip CDF
`bmStripCDF a b = P(∀ t ∈ [0, 1], -a ≤ B_t ≤ b)`, defined order-theoretically as the `sSup`
of monotone-increasing odd-truncated alternating finite sums. -/
noncomputable def bmStripCDF (a b : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b then sSup (Set.range (fun k : ℕ => bmStripCDFTrunc a b (2 * k + 1))) else 0

theorem bmStripCDF_nonpos_left {a : ℝ} (ha : a ≤ 0) (b : ℝ) : bmStripCDF a b = 0 := by
  unfold bmStripCDF; simp [not_lt.mpr ha]

theorem bmStripCDF_nonpos_right (a : ℝ) {b : ℝ} (hb : b ≤ 0) : bmStripCDF a b = 0 := by
  unfold bmStripCDF; simp [not_lt.mpr hb]

private theorem gaussianCDF_inc_strictAnti_rj {L : ℝ} (hL : 0 < L) :
    StrictAntiOn (fun t : ℝ => gaussianCDF (t + L) - gaussianCDF t) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
  · exact ((gaussianCDF_continuous.comp (continuous_id.add continuous_const)).sub gaussianCDF_continuous).continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    have hderiv : HasDerivAt (fun t => gaussianCDF (t + L) - gaussianCDF t)
        (gaussianPDF (x + L) - gaussianPDF x) x := by
      have h1 : HasDerivAt (fun t => t + L) 1 x := (hasDerivAt_id x).add_const L
      have h2 := (hasDerivAt_gaussianCDF (x + L)).comp x h1
      rw [mul_one] at h2
      exact h2.sub (hasDerivAt_gaussianCDF x)
    rw [hderiv.deriv, sub_neg]
    unfold gaussianPDF
    have hsq : x ^ 2 < (x + L) ^ 2 := by nlinarith
    have hexp : Real.exp (-((x + L) ^ 2 / 2)) < Real.exp (-(x ^ 2 / 2)) :=
      Real.exp_lt_exp.mpr (by linarith)
    exact mul_lt_mul_of_pos_left hexp (by positivity)

/-- Strict positivity and strict decrease of `bmStripTerm a b m` for all `m ≥ 1` (`a, b > 0`). -/
theorem bmStripTerm_strictAnti {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ m : ℕ, 1 ≤ m → 0 < bmStripTerm a b m) ∧
    (∀ m : ℕ, 1 ≤ m → bmStripTerm a b (m + 1) < bmStripTerm a b m) := by
  set L : ℝ := a + b
  have hL : 0 < L := by linarith
  have hanti := gaussianCDF_inc_strictAnti_rj hL
  constructor
  · intro m hm
    unfold bmStripTerm
    have h1 : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega)
    have hb_lt : b + ((m - 1 : ℕ) : ℝ) * L < b + (m : ℝ) * L := by nlinarith
    have ha_lt : a + ((m - 1 : ℕ) : ℝ) * L < a + (m : ℝ) * L := by nlinarith
    have hdb : 0 < gaussianCDF (b + (m : ℝ) * L) - gaussianCDF (b + ((m - 1 : ℕ) : ℝ) * L) :=
      sub_pos.mpr (gaussianCDF_strictMono hb_lt)
    have hda : 0 < gaussianCDF (a + (m : ℝ) * L) - gaussianCDF (a + ((m - 1 : ℕ) : ℝ) * L) :=
      sub_pos.mpr (gaussianCDF_strictMono ha_lt)
    linarith
  · intro m hm
    unfold bmStripTerm
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
    have hstep1 : b + ((m + 1 : ℕ) : ℝ) * L = (b + (m : ℝ) * L) + L := by push_cast; ring
    have hstep2 : b + (m : ℝ) * L = (b + ((m - 1 : ℕ) : ℝ) * L) + L := by rw [hcast]; ring
    have hstep3 : a + ((m + 1 : ℕ) : ℝ) * L = (a + (m : ℝ) * L) + L := by push_cast; ring
    have hstep4 : a + (m : ℝ) * L = (a + ((m - 1 : ℕ) : ℝ) * L) + L := by rw [hcast]; ring
    have hsub : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
    rw [hsub]
    have hlt_b : gaussianCDF ((b + (m : ℝ) * L) + L) - gaussianCDF (b + (m : ℝ) * L) <
        gaussianCDF ((b + ((m - 1 : ℕ) : ℝ) * L) + L) - gaussianCDF (b + ((m - 1 : ℕ) : ℝ) * L) :=
      hanti (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) (by rw [hcast]; nlinarith)
    have hlt_a : gaussianCDF ((a + (m : ℝ) * L) + L) - gaussianCDF (a + (m : ℝ) * L) <
        gaussianCDF ((a + ((m - 1 : ℕ) : ℝ) * L) + L) - gaussianCDF (a + ((m - 1 : ℕ) : ℝ) * L) :=
      hanti (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) (by rw [hcast]; nlinarith)
    rw [← hstep1, ← hstep2] at hlt_b
    rw [← hstep3, ← hstep4] at hlt_a
    linarith

private theorem bmStripCDFTrunc_step_rj (a b : ℝ) (R : ℕ) :
    bmStripCDFTrunc a b (R + 1) = bmStripCDFTrunc a b R + (-1 : ℝ) ^ (R + 1) * bmStripTerm a b (R + 1) := by
  unfold bmStripCDFTrunc
  have hI : Finset.Icc 1 (R + 1) = insert (R + 1) (Finset.Icc 1 R) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.sum_insert (by simp)]; ring

/-- **Theorem 1.3 (`bmStripCDF_sandwich`) — Exact Alternating Bracket for `bmStripCDF a b`**:
For all `a > 0, b > 0` and every `k : ℕ`,
`bmStripCDFTrunc a b (2k + 1) ≤ bmStripCDF a b ≤ bmStripCDFTrunc a b (2k)`,
with gap `bmStripTerm a b (2k + 1)`. -/
theorem bmStripCDF_sandwich {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    bmStripCDFTrunc a b (2 * k + 1) ≤ bmStripCDF a b ∧ bmStripCDF a b ≤ bmStripCDFTrunc a b (2 * k) := by
  rcases bmStripTerm_strictAnti ha hb with ⟨ht_pos, ht_anti⟩
  have hodd_mono : Monotone (fun j : ℕ => bmStripCDFTrunc a b (2 * j + 1)) := by
    refine monotone_nat_of_le_succ fun j => ?_
    have hstep : bmStripCDFTrunc a b (2 * (j + 1) + 1) =
        bmStripCDFTrunc a b (2 * j + 1) + (-1 : ℝ) ^ (2 * j + 2) * bmStripTerm a b (2 * j + 2) +
          (-1 : ℝ) ^ (2 * j + 3) * bmStripTerm a b (2 * j + 3) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, bmStripCDFTrunc_step_rj,
        show 2 * j + 2 = (2 * j + 1) + 1 by omega, bmStripCDFTrunc_step_rj]
    rw [hstep]
    have hp1 : (-1 : ℝ) ^ (2 * j + 2) = 1 := by
      rw [show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * j + 3) = -1 := by
      rw [show 2 * j + 3 = 2 * (j + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hp1, hp2]
    have hle := le_of_lt (ht_anti (2 * j + 2) (by omega))
    rw [show 2 * j + 2 + 1 = 2 * j + 3 by omega] at hle
    linarith
  have heven_anti : Antitone (fun j : ℕ => bmStripCDFTrunc a b (2 * j)) := by
    refine antitone_nat_of_succ_le fun j => ?_
    have hstep : bmStripCDFTrunc a b (2 * (j + 1)) =
        bmStripCDFTrunc a b (2 * j) + (-1 : ℝ) ^ (2 * j + 1) * bmStripTerm a b (2 * j + 1) +
          (-1 : ℝ) ^ (2 * j + 2) * bmStripTerm a b (2 * j + 2) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, bmStripCDFTrunc_step_rj, bmStripCDFTrunc_step_rj]
    rw [hstep]
    have hp1 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * j + 2) = 1 := by
      rw [show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul]; norm_num
    rw [hp1, hp2]
    have hle := le_of_lt (ht_anti (2 * j + 1) (by omega))
    rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega] at hle
    linarith
  have hodd_le_even_same : ∀ j : ℕ, bmStripCDFTrunc a b (2 * j + 1) ≤ bmStripCDFTrunc a b (2 * j) := by
    intro j; rw [bmStripCDFTrunc_step_rj]
    have hp : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hp]; linarith [ht_pos (2 * j + 1) (by omega)]
  have hodd_le_even : ∀ i j : ℕ, bmStripCDFTrunc a b (2 * i + 1) ≤ bmStripCDFTrunc a b (2 * j) := by
    intro i j
    calc bmStripCDFTrunc a b (2 * i + 1) ≤ bmStripCDFTrunc a b (2 * max i j + 1) := hodd_mono (le_max_left i j)
      _ ≤ bmStripCDFTrunc a b (2 * max i j) := hodd_le_even_same (max i j)
      _ ≤ bmStripCDFTrunc a b (2 * j) := heven_anti (le_max_right i j)
  have hbdd : BddAbove (Set.range (fun j : ℕ => bmStripCDFTrunc a b (2 * j + 1))) :=
    ⟨bmStripCDFTrunc a b 0, by rintro _ ⟨j, rfl⟩; exact hodd_le_even j 0⟩
  unfold bmStripCDF; simp only [ha, hb, and_self, ↓reduceIte]
  exact ⟨le_csSup hbdd ⟨k, rfl⟩, csSup_le (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hodd_le_even j k)⟩

/-- Exact algebraic equivalence between `bmStripCDFTrunc a b R` and the `Q`-tail sum
`1 + 2 ∑_{r=1}^R (-1)^r (Q(b + (r-1)L) + Q(a + (r-1)L)) + (-1)^{R+1}(Q(b + R L) + Q(a + R L))`. -/
private theorem bmStripCDFTrunc_eq_Q_sum_rj (a b : ℝ) (R : ℕ) :
    bmStripCDFTrunc a b R =
      1 + 2 * ∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ r *
          ((1 - gaussianCDF (b + ((r - 1 : ℕ) : ℝ) * (a + b))) +
           (1 - gaussianCDF (a + ((r - 1 : ℕ) : ℝ) * (a + b)))) +
        (-1 : ℝ) ^ (R + 1) *
          ((1 - gaussianCDF (b + (R : ℝ) * (a + b))) +
           (1 - gaussianCDF (a + (R : ℝ) * (a + b)))) := by
  induction R with
  | zero =>
      unfold bmStripCDFTrunc; simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty,
        mul_zero, add_zero, zero_add, pow_one, Nat.cast_zero, zero_mul, gaussianCDF_neg]; ring
  | succ R ih =>
      rw [bmStripCDFTrunc_step_rj, ih]
      have hI : Finset.Icc 1 (R + 1) = insert (R + 1) (Finset.Icc 1 R) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp)]
      unfold bmStripTerm
      have hsub : ((R + 1 - 1 : ℕ) : ℝ) = (R : ℝ) := by simp
      rw [hsub, pow_succ (-1 : ℝ) (R + 1)]
      ring

/-- Symmetry `bmStripCDF a b = bmStripCDF b a`. -/
theorem bmStripCDF_symm (a b : ℝ) : bmStripCDF a b = bmStripCDF b a := by
  have hterm : ∀ m : ℕ, bmStripTerm a b m = bmStripTerm b a m := fun m => by
    unfold bmStripTerm; rw [add_comm a b]; ring
  have htrunc : ∀ R : ℕ, bmStripCDFTrunc a b R = bmStripCDFTrunc b a R := fun R => by
    unfold bmStripCDFTrunc; rw [gaussianCDF_neg, gaussianCDF_neg]
    simp_rw [hterm]; ring
  unfold bmStripCDF; simp_rw [htrunc, and_comm (a := 0 < a)]

/-- **Theorem 1.4 (`bmStripCDF_diag_eq_bmSupCDF`)**: On the diagonal `a = b = z`,
`bmStripCDF z z = bmSupCDF z` for EVERY `z : ℝ`! -/
theorem bmStripCDF_diag_eq_bmSupCDF (z : ℝ) : bmStripCDF z z = bmSupCDF z := by
  by_cases hz : 0 < z
  · apply le_antisymm <;> refine le_of_forall_pos_le_add fun ε hε => ?_
    · set K : ℕ := max (⌈1 / z⌉₊ + 1) (⌈Real.sqrt (2 * Real.log (16 / ε + 1)) / z⌉₊ + 1)
      have hKz1 : 1 ≤ (K : ℝ) * z := by
        have h1 : 1 / z ≤ (K : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_max_left _ _)))
        exact (div_le_iff₀ hz).mp h1
      have h2Kz : 1 ≤ ((2 * K : ℕ) : ℝ) * (2 * z) := by push_cast; nlinarith
      have h4K1 : 1 ≤ ((4 * K + 1 : ℕ) : ℝ) * z := by push_cast; nlinarith
      have hexp_lt : ∀ {u : ℝ}, ((2 * K : ℕ) : ℝ) * z ≤ u → 1 - gaussianCDF u < ε / 16 := by
        intro u hu
        have hu1 : 1 ≤ u := by push_cast at hu; nlinarith
        have hKrt : Real.sqrt (2 * Real.log (16 / ε + 1)) / z < (K : ℝ) := by
          have : (⌈Real.sqrt (2 * Real.log (16 / ε + 1)) / z⌉₊ : ℝ) < (K : ℝ) :=
            Nat.cast_lt.mpr (lt_of_lt_of_le (by omega) (le_max_right _ _))
          exact lt_of_le_of_lt (Nat.le_ceil _) this
        have hKu : Real.sqrt (2 * Real.log (16 / ε + 1)) < u := by
          have h1 := (div_lt_iff₀ hz).mp hKrt
          push_cast at hu; linarith
        have hsq : 2 * Real.log (16 / ε + 1) < u ^ 2 := by
          have hnn : 0 ≤ 2 * Real.log (16 / ε + 1) := by
            have : 1 ≤ 16 / ε + 1 := by linarith [div_pos (by norm_num : (0 : ℝ) < 16) hε]
            linarith [Real.log_nonneg this]
          have h2 := mul_lt_mul'' hKu hKu (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          rw [Real.mul_self_sqrt hnn, ← sq] at h2; exact h2
        calc 1 - gaussianCDF u ≤ Real.exp (-(u ^ 2 / 2)) := one_sub_gaussianCDF_le hu1
          _ < Real.exp (-Real.log (16 / ε + 1)) := Real.exp_lt_exp.mpr (by linarith)
          _ = (16 / ε + 1)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ < ε / 16 := by
              rw [inv_lt_comm₀ (by positivity) (by positivity)]
              have : (ε / 16)⁻¹ = 16 / ε := by field_simp [ne_of_gt hε]
              rw [this]; linarith
      have hs1 := (bmStripCDF_sandwich hz hz K).2
      have hs2 := (bmSupCDF_sandwich hz K).1
      have hQ := bmStripCDFTrunc_eq_Q_sum_rj z z (2 * K)
      have hsum_eq : bmStripCDFTrunc z z (2 * K) = bmSupCDFTrunc z (2 * K) +
          (-1 : ℝ) ^ (2 * K + 1) * (2 * (1 - gaussianCDF (z + ((2 * K : ℕ) : ℝ) * (z + z)))) := by
        rw [hQ]; unfold bmSupCDFTrunc
        have hS : 2 * ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ r *
            ((1 - gaussianCDF (z + ((r - 1 : ℕ) : ℝ) * (z + z))) +
             (1 - gaussianCDF (z + ((r - 1 : ℕ) : ℝ) * (z + z)))) =
            4 * ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ r * (1 - gaussianCDF (((2 * r - 1 : ℕ) : ℝ) * z)) := by
          calc 2 * ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ r *
                ((1 - gaussianCDF (z + ((r - 1 : ℕ) : ℝ) * (z + z))) +
                 (1 - gaussianCDF (z + ((r - 1 : ℕ) : ℝ) * (z + z))))
              = 2 * ∑ r ∈ Finset.Icc 1 (2 * K),
                  2 * ((-1 : ℝ) ^ r * (1 - gaussianCDF (((2 * r - 1 : ℕ) : ℝ) * z))) := by
                congr 1; refine Finset.sum_congr rfl fun r hr => ?_
                have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
                have harg : z + ((r - 1 : ℕ) : ℝ) * (z + z) = ((2 * r - 1 : ℕ) : ℝ) * z := by
                  have h1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
                  have h2 : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
                    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; rfl
                  rw [h1, h2]; ring
                rw [harg]; ring
            _ = 4 * ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ r * (1 - gaussianCDF (((2 * r - 1 : ℕ) : ℝ) * z)) := by
                rw [← Finset.mul_sum]; ring
        rw [hS]; ring
      have hstep_sup : bmSupCDFTrunc z (2 * K + 1) =
          bmSupCDFTrunc z (2 * K) - 4 * (1 - gaussianCDF (((4 * K + 1 : ℕ) : ℝ) * z)) := by
        unfold bmSupCDFTrunc
        have hI : Finset.Icc 1 (2 * K + 1) = insert (2 * K + 1) (Finset.Icc 1 (2 * K)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        have hp : (-1 : ℝ) ^ (2 * K + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hp, show 2 * (2 * K + 1) - 1 = 4 * K + 1 by omega]; ring
      have he1 := hexp_lt (u := z + ((2 * K : ℕ) : ℝ) * (z + z)) (by push_cast; nlinarith)
      have he2 := hexp_lt (u := ((4 * K + 1 : ℕ) : ℝ) * z) (by push_cast; nlinarith)
      have hp_odd : (-1 : ℝ) ^ (2 * K + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hp_odd] at hsum_eq
      have hnn1 : 0 ≤ 1 - gaussianCDF (z + ((2 * K : ℕ) : ℝ) * (z + z)) := by
        linarith [(gaussianCDF_pos_and_lt_one (z + ((2 * K : ℕ) : ℝ) * (z + z))).2]
      linarith
    · set K : ℕ := max (⌈1 / z⌉₊ + 1) (⌈Real.sqrt (2 * Real.log (16 / ε + 1)) / z⌉₊ + 1)
      have hKz1 : 1 ≤ (K : ℝ) * z := by
        have h1 : 1 / z ≤ (K : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_max_left _ _)))
        exact (div_le_iff₀ hz).mp h1
      have hexp_lt : ∀ {u : ℝ}, ((2 * K : ℕ) : ℝ) * z ≤ u → 1 - gaussianCDF u < ε / 16 := by
        intro u hu
        have hu1 : 1 ≤ u := by push_cast at hu; nlinarith
        have hKrt : Real.sqrt (2 * Real.log (16 / ε + 1)) / z < (K : ℝ) := by
          have : (⌈Real.sqrt (2 * Real.log (16 / ε + 1)) / z⌉₊ : ℝ) < (K : ℝ) :=
            Nat.cast_lt.mpr (lt_of_lt_of_le (by omega) (le_max_right _ _))
          exact lt_of_le_of_lt (Nat.le_ceil _) this
        have hKu : Real.sqrt (2 * Real.log (16 / ε + 1)) < u := by
          have h1 := (div_lt_iff₀ hz).mp hKrt
          push_cast at hu; linarith
        have hsq : 2 * Real.log (16 / ε + 1) < u ^ 2 := by
          have hnn : 0 ≤ 2 * Real.log (16 / ε + 1) := by
            have : 1 ≤ 16 / ε + 1 := by linarith [div_pos (by norm_num : (0 : ℝ) < 16) hε]
            linarith [Real.log_nonneg this]
          have h2 := mul_lt_mul'' hKu hKu (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          rw [Real.mul_self_sqrt hnn, ← sq] at h2; exact h2
        calc 1 - gaussianCDF u ≤ Real.exp (-(u ^ 2 / 2)) := one_sub_gaussianCDF_le hu1
          _ < Real.exp (-Real.log (16 / ε + 1)) := Real.exp_lt_exp.mpr (by linarith)
          _ = (16 / ε + 1)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ < ε / 16 := by
              rw [inv_lt_comm₀ (by positivity) (by positivity)]
              have : (ε / 16)⁻¹ = 16 / ε := by field_simp [ne_of_gt hε]
              rw [this]; linarith
      have hs1 := (bmSupCDF_sandwich hz K).2
      have hs2 := (bmStripCDF_sandwich hz hz K).1
      have hQ := bmStripCDFTrunc_eq_Q_sum_rj z z (2 * K + 1)
      have hsum_eq : bmStripCDFTrunc z z (2 * K + 1) = bmSupCDFTrunc z (2 * K + 1) +
          (-1 : ℝ) ^ (2 * K + 2) * (2 * (1 - gaussianCDF (z + ((2 * K + 1 : ℕ) : ℝ) * (z + z)))) := by
        rw [hQ]; unfold bmSupCDFTrunc
        have hS : 2 * ∑ r ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ r *
            ((1 - gaussianCDF (z + ((r - 1 : ℕ) : ℝ) * (z + z))) +
             (1 - gaussianCDF (z + ((r - 1 : ℕ) : ℝ) * (z + z)))) =
            4 * ∑ r ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ r * (1 - gaussianCDF (((2 * r - 1 : ℕ) : ℝ) * z)) := by
          calc 2 * ∑ r ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ r *
                ((1 - gaussianCDF (z + ((r - 1 : ℕ) : ℝ) * (z + z))) +
                 (1 - gaussianCDF (z + ((r - 1 : ℕ) : ℝ) * (z + z))))
              = 2 * ∑ r ∈ Finset.Icc 1 (2 * K + 1),
                  2 * ((-1 : ℝ) ^ r * (1 - gaussianCDF (((2 * r - 1 : ℕ) : ℝ) * z))) := by
                congr 1; refine Finset.sum_congr rfl fun r hr => ?_
                have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
                have harg : z + ((r - 1 : ℕ) : ℝ) * (z + z) = ((2 * r - 1 : ℕ) : ℝ) * z := by
                  have h1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
                  have h2 : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
                    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; rfl
                  rw [h1, h2]; ring
                rw [harg]; ring
            _ = 4 * ∑ r ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ r * (1 - gaussianCDF (((2 * r - 1 : ℕ) : ℝ) * z)) := by
                rw [← Finset.mul_sum]; ring
        rw [hS]; ring
      have hstep_sup : bmSupCDFTrunc z (2 * K + 1) =
          bmSupCDFTrunc z (2 * K) - 4 * (1 - gaussianCDF (((4 * K + 1 : ℕ) : ℝ) * z)) := by
        unfold bmSupCDFTrunc
        have hI : Finset.Icc 1 (2 * K + 1) = insert (2 * K + 1) (Finset.Icc 1 (2 * K)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        have hp : (-1 : ℝ) ^ (2 * K + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hp, show 2 * (2 * K + 1) - 1 = 4 * K + 1 by omega]; ring
      have he2 := hexp_lt (u := ((4 * K + 1 : ℕ) : ℝ) * z) (by push_cast; nlinarith)
      have hp_ev : (-1 : ℝ) ^ (2 * K + 2) = 1 := by
        rw [show 2 * K + 2 = 2 * (K + 1) by omega, pow_mul]; norm_num
      rw [hp_ev] at hsum_eq
      have hnn1 : 0 ≤ 1 - gaussianCDF (z + ((2 * K + 1 : ℕ) : ℝ) * (z + z)) := by
        linarith [(gaussianCDF_pos_and_lt_one (z + ((2 * K + 1 : ℕ) : ℝ) * (z + z))).2]
      linarith
  · rw [bmStripCDF_nonpos_left (not_lt.mp hz), bmSupCDF_nonpos (not_lt.mp hz)]

/-! #### Exact SSRW Convergence to `bmStripCDF a b` & Global `1`-Lipschitzness -/

private theorem gaussianCDF_lipschitz_one_rj (x y : ℝ) :
    |gaussianCDF x - gaussianCDF y| ≤ |x - y| := by
  have h := gaussianCDF_lipschitz x y
  have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hdiv : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; exact hpi
  exact le_trans h (by nlinarith [abs_nonneg (x - y)])

private theorem ssrw_max_ge_tendsto_rj {u : ℝ} (hu : 0 < u) :
    Filter.Tendsto
      (fun N : ℕ => ssrwProb N (fun w => ∃ k ≤ N, u * Real.sqrt (N : ℝ) ≤ (ssrwPos k w : ℝ)))
      Filter.atTop (nhds (2 * (1 - gaussianCDF u))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ N ≥ N₁, (1205 : ℝ) / Real.sqrt (N : ℝ) < ε / 2 ∧
      1 / Real.sqrt (N : ℝ) < ε / 4 := by
    set M : ℕ := max 4 (⌈(2500 / ε) ^ 2⌉₊ + 4)
    refine ⟨M, by dsimp only [M]; omega, fun N hN => ?_⟩
    have h1 : (2500 / ε) ^ 2 < (N : ℝ) := by
      have : (⌈(2500 / ε) ^ 2⌉₊ : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by dsimp only [M] at hN; omega)
      exact lt_of_le_of_lt (Nat.le_ceil _) this
    have hrt : 2500 / ε < Real.sqrt (N : ℝ) := by
      have := Real.sqrt_lt_sqrt (by positivity) h1; rwa [Real.sqrt_sq (by positivity)] at this
    have hrt_pos : 0 < Real.sqrt (N : ℝ) := lt_of_le_of_lt (by positivity) hrt
    have hmul : 2500 < Real.sqrt (N : ℝ) * ε := (div_lt_iff₀ hε).mp hrt
    constructor
    · rw [div_lt_div_iff₀ hrt_pos (by norm_num)]; linarith
    · rw [div_lt_div_iff₀ hrt_pos (by norm_num)]; linarith
  refine ⟨N₁, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans hN₁.1 hN
  have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  set h_nat : ℕ := ⌈u * Real.sqrt (N : ℝ)⌉₊
  have hh_pos : (0 : ℤ) ≤ (h_nat : ℤ) := by omega
  have hev_eq : ssrwProb N (fun w => ∃ k ≤ N, u * Real.sqrt (N : ℝ) ≤ (ssrwPos k w : ℝ)) =
      ssrwProb N (fun w => ∃ k ≤ N, (h_nat : ℤ) ≤ ssrwPos k w) := by
    apply ssrwProb_congr; intro w; constructor
    · rintro ⟨k, hkN, hku⟩
      refine ⟨k, hkN, ?_⟩
      have hnn : 0 ≤ ssrwPos k w := by
        have hpos : (0 : ℝ) < (ssrwPos k w : ℝ) := lt_of_lt_of_le (mul_pos hu hrt_pos) hku
        exact_mod_cast le_of_lt hpos
      have hceil : (h_nat : ℤ) ≤ ssrwPos k w := by
        have hnat_eq : ((Int.toNat (ssrwPos k w) : ℕ) : ℝ) = (ssrwPos k w : ℝ) := by
          rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hnn]
        have hle : h_nat ≤ Int.toNat (ssrwPos k w) := Nat.ceil_le.mpr (by rw [hnat_eq]; exact hku)
        have hZ : (h_nat : ℤ) ≤ (Int.toNat (ssrwPos k w) : ℤ) := Int.ofNat_le.mpr hle
        rwa [Int.toNat_of_nonneg hnn] at hZ
      exact hceil
    · rintro ⟨k, hkN, hkh⟩
      refine ⟨k, hkN, le_trans (Nat.le_ceil _) (by exact_mod_cast hkh)⟩
  rw [hev_eq, ssrw_reflection_max_ge N hh_pos]
  -- Bound `P(W_N ≥ h_nat)` and `P(W_N > h_nat)` via `ssrw_berry_esseen` and `ssrw_berry_esseen_lt`!
  have hP1 : ssrwProb N (fun w => (h_nat : ℤ) ≤ ssrwPos N w) =
      1 - ssrwProb N (fun w => (ssrwPos N w : ℝ) < ((h_nat : ℝ) / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)) := by
    rw [← ssrwProb_compl]; apply ssrwProb_congr; intro w
    rw [div_mul_cancel₀ _ (ne_of_gt hrt_pos), not_lt]; exact Int.cast_le.symm
  have hP2 : ssrwProb N (fun w => (h_nat : ℤ) < ssrwPos N w) =
      1 - ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ ((h_nat : ℝ) / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)) := by
    rw [← ssrwProb_compl]; apply ssrwProb_congr; intro w
    rw [div_mul_cancel₀ _ (ne_of_gt hrt_pos), not_le]; exact Int.cast_lt.symm
  rw [hP1, hP2]
  have hbe1 := ssrw_berry_esseen_lt hN1 ((h_nat : ℝ) / Real.sqrt (N : ℝ))
  have hbe2 := ssrw_berry_esseen hN1 ((h_nat : ℝ) / Real.sqrt (N : ℝ))
  have hlip := gaussianCDF_lipschitz_one_rj ((h_nat : ℝ) / Real.sqrt (N : ℝ)) u
  have hdiff_u : |(h_nat : ℝ) / Real.sqrt (N : ℝ) - u| ≤ 1 / Real.sqrt (N : ℝ) := by
    have hlo : u * Real.sqrt (N : ℝ) ≤ (h_nat : ℝ) := Nat.le_ceil _
    have hhi : (h_nat : ℝ) < u * Real.sqrt (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [abs_of_nonneg (by rw [sub_nonneg, le_div_iff₀ hrt_pos]; exact hlo)]
    rw [sub_le_iff_le_add,
      show (1 : ℝ) / Real.sqrt (N : ℝ) + u = (1 + u * Real.sqrt (N : ℝ)) / Real.sqrt (N : ℝ) by
        rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hrt_pos)],
      div_le_div_iff_of_pos_right hrt_pos]
    linarith
  have hΦ_diff : |gaussianCDF ((h_nat : ℝ) / Real.sqrt (N : ℝ)) - gaussianCDF u| ≤ 1 / Real.sqrt (N : ℝ) :=
    le_trans hlip hdiff_u
  rcases hN₁.2 N hN with ⟨hε1, hε2⟩
  have hsum_div : (601 : ℝ) / Real.sqrt (N : ℝ) + 600 / Real.sqrt (N : ℝ) + 2 * (1 / Real.sqrt (N : ℝ)) ≤
      1205 / Real.sqrt (N : ℝ) := by
    rw [show (2 : ℝ) * (1 / Real.sqrt (N : ℝ)) = 2 / Real.sqrt (N : ℝ) by ring, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hrt_pos)
  rw [Real.dist_eq]
  have hbe1' := abs_le.mp hbe1
  have hbe2' := abs_le.mp hbe2
  have hΦ' := abs_le.mp hΦ_diff
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem tendsto_finset_sum_rj {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem ssrw_asymmetric_strip_tail_rj {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε)
    {K N : ℕ} (hKL2 : 2 ≤ (K : ℝ) * ((a + b) ^ 2)) (hK_log : Real.log (128 / ε + 2) < (K : ℝ))
    (hNR : 2 * K ≤ N) (hN1 : 1 ≤ N) :
    |∑ r ∈ Finset.Icc (2 * K + 1) N, (-1 : ℝ) ^ r *
      (ssrwProb N (fun w => ∃ k ≤ N, (⌈b * Real.sqrt (N : ℝ)⌉₊ : ℤ) +
          ((r - 1 : ℕ) : ℤ) * ((⌈a * Real.sqrt (N : ℝ)⌉₊ : ℤ) + (⌈b * Real.sqrt (N : ℝ)⌉₊ : ℤ)) ≤ ssrwPos k w) +
       ssrwProb N (fun w => ∃ k ≤ N, (⌈a * Real.sqrt (N : ℝ)⌉₊ : ℤ) +
          ((r - 1 : ℕ) : ℤ) * ((⌈a * Real.sqrt (N : ℝ)⌉₊ : ℤ) + (⌈b * Real.sqrt (N : ℝ)⌉₊ : ℤ)) ≤ ssrwPos k w))| <
      ε / 4 := by
  set L : ℝ := a + b
  have hL : 0 < L := by linarith
  set R : ℕ := 2 * K
  set A_N : ℕ := ⌈a * Real.sqrt (N : ℝ)⌉₊
  set B_N : ℕ := ⌈b * Real.sqrt (N : ℝ)⌉₊
  have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hA1 : (1 : ℤ) ≤ (A_N : ℤ) := by
    have : 1 ≤ A_N := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (mul_pos ha hrt_pos)))
    exact_mod_cast this
  have hB1 : (1 : ℤ) ≤ (B_N : ℤ) := by
    have : 1 ≤ B_N := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (mul_pos hb hrt_pos)))
    exact_mod_cast this
  have hterm_le : ∀ r ∈ Finset.Icc (R + 1) N,
      |(-1 : ℝ) ^ r *
        (ssrwProb N (fun w => ∃ k ≤ N, (B_N : ℤ) + ((r - 1 : ℕ) : ℤ) * ((A_N : ℤ) + (B_N : ℤ)) ≤ ssrwPos k w) +
         ssrwProb N (fun w => ∃ k ≤ N, (A_N : ℤ) + ((r - 1 : ℕ) : ℤ) * ((A_N : ℤ) + (B_N : ℤ)) ≤ ssrwPos k w))| ≤
        4 * ((1 / 2 : ℝ) ^ (r - 1)) := by
    intro r hr
    have hrR : R + 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (add_nonneg (ssrwProb_nonneg _ _) (ssrwProb_nonneg _ _))]
    have hbd_one : ∀ (C : ℕ), (1 : ℤ) ≤ (C : ℤ) →
        ssrwProb N (fun w => ∃ k ≤ N, (C : ℤ) + ((r - 1 : ℕ) : ℤ) * ((A_N : ℤ) + (B_N : ℤ)) ≤ ssrwPos k w) ≤
          2 * ((1 / 2 : ℝ) ^ (r - 1)) := by
      intro C hC
      set H : ℤ := (C : ℤ) + ((r - 1 : ℕ) : ℤ) * ((A_N : ℤ) + (B_N : ℤ))
      have hH0 : 0 ≤ H := by dsimp only [H]; nlinarith only [hC, hA1, hB1, show (0 : ℤ) ≤ ((r - 1 : ℕ) : ℤ) by omega]
      rw [ssrw_reflection_max_ge N hH0]
      have hmono : ssrwProb N (fun w => H < ssrwPos N w) ≤ ssrwProb N (fun w => H ≤ ssrwPos N w) :=
        ssrwProb_mono N fun w hw => le_of_lt hw
      have hH_ge : ((r - 1 : ℕ) : ℝ) * L * Real.sqrt (N : ℝ) ≤ (H : ℝ) := by
        dsimp only [H, L]; push_cast
        have h1 := Nat.le_ceil (a * Real.sqrt (N : ℝ))
        have h2 := Nat.le_ceil (b * Real.sqrt (N : ℝ))
        nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) C, Nat.cast_nonneg (α := ℝ) (r - 1)]
      have hge : ssrwProb N (fun w => H ≤ ssrwPos N w) ≤
          ssrwProb N (fun w => ((r - 1 : ℕ) : ℝ) * L * Real.sqrt (N : ℝ) ≤ (ssrwPos N w : ℝ)) :=
        ssrwProb_mono N fun w hw => le_trans hH_ge (by exact_mod_cast hw)
      have hhoeff := ssrw_hoeffding_one_sided hN1 (lam := ((r - 1 : ℕ) : ℝ) * L * Real.sqrt (N : ℝ)) (by positivity)
      have hexp_eq : -((((r - 1 : ℕ) : ℝ) * L * Real.sqrt (N : ℝ)) ^ 2 / (2 * (N : ℝ))) =
          -((((r - 1 : ℕ) : ℝ) * L) ^ 2) / 2 := by
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
        rw [mul_pow, Real.sq_sqrt (le_of_lt hNpos)]
        field_simp [ne_of_gt hNpos]
      have hexp_le : Real.exp (-((((r - 1 : ℕ) : ℝ) * L) ^ 2) / 2) ≤ (1 / 2 : ℝ) ^ (r - 1) := by
        have hr_ge : (K : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by dsimp only [R] at hrR; omega)
        have hRL2 : 2 ≤ ((r - 1 : ℕ) : ℝ) * (L ^ 2) := by
          nlinarith only [hr_ge, hKL2, sq_pos_of_pos hL]
        have harg_le : -((((r - 1 : ℕ) : ℝ) * L) ^ 2) / 2 ≤ -((r - 1 : ℕ) : ℝ) * Real.log 2 := by
          have hlog2_le : Real.log 2 ≤ 1 := by
            have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
            have := Real.log_lt_log (by norm_num) h2lt; rw [Real.log_exp] at this; linarith
          have hsq : -((((r - 1 : ℕ) : ℝ) * L) ^ 2) / 2 = -(((r - 1 : ℕ) : ℝ) * (((r - 1 : ℕ) : ℝ) * L ^ 2 / 2)) := by ring
          rw [hsq]; nlinarith only [hRL2, hlog2_le, Nat.cast_nonneg (α := ℝ) (r - 1)]
        calc Real.exp (-((((r - 1 : ℕ) : ℝ) * L) ^ 2) / 2)
            ≤ Real.exp (-((r - 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr harg_le
          _ = (1 / 2 : ℝ) ^ (r - 1) := by
              rw [show -((r - 1 : ℕ) : ℝ) * Real.log 2 = ((r - 1 : ℕ) : ℝ) * Real.log (1 / 2) by
                rw [one_div, Real.log_inv]; ring]
              rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [hexp_eq] at hhoeff
      linarith only [hmono, hge, hhoeff, hexp_le]
    linarith only [hbd_one B_N hB1, hbd_one A_N hA1]
  have hsum_abs := Finset.abs_sum_le_sum_abs
    (fun r => (-1 : ℝ) ^ r *
      (ssrwProb N (fun w => ∃ k ≤ N, (B_N : ℤ) + ((r - 1 : ℕ) : ℤ) * ((A_N : ℤ) + (B_N : ℤ)) ≤ ssrwPos k w) +
       ssrwProb N (fun w => ∃ k ≤ N, (A_N : ℤ) + ((r - 1 : ℕ) : ℤ) * ((A_N : ℤ) + (B_N : ℤ)) ≤ ssrwPos k w)))
    (Finset.Icc (R + 1) N)
  have hgeom : ∑ r ∈ Finset.Icc (R + 1) N, (4 : ℝ) * ((1 / 2 : ℝ) ^ (r - 1)) ≤ 8 * (1 / 2 : ℝ) ^ R := by
    have haux : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((1 / 2 : ℝ) ^ (R + j)) ≤ 2 * (1 / 2 : ℝ) ^ R := by
      intro m
      have hpow : ∀ j : ℕ, (1 / 2 : ℝ) ^ (R + j) = (1 / 2 : ℝ) ^ R * (1 / 2 : ℝ) ^ j := fun j => pow_add _ _ _
      simp_rw [hpow, ← Finset.mul_sum]
      have hg : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j ≤ 2 := by
        have hgs := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) m
        have hrew : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ m) := by ring
        rw [hgs, hrew]; have hnn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
        linarith only [hnn]
      have hmul := mul_le_mul_of_nonneg_left hg (pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) R)
      linarith only [hmul]
    have hshift : ∑ r ∈ Finset.Icc (R + 1) N, (4 : ℝ) * ((1 / 2 : ℝ) ^ (r - 1)) =
        4 * ∑ j ∈ Finset.range (N - R), (1 / 2 : ℝ) ^ (R + j) := by
      rw [← Finset.mul_sum]; congr 1
      refine Finset.sum_bij (fun r _ => r - (R + 1)) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
      · intro r₁ h1 r₂ h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨R + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; simp only [Finset.mem_Icc] at hr; congr 1; omega
    rw [hshift]; linarith only [haux (N - R)]
  have hpow_lt : 8 * (1 / 2 : ℝ) ^ R < ε / 4 := by
    have h2R : Real.exp (Real.log (128 / ε + 2)) < (2 : ℝ) ^ R := by
      have h1 : Real.log (128 / ε + 2) < (R : ℝ) * Real.log 2 := by
        have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
          have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          have h2 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith only [this]
          have h3 : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith only [h1, h2, Real.exp_pos (1 / 2 : ℝ)]
          have := Real.log_lt_log (Real.exp_pos _) h3; rwa [Real.log_exp] at this
        have hRcast : (R : ℝ) = 2 * (K : ℝ) := by dsimp only [R]; push_cast; rfl
        nlinarith only [hK_log, hlog2_gt, hRcast, Nat.cast_nonneg (α := ℝ) K]
      calc Real.exp (Real.log (128 / ε + 2)) < Real.exp ((R : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr h1
        _ = (2 : ℝ) ^ R := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [Real.exp_log (by positivity)] at h2R
    rw [one_div, inv_pow, mul_inv_lt_iff₀ (by positivity)]
    have h128 : 128 / ε = 4 * (32 / ε) := by ring
    have h32 : 32 / ε < (2 : ℝ) ^ R := by linarith only [h2R, h128, div_pos (by norm_num : (0 : ℝ) < 32) hε]
    have hmul := (div_lt_iff₀ hε).mp h32
    linarith only [hmul]
  exact lt_of_le_of_lt (le_trans hsum_abs (le_trans (Finset.sum_le_sum hterm_le) hgeom)) hpow_lt

/-- **Theorem 1.5 (`ssrw_asymmetric_strip_tendsto`) — Exact SSRW Convergence to `bmStripCDF a b`**:
For all `a > 0, b > 0`,
`lim_{N → ∞} P(∀ k ≤ N, -a √N < W_k < b √N) = bmStripCDF a b`. -/
theorem ssrw_asymmetric_strip_tendsto {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto
      (fun N : ℕ => ssrwProb N (fun w => ∀ k ≤ N, -(a * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ) ∧
        (ssrwPos k w : ℝ) < b * Real.sqrt (N : ℝ)))
      Filter.atTop (nhds (bmStripCDF a b)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set L : ℝ := a + b
  have hL : 0 < L := by linarith
  -- Choose truncation order `R = 2 * K` large enough that both Gaussian tail and SSRW Hoeffding tail are `< ε / 8`!
  set K : ℕ := max (⌈4 / L⌉₊ + 2)
    (max (⌈Real.sqrt (8 * Real.log (64 / ε + 2)) / L⌉₊ + 2)
         (⌈2 / (L ^ 2) + Real.log (128 / ε + 2)⌉₊ + 4))
  have hKL_ge4 : 4 ≤ (K : ℝ) * L := by
    have h1 : 4 / L ≤ (K : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_max_left _ _)))
    exact (div_le_iff₀ hL).mp h1
  set R : ℕ := 2 * K
  have hR_ge4 : 4 ≤ R := by dsimp only [R, K]; omega
  -- 1. `|bmStripCDF a b - S_Q(a, b, R)| < ε / 4`!
  set S_Q : ℝ := 1 + 2 * ∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ r *
      ((1 - gaussianCDF (b + ((r - 1 : ℕ) : ℝ) * L)) +
       (1 - gaussianCDF (a + ((r - 1 : ℕ) : ℝ) * L)))
  have hQ_tail : ∀ {u : ℝ}, (K : ℝ) * L ≤ u → 1 - gaussianCDF u < ε / 32 := by
    intro u hu
    have hu1 : 1 ≤ u := by linarith
    have hKrt : Real.sqrt (8 * Real.log (64 / ε + 2)) / L < (K : ℝ) := by
      have : (⌈Real.sqrt (8 * Real.log (64 / ε + 2)) / L⌉₊ : ℝ) < (K : ℝ) :=
        Nat.cast_lt.mpr (lt_of_lt_of_le (by omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
      exact lt_of_le_of_lt (Nat.le_ceil _) this
    have hKu : Real.sqrt (8 * Real.log (64 / ε + 2)) < u := lt_of_lt_of_le ((div_lt_iff₀ hL).mp hKrt) hu
    have hnn : 0 ≤ 8 * Real.log (64 / ε + 2) := by
      have : 1 ≤ 64 / ε + 2 := by linarith [div_pos (by norm_num : (0 : ℝ) < 64) hε]
      linarith [Real.log_nonneg this]
    have hsq : 8 * Real.log (64 / ε + 2) < u ^ 2 := by
      have h2 := mul_lt_mul'' hKu hKu (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hnn, ← sq] at h2; exact h2
    calc 1 - gaussianCDF u ≤ Real.exp (-(u ^ 2 / 2)) := one_sub_gaussianCDF_le hu1
      _ < Real.exp (-Real.log (64 / ε + 2)) := Real.exp_lt_exp.mpr (by linarith)
      _ = (64 / ε + 2)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ < ε / 32 := by
          rw [inv_lt_comm₀ (by positivity) (by positivity)]
          have : (ε / 32)⁻¹ = 32 / ε := by field_simp [ne_of_gt hε]
          have h64 : 64 / ε = 2 * (32 / ε) := by ring
          rw [this]; linarith [div_pos (by norm_num : (0 : ℝ) < 32) hε, h64]
  have hSQ_close : |bmStripCDF a b - S_Q| < ε / 4 := by
    have hs := bmStripCDF_sandwich ha hb K
    have hstep := bmStripCDFTrunc_step_rj a b (2 * K)
    have hp_odd : (-1 : ℝ) ^ (2 * K + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hp_odd] at hstep
    have hQeq := bmStripCDFTrunc_eq_Q_sum_rj a b (2 * K)
    rw [hp_odd] at hQeq
    have ht1 : bmStripTerm a b (2 * K + 1) < ε / 16 := by
      unfold bmStripTerm
      have h1 : gaussianCDF (b + ((2 * K + 1 : ℕ) : ℝ) * L) - gaussianCDF (b + ((2 * K + 1 - 1 : ℕ) : ℝ) * L) ≤
          1 - gaussianCDF (b + ((2 * K : ℕ) : ℝ) * L) := by
        rw [show 2 * K + 1 - 1 = 2 * K by omega]
        linarith [(gaussianCDF_pos_and_lt_one (b + ((2 * K + 1 : ℕ) : ℝ) * L)).2]
      have h2 : gaussianCDF (a + ((2 * K + 1 : ℕ) : ℝ) * L) - gaussianCDF (a + ((2 * K + 1 - 1 : ℕ) : ℝ) * L) ≤
          1 - gaussianCDF (a + ((2 * K : ℕ) : ℝ) * L) := by
        rw [show 2 * K + 1 - 1 = 2 * K by omega]
        linarith [(gaussianCDF_pos_and_lt_one (a + ((2 * K + 1 : ℕ) : ℝ) * L)).2]
      have hq1 := hQ_tail (u := b + ((2 * K : ℕ) : ℝ) * L) (by push_cast; nlinarith)
      have hq2 := hQ_tail (u := a + ((2 * K : ℕ) : ℝ) * L) (by push_cast; nlinarith)
      linarith
    have hq1 := hQ_tail (u := b + ((2 * K : ℕ) : ℝ) * L) (by push_cast; nlinarith)
    have hq2 := hQ_tail (u := a + ((2 * K : ℕ) : ℝ) * L) (by push_cast; nlinarith)
    have hnn1 : 0 ≤ 1 - gaussianCDF (b + ((2 * K : ℕ) : ℝ) * L) := by
      linarith [(gaussianCDF_pos_and_lt_one (b + ((2 * K : ℕ) : ℝ) * L)).2]
    have hnn2 : 0 ≤ 1 - gaussianCDF (a + ((2 * K : ℕ) : ℝ) * L) := by
      linarith [(gaussianCDF_pos_and_lt_one (a + ((2 * K : ℕ) : ℝ) * L)).2]
    dsimp only [S_Q, R, L] at *
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  -- 2. Convergence of each finite-`r` (`1 ≤ r ≤ R`) term!
  have hfin_lim : Filter.Tendsto
      (fun N : ℕ => 1 + ∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ r *
        (ssrwProb N (fun w => ∃ k ≤ N, (⌈b * Real.sqrt (N : ℝ)⌉₊ : ℤ) +
            ((r - 1 : ℕ) : ℤ) * ((⌈a * Real.sqrt (N : ℝ)⌉₊ : ℤ) + (⌈b * Real.sqrt (N : ℝ)⌉₊ : ℤ)) ≤ ssrwPos k w) +
         ssrwProb N (fun w => ∃ k ≤ N, (⌈a * Real.sqrt (N : ℝ)⌉₊ : ℤ) +
            ((r - 1 : ℕ) : ℤ) * ((⌈a * Real.sqrt (N : ℝ)⌉₊ : ℤ) + (⌈b * Real.sqrt (N : ℝ)⌉₊ : ℤ)) ≤ ssrwPos k w)))
      Filter.atTop (nhds S_Q) := by
    have hterm_lim : ∀ (u₀ : ℝ), 0 < u₀ → ∀ (r : ℕ), 1 ≤ r →
        Filter.Tendsto
          (fun N : ℕ => ssrwProb N (fun w => ∃ k ≤ N,
            (⌈u₀ * Real.sqrt (N : ℝ)⌉₊ : ℤ) +
              ((r - 1 : ℕ) : ℤ) * ((⌈a * Real.sqrt (N : ℝ)⌉₊ : ℤ) + (⌈b * Real.sqrt (N : ℝ)⌉₊ : ℤ)) ≤ ssrwPos k w))
          Filter.atTop (nhds (2 * (1 - gaussianCDF (u₀ + ((r - 1 : ℕ) : ℝ) * L)))) := by
      intro u₀ hu₀ r hr
      set u : ℝ := u₀ + ((r - 1 : ℕ) : ℝ) * L
      have hu : 0 < u := by dsimp only [u]; positivity
      rw [Metric.tendsto_atTop]; intro δ hδ
      set η : ℝ := min (u / 2) (δ / 8)
      have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
      have hη_u : η ≤ u / 2 := min_le_left _ _
      have hη_δ : η ≤ δ / 8 := min_le_right _ _
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (ssrw_max_ge_tendsto_rj hu)) (δ / 4) (by positivity)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (ssrw_max_ge_tendsto_rj (show 0 < u + η by linarith))) (δ / 4) (by positivity)
      set N₃ : ℕ := max 4 (⌈(((2 * (r : ℝ) + 2) / η) ^ 2)⌉₊ + 4)
      refine ⟨max (max N₁ N₂) N₃, fun N hN => ?_⟩
      have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
      have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
      have hN3 : N₃ ≤ N := le_trans (le_max_right _ _) hN
      have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by dsimp only [N₃] at hN3; omega))
      have hrt_gt : (2 * (r : ℝ) + 2) / η < Real.sqrt (N : ℝ) := by
        have h1 : ((2 * (r : ℝ) + 2) / η) ^ 2 < (N : ℝ) := by
          have : (⌈(((2 * (r : ℝ) + 2) / η) ^ 2)⌉₊ : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by dsimp only [N₃] at hN3; omega)
          exact lt_of_le_of_lt (Nat.le_ceil _) this
        have := Real.sqrt_lt_sqrt (by positivity) h1; rwa [Real.sqrt_sq (by positivity)] at this
      have hrad : (2 * (r : ℝ) + 2) < η * Real.sqrt (N : ℝ) := by
        have := (div_lt_iff₀ hη_pos).mp hrt_gt; linarith
      set H : ℤ := (⌈u₀ * Real.sqrt (N : ℝ)⌉₊ : ℤ) +
          ((r - 1 : ℕ) : ℤ) * ((⌈a * Real.sqrt (N : ℝ)⌉₊ : ℤ) + (⌈b * Real.sqrt (N : ℝ)⌉₊ : ℤ))
      have hH_lo : u * Real.sqrt (N : ℝ) ≤ (H : ℝ) := by
        dsimp only [H, u, L]; push_cast
        have h1 := Nat.le_ceil (u₀ * Real.sqrt (N : ℝ))
        have h2 := Nat.le_ceil (a * Real.sqrt (N : ℝ))
        have h3 := Nat.le_ceil (b * Real.sqrt (N : ℝ))
        nlinarith [Nat.cast_nonneg (α := ℝ) (r - 1)]
      have hH_hi : (H : ℝ) ≤ (u + η) * Real.sqrt (N : ℝ) := by
        dsimp only [H, u, L]; push_cast
        have h1 := Nat.ceil_lt_add_one (show 0 ≤ u₀ * Real.sqrt (N : ℝ) by positivity)
        have h2 := Nat.ceil_lt_add_one (show 0 ≤ a * Real.sqrt (N : ℝ) by positivity)
        have h3 := Nat.ceil_lt_add_one (show 0 ≤ b * Real.sqrt (N : ℝ) by positivity)
        have hr_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (by omega)
        nlinarith [Nat.cast_nonneg (α := ℝ) (r - 1)]
      have hprob_hi : ssrwProb N (fun w => ∃ k ≤ N, H ≤ ssrwPos k w) ≤
          ssrwProb N (fun w => ∃ k ≤ N, u * Real.sqrt (N : ℝ) ≤ (ssrwPos k w : ℝ)) :=
        ssrwProb_mono N fun w ⟨k, hkN, hH⟩ => ⟨k, hkN, le_trans hH_lo (by exact_mod_cast hH)⟩
      have hprob_lo : ssrwProb N (fun w => ∃ k ≤ N, (u + η) * Real.sqrt (N : ℝ) ≤ (ssrwPos k w : ℝ)) ≤
          ssrwProb N (fun w => ∃ k ≤ N, H ≤ ssrwPos k w) :=
        ssrwProb_mono N fun w ⟨k, hkN, hH⟩ => ⟨k, hkN, by exact_mod_cast le_trans hH_hi hH⟩
      have hb1 := abs_lt.mp (by have := hN₁ N hN1; rwa [Real.dist_eq] at this)
      have hb2 := abs_lt.mp (by have := hN₂ N hN2; rwa [Real.dist_eq] at this)
      have hlip := gaussianCDF_lipschitz_one_rj (u + η) u
      rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith))),
        abs_of_nonneg (by linarith : 0 ≤ (u + η) - u)] at hlip
      rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsum_lim : Filter.Tendsto
        (fun N : ℕ => ∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ r *
          (ssrwProb N (fun w => ∃ k ≤ N, (⌈b * Real.sqrt (N : ℝ)⌉₊ : ℤ) +
              ((r - 1 : ℕ) : ℤ) * ((⌈a * Real.sqrt (N : ℝ)⌉₊ : ℤ) + (⌈b * Real.sqrt (N : ℝ)⌉₊ : ℤ)) ≤ ssrwPos k w) +
           ssrwProb N (fun w => ∃ k ≤ N, (⌈a * Real.sqrt (N : ℝ)⌉₊ : ℤ) +
              ((r - 1 : ℕ) : ℤ) * ((⌈a * Real.sqrt (N : ℝ)⌉₊ : ℤ) + (⌈b * Real.sqrt (N : ℝ)⌉₊ : ℤ)) ≤ ssrwPos k w)))
        Filter.atTop
        (nhds (∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ r *
          (2 * (1 - gaussianCDF (b + ((r - 1 : ℕ) : ℝ) * L)) +
           2 * (1 - gaussianCDF (a + ((r - 1 : ℕ) : ℝ) * L))))) := by
      refine tendsto_finset_sum_rj _ _ _ fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      exact tendsto_const_nhds.mul ((hterm_lim b hb r hr1).add (hterm_lim a ha r hr1))
    have hfinal := tendsto_const_nhds (x := (1 : ℝ)).add hsum_lim
    have hSQ_rew : S_Q = 1 + ∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ r *
        (2 * (1 - gaussianCDF (b + ((r - 1 : ℕ) : ℝ) * L)) +
         2 * (1 - gaussianCDF (a + ((r - 1 : ℕ) : ℝ) * L))) := by
      dsimp only [S_Q]; rw [Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun r _ => by ring
    rwa [hSQ_rew]
  obtain ⟨N_fin, hN_fin⟩ := (Metric.tendsto_atTop.mp hfin_lim) (ε / 4) (by positivity)
  -- 3. Uniform tail bound for `r ∈ [R + 1, N]` via `ssrw_hoeffding_one_sided`!
  set N_min : ℕ := max (max N_fin (R + 4)) (max (⌈(2 / a) ^ 2⌉₊ + 4) (⌈(2 / b) ^ 2⌉₊ + 4))
  refine ⟨N_min, fun N hN => ?_⟩
  have hN_fin' : N_fin ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNR : R ≤ N := le_trans (by omega : R ≤ R + 4) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hN1 : 1 ≤ N := by omega
  have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  set A_N : ℕ := ⌈a * Real.sqrt (N : ℝ)⌉₊
  set B_N : ℕ := ⌈b * Real.sqrt (N : ℝ)⌉₊
  have hA1 : (1 : ℤ) ≤ (A_N : ℤ) := by
    have : 1 ≤ A_N := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (mul_pos ha hrt_pos)))
    exact_mod_cast this
  have hB1 : (1 : ℤ) ≤ (B_N : ℤ) := by
    have : 1 ≤ B_N := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (mul_pos hb hrt_pos)))
    exact_mod_cast this
  -- Rewrite strip event to exact integer thresholds `-A_N < W_k < B_N`!
  have hstrip_eq :
      ssrwProb N (fun w => ∀ k ≤ N, -(a * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ) ∧
          (ssrwPos k w : ℝ) < b * Real.sqrt (N : ℝ)) =
        ssrwProb N (fun w => ∀ k ≤ N, -(A_N : ℤ) < ssrwPos k w ∧ ssrwPos k w < (B_N : ℤ)) := by
    apply ssrwProb_congr; intro w; refine forall₂_congr fun k _ => ?_
    have hlt_iff : ∀ {u : ℝ} {x : ℤ}, 0 < u → ((x : ℝ) < u ↔ x < (⌈u⌉₊ : ℤ)) := by
      intro u x hu; constructor
      · intro hlt
        by_contra hge; push Not at hge
        have h1 : (⌈u⌉₊ : ℝ) ≤ (x : ℝ) := by exact_mod_cast hge
        linarith [Nat.le_ceil u]
      · intro hlt
        by_cases hx0 : 0 ≤ x
        · have hx_lt : Int.toNat x < ⌈u⌉₊ := by
            have : (Int.toNat x : ℤ) = x := Int.toNat_of_nonneg hx0
            omega
          have hreal : ((Int.toNat x : ℕ) : ℝ) < u := Nat.lt_ceil.mp hx_lt
          have hcast : ((Int.toNat x : ℕ) : ℝ) = (x : ℝ) := by
            rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hx0]
          rwa [hcast] at hreal
        · have hx_neg : (x : ℝ) < 0 := by exact_mod_cast (not_le.mp hx0)
          linarith
    have hlo_iff : -(a * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ) ↔ -(A_N : ℤ) < ssrwPos k w := by
      have := hlt_iff (u := a * Real.sqrt (N : ℝ)) (x := -ssrwPos k w) (mul_pos ha hrt_pos)
      push_cast at this; constructor <;> intro h
      · have h1 := this.mp (by linarith); omega
      · have h1 := this.mpr (by omega); linarith
    exact and_congr hlo_iff (hlt_iff (mul_pos hb hrt_pos))
  rw [hstrip_eq, ssrw_asymmetric_reflection_max N hA1 hB1]
  -- Split `Finset.Icc 1 N` into `Finset.Icc 1 R` and `Finset.Icc (R + 1) N`!
  have hsplit_Icc : Finset.Icc 1 N = Finset.Icc 1 R ∪ Finset.Icc (R + 1) N := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_Icc : Disjoint (Finset.Icc 1 R) (Finset.Icc (R + 1) N) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit_Icc, Finset.sum_union hdisj_Icc, ← add_assoc]
  -- Bound the tail sum over `r ∈ [R + 1, N]` by `ε / 4` via `ssrw_asymmetric_strip_tail_rj`!
  have hKL2_K : 2 ≤ (K : ℝ) * ((a + b) ^ 2) := by
    have hlog_nn : 0 ≤ Real.log (128 / ε + 2) :=
      Real.log_nonneg (by linarith [div_pos (by norm_num : (0 : ℝ) < 128) hε])
    have h1a : 2 / L ^ 2 ≤ (⌈2 / L ^ 2 + Real.log (128 / ε + 2)⌉₊ : ℝ) := by
      linarith only [Nat.le_ceil (2 / L ^ 2 + Real.log (128 / ε + 2)), hlog_nn]
    have h1b : ⌈2 / L ^ 2 + Real.log (128 / ε + 2)⌉₊ ≤ K :=
      le_trans (Nat.le_add_right _ 4) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact (div_le_iff₀ (sq_pos_of_pos hL)).mp (le_trans h1a (Nat.cast_le.mpr h1b))
  have hK_log_K : Real.log (128 / ε + 2) < (K : ℝ) := by
    have h1 : 2 / L ^ 2 + Real.log (128 / ε + 2) < (K : ℝ) := by
      have : (⌈2 / L ^ 2 + Real.log (128 / ε + 2)⌉₊ : ℝ) < (K : ℝ) :=
        Nat.cast_lt.mpr (lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) (le_max_right _ _)))
      exact lt_of_le_of_lt (Nat.le_ceil _) this
    linarith only [h1, div_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hL)]
  have htail_bd := ssrw_asymmetric_strip_tail_rj ha hb hε hKL2_K hK_log_K hNR hN1
  have hfin_close := hN_fin N hN_fin'
  rw [Real.dist_eq] at hfin_close ⊢
  have htri1 := abs_lt.mp hSQ_close
  have htri2 := abs_lt.mp hfin_close
  have htri3 := abs_lt.mp htail_bd
  dsimp only [A_N, B_N, R] at htri2 ⊢
  exact abs_lt.mpr ⟨by linarith only [htri1.2, htri2.1, htri3.1, hε], by linarith only [htri1.1, htri2.2, htri3.2, hε]⟩

/-- **Theorem 1.6 (`bmStripCDF_bounds_and_lipschitz`)**: `bmStripCDF a b ∈ [0, 1]`, monotone in
both arguments, and globally `1`-Lipschitz in both `a` and `b`! -/
theorem bmStripCDF_nonneg (a b : ℝ) : 0 ≤ bmStripCDF a b := by
  by_cases h : 0 < a ∧ 0 < b
  · exact ge_of_tendsto (ssrw_asymmetric_strip_tendsto h.1 h.2)
      (Filter.Eventually.of_forall fun N => ssrwProb_nonneg N _)
  · unfold bmStripCDF; simp [h]

theorem bmStripCDF_le_one (a b : ℝ) : bmStripCDF a b ≤ 1 := by
  by_cases h : 0 < a ∧ 0 < b
  · exact le_of_tendsto (ssrw_asymmetric_strip_tendsto h.1 h.2)
      (Filter.Eventually.of_forall fun N => ssrwProb_le_one N _)
  · unfold bmStripCDF; simp [h]

private theorem ssrw_min_gt_tendsto_rj {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto
      (fun N : ℕ => ssrwProb N (fun w => ∀ k ≤ N, -(a * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ)))
      Filter.atTop (nhds (2 * gaussianCDF a - 1)) := by
  have h1 := ssrw_max_ge_tendsto_rj ha
  have hcompl : Filter.Tendsto
      (fun N : ℕ => 1 - ssrwProb N (fun w => ∃ k ≤ N, a * Real.sqrt (N : ℝ) ≤ (ssrwPos k w : ℝ)))
      Filter.atTop (nhds (1 - 2 * (1 - gaussianCDF a))) :=
    tendsto_const_nhds.sub h1
  rw [show 1 - 2 * (1 - gaussianCDF a) = 2 * gaussianCDF a - 1 by ring] at hcompl
  refine hcompl.congr fun N => ?_
  rw [← ssrwProb_compl, ← ssrwProb_neg]
  apply ssrwProb_congr; intro w
  simp only [not_exists, not_and, not_le, ssrwPos_neg, Int.cast_neg]
  refine forall₂_congr fun k _ => ?_; constructor <;> intro h <;> linarith

theorem bmStripCDF_lipschitz_left {a₁ a₂ b : ℝ} (ha₁ : 0 ≤ a₁) (h12 : a₁ ≤ a₂) (hb : 0 < b) :
    0 ≤ bmStripCDF a₂ b - bmStripCDF a₁ b ∧
      bmStripCDF a₂ b - bmStripCDF a₁ b ≤ 2 * (gaussianCDF a₂ - gaussianCDF a₁) ∧
      bmStripCDF a₂ b - bmStripCDF a₁ b ≤ a₂ - a₁ := by
  have h2Φ_le : 2 * (gaussianCDF a₂ - gaussianCDF a₁) ≤ a₂ - a₁ := by
    have hlip := gaussianCDF_lipschitz a₂ a₁
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono h12)), abs_of_nonneg (by linarith)] at hlip
    have hsqrt : 2 ≤ Real.sqrt (2 * Real.pi) := by
      calc (2 : ℝ) = Real.sqrt 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have h2div : 2 * (1 / Real.sqrt (2 * Real.pi)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; exact hsqrt
    nlinarith [sub_nonneg.mpr h12]
  rcases eq_or_lt_of_le ha₁ with rfl | ha₁_pos
  · rcases eq_or_lt_of_le h12 with rfl | ha₂_pos
    · rw [bmStripCDF_nonpos_left le_rfl]; simp
    · rw [bmStripCDF_nonpos_left le_rfl, sub_zero]
      have hle_min : bmStripCDF a₂ b ≤ 2 * gaussianCDF a₂ - 1 := by
        exact le_of_tendsto_of_tendsto (ssrw_asymmetric_strip_tendsto ha₂_pos hb) (ssrw_min_gt_tendsto_rj ha₂_pos)
          (Filter.Eventually.of_forall fun N => ssrwProb_mono N fun w hw k hk => (hw k hk).1)
      rw [gaussianCDF_zero] at h2Φ_le ⊢
      have h2eq : 2 * (gaussianCDF a₂ - 1 / 2) = 2 * gaussianCDF a₂ - 1 := by ring
      rw [h2eq] at h2Φ_le ⊢
      exact ⟨bmStripCDF_nonneg _ _, hle_min, le_trans hle_min h2Φ_le⟩
  · have ha₂_pos : 0 < a₂ := lt_of_lt_of_le ha₁_pos h12
    have hmono : bmStripCDF a₁ b ≤ bmStripCDF a₂ b :=
      le_of_tendsto_of_tendsto (ssrw_asymmetric_strip_tendsto ha₁_pos hb) (ssrw_asymmetric_strip_tendsto ha₂_pos hb)
        (Filter.Eventually.of_forall fun N => ssrwProb_mono N fun w hw k hk =>
          ⟨by linarith [(hw k hk).1, mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg (N : ℝ))], (hw k hk).2⟩)
    have hdiff_le : bmStripCDF a₂ b - bmStripCDF a₁ b ≤
        (2 * gaussianCDF a₂ - 1) - (2 * gaussianCDF a₁ - 1) := by
      classical
      have hL := (ssrw_asymmetric_strip_tendsto ha₂_pos hb).sub (ssrw_asymmetric_strip_tendsto ha₁_pos hb)
      have hR := (ssrw_min_gt_tendsto_rj ha₂_pos).sub (ssrw_min_gt_tendsto_rj ha₁_pos)
      refine le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun N => ?_)
      -- Pointwise indicator inequality: `1_{E(a₂,b)} - 1_{E(a₁,b)} ≤ 1_{min > -a₂} - 1_{min > -a₁}`!
      simp_rw [ssrwProb_sum_indicator_rj, ← sub_div, ← Finset.sum_sub_distrib]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
      have hsub1 : (∀ k ≤ N, -(a₁ * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ) ∧ (ssrwPos k w : ℝ) < b * Real.sqrt (N : ℝ)) →
          (∀ k ≤ N, -(a₂ * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ) ∧ (ssrwPos k w : ℝ) < b * Real.sqrt (N : ℝ)) :=
        fun hw k hk => ⟨by linarith [(hw k hk).1, mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg (N : ℝ))], (hw k hk).2⟩
      have hsub2 : (∀ k ≤ N, -(a₁ * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ)) →
          (∀ k ≤ N, -(a₂ * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ)) :=
        fun hw k hk => by linarith [hw k hk, mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg (N : ℝ))]
      have hite_diff : ∀ (P₂ P₁ Q₂ Q₁ : Prop) [Decidable P₂] [Decidable P₁] [Decidable Q₂] [Decidable Q₁],
          (P₁ → P₂) → (Q₁ → Q₂) → (P₂ → Q₂) → (P₂ → Q₁ → P₁) →
          (if P₂ then (1 : ℝ) else 0) - (if P₁ then (1 : ℝ) else 0) ≤
            (if Q₂ then (1 : ℝ) else 0) - (if Q₁ then (1 : ℝ) else 0) := by
        intro P₂ P₁ Q₂ Q₁ _ _ _ _ h1 h2 h3 h4
        by_cases p2 : P₂ <;> by_cases p1 : P₁ <;> by_cases q2 : Q₂ <;> by_cases q1 : Q₁ <;>
          simp_all
      exact hite_diff _ _ _ _ hsub1 hsub2 (fun hw k hk => (hw k hk).1)
        (fun hE2 hM1 k hk => ⟨hM1 k hk, (hE2 k hk).2⟩)
    have hrew : (2 * gaussianCDF a₂ - 1) - (2 * gaussianCDF a₁ - 1) = 2 * (gaussianCDF a₂ - gaussianCDF a₁) := by ring
    rw [hrew] at hdiff_le
    exact ⟨sub_nonneg.mpr hmono, hdiff_le, le_trans hdiff_le h2Φ_le⟩

theorem bmStripCDF_lipschitz_right {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 ≤ b₁) (h12 : b₁ ≤ b₂) :
    0 ≤ bmStripCDF a b₂ - bmStripCDF a b₁ ∧
      bmStripCDF a b₂ - bmStripCDF a b₁ ≤ 2 * (gaussianCDF b₂ - gaussianCDF b₁) ∧
      bmStripCDF a b₂ - bmStripCDF a b₁ ≤ b₂ - b₁ := by
  rw [bmStripCDF_symm a b₂, bmStripCDF_symm a b₁]
  exact bmStripCDF_lipschitz_left hb₁ h12 ha

/-- Non-strict asymmetric strip convergence:
`lim_{N → ∞} P(∀ k ≤ N, -a √N ≤ W_k ≤ b √N) = bmStripCDF a b` for all `a > 0, b > 0`. -/
theorem ssrw_asymmetric_strip_le_tendsto {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto
      (fun N : ℕ => ssrwProb N (fun w => ∀ k ≤ N, -(a * Real.sqrt (N : ℝ)) ≤ (ssrwPos k w : ℝ) ∧
        (ssrwPos k w : ℝ) ≤ b * Real.sqrt (N : ℝ)))
      Filter.atTop (nhds (bmStripCDF a b)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (ssrw_asymmetric_strip_tendsto ha hb)) (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (ssrw_asymmetric_strip_tendsto (show 0 < a + δ by linarith) (show 0 < b + δ by linarith))) (ε / 4) (by positivity)
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := le_trans (le_max_right _ _) hN; omega))
  have hlo : ssrwProb N (fun w => ∀ k ≤ N, -(a * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ) ∧ (ssrwPos k w : ℝ) < b * Real.sqrt (N : ℝ)) ≤
      ssrwProb N (fun w => ∀ k ≤ N, -(a * Real.sqrt (N : ℝ)) ≤ (ssrwPos k w : ℝ) ∧ (ssrwPos k w : ℝ) ≤ b * Real.sqrt (N : ℝ)) :=
    ssrwProb_mono N fun w hw k hk => ⟨le_of_lt (hw k hk).1, le_of_lt (hw k hk).2⟩
  have hhi : ssrwProb N (fun w => ∀ k ≤ N, -(a * Real.sqrt (N : ℝ)) ≤ (ssrwPos k w : ℝ) ∧ (ssrwPos k w : ℝ) ≤ b * Real.sqrt (N : ℝ)) ≤
      ssrwProb N (fun w => ∀ k ≤ N, -((a + δ) * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ) ∧ (ssrwPos k w : ℝ) < (b + δ) * Real.sqrt (N : ℝ)) :=
    ssrwProb_mono N fun w hw k hk =>
      ⟨by linarith [(hw k hk).1, mul_pos hδ hrt_pos, add_mul a δ (Real.sqrt (N : ℝ))],
       by linarith [(hw k hk).2, mul_pos hδ hrt_pos, add_mul b δ (Real.sqrt (N : ℝ))]⟩
  have hb1 := abs_lt.mp (by have := hN₁ N hN1; rwa [Real.dist_eq] at this)
  have hb2 := abs_lt.mp (by have := hN₂ N hN2; rwa [Real.dist_eq] at this)
  have hlip1 := (bmStripCDF_lipschitz_left (le_of_lt ha) (by linarith : a ≤ a + δ) hb).2.2
  have hlip2 := (bmStripCDF_lipschitz_right (show 0 < a + δ by linarith) (le_of_lt hb) (by linarith : b ≤ b + δ)).2.2
  dsimp only [δ] at hlip1 hlip2
  rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩

end AsymmetricStripAndBmStripCDF


/-! ## §2. Exact Feller (1951) Discrete & Continuous Range CDF (`bmRangeCDF z`) -/

section FellerRangeAndBmRangeCDF

/-! #### Exact Finite Telescoping & Triangular-Tent Identities for SSRW Range -/

/-- **Theorem 2.1 (`ssrw_range_eq_telescope`) — Exact Finite Feller Telescoping Identity**:
For every `N : ℕ` and `L ≥ 1`,
`P(∀ i j ≤ N, W_i - W_j < L) = ∑_{A = 1}^L [P(-A < min W ∧ max W < L - A + 1) - P(-(A - 1) < min W ∧ max W < L - A + 1)]`. -/
theorem ssrw_range_eq_telescope (N : ℕ) {L : ℕ} (_hL : 1 ≤ L) :
    ssrwProb N (fun w => ∀ i ≤ N, ∀ j ≤ N, ssrwPos i w - ssrwPos j w < (L : ℤ)) =
      ∑ A ∈ Finset.Icc 1 L,
        (ssrwProb N (fun w => ∀ k ≤ N, -(A : ℤ) < ssrwPos k w ∧ ssrwPos k w < (L : ℤ) - (A : ℤ) + 1) -
         ssrwProb N (fun w => ∀ k ≤ N, -((A - 1 : ℕ) : ℤ) < ssrwPos k w ∧ ssrwPos k w < (L : ℤ) - (A : ℤ) + 1)) := by
  classical
  simp_rw [ssrwProb_sum_indicator_rj]
  have hpt : ∀ w : Fin N → Bool,
      (if ∀ i ≤ N, ∀ j ≤ N, ssrwPos i w - ssrwPos j w < (L : ℤ) then (1 : ℝ) else 0) =
        ∑ A ∈ Finset.Icc 1 L,
          ((if ∀ k ≤ N, -(A : ℤ) < ssrwPos k w ∧ ssrwPos k w < (L : ℤ) - (A : ℤ) + 1 then (1 : ℝ) else 0) -
           (if ∀ k ≤ N, -((A - 1 : ℕ) : ℤ) < ssrwPos k w ∧ ssrwPos k w < (L : ℤ) - (A : ℤ) + 1 then (1 : ℝ) else 0)) := by
    intro w
    have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    set m_min : ℤ := (Finset.range (N + 1)).inf' hne (fun k => ssrwPos k w)
    set m_max : ℤ := (Finset.range (N + 1)).sup' hne (fun k => ssrwPos k w)
    have hmin_le : ∀ k ≤ N, m_min ≤ ssrwPos k w := fun k hk =>
      Finset.inf'_le (f := fun k => ssrwPos k w) (Finset.mem_range.mpr (by omega))
    have hle_max : ∀ k ≤ N, ssrwPos k w ≤ m_max := fun k hk =>
      Finset.le_sup' (f := fun k => ssrwPos k w) (Finset.mem_range.mpr (by omega))
    obtain ⟨k_min, hk_min_mem, hk_min_eq⟩ := Finset.exists_mem_eq_inf' hne (fun k => ssrwPos k w)
    obtain ⟨k_max, hk_max_mem, hk_max_eq⟩ := Finset.exists_mem_eq_sup' hne (fun k => ssrwPos k w)
    change m_min = ssrwPos k_min w at hk_min_eq
    change m_max = ssrwPos k_max w at hk_max_eq
    have hk_min_N : k_min ≤ N := by have := Finset.mem_range.mp hk_min_mem; omega
    have hk_max_N : k_max ≤ N := by have := Finset.mem_range.mp hk_max_mem; omega
    have hmin_le0 : m_min ≤ 0 := by
      have := hmin_le 0 (Nat.zero_le N); rwa [ssrwPos_zero] at this
    have h0_le_max : 0 ≤ m_max := by
      have := hle_max 0 (Nat.zero_le N); rwa [ssrwPos_zero] at this
    -- Rewrite each term `(1_{E_A} - 1_{E'_A})` as `1_{m_min = -(A - 1) ∧ m_max < L - A + 1}`!
    have hterm_eq : ∀ A ∈ Finset.Icc 1 L,
        ((if ∀ k ≤ N, -(A : ℤ) < ssrwPos k w ∧ ssrwPos k w < (L : ℤ) - (A : ℤ) + 1 then (1 : ℝ) else 0) -
         (if ∀ k ≤ N, -((A - 1 : ℕ) : ℤ) < ssrwPos k w ∧ ssrwPos k w < (L : ℤ) - (A : ℤ) + 1 then (1 : ℝ) else 0)) =
          if m_min = -((A - 1 : ℕ) : ℤ) ∧ m_max < (L : ℤ) - (A : ℤ) + 1 then (1 : ℝ) else 0 := by
      intro A hA
      have hA1 : 1 ≤ A := (Finset.mem_Icc.mp hA).1
      have hP1 : (∀ k ≤ N, -(A : ℤ) < ssrwPos k w ∧ ssrwPos k w < (L : ℤ) - (A : ℤ) + 1) ↔
          -(A : ℤ) < m_min ∧ m_max < (L : ℤ) - (A : ℤ) + 1 := by
        constructor
        · intro h; exact ⟨hk_min_eq ▸ (h k_min hk_min_N).1, hk_max_eq ▸ (h k_max hk_max_N).2⟩
        · rintro ⟨h1, h2⟩ k hk; exact ⟨lt_of_lt_of_le h1 (hmin_le k hk), lt_of_le_of_lt (hle_max k hk) h2⟩
      have hP2 : (∀ k ≤ N, -((A - 1 : ℕ) : ℤ) < ssrwPos k w ∧ ssrwPos k w < (L : ℤ) - (A : ℤ) + 1) ↔
          -((A - 1 : ℕ) : ℤ) < m_min ∧ m_max < (L : ℤ) - (A : ℤ) + 1 := by
        constructor
        · intro h; exact ⟨hk_min_eq ▸ (h k_min hk_min_N).1, hk_max_eq ▸ (h k_max hk_max_N).2⟩
        · rintro ⟨h1, h2⟩ k hk; exact ⟨lt_of_lt_of_le h1 (hmin_le k hk), lt_of_le_of_lt (hle_max k hk) h2⟩
      simp only [hP1, hP2]
      have hite_sub : ∀ (P₁ P₂ P₃ : Prop) [Decidable P₁] [Decidable P₂] [Decidable P₃],
          (P₃ → P₁ ∧ ¬ P₂) → (¬ P₃ → (P₁ ↔ P₂)) →
          (if P₁ then (1 : ℝ) else 0) - (if P₂ then (1 : ℝ) else 0) = if P₃ then (1 : ℝ) else 0 := by
        intro P₁ P₂ P₃ _ _ _ hT hF
        by_cases p3 : P₃
        · rcases hT p3 with ⟨p1, np2⟩; simp [p1, np2, p3]
        · have hiff := hF p3; by_cases p1 : P₁ <;> by_cases p2 : P₂ <;> simp_all
      refine hite_sub _ _ _ (fun hcond => ⟨⟨by omega, hcond.2⟩, by omega⟩) (fun hnc => ?_)
      constructor
      · intro h1; refine ⟨?_, h1.2⟩; by_contra hle; exact hnc ⟨by omega, h1.2⟩
      · intro h2; exact ⟨by omega, h2.2⟩
    rw [Finset.sum_congr rfl hterm_eq]
    have hrange_iff : (∀ i ≤ N, ∀ j ≤ N, ssrwPos i w - ssrwPos j w < (L : ℤ)) ↔ m_max - m_min < (L : ℤ) := by
      constructor
      · intro h; rw [hk_max_eq, hk_min_eq]; exact h k_max hk_max_N k_min hk_min_N
      · intro h i hi j hj; linarith only [hle_max i hi, hmin_le j hj, h]
    simp only [hrange_iff]
    by_cases hlt : m_max - m_min < (L : ℤ)
    · simp only [hlt, ↓reduceIte]
      set A₀ : ℕ := Int.toNat (-m_min) + 1
      have hA₀_eq : (A₀ : ℤ) = -m_min + 1 := by
        dsimp only [A₀]; push_cast
        rw [Int.toNat_of_nonneg (by omega)]
      have hA₀_mem : A₀ ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single A₀]
      · have hc : m_min = -((A₀ - 1 : ℕ) : ℤ) ∧ m_max < (L : ℤ) - (A₀ : ℤ) + 1 := by omega
        exact (show (if m_min = -((A₀ - 1 : ℕ) : ℤ) ∧ m_max < (L : ℤ) - (A₀ : ℤ) + 1 then (1 : ℝ) else 0) = 1 from by simp [hc]).symm
      · intro A hA hne
        have hA1 : 1 ≤ A := (Finset.mem_Icc.mp hA).1
        have hnot : ¬ (m_min = -((A - 1 : ℕ) : ℤ) ∧ m_max < (L : ℤ) - (A : ℤ) + 1) := by omega
        simp only [hnot, ↓reduceIte]
      · intro hnot; exact absurd hA₀_mem hnot
    · simp only [hlt, ↓reduceIte]
      symm; apply Finset.sum_eq_zero; intro A hA
      have hA1 : 1 ≤ A := (Finset.mem_Icc.mp hA).1
      have hnot : ¬ (m_min = -((A - 1 : ℕ) : ℤ) ∧ m_max < (L : ℤ) - (A : ℤ) + 1) := by omega
      simp only [hnot, ↓reduceIte]
  calc (∑ w : Fin N → Bool, if ∀ i ≤ N, ∀ j ≤ N, ssrwPos i w - ssrwPos j w < (L : ℤ) then (1 : ℝ) else 0) / (2 : ℝ) ^ N
      = (∑ w : Fin N → Bool, ∑ A ∈ Finset.Icc 1 L,
          ((if ∀ k ≤ N, -(A : ℤ) < ssrwPos k w ∧ ssrwPos k w < (L : ℤ) - (A : ℤ) + 1 then (1 : ℝ) else 0) -
           (if ∀ k ≤ N, -((A - 1 : ℕ) : ℤ) < ssrwPos k w ∧ ssrwPos k w < (L : ℤ) - (A : ℤ) + 1 then (1 : ℝ) else 0))) /
          (2 : ℝ) ^ N := by congr 1; exact Finset.sum_congr rfl fun w _ => hpt w
    _ = ∑ A ∈ Finset.Icc 1 L,
          ((∑ w : Fin N → Bool, if ∀ k ≤ N, -(A : ℤ) < ssrwPos k w ∧ ssrwPos k w < (L : ℤ) - (A : ℤ) + 1 then (1 : ℝ) else 0) /
              (2 : ℝ) ^ N -
           (∑ w : Fin N → Bool, if ∀ k ≤ N, -((A - 1 : ℕ) : ℤ) < ssrwPos k w ∧ ssrwPos k w < (L : ℤ) - (A : ℤ) + 1 then (1 : ℝ) else 0) /
              (2 : ℝ) ^ N) := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun A _ => by rw [Finset.sum_sub_distrib, sub_div]

/-- Exact integer counting lemma: for `M ≥ 1` and any integers `x, j`,
`∑_{A=1}^{M-1} 1_{jM - A < x < (j+1)M - A} = max(0, (M - 1) - |x - j M|)`. -/
private theorem sum_Icc_interval_eq_tent_rj (M : ℕ) (hM : 1 ≤ M) (x j : ℤ) :
    ∑ A ∈ Finset.Icc 1 (M - 1),
        (if j * (M : ℤ) - (A : ℤ) < x ∧ x < (j + 1) * (M : ℤ) - (A : ℤ) then (1 : ℝ) else 0) =
      max (0 : ℝ) (((M - 1 : ℕ) : ℝ) - |(x : ℝ) - (j : ℝ) * (M : ℝ)|) := by
  set d : ℤ := x - j * (M : ℤ)
  have hd_cast : |(x : ℝ) - (j : ℝ) * (M : ℝ)| = (Int.natAbs d : ℝ) := by
    have h1 : (d : ℝ) = (x : ℝ) - (j : ℝ) * (M : ℝ) := by dsimp only [d]; push_cast; ring
    rw [← h1, ← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  rw [hd_cast]
  have hcond : ∀ A : ℕ, (j * (M : ℤ) - (A : ℤ) < x ∧ x < (j + 1) * (M : ℤ) - (A : ℤ)) ↔
      -d < (A : ℤ) ∧ (A : ℤ) < (M : ℤ) - d := by
    intro A; dsimp only [d]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp_rw [hcond]
  rw [Finset.sum_boole]
  by_cases hge : M - 1 ≤ Int.natAbs d
  · have hemp : ((Finset.Icc 1 (M - 1)).filter (fun A : ℕ => -d < (A : ℤ) ∧ (A : ℤ) < (M : ℤ) - d)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro A hA
      simp only [Finset.mem_filter, Finset.mem_Icc] at hA; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, eq_comm, max_eq_left_iff]
    have hR : ((M - 1 : ℕ) : ℝ) ≤ (Int.natAbs d : ℝ) := Nat.cast_le.mpr hge
    linarith only [hR]
  · have hlt : Int.natAbs d < M - 1 := not_le.mp hge
    have hcard : ((Finset.Icc 1 (M - 1)).filter (fun A : ℕ => -d < (A : ℤ) ∧ (A : ℤ) < (M : ℤ) - d)).card =
        (M - 1) - Int.natAbs d := by
      by_cases hd0 : 0 ≤ d
      · have hfilt : (Finset.Icc 1 (M - 1)).filter (fun A : ℕ => -d < (A : ℤ) ∧ (A : ℤ) < (M : ℤ) - d) =
            Finset.Icc 1 ((M - 1) - Int.natAbs d) := by
          ext A; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hfilt, Nat.card_Icc]; omega
      · have hfilt : (Finset.Icc 1 (M - 1)).filter (fun A : ℕ => -d < (A : ℤ) ∧ (A : ℤ) < (M : ℤ) - d) =
            Finset.Icc (1 + Int.natAbs d) (M - 1) := by
          ext A; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hfilt, Nat.card_Icc]; omega
    rw [hcard, Nat.cast_sub (le_of_lt hlt), eq_comm, max_eq_right_iff]
    have hR : (Int.natAbs d : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (le_of_lt hlt)
    linarith only [hR]

/-- **Theorem 2.2 (`ssrw_range_eq_tent_sum`) — Exact 1-Line Triangular-Tent Formula for SSRW Range**:
For every `N : ℕ` and `L ≥ 1`,
`P(∀ i j ≤ N, W_i - W_j < L) = ∑_{j = -N}^N (-1)^{|j|} (E[max(0, L - |W_N - j(L+1)|)] - E[max(0, (L-1) - |W_N - jL|)])`. -/
theorem ssrw_range_eq_tent_sum (N : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    ssrwProb N (fun w => ∀ i ≤ N, ∀ j ≤ N, ssrwPos i w - ssrwPos j w < (L : ℤ)) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℝ) ^ (Int.natAbs j) *
        (ssrwExp N (fun w => max (0 : ℝ) ((L : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * ((L + 1 : ℕ) : ℝ)|)) -
         ssrwExp N (fun w => max (0 : ℝ) (((L - 1 : ℕ) : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)|))) := by
  classical
  -- Helper: for ANY `M ≥ 1`, `∑_{A=1}^{M-1} P(-A < min W ∧ max W < M - A) = ∑_{j=-2N-1}^{2N+1} (-1)^j E[max(0, (M-1) - |W_N - jM|)]`!
  have hsum_strip : ∀ (M : ℕ), 1 ≤ M →
      ∑ A ∈ Finset.Icc 1 (M - 1),
          ssrwProb N (fun w => ∀ k ≤ N, -(A : ℤ) < ssrwPos k w ∧ ssrwPos k w < (M : ℤ) - (A : ℤ)) =
        ∑ j ∈ Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * (N : ℤ) + 1), (-1 : ℝ) ^ (Int.natAbs j) *
          ssrwExp N (fun w => max (0 : ℝ) (((M - 1 : ℕ) : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * (M : ℝ)|)) := by
    intro M hM
    have hstep1 : ∀ A ∈ Finset.Icc 1 (M - 1),
        ssrwProb N (fun w => ∀ k ≤ N, -(A : ℤ) < ssrwPos k w ∧ ssrwPos k w < (M : ℤ) - (A : ℤ)) =
          ∑ j ∈ Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * (N : ℤ) + 1), (-1 : ℝ) ^ (Int.natAbs j) *
            ssrwProb N (fun w => j * (M : ℤ) - (A : ℤ) < ssrwPos N w ∧ ssrwPos N w < (j + 1) * (M : ℤ) - (A : ℤ)) := by
      intro A hA
      have hA1 : 1 ≤ A := (Finset.mem_Icc.mp hA).1
      have hAM : A ≤ M - 1 := (Finset.mem_Icc.mp hA).2
      have href := ssrw_asymmetric_signed_intervals_rj N (A := (A : ℤ)) (B := (M : ℤ) - (A : ℤ)) (by omega) (by omega)
      have hsumAB : (A : ℤ) + ((M : ℤ) - (A : ℤ)) = (M : ℤ) := by ring
      simpa only [hsumAB] using href
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; congr 1
    simp_rw [ssrwProb_sum_indicator_rj]
    unfold ssrwExp
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun w _ => ?_
    exact sum_Icc_interval_eq_tent_rj M hM (ssrwPos N w) j
  rw [ssrw_range_eq_telescope N hL, Finset.sum_sub_distrib]
  -- Term 1: `M = L + 1` (`M - 1 = L`)!
  have hT1 : ∑ A ∈ Finset.Icc 1 L,
      ssrwProb N (fun w => ∀ k ≤ N, -(A : ℤ) < ssrwPos k w ∧ ssrwPos k w < (L : ℤ) - (A : ℤ) + 1) =
      ∑ j ∈ Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * (N : ℤ) + 1), (-1 : ℝ) ^ (Int.natAbs j) *
        ssrwExp N (fun w => max (0 : ℝ) ((L : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * ((L + 1 : ℕ) : ℝ)|)) := by
    have h1 := hsum_strip (L + 1) (by omega)
    rw [show L + 1 - 1 = L by omega] at h1
    rw [← h1]; refine Finset.sum_congr rfl fun A _ => by
      apply ssrwProb_congr; intro w
      refine forall₂_congr fun k _ => ?_
      have hcast : ((L + 1 : ℕ) : ℤ) - (A : ℤ) = (L : ℤ) - (A : ℤ) + 1 := by push_cast; ring
      rw [hcast]
  -- Term 2: `A = 1` vanishes (since `W_0 = 0`), remaining `A ∈ [2, L]` reindexes to `A' = A - 1 ∈ [1, L - 1]` (`M = L`)!
  have hT2 : ∑ A ∈ Finset.Icc 1 L,
      ssrwProb N (fun w => ∀ k ≤ N, -((A - 1 : ℕ) : ℤ) < ssrwPos k w ∧ ssrwPos k w < (L : ℤ) - (A : ℤ) + 1) =
      ∑ j ∈ Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * (N : ℤ) + 1), (-1 : ℝ) ^ (Int.natAbs j) *
        ssrwExp N (fun w => max (0 : ℝ) (((L - 1 : ℕ) : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)|)) := by
    have hsplit : Finset.Icc 1 L = insert 1 (Finset.Icc 2 L) := by
      ext A; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hA1_zero : ssrwProb N (fun w => ∀ k ≤ N, -((1 - 1 : ℕ) : ℤ) < ssrwPos k w ∧ ssrwPos k w < (L : ℤ) - ((1 : ℕ) : ℤ) + 1) = 0 := by
      have hf : ssrwProb N (fun w => ∀ k ≤ N, -((1 - 1 : ℕ) : ℤ) < ssrwPos k w ∧ ssrwPos k w < (L : ℤ) - ((1 : ℕ) : ℤ) + 1) =
          ssrwProb N (fun _ => False) := by
        apply ssrwProb_congr; intro w; simp only [iff_false]; intro h
        have := (h 0 (Nat.zero_le N)).1; rw [ssrwPos_zero] at this; omega
      rw [hf, ssrwProb_sum_indicator_rj]; simp
    rw [hA1_zero, zero_add, ← hsum_strip L hL]
    refine Finset.sum_bij (fun A _ => A - 1) ?_ ?_ ?_ ?_
    · intro A hA; simp only [Finset.mem_Icc] at hA ⊢; omega
    · intro A₁ h1 A₂ h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
    · intro A' hA'; simp only [Finset.mem_Icc] at hA'
      exact ⟨A' + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro A hA; have hA2 : 2 ≤ A := (Finset.mem_Icc.mp hA).1
      apply ssrwProb_congr; intro w; refine forall₂_congr fun k _ => ?_
      have hcast : (L : ℤ) - (A : ℤ) + 1 = (L : ℤ) - ((A - 1 : ℕ) : ℤ) := by omega
      rw [hcast]
  rw [hT1, hT2, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  -- Shrink `Finset.Icc (-(2N+1)) (2N+1)` to `Finset.Icc (-N) N`: all terms with `|j| ≥ N + 1` vanish identically!
  have hsub : Finset.Icc (-(N : ℤ)) (N : ℤ) ⊆ Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * (N : ℤ) + 1) :=
    Finset.Icc_subset_Icc (by omega) (by omega)
  symm; refine Finset.sum_subset hsub fun j _ hjnot => ?_
  have hj_big : (N : ℤ) + 1 ≤ |j| := by
    simp only [Finset.mem_Icc] at hjnot
    rcases abs_cases j with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have h1z : ssrwExp N (fun w => max (0 : ℝ) ((L : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * ((L + 1 : ℕ) : ℝ)|)) = 0 := by
    rw [ssrwExp_congr_rj N (g := fun _ => (0 : ℝ))]
    · unfold ssrwExp; simp
    · intro w; rw [max_eq_left_iff]
      have hw : |(ssrwPos N w : ℝ)| ≤ (N : ℝ) := by exact_mod_cast ssrwPos_abs_le_rj N w
      have hjR : (N : ℝ) + 1 ≤ |(j : ℝ)| := by exact_mod_cast hj_big
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
      have htri := abs_sub_abs_le_abs_sub ((j : ℝ) * ((L + 1 : ℕ) : ℝ)) (ssrwPos N w : ℝ)
      have hLabs : |((L + 1 : ℕ) : ℝ)| = ((L + 1 : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_sub_comm, abs_mul, hLabs] at htri
      have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; rfl
      rw [hcast] at htri ⊢
      nlinarith only [htri, hw, hjR, hL1, Nat.cast_nonneg (α := ℝ) N]
  have h2z : ssrwExp N (fun w => max (0 : ℝ) (((L - 1 : ℕ) : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)|)) = 0 := by
    rw [ssrwExp_congr_rj N (g := fun _ => (0 : ℝ))]
    · unfold ssrwExp; simp
    · intro w; rw [max_eq_left_iff]
      have hw : |(ssrwPos N w : ℝ)| ≤ (N : ℝ) := by exact_mod_cast ssrwPos_abs_le_rj N w
      have hjR : (N : ℝ) + 1 ≤ |(j : ℝ)| := by exact_mod_cast hj_big
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
      have hLm1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL]; simp
      have htri := abs_sub_abs_le_abs_sub ((j : ℝ) * (L : ℝ)) (ssrwPos N w : ℝ)
      have hLabs : |(L : ℝ)| = (L : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_sub_comm, abs_mul, hLabs] at htri
      nlinarith only [htri, hw, hjR, hL1, hLm1, Nat.cast_nonneg (α := ℝ) N]
  rw [h1z, h2z, sub_self, mul_zero]

/-! #### Elementary Mills Ratio & Zero-Infinite-Series Feller (1951) `bmRangeCDF z` -/

/-- Elementary Mills ratio: for EVERY `x > 0`, `1 - Φ(x) < φ(x) / x`. -/
private theorem one_sub_gaussianCDF_lt_div_rj {x : ℝ} (hx : 0 < x) :
    1 - gaussianCDF x < gaussianPDF x / x := by
  let h : ℝ → ℝ := fun t => gaussianPDF t / t - (1 - gaussianCDF t)
  have hanti : StrictAntiOn h (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · intro t ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      have hd1 : HasDerivAt (fun u => gaussianPDF u / u)
          (((-t * gaussianPDF t) * t - gaussianPDF t * 1) / t ^ 2) t :=
        (hasDerivAt_gaussianPDF t).fun_div (hasDerivAt_id t) ht0
      have hd2 : HasDerivAt (fun u => 1 - gaussianCDF u) (-gaussianPDF t) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_gaussianCDF t)
      exact (hd1.fun_sub hd2).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have ht_pos : 0 < t := ht
      have ht0 : t ≠ 0 := ne_of_gt ht_pos
      have hd1 : HasDerivAt (fun u => gaussianPDF u / u)
          (((-t * gaussianPDF t) * t - gaussianPDF t * 1) / t ^ 2) t :=
        (hasDerivAt_gaussianPDF t).fun_div (hasDerivAt_id t) ht0
      have hd2 : HasDerivAt (fun u => 1 - gaussianCDF u) (-gaussianPDF t) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_gaussianCDF t)
      have hder : HasDerivAt h (((-t * gaussianPDF t) * t - gaussianPDF t * 1) / t ^ 2 - -gaussianPDF t) t :=
        hd1.fun_sub hd2
      rw [hder.deriv]
      have hsimp : ((-t * gaussianPDF t) * t - gaussianPDF t * 1) / t ^ 2 - -gaussianPDF t =
          -(gaussianPDF t / t ^ 2) := by
        field_simp [ht0]; ring
      rw [hsimp, neg_lt_zero]
      have hpdf_pos : 0 < gaussianPDF t := by unfold gaussianPDF; positivity
      exact div_pos hpdf_pos (sq_pos_of_pos ht_pos)
  have hlim : Filter.Tendsto h Filter.atTop (nhds 0) := by
    have hpdf0 : Filter.Tendsto (fun t : ℝ => gaussianPDF t / t) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      refine ⟨max 1 (1 / ε + 1), fun t ht => ?_⟩
      have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
      have htε : 1 / ε < t := lt_of_lt_of_le (by linarith [le_max_right 1 (1 / ε + 1)]) ht
      have ht_pos : 0 < t := by linarith
      have hpdf_le : gaussianPDF t ≤ 1 := by
        unfold gaussianPDF
        have hexp : Real.exp (-(t ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg t])
        have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]
          exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
        have hdiv : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; exact hpi
        nlinarith [Real.exp_pos (-(t ^ 2 / 2))]
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (by unfold gaussianPDF; positivity) ht_pos)]
      have hlt : 1 / t < ε := by
        rw [div_lt_iff₀ ht_pos]; have := (div_lt_iff₀ hε).mp htε; linarith
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hpdf_le (le_of_lt ht_pos)) hlt
    have hcdf0 : Filter.Tendsto (fun t : ℝ => 1 - gaussianCDF t) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)).sub tendsto_gaussianCDF_atTop
    simpa using hpdf0.sub hcdf0
  have hge0 : 0 ≤ h (x + 1) := by
    refine le_of_tendsto hlim ?_
    refine Filter.eventually_atTop.mpr ⟨x + 1, fun t ht => ?_⟩
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hanti (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hlt)
  have hgt : h (x + 1) < h x :=
    hanti (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  dsimp only [h] at hge0 hgt; linarith

/-- The `k`-th term `k * (1 - Φ(k z))` in Feller's (1951) Brownian range CDF expansion. -/
noncomputable def fellerRangeTerm (z : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * (1 - gaussianCDF ((k : ℝ) * z))

/-- Finite `M`-term Feller (1951) Brownian range truncation `1 - 8 ∑_{k=1}^M (-1)^{k-1} k (1 - Φ(k z))`. -/
noncomputable def bmRangeCDFTrunc (z : ℝ) (M : ℕ) : ℝ :=
  1 - 8 * ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * fellerRangeTerm z k

/-- Even-pair alternation base index `⌈1 / z⌉₊ + 1` past which `fellerRangeTerm z k` strictly decreases. -/
noncomputable def bmRangeBase (z : ℝ) : ℕ :=
  ⌈1 / z⌉₊ + 1

/-- Canonical zero-infinite-series Feller (1951) Brownian range CDF `P(sup B - inf B ≤ z)`,
defined order-theoretically as the `sSup` of strictly-increasing odd truncated sums past `bmRangeBase z`. -/
noncomputable def bmRangeCDF (z : ℝ) : ℝ :=
  if 0 < z then sSup (Set.range (fun j : ℕ => bmRangeCDFTrunc z (2 * (bmRangeBase z + j) + 1))) else 0

theorem bmRangeCDF_nonpos {z : ℝ} (hz : z ≤ 0) : bmRangeCDF z = 0 := by
  unfold bmRangeCDF; simp [not_lt.mpr hz]

/-- **Theorem 2.3 (`fellerRangeTerm_strictAnti`)**: For every `z > 0` and every `k ≥ ⌈1 / z⌉₊`
(`k ≥ 1`), `0 < fellerRangeTerm z k` and `fellerRangeTerm z (k + 1) < fellerRangeTerm z k`. -/
theorem fellerRangeTerm_strictAnti {z : ℝ} (hz : 0 < z) :
    (∀ k : ℕ, 1 ≤ k → 0 < fellerRangeTerm z k) ∧
    (∀ k : ℕ, ⌈1 / z⌉₊ ≤ k → 1 ≤ k → fellerRangeTerm z (k + 1) < fellerRangeTerm z k) := by
  constructor
  · intro k hk
    unfold fellerRangeTerm
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_pos : 0 < 1 - gaussianCDF ((k : ℝ) * z) := by linarith [(gaussianCDF_pos_and_lt_one ((k : ℝ) * z)).2]
    exact mul_pos hk_pos hq_pos
  · intro k hk hk1
    have hanti : StrictAntiOn (fun u : ℝ => u * (1 - gaussianCDF u)) (Set.Ici 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici 1) ?_ ?_
      · exact (continuous_id.mul (continuous_const.sub gaussianCDF_continuous)).continuousOn
      · intro u hu
        rw [interior_Ici] at hu
        have hu1 : 1 < u := hu
        have hu0 : 0 < u := by linarith
        have hd : HasDerivAt (fun t => t * (1 - gaussianCDF t))
            (1 * (1 - gaussianCDF u) + u * (-gaussianPDF u)) u :=
          (hasDerivAt_id u).fun_mul (by simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_gaussianCDF u))
        rw [hd.deriv]
        have hmills := one_sub_gaussianCDF_lt_div_rj hu0
        have hpdf_pos : 0 < gaussianPDF u := by unfold gaussianPDF; positivity
        have hdiv_lt : gaussianPDF u / u < u * gaussianPDF u := by
          rw [div_lt_iff₀ hu0]
          have h1 : 1 < u * u := by nlinarith only [hu1]
          nlinarith only [h1, hpdf_pos]
        linarith only [hmills, hdiv_lt]
    have hkz1 : 1 ≤ (k : ℝ) * z := (div_le_iff₀ hz).mp (le_trans (Nat.le_ceil (1 / z)) (Nat.cast_le.mpr hk))
    have hlt := hanti (a := (k : ℝ) * z) (b := ((k + 1 : ℕ) : ℝ) * z)
      (Set.mem_Ici.mpr hkz1) (Set.mem_Ici.mpr (by push_cast; nlinarith only [hkz1, hz]))
      (by push_cast; nlinarith only [hz])
    unfold fellerRangeTerm
    have hmul : (((k + 1 : ℕ) : ℝ) * (1 - gaussianCDF (((k + 1 : ℕ) : ℝ) * z))) * z <
        ((k : ℝ) * (1 - gaussianCDF ((k : ℝ) * z))) * z := by
      have h1 : (((k + 1 : ℕ) : ℝ) * (1 - gaussianCDF (((k + 1 : ℕ) : ℝ) * z))) * z =
          (((k + 1 : ℕ) : ℝ) * z) * (1 - gaussianCDF (((k + 1 : ℕ) : ℝ) * z)) := by ring
      have h2 : ((k : ℝ) * (1 - gaussianCDF ((k : ℝ) * z))) * z =
          ((k : ℝ) * z) * (1 - gaussianCDF ((k : ℝ) * z)) := by ring
      rw [h1, h2]; exact hlt
    exact lt_of_mul_lt_mul_right hmul (le_of_lt hz)

private theorem bmRangeCDFTrunc_step_rj (z : ℝ) (M : ℕ) :
    bmRangeCDFTrunc z (M + 1) =
      bmRangeCDFTrunc z M + 8 * ((-1 : ℝ) ^ (M + 1) * fellerRangeTerm z (M + 1)) := by
  unfold bmRangeCDFTrunc
  have hI : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.sum_insert (by simp)]
  have hsub : M + 1 - 1 = M := by omega
  rw [hsub, pow_succ (-1 : ℝ) M]; ring

/-- **Theorem 2.4 (`bmRangeCDF_sandwich`) — Exact Alternating Bracket for `bmRangeCDF z`**:
For every `z > 0` and every `m ≥ bmRangeBase z`,
`bmRangeCDFTrunc z (2 * m + 1) ≤ bmRangeCDF z ∧ bmRangeCDF z ≤ bmRangeCDFTrunc z (2 * m)`,
with gap `8 * fellerRangeTerm z (2 * m + 1)`. -/
theorem bmRangeCDF_sandwich {z : ℝ} (hz : 0 < z) {m : ℕ} (hm : bmRangeBase z ≤ m) :
    bmRangeCDFTrunc z (2 * m + 1) ≤ bmRangeCDF z ∧ bmRangeCDF z ≤ bmRangeCDFTrunc z (2 * m) := by
  rcases fellerRangeTerm_strictAnti hz with ⟨ht_pos, ht_anti⟩
  set k0 : ℕ := bmRangeBase z
  have hk0_ge : ⌈1 / z⌉₊ + 1 ≤ k0 := le_rfl
  have hodd_mono : Monotone (fun j : ℕ => bmRangeCDFTrunc z (2 * (k0 + j) + 1)) := by
    refine monotone_nat_of_le_succ fun j => ?_
    have hstep : bmRangeCDFTrunc z (2 * (k0 + (j + 1)) + 1) =
        bmRangeCDFTrunc z (2 * (k0 + j) + 1) +
          8 * ((-1 : ℝ) ^ (2 * (k0 + j) + 2) * fellerRangeTerm z (2 * (k0 + j) + 2)) +
          8 * ((-1 : ℝ) ^ (2 * (k0 + j) + 3) * fellerRangeTerm z (2 * (k0 + j) + 3)) := by
      rw [show 2 * (k0 + (j + 1)) + 1 = (2 * (k0 + j) + 2) + 1 by omega, bmRangeCDFTrunc_step_rj,
        show 2 * (k0 + j) + 2 = (2 * (k0 + j) + 1) + 1 by omega, bmRangeCDFTrunc_step_rj]
    rw [hstep]
    have hp1 : (-1 : ℝ) ^ (2 * (k0 + j) + 2) = 1 := by
      rw [show 2 * (k0 + j) + 2 = 2 * (k0 + j + 1) by omega, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * (k0 + j) + 3) = -1 := by
      rw [show 2 * (k0 + j) + 3 = 2 * (k0 + j + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hp1, hp2]
    have hle := le_of_lt (ht_anti (2 * (k0 + j) + 2) (by omega) (by omega))
    rw [show 2 * (k0 + j) + 2 + 1 = 2 * (k0 + j) + 3 by omega] at hle
    linarith
  have heven_anti : Antitone (fun j : ℕ => bmRangeCDFTrunc z (2 * (k0 + j))) := by
    refine antitone_nat_of_succ_le fun j => ?_
    have hstep : bmRangeCDFTrunc z (2 * (k0 + (j + 1))) =
        bmRangeCDFTrunc z (2 * (k0 + j)) +
          8 * ((-1 : ℝ) ^ (2 * (k0 + j) + 1) * fellerRangeTerm z (2 * (k0 + j) + 1)) +
          8 * ((-1 : ℝ) ^ (2 * (k0 + j) + 2) * fellerRangeTerm z (2 * (k0 + j) + 2)) := by
      rw [show 2 * (k0 + (j + 1)) = (2 * (k0 + j) + 1) + 1 by omega, bmRangeCDFTrunc_step_rj,
        bmRangeCDFTrunc_step_rj]
    rw [hstep]
    have hp1 : (-1 : ℝ) ^ (2 * (k0 + j) + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * (k0 + j) + 2) = 1 := by
      rw [show 2 * (k0 + j) + 2 = 2 * (k0 + j + 1) by omega, pow_mul]; norm_num
    rw [hp1, hp2]
    have hle := le_of_lt (ht_anti (2 * (k0 + j) + 1) (by omega) (by omega))
    rw [show 2 * (k0 + j) + 1 + 1 = 2 * (k0 + j) + 2 by omega] at hle
    linarith
  have hodd_le_even_same : ∀ j : ℕ, bmRangeCDFTrunc z (2 * (k0 + j) + 1) ≤ bmRangeCDFTrunc z (2 * (k0 + j)) := by
    intro j; rw [bmRangeCDFTrunc_step_rj]
    have hp : (-1 : ℝ) ^ (2 * (k0 + j) + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hp]; linarith [ht_pos (2 * (k0 + j) + 1) (by omega)]
  have hodd_le_even : ∀ i j : ℕ, bmRangeCDFTrunc z (2 * (k0 + i) + 1) ≤ bmRangeCDFTrunc z (2 * (k0 + j)) := by
    intro i j
    calc bmRangeCDFTrunc z (2 * (k0 + i) + 1) ≤ bmRangeCDFTrunc z (2 * (k0 + max i j) + 1) := hodd_mono (le_max_left i j)
      _ ≤ bmRangeCDFTrunc z (2 * (k0 + max i j)) := hodd_le_even_same (max i j)
      _ ≤ bmRangeCDFTrunc z (2 * (k0 + j)) := heven_anti (le_max_right i j)
  have hbdd : BddAbove (Set.range (fun j : ℕ => bmRangeCDFTrunc z (2 * (k0 + j) + 1))) :=
    ⟨bmRangeCDFTrunc z (2 * k0), by rintro _ ⟨j, rfl⟩; exact hodd_le_even j 0⟩
  have hm_eq : m = k0 + (m - k0) := by omega
  unfold bmRangeCDF; simp only [hz, ↓reduceIte]
  rw [hm_eq]
  exact ⟨le_csSup hbdd ⟨m - k0, rfl⟩,
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hodd_le_even j (m - k0))⟩

/-! #### Exact Algebraic Tent-to-Feller-Series Identity & SSRW Range Limit -/

/-- Exact finite-`M` algebraic identity relating the continuous tent sum to `bmRangeCDFTrunc z (M - 1)`:
`2 (Φ(z) - 1/2) + 2 ∑_{j=1}^M (-1)^j [(j+1)(Φ((j+1)z) - Φ(jz)) - (j-1)(Φ(jz) - Φ((j-1)z))]`
`= bmRangeCDFTrunc z (M - 1) + 2 (-1)^M [3 M (1 - Φ(M z)) - (M + 1) (1 - Φ((M+1) z))]` (`M ≥ 1`). -/
private theorem feller_tent_limit_identity_rj (z : ℝ) : ∀ (M : ℕ), 1 ≤ M →
    (2 * gaussianCDF z - 1) +
      2 * ∑ j ∈ Finset.Icc 1 M, (-1 : ℝ) ^ j *
        (((j + 1 : ℕ) : ℝ) * (gaussianCDF (((j + 1 : ℕ) : ℝ) * z) - gaussianCDF ((j : ℝ) * z)) -
         ((j - 1 : ℕ) : ℝ) * (gaussianCDF ((j : ℝ) * z) - gaussianCDF (((j - 1 : ℕ) : ℝ) * z))) =
      bmRangeCDFTrunc z (M - 1) +
        2 * (-1 : ℝ) ^ M *
          (3 * (M : ℝ) * (1 - gaussianCDF ((M : ℝ) * z)) -
           ((M + 1 : ℕ) : ℝ) * (1 - gaussianCDF (((M + 1 : ℕ) : ℝ) * z))) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
      unfold bmRangeCDFTrunc
      simp only [Nat.sub_self, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty,
        mul_zero, sub_zero, Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one,
        one_mul, Nat.cast_zero, zero_mul, sub_zero]
      push_cast; ring
  | succ M hM ih =>
      have hI : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), mul_add, add_comm (2 * _), ← add_assoc, ih]
      have hstep : bmRangeCDFTrunc z M =
          bmRangeCDFTrunc z (M - 1) + 8 * ((-1 : ℝ) ^ M * fellerRangeTerm z M) := by
        have h := bmRangeCDFTrunc_step_rj z (M - 1)
        rwa [show M - 1 + 1 = M by omega] at h
      rw [show M + 1 - 1 = M by omega, hstep]
      unfold fellerRangeTerm
      rw [pow_succ (-1 : ℝ) M]
      push_cast; ring

/-- Helper: single SSRW tent term `D_j(N, L)` for `j ≥ 1` (`L = ⌈z √N⌉₊`) converges to
`(j + 1)(Φ((j+1)z) - Φ(jz)) - (j - 1)(Φ(jz) - Φ((j-1)z))`. -/
private theorem ssrw_tent_term_tendsto_rj {z : ℝ} (hz : 0 < z) (j : ℕ) (hj : 1 ≤ j) :
    Filter.Tendsto
      (fun N : ℕ =>
        ssrwExp N (fun w => max (0 : ℝ) ((⌈z * Real.sqrt (N : ℝ)⌉₊ : ℝ) -
            |(ssrwPos N w : ℝ) - (j : ℝ) * ((⌈z * Real.sqrt (N : ℝ)⌉₊ + 1 : ℕ) : ℝ)|)) -
        ssrwExp N (fun w => max (0 : ℝ) (((⌈z * Real.sqrt (N : ℝ)⌉₊ - 1 : ℕ) : ℝ) -
            |(ssrwPos N w : ℝ) - (j : ℝ) * (⌈z * Real.sqrt (N : ℝ)⌉₊ : ℝ)|)))
      Filter.atTop
      (nhds (((j + 1 : ℕ) : ℝ) * (gaussianCDF (((j + 1 : ℕ) : ℝ) * z) - gaussianCDF ((j : ℝ) * z)) -
             ((j - 1 : ℕ) : ℝ) * (gaussianCDF ((j : ℝ) * z) - gaussianCDF (((j - 1 : ℕ) : ℝ) * z)))) := by
  -- Helper: interval probability `P(a * √N ≤ W_N ≤ b * √N)` and `P(a * √N + c₁ ≤ W_N ≤ b * √N + c₂)` via `ssrw_berry_esseen`!
  have hband_zero : ∀ (u : ℝ) (W : ℝ), 0 ≤ W →
      Filter.Tendsto
        (fun N : ℕ => ssrwProb N (fun w => u * Real.sqrt (N : ℝ) - W ≤ (ssrwPos N w : ℝ) ∧
          (ssrwPos N w : ℝ) ≤ u * Real.sqrt (N : ℝ) + W))
        Filter.atTop (nhds 0) := by
    intro u W hW
    rw [Metric.tendsto_atTop]; intro ε hε
    set N₀ : ℕ := max 4 (⌈((2 * W + 1300) / ε) ^ 2⌉₊ + 4)
    refine ⟨N₀, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := by dsimp only [N₀] at hN; omega
    have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hrt_gt : (2 * W + 1300) / ε < Real.sqrt (N : ℝ) := by
      have h1 : ((2 * W + 1300) / ε) ^ 2 < (N : ℝ) := by
        have : (⌈((2 * W + 1300) / ε) ^ 2⌉₊ : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by dsimp only [N₀] at hN; omega)
        exact lt_of_le_of_lt (Nat.le_ceil _) this
      have := Real.sqrt_lt_sqrt (by positivity) h1; rwa [Real.sqrt_sq (by positivity)] at this
    have hprob_eq : ssrwProb N (fun w => u * Real.sqrt (N : ℝ) - W ≤ (ssrwPos N w : ℝ) ∧
          (ssrwPos N w : ℝ) ≤ u * Real.sqrt (N : ℝ) + W) =
        ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ (u + W / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)) -
        ssrwProb N (fun w => (ssrwPos N w : ℝ) < (u - W / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)) := by
      classical
      have h1 : (u + W / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) = u * Real.sqrt (N : ℝ) + W := by
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hrt_pos)]
      have h2 : (u - W / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) = u * Real.sqrt (N : ℝ) - W := by
        rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hrt_pos)]
      rw [h1, h2]
      simp_rw [ssrwProb_sum_indicator_rj, ← sub_div, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun w _ => ?_
      by_cases ha : u * Real.sqrt (N : ℝ) - W ≤ (ssrwPos N w : ℝ) <;>
        by_cases hb : (ssrwPos N w : ℝ) ≤ u * Real.sqrt (N : ℝ) + W
      · have hnot : ¬ (ssrwPos N w : ℝ) < u * Real.sqrt (N : ℝ) - W := not_lt.mpr ha
        simp only [ha, hb, hnot, and_self, ↓reduceIte, sub_zero]
      · have hnot : ¬ (ssrwPos N w : ℝ) < u * Real.sqrt (N : ℝ) - W := not_lt.mpr ha
        simp only [ha, hb, hnot, and_false, ↓reduceIte, sub_self]
      · have hlt : (ssrwPos N w : ℝ) < u * Real.sqrt (N : ℝ) - W := not_le.mp ha
        simp only [ha, hb, hlt, false_and, ↓reduceIte, sub_self]
      · exfalso; linarith only [not_le.mp ha, not_le.mp hb, hW]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ssrwProb_nonneg N _), hprob_eq]
    have hbe1 := abs_le.mp (ssrw_berry_esseen hN1 (u + W / Real.sqrt (N : ℝ)))
    have hbe2 := abs_le.mp (ssrw_berry_esseen_lt hN1 (u - W / Real.sqrt (N : ℝ)))
    have hlip := gaussianCDF_lipschitz_one_rj (u + W / Real.sqrt (N : ℝ)) (u - W / Real.sqrt (N : ℝ))
    have hsub : (u + W / Real.sqrt (N : ℝ)) - (u - W / Real.sqrt (N : ℝ)) = 2 * W / Real.sqrt (N : ℝ) := by ring
    have habs_2W : |2 * W / Real.sqrt (N : ℝ)| = 2 * W / Real.sqrt (N : ℝ) := abs_of_nonneg (by positivity)
    rw [hsub, habs_2W] at hlip
    have hΦ_le : gaussianCDF (u + W / Real.sqrt (N : ℝ)) - gaussianCDF (u - W / Real.sqrt (N : ℝ)) ≤
        2 * W / Real.sqrt (N : ℝ) := le_trans (le_abs_self _) hlip
    have htot : (2 * W + 1300) / Real.sqrt (N : ℝ) < ε := by
      rw [div_lt_iff₀ hrt_pos]; have := (div_lt_iff₀ hε).mp hrt_gt; linarith
    have hsum_div : 2 * W / Real.sqrt (N : ℝ) + 600 / Real.sqrt (N : ℝ) + 601 / Real.sqrt (N : ℝ) ≤
        (2 * W + 1300) / Real.sqrt (N : ℝ) := by
      rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hrt_pos)
    linarith only [hbe1.2, hbe2.1, hΦ_le, hsum_div, htot]
  have hint_lim : ∀ (a b : ℝ), a < b →
      Filter.Tendsto
        (fun N : ℕ => ssrwProb N (fun w => a * Real.sqrt (N : ℝ) < (ssrwPos N w : ℝ) ∧
          (ssrwPos N w : ℝ) ≤ b * Real.sqrt (N : ℝ)))
        Filter.atTop (nhds (gaussianCDF b - gaussianCDF a)) := by
    intro a b hab
    have h1 : Filter.Tendsto (fun N : ℕ => ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ b * Real.sqrt (N : ℝ)))
        Filter.atTop (nhds (gaussianCDF b)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      set N₀ : ℕ := max 4 (⌈(650 / ε) ^ 2⌉₊ + 4)
      refine ⟨N₀, fun N hN => ?_⟩
      have hN1 : 1 ≤ N := by dsimp only [N₀] at hN; omega
      have hrt_gt : 650 / ε < Real.sqrt (N : ℝ) := by
        have h1 : (650 / ε) ^ 2 < (N : ℝ) := by
          have : (⌈(650 / ε) ^ 2⌉₊ : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by dsimp only [N₀] at hN; omega)
          exact lt_of_le_of_lt (Nat.le_ceil _) this
        have := Real.sqrt_lt_sqrt (by positivity) h1; rwa [Real.sqrt_sq (by positivity)] at this
      have hrt_pos : 0 < Real.sqrt (N : ℝ) := lt_of_le_of_lt (by positivity) hrt_gt
      have hbe := ssrw_berry_esseen hN1 b
      rw [Real.dist_eq]; refine lt_of_le_of_lt hbe ?_
      rw [div_lt_iff₀ hrt_pos]; have := (div_lt_iff₀ hε).mp hrt_gt; linarith
    have h2 : Filter.Tendsto (fun N : ℕ => ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ a * Real.sqrt (N : ℝ)))
        Filter.atTop (nhds (gaussianCDF a)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      set N₀ : ℕ := max 4 (⌈(650 / ε) ^ 2⌉₊ + 4)
      refine ⟨N₀, fun N hN => ?_⟩
      have hN1 : 1 ≤ N := by dsimp only [N₀] at hN; omega
      have hrt_gt : 650 / ε < Real.sqrt (N : ℝ) := by
        have h1 : (650 / ε) ^ 2 < (N : ℝ) := by
          have : (⌈(650 / ε) ^ 2⌉₊ : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by dsimp only [N₀] at hN; omega)
          exact lt_of_le_of_lt (Nat.le_ceil _) this
        have := Real.sqrt_lt_sqrt (by positivity) h1; rwa [Real.sqrt_sq (by positivity)] at this
      have hrt_pos : 0 < Real.sqrt (N : ℝ) := lt_of_le_of_lt (by positivity) hrt_gt
      have hbe := ssrw_berry_esseen hN1 a
      rw [Real.dist_eq]; refine lt_of_le_of_lt hbe ?_
      rw [div_lt_iff₀ hrt_pos]; have := (div_lt_iff₀ hε).mp hrt_gt; linarith
    refine (h1.sub h2).congr fun N => ?_
    classical
    simp_rw [ssrwProb_sum_indicator_rj, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun w _ => ?_
    by_cases ha : (ssrwPos N w : ℝ) ≤ a * Real.sqrt (N : ℝ) <;>
      by_cases hb : (ssrwPos N w : ℝ) ≤ b * Real.sqrt (N : ℝ)
    · have hnot : ¬ a * Real.sqrt (N : ℝ) < (ssrwPos N w : ℝ) := not_lt.mpr ha
      simp only [ha, hb, hnot, false_and, ↓reduceIte, sub_self]
    · exfalso; have := mul_le_mul_of_nonneg_right (le_of_lt hab) (Real.sqrt_nonneg (N : ℝ)); linarith
    · have hgt : a * Real.sqrt (N : ℝ) < (ssrwPos N w : ℝ) := not_le.mp ha
      simp only [ha, hb, hgt, and_self, ↓reduceIte, sub_zero]
    · have hgt : a * Real.sqrt (N : ℝ) < (ssrwPos N w : ℝ) := not_le.mp ha
      simp only [ha, hb, hgt, and_false, ↓reduceIte, sub_self]
  -- Compare `D_j(N, L)` with `(j+1) P(jz √N < W_N ≤ (j+1)z √N) - (j-1) P((j-1)z √N < W_N ≤ jz √N)`!
  -- Their pointwise difference vanishes outside the 3 narrow boundary bands of half-width `W := 4 * (j + 2)`
  -- around `(j - 1)z √N`, `j z √N`, `(j + 1)z √N`, and is bounded by `2 * (j + 1)` everywhere!
  set W : ℝ := 4 * ((j : ℝ) + 2)
  have hW_nn : 0 ≤ W := by positivity
  have hmain_lim :=
    (tendsto_const_nhds (x := ((j + 1 : ℕ) : ℝ)).mul (hint_lim ((j : ℝ) * z) (((j + 1 : ℕ) : ℝ) * z) (by push_cast; nlinarith))).sub
    (tendsto_const_nhds (x := ((j - 1 : ℕ) : ℝ)).mul (hint_lim (((j - 1 : ℕ) : ℝ) * z) ((j : ℝ) * z) (by
      rw [Nat.cast_sub hj]; push_cast; nlinarith)))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hmain_lim) (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hband_zero (((j - 1 : ℕ) : ℝ) * z) W hW_nn)) (ε / (12 * ((j : ℝ) + 2))) (by positivity)
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp (hband_zero ((j : ℝ) * z) W hW_nn)) (ε / (12 * ((j : ℝ) + 2))) (by positivity)
  obtain ⟨N₄, hN₄⟩ := (Metric.tendsto_atTop.mp (hband_zero (((j + 1 : ℕ) : ℝ) * z) W hW_nn)) (ε / (12 * ((j : ℝ) + 2))) (by positivity)
  set N₅ : ℕ := max 4 (⌈((2 * W + 4) / z) ^ 2⌉₊ + 4)
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) N₅, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hN
  have hN4 : N₄ ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hN
  have hN5 : N₅ ≤ N := le_trans (le_max_right _ _) hN
  have hrt_gt : (2 * W + 4) / z < Real.sqrt (N : ℝ) := by
    have h1 : ((2 * W + 4) / z) ^ 2 < (N : ℝ) := by
      have : (⌈((2 * W + 4) / z) ^ 2⌉₊ : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by dsimp only [N₅] at hN5; omega)
      exact lt_of_le_of_lt (Nat.le_ceil _) this
    have := Real.sqrt_lt_sqrt (by positivity) h1; rwa [Real.sqrt_sq (by positivity)] at this
  have hL_big : 2 * W + 4 < z * Real.sqrt (N : ℝ) := by
    have := (div_lt_iff₀ hz).mp hrt_gt; linarith
  set L : ℕ := ⌈z * Real.sqrt (N : ℝ)⌉₊
  have hL_lo : z * Real.sqrt (N : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_hi : (L : ℝ) < z * Real.sqrt (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL_ge2 : 2 ≤ L := by
    have h2 : (2 : ℝ) < (L : ℝ) := by linarith only [hL_big, hL_lo, hW_nn]
    exact_mod_cast le_of_lt h2
  -- Pointwise difference bound between tent difference and step function!
  classical
  have hdiff_bd :
      |(ssrwExp N (fun w => max (0 : ℝ) ((L : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * ((L + 1 : ℕ) : ℝ)|)) -
        ssrwExp N (fun w => max (0 : ℝ) (((L - 1 : ℕ) : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)|))) -
       (((j + 1 : ℕ) : ℝ) * ssrwProb N (fun w => ((j : ℝ) * z) * Real.sqrt (N : ℝ) < (ssrwPos N w : ℝ) ∧
            (ssrwPos N w : ℝ) ≤ (((j + 1 : ℕ) : ℝ) * z) * Real.sqrt (N : ℝ)) -
        ((j - 1 : ℕ) : ℝ) * ssrwProb N (fun w => (((j - 1 : ℕ) : ℝ) * z) * Real.sqrt (N : ℝ) < (ssrwPos N w : ℝ) ∧
            (ssrwPos N w : ℝ) ≤ ((j : ℝ) * z) * Real.sqrt (N : ℝ)))| ≤
      2 * ((j : ℝ) + 2) *
        (ssrwProb N (fun w => (((j - 1 : ℕ) : ℝ) * z) * Real.sqrt (N : ℝ) - W ≤ (ssrwPos N w : ℝ) ∧
            (ssrwPos N w : ℝ) ≤ (((j - 1 : ℕ) : ℝ) * z) * Real.sqrt (N : ℝ) + W) +
         ssrwProb N (fun w => ((j : ℝ) * z) * Real.sqrt (N : ℝ) - W ≤ (ssrwPos N w : ℝ) ∧
            (ssrwPos N w : ℝ) ≤ ((j : ℝ) * z) * Real.sqrt (N : ℝ) + W) +
         ssrwProb N (fun w => (((j + 1 : ℕ) : ℝ) * z) * Real.sqrt (N : ℝ) - W ≤ (ssrwPos N w : ℝ) ∧
            (ssrwPos N w : ℝ) ≤ (((j + 1 : ℕ) : ℝ) * z) * Real.sqrt (N : ℝ) + W)) := by
    rw [← ssrwExp_sub_rj]
    simp_rw [← ssrwExp_indicator, ← ssrwExp_const_mul_rj, ← ssrwExp_sub_rj, ← ssrwExp_add_rj]
    rw [← ssrwExp_const_mul_rj]
    refine le_trans (abs_ssrwExp_le_rj N _) (ssrwExp_mono_rj N fun w => ?_)
    have hdec_eq : ∀ (P : Prop) (d₁ d₂ : Decidable P), (@ite ℝ P d₁ 1 0) = @ite ℝ P d₂ 1 0 :=
      fun P _ _ => by by_cases h : P <;> simp [h]
    simp_rw [hdec_eq _ (Classical.propDecidable _) _]
    set x : ℝ := (ssrwPos N w : ℝ)
    set t_lo : ℝ := (((j - 1 : ℕ) : ℝ) * z) * Real.sqrt (N : ℝ)
    set t_mid : ℝ := ((j : ℝ) * z) * Real.sqrt (N : ℝ)
    set t_hi : ℝ := (((j + 1 : ℕ) : ℝ) * z) * Real.sqrt (N : ℝ)
    have hite_t : ∀ (P : Prop) [Decidable P], P → (if P then (1 : ℝ) else 0) = 1 := fun P _ h => by simp [h]
    have hite_f : ∀ (P : Prop) [Decidable P], ¬ P → (if P then (1 : ℝ) else 0) = 0 := fun P _ h => by simp [h]
    have hj_sub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj]; simp
    have hj_add : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
    have hL_add : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; rfl
    have hL_sub : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ L)]; simp
    -- Universal bound `|tent_diff| ≤ j + 1`!
    have htent_abs : |max (0 : ℝ) ((L : ℝ) - |x - (j : ℝ) * ((L + 1 : ℕ) : ℝ)|) -
        max (0 : ℝ) (((L - 1 : ℕ) : ℝ) - |x - (j : ℝ) * (L : ℝ)|)| ≤ (j : ℝ) + 1 := by
      have h1 : ∀ u v : ℝ, |max (0 : ℝ) u - max (0 : ℝ) v| ≤ |u - v| := fun u v => by
        rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
        · rw [max_eq_right hu, max_eq_right hv]
        · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu, abs_of_nonneg (by linarith)]; linarith
        · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv, abs_of_nonpos (by linarith)]; linarith
        · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
      refine le_trans (h1 _ _) ?_
      rw [hL_add, hL_sub]
      have hrew : ((L : ℝ) - |x - (j : ℝ) * ((L : ℝ) + 1)|) - ((L : ℝ) - 1 - |x - (j : ℝ) * (L : ℝ)|) =
          1 + (|x - (j : ℝ) * (L : ℝ)| - |x - (j : ℝ) * ((L : ℝ) + 1)|) := by ring
      rw [hrew]
      have htri := abs_add_le (1 : ℝ) (|x - (j : ℝ) * (L : ℝ)| - |x - (j : ℝ) * ((L : ℝ) + 1)|)
      have hsub := abs_abs_sub_abs_le_abs_sub (x - (j : ℝ) * (L : ℝ)) (x - (j : ℝ) * ((L : ℝ) + 1))
      have heq : (x - (j : ℝ) * (L : ℝ)) - (x - (j : ℝ) * ((L : ℝ) + 1)) = (j : ℝ) := by ring
      have hj_abs : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
      rw [heq, hj_abs] at hsub
      rw [abs_one] at htri; linarith only [htri, hsub]
    -- Check if `x` is in ANY of the 3 bands!
    by_cases hband : (t_lo - W ≤ x ∧ x ≤ t_lo + W) ∨ (t_mid - W ≤ x ∧ x ≤ t_mid + W) ∨ (t_hi - W ≤ x ∧ x ≤ t_hi + W)
    · have hind_ge1 : (1 : ℝ) ≤ (if t_lo - W ≤ x ∧ x ≤ t_lo + W then (1 : ℝ) else 0) +
          (if t_mid - W ≤ x ∧ x ≤ t_mid + W then (1 : ℝ) else 0) +
          (if t_hi - W ≤ x ∧ x ≤ t_hi + W then (1 : ℝ) else 0) := by
        have hnn1 : (0 : ℝ) ≤ if t_lo - W ≤ x ∧ x ≤ t_lo + W then 1 else 0 := by split_ifs <;> norm_num
        have hnn2 : (0 : ℝ) ≤ if t_mid - W ≤ x ∧ x ≤ t_mid + W then 1 else 0 := by split_ifs <;> norm_num
        have hnn3 : (0 : ℝ) ≤ if t_hi - W ≤ x ∧ x ≤ t_hi + W then 1 else 0 := by split_ifs <;> norm_num
        rcases hband with h1 | h2 | h3
        · rw [hite_t _ h1]; linarith only [hnn2, hnn3]
        · rw [hite_t _ h2]; linarith only [hnn1, hnn3]
        · rw [hite_t _ h3]; linarith only [hnn1, hnn2]
      have hstep_abs : |((j + 1 : ℕ) : ℝ) * (if t_mid < x ∧ x ≤ t_hi then (1 : ℝ) else 0) -
          ((j - 1 : ℕ) : ℝ) * (if t_lo < x ∧ x ≤ t_mid then (1 : ℝ) else 0)| ≤ (j : ℝ) + 1 := by
        by_cases h1 : t_mid < x ∧ x ≤ t_hi <;> by_cases h2 : t_lo < x ∧ x ≤ t_mid
        · exfalso; linarith only [h1.1, h2.2]
        · rw [hite_t _ h1, hite_f _ h2, mul_one, mul_zero, sub_zero,
            abs_of_nonneg (Nat.cast_nonneg (j + 1)), hj_add]
        · rw [hite_f _ h1, hite_t _ h2, mul_zero, mul_one, zero_sub, abs_neg,
            abs_of_nonneg (Nat.cast_nonneg (j - 1)), hj_sub]; linarith
        · rw [hite_f _ h1, hite_f _ h2, mul_zero, mul_zero, sub_self, abs_zero]; positivity
      have htri := abs_sub
        (max (0 : ℝ) ((L : ℝ) - |x - (j : ℝ) * ((L + 1 : ℕ) : ℝ)|) -
         max (0 : ℝ) (((L - 1 : ℕ) : ℝ) - |x - (j : ℝ) * (L : ℝ)|))
        (((j + 1 : ℕ) : ℝ) * (if t_mid < x ∧ x ≤ t_hi then (1 : ℝ) else 0) -
         ((j - 1 : ℕ) : ℝ) * (if t_lo < x ∧ x ≤ t_mid then (1 : ℝ) else 0))
      have h2j : 2 * ((j : ℝ) + 1) ≤ 2 * ((j : ℝ) + 2) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hind_ge1 (show (0 : ℝ) ≤ 2 * ((j : ℝ) + 2) by positivity)
      linarith only [htri, htent_abs, hstep_abs, h2j, hmul]
    · -- Outside ALL 3 boundary bands, the difference is IDENTICALLY ZERO!
      push Not at hband
      rcases hband with ⟨hb1, hb2, hb3⟩
      have hW_def : W = 4 * ((j : ℝ) + 2) := rfl
      have hnn_rhs : 0 ≤ 2 * ((j : ℝ) + 2) *
          ((if t_lo - W ≤ x ∧ x ≤ t_lo + W then (1 : ℝ) else 0) +
           (if t_mid - W ≤ x ∧ x ≤ t_mid + W then (1 : ℝ) else 0) +
           (if t_hi - W ≤ x ∧ x ≤ t_hi + W then (1 : ℝ) else 0)) := by
        have h1 : (0 : ℝ) ≤ if t_lo - W ≤ x ∧ x ≤ t_lo + W then 1 else 0 := by split_ifs <;> norm_num
        have h2 : (0 : ℝ) ≤ if t_mid - W ≤ x ∧ x ≤ t_mid + W then 1 else 0 := by split_ifs <;> norm_num
        have h3 : (0 : ℝ) ≤ if t_hi - W ≤ x ∧ x ≤ t_hi + W then 1 else 0 := by split_ifs <;> norm_num
        positivity
      -- Compute the exact value in each of the 4 interior regions!
      suffices hzero : (max (0 : ℝ) ((L : ℝ) - |x - (j : ℝ) * ((L + 1 : ℕ) : ℝ)|) -
          max (0 : ℝ) (((L - 1 : ℕ) : ℝ) - |x - (j : ℝ) * (L : ℝ)|)) -
          (((j + 1 : ℕ) : ℝ) * (if t_mid < x ∧ x ≤ t_hi then (1 : ℝ) else 0) -
           ((j - 1 : ℕ) : ℝ) * (if t_lo < x ∧ x ≤ t_mid then (1 : ℝ) else 0)) = 0 by
        rw [hzero, abs_zero]; exact hnn_rhs
      have ht_lo_eq : t_lo = ((j : ℝ) - 1) * (z * Real.sqrt (N : ℝ)) := by dsimp only [t_lo]; rw [hj_sub]; ring
      have ht_mid_eq : t_mid = (j : ℝ) * (z * Real.sqrt (N : ℝ)) := by dsimp only [t_mid]; ring
      have ht_hi_eq : t_hi = ((j : ℝ) + 1) * (z * Real.sqrt (N : ℝ)) := by dsimp only [t_hi]; rw [hj_add]; ring
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hL_ge_j : (j : ℝ) * (z * Real.sqrt (N : ℝ)) ≤ (j : ℝ) * (L : ℝ) :=
        mul_le_mul_of_nonneg_left hL_lo hj_nn
      have hL_le_j : (j : ℝ) * (L : ℝ) ≤ (j : ℝ) * (z * Real.sqrt (N : ℝ)) + (j : ℝ) := by
        nlinarith only [hL_hi, hj_nn]
      by_cases hx1 : x < t_lo - W
      · have hnot1 : ¬ (t_mid < x ∧ x ≤ t_hi) := by
          intro hc; linarith only [hc.1, hx1, ht_lo_eq, ht_mid_eq, hL_big, hW_nn]
        have hnot2 : ¬ (t_lo < x ∧ x ≤ t_mid) := by intro hc; linarith only [hc.1, hx1, hW_nn]
        have hm1 : (L : ℝ) - |x - (j : ℝ) * ((L + 1 : ℕ) : ℝ)| ≤ 0 := by
          rw [hL_add]
          have hneg : x - (j : ℝ) * ((L : ℝ) + 1) < 0 := by
            nlinarith only [hx1, ht_lo_eq, hL_lo, hL_big, hW_def, hj_nn]
          rw [abs_of_neg hneg]
          nlinarith only [hx1, ht_lo_eq, hL_lo, hL_hi, hW_def, hj_nn]
        have hm2 : ((L - 1 : ℕ) : ℝ) - |x - (j : ℝ) * (L : ℝ)| ≤ 0 := by
          rw [hL_sub]
          have hneg : x - (j : ℝ) * (L : ℝ) < 0 := by
            nlinarith only [hx1, ht_lo_eq, hL_lo, hL_big, hW_def, hj_nn]
          rw [abs_of_neg hneg]
          nlinarith only [hx1, ht_lo_eq, hL_lo, hL_hi, hW_def, hj_nn]
        rw [max_eq_left hm1, max_eq_left hm2, hite_f _ hnot1, hite_f _ hnot2]; ring
      · have hx1' : t_lo + W < x := hb1 (not_lt.mp hx1)
        by_cases hx2 : x < t_mid - W
        · have hnot1 : ¬ (t_mid < x ∧ x ≤ t_hi) := by intro hc; linarith only [hc.1, hx2, hW_nn]
          have hok2 : t_lo < x ∧ x ≤ t_mid := ⟨by linarith only [hx1', hW_nn], by linarith only [hx2, hW_nn]⟩
          have hneg1 : x - (j : ℝ) * ((L + 1 : ℕ) : ℝ) ≤ 0 := by
            rw [hL_add]; nlinarith only [hx2, ht_mid_eq, hL_ge_j, hW_def, hj_nn]
          have hneg2 : x - (j : ℝ) * (L : ℝ) ≤ 0 := by
            nlinarith only [hx2, ht_mid_eq, hL_ge_j, hW_def, hj_nn]
          have hpos1 : 0 ≤ (L : ℝ) - |x - (j : ℝ) * ((L + 1 : ℕ) : ℝ)| := by
            rw [abs_of_nonpos hneg1, hL_add]
            nlinarith only [hx1', ht_lo_eq, hL_lo, hL_hi, hL_le_j, hW_def, hj_nn]
          have hpos2 : 0 ≤ ((L - 1 : ℕ) : ℝ) - |x - (j : ℝ) * (L : ℝ)| := by
            rw [abs_of_nonpos hneg2, hL_sub]
            nlinarith only [hx1', ht_lo_eq, hL_lo, hL_hi, hL_le_j, hW_def, hj_nn]
          rw [max_eq_right hpos1, max_eq_right hpos2, abs_of_nonpos hneg1, abs_of_nonpos hneg2,
            hL_add, hL_sub, hj_sub, hite_f _ hnot1, hite_t _ hok2]; ring
        · have hx2' : t_mid + W < x := hb2 (not_lt.mp hx2)
          by_cases hx3 : x < t_hi - W
          · have hok1 : t_mid < x ∧ x ≤ t_hi := ⟨by linarith only [hx2', hW_nn], by linarith only [hx3, hW_nn]⟩
            have hnot2 : ¬ (t_lo < x ∧ x ≤ t_mid) := by intro hc; linarith only [hc.2, hx2', hW_nn]
            have hpos1a : 0 ≤ x - (j : ℝ) * ((L + 1 : ℕ) : ℝ) := by
              rw [hL_add]; nlinarith only [hx2', ht_mid_eq, hL_le_j, hW_def, hj_nn]
            have hpos2a : 0 ≤ x - (j : ℝ) * (L : ℝ) := by
              nlinarith only [hx2', ht_mid_eq, hL_le_j, hW_def, hj_nn]
            have hpos1 : 0 ≤ (L : ℝ) - |x - (j : ℝ) * ((L + 1 : ℕ) : ℝ)| := by
              rw [abs_of_nonneg hpos1a, hL_add]
              nlinarith only [hx3, ht_hi_eq, hL_lo, hL_ge_j, hW_def, hj_nn]
            have hpos2 : 0 ≤ ((L - 1 : ℕ) : ℝ) - |x - (j : ℝ) * (L : ℝ)| := by
              rw [abs_of_nonneg hpos2a, hL_sub]
              nlinarith only [hx3, ht_hi_eq, hL_lo, hL_ge_j, hW_def, hj_nn]
            rw [max_eq_right hpos1, max_eq_right hpos2, abs_of_nonneg hpos1a, abs_of_nonneg hpos2a,
              hL_add, hL_sub, hj_add, hite_t _ hok1, hite_f _ hnot2]; ring
          · have hx3' : t_hi + W < x := hb3 (not_lt.mp hx3)
            have hnot1 : ¬ (t_mid < x ∧ x ≤ t_hi) := by intro hc; linarith only [hc.2, hx3', hW_nn]
            have hnot2 : ¬ (t_lo < x ∧ x ≤ t_mid) := by
              intro hc; linarith only [hc.2, hx3', ht_mid_eq, ht_hi_eq, hL_big, hW_nn]
            have hm1 : (L : ℝ) - |x - (j : ℝ) * ((L + 1 : ℕ) : ℝ)| ≤ 0 := by
              rw [hL_add]
              have hpos : 0 ≤ x - (j : ℝ) * ((L : ℝ) + 1) := by
                nlinarith only [hx3', ht_hi_eq, hL_hi, hL_big, hW_def, hj_nn]
              rw [abs_of_nonneg hpos]
              nlinarith only [hx3', ht_hi_eq, hL_hi, hL_le_j, hW_def, hj_nn]
            have hm2 : ((L - 1 : ℕ) : ℝ) - |x - (j : ℝ) * (L : ℝ)| ≤ 0 := by
              rw [hL_sub]
              have hpos : 0 ≤ x - (j : ℝ) * (L : ℝ) := by
                nlinarith only [hx3', ht_hi_eq, hL_hi, hL_big, hW_def, hj_nn]
              rw [abs_of_nonneg hpos]
              nlinarith only [hx3', ht_hi_eq, hL_hi, hL_le_j, hW_def, hj_nn]
            rw [max_eq_left hm1, max_eq_left hm2, hite_f _ hnot1, hite_f _ hnot2]; ring
  have hm1 := abs_lt.mp (by have := hN₁ N hN1; rwa [Real.dist_eq] at this)
  have hb2 := abs_lt.mp (by have := hN₂ N hN2; rwa [Real.dist_eq, sub_zero] at this)
  have hb3 := abs_lt.mp (by have := hN₃ N hN3; rwa [Real.dist_eq, sub_zero] at this)
  have hb4 := abs_lt.mp (by have := hN₄ N hN4; rwa [Real.dist_eq, sub_zero] at this)
  have hsum_band : 2 * ((j : ℝ) + 2) *
      (ssrwProb N (fun w => (((j - 1 : ℕ) : ℝ) * z) * Real.sqrt (N : ℝ) - W ≤ (ssrwPos N w : ℝ) ∧
          (ssrwPos N w : ℝ) ≤ (((j - 1 : ℕ) : ℝ) * z) * Real.sqrt (N : ℝ) + W) +
       ssrwProb N (fun w => ((j : ℝ) * z) * Real.sqrt (N : ℝ) - W ≤ (ssrwPos N w : ℝ) ∧
          (ssrwPos N w : ℝ) ≤ ((j : ℝ) * z) * Real.sqrt (N : ℝ) + W) +
       ssrwProb N (fun w => (((j + 1 : ℕ) : ℝ) * z) * Real.sqrt (N : ℝ) - W ≤ (ssrwPos N w : ℝ) ∧
          (ssrwPos N w : ℝ) ≤ (((j + 1 : ℕ) : ℝ) * z) * Real.sqrt (N : ℝ) + W)) < ε / 2 := by
    have hlt3 : ssrwProb N (fun w => (((j - 1 : ℕ) : ℝ) * z) * Real.sqrt (N : ℝ) - W ≤ (ssrwPos N w : ℝ) ∧
          (ssrwPos N w : ℝ) ≤ (((j - 1 : ℕ) : ℝ) * z) * Real.sqrt (N : ℝ) + W) +
        ssrwProb N (fun w => ((j : ℝ) * z) * Real.sqrt (N : ℝ) - W ≤ (ssrwPos N w : ℝ) ∧
          (ssrwPos N w : ℝ) ≤ ((j : ℝ) * z) * Real.sqrt (N : ℝ) + W) +
        ssrwProb N (fun w => (((j + 1 : ℕ) : ℝ) * z) * Real.sqrt (N : ℝ) - W ≤ (ssrwPos N w : ℝ) ∧
          (ssrwPos N w : ℝ) ≤ (((j + 1 : ℕ) : ℝ) * z) * Real.sqrt (N : ℝ) + W) <
        3 * (ε / (12 * ((j : ℝ) + 2))) := by linarith only [hb2.2, hb3.2, hb4.2]
    have hmul := mul_lt_mul_of_pos_left hlt3 (show (0 : ℝ) < 2 * ((j : ℝ) + 2) by positivity)
    have hsimp : 2 * ((j : ℝ) + 2) * (3 * (ε / (12 * ((j : ℝ) + 2)))) = ε / 2 := by
      have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hj2]; ring
    linarith only [hmul, hsimp]
  have hdiff_lt := abs_lt.mp (lt_of_le_of_lt hdiff_bd hsum_band)
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hm1.1, hdiff_lt.1, hε], by linarith only [hm1.2, hdiff_lt.2, hε]⟩

/-- Uniform Hoeffding tail bound for the tent sum over `j ∈ [M + 1, N]` (completely independent of `N`). -/
private theorem ssrw_tent_tail_bd_rj {z ε : ℝ} (hz : 0 < z) (hε : 0 < ε) {M N : ℕ}
    (hM4 : 4 ≤ M) (hMz2 : 4 ≤ (M : ℝ) * z ^ 2) (hM_log : 2 * Real.log (64 / ε + 2) < (M : ℝ))
    (hMN : M ≤ N) (hN1 : 1 ≤ N) :
    |2 * ∑ j ∈ Finset.Icc (M + 1) N, (-1 : ℝ) ^ j *
      (ssrwExp N (fun w => max (0 : ℝ) ((⌈z * Real.sqrt (N : ℝ)⌉₊ : ℝ) -
          |(ssrwPos N w : ℝ) - (j : ℝ) * ((⌈z * Real.sqrt (N : ℝ)⌉₊ + 1 : ℕ) : ℝ)|)) -
       ssrwExp N (fun w => max (0 : ℝ) (((⌈z * Real.sqrt (N : ℝ)⌉₊ - 1 : ℕ) : ℝ) -
          |(ssrwPos N w : ℝ) - (j : ℝ) * (⌈z * Real.sqrt (N : ℝ)⌉₊ : ℝ)|)))| < ε / 4 := by
  set L : ℕ := ⌈z * Real.sqrt (N : ℝ)⌉₊
  have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (mul_pos hz hrt_pos)))
  have hterm : ∀ j ∈ Finset.Icc (M + 1) N,
      |(-1 : ℝ) ^ j *
        (ssrwExp N (fun w => max (0 : ℝ) ((L : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * ((L + 1 : ℕ) : ℝ)|)) -
         ssrwExp N (fun w => max (0 : ℝ) (((L - 1 : ℕ) : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)|)))| ≤
        2 * ((1 / 2 : ℝ) ^ j) := by
    intro j hj
    have hjM : M + 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← ssrwExp_sub_rj]
    -- Pointwise: `|f₁ - f₂| ≤ (j + 1) * 1_{W_N ≥ (j - 1) L}`!
    classical
    have hpt : ∀ w : Fin N → Bool,
        |max (0 : ℝ) ((L : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * ((L + 1 : ℕ) : ℝ)|) -
         max (0 : ℝ) (((L - 1 : ℕ) : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)|)| ≤
          ((j : ℝ) + 1) * (if ((j - 1 : ℕ) : ℝ) * (L : ℝ) ≤ (ssrwPos N w : ℝ) then (1 : ℝ) else 0) := by
      intro w
      have hL_add : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; rfl
      have hL_sub : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL1]; simp
      have hj_sub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ j)]; simp
      by_cases hge : ((j - 1 : ℕ) : ℝ) * (L : ℝ) ≤ (ssrwPos N w : ℝ)
      · simp only [hge, ↓reduceIte, mul_one]
        have h1 : ∀ u v : ℝ, |max (0 : ℝ) u - max (0 : ℝ) v| ≤ |u - v| := fun u v => by
          rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
          · rw [max_eq_right hu, max_eq_right hv]
          · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu, abs_of_nonneg (by linarith)]; linarith
          · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv, abs_of_nonpos (by linarith)]; linarith
          · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
        refine le_trans (h1 _ _) ?_
        rw [hL_add, hL_sub]
        have hrew : ((L : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * ((L : ℝ) + 1)|) -
            ((L : ℝ) - 1 - |(ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)|) =
            1 + (|(ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)| - |(ssrwPos N w : ℝ) - (j : ℝ) * ((L : ℝ) + 1)|) := by ring
        rw [hrew]
        have htri := abs_add_le (1 : ℝ) (|(ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)| - |(ssrwPos N w : ℝ) - (j : ℝ) * ((L : ℝ) + 1)|)
        have hsub := abs_abs_sub_abs_le_abs_sub ((ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)) ((ssrwPos N w : ℝ) - (j : ℝ) * ((L : ℝ) + 1))
        have heq : ((ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)) - ((ssrwPos N w : ℝ) - (j : ℝ) * ((L : ℝ) + 1)) = (j : ℝ) := by ring
        have hj_abs : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
        rw [heq, hj_abs] at hsub
        rw [abs_one] at htri; linarith only [htri, hsub]
      · simp only [hge, ↓reduceIte, mul_zero]
        have hlt : (ssrwPos N w : ℝ) < ((j - 1 : ℕ) : ℝ) * (L : ℝ) := not_le.mp hge
        have hm1 : (L : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * ((L + 1 : ℕ) : ℝ)| ≤ 0 := by
          rw [hL_add]
          have hneg : (ssrwPos N w : ℝ) - (j : ℝ) * ((L : ℝ) + 1) ≤ 0 := by
            rw [hj_sub] at hlt; nlinarith only [hlt, Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) j]
          rw [abs_of_nonpos hneg]; rw [hj_sub] at hlt; nlinarith only [hlt, Nat.cast_nonneg (α := ℝ) j]
        have hm2 : ((L - 1 : ℕ) : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)| ≤ 0 := by
          rw [hL_sub]
          have hneg : (ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ) ≤ 0 := by
            rw [hj_sub] at hlt; nlinarith only [hlt, Nat.cast_nonneg (α := ℝ) L]
          rw [abs_of_nonpos hneg]; rw [hj_sub] at hlt; linarith only [hlt]
        rw [max_eq_left hm1, max_eq_left hm2, sub_self, abs_zero]
    have hexp_le : |ssrwExp N (fun w => max (0 : ℝ) ((L : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * ((L + 1 : ℕ) : ℝ)|) -
          max (0 : ℝ) (((L - 1 : ℕ) : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)|))| ≤
        ((j : ℝ) + 1) * ssrwProb N (fun w => ((j - 1 : ℕ) : ℝ) * z * Real.sqrt (N : ℝ) ≤ (ssrwPos N w : ℝ)) := by
      refine le_trans (abs_ssrwExp_le_rj N _) (le_trans (ssrwExp_mono_rj N hpt) ?_)
      rw [ssrwExp_const_mul_rj, ssrwExp_indicator]
      refine mul_le_mul_of_nonneg_left (ssrwProb_mono N fun w hw => ?_) (by positivity)
      rw [mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left (Nat.le_ceil (z * Real.sqrt (N : ℝ))) (Nat.cast_nonneg (j - 1))) hw
    have hhoeff := ssrw_hoeffding_one_sided hN1 (lam := ((j - 1 : ℕ) : ℝ) * z * Real.sqrt (N : ℝ)) (by positivity)
    have hexp_eq : -((((j - 1 : ℕ) : ℝ) * z * Real.sqrt (N : ℝ)) ^ 2 / (2 * (N : ℝ))) =
        -((((j - 1 : ℕ) : ℝ) * z) ^ 2) / 2 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      rw [mul_pow, Real.sq_sqrt (le_of_lt hNpos)]; field_simp [ne_of_gt hNpos]
    rw [hexp_eq] at hhoeff
    -- Bound `(j + 1) * exp(-((j - 1) z)^2 / 2) ≤ 2 * (1 / 2)^j` (using `(j - 1) z^2 ≥ 4 ⇒ ((j - 1) z)^2 / 2 ≥ 2 (j - 1) ≥ j + (j - 2)`)!
    have hfinal_exp : ((j : ℝ) + 1) * Real.exp (-((((j - 1 : ℕ) : ℝ) * z) ^ 2) / 2) ≤ 2 * (1 / 2 : ℝ) ^ j := by
      have hjm1_ge : (M : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have hj_sub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ j)]; simp
      have hj_ge4 : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 4 ≤ j by omega)
      have harg2 : (j : ℝ) + ((j : ℝ) - 2) ≤ ((((j - 1 : ℕ) : ℝ) * z) ^ 2) / 2 := by
        have h1 : 4 ≤ ((j - 1 : ℕ) : ℝ) * z ^ 2 := by nlinarith only [hjm1_ge, hMz2, sq_pos_of_pos hz]
        have h2 : 4 * ((j - 1 : ℕ) : ℝ) ≤ (((j - 1 : ℕ) : ℝ) * z) ^ 2 := by
          have : (((j - 1 : ℕ) : ℝ) * z) ^ 2 = ((j - 1 : ℕ) : ℝ) * (((j - 1 : ℕ) : ℝ) * z ^ 2) := by ring
          rw [this]; nlinarith only [h1, Nat.cast_nonneg (α := ℝ) (j - 1)]
        rw [hj_sub] at h2 ⊢; linarith only [h2]
      have hexp_split : Real.exp (-((((j - 1 : ℕ) : ℝ) * z) ^ 2) / 2) ≤
          Real.exp (-((j : ℝ) - 2)) * Real.exp (-(j : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [harg2])
      have hjp1_le : ((j : ℝ) + 1) * Real.exp (-((j : ℝ) - 2)) ≤ 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have hlin := Real.add_one_le_exp ((j : ℝ) - 2)
        have hquad : ((j : ℝ) - 2) + 1 ≤ Real.exp ((j : ℝ) - 2) := hlin
        linarith only [hquad, hj_ge4]
      have hej_le : Real.exp (-(j : ℝ)) ≤ (1 / 2 : ℝ) ^ j := by
        have hlog2_le : Real.log 2 ≤ 1 := by
          have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
          have := Real.log_lt_log (by norm_num) h2lt; rw [Real.log_exp] at this; linarith
        calc Real.exp (-(j : ℝ)) ≤ Real.exp (-(j : ℝ) * Real.log 2) :=
              Real.exp_le_exp.mpr (by nlinarith only [hlog2_le, Nat.cast_nonneg (α := ℝ) j])
          _ = (1 / 2 : ℝ) ^ j := by
              rw [show -(j : ℝ) * Real.log 2 = (j : ℝ) * Real.log (1 / 2) by rw [one_div, Real.log_inv]; ring,
                Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have h1 := mul_le_mul_of_nonneg_left hexp_split (show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity)
      rw [← mul_assoc] at h1
      exact le_trans h1 (mul_le_mul hjp1_le hej_le (Real.exp_pos _).le (by norm_num))
    exact le_trans hexp_le (le_trans (mul_le_mul_of_nonneg_left hhoeff (by positivity)) hfinal_exp)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum_abs := Finset.abs_sum_le_sum_abs
    (fun j : ℕ => (-1 : ℝ) ^ j *
      (ssrwExp N (fun w => max (0 : ℝ) ((L : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * ((L + 1 : ℕ) : ℝ)|)) -
       ssrwExp N (fun w => max (0 : ℝ) (((L - 1 : ℕ) : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)|))))
    (Finset.Icc (M + 1) N)
  have hgeom : ∑ j ∈ Finset.Icc (M + 1) N, (2 : ℝ) * ((1 / 2 : ℝ) ^ j) ≤ 2 * (1 / 2 : ℝ) ^ M := by
    have hshift : ∑ j ∈ Finset.Icc (M + 1) N, (2 : ℝ) * ((1 / 2 : ℝ) ^ j) =
        2 * ((1 / 2 : ℝ) ^ (M + 1) * ∑ k ∈ Finset.range (N - M), (1 / 2 : ℝ) ^ k) := by
      rw [← Finset.mul_sum]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - (M + 1)) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
      · intro j₁ h1 j₂ h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨M + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hj
        rw [← pow_add]; congr 1; omega
    have hg : ∑ k ∈ Finset.range (N - M), (1 / 2 : ℝ) ^ k ≤ 2 := by
      have hgs := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) (N - M)
      have hrew : ((1 / 2 : ℝ) ^ (N - M) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (N - M)) := by ring
      rw [hgs, hrew]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (N - M) := by positivity
      linarith only [hnn]
    rw [hshift, pow_succ]
    have hmul := mul_le_mul_of_nonneg_left hg (pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) M)
    linarith only [hmul]
  have hpow_lt : 4 * (1 / 2 : ℝ) ^ M < ε / 4 := by
    have h2M : Real.exp (Real.log (64 / ε + 2)) < (2 : ℝ) ^ M := by
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
        have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have h2 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith only [this]
        have h3 : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith only [h1, h2, Real.exp_pos (1 / 2 : ℝ)]
        have := Real.log_lt_log (Real.exp_pos _) h3; rwa [Real.log_exp] at this
      have harg : Real.log (64 / ε + 2) < (M : ℝ) * Real.log 2 := by
        nlinarith only [hM_log, hlog2_gt, Nat.cast_nonneg (α := ℝ) M]
      calc Real.exp (Real.log (64 / ε + 2)) < Real.exp ((M : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr harg
        _ = (2 : ℝ) ^ M := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [Real.exp_log (by positivity)] at h2M
    rw [one_div, inv_pow, mul_inv_lt_iff₀ (by positivity)]
    have h64 : 64 / ε = 4 * (16 / ε) := by ring
    have h16 : 16 / ε < (2 : ℝ) ^ M := by linarith only [h2M, h64, div_pos (by norm_num : (0 : ℝ) < 16) hε]
    have hmul := (div_lt_iff₀ hε).mp h16
    linarith only [hmul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans hsum_abs (le_trans (Finset.sum_le_sum hterm) hgeom)) (by norm_num)) (by linarith only [hpow_lt])

/-- Helper: `j = 0` tent difference `D_0(N, ⌈z √N⌉₊) = P(|W_N| < z √N) → 2 Φ(z) - 1`. -/
private theorem ssrw_tent_zero_tendsto_rj {z : ℝ} (hz : 0 < z) :
    Filter.Tendsto
      (fun N : ℕ =>
        ssrwExp N (fun w => max (0 : ℝ) ((⌈z * Real.sqrt (N : ℝ)⌉₊ : ℝ) - |(ssrwPos N w : ℝ) - 0 * ((⌈z * Real.sqrt (N : ℝ)⌉₊ + 1 : ℕ) : ℝ)|)) -
        ssrwExp N (fun w => max (0 : ℝ) (((⌈z * Real.sqrt (N : ℝ)⌉₊ - 1 : ℕ) : ℝ) - |(ssrwPos N w : ℝ) - 0 * (⌈z * Real.sqrt (N : ℝ)⌉₊ : ℝ)|)))
      Filter.atTop (nhds (2 * gaussianCDF z - 1)) := by
  have hbe_lim : Filter.Tendsto
      (fun N : ℕ => ssrwProb N (fun w => -(z * Real.sqrt (N : ℝ)) < (ssrwPos N w : ℝ) ∧ (ssrwPos N w : ℝ) < z * Real.sqrt (N : ℝ)))
      Filter.atTop (nhds (2 * gaussianCDF z - 1)) := by
    have h1 : Filter.Tendsto (fun N : ℕ => ssrwProb N (fun w => (ssrwPos N w : ℝ) < z * Real.sqrt (N : ℝ)))
        Filter.atTop (nhds (gaussianCDF z)) := by
      rw [Metric.tendsto_atTop]; intro δ hδ
      set N₀ : ℕ := max 4 (⌈(650 / δ) ^ 2⌉₊ + 4)
      refine ⟨N₀, fun N hN => ?_⟩
      have hN1 : 1 ≤ N := by dsimp only [N₀] at hN; omega
      have hrt_gt : 650 / δ < Real.sqrt (N : ℝ) := by
        have h1 : (650 / δ) ^ 2 < (N : ℝ) := by
          have : (⌈(650 / δ) ^ 2⌉₊ : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by dsimp only [N₀] at hN; omega)
          exact lt_of_le_of_lt (Nat.le_ceil _) this
        have := Real.sqrt_lt_sqrt (by positivity) h1; rwa [Real.sqrt_sq (by positivity)] at this
      have hrt_pos : 0 < Real.sqrt (N : ℝ) := lt_of_le_of_lt (by positivity) hrt_gt
      rw [Real.dist_eq]; refine lt_of_le_of_lt (ssrw_berry_esseen_lt hN1 z) ?_
      rw [div_lt_iff₀ hrt_pos]; have := (div_lt_iff₀ hδ).mp hrt_gt; linarith
    have h2 : Filter.Tendsto (fun N : ℕ => ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ -(z * Real.sqrt (N : ℝ))))
        Filter.atTop (nhds (gaussianCDF (-z))) := by
      rw [Metric.tendsto_atTop]; intro δ hδ
      set N₀ : ℕ := max 4 (⌈(650 / δ) ^ 2⌉₊ + 4)
      refine ⟨N₀, fun N hN => ?_⟩
      have hN1 : 1 ≤ N := by dsimp only [N₀] at hN; omega
      have hrt_gt : 650 / δ < Real.sqrt (N : ℝ) := by
        have h1 : (650 / δ) ^ 2 < (N : ℝ) := by
          have : (⌈(650 / δ) ^ 2⌉₊ : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by dsimp only [N₀] at hN; omega)
          exact lt_of_le_of_lt (Nat.le_ceil _) this
        have := Real.sqrt_lt_sqrt (by positivity) h1; rwa [Real.sqrt_sq (by positivity)] at this
      have hrt_pos : 0 < Real.sqrt (N : ℝ) := lt_of_le_of_lt (by positivity) hrt_gt
      have hbe := ssrw_berry_esseen hN1 (-z)
      rw [neg_mul] at hbe
      rw [Real.dist_eq]; refine lt_of_le_of_lt hbe ?_
      rw [div_lt_iff₀ hrt_pos]; have := (div_lt_iff₀ hδ).mp hrt_gt; linarith
    have hsub := h1.sub h2
    rw [gaussianCDF_neg, show gaussianCDF z - (1 - gaussianCDF z) = 2 * gaussianCDF z - 1 by ring] at hsub
    refine hsub.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
    classical
    have hpos_zN : 0 < z * Real.sqrt (N : ℝ) := mul_pos hz (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    simp_rw [ssrwProb_sum_indicator_rj, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun w _ => ?_
    by_cases ha : (ssrwPos N w : ℝ) < z * Real.sqrt (N : ℝ) <;>
      by_cases hb : (ssrwPos N w : ℝ) ≤ -(z * Real.sqrt (N : ℝ))
    · have hnot : ¬ -(z * Real.sqrt (N : ℝ)) < (ssrwPos N w : ℝ) := not_lt.mpr hb
      simp only [ha, hb, hnot, false_and, ↓reduceIte, sub_self]
    · have hgt : -(z * Real.sqrt (N : ℝ)) < (ssrwPos N w : ℝ) := not_le.mp hb
      simp only [ha, hb, hgt, and_self, ↓reduceIte, sub_zero]
    · exfalso; linarith only [not_lt.mp ha, hb, hpos_zN]
    · have hgt : -(z * Real.sqrt (N : ℝ)) < (ssrwPos N w : ℝ) := not_le.mp hb
      simp only [ha, hb, hgt, and_false, ↓reduceIte, sub_self]
  refine hbe_lim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  classical
  dsimp only
  have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  set L : ℕ := ⌈z * Real.sqrt (N : ℝ)⌉₊
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (mul_pos hz hrt_pos)))
  rw [← ssrwExp_sub_rj, ← ssrwExp_indicator]
  refine ssrwExp_congr_rj N fun w => ?_
  simp only [zero_mul, sub_zero]
  have hL_sub : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL1]; simp
  have hiff : (-(z * Real.sqrt (N : ℝ)) < (ssrwPos N w : ℝ) ∧ (ssrwPos N w : ℝ) < z * Real.sqrt (N : ℝ)) ↔
      |(ssrwPos N w : ℝ)| ≤ (L : ℝ) - 1 := by
    have habs : (-(z * Real.sqrt (N : ℝ)) < (ssrwPos N w : ℝ) ∧ (ssrwPos N w : ℝ) < z * Real.sqrt (N : ℝ)) ↔
        |(ssrwPos N w : ℝ)| < z * Real.sqrt (N : ℝ) := abs_lt.symm
    rw [habs]
    have hnat_cast : |(ssrwPos N w : ℝ)| = (Int.natAbs (ssrwPos N w) : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    rw [hnat_cast]
    have hlt_iff : (Int.natAbs (ssrwPos N w) : ℝ) < z * Real.sqrt (N : ℝ) ↔ Int.natAbs (ssrwPos N w) < L :=
      Nat.lt_ceil.symm
    rw [hlt_iff]
    constructor
    · intro hlt; have : Int.natAbs (ssrwPos N w) ≤ L - 1 := by omega
      have hR : (Int.natAbs (ssrwPos N w) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
      rwa [hL_sub] at hR
    · intro hle; rw [← hL_sub] at hle
      have : Int.natAbs (ssrwPos N w) ≤ L - 1 := Nat.cast_le.mp hle
      omega
  have hite_t : ∀ (P : Prop) (d : Decidable P), P → (@ite ℝ P d 1 0) = 1 := fun P _ h => by simp [h]
  have hite_f : ∀ (P : Prop) (d : Decidable P), ¬ P → (@ite ℝ P d 1 0) = 0 := fun P _ h => by simp [h]
  by_cases hcond : -(z * Real.sqrt (N : ℝ)) < (ssrwPos N w : ℝ) ∧ (ssrwPos N w : ℝ) < z * Real.sqrt (N : ℝ)
  · have hle : |(ssrwPos N w : ℝ)| ≤ (L : ℝ) - 1 := hiff.mp hcond
    rw [hite_t _ _ hcond, hL_sub, max_eq_right (by linarith only [hle]), max_eq_right (by linarith only [hle])]; ring
  · have hgt : (L : ℝ) - 1 < |(ssrwPos N w : ℝ)| := not_le.mp (fun h => hcond (hiff.mpr h))
    have hge_L : (L : ℝ) ≤ |(ssrwPos N w : ℝ)| := by
      have hnat_cast : |(ssrwPos N w : ℝ)| = (Int.natAbs (ssrwPos N w) : ℝ) := by
        rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
      rw [hnat_cast] at hgt ⊢
      rw [← hL_sub] at hgt
      have : L - 1 < Int.natAbs (ssrwPos N w) := Nat.cast_lt.mp hgt
      exact Nat.cast_le.mpr (by omega)
    rw [hite_f _ _ hcond, hL_sub, max_eq_left (by linarith only [hge_L]), max_eq_left (by linarith only [hgt]), sub_self]

/-- Helper: symmetric folding of a signed sum over `[-N, N]` for an even function `D (-j) = D j`. -/
private theorem fold_even_signed_sum_rj (N : ℕ) (D : ℤ → ℝ) (hD_symm : ∀ j : ℤ, D (-j) = D j) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℝ) ^ (Int.natAbs j) * D j =
      D 0 + 2 * ∑ j ∈ Finset.Icc 1 N, (-1 : ℝ) ^ j * D (j : ℤ) := by
  have hpart : Finset.Icc (-(N : ℤ)) (N : ℤ) =
      insert 0 ((Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)) ∪ (Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ))) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_trichotomy j 0 with hlt | rfl | hgt
      · right; right; exact ⟨Int.natAbs j, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left; exact ⟨Int.natAbs j, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hnot0 : (0 : ℤ) ∉ (Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)) ∪
      (Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ)) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]; push Not
    exact ⟨fun k hk => by omega, fun k hk => by omega⟩
  have hdisj : Disjoint ((Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)))
      ((Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_image, Finset.mem_Icc] at h1 h2
    rcases h1 with ⟨k1, hk1, rfl⟩; rcases h2 with ⟨k2, hk2, heq⟩; omega
  have himg1 : ∑ j ∈ (Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)), (-1 : ℝ) ^ (Int.natAbs j) * D j =
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k * D (k : ℤ) := by
    rw [Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj h)]
    refine Finset.sum_congr rfl fun k _ => by simp
  have himg2 : ∑ j ∈ (Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ)), (-1 : ℝ) ^ (Int.natAbs j) * D j =
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k * D (k : ℤ) := by
    rw [Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj (neg_inj.mp h))]
    refine Finset.sum_congr rfl fun k _ => by simp [hD_symm]
  rw [hpart, Finset.sum_insert hnot0, Finset.sum_union hdisj, himg1, himg2]
  simp only [Int.natAbs_zero, pow_zero, one_mul]
  ring

/-- Helper: `|bmRangeCDF z - T(2*m₀ + 1)| < ε / 4` for sufficiently large `m₀`. -/
private theorem bmRangeCDF_approx_tent_rj {z ε : ℝ} (hz : 0 < z) (hε : 0 < ε) {m₀ : ℕ}
    (hm₀_base : bmRangeBase z ≤ m₀) (hm₀_z2 : 4 / z ^ 2 ≤ (m₀ : ℝ))
    (hm₀_rt : Real.sqrt (8 * Real.log (256 / ε + 2)) / z < (m₀ : ℝ)) :
    |bmRangeCDF z - ((2 * gaussianCDF z - 1) +
      2 * ∑ j ∈ Finset.Icc 1 (2 * m₀ + 1), (-1 : ℝ) ^ j *
        (((j + 1 : ℕ) : ℝ) * (gaussianCDF (((j + 1 : ℕ) : ℝ) * z) - gaussianCDF ((j : ℝ) * z)) -
         ((j - 1 : ℕ) : ℝ) * (gaussianCDF ((j : ℝ) * z) - gaussianCDF (((j - 1 : ℕ) : ℝ) * z))))| < ε / 4 := by
  set M : ℕ := 2 * m₀ + 1
  have hQ_small : ∀ k : ℕ, 2 * m₀ ≤ k → (k : ℝ) * (1 - gaussianCDF ((k : ℝ) * z)) < ε / 64 := by
    intro k hk
    have hk_ge_m : (m₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
    have hkz_ge2 : 2 ≤ (k : ℝ) * z := by
      have h1 : 1 / z ≤ (bmRangeBase z : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Nat.le_add_right _ 1))
      have h2 := (div_le_iff₀ hz).mp h1
      have h3 : (2 : ℝ) * (bmRangeBase z : ℝ) ≤ (k : ℝ) := by
        have : 2 * bmRangeBase z ≤ k := by omega
        exact_mod_cast this
      nlinarith only [h2, h3, hz]
    have hkz_rt : Real.sqrt (8 * Real.log (256 / ε + 2)) < (k : ℝ) * z := by
      have h2 := (div_lt_iff₀ hz).mp hm₀_rt
      nlinarith only [h2, hk_ge_m, hz]
    have hkz_sq : 8 * Real.log (256 / ε + 2) < ((k : ℝ) * z) ^ 2 := by
      have hnn : 0 ≤ 8 * Real.log (256 / ε + 2) := by
        have : 1 ≤ 256 / ε + 2 := by linarith [div_pos (by norm_num : (0 : ℝ) < 256) hε]
        linarith [Real.log_nonneg this]
      have h2 := mul_lt_mul'' hkz_rt hkz_rt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hnn, ← sq] at h2; exact h2
    have hkz2_ge : 4 * (k : ℝ) ≤ ((k : ℝ) * z) ^ 2 := by
      have hb := (div_le_iff₀ (sq_pos_of_pos hz)).mp hm₀_z2
      have h1 : 4 ≤ (k : ℝ) * z ^ 2 := by nlinarith only [hk_ge_m, hb, sq_pos_of_pos hz]
      have : ((k : ℝ) * z) ^ 2 = (k : ℝ) * ((k : ℝ) * z ^ 2) := by ring
      rw [this]; nlinarith only [h1, Nat.cast_nonneg (α := ℝ) k]
    have htail := one_sub_gaussianCDF_le (show 1 ≤ (k : ℝ) * z by linarith only [hkz_ge2])
    have hexp_split : Real.exp (-(((k : ℝ) * z) ^ 2 / 2)) ≤
        Real.exp (-(k : ℝ)) * Real.exp (-Real.log (256 / ε + 2)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hkz_sq, hkz2_ge])
    have hk_exp : (k : ℝ) * Real.exp (-(k : ℝ)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith only [Real.add_one_le_exp (k : ℝ)]
    have h1 := mul_le_mul_of_nonneg_left (le_trans htail hexp_split) (Nat.cast_nonneg (α := ℝ) k)
    rw [← mul_assoc] at h1
    have h2 : (k : ℝ) * (1 - gaussianCDF ((k : ℝ) * z)) ≤ Real.exp (-Real.log (256 / ε + 2)) := by
      have := mul_le_mul_of_nonneg_right hk_exp (Real.exp_pos (-Real.log (256 / ε + 2))).le
      linarith only [h1, this]
    rw [Real.exp_neg, Real.exp_log (by positivity)] at h2
    refine lt_of_le_of_lt h2 ?_
    rw [inv_lt_comm₀ (by positivity) (by positivity)]
    have hinv : (ε / 64)⁻¹ = 64 / ε := by field_simp [ne_of_gt hε]
    have h256 : 256 / ε = 4 * (64 / ε) := by ring
    rw [hinv]; linarith only [h256, div_pos (by norm_num : (0 : ℝ) < 64) hε]
  have hid := feller_tent_limit_identity_rj z M (by omega)
  have hs := bmRangeCDF_sandwich hz hm₀_base
  have hstep := bmRangeCDFTrunc_step_rj z (2 * m₀)
  have hp_odd : (-1 : ℝ) ^ (2 * m₀ + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hp_odd] at hstep
  have hM_sub : M - 1 = 2 * m₀ := by dsimp only [M]; omega
  rw [hM_sub] at hid
  have hq1 := hQ_small (2 * m₀ + 1) (by omega)
  have hq2 := hQ_small (2 * m₀ + 2) (by omega)
  have hq1_nn : 0 ≤ fellerRangeTerm z (2 * m₀ + 1) := le_of_lt ((fellerRangeTerm_strictAnti hz).1 _ (by omega))
  have hq2_nn : 0 ≤ ((M + 1 : ℕ) : ℝ) * (1 - gaussianCDF (((M + 1 : ℕ) : ℝ) * z)) :=
    le_of_lt ((fellerRangeTerm_strictAnti hz).1 (M + 1) (by omega))
  have hM_eq1 : (M : ℝ) * (1 - gaussianCDF ((M : ℝ) * z)) < ε / 64 := by dsimp only [M]; exact hq1
  have hM_eq2 : ((M + 1 : ℕ) : ℝ) * (1 - gaussianCDF (((M + 1 : ℕ) : ℝ) * z)) < ε / 64 := by
    dsimp only [M]; exact hq2
  have hpM : (-1 : ℝ) ^ M = -1 := by dsimp only [M]; exact hp_odd
  rw [hpM] at hid
  unfold fellerRangeTerm at hstep hq1_nn
  change |bmRangeCDF z - ((2 * gaussianCDF z - 1) +
      2 * ∑ j ∈ Finset.Icc 1 M, (-1 : ℝ) ^ j *
        (((j + 1 : ℕ) : ℝ) * (gaussianCDF (((j + 1 : ℕ) : ℝ) * z) - gaussianCDF ((j : ℝ) * z)) -
         ((j - 1 : ℕ) : ℝ) * (gaussianCDF ((j : ℝ) * z) - gaussianCDF (((j - 1 : ℕ) : ℝ) * z))))| < ε / 4
  rw [hid]
  exact abs_lt.mpr ⟨by linarith only [hs.1, hs.2, hstep, hq1, hM_eq1, hM_eq2, hq1_nn, hq2_nn, hε],
    by linarith only [hs.1, hs.2, hstep, hq1, hM_eq1, hM_eq2, hq1_nn, hq2_nn, hε]⟩

/-- **Theorem 2.5 (`ssrw_range_lt_tendsto`) — Exact SSRW Strict Range Convergence to `bmRangeCDF z`**:
For every `z > 0`,
`lim_{N → ∞} P(∀ i j ≤ N, W_i - W_j < z √N) = bmRangeCDF z`. -/
theorem ssrw_range_lt_tendsto {z : ℝ} (hz : 0 < z) :
    Filter.Tendsto
      (fun N : ℕ => ssrwProb N (fun w => ∀ i ≤ N, ∀ j ≤ N, (ssrwPos i w : ℝ) - (ssrwPos j w : ℝ) < z * Real.sqrt (N : ℝ)))
      Filter.atTop (nhds (bmRangeCDF z)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set m₀ : ℕ := max (bmRangeBase z + 2)
    (max (⌈4 / z ^ 2⌉₊ + 4)
         (max (⌈2 * Real.log (64 / ε + 2)⌉₊ + 4)
              (⌈Real.sqrt (8 * Real.log (256 / ε + 2)) / z⌉₊ + 4)))
  set M : ℕ := 2 * m₀ + 1
  have hm₀_base : bmRangeBase z ≤ m₀ := le_trans (Nat.le_add_right _ 2) (le_max_left _ _)
  have hm₀_z2 : 4 / z ^ 2 ≤ (m₀ : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_add_right _ 4) (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hm₀_rt : Real.sqrt (8 * Real.log (256 / ε + 2)) / z < (m₀ : ℝ) := by
    have : (⌈Real.sqrt (8 * Real.log (256 / ε + 2)) / z⌉₊ : ℝ) < (m₀ : ℝ) :=
      Nat.cast_lt.mpr (lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    exact lt_of_le_of_lt (Nat.le_ceil _) this
  have hM4 : 4 ≤ M := by dsimp only [M, m₀]; omega
  have hMz2 : 4 ≤ (M : ℝ) * z ^ 2 := by
    have h2 := (div_le_iff₀ (sq_pos_of_pos hz)).mp hm₀_z2
    have h3 : (m₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by dsimp only [M]; omega)
    nlinarith only [h2, h3, sq_pos_of_pos hz]
  have hM_log : 2 * Real.log (64 / ε + 2) < (M : ℝ) := by
    have h1 : 2 * Real.log (64 / ε + 2) < (m₀ : ℝ) := by
      have : (⌈2 * Real.log (64 / ε + 2)⌉₊ : ℝ) < (m₀ : ℝ) :=
        Nat.cast_lt.mpr (lt_of_lt_of_le (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      exact lt_of_le_of_lt (Nat.le_ceil _) this
    have h3 : (m₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by dsimp only [M]; omega)
    linarith only [h1, h3]
  set T_M : ℝ := (2 * gaussianCDF z - 1) +
    2 * ∑ j ∈ Finset.Icc 1 M, (-1 : ℝ) ^ j *
      (((j + 1 : ℕ) : ℝ) * (gaussianCDF (((j + 1 : ℕ) : ℝ) * z) - gaussianCDF ((j : ℝ) * z)) -
       ((j - 1 : ℕ) : ℝ) * (gaussianCDF ((j : ℝ) * z) - gaussianCDF (((j - 1 : ℕ) : ℝ) * z)))
  have hTM_close : |bmRangeCDF z - T_M| < ε / 4 := bmRangeCDF_approx_tent_rj hz hε hm₀_base hm₀_z2 hm₀_rt
  have hfin_lim : Filter.Tendsto
      (fun N : ℕ =>
        (ssrwExp N (fun w => max (0 : ℝ) ((⌈z * Real.sqrt (N : ℝ)⌉₊ : ℝ) - |(ssrwPos N w : ℝ) - 0 * ((⌈z * Real.sqrt (N : ℝ)⌉₊ + 1 : ℕ) : ℝ)|)) -
         ssrwExp N (fun w => max (0 : ℝ) (((⌈z * Real.sqrt (N : ℝ)⌉₊ - 1 : ℕ) : ℝ) - |(ssrwPos N w : ℝ) - 0 * (⌈z * Real.sqrt (N : ℝ)⌉₊ : ℝ)|))) +
        2 * ∑ j ∈ Finset.Icc 1 M, (-1 : ℝ) ^ j *
          (ssrwExp N (fun w => max (0 : ℝ) ((⌈z * Real.sqrt (N : ℝ)⌉₊ : ℝ) -
              |(ssrwPos N w : ℝ) - (j : ℝ) * ((⌈z * Real.sqrt (N : ℝ)⌉₊ + 1 : ℕ) : ℝ)|)) -
           ssrwExp N (fun w => max (0 : ℝ) (((⌈z * Real.sqrt (N : ℝ)⌉₊ - 1 : ℕ) : ℝ) -
              |(ssrwPos N w : ℝ) - (j : ℝ) * (⌈z * Real.sqrt (N : ℝ)⌉₊ : ℝ)|))))
      Filter.atTop (nhds T_M) := by
    refine (ssrw_tent_zero_tendsto_rj hz).add (tendsto_const_nhds.mul (tendsto_finset_sum_rj _ _ _ fun j hj => ?_))
    exact tendsto_const_nhds.mul (ssrw_tent_term_tendsto_rj hz j (Finset.mem_Icc.mp hj).1)
  obtain ⟨N_fin, hN_fin⟩ := (Metric.tendsto_atTop.mp hfin_lim) (ε / 4) (by positivity)
  refine ⟨max N_fin (M + 4), fun N hN => ?_⟩
  have hN_fin' : N_fin ≤ N := le_trans (le_max_left _ _) hN
  have hMN : M ≤ N := le_trans (by omega : M ≤ M + 4) (le_trans (le_max_right _ _) hN)
  have hN1 : 1 ≤ N := by omega
  have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  set L : ℕ := ⌈z * Real.sqrt (N : ℝ)⌉₊
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (mul_pos hz hrt_pos)))
  have hrange_eq :
      ssrwProb N (fun w => ∀ i ≤ N, ∀ j ≤ N, (ssrwPos i w : ℝ) - (ssrwPos j w : ℝ) < z * Real.sqrt (N : ℝ)) =
        ssrwProb N (fun w => ∀ i ≤ N, ∀ j ≤ N, ssrwPos i w - ssrwPos j w < (L : ℤ)) := by
    apply ssrwProb_congr; intro w; refine forall₂_congr fun i _ => forall₂_congr fun j _ => ?_
    have hcast : (ssrwPos i w : ℝ) - (ssrwPos j w : ℝ) = ((ssrwPos i w - ssrwPos j w : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast]; constructor
    · intro hlt; by_contra hge; push Not at hge
      have h1 : (L : ℝ) ≤ ((ssrwPos i w - ssrwPos j w : ℤ) : ℝ) := by exact_mod_cast hge
      linarith only [h1, hlt, Nat.le_ceil (z * Real.sqrt (N : ℝ))]
    · intro hlt
      by_cases h0 : 0 ≤ ssrwPos i w - ssrwPos j w
      · have hnat : Int.toNat (ssrwPos i w - ssrwPos j w) < L := by
          have : (Int.toNat (ssrwPos i w - ssrwPos j w) : ℤ) = ssrwPos i w - ssrwPos j w := Int.toNat_of_nonneg h0
          omega
        have hreal : ((Int.toNat (ssrwPos i w - ssrwPos j w) : ℕ) : ℝ) < z * Real.sqrt (N : ℝ) := Nat.lt_ceil.mp hnat
        have heq : ((Int.toNat (ssrwPos i w - ssrwPos j w) : ℕ) : ℝ) = ((ssrwPos i w - ssrwPos j w : ℤ) : ℝ) := by
          rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg h0]
        rwa [heq] at hreal
      · have hneg : ((ssrwPos i w - ssrwPos j w : ℤ) : ℝ) < 0 := by exact_mod_cast (not_le.mp h0)
        linarith only [hneg, mul_pos hz hrt_pos]
  rw [hrange_eq, ssrw_range_eq_tent_sum N hL1]
  let D : ℤ → ℝ := fun j =>
    ssrwExp N (fun w => max (0 : ℝ) ((L : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * ((L + 1 : ℕ) : ℝ)|)) -
    ssrwExp N (fun w => max (0 : ℝ) (((L - 1 : ℕ) : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)|))
  have hD_symm : ∀ j : ℤ, D (-j) = D j := by
    intro j; dsimp only [D]; congr 1
    · rw [← ssrwExp_neg_walk_rj N]
      refine ssrwExp_congr_rj N fun w => ?_
      rw [ssrwPos_neg]; push_cast
      have : |-(ssrwPos N w : ℝ) - -(j : ℝ) * ((L : ℝ) + 1)| = |(ssrwPos N w : ℝ) - (j : ℝ) * ((L : ℝ) + 1)| := by
        rw [show -(ssrwPos N w : ℝ) - -(j : ℝ) * ((L : ℝ) + 1) = -((ssrwPos N w : ℝ) - (j : ℝ) * ((L : ℝ) + 1)) by ring, abs_neg]
      rw [this]
    · rw [← ssrwExp_neg_walk_rj N]
      refine ssrwExp_congr_rj N fun w => ?_
      rw [ssrwPos_neg]; push_cast
      have : |-(ssrwPos N w : ℝ) - -(j : ℝ) * (L : ℝ)| = |(ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)| := by
        rw [show -(ssrwPos N w : ℝ) - -(j : ℝ) * (L : ℝ) = -((ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)) by ring, abs_neg]
      rw [this]
  change dist (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℝ) ^ (Int.natAbs j) * D j) (bmRangeCDF z) < ε
  rw [fold_even_signed_sum_rj N D hD_symm]
  have hsplit_Icc : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_Icc : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit_Icc, Finset.sum_union hdisj_Icc, mul_add, ← add_assoc]
  set S_fin : ℝ := D 0 + 2 * ∑ j ∈ Finset.Icc 1 M, (-1 : ℝ) ^ j * D (j : ℤ)
  set S_tail : ℝ := 2 * ∑ j ∈ Finset.Icc (M + 1) N, (-1 : ℝ) ^ j * D (j : ℤ)
  have hSfin_eq : S_fin =
      (ssrwExp N (fun w => max (0 : ℝ) ((⌈z * Real.sqrt (N : ℝ)⌉₊ : ℝ) - |(ssrwPos N w : ℝ) - 0 * ((⌈z * Real.sqrt (N : ℝ)⌉₊ + 1 : ℕ) : ℝ)|)) -
       ssrwExp N (fun w => max (0 : ℝ) (((⌈z * Real.sqrt (N : ℝ)⌉₊ - 1 : ℕ) : ℝ) - |(ssrwPos N w : ℝ) - 0 * (⌈z * Real.sqrt (N : ℝ)⌉₊ : ℝ)|))) +
      2 * ∑ j ∈ Finset.Icc 1 M, (-1 : ℝ) ^ j *
        (ssrwExp N (fun w => max (0 : ℝ) ((⌈z * Real.sqrt (N : ℝ)⌉₊ : ℝ) -
            |(ssrwPos N w : ℝ) - (j : ℝ) * ((⌈z * Real.sqrt (N : ℝ)⌉₊ + 1 : ℕ) : ℝ)|)) -
         ssrwExp N (fun w => max (0 : ℝ) (((⌈z * Real.sqrt (N : ℝ)⌉₊ - 1 : ℕ) : ℝ) -
            |(ssrwPos N w : ℝ) - (j : ℝ) * (⌈z * Real.sqrt (N : ℝ)⌉₊ : ℝ)|))) := by
    dsimp only [S_fin, D, L]; simp only [Int.cast_zero, Int.cast_natCast]
  have hStail_eq : S_tail =
      2 * ∑ j ∈ Finset.Icc (M + 1) N, (-1 : ℝ) ^ j *
        (ssrwExp N (fun w => max (0 : ℝ) ((⌈z * Real.sqrt (N : ℝ)⌉₊ : ℝ) -
            |(ssrwPos N w : ℝ) - (j : ℝ) * ((⌈z * Real.sqrt (N : ℝ)⌉₊ + 1 : ℕ) : ℝ)|)) -
         ssrwExp N (fun w => max (0 : ℝ) (((⌈z * Real.sqrt (N : ℝ)⌉₊ - 1 : ℕ) : ℝ) -
            |(ssrwPos N w : ℝ) - (j : ℝ) * (⌈z * Real.sqrt (N : ℝ)⌉₊ : ℝ)|))) := by
    dsimp only [S_tail, D, L]; simp only [Int.cast_natCast]
  have htail_lt : |S_tail| < ε / 4 := by
    rw [hStail_eq]; exact ssrw_tent_tail_bd_rj hz hε hM4 hMz2 hM_log hMN hN1
  have hfin_lt : |S_fin - T_M| < ε / 4 := by
    rw [hSfin_eq]; have h := hN_fin N hN_fin'; rwa [Real.dist_eq] at h
  change dist (S_fin + S_tail) (bmRangeCDF z) < ε
  rw [Real.dist_eq]
  have ht1 := abs_lt.mp hTM_close
  have ht2 := abs_lt.mp hfin_lt
  have ht3 := abs_lt.mp htail_lt
  exact abs_lt.mpr ⟨by linarith only [ht1.2, ht2.1, ht3.1, hε], by linarith only [ht1.1, ht2.2, ht3.2, hε]⟩

/-! #### Basic Properties, Local Lipschitzness, Global Uniform Continuity, & Non-Strict Convergence of `bmRangeCDF` -/

theorem bmRangeCDF_nonneg (z : ℝ) : 0 ≤ bmRangeCDF z := by
  by_cases hz : 0 < z
  · exact ge_of_tendsto (ssrw_range_lt_tendsto hz) (Filter.Eventually.of_forall fun N => ssrwProb_nonneg N _)
  · rw [bmRangeCDF_nonpos (not_lt.mp hz)]

theorem bmRangeCDF_le_one (z : ℝ) : bmRangeCDF z ≤ 1 := by
  by_cases hz : 0 < z
  · exact le_of_tendsto (ssrw_range_lt_tendsto hz) (Filter.Eventually.of_forall fun N => ssrwProb_le_one N _)
  · rw [bmRangeCDF_nonpos (not_lt.mp hz)]; norm_num

/-- Range domination: `bmRangeCDF z ≤ bmSupCDF z` for ALL `z : ℝ` (since `max B - min B ≥ sup |B|`). -/
theorem bmRangeCDF_le_bmSupCDF (z : ℝ) : bmRangeCDF z ≤ bmSupCDF z := by
  by_cases hz : 0 < z
  · refine le_of_tendsto_of_tendsto (ssrw_range_lt_tendsto hz) (ssrw_two_sided_sup_lt_tendsto hz)
      (Filter.Eventually.of_forall fun N => ssrwProb_mono N fun w hw k hk => ?_)
    have h1 := hw k hk 0 (Nat.zero_le N)
    have h2 := hw 0 (Nat.zero_le N) k hk
    rw [ssrwPos_zero, Int.cast_zero, sub_zero] at h1
    rw [ssrwPos_zero, Int.cast_zero, zero_sub] at h2
    exact abs_lt.mpr ⟨by linarith only [h2], h1⟩
  · rw [bmRangeCDF_nonpos (not_lt.mp hz), bmSupCDF_nonpos (not_lt.mp hz)]

theorem bmRangeCDF_mono : Monotone bmRangeCDF := by
  intro z₁ z₂ h12
  by_cases hz₁ : 0 < z₁
  · have hz₂ : 0 < z₂ := lt_of_lt_of_le hz₁ h12
    refine le_of_tendsto_of_tendsto (ssrw_range_lt_tendsto hz₁) (ssrw_range_lt_tendsto hz₂)
      (Filter.Eventually.of_forall fun N => ssrwProb_mono N fun w hw i hi j hj =>
        lt_of_lt_of_le (hw i hi j hj) (mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg (N : ℝ))))
  · rw [bmRangeCDF_nonpos (not_lt.mp hz₁)]; exact bmRangeCDF_nonneg z₂

/-- **Theorem 2.6 (`bmRangeCDF_lipschitzOn`) — Local Lipschitz Continuity on Every `[z₀, ∞)` (`z₀ > 0`)**:
For every `z₀ > 0`, there exists `L₀ > 0` such that `|bmRangeCDF z₂ - bmRangeCDF z₁| ≤ L₀ * |z₂ - z₁|`
for ALL `z₁ ≥ z₀, z₂ ≥ z₀`. -/
theorem bmRangeCDF_lipschitzOn {z₀ : ℝ} (hz₀ : 0 < z₀) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ {z₁ z₂ : ℝ}, z₀ ≤ z₁ → z₀ ≤ z₂ →
      |bmRangeCDF z₂ - bmRangeCDF z₁| ≤ L₀ * |z₂ - z₁| := by
  -- For EVERY `M : ℕ`, `|(d/dz) bmRangeCDFTrunc z M| ≤ 8 ∑_{k=1}^M k^2 φ(k z₀) ≤ L₀`!
  -- Using `exp(-t) ≤ 6 / t^3` (`e^t ≥ t^3 / 6` for `t ≥ 0`), `k^2 * exp(-k^2 z₀^2 / 2) ≤ 48 / (z₀^6 * k^4) ≤ 48 / (z₀^6 * k^2)`!
  set C₀ : ℝ := 8 * (48 / z₀ ^ 6)
  set L₀ : ℝ := 2 * C₀ + 1
  refine ⟨L₀, by positivity, ?_⟩
  intro z₁ z₂ hz₁ hz₂
  by_cases heq : z₁ = z₂
  · subst heq; simp
  wlog hlt : z₁ < z₂ generalizing z₁ z₂
  · rw [abs_sub_comm, abs_sub_comm z₂ z₁]
    exact this hz₂ hz₁ (Ne.symm heq) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq))
  -- Prove `|bmRangeCDFTrunc z₂ M - bmRangeCDFTrunc z₁ M| ≤ L₀ * (z₂ - z₁)` for EVERY `M` via finite-sum MVT!
  have htrunc_lip : ∀ M : ℕ, |bmRangeCDFTrunc z₂ M - bmRangeCDFTrunc z₁ M| ≤ L₀ * (z₂ - z₁) := by
    intro M
    have hderiv : ∀ x ∈ Set.Icc z₁ z₂, HasDerivAt (fun z => bmRangeCDFTrunc z M)
        (8 * ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * ((k : ℝ) ^ 2 * gaussianPDF ((k : ℝ) * x))) x := by
      intro x _
      have hsum : HasDerivAt (fun z => ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * fellerRangeTerm z k)
          (∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * (-((k : ℝ) ^ 2 * gaussianPDF ((k : ℝ) * x)))) x := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        unfold fellerRangeTerm
        have hlin : HasDerivAt (fun z => (k : ℝ) * z) (k : ℝ) x := by
          simpa using (hasDerivAt_id x).const_mul (k : ℝ)
        have hcdf := (hasDerivAt_gaussianCDF ((k : ℝ) * x)).comp x hlin
        have h1sub : HasDerivAt (fun z => 1 - gaussianCDF ((k : ℝ) * z)) (-(gaussianPDF ((k : ℝ) * x) * (k : ℝ))) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub hcdf
        have hmul := (h1sub.const_mul (k : ℝ)).const_mul ((-1 : ℝ) ^ (k - 1))
        convert hmul using 1; ring
      have hfull : HasDerivAt (fun z => 1 - 8 * ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * fellerRangeTerm z k)
          (-(8 * ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * (-((k : ℝ) ^ 2 * gaussianPDF ((k : ℝ) * x))))) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hsum.const_mul 8)
      unfold bmRangeCDFTrunc
      have hval : -(8 * ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * (-((k : ℝ) ^ 2 * gaussianPDF ((k : ℝ) * x)))) =
          8 * ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * ((k : ℝ) ^ 2 * gaussianPDF ((k : ℝ) * x)) := by
        have hinner : ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * (-((k : ℝ) ^ 2 * gaussianPDF ((k : ℝ) * x))) =
            -(∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * ((k : ℝ) ^ 2 * gaussianPDF ((k : ℝ) * x))) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hinner]; ring
      rwa [hval] at hfull
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun z => bmRangeCDFTrunc z M)
      (fun x => 8 * ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * ((k : ℝ) ^ 2 * gaussianPDF ((k : ℝ) * x))) hlt
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
    have hc_ge : z₀ ≤ c := le_trans hz₁ (le_of_lt hc_mem.1)
    have hdiff_eq : bmRangeCDFTrunc z₂ M - bmRangeCDFTrunc z₁ M =
        (8 * ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * ((k : ℝ) ^ 2 * gaussianPDF ((k : ℝ) * c))) * (z₂ - z₁) :=
      (eq_div_iff (ne_of_gt (sub_pos.mpr hlt))).mp hc_eq |>.symm
    rw [hdiff_eq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (sub_pos.mpr hlt))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)) ?_
    have hterm_bd : ∀ k ∈ Finset.Icc 1 M,
        |(-1 : ℝ) ^ (k - 1) * ((k : ℝ) ^ 2 * gaussianPDF ((k : ℝ) * c))| ≤
          (48 / z₀ ^ 6) * (1 / ((k : ℝ) * ((k : ℝ) + 1)) + if k = 1 then 1 else 0) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (mul_pos (sq_pos_of_pos hk_pos) (by unfold gaussianPDF; positivity))]
      have hpdf_le : gaussianPDF ((k : ℝ) * c) ≤ Real.exp (-(((k : ℝ) * z₀) ^ 2 / 2)) := by
        unfold gaussianPDF
        have hpi : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
          rw [div_le_one (by positivity), show (1 : ℝ) = Real.sqrt 1 by simp]
          exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
        have hexp_mono : Real.exp (-(((k : ℝ) * c) ^ 2 / 2)) ≤ Real.exp (-(((k : ℝ) * z₀) ^ 2 / 2)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (k : ℝ) * z₀ ≤ (k : ℝ) * c := mul_le_mul_of_nonneg_left hc_ge (le_of_lt hk_pos)
          have hkz0_pos : 0 < (k : ℝ) * z₀ := mul_pos hk_pos hz₀
          have h2 : ((k : ℝ) * z₀) ^ 2 ≤ ((k : ℝ) * c) ^ 2 := by nlinarith only [h1, hkz0_pos]
          linarith only [h2]
        nlinarith only [hpi, hexp_mono, Real.exp_pos (-(((k : ℝ) * c) ^ 2 / 2))]
      -- Elementary cubic lower bound `t^3 / 6 ≤ exp(t)` for `t ≥ 0` via `Real.sum_le_exp_of_nonneg`!
      have hexp_inv : Real.exp (-(((k : ℝ) * z₀) ^ 2 / 2)) ≤ 48 / ((k : ℝ) ^ 6 * z₀ ^ 6) := by
        set t : ℝ := ((k : ℝ) * z₀) ^ 2 / 2
        have ht_pos : 0 < t := by positivity
        have hsum4 := Real.sum_le_exp_of_nonneg (le_of_lt ht_pos) 4
        have ht3 : t ^ 3 / 6 ≤ Real.exp t := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum4
          norm_num at hsum4
          have h1 : 0 ≤ t := le_of_lt ht_pos
          have h2 : 0 ≤ t ^ 2 / 2 := by positivity
          linarith only [hsum4, h1, h2]
        rw [Real.exp_neg, ← one_div]
        have h1 : 1 / Real.exp t ≤ 1 / (t ^ 3 / 6) := one_div_le_one_div_of_le (by positivity) ht3
        have h2 : 1 / (t ^ 3 / 6) = 48 / ((k : ℝ) ^ 6 * z₀ ^ 6) := by
          dsimp only [t]; field_simp [ne_of_gt hk_pos, ne_of_gt hz₀]; ring
        rwa [h2] at h1
      have hbd1 : (k : ℝ) ^ 2 * gaussianPDF ((k : ℝ) * c) ≤ (48 / z₀ ^ 6) * (1 / (k : ℝ) ^ 4) := by
        have h1 := mul_le_mul_of_nonneg_left (le_trans hpdf_le hexp_inv) (sq_nonneg (k : ℝ))
        have h2 : (k : ℝ) ^ 2 * (48 / ((k : ℝ) ^ 6 * z₀ ^ 6)) = (48 / z₀ ^ 6) * (1 / (k : ℝ) ^ 4) := by
          field_simp [ne_of_gt hk_pos, ne_of_gt hz₀]
        rwa [h2] at h1
      refine le_trans hbd1 (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      by_cases hkeq : k = 1
      · subst hkeq; norm_num
      · simp only [hkeq, ↓reduceIte, add_zero]
        have hle_den : (k : ℝ) * ((k : ℝ) + 1) ≤ (k : ℝ) ^ 4 := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
          have hksq : 4 ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2]
          nlinarith only [hk2, hksq]
        exact one_div_le_one_div_of_le (by positivity) hle_den
    have htele : ∑ k ∈ Finset.Icc 1 M, (1 / ((k : ℝ) * ((k : ℝ) + 1)) + if k = 1 then (1 : ℝ) else 0) ≤ 2 := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ k ∈ Finset.Icc 1 M, (1 / ((k : ℝ) * ((k : ℝ) + 1))) ≤ 1 := by
        have hind : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 / ((k : ℝ) * ((k : ℝ) + 1))) =
            1 - 1 / ((n : ℝ) + 1) := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
              have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hI, Finset.sum_insert (by simp), ih]
              push_cast
              have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
              have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
              field_simp [h1, h2]; ring
        rw [hind M]; linarith [div_pos (by norm_num : (0 : ℝ) < 1) (show (0 : ℝ) < (M : ℝ) + 1 by positivity)]
      have h2 : ∑ k ∈ Finset.Icc 1 M, (if k = 1 then (1 : ℝ) else 0) ≤ 1 := by
        by_cases hM1 : 1 ≤ M
        · rw [Finset.sum_ite_eq' (Finset.Icc 1 M) 1 (fun _ => (1 : ℝ))]
          simp [Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩]
        · have hM0 : M = 0 := by omega
          subst hM0; simp
      linarith only [h1, h2]
    calc 8 * ∑ k ∈ Finset.Icc 1 M, |(-1 : ℝ) ^ (k - 1) * ((k : ℝ) ^ 2 * gaussianPDF ((k : ℝ) * c))|
        ≤ 8 * ∑ k ∈ Finset.Icc 1 M, (48 / z₀ ^ 6) * (1 / ((k : ℝ) * ((k : ℝ) + 1)) + if k = 1 then 1 else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_bd) (by norm_num)
      _ = C₀ * ∑ k ∈ Finset.Icc 1 M, (1 / ((k : ℝ) * ((k : ℝ) + 1)) + if k = 1 then 1 else 0) := by
          rw [← Finset.mul_sum, ← mul_assoc]
      _ ≤ C₀ * 2 := mul_le_mul_of_nonneg_left htele (by positivity)
      _ ≤ L₀ := by dsimp only [L₀]; linarith only [show (0 : ℝ) ≤ C₀ by positivity]
  -- Pass `M = 2 * m → ∞` via `bmRangeCDF_sandwich`!
  have hz₁_pos : 0 < z₁ := lt_of_lt_of_le hz₀ hz₁
  have hz₂_pos : 0 < z₂ := lt_of_lt_of_le hz₁_pos (le_of_lt hlt)
  rw [abs_of_nonneg (sub_nonneg.mpr (bmRangeCDF_mono (le_of_lt hlt))), abs_of_pos (sub_pos.mpr hlt)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Pick `m ≥ max (bmRangeBase z₁) (bmRangeBase z₂)` so `8 * fellerRangeTerm z₁ (2 * m + 1) < ε / 2` and `8 * fellerRangeTerm z₂ (2 * m + 1) < ε / 2`!
  set m : ℕ := max (max (bmRangeBase z₁) (bmRangeBase z₂))
    (max (⌈4 / z₀ ^ 2⌉₊ + 4) (⌈Real.sqrt (8 * Real.log (32 / ε + 2)) / z₀⌉₊ + 4))
  have hm1 : bmRangeBase z₁ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm2 : bmRangeBase z₂ ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs1 := bmRangeCDF_sandwich hz₁_pos hm1
  have hs2 := bmRangeCDF_sandwich hz₂_pos hm2
  have hstep1 := bmRangeCDFTrunc_step_rj z₁ (2 * m)
  have hstep2 := bmRangeCDFTrunc_step_rj z₂ (2 * m)
  have hp_odd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hp_odd] at hstep1 hstep2
  have hgap : ∀ {z : ℝ}, z₀ ≤ z → 8 * fellerRangeTerm z (2 * m + 1) < ε / 2 := by
    intro z hzz
    unfold fellerRangeTerm
    set k : ℕ := 2 * m + 1
    have hkz_ge1 : 1 ≤ (k : ℝ) * z := by
      have h1 : 4 / z₀ ^ 2 ≤ (m : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_add_right _ 4) (le_trans (le_max_left _ _) (le_max_right _ _))))
      have h2 := (div_le_iff₀ (sq_pos_of_pos hz₀)).mp h1
      have hk_ge_m : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by dsimp only [k]; omega)
      have hsq : 4 ≤ ((k : ℝ) * z) ^ 2 := by
        have h3 : (k : ℝ) * z₀ ≤ (k : ℝ) * z := mul_le_mul_of_nonneg_left hzz (Nat.cast_nonneg k)
        have h4 : 4 ≤ (k : ℝ) * z₀ ^ 2 := by nlinarith only [h2, hk_ge_m, sq_pos_of_pos hz₀]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by dsimp only [k]; omega)
        have h5 : 4 ≤ ((k : ℝ) * z₀) ^ 2 := by nlinarith only [h4, hk1]
        have hkz0_pos : 0 < (k : ℝ) * z₀ := mul_pos (by linarith only [hk1]) hz₀
        nlinarith only [h3, h5, hkz0_pos]
      have hkz_nn : 0 ≤ (k : ℝ) * z := mul_nonneg (Nat.cast_nonneg k) (le_trans (le_of_lt hz₀) hzz)
      nlinarith only [hsq, hkz_nn]
    have hkz_rt : Real.sqrt (8 * Real.log (32 / ε + 2)) < (k : ℝ) * z := by
      have h1 : Real.sqrt (8 * Real.log (32 / ε + 2)) / z₀ < (m : ℝ) := by
        have : (⌈Real.sqrt (8 * Real.log (32 / ε + 2)) / z₀⌉₊ : ℝ) < (m : ℝ) :=
          Nat.cast_lt.mpr (lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) (le_max_right _ _)))
        exact lt_of_le_of_lt (Nat.le_ceil _) this
      have h2 := (div_lt_iff₀ hz₀).mp h1
      have hk_ge_m : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by dsimp only [k]; omega)
      nlinarith only [h2, hk_ge_m, hz₀, hzz]
    have hkz_sq : 8 * Real.log (32 / ε + 2) < ((k : ℝ) * z) ^ 2 := by
      have hnn : 0 ≤ 8 * Real.log (32 / ε + 2) := by
        have : 1 ≤ 32 / ε + 2 := by linarith [div_pos (by norm_num : (0 : ℝ) < 32) hε]
        linarith [Real.log_nonneg this]
      have h2 := mul_lt_mul'' hkz_rt hkz_rt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hnn, ← sq] at h2; exact h2
    have hkz2_ge : 4 * (k : ℝ) ≤ ((k : ℝ) * z) ^ 2 := by
      have h1 : 4 / z₀ ^ 2 ≤ (m : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_add_right _ 4) (le_trans (le_max_left _ _) (le_max_right _ _))))
      have h2 := (div_le_iff₀ (sq_pos_of_pos hz₀)).mp h1
      have hk_ge_m : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by dsimp only [k]; omega)
      have hzsq : z₀ ^ 2 ≤ z ^ 2 := by nlinarith only [hz₀, hzz]
      have h3 : 4 ≤ (k : ℝ) * z ^ 2 := by nlinarith only [h2, hk_ge_m, hzsq, sq_pos_of_pos hz₀]
      have : ((k : ℝ) * z) ^ 2 = (k : ℝ) * ((k : ℝ) * z ^ 2) := by ring
      rw [this]; nlinarith only [h3, Nat.cast_nonneg (α := ℝ) k]
    have htail := one_sub_gaussianCDF_le hkz_ge1
    have hexp_split : Real.exp (-(((k : ℝ) * z) ^ 2 / 2)) ≤
        Real.exp (-(k : ℝ)) * Real.exp (-Real.log (32 / ε + 2)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hkz_sq, hkz2_ge])
    have hk_exp : (k : ℝ) * Real.exp (-(k : ℝ)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith only [Real.add_one_le_exp (k : ℝ)]
    have h1 := mul_le_mul_of_nonneg_left (le_trans htail hexp_split) (Nat.cast_nonneg (α := ℝ) k)
    rw [← mul_assoc] at h1
    have h2 : (k : ℝ) * (1 - gaussianCDF ((k : ℝ) * z)) ≤ Real.exp (-Real.log (32 / ε + 2)) := by
      have := mul_le_mul_of_nonneg_right hk_exp (Real.exp_pos (-Real.log (32 / ε + 2))).le
      linarith only [h1, this]
    rw [Real.exp_neg, Real.exp_log (by positivity)] at h2
    have hlt32 : (32 / ε + 2)⁻¹ < ε / 16 := by
      rw [inv_lt_comm₀ (by positivity) (by positivity)]
      have hinv : (ε / 16)⁻¹ = 16 / ε := by field_simp [ne_of_gt hε]
      have h32 : 32 / ε = 2 * (16 / ε) := by ring
      rw [hinv]; linarith only [h32, div_pos (by norm_num : (0 : ℝ) < 16) hε]
    linarith only [h2, hlt32]
  have hg1 := hgap hz₁
  have hlip_m := (abs_le.mp (htrunc_lip (2 * m))).2
  linarith only [hs1.1, hs2.2, hstep1, hg1, hlip_m, hε]

/-- **Theorem 2.7 (`bmRangeCDF_uniformContinuous`) — Global Uniform Continuity of `bmRangeCDF` on `[0, ∞)`**: -/
theorem bmRangeCDF_uniformContinuous :
    ∀ ε > 0, ∃ δ > 0, ∀ z₁ ≥ 0, ∀ z₂ ≥ 0, |z₂ - z₁| < δ → |bmRangeCDF z₂ - bmRangeCDF z₁| < ε := by
  intro ε hε
  set z₀ : ℝ := ε / 4
  have hz₀ : 0 < z₀ := by positivity
  obtain ⟨L₀, hL₀, hlip⟩ := bmRangeCDF_lipschitzOn (show 0 < z₀ / 2 by positivity)
  refine ⟨min (z₀ / 2) (ε / (2 * L₀)), lt_min (by positivity) (by positivity), fun z₁ hz₁ z₂ hz₂ hdist => ?_⟩
  by_cases hsmall : z₁ ≤ z₀ ∧ z₂ ≤ z₀
  · have hbound : ∀ z : ℝ, 0 ≤ z → z ≤ z₀ → bmRangeCDF z ≤ 2 * z₀ := by
      intro z hz hzz
      have h1 := bmRangeCDF_le_bmSupCDF z
      have h2 := bmSupCDF_lipschitz le_rfl hz
      rw [bmSupCDF_nonpos le_rfl, sub_zero, sub_zero] at h2
      linarith only [h1, h2.2.1, h2.2.2, hzz]
    have hb1 := hbound z₁ hz₁ hsmall.1
    have hb2 := hbound z₂ hz₂ hsmall.2
    have hnn1 := bmRangeCDF_nonneg z₁
    have hnn2 := bmRangeCDF_nonneg z₂
    dsimp only [z₀] at hb1 hb2
    exact abs_lt.mpr ⟨by linarith only [hb1, hnn2, hε], by linarith only [hb2, hnn1, hε]⟩
  · have hge1 : z₀ / 2 ≤ z₁ := by
      have h1 : |z₂ - z₁| < z₀ / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
      have habs := abs_lt.mp h1
      by_contra hlt; push Not at hlt
      apply hsmall; exact ⟨by linarith only [hlt, hz₀], by linarith only [hlt, habs.2]⟩
    have hge2 : z₀ / 2 ≤ z₂ := by
      have h1 : |z₂ - z₁| < z₀ / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
      have habs := abs_lt.mp h1
      by_contra hlt; push Not at hlt
      apply hsmall; exact ⟨by linarith only [hlt, habs.1], by linarith only [hlt, hz₀]⟩
    have h2 : |z₂ - z₁| < ε / (2 * L₀) := lt_of_lt_of_le hdist (min_le_right _ _)
    have hmul : L₀ * |z₂ - z₁| < ε / 2 := by
      have h := mul_lt_mul_of_pos_left h2 hL₀
      have hsimp : L₀ * (ε / (2 * L₀)) = ε / 2 := by field_simp [ne_of_gt hL₀]
      linarith only [h, hsimp]
    exact lt_of_le_of_lt (hlip hge1 hge2) (by linarith only [hmul, hε])

/-- **Theorem 2.8 (`ssrw_range_tendsto`) — Exact Non-Strict SSRW Range Convergence to `bmRangeCDF z`**:
For every `z > 0`,
`lim_{N → ∞} P(∀ i j ≤ N, W_i - W_j ≤ z √N) = bmRangeCDF z`. -/
theorem ssrw_range_tendsto {z : ℝ} (hz : 0 < z) :
    Filter.Tendsto
      (fun N : ℕ => ssrwProb N (fun w => ∀ i ≤ N, ∀ j ≤ N, (ssrwPos i w : ℝ) - (ssrwPos j w : ℝ) ≤ z * Real.sqrt (N : ℝ)))
      Filter.atTop (nhds (bmRangeCDF z)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, huc⟩ := bmRangeCDF_uniformContinuous (ε / 4) (by positivity)
  set η : ℝ := δ / 2
  have hη : 0 < η := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (ssrw_range_lt_tendsto hz)) (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (ssrw_range_lt_tendsto (show 0 < z + η by linarith))) (ε / 4) (by positivity)
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := le_trans (le_max_right _ _) hN; omega))
  have hlo : ssrwProb N (fun w => ∀ i ≤ N, ∀ j ≤ N, (ssrwPos i w : ℝ) - (ssrwPos j w : ℝ) < z * Real.sqrt (N : ℝ)) ≤
      ssrwProb N (fun w => ∀ i ≤ N, ∀ j ≤ N, (ssrwPos i w : ℝ) - (ssrwPos j w : ℝ) ≤ z * Real.sqrt (N : ℝ)) :=
    ssrwProb_mono N fun w hw i hi j hj => le_of_lt (hw i hi j hj)
  have hhi : ssrwProb N (fun w => ∀ i ≤ N, ∀ j ≤ N, (ssrwPos i w : ℝ) - (ssrwPos j w : ℝ) ≤ z * Real.sqrt (N : ℝ)) ≤
      ssrwProb N (fun w => ∀ i ≤ N, ∀ j ≤ N, (ssrwPos i w : ℝ) - (ssrwPos j w : ℝ) < (z + η) * Real.sqrt (N : ℝ)) :=
    ssrwProb_mono N fun w hw i hi j hj => by
      linarith only [hw i hi j hj, mul_pos hη hrt_pos, add_mul z η (Real.sqrt (N : ℝ))]
  have hb1 := abs_lt.mp (by have := hN₁ N hN1; rwa [Real.dist_eq] at this)
  have hb2 := abs_lt.mp (by have := hN₂ N hN2; rwa [Real.dist_eq] at this)
  have hcont := abs_lt.mp (huc z (le_of_lt hz) (z + η) (by linarith) (by
    rw [show (z + η) - z = η by ring, abs_of_pos hη]; dsimp only [η]; linarith))
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hlo, hb1.1, hε], by linarith only [hhi, hb2.2, hcont.2, hε]⟩

end FellerRangeAndBmRangeCDF


/-! ## §3. Coordinatewise Single-Interval Slices & Zero-Smoothing Lindeberg Grid Bridges

Proves that BOTH the asymmetric strip event (`-a ≤ S_r ≤ b` for `1 ≤ r ≤ K`) and the
oscillation-range event (`S_i - S_j ≤ z` for `0 ≤ i, j ≤ K`) satisfy `IsCoordInterval K`,
and combines `lindeberg_coord_interval_swap` with `ssrw_etemadi_maximal` and the exact SSRW
limits from §1–§2 (`ssrw_asymmetric_strip_le_tendsto`, `ssrw_range_tendsto`) to obtain
zero-smoothing Syracuse grid-transfer bounds `syrGrid_asymmetric_strip_bounds` and
`syrGrid_range_bounds`. -/

section CoordIntervalAndGridBridge

open scoped Classical

private theorem take_sum_append_cons_rj (pre : List ℝ) (x : ℝ) (suf : List ℝ) (k : ℕ) :
    ((pre ++ x :: suf).take k).sum =
      if k ≤ pre.length then (pre.take k).sum
      else pre.sum + x + (suf.take (k - pre.length - 1)).sum := by
  by_cases hk : k ≤ pre.length
  · simp only [hk, ↓reduceIte, List.take_append_of_le_length hk]
  · simp only [hk, ↓reduceIte]
    have hgt : pre.length < k := not_le.mp hk
    rw [List.take_append, List.take_of_length_le (le_of_lt hgt), List.sum_append]
    have hsub : k - pre.length = (k - pre.length - 1) + 1 := by omega
    conv_lhs => rw [hsub, List.take_succ_cons, List.sum_cons]
    ring

/-- **Theorem 3.1 (`isCoordInterval_asymmetric_strip`)**:
For every `K : ℕ` and `a b : ℝ`, the asymmetric strip event `∀ r ∈ [1, K], -a ≤ S_r ≤ b`
satisfies `IsCoordInterval K` (1-line reduction to `isCoordInterval_two_sided K b a`). -/
theorem isCoordInterval_asymmetric_strip (K : ℕ) (a b : ℝ) :
    IsCoordInterval K (fun xs => ∀ r ∈ Finset.Icc 1 K, -a ≤ (xs.take r).sum ∧ (xs.take r).sum ≤ b) :=
  isCoordInterval_two_sided K b a

/-- **Theorem 3.2 (`isCoordInterval_range`) — Exact Single-Interval Coordinate Slice for Oscillation Range**:
For every `K : ℕ` and `z : ℝ`, the oscillation-range event
`∀ i j ∈ [0, K], (xs.take i).sum - (xs.take j).sum ≤ z`
satisfies `IsCoordInterval K`: fixing `pre` and `suf`, the cross-cut range constraint on `x`
is either empty (when the prefix or suffix internal range already exceeds `z`) or the single
closed interval `[M₁ - m₂ - z, z + m₁ - M₂]`. -/
theorem isCoordInterval_range (K : ℕ) (z : ℝ) :
    IsCoordInterval K (fun xs => ∀ i ∈ Finset.Icc 0 K, ∀ j ∈ Finset.Icc 0 K,
      (xs.take i).sum - (xs.take j).sum ≤ z) := by
  intro pre suf hlen
  set p : ℕ := pre.length
  set A : ℕ → ℝ := fun k => (pre.take k).sum
  set B : ℕ → ℝ := fun k => pre.sum + (suf.take (k - p - 1)).sum
  set I_lo : Finset ℕ := Finset.Icc 0 p
  set I_hi : Finset ℕ := Finset.Icc (p + 1) K
  have hlo_ne : I_lo.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le p⟩⟩
  have hhi_ne : I_hi.Nonempty := ⟨K, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  have hS_eq : ∀ (x : ℝ) (k : ℕ),
      ((pre ++ x :: suf).take k).sum = if k ≤ p then A k else x + B k := by
    intro x k
    rw [take_sum_append_cons_rj]
    by_cases hk : k ≤ p
    · have hk' : k ≤ pre.length := hk
      simp only [hk, hk', ↓reduceIte, A]
    · simp only [hk, ↓reduceIte, B, p]; ring
  by_cases hconst :
      (∀ i ∈ I_lo, ∀ j ∈ I_lo, A i - A j ≤ z) ∧
      (∀ i ∈ I_hi, ∀ j ∈ I_hi, B i - B j ≤ z)
  · set M₁ : ℝ := I_lo.sup' hlo_ne A
    set m₁ : ℝ := I_lo.inf' hlo_ne A
    set M₂ : ℝ := I_hi.sup' hhi_ne B
    set m₂ : ℝ := I_hi.inf' hhi_ne B
    set l : ℝ := M₁ - m₂ - z
    set u : ℝ := z + m₁ - M₂
    refine ⟨fun x => l ≤ x ∧ x ≤ u, fun x => ?_,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨l, u, Or.inl fun _ => Iff.rfl⟩)))⟩
    constructor
    · intro h
      have hM₁_le : M₁ ≤ m₂ + z + x := by
        refine Finset.sup'_le hlo_ne A fun i hi => ?_
        have hi_le : i ≤ p := (Finset.mem_Icc.mp hi).2
        have hi_K : i ∈ Finset.Icc 0 K := Finset.mem_Icc.mpr ⟨Nat.zero_le i, by omega⟩
        have hAi : A i - z - x ≤ m₂ := by
          refine Finset.le_inf' hhi_ne B fun j hj => ?_
          have hj_gt : p < j := by have := (Finset.mem_Icc.mp hj).1; omega
          have hj_not : ¬ j ≤ p := not_le.mpr hj_gt
          have hj_K : j ∈ Finset.Icc 0 K := Finset.mem_Icc.mpr ⟨Nat.zero_le j, (Finset.mem_Icc.mp hj).2⟩
          have hij := h i hi_K j hj_K
          rw [hS_eq x i, hS_eq x j] at hij
          simp only [hi_le, hj_not, ↓reduceIte] at hij
          linarith only [hij]
        linarith only [hAi]
      have hM₂_le : M₂ ≤ z + m₁ - x := by
        refine Finset.sup'_le hhi_ne B fun i hi => ?_
        have hi_gt : p < i := by have := (Finset.mem_Icc.mp hi).1; omega
        have hi_not : ¬ i ≤ p := not_le.mpr hi_gt
        have hi_K : i ∈ Finset.Icc 0 K := Finset.mem_Icc.mpr ⟨Nat.zero_le i, (Finset.mem_Icc.mp hi).2⟩
        have hBi : B i + x - z ≤ m₁ := by
          refine Finset.le_inf' hlo_ne A fun j hj => ?_
          have hj_le : j ≤ p := (Finset.mem_Icc.mp hj).2
          have hj_K : j ∈ Finset.Icc 0 K := Finset.mem_Icc.mpr ⟨Nat.zero_le j, by omega⟩
          have hij := h i hi_K j hj_K
          rw [hS_eq x i, hS_eq x j] at hij
          simp only [hi_not, hj_le, ↓reduceIte] at hij
          linarith only [hij]
        linarith only [hBi]
      exact ⟨by dsimp only [l]; linarith only [hM₁_le], by dsimp only [u]; linarith only [hM₂_le]⟩
    · rintro ⟨hl, hu⟩ i hi j hj
      rw [hS_eq x i, hS_eq x j]
      by_cases hip : i ≤ p <;> by_cases hjp : j ≤ p
      · simp only [hip, hjp, ↓reduceIte]
        exact hconst.1 i (Finset.mem_Icc.mpr ⟨Nat.zero_le i, hip⟩)
          j (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hjp⟩)
      · simp only [hip, hjp, ↓reduceIte]
        have hi_mem : i ∈ I_lo := Finset.mem_Icc.mpr ⟨Nat.zero_le i, hip⟩
        have hj_mem : j ∈ I_hi := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hj).2⟩
        have h1 : A i ≤ M₁ := Finset.le_sup' A hi_mem
        have h2 : m₂ ≤ B j := Finset.inf'_le B hj_mem
        dsimp only [l] at hl; linarith only [h1, h2, hl]
      · simp only [hip, hjp, ↓reduceIte]
        have hi_mem : i ∈ I_hi := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hi).2⟩
        have hj_mem : j ∈ I_lo := Finset.mem_Icc.mpr ⟨Nat.zero_le j, hjp⟩
        have h1 : B i ≤ M₂ := Finset.le_sup' B hi_mem
        have h2 : m₁ ≤ A j := Finset.inf'_le A hj_mem
        dsimp only [u] at hu; linarith only [h1, h2, hu]
      · simp only [hip, hjp, ↓reduceIte]
        have hi_mem : i ∈ I_hi := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hi).2⟩
        have hj_mem : j ∈ I_hi := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hj).2⟩
        have hB := hconst.2 i hi_mem j hj_mem
        linarith only [hB]
  · refine ⟨fun _ => False, fun x => ?_, Or.inl fun _ => id⟩
    simp only [iff_false]; intro h; apply hconst
    constructor
    · intro i hi j hj
      have hi_le : i ≤ p := (Finset.mem_Icc.mp hi).2
      have hj_le : j ≤ p := (Finset.mem_Icc.mp hj).2
      have hij := h i (Finset.mem_Icc.mpr ⟨Nat.zero_le i, by omega⟩)
        j (Finset.mem_Icc.mpr ⟨Nat.zero_le j, by omega⟩)
      rw [hS_eq x i, hS_eq x j] at hij
      simpa only [hi_le, hj_le, ↓reduceIte] using hij
    · intro i hi j hj
      have hi_not : ¬ i ≤ p := by have := (Finset.mem_Icc.mp hi).1; omega
      have hj_not : ¬ j ≤ p := by have := (Finset.mem_Icc.mp hj).1; omega
      have hij := h i (Finset.mem_Icc.mpr ⟨Nat.zero_le i, (Finset.mem_Icc.mp hi).2⟩)
        j (Finset.mem_Icc.mpr ⟨Nat.zero_le j, (Finset.mem_Icc.mp hj).2⟩)
      rw [hS_eq x i, hS_eq x j] at hij
      simp only [hi_not, hj_not, ↓reduceIte] at hij
      linarith only [hij]

/-! #### SSRW Intra-Block Oscillation Bound & Zero-Smoothing Grid Transfers -/

private def ssrwBlockHeadEquiv_rj (m M : ℕ) :
    (Fin ((m + 1) * M) → Bool) ≃ (Fin M → Bool) × (Fin (m * M) → Bool) :=
  (Equiv.arrowCongr (finCongr (show (m + 1) * M = M + m * M by ring)) (Equiv.refl Bool)).trans
    (ssrwSplitEquiv M (m * M))

private theorem ssrwExp_block_succ_rj (m M : ℕ) (f : (Fin ((m + 1) * M) → Bool) → ℝ) :
    ssrwExp ((m + 1) * M) f =
      ssrwExp M (fun w₀ => ssrwExp (m * M) (fun w_rest => f ((ssrwBlockHeadEquiv_rj m M).symm (w₀, w_rest)))) := by
  have hmul : (m + 1) * M = M + m * M := by ring
  have heq : ssrwExp ((m + 1) * M) f =
      ssrwExp (M + m * M) (fun w => f (fun i => w ⟨i.val, hmul ▸ i.isLt⟩)) := by
    unfold ssrwExp; congr 1
    · let e : (Fin ((m + 1) * M) → Bool) ≃ (Fin (M + m * M) → Bool) :=
        Equiv.arrowCongr (finCongr hmul) (Equiv.refl Bool)
      refine Fintype.sum_equiv e f (fun w => f (fun i => w ⟨i.val, hmul ▸ i.isLt⟩)) (fun w => rfl)
    · rw [hmul]
  rw [heq, ssrwExp_split_add M (m * M)]
  rfl

private theorem ssrwPos_blockHead_lt_rj {m M : ℕ} (w₀ : Fin M → Bool) (w_rest : Fin (m * M) → Bool)
    {t : ℕ} (ht : t ≤ M) :
    ssrwPos t ((ssrwBlockHeadEquiv_rj m M).symm (w₀, w_rest)) = ssrwPos t w₀ := by
  set w := (ssrwBlockHeadEquiv_rj m M).symm (w₀, w_rest)
  have hmul : (m + 1) * M = M + m * M := by ring
  have hw_lt : ∀ (i : Fin ((m + 1) * M)) (hi : i.val < M), w i = w₀ ⟨i.val, hi⟩ := by
    intro i hi
    change ((ssrwSplitEquiv M (m * M)).symm (w₀, w_rest)) ⟨i.val, by have := i.isLt; omega⟩ = w₀ ⟨i.val, hi⟩
    simp [ssrwSplitEquiv, hi]
  by_cases hM0 : M = 0
  · subst hM0; have ht0 : t = 0 := by omega
    subst ht0; simp [ssrwPos_zero]
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
    unfold ssrwPos
    refine Finset.sum_nbij (fun i => if hi : i.val < M then ⟨i.val, hi⟩ else ⟨0, hMpos⟩) ?_ ?_ ?_ ?_
    · intro i hi
      have hilt : i.val < M := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 ht
      simp only [hilt, ↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ h1 i₂ h2 heq
      have h1lt : i₁.val < M := lt_of_lt_of_le (Finset.mem_filter.mp h1).2 ht
      have h2lt : i₂.val < M := lt_of_lt_of_le (Finset.mem_filter.mp h2).2 ht
      simp only [h1lt, h2lt, ↓reduceDIte] at heq
      exact Fin.ext (by simpa [Fin.ext_iff] using heq)
    · intro j hj
      have hjlt : j.val < (m + 1) * M := by have := j.isLt; nlinarith
      refine ⟨⟨j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, ?_⟩
      simp only [j.isLt, ↓reduceDIte]
    · intro i hi
      have hiM : i.val < M := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 ht
      simp only [hiM, ↓reduceDIte]; exact congrArg ssrwStep (hw_lt i hiM)

private theorem ssrwPos_blockHead_sub_rj {m M : ℕ} (w₀ : Fin M → Bool) (w_rest : Fin (m * M) → Bool)
    (s : ℕ) :
    ssrwPos (M + s) ((ssrwBlockHeadEquiv_rj m M).symm (w₀, w_rest)) -
      ssrwPos M ((ssrwBlockHeadEquiv_rj m M).symm (w₀, w_rest)) = ssrwPos s w_rest := by
  set w := (ssrwBlockHeadEquiv_rj m M).symm (w₀, w_rest)
  have hmul : (m + 1) * M = M + m * M := by ring
  have hw_ge : ∀ (i : Fin ((m + 1) * M)) (hi : M ≤ i.val),
      w i = w_rest ⟨i.val - M, by have := i.isLt; omega⟩ := by
    intro i hi
    change ((ssrwSplitEquiv M (m * M)).symm (w₀, w_rest)) ⟨i.val, by have := i.isLt; omega⟩ =
      w_rest ⟨i.val - M, by have := i.isLt; omega⟩
    have hnot : ¬ (i.val < M) := not_lt.mpr hi
    simp [ssrwSplitEquiv, hnot]
  have hpart : (Finset.univ : Finset (Fin ((m + 1) * M))).filter (fun i => i.val < M + s) =
      ((Finset.univ : Finset (Fin ((m + 1) * M))).filter (fun i => i.val < M)) ∪
        ((Finset.univ : Finset (Fin ((m + 1) * M))).filter (fun i => M ≤ i.val ∧ i.val < M + s)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin ((m + 1) * M))).filter (fun i => i.val < M))
      ((Finset.univ : Finset (Fin ((m + 1) * M))).filter (fun i => M ≤ i.val ∧ i.val < M + s)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  unfold ssrwPos
  rw [hpart, Finset.sum_union hdisj, add_sub_cancel_left]
  by_cases hmM : m * M = 0
  · have hleft : ((Finset.univ : Finset (Fin ((m + 1) * M))).filter (fun i => M ≤ i.val ∧ i.val < M + s)) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := i.isLt; omega
    have hright : ((Finset.univ : Finset (Fin (m * M))).filter (fun i => i.val < s)) = ∅ := by
      ext i; exact absurd i.isLt (by omega)
    rw [hleft, hright, Finset.sum_empty, Finset.sum_empty]
  · have hmMpos : 0 < m * M := Nat.pos_of_ne_zero hmM
    refine Finset.sum_nbij (fun i => if hi : i.val - M < m * M then ⟨i.val - M, hi⟩ else ⟨0, hmMpos⟩) ?_ ?_ ?_ ?_
    · intro i hi
      have hbd := (Finset.mem_filter.mp hi).2
      have hsub : i.val - M < m * M := by have := i.isLt; omega
      simp only [hsub, ↓reduceDIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro i₁ h1 i₂ h2 heq
      have h1b := (Finset.mem_filter.mp h1).2; have h2b := (Finset.mem_filter.mp h2).2
      have hs1 : i₁.val - M < m * M := by have := i₁.isLt; omega
      have hs2 : i₂.val - M < m * M := by have := i₂.isLt; omega
      simp only [hs1, hs2, ↓reduceDIte] at heq
      have hval : i₁.val - M = i₂.val - M := by simpa [Fin.ext_iff] using heq
      exact Fin.ext (by omega)
    · intro j hj
      have hjlt : M + j.val < (m + 1) * M := by have := j.isLt; omega
      have hs : (M + j.val) - M < m * M := by have := j.isLt; omega
      refine ⟨⟨M + j.val, hjlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := (Finset.mem_filter.mp hj).2; omega⟩, ?_⟩
      simp only [hs, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
    · intro i hi
      have hbd := (Finset.mem_filter.mp hi).2
      have hs : i.val - M < m * M := by have := i.isLt; omega
      simp only [hs, ↓reduceDIte]; exact congrArg ssrwStep (hw_ge i hbd.1)

private theorem ssrw_block_osc_bound_rj (K : ℕ) {M : ℕ} (hM : 1 ≤ M) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ssrwProb (K * M) (fun w => ∃ r < K, ∃ t ≤ M, Λ ≤ |(ssrwPos (r * M + t) w : ℝ) - (ssrwPos (r * M) w : ℝ)|) ≤
      (K : ℝ) * (6 * Real.exp (-(Λ ^ 2 / (18 * (M : ℝ))))) := by
  induction K with
  | zero =>
      simp only [Nat.cast_zero, zero_mul]
      have h0 : ssrwProb (0 * M) (fun w => ∃ r < 0, ∃ t ≤ M,
          Λ ≤ |(ssrwPos (r * M + t) w : ℝ) - (ssrwPos (r * M) w : ℝ)|) = 0 := by
        unfold ssrwProb; simp
      linarith only [h0]
  | succ K ih =>
      have hsplit : ssrwProb ((K + 1) * M)
          (fun w => ∃ r < K + 1, ∃ t ≤ M, Λ ≤ |(ssrwPos (r * M + t) w : ℝ) - (ssrwPos (r * M) w : ℝ)|) ≤
          ssrwProb ((K + 1) * M) (fun w => ∃ t ≤ M, Λ ≤ |(ssrwPos t w : ℝ)|) +
          ssrwProb ((K + 1) * M) (fun w => ∃ r < K, ∃ t ≤ M,
            Λ ≤ |(ssrwPos (M + (r * M + t)) w : ℝ) - (ssrwPos (M + r * M) w : ℝ)|) := by
        refine le_trans (ssrwProb_mono ((K + 1) * M) ?_) (ssrwProb_union_le ((K + 1) * M) _ _)
        intro w ⟨r, hr, t, ht, hge⟩
        cases r with
        | zero =>
            left; refine ⟨t, ht, ?_⟩
            simpa [ssrwPos_zero] using hge
        | succ r' =>
            right; refine ⟨r', by omega, t, ht, ?_⟩
            have h1 : (r' + 1) * M + t = M + (r' * M + t) := by ring
            have h2 : (r' + 1) * M = M + r' * M := by ring
            rwa [h1, h2] at hge
      have hite_eq : ∀ (P Q : Prop) {dP : Decidable P} {dQ : Decidable Q},
          (P ↔ Q) → (@ite ℝ P dP 1 0) = (@ite ℝ Q dQ 1 0) := by
        intro P Q _ _ h; by_cases p : P <;> by_cases q : Q <;> simp_all
      have hfirst : ssrwProb ((K + 1) * M) (fun w => ∃ t ≤ M, Λ ≤ |(ssrwPos t w : ℝ)|) =
          ssrwProb M (fun w₀ => ∃ t ≤ M, Λ ≤ |(ssrwPos t w₀ : ℝ)|) := by
        simp_rw [← ssrwExp_indicator]
        rw [ssrwExp_block_succ_rj K M]
        congr 1; funext w₀
        have hfeq : (fun w_rest : Fin (K * M) → Bool =>
            @ite ℝ (∃ t ≤ M, Λ ≤ |(ssrwPos t ((ssrwBlockHeadEquiv_rj K M).symm (w₀, w_rest)) : ℝ)|)
              (Classical.propDecidable _) 1 0) =
            fun _ => @ite ℝ (∃ t ≤ M, Λ ≤ |(ssrwPos t w₀ : ℝ)|) (Classical.propDecidable _) 1 0 := by
          funext w_rest; exact hite_eq _ _
            ⟨fun ⟨t, ht, hge⟩ => ⟨t, ht, by rwa [ssrwPos_blockHead_lt_rj w₀ w_rest ht] at hge⟩,
             fun ⟨t, ht, hge⟩ => ⟨t, ht, by rwa [ssrwPos_blockHead_lt_rj w₀ w_rest ht]⟩⟩
        rw [hfeq]; unfold ssrwExp
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
      have hsecond : ssrwProb ((K + 1) * M) (fun w => ∃ r < K, ∃ t ≤ M,
          Λ ≤ |(ssrwPos (M + (r * M + t)) w : ℝ) - (ssrwPos (M + r * M) w : ℝ)|) =
          ssrwProb (K * M) (fun w_rest => ∃ r < K, ∃ t ≤ M,
            Λ ≤ |(ssrwPos (r * M + t) w_rest : ℝ) - (ssrwPos (r * M) w_rest : ℝ)|) := by
        simp_rw [← ssrwExp_indicator]
        rw [ssrwExp_block_succ_rj K M]
        have hinner : ∀ w₀ : Fin M → Bool,
            ssrwExp (K * M) (fun w_rest =>
              @ite ℝ (∃ r < K, ∃ t ≤ M,
                Λ ≤ |(ssrwPos (M + (r * M + t)) ((ssrwBlockHeadEquiv_rj K M).symm (w₀, w_rest)) : ℝ) -
                     (ssrwPos (M + r * M) ((ssrwBlockHeadEquiv_rj K M).symm (w₀, w_rest)) : ℝ)|)
                (Classical.propDecidable _) 1 0) =
            ssrwExp (K * M) (fun w_rest =>
              @ite ℝ (∃ r < K, ∃ t ≤ M, Λ ≤ |(ssrwPos (r * M + t) w_rest : ℝ) - (ssrwPos (r * M) w_rest : ℝ)|)
                (Classical.propDecidable _) 1 0) := by
          intro w₀; congr 1; funext w_rest; apply hite_eq
          have hsub : ∀ r t,
              (ssrwPos (M + (r * M + t)) ((ssrwBlockHeadEquiv_rj K M).symm (w₀, w_rest)) : ℝ) -
                (ssrwPos (M + r * M) ((ssrwBlockHeadEquiv_rj K M).symm (w₀, w_rest)) : ℝ) =
              (ssrwPos (r * M + t) w_rest : ℝ) - (ssrwPos (r * M) w_rest : ℝ) := by
            intro r t
            have h1 := ssrwPos_blockHead_sub_rj w₀ w_rest (r * M + t)
            have h2 := ssrwPos_blockHead_sub_rj w₀ w_rest (r * M)
            have h1R : (ssrwPos (M + (r * M + t)) ((ssrwBlockHeadEquiv_rj K M).symm (w₀, w_rest)) : ℝ) -
                (ssrwPos M ((ssrwBlockHeadEquiv_rj K M).symm (w₀, w_rest)) : ℝ) = (ssrwPos (r * M + t) w_rest : ℝ) := by
              exact_mod_cast h1
            have h2R : (ssrwPos (M + r * M) ((ssrwBlockHeadEquiv_rj K M).symm (w₀, w_rest)) : ℝ) -
                (ssrwPos M ((ssrwBlockHeadEquiv_rj K M).symm (w₀, w_rest)) : ℝ) = (ssrwPos (r * M) w_rest : ℝ) := by
              exact_mod_cast h2
            linarith only [h1R, h2R]
          constructor <;> rintro ⟨r, hr, t, ht, hge⟩ <;> exact ⟨r, hr, t, ht, by simpa [hsub r t] using hge⟩
        have hconst : (fun w₀ : Fin M → Bool =>
            ssrwExp (K * M) (fun w_rest =>
              @ite ℝ (∃ r < K, ∃ t ≤ M,
                Λ ≤ |(ssrwPos (M + (r * M + t)) ((ssrwBlockHeadEquiv_rj K M).symm (w₀, w_rest)) : ℝ) -
                     (ssrwPos (M + r * M) ((ssrwBlockHeadEquiv_rj K M).symm (w₀, w_rest)) : ℝ)|)
                (Classical.propDecidable _) 1 0)) =
            fun _ => ssrwExp (K * M) (fun w_rest =>
              @ite ℝ (∃ r < K, ∃ t ≤ M, Λ ≤ |(ssrwPos (r * M + t) w_rest : ℝ) - (ssrwPos (r * M) w_rest : ℝ)|)
                (Classical.propDecidable _) 1 0) := funext hinner
        rw [hconst]; unfold ssrwExp
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
      have h1 := ssrw_etemadi_maximal hM hΛ
      rw [hfirst, hsecond] at hsplit
      push_cast; linarith only [hsplit, h1, ih]

private theorem exp_neg_le_two_div_sq_rj {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ 2 / y ^ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hy) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.mul_one] at hsum
  have hsq : y ^ 2 / 2 ≤ Real.exp y := by linarith only [hsum, hy]
  rw [Real.exp_neg, le_div_iff₀ (by positivity)]
  have hpos : 0 < Real.exp y := Real.exp_pos y
  have h1 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (le_of_lt hpos))
  rw [inv_mul_cancel₀ (ne_of_gt hpos)] at h1
  linarith only [h1]

/-- **Theorem 3.3 (`syrGrid_asymmetric_strip_bounds`) — Zero-Smoothing Syracuse Grid Bridge for `bmStripCDF`**:
For every `a > 0`, `b > 0`, `ε > 0`, and `K₀ : ℕ`, there exist `K ≥ max K₀ 1` and `d₀ ≥ 1`
such that for all `d ≥ d₀`, the i.i.d. Syracuse block-grid probability of staying inside
`[-a √(2 K d), b √(2 K d)]` lies within `ε` of `bmStripCDF a b`. -/
theorem syrGrid_asymmetric_strip_bounds {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (K₀ : ℕ) :
    ∃ K : ℕ, max K₀ 1 ≤ K ∧ ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      |syrGridProb K d (fun xs => ∀ r ∈ Finset.Icc 1 K,
          -(a * Real.sqrt ((K * (2 * d) : ℕ) : ℝ)) ≤ (xs.take r).sum ∧
          (xs.take r).sum ≤ b * Real.sqrt ((K * (2 * d) : ℕ) : ℝ)) - bmStripCDF a b| < ε := by
  obtain ⟨C_L, hCL_pos, hlind⟩ := lindeberg_coord_interval_swap
  set δ : ℝ := ε / 16
  have hδ : 0 < δ := by positivity
  set α : ℝ := δ ^ 2 / 18
  have hα : 0 < α := by positivity
  set K : ℕ := max (max K₀ 1) (⌈96 / (α ^ 2 * ε)⌉₊ + 2)
  have hK_ge : max K₀ 1 ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := le_trans (le_max_right K₀ 1) hK_ge
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (ssrw_asymmetric_strip_le_tendsto ha hb)) (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (ssrw_asymmetric_strip_le_tendsto (show 0 < a + δ by linarith)
    (show 0 < b + δ by linarith))) (ε / 4) (by positivity)
  set d₀ : ℕ := max (max (max N₁ N₂) 1) (⌈(4 * C_L * (K : ℝ) / ε) ^ 2⌉₊ + 2)
  have hd₀1 : 1 ≤ d₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨K, hK_ge, d₀, hd₀1, fun d hd => ?_⟩
  have hd1 : 1 ≤ d := le_trans hd₀1 hd
  set N : ℕ := K * (2 * d)
  set s : ℝ := Real.sqrt (N : ℝ)
  have hN1 : N₁ ≤ N := by
    have : N₁ ≤ d := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) (le_trans (le_max_left _ _) hd)
    dsimp only [N]; nlinarith
  have hN2 : N₂ ≤ N := by
    have : N₂ ≤ d := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) (le_trans (le_max_left _ _) hd)
    dsimp only [N]; nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by dsimp only [N]; nlinarith))
  set E : List ℝ → Prop := fun xs => ∀ r ∈ Finset.Icc 1 K, -(a * s) ≤ (xs.take r).sum ∧ (xs.take r).sum ≤ b * s
  -- 1. Zero-smoothing Lindeberg swap `< ε / 4`!
  have hlind_lt : |syrGridProb K d E - ssrwGridProb K d E| < ε / 4 := by
    have h1 := hlind hK1 hd1 (isCoordInterval_asymmetric_strip K (a * s) (b * s))
    have hd_gt : (4 * C_L * (K : ℝ) / ε) ^ 2 < (d : ℝ) := by
      have hle : ⌈(4 * C_L * (K : ℝ) / ε) ^ 2⌉₊ + 2 ≤ d := le_trans (le_max_right _ _) hd
      have hc := Nat.le_ceil ((4 * C_L * (K : ℝ) / ε) ^ 2)
      have hR : (⌈(4 * C_L * (K : ℝ) / ε) ^ 2⌉₊ : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hle
      linarith only [hc, hR]
    have hrt : 4 * C_L * (K : ℝ) / ε < Real.sqrt (d : ℝ) := by
      have := Real.sqrt_lt_sqrt (by positivity) hd_gt
      rwa [Real.sqrt_sq (by positivity)] at this
    have hrtd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd1)
    have h2 : C_L * (K : ℝ) / Real.sqrt (d : ℝ) < ε / 4 := by
      rw [div_lt_div_iff₀ hrtd_pos (by norm_num)]
      have hmul := (div_lt_iff₀ hε).mp hrt
      have hrew : ε * Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) * ε := mul_comm _ _
      linarith only [hmul, hrew]
    exact lt_of_le_of_lt h1 h2
  -- 2. Intra-block SSRW oscillation `< ε / 4`!
  have hosc_lt : ssrwProb N (fun w => ∃ r < K, ∃ t ≤ 2 * d,
      δ * s ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) < ε / 4 := by
    have hbd := ssrw_block_osc_bound_rj K (M := 2 * d) (by omega) (show 0 ≤ δ * s by positivity)
    have hratio : (δ * s) ^ 2 / (18 * ((2 * d : ℕ) : ℝ)) = α * (K : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      dsimp only [N, α]; have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hd_ne]
    rw [hratio] at hbd
    have h1 := exp_neg_le_two_div_sq_rj (mul_pos hα hK_pos)
    have h2 : (K : ℝ) * (6 * (2 / (α * (K : ℝ)) ^ 2)) = 12 / (α ^ 2 * (K : ℝ)) := by
      field_simp [ne_of_gt hα, ne_of_gt hK_pos]; ring
    have hK_gt : 48 / (α ^ 2 * ε) < (K : ℝ) := by
      have hle : ⌈96 / (α ^ 2 * ε)⌉₊ + 2 ≤ K := le_max_right _ _
      have hc := Nat.le_ceil (96 / (α ^ 2 * ε))
      have hR : (⌈96 / (α ^ 2 * ε)⌉₊ : ℝ) + 2 ≤ (K : ℝ) := by exact_mod_cast hle
      have hpos : 0 < 48 / (α ^ 2 * ε) := by positivity
      linarith only [hc, hR, hpos, show 96 / (α ^ 2 * ε) = 2 * (48 / (α ^ 2 * ε)) by ring]
    have h3 : 12 / (α ^ 2 * (K : ℝ)) < ε / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hmul := (div_lt_iff₀ (show 0 < α ^ 2 * ε by positivity)).mp hK_gt
      have hrew : ε * (α ^ 2 * (K : ℝ)) = (K : ℝ) * (α ^ 2 * ε) := by ring
      linarith only [hmul, hrew]
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 6)) (le_of_lt hK_pos)
    linarith only [hbd, h4, h2, h3]
  -- 3. Sandwich `ssrwGridProb K d E` between full-path SSRW strip probabilities!
  have hlo : ssrwProb N (fun w => ∀ k ≤ N, -(a * s) ≤ (ssrwPos k w : ℝ) ∧ (ssrwPos k w : ℝ) ≤ b * s) ≤
      ssrwGridProb K d E := by
    unfold ssrwGridProb; apply ssrwProb_mono; intro w hw r hr
    have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
    rw [ssrwBlocks_take_sum w hrK]
    exact hw (r * (2 * d)) (Nat.mul_le_mul_right (2 * d) hrK)
  have hhi : ssrwGridProb K d E ≤
      ssrwProb N (fun w => ∀ k ≤ N, -((a + δ) * s) ≤ (ssrwPos k w : ℝ) ∧ (ssrwPos k w : ℝ) ≤ (b + δ) * s) +
        ssrwProb N (fun w => ∃ r < K, ∃ t ≤ 2 * d,
          δ * s ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) := by
    unfold ssrwGridProb
    refine le_trans (ssrwProb_mono N ?_) (ssrwProb_union_le N _ _)
    intro w hw
    by_cases hosc : ∃ r < K, ∃ t ≤ 2 * d,
        δ * s ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|
    · exact Or.inr hosc
    · left; push Not at hosc; intro k hk
      by_cases hk0 : k < 2 * d
      · have h0 := abs_lt.mp (hosc 0 (by omega) k (le_of_lt hk0))
        simp only [zero_mul, zero_add, ssrwPos_zero, Int.cast_zero, sub_zero] at h0
        exact ⟨by linarith only [h0.1, mul_pos ha hs_pos, add_mul a δ s],
               by linarith only [h0.2, mul_pos hb hs_pos, add_mul b δ s]⟩
      · by_cases hkN : k = N
        · subst hkN
          have hKw := hw K (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩)
          rw [ssrwBlocks_take_sum w le_rfl] at hKw
          exact ⟨by linarith only [hKw.1, mul_pos hδ hs_pos, add_mul a δ s],
                 by linarith only [hKw.2, mul_pos hδ hs_pos, add_mul b δ s]⟩
        · set r : ℕ := k / (2 * d)
          have hr1 : 1 ≤ r := Nat.div_pos (not_lt.mp hk0) (by omega)
          have hrK : r < K := Nat.div_lt_of_lt_mul (by dsimp only [N] at hk hkN; rw [mul_comm]; omega)
          set t : ℕ := k % (2 * d)
          have ht_le : t ≤ 2 * d := le_of_lt (Nat.mod_lt k (by omega))
          have hkt : r * (2 * d) + t = k := by
            have := Nat.div_add_mod k (2 * d); dsimp only [r, t]; linarith
          have hosc_r := abs_lt.mp (by have := hosc r hrK t ht_le; rwa [hkt] at this)
          have hrw := hw r (Finset.mem_Icc.mpr ⟨hr1, le_of_lt hrK⟩)
          rw [ssrwBlocks_take_sum w (le_of_lt hrK)] at hrw
          exact ⟨by linarith only [hrw.1, hosc_r.1, add_mul a δ s],
                 by linarith only [hrw.2, hosc_r.2, add_mul b δ s]⟩
  have hb1 := abs_lt.mp (by have := hN₁ N hN1; rwa [Real.dist_eq] at this)
  have hb2 := abs_lt.mp (by have := hN₂ N hN2; rwa [Real.dist_eq] at this)
  have hlip1 := (bmStripCDF_lipschitz_left (le_of_lt ha) (by linarith : a ≤ a + δ) hb).2.2
  have hlip2 := (bmStripCDF_lipschitz_right (show 0 < a + δ by linarith) (le_of_lt hb) (by linarith : b ≤ b + δ)).2.2
  have htri := abs_lt.mp hlind_lt
  dsimp only [δ] at hlip1 hlip2
  exact abs_lt.mpr ⟨by linarith only [htri.1, hlo, hb1.1, hε],
    by linarith only [htri.2, hhi, hosc_lt, hb2.2, hlip1, hlip2, hε]⟩

/-- **Theorem 3.4 (`syrGrid_range_bounds`) — Zero-Smoothing Syracuse Grid Bridge for `bmRangeCDF`**:
For every `z > 0`, `ε > 0`, and `K₀ : ℕ`, there exist `K ≥ max K₀ 1` and `d₀ ≥ 1`
such that for all `d ≥ d₀`, the i.i.d. Syracuse block-grid probability that the oscillation range
stays `≤ z √(2 K d)` lies within `ε` of `bmRangeCDF z`. -/
theorem syrGrid_range_bounds {z ε : ℝ} (hz : 0 < z) (hε : 0 < ε) (K₀ : ℕ) :
    ∃ K : ℕ, max K₀ 1 ≤ K ∧ ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      |syrGridProb K d (fun xs => ∀ i ∈ Finset.Icc 0 K, ∀ j ∈ Finset.Icc 0 K,
          (xs.take i).sum - (xs.take j).sum ≤ z * Real.sqrt ((K * (2 * d) : ℕ) : ℝ)) - bmRangeCDF z| < ε := by
  obtain ⟨C_L, hCL_pos, hlind⟩ := lindeberg_coord_interval_swap
  obtain ⟨δ_uc, hδuc_pos, huc⟩ := bmRangeCDF_uniformContinuous (ε / 4) (by positivity)
  set δ : ℝ := δ_uc / 4
  have hδ : 0 < δ := by positivity
  set α : ℝ := δ ^ 2 / 18
  have hα : 0 < α := by positivity
  set K : ℕ := max (max K₀ 1) (⌈96 / (α ^ 2 * ε)⌉₊ + 2)
  have hK_ge : max K₀ 1 ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := le_trans (le_max_right K₀ 1) hK_ge
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (ssrw_range_tendsto hz)) (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (ssrw_range_tendsto (show 0 < z + 2 * δ by linarith))) (ε / 4) (by positivity)
  set d₀ : ℕ := max (max (max N₁ N₂) 1) (⌈(4 * C_L * (K : ℝ) / ε) ^ 2⌉₊ + 2)
  have hd₀1 : 1 ≤ d₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨K, hK_ge, d₀, hd₀1, fun d hd => ?_⟩
  have hd1 : 1 ≤ d := le_trans hd₀1 hd
  set N : ℕ := K * (2 * d)
  set s : ℝ := Real.sqrt (N : ℝ)
  have hN1 : N₁ ≤ N := by
    have : N₁ ≤ d := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) (le_trans (le_max_left _ _) hd)
    dsimp only [N]; nlinarith
  have hN2 : N₂ ≤ N := by
    have : N₂ ≤ d := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) (le_trans (le_max_left _ _) hd)
    dsimp only [N]; nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by dsimp only [N]; nlinarith))
  set E : List ℝ → Prop := fun xs => ∀ i ∈ Finset.Icc 0 K, ∀ j ∈ Finset.Icc 0 K,
    (xs.take i).sum - (xs.take j).sum ≤ z * s
  -- 1. Zero-smoothing Lindeberg swap `< ε / 4`!
  have hlind_lt : |syrGridProb K d E - ssrwGridProb K d E| < ε / 4 := by
    have h1 := hlind hK1 hd1 (isCoordInterval_range K (z * s))
    have hd_gt : (4 * C_L * (K : ℝ) / ε) ^ 2 < (d : ℝ) := by
      have hle : ⌈(4 * C_L * (K : ℝ) / ε) ^ 2⌉₊ + 2 ≤ d := le_trans (le_max_right _ _) hd
      have hc := Nat.le_ceil ((4 * C_L * (K : ℝ) / ε) ^ 2)
      have hR : (⌈(4 * C_L * (K : ℝ) / ε) ^ 2⌉₊ : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hle
      linarith only [hc, hR]
    have hrt : 4 * C_L * (K : ℝ) / ε < Real.sqrt (d : ℝ) := by
      have := Real.sqrt_lt_sqrt (by positivity) hd_gt
      rwa [Real.sqrt_sq (by positivity)] at this
    have hrtd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd1)
    have h2 : C_L * (K : ℝ) / Real.sqrt (d : ℝ) < ε / 4 := by
      rw [div_lt_div_iff₀ hrtd_pos (by norm_num)]
      have hmul := (div_lt_iff₀ hε).mp hrt
      have hrew : ε * Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) * ε := mul_comm _ _
      linarith only [hmul, hrew]
    exact lt_of_le_of_lt h1 h2
  -- 2. Intra-block SSRW oscillation `< ε / 4`!
  have hosc_lt : ssrwProb N (fun w => ∃ r < K, ∃ t ≤ 2 * d,
      δ * s ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) < ε / 4 := by
    have hbd := ssrw_block_osc_bound_rj K (M := 2 * d) (by omega) (show 0 ≤ δ * s by positivity)
    have hratio : (δ * s) ^ 2 / (18 * ((2 * d : ℕ) : ℝ)) = α * (K : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      dsimp only [N, α]; have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hd_ne]
    rw [hratio] at hbd
    have h1 := exp_neg_le_two_div_sq_rj (mul_pos hα hK_pos)
    have h2 : (K : ℝ) * (6 * (2 / (α * (K : ℝ)) ^ 2)) = 12 / (α ^ 2 * (K : ℝ)) := by
      field_simp [ne_of_gt hα, ne_of_gt hK_pos]; ring
    have hK_gt : 48 / (α ^ 2 * ε) < (K : ℝ) := by
      have hle : ⌈96 / (α ^ 2 * ε)⌉₊ + 2 ≤ K := le_max_right _ _
      have hc := Nat.le_ceil (96 / (α ^ 2 * ε))
      have hR : (⌈96 / (α ^ 2 * ε)⌉₊ : ℝ) + 2 ≤ (K : ℝ) := by exact_mod_cast hle
      have hpos : 0 < 48 / (α ^ 2 * ε) := by positivity
      linarith only [hc, hR, hpos, show 96 / (α ^ 2 * ε) = 2 * (48 / (α ^ 2 * ε)) by ring]
    have h3 : 12 / (α ^ 2 * (K : ℝ)) < ε / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hmul := (div_lt_iff₀ (show 0 < α ^ 2 * ε by positivity)).mp hK_gt
      have hrew : ε * (α ^ 2 * (K : ℝ)) = (K : ℝ) * (α ^ 2 * ε) := by ring
      linarith only [hmul, hrew]
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 6)) (le_of_lt hK_pos)
    linarith only [hbd, h4, h2, h3]
  -- 3. Sandwich `ssrwGridProb K d E` between full-path SSRW range probabilities!
  have hlo : ssrwProb N (fun w => ∀ i ≤ N, ∀ j ≤ N, (ssrwPos i w : ℝ) - (ssrwPos j w : ℝ) ≤ z * s) ≤
      ssrwGridProb K d E := by
    unfold ssrwGridProb; apply ssrwProb_mono; intro w hw i hi j hj
    have hiK : i ≤ K := (Finset.mem_Icc.mp hi).2
    have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
    rw [ssrwBlocks_take_sum w hiK, ssrwBlocks_take_sum w hjK]
    exact hw (i * (2 * d)) (Nat.mul_le_mul_right (2 * d) hiK)
      (j * (2 * d)) (Nat.mul_le_mul_right (2 * d) hjK)
  have hhi : ssrwGridProb K d E ≤
      ssrwProb N (fun w => ∀ i ≤ N, ∀ j ≤ N, (ssrwPos i w : ℝ) - (ssrwPos j w : ℝ) ≤ (z + 2 * δ) * s) +
        ssrwProb N (fun w => ∃ r < K, ∃ t ≤ 2 * d,
          δ * s ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) := by
    unfold ssrwGridProb
    refine le_trans (ssrwProb_mono N ?_) (ssrwProb_union_le N _ _)
    intro w hw
    by_cases hosc : ∃ r < K, ∃ t ≤ 2 * d,
        δ * s ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|
    · exact Or.inr hosc
    · left; push Not at hosc
      have hsnap : ∀ k ≤ N, ∃ r ∈ Finset.Icc 0 K, |(ssrwPos k w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)| < δ * s := by
        intro k hk
        by_cases hkN : k = N
        · subst hkN
          refine ⟨K, Finset.mem_Icc.mpr ⟨Nat.zero_le K, le_rfl⟩, ?_⟩
          rw [sub_self, abs_zero]; exact mul_pos hδ hs_pos
        · set r : ℕ := k / (2 * d)
          have hrK : r < K := Nat.div_lt_of_lt_mul (by dsimp only [N] at hk hkN; rw [mul_comm]; omega)
          set t : ℕ := k % (2 * d)
          have ht_le : t ≤ 2 * d := le_of_lt (Nat.mod_lt k (by omega))
          have hkt : r * (2 * d) + t = k := by
            have := Nat.div_add_mod k (2 * d); dsimp only [r, t]; linarith
          refine ⟨r, Finset.mem_Icc.mpr ⟨Nat.zero_le r, le_of_lt hrK⟩, ?_⟩
          have := hosc r hrK t ht_le; rwa [hkt] at this
      intro i hi j hj
      rcases hsnap i hi with ⟨ri, hri, hdi⟩
      rcases hsnap j hj with ⟨rj, hrj, hdj⟩
      have hrij := hw ri hri rj hrj
      rw [ssrwBlocks_take_sum w (Finset.mem_Icc.mp hri).2,
        ssrwBlocks_take_sum w (Finset.mem_Icc.mp hrj).2] at hrij
      have hi_bd := (abs_lt.mp hdi).2
      have hj_bd := (abs_lt.mp hdj).1
      linarith only [hrij, hi_bd, hj_bd, add_mul z (2 * δ) s]
  have hb1 := abs_lt.mp (by have := hN₁ N hN1; rwa [Real.dist_eq] at this)
  have hb2 := abs_lt.mp (by have := hN₂ N hN2; rwa [Real.dist_eq] at this)
  have hcont := abs_lt.mp (huc z (le_of_lt hz) (z + 2 * δ) (by linarith) (by
    rw [show (z + 2 * δ) - z = 2 * δ by ring, abs_of_pos (by positivity)]
    dsimp only [δ]; linarith only [hδuc_pos]))
  have htri := abs_lt.mp hlind_lt
  exact abs_lt.mpr ⟨by linarith only [htri.1, hlo, hb1.1, hε],
    by linarith only [htri.2, hhi, hosc_lt, hb2.2, hcont.2, hε]⟩

end CoordIntervalAndGridBridge


/-! ## §4. Unconditional Syracuse, Compressed, & Standard Collatz Asymmetric Strip & Feller Range Laws

Proves all six unconditional Brownian asymmetric-strip (`bmStripCDF a b`) and Feller oscillation-range
(`bmRangeCDF z`) functional limit theorems across:
- **Syracuse (`oddIcc X`, `0 < c < 1 / log(4/3)`)**: `syracuse_asymmetric_strip_clt`, `syracuse_range_clt`;
- **Compressed Collatz (`probIcc X`, `0 < c_T < 2 / log(4/3)`)**: `compressed_asymmetric_strip_clt`, `compressed_range_clt`;
- **Standard Collatz (`probIcc X`, `0 < c_C < 3 / log(4/3)`)**: `standard_asymmetric_strip_clt`, `standard_range_clt`. -/

section UnconditionalCollatzStripAndRangeLaws

open scoped Classical

private noncomputable def syrWalkVal_rj (X j N : ℕ) : ℝ :=
  (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ))

private theorem log_two_pos_rj : 0 < Real.log 2 := Real.log_pos (by norm_num)
private theorem log_three_pos_rj : 0 < Real.log 3 := Real.log_pos (by norm_num)
private theorem log_six_pos_rj : 0 < Real.log 6 := Real.log_pos (by norm_num)
private theorem log_four_thirds_pos_rj : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)

private theorem floor_div_log_mul_log_rj {X : ℕ} (hX : 2 ≤ X) (j : ℕ) :
    ⌊((j : ℝ) / Real.log (X : ℝ)) * Real.log (X : ℝ)⌋₊ = j := by
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  rw [div_mul_cancel₀ _ (ne_of_gt hL), Nat.floor_natCast]

private theorem probOddIcc_union_le_rj (X : ℕ) (P Q : ℕ → Prop) :
    probOddIcc X (fun N => P N ∨ Q N) ≤ probOddIcc X P + probOddIcc X Q := by
  unfold probOddIcc; rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : @Finset.filter ℕ (fun N => P N ∨ Q N) (Classical.decPred _) (oddIcc X) ⊆
      @Finset.filter ℕ P (Classical.decPred _) (oddIcc X) ∪
      @Finset.filter ℕ Q (Classical.decPred _) (oddIcc X) := by
    intro N hN
    rcases (@Finset.mem_filter ℕ (fun N => P N ∨ Q N) (Classical.decPred _) (oddIcc X) N).mp hN with ⟨hm, hPQ⟩
    rcases hPQ with hP | hQ
    · exact Finset.mem_union_left _ ((@Finset.mem_filter ℕ P (Classical.decPred _) (oddIcc X) N).mpr ⟨hm, hP⟩)
    · exact Finset.mem_union_right _ ((@Finset.mem_filter ℕ Q (Classical.decPred _) (oddIcc X) N).mpr ⟨hm, hQ⟩)
  have hnat : (@Finset.filter ℕ (fun N => P N ∨ Q N) (Classical.decPred _) (oddIcc X)).card ≤
      (@Finset.filter ℕ P (Classical.decPred _) (oddIcc X)).card +
      (@Finset.filter ℕ Q (Classical.decPred _) (oddIcc X)).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  exact_mod_cast hnat

private theorem syracuseIncrements_replicate_take_sum_nat_rj :
    ∀ (K d j N : ℕ), j ≤ K →
      ((syracuseIncrements (List.replicate K d) N).take j).sum = (syracuseVals (j * d) N).sum
  | 0, _, j, N, hj => by
      have hj0 : j = 0 := by omega
      subst hj0; simp [syracuseVals]
  | K + 1, d, j, N, hj => by
      rw [List.replicate_succ, syracuseIncrements]
      cases j with
      | zero => simp [syracuseVals]
      | succ j' =>
          simp only [List.take_succ_cons, List.sum_cons]
          rw [syracuseIncrements_replicate_take_sum_nat_rj K d j' (syracuseIter d N) (by omega),
            ← syracuseVals_sum_add d (j' * d) N]
          congr 2; ring

private theorem syracuseIncrements_replicate_length_rj :
    ∀ (K d N : ℕ), (syracuseIncrements (List.replicate K d) N).length = K
  | 0, _, _ => rfl
  | K + 1, d, N => by
      rw [List.replicate_succ, syracuseIncrements, List.length_cons,
        syracuseIncrements_replicate_length_rj K d (syracuseIter d N)]

private theorem syracuseIncrements_replicate_take_sum_rj (K d j N : ℕ) (hj : j ≤ K) :
    (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take j).sum =
      2 * ((j * d : ℕ) : ℝ) - ((syracuseVals (j * d) N).sum : ℝ) := by
  rw [← List.map_take]
  have hsum_map : ∀ (xs : List ℕ),
      (xs.map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).sum =
        (xs.length : ℝ) * (2 * (d : ℝ)) - (xs.sum : ℝ) := by
    intro xs; induction xs with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
  rw [hsum_map, List.length_take, syracuseIncrements_replicate_length_rj, Nat.min_eq_left hj,
    syracuseIncrements_replicate_take_sum_nat_rj K d j N hj]
  push_cast; ring

private theorem probOddIcc_log_walk_sup_diff_rj {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      probOddIcc X (fun N =>
        ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          δ < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_rj X j N|) < ε := by
  obtain ⟨K_log, hK_pos, hlog⟩ := probOddIcc_log_orbit_approx 1 le_rfl hc0 hc1
  set ε_c : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hεc_pos : 0 < ε_c := by
    dsimp only [ε_c]; have := (lt_div_iff₀ log_four_thirds_pos_rj).mp hc1; linarith
  set κ : ℝ := Real.sqrt 2 * Real.log 2
  have hκ_pos : 0 < κ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) log_two_pos_rj
  set L_thr : ℝ := max (max 4 (2 * K_log / ε)) ((2 / (δ * κ)) ^ 2)
  set X₀ : ℕ := ⌈Real.exp L_thr⌉₊ + 2
  refine ⟨X₀, by omega, fun {X} hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hL_ge : L_thr ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge))
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hrpow_le1 : (X : ℝ) ^ (-(ε_c / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX_ge1 (by linarith)
  have hinv_le_δ : (X : ℝ) ^ (-(ε_c / 4)) / (κ * Real.sqrt (Real.log (X : ℝ))) ≤ δ := by
    have hsq : (2 / (δ * κ)) ^ 2 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hL_ge
    have hrt : 2 / (δ * κ) ≤ Real.sqrt (Real.log (X : ℝ)) := by
      have := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (by positivity)] at this
    have h1 : 1 ≤ δ * (κ * Real.sqrt (Real.log (X : ℝ))) := by
      have h2 := (div_le_iff₀ (show 0 < δ * κ by positivity)).mp hrt
      nlinarith only [h2, hδ, hκ_pos]
    rw [div_le_iff₀ (mul_pos hκ_pos (Real.sqrt_pos.mpr hL_pos))]
    linarith only [hrpow_le1, h1]
  have hsub : probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
        δ < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_rj X j N|) ≤
      probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
        (X : ℝ) ^ (-(ε_c / 4)) <
          Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
    apply probOddIcc_mono; intro N hN ⟨j, hjm, hgt⟩
    have hodd : Odd N := (Finset.mem_filter.mp hN).2
    refine ⟨j, hjm, ?_⟩
    set Δ : ℝ := Real.log (syracuseIter j N : ℝ) -
      (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
    have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; linarith [log_syracuseIter_ge_linear (k := j) hodd]
    have hdiff_eq : syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_rj X j N =
        Δ / (κ * Real.sqrt (Real.log (X : ℝ))) := by
      unfold syrLogProcess syrWalkVal_rj
      rw [floor_div_log_mul_log_rj hX2 j]
      have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have hrt2 : Real.sqrt (2 * Real.log (X : ℝ)) = Real.sqrt 2 * Real.sqrt (Real.log (X : ℝ)) :=
        Real.sqrt_mul (by norm_num) _
      dsimp only [Δ, κ]; rw [hlog43, hrt2]
      have hne1 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hne2 : Real.log 2 ≠ 0 := ne_of_gt log_two_pos_rj
      have hne3 : Real.sqrt (Real.log (X : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL_pos)
      field_simp [hne1, hne2, hne3]; ring
    rw [hdiff_eq, abs_of_nonneg (div_nonneg hΔ_nn (by positivity))] at hgt
    have h1 : (X : ℝ) ^ (-(ε_c / 4)) / (κ * Real.sqrt (Real.log (X : ℝ))) < Δ / (κ * Real.sqrt (Real.log (X : ℝ))) :=
      lt_of_le_of_lt hinv_le_δ hgt
    exact (div_lt_div_iff_of_pos_right (mul_pos hκ_pos (Real.sqrt_pos.mpr hL_pos))).mp h1
  have hbd := hlog hX2 le_rfl
  have hrpow_inv : (Real.log (X : ℝ)) ^ (-(1 : ℝ)) = 1 / Real.log (X : ℝ) := by
    rw [Real.rpow_neg_one, one_div]
  have hlt_ε : K_log * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) < ε := by
    rw [hrpow_inv, mul_one_div, div_lt_iff₀ hL_pos]
    have h1 : 2 * K_log / ε ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge)
    have h2 := (div_le_iff₀ hε).mp h1
    linarith only [h2, hK_pos, mul_comm (Real.log (X : ℝ)) ε]
  have hbd' : probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
      (X : ℝ) ^ (-(ε_c / 4)) <
        Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
      K_log * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) := by simpa only [Nat.cast_one] using hbd
  linarith only [hsub, hbd', hlt_ε]

private theorem syr_grid_to_ssrw_grid_rj {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let d := ⌊(c / (K : ℝ)) * Real.log (X : ℝ)⌋₊
      1 ≤ d ∧ K * d ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧
        ⌊c * Real.log (X : ℝ)⌋₊ - K * d ≤ d ∧
        ∀ {E : List ℝ → Prop}, IsCoordInterval K E →
          |probOddIcc X (fun N => E ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) -
            ssrwGridProb K d E| < ε := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set ε_c : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hεc_pos : 0 < ε_c := by
    dsimp only [ε_c]; have := (lt_div_iff₀ log_four_thirds_pos_rj).mp hc1; linarith
  have htvBeta_pos : 0 < tvBeta := div_pos (by norm_num) log_two_pos_rj
  set ρ : ℝ := min ((2 / 5 : ℝ) * tvBeta) (c / (4 * (K : ℝ)))
  have hρ_pos : 0 < ρ := lt_min (mul_pos (by norm_num) htvBeta_pos) (by positivity)
  have hρ_le : ρ ≤ (2 / 5 : ℝ) * tvBeta := min_le_left _ _
  have hρ_le_c : ρ ≤ c / (4 * (K : ℝ)) := min_le_right _ _
  obtain ⟨D_1, L_0, C_dyn, hD1_pos, hL0_400, hCdyn_pos, htv⟩ := tv_donsker_increments 1 le_rfl hρ_pos hρ_le
  obtain ⟨C_L, hCL_pos, hlind⟩ := lindeberg_coord_interval_swap
  set K_sh : ℕ := ⌈Real.log (16 / ε) / Real.log 2⌉₊ + 2
  have h2Ksh_gt : 16 / ε < (2 : ℝ) ^ K_sh := by
    have h1 : Real.log (16 / ε) / Real.log 2 < (K_sh : ℝ) := by
      have hc := Nat.le_ceil (Real.log (16 / ε) / Real.log 2)
      have h2 : (⌈Real.log (16 / ε) / Real.log 2⌉₊ : ℝ) + 1 ≤ (K_sh : ℝ) := by
        exact_mod_cast (show ⌈Real.log (16 / ε) / Real.log 2⌉₊ + 1 ≤ K_sh by omega)
      linarith only [hc, h2]
    have h2 := Real.exp_lt_exp.mpr ((div_lt_iff₀ log_two_pos_rj).mp h1)
    rwa [Real.exp_log (by positivity), ← Real.log_pow, Real.exp_log (by positivity)] at h2
  set M_sh : ℝ := ((K_sh : ℝ) + 2) * Real.log 2
  set L_thr : ℝ := max (max (max (max (2 * (K : ℝ) * ((K : ℝ) + 2) / c) (2 * L_0 / ε_c))
    (8 * (K : ℝ) * C_dyn / (ε * ε_c) + 4))
    (max (8 * M_sh / ε_c + 4) ((16 * (K : ℝ) * D_1 / ε_c) ^ 4 + 4)))
    ((2 * (K : ℝ) / c) * ((4 * C_L * (K : ℝ) / ε) ^ 2 + 4))
  set X₀ : ℕ := max (⌈Real.exp L_thr⌉₊ + 2) (4 * 2 ^ K_sh + 4)
  refine ⟨X₀, by omega, fun {X} hX => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX_ge_sh : 4 * 2 ^ K_sh + 4 ≤ X := le_trans (le_max_right _ _) hX
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L_thr ≤ L := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_left _ _) hX)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_ge4 : 4 ≤ L := by
    have h1 : 8 * M_sh / ε_c + 4 ≤ L_thr :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hMnn : 0 ≤ M_sh := by dsimp only [M_sh]; have := log_two_pos_rj; positivity
    linarith only [h1, hL_ge, show 0 ≤ 8 * M_sh / ε_c by positivity]
  have hL_pos : 0 < L := by linarith only [hL_ge4]
  set d : ℕ := ⌊(c / (K : ℝ)) * L⌋₊
  have hcKL_ge : 2 * ((K : ℝ) + 2) ≤ (c / (K : ℝ)) * L := by
    have h1 : 2 * (K : ℝ) * ((K : ℝ) + 2) / c ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hL_ge
    have h2 := (div_le_iff₀ hc0).mp h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hK_pos]; nlinarith only [h2, hK_pos]
  have hd_ge_half : (c / (2 * (K : ℝ))) * L ≤ (d : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
    have h1 : 2 ≤ (c / (K : ℝ)) * L := by linarith only [hcKL_ge, hK_pos]
    have hhalf : (c / (2 * (K : ℝ))) * L = ((c / (K : ℝ)) * L) / 2 := by ring
    dsimp only [d]; linarith only [hlt, h1, hhalf]
  have hd_geK : K + 1 ≤ d := by
    have h1 : ((K + 1 : ℕ) : ℝ) ≤ (c / (K : ℝ)) * L - 1 := by push_cast; linarith only [hcKL_ge, hK_pos]
    have hlt := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
    have h2 : ((K + 1 : ℕ) : ℝ) < (d : ℝ) + 1 := by dsimp only [d]; linarith only [h1, hlt]
    have : K + 1 < d + 1 := by exact_mod_cast h2
    omega
  have hd1 : 1 ≤ d := by omega
  have hKd_le : K * d ≤ ⌊c * L⌋₊ := by
    have h1 : ((K * d : ℕ) : ℝ) ≤ c * L := by
      rw [Nat.cast_mul]
      have h2 := Nat.floor_le (show 0 ≤ (c / (K : ℝ)) * L by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hK_pos)
      have hrew : (K : ℝ) * ((c / (K : ℝ)) * L) = c * L := by field_simp [ne_of_gt hK_pos]
      dsimp only [d]; linarith only [h3, hrew]
    exact Nat.le_floor h1
  have htail_le : ⌊c * L⌋₊ - K * d ≤ d := by
    have h1 : c * L - (K : ℝ) < ((K * d : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      have h2 := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
      have h3 := mul_lt_mul_of_pos_left h2 hK_pos
      have hrew : (K : ℝ) * ((c / (K : ℝ)) * L) = c * L := by field_simp [ne_of_gt hK_pos]
      dsimp only [d]; linarith only [h3, hrew]
    have hfl : (⌊c * L⌋₊ : ℝ) ≤ c * L := Nat.floor_le (by positivity)
    have hlt : (⌊c * L⌋₊ : ℝ) < ((K * d + K : ℕ) : ℝ) := by push_cast at h1 ⊢; linarith only [h1, hfl]
    have hnat : ⌊c * L⌋₊ < K * d + K := by exact_mod_cast hlt
    omega
  refine ⟨hd1, hKd_le, htail_le, fun {E} hE => ?_⟩
  set L_end : ℝ := (ε_c / 2) * L
  have hLend_ge_L0 : L_0 ≤ L_end := by
    have h1 : 2 * L_0 / ε_c ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hL_ge
    have h2 := (div_le_iff₀ hεc_pos).mp h1
    dsimp only [L_end]; linarith only [h2]
  have htv_err_lt : (K : ℝ) * C_dyn * L_end ^ (-(1 : ℝ)) < ε / 4 := by
    have hLend_pos : 0 < L_end := by dsimp only [L_end]; positivity
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hLend_pos]
    have h1 : 8 * (K : ℝ) * C_dyn / (ε * ε_c) + 4 ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hL_ge
    have h2 : 8 * (K : ℝ) * C_dyn / (ε * ε_c) < L := by linarith only [h1]
    have h3 := (div_lt_iff₀ (mul_pos hε hεc_pos)).mp h2
    dsimp only [L_end]; nlinarith only [h3]
  have hshells : ∀ k < K_sh,
      |probDyadicOddMod3 (X / 2 ^ k) 0 0
          (fun N => E ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) -
        syrGridProb K d E| ≤ (K : ℝ) * C_dyn * L_end ^ (-(1 : ℝ)) := by
    intro k hk
    set Xk : ℕ := X / 2 ^ k
    have h2k_le : 2 ^ k ≤ 2 ^ K_sh := Nat.pow_le_pow_right (by decide) (le_of_lt hk)
    have hXk_ge : 4 ≤ Xk := by
      dsimp only [Xk]; rw [Nat.le_div_iff_mul_le (by positivity)]
      calc 4 * 2 ^ k ≤ 4 * 2 ^ K_sh := Nat.mul_le_mul_left 4 h2k_le
        _ ≤ X := by omega
    have hXk_le : (Xk : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (Nat.div_le_self X (2 ^ k))
    have hlogXk_le : Real.log (Xk : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast (show 0 < Xk by omega)) hXk_le
    have hlogXk_ge : L - M_sh ≤ Real.log (Xk : ℝ) := by
      have hX_le : (X : ℝ) ≤ ((Xk : ℝ) + 1) * (2 : ℝ) ^ k := by
        have hnat : X < (Xk + 1) * 2 ^ k := by
          dsimp only [Xk]; rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ X (by positivity)
        exact_mod_cast le_of_lt hnat
      have h1 : (X : ℝ) ≤ 2 * (Xk : ℝ) * (2 : ℝ) ^ K_sh := by
        have hXk1 : (1 : ℝ) ≤ (Xk : ℝ) := by exact_mod_cast (show 1 ≤ Xk by omega)
        have h2p : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K_sh := by exact_mod_cast h2k_le
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        nlinarith only [hX_le, hXk1, h2p, h2k_pos]
      have hlog1 := Real.log_le_log hX_pos h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog1
      dsimp only [M_sh, L]; linarith only [hlog1, log_two_pos_rj]
    have hMsh_le : M_sh ≤ (ε_c / 4) * L := by
      have h1 : 8 * M_sh / ε_c + 4 ≤ L :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hL_ge
      have h2 := (div_le_iff₀ hεc_pos).mp (show 8 * M_sh / ε_c ≤ L by linarith only [h1])
      have hMnn : 0 ≤ M_sh := by dsimp only [M_sh]; have := log_two_pos_rj; positivity
      linarith only [h2, hMnn, mul_comm L ε_c]
    have hsqrt_le : (K : ℝ) * D_1 * Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤ (ε_c / 4) * L := by
      have hlogXk_pos : 0 < Real.log (Xk : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Xk by omega))
      have hlog_le_2rt : Real.log L ≤ 2 * Real.sqrt L := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
        have h2 : Real.log L = 2 * Real.log (Real.sqrt L) := by
          calc Real.log L = Real.log (Real.sqrt L ^ 2) := by rw [Real.sq_sqrt (le_of_lt hL_pos)]
            _ = 2 * Real.log (Real.sqrt L) := by rw [Real.log_pow]; norm_num
        linarith only [h1, h2]
      have hprod_le : Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ)) ≤ 2 * L * Real.sqrt L := by
        have hloglog : Real.log (Real.log (Xk : ℝ)) ≤ Real.log L := Real.log_le_log hlogXk_pos hlogXk_le
        have h1 : Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ)) ≤ Real.log (Xk : ℝ) * (2 * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left (le_trans hloglog hlog_le_2rt) (le_of_lt hlogXk_pos)
        have h2 : Real.log (Xk : ℝ) * (2 * Real.sqrt L) ≤ L * (2 * Real.sqrt L) :=
          mul_le_mul_of_nonneg_right hlogXk_le (by positivity)
        linarith only [h1, h2]
      have hrt4 : 16 * (K : ℝ) * D_1 / ε_c ≤ Real.sqrt (Real.sqrt L) := by
        have h1 : (16 * (K : ℝ) * D_1 / ε_c) ^ 4 ≤ L := by
          have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hL_ge
          linarith only [this]
        have h2 := Real.sqrt_le_sqrt h1
        have hsq1 : Real.sqrt ((16 * (K : ℝ) * D_1 / ε_c) ^ 4) = (16 * (K : ℝ) * D_1 / ε_c) ^ 2 := by
          rw [show (16 * (K : ℝ) * D_1 / ε_c) ^ 4 = ((16 * (K : ℝ) * D_1 / ε_c) ^ 2) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
        rw [hsq1] at h2
        have h3 := Real.sqrt_le_sqrt h2
        rwa [Real.sqrt_sq (by positivity)] at h3
      have hsq_goal : ((K : ℝ) * D_1 * Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ)))) ^ 2 ≤ ((ε_c / 4) * L) ^ 2 := by
        have hnonneg : 0 ≤ Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ)) := by
          have h1 : (1 : ℝ) ≤ Real.log (Xk : ℝ) := by
            have hexp : Real.exp 1 ≤ (Xk : ℝ) := by
              have h4 : (4 : ℝ) ≤ (Xk : ℝ) := by exact_mod_cast hXk_ge
              linarith [Real.exp_one_lt_d9]
            have := Real.log_le_log (Real.exp_pos 1) hexp; rwa [Real.log_exp] at this
          exact mul_nonneg (le_of_lt hlogXk_pos) (Real.log_nonneg h1)
        rw [mul_pow, Real.sq_sqrt hnonneg]
        have h4 : 16 * (K : ℝ) * D_1 ≤ ε_c * Real.sqrt (Real.sqrt L) := by
          have := (div_le_iff₀ hεc_pos).mp hrt4; linarith only [this, mul_comm (Real.sqrt (Real.sqrt L)) ε_c]
        have h4sq : (16 * (K : ℝ) * D_1) ^ 2 ≤ (ε_c * Real.sqrt (Real.sqrt L)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h4 2
        have hrhs : (ε_c * Real.sqrt (Real.sqrt L)) ^ 2 = ε_c ^ 2 * Real.sqrt L := by
          rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg L)]
        rw [hrhs] at h4sq
        have hmul := mul_le_mul_of_nonneg_right h4sq (show 0 ≤ L * Real.sqrt L by positivity)
        have hL2 : Real.sqrt L * (L * Real.sqrt L) = L ^ 2 := by
          calc Real.sqrt L * (L * Real.sqrt L) = L * (Real.sqrt L * Real.sqrt L) := by ring
            _ = L * L := by rw [Real.mul_self_sqrt (le_of_lt hL_pos)]
            _ = L ^ 2 := by ring
        have hstep1 : ((K : ℝ) * D_1) ^ 2 * (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤
            ((K : ℝ) * D_1) ^ 2 * (2 * L * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
        have h256 : (16 * (K : ℝ) * D_1) ^ 2 * (L * Real.sqrt L) =
            256 * (((K : ℝ) * D_1) ^ 2 * (L * Real.sqrt L)) := by ring
        have hεsq : ε_c ^ 2 * Real.sqrt L * (L * Real.sqrt L) = 16 * ((ε_c / 4) * L) ^ 2 := by
          rw [mul_assoc, hL2]; ring
        have hstep2 : 256 * (((K : ℝ) * D_1) ^ 2 * (L * Real.sqrt L)) ≤ 16 * ((ε_c / 4) * L) ^ 2 := by
          rw [← h256, ← hεsq]; exact hmul
        have hstep1' : ((K : ℝ) * D_1) ^ 2 * (2 * L * Real.sqrt L) =
            2 * (((K : ℝ) * D_1) ^ 2 * (L * Real.sqrt L)) := by ring
        have hnn_term : 0 ≤ ((K : ℝ) * D_1) ^ 2 * (L * Real.sqrt L) := by positivity
        linarith only [hstep1, hstep1', hstep2, hnn_term]
      have h1 := Real.sqrt_le_sqrt hsq_goal
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
    have hslack : L_end + ((List.replicate K d).sum : ℝ) * Real.log (4 / 3 : ℝ) +
        ((List.replicate K d).length : ℝ) * D_1 * Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤
        Real.log (Xk : ℝ) := by
      simp only [List.sum_replicate, smul_eq_mul, List.length_replicate]
      have hKd_R : ((K * d : ℕ) : ℝ) ≤ c * L := by
        rw [Nat.cast_mul]
        have h2 := Nat.floor_le (show 0 ≤ (c / (K : ℝ)) * L by positivity)
        have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hK_pos)
        have hrew : (K : ℝ) * ((c / (K : ℝ)) * L) = c * L := by field_simp [ne_of_gt hK_pos]
        dsimp only [d]; linarith only [h3, hrew]
      have hprod : ((K * d : ℕ) : ℝ) * Real.log (4 / 3 : ℝ) ≤ c * L * Real.log (4 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hKd_R (le_of_lt log_four_thirds_pos_rj)
      have hLend_eq : L_end = (ε_c / 2) * L := rfl
      have hεc_eq : ε_c = 1 - c * Real.log (4 / 3 : ℝ) := rfl
      linarith only [hlogXk_ge, hMsh_le, hsqrt_le, hprod, hLend_eq, hεc_eq]
    have hd_cond : ∀ d' ∈ List.replicate K d, d' = 0 ∨ ρ * Real.log (Xk : ℝ) ≤ (d' : ℝ) := by
      intro d' hd'
      rcases List.mem_replicate.mp hd' with ⟨_, rfl⟩
      right
      calc ρ * Real.log (Xk : ℝ) ≤ (c / (4 * (K : ℝ))) * L :=
            mul_le_mul hρ_le_c hlogXk_le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Xk by omega))) (by positivity)
        _ ≤ (c / (2 * (K : ℝ))) * L := by
            have : c / (4 * (K : ℝ)) ≤ c / (2 * (K : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hc0, hK_pos]
            exact mul_le_mul_of_nonneg_right this (le_of_lt hL_pos)
        _ ≤ (d : ℝ) := hd_ge_half
    have htv_k := htv hLend_ge_L0 (List.replicate K d) (X := Xk) (m₀ := 0) hslack hd_cond (Nat.zero_le _) 0
      (fun ss => E (ss.map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))))
    simp only [List.length_replicate, Nat.cast_one] at htv_k
    have hmap_eq : syrGridProb K d E = syrProcessLaw (List.replicate K d)
        (fun ss : List ℕ => E (ss.map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) := by
      unfold syrGridProb; congr 1; funext ss; congr 1
      induction ss with
      | nil => rfl
      | cons a as ih =>
          change (2 * (d : ℝ) - (a : ℝ)) :: _ = (2 * (d : ℝ) - (a : ℝ)) :: _
          exact congrArg _ ih
    rw [hmap_eq]; exact htv_k
  have hodd_tv := probOddIcc_sub_le_of_dyadic (X := X) (K := K_sh) (by omega)
    (fun N => E ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))))
    (p := syrGridProb K d E) (ε := (K : ℝ) * C_dyn * L_end ^ (-(1 : ℝ)))
    (by unfold syrGridProb; exact syrProcessLaw_nonneg _ _)
    (by unfold syrGridProb; exact syrProcessLaw_le_one _ _)
    (by positivity) hshells
  have hcore_lt : ((oddIcc (X / 2 ^ K_sh)).card : ℝ) / ((oddIcc X).card : ℝ) < ε / 4 := by
    rw [oddIcc_card_eq, oddIcc_card_eq]
    have hnum_le : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_sh + 1 := by
      have h1 : (X / 2 ^ K_sh + 1) / 2 ≤ X / 2 ^ K_sh + 1 := Nat.div_le_self (X / 2 ^ K_sh + 1) 2
      have h2 : ((X / 2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_sh := by
        rw [le_div_iff₀ (by positivity)]
        have : (X / 2 ^ K_sh) * 2 ^ K_sh ≤ X := Nat.div_mul_le_self X (2 ^ K_sh)
        exact_mod_cast this
      have h1R : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ K_sh : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      linarith only [h1R, h2]
    have hden_ge : (X : ℝ) / 2 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
      have hnat : X ≤ 2 * ((X + 1) / 2) := by omega
      have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have hden_pos : (0 : ℝ) < (((X + 1) / 2 : ℕ) : ℝ) := by linarith only [hden_ge, hX_pos]
    have h1_le : (1 : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_sh := by
      rw [one_le_div (by positivity)]; exact_mod_cast (show 2 ^ K_sh ≤ X by omega)
    have h2 : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) / (((X + 1) / 2 : ℕ) : ℝ) ≤ 4 / (2 : ℝ) ^ K_sh := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have h3 : (X : ℝ) / (2 : ℝ) ^ K_sh * (2 : ℝ) ^ K_sh = (X : ℝ) := div_mul_cancel₀ _ (by positivity)
      have hnum2 : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ 2 * ((X : ℝ) / (2 : ℝ) ^ K_sh) := by linarith only [hnum_le, h1_le]
      have hmul := mul_le_mul_of_nonneg_right hnum2 (show (0 : ℝ) ≤ (2 : ℝ) ^ K_sh by positivity)
      have h4 : 2 * ((X : ℝ) / (2 : ℝ) ^ K_sh) * (2 : ℝ) ^ K_sh = 2 * (X : ℝ) := by rw [mul_assoc, h3]
      linarith only [hmul, h4, hden_ge]
    have h4lt : 4 / (2 : ℝ) ^ K_sh < ε / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hmul := (div_lt_iff₀ hε).mp h2Ksh_gt
      have hrew : ε * (2 : ℝ) ^ K_sh = (2 : ℝ) ^ K_sh * ε := mul_comm _ _
      linarith only [hmul, hrew]
    linarith only [h2, h4lt]
  have hlind_d := hlind hK hd1 hE
  have hlind_lt : C_L * (K : ℝ) / Real.sqrt (d : ℝ) < ε / 2 := by
    have hd_ge_sq : (4 * C_L * (K : ℝ) / ε) ^ 2 + 4 ≤ (d : ℝ) := by
      have h1 : (2 * (K : ℝ) / c) * ((4 * C_L * (K : ℝ) / ε) ^ 2 + 4) ≤ L := le_trans (le_max_right _ _) hL_ge
      have h2 : (c / (2 * (K : ℝ))) * ((2 * (K : ℝ) / c) * ((4 * C_L * (K : ℝ) / ε) ^ 2 + 4)) =
          (4 * C_L * (K : ℝ) / ε) ^ 2 + 4 := by field_simp [ne_of_gt hc0, ne_of_gt hK_pos]
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c / (2 * (K : ℝ)) by positivity)
      linarith only [h2, h3, hd_ge_half]
    have hrt_gt : 4 * C_L * (K : ℝ) / ε < Real.sqrt (d : ℝ) := by
      have h1 : (4 * C_L * (K : ℝ) / ε) ^ 2 < (d : ℝ) := by linarith only [hd_ge_sq]
      have := Real.sqrt_lt_sqrt (by positivity) h1; rwa [Real.sqrt_sq (by positivity)] at this
    have hrtd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd1)
    rw [div_lt_div_iff₀ hrtd_pos (by norm_num)]
    have hmul := (div_lt_iff₀ hε).mp hrt_gt
    have hrew : ε * Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) * ε := mul_comm _ _
    have hnn : 0 < C_L * (K : ℝ) := mul_pos hCL_pos hK_pos
    linarith only [hmul, hrew, hnn]
  have htri := abs_sub_le
    (probOddIcc X (fun N => E ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))))
    (syrGridProb K d E) (ssrwGridProb K d E)
  linarith only [htri, hodd_tv, htv_err_lt, hcore_lt, hlind_d, hlind_lt]

private theorem syr_and_ssrw_mesh_package_rj {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {δ ε M_bd : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hM : 1 ≤ M_bd) (N_target : ℕ) :
    ∃ K X₀ : ℕ, 1 ≤ K ∧ 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let d := ⌊(c / (K : ℝ)) * Real.log (X : ℝ)⌋₊
      let m := ⌊c * Real.log (X : ℝ)⌋₊
      let N_s := K * (2 * d)
      let s_X := Real.sqrt (2 * c * Real.log (X : ℝ))
      let s_N := Real.sqrt (N_s : ℝ)
      1 ≤ d ∧ K * d ≤ m ∧ m - K * d ≤ d ∧ 1 ≤ N_s ∧ N_target ≤ N_s ∧
      s_N ≤ s_X ∧ M_bd * (s_X - s_N) ≤ (δ / 4) * s_N ∧
      probOddIcc X (fun N =>
        ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
          (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|) < ε ∧
      ssrwProb N_s (fun w =>
        ∃ r < K, ∃ t ≤ 2 * d,
          (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) < ε ∧
      ∀ {E : List ℝ → Prop}, IsCoordInterval K E →
        |probOddIcc X (fun N => E ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) -
          ssrwGridProb K d E| < ε := by
  obtain ⟨C_t, hCt_pos, htight⟩ := collatz_donsker_tightness_walk hc0 hc1 1 le_rfl
  set α_syr : ℝ := (δ / 2) ^ 2 / 972
  set α_ssrw : ℝ := (δ / 4) ^ 2 / 18
  have hαsyr_pos : 0 < α_syr := by dsimp only [α_syr]; positivity
  have hαssrw_pos : 0 < α_ssrw := by dsimp only [α_ssrw]; positivity
  set K_min : ℕ := ⌈25 * c * Real.log 2 / (1 - c * Real.log (4 / 3 : ℝ))⌉₊ + 2
  set K : ℕ := max (max K_min (⌈48 / (α_syr ^ 2 * ε)⌉₊ + 2)) (⌈24 / (α_ssrw ^ 2 * ε)⌉₊ + 2)
  have hK_ge_min : K_min ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  obtain ⟨X₁, hX₁_ge2, hgrid⟩ := syr_grid_to_ssrw_grid_rj hc0 hc1 hK1 hε
  set L_thr : ℝ := max (max (max ((2 * (K : ℝ) / c) * (8 * M_bd / δ + 2))
    ((2 * (K : ℝ) / c) * ((N_target : ℝ) + 2)))
    (((54 * α_syr * (K : ℝ)) / ((δ / 2) * Real.sqrt c)) ^ 2 + 2))
    (4 * C_t * (K : ℝ) / ε + 4)
  set X₀ : ℕ := max X₁ (⌈Real.exp L_thr⌉₊ + 2)
  refine ⟨K, X₀, hK1, by omega, fun {X} hX => ?_⟩
  have hX₁_le : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := by omega
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L_thr ≤ L := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) hX)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_pos : 0 < L := by
    have : 4 * C_t * (K : ℝ) / ε + 4 ≤ L := le_trans (le_max_right _ _) hL_ge
    linarith only [this, show 0 < 4 * C_t * (K : ℝ) / ε by positivity]
  obtain ⟨hd1, hKd_le, htail_le, hgrid_X⟩ := hgrid hX₁_le
  set d := ⌊(c / (K : ℝ)) * L⌋₊
  set m := ⌊c * L⌋₊
  set N_s := K * (2 * d)
  set s_X := Real.sqrt (2 * c * L)
  set s_N := Real.sqrt (N_s : ℝ)
  have hNs1 : 1 ≤ N_s := by dsimp only [N_s]; nlinarith
  have hd_ge_half : (c / (2 * (K : ℝ))) * L ≤ (d : ℝ) := by
    have h1 : (2 * (K : ℝ) / c) * (8 * M_bd / δ + 2) ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hL_ge
    have h2 : 8 * M_bd / δ + 2 ≤ (c / (2 * (K : ℝ))) * L := by
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c / (2 * (K : ℝ)) by positivity)
      have hrew : (c / (2 * (K : ℝ))) * ((2 * (K : ℝ) / c) * (8 * M_bd / δ + 2)) = 8 * M_bd / δ + 2 := by
        field_simp [ne_of_gt hc0, ne_of_gt hK_pos]
      linarith only [hm, hrew]
    have hlt := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
    have hhalf : (c / (2 * (K : ℝ))) * L = ((c / (K : ℝ)) * L) / 2 := by ring
    have hge1 : 1 ≤ (c / (2 * (K : ℝ))) * L := by linarith only [h2, show 0 < 8 * M_bd / δ by positivity]
    dsimp only [d]; linarith only [hlt, hhalf, hge1]
  have hd_ge_M : 8 * M_bd / δ ≤ (d : ℝ) := by
    have h1 : (2 * (K : ℝ) / c) * (8 * M_bd / δ + 2) ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hL_ge
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c / (2 * (K : ℝ)) by positivity)
    have hrew : (c / (2 * (K : ℝ))) * ((2 * (K : ℝ) / c) * (8 * M_bd / δ + 2)) = 8 * M_bd / δ + 2 := by
      field_simp [ne_of_gt hc0, ne_of_gt hK_pos]
    linarith only [hm, hrew, hd_ge_half]
  have hNs_ge_target : N_target ≤ N_s := by
    have h1 : (2 * (K : ℝ) / c) * ((N_target : ℝ) + 2) ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hL_ge
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c / (2 * (K : ℝ)) by positivity)
    have hrew : (c / (2 * (K : ℝ))) * ((2 * (K : ℝ) / c) * ((N_target : ℝ) + 2)) = (N_target : ℝ) + 2 := by
      field_simp [ne_of_gt hc0, ne_of_gt hK_pos]
    have hd_ge_Nt : (N_target : ℝ) ≤ (d : ℝ) := by linarith only [hm, hrew, hd_ge_half]
    have hd_nat : N_target ≤ d := by exact_mod_cast hd_ge_Nt
    dsimp only [N_s]; nlinarith
  have hNs_le_2cL : (N_s : ℝ) ≤ 2 * c * L := by
    have h1 : ((K * d : ℕ) : ℝ) ≤ c * L := by
      rw [Nat.cast_mul]
      have h2 := Nat.floor_le (show 0 ≤ (c / (K : ℝ)) * L by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hK_pos)
      have hrew : (K : ℝ) * ((c / (K : ℝ)) * L) = c * L := by field_simp [ne_of_gt hK_pos]
      dsimp only [d]; linarith only [h3, hrew]
    have hcast : (N_s : ℝ) = 2 * ((K * d : ℕ) : ℝ) := by dsimp only [N_s]; push_cast; ring
    linarith only [h1, hcast]
  have hsN_le_sX : s_N ≤ s_X := Real.sqrt_le_sqrt hNs_le_2cL
  have hscale_diff : M_bd * (s_X - s_N) ≤ (δ / 4) * s_N := by
    have h2cL_sub : 2 * c * L - (N_s : ℝ) ≤ 2 * (K : ℝ) := by
      have h2 := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
      have h3 := mul_lt_mul_of_pos_left h2 hK_pos
      have hrew : (K : ℝ) * ((c / (K : ℝ)) * L) = c * L := by field_simp [ne_of_gt hK_pos]
      have hcast : (N_s : ℝ) = 2 * ((K : ℝ) * (d : ℝ)) := by dsimp only [N_s]; push_cast; ring
      dsimp only [d] at *; linarith only [h3, hrew, hcast]
    have hsN_pos : 0 < s_N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNs1)
    have hdiff_sq : (s_X - s_N) * (s_X + s_N) = 2 * c * L - (N_s : ℝ) := by
      calc (s_X - s_N) * (s_X + s_N) = s_X ^ 2 - s_N ^ 2 := by ring
        _ = 2 * c * L - (N_s : ℝ) := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hdiff_le : s_X - s_N ≤ 2 * (K : ℝ) / s_N := by
      rw [le_div_iff₀ hsN_pos]
      have h1 : (s_X - s_N) * s_N ≤ (s_X - s_N) * (s_X + s_N) :=
        mul_le_mul_of_nonneg_left (by linarith only [hsN_le_sX, hsN_pos]) (sub_nonneg.mpr hsN_le_sX)
      linarith only [h1, hdiff_sq, h2cL_sub]
    have hMd : 8 * M_bd ≤ δ * (d : ℝ) := by
      have := (div_le_iff₀ hδ).mp hd_ge_M; linarith only [this, mul_comm (d : ℝ) δ]
    have hNs_eq : s_N * s_N = 2 * (K : ℝ) * (d : ℝ) := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; dsimp only [N_s]; push_cast; ring
    have hgoal_mul : M_bd * (2 * (K : ℝ) / s_N) ≤ (δ / 4) * s_N := by
      rw [mul_div_assoc', div_le_iff₀ hsN_pos]
      have h1 : (δ / 4) * s_N * s_N = (δ / 4) * (2 * (K : ℝ) * (d : ℝ)) := by rw [mul_assoc, hNs_eq]
      have h2 : 8 * M_bd * (K : ℝ) ≤ δ * (d : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_right hMd (le_of_lt hK_pos)
      have h3 : 0 ≤ M_bd * (K : ℝ) := mul_nonneg (by linarith only [hM]) (le_of_lt hK_pos)
      linarith only [h1, h2, h3]
    have hM_nn : 0 ≤ M_bd := by linarith only [hM]
    exact le_trans (mul_le_mul_of_nonneg_left hdiff_le hM_nn) hgoal_mul
  have hsyr_osc : probOddIcc X (fun N =>
      ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
        (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                          (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|) < ε := by
    set η : ℝ := (δ / 2) * Real.sqrt c
    have hη_pos : 0 < η := mul_pos (by positivity) (Real.sqrt_pos.mpr hc0)
    have ht := htight hX2 hK_ge_min hη_pos
    have hrt2L_pos : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
    have hη_mul : η * Real.sqrt (2 * L) = (δ / 2) * s_X := by
      dsimp only [η, s_X]; rw [mul_assoc, ← Real.sqrt_mul (le_of_lt hc0)]; congr 2; ring
    have hcongr : probOddIcc X (fun N =>
        ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
          (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|) =
        probOddIcc X (fun N =>
          ∃ i j : ℕ, i ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧ j ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧
            Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K : ℝ)) * Real.log (X : ℝ)⌋₊ ∧
            η ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ)) -
                 (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ))|) := by
      apply probOddIcc_congr; intro N _
      refine exists_congr fun i => exists_congr fun j =>
        and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
      rw [← sub_div, abs_div, abs_of_pos hrt2L_pos, le_div_iff₀ hrt2L_pos, hη_mul]
    rw [hcongr]
    have hmin_eq : min (η ^ 2 * (K : ℝ) / (972 * c)) (η * Real.sqrt L / 54) = α_syr * (K : ℝ) := by
      have hleft : η ^ 2 * (K : ℝ) / (972 * c) = α_syr * (K : ℝ) := by
        dsimp only [η, α_syr]; rw [mul_pow, Real.sq_sqrt (le_of_lt hc0)]; field_simp [ne_of_gt hc0]
      rw [hleft, min_eq_left_iff]
      have h1 : ((54 * α_syr * (K : ℝ)) / ((δ / 2) * Real.sqrt c)) ^ 2 ≤ L := by
        have := le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hL_ge; linarith only [this]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by positivity)] at h2
      have h3 := (div_le_iff₀ (show 0 < (δ / 2) * Real.sqrt c by positivity)).mp h2
      dsimp only [η]; linarith only [h3, mul_comm (Real.sqrt L) ((δ / 2) * Real.sqrt c)]
    have hexp_lt : 12 * (K : ℝ) * Real.exp (-(α_syr * (K : ℝ))) < ε / 2 := by
      have h1 := exp_neg_le_two_div_sq_rj (mul_pos hαsyr_pos hK_pos)
      have h2 : 12 * (K : ℝ) * (2 / (α_syr * (K : ℝ)) ^ 2) = 24 / (α_syr ^ 2 * (K : ℝ)) := by
        field_simp [ne_of_gt hαsyr_pos, ne_of_gt hK_pos]; ring
      have hK_gt : 48 / (α_syr ^ 2 * ε) < (K : ℝ) := by
        have hle : ⌈48 / (α_syr ^ 2 * ε)⌉₊ + 2 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
        have hc := Nat.le_ceil (48 / (α_syr ^ 2 * ε))
        have hR : (⌈48 / (α_syr ^ 2 * ε)⌉₊ : ℝ) + 2 ≤ (K : ℝ) := by exact_mod_cast hle
        linarith only [hc, hR]
      have h3 : 24 / (α_syr ^ 2 * (K : ℝ)) < ε / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hmul := (div_lt_iff₀ (show 0 < α_syr ^ 2 * ε by positivity)).mp hK_gt
        have hrew : ε * (α_syr ^ 2 * (K : ℝ)) = (K : ℝ) * (α_syr ^ 2 * ε) := by ring
        linarith only [hmul, hrew]
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * (K : ℝ) by positivity)
      linarith only [h4, h2, h3]
    have hpoly_lt : C_t * (K : ℝ) * L ^ (-(1 : ℝ)) < ε / 2 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_div_iff₀ hL_pos (by norm_num)]
      have h1 : 4 * C_t * (K : ℝ) / ε + 4 ≤ L := le_trans (le_max_right _ _) hL_ge
      have h2 : 4 * C_t * (K : ℝ) / ε < L := by linarith only [h1]
      have h3 := (div_lt_iff₀ hε).mp h2
      have hrew : ε * L = L * ε := mul_comm ε L
      have hnn : 0 < C_t * (K : ℝ) := mul_pos hCt_pos hK_pos
      linarith only [h3, hrew, hnn]
    rw [hmin_eq] at ht
    have ht' : probOddIcc X (fun N =>
        ∃ i j : ℕ, i ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧ j ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧
          Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K : ℝ)) * Real.log (X : ℝ)⌋₊ ∧
          η ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ)) -
               (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ))|) ≤
        12 * (K : ℝ) * Real.exp (-(α_syr * (K : ℝ))) + C_t * (K : ℝ) * L ^ (-(1 : ℝ)) := by
      simpa only [Nat.cast_one] using ht
    linarith only [ht', hexp_lt, hpoly_lt]
  have hssrw_osc : ssrwProb N_s (fun w =>
      ∃ r < K, ∃ t ≤ 2 * d,
        (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) < ε := by
    have hbd := ssrw_block_osc_bound_rj K (M := 2 * d) (by omega) (show 0 ≤ (δ / 4) * s_N by positivity)
    have hratio : ((δ / 4) * s_N) ^ 2 / (18 * ((2 * d : ℕ) : ℝ)) = α_ssrw * (K : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      dsimp only [N_s, α_ssrw]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hd_ne]
    rw [hratio] at hbd
    have h1 := exp_neg_le_two_div_sq_rj (mul_pos hαssrw_pos hK_pos)
    have h2 : (K : ℝ) * (6 * (2 / (α_ssrw * (K : ℝ)) ^ 2)) = 12 / (α_ssrw ^ 2 * (K : ℝ)) := by
      field_simp [ne_of_gt hαssrw_pos, ne_of_gt hK_pos]; ring
    have hK_gt : 24 / (α_ssrw ^ 2 * ε) < (K : ℝ) := by
      have hle : ⌈24 / (α_ssrw ^ 2 * ε)⌉₊ + 2 ≤ K := le_max_right _ _
      have hc := Nat.le_ceil (24 / (α_ssrw ^ 2 * ε))
      have hR : (⌈24 / (α_ssrw ^ 2 * ε)⌉₊ : ℝ) + 2 ≤ (K : ℝ) := by exact_mod_cast hle
      linarith only [hc, hR]
    have h3 : 12 / (α_ssrw ^ 2 * (K : ℝ)) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul := (div_lt_iff₀ (show 0 < α_ssrw ^ 2 * ε by positivity)).mp hK_gt
      have hrew : ε * (α_ssrw ^ 2 * (K : ℝ)) = (K : ℝ) * (α_ssrw ^ 2 * ε) := by ring
      linarith only [hmul, hrew]
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 6)) (le_of_lt hK_pos)
    linarith only [hbd, h4, h2, h3]
  exact ⟨hd1, hKd_le, htail_le, hNs1, hNs_ge_target, hsN_le_sX, hscale_diff, hsyr_osc, hssrw_osc, hgrid_X⟩

/-! #### Syracuse Valuation-Walk & Log-Orbit Asymmetric Strip and Feller Range CLTs -/

private theorem syracuse_walk_asymmetric_strip_clt_rj {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          -(a * Real.sqrt c) ≤ syrWalkVal_rj X j N ∧ syrWalkVal_rj X j N ≤ b * Real.sqrt c))
      Filter.atTop (nhds (bmStripCDF a b)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := min (min (a / 4) (b / 4)) (ε / 32)
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδ_a : δ ≤ a / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_b : δ ≤ b / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_ε : δ ≤ ε / 32 := min_le_right _ _
  have ha_lo : 0 < a - 2 * δ := by linarith only [ha, hδ_a]
  have hb_lo : 0 < b - 2 * δ := by linarith only [hb, hδ_b]
  have ha_hi : 0 < a + 2 * δ := by linarith only [ha, hδ_pos]
  have hb_hi : 0 < b + 2 * δ := by linarith only [hb, hδ_pos]
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (ssrw_asymmetric_strip_le_tendsto ha_lo hb_lo)) (ε / 8) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (ssrw_asymmetric_strip_le_tendsto ha_hi hb_hi)) (ε / 8) (by positivity)
  obtain ⟨K, X₀, hK1, hX₀2, hpkg⟩ :=
    syr_and_ssrw_mesh_package_rj hc0 hc1 hδ_pos (show 0 < ε / 8 by positivity)
      (show 1 ≤ max a b + 2 by linarith only [le_max_left a b, ha]) (max N₁ N₂)
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hd1, hKd_le, htail_le, hNs1, hNs_ge, hsN_le_sX, hscale, hsyr_osc, hssrw_osc, hgrid⟩ := hpkg hX
  set L : ℝ := Real.log (X : ℝ)
  set d : ℕ := ⌊(c / (K : ℝ)) * L⌋₊
  set m : ℕ := ⌊c * L⌋₊
  set N_s : ℕ := K * (2 * d)
  set s_X : ℝ := Real.sqrt (2 * c * L)
  set s_N : ℝ := Real.sqrt (N_s : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hrt2L : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
  have hsN_pos : 0 < s_N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNs1)
  have hsX_pos : 0 < s_X := Real.sqrt_pos.mpr (by positivity)
  have ha_sX_eq : a * Real.sqrt c * Real.sqrt (2 * L) = a * s_X := by
    dsimp only [s_X]; rw [mul_assoc, ← Real.sqrt_mul (le_of_lt hc0)]; congr 2; ring
  have hb_sX_eq : b * Real.sqrt c * Real.sqrt (2 * L) = b * s_X := by
    dsimp only [s_X]; rw [mul_assoc, ← Real.sqrt_mul (le_of_lt hc0)]; congr 2; ring
  have hev_eq : probOddIcc X (fun N => ∀ j ≤ m, -(a * Real.sqrt c) ≤ syrWalkVal_rj X j N ∧ syrWalkVal_rj X j N ≤ b * Real.sqrt c) =
      probOddIcc X (fun N => ∀ j ≤ m, -(a * s_X) ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) ∧
        2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) ≤ b * s_X) := by
    apply probOddIcc_congr; intro N _
    refine forall₂_congr fun j _ => ?_
    unfold syrWalkVal_rj; rw [le_div_iff₀ hrt2L, div_le_iff₀ hrt2L, neg_mul, ha_sX_eq, hb_sX_eq]
  rw [Real.dist_eq, hev_eq]
  -- Upper bound!
  have hup : probOddIcc X (fun N => ∀ j ≤ m, -(a * s_X) ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) ∧
        2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) ≤ b * s_X) < bmStripCDF a b + ε := by
    have h1 : probOddIcc X (fun N => ∀ j ≤ m, -(a * s_X) ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) ∧
          2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) ≤ b * s_X) ≤
        probOddIcc X (fun N => ∀ r ∈ Finset.Icc 1 K,
          -(a * s_X) ≤ (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum ∧
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum ≤ b * s_X) := by
      apply probOddIcc_mono; intro N _ hN r hr
      have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
      rw [syracuseIncrements_replicate_take_sum_rj K d r N hrK]
      exact hN (r * d) (le_trans (Nat.mul_le_mul_right d hrK) hKd_le)
    have h2 := (abs_lt.mp (hgrid (isCoordInterval_asymmetric_strip K (a * s_X) (b * s_X)))).2
    have h3 : ssrwGridProb K d (fun xs => ∀ r ∈ Finset.Icc 1 K, -(a * s_X) ≤ (xs.take r).sum ∧ (xs.take r).sum ≤ b * s_X) ≤
        ssrwProb N_s (fun w => ∀ k ≤ N_s, -((a + 2 * δ) * s_N) ≤ (ssrwPos k w : ℝ) ∧ (ssrwPos k w : ℝ) ≤ (b + 2 * δ) * s_N) +
          ssrwProb N_s (fun w => ∃ r < K, ∃ t ≤ 2 * d,
            (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) := by
      unfold ssrwGridProb
      refine le_trans (ssrwProb_mono N_s ?_) (ssrwProb_union_le N_s _ _)
      intro w hw
      by_cases hosc : ∃ r < K, ∃ t ≤ 2 * d,
          (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|
      · exact Or.inr hosc
      · left; push Not at hosc
        have ha_sX : a * s_X ≤ (a + δ / 4) * s_N := by
          have : a * (s_X - s_N) ≤ (max a b + 2) * (s_X - s_N) :=
            mul_le_mul_of_nonneg_right (by linarith only [le_max_left a b]) (sub_nonneg.mpr hsN_le_sX)
          linarith only [this, hscale, mul_sub a s_X s_N, add_mul a (δ / 4) s_N]
        have hb_sX : b * s_X ≤ (b + δ / 4) * s_N := by
          have : b * (s_X - s_N) ≤ (max a b + 2) * (s_X - s_N) :=
            mul_le_mul_of_nonneg_right (by linarith only [le_max_right a b]) (sub_nonneg.mpr hsN_le_sX)
          linarith only [this, hscale, mul_sub b s_X s_N, add_mul b (δ / 4) s_N]
        intro k hk
        by_cases hk0 : k < 2 * d
        · have h0 := abs_lt.mp (hosc 0 (by omega) k (le_of_lt hk0))
          simp only [zero_mul, zero_add, ssrwPos_zero, Int.cast_zero, sub_zero] at h0
          exact ⟨by nlinarith only [h0.1, ha, hδ_pos, hsN_pos], by nlinarith only [h0.2, hb, hδ_pos, hsN_pos]⟩
        · by_cases hkN : k = N_s
          · subst hkN
            have hKw := hw K (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩)
            rw [ssrwBlocks_take_sum w le_rfl] at hKw
            exact ⟨by nlinarith only [hKw.1, ha_sX, hδ_pos, hsN_pos], by nlinarith only [hKw.2, hb_sX, hδ_pos, hsN_pos]⟩
          · set r : ℕ := k / (2 * d)
            have hr1 : 1 ≤ r := Nat.div_pos (not_lt.mp hk0) (by omega)
            have hrK : r < K := Nat.div_lt_of_lt_mul (by dsimp only [N_s] at hk hkN; rw [mul_comm]; omega)
            set t : ℕ := k % (2 * d)
            have ht_le : t ≤ 2 * d := le_of_lt (Nat.mod_lt k (by omega))
            have hkt : r * (2 * d) + t = k := by
              have := Nat.div_add_mod k (2 * d); dsimp only [r, t]; linarith
            have hosc_r := abs_lt.mp (by have := hosc r hrK t ht_le; rwa [hkt] at this)
            have hrw := hw r (Finset.mem_Icc.mpr ⟨hr1, le_of_lt hrK⟩)
            rw [ssrwBlocks_take_sum w (le_of_lt hrK)] at hrw
            exact ⟨by nlinarith only [hrw.1, ha_sX, hosc_r.1, hδ_pos, hsN_pos],
                   by nlinarith only [hrw.2, hb_sX, hosc_r.2, hδ_pos, hsN_pos]⟩
    have h4 := (abs_lt.mp (by have hd := hN₂ N_s (le_trans (le_max_right _ _) hNs_ge); rwa [Real.dist_eq] at hd)).2
    have hlip1 := (bmStripCDF_lipschitz_left (le_of_lt ha) (by linarith only [hδ_pos] : a ≤ a + 2 * δ) hb).2.2
    have hlip2 := (bmStripCDF_lipschitz_right ha_hi (le_of_lt hb) (by linarith only [hδ_pos] : b ≤ b + 2 * δ)).2.2
    linarith only [h1, h2, h3, h4, hssrw_osc, hlip1, hlip2, hδ_ε, hε]
  -- Lower bound!
  have hlo : bmStripCDF a b - ε <
      probOddIcc X (fun N => ∀ j ≤ m, -(a * s_X) ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) ∧
        2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) ≤ b * s_X) := by
    have h1 : ssrwProb N_s (fun w => ∀ k ≤ N_s, -((a - 2 * δ) * s_N) ≤ (ssrwPos k w : ℝ) ∧ (ssrwPos k w : ℝ) ≤ (b - 2 * δ) * s_N) ≤
        ssrwGridProb K d (fun xs => ∀ r ∈ Finset.Icc 1 K, -((a - δ) * s_X) ≤ (xs.take r).sum ∧ (xs.take r).sum ≤ (b - δ) * s_X) := by
      unfold ssrwGridProb; apply ssrwProb_mono; intro w hw r hr
      have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
      rw [ssrwBlocks_take_sum w hrK]
      have hkw := hw (r * (2 * d)) (Nat.mul_le_mul_right (2 * d) hrK)
      have ha_le : (a - 2 * δ) * s_N ≤ (a - δ) * s_X := by
        have := mul_le_mul_of_nonneg_left hsN_le_sX (le_of_lt ha_lo)
        nlinarith only [this, hδ_pos, hsX_pos]
      have hb_le : (b - 2 * δ) * s_N ≤ (b - δ) * s_X := by
        have := mul_le_mul_of_nonneg_left hsN_le_sX (le_of_lt hb_lo)
        nlinarith only [this, hδ_pos, hsX_pos]
      exact ⟨by linarith only [hkw.1, ha_le], by linarith only [hkw.2, hb_le]⟩
    have h2 := (abs_lt.mp (hgrid (isCoordInterval_asymmetric_strip K ((a - δ) * s_X) ((b - δ) * s_X)))).1
    have h3 : probOddIcc X (fun N => ∀ r ∈ Finset.Icc 1 K,
          -((a - δ) * s_X) ≤ (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum ∧
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum ≤ (b - δ) * s_X) ≤
        probOddIcc X (fun N => ∀ j ≤ m, -(a * s_X) ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) ∧
          2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) ≤ b * s_X) +
        probOddIcc X (fun N => ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
          (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rj X _ _)
      intro N _ hN
      by_cases hosc : ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
          (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|
      · exact Or.inr hosc
      · left; push Not at hosc; intro j hjm
        by_cases hj0 : j < d
        · have h0 := abs_lt.mp (hosc j 0 hjm (Nat.zero_le m) (by omega))
          simp only [Nat.cast_zero, mul_zero, syracuseVals, List.sum_nil, sub_zero] at h0
          exact ⟨by nlinarith only [h0.1, ha, hδ_a, hsX_pos], by nlinarith only [h0.2, hb, hδ_b, hsX_pos]⟩
        · by_cases hjK : j ≤ K * d
          · set r : ℕ := j / d
            have hr1 : 1 ≤ r := Nat.div_pos (not_lt.mp hj0) (by omega)
            have hrK : r ≤ K := Nat.div_le_of_le_mul (by rwa [mul_comm])
            have hgrid_r := hN r (Finset.mem_Icc.mpr ⟨hr1, hrK⟩)
            rw [syracuseIncrements_replicate_take_sum_rj K d r N hrK] at hgrid_r
            have hdist : Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) ≤ d := by
              have hdiv := Nat.div_add_mod j d
              have hmod := Nat.mod_lt j (by omega : 0 < d)
              have hmul : r * d = d * (j / d) := Nat.mul_comm (j / d) d
              omega
            have ho := abs_lt.mp (hosc j (r * d) hjm (le_trans (Nat.mul_le_mul_right d hrK) hKd_le) hdist)
            exact ⟨by nlinarith only [hgrid_r.1, ho.1, hδ_pos, hsX_pos],
                   by nlinarith only [hgrid_r.2, ho.2, hδ_pos, hsX_pos]⟩
          · have hgrid_K := hN K (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩)
            rw [syracuseIncrements_replicate_take_sum_rj K d K N le_rfl] at hgrid_K
            have hdist : Int.natAbs ((j : ℤ) - ((K * d : ℕ) : ℤ)) ≤ d := by omega
            have ho := abs_lt.mp (hosc j (K * d) hjm hKd_le hdist)
            exact ⟨by nlinarith only [hgrid_K.1, ho.1, hδ_pos, hsX_pos],
                   by nlinarith only [hgrid_K.2, ho.2, hδ_pos, hsX_pos]⟩
    have h4 := (abs_lt.mp (by have hd := hN₁ N_s (le_trans (le_max_left _ _) hNs_ge); rwa [Real.dist_eq] at hd)).1
    have hlip1 := (bmStripCDF_lipschitz_left (le_of_lt ha_lo) (by linarith only [hδ_pos] : a - 2 * δ ≤ a) hb_lo).2.2
    have hlip2 := (bmStripCDF_lipschitz_right ha (le_of_lt hb_lo) (by linarith only [hδ_pos] : b - 2 * δ ≤ b)).2.2
    linarith only [h1, h2, h3, h4, hsyr_osc, hlip1, hlip2, hδ_ε, hε]
  exact abs_lt.mpr ⟨by linarith only [hlo], by linarith only [hup]⟩

private theorem syracuse_walk_range_clt_rj {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 < z) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        ∀ i ≤ ⌊c * Real.log (X : ℝ)⌋₊, ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          syrWalkVal_rj X i N - syrWalkVal_rj X j N ≤ z * Real.sqrt c))
      Filter.atTop (nhds (bmRangeCDF z)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ_uc, hδuc_pos, huc⟩ := bmRangeCDF_uniformContinuous (ε / 4) (by positivity)
  set δ : ℝ := min (z / 4) (δ_uc / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_z : δ ≤ z / 4 := min_le_left _ _
  have hδ_uc : δ ≤ δ_uc / 4 := min_le_right _ _
  have hz_lo : 0 < z - 2 * δ := by linarith only [hz, hδ_z]
  have hz_hi : 0 < z + 2 * δ := by linarith only [hz, hδ_pos]
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (ssrw_range_tendsto hz_lo)) (ε / 8) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (ssrw_range_tendsto hz_hi)) (ε / 8) (by positivity)
  obtain ⟨K, X₀, hK1, hX₀2, hpkg⟩ :=
    syr_and_ssrw_mesh_package_rj hc0 hc1 hδ_pos (show 0 < ε / 8 by positivity)
      (show 1 ≤ z + 2 by linarith only [hz]) (max N₁ N₂)
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hd1, hKd_le, htail_le, hNs1, hNs_ge, hsN_le_sX, hscale, hsyr_osc, hssrw_osc, hgrid⟩ := hpkg hX
  set L : ℝ := Real.log (X : ℝ)
  set d : ℕ := ⌊(c / (K : ℝ)) * L⌋₊
  set m : ℕ := ⌊c * L⌋₊
  set N_s : ℕ := K * (2 * d)
  set s_X : ℝ := Real.sqrt (2 * c * L)
  set s_N : ℝ := Real.sqrt (N_s : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hrt2L : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
  have hsN_pos : 0 < s_N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNs1)
  have hsX_pos : 0 < s_X := Real.sqrt_pos.mpr (by positivity)
  have hz_sX_eq : z * Real.sqrt c * Real.sqrt (2 * L) = z * s_X := by
    dsimp only [s_X]; rw [mul_assoc, ← Real.sqrt_mul (le_of_lt hc0)]; congr 2; ring
  have hev_eq : probOddIcc X (fun N => ∀ i ≤ m, ∀ j ≤ m, syrWalkVal_rj X i N - syrWalkVal_rj X j N ≤ z * Real.sqrt c) =
      probOddIcc X (fun N => ∀ i ≤ m, ∀ j ≤ m,
        (2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) - (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) ≤ z * s_X) := by
    apply probOddIcc_congr; intro N _
    refine forall₂_congr fun i _ => forall₂_congr fun j _ => ?_
    unfold syrWalkVal_rj; rw [← sub_div, div_le_iff₀ hrt2L, hz_sX_eq]
  rw [Real.dist_eq, hev_eq]
  -- Upper bound!
  have hup : probOddIcc X (fun N => ∀ i ≤ m, ∀ j ≤ m,
        (2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) - (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) ≤ z * s_X) <
      bmRangeCDF z + ε := by
    have h1 : probOddIcc X (fun N => ∀ i ≤ m, ∀ j ≤ m,
          (2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) - (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) ≤ z * s_X) ≤
        probOddIcc X (fun N => ∀ ri ∈ Finset.Icc 0 K, ∀ rj ∈ Finset.Icc 0 K,
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take ri).sum -
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take rj).sum ≤ z * s_X) := by
      apply probOddIcc_mono; intro N _ hN ri hri rj hrj
      have hriK : ri ≤ K := (Finset.mem_Icc.mp hri).2
      have hrjK : rj ≤ K := (Finset.mem_Icc.mp hrj).2
      rw [syracuseIncrements_replicate_take_sum_rj K d ri N hriK,
        syracuseIncrements_replicate_take_sum_rj K d rj N hrjK]
      exact hN (ri * d) (le_trans (Nat.mul_le_mul_right d hriK) hKd_le)
        (rj * d) (le_trans (Nat.mul_le_mul_right d hrjK) hKd_le)
    have h2 := (abs_lt.mp (hgrid (isCoordInterval_range K (z * s_X)))).2
    have h3 : ssrwGridProb K d (fun xs => ∀ ri ∈ Finset.Icc 0 K, ∀ rj ∈ Finset.Icc 0 K,
          (xs.take ri).sum - (xs.take rj).sum ≤ z * s_X) ≤
        ssrwProb N_s (fun w => ∀ i ≤ N_s, ∀ j ≤ N_s, (ssrwPos i w : ℝ) - (ssrwPos j w : ℝ) ≤ (z + 2 * δ) * s_N) +
          ssrwProb N_s (fun w => ∃ r < K, ∃ t ≤ 2 * d,
            (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) := by
      unfold ssrwGridProb
      refine le_trans (ssrwProb_mono N_s ?_) (ssrwProb_union_le N_s _ _)
      intro w hw
      by_cases hosc : ∃ r < K, ∃ t ≤ 2 * d,
          (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|
      · exact Or.inr hosc
      · left; push Not at hosc
        have hz_sX : z * s_X ≤ (z + δ / 4) * s_N := by
          have : z * (s_X - s_N) ≤ (z + 2) * (s_X - s_N) :=
            mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hsN_le_sX)
          linarith only [this, hscale, mul_sub z s_X s_N, add_mul z (δ / 4) s_N]
        have hsnap : ∀ k ≤ N_s, ∃ r ∈ Finset.Icc 0 K,
            |(ssrwPos k w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)| < (δ / 4) * s_N := by
          intro k hk
          by_cases hkN : k = N_s
          · subst hkN
            refine ⟨K, Finset.mem_Icc.mpr ⟨Nat.zero_le K, le_rfl⟩, ?_⟩
            rw [sub_self, abs_zero]; positivity
          · set r : ℕ := k / (2 * d)
            have hrK : r < K := Nat.div_lt_of_lt_mul (by dsimp only [N_s] at hk hkN; rw [mul_comm]; omega)
            set t : ℕ := k % (2 * d)
            have ht_le : t ≤ 2 * d := le_of_lt (Nat.mod_lt k (by omega))
            have hkt : r * (2 * d) + t = k := by
              have := Nat.div_add_mod k (2 * d); dsimp only [r, t]; linarith
            refine ⟨r, Finset.mem_Icc.mpr ⟨Nat.zero_le r, le_of_lt hrK⟩, ?_⟩
            have := hosc r hrK t ht_le; rwa [hkt] at this
        intro i hi j hj
        rcases hsnap i hi with ⟨ri, hri, hdi⟩
        rcases hsnap j hj with ⟨rj, hrj, hdj⟩
        have hrij := hw ri hri rj hrj
        rw [ssrwBlocks_take_sum w (Finset.mem_Icc.mp hri).2,
          ssrwBlocks_take_sum w (Finset.mem_Icc.mp hrj).2] at hrij
        have hi_bd := (abs_lt.mp hdi).2
        have hj_bd := (abs_lt.mp hdj).1
        nlinarith only [hrij, hz_sX, hi_bd, hj_bd, hδ_pos, hsN_pos]
    have h4 := (abs_lt.mp (by have hd := hN₂ N_s (le_trans (le_max_right _ _) hNs_ge); rwa [Real.dist_eq] at hd)).2
    have hcont := abs_lt.mp (huc z (le_of_lt hz) (z + 2 * δ) (by linarith only [hz, hδ_pos]) (by
      rw [show (z + 2 * δ) - z = 2 * δ by ring, abs_of_pos (by positivity)]
      linarith only [hδ_uc, hδuc_pos]))
    linarith only [h1, h2, h3, h4, hssrw_osc, hcont.2, hε]
  -- Lower bound!
  have hlo : bmRangeCDF z - ε <
      probOddIcc X (fun N => ∀ i ≤ m, ∀ j ≤ m,
        (2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) - (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) ≤ z * s_X) := by
    have h1 : ssrwProb N_s (fun w => ∀ i ≤ N_s, ∀ j ≤ N_s, (ssrwPos i w : ℝ) - (ssrwPos j w : ℝ) ≤ (z - 2 * δ) * s_N) ≤
        ssrwGridProb K d (fun xs => ∀ ri ∈ Finset.Icc 0 K, ∀ rj ∈ Finset.Icc 0 K,
          (xs.take ri).sum - (xs.take rj).sum ≤ (z - δ) * s_X) := by
      unfold ssrwGridProb; apply ssrwProb_mono; intro w hw ri hri rj hrj
      have hriK : ri ≤ K := (Finset.mem_Icc.mp hri).2
      have hrjK : rj ≤ K := (Finset.mem_Icc.mp hrj).2
      rw [ssrwBlocks_take_sum w hriK, ssrwBlocks_take_sum w hrjK]
      have hkw := hw (ri * (2 * d)) (Nat.mul_le_mul_right (2 * d) hriK)
        (rj * (2 * d)) (Nat.mul_le_mul_right (2 * d) hrjK)
      have hz_le : (z - 2 * δ) * s_N ≤ (z - δ) * s_X := by
        have := mul_le_mul_of_nonneg_left hsN_le_sX (le_of_lt hz_lo)
        nlinarith only [this, hδ_pos, hsX_pos]
      linarith only [hkw, hz_le]
    have h2 := (abs_lt.mp (hgrid (isCoordInterval_range K ((z - δ) * s_X)))).1
    have h3 : probOddIcc X (fun N => ∀ ri ∈ Finset.Icc 0 K, ∀ rj ∈ Finset.Icc 0 K,
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take ri).sum -
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take rj).sum ≤ (z - δ) * s_X) ≤
        probOddIcc X (fun N => ∀ i ≤ m, ∀ j ≤ m,
          (2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) - (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) ≤ z * s_X) +
        probOddIcc X (fun N => ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
          (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rj X _ _)
      intro N _ hN
      by_cases hosc : ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
          (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|
      · exact Or.inr hosc
      · left; push Not at hosc
        have hsnap : ∀ k ≤ m, ∃ r ∈ Finset.Icc 0 K,
            |(2 * (k : ℝ) - ((syracuseVals k N).sum : ℝ)) -
             (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) N).sum : ℝ))| < (δ / 2) * s_X := by
          intro k hk
          by_cases hkK : k ≤ K * d
          · set r : ℕ := k / d
            have hrK : r ≤ K := Nat.div_le_of_le_mul (by rwa [mul_comm])
            have hdist : Int.natAbs ((k : ℤ) - ((r * d : ℕ) : ℤ)) ≤ d := by
              have hdiv := Nat.div_add_mod k d
              have hmod := Nat.mod_lt k (by omega : 0 < d)
              have hmul : r * d = d * (k / d) := Nat.mul_comm (k / d) d
              omega
            exact ⟨r, Finset.mem_Icc.mpr ⟨Nat.zero_le r, hrK⟩,
              hosc k (r * d) hk (le_trans (Nat.mul_le_mul_right d hrK) hKd_le) hdist⟩
          · have hdist : Int.natAbs ((k : ℤ) - ((K * d : ℕ) : ℤ)) ≤ d := by omega
            exact ⟨K, Finset.mem_Icc.mpr ⟨Nat.zero_le K, le_rfl⟩, hosc k (K * d) hk hKd_le hdist⟩
        intro i hi j hj
        rcases hsnap i hi with ⟨ri, hri, hdi⟩
        rcases hsnap j hj with ⟨rj, hrj, hdj⟩
        have hrij := hN ri hri rj hrj
        rw [syracuseIncrements_replicate_take_sum_rj K d ri N (Finset.mem_Icc.mp hri).2,
          syracuseIncrements_replicate_take_sum_rj K d rj N (Finset.mem_Icc.mp hrj).2] at hrij
        have hi_bd := (abs_lt.mp hdi).2
        have hj_bd := (abs_lt.mp hdj).1
        linarith only [hrij, hi_bd, hj_bd, sub_mul z δ s_X]
    have h4 := (abs_lt.mp (by have hd := hN₁ N_s (le_trans (le_max_left _ _) hNs_ge); rwa [Real.dist_eq] at hd)).1
    have hcont := abs_lt.mp (huc z (le_of_lt hz) (z - 2 * δ) (le_of_lt hz_lo) (by
      rw [show (z - 2 * δ) - z = -(2 * δ) by ring, abs_neg, abs_of_pos (by positivity)]
      linarith only [hδ_uc, hδuc_pos]))
    linarith only [h1, h2, h3, h4, hsyr_osc, hcont.1, hε]
  exact abs_lt.mpr ⟨by linarith only [hlo], by linarith only [hup]⟩

/-- **Theorem 4.1 (`syracuse_asymmetric_strip_clt`) — Unconditional Syracuse Asymmetric Joint `(min, max)` Strip Exit Law**:
For every `0 < c < 1 / log(4/3)` and all `a ≥ 0, b ≥ 0`,
`lim_{X → ∞} probOddIcc X (∀ j ≤ ⌊c log X⌋, -a √c ≤ syrLogProcess X (j / log X) N ≤ b √c) = bmStripCDF a b`. -/
theorem syracuse_asymmetric_strip_clt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          -(a * Real.sqrt c) ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ∧
          syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ b * Real.sqrt c))
      Filter.atTop (nhds (bmStripCDF a b)) := by
  have hpos_case : ∀ {u v : ℝ}, 0 < u → 0 < v →
      Filter.Tendsto
        (fun X : ℕ => probOddIcc X (fun N =>
          ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            -(u * Real.sqrt c) ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ∧
            syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ v * Real.sqrt c))
        Filter.atTop (nhds (bmStripCDF u v)) := by
    intro u v hu hv
    rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (min (u / 2) (v / 2)) (ε / 16)
    have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have hδ_u : δ ≤ u / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_v : δ ≤ v / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_ε : δ ≤ ε / 16 := min_le_right _ _
    obtain ⟨X₁, _, hlog⟩ := probOddIcc_log_walk_sup_diff_rj hc0 hc1 (mul_pos hδ_pos (Real.sqrt_pos.mpr hc0)) (show 0 < ε / 4 by positivity)
    obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (syracuse_walk_asymmetric_strip_clt_rj hc0 hc1
      (show 0 < u - δ by linarith only [hu, hδ_u]) (show 0 < v - δ by linarith only [hv, hδ_v]))) (ε / 4) (by positivity)
    obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp (syracuse_walk_asymmetric_strip_clt_rj hc0 hc1
      (show 0 < u + δ by linarith only [hu, hδ_pos]) (show 0 < v + δ by linarith only [hv, hδ_pos]))) (ε / 4) (by positivity)
    refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    have hdiff := hlog hX1
    have hup : probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          -(u * Real.sqrt c) ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ∧
          syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ v * Real.sqrt c) ≤
        probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          -((u + δ) * Real.sqrt c) ≤ syrWalkVal_rj X j N ∧ syrWalkVal_rj X j N ≤ (v + δ) * Real.sqrt c) +
        probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_rj X j N|) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rj X _ _)
      intro N _ hN
      by_cases hb : ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_rj X j N|
      · exact Or.inr hb
      · left; push Not at hb; intro j hj
        have h1 := abs_le.mp (hb j hj); have h2 := hN j hj
        exact ⟨by linarith only [h1.2, h2.1, add_mul u δ (Real.sqrt c)],
               by linarith only [h1.1, h2.2, add_mul v δ (Real.sqrt c)]⟩
    have hlo : probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          -((u - δ) * Real.sqrt c) ≤ syrWalkVal_rj X j N ∧ syrWalkVal_rj X j N ≤ (v - δ) * Real.sqrt c) ≤
        probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          -(u * Real.sqrt c) ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ∧
          syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ v * Real.sqrt c) +
        probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_rj X j N|) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rj X _ _)
      intro N _ hN
      by_cases hb : ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_rj X j N|
      · exact Or.inr hb
      · left; push Not at hb; intro j hj
        have h1 := abs_le.mp (hb j hj); have h2 := hN j hj
        exact ⟨by linarith only [h1.1, h2.1, sub_mul u δ (Real.sqrt c)],
               by linarith only [h1.2, h2.2, sub_mul v δ (Real.sqrt c)]⟩
    have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
    have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
    have hlip1 := (bmStripCDF_lipschitz_left (le_of_lt hu) (by linarith only [hδ_pos] : u ≤ u + δ) hv).2.2
    have hlip2 := (bmStripCDF_lipschitz_right (show 0 < u + δ by linarith only [hu, hδ_pos]) (le_of_lt hv) (by linarith only [hδ_pos] : v ≤ v + δ)).2.2
    have hlip3 := (bmStripCDF_lipschitz_left (show 0 ≤ u - δ by linarith only [hu, hδ_u]) (by linarith only [hδ_pos] : u - δ ≤ u) (show 0 < v - δ by linarith only [hv, hδ_v])).2.2
    have hlip4 := (bmStripCDF_lipschitz_right hu (show 0 ≤ v - δ by linarith only [hv, hδ_v]) (by linarith only [hδ_pos] : v - δ ≤ v)).2.2
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith only [hlo, hdiff, hb2, hlip3, hlip4, hδ_ε, hε],
      by linarith only [hup, hdiff, hb3, hlip1, hlip2, hδ_ε, hε]⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [bmStripCDF_nonpos_left le_rfl, Metric.tendsto_atTop]; intro ε hε
    set u : ℝ := ε / 4; have hu : 0 < u := by positivity
    obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (hpos_case hu (show 0 < b + 1 by linarith only [hb]))) (ε / 4) (by positivity)
    refine ⟨X₀, fun X hX => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (probOddIcc_nonneg X _)]
    have hmono : probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          -(0 * Real.sqrt c) ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ∧
          syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ b * Real.sqrt c) ≤
        probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          -(u * Real.sqrt c) ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ∧
          syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ (b + 1) * Real.sqrt c) :=
      probOddIcc_mono X fun N _ hN j hj =>
        ⟨le_trans (by rw [zero_mul, neg_zero]; linarith [mul_pos hu (Real.sqrt_pos.mpr hc0)]) (hN j hj).1,
         le_trans (hN j hj).2 (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg c))⟩
    have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
    have hlip := (bmStripCDF_lipschitz_left le_rfl (le_of_lt hu) (show 0 < b + 1 by linarith only [hb])).2.2
    rw [bmStripCDF_nonpos_left le_rfl, sub_zero, sub_zero] at hlip
    dsimp only [u] at hlip; linarith only [hmono, hbd, hlip, hε]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [bmStripCDF_nonpos_right a le_rfl, Metric.tendsto_atTop]; intro ε hε
      set v : ℝ := ε / 4; have hv : 0 < v := by positivity
      obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (hpos_case ha_pos hv)) (ε / 4) (by positivity)
      refine ⟨X₀, fun X hX => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (probOddIcc_nonneg X _)]
      have hmono : probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            -(a * Real.sqrt c) ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ∧
            syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ 0 * Real.sqrt c) ≤
          probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            -(a * Real.sqrt c) ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ∧
            syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ v * Real.sqrt c) :=
        probOddIcc_mono X fun N _ hN j hj =>
          ⟨(hN j hj).1, le_trans (hN j hj).2 (mul_le_mul_of_nonneg_right (le_of_lt hv) (Real.sqrt_nonneg c))⟩
      have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
      have hlip := (bmStripCDF_lipschitz_right ha_pos le_rfl (le_of_lt hv)).2.2
      rw [bmStripCDF_nonpos_right a le_rfl, sub_zero, sub_zero] at hlip
      dsimp only [v] at hlip; linarith only [hmono, hbd, hlip, hε]
    · exact hpos_case ha_pos hb_pos

/-- **Theorem 4.2 (`syracuse_range_clt`) — Unconditional Syracuse Feller (1951) Brownian Oscillation Range Law**:
For every `0 < c < 1 / log(4/3)` and every `z ≥ 0`,
`lim_{X → ∞} probOddIcc X (∀ i j ≤ ⌊c log X⌋, syrLogProcess X (i / log X) N - syrLogProcess X (j / log X) N ≤ z √c) = bmRangeCDF z`. -/
theorem syracuse_range_clt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        ∀ i ≤ ⌊c * Real.log (X : ℝ)⌋₊, ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          syrLogProcess X ((i : ℝ) / Real.log (X : ℝ)) N -
          syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ z * Real.sqrt c))
      Filter.atTop (nhds (bmRangeCDF z)) := by
  have hpos_case : ∀ {u : ℝ}, 0 < u →
      Filter.Tendsto
        (fun X : ℕ => probOddIcc X (fun N =>
          ∀ i ≤ ⌊c * Real.log (X : ℝ)⌋₊, ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            syrLogProcess X ((i : ℝ) / Real.log (X : ℝ)) N -
            syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ u * Real.sqrt c))
        Filter.atTop (nhds (bmRangeCDF u)) := by
    intro u hu
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ_uc, hδuc_pos, huc⟩ := bmRangeCDF_uniformContinuous (ε / 4) (by positivity)
    set δ : ℝ := min (u / 4) (δ_uc / 4)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_u : δ ≤ u / 4 := min_le_left _ _
    have hδ_uc : δ ≤ δ_uc / 4 := min_le_right _ _
    obtain ⟨X₁, _, hlog⟩ := probOddIcc_log_walk_sup_diff_rj hc0 hc1 (mul_pos hδ_pos (Real.sqrt_pos.mpr hc0)) (show 0 < ε / 4 by positivity)
    obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (syracuse_walk_range_clt_rj hc0 hc1
      (show 0 < u - 2 * δ by linarith only [hu, hδ_u]))) (ε / 4) (by positivity)
    obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp (syracuse_walk_range_clt_rj hc0 hc1
      (show 0 < u + 2 * δ by linarith only [hu, hδ_pos]))) (ε / 4) (by positivity)
    refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    have hdiff := hlog hX1
    have hup : probOddIcc X (fun N => ∀ i ≤ ⌊c * Real.log (X : ℝ)⌋₊, ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          syrLogProcess X ((i : ℝ) / Real.log (X : ℝ)) N - syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ u * Real.sqrt c) ≤
        probOddIcc X (fun N => ∀ i ≤ ⌊c * Real.log (X : ℝ)⌋₊, ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          syrWalkVal_rj X i N - syrWalkVal_rj X j N ≤ (u + 2 * δ) * Real.sqrt c) +
        probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_rj X j N|) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rj X _ _)
      intro N _ hN
      by_cases hb : ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_rj X j N|
      · exact Or.inr hb
      · left; push Not at hb; intro i hi j hj
        have h1 := abs_le.mp (hb i hi); have h2 := abs_le.mp (hb j hj); have h3 := hN i hi j hj
        linarith only [h1.1, h2.2, h3, add_mul u (2 * δ) (Real.sqrt c)]
    have hlo : probOddIcc X (fun N => ∀ i ≤ ⌊c * Real.log (X : ℝ)⌋₊, ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          syrWalkVal_rj X i N - syrWalkVal_rj X j N ≤ (u - 2 * δ) * Real.sqrt c) ≤
        probOddIcc X (fun N => ∀ i ≤ ⌊c * Real.log (X : ℝ)⌋₊, ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          syrLogProcess X ((i : ℝ) / Real.log (X : ℝ)) N - syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ u * Real.sqrt c) +
        probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_rj X j N|) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rj X _ _)
      intro N _ hN
      by_cases hb : ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_rj X j N|
      · exact Or.inr hb
      · left; push Not at hb; intro i hi j hj
        have h1 := abs_le.mp (hb i hi); have h2 := abs_le.mp (hb j hj); have h3 := hN i hi j hj
        linarith only [h1.2, h2.1, h3, sub_mul u (2 * δ) (Real.sqrt c)]
    have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
    have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
    have hcont1 := abs_lt.mp (huc u (le_of_lt hu) (u + 2 * δ) (by linarith only [hu, hδ_pos]) (by
      rw [show (u + 2 * δ) - u = 2 * δ by ring, abs_of_pos (by positivity)]
      linarith only [hδ_uc, hδuc_pos]))
    have hcont2 := abs_lt.mp (huc u (le_of_lt hu) (u - 2 * δ) (by linarith only [hu, hδ_u]) (by
      rw [show (u - 2 * δ) - u = -(2 * δ) by ring, abs_neg, abs_of_pos (by positivity)]
      linarith only [hδ_uc, hδuc_pos]))
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith only [hlo, hdiff, hb2, hcont2.1, hε],
      by linarith only [hup, hdiff, hb3, hcont1.2, hε]⟩
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [bmRangeCDF_nonpos le_rfl, Metric.tendsto_atTop]; intro ε hε
    set u : ℝ := ε / 4; have hu : 0 < u := by positivity
    obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (hpos_case hu)) (ε / 4) (by positivity)
    refine ⟨X₀, fun X hX => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (probOddIcc_nonneg X _)]
    have hmono : probOddIcc X (fun N => ∀ i ≤ ⌊c * Real.log (X : ℝ)⌋₊, ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          syrLogProcess X ((i : ℝ) / Real.log (X : ℝ)) N - syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ 0 * Real.sqrt c) ≤
        probOddIcc X (fun N => ∀ i ≤ ⌊c * Real.log (X : ℝ)⌋₊, ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          syrLogProcess X ((i : ℝ) / Real.log (X : ℝ)) N - syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ u * Real.sqrt c) :=
      probOddIcc_mono X fun N _ hN i hi j hj => le_trans (hN i hi j hj) (mul_le_mul_of_nonneg_right (le_of_lt hu) (Real.sqrt_nonneg c))
    have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
    have hle_sup : bmRangeCDF u ≤ bmSupCDF u := bmRangeCDF_le_bmSupCDF u
    have hlip := bmSupCDF_lipschitz le_rfl (le_of_lt hu)
    rw [bmSupCDF_nonpos le_rfl, sub_zero, sub_zero] at hlip
    dsimp only [u] at hlip; linarith only [hmono, hbd, hle_sup, hlip.2.1, hlip.2.2, hε]
  · exact hpos_case hz_pos


/-! #### Universal Hausdorff Transfer & Fixed-Shell `2^v` Lift (`probOddIcc` → `probIcc`) -/

private theorem tendsto_strip_and_range_of_hausdorff_oddIcc_rj
    (F G : ℕ → ℕ → ℕ → ℝ) (R m : ℕ → ℕ) {scale : ℝ} (hscale : 0 < scale)
    (hhaus : ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
      probOddIcc X (fun N =>
        ¬ ((∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ) ∧
           (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ))) < ε)
    (hG_strip : ∀ {a b : ℝ}, 0 < a → 0 < b →
      Filter.Tendsto (fun X => probOddIcc X (fun N =>
        ∀ j ≤ m X, -(a * scale) ≤ G X j N ∧ G X j N ≤ b * scale))
        Filter.atTop (nhds (bmStripCDF a b)))
    (hG_range : ∀ {z : ℝ}, 0 < z →
      Filter.Tendsto (fun X => probOddIcc X (fun N =>
        ∀ i ≤ m X, ∀ j ≤ m X, G X i N - G X j N ≤ z * scale))
        Filter.atTop (nhds (bmRangeCDF z))) :
    (∀ {a b : ℝ}, 0 < a → 0 < b →
      Filter.Tendsto (fun X => probOddIcc X (fun N =>
        ∀ r ≤ R X, -(a * scale) ≤ F X r N ∧ F X r N ≤ b * scale))
        Filter.atTop (nhds (bmStripCDF a b))) ∧
    (∀ {z : ℝ}, 0 < z →
      Filter.Tendsto (fun X => probOddIcc X (fun N =>
        ∀ r₁ ≤ R X, ∀ r₂ ≤ R X, F X r₁ N - F X r₂ N ≤ z * scale))
        Filter.atTop (nhds (bmRangeCDF z))) := by
  constructor
  · intro a b ha hb
    rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (min (a / 2) (b / 2)) (ε / 16)
    have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have hδ_a : δ ≤ a / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_b : δ ≤ b / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_ε : δ ≤ ε / 16 := min_le_right _ _
    obtain ⟨X₁, hh1⟩ := hhaus (mul_pos hδ_pos hscale) (show 0 < ε / 4 by positivity)
    obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (hG_strip
      (show 0 < a - δ by linarith only [ha, hδ_a]) (show 0 < b - δ by linarith only [hb, hδ_b]))) (ε / 4) (by positivity)
    obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp (hG_strip
      (show 0 < a + δ by linarith only [ha, hδ_pos]) (show 0 < b + δ by linarith only [hb, hδ_pos]))) (ε / 4) (by positivity)
    refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    have hbad := hh1 hX1
    have hup : probOddIcc X (fun N => ∀ r ≤ R X, -(a * scale) ≤ F X r N ∧ F X r N ≤ b * scale) ≤
        probOddIcc X (fun N => ∀ j ≤ m X, -((a + δ) * scale) ≤ G X j N ∧ G X j N ≤ (b + δ) * scale) +
        probOddIcc X (fun N => ¬ ((∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
          (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale))) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rj X _ _)
      intro N _ hF
      by_cases hg : (∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
          (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale)
      · left; intro j hj; rcases hg.2 j hj with ⟨r, hr, hdiff⟩
        have h1 := abs_le.mp hdiff; have h2 := hF r hr
        exact ⟨by linarith only [h1.2, h2.1, add_mul a δ scale],
               by linarith only [h1.1, h2.2, add_mul b δ scale]⟩
      · exact Or.inr hg
    have hlo : probOddIcc X (fun N => ∀ j ≤ m X, -((a - δ) * scale) ≤ G X j N ∧ G X j N ≤ (b - δ) * scale) ≤
        probOddIcc X (fun N => ∀ r ≤ R X, -(a * scale) ≤ F X r N ∧ F X r N ≤ b * scale) +
        probOddIcc X (fun N => ¬ ((∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
          (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale))) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rj X _ _)
      intro N _ hG
      by_cases hg : (∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
          (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale)
      · left; intro r hr; rcases hg.1 r hr with ⟨j, hj, hdiff⟩
        have h1 := abs_le.mp hdiff; have h2 := hG j hj
        exact ⟨by linarith only [h1.1, h2.1, sub_mul a δ scale],
               by linarith only [h1.2, h2.2, sub_mul b δ scale]⟩
      · exact Or.inr hg
    have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
    have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
    have hlip1 := (bmStripCDF_lipschitz_left (le_of_lt ha) (by linarith only [hδ_pos] : a ≤ a + δ) hb).2.2
    have hlip2 := (bmStripCDF_lipschitz_right (show 0 < a + δ by linarith only [ha, hδ_pos]) (le_of_lt hb) (by linarith only [hδ_pos] : b ≤ b + δ)).2.2
    have hlip3 := (bmStripCDF_lipschitz_left (show 0 ≤ a - δ by linarith only [ha, hδ_a]) (by linarith only [hδ_pos] : a - δ ≤ a) (show 0 < b - δ by linarith only [hb, hδ_b])).2.2
    have hlip4 := (bmStripCDF_lipschitz_right ha (show 0 ≤ b - δ by linarith only [hb, hδ_b]) (by linarith only [hδ_pos] : b - δ ≤ b)).2.2
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith only [hlo, hbad, hb2, hlip3, hlip4, hδ_ε, hε],
      by linarith only [hup, hbad, hb3, hlip1, hlip2, hδ_ε, hε]⟩
  · intro z hz
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ_uc, hδuc_pos, huc⟩ := bmRangeCDF_uniformContinuous (ε / 4) (by positivity)
    set δ : ℝ := min (z / 4) (δ_uc / 4)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_z : δ ≤ z / 4 := min_le_left _ _
    have hδ_uc : δ ≤ δ_uc / 4 := min_le_right _ _
    obtain ⟨X₁, hh1⟩ := hhaus (mul_pos hδ_pos hscale) (show 0 < ε / 4 by positivity)
    obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (hG_range (show 0 < z - 2 * δ by linarith only [hz, hδ_z]))) (ε / 4) (by positivity)
    obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp (hG_range (show 0 < z + 2 * δ by linarith only [hz, hδ_pos]))) (ε / 4) (by positivity)
    refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    have hbad := hh1 hX1
    have hup : probOddIcc X (fun N => ∀ r₁ ≤ R X, ∀ r₂ ≤ R X, F X r₁ N - F X r₂ N ≤ z * scale) ≤
        probOddIcc X (fun N => ∀ i ≤ m X, ∀ j ≤ m X, G X i N - G X j N ≤ (z + 2 * δ) * scale) +
        probOddIcc X (fun N => ¬ ((∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
          (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale))) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rj X _ _)
      intro N _ hF
      by_cases hg : (∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
          (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale)
      · left; intro i hi j hj
        rcases hg.2 i hi with ⟨r₁, hr₁, hd₁⟩
        rcases hg.2 j hj with ⟨r₂, hr₂, hd₂⟩
        have h1 := (abs_le.mp hd₁).1; have h2 := (abs_le.mp hd₂).2; have h3 := hF r₁ hr₁ r₂ hr₂
        linarith only [h1, h2, h3, add_mul z (2 * δ) scale]
      · exact Or.inr hg
    have hlo : probOddIcc X (fun N => ∀ i ≤ m X, ∀ j ≤ m X, G X i N - G X j N ≤ (z - 2 * δ) * scale) ≤
        probOddIcc X (fun N => ∀ r₁ ≤ R X, ∀ r₂ ≤ R X, F X r₁ N - F X r₂ N ≤ z * scale) +
        probOddIcc X (fun N => ¬ ((∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
          (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale))) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rj X _ _)
      intro N _ hG
      by_cases hg : (∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
          (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale)
      · left; intro r₁ hr₁ r₂ hr₂
        rcases hg.1 r₁ hr₁ with ⟨i, hi, hd₁⟩
        rcases hg.1 r₂ hr₂ with ⟨j, hj, hd₂⟩
        have h1 := (abs_le.mp hd₁).2; have h2 := (abs_le.mp hd₂).1; have h3 := hG i hi j hj
        linarith only [h1, h2, h3, sub_mul z (2 * δ) scale]
      · exact Or.inr hg
    have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
    have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
    have hcont1 := abs_lt.mp (huc z (le_of_lt hz) (z + 2 * δ) (by linarith only [hz, hδ_pos]) (by
      rw [show (z + 2 * δ) - z = 2 * δ by ring, abs_of_pos (by positivity)]
      linarith only [hδ_uc, hδuc_pos]))
    have hcont2 := abs_lt.mp (huc z (le_of_lt hz) (z - 2 * δ) (by linarith only [hz, hδ_z]) (by
      rw [show (z - 2 * δ) - z = -(2 * δ) by ring, abs_neg, abs_of_pos (by positivity)]
      linarith only [hδ_uc, hδuc_pos]))
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith only [hlo, hbad, hb2, hcont2.1, hε],
      by linarith only [hup, hbad, hb3, hcont1.2, hε]⟩

private theorem twoVal_two_pow_mul_rj {M : ℕ} (hodd : Odd M) : ∀ v : ℕ, twoVal (2 ^ v * M) = v := by
  intro v; induction v with
  | zero => simp [twoVal_odd (Nat.odd_iff.mp hodd)]
  | succ v ih =>
      have hMpos : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hodd (by decide))
      have hne : 2 ^ (v + 1) * M ≠ 0 := by positivity
      have hev : (2 ^ (v + 1) * M) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      rw [twoVal_even hne hev, show 2 ^ (v + 1) * M / 2 = 2 ^ v * M by
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)], ih]

private theorem probIcc_tendsto_of_oddIcc_shells_rj (P : ℕ → ℕ → Prop) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hshell : ∀ v : ℕ, Filter.Tendsto (fun X : ℕ => probOddIcc (X / 2 ^ v) (fun M => P X (2 ^ v * M)))
      Filter.atTop (nhds p)) :
    Filter.Tendsto (fun X : ℕ => probIcc X (P X)) Filter.atTop (nhds p) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set K : ℕ := ⌈Real.log (4 / ε) / Real.log 2⌉₊ + 2
  have h2K_gt : 4 / ε < (2 : ℝ) ^ K := by
    have h1 : Real.log (4 / ε) / Real.log 2 < (K : ℝ) := by
      have hc := Nat.le_ceil (Real.log (4 / ε) / Real.log 2)
      have h2 : (⌈Real.log (4 / ε) / Real.log 2⌉₊ : ℝ) + 1 ≤ (K : ℝ) := by
        exact_mod_cast (show ⌈Real.log (4 / ε) / Real.log 2⌉₊ + 1 ≤ K by omega)
      linarith only [hc, h2]
    have h2 := Real.exp_lt_exp.mpr ((div_lt_iff₀ log_two_pos_rj).mp h1)
    rwa [Real.exp_log (by positivity), ← Real.log_pow, Real.exp_log (by positivity)] at h2
  have hshell_X : ∀ v : ℕ, ∃ X_v : ℕ, ∀ X ≥ X_v,
      |probOddIcc (X / 2 ^ v) (fun M => P X (2 ^ v * M)) - p| < ε / 2 := fun v => by
    obtain ⟨X_v, hXv⟩ := (Metric.tendsto_atTop.mp (hshell v)) (ε / 2) (by positivity)
    exact ⟨X_v, fun X hX => by have := hXv X hX; rwa [Real.dist_eq] at this⟩
  choose Xv hXv using hshell_X
  set X₀ : ℕ := max (2 ^ K + 2) ((Finset.range K).sup Xv)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by have : 2 ^ K + 2 ≤ X := le_trans (le_max_left _ _) hX; have := Nat.two_pow_pos K; omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  set S_hi : Finset ℕ := (Finset.Icc 1 X).filter (fun n => K ≤ twoVal n)
  set S_v : ℕ → Finset ℕ := fun v => (oddIcc (X / 2 ^ v)).image (fun M => 2 ^ v * M)
  have hinj : ∀ v : ℕ, Set.InjOn (fun M => 2 ^ v * M) (oddIcc (X / 2 ^ v) : Set ℕ) := fun v a _ b _ h =>
    Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) h
  have hS_v_mem : ∀ v n, n ∈ S_v v ↔ n ∈ Finset.Icc 1 X ∧ twoVal n = v := by
    intro v n; simp only [S_v, Finset.mem_image, oddIcc, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨M, ⟨⟨hM1, hMX⟩, hModd⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos (Nat.two_pow_pos v) hM1, ?_⟩, twoVal_two_pow_mul_rj hModd v⟩
      have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mp hMX; linarith [Nat.mul_comm M (2 ^ v)]
    · rintro ⟨⟨hn1, hnX⟩, htv⟩
      refine ⟨stripTwos n, ⟨⟨stripTwos_pos hn1, ?_⟩, Nat.odd_iff.mpr (stripTwos_mod_two hn1)⟩, ?_⟩
      · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos v), Nat.mul_comm, ← htv, twoVal_mul_stripTwos n]; exact hnX
      · rw [← htv, twoVal_mul_stripTwos n]
  have hpart : Finset.Icc 1 X = S_hi ∪ (Finset.range K).biUnion S_v := by
    ext n; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, S_hi, Finset.mem_filter]
    constructor
    · intro hn
      by_cases hK : K ≤ twoVal n
      · exact Or.inl ⟨hn, hK⟩
      · exact Or.inr ⟨twoVal n, not_le.mp hK, (hS_v_mem (twoVal n) n).mpr ⟨hn, rfl⟩⟩
    · rintro (⟨hn, _⟩ | ⟨v, _, hnv⟩)
      · exact hn
      · exact ((hS_v_mem v n).mp hnv).1
  have hdisj : Disjoint S_hi ((Finset.range K).biUnion S_v) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have hge := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_biUnion.mp h2 with ⟨v, hv, hnv⟩
    have := Finset.mem_range.mp hv; have := ((hS_v_mem v n).mp hnv).2; omega
  have hpair : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S_v := by
    intro v₁ _ v₂ _ hne; show Disjoint (S_v v₁) (S_v v₂)
    rw [Finset.disjoint_left]; intro n h1 h2
    exact hne (((hS_v_mem v₁ n).mp h1).2.symm.trans ((hS_v_mem v₂ n).mp h2).2)
  have hcard_Sv : ∀ v, (S_v v).card = (oddIcc (X / 2 ^ v)).card := fun v => Finset.card_image_of_injOn (hinj v)
  have hcard_Sv_P : ∀ v, (@Finset.filter ℕ (P X) (Classical.decPred _) (S_v v)).card =
      (@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card := by
    intro v
    classical
    have hfilt : @Finset.filter ℕ (P X) (Classical.decPred _) (S_v v) =
        (@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).image (fun M => 2 ^ v * M) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_image, S_v]
      constructor
      · rintro ⟨⟨M, hM, rfl⟩, hp⟩; exact ⟨M, ⟨hM, hp⟩, rfl⟩
      · rintro ⟨M, ⟨hM, hp⟩, rfl⟩; exact ⟨⟨M, hM, rfl⟩, hp⟩
    rw [hfilt]; exact Finset.card_image_of_injOn ((hinj v).mono (fun M hM => (Finset.mem_filter.mp hM).1))
  have hcard_total : (X : ℝ) = (S_hi.card : ℝ) + ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
    have hnat : X = S_hi.card + ∑ v ∈ Finset.range K, (oddIcc (X / 2 ^ v)).card := by
      calc X = (Finset.Icc 1 X).card := by rw [Nat.card_Icc]; omega
        _ = S_hi.card + ∑ v ∈ Finset.range K, (S_v v).card := by
              rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair]
        _ = S_hi.card + ∑ v ∈ Finset.range K, (oddIcc (X / 2 ^ v)).card := by
              congr 1; exact Finset.sum_congr rfl fun v _ => hcard_Sv v
    exact_mod_cast hnat
  have hcard_P : ((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) =
      ((@Finset.filter ℕ (P X) (Classical.decPred _) S_hi).card : ℝ) +
        ∑ v ∈ Finset.range K, ((@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) := by
    have hpartP : @Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X) =
        (@Finset.filter ℕ (P X) (Classical.decPred _) S_hi) ∪
          (Finset.range K).biUnion (fun v => @Finset.filter ℕ (P X) (Classical.decPred _) (S_v v)) := by
      rw [hpart, Finset.filter_union, Finset.filter_biUnion]
    have hdisjP : Disjoint (@Finset.filter ℕ (P X) (Classical.decPred _) S_hi)
        ((Finset.range K).biUnion (fun v => @Finset.filter ℕ (P X) (Classical.decPred _) (S_v v))) := by
      classical
      rw [← Finset.filter_biUnion]; exact Finset.disjoint_filter_filter hdisj
    have hpairP : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
        (fun v => @Finset.filter ℕ (P X) (Classical.decPred _) (S_v v)) := by
      classical
      exact fun v₁ hv₁ v₂ hv₂ hne => Finset.disjoint_filter_filter (hpair hv₁ hv₂ hne)
    have hnat : (@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card =
        (@Finset.filter ℕ (P X) (Classical.decPred _) S_hi).card +
          ∑ v ∈ Finset.range K, (@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card := by
      rw [hpartP, Finset.card_union_of_disjoint hdisjP, Finset.card_biUnion hpairP]
      congr 1; exact Finset.sum_congr rfl fun v _ => hcard_Sv_P v
    exact_mod_cast hnat
  have hShi_le : (S_hi.card : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K := by
    have hsub : S_hi ⊆ (Finset.Icc 1 (X / 2 ^ K)).image (fun q => 2 ^ K * q) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hKge⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
      have hdvd : 2 ^ K ∣ n := by rw [← twoVal_mul_stripTwos n]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hKge) _
      refine Finset.mem_image.mpr ⟨n / 2 ^ K, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnX⟩, Nat.mul_div_cancel' hdvd⟩
      rcases hdvd with ⟨q, hq⟩
      have hqpos : 1 ≤ q := by
        by_contra h0; have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq; omega
      rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos K)]; exact hqpos
    have hnat : S_hi.card ≤ X / 2 ^ K := by
      calc S_hi.card ≤ ((Finset.Icc 1 (X / 2 ^ K)).image (fun q => 2 ^ K * q)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (X / 2 ^ K)).card := Finset.card_image_le
        _ = X / 2 ^ K := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ K by positivity)]
    have hmul : S_hi.card * 2 ^ K ≤ X := le_trans (Nat.mul_le_mul_right (2 ^ K) hnat) (Nat.div_mul_le_self X (2 ^ K))
    exact_mod_cast hmul
  have hnum : |((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) - p * (X : ℝ)| ≤
      (ε / 2) * (X : ℝ) + (S_hi.card : ℝ) := by
    have hsplit : ((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) - p * (X : ℝ) =
        (((@Finset.filter ℕ (P X) (Classical.decPred _) S_hi).card : ℝ) - p * (S_hi.card : ℝ)) +
          ∑ v ∈ Finset.range K,
            (((@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) -
              p * ((oddIcc (X / 2 ^ v)).card : ℝ)) := by
      rw [hcard_P, hcard_total, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    have hcore : |((@Finset.filter ℕ (P X) (Classical.decPred _) S_hi).card : ℝ) - p * (S_hi.card : ℝ)| ≤ (S_hi.card : ℝ) := by
      classical
      have hle : ((@Finset.filter ℕ (P X) (Classical.decPred _) S_hi).card : ℝ) ≤ (S_hi.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_filter_le _ _)
      have hnn1 : (0 : ℝ) ≤ ((@Finset.filter ℕ (P X) (Classical.decPred _) S_hi).card : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ (S_hi.card : ℝ) := Nat.cast_nonneg _
      exact abs_le.mpr ⟨by nlinarith only [hp0, hp1, hnn1, hnn2], by nlinarith only [hp0, hle, hnn2]⟩
    have hsum_le : |∑ v ∈ Finset.range K,
          (((@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) -
            p * ((oddIcc (X / 2 ^ v)).card : ℝ))| ≤
        (ε / 2) * ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
      calc _ ≤ ∑ v ∈ Finset.range K,
              |((@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) -
                p * ((oddIcc (X / 2 ^ v)).card : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ Finset.range K, (ε / 2) * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
              apply Finset.sum_le_sum; intro v hv
              by_cases hc : (oddIcc (X / 2 ^ v)).card = 0
              · have hf0 : (@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card = 0 := by
                  classical
                  exact Nat.eq_zero_of_le_zero (hc ▸ Finset.card_filter_le _ _)
                rw [hc, hf0]; simp
              · have hc_pos : (0 : ℝ) < ((oddIcc (X / 2 ^ v)).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
                have hXv_le : Xv v ≤ X := le_trans (Finset.le_sup (f := Xv) hv) (le_trans (le_max_right _ _) hX)
                have hsh := hXv v X hXv_le
                unfold probOddIcc at hsh
                have heq : ((@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) -
                    p * ((oddIcc (X / 2 ^ v)).card : ℝ) =
                    (((@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) /
                      ((oddIcc (X / 2 ^ v)).card : ℝ) - p) * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
                  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hc_pos)]
                rw [heq, abs_mul, abs_of_pos hc_pos]
                exact mul_le_mul_of_nonneg_right (le_of_lt hsh) (le_of_lt hc_pos)
        _ = (ε / 2) * ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by rw [Finset.mul_sum]
    have hsum_le_X : ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
      linarith only [hcard_total, Nat.cast_nonneg (α := ℝ) S_hi.card]
    have htri := abs_add_le
      (((@Finset.filter ℕ (P X) (Classical.decPred _) S_hi).card : ℝ) - p * (S_hi.card : ℝ))
      (∑ v ∈ Finset.range K,
        (((@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) -
          p * ((oddIcc (X / 2 ^ v)).card : ℝ)))
    have hmul_X := mul_le_mul_of_nonneg_left hsum_le_X (show 0 ≤ ε / 2 by positivity)
    linarith only [htri, hcore, hsum_le, hmul_X]
  rw [Real.dist_eq]; unfold probIcc
  have hdiv : |((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) / (X : ℝ) - p| =
      |((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) - p * (X : ℝ)| / (X : ℝ) := by
    have heq : ((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) / (X : ℝ) - p =
        (((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) - p * (X : ℝ)) / (X : ℝ) := by
      rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hX_pos)]
    rw [heq, abs_div, abs_of_pos hX_pos]
  rw [hdiv, div_lt_iff₀ hX_pos]
  have h1_lt : 1 / (2 : ℝ) ^ K < ε / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hmul := (div_lt_iff₀ hε).mp h2K_gt
    have hrew : ε * (2 : ℝ) ^ K = (2 : ℝ) ^ K * ε := mul_comm _ _
    linarith only [hmul, hrew]
  have hShi_lt : (S_hi.card : ℝ) < (ε / 2) * (X : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right h1_lt hX_pos
    rw [one_div_mul_eq_div] at h1
    linarith only [hShi_le, h1]
  linarith only [hnum, hShi_lt]

private theorem probIcc_strip_and_range_of_shell_hausdorff_rj
    (F : ℕ → ℕ → ℕ → ℝ) (R : ℕ → ℕ) {scale : ℝ} (hscale : 0 < scale)
    (hshell_det : ∀ (v : ℕ) {δ : ℝ}, 0 < δ → ∃ X₀ : ℕ, 2 * 2 ^ v + 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let Y := X / 2 ^ v
      let α := Real.sqrt (Real.log (Y : ℝ)) / Real.sqrt (Real.log (X : ℝ))
      (1 / 2 : ℝ) ≤ α ∧ α ≤ 1 ∧ 1 - α ≤ δ ∧
      ∀ M : ℕ, 1 ≤ M →
        (∀ r ≤ R X, ∃ r' ≤ R Y, |F X r (2 ^ v * M) - α * F Y r' M| ≤ δ) ∧
        (∀ r' ≤ R Y, ∃ r ≤ R X, |F X r (2 ^ v * M) - α * F Y r' M| ≤ δ))
    (hodd_strip : ∀ {a b : ℝ}, 0 < a → 0 < b →
      Filter.Tendsto (fun Y => probOddIcc Y (fun M =>
        ∀ r ≤ R Y, -(a * scale) ≤ F Y r M ∧ F Y r M ≤ b * scale))
        Filter.atTop (nhds (bmStripCDF a b)))
    (hodd_range : ∀ {z : ℝ}, 0 < z →
      Filter.Tendsto (fun Y => probOddIcc Y (fun M =>
        ∀ r₁ ≤ R Y, ∀ r₂ ≤ R Y, F Y r₁ M - F Y r₂ M ≤ z * scale))
        Filter.atTop (nhds (bmRangeCDF z))) :
    (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      Filter.Tendsto (fun X => probIcc X (fun n =>
        ∀ r ≤ R X, -(a * scale) ≤ F X r n ∧ F X r n ≤ b * scale))
        Filter.atTop (nhds (bmStripCDF a b))) ∧
    (∀ {z : ℝ}, 0 ≤ z →
      Filter.Tendsto (fun X => probIcc X (fun n =>
        ∀ r₁ ≤ R X, ∀ r₂ ≤ R X, F X r₁ n - F X r₂ n ≤ z * scale))
        Filter.atTop (nhds (bmRangeCDF z))) := by
  have hdiv_tendsto : ∀ v : ℕ, Filter.Tendsto (fun X : ℕ => X / 2 ^ v) Filter.atTop Filter.atTop := fun v =>
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b * 2 ^ v, fun X hX => (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr hX⟩
  have hstrip_pos : ∀ {a b : ℝ}, 0 < a → 0 < b →
      Filter.Tendsto (fun X => probIcc X (fun n =>
        ∀ r ≤ R X, -(a * scale) ≤ F X r n ∧ F X r n ≤ b * scale))
        Filter.atTop (nhds (bmStripCDF a b)) := by
    intro a b ha hb
    refine probIcc_tendsto_of_oddIcc_shells_rj
      (fun X n => ∀ r ≤ R X, -(a * scale) ≤ F X r n ∧ F X r n ≤ b * scale)
      (bmStripCDF_nonneg a b) (bmStripCDF_le_one a b) (fun v => ?_)
    rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (min (a / 4) (b / 4)) (ε / 32)
    have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have hδ_a : δ ≤ a / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_b : δ ≤ b / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_ε : δ ≤ ε / 32 := min_le_right _ _
    set δ_det : ℝ := min (δ * scale / 2) (δ / (2 * (max a b + 1)))
    have hδdet_pos : 0 < δ_det := lt_min (by positivity) (div_pos hδ_pos (mul_pos (by norm_num) (by linarith only [le_max_left a b, ha])))
    obtain ⟨X₁, _, hdet⟩ := hshell_det v hδdet_pos
    obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp ((hodd_strip
      (show 0 < a - 2 * δ by linarith only [ha, hδ_a])
      (show 0 < b - 2 * δ by linarith only [hb, hδ_b])).comp (hdiv_tendsto v))) (ε / 4) (by positivity)
    obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp ((hodd_strip
      (show 0 < a + 2 * δ by linarith only [ha, hδ_pos])
      (show 0 < b + 2 * δ by linarith only [hb, hδ_pos])).comp (hdiv_tendsto v))) (ε / 4) (by positivity)
    refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    obtain ⟨hα_lo, hα_le1, h1mα, hM_det⟩ := hdet hX1
    set Y : ℕ := X / 2 ^ v with hY_def
    set α : ℝ := Real.sqrt (Real.log (Y : ℝ)) / Real.sqrt (Real.log (X : ℝ))
    have hα_pos : 0 < α := by linarith only [hα_lo]
    have hup_gen : ∀ u : ℝ, 0 < u → u ≤ max a b → δ ≤ u / 4 → (u + δ_det / scale) / α ≤ u + 2 * δ := by
      intro u hu humax hδu
      rw [div_le_iff₀ hα_pos]
      have h1 : δ_det / scale ≤ δ / 2 := (div_le_iff₀ hscale).mpr (by linarith only [min_le_left (δ * scale / 2) (δ / (2 * (max a b + 1)))])
      have h2 : (1 - α) * (u + 2 * δ) ≤ δ := by
        have h3 : 1 - α ≤ δ / (2 * (max a b + 1)) := le_trans h1mα (min_le_right _ _)
        have h4 : u + 2 * δ ≤ 2 * (max a b + 1) := by linarith only [hu, humax, hδu]
        have h5 := mul_le_mul h3 h4 (by linarith only [hu, hδ_pos]) (by positivity)
        rwa [div_mul_cancel₀ _ (show 2 * (max a b + 1) ≠ 0 by linarith only [hu, humax])] at h5
      have hexp : (1 - α) * (u + 2 * δ) = (u + 2 * δ) - (u + 2 * δ) * α := by ring
      linarith only [h1, h2, hexp, hδ_pos]
    have hlo_gen : ∀ u : ℝ, 0 < u → δ ≤ u / 4 → α * ((u - 2 * δ) * scale) + δ_det ≤ u * scale := by
      intro u hu hδu
      have h1 : δ_det ≤ δ * scale / 2 := min_le_left _ _
      have h2 : α * ((u - 2 * δ) * scale) ≤ (u - 2 * δ) * scale :=
        mul_le_of_le_one_left (mul_nonneg (by linarith only [hu, hδu]) (le_of_lt hscale)) hα_le1
      have h3 : (u - 2 * δ) * scale + δ * scale / 2 ≤ u * scale := by
        have := mul_le_mul_of_nonneg_right (show (u - 2 * δ) + δ / 2 ≤ u by linarith only [hδ_pos]) (le_of_lt hscale)
        linarith only [this, add_mul (u - 2 * δ) (δ / 2) scale]
      linarith only [h1, h2, h3]
    have hup_a := hup_gen a ha (le_max_left a b) hδ_a
    have hup_b := hup_gen b hb (le_max_right a b) hδ_b
    have hlo_a := hlo_gen a ha hδ_a
    have hlo_b := hlo_gen b hb hδ_b
    have hup : probOddIcc Y (fun M => ∀ r ≤ R X, -(a * scale) ≤ F X r (2 ^ v * M) ∧ F X r (2 ^ v * M) ≤ b * scale) ≤
        probOddIcc Y (fun M => ∀ r' ≤ R Y, -((a + 2 * δ) * scale) ≤ F Y r' M ∧ F Y r' M ≤ (b + 2 * δ) * scale) := by
      apply probOddIcc_mono; intro M hM hF r' hr'
      have hM1 : 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
      rcases (hM_det M hM1).2 r' hr' with ⟨r, hr, hdiff⟩
      have hd := abs_le.mp hdiff; have hfr := hF r hr
      constructor
      · have h3 : α * (-F Y r' M) ≤ (a + δ_det / scale) * scale := by
          rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hscale)]; linarith only [hd.2, hfr.1]
        have h4 : -F Y r' M ≤ ((a + δ_det / scale) / α) * scale := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos, mul_comm]; exact h3
        have h5 := le_trans h4 (mul_le_mul_of_nonneg_right hup_a (le_of_lt hscale))
        linarith only [h5]
      · have h3 : α * F Y r' M ≤ (b + δ_det / scale) * scale := by
          rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hscale)]; linarith only [hd.1, hfr.2]
        have h4 : F Y r' M ≤ ((b + δ_det / scale) / α) * scale := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos, mul_comm]; exact h3
        exact le_trans h4 (mul_le_mul_of_nonneg_right hup_b (le_of_lt hscale))
    have hlo : probOddIcc Y (fun M => ∀ r' ≤ R Y, -((a - 2 * δ) * scale) ≤ F Y r' M ∧ F Y r' M ≤ (b - 2 * δ) * scale) ≤
        probOddIcc Y (fun M => ∀ r ≤ R X, -(a * scale) ≤ F X r (2 ^ v * M) ∧ F X r (2 ^ v * M) ≤ b * scale) := by
      apply probOddIcc_mono; intro M hM hF r hr
      have hM1 : 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
      rcases (hM_det M hM1).1 r hr with ⟨r', hr', hdiff⟩
      have hd := abs_le.mp hdiff; have hfr := hF r' hr'
      have h1 := mul_le_mul_of_nonneg_left hfr.1 (le_of_lt hα_pos)
      have h2 := mul_le_mul_of_nonneg_left hfr.2 (le_of_lt hα_pos)
      exact ⟨by linarith only [hd.1, h1, hlo_a], by linarith only [hd.2, h2, hlo_b]⟩
    have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
    have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
    dsimp only [Function.comp] at hb2 hb3; rw [← hY_def] at hb2 hb3
    have hlip1 := (bmStripCDF_lipschitz_left (le_of_lt ha) (by linarith only [hδ_pos] : a ≤ a + 2 * δ) hb).2.2
    have hlip2 := (bmStripCDF_lipschitz_right (show 0 < a + 2 * δ by linarith only [ha, hδ_pos]) (le_of_lt hb) (by linarith only [hδ_pos] : b ≤ b + 2 * δ)).2.2
    have hlip3 := (bmStripCDF_lipschitz_left (show 0 ≤ a - 2 * δ by linarith only [ha, hδ_a]) (by linarith only [hδ_pos] : a - 2 * δ ≤ a) (show 0 < b - 2 * δ by linarith only [hb, hδ_b])).2.2
    have hlip4 := (bmStripCDF_lipschitz_right ha (show 0 ≤ b - 2 * δ by linarith only [hb, hδ_b]) (by linarith only [hδ_pos] : b - 2 * δ ≤ b)).2.2
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith only [hlo, hb2, hlip3, hlip4, hδ_ε, hε],
      by linarith only [hup, hb3, hlip1, hlip2, hδ_ε, hε]⟩
  have hrange_pos : ∀ {z : ℝ}, 0 < z →
      Filter.Tendsto (fun X => probIcc X (fun n =>
        ∀ r₁ ≤ R X, ∀ r₂ ≤ R X, F X r₁ n - F X r₂ n ≤ z * scale))
        Filter.atTop (nhds (bmRangeCDF z)) := by
    intro z hz
    refine probIcc_tendsto_of_oddIcc_shells_rj
      (fun X n => ∀ r₁ ≤ R X, ∀ r₂ ≤ R X, F X r₁ n - F X r₂ n ≤ z * scale)
      (bmRangeCDF_nonneg z) (bmRangeCDF_le_one z) (fun v => ?_)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ_uc, hδuc_pos, huc⟩ := bmRangeCDF_uniformContinuous (ε / 4) (by positivity)
    set δ : ℝ := min (z / 4) (δ_uc / 4)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_z : δ ≤ z / 4 := min_le_left _ _
    have hδ_uc : δ ≤ δ_uc / 4 := min_le_right _ _
    set δ_det : ℝ := min (δ * scale / 4) (δ / (2 * (z + 1)))
    have hδdet_pos : 0 < δ_det := lt_min (by positivity) (by positivity)
    obtain ⟨X₁, _, hdet⟩ := hshell_det v hδdet_pos
    obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp ((hodd_range (show 0 < z - 2 * δ by linarith only [hz, hδ_z])).comp (hdiv_tendsto v))) (ε / 4) (by positivity)
    obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp ((hodd_range (show 0 < z + 2 * δ by linarith only [hz, hδ_pos])).comp (hdiv_tendsto v))) (ε / 4) (by positivity)
    refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    obtain ⟨hα_lo, hα_le1, h1mα, hM_det⟩ := hdet hX1
    set Y : ℕ := X / 2 ^ v with hY_def
    set α : ℝ := Real.sqrt (Real.log (Y : ℝ)) / Real.sqrt (Real.log (X : ℝ))
    have hα_pos : 0 < α := by linarith only [hα_lo]
    have hup_ineq : (z + 2 * δ_det / scale) / α ≤ z + 2 * δ := by
      rw [div_le_iff₀ hα_pos]
      have h1 : 2 * δ_det / scale ≤ δ / 2 := (div_le_iff₀ hscale).mpr (by linarith only [min_le_left (δ * scale / 4) (δ / (2 * (z + 1)))])
      have h2 : (1 - α) * (z + 2 * δ) ≤ δ := by
        have h3 : 1 - α ≤ δ / (2 * (z + 1)) := le_trans h1mα (min_le_right _ _)
        have h4 : z + 2 * δ ≤ 2 * (z + 1) := by linarith only [hz, hδ_z]
        have h5 := mul_le_mul h3 h4 (by linarith only [hz, hδ_pos]) (by positivity)
        rwa [div_mul_cancel₀ _ (show 2 * (z + 1) ≠ 0 by linarith only [hz])] at h5
      have hexp : (1 - α) * (z + 2 * δ) = (z + 2 * δ) - (z + 2 * δ) * α := by ring
      linarith only [h1, h2, hexp, hδ_pos]
    have hlo_ineq : α * ((z - 2 * δ) * scale) + 2 * δ_det ≤ z * scale := by
      have h1 : 2 * δ_det ≤ δ * scale / 2 := by linarith only [min_le_left (δ * scale / 4) (δ / (2 * (z + 1)))]
      have h2 : α * ((z - 2 * δ) * scale) ≤ (z - 2 * δ) * scale :=
        mul_le_of_le_one_left (mul_nonneg (by linarith only [hz, hδ_z]) (le_of_lt hscale)) hα_le1
      have h3 : (z - 2 * δ) * scale + δ * scale / 2 ≤ z * scale := by
        have := mul_le_mul_of_nonneg_right (show (z - 2 * δ) + δ / 2 ≤ z by linarith only [hδ_pos]) (le_of_lt hscale)
        linarith only [this, add_mul (z - 2 * δ) (δ / 2) scale]
      linarith only [h1, h2, h3]
    have hup : probOddIcc Y (fun M => ∀ r₁ ≤ R X, ∀ r₂ ≤ R X, F X r₁ (2 ^ v * M) - F X r₂ (2 ^ v * M) ≤ z * scale) ≤
        probOddIcc Y (fun M => ∀ r₁' ≤ R Y, ∀ r₂' ≤ R Y, F Y r₁' M - F Y r₂' M ≤ (z + 2 * δ) * scale) := by
      apply probOddIcc_mono; intro M hM hF r₁' hr₁' r₂' hr₂'
      have hM1 : 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
      rcases (hM_det M hM1).2 r₁' hr₁' with ⟨r₁, hr₁, hd₁⟩
      rcases (hM_det M hM1).2 r₂' hr₂' with ⟨r₂, hr₂, hd₂⟩
      have h1 := (abs_le.mp hd₁).1; have h2 := (abs_le.mp hd₂).2; have h3 := hF r₁ hr₁ r₂ hr₂
      have h4 : α * (F Y r₁' M - F Y r₂' M) ≤ (z + 2 * δ_det / scale) * scale := by
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hscale)]; linarith only [h1, h2, h3, mul_sub α (F Y r₁' M) (F Y r₂' M)]
      have h5 : F Y r₁' M - F Y r₂' M ≤ ((z + 2 * δ_det / scale) / α) * scale := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos, mul_comm]; exact h4
      exact le_trans h5 (mul_le_mul_of_nonneg_right hup_ineq (le_of_lt hscale))
    have hlo : probOddIcc Y (fun M => ∀ r₁' ≤ R Y, ∀ r₂' ≤ R Y, F Y r₁' M - F Y r₂' M ≤ (z - 2 * δ) * scale) ≤
        probOddIcc Y (fun M => ∀ r₁ ≤ R X, ∀ r₂ ≤ R X, F X r₁ (2 ^ v * M) - F X r₂ (2 ^ v * M) ≤ z * scale) := by
      apply probOddIcc_mono; intro M hM hF r₁ hr₁ r₂ hr₂
      have hM1 : 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
      rcases (hM_det M hM1).1 r₁ hr₁ with ⟨r₁', hr₁', hd₁⟩
      rcases (hM_det M hM1).1 r₂ hr₂ with ⟨r₂', hr₂', hd₂⟩
      have h1 := (abs_le.mp hd₁).2; have h2 := (abs_le.mp hd₂).1
      have h3 := mul_le_mul_of_nonneg_left (hF r₁' hr₁' r₂' hr₂') (le_of_lt hα_pos)
      linarith only [h1, h2, h3, hlo_ineq, mul_sub α (F Y r₁' M) (F Y r₂' M)]
    have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
    have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
    dsimp only [Function.comp] at hb2 hb3; rw [← hY_def] at hb2 hb3
    have hcont1 := abs_lt.mp (huc z (le_of_lt hz) (z + 2 * δ) (by linarith only [hz, hδ_pos]) (by
      rw [show (z + 2 * δ) - z = 2 * δ by ring, abs_of_pos (by positivity)]
      linarith only [hδ_uc, hδuc_pos]))
    have hcont2 := abs_lt.mp (huc z (le_of_lt hz) (z - 2 * δ) (by linarith only [hz, hδ_z]) (by
      rw [show (z - 2 * δ) - z = -(2 * δ) by ring, abs_neg, abs_of_pos (by positivity)]
      linarith only [hδ_uc, hδuc_pos]))
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith only [hlo, hb2, hcont2.1, hε], by linarith only [hup, hb3, hcont1.2, hε]⟩
  constructor
  · intro a b ha hb
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [bmStripCDF_nonpos_left le_rfl, Metric.tendsto_atTop]; intro ε hε
      set u : ℝ := ε / 4; have hu : 0 < u := by positivity
      obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (hstrip_pos hu (show 0 < b + 1 by linarith only [hb]))) (ε / 4) (by positivity)
      refine ⟨X₀, fun X hX => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (probIcc_nonneg X _)]
      have hmono : probIcc X (fun n => ∀ r ≤ R X, -(0 * scale) ≤ F X r n ∧ F X r n ≤ b * scale) ≤
          probIcc X (fun n => ∀ r ≤ R X, -(u * scale) ≤ F X r n ∧ F X r n ≤ (b + 1) * scale) :=
        probIcc_mono X fun n _ hn r hr =>
          ⟨le_trans (by rw [zero_mul, neg_zero]; linarith [mul_pos hu hscale]) (hn r hr).1,
           le_trans (hn r hr).2 (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hscale))⟩
      have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
      have hlip := (bmStripCDF_lipschitz_left le_rfl (le_of_lt hu) (show 0 < b + 1 by linarith only [hb])).2.2
      rw [bmStripCDF_nonpos_left le_rfl, sub_zero, sub_zero] at hlip
      dsimp only [u] at hlip; linarith only [hmono, hbd, hlip, hε]
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [bmStripCDF_nonpos_right a le_rfl, Metric.tendsto_atTop]; intro ε hε
        set v : ℝ := ε / 4; have hv : 0 < v := by positivity
        obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (hstrip_pos ha_pos hv)) (ε / 4) (by positivity)
        refine ⟨X₀, fun X hX => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (probIcc_nonneg X _)]
        have hmono : probIcc X (fun n => ∀ r ≤ R X, -(a * scale) ≤ F X r n ∧ F X r n ≤ 0 * scale) ≤
            probIcc X (fun n => ∀ r ≤ R X, -(a * scale) ≤ F X r n ∧ F X r n ≤ v * scale) :=
          probIcc_mono X fun n _ hn r hr =>
            ⟨(hn r hr).1, le_trans (hn r hr).2 (mul_le_mul_of_nonneg_right (le_of_lt hv) (le_of_lt hscale))⟩
        have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
        have hlip := (bmStripCDF_lipschitz_right ha_pos le_rfl (le_of_lt hv)).2.2
        rw [bmStripCDF_nonpos_right a le_rfl, sub_zero, sub_zero] at hlip
        dsimp only [v] at hlip; linarith only [hmono, hbd, hlip, hε]
      · exact hstrip_pos ha_pos hb_pos
  · intro z hz
    rcases eq_or_lt_of_le hz with rfl | hz_pos
    · rw [bmRangeCDF_nonpos le_rfl, Metric.tendsto_atTop]; intro ε hε
      set u : ℝ := ε / 4; have hu : 0 < u := by positivity
      obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (hrange_pos hu)) (ε / 4) (by positivity)
      refine ⟨X₀, fun X hX => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (probIcc_nonneg X _)]
      have hmono : probIcc X (fun n => ∀ r₁ ≤ R X, ∀ r₂ ≤ R X, F X r₁ n - F X r₂ n ≤ 0 * scale) ≤
          probIcc X (fun n => ∀ r₁ ≤ R X, ∀ r₂ ≤ R X, F X r₁ n - F X r₂ n ≤ u * scale) :=
        probIcc_mono X fun n _ hn r₁ hr₁ r₂ hr₂ =>
          le_trans (hn r₁ hr₁ r₂ hr₂) (mul_le_mul_of_nonneg_right (le_of_lt hu) (le_of_lt hscale))
      have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
      have hle_sup : bmRangeCDF u ≤ bmSupCDF u := bmRangeCDF_le_bmSupCDF u
      have hlip := bmSupCDF_lipschitz le_rfl (le_of_lt hu)
      rw [bmSupCDF_nonpos le_rfl, sub_zero, sub_zero] at hlip
      dsimp only [u] at hlip; linarith only [hmono, hbd, hle_sup, hlip.2.1, hlip.2.2, hε]
    · exact hrange_pos hz_pos

/-! #### Deterministic Step Bounds & Hausdorff Couplings for Compressed & Standard Collatz -/

private theorem compIter_two_pow_mul_le_rj (M : ℕ) :
    ∀ {v r : ℕ}, r ≤ v → compIter r (2 ^ v * M) = 2 ^ (v - r) * M := by
  intro v r; induction r generalizing v with
  | zero => intro _; simp [compIter_zero]
  | succ r ih =>
      intro hr
      have hv1 : 1 ≤ v := by omega
      have hpow : 2 ^ v * M = 2 * (2 ^ (v - 1) * M) := by
        calc 2 ^ v * M = 2 ^ ((v - 1) + 1) * M := by rw [Nat.sub_add_cancel hv1]
          _ = 2 * (2 ^ (v - 1) * M) := by rw [pow_succ', mul_assoc]
      rw [compIter_succ, hpow, compStep_even (Nat.mul_mod_right 2 _), Nat.mul_div_cancel_left _ (by norm_num),
        ih (by omega), show v - 1 - r = v - (r + 1) by omega]

private theorem collatzIter_two_pow_mul_le_rj (M : ℕ) :
    ∀ {v r : ℕ}, r ≤ v → collatzIter r (2 ^ v * M) = 2 ^ (v - r) * M := by
  intro v r; induction r generalizing v with
  | zero => intro _; simp [collatzIter_zero]
  | succ r ih =>
      intro hr
      have hv1 : 1 ≤ v := by omega
      have hpow : 2 ^ v * M = 2 * (2 ^ (v - 1) * M) := by
        calc 2 ^ v * M = 2 ^ ((v - 1) + 1) * M := by rw [Nat.sub_add_cancel hv1]
          _ = 2 * (2 ^ (v - 1) * M) := by rw [pow_succ', mul_assoc]
      rw [collatzIter_succ, hpow, collatzStep_even (Nat.mul_mod_right 2 _), Nat.mul_div_cancel_left _ (by norm_num),
        ih (by omega), show v - 1 - r = v - (r + 1) by omega]

private theorem compIter_log_step_bound_rj {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ, 1 ≤ compIter k m ∧ |Real.log (compIter k m : ℝ) - Real.log (m : ℝ)| ≤ (k : ℝ) * Real.log 2 := by
  have h1step : ∀ {n : ℕ}, 1 ≤ n →
      1 ≤ compStep n ∧ |Real.log (compStep n : ℝ) - Real.log (n : ℝ)| ≤ Real.log 2 := by
    intro n hn
    have hpos : 1 ≤ compStep n := compStep_pos hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hstep_pos : (0 : ℝ) < (compStep n : ℝ) := Nat.cast_pos.mpr hpos
    have hbounds : (n : ℝ) / 2 ≤ (compStep n : ℝ) ∧ (compStep n : ℝ) ≤ 2 * (n : ℝ) := by
      rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
      · rw [compStep_even hev]
        have h2 : 2 * (n / 2) = n := by omega
        have h2R : 2 * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h2
        exact ⟨by linarith only [h2R], by linarith only [h2R, hn_pos]⟩
      · rw [compStep_odd hodd]
        have h2 : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
        have h2R : 2 * (((3 * n + 1) / 2 : ℕ) : ℝ) = 3 * (n : ℝ) + 1 := by exact_mod_cast h2
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        exact ⟨by linarith only [h2R, hn1], by linarith only [h2R, hn1]⟩
    refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
    · have hlog := Real.log_le_log (by positivity) hbounds.1
      rw [Real.log_div (ne_of_gt hn_pos) (by norm_num)] at hlog
      linarith only [hlog]
    · have hlog := Real.log_le_log hstep_pos hbounds.2
      rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos)] at hlog
      linarith only [hlog]
  intro k; induction k with
  | zero => simp [compIter_zero, hm]
  | succ k ih =>
      rcases ih with ⟨hpos_k, hlog_k⟩
      rcases h1step hpos_k with ⟨hpos_s, hlog_s⟩
      rw [compIter_succ']
      refine ⟨hpos_s, ?_⟩
      have htri := abs_sub_le (Real.log (compStep (compIter k m) : ℝ)) (Real.log (compIter k m : ℝ)) (Real.log (m : ℝ))
      push_cast; linarith only [htri, hlog_s, hlog_k]

private theorem collatzIter_log_step_bound_rj {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ, 1 ≤ collatzIter k m ∧ |Real.log (collatzIter k m : ℝ) - Real.log (m : ℝ)| ≤ 2 * (k : ℝ) * Real.log 2 := by
  have h1step : ∀ {n : ℕ}, 1 ≤ n →
      1 ≤ collatzStep n ∧ |Real.log (collatzStep n : ℝ) - Real.log (n : ℝ)| ≤ 2 * Real.log 2 := by
    intro n hn
    have hpos : 1 ≤ collatzStep n := collatzStep_pos hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hstep_pos : (0 : ℝ) < (collatzStep n : ℝ) := Nat.cast_pos.mpr hpos
    have hbounds : (n : ℝ) / 2 ≤ (collatzStep n : ℝ) ∧ (collatzStep n : ℝ) ≤ 4 * (n : ℝ) := by
      rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
      · rw [collatzStep_even hev]
        have h2 : 2 * (n / 2) = n := by omega
        have h2R : 2 * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h2
        exact ⟨by linarith only [h2R], by linarith only [h2R, hn_pos]⟩
      · rw [collatzStep_odd hodd]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        push_cast; exact ⟨by linarith only [hn1], by linarith only [hn1]⟩
    refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
    · have hlog := Real.log_le_log (by positivity) hbounds.1
      rw [Real.log_div (ne_of_gt hn_pos) (by norm_num)] at hlog
      linarith only [hlog, log_two_pos_rj]
    · have hlog := Real.log_le_log hstep_pos hbounds.2
      rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
      push_cast at hlog; linarith only [hlog]
  intro k; induction k with
  | zero => simp [collatzIter_zero, hm]
  | succ k ih =>
      rcases ih with ⟨hpos_k, hlog_k⟩
      rcases h1step hpos_k with ⟨hpos_s, hlog_s⟩
      rw [collatzIter_succ']
      refine ⟨hpos_s, ?_⟩
      have htri := abs_sub_le (Real.log (collatzStep (collatzIter k m) : ℝ)) (Real.log (collatzIter k m : ℝ)) (Real.log (m : ℝ))
      push_cast; linarith only [htri, hlog_s, hlog_k]

private theorem comp_between_landmarks_rj {X N j r : ℕ} (hX2 : 2 ≤ X) (hodd : Odd N)
    (hlo : (syracuseVals j N).sum ≤ r) (hhi : r ≤ (syracuseVals (j + 1) N).sum) :
    |compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N - Real.sqrt 2 * syrWalkVal_rj X j N| ≤
      (|Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)| +
        2 * (syracuseVal (syracuseIter j N) : ℝ) * Real.log 2) /
      ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) := by
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hden_pos : 0 < (Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ)) :=
    mul_pos (div_pos log_three_pos_rj (by norm_num)) (Real.sqrt_pos.mpr hL_pos)
  set S_j : ℕ := (syracuseVals j N).sum
  set v_j : ℕ := syracuseVal (syracuseIter j N)
  have hS_succ : (syracuseVals (j + 1) N).sum = S_j + v_j := syracuseVals_sum_succ j N
  set t : ℕ := r - S_j
  have ht_le : t ≤ v_j := by omega
  have hcomp_eq : compIter r N = compIter t (syracuseIter j N) := by
    rw [show r = t + S_j by omega, compIter_add, compIter_syracuseVals_eq (Nat.odd_iff.mp hodd) j]
  have hlog_step := (compIter_log_step_bound_rj (syracuseIter_pos_of_odd (k := j) hodd) t).2
  rw [← hcomp_eq] at hlog_step
  set Δ : ℝ := Real.log (syracuseIter j N : ℝ) -
    (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - (S_j : ℝ) * Real.log 2)
  have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hrt2 : Real.sqrt (2 * Real.log (X : ℝ)) = Real.sqrt 2 * Real.sqrt (Real.log (X : ℝ)) :=
    Real.sqrt_mul (by norm_num) _
  have hwalk_eq : Real.sqrt 2 * syrWalkVal_rj X j N =
      ((Real.log 3 / 2) * (2 * (j : ℝ) - (S_j : ℝ))) / ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) := by
    unfold syrWalkVal_rj; rw [hrt2]; dsimp only [S_j]
    have hne1 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hne2 : Real.log 3 ≠ 0 := ne_of_gt log_three_pos_rj
    have hne3 : Real.sqrt (Real.log (X : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL_pos)
    field_simp [hne1, hne2, hne3]
  have hdiff_eq : compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N - Real.sqrt 2 * syrWalkVal_rj X j N =
      ((Real.log (compIter r N : ℝ) - Real.log (syracuseIter j N : ℝ)) +
        ((t : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) + Δ) /
      ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) := by
    unfold compLogProcess
    rw [floor_div_log_mul_log_rj hX2 r, hwalk_eq, ← sub_div]
    congr 1
    have hr_eq : (r : ℝ) = (S_j : ℝ) + (t : ℝ) := by exact_mod_cast (show r = S_j + t by omega)
    dsimp only [Δ]; rw [hr_eq, hlog43]; ring
  rw [hdiff_eq, abs_div, abs_of_pos hden_pos]
  apply div_le_div_of_nonneg_right _ (le_of_lt hden_pos)
  have ht_le_R : (t : ℝ) ≤ (v_j : ℝ) := Nat.cast_le.mpr ht_le
  have hdrift_le : |(t : ℝ) * (Real.log (4 / 3 : ℝ) / 2)| ≤ (v_j : ℝ) * Real.log 2 := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg t) (div_nonneg (le_of_lt log_four_thirds_pos_rj) (by norm_num)))]
    have h1 : Real.log (4 / 3 : ℝ) / 2 ≤ Real.log 2 := by rw [hlog43]; linarith only [log_three_pos_rj]
    exact mul_le_mul ht_le_R h1 (div_nonneg (le_of_lt log_four_thirds_pos_rj) (by norm_num)) (Nat.cast_nonneg v_j)
  have hstep_le : |Real.log (compIter r N : ℝ) - Real.log (syracuseIter j N : ℝ)| ≤ (v_j : ℝ) * Real.log 2 :=
    le_trans hlog_step (mul_le_mul_of_nonneg_right ht_le_R (le_of_lt log_two_pos_rj))
  have htri1 := abs_add_le ((Real.log (compIter r N : ℝ) - Real.log (syracuseIter j N : ℝ)) + (t : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) Δ
  have htri2 := abs_add_le (Real.log (compIter r N : ℝ) - Real.log (syracuseIter j N : ℝ)) ((t : ℝ) * (Real.log (4 / 3 : ℝ) / 2))
  linarith only [htri1, htri2, hstep_le, hdrift_le]

private theorem collatz_between_landmarks_rj {X N j r : ℕ} (hX2 : 2 ≤ X) (hodd : Odd N)
    (hlo : j + (syracuseVals j N).sum ≤ r) (hhi : r ≤ (j + 1) + (syracuseVals (j + 1) N).sum) :
    |collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N - Real.sqrt 3 * syrWalkVal_rj X j N| ≤
      (|Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)| +
        3 * ((syracuseVal (syracuseIter j N) : ℝ) + 1) * Real.log 2) /
      ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ))) := by
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hden_pos : 0 < (Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ)) := by
    have := log_six_pos_rj; positivity
  set S_j : ℕ := (syracuseVals j N).sum
  set v_j : ℕ := syracuseVal (syracuseIter j N)
  have hS_succ : (syracuseVals (j + 1) N).sum = S_j + v_j := syracuseVals_sum_succ j N
  set t : ℕ := r - (j + S_j)
  have ht_le : t ≤ v_j + 1 := by omega
  have hcol_eq : collatzIter r N = collatzIter t (syracuseIter j N) := by
    rw [show r = t + (j + S_j) by omega, collatzIter_add, collatzIter_syracuseVals_eq (Nat.odd_iff.mp hodd) j]
  have hlog_step := (collatzIter_log_step_bound_rj (syracuseIter_pos_of_odd (k := j) hodd) t).2
  rw [← hcol_eq] at hlog_step
  set Δ : ℝ := Real.log (syracuseIter j N : ℝ) -
    (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - (S_j : ℝ) * Real.log 2)
  have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hrt2 : Real.sqrt (2 * Real.log (X : ℝ)) = Real.sqrt 2 * Real.sqrt (Real.log (X : ℝ)) :=
    Real.sqrt_mul (by norm_num) _
  have hwalk_eq : Real.sqrt 3 * syrWalkVal_rj X j N =
      ((Real.log 6 / 3) * (2 * (j : ℝ) - (S_j : ℝ))) /
        ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ))) := by
    unfold syrWalkVal_rj; rw [hrt2]; dsimp only [S_j]
    have hne1 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hne2 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hne3 : Real.log 6 ≠ 0 := ne_of_gt log_six_pos_rj
    have hne4 : Real.sqrt (Real.log (X : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL_pos)
    field_simp [hne1, hne2, hne3, hne4]
  have hdiff_eq : collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N - Real.sqrt 3 * syrWalkVal_rj X j N =
      ((Real.log (collatzIter r N : ℝ) - Real.log (syracuseIter j N : ℝ)) +
        ((t : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) + Δ) /
      ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ))) := by
    unfold collatzLogProcess
    rw [floor_div_log_mul_log_rj hX2 r, hwalk_eq, ← sub_div]
    congr 1
    have hr_eq : (r : ℝ) = (j : ℝ) + (S_j : ℝ) + (t : ℝ) := by exact_mod_cast (show r = j + S_j + t by omega)
    dsimp only [Δ]; rw [hr_eq, hlog43, hlog6]; ring
  rw [hdiff_eq, abs_div, abs_of_pos hden_pos]
  apply div_le_div_of_nonneg_right _ (le_of_lt hden_pos)
  have ht_le_R : (t : ℝ) ≤ (v_j : ℝ) + 1 := by exact_mod_cast ht_le
  have hdrift_le : |(t : ℝ) * (Real.log (4 / 3 : ℝ) / 3)| ≤ ((v_j : ℝ) + 1) * Real.log 2 := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg t) (div_nonneg (le_of_lt log_four_thirds_pos_rj) (by norm_num)))]
    have h1 : Real.log (4 / 3 : ℝ) / 3 ≤ Real.log 2 := by rw [hlog43]; linarith only [log_two_pos_rj, log_three_pos_rj]
    exact mul_le_mul ht_le_R h1 (div_nonneg (le_of_lt log_four_thirds_pos_rj) (by norm_num)) (by positivity)
  have hstep_le : |Real.log (collatzIter r N : ℝ) - Real.log (syracuseIter j N : ℝ)| ≤ 2 * ((v_j : ℝ) + 1) * Real.log 2 := by
    have h1 : 2 * (t : ℝ) * Real.log 2 ≤ 2 * ((v_j : ℝ) + 1) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_right ht_le_R (le_of_lt log_two_pos_rj); linarith only [this]
    exact le_trans hlog_step h1
  have htri1 := abs_add_le ((Real.log (collatzIter r N : ℝ) - Real.log (syracuseIter j N : ℝ)) + (t : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) Δ
  have htri2 := abs_add_le (Real.log (collatzIter r N : ℝ) - Real.log (syracuseIter j N : ℝ)) ((t : ℝ) * (Real.log (4 / 3 : ℝ) / 3))
  linarith only [htri1, htri2, hstep_le, hdrift_le]

private theorem syr_good_event_for_transfer_rj {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    let c_p := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
    ∃ (M_dev : ℝ) (K X₀ : ℕ), 1 ≤ M_dev ∧ 1 ≤ K ∧ 2 ≤ X₀ ∧
      ∀ {X : ℕ}, X₀ ≤ X →
        let L := Real.log (X : ℝ)
        let m_p := ⌊c_p * L⌋₊
        let h_K := ⌊(c_p / (K : ℝ)) * L⌋₊
        1 ≤ h_K ∧ ⌊c * L⌋₊ + 2 ≤ m_p ∧
        4 * M_dev * Real.sqrt L + 10 ≤ (h_K : ℝ) ∧
        4 * M_dev * Real.sqrt L + 10 ≤ (c_p - c) * L ∧
        probOddIcc X (fun N =>
          ¬ ((∀ j ≤ m_p, |Real.log (syracuseIter j N : ℝ) -
                (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)| ≤ 1) ∧
             (∀ j ≤ m_p, |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ M_dev * Real.sqrt L) ∧
             (∀ i j : ℕ, i ≤ m_p → j ≤ m_p → Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ h_K →
               |syrWalkVal_rj X i N - syrWalkVal_rj X j N| < η))) < ε := by
  set c_p : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcp0 : 0 < c_p := by dsimp only [c_p]; linarith only [hc0, hc1]
  have hcp1 : c_p < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_p]; linarith only [hc1]
  have hgap_c : 0 < c_p - c := by dsimp only [c_p]; linarith only [hc1]
  obtain ⟨K_log, hKlog_pos, hlog⟩ := probOddIcc_log_orbit_approx 1 le_rfl hcp0 hcp1
  obtain ⟨C_s, c₁, hCs_pos, hc₁_pos, hsup⟩ := collatz_sup_dev_tail hcp0 hcp1 1 le_rfl
  obtain ⟨C_t, hCt_pos, htight⟩ := collatz_donsker_tightness_walk hcp0 hcp1 1 le_rfl
  set M₀ : ℝ := max 1 (Real.sqrt (Real.log (12 * C_s / ε + 2) / c₁) + 1)
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := by linarith only [hM₀_ge1]
  have hsup_exp_lt : C_s * Real.exp (-c₁ * M₀ ^ 2) < ε / 6 := by
    have h1 : Real.sqrt (Real.log (12 * C_s / ε + 2) / c₁) < M₀ := by
      have := le_max_right (1 : ℝ) (Real.sqrt (Real.log (12 * C_s / ε + 2) / c₁) + 1); linarith only [this]
    have hlog_nn : 0 ≤ Real.log (12 * C_s / ε + 2) :=
      Real.log_nonneg (by have : 0 < 12 * C_s / ε := (by positivity); linarith)
    have hsq : Real.log (12 * C_s / ε + 2) / c₁ ≤ M₀ ^ 2 := by
      calc Real.log (12 * C_s / ε + 2) / c₁ = (Real.sqrt (Real.log (12 * C_s / ε + 2) / c₁)) ^ 2 :=
            (Real.sq_sqrt (div_nonneg hlog_nn (le_of_lt hc₁_pos))).symm
        _ ≤ M₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_lt h1) 2
    have hmul : Real.log (12 * C_s / ε + 2) ≤ c₁ * M₀ ^ 2 := by
      have := (div_le_iff₀ hc₁_pos).mp hsq; linarith only [this, mul_comm (M₀ ^ 2) c₁]
    have hexp : Real.exp (-c₁ * M₀ ^ 2) ≤ 1 / (12 * C_s / ε + 2) := by
      calc Real.exp (-c₁ * M₀ ^ 2) ≤ Real.exp (-Real.log (12 * C_s / ε + 2)) := Real.exp_le_exp.mpr (by linarith only [hmul])
        _ = 1 / (12 * C_s / ε + 2) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
    have hlt : C_s * (1 / (12 * C_s / ε + 2)) < ε / 6 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hrew : ε * (12 * C_s / ε + 2) = 12 * C_s + 2 * ε := by field_simp [ne_of_gt hε]
      linarith only [hrew, hCs_pos, hε]
    have hstep := mul_le_mul_of_nonneg_left hexp (le_of_lt hCs_pos)
    linarith only [hstep, hlt]
  set M_dev : ℝ := M₀ / Real.log 2 + 2
  have hMdev_ge1 : 1 ≤ M_dev := by dsimp only [M_dev]; linarith only [div_pos hM₀_pos log_two_pos_rj]
  set α_t : ℝ := η ^ 2 / (972 * c_p)
  have hαt_pos : 0 < α_t := by dsimp only [α_t]; positivity
  set K_min : ℕ := ⌈25 * c_p * Real.log 2 / (1 - c_p * Real.log (4 / 3 : ℝ))⌉₊ + 2
  set K : ℕ := max K_min (⌈144 / (α_t ^ 2 * ε)⌉₊ + 2)
  have hK_ge_min : K_min ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  set L_thr : ℝ := max (max (max (max 4 (M₀ ^ 2 + 1)) (max (6 * K_log / ε + 2) (12 * C_s / ε + 2)))
    (max (12 * C_t * (K : ℝ) / ε + 2) (((54 * α_t * (K : ℝ)) / η) ^ 2 + 2)))
    (max (((2 * (K : ℝ) / c_p) * (4 * M_dev + 12)) ^ 2 + 4) (((4 * M_dev + 16) / (c_p - c)) ^ 2 + 4))
  set X₀ : ℕ := ⌈Real.exp L_thr⌉₊ + 2
  refine ⟨M_dev, K, X₀, hMdev_ge1, hK1, by omega, fun {X} hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L_thr ≤ L := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_ge4 : 4 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge)))
  have hL_pos : 0 < L := by linarith only [hL_ge4]
  have hrtL_ge1 : 1 ≤ Real.sqrt L := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ L by linarith only [hL_ge4]); rwa [Real.sqrt_one] at this
  set m_p : ℕ := ⌊c_p * L⌋₊
  set h_K : ℕ := ⌊(c_p / (K : ℝ)) * L⌋₊
  have h_geom1 : 4 * M_dev * Real.sqrt L + 10 ≤ (h_K : ℝ) := by
    have h1 : ((2 * (K : ℝ) / c_p) * (4 * M_dev + 12)) ^ 2 + 4 ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge)
    have h2 : (2 * (K : ℝ) / c_p) * (4 * M_dev + 12) ≤ Real.sqrt L := by
      have := Real.sqrt_le_sqrt (show ((2 * (K : ℝ) / c_p) * (4 * M_dev + 12)) ^ 2 ≤ L by linarith only [h1])
      rwa [Real.sqrt_sq (by positivity)] at this
    have h3 : 4 * M_dev + 12 ≤ (c_p / (2 * (K : ℝ))) * Real.sqrt L := by
      have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ c_p / (2 * (K : ℝ)) by positivity)
      have hrew : (c_p / (2 * (K : ℝ))) * ((2 * (K : ℝ) / c_p) * (4 * M_dev + 12)) = 4 * M_dev + 12 := by
        field_simp [ne_of_gt hcp0, ne_of_gt hK_pos]
      linarith only [hm, hrew]
    have h4 : (4 * M_dev + 12) * Real.sqrt L ≤ (c_p / (2 * (K : ℝ))) * L := by
      have hm := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg L)
      rwa [mul_assoc, Real.mul_self_sqrt (le_of_lt hL_pos)] at hm
    have hlt := Nat.lt_floor_add_one ((c_p / (K : ℝ)) * L)
    have hhalf : (c_p / (2 * (K : ℝ))) * L = ((c_p / (K : ℝ)) * L) / 2 := by ring
    have hge2 : 12 ≤ (c_p / (2 * (K : ℝ))) * L := by
      have h5 : (4 * M_dev + 12) * 1 ≤ (4 * M_dev + 12) * Real.sqrt L :=
        mul_le_mul_of_nonneg_left hrtL_ge1 (by positivity)
      linarith only [h4, h5, hMdev_ge1]
    dsimp only [h_K]
    have h12 : 10 + 1 ≤ 12 * Real.sqrt L := by linarith only [hrtL_ge1]
    linarith only [h4, hlt, hhalf, hge2, h12, show (4 * M_dev + 12) * Real.sqrt L = 4 * M_dev * Real.sqrt L + 12 * Real.sqrt L by ring]
  have hhK1 : 1 ≤ h_K := by
    have : (1 : ℝ) ≤ (h_K : ℝ) := by linarith only [h_geom1, show 0 ≤ 4 * M_dev * Real.sqrt L by positivity]
    exact_mod_cast this
  have h_geom2 : 4 * M_dev * Real.sqrt L + 10 ≤ (c_p - c) * L := by
    have h1 : ((4 * M_dev + 16) / (c_p - c)) ^ 2 + 4 ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge)
    have h2 : (4 * M_dev + 16) / (c_p - c) ≤ Real.sqrt L := by
      have := Real.sqrt_le_sqrt (show ((4 * M_dev + 16) / (c_p - c)) ^ 2 ≤ L by linarith only [h1])
      rwa [Real.sqrt_sq (by positivity)] at this
    have h3 : 4 * M_dev + 16 ≤ (c_p - c) * Real.sqrt L := by
      have := (div_le_iff₀ hgap_c).mp h2; linarith only [this, mul_comm (Real.sqrt L) (c_p - c)]
    have h4 : (4 * M_dev + 16) * Real.sqrt L ≤ (c_p - c) * L := by
      have hm := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg L)
      rwa [mul_assoc, Real.mul_self_sqrt (le_of_lt hL_pos)] at hm
    have h16 : 10 ≤ 16 * Real.sqrt L := by linarith only [hrtL_ge1]
    linarith only [h4, h16, show (4 * M_dev + 16) * Real.sqrt L = 4 * M_dev * Real.sqrt L + 16 * Real.sqrt L by ring]
  have hmp_ge : ⌊c * L⌋₊ + 2 ≤ m_p := by
    have hlt := Nat.lt_floor_add_one (c_p * L)
    have hfl := Nat.floor_le (show 0 ≤ c * L by positivity)
    have hR : ((⌊c * L⌋₊ + 2 : ℕ) : ℝ) < (m_p : ℝ) + 1 := by
      push_cast; dsimp only [m_p]
      linarith only [hlt, hfl, h_geom2, show 0 ≤ 4 * M_dev * Real.sqrt L by positivity]
    have hnat : ⌊c * L⌋₊ + 2 < m_p + 1 := by exact_mod_cast hR
    omega
  refine ⟨hhK1, hmp_ge, h_geom1, h_geom2, ?_⟩
  set B1 : ℕ → Prop := fun N => ∃ j ≤ m_p,
    1 < |Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)|
  set B2 : ℕ → Prop := fun N => ∃ j ≤ m_p,
    M₀ * Real.sqrt L < |Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)|
  set B3 : ℕ → Prop := fun N => ∃ i j : ℕ, i ≤ m_p ∧ j ≤ m_p ∧
    Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ h_K ∧ η ≤ |syrWalkVal_rj X i N - syrWalkVal_rj X j N|
  have hB1_lt : probOddIcc X B1 < ε / 3 := by
    have hsub : probOddIcc X B1 ≤ probOddIcc X (fun N => ∃ j ≤ m_p,
        (X : ℝ) ^ (-((1 - c_p * Real.log (4 / 3 : ℝ)) / 4)) <
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
      apply probOddIcc_mono; intro N hN ⟨j, hjm, hgt⟩
      have hodd : Odd N := (Finset.mem_filter.mp hN).2
      have hnn : 0 ≤ Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) := by
        linarith [log_syracuseIter_ge_linear (k := j) hodd]
      rw [abs_of_nonneg hnn] at hgt
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      have hε_pos : 0 < 1 - c_p * Real.log (4 / 3 : ℝ) := by
        have := (lt_div_iff₀ log_four_thirds_pos_rj).mp hcp1; linarith only [this]
      have hrp : (X : ℝ) ^ (-((1 - c_p * Real.log (4 / 3 : ℝ)) / 4)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith only [hε_pos])
      exact ⟨j, hjm, lt_of_le_of_lt hrp hgt⟩
    have hbd := hlog hX2 le_rfl
    have hbd' : probOddIcc X (fun N => ∃ j ≤ m_p,
        (X : ℝ) ^ (-((1 - c_p * Real.log (4 / 3 : ℝ)) / 4)) <
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
        K_log / L := by
      have hinv : L ^ (-(1 : ℝ)) = 1 / L := by rw [Real.rpow_neg_one, one_div]
      dsimp only [m_p, L] at hinv ⊢
      simpa only [Nat.cast_one, hinv, mul_one_div] using hbd
    have hlt : K_log / L < ε / 3 := by
      rw [div_lt_div_iff₀ hL_pos (by norm_num)]
      have h1 : 6 * K_log / ε + 2 ≤ L :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge)))
      have h2 := (div_lt_iff₀ hε).mp (show 6 * K_log / ε < L by linarith only [h1])
      have hrew : ε * L = L * ε := mul_comm _ _
      linarith only [h2, hrew, hKlog_pos]
    linarith only [hsub, hbd', hlt]
  have hB2_lt : probOddIcc X B2 < ε / 3 := by
    have hsub : probOddIcc X B2 ≤ probOddIcc X (fun N => ∃ j ≤ m_p,
        M₀ * Real.sqrt L ≤ |Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)|) :=
      probOddIcc_mono X fun N _ ⟨j, hjm, hgt⟩ => ⟨j, hjm, le_of_lt hgt⟩
    have hbd := hsup hX2 hM₀_pos
    have hM₀_le_rt : M₀ ≤ Real.sqrt L := by
      have h1 : M₀ ^ 2 + 1 ≤ L :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge)))
      have := Real.sqrt_le_sqrt (show M₀ ^ 2 ≤ L by linarith only [h1]); rwa [Real.sqrt_sq (le_of_lt hM₀_pos)] at this
    have hmin_eq : min (M₀ ^ 2) (M₀ * Real.sqrt L) = M₀ ^ 2 :=
      min_eq_left (by rw [sq]; exact mul_le_mul_of_nonneg_left hM₀_le_rt (le_of_lt hM₀_pos))
    have hinv : L ^ (-(1 : ℝ)) = 1 / L := by rw [Real.rpow_neg_one, one_div]
    have hbd' : probOddIcc X (fun N => ∃ j ≤ m_p,
        M₀ * Real.sqrt L ≤ |Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)|) ≤
        C_s * Real.exp (-c₁ * M₀ ^ 2) + C_s / L := by
      dsimp only [m_p, L] at hmin_eq hinv ⊢
      rw [hmin_eq] at hbd
      simpa only [Nat.cast_one, hinv, mul_add, mul_one_div, neg_mul] using hbd
    have hpoly_lt : C_s / L < ε / 6 := by
      rw [div_lt_div_iff₀ hL_pos (by norm_num)]
      have h1 : 12 * C_s / ε + 2 ≤ L :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge)))
      have h2 := (div_lt_iff₀ hε).mp (show 12 * C_s / ε < L by linarith only [h1])
      have hrew : ε * L = L * ε := mul_comm _ _
      linarith only [h2, hrew, hCs_pos]
    linarith only [hsub, hbd', hsup_exp_lt, hpoly_lt]
  have hB3_lt : probOddIcc X B3 < ε / 3 := by
    have ht := htight hX2 hK_ge_min hη
    have hmin_eq : min (η ^ 2 * (K : ℝ) / (972 * c_p)) (η * Real.sqrt L / 54) = α_t * (K : ℝ) := by
      have hleft : η ^ 2 * (K : ℝ) / (972 * c_p) = α_t * (K : ℝ) := by dsimp only [α_t]; ring
      rw [hleft, min_eq_left_iff]
      have h1 : ((54 * α_t * (K : ℝ)) / η) ^ 2 + 2 ≤ L :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge))
      have h2 := Real.sqrt_le_sqrt (show ((54 * α_t * (K : ℝ)) / η) ^ 2 ≤ L by linarith only [h1])
      rw [Real.sqrt_sq (by positivity)] at h2
      have h3 := (div_le_iff₀ hη).mp h2
      linarith only [h3, mul_comm (Real.sqrt L) η]
    have hexp_lt : 12 * (K : ℝ) * Real.exp (-(α_t * (K : ℝ))) < ε / 6 := by
      have h1 := exp_neg_le_two_div_sq_rj (mul_pos hαt_pos hK_pos)
      have h2 : 12 * (K : ℝ) * (2 / (α_t * (K : ℝ)) ^ 2) = 24 / (α_t ^ 2 * (K : ℝ)) := by
        field_simp [ne_of_gt hαt_pos, ne_of_gt hK_pos]; ring
      have hK_gt : 144 / (α_t ^ 2 * ε) < (K : ℝ) := by
        have hle : ⌈144 / (α_t ^ 2 * ε)⌉₊ + 2 ≤ K := le_max_right _ _
        have hc := Nat.le_ceil (144 / (α_t ^ 2 * ε))
        have hR : (⌈144 / (α_t ^ 2 * ε)⌉₊ : ℝ) + 2 ≤ (K : ℝ) := by exact_mod_cast hle
        linarith only [hc, hR]
      have h3 : 24 / (α_t ^ 2 * (K : ℝ)) < ε / 6 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hmul := (div_lt_iff₀ (show 0 < α_t ^ 2 * ε by positivity)).mp hK_gt
        have hrew : ε * (α_t ^ 2 * (K : ℝ)) = (K : ℝ) * (α_t ^ 2 * ε) := by ring
        linarith only [hmul, hrew]
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * (K : ℝ) by positivity)
      linarith only [h4, h2, h3]
    have hpoly_lt : C_t * (K : ℝ) * L ^ (-(1 : ℝ)) < ε / 6 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_div_iff₀ hL_pos (by norm_num)]
      have h1 : 12 * C_t * (K : ℝ) / ε + 2 ≤ L :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge))
      have h2 := (div_lt_iff₀ hε).mp (show 12 * C_t * (K : ℝ) / ε < L by linarith only [h1])
      have hrew : ε * L = L * ε := mul_comm _ _
      have hnn : 0 < C_t * (K : ℝ) := mul_pos hCt_pos hK_pos
      linarith only [h2, hrew, hnn]
    rw [hmin_eq] at ht
    have ht' : probOddIcc X B3 ≤ 12 * (K : ℝ) * Real.exp (-(α_t * (K : ℝ))) + C_t * (K : ℝ) * L ^ (-(1 : ℝ)) := by
      dsimp only [B3, syrWalkVal_rj, m_p, h_K, L]
      simpa only [Nat.cast_one] using ht
    linarith only [ht', hexp_lt, hpoly_lt]
  have hcover : probOddIcc X (fun N =>
        ¬ ((∀ j ≤ m_p, |Real.log (syracuseIter j N : ℝ) -
              (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)| ≤ 1) ∧
           (∀ j ≤ m_p, |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ M_dev * Real.sqrt L) ∧
           (∀ i j : ℕ, i ≤ m_p → j ≤ m_p → Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ h_K →
             |syrWalkVal_rj X i N - syrWalkVal_rj X j N| < η))) ≤
      probOddIcc X B1 + probOddIcc X B2 + probOddIcc X B3 := by
    have hu1 := probOddIcc_union_le_rj X (fun N => B1 N ∨ B2 N) B3
    have hu2 := probOddIcc_union_le_rj X B1 B2
    have hm : probOddIcc X (fun N =>
          ¬ ((∀ j ≤ m_p, |Real.log (syracuseIter j N : ℝ) -
                (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)| ≤ 1) ∧
             (∀ j ≤ m_p, |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ M_dev * Real.sqrt L) ∧
             (∀ i j : ℕ, i ≤ m_p → j ≤ m_p → Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ h_K →
               |syrWalkVal_rj X i N - syrWalkVal_rj X j N| < η))) ≤
        probOddIcc X (fun N => (B1 N ∨ B2 N) ∨ B3 N) := by
      apply probOddIcc_mono; intro N _ hnot
      by_contra hnone; push Not at hnone
      rcases hnone with ⟨⟨h1, h2⟩, h3⟩
      apply hnot
      refine ⟨fun j hjm => not_lt.mp fun hlt => h1 ⟨j, hjm, hlt⟩, fun j hjm => ?_, fun i j hi hj hd => not_le.mp fun hge => h3 ⟨i, j, hi, hj, hd, hge⟩⟩
      have hΔj : |Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)| ≤ 1 :=
        not_lt.mp fun hlt => h1 ⟨j, hjm, hlt⟩
      have hlogj : |Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)| ≤ M₀ * Real.sqrt L :=
        not_lt.mp fun hlt => h2 ⟨j, hjm, hlt⟩
      have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have hid : (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) * Real.log 2 =
          (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) -
          (Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
        rw [hlog43]; ring
      have habs : |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| * Real.log 2 ≤ M₀ * Real.sqrt L + 1 := by
        have htri := abs_sub (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ))
          (Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))
        rw [← hid, abs_mul, abs_of_pos log_two_pos_rj] at htri
        linarith only [htri, hlogj, hΔj]
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hdiv : |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ (M₀ * Real.sqrt L + 1) / Real.log 2 :=
        (le_div_iff₀ log_two_pos_rj).mpr habs
      have h1div : 1 / Real.log 2 ≤ 2 * Real.sqrt L := by
        rw [div_le_iff₀ log_two_pos_rj]; nlinarith only [hlog2_ge, hrtL_ge1]
      have hsplit : (M₀ * Real.sqrt L + 1) / Real.log 2 = (M₀ / Real.log 2) * Real.sqrt L + 1 / Real.log 2 := by ring
      dsimp only [M_dev]; linarith only [hdiv, hsplit, h1div, add_mul (M₀ / Real.log 2) 2 (Real.sqrt L)]
    linarith only [hm, hu1, hu2]
  linarith only [hcover, hB1_lt, hB2_lt, hB3_lt]

private theorem exists_bracket_of_strictMono_rj {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hstep : ∀ j, f j < f (j + 1)) {m_p r : ℕ} (hr : r ≤ f m_p) :
    ∃ j ≤ m_p, (j < m_p ∧ f j ≤ r ∧ r ≤ f (j + 1)) ∨ (j = m_p ∧ f m_p = r) := by
  induction m_p with
  | zero =>
      have hr0 : r = 0 := by omega
      exact ⟨0, le_rfl, Or.inr ⟨rfl, by omega⟩⟩
  | succ m_p ih =>
      by_cases hle : r ≤ f m_p
      · rcases ih hle with ⟨j, hjm, ⟨hjl, h1, h2⟩ | ⟨rfl, heq⟩⟩
        · exact ⟨j, by omega, Or.inl ⟨by omega, h1, h2⟩⟩
        · exact ⟨j, by omega, Or.inl ⟨by omega, le_of_eq heq, heq ▸ le_of_lt (hstep j)⟩⟩
      · exact ⟨m_p, by omega, Or.inl ⟨by omega, le_of_lt (not_le.mp hle), hr⟩⟩

private theorem comp_hausdorff_oddIcc_rj {c_T : ℝ} (hc0 : 0 < c_T) (hc1 : c_T < 2 / Real.log (4 / 3 : ℝ))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
      probOddIcc X (fun N =>
        ¬ ((∀ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, ∃ j ≤ ⌊(c_T / 2) * Real.log (X : ℝ)⌋₊,
              |compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N - Real.sqrt 2 * syrWalkVal_rj X j N| ≤ δ) ∧
           (∀ j ≤ ⌊(c_T / 2) * Real.log (X : ℝ)⌋₊, ∃ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊,
              |compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N - Real.sqrt 2 * syrWalkVal_rj X j N| ≤ δ))) < ε := by
  set c : ℝ := c_T / 2
  have hc0' : 0 < c := by dsimp only [c]; positivity
  have hc1' : c < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c]; rw [div_lt_div_iff₀ (by norm_num) log_four_thirds_pos_rj]
    have := (lt_div_iff₀ log_four_thirds_pos_rj).mp hc1; linarith only [this]
  set σ : ℝ := Real.log 3 / 2
  have hσ_pos : 0 < σ := div_pos log_three_pos_rj (by norm_num)
  set C_η : ℝ := 2 * Real.sqrt 2 * Real.log 2 / σ + Real.sqrt 2
  have hCη_pos : 0 < C_η := by dsimp only [C_η]; have := log_two_pos_rj; positivity
  set η : ℝ := δ / (2 * C_η)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  obtain ⟨M_dev, K, X₁, hMdev1, hK1, hX₁2, hgood⟩ := syr_good_event_for_transfer_rj hc0' hc1' hη_pos hε
  set L_extra : ℝ := ((1 + 4 * Real.log 2) / (σ * (δ / 2))) ^ 2 + 4
  set X₀ : ℕ := max X₁ (⌈Real.exp L_extra⌉₊ + 2)
  refine ⟨X₀, fun {X} hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := by omega
  set L : ℝ := Real.log (X : ℝ) with hL_def
  have hL_ge : L_extra ≤ L := by
    have h1 : Real.exp L_extra ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) hX)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_pos : 0 < L := lt_of_lt_of_le (by dsimp only [L_extra]; positivity) hL_ge
  have hrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsmall : (1 + 4 * Real.log 2) / (σ * Real.sqrt L) ≤ δ / 2 := by
    have h1 : ((1 + 4 * Real.log 2) / (σ * (δ / 2))) ^ 2 ≤ L := by dsimp only [L_extra] at hL_ge; linarith only [hL_ge]
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by have := log_two_pos_rj; positivity)] at h2
    have h3 := (div_le_iff₀ (show 0 < σ * (δ / 2) by positivity)).mp h2
    rw [div_le_iff₀ (mul_pos hσ_pos hrtL_pos)]
    have hrew : (δ / 2) * (σ * Real.sqrt L) = Real.sqrt L * (σ * (δ / 2)) := by ring
    linarith only [h3, hrew]
  obtain ⟨hhK1, hmp_ge, hgeom1, hgeom2, hprob⟩ := hgood hX1
  simp only [← hL_def] at hhK1 hmp_ge hgeom1 hgeom2 hprob
  set c_p : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  set m_p : ℕ := ⌊c_p * L⌋₊
  set h_K : ℕ := ⌊(c_p / (K : ℝ)) * L⌋₊
  refine lt_of_le_of_lt (probOddIcc_mono X ?_) hprob
  intro N hN hnot hG
  apply hnot
  have hodd : Odd N := (Finset.mem_filter.mp hN).2
  rcases hG with ⟨hΔ, hdev, hosc⟩
  have hv_bd : ∀ j < m_p, (syracuseVal (syracuseIter j N) : ℝ) ≤ 2 + η * Real.sqrt (2 * L) := by
    intro j hj
    have h1 : Int.natAbs (((j + 1 : ℕ) : ℤ) - (j : ℤ)) ≤ h_K := by omega
    have ho := hosc (j + 1) j (by omega) (by omega) h1
    have hrt2L : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
    have hdiff : syrWalkVal_rj X (j + 1) N - syrWalkVal_rj X j N =
        (2 - (syracuseVal (syracuseIter j N) : ℝ)) / Real.sqrt (2 * L) := by
      unfold syrWalkVal_rj; rw [← sub_div, syracuseVals_sum_succ]; push_cast; ring
    rw [hdiff, abs_div, abs_of_pos hrt2L, div_lt_iff₀ hrt2L] at ho
    have hneg := (abs_lt.mp ho).1
    linarith only [hneg]
  have hSmp_ge : ⌊c_T * L⌋₊ ≤ (syracuseVals m_p N).sum := by
    have hdev_mp := (abs_le.mp (hdev m_p le_rfl)).2
    have hmp_gt : c_p * L - 1 < (m_p : ℝ) := by have := Nat.lt_floor_add_one (c_p * L); dsimp only [m_p]; linarith only [this]
    have hfl_cT : (⌊c_T * L⌋₊ : ℝ) ≤ c_T * L := Nat.floor_le (by positivity)
    have h2c : c_T * L = 2 * (c * L) := by dsimp only [c]; ring
    have hR : (⌊c_T * L⌋₊ : ℝ) < ((syracuseVals m_p N).sum : ℝ) + 1 := by
      have hMnn : 0 ≤ M_dev * Real.sqrt L := by positivity
      linarith only [hdev_mp, hmp_gt, hfl_cT, h2c, hgeom2, hMnn, sub_mul c_p c L]
    have hnat : ⌊c_T * L⌋₊ < (syracuseVals m_p N).sum + 1 := by exact_mod_cast hR
    omega
  have hland_err : ∀ j r, j < m_p → (syracuseVals j N).sum ≤ r → r ≤ (syracuseVals (j + 1) N).sum →
      |compLogProcess X ((r : ℝ) / L) N - Real.sqrt 2 * syrWalkVal_rj X j N| ≤
        δ / 2 + (2 * Real.sqrt 2 * Real.log 2 / σ) * η := by
    intro j r hj hlo hhi
    have hb := comp_between_landmarks_rj hX2 hodd hlo hhi
    have hΔj := hΔ j (by omega)
    have hvj := hv_bd j hj
    have hrt2 : Real.sqrt (2 * L) = Real.sqrt 2 * Real.sqrt L := Real.sqrt_mul (by norm_num) L
    have hnum : |Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)| +
        2 * (syracuseVal (syracuseIter j N) : ℝ) * Real.log 2 ≤
        (1 + 4 * Real.log 2) + 2 * Real.sqrt 2 * Real.log 2 * η * Real.sqrt L := by
      have hm := mul_le_mul_of_nonneg_right hvj (le_of_lt log_two_pos_rj)
      rw [hrt2] at hm; linarith only [hΔj, hm]
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hσ_pos hrtL_pos))
    have hsplit : ((1 + 4 * Real.log 2) + 2 * Real.sqrt 2 * Real.log 2 * η * Real.sqrt L) / (σ * Real.sqrt L) =
        (1 + 4 * Real.log 2) / (σ * Real.sqrt L) + (2 * Real.sqrt 2 * Real.log 2 / σ) * η := by
      field_simp [ne_of_gt hσ_pos, ne_of_gt hrtL_pos]
    dsimp only [σ] at *; linarith only [hb, hdiv, hsplit, hsmall]
  have hη_budget : (2 * Real.sqrt 2 * Real.log 2 / σ) * η + Real.sqrt 2 * η = δ / 2 := by
    have h1 : (2 * Real.sqrt 2 * Real.log 2 / σ) * η + Real.sqrt 2 * η = C_η * η := by dsimp only [C_η]; ring
    rw [h1]; dsimp only [η]; field_simp [ne_of_gt hCη_pos]
  have hstep_S : ∀ j, (syracuseVals j N).sum < (syracuseVals (j + 1) N).sum := fun j => by
    rw [syracuseVals_sum_succ]; have := syracuseVal_pos (syracuseIter_mod_two (Nat.odd_iff.mp hodd) j); omega
  constructor
  · intro r hr
    rcases exists_bracket_of_strictMono_rj (f := fun j => (syracuseVals j N).sum) (by simp [syracuseVals]) hstep_S (le_trans hr hSmp_ge) with
      ⟨j, hjm_p, ⟨hj_lt, hlo, hhi⟩ | ⟨rfl, heq⟩⟩
    · set j' : ℕ := min j ⌊c * L⌋₊
      refine ⟨j', min_le_right _ _, ?_⟩
      have herr := hland_err j r hj_lt hlo hhi
      have hj_dist : Int.natAbs ((j : ℤ) - (j' : ℤ)) ≤ h_K := by
        by_cases hle : j ≤ ⌊c * L⌋₊
        · simp [j', hle]
        · have hmin : j' = ⌊c * L⌋₊ := min_eq_right (le_of_not_ge hle)
          rw [hmin]
          have hdev_j := (abs_le.mp (hdev j (by omega))).2
          have hfl_c : c * L - 1 < (⌊c * L⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (c * L); linarith only [this]
          have hfl_cT : (⌊c_T * L⌋₊ : ℝ) ≤ c_T * L := Nat.floor_le (by positivity)
          have h2c : c_T * L = 2 * (c * L) := by dsimp only [c]; ring
          have hlo_R : ((syracuseVals j N).sum : ℝ) ≤ (⌊c_T * L⌋₊ : ℝ) := Nat.cast_le.mpr (le_trans hlo hr)
          have hdiff_R : (j : ℝ) - (⌊c * L⌋₊ : ℝ) ≤ (h_K : ℝ) := by
            have hMnn : 0 ≤ M_dev * Real.sqrt L := by positivity
            linarith only [hdev_j, hfl_c, hfl_cT, h2c, hlo_R, hgeom1, hMnn]
          have hj_le_nat : j - ⌊c * L⌋₊ ≤ h_K := by
            have h1 : ((j - ⌊c * L⌋₊ : ℕ) : ℝ) ≤ (h_K : ℝ) := by rw [Nat.cast_sub (le_of_not_ge hle)]; exact hdiff_R
            exact_mod_cast h1
          omega
      have hosc_jj' := hosc j j' (by omega) (le_trans (min_le_right _ _) (by omega)) hj_dist
      have htri := abs_sub_le (compLogProcess X ((r : ℝ) / L) N) (Real.sqrt 2 * syrWalkVal_rj X j N) (Real.sqrt 2 * syrWalkVal_rj X j' N)
      have hmul_osc : |Real.sqrt 2 * syrWalkVal_rj X j N - Real.sqrt 2 * syrWalkVal_rj X j' N| ≤ Real.sqrt 2 * η := by
        rw [← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
        exact le_of_lt (mul_lt_mul_of_pos_left hosc_jj' (Real.sqrt_pos.mpr (by norm_num)))
      linarith only [htri, herr, hmul_osc, hη_budget]
    · have hmp1 : 1 ≤ m_p := by omega
      have hlo : (syracuseVals (m_p - 1) N).sum ≤ r := by
        rw [← heq]; exact le_of_lt (by simpa [Nat.sub_add_cancel hmp1] using hstep_S (m_p - 1))
      have hhi : r ≤ (syracuseVals ((m_p - 1) + 1) N).sum := by rw [Nat.sub_add_cancel hmp1, heq]
      have herr := hland_err (m_p - 1) r (by omega) hlo hhi
      refine ⟨⌊c * L⌋₊, le_rfl, ?_⟩
      have hdev_j := (abs_le.mp (hdev (m_p - 1) (by omega))).2
      have hfl_c : c * L - 1 < (⌊c * L⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (c * L); linarith only [this]
      have hfl_cT : (⌊c_T * L⌋₊ : ℝ) ≤ c_T * L := Nat.floor_le (by positivity)
      have h2c : c_T * L = 2 * (c * L) := by dsimp only [c]; ring
      have hlo_R : ((syracuseVals (m_p - 1) N).sum : ℝ) ≤ (⌊c_T * L⌋₊ : ℝ) := Nat.cast_le.mpr (le_trans hlo hr)
      have hdiff_R : ((m_p - 1 : ℕ) : ℝ) - (⌊c * L⌋₊ : ℝ) ≤ (h_K : ℝ) := by
        have hMnn : 0 ≤ M_dev * Real.sqrt L := by positivity
        linarith only [hdev_j, hfl_c, hfl_cT, h2c, hlo_R, hgeom1, hMnn]
      have hj_dist : Int.natAbs (((m_p - 1 : ℕ) : ℤ) - (⌊c * L⌋₊ : ℤ)) ≤ h_K := by
        have hle1 : ⌊c * L⌋₊ ≤ m_p - 1 := by omega
        have h1 : ((m_p - 1 - ⌊c * L⌋₊ : ℕ) : ℝ) ≤ (h_K : ℝ) := by rw [Nat.cast_sub hle1]; exact hdiff_R
        have hnat : m_p - 1 - ⌊c * L⌋₊ ≤ h_K := by exact_mod_cast h1
        omega
      have hosc_jj' := hosc (m_p - 1) ⌊c * L⌋₊ (by omega) (by omega) hj_dist
      have htri := abs_sub_le (compLogProcess X ((r : ℝ) / L) N) (Real.sqrt 2 * syrWalkVal_rj X (m_p - 1) N) (Real.sqrt 2 * syrWalkVal_rj X ⌊c * L⌋₊ N)
      have hmul_osc : |Real.sqrt 2 * syrWalkVal_rj X (m_p - 1) N - Real.sqrt 2 * syrWalkVal_rj X ⌊c * L⌋₊ N| ≤ Real.sqrt 2 * η := by
        rw [← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
        exact le_of_lt (mul_lt_mul_of_pos_left hosc_jj' (Real.sqrt_pos.mpr (by norm_num)))
      linarith only [htri, herr, hmul_osc, hη_budget]
  · intro j hj
    by_cases hSj : (syracuseVals j N).sum ≤ ⌊c_T * L⌋₊
    · refine ⟨(syracuseVals j N).sum, hSj, ?_⟩
      have herr := hland_err j (syracuseVals j N).sum (by omega) le_rfl (le_of_lt (hstep_S j))
      have hnn : 0 ≤ Real.sqrt 2 * η := by positivity
      linarith only [herr, hη_budget, hnn]
    · refine ⟨⌊c_T * L⌋₊, le_rfl, ?_⟩
      rcases exists_bracket_of_strictMono_rj (f := fun i => (syracuseVals i N).sum) (by simp [syracuseVals]) hstep_S hSmp_ge with
        ⟨j_r, hjrm, ⟨hjr_lt, hlo, hhi⟩ | ⟨rfl, heq⟩⟩
      · have herr := hland_err j_r ⌊c_T * L⌋₊ hjr_lt hlo hhi
        have hdev_jr := (abs_le.mp (hdev (j_r + 1) (by omega))).1
        have hfl_c : (⌊c * L⌋₊ : ℝ) ≤ c * L := Nat.floor_le (by positivity)
        have hfl_cT : c_T * L - 1 < (⌊c_T * L⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (c_T * L); linarith only [this]
        have h2c : c_T * L = 2 * (c * L) := by dsimp only [c]; ring
        have hj_R : (j : ℝ) ≤ c * L := le_trans (Nat.cast_le.mpr hj) hfl_c
        have hhi_R : (⌊c_T * L⌋₊ : ℝ) ≤ ((syracuseVals (j_r + 1) N).sum : ℝ) := Nat.cast_le.mpr hhi
        have hj_gt_jr : j_r < j := by
          by_contra hle; push Not at hle
          have hmono : ∀ a b, a ≤ b → (syracuseVals a N).sum ≤ (syracuseVals b N).sum := by
            intro a b hab; induction b, hab using Nat.le_induction with
            | base => exact le_rfl
            | succ b _ ih => exact le_trans ih (le_of_lt (hstep_S b))
          have := le_trans (hmono j j_r hle) hlo; omega
        have hdiff_R : (j : ℝ) - (j_r : ℝ) ≤ (h_K : ℝ) := by
          have hMnn : 0 ≤ M_dev * Real.sqrt L := by positivity
          rw [Nat.cast_add, Nat.cast_one] at hdev_jr
          linarith only [hdev_jr, hj_R, hfl_cT, h2c, hhi_R, hgeom1, hMnn]
        have hj_dist : Int.natAbs ((j_r : ℤ) - (j : ℤ)) ≤ h_K := by
          have h1 : ((j - j_r : ℕ) : ℝ) ≤ (h_K : ℝ) := by rw [Nat.cast_sub (le_of_lt hj_gt_jr)]; exact hdiff_R
          have hnat : j - j_r ≤ h_K := by exact_mod_cast h1
          omega
        have hosc_jj' := hosc j_r j (by omega) (by omega) hj_dist
        have htri := abs_sub_le (compLogProcess X ((⌊c_T * L⌋₊ : ℝ) / L) N) (Real.sqrt 2 * syrWalkVal_rj X j_r N) (Real.sqrt 2 * syrWalkVal_rj X j N)
        have hmul_osc : |Real.sqrt 2 * syrWalkVal_rj X j_r N - Real.sqrt 2 * syrWalkVal_rj X j N| ≤ Real.sqrt 2 * η := by
          rw [← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
          exact le_of_lt (mul_lt_mul_of_pos_left hosc_jj' (Real.sqrt_pos.mpr (by norm_num)))
        linarith only [htri, herr, hmul_osc, hη_budget]
      · exfalso
        have hmono : ∀ a b, a ≤ b → (syracuseVals a N).sum ≤ (syracuseVals b N).sum := by
          intro a b hab; induction b, hab using Nat.le_induction with
          | base => exact le_rfl
          | succ b _ ih => exact le_trans ih (le_of_lt (hstep_S b))
        have := hmono j m_p (by omega); omega

private theorem collatz_hausdorff_oddIcc_rj {c_C : ℝ} (hc0 : 0 < c_C) (hc1 : c_C < 3 / Real.log (4 / 3 : ℝ))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
      probOddIcc X (fun N =>
        ¬ ((∀ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, ∃ j ≤ ⌊(c_C / 3) * Real.log (X : ℝ)⌋₊,
              |collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N - Real.sqrt 3 * syrWalkVal_rj X j N| ≤ δ) ∧
           (∀ j ≤ ⌊(c_C / 3) * Real.log (X : ℝ)⌋₊, ∃ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊,
              |collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N - Real.sqrt 3 * syrWalkVal_rj X j N| ≤ δ))) < ε := by
  set c : ℝ := c_C / 3
  have hc0' : 0 < c := by dsimp only [c]; positivity
  have hc1' : c < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c]; rw [div_lt_div_iff₀ (by norm_num) log_four_thirds_pos_rj]
    have := (lt_div_iff₀ log_four_thirds_pos_rj).mp hc1; linarith only [this]
  set σ : ℝ := Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)
  have hσ_pos : 0 < σ := by dsimp only [σ]; have := log_six_pos_rj; positivity
  set C_η : ℝ := 3 * Real.sqrt 2 * Real.log 2 / σ + Real.sqrt 3
  have hCη_pos : 0 < C_η := by dsimp only [C_η]; have := log_two_pos_rj; positivity
  set η : ℝ := δ / (2 * C_η)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  obtain ⟨M_dev, K, X₁, hMdev1, hK1, hX₁2, hgood⟩ := syr_good_event_for_transfer_rj hc0' hc1' hη_pos hε
  set L_extra : ℝ := ((1 + 9 * Real.log 2) / (σ * (δ / 2))) ^ 2 + 4
  set X₀ : ℕ := max X₁ (⌈Real.exp L_extra⌉₊ + 2)
  refine ⟨X₀, fun {X} hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := by omega
  set L : ℝ := Real.log (X : ℝ) with hL_def
  have hL_ge : L_extra ≤ L := by
    have h1 : Real.exp L_extra ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) hX)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_pos : 0 < L := lt_of_lt_of_le (by dsimp only [L_extra]; positivity) hL_ge
  have hrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsmall : (1 + 9 * Real.log 2) / (σ * Real.sqrt L) ≤ δ / 2 := by
    have h1 : ((1 + 9 * Real.log 2) / (σ * (δ / 2))) ^ 2 ≤ L := by dsimp only [L_extra] at hL_ge; linarith only [hL_ge]
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by have := log_two_pos_rj; positivity)] at h2
    have h3 := (div_le_iff₀ (show 0 < σ * (δ / 2) by positivity)).mp h2
    rw [div_le_iff₀ (mul_pos hσ_pos hrtL_pos)]
    have hrew : (δ / 2) * (σ * Real.sqrt L) = Real.sqrt L * (σ * (δ / 2)) := by ring
    linarith only [h3, hrew]
  obtain ⟨hhK1, hmp_ge, hgeom1, hgeom2, hprob⟩ := hgood hX1
  simp only [← hL_def] at hhK1 hmp_ge hgeom1 hgeom2 hprob
  set c_p : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  set m_p : ℕ := ⌊c_p * L⌋₊
  set h_K : ℕ := ⌊(c_p / (K : ℝ)) * L⌋₊
  refine lt_of_le_of_lt (probOddIcc_mono X ?_) hprob
  intro N hN hnot hG
  apply hnot
  have hodd : Odd N := (Finset.mem_filter.mp hN).2
  rcases hG with ⟨hΔ, hdev, hosc⟩
  have hv_bd : ∀ j < m_p, (syracuseVal (syracuseIter j N) : ℝ) ≤ 2 + η * Real.sqrt (2 * L) := by
    intro j hj
    have h1 : Int.natAbs (((j + 1 : ℕ) : ℤ) - (j : ℤ)) ≤ h_K := by omega
    have ho := hosc (j + 1) j (by omega) (by omega) h1
    have hrt2L : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
    have hdiff : syrWalkVal_rj X (j + 1) N - syrWalkVal_rj X j N =
        (2 - (syracuseVal (syracuseIter j N) : ℝ)) / Real.sqrt (2 * L) := by
      unfold syrWalkVal_rj; rw [← sub_div, syracuseVals_sum_succ]; push_cast; ring
    rw [hdiff, abs_div, abs_of_pos hrt2L, div_lt_iff₀ hrt2L] at ho
    have hneg := (abs_lt.mp ho).1
    linarith only [hneg]
  have hLmp_ge : ⌊c_C * L⌋₊ ≤ m_p + (syracuseVals m_p N).sum := by
    have hdev_mp := (abs_le.mp (hdev m_p le_rfl)).2
    have hmp_gt : c_p * L - 1 < (m_p : ℝ) := by have := Nat.lt_floor_add_one (c_p * L); dsimp only [m_p]; linarith only [this]
    have hfl_cC : (⌊c_C * L⌋₊ : ℝ) ≤ c_C * L := Nat.floor_le (by positivity)
    have h3c : c_C * L = 3 * (c * L) := by dsimp only [c]; ring
    have hR : (⌊c_C * L⌋₊ : ℝ) < ((m_p + (syracuseVals m_p N).sum : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_add]
      have hMnn : 0 ≤ M_dev * Real.sqrt L := by positivity
      linarith only [hdev_mp, hmp_gt, hfl_cC, h3c, hgeom2, hMnn, sub_mul c_p c L]
    have hnat : ⌊c_C * L⌋₊ < m_p + (syracuseVals m_p N).sum + 1 := by exact_mod_cast hR
    omega
  have hland_err : ∀ j r, j < m_p → j + (syracuseVals j N).sum ≤ r → r ≤ (j + 1) + (syracuseVals (j + 1) N).sum →
      |collatzLogProcess X ((r : ℝ) / L) N - Real.sqrt 3 * syrWalkVal_rj X j N| ≤
        δ / 2 + (3 * Real.sqrt 2 * Real.log 2 / σ) * η := by
    intro j r hj hlo hhi
    have hb := collatz_between_landmarks_rj hX2 hodd hlo hhi
    have hΔj := hΔ j (by omega)
    have hvj := hv_bd j hj
    have hrt2 : Real.sqrt (2 * L) = Real.sqrt 2 * Real.sqrt L := Real.sqrt_mul (by norm_num) L
    have hnum : |Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)| +
        3 * ((syracuseVal (syracuseIter j N) : ℝ) + 1) * Real.log 2 ≤
        (1 + 9 * Real.log 2) + 3 * Real.sqrt 2 * Real.log 2 * η * Real.sqrt L := by
      have hm := mul_le_mul_of_nonneg_right (show (syracuseVal (syracuseIter j N) : ℝ) + 1 ≤ 3 + η * Real.sqrt (2 * L) by linarith only [hvj]) (le_of_lt log_two_pos_rj)
      rw [hrt2] at hm; linarith only [hΔj, hm]
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hσ_pos hrtL_pos))
    have hsplit : ((1 + 9 * Real.log 2) + 3 * Real.sqrt 2 * Real.log 2 * η * Real.sqrt L) / (σ * Real.sqrt L) =
        (1 + 9 * Real.log 2) / (σ * Real.sqrt L) + (3 * Real.sqrt 2 * Real.log 2 / σ) * η := by
      field_simp [ne_of_gt hσ_pos, ne_of_gt hrtL_pos]
    dsimp only [σ] at *; linarith only [hb, hdiv, hsplit, hsmall]
  have hη_budget : (3 * Real.sqrt 2 * Real.log 2 / σ) * η + Real.sqrt 3 * η = δ / 2 := by
    have h1 : (3 * Real.sqrt 2 * Real.log 2 / σ) * η + Real.sqrt 3 * η = C_η * η := by dsimp only [C_η]; ring
    rw [h1]; dsimp only [η]; field_simp [ne_of_gt hCη_pos]
  have hstep_L : ∀ j, j + (syracuseVals j N).sum < (j + 1) + (syracuseVals (j + 1) N).sum := fun j => by
    rw [syracuseVals_sum_succ]; have := syracuseVal_pos (syracuseIter_mod_two (Nat.odd_iff.mp hodd) j); omega
  constructor
  · intro r hr
    rcases exists_bracket_of_strictMono_rj (f := fun j => j + (syracuseVals j N).sum) (by simp [syracuseVals]) hstep_L (le_trans hr hLmp_ge) with
      ⟨j, hjm_p, ⟨hj_lt, hlo, hhi⟩ | ⟨rfl, heq⟩⟩
    · set j' : ℕ := min j ⌊c * L⌋₊
      refine ⟨j', min_le_right _ _, ?_⟩
      have herr := hland_err j r hj_lt hlo hhi
      have hj_dist : Int.natAbs ((j : ℤ) - (j' : ℤ)) ≤ h_K := by
        by_cases hle : j ≤ ⌊c * L⌋₊
        · simp [j', hle]
        · have hmin : j' = ⌊c * L⌋₊ := min_eq_right (le_of_not_ge hle)
          rw [hmin]
          have hdev_j := (abs_le.mp (hdev j (by omega))).2
          have hfl_c : c * L - 1 < (⌊c * L⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (c * L); linarith only [this]
          have hfl_cC : (⌊c_C * L⌋₊ : ℝ) ≤ c_C * L := Nat.floor_le (by positivity)
          have h3c : c_C * L = 3 * (c * L) := by dsimp only [c]; ring
          have hlo_R : (j : ℝ) + ((syracuseVals j N).sum : ℝ) ≤ (⌊c_C * L⌋₊ : ℝ) := by exact_mod_cast le_trans hlo hr
          have hdiff_R : (j : ℝ) - (⌊c * L⌋₊ : ℝ) ≤ (h_K : ℝ) := by
            have hMnn : 0 ≤ M_dev * Real.sqrt L := by positivity
            linarith only [hdev_j, hfl_c, hfl_cC, h3c, hlo_R, hgeom1, hMnn]
          have hj_le_nat : j - ⌊c * L⌋₊ ≤ h_K := by
            have h1 : ((j - ⌊c * L⌋₊ : ℕ) : ℝ) ≤ (h_K : ℝ) := by rw [Nat.cast_sub (le_of_not_ge hle)]; exact hdiff_R
            exact_mod_cast h1
          omega
      have hosc_jj' := hosc j j' (by omega) (le_trans (min_le_right _ _) (by omega)) hj_dist
      have htri := abs_sub_le (collatzLogProcess X ((r : ℝ) / L) N) (Real.sqrt 3 * syrWalkVal_rj X j N) (Real.sqrt 3 * syrWalkVal_rj X j' N)
      have hmul_osc : |Real.sqrt 3 * syrWalkVal_rj X j N - Real.sqrt 3 * syrWalkVal_rj X j' N| ≤ Real.sqrt 3 * η := by
        rw [← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
        exact le_of_lt (mul_lt_mul_of_pos_left hosc_jj' (Real.sqrt_pos.mpr (by norm_num)))
      linarith only [htri, herr, hmul_osc, hη_budget]
    · have hmp1 : 1 ≤ m_p := by omega
      have hlo : (m_p - 1) + (syracuseVals (m_p - 1) N).sum ≤ r := by
        rw [← heq]; exact le_of_lt (by simpa [Nat.sub_add_cancel hmp1] using hstep_L (m_p - 1))
      have hhi : r ≤ ((m_p - 1) + 1) + (syracuseVals ((m_p - 1) + 1) N).sum := by rw [Nat.sub_add_cancel hmp1, heq]
      have herr := hland_err (m_p - 1) r (by omega) hlo hhi
      refine ⟨⌊c * L⌋₊, le_rfl, ?_⟩
      have hdev_j := (abs_le.mp (hdev (m_p - 1) (by omega))).2
      have hfl_c : c * L - 1 < (⌊c * L⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (c * L); linarith only [this]
      have hfl_cC : (⌊c_C * L⌋₊ : ℝ) ≤ c_C * L := Nat.floor_le (by positivity)
      have h3c : c_C * L = 3 * (c * L) := by dsimp only [c]; ring
      have hlo_R : ((m_p - 1 : ℕ) : ℝ) + ((syracuseVals (m_p - 1) N).sum : ℝ) ≤ (⌊c_C * L⌋₊ : ℝ) := by exact_mod_cast le_trans hlo hr
      have hdiff_R : ((m_p - 1 : ℕ) : ℝ) - (⌊c * L⌋₊ : ℝ) ≤ (h_K : ℝ) := by
        have hMnn : 0 ≤ M_dev * Real.sqrt L := by positivity
        linarith only [hdev_j, hfl_c, hfl_cC, h3c, hlo_R, hgeom1, hMnn]
      have hj_dist : Int.natAbs (((m_p - 1 : ℕ) : ℤ) - (⌊c * L⌋₊ : ℤ)) ≤ h_K := by
        have hle1 : ⌊c * L⌋₊ ≤ m_p - 1 := by omega
        have h1 : ((m_p - 1 - ⌊c * L⌋₊ : ℕ) : ℝ) ≤ (h_K : ℝ) := by rw [Nat.cast_sub hle1]; exact hdiff_R
        have hnat : m_p - 1 - ⌊c * L⌋₊ ≤ h_K := by exact_mod_cast h1
        omega
      have hosc_jj' := hosc (m_p - 1) ⌊c * L⌋₊ (by omega) (by omega) hj_dist
      have htri := abs_sub_le (collatzLogProcess X ((r : ℝ) / L) N) (Real.sqrt 3 * syrWalkVal_rj X (m_p - 1) N) (Real.sqrt 3 * syrWalkVal_rj X ⌊c * L⌋₊ N)
      have hmul_osc : |Real.sqrt 3 * syrWalkVal_rj X (m_p - 1) N - Real.sqrt 3 * syrWalkVal_rj X ⌊c * L⌋₊ N| ≤ Real.sqrt 3 * η := by
        rw [← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
        exact le_of_lt (mul_lt_mul_of_pos_left hosc_jj' (Real.sqrt_pos.mpr (by norm_num)))
      linarith only [htri, herr, hmul_osc, hη_budget]
  · intro j hj
    by_cases hLj : j + (syracuseVals j N).sum ≤ ⌊c_C * L⌋₊
    · refine ⟨j + (syracuseVals j N).sum, hLj, ?_⟩
      have herr := hland_err j (j + (syracuseVals j N).sum) (by omega) le_rfl (le_of_lt (hstep_L j))
      have hnn : 0 ≤ Real.sqrt 3 * η := by positivity
      linarith only [herr, hη_budget, hnn]
    · refine ⟨⌊c_C * L⌋₊, le_rfl, ?_⟩
      rcases exists_bracket_of_strictMono_rj (f := fun i => i + (syracuseVals i N).sum) (by simp [syracuseVals]) hstep_L hLmp_ge with
        ⟨j_r, hjrm, ⟨hjr_lt, hlo, hhi⟩ | ⟨rfl, heq⟩⟩
      · have herr := hland_err j_r ⌊c_C * L⌋₊ hjr_lt hlo hhi
        have hdev_jr := (abs_le.mp (hdev (j_r + 1) (by omega))).1
        have hfl_c : (⌊c * L⌋₊ : ℝ) ≤ c * L := Nat.floor_le (by positivity)
        have hfl_cC : c_C * L - 1 < (⌊c_C * L⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (c_C * L); linarith only [this]
        have h3c : c_C * L = 3 * (c * L) := by dsimp only [c]; ring
        have hj_R : (j : ℝ) ≤ c * L := le_trans (Nat.cast_le.mpr hj) hfl_c
        have hhi_R : (⌊c_C * L⌋₊ : ℝ) ≤ ((j_r + 1 : ℕ) : ℝ) + ((syracuseVals (j_r + 1) N).sum : ℝ) := by exact_mod_cast hhi
        have hj_gt_jr : j_r < j := by
          by_contra hle; push Not at hle
          have hmono : ∀ a b, a ≤ b → a + (syracuseVals a N).sum ≤ b + (syracuseVals b N).sum := by
            intro a b hab; induction b, hab using Nat.le_induction with
            | base => exact le_rfl
            | succ b _ ih => exact le_trans ih (le_of_lt (hstep_L b))
          have := le_trans (hmono j j_r hle) hlo; omega
        have hdiff_R : (j : ℝ) - (j_r : ℝ) ≤ (h_K : ℝ) := by
          have hMnn : 0 ≤ M_dev * Real.sqrt L := by positivity
          rw [Nat.cast_add, Nat.cast_one] at hdev_jr hhi_R
          linarith only [hdev_jr, hj_R, hfl_cC, h3c, hhi_R, hgeom1, hMnn]
        have hj_dist : Int.natAbs ((j_r : ℤ) - (j : ℤ)) ≤ h_K := by
          have h1 : ((j - j_r : ℕ) : ℝ) ≤ (h_K : ℝ) := by rw [Nat.cast_sub (le_of_lt hj_gt_jr)]; exact hdiff_R
          have hnat : j - j_r ≤ h_K := by exact_mod_cast h1
          omega
        have hosc_jj' := hosc j_r j (by omega) (by omega) hj_dist
        have htri := abs_sub_le (collatzLogProcess X ((⌊c_C * L⌋₊ : ℝ) / L) N) (Real.sqrt 3 * syrWalkVal_rj X j_r N) (Real.sqrt 3 * syrWalkVal_rj X j N)
        have hmul_osc : |Real.sqrt 3 * syrWalkVal_rj X j_r N - Real.sqrt 3 * syrWalkVal_rj X j N| ≤ Real.sqrt 3 * η := by
          rw [← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
          exact le_of_lt (mul_lt_mul_of_pos_left hosc_jj' (Real.sqrt_pos.mpr (by norm_num)))
        linarith only [htri, herr, hmul_osc, hη_budget]
      · exfalso
        have hmono : ∀ a b, a ≤ b → a + (syracuseVals a N).sum ≤ b + (syracuseVals b N).sum := by
          intro a b hab; induction b, hab using Nat.le_induction with
          | base => exact le_rfl
          | succ b _ ih => exact le_trans ih (le_of_lt (hstep_L b))
        have := hmono j m_p (by omega); omega

private theorem comp_shell_det_hausdorff_rj {c_T : ℝ} (hc0 : 0 < c_T) (v : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℕ, 2 * 2 ^ v + 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let Y := X / 2 ^ v
      let α := Real.sqrt (Real.log (Y : ℝ)) / Real.sqrt (Real.log (X : ℝ))
      (1 / 2 : ℝ) ≤ α ∧ α ≤ 1 ∧ 1 - α ≤ δ ∧
      ∀ M : ℕ, 1 ≤ M →
        (∀ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, ∃ r' ≤ ⌊c_T * Real.log (Y : ℝ)⌋₊,
          |compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) (2 ^ v * M) -
            α * compLogProcess Y ((r' : ℝ) / Real.log (Y : ℝ)) M| ≤ δ) ∧
        (∀ r' ≤ ⌊c_T * Real.log (Y : ℝ)⌋₊, ∃ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊,
          |compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) (2 ^ v * M) -
            α * compLogProcess Y ((r' : ℝ) / Real.log (Y : ℝ)) M| ≤ δ) := by
  set σ : ℝ := Real.log 3 / 2
  have hσ_pos : 0 < σ := div_pos log_three_pos_rj (by norm_num)
  set B_v : ℝ := ((v : ℝ) + 1) * Real.log 2
  have hBv_pos : 0 < B_v := mul_pos (by positivity) log_two_pos_rj
  set C_v : ℝ := (4 * (v : ℝ) + 2 * c_T * B_v + 6) * Real.log 2 / σ
  have hCv_pos : 0 < C_v := by dsimp only [C_v]; have := log_two_pos_rj; positivity
  set L_thr : ℝ := max (max (4 * B_v + 4) (2 * B_v / δ + 4)) ((C_v / δ) ^ 2 + 4)
  set X₀ : ℕ := max (2 * 2 ^ v + 2) (⌈Real.exp L_thr⌉₊ + 2)
  refine ⟨X₀, le_max_left _ _, fun {X} hX => ?_⟩
  have hX_ge : 2 * 2 ^ v + 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := by have := Nat.two_pow_pos v; omega
  set Y : ℕ := X / 2 ^ v
  have hY2 : 2 ≤ Y := by dsimp only [Y]; rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos v)]; omega
  have hY_le_X : (Y : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (Nat.div_le_self X (2 ^ v))
  set LX : ℝ := Real.log (X : ℝ) with hLX_def
  set LY : ℝ := Real.log (Y : ℝ) with hLY_def
  have hLX_ge : L_thr ≤ LX := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) hX)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hLX_pos : 0 < LX := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hLY_pos : 0 < LY := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hLY_le_LX : LY ≤ LX := Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) hY_le_X
  have hLX_sub_LY : LX - LY ≤ B_v := by
    have hX_le : (X : ℝ) ≤ 2 * (Y : ℝ) * (2 : ℝ) ^ v := by
      have hnat : X < (Y + 1) * 2 ^ v := by dsimp only [Y]; rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ X (Nat.two_pow_pos v)
      have hR : (X : ℝ) ≤ ((Y : ℝ) + 1) * (2 : ℝ) ^ v := by exact_mod_cast le_of_lt hnat
      have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
      nlinarith only [hR, hY1, show (0 : ℝ) < (2 : ℝ) ^ v by positivity]
    have hlog := Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) hX_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    dsimp only [LX, LY, B_v]; linarith only [hlog]
  set α : ℝ := Real.sqrt LY / Real.sqrt LX
  have hrtLX_pos : 0 < Real.sqrt LX := Real.sqrt_pos.mpr hLX_pos
  have hrtLY_pos : 0 < Real.sqrt LY := Real.sqrt_pos.mpr hLY_pos
  have hα_le1 : α ≤ 1 := (div_le_one hrtLX_pos).mpr (Real.sqrt_le_sqrt hLY_le_LX)
  have hα_lo : (1 / 2 : ℝ) ≤ α := by
    have h1 : 4 * B_v + 4 ≤ LX := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hLX_ge)
    have h2 : LX / 4 ≤ LY := by linarith only [h1, hLX_sub_LY, hBv_pos]
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_div (le_of_lt hLX_pos), show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h3
    rw [le_div_iff₀ hrtLX_pos]; linarith only [h3]
  have h1mα : 1 - α ≤ δ := by
    have hdiff : 1 - α = (LX - LY) / (Real.sqrt LX * (Real.sqrt LX + Real.sqrt LY)) := by
      dsimp only [α]
      have hsq : Real.sqrt LX * Real.sqrt LX - Real.sqrt LY * Real.sqrt LY = LX - LY := by
        rw [Real.mul_self_sqrt (le_of_lt hLX_pos), Real.mul_self_sqrt (le_of_lt hLY_pos)]
      have hne1 : Real.sqrt LX ≠ 0 := ne_of_gt hrtLX_pos
      have hne2 : Real.sqrt LX + Real.sqrt LY ≠ 0 := ne_of_gt (add_pos hrtLX_pos hrtLY_pos)
      field_simp [hne1, hne2]; linarith only [hsq]
    have hden : LX ≤ Real.sqrt LX * (Real.sqrt LX + Real.sqrt LY) := by
      rw [mul_add, Real.mul_self_sqrt (le_of_lt hLX_pos)]; linarith only [mul_pos hrtLX_pos hrtLY_pos]
    have h1 : 1 - α ≤ B_v / LX := by
      rw [hdiff]
      exact le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hLY_le_LX) hLX_pos hden)
        (div_le_div_of_nonneg_right hLX_sub_LY (le_of_lt hLX_pos))
    have h2 : 2 * B_v / δ + 4 ≤ LX := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hLX_ge)
    have h3 : B_v / LX ≤ δ := by
      rw [div_le_iff₀ hLX_pos]
      have hmul := (div_le_iff₀ hδ).mp (show 2 * B_v / δ ≤ LX by linarith only [h2])
      have hrew : δ * LX = LX * δ := mul_comm _ _
      linarith only [hmul, hrew, hBv_pos]
    linarith only [h1, h3]
  have hCv_div : C_v / Real.sqrt LX ≤ δ := by
    have h1 : (C_v / δ) ^ 2 + 4 ≤ LX := le_trans (le_max_right _ _) hLX_ge
    have h2 := Real.sqrt_le_sqrt (show (C_v / δ) ^ 2 ≤ LX by linarith only [h1])
    rw [Real.sqrt_sq (by positivity)] at h2
    rw [div_le_iff₀ hrtLX_pos]
    have hmul := (div_le_iff₀ hδ).mp h2
    have hrew : δ * Real.sqrt LX = Real.sqrt LX * δ := mul_comm _ _
    linarith only [hmul, hrew]
  refine ⟨hα_lo, hα_le1, h1mα, fun M hM1 => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hlog2vM : Real.log ((2 ^ v * M : ℕ) : ℝ) = (v : ℝ) * Real.log 2 + Real.log (M : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_pow]
  have hlog43_half : Real.log (4 / 3 : ℝ) / 2 ≤ Real.log 2 := by
    have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [hlog43]; linarith only [log_three_pos_rj]
  have hpair_diff : ∀ r r' : ℕ, v ≤ r → ((Int.natAbs (((r - v : ℕ) : ℤ) - (r' : ℤ)) : ℕ) : ℝ) ≤ c_T * B_v + (v : ℝ) + 2 →
      |compLogProcess X ((r : ℝ) / LX) (2 ^ v * M) - α * compLogProcess Y ((r' : ℝ) / LY) M| ≤ δ := by
    intro r r' hvr hgap
    set d_rr : ℕ := Int.natAbs (((r - v : ℕ) : ℤ) - (r' : ℤ))
    have hiter_eq : compIter r (2 ^ v * M) = compIter (r - v) M := by
      conv_lhs => rw [show r = (r - v) + v by omega]
      rw [compIter_add, compIter_two_pow_mul_le_rj M le_rfl, Nat.sub_self, pow_zero, one_mul]
    have hlog_step : |Real.log (compIter (r - v) M : ℝ) - Real.log (compIter r' M : ℝ)| ≤ (d_rr : ℝ) * Real.log 2 := by
      rcases le_total r' (r - v) with hle | hle
      · have heq : compIter (r - v) M = compIter d_rr (compIter r' M) := by
          rw [← compIter_add, show d_rr + r' = r - v by dsimp only [d_rr]; omega]
        rw [heq]; exact (compIter_log_step_bound_rj (compIter_log_step_bound_rj hM1 r').1 d_rr).2
      · have heq : compIter r' M = compIter d_rr (compIter (r - v) M) := by
          rw [← compIter_add, show d_rr + (r - v) = r' by dsimp only [d_rr]; omega]
        rw [heq, abs_sub_comm]; exact (compIter_log_step_bound_rj (compIter_log_step_bound_rj hM1 (r - v)).1 d_rr).2
    have hα_cancel : α * compLogProcess Y ((r' : ℝ) / LY) M =
        (Real.log (compIter r' M : ℝ) - Real.log (M : ℝ) + (r' : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) / (σ * Real.sqrt LX) := by
      unfold compLogProcess; rw [floor_div_log_mul_log_rj hY2 r', ← hLY_def]
      dsimp only [α, σ]; field_simp [ne_of_gt hσ_pos, ne_of_gt hrtLY_pos, ne_of_gt hrtLX_pos]
    have hsub_eq : compLogProcess X ((r : ℝ) / LX) (2 ^ v * M) - α * compLogProcess Y ((r' : ℝ) / LY) M =
        ((Real.log (compIter (r - v) M : ℝ) - Real.log (compIter r' M : ℝ)) - (v : ℝ) * Real.log 2 +
          (((r : ℝ) - (r' : ℝ)) * (Real.log (4 / 3 : ℝ) / 2))) / (σ * Real.sqrt LX) := by
      rw [hα_cancel]; unfold compLogProcess; rw [floor_div_log_mul_log_rj hX2 r, hiter_eq, hlog2vM, ← hLX_def]
      dsimp only [σ]; rw [← sub_div]; congr 1; ring
    rw [hsub_eq, abs_div, abs_of_pos (mul_pos hσ_pos hrtLX_pos)]
    have hrr'_abs : |(r : ℝ) - (r' : ℝ)| ≤ (d_rr : ℝ) + (v : ℝ) := by
      have h1 : (r : ℝ) - (r' : ℝ) = (((r - v : ℕ) : ℝ) - (r' : ℝ)) + (v : ℝ) := by rw [Nat.cast_sub hvr]; ring
      have h2 : |((r - v : ℕ) : ℝ) - (r' : ℝ)| = (d_rr : ℝ) := by
        dsimp only [d_rr]
        rw [show ((r - v : ℕ) : ℝ) - (r' : ℝ) = ((((r - v : ℕ) : ℤ) - (r' : ℤ) : ℤ) : ℝ) by push_cast; rfl,
          ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h1]; linarith only [abs_add_le (((r - v : ℕ) : ℝ) - (r' : ℝ)) (v : ℝ), h2, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v)]
    have hnum_le : |(Real.log (compIter (r - v) M : ℝ) - Real.log (compIter r' M : ℝ)) - (v : ℝ) * Real.log 2 +
        ((r : ℝ) - (r' : ℝ)) * (Real.log (4 / 3 : ℝ) / 2)| ≤ C_v * σ := by
      have ht1 := abs_add_le ((Real.log (compIter (r - v) M : ℝ) - Real.log (compIter r' M : ℝ)) - (v : ℝ) * Real.log 2)
        (((r : ℝ) - (r' : ℝ)) * (Real.log (4 / 3 : ℝ) / 2))
      have ht2 := abs_sub (Real.log (compIter (r - v) M : ℝ) - Real.log (compIter r' M : ℝ)) ((v : ℝ) * Real.log 2)
      have h3 : |((r : ℝ) - (r' : ℝ)) * (Real.log (4 / 3 : ℝ) / 2)| ≤ ((d_rr : ℝ) + (v : ℝ)) * Real.log 2 := by
        rw [abs_mul, abs_of_pos (div_pos log_four_thirds_pos_rj (by norm_num))]
        exact mul_le_mul hrr'_abs hlog43_half (div_nonneg (le_of_lt log_four_thirds_pos_rj) (by norm_num)) (by positivity)
      have hv_nn : |(v : ℝ) * Real.log 2| = (v : ℝ) * Real.log 2 := abs_of_nonneg (by positivity)
      have hCv_eq : C_v * σ = (4 * (v : ℝ) + 2 * c_T * B_v + 6) * Real.log 2 := by
        dsimp only [C_v]; exact div_mul_cancel₀ _ (ne_of_gt hσ_pos)
      have hgap_log := mul_le_mul_of_nonneg_right hgap (le_of_lt log_two_pos_rj)
      linarith only [ht1, ht2, hlog_step, h3, hv_nn, hCv_eq, hgap_log, log_two_pos_rj]
    have hdiv := div_le_div_of_nonneg_right hnum_le (le_of_lt (mul_pos hσ_pos hrtLX_pos))
    have hsimp : C_v * σ / (σ * Real.sqrt LX) = C_v / Real.sqrt LX := by
      rw [mul_comm C_v σ, mul_div_mul_left _ _ (ne_of_gt hσ_pos)]
    linarith only [hdiv, hsimp, hCv_div]
  have hfloor_gap : ((⌊c_T * LX⌋₊ - ⌊c_T * LY⌋₊ : ℕ) : ℝ) ≤ c_T * B_v + 2 := by
    have hle_fl : ⌊c_T * LY⌋₊ ≤ ⌊c_T * LX⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left hLY_le_LX (le_of_lt hc0))
    rw [Nat.cast_sub hle_fl]
    have h1 := Nat.floor_le (show 0 ≤ c_T * LX by positivity)
    have h2 := Nat.lt_floor_add_one (c_T * LY)
    have h3 : c_T * (LX - LY) ≤ c_T * B_v := mul_le_mul_of_nonneg_left hLX_sub_LY (le_of_lt hc0)
    linarith only [h1, h2, h3]
  constructor
  · intro r hr
    by_cases hrv : r < v
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have h0 : compLogProcess Y ((0 : ℕ) / LY) M = 0 := by unfold compLogProcess; simp [compIter_zero]
      rw [h0, mul_zero, sub_zero]
      unfold compLogProcess; rw [floor_div_log_mul_log_rj hX2 r, compIter_two_pow_mul_le_rj M (le_of_lt hrv)]
      have hlog_vr : Real.log ((2 ^ (v - r) * M : ℕ) : ℝ) = ((v - r : ℕ) : ℝ) * Real.log 2 + Real.log (M : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_pow]
      rw [hlog_vr, hlog2vM, abs_div, abs_of_pos (mul_pos hσ_pos hrtLX_pos)]
      have hnum : |((v - r : ℕ) : ℝ) * Real.log 2 + Real.log (M : ℝ) - ((v : ℝ) * Real.log 2 + Real.log (M : ℝ)) +
          (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2)| ≤ C_v * σ := by
        have hrew : ((v - r : ℕ) : ℝ) * Real.log 2 + Real.log (M : ℝ) - ((v : ℝ) * Real.log 2 + Real.log (M : ℝ)) +
            (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2) = (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2 - Real.log 2) := by
          rw [Nat.cast_sub (le_of_lt hrv)]; ring
        rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
        have habs : |Real.log (4 / 3 : ℝ) / 2 - Real.log 2| ≤ Real.log 2 :=
          abs_le.mpr ⟨by linarith only [log_four_thirds_pos_rj, log_two_pos_rj], by linarith only [hlog43_half, log_two_pos_rj]⟩
        have hr_le : (r : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr (le_of_lt hrv)
        have hCv_eq : C_v * σ = (4 * (v : ℝ) + 2 * c_T * B_v + 6) * Real.log 2 := by
          dsimp only [C_v]; exact div_mul_cancel₀ _ (ne_of_gt hσ_pos)
        have hprod := mul_le_mul hr_le habs (abs_nonneg _) (Nat.cast_nonneg v)
        have hnn : 0 ≤ (2 * c_T * B_v + 6) * Real.log 2 := by have := log_two_pos_rj; positivity
        linarith only [hprod, hCv_eq, hnn, mul_nonneg (Nat.cast_nonneg (α := ℝ) v) (le_of_lt log_two_pos_rj)]
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hσ_pos hrtLX_pos))
      have hsimp : C_v * σ / (σ * Real.sqrt LX) = C_v / Real.sqrt LX := by
        rw [mul_comm C_v σ, mul_div_mul_left _ _ (ne_of_gt hσ_pos)]
      linarith only [hdiv, hsimp, hCv_div]
    · set r' : ℕ := min (r - v) ⌊c_T * LY⌋₊
      refine ⟨r', min_le_right _ _, hpair_diff r r' (not_lt.mp hrv) ?_⟩
      by_cases hle : r - v ≤ ⌊c_T * LY⌋₊
      · have : r' = r - v := min_eq_left hle; rw [this]; simp; positivity
      · have hr' : r' = ⌊c_T * LY⌋₊ := min_eq_right (le_of_not_ge hle)
        rw [hr']
        have hsub : Int.natAbs (((r - v : ℕ) : ℤ) - (⌊c_T * LY⌋₊ : ℤ)) ≤ ⌊c_T * LX⌋₊ - ⌊c_T * LY⌋₊ := by omega
        have hR : ((Int.natAbs (((r - v : ℕ) : ℤ) - (⌊c_T * LY⌋₊ : ℤ)) : ℕ) : ℝ) ≤ ((⌊c_T * LX⌋₊ - ⌊c_T * LY⌋₊ : ℕ) : ℝ) :=
          Nat.cast_le.mpr hsub
        linarith only [hR, hfloor_gap, Nat.cast_nonneg (α := ℝ) v]
  · intro r' hr'
    rw [← hLY_def] at hr'
    set r : ℕ := min (r' + v) ⌊c_T * LX⌋₊
    have hle_fl : ⌊c_T * LY⌋₊ ≤ ⌊c_T * LX⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left hLY_le_LX (le_of_lt hc0))
    by_cases hv_le : v ≤ ⌊c_T * LX⌋₊
    · refine ⟨r, min_le_right _ _, hpair_diff r r' (le_min (by omega) hv_le) ?_⟩
      by_cases hle : r' + v ≤ ⌊c_T * LX⌋₊
      · have : r = r' + v := min_eq_left hle; rw [this, Nat.add_sub_cancel]; simp; positivity
      · have hr : r = ⌊c_T * LX⌋₊ := min_eq_right (le_of_not_ge hle)
        rw [hr]
        have hsub : Int.natAbs (((⌊c_T * LX⌋₊ - v : ℕ) : ℤ) - (r' : ℤ)) ≤ v := by omega
        have hR : ((Int.natAbs (((⌊c_T * LX⌋₊ - v : ℕ) : ℤ) - (r' : ℤ)) : ℕ) : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr hsub
        linarith only [hR, show 0 ≤ c_T * B_v by positivity]
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have h0 : compLogProcess X ((0 : ℕ) / LX) (2 ^ v * M) = 0 := by unfold compLogProcess; simp [compIter_zero]
      rw [h0, zero_sub, abs_neg]
      have hα_cancel : α * compLogProcess Y ((r' : ℝ) / LY) M =
          (Real.log (compIter r' M : ℝ) - Real.log (M : ℝ) + (r' : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) / (σ * Real.sqrt LX) := by
        unfold compLogProcess; rw [floor_div_log_mul_log_rj hY2 r', ← hLY_def]
        dsimp only [α, σ]; field_simp [ne_of_gt hσ_pos, ne_of_gt hrtLY_pos, ne_of_gt hrtLX_pos]
      rw [hα_cancel, abs_div, abs_of_pos (mul_pos hσ_pos hrtLX_pos)]
      have hstep := (compIter_log_step_bound_rj hM1 r').2
      have hr'_lt : (r' : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr (by omega)
      have hnum : |Real.log (compIter r' M : ℝ) - Real.log (M : ℝ) + (r' : ℝ) * (Real.log (4 / 3 : ℝ) / 2)| ≤ C_v * σ := by
        have ht := abs_add_le (Real.log (compIter r' M : ℝ) - Real.log (M : ℝ)) ((r' : ℝ) * (Real.log (4 / 3 : ℝ) / 2))
        have h1 : |(r' : ℝ) * (Real.log (4 / 3 : ℝ) / 2)| ≤ (v : ℝ) * Real.log 2 := by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul hr'_lt hlog43_half (div_nonneg (le_of_lt log_four_thirds_pos_rj) (by norm_num)) (Nat.cast_nonneg v)
        have h2 : (r' : ℝ) * Real.log 2 ≤ (v : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hr'_lt (le_of_lt log_two_pos_rj)
        have hCv_eq : C_v * σ = (4 * (v : ℝ) + 2 * c_T * B_v + 6) * Real.log 2 := by
          dsimp only [C_v]; exact div_mul_cancel₀ _ (ne_of_gt hσ_pos)
        have hnn : 0 ≤ (2 * (v : ℝ) + 2 * c_T * B_v + 6) * Real.log 2 := by have := log_two_pos_rj; positivity
        linarith only [ht, hstep, h1, h2, hCv_eq, hnn]
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hσ_pos hrtLX_pos))
      have hsimp : C_v * σ / (σ * Real.sqrt LX) = C_v / Real.sqrt LX := by
        rw [mul_comm C_v σ, mul_div_mul_left _ _ (ne_of_gt hσ_pos)]
      linarith only [hdiv, hsimp, hCv_div]

private theorem collatz_shell_det_hausdorff_rj {c_C : ℝ} (hc0 : 0 < c_C) (v : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℕ, 2 * 2 ^ v + 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let Y := X / 2 ^ v
      let α := Real.sqrt (Real.log (Y : ℝ)) / Real.sqrt (Real.log (X : ℝ))
      (1 / 2 : ℝ) ≤ α ∧ α ≤ 1 ∧ 1 - α ≤ δ ∧
      ∀ M : ℕ, 1 ≤ M →
        (∀ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, ∃ r' ≤ ⌊c_C * Real.log (Y : ℝ)⌋₊,
          |collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) (2 ^ v * M) -
            α * collatzLogProcess Y ((r' : ℝ) / Real.log (Y : ℝ)) M| ≤ δ) ∧
        (∀ r' ≤ ⌊c_C * Real.log (Y : ℝ)⌋₊, ∃ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊,
          |collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) (2 ^ v * M) -
            α * collatzLogProcess Y ((r' : ℝ) / Real.log (Y : ℝ)) M| ≤ δ) := by
  set σ : ℝ := Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)
  have hσ_pos : 0 < σ := by dsimp only [σ]; have := log_six_pos_rj; positivity
  set B_v : ℝ := ((v : ℝ) + 1) * Real.log 2
  have hBv_pos : 0 < B_v := mul_pos (by positivity) log_two_pos_rj
  set C_v : ℝ := (5 * (v : ℝ) + 3 * c_C * B_v + 8) * Real.log 2 / σ
  have hCv_pos : 0 < C_v := by dsimp only [C_v]; have := log_two_pos_rj; positivity
  set L_thr : ℝ := max (max (4 * B_v + 4) (2 * B_v / δ + 4)) ((C_v / δ) ^ 2 + 4)
  set X₀ : ℕ := max (2 * 2 ^ v + 2) (⌈Real.exp L_thr⌉₊ + 2)
  refine ⟨X₀, le_max_left _ _, fun {X} hX => ?_⟩
  have hX_ge : 2 * 2 ^ v + 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := by have := Nat.two_pow_pos v; omega
  set Y : ℕ := X / 2 ^ v
  have hY2 : 2 ≤ Y := by dsimp only [Y]; rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos v)]; omega
  have hY_le_X : (Y : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (Nat.div_le_self X (2 ^ v))
  set LX : ℝ := Real.log (X : ℝ) with hLX_def
  set LY : ℝ := Real.log (Y : ℝ) with hLY_def
  have hLX_ge : L_thr ≤ LX := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) hX)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hLX_pos : 0 < LX := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hLY_pos : 0 < LY := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hLY_le_LX : LY ≤ LX := Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) hY_le_X
  have hLX_sub_LY : LX - LY ≤ B_v := by
    have hX_le : (X : ℝ) ≤ 2 * (Y : ℝ) * (2 : ℝ) ^ v := by
      have hnat : X < (Y + 1) * 2 ^ v := by dsimp only [Y]; rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ X (Nat.two_pow_pos v)
      have hR : (X : ℝ) ≤ ((Y : ℝ) + 1) * (2 : ℝ) ^ v := by exact_mod_cast le_of_lt hnat
      have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
      nlinarith only [hR, hY1, show (0 : ℝ) < (2 : ℝ) ^ v by positivity]
    have hlog := Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) hX_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    dsimp only [LX, LY, B_v]; linarith only [hlog]
  set α : ℝ := Real.sqrt LY / Real.sqrt LX
  have hrtLX_pos : 0 < Real.sqrt LX := Real.sqrt_pos.mpr hLX_pos
  have hrtLY_pos : 0 < Real.sqrt LY := Real.sqrt_pos.mpr hLY_pos
  have hα_le1 : α ≤ 1 := (div_le_one hrtLX_pos).mpr (Real.sqrt_le_sqrt hLY_le_LX)
  have hα_lo : (1 / 2 : ℝ) ≤ α := by
    have h1 : 4 * B_v + 4 ≤ LX := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hLX_ge)
    have h2 : LX / 4 ≤ LY := by linarith only [h1, hLX_sub_LY, hBv_pos]
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_div (le_of_lt hLX_pos), show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h3
    rw [le_div_iff₀ hrtLX_pos]; linarith only [h3]
  have h1mα : 1 - α ≤ δ := by
    have hdiff : 1 - α = (LX - LY) / (Real.sqrt LX * (Real.sqrt LX + Real.sqrt LY)) := by
      dsimp only [α]
      have hsq : Real.sqrt LX * Real.sqrt LX - Real.sqrt LY * Real.sqrt LY = LX - LY := by
        rw [Real.mul_self_sqrt (le_of_lt hLX_pos), Real.mul_self_sqrt (le_of_lt hLY_pos)]
      have hne1 : Real.sqrt LX ≠ 0 := ne_of_gt hrtLX_pos
      have hne2 : Real.sqrt LX + Real.sqrt LY ≠ 0 := ne_of_gt (add_pos hrtLX_pos hrtLY_pos)
      field_simp [hne1, hne2]; linarith only [hsq]
    have hden : LX ≤ Real.sqrt LX * (Real.sqrt LX + Real.sqrt LY) := by
      rw [mul_add, Real.mul_self_sqrt (le_of_lt hLX_pos)]; linarith only [mul_pos hrtLX_pos hrtLY_pos]
    have h1 : 1 - α ≤ B_v / LX := by
      rw [hdiff]
      exact le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hLY_le_LX) hLX_pos hden)
        (div_le_div_of_nonneg_right hLX_sub_LY (le_of_lt hLX_pos))
    have h2 : 2 * B_v / δ + 4 ≤ LX := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hLX_ge)
    have h3 : B_v / LX ≤ δ := by
      rw [div_le_iff₀ hLX_pos]
      have hmul := (div_le_iff₀ hδ).mp (show 2 * B_v / δ ≤ LX by linarith only [h2])
      have hrew : δ * LX = LX * δ := mul_comm _ _
      linarith only [hmul, hrew, hBv_pos]
    linarith only [h1, h3]
  have hCv_div : C_v / Real.sqrt LX ≤ δ := by
    have h1 : (C_v / δ) ^ 2 + 4 ≤ LX := le_trans (le_max_right _ _) hLX_ge
    have h2 := Real.sqrt_le_sqrt (show (C_v / δ) ^ 2 ≤ LX by linarith only [h1])
    rw [Real.sqrt_sq (by positivity)] at h2
    rw [div_le_iff₀ hrtLX_pos]
    have hmul := (div_le_iff₀ hδ).mp h2
    have hrew : δ * Real.sqrt LX = Real.sqrt LX * δ := mul_comm _ _
    linarith only [hmul, hrew]
  refine ⟨hα_lo, hα_le1, h1mα, fun M hM1 => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hlog2vM : Real.log ((2 ^ v * M : ℕ) : ℝ) = (v : ℝ) * Real.log 2 + Real.log (M : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_pow]
  have hlog43_third : Real.log (4 / 3 : ℝ) / 3 ≤ Real.log 2 := by
    have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [hlog43]; linarith only [log_two_pos_rj, log_three_pos_rj]
  have hpair_diff : ∀ r r' : ℕ, v ≤ r → ((Int.natAbs (((r - v : ℕ) : ℤ) - (r' : ℤ)) : ℕ) : ℝ) ≤ c_C * B_v + (v : ℝ) + 2 →
      |collatzLogProcess X ((r : ℝ) / LX) (2 ^ v * M) - α * collatzLogProcess Y ((r' : ℝ) / LY) M| ≤ δ := by
    intro r r' hvr hgap
    set d_rr : ℕ := Int.natAbs (((r - v : ℕ) : ℤ) - (r' : ℤ))
    have hiter_eq : collatzIter r (2 ^ v * M) = collatzIter (r - v) M := by
      conv_lhs => rw [show r = (r - v) + v by omega]
      rw [collatzIter_add, collatzIter_two_pow_mul_le_rj M le_rfl, Nat.sub_self, pow_zero, one_mul]
    have hlog_step : |Real.log (collatzIter (r - v) M : ℝ) - Real.log (collatzIter r' M : ℝ)| ≤ 2 * (d_rr : ℝ) * Real.log 2 := by
      rcases le_total r' (r - v) with hle | hle
      · have heq : collatzIter (r - v) M = collatzIter d_rr (collatzIter r' M) := by
          rw [← collatzIter_add, show d_rr + r' = r - v by dsimp only [d_rr]; omega]
        rw [heq]; exact (collatzIter_log_step_bound_rj (collatzIter_log_step_bound_rj hM1 r').1 d_rr).2
      · have heq : collatzIter r' M = collatzIter d_rr (collatzIter (r - v) M) := by
          rw [← collatzIter_add, show d_rr + (r - v) = r' by dsimp only [d_rr]; omega]
        rw [heq, abs_sub_comm]; exact (collatzIter_log_step_bound_rj (collatzIter_log_step_bound_rj hM1 (r - v)).1 d_rr).2
    have hα_cancel : α * collatzLogProcess Y ((r' : ℝ) / LY) M =
        (Real.log (collatzIter r' M : ℝ) - Real.log (M : ℝ) + (r' : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) / (σ * Real.sqrt LX) := by
      unfold collatzLogProcess; rw [floor_div_log_mul_log_rj hY2 r', ← hLY_def]
      dsimp only [α, σ]; field_simp [ne_of_gt hσ_pos, ne_of_gt hrtLY_pos, ne_of_gt hrtLX_pos]
    have hsub_eq : collatzLogProcess X ((r : ℝ) / LX) (2 ^ v * M) - α * collatzLogProcess Y ((r' : ℝ) / LY) M =
        ((Real.log (collatzIter (r - v) M : ℝ) - Real.log (collatzIter r' M : ℝ)) - (v : ℝ) * Real.log 2 +
          (((r : ℝ) - (r' : ℝ)) * (Real.log (4 / 3 : ℝ) / 3))) / (σ * Real.sqrt LX) := by
      rw [hα_cancel]; unfold collatzLogProcess; rw [floor_div_log_mul_log_rj hX2 r, hiter_eq, hlog2vM, ← hLX_def]
      dsimp only [σ]; rw [← sub_div]; congr 1; ring
    rw [hsub_eq, abs_div, abs_of_pos (mul_pos hσ_pos hrtLX_pos)]
    have hrr'_abs : |(r : ℝ) - (r' : ℝ)| ≤ (d_rr : ℝ) + (v : ℝ) := by
      have h1 : (r : ℝ) - (r' : ℝ) = (((r - v : ℕ) : ℝ) - (r' : ℝ)) + (v : ℝ) := by rw [Nat.cast_sub hvr]; ring
      have h2 : |((r - v : ℕ) : ℝ) - (r' : ℝ)| = (d_rr : ℝ) := by
        dsimp only [d_rr]
        rw [show ((r - v : ℕ) : ℝ) - (r' : ℝ) = ((((r - v : ℕ) : ℤ) - (r' : ℤ) : ℤ) : ℝ) by push_cast; rfl,
          ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h1]; linarith only [abs_add_le (((r - v : ℕ) : ℝ) - (r' : ℝ)) (v : ℝ), h2, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v)]
    have hnum_le : |(Real.log (collatzIter (r - v) M : ℝ) - Real.log (collatzIter r' M : ℝ)) - (v : ℝ) * Real.log 2 +
        ((r : ℝ) - (r' : ℝ)) * (Real.log (4 / 3 : ℝ) / 3)| ≤ C_v * σ := by
      have ht1 := abs_add_le ((Real.log (collatzIter (r - v) M : ℝ) - Real.log (collatzIter r' M : ℝ)) - (v : ℝ) * Real.log 2)
        (((r : ℝ) - (r' : ℝ)) * (Real.log (4 / 3 : ℝ) / 3))
      have ht2 := abs_sub (Real.log (collatzIter (r - v) M : ℝ) - Real.log (collatzIter r' M : ℝ)) ((v : ℝ) * Real.log 2)
      have h3 : |((r : ℝ) - (r' : ℝ)) * (Real.log (4 / 3 : ℝ) / 3)| ≤ ((d_rr : ℝ) + (v : ℝ)) * Real.log 2 := by
        rw [abs_mul, abs_of_pos (div_pos log_four_thirds_pos_rj (by norm_num))]
        exact mul_le_mul hrr'_abs hlog43_third (div_nonneg (le_of_lt log_four_thirds_pos_rj) (by norm_num)) (by positivity)
      have hv_nn : |(v : ℝ) * Real.log 2| = (v : ℝ) * Real.log 2 := abs_of_nonneg (by positivity)
      have hCv_eq : C_v * σ = (5 * (v : ℝ) + 3 * c_C * B_v + 8) * Real.log 2 := by
        dsimp only [C_v]; exact div_mul_cancel₀ _ (ne_of_gt hσ_pos)
      have hgap_log := mul_le_mul_of_nonneg_right hgap (le_of_lt log_two_pos_rj)
      linarith only [ht1, ht2, hlog_step, h3, hv_nn, hCv_eq, hgap_log, log_two_pos_rj]
    have hdiv := div_le_div_of_nonneg_right hnum_le (le_of_lt (mul_pos hσ_pos hrtLX_pos))
    have hsimp : C_v * σ / (σ * Real.sqrt LX) = C_v / Real.sqrt LX := by
      rw [mul_comm C_v σ, mul_div_mul_left _ _ (ne_of_gt hσ_pos)]
    linarith only [hdiv, hsimp, hCv_div]
  have hfloor_gap : ((⌊c_C * LX⌋₊ - ⌊c_C * LY⌋₊ : ℕ) : ℝ) ≤ c_C * B_v + 2 := by
    have hle_fl : ⌊c_C * LY⌋₊ ≤ ⌊c_C * LX⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left hLY_le_LX (le_of_lt hc0))
    rw [Nat.cast_sub hle_fl]
    have h1 := Nat.floor_le (show 0 ≤ c_C * LX by positivity)
    have h2 := Nat.lt_floor_add_one (c_C * LY)
    have h3 : c_C * (LX - LY) ≤ c_C * B_v := mul_le_mul_of_nonneg_left hLX_sub_LY (le_of_lt hc0)
    linarith only [h1, h2, h3]
  constructor
  · intro r hr
    by_cases hrv : r < v
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have h0 : collatzLogProcess Y ((0 : ℕ) / LY) M = 0 := by unfold collatzLogProcess; simp [collatzIter_zero]
      rw [h0, mul_zero, sub_zero]
      unfold collatzLogProcess; rw [floor_div_log_mul_log_rj hX2 r, collatzIter_two_pow_mul_le_rj M (le_of_lt hrv)]
      have hlog_vr : Real.log ((2 ^ (v - r) * M : ℕ) : ℝ) = ((v - r : ℕ) : ℝ) * Real.log 2 + Real.log (M : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_pow]
      rw [hlog_vr, hlog2vM, abs_div, abs_of_pos (mul_pos hσ_pos hrtLX_pos)]
      have hnum : |((v - r : ℕ) : ℝ) * Real.log 2 + Real.log (M : ℝ) - ((v : ℝ) * Real.log 2 + Real.log (M : ℝ)) +
          (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3)| ≤ C_v * σ := by
        have hrew : ((v - r : ℕ) : ℝ) * Real.log 2 + Real.log (M : ℝ) - ((v : ℝ) * Real.log 2 + Real.log (M : ℝ)) +
            (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3) = (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3 - Real.log 2) := by
          rw [Nat.cast_sub (le_of_lt hrv)]; ring
        rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
        have habs : |Real.log (4 / 3 : ℝ) / 3 - Real.log 2| ≤ Real.log 2 :=
          abs_le.mpr ⟨by linarith only [log_four_thirds_pos_rj, log_two_pos_rj], by linarith only [hlog43_third, log_two_pos_rj]⟩
        have hr_le : (r : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr (le_of_lt hrv)
        have hCv_eq : C_v * σ = (5 * (v : ℝ) + 3 * c_C * B_v + 8) * Real.log 2 := by
          dsimp only [C_v]; exact div_mul_cancel₀ _ (ne_of_gt hσ_pos)
        have hprod := mul_le_mul hr_le habs (abs_nonneg _) (Nat.cast_nonneg v)
        have hnn : 0 ≤ (4 * (v : ℝ) + 3 * c_C * B_v + 8) * Real.log 2 := by have := log_two_pos_rj; positivity
        linarith only [hprod, hCv_eq, hnn]
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hσ_pos hrtLX_pos))
      have hsimp : C_v * σ / (σ * Real.sqrt LX) = C_v / Real.sqrt LX := by
        rw [mul_comm C_v σ, mul_div_mul_left _ _ (ne_of_gt hσ_pos)]
      linarith only [hdiv, hsimp, hCv_div]
    · set r' : ℕ := min (r - v) ⌊c_C * LY⌋₊
      refine ⟨r', min_le_right _ _, hpair_diff r r' (not_lt.mp hrv) ?_⟩
      by_cases hle : r - v ≤ ⌊c_C * LY⌋₊
      · have : r' = r - v := min_eq_left hle; rw [this]; simp; positivity
      · have hr' : r' = ⌊c_C * LY⌋₊ := min_eq_right (le_of_not_ge hle)
        rw [hr']
        have hsub : Int.natAbs (((r - v : ℕ) : ℤ) - (⌊c_C * LY⌋₊ : ℤ)) ≤ ⌊c_C * LX⌋₊ - ⌊c_C * LY⌋₊ := by omega
        have hR : ((Int.natAbs (((r - v : ℕ) : ℤ) - (⌊c_C * LY⌋₊ : ℤ)) : ℕ) : ℝ) ≤ ((⌊c_C * LX⌋₊ - ⌊c_C * LY⌋₊ : ℕ) : ℝ) :=
          Nat.cast_le.mpr hsub
        linarith only [hR, hfloor_gap, Nat.cast_nonneg (α := ℝ) v]
  · intro r' hr'
    rw [← hLY_def] at hr'
    set r : ℕ := min (r' + v) ⌊c_C * LX⌋₊
    have hle_fl : ⌊c_C * LY⌋₊ ≤ ⌊c_C * LX⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left hLY_le_LX (le_of_lt hc0))
    by_cases hv_le : v ≤ ⌊c_C * LX⌋₊
    · refine ⟨r, min_le_right _ _, hpair_diff r r' (le_min (by omega) hv_le) ?_⟩
      by_cases hle : r' + v ≤ ⌊c_C * LX⌋₊
      · have : r = r' + v := min_eq_left hle; rw [this, Nat.add_sub_cancel]; simp; positivity
      · have hr : r = ⌊c_C * LX⌋₊ := min_eq_right (le_of_not_ge hle)
        rw [hr]
        have hsub : Int.natAbs (((⌊c_C * LX⌋₊ - v : ℕ) : ℤ) - (r' : ℤ)) ≤ v := by omega
        have hR : ((Int.natAbs (((⌊c_C * LX⌋₊ - v : ℕ) : ℤ) - (r' : ℤ)) : ℕ) : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr hsub
        linarith only [hR, show 0 ≤ c_C * B_v by positivity]
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have h0 : collatzLogProcess X ((0 : ℕ) / LX) (2 ^ v * M) = 0 := by unfold collatzLogProcess; simp [collatzIter_zero]
      rw [h0, zero_sub, abs_neg]
      have hα_cancel : α * collatzLogProcess Y ((r' : ℝ) / LY) M =
          (Real.log (collatzIter r' M : ℝ) - Real.log (M : ℝ) + (r' : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) / (σ * Real.sqrt LX) := by
        unfold collatzLogProcess; rw [floor_div_log_mul_log_rj hY2 r', ← hLY_def]
        dsimp only [α, σ]; field_simp [ne_of_gt hσ_pos, ne_of_gt hrtLY_pos, ne_of_gt hrtLX_pos]
      rw [hα_cancel, abs_div, abs_of_pos (mul_pos hσ_pos hrtLX_pos)]
      have hstep := (collatzIter_log_step_bound_rj hM1 r').2
      have hr'_lt : (r' : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr (by omega)
      have hnum : |Real.log (collatzIter r' M : ℝ) - Real.log (M : ℝ) + (r' : ℝ) * (Real.log (4 / 3 : ℝ) / 3)| ≤ C_v * σ := by
        have ht := abs_add_le (Real.log (collatzIter r' M : ℝ) - Real.log (M : ℝ)) ((r' : ℝ) * (Real.log (4 / 3 : ℝ) / 3))
        have h1 : |(r' : ℝ) * (Real.log (4 / 3 : ℝ) / 3)| ≤ (v : ℝ) * Real.log 2 := by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul hr'_lt hlog43_third (div_nonneg (le_of_lt log_four_thirds_pos_rj) (by norm_num)) (Nat.cast_nonneg v)
        have h2 : 2 * (r' : ℝ) * Real.log 2 ≤ 2 * (v : ℝ) * Real.log 2 := by
          have := mul_le_mul_of_nonneg_right hr'_lt (le_of_lt log_two_pos_rj); linarith only [this]
        have hCv_eq : C_v * σ = (5 * (v : ℝ) + 3 * c_C * B_v + 8) * Real.log 2 := by
          dsimp only [C_v]; exact div_mul_cancel₀ _ (ne_of_gt hσ_pos)
        have hnn : 0 ≤ (2 * (v : ℝ) + 3 * c_C * B_v + 8) * Real.log 2 := by have := log_two_pos_rj; positivity
        linarith only [ht, hstep, h1, h2, hCv_eq, hnn]
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hσ_pos hrtLX_pos))
      have hsimp : C_v * σ / (σ * Real.sqrt LX) = C_v / Real.sqrt LX := by
        rw [mul_comm C_v σ, mul_div_mul_left _ _ (ne_of_gt hσ_pos)]
      linarith only [hdiv, hsimp, hCv_div]

/-! #### Public Compressed & Standard Collatz Strip and Feller Range Laws on ALL `[1, X]` -/

private theorem compressed_strip_and_range_rj {c_T : ℝ} (hc0 : 0 < c_T) (hc1 : c_T < 2 / Real.log (4 / 3 : ℝ)) :
    (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
        ∀ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊,
          -(a * Real.sqrt c_T) ≤ compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n ∧
          compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n ≤ b * Real.sqrt c_T))
        Filter.atTop (nhds (bmStripCDF a b))) ∧
    (∀ {z : ℝ}, 0 ≤ z →
      Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
        ∀ r₁ ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, ∀ r₂ ≤ ⌊c_T * Real.log (X : ℝ)⌋₊,
          compLogProcess X ((r₁ : ℝ) / Real.log (X : ℝ)) n -
          compLogProcess X ((r₂ : ℝ) / Real.log (X : ℝ)) n ≤ z * Real.sqrt c_T))
        Filter.atTop (nhds (bmRangeCDF z))) := by
  set c : ℝ := c_T / 2
  have hc0' : 0 < c := by dsimp only [c]; positivity
  have hc1' : c < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c]; rw [div_lt_div_iff₀ (by norm_num) log_four_thirds_pos_rj]
    have := (lt_div_iff₀ log_four_thirds_pos_rj).mp hc1; linarith only [this]
  have hsqrt_eq : Real.sqrt 2 * Real.sqrt c = Real.sqrt c_T := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; dsimp only [c]; ring
  have hodd := tendsto_strip_and_range_of_hausdorff_oddIcc_rj
    (fun X r N => compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N)
    (fun X j N => Real.sqrt 2 * syrWalkVal_rj X j N)
    (fun X => ⌊c_T * Real.log (X : ℝ)⌋₊)
    (fun X => ⌊c * Real.log (X : ℝ)⌋₊)
    (Real.sqrt_pos.mpr hc0)
    (fun hδ hε => comp_hausdorff_oddIcc_rj hc0 hc1 hδ hε)
    (fun {a b} ha hb => by
      have h := syracuse_walk_asymmetric_strip_clt_rj hc0' hc1' ha hb
      refine h.congr fun X => probOddIcc_congr X fun N _ => forall₂_congr fun j _ => ?_
      rw [show -(a * Real.sqrt c_T) = Real.sqrt 2 * -(a * Real.sqrt c) by rw [← hsqrt_eq]; ring,
        show b * Real.sqrt c_T = Real.sqrt 2 * (b * Real.sqrt c) by rw [← hsqrt_eq]; ring]
      exact and_congr (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (by norm_num))).symm
        (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (by norm_num))).symm)
    (fun {z} hz => by
      have h := syracuse_walk_range_clt_rj hc0' hc1' hz
      refine h.congr fun X => probOddIcc_congr X fun N _ => forall₂_congr fun i _ => forall₂_congr fun j _ => ?_
      rw [← mul_sub, show z * Real.sqrt c_T = Real.sqrt 2 * (z * Real.sqrt c) by rw [← hsqrt_eq]; ring]
      exact (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (by norm_num))).symm)
  exact probIcc_strip_and_range_of_shell_hausdorff_rj
    (fun X r n => compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n)
    (fun X => ⌊c_T * Real.log (X : ℝ)⌋₊)
    (Real.sqrt_pos.mpr hc0)
    (fun v {_} hδ => comp_shell_det_hausdorff_rj hc0 v hδ)
    hodd.1 hodd.2

private theorem standard_strip_and_range_rj {c_C : ℝ} (hc0 : 0 < c_C) (hc1 : c_C < 3 / Real.log (4 / 3 : ℝ)) :
    (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
        ∀ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊,
          -(a * Real.sqrt c_C) ≤ collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n ∧
          collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n ≤ b * Real.sqrt c_C))
        Filter.atTop (nhds (bmStripCDF a b))) ∧
    (∀ {z : ℝ}, 0 ≤ z →
      Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
        ∀ r₁ ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, ∀ r₂ ≤ ⌊c_C * Real.log (X : ℝ)⌋₊,
          collatzLogProcess X ((r₁ : ℝ) / Real.log (X : ℝ)) n -
          collatzLogProcess X ((r₂ : ℝ) / Real.log (X : ℝ)) n ≤ z * Real.sqrt c_C))
        Filter.atTop (nhds (bmRangeCDF z))) := by
  set c : ℝ := c_C / 3
  have hc0' : 0 < c := by dsimp only [c]; positivity
  have hc1' : c < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c]; rw [div_lt_div_iff₀ (by norm_num) log_four_thirds_pos_rj]
    have := (lt_div_iff₀ log_four_thirds_pos_rj).mp hc1; linarith only [this]
  have hsqrt_eq : Real.sqrt 3 * Real.sqrt c = Real.sqrt c_C := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; dsimp only [c]; ring
  have hodd := tendsto_strip_and_range_of_hausdorff_oddIcc_rj
    (fun X r N => collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N)
    (fun X j N => Real.sqrt 3 * syrWalkVal_rj X j N)
    (fun X => ⌊c_C * Real.log (X : ℝ)⌋₊)
    (fun X => ⌊c * Real.log (X : ℝ)⌋₊)
    (Real.sqrt_pos.mpr hc0)
    (fun hδ hε => collatz_hausdorff_oddIcc_rj hc0 hc1 hδ hε)
    (fun {a b} ha hb => by
      have h := syracuse_walk_asymmetric_strip_clt_rj hc0' hc1' ha hb
      refine h.congr fun X => probOddIcc_congr X fun N _ => forall₂_congr fun j _ => ?_
      rw [show -(a * Real.sqrt c_C) = Real.sqrt 3 * -(a * Real.sqrt c) by rw [← hsqrt_eq]; ring,
        show b * Real.sqrt c_C = Real.sqrt 3 * (b * Real.sqrt c) by rw [← hsqrt_eq]; ring]
      exact and_congr (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (by norm_num))).symm
        (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (by norm_num))).symm)
    (fun {z} hz => by
      have h := syracuse_walk_range_clt_rj hc0' hc1' hz
      refine h.congr fun X => probOddIcc_congr X fun N _ => forall₂_congr fun i _ => forall₂_congr fun j _ => ?_
      rw [← mul_sub, show z * Real.sqrt c_C = Real.sqrt 3 * (z * Real.sqrt c) by rw [← hsqrt_eq]; ring]
      exact (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (by norm_num))).symm)
  exact probIcc_strip_and_range_of_shell_hausdorff_rj
    (fun X r n => collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n)
    (fun X => ⌊c_C * Real.log (X : ℝ)⌋₊)
    (Real.sqrt_pos.mpr hc0)
    (fun v {_} hδ => collatz_shell_det_hausdorff_rj hc0 v hδ)
    hodd.1 hodd.2

/-- **Theorem 4.3 (`compressed_asymmetric_strip_clt`) — Unconditional Compressed-Collatz Asymmetric Strip Law on ALL `[1, X]`**:
For every `0 < c_T < 2 / log(4/3)` and all `a ≥ 0, b ≥ 0`,
`lim_{X → ∞} probIcc X (∀ r ≤ ⌊c_T log X⌋, -a √c_T ≤ compLogProcess X (r / log X) n ≤ b √c_T) = bmStripCDF a b`. -/
theorem compressed_asymmetric_strip_clt {c_T : ℝ} (hc0 : 0 < c_T) (hc1 : c_T < 2 / Real.log (4 / 3 : ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ∀ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊,
          -(a * Real.sqrt c_T) ≤ compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n ∧
          compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n ≤ b * Real.sqrt c_T))
      Filter.atTop (nhds (bmStripCDF a b)) :=
  (compressed_strip_and_range_rj hc0 hc1).1 ha hb

/-- **Theorem 4.4 (`compressed_range_clt`) — Unconditional Compressed-Collatz Feller (1951) Oscillation Range Law on ALL `[1, X]`**:
For every `0 < c_T < 2 / log(4/3)` and every `z ≥ 0`,
`lim_{X → ∞} probIcc X (∀ r₁ r₂ ≤ ⌊c_T log X⌋, compLogProcess X (r₁ / log X) n - compLogProcess X (r₂ / log X) n ≤ z √c_T) = bmRangeCDF z`. -/
theorem compressed_range_clt {c_T : ℝ} (hc0 : 0 < c_T) (hc1 : c_T < 2 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ∀ r₁ ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, ∀ r₂ ≤ ⌊c_T * Real.log (X : ℝ)⌋₊,
          compLogProcess X ((r₁ : ℝ) / Real.log (X : ℝ)) n -
          compLogProcess X ((r₂ : ℝ) / Real.log (X : ℝ)) n ≤ z * Real.sqrt c_T))
      Filter.atTop (nhds (bmRangeCDF z)) :=
  (compressed_strip_and_range_rj hc0 hc1).2 hz

/-- **Theorem 4.5 (`standard_asymmetric_strip_clt`) — Unconditional Standard-Collatz Asymmetric Strip Law on ALL `[1, X]`**:
For every `0 < c_C < 3 / log(4/3)` and all `a ≥ 0, b ≥ 0`,
`lim_{X → ∞} probIcc X (∀ r ≤ ⌊c_C log X⌋, -a √c_C ≤ collatzLogProcess X (r / log X) n ≤ b √c_C) = bmStripCDF a b`. -/
theorem standard_asymmetric_strip_clt {c_C : ℝ} (hc0 : 0 < c_C) (hc1 : c_C < 3 / Real.log (4 / 3 : ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ∀ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊,
          -(a * Real.sqrt c_C) ≤ collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n ∧
          collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n ≤ b * Real.sqrt c_C))
      Filter.atTop (nhds (bmStripCDF a b)) :=
  (standard_strip_and_range_rj hc0 hc1).1 ha hb

/-- **Theorem 4.6 (`standard_range_clt`) — Unconditional Standard-Collatz Feller (1951) Oscillation Range Law on ALL `[1, X]`**:
For every `0 < c_C < 3 / log(4/3)` and every `z ≥ 0`,
`lim_{X → ∞} probIcc X (∀ r₁ r₂ ≤ ⌊c_C log X⌋, collatzLogProcess X (r₁ / log X) n - collatzLogProcess X (r₂ / log X) n ≤ z √c_C) = bmRangeCDF z`. -/
theorem standard_range_clt {c_C : ℝ} (hc0 : 0 < c_C) (hc1 : c_C < 3 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ∀ r₁ ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, ∀ r₂ ≤ ⌊c_C * Real.log (X : ℝ)⌋₊,
          collatzLogProcess X ((r₁ : ℝ) / Real.log (X : ℝ)) n -
          collatzLogProcess X ((r₂ : ℝ) / Real.log (X : ℝ)) n ≤ z * Real.sqrt c_C))
      Filter.atTop (nhds (bmRangeCDF z)) :=
  (standard_strip_and_range_rj hc0 hc1).2 hz

end UnconditionalCollatzStripAndRangeLaws

end

end
