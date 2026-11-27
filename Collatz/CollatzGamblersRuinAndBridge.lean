module

public import Collatz.CollatzDonskerReflection

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Unconditional Collatz Gambler's Ruin, Lévy Stable-`1/2` First-Passage, Rayleigh Bridge, & Kolmogorov–Smirnov Bridge Laws

Proves four classical unconditional Brownian functional limit theorems for the Collatz,
Compressed Collatz, and Syracuse maps directly on top of `Collatz.CollatzDonskerReflection`,
with zero measure-theoretic machinery, zero infinite-sum APIs, zero smoothing, and zero unproved hypotheses:

1. **§1. Unconditional Mesoscopic Collatz Gambler's Ruin Law (`a / (a + b)`)**:
   - Exact finite-sum Optional Stopping on `Fin m → Bool` (`ssrw_gamblers_ruin_exit_tail`,
     `ssrw_gamblers_ruin_bounds`: `|P(hits +B before -A) - A / (A + B)| ≤ (A + B)^2 / m`).
   - Exact Terras `2^m`-block transfer (`probIcc_compParityVec_sub_ssrwProb_le`) yielding
     `compressed_walk_gamblers_ruin_law` and `compressed_gamblers_ruin_law` on ALL `[1, X]`
     for every mesoscopic scale `h X → ∞` with `h X / √(log X) → 0`.
   - Exact finite coin-flip waiting-time bijection (`syrTupleLawTrunc m P (L + 1) = ssrwProb L ...`)
     + single-shot `2`-adic CRT (`tv_tuple_base_dyadicOddMod3`) yielding
     `syrTupleLaw_gamblers_ruin_bounds`, `syracuse_walk_gamblers_ruin_law`,
     `syracuse_gamblers_ruin_law`, and `syracuse_gamblers_ruin_exit_tendsto_one` on `oddIcc X`.

2. **§2. Unconditional Lévy Stable-`1/2` First-Passage-Time Law (`2 (1 - Φ(b / √t))`)**:
   - Upward (`≥ b`) and downward (`≤ -b`) first-passage laws across the full `4.82×`-past-Terras
     horizon for Syracuse (`0 < t < 1 / log(4/3)`), Compressed (`0 < t < 2 / log(4/3)`),
     and Standard Collatz (`0 < t < 3 / log(4/3)`):
     `syracuse_first_passage_levy_law`, `syracuse_first_passage_down_levy_law`,
     `compressed_first_passage_levy_law`, `compressed_first_passage_down_levy_law`,
     `standard_first_passage_levy_law`, `standard_first_passage_down_levy_law`.

3. **§3. Unconditional One-Sided Collatz Brownian Bridge Rayleigh/Smirnov Law (`1 - exp(-2 z^2)`)**:
   - Exact finite-`ε` conditioned bridge survival limit (`syracuse_bridge_one_sided_eps_limit`),
     exact derivative ratio limit (`tendsto_bridge_rayleigh_ratio`), and unconditional
     Rayleigh bridge law (`syracuse_bridge_rayleigh_law`).

4. **§4. Unconditional Two-Sided Kolmogorov–Smirnov Collatz Brownian Bridge Law (`ksBridgeCDF z`)**:
   - Zero-infinite-series alternating `ksBridgeCDF z = 1 - 2 ∑_{k ≥ 1} (-1)^{k-1} exp(-2 k^2 z^2)`
     (`ksBridgeCDF_sandwich`, `ksBridgeCDF_nonneg`, `ksBridgeCDF_le_one`, `ksBridgeCDF_mono`).
   - Exact discrete two-sided bridge reflection (`ssrw_two_sided_bridge_reflection`), exact
     `IsCoordInterval K` verification (`isCoordInterval_two_sided_bridge`), zero-smoothing
     Lindeberg transfer (`syracuse_bridge_two_sided_eps_limit`), and `ε → 0^+` limit
     (`tendsto_bridge_ks_ratio`, `syracuse_bridge_kolmogorov_smirnov_law`).
-/

@[expose] public section

noncomputable section

/-! ## §1. Unconditional Mesoscopic Collatz Gambler's Ruin Law (`a / (a + b)`) -/

section GamblersRuinLaws

open scoped Classical

/-- Discrete SSRW exits the open strip `(-A, B)` within `m` steps. -/
def ssrwExits (m : ℕ) (A B : ℤ) (w : Fin m → Bool) : Prop :=
  ∃ k ≤ m, ssrwPos k w ≤ -A ∨ B ≤ ssrwPos k w

/-- Discrete SSRW hits `+B` before hitting `-A` within `m` steps. -/
def ssrwHitsTopBeforeBot (m : ℕ) (A B : ℤ) (w : Fin m → Bool) : Prop :=
  ∃ k ≤ m, B ≤ ssrwPos k w ∧ ∀ j < k, -A < ssrwPos j w

/-- Discrete SSRW hits `-A` before hitting `+B` within `m` steps. -/
def ssrwHitsBotBeforeTop (m : ℕ) (A B : ℤ) (w : Fin m → Bool) : Prop :=
  ∃ k ≤ m, ssrwPos k w ≤ -A ∧ ∀ j < k, ssrwPos j w < B

/-- Bounded exit stopping time `τ ∧ m` from `(-A, B)` for `w : Fin m → Bool`. -/
private noncomputable def ssrwExitTime_gb (m : ℕ) (A B : ℤ) (w : Fin m → Bool) : ℕ :=
  if h : ∃ k ≤ m, ssrwPos k w ≤ -A ∨ B ≤ ssrwPos k w then Nat.find h else m

private theorem ssrwExitTime_le_gb (m : ℕ) (A B : ℤ) (w : Fin m → Bool) :
    ssrwExitTime_gb m A B w ≤ m := by
  unfold ssrwExitTime_gb; split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

private theorem ssrwExitTime_lt_iff_gb (m : ℕ) (A B : ℤ) (w : Fin m → Bool) (t : ℕ) (ht : t < m) :
    t < ssrwExitTime_gb m A B w ↔ ∀ j ≤ t, -A < ssrwPos j w ∧ ssrwPos j w < B := by
  unfold ssrwExitTime_gb; split_ifs with h
  · constructor
    · intro hlt j hj
      have hnot := Nat.find_min h (lt_of_le_of_lt hj hlt)
      push Not at hnot
      have hj_le : j ≤ m := by omega
      exact hnot hj_le
    · intro hall
      by_contra hle; push Not at hle
      have hspec := (Nat.find_spec h).2
      have hbd := hall (Nat.find h) hle
      omega
  · constructor
    · intro _ j hj
      push Not at h
      exact h j (by omega)
    · intro _; exact ht

private theorem ssrwPos_update_of_le_gb {m : ℕ} (w : Fin m → Bool) (t : Fin m) (b : Bool)
    {j : ℕ} (hj : j ≤ t.val) :
    ssrwPos j (Function.update w t b) = ssrwPos j w := by
  unfold ssrwPos
  apply Finset.sum_congr rfl; intro i hi
  have hilt : i.val < j := (Finset.mem_filter.mp hi).2
  have hne : i ≠ t := fun heq => by subst heq; omega
  rw [Function.update_of_ne hne]

private theorem ssrwExp_martingale_step_zero_gb {m : ℕ} {t : ℕ} (ht : t < m)
    (g : (Fin m → Bool) → ℝ)
    (hg : ∀ w b, g (Function.update w ⟨t, ht⟩ b) = g w) :
    ssrwExp m (fun w => g w * (ssrwStep (w ⟨t, ht⟩) : ℝ)) = 0 := by
  let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun w => Function.update w ⟨t, ht⟩ (!(w ⟨t, ht⟩))
      invFun := fun w => Function.update w ⟨t, ht⟩ (!(w ⟨t, ht⟩))
      left_inv := fun w => by
        funext i; by_cases hi : i = ⟨t, ht⟩
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      right_inv := fun w => by
        funext i; by_cases hi : i = ⟨t, ht⟩
        · subst hi; simp
        · simp [Function.update_of_ne hi] }
  have hneg : ssrwExp m (fun w => g w * (ssrwStep (w ⟨t, ht⟩) : ℝ)) =
      -ssrwExp m (fun w => g w * (ssrwStep (w ⟨t, ht⟩) : ℝ)) := by
    unfold ssrwExp
    rw [← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    refine Fintype.sum_equiv e _ _ fun w => ?_
    change g w * (ssrwStep (w ⟨t, ht⟩) : ℝ) =
      -(g (Function.update w ⟨t, ht⟩ (!(w ⟨t, ht⟩))) *
        (ssrwStep ((Function.update w ⟨t, ht⟩ (!(w ⟨t, ht⟩))) ⟨t, ht⟩) : ℝ))
    rw [hg w (!(w ⟨t, ht⟩)), Function.update_self]
    cases hwt : w ⟨t, ht⟩ <;> simp [ssrwStep]
  linarith only [hneg]

private theorem ssrwExp_add_gb (m : ℕ) (f g : (Fin m → Bool) → ℝ) :
    ssrwExp m (fun w => f w + g w) = ssrwExp m f + ssrwExp m g := by
  unfold ssrwExp; rw [Finset.sum_add_distrib, add_div]

private theorem ssrwExp_sub_gb (m : ℕ) (f g : (Fin m → Bool) → ℝ) :
    ssrwExp m (fun w => f w - g w) = ssrwExp m f - ssrwExp m g := by
  unfold ssrwExp; rw [Finset.sum_sub_distrib, sub_div]

private theorem ssrwExp_const_mul_gb (m : ℕ) (c : ℝ) (f : (Fin m → Bool) → ℝ) :
    ssrwExp m (fun w => c * f w) = c * ssrwExp m f := by
  unfold ssrwExp; rw [← Finset.mul_sum, mul_div_assoc]

private theorem ssrwExp_mono_gb (m : ℕ) {f g : (Fin m → Bool) → ℝ} (h : ∀ w, f w ≤ g w) :
    ssrwExp m f ≤ ssrwExp m g := by
  unfold ssrwExp
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => h w) (by positivity)

private theorem ssrwExp_stopped_pos_zero_gb (m : ℕ) (A B : ℤ) :
    ∀ t ≤ m, ssrwExp m (fun w => (ssrwPos (min (ssrwExitTime_gb m A B w) t) w : ℝ)) = 0 := by
  intro t; induction t with
  | zero =>
      intro _; unfold ssrwExp; simp [ssrwPos_zero]
  | succ t ih =>
      intro htm
      have ht : t < m := by omega
      have hdecomp : (fun w : Fin m → Bool => (ssrwPos (min (ssrwExitTime_gb m A B w) (t + 1)) w : ℝ)) =
          fun w => (ssrwPos (min (ssrwExitTime_gb m A B w) t) w : ℝ) +
            (if t < ssrwExitTime_gb m A B w then (1 : ℝ) else 0) * (ssrwStep (w ⟨t, ht⟩) : ℝ) := by
        funext w
        by_cases hlt : t < ssrwExitTime_gb m A B w
        · simp only [hlt, ↓reduceIte, one_mul,
            Nat.min_eq_right (show t + 1 ≤ ssrwExitTime_gb m A B w by omega),
            Nat.min_eq_right (le_of_lt hlt)]
          rw [ssrwPos_succ ht w]; push_cast; ring
        · simp only [hlt, ↓reduceIte, zero_mul, add_zero,
            Nat.min_eq_left (show ssrwExitTime_gb m A B w ≤ t + 1 by omega),
            Nat.min_eq_left (not_lt.mp hlt)]
      rw [hdecomp, ssrwExp_add_gb, ih (by omega), zero_add]
      apply ssrwExp_martingale_step_zero_gb ht
      intro w b
      have hiff : t < ssrwExitTime_gb m A B (Function.update w ⟨t, ht⟩ b) ↔
          t < ssrwExitTime_gb m A B w := by
        rw [ssrwExitTime_lt_iff_gb m A B _ t ht, ssrwExitTime_lt_iff_gb m A B _ t ht]
        refine forall₂_congr fun j hj => ?_
        rw [ssrwPos_update_of_le_gb w ⟨t, ht⟩ b hj]
      by_cases hp : t < ssrwExitTime_gb m A B w
      · have hp' : t < ssrwExitTime_gb m A B (Function.update w ⟨t, ht⟩ b) := hiff.mpr hp
        simp only [hp, hp', ↓reduceIte]
      · have hp' : ¬ t < ssrwExitTime_gb m A B (Function.update w ⟨t, ht⟩ b) := fun h => hp (hiff.mp h)
        simp only [hp, hp', ↓reduceIte]

private theorem ssrwExp_stopped_sq_eq_time_gb (m : ℕ) (A B : ℤ) :
    ∀ t ≤ m, ssrwExp m (fun w =>
      (ssrwPos (min (ssrwExitTime_gb m A B w) t) w : ℝ) ^ 2 -
        ((min (ssrwExitTime_gb m A B w) t : ℕ) : ℝ)) = 0 := by
  intro t; induction t with
  | zero =>
      intro _; unfold ssrwExp; simp [ssrwPos_zero]
  | succ t ih =>
      intro htm
      have ht : t < m := by omega
      have hdecomp : (fun w : Fin m → Bool =>
            (ssrwPos (min (ssrwExitTime_gb m A B w) (t + 1)) w : ℝ) ^ 2 -
              ((min (ssrwExitTime_gb m A B w) (t + 1) : ℕ) : ℝ)) =
          fun w => ((ssrwPos (min (ssrwExitTime_gb m A B w) t) w : ℝ) ^ 2 -
              ((min (ssrwExitTime_gb m A B w) t : ℕ) : ℝ)) +
            (if t < ssrwExitTime_gb m A B w then 2 * (ssrwPos t w : ℝ) else 0) * (ssrwStep (w ⟨t, ht⟩) : ℝ) := by
        funext w
        by_cases hlt : t < ssrwExitTime_gb m A B w
        · simp only [hlt, ↓reduceIte,
            Nat.min_eq_right (show t + 1 ≤ ssrwExitTime_gb m A B w by omega),
            Nat.min_eq_right (le_of_lt hlt)]
          rw [ssrwPos_succ ht w]
          have hsq : ((ssrwStep (w ⟨t, ht⟩) : ℝ)) ^ 2 = 1 := by
            cases w ⟨t, ht⟩ <;> simp [ssrwStep]
          push_cast; nlinarith only [hsq]
        · simp only [hlt, ↓reduceIte, zero_mul, add_zero,
            Nat.min_eq_left (show ssrwExitTime_gb m A B w ≤ t + 1 by omega),
            Nat.min_eq_left (not_lt.mp hlt)]
      rw [hdecomp, ssrwExp_add_gb, ih (by omega), zero_add]
      apply ssrwExp_martingale_step_zero_gb ht
      intro w b
      have hiff : t < ssrwExitTime_gb m A B (Function.update w ⟨t, ht⟩ b) ↔
          t < ssrwExitTime_gb m A B w := by
        rw [ssrwExitTime_lt_iff_gb m A B _ t ht, ssrwExitTime_lt_iff_gb m A B _ t ht]
        refine forall₂_congr fun j hj => ?_
        rw [ssrwPos_update_of_le_gb w ⟨t, ht⟩ b hj]
      have hpos_eq : ssrwPos t (Function.update w ⟨t, ht⟩ b) = ssrwPos t w :=
        ssrwPos_update_of_le_gb w ⟨t, ht⟩ b le_rfl
      by_cases hp : t < ssrwExitTime_gb m A B w
      · have hp' : t < ssrwExitTime_gb m A B (Function.update w ⟨t, ht⟩ b) := hiff.mpr hp
        simp only [hp, hp', ↓reduceIte, hpos_eq]
      · have hp' : ¬ t < ssrwExitTime_gb m A B (Function.update w ⟨t, ht⟩ b) := fun h => hp (hiff.mp h)
        simp only [hp, hp', ↓reduceIte]

private theorem ssrwExitTime_pos_bounds_gb {m : ℕ} {A B : ℤ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (w : Fin m → Bool) :
    -A ≤ ssrwPos (ssrwExitTime_gb m A B w) w ∧ ssrwPos (ssrwExitTime_gb m A B w) w ≤ B ∧
    (ssrwHitsTopBeforeBot m A B w → ssrwPos (ssrwExitTime_gb m A B w) w = B) ∧
    (ssrwHitsBotBeforeTop m A B w → ssrwPos (ssrwExitTime_gb m A B w) w = -A) ∧
    (¬ ssrwExits m A B w → ssrwExitTime_gb m A B w = m ∧
      -A < ssrwPos (ssrwExitTime_gb m A B w) w ∧ ssrwPos (ssrwExitTime_gb m A B w) w < B) := by
  have hstep1 : ∀ {k : ℕ}, k < m → |ssrwPos (k + 1) w - ssrwPos k w| = 1 := by
    intro k hk; rw [ssrwPos_succ hk w, add_sub_cancel_left]
    cases w ⟨k, hk⟩ <;> simp [ssrwStep]
  by_cases hex : ssrwExits m A B w
  · have hex' : ∃ k ≤ m, ssrwPos k w ≤ -A ∨ B ≤ ssrwPos k w := hex
    have hτ_eq : ssrwExitTime_gb m A B w = Nat.find hex' := by
      unfold ssrwExitTime_gb; simp only [hex', ↓reduceDIte]
    set τ : ℕ := Nat.find hex'
    have hτ_le : τ ≤ m := (Nat.find_spec hex').1
    have hτ_out : ssrwPos τ w ≤ -A ∨ B ≤ ssrwPos τ w := (Nat.find_spec hex').2
    have hτ_pos : 1 ≤ τ := by
      by_contra h0; have hτ0 : τ = 0 := by omega
      rw [hτ0, ssrwPos_zero] at hτ_out; omega
    have hprev_in : -A < ssrwPos (τ - 1) w ∧ ssrwPos (τ - 1) w < B := by
      have hnot := Nat.find_min hex' (show τ - 1 < τ by omega)
      push Not at hnot; exact hnot (by omega)
    have hdiff := hstep1 (show τ - 1 < m by omega)
    rw [Nat.sub_add_cancel hτ_pos] at hdiff
    have hval : ssrwPos τ w = -A ∨ ssrwPos τ w = B := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdiff with h1 | h1 <;>
        rcases hτ_out with ho | ho <;> omega
    have hbefore : ∀ j < τ, -A < ssrwPos j w ∧ ssrwPos j w < B := by
      intro j hj; have hnot := Nat.find_min hex' hj; push Not at hnot; exact hnot (by omega)
    rw [hτ_eq]
    refine ⟨by rcases hval with h | h <;> omega, by rcases hval with h | h <;> omega,
      fun htop => ?_, fun hbot => ?_, fun hnex => absurd hex hnex⟩
    · rcases htop with ⟨k, hkm, hkB, hkA⟩
      have hτk : τ ≤ k := Nat.find_min' hex' ⟨hkm, Or.inr hkB⟩
      rcases hval with hnegA | hposB
      · rcases eq_or_lt_of_le hτk with rfl | hlt
        · omega
        · have := hkA τ hlt; omega
      · exact hposB
    · rcases hbot with ⟨k, hkm, hkA, hkB⟩
      have hτk : τ ≤ k := Nat.find_min' hex' ⟨hkm, Or.inl hkA⟩
      rcases hval with hnegA | hposB
      · exact hnegA
      · rcases eq_or_lt_of_le hτk with rfl | hlt
        · omega
        · have := hkB τ hlt; omega
  · have hex' : ¬ ∃ k ≤ m, ssrwPos k w ≤ -A ∨ B ≤ ssrwPos k w := hex
    have hτ_eq : ssrwExitTime_gb m A B w = m := by
      unfold ssrwExitTime_gb; simp only [hex', ↓reduceDIte]
    have hall : ∀ j ≤ m, -A < ssrwPos j w ∧ ssrwPos j w < B := by
      intro j hj; push Not at hex'; exact hex' j hj
    rw [hτ_eq]
    have hm_in := hall m le_rfl
    refine ⟨by omega, by omega,
      fun ⟨k, hkm, hkB, _⟩ => absurd ⟨k, hkm, Or.inr hkB⟩ hex,
      fun ⟨k, hkm, hkA, _⟩ => absurd ⟨k, hkm, Or.inl hkA⟩ hex,
      fun _ => ⟨rfl, hm_in.1, hm_in.2⟩⟩

/-- **Theorem 1.1 (`ssrw_gamblers_ruin_exit_tail`) — Exact Finite-Sum Exit Tail Bound**:
For every `m ≥ 1` and integers `A ≥ 1, B ≥ 1`,
`ssrwProb m (¬ ssrwExits m A B) ≤ (A + B)^2 / m`. -/
theorem ssrw_gamblers_ruin_exit_tail {m : ℕ} (hm : 1 ≤ m) {A B : ℤ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ssrwProb m (fun w => ¬ ssrwExits m A B w) ≤ ((A + B : ℝ) ^ 2) / (m : ℝ) := by
  have hmart := ssrwExp_stopped_sq_eq_time_gb m A B m le_rfl
  simp only [Nat.min_eq_left (ssrwExitTime_le_gb m A B _)] at hmart
  have heq : ssrwExp m (fun w => (ssrwExitTime_gb m A B w : ℝ)) =
      ssrwExp m (fun w => (ssrwPos (ssrwExitTime_gb m A B w) w : ℝ) ^ 2) := by
    rw [ssrwExp_sub_gb] at hmart; linarith only [hmart]
  have hsq_le : ssrwExp m (fun w => (ssrwPos (ssrwExitTime_gb m A B w) w : ℝ) ^ 2) ≤ (A + B : ℝ) ^ 2 := by
    have hconst : ssrwExp m (fun _ => (A + B : ℝ) ^ 2) = (A + B : ℝ) ^ 2 := by
      unfold ssrwExp
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
    rw [← hconst]; apply ssrwExp_mono_gb; intro w
    have hbd := ssrwExitTime_pos_bounds_gb hA hB w
    have hlo : -((A : ℝ) + (B : ℝ)) ≤ (ssrwPos (ssrwExitTime_gb m A B w) w : ℝ) := by
      have h1 : (-A : ℝ) ≤ (ssrwPos (ssrwExitTime_gb m A B w) w : ℝ) := by exact_mod_cast hbd.1
      have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show (0 : ℤ) < B by omega)
      linarith only [h1, hB_pos]
    have hhi : (ssrwPos (ssrwExitTime_gb m A B w) w : ℝ) ≤ (A : ℝ) + (B : ℝ) := by
      have h1 : (ssrwPos (ssrwExitTime_gb m A B w) w : ℝ) ≤ (B : ℝ) := by exact_mod_cast hbd.2.1
      have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show (0 : ℤ) < A by omega)
      linarith only [h1, hA_pos]
    nlinarith only [hlo, hhi]
  have hmarkov : (m : ℝ) * ssrwProb m (fun w => ¬ ssrwExits m A B w) ≤
      ssrwExp m (fun w => (ssrwExitTime_gb m A B w : ℝ)) := by
    rw [← ssrwExp_indicator, ← ssrwExp_const_mul_gb]
    apply ssrwExp_mono_gb; intro w
    by_cases hex : ssrwExits m A B w
    · simp only [hex, not_true_eq_false, ↓reduceIte, mul_zero]; exact Nat.cast_nonneg _
    · simp only [hex, not_false_eq_true, ↓reduceIte, mul_one]
      rw [(ssrwExitTime_pos_bounds_gb hA hB w).2.2.2.2 hex |>.1]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [le_div_iff₀ hm_pos, mul_comm]
  linarith only [hmarkov, heq, hsq_le]

/-- **Theorem 1.2 (`ssrw_gamblers_ruin_bounds`) — Exact Quantitative Discrete Gambler's Ruin**:
For every `m ≥ 1` and integers `A ≥ 1, B ≥ 1`,
`|ssrwProb m (ssrwHitsTopBeforeBot m A B) - A / (A + B)| ≤ (A + B)^2 / m`. -/
theorem ssrw_gamblers_ruin_bounds {m : ℕ} (hm : 1 ≤ m) {A B : ℤ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    |ssrwProb m (ssrwHitsTopBeforeBot m A B) - (A : ℝ) / ((A : ℝ) + (B : ℝ))| ≤
      ((A + B : ℝ) ^ 2) / (m : ℝ) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show (0 : ℤ) < A by omega)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show (0 : ℤ) < B by omega)
  have hAB_pos : (0 : ℝ) < (A : ℝ) + (B : ℝ) := by linarith only [hA_pos, hB_pos]
  have hmart := ssrwExp_stopped_pos_zero_gb m A B m le_rfl
  simp only [Nat.min_eq_left (ssrwExitTime_le_gb m A B _)] at hmart
  -- Pointwise decomposition of `W_τ + A`!
  have hpoint : ∀ w : Fin m → Bool,
      ((A : ℝ) + (B : ℝ)) * (if ssrwHitsTopBeforeBot m A B w then (1 : ℝ) else 0) +
        (if ¬ ssrwExits m A B w then (ssrwPos (ssrwExitTime_gb m A B w) w : ℝ) + (A : ℝ) else 0) =
      (ssrwPos (ssrwExitTime_gb m A B w) w : ℝ) + (A : ℝ) := by
    intro w
    have hbd := ssrwExitTime_pos_bounds_gb hA hB w
    by_cases hex : ssrwExits m A B w
    · have hnotex : ¬ (¬ ssrwExits m A B w) := not_not.mpr hex
      simp only [hnotex, ↓reduceIte, add_zero]
      by_cases htop : ssrwHitsTopBeforeBot m A B w
      · simp only [htop, ↓reduceIte, mul_one, hbd.2.2.1 htop]; ring
      · have hbot : ssrwHitsBotBeforeTop m A B w := by
          have hex' : ∃ k ≤ m, ssrwPos k w ≤ -A ∨ B ≤ ssrwPos k w := hex
          set τ := Nat.find hex'
          have hτ_le : τ ≤ m := (Nat.find_spec hex').1
          have hτ_out : ssrwPos τ w ≤ -A ∨ B ≤ ssrwPos τ w := (Nat.find_spec hex').2
          have hbefore : ∀ j < τ, -A < ssrwPos j w ∧ ssrwPos j w < B := by
            intro j hj; have hnot := Nat.find_min hex' hj; push Not at hnot; exact hnot (by omega)
          rcases hτ_out with hleA | hgeB
          · exact ⟨τ, hτ_le, hleA, fun j hj => (hbefore j hj).2⟩
          · exact absurd ⟨τ, hτ_le, hgeB, fun j hj => (hbefore j hj).1⟩ htop
        simp only [htop, ↓reduceIte, mul_zero, hbd.2.2.2.1 hbot, Int.cast_neg]; ring
    · have hnot_top : ¬ ssrwHitsTopBeforeBot m A B w := fun ⟨k, hkm, hkB, _⟩ => hex ⟨k, hkm, Or.inr hkB⟩
      simp only [hex, hnot_top, not_false_eq_true, ↓reduceIte, mul_zero, zero_add]
  have hexp_eq : ((A : ℝ) + (B : ℝ)) * ssrwProb m (ssrwHitsTopBeforeBot m A B) +
      ssrwExp m (fun w => if ¬ ssrwExits m A B w then (ssrwPos (ssrwExitTime_gb m A B w) w : ℝ) + (A : ℝ) else 0) =
      (A : ℝ) := by
    have h1 : ssrwExp m (fun w => ((A : ℝ) + (B : ℝ)) * (if ssrwHitsTopBeforeBot m A B w then (1 : ℝ) else 0) +
        (if ¬ ssrwExits m A B w then (ssrwPos (ssrwExitTime_gb m A B w) w : ℝ) + (A : ℝ) else 0)) =
      ssrwExp m (fun w => (ssrwPos (ssrwExitTime_gb m A B w) w : ℝ) + (A : ℝ)) := by
      congr 1; funext w; exact hpoint w
    rw [ssrwExp_add_gb, ssrwExp_const_mul_gb, ssrwExp_indicator, ssrwExp_add_gb, hmart, zero_add] at h1
    have hconstA : ssrwExp m (fun _ => (A : ℝ)) = (A : ℝ) := by
      unfold ssrwExp
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
    rwa [hconstA] at h1
  have hrem_nn : 0 ≤ ssrwExp m (fun w => if ¬ ssrwExits m A B w then (ssrwPos (ssrwExitTime_gb m A B w) w : ℝ) + (A : ℝ) else 0) := by
    have h0 : ssrwExp m (fun _ => (0 : ℝ)) = 0 := by unfold ssrwExp; simp
    calc (0 : ℝ) = ssrwExp m (fun _ => (0 : ℝ)) := h0.symm
      _ ≤ _ := ssrwExp_mono_gb m fun w => by
          by_cases hex : ssrwExits m A B w
          · simp only [hex, not_true_eq_false, ↓reduceIte, le_rfl]
          · simp only [hex, not_false_eq_true, ↓reduceIte]
            have := (ssrwExitTime_pos_bounds_gb hA hB w).1
            have hR : -(A : ℝ) ≤ (ssrwPos (ssrwExitTime_gb m A B w) w : ℝ) := by exact_mod_cast this
            linarith only [hR]
  have hrem_le : ssrwExp m (fun w => if ¬ ssrwExits m A B w then (ssrwPos (ssrwExitTime_gb m A B w) w : ℝ) + (A : ℝ) else 0) ≤
      ((A : ℝ) + (B : ℝ)) * ssrwProb m (fun w => ¬ ssrwExits m A B w) := by
    rw [← ssrwExp_indicator, ← ssrwExp_const_mul_gb]
    apply ssrwExp_mono_gb; intro w
    by_cases hex : ssrwExits m A B w
    · simp only [hex, not_true_eq_false, ↓reduceIte, mul_zero, le_rfl]
    · simp only [hex, not_false_eq_true, ↓reduceIte, mul_one]
      have := (ssrwExitTime_pos_bounds_gb hA hB w).2.1
      have hR : (ssrwPos (ssrwExitTime_gb m A B w) w : ℝ) ≤ (B : ℝ) := by exact_mod_cast this
      linarith only [hR]
  have hdiff_abs : |ssrwProb m (ssrwHitsTopBeforeBot m A B) - (A : ℝ) / ((A : ℝ) + (B : ℝ))| ≤
      ssrwProb m (fun w => ¬ ssrwExits m A B w) := by
    have hmul : |ssrwProb m (ssrwHitsTopBeforeBot m A B) - (A : ℝ) / ((A : ℝ) + (B : ℝ))| =
        |((A : ℝ) + (B : ℝ)) * ssrwProb m (ssrwHitsTopBeforeBot m A B) - (A : ℝ)| / ((A : ℝ) + (B : ℝ)) := by
      have heq : ssrwProb m (ssrwHitsTopBeforeBot m A B) - (A : ℝ) / ((A : ℝ) + (B : ℝ)) =
          (((A : ℝ) + (B : ℝ)) * ssrwProb m (ssrwHitsTopBeforeBot m A B) - (A : ℝ)) / ((A : ℝ) + (B : ℝ)) := by
        field_simp [ne_of_gt hAB_pos]
      rw [heq, abs_div, abs_of_pos hAB_pos]
    rw [hmul, div_le_iff₀ hAB_pos]
    exact abs_le.mpr ⟨by linarith only [hexp_eq, hrem_le, mul_comm (ssrwProb m (fun w => ¬ ssrwExits m A B w)) ((A : ℝ) + (B : ℝ))],
      by linarith only [hexp_eq, hrem_nn, ssrwProb_nonneg m (fun w => ¬ ssrwExits m A B w),
        mul_nonneg (le_of_lt hAB_pos) (ssrwProb_nonneg m (fun w => ¬ ssrwExits m A B w))]⟩
  exact le_trans hdiff_abs (ssrw_gamblers_ruin_exit_tail hm hA hB)

/-! #### Part 1A: Compressed Collatz Mesoscopic Gambler's Ruin on ALL `[1, X]` -/

/-- Exact Terras `2^m`-block uniformity bound for ANY predicate `E : (Fin m → Bool) → Prop` on `[1, X]`. -/
theorem probIcc_compParityVec_sub_ssrwProb_le (X m : ℕ) (hX : 1 ≤ X) (E : (Fin m → Bool) → Prop) :
    |probIcc X (fun n => E (compParityVec m n)) - ssrwProb m E| ≤ (2 : ℝ) ^ m / (X : ℝ) := by
  set M : ℕ := 2 ^ m
  have hM_pos : 0 < M := Nat.two_pow_pos m
  have hM_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  set q : ℕ := X / M
  set r : ℕ := X % M
  have hqr : q * M + r = X := by have := Nat.div_add_mod X M; dsimp only [q, r]; linarith
  have hr_lt : r < M := Nat.mod_lt X hM_pos
  -- Count on `Fin M` equals count on `Fin m → Bool` via `compParityVec_bijective m`!
  set cE : ℕ := ((Finset.univ : Finset (Fin m → Bool)).filter E).card
  have hblock_card : ∀ t : ℕ,
      ((Finset.Icc (t * M + 1) ((t + 1) * M)).filter (fun n => E (compParityVec m n))).card = cE := by
    intro t
    have hbij := compParityVec_bijective m
    refine Finset.card_bij (fun n _ => compParityVec m n) ?_ ?_ ?_
    · intro n hn; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hn).2⟩
    · intro n₁ h1 n₂ h2 heq
      have h1I := Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1
      have h2I := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1
      let f₁ : Fin M := ⟨n₁ % M, Nat.mod_lt n₁ hM_pos⟩
      let f₂ : Fin M := ⟨n₂ % M, Nat.mod_lt n₂ hM_pos⟩
      have hfeq : f₁ = f₂ := hbij.1 (by dsimp only [f₁, f₂]; rw [compParityVec_mod, compParityVec_mod]; exact heq)
      have hmod : n₁ % M = n₂ % M := congrArg Fin.val hfeq
      have h1d := Nat.div_add_mod n₁ M
      have h2d := Nat.div_add_mod n₂ M
      have hmul : (t + 1) * M = t * M + M := by ring
      have hq1 : n₁ / M = t ∨ (n₁ = (t + 1) * M ∧ n₁ % M = 0) := by
        by_cases htop : n₁ = (t + 1) * M
        · right; exact ⟨htop, by rw [htop]; exact Nat.mul_mod_left (t + 1) M⟩
        · left; have : t * M ≤ n₁ ∧ n₁ < (t + 1) * M := by omega
          have hlo : t ≤ n₁ / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by omega)
          have hhi : n₁ / M < t + 1 := (Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega)
          omega
      have hq2 : n₂ / M = t ∨ (n₂ = (t + 1) * M ∧ n₂ % M = 0) := by
        by_cases htop : n₂ = (t + 1) * M
        · right; exact ⟨htop, by rw [htop]; exact Nat.mul_mod_left (t + 1) M⟩
        · left; have : t * M ≤ n₂ ∧ n₂ < (t + 1) * M := by omega
          have hlo : t ≤ n₂ / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by omega)
          have hhi : n₂ / M < t + 1 := (Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega)
          omega
      rcases hq1 with h1q | ⟨rfl, h1m⟩ <;> rcases hq2 with h2q | ⟨rfl, h2m⟩
      · rw [← h1d, ← h2d, h1q, h2q, hmod]
      · have h0 : n₁ % M = 0 := by omega
        have : n₁ = t * M := by rw [← h1d, h1q, h0]; ring
        omega
      · have h0 : n₂ % M = 0 := by omega
        have : n₂ = t * M := by rw [← h2d, h2q, h0]; ring
        omega
      · rfl
    · intro w hw
      have hEw : E w := (Finset.mem_filter.mp hw).2
      rcases hbij.2 w with ⟨x, hx⟩
      dsimp only at hx
      by_cases hx0 : x.val = 0
      · refine ⟨(t + 1) * M, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, le_rfl⟩, ?_⟩, ?_⟩
        · rw [← compParityVec_mod, Nat.mul_mod_left, ← hx0, hx]; exact hEw
        · rw [← compParityVec_mod, Nat.mul_mod_left, ← hx0, hx]
      · refine ⟨t * M + x.val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by have := x.isLt; have := Nat.add_one_mul t M; omega⟩, ?_⟩, ?_⟩
        · rw [← compParityVec_mod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt x.isLt, hx]; exact hEw
        · rw [← compParityVec_mod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt x.isLt, hx]
  -- Partition `Finset.Icc 1 X` into `q` full blocks + tail `Finset.Icc (q * M + 1) X`!
  have hpart_full : Finset.Icc 1 (q * M) = (Finset.range q).biUnion (fun t => Finset.Icc (t * M + 1) ((t + 1) * M)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro ⟨hn1, hnq⟩
      refine ⟨(n - 1) / M, ?_, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega)
      · have := Nat.div_mul_le_self (n - 1) M; omega
      · have := Nat.lt_mul_div_succ (n - 1) hM_pos
        have hmul : ((n - 1) / M + 1) * M = M * ((n - 1) / M + 1) := Nat.mul_comm _ _
        omega
    · rintro ⟨t, htq, h1, h2⟩
      exact ⟨by omega, le_trans h2 (Nat.mul_le_mul_right M (by omega))⟩
  have hpair : Set.PairwiseDisjoint (↑(Finset.range q) : Set ℕ) (fun t => Finset.Icc (t * M + 1) ((t + 1) * M)) := by
    intro t₁ _ t₂ _ hne; show Disjoint _ _
    rw [Finset.disjoint_left]; intro n h1 h2
    have a1 := Finset.mem_Icc.mp h1; have a2 := Finset.mem_Icc.mp h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (t₁ + 1) * M ≤ t₂ * M := Nat.mul_le_mul_right M (by omega); omega
    · have : (t₂ + 1) * M ≤ t₁ * M := Nat.mul_le_mul_right M (by omega); omega
  have hcard_full : ((Finset.Icc 1 (q * M)).filter (fun n => E (compParityVec m n))).card = q * cE := by
    rw [hpart_full, Finset.filter_biUnion, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun t _ => hblock_card t, Finset.sum_const, Finset.card_range, smul_eq_mul]
    · intro t₁ h1 t₂ h2 hne; exact Finset.disjoint_filter_filter (hpair h1 h2 hne)
  have hpart_X : Finset.Icc 1 X = Finset.Icc 1 (q * M) ∪ Finset.Icc (q * M + 1) X := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_X : Disjoint (Finset.Icc 1 (q * M)) (Finset.Icc (q * M + 1) X) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
  have hcard_X : ((Finset.Icc 1 X).filter (fun n => E (compParityVec m n))).card =
      q * cE + ((Finset.Icc (q * M + 1) X).filter (fun n => E (compParityVec m n))).card := by
    rw [hpart_X, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_X), hcard_full]
  have htail_le : ((Finset.Icc (q * M + 1) X).filter (fun n => E (compParityVec m n))).card ≤ r := by
    calc _ ≤ (Finset.Icc (q * M + 1) X).card := Finset.card_filter_le _ _
      _ = r := by rw [Nat.card_Icc]; omega
  have hcE_le : cE ≤ M := by
    calc cE ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_filter_le _ _
      _ = M := by simp [M]
  have hssrw_eq : ssrwProb m E = (cE : ℝ) / (M : ℝ) := by
    unfold ssrwProb; dsimp only [cE, M]; push_cast; rfl
  unfold probIcc
  rw [hssrw_eq]
  have hcard_eq_R : ((@Finset.filter ℕ (fun n => E (compParityVec m n)) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) =
      (q : ℝ) * (cE : ℝ) + ((@Finset.filter ℕ (fun n => E (compParityVec m n)) (Classical.decPred _) (Finset.Icc (q * M + 1) X)).card : ℝ) := by
    exact_mod_cast hcard_X
  set tailC : ℝ := ((@Finset.filter ℕ (fun n => E (compParityVec m n)) (Classical.decPred _) (Finset.Icc (q * M + 1) X)).card : ℝ)
  have htail_R : 0 ≤ tailC ∧ tailC ≤ (r : ℝ) := ⟨Nat.cast_nonneg _, by
    have h1 : ((@Finset.filter ℕ (fun n => E (compParityVec m n)) (Classical.decPred _) (Finset.Icc (q * M + 1) X)).card : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast htail_le
    exact h1⟩
  have hX_eq_R : (X : ℝ) = (q : ℝ) * (M : ℝ) + (r : ℝ) := by exact_mod_cast hqr.symm
  have hdiff : ((@Finset.filter ℕ (fun n => E (compParityVec m n)) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) / (X : ℝ) - (cE : ℝ) / (M : ℝ) =
      (tailC - (r : ℝ) * ((cE : ℝ) / (M : ℝ))) / (X : ℝ) := by
    rw [hcard_eq_R]; field_simp [ne_of_gt hX_pos, ne_of_gt hM_R]
    rw [hX_eq_R]; ring
  rw [hdiff, abs_div, abs_of_pos hX_pos]
  apply div_le_div_of_nonneg_right _ (le_of_lt hX_pos)
  have hfrac_le : (cE : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_R).mpr (by exact_mod_cast hcE_le)
  have hfrac_nn : 0 ≤ (cE : ℝ) / (M : ℝ) := by positivity
  have hr_le_M : (r : ℝ) ≤ (2 : ℝ) ^ m := by
    have : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt hr_lt
    simpa [M] using this
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  exact abs_le.mpr ⟨by nlinarith only [htail_R.1, hfrac_le, hr_le_M, hr_nn],
    by nlinarith only [htail_R.2, hfrac_nn, hr_le_M, hr_nn]⟩

private theorem ssrwPos_compParityVec_eq_gb (m n : ℕ) :
    ∀ j ≤ m, ssrwPos j (compParityVec m n) = 2 * (compOddCount j n : ℤ) - (j : ℤ) := by
  intro j hj
  induction j with
  | zero => simp [ssrwPos_zero, compOddCount]
  | succ j ih =>
      have hjlt : j < m := by omega
      rw [ssrwPos_succ hjlt (compParityVec m n), ih (by omega)]
      have hodd_succ : compOddCount (j + 1) n = compOddCount j n + (if compIter j n % 2 = 1 then 1 else 0) := by
        have h1 : compOddCount (j + 1) n =
            ((Finset.univ : Finset (Fin (j + 1))).filter (fun i => compParityVec (j + 1) n i = true)).card :=
          compOddCount_eq_card_true (j + 1) n
        have h2 : compOddCount j n =
            ((Finset.univ : Finset (Fin j)).filter (fun i => compParityVec j n i = true)).card :=
          compOddCount_eq_card_true j n
        rw [h1, h2, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        simp [compParityVec]
      rw [hodd_succ]
      simp only [compParityVec]
      by_cases hpar : compIter j n % 2 = 1
      · simp only [hpar, ↓reduceIte, decide_true, ssrwStep]; push_cast; ring
      · simp only [hpar, ↓reduceIte, decide_false, ssrwStep]; push_cast; ring

/-- **Theorem 1.3 (`compressed_walk_gamblers_ruin_law`) — Unconditional Mesoscopic Compressed-Collatz Walk Gambler's Ruin**:
For every `a > 0, b > 0` and every mesoscopic scale `h : ℕ → ℝ` with `h X → ∞` and `h X / √(log X) → 0`,
the fraction of `n ∈ [1, X]` whose compressed parity walk `2 * compOddCount j n - j` hits `+b * h X`
before `-a * h X` within `⌊(1 / 2) * log X / log 2⌋₊` steps converges to `a / (a + b)`. -/
theorem compressed_walk_gamblers_ruin_law {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {h : ℕ → ℝ} (hh_top : Filter.Tendsto h Filter.atTop Filter.atTop)
    (hh_sub : Filter.Tendsto (fun X : ℕ => h X / Real.sqrt (Real.log (X : ℝ))) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ∃ k ≤ ⌊(1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊,
          b * h X ≤ 2 * (compOddCount k n : ℝ) - (k : ℝ) ∧
          ∀ j < k, -(a * h X) < 2 * (compOddCount j n : ℝ) - (j : ℝ)))
      Filter.atTop (nhds (a / (a + b))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hab : 0 < a + b := by linarith only [ha, hb]
  rw [Metric.tendsto_atTop]; intro ε hε
  -- Thresholds: `h X ≥ H₀` (for rounding `A / (A + B)` within `ε / 3`), `h X / √(log X) ≤ η` (for `(A + B)^2 / m < ε / 3`), and `X ≥ X_pow` (for `2^m / X < ε / 3`)!
  set H₀ : ℝ := max (max (2 / a) (2 / b)) (6 / (ε * (a + b)) + 2)
  have hH₀_pos : 0 < H₀ := lt_of_lt_of_le (by positivity : 0 < 2 / a) (le_trans (le_max_left _ _) (le_max_left _ _))
  set η : ℝ := Real.sqrt (ε / (12 * Real.log 2 * (a + b + 2) ^ 2))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨X₁, hX₁⟩ := Filter.tendsto_atTop_atTop.mp hh_top H₀
  obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp hh_sub) η hη_pos
  set X₃ : ℕ := max (⌈(6 / ε) ^ 2⌉₊ + 4) (⌈Real.exp (8 * Real.log 2)⌉₊ + 4)
  refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
  have hX_ge4 : 4 ≤ X := by have := le_trans (le_max_left _ _) hX3; omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hL_ge : 8 * Real.log 2 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (8 * Real.log 2) ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) hX3)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_pos : 0 < Real.log (X : ℝ) := by linarith only [hL_ge, hlog2]
  set m : ℕ := ⌊(1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊
  have hm_ge : Real.log (X : ℝ) / (4 * Real.log 2) ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2)
    have h4 : (4 : ℝ) ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]; linarith only [hL_ge]
    have hhalf : Real.log (X : ℝ) / (4 * Real.log 2) = ((1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2) / 2 := by ring
    dsimp only [m]; linarith only [hlt, h4, hhalf]
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := by
      have : (2 : ℝ) ≤ Real.log (X : ℝ) / (4 * Real.log 2) := by rw [le_div_iff₀ (by positivity)]; linarith only [hL_ge]
      linarith only [hm_ge, this]
    exact_mod_cast this
  have hh_ge : H₀ ≤ h X := hX₁ X hX1
  have hh_pos : 0 < h X := lt_of_lt_of_le hH₀_pos hh_ge
  have hah_ge1 : 1 ≤ a * h X := by
    have : 2 / a ≤ h X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hh_ge)
    have hmul := (div_le_iff₀ ha).mp this
    linarith only [hmul, mul_comm (h X) a]
  have hbh_ge1 : 1 ≤ b * h X := by
    have : 2 / b ≤ h X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hh_ge)
    have hmul := (div_le_iff₀ hb).mp this
    linarith only [hmul, mul_comm (h X) b]
  set A : ℕ := ⌈a * h X⌉₊
  set B : ℕ := ⌈b * h X⌉₊
  have hA1 : 1 ≤ (A : ℤ) := by
    have h1 : (1 : ℝ) ≤ (A : ℝ) := le_trans hah_ge1 (Nat.le_ceil _)
    have h2 : 1 ≤ A := by exact_mod_cast h1
    omega
  have hB1 : 1 ≤ (B : ℤ) := by
    have h1 : (1 : ℝ) ≤ (B : ℝ) := le_trans hbh_ge1 (Nat.le_ceil _)
    have h2 : 1 ≤ B := by exact_mod_cast h1
    omega
  -- Exact equivalence of real-threshold event with integer-barrier `ssrwHitsTopBeforeBot m A B (compParityVec m n)`!
  have hev_eq : probIcc X (fun n => ∃ k ≤ m, b * h X ≤ 2 * (compOddCount k n : ℝ) - (k : ℝ) ∧
        ∀ j < k, -(a * h X) < 2 * (compOddCount j n : ℝ) - (j : ℝ)) =
      probIcc X (fun n => ssrwHitsTopBeforeBot m (A : ℤ) (B : ℤ) (compParityVec m n)) := by
    apply probIcc_congr; intro n _
    have hceil_le : ∀ {u : ℝ} {x : ℤ}, 0 < u → (u ≤ (x : ℝ) ↔ (⌈u⌉₊ : ℤ) ≤ x) := by
      intro u x hu; constructor
      · intro hux
        have hx0 : 0 ≤ x := by have : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hu hux; exact_mod_cast le_of_lt this
        have hnat : ⌈u⌉₊ ≤ Int.toNat x := Nat.ceil_le.mpr (by rwa [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hx0])
        have : (Int.toNat x : ℤ) = x := Int.toNat_of_nonneg hx0
        omega
      · intro hcx
        have h1 : (⌈u⌉₊ : ℝ) ≤ (x : ℝ) := by exact_mod_cast hcx
        exact le_trans (Nat.le_ceil u) h1
    have hceil_gt : ∀ {u : ℝ} {x : ℤ}, 0 < u → (-u < (x : ℝ) ↔ -(⌈u⌉₊ : ℤ) < x) := by
      intro u x hu; constructor
      · intro hux
        by_contra hle; push Not at hle
        have hneg : (⌈u⌉₊ : ℤ) ≤ -x := by omega
        have h1 : u ≤ ((-x : ℤ) : ℝ) := (hceil_le hu).mpr hneg
        push_cast at h1; linarith only [hux, h1]
      · intro hcx
        by_contra hle; push Not at hle
        have h1 : u ≤ ((-x : ℤ) : ℝ) := by push_cast; linarith only [hle]
        have h2 := (hceil_le hu).mp h1; omega
    refine exists_congr fun k => and_congr_right fun hkm => ?_
    have hk_eq : (ssrwPos k (compParityVec m n) : ℝ) = 2 * (compOddCount k n : ℝ) - (k : ℝ) := by
      rw [ssrwPos_compParityVec_eq_gb m n k hkm]; push_cast; ring
    refine and_congr (by rw [← hk_eq]; exact hceil_le (mul_pos hb hh_pos)) ?_
    refine forall₂_congr fun j hjk => ?_
    have hj_eq : (ssrwPos j (compParityVec m n) : ℝ) = 2 * (compOddCount j n : ℝ) - (j : ℝ) := by
      rw [ssrwPos_compParityVec_eq_gb m n j (le_trans (le_of_lt hjk) hkm)]; push_cast; ring
    rw [← hj_eq]; exact hceil_gt (mul_pos ha hh_pos)
  rw [Real.dist_eq, hev_eq]
  -- 1. Terras `2^m`-block error `< ε / 3`!
  have hterras := probIcc_compParityVec_sub_ssrwProb_le X m (by omega) (ssrwHitsTopBeforeBot m (A : ℤ) (B : ℤ))
  have h2m_lt : (2 : ℝ) ^ m / (X : ℝ) < ε / 3 := by
    have h2m_le : (2 : ℝ) ^ m ≤ Real.sqrt (X : ℝ) := by
      have hm_le : (m : ℝ) ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2 := Nat.floor_le (by positivity)
      have h1 : (m : ℝ) * Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) := (le_div_iff₀ hlog2).mp hm_le
      have h2 := Real.exp_le_exp.mpr h1
      rw [← Real.log_pow, Real.exp_log (by positivity), show (1 / 2 : ℝ) * Real.log (X : ℝ) = Real.log (Real.sqrt (X : ℝ)) by
        rw [Real.log_sqrt (le_of_lt hX_pos)]; ring, Real.exp_log (Real.sqrt_pos.mpr hX_pos)] at h2
      exact h2
    have hrtX_gt : 6 / ε < Real.sqrt (X : ℝ) := by
      have h1 : (6 / ε) ^ 2 < (X : ℝ) := by
        have hle : ⌈(6 / ε) ^ 2⌉₊ + 4 ≤ X := le_trans (le_max_left _ _) hX3
        have hc := Nat.le_ceil ((6 / ε) ^ 2)
        have hR : (⌈(6 / ε) ^ 2⌉₊ : ℝ) + 4 ≤ (X : ℝ) := by exact_mod_cast hle
        linarith only [hc, hR]
      have h2 := Real.sqrt_lt_sqrt (by positivity) h1; rwa [Real.sqrt_sq (by positivity)] at h2
    have hrtX_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
    have hX_sq : (X : ℝ) = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := (Real.mul_self_sqrt (le_of_lt hX_pos)).symm
    have hdiv : (2 : ℝ) ^ m / (X : ℝ) ≤ 1 / Real.sqrt (X : ℝ) := by
      calc (2 : ℝ) ^ m / (X : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by
              rw [← hX_sq]; exact div_le_div_of_nonneg_right h2m_le (le_of_lt hX_pos)
        _ = 1 / Real.sqrt (X : ℝ) := by field_simp [ne_of_gt hrtX_pos]
    have hlt : 1 / Real.sqrt (X : ℝ) < ε / 3 := by
      rw [div_lt_div_iff₀ hrtX_pos (by norm_num)]
      have hmul := (div_lt_iff₀ hε).mp hrtX_gt
      have hrew : ε * Real.sqrt (X : ℝ) = Real.sqrt (X : ℝ) * ε := mul_comm _ _
      linarith only [hmul, hrew]
    linarith only [hdiv, hlt]
  -- 2. Discrete SSRW Gambler's Ruin error `< ε / 3`!
  have hruin := ssrw_gamblers_ruin_bounds hm1 hA1 hB1
  have hAB_le : ((A : ℤ) + (B : ℤ) : ℝ) ≤ (a + b + 2) * h X := by
    have hA_lt : (A : ℝ) < a * h X + 1 := Nat.ceil_lt_add_one (by positivity)
    have hB_lt : (B : ℝ) < b * h X + 1 := Nat.ceil_lt_add_one (by positivity)
    have hh1 : 1 ≤ h X := by
      have : 6 / (ε * (a + b)) + 2 ≤ h X := le_trans (le_max_right _ _) hh_ge
      linarith only [this, show 0 < 6 / (ε * (a + b)) by positivity]
    push_cast; nlinarith only [hA_lt, hB_lt, hh1]
  have hruin_lt : (((A : ℤ) + (B : ℤ) : ℝ) ^ 2) / (m : ℝ) < ε / 3 := by
    have hsub_lt : h X / Real.sqrt (Real.log (X : ℝ)) < η := by
      have h1 := hX₂ X hX2; rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hh_pos (Real.sqrt_pos.mpr hL_pos))] at h1
      exact h1
    have hsq_lt : (h X) ^ 2 / Real.log (X : ℝ) < η ^ 2 := by
      have h1 := sq_lt_sq' (by linarith [div_pos hh_pos (Real.sqrt_pos.mpr hL_pos), hη_pos]) hsub_lt
      rwa [div_pow, Real.sq_sqrt (le_of_lt hL_pos)] at h1
    have hη_sq : η ^ 2 = ε / (12 * Real.log 2 * (a + b + 2) ^ 2) := Real.sq_sqrt (by positivity)
    have hnum_le : ((A : ℤ) + (B : ℤ) : ℝ) ^ 2 ≤ (a + b + 2) ^ 2 * (h X) ^ 2 := by
      have hnn : (0 : ℝ) ≤ ((A : ℤ) + (B : ℤ) : ℝ) := by positivity
      calc ((A : ℤ) + (B : ℤ) : ℝ) ^ 2 ≤ ((a + b + 2) * h X) ^ 2 := pow_le_pow_left₀ hnn hAB_le 2
        _ = (a + b + 2) ^ 2 * (h X) ^ 2 := by ring
    have hden_pos : (0 : ℝ) < Real.log (X : ℝ) / (4 * Real.log 2) := by positivity
    calc (((A : ℤ) + (B : ℤ) : ℝ) ^ 2) / (m : ℝ)
        ≤ ((a + b + 2) ^ 2 * (h X) ^ 2) / (Real.log (X : ℝ) / (4 * Real.log 2)) :=
            div_le_div₀ (by positivity) hnum_le hden_pos hm_ge
      _ = 4 * Real.log 2 * (a + b + 2) ^ 2 * ((h X) ^ 2 / Real.log (X : ℝ)) := by
            field_simp [ne_of_gt hL_pos, ne_of_gt hlog2]
      _ < 4 * Real.log 2 * (a + b + 2) ^ 2 * η ^ 2 :=
            mul_lt_mul_of_pos_left hsq_lt (by positivity)
      _ = ε / 3 := by rw [hη_sq]; field_simp [ne_of_gt hlog2, show a + b + 2 ≠ 0 by linarith]; ring
  -- 3. Rounding error `|A / (A + B) - a / (a + b)| < ε / 3`!
  have hround_lt : |((A : ℤ) : ℝ) / (((A : ℤ) : ℝ) + ((B : ℤ) : ℝ)) - a / (a + b)| < ε / 3 := by
    have hA_lo : a * h X ≤ (A : ℝ) := Nat.le_ceil _
    have hA_hi : (A : ℝ) < a * h X + 1 := Nat.ceil_lt_add_one (by positivity)
    have hB_lo : b * h X ≤ (B : ℝ) := Nat.le_ceil _
    have hB_hi : (B : ℝ) < b * h X + 1 := Nat.ceil_lt_add_one (by positivity)
    have hAB_pos' : 0 < (A : ℝ) + (B : ℝ) := by linarith only [hA_lo, hB_lo, mul_pos ha hh_pos, mul_pos hb hh_pos]
    have hdiff_eq : ((A : ℤ) : ℝ) / (((A : ℤ) : ℝ) + ((B : ℤ) : ℝ)) - a / (a + b) =
        (((A : ℝ) - a * h X) * b - ((B : ℝ) - b * h X) * a) / (((A : ℝ) + (B : ℝ)) * (a + b)) := by
      push_cast; field_simp [ne_of_gt hAB_pos', ne_of_gt hab]; ring
    rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hAB_pos' hab)]
    have hnum_abs : |((A : ℝ) - a * h X) * b - ((B : ℝ) - b * h X) * a| ≤ a + b := by
      exact abs_le.mpr ⟨by nlinarith only [hA_lo, hB_hi, ha, hb], by nlinarith only [hA_hi, hB_lo, ha, hb]⟩
    have hden_ge : (a + b) * h X * (a + b) ≤ ((A : ℝ) + (B : ℝ)) * (a + b) :=
      mul_le_mul_of_nonneg_right (by linarith only [hA_lo, hB_lo, add_mul a b (h X)]) (le_of_lt hab)
    have h1 : |((A : ℝ) - a * h X) * b - ((B : ℝ) - b * h X) * a| / (((A : ℝ) + (B : ℝ)) * (a + b)) ≤
        1 / ((a + b) * h X) := by
      calc _ ≤ (a + b) / ((a + b) * h X * (a + b)) :=
              div_le_div₀ (by positivity) hnum_abs (by positivity) hden_ge
        _ = 1 / ((a + b) * h X) := by field_simp [ne_of_gt hab, ne_of_gt hh_pos]
    have h2 : 1 / ((a + b) * h X) < ε / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hgt : 6 / (ε * (a + b)) < h X := by
        have := le_trans (le_max_right _ _) hh_ge; linarith only [this]
      have hmul := (div_lt_iff₀ (mul_pos hε hab)).mp hgt
      have hrew : ε * ((a + b) * h X) = h X * (ε * (a + b)) := by ring
      linarith only [hmul, hrew]
    linarith only [h1, h2]
  have htri1 := abs_sub_le (probIcc X (fun n => ssrwHitsTopBeforeBot m (A : ℤ) (B : ℤ) (compParityVec m n)))
    (ssrwProb m (ssrwHitsTopBeforeBot m (A : ℤ) (B : ℤ))) (a / (a + b))
  have htri2 := abs_sub_le (ssrwProb m (ssrwHitsTopBeforeBot m (A : ℤ) (B : ℤ)))
    (((A : ℤ) : ℝ) / (((A : ℤ) : ℝ) + ((B : ℤ) : ℝ))) (a / (a + b))
  linarith only [htri1, htri2, hterras, h2m_lt, hruin, hruin_lt, hround_lt]

/-- Detrended compressed-Collatz log-orbit walk scaled to unit step variance (`(log(T^j n) - log n + j log(4/3)/2) / (log 3 / 2)`). -/
noncomputable def compDetrendedLog (j n : ℕ) : ℝ :=
  (Real.log (compIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) / (Real.log 3 / 2)

private theorem two_pow_mul_compIter_ge_gb (n : ℕ) : ∀ j : ℕ, n ≤ 2 ^ j * compIter j n := by
  intro j; induction j with
  | zero => simp [compIter_zero]
  | succ j ih =>
      rw [compIter_succ']
      have hstep : compIter j n ≤ 2 * compStep (compIter j n) := by
        rcases Nat.mod_two_eq_zero_or_one (compIter j n) with hev | hodd
        · rw [compStep_even hev]; omega
        · rw [compStep_odd hodd]; omega
      calc n ≤ 2 ^ j * compIter j n := ih
        _ ≤ 2 ^ j * (2 * compStep (compIter j n)) := Nat.mul_le_mul_left _ hstep
        _ = 2 ^ (j + 1) * compStep (compIter j n) := by ring

private theorem compDetrendedLog_sub_walk_bounds_gb {n : ℕ} (hn : 1 ≤ n) :
    ∀ j : ℕ, 0 ≤ compDetrendedLog j n - (2 * (compOddCount j n : ℝ) - (j : ℝ)) ∧
      compDetrendedLog j n - (2 * (compOddCount j n : ℝ) - (j : ℝ)) ≤
        ((j : ℝ) * (2 : ℝ) ^ j) / (3 * (n : ℝ) * (Real.log 3 / 2)) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hcomp_pos : ∀ k : ℕ, 1 ≤ compIter k n := by
    intro k; induction k with
    | zero => simpa [compIter_zero] using hn
    | succ k ih => rw [compIter_succ']; exact compStep_pos ih
  intro j; induction j with
  | zero =>
      simp [compDetrendedLog, compIter_zero, compOddCount]
  | succ j ih =>
      have hodd_succ : compOddCount (j + 1) n = compOddCount j n + (if compIter j n % 2 = 1 then 1 else 0) := by
        have h1 := compOddCount_eq_card_true (j + 1) n
        have h2 := compOddCount_eq_card_true j n
        rw [h1, h2, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        simp [compParityVec]
      set x : ℕ := compIter j n
      have hx1 : 1 ≤ x := hcomp_pos j
      have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx1
      have hstep_diff :
          (compDetrendedLog (j + 1) n - (2 * (compOddCount (j + 1) n : ℝ) - ((j + 1 : ℕ) : ℝ))) -
          (compDetrendedLog j n - (2 * (compOddCount j n : ℝ) - (j : ℝ))) =
          (if x % 2 = 1 then Real.log (1 + 1 / (3 * (x : ℝ))) else 0) / (Real.log 3 / 2) := by
        unfold compDetrendedLog
        rw [compIter_succ', hodd_succ]
        have hden : Real.log 3 / 2 ≠ 0 := ne_of_gt (by positivity)
        rcases Nat.mod_two_eq_zero_or_one x with hev | hodd
        · have hnot : ¬ x % 2 = 1 := by omega
          simp only [hnot, ↓reduceIte, add_zero, zero_div]
          have hstep_eq : (compStep x : ℝ) = (x : ℝ) / 2 := by
            rw [compStep_even hev]; have : 2 * (x / 2) = x := by omega
            have hR : 2 * ((x / 2 : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast this
            linarith only [hR]
          change _ = 0
          have hlog_step : Real.log (compStep x : ℝ) = Real.log (x : ℝ) - Real.log 2 := by
            rw [hstep_eq, Real.log_div (ne_of_gt hx_pos) (by norm_num)]
          dsimp only [x] at hlog_step ⊢
          rw [hlog_step, hlog43]; push_cast; field_simp [hden]; ring
        · simp only [hodd, ↓reduceIte]
          have hstep_eq : (compStep x : ℝ) = (3 / 2 : ℝ) * (x : ℝ) * (1 + 1 / (3 * (x : ℝ))) := by
            rw [compStep_odd hodd]; have : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
            have hR : 2 * (((3 * x + 1) / 2 : ℕ) : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast this
            field_simp [ne_of_gt hx_pos]; linarith only [hR]
          have hlog_step : Real.log (compStep x : ℝ) =
              Real.log 3 - Real.log 2 + Real.log (x : ℝ) + Real.log (1 + 1 / (3 * (x : ℝ))) := by
            rw [hstep_eq, Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by positivity)),
              Real.log_mul (by norm_num) (ne_of_gt hx_pos), Real.log_div (by norm_num) (by norm_num)]
          dsimp only [x] at hlog_step ⊢
          rw [hlog_step, hlog43]; push_cast; field_simp [hden]; ring
      have hinc_nn : 0 ≤ (if x % 2 = 1 then Real.log (1 + 1 / (3 * (x : ℝ))) else 0) / (Real.log 3 / 2) := by
        split_ifs
        · exact div_nonneg (Real.log_nonneg (by linarith [div_pos one_pos (mul_pos (by norm_num : (0 : ℝ) < 3) hx_pos)])) (by positivity)
        · rw [zero_div]
      have hinc_le : (if x % 2 = 1 then Real.log (1 + 1 / (3 * (x : ℝ))) else 0) / (Real.log 3 / 2) ≤
          (2 : ℝ) ^ j / (3 * (n : ℝ) * (Real.log 3 / 2)) := by
        split_ifs
        · have hlog_le : Real.log (1 + 1 / (3 * (x : ℝ))) ≤ 1 / (3 * (x : ℝ)) := by
            have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * (x : ℝ)) by positivity)
            linarith only [this]
          have h1x : 1 / (3 * (x : ℝ)) ≤ (2 : ℝ) ^ j / (3 * (n : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hnat := two_pow_mul_compIter_ge_gb n j
            have hR : (n : ℝ) ≤ (2 : ℝ) ^ j * (x : ℝ) := by exact_mod_cast hnat
            linarith only [hR]
          calc Real.log (1 + 1 / (3 * (x : ℝ))) / (Real.log 3 / 2)
              ≤ (1 / (3 * (x : ℝ))) / (Real.log 3 / 2) := div_le_div_of_nonneg_right hlog_le (by positivity)
            _ ≤ ((2 : ℝ) ^ j / (3 * (n : ℝ))) / (Real.log 3 / 2) := div_le_div_of_nonneg_right h1x (by positivity)
            _ = (2 : ℝ) ^ j / (3 * (n : ℝ) * (Real.log 3 / 2)) := by rw [div_div]
        · rw [zero_div]; have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; positivity
      have hpow_le : (j : ℝ) * (2 : ℝ) ^ j + (2 : ℝ) ^ j ≤ ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1) := by
        push_cast; rw [pow_succ]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ j by positivity]
      have hsum_le : ((j : ℝ) * (2 : ℝ) ^ j) / (3 * (n : ℝ) * (Real.log 3 / 2)) +
          (2 : ℝ) ^ j / (3 * (n : ℝ) * (Real.log 3 / 2)) ≤
          (((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1)) / (3 * (n : ℝ) * (Real.log 3 / 2)) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hpow_le (by have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; positivity)
      exact ⟨by linarith only [ih.1, hstep_diff, hinc_nn], by linarith only [ih.2, hstep_diff, hinc_le, hsum_le]⟩

/-- **Theorem 1.4 (`compressed_gamblers_ruin_law`) — Unconditional Mesoscopic Compressed-Collatz Log-Orbit Gambler's Ruin**:
For every `a > 0, b > 0` and every mesoscopic scale `h : ℕ → ℝ` with `h X → ∞` and `h X / √(log X) → 0`,
the fraction of `n ∈ [1, X]` whose actual detrended log-orbit `compDetrendedLog j n` hits `+b * h X`
before `-a * h X` within `⌊(1 / 2) * log X / log 2⌋₊` steps converges to `a / (a + b)`. -/
theorem compressed_gamblers_ruin_law {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {h : ℕ → ℝ} (hh_top : Filter.Tendsto h Filter.atTop Filter.atTop)
    (hh_sub : Filter.Tendsto (fun X : ℕ => h X / Real.sqrt (Real.log (X : ℝ))) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ∃ k ≤ ⌊(1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊,
          b * h X ≤ compDetrendedLog k n ∧
          ∀ j < k, -(a * h X) < compDetrendedLog j n))
      Filter.atTop (nhds (a / (a + b))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hab : 0 < a + b := by linarith only [ha, hb]
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := min (b / 2) (ε * (a + b) / 8)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_b : δ ≤ b / 2 := min_le_left _ _
  have hδ_ε : δ ≤ ε * (a + b) / 8 := min_le_right _ _
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp (compressed_walk_gamblers_ruin_law ha hb hh_top hh_sub)) (ε / 4) (by positivity)
  obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (compressed_walk_gamblers_ruin_law (show 0 < a + δ by linarith)
    (show 0 < b - δ by linarith) hh_top hh_sub)) (ε / 4) (by positivity)
  obtain ⟨X₃, hX₃⟩ := Filter.tendsto_atTop_atTop.mp hh_top (1 / δ + 1)
  set C_err : ℝ := 1 / (3 * Real.log 2 * (Real.log 3 / 2))
  have hCerr_pos : 0 < C_err := by dsimp only [C_err]; positivity
  set X₄ : ℕ := max (max (⌈Real.exp (4 / ε + 4)⌉₊ + 4) (⌈(32 * C_err + 1) ^ 4⌉₊ + 4)) 16
  refine ⟨max (max X₁ X₂) (max X₃ X₄), fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3 : X₃ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX4 : X₄ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX_ge16 : 16 ≤ X := le_trans (le_max_right _ _) hX4
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hL_ge : 4 / ε + 4 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (4 / ε + 4) ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX4))))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_pos : 0 < Real.log (X : ℝ) := by linarith only [hL_ge, show 0 < 4 / ε by positivity]
  have hh_ge : 1 / δ + 1 ≤ h X := hX₃ X hX3
  have h1_le_δh : 1 ≤ δ * h X := by
    have h1 : 1 / δ ≤ h X := by linarith only [hh_ge]
    have h2 := (div_le_iff₀ hδ_pos).mp h1
    linarith only [h2, mul_comm (h X) δ]
  set m : ℕ := ⌊(1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊
  have hdet_err : ∀ n ∈ Finset.Icc 1 X, (X : ℝ) / Real.log (X : ℝ) ≤ (n : ℝ) →
      ∀ j ≤ m, 0 ≤ compDetrendedLog j n - (2 * (compOddCount j n : ℝ) - (j : ℝ)) ∧
        compDetrendedLog j n - (2 * (compOddCount j n : ℝ) - (j : ℝ)) ≤ 1 := by
    intro n hn hnge j hjm
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hbd := compDetrendedLog_sub_walk_bounds_gb hn1 j
    refine ⟨hbd.1, le_trans hbd.2 ?_⟩
    have hj_le : (j : ℝ) ≤ Real.log (X : ℝ) / (2 * Real.log 2) := by
      have h1 : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hjm
      have h2 := Nat.floor_le (show 0 ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2 by positivity)
      have hrew : (1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2 = Real.log (X : ℝ) / (2 * Real.log 2) := by ring
      dsimp only [m] at h1; linarith only [h1, h2, hrew]
    have h2j_le : (2 : ℝ) ^ j ≤ Real.sqrt (X : ℝ) := by
      have h1 : (j : ℝ) * Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) := by
        have := (le_div_iff₀ (show 0 < 2 * Real.log 2 by positivity)).mp hj_le; linarith only [this]
      have h2 := Real.exp_le_exp.mpr h1
      rw [← Real.log_pow, Real.exp_log (by positivity), show (1 / 2 : ℝ) * Real.log (X : ℝ) = Real.log (Real.sqrt (X : ℝ)) by
        rw [Real.log_sqrt (le_of_lt hX_pos)]; ring, Real.exp_log (Real.sqrt_pos.mpr hX_pos)] at h2
      exact h2
    have hlog_le_rpow : Real.log (X : ℝ) ≤ 8 * (X : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ))
      rw [Real.log_rpow hX_pos] at h1; linarith only [h1]
    have hL2_le : Real.log (X : ℝ) ^ 2 ≤ 64 * Real.sqrt (Real.sqrt (X : ℝ)) := by
      have h1 := pow_le_pow_left₀ (le_of_lt hL_pos) hlog_le_rpow 2
      have hrp : ((X : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = Real.sqrt (Real.sqrt (X : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hX_pos), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (le_of_lt hX_pos)]
        norm_num
      calc Real.log (X : ℝ) ^ 2 ≤ (8 * (X : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := h1
        _ = 64 * ((X : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by ring
        _ = 64 * Real.sqrt (Real.sqrt (X : ℝ)) := by rw [hrp]
    have hrt4_ge : 32 * C_err + 1 ≤ Real.sqrt (Real.sqrt (X : ℝ)) := by
      have h1 : (32 * C_err + 1) ^ 4 ≤ (X : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX4))))
      have h2 := Real.sqrt_le_sqrt h1
      rw [show (32 * C_err + 1) ^ 4 = ((32 * C_err + 1) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h2
      have h3 := Real.sqrt_le_sqrt h2; rwa [Real.sqrt_sq (by positivity)] at h3
    have hrtX_eq : Real.sqrt (X : ℝ) = Real.sqrt (Real.sqrt (X : ℝ)) * Real.sqrt (Real.sqrt (X : ℝ)) :=
      (Real.mul_self_sqrt (Real.sqrt_nonneg _)).symm
    have hX_eq : (X : ℝ) = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := (Real.mul_self_sqrt (le_of_lt hX_pos)).symm
    have hnum_le : (j : ℝ) * (2 : ℝ) ^ j ≤ (Real.log (X : ℝ) / (2 * Real.log 2)) * Real.sqrt (X : ℝ) :=
      mul_le_mul hj_le h2j_le (by positivity) (by positivity)
    have hden_ge : 3 * ((X : ℝ) / Real.log (X : ℝ)) * (Real.log 3 / 2) ≤ 3 * (n : ℝ) * (Real.log 3 / 2) := by
      have := mul_le_mul_of_nonneg_left hnge (by norm_num : (0 : ℝ) ≤ 3)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hstep1 : ((j : ℝ) * (2 : ℝ) ^ j) / (3 * (n : ℝ) * (Real.log 3 / 2)) ≤
        C_err / 2 * (Real.log (X : ℝ) ^ 2 / Real.sqrt (X : ℝ)) := by
      calc ((j : ℝ) * (2 : ℝ) ^ j) / (3 * (n : ℝ) * (Real.log 3 / 2))
          ≤ ((Real.log (X : ℝ) / (2 * Real.log 2)) * Real.sqrt (X : ℝ)) /
              (3 * ((X : ℝ) / Real.log (X : ℝ)) * (Real.log 3 / 2)) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = C_err / 2 * (Real.log (X : ℝ) ^ 2 / Real.sqrt (X : ℝ)) := by
              dsimp only [C_err]
              have hrt_ne : Real.sqrt (X : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
              have hsqX : Real.sqrt (X : ℝ) ^ 2 = (X : ℝ) := Real.sq_sqrt (le_of_lt hX_pos)
              field_simp [ne_of_gt hlog2, ne_of_gt hlog3, ne_of_gt hL_pos, hrt_ne, ne_of_gt hX_pos]
              nlinarith only [hsqX]
    have hstep2 : Real.log (X : ℝ) ^ 2 / Real.sqrt (X : ℝ) ≤ 64 / (32 * C_err + 1) := by
      have hrt4_pos : 0 < Real.sqrt (Real.sqrt (X : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hX_pos)
      calc Real.log (X : ℝ) ^ 2 / Real.sqrt (X : ℝ)
          ≤ (64 * Real.sqrt (Real.sqrt (X : ℝ))) / (Real.sqrt (Real.sqrt (X : ℝ)) * Real.sqrt (Real.sqrt (X : ℝ))) := by
              rw [← hrtX_eq]; exact div_le_div_of_nonneg_right hL2_le (Real.sqrt_nonneg _)
        _ = 64 / Real.sqrt (Real.sqrt (X : ℝ)) := by field_simp [ne_of_gt hrt4_pos]
        _ ≤ 64 / (32 * C_err + 1) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hrt4_ge
    have hstep3 : C_err / 2 * (64 / (32 * C_err + 1)) ≤ 1 := by
      rw [show C_err / 2 * (64 / (32 * C_err + 1)) = 32 * C_err / (32 * C_err + 1) by ring,
        div_le_iff₀ (by positivity)]
      linarith only [hCerr_pos]
    have hstep2' := mul_le_mul_of_nonneg_left hstep2 (by positivity : 0 ≤ C_err / 2)
    linarith only [hstep1, hstep2', hstep3]
  -- Fraction of small `n < X / log X` in `[1, X]` is `< ε / 4`!
  have hsmall_lt : probIcc X (fun n => (n : ℝ) < (X : ℝ) / Real.log (X : ℝ)) < ε / 4 := by
    unfold probIcc
    have hsub : @Finset.filter ℕ (fun n => (n : ℝ) < (X : ℝ) / Real.log (X : ℝ)) (Classical.decPred _) (Finset.Icc 1 X) ⊆
        Finset.Icc 1 ⌊(X : ℝ) / Real.log (X : ℝ)⌋₊ := by
      intro n hn
      rcases (@Finset.mem_filter ℕ _ (Classical.decPred _) (Finset.Icc 1 X) n).mp hn with ⟨hnI, hlt⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1, Nat.le_floor (le_of_lt hlt)⟩
    have hcard : ((@Finset.filter ℕ (fun n => (n : ℝ) < (X : ℝ) / Real.log (X : ℝ)) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) ≤
        (X : ℝ) / Real.log (X : ℝ) := by
      have h1 : (@Finset.filter ℕ (fun n => (n : ℝ) < (X : ℝ) / Real.log (X : ℝ)) (Classical.decPred _) (Finset.Icc 1 X)).card ≤
          ⌊(X : ℝ) / Real.log (X : ℝ)⌋₊ := by
        calc _ ≤ (Finset.Icc 1 ⌊(X : ℝ) / Real.log (X : ℝ)⌋₊).card := Finset.card_le_card hsub
          _ = ⌊(X : ℝ) / Real.log (X : ℝ)⌋₊ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (by positivity))
    have hdiv : ((@Finset.filter ℕ (fun n => (n : ℝ) < (X : ℝ) / Real.log (X : ℝ)) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) / (X : ℝ) ≤
        1 / Real.log (X : ℝ) := by
      calc _ ≤ ((X : ℝ) / Real.log (X : ℝ)) / (X : ℝ) := div_le_div_of_nonneg_right hcard (le_of_lt hX_pos)
        _ = 1 / Real.log (X : ℝ) := by field_simp [ne_of_gt hX_pos, ne_of_gt hL_pos]
    have hlt : 1 / Real.log (X : ℝ) < ε / 4 := by
      rw [div_lt_div_iff₀ hL_pos (by norm_num)]
      have hgt : 4 / ε < Real.log (X : ℝ) := by linarith only [hL_ge]
      have hmul := (div_lt_iff₀ hε).mp hgt
      have hrew : ε * Real.log (X : ℝ) = Real.log (X : ℝ) * ε := mul_comm _ _
      linarith only [hmul, hrew]
    linarith only [hdiv, hlt]
  have hprobIcc_union : ∀ P Q : ℕ → Prop, probIcc X (fun n => P n ∨ Q n) ≤ probIcc X P + probIcc X Q := by
    intro P Q; unfold probIcc; rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hsub : @Finset.filter ℕ (fun n => P n ∨ Q n) (Classical.decPred _) (Finset.Icc 1 X) ⊆
        @Finset.filter ℕ P (Classical.decPred _) (Finset.Icc 1 X) ∪
        @Finset.filter ℕ Q (Classical.decPred _) (Finset.Icc 1 X) := by
      intro n hn
      rcases (@Finset.mem_filter ℕ (fun n => P n ∨ Q n) (Classical.decPred _) (Finset.Icc 1 X) n).mp hn with ⟨hm, hP | hQ⟩
      · exact Finset.mem_union_left _ ((@Finset.mem_filter ℕ P (Classical.decPred _) (Finset.Icc 1 X) n).mpr ⟨hm, hP⟩)
      · exact Finset.mem_union_right _ ((@Finset.mem_filter ℕ Q (Classical.decPred _) (Finset.Icc 1 X) n).mpr ⟨hm, hQ⟩)
    have hnat := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    exact_mod_cast hnat
  -- Lower bound: `W` hits `b h` before `-a h` ⇒ `compDetrendedLog` hits `b h` before `-a h` (since `compDetrendedLog ≥ W` for EVERY `n ≥ 1`!)
  have hlo : probIcc X (fun n => ∃ k ≤ m, b * h X ≤ 2 * (compOddCount k n : ℝ) - (k : ℝ) ∧
        ∀ j < k, -(a * h X) < 2 * (compOddCount j n : ℝ) - (j : ℝ)) ≤
      probIcc X (fun n => ∃ k ≤ m, b * h X ≤ compDetrendedLog k n ∧ ∀ j < k, -(a * h X) < compDetrendedLog j n) := by
    apply probIcc_mono; intro n hn ⟨k, hkm, hkB, hkA⟩
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    refine ⟨k, hkm, by linarith only [hkB, (compDetrendedLog_sub_walk_bounds_gb hn1 k).1], fun j hjk =>
      by linarith only [hkA j hjk, (compDetrendedLog_sub_walk_bounds_gb hn1 j).1]⟩
  -- Upper bound: on `n ≥ X / log X`, `compDetrendedLog ≤ W + 1`, so hitting `b h` before `-a h` implies `W` hits `(b - δ) h` before `-(a + δ) h`!
  have hup : probIcc X (fun n => ∃ k ≤ m, b * h X ≤ compDetrendedLog k n ∧ ∀ j < k, -(a * h X) < compDetrendedLog j n) ≤
      probIcc X (fun n => ∃ k ≤ m, (b - δ) * h X ≤ 2 * (compOddCount k n : ℝ) - (k : ℝ) ∧
        ∀ j < k, -((a + δ) * h X) < 2 * (compOddCount j n : ℝ) - (j : ℝ)) +
      probIcc X (fun n => (n : ℝ) < (X : ℝ) / Real.log (X : ℝ)) := by
    refine le_trans (probIcc_mono X ?_) (hprobIcc_union _ _)
    intro n hn ⟨k, hkm, hkB, hkA⟩
    by_cases hsm : (n : ℝ) < (X : ℝ) / Real.log (X : ℝ)
    · exact Or.inr hsm
    · left; have hge := not_lt.mp hsm
      refine ⟨k, hkm, ?_, fun j hjk => ?_⟩
      · have he := (hdet_err n hn hge k hkm).2
        linarith only [hkB, he, h1_le_δh, sub_mul b δ (h X)]
      · have he := (hdet_err n hn hge j (le_trans (le_of_lt hjk) hkm)).2
        linarith only [hkA j hjk, he, h1_le_δh, add_mul a δ (h X)]
  have hb1 := (abs_lt.mp (by have hd := hX₁ X hX1; rwa [Real.dist_eq] at hd)).1
  have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).2
  have hfrac_diff : (a + δ) / ((a + δ) + (b - δ)) - a / (a + b) = δ / (a + b) := by
    rw [show (a + δ) + (b - δ) = a + b by ring]; ring
  have hδ_div : δ / (a + b) ≤ ε / 8 := by
    rw [div_le_iff₀ hab]; linarith only [hδ_ε, mul_comm (a + b) (ε / 8)]
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hlo, hb1, hε], by linarith only [hup, hsmall_lt, hb2, hfrac_diff, hδ_div, hε]⟩

/-! #### Part 1B: Syracuse Mesoscopic Gambler's Ruin on `oddIcc X` via Coin-Flip Waiting-Time Bijection -/

/-- Extract geometric waiting-time gaps (`≥ 1`) between consecutive `true` bits of a Boolean list. -/
private def geomGapsAux_gb : ℕ → List Bool → List ℕ
  | _, [] => []
  | acc, true :: rest => (acc + 1) :: geomGapsAux_gb 0 rest
  | acc, false :: rest => geomGapsAux_gb (acc + 1) rest

private def geomGaps_gb (bs : List Bool) : List ℕ :=
  geomGapsAux_gb 0 bs

/-- Inverse encoding: turn a list of positive waiting times `gs` into the prefix Boolean list
ending immediately at the final `true` bit (`length = gs.sum`). -/
private def encodeGaps_gb : List ℕ → List Bool
  | [] => []
  | g :: rest => List.replicate (g - 1) false ++ true :: encodeGaps_gb rest

private theorem geomGapsAux_length_gb : ∀ (acc : ℕ) (bs : List Bool),
    (geomGapsAux_gb acc bs).length = bs.count true
  | _, [] => rfl
  | acc, true :: rest => by simp [geomGapsAux_gb, geomGapsAux_length_gb 0 rest]
  | acc, false :: rest => by simp [geomGapsAux_gb, geomGapsAux_length_gb (acc + 1) rest]

private theorem geomGaps_length_gb (bs : List Bool) : (geomGaps_gb bs).length = bs.count true :=
  geomGapsAux_length_gb 0 bs

private theorem geomGapsAux_pos_gb : ∀ (acc : ℕ) (bs : List Bool) (g : ℕ),
    g ∈ geomGapsAux_gb acc bs → 1 ≤ g
  | _, [], _, hg => by simp [geomGapsAux_gb] at hg
  | acc, true :: rest, g, hg => by
      simp only [geomGapsAux_gb, List.mem_cons] at hg
      rcases hg with rfl | hrest
      · omega
      · exact geomGapsAux_pos_gb 0 rest g hrest
  | acc, false :: rest, g, hg => geomGapsAux_pos_gb (acc + 1) rest g hg

private theorem geomGapsAux_sum_le_gb : ∀ (acc : ℕ) (bs : List Bool),
    (geomGapsAux_gb acc bs).sum ≤ acc + bs.length
  | _, [] => by simp [geomGapsAux_gb]
  | acc, true :: rest => by
      simp only [geomGapsAux_gb, List.sum_cons, List.length_cons]
      have := geomGapsAux_sum_le_gb 0 rest; omega
  | acc, false :: rest => by
      simp only [geomGapsAux_gb, List.length_cons]
      have := geomGapsAux_sum_le_gb (acc + 1) rest; omega

private theorem encodeGaps_length_gb : ∀ (gs : List ℕ), (∀ g ∈ gs, 1 ≤ g) →
    (encodeGaps_gb gs).length = gs.sum
  | [], _ => rfl
  | g :: rest, hpos => by
      have hg1 : 1 ≤ g := hpos g (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem g hx)
      simp [encodeGaps_gb, encodeGaps_length_gb rest hrest]; omega

private theorem geomGapsAux_replicate_false_gb : ∀ (k acc : ℕ) (bs : List Bool),
    geomGapsAux_gb acc (List.replicate k false ++ bs) = geomGapsAux_gb (acc + k) bs
  | 0, acc, bs => by simp
  | k + 1, acc, bs => by
      rw [List.replicate_succ, List.cons_append, geomGapsAux_gb, geomGapsAux_replicate_false_gb k (acc + 1) bs]
      congr 1; omega

private theorem geomGaps_encodeGaps_append_gb : ∀ (gs : List ℕ) (tail : List Bool),
    (∀ g ∈ gs, 1 ≤ g) →
    geomGaps_gb (encodeGaps_gb gs ++ tail) = gs ++ geomGaps_gb tail
  | [], tail, _ => by simp [encodeGaps_gb]
  | g :: rest, tail, hpos => by
      have hg1 : 1 ≤ g := hpos g (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem g hx)
      unfold geomGaps_gb encodeGaps_gb
      rw [List.append_assoc, geomGapsAux_replicate_false_gb, List.cons_append, geomGapsAux_gb,
        show 0 + (g - 1) + 1 = g by omega]
      exact congrArg (g :: ·) (geomGaps_encodeGaps_append_gb rest tail hrest)

private theorem list_sum_take_le_gb (l : List ℕ) (k : ℕ) : (l.take k).sum ≤ l.sum := by
  conv_rhs => rw [← List.take_append_drop k l]
  rw [List.sum_append]; omega

private theorem ssrwProb_proj_prefix_gb {m M : ℕ} (hmM : m ≤ M) (Q : (Fin m → Bool) → Prop) :
    ssrwProb m Q = ssrwProb M (fun w => Q (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmM
  simp_rw [← ssrwExp_indicator]
  rw [ssrwExp_split_add m r]
  congr 1; funext w₀
  have hfeq : (fun w₂ : Fin r → Bool =>
      @ite ℝ (Q (fun i => ((ssrwSplitEquiv m r).symm (w₀, w₂)) ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩))
        (Classical.propDecidable _) 1 0) =
      fun _ => @ite ℝ (Q w₀) (Classical.propDecidable _) 1 0 := by
    funext w₂
    have hproj : (fun i : Fin m => ((ssrwSplitEquiv m r).symm (w₀, w₂)) ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩) = w₀ := by
      funext i; simp [ssrwSplitEquiv, i.isLt]
    rw [hproj]
  rw [hfeq]; unfold ssrwExp
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]

private theorem syracuseVals_take_gb : ∀ (m k N : ℕ), k ≤ m → (syracuseVals m N).take k = syracuseVals k N
  | 0, k, N, hk => by
      have hk0 : k = 0 := by omega
      subst hk0; simp [syracuseVals]
  | m + 1, 0, _, _ => by simp [syracuseVals]
  | m + 1, k + 1, N, hk => by
      simp only [syracuseVals, List.take_succ_cons]
      exact congrArg _ (syracuseVals_take_gb m k _ (by omega))

private theorem encodeGaps_geomGaps_take_append_drop_gb :
    ∀ (acc : ℕ) (bs : List Bool) (m : ℕ), m ≤ bs.count true → (m = 0 → acc = 0) →
      List.replicate acc false ++ bs =
        encodeGaps_gb ((geomGapsAux_gb acc bs).take m) ++ bs.drop (((geomGapsAux_gb acc bs).take m).sum - acc) ∧
        (1 ≤ m → acc ≤ ((geomGapsAux_gb acc bs).take m).sum)
  | acc, [], m, hm, hacc0 => by
      have hm0 : m = 0 := by simp at hm; omega
      have ha0 : acc = 0 := hacc0 hm0
      subst hm0; subst ha0; simp [geomGapsAux_gb, encodeGaps_gb]
  | acc, true :: rest, 0, _, hacc0 => by
      have ha0 : acc = 0 := hacc0 rfl
      subst ha0; simp [geomGapsAux_gb, encodeGaps_gb]
  | acc, true :: rest, m + 1, hm, _ => by
      simp only [List.count_cons_self] at hm
      have ih := encodeGaps_geomGaps_take_append_drop_gb 0 rest m (by omega) (fun _ => rfl)
      simp only [geomGapsAux_gb, List.take_succ_cons, encodeGaps_gb, List.sum_cons]
      have hdrop : (true :: rest).drop (acc + 1 + ((geomGapsAux_gb 0 rest).take m).sum - acc) =
          rest.drop (((geomGapsAux_gb 0 rest).take m).sum) := by
        rw [show acc + 1 + ((geomGapsAux_gb 0 rest).take m).sum - acc =
          ((geomGapsAux_gb 0 rest).take m).sum + 1 by omega, List.drop_succ_cons]
      rw [hdrop, show acc + 1 - 1 = acc by omega, List.append_assoc, List.cons_append]
      constructor
      · congr 1; simpa using ih.1
      · intro _; omega
  | acc, false :: rest, 0, _, hacc0 => by
      have ha0 : acc = 0 := hacc0 rfl
      subst ha0; simp [geomGapsAux_gb, encodeGaps_gb]
  | acc, false :: rest, m + 1, hm, _ => by
      simp at hm
      have ih := encodeGaps_geomGaps_take_append_drop_gb (acc + 1) rest (m + 1) hm (fun h => absurd h (Nat.succ_ne_zero m))
      have hge := ih.2 (by omega)
      simp only [geomGapsAux_gb]
      have hrep : List.replicate acc false ++ false :: rest = List.replicate (acc + 1) false ++ rest := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      have hdrop : (false :: rest).drop (((geomGapsAux_gb (acc + 1) rest).take (m + 1)).sum - acc) =
          rest.drop (((geomGapsAux_gb (acc + 1) rest).take (m + 1)).sum - (acc + 1)) := by
        rw [show ((geomGapsAux_gb (acc + 1) rest).take (m + 1)).sum - acc =
          (((geomGapsAux_gb (acc + 1) rest).take (m + 1)).sum - (acc + 1)) + 1 by omega, List.drop_succ_cons]
      rw [hrep, hdrop]
      exact ⟨ih.1, fun _ => by omega⟩

private theorem geomGaps_take_prefix_eq_gb (bs : List Bool) {m : ℕ} (hm : m ≤ bs.count true) :
    bs = encodeGaps_gb ((geomGaps_gb bs).take m) ++ bs.drop (((geomGaps_gb bs).take m).sum) := by
  have h := (encodeGaps_geomGaps_take_append_drop_gb 0 bs m hm (fun _ => rfl)).1
  simpa [geomGaps_gb] using h

private theorem count_true_take_encodeGaps_gb :
    ∀ (gs : List ℕ) (tail : List Bool) (j : ℕ),
      (∀ g ∈ gs, 1 ≤ g) → j ≤ gs.length →
      ((encodeGaps_gb gs ++ tail).take ((gs.take j).sum)).count true = j
  | [], _, j, _, hj => by
      have hj0 : j = 0 := by simpa using hj
      subst hj0; simp
  | g :: rest, tail, 0, _, _ => by simp
  | g :: rest, tail, j + 1, hpos, hj => by
      have hg1 : 1 ≤ g := hpos g (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem g hx)
      simp only [encodeGaps_gb, List.take_succ_cons, List.sum_cons, List.append_assoc, List.cons_append]
      have hlen1 : (List.replicate (g - 1) false ++ [true]).length = g := by simp; omega
      have hrew : List.replicate (g - 1) false ++ true :: (encodeGaps_gb rest ++ tail) =
          (List.replicate (g - 1) false ++ [true]) ++ (encodeGaps_gb rest ++ tail) := by
        simp [List.append_assoc]
      rw [hrew, List.take_append, List.take_of_length_le (by omega), hlen1, Nat.add_sub_cancel_left,
        List.count_append, List.count_append, List.count_replicate, List.count_singleton]
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, Bool.false_eq_true, zero_add]
      rw [count_true_take_encodeGaps_gb rest tail j hrest (by simp at hj; omega)]; omega

private theorem count_true_take_between_gaps_gb (bs : List Bool) {m j k : ℕ}
    (hm : m ≤ bs.count true) (hj : j < m)
    (hlo : ((geomGaps_gb bs).take j).sum ≤ k)
    (hhi : k < ((geomGaps_gb bs).take (j + 1)).sum) :
    (bs.take k).count true = j := by
  set gs : List ℕ := (geomGaps_gb bs).take m
  have hgs_len : gs.length = m := by
    rw [List.length_take, geomGaps_length_gb, Nat.min_eq_left hm]
  have hgs_pos : ∀ g ∈ gs, 1 ≤ g := fun g hg =>
    geomGapsAux_pos_gb 0 bs g (List.mem_of_mem_take hg)
  have htake_j : gs.take j = (geomGaps_gb bs).take j := by
    dsimp only [gs]; rw [List.take_take, Nat.min_eq_left (by omega)]
  have htake_j1 : gs.take (j + 1) = (geomGaps_gb bs).take (j + 1) := by
    dsimp only [gs]; rw [List.take_take, Nat.min_eq_left (by omega)]
  have hbs_eq : bs = encodeGaps_gb gs ++ bs.drop gs.sum := geomGaps_take_prefix_eq_gb bs hm
  have hsplit_gs : gs = gs.take j ++ gs[j]'(by omega) :: gs.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j gs]
    congr 1
    exact (List.cons_getElem_drop_succ (h := by omega)).symm
  have hpos_j : 1 ≤ gs[j]'(by omega) := hgs_pos _ (List.getElem_mem _)
  have htake_j1_eq : (gs.take (j + 1)).sum = (gs.take j).sum + gs[j]'(by omega) := by
    rw [List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton]
  have hpos_pre : ∀ g ∈ gs.take j, 1 ≤ g := fun g hg => hgs_pos g (List.mem_of_mem_take hg)
  have hlen_pre : (encodeGaps_gb (gs.take j)).length = (gs.take j).sum :=
    encodeGaps_length_gb _ hpos_pre
  have henc_append : ∀ l₁ l₂ : List ℕ, encodeGaps_gb (l₁ ++ l₂) = encodeGaps_gb l₁ ++ encodeGaps_gb l₂ := by
    intro l₁; induction l₁ with
    | nil => intro _; simp [encodeGaps_gb]
    | cons a as ih => intro l₂; simp [encodeGaps_gb, ih l₂, List.append_assoc]
  have hbs_split : bs = encodeGaps_gb (gs.take j) ++
      (List.replicate (gs[j]'(by omega) - 1) false ++ (true :: (encodeGaps_gb (gs.drop (j + 1)) ++ bs.drop gs.sum))) := by
    conv_lhs => rw [hbs_eq]
    have henc_split : encodeGaps_gb gs =
        encodeGaps_gb (gs.take j) ++ (List.replicate (gs[j]'(by omega) - 1) false ++ true :: encodeGaps_gb (gs.drop (j + 1))) := by
      conv_lhs => rw [hsplit_gs]
      rw [henc_append, encodeGaps_gb]
    rw [henc_split, List.append_assoc, List.append_assoc, List.cons_append]
  rw [← htake_j] at hlo
  rw [← htake_j1, htake_j1_eq] at hhi
  have hk_sub_le : k - (gs.take j).sum ≤ gs[j]'(by omega) - 1 := by omega
  conv_lhs => rw [hbs_split]
  rw [List.take_append, List.take_of_length_le (by omega), hlen_pre,
    List.take_append_of_le_length (by simp; omega), List.take_replicate,
    List.count_append, List.count_replicate]
  simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero]
  have hcnt := count_true_take_encodeGaps_gb (gs.take j) [] j hpos_pre (by rw [List.length_take]; omega)
  simp only [List.append_nil, List.take_take, min_self] at hcnt
  rwa [List.take_of_length_le (by rw [hlen_pre])] at hcnt

private theorem ssrwPos_eq_two_mul_count_true_sub_gb {L : ℕ} (w : Fin L → Bool) {k : ℕ} (hk : k ≤ L) :
    ssrwPos k w = 2 * (((List.ofFn w).take k).count true : ℤ) - (k : ℤ) := by
  induction k with
  | zero => simp [ssrwPos_zero]
  | succ k ih =>
      have hkL : k < L := by omega
      rw [ssrwPos_succ hkL w, ih (by omega)]
      have htake : (List.ofFn w).take (k + 1) = (List.ofFn w).take k ++ [w ⟨k, hkL⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      rw [htake, List.count_append, List.count_singleton]
      cases hwk : w ⟨k, hkL⟩ <;> simp [ssrwStep] <;> ring

private theorem ssrwProb_count_true_lt_le_gb {m : ℕ} (hm : 1 ≤ m) :
    ssrwProb (4 * m) (fun w => (List.ofFn w).count true < m) ≤ Real.exp (-(m : ℝ) / 2) := by
  have hsub : ssrwProb (4 * m) (fun w => (List.ofFn w).count true < m) ≤
      ssrwProb (4 * m) (fun w => (2 * (m : ℝ)) ≤ (ssrwPos (4 * m) w : ℝ)) := by
    rw [← ssrwProb_neg (N := 4 * m) (E := fun w => (2 * (m : ℝ)) ≤ (ssrwPos (4 * m) w : ℝ))]
    apply ssrwProb_mono; intro w hw
    rw [ssrwPos_neg, Int.cast_neg, ssrwPos_eq_two_mul_count_true_sub_gb w le_rfl]
    have htake : (List.ofFn w).take (4 * m) = List.ofFn w := List.take_of_length_le (by simp)
    rw [htake]
    have hcnt : ((List.ofFn w).count true : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hw
    push_cast; linarith only [hcnt]
  have h1 := ssrw_hoeffding_one_sided (N := 4 * m) (by omega) (lam := 2 * (m : ℝ)) (by positivity)
  have hratio : -((2 * (m : ℝ)) ^ 2 / (2 * ((4 * m : ℕ) : ℝ))) = -(m : ℝ) / 2 := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hm_ne]; ring
  rw [hratio] at h1
  exact le_trans hsub h1

private theorem card_fin_ofFn_prefix_gb {L : ℕ} (p : List Bool) (hp : p.length ≤ L) :
    ((Finset.univ : Finset (Fin L → Bool)).filter (fun w => (List.ofFn w).take p.length = p)).card =
      2 ^ (L - p.length) := by
  set S : ℕ := p.length
  let e : (Fin (L - S) → Bool) → (Fin L → Bool) := fun tail i =>
    if hi : i.val < S then p[i.val]'(by omega) else tail ⟨i.val - S, by have := i.isLt; omega⟩
  have he_mem : ∀ tail, (List.ofFn (e tail)).take S = p := by
    intro tail
    apply List.ext_getElem
    · simp [S, Nat.min_eq_left hp]
    · intro i h1 h2
      have hiS : i < S := by simp [S, Nat.min_eq_left hp] at h1; exact h1
      simp [e, hiS]
  have he_inj : Function.Injective e := by
    intro t₁ t₂ heq
    funext j
    have hjL : S + j.val < L := by have := j.isLt; omega
    have hnot : ¬ S + j.val < S := by omega
    have h := congrFun heq ⟨S + j.val, hjL⟩
    simp only [e, hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at h
    exact h
  have hbij : ((Finset.univ : Finset (Fin L → Bool)).filter (fun w => (List.ofFn w).take S = p)).card =
      (Finset.univ : Finset (Fin (L - S) → Bool)).card := by
    symm; refine Finset.card_bij (fun tail _ => e tail) ?_ ?_ ?_
    · intro tail _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_mem tail⟩
    · intro t₁ _ t₂ _ h; exact he_inj h
    · intro w hw
      have htake : (List.ofFn w).take S = p := (Finset.mem_filter.mp hw).2
      refine ⟨fun j => w ⟨S + j.val, by have := j.isLt; omega⟩, Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i.val < S
      · simp only [e, hi, ↓reduceDIte]
        have hget : ((List.ofFn w).take S)[i.val]'(by simp [Nat.min_eq_left hp]; exact hi) =
            p[i.val]'(by omega) := by congr 1
        simpa [List.getElem_take] using hget.symm
      · simp only [e, hi, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Exact Coin-Flip Waiting-Time Identity**:
For every `m ≥ 1`, `L : ℕ`, and tuple predicate `P : List ℕ → Prop`,
`syrTupleLawTrunc m P (L + 1) = ssrwProb L (m ≤ (List.ofFn w).count true ∧ P ((geomGaps (List.ofFn w)).take m))`. -/
private theorem syrTupleLawTrunc_eq_ssrwProb_geomGaps_gb {m : ℕ} (hm : 1 ≤ m) (L : ℕ) (P : List ℕ → Prop) :
    syrTupleLawTrunc m P (L + 1) =
      ssrwProb L (fun w => m ≤ (List.ofFn w).count true ∧ P ((geomGaps_gb (List.ofFn w)).take m)) := by
  have hm0 : m ≠ 0 := by omega
  unfold syrTupleLawTrunc; simp only [hm0, ↓reduceIte]
  -- Partition `w` satisfying the RHS by `(S, gs)` where `S = gs.sum ≤ L` and `gs = (geomGaps (List.ofFn w)).take m`!
  set Good : Finset (Fin L → Bool) :=
    (Finset.univ : Finset (Fin L → Bool)).filter (fun w =>
      m ≤ (List.ofFn w).count true ∧ P ((geomGaps_gb (List.ofFn w)).take m))
  have hsum_card : (Good.card : ℝ) =
      ∑ S ∈ Finset.range (L + 1),
        ∑ _u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
            (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
          ((2 : ℝ) ^ (L - S)) := by
    -- Partition `Good` by `S = ((geomGaps_gb (List.ofFn w)).take m).sum ∈ Finset.range (L + 1)`!
    have hmem_S : ∀ w ∈ Good, ((geomGaps_gb (List.ofFn w)).take m).sum ∈ Finset.range (L + 1) := by
      intro w hw
      rw [Finset.mem_range]
      have h1 : ((geomGaps_gb (List.ofFn w)).take m).sum ≤ (geomGaps_gb (List.ofFn w)).sum :=
        list_sum_take_le_gb _ _
      have h2 := geomGapsAux_sum_le_gb 0 (List.ofFn w)
      simp only [zero_add, List.length_ofFn] at h2
      dsimp only [geomGaps_gb] at h1 ⊢; omega
    have hcard_nat : Good.card =
        ∑ S ∈ Finset.range (L + 1),
          (Good.filter (fun w => ((geomGaps_gb (List.ofFn w)).take m).sum = S)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun w => ((geomGaps_gb (List.ofFn w)).take m).sum) hmem_S]
    rw [hcard_nat, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro S hS
    have hSL : S ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hS)
    set U_S : Finset (Fin m → Fin S) :=
      (Finset.univ : Finset (Fin m → Fin S)).filter
        (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1)))
    have hfiber_nat : (Good.filter (fun w => ((geomGaps_gb (List.ofFn w)).take m).sum = S)).card =
        ∑ _u ∈ U_S, 2 ^ (L - S) := by
      -- Map each `w ∈ Good_S` to `u_w : Fin m → Fin S` with `u_w i = gs[i] - 1`!
      set Good_S : Finset (Fin L → Bool) := Good.filter (fun w => ((geomGaps_gb (List.ofFn w)).take m).sum = S)
      by_cases hS0 : S = 0
      · subst hS0
        have hG0 : Good_S = ∅ := by
          ext w; simp only [Good_S, Good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hcnt, _⟩, hsum0⟩
          set gs := (geomGaps_gb (List.ofFn w)).take m
          have hlen : gs.length = m := by rw [List.length_take, geomGaps_length_gb, Nat.min_eq_left hcnt]
          have hpos0 : 1 ≤ gs[0]'(by omega) := geomGapsAux_pos_gb 0 _ _ (List.mem_of_mem_take (List.getElem_mem _))
          have hle_sum : gs[0]'(by omega) ≤ gs.sum := List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.getElem_mem _)
          omega
        have hU0 : U_S = ∅ := by
          ext u; simp only [U_S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact fun _ => absurd (u ⟨0, by omega⟩).isLt (by omega)
        rw [hG0, hU0]; simp
      · have hSpos : 0 < S := Nat.pos_of_ne_zero hS0
        let toU : (Fin L → Bool) → (Fin m → Fin S) := fun w i =>
          if h1 : i.val < ((geomGaps_gb (List.ofFn w)).take m).length then
            if h2 : ((geomGaps_gb (List.ofFn w)).take m)[i.val]'h1 - 1 < S then
              ⟨((geomGaps_gb (List.ofFn w)).take m)[i.val]'h1 - 1, h2⟩
            else ⟨0, hSpos⟩
          else ⟨0, hSpos⟩
        have htoU_val : ∀ w (hw : w ∈ Good_S), ∀ i : Fin m,
            ((toU w i).val + 1) = ((geomGaps_gb (List.ofFn w)).take m)[i.val]'(by
              have hcnt := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.1
              rw [List.length_take, geomGaps_length_gb, Nat.min_eq_left hcnt]; exact i.isLt) := by
          intro w hw i
          rcases Finset.mem_filter.mp hw with ⟨hwG, hsumS⟩
          have hcnt := (Finset.mem_filter.mp hwG).2.1
          set gs := (geomGaps_gb (List.ofFn w)).take m
          have hlen : gs.length = m := by rw [List.length_take, geomGaps_length_gb, Nat.min_eq_left hcnt]
          have hi_lt : i.val < gs.length := by omega
          have hpos_i : 1 ≤ gs[i.val]'hi_lt := geomGapsAux_pos_gb 0 _ _ (List.mem_of_mem_take (List.getElem_mem hi_lt))
          have hle_sum : gs[i.val]'hi_lt ≤ S := by
            rw [← hsumS]; exact List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.getElem_mem hi_lt)
          have hsub_lt : gs[i.val]'hi_lt - 1 < S := by omega
          dsimp only [toU]; dsimp only [gs] at hi_lt hsub_lt hpos_i; simp only [hi_lt, hsub_lt, ↓reduceDIte]; omega
        have htoU_ofFn : ∀ w ∈ Good_S,
            List.ofFn (fun i : Fin m => (toU w i).val + 1) = (geomGaps_gb (List.ofFn w)).take m := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwG, _⟩
          have hcnt := (Finset.mem_filter.mp hwG).2.1
          apply List.ext_getElem
          · rw [List.length_ofFn, List.length_take, geomGaps_length_gb, Nat.min_eq_left hcnt]
          · intro i h1 h2
            rw [List.length_ofFn] at h1
            simp only [List.getElem_ofFn]; exact htoU_val w hw ⟨i, h1⟩
        have hsum_ofFn_all : ∀ (k : ℕ) (f : Fin k → ℕ), ∑ i : Fin k, f i = (List.ofFn f).sum := by
          intro k; induction k with
          | zero => intro _; simp
          | succ k ih => intro f; rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]
        have htoU_mem : ∀ w ∈ Good_S, toU w ∈ U_S := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwG, hsumS⟩
          have hP := (Finset.mem_filter.mp hwG).2.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [hsum_ofFn_all m (fun i : Fin m => (toU w i).val + 1), htoU_ofFn w hw, hsumS]
          · rw [htoU_ofFn w hw]; exact hP
        rw [Finset.card_eq_sum_card_fiberwise htoU_mem]
        apply Finset.sum_congr rfl; intro u hu
        rcases Finset.mem_filter.mp hu with ⟨_, hu_sum, hu_P⟩
        set gs_u : List ℕ := List.ofFn (fun i : Fin m => (u i).val + 1)
        have hgs_u_pos : ∀ g ∈ gs_u, 1 ≤ g := by
          intro g hg; rcases List.mem_ofFn.mp hg with ⟨i, rfl⟩; omega
        have hgs_u_sum : gs_u.sum = S := by
          dsimp only [gs_u]; rw [← hsum_ofFn_all m, hu_sum]
        have hgs_u_len : gs_u.length = m := List.length_ofFn
        have henc_len : (encodeGaps_gb gs_u).length = S := by
          rw [encodeGaps_length_gb gs_u hgs_u_pos, hgs_u_sum]
        have hfiber_eq : Good_S.filter (fun w => toU w = u) =
            (Finset.univ : Finset (Fin L → Bool)).filter (fun w => (List.ofFn w).take (encodeGaps_gb gs_u).length = encodeGaps_gb gs_u) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hw, rfl⟩
            have hwG := (Finset.mem_filter.mp hw).1
            have hcnt := (Finset.mem_filter.mp hwG).2.1
            have hgs_eq : (geomGaps_gb (List.ofFn w)).take m = gs_u := (htoU_ofFn w hw).symm
            have hpref := geomGaps_take_prefix_eq_gb (List.ofFn w) hcnt
            rw [hgs_eq] at hpref
            conv_lhs => rw [hpref]
            rw [List.take_left]
          · intro htake
            have hbs : List.ofFn w = encodeGaps_gb gs_u ++ (List.ofFn w).drop S := by
              conv_lhs => rw [← List.take_append_drop S (List.ofFn w)]
              rw [← henc_len, htake, henc_len]
            have hgaps : geomGaps_gb (List.ofFn w) = gs_u ++ geomGaps_gb ((List.ofFn w).drop S) := by
              conv_lhs => rw [hbs]
              exact geomGaps_encodeGaps_append_gb gs_u _ hgs_u_pos
            have htake_m : (geomGaps_gb (List.ofFn w)).take m = gs_u := by
              rw [hgaps, ← hgs_u_len, List.take_left]
            have hcnt : m ≤ (List.ofFn w).count true := by
              rw [← geomGaps_length_gb, hgaps, List.length_append, hgs_u_len]; omega
            have hw_in : w ∈ Good_S := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcnt, ?_⟩, ?_⟩
              · rw [htake_m]; exact hu_P
              · rw [htake_m, hgs_u_sum]
            refine ⟨hw_in, ?_⟩
            funext i; apply Fin.ext
            have hv := htoU_val w hw_in i
            have hgi : ((geomGaps_gb (List.ofFn w)).take m)[i.val]'(by rw [htake_m, hgs_u_len]; exact i.isLt) = (u i).val + 1 := by
              simp only [htake_m, gs_u, List.getElem_ofFn]
            omega
        rw [hfiber_eq, card_fin_ofFn_prefix_gb (encodeGaps_gb gs_u) (by omega), henc_len]
    rw [hfiber_nat, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro _ _; push_cast; rfl
  have hssrw_eq : ssrwProb L (fun w => m ≤ (List.ofFn w).count true ∧ P ((geomGaps_gb (List.ofFn w)).take m)) =
      (Good.card : ℝ) / (2 : ℝ) ^ L := by
    unfold ssrwProb; congr 3; ext w; simp [Good]
  rw [hssrw_eq, hsum_card, Finset.sum_div]
  apply Finset.sum_congr rfl; intro S hS
  have hSL : S ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hS)
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro _ _
  rw [one_div, inv_pow, ← one_div, div_eq_div_iff (by positivity) (by positivity)]
  rw [one_mul, ← pow_add, Nat.sub_add_cancel hSL]

private theorem syrTupleLaw_sub_trunc_le_gb {m : ℕ} (hm : 1 ≤ m) (P : List ℕ → Prop) :
    syrTupleLaw m P - syrTupleLawTrunc m P (4 * m + 1) ≤ Real.exp (-(m : ℝ) / 2) := by
  have hhoeff := ssrwProb_count_true_lt_le_gb hm
  -- Show `syrTupleLawTrunc m P L ≤ syrTupleLawTrunc m P (4 * m + 1) + ssrwProb (4 * m) (count true < m)` for ALL `L`!
  have hle_all : ∀ L : ℕ, syrTupleLawTrunc m P L ≤
      syrTupleLawTrunc m P (4 * m + 1) + ssrwProb (4 * m) (fun w₀ => (List.ofFn w₀).count true < m) := by
    intro L
    by_cases hL : L ≤ 4 * m + 1
    · have hmono : syrTupleLawTrunc m P L ≤ syrTupleLawTrunc m P (4 * m + 1) := by
        unfold syrTupleLawTrunc; simp only [show m ≠ 0 by omega, ↓reduceIte]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hL)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      linarith only [hmono, ssrwProb_nonneg (4 * m) (fun w₀ => (List.ofFn w₀).count true < m)]
    · have hLge : 4 * m + 1 ≤ L := by omega
      set M : ℕ := L - 1
      have hLM : L = M + 1 := by omega
      have h4m_le_M : 4 * m ≤ M := by omega
      rw [hLM, syrTupleLawTrunc_eq_ssrwProb_geomGaps_gb hm M P,
        syrTupleLawTrunc_eq_ssrwProb_geomGaps_gb hm (4 * m) P]
      rw [ssrwProb_proj_prefix_gb h4m_le_M (fun w₀ => m ≤ (List.ofFn w₀).count true ∧ P ((geomGaps_gb (List.ofFn w₀)).take m)),
        ssrwProb_proj_prefix_gb h4m_le_M (fun w₀ => (List.ofFn w₀).count true < m)]
      refine le_trans (ssrwProb_mono M ?_) (ssrwProb_union_le M _ _)
      intro w ⟨hcnt_w, hPw⟩
      set w₀ : Fin (4 * m) → Bool := fun i => w ⟨i.val, lt_of_lt_of_le i.isLt h4m_le_M⟩
      by_cases hcnt₀ : (List.ofFn w₀).count true < m
      · exact Or.inr hcnt₀
      · left; have hge₀ : m ≤ (List.ofFn w₀).count true := not_lt.mp hcnt₀
        refine ⟨hge₀, ?_⟩
        -- Since `w₀` is the length-`4 * m` prefix of `w` and already has `≥ m` trues, the first `m` gaps agree!
        have hpref_w : List.ofFn w = List.ofFn w₀ ++ (List.ofFn w).drop (4 * m) := by
          conv_lhs => rw [← List.take_append_drop (4 * m) (List.ofFn w)]
          congr 1; apply List.ext_getElem
          · simp [Nat.min_eq_left h4m_le_M]
          · intro i h1 h2; simp [w₀]
        have htake_eq : (geomGaps_gb (List.ofFn w)).take m = (geomGaps_gb (List.ofFn w₀)).take m := by
          set gs₀ := (geomGaps_gb (List.ofFn w₀)).take m
          have hgs₀_pos : ∀ g ∈ gs₀, 1 ≤ g := fun g hg => geomGapsAux_pos_gb 0 _ g (List.mem_of_mem_take hg)
          have hgs₀_len : gs₀.length = m := by rw [List.length_take, geomGaps_length_gb, Nat.min_eq_left hge₀]
          have hw₀_eq := geomGaps_take_prefix_eq_gb (List.ofFn w₀) hge₀
          rw [hpref_w, hw₀_eq, List.append_assoc, geomGaps_encodeGaps_append_gb gs₀ _ hgs₀_pos,
            List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        rwa [← htake_eq]
  have hsup : syrTupleLaw m P ≤
      syrTupleLawTrunc m P (4 * m + 1) + ssrwProb (4 * m) (fun w₀ => (List.ofFn w₀).count true < m) := by
    unfold syrTupleLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩; exact hle_all L
  linarith only [hsup, hhoeff]

/-- **Theorem 1.5 (`syrTupleLaw_gamblers_ruin_bounds`) — Exact Quantitative Gambler's Ruin on `syrTupleLaw m`**:
For every `m ≥ 1` and integers `A ≥ 1, B ≥ 1`, letting `HitsTop gs` be the event that the Syracuse
walk `2 j - (gs.take j).sum` hits `+B` before `-A` within `m` steps:
- `A / (A + B) - (A + B)^2 / m - exp(-m / 2) ≤ syrTupleLaw m HitsTop`, and
- `syrTupleLaw m HitsTop ≤ (A + 1) / (A + 1 + B) + (A + 1 + B)^2 / (4 * m) + exp(-m / 2)`. -/
theorem syrTupleLaw_gamblers_ruin_bounds {m : ℕ} (hm : 1 ≤ m) {A B : ℤ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    let HitsTop : List ℕ → Prop := fun gs =>
      ∃ k ≤ m, B ≤ 2 * (k : ℤ) - ((gs.take k).sum : ℤ) ∧
        ∀ j < k, -A < 2 * (j : ℤ) - ((gs.take j).sum : ℤ)
    (A : ℝ) / ((A : ℝ) + (B : ℝ)) - ((A + B : ℝ) ^ 2) / (m : ℝ) - Real.exp (-(m : ℝ) / 2) ≤
        syrTupleLaw m HitsTop ∧
    syrTupleLaw m HitsTop ≤
        ((A : ℝ) + 1) / (((A : ℝ) + 1) + (B : ℝ)) + (((A + 1 + B : ℤ) : ℝ) ^ 2) / ((4 * m : ℕ) : ℝ) +
          Real.exp (-(m : ℝ) / 2) := by
  intro HitsTop
  have hhoeff := ssrwProb_count_true_lt_le_gb hm
  -- Key deterministic identities connecting `ssrwPos` and `geomGaps_gb (List.ofFn w)` when `m ≤ count true`!
  have hgap_pos_at_tj : ∀ (w : Fin (4 * m) → Bool), m ≤ (List.ofFn w).count true →
      ∀ j ≤ m,
        let tj := (((geomGaps_gb (List.ofFn w)).take m).take j).sum
        tj ≤ 4 * m ∧ ssrwPos tj w = 2 * (j : ℤ) - (tj : ℤ) := by
    intro w hcnt j hj
    set gs := (geomGaps_gb (List.ofFn w)).take m
    have htake_j : gs.take j = (geomGaps_gb (List.ofFn w)).take j := by
      dsimp only [gs]; rw [List.take_take, Nat.min_eq_left hj]
    have htj_le : (gs.take j).sum ≤ 4 * m := by
      have h1 : (gs.take j).sum ≤ (geomGaps_gb (List.ofFn w)).sum := by
        rw [htake_j]; exact list_sum_take_le_gb _ _
      have h2 := geomGapsAux_sum_le_gb 0 (List.ofFn w)
      simp only [zero_add, List.length_ofFn] at h2; dsimp only [geomGaps_gb] at h1; omega
    refine ⟨htj_le, ?_⟩
    rw [ssrwPos_eq_two_mul_count_true_sub_gb w htj_le]
    have hgs_pos : ∀ g ∈ gs, 1 ≤ g := fun g hg => geomGapsAux_pos_gb 0 _ g (List.mem_of_mem_take hg)
    have hgs_len : gs.length = m := by rw [List.length_take, geomGaps_length_gb, Nat.min_eq_left hcnt]
    have hw_eq := geomGaps_take_prefix_eq_gb (List.ofFn w) hcnt
    have hcnt_j : ((List.ofFn w).take (gs.take j).sum).count true = j := by
      conv_lhs => rw [hw_eq]
      exact count_true_take_encodeGaps_gb gs _ j hgs_pos (by omega)
    rw [hcnt_j]
  -- Helper: `t_m ≥ m`!
  have htm_ge_m : ∀ (w : Fin (4 * m) → Bool), m ≤ (List.ofFn w).count true →
      m ≤ ((geomGaps_gb (List.ofFn w)).take m).sum := by
    intro w hcnt
    set gs := (geomGaps_gb (List.ofFn w)).take m
    have hlen : gs.length = m := by rw [List.length_take, geomGaps_length_gb, Nat.min_eq_left hcnt]
    have hpos : ∀ g ∈ gs, 1 ≤ g := fun g hg => geomGapsAux_pos_gb 0 _ g (List.mem_of_mem_take hg)
    have hsum_ge_len : ∀ l : List ℕ, (∀ g ∈ l, 1 ≤ g) → l.length ≤ l.sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a as ih =>
          intro hp; simp only [List.length_cons, List.sum_cons]
          have := hp a (List.mem_cons_self ..); have := ih (fun x hx => hp x (List.mem_cons_of_mem a hx)); omega
    rw [← hlen]; exact hsum_ge_len gs hpos
  -- Helper: `t_j` strictly increases with `j`!
  have htj_strict : ∀ (w : Fin (4 * m) → Bool), m ≤ (List.ofFn w).count true →
      ∀ j < m, ((geomGaps_gb (List.ofFn w)).take j).sum < ((geomGaps_gb (List.ofFn w)).take (j + 1)).sum := by
    intro w hcnt j hj
    have hlen : (geomGaps_gb (List.ofFn w)).length = (List.ofFn w).count true := geomGaps_length_gb _
    have hj_lt : j < (geomGaps_gb (List.ofFn w)).length := by omega
    rw [List.take_succ_eq_append_getElem hj_lt, List.sum_append, List.sum_singleton]
    have hpos := geomGapsAux_pos_gb 0 (List.ofFn w) ((geomGaps_gb (List.ofFn w))[j]'hj_lt) (List.getElem_mem hj_lt)
    omega
  constructor
  · -- LOWER BOUND!
    have htrunc_le_law : syrTupleLawTrunc m HitsTop (4 * m + 1) ≤ syrTupleLaw m HitsTop := by
      unfold syrTupleLaw
      refine le_csSup ?_ ⟨4 * m + 1, rfl⟩
      refine ⟨1, ?_⟩; rintro _ ⟨L, rfl⟩
      exact le_trans (by
        unfold syrTupleLawTrunc; simp only [show m ≠ 0 by omega, ↓reduceIte]
        have : syrTupleLawTrunc m HitsTop L ≤ 1 := by
          cases L with
          | zero => simp [syrTupleLawTrunc]
          | succ L' => rw [syrTupleLawTrunc_eq_ssrwProb_geomGaps_gb hm L' HitsTop]; exact ssrwProb_le_one L' _
        simpa [syrTupleLawTrunc, show m ≠ 0 by omega] using this) le_rfl
    rw [syrTupleLawTrunc_eq_ssrwProb_geomGaps_gb hm (4 * m) HitsTop] at htrunc_le_law
    -- Lift `ssrwProb m (ssrwHitsTopBeforeBot m A B)` to `Fin (4 * m) → Bool`!
    have hproj_eq : ssrwProb m (ssrwHitsTopBeforeBot m A B) =
        ssrwProb (4 * m) (fun w => ssrwHitsTopBeforeBot m A B (fun i => w ⟨i.val, by have := i.isLt; omega⟩)) :=
      ssrwProb_proj_prefix_gb (show m ≤ 4 * m by omega) (ssrwHitsTopBeforeBot m A B)
    have hdet_lo : ssrwProb (4 * m) (fun w => ssrwHitsTopBeforeBot m A B (fun i => w ⟨i.val, by have := i.isLt; omega⟩)) ≤
        ssrwProb (4 * m) (fun w => m ≤ (List.ofFn w).count true ∧ HitsTop ((geomGaps_gb (List.ofFn w)).take m)) +
        ssrwProb (4 * m) (fun w => (List.ofFn w).count true < m) := by
      refine le_trans (ssrwProb_mono (4 * m) ?_) (ssrwProb_union_le (4 * m) _ _)
      intro w hw_top
      by_cases hcnt : (List.ofFn w).count true < m
      · exact Or.inr hcnt
      · left; have hge : m ≤ (List.ofFn w).count true := not_lt.mp hcnt
        refine ⟨hge, ?_⟩
        -- Extract the FIRST time `k₀ ≤ m` with `B ≤ ssrwPos k₀ w`!
        have hpos_proj : ∀ k ≤ m, ssrwPos k (fun i : Fin m => w ⟨i.val, by have := i.isLt; omega⟩) = ssrwPos k w := by
          intro k hk; unfold ssrwPos
          refine Finset.sum_nbij (fun i => ⟨i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
          · intro j hj
            have hjk : j.val < k := (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, Fin.ext rfl⟩
          · intro i _; rfl
        have hexB : ∃ k ≤ m, B ≤ ssrwPos k w := by
          rcases hw_top with ⟨k, hkm, hkB, _⟩; exact ⟨k, hkm, by rwa [← hpos_proj k hkm]⟩
        set k₀ : ℕ := Nat.find hexB
        have hk₀_le : k₀ ≤ m := (Nat.find_spec hexB).1
        have hk₀_B : B ≤ ssrwPos k₀ w := (Nat.find_spec hexB).2
        have hk₀_pos : 1 ≤ k₀ := by
          by_contra h0; have h0' : k₀ = 0 := by omega
          rw [h0', ssrwPos_zero] at hk₀_B; omega
        have hk₀_prev : ssrwPos (k₀ - 1) w < B := by
          have hnot := Nat.find_min hexB (show k₀ - 1 < k₀ by omega)
          push Not at hnot; exact hnot (by omega)
        have hbefore_A : ∀ s < k₀, -A < ssrwPos s w := by
          rcases hw_top with ⟨k, hkm, hkB, hkA⟩
          have hk₀_le_k : k₀ ≤ k := Nat.find_min' hexB ⟨hkm, by rwa [← hpos_proj k hkm]⟩
          intro s hs
          have hsm : s ≤ m := by omega
          rw [← hpos_proj s hsm]; exact hkA s (lt_of_lt_of_le hs hk₀_le_k)
        -- Step `k₀ - 1 → k₀` increased `ssrwPos`, so `w (k₀ - 1) = true`, and `k₀ = t_j` for `j = ((List.ofFn w).take k₀).count true ≤ m`!
        have hw_true : w ⟨k₀ - 1, by omega⟩ = true := by
          have hstep := ssrwPos_succ (show k₀ - 1 < 4 * m by omega) w
          rw [Nat.sub_add_cancel hk₀_pos] at hstep
          cases hbit : w ⟨k₀ - 1, by omega⟩
          · rw [hbit] at hstep; simp [ssrwStep] at hstep; omega
          · rfl
        -- Bracket `k₀ ≤ m ≤ t_m` into `t_j ≤ k₀ < t_{j+1}` (or `k₀ = t_m`): in `[t_j, t_{j+1})`, `ssrwPos k₀ ≤ ssrwPos t_j`, so `k₀ = t_j`!
        have hk₀_le_tm : k₀ ≤ ((geomGaps_gb (List.ofFn w)).take m).sum := le_trans hk₀_le (htm_ge_m w hge)
        -- Find `j ≤ m` with `t_j = k₀`!
        have hex_j : ∃ j ≤ m, ((geomGaps_gb (List.ofFn w)).take j).sum = k₀ := by
          -- By induction on `m`, any `k₀ ≤ t_m` with `t_j` strictly increasing either equals `t_m` or lies in `[t_j, t_{j+1})`!
          have hbr : ∀ r ≤ m, k₀ ≤ ((geomGaps_gb (List.ofFn w)).take r).sum →
              ∃ j ≤ r, ((geomGaps_gb (List.ofFn w)).take j).sum = k₀ ∨
                (j < r ∧ ((geomGaps_gb (List.ofFn w)).take j).sum < k₀ ∧
                  k₀ < ((geomGaps_gb (List.ofFn w)).take (j + 1)).sum) := by
            intro r; induction r with
            | zero => intro _ hle; exact ⟨0, le_rfl, Or.inl (by simp at hle ⊢; omega)⟩
            | succ r ih =>
                intro hr hle
                by_cases hle' : k₀ ≤ ((geomGaps_gb (List.ofFn w)).take r).sum
                · rcases ih (by omega) hle' with ⟨j, hjr, hcase⟩
                  exact ⟨j, by omega, hcase.imp id fun ⟨h1, h2, h3⟩ => ⟨by omega, h2, h3⟩⟩
                · by_cases heq : k₀ = ((geomGaps_gb (List.ofFn w)).take (r + 1)).sum
                  · exact ⟨r + 1, le_rfl, Or.inl heq.symm⟩
                  · exact ⟨r, by omega, Or.inr ⟨by omega, not_le.mp hle', by omega⟩⟩
          rcases hbr m le_rfl hk₀_le_tm with ⟨j, hjm, heq | ⟨hjlt, hgt, hlt⟩⟩
          · exact ⟨j, hjm, heq⟩
          · -- Contradiction: `t_j < k₀ < t_{j+1}` implies `ssrwPos k₀ w < ssrwPos t_j w` (contradicting minimality of `k₀`!)
            exfalso
            have hcnt_k := count_true_take_between_gaps_gb (List.ofFn w) hge hjlt (le_of_lt hgt) hlt
            have hpos_k : ssrwPos k₀ w = 2 * (j : ℤ) - (k₀ : ℤ) := by
              rw [ssrwPos_eq_two_mul_count_true_sub_gb w (by omega), hcnt_k]
            have hpos_j := (hgap_pos_at_tj w hge j (le_of_lt hjlt)).2
            rw [List.take_take, Nat.min_eq_left (le_of_lt hjlt)] at hpos_j
            have hlt_tj : ((geomGaps_gb (List.ofFn w)).take j).sum < k₀ := hgt
            have htj_lt_B : ssrwPos ((geomGaps_gb (List.ofFn w)).take j).sum w < B := by
              have hnot := Nat.find_min hexB hlt_tj; push Not at hnot; exact hnot (by omega)
            omega
        rcases hex_j with ⟨k, hkm, htk_eq⟩
        refine ⟨k, hkm, ?_, fun j hjk => ?_⟩
        · have htk_pos := (hgap_pos_at_tj w hge k hkm).2
          rw [List.take_take, Nat.min_eq_left hkm] at htk_pos ⊢
          rw [htk_eq] at htk_pos; omega
        · have htj_pos := (hgap_pos_at_tj w hge j (by omega)).2
          rw [List.take_take, Nat.min_eq_left (show j ≤ m by omega)] at htj_pos ⊢
          have htj_lt_tk : ((geomGaps_gb (List.ofFn w)).take j).sum < ((geomGaps_gb (List.ofFn w)).take k).sum := by
            have hmono : ∀ a b, a < b → b ≤ m → ((geomGaps_gb (List.ofFn w)).take a).sum < ((geomGaps_gb (List.ofFn w)).take b).sum := by
              intro a b hab hbm
              induction b with
              | zero => omega
              | succ b ih =>
                  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
                  · exact htj_strict w hge a (by omega)
                  · exact lt_trans (ih hlt (by omega)) (htj_strict w hge b (by omega))
            exact hmono j k hjk hkm
          rw [htk_eq] at htj_lt_tk
          have hA_j := hbefore_A _ htj_lt_tk
          omega
    have hruin := (abs_le.mp (ssrw_gamblers_ruin_bounds hm hA hB)).1
    linarith only [htrunc_le_law, hproj_eq, hdet_lo, hhoeff, hruin]
  · -- UPPER BOUND!
    have htail := syrTupleLaw_sub_trunc_le_gb hm HitsTop
    rw [syrTupleLawTrunc_eq_ssrwProb_geomGaps_gb hm (4 * m) HitsTop] at htail
    have hdet_hi : ssrwProb (4 * m) (fun w => m ≤ (List.ofFn w).count true ∧ HitsTop ((geomGaps_gb (List.ofFn w)).take m)) ≤
        ssrwProb (4 * m) (ssrwHitsTopBeforeBot (4 * m) (A + 1) B) := by
      apply ssrwProb_mono; intro w ⟨hcnt, ⟨k, hkm, hkB, hkA⟩⟩
      set tk : ℕ := (((geomGaps_gb (List.ofFn w)).take m).take k).sum
      have htk := hgap_pos_at_tj w hcnt k hkm
      refine ⟨tk, htk.1, by linarith only [hkB, htk.2], fun s hstk => ?_⟩
      -- Bracket `s < tk` into `[t_j, t_{j+1})` for some `j < k`!
      have htk_eq : tk = ((geomGaps_gb (List.ofFn w)).take k).sum := by
        dsimp only [tk]; rw [List.take_take, Nat.min_eq_left hkm]
      have hbr : ∀ r ≤ k, s < ((geomGaps_gb (List.ofFn w)).take r).sum →
          ∃ j < r, ((geomGaps_gb (List.ofFn w)).take j).sum ≤ s ∧
            s < ((geomGaps_gb (List.ofFn w)).take (j + 1)).sum := by
        intro r; induction r with
        | zero => intro _ hlt; simp at hlt
        | succ r ih =>
            intro hr hlt
            by_cases hlt' : s < ((geomGaps_gb (List.ofFn w)).take r).sum
            · rcases ih (by omega) hlt' with ⟨j, hjr, h1, h2⟩
              exact ⟨j, by omega, h1, h2⟩
            · exact ⟨r, by omega, not_lt.mp hlt', hlt⟩
      rcases hbr k le_rfl (by rwa [← htk_eq]) with ⟨j, hjk, hlo_s, hhi_s⟩
      have hcnt_s := count_true_take_between_gaps_gb (List.ofFn w) hcnt (lt_of_lt_of_le hjk hkm) hlo_s hhi_s
      have hpos_s : ssrwPos s w = 2 * (j : ℤ) - (s : ℤ) := by
        rw [ssrwPos_eq_two_mul_count_true_sub_gb w (le_trans (le_of_lt hstk) htk.1), hcnt_s]
      -- On `[t_j, t_{j+1})`, `s ≤ t_{j+1} - 1`, so `ssrwPos s w = 2 j - s ≥ (2(j + 1) - t_{j+1}) - 1`!
      have htake_j1 : (((geomGaps_gb (List.ofFn w)).take m).take (j + 1)).sum =
          ((geomGaps_gb (List.ofFn w)).take (j + 1)).sum := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with hsucc_eq | hsucc_lt
      · -- `j + 1 = k`: `2 k - t_k ≥ B ≥ 1`, so `ssrwPos s w ≥ B - 1 ≥ 0 > -(A + 1)`!
        have hjk1 : j + 1 = k := hsucc_eq
        rw [← htake_j1, hjk1] at hhi_s; omega
      · -- `j + 1 < k`: `2 (j + 1) - t_{j+1} > -A`, so `ssrwPos s w ≥ -A > -(A + 1)`!
        have hA_j1 := hkA (j + 1) hsucc_lt
        rw [htake_j1] at hA_j1; omega
    have hruin := (abs_le.mp (ssrw_gamblers_ruin_bounds (m := 4 * m) (by omega) (show 1 ≤ A + 1 by omega) hB)).2
    have hcastA : ((A + 1 : ℤ) : ℝ) = (A : ℝ) + 1 := by push_cast; rfl
    rw [hcastA] at hruin
    have hsq_eq : ((A : ℝ) + 1 + (B : ℝ)) ^ 2 = ((A + 1 + B : ℤ) : ℝ) ^ 2 := by push_cast; ring
    rw [hsq_eq] at hruin
    linarith only [htail, hdet_hi, hruin]

/-- Helper: single-shot `2`-adic CRT lift from `syrTupleLaw m` to `oddIcc X` for `m ≤ ⌊(1 / 6) * log X / log 2⌋₊`. -/
private theorem probOddIcc_syracuseVals_sub_syrTupleLaw_lt_gb {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let m := ⌊(1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊
      ∀ P : List ℕ → Prop,
        |probOddIcc X (fun N => P (syracuseVals m N)) - syrTupleLaw m P| < ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K_sh : ℕ := ⌈Real.log (16 / ε) / Real.log 2⌉₊ + 2
  have h2Ksh_gt : 16 / ε < (2 : ℝ) ^ K_sh := by
    have h1 : Real.log (16 / ε) / Real.log 2 < (K_sh : ℝ) := by
      have hc := Nat.le_ceil (Real.log (16 / ε) / Real.log 2)
      have h2 : (⌈Real.log (16 / ε) / Real.log 2⌉₊ : ℝ) + 1 ≤ (K_sh : ℝ) := by
        exact_mod_cast (show ⌈Real.log (16 / ε) / Real.log 2⌉₊ + 1 ≤ K_sh by omega)
      linarith only [hc, h2]
    have h2 := Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp h1)
    rwa [Real.exp_log (by positivity), ← Real.log_pow, Real.exp_log (by positivity)] at h2
  set M_sh : ℝ := ((K_sh : ℝ) + 2) * Real.log 2
  set L_thr : ℝ := max (max (400 + M_sh + 4) (6 * M_sh + 4)) (M_sh + 100 * Real.log (136 / ε + 2) + 4)
  set X₀ : ℕ := max (⌈Real.exp L_thr⌉₊ + 4) (4 * 2 ^ K_sh + 4)
  refine ⟨X₀, by omega, fun {X} hX P => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX_ge_sh : 4 * 2 ^ K_sh + 4 ≤ X := le_trans (le_max_right _ _) hX
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L_thr ≤ L := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_left _ _) hX)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  set m : ℕ := ⌊(1 / 6 : ℝ) * L / Real.log 2⌋₊
  have hshells : ∀ k < K_sh,
      |probDyadicOddMod3 (X / 2 ^ k) 0 0 (fun N => P (syracuseVals m N)) - syrTupleLaw m P| ≤ ε / 4 := by
    intro k hk
    set Xk : ℕ := X / 2 ^ k
    have h2k_le : 2 ^ k ≤ 2 ^ K_sh := Nat.pow_le_pow_right (by decide) (le_of_lt hk)
    have hXk_ge : 4 ≤ Xk := by
      dsimp only [Xk]; rw [Nat.le_div_iff_mul_le (by positivity)]
      calc 4 * 2 ^ k ≤ 4 * 2 ^ K_sh := Nat.mul_le_mul_left 4 h2k_le
        _ ≤ X := by omega
    have hXk_pos : (0 : ℝ) < (Xk : ℝ) := by exact_mod_cast (show 0 < Xk by omega)
    have hlogXk_ge : L - M_sh ≤ Real.log (Xk : ℝ) := by
      have hX_le : (X : ℝ) ≤ 2 * (Xk : ℝ) * (2 : ℝ) ^ K_sh := by
        have hnat : X < (Xk + 1) * 2 ^ k := by dsimp only [Xk]; rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ X (by positivity)
        have hR : (X : ℝ) ≤ ((Xk : ℝ) + 1) * (2 : ℝ) ^ k := by exact_mod_cast le_of_lt hnat
        have hXk1 : (1 : ℝ) ≤ (Xk : ℝ) := by exact_mod_cast (show 1 ≤ Xk by omega)
        have h2p : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K_sh := by exact_mod_cast h2k_le
        nlinarith only [hR, hXk1, h2p, show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
      have hlog1 := Real.log_le_log hX_pos hX_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog1
      dsimp only [M_sh, L]; linarith only [hlog1, hlog2]
    have hlogXk_400 : 400 ≤ Real.log (Xk : ℝ) := by
      have h1 : 400 + M_sh + 4 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge)
      linarith only [h1, hlogXk_ge]
    have hm_le : m ≤ ⌊(1 / 5 : ℝ) * Real.log (Xk : ℝ) / Real.log 2⌋₊ := by
      apply Nat.floor_mono
      apply div_le_div_of_nonneg_right _ (le_of_lt hlog2)
      have h1 : 6 * M_sh + 4 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge)
      linarith only [h1, hlogXk_ge]
    have htv := tv_tuple_base_dyadicOddMod3 hlogXk_400 hm_le (Nat.zero_le _) 0 P
    have herr_le : 34 * (Xk : ℝ) ^ (-(1 / 100 : ℝ)) ≤ ε / 4 := by
      have h1 : M_sh + 100 * Real.log (136 / ε + 2) + 4 ≤ L := le_trans (le_max_right _ _) hL_ge
      have hlog_ge : 100 * Real.log (136 / ε + 2) ≤ Real.log (Xk : ℝ) := by linarith only [h1, hlogXk_ge]
      have hrp : (Xk : ℝ) ^ (-(1 / 100 : ℝ)) ≤ 1 / (136 / ε + 2) := by
        rw [Real.rpow_def_of_pos hXk_pos]
        calc Real.exp (Real.log (Xk : ℝ) * -(1 / 100 : ℝ))
            ≤ Real.exp (-Real.log (136 / ε + 2)) := Real.exp_le_exp.mpr (by linarith only [hlog_ge])
          _ = 1 / (136 / ε + 2) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      have hlt : 34 * (1 / (136 / ε + 2)) < ε / 4 := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hrew : ε * (136 / ε + 2) = 136 + 2 * ε := by field_simp [ne_of_gt hε]
        linarith only [hrew, hε]
      have hmul := mul_le_mul_of_nonneg_left hrp (by norm_num : (0 : ℝ) ≤ 34)
      linarith only [hmul, hlt]
    exact le_trans htv herr_le
  have hodd_tv := probOddIcc_sub_le_of_dyadic (X := X) (K := K_sh) (by omega)
    (fun N => P (syracuseVals m N)) (p := syrTupleLaw m P) (ε := ε / 4)
    (syrTupleLaw_nonneg m P) (syrTupleLaw_le_one m P) (by positivity) hshells
  have hcore_lt : ((oddIcc (X / 2 ^ K_sh)).card : ℝ) / ((oddIcc X).card : ℝ) < ε / 4 := by
    rw [oddIcc_card_eq, oddIcc_card_eq]
    have hnum_le : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_sh + 1 := by
      have h1 : (X / 2 ^ K_sh + 1) / 2 ≤ X / 2 ^ K_sh + 1 := Nat.div_le_self _ 2
      have h2 : ((X / 2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_sh := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self X (2 ^ K_sh)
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
  linarith only [hodd_tv, hcore_lt, hε]

/-- **Theorem 1.6 (`syracuse_walk_gamblers_ruin_law`) — Unconditional Mesoscopic Syracuse Walk Gambler's Ruin**:
For every `a > 0, b > 0` and every mesoscopic scale `h : ℕ → ℝ` with `h X → ∞` and `h X / √(log X) → 0`,
`probOddIcc X (2 * j - (syracuseVals j N).sum hits +b * h X before -a * h X within ⌊(1 / 6) * log X / log 2⌋₊) → a / (a + b)`. -/
theorem syracuse_walk_gamblers_ruin_law {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {h : ℕ → ℝ} (hh_top : Filter.Tendsto h Filter.atTop Filter.atTop)
    (hh_sub : Filter.Tendsto (fun X : ℕ => h X / Real.sqrt (Real.log (X : ℝ))) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        ∃ k ≤ ⌊(1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊,
          b * h X ≤ 2 * (k : ℝ) - ((syracuseVals k N).sum : ℝ) ∧
          ∀ j < k, -(a * h X) < 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)))
      Filter.atTop (nhds (a / (a + b))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hab : 0 < a + b := by linarith only [ha, hb]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨X_tv, _, htv⟩ := probOddIcc_syracuseVals_sub_syrTupleLaw_lt_gb (show 0 < ε / 4 by positivity)
  set H₀ : ℝ := max (max (2 / a) (2 / b)) (16 / (ε * (a + b)) + 4)
  have hH₀_pos : 0 < H₀ := lt_of_lt_of_le (by positivity : 0 < 2 / a) (le_trans (le_max_left _ _) (le_max_left _ _))
  set η : ℝ := Real.sqrt (ε / (48 * Real.log 2 * (a + b + 3) ^ 2))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨X₁, hX₁⟩ := Filter.tendsto_atTop_atTop.mp hh_top H₀
  obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp hh_sub) η hη_pos
  set X₃ : ℕ := ⌈Real.exp (max (24 * Real.log 2) (24 * Real.log 2 * Real.log (8 / ε + 2) + 24 * Real.log 2))⌉₊ + 4
  refine ⟨max (max X_tv X₁) (max X₂ X₃), fun X hX => ?_⟩
  have hXtv : X_tv ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
  have hL_ge : max (24 * Real.log 2) (24 * Real.log 2 * Real.log (8 / ε + 2) + 24 * Real.log 2) ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (max (24 * Real.log 2) (24 * Real.log 2 * Real.log (8 / ε + 2) + 24 * Real.log 2)) ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_ge24 : 24 * Real.log 2 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < Real.log (X : ℝ) := by linarith only [hL_ge24, hlog2]
  set m : ℕ := ⌊(1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊
  have hm_ge : Real.log (X : ℝ) / (12 * Real.log 2) ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2)
    have h4 : (4 : ℝ) ≤ (1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]; linarith only [hL_ge24]
    have hhalf : Real.log (X : ℝ) / (12 * Real.log 2) = ((1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2) / 2 := by ring
    dsimp only [m]; linarith only [hlt, h4, hhalf]
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := by
      have : (2 : ℝ) ≤ Real.log (X : ℝ) / (12 * Real.log 2) := by rw [le_div_iff₀ (by positivity)]; linarith only [hL_ge24]
      linarith only [hm_ge, this]
    exact_mod_cast this
  have hh_ge : H₀ ≤ h X := hX₁ X hX1
  have hh_pos : 0 < h X := lt_of_lt_of_le hH₀_pos hh_ge
  have hah_ge1 : 1 ≤ a * h X := by
    have : 2 / a ≤ h X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hh_ge)
    have hmul := (div_le_iff₀ ha).mp this; linarith only [hmul, mul_comm (h X) a]
  have hbh_ge1 : 1 ≤ b * h X := by
    have : 2 / b ≤ h X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hh_ge)
    have hmul := (div_le_iff₀ hb).mp this; linarith only [hmul, mul_comm (h X) b]
  set A : ℕ := ⌈a * h X⌉₊
  set B : ℕ := ⌈b * h X⌉₊
  have hA1 : 1 ≤ (A : ℤ) := by
    have h1 : (1 : ℝ) ≤ (A : ℝ) := le_trans hah_ge1 (Nat.le_ceil _)
    have h2 : 1 ≤ A := by exact_mod_cast h1
    omega
  have hB1 : 1 ≤ (B : ℤ) := by
    have h1 : (1 : ℝ) ≤ (B : ℝ) := le_trans hbh_ge1 (Nat.le_ceil _)
    have h2 : 1 ≤ B := by exact_mod_cast h1
    omega
  set HitsTop : List ℕ → Prop := fun gs =>
    ∃ k ≤ m, (B : ℤ) ≤ 2 * (k : ℤ) - ((gs.take k).sum : ℤ) ∧
      ∀ j < k, -(A : ℤ) < 2 * (j : ℤ) - ((gs.take j).sum : ℤ)
  have hev_eq : probOddIcc X (fun N => ∃ k ≤ m, b * h X ≤ 2 * (k : ℝ) - ((syracuseVals k N).sum : ℝ) ∧
        ∀ j < k, -(a * h X) < 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) =
      probOddIcc X (fun N => HitsTop (syracuseVals m N)) := by
    apply probOddIcc_congr; intro N _
    have hceil_le : ∀ {u : ℝ} {x : ℤ}, 0 < u → (u ≤ (x : ℝ) ↔ (⌈u⌉₊ : ℤ) ≤ x) := by
      intro u x hu; constructor
      · intro hux
        have hx0 : 0 ≤ x := by have : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hu hux; exact_mod_cast le_of_lt this
        have hnat : ⌈u⌉₊ ≤ Int.toNat x := Nat.ceil_le.mpr (by rwa [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hx0])
        have : (Int.toNat x : ℤ) = x := Int.toNat_of_nonneg hx0; omega
      · intro hcx; exact le_trans (Nat.le_ceil u) (by exact_mod_cast hcx)
    have hceil_gt : ∀ {u : ℝ} {x : ℤ}, 0 < u → (-u < (x : ℝ) ↔ -(⌈u⌉₊ : ℤ) < x) := by
      intro u x hu; constructor
      · intro hux; by_contra hle; push Not at hle
        have h1 : u ≤ ((-x : ℤ) : ℝ) := (hceil_le hu).mpr (by omega)
        push_cast at h1; linarith only [hux, h1]
      · intro hcx; by_contra hle; push Not at hle
        have h2 := (hceil_le hu).mp (show u ≤ ((-x : ℤ) : ℝ) by push_cast; linarith only [hle]); omega
    refine exists_congr fun k => and_congr_right fun hkm => ?_
    rw [syracuseVals_take_gb m k N hkm]
    have hcast_k : ((2 * (k : ℤ) - ((syracuseVals k N).sum : ℤ) : ℤ) : ℝ) = 2 * (k : ℝ) - ((syracuseVals k N).sum : ℝ) := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    refine and_congr (by rw [← hcast_k]; exact hceil_le (mul_pos hb hh_pos)) ?_
    refine forall₂_congr fun j hjk => ?_
    rw [syracuseVals_take_gb m j N (le_trans (le_of_lt hjk) hkm)]
    have hcast_j : ((2 * (j : ℤ) - ((syracuseVals j N).sum : ℤ) : ℤ) : ℝ) = 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    rw [← hcast_j]; exact hceil_gt (mul_pos ha hh_pos)
  rw [Real.dist_eq, hev_eq]
  have htv_X := htv hXtv HitsTop
  have hruin := syrTupleLaw_gamblers_ruin_bounds hm1 hA1 hB1
  have hexp_lt : Real.exp (-(m : ℝ) / 2) < ε / 4 := by
    have h1 : 24 * Real.log 2 * Real.log (8 / ε + 2) + 24 * Real.log 2 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hL_ge
    have hm_log : 2 * Real.log (8 / ε + 2) ≤ (m : ℝ) := by
      have hdiv : 2 * Real.log (8 / ε + 2) ≤ Real.log (X : ℝ) / (12 * Real.log 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith only [h1, hlog2]
      linarith only [hm_ge, hdiv]
    calc Real.exp (-(m : ℝ) / 2) ≤ Real.exp (-Real.log (8 / ε + 2)) := Real.exp_le_exp.mpr (by linarith only [hm_log])
      _ = 1 / (8 / ε + 2) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      _ < ε / 4 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have hrew : ε * (8 / ε + 2) = 8 + 2 * ε := by field_simp [ne_of_gt hε]
          linarith only [hrew, hε]
  have hh1 : 1 ≤ h X := by
    have : 16 / (ε * (a + b)) + 4 ≤ h X := le_trans (le_max_right _ _) hh_ge
    linarith only [this, show 0 < 16 / (ε * (a + b)) by positivity]
  have hAB1_le : (((A : ℤ) + 1 + (B : ℤ) : ℤ) : ℝ) ≤ (a + b + 3) * h X := by
    have hA_lt : (A : ℝ) < a * h X + 1 := Nat.ceil_lt_add_one (by positivity)
    have hB_lt : (B : ℝ) < b * h X + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast; nlinarith only [hA_lt, hB_lt, hh1]
  have hsq_lt : (((A : ℤ) + 1 + (B : ℤ) : ℤ) : ℝ) ^ 2 / (m : ℝ) < ε / 4 := by
    have hsub_lt : h X / Real.sqrt (Real.log (X : ℝ)) < η := by
      have h1 := hX₂ X hX2; rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hh_pos (Real.sqrt_pos.mpr hL_pos))] at h1
      exact h1
    have hsq_sub : (h X) ^ 2 / Real.log (X : ℝ) < η ^ 2 := by
      have h1 := sq_lt_sq' (by linarith [div_pos hh_pos (Real.sqrt_pos.mpr hL_pos), hη_pos]) hsub_lt
      rwa [div_pow, Real.sq_sqrt (le_of_lt hL_pos)] at h1
    have hη_sq : η ^ 2 = ε / (48 * Real.log 2 * (a + b + 3) ^ 2) := Real.sq_sqrt (by positivity)
    have hnum_le : (((A : ℤ) + 1 + (B : ℤ) : ℤ) : ℝ) ^ 2 ≤ (a + b + 3) ^ 2 * (h X) ^ 2 := by
      have hnn : (0 : ℝ) ≤ (((A : ℤ) + 1 + (B : ℤ) : ℤ) : ℝ) := by positivity
      calc (((A : ℤ) + 1 + (B : ℤ) : ℤ) : ℝ) ^ 2 ≤ ((a + b + 3) * h X) ^ 2 := pow_le_pow_left₀ hnn hAB1_le 2
        _ = (a + b + 3) ^ 2 * (h X) ^ 2 := by ring
    calc (((A : ℤ) + 1 + (B : ℤ) : ℤ) : ℝ) ^ 2 / (m : ℝ)
        ≤ ((a + b + 3) ^ 2 * (h X) ^ 2) / (Real.log (X : ℝ) / (12 * Real.log 2)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hm_ge
      _ = 12 * Real.log 2 * (a + b + 3) ^ 2 * ((h X) ^ 2 / Real.log (X : ℝ)) := by
            field_simp [ne_of_gt hL_pos, ne_of_gt hlog2]
      _ < 12 * Real.log 2 * (a + b + 3) ^ 2 * η ^ 2 := mul_lt_mul_of_pos_left hsq_sub (by positivity)
      _ = ε / 4 := by rw [hη_sq]; field_simp [ne_of_gt hlog2, show a + b + 3 ≠ 0 by linarith]; ring
  have hsq_lo : (((A : ℤ) + (B : ℤ) : ℝ) ^ 2) / (m : ℝ) ≤ (((A : ℤ) + 1 + (B : ℤ) : ℤ) : ℝ) ^ 2 / (m : ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
    apply pow_le_pow_left₀ (by positivity); push_cast; linarith
  have hsq_hi : (((A : ℤ) + 1 + (B : ℤ) : ℤ) : ℝ) ^ 2 / ((4 * m : ℕ) : ℝ) ≤ (((A : ℤ) + 1 + (B : ℤ) : ℤ) : ℝ) ^ 2 / (m : ℝ) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (Nat.cast_pos.mpr hm1) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
  -- Rounding bounds on `A / (A + B)` and `(A + 1) / (A + 1 + B)` within `ε / 4` of `a / (a + b)`!
  have hA_lo : a * h X ≤ (A : ℝ) := Nat.le_ceil _
  have hA_hi : (A : ℝ) < a * h X + 1 := Nat.ceil_lt_add_one (by positivity)
  have hB_lo : b * h X ≤ (B : ℝ) := Nat.le_ceil _
  have hB_hi : (B : ℝ) < b * h X + 1 := Nat.ceil_lt_add_one (by positivity)
  have hAB_pos : 0 < (A : ℝ) + (B : ℝ) := by linarith only [hA_lo, hB_lo, mul_pos ha hh_pos, mul_pos hb hh_pos]
  have h2div_lt : 2 / ((a + b) * h X) < ε / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hgt : 16 / (ε * (a + b)) < h X := by have := le_trans (le_max_right _ _) hh_ge; linarith only [this]
    have hmul := (div_lt_iff₀ (mul_pos hε hab)).mp hgt
    have hrew : ε * ((a + b) * h X) = h X * (ε * (a + b)) := by ring
    linarith only [hmul, hrew]
  have hround_lo : a / (a + b) - ((A : ℤ) : ℝ) / (((A : ℤ) : ℝ) + ((B : ℤ) : ℝ)) < ε / 4 := by
    have hdiff : a / (a + b) - ((A : ℤ) : ℝ) / (((A : ℤ) : ℝ) + ((B : ℤ) : ℝ)) =
        (((B : ℝ) - b * h X) * a - ((A : ℝ) - a * h X) * b) / (((A : ℝ) + (B : ℝ)) * (a + b)) := by
      push_cast; field_simp [ne_of_gt hAB_pos, ne_of_gt hab]; ring
    rw [hdiff]
    have hnum : ((B : ℝ) - b * h X) * a - ((A : ℝ) - a * h X) * b ≤ 2 * (a + b) := by
      nlinarith only [hA_lo, hB_hi, ha, hb]
    have hden : (a + b) * h X * (a + b) ≤ ((A : ℝ) + (B : ℝ)) * (a + b) :=
      mul_le_mul_of_nonneg_right (by linarith only [hA_lo, hB_lo, add_mul a b (h X)]) (le_of_lt hab)
    have h1 : (((B : ℝ) - b * h X) * a - ((A : ℝ) - a * h X) * b) / (((A : ℝ) + (B : ℝ)) * (a + b)) ≤
        2 / ((a + b) * h X) := by
      by_cases hnn : 0 ≤ ((B : ℝ) - b * h X) * a - ((A : ℝ) - a * h X) * b
      · calc _ ≤ (2 * (a + b)) / ((a + b) * h X * (a + b)) := div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 2 / ((a + b) * h X) := by field_simp [ne_of_gt hab, ne_of_gt hh_pos]
      · exact le_trans (div_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hnn)) (by positivity)) (by positivity)
    linarith only [h1, h2div_lt]
  have hround_hi : (((A : ℤ) : ℝ) + 1) / ((((A : ℤ) : ℝ) + 1) + ((B : ℤ) : ℝ)) - a / (a + b) < ε / 4 := by
    have hden_pos' : 0 < ((A : ℝ) + 1) + (B : ℝ) := by linarith only [hAB_pos]
    have hdiff : (((A : ℤ) : ℝ) + 1) / ((((A : ℤ) : ℝ) + 1) + ((B : ℤ) : ℝ)) - a / (a + b) =
        (((A : ℝ) + 1 - a * h X) * b - ((B : ℝ) - b * h X) * a) / ((((A : ℝ) + 1) + (B : ℝ)) * (a + b)) := by
      push_cast; field_simp [ne_of_gt hden_pos', ne_of_gt hab]; ring
    rw [hdiff]
    have hnum : ((A : ℝ) + 1 - a * h X) * b - ((B : ℝ) - b * h X) * a ≤ 2 * (a + b) := by
      nlinarith only [hA_hi, hB_lo, ha, hb]
    have hden : (a + b) * h X * (a + b) ≤ (((A : ℝ) + 1) + (B : ℝ)) * (a + b) :=
      mul_le_mul_of_nonneg_right (by linarith only [hA_lo, hB_lo, add_mul a b (h X)]) (le_of_lt hab)
    have h1 : (((A : ℝ) + 1 - a * h X) * b - ((B : ℝ) - b * h X) * a) / ((((A : ℝ) + 1) + (B : ℝ)) * (a + b)) ≤
        2 / ((a + b) * h X) := by
      by_cases hnn : 0 ≤ ((A : ℝ) + 1 - a * h X) * b - ((B : ℝ) - b * h X) * a
      · calc _ ≤ (2 * (a + b)) / ((a + b) * h X * (a + b)) := div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 2 / ((a + b) * h X) := by field_simp [ne_of_gt hab, ne_of_gt hh_pos]
      · exact le_trans (div_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hnn)) (by positivity)) (by positivity)
    linarith only [h1, h2div_lt]
  have htv_b := abs_lt.mp htv_X
  exact abs_lt.mpr ⟨by linarith only [htv_b.1, hruin.1, hsq_lo, hsq_lt, hexp_lt, hround_lo],
    by linarith only [htv_b.2, hruin.2, hsq_hi, hsq_lt, hexp_lt, hround_hi]⟩

/-- Detrended Syracuse log-orbit walk scaled to unit step variance (`(log(S^j N) - log N + j log(4/3)) / log 2`). -/
noncomputable def syrDetrendedLog (j N : ℕ) : ℝ :=
  (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) / Real.log 2

private theorem probOddIcc_union_le_gb (X : ℕ) (P Q : ℕ → Prop) :
    probOddIcc X (fun N => P N ∨ Q N) ≤ probOddIcc X P + probOddIcc X Q := by
  unfold probOddIcc; rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : @Finset.filter ℕ (fun N => P N ∨ Q N) (Classical.decPred _) (oddIcc X) ⊆
      @Finset.filter ℕ P (Classical.decPred _) (oddIcc X) ∪
      @Finset.filter ℕ Q (Classical.decPred _) (oddIcc X) := by
    intro N hN
    rcases (@Finset.mem_filter ℕ (fun N => P N ∨ Q N) (Classical.decPred _) (oddIcc X) N).mp hN with ⟨hm, hP | hQ⟩
    · exact Finset.mem_union_left _ ((@Finset.mem_filter ℕ P (Classical.decPred _) (oddIcc X) N).mpr ⟨hm, hP⟩)
    · exact Finset.mem_union_right _ ((@Finset.mem_filter ℕ Q (Classical.decPred _) (oddIcc X) N).mpr ⟨hm, hQ⟩)
  have hnat := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  exact_mod_cast hnat

/-- **Theorem 1.7 (`syracuse_gamblers_ruin_law`) — Unconditional Mesoscopic Syracuse Log-Orbit Gambler's Ruin**:
For every `a > 0, b > 0` and every mesoscopic scale `h : ℕ → ℝ` with `h X → ∞` and `h X / √(log X) → 0`,
`probOddIcc X (syrDetrendedLog hits +b * h X before -a * h X within ⌊(1 / 6) * log X / log 2⌋₊) → a / (a + b)`. -/
theorem syracuse_gamblers_ruin_law {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {h : ℕ → ℝ} (hh_top : Filter.Tendsto h Filter.atTop Filter.atTop)
    (hh_sub : Filter.Tendsto (fun X : ℕ => h X / Real.sqrt (Real.log (X : ℝ))) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        ∃ k ≤ ⌊(1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊,
          b * h X ≤ syrDetrendedLog k N ∧
          ∀ j < k, -(a * h X) < syrDetrendedLog j N))
      Filter.atTop (nhds (a / (a + b))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hab : 0 < a + b := by linarith only [ha, hb]
  set c₀ : ℝ := 1 / (6 * Real.log 2)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hc₀_lt : c₀ < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c₀]; rw [div_lt_div_iff₀ (by positivity) hlog43_pos, one_mul, one_mul]
    have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [hlog43]; linarith only [hlog2, Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  obtain ⟨K_log, hKlog_pos, hlog_apx⟩ := probOddIcc_log_orbit_approx 1 le_rfl hc₀_pos hc₀_lt
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := min (b / 2) (ε * (a + b) / 8)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_b : δ ≤ b / 2 := min_le_left _ _
  have hδ_ε : δ ≤ ε * (a + b) / 8 := min_le_right _ _
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp (syracuse_walk_gamblers_ruin_law ha hb hh_top hh_sub)) (ε / 4) (by positivity)
  obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (syracuse_walk_gamblers_ruin_law (show 0 < a + δ by linarith)
    (show 0 < b - δ by linarith) hh_top hh_sub)) (ε / 4) (by positivity)
  obtain ⟨X₃, hX₃⟩ := Filter.tendsto_atTop_atTop.mp hh_top (1 / (δ * Real.log 2) + 2)
  set X₄ : ℕ := ⌈Real.exp (8 * K_log / ε + 4)⌉₊ + 4
  refine ⟨max (max X₁ X₂) (max X₃ X₄), fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3 : X₃ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX4 : X₄ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX2_ge : 2 ≤ X := by omega
  have hL_ge : 8 * K_log / ε + 4 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (8 * K_log / ε + 4) ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_pos : 0 < Real.log (X : ℝ) := by linarith only [hL_ge, show 0 < 8 * K_log / ε by positivity]
  have h1_le_δh : 1 / Real.log 2 ≤ δ * h X := by
    have h1 : 1 / (δ * Real.log 2) ≤ h X := by have := hX₃ X hX3; linarith only [this]
    have h2 := (div_le_iff₀ (mul_pos hδ_pos hlog2)).mp h1
    rw [div_le_iff₀ hlog2]; linarith only [h2, mul_assoc (h X) δ (Real.log 2), mul_comm (h X) δ]
  set m : ℕ := ⌊(1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊
  have hm_eq : m = ⌊c₀ * Real.log (X : ℝ)⌋₊ := by
    dsimp only [m, c₀]; congr 1; ring
  have hsyr_diff_eq : ∀ (N j : ℕ),
      syrDetrendedLog j N - (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) =
        (Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) / Real.log 2 := by
    intro N j; unfold syrDetrendedLog
    have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [hlog43]; field_simp [ne_of_gt hlog2]; ring
  -- Lower bound: `syrDetrendedLog j N ≥ 2 * j - S_j` for EVERY odd `N`!
  have hlo : probOddIcc X (fun N => ∃ k ≤ m, b * h X ≤ 2 * (k : ℝ) - ((syracuseVals k N).sum : ℝ) ∧
        ∀ j < k, -(a * h X) < 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) ≤
      probOddIcc X (fun N => ∃ k ≤ m, b * h X ≤ syrDetrendedLog k N ∧ ∀ j < k, -(a * h X) < syrDetrendedLog j N) := by
    apply probOddIcc_mono; intro N hN ⟨k, hkm, hkB, hkA⟩
    have hodd : Odd N := (Finset.mem_filter.mp hN).2
    have hge : ∀ j : ℕ, 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) ≤ syrDetrendedLog j N := fun j => by
      have h1 : 0 ≤ Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) := by
        linarith [log_syracuseIter_ge_linear (k := j) hodd]
      have h2 := div_nonneg h1 (le_of_lt hlog2)
      linarith only [h2, hsyr_diff_eq N j]
    exact ⟨k, hkm, le_trans hkB (hge k), fun j hjk => lt_of_lt_of_le (hkA j hjk) (hge j)⟩
  -- Upper bound via `probOddIcc_log_orbit_approx`!
  set Bad : ℕ → Prop := fun N => ∃ j ≤ m,
    1 < Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
  have hBad_lt : probOddIcc X Bad < ε / 4 := by
    have hsub : probOddIcc X Bad ≤ probOddIcc X (fun N => ∃ j ≤ ⌊c₀ * Real.log (X : ℝ)⌋₊,
        (X : ℝ) ^ (-((1 - c₀ * Real.log (4 / 3 : ℝ)) / 4)) <
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
      apply probOddIcc_mono; intro N _ ⟨j, hjm, hgt⟩
      have hX1_R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      have hεc_pos : 0 < 1 - c₀ * Real.log (4 / 3 : ℝ) := by
        have := (lt_div_iff₀ hlog43_pos).mp hc₀_lt; linarith only [this]
      have hrp : (X : ℝ) ^ (-((1 - c₀ * Real.log (4 / 3 : ℝ)) / 4)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hX1_R (by linarith only [hεc_pos])
      exact ⟨j, hm_eq ▸ hjm, lt_of_le_of_lt hrp hgt⟩
    have hbd := hlog_apx hX2_ge le_rfl
    have hinv : (Real.log (X : ℝ)) ^ (-(1 : ℝ)) = 1 / Real.log (X : ℝ) := by rw [Real.rpow_neg_one, one_div]
    have hbd' : probOddIcc X (fun N => ∃ j ≤ ⌊c₀ * Real.log (X : ℝ)⌋₊,
        (X : ℝ) ^ (-((1 - c₀ * Real.log (4 / 3 : ℝ)) / 4)) <
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
        K_log / Real.log (X : ℝ) := by
      simpa only [Nat.cast_one, hinv, mul_one_div] using hbd
    have hlt : K_log / Real.log (X : ℝ) < ε / 4 := by
      rw [div_lt_div_iff₀ hL_pos (by norm_num)]
      have h2 := (div_lt_iff₀ hε).mp (show 8 * K_log / ε < Real.log (X : ℝ) by linarith only [hL_ge])
      have hrew : ε * Real.log (X : ℝ) = Real.log (X : ℝ) * ε := mul_comm _ _
      linarith only [h2, hrew, hKlog_pos]
    linarith only [hsub, hbd', hlt]
  have hup : probOddIcc X (fun N => ∃ k ≤ m, b * h X ≤ syrDetrendedLog k N ∧ ∀ j < k, -(a * h X) < syrDetrendedLog j N) ≤
      probOddIcc X (fun N => ∃ k ≤ m, (b - δ) * h X ≤ 2 * (k : ℝ) - ((syracuseVals k N).sum : ℝ) ∧
        ∀ j < k, -((a + δ) * h X) < 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) +
      probOddIcc X Bad := by
    refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_gb X _ _)
    intro N _ ⟨k, hkm, hkB, hkA⟩
    by_cases hbad : Bad N
    · exact Or.inr hbad
    · left; dsimp only [Bad] at hbad; push Not at hbad
      have hle : ∀ j ≤ m, syrDetrendedLog j N - (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) ≤ 1 / Real.log 2 := fun j hjm => by
        rw [hsyr_diff_eq N j]; exact div_le_div_of_nonneg_right (hbad j hjm) (le_of_lt hlog2)
      refine ⟨k, hkm, by linarith only [hkB, hle k hkm, h1_le_δh, sub_mul b δ (h X)], fun j hjk =>
        by linarith only [hkA j hjk, hle j (le_trans (le_of_lt hjk) hkm), h1_le_δh, add_mul a δ (h X)]⟩
  have hb1 := (abs_lt.mp (by have hd := hX₁ X hX1; rwa [Real.dist_eq] at hd)).1
  have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).2
  have hfrac_diff : (a + δ) / ((a + δ) + (b - δ)) - a / (a + b) = δ / (a + b) := by
    rw [show (a + δ) + (b - δ) = a + b by ring]; ring
  have hδ_div : δ / (a + b) ≤ ε / 8 := by rw [div_le_iff₀ hab]; linarith only [hδ_ε, mul_comm (a + b) (ε / 8)]
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hlo, hb1, hε], by linarith only [hup, hBad_lt, hb2, hfrac_diff, hδ_div, hε]⟩

/-- **Theorem 1.8 (`syracuse_gamblers_ruin_exit_tendsto_one`) — Almost-Sure Mesoscopic Exit**:
For every `a > 0, b > 0` and mesoscopic scale `h X → ∞`, `h X / √(log X) → 0`,
`probOddIcc X (∃ k ≤ ⌊(1 / 6) * log X / log 2⌋₊, syrDetrendedLog k N ≤ -a * h X ∨ b * h X ≤ syrDetrendedLog k N) → 1`. -/
theorem syracuse_gamblers_ruin_exit_tendsto_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {h : ℕ → ℝ} (hh_top : Filter.Tendsto h Filter.atTop Filter.atTop)
    (hh_sub : Filter.Tendsto (fun X : ℕ => h X / Real.sqrt (Real.log (X : ℝ))) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        ∃ k ≤ ⌊(1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊,
          syrDetrendedLog k N ≤ -(a * h X) ∨ b * h X ≤ syrDetrendedLog k N))
      Filter.atTop (nhds 1) := by
  -- Use `syracuse_gamblers_ruin_law` on `(a, b)` AND the complement on `(b, a)` via `probOddIcc_syracuseVals` + `ssrw_gamblers_ruin_exit_tail`!
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hab : 0 < a + b := by linarith only [ha, hb]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨X_tv, _, htv⟩ := probOddIcc_syracuseVals_sub_syrTupleLaw_lt_gb (show 0 < ε / 4 by positivity)
  set c₀ : ℝ := 1 / (6 * Real.log 2)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hc₀_lt : c₀ < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c₀]; rw [div_lt_div_iff₀ (by positivity) (Real.log_pos (by norm_num))]
    have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [hlog43]; linarith only [hlog2, Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  obtain ⟨K_log, hKlog_pos, hlog_apx⟩ := probOddIcc_log_orbit_approx 1 le_rfl hc₀_pos hc₀_lt
  set η : ℝ := Real.sqrt (ε / (48 * Real.log 2 * (a + b + 4) ^ 2))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨X₁, hX₁⟩ := Filter.tendsto_atTop_atTop.mp hh_top (max (max (2 / a) (2 / b)) (2 / Real.log 2 + 2))
  obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp hh_sub) η hη_pos
  set L_thr : ℝ := max (max (24 * Real.log 2) (24 * Real.log 2 * Real.log (8 / ε + 2) + 24 * Real.log 2)) (8 * K_log / ε + 4)
  set X₃ : ℕ := ⌈Real.exp L_thr⌉₊ + 4
  refine ⟨max (max X_tv X₁) (max X₂ X₃), fun X hX => ?_⟩
  have hXtv : X_tv ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
  have hL_ge : L_thr ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp only [X₃] at hX3; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_ge24 : 24 * Real.log 2 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge)
  have hL_pos : 0 < Real.log (X : ℝ) := by linarith only [hL_ge24, hlog2]
  set m : ℕ := ⌊(1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊
  have hm_ge : Real.log (X : ℝ) / (12 * Real.log 2) ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2)
    have h4 : (4 : ℝ) ≤ (1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2 := by rw [le_div_iff₀ hlog2]; linarith only [hL_ge24]
    have hhalf : Real.log (X : ℝ) / (12 * Real.log 2) = ((1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2) / 2 := by ring
    dsimp only [m]; linarith only [hlt, h4, hhalf]
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := by
      have : (2 : ℝ) ≤ Real.log (X : ℝ) / (12 * Real.log 2) := by rw [le_div_iff₀ (by positivity)]; linarith only [hL_ge24]
      linarith only [hm_ge, this]
    exact_mod_cast this
  have hh_ge := hX₁ X hX1
  have hh_pos : 0 < h X := lt_of_lt_of_le (by positivity : 0 < 2 / a) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hh_ge))
  set A : ℕ := ⌈a * h X + 1 / Real.log 2⌉₊ + 1
  set B : ℕ := ⌈b * h X⌉₊
  have hA1 : 1 ≤ (A : ℤ) := by omega
  have hB1 : 1 ≤ (B : ℤ) := by
    have hbh : 1 ≤ b * h X := by
      have : 2 / b ≤ h X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hh_ge)
      have hmul := (div_le_iff₀ hb).mp this; linarith only [hmul, mul_comm (h X) b]
    have h1 : (1 : ℝ) ≤ (B : ℝ) := le_trans hbh (Nat.le_ceil _)
    have h2 : 1 ≤ B := by exact_mod_cast h1
    omega
  -- If the walk `Z_k` exits `(-A, B)` within `m` steps AND `Bad` fails (`Δ_j ≤ 1`), then `syrDetrendedLog` exits `(-a h X, b h X)`!
  set ExitsWalk : List ℕ → Prop := fun gs =>
    ∃ k ≤ m, 2 * (k : ℤ) - ((gs.take k).sum : ℤ) ≤ -(A : ℤ) ∨ (B : ℤ) ≤ 2 * (k : ℤ) - ((gs.take k).sum : ℤ)
  have hlaw_ge : 1 - ((((A : ℝ) + 1 + (B : ℝ)) ^ 2) / (m : ℝ)) - Real.exp (-(m : ℝ) / 2) ≤ syrTupleLaw m ExitsWalk := by
    have htrunc_le : syrTupleLawTrunc m ExitsWalk (4 * m + 1) ≤ syrTupleLaw m ExitsWalk := by
      unfold syrTupleLaw
      refine le_csSup ⟨1, ?_⟩ ⟨4 * m + 1, rfl⟩
      rintro _ ⟨L, rfl⟩; cases L with
      | zero => simp [syrTupleLawTrunc]
      | succ L' => rw [syrTupleLawTrunc_eq_ssrwProb_geomGaps_gb hm1 L' ExitsWalk]; exact ssrwProb_le_one L' _
    rw [syrTupleLawTrunc_eq_ssrwProb_geomGaps_gb hm1 (4 * m) ExitsWalk] at htrunc_le
    -- For `w : Fin (4m) → Bool`, if `m ≤ count true` and `ssrwExits m (A + 1) B (proj w)`, then `ExitsWalk (take m (geomGaps w))`!
    have hproj_eq : ssrwProb m (ssrwExits m ((A : ℤ) + 1) (B : ℤ)) =
        ssrwProb (4 * m) (fun w => ssrwExits m ((A : ℤ) + 1) (B : ℤ) (fun i => w ⟨i.val, by have := i.isLt; omega⟩)) :=
      ssrwProb_proj_prefix_gb (show m ≤ 4 * m by omega) (ssrwExits m ((A : ℤ) + 1) (B : ℤ))
    have hdet : ssrwProb (4 * m) (fun w => ssrwExits m ((A : ℤ) + 1) (B : ℤ) (fun i => w ⟨i.val, by have := i.isLt; omega⟩)) ≤
        ssrwProb (4 * m) (fun w => m ≤ (List.ofFn w).count true ∧ ExitsWalk ((geomGaps_gb (List.ofFn w)).take m)) +
        ssrwProb (4 * m) (fun w => (List.ofFn w).count true < m) := by
      refine le_trans (ssrwProb_mono (4 * m) ?_) (ssrwProb_union_le (4 * m) _ _)
      intro w hw_ex
      by_cases hcnt : (List.ofFn w).count true < m
      · exact Or.inr hcnt
      · left; have hge : m ≤ (List.ofFn w).count true := not_lt.mp hcnt
        refine ⟨hge, ?_⟩
        by_contra hnot_ex; dsimp only [ExitsWalk] at hnot_ex; push Not at hnot_ex
        rcases hw_ex with ⟨s, hsm, hs_out⟩
        have hpos_proj : ssrwPos s (fun i : Fin m => w ⟨i.val, by have := i.isLt; omega⟩) = ssrwPos s w := by
          unfold ssrwPos; refine Finset.sum_nbij (fun i => ⟨i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
          · intro j hj; exact ⟨⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
          · intro _ _; rfl
        rw [hpos_proj] at hs_out
        set gs := (geomGaps_gb (List.ofFn w)).take m
        have hgs_len : gs.length = m := by rw [List.length_take, geomGaps_length_gb, Nat.min_eq_left hge]
        have hgs_pos : ∀ g ∈ gs, 1 ≤ g := fun g hg => geomGapsAux_pos_gb 0 _ g (List.mem_of_mem_take hg)
        have htm_ge : m ≤ gs.sum := by
          have : ∀ l : List ℕ, (∀ g ∈ l, 1 ≤ g) → l.length ≤ l.sum := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a as ih => intro hp; simp only [List.length_cons, List.sum_cons]; have := hp a (List.mem_cons_self ..); have := ih (fun x hx => hp x (List.mem_cons_of_mem a hx)); omega
          rw [← hgs_len]; exact this gs hgs_pos
        have hs_le_tm : s ≤ ((geomGaps_gb (List.ofFn w)).take m).sum := le_trans hsm htm_ge
        by_cases hs_eq : s = ((geomGaps_gb (List.ofFn w)).take m).sum
        · have hnot_m := hnot_ex m le_rfl
          have hcnt_m : ((List.ofFn w).take s).count true = m := by
            rw [hs_eq]
            have hcnt := count_true_take_encodeGaps_gb gs ((List.ofFn w).drop gs.sum) m hgs_pos (by omega)
            rw [List.take_of_length_le (l := gs) (by omega), ← geomGaps_take_prefix_eq_gb (List.ofFn w) hge] at hcnt
            exact hcnt
          have hpos_s : ssrwPos s w = 2 * (m : ℤ) - (s : ℤ) := by
            rw [ssrwPos_eq_two_mul_count_true_sub_gb w (by omega), hcnt_m]
          rw [List.take_take, min_self] at hnot_m; omega
        · have hs_lt : s < ((geomGaps_gb (List.ofFn w)).take m).sum := lt_of_le_of_ne hs_le_tm hs_eq
          have hbr : ∀ r ≤ m, s < ((geomGaps_gb (List.ofFn w)).take r).sum →
              ∃ j < r, ((geomGaps_gb (List.ofFn w)).take j).sum ≤ s ∧ s < ((geomGaps_gb (List.ofFn w)).take (j + 1)).sum := by
            intro r; induction r with
            | zero => intro _ hlt; simp at hlt
            | succ r ih =>
                intro hr hlt; by_cases hlt' : s < ((geomGaps_gb (List.ofFn w)).take r).sum
                · rcases ih (by omega) hlt' with ⟨j, hjr, h1, h2⟩; exact ⟨j, by omega, h1, h2⟩
                · exact ⟨r, by omega, not_lt.mp hlt', hlt⟩
          rcases hbr m le_rfl hs_lt with ⟨j, hjm, hlo_s, hhi_s⟩
          have hcnt_s := count_true_take_between_gaps_gb (List.ofFn w) hge hjm hlo_s hhi_s
          have hpos_s : ssrwPos s w = 2 * (j : ℤ) - (s : ℤ) := by
            rw [ssrwPos_eq_two_mul_count_true_sub_gb w (by omega), hcnt_s]
          have hnot_j := hnot_ex j (le_of_lt hjm)
          have hnot_j1 := hnot_ex (j + 1) (by omega)
          rw [List.take_take, Nat.min_eq_left (le_of_lt hjm)] at hnot_j
          rw [List.take_take, Nat.min_eq_left (by omega)] at hnot_j1
          omega
    have hhoeff := ssrwProb_count_true_lt_le_gb hm1
    have htail := ssrw_gamblers_ruin_exit_tail hm1 (show 1 ≤ (A : ℤ) + 1 by omega) hB1
    have hcompl := ssrwProb_compl m (ssrwExits m ((A : ℤ) + 1) (B : ℤ))
    push_cast at htail
    linarith only [htrunc_le, hproj_eq, hdet, hhoeff, htail, hcompl]
  -- Transfer `ExitsWalk` from `syrTupleLaw m` to `oddIcc X` and to `syrDetrendedLog`!
  have htv_X := (abs_lt.mp (htv hXtv ExitsWalk)).1
  set Bad : ℕ → Prop := fun N => ∃ j ≤ m,
    1 < Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
  have hBad_lt : probOddIcc X Bad < ε / 4 := by
    have hm_eq : m = ⌊c₀ * Real.log (X : ℝ)⌋₊ := by dsimp only [m, c₀]; congr 1; ring
    have hsub : probOddIcc X Bad ≤ probOddIcc X (fun N => ∃ j ≤ ⌊c₀ * Real.log (X : ℝ)⌋₊,
        (X : ℝ) ^ (-((1 - c₀ * Real.log (4 / 3 : ℝ)) / 4)) <
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
      apply probOddIcc_mono; intro N _ ⟨j, hjm, hgt⟩
      have hX1_R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      have hεc_pos : 0 < 1 - c₀ * Real.log (4 / 3 : ℝ) := by
        have := (lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3))).mp hc₀_lt; linarith only [this]
      exact ⟨j, hm_eq ▸ hjm, lt_of_le_of_lt (Real.rpow_le_one_of_one_le_of_nonpos hX1_R (by linarith only [hεc_pos])) hgt⟩
    have hbd := hlog_apx (by omega : 2 ≤ X) le_rfl
    have hinv : (Real.log (X : ℝ)) ^ (-(1 : ℝ)) = 1 / Real.log (X : ℝ) := by rw [Real.rpow_neg_one, one_div]
    have hbd' : probOddIcc X (fun N => ∃ j ≤ ⌊c₀ * Real.log (X : ℝ)⌋₊,
        (X : ℝ) ^ (-((1 - c₀ * Real.log (4 / 3 : ℝ)) / 4)) <
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
        K_log / Real.log (X : ℝ) := by simpa only [Nat.cast_one, hinv, mul_one_div] using hbd
    have hlt : K_log / Real.log (X : ℝ) < ε / 4 := by
      rw [div_lt_div_iff₀ hL_pos (by norm_num)]
      have h1 : 8 * K_log / ε + 4 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hL_ge
      have h2 := (div_lt_iff₀ hε).mp (show 8 * K_log / ε < Real.log (X : ℝ) by linarith only [h1])
      linarith only [h2, mul_comm ε (Real.log (X : ℝ)), hKlog_pos]
    linarith only [hsub, hbd', hlt]
  have hwalk_to_log : probOddIcc X (fun N => ExitsWalk (syracuseVals m N)) ≤
      probOddIcc X (fun N => ∃ k ≤ m, syrDetrendedLog k N ≤ -(a * h X) ∨ b * h X ≤ syrDetrendedLog k N) +
      probOddIcc X Bad := by
    refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_gb X _ _)
    intro N hN ⟨k, hkm, hk_out⟩
    have hodd : Odd N := (Finset.mem_filter.mp hN).2
    rw [syracuseVals_take_gb m k N hkm] at hk_out
    by_cases hbad : Bad N
    · exact Or.inr hbad
    · left; dsimp only [Bad] at hbad; push Not at hbad
      have hsyr_diff : syrDetrendedLog k N - (2 * (k : ℝ) - ((syracuseVals k N).sum : ℝ)) =
          (Real.log (syracuseIter k N : ℝ) - (Real.log (N : ℝ) + (k : ℝ) * Real.log 3 - ((syracuseVals k N).sum : ℝ) * Real.log 2)) / Real.log 2 := by
        unfold syrDetrendedLog
        have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
          rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        rw [hlog43]; field_simp [ne_of_gt hlog2]; ring
      refine ⟨k, hkm, ?_⟩
      rcases hk_out with hleA | hgeB
      · left
        have h1 : 2 * (k : ℝ) - ((syracuseVals k N).sum : ℝ) ≤ -(A : ℝ) := by exact_mod_cast hleA
        have h2 : a * h X + 1 / Real.log 2 ≤ (A : ℝ) := by
          have hc := Nat.le_ceil (a * h X + 1 / Real.log 2)
          have : (⌈a * h X + 1 / Real.log 2⌉₊ : ℝ) ≤ (A : ℝ) := by dsimp only [A]; push_cast; linarith
          linarith only [hc, this]
        have h3 : syrDetrendedLog k N - (2 * (k : ℝ) - ((syracuseVals k N).sum : ℝ)) ≤ 1 / Real.log 2 := by
          rw [hsyr_diff]; exact div_le_div_of_nonneg_right (hbad k hkm) (le_of_lt hlog2)
        linarith only [h1, h2, h3]
      · right
        have h1 : (B : ℝ) ≤ 2 * (k : ℝ) - ((syracuseVals k N).sum : ℝ) := by exact_mod_cast hgeB
        have h2 : b * h X ≤ (B : ℝ) := Nat.le_ceil _
        have h3 : 0 ≤ syrDetrendedLog k N - (2 * (k : ℝ) - ((syracuseVals k N).sum : ℝ)) := by
          rw [hsyr_diff]; exact div_nonneg (by linarith [log_syracuseIter_ge_linear (k := k) hodd]) (le_of_lt hlog2)
        linarith only [h1, h2, h3]
  have hexp_lt : Real.exp (-(m : ℝ) / 2) < ε / 4 := by
    have h1 : 24 * Real.log 2 * Real.log (8 / ε + 2) + 24 * Real.log 2 ≤ Real.log (X : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge)
    have hm_log : 2 * Real.log (8 / ε + 2) ≤ (m : ℝ) := by
      have hdiv : 2 * Real.log (8 / ε + 2) ≤ Real.log (X : ℝ) / (12 * Real.log 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith only [h1, hlog2]
      linarith only [hm_ge, hdiv]
    calc Real.exp (-(m : ℝ) / 2) ≤ Real.exp (-Real.log (8 / ε + 2)) := Real.exp_le_exp.mpr (by linarith only [hm_log])
      _ = 1 / (8 / ε + 2) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      _ < ε / 4 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have hrew : ε * (8 / ε + 2) = 8 + 2 * ε := by field_simp [ne_of_gt hε]
          linarith only [hrew, hε]
  have hsq_lt : ((((A : ℝ) + 1 + (B : ℝ)) ^ 2) / (m : ℝ)) < ε / 4 := by
    have hh_ge2 : 2 / Real.log 2 + 2 ≤ h X := le_trans (le_max_right _ _) hh_ge
    have hA_lt : (A : ℝ) < a * h X + 1 / Real.log 2 + 2 := by
      dsimp only [A]; push_cast; have := Nat.ceil_lt_add_one (show 0 ≤ a * h X + 1 / Real.log 2 by positivity); linarith only [this]
    have hB_lt : (B : ℝ) < b * h X + 1 := Nat.ceil_lt_add_one (by positivity)
    have hAB_le : (A : ℝ) + 1 + (B : ℝ) ≤ (a + b + 4) * h X := by
      have htwo : 2 / Real.log 2 = 2 * (1 / Real.log 2) := by ring
      have h1 : 1 / Real.log 2 + 4 ≤ 4 * h X := by linarith only [hh_ge2, htwo, div_pos one_pos hlog2]
      linarith only [hA_lt, hB_lt, h1, add_mul (a + b) 4 (h X), add_mul a b (h X)]
    have hsub_lt : h X / Real.sqrt (Real.log (X : ℝ)) < η := by
      have h1 := hX₂ X hX2; rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hh_pos (Real.sqrt_pos.mpr hL_pos))] at h1
      exact h1
    have hsq_sub : (h X) ^ 2 / Real.log (X : ℝ) < η ^ 2 := by
      have h1 := sq_lt_sq' (by linarith [div_pos hh_pos (Real.sqrt_pos.mpr hL_pos), hη_pos]) hsub_lt
      rwa [div_pow, Real.sq_sqrt (le_of_lt hL_pos)] at h1
    have hη_sq : η ^ 2 = ε / (48 * Real.log 2 * (a + b + 4) ^ 2) := Real.sq_sqrt (by positivity)
    have hnum_le : ((A : ℝ) + 1 + (B : ℝ)) ^ 2 ≤ (a + b + 4) ^ 2 * (h X) ^ 2 := by
      calc ((A : ℝ) + 1 + (B : ℝ)) ^ 2 ≤ ((a + b + 4) * h X) ^ 2 := pow_le_pow_left₀ (by positivity) hAB_le 2
        _ = (a + b + 4) ^ 2 * (h X) ^ 2 := by ring
    calc (((A : ℝ) + 1 + (B : ℝ)) ^ 2) / (m : ℝ)
        ≤ ((a + b + 4) ^ 2 * (h X) ^ 2) / (Real.log (X : ℝ) / (12 * Real.log 2)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hm_ge
      _ = 12 * Real.log 2 * (a + b + 4) ^ 2 * ((h X) ^ 2 / Real.log (X : ℝ)) := by
            field_simp [ne_of_gt hL_pos, ne_of_gt hlog2]
      _ < 12 * Real.log 2 * (a + b + 4) ^ 2 * η ^ 2 := mul_lt_mul_of_pos_left hsq_sub (by positivity)
      _ = ε / 4 := by rw [hη_sq]; field_simp [ne_of_gt hlog2, show a + b + 4 ≠ 0 by linarith]; ring
  have hle1 : probOddIcc X (fun N => ∃ k ≤ m, syrDetrendedLog k N ≤ -(a * h X) ∨ b * h X ≤ syrDetrendedLog k N) ≤ 1 :=
    probOddIcc_le_one X _
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hlaw_ge, htv_X, hwalk_to_log, hBad_lt, hexp_lt, hsq_lt], by linarith only [hle1, hε]⟩

end GamblersRuinLaws

/-! ## §2. Unconditional Lévy Stable-`1/2` First-Passage-Time Law (`2 (1 - Φ(b / √t))`) -/

section LevyFirstPassageLaws

open scoped Classical

private theorem probOddIcc_compl_gb (X : ℕ) (hX : 1 ≤ X) (P : ℕ → Prop) :
    probOddIcc X (fun N => ¬ P N) = 1 - probOddIcc X P := by
  unfold probOddIcc
  have hcard_pos : 0 < (oddIcc X).card := by
    rw [oddIcc_card_eq]; omega
  have hcard_R : (0 : ℝ) < ((oddIcc X).card : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hsum : (@Finset.filter ℕ P (Classical.decPred _) (oddIcc X)).card +
      (@Finset.filter ℕ (fun N => ¬ P N) (Classical.decPred _) (oddIcc X)).card = (oddIcc X).card := by
    have h := Finset.card_filter_add_card_filter_not (s := oddIcc X) (p := P)
    convert h using 2; congr 1; ext x; simp
  have hsum_R : ((@Finset.filter ℕ P (Classical.decPred _) (oddIcc X)).card : ℝ) +
      ((@Finset.filter ℕ (fun N => ¬ P N) (Classical.decPred _) (oddIcc X)).card : ℝ) = ((oddIcc X).card : ℝ) := by
    exact_mod_cast hsum
  field_simp [ne_of_gt hcard_R]; linarith only [hsum_R]

private theorem probIcc_compl_gb (X : ℕ) (hX : 1 ≤ X) (P : ℕ → Prop) :
    probIcc X (fun n => ¬ P n) = 1 - probIcc X P := by
  unfold probIcc
  have hX_R : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hsum : (@Finset.filter ℕ P (Classical.decPred _) (Finset.Icc 1 X)).card +
      (@Finset.filter ℕ (fun n => ¬ P n) (Classical.decPred _) (Finset.Icc 1 X)).card = X := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 X) (p := P)
    have hcard : (Finset.Icc 1 X).card = X := by rw [Nat.card_Icc]; omega
    rw [hcard] at h; convert h using 2; congr 1; ext x; simp
  have hsum_R : ((@Finset.filter ℕ P (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) +
      ((@Finset.filter ℕ (fun n => ¬ P n) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) = (X : ℝ) := by
    exact_mod_cast hsum
  field_simp [ne_of_gt hX_R]; linarith only [hsum_R]

private theorem tendsto_first_passage_of_running_max_gb
    (prob : ℕ → (ℕ → Prop) → ℝ)
    (hmono : ∀ X {P Q : ℕ → Prop}, (∀ n, P n → Q n) → prob X P ≤ prob X Q)
    (hcompl : ∀ X, 1 ≤ X → ∀ P : ℕ → Prop, prob X (fun n => ¬ P n) = 1 - prob X P)
    (F : ℕ → ℕ → ℕ → ℝ) (m : ℕ → ℕ) {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    (hmax : ∀ {z : ℝ}, 0 ≤ z →
      Filter.Tendsto (fun X => prob X (fun n => ∀ j ≤ m X, F X j n ≤ z * Real.sqrt t))
        Filter.atTop (nhds (2 * gaussianCDF z - 1))) :
    Filter.Tendsto
      (fun X => prob X (fun n => ∃ j ≤ m X, b ≤ F X j n))
      Filter.atTop (nhds (2 * (1 - gaussianCDF (b / Real.sqrt t)))) := by
  have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  rw [Metric.tendsto_atTop]; intro ε hε
  set z : ℝ := b / Real.sqrt t
  have hz : 0 < z := div_pos hb hrt
  set δ : ℝ := min (z / 2) (ε / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_z : δ ≤ z / 2 := min_le_left _ _
  have hδ_ε : δ ≤ ε / 4 := min_le_right _ _
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp (hmax (le_of_lt hz))) (ε / 4) (by positivity)
  obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (hmax (show 0 ≤ z - δ by linarith only [hz, hδ_z]))) (ε / 4) (by positivity)
  refine ⟨max (max X₁ X₂) 1, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_ge1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hzt : z * Real.sqrt t = b := div_mul_cancel₀ b (ne_of_gt hrt)
  have hlo : 1 - prob X (fun n => ∀ j ≤ m X, F X j n ≤ z * Real.sqrt t) ≤
      prob X (fun n => ∃ j ≤ m X, b ≤ F X j n) := by
    rw [← hcompl X hX_ge1]
    apply hmono; intro n hnot; push Not at hnot
    rcases hnot with ⟨j, hjm, hgt⟩; exact ⟨j, hjm, by linarith only [hgt, hzt]⟩
  have hhi : prob X (fun n => ∃ j ≤ m X, b ≤ F X j n) ≤
      1 - prob X (fun n => ∀ j ≤ m X, F X j n ≤ (z - δ) * Real.sqrt t) := by
    rw [← hcompl X hX_ge1]
    apply hmono; intro n ⟨j, hjm, hge⟩ hall
    have h1 := hall j hjm
    have hlt : (z - δ) * Real.sqrt t < b := by rw [sub_mul, hzt]; linarith only [mul_pos hδ hrt]
    linarith only [hge, h1, hlt]
  have hb1 := abs_lt.mp (by have hd := hX₁ X hX1; rwa [Real.dist_eq] at hd)
  have hb2 := abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)
  have hlip : gaussianCDF z - gaussianCDF (z - δ) ≤ δ := by
    have h1 := gaussianCDF_lipschitz z (z - δ)
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith only [hδ]))),
      show z - (z - δ) = δ by ring, abs_of_pos hδ] at h1
    have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi) := by
      have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      simpa using Real.sqrt_le_sqrt this
    have hdiv : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr hsqrt
    nlinarith only [h1, hdiv, hδ]
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hlo, hb1.2, hε], by linarith only [hhi, hb2.1, hlip, hδ_ε, hε]⟩

/-- **Theorem 2.1 (`syracuse_first_passage_levy_law`) — Unconditional Syracuse Lévy Stable-`1/2` First-Passage Law**:
For every `0 < t < 1 / log(4/3)` and `b > 0`,
`lim_{X → ∞} probOddIcc X (∃ j ≤ ⌊t log X⌋, b ≤ syrLogProcess X (j / log X) N) = 2 * (1 - gaussianCDF (b / √t))`. -/
theorem syracuse_first_passage_levy_law {t b : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / Real.log (4 / 3 : ℝ))
    (hb : 0 < b) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        ∃ j ≤ ⌊t * Real.log (X : ℝ)⌋₊, b ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N))
      Filter.atTop (nhds (2 * (1 - gaussianCDF (b / Real.sqrt t)))) :=
  tendsto_first_passage_of_running_max_gb probOddIcc
    (fun X _ _ h => probOddIcc_mono X fun N _ => h N)
    probOddIcc_compl_gb
    (fun X j N => syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N)
    (fun X => ⌊t * Real.log (X : ℝ)⌋₊) ht0 hb
    (fun hz => syracuse_running_max_clt ht0 ht1 hz)

/-- **Theorem 2.2 (`syracuse_first_passage_down_levy_law`) — Unconditional Syracuse Downward Lévy First-Passage Law**:
For every `0 < t < 1 / log(4/3)` and `b > 0`,
`lim_{X → ∞} probOddIcc X (∃ j ≤ ⌊t log X⌋, syrLogProcess X (j / log X) N ≤ -b) = 2 * (1 - gaussianCDF (b / √t))`. -/
theorem syracuse_first_passage_down_levy_law {t b : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / Real.log (4 / 3 : ℝ))
    (hb : 0 < b) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        ∃ j ≤ ⌊t * Real.log (X : ℝ)⌋₊, syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ -b))
      Filter.atTop (nhds (2 * (1 - gaussianCDF (b / Real.sqrt t)))) := by
  have h := tendsto_first_passage_of_running_max_gb probOddIcc
    (fun X _ _ h => probOddIcc_mono X fun N _ => h N)
    probOddIcc_compl_gb
    (fun X j N => -syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N)
    (fun X => ⌊t * Real.log (X : ℝ)⌋₊) ht0 hb
    (fun {z} hz => (syracuse_running_min_clt ht0 ht1 hz).congr fun X =>
      probOddIcc_congr X fun N _ => forall₂_congr fun j _ => ⟨fun h => by linarith, fun h => by linarith⟩)
  exact h.congr fun X => probOddIcc_congr X fun N _ => exists_congr fun j => and_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Theorem 2.3 (`compressed_first_passage_levy_law`) — Unconditional Compressed-Collatz Lévy First-Passage Law on ALL `[1, X]`**:
For every `0 < t < 2 / log(4/3)` and `b > 0`,
`lim_{X → ∞} probIcc X (∃ r ≤ ⌊t log X⌋, b ≤ compLogProcess X (r / log X) n) = 2 * (1 - gaussianCDF (b / √t))`. -/
theorem compressed_first_passage_levy_law {t b : ℝ} (ht0 : 0 < t) (ht1 : t < 2 / Real.log (4 / 3 : ℝ))
    (hb : 0 < b) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ∃ r ≤ ⌊t * Real.log (X : ℝ)⌋₊, b ≤ compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n))
      Filter.atTop (nhds (2 * (1 - gaussianCDF (b / Real.sqrt t)))) :=
  tendsto_first_passage_of_running_max_gb probIcc
    (fun X _ _ h => probIcc_mono X fun n _ => h n)
    probIcc_compl_gb
    (fun X r n => compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n)
    (fun X => ⌊t * Real.log (X : ℝ)⌋₊) ht0 hb
    (fun hz => compressed_running_max_clt ht0 ht1 hz)

/-- **Theorem 2.4 (`compressed_first_passage_down_levy_law`) — Unconditional Compressed-Collatz Downward Lévy First-Passage Law on ALL `[1, X]`**. -/
theorem compressed_first_passage_down_levy_law {t b : ℝ} (ht0 : 0 < t) (ht1 : t < 2 / Real.log (4 / 3 : ℝ))
    (hb : 0 < b) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ∃ r ≤ ⌊t * Real.log (X : ℝ)⌋₊, compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n ≤ -b))
      Filter.atTop (nhds (2 * (1 - gaussianCDF (b / Real.sqrt t)))) := by
  have h := tendsto_first_passage_of_running_max_gb probIcc
    (fun X _ _ h => probIcc_mono X fun n _ => h n)
    probIcc_compl_gb
    (fun X r n => -compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n)
    (fun X => ⌊t * Real.log (X : ℝ)⌋₊) ht0 hb
    (fun {z} hz => (compressed_running_min_clt ht0 ht1 hz).congr fun X =>
      probIcc_congr X fun n _ => forall₂_congr fun r _ => ⟨fun h => by linarith, fun h => by linarith⟩)
  exact h.congr fun X => probIcc_congr X fun n _ => exists_congr fun r => and_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Theorem 2.5 (`standard_first_passage_levy_law`) — Unconditional Standard-Collatz Lévy First-Passage Law on ALL `[1, X]`**:
For every `0 < t < 3 / log(4/3)` and `b > 0`,
`lim_{X → ∞} probIcc X (∃ r ≤ ⌊t log X⌋, b ≤ collatzLogProcess X (r / log X) n) = 2 * (1 - gaussianCDF (b / √t))`. -/
theorem standard_first_passage_levy_law {t b : ℝ} (ht0 : 0 < t) (ht1 : t < 3 / Real.log (4 / 3 : ℝ))
    (hb : 0 < b) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ∃ r ≤ ⌊t * Real.log (X : ℝ)⌋₊, b ≤ collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n))
      Filter.atTop (nhds (2 * (1 - gaussianCDF (b / Real.sqrt t)))) :=
  tendsto_first_passage_of_running_max_gb probIcc
    (fun X _ _ h => probIcc_mono X fun n _ => h n)
    probIcc_compl_gb
    (fun X r n => collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n)
    (fun X => ⌊t * Real.log (X : ℝ)⌋₊) ht0 hb
    (fun hz => standard_running_max_clt ht0 ht1 hz)

/-- **Theorem 2.6 (`standard_first_passage_down_levy_law`) — Unconditional Standard-Collatz Downward Lévy First-Passage Law on ALL `[1, X]`**. -/
theorem standard_first_passage_down_levy_law {t b : ℝ} (ht0 : 0 < t) (ht1 : t < 3 / Real.log (4 / 3 : ℝ))
    (hb : 0 < b) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ∃ r ≤ ⌊t * Real.log (X : ℝ)⌋₊, collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n ≤ -b))
      Filter.atTop (nhds (2 * (1 - gaussianCDF (b / Real.sqrt t)))) := by
  have h := tendsto_first_passage_of_running_max_gb probIcc
    (fun X _ _ h => probIcc_mono X fun n _ => h n)
    probIcc_compl_gb
    (fun X r n => -collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n)
    (fun X => ⌊t * Real.log (X : ℝ)⌋₊) ht0 hb
    (fun {z} hz => (standard_running_min_clt ht0 ht1 hz).congr fun X =>
      probIcc_congr X fun n _ => forall₂_congr fun r _ => ⟨fun h => by linarith, fun h => by linarith⟩)
  exact h.congr fun X => probIcc_congr X fun n _ => exists_congr fun r => and_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩

end LevyFirstPassageLaws


/-! ## §3. Unconditional One-Sided Rayleigh Brownian Bridge Law (`1 - exp(-2 z^2)`) -/

section OneSidedRayleighBridgeLaws

open scoped Classical

private theorem probOddIcc_sub_eq_of_imp_gb (X : ℕ) {P Q : ℕ → Prop} (hQP : ∀ N, Q N → P N) :
    probOddIcc X (fun N => P N ∧ ¬ Q N) = probOddIcc X P - probOddIcc X Q := by
  unfold probOddIcc
  by_cases hX0 : (oddIcc X).card = 0
  · simp [hX0]
  · have hcard_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX0)
    have hsum : (@Finset.filter ℕ (fun N => Q N) (Classical.decPred _) (@Finset.filter ℕ P (Classical.decPred _) (oddIcc X))).card +
        (@Finset.filter ℕ (fun N => ¬ Q N) (Classical.decPred _) (@Finset.filter ℕ P (Classical.decPred _) (oddIcc X))).card =
        (@Finset.filter ℕ P (Classical.decPred _) (oddIcc X)).card := by
      have h := Finset.card_filter_add_card_filter_not (s := @Finset.filter ℕ P (Classical.decPred _) (oddIcc X)) (p := Q)
      convert h using 2; congr 1; ext N; simp
    have hQ_eq : (@Finset.filter ℕ (fun N => Q N) (Classical.decPred _) (@Finset.filter ℕ P (Classical.decPred _) (oddIcc X))) =
        @Finset.filter ℕ Q (Classical.decPred _) (oddIcc X) := by
      ext N; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hQP N h.2⟩, h.2⟩⟩
    have hPQ_eq : (@Finset.filter ℕ (fun N => ¬ Q N) (Classical.decPred _) (@Finset.filter ℕ P (Classical.decPred _) (oddIcc X))) =
        @Finset.filter ℕ (fun N => P N ∧ ¬ Q N) (Classical.decPred _) (oddIcc X) := by
      ext N; simp only [Finset.mem_filter]; tauto
    rw [hQ_eq, hPQ_eq] at hsum
    have hsum_R : ((@Finset.filter ℕ Q (Classical.decPred _) (oddIcc X)).card : ℝ) +
        ((@Finset.filter ℕ (fun N => P N ∧ ¬ Q N) (Classical.decPred _) (oddIcc X)).card : ℝ) =
        ((@Finset.filter ℕ P (Classical.decPred _) (oddIcc X)).card : ℝ) := by exact_mod_cast hsum
    field_simp [ne_of_gt hcard_pos]; linarith only [hsum_R]

private theorem gaussianCDF_sub_le_gb {x y : ℝ} (hxy : y ≤ x) :
    gaussianCDF x - gaussianCDF y ≤ x - y := by
  have h1 := gaussianCDF_lipschitz x y
  rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)] at h1
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    simpa using Real.sqrt_le_sqrt this
  have hdiv : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr hsqrt
  nlinarith only [h1, hdiv, hxy]

private theorem syracuse_endpoint_clt_gb {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) (b : ℝ) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N => syrLogProcess X c N ≤ b * Real.sqrt c))
      Filter.atTop (nhds (gaussianCDF b)) := by
  have h1d := donsker_fin_dim_clt (K := 1) le_rfl (fun _ => c) (fun i j h => absurd h (by omega)) hc0 hc1
  rcases h1d with ⟨C_t, hCt_pos, hbd⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  set X₀ : ℕ := ⌈Real.exp ((C_t / ε) ^ 2 + 2)⌉₊ + 2
  refine ⟨X₀, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hL_gt : (C_t / ε) ^ 2 < Real.log (X : ℝ) := by
    have h1 : Real.exp ((C_t / ε) ^ 2 + 2) ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp only [X₀] at hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2; linarith only [h2]
  have hrtL : C_t / ε < Real.sqrt (Real.log (X : ℝ)) := by
    have := Real.sqrt_lt_sqrt (by positivity) hL_gt; rwa [Real.sqrt_sq (by positivity)] at this
  have hrtL_pos : 0 < Real.sqrt (Real.log (X : ℝ)) := lt_of_le_of_lt (by positivity) hrtL
  have heq : probOddIcc X (fun N => syrLogProcess X c N ≤ b * Real.sqrt c) =
      probOddIcc X (fun N => ∀ r : Fin 1,
        (syrLogProcess X c N - syrLogProcess X (prevTime (fun _ : Fin 1 => c) r) N) /
          Real.sqrt (timeGap (fun _ : Fin 1 => c) r) ≤ b) := by
    apply probOddIcc_congr; intro N _
    have hprev : prevTime (fun _ : Fin 1 => c) ⟨0, by omega⟩ = 0 := by unfold prevTime; simp
    have hgap : timeGap (fun _ : Fin 1 => c) ⟨0, by omega⟩ = c := by unfold timeGap; simp
    have hlog0 : syrLogProcess X 0 N = 0 := by unfold syrLogProcess; simp [syracuseIter_zero]
    constructor
    · intro hle r
      have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hr0; rw [hprev, hgap, hlog0, sub_zero, div_le_iff₀ (Real.sqrt_pos.mpr hc0)]; exact hle
    · intro hall
      have h := hall ⟨0, by omega⟩
      rwa [hprev, hgap, hlog0, sub_zero, div_le_iff₀ (Real.sqrt_pos.mpr hc0)] at h
  rw [Real.dist_eq, heq]
  have hb1 := hbd hX2 (fun _ => b)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at hb1
  have hlt : C_t / Real.sqrt (Real.log (X : ℝ)) < ε := by
    rw [div_lt_iff₀ hrtL_pos]
    have hmul := (div_lt_iff₀ hε).mp hrtL
    linarith only [hmul, mul_comm ε (Real.sqrt (Real.log (X : ℝ)))]
  exact lt_of_le_of_lt hb1 hlt

private theorem syracuse_endpoint_interval_clt_gb {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c))
      Filter.atTop (nhds (gaussianCDF ε - gaussianCDF (-ε))) := by
  have hrc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  rw [Metric.tendsto_atTop]; intro η hη
  set δ : ℝ := η / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp (syracuse_endpoint_clt_gb hc0 hc1 ε)) (η / 4) (by positivity)
  obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (syracuse_endpoint_clt_gb hc0 hc1 (-ε))) (η / 4) (by positivity)
  obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp (syracuse_endpoint_clt_gb hc0 hc1 (-ε - δ))) (η / 4) (by positivity)
  refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
  have h1 := abs_lt.mp (by have hd := hX₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX); rwa [Real.dist_eq] at hd)
  have h2 := abs_lt.mp (by have hd := hX₂ X (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX); rwa [Real.dist_eq] at hd)
  have h3 := abs_lt.mp (by have hd := hX₃ X (le_trans (le_max_right _ _) hX); rwa [Real.dist_eq] at hd)
  have hlo : probOddIcc X (fun N => syrLogProcess X c N ≤ ε * Real.sqrt c) -
      probOddIcc X (fun N => syrLogProcess X c N ≤ (-ε) * Real.sqrt c) ≤
      probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c) := by
    rw [← probOddIcc_sub_eq_of_imp_gb X (fun N hle => by linarith only [hle, mul_pos hε hrc])]
    apply probOddIcc_mono; intro N _ ⟨hle, hnot⟩
    rw [abs_le]; exact ⟨by linarith only [not_le.mp hnot], hle⟩
  have hhi : probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c) ≤
      probOddIcc X (fun N => syrLogProcess X c N ≤ ε * Real.sqrt c) -
      probOddIcc X (fun N => syrLogProcess X c N ≤ (-ε - δ) * Real.sqrt c) := by
    rw [← probOddIcc_sub_eq_of_imp_gb X (fun N hle => by
      have : (-ε - δ) * Real.sqrt c ≤ ε * Real.sqrt c := mul_le_mul_of_nonneg_right (by linarith only [hε, hδ]) (le_of_lt hrc)
      linarith only [hle, this])]
    apply probOddIcc_mono; intro N _ habs
    rcases abs_le.mp habs with ⟨hge, hle⟩
    refine ⟨hle, fun hbad => ?_⟩
    have : (-ε - δ) * Real.sqrt c < -(ε * Real.sqrt c) := by rw [sub_mul, neg_mul]; linarith only [mul_pos hδ hrc]
    linarith only [hge, hbad, this]
  have hlip : gaussianCDF (-ε) - gaussianCDF (-ε - δ) ≤ δ := by
    have := gaussianCDF_sub_le_gb (x := -ε) (y := -ε - δ) (by linarith only [hδ])
    linarith only [this]
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hlo, h1.1, h2.2, hη], by dsimp only [δ] at hlip; linarith only [hhi, h1.2, h3.1, hlip, hη]⟩

private theorem syracuse_joint_max_interval_clt_gb {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z ε : ℝ} (hε : 0 < ε) (hεz : ε < z) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        (∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, z * Real.sqrt c ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) ∧
          |syrLogProcess X c N| ≤ ε * Real.sqrt c))
      Filter.atTop (nhds (gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z))) := by
  have hrc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hz0 : 0 ≤ z := by linarith only [hε, hεz]
  rw [Metric.tendsto_atTop]; intro η hη
  set δ : ℝ := η / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp (syracuse_joint_max_endpoint_clt hc0 hc1 hz0 (le_of_lt hεz))) (η / 4) (by positivity)
  obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (syracuse_joint_max_endpoint_clt hc0 hc1 hz0 (by linarith only [hε, hεz] : -ε ≤ z))) (η / 4) (by positivity)
  obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp (syracuse_joint_max_endpoint_clt hc0 hc1 hz0 (by linarith only [hε, hεz, hδ] : -ε - δ ≤ z))) (η / 4) (by positivity)
  refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
  have h1 := abs_lt.mp (by have hd := hX₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX); rwa [Real.dist_eq] at hd)
  have h2 := abs_lt.mp (by have hd := hX₂ X (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX); rwa [Real.dist_eq] at hd)
  have h3 := abs_lt.mp (by have hd := hX₃ X (le_trans (le_max_right _ _) hX); rwa [Real.dist_eq] at hd)
  set Hit : ℕ → Prop := fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, z * Real.sqrt c ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N
  have hlo : probOddIcc X (fun N => Hit N ∧ syrLogProcess X c N ≤ ε * Real.sqrt c) -
      probOddIcc X (fun N => Hit N ∧ syrLogProcess X c N ≤ (-ε) * Real.sqrt c) ≤
      probOddIcc X (fun N => Hit N ∧ |syrLogProcess X c N| ≤ ε * Real.sqrt c) := by
    rw [← probOddIcc_sub_eq_of_imp_gb X (fun N ⟨hh, hle⟩ => ⟨hh, by linarith only [hle, mul_pos hε hrc]⟩)]
    apply probOddIcc_mono; intro N _ ⟨⟨hh, hle⟩, hnot⟩
    refine ⟨hh, abs_le.mpr ⟨?_, hle⟩⟩
    by_contra hlt; push Not at hlt
    exact hnot ⟨hh, by linarith only [hlt]⟩
  have hhi : probOddIcc X (fun N => Hit N ∧ |syrLogProcess X c N| ≤ ε * Real.sqrt c) ≤
      probOddIcc X (fun N => Hit N ∧ syrLogProcess X c N ≤ ε * Real.sqrt c) -
      probOddIcc X (fun N => Hit N ∧ syrLogProcess X c N ≤ (-ε - δ) * Real.sqrt c) := by
    rw [← probOddIcc_sub_eq_of_imp_gb X (fun N ⟨hh, hle⟩ => ⟨hh, by
      have : (-ε - δ) * Real.sqrt c ≤ ε * Real.sqrt c := mul_le_mul_of_nonneg_right (by linarith only [hε, hδ]) (le_of_lt hrc)
      linarith only [hle, this]⟩)]
    apply probOddIcc_mono; intro N _ ⟨hh, habs⟩
    rcases abs_le.mp habs with ⟨hge, hle⟩
    refine ⟨⟨hh, hle⟩, fun ⟨_, hbad⟩ => ?_⟩
    have : (-ε - δ) * Real.sqrt c < -(ε * Real.sqrt c) := by rw [sub_mul, neg_mul]; linarith only [mul_pos hδ hrc]
    linarith only [hge, hbad, this]
  have hlip : gaussianCDF (-ε - 2 * z) - gaussianCDF (-ε - δ - 2 * z) ≤ δ := by
    have := gaussianCDF_sub_le_gb (x := -ε - 2 * z) (y := -ε - δ - 2 * z) (by linarith only [hδ])
    linarith only [this]
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hlo, h1.1, h2.2, hη], by dsimp only [δ] at hlip; linarith only [hhi, h1.2, h3.1, hlip, hη]⟩

private theorem syracuse_joint_max_le_interval_clt_gb {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z ε : ℝ} (hε : 0 < ε) (hεz : ε < z) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ z * Real.sqrt c) ∧
          |syrLogProcess X c N| ≤ ε * Real.sqrt c))
      Filter.atTop (nhds ((gaussianCDF ε - gaussianCDF (-ε)) - (gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z)))) := by
  have hrc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  rw [Metric.tendsto_atTop]; intro η hη
  set δ : ℝ := η / 16
  have hδ : 0 < δ := by positivity
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp (syracuse_endpoint_interval_clt_gb hc0 hc1 hε)) (η / 4) (by positivity)
  obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (syracuse_joint_max_interval_clt_gb hc0 hc1 hε hεz)) (η / 4) (by positivity)
  obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp (syracuse_joint_max_interval_clt_gb hc0 hc1 hε (show ε < z + δ by linarith only [hεz, hδ]))) (η / 4) (by positivity)
  refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
  have h1 := abs_lt.mp (by have hd := hX₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX); rwa [Real.dist_eq] at hd)
  have h2 := abs_lt.mp (by have hd := hX₂ X (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX); rwa [Real.dist_eq] at hd)
  have h3 := abs_lt.mp (by have hd := hX₃ X (le_trans (le_max_right _ _) hX); rwa [Real.dist_eq] at hd)
  have hlo : probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c) -
      probOddIcc X (fun N => (∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, z * Real.sqrt c ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) ∧
        |syrLogProcess X c N| ≤ ε * Real.sqrt c) ≤
      probOddIcc X (fun N => (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ z * Real.sqrt c) ∧
        |syrLogProcess X c N| ≤ ε * Real.sqrt c) := by
    rw [← probOddIcc_sub_eq_of_imp_gb X (fun _ h => h.2)]
    apply probOddIcc_mono; intro N _ ⟨habs, hnot⟩
    refine ⟨fun j hj => ?_, habs⟩
    by_contra hgt; push Not at hgt
    exact hnot ⟨⟨j, hj, le_of_lt hgt⟩, habs⟩
  have hhi : probOddIcc X (fun N => (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ z * Real.sqrt c) ∧
        |syrLogProcess X c N| ≤ ε * Real.sqrt c) ≤
      probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c) -
      probOddIcc X (fun N => (∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, (z + δ) * Real.sqrt c ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) ∧
        |syrLogProcess X c N| ≤ ε * Real.sqrt c) := by
    rw [← probOddIcc_sub_eq_of_imp_gb X (fun _ h => h.2)]
    apply probOddIcc_mono; intro N _ ⟨hall, habs⟩
    refine ⟨habs, fun ⟨⟨j, hj, hge⟩, _⟩ => ?_⟩
    have hle := hall j hj
    have hlt : z * Real.sqrt c < (z + δ) * Real.sqrt c := by rw [add_mul]; linarith only [mul_pos hδ hrc]
    linarith only [hle, hge, hlt]
  have hlip1 : gaussianCDF (ε - 2 * z) - gaussianCDF (ε - 2 * (z + δ)) ≤ 2 * δ := by
    have := gaussianCDF_sub_le_gb (x := ε - 2 * z) (y := ε - 2 * (z + δ)) (by linarith only [hδ])
    linarith only [this]
  have hlip2 : gaussianCDF (-ε - 2 * z) - gaussianCDF (-ε - 2 * (z + δ)) ≤ 2 * δ := by
    have := gaussianCDF_sub_le_gb (x := -ε - 2 * z) (y := -ε - 2 * (z + δ)) (by linarith only [hδ])
    linarith only [this]
  have hmono_neg : gaussianCDF (-ε - 2 * (z + δ)) ≤ gaussianCDF (-ε - 2 * z) :=
    gaussianCDF_mono (by linarith only [hδ])
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hlo, h1.1, h2.2, hη], by dsimp only [δ] at hlip1 hlip2; linarith only [hhi, h1.2, h3.1, hlip1, hlip2, hmono_neg, hη]⟩

/-- Symmetric difference quotient of `gaussianCDF` converges to `gaussianPDF t` as `ε → 0⁺`. -/
private theorem tendsto_gaussianCDF_symm_quotient_gb (t : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ => (gaussianCDF (t + ε) - gaussianCDF (t - ε)) / (2 * ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (gaussianPDF t)) := by
  have hd := hasDerivAt_gaussianCDF t
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  have hright : Filter.Tendsto (fun ε : ℝ => (gaussianCDF (t + ε) - gaussianCDF t) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (gaussianPDF t)) := by
    have hmap : Filter.Tendsto (fun ε : ℝ => t + ε) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin t {t}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Filter.Tendsto (fun ε : ℝ => t + ε) (nhds 0) (nhds (t + 0)) :=
          (continuous_const.add continuous_id).continuousAt
        rw [add_zero] at h1; exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have hpos : 0 < ε := hε; linarith only [hpos]
    have hcomp := hslope.comp hmap
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]
  have hleft : Filter.Tendsto (fun ε : ℝ => (gaussianCDF t - gaussianCDF (t - ε)) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (gaussianPDF t)) := by
    have hmap : Filter.Tendsto (fun ε : ℝ => t - ε) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin t {t}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Filter.Tendsto (fun ε : ℝ => t - ε) (nhds 0) (nhds (t - 0)) :=
          (continuous_const.sub continuous_id).continuousAt
        rw [sub_zero] at h1; exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have hpos : 0 < ε := hε; linarith only [hpos]
    have hcomp := hslope.comp hmap
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hne : ε ≠ 0 := ne_of_gt hε
    simp only [Function.comp_apply, slope_def_field]
    rw [show t - ε - t = -ε by ring]; field_simp [hne]; ring
  have havg := (hright.add hleft).div_const (2 : ℝ)
  rw [show (gaussianPDF t + gaussianPDF t) / 2 = gaussianPDF t by ring] at havg
  refine havg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hne : ε ≠ 0 := ne_of_gt hε
  field_simp [hne]; ring

/-- **Theorem 3.1 (`syracuse_bridge_one_sided_eps_limit`) — Unconditional Finite-`ε` Syracuse Bridge Survival Law**:
For every `0 < c < 1 / log(4/3)` and `0 < ε < z`, conditioning on `|syrLogProcess X c N| ≤ ε √c`:
`lim_{X → ∞} P(max_{j ≤ ⌊c log X⌋} syrLogProcess ≤ z √c | |syrLogProcess(c)| ≤ ε √c) = 1 - (Φ(ε - 2 z) - Φ(-ε - 2 z)) / (Φ(ε) - Φ(-ε))`. -/
theorem syracuse_bridge_one_sided_eps_limit {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z ε : ℝ} (hε : 0 < ε) (hεz : ε < z) :
    Filter.Tendsto
      (fun X : ℕ =>
        probOddIcc X (fun N =>
          (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ z * Real.sqrt c) ∧
            |syrLogProcess X c N| ≤ ε * Real.sqrt c) /
        probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c))
      Filter.atTop
      (nhds (1 - (gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z)) / (gaussianCDF ε - gaussianCDF (-ε)))) := by
  have hnum := syracuse_joint_max_le_interval_clt_gb hc0 hc1 hε hεz
  have hden := syracuse_endpoint_interval_clt_gb hc0 hc1 hε
  have hden_pos : 0 < gaussianCDF ε - gaussianCDF (-ε) :=
    sub_pos.mpr (gaussianCDF_strictMono (by linarith only [hε]))
  have hdiv := hnum.div hden (ne_of_gt hden_pos)
  have hlim : ((gaussianCDF ε - gaussianCDF (-ε)) - (gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z))) /
      (gaussianCDF ε - gaussianCDF (-ε)) =
      1 - (gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z)) / (gaussianCDF ε - gaussianCDF (-ε)) := by
    field_simp [ne_of_gt hden_pos]
  rwa [hlim] at hdiv

/-- **Theorem 3.2 (`tendsto_bridge_rayleigh_ratio`) — Exact Small-`ε` Rayleigh Limit (`1 - exp(-2 z^2)`)**:
For every `z > 0`, as `ε → 0⁺`,
`1 - (Φ(ε - 2 z) - Φ(-ε - 2 z)) / (Φ(ε) - Φ(-ε)) → 1 - exp(-2 z^2)`. -/
theorem tendsto_bridge_rayleigh_ratio {z : ℝ} (_hz : 0 < z) :
    Filter.Tendsto
      (fun ε : ℝ => 1 - (gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z)) / (gaussianCDF ε - gaussianCDF (-ε)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 - Real.exp (-2 * z ^ 2))) := by
  have hnum := tendsto_gaussianCDF_symm_quotient_gb (-2 * z)
  have hden := tendsto_gaussianCDF_symm_quotient_gb 0
  have hdiv := hnum.div hden (ne_of_gt (gaussianPDF_pos 0))
  have hratio : gaussianPDF (-2 * z) / gaussianPDF 0 = Real.exp (-2 * z ^ 2) := by
    unfold gaussianPDF
    have hsqrt_ne : (1 / Real.sqrt (2 * Real.pi)) ≠ 0 := ne_of_gt (div_pos one_pos (Real.sqrt_pos.mpr (by positivity)))
    rw [show -((0 : ℝ) ^ 2 / 2) = 0 by ring, Real.exp_zero, mul_one,
      show -((-2 * z) ^ 2 / 2) = -2 * z ^ 2 by ring, mul_div_cancel_left₀ _ hsqrt_ne]
  rw [hratio] at hdiv
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h2ε : 2 * ε ≠ 0 := ne_of_gt (mul_pos two_pos hε)
  simp only [Pi.div_apply]
  rw [show -2 * z + ε = ε - 2 * z by ring, show -2 * z - ε = -ε - 2 * z by ring,
    zero_add, zero_sub, div_div_div_cancel_right₀ h2ε]

/-- **Theorem 3.3 (`syracuse_bridge_rayleigh_law`) — Unconditional Syracuse One-Sided Rayleigh Brownian Bridge Law**:
For every `0 < c < 1 / log(4/3)` and `z > 0`:
`lim_{ε → 0⁺} lim_{X → ∞} probOddIcc X (max_{j ≤ ⌊c log X⌋} syrLogProcess ≤ z √c | |syrLogProcess(c)| ≤ ε √c) = 1 - exp(-2 z^2)`. -/
theorem syracuse_bridge_rayleigh_law {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 < z) :
    ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        |probOddIcc X (fun N =>
            (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ z * Real.sqrt c) ∧
              |syrLogProcess X c N| ≤ ε * Real.sqrt c) /
          probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c) -
          (1 - Real.exp (-2 * z ^ 2))| < δ := by
  intro δ hδ
  have hray := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_bridge_rayleigh_ratio hz) (δ / 2) (by positivity)
  rcases hray with ⟨ε₁, hε₁, hray_bd⟩
  refine ⟨min ε₁ z, lt_min hε₁ hz, fun ε hε_pos hε_lt => ?_⟩
  have hε_lt_ε₁ : ε < ε₁ := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_lt_z : ε < z := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hdist_ε : |(1 - (gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z)) / (gaussianCDF ε - gaussianCDF (-ε))) -
      (1 - Real.exp (-2 * z ^ 2))| < δ / 2 := by
    have h1 := hray_bd hε_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_ε₁)
    rwa [Real.dist_eq] at h1
  obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (syracuse_bridge_one_sided_eps_limit hc0 hc1 hε_pos hε_lt_z)) (δ / 2) (by positivity)
  refine ⟨X₀, fun X hX => ?_⟩
  have hdist_X := hX₀ X hX
  rw [Real.dist_eq] at hdist_X
  have htri := abs_add_le
    (probOddIcc X (fun N =>
        (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ z * Real.sqrt c) ∧
          |syrLogProcess X c N| ≤ ε * Real.sqrt c) /
      probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c) -
      (1 - (gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z)) / (gaussianCDF ε - gaussianCDF (-ε))))
    ((1 - (gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z)) / (gaussianCDF ε - gaussianCDF (-ε))) -
      (1 - Real.exp (-2 * z ^ 2)))
  have hrew : (probOddIcc X (fun N =>
        (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ z * Real.sqrt c) ∧
          |syrLogProcess X c N| ≤ ε * Real.sqrt c) /
      probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c) -
      (1 - (gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z)) / (gaussianCDF ε - gaussianCDF (-ε)))) +
    ((1 - (gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z)) / (gaussianCDF ε - gaussianCDF (-ε))) -
      (1 - Real.exp (-2 * z ^ 2))) =
    probOddIcc X (fun N =>
        (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ z * Real.sqrt c) ∧
          |syrLogProcess X c N| ≤ ε * Real.sqrt c) /
      probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c) -
      (1 - Real.exp (-2 * z ^ 2)) := by ring
  rw [hrew] at htri
  linarith only [htri, hdist_X, hdist_ε]

/-- **Theorem 3.4 (`syracuse_bridge_rayleigh_exceedance_law`) — Unconditional Syracuse Bridge Exceedance Law (`exp(-2 z^2)`)**:
For every `0 < c < 1 / log(4/3)` and `z > 0`:
`lim_{ε → 0⁺} lim_{X → ∞} probOddIcc X ((∃ j ≤ ⌊c log X⌋, z √c ≤ syrLogProcess) | |syrLogProcess(c)| ≤ ε √c) = exp(-2 z^2)`. -/
theorem syracuse_bridge_rayleigh_exceedance_law {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 < z) :
    ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        |probOddIcc X (fun N =>
            (∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, z * Real.sqrt c ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) ∧
              |syrLogProcess X c N| ≤ ε * Real.sqrt c) /
          probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c) -
          Real.exp (-2 * z ^ 2)| < δ := by
  intro δ hδ
  have hnum_lim : Filter.Tendsto
      (fun ε : ℝ => (gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z)) / (gaussianCDF ε - gaussianCDF (-ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-2 * z ^ 2))) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_bridge_rayleigh_ratio hz)
    simpa [sub_sub_cancel] using h1
  rcases Metric.tendsto_nhdsWithin_nhds.mp hnum_lim (δ / 2) (by positivity) with ⟨ε₁, hε₁, hray_bd⟩
  refine ⟨min ε₁ z, lt_min hε₁ hz, fun ε hε_pos hε_lt => ?_⟩
  have hε_lt_ε₁ : ε < ε₁ := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_lt_z : ε < z := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hdist_ε : |(gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z)) / (gaussianCDF ε - gaussianCDF (-ε)) -
      Real.exp (-2 * z ^ 2)| < δ / 2 := by
    have h1 := hray_bd hε_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_ε₁)
    rwa [Real.dist_eq] at h1
  have hden_pos : 0 < gaussianCDF ε - gaussianCDF (-ε) :=
    sub_pos.mpr (gaussianCDF_strictMono (by linarith only [hε_pos]))
  have hlim_X := (syracuse_joint_max_interval_clt_gb hc0 hc1 hε_pos hε_lt_z).div
    (syracuse_endpoint_interval_clt_gb hc0 hc1 hε_pos) (ne_of_gt hden_pos)
  obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp hlim_X) (δ / 2) (by positivity)
  refine ⟨X₀, fun X hX => ?_⟩
  have hdist_X := hX₀ X hX; rw [Real.dist_eq] at hdist_X; dsimp only [Pi.div_apply] at hdist_X
  have htri := abs_add_le
    (probOddIcc X (fun N =>
        (∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, z * Real.sqrt c ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) ∧
          |syrLogProcess X c N| ≤ ε * Real.sqrt c) /
      probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c) -
      (gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z)) / (gaussianCDF ε - gaussianCDF (-ε)))
    ((gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z)) / (gaussianCDF ε - gaussianCDF (-ε)) -
      Real.exp (-2 * z ^ 2))
  have hrew : (probOddIcc X (fun N =>
        (∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, z * Real.sqrt c ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) ∧
          |syrLogProcess X c N| ≤ ε * Real.sqrt c) /
      probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c) -
      (gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z)) / (gaussianCDF ε - gaussianCDF (-ε))) +
    ((gaussianCDF (ε - 2 * z) - gaussianCDF (-ε - 2 * z)) / (gaussianCDF ε - gaussianCDF (-ε)) -
      Real.exp (-2 * z ^ 2)) =
    probOddIcc X (fun N =>
        (∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, z * Real.sqrt c ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) ∧
          |syrLogProcess X c N| ≤ ε * Real.sqrt c) /
      probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c) -
      Real.exp (-2 * z ^ 2) := by ring
  rw [hrew] at htri
  linarith only [htri, hdist_X, hdist_ε]

end OneSidedRayleighBridgeLaws


/-! ## §4. Unconditional Two-Sided Kolmogorov–Smirnov Brownian Bridge Law (`1 - 2 ∑_{k ≥ 1} (-1)^{k-1} exp(-2 k^2 z^2)`) -/

section KolmogorovSmirnovBridgeLaws

open scoped Classical

/-! ### Part 4A. Zero-Infinite-Series Kolmogorov–Smirnov Bridge Distribution (`ksBridgeCDF`) -/

/-- `M`-th alternating truncation of the Kolmogorov–Smirnov Brownian bridge CDF:
`ksBridgeCDFTrunc M z = 1 + 2 ∑_{k = 1}^M (-1)^k exp(-2 k^2 z^2) = 1 - 2 ∑_{k = 1}^M (-1)^{k-1} exp(-2 k^2 z^2)`. -/
def ksBridgeCDFTrunc (M : ℕ) (z : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * z ^ 2)

/-- Exact zero-infinite-series Kolmogorov–Smirnov Brownian bridge CDF:
`ksBridgeCDF z = 0` for `z ≤ 0`, and `sSup { ksBridgeCDFTrunc (2 j + 1) z | j : ℕ }` for `z > 0`. -/
def ksBridgeCDF (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else sSup (Set.range (fun j : ℕ => ksBridgeCDFTrunc (2 * j + 1) z))

theorem ksBridgeCDF_nonpos {z : ℝ} (hz : z ≤ 0) : ksBridgeCDF z = 0 := by
  unfold ksBridgeCDF; simp only [hz, ↓reduceIte]

/-- General finite-alternating sandwich lemma: if `a : ℕ → ℝ` is nonnegative and strictly decreasing
on `k ≥ 1`, and `T M = c + ∑_{k = 1}^M (-1)^k a k`, then every odd truncation `T (2 j + 1)` lies
below every even truncation `T (2 k)`, odd truncations increase, even truncations decrease,
and `sSup { T (2 j + 1) | j : ℕ }` is sandwiched between `T (2 j + 1)` and `T (2 j)`. -/
private theorem alt_trunc_sandwich_gb (c : ℝ) (a : ℕ → ℝ)
    (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ a k)
    (hanti : ∀ k : ℕ, 1 ≤ k → a (k + 1) < a k) :
    let T : ℕ → ℝ := fun M => c + ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ k * a k
    ∀ j : ℕ, T (2 * j + 1) ≤ sSup (Set.range (fun i : ℕ => T (2 * i + 1))) ∧
      sSup (Set.range (fun i : ℕ => T (2 * i + 1))) ≤ T (2 * j) := by
  intro T
  have hstep : ∀ M : ℕ, T (M + 1) = T M + (-1 : ℝ) ^ (M + 1) * a (M + 1) := by
    intro M; dsimp only [T]
    have hI : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hI, Finset.sum_insert hnot]; ring
  have hodd_mono_step : ∀ j : ℕ, T (2 * j + 1) ≤ T (2 * (j + 1) + 1) := by
    intro j
    rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, hstep (2 * j + 2),
      show 2 * j + 2 = (2 * j + 1) + 1 by omega, hstep (2 * j + 1)]
    have hev : (-1 : ℝ) ^ (2 * j + 2) = 1 := by rw [show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul]; norm_num
    have hod : (-1 : ℝ) ^ (2 * j + 2 + 1) = -1 := by rw [pow_succ, hev]; norm_num
    have hdec := hanti (2 * j + 2) (by omega)
    rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, hev, hod]
    linarith only [hdec]
  have heven_anti_step : ∀ j : ℕ, T (2 * (j + 1)) ≤ T (2 * j) := by
    intro j
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, hstep (2 * j + 1), hstep (2 * j)]
    have hod : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hev : (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 := by rw [pow_succ, hod]; norm_num
    have hdec := hanti (2 * j + 1) (by omega)
    rw [hod, hev]; linarith only [hdec]
  have hodd_mono : Monotone (fun j : ℕ => T (2 * j + 1)) := monotone_nat_of_le_succ hodd_mono_step
  have heven_anti : Antitone (fun j : ℕ => T (2 * j)) := antitone_nat_of_succ_le heven_anti_step
  have hodd_le_even_same : ∀ m : ℕ, T (2 * m + 1) ≤ T (2 * m) := by
    intro m; rw [hstep (2 * m)]
    have hod : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hnn := hnonneg (2 * m + 1) (by omega)
    rw [hod]; linarith only [hnn]
  have hodd_le_even : ∀ i j : ℕ, T (2 * i + 1) ≤ T (2 * j) := by
    intro i j
    exact le_trans (hodd_mono (le_max_left i j))
      (le_trans (hodd_le_even_same (max i j)) (heven_anti (le_max_right i j)))
  intro j
  have hbdd : BddAbove (Set.range (fun i : ℕ => T (2 * i + 1))) :=
    ⟨T (2 * j), by rintro _ ⟨i, rfl⟩; exact hodd_le_even i j⟩
  exact ⟨le_csSup hbdd ⟨j, rfl⟩, csSup_le (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact hodd_le_even i j)⟩

/-- **Theorem 4.1 (`ksBridgeCDF_sandwich`) — Exact Finite Alternating Sandwich for `ksBridgeCDF`**:
For every `z > 0` and every `j : ℕ`,
`ksBridgeCDFTrunc (2 * j + 1) z ≤ ksBridgeCDF z ≤ ksBridgeCDFTrunc (2 * j) z`. -/
theorem ksBridgeCDF_sandwich {z : ℝ} (hz : 0 < z) (j : ℕ) :
    ksBridgeCDFTrunc (2 * j + 1) z ≤ ksBridgeCDF z ∧ ksBridgeCDF z ≤ ksBridgeCDFTrunc (2 * j) z := by
  have hnot : ¬ z ≤ 0 := not_le.mpr hz
  unfold ksBridgeCDF; simp only [hnot, ↓reduceIte]
  have hrew : ∀ M : ℕ, ksBridgeCDFTrunc M z =
      1 + ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ k * (2 * Real.exp (-2 * (k : ℝ) ^ 2 * z ^ 2)) := by
    intro M; unfold ksBridgeCDFTrunc; rw [Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  have hsand := alt_trunc_sandwich_gb 1 (fun k => 2 * Real.exp (-2 * (k : ℝ) ^ 2 * z ^ 2))
    (fun k _ => by positivity)
    (fun k _ => by
      have hk1 : (k : ℝ) ^ 2 < ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
      have hz2 : 0 < z ^ 2 := sq_pos_of_pos hz
      have hexp : Real.exp (-2 * ((k + 1 : ℕ) : ℝ) ^ 2 * z ^ 2) < Real.exp (-2 * (k : ℝ) ^ 2 * z ^ 2) :=
        Real.exp_lt_exp.mpr (by nlinarith only [hk1, hz2])
      linarith only [hexp]) j
  simpa only [← hrew] using hsand

theorem ksBridgeCDF_le_one (z : ℝ) : ksBridgeCDF z ≤ 1 := by
  by_cases hz : z ≤ 0
  · rw [ksBridgeCDF_nonpos hz]; norm_num
  · have h := (ksBridgeCDF_sandwich (not_le.mp hz) 0).2
    simpa [ksBridgeCDFTrunc] using h

/-! ### Part 4B. Exact Discrete Two-Sided Bridge Reflection (`ssrw_two_sided_bridge_reflection`) -/

private theorem ssrwPos_ivt_up_gb {N : ℕ} (w : Fin N → Bool) :
    ∀ {a b : ℕ} {L : ℤ}, a ≤ b → b ≤ N → ssrwPos a w ≤ L → L ≤ ssrwPos b w →
      ∃ k : ℕ, a ≤ k ∧ k ≤ b ∧ ssrwPos k w = L := by
  intro a b; induction b with
  | zero =>
      intro L hab _ hlo hhi
      have ha0 : a = 0 := by omega
      subst ha0; exact ⟨0, le_rfl, le_rfl, by omega⟩
  | succ b ih =>
      intro L hab hbN hlo hhi
      by_cases h1 : a = b + 1
      · subst h1; exact ⟨b + 1, le_rfl, le_rfl, by omega⟩
      · have hab' : a ≤ b := by omega
        by_cases hL : L ≤ ssrwPos b w
        · rcases ih hab' (by omega) hlo hL with ⟨k, hak, hkb, hkL⟩
          exact ⟨k, hak, by omega, hkL⟩
        · have hstep := ssrwPos_succ (by omega : b < N) w
          have hst_le : ssrwStep (w ⟨b, by omega⟩) ≤ 1 := by cases w ⟨b, by omega⟩ <;> simp [ssrwStep]
          exact ⟨b + 1, hab, le_rfl, by omega⟩

private theorem ssrwReflectAt_invol_gb {N : ℕ} (τ : ℕ) (w : Fin N → Bool) :
    ssrwReflectAt τ (ssrwReflectAt τ w) = w := by
  funext i; unfold ssrwReflectAt; by_cases h : i.val < τ <;> simp [h]

private theorem ssrwPos_reflectAt_le_gb {N : ℕ} {τ k : ℕ} (hk : k ≤ τ) (w : Fin N → Bool) :
    ssrwPos k (ssrwReflectAt τ w) = ssrwPos k w := by
  unfold ssrwPos ssrwReflectAt
  apply Finset.sum_congr rfl; intro i hi
  have hik : i.val < k := (Finset.mem_filter.mp hi).2
  have hiτ : i.val < τ := lt_of_lt_of_le hik hk
  simp [hiτ]

private theorem ssrwPos_reflectAt_ge_gb {N : ℕ} {τ k : ℕ} (hτk : τ ≤ k) (hkN : k ≤ N) (w : Fin N → Bool) :
    ssrwPos k (ssrwReflectAt τ w) = 2 * ssrwPos τ w - ssrwPos k w := by
  induction k, hτk using Nat.le_induction with
  | base => rw [ssrwPos_reflectAt_le_gb le_rfl w]; ring
  | succ k hτk ih =>
      have hklt : k < N := by omega
      rw [ssrwPos_succ hklt (ssrwReflectAt τ w), ssrwPos_succ hklt w, ih (by omega)]
      have hnot : ¬ k < τ := by omega
      have hst : ssrwReflectAt τ w ⟨k, hklt⟩ = !(w ⟨k, hklt⟩) := by unfold ssrwReflectAt; simp [hnot]
      rw [hst]; cases w ⟨k, hklt⟩ <;> simp [ssrwStep] <;> ring

private def HasTargetSeq_gb {N : ℕ} : ℕ → List ℤ → (Fin N → Bool) → Prop
  | _, [], _ => True
  | t₀, L :: rest, w => ∃ τ : ℕ, t₀ ≤ τ ∧ τ ≤ N ∧ ssrwPos τ w = L ∧ HasTargetSeq_gb τ rest w

private theorem hasTargetSeq_mono_time_gb {N : ℕ} {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) :
    ∀ {Ls : List ℤ} {w : Fin N → Bool}, HasTargetSeq_gb t₂ Ls w → HasTargetSeq_gb t₁ Ls w
  | [], _, _ => trivial
  | _ :: _, _, ⟨τ, h2τ, hτN, hτL, hrest⟩ => ⟨τ, le_trans h12 h2τ, hτN, hτL, hrest⟩

private theorem hasTargetSeq_neg_gb {N : ℕ} :
    ∀ (t₀ : ℕ) (Ls : List ℤ) (w : Fin N → Bool),
      HasTargetSeq_gb t₀ (Ls.map (fun x => -x)) (fun i => !(w i)) ↔ HasTargetSeq_gb t₀ Ls w
  | _, [], _ => Iff.rfl
  | t₀, L :: rest, w => by
      simp only [List.map_cons, HasTargetSeq_gb]
      refine exists_congr fun τ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (hasTargetSeq_neg_gb τ rest w)))
      rw [ssrwPos_neg]; omega

private theorem hasTargetSeq_reflectAt_gb {N : ℕ} {τ : ℕ} (hτN : τ ≤ N) (L₀ : ℤ) (w : Fin N → Bool)
    (hτL : ssrwPos τ w = L₀) :
    ∀ (Ls : List ℤ) (t : ℕ), τ ≤ t →
      (HasTargetSeq_gb t Ls w ↔ HasTargetSeq_gb t (Ls.map (fun x => 2 * L₀ - x)) (ssrwReflectAt τ w))
  | [], _, _ => Iff.rfl
  | L :: rest, t, hτt => by
      simp only [List.map_cons, HasTargetSeq_gb]
      refine exists_congr fun s => and_congr_right fun hts => and_congr_right fun hsN => ?_
      have hτs : τ ≤ s := le_trans hτt hts
      refine and_congr ?_ (hasTargetSeq_reflectAt_gb hτN L₀ w hτL rest s hτs)
      rw [ssrwPos_reflectAt_ge_gb hτs hsN w, hτL]; omega

private def zigzag_gb : ℤ → ℤ → ℕ → List ℤ
  | _, _, 0 => []
  | a, b, r + 1 => a :: zigzag_gb b a r

private theorem zigzag_map_gb (f : ℤ → ℤ) : ∀ (a b : ℤ) (r : ℕ),
    (zigzag_gb a b r).map f = zigzag_gb (f a) (f b) r
  | _, _, 0 => rfl
  | a, b, r + 1 => by simp [zigzag_gb, zigzag_map_gb f b a r]

/-- Single-step reflection bijection for `HasTargetSeq_gb 0 (L₀ :: Ls) w ∧ Q (ssrwPos N w)`:
reflecting at the FIRST hitting time of `L₀` maps `Ls ↦ Ls.map (2 L₀ - ·)` and `W_N ↦ 2 L₀ - W_N`. -/
private theorem ssrwProb_reflect_targetSeq_and_end_gb (N : ℕ) (L₀ : ℤ) (Ls : List ℤ) (Q : ℤ → Prop) :
    ssrwProb N (fun w => HasTargetSeq_gb 0 (L₀ :: Ls) w ∧ Q (ssrwPos N w)) =
      ssrwProb N (fun w => HasTargetSeq_gb 0 (L₀ :: Ls.map (fun x => 2 * L₀ - x)) w ∧ Q (2 * L₀ - ssrwPos N w)) := by
  unfold ssrwProb; congr 1; norm_cast
  let τOf : (Fin N → Bool) → ℕ := fun w =>
    if h : ∃ k, k ≤ N ∧ ssrwPos k w = L₀ then Nat.find h else 0
  have hτ_spec : ∀ w, (∃ k, k ≤ N ∧ ssrwPos k w = L₀) →
      τOf w ≤ N ∧ ssrwPos (τOf w) w = L₀ ∧ ∀ k < τOf w, ssrwPos k w ≠ L₀ := by
    intro w hw
    have hspec := Nat.find_spec hw
    have hmin : ∀ k < Nat.find hw, ssrwPos k w ≠ L₀ := fun k hk hEq =>
      Nat.find_min hw hk ⟨le_trans (le_of_lt hk) hspec.1, hEq⟩
    dsimp only [τOf]; simp only [hw, ↓reduceDIte]
    exact ⟨hspec.1, hspec.2, hmin⟩
  have hτ_inv : ∀ w, (∃ k, k ≤ N ∧ ssrwPos k w = L₀) → τOf (ssrwReflectAt (τOf w) w) = τOf w := by
    intro w hw
    rcases hτ_spec w hw with ⟨hτN, hτL, hτmin⟩
    have hw' : ∃ k, k ≤ N ∧ ssrwPos k (ssrwReflectAt (τOf w) w) = L₀ :=
      ⟨τOf w, hτN, by rw [ssrwPos_reflectAt_le_gb le_rfl w]; exact hτL⟩
    rcases hτ_spec (ssrwReflectAt (τOf w) w) hw' with ⟨_, hτ'L, hτ'min⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ssrwPos_reflectAt_le_gb (le_of_lt hlt) w] at hτ'L
      exact hτmin _ hlt hτ'L
    · exact hτ'min _ hgt (by rw [ssrwPos_reflectAt_le_gb le_rfl w]; exact hτL)
  have hfirst_iff : ∀ (M : List ℤ) (w : Fin N → Bool),
      HasTargetSeq_gb 0 (L₀ :: M) w ↔
        (∃ k, k ≤ N ∧ ssrwPos k w = L₀) ∧ HasTargetSeq_gb (τOf w) M w := by
    intro M w; constructor
    · rintro ⟨τ, _, hτN, hτL, hrest⟩
      have hhit : ∃ k, k ≤ N ∧ ssrwPos k w = L₀ := ⟨τ, hτN, hτL⟩
      rcases hτ_spec w hhit with ⟨_, _, hτmin⟩
      have hle : τOf w ≤ τ := by
        by_contra hlt; exact hτmin τ (not_le.mp hlt) hτL
      exact ⟨hhit, hasTargetSeq_mono_time_gb hle hrest⟩
    · rintro ⟨hhit, hrest⟩
      rcases hτ_spec w hhit with ⟨hτN, hτL, _⟩
      exact ⟨τOf w, Nat.zero_le _, hτN, hτL, hrest⟩
  have hbij : ((Finset.univ : Finset (Fin N → Bool)).filter (fun w => HasTargetSeq_gb 0 (L₀ :: Ls) w ∧ Q (ssrwPos N w))).card =
      ((Finset.univ : Finset (Fin N → Bool)).filter (fun w => HasTargetSeq_gb 0 (L₀ :: Ls.map (fun x => 2 * L₀ - x)) w ∧ Q (2 * L₀ - ssrwPos N w))).card := by
    refine Finset.card_bij (fun w _ => ssrwReflectAt (τOf w) w) ?_ ?_ ?_
    · intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hseq, hQ⟩
      rcases (hfirst_iff Ls w).mp hseq with ⟨hhit, hrest⟩
      rcases hτ_spec w hhit with ⟨hτN, hτL, _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [hfirst_iff, hτ_inv w hhit]
        refine ⟨⟨τOf w, hτN, by rw [ssrwPos_reflectAt_le_gb le_rfl w]; exact hτL⟩, ?_⟩
        exact (hasTargetSeq_reflectAt_gb hτN L₀ w hτL Ls (τOf w) le_rfl).mp hrest
      · rw [ssrwPos_reflectAt_ge_gb hτN le_rfl w, hτL]
        simpa [sub_sub_cancel] using hQ
    · intro w₁ hw₁ w₂ hw₂ heq
      have hhit₁ := ((hfirst_iff Ls w₁).mp (Finset.mem_filter.mp hw₁).2.1).1
      have hhit₂ := ((hfirst_iff Ls w₂).mp (Finset.mem_filter.mp hw₂).2.1).1
      have hτeq : τOf w₁ = τOf w₂ := by
        rw [← hτ_inv w₁ hhit₁, heq, hτ_inv w₂ hhit₂]
      have hinv := congrArg (ssrwReflectAt (τOf w₁)) heq
      rw [ssrwReflectAt_invol_gb, hτeq, ssrwReflectAt_invol_gb] at hinv; exact hinv
    · intro w' hw'
      rcases (Finset.mem_filter.mp hw').2 with ⟨hseq', hQ'⟩
      rcases (hfirst_iff _ w').mp hseq' with ⟨hhit', hrest'⟩
      rcases hτ_spec w' hhit' with ⟨hτN', hτL', _⟩
      set w : Fin N → Bool := ssrwReflectAt (τOf w') w'
      have hτ_eq : τOf w = τOf w' := hτ_inv w' hhit'
      have hhit : ∃ k, k ≤ N ∧ ssrwPos k w = L₀ :=
        ⟨τOf w', hτN', by dsimp only [w]; rw [ssrwPos_reflectAt_le_gb le_rfl w']; exact hτL'⟩
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [hfirst_iff, hτ_eq]
        refine ⟨hhit, ?_⟩
        have h1 := (hasTargetSeq_reflectAt_gb hτN' L₀ w (by dsimp only [w]; rw [ssrwPos_reflectAt_le_gb le_rfl w']; exact hτL')
          Ls (τOf w') le_rfl).mpr
        dsimp only [w] at h1; rw [ssrwReflectAt_invol_gb] at h1; exact h1 hrest'
      · dsimp only [w]; rw [ssrwPos_reflectAt_ge_gb hτN' le_rfl w', hτL']; exact hQ'
      · dsimp only [w]; rw [hτ_eq, ssrwReflectAt_invol_gb]
  convert hbij using 2; ext w; simp

/-- Iterated reflection collapse with endpoint interval `|W_N - (2k - 2) h| ≤ E` (`0 ≤ E < h`):
hitting `zigzag ((2k-1) h) ((2k-3) h) (m + 1)` AND ending in `|W_N - (2k - 2) h| ≤ E` has the EXACT
same probability as simply ending in `|W_N - 2(k + m) h| ≤ E`! -/
private theorem ssrwProb_zigzag_and_end_eq_gb (N : ℕ) {h E : ℤ} (hh : 1 ≤ h) (hE0 : 0 ≤ E) (hEh : E < h) :
    ∀ (m k : ℕ), 1 ≤ k →
      ssrwProb N (fun w =>
        HasTargetSeq_gb 0 (zigzag_gb (((2 * k - 1 : ℕ) : ℤ) * h) (((2 * k : ℤ) - 3) * h) (m + 1)) w ∧
          |ssrwPos N w - ((2 * k - 2 : ℕ) : ℤ) * h| ≤ E) =
      ssrwProb N (fun w => |ssrwPos N w - 2 * ((k + m : ℕ) : ℤ) * h| ≤ E)
  | 0, k, hk => by
      simp only [zigzag_gb, add_zero]
      rw [ssrwProb_reflect_targetSeq_and_end_gb N (((2 * k - 1 : ℕ) : ℤ) * h) []
        (fun x => |x - ((2 * k - 2 : ℕ) : ℤ) * h| ≤ E)]
      simp only [List.map_nil]
      apply ssrwProb_congr; intro w
      have hmid : 2 * (((2 * k - 1 : ℕ) : ℤ) * h) - ssrwPos N w - ((2 * k - 2 : ℕ) : ℤ) * h =
          -(ssrwPos N w - 2 * (k : ℤ) * h) := by
        have h1 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
        have h2 : ((2 * k - 2 : ℕ) : ℤ) = 2 * (k : ℤ) - 2 := by omega
        rw [h1, h2]; ring
      rw [hmid, abs_neg]
      constructor
      · exact fun h => h.2
      · intro hend
        refine ⟨?_, hend⟩
        -- Since `E < h`, `W_N ≥ 2 k h - E > (2 k - 1) h ≥ h > 0 = W_0`, so Discrete IVT guarantees hitting `(2k-1)h`!
        have hlo : ssrwPos 0 w ≤ ((2 * k - 1 : ℕ) : ℤ) * h := by
          rw [ssrwPos_zero]; exact mul_nonneg (by omega) (by omega)
        have hhi : ((2 * k - 1 : ℕ) : ℤ) * h ≤ ssrwPos N w := by
          have h1 := (abs_le.mp hend).1
          have h2 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
          rw [h2]; nlinarith only [h1, hEh, hh]
        rcases ssrwPos_ivt_up_gb w (Nat.zero_le N) le_rfl hlo hhi with ⟨τ, _, hτN, hτL⟩
        exact ⟨τ, Nat.zero_le _, hτN, hτL, trivial⟩
  | m + 1, k, hk => by
      rw [zigzag_gb]
      rw [ssrwProb_reflect_targetSeq_and_end_gb N (((2 * k - 1 : ℕ) : ℤ) * h) _
        (fun x => |x - ((2 * k - 2 : ℕ) : ℤ) * h| ≤ E)]
      rw [zigzag_map_gb]
      have ha : 2 * (((2 * k - 1 : ℕ) : ℤ) * h) - (((2 * k : ℤ) - 3) * h) = ((2 * (k + 1) - 1 : ℕ) : ℤ) * h := by
        have h1 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
        have h2 : ((2 * (k + 1) - 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by omega
        rw [h1, h2]; ring
      have hb : 2 * (((2 * k - 1 : ℕ) : ℤ) * h) - (((2 * k - 1 : ℕ) : ℤ) * h) = ((2 * (k + 1) : ℤ) - 3) * h := by
        have h1 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
        rw [h1]; ring
      have hend_eq : ∀ x : ℤ, |2 * (((2 * k - 1 : ℕ) : ℤ) * h) - x - ((2 * k - 2 : ℕ) : ℤ) * h| =
          |x - ((2 * (k + 1) - 2 : ℕ) : ℤ) * h| := by
        intro x
        have h1 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
        have h2 : ((2 * k - 2 : ℕ) : ℤ) = 2 * (k : ℤ) - 2 := by omega
        have h3 : ((2 * (k + 1) - 2 : ℕ) : ℤ) = 2 * (k : ℤ) := by omega
        rw [show 2 * (((2 * k - 1 : ℕ) : ℤ) * h) - x - ((2 * k - 2 : ℕ) : ℤ) * h =
          -(x - ((2 * (k + 1) - 2 : ℕ) : ℤ) * h) by rw [h1, h2, h3]; ring, abs_neg]
      rw [ha, hb]
      -- Drop redundant leading `(2k - 1) h` before `(2(k + 1) - 1) h` via Discrete IVT!
      have hdrop : ssrwProb N (fun w =>
          HasTargetSeq_gb 0 (((2 * k - 1 : ℕ) : ℤ) * h ::
            zigzag_gb (((2 * (k + 1) - 1 : ℕ) : ℤ) * h) (((2 * (k + 1) : ℤ) - 3) * h) (m + 1)) w ∧
            |2 * (((2 * k - 1 : ℕ) : ℤ) * h) - ssrwPos N w - ((2 * k - 2 : ℕ) : ℤ) * h| ≤ E) =
          ssrwProb N (fun w =>
            HasTargetSeq_gb 0 (zigzag_gb (((2 * (k + 1) - 1 : ℕ) : ℤ) * h) (((2 * (k + 1) : ℤ) - 3) * h) (m + 1)) w ∧
              |ssrwPos N w - ((2 * (k + 1) - 2 : ℕ) : ℤ) * h| ≤ E) := by
        apply ssrwProb_congr; intro w; rw [hend_eq]
        refine and_congr ?_ Iff.rfl
        simp only [zigzag_gb, HasTargetSeq_gb]; constructor
        · rintro ⟨τ₁, _, _, _, τ₂, h12, h2N, h2L, hrest⟩
          exact ⟨τ₂, Nat.zero_le _, h2N, h2L, hrest⟩
        · rintro ⟨τ₂, _, h2N, h2L, hrest⟩
          have hlo : ssrwPos 0 w ≤ ((2 * k - 1 : ℕ) : ℤ) * h := by
            rw [ssrwPos_zero]; exact mul_nonneg (by omega) (by omega)
          have hhi : ((2 * k - 1 : ℕ) : ℤ) * h ≤ ssrwPos τ₂ w := by
            rw [h2L]; exact mul_le_mul_of_nonneg_right (by omega) (by omega)
          rcases ssrwPos_ivt_up_gb w (Nat.zero_le τ₂) h2N hlo hhi with ⟨τ₁, _, h12, h1L⟩
          exact ⟨τ₁, Nat.zero_le _, le_trans h12 h2N, h1L, τ₂, h12, h2N, h2L, hrest⟩
      rw [hdrop, show (2 * ((k : ℤ) + 1) - 3) = (2 * ((k + 1 : ℕ) : ℤ) - 3) by push_cast; ring,
        ssrwProb_zigzag_and_end_eq_gb N hh hE0 hEh m (k + 1) (by omega)]
      congr 1; funext w; rw [show k + 1 + m = k + (m + 1) by omega]

/-- **Theorem 4.2 (`ssrw_two_sided_bridge_reflection`) — Exact Finite Alternating Two-Sided Bridge Reflection Identity**:
For every `N : ℕ`, `1 ≤ h`, and `0 ≤ E < h`:
`P((∀ k ≤ N, |W_k| < h) ∧ |W_N| ≤ E) = P(|W_N| ≤ E) + 2 ∑_{r = 1}^N (-1)^r P(|W_N - 2 r h| ≤ E)`. -/
theorem ssrw_two_sided_bridge_reflection (N : ℕ) {h E : ℤ} (hh : 1 ≤ h) (hE0 : 0 ≤ E) (hEh : E < h) :
    ssrwProb N (fun w => (∀ k ≤ N, |ssrwPos k w| < h) ∧ |ssrwPos N w| ≤ E) =
      ssrwProb N (fun w => |ssrwPos N w| ≤ E) +
        2 * ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * h| ≤ E) := by
  let Apos : ℕ → (Fin N → Bool) → Prop := fun r w => HasTargetSeq_gb 0 (zigzag_gb h (-h) r) w
  let Aneg : ℕ → (Fin N → Bool) → Prop := fun r w => HasTargetSeq_gb 0 (zigzag_gb (-h) h r) w
  have hsteps_aux : ∀ (r : ℕ) (a b : ℤ) (t₀ : ℕ) (w : Fin N → Bool),
      t₀ ≤ N → ssrwPos t₀ w ≠ a → a ≠ b → HasTargetSeq_gb t₀ (zigzag_gb a b r) w → t₀ + r ≤ N := by
    intro r; induction r with
    | zero => intro _ _ _ _ _ _ _ _; omega
    | succ r ih =>
        intro a b t₀ w _ hne0 hab ⟨τ, htτ, hτN, hτa, hrest⟩
        have hlt : t₀ < τ := by
          by_contra hle; have heq : t₀ = τ := by omega
          subst heq; exact hne0 hτa
        have hsub := ih b a τ w hτN (by rw [hτa]; exact hab) hab.symm hrest; omega
  have hlen_le_N : ∀ (r : ℕ) (a b : ℤ) (w : Fin N → Bool),
      a ≠ 0 → a ≠ b → HasTargetSeq_gb 0 (zigzag_gb a b r) w → r ≤ N := by
    intro r a b w ha0 hab hseq
    have h := hsteps_aux r a b 0 w (Nat.zero_le N) (by rw [ssrwPos_zero]; exact ha0.symm) hab hseq; omega
  have hdrop_last : ∀ (r : ℕ) (a b : ℤ) (t₀ : ℕ) (w : Fin N → Bool),
      HasTargetSeq_gb t₀ (zigzag_gb a b (r + 1)) w → HasTargetSeq_gb t₀ (zigzag_gb a b r) w := by
    intro r; induction r with
    | zero => intro _ _ _ _ _; trivial
    | succ r ih => intro a b t₀ w ⟨τ, htτ, hτN, hτa, hrest⟩; exact ⟨τ, htτ, hτN, hτa, ih b a τ w hrest⟩
  have hpos_to_neg : ∀ (r : ℕ) (w : Fin N → Bool), Apos (r + 1) w → Aneg r w := by
    intro r w ⟨τ, _, _, _, hrest⟩; exact hasTargetSeq_mono_time_gb (Nat.zero_le τ) hrest
  have hneg_to_pos : ∀ (r : ℕ) (w : Fin N → Bool), Aneg (r + 1) w → Apos r w := by
    intro r w ⟨τ, _, _, _, hrest⟩; exact hasTargetSeq_mono_time_gb (Nat.zero_le τ) hrest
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
  -- Pointwise exact alternating indicator identity for `1_{∀ k ≤ N, |W_k| < h}`!
  have hpt : ∀ w : Fin N → Bool,
      (if ∀ k ≤ N, |ssrwPos k w| < h then (1 : ℝ) else 0) =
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
          rw [show m + 1 - 1 = m by omega, hI1, Finset.sum_insert hnot1, hI2, Finset.sum_insert hnot2, pow_succ]
          rw [hI2, Finset.sum_insert hnot2] at ih; linarith
    have hdown_sum : ∀ (Q : ℕ → Prop), (∀ r, Q (r + 1) → Q r) →
        let m := ((Finset.Icc 1 N).filter Q).card
        (∀ r ∈ Finset.Icc 1 N, Q r ↔ r ≤ m) ∧
          ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Q r then (1 : ℝ) else 0) =
            ∑ r ∈ Finset.Icc 1 m, (-1 : ℝ) ^ r := by
      intro Q hQ m
      have hdown : ∀ a b, a ≤ b → Q b → Q a := by
        intro a b hab; induction b, hab using Nat.le_induction with
        | base => exact id
        | succ b _ ih => intro hb; exact ih (hQ b hb)
      have hfilt_eq : (Finset.Icc 1 N).filter Q = Finset.Icc 1 m := by
        by_cases hemp : (Finset.Icc 1 N).filter Q = ∅
        · have hm0 : m = 0 := by dsimp only [m]; rw [hemp]; simp
          rw [hemp, hm0]; simp
        · have hne : ((Finset.Icc 1 N).filter Q).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
          set M := ((Finset.Icc 1 N).filter Q).max' hne
          have hM_mem := Finset.max'_mem _ hne
          have hM_Icc := (Finset.mem_filter.mp hM_mem).1
          have hM_Q := (Finset.mem_filter.mp hM_mem).2
          have hset : (Finset.Icc 1 N).filter Q = Finset.Icc 1 M := by
            ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hx1, hxN⟩, hxQ⟩
              exact ⟨hx1, Finset.le_max' _ x (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hxN⟩, hxQ⟩)⟩
            · rintro ⟨hx1, hxM⟩
              exact ⟨⟨hx1, le_trans hxM (Finset.mem_Icc.mp hM_Icc).2⟩, hdown x M hxM hM_Q⟩
          have hmM : m = M := by
            dsimp only [m]; rw [hset, Nat.card_Icc]; have := (Finset.mem_Icc.mp hM_Icc).1; omega
          rw [hset, hmM]
      have hiff : ∀ r ∈ Finset.Icc 1 N, Q r ↔ r ≤ m := by
        intro r hr
        have hmem : r ∈ (Finset.Icc 1 N).filter Q ↔ r ∈ Finset.Icc 1 m := by rw [hfilt_eq]
        simp only [Finset.mem_filter, Finset.mem_Icc] at hmem hr
        exact ⟨fun hQr => (hmem.mp ⟨hr, hQr⟩).2, fun hrm => (hmem.mpr ⟨hr.1, hrm⟩).2⟩
      refine ⟨hiff, ?_⟩
      have hm_le_N : m ≤ N := by
        have h1 : ((Finset.Icc 1 N).filter Q).card ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
        rw [Nat.card_Icc] at h1; dsimp only [m]; omega
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Q]
      have h0 : ∑ r ∈ (Finset.Icc 1 N).filter (fun r => ¬ Q r), (-1 : ℝ) ^ r * (if Q r then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro r hr; have hnot := (Finset.mem_filter.mp hr).2; simp [hnot]
      rw [h0, add_zero, hfilt_eq]
      apply Finset.sum_congr rfl; intro r hr
      have hrN : r ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, le_trans (Finset.mem_Icc.mp hr).2 hm_le_N⟩
      have hQr : Q r := (hiff r hrN).mpr (Finset.mem_Icc.mp hr).2
      simp [hQr]
    have hP_sum := hdown_sum (fun r => Apos r w) (fun r hr => hdrop_last r h (-h) 0 w hr)
    have hN_sum := hdown_sum (fun r => Aneg r w) (fun r hr => hdrop_last r (-h) h 0 w hr)
    set mP := ((Finset.Icc 1 N).filter (fun r => Apos r w)).card
    set mN := ((Finset.Icc 1 N).filter (fun r => Aneg r w)).card
    rw [hP_sum.2, hN_sum.2]
    have hstay_iff : (∀ k ≤ N, |ssrwPos k w| < h) ↔ mP = 0 ∧ mN = 0 := by
      have hmP_le : mP ≤ N := by have h1 := Finset.card_filter_le (Finset.Icc 1 N) (fun r => Apos r w); rw [Nat.card_Icc] at h1; dsimp only [mP]; omega
      have hmN_le : mN ≤ N := by have h1 := Finset.card_filter_le (Finset.Icc 1 N) (fun r => Aneg r w); rw [Nat.card_Icc] at h1; dsimp only [mN]; omega
      constructor
      · intro hstay
        have hnoP : ¬ Apos 1 w := by rintro ⟨τ, _, hτN, hτh, _⟩; have := hstay τ hτN; rw [hτh, abs_of_pos (by omega)] at this; omega
        have hnoN : ¬ Aneg 1 w := by rintro ⟨τ, _, hτN, hτh, _⟩; have := hstay τ hτN; rw [hτh, abs_neg, abs_of_pos (by omega)] at this; omega
        constructor
        · by_contra hne; have h1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
          exact hnoP ((hP_sum.1 1 h1).mpr (by omega))
        · by_contra hne; have h1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
          exact hnoN ((hN_sum.1 1 h1).mpr (by omega))
      · rintro ⟨hmP0, hmN0⟩ k hk
        by_contra hge; push Not at hge
        rcases le_abs.mp hge with hpos | hneg
        · rcases ssrwPos_ivt_up_gb w (Nat.zero_le k) hk (by rw [ssrwPos_zero]; omega) hpos with ⟨τ, _, hτk, hτh⟩
          have hA1 : Apos 1 w := ⟨τ, Nat.zero_le _, le_trans hτk hk, hτh, trivial⟩
          have h1N : 1 ≤ N := hlen_le_N 1 h (-h) w (by omega) (by omega) hA1
          have := (hP_sum.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, h1N⟩)).mp hA1; omega
        · have hpos' : h ≤ ssrwPos k (fun i => !(w i)) := by rw [ssrwPos_neg]; omega
          rcases ssrwPos_ivt_up_gb (fun i => !(w i)) (Nat.zero_le k) hk (by rw [ssrwPos_zero]; omega) hpos' with ⟨τ, _, hτk, hτh⟩
          have hA1 : Aneg 1 w := ⟨τ, Nat.zero_le _, le_trans hτk hk, by rw [ssrwPos_neg] at hτh; omega, trivial⟩
          have h1N : 1 ≤ N := hlen_le_N 1 (-h) h w (by omega) (by omega) hA1
          have := (hN_sum.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, h1N⟩)).mp hA1; omega
    by_cases hstay : ∀ k ≤ N, |ssrwPos k w| < h
    · rcases hstay_iff.mp hstay with ⟨hmP0, hmN0⟩
      have hst_true : (∀ k ≤ N, |ssrwPos k w| < h) ↔ True := iff_true_intro hstay
      rw [hmP0, hmN0]
      simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, add_zero, hst_true, ↓reduceIte]
    · simp only [hstay, ↓reduceIte]
      have hne0 : ¬ (mP = 0 ∧ mN = 0) := fun h => hstay (hstay_iff.mpr h)
      have hmP_le : mP ≤ N := by have h1 := Finset.card_filter_le (Finset.Icc 1 N) (fun r => Apos r w); rw [Nat.card_Icc] at h1; dsimp only [mP]; omega
      have hmN_le : mN ≤ N := by have h1 := Finset.card_filter_le (Finset.Icc 1 N) (fun r => Aneg r w); rw [Nat.card_Icc] at h1; dsimp only [mN]; omega
      have hdiff : mP = mN + 1 ∨ mN = mP + 1 := by
        have hPN : mP ≤ mN + 1 := by
          by_cases h1 : mP ≤ 1
          · omega
          · have hA : Apos mP w := (hP_sum.1 mP (Finset.mem_Icc.mpr ⟨by omega, hmP_le⟩)).mpr le_rfl
            have hN' : Aneg (mP - 1) w := hpos_to_neg (mP - 1) w (by rwa [Nat.sub_add_cancel (by omega)])
            have := (hN_sum.1 (mP - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mp hN'; omega
        have hNP : mN ≤ mP + 1 := by
          by_cases h1 : mN ≤ 1
          · omega
          · have hA : Aneg mN w := (hN_sum.1 mN (Finset.mem_Icc.mpr ⟨by omega, hmN_le⟩)).mpr le_rfl
            have hP' : Apos (mN - 1) w := hneg_to_pos (mN - 1) w (by rwa [Nat.sub_add_cancel (by omega)])
            have := (hP_sum.1 (mN - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mp hP'; omega
        have hne_eq : mP ≠ mN := by
          intro heq
          have hm1 : 1 ≤ mP := by omega
          have hAP : Apos mP w := (hP_sum.1 mP (Finset.mem_Icc.mpr ⟨hm1, hmP_le⟩)).mpr le_rfl
          have hAN : Aneg mP w := (hN_sum.1 mP (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)).mpr (by omega)
          rcases hboth_imp_succ mP w hm1 hAP hAN with hP1 | hN1
          · have hleN : mP + 1 ≤ N := hlen_le_N (mP + 1) h (-h) w (by omega) (by omega) hP1
            have := (hP_sum.1 (mP + 1) (Finset.mem_Icc.mpr ⟨by omega, hleN⟩)).mp hP1; omega
          · have hleN : mP + 1 ≤ N := hlen_le_N (mP + 1) (-h) h w (by omega) (by omega) hN1
            have := (hN_sum.1 (mP + 1) (Finset.mem_Icc.mpr ⟨by omega, hleN⟩)).mp hN1; omega
        omega
      rcases hdiff with h1 | h2
      · have h := halt_sum mP (by omega)
        rw [show mP - 1 = mN by omega] at h; linarith only [h]
      · have h := halt_sum mN (by omega)
        rw [show mN - 1 = mP by omega] at h; linarith only [h]
  -- Multiply the pointwise identity by `1_{|W_N| ≤ E}` and take `ssrwExp N`!
  have hpt_end : ∀ w : Fin N → Bool,
      (if (∀ k ≤ N, |ssrwPos k w| < h) ∧ |ssrwPos N w| ≤ E then (1 : ℝ) else 0) =
        (if |ssrwPos N w| ≤ E then (1 : ℝ) else 0) +
          ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Apos r w ∧ |ssrwPos N w| ≤ E then (1 : ℝ) else 0) +
          ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Aneg r w ∧ |ssrwPos N w| ≤ E then (1 : ℝ) else 0) := by
    intro w
    by_cases hend : |ssrwPos N w| ≤ E
    · have h := hpt w
      simp only [hend, and_true, ↓reduceIte]
      exact h
    · simp [hend]
  rw [← ssrwExp_indicator]
  have hexp_pt : ssrwExp N (fun w => @ite ℝ ((∀ k ≤ N, |ssrwPos k w| < h) ∧ |ssrwPos N w| ≤ E) (Classical.propDecidable _) 1 0) =
      ssrwExp N (fun w => (if |ssrwPos N w| ≤ E then (1 : ℝ) else 0) +
        ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Apos r w ∧ |ssrwPos N w| ≤ E then (1 : ℝ) else 0) +
        ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Aneg r w ∧ |ssrwPos N w| ≤ E then (1 : ℝ) else 0)) := by
    unfold ssrwExp; congr 1; apply Finset.sum_congr rfl; intro w _
    convert hpt_end w
  rw [hexp_pt]
  -- Expand `ssrwExp` linearly!
  have hexp_lin : ssrwExp N (fun w => (if |ssrwPos N w| ≤ E then (1 : ℝ) else 0) +
        ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Apos r w ∧ |ssrwPos N w| ≤ E then (1 : ℝ) else 0) +
        ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Aneg r w ∧ |ssrwPos N w| ≤ E then (1 : ℝ) else 0)) =
      ssrwProb N (fun w => |ssrwPos N w| ≤ E) +
        ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * ssrwProb N (fun w => Apos r w ∧ |ssrwPos N w| ≤ E) +
        ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * ssrwProb N (fun w => Aneg r w ∧ |ssrwPos N w| ≤ E) := by
    have hprob_sum : ∀ (P : (Fin N → Bool) → Prop) [DecidablePred P],
        (∑ w : Fin N → Bool, (if P w then (1 : ℝ) else 0)) / (2 : ℝ) ^ N = ssrwProb N P := by
      intro P _; rw [← ssrwExp_indicator]; unfold ssrwExp; congr 1
      apply Finset.sum_congr rfl; intro w _; by_cases hp : P w <;> simp [hp]
    unfold ssrwExp
    simp_rw [Finset.sum_add_distrib, add_div]
    congr 1
    · congr 1
      · exact hprob_sum _
      · rw [Finset.sum_comm, Finset.sum_div]
        apply Finset.sum_congr rfl; intro r _
        rw [← Finset.mul_sum, mul_div_assoc, hprob_sum]
    · rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl; intro r _
      rw [← Finset.mul_sum, mul_div_assoc, hprob_sum]
  rw [hexp_lin]
  -- Symmetry: `P(Aneg r ∧ |W_N| ≤ E) = P(Apos r ∧ |W_N| ≤ E)` via `w ↦ !w`!
  have hsymm : ∀ r ∈ Finset.Icc 1 N,
      ssrwProb N (fun w => Aneg r w ∧ |ssrwPos N w| ≤ E) =
        ssrwProb N (fun w => Apos r w ∧ |ssrwPos N w| ≤ E) := by
    intro r _
    rw [← ssrwProb_neg N (fun w => Apos r w ∧ |ssrwPos N w| ≤ E)]
    apply ssrwProb_congr; intro w
    have hmap : (zigzag_gb h (-h) r).map (fun x => -x) = zigzag_gb (-h) h r := by
      rw [zigzag_map_gb, neg_neg]
    refine and_congr ?_ (by rw [ssrwPos_neg, abs_neg])
    have hneg' := hasTargetSeq_neg_gb 0 (zigzag_gb h (-h) r) (fun i => !(w i))
    have hinv : (fun i : Fin N => !!(w i)) = w := funext fun i => Bool.not_not (w i)
    rw [hmap, hinv] at hneg'
    exact hneg'
  have hpos_eval : ∀ r ∈ Finset.Icc 1 N,
      ssrwProb N (fun w => Apos r w ∧ |ssrwPos N w| ≤ E) =
        ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * h| ≤ E) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrefl := ssrwProb_zigzag_and_end_eq_gb N hh hE0 hEh (r - 1) 1 le_rfl
    have h1 : r - 1 + 1 = r := by omega
    have h2 : 1 + (r - 1) = r := by omega
    simp only [h1, h2] at hrefl
    convert hrefl using 2; funext w
    have hc1 : (((2 * 1 - 1 : ℕ) : ℤ) * h) = h := by norm_num
    have hc2 : (((2 * (1 : ℕ) : ℤ) - 3) * h) = -h := by norm_num
    have hc3 : (((2 * 1 - 2 : ℕ) : ℤ) * h) = 0 := by norm_num
    simp only [Apos, hc1, hc2, hc3, sub_zero]
  have hsum_neg : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * ssrwProb N (fun w => Aneg r w ∧ |ssrwPos N w| ≤ E) =
      ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * h| ≤ E) :=
    Finset.sum_congr rfl fun r hr => by rw [hsymm r hr, hpos_eval r hr]
  have hsum_pos : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * ssrwProb N (fun w => Apos r w ∧ |ssrwPos N w| ≤ E) =
      ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * h| ≤ E) :=
    Finset.sum_congr rfl fun r hr => by rw [hpos_eval r hr]
  rw [hsum_neg, hsum_pos]; ring

/-! ### Part 4C. Finite-`ε` Two-Sided Bridge Law (`ksBridgeEpsProb`, `ksBridgeEpsCDF`), SSRW Limit, & `ε → 0⁺` Ratio Limit -/

/-- `k`-th alternating reflection term for the finite-`ε` two-sided Brownian bridge:
`ksBridgeEpsTerm z ε k = Φ(2 k z + ε) - Φ(2 k z - ε)`. -/
def ksBridgeEpsTerm (z ε : ℝ) (k : ℕ) : ℝ :=
  gaussianCDF (2 * (k : ℝ) * z + ε) - gaussianCDF (2 * (k : ℝ) * z - ε)

/-- `M`-th alternating truncation of the joint bridge probability `P(sup |B| ≤ z, |B(1)| ≤ ε)`. -/
def ksBridgeEpsProbTrunc (M : ℕ) (z ε : ℝ) : ℝ :=
  (gaussianCDF ε - gaussianCDF (-ε)) +
    2 * ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ k * ksBridgeEpsTerm z ε k

/-- Exact zero-infinite-series joint two-sided bridge probability `P(sup |B| ≤ z, |B(1)| ≤ ε)` for `0 < ε < z`. -/
def ksBridgeEpsProb (z ε : ℝ) : ℝ :=
  if ε ≤ 0 ∨ z ≤ ε then 0
  else sSup (Set.range (fun j : ℕ => ksBridgeEpsProbTrunc (2 * j + 1) z ε))

/-- Exact finite-`ε` conditional two-sided bridge survival probability
`ksBridgeEpsCDF z ε = ksBridgeEpsProb z ε / (Φ(ε) - Φ(-ε))`. -/
def ksBridgeEpsCDF (z ε : ℝ) : ℝ :=
  ksBridgeEpsProb z ε / (gaussianCDF ε - gaussianCDF (-ε))

/-- MVT representation of `gaussianCDF (t + ε) - gaussianCDF (t - ε) = 2 ε * gaussianPDF ξ` for `ξ ∈ (t - ε, t + ε)`. -/
private theorem gaussianCDF_symm_diff_mvt_gb (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : ℝ, t - ε < ξ ∧ ξ < t + ε ∧
      gaussianCDF (t + ε) - gaussianCDF (t - ε) = 2 * ε * gaussianPDF ξ := by
  have hlt : t - ε < t + ε := by linarith only [hε]
  have hcont : ContinuousOn gaussianCDF (Set.Icc (t - ε) (t + ε)) :=
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_gaussianCDF x).continuousAt).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (t - ε) (t + ε), HasDerivAt gaussianCDF (gaussianPDF x) x :=
    fun x _ => hasDerivAt_gaussianCDF x
  rcases exists_hasDerivAt_eq_slope gaussianCDF gaussianPDF hlt hcont hderiv with ⟨ξ, hξ, hslope⟩
  refine ⟨ξ, hξ.1, hξ.2, ?_⟩
  have hden : (t + ε) - (t - ε) = 2 * ε := by ring
  rw [hden] at hslope
  have h2ε : 2 * ε ≠ 0 := ne_of_gt (mul_pos two_pos hε)
  have hmul := (eq_div_iff h2ε).mp hslope
  linarith only [hmul]

private theorem gaussianPDF_strictAntiOn_gb {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    gaussianPDF y < gaussianPDF x := by
  unfold gaussianPDF
  have hsq : x ^ 2 < y ^ 2 := by nlinarith only [hx, hxy]
  have hexp : Real.exp (-(y ^ 2 / 2)) < Real.exp (-(x ^ 2 / 2)) := Real.exp_lt_exp.mpr (by linarith only [hsq])
  exact mul_lt_mul_of_pos_left hexp (div_pos one_pos (Real.sqrt_pos.mpr (by positivity)))

private theorem ksBridgeEpsTerm_strictAnti_gb {z ε : ℝ} (hε : 0 < ε) (hεz : ε < z) {k : ℕ} (hk : 1 ≤ k) :
    ksBridgeEpsTerm z ε (k + 1) < ksBridgeEpsTerm z ε k := by
  unfold ksBridgeEpsTerm
  rcases gaussianCDF_symm_diff_mvt_gb (2 * (k : ℝ) * z) hε with ⟨ξ₁, h1lo, h1hi, h1eq⟩
  rcases gaussianCDF_symm_diff_mvt_gb (2 * ((k + 1 : ℕ) : ℝ) * z) hε with ⟨ξ₂, h2lo, h2hi, h2eq⟩
  rw [h1eq, h2eq]
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h01 : 0 ≤ ξ₁ := by nlinarith only [h1lo, hkR, hε, hεz]
  have h12 : ξ₁ < ξ₂ := by
    have hgap : 2 * (k : ℝ) * z + ε < 2 * ((k + 1 : ℕ) : ℝ) * z - ε := by push_cast; linarith only [hεz]
    linarith only [h1hi, hgap, h2lo]
  exact mul_lt_mul_of_pos_left (gaussianPDF_strictAntiOn_gb h01 h12) (by positivity)

private theorem ksBridgeEpsTerm_nonneg_gb {z ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    0 ≤ ksBridgeEpsTerm z ε k := by
  unfold ksBridgeEpsTerm
  exact sub_nonneg.mpr (gaussianCDF_mono (by linarith only [hε]))

/-- **Theorem 4.3 (`ksBridgeEpsProb_sandwich`) — Exact Finite Alternating Sandwich for `ksBridgeEpsProb`**:
For every `0 < ε < z` and every `j : ℕ`,
`ksBridgeEpsProbTrunc (2 * j + 1) z ε ≤ ksBridgeEpsProb z ε ≤ ksBridgeEpsProbTrunc (2 * j) z ε`. -/
theorem ksBridgeEpsProb_sandwich {z ε : ℝ} (hε : 0 < ε) (hεz : ε < z) (j : ℕ) :
    ksBridgeEpsProbTrunc (2 * j + 1) z ε ≤ ksBridgeEpsProb z ε ∧
      ksBridgeEpsProb z ε ≤ ksBridgeEpsProbTrunc (2 * j) z ε := by
  have hnot : ¬ (ε ≤ 0 ∨ z ≤ ε) := by push Not; exact ⟨hε, hεz⟩
  unfold ksBridgeEpsProb; simp only [hnot, ↓reduceIte]
  have hrew : ∀ M : ℕ, ksBridgeEpsProbTrunc M z ε =
      (gaussianCDF ε - gaussianCDF (-ε)) + ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ k * (2 * ksBridgeEpsTerm z ε k) := by
    intro M; unfold ksBridgeEpsProbTrunc; rw [Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  have hsand := alt_trunc_sandwich_gb (gaussianCDF ε - gaussianCDF (-ε))
    (fun k => 2 * ksBridgeEpsTerm z ε k)
    (fun k _ => mul_nonneg (by norm_num) (ksBridgeEpsTerm_nonneg_gb hε k))
    (fun k hk => mul_lt_mul_of_pos_left (ksBridgeEpsTerm_strictAnti_gb hε hεz hk) two_pos) j
  simpa only [← hrew] using hsand

private theorem ssrwProb_sub_eq_of_imp_gb (N : ℕ) {A B : (Fin N → Bool) → Prop} (hAB : ∀ w, A w → B w) :
    ssrwProb N B - ssrwProb N A = ssrwProb N (fun w => B w ∧ ¬ A w) := by
  simp_rw [← ssrwExp_indicator]; unfold ssrwExp
  rw [← sub_div, ← Finset.sum_sub_distrib]; congr 1
  apply Finset.sum_congr rfl; intro w _
  by_cases hA : A w
  · have hB : B w := hAB w hA; simp [hA, hB]
  · by_cases hB : B w <;> simp [hA, hB]

/-- Helper: SSRW probability of a single interval `|W_N - a| ≤ E` via `ssrw_berry_esseen` & `ssrw_berry_esseen_lt`. -/
private theorem ssrwProb_interval_berry_esseen_gb {N : ℕ} (hN : 1 ≤ N) (a E : ℤ) (hE : 0 ≤ E) :
    |ssrwProb N (fun w => |ssrwPos N w - a| ≤ E) -
      (gaussianCDF (((a + E : ℤ) : ℝ) / Real.sqrt (N : ℝ)) -
       gaussianCDF (((a - E : ℤ) : ℝ) / Real.sqrt (N : ℝ)))| ≤
      1201 / Real.sqrt (N : ℝ) := by
  have hrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hsub_eq : ssrwProb N (fun w => |ssrwPos N w - a| ≤ E) =
      ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ (((a + E : ℤ) : ℝ) / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)) -
      ssrwProb N (fun w => (ssrwPos N w : ℝ) < (((a - E : ℤ) : ℝ) / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)) := by
    rw [div_mul_cancel₀ _ (ne_of_gt hrt), div_mul_cancel₀ _ (ne_of_gt hrt)]
    rw [ssrwProb_sub_eq_of_imp_gb N (fun w hlt => by
      have h1 : ssrwPos N w < a - E := by exact_mod_cast hlt
      exact_mod_cast (show ssrwPos N w ≤ a + E by omega))]
    apply ssrwProb_congr; intro w
    have hle_iff : (ssrwPos N w : ℝ) ≤ ((a + E : ℤ) : ℝ) ↔ ssrwPos N w ≤ a + E := by exact_mod_cast Iff.rfl
    have hlt_iff : (ssrwPos N w : ℝ) < ((a - E : ℤ) : ℝ) ↔ ssrwPos N w < a - E := by exact_mod_cast Iff.rfl
    rw [hle_iff, hlt_iff, abs_le]; omega
  rw [hsub_eq]
  have h1 := ssrw_berry_esseen hN (((a + E : ℤ) : ℝ) / Real.sqrt (N : ℝ))
  have h2 := ssrw_berry_esseen_lt hN (((a - E : ℤ) : ℝ) / Real.sqrt (N : ℝ))
  have hrew : (ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ ((a + E : ℤ) : ℝ) / Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) -
        ssrwProb N (fun w => (ssrwPos N w : ℝ) < ((a - E : ℤ) : ℝ) / Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ))) -
      (gaussianCDF (((a + E : ℤ) : ℝ) / Real.sqrt (N : ℝ)) - gaussianCDF (((a - E : ℤ) : ℝ) / Real.sqrt (N : ℝ))) =
      (ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ ((a + E : ℤ) : ℝ) / Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) -
        gaussianCDF (((a + E : ℤ) : ℝ) / Real.sqrt (N : ℝ))) -
      (ssrwProb N (fun w => (ssrwPos N w : ℝ) < ((a - E : ℤ) : ℝ) / Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) -
        gaussianCDF (((a - E : ℤ) : ℝ) / Real.sqrt (N : ℝ))) := by ring
  rw [hrew]
  have htri := abs_sub
    (ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ ((a + E : ℤ) : ℝ) / Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) -
      gaussianCDF (((a + E : ℤ) : ℝ) / Real.sqrt (N : ℝ)))
    (ssrwProb N (fun w => (ssrwPos N w : ℝ) < ((a - E : ℤ) : ℝ) / Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) -
      gaussianCDF (((a - E : ℤ) : ℝ) / Real.sqrt (N : ℝ)))
  linarith only [htri, h1, h2, show (600 : ℝ) / Real.sqrt (N : ℝ) + 601 / Real.sqrt (N : ℝ) = 1201 / Real.sqrt (N : ℝ) by ring]

/-- **Theorem 4.4 (`ssrw_two_sided_bridge_lt_tendsto`) — SSRW Convergence to `ksBridgeEpsProb z ε`**:
For every `0 < ε < z`,
`lim_{N → ∞} ssrwProb N ((∀ k ≤ N, |W_k| < z √N) ∧ |W_N| ≤ ε √N) = ksBridgeEpsProb z ε`. -/
theorem ssrw_two_sided_bridge_lt_tendsto {z ε : ℝ} (hε : 0 < ε) (hεz : ε < z) :
    Filter.Tendsto
      (fun N : ℕ => ssrwProb N (fun w =>
        (∀ k ≤ N, |(ssrwPos k w : ℝ)| < z * Real.sqrt (N : ℝ)) ∧
          |(ssrwPos N w : ℝ)| ≤ ε * Real.sqrt (N : ℝ)))
      Filter.atTop (nhds (ksBridgeEpsProb z ε)) := by
  have hz : 0 < z := lt_trans hε hεz
  rw [Metric.tendsto_atTop]; intro η hη
  -- Step 1: Choose an even cutoff `M = 2 * j` large enough so BOTH the alternating tail and the Hoeffding tail are `< η / 8`!
  set q : ℝ := Real.exp (-(z ^ 2 / 2))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith only [hz])
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hpow_lim : Filter.Tendsto (fun j : ℕ => q ^ (2 * j)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hq_pos) hq_lt1).comp
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  obtain ⟨j, hj⟩ := (Metric.tendsto_atTop.mp hpow_lim) (min (η * (1 - q) / 32) (η / (32 * ε + 1))) (by positivity)
  have hq2j_le1 : q ^ (2 * j) < η * (1 - q) / 32 := by
    have h1 := hj j le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hq_pos _)] at h1
    exact lt_of_lt_of_le h1 (min_le_left _ _)
  have hq2j_le2 : q ^ (2 * j) < η / (32 * ε + 1) := by
    have h1 := hj j le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hq_pos _)] at h1
    exact lt_of_lt_of_le h1 (min_le_right _ _)
  set M : ℕ := 2 * j
  -- Step 2: Bound `|ksBridgeEpsProb z ε - ksBridgeEpsProbTrunc M z ε| < η / 4`!
  have htrunc_err : |ksBridgeEpsProb z ε - ksBridgeEpsProbTrunc M z ε| < η / 4 := by
    have hsand := ksBridgeEpsProb_sandwich hε hεz j
    have hdiff_eq : ksBridgeEpsProbTrunc (2 * j) z ε - ksBridgeEpsProbTrunc (2 * j + 1) z ε =
        2 * ksBridgeEpsTerm z ε (2 * j + 1) := by
      unfold ksBridgeEpsProbTrunc
      have hI : Finset.Icc 1 (2 * j + 1) = insert (2 * j + 1) (Finset.Icc 1 (2 * j)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : 2 * j + 1 ∉ Finset.Icc 1 (2 * j) := by simp
      have hod : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hI, Finset.sum_insert hnot, hod]; ring
    -- Bound `ksBridgeEpsTerm z ε (2 * j + 1) ≤ 2 * ε * q ^ (2 * j)` via MVT!
    have hterm_le : ksBridgeEpsTerm z ε (2 * j + 1) ≤ 2 * ε * q ^ (2 * j) := by
      unfold ksBridgeEpsTerm
      rcases gaussianCDF_symm_diff_mvt_gb (2 * ((2 * j + 1 : ℕ) : ℝ) * z) hε with ⟨ξ, hlo, _, heq⟩
      rw [heq]
      have hξ_ge : ((2 * j + 1 : ℕ) : ℝ) * z ≤ ξ := by push_cast at hlo ⊢; nlinarith only [hlo, hεz, hz, show (0 : ℝ) ≤ (j : ℝ) by positivity]
      have hsq_ge : ((2 * j : ℕ) : ℝ) * z ^ 2 ≤ ξ ^ 2 := by
        have h1 : (2 * j : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
        have h2 : (((2 * j + 1 : ℕ) : ℝ) * z) ^ 2 ≤ ξ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hξ_ge 2
        have h3 : ((2 * j : ℕ) : ℝ) * z ^ 2 ≤ (((2 * j + 1 : ℕ) : ℝ) * z) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by push_cast at h1 ⊢; exact h1) (sq_nonneg z)
        linarith only [h2, h3]
      have hpdf_le : gaussianPDF ξ ≤ q ^ (2 * j) := by
        unfold gaussianPDF
        have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
          have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
          simpa using Real.sqrt_le_sqrt this
        have hinv : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr hsqrt
        have hexp : Real.exp (-(ξ ^ 2 / 2)) ≤ q ^ (2 * j) := by
          dsimp only [q]; rw [← Real.exp_nat_mul]
          exact Real.exp_le_exp.mpr (by nlinarith only [hsq_ge])
        nlinarith only [hinv, hexp, Real.exp_pos (-(ξ ^ 2 / 2))]
      exact mul_le_mul_of_nonneg_left hpdf_le (by positivity)
    have h2t_lt : 2 * ksBridgeEpsTerm z ε (2 * j + 1) < η / 4 := by
      have hmul := (lt_div_iff₀ (show 0 < 32 * ε + 1 by positivity)).mp hq2j_le2
      have h1 : 4 * ε * q ^ (2 * j) < η / 4 := by nlinarith only [hmul, hε, pow_pos hq_pos (2 * j)]
      linarith only [hterm_le, h1]
    rw [abs_lt]; constructor <;> linarith only [hsand.1, hsand.2, hdiff_eq, h2t_lt, hη]
  -- Step 3: Choose `N₀` large enough so finite-sum Berry-Esseen + discretization error is `< η / 4`!
  set C_fin : ℝ := 1205 + 2 * (M : ℝ) * (1205 + 4 * (M : ℝ) + 4)
  have hCfin_pos : 0 < C_fin := by dsimp only [C_fin]; positivity
  set N₀ : ℕ := max (M + 1) (⌈(4 * C_fin / η) ^ 2⌉₊ + 2)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hMN : M ≤ N := by omega
  have hrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
  have hrt_gt : 4 * C_fin / η < Real.sqrt (N : ℝ) := by
    have h1 : (4 * C_fin / η) ^ 2 < (N : ℝ) := by
      have hc := Nat.le_ceil ((4 * C_fin / η) ^ 2)
      have h2 : (⌈(4 * C_fin / η) ^ 2⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast (show ⌈(4 * C_fin / η) ^ 2⌉₊ + 1 ≤ N by omega)
      linarith only [hc, h2]
    have h2 := Real.sqrt_lt_sqrt (by positivity) h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  -- Discretize `h = ⌈z √N⌉₊` and `E = ⌊ε √N⌋₊`!
  set h_nat : ℕ := ⌈z * Real.sqrt (N : ℝ)⌉₊
  set E_nat : ℕ := ⌊ε * Real.sqrt (N : ℝ)⌋₊
  have hh_pos : 1 ≤ (h_nat : ℤ) := by
    have h1 : (0 : ℝ) < (h_nat : ℝ) := lt_of_lt_of_le (mul_pos hz hrt) (Nat.le_ceil _)
    have h2 : 0 < h_nat := by exact_mod_cast h1
    omega
  have hE0 : 0 ≤ (E_nat : ℤ) := Int.natCast_nonneg _
  have hEh : (E_nat : ℤ) < (h_nat : ℤ) := by
    have h1 : (E_nat : ℝ) ≤ ε * Real.sqrt (N : ℝ) := Nat.floor_le (by positivity)
    have h2 : z * Real.sqrt (N : ℝ) ≤ (h_nat : ℝ) := Nat.le_ceil _
    have h3 : ε * Real.sqrt (N : ℝ) < z * Real.sqrt (N : ℝ) := mul_lt_mul_of_pos_right hεz hrt
    have h4 : (E_nat : ℝ) < (h_nat : ℝ) := by linarith only [h1, h2, h3]
    exact_mod_cast h4
  -- Exact event equality: `|W_k| < z √N ↔ |W_k| < h_nat` AND `|W_N| ≤ ε √N ↔ |W_N| ≤ E_nat`!
  have hev_eq : ssrwProb N (fun w => (∀ k ≤ N, |(ssrwPos k w : ℝ)| < z * Real.sqrt (N : ℝ)) ∧
        |(ssrwPos N w : ℝ)| ≤ ε * Real.sqrt (N : ℝ)) =
      ssrwProb N (fun w => (∀ k ≤ N, |ssrwPos k w| < (h_nat : ℤ)) ∧ |ssrwPos N w| ≤ (E_nat : ℤ)) := by
    apply ssrwProb_congr; intro w
    have hlt_iff : ∀ x : ℤ, |(x : ℝ)| < z * Real.sqrt (N : ℝ) ↔ |x| < (h_nat : ℤ) := by
      intro x
      constructor
      · intro hlt
        have hx0 : 0 ≤ |x| := abs_nonneg x
        have hnat : (|x|).toNat < h_nat := by
          by_contra hge; push Not at hge
          have h1 : z * Real.sqrt (N : ℝ) ≤ (h_nat : ℝ) := Nat.le_ceil _
          have h2 : (h_nat : ℝ) ≤ ((|x|).toNat : ℝ) := by exact_mod_cast hge
          have h3 : ((|x|).toNat : ℝ) = |(x : ℝ)| := by
            rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hx0, Int.cast_abs]
          linarith only [hlt, h1, h2, h3]
        have : ((|x|).toNat : ℤ) = |x| := Int.toNat_of_nonneg hx0; omega
      · intro hlt
        have h1 : |(x : ℝ)| + 1 ≤ (h_nat : ℝ) := by exact_mod_cast (show |x| + 1 ≤ (h_nat : ℤ) by omega)
        have h2 : (h_nat : ℝ) < z * Real.sqrt (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith only [h1, h2]
    have hle_iff : ∀ x : ℤ, |(x : ℝ)| ≤ ε * Real.sqrt (N : ℝ) ↔ |x| ≤ (E_nat : ℤ) := by
      intro x
      constructor
      · intro hle
        have hx0 : 0 ≤ |x| := abs_nonneg x
        have hnat : (|x|).toNat ≤ E_nat := Nat.le_floor (by
          have h3 : ((|x|).toNat : ℝ) = |(x : ℝ)| := by
            rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hx0, Int.cast_abs]
          linarith only [hle, h3])
        have : ((|x|).toNat : ℤ) = |x| := Int.toNat_of_nonneg hx0; omega
      · intro hle
        have h1 : |(x : ℝ)| ≤ (E_nat : ℝ) := by exact_mod_cast hle
        exact le_trans h1 (Nat.floor_le (by positivity))
    exact and_congr (forall₂_congr fun k _ => hlt_iff (ssrwPos k w)) (hle_iff (ssrwPos N w))
  rw [Real.dist_eq, hev_eq, ssrw_two_sided_bridge_reflection N hh_pos hE0 hEh]
  -- Split `∑ r ∈ Icc 1 N` into `r ∈ Icc 1 M` and `r ∈ Icc (M + 1) N`!
  have hsplit : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ)) =
      (∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ r * ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ))) +
      (∑ r ∈ Finset.Icc (M + 1) N, (-1 : ℝ) ^ r * ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ))) := by
    have hunion : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    rw [hunion, Finset.sum_union hdisj]
  -- Bound each term `r ∈ {0} ∪ Icc 1 M` via `ssrwProb_interval_berry_esseen_gb` + `gaussianCDF_lipschitz`!
  have hterm_approx : ∀ r : ℕ, r ≤ M →
      |ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ)) -
        (gaussianCDF (2 * (r : ℝ) * z + ε) - gaussianCDF (2 * (r : ℝ) * z - ε))| ≤
        (1205 + 4 * (M : ℝ)) / Real.sqrt (N : ℝ) := by
    intro r hrM
    have hbe := ssrwProb_interval_berry_esseen_gb hN1 (2 * (r : ℤ) * (h_nat : ℤ)) (E_nat : ℤ) hE0
    have hh_lo : z * Real.sqrt (N : ℝ) ≤ (h_nat : ℝ) := Nat.le_ceil _
    have hh_hi : (h_nat : ℝ) < z * Real.sqrt (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hE_hi : (E_nat : ℝ) ≤ ε * Real.sqrt (N : ℝ) := Nat.floor_le (by positivity)
    have hE_lo : ε * Real.sqrt (N : ℝ) - 1 < (E_nat : ℝ) := by
      have := Nat.lt_floor_add_one (ε * Real.sqrt (N : ℝ)); linarith only [this]
    have hlip_hi : |gaussianCDF (((2 * (r : ℤ) * (h_nat : ℤ) + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) -
        gaussianCDF (2 * (r : ℝ) * z + ε)| ≤ (2 * (M : ℝ) + 1) / Real.sqrt (N : ℝ) := by
      have h1 := gaussianCDF_lipschitz (((2 * (r : ℤ) * (h_nat : ℤ) + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) (2 * (r : ℝ) * z + ε)
      have hinv : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        simpa using Real.sqrt_le_sqrt this
      have harg : |((2 * (r : ℤ) * (h_nat : ℤ) + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ) - (2 * (r : ℝ) * z + ε)| ≤
          (2 * (M : ℝ) + 1) / Real.sqrt (N : ℝ) := by
        rw [show ((2 * (r : ℤ) * (h_nat : ℤ) + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ) - (2 * (r : ℝ) * z + ε) =
          (2 * (r : ℝ) * ((h_nat : ℝ) - z * Real.sqrt (N : ℝ)) + ((E_nat : ℝ) - ε * Real.sqrt (N : ℝ))) / Real.sqrt (N : ℝ) by
            push_cast; field_simp [ne_of_gt hrt]; ring]
        rw [abs_div, abs_of_pos hrt, div_le_div_iff_of_pos_right hrt]
        have hrM_R : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hrM
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        rw [abs_le]; constructor <;> nlinarith only [hh_lo, hh_hi, hE_lo, hE_hi, hrM_R, hr0]
      nlinarith only [h1, hinv, harg, abs_nonneg (((2 * (r : ℤ) * (h_nat : ℤ) + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ) - (2 * (r : ℝ) * z + ε))]
    have hlip_lo : |gaussianCDF (((2 * (r : ℤ) * (h_nat : ℤ) - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) -
        gaussianCDF (2 * (r : ℝ) * z - ε)| ≤ (2 * (M : ℝ) + 1) / Real.sqrt (N : ℝ) := by
      have h1 := gaussianCDF_lipschitz (((2 * (r : ℤ) * (h_nat : ℤ) - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) (2 * (r : ℝ) * z - ε)
      have hinv : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        simpa using Real.sqrt_le_sqrt this
      have harg : |((2 * (r : ℤ) * (h_nat : ℤ) - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ) - (2 * (r : ℝ) * z - ε)| ≤
          (2 * (M : ℝ) + 1) / Real.sqrt (N : ℝ) := by
        rw [show ((2 * (r : ℤ) * (h_nat : ℤ) - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ) - (2 * (r : ℝ) * z - ε) =
          (2 * (r : ℝ) * ((h_nat : ℝ) - z * Real.sqrt (N : ℝ)) - ((E_nat : ℝ) - ε * Real.sqrt (N : ℝ))) / Real.sqrt (N : ℝ) by
            push_cast; field_simp [ne_of_gt hrt]; ring]
        rw [abs_div, abs_of_pos hrt, div_le_div_iff_of_pos_right hrt]
        have hrM_R : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hrM
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        rw [abs_le]; constructor <;> nlinarith only [hh_lo, hh_hi, hE_lo, hE_hi, hrM_R, hr0]
      nlinarith only [h1, hinv, harg, abs_nonneg (((2 * (r : ℤ) * (h_nat : ℤ) - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ) - (2 * (r : ℝ) * z - ε))]
    have htri := abs_add_le
      (ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ)) -
        (gaussianCDF (((2 * (r : ℤ) * (h_nat : ℤ) + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) -
         gaussianCDF (((2 * (r : ℤ) * (h_nat : ℤ) - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ))))
      ((gaussianCDF (((2 * (r : ℤ) * (h_nat : ℤ) + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) -
         gaussianCDF (((2 * (r : ℤ) * (h_nat : ℤ) - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ))) -
       (gaussianCDF (2 * (r : ℝ) * z + ε) - gaussianCDF (2 * (r : ℝ) * z - ε)))
    have htri2 := abs_sub
      (gaussianCDF (((2 * (r : ℤ) * (h_nat : ℤ) + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) - gaussianCDF (2 * (r : ℝ) * z + ε))
      (gaussianCDF (((2 * (r : ℤ) * (h_nat : ℤ) - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) - gaussianCDF (2 * (r : ℝ) * z - ε))
    have hrew1 : (ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ)) -
        (gaussianCDF (((2 * (r : ℤ) * (h_nat : ℤ) + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) -
         gaussianCDF (((2 * (r : ℤ) * (h_nat : ℤ) - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)))) +
        ((gaussianCDF (((2 * (r : ℤ) * (h_nat : ℤ) + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) -
         gaussianCDF (((2 * (r : ℤ) * (h_nat : ℤ) - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ))) -
       (gaussianCDF (2 * (r : ℝ) * z + ε) - gaussianCDF (2 * (r : ℝ) * z - ε))) =
        ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ)) -
          (gaussianCDF (2 * (r : ℝ) * z + ε) - gaussianCDF (2 * (r : ℝ) * z - ε)) := by ring
    have hrew2 : (gaussianCDF (((2 * (r : ℤ) * (h_nat : ℤ) + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) - gaussianCDF (2 * (r : ℝ) * z + ε)) -
        (gaussianCDF (((2 * (r : ℤ) * (h_nat : ℤ) - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) - gaussianCDF (2 * (r : ℝ) * z - ε)) =
        (gaussianCDF (((2 * (r : ℤ) * (h_nat : ℤ) + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) -
         gaussianCDF (((2 * (r : ℤ) * (h_nat : ℤ) - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ))) -
       (gaussianCDF (2 * (r : ℝ) * z + ε) - gaussianCDF (2 * (r : ℝ) * z - ε)) := by ring
    rw [hrew1] at htri; rw [hrew2] at htri2
    have hsum_div : 1201 / Real.sqrt (N : ℝ) + (2 * (M : ℝ) + 1) / Real.sqrt (N : ℝ) + (2 * (M : ℝ) + 1) / Real.sqrt (N : ℝ) =
        (1203 + 4 * (M : ℝ)) / Real.sqrt (N : ℝ) := by ring
    have hpos_div : (2 : ℝ) / Real.sqrt (N : ℝ) ≥ 0 := by positivity
    linarith only [htri, htri2, hbe, hlip_hi, hlip_lo, hsum_div, hpos_div,
      show (1203 + 4 * (M : ℝ)) / Real.sqrt (N : ℝ) + 2 / Real.sqrt (N : ℝ) = (1205 + 4 * (M : ℝ)) / Real.sqrt (N : ℝ) by ring]
  -- Bound the tail `∑ r ∈ Icc (M + 1) N` via `ssrw_hoeffding_one_sided`!
  have htail_bound : |2 * ∑ r ∈ Finset.Icc (M + 1) N,
        (-1 : ℝ) ^ r * ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ))| < η / 4 := by
    have habs_sum : |∑ r ∈ Finset.Icc (M + 1) N,
        (-1 : ℝ) ^ r * ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ))| ≤
        ∑ r ∈ Finset.Icc (M + 1) N, q ^ r := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r hr => ?_)
      have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (ssrwProb_nonneg N _)]
      have hmono : ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ)) ≤
          ssrwProb N (fun w => (r : ℝ) * z * Real.sqrt (N : ℝ) ≤ (ssrwPos N w : ℝ)) := by
        apply ssrwProb_mono; intro w hw
        have h1 : (2 * (r : ℤ) * (h_nat : ℤ) - (E_nat : ℤ) : ℝ) ≤ (ssrwPos N w : ℝ) := by
          have := (abs_le.mp hw).1; exact_mod_cast (show 2 * (r : ℤ) * (h_nat : ℤ) - (E_nat : ℤ) ≤ ssrwPos N w by omega)
        have hh_lo : z * Real.sqrt (N : ℝ) ≤ (h_nat : ℝ) := Nat.le_ceil _
        have hE_hi : (E_nat : ℝ) ≤ ε * Real.sqrt (N : ℝ) := Nat.floor_le (by positivity)
        have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        push_cast at h1; nlinarith only [h1, hh_lo, hE_hi, hrR, hεz, hrt]
      have hhoeff := ssrw_hoeffding_one_sided hN1 (lam := (r : ℝ) * z * Real.sqrt (N : ℝ)) (by positivity)
      have hratio : -(((r : ℝ) * z * Real.sqrt (N : ℝ)) ^ 2 / (2 * (N : ℝ))) = -(r : ℝ) ^ 2 * (z ^ 2 / 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hNne]
      rw [hratio] at hhoeff
      have hexp_le : Real.exp (-(r : ℝ) ^ 2 * (z ^ 2 / 2)) ≤ q ^ r := by
        dsimp only [q]; rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have hr_sq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hrR]
        nlinarith only [hr_sq, sq_nonneg z]
      exact le_trans hmono (le_trans hhoeff hexp_le)
    -- Sum geometric series `∑_{r = M+1}^N q^r ≤ q^{M+1} / (1 - q) ≤ q^{2 j} / (1 - q)`!
    have hgeom : ∑ r ∈ Finset.Icc (M + 1) N, q ^ r ≤ q ^ (2 * j) / (1 - q) := by
      have h1 : (1 - q) * ∑ r ∈ Finset.Icc (M + 1) N, q ^ r = q ^ (M + 1) - q ^ (N + 1) := by
        have htele : ∀ n : ℕ, M + 1 ≤ n + 1 → (1 - q) * ∑ r ∈ Finset.Icc (M + 1) n, q ^ r = q ^ (M + 1) - q ^ (n + 1) := by
          intro n; induction n with
          | zero => intro h; have hM1 : M + 1 = 1 := by omega
                    simp [hM1]
          | succ n ih =>
              intro hn
              by_cases hM : M + 1 = n + 2
              · simp [hM]
              · have hI : Finset.Icc (M + 1) (n + 1) = insert (n + 1) (Finset.Icc (M + 1) n) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot : n + 1 ∉ Finset.Icc (M + 1) n := by simp
                rw [hI, Finset.sum_insert hnot, mul_add, ih (by omega), pow_succ]; ring
        exact htele N (by omega)
      rw [le_div_iff₀ h1q_pos, mul_comm, h1]
      have hqM : q ^ (M + 1) ≤ q ^ (2 * j) := by
        dsimp only [M]; rw [pow_succ]; nlinarith only [hq_lt1, pow_pos hq_pos (2 * j)]
      linarith only [hqM, pow_pos hq_pos (N + 1)]
    rw [abs_mul, abs_of_pos two_pos]
    have hq_div : q ^ (2 * j) / (1 - q) < η / 32 := (div_lt_iff₀ h1q_pos).mpr (by linarith only [hq2j_le1])
    linarith only [habs_sum, hgeom, hq_div, hη]
  -- Combine head (`r = 0`), finite sum (`r ∈ Icc 1 M`), tail (`r ∈ Icc (M+1) N`), and truncation error!
  have hhead : |ssrwProb N (fun w => |ssrwPos N w| ≤ (E_nat : ℤ)) - (gaussianCDF ε - gaussianCDF (-ε))| ≤
      (1205 + 4 * (M : ℝ)) / Real.sqrt (N : ℝ) := by
    have h0 := hterm_approx 0 (Nat.zero_le M)
    simpa only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, zero_add, zero_sub] using h0
  have hfin_sum : |2 * ∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ r *
        (ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ)) - ksBridgeEpsTerm z ε r)| ≤
      2 * (M : ℝ) * ((1205 + 4 * (M : ℝ)) / Real.sqrt (N : ℝ)) := by
    rw [abs_mul, abs_of_pos two_pos]
    have hle : |∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ r *
        (ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ)) - ksBridgeEpsTerm z ε r)| ≤
        (M : ℝ) * ((1205 + 4 * (M : ℝ)) / Real.sqrt (N : ℝ)) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hsum_le : ∑ r ∈ Finset.Icc 1 M, |(-1 : ℝ) ^ r * (ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ)) - ksBridgeEpsTerm z ε r)| ≤
          ∑ _r ∈ Finset.Icc 1 M, ((1205 + 4 * (M : ℝ)) / Real.sqrt (N : ℝ)) := by
        apply Finset.sum_le_sum; intro r hr
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hterm_approx r (Finset.mem_Icc.mp hr).2
      rw [Finset.sum_const, Nat.card_Icc, show M + 1 - 1 = M by omega, nsmul_eq_mul] at hsum_le
      exact hsum_le
    linarith only [hle]
  have hfin_lt : (1205 + 4 * (M : ℝ)) / Real.sqrt (N : ℝ) + 2 * (M : ℝ) * ((1205 + 4 * (M : ℝ)) / Real.sqrt (N : ℝ)) < η / 4 := by
    have hcomb : (1205 + 4 * (M : ℝ)) / Real.sqrt (N : ℝ) + 2 * (M : ℝ) * ((1205 + 4 * (M : ℝ)) / Real.sqrt (N : ℝ)) ≤
        C_fin / Real.sqrt (N : ℝ) := by
      rw [show (1205 + 4 * (M : ℝ)) / Real.sqrt (N : ℝ) + 2 * (M : ℝ) * ((1205 + 4 * (M : ℝ)) / Real.sqrt (N : ℝ)) =
        (1205 + 4 * (M : ℝ) + 2 * (M : ℝ) * (1205 + 4 * (M : ℝ))) / Real.sqrt (N : ℝ) by ring]
      apply div_le_div_of_nonneg_right _ (le_of_lt hrt)
      dsimp only [C_fin]; nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
    have hC_lt : C_fin / Real.sqrt (N : ℝ) < η / 4 := by
      rw [div_lt_div_iff₀ hrt (by norm_num)]
      have hmul := (div_lt_iff₀ hη).mp hrt_gt
      linarith only [hmul, mul_comm η (Real.sqrt (N : ℝ))]
    linarith only [hcomb, hC_lt]
  -- Final triangle inequality!
  rw [hsplit]
  have hdiff_split : (ssrwProb N (fun w => |ssrwPos N w| ≤ (E_nat : ℤ)) +
        2 * ((∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ r * ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ))) +
             (∑ r ∈ Finset.Icc (M + 1) N, (-1 : ℝ) ^ r * ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ))))) -
      ksBridgeEpsProb z ε =
      (ssrwProb N (fun w => |ssrwPos N w| ≤ (E_nat : ℤ)) - (gaussianCDF ε - gaussianCDF (-ε))) +
      (2 * ∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ r *
        (ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ)) - ksBridgeEpsTerm z ε r)) +
      (2 * ∑ r ∈ Finset.Icc (M + 1) N, (-1 : ℝ) ^ r * ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ))) -
      (ksBridgeEpsProb z ε - ksBridgeEpsProbTrunc M z ε) := by
    unfold ksBridgeEpsProbTrunc
    have hsub_sum : ∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ r *
        (ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ)) - ksBridgeEpsTerm z ε r) =
      (∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ r * ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ))) -
      (∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ r * ksBridgeEpsTerm z ε r) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro r _; ring
    rw [hsub_sum]; ring
  rw [hdiff_split]
  have ht1 := abs_sub
    ((ssrwProb N (fun w => |ssrwPos N w| ≤ (E_nat : ℤ)) - (gaussianCDF ε - gaussianCDF (-ε))) +
      (2 * ∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ r *
        (ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ)) - ksBridgeEpsTerm z ε r)) +
      (2 * ∑ r ∈ Finset.Icc (M + 1) N, (-1 : ℝ) ^ r * ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ))))
    (ksBridgeEpsProb z ε - ksBridgeEpsProbTrunc M z ε)
  have ht2 := abs_add_le
    ((ssrwProb N (fun w => |ssrwPos N w| ≤ (E_nat : ℤ)) - (gaussianCDF ε - gaussianCDF (-ε))) +
      (2 * ∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ r *
        (ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ)) - ksBridgeEpsTerm z ε r)))
    (2 * ∑ r ∈ Finset.Icc (M + 1) N, (-1 : ℝ) ^ r * ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ)))
  have ht3 := abs_add_le
    (ssrwProb N (fun w => |ssrwPos N w| ≤ (E_nat : ℤ)) - (gaussianCDF ε - gaussianCDF (-ε)))
    (2 * ∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ r *
      (ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * (h_nat : ℤ)| ≤ (E_nat : ℤ)) - ksBridgeEpsTerm z ε r))
  linarith only [ht1, ht2, ht3, hhead, hfin_sum, hfin_lt, htail_bound, htrunc_err, hη]

/-- Helper: SSRW endpoint interval probability converges to `Φ(ε) - Φ(-ε)`. -/
private theorem ssrw_endpoint_interval_tendsto_gb {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ => ssrwProb N (fun w => |(ssrwPos N w : ℝ)| ≤ ε * Real.sqrt (N : ℝ)))
      Filter.atTop (nhds (gaussianCDF ε - gaussianCDF (-ε))) := by
  rw [Metric.tendsto_atTop]; intro η hη
  set N₀ : ℕ := ⌈(1210 / η) ^ 2⌉₊ + 2
  refine ⟨N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
  set E_nat : ℕ := ⌊ε * Real.sqrt (N : ℝ)⌋₊
  have heq : ssrwProb N (fun w => |(ssrwPos N w : ℝ)| ≤ ε * Real.sqrt (N : ℝ)) =
      ssrwProb N (fun w => |ssrwPos N w - 0| ≤ (E_nat : ℤ)) := by
    apply ssrwProb_congr; intro w; rw [sub_zero]
    constructor
    · intro hle
      have hx0 : 0 ≤ |ssrwPos N w| := abs_nonneg _
      have hnat : (|ssrwPos N w|).toNat ≤ E_nat := Nat.le_floor (by
        have h3 : ((|ssrwPos N w|).toNat : ℝ) = |(ssrwPos N w : ℝ)| := by
          rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hx0, Int.cast_abs]
        linarith only [hle, h3])
      have : ((|ssrwPos N w|).toNat : ℤ) = |ssrwPos N w| := Int.toNat_of_nonneg hx0; omega
    · intro hle
      have h1 : |(ssrwPos N w : ℝ)| ≤ (E_nat : ℝ) := by exact_mod_cast hle
      exact le_trans h1 (Nat.floor_le (by positivity))
  rw [Real.dist_eq, heq]
  have hbe := ssrwProb_interval_berry_esseen_gb hN1 0 (E_nat : ℤ) (Int.natCast_nonneg _)
  have hE_hi : (E_nat : ℝ) ≤ ε * Real.sqrt (N : ℝ) := Nat.floor_le (by positivity)
  have hE_lo : ε * Real.sqrt (N : ℝ) - 1 < (E_nat : ℝ) := by
    have := Nat.lt_floor_add_one (ε * Real.sqrt (N : ℝ)); linarith only [this]
  have hinv_pi : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    simpa using Real.sqrt_le_sqrt hpi
  have hlip1 : |gaussianCDF (((0 + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) - gaussianCDF ε| ≤ 1 / Real.sqrt (N : ℝ) := by
    have h1 := gaussianCDF_lipschitz (((0 + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) ε
    have harg : |((0 + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ) - ε| ≤ 1 / Real.sqrt (N : ℝ) := by
      rw [show ((0 + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ) - ε = ((E_nat : ℝ) - ε * Real.sqrt (N : ℝ)) / Real.sqrt (N : ℝ) by
        push_cast; field_simp [ne_of_gt hrt]; ring]
      rw [abs_div, abs_of_pos hrt, div_le_div_iff_of_pos_right hrt, abs_le]
      constructor <;> linarith only [hE_lo, hE_hi]
    nlinarith only [h1, hinv_pi, harg, abs_nonneg (((0 + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ) - ε)]
  have hlip2 : |gaussianCDF (((0 - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) - gaussianCDF (-ε)| ≤ 1 / Real.sqrt (N : ℝ) := by
    have h1 := gaussianCDF_lipschitz (((0 - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) (-ε)
    have harg : |((0 - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ) - (-ε)| ≤ 1 / Real.sqrt (N : ℝ) := by
      rw [show ((0 - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ) - (-ε) = (ε * Real.sqrt (N : ℝ) - (E_nat : ℝ)) / Real.sqrt (N : ℝ) by
        push_cast; field_simp [ne_of_gt hrt]; ring]
      rw [abs_div, abs_of_pos hrt, div_le_div_iff_of_pos_right hrt, abs_le]
      constructor <;> linarith only [hE_lo, hE_hi]
    nlinarith only [h1, hinv_pi, harg, abs_nonneg (((0 - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ) - (-ε))]
  have hrt_gt : 1210 / η < Real.sqrt (N : ℝ) := by
    have h1 : (1210 / η) ^ 2 < (N : ℝ) := by
      have hc := Nat.le_ceil ((1210 / η) ^ 2)
      have h2 : (⌈(1210 / η) ^ 2⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show ⌈(1210 / η) ^ 2⌉₊ + 1 ≤ N by omega)
      linarith only [hc, h2]
    have h2 := Real.sqrt_lt_sqrt (by positivity) h1; rwa [Real.sqrt_sq (by positivity)] at h2
  have hdiv_lt : 1203 / Real.sqrt (N : ℝ) < η := by
    rw [div_lt_iff₀ hrt]
    have hmul := (div_lt_iff₀ hη).mp hrt_gt
    linarith only [hmul, mul_comm η (Real.sqrt (N : ℝ)), hrt]
  have htri := abs_add_le
    (ssrwProb N (fun w => |ssrwPos N w - 0| ≤ (E_nat : ℤ)) -
      (gaussianCDF (((0 + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) -
       gaussianCDF (((0 - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ))))
    ((gaussianCDF (((0 + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) -
       gaussianCDF (((0 - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ))) -
     (gaussianCDF ε - gaussianCDF (-ε)))
  have htri2 := abs_sub
    (gaussianCDF (((0 + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) - gaussianCDF ε)
    (gaussianCDF (((0 - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) - gaussianCDF (-ε))
  have hrew1 : (ssrwProb N (fun w => |ssrwPos N w - 0| ≤ (E_nat : ℤ)) -
      (gaussianCDF (((0 + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) -
       gaussianCDF (((0 - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)))) +
      ((gaussianCDF (((0 + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) -
       gaussianCDF (((0 - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ))) -
     (gaussianCDF ε - gaussianCDF (-ε))) =
    ssrwProb N (fun w => |ssrwPos N w - 0| ≤ (E_nat : ℤ)) - (gaussianCDF ε - gaussianCDF (-ε)) := by ring
  have hrew2 : (gaussianCDF (((0 + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) - gaussianCDF ε) -
      (gaussianCDF (((0 - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) - gaussianCDF (-ε)) =
    (gaussianCDF (((0 + (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ)) -
       gaussianCDF (((0 - (E_nat : ℤ) : ℤ) : ℝ) / Real.sqrt (N : ℝ))) -
     (gaussianCDF ε - gaussianCDF (-ε)) := by ring
  rw [hrew1] at htri; rw [hrew2] at htri2
  linarith only [htri, htri2, hbe, hlip1, hlip2, hdiv_lt,
    show 1201 / Real.sqrt (N : ℝ) + 1 / Real.sqrt (N : ℝ) + 1 / Real.sqrt (N : ℝ) = 1203 / Real.sqrt (N : ℝ) by ring]

/-- **Theorem 4.5 (`ksBridgeEpsProb_bounds_and_lipschitz`) — Nonnegativity, Monotonicity, & `2`-Lipschitz Continuity of `ksBridgeEpsProb`**:
Directly from SSRW pointwise event inequalities passed to `N → ∞`:
1. `0 ≤ ksBridgeEpsProb z ε ≤ gaussianCDF ε - gaussianCDF (-ε)` for `0 < ε < z`;
2. `0 ≤ ksBridgeEpsProb z₂ ε - ksBridgeEpsProb z₁ ε ≤ 2 * (z₂ - z₁)` for `0 < ε < z₁ ≤ z₂`;
3. `0 ≤ ksBridgeEpsProb z ε₂ - ksBridgeEpsProb z ε₁ ≤ 2 * (ε₂ - ε₁)` for `0 < ε₁ ≤ ε₂ < z`. -/
theorem ksBridgeEpsProb_bounds_and_lipschitz :
    (∀ {z ε : ℝ}, 0 < ε → ε < z → 0 ≤ ksBridgeEpsProb z ε ∧ ksBridgeEpsProb z ε ≤ gaussianCDF ε - gaussianCDF (-ε)) ∧
    (∀ {z₁ z₂ ε : ℝ}, 0 < ε → ε < z₁ → z₁ ≤ z₂ →
      0 ≤ ksBridgeEpsProb z₂ ε - ksBridgeEpsProb z₁ ε ∧ ksBridgeEpsProb z₂ ε - ksBridgeEpsProb z₁ ε ≤ 2 * (z₂ - z₁)) ∧
    (∀ {z ε₁ ε₂ : ℝ}, 0 < ε₁ → ε₁ ≤ ε₂ → ε₂ < z →
      0 ≤ ksBridgeEpsProb z ε₂ - ksBridgeEpsProb z ε₁ ∧ ksBridgeEpsProb z ε₂ - ksBridgeEpsProb z ε₁ ≤ 2 * (ε₂ - ε₁)) := by
  have hsub_le : ∀ {N : ℕ} {A B C D : (Fin N → Bool) → Prop},
      (∀ w, A w → B w) → (∀ w, B w → ¬ A w → D w ∧ ¬ C w) → (∀ w, C w → D w) →
      0 ≤ ssrwProb N B - ssrwProb N A ∧ ssrwProb N B - ssrwProb N A ≤ ssrwProb N D - ssrwProb N C := by
    intro N A B C D hAB hdiff hCD
    refine ⟨sub_nonneg.mpr (ssrwProb_mono N hAB), ?_⟩
    rw [ssrwProb_sub_eq_of_imp_gb N hAB, ssrwProb_sub_eq_of_imp_gb N hCD]
    exact ssrwProb_mono N fun w ⟨hB, hnA⟩ => hdiff w hB hnA
  refine ⟨?_, ?_, ?_⟩
  · intro z ε hε hεz
    have hlim1 := ssrw_two_sided_bridge_lt_tendsto hε hεz
    have hlim2 := ssrw_endpoint_interval_tendsto_gb hε
    refine ⟨ge_of_tendsto' hlim1 (fun N => ssrwProb_nonneg N _),
      le_of_tendsto_of_tendsto' hlim1 hlim2 (fun N => ssrwProb_mono N fun _ h => h.2)⟩
  · intro z₁ z₂ ε hε hεz₁ h12
    have hlim1 := ssrw_two_sided_bridge_lt_tendsto hε hεz₁
    have hlim2 := ssrw_two_sided_bridge_lt_tendsto hε (lt_of_lt_of_le hεz₁ h12)
    have hsup1 := ssrw_two_sided_sup_lt_tendsto (lt_trans hε hεz₁)
    have hsup2 := ssrw_two_sided_sup_lt_tendsto (lt_of_lt_of_le (lt_trans hε hεz₁) h12)
    have hdiff_lim := hlim2.sub hlim1
    have hsup_lim := hsup2.sub hsup1
    have h0 : 0 ≤ ksBridgeEpsProb z₂ ε - ksBridgeEpsProb z₁ ε :=
      ge_of_tendsto' hdiff_lim (fun N => (hsub_le
        (fun w ⟨h1, h2⟩ => ⟨fun k hk => lt_of_lt_of_le (h1 k hk) (mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg _)), h2⟩)
        (fun w ⟨h2, hend⟩ hn1 => ⟨h2, fun h1 => hn1 ⟨h1, hend⟩⟩)
        (fun w h1 k hk => lt_of_lt_of_le (h1 k hk) (mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg _)))).1)
    have hle_sup : ksBridgeEpsProb z₂ ε - ksBridgeEpsProb z₁ ε ≤ bmSupCDF z₂ - bmSupCDF z₁ :=
      le_of_tendsto_of_tendsto' hdiff_lim hsup_lim (fun N => (hsub_le
        (fun w ⟨h1, h2⟩ => ⟨fun k hk => lt_of_lt_of_le (h1 k hk) (mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg _)), h2⟩)
        (fun w ⟨h2, hend⟩ hn1 => ⟨h2, fun h1 => hn1 ⟨h1, hend⟩⟩)
        (fun w h1 k hk => lt_of_lt_of_le (h1 k hk) (mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg _)))).2)
    have hlip := bmSupCDF_lipschitz (le_of_lt (lt_trans hε hεz₁)) h12
    exact ⟨h0, le_trans hle_sup (le_trans hlip.2.1 hlip.2.2)⟩
  · intro z ε₁ ε₂ hε₁ h12 hε₂z
    have hlim1 := ssrw_two_sided_bridge_lt_tendsto hε₁ (lt_of_le_of_lt h12 hε₂z)
    have hlim2 := ssrw_two_sided_bridge_lt_tendsto (lt_of_lt_of_le hε₁ h12) hε₂z
    have hend1 := ssrw_endpoint_interval_tendsto_gb hε₁
    have hend2 := ssrw_endpoint_interval_tendsto_gb (lt_of_lt_of_le hε₁ h12)
    have hdiff_lim := hlim2.sub hlim1
    have hend_lim := hend2.sub hend1
    have h0 : 0 ≤ ksBridgeEpsProb z ε₂ - ksBridgeEpsProb z ε₁ :=
      ge_of_tendsto' hdiff_lim (fun N => (hsub_le
        (fun w ⟨h1, h2⟩ => ⟨h1, le_trans h2 (mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg _))⟩)
        (fun w ⟨h1, h2⟩ hn1 => ⟨h2, fun h1e => hn1 ⟨h1, h1e⟩⟩)
        (fun w h2 => le_trans h2 (mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg _)))).1)
    have hle_end : ksBridgeEpsProb z ε₂ - ksBridgeEpsProb z ε₁ ≤
        (gaussianCDF ε₂ - gaussianCDF (-ε₂)) - (gaussianCDF ε₁ - gaussianCDF (-ε₁)) :=
      le_of_tendsto_of_tendsto' hdiff_lim hend_lim (fun N => (hsub_le
        (fun w ⟨h1, h2⟩ => ⟨h1, le_trans h2 (mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg _))⟩)
        (fun w ⟨h1, h2⟩ hn1 => ⟨h2, fun h1e => hn1 ⟨h1, h1e⟩⟩)
        (fun w h2 => le_trans h2 (mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg _)))).2)
    have hneg_eq : (gaussianCDF ε₂ - gaussianCDF (-ε₂)) - (gaussianCDF ε₁ - gaussianCDF (-ε₁)) =
        2 * (gaussianCDF ε₂ - gaussianCDF ε₁) := by
      rw [gaussianCDF_neg ε₂, gaussianCDF_neg ε₁]; ring
    have hlip := gaussianCDF_sub_le_gb h12
    exact ⟨h0, by linarith only [hle_end, hneg_eq, hlip]⟩

/-- **Theorem 4.6 (`tendsto_bridge_ks_ratio`) — Exact Small-`ε` Kolmogorov–Smirnov Bridge Limit**:
For every `z > 0`, as `ε → 0⁺`:
`ksBridgeEpsCDF z ε → ksBridgeCDF z = 1 - 2 ∑_{k ≥ 1} (-1)^{k-1} exp(-2 k^2 z^2)`. -/
theorem tendsto_bridge_ks_ratio {z : ℝ} (hz : 0 < z) :
    Filter.Tendsto (fun ε : ℝ => ksBridgeEpsCDF z ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (ksBridgeCDF z)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  -- Choose `j` large enough so BOTH the KS bridge tail AND the uniform `ε ≤ z / 2` ratio tail are `< η / 4`!
  set q : ℝ := Real.exp (-(z ^ 2 / 2))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith only [hz])
  have hpow_lim : Filter.Tendsto (fun j : ℕ => q ^ (2 * j + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hq_pos) hq_lt1).comp
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  set C_tail : ℝ := 2 * Real.exp (z ^ 2 / 8)
  have hCtail_pos : 0 < C_tail := by dsimp only [C_tail]; positivity
  obtain ⟨j, hj⟩ := (Metric.tendsto_atTop.mp hpow_lim) (η / (4 * C_tail)) (by positivity)
  have hqj_lt : q ^ (2 * j + 1) < η / (4 * C_tail) := by
    have h1 := hj j le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hq_pos _)] at h1; exact h1
  set M : ℕ := 2 * j
  -- Tail 1: `|ksBridgeCDF z - ksBridgeCDFTrunc M z| < η / 4`!
  have hks_tail : |ksBridgeCDF z - ksBridgeCDFTrunc M z| < η / 4 := by
    have hsand := ksBridgeCDF_sandwich hz j
    have hdiff : ksBridgeCDFTrunc (2 * j) z - ksBridgeCDFTrunc (2 * j + 1) z =
        2 * Real.exp (-2 * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * z ^ 2) := by
      unfold ksBridgeCDFTrunc
      have hI : Finset.Icc 1 (2 * j + 1) = insert (2 * j + 1) (Finset.Icc 1 (2 * j)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : 2 * j + 1 ∉ Finset.Icc 1 (2 * j) := by simp
      have hod : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hI, Finset.sum_insert hnot, hod]; ring
    have hexp_le : 2 * Real.exp (-2 * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * z ^ 2) ≤ C_tail * q ^ (2 * j + 1) := by
      have hge1 : (1 : ℝ) ≤ Real.exp (z ^ 2 / 8) := Real.one_le_exp (by positivity)
      have hle_q : Real.exp (-2 * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * z ^ 2) ≤ q ^ (2 * j + 1) := by
        dsimp only [q]; rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have h1 : ((2 * j + 1 : ℕ) : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * j + 1 by omega)
          nlinarith only [this]
        nlinarith only [h1, sq_nonneg z]
      dsimp only [C_tail]; nlinarith only [hge1, hle_q, Real.exp_pos (-2 * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * z ^ 2)]
    have hlt : C_tail * q ^ (2 * j + 1) < η / 4 := by
      have h1 := (lt_div_iff₀ (show 0 < 4 * C_tail by positivity)).mp hqj_lt
      nlinarith only [h1]
    rw [abs_lt]; constructor <;> linarith only [hsand.1, hsand.2, hdiff, hexp_le, hlt, hη]
  -- Finite-truncation convergence as `ε → 0⁺` via `tendsto_gaussianCDF_symm_quotient_gb`!
  have hfin_lim : Filter.Tendsto
      (fun ε : ℝ => ksBridgeEpsProbTrunc M z ε / (gaussianCDF ε - gaussianCDF (-ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ksBridgeCDFTrunc M z)) := by
    have hterm_lim : ∀ k ∈ Finset.Icc 1 M,
        Filter.Tendsto
          (fun ε : ℝ => (-1 : ℝ) ^ k * (ksBridgeEpsTerm z ε k / (gaussianCDF ε - gaussianCDF (-ε))))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * z ^ 2))) := by
      intro k _
      have hnum := tendsto_gaussianCDF_symm_quotient_gb (2 * (k : ℝ) * z)
      have hden := tendsto_gaussianCDF_symm_quotient_gb 0
      have hdiv := hnum.div hden (ne_of_gt (gaussianPDF_pos 0))
      have hratio : gaussianPDF (2 * (k : ℝ) * z) / gaussianPDF 0 = Real.exp (-2 * (k : ℝ) ^ 2 * z ^ 2) := by
        unfold gaussianPDF
        have hsqrt_ne : (1 / Real.sqrt (2 * Real.pi)) ≠ 0 := ne_of_gt (div_pos one_pos (Real.sqrt_pos.mpr (by positivity)))
        rw [show -((0 : ℝ) ^ 2 / 2) = 0 by ring, Real.exp_zero, mul_one,
          show -((2 * (k : ℝ) * z) ^ 2 / 2) = -2 * (k : ℝ) ^ 2 * z ^ 2 by ring, mul_div_cancel_left₀ _ hsqrt_ne]
      rw [hratio] at hdiv
      have hmul := (tendsto_const_nhds (x := (-1 : ℝ) ^ k)).mul hdiv
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have h2ε : 2 * ε ≠ 0 := ne_of_gt (mul_pos two_pos hε)
      simp only [Pi.div_apply, ksBridgeEpsTerm, zero_add, zero_sub]
      rw [div_div_div_cancel_right₀ h2ε]
    have hsum : Filter.Tendsto
        (fun ε : ℝ => ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ k * (ksBridgeEpsTerm z ε k / (gaussianCDF ε - gaussianCDF (-ε))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * z ^ 2))) := by
      have hgen : ∀ (S : Finset ℕ) (f : ℕ → ℝ → ℝ) (L : ℕ → ℝ),
          (∀ k ∈ S, Filter.Tendsto (f k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L k))) →
          Filter.Tendsto (fun ε => ∑ k ∈ S, f k ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ k ∈ S, L k)) := by
        intro S f L
        refine Finset.induction_on S ?_ ?_
        · intro _; simp
        · intro a s ha ih hlim
          simp_rw [Finset.sum_insert ha]
          exact (hlim a (Finset.mem_insert_self a s)).add (ih fun k hk => hlim k (Finset.mem_insert_of_mem hk))
      exact hgen (Finset.Icc 1 M) _ _ hterm_lim
    have hcomb := (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (2 : ℝ))).mul hsum)
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    have hden_ne : gaussianCDF ε - gaussianCDF (-ε) ≠ 0 :=
      ne_of_gt (sub_pos.mpr (gaussianCDF_strictMono (by linarith only [hε'])))
    unfold ksBridgeEpsProbTrunc
    rw [add_div, div_self hden_ne, mul_div_assoc, Finset.sum_div]
    congr 2; apply Finset.sum_congr rfl; intro k _; ring
  rcases Metric.tendsto_nhdsWithin_nhds.mp hfin_lim (η / 4) (by positivity) with ⟨ε₁, hε₁, hfin_bd⟩
  refine ⟨min ε₁ (z / 2), lt_min hε₁ (by positivity), fun ε hε_pos hε_dist => ?_⟩
  have hε_pos' : 0 < ε := hε_pos
  have hε_lt : ε < min ε₁ (z / 2) := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos'] at hε_dist; exact hε_dist
  have hε_lt_ε₁ : ε < ε₁ := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_le_half : ε ≤ z / 2 := le_of_lt (lt_of_lt_of_le hε_lt (min_le_right _ _))
  have hε_lt_z : ε < z := by linarith only [hε_le_half, hz]
  -- Tail 2 (uniform over `0 < ε ≤ z / 2`!): `|ksBridgeEpsCDF z ε - ksBridgeEpsProbTrunc M z ε / (Φ(ε) - Φ(-ε))| < η / 4`!
  have heps_tail : |ksBridgeEpsCDF z ε - ksBridgeEpsProbTrunc M z ε / (gaussianCDF ε - gaussianCDF (-ε))| < η / 4 := by
    have hden_pos : 0 < gaussianCDF ε - gaussianCDF (-ε) :=
      sub_pos.mpr (gaussianCDF_strictMono (by linarith only [hε_pos']))
    have hsand := ksBridgeEpsProb_sandwich hε_pos' hε_lt_z j
    have hdiff_eq : ksBridgeEpsProbTrunc (2 * j) z ε - ksBridgeEpsProbTrunc (2 * j + 1) z ε =
        2 * ksBridgeEpsTerm z ε (2 * j + 1) := by
      unfold ksBridgeEpsProbTrunc
      have hI : Finset.Icc 1 (2 * j + 1) = insert (2 * j + 1) (Finset.Icc 1 (2 * j)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : 2 * j + 1 ∉ Finset.Icc 1 (2 * j) := by simp
      have hod : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hI, Finset.sum_insert hnot, hod]; ring
    -- MVT ratio bound: `2 * ksBridgeEpsTerm z ε (2j + 1) / (Φ(ε) - Φ(-ε)) ≤ 2 exp(z^2/8) q^{2j+1}`!
    have hratio_le : 2 * ksBridgeEpsTerm z ε (2 * j + 1) / (gaussianCDF ε - gaussianCDF (-ε)) ≤
        C_tail * q ^ (2 * j + 1) := by
      rcases gaussianCDF_symm_diff_mvt_gb (2 * ((2 * j + 1 : ℕ) : ℝ) * z) hε_pos' with ⟨ξ_k, hlo_k, _, heq_k⟩
      rcases gaussianCDF_symm_diff_mvt_gb 0 hε_pos' with ⟨ξ_0, hlo_0, hhi_0, heq_0⟩
      rw [zero_add, zero_sub] at heq_0
      unfold ksBridgeEpsTerm; rw [heq_k, heq_0]
      have h2ε_ne : 2 * ε ≠ 0 := ne_of_gt (mul_pos two_pos hε_pos')
      rw [mul_div_assoc, mul_div_mul_left _ _ h2ε_ne]
      have hξk_ge : ((2 * j + 1 : ℕ) : ℝ) * z ≤ ξ_k := by push_cast at hlo_k ⊢; nlinarith only [hlo_k, hε_le_half, hz, show (0 : ℝ) ≤ (j : ℝ) by positivity]
      have hξ0_sq : ξ_0 ^ 2 ≤ z ^ 2 / 4 := by
        have habs : |ξ_0| ≤ z / 2 := abs_le.mpr ⟨by linarith only [hlo_0, hε_le_half], by linarith only [hhi_0, hε_le_half]⟩
        have hsq : |ξ_0| ^ 2 ≤ (z / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at hsq; linarith only [hsq]
      have hξk_sq : ((2 * j + 1 : ℕ) : ℝ) * z ^ 2 ≤ ξ_k ^ 2 := by
        have h1 : ((2 * j + 1 : ℕ) : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * j + 1 by omega)
          nlinarith only [this]
        have h2 : (((2 * j + 1 : ℕ) : ℝ) * z) ^ 2 ≤ ξ_k ^ 2 := pow_le_pow_left₀ (by positivity) hξk_ge 2
        have h3 : ((2 * j + 1 : ℕ) : ℝ) * z ^ 2 ≤ (((2 * j + 1 : ℕ) : ℝ) * z) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg z)
        linarith only [h2, h3]
      have hpdf_ratio : gaussianPDF ξ_k / gaussianPDF ξ_0 ≤ Real.exp (z ^ 2 / 8) * q ^ (2 * j + 1) := by
        unfold gaussianPDF
        have hsqrt_ne : (1 / Real.sqrt (2 * Real.pi)) ≠ 0 := ne_of_gt (div_pos one_pos (Real.sqrt_pos.mpr (by positivity)))
        rw [mul_div_mul_left _ _ hsqrt_ne, ← Real.exp_sub]
        dsimp only [q]; rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr; linarith only [hξ0_sq, hξk_sq]
      dsimp only [C_tail]; linarith only [hpdf_ratio]
    have hlt : C_tail * q ^ (2 * j + 1) < η / 4 := by
      have h1 := (lt_div_iff₀ (show 0 < 4 * C_tail by positivity)).mp hqj_lt; nlinarith only [h1]
    unfold ksBridgeEpsCDF; rw [← sub_div, abs_div, abs_of_pos hden_pos]
    have habs_num : |ksBridgeEpsProb z ε - ksBridgeEpsProbTrunc M z ε| ≤ 2 * ksBridgeEpsTerm z ε (2 * j + 1) := by
      rw [abs_le]; constructor <;> linarith only [hsand.1, hsand.2, hdiff_eq]
    have hdiv_le := div_le_div_of_nonneg_right habs_num (le_of_lt hden_pos)
    linarith only [hdiv_le, hratio_le, hlt]
  have hfin_err : |ksBridgeEpsProbTrunc M z ε / (gaussianCDF ε - gaussianCDF (-ε)) - ksBridgeCDFTrunc M z| < η / 4 := by
    have h1 := hfin_bd hε_pos' (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos']; exact hε_lt_ε₁)
    rwa [Real.dist_eq] at h1
  rw [Real.dist_eq]
  have hrew : ksBridgeEpsCDF z ε - ksBridgeCDF z =
      (ksBridgeEpsCDF z ε - ksBridgeEpsProbTrunc M z ε / (gaussianCDF ε - gaussianCDF (-ε))) +
      (ksBridgeEpsProbTrunc M z ε / (gaussianCDF ε - gaussianCDF (-ε)) - ksBridgeCDFTrunc M z) -
      (ksBridgeCDF z - ksBridgeCDFTrunc M z) := by ring
  rw [hrew]
  have ht1 := abs_sub
    ((ksBridgeEpsCDF z ε - ksBridgeEpsProbTrunc M z ε / (gaussianCDF ε - gaussianCDF (-ε))) +
     (ksBridgeEpsProbTrunc M z ε / (gaussianCDF ε - gaussianCDF (-ε)) - ksBridgeCDFTrunc M z))
    (ksBridgeCDF z - ksBridgeCDFTrunc M z)
  have ht2 := abs_add_le
    (ksBridgeEpsCDF z ε - ksBridgeEpsProbTrunc M z ε / (gaussianCDF ε - gaussianCDF (-ε)))
    (ksBridgeEpsProbTrunc M z ε / (gaussianCDF ε - gaussianCDF (-ε)) - ksBridgeCDFTrunc M z)
  linarith only [ht1, ht2, heps_tail, hfin_err, hks_tail, hη]

theorem ksBridgeCDF_nonneg (z : ℝ) : 0 ≤ ksBridgeCDF z := by
  by_cases hz : z ≤ 0
  · rw [ksBridgeCDF_nonpos hz]
  · have hz_pos : 0 < z := not_le.mp hz
    have hlim := tendsto_bridge_ks_ratio hz_pos
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hz_pos] with ε ⟨hε_pos, hεz⟩
    unfold ksBridgeEpsCDF
    exact div_nonneg (ksBridgeEpsProb_bounds_and_lipschitz.1 hε_pos hεz).1
      (le_of_lt (sub_pos.mpr (gaussianCDF_strictMono (by linarith only [hε_pos]))))

theorem ksBridgeCDF_mono : Monotone ksBridgeCDF := by
  intro z₁ z₂ h12
  by_cases hz₁ : z₁ ≤ 0
  · rw [ksBridgeCDF_nonpos hz₁]; exact ksBridgeCDF_nonneg z₂
  · have hz₁_pos : 0 < z₁ := not_le.mp hz₁
    have hz₂_pos : 0 < z₂ := lt_of_lt_of_le hz₁_pos h12
    refine le_of_tendsto_of_tendsto (tendsto_bridge_ks_ratio hz₁_pos) (tendsto_bridge_ks_ratio hz₂_pos) ?_
    filter_upwards [Ioo_mem_nhdsGT hz₁_pos] with ε ⟨hε_pos, hεz₁⟩
    unfold ksBridgeEpsCDF
    have hden_pos : 0 < gaussianCDF ε - gaussianCDF (-ε) :=
      sub_pos.mpr (gaussianCDF_strictMono (by linarith only [hε_pos]))
    have hle := (ksBridgeEpsProb_bounds_and_lipschitz.2.1 hε_pos hεz₁ h12).1
    exact div_le_div_of_nonneg_right (by linarith only [hle]) (le_of_lt hden_pos)




/-! ### Part 4D. Zero-Smoothing Lindeberg Bridge Transfer & Syracuse Kolmogorov–Smirnov Bridge Law -/

private theorem isCoordInterval_two_sided_bridge_gb (K : ℕ) (z ε : ℝ) :
    IsCoordInterval K (fun xs =>
      (∀ r ∈ Finset.Icc 1 K, -z ≤ (xs.take r).sum ∧ (xs.take r).sum ≤ z) ∧
        -ε ≤ xs.sum ∧ xs.sum ≤ ε) := by
  intro pre suf hlen
  have htake_sum : ∀ (x : ℝ) (r : ℕ), r ∈ Finset.Icc 1 K →
      ((pre ++ x :: suf).take r).sum =
        if r ≤ pre.length then (pre.take r).sum else x + (pre.sum + (suf.take (r - 1 - pre.length)).sum) := by
    intro x r hr
    by_cases hle : r ≤ pre.length
    · simp only [hle, ↓reduceIte]
      rw [List.take_append_of_le_length hle]
    · simp only [hle, ↓reduceIte]
      have hsub : r - pre.length = (r - 1 - pre.length) + 1 := by omega
      rw [List.take_append, List.take_of_length_le (by omega : pre.length ≤ r), List.sum_append]
      conv_lhs => rw [hsub, List.take_succ_cons, List.sum_cons]
      ring
  have hsum_all : ∀ x : ℝ, (pre ++ x :: suf).sum = x + (pre.sum + suf.sum) := by
    intro x; rw [List.sum_append, List.sum_cons]; ring
  by_cases hpre : ∀ r ∈ Finset.Icc 1 pre.length, -z ≤ (pre.take r).sum ∧ (pre.take r).sum ≤ z
  · set S_idx : Finset ℕ := Finset.Icc (pre.length + 1) K
    have hS_ne : S_idx.Nonempty := ⟨pre.length + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    let sOf : ℕ → ℝ := fun r => pre.sum + (suf.take (r - 1 - pre.length)).sum
    set L : ℝ := max (-ε - (pre.sum + suf.sum)) (S_idx.sup' hS_ne (fun r => -z - sOf r))
    set U : ℝ := min (ε - (pre.sum + suf.sum)) (S_idx.inf' hS_ne (fun r => z - sOf r))
    refine ⟨fun x => L ≤ x ∧ x ≤ U, fun x => ?_,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨L, U, Or.inl (fun _ => Iff.rfl)⟩)))⟩
    constructor
    · rintro ⟨hall, hlo_e, hhi_e⟩
      rw [hsum_all] at hlo_e hhi_e
      constructor
      · refine max_le (by linarith only [hlo_e]) (Finset.sup'_le hS_ne _ fun r hr => ?_)
        have hrK : r ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
        have hnot : ¬ r ≤ pre.length := by have := (Finset.mem_Icc.mp hr).1; omega
        have h1 := (hall r hrK).1
        rw [htake_sum x r hrK] at h1; simp only [hnot, ↓reduceIte] at h1
        dsimp only [sOf]; linarith only [h1]
      · refine le_min (by linarith only [hhi_e]) (Finset.le_inf' hS_ne _ fun r hr => ?_)
        have hrK : r ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
        have hnot : ¬ r ≤ pre.length := by have := (Finset.mem_Icc.mp hr).1; omega
        have h2 := (hall r hrK).2
        rw [htake_sum x r hrK] at h2; simp only [hnot, ↓reduceIte] at h2
        dsimp only [sOf]; linarith only [h2]
    · rintro ⟨hLx, hxU⟩
      have hL1 : -ε - (pre.sum + suf.sum) ≤ x := le_trans (le_max_left _ _) hLx
      have hL2 : S_idx.sup' hS_ne (fun r => -z - sOf r) ≤ x := le_trans (le_max_right _ _) hLx
      have hU1 : x ≤ ε - (pre.sum + suf.sum) := le_trans hxU (min_le_left _ _)
      have hU2 : x ≤ S_idx.inf' hS_ne (fun r => z - sOf r) := le_trans hxU (min_le_right _ _)
      refine ⟨fun r hr => ?_, by rw [hsum_all]; linarith only [hL1], by rw [hsum_all]; linarith only [hU1]⟩
      rw [htake_sum x r hr]
      by_cases hle : r ≤ pre.length
      · simp only [hle, ↓reduceIte]
        exact hpre r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, hle⟩)
      · simp only [hle, ↓reduceIte]
        have hrS : r ∈ S_idx := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hr).2⟩
        have hlo_r : -z - sOf r ≤ x := le_trans (Finset.le_sup' (fun r => -z - sOf r) hrS) hL2
        have hhi_r : x ≤ z - sOf r := le_trans hU2 (Finset.inf'_le (fun r => z - sOf r) hrS)
        dsimp only [sOf] at hlo_r hhi_r
        exact ⟨by linarith only [hlo_r], by linarith only [hhi_r]⟩
  · refine ⟨fun _ => False, fun x => ?_, Or.inl (fun _ => id)⟩
    simp only [iff_false]; rintro ⟨hall, _, _⟩
    apply hpre; intro r hr
    have hrK : r ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, by have := (Finset.mem_Icc.mp hr).2; omega⟩
    have h := hall r hrK
    have hrle : r ≤ pre.length := (Finset.mem_Icc.mp hr).2
    rw [htake_sum x r hrK] at h; simp only [hrle, ↓reduceIte] at h; exact h

private def syrWalkVal_gb (X j N : ℕ) : ℝ :=
  (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ))

private theorem syracuseIncrements_replicate_take_sum_gb (K d r N : ℕ) (hr : r ≤ K) :
    (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum =
      2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) N).sum : ℝ) := by
  have hnat : ∀ (k m₀ M : ℕ),
      ((syracuseIncrements (List.replicate k d) (syracuseIter m₀ M)).take k).sum =
        (syracuseVals (m₀ + k * d) M).sum - (syracuseVals m₀ M).sum := by
    intro k; induction k with
    | zero => intro m₀ M; simp [syracuseIncrements]
    | succ k ih =>
        intro m₀ M
        have hvals_add : ∀ a b n : ℕ, (syracuseVals (a + b) n).sum =
            (syracuseVals a n).sum + (syracuseVals b (syracuseIter a n)).sum := by
          intro a; induction a with
          | zero => intro b n; simp [syracuseVals, syracuseIter_zero]
          | succ a iha =>
              intro b n
              have h1 : (a + 1) + b = (a + b) + 1 := by omega
              simp only [Nat.succ_add, syracuseVals, List.sum_cons, syracuseIter_succ]
              rw [iha b (syracuseStep n)]; ring
        simp only [List.replicate_succ, syracuseIncrements, List.take_succ_cons, List.sum_cons]
        have hstep := ih (m₀ + d) M
        rw [add_comm m₀ d, syracuseIter_add] at hstep
        have hle1 : (syracuseVals m₀ M).sum ≤ (syracuseVals (m₀ + d) M).sum := by
          rw [hvals_add]; omega
        have hle2 : (syracuseVals (m₀ + d) M).sum ≤ (syracuseVals (m₀ + d + k * d) M).sum := by
          rw [hvals_add (m₀ + d) (k * d) M]; omega
        have hkd : m₀ + (k + 1) * d = m₀ + d + k * d := by ring
        have hsplit0 := hvals_add m₀ d M
        rw [add_comm d m₀] at hstep
        rw [hstep, hkd]; omega
  have htake_rep : ∀ (K' k M : ℕ), k ≤ K' →
      (syracuseIncrements (List.replicate K' d) M).take k = syracuseIncrements (List.replicate k d) M := by
    intro K'; induction K' with
    | zero =>
        intro k M hk
        have hk0 : k = 0 := by omega
        subst hk0; simp [syracuseIncrements]
    | succ K' ih =>
        intro k M hk; cases k with
        | zero => simp [syracuseIncrements]
        | succ k' =>
            simp only [List.replicate_succ, syracuseIncrements, List.take_succ_cons]
            exact congrArg _ (ih k' (syracuseIter d M) (by omega))
  have hlen_inc : ∀ (k M : ℕ), (syracuseIncrements (List.replicate k d) M).length = k := by
    intro k; induction k with
    | zero => intro _; simp [syracuseIncrements]
    | succ k ih => intro M; simp [List.replicate_succ, syracuseIncrements, ih]
  rw [← List.map_take, htake_rep K r N hr]
  have hsum_map : ∀ (l : List ℕ),
      (l.map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).sum = 2 * (l.length : ℝ) * (d : ℝ) - (l.sum : ℝ) := by
    intro l; induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring
  rw [hsum_map, hlen_inc r N]
  have hnat0 := hnat r 0 N
  simp only [syracuseIter_zero, zero_add, syracuseVals, List.sum_nil, Nat.sub_zero,
    List.take_of_length_le (show (syracuseIncrements (List.replicate r d) N).length ≤ r by rw [hlen_inc])] at hnat0
  rw [hnat0]; push_cast; ring

private theorem exp_neg_le_two_div_sq_gb {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ 2 / y ^ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hy) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.mul_one] at hsum
  have hsq : y ^ 2 / 2 ≤ Real.exp y := by linarith
  rw [Real.exp_neg, le_div_iff₀ (by positivity)]
  have hpos : 0 < Real.exp y := Real.exp_pos y
  have h1 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (le_of_lt hpos))
  rw [inv_mul_cancel₀ (ne_of_gt hpos)] at h1
  linarith

private theorem ssrw_block_osc_bound_gb (K : ℕ) {M : ℕ} (hM : 1 ≤ M) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ssrwProb (K * M) (fun w => ∃ r < K, ∃ t ≤ M, Λ ≤ |(ssrwPos (r * M + t) w : ℝ) - (ssrwPos (r * M) w : ℝ)|) ≤
      (K : ℝ) * (6 * Real.exp (-(Λ ^ 2 / (18 * (M : ℝ))))) := by
  induction K with
  | zero =>
      simp only [Nat.cast_zero, zero_mul]
      have h0 : ssrwProb (0 * M) (fun w => ∃ r < 0, ∃ t ≤ M, Λ ≤ |(ssrwPos (r * M + t) w : ℝ) - (ssrwPos (r * M) w : ℝ)|) = 0 := by
        unfold ssrwProb; simp
      linarith
  | succ K ih =>
      have hlen_eq : (K + 1) * M = M + K * M := by ring
      have hsplit : ssrwProb ((K + 1) * M)
          (fun w => ∃ r < K + 1, ∃ t ≤ M, Λ ≤ |(ssrwPos (r * M + t) w : ℝ) - (ssrwPos (r * M) w : ℝ)|) ≤
          ssrwProb ((K + 1) * M) (fun w => ∃ t ≤ M, Λ ≤ |(ssrwPos t w : ℝ)|) +
          ssrwProb ((K + 1) * M) (fun w => ∃ r < K, ∃ t ≤ M,
            Λ ≤ |(ssrwPos (M + (r * M + t)) w : ℝ) - (ssrwPos (M + r * M) w : ℝ)|) := by
        refine le_trans (ssrwProb_mono ((K + 1) * M) ?_) (ssrwProb_union_le ((K + 1) * M) _ _)
        intro w ⟨r, hr, t, ht, hge⟩
        cases r with
        | zero => left; refine ⟨t, ht, ?_⟩; simpa [ssrwPos_zero] using hge
        | succ r' =>
            right; refine ⟨r', by omega, t, ht, ?_⟩
            have h1 : (r' + 1) * M + t = M + (r' * M + t) := by ring
            have h2 : (r' + 1) * M = M + r' * M := by ring
            rwa [h1, h2] at hge
      -- First block via `ssrwProb_proj_prefix_gb`!
      have hfirst : ssrwProb ((K + 1) * M) (fun w => ∃ t ≤ M, Λ ≤ |(ssrwPos t w : ℝ)|) =
          ssrwProb M (fun w₀ => ∃ t ≤ M, Λ ≤ |(ssrwPos t w₀ : ℝ)|) := by
        rw [ssrwProb_proj_prefix_gb (show M ≤ (K + 1) * M by nlinarith)]
        apply ssrwProb_congr; intro w
        refine exists_congr fun t => and_congr_right fun ht => ?_
        have hpos : ssrwPos t (fun i : Fin M => w ⟨i.val, lt_of_lt_of_le i.isLt (by nlinarith)⟩) = ssrwPos t w := by
          unfold ssrwPos
          refine Finset.sum_nbij (fun i => ⟨i.val, lt_of_lt_of_le i.isLt (by nlinarith)⟩) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
          · intro j hj; exact ⟨⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
          · intro _ _; rfl
        rw [hpos]
      -- Remaining `K` blocks via `finCongr hlen_eq` + `ssrwExp_split_add M (K * M)`!
      have hsecond : ssrwProb ((K + 1) * M) (fun w => ∃ r < K, ∃ t ≤ M,
          Λ ≤ |(ssrwPos (M + (r * M + t)) w : ℝ) - (ssrwPos (M + r * M) w : ℝ)|) =
          ssrwProb (K * M) (fun w_rest => ∃ r < K, ∃ t ≤ M,
            Λ ≤ |(ssrwPos (r * M + t) w_rest : ℝ) - (ssrwPos (r * M) w_rest : ℝ)|) := by
        have hreidx : ∀ (E₁ : (Fin ((K + 1) * M) → Bool) → Prop) (E₂ : (Fin (M + K * M) → Bool) → Prop),
            (∀ w, E₁ w ↔ E₂ (fun i => w ⟨i.val, hlen_eq.symm ▸ i.isLt⟩)) →
            ssrwProb ((K + 1) * M) E₁ = ssrwProb (M + K * M) E₂ := by
          intro E₁ E₂ hiff
          simp_rw [← ssrwExp_indicator]; unfold ssrwExp; congr 1
          · let e : (Fin ((K + 1) * M) → Bool) ≃ (Fin (M + K * M) → Bool) :=
              Equiv.arrowCongr (finCongr hlen_eq) (Equiv.refl Bool)
            refine Fintype.sum_equiv e _ _ fun w => ?_
            have h1 : E₁ w ↔ E₂ (e w) := hiff w
            by_cases hp : E₁ w
            · have hp' : E₂ (e w) := h1.mp hp; simp only [hp, hp', ↓reduceIte]
            · have hp' : ¬ E₂ (e w) := fun h => hp (h1.mpr h); simp only [hp, hp', ↓reduceIte]
          · rw [hlen_eq]
        have hpos_reidx : ∀ (w : Fin ((K + 1) * M) → Bool) (s : ℕ),
            ssrwPos s (fun i : Fin (M + K * M) => w ⟨i.val, hlen_eq.symm ▸ i.isLt⟩) = ssrwPos s w := by
          intro w s; unfold ssrwPos
          refine Finset.sum_nbij (fun i => ⟨i.val, hlen_eq.symm ▸ i.isLt⟩) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
          · intro j hj; exact ⟨⟨j.val, hlen_eq ▸ j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
          · intro _ _; rfl
        rw [hreidx _ (fun w => ∃ r < K, ∃ t ≤ M, Λ ≤ |(ssrwPos (M + (r * M + t)) w : ℝ) - (ssrwPos (M + r * M) w : ℝ)|)
          (fun w => exists_congr fun r => and_congr Iff.rfl (exists_congr fun t => and_congr Iff.rfl (by rw [hpos_reidx, hpos_reidx])))]
        simp_rw [← ssrwExp_indicator]
        rw [ssrwExp_split_add M (K * M)]
        have hdiff_split : ∀ (w₀ : Fin M → Bool) (w₂ : Fin (K * M) → Bool) (s : ℕ), s ≤ K * M →
            ssrwPos (M + s) ((ssrwSplitEquiv M (K * M)).symm (w₀, w₂)) -
              ssrwPos M ((ssrwSplitEquiv M (K * M)).symm (w₀, w₂)) = ssrwPos s w₂ := by
          intro w₀ w₂ s hs
          set w := (ssrwSplitEquiv M (K * M)).symm (w₀, w₂)
          have hsub : ssrwPos (M + s) w - ssrwPos M w =
              ∑ i ∈ (Finset.univ : Finset (Fin (M + K * M))).filter (fun i => M ≤ i.val ∧ i.val < M + s), ssrwStep (w i) := by
            unfold ssrwPos
            have hdisj : Disjoint
                ((Finset.univ : Finset (Fin (M + K * M))).filter (fun i => i.val < M))
                ((Finset.univ : Finset (Fin (M + K * M))).filter (fun i => M ≤ i.val ∧ i.val < M + s)) := by
              rw [Finset.disjoint_left]; intro i h1 h2; have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
            have hunion : (Finset.univ : Finset (Fin (M + K * M))).filter (fun i => i.val < M + s) =
                ((Finset.univ : Finset (Fin (M + K * M))).filter (fun i => i.val < M)) ∪
                ((Finset.univ : Finset (Fin (M + K * M))).filter (fun i => M ≤ i.val ∧ i.val < M + s)) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
            rw [hunion, Finset.sum_union hdisj]; ring
          rw [hsub]; unfold ssrwPos
          symm
          refine Finset.sum_nbij (fun j : Fin (K * M) => ⟨M + j.val, by have := j.isLt; omega⟩) ?_ ?_ ?_ ?_
          · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := (Finset.mem_filter.mp hj).2; omega⟩
          · intro j₁ _ j₂ _ h
            apply Fin.ext
            have hval : M + j₁.val = M + j₂.val := by simpa [Fin.ext_iff] using h
            omega
          · intro i hi
            have hbd := (Finset.mem_filter.mp hi).2
            refine ⟨⟨i.val - M, by have := i.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
          · intro j _
            have hnot : ¬ M + j.val < M := by omega
            have hwj : w ⟨M + j.val, by have := j.isLt; omega⟩ = w₂ j := by
              dsimp only [w]; simp [ssrwSplitEquiv, hnot]
            rw [hwj]
        have hinner : ∀ w₀ : Fin M → Bool,
            ssrwExp (K * M) (fun w₂ =>
              @ite ℝ (∃ r < K, ∃ t ≤ M,
                Λ ≤ |(ssrwPos (M + (r * M + t)) ((ssrwSplitEquiv M (K * M)).symm (w₀, w₂)) : ℝ) -
                     (ssrwPos (M + r * M) ((ssrwSplitEquiv M (K * M)).symm (w₀, w₂)) : ℝ)|)
                (Classical.propDecidable _) 1 0) =
            ssrwExp (K * M) (fun w₂ =>
              @ite ℝ (∃ r < K, ∃ t ≤ M, Λ ≤ |(ssrwPos (r * M + t) w₂ : ℝ) - (ssrwPos (r * M) w₂ : ℝ)|)
                (Classical.propDecidable _) 1 0) := by
          intro w₀; congr 1; funext w₂
          have hiff : (∃ r < K, ∃ t ≤ M,
              Λ ≤ |(ssrwPos (M + (r * M + t)) ((ssrwSplitEquiv M (K * M)).symm (w₀, w₂)) : ℝ) -
                   (ssrwPos (M + r * M) ((ssrwSplitEquiv M (K * M)).symm (w₀, w₂)) : ℝ)|) ↔
              (∃ r < K, ∃ t ≤ M, Λ ≤ |(ssrwPos (r * M + t) w₂ : ℝ) - (ssrwPos (r * M) w₂ : ℝ)|) := by
            refine exists_congr fun r => and_congr_right fun hr => exists_congr fun t => and_congr_right fun ht => ?_
            have h1 := hdiff_split w₀ w₂ (r * M + t) (by nlinarith)
            have h2 := hdiff_split w₀ w₂ (r * M) (by nlinarith)
            have hsubZ : ssrwPos (M + (r * M + t)) ((ssrwSplitEquiv M (K * M)).symm (w₀, w₂)) -
                ssrwPos (M + r * M) ((ssrwSplitEquiv M (K * M)).symm (w₀, w₂)) =
                ssrwPos (r * M + t) w₂ - ssrwPos (r * M) w₂ := by linarith only [h1, h2]
            have hsubR : (ssrwPos (M + (r * M + t)) ((ssrwSplitEquiv M (K * M)).symm (w₀, w₂)) : ℝ) -
                (ssrwPos (M + r * M) ((ssrwSplitEquiv M (K * M)).symm (w₀, w₂)) : ℝ) =
                (ssrwPos (r * M + t) w₂ : ℝ) - (ssrwPos (r * M) w₂ : ℝ) := by exact_mod_cast hsubZ
            rw [hsubR]
          by_cases hp : ∃ r < K, ∃ t ≤ M, Λ ≤ |(ssrwPos (r * M + t) w₂ : ℝ) - (ssrwPos (r * M) w₂ : ℝ)|
          · have hp' := hiff.mpr hp; simp only [hp, hp', ↓reduceIte]
          · have hp' := mt hiff.mp hp; simp only [hp, hp', ↓reduceIte]
        simp_rw [hinner]
        unfold ssrwExp
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
      have het := ssrw_etemadi_maximal hM hΛ
      push_cast; linarith only [hsplit, hfirst, hsecond, het, ih]

/-- Grid-level Syracuse-to-SSRW transfer for `List.replicate K d` on `oddIcc X` for ALL `IsCoordInterval K E`. -/
private theorem syr_grid_to_ssrw_grid_gb {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let d := ⌊(c / (K : ℝ)) * Real.log (X : ℝ)⌋₊
      1 ≤ d ∧ K * d ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧ ⌊c * Real.log (X : ℝ)⌋₊ - K * d ≤ d ∧
      ∀ {E : List ℝ → Prop}, IsCoordInterval K E →
        |probOddIcc X (fun N => E ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) -
          ssrwGridProb K d E| < ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set ε_c : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hεc_pos : 0 < ε_c := by
    dsimp only [ε_c]; have := (lt_div_iff₀ hlog43).mp hc1; linarith only [this]
  set ρ : ℝ := min (c / (4 * (K : ℝ))) ((2 / 5 : ℝ) * tvBeta)
  have htvBeta_pos : 0 < tvBeta := by unfold tvBeta; positivity
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_le_beta : ρ ≤ (2 / 5 : ℝ) * tvBeta := min_le_right _ _
  have hρ_le_c : ρ ≤ c / (4 * (K : ℝ)) := min_le_left _ _
  obtain ⟨D_1, L_0, C_dyn, hD1_pos, _, hCdyn_pos, htv⟩ := tv_donsker_increments 1 le_rfl hρ_pos hρ_le_beta
  obtain ⟨C_L, hCL_pos, hlind⟩ := lindeberg_coord_interval_swap
  set K_sh : ℕ := ⌈Real.log (16 / ε) / Real.log 2⌉₊ + 2
  have h2Ksh_gt : 16 / ε < (2 : ℝ) ^ K_sh := by
    have h1 : Real.log (16 / ε) / Real.log 2 < (K_sh : ℝ) := by
      have hc := Nat.le_ceil (Real.log (16 / ε) / Real.log 2)
      have h2 : (⌈Real.log (16 / ε) / Real.log 2⌉₊ : ℝ) + 1 ≤ (K_sh : ℝ) := by
        exact_mod_cast (show ⌈Real.log (16 / ε) / Real.log 2⌉₊ + 1 ≤ K_sh by omega)
      linarith only [hc, h2]
    have h2 : Real.log (16 / ε) < (K_sh : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp h1
    have h3 := Real.exp_lt_exp.mpr h2
    rwa [Real.exp_log (by positivity), ← Real.log_pow, Real.exp_log (by positivity)] at h3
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
    have hMnn : 0 ≤ M_sh := by dsimp only [M_sh]; positivity
    linarith [show 0 ≤ 8 * M_sh / ε_c by positivity]
  have hL_pos : 0 < L := by linarith
  set d : ℕ := ⌊(c / (K : ℝ)) * L⌋₊
  have hcKL_ge : 2 * ((K : ℝ) + 2) ≤ (c / (K : ℝ)) * L := by
    have h1 : 2 * (K : ℝ) * ((K : ℝ) + 2) / c ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hL_ge
    have h2 := (div_le_iff₀ hc0).mp h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hK_pos]; nlinarith
  have hd_ge_half : (c / (2 * (K : ℝ))) * L ≤ (d : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
    have h1 : 2 ≤ (c / (K : ℝ)) * L := by linarith
    have hhalf : (c / (2 * (K : ℝ))) * L = ((c / (K : ℝ)) * L) / 2 := by ring
    linarith
  have hd_geK : K + 1 ≤ d := by
    have h1 : ((K + 1 : ℕ) : ℝ) ≤ (c / (K : ℝ)) * L - 1 := by push_cast; linarith
    have hlt := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
    have h2 : ((K + 1 : ℕ) : ℝ) < (d : ℝ) + 1 := by linarith
    have : K + 1 < d + 1 := by exact_mod_cast h2
    omega
  have hd1 : 1 ≤ d := by omega
  have hKd_le : K * d ≤ ⌊c * L⌋₊ := by
    have h1 : ((K * d : ℕ) : ℝ) ≤ c * L := by
      rw [Nat.cast_mul]
      have h2 := Nat.floor_le (show 0 ≤ (c / (K : ℝ)) * L by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hK_pos)
      have hrew : (K : ℝ) * ((c / (K : ℝ)) * L) = c * L := by field_simp [ne_of_gt hK_pos]
      dsimp only [d]; linarith
    exact Nat.le_floor h1
  have htail_le : ⌊c * L⌋₊ - K * d ≤ d := by
    have h1 : c * L - (K : ℝ) < ((K * d : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      have h2 := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
      have h3 := mul_lt_mul_of_pos_left h2 hK_pos
      have hrew : (K : ℝ) * ((c / (K : ℝ)) * L) = c * L := by field_simp [ne_of_gt hK_pos]
      linarith
    have hfl : (⌊c * L⌋₊ : ℝ) ≤ c * L := Nat.floor_le (by positivity)
    have hlt : (⌊c * L⌋₊ : ℝ) < ((K * d + K : ℕ) : ℝ) := by push_cast at h1 ⊢; linarith
    have hnat : ⌊c * L⌋₊ < K * d + K := by exact_mod_cast hlt
    omega
  refine ⟨hd1, hKd_le, htail_le, fun {E} hE => ?_⟩
  set L_end : ℝ := (ε_c / 2) * L
  have hLend_ge_L0 : L_0 ≤ L_end := by
    have h1 : 2 * L_0 / ε_c ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hL_ge
    have h2 := (div_le_iff₀ hεc_pos).mp h1
    dsimp only [L_end]; linarith
  have htv_err_lt : (K : ℝ) * C_dyn * L_end ^ (-(1 : ℝ)) < ε / 4 := by
    have hLend_pos : 0 < L_end := by dsimp only [L_end]; positivity
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hLend_pos]
    have h1 : 8 * (K : ℝ) * C_dyn / (ε * ε_c) + 4 ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hL_ge
    have h2 : 8 * (K : ℝ) * C_dyn / (ε * ε_c) < L := by linarith
    have h3 := (div_lt_iff₀ (mul_pos hε hεc_pos)).mp h2
    dsimp only [L_end]; nlinarith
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
        nlinarith
      have hlog1 := Real.log_le_log hX_pos h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog1
      dsimp only [M_sh, L]; linarith [hlog2]
    have hMsh_le : M_sh ≤ (ε_c / 4) * L := by
      have h1 : 8 * M_sh / ε_c + 4 ≤ L :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hL_ge
      have h2 := (div_le_iff₀ hεc_pos).mp (show 8 * M_sh / ε_c ≤ L by linarith)
      linarith
    have hsqrt_le : (K : ℝ) * D_1 * Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤ (ε_c / 4) * L := by
      have hlogXk_pos : 0 < Real.log (Xk : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Xk by omega))
      have hlog_le_2rt : Real.log L ≤ 2 * Real.sqrt L := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
        have h2 : Real.log L = 2 * Real.log (Real.sqrt L) := by
          calc Real.log L = Real.log (Real.sqrt L ^ 2) := by rw [Real.sq_sqrt (le_of_lt hL_pos)]
            _ = 2 * Real.log (Real.sqrt L) := by rw [Real.log_pow]; norm_num
        linarith
      have hprod_le : Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ)) ≤ 2 * L * Real.sqrt L := by
        have hloglog : Real.log (Real.log (Xk : ℝ)) ≤ Real.log L := Real.log_le_log hlogXk_pos hlogXk_le
        have h1 : Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ)) ≤ Real.log (Xk : ℝ) * (2 * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left (le_trans hloglog hlog_le_2rt) (le_of_lt hlogXk_pos)
        have h2 : Real.log (Xk : ℝ) * (2 * Real.sqrt L) ≤ L * (2 * Real.sqrt L) :=
          mul_le_mul_of_nonneg_right hlogXk_le (by positivity)
        linarith
      have hrt4 : 16 * (K : ℝ) * D_1 / ε_c ≤ Real.sqrt (Real.sqrt L) := by
        have h1 : (16 * (K : ℝ) * D_1 / ε_c) ^ 4 ≤ L := by
          have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hL_ge
          linarith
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
          have := (div_le_iff₀ hεc_pos).mp hrt4; linarith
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
        mul_le_mul_of_nonneg_right hKd_R (le_of_lt hlog43)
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
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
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
        exact_mod_cast Nat.div_mul_le_self X (2 ^ K_sh)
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

private theorem syr_and_ssrw_mesh_package_gb {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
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
  obtain ⟨X₁, _, hgrid⟩ := syr_grid_to_ssrw_grid_gb hc0 hc1 hK1 hε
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
    linarith [show 0 < 4 * C_t * (K : ℝ) / ε by positivity]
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
      linarith
    have hlt := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
    have hhalf : (c / (2 * (K : ℝ))) * L = ((c / (K : ℝ)) * L) / 2 := by ring
    have hge1 : 1 ≤ (c / (2 * (K : ℝ))) * L := by linarith [show 0 < 8 * M_bd / δ by positivity]
    dsimp only [d]; linarith
  have hd_ge_M : 8 * M_bd / δ ≤ (d : ℝ) := by
    have h1 : (2 * (K : ℝ) / c) * (8 * M_bd / δ + 2) ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hL_ge
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c / (2 * (K : ℝ)) by positivity)
    have hrew : (c / (2 * (K : ℝ))) * ((2 * (K : ℝ) / c) * (8 * M_bd / δ + 2)) = 8 * M_bd / δ + 2 := by
      field_simp [ne_of_gt hc0, ne_of_gt hK_pos]
    linarith
  have hNs_ge_target : N_target ≤ N_s := by
    have h1 : (2 * (K : ℝ) / c) * ((N_target : ℝ) + 2) ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hL_ge
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c / (2 * (K : ℝ)) by positivity)
    have hrew : (c / (2 * (K : ℝ))) * ((2 * (K : ℝ) / c) * ((N_target : ℝ) + 2)) = (N_target : ℝ) + 2 := by
      field_simp [ne_of_gt hc0, ne_of_gt hK_pos]
    have hd_ge_Nt : (N_target : ℝ) ≤ (d : ℝ) := by linarith
    have hd_nat : N_target ≤ d := by exact_mod_cast hd_ge_Nt
    dsimp only [N_s]; nlinarith
  have hNs_le_2cL : (N_s : ℝ) ≤ 2 * c * L := by
    have h1 : ((K * d : ℕ) : ℝ) ≤ c * L := by
      rw [Nat.cast_mul]
      have h2 := Nat.floor_le (show 0 ≤ (c / (K : ℝ)) * L by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hK_pos)
      have hrew : (K : ℝ) * ((c / (K : ℝ)) * L) = c * L := by field_simp [ne_of_gt hK_pos]
      dsimp only [d]; linarith
    have hcast : (N_s : ℝ) = 2 * ((K * d : ℕ) : ℝ) := by dsimp only [N_s]; push_cast; ring
    linarith
  have hsN_le_sX : s_N ≤ s_X := Real.sqrt_le_sqrt hNs_le_2cL
  have hscale_diff : M_bd * (s_X - s_N) ≤ (δ / 4) * s_N := by
    have h2cL_sub : 2 * c * L - (N_s : ℝ) ≤ 2 * (K : ℝ) := by
      have h2 := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
      have h3 := mul_lt_mul_of_pos_left h2 hK_pos
      have hrew : (K : ℝ) * ((c / (K : ℝ)) * L) = c * L := by field_simp [ne_of_gt hK_pos]
      have hcast : (N_s : ℝ) = 2 * ((K : ℝ) * (d : ℝ)) := by dsimp only [N_s]; push_cast; ring
      dsimp only [d] at *; linarith
    have hsN_pos : 0 < s_N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNs1)
    have hsX_pos : 0 < s_X := Real.sqrt_pos.mpr (by positivity)
    have hdiff_sq : (s_X - s_N) * (s_X + s_N) = 2 * c * L - (N_s : ℝ) := by
      calc (s_X - s_N) * (s_X + s_N) = s_X ^ 2 - s_N ^ 2 := by ring
        _ = 2 * c * L - (N_s : ℝ) := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hdiff_le : s_X - s_N ≤ 2 * (K : ℝ) / s_N := by
      rw [le_div_iff₀ hsN_pos]
      have h1 : (s_X - s_N) * s_N ≤ (s_X - s_N) * (s_X + s_N) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hsN_le_sX)
      linarith
    have hMd : 8 * M_bd ≤ δ * (d : ℝ) := by have := (div_le_iff₀ hδ).mp hd_ge_M; linarith
    have hNs_eq : s_N * s_N = 2 * (K : ℝ) * (d : ℝ) := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; dsimp only [N_s]; push_cast; ring
    have hgoal_mul : M_bd * (2 * (K : ℝ) / s_N) ≤ (δ / 4) * s_N := by
      rw [mul_div_assoc', div_le_iff₀ hsN_pos]
      have h1 : (δ / 4) * s_N * s_N = (δ / 4) * (2 * (K : ℝ) * (d : ℝ)) := by rw [mul_assoc, hNs_eq]
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left hdiff_le (by linarith)) hgoal_mul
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
        have := le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hL_ge; linarith
      have h2 := Real.sqrt_le_sqrt h1; rw [Real.sqrt_sq (by positivity)] at h2
      have h3 := (div_le_iff₀ (show 0 < (δ / 2) * Real.sqrt c by positivity)).mp h2
      dsimp only [η]; linarith
    have hexp_lt : 12 * (K : ℝ) * Real.exp (-(α_syr * (K : ℝ))) < ε / 2 := by
      have h1 := exp_neg_le_two_div_sq_gb (mul_pos hαsyr_pos hK_pos)
      have h2 : 12 * (K : ℝ) * (2 / (α_syr * (K : ℝ)) ^ 2) = 24 / (α_syr ^ 2 * (K : ℝ)) := by
        field_simp [ne_of_gt hαsyr_pos, ne_of_gt hK_pos]; ring
      have hK_gt : 48 / (α_syr ^ 2 * ε) < (K : ℝ) := by
        have hle : ⌈48 / (α_syr ^ 2 * ε)⌉₊ + 2 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
        have hc := Nat.le_ceil (48 / (α_syr ^ 2 * ε))
        have hR : (⌈48 / (α_syr ^ 2 * ε)⌉₊ : ℝ) + 2 ≤ (K : ℝ) := by exact_mod_cast hle
        linarith
      have h3 : 24 / (α_syr ^ 2 * (K : ℝ)) < ε / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hmul := (div_lt_iff₀ (show 0 < α_syr ^ 2 * ε by positivity)).mp hK_gt
        linarith only [hmul, show ε * (α_syr ^ 2 * (K : ℝ)) = (K : ℝ) * (α_syr ^ 2 * ε) by ring]
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * (K : ℝ) by positivity)
      linarith only [h4, h2, h3]
    have hpoly_lt : C_t * (K : ℝ) * L ^ (-(1 : ℝ)) < ε / 2 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_div_iff₀ hL_pos (by norm_num)]
      have h1 : 4 * C_t * (K : ℝ) / ε + 4 ≤ L := le_trans (le_max_right _ _) hL_ge
      have h3 := (div_lt_iff₀ hε).mp (show 4 * C_t * (K : ℝ) / ε < L by linarith only [h1])
      linarith only [h3, mul_comm ε L, mul_pos hCt_pos hK_pos]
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
    have hbd := ssrw_block_osc_bound_gb K (M := 2 * d) (by omega) (show 0 ≤ (δ / 4) * s_N by positivity)
    have hratio : ((δ / 4) * s_N) ^ 2 / (18 * ((2 * d : ℕ) : ℝ)) = α_ssrw * (K : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      dsimp only [N_s, α_ssrw]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hd_ne]
    rw [hratio] at hbd
    have h1 := exp_neg_le_two_div_sq_gb (mul_pos hαssrw_pos hK_pos)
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
      linarith only [hmul, show ε * (α_ssrw ^ 2 * (K : ℝ)) = (K : ℝ) * (α_ssrw ^ 2 * ε) by ring]
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 6)) (le_of_lt hK_pos)
    linarith only [hbd, h4, h2, h3]
  exact ⟨hd1, hKd_le, htail_le, hNs1, hNs_ge_target, hsN_le_sX, hscale_diff, hsyr_osc, hssrw_osc, hgrid_X⟩

private theorem syracuse_walk_bridge_two_sided_clt_gb {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z ε : ℝ} (hε : 0 < ε) (hεz : ε < z) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrWalkVal_gb X j N| ≤ z * Real.sqrt c) ∧
          |syrWalkVal_gb X ⌊c * Real.log (X : ℝ)⌋₊ N| ≤ ε * Real.sqrt c))
      Filter.atTop (nhds (ksBridgeEpsProb z ε)) := by
  have hz : 0 < z := lt_trans hε hεz
  rw [Metric.tendsto_atTop]; intro η hη
  set δ : ℝ := min (min (ε / 4) ((z - ε) / 8)) (η / 64)
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by linarith only [hεz])) (by positivity)
  have hδ_ε : δ ≤ ε / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_gap : δ ≤ (z - ε) / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_η : δ ≤ η / 64 := min_le_right _ _
  have hε_lo_pos : 0 < ε - 2 * δ := by linarith only [hε, hδ_ε]
  have hε_hi_lt_z : ε + 2 * δ < z + 2 * δ := by linarith only [hεz]
  have hε_lo_lt_zlo : ε - 2 * δ < z - 2 * δ := by linarith only [hεz, hδ_gap]
  have hε_lt_zlo : ε < z - 2 * δ := by linarith only [hεz, hδ_gap]
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (ssrw_two_sided_bridge_lt_tendsto hε_lo_pos hε_lo_lt_zlo)) (η / 8) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (ssrw_two_sided_bridge_lt_tendsto (show 0 < ε + 2 * δ by positivity) hε_hi_lt_z)) (η / 8) (by positivity)
  obtain ⟨K, X₀, hK1, hX₀2, hpkg⟩ :=
    syr_and_ssrw_mesh_package_gb hc0 hc1 hδ_pos (show 0 < η / 8 by positivity) (show 1 ≤ z + ε + 4 by linarith) (max N₁ N₂)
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
  have hmul_sX : ∀ u : ℝ, u * Real.sqrt c * Real.sqrt (2 * L) = u * s_X := fun u => by
    dsimp only [s_X]; rw [mul_assoc, ← Real.sqrt_mul (le_of_lt hc0)]; congr 2; ring
  have hev_eq : probOddIcc X (fun N =>
        (∀ j ≤ m, |syrWalkVal_gb X j N| ≤ z * Real.sqrt c) ∧ |syrWalkVal_gb X m N| ≤ ε * Real.sqrt c) =
      probOddIcc X (fun N =>
        (∀ j ≤ m, |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ z * s_X) ∧
          |2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ)| ≤ ε * s_X) := by
    apply probOddIcc_congr; intro N _
    refine and_congr (forall₂_congr fun j _ => ?_) ?_
    · unfold syrWalkVal_gb; rw [abs_div, abs_of_pos hrt2L, div_le_iff₀ hrt2L, hmul_sX]
    · unfold syrWalkVal_gb; rw [abs_div, abs_of_pos hrt2L, div_le_iff₀ hrt2L, hmul_sX]
  rw [Real.dist_eq, hev_eq]
  -- Helper: `xs.sum = (xs.take K).sum` for length-`K` lists!
  have hsum_syr_K : ∀ N : ℕ,
      ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).sum =
        2 * ((K * d : ℕ) : ℝ) - ((syracuseVals (K * d) N).sum : ℝ) := by
    intro N
    have hlen_inc : ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).length = K := by
      rw [List.length_map]
      have h : ∀ (k M : ℕ), (syracuseIncrements (List.replicate k d) M).length = k := by
        intro k; induction k with
        | zero => intro _; simp [syracuseIncrements]
        | succ k ih => intro M; simp [List.replicate_succ, syracuseIncrements, ih]
      exact h K N
    rw [← List.take_of_length_le (le_of_eq hlen_inc)]
    exact syracuseIncrements_replicate_take_sum_gb K d K N le_rfl
  have hsum_ssrw_K : ∀ w : Fin N_s → Bool, (ssrwBlocks K (2 * d) w).sum = (ssrwPos N_s w : ℝ) := by
    intro w
    rw [← List.take_of_length_le (le_of_eq (ssrwBlocks_length K (2 * d) w)), ssrwBlocks_take_sum w le_rfl]
  -- UPPER BOUND!
  have hup : probOddIcc X (fun N =>
        (∀ j ≤ m, |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ z * s_X) ∧
          |2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ)| ≤ ε * s_X) <
      ksBridgeEpsProb z ε + η := by
    have h1 : probOddIcc X (fun N =>
          (∀ j ≤ m, |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ z * s_X) ∧
            |2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ)| ≤ ε * s_X) ≤
        probOddIcc X (fun N =>
          (∀ r ∈ Finset.Icc 1 K,
            -(z * s_X) ≤ (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum ∧
              (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum ≤ z * s_X) ∧
            -((ε + δ) * s_X) ≤ ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).sum ∧
              ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).sum ≤ (ε + δ) * s_X) +
        probOddIcc X (fun N => ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
          (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_gb X _ _)
      intro N _ ⟨hall, hend⟩
      by_cases hosc : ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
          (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|
      · exact Or.inr hosc
      · left; push Not at hosc
        refine ⟨fun r hr => ?_, ?_⟩
        · have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
          rw [syracuseIncrements_replicate_take_sum_gb K d r N hrK]
          exact abs_le.mp (hall (r * d) (le_trans (Nat.mul_le_mul_right d hrK) hKd_le))
        · rw [hsum_syr_K N]
          have hdist : Int.natAbs ((m : ℤ) - ((K * d : ℕ) : ℤ)) ≤ d := by omega
          have hosc_m := abs_lt.mp (hosc m (K * d) le_rfl hKd_le hdist)
          have hend' := abs_le.mp hend
          have hadd : ε * s_X + (δ / 2) * s_X ≤ (ε + δ) * s_X := by
            rw [add_mul]; linarith only [mul_pos hδ_pos hsX_pos]
          exact ⟨by linarith only [hend'.1, hosc_m.2, hadd], by linarith only [hend'.2, hosc_m.1, hadd]⟩
    have h2 := (abs_lt.mp (hgrid (isCoordInterval_two_sided_bridge_gb K (z * s_X) ((ε + δ) * s_X)))).2
    have h3 : ssrwGridProb K d (fun xs =>
          (∀ r ∈ Finset.Icc 1 K, -(z * s_X) ≤ (xs.take r).sum ∧ (xs.take r).sum ≤ z * s_X) ∧
            -((ε + δ) * s_X) ≤ xs.sum ∧ xs.sum ≤ (ε + δ) * s_X) ≤
        ssrwProb N_s (fun w =>
          (∀ k ≤ N_s, |(ssrwPos k w : ℝ)| < (z + 2 * δ) * s_N) ∧
            |(ssrwPos N_s w : ℝ)| ≤ (ε + 2 * δ) * s_N) +
        ssrwProb N_s (fun w => ∃ r < K, ∃ t ≤ 2 * d,
          (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) := by
      refine le_trans (ssrwProb_mono N_s ?_) (ssrwProb_union_le N_s _ _)
      intro w ⟨hw, hwend⟩
      by_cases hosc : ∃ r < K, ∃ t ≤ 2 * d,
          (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|
      · exact Or.inr hosc
      · left; push Not at hosc
        have hz_sX : z * s_X ≤ (z + δ / 4) * s_N := by
          have : z * (s_X - s_N) ≤ (z + ε + 4) * (s_X - s_N) :=
            mul_le_mul_of_nonneg_right (by linarith only [hε]) (sub_nonneg.mpr hsN_le_sX)
          linarith only [this, hscale]
        have hε_sX : (ε + δ) * s_X ≤ (ε + 2 * δ) * s_N := by
          have h1a : ε + δ ≤ z + ε + 4 := by linarith only [hz, hε, hδ_gap]
          have : (ε + δ) * (s_X - s_N) ≤ (z + ε + 4) * (s_X - s_N) :=
            mul_le_mul_of_nonneg_right h1a (sub_nonneg.mpr hsN_le_sX)
          nlinarith only [this, hscale, hδ_pos, hsN_pos]
        refine ⟨fun k hk => ?_, ?_⟩
        · by_cases hk0 : k < 2 * d
          · have h0 := hosc 0 (by omega) k (le_of_lt hk0)
            simp only [zero_mul, zero_add, ssrwPos_zero, Int.cast_zero, sub_zero] at h0
            nlinarith only [h0, hz, hδ_pos, hsN_pos]
          · by_cases hkN : k = N_s
            · subst hkN
              have hKw := hw K (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩)
              rw [ssrwBlocks_take_sum w le_rfl] at hKw
              exact abs_lt.mpr ⟨by nlinarith only [hz_sX, hKw.1, hδ_pos, hsN_pos],
                by nlinarith only [hz_sX, hKw.2, hδ_pos, hsN_pos]⟩
            · set r : ℕ := k / (2 * d)
              have hr1 : 1 ≤ r := Nat.div_pos (not_lt.mp hk0) (by omega)
              have hrK : r < K := Nat.div_lt_of_lt_mul (by dsimp only [N_s] at hk hkN; rw [mul_comm]; omega)
              set t : ℕ := k % (2 * d)
              have ht_le : t ≤ 2 * d := le_of_lt (Nat.mod_lt k (by omega))
              have hkt : r * (2 * d) + t = k := by
                have := Nat.div_add_mod k (2 * d); dsimp only [r, t]; linarith
              have hosc_r := hosc r hrK t ht_le
              rw [hkt] at hosc_r
              have hrw := hw r (Finset.mem_Icc.mpr ⟨hr1, le_of_lt hrK⟩)
              rw [ssrwBlocks_take_sum w (le_of_lt hrK)] at hrw
              have hdiff := abs_lt.mp hosc_r
              exact abs_lt.mpr ⟨by nlinarith only [hz_sX, hrw.1, hdiff.1, hδ_pos, hsN_pos],
                by nlinarith only [hz_sX, hrw.2, hdiff.2, hδ_pos, hsN_pos]⟩
        · rw [hsum_ssrw_K w] at hwend
          exact abs_le.mpr ⟨by linarith only [hwend.1, hε_sX], by linarith only [hwend.2, hε_sX]⟩
    have h4 := (abs_lt.mp (by have hd := hN₂ N_s (le_trans (le_max_right _ _) hNs_ge); rwa [Real.dist_eq] at hd)).2
    have hlip_z := (ksBridgeEpsProb_bounds_and_lipschitz.2.1 hε hεz (show z ≤ z + 2 * δ by linarith only [hδ_pos])).2
    have hlip_ε := (ksBridgeEpsProb_bounds_and_lipschitz.2.2 hε (show ε ≤ ε + 2 * δ by linarith only [hδ_pos]) hε_hi_lt_z).2
    linarith only [h1, h2, h3, h4, hsyr_osc, hssrw_osc, hlip_z, hlip_ε, hδ_η, hη]
  -- LOWER BOUND!
  have hlo : ksBridgeEpsProb z ε - η <
      probOddIcc X (fun N =>
        (∀ j ≤ m, |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ z * s_X) ∧
          |2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ)| ≤ ε * s_X) := by
    have h1 : ssrwProb N_s (fun w =>
          (∀ k ≤ N_s, |(ssrwPos k w : ℝ)| < (z - 2 * δ) * s_N) ∧
            |(ssrwPos N_s w : ℝ)| ≤ (ε - 2 * δ) * s_N) ≤
        ssrwGridProb K d (fun xs =>
          (∀ r ∈ Finset.Icc 1 K, -((z - δ) * s_X) ≤ (xs.take r).sum ∧ (xs.take r).sum ≤ (z - δ) * s_X) ∧
            -((ε - δ) * s_X) ≤ xs.sum ∧ xs.sum ≤ (ε - δ) * s_X) := by
      apply ssrwProb_mono; intro w ⟨hall, hend⟩
      have hle_z : (z - 2 * δ) * s_N ≤ (z - δ) * s_X := by
        have h1a : (z - 2 * δ) * s_N ≤ (z - 2 * δ) * s_X := mul_le_mul_of_nonneg_left hsN_le_sX (by linarith only [hε, hε_lt_zlo])
        have h1b : (z - 2 * δ) * s_X ≤ (z - δ) * s_X := mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (le_of_lt hsX_pos)
        linarith only [h1a, h1b]
      have hle_ε : (ε - 2 * δ) * s_N ≤ (ε - δ) * s_X := by
        have h1a : (ε - 2 * δ) * s_N ≤ (ε - 2 * δ) * s_X := mul_le_mul_of_nonneg_left hsN_le_sX (le_of_lt hε_lo_pos)
        have h1b : (ε - 2 * δ) * s_X ≤ (ε - δ) * s_X := mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (le_of_lt hsX_pos)
        linarith only [h1a, h1b]
      refine ⟨fun r hr => ?_, ?_⟩
      · have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
        rw [ssrwBlocks_take_sum w hrK]
        have hlt := abs_lt.mp (hall (r * (2 * d)) (Nat.mul_le_mul_right (2 * d) hrK))
        exact ⟨by linarith only [hlt.1, hle_z], by linarith only [hlt.2, hle_z]⟩
      · rw [hsum_ssrw_K w]
        have habs := abs_le.mp hend
        exact ⟨by linarith only [habs.1, hle_ε], by linarith only [habs.2, hle_ε]⟩
    have h2 := (abs_lt.mp (hgrid (isCoordInterval_two_sided_bridge_gb K ((z - δ) * s_X) ((ε - δ) * s_X)))).1
    have h3 : probOddIcc X (fun N =>
          (∀ r ∈ Finset.Icc 1 K,
            -((z - δ) * s_X) ≤ (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum ∧
              (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum ≤ (z - δ) * s_X) ∧
            -((ε - δ) * s_X) ≤ ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).sum ∧
              ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).sum ≤ (ε - δ) * s_X) ≤
        probOddIcc X (fun N =>
          (∀ j ≤ m, |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ z * s_X) ∧
            |2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ)| ≤ ε * s_X) +
        probOddIcc X (fun N => ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
          (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_gb X _ _)
      intro N _ ⟨hN, hNend⟩
      by_cases hosc : ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
          (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|
      · exact Or.inr hosc
      · left; push Not at hosc
        have hδ_mul : (δ / 2) * s_X ≤ z * s_X := mul_le_mul_of_nonneg_right (by linarith only [hz, hδ_gap, hδ_ε, hε]) (le_of_lt hsX_pos)
        have hsub_z : (z - δ) * s_X + (δ / 2) * s_X ≤ z * s_X := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (le_of_lt hsX_pos)
        have hsub_ε : (ε - δ) * s_X + (δ / 2) * s_X ≤ ε * s_X := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (le_of_lt hsX_pos)
        refine ⟨fun j hjm => ?_, ?_⟩
        · by_cases hj0 : j < d
          · have h0 := hosc j 0 hjm (Nat.zero_le m) (by omega)
            simp only [Nat.cast_zero, mul_zero, syracuseVals, List.sum_nil, sub_zero] at h0
            linarith only [h0, hδ_mul]
          · by_cases hjK : j ≤ K * d
            · set r : ℕ := j / d
              have hr1 : 1 ≤ r := Nat.div_pos (not_lt.mp hj0) (by omega)
              have hrK : r ≤ K := Nat.div_le_of_le_mul (by rwa [mul_comm])
              have hgrid_r := hN r (Finset.mem_Icc.mpr ⟨hr1, hrK⟩)
              rw [syracuseIncrements_replicate_take_sum_gb K d r N hrK] at hgrid_r
              have hdist : Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) ≤ d := by
                have h1 : r * d ≤ j := by dsimp only [r]; rw [mul_comm]; exact Nat.mul_div_le j d
                have h2 : j < (r + 1) * d := by dsimp only [r]; rw [mul_comm]; exact Nat.lt_mul_div_succ j (by omega)
                have h3 : (r + 1) * d = r * d + d := by ring
                omega
              have hosc_r := abs_lt.mp (hosc j (r * d) hjm (le_trans (Nat.mul_le_mul_right d hrK) hKd_le) hdist)
              exact abs_le.mpr ⟨by linarith only [hgrid_r.1, hosc_r.1, hsub_z],
                by linarith only [hgrid_r.2, hosc_r.2, hsub_z]⟩
            · have hgrid_K := hN K (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩)
              rw [syracuseIncrements_replicate_take_sum_gb K d K N le_rfl] at hgrid_K
              have hosc_K := abs_lt.mp (hosc j (K * d) hjm hKd_le (by omega))
              exact abs_le.mpr ⟨by linarith only [hgrid_K.1, hosc_K.1, hsub_z],
                by linarith only [hgrid_K.2, hosc_K.2, hsub_z]⟩
        · rw [hsum_syr_K N] at hNend
          have hosc_m := abs_lt.mp (hosc m (K * d) le_rfl hKd_le (by omega))
          exact abs_le.mpr ⟨by linarith only [hNend.1, hosc_m.1, hsub_ε],
            by linarith only [hNend.2, hosc_m.2, hsub_ε]⟩
    have h4 := (abs_lt.mp (by have hd := hN₁ N_s (le_trans (le_max_left _ _) hNs_ge); rwa [Real.dist_eq] at hd)).1
    have hlip_z := (ksBridgeEpsProb_bounds_and_lipschitz.2.1 hε hε_lt_zlo (show z - 2 * δ ≤ z by linarith only [hδ_pos])).2
    have hlip_ε := (ksBridgeEpsProb_bounds_and_lipschitz.2.2 hε_lo_pos (show ε - 2 * δ ≤ ε by linarith only [hδ_pos]) hε_lt_zlo).2
    linarith only [h1, h2, h3, h4, hsyr_osc, hlip_z, hlip_ε, hδ_η, hη]
  exact abs_lt.mpr ⟨by linarith only [hlo], by linarith only [hup]⟩

private theorem probOddIcc_log_walk_sup_diff_gb {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
        η < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_gb X j N|) < ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨K_log, hKlog_pos, hlog_apx⟩ := probOddIcc_log_orbit_approx 1 le_rfl hc0 hc1
  set L_thr : ℝ := max (max 4 (2 * K_log / ε + 2)) ((1 / (η * Real.sqrt 2 * Real.log 2)) ^ 2 + 2)
  set X₀ : ℕ := ⌈Real.exp L_thr⌉₊ + 2
  refine ⟨X₀, by omega, fun {X} hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hL_ge : L_thr ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp only [X₀] at hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_pos : 0 < Real.log (X : ℝ) := by
    have : (4 : ℝ) ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge)
    linarith
  have hden_pos : 0 < Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ)) := by positivity
  have hsub : probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
        η < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_gb X j N|) ≤
      probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
        (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) <
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
    apply probOddIcc_mono; intro N hN ⟨j, hjm, hgt⟩
    have hodd : Odd N := (Finset.mem_filter.mp hN).2
    have hfl : ⌊((j : ℝ) / Real.log (X : ℝ)) * Real.log (X : ℝ)⌋₊ = j := by
      rw [div_mul_cancel₀ _ (ne_of_gt hL_pos), Nat.floor_natCast]
    have hdiff_eq : syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_gb X j N =
        (Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) /
          (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) := by
      unfold syrLogProcess syrWalkVal_gb
      rw [hfl, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hlog43_eq : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      rw [hlog43_eq]; field_simp [ne_of_gt hlog2, ne_of_gt (Real.sqrt_pos.mpr hL_pos), ne_of_gt (Real.sqrt_pos.mpr two_pos)]; ring
    have hnum_nn : 0 ≤ Real.log (syracuseIter j N : ℝ) -
        (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) := by
      linarith [log_syracuseIter_ge_linear (k := j) hodd]
    rw [hdiff_eq, abs_of_nonneg (div_nonneg hnum_nn (le_of_lt hden_pos))] at hgt
    have h1_lt_den : 1 < η * (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) := by
      have h1 : (1 / (η * Real.sqrt 2 * Real.log 2)) ^ 2 < Real.log (X : ℝ) := by
        have := le_trans (le_max_right _ _) hL_ge; linarith only [this]
      have h2 := Real.sqrt_lt_sqrt (by positivity) h1
      rw [Real.sqrt_sq (by positivity)] at h2
      have h3 := (div_lt_iff₀ (show 0 < η * Real.sqrt 2 * Real.log 2 by positivity)).mp h2
      linarith only [h3, show Real.sqrt (Real.log (X : ℝ)) * (η * Real.sqrt 2 * Real.log 2) =
        η * (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) by ring]
    have hgt1 : 1 < Real.log (syracuseIter j N : ℝ) -
        (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) := by
      have h2 := (lt_div_iff₀ hden_pos).mp hgt; linarith only [h1_lt_den, h2]
    have hX1_R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hεc_pos : 0 < 1 - c * Real.log (4 / 3 : ℝ) := by
      have := (lt_div_iff₀ hlog43).mp hc1; linarith only [this]
    have hrp : (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hX1_R (by linarith only [hεc_pos])
    exact ⟨j, hjm, lt_of_le_of_lt hrp hgt1⟩
  have hbd := hlog_apx hX2 le_rfl
  have hinv : (Real.log (X : ℝ)) ^ (-(1 : ℝ)) = 1 / Real.log (X : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have hbd' : probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
      (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) <
        Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
      K_log / Real.log (X : ℝ) := by simpa only [Nat.cast_one, hinv, mul_one_div] using hbd
  have hlt : K_log / Real.log (X : ℝ) < ε := by
    rw [div_lt_iff₀ hL_pos]
    have h1 : 2 * K_log / ε + 2 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge)
    have h2 := (div_lt_iff₀ hε).mp (show 2 * K_log / ε < Real.log (X : ℝ) by linarith only [h1])
    linarith only [h2, mul_comm ε (Real.log (X : ℝ)), hKlog_pos]
  linarith only [hsub, hbd', hlt]

private theorem syracuse_log_bridge_two_sided_clt_gb {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z ε : ℝ} (hε : 0 < ε) (hεz : ε < z) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N| ≤ z * Real.sqrt c) ∧
          |syrLogProcess X c N| ≤ ε * Real.sqrt c))
      Filter.atTop (nhds (ksBridgeEpsProb z ε)) := by
  have hrc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  rw [Metric.tendsto_atTop]; intro η hη
  set δ : ℝ := min (min (ε / 2) ((z - ε) / 4)) (η / 32)
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by linarith only [hεz])) (by positivity)
  have hδ_ε : δ ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_gap : δ ≤ (z - ε) / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_η : δ ≤ η / 32 := min_le_right _ _
  have hε_lo_pos : 0 < ε - δ := by linarith only [hε, hδ_ε]
  have hε_lt_zlo : ε < z - δ := by linarith only [hεz, hδ_gap]
  obtain ⟨X₁, hX₁_ge2, hlog⟩ := probOddIcc_log_walk_sup_diff_gb hc0 hc1 (mul_pos hδ_pos hrc) (show 0 < η / 4 by positivity)
  obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (syracuse_walk_bridge_two_sided_clt_gb hc0 hc1 hε_lo_pos (by linarith only [hεz, hδ_gap] : ε - δ < z - δ))) (η / 4) (by positivity)
  obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp (syracuse_walk_bridge_two_sided_clt_gb hc0 hc1 (show 0 < ε + δ by positivity) (by linarith only [hεz] : ε + δ < z + δ))) (η / 4) (by positivity)
  refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set m : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
  have hc_eq_m : ∀ N : ℕ, syrLogProcess X c N = syrLogProcess X ((m : ℝ) / Real.log (X : ℝ)) N := by
    intro N; unfold syrLogProcess
    have hfl : ⌊((m : ℝ) / Real.log (X : ℝ)) * Real.log (X : ℝ)⌋₊ = m := by
      rw [div_mul_cancel₀ _ (ne_of_gt hL_pos), Nat.floor_natCast]
    rw [hfl]
  have hdiff := hlog hX1
  have hup : probOddIcc X (fun N =>
        (∀ j ≤ m, |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N| ≤ z * Real.sqrt c) ∧
          |syrLogProcess X c N| ≤ ε * Real.sqrt c) ≤
      probOddIcc X (fun N =>
        (∀ j ≤ m, |syrWalkVal_gb X j N| ≤ (z + δ) * Real.sqrt c) ∧
          |syrWalkVal_gb X m N| ≤ (ε + δ) * Real.sqrt c) +
      probOddIcc X (fun N => ∃ j ≤ m, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_gb X j N|) := by
    refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_gb X _ _)
    intro N _ ⟨hall, hend⟩
    by_cases hb : ∃ j ≤ m, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_gb X j N|
    · exact Or.inr hb
    · left; push Not at hb
      refine ⟨fun j hjm => ?_, ?_⟩
      · have h1 := abs_le.mp (hb j hjm); have h2 := abs_le.mp (hall j hjm)
        rw [add_mul]; exact abs_le.mpr ⟨by linarith only [h1.2, h2.1], by linarith only [h1.1, h2.2]⟩
      · rw [hc_eq_m N] at hend
        have h1 := abs_le.mp (hb m le_rfl); have h2 := abs_le.mp hend
        rw [add_mul]; exact abs_le.mpr ⟨by linarith only [h1.2, h2.1], by linarith only [h1.1, h2.2]⟩
  have hlo : probOddIcc X (fun N =>
        (∀ j ≤ m, |syrWalkVal_gb X j N| ≤ (z - δ) * Real.sqrt c) ∧
          |syrWalkVal_gb X m N| ≤ (ε - δ) * Real.sqrt c) ≤
      probOddIcc X (fun N =>
        (∀ j ≤ m, |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N| ≤ z * Real.sqrt c) ∧
          |syrLogProcess X c N| ≤ ε * Real.sqrt c) +
      probOddIcc X (fun N => ∃ j ≤ m, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_gb X j N|) := by
    refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_gb X _ _)
    intro N _ ⟨hall, hend⟩
    by_cases hb : ∃ j ≤ m, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal_gb X j N|
    · exact Or.inr hb
    · left; push Not at hb
      refine ⟨fun j hjm => ?_, ?_⟩
      · have h1 := abs_le.mp (hb j hjm); have h2 := abs_le.mp (hall j hjm)
        rw [sub_mul] at h2; exact abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
      · rw [hc_eq_m N]
        have h1 := abs_le.mp (hb m le_rfl); have h2 := abs_le.mp hend
        rw [sub_mul] at h2; exact abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
  have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
  have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
  have hlip_z_hi := (ksBridgeEpsProb_bounds_and_lipschitz.2.1 hε hεz (show z ≤ z + δ by linarith only [hδ_pos])).2
  have hlip_ε_hi := (ksBridgeEpsProb_bounds_and_lipschitz.2.2 hε (show ε ≤ ε + δ by linarith only [hδ_pos]) (show ε + δ < z + δ by linarith only [hεz])).2
  have hlip_z_lo := (ksBridgeEpsProb_bounds_and_lipschitz.2.1 hε hε_lt_zlo (show z - δ ≤ z by linarith only [hδ_pos])).2
  have hlip_ε_lo := (ksBridgeEpsProb_bounds_and_lipschitz.2.2 hε_lo_pos (show ε - δ ≤ ε by linarith only [hδ_pos]) hε_lt_zlo).2
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hlo, hdiff, hb2, hlip_z_lo, hlip_ε_lo, hδ_η, hη],
    by linarith only [hup, hdiff, hb3, hlip_z_hi, hlip_ε_hi, hδ_η, hη]⟩

/-- **Theorem 4.7 (`syracuse_bridge_two_sided_eps_limit`) — Unconditional Finite-`ε` Syracuse Two-Sided Bridge Law**:
For every `0 < c < 1 / log(4/3)` and `0 < ε < z`:
`lim_{X → ∞} probOddIcc X ((∀ j ≤ ⌊c log X⌋, |syrLogProcess X (j / log X) N| ≤ z √c) | |syrLogProcess X c N| ≤ ε √c) = ksBridgeEpsCDF z ε`. -/
theorem syracuse_bridge_two_sided_eps_limit {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z ε : ℝ} (hε : 0 < ε) (hεz : ε < z) :
    Filter.Tendsto
      (fun X : ℕ =>
        probOddIcc X (fun N =>
          (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N| ≤ z * Real.sqrt c) ∧
            |syrLogProcess X c N| ≤ ε * Real.sqrt c) /
        probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c))
      Filter.atTop (nhds (ksBridgeEpsCDF z ε)) := by
  have hnum := syracuse_log_bridge_two_sided_clt_gb hc0 hc1 hε hεz
  have hden := syracuse_endpoint_interval_clt_gb hc0 hc1 hε
  have hden_pos : 0 < gaussianCDF ε - gaussianCDF (-ε) :=
    sub_pos.mpr (gaussianCDF_strictMono (by linarith only [hε]))
  exact hnum.div hden (ne_of_gt hden_pos)

/-- **Theorem 4.8 (`syracuse_bridge_kolmogorov_smirnov_law`) — Unconditional Syracuse Kolmogorov–Smirnov Brownian Bridge Law**:
For every `0 < c < 1 / log(4/3)` and every `z > 0`:
`lim_{ε → 0⁺} lim_{X → ∞} probOddIcc X (max_{j ≤ ⌊c log X⌋} |syrLogProcess X (j / log X) N| ≤ z √c | |syrLogProcess X c N| ≤ ε √c) = ksBridgeCDF z = 1 - 2 ∑_{k ≥ 1} (-1)^{k-1} exp(-2 k^2 z^2)`. -/
theorem syracuse_bridge_kolmogorov_smirnov_law {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 < z) :
    ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        |probOddIcc X (fun N =>
            (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N| ≤ z * Real.sqrt c) ∧
              |syrLogProcess X c N| ≤ ε * Real.sqrt c) /
          probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c) -
          ksBridgeCDF z| < δ := by
  intro δ hδ
  rcases Metric.tendsto_nhdsWithin_nhds.mp (tendsto_bridge_ks_ratio hz) (δ / 2) (by positivity) with ⟨ε₁, hε₁, hks_bd⟩
  refine ⟨min ε₁ z, lt_min hε₁ hz, fun ε hε_pos hε_lt => ?_⟩
  have hε_lt_ε₁ : ε < ε₁ := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_lt_z : ε < z := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hdist_ε : |ksBridgeEpsCDF z ε - ksBridgeCDF z| < δ / 2 := by
    have h1 := hks_bd hε_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_ε₁)
    rwa [Real.dist_eq] at h1
  obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (syracuse_bridge_two_sided_eps_limit hc0 hc1 hε_pos hε_lt_z)) (δ / 2) (by positivity)
  refine ⟨X₀, fun X hX => ?_⟩
  have hdist_X := hX₀ X hX; rw [Real.dist_eq] at hdist_X
  have htri := abs_add_le
    (probOddIcc X (fun N =>
        (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N| ≤ z * Real.sqrt c) ∧
          |syrLogProcess X c N| ≤ ε * Real.sqrt c) /
      probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c) - ksBridgeEpsCDF z ε)
    (ksBridgeEpsCDF z ε - ksBridgeCDF z)
  have hrew : (probOddIcc X (fun N =>
        (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N| ≤ z * Real.sqrt c) ∧
          |syrLogProcess X c N| ≤ ε * Real.sqrt c) /
      probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c) - ksBridgeEpsCDF z ε) +
      (ksBridgeEpsCDF z ε - ksBridgeCDF z) =
      probOddIcc X (fun N =>
        (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N| ≤ z * Real.sqrt c) ∧
          |syrLogProcess X c N| ≤ ε * Real.sqrt c) /
      probOddIcc X (fun N => |syrLogProcess X c N| ≤ ε * Real.sqrt c) - ksBridgeCDF z := by ring
  rw [hrew] at htri
  linarith only [htri, hdist_X, hdist_ε]

end KolmogorovSmirnovBridgeLaws

end

end
