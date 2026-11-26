module

public import Collatz.CycleAmplitudeComplexity
public import Collatz.DeepCycleBound
public import Collatz.Log23CF
public import Collatz.RhinLog23

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Multiplicative-Strip Cycle Complexity Bounds & Rhin-13.3 Elimination (`C ≤ 2.105` and `C ≤ 2.135`)

This file formalizes the 1D multiplicative-strip superharmonic complexity method for arbitrary-wave-count
nontrivial odd Syracuse cycles and applies it at two sharp Diophantine phase plateaus below the
`2187 / 1024 ≈ 2.135742` cliff:

1. **Generic Closed-Form Multiplicative-Strip Engine (`validStripWords_card_le`,
   `syracuse_cycle_period_le_validStripWords`)**:
   - Any primitive nontrivial odd Syracuse cycle with `n_max ≤ C * n_min` (`C ≤ 7 / 3`,
     `n_min ≥ 917,505`) and `C * (1 + 1 / 100000) < C'` rescaled by `(1 + 1 / (3 * n_min))^r`
     maps every length-`r` valuation word into an exact pure multiplicative strip word in `[1, C')`
     under `x ↦ (3 / 2) x` (`a = 1`) and `x ↦ (3 / 4) x` (`a = 2`).
   - Splitting each valid word at its minimum-attaining index `t* ∈ {0, ..., r}` and reversing the
     prefix via the exact multiplicative inversion `u ↦ C' / u` (which maps backward steps identically
     onto forward steps starting from `(3 / 4) * C'`) bounds the length-`r` factor count by
     `(r + 1) * (v(0) * v(i₁) / ρ) * ρ ^ r` for any rational cell partition `p : Fin (M + 1) → ℚ`
     with superharmonic weight vector `v : Fin M → ℝ`.

2. **Plateau I — 17-Cell Certificate for `C = 421 / 200 = 2.105` (Beats Level-2 `2.10`)**:
   - Exact 17-cell partition of `[1, 40 / 19)` with closed-form `v(i) = (53 / 50)^(14 - d(i))`
     (16/17 exact equalities + ONE check `2 ≤ (53 / 50)^12`).
   - Unconditional **`syracuse_cycle_strip_2105_period_le`**:
     `200 * syrCycleMax n₀ k ≤ 421 * syrCycleMin n₀ k → (k : ℝ) ≤ 70 * (syrCycleMin n₀ k : ℝ) ^ (Real.log (107 / 100) / Real.log 3)`
     (verbatim drop-in matching Level-3's exponent and constant!).

3. **Plateau II — 32-Cell Certificate for `C = 427 / 200 = 2.135 < 2187 / 1024`**:
   - Exact 32-cell partition of `[1, 126 / 59)` with closed-form `v(i) = 2^(a i) * ρ^(b i) / ρ^18`
     at `ρ = 1343 / 1250 = 1.0744` (31/32 exact equalities + ONE check `8 ≤ (1343 / 1250)^29`).
   - Unconditional **`syracuse_cycle_strip_2135_exact`** and **`syracuse_cycle_strip_2135_period_le`**:
     `200 * syrCycleMax n₀ k ≤ 427 * syrCycleMin n₀ k → (k : ℝ) ≤ 1400 * (syrCycleMin n₀ k : ℝ) ^ (Real.log (43 / 40) / Real.log 3)`.

4. **Certified 145-Digit `Real.log 2, Real.log 3` Brackets, Giant-Step CF `#143`, and Rhin-13.3 Elimination**:
   - Certified 145-digit brackets via the fast Machin-like split `2 = (4/3)^2 * (9/8)`,
     `3 = (4/3)^3 * (9/8)^2` (`a = 7`, `a = 17`, 2-block summation).
   - Conditional elimination theorems **`no_nontrivial_cycle_amplitude_le_2105_of_rhin133`**
     (using only existing 50-digit `Log23CF`), **`no_nontrivial_cycle_amplitude_le_21_10_of_rhin133`**,
     and **`no_nontrivial_cycle_amplitude_le_2135_of_rhin133`** (via `cf_step_to_16266` → CF `#23` →
     `cf_step_to_3e24` → CF `#143` past `9.47 × 10^68`), so `RhinLog23` immediately discharges BOTH
     `2.105` and `2.135` to unconditional `False`.
-/

@[expose] public section

/-!
## 1. Generic 1D Multiplicative-Strip Superharmonic Engine
-/

/-- Pure multiplicative Syracuse step factor `3 / 2^a`. -/
noncomputable def multFactor (a : ℕ) : ℝ := (3 : ℝ) / ((2 : ℝ) ^ a)

/-- Pure multiplicative walk along a valuation word `w : List ℕ` starting from `x : ℝ`. -/
noncomputable def multWalk : List ℕ → ℝ → ℝ
  | [], x => x
  | a :: w, x => multWalk w (multFactor a * x)

/-- All length-`m` words over `{1, 2}`. -/
def all12Words : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => (all12Words m).image (fun w => 1 :: w) ∪ (all12Words m).image (fun w => 2 :: w)

section StripWordsDefs
open scoped Classical

/-- Length-`m` words over `{1, 2}` whose multiplicative orbit from `x` stays in `[1, C')`. -/
noncomputable def fwdStripWords (C' x : ℝ) (m : ℕ) : Finset (List ℕ) :=
  (all12Words m).filter (fun w =>
    ∀ t ≤ m, 1 ≤ multWalk (w.take t) x ∧ multWalk (w.take t) x < C')

/-- Length-`r` words over `{1, 2}` realized by SOME starting point `z₀ ∈ [1, C')` staying in `[1, C')`. -/
noncomputable def validStripWords (C' : ℝ) (r : ℕ) : Finset (List ℕ) :=
  (all12Words r).filter (fun w =>
    ∃ z₀ : ℝ, ∀ t ≤ r, 1 ≤ multWalk (w.take t) z₀ ∧ multWalk (w.take t) z₀ < C')

end StripWordsDefs

section StripEngine

open scoped Classical

private theorem multFactor_pos (a : ℕ) : 0 < multFactor a := by
  unfold multFactor; positivity

private theorem multWalk_append (u v : List ℕ) (x : ℝ) :
    multWalk (u ++ v) x = multWalk v (multWalk u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (multFactor a * x)

private theorem multWalk_mul (w : List ℕ) (c x : ℝ) :
    multWalk w (c * x) = c * multWalk w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [multWalk]
    rw [show multFactor a * (c * x) = c * (multFactor a * x) by ring]
    exact ih (multFactor a * x)

private theorem multWalk_pos (w : List ℕ) {x : ℝ} (hx : 0 < x) :
    0 < multWalk w x := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih (mul_pos (multFactor_pos a) hx)

private theorem multWalk_eq_div (w : List ℕ) (x : ℝ) :
    multWalk w x = ((3 : ℝ) ^ w.length / (2 : ℝ) ^ w.sum) * x := by
  induction w generalizing x with
  | nil => simp [multWalk]
  | cons a w ih =>
    simp only [multWalk, List.length_cons, List.sum_cons, pow_succ, pow_add]
    rw [ih (multFactor a * x)]
    unfold multFactor
    have h2a : (2 : ℝ) ^ a ≠ 0 := by positivity
    have h2w : (2 : ℝ) ^ w.sum ≠ 0 := by positivity
    field_simp [h2a, h2w]

/-- Exact multiplicative reversal identity: walking `w.reverse` from `C' / multWalk w x`
recovers `C' / x` identically. -/
private theorem multWalk_reverse_div (w : List ℕ) {C' x : ℝ} (hx : x ≠ 0) :
    multWalk w.reverse (C' / multWalk w x) = C' / x := by
  induction w generalizing x with
  | nil => simp [multWalk]
  | cons a w ih =>
    simp only [List.reverse_cons, multWalk]
    rw [multWalk_append, ih (mul_ne_zero (ne_of_gt (multFactor_pos a)) hx)]
    simp only [multWalk]
    have hfa : multFactor a ≠ 0 := ne_of_gt (multFactor_pos a)
    field_simp [hfa, hx]

private theorem mem_all12Words_iff : ∀ (m : ℕ) (w : List ℕ),
    w ∈ all12Words m ↔ w.length = m ∧ ∀ a ∈ w, a = 1 ∨ a = 2 := by
  intro m
  induction m with
  | zero =>
    intro w
    simp only [all12Words, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ m ih =>
    intro w
    simp only [all12Words, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · rcases (ih u).mp hu with ⟨hlen, hall⟩
        refine ⟨by simp [hlen], fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact Or.inl rfl
        · exact hall a hmem
      · rcases (ih u).mp hu with ⟨hlen, hall⟩
        refine ⟨by simp [hlen], fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact Or.inr rfl
        · exact hall a hmem
    · rintro ⟨hlen, hall⟩
      cases w with
      | nil => simp at hlen
      | cons a u =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hu : u ∈ all12Words m := (ih u).mpr ⟨hlen, fun b hb => hall b (List.mem_cons_of_mem a hb)⟩
        rcases hall a List.mem_cons_self with rfl | rfl
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact Or.inr ⟨u, hu, rfl⟩

/-- Every `x ∈ [p 0, p M)` lies in a unique half-open cell `[p i, p (i + 1))`. -/
private theorem exists_cell_of_mem_Ico {M : ℕ} {p : Fin (M + 1) → ℝ}
    (_hmono : ∀ i : Fin M, p i.castSucc < p i.succ)
    {x : ℝ} (hlo : p ⟨0, Nat.zero_lt_succ M⟩ ≤ x) (hhi : x < p ⟨M, Nat.lt_succ_self M⟩) :
    ∃ i : Fin M, p i.castSucc ≤ x ∧ x < p i.succ := by
  have haux : ∀ k (hk : k ≤ M), x < p ⟨k, Nat.lt_succ_of_le hk⟩ →
      ∃ i : Fin M, p i.castSucc ≤ x ∧ x < p i.succ := by
    intro k
    induction k with
    | zero => intro _ hlt; linarith
    | succ k ih =>
      intro hk hlt
      by_cases hle : p ⟨k, by omega⟩ ≤ x
      · exact ⟨⟨k, by omega⟩, hle, hlt⟩
      · exact ih (by omega) (lt_of_not_ge hle)
  exact haux M le_rfl hhi

private theorem strictMono_of_step {M : ℕ} {p : Fin (M + 1) → ℝ}
    (hstep : ∀ i : Fin M, p i.castSucc < p i.succ) : StrictMono p := by
  intro a b hab
  have hind : ∀ d : ℕ, ∀ (a b : Fin (M + 1)), b.val = a.val + d → 0 < d → p a < p b := by
    intro d
    induction d with
    | zero => intro _ _ _ h0; omega
    | succ d ih =>
      intro a b hEq _
      cases d with
      | zero =>
        have hstep_a := hstep ⟨a.val, by omega⟩
        have hb : (⟨a.val, by omega⟩ : Fin M).succ = b := Fin.ext (by dsimp only [Fin.val_succ]; omega)
        have ha : (⟨a.val, by omega⟩ : Fin M).castSucc = a := Fin.ext rfl
        rwa [ha, hb] at hstep_a
      | succ d' =>
        let c : Fin (M + 1) := ⟨a.val + (d' + 1), by omega⟩
        have hc_val : c.val = a.val + (d' + 1) := rfl
        have h1 : p a < p c := ih a c hc_val (by omega)
        have hstep_c := hstep ⟨c.val, by omega⟩
        have hb : (⟨c.val, by omega⟩ : Fin M).succ = b := Fin.ext (by dsimp only [Fin.val_succ]; omega)
        have hc : (⟨c.val, by omega⟩ : Fin M).castSucc = c := Fin.ext rfl
        rw [hc, hb] at hstep_c
        exact lt_trans h1 hstep_c
  exact hind (b.val - a.val) a b (by omega) (by omega)

/-- **Forward Multiplicative-Strip Superharmonic Counting Lemma**:
given a partition `p : Fin (M + 1) → ℝ` of `[1, C')` and weights `v : Fin M → ℝ` with `v i ≥ 1`
satisfying the pointwise cell-transition superharmonic inequality at factor `ρ > 0`,
every `x ∈ [p i, p (i + 1))` has `(fwdStripWords C' x m).card ≤ v i * ρ ^ m`. -/
private theorem fwdStripWords_card_le {M : ℕ} {p : Fin (M + 1) → ℝ} {v : Fin M → ℝ} {C' ρ : ℝ}
    (hp0 : p ⟨0, Nat.zero_lt_succ M⟩ = 1)
    (hpM : p ⟨M, Nat.lt_succ_self M⟩ = C')
    (hp_step : ∀ i : Fin M, p i.castSucc < p i.succ)
    (hρ : 0 < ρ)
    (hv1 : ∀ i : Fin M, 1 ≤ v i)
    (hsuper : ∀ (i : Fin M) (x : ℝ), p i.castSucc ≤ x → x < p i.succ →
      (∀ (ju : Fin M), p ju.castSucc ≤ (3 / 2 : ℝ) * x → (3 / 2 : ℝ) * x < p ju.succ →
        ∀ (jd : Fin M), p jd.castSucc ≤ (3 / 4 : ℝ) * x → (3 / 4 : ℝ) * x < p jd.succ →
          v ju + v jd ≤ ρ * v i) ∧
      (∀ (ju : Fin M), p ju.castSucc ≤ (3 / 2 : ℝ) * x → (3 / 2 : ℝ) * x < p ju.succ →
        (3 / 4 : ℝ) * x < 1 → v ju ≤ ρ * v i) ∧
      (∀ (jd : Fin M), p jd.castSucc ≤ (3 / 4 : ℝ) * x → (3 / 4 : ℝ) * x < p jd.succ →
        C' ≤ (3 / 2 : ℝ) * x → v jd ≤ ρ * v i)) :
    ∀ (m : ℕ) (i : Fin M) (x : ℝ), p i.castSucc ≤ x → x < p i.succ →
      ((fwdStripWords C' x m).card : ℝ) ≤ v i * ρ ^ m := by
  have hp_mono : StrictMono p := strictMono_of_step hp_step
  intro m
  induction m with
  | zero =>
    intro i x _ _
    have hsub : fwdStripWords C' x 0 ⊆ {[]} := fun _ hw => (Finset.mem_filter.mp hw).1
    have hcard : (fwdStripWords C' x 0).card ≤ 1 := by
      calc
        (fwdStripWords C' x 0).card ≤ ({[]} : Finset (List ℕ)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton []
    have hcardR : ((fwdStripWords C' x 0).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    rw [pow_zero, mul_one]
    exact le_trans hcardR (hv1 i)
  | succ m ih =>
    intro i x hxi_lo hxi_hi
    have hx1 : 1 ≤ x := by
      have : p ⟨0, Nat.zero_lt_succ M⟩ ≤ p i.castSucc := hp_mono.monotone (Fin.zero_le _)
      linarith
    have hxC : x < C' := by
      have : p i.succ ≤ p ⟨M, Nat.lt_succ_self M⟩ := hp_mono.monotone (by
        show i.succ.val ≤ M; have := i.isLt; simp only [Fin.val_succ]; omega)
      linarith
    let S1 := (fwdStripWords C' ((3 / 2 : ℝ) * x) m).image (fun u => 1 :: u)
    let S2 := (fwdStripWords C' ((3 / 4 : ℝ) * x) m).image (fun u => 2 :: u)
    have hsub : fwdStripWords C' x (m + 1) ⊆
        (if (3 / 2 : ℝ) * x < C' then S1 else ∅) ∪
        (if 1 ≤ (3 / 4 : ℝ) * x then S2 else ∅) := by
      intro w hw
      have hw12 := (Finset.mem_filter.mp hw).1
      have hvalid := (Finset.mem_filter.mp hw).2
      rcases (mem_all12Words_iff (m + 1) w).mp hw12 with ⟨hlen, hall⟩
      cases w with
      | nil => simp at hlen
      | cons a u =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hu12 : u ∈ all12Words m :=
          (mem_all12Words_iff m u).mpr ⟨hlen, fun b hb => hall b (List.mem_cons_of_mem a hb)⟩
        rcases hall a List.mem_cons_self with rfl | rfl
        · have h1 := hvalid 1 (by omega)
          have hmf1 : multFactor 1 = (3 / 2 : ℝ) := by unfold multFactor; norm_num
          have hstep1 : multWalk ((1 :: u).take 1) x = (3 / 2 : ℝ) * x := by simp [multWalk, hmf1]
          rw [hstep1] at h1
          apply Finset.mem_union_left
          simp only [h1.2, ↓reduceIte, S1, Finset.mem_image]
          refine ⟨u, Finset.mem_filter.mpr ⟨hu12, fun t ht => ?_⟩, rfl⟩
          have hval_t := hvalid (t + 1) (by omega)
          have htake : (1 :: u).take (t + 1) = 1 :: u.take t := rfl
          rw [htake, multWalk, hmf1] at hval_t
          exact hval_t
        · have h2 := hvalid 1 (by omega)
          have hmf2 : multFactor 2 = (3 / 4 : ℝ) := by unfold multFactor; norm_num
          have hstep2 : multWalk ((2 :: u).take 1) x = (3 / 4 : ℝ) * x := by simp [multWalk, hmf2]
          rw [hstep2] at h2
          apply Finset.mem_union_right
          simp only [h2.1, ↓reduceIte, S2, Finset.mem_image]
          refine ⟨u, Finset.mem_filter.mpr ⟨hu12, fun t ht => ?_⟩, rfl⟩
          have hval_t := hvalid (t + 1) (by omega)
          have htake : (2 :: u).take (t + 1) = 2 :: u.take t := rfl
          rw [htake, multWalk, hmf2] at hval_t
          exact hval_t
    have hcard_le :
        ((fwdStripWords C' x (m + 1)).card : ℝ) ≤
          ((if (3 / 2 : ℝ) * x < C' then S1 else ∅).card : ℝ) +
          ((if 1 ≤ (3 / 4 : ℝ) * x then S2 else ∅).card : ℝ) := by
      have hnat : (fwdStripWords C' x (m + 1)).card ≤
          (if (3 / 2 : ℝ) * x < C' then S1 else ∅).card +
          (if 1 ≤ (3 / 4 : ℝ) * x then S2 else ∅).card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      exact_mod_cast hnat
    have hS1_card : (S1.card : ℝ) ≤ ((fwdStripWords C' ((3 / 2 : ℝ) * x) m).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    have hS2_card : (S2.card : ℝ) ≤ ((fwdStripWords C' ((3 / 4 : ℝ) * x) m).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    have hsup := hsuper i x hxi_lo hxi_hi
    by_cases hu : (3 / 2 : ℝ) * x < C'
    · have hu_ge1 : p ⟨0, Nat.zero_lt_succ M⟩ ≤ (3 / 2 : ℝ) * x := by rw [hp0]; linarith
      obtain ⟨ju, hju_lo, hju_hi⟩ := exists_cell_of_mem_Ico hp_step hu_ge1 (hpM.symm ▸ hu)
      have hbu := le_trans hS1_card (ih ju ((3 / 2 : ℝ) * x) hju_lo hju_hi)
      by_cases hd : 1 ≤ (3 / 4 : ℝ) * x
      · have hd_ltC : (3 / 4 : ℝ) * x < p ⟨M, Nat.lt_succ_self M⟩ := by rw [hpM]; linarith
        obtain ⟨jd, hjd_lo, hjd_hi⟩ := exists_cell_of_mem_Ico hp_step (hp0.symm ▸ hd) hd_ltC
        have hbd := le_trans hS2_card (ih jd ((3 / 4 : ℝ) * x) hjd_lo hjd_hi)
        simp only [hu, hd, ↓reduceIte] at hcard_le
        have hsum_v := hsup.1 ju hju_lo hju_hi jd hjd_lo hjd_hi
        calc
          ((fwdStripWords C' x (m + 1)).card : ℝ) ≤ v ju * ρ ^ m + v jd * ρ ^ m := by linarith
          _ = (v ju + v jd) * ρ ^ m := by ring
          _ ≤ (ρ * v i) * ρ ^ m := mul_le_mul_of_nonneg_right hsum_v (by positivity)
          _ = v i * ρ ^ (m + 1) := by rw [pow_succ']; ring
      · push Not at hd
        simp only [hu, show ¬ (1 ≤ (3 / 4 : ℝ) * x) by linarith, ↓reduceIte, Finset.card_empty,
          Nat.cast_zero, add_zero] at hcard_le
        have hsum_v := hsup.2.1 ju hju_lo hju_hi hd
        calc
          ((fwdStripWords C' x (m + 1)).card : ℝ) ≤ v ju * ρ ^ m := le_trans hcard_le hbu
          _ ≤ (ρ * v i) * ρ ^ m := mul_le_mul_of_nonneg_right hsum_v (by positivity)
          _ = v i * ρ ^ (m + 1) := by rw [pow_succ']; ring
    · push Not at hu
      by_cases hd : 1 ≤ (3 / 4 : ℝ) * x
      · have hd_ltC : (3 / 4 : ℝ) * x < p ⟨M, Nat.lt_succ_self M⟩ := by rw [hpM]; linarith
        obtain ⟨jd, hjd_lo, hjd_hi⟩ := exists_cell_of_mem_Ico hp_step (hp0.symm ▸ hd) hd_ltC
        have hbd := le_trans hS2_card (ih jd ((3 / 4 : ℝ) * x) hjd_lo hjd_hi)
        simp only [show ¬ ((3 / 2 : ℝ) * x < C') by linarith, hd, ↓reduceIte, Finset.card_empty,
          Nat.cast_zero, zero_add] at hcard_le
        have hsum_v := hsup.2.2 jd hjd_lo hjd_hi hu
        calc
          ((fwdStripWords C' x (m + 1)).card : ℝ) ≤ v jd * ρ ^ m := le_trans hcard_le hbd
          _ ≤ (ρ * v i) * ρ ^ m := mul_le_mul_of_nonneg_right hsum_v (by positivity)
          _ = v i * ρ ^ (m + 1) := by rw [pow_succ']; ring
      · simp only [show ¬ ((3 / 2 : ℝ) * x < C') by linarith, hd, ↓reduceIte, Finset.card_empty,
          Nat.cast_zero, add_zero] at hcard_le
        have hv_pos : 0 ≤ v i * ρ ^ (m + 1) := mul_nonneg (by linarith [hv1 i]) (by positivity)
        linarith

/-- **Master Multiplicative-Strip Word Complexity Theorem**:
under any valid `M`-cell superharmonic partition `p, v, ρ` of `[1, C')` where `(3 / 4) * C'`
lies in cell `i₁` with `ρ ≤ v i₁`, the number of ALL length-`r` valid multiplicative strip words
in `[1, C')` satisfies:
`(validStripWords C' r).card ≤ (r + 1) * (v 0 * (v i₁ / ρ)) * ρ ^ r`. -/
theorem validStripWords_card_le {M : ℕ} (hM : 0 < M)
    {p : Fin (M + 1) → ℝ} {v : Fin M → ℝ} {C' ρ : ℝ}
    (hp0 : p ⟨0, Nat.zero_lt_succ M⟩ = 1)
    (hpM : p ⟨M, Nat.lt_succ_self M⟩ = C')
    (hp_step : ∀ i : Fin M, p i.castSucc < p i.succ)
    (hρ : 0 < ρ)
    (hv1 : ∀ i : Fin M, 1 ≤ v i)
    (hsuper : ∀ (i : Fin M) (x : ℝ), p i.castSucc ≤ x → x < p i.succ →
      (∀ (ju : Fin M), p ju.castSucc ≤ (3 / 2 : ℝ) * x → (3 / 2 : ℝ) * x < p ju.succ →
        ∀ (jd : Fin M), p jd.castSucc ≤ (3 / 4 : ℝ) * x → (3 / 4 : ℝ) * x < p jd.succ →
          v ju + v jd ≤ ρ * v i) ∧
      (∀ (ju : Fin M), p ju.castSucc ≤ (3 / 2 : ℝ) * x → (3 / 2 : ℝ) * x < p ju.succ →
        (3 / 4 : ℝ) * x < 1 → v ju ≤ ρ * v i) ∧
      (∀ (jd : Fin M), p jd.castSucc ≤ (3 / 4 : ℝ) * x → (3 / 4 : ℝ) * x < p jd.succ →
        C' ≤ (3 / 2 : ℝ) * x → v jd ≤ ρ * v i))
    {i₁ : Fin M}
    (hi1_lo : p i₁.castSucc ≤ (3 / 4 : ℝ) * C')
    (hi1_hi : (3 / 4 : ℝ) * C' < p i₁.succ)
    (hvi1_ge : ρ ≤ v i₁)
    (r : ℕ) :
    ((validStripWords C' r).card : ℝ) ≤
      ((r + 1 : ℕ) : ℝ) * (v ⟨0, hM⟩ * (v i₁ / ρ)) * ρ ^ r := by
  have hp_mono : StrictMono p := strictMono_of_step hp_step
  have h1_lt_C' : 1 < C' := by
    rw [← hp0, ← hpM]
    exact hp_mono (show (⟨0, Nat.zero_lt_succ M⟩ : Fin (M + 1)) < ⟨M, Nat.lt_succ_self M⟩ from hM)
  have hC'_pos : 0 < C' := by linarith
  have hfwd_one : ∀ m : ℕ, ((fwdStripWords C' 1 m).card : ℝ) ≤ v ⟨0, hM⟩ * ρ ^ m := fun m => by
    apply fwdStripWords_card_le hp0 hpM hp_step hρ hv1 hsuper m ⟨0, hM⟩ 1
    · change p ⟨0, Nat.zero_lt_succ M⟩ ≤ 1; rw [hp0]
    · rw [← hp0]; exact hp_step ⟨0, hM⟩
  have hfwd_i1 : ∀ m : ℕ, ((fwdStripWords C' ((3 / 4 : ℝ) * C') m).card : ℝ) ≤ v i₁ * ρ ^ m :=
    fun m => fwdStripWords_card_le hp0 hpM hp_step hρ hv1 hsuper m i₁ ((3 / 4 : ℝ) * C') hi1_lo hi1_hi
  let bwdSet : ℕ → Finset (List ℕ)
    | 0 => {[]}
    | t + 1 => (fwdStripWords C' ((3 / 4 : ℝ) * C') t).image (fun u => (2 :: u).reverse)
  have hbwd_card : ∀ t : ℕ, ((bwdSet t).card : ℝ) ≤ (v i₁ / ρ) * ρ ^ t := by
    intro t
    cases t with
    | zero =>
      simp only [bwdSet, Finset.card_singleton, Nat.cast_one, pow_zero, mul_one]
      exact (one_le_div hρ).mpr hvi1_ge
    | succ t =>
      have h1 : ((bwdSet (t + 1)).card : ℝ) ≤ ((fwdStripWords C' ((3 / 4 : ℝ) * C') t).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      calc
        ((bwdSet (t + 1)).card : ℝ) ≤ v i₁ * ρ ^ t := le_trans h1 (hfwd_i1 t)
        _ = (v i₁ / ρ) * ρ ^ (t + 1) := by rw [pow_succ']; field_simp [ne_of_gt hρ]
  let sliceSet (t : ℕ) : Finset (List ℕ) :=
    (bwdSet t ×ˢ fwdStripWords C' 1 (r - t)).image (fun p => p.1 ++ p.2)
  have hcover : validStripWords C' r ⊆ (Finset.range (r + 1)).biUnion sliceSet := by
    intro w hw
    have hw12 := (Finset.mem_filter.mp hw).1
    rcases (mem_all12Words_iff r w).mp hw12 with ⟨hlen, hall⟩
    rcases (Finset.mem_filter.mp hw).2 with ⟨z₀, hz₀⟩
    have hz₀_pos : 0 < z₀ := by have := (hz₀ 0 (Nat.zero_le r)).1; simp [multWalk] at this; linarith
    have hne : (Finset.range (r + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ r)⟩
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := Finset.exists_min_image (Finset.range (r + 1))
      (fun t => multWalk (w.take t) z₀) hne
    have ht₀_le : t₀ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₀_mem)
    set m₀ := multWalk (w.take t₀) z₀
    have hm₀_ge1 : 1 ≤ m₀ := (hz₀ t₀ ht₀_le).1
    have hm₀_pos : 0 < m₀ := by linarith
    set x₀ := z₀ / m₀
    have hwalk_x₀ : ∀ t ≤ r, multWalk (w.take t) x₀ = multWalk (w.take t) z₀ / m₀ := fun t _ => by
      dsimp only [x₀]; rw [div_eq_inv_mul, multWalk_mul, div_eq_inv_mul]
    have hwalk_bounds : ∀ t ≤ r, 1 ≤ multWalk (w.take t) x₀ ∧ multWalk (w.take t) x₀ < C' := by
      intro t ht
      rw [hwalk_x₀ t ht]
      constructor
      · rw [one_le_div hm₀_pos]
        exact ht₀_min t (Finset.mem_range.mpr (by omega))
      · calc
          multWalk (w.take t) z₀ / m₀ ≤ multWalk (w.take t) z₀ / 1 :=
            div_le_div_of_nonneg_left (by linarith [(hz₀ t ht).1]) zero_lt_one hm₀_ge1
          _ = multWalk (w.take t) z₀ := div_one _
          _ < C' := (hz₀ t ht).2
    have hwalk_t0 : multWalk (w.take t₀) x₀ = 1 := by
      rw [hwalk_x₀ t₀ ht₀_le, div_self (ne_of_gt hm₀_pos)]
    have hsuf_mem : w.drop t₀ ∈ fwdStripWords C' 1 (r - t₀) := by
      refine Finset.mem_filter.mpr ⟨(mem_all12Words_iff (r - t₀) (w.drop t₀)).mpr
        ⟨by simp [hlen], fun a ha => hall a (List.mem_of_mem_drop ha)⟩, fun s hs => ?_⟩
      have hcat : w.take (t₀ + s) = w.take t₀ ++ (w.drop t₀).take s := List.take_add
      have hmw : multWalk ((w.drop t₀).take s) 1 = multWalk (w.take (t₀ + s)) x₀ := by
        rw [hcat, multWalk_append, hwalk_t0]
      rw [hmw]
      exact hwalk_bounds (t₀ + s) (by omega)
    have hpre_mem : w.take t₀ ∈ bwdSet t₀ := by
      cases ht₀_eq : t₀ with
      | zero => simp [bwdSet]
      | succ t' =>
        have hu_len : (w.take (t' + 1)).length = t' + 1 := by simp [hlen]; omega
        have hu_all : ∀ a ∈ w.take (t' + 1), a = 1 ∨ a = 2 :=
          fun a ha => hall a (List.mem_of_mem_take ha)
        have hrev_len : (w.take (t' + 1)).reverse.length = t' + 1 := by simp [hu_len]
        cases hrev : (w.take (t' + 1)).reverse with
        | nil => simp [hrev] at hrev_len
        | cons a_last v =>
          rw [hrev] at hrev_len
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hrev_len
          have ha_mem : a_last ∈ w.take (t' + 1) := by
            rw [← List.mem_reverse, hrev]; exact List.mem_cons_self
          have hv_all : ∀ b ∈ v, b = 1 ∨ b = 2 := fun b hb =>
            hu_all b (List.mem_reverse.mp (by rw [hrev]; exact List.mem_cons_of_mem a_last hb))
          have hpre_eq : w.take (t' + 1) = v.reverse ++ [a_last] := by
            have := congrArg List.reverse hrev
            simpa using this
          have hy_t' : 1 ≤ multWalk v.reverse x₀ := by
            have htk : (w.take (t' + 1)).take t' = v.reverse := by
              rw [hpre_eq, List.take_left' (by simp [hrev_len])]
            have htk2 : (w.take (t' + 1)).take t' = w.take t' := by
              rw [List.take_take, Nat.min_eq_left (Nat.le_succ t')]
            rw [← htk, htk2]
            exact (hwalk_bounds t' (by omega)).1
          have hstep_last : multFactor a_last * multWalk v.reverse x₀ = 1 := by
            have h1 := hwalk_t0
            rw [ht₀_eq, hpre_eq, multWalk_append] at h1
            simpa [multWalk] using h1
          have ha_last_eq2 : a_last = 2 := by
            rcases hu_all a_last ha_mem with ha1 | ha2
            · exfalso
              rw [ha1] at hstep_last
              have hmf1 : multFactor 1 = 3 / 2 := by unfold multFactor; norm_num
              rw [hmf1] at hstep_last
              nlinarith
            · exact ha2
          have hv_fwd : v ∈ fwdStripWords C' ((3 / 4 : ℝ) * C') t' := by
            refine Finset.mem_filter.mpr ⟨(mem_all12Words_iff t' v).mpr ⟨hrev_len, hv_all⟩, fun s hs => ?_⟩
            set j := t' - s
            set y := multWalk (w.take j) x₀
            have hy_bds := hwalk_bounds j (by omega)
            have hy_pos : 0 < y := by linarith [hy_bds.1]
            set suf := (w.take (t' + 1)).drop j
            have hsplit_u : w.take (t' + 1) = w.take j ++ suf := by
              dsimp only [suf]
              have htk : (w.take (t' + 1)).take j = w.take j := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
              conv_lhs => rw [← List.take_append_drop j (w.take (t' + 1)), htk]
            have hsuf_len : suf.length = s + 1 := by dsimp only [suf]; simp [hu_len]; omega
            have hsuf_rev : suf.reverse = 2 :: v.take s := by
              have h1 : (w.take (t' + 1)).reverse.take (s + 1) = suf.reverse := by
                have h2 : (w.take (t' + 1)).reverse = suf.reverse ++ (w.take j).reverse := by
                  conv_lhs => rw [hsplit_u, List.reverse_append]
                rw [h2, List.take_left' (by simp [hsuf_len])]
              rw [← h1, hrev, ha_last_eq2, List.take_succ_cons]
            have hsuf_walk : multWalk suf y = 1 := by
              have h1 := hwalk_t0
              rw [ht₀_eq, hsplit_u, multWalk_append] at h1
              exact h1
            have hinv_eq : multWalk (v.take s) ((3 / 4 : ℝ) * C') = C' / y := by
              have hrev_id := multWalk_reverse_div suf (C' := C') (ne_of_gt hy_pos)
              rw [hsuf_walk, div_one, hsuf_rev, multWalk] at hrev_id
              have hmf2 : multFactor 2 = 3 / 4 := by unfold multFactor; norm_num
              rwa [hmf2] at hrev_id
            rw [hinv_eq]
            constructor
            · exact le_of_lt ((one_lt_div hy_pos).mpr hy_bds.2)
            · have hy_gt1 : 1 < y := by
                by_contra hle
                have hy1 : y = 1 := le_antisymm (le_of_not_gt hle) hy_bds.1
                rw [hy1, multWalk_eq_div, mul_one] at hsuf_walk
                have h32R : (3 : ℝ) ^ suf.length = (2 : ℝ) ^ suf.sum := by
                  have h2pos : (0 : ℝ) < (2 : ℝ) ^ suf.sum := by positivity
                  exact (div_eq_one_iff_eq (ne_of_gt h2pos)).mp hsuf_walk
                have h32N : 3 ^ suf.length = 2 ^ suf.sum := by exact_mod_cast h32R
                have hsuf_sum_pos : 1 ≤ suf.sum := by
                  have hne_suf : suf ≠ [] := by
                    intro h0; rw [h0] at hsuf_len; simp at hsuf_len
                  cases hsuf_cons : suf with
                  | nil => exact absurd hsuf_cons hne_suf
                  | cons b rest =>
                    have hb_mem : b ∈ w.take (t' + 1) := by
                      have : b ∈ suf := by rw [hsuf_cons]; exact List.mem_cons_self
                      exact List.mem_of_mem_drop this
                    have hb12 := hu_all b hb_mem
                    simp only [List.sum_cons]; omega
                have h2dvd : 2 ∣ 3 ^ suf.length := by rw [h32N]; exact dvd_pow_self 2 (by omega)
                have h2odd : ¬ (2 ∣ 3 ^ suf.length) := by
                  have hodd3 : Odd (3 ^ suf.length) := Odd.pow (by decide)
                  rcases hodd3 with ⟨q, hq⟩; omega
                exact h2odd h2dvd
              exact (div_lt_iff₀ hy_pos).mpr (by nlinarith)
          simp only [bwdSet, Finset.mem_image]
          refine ⟨v, hv_fwd, ?_⟩
          have := congrArg List.reverse hrev
          simpa [ha_last_eq2] using this.symm
    refine Finset.mem_biUnion.mpr ⟨t₀, ht₀_mem, ?_⟩
    simp only [sliceSet, Finset.mem_image, Finset.mem_product]
    exact ⟨(w.take t₀, w.drop t₀), ⟨hpre_mem, hsuf_mem⟩, List.take_append_drop t₀ w⟩
  have hcard_union :
      ((validStripWords C' r).card : ℝ) ≤
        ∑ t ∈ Finset.range (r + 1), ((sliceSet t).card : ℝ) := by
    have hnat : (validStripWords C' r).card ≤ ∑ t ∈ Finset.range (r + 1), (sliceSet t).card :=
      le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    exact_mod_cast hnat
  refine le_trans hcard_union ?_
  have hterm : ∀ t ∈ Finset.range (r + 1),
      ((sliceSet t).card : ℝ) ≤ (v ⟨0, hM⟩ * (v i₁ / ρ)) * ρ ^ r := by
    intro t ht
    have ht_le : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hnat : (sliceSet t).card ≤ (bwdSet t).card * (fwdStripWords C' 1 (r - t)).card := by
      dsimp only [sliceSet]
      exact le_trans Finset.card_image_le (by rw [Finset.card_product])
    have hR : ((sliceSet t).card : ℝ) ≤
        ((bwdSet t).card : ℝ) * ((fwdStripWords C' 1 (r - t)).card : ℝ) := by exact_mod_cast hnat
    have hvi1_nn : 0 ≤ v i₁ := by linarith [hv1 i₁]
    calc
      ((sliceSet t).card : ℝ)
          ≤ ((v i₁ / ρ) * ρ ^ t) * (v ⟨0, hM⟩ * ρ ^ (r - t)) :=
            le_trans hR (mul_le_mul (hbwd_card t) (hfwd_one (r - t)) (Nat.cast_nonneg _) (by positivity))
      _ = (v ⟨0, hM⟩ * (v i₁ / ρ)) * (ρ ^ t * ρ ^ (r - t)) := by ring
      _ = (v ⟨0, hM⟩ * (v i₁ / ρ)) * ρ ^ r := by rw [← pow_add, Nat.add_sub_of_le ht_le]
  calc
    ∑ t ∈ Finset.range (r + 1), ((sliceSet t).card : ℝ)
        ≤ ∑ _t ∈ Finset.range (r + 1), (v ⟨0, hM⟩ * (v i₁ / ρ)) * ρ ^ r := Finset.sum_le_sum hterm
    _ = ((r + 1 : ℕ) : ℝ) * (v ⟨0, hM⟩ * (v i₁ / ρ)) * ρ ^ r := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Helper turning contiguous rational cell-interval containment checks (`Option (Fin M × Fin M)`)
into the pointwise real superharmonic hypothesis of `validStripWords_card_le`. -/
private theorem superharmonic_of_cell_ranges {M : ℕ}
    (pQ : Fin (M + 1) → ℚ) (v : Fin M → ℝ) (C'Q : ℚ) (C' ρ : ℝ)
    (hC' : (C'Q : ℝ) = C')
    (hpQ0 : pQ ⟨0, Nat.zero_lt_succ M⟩ = 1)
    (hpQM : pQ ⟨M, Nat.lt_succ_self M⟩ = C'Q)
    (hpQ_step : ∀ i : Fin M, pQ i.castSucc < pQ i.succ)
    (uRange dRange : Fin M → Option (Fin M × Fin M))
    (uVal dVal : Fin M → ℝ)
    (hu_none : ∀ i : Fin M, uRange i = none → C'Q ≤ (3 / 2 : ℚ) * pQ i.castSucc)
    (hu_some : ∀ (i lo hi : Fin M), uRange i = some (lo, hi) →
      pQ lo.castSucc ≤ (3 / 2 : ℚ) * pQ i.castSucc ∧
      (C'Q ≤ pQ hi.succ ∨ (3 / 2 : ℚ) * pQ i.succ ≤ pQ hi.succ))
    (hd_none : ∀ i : Fin M, dRange i = none → (3 / 4 : ℚ) * pQ i.succ ≤ 1)
    (hd_some : ∀ (i lo hi : Fin M), dRange i = some (lo, hi) →
      (pQ lo.castSucc ≤ 1 ∨ pQ lo.castSucc ≤ (3 / 4 : ℚ) * pQ i.castSucc) ∧
      (3 / 4 : ℚ) * pQ i.succ ≤ pQ hi.succ)
    (hu_val : ∀ (i lo hi j : Fin M), uRange i = some (lo, hi) →
      lo.val ≤ j.val → j.val ≤ hi.val → v j ≤ uVal i)
    (hd_val : ∀ (i lo hi k : Fin M), dRange i = some (lo, hi) →
      lo.val ≤ k.val → k.val ≤ hi.val → v k ≤ dVal i)
    (hstep_both : ∀ i : Fin M, (uRange i).isSome → (dRange i).isSome → uVal i + dVal i ≤ ρ * v i)
    (hstep_u : ∀ i : Fin M, (uRange i).isSome → uVal i ≤ ρ * v i)
    (hstep_d : ∀ i : Fin M, (dRange i).isSome → dVal i ≤ ρ * v i) :
    ∀ (i : Fin M) (x : ℝ), (pQ i.castSucc : ℝ) ≤ x → x < (pQ i.succ : ℝ) →
      (∀ (ju : Fin M), (pQ ju.castSucc : ℝ) ≤ (3 / 2 : ℝ) * x → (3 / 2 : ℝ) * x < (pQ ju.succ : ℝ) →
        ∀ (jd : Fin M), (pQ jd.castSucc : ℝ) ≤ (3 / 4 : ℝ) * x → (3 / 4 : ℝ) * x < (pQ jd.succ : ℝ) →
          v ju + v jd ≤ ρ * v i) ∧
      (∀ (ju : Fin M), (pQ ju.castSucc : ℝ) ≤ (3 / 2 : ℝ) * x → (3 / 2 : ℝ) * x < (pQ ju.succ : ℝ) →
        (3 / 4 : ℝ) * x < 1 → v ju ≤ ρ * v i) ∧
      (∀ (jd : Fin M), (pQ jd.castSucc : ℝ) ≤ (3 / 4 : ℝ) * x → (3 / 4 : ℝ) * x < (pQ jd.succ : ℝ) →
        C' ≤ (3 / 2 : ℝ) * x → v jd ≤ ρ * v i) := by
  subst hC'
  intro i x hxi_lo hxi_hi
  let p : Fin (M + 1) → ℝ := fun idx => (pQ idx : ℝ)
  have hp_mono : StrictMono p := strictMono_of_step (fun j => Rat.cast_lt.mpr (hpQ_step j))
  have hp_le_C' : ∀ j : Fin M, p j.succ ≤ (C'Q : ℝ) := fun j => by
    have h1 : p j.succ ≤ p ⟨M, Nat.lt_succ_self M⟩ := hp_mono.monotone (by
      show j.succ.val ≤ M; have := j.isLt; simp only [Fin.val_succ]; omega)
    simp only [p, hpQM] at h1; exact h1
  have hp_ge_1 : ∀ k : Fin M, (1 : ℝ) ≤ p k.castSucc := fun k => by
    have h1 : p ⟨0, Nat.zero_lt_succ M⟩ ≤ p k.castSucc := hp_mono.monotone (Fin.zero_le _)
    simp only [p, hpQ0, Rat.cast_one] at h1; exact h1
  have hju_bound : ∀ (ju : Fin M), p ju.castSucc ≤ (3 / 2 : ℝ) * x → (3 / 2 : ℝ) * x < p ju.succ →
      (uRange i).isSome ∧ v ju ≤ uVal i := by
    intro ju hlo hhi
    cases huR : uRange i with
    | none =>
      exfalso
      have hgu := hu_none i huR
      have hC'R : (C'Q : ℝ) ≤ (3 / 2 : ℝ) * p i.castSucc := by
        have := Rat.cast_le (K := ℝ).mpr hgu; push_cast at this; exact this
      have hjuC' := hp_le_C' ju
      linarith
    | some p_uh =>
      rcases p_uh with ⟨lo, hi⟩
      have hgu := hu_some i lo hi huR
      have hloR : p lo.castSucc ≤ (3 / 2 : ℝ) * p i.castSucc := by
        have := Rat.cast_le (K := ℝ).mpr hgu.1; push_cast at this; exact this
      have hlo_lt : p lo.castSucc < p ju.succ := by linarith
      have hlo_le : lo.val ≤ ju.val := by
        have hlt := hp_mono.lt_iff_lt.mp hlo_lt
        show lo.val ≤ ju.val
        have : lo.castSucc.val < ju.succ.val := hlt
        simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
      have hhi_lt : p ju.castSucc < p hi.succ := by
        rcases hgu.2 with hC | hU
        · have hR : (C'Q : ℝ) ≤ p hi.succ := Rat.cast_le (K := ℝ).mpr hC
          have hlt1 : (3 / 2 : ℝ) * x < (C'Q : ℝ) := lt_of_lt_of_le hhi (hp_le_C' ju)
          linarith
        · have hR : (3 / 2 : ℝ) * p i.succ ≤ p hi.succ := by
            have := Rat.cast_le (K := ℝ).mpr hU; push_cast at this; exact this
          linarith
      have hhi_le : ju.val ≤ hi.val := by
        have hlt := hp_mono.lt_iff_lt.mp hhi_lt
        have : ju.castSucc.val < hi.succ.val := hlt
        simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
      exact ⟨rfl, hu_val i lo hi ju huR hlo_le hhi_le⟩
  have hjd_bound : ∀ (jd : Fin M), p jd.castSucc ≤ (3 / 4 : ℝ) * x → (3 / 4 : ℝ) * x < p jd.succ →
      (dRange i).isSome ∧ v jd ≤ dVal i := by
    intro jd hlo hhi
    cases hdR : dRange i with
    | none =>
      exfalso
      have hgd := hd_none i hdR
      have h1R : (3 / 4 : ℝ) * p i.succ ≤ 1 := by
        have := Rat.cast_le (K := ℝ).mpr hgd; push_cast at this; exact this
      have hjd1 := hp_ge_1 jd
      linarith
    | some p_dh =>
      rcases p_dh with ⟨lo, hi⟩
      have hgd := hd_some i lo hi hdR
      have hhiR : (3 / 4 : ℝ) * p i.succ ≤ p hi.succ := by
        have := Rat.cast_le (K := ℝ).mpr hgd.2; push_cast at this; exact this
      have hlo_lt : p lo.castSucc < p jd.succ := by
        rcases hgd.1 with h1 | hD
        · have hR : p lo.castSucc ≤ 1 := by
            have := Rat.cast_le (K := ℝ).mpr h1; push_cast at this; exact this
          have hjd1 := hp_ge_1 jd
          linarith
        · have hR : p lo.castSucc ≤ (3 / 4 : ℝ) * p i.castSucc := by
            have := Rat.cast_le (K := ℝ).mpr hD; push_cast at this; exact this
          linarith
      have hlo_le : lo.val ≤ jd.val := by
        have hlt := hp_mono.lt_iff_lt.mp hlo_lt
        have : lo.castSucc.val < jd.succ.val := hlt
        simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
      have hhi_lt : p jd.castSucc < p hi.succ := by linarith
      have hhi_le : jd.val ≤ hi.val := by
        have hlt := hp_mono.lt_iff_lt.mp hhi_lt
        have : jd.castSucc.val < hi.succ.val := hlt
        simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
      exact ⟨rfl, hd_val i lo hi jd hdR hlo_le hhi_le⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ju hulo huhi jd hdlo hdhi
    rcases hju_bound ju hulo huhi with ⟨huS, hvu⟩
    rcases hjd_bound jd hdlo hdhi with ⟨hdS, hvd⟩
    linarith [hstep_both i huS hdS]
  · intro ju hulo huhi _
    rcases hju_bound ju hulo huhi with ⟨huS, hvu⟩
    exact le_trans hvu (hstep_u i huS)
  · intro jd hdlo hdhi _
    rcases hjd_bound jd hdlo hdhi with ⟨hdS, hvd⟩
    exact le_trans hvd (hstep_d i hdS)

private theorem syrCycleMin_ge_917505_strip {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    917505 ≤ syrCycleMin n₀ k := by
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨imin, _, himin_eq⟩
  by_contra hlt
  have hle : syrCycleMin n₀ k ≤ 917504 := by omega
  have hodd_m : Odd (syrCycleMin n₀ k) := by rw [← himin_eq]; exact syracuseIter_odd hodd imin
  have hgt1_m : 1 < syrCycleMin n₀ k := by
    rw [← himin_eq]; exact syracuseIter_gt_one_of_cycle hn hodd hk hcyc imin
  have hper_m : SyracusePeriodic (syrCycleMin n₀ k) :=
    ⟨k, hk, by rw [← himin_eq]; exact syracuse_cycle_rot_period hcyc imin⟩
  have heq1 := syracuse_no_nontrivial_cycle_le_917504 hodd_m hle hper_m
  omega

private theorem syracuseIter_mod_period_strip {n₀ k : ℕ} (hcyc : syracuseIter k n₀ = n₀) (j : ℕ) :
    syracuseIter (j % k) n₀ = syracuseIter j n₀ := by
  have hmul : ∀ q r : ℕ, syracuseIter (r + q * k) n₀ = syracuseIter r n₀ := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + (q + 1) * k = (r + q * k) + k by ring, syracuseIter_add_period hcyc, ih]
  conv_rhs => rw [← Nat.mod_add_div j k, mul_comm]
  exact (hmul (j / k) (j % k)).symm

private theorem syracuse_error_pow_le {nmin r : ℕ} (hnmin : 917505 ≤ nmin)
    (h3r : 3 ^ (r - 1) ≤ nmin) :
    (1 + 1 / (3 * (nmin : ℝ))) ^ r ≤ 1 + 1 / 100000 := by
  have h50k : 50000 * r ≤ nmin := by
    by_cases hr15 : r ≤ 15
    · omega
    · have hind : ∀ m : ℕ, 15 ≤ m → 50000 * (m + 1) ≤ 3 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm15 : 15 ≤ m
          · have hih := ih hm15
            rw [pow_succ']
            omega
          · have hm_eq : m = 14 := by omega
            subst hm_eq
            decide
      have h1 := hind (r - 1) (by omega)
      have hr_eq : (r - 1) + 1 = r := by omega
      rw [hr_eq] at h1
      omega
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) := by positivity
  have h1 : (1 + 1 / (3 * (nmin : ℝ))) ^ r ≤ Real.exp ((r : ℝ) / (3 * (nmin : ℝ))) := by
    calc
      (1 + 1 / (3 * (nmin : ℝ))) ^ r ≤ (Real.exp (1 / (3 * (nmin : ℝ)))) ^ r :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (3 * (nmin : ℝ)))]) r
      _ = Real.exp ((r : ℝ) * (1 / (3 * (nmin : ℝ)))) := (Real.exp_nat_mul _ r).symm
      _ = Real.exp ((r : ℝ) / (3 * (nmin : ℝ))) := by ring_nf
  have hfrac : (r : ℝ) / (3 * (nmin : ℝ)) ≤ 1 / 150000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hR : 50000 * (r : ℝ) ≤ (nmin : ℝ) := by exact_mod_cast h50k
    linarith
  have hexp_le : Real.exp (1 / 150000 : ℝ) ≤ 1 + 1 / 100000 := by
    have hneg : 1 - (1 / 150000 : ℝ) ≤ Real.exp (-(1 / 150000 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 150000 : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left hneg (le_of_lt (Real.exp_pos (1 / 150000 : ℝ)))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  exact le_trans h1 (le_trans (Real.exp_le_exp.mpr hfrac) hexp_le)

/-- **Syracuse-to-Multiplicative-Strip Reduction**:
for ANY primitive nontrivial odd Syracuse `k`-cycle with `nmax ≤ C * nmin`, `C ≤ 7 / 3`, and
`C * (1 + 1 / 100000) < C'`, choosing `r := Nat.find (1 ≤ r ∧ nmax - nmin < 2 * 3^r)` gives
`1 ≤ r`, `3^(r - 1) ≤ nmin`, `3^r ≤ 2 * nmin`, and `k ≤ (validStripWords C' r).card`! -/
theorem syracuse_cycle_period_le_validStripWords {n₀ k : ℕ} {C C' : ℝ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hC_le : C ≤ 7 / 3)
    (hamp : (syrCycleMax n₀ k : ℝ) ≤ C * (syrCycleMin n₀ k : ℝ))
    (hCC' : C * (1 + 1 / 100000 : ℝ) < C') :
    ∃ r : ℕ, 1 ≤ r ∧ 3 ^ (r - 1) ≤ syrCycleMin n₀ k ∧ 3 ^ r ≤ 2 * syrCycleMin n₀ k ∧
      k ≤ (validStripWords C' r).card := by
  set nmin := syrCycleMin n₀ k
  set nmax := syrCycleMax n₀ k
  have hnmin917 : 917505 ≤ nmin := syrCycleMin_ge_917505_strip hn hodd hk hcyc
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) := by positivity
  have hmin_all : ∀ j, nmin ≤ syracuseIter j n₀ := fun j => by
    rw [← syracuseIter_mod_period_strip hcyc j]; exact syrCycleMin_le (Nat.mod_lt j hk)
  have hmax_all : ∀ j, syracuseIter j n₀ ≤ nmax := fun j => by
    rw [← syracuseIter_mod_period_strip hcyc j]; exact le_syrCycleMax (Nat.mod_lt j hk)
  have hnmax_le_73 : 3 * nmax ≤ 7 * nmin := by
    have hR : (nmax : ℝ) ≤ (7 / 3 : ℝ) * (nmin : ℝ) := by nlinarith
    have h3R : (3 * (nmax : ℝ)) ≤ 7 * (nmin : ℝ) := by linarith
    exact_mod_cast h3R
  have h12 : ∀ j, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = 2 := by
    intro j
    have hv1 : 1 ≤ syracuseVal (syracuseIter j n₀) :=
      syracuseVal_pos (Nat.odd_iff.mp (syracuseIter_odd hodd j))
    by_contra hnot
    have hv3 : 3 ≤ syracuseVal (syracuseIter j n₀) := by omega
    have hpow8 : 8 ≤ 2 ^ syracuseVal (syracuseIter j n₀) :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hv3)
    have hstep := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
    rw [← syracuseIter_succ'] at hstep
    have hlo := Nat.mul_le_mul hpow8 (hmin_all (j + 1))
    have hhi := hmax_all j
    omega
  have hex_r : ∃ r : ℕ, 1 ≤ r ∧ nmax - nmin < 2 * 3 ^ r := by
    refine ⟨nmax, ?_, ?_⟩
    · have : nmin ≤ nmax := le_trans (hmin_all 0) (hmax_all 0)
      omega
    · have := Nat.lt_pow_self (a := 3) (n := nmax) (by decide); omega
  set r := Nat.find hex_r
  have hr_spec : 1 ≤ r ∧ nmax - nmin < 2 * 3 ^ r := Nat.find_spec hex_r
  have h3r_prev : 3 ^ (r - 1) ≤ nmin := by
    by_cases hr1 : r = 1
    · rw [hr1]; simp; omega
    · have hnot := Nat.find_min hex_r (show r - 1 < r by omega)
      push Not at hnot
      have hge : 2 * 3 ^ (r - 1) ≤ nmax - nmin := hnot (by omega)
      omega
  have h3r_le : 3 ^ r ≤ 2 * nmin := by
    by_cases hr1 : r = 1
    · rw [hr1, pow_one]; omega
    · have hnot := Nat.find_min hex_r (show r - 1 < r by omega)
      push Not at hnot
      have hge : 2 * 3 ^ (r - 1) ≤ nmax - nmin := hnot (by omega)
      have hpow : 3 ^ r = 3 * 3 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      omega
  have herr := syracuse_error_pow_le hnmin917 h3r_prev
  have hk_le_fc := syracuse_cycle_period_le_factorCount (r := r) hodd hk hcyc hprim
    (fun j _ => hmin_all j) (fun j _ => hmax_all j) hr_spec.2
  have hsub : (Finset.range k).image (fun j => syrValWord n₀ r j) ⊆ validStripWords C' r := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
    have hw12 : syrValWord n₀ r j ∈ all12Words r := by
      refine (mem_all12Words_iff r _).mpr ⟨by simp [syrValWord], fun a ha => ?_⟩
      simp only [syrValWord, List.mem_ofFn] at ha
      rcases ha with ⟨i, rfl⟩
      exact h12 (j + i.val)
    have horbit : ∀ t ≤ r,
        multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) ≤ (syracuseIter (j + t) n₀ : ℝ) ∧
        (syracuseIter (j + t) n₀ : ℝ) ≤
          multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) *
            (1 + 1 / (3 * (nmin : ℝ))) ^ t := by
      intro t
      induction t with
      | zero => intro _; simp [multWalk]
      | succ t ih =>
        intro ht
        rcases ih (by omega) with ⟨hlo, hhi⟩
        set a := syracuseVal (syracuseIter (j + t) n₀)
        have htake : (syrValWord n₀ r j).take (t + 1) = (syrValWord n₀ r j).take t ++ [a] := by
          have hlen : (syrValWord n₀ r j).length = r := by simp [syrValWord]
          rw [List.take_succ_eq_append_getElem (by omega)]
          congr 2
          simp [syrValWord, a]
        rw [htake, multWalk_append]
        simp only [multWalk]
        have hstep_eq : (syracuseIter (j + (t + 1)) n₀ : ℝ) =
            multFactor a * (syracuseIter (j + t) n₀ : ℝ) *
              (1 + 1 / (3 * (syracuseIter (j + t) n₀ : ℝ))) := by
          have hnat := syracuseVal_mul_syracuseStep (syracuseIter (j + t) n₀)
          rw [← syracuseIter_succ', show j + t + 1 = j + (t + 1) by omega] at hnat
          have hR : (2 : ℝ) ^ a * (syracuseIter (j + (t + 1)) n₀ : ℝ) =
              3 * (syracuseIter (j + t) n₀ : ℝ) + 1 := by exact_mod_cast hnat
          have h2a_ne : (2 : ℝ) ^ a ≠ 0 := by positivity
          have hy_pos : (0 : ℝ) < (syracuseIter (j + t) n₀ : ℝ) :=
            lt_of_lt_of_le hnmin_pos (by exact_mod_cast hmin_all (j + t))
          have hy_ne : (syracuseIter (j + t) n₀ : ℝ) ≠ 0 := ne_of_gt hy_pos
          unfold multFactor
          field_simp [h2a_ne, hy_ne]
          linarith
        have hy_pos : (0 : ℝ) < (syracuseIter (j + t) n₀ : ℝ) :=
          lt_of_lt_of_le hnmin_pos (by exact_mod_cast hmin_all (j + t))
        have hfac_lo : (1 : ℝ) ≤ 1 + 1 / (3 * (syracuseIter (j + t) n₀ : ℝ)) := by
          have : (0 : ℝ) < 1 / (3 * (syracuseIter (j + t) n₀ : ℝ)) := by positivity
          linarith
        have hfac_hi : 1 + 1 / (3 * (syracuseIter (j + t) n₀ : ℝ)) ≤ 1 + 1 / (3 * (nmin : ℝ)) := by
          have hge : (nmin : ℝ) ≤ (syracuseIter (j + t) n₀ : ℝ) := by exact_mod_cast hmin_all (j + t)
          have hdiv : 1 / (3 * (syracuseIter (j + t) n₀ : ℝ)) ≤ 1 / (3 * (nmin : ℝ)) :=
            one_div_le_one_div_of_le (show (0 : ℝ) < 3 * (nmin : ℝ) by positivity) (by linarith)
          linarith
        have hmf_pos : 0 < multFactor a := multFactor_pos a
        have hyj_pos : (0 : ℝ) < (syracuseIter j n₀ : ℝ) :=
          lt_of_lt_of_le hnmin_pos (by exact_mod_cast hmin_all j)
        have hmw_pos : 0 < multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) :=
          multWalk_pos _ hyj_pos
        rw [hstep_eq]
        constructor
        · calc
            multFactor a * multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ)
                ≤ multFactor a * (syracuseIter (j + t) n₀ : ℝ) :=
                  mul_le_mul_of_nonneg_left hlo (le_of_lt hmf_pos)
            _ = multFactor a * (syracuseIter (j + t) n₀ : ℝ) * 1 := (mul_one _).symm
            _ ≤ multFactor a * (syracuseIter (j + t) n₀ : ℝ) *
                  (1 + 1 / (3 * (syracuseIter (j + t) n₀ : ℝ))) :=
                  mul_le_mul_of_nonneg_left hfac_lo (by positivity)
        · calc
            multFactor a * (syracuseIter (j + t) n₀ : ℝ) *
                (1 + 1 / (3 * (syracuseIter (j + t) n₀ : ℝ)))
                ≤ multFactor a * (multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) *
                    (1 + 1 / (3 * (nmin : ℝ))) ^ t) * (1 + 1 / (3 * (nmin : ℝ))) := by
                  have h1 := mul_le_mul_of_nonneg_left hhi (le_of_lt hmf_pos)
                  exact mul_le_mul h1 hfac_hi (by positivity) (by positivity)
            _ = multFactor a * multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) *
                  (1 + 1 / (3 * (nmin : ℝ))) ^ (t + 1) := by rw [pow_succ]; ring
    refine Finset.mem_filter.mpr ⟨hw12, ?_⟩
    set γ : ℝ := (1 + 1 / (3 * (nmin : ℝ))) ^ r
    refine ⟨((syracuseIter j n₀ : ℝ) / (nmin : ℝ)) * γ, fun t ht => ?_⟩
    have hwalk_eq :
        multWalk ((syrValWord n₀ r j).take t) (((syracuseIter j n₀ : ℝ) / (nmin : ℝ)) * γ) =
          (multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) / (nmin : ℝ)) * γ := by
      have hre : ((syracuseIter j n₀ : ℝ) / (nmin : ℝ)) * γ =
          (γ / (nmin : ℝ)) * (syracuseIter j n₀ : ℝ) := by ring
      rw [hre, multWalk_mul]; ring
    rw [hwalk_eq]
    rcases horbit t ht with ⟨hlo, hhi⟩
    have hbase_ge1 : (1 : ℝ) ≤ 1 + 1 / (3 * (nmin : ℝ)) := by
      have : (0 : ℝ) < 1 / (3 * (nmin : ℝ)) := by positivity
      linarith
    have hγ_ge : (1 + 1 / (3 * (nmin : ℝ))) ^ t ≤ γ := pow_le_pow_right₀ hbase_ge1 ht
    have hyt_ge : (nmin : ℝ) ≤ (syracuseIter (j + t) n₀ : ℝ) := by exact_mod_cast hmin_all (j + t)
    have hyt_le : (syracuseIter (j + t) n₀ : ℝ) ≤ (nmax : ℝ) := by exact_mod_cast hmax_all (j + t)
    have hyj_pos : (0 : ℝ) < (syracuseIter j n₀ : ℝ) :=
      lt_of_lt_of_le hnmin_pos (by exact_mod_cast hmin_all j)
    constructor
    · rw [div_mul_eq_mul_div, one_le_div hnmin_pos]
      have hmw_nn : 0 ≤ multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) :=
        le_of_lt (multWalk_pos _ hyj_pos)
      exact le_trans hyt_ge (le_trans hhi (mul_le_mul_of_nonneg_left hγ_ge hmw_nn))
    · have h1 : multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) / (nmin : ℝ) ≤ C := by
        rw [div_le_iff₀ hnmin_pos]
        exact le_trans hlo (le_trans hyt_le hamp)
      have hC_nn : 0 ≤ C := by
        have hpos : (0 : ℝ) < (nmax : ℝ) :=
          lt_of_lt_of_le hnmin_pos (by exact_mod_cast le_trans (hmin_all 0) (hmax_all 0))
        nlinarith
      calc
        (multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) / (nmin : ℝ)) * γ
            ≤ C * (1 + 1 / 100000 : ℝ) := mul_le_mul h1 herr (by positivity) hC_nn
        _ < C' := hCC'
  exact ⟨r, hr_spec.1, h3r_prev, h3r_le, le_trans hk_le_fc (Finset.card_le_card hsub)⟩

/-- Elementary `(r + 1)` absorption lemma: for `1 < q` and `a > 0` with `a ≤ Real.log q`,
`((r + 1 : ℕ) : ℝ) ≤ (q / ((65 / 24) * a)) * q ^ r` for all `r : ℕ`. -/
private theorem nat_succ_le_const_mul_pow {q a : ℝ} (hq : 1 < q) (ha_pos : 0 < a)
    (ha_le : a ≤ Real.log q) (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) ≤ (q / ((65 / 24 : ℝ) * a)) * q ^ r := by
  have hq_pos : 0 < q := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq
  have hexp1 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum; linarith
  have h1 : Real.log q * ((r + 1 : ℕ) : ℝ) ≤ Real.exp (Real.log q * ((r + 1 : ℕ) : ℝ) - 1) := by
    linarith [Real.add_one_le_exp (Real.log q * ((r + 1 : ℕ) : ℝ) - 1)]
  have h2 : Real.exp (Real.log q * ((r + 1 : ℕ) : ℝ) - 1) = (q / Real.exp 1) * q ^ r := by
    have harg : Real.log q * ((r + 1 : ℕ) : ℝ) - 1 = (Real.log q - 1) + (r : ℝ) * Real.log q := by
      push_cast; ring
    rw [harg, Real.exp_add, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hq_pos]
  have h3 : ((r + 1 : ℕ) : ℝ) ≤ (q / (Real.exp 1 * Real.log q)) * q ^ r := by
    rw [h2] at h1
    have hdiv := (le_div_iff₀' hlogq_pos).mpr h1
    have hrew : ((q / Real.exp 1) * q ^ r) / Real.log q = (q / (Real.exp 1 * Real.log q)) * q ^ r := by
      field_simp [ne_of_gt (Real.exp_pos 1), ne_of_gt hlogq_pos]
    rwa [hrew] at hdiv
  have h4 : q / (Real.exp 1 * Real.log q) ≤ q / ((65 / 24 : ℝ) * a) := by
    apply div_le_div_of_nonneg_left (le_of_lt hq_pos) (by positivity)
    exact mul_le_mul hexp1 ha_le (le_of_lt ha_pos) (le_of_lt (Real.exp_pos 1))
  exact le_trans h3 (mul_le_mul_of_nonneg_right h4 (by positivity))

end StripEngine

/-!
## 2. Plateau I — 17-Cell Closed-Form Certificate for `C = 421 / 200 = 2.105`
-/

section Strip2105

private def p17Q (i : Fin 18) : ℚ :=
  match i.val with
  | 0  => 1
  | 1  => 256 / 243
  | 2  => 5120 / 4617
  | 3  => 32 / 27
  | 4  => 640 / 513
  | 5  => 8192 / 6561
  | 6  => 163840 / 124659
  | 7  => 4 / 3
  | 8  => 80 / 57
  | 9  => 1024 / 729
  | 10 => 20480 / 13851
  | 11 => 128 / 81
  | 12 => 2560 / 1539
  | 13 => 16 / 9
  | 14 => 320 / 171
  | 15 => 4096 / 2187
  | 16 => 81920 / 41553
  | _  => 40 / 19

private def d17Exp (i : Fin 17) : ℕ :=
  match i.val with
  | 0  => 11 | 1  => 4  | 2  => 9  | 3  => 2
  | 4  => 14 | 5  => 7  | 6  => 12 | 7  => 0
  | 8  => 12 | 9  => 5  | 10 => 10 | 11 => 3
  | 12 => 8  | 13 => 1  | 14 => 13 | 15 => 6
  | _  => 11

private def u17Range (i : Fin 17) : Option (Fin 17 × Fin 17) :=
  match i.val with
  | 0 => some (10, 10) | 1 => some (11, 11) | 2 => some (12, 12) | 3 => some (13, 13)
  | 4 => some (14, 14) | 5 => some (15, 15) | 6 => some (16, 16) | 7 => some (16, 16)
  | _ => none

private def d17Range (i : Fin 17) : Option (Fin 17 × Fin 17) :=
  match i.val with
  | 7  => some (0, 0)   | 8  => some (0, 0)   | 9  => some (1, 1)  | 10 => some (2, 2)
  | 11 => some (3, 3)   | 12 => some (4, 6)   | 13 => some (7, 7)  | 14 => some (8, 8)
  | 15 => some (9, 9)   | 16 => some (10, 10)
  | _  => none

private theorem p17Q_step : ∀ i : Fin 17, p17Q i.castSucc < p17Q i.succ := by
  intro i; fin_cases i <;> norm_num [p17Q]

private theorem u17_none : ∀ i : Fin 17, u17Range i = none → (40 / 19 : ℚ) ≤ (3 / 2 : ℚ) * p17Q i.castSucc := by
  intro i h; fin_cases i <;> simp [u17Range] at h <;> norm_num [p17Q]

private theorem u17_some : ∀ (i lo hi : Fin 17), u17Range i = some (lo, hi) →
    p17Q lo.castSucc ≤ (3 / 2 : ℚ) * p17Q i.castSucc ∧
    ((40 / 19 : ℚ) ≤ p17Q hi.succ ∨ (3 / 2 : ℚ) * p17Q i.succ ≤ p17Q hi.succ) := by
  intro i lo hi h; fin_cases i <;> simp [u17Range] at h <;> rcases h with ⟨rfl, rfl⟩ <;> norm_num [p17Q]

private theorem d17_none : ∀ i : Fin 17, d17Range i = none → (3 / 4 : ℚ) * p17Q i.succ ≤ 1 := by
  intro i h; fin_cases i <;> simp [d17Range] at h <;> norm_num [p17Q]

private theorem d17_some : ∀ (i lo hi : Fin 17), d17Range i = some (lo, hi) →
    (p17Q lo.castSucc ≤ 1 ∨ p17Q lo.castSucc ≤ (3 / 4 : ℚ) * p17Q i.castSucc) ∧
    (3 / 4 : ℚ) * p17Q i.succ ≤ p17Q hi.succ := by
  intro i lo hi h; fin_cases i <;> simp [d17Range] at h <;> rcases h with ⟨rfl, rfl⟩ <;> norm_num [p17Q]

private theorem u17_single : ∀ (i lo hi : Fin 17), u17Range i = some (lo, hi) → lo = hi := by
  intro i lo hi h; fin_cases i <;> simp [u17Range] at h <;> rcases h with ⟨rfl, rfl⟩ <;> rfl

private theorem d17_check : ∀ (i lo hi : Fin 17), d17Range i = some (lo, hi) →
    lo = hi ∨ (i = 12 ∧ lo = 4 ∧ hi = 6) := by
  intro i lo hi h; fin_cases i <;> simp [d17Range] at h <;> rcases h with ⟨rfl, rfl⟩ <;> decide

private theorem both17_only7 : ∀ i : Fin 17, (u17Range i).isSome → (d17Range i).isSome → i = 7 := by
  decide

private theorem u17_exp_step : ∀ (i lo hi : Fin 17), u17Range i = some (lo, hi) →
    14 - d17Exp lo ≤ (14 - d17Exp i) + 1 := by
  intro i lo hi h; fin_cases i <;> simp [u17Range] at h <;> rcases h with ⟨rfl, rfl⟩ <;> decide

private theorem d17_exp_step : ∀ (i lo hi : Fin 17), d17Range i = some (lo, hi) →
    (lo = hi → 14 - d17Exp lo ≤ (14 - d17Exp i) + 1) ∧
    (lo ≠ hi → 7 ≤ (14 - d17Exp i) + 1) := by
  intro i lo hi h; fin_cases i <;> simp [d17Range] at h <;> rcases h with ⟨rfl, rfl⟩ <;> decide

private theorem validStripWords_40_19_card_le (r : ℕ) :
    ((validStripWords (40 / 19 : ℝ) r).card : ℝ) ≤
      ((r + 1 : ℕ) : ℝ) * (3 / 2 : ℝ) * (53 / 50 : ℝ) ^ r := by
  let ρ : ℝ := 53 / 50
  have hρ_ge1 : (1 : ℝ) ≤ ρ := by norm_num [ρ]
  have hρ_pos : 0 < ρ := by linarith
  have hρ12 : (2 : ℝ) ≤ ρ ^ 12 := by dsimp only [ρ]; norm_num
  have hρ6 : ρ ^ 6 ≤ 3 / 2 := by dsimp only [ρ]; norm_num
  let v : Fin 17 → ℝ := fun i => ρ ^ (14 - d17Exp i)
  let uVal : Fin 17 → ℝ := fun i =>
    match u17Range i with
    | none => 0
    | some (lo, _) => v lo
  let dVal : Fin 17 → ℝ := fun i =>
    match d17Range i with
    | none => 0
    | some (lo, hi) => if lo = hi then v lo else ρ ^ 7
  have hv1 : ∀ i : Fin 17, 1 ≤ v i := fun i => one_le_pow₀ hρ_ge1
  have hu_val : ∀ (i lo hi j : Fin 17), u17Range i = some (lo, hi) →
      lo.val ≤ j.val → j.val ≤ hi.val → v j ≤ uVal i := by
    intro i lo hi j huR h1 h2
    have hs := u17_single i lo hi huR
    subst hs
    have hj : j = lo := Fin.ext (le_antisymm h2 h1)
    subst hj
    dsimp only [uVal]; rw [huR]
  have hd_val : ∀ (i lo hi k : Fin 17), d17Range i = some (lo, hi) →
      lo.val ≤ k.val → k.val ≤ hi.val → v k ≤ dVal i := by
    intro i lo hi k hdR h1 h2
    dsimp only [dVal]; rw [hdR]
    rcases d17_check i lo hi hdR with rfl | ⟨rfl, rfl, rfl⟩
    · have hk : k = lo := Fin.ext (le_antisymm h2 h1)
      subst hk; simp
    · simp only [show (4 : Fin 17) ≠ (6 : Fin 17) by decide, ↓reduceIte]
      have hle7 : ∀ k : Fin 17, 4 ≤ k.val → k.val ≤ 6 → 14 - d17Exp k ≤ 7 := by decide
      exact pow_le_pow_right₀ hρ_ge1 (hle7 k h1 h2)
  have hstep_both : ∀ i : Fin 17, (u17Range i).isSome → (d17Range i).isSome →
      uVal i + dVal i ≤ ρ * v i := by
    intro i hu hd
    have hi7 : i = 7 := both17_only7 i hu hd
    subst hi7
    change ρ ^ (14 - d17Exp 16) + (if (0 : Fin 17) = 0 then ρ ^ (14 - d17Exp 0) else ρ ^ 7) ≤
      ρ * ρ ^ (14 - d17Exp 7)
    have h16 : 14 - d17Exp 16 = 3 := by decide
    have h0 : 14 - d17Exp 0 = 3 := by decide
    have h7 : 14 - d17Exp 7 = 14 := by decide
    simp only [↓reduceIte, h16, h0, h7]
    have hpow : ρ * ρ ^ 14 = ρ ^ 12 * ρ ^ 3 := by ring
    rw [hpow]
    nlinarith [pow_nonneg (le_of_lt hρ_pos) 3]
  have hstep_u : ∀ i : Fin 17, (u17Range i).isSome → uVal i ≤ ρ * v i := by
    intro i hu
    dsimp only [uVal]
    cases huR : u17Range i with
    | none => simp [huR] at hu
    | some p_uh =>
      rcases p_uh with ⟨lo, hi⟩
      have he := u17_exp_step i lo hi huR
      dsimp only [v]
      calc
        ρ ^ (14 - d17Exp lo) ≤ ρ ^ ((14 - d17Exp i) + 1) := pow_le_pow_right₀ hρ_ge1 he
        _ = ρ * ρ ^ (14 - d17Exp i) := by rw [pow_succ']
  have hstep_d : ∀ i : Fin 17, (d17Range i).isSome → dVal i ≤ ρ * v i := by
    intro i hd
    dsimp only [dVal]
    cases hdR : d17Range i with
    | none => simp [hdR] at hd
    | some p_dh =>
      rcases p_dh with ⟨lo, hi⟩
      have he := d17_exp_step i lo hi hdR
      dsimp only [v]
      by_cases hEq : lo = hi
      · subst hEq
        simp only [↓reduceIte]
        calc
          ρ ^ (14 - d17Exp lo) ≤ ρ ^ ((14 - d17Exp i) + 1) := pow_le_pow_right₀ hρ_ge1 (he.1 rfl)
          _ = ρ * ρ ^ (14 - d17Exp i) := by rw [pow_succ']
      · simp only [hEq, ↓reduceIte]
        calc
          ρ ^ 7 ≤ ρ ^ ((14 - d17Exp i) + 1) := pow_le_pow_right₀ hρ_ge1 (he.2 hEq)
          _ = ρ * ρ ^ (14 - d17Exp i) := by rw [pow_succ']
  have hsuper := superharmonic_of_cell_ranges p17Q v (40 / 19 : ℚ) (40 / 19 : ℝ) ρ (by norm_num)
    rfl rfl p17Q_step u17Range d17Range uVal dVal u17_none u17_some d17_none d17_some
    hu_val hd_val hstep_both hstep_u hstep_d
  have hmain := validStripWords_card_le (M := 17) (by decide)
    (p := fun idx => (p17Q idx : ℝ)) (v := v) (C' := (40 / 19 : ℝ)) (ρ := ρ)
    (by simp [p17Q]) (by simp [p17Q]) (fun i => Rat.cast_lt.mpr (p17Q_step i))
    hρ_pos hv1 hsuper (i₁ := 10)
    (by norm_num [p17Q]) (by norm_num [p17Q])
    (by
      change ρ ≤ ρ ^ (14 - d17Exp 10)
      have : 14 - d17Exp 10 = 4 := by decide
      rw [this]
      exact le_trans (by rw [pow_one]) (pow_le_pow_right₀ hρ_ge1 (by decide)))
    r
  have hvprod : v ⟨0, by decide⟩ * (v 10 / ρ) ≤ 3 / 2 := by
    change ρ ^ (14 - d17Exp ⟨0, by decide⟩) * (ρ ^ (14 - d17Exp 10) / ρ) ≤ 3 / 2
    have h0 : 14 - d17Exp ⟨0, by decide⟩ = 3 := by decide
    have h10 : 14 - d17Exp 10 = 4 := by decide
    rw [h0, h10]
    have hrew : ρ ^ 3 * (ρ ^ 4 / ρ) = ρ ^ 6 := by field_simp [ne_of_gt hρ_pos]
    rw [hrew]; exact hρ6
  calc
    ((validStripWords (40 / 19 : ℝ) r).card : ℝ)
        ≤ ((r + 1 : ℕ) : ℝ) * (v ⟨0, by decide⟩ * (v 10 / ρ)) * ρ ^ r := hmain
    _ ≤ ((r + 1 : ℕ) : ℝ) * (3 / 2 : ℝ) * ρ ^ r := by
          have := mul_le_mul_of_nonneg_left hvprod (Nat.cast_nonneg (r + 1))
          exact mul_le_mul_of_nonneg_right this (by positivity)

/-- **Plateau I Exact Multiplicative-Strip Bound (`C = 421 / 200 = 2.105`)**:
every primitive nontrivial odd Syracuse cycle with `200 * syrCycleMax n₀ k ≤ 421 * syrCycleMin n₀ k`
has `r ≥ 1` with `3^(r - 1) ≤ nmin`, `3^r ≤ 2 * nmin`, and
`(k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (3 / 2 : ℝ) * (53 / 50 : ℝ) ^ r`. -/
theorem syracuse_cycle_strip_2105_exact {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hamp : 200 * syrCycleMax n₀ k ≤ 421 * syrCycleMin n₀ k) :
    ∃ r : ℕ, 1 ≤ r ∧ 3 ^ (r - 1) ≤ syrCycleMin n₀ k ∧ 3 ^ r ≤ 2 * syrCycleMin n₀ k ∧
      (k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (3 / 2 : ℝ) * (53 / 50 : ℝ) ^ r := by
  have hampR : (syrCycleMax n₀ k : ℝ) ≤ (421 / 200 : ℝ) * (syrCycleMin n₀ k : ℝ) := by
    have hR : 200 * (syrCycleMax n₀ k : ℝ) ≤ 421 * (syrCycleMin n₀ k : ℝ) := by exact_mod_cast hamp
    linarith
  obtain ⟨r, hr1, h3prev, h3le, hk_le⟩ := syracuse_cycle_period_le_validStripWords
    (C := 421 / 200) (C' := 40 / 19) hn hodd hk hcyc hprim (by norm_num) hampR (by norm_num)
  refine ⟨r, hr1, h3prev, h3le, ?_⟩
  exact le_trans (by exact_mod_cast hk_le) (validStripWords_40_19_card_le r)

/-- **Plateau I Drop-In Period Law (`C = 421 / 200 = 2.105` — Beats Level-2 `2.10` with Level-3's Exponent!)**:
every primitive nontrivial odd Syracuse cycle with `200 * syrCycleMax n₀ k ≤ 421 * syrCycleMin n₀ k`
satisfies `(k : ℝ) ≤ 70 * (syrCycleMin n₀ k : ℝ) ^ (Real.log (107 / 100) / Real.log 3)`! -/
theorem syracuse_cycle_strip_2105_period_le {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hamp : 200 * syrCycleMax n₀ k ≤ 421 * syrCycleMin n₀ k) :
    (k : ℝ) ≤ 70 * (syrCycleMin n₀ k : ℝ) ^ (Real.log ((107 : ℝ) / 100) / Real.log 3) := by
  set nmin := syrCycleMin n₀ k
  obtain ⟨r, _, _, h3le, hk_le⟩ := syracuse_cycle_strip_2105_exact hn hodd hk hcyc hprim hamp
  have hlog_q : (1 / 107 : ℝ) ≤ Real.log ((107 : ℝ) / 106) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 106 / 107)
    rw [show Real.log ((106 : ℝ) / 107) = -Real.log ((107 : ℝ) / 106) by rw [← Real.log_inv]; norm_num] at h
    linarith
  have hsucc := nat_succ_le_const_mul_pow (q := 107 / 106) (a := 1 / 107) (by norm_num) (by norm_num) hlog_q r
  have hconst40 : ((107 / 106 : ℝ) / ((65 / 24 : ℝ) * (1 / 107 : ℝ))) ≤ 40 := by norm_num
  have hk_60 : (k : ℝ) ≤ 60 * ((107 / 100 : ℝ) ^ r) := by
    have hr_le : ((r + 1 : ℕ) : ℝ) ≤ 40 * (107 / 106 : ℝ) ^ r :=
      le_trans hsucc (mul_le_mul_of_nonneg_right hconst40 (by positivity))
    calc
      (k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (3 / 2 : ℝ) * (53 / 50 : ℝ) ^ r := hk_le
      _ ≤ (40 * (107 / 106 : ℝ) ^ r) * (3 / 2 : ℝ) * (53 / 50 : ℝ) ^ r := by
            have := mul_le_mul_of_nonneg_right hr_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
            exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = 60 * ((107 / 106 : ℝ) * (53 / 50 : ℝ)) ^ r := by rw [mul_pow]; ring
      _ = 60 * ((107 / 100 : ℝ) ^ r) := by congr 2; norm_num
  have h107_eq : ((107 / 100 : ℝ) ^ r) =
      ((3 : ℝ) ^ r) ^ (Real.log ((107 : ℝ) / 100) / Real.log 3) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 107 / 100),
      Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ r), Real.log_pow]
    congr 1; field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
  have h3r_R : (3 : ℝ) ^ r ≤ 2 * (nmin : ℝ) := by exact_mod_cast h3le
  have hpow_le : ((107 / 100 : ℝ) ^ r) ≤
      (2 * (nmin : ℝ)) ^ (Real.log ((107 : ℝ) / 100) / Real.log 3) := by
    rw [h107_eq]
    exact Real.rpow_le_rpow (by positivity) h3r_R
      (div_nonneg (Real.log_nonneg (by norm_num)) (le_of_lt (Real.log_pos (by norm_num))))
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow_le
  have h2exp : (2 : ℝ) ^ (Real.log ((107 : ℝ) / 100) / Real.log 3) ≤ 7 / 6 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog76 : (1 / 7 : ℝ) ≤ Real.log ((7 : ℝ) / 6) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 7)
      rw [show Real.log ((6 : ℝ) / 7) = -Real.log ((7 : ℝ) / 6) by rw [← Real.log_inv]; norm_num] at h
      linarith
    have hlog2_le : Real.log 2 < 7 / 10 := by
      have h := log2_lt_hi; unfold log2NumHi at h; norm_num at h; linarith
    have hlog3_ge : (1 : ℝ) < Real.log 3 := by
      have h := log3_gt_lo; unfold log3NumLo at h; norm_num at h; linarith
    have h1 : Real.log ((107 : ℝ) / 100) ≤ 7 / 100 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 107 / 100)]
    have h2 : Real.log 2 * Real.log ((107 : ℝ) / 100) ≤ (7 / 10 : ℝ) * (7 / 100) :=
      mul_le_mul (le_of_lt hlog2_le) h1 (Real.log_nonneg (by norm_num)) (by norm_num)
    have h3 : Real.log 2 * (Real.log ((107 : ℝ) / 100) / Real.log 3) ≤ Real.log ((7 : ℝ) / 6) := by
      have hdiv : Real.log 2 * (Real.log ((107 : ℝ) / 100) / Real.log 3) ≤ 1 / 7 := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        linarith
      linarith
    have := Real.exp_le_exp.mpr h3
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 7 / 6)] at this
  calc
    (k : ℝ) ≤ 60 * ((107 / 100 : ℝ) ^ r) := hk_60
    _ ≤ 60 * ((2 : ℝ) ^ (Real.log ((107 : ℝ) / 100) / Real.log 3) *
          (nmin : ℝ) ^ (Real.log ((107 : ℝ) / 100) / Real.log 3)) :=
          mul_le_mul_of_nonneg_left hpow_le (by norm_num)
    _ ≤ 60 * ((7 / 6 : ℝ) * (nmin : ℝ) ^ (Real.log ((107 : ℝ) / 100) / Real.log 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2exp (Real.rpow_nonneg (Nat.cast_nonneg nmin) _)) (by norm_num)
    _ = 70 * (nmin : ℝ) ^ (Real.log ((107 : ℝ) / 100) / Real.log 3) := by ring

end Strip2105

/-!
## 3. Plateau II — 32-Cell Closed-Form Certificate for `C = 427 / 200 = 2.135 < 2187 / 1024`
-/

section Strip2135

private def p32Q (i : Fin 33) : ℚ :=
  match i.val with
  | 0  => 1
  | 1  => 15309 / 15104
  | 2  => 256 / 243
  | 3  => 63 / 59
  | 4  => 65536 / 59049
  | 5  => 9 / 8
  | 6  => 137781 / 120832
  | 7  => 32 / 27
  | 8  => 567 / 472
  | 9  => 8192 / 6561
  | 10 => 81 / 64
  | 11 => 1240029 / 966656
  | 12 => 4 / 3
  | 13 => 5103 / 3776
  | 14 => 1024 / 729
  | 15 => 84 / 59
  | 16 => 262144 / 177147
  | 17 => 3 / 2
  | 18 => 45927 / 30208
  | 19 => 128 / 81
  | 20 => 189 / 118
  | 21 => 32768 / 19683
  | 22 => 27 / 16
  | 23 => 413343 / 241664
  | 24 => 16 / 9
  | 25 => 1701 / 944
  | 26 => 4096 / 2187
  | 27 => 243 / 128
  | 28 => 3720087 / 1933312
  | 29 => 2
  | 30 => 15309 / 7552
  | 31 => 512 / 243
  | _  => 126 / 59

private def a32Exp (i : Fin 32) : ℕ :=
  match i.val with
  | 0  => 0 | 1  => 2 | 2  => 1 | 3  => 0
  | 4  => 2 | 5  => 0 | 6  => 2 | 7  => 1
  | 8  => 0 | 9  => 2 | 10 => 0 | 11 => 2
  | 12 => 1 | 13 => 0 | 14 => 2 | 15 => 0
  | 16 => 2 | 17 => 0 | 18 => 2 | 19 => 1
  | 20 => 0 | 21 => 2 | 22 => 0 | 23 => 2
  | 24 => 1 | 25 => 0 | 26 => 2 | 27 => 0
  | 28 => 2 | 29 => 0 | 30 => 2 | _  => 1

private def b32Exp (i : Fin 32) : ℕ :=
  match i.val with
  | 0  => 18 | 1  => 1  | 2  => 13 | 3  => 25
  | 4  => 8  | 5  => 20 | 6  => 3  | 7  => 15
  | 8  => 27 | 9  => 10 | 10 => 22 | 11 => 5
  | 12 => 17 | 13 => 29 | 14 => 12 | 15 => 24
  | 16 => 7  | 17 => 19 | 18 => 2  | 19 => 14
  | 20 => 26 | 21 => 9  | 22 => 21 | 23 => 4
  | 24 => 16 | 25 => 28 | 26 => 11 | 27 => 23
  | 28 => 6  | 29 => 18 | 30 => 1  | _  => 13

private def u32Range (i : Fin 32) : Option (Fin 32 × Fin 32) :=
  match i.val with
  | 0  => some (17, 17) | 1  => some (18, 18) | 2  => some (19, 19)
  | 3  => some (20, 20) | 4  => some (21, 21) | 5  => some (22, 22)
  | 6  => some (23, 23) | 7  => some (24, 24) | 8  => some (25, 25)
  | 9  => some (26, 26) | 10 => some (27, 27) | 11 => some (28, 28)
  | 12 => some (29, 29) | 13 => some (30, 30) | 14 => some (31, 31)
  | _  => none

private def d32Range (i : Fin 32) : Option (Fin 32 × Fin 32) :=
  match i.val with
  | 12 => some (0, 0)   | 13 => some (1, 1)   | 14 => some (2, 2)
  | 15 => some (3, 3)   | 16 => some (4, 4)   | 17 => some (5, 5)
  | 18 => some (6, 6)   | 19 => some (7, 7)   | 20 => some (8, 8)
  | 21 => some (9, 9)   | 22 => some (10, 10) | 23 => some (11, 11)
  | 24 => some (12, 12) | 25 => some (13, 13) | 26 => some (14, 15)
  | 27 => some (15, 15) | 28 => some (15, 16) | 29 => some (17, 17)
  | 30 => some (18, 18) | 31 => some (19, 19)
  | _  => none

private theorem p32Q_step : ∀ i : Fin 32, p32Q i.castSucc < p32Q i.succ := by
  intro i; fin_cases i <;> norm_num [p32Q]

private theorem u32_none : ∀ i : Fin 32, u32Range i = none → (126 / 59 : ℚ) ≤ (3 / 2 : ℚ) * p32Q i.castSucc := by
  intro i h; fin_cases i <;> simp [u32Range] at h <;> norm_num [p32Q]

private theorem u32_some : ∀ (i lo hi : Fin 32), u32Range i = some (lo, hi) →
    p32Q lo.castSucc ≤ (3 / 2 : ℚ) * p32Q i.castSucc ∧
    ((126 / 59 : ℚ) ≤ p32Q hi.succ ∨ (3 / 2 : ℚ) * p32Q i.succ ≤ p32Q hi.succ) := by
  intro i lo hi h; fin_cases i <;> simp [u32Range] at h <;> rcases h with ⟨rfl, rfl⟩ <;> norm_num [p32Q]

private theorem d32_none : ∀ i : Fin 32, d32Range i = none → (3 / 4 : ℚ) * p32Q i.succ ≤ 1 := by
  intro i h; fin_cases i <;> simp [d32Range] at h <;> norm_num [p32Q]

private theorem d32_some : ∀ (i lo hi : Fin 32), d32Range i = some (lo, hi) →
    (p32Q lo.castSucc ≤ 1 ∨ p32Q lo.castSucc ≤ (3 / 4 : ℚ) * p32Q i.castSucc) ∧
    (3 / 4 : ℚ) * p32Q i.succ ≤ p32Q hi.succ := by
  intro i lo hi h; fin_cases i <;> simp [d32Range] at h <;> rcases h with ⟨rfl, rfl⟩ <;> norm_num [p32Q]

private theorem a32_b32_lb : ∀ i : Fin 32,
    (a32Exp i = 0 ∧ 18 ≤ b32Exp i) ∨
    (a32Exp i = 1 ∧ 13 ≤ b32Exp i) ∨
    (a32Exp i = 2 ∧ 1 ≤ b32Exp i) := by decide

private theorem u32_single : ∀ (i lo hi : Fin 32), u32Range i = some (lo, hi) → lo = hi := by
  intro i lo hi h; fin_cases i <;> simp [u32Range] at h <;> rcases h with ⟨rfl, rfl⟩ <;> rfl

private theorem d32_check : ∀ (i lo hi : Fin 32), d32Range i = some (lo, hi) →
    lo = hi ∨ (i = 26 ∧ lo = 14 ∧ hi = 15) ∨ (i = 28 ∧ lo = 15 ∧ hi = 16) := by
  intro i lo hi h; fin_cases i <;> simp [d32Range] at h <;> rcases h with ⟨rfl, rfl⟩ <;> decide

private theorem both32_only : ∀ i : Fin 32, (u32Range i).isSome → (d32Range i).isSome →
    i = 12 ∨ i = 13 ∨ i = 14 := by decide

private theorem u32_exp_step : ∀ (i lo hi : Fin 32), i ≠ 12 → i ≠ 13 → i ≠ 14 →
    u32Range i = some (lo, hi) → a32Exp lo = a32Exp i ∧ b32Exp lo = b32Exp i + 1 := by
  intro i lo hi h12 h13 h14 h
  fin_cases i <;> simp [u32Range] at h <;> first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h14 | (rcases h with ⟨rfl, rfl⟩; decide)

private theorem d32_exp_step : ∀ (i lo hi : Fin 32), i ≠ 12 → i ≠ 13 → i ≠ 14 →
    d32Range i = some (lo, hi) →
    let t := if lo = hi then lo else if i = 26 then 14 else 16
    a32Exp t = a32Exp i ∧ b32Exp t = b32Exp i + 1 := by
  intro i lo hi h12 h13 h14 h
  fin_cases i <;> simp [d32Range] at h <;> first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h14 | (rcases h with ⟨rfl, rfl⟩; decide)

private theorem validStripWords_126_59_card_le (r : ℕ) :
    ((validStripWords (126 / 59 : ℝ) r).card : ℝ) ≤
      ((r + 1 : ℕ) : ℝ) * 2 * (1343 / 1250 : ℝ) ^ r := by
  let ρ : ℝ := 1343 / 1250
  have hρ_ge1 : (1 : ℝ) ≤ ρ := by norm_num [ρ]
  have hρ_pos : 0 < ρ := by linarith
  have hρ18_pos : 0 < ρ ^ 18 := by positivity
  have hρ5 : ρ ^ 5 ≤ 2 := by dsimp only [ρ]; norm_num
  have hρ17 : ρ ^ 17 ≤ 4 := by dsimp only [ρ]; norm_num
  have hρ29 : (8 : ℝ) ≤ ρ ^ 29 := by dsimp only [ρ]; norm_num
  have hρ7 : ρ ^ 7 ≤ 2 := by dsimp only [ρ]; norm_num
  -- Unnormalized weights `w i = 2^(a32Exp i) * ρ^(b32Exp i)` and normalized `v i = w i / ρ^18`
  let w : Fin 32 → ℝ := fun i => (2 : ℝ) ^ (a32Exp i) * ρ ^ (b32Exp i)
  let v : Fin 32 → ℝ := fun i => w i / ρ ^ 18
  have hw_ge_18 : ∀ i : Fin 32, ρ ^ 18 ≤ w i := by
    intro i
    rcases a32_b32_lb i with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · dsimp only [w]; rw [ha, pow_zero, one_mul]
      exact pow_le_pow_right₀ hρ_ge1 hb
    · dsimp only [w]; rw [ha, pow_one]
      calc
        ρ ^ 18 = ρ ^ 5 * ρ ^ 13 := by ring
        _ ≤ 2 * ρ ^ 13 := mul_le_mul_of_nonneg_right hρ5 (by positivity)
        _ ≤ 2 * ρ ^ b32Exp i := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ_ge1 hb) (by norm_num)
    · dsimp only [w]; rw [ha]
      calc
        ρ ^ 18 = ρ ^ 17 * ρ ^ 1 := by ring
        _ ≤ 4 * ρ ^ 1 := mul_le_mul_of_nonneg_right hρ17 (by positivity)
        _ ≤ (2 : ℝ) ^ 2 * ρ ^ b32Exp i := by
              have h1 := pow_le_pow_right₀ hρ_ge1 hb
              nlinarith
  have hv1 : ∀ i : Fin 32, 1 ≤ v i := fun i => (one_le_div hρ18_pos).mpr (hw_ge_18 i)
  have hv_nn : ∀ i : Fin 32, 0 ≤ v i := fun i => by linarith [hv1 i]
  have hw_step : ∀ i j : Fin 32, a32Exp j = a32Exp i → b32Exp j = b32Exp i + 1 → v j = ρ * v i := by
    intro i j ha hb
    dsimp only [v, w]
    rw [ha, hb, pow_succ']; ring
  -- `w 15 ≤ w 14` and `w 15 ≤ w 16` (the ONLY two multi-child cells `i = 26` and `i = 28`!)
  have hw15_le_14 : w 15 ≤ w 14 := by
    change (2 : ℝ) ^ (a32Exp 15) * ρ ^ (b32Exp 15) ≤ (2 : ℝ) ^ (a32Exp 14) * ρ ^ (b32Exp 14)
    have ha15 : a32Exp 15 = 0 := by decide
    have hb15 : b32Exp 15 = 24 := by decide
    have ha14 : a32Exp 14 = 2 := by decide
    have hb14 : b32Exp 14 = 12 := by decide
    rw [ha15, hb15, ha14, hb14]
    have h12 : ρ ^ 12 ≤ 4 := le_trans (pow_le_pow_right₀ hρ_ge1 (by decide : 12 ≤ 17)) hρ17
    calc
      (2 : ℝ) ^ 0 * ρ ^ 24 = ρ ^ 12 * ρ ^ 12 := by ring
      _ ≤ 4 * ρ ^ 12 := mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = (2 : ℝ) ^ 2 * ρ ^ 12 := by norm_num
  have hw15_le_16 : w 15 ≤ w 16 := by
    change (2 : ℝ) ^ (a32Exp 15) * ρ ^ (b32Exp 15) ≤ (2 : ℝ) ^ (a32Exp 16) * ρ ^ (b32Exp 16)
    have ha15 : a32Exp 15 = 0 := by decide
    have hb15 : b32Exp 15 = 24 := by decide
    have ha16 : a32Exp 16 = 2 := by decide
    have hb16 : b32Exp 16 = 7 := by decide
    rw [ha15, hb15, ha16, hb16]
    calc
      (2 : ℝ) ^ 0 * ρ ^ 24 = ρ ^ 17 * ρ ^ 7 := by ring
      _ ≤ 4 * ρ ^ 7 := mul_le_mul_of_nonneg_right hρ17 (by positivity)
      _ = (2 : ℝ) ^ 2 * ρ ^ 7 := by norm_num
  let uVal : Fin 32 → ℝ := fun i =>
    match u32Range i with
    | none => 0
    | some (lo, _) => v lo
  let dVal : Fin 32 → ℝ := fun i =>
    match d32Range i with
    | none => 0
    | some (lo, hi) => if lo = hi then v lo else if i = 26 then v 14 else v 16
  have huVal_nn : ∀ i : Fin 32, 0 ≤ uVal i := fun i => by
    dsimp only [uVal]
    cases u32Range i with
    | none => exact le_rfl
    | some p => exact hv_nn p.1
  have hdVal_nn : ∀ i : Fin 32, 0 ≤ dVal i := fun i => by
    dsimp only [dVal]
    cases d32Range i with
    | none => exact le_rfl
    | some p =>
      rcases p with ⟨lo, hi⟩
      dsimp only
      split_ifs <;> exact hv_nn _
  have hu_val : ∀ (i lo hi j : Fin 32), u32Range i = some (lo, hi) →
      lo.val ≤ j.val → j.val ≤ hi.val → v j ≤ uVal i := by
    intro i lo hi j huR h1 h2
    have hs := u32_single i lo hi huR
    subst hs
    have hj : j = lo := Fin.ext (le_antisymm h2 h1)
    subst hj
    dsimp only [uVal]; rw [huR]
  have hd_val : ∀ (i lo hi k : Fin 32), d32Range i = some (lo, hi) →
      lo.val ≤ k.val → k.val ≤ hi.val → v k ≤ dVal i := by
    intro i lo hi k hdR h1 h2
    dsimp only [dVal]; rw [hdR]
    rcases d32_check i lo hi hdR with rfl | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hk : k = lo := Fin.ext (le_antisymm h2 h1)
      subst hk; simp
    · simp only [show (14 : Fin 32) ≠ (15 : Fin 32) by decide, ↓reduceIte]
      have h1415 : ∀ k : Fin 32, 14 ≤ k.val → k.val ≤ 15 → k = 14 ∨ k = 15 := by decide
      rcases h1415 k h1 h2 with rfl | rfl
      · exact le_rfl
      · exact div_le_div_of_nonneg_right hw15_le_14 (le_of_lt hρ18_pos)
    · simp only [show (15 : Fin 32) ≠ (16 : Fin 32) by decide,
        show (28 : Fin 32) ≠ (26 : Fin 32) by decide, ↓reduceIte]
      have h1516 : ∀ k : Fin 32, 15 ≤ k.val → k.val ≤ 16 → k = 15 ∨ k = 16 := by decide
      rcases h1516 k h1 h2 with rfl | rfl
      · exact div_le_div_of_nonneg_right hw15_le_16 (le_of_lt hρ18_pos)
      · exact le_rfl
  have hstep_both : ∀ i : Fin 32, (u32Range i).isSome → (d32Range i).isSome →
      uVal i + dVal i ≤ ρ * v i := by
    intro i hu hd
    rcases both32_only i hu hd with rfl | rfl | rfl
    · -- Cell 12: `v 29 + v 0 = (ρ^18 + ρ^18) / ρ^18 = ρ * (2 * ρ^17 / ρ^18)`
      change v 29 + (if (0 : Fin 32) = 0 then v 0 else if (12 : Fin 32) = 26 then v 14 else v 16) ≤ ρ * v 12
      simp only [↓reduceIte, v, w]
      have ha29 : a32Exp 29 = 0 := by decide
      have hb29 : b32Exp 29 = 18 := by decide
      have ha0 : a32Exp 0 = 0 := by decide
      have hb0 : b32Exp 0 = 18 := by decide
      have ha12 : a32Exp 12 = 1 := by decide
      have hb12 : b32Exp 12 = 17 := by decide
      rw [ha29, hb29, ha0, hb0, ha12, hb12]; ring_nf; exact le_rfl
    · -- Cell 13: `v 30 + v 1 = (4ρ + 4ρ) / ρ^18 = 8ρ / ρ^18 ≤ ρ^30 / ρ^18` (from `8 ≤ ρ^29`!)
      change v 30 + (if (1 : Fin 32) = 1 then v 1 else if (13 : Fin 32) = 26 then v 14 else v 16) ≤ ρ * v 13
      simp only [↓reduceIte, v, w]
      have ha30 : a32Exp 30 = 2 := by decide
      have hb30 : b32Exp 30 = 1 := by decide
      have ha1 : a32Exp 1 = 2 := by decide
      have hb1 : b32Exp 1 = 1 := by decide
      have ha13 : a32Exp 13 = 0 := by decide
      have hb13 : b32Exp 13 = 29 := by decide
      rw [ha30, hb30, ha1, hb1, ha13, hb13, ← add_div, mul_div_assoc']
      apply div_le_div_of_nonneg_right _ (le_of_lt hρ18_pos)
      have h1 : (2 : ℝ) ^ 2 * ρ ^ 1 + (2 : ℝ) ^ 2 * ρ ^ 1 = 8 * ρ := by ring
      have h2 : ρ * ((2 : ℝ) ^ 0 * ρ ^ 29) = ρ ^ 29 * ρ := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right hρ29 (le_of_lt hρ_pos)
    · -- Cell 14: `v 31 + v 2 = (2 ρ^13 + 2 ρ^13) / ρ^18 = ρ * (4 ρ^12 / ρ^18)`
      change v 31 + (if (2 : Fin 32) = 2 then v 2 else if (14 : Fin 32) = 26 then v 14 else v 16) ≤ ρ * v 14
      simp only [↓reduceIte, v, w]
      have ha31 : a32Exp 31 = 1 := by decide
      have hb31 : b32Exp 31 = 13 := by decide
      have ha2 : a32Exp 2 = 1 := by decide
      have hb2 : b32Exp 2 = 13 := by decide
      have ha14 : a32Exp 14 = 2 := by decide
      have hb14 : b32Exp 14 = 12 := by decide
      rw [ha31, hb31, ha2, hb2, ha14, hb14]; ring_nf; exact le_rfl
  have hstep_u : ∀ i : Fin 32, (u32Range i).isSome → uVal i ≤ ρ * v i := by
    intro i hu
    by_cases hbr : i = 12 ∨ i = 13 ∨ i = 14
    · have hd : (d32Range i).isSome := by rcases hbr with rfl | rfl | rfl <;> decide
      linarith [hstep_both i hu hd, hdVal_nn i]
    · push Not at hbr
      dsimp only [uVal]
      cases huR : u32Range i with
      | none => simp [huR] at hu
      | some p_uh =>
        rcases p_uh with ⟨lo, hi⟩
        have he := u32_exp_step i lo hi hbr.1 hbr.2.1 hbr.2.2 huR
        exact le_of_eq (hw_step i lo he.1 he.2)
  have hstep_d : ∀ i : Fin 32, (d32Range i).isSome → dVal i ≤ ρ * v i := by
    intro i hd
    by_cases hbr : i = 12 ∨ i = 13 ∨ i = 14
    · have hu : (u32Range i).isSome := by rcases hbr with rfl | rfl | rfl <;> decide
      linarith [hstep_both i hu hd, huVal_nn i]
    · push Not at hbr
      dsimp only [dVal]
      cases hdR : d32Range i with
      | none => simp [hdR] at hd
      | some p_dh =>
        rcases p_dh with ⟨lo, hi⟩
        have he := d32_exp_step i lo hi hbr.1 hbr.2.1 hbr.2.2 hdR
        by_cases hEq : lo = hi
        · subst hEq
          simp only [↓reduceIte] at he ⊢
          exact le_of_eq (hw_step i lo he.1 he.2)
        · by_cases h26 : i = 26
          · subst h26
            simp only [hEq, ↓reduceIte] at he ⊢
            exact le_of_eq (hw_step 26 14 he.1 he.2)
          · simp only [hEq, h26, ↓reduceIte] at he ⊢
            exact le_of_eq (hw_step i 16 he.1 he.2)
  have hsuper := superharmonic_of_cell_ranges p32Q v (126 / 59 : ℚ) (126 / 59 : ℝ) ρ (by norm_num)
    rfl rfl p32Q_step u32Range d32Range uVal dVal u32_none u32_some d32_none d32_some
    hu_val hd_val hstep_both hstep_u hstep_d
  have hmain := validStripWords_card_le (M := 32) (by decide)
    (p := fun idx => (p32Q idx : ℝ)) (v := v) (C' := (126 / 59 : ℝ)) (ρ := ρ)
    (by simp [p32Q]) (by simp [p32Q]) (fun i => Rat.cast_lt.mpr (p32Q_step i))
    hρ_pos hv1 hsuper (i₁ := 20)
    (by norm_num [p32Q]) (by norm_num [p32Q])
    (by
      change ρ ≤ (2 : ℝ) ^ (a32Exp 20) * ρ ^ (b32Exp 20) / ρ ^ 18
      have ha20 : a32Exp 20 = 0 := by decide
      have hb20 : b32Exp 20 = 26 := by decide
      rw [ha20, hb20, le_div_iff₀ hρ18_pos]
      have : ρ * ρ ^ 18 = ρ ^ 19 := by ring
      rw [this, pow_zero, one_mul]
      exact pow_le_pow_right₀ hρ_ge1 (by decide))
    r
  have hvprod : v ⟨0, by decide⟩ * (v 20 / ρ) ≤ 2 := by
    change ((2 : ℝ) ^ (a32Exp ⟨0, by decide⟩) * ρ ^ (b32Exp ⟨0, by decide⟩) / ρ ^ 18) *
        (((2 : ℝ) ^ (a32Exp 20) * ρ ^ (b32Exp 20) / ρ ^ 18) / ρ) ≤ 2
    have ha0 : a32Exp ⟨0, by decide⟩ = 0 := by decide
    have hb0 : b32Exp ⟨0, by decide⟩ = 18 := by decide
    have ha20 : a32Exp 20 = 0 := by decide
    have hb20 : b32Exp 20 = 26 := by decide
    rw [ha0, hb0, ha20, hb20]
    have hrew : ((2 : ℝ) ^ 0 * ρ ^ 18 / ρ ^ 18) * (((2 : ℝ) ^ 0 * ρ ^ 26 / ρ ^ 18) / ρ) = ρ ^ 7 := by
      field_simp [ne_of_gt hρ_pos, ne_of_gt hρ18_pos]
    rw [hrew]; exact hρ7
  calc
    ((validStripWords (126 / 59 : ℝ) r).card : ℝ)
        ≤ ((r + 1 : ℕ) : ℝ) * (v ⟨0, by decide⟩ * (v 20 / ρ)) * ρ ^ r := hmain
    _ ≤ ((r + 1 : ℕ) : ℝ) * 2 * ρ ^ r := by
          have := mul_le_mul_of_nonneg_left hvprod (Nat.cast_nonneg (r + 1))
          exact mul_le_mul_of_nonneg_right this (by positivity)

/-- **Plateau II Exact Multiplicative-Strip Bound (`C = 427 / 200 = 2.135 < 2187 / 1024`)**:
every primitive nontrivial odd Syracuse cycle with `200 * syrCycleMax n₀ k ≤ 427 * syrCycleMin n₀ k`
has `r ≥ 1` with `3^(r - 1) ≤ nmin`, `3^r ≤ 2 * nmin`, and
`(k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * 2 * (1343 / 1250 : ℝ) ^ r`. -/
theorem syracuse_cycle_strip_2135_exact {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hamp : 200 * syrCycleMax n₀ k ≤ 427 * syrCycleMin n₀ k) :
    ∃ r : ℕ, 1 ≤ r ∧ 3 ^ (r - 1) ≤ syrCycleMin n₀ k ∧ 3 ^ r ≤ 2 * syrCycleMin n₀ k ∧
      (k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * 2 * (1343 / 1250 : ℝ) ^ r := by
  have hampR : (syrCycleMax n₀ k : ℝ) ≤ (427 / 200 : ℝ) * (syrCycleMin n₀ k : ℝ) := by
    have hR : 200 * (syrCycleMax n₀ k : ℝ) ≤ 427 * (syrCycleMin n₀ k : ℝ) := by exact_mod_cast hamp
    linarith
  obtain ⟨r, hr1, h3prev, h3le, hk_le⟩ := syracuse_cycle_period_le_validStripWords
    (C := 427 / 200) (C' := 126 / 59) hn hodd hk hcyc hprim (by norm_num) hampR (by norm_num)
  refine ⟨r, hr1, h3prev, h3le, ?_⟩
  exact le_trans (by exact_mod_cast hk_le) (validStripWords_126_59_card_le r)

/-- **Plateau II Pure-Power Period Law (`C = 427 / 200 = 2.135 < 2187 / 1024`)**:
every primitive nontrivial odd Syracuse cycle with `200 * syrCycleMax n₀ k ≤ 427 * syrCycleMin n₀ k`
satisfies `(k : ℝ) ≤ 1400 * (syrCycleMin n₀ k : ℝ) ^ (Real.log (43 / 40) / Real.log 3)`! -/
theorem syracuse_cycle_strip_2135_period_le {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hamp : 200 * syrCycleMax n₀ k ≤ 427 * syrCycleMin n₀ k) :
    (k : ℝ) ≤ 1400 * (syrCycleMin n₀ k : ℝ) ^ (Real.log ((43 : ℝ) / 40) / Real.log 3) := by
  set nmin := syrCycleMin n₀ k
  obtain ⟨r, _, _, h3le, hk_le⟩ := syracuse_cycle_strip_2135_exact hn hodd hk hcyc hprim hamp
  have hlog_q : (3 / 5375 : ℝ) ≤ Real.log ((5375 : ℝ) / 5372) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5372 / 5375)
    rw [show Real.log ((5372 : ℝ) / 5375) = -Real.log ((5375 : ℝ) / 5372) by
      rw [← Real.log_inv]; norm_num] at h
    linarith
  have hsucc := nat_succ_le_const_mul_pow (q := 5375 / 5372) (a := 3 / 5375)
    (by norm_num) (by norm_num) hlog_q r
  have hconst665 : ((5375 / 5372 : ℝ) / ((65 / 24 : ℝ) * (3 / 5375 : ℝ))) ≤ 665 := by norm_num
  have hk_1330 : (k : ℝ) ≤ 1330 * ((43 / 40 : ℝ) ^ r) := by
    have hr_le : ((r + 1 : ℕ) : ℝ) ≤ 665 * (5375 / 5372 : ℝ) ^ r :=
      le_trans hsucc (mul_le_mul_of_nonneg_right hconst665 (by positivity))
    calc
      (k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * 2 * (1343 / 1250 : ℝ) ^ r := hk_le
      _ ≤ (665 * (5375 / 5372 : ℝ) ^ r) * 2 * (1343 / 1250 : ℝ) ^ r := by
            have := mul_le_mul_of_nonneg_right hr_le (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = 1330 * ((5375 / 5372 : ℝ) * (1343 / 1250 : ℝ)) ^ r := by rw [mul_pow]; ring
      _ = 1330 * ((43 / 40 : ℝ) ^ r) := by congr 2; norm_num
  have h43_eq : ((43 / 40 : ℝ) ^ r) =
      ((3 : ℝ) ^ r) ^ (Real.log ((43 : ℝ) / 40) / Real.log 3) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 43 / 40),
      Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ r), Real.log_pow]
    congr 1; field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
  have h3r_R : (3 : ℝ) ^ r ≤ 2 * (nmin : ℝ) := by exact_mod_cast h3le
  have hpow_le : ((43 / 40 : ℝ) ^ r) ≤
      (2 * (nmin : ℝ)) ^ (Real.log ((43 : ℝ) / 40) / Real.log 3) := by
    rw [h43_eq]
    exact Real.rpow_le_rpow (by positivity) h3r_R
      (div_nonneg (Real.log_nonneg (by norm_num)) (le_of_lt (Real.log_pos (by norm_num))))
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow_le
  have h2exp : (2 : ℝ) ^ (Real.log ((43 : ℝ) / 40) / Real.log 3) ≤ 1400 / 1330 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_c : (7 / 140 : ℝ) ≤ Real.log ((1400 : ℝ) / 1330) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1330 / 1400)
      rw [show Real.log ((1330 : ℝ) / 1400) = -Real.log ((1400 : ℝ) / 1330) by
        rw [← Real.log_inv]; norm_num] at h
      linarith
    have hlog2_le : Real.log 2 < 7 / 10 := by
      have h := log2_lt_hi; unfold log2NumHi at h; norm_num at h; linarith
    have hlog3_ge : (109 / 100 : ℝ) < Real.log 3 := by
      have h := log3_gt_lo; unfold log3NumLo at h; norm_num at h; linarith
    have h1 : Real.log ((43 : ℝ) / 40) ≤ 3 / 40 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 43 / 40)]
    have h2 : Real.log 2 * Real.log ((43 : ℝ) / 40) ≤ (7 / 10 : ℝ) * (3 / 40) :=
      mul_le_mul (le_of_lt hlog2_le) h1 (Real.log_nonneg (by norm_num)) (by norm_num)
    have h3 : Real.log 2 * (Real.log ((43 : ℝ) / 40) / Real.log 3) ≤ Real.log ((1400 : ℝ) / 1330) := by
      have hdiv : Real.log 2 * (Real.log ((43 : ℝ) / 40) / Real.log 3) ≤ 7 / 140 := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        linarith
      linarith
    have := Real.exp_le_exp.mpr h3
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 1400 / 1330)] at this
  calc
    (k : ℝ) ≤ 1330 * ((43 / 40 : ℝ) ^ r) := hk_1330
    _ ≤ 1330 * ((2 : ℝ) ^ (Real.log ((43 : ℝ) / 40) / Real.log 3) *
          (nmin : ℝ) ^ (Real.log ((43 : ℝ) / 40) / Real.log 3)) :=
          mul_le_mul_of_nonneg_left hpow_le (by norm_num)
    _ ≤ 1330 * ((1400 / 1330 : ℝ) * (nmin : ℝ) ^ (Real.log ((43 : ℝ) / 40) / Real.log 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2exp (Real.rpow_nonneg (Nat.cast_nonneg nmin) _)) (by norm_num)
    _ = 1400 * (nmin : ℝ) ^ (Real.log ((43 : ℝ) / 40) / Real.log 3) := by ring

end Strip2135

/-!
## 4. Certified 145-Digit `Real.log 2, Real.log 3` Brackets & Giant-Step CF `#23` and `#143`
-/

section HighPrecisionCF

/-- Block-shifted fixed-point lower sum for `atanhPoly` (keeps recursion depth ≤ 45). -/
def atanhInvLoBlock (D a lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => atanhInvLoBlock D a lo n + (2 * D) / ((2 * (lo + n) + 1) * a ^ (2 * (lo + n) + 1))

/-- Block-shifted fixed-point upper sum for `atanhPoly` (keeps recursion depth ≤ 45). -/
def atanhInvHiBlock (D a lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => atanhInvHiBlock D a lo n + ((2 * D) / ((2 * (lo + n) + 1) * a ^ (2 * (lo + n) + 1)) + 1)

private theorem atanhInvLoBlock_add (D a m n : ℕ) :
    atanhInvLoBlock D a 0 m + atanhInvLoBlock D a m n = atanhInvLoBlock D a 0 (m + n) := by
  induction n with
  | zero => simp [atanhInvLoBlock]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    dsimp only [atanhInvLoBlock]
    simp only [Nat.zero_add]
    rw [← ih]; ring

private theorem atanhInvHiBlock_add (D a m n : ℕ) :
    atanhInvHiBlock D a 0 m + atanhInvHiBlock D a m n = atanhInvHiBlock D a 0 (m + n) := by
  induction n with
  | zero => simp [atanhInvHiBlock]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    dsimp only [atanhInvHiBlock]
    simp only [Nat.zero_add]
    rw [← ih]; ring

private theorem atanhInvLoBlock_le (D a N : ℕ) (hD : 0 < D) (ha : 1 < a) :
    (atanhInvLoBlock D a 0 N : ℝ) / (D : ℝ) ≤ atanhPoly N (1 / (a : ℝ)) := by
  induction N with
  | zero => simp [atanhInvLoBlock, atanhPoly]
  | succ N ih =>
    unfold atanhInvLoBlock atanhPoly
    simp only [Nat.zero_add]
    rw [Finset.sum_range_succ, mul_add]
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hterm :
        (((2 * D) / ((2 * N + 1) * a ^ (2 * N + 1)) : ℕ) : ℝ) / (D : ℝ) ≤
          2 * ((1 / (a : ℝ)) ^ (2 * N + 1) / (2 * N + 1 : ℝ)) := by
      let den := (2 * N + 1) * a ^ (2 * N + 1)
      have hden_pos : (0 : ℝ) < (den : ℝ) := by
        dsimp only [den]; exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      have hreal : (((2 * D) / den : ℕ) : ℝ) * (den : ℝ) ≤ 2 * (D : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (2 * D) den
      have hrhs : 2 * ((1 / (a : ℝ)) ^ (2 * N + 1) / (2 * N + 1 : ℝ)) = 2 / (den : ℝ) := by
        dsimp only [den]; push_cast
        have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2N_ne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        rw [one_div_pow]; field_simp [ha_ne, h2N_ne]
      rw [hrhs, div_le_div_iff₀ hD_pos hden_pos]; linarith
    rw [Nat.cast_add, add_div]; unfold atanhPoly at ih; linarith

private theorem atanhPoly_le_atanhInvHiBlock (D a N : ℕ) (hD : 0 < D) (ha : 1 < a) :
    atanhPoly N (1 / (a : ℝ)) ≤ (atanhInvHiBlock D a 0 N : ℝ) / (D : ℝ) := by
  induction N with
  | zero => simp [atanhInvHiBlock, atanhPoly]
  | succ N ih =>
    unfold atanhInvHiBlock atanhPoly
    rw [Finset.sum_range_succ, mul_add]
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hterm :
        2 * ((1 / (a : ℝ)) ^ (2 * N + 1) / (2 * N + 1 : ℝ)) ≤
          (((2 * D) / ((2 * (0 + N) + 1) * a ^ (2 * (0 + N) + 1)) + 1 : ℕ) : ℝ) / (D : ℝ) := by
      simp only [Nat.zero_add]
      let den := (2 * N + 1) * a ^ (2 * N + 1)
      have hden_pos_N : 0 < den := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos_N
      have hnat : 2 * D < ((2 * D) / den + 1) * den := by
        have hdm := Nat.div_add_mod (2 * D) den
        have hmlt := Nat.mod_lt (2 * D) hden_pos_N
        have hexp : ((2 * D) / den + 1) * den = den * ((2 * D) / den) + den := by ring
        omega
      have hreal : 2 * (D : ℝ) < (((2 * D) / den + 1 : ℕ) : ℝ) * (den : ℝ) := by exact_mod_cast hnat
      have hlhs : 2 * ((1 / (a : ℝ)) ^ (2 * N + 1) / (2 * N + 1 : ℝ)) = 2 / (den : ℝ) := by
        dsimp only [den]; push_cast
        have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2N_ne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        rw [one_div_pow]; field_simp [ha_ne, h2N_ne]
      rw [hlhs, div_le_div_iff₀ hden_pos hD_pos]; linarith
    rw [Nat.cast_add, add_div]; unfold atanhPoly at ih; linarith

private theorem atanhTail_le_atanhInvTailHiNum_strip (D a N : ℕ) (hD : 0 < D) (ha : 1 < a) :
    2 * (1 / (a : ℝ)) ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - (1 / (a : ℝ)) ^ 2)) ≤
      (atanhInvTailHiNum D a N : ℝ) / (D : ℝ) := by
  let den := (2 * N + 1) * a ^ (2 * N + 1) * (a * a - 1)
  have ha2_ge : 1 < a * a := by nlinarith
  have hden_pos_N : 0 < den :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (by omega)
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos_N
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hnat : 2 * a * a * D < (atanhInvTailHiNum D a N) * den := by
    change 2 * a * a * D < ((2 * a * a * D) / den + 1) * den
    have hdm := Nat.div_add_mod (2 * a * a * D) den
    have hmlt := Nat.mod_lt (2 * a * a * D) hden_pos_N
    have hexp : ((2 * a * a * D) / den + 1) * den = den * ((2 * a * a * D) / den) + den := by ring
    omega
  have hreal : 2 * (a : ℝ) * (a : ℝ) * (D : ℝ) < (atanhInvTailHiNum D a N : ℝ) * (den : ℝ) := by
    exact_mod_cast hnat
  have hlhs :
      2 * (1 / (a : ℝ)) ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - (1 / (a : ℝ)) ^ 2)) =
        (2 * (a : ℝ) * (a : ℝ)) / (den : ℝ) := by
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2N_ne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    have hsub_cast : ((a * a - 1 : ℕ) : ℝ) = (a : ℝ) * (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have ha2_ne : (a : ℝ) * (a : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (a : ℝ) * (a : ℝ) := by exact_mod_cast ha2_ge
      linarith
    dsimp only [den]
    rw [Nat.cast_mul, Nat.cast_mul, hsub_cast]; push_cast
    rw [one_div_pow, one_div_pow]; field_simp [ha_ne, h2N_ne, ha2_ne]
  rw [hlhs, div_le_div_iff₀ hden_pos hD_pos]; linarith

/-- Certified 145-digit lower numerator for `Real.log 2` (denominator `10^145`). -/
def log2NumLo145 : ℕ :=
  6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633269964186875420014810205706857336855202357581305570326707

/-- Certified 145-digit upper numerator for `Real.log 2` (denominator `10^145`). -/
def log2NumHi145 : ℕ :=
  6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633269964186875420014810205706857336855202357581305570326708

/-- Certified 145-digit lower numerator for `Real.log 3` (denominator `10^145`). -/
def log3NumLo145 : ℕ :=
  10986122886681096913952452369225257046474905578227494517346943336374942932186089668736157548137320887879700290659578657423680042259305198210528018

/-- Certified 145-digit upper numerator for `Real.log 3` (denominator `10^145`). -/
def log3NumHi145 : ℕ :=
  10986122886681096913952452369225257046474905578227494517346943336374942932186089668736157548137320887879700290659578657423680042259305198210528019

private def D150 : ℕ := 10 ^ 150
private def l43Lo150 : ℕ := atanhInvLoBlock D150 7 0 45 + atanhInvLoBlock D150 7 45 45
private def l43Hi150 : ℕ := atanhInvHiBlock D150 7 0 45 + atanhInvHiBlock D150 7 45 45 + atanhInvTailHiNum D150 7 90
private def l98Lo150 : ℕ := atanhInvLoBlock D150 17 0 31 + atanhInvLoBlock D150 17 31 31
private def l98Hi150 : ℕ := atanhInvHiBlock D150 17 0 31 + atanhInvHiBlock D150 17 31 31 + atanhInvTailHiNum D150 17 62

private theorem log2_fixed_lo_145 : log2NumLo145 * 10 ^ 5 ≤ 2 * l43Lo150 + l98Lo150 :=
  Nat.le_of_ble_eq_true rfl
private theorem log2_fixed_hi_145 : 2 * l43Hi150 + l98Hi150 ≤ log2NumHi145 * 10 ^ 5 :=
  Nat.le_of_ble_eq_true rfl
private theorem log3_fixed_lo_145 : log3NumLo145 * 10 ^ 5 ≤ 3 * l43Lo150 + 2 * l98Lo150 :=
  Nat.le_of_ble_eq_true rfl
private theorem log3_fixed_hi_145 : 3 * l43Hi150 + 2 * l98Hi150 ≤ log3NumHi145 * 10 ^ 5 :=
  Nat.le_of_ble_eq_true rfl

private theorem div_pow10_145_le_150 {a b : ℕ} (h : a * 10 ^ 5 ≤ b) :
    (a : ℝ) / ((10 : ℝ) ^ 145) ≤ (b : ℝ) / ((D150 : ℕ) : ℝ) := by
  have hcast : (a : ℝ) * (10 : ℝ) ^ 5 ≤ (b : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr h
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this; exact this
  have h150 : ((D150 : ℕ) : ℝ) = (10 : ℝ) ^ 5 * (10 : ℝ) ^ 145 := by
    dsimp only [D150]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  rw [h150, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) < (10 : ℝ) ^ 145 by positivity]

private theorem div_pow10_150_le_145 {a b : ℕ} (h : a ≤ b * 10 ^ 5) :
    (a : ℝ) / ((D150 : ℕ) : ℝ) ≤ (b : ℝ) / ((10 : ℝ) ^ 145) := by
  have hcast : (a : ℝ) ≤ (b : ℝ) * (10 : ℝ) ^ 5 := by
    have := Nat.cast_le (α := ℝ).mpr h
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this; exact this
  have h150 : ((D150 : ℕ) : ℝ) = (10 : ℝ) ^ 5 * (10 : ℝ) ^ 145 := by
    dsimp only [D150]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  rw [h150, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) < (10 : ℝ) ^ 145 by positivity]

private theorem log43_bounds_150 :
    (l43Lo150 : ℝ) / (D150 : ℝ) < Real.log ((4 : ℝ) / 3) ∧
    Real.log ((4 : ℝ) / 3) < (l43Hi150 : ℝ) / (D150 : ℝ) := by
  have hD : 0 < D150 := Nat.pow_pos (by decide)
  have hdiv : ((1 : ℝ) + 1 / 7) / (1 - 1 / 7) = 4 / 3 := by norm_num
  constructor
  · have h1 := atanhInvLoBlock_le D150 7 90 hD (by decide)
    have h2 := atanhPoly_lt_log_div 90 (x := 1 / (7 : ℝ)) (by norm_num) (by norm_num)
    rw [hdiv] at h2
    have hEq : l43Lo150 = atanhInvLoBlock D150 7 0 90 := atanhInvLoBlock_add D150 7 45 45
    rw [hEq]; exact lt_of_le_of_lt (by simpa using h1) h2
  · have h1 := log_div_lt_atanhPoly_add_tail 90 (x := 1 / (7 : ℝ)) (by norm_num) (by norm_num)
    rw [hdiv] at h1
    have h2 := atanhPoly_le_atanhInvHiBlock D150 7 90 hD (by decide)
    have h3 := atanhTail_le_atanhInvTailHiNum_strip D150 7 90 hD (by decide)
    have hEq : l43Hi150 = atanhInvHiBlock D150 7 0 90 + atanhInvTailHiNum D150 7 90 := by
      unfold l43Hi150; rw [atanhInvHiBlock_add D150 7 45 45]
    rw [hEq, Nat.cast_add, add_div]
    norm_num at h2 h3; linarith

private theorem log98_bounds_150 :
    (l98Lo150 : ℝ) / (D150 : ℝ) < Real.log ((9 : ℝ) / 8) ∧
    Real.log ((9 : ℝ) / 8) < (l98Hi150 : ℝ) / (D150 : ℝ) := by
  have hD : 0 < D150 := Nat.pow_pos (by decide)
  have hdiv : ((1 : ℝ) + 1 / 17) / (1 - 1 / 17) = 9 / 8 := by norm_num
  constructor
  · have h1 := atanhInvLoBlock_le D150 17 62 hD (by decide)
    have h2 := atanhPoly_lt_log_div 62 (x := 1 / (17 : ℝ)) (by norm_num) (by norm_num)
    rw [hdiv] at h2
    have hEq : l98Lo150 = atanhInvLoBlock D150 17 0 62 := atanhInvLoBlock_add D150 17 31 31
    rw [hEq]; exact lt_of_le_of_lt (by simpa using h1) h2
  · have h1 := log_div_lt_atanhPoly_add_tail 62 (x := 1 / (17 : ℝ)) (by norm_num) (by norm_num)
    rw [hdiv] at h1
    have h2 := atanhPoly_le_atanhInvHiBlock D150 17 62 hD (by decide)
    have h3 := atanhTail_le_atanhInvTailHiNum_strip D150 17 62 hD (by decide)
    have hEq : l98Hi150 = atanhInvHiBlock D150 17 0 62 + atanhInvTailHiNum D150 17 62 := by
      unfold l98Hi150; rw [atanhInvHiBlock_add D150 17 31 31]
    rw [hEq, Nat.cast_add, add_div]
    norm_num at h2 h3; linarith

private theorem log2_machin_eq : Real.log 2 = 2 * Real.log ((4 : ℝ) / 3) + Real.log ((9 : ℝ) / 8) := by
  have h : (2 : ℝ) = ((4 : ℝ) / 3) ^ 2 * ((9 : ℝ) / 8) := by norm_num
  conv_lhs => rw [h]
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring

private theorem log3_machin_eq : Real.log 3 = 3 * Real.log ((4 : ℝ) / 3) + 2 * Real.log ((9 : ℝ) / 8) := by
  have h : (3 : ℝ) = ((4 : ℝ) / 3) ^ 3 * ((9 : ℝ) / 8) ^ 2 := by norm_num
  conv_lhs => rw [h]
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring

/-- Certified 145-digit lower bound on `Real.log 2`. -/
theorem log2_gt_lo145 : (log2NumLo145 : ℝ) / ((10 : ℝ) ^ 145) < Real.log 2 := by
  rw [log2_machin_eq]
  have h1 := div_pow10_145_le_150 log2_fixed_lo_145
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1
  rw [add_div, mul_div_assoc] at h1
  linarith [log43_bounds_150.1, log98_bounds_150.1]

/-- Certified 145-digit upper bound on `Real.log 2`. -/
theorem log2_lt_hi145 : Real.log 2 < (log2NumHi145 : ℝ) / ((10 : ℝ) ^ 145) := by
  rw [log2_machin_eq]
  have h1 := div_pow10_150_le_145 log2_fixed_hi_145
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1
  rw [add_div, mul_div_assoc] at h1
  linarith [log43_bounds_150.2, log98_bounds_150.2]

/-- Certified 145-digit lower bound on `Real.log 3`. -/
theorem log3_gt_lo145 : (log3NumLo145 : ℝ) / ((10 : ℝ) ^ 145) < Real.log 3 := by
  rw [log3_machin_eq]
  have h1 := div_pow10_145_le_150 log3_fixed_lo_145
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1
  rw [add_div, mul_div_assoc, mul_div_assoc] at h1
  linarith [log43_bounds_150.1, log98_bounds_150.1]

/-- Certified 145-digit upper bound on `Real.log 3`. -/
theorem log3_lt_hi145 : Real.log 3 < (log3NumHi145 : ℝ) / ((10 : ℝ) ^ 145) := by
  rw [log3_machin_eq]
  have h1 := div_pow10_150_le_145 log3_fixed_hi_145
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1
  rw [add_div, mul_div_assoc, mul_div_assoc] at h1
  linarith [log43_bounds_150.2, log98_bounds_150.2]

/-- Intermediate CF `#23` push (using ONLY existing 50-digit `Log23CF`):
`16266 ≤ k` and `2^80 * Λ ≤ 1` forces `202,998,658,633 ≤ k`. -/
theorem cf_step_to_2e11 {k S : ℕ} (hk : 16266 ≤ k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hexp : (2 : ℝ) ^ 80 * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) ≤ 1) :
    202998658633 ≤ k := by
  exact real_farey_push_of_nat_certs
    (p₀ := 103768467013) (q₀ := 65470613321)
    (p₁ := 217976794617) (q₁ := 137528045312)
    (c := 89800000000000000000000000000000000000) (e := 80) (k₀ := 16266)
    (by decide) (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl)
    hk hpos hexp

private def p0_143 : ℕ := 619632803052004858085416319742057573883063883648007404533752156753044
private def q0_143 : ℕ := 390944771734392844841526510269948450324962602581892460673975975582339
private def p1_143 : ℕ := 882177174435298986519011459366913651575664705518029406920051745960099
private def q1_143 : ℕ := 556591827272827811216088659537983896712808089954289021508316717025490
private def c143 : ℕ := 2260000000000000000000000000000000000000000000000000000000000000000000000000

private theorem cf143_unimod : p1_143 * q0_143 = p0_143 * q1_143 + 1 := rfl
private theorem cf143_low_nat : p0_143 * log2NumHi145 ≤ q0_143 * log3NumLo145 :=
  Nat.le_of_ble_eq_true rfl
private theorem cf143_gap_nat : q1_143 * log3NumHi145 + c143 ≤ p1_143 * log2NumLo145 :=
  Nat.le_of_ble_eq_true rfl
private theorem cf143_dom_nat :
    q1_143 * 10 ^ 145 ≤ 3473229337418774934657366 * c143 * (2 ^ 200 * 2 ^ 200 * 2 ^ 200) :=
  Nat.le_of_ble_eq_true rfl

/-- **Giant-Step CF `#143` Push (`k ≥ 3.47 × 10^24 → k ≥ 9.47 × 10^68`)**:
certified via 145-digit `Real.log 2, Real.log 3` brackets and `Log23CF.real_farey_sandwich_step`. -/
theorem cf_step_to_9e68 {k S : ℕ} (hk : 3473229337418774934657366 ≤ k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hexp : (2 : ℝ) ^ 600 * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) ≤ 1) :
    947536599007220656057615169807932347037770692536181482182292692607829 ≤ k := by
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ 145 := by positivity
  have hlow : (p0_143 : ℝ) * Real.log 2 < (q0_143 : ℝ) * Real.log 3 := by
    have hp2 : (p0_143 : ℝ) * Real.log 2 ≤ (p0_143 : ℝ) * ((log2NumHi145 : ℝ) / (10 : ℝ) ^ 145) :=
      mul_le_mul_of_nonneg_left (le_of_lt log2_lt_hi145) (Nat.cast_nonneg _)
    have hq3 : (q0_143 : ℝ) * ((log3NumLo145 : ℝ) / (10 : ℝ) ^ 145) < (q0_143 : ℝ) * Real.log 3 :=
      mul_lt_mul_of_pos_left log3_gt_lo145 (by norm_num [q0_143])
    have hmid : (p0_143 : ℝ) * ((log2NumHi145 : ℝ) / (10 : ℝ) ^ 145) ≤
        (q0_143 : ℝ) * ((log3NumLo145 : ℝ) / (10 : ℝ) ^ 145) := by
      have hcast : ((p0_143 * log2NumHi145 : ℕ) : ℝ) ≤ ((q0_143 * log3NumLo145 : ℕ) : ℝ) :=
        Nat.cast_le.mpr cf143_low_nat
      push_cast at hcast
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right hcast (le_of_lt h10_pos)
    linarith
  have hgap : (c143 : ℝ) / ((10 : ℝ) ^ 145) < (p1_143 : ℝ) * Real.log 2 - (q1_143 : ℝ) * Real.log 3 := by
    have hp2 : (p1_143 : ℝ) * ((log2NumLo145 : ℝ) / (10 : ℝ) ^ 145) < (p1_143 : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left log2_gt_lo145 (by norm_num [p1_143])
    have hq3 : (q1_143 : ℝ) * Real.log 3 ≤ (q1_143 : ℝ) * ((log3NumHi145 : ℝ) / (10 : ℝ) ^ 145) :=
      mul_le_mul_of_nonneg_left (le_of_lt log3_lt_hi145) (Nat.cast_nonneg _)
    have hcast : ((q1_143 * log3NumHi145 + c143 : ℕ) : ℝ) ≤ ((p1_143 * log2NumLo145 : ℕ) : ℝ) :=
      Nat.cast_le.mpr cf143_gap_nat
    simp only [Nat.cast_add, Nat.cast_mul] at hcast
    have hdiv := div_le_div_of_nonneg_right hcast (le_of_lt h10_pos)
    rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
    linarith
  have h2_600_pos : (0 : ℝ) < (2 : ℝ) ^ 600 := pow_pos (by norm_num) 600
  have hk_pos : 0 < k := by omega
  have hΛ_le : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤ 1 / ((2 : ℝ) ^ 600) :=
    (le_div_iff₀' h2_600_pos).mpr hexp
  have hbound : (q1_143 : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) <
      (k : ℝ) * ((p1_143 : ℝ) * Real.log 2 - (q1_143 : ℝ) * Real.log 3) := by
    have h1 : (q1_143 : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) ≤
        (q1_143 : ℝ) / ((2 : ℝ) ^ 600) := by
      rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hΛ_le (Nat.cast_nonneg _)
    have h2 : (q1_143 : ℝ) / ((2 : ℝ) ^ 600) ≤ (k : ℝ) * ((c143 : ℝ) / ((10 : ℝ) ^ 145)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ h2_600_pos h10_pos]
      have hdom' : q1_143 * 10 ^ 145 ≤ k * c143 * (2 ^ 200 * 2 ^ 200 * 2 ^ 200) :=
        le_trans cf143_dom_nat (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk))
      have hcast : ((q1_143 * 10 ^ 145 : ℕ) : ℝ) ≤
          ((k * c143 * (2 ^ 200 * 2 ^ 200 * 2 ^ 200) : ℕ) : ℝ) := Nat.cast_le.mpr hdom'
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
      have h600 : (2 : ℝ) ^ 200 * (2 : ℝ) ^ 200 * (2 : ℝ) ^ 200 = (2 : ℝ) ^ 600 := by
        rw [← pow_add, ← pow_add]
      rw [h600] at hcast
      exact hcast
    have h3 : (k : ℝ) * ((c143 : ℝ) / ((10 : ℝ) ^ 145)) <
        (k : ℝ) * ((p1_143 : ℝ) * Real.log 2 - (q1_143 : ℝ) * Real.log 3) :=
      mul_lt_mul_of_pos_left hgap (Nat.cast_pos.mpr hk_pos)
    exact lt_of_le_of_lt (le_trans h1 h2) h3
  have hres := (real_farey_sandwich_step cf143_unimod hlow hk_pos hpos hbound).2.1
  have hsum : 947536599007220656057615169807932347037770692536181482182292692607829 ≤ q1_143 + q0_143 :=
    Nat.le_of_ble_eq_true rfl
  exact le_trans hsum hres

end HighPrecisionCF

/-!
## 5. Conditional & Unconditional Rhin-13.3 Cycle Elimination for `C ≤ 2.105` and `C ≤ 2.135`
-/

section Rhin133Elimination

/-- Passing from an arbitrary period `k > 0` to a primitive period `k₀` preserves `syrCycleMin`
and `syrCycleMax` identically. -/
private theorem syrCycleMin_max_primitive {n₀ k : ℕ} (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ k₀ ≤ k ∧ syracuseIter k₀ n₀ = n₀ ∧
      (∀ i < k₀, ∀ j < k₀, syracuseIter i n₀ = syracuseIter j n₀ → i = j) ∧
      syrCycleMin n₀ k₀ = syrCycleMin n₀ k ∧ syrCycleMax n₀ k₀ = syrCycleMax n₀ k := by
  obtain ⟨k₀, hk₀, hk₀_le, hcyc₀, hprim₀, horb₀⟩ := exists_primitive_period hk hcyc
  have hset : (Finset.range k₀).image (fun j => syracuseIter j n₀) =
      (Finset.range k).image (fun j => syracuseIter j n₀) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, lt_of_lt_of_le hj hk₀_le, rfl⟩
    · rintro ⟨j, _, rfl⟩
      rcases horb₀ j with ⟨i, hi, heq⟩
      exact ⟨i, hi, heq⟩
  refine ⟨k₀, hk₀, hk₀_le, hcyc₀, hprim₀, ?_, ?_⟩
  · unfold syrCycleMin
    simp only [hk₀, hk, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · exact Finset.le_min' _ _ _ (fun y hy => Finset.min'_le _ _ (hset.symm ▸ hy))
    · exact Finset.le_min' _ _ _ (fun y hy => Finset.min'_le _ _ (hset ▸ hy))
  · unfold syrCycleMax
    simp only [hk₀, hk, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · exact Finset.max'_le _ _ _ (fun y hy => Finset.le_max' _ _ (hset ▸ hy))
    · exact Finset.max'_le _ _ _ (fun y hy => Finset.le_max' _ _ (hset.symm ▸ hy))

private theorem antitone_gap_bound {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 2 / 5) :
    ∀ {r₀ r : ℕ}, 1 ≤ r₀ → r₀ ≤ r →
      2 * ((r + 1 : ℕ) : ℝ) * q ^ r ≤ 2 * ((r₀ + 1 : ℕ) : ℝ) * q ^ r₀ := by
  intro r₀ r hr₀ hle
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine le_trans ?_ ih
    have hm1 : 1 ≤ m := le_trans hr₀ hm
    have hstep : 2 * ((m + 2 : ℕ) : ℝ) * q ^ (m + 1) ≤ 2 * ((m + 1 : ℕ) : ℝ) * q ^ m := by
      rw [pow_succ]
      have hqm : 0 ≤ q ^ m := by positivity
      have hlin : ((m + 2 : ℕ) : ℝ) * q ≤ ((m + 1 : ℕ) : ℝ) := by
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        push_cast; nlinarith
      nlinarith
    exact hstep

private theorem log_107_100_div_log_3_lt :
    Real.log ((107 : ℝ) / 100) / Real.log 3 < 31 / 500 := by
  have h107 : Real.log ((107 : ℝ) / 100) < 68 / 1000 := by
    have h := log_div_lt_atanhPoly_add_tail 2 (x := 7 / (207 : ℝ)) (by norm_num) (by norm_num)
    have hdiv : ((1 : ℝ) + 7 / 207) / (1 - 7 / 207) = 107 / 100 := by norm_num
    rw [hdiv] at h
    unfold atanhPoly at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    norm_num at h; linarith
  have hlog3 : (10986 / 10000 : ℝ) < Real.log 3 := by
    have h := log3_gt_lo; unfold log3NumLo at h; norm_num at h; linarith
  rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
  linarith

private theorem log_43_40_div_log_3_lt :
    Real.log ((43 : ℝ) / 40) / Real.log 3 < 6583 / 100000 := by
  have h43 : Real.log ((43 : ℝ) / 40) < 72321 / 1000000 := by
    have h := log_div_lt_atanhPoly_add_tail 2 (x := 3 / (83 : ℝ)) (by norm_num) (by norm_num)
    have hdiv : ((1 : ℝ) + 3 / 83) / (1 - 3 / 83) = 43 / 40 := by norm_num
    rw [hdiv] at h
    unfold atanhPoly at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    norm_num at h; linarith
  have hlog3 : (1098612 / 1000000 : ℝ) < Real.log 3 := by
    have h := log3_gt_lo; unfold log3NumLo at h; norm_num at h; linarith
  rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
  linarith

/-- **Plateau I Elimination under Rhin-13.3 (`C = 421 / 200 = 2.105` — ZERO New CF Digits Needed!)**:
given the linear-form lower bound `(10:ℝ)^(-13:ℤ) * k^(-(133/10:ℝ)) ≤ |S * log 2 - k * log 3|`,
NO nontrivial positive odd Syracuse cycle satisfies `200 * syrCycleMax n₀ k ≤ 421 * syrCycleMin n₀ k`! -/
theorem no_nontrivial_cycle_amplitude_le_2105_of_rhin133
    (hRhin133 : ∀ k S : ℕ, 1 ≤ k → 1 ≤ S →
      (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) ≤
        |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|)
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hamp : 200 * syrCycleMax n₀ k ≤ 421 * syrCycleMin n₀ k) : False := by
  obtain ⟨k₀, hk₀, _, hcyc₀, hprim₀, hmin_eq, hmax_eq⟩ := syrCycleMin_max_primitive hk hcyc
  rw [← hmin_eq, ← hmax_eq] at hamp
  set nmin := syrCycleMin n₀ k₀
  set S := syracuseExpSum k₀ n₀
  have hk2966 : 2966 ≤ k₀ := by
    by_contra hlt
    have := no_nontrivial_syracuse_cycle_lt_2966 (by omega) hodd hk₀ (by omega) hcyc₀
    omega
  have hpow : 3 ^ k₀ < 2 ^ S := syracuse_cycle_pow_lt hk₀ hcyc₀
  have hS_pos : 1 ≤ S := by
    by_contra h0; have hS0 : S = 0 := by omega
    rw [hS0, pow_zero] at hpow
    have : 1 ≤ 3 ^ k₀ := Nat.one_le_pow _ _ (by decide); omega
  have hΛ_pos : 0 < (S : ℝ) * Real.log 2 - (k₀ : ℝ) * Real.log 3 := real_log_sub_pos_of_pow_lt hpow
  have hgap : (S : ℝ) * Real.log 2 - (k₀ : ℝ) * Real.log 3 < (k₀ : ℝ) / (3 * (nmin : ℝ)) :=
    syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk₀ hcyc₀
  obtain ⟨r, hr1, h3prev, _, hk_strip⟩ := syracuse_cycle_strip_2105_exact hn hodd hk₀ hcyc₀ hprim₀ hamp
  -- Gap bound in terms of `r`: `Λ < k₀ / (3 * nmin) ≤ (3/2) * (r + 1) * (53 / 150)^r ≤ 2 * (r + 1) * (53 / 150)^r`
  have hΛ_r : (S : ℝ) * Real.log 2 - (k₀ : ℝ) * Real.log 3 ≤
      2 * ((r + 1 : ℕ) : ℝ) * (53 / 150 : ℝ) ^ r := by
    have h3r_n : (3 : ℝ) ^ r ≤ 3 * (nmin : ℝ) := by
      have hnat : 3 ^ r ≤ 3 * nmin := by
        rw [show r = (r - 1) + 1 by omega, pow_succ']; omega
      exact_mod_cast hnat
    have h3r_pos : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
    calc
      (S : ℝ) * Real.log 2 - (k₀ : ℝ) * Real.log 3
          ≤ (k₀ : ℝ) / (3 * (nmin : ℝ)) := le_of_lt hgap
      _ ≤ (k₀ : ℝ) / (3 : ℝ) ^ r := div_le_div_of_nonneg_left (Nat.cast_nonneg k₀) h3r_pos h3r_n
      _ ≤ (((r + 1 : ℕ) : ℝ) * (3 / 2 : ℝ) * (53 / 50 : ℝ) ^ r) / (3 : ℝ) ^ r :=
            div_le_div_of_nonneg_right hk_strip (le_of_lt h3r_pos)
      _ = (3 / 2 : ℝ) * ((r + 1 : ℕ) : ℝ) * (53 / 150 : ℝ) ^ r := by
            rw [mul_div_assoc, ← div_pow, show ((53 / 50 : ℝ) / 3) = 53 / 150 by norm_num]; ring
      _ ≤ 2 * ((r + 1 : ℕ) : ℝ) * (53 / 150 : ℝ) ^ r := by
            have hnn : 0 ≤ ((r + 1 : ℕ) : ℝ) * (53 / 150 : ℝ) ^ r := by positivity
            nlinarith
  -- Step 1 (`k₀ ≥ 2966 ⇒ r ≥ 60 ⇒ 2^29 * Λ ≤ 1 ⇒ k₀ ≥ 16266`)
  have hk16266 : 16266 ≤ k₀ := by
    have hr60 : 60 ≤ r := by
      by_contra hlt
      have hle : r ≤ 59 := by omega
      have h10 : (53 / 50 : ℝ) ^ 10 ≤ 1791 / 1000 := by norm_num
      have h59 : (53 / 50 : ℝ) ^ 59 ≤ (1791 / 1000 : ℝ) ^ 5 * (53 / 50 : ℝ) ^ 9 := by
        rw [show (59 : ℕ) = 10 * 5 + 9 by decide, pow_add, pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h10 5) (by positivity)
      have h1 : ((r + 1 : ℕ) : ℝ) * (3 / 2 : ℝ) * (53 / 50 : ℝ) ^ r ≤
          60 * (3 / 2 : ℝ) * ((1791 / 1000 : ℝ) ^ 5 * (53 / 50 : ℝ) ^ 9) := by
        have ha : ((r + 1 : ℕ) : ℝ) ≤ 60 := by exact_mod_cast (by omega : r + 1 ≤ 60)
        have hb : (53 / 50 : ℝ) ^ r ≤ (1791 / 1000 : ℝ) ^ 5 * (53 / 50 : ℝ) ^ 9 :=
          le_trans (pow_le_pow_right₀ (by norm_num) hle) h59
        exact mul_le_mul (by linarith) hb (by positivity) (by norm_num)
      have hnum : (60 : ℝ) * (3 / 2 : ℝ) * ((1791 / 1000 : ℝ) ^ 5 * (53 / 50 : ℝ) ^ 9) < 2966 := by norm_num
      have hkR : (2966 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk2966
      linarith
    apply cf_step_to_16266 (by omega) hΛ_pos
    have h2 := antitone_gap_bound (q := 53 / 150) (by norm_num) (by norm_num) (by omega : 1 ≤ 60) hr60
    have h10 : (53 / 150 : ℝ) ^ 10 ≤ 1 / (2 : ℝ) ^ 15 := by norm_num
    have h60 : (53 / 150 : ℝ) ^ 60 ≤ 1 / (2 : ℝ) ^ 90 := by
      rw [show (60 : ℕ) = 10 * 6 by decide, pow_mul]
      calc
        ((53 / 150 : ℝ) ^ 10) ^ 6 ≤ (1 / (2 : ℝ) ^ 15) ^ 6 := pow_le_pow_left₀ (by positivity) h10 6
        _ = 1 / (2 : ℝ) ^ 90 := by rw [one_div_pow, ← pow_mul]
    have hprod : (2 : ℝ) ^ 29 * (2 * ((60 + 1 : ℕ) : ℝ) * (53 / 150 : ℝ) ^ 60) ≤ 1 := by
      have hstep : (2 : ℝ) ^ 29 * (2 * ((60 + 1 : ℕ) : ℝ) * (53 / 150 : ℝ) ^ 60) ≤
          (2 : ℝ) ^ 29 * (2 * 61 * (1 / (2 : ℝ) ^ 90)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := mul_le_mul_of_nonneg_left h60 (by norm_num : (0 : ℝ) ≤ 2 * 61)
        push_cast; linarith
      have hnum : (2 : ℝ) ^ 29 * (2 * 61 * (1 / (2 : ℝ) ^ 90)) ≤ 1 := by norm_num
      linarith
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 29 by positivity]
  -- Step 2 (`k₀ ≥ 16266 ⇒ r ≥ 80 ⇒ 2^80 * Λ ≤ 1 ⇒ k₀ ≥ 202,998,658,633`)
  have hk2e11 : 202998658633 ≤ k₀ := by
    have hr80 : 80 ≤ r := by
      by_contra hlt
      have hle : r ≤ 80 := by omega
      have h10 : (53 / 50 : ℝ) ^ 10 ≤ 9 / 5 := by norm_num
      have h80 : (53 / 50 : ℝ) ^ 80 ≤ (9 / 5 : ℝ) ^ 8 := by
        rw [show (80 : ℕ) = 10 * 8 by decide, pow_mul]
        exact pow_le_pow_left₀ (by positivity) h10 8
      have h1 : ((r + 1 : ℕ) : ℝ) * (3 / 2 : ℝ) * (53 / 50 : ℝ) ^ r ≤
          80 * (3 / 2 : ℝ) * (9 / 5 : ℝ) ^ 8 := by
        have ha : ((r + 1 : ℕ) : ℝ) ≤ 80 := by exact_mod_cast (by omega : r + 1 ≤ 80)
        have hb : (53 / 50 : ℝ) ^ r ≤ (9 / 5 : ℝ) ^ 8 :=
          le_trans (pow_le_pow_right₀ (by norm_num) hle) h80
        exact mul_le_mul (by linarith) hb (by positivity) (by norm_num)
      have hnum : (80 : ℝ) * (3 / 2 : ℝ) * (9 / 5 : ℝ) ^ 8 < 16266 := by norm_num
      have hkR : (16266 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk16266
      linarith
    apply cf_step_to_2e11 hk16266 hΛ_pos
    have h2 := antitone_gap_bound (q := 53 / 150) (by norm_num) (by norm_num) (by omega : 1 ≤ 80) hr80
    have h10 : (53 / 150 : ℝ) ^ 10 ≤ 1 / (2 : ℝ) ^ 15 := by norm_num
    have h80 : (53 / 150 : ℝ) ^ 80 ≤ 1 / (2 : ℝ) ^ 120 := by
      rw [show (80 : ℕ) = 10 * 8 by decide, pow_mul]
      calc
        ((53 / 150 : ℝ) ^ 10) ^ 8 ≤ (1 / (2 : ℝ) ^ 15) ^ 8 := pow_le_pow_left₀ (by positivity) h10 8
        _ = 1 / (2 : ℝ) ^ 120 := by rw [one_div_pow, ← pow_mul]
    have hprod : (2 : ℝ) ^ 80 * (2 * ((80 + 1 : ℕ) : ℝ) * (53 / 150 : ℝ) ^ 80) ≤ 1 := by
      have hstep : (2 : ℝ) ^ 80 * (2 * ((80 + 1 : ℕ) : ℝ) * (53 / 150 : ℝ) ^ 80) ≤
          (2 : ℝ) ^ 80 * (2 * 81 * (1 / (2 : ℝ) ^ 120)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := mul_le_mul_of_nonneg_left h80 (by norm_num : (0 : ℝ) ≤ 2 * 81)
        push_cast; linarith
      have hnum : (2 : ℝ) ^ 80 * (2 * 81 * (1 / (2 : ℝ) ^ 120)) ≤ 1 := by norm_num
      linarith
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 80 by positivity]
  -- Step 3 (`k₀ ≥ 2e11 ⇒ r ≥ 120 ⇒ 2^149 * Λ ≤ 1 ⇒ k₀ ≥ 3.473e24`)
  have hk3e24 : 3473229337418774934657366 ≤ k₀ := by
    have hr120 : 120 ≤ r := by
      by_contra hlt
      have hle : r ≤ 120 := by omega
      have h10 : (53 / 50 : ℝ) ^ 10 ≤ 9 / 5 := by norm_num
      have h120 : (53 / 50 : ℝ) ^ 120 ≤ (9 / 5 : ℝ) ^ 12 := by
        rw [show (120 : ℕ) = 10 * 12 by decide, pow_mul]
        exact pow_le_pow_left₀ (by positivity) h10 12
      have h1 : ((r + 1 : ℕ) : ℝ) * (3 / 2 : ℝ) * (53 / 50 : ℝ) ^ r ≤
          120 * (3 / 2 : ℝ) * (9 / 5 : ℝ) ^ 12 := by
        have ha : ((r + 1 : ℕ) : ℝ) ≤ 120 := by exact_mod_cast (by omega : r + 1 ≤ 120)
        have hb : (53 / 50 : ℝ) ^ r ≤ (9 / 5 : ℝ) ^ 12 :=
          le_trans (pow_le_pow_right₀ (by norm_num) hle) h120
        exact mul_le_mul (by linarith) hb (by positivity) (by norm_num)
      have hnum : (120 : ℝ) * (3 / 2 : ℝ) * (9 / 5 : ℝ) ^ 12 < 202998658633 := by norm_num
      have hkR : (202998658633 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk2e11
      linarith
    apply cf_step_to_3e24 hk16266 hΛ_pos
    have h2 := antitone_gap_bound (q := 53 / 150) (by norm_num) (by norm_num) (by omega : 1 ≤ 120) hr120
    have h10 : (53 / 150 : ℝ) ^ 10 ≤ 1 / (2 : ℝ) ^ 15 := by norm_num
    have h120 : (53 / 150 : ℝ) ^ 120 ≤ 1 / (2 : ℝ) ^ 180 := by
      rw [show (120 : ℕ) = 10 * 12 by decide, pow_mul]
      calc
        ((53 / 150 : ℝ) ^ 10) ^ 12 ≤ (1 / (2 : ℝ) ^ 15) ^ 12 := pow_le_pow_left₀ (by positivity) h10 12
        _ = 1 / (2 : ℝ) ^ 180 := by rw [one_div_pow, ← pow_mul]
    have hprod : (2 : ℝ) ^ 149 * (2 * ((120 + 1 : ℕ) : ℝ) * (53 / 150 : ℝ) ^ 120) ≤ 1 := by
      have hstep : (2 : ℝ) ^ 149 * (2 * ((120 + 1 : ℕ) : ℝ) * (53 / 150 : ℝ) ^ 120) ≤
          (2 : ℝ) ^ 149 * (2 * 121 * (1 / (2 : ℝ) ^ 180)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := mul_le_mul_of_nonneg_left h120 (by norm_num : (0 : ℝ) ≤ 2 * 121)
        push_cast; linarith
      have hnum : (2 : ℝ) ^ 149 * (2 * 121 * (1 / (2 : ℝ) ^ 180)) ≤ 1 := by norm_num
      linarith
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 149 by positivity]
  -- Final contradiction combining `syracuse_cycle_strip_2105_period_le` + `hRhin133` at `k₀ ≥ 3.473e24`!
  have hper := syracuse_cycle_strip_2105_period_le hn hodd hk₀ hcyc₀ hprim₀ hamp
  have hr133 := hRhin133 k₀ S (by omega) hS_pos
  rw [abs_of_pos hΛ_pos] at hr133
  have hk_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) := by
    have := syrCycleMin_ge_917505_strip hn hodd hk₀ hcyc₀; positivity
  have hnmin_ge1 : (1 : ℝ) ≤ (nmin : ℝ) := by
    have := syrCycleMin_ge_917505_strip hn hodd hk₀ hcyc₀; exact_mod_cast (by omega : 1 ≤ nmin)
  -- From `10^(-13) * k₀^(-133/10) < k₀ / (3 * nmin)`: `nmin < (10^13 / 3) * k₀^(143/10)`
  have hnmin_lt : (nmin : ℝ) < ((10 : ℝ) ^ 13 / 3) * (k₀ : ℝ) ^ ((143 : ℝ) / 10) := by
    have hlt : (10 : ℝ) ^ (-13 : ℤ) * (k₀ : ℝ) ^ (-(133 / 10 : ℝ)) < (k₀ : ℝ) / (3 * (nmin : ℝ)) :=
      lt_of_le_of_lt hr133 hgap
    rw [lt_div_iff₀ (by positivity)] at hlt
    have h10 : (10 : ℝ) ^ (-13 : ℤ) = ((10 : ℝ) ^ 13)⁻¹ := by norm_num
    rw [h10] at hlt
    have hpow_k : (k₀ : ℝ) ^ (-(133 / 10 : ℝ)) * (k₀ : ℝ) ^ ((143 : ℝ) / 10) = (k₀ : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hmul := mul_lt_mul_of_pos_right hlt (show (0 : ℝ) < ((10 : ℝ) ^ 13 / 3) * (k₀ : ℝ) ^ ((143 : ℝ) / 10) by positivity)
    have hleft :
        ((10 : ℝ) ^ 13)⁻¹ * (k₀ : ℝ) ^ (-(133 / 10 : ℝ)) * (3 * (nmin : ℝ)) *
          (((10 : ℝ) ^ 13 / 3) * (k₀ : ℝ) ^ ((143 : ℝ) / 10)) = (k₀ : ℝ) * (nmin : ℝ) := by
      have h10ne : (10 : ℝ) ^ 13 ≠ 0 := by positivity
      calc
        _ = (((10 : ℝ) ^ 13)⁻¹ * (10 : ℝ) ^ 13) *
              ((k₀ : ℝ) ^ (-(133 / 10 : ℝ)) * (k₀ : ℝ) ^ ((143 : ℝ) / 10)) * (nmin : ℝ) := by ring
        _ = 1 * (k₀ : ℝ) * (nmin : ℝ) := by rw [inv_mul_cancel₀ h10ne, hpow_k]
        _ = (k₀ : ℝ) * (nmin : ℝ) := by ring
    rw [hleft] at hmul
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hk_pos)
  have hper_31 : (k₀ : ℝ) ≤ 70 * (nmin : ℝ) ^ ((31 : ℝ) / 500) := by
    have hmono := Real.rpow_le_rpow_of_exponent_le hnmin_ge1 (le_of_lt log_107_100_div_log_3_lt)
    linarith [mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 70)]
  -- Plug `hnmin_lt` into `hper_31`: `k₀^(567/5000) < 70 * (10^13 / 3)^(31/500)`
  have hcomb : (k₀ : ℝ) ^ ((567 : ℝ) / 5000) < 70 * ((10 : ℝ) ^ 13 / 3) ^ ((31 : ℝ) / 500) := by
    have h1 := Real.rpow_lt_rpow (le_of_lt hnmin_pos) hnmin_lt (by norm_num : (0 : ℝ) < 31 / 500)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hk_pos)] at h1
    have h2 : (k₀ : ℝ) < 70 * ((10 : ℝ) ^ 13 / 3) ^ ((31 : ℝ) / 500) *
        (k₀ : ℝ) ^ ((143 : ℝ) / 10 * ((31 : ℝ) / 500)) := by
      have := mul_lt_mul_of_pos_left h1 (by norm_num : (0 : ℝ) < 70)
      linarith
    have hsplit : (k₀ : ℝ) = (k₀ : ℝ) ^ ((567 : ℝ) / 5000) *
        (k₀ : ℝ) ^ ((143 : ℝ) / 10 * ((31 : ℝ) / 500)) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    conv_lhs at h2 => rw [hsplit]
    exact lt_of_mul_lt_mul_right h2 (by positivity)
  -- Compare against `10^(27783/10000)` vs `10^(26312/10000)`!
  have hlhs_gt : (10 : ℝ) ^ ((27783 : ℝ) / 10000) < (k₀ : ℝ) ^ ((567 : ℝ) / 5000) := by
    have hk_sq : (10 : ℝ) ^ 49 < (k₀ : ℝ) ^ 2 := by
      have hkR : (3473229337418774934657366 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk3e24
      have hnum : (10 : ℝ) ^ 49 < (3473229337418774934657366 : ℝ) ^ 2 := by norm_num
      nlinarith
    have h1 := Real.rpow_lt_rpow (by positivity) hk_sq (by norm_num : (0 : ℝ) < 567 / 10000)
    rw [← Real.rpow_natCast (10 : ℝ) 49, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (k₀ : ℝ) 2, ← Real.rpow_mul (le_of_lt hk_pos)] at h1
    have ha : ((49 : ℕ) : ℝ) * ((567 : ℝ) / 10000) = 27783 / 10000 := by norm_num
    have hb : ((2 : ℕ) : ℝ) * ((567 : ℝ) / 10000) = 567 / 5000 := by norm_num
    rwa [ha, hb] at h1
  have hrhs_lt : 70 * ((10 : ℝ) ^ 13 / 3) ^ ((31 : ℝ) / 500) < (10 : ℝ) ^ ((26312 : ℝ) / 10000) := by
    have h70 : (70 : ℝ) < (10 : ℝ) ^ ((185 : ℝ) / 100) := by
      have h20 : (70 : ℝ) ^ 20 < (10 : ℝ) ^ 37 := by norm_num
      have h1 := Real.rpow_lt_rpow (by positivity) h20 (by norm_num : (0 : ℝ) < 1 / 20)
      rw [← Real.rpow_natCast (70 : ℝ) 20, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (10 : ℝ) 37, ← Real.rpow_mul (by norm_num)] at h1
      have ha : ((20 : ℕ) : ℝ) * (1 / 20 : ℝ) = 1 := by norm_num
      have hb : ((37 : ℕ) : ℝ) * (1 / 20 : ℝ) = 185 / 100 := by norm_num
      rwa [ha, hb, Real.rpow_one] at h1
    have h103 : ((10 : ℝ) ^ 13 / 3) < (10 : ℝ) ^ ((63 : ℝ) / 5) := by
      have h5 : ((10 : ℝ) ^ 13 / 3) ^ 5 < (10 : ℝ) ^ 63 := by norm_num
      have h1 := Real.rpow_lt_rpow (by positivity) h5 (by norm_num : (0 : ℝ) < 1 / 5)
      rw [← Real.rpow_natCast ((10 : ℝ) ^ 13 / 3) 5, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (10 : ℝ) 63, ← Real.rpow_mul (by norm_num)] at h1
      have ha : ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 := by norm_num
      have hb : ((63 : ℕ) : ℝ) * (1 / 5 : ℝ) = 63 / 5 := by norm_num
      rwa [ha, hb, Real.rpow_one] at h1
    have hpow := Real.rpow_lt_rpow (by positivity) h103 (by norm_num : (0 : ℝ) < 31 / 500)
    rw [← Real.rpow_mul (by norm_num)] at hpow
    have hmul := mul_lt_mul'' h70 hpow (by positivity) (by positivity)
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10)] at hmul
    have hexp : (185 : ℝ) / 100 + (63 : ℝ) / 5 * ((31 : ℝ) / 500) = 26312 / 10000 := by norm_num
    rwa [hexp] at hmul
  have hcontra : (10 : ℝ) ^ ((26312 : ℝ) / 10000) < (10 : ℝ) ^ ((27783 : ℝ) / 10000) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  linarith

/-- Immediate Level-2 (`10 * syrCycleMax n₀ k ≤ 21 * syrCycleMin n₀ k`) corollary of Plateau I. -/
theorem no_nontrivial_cycle_amplitude_le_21_10_of_rhin133
    (hRhin133 : ∀ k S : ℕ, 1 ≤ k → 1 ≤ S →
      (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) ≤
        |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|)
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hamp : 10 * syrCycleMax n₀ k ≤ 21 * syrCycleMin n₀ k) : False :=
  no_nontrivial_cycle_amplitude_le_2105_of_rhin133 hRhin133 hn hodd hk hcyc (by omega)

/-- **Plateau II Elimination under Rhin-13.3 (`C = 427 / 200 = 2.135 < 2187 / 1024`)**:
given the linear-form lower bound `(10:ℝ)^(-13:ℤ) * k^(-(133/10:ℝ)) ≤ |S * log 2 - k * log 3|`,
NO nontrivial positive odd Syracuse cycle satisfies `200 * syrCycleMax n₀ k ≤ 427 * syrCycleMin n₀ k`!
Pushes `k₀` past `9.475 × 10^68` via `cf_step_to_16266` → `cf_step_to_2e11` → `cf_step_to_3e24` → `cf_step_to_9e68`. -/
theorem no_nontrivial_cycle_amplitude_le_2135_of_rhin133
    (hRhin133 : ∀ k S : ℕ, 1 ≤ k → 1 ≤ S →
      (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) ≤
        |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|)
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hamp : 200 * syrCycleMax n₀ k ≤ 427 * syrCycleMin n₀ k) : False := by
  obtain ⟨k₀, hk₀, _, hcyc₀, hprim₀, hmin_eq, hmax_eq⟩ := syrCycleMin_max_primitive hk hcyc
  rw [← hmin_eq, ← hmax_eq] at hamp
  set nmin := syrCycleMin n₀ k₀
  set S := syracuseExpSum k₀ n₀
  have hk2966 : 2966 ≤ k₀ := by
    by_contra hlt
    have := no_nontrivial_syracuse_cycle_lt_2966 (by omega) hodd hk₀ (by omega) hcyc₀
    omega
  have hpow : 3 ^ k₀ < 2 ^ S := syracuse_cycle_pow_lt hk₀ hcyc₀
  have hS_pos : 1 ≤ S := by
    by_contra h0; have hS0 : S = 0 := by omega
    rw [hS0, pow_zero] at hpow
    have : 1 ≤ 3 ^ k₀ := Nat.one_le_pow _ _ (by decide); omega
  have hΛ_pos : 0 < (S : ℝ) * Real.log 2 - (k₀ : ℝ) * Real.log 3 := real_log_sub_pos_of_pow_lt hpow
  have hgap : (S : ℝ) * Real.log 2 - (k₀ : ℝ) * Real.log 3 < (k₀ : ℝ) / (3 * (nmin : ℝ)) :=
    syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk₀ hcyc₀
  obtain ⟨r, hr1, h3prev, _, hk_strip⟩ := syracuse_cycle_strip_2135_exact hn hodd hk₀ hcyc₀ hprim₀ hamp
  -- Gap bound in terms of `r`: `Λ ≤ 2 * (r + 1) * (1343 / 3750)^r`
  have hΛ_r : (S : ℝ) * Real.log 2 - (k₀ : ℝ) * Real.log 3 ≤
      2 * ((r + 1 : ℕ) : ℝ) * (1343 / 3750 : ℝ) ^ r := by
    have h3r_n : (3 : ℝ) ^ r ≤ 3 * (nmin : ℝ) := by
      have hnat : 3 ^ r ≤ 3 * nmin := by
        rw [show r = (r - 1) + 1 by omega, pow_succ']; omega
      exact_mod_cast hnat
    have h3r_pos : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
    calc
      (S : ℝ) * Real.log 2 - (k₀ : ℝ) * Real.log 3
          ≤ (k₀ : ℝ) / (3 * (nmin : ℝ)) := le_of_lt hgap
      _ ≤ (k₀ : ℝ) / (3 : ℝ) ^ r := div_le_div_of_nonneg_left (Nat.cast_nonneg k₀) h3r_pos h3r_n
      _ ≤ (((r + 1 : ℕ) : ℝ) * 2 * (1343 / 1250 : ℝ) ^ r) / (3 : ℝ) ^ r :=
            div_le_div_of_nonneg_right hk_strip (le_of_lt h3r_pos)
      _ = 2 * ((r + 1 : ℕ) : ℝ) * (1343 / 3750 : ℝ) ^ r := by
            rw [mul_div_assoc, ← div_pow, show ((1343 / 1250 : ℝ) / 3) = 1343 / 3750 by norm_num]; ring
  -- Step 1 (`k₀ ≥ 2966 ⇒ r ≥ 48 ⇒ 2^29 * Λ ≤ 1 ⇒ k₀ ≥ 16266`)
  have hk16266 : 16266 ≤ k₀ := by
    have hr48 : 48 ≤ r := by
      by_contra hlt
      have hle : r ≤ 47 := by omega
      have h8 : (1343 / 1250 : ℝ) ^ 8 ≤ 89 / 50 := by norm_num
      have h7 : (1343 / 1250 : ℝ) ^ 7 ≤ 83 / 50 := by norm_num
      have h47 : (1343 / 1250 : ℝ) ^ 47 ≤ (89 / 50 : ℝ) ^ 5 * (83 / 50 : ℝ) := by
        rw [show (47 : ℕ) = 8 * 5 + 7 by decide, pow_add, pow_mul]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) h8 5) h7 (by positivity) (by positivity)
      have h1 : ((r + 1 : ℕ) : ℝ) * 2 * (1343 / 1250 : ℝ) ^ r ≤
          48 * 2 * ((89 / 50 : ℝ) ^ 5 * (83 / 50 : ℝ)) := by
        have ha : ((r + 1 : ℕ) : ℝ) ≤ 48 := by exact_mod_cast (by omega : r + 1 ≤ 48)
        have hb : (1343 / 1250 : ℝ) ^ r ≤ (89 / 50 : ℝ) ^ 5 * (83 / 50 : ℝ) :=
          le_trans (pow_le_pow_right₀ (by norm_num) hle) h47
        exact mul_le_mul (by linarith) hb (by positivity) (by norm_num)
      have hnum : (48 : ℝ) * 2 * ((89 / 50 : ℝ) ^ 5 * (83 / 50 : ℝ)) < 2966 := by norm_num
      have hkR : (2966 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk2966
      linarith
    apply cf_step_to_16266 (by omega) hΛ_pos
    have h2 := antitone_gap_bound (q := 1343 / 3750) (by norm_num) (by norm_num) (by omega : 1 ≤ 48) hr48
    have h8 : (1343 / 3750 : ℝ) ^ 8 ≤ 1 / (2 : ℝ) ^ 11 := by norm_num
    have h48 : (1343 / 3750 : ℝ) ^ 48 ≤ 1 / (2 : ℝ) ^ 66 := by
      rw [show (48 : ℕ) = 8 * 6 by decide, pow_mul]
      calc
        ((1343 / 3750 : ℝ) ^ 8) ^ 6 ≤ (1 / (2 : ℝ) ^ 11) ^ 6 := pow_le_pow_left₀ (by positivity) h8 6
        _ = 1 / (2 : ℝ) ^ 66 := by rw [one_div_pow, ← pow_mul]
    have hprod : (2 : ℝ) ^ 29 * (2 * ((48 + 1 : ℕ) : ℝ) * (1343 / 3750 : ℝ) ^ 48) ≤ 1 := by
      have hstep : (2 : ℝ) ^ 29 * (2 * ((48 + 1 : ℕ) : ℝ) * (1343 / 3750 : ℝ) ^ 48) ≤
          (2 : ℝ) ^ 29 * (2 * 49 * (1 / (2 : ℝ) ^ 66)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h49 : ((48 + 1 : ℕ) : ℝ) = 49 := by norm_num
        rw [h49]
        exact mul_le_mul_of_nonneg_left h48 (by norm_num : (0 : ℝ) ≤ 2 * 49)
      have hnum : (2 : ℝ) ^ 29 * (2 * 49 * (1 / (2 : ℝ) ^ 66)) ≤ 1 := by norm_num
      exact le_trans hstep hnum
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans hΛ_r h2) (by positivity)) hprod
  -- Step 2 (`k₀ ≥ 16266 ⇒ r ≥ 67 ⇒ 2^80 * Λ ≤ 1 ⇒ k₀ ≥ 202,998,658,633`)
  have hk2e11 : 202998658633 ≤ k₀ := by
    have hr67 : 67 ≤ r := by
      by_contra hlt
      have hle : r ≤ 66 := by omega
      have h11 : (1343 / 1250 : ℝ) ^ 11 ≤ 221 / 100 := by norm_num
      have h66 : (1343 / 1250 : ℝ) ^ 66 ≤ (221 / 100 : ℝ) ^ 6 := by
        rw [show (66 : ℕ) = 11 * 6 by decide, pow_mul]
        exact pow_le_pow_left₀ (by positivity) h11 6
      have h1 : ((r + 1 : ℕ) : ℝ) * 2 * (1343 / 1250 : ℝ) ^ r ≤
          67 * 2 * (221 / 100 : ℝ) ^ 6 := by
        have ha : ((r + 1 : ℕ) : ℝ) ≤ 67 := by exact_mod_cast (by omega : r + 1 ≤ 67)
        have hb : (1343 / 1250 : ℝ) ^ r ≤ (221 / 100 : ℝ) ^ 6 :=
          le_trans (pow_le_pow_right₀ (by norm_num) hle) h66
        exact mul_le_mul (by linarith only [ha]) hb (by positivity) (by norm_num)
      have hnum : (67 : ℝ) * 2 * (221 / 100 : ℝ) ^ 6 < 16266 := by norm_num
      have hkR : (16266 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk16266
      exact lt_irrefl _ (lt_of_le_of_lt (le_trans hkR (le_trans hk_strip h1)) hnum)
    apply cf_step_to_2e11 hk16266 hΛ_pos
    have h2 := antitone_gap_bound (q := 1343 / 3750) (by norm_num) (by norm_num) (by omega : 1 ≤ 67) hr67
    have h5 : (1343 / 3750 : ℝ) ^ 5 ≤ 1 / (2 : ℝ) ^ 7 := by norm_num
    have h65 : (1343 / 3750 : ℝ) ^ 65 ≤ 1 / (2 : ℝ) ^ 91 := by
      rw [show (65 : ℕ) = 5 * 13 by decide, pow_mul]
      calc
        ((1343 / 3750 : ℝ) ^ 5) ^ 13 ≤ (1 / (2 : ℝ) ^ 7) ^ 13 := pow_le_pow_left₀ (by positivity) h5 13
        _ = 1 / (2 : ℝ) ^ 91 := by rw [one_div_pow, ← pow_mul]
    have h67 : (1343 / 3750 : ℝ) ^ 67 ≤ 1 / (2 : ℝ) ^ 91 :=
      le_trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : 65 ≤ 67)) h65
    have hprod : (2 : ℝ) ^ 80 * (2 * ((67 + 1 : ℕ) : ℝ) * (1343 / 3750 : ℝ) ^ 67) ≤ 1 := by
      have hstep : (2 : ℝ) ^ 80 * (2 * ((67 + 1 : ℕ) : ℝ) * (1343 / 3750 : ℝ) ^ 67) ≤
          (2 : ℝ) ^ 80 * (2 * 68 * (1 / (2 : ℝ) ^ 91)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h68 : ((67 + 1 : ℕ) : ℝ) = 68 := by norm_num
        rw [h68]
        exact mul_le_mul_of_nonneg_left h67 (by norm_num : (0 : ℝ) ≤ 2 * 68)
      have hnum : (2 : ℝ) ^ 80 * (2 * 68 * (1 / (2 : ℝ) ^ 91)) ≤ 1 := by norm_num
      exact le_trans hstep hnum
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans hΛ_r h2) (by positivity)) hprod
  -- Step 3 (`k₀ ≥ 2e11 ⇒ r ≥ 120 ⇒ 2^149 * Λ ≤ 1 ⇒ k₀ ≥ 3.473e24`)
  have hk3e24 : 3473229337418774934657366 ≤ k₀ := by
    have hr120 : 120 ≤ r := by
      by_contra hlt
      have hle : r ≤ 120 := by omega
      have h10 : (1343 / 1250 : ℝ) ^ 10 ≤ 41 / 20 := by norm_num
      have h120 : (1343 / 1250 : ℝ) ^ 120 ≤ (41 / 20 : ℝ) ^ 12 := by
        rw [show (120 : ℕ) = 10 * 12 by decide, pow_mul]
        exact pow_le_pow_left₀ (by positivity) h10 12
      have h1 : ((r + 1 : ℕ) : ℝ) * 2 * (1343 / 1250 : ℝ) ^ r ≤
          120 * 2 * (41 / 20 : ℝ) ^ 12 := by
        have ha : ((r + 1 : ℕ) : ℝ) ≤ 120 := by exact_mod_cast (by omega : r + 1 ≤ 120)
        have hb : (1343 / 1250 : ℝ) ^ r ≤ (41 / 20 : ℝ) ^ 12 :=
          le_trans (pow_le_pow_right₀ (by norm_num) hle) h120
        exact mul_le_mul (by linarith only [ha]) hb (by positivity) (by norm_num)
      have hnum : (120 : ℝ) * 2 * (41 / 20 : ℝ) ^ 12 < 202998658633 := by norm_num
      have hkR : (202998658633 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk2e11
      exact lt_irrefl _ (lt_of_le_of_lt (le_trans hkR (le_trans hk_strip h1)) hnum)
    apply cf_step_to_3e24 hk16266 hΛ_pos
    have h2 := antitone_gap_bound (q := 1343 / 3750) (by norm_num) (by norm_num) (by omega : 1 ≤ 120) hr120
    have h10 : (1343 / 3750 : ℝ) ^ 10 ≤ 1 / (2 : ℝ) ^ 14 := by norm_num
    have h120 : (1343 / 3750 : ℝ) ^ 120 ≤ 1 / (2 : ℝ) ^ 168 := by
      rw [show (120 : ℕ) = 10 * 12 by decide, pow_mul]
      calc
        ((1343 / 3750 : ℝ) ^ 10) ^ 12 ≤ (1 / (2 : ℝ) ^ 14) ^ 12 := pow_le_pow_left₀ (by positivity) h10 12
        _ = 1 / (2 : ℝ) ^ 168 := by rw [one_div_pow, ← pow_mul]
    have hprod : (2 : ℝ) ^ 149 * (2 * ((120 + 1 : ℕ) : ℝ) * (1343 / 3750 : ℝ) ^ 120) ≤ 1 := by
      have hstep : (2 : ℝ) ^ 149 * (2 * ((120 + 1 : ℕ) : ℝ) * (1343 / 3750 : ℝ) ^ 120) ≤
          (2 : ℝ) ^ 149 * (2 * 121 * (1 / (2 : ℝ) ^ 168)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h121 : ((120 + 1 : ℕ) : ℝ) = 121 := by norm_num
        rw [h121]
        exact mul_le_mul_of_nonneg_left h120 (by norm_num : (0 : ℝ) ≤ 2 * 121)
      have hnum : (2 : ℝ) ^ 149 * (2 * 121 * (1 / (2 : ℝ) ^ 168)) ≤ 1 := by norm_num
      exact le_trans hstep hnum
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans hΛ_r h2) (by positivity)) hprod
  -- Step 4 (`k₀ ≥ 3.473e24 ⇒ r ≥ 440 ⇒ 2^600 * Λ ≤ 1 ⇒ k₀ ≥ 9.475e68` via CF `#143`!)
  have hk9e68 : 947536599007220656057615169807932347037770692536181482182292692607829 ≤ k₀ := by
    have hr440 : 440 ≤ r := by
      by_contra hlt
      have hle : r ≤ 440 := by omega
      have h10 : (1343 / 1250 : ℝ) ^ 10 ≤ 41 / 20 := by norm_num
      have h11 : (41 / 20 : ℝ) ^ 11 ≤ 2704 := by norm_num
      have h440 : (1343 / 1250 : ℝ) ^ 440 ≤ (2704 : ℝ) ^ 4 := by
        rw [show (440 : ℕ) = 10 * (11 * 4) by decide, pow_mul, pow_mul]
        calc
          (((1343 / 1250 : ℝ) ^ 10) ^ 11) ^ 4 ≤ ((41 / 20 : ℝ) ^ 11) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h10 11) 4
          _ ≤ (2704 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h11 4
      have h1 : ((r + 1 : ℕ) : ℝ) * 2 * (1343 / 1250 : ℝ) ^ r ≤
          441 * 2 * (2704 : ℝ) ^ 4 := by
        have ha : ((r + 1 : ℕ) : ℝ) ≤ 441 := by exact_mod_cast (by omega : r + 1 ≤ 441)
        have hb : (1343 / 1250 : ℝ) ^ r ≤ (2704 : ℝ) ^ 4 :=
          le_trans (pow_le_pow_right₀ (by norm_num) hle) h440
        exact mul_le_mul (by linarith) hb (by positivity) (by norm_num)
      have hnum : (441 : ℝ) * 2 * (2704 : ℝ) ^ 4 < 3473229337418774934657366 := by norm_num
      have hkR : (3473229337418774934657366 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk3e24
      linarith
    apply cf_step_to_9e68 hk3e24 hΛ_pos
    have h2 := antitone_gap_bound (q := 1343 / 3750) (by norm_num) (by norm_num) (by omega : 1 ≤ 440) hr440
    have h10 : (1343 / 3750 : ℝ) ^ 10 ≤ 1 / (2 : ℝ) ^ 14 := by norm_num
    have h440 : (1343 / 3750 : ℝ) ^ 440 ≤ 1 / (2 : ℝ) ^ 616 := by
      rw [show (440 : ℕ) = 10 * 44 by decide, pow_mul]
      calc
        ((1343 / 3750 : ℝ) ^ 10) ^ 44 ≤ (1 / (2 : ℝ) ^ 14) ^ 44 := pow_le_pow_left₀ (by positivity) h10 44
        _ = 1 / (2 : ℝ) ^ 616 := by rw [one_div_pow, ← pow_mul]
    have h2_600_pos : (0 : ℝ) < (2 : ℝ) ^ 600 := pow_pos (by norm_num) 600
    have hprod : (2 : ℝ) ^ 600 * (2 * ((440 + 1 : ℕ) : ℝ) * (1343 / 3750 : ℝ) ^ 440) ≤ 1 := by
      have hstep : (2 : ℝ) ^ 600 * (2 * ((440 + 1 : ℕ) : ℝ) * (1343 / 3750 : ℝ) ^ 440) ≤
          (2 : ℝ) ^ 600 * (2 * 441 * (1 / (2 : ℝ) ^ 616)) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt h2_600_pos)
        have h441 : ((440 + 1 : ℕ) : ℝ) = 441 := by norm_num
        rw [h441]
        exact mul_le_mul_of_nonneg_left h440 (by norm_num : (0 : ℝ) ≤ 2 * 441)
      have hsimp : (2 : ℝ) ^ 600 * (2 * 441 * (1 / (2 : ℝ) ^ 616)) = 882 / (2 : ℝ) ^ 16 := by
        rw [show (616 : ℕ) = 600 + 16 by decide, pow_add]
        set X : ℝ := (2 : ℝ) ^ 600
        have hX : X ≠ 0 := ne_of_gt h2_600_pos
        field_simp [hX]; ring
      have hnum : (882 : ℝ) / (2 : ℝ) ^ 16 ≤ 1 := by norm_num
      exact le_trans (le_trans hstep (le_of_eq hsimp)) hnum
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans hΛ_r h2) (le_of_lt h2_600_pos)) hprod
  -- Final contradiction combining `syracuse_cycle_strip_2135_period_le` + `hRhin133` at `k₀ ≥ 9.475e68`!
  have hper := syracuse_cycle_strip_2135_period_le hn hodd hk₀ hcyc₀ hprim₀ hamp
  have hr133 := hRhin133 k₀ S (by omega) hS_pos
  rw [abs_of_pos hΛ_pos] at hr133
  have hk_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) := by
    have := syrCycleMin_ge_917505_strip hn hodd hk₀ hcyc₀; positivity
  have hnmin_ge1 : (1 : ℝ) ≤ (nmin : ℝ) := by
    have := syrCycleMin_ge_917505_strip hn hodd hk₀ hcyc₀; exact_mod_cast (by omega : 1 ≤ nmin)
  have hnmin_lt : (nmin : ℝ) < ((10 : ℝ) ^ 13 / 3) * (k₀ : ℝ) ^ ((143 : ℝ) / 10) := by
    have hlt : (10 : ℝ) ^ (-13 : ℤ) * (k₀ : ℝ) ^ (-(133 / 10 : ℝ)) < (k₀ : ℝ) / (3 * (nmin : ℝ)) :=
      lt_of_le_of_lt hr133 hgap
    rw [lt_div_iff₀ (by positivity)] at hlt
    have h10 : (10 : ℝ) ^ (-13 : ℤ) = ((10 : ℝ) ^ 13)⁻¹ := by norm_num
    rw [h10] at hlt
    have hpow_k : (k₀ : ℝ) ^ (-(133 / 10 : ℝ)) * (k₀ : ℝ) ^ ((143 : ℝ) / 10) = (k₀ : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hmul := mul_lt_mul_of_pos_right hlt (show (0 : ℝ) < ((10 : ℝ) ^ 13 / 3) * (k₀ : ℝ) ^ ((143 : ℝ) / 10) by positivity)
    have hleft :
        ((10 : ℝ) ^ 13)⁻¹ * (k₀ : ℝ) ^ (-(133 / 10 : ℝ)) * (3 * (nmin : ℝ)) *
          (((10 : ℝ) ^ 13 / 3) * (k₀ : ℝ) ^ ((143 : ℝ) / 10)) = (k₀ : ℝ) * (nmin : ℝ) := by
      have h10ne : (10 : ℝ) ^ 13 ≠ 0 := by positivity
      calc
        _ = (((10 : ℝ) ^ 13)⁻¹ * (10 : ℝ) ^ 13) *
              ((k₀ : ℝ) ^ (-(133 / 10 : ℝ)) * (k₀ : ℝ) ^ ((143 : ℝ) / 10)) * (nmin : ℝ) := by ring
        _ = 1 * (k₀ : ℝ) * (nmin : ℝ) := by rw [inv_mul_cancel₀ h10ne, hpow_k]
        _ = (k₀ : ℝ) * (nmin : ℝ) := by ring
    rw [hleft] at hmul
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hk_pos)
  have hper_e : (k₀ : ℝ) ≤ 1400 * (nmin : ℝ) ^ ((6583 : ℝ) / 100000) := by
    have hmono := Real.rpow_le_rpow_of_exponent_le hnmin_ge1 (le_of_lt log_43_40_div_log_3_lt)
    exact le_trans hper (mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 1400))
  have hcomb : (k₀ : ℝ) ^ ((58631 : ℝ) / 1000000) <
      1400 * ((10 : ℝ) ^ 13 / 3) ^ ((6583 : ℝ) / 100000) := by
    have h1 := Real.rpow_lt_rpow (le_of_lt hnmin_pos) hnmin_lt (by norm_num : (0 : ℝ) < 6583 / 100000)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hk_pos)] at h1
    have h2 : (k₀ : ℝ) < 1400 * ((10 : ℝ) ^ 13 / 3) ^ ((6583 : ℝ) / 100000) *
        (k₀ : ℝ) ^ ((143 : ℝ) / 10 * ((6583 : ℝ) / 100000)) := by
      have hm := mul_lt_mul_of_pos_left h1 (by norm_num : (0 : ℝ) < 1400)
      rw [← mul_assoc] at hm
      exact lt_of_le_of_lt hper_e hm
    have hsplit : (k₀ : ℝ) = (k₀ : ℝ) ^ ((58631 : ℝ) / 1000000) *
        (k₀ : ℝ) ^ ((143 : ℝ) / 10 * ((6583 : ℝ) / 100000)) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    conv_lhs at h2 => rw [hsplit]
    exact lt_of_mul_lt_mul_right h2 (by positivity)
  have hlhs_ge : (10 : ℝ) ^ ((3986908 : ℝ) / 1000000) ≤ (k₀ : ℝ) ^ ((58631 : ℝ) / 1000000) := by
    have hk10 : (10 : ℝ) ^ 68 ≤ (k₀ : ℝ) := by
      have hbase : 10 ^ 68 ≤ 947536599007220656057615169807932347037770692536181482182292692607829 :=
        Nat.le_of_ble_eq_true rfl
      have hnat : 10 ^ 68 ≤ k₀ := le_trans hbase hk9e68
      have hcast := Nat.cast_le (α := ℝ).mpr hnat
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
    have h1 := Real.rpow_le_rpow (by positivity) hk10 (by norm_num : (0 : ℝ) ≤ 58631 / 1000000)
    rw [← Real.rpow_natCast (10 : ℝ) 68, ← Real.rpow_mul (by norm_num)] at h1
    have ha : ((68 : ℕ) : ℝ) * ((58631 : ℝ) / 1000000) = 3986908 / 1000000 := by norm_num
    rwa [ha] at h1
  have hrhs_lt : 1400 * ((10 : ℝ) ^ 13 / 3) ^ ((6583 : ℝ) / 100000) <
      (10 : ℝ) ^ ((3979458 : ℝ) / 1000000) := by
    have h1400 : (1400 : ℝ) < (10 : ℝ) ^ ((315 : ℝ) / 100) := by
      have h20 : (1400 : ℝ) ^ 20 < (10 : ℝ) ^ 63 := by norm_num
      have h1 := Real.rpow_lt_rpow (by positivity) h20 (by norm_num : (0 : ℝ) < 1 / 20)
      rw [← Real.rpow_natCast (1400 : ℝ) 20, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (10 : ℝ) 63, ← Real.rpow_mul (by norm_num)] at h1
      have ha : ((20 : ℕ) : ℝ) * (1 / 20 : ℝ) = 1 := by norm_num
      have hb : ((63 : ℕ) : ℝ) * (1 / 20 : ℝ) = 315 / 100 := by norm_num
      rwa [ha, hb, Real.rpow_one] at h1
    have h103 : ((10 : ℝ) ^ 13 / 3) < (10 : ℝ) ^ ((63 : ℝ) / 5) := by
      have h5 : ((10 : ℝ) ^ 13 / 3) ^ 5 < (10 : ℝ) ^ 63 := by norm_num
      have h1 := Real.rpow_lt_rpow (by positivity) h5 (by norm_num : (0 : ℝ) < 1 / 5)
      rw [← Real.rpow_natCast ((10 : ℝ) ^ 13 / 3) 5, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (10 : ℝ) 63, ← Real.rpow_mul (by norm_num)] at h1
      have ha : ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 := by norm_num
      have hb : ((63 : ℕ) : ℝ) * (1 / 5 : ℝ) = 63 / 5 := by norm_num
      rwa [ha, hb, Real.rpow_one] at h1
    have hpow := Real.rpow_lt_rpow (by positivity) h103 (by norm_num : (0 : ℝ) < 6583 / 100000)
    rw [← Real.rpow_mul (by norm_num)] at hpow
    have hmul := mul_lt_mul'' h1400 hpow (by positivity) (by positivity)
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10)] at hmul
    have hexp : (315 : ℝ) / 100 + (63 : ℝ) / 5 * ((6583 : ℝ) / 100000) = 3979458 / 1000000 := by norm_num
    rwa [hexp] at hmul
  have hcontra : (10 : ℝ) ^ ((3979458 : ℝ) / 1000000) < (10 : ℝ) ^ ((3986908 : ℝ) / 1000000) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  exact lt_irrefl _ (lt_trans hcontra (lt_of_le_of_lt hlhs_ge (lt_trans hcomb hrhs_lt)))

/-- **UNCONDITIONAL Plateau I Elimination (`C = 421 / 200 = 2.105`)**:
discharging `hRhin133` via `Collatz.RhinLog23.rhin_linear_form_log2_log3`, NO nontrivial positive
odd Syracuse cycle (arbitrary period `k`, arbitrary wave count `m`, no primitivity required)
satisfies `200 * syrCycleMax n₀ k ≤ 421 * syrCycleMin n₀ k`. -/
theorem no_nontrivial_cycle_amplitude_le_2105
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hamp : 200 * syrCycleMax n₀ k ≤ 421 * syrCycleMin n₀ k) : False :=
  no_nontrivial_cycle_amplitude_le_2105_of_rhin133 rhin_linear_form_log2_log3 hn hodd hk hcyc hamp

/-- **UNCONDITIONAL Level-2 Elimination (`C = 21 / 10 = 2.10`)**:
NO nontrivial positive odd Syracuse cycle satisfies `10 * syrCycleMax n₀ k ≤ 21 * syrCycleMin n₀ k`. -/
theorem no_nontrivial_cycle_amplitude_le_21_10
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hamp : 10 * syrCycleMax n₀ k ≤ 21 * syrCycleMin n₀ k) : False :=
  no_nontrivial_cycle_amplitude_le_21_10_of_rhin133 rhin_linear_form_log2_log3 hn hodd hk hcyc hamp

/-- **UNCONDITIONAL Plateau II Elimination (`C = 427 / 200 = 2.135 < 2187 / 1024`)**:
discharging `hRhin133` via `Collatz.RhinLog23.rhin_linear_form_log2_log3`, NO nontrivial positive
odd Syracuse cycle (arbitrary period `k`, arbitrary wave count `m`, no primitivity required)
satisfies `200 * syrCycleMax n₀ k ≤ 427 * syrCycleMin n₀ k`! -/
theorem no_nontrivial_cycle_amplitude_le_2135
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hamp : 200 * syrCycleMax n₀ k ≤ 427 * syrCycleMin n₀ k) : False :=
  no_nontrivial_cycle_amplitude_le_2135_of_rhin133 rhin_linear_form_log2_log3 hn hodd hk hcyc hamp

end Rhin133Elimination

end
