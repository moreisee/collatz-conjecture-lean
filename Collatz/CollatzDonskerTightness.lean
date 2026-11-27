module

public import Collatz.CollatzCLT
public import Collatz.Density

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Collatz Donsker Invariance Principle: Tier 1 & Tier 2
## Quantitative Finite-Dimensional Brownian Motion CLT, Tuple-Level CRT, Etemadi Tightness, and Diffusive-Scale Uniform FLLN Envelope

This module establishes Tiers 1 and 2 of the unconditional Collatz Donsker Invariance Principle
(`research/collatz_donsker_blueprint.md`, Report V PASS) using purely elementary finite sums and
single-variable calculus (no measure-theoretic machinery, no infinite series, no integral API, and
default compiler options):

1. **Tier 1 (`donsker_fin_dim_clt_walk_dyadic`, `donsker_fin_dim_clt_walk`, `donsker_fin_dim_clt`)**:
   For every `K ≥ 1` and strictly increasing `0 < t_0 < ... < t_{K-1} < 1 / log(4/3)`,
   uniformly over ALL `a : Fin K → ℝ`, the `K` normalized Syracuse walk and log-orbit increments
   converge jointly to `∏ r, gaussianCDF (a r)` with explicit quantitative rate `C_t / √(log X)`.
2. **Tuple-Level `2`-Adic CRT (`tv_tuple_base_dyadicOddMod3`) & Finite-Sum Etemadi Maximal
   Inequality (`syrTupleLaw_etemadi_maximal`, `syrTupleLaw_max_dev_tail`)**:
   Power-saving `34 * Y^(-1/100)` coupling for arbitrary tuple predicates on `syracuseVals m N`,
   and exact-constant-`3` Etemadi maximal inequality yielding sub-Gaussian maximal deviation bounds.
3. **Tier 2 (`collatz_donsker_tightness_walk`, `collatz_donsker_tightness`,
   `collatz_sup_dev_tail`, `collatz_diffusive_flln_envelope_odd_Icc`,
   `collatz_diffusive_flln_envelope_natDensityOne`)**:
   `K`-uniform exponential modulus-of-continuity tightness for every `0 < c < 1 / log(4/3)` and
   `K ≥ ⌈25 c log 2 / (1 - c log(4/3))⌉₊ + 2` (with universal `K`-independent mixing parameter `ρ₀`),
   upgrading the functional law of large numbers from linear `± δ log n` to the sharp diffusive
   Brownian envelope `± ω(n) √(log n)` in natural density `1`.
-/

noncomputable section

open scoped BigOperators

/-! ### Section 1: Elementary Helpers, Product Factorization, and Tier 1 Quantitative Finite-Dimensional CLT -/

@[expose] public section

section Tier1FinDimCLT

private theorem log_two_pos_dk : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

private theorem log_two_lt_one_dk : Real.log 2 < 1 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h2 := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h1
  rwa [Real.log_exp] at h2

private theorem log_three_lt_two_dk : Real.log 3 < 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h2 : (3 : ℝ) < Real.exp 2 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have h3 := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) h2
  rwa [Real.log_exp] at h3

private theorem log_four_thirds_pos_dk : (0 : ℝ) < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)

private theorem log_four_thirds_lt_one_dk : Real.log (4 / 3 : ℝ) < 1 := by
  have h1 : (4 / 3 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h2 := Real.log_lt_log (by norm_num : (0 : ℝ) < 4 / 3) h1
  rwa [Real.log_exp] at h2

private theorem log_four_thirds_eq_dk : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  push_cast; ring

private theorem log_two_gt_half_dk : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rw [Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h2
  push_cast at h2; linarith

private theorem tvBeta_bounds_dk : (1 / 100 : ℝ) < tvBeta ∧ tvBeta < 1 / 2 := by
  unfold tvBeta
  have hlpos := log_two_pos_dk
  have hl1 := log_two_lt_one_dk
  have hlhalf := log_two_gt_half_dk
  constructor
  · rw [lt_div_iff₀ hlpos]; linarith
  · rw [div_lt_iff₀ hlpos]; linarith

private theorem prod_le_one_of_mem_dk {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg0 : ∀ i ∈ s, 0 ≤ g i) (hg1 : ∀ i ∈ s, g i ≤ 1) : ∏ i ∈ s, g i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 := ih (fun i hi => hg0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg1 i (Finset.mem_insert_of_mem hi))
      have h2 := Finset.prod_nonneg (fun i hi => hg0 i (Finset.mem_insert_of_mem hi))
      nlinarith [hg0 a (Finset.mem_insert_self a s), hg1 a (Finset.mem_insert_self a s)]

private theorem forall₂_iff_getElem_dk {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β},
      List.Forall₂ R l₁ l₂ ↔
        ∃ h : l₁.length = l₂.length, ∀ (i : ℕ) (hi : i < l₁.length), R l₁[i] (l₂[i]'(h ▸ hi))
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | a :: as, b :: bs => by
      rw [List.forall₂_cons, forall₂_iff_getElem_dk]
      constructor
      · rintro ⟨hab, hlen, hget⟩
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => simpa using hab
        | succ i => simpa using hget i (by simp at hi; omega)
      · rintro ⟨hlen, hget⟩
        have hlen' : as.length = bs.length := by simp at hlen; omega
        refine ⟨hget 0 (by simp), hlen', fun i hi => hget (i + 1) (by simp; omega)⟩

private theorem syrSumExp_mul_const_dk (m : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {v : ℕ → ℝ} (_hv0 : ∀ S, 0 ≤ v S) (hv1 : ∀ S, v S ≤ 1) :
    syrSumExp m (fun S => c * v S) = c * syrSumExp m v := by
  by_cases h0 : c = 0
  · subst h0
    have htr : syrSumExpTrunc m (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
      funext L; unfold syrSumExpTrunc; simp
    unfold syrSumExp
    simp only [zero_mul, htr, Set.range_const, csSup_singleton]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm h0)
    have hbdd_v : BddAbove (Set.range (syrSumExpTrunc m v)) :=
      ⟨1, by rintro _ ⟨L, rfl⟩; exact syrSumExpTrunc_le_one m hv1 L⟩
    have hbdd_cv : BddAbove (Set.range (syrSumExpTrunc m (fun S => c * v S))) :=
      ⟨1, by
        rintro _ ⟨L, rfl⟩
        exact syrSumExpTrunc_le_one m (fun S => by nlinarith [_hv0 S, hv1 S]) L⟩
    have htr_eq : ∀ L, syrSumExpTrunc m (fun S => c * v S) L = c * syrSumExpTrunc m v L := by
      intro L; unfold syrSumExpTrunc
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
    apply le_antisymm
    · unfold syrSumExp
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨L, rfl⟩; rw [htr_eq L]
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd_v ⟨L, rfl⟩) hc0
    · rw [← le_div_iff₀' hc_pos]
      unfold syrSumExp
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨L, rfl⟩
      rw [le_div_iff₀' hc_pos, ← htr_eq L]
      exact le_csSup hbdd_cv ⟨L, rfl⟩

/-- **Exact Product Factorization of `syrProcessLaw` on Rectangles (`syrProcessLaw_rect`)**:
For any list of block lengths `ds` and coordinate predicates `Ps` of matching length,
the probability under `syrProcessLaw ds` that every coordinate satisfies its predicate equals
the product of the 1D `syrSumLaw` probabilities. -/
theorem syrProcessLaw_rect : ∀ (ds : List ℕ) (Ps : List (ℕ → Prop)),
    ds.length = Ps.length →
    syrProcessLaw ds (fun xs => List.Forall₂ (fun P x => P x) Ps xs) =
      (List.zipWith (fun d P => syrSumLaw d P) ds Ps).prod
  | [], [], _ => by
      unfold syrProcessLaw syrProcessExp
      simp
  | d :: ds, P :: Ps, hlen => by
      classical
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hih := syrProcessLaw_rect ds Ps hlen
      unfold syrProcessLaw at hih
      unfold syrProcessLaw syrProcessExp
      simp only [List.zipWith_cons_cons, List.prod_cons]
      have hinner : ∀ s : ℕ,
          syrProcessExp ds (fun rest => if List.Forall₂ (fun P x => P x) (P :: Ps) (s :: rest) then 1 else 0) =
            (List.zipWith (fun d P => syrSumLaw d P) ds Ps).prod * (if P s then 1 else 0) := by
        intro s
        by_cases hPs : P s
        · simp only [hPs, List.forall₂_cons, true_and, ↓reduceIte, mul_one]
          rw [← hih]; congr 1; funext rest
          by_cases hF : List.Forall₂ (fun P x => P x) Ps rest
          · simp [hF]
          · simp [hF]
        · simp only [hPs, List.forall₂_cons, false_and, ↓reduceIte, mul_zero]
          have hzero : ∀ (ls : List ℕ), syrProcessExp ls (fun _ => (0 : ℝ)) = 0 := by
            intro ls; induction ls with
            | nil => rfl
            | cons d' ls' ih' =>
                unfold syrProcessExp
                have hfun : (fun _ : ℕ => syrProcessExp ls' (fun _ => (0 : ℝ))) = fun _ => (0 : ℝ) := by
                  funext _; exact ih'
                rw [hfun]
                have htr : syrSumExpTrunc d' (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
                  funext L; unfold syrSumExpTrunc; simp
                unfold syrSumExp; rw [htr, Set.range_const, csSup_singleton]
          exact hzero ds
      have hgoal_eq : (syrSumExp d fun s => syrProcessExp ds
            (fun rest => if List.Forall₂ (fun P x => P x) (P :: Ps) (s :: rest) then 1 else 0)) =
          (List.zipWith (fun d P => syrSumLaw d P) ds Ps).prod * syrSumLaw d P := by
        have hfun_eq : (fun s => syrProcessExp ds
              (fun rest => if List.Forall₂ (fun P x => P x) (P :: Ps) (s :: rest) then 1 else 0)) =
            (fun s => (List.zipWith (fun d P => syrSumLaw d P) ds Ps).prod * (if P s then 1 else 0)) := by
          funext s; exact hinner s
        rw [hfun_eq]
        have hp0 : 0 ≤ (List.zipWith (fun d P => syrSumLaw d P) ds Ps).prod := by
          rw [← hih]; exact syrProcessLaw_nonneg ds _
        have hp1 : (List.zipWith (fun d P => syrSumLaw d P) ds Ps).prod ≤ 1 := by
          rw [← hih]; exact syrProcessLaw_le_one ds _
        rw [syrSumExp_mul_const_dk d hp0 hp1 (fun s => by split_ifs <;> norm_num) (fun s => by split_ifs <;> norm_num),
          syrSumExp_indicator]
      rw [mul_comm, ← hgoal_eq]
      congr 1; funext s; congr 1; funext rest
      by_cases hF : List.Forall₂ (fun P x => P x) (P :: Ps) (s :: rest) <;> simp [hF]
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

private theorem syrSumLaw_ge_berry_esseen_dk :
    ∃ C_BE : ℝ, 0 < C_BE ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ u : ℝ,
        |syrSumLaw m (fun S => 2 * (m : ℝ) - (S : ℝ) ≤ u * Real.sqrt (2 * (m : ℝ))) - gaussianCDF u| ≤
          C_BE / Real.sqrt (m : ℝ) := by
  obtain ⟨C_BE, hC_pos, hBE⟩ := syrSumLaw_berry_esseen
  refine ⟨C_BE, hC_pos, fun {m} hm u => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrt_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hcompl : syrSumLaw m (fun S => 2 * (m : ℝ) - (S : ℝ) ≤ u * Real.sqrt (2 * (m : ℝ))) =
      1 - syrSumLaw m (fun S => (S : ℝ) < 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ))) := by
    have hadd := syrSumLaw_add_compl m (fun S => (S : ℝ) < 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ)))
    have hcongr : syrSumLaw m (fun S => ¬ (S : ℝ) < 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ))) =
        syrSumLaw m (fun S => 2 * (m : ℝ) - (S : ℝ) ≤ u * Real.sqrt (2 * (m : ℝ))) :=
      syrSumLaw_congr m (fun S => by rw [not_lt]; constructor <;> intro h <;> linarith)
    linarith
  have hlt_eq : ∀ ε : ℝ, 0 < ε →
      |syrSumLaw m (fun S => (S : ℝ) < 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ))) - gaussianCDF (-u)| ≤
        C_BE / Real.sqrt (m : ℝ) + ε := by
    intro ε hε
    set a : ℝ := 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ))
    set k : ℕ := ⌈a⌉₊
    by_cases ha_le0 : a ≤ 0
    · have hzero : syrSumLaw m (fun S => (S : ℝ) < a) = 0 := by
        rw [syrSumLaw_congr m (F := fun _ => False) (fun S => by
          simp only [iff_false, not_lt]; exact le_trans ha_le0 (Nat.cast_nonneg S))]
        unfold syrSumLaw syrSumLawTrunc; simp
      have hδ : ∃ δ : ℝ, 0 < δ ∧ gaussianCDF (-u - δ) ≤ gaussianCDF (-u) ∧
          gaussianCDF (-u) - gaussianCDF (-u - δ) ≤ ε := by
        refine ⟨ε, hε, gaussianCDF_mono (by linarith), ?_⟩
        have hlip := gaussianCDF_lipschitz (-u) (-u - ε)
        have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
          rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
          have h1 : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
          have h2 := Real.sqrt_le_sqrt h1
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)] at h2
          linarith
        rw [show -u - (-u - ε) = ε by ring, abs_of_pos hε] at hlip
        have hle := (abs_le.mp hlip).2
        have hmul : 1 / Real.sqrt (2 * Real.pi) * ε ≤ 1 * ε :=
          mul_le_mul_of_nonneg_right hinv1 (le_of_lt hε)
        exact le_trans hle (by rwa [one_mul] at hmul)
      obtain ⟨δ, hδ_pos, _, hδ_lip⟩ := hδ
      have hbe_neg := hBE hm (-u - δ)
      have hle_zero : syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + (-u - δ) * Real.sqrt (2 * (m : ℝ))) = 0 := by
        rw [syrSumLaw_congr m (F := fun _ => False) (fun S => by
          simp only [iff_false, not_le]
          have h1 : 2 * (m : ℝ) + (-u - δ) * Real.sqrt (2 * (m : ℝ)) = a - δ * Real.sqrt (2 * (m : ℝ)) := by
            dsimp only [a]; ring
          have h2 : 0 < δ * Real.sqrt (2 * (m : ℝ)) := mul_pos hδ_pos hrt_pos
          linarith [Nat.cast_nonneg (α := ℝ) S])]
        unfold syrSumLaw syrSumLawTrunc; simp
      rw [hle_zero, zero_sub, abs_neg, abs_of_pos (gaussianCDF_pos_and_lt_one _).1] at hbe_neg
      rw [hzero, zero_sub, abs_neg, abs_of_pos (gaussianCDF_pos_and_lt_one _).1]
      linarith
    · push Not at ha_le0
      have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ha_le0).ne'
      have hgap_pos : 0 < a - ((k - 1 : ℕ) : ℝ) := by
        have hlt : ((k - 1 : ℕ) : ℝ) < a := by
          have : k - 1 < ⌈a⌉₊ := by omega
          exact (Nat.lt_ceil.mp this)
        linarith
      set δ : ℝ := min ε ((a - ((k - 1 : ℕ) : ℝ)) / (2 * Real.sqrt (2 * (m : ℝ))))
      have hδ_pos : 0 < δ := lt_min hε (div_pos hgap_pos (by positivity))
      have hcongr_lt : syrSumLaw m (fun S => (S : ℝ) < a) =
          syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + (-u - δ) * Real.sqrt (2 * (m : ℝ))) := by
        apply syrSumLaw_congr; intro S
        have hval : 2 * (m : ℝ) + (-u - δ) * Real.sqrt (2 * (m : ℝ)) = a - δ * Real.sqrt (2 * (m : ℝ)) := by
          dsimp only [a]; ring
        rw [hval]
        have hδrt : δ * Real.sqrt (2 * (m : ℝ)) ≤ (a - ((k - 1 : ℕ) : ℝ)) / 2 := by
          have h1 : δ ≤ (a - ((k - 1 : ℕ) : ℝ)) / (2 * Real.sqrt (2 * (m : ℝ))) := min_le_right _ _
          have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hrt_pos)
          have hrew : (a - ((k - 1 : ℕ) : ℝ)) / (2 * Real.sqrt (2 * (m : ℝ))) * Real.sqrt (2 * (m : ℝ)) =
              (a - ((k - 1 : ℕ) : ℝ)) / 2 := by field_simp [ne_of_gt hrt_pos]
          linarith
        constructor
        · intro hlt
          have hS_lt_k : S < k := by
            by_contra hge; push Not at hge
            have h1 : a ≤ (k : ℝ) := Nat.le_ceil a
            have h2 : (k : ℝ) ≤ (S : ℝ) := Nat.cast_le.mpr hge
            linarith
          have hS_le : (S : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show S ≤ k - 1 by omega)
          linarith
        · intro hle; linarith [mul_pos hδ_pos hrt_pos]
      rw [hcongr_lt]
      have hbe_δ := hBE hm (-u - δ)
      have hlip := gaussianCDF_lipschitz (-u - δ) (-u)
      have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
        have h1 : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have h2 := Real.sqrt_le_sqrt h1
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)] at h2
        linarith
      rw [show -u - δ - -u = -δ by ring, abs_neg, abs_of_pos hδ_pos] at hlip
      have hlip_le : |gaussianCDF (-u - δ) - gaussianCDF (-u)| ≤ ε := by
        have hmul : 1 / Real.sqrt (2 * Real.pi) * δ ≤ 1 * δ :=
          mul_le_mul_of_nonneg_right hinv1 (le_of_lt hδ_pos)
        rw [one_mul] at hmul
        exact le_trans hlip (le_trans hmul (min_le_left _ _))
      have htri := abs_sub_le (syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + (-u - δ) * Real.sqrt (2 * (m : ℝ))))
        (gaussianCDF (-u - δ)) (gaussianCDF (-u))
      linarith
  have hlt_exact : |syrSumLaw m (fun S => (S : ℝ) < 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ))) - gaussianCDF (-u)| ≤
      C_BE / Real.sqrt (m : ℝ) := by
    apply le_of_forall_pos_le_add; intro ε hε; exact hlt_eq ε hε
  rw [hcompl, show gaussianCDF u = 1 - gaussianCDF (-u) by rw [gaussianCDF_neg]; ring,
    show 1 - syrSumLaw m (fun S => (S : ℝ) < 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ))) - (1 - gaussianCDF (-u)) =
      -(syrSumLaw m (fun S => (S : ℝ) < 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ))) - gaussianCDF (-u)) by ring,
    abs_neg]
  exact hlt_exact

private theorem syrSumLaw_two_sided_chernoff_dk {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 ≤ lam) :
    syrSumLaw m (fun S => lam ≤ |(S : ℝ) - 2 * (m : ℝ)|) ≤
      2 * (Real.exp (-(lam ^ 2 / (12 * (m : ℝ)))) + Real.exp (-(lam / 6))) := by
  unfold syrSumLaw
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  unfold syrSumLawTrunc
  set P : ℕ := max L 1
  have hsum_le :
      ∑ S ∈ (Finset.range L).filter (fun (S : ℕ) => lam ≤ |(S : ℝ) - 2 * (m : ℝ)|), syrSumProb m S ≤
        ∑ x ∈ (Finset.univ : Finset (Fin m → Fin P)).filter
            (fun x => lam ≤ |((∑ i : Fin m, ((x i).val + 1) : ℕ) : ℝ) - 2 * (m : ℝ)|),
          geomTupleWeight x := by
    have hterm : ∀ S ∈ (Finset.range L).filter (fun (S : ℕ) => lam ≤ |(S : ℝ) - 2 * (m : ℝ)|),
        syrSumProb m S =
          ∑ x ∈ (Finset.univ : Finset (Fin m → Fin P)).filter
              (fun x => (∑ i : Fin m, ((x i).val + 1)) = S), geomTupleWeight x := by
      intro S hS
      have hSL : S < L := Finset.mem_range.mp (Finset.mem_filter.mp hS).1
      exact syrSumProb_eq_trunc hm (show S ≤ P by omega)
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_biUnion]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨S, hS, hxS⟩
        have hlamS : lam ≤ |(S : ℝ) - 2 * (m : ℝ)| := (Finset.mem_filter.mp hS).2
        have hxsum : (∑ i : Fin m, ((x i).val + 1)) = S := (Finset.mem_filter.mp hxS).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hxsum]; exact hlamS⟩
      · intro x _ _; unfold geomTupleWeight; positivity
    · intro S₁ _ S₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  exact le_trans hsum_le (geomTrunc_two_sided_chernoff hm P hlam)

private theorem probDyadicOddMod3_le_add_dk {X m₀ : ℕ} {Z₀ : ZMod (3 ^ m₀)} {P Q R : ℕ → Prop}
    (h : ∀ N ∈ dyadicOddMod3 X m₀ Z₀, P N → Q N ∨ R N) :
    probDyadicOddMod3 X m₀ Z₀ P ≤ probDyadicOddMod3 X m₀ Z₀ Q + probDyadicOddMod3 X m₀ Z₀ R := by
  classical
  unfold probDyadicOddMod3
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : (dyadicOddMod3 X m₀ Z₀).filter P ⊆
      (dyadicOddMod3 X m₀ Z₀).filter Q ∪ (dyadicOddMod3 X m₀ Z₀).filter R := by
    intro N hN
    rcases Finset.mem_filter.mp hN with ⟨hND, hP⟩
    rcases h N hND hP with hQ | hR
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hND, hQ⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hND, hR⟩)
  exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem probDyadicOddMod3_exists_le_sum_dk {X m₀ : ℕ} {Z₀ : ZMod (3 ^ m₀)}
    {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop) :
    probDyadicOddMod3 X m₀ Z₀ (fun N => ∃ i ∈ s, P i N) ≤
      ∑ i ∈ s, probDyadicOddMod3 X m₀ Z₀ (P i) := by
  classical
  unfold probDyadicOddMod3
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : (dyadicOddMod3 X m₀ Z₀).filter (fun N => ∃ i ∈ s, P i N) ⊆
      s.biUnion (fun i => (dyadicOddMod3 X m₀ Z₀).filter (P i)) := by
    intro N hN
    rcases Finset.mem_filter.mp hN with ⟨hND, i, hi, hPi⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hND, hPi⟩⟩
  have hcard : ((dyadicOddMod3 X m₀ Z₀).filter (fun N => ∃ i ∈ s, P i N)).card ≤
      ∑ i ∈ s, ((dyadicOddMod3 X m₀ Z₀).filter (P i)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  rw [← Nat.cast_sum]
  convert Nat.cast_le (α := ℝ).mpr hcard using 1
  apply congrArg (Nat.cast (R := ℝ)); apply congrArg Finset.card; ext N; simp

private theorem probOddIcc_le_add_dk {X : ℕ} {P Q R : ℕ → Prop}
    (h : ∀ N ∈ oddIcc X, P N → Q N ∨ R N) :
    probOddIcc X P ≤ probOddIcc X Q + probOddIcc X R := by
  classical
  unfold probOddIcc
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : (oddIcc X).filter P ⊆ (oddIcc X).filter Q ∪ (oddIcc X).filter R := by
    intro N hN
    rcases Finset.mem_filter.mp hN with ⟨hNI, hP⟩
    rcases h N hNI hP with hQ | hR
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hNI, hQ⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hNI, hR⟩)
  exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem probOddIcc_exists_le_sum_dk {X : ℕ} {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop) :
    probOddIcc X (fun N => ∃ i ∈ s, P i N) ≤ ∑ i ∈ s, probOddIcc X (P i) := by
  classical
  unfold probOddIcc
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : (oddIcc X).filter (fun N => ∃ i ∈ s, P i N) ⊆
      s.biUnion (fun i => (oddIcc X).filter (P i)) := by
    intro N hN
    rcases Finset.mem_filter.mp hN with ⟨hNI, i, hi, hPi⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hNI, hPi⟩⟩
  have hcard : ((oddIcc X).filter (fun N => ∃ i ∈ s, P i N)).card ≤
      ∑ i ∈ s, ((oddIcc X).filter (P i)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  rw [← Nat.cast_sum]
  convert Nat.cast_le (α := ℝ).mpr hcard using 1
  apply congrArg (Nat.cast (R := ℝ)); apply congrArg Finset.card; ext N; simp

private theorem prod_sub_prod_le_sum_dk {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1)
    (hg0 : ∀ i ∈ s, 0 ≤ g i) (hg1 : ∀ i ∈ s, g i ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have hih := ih
        (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg1 i (Finset.mem_insert_of_mem hi))
      have hfa0 := hf0 a (Finset.mem_insert_self a s)
      have hfa1 := hf1 a (Finset.mem_insert_self a s)
      have hps0 : 0 ≤ ∏ i ∈ s, g i := Finset.prod_nonneg (fun i hi => hg0 i (Finset.mem_insert_of_mem hi))
      have hps1 : ∏ i ∈ s, g i ≤ 1 := prod_le_one_of_mem_dk s g
        (fun i hi => hg0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg1 i (Finset.mem_insert_of_mem hi))
      have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
          f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
      rw [hsplit]
      calc |f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i|
          ≤ |f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| + |(f a - g a) * ∏ i ∈ s, g i| := abs_add_le _ _
        _ = f a * |∏ i ∈ s, f i - ∏ i ∈ s, g i| + |f a - g a| * ∏ i ∈ s, g i := by
            rw [abs_mul, abs_mul, abs_of_nonneg hfa0, abs_of_nonneg hps0]
        _ ≤ 1 * (∑ i ∈ s, |f i - g i|) + |f a - g a| * 1 := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul hfa1 hih (abs_nonneg _) zero_le_one
            · exact mul_le_mul_of_nonneg_left hps1 (abs_nonneg _)
        _ = |f a - g a| + ∑ i ∈ s, |f i - g i| := by ring

/-- **Centered Syracuse Valuation Walk Process `W_X^{syr}(t; N)`**:
Normalized so that `Var(syrWalkProcess X t) → t` (standard Brownian motion on `[0, c]`). -/
def syrWalkProcess (X : ℕ) (t : ℝ) (N : ℕ) : ℝ :=
  (2 * (⌊t * Real.log (X : ℝ)⌋₊ : ℝ) - ((syracuseVals ⌊t * Real.log (X : ℝ)⌋₊ N).sum : ℝ)) /
    Real.sqrt (2 * Real.log (X : ℝ))

/-- **Detrended Syracuse Log-Orbit Process `B_X^{syr}(t; N)`**:
Normalized log-fluctuation `(log(S^{⌊t log X⌋}(N)) - log N + ⌊t log X⌋ log(4/3)) / (√2 log 2 √(log X))`. -/
def syrLogProcess (X : ℕ) (t : ℝ) (N : ℕ) : ℝ :=
  (Real.log (syracuseIter ⌊t * Real.log (X : ℝ)⌋₊ N : ℝ) - Real.log (N : ℝ) +
      (⌊t * Real.log (X : ℝ)⌋₊ : ℝ) * Real.log (4 / 3 : ℝ)) /
    (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ)))

/-- Time increment `Δt_r = t_r - t_{r-1}` (with convention `t_{-1} = 0`). -/
def timeGap {K : ℕ} (t : Fin K → ℝ) (r : Fin K) : ℝ :=
  if h : r.val = 0 then t r else t r - t ⟨r.val - 1, by omega⟩

/-- Previous time point `t_{r-1}` (with `0` at `r = 0`). -/
def prevTime {K : ℕ} (t : Fin K → ℝ) (r : Fin K) : ℝ :=
  if h : r.val = 0 then 0 else t ⟨r.val - 1, by omega⟩

private theorem syrWalkProcess_zero (X N : ℕ) : syrWalkProcess X 0 N = 0 := by
  unfold syrWalkProcess; simp [syracuseVals]

private theorem syrLogProcess_zero {X N : ℕ} (_hN : 1 ≤ N) : syrLogProcess X 0 N = 0 := by
  unfold syrLogProcess; simp [syracuseIter_zero]

private theorem list_take_one_sum_dk : ∀ (l : List ℕ) (h : 0 < l.length), (l.take 1).sum = l[0]
  | [], h => by simp at h
  | a :: _, _ => by simp

private theorem syrWalkProcess_sub_eq_inc {K : ℕ} {t : Fin K → ℝ} (hmono : StrictMono t)
    {X : ℕ} (hlogX : 0 ≤ Real.log (X : ℝ)) (N : ℕ) (r : Fin K) :
    syrWalkProcess X (t r) N - syrWalkProcess X (prevTime t r) N =
      (2 * ((donskerIncrements t X)[r.val]'(by unfold donskerIncrements; simp) : ℝ) -
        ((syracuseIncrements (donskerIncrements t X) N)[r.val]'(by
          have hlen : ∀ ls n, (syracuseIncrements ls n).length = ls.length := by
            intro ls; induction ls with
            | nil => intro _; rfl
            | cons d rest ih => intro n; simp [syracuseIncrements, ih]
          rw [hlen]; unfold donskerIncrements; simp) : ℝ)) /
        Real.sqrt (2 * Real.log (X : ℝ)) := by
  have hlen_ds : (donskerIncrements t X).length = K := by unfold donskerIncrements; simp
  have hlen_inc : (syracuseIncrements (donskerIncrements t X) N).length = K := by
    have hlen : ∀ ls n, (syracuseIncrements ls n).length = ls.length := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons d rest ih => intro n; simp [syracuseIncrements, ih]
    rw [hlen, hlen_ds]
  have hd_eq : (donskerIncrements t X)[r.val]'(by omega) =
      ⌊t r * Real.log (X : ℝ)⌋₊ - ⌊prevTime t r * Real.log (X : ℝ)⌋₊ := by
    unfold donskerIncrements prevTime
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
    by_cases h0 : r.val = 0 <;> simp [h0]
  have hprev_le : ⌊prevTime t r * Real.log (X : ℝ)⌋₊ ≤ ⌊t r * Real.log (X : ℝ)⌋₊ := by
    unfold prevTime
    split_ifs with h0
    · simp
    · apply Nat.floor_mono
      exact mul_le_mul_of_nonneg_right
        (le_of_lt (hmono (show (⟨r.val - 1, by omega⟩ : Fin K) < r by simp [Fin.lt_def]; omega))) hlogX
  have hlen_lpa : ∀ (l : List ℕ) (a : ℕ), (listPrefixSumsAcc a l).length = l.length := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x xs ih => intro a; simp [listPrefixSumsAcc, ih]
  have hlen_lps : ∀ (l : List ℕ), (listPrefixSums l).length = l.length := fun l => hlen_lpa l 0
  have hlen_si : ∀ (l : List ℕ) (n : ℕ), (syracuseIncrements l n).length = l.length := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons d rest ih => intro n; simp [syracuseIncrements, ih]
  have hprefix_eq : ∀ (ls : List ℕ) (acc : ℕ) (j : ℕ) (hj : j < ls.length),
      (listPrefixSumsAcc acc ls)[j]'(by rw [hlen_lpa]; exact hj) =
      acc + (ls.take (j + 1)).sum := by
    intro ls; induction ls with
    | nil => intro _ _ hj; simp at hj
    | cons x xs ih =>
        intro acc j hj
        cases j with
        | zero => simp [listPrefixSumsAcc]
        | succ j =>
            simp only [listPrefixSumsAcc, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
            rw [ih (acc + x) j (by simp at hj; omega)]; omega
  have hget_lps : ∀ (ls : List ℕ) (j : ℕ) (hj : j < ls.length),
      (listPrefixSums (syracuseIncrements ls N))[j]'(by rw [hlen_lps, hlen_si]; exact hj) =
        (syracuseVals (ls.take (j + 1)).sum N).sum := by
    intro ls j hj
    have hps := listPrefixSums_syracuseIncrements ls N
    have h1 := congrArg (fun l => l[j]?) hps
    have hj1 : j < (listPrefixSums (syracuseIncrements ls N)).length := by rw [hlen_lps, hlen_si]; exact hj
    have hj2 : j < (listPrefixSums ls).length := by rw [hlen_lps]; exact hj
    rw [List.getElem?_eq_getElem hj1, List.getElem?_map, List.getElem?_eq_getElem hj2, Option.map_some] at h1
    have h2 : (listPrefixSums (syracuseIncrements ls N))[j]'hj1 =
        (syracuseVals ((listPrefixSums ls)[j]'hj2) N).sum := Option.some.inj h1
    rw [h2]; congr 2
    simpa [listPrefixSums] using hprefix_eq ls 0 j hj
  have hinc_get : ∀ (ls : List ℕ) (j : ℕ) (hj : j < ls.length),
      (syracuseIncrements ls N)[j]'(by rw [hlen_si]; exact hj) =
      (syracuseVals (ls.take (j + 1)).sum N).sum - (syracuseVals (ls.take j).sum N).sum := by
    intro ls j hj
    have hget_j := hget_lps ls j hj
    cases j with
    | zero =>
        have h0 := hprefix_eq (syracuseIncrements ls N) 0 0 (by rw [hlen_si]; exact hj)
        change (listPrefixSumsAcc 0 (syracuseIncrements ls N))[0]'(by rw [hlen_lpa, hlen_si]; exact hj) = _ at hget_j
        rw [h0, zero_add] at hget_j
        simp only [List.take_zero, List.sum_nil, syracuseVals, Nat.sub_zero]
        rw [← list_take_one_sum_dk (syracuseIncrements ls N) (by rw [hlen_si]; exact hj), hget_j]
    | succ j =>
        have hget_prev := hget_lps ls j (by omega)
        have hstep_sum : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length),
            (l.take (i + 1)).sum = (l.take i).sum + l[i]'hi := by
          intro l; induction l with
          | nil => intro _ hi; simp at hi
          | cons x xs ih =>
              intro i hi; cases i with
              | zero => simp
              | succ i => simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]; rw [ih i (by simp at hi; omega)]; omega
        have h1 := hprefix_eq (syracuseIncrements ls N) 0 (j + 1) (by rw [hlen_si]; exact hj)
        have h2 := hprefix_eq (syracuseIncrements ls N) 0 j (by rw [hlen_si]; omega)
        change (listPrefixSumsAcc 0 (syracuseIncrements ls N))[j + 1]'(by rw [hlen_lpa, hlen_si]; exact hj) = _ at hget_j
        change (listPrefixSumsAcc 0 (syracuseIncrements ls N))[j]'(by rw [hlen_lpa, hlen_si]; omega) = _ at hget_prev
        rw [h1, zero_add, hstep_sum _ (j + 1) (by rw [hlen_si]; exact hj)] at hget_j
        rw [h2, zero_add] at hget_prev
        omega
  have htake_sum : ∀ (j : ℕ) (hj : j ≤ K),
      ((donskerIncrements t X).take j).sum =
        if h : j = 0 then 0 else ⌊t ⟨j - 1, by omega⟩ * Real.log (X : ℝ)⌋₊ := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
        have hstep_sum : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length),
            (l.take (i + 1)).sum = (l.take i).sum + l[i]'hi := by
          intro l; induction l with
          | nil => intro _ hi; simp at hi
          | cons x xs ih' =>
              intro i hi; cases i with
              | zero => simp
              | succ i => simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]; rw [ih' i (by simp at hi; omega)]; omega
        rw [hstep_sum _ j (by omega), ih (by omega)]
        unfold donskerIncrements
        simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Nat.add_sub_cancel,
          Nat.succ_ne_zero, ↓reduceDIte]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · simp only [hj0, ↓reduceDIte]
          have hle : ⌊t ⟨j - 1, by omega⟩ * Real.log (X : ℝ)⌋₊ ≤ ⌊t ⟨j, by omega⟩ * Real.log (X : ℝ)⌋₊ := by
            apply Nat.floor_mono
            exact mul_le_mul_of_nonneg_right
              (le_of_lt (hmono (show (⟨j - 1, by omega⟩ : Fin K) < ⟨j, by omega⟩ by simp [Fin.lt_def]; omega))) hlogX
          exact Nat.add_sub_of_le hle
  have hval_eq : (syracuseIncrements (donskerIncrements t X) N)[r.val]'(by omega) =
      (syracuseVals ⌊t r * Real.log (X : ℝ)⌋₊ N).sum -
        (syracuseVals ⌊prevTime t r * Real.log (X : ℝ)⌋₊ N).sum := by
    rw [hinc_get (donskerIncrements t X) r.val (by omega), htake_sum (r.val + 1) (by omega),
      htake_sum r.val (by omega)]
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    congr 2; unfold prevTime; split_ifs <;> simp
  have hsyr_mono : (syracuseVals ⌊prevTime t r * Real.log (X : ℝ)⌋₊ N).sum ≤
      (syracuseVals ⌊t r * Real.log (X : ℝ)⌋₊ N).sum := by
    have hsplit : ⌊t r * Real.log (X : ℝ)⌋₊ =
        ⌊prevTime t r * Real.log (X : ℝ)⌋₊ + (⌊t r * Real.log (X : ℝ)⌋₊ - ⌊prevTime t r * Real.log (X : ℝ)⌋₊) := by omega
    conv_rhs => rw [hsplit, syracuseVals_sum_add]
    omega
  rw [hd_eq, hval_eq, Nat.cast_sub hprev_le, Nat.cast_sub hsyr_mono]
  unfold syrWalkProcess; ring

private theorem donskerIncrements_getElem_dk {K : ℕ} {t : Fin K → ℝ} {X : ℕ} (r : Fin K) :
    (donskerIncrements t X)[r.val]'(by unfold donskerIncrements; simp) =
      ⌊t r * Real.log (X : ℝ)⌋₊ - ⌊prevTime t r * Real.log (X : ℝ)⌋₊ := by
  unfold donskerIncrements prevTime
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
  by_cases h0 : r.val = 0 <;> simp [h0]

private theorem donskerIncrements_sum_eq_dk {K : ℕ} (hK : 1 ≤ K) {t : Fin K → ℝ} (hmono : StrictMono t)
    {X : ℕ} (hlogX : 0 ≤ Real.log (X : ℝ)) :
    (donskerIncrements t X).sum = ⌊t ⟨K - 1, by omega⟩ * Real.log (X : ℝ)⌋₊ := by
  have hlen_ds : (donskerIncrements t X).length = K := by unfold donskerIncrements; simp
  have hstep : ∀ (j : ℕ) (hj : j ≤ K),
      ((donskerIncrements t X).take j).sum = if h : j = 0 then 0 else ⌊t ⟨j - 1, by omega⟩ * Real.log (X : ℝ)⌋₊ := by
    intro j hj; induction j with
    | zero => simp
    | succ j ih =>
        have hts : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length),
            (l.take (i + 1)).sum = (l.take i).sum + l[i]'hi := by
          intro l; induction l with
          | nil => intro _ hi; simp at hi
          | cons x xs ih' =>
              intro i hi; cases i with
              | zero => simp
              | succ i => simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]; rw [ih' i (by simp at hi; omega)]; omega
        rw [hts _ j (by omega), ih (by omega), donskerIncrements_getElem_dk ⟨j, by omega⟩]
        simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceDIte]
        by_cases hj0 : j = 0
        · subst hj0; simp [prevTime]
        · simp only [hj0, ↓reduceDIte, prevTime]
          have hle := Nat.floor_mono (mul_le_mul_of_nonneg_right
            (le_of_lt (hmono (show (⟨j - 1, by omega⟩ : Fin K) < ⟨j, by omega⟩ by simp [Fin.lt_def]; omega))) hlogX)
          exact Nat.add_sub_of_le hle
  have hKeq := hstep K le_rfl
  rw [List.take_of_length_le (by omega : (donskerIncrements t X).length ≤ K)] at hKeq
  have hKne : K ≠ 0 := by omega
  simpa [hKne] using hKeq

private theorem sqrt_mul_log_le_two_rpow_dk {L : ℝ} (hL : 4 ≤ L) :
    Real.sqrt (L * Real.log L) ≤ 2 * L ^ ((3 / 4 : ℝ)) := by
  have hLpos : 0 < L := by linarith
  have hlogL_le : Real.log L ≤ 4 * L ^ ((1 / 4 : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos (1 / 4 : ℝ))
    rw [Real.log_rpow hLpos] at h1; linarith
  have h1 : L * Real.log L ≤ 4 * L ^ ((5 / 4 : ℝ)) := by
    have h2 := mul_le_mul_of_nonneg_left hlogL_le (le_of_lt hLpos)
    have hrew : L * (4 * L ^ ((1 / 4 : ℝ))) = 4 * L ^ ((5 / 4 : ℝ)) := by
      rw [mul_left_comm]; conv_lhs => arg 2; arg 1; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hLpos]; norm_num
    linarith
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4] at h2
  have hrt54 : Real.sqrt (L ^ ((5 / 4 : ℝ))) = L ^ ((5 / 8 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hLpos)]; norm_num
  rw [hrt54] at h2
  have h3 : L ^ ((5 / 8 : ℝ)) ≤ L ^ ((3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  linarith

private theorem list_prod_map_finRange_dk {K : ℕ} (f : Fin K → ℝ) :
    ((List.finRange K).map f).prod = ∏ r : Fin K, f r := by
  rw [Fin.prod_univ_def]

private theorem donsker_walk_1d_factor_dk {C_BE g_min gap L a : ℝ} {d : ℕ}
    (hCBE_pos : 0 < C_BE) (hg_pos : 0 < g_min) (hgap_ge : g_min ≤ gap)
    (hL1 : 1 ≤ L) (hL_8g : 8 / g_min ≤ L)
    (hd_ge : (1 / 2 : ℝ) * gap * L ≤ (d : ℝ)) (hd_diff : |(d : ℝ) - gap * L| ≤ 1)
    (hBE : ∀ {m : ℕ}, 1 ≤ m → ∀ u : ℝ,
      |syrSumLaw m (fun S => 2 * (m : ℝ) - (S : ℝ) ≤ u * Real.sqrt (2 * (m : ℝ))) - gaussianCDF u| ≤
        C_BE / Real.sqrt (m : ℝ)) :
    |syrSumLaw d (fun s => (2 * (d : ℝ) - (s : ℝ)) / Real.sqrt (2 * L) / Real.sqrt gap ≤ a) -
      gaussianCDF a| ≤ (2 * C_BE / Real.sqrt g_min + 4 / g_min) / Real.sqrt L := by
  have hL_pos : 0 < L := by linarith
  have hgap_pos : 0 < gap := lt_of_lt_of_le hg_pos hgap_ge
  have hgL_ge8 : 8 ≤ g_min * L := by have := (div_le_iff₀ hg_pos).mp hL_8g; linarith
  have hgapL_ge8 : 8 ≤ gap * L := by
    have := mul_le_mul_of_nonneg_right hgap_ge (le_of_lt hL_pos); linarith
  have hd_ge4 : (4 : ℝ) ≤ (d : ℝ) := by linarith
  have hd_1 : 1 ≤ d := by exact_mod_cast (show (1 : ℝ) ≤ (d : ℝ) by linarith)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  set scale : ℝ := Real.sqrt (gap * L / (d : ℝ))
  have hscale_pos : 0 < scale := Real.sqrt_pos.mpr (by positivity)
  have hrew_pred : syrSumLaw d (fun s => (2 * (d : ℝ) - (s : ℝ)) / Real.sqrt (2 * L) / Real.sqrt gap ≤ a) =
      syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ (a * scale) * Real.sqrt (2 * (d : ℝ))) := by
    apply syrSumLaw_congr; intro s
    have hprod_rt : Real.sqrt (2 * L) * Real.sqrt gap = scale * Real.sqrt (2 * (d : ℝ)) := by
      dsimp only [scale]
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [ne_of_gt hd_pos]
    rw [div_div, div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hgap_pos)),
      hprod_rt, mul_assoc]
  rw [hrew_pred]
  have hbe_r := hBE hd_1 (a * scale)
  have hCBE_r : C_BE / Real.sqrt (d : ℝ) ≤ (2 * C_BE / Real.sqrt g_min) / Real.sqrt L := by
    have hrt_ge : (1 / 2 : ℝ) * Real.sqrt g_min * Real.sqrt L ≤ Real.sqrt (d : ℝ) := by
      have h1 : (1 / 4 : ℝ) * (g_min * L) ≤ (d : ℝ) := by
        have := mul_le_mul_of_nonneg_right hgap_ge (le_of_lt hL_pos); linarith
      have h2 := Real.sqrt_le_sqrt h1
      have hsq14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), Real.sqrt_mul (le_of_lt hg_pos),
        hsq14, ← mul_assoc] at h2
    rw [div_div]
    calc C_BE / Real.sqrt (d : ℝ)
        ≤ C_BE / ((1 / 2 : ℝ) * Real.sqrt g_min * Real.sqrt L) :=
          div_le_div_of_nonneg_left (le_of_lt hCBE_pos) (by positivity) hrt_ge
      _ = 2 * C_BE / (Real.sqrt g_min * Real.sqrt L) := by ring
  have hscale_lip : |gaussianCDF (a * scale) - gaussianCDF a| ≤ (4 / g_min) / Real.sqrt L := by
    have hrat_diff : |gap * L / (d : ℝ) - 1| ≤ 2 / (g_min * L) := by
      rw [show gap * L / (d : ℝ) - 1 = (gap * L - (d : ℝ)) / (d : ℝ) by field_simp [ne_of_gt hd_pos],
        abs_div, abs_of_pos hd_pos, abs_sub_comm]
      have hge_half : (1 / 2 : ℝ) * (g_min * L) ≤ (d : ℝ) := by
        have := mul_le_mul_of_nonneg_right hgap_ge (le_of_lt hL_pos); linarith
      calc |(d : ℝ) - gap * L| / (d : ℝ)
          ≤ 1 / ((1 / 2 : ℝ) * (g_min * L)) := div_le_div₀ zero_le_one hd_diff (by positivity) hge_half
        _ = 2 / (g_min * L) := by ring
    have hinv_diff : |(d : ℝ) / (gap * L) - 1| ≤ 1 / (g_min * L) := by
      rw [show (d : ℝ) / (gap * L) - 1 = ((d : ℝ) - gap * L) / (gap * L) by
        field_simp [ne_of_gt hgap_pos, ne_of_gt hL_pos], abs_div, abs_of_pos (mul_pos hgap_pos hL_pos)]
      exact div_le_div₀ zero_le_one hd_diff (by positivity) (mul_le_mul_of_nonneg_right hgap_ge (le_of_lt hL_pos))
    have hL_ge_rt : Real.sqrt L ≤ L := by
      have := Real.sqrt_le_sqrt (show L ≤ L ^ (2 : ℕ) by nlinarith only [hL1])
      rwa [Real.sqrt_sq (le_of_lt hL_pos)] at this
    have h4_gL : 4 / (g_min * L) ≤ (4 / g_min) / Real.sqrt L := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hL_ge_rt (le_of_lt hg_pos))
    have h2mul : 2 * (2 / (g_min * L)) = 4 / (g_min * L) := by ring
    by_cases hsc1 : 1 ≤ scale
    · have hsc_le : scale ≤ 1 + 2 / (g_min * L) := by
        have h1 : gap * L / (d : ℝ) ≤ (1 + 2 / (g_min * L)) ^ (2 : ℕ) := by
          have h2 := (abs_le.mp hrat_diff).2
          have hnn : 0 ≤ 2 / (g_min * L) := by positivity
          nlinarith
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by positivity)] at h2
      have hsc2 : scale ≤ 2 := by
        have : 2 / (g_min * L) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      have hgl := gaussianCDF_scale_lipschitz hsc1 hsc2 a
      rw [mul_comm scale a] at hgl
      linarith
    · push Not at hsc1
      set inv_sc : ℝ := scale⁻¹
      have hinv1 : 1 ≤ inv_sc := by dsimp only [inv_sc]; exact (one_le_inv₀ hscale_pos).mpr (le_of_lt hsc1)
      have hinv_sq : inv_sc ^ (2 : ℕ) = (d : ℝ) / (gap * L) := by
        dsimp only [inv_sc, scale]
        rw [inv_pow, Real.sq_sqrt (by positivity), inv_div]
      have hinv_le : inv_sc ≤ 1 + 2 / (g_min * L) := by
        have h1 : (d : ℝ) / (gap * L) ≤ (1 + 2 / (g_min * L)) ^ (2 : ℕ) := by
          have h2 := (abs_le.mp hinv_diff).2
          have h12 : 1 / (g_min * L) ≤ 2 / (g_min * L) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          have hnn : 0 ≤ 2 / (g_min * L) := by positivity
          nlinarith
        rw [← hinv_sq] at h1
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h2
      have hinv2 : inv_sc ≤ 2 := by
        have : 2 / (g_min * L) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      have hgl := gaussianCDF_scale_lipschitz hinv1 hinv2 (a * scale)
      have hcancel : inv_sc * (a * scale) = a := by
        dsimp only [inv_sc]; field_simp [ne_of_gt hscale_pos]
      rw [hcancel, abs_sub_comm] at hgl
      linarith
  have htri := abs_sub_le
    (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ (a * scale) * Real.sqrt (2 * (d : ℝ))))
    (gaussianCDF (a * scale)) (gaussianCDF a)
  have hadd : (2 * C_BE / Real.sqrt g_min) / Real.sqrt L + (4 / g_min) / Real.sqrt L =
      (2 * C_BE / Real.sqrt g_min + 4 / g_min) / Real.sqrt L := by ring
  linarith

/-- **Tier 1 (`donsker_fin_dim_clt_walk_dyadic`) — Quantitative Finite-Dimensional Brownian Motion CLT
for `syrWalkProcess` on `dyadicOddMod3 X m₀ Z₀`**:
Uniformly over ALL `a : Fin K → ℝ`, the `K` normalized Syracuse walk increments converge jointly
to `∏ r, gaussianCDF (a r)` with explicit sharp rate `C_t / √(log X)`. -/
theorem donsker_fin_dim_clt_walk_dyadic {K : ℕ} (hK : 1 ≤ K)
    (t : Fin K → ℝ) (hmono : StrictMono t)
    (ht0 : 0 < t ⟨0, hK⟩) (htlast : t ⟨K - 1, by omega⟩ < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ (c_t C_t : ℝ), 0 < c_t ∧ 0 < C_t ∧
      ∀ {X m₀ : ℕ}, 2 ≤ X → m₀ ≤ ⌊Real.sqrt (c_t * Real.log (X : ℝ))⌋₊ →
        ∀ (Z₀ : ZMod (3 ^ m₀)) (a : Fin K → ℝ),
          |probDyadicOddMod3 X m₀ Z₀ (fun N =>
              ∀ r : Fin K,
                (syrWalkProcess X (t r) N - syrWalkProcess X (prevTime t r) N) /
                  Real.sqrt (timeGap t r) ≤ a r) -
            ∏ r : Fin K, gaussianCDF (a r)| ≤ C_t / Real.sqrt (Real.log (X : ℝ)) := by
  let gaps : Finset ℝ := (Finset.univ : Finset (Fin K)).image (timeGap t)
  have hgaps_ne : gaps.Nonempty := ⟨timeGap t ⟨0, hK⟩, Finset.mem_image.mpr ⟨⟨0, hK⟩, Finset.mem_univ _, rfl⟩⟩
  set g_min : ℝ := gaps.min' hgaps_ne
  have hg_pos : 0 < g_min := by
    rcases Finset.mem_image.mp (Finset.min'_mem gaps hgaps_ne) with ⟨r, _, hr⟩
    dsimp only [g_min]; rw [← hr]; unfold timeGap; split_ifs with h0
    · have : r = ⟨0, hK⟩ := Fin.ext h0; subst this; exact ht0
    · exact sub_pos.mpr (hmono (show (⟨r.val - 1, by omega⟩ : Fin K) < r by simp [Fin.lt_def]; omega))
  have hg_le : ∀ r : Fin K, g_min ≤ timeGap t r :=
    fun r => Finset.min'_le gaps _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
  set ρ : ℝ := min ((2 / 5 : ℝ) * tvBeta) ((1 / 2 : ℝ) * g_min)
  have hρ0 : 0 < ρ := lt_min (mul_pos (by norm_num) (by linarith [tvBeta_bounds_dk.1])) (by positivity)
  have hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta := min_le_left _ _
  set c_t : ℝ := min 1 (100 * ρ)
  have hc_t_pos : 0 < c_t := lt_min (by norm_num) (by positivity)
  obtain ⟨D_1, L_0, C_dyn, hD1_pos, hL0_400, hCdyn_pos, hinc⟩ :=
    tv_donsker_increments 1 (by omega) hρ0 hρle
  obtain ⟨C_BE, hCBE_pos, hBE⟩ := syrSumLaw_ge_berry_esseen_dk
  set δ : ℝ := 1 - t ⟨K - 1, by omega⟩ * Real.log (4 / 3 : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ]; have := (lt_div_iff₀ log_four_thirds_pos_dk).mp htlast; linarith
  set L_thr : ℝ := max (2 * L_0 / δ) (max (8 / g_min) (max 400 ((4 * (K : ℝ) * D_1 / δ) ^ (4 : ℕ))))
  have hLthr_pos : 0 < L_thr := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 400)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  set C_main : ℝ := 2 * (K : ℝ) * C_dyn / δ + (K : ℝ) * (2 * C_BE / Real.sqrt g_min + 4 / g_min)
  set C_t : ℝ := max (Real.sqrt L_thr) C_main
  have hCt_pos : 0 < C_t := lt_of_lt_of_le (Real.sqrt_pos.mpr hLthr_pos) (le_max_left _ _)
  refine ⟨c_t, C_t, hc_t_pos, hCt_pos, fun {X m₀} hX2 hm₀ Z₀ a => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_thr ≤ Real.log (X : ℝ)
  · set L : ℝ := Real.log (X : ℝ)
    have hLeq : Real.log (X : ℝ) = L := rfl
    have hL400 : 400 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlarge))
    have hL_8g : 8 / g_min ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlarge)
    have hL_2L0 : 2 * L_0 / δ ≤ L := le_trans (le_max_left _ _) hlarge
    have hL_KD : (4 * (K : ℝ) * D_1 / δ) ^ (4 : ℕ) ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlarge))
    set ds : List ℕ := donskerIncrements t X
    have hlen_ds : ds.length = K := by unfold ds donskerIncrements; simp
    have hds_get : ∀ r : Fin K, ((ds[r.val]'(by omega) : ℕ) : ℝ) ≥ (1 / 2 : ℝ) * timeGap t r * L ∧
        |((ds[r.val]'(by omega) : ℕ) : ℝ) - timeGap t r * L| ≤ 1 := by
      intro r
      have hgapL_ge8 : 8 ≤ timeGap t r * L := by
        have h1 : 8 ≤ g_min * L := by have := (div_le_iff₀ hg_pos).mp hL_8g; linarith
        have h2 := mul_le_mul_of_nonneg_right (hg_le r) (le_of_lt hlogX_pos)
        linarith
      have htr_nn : 0 ≤ t r * L := by
        have htr_pos : 0 < t r := by
          by_cases h0 : r.val = 0
          · have : r = ⟨0, hK⟩ := Fin.ext h0; subst this; exact ht0
          · exact lt_trans ht0 (hmono (show (⟨0, hK⟩ : Fin K) < r by simp [Fin.lt_def]; omega))
        exact mul_nonneg (le_of_lt htr_pos) (le_of_lt hlogX_pos)
      have hd_eq : ds[r.val]'(by omega) = ⌊t r * L⌋₊ - ⌊prevTime t r * L⌋₊ := by
        simpa [ds, hLeq] using donskerIncrements_getElem_dk (t := t) (X := X) r
      have hprev_nn : 0 ≤ prevTime t r * L := by
        unfold prevTime; split_ifs with h0
        · simp
        · have htr_pos : 0 < t ⟨r.val - 1, by omega⟩ := by
            by_cases h1 : r.val - 1 = 0
            · have : (⟨r.val - 1, by omega⟩ : Fin K) = ⟨0, hK⟩ := Fin.ext h1; rw [this]; exact ht0
            · exact lt_trans ht0 (hmono (show (⟨0, hK⟩ : Fin K) < ⟨r.val - 1, by omega⟩ by simp [Fin.lt_def]; omega))
          exact mul_nonneg (le_of_lt htr_pos) (le_of_lt hlogX_pos)
      have hprev_le : ⌊prevTime t r * L⌋₊ ≤ ⌊t r * L⌋₊ := by
        unfold prevTime; split_ifs with h0
        · simp
        · exact Nat.floor_mono (mul_le_mul_of_nonneg_right
            (le_of_lt (hmono (show (⟨r.val - 1, by omega⟩ : Fin K) < r by simp [Fin.lt_def]; omega))) (le_of_lt hlogX_pos))
      have hgap_eq : timeGap t r * L = t r * L - prevTime t r * L := by
        unfold timeGap prevTime; split_ifs <;> ring
      rw [hd_eq, Nat.cast_sub hprev_le]
      have hfl1 := Nat.floor_le htr_nn
      have hlt1 := Nat.lt_floor_add_one (t r * L)
      have hfl2 := Nat.floor_le hprev_nn
      have hlt2 := Nat.lt_floor_add_one (prevTime t r * L)
      refine ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    set L_end : ℝ := (δ / 2) * L
    have hLend_ge : L_0 ≤ L_end := by
      dsimp only [L_end]; have := (div_le_iff₀ hδ_pos).mp hL_2L0; linarith
    have hds_sum : (ds.sum : ℝ) ≤ t ⟨K - 1, by omega⟩ * L := by
      have hsum_nat : ds.sum = ⌊t ⟨K - 1, by omega⟩ * L⌋₊ := by
        simpa [ds, hLeq] using donskerIncrements_sum_eq_dk hK hmono (le_of_lt hlogX_pos)
      rw [hsum_nat]
      have htr_pos : 0 < t ⟨K - 1, by omega⟩ := by
        by_cases h1 : K - 1 = 0
        · have : (⟨K - 1, by omega⟩ : Fin K) = ⟨0, hK⟩ := Fin.ext h1; rw [this]; exact ht0
        · exact lt_trans ht0 (hmono (show (⟨0, hK⟩ : Fin K) < ⟨K - 1, by omega⟩ by simp [Fin.lt_def]; omega))
      exact Nat.floor_le (mul_nonneg (le_of_lt htr_pos) (le_of_lt hlogX_pos))
    have hslack : L_end + (ds.sum : ℝ) * Real.log (4 / 3 : ℝ) +
        (ds.length : ℝ) * D_1 * Real.sqrt (L * Real.log L) ≤ L := by
      have hrt_le := sqrt_mul_log_le_two_rpow_dk (by linarith : 4 ≤ L)
      have hKD_le : (K : ℝ) * D_1 * (2 * L ^ ((3 / 4 : ℝ))) ≤ (δ / 2) * L := by
        have h1 := Real.rpow_le_rpow (by positivity) hL_KD (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1; norm_num at h1
        have h2 := (div_le_iff₀ hδ_pos).mp h1
        have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ L ^ ((3 / 4 : ℝ)) by positivity)
        have hrew : L ^ ((1 / 4 : ℝ)) * δ * L ^ ((3 / 4 : ℝ)) = δ * L := by
          rw [mul_right_comm, ← Real.rpow_add hlogX_pos]; norm_num; ring
        linarith
      have hmul_sum := mul_le_mul_of_nonneg_right hds_sum (le_of_lt log_four_thirds_pos_dk)
      have hmul_KD := mul_le_mul_of_nonneg_left hrt_le (show 0 ≤ (K : ℝ) * D_1 by positivity)
      rw [hlen_ds]; dsimp only [L_end, δ] at hKD_le ⊢
      linarith
    have hd_cond : ∀ d ∈ ds, d = 0 ∨ ρ * L ≤ (d : ℝ) := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
      right
      have hr : (1 / 2 : ℝ) * timeGap t ⟨j, by omega⟩ * L ≤ ((ds[j] : ℕ) : ℝ) := (hds_get ⟨j, by omega⟩).1
      have hρg : ρ ≤ (1 / 2 : ℝ) * g_min := min_le_right _ _
      have hg := hg_le ⟨j, by omega⟩
      nlinarith [hlogX_pos]
    let Ps : List (ℕ → Prop) := (List.finRange K).map fun r =>
      fun s => (2 * ((ds[r.val]'(by omega) : ℕ) : ℝ) - (s : ℝ)) / Real.sqrt (2 * L) / Real.sqrt (timeGap t r) ≤ a r
    let E_list : List ℕ → Prop := fun xs => List.Forall₂ (fun P x => P x) Ps xs
    have hcongr_ev : probDyadicOddMod3 X m₀ Z₀ (fun N =>
        ∀ r : Fin K, (syrWalkProcess X (t r) N - syrWalkProcess X (prevTime t r) N) /
          Real.sqrt (timeGap t r) ≤ a r) =
        probDyadicOddMod3 X m₀ Z₀ (fun N => E_list (syracuseIncrements ds N)) := by
      apply probDyadicOddMod3_congr; intro N _
      have hlen_inc : (syracuseIncrements ds N).length = K := by
        have hi : ∀ l n, (syracuseIncrements l n).length = l.length := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons d rest ih => intro n; simp [syracuseIncrements, ih]
        rw [hi, hlen_ds]
      have hlen_Ps : Ps.length = K := by dsimp only [Ps]; simp
      dsimp only [E_list]
      rw [forall₂_iff_getElem_dk]
      constructor
      · intro hall
        refine ⟨by omega, fun i hi => ?_⟩
        have hstep := hall ⟨i, by omega⟩
        rw [syrWalkProcess_sub_eq_inc hmono (le_of_lt hlogX_pos) N ⟨i, by omega⟩] at hstep
        simp only [Ps, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        simpa [ds, hLeq] using hstep
      · rintro ⟨_, hget⟩ r
        rw [syrWalkProcess_sub_eq_inc hmono (le_of_lt hlogX_pos) N r]
        have hg := hget r.val (by omega)
        simp only [Ps, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta] at hg
        simpa [ds, hLeq] using hg
    have htv := hinc hLend_ge ds hslack hd_cond hm₀ Z₀ E_list
    rw [← hcongr_ev, hlen_ds] at htv
    have hrect := syrProcessLaw_rect ds Ps (by rw [hlen_ds]; dsimp only [Ps]; simp)
    have hzip_prod : (List.zipWith (fun d P => syrSumLaw d P) ds Ps).prod =
        ∏ r : Fin K, syrSumLaw (ds[r.val]'(by omega))
          (fun s => (2 * ((ds[r.val]'(by omega) : ℕ) : ℝ) - (s : ℝ)) / Real.sqrt (2 * L) / Real.sqrt (timeGap t r) ≤ a r) := by
      have hzip_eq : List.zipWith (fun d P => syrSumLaw d P) ds Ps =
          (List.finRange K).map fun r => syrSumLaw (ds[r.val]'(by omega))
            (fun s => ((2 : ℝ) * ((ds[r.val]'(by omega) : ℕ) : ℝ) - (s : ℝ)) / Real.sqrt (2 * L) / Real.sqrt (timeGap t r) ≤ a r) := by
        refine List.ext_getElem (by simp [hlen_ds, Ps]) fun i hi1 hi2 => ?_
        simp [Ps]
      rw [hzip_eq, list_prod_map_finRange_dk]
    have hfac_bd : ∀ r : Fin K,
        |syrSumLaw (ds[r.val]'(by omega))
            (fun s => (2 * ((ds[r.val]'(by omega) : ℕ) : ℝ) - (s : ℝ)) / Real.sqrt (2 * L) / Real.sqrt (timeGap t r) ≤ a r) -
          gaussianCDF (a r)| ≤ (2 * C_BE / Real.sqrt g_min + 4 / g_min) / Real.sqrt L := fun r =>
      donsker_walk_1d_factor_dk hCBE_pos hg_pos (hg_le r) (by linarith) hL_8g (hds_get r).1 (hds_get r).2 hBE
    have hprod_diff :
        |syrProcessLaw ds E_list - ∏ r : Fin K, gaussianCDF (a r)| ≤
          (K : ℝ) * ((2 * C_BE / Real.sqrt g_min + 4 / g_min) / Real.sqrt L) := by
      rw [hrect, hzip_prod]
      have h1 := prod_sub_prod_le_sum_dk Finset.univ
        (fun r : Fin K => syrSumLaw (ds[r.val]'(by omega))
          (fun s => (2 * ((ds[r.val]'(by omega) : ℕ) : ℝ) - (s : ℝ)) / Real.sqrt (2 * L) / Real.sqrt (timeGap t r) ≤ a r))
        (fun r : Fin K => gaussianCDF (a r))
        (fun r _ => syrSumLaw_nonneg _ _) (fun r _ => syrSumLaw_le_one _ _)
        (fun r _ => le_of_lt (gaussianCDF_pos_and_lt_one _).1) (fun r _ => le_of_lt (gaussianCDF_pos_and_lt_one _).2)
      have h2 : ∑ r : Fin K, |syrSumLaw (ds[r.val]'(by omega))
            (fun s => (2 * ((ds[r.val]'(by omega) : ℕ) : ℝ) - (s : ℝ)) / Real.sqrt (2 * L) / Real.sqrt (timeGap t r) ≤ a r) -
          gaussianCDF (a r)| ≤ ∑ _r : Fin K, ((2 * C_BE / Real.sqrt g_min + 4 / g_min) / Real.sqrt L) :=
        Finset.sum_le_sum fun r _ => hfac_bd r
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      exact le_trans h1 h2
    have htv_le : (K : ℝ) * C_dyn * L_end ^ (-(1 : ℝ)) ≤ (2 * (K : ℝ) * C_dyn / δ) / Real.sqrt L := by
      have hL_ge_rt : Real.sqrt L ≤ L := by
        have := Real.sqrt_le_sqrt (show L ≤ L ^ (2 : ℕ) by nlinarith)
        rwa [Real.sqrt_sq (le_of_lt hlogX_pos)] at this
      dsimp only [L_end]
      rw [Real.rpow_neg_one, ← div_eq_mul_inv]
      have hrew : (K : ℝ) * C_dyn / (δ / 2 * L) = (2 * (K : ℝ) * C_dyn / δ) / L := by
        field_simp [ne_of_gt hδ_pos, ne_of_gt hlogX_pos]
      rw [hrew]
      exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hlogX_pos) hL_ge_rt
    have htri := abs_sub_le
      (probDyadicOddMod3 X m₀ Z₀ (fun N =>
        ∀ r : Fin K, (syrWalkProcess X (t r) N - syrWalkProcess X (prevTime t r) N) / Real.sqrt (timeGap t r) ≤ a r))
      (syrProcessLaw ds E_list) (∏ r : Fin K, gaussianCDF (a r))
    rw [Nat.cast_one] at htv
    have hCmain_le : C_main / Real.sqrt L ≤ C_t / Real.sqrt L :=
      div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg L)
    have hrew_sum : (2 * (K : ℝ) * C_dyn / δ) / Real.sqrt L +
        (K : ℝ) * ((2 * C_BE / Real.sqrt g_min + 4 / g_min) / Real.sqrt L) = C_main / Real.sqrt L := by
      dsimp only [C_main]; ring
    linarith
  · push Not at hlarge
    have hp0 := probDyadicOddMod3_nonneg X m₀ Z₀ (fun N =>
      ∀ r : Fin K, (syrWalkProcess X (t r) N - syrWalkProcess X (prevTime t r) N) / Real.sqrt (timeGap t r) ≤ a r)
    have hp1 := probDyadicOddMod3_le_one X m₀ Z₀ (fun N =>
      ∀ r : Fin K, (syrWalkProcess X (t r) N - syrWalkProcess X (prevTime t r) N) / Real.sqrt (timeGap t r) ≤ a r)
    have hq0 : 0 ≤ ∏ r : Fin K, gaussianCDF (a r) :=
      Finset.prod_nonneg (fun r _ => le_of_lt (gaussianCDF_pos_and_lt_one _).1)
    have hq1 : ∏ r : Fin K, gaussianCDF (a r) ≤ 1 :=
      prod_le_one_of_mem_dk Finset.univ (fun r => gaussianCDF (a r))
        (fun r _ => le_of_lt (gaussianCDF_pos_and_lt_one _).1)
        (fun r _ => le_of_lt (gaussianCDF_pos_and_lt_one _).2)
    have habs1 : |probDyadicOddMod3 X m₀ Z₀ (fun N =>
        ∀ r : Fin K, (syrWalkProcess X (t r) N - syrWalkProcess X (prevTime t r) N) / Real.sqrt (timeGap t r) ≤ a r) -
      ∏ r : Fin K, gaussianCDF (a r)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hone : (1 : ℝ) ≤ C_t / Real.sqrt (Real.log (X : ℝ)) := by
      rw [one_le_div (Real.sqrt_pos.mpr hlogX_pos)]
      exact le_trans (Real.sqrt_le_sqrt (le_of_lt hlarge)) (le_max_left _ _)
    exact le_trans habs1 hone

private theorem dyadic_shell_log_bounds_dk {X k K_sh : ℕ} {η : ℝ}
    (hX : 2 ≤ X) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hL400 : 400 ≤ Real.log (X : ℝ))
    (hKsh_le : (K_sh : ℝ) * Real.log 2 + 2 ≤ η * Real.log (X : ℝ)) (hk : k < K_sh) :
    (1 - η) * Real.log (X : ℝ) ≤ Real.log ((X / 2 ^ k : ℕ) : ℝ) ∧
      Real.log ((X / 2 ^ k : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
  set L : ℝ := Real.log (X : ℝ)
  set Xk : ℕ := X / 2 ^ k
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_log2 : (k : ℝ) * Real.log 2 ≤ (K_sh : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hk)) (le_of_lt log_two_pos_dk)
  have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ Real.exp (η * L - 2) := by
    have h2pow : ((2 ^ k : ℕ) : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2pow]
    exact Real.exp_le_exp.mpr (by linarith)
  have hdiv_ge : (X : ℝ) / ((2 ^ k : ℕ) : ℝ) - 1 ≤ (Xk : ℝ) := by
    have hnat : X < 2 ^ k * (Xk + 1) := by
      dsimp only [Xk]; have := Nat.lt_div_mul_add (a := X) (b := 2 ^ k) (by positivity)
      linarith [Nat.mul_comm (X / 2 ^ k) (2 ^ k)]
    have hR : (X : ℝ) < ((2 ^ k : ℕ) : ℝ) * ((Xk : ℝ) + 1) := by exact_mod_cast hnat
    have hlt : (X : ℝ) / ((2 ^ k : ℕ) : ℝ) < (Xk : ℝ) + 1 :=
      (div_lt_iff₀ (show (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) by positivity)).mpr (by linarith)
    linarith
  have hXk_ge : Real.exp ((1 - η) * L) ≤ (Xk : ℝ) := by
    have hratio : Real.exp ((1 - η) * L + 2) ≤ (X : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.exp ((1 - η) * L + 2) * ((2 ^ k : ℕ) : ℝ)
          ≤ Real.exp ((1 - η) * L + 2) * Real.exp (η * L - 2) :=
            mul_le_mul_of_nonneg_left h2k_le (le_of_lt (Real.exp_pos _))
        _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
        _ = (X : ℝ) := Real.exp_log hX_pos
    have hexp2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have he1 : (1 : ℝ) ≤ Real.exp ((1 - η) * L) := Real.one_le_exp (by nlinarith)
    rw [Real.exp_add] at hratio; nlinarith
  have hlogXk_ge : (1 - η) * L ≤ Real.log (Xk : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hXk_ge; rwa [Real.log_exp] at this
  have hlogXk_le : Real.log (Xk : ℝ) ≤ L :=
    Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hXk_ge) (by exact_mod_cast Nat.div_le_self X (2 ^ k))
  exact ⟨hlogXk_ge, hlogXk_le⟩

private theorem oddIcc_core_ratio_le_dk {X K_sh : ℕ} {η : ℝ}
    (hX : 2 ≤ X) (hη4 : η ≤ 1 / 4) (hL400 : 400 ≤ Real.log (X : ℝ))
    (hKsh_ge : Real.log (Real.log (X : ℝ)) ≤ (K_sh : ℝ) * Real.log 2)
    (hKsh_le : (K_sh : ℝ) * Real.log 2 + 2 ≤ η * Real.log (X : ℝ)) :
    ((oddIcc (X / 2 ^ K_sh)).card : ℝ) / ((oddIcc X).card : ℝ) ≤ 4 / Real.log (X : ℝ) := by
  set L : ℝ := Real.log (X : ℝ)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := by linarith
  rw [oddIcc_card_eq, oddIcc_card_eq]
  have h2K_ge : L ≤ ((2 ^ K_sh : ℕ) : ℝ) := by
    have h2pow : ((2 ^ K_sh : ℕ) : ℝ) = Real.exp ((K_sh : ℝ) * Real.log 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2pow]
    calc L = Real.exp (Real.log L) := (Real.exp_log hL_pos).symm
      _ ≤ Real.exp ((K_sh : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hKsh_ge
  have hX_ge_4_2K : 4 * ((2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) := by
    have h2K_le : ((2 ^ K_sh : ℕ) : ℝ) ≤ Real.exp (η * L - 2) := by
      have h2pow : ((2 ^ K_sh : ℕ) : ℝ) = Real.exp ((K_sh : ℝ) * Real.log 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2pow]
      exact Real.exp_le_exp.mpr (by linarith)
    have h4 : (4 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]
    have h1 : 4 * Real.exp (η * L - 2) ≤ Real.exp L := by
      calc 4 * Real.exp (η * L - 2)
          ≤ Real.exp 200 * Real.exp (η * L - 2) := mul_le_mul_of_nonneg_right h4 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (200 + (η * L - 2)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.exp_log hX_pos] at h1; linarith
  have hnum_le : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
    have hdiv : ((X / 2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X (2 ^ K_sh)
    have h2 : 2 * (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ K_sh : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show 2 * ((X / 2 ^ K_sh + 1) / 2) ≤ X / 2 ^ K_sh + 1 by omega)
    have hge2 : (1 : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hden_ge : (X : ℝ) / 4 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
    have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show X ≤ 2 * ((X + 1) / 2) by omega)
    linarith
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < (((X + 1) / 2 : ℕ) : ℝ))]
  calc (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ)
      ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := hnum_le
    _ ≤ (X : ℝ) / L := div_le_div_of_nonneg_left (le_of_lt hX_pos) hL_pos h2K_ge
    _ = (4 / L) * ((X : ℝ) / 4) := by ring
    _ ≤ (4 / L) * (((X + 1) / 2 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hden_ge (by positivity)

private theorem ksh_log_le_eta_dk {L η : ℝ} (hL400 : 400 ≤ L) (hη0 : 0 < η)
    (hL_η : (16 / η) ^ (4 : ℕ) ≤ L) :
    ((⌊Real.log L / Real.log 2⌋₊ + 1 : ℕ) : ℝ) * Real.log 2 + 2 ≤ η * L := by
  have hLpos : 0 < L := by linarith
  have hlogL : Real.log L ≤ 4 * L ^ ((1 / 4 : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos (1 / 4 : ℝ))
    rw [Real.log_rpow hLpos] at h1; linarith
  have hq : 16 / η ≤ L ^ ((1 / 4 : ℝ)) := by
    have h := Real.rpow_le_rpow (by positivity) hL_η (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h; norm_num at h; exact h
  have h16 : 16 ≤ η * L ^ ((1 / 4 : ℝ)) := by have := (div_le_iff₀ hη0).mp hq; linarith
  have hhalf : L ^ ((1 / 4 : ℝ)) * L ^ ((1 / 4 : ℝ)) ≤ L := by
    rw [← Real.rpow_add hLpos]
    calc L ^ ((1 / 4 : ℝ) + 1 / 4) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = L := Real.rpow_one L
  have hlogL_η : Real.log L ≤ (η / 4) * L := by
    have h1 : 4 * L ^ ((1 / 4 : ℝ)) ≤ (η / 4) * L ^ ((1 / 4 : ℝ)) * L ^ ((1 / 4 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right h16 (show 0 ≤ L ^ ((1 / 4 : ℝ)) by positivity); linarith
    have h2 := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ η / 4 by positivity)
    linarith
  have hK_fl : (⌊Real.log L / Real.log 2⌋₊ : ℝ) * Real.log 2 ≤ Real.log L := by
    have := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ L by linarith)) (le_of_lt log_two_pos_dk)))
      (le_of_lt log_two_pos_dk)
    rwa [div_mul_cancel₀ _ (ne_of_gt log_two_pos_dk)] at this
  have hηL_16 : 16 ≤ η * L := by
    have hle1 : L ^ ((1 / 4 : ℝ)) ≤ L := by
      calc L ^ ((1 / 4 : ℝ)) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = L := Real.rpow_one L
    have := mul_le_mul_of_nonneg_left hle1 (le_of_lt hη0); linarith
  push_cast; linarith [log_two_lt_one_dk]

/-- **Tier 1 (`donsker_fin_dim_clt_walk`) — Quantitative Finite-Dimensional Brownian Motion CLT
for `syrWalkProcess` on ALL odd integers `oddIcc X`**:
Lifts `donsker_fin_dim_clt_walk_dyadic` from dyadic intervals to `oddIcc X` while preserving
the sharp uniform rate `C_t / √(log X)`. -/
theorem donsker_fin_dim_clt_walk {K : ℕ} (hK : 1 ≤ K)
    (t : Fin K → ℝ) (hmono : StrictMono t)
    (ht0 : 0 < t ⟨0, hK⟩) (htlast : t ⟨K - 1, by omega⟩ < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ C_t : ℝ, 0 < C_t ∧
      ∀ {X : ℕ}, 2 ≤ X → ∀ (a : Fin K → ℝ),
        |probOddIcc X (fun N =>
            ∀ r : Fin K,
              (syrWalkProcess X (t r) N - syrWalkProcess X (prevTime t r) N) /
                Real.sqrt (timeGap t r) ≤ a r) -
          ∏ r : Fin K, gaussianCDF (a r)| ≤ C_t / Real.sqrt (Real.log (X : ℝ)) := by
  let gaps : Finset ℝ := (Finset.univ : Finset (Fin K)).image (timeGap t)
  have hgaps_ne : gaps.Nonempty := ⟨timeGap t ⟨0, hK⟩, Finset.mem_image.mpr ⟨⟨0, hK⟩, Finset.mem_univ _, rfl⟩⟩
  set g_min : ℝ := gaps.min' hgaps_ne
  have hg_pos : 0 < g_min := by
    rcases Finset.mem_image.mp (Finset.min'_mem gaps hgaps_ne) with ⟨r, _, hr⟩
    dsimp only [g_min]; rw [← hr]; unfold timeGap; split_ifs with h0
    · have : r = ⟨0, hK⟩ := Fin.ext h0; subst this; exact ht0
    · exact sub_pos.mpr (hmono (show (⟨r.val - 1, by omega⟩ : Fin K) < r by simp [Fin.lt_def]; omega))
  have hg_le : ∀ r : Fin K, g_min ≤ timeGap t r :=
    fun r => Finset.min'_le gaps _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
  set δ : ℝ := 1 - t ⟨K - 1, by omega⟩ * Real.log (4 / 3 : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ]; have := (lt_div_iff₀ log_four_thirds_pos_dk).mp htlast; linarith
  set ρ : ℝ := min ((2 / 5 : ℝ) * tvBeta) ((1 / 2 : ℝ) * g_min)
  have hρ0 : 0 < ρ := lt_min (mul_pos (by norm_num) (by linarith [tvBeta_bounds_dk.1])) (by positivity)
  have hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta := min_le_left _ _
  obtain ⟨D_1, L_0, C_dyn, hD1_pos, hL0_400, hCdyn_pos, hinc⟩ :=
    tv_donsker_increments 1 (by omega) hρ0 hρle
  set η : ℝ := min (δ / 4) (1 / 4 : ℝ)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le4 : η ≤ 1 / 4 := min_le_right _ _
  have hη_leδ : η ≤ δ / 4 := min_le_left _ _
  set L_thr : ℝ := max (max (4 * L_0 / δ) (8 / g_min))
    (max (max 400 ((16 / η) ^ (4 : ℕ))) ((8 * (K : ℝ) * D_1 / δ) ^ (4 : ℕ)))
  have hLthr_pos : 0 < L_thr := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 400)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨c_t, C_dy, hc_t_pos, hCdy_pos, hdy⟩ := donsker_fin_dim_clt_walk_dyadic hK t hmono ht0 htlast
  set C_main : ℝ := 8 * (K : ℝ) * C_dyn / δ + C_dy + 4
  set C_t : ℝ := max (Real.sqrt L_thr) C_main
  have hCt_pos : 0 < C_t := lt_of_lt_of_le (Real.sqrt_pos.mpr hLthr_pos) (le_max_left _ _)
  refine ⟨C_t, hCt_pos, fun {X} hX2 a => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_thr ≤ Real.log (X : ℝ)
  · set L : ℝ := Real.log (X : ℝ)
    have hLeq : Real.log (X : ℝ) = L := rfl
    have hL400 : 400 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlarge))
    have hL_8g : 8 / g_min ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlarge)
    have hL_4L0 : 4 * L_0 / δ ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlarge)
    have hL_η : (16 / η) ^ (4 : ℕ) ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlarge))
    have hL_KD : (8 * (K : ℝ) * D_1 / δ) ^ (4 : ℕ) ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlarge)
    set ds : List ℕ := donskerIncrements t X
    have hlen_ds : ds.length = K := by unfold ds donskerIncrements; simp
    set K_sh : ℕ := ⌊Real.log L / Real.log 2⌋₊ + 1
    have hKsh_ge : Real.log L ≤ (K_sh : ℝ) * Real.log 2 := by
      have hfl := Nat.lt_floor_add_one (Real.log L / Real.log 2)
      have h1 : Real.log L / Real.log 2 ≤ (K_sh : ℝ) := by dsimp only [K_sh]; push_cast; linarith
      exact (div_le_iff₀ log_two_pos_dk).mp h1
    have hKsh_le : (K_sh : ℝ) * Real.log 2 + 2 ≤ η * L := ksh_log_le_eta_dk hL400 hη_pos hL_η
    let Ps : List (ℕ → Prop) := (List.finRange K).map fun r =>
      fun s => (2 * ((ds[r.val]'(by omega) : ℕ) : ℝ) - (s : ℝ)) / Real.sqrt (2 * L) / Real.sqrt (timeGap t r) ≤ a r
    let E_list : List ℕ → Prop := fun xs => List.Forall₂ (fun P x => P x) Ps xs
    let Ev : ℕ → Prop := fun N =>
      ∀ r : Fin K, (syrWalkProcess X (t r) N - syrWalkProcess X (prevTime t r) N) / Real.sqrt (timeGap t r) ≤ a r
    have hcongr_ev : ∀ Y, probDyadicOddMod3 Y 0 0 Ev =
        probDyadicOddMod3 Y 0 0 (fun N => E_list (syracuseIncrements ds N)) := by
      intro Y; apply probDyadicOddMod3_congr; intro N _
      have hlen_inc : (syracuseIncrements ds N).length = K := by
        have hi : ∀ l n, (syracuseIncrements l n).length = l.length := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons d rest ih => intro n; simp [syracuseIncrements, ih]
        rw [hi, hlen_ds]
      have hlen_Ps : Ps.length = K := by dsimp only [Ps]; simp
      dsimp only [E_list, Ev]
      rw [forall₂_iff_getElem_dk]
      constructor
      · intro hall; refine ⟨by omega, fun i hi => ?_⟩
        have hstep := hall ⟨i, by omega⟩
        rw [syrWalkProcess_sub_eq_inc hmono (le_of_lt hlogX_pos) N ⟨i, by omega⟩] at hstep
        simp only [Ps, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        simpa [ds, hLeq] using hstep
      · rintro ⟨_, hget⟩ r
        rw [syrWalkProcess_sub_eq_inc hmono (le_of_lt hlogX_pos) N r]
        have hg := hget r.val (by omega)
        simp only [Ps, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta] at hg
        simpa [ds, hLeq] using hg
    have hds_sum : (ds.sum : ℝ) ≤ t ⟨K - 1, by omega⟩ * L := by
      have hsum_nat : ds.sum = ⌊t ⟨K - 1, by omega⟩ * L⌋₊ := by
        simpa [ds, hLeq] using donskerIncrements_sum_eq_dk hK hmono (le_of_lt hlogX_pos)
      rw [hsum_nat]
      have htr_pos : 0 < t ⟨K - 1, by omega⟩ := by
        by_cases h1 : K - 1 = 0
        · have : (⟨K - 1, by omega⟩ : Fin K) = ⟨0, hK⟩ := Fin.ext h1; rw [this]; exact ht0
        · exact lt_trans ht0 (hmono (show (⟨0, hK⟩ : Fin K) < ⟨K - 1, by omega⟩ by simp [Fin.lt_def]; omega))
      exact Nat.floor_le (mul_nonneg (le_of_lt htr_pos) (le_of_lt hlogX_pos))
    have hds_lo : ∀ d ∈ ds, ρ * L ≤ (d : ℝ) := by
      intro d hd; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
      set r : Fin K := ⟨j, by omega⟩
      have hgapL_ge8 : 8 ≤ timeGap t r * L := by
        have h1 : 8 ≤ g_min * L := by have := (div_le_iff₀ hg_pos).mp hL_8g; linarith
        have h2 := mul_le_mul_of_nonneg_right (hg_le r) (le_of_lt hlogX_pos); linarith
      have hd_eq : ds[r.val]'(by omega) = ⌊t r * L⌋₊ - ⌊prevTime t r * L⌋₊ := by
        simpa [ds, hLeq] using donskerIncrements_getElem_dk (t := t) (X := X) r
      have hprev_le : ⌊prevTime t r * L⌋₊ ≤ ⌊t r * L⌋₊ := by
        unfold prevTime; split_ifs with h0
        · simp
        · exact Nat.floor_mono (mul_le_mul_of_nonneg_right
            (le_of_lt (hmono (show (⟨r.val - 1, by omega⟩ : Fin K) < r by simp [Fin.lt_def]; omega))) (le_of_lt hlogX_pos))
      have hgap_eq : timeGap t r * L = t r * L - prevTime t r * L := by
        unfold timeGap prevTime; split_ifs <;> ring
      have hprev_nn : 0 ≤ prevTime t r * L := by
        unfold prevTime; split_ifs with h0
        · simp
        · have htr_pos : 0 < t ⟨r.val - 1, by omega⟩ := by
            by_cases h1 : r.val - 1 = 0
            · have : (⟨r.val - 1, by omega⟩ : Fin K) = ⟨0, hK⟩ := Fin.ext h1; rw [this]; exact ht0
            · exact lt_trans ht0 (hmono (show (⟨0, hK⟩ : Fin K) < ⟨r.val - 1, by omega⟩ by simp [Fin.lt_def]; omega))
          exact mul_nonneg (le_of_lt htr_pos) (le_of_lt hlogX_pos)
      have hlt1 := Nat.lt_floor_add_one (t r * L)
      have hfl2 := Nat.floor_le hprev_nn
      have hge_half : (1 / 2 : ℝ) * timeGap t r * L ≤ ((ds[j] : ℕ) : ℝ) := by
        change (1 / 2 : ℝ) * timeGap t r * L ≤ ((ds[r.val]'(by omega) : ℕ) : ℝ)
        rw [hd_eq, Nat.cast_sub hprev_le]; linarith
      have hρg : ρ ≤ (1 / 2 : ℝ) * g_min := min_le_right _ _
      nlinarith [hg_le r, hlogX_pos]
    have hKD_le : (K : ℝ) * D_1 * (2 * L ^ ((3 / 4 : ℝ))) ≤ (δ / 4) * L := by
      have h1 := Real.rpow_le_rpow (by positivity) hL_KD (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1; norm_num at h1
      have h2 := (div_le_iff₀ hδ_pos).mp h1
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ L ^ ((3 / 4 : ℝ)) by positivity)
      have hrew : L ^ ((1 / 4 : ℝ)) * δ * L ^ ((3 / 4 : ℝ)) = δ * L := by
        rw [mul_right_comm, ← Real.rpow_add hlogX_pos]; norm_num; ring
      linarith
    have hrt_le := sqrt_mul_log_le_two_rpow_dk (by linarith : 4 ≤ L)
    have hshells : ∀ k < K_sh,
        |probDyadicOddMod3 (X / 2 ^ k) 0 0 Ev - syrProcessLaw ds E_list| ≤
          (4 * (K : ℝ) * C_dyn / δ) / L := by
      intro k hk
      rw [hcongr_ev (X / 2 ^ k)]
      set Xk : ℕ := X / 2 ^ k
      obtain ⟨hlogXk_ge, hlogXk_le⟩ := dyadic_shell_log_bounds_dk hX2 hη_pos hη_le4 hL400 hKsh_le hk
      set L_end : ℝ := (δ / 4) * L
      have hLend_ge : L_0 ≤ L_end := by dsimp only [L_end]; have := (div_le_iff₀ hδ_pos).mp hL_4L0; linarith
      have hslack_k : L_end + (ds.sum : ℝ) * Real.log (4 / 3 : ℝ) +
          (ds.length : ℝ) * D_1 * Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤
          Real.log (Xk : ℝ) := by
        have hrt_mono : Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤
            Real.sqrt (L * Real.log L) := by
          apply Real.sqrt_le_sqrt
          exact mul_le_mul hlogXk_le (Real.log_le_log (by nlinarith) hlogXk_le)
            (Real.log_nonneg (by nlinarith)) (le_of_lt hlogX_pos)
        have hmul_sum := mul_le_mul_of_nonneg_right hds_sum (le_of_lt log_four_thirds_pos_dk)
        have hmul_KD := mul_le_mul_of_nonneg_left (le_trans hrt_mono hrt_le) (show 0 ≤ (K : ℝ) * D_1 by positivity)
        have hη_L : η * L ≤ (δ / 4) * L := mul_le_mul_of_nonneg_right hη_leδ (le_of_lt hlogX_pos)
        rw [hlen_ds]; dsimp only [L_end, δ] at hKD_le hη_L ⊢
        linarith
      have hd_cond_k : ∀ d ∈ ds, d = 0 ∨ ρ * Real.log (Xk : ℝ) ≤ (d : ℝ) := fun d hd =>
        Or.inr (le_trans (mul_le_mul_of_nonneg_left hlogXk_le (le_of_lt hρ0)) (hds_lo d hd))
      have hres := hinc hLend_ge ds hslack_k hd_cond_k (Nat.zero_le _) (0 : ZMod (3 ^ 0)) E_list
      rw [hlen_ds, Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at hres
      have hrew : (K : ℝ) * C_dyn / L_end = (4 * (K : ℝ) * C_dyn / δ) / L := by
        dsimp only [L_end]; field_simp [ne_of_gt hδ_pos, ne_of_gt hlogX_pos]
      rwa [hrew] at hres
    have hlift := probOddIcc_sub_le_of_dyadic (X := X) (K := K_sh) (by omega) Ev
      (syrProcessLaw_nonneg ds E_list) (syrProcessLaw_le_one ds E_list) (by positivity) hshells
    have hcore_le := oddIcc_core_ratio_le_dk hX2 hη_le4 hL400 hKsh_ge hKsh_le
    have hshell0 := hshells 0 (by omega : 0 < K_sh)
    simp only [pow_zero, Nat.div_one] at hshell0
    have hdy0 := hdy hX2 (Nat.zero_le _) (0 : ZMod (3 ^ 0)) a
    rw [hLeq] at hdy0
    have hL_ge_rt : Real.sqrt L ≤ L := by
      have := Real.sqrt_le_sqrt (show L ≤ L ^ (2 : ℕ) by nlinarith only [hL400])
      rwa [Real.sqrt_sq (le_of_lt hlogX_pos)] at this
    have hinv_rt : ∀ {A_c : ℝ}, 0 ≤ A_c → A_c / L ≤ A_c / Real.sqrt L := fun hA =>
      div_le_div_of_nonneg_left hA (Real.sqrt_pos.mpr hlogX_pos) hL_ge_rt
    have htri1 := abs_sub_le (probOddIcc X Ev) (syrProcessLaw ds E_list) (∏ r : Fin K, gaussianCDF (a r))
    have htri2 := abs_sub_le (syrProcessLaw ds E_list) (probDyadicOddMod3 X 0 0 Ev) (∏ r : Fin K, gaussianCDF (a r))
    rw [abs_sub_comm (syrProcessLaw ds E_list) (probDyadicOddMod3 X 0 0 Ev)] at htri2
    have h1 := hinv_rt (show 0 ≤ 4 * (K : ℝ) * C_dyn / δ by positivity)
    have h2 := hinv_rt (show (0 : ℝ) ≤ 4 by norm_num)
    have hCmain_le : C_main / Real.sqrt L ≤ C_t / Real.sqrt L :=
      div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg L)
    have hrew : (4 * (K : ℝ) * C_dyn / δ) / Real.sqrt L + 4 / Real.sqrt L +
        (4 * (K : ℝ) * C_dyn / δ) / Real.sqrt L + C_dy / Real.sqrt L = C_main / Real.sqrt L := by
      dsimp only [C_main]; ring
    change |probOddIcc X Ev - ∏ r : Fin K, gaussianCDF (a r)| ≤ C_t / Real.sqrt L
    change |probDyadicOddMod3 X 0 0 Ev - ∏ r : Fin K, gaussianCDF (a r)| ≤ C_dy / Real.sqrt L at hdy0
    linarith [htri1, htri2, hlift, hcore_le, hshell0, hdy0, h1, h2, hCmain_le, hrew]
  · push Not at hlarge
    have hp0 := probOddIcc_nonneg X (fun N =>
      ∀ r : Fin K, (syrWalkProcess X (t r) N - syrWalkProcess X (prevTime t r) N) / Real.sqrt (timeGap t r) ≤ a r)
    have hp1 := probOddIcc_le_one X (fun N =>
      ∀ r : Fin K, (syrWalkProcess X (t r) N - syrWalkProcess X (prevTime t r) N) / Real.sqrt (timeGap t r) ≤ a r)
    have hq0 : 0 ≤ ∏ r : Fin K, gaussianCDF (a r) :=
      Finset.prod_nonneg (fun r _ => le_of_lt (gaussianCDF_pos_and_lt_one _).1)
    have hq1 : ∏ r : Fin K, gaussianCDF (a r) ≤ 1 :=
      prod_le_one_of_mem_dk Finset.univ (fun r => gaussianCDF (a r))
        (fun r _ => le_of_lt (gaussianCDF_pos_and_lt_one _).1)
        (fun r _ => le_of_lt (gaussianCDF_pos_and_lt_one _).2)
    have habs1 : |probOddIcc X (fun N =>
        ∀ r : Fin K, (syrWalkProcess X (t r) N - syrWalkProcess X (prevTime t r) N) / Real.sqrt (timeGap t r) ≤ a r) -
      ∏ r : Fin K, gaussianCDF (a r)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hone : (1 : ℝ) ≤ C_t / Real.sqrt (Real.log (X : ℝ)) := by
      rw [one_le_div (Real.sqrt_pos.mpr hlogX_pos)]
      exact le_trans (Real.sqrt_le_sqrt (le_of_lt hlarge)) (le_max_left _ _)
    exact le_trans habs1 hone

/-- **Tier 1 (`donsker_fin_dim_clt`) — Quantitative Finite-Dimensional Brownian Motion CLT
for the Actual Detrended Syracuse Log-Orbit Process `syrLogProcess` on `oddIcc X`**:
For every `K ≥ 1` and strictly increasing `0 < t_0 < ... < t_{K-1} < 1 / log(4/3)`,
uniformly over ALL `a : Fin K → ℝ`, the `K` normalized log-orbit increments converge jointly
to `∏ r, gaussianCDF (a r)` with explicit sharp rate `C_t / √(log X)`. -/
theorem donsker_fin_dim_clt {K : ℕ} (hK : 1 ≤ K)
    (t : Fin K → ℝ) (hmono : StrictMono t)
    (ht0 : 0 < t ⟨0, hK⟩) (htlast : t ⟨K - 1, by omega⟩ < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ C_t : ℝ, 0 < C_t ∧
      ∀ {X : ℕ}, 2 ≤ X → ∀ (a : Fin K → ℝ),
        |probOddIcc X (fun N =>
            ∀ r : Fin K,
              (syrLogProcess X (t r) N - syrLogProcess X (prevTime t r) N) /
                Real.sqrt (timeGap t r) ≤ a r) -
          ∏ r : Fin K, gaussianCDF (a r)| ≤ C_t / Real.sqrt (Real.log (X : ℝ)) := by
  let gaps : Finset ℝ := (Finset.univ : Finset (Fin K)).image (timeGap t)
  have hgaps_ne : gaps.Nonempty := ⟨timeGap t ⟨0, hK⟩, Finset.mem_image.mpr ⟨⟨0, hK⟩, Finset.mem_univ _, rfl⟩⟩
  set g_min : ℝ := gaps.min' hgaps_ne
  have hg_pos : 0 < g_min := by
    rcases Finset.mem_image.mp (Finset.min'_mem gaps hgaps_ne) with ⟨r, _, hr⟩
    dsimp only [g_min]; rw [← hr]; unfold timeGap; split_ifs with h0
    · have : r = ⟨0, hK⟩ := Fin.ext h0; subst this; exact ht0
    · exact sub_pos.mpr (hmono (show (⟨r.val - 1, by omega⟩ : Fin K) < r by simp [Fin.lt_def]; omega))
  have hg_le : ∀ r : Fin K, g_min ≤ timeGap t r :=
    fun r => Finset.min'_le gaps _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
  set c_last : ℝ := t ⟨K - 1, by omega⟩
  have hclast_pos : 0 < c_last := by
    dsimp only [c_last]; by_cases h1 : K - 1 = 0
    · have : (⟨K - 1, by omega⟩ : Fin K) = ⟨0, hK⟩ := Fin.ext h1; rw [this]; exact ht0
    · exact lt_trans ht0 (hmono (show (⟨0, hK⟩ : Fin K) < ⟨K - 1, by omega⟩ by simp [Fin.lt_def]; omega))
  obtain ⟨C_w, hCw_pos, hw⟩ := donsker_fin_dim_clt_walk hK t hmono ht0 htlast
  obtain ⟨K_lin, hKlin_pos, hlin⟩ := probOddIcc_log_orbit_approx 1 (by omega) hclast_pos htlast
  set ε_c : ℝ := 1 - c_last * Real.log (4 / 3 : ℝ)
  have hεc_pos : 0 < ε_c := by dsimp only [ε_c]; have := (lt_div_iff₀ log_four_thirds_pos_dk).mp htlast; linarith
  set C_shift : ℝ := 2 * (K : ℝ) / (Real.sqrt 2 * Real.log 2 * Real.sqrt g_min)
  set L_thr : ℝ := max 4 (4 / ε_c)
  set C_t : ℝ := max (Real.sqrt L_thr) (C_w + K_lin + C_shift)
  have hCt_pos : 0 < C_t := lt_of_lt_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_left _ _)))
    (le_max_left _ _)
  refine ⟨C_t, hCt_pos, fun {X} hX2 a => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_thr ≤ Real.log (X : ℝ)
  · set L : ℝ := Real.log (X : ℝ)
    have hLeq : Real.log (X : ℝ) = L := rfl
    have hL4 : 4 ≤ L := le_trans (le_max_left _ _) hlarge
    have hLε : 4 / ε_c ≤ L := le_trans (le_max_right _ _) hlarge
    set m : ℕ := ⌊c_last * L⌋₊
    set Bad : ℕ → Prop := fun N => ∃ j ≤ m,
      (X : ℝ) ^ (-(ε_c / 4)) < Real.log (syracuseIter j N : ℝ) -
        (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
    have hBad : probOddIcc X Bad ≤ K_lin / Real.sqrt L := by
      have h1 := hlin hX2 (le_rfl : m ≤ ⌊c_last * L⌋₊)
      rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
      have hL_ge_rt : Real.sqrt L ≤ L := by
        have := Real.sqrt_le_sqrt (show L ≤ L ^ (2 : ℕ) by nlinarith)
        rwa [Real.sqrt_sq (le_of_lt hlogX_pos)] at this
      exact le_trans h1 (div_le_div_of_nonneg_left (le_of_lt hKlin_pos) (Real.sqrt_pos.mpr hlogX_pos) hL_ge_rt)
    set η : ℝ := 2 * (X : ℝ) ^ (-(ε_c / 4)) / (Real.sqrt 2 * Real.log 2 * Real.sqrt L * Real.sqrt g_min)
    have hη_pos : 0 < η := by
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have := log_two_pos_dk; positivity
    have hη_le : (K : ℝ) * η ≤ C_shift / Real.sqrt L := by
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow_le1 : (X : ℝ) ^ (-(ε_c / 4)) ≤ 1 := by
        rw [Real.rpow_def_of_pos hX_pos]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      have h1 : η ≤ 2 / (Real.sqrt 2 * Real.log 2 * Real.sqrt g_min) / Real.sqrt L := by
        dsimp only [η]
        have hrew : 2 / (Real.sqrt 2 * Real.log 2 * Real.sqrt g_min) / Real.sqrt L =
            2 * 1 / (Real.sqrt 2 * Real.log 2 * Real.sqrt L * Real.sqrt g_min) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le1 (by norm_num))
          (by have := log_two_pos_dk; positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
      have hrew2 : (K : ℝ) * (2 / (Real.sqrt 2 * Real.log 2 * Real.sqrt g_min) / Real.sqrt L) =
          C_shift / Real.sqrt L := by dsimp only [C_shift]; ring
      linarith
    have hpt_diff : ∀ N ∈ oddIcc X, ¬ Bad N → ∀ u : ℝ, 0 ≤ u → u ≤ c_last →
        |syrLogProcess X u N - syrWalkProcess X u N| ≤
          (X : ℝ) ^ (-(ε_c / 4)) / (Real.sqrt 2 * Real.log 2 * Real.sqrt L) := by
      intro N hN hnotB u hu0 huc
      have hModd : Odd N := (Finset.mem_filter.mp hN).2
      set j : ℕ := ⌊u * L⌋₊
      have hjm : j ≤ m := Nat.floor_mono (mul_le_mul_of_nonneg_right huc (le_of_lt hlogX_pos))
      have hlo_j := log_syracuseIter_ge_linear (k := j) hModd
      have hhi_j : Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤
          (X : ℝ) ^ (-(ε_c / 4)) := by
        by_contra hgt; push Not at hgt; exact hnotB ⟨j, hjm, hgt⟩
      have hdiff_eq : syrLogProcess X u N - syrWalkProcess X u N =
          (Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) /
          (Real.sqrt 2 * Real.log 2 * Real.sqrt L) := by
        unfold syrLogProcess syrWalkProcess
        rw [hLeq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h43 := log_four_thirds_eq_dk
        have hne1 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        have hne2 : Real.log 2 ≠ 0 := ne_of_gt log_two_pos_dk
        have hne3 : Real.sqrt L ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlogX_pos)
        field_simp [hne1, hne2, hne3]
        dsimp only [j]; rw [h43]; ring
      have hden_pos : 0 < Real.sqrt 2 * Real.log 2 * Real.sqrt L :=
        mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) log_two_pos_dk) (Real.sqrt_pos.mpr hlogX_pos)
      rw [hdiff_eq, abs_div, abs_of_pos hden_pos, abs_of_nonneg (by linarith only [hlo_j])]
      exact div_le_div_of_nonneg_right hhi_j (le_of_lt hden_pos)
    let EvLog : ℕ → Prop := fun N =>
      ∀ r : Fin K, (syrLogProcess X (t r) N - syrLogProcess X (prevTime t r) N) / Real.sqrt (timeGap t r) ≤ a r
    let EvWalk : (Fin K → ℝ) → ℕ → Prop := fun b N =>
      ∀ r : Fin K, (syrWalkProcess X (t r) N - syrWalkProcess X (prevTime t r) N) / Real.sqrt (timeGap t r) ≤ b r
    have htr_bounds : ∀ r : Fin K, (0 ≤ t r ∧ t r ≤ c_last) ∧ (0 ≤ prevTime t r ∧ prevTime t r ≤ c_last) := by
      intro r
      have htr_le : t r ≤ c_last := by
        dsimp only [c_last]
        exact hmono.monotone (show r ≤ ⟨K - 1, by omega⟩ by simp [Fin.le_def]; omega)
      have htr_nn : 0 ≤ t r := le_of_lt (lt_of_lt_of_le ht0 (hmono.monotone (show (⟨0, hK⟩ : Fin K) ≤ r by simp [Fin.le_def])))
      refine ⟨⟨htr_nn, htr_le⟩, ?_⟩
      unfold prevTime; split_ifs with h0
      · exact ⟨le_rfl, le_of_lt hclast_pos⟩
      · exact ⟨le_of_lt (lt_of_lt_of_le ht0 (hmono.monotone (show (⟨0, hK⟩ : Fin K) ≤ ⟨r.val - 1, by omega⟩ by simp [Fin.le_def]))),
          hmono.monotone (show (⟨r.val - 1, by omega⟩ : Fin K) ≤ ⟨K - 1, by omega⟩ by simp [Fin.le_def]; omega)⟩
    have hdiff_inc : ∀ N ∈ oddIcc X, ¬ Bad N → ∀ r : Fin K,
        |(syrLogProcess X (t r) N - syrLogProcess X (prevTime t r) N) / Real.sqrt (timeGap t r) -
          (syrWalkProcess X (t r) N - syrWalkProcess X (prevTime t r) N) / Real.sqrt (timeGap t r)| ≤ η := by
      intro N hN hb r
      have h1 := hpt_diff N hN hb (t r) (htr_bounds r).1.1 (htr_bounds r).1.2
      have h2 := hpt_diff N hN hb (prevTime t r) (htr_bounds r).2.1 (htr_bounds r).2.2
      have hrt_gap : Real.sqrt g_min ≤ Real.sqrt (timeGap t r) := Real.sqrt_le_sqrt (hg_le r)
      have hgap_pos : 0 < Real.sqrt (timeGap t r) := Real.sqrt_pos.mpr (lt_of_lt_of_le hg_pos (hg_le r))
      rw [← sub_div, abs_div, abs_of_pos hgap_pos]
      have hnum : |(syrLogProcess X (t r) N - syrLogProcess X (prevTime t r) N) -
          (syrWalkProcess X (t r) N - syrWalkProcess X (prevTime t r) N)| ≤
          2 * (X : ℝ) ^ (-(ε_c / 4)) / (Real.sqrt 2 * Real.log 2 * Real.sqrt L) := by
        have hrew : (syrLogProcess X (t r) N - syrLogProcess X (prevTime t r) N) -
            (syrWalkProcess X (t r) N - syrWalkProcess X (prevTime t r) N) =
            (syrLogProcess X (t r) N - syrWalkProcess X (t r) N) -
            (syrLogProcess X (prevTime t r) N - syrWalkProcess X (prevTime t r) N) := by ring
        rw [hrew]
        have htri := abs_sub (syrLogProcess X (t r) N - syrWalkProcess X (t r) N)
          (syrLogProcess X (prevTime t r) N - syrWalkProcess X (prevTime t r) N)
        have hadd := add_le_add h1 h2
        have h2eq : (X : ℝ) ^ (-(ε_c / 4)) / (Real.sqrt 2 * Real.log 2 * Real.sqrt L) +
            (X : ℝ) ^ (-(ε_c / 4)) / (Real.sqrt 2 * Real.log 2 * Real.sqrt L) =
            2 * (X : ℝ) ^ (-(ε_c / 4)) / (Real.sqrt 2 * Real.log 2 * Real.sqrt L) := by ring
        exact le_trans htri (by rwa [h2eq] at hadd)
      calc _ ≤ (2 * (X : ℝ) ^ (-(ε_c / 4)) / (Real.sqrt 2 * Real.log 2 * Real.sqrt L)) / Real.sqrt g_min :=
            div_le_div₀ (by have hXp : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega); have := log_two_pos_dk; positivity)
              hnum (Real.sqrt_pos.mpr hg_pos) hrt_gap
        _ = η := by dsimp only [η]; ring
    have hup : probOddIcc X EvLog ≤ probOddIcc X (EvWalk (fun r => a r + η)) + probOddIcc X Bad := by
      apply probOddIcc_le_add_dk; intro N hN hL
      by_cases hb : Bad N
      · exact Or.inr hb
      · left; intro r; linarith [(abs_le.mp (hdiff_inc N hN hb r)).1, hL r]
    have hlo : probOddIcc X (EvWalk (fun r => a r - η)) ≤ probOddIcc X EvLog + probOddIcc X Bad := by
      apply probOddIcc_le_add_dk; intro N hN hW
      by_cases hb : Bad N
      · exact Or.inr hb
      · left; intro r; linarith [(abs_le.mp (hdiff_inc N hN hb r)).2, hW r]
    have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
      have h1 : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have h2 := Real.sqrt_le_sqrt h1
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)] at h2; linarith
    have hprod_lip : ∀ sgn : ℝ, |sgn| ≤ 1 →
        |∏ r : Fin K, gaussianCDF (a r + sgn * η) - ∏ r : Fin K, gaussianCDF (a r)| ≤ (K : ℝ) * η := by
      intro sgn hsgn
      have h1 := prod_sub_prod_le_sum_dk Finset.univ
        (fun r : Fin K => gaussianCDF (a r + sgn * η)) (fun r : Fin K => gaussianCDF (a r))
        (fun r _ => le_of_lt (gaussianCDF_pos_and_lt_one _).1) (fun r _ => le_of_lt (gaussianCDF_pos_and_lt_one _).2)
        (fun r _ => le_of_lt (gaussianCDF_pos_and_lt_one _).1) (fun r _ => le_of_lt (gaussianCDF_pos_and_lt_one _).2)
      have h2 : ∑ r : Fin K, |gaussianCDF (a r + sgn * η) - gaussianCDF (a r)| ≤ ∑ _r : Fin K, η := by
        apply Finset.sum_le_sum; intro r _
        have hlip := gaussianCDF_lipschitz (a r + sgn * η) (a r)
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hη_pos] at hlip
        have h3 : |sgn| * η ≤ 1 * η := mul_le_mul_of_nonneg_right hsgn (le_of_lt hη_pos)
        rw [one_mul] at h3
        have h4 : 1 / Real.sqrt (2 * Real.pi) * (|sgn| * η) ≤ 1 * η :=
          mul_le_mul hinv1 h3 (by positivity) zero_le_one
        rw [one_mul] at h4
        exact le_trans hlip h4
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      exact le_trans h1 h2
    have hwp := hw hX2 (fun r => a r + η)
    have hwm := hw hX2 (fun r => a r - η)
    have hlp := hprod_lip 1 (by norm_num)
    have hlm := hprod_lip (-1) (by norm_num)
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hlp hlm
    have hCt_ge : (C_w + K_lin + C_shift) / Real.sqrt L ≤ C_t / Real.sqrt L :=
      div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg L)
    have hrew : C_w / Real.sqrt L + K_lin / Real.sqrt L + C_shift / Real.sqrt L =
        (C_w + K_lin + C_shift) / Real.sqrt L := by ring
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hwm).1, (abs_le.mp hlm).1, hlo, hBad, hη_le, hCt_ge, hrew],
      by linarith [(abs_le.mp hwp).2, (abs_le.mp hlp).2, hup, hBad, hη_le, hCt_ge, hrew]⟩
  · push Not at hlarge
    have hp0 := probOddIcc_nonneg X (fun N =>
      ∀ r : Fin K, (syrLogProcess X (t r) N - syrLogProcess X (prevTime t r) N) / Real.sqrt (timeGap t r) ≤ a r)
    have hp1 := probOddIcc_le_one X (fun N =>
      ∀ r : Fin K, (syrLogProcess X (t r) N - syrLogProcess X (prevTime t r) N) / Real.sqrt (timeGap t r) ≤ a r)
    have hq0 : 0 ≤ ∏ r : Fin K, gaussianCDF (a r) :=
      Finset.prod_nonneg (fun r _ => le_of_lt (gaussianCDF_pos_and_lt_one _).1)
    have hq1 : ∏ r : Fin K, gaussianCDF (a r) ≤ 1 :=
      prod_le_one_of_mem_dk Finset.univ (fun r => gaussianCDF (a r))
        (fun r _ => le_of_lt (gaussianCDF_pos_and_lt_one _).1)
        (fun r _ => le_of_lt (gaussianCDF_pos_and_lt_one _).2)
    have habs1 : |probOddIcc X (fun N =>
        ∀ r : Fin K, (syrLogProcess X (t r) N - syrLogProcess X (prevTime t r) N) / Real.sqrt (timeGap t r) ≤ a r) -
      ∏ r : Fin K, gaussianCDF (a r)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hone : (1 : ℝ) ≤ C_t / Real.sqrt (Real.log (X : ℝ)) := by
      rw [one_le_div (Real.sqrt_pos.mpr hlogX_pos)]
      exact le_trans (Real.sqrt_le_sqrt (le_of_lt hlarge)) (le_max_left _ _)
    exact le_trans habs1 hone

end Tier1FinDimCLT

/-! ### Section 2: Tuple-Level `2`-Adic CRT Coupling and Finite-Sum Etemadi Maximal Inequality -/

section TupleBaseCRTAndEtemadi

open scoped Classical

/-- Truncated i.i.d. `Geom(1/2)^m` probability of a tuple predicate `P : List ℕ → Prop`
restricted to tuples with total sum `S < L` (purely elementary finite sum). -/
def syrTupleLawTrunc (m : ℕ) (P : List ℕ → Prop) (L : ℕ) : ℝ :=
  if m = 0 then (if 0 < L ∧ P [] then 1 else 0)
  else
    ∑ S ∈ Finset.range L,
      ∑ _u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
          (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
        (1 / 2 : ℝ) ^ S

/-- Exact pure-order `sSup` i.i.d. `Geom(1/2)^m` probability law for any tuple predicate `P : List ℕ → Prop`. -/
def syrTupleLaw (m : ℕ) (P : List ℕ → Prop) : ℝ :=
  sSup (Set.range (syrTupleLawTrunc m P))

private theorem list_sum_ofFn_eq_sum_dk {m : ℕ} (f : Fin m → ℕ) :
    (List.ofFn f).sum = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private theorem syrTupleLawTrunc_nonneg (m : ℕ) (P : List ℕ → Prop) (L : ℕ) :
    0 ≤ syrTupleLawTrunc m P L := by
  unfold syrTupleLawTrunc; split_ifs
  · norm_num
  · norm_num
  · exact Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun _ _ => by positivity

private theorem syrTupleLawTrunc_le_syrSumLawTrunc (m : ℕ) (P : List ℕ → Prop) (L : ℕ) :
    syrTupleLawTrunc m P L ≤ ∑ S ∈ Finset.range L, syrSumProb m S := by
  unfold syrTupleLawTrunc
  by_cases hm0 : m = 0
  · subst hm0; simp only [↓reduceIte]; split_ifs with h
    · have h0 : 0 ∈ Finset.range L := Finset.mem_range.mpr h.1
      calc (1 : ℝ) = syrSumProb 0 0 := by simp [syrSumProb]
        _ ≤ ∑ S ∈ Finset.range L, syrSumProb 0 S :=
            Finset.single_le_sum (fun S _ => syrSumProb_nonneg 0 S) h0
    · exact Finset.sum_nonneg fun S _ => syrSumProb_nonneg 0 S
  · simp only [hm0, ↓reduceIte]
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    apply Finset.sum_le_sum; intro S _
    rw [syrSumProb_eq_trunc hm1 (le_refl S)]
    have hwt : ∀ u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
        (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
        (1 / 2 : ℝ) ^ S = geomTupleWeight u := by
      intro u hu; unfold geomTupleWeight; rw [(Finset.mem_filter.mp hu).2.1]
    rw [Finset.sum_congr rfl hwt]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
    · intro u _ _; unfold geomTupleWeight; positivity

private theorem syrTupleLawTrunc_le_one (m : ℕ) (P : List ℕ → Prop) (L : ℕ) :
    syrTupleLawTrunc m P L ≤ 1 :=
  le_trans (syrTupleLawTrunc_le_syrSumLawTrunc m P L) (sum_syrSumProb_le_one m L)

private theorem syrTupleLawTrunc_mono_L (m : ℕ) (P : List ℕ → Prop) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    syrTupleLawTrunc m P L₁ ≤ syrTupleLawTrunc m P L₂ := by
  unfold syrTupleLawTrunc
  by_cases hm0 : m = 0
  · subst hm0; simp only [↓reduceIte]; split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 ⟨lt_of_lt_of_le h1.1 h, h1.2⟩
    · norm_num
    · exact le_rfl
  · simp only [hm0, ↓reduceIte]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      (fun S _ _ => Finset.sum_nonneg fun _ _ => by positivity)

theorem syrTupleLaw_nonneg (m : ℕ) (P : List ℕ → Prop) : 0 ≤ syrTupleLaw m P := by
  unfold syrTupleLaw
  have hbdd : BddAbove (Set.range (syrTupleLawTrunc m P)) :=
    ⟨1, by rintro _ ⟨L, rfl⟩; exact syrTupleLawTrunc_le_one m P L⟩
  exact le_trans (syrTupleLawTrunc_nonneg m P 0) (le_csSup hbdd ⟨0, rfl⟩)

theorem syrTupleLaw_le_one (m : ℕ) (P : List ℕ → Prop) : syrTupleLaw m P ≤ 1 := by
  unfold syrTupleLaw
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩; exact syrTupleLawTrunc_le_one m P L

theorem syrTupleLaw_mono (m : ℕ) {P Q : List ℕ → Prop} (h : ∀ u, P u → Q u) :
    syrTupleLaw m P ≤ syrTupleLaw m Q := by
  unfold syrTupleLaw
  have hbddQ : BddAbove (Set.range (syrTupleLawTrunc m Q)) :=
    ⟨1, by rintro _ ⟨L, rfl⟩; exact syrTupleLawTrunc_le_one m Q L⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  refine le_trans ?_ (le_csSup hbddQ ⟨L, rfl⟩)
  unfold syrTupleLawTrunc
  by_cases hm0 : m = 0
  · subst hm0; simp only [↓reduceIte]; split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 ⟨h1.1, h [] h1.2⟩
    · norm_num
    · exact le_rfl
  · simp only [hm0, ↓reduceIte]
    apply Finset.sum_le_sum; intro S _
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro u hu; rcases Finset.mem_filter.mp hu with ⟨huU, hsum, hP⟩
      exact Finset.mem_filter.mpr ⟨huU, hsum, h _ hP⟩
    · intro _ _ _; positivity

private theorem syrTupleLawTrunc_le_syrTupleLaw (m : ℕ) (P : List ℕ → Prop) (L : ℕ) :
    syrTupleLawTrunc m P L ≤ syrTupleLaw m P :=
  le_csSup ⟨1, by rintro _ ⟨L', rfl⟩; exact syrTupleLawTrunc_le_one m P L'⟩ ⟨L, rfl⟩

private theorem syrTupleLaw_sub_trunc_le (m : ℕ) (P : List ℕ → Prop) (L : ℕ) :
    syrTupleLaw m P - syrTupleLawTrunc m P L ≤ 1 - ∑ S ∈ Finset.range L, syrSumProb m S := by
  have hle : syrTupleLaw m P ≤ syrTupleLawTrunc m P L + (1 - ∑ S ∈ Finset.range L, syrSumProb m S) := by
    unfold syrTupleLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨M, rfl⟩
    by_cases hML : M ≤ L
    · have h1 := syrTupleLawTrunc_mono_L m P hML
      have h2 := sum_syrSumProb_le_one m L
      linarith
    · push Not at hML
      by_cases hm0 : m = 0
      · subst hm0
        have h1 := syrTupleLawTrunc_le_one 0 P M
        have hL1 : 1 ≤ L ∨ L = 0 := by omega
        rcases hL1 with hL1 | rfl
        · have hsum1 : ∑ S ∈ Finset.range L, syrSumProb 0 S = 1 := by
            rw [Finset.sum_eq_single 0]
            · simp [syrSumProb]
            · intro S _ hne; simp [syrSumProb, hne]
            · intro hnot; exact absurd (Finset.mem_range.mpr hL1) hnot
          have heq : syrTupleLawTrunc 0 P M = syrTupleLawTrunc 0 P L := by
            unfold syrTupleLawTrunc; simp [show 0 < M by omega, show 0 < L by omega]
          linarith
        · simp [syrTupleLawTrunc]; exact h1
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hdiff : syrTupleLawTrunc m P M - syrTupleLawTrunc m P L ≤
            (∑ S ∈ Finset.range M, syrSumProb m S) - ∑ S ∈ Finset.range L, syrSumProb m S := by
          unfold syrTupleLawTrunc; simp only [hm0, ↓reduceIte]
          have hsub1 := Finset.sum_sdiff (Finset.range_mono (le_of_lt hML))
            (f := fun S => ∑ u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
              (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
              (1 / 2 : ℝ) ^ S)
          have hsub2 := Finset.sum_sdiff (Finset.range_mono (le_of_lt hML)) (f := syrSumProb m)
          have hterm : ∑ S ∈ Finset.range M \ Finset.range L,
              ∑ u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
                (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
                (1 / 2 : ℝ) ^ S ≤ ∑ S ∈ Finset.range M \ Finset.range L, syrSumProb m S := by
            apply Finset.sum_le_sum; intro S _
            rw [syrSumProb_eq_trunc hm1 (le_refl S)]
            have hwt : ∀ u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
                (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
                (1 / 2 : ℝ) ^ S = geomTupleWeight u := by
              intro u hu; unfold geomTupleWeight; rw [(Finset.mem_filter.mp hu).2.1]
            rw [Finset.sum_congr rfl hwt]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
            · intro u _ _; unfold geomTupleWeight; positivity
          linarith
        linarith [sum_syrSumProb_le_one m M]
  linarith

-- Local CRT interval-count and tail helpers (mirroring `TaoShiftedMixing` & `CollatzMultiBlockTV`).
private theorem card_Ioc_mod_ge_nat_dk {a b d r : ℕ} (hd : 0 < d) (hr : r < d) (hab : a ≤ b) :
    (b - a) / d ≤ ((Finset.Ioc a b).filter (fun n => n % d = r)).card := by
  let off : ℕ := (r + d - (a + 1) % d) % d
  have hoff_lt : off < d := Nat.mod_lt _ hd
  rw [← Finset.card_range ((b - a) / d)]
  refine Finset.card_le_card_of_injOn (fun j => a + j * d + 1 + off) ?_ ?_
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_range] at hj
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
    have hjd : (j + 1) * d ≤ b - a := le_trans (Nat.mul_le_mul_right d hj) (Nat.div_mul_le_self (b - a) d)
    have hstep_le : a + j * d + 1 + off ≤ a + (j + 1) * d := by nlinarith
    dsimp only; refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hmod_add : (a + j * d + 1 + off) % d = ((a + 1) % d + off) % d := by
      rw [show a + j * d + 1 + off = (a + 1) + off + j * d by ring,
        Nat.add_mul_mod_self_right, Nat.add_mod, Nat.mod_eq_of_lt hoff_lt]
    rw [hmod_add]
    have hlt_a1 : (a + 1) % d < d := Nat.mod_lt _ hd
    have hmod2 : ((a + 1) % d + off) % d = ((a + 1) % d + (r + d - (a + 1) % d)) % d := by
      dsimp only [off]
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    rw [hmod2, show (a + 1) % d + (r + d - (a + 1) % d) = r + d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · intro j₁ _ j₂ _ heq; dsimp only at heq
    exact Nat.eq_of_mul_eq_mul_right hd (by omega : j₁ * d = j₂ * d)

private theorem card_Ioc_mod_le_nat_dk {a b d r : ℕ} (hd : 0 < d) (hab : a < b) :
    ((Finset.Ioc a b).filter (fun n => n % d = r)).card ≤ (b - a - 1) / d + 1 := by
  rw [← Finset.card_range ((b - a - 1) / d + 1)]
  refine Finset.card_le_card_of_injOn (fun n => (n - (a + 1)) / d) ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hn
    rw [Finset.mem_coe, Finset.mem_range]; dsimp only
    have hle : (n - (a + 1)) / d ≤ (b - a - 1) / d := Nat.div_le_div_right (by omega)
    omega
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hn₁ hn₂; dsimp only at heq
    have h1 := Nat.div_add_mod (n₁ - (a + 1)) d; have h2 := Nat.div_add_mod (n₂ - (a + 1)) d
    have hlt1 := Nat.mod_lt (n₁ - (a + 1)) hd; have hlt2 := Nat.mod_lt (n₂ - (a + 1)) hd
    have hmod_eq : (n₁ - (a + 1)) % d = (n₂ - (a + 1)) % d := by
      have hm1 : ((n₁ - (a + 1)) % d + (a + 1) % d) % d = n₁ % d := by rw [← Nat.add_mod, Nat.sub_add_cancel (by omega)]
      have hm2 : ((n₂ - (a + 1)) % d + (a + 1) % d) % d = n₂ % d := by rw [← Nat.add_mod, Nat.sub_add_cancel (by omega)]
      have hsame : ((n₁ - (a + 1)) % d + (a + 1) % d) % d = ((n₂ - (a + 1)) % d + (a + 1) % d) % d := by
        rw [hm1, hm2, hn₁.2, hn₂.2]
      have ha_lt := Nat.mod_lt (a + 1) hd
      set u1 := (n₁ - (a + 1)) % d; set u2 := (n₂ - (a + 1)) % d; set v := (a + 1) % d
      by_cases hc1 : u1 + v < d <;> by_cases hc2 : u2 + v < d
      · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hsame; omega
      · have h2m : (u2 + v) % d = u2 + v - d := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt hc1, h2m] at hsame; omega
      · have h1m : (u1 + v) % d = u1 + v - d := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1m, Nat.mod_eq_of_lt hc2] at hsame; omega
      · have h1m : (u1 + v) % d = u1 + v - d := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2m : (u2 + v) % d = u2 + v - d := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1m, h2m] at hsame; omega
    have hdiff : n₁ - (a + 1) = n₂ - (a + 1) := by rw [← h1, ← h2, heq, hmod_eq]
    omega

private theorem card_Ioc_dyadic_mod_two_mul_approx_dk {X q r : ℕ} (hq : 1 ≤ q) (hr : r < 2 * q) :
    |(((Finset.Ioc (X / 2) X).filter (fun N => N % (2 * q) = r)).card : ℝ) -
        (X : ℝ) / (4 * (q : ℝ))| ≤ 1 := by
  have hd : 0 < 2 * q := by omega
  by_cases hX0 : X = 0
  · subst hX0; simp
  · have hlt : X / 2 < X := by omega
    have hlo_nat := card_Ioc_mod_ge_nat_dk (a := X / 2) (b := X) hd hr (Nat.div_le_self X 2)
    have hhi_nat := card_Ioc_mod_le_nat_dk (a := X / 2) (b := X) (r := r) hd hlt
    set c := ((Finset.Ioc (X / 2) X).filter (fun N => N % (2 * q) = r)).card
    have hupper_nat : 4 * q * c ≤ X + 4 * q := by
      have h1 : 2 * q * ((X - X / 2 - 1) / (2 * q)) ≤ X - X / 2 - 1 := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
      have h2 := Nat.mul_le_mul_left (2 * q) hhi_nat
      have h4 : 2 * (X - X / 2 - 1) ≤ X := by omega
      nlinarith
    have hlower_nat : X ≤ 4 * q * c + 4 * q := by
      have h1 := Nat.div_add_mod (X - X / 2) (2 * q); have h2 := Nat.mod_lt (X - X / 2) hd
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
    have h4q : (0 : ℝ) < 4 * (q : ℝ) := by positivity
    exact abs_le.mpr ⟨by have := (div_le_iff₀ h4q).mpr (by linarith : (X : ℝ) ≤ ((c : ℝ) + 1) * (4 * (q : ℝ))); linarith,
      by have := (le_div_iff₀ h4q).mpr (by linarith : ((c : ℝ) - 1) * (4 * (q : ℝ)) ≤ (X : ℝ)); linarith⟩

private theorem three_pow_le_rpow_tenth_dk {X m₀ : ℕ} (hlogX : 400 ≤ Real.log (X : ℝ))
    (hm₀ : m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊) :
    ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    rcases Nat.eq_zero_or_pos X with rfl | hpos
    · simp at hlogX; linarith
    · exact Nat.cast_pos.mpr hpos
  have hrt : (20 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) := by
    have h := Real.sqrt_le_sqrt hlogX
    rwa [show (400 : ℝ) = (20 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hm₀R : (m₀ : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) :=
    le_trans (Nat.cast_le.mpr hm₀) (Nat.floor_le (Real.sqrt_nonneg _))
  have hsq : Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
    Real.mul_self_sqrt (by linarith)
  have hexp_le : (m₀ : ℝ) * Real.log 3 ≤ (1 / 10 : ℝ) * Real.log (X : ℝ) := by
    have h1 : (m₀ : ℝ) * Real.log 3 ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
      nlinarith [log_three_lt_two_dk, Nat.cast_nonneg (α := ℝ) m₀, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
    nlinarith
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.exp_log (by norm_num : (0 : ℝ) < 3),
    ← Real.exp_nat_mul, Real.rpow_def_of_pos hX_pos]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem two_pow_Smax_le_rpow_dk {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 ≤ α) :
    ((2 ^ ⌊α * Real.log (X : ℝ) / Real.log 2⌋₊ : ℕ) : ℝ) ≤ (X : ℝ) ^ α := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  set S := ⌊α * Real.log (X : ℝ) / Real.log 2⌋₊
  have hexp : (S : ℝ) * Real.log 2 ≤ α * Real.log (X : ℝ) :=
    (le_div_iff₀ log_two_pos_dk).mp (Nat.floor_le (by have := log_two_pos_dk; positivity))
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.exp_log (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_nat_mul, Real.rpow_def_of_pos hX_pos]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem tail_four_thirds_le_rpow_neg_hundredth_dk {X m : ℕ} (hX : 1 ≤ X)
    (hm : m ≤ ⌊(1 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊) :
    (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ (⌊(3 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ + 1) ≤
      (X : ℝ) ^ (-(1 / 100 : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  set S_max := ⌊(3 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊
  have hm_le : (m : ℝ) * Real.log 2 ≤ (1 / 5 : ℝ) * Real.log (X : ℝ) :=
    (le_div_iff₀ log_two_pos_dk).mp (le_trans (Nat.cast_le.mpr hm) (Nat.floor_le (by have := log_two_pos_dk; positivity)))
  have hS_ge : (3 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2 < ((S_max + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one ((3 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2); push_cast; exact this
  have hlog34_neg : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hrat : (1 / 5 : ℝ) * Real.log 2 + (3 / 5 : ℝ) * Real.log (3 / 4 : ℝ) ≤ -(1 / 25 : ℝ) * Real.log 2 := by
    have hlog := Real.log_lt_log (by positivity) (show ((27 / 32 : ℝ) ^ (5 : ℕ)) < 1 / 2 by norm_num)
    rw [Real.log_pow, one_div, Real.log_inv] at hlog
    have h27 : Real.log (27 / 32 : ℝ) = Real.log 2 + 3 * Real.log (3 / 4 : ℝ) := by
      rw [show (27 / 32 : ℝ) = 2 * (3 / 4 : ℝ) ^ (3 : ℕ) by norm_num,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    push_cast at hlog; rw [h27] at hlog; linarith
  have hexp_lhs : (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ (S_max + 1) =
      Real.exp ((m : ℝ) * Real.log 2 + ((S_max + 1 : ℕ) : ℝ) * Real.log (3 / 4 : ℝ)) := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  rw [hexp_lhs, Real.rpow_def_of_pos hX_pos]; apply Real.exp_le_exp.mpr
  have h34_mul := mul_le_mul_of_nonpos_right (le_of_lt hS_ge) (le_of_lt hlog34_neg)
  have hcomb : (1 / 5 : ℝ) * Real.log (X : ℝ) + ((3 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2) * Real.log (3 / 4 : ℝ) ≤
      -(1 / 25 : ℝ) * Real.log (X : ℝ) := by
    have hl2_ne : Real.log 2 ≠ 0 := ne_of_gt log_two_pos_dk
    have hrew : (1 / 5 : ℝ) * Real.log (X : ℝ) + ((3 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2) * Real.log (3 / 4 : ℝ) =
        (Real.log (X : ℝ) / Real.log 2) * ((1 / 5 : ℝ) * Real.log 2 + (3 / 5 : ℝ) * Real.log (3 / 4 : ℝ)) := by
      field_simp [hl2_ne]
    rw [hrew]
    calc _ ≤ (Real.log (X : ℝ) / Real.log 2) * (-(1 / 25 : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hrat (div_nonneg hlogX_nn (le_of_lt log_two_pos_dk))
      _ = -(1 / 25 : ℝ) * Real.log (X : ℝ) := by field_simp [hl2_ne]
  linarith

private theorem list_getElem_le_sum_dk {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l[i] ≤ l.sum := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
      cases i with
      | zero => simp
      | succ i => simp only [List.getElem_cons_succ, List.sum_cons]; have := ih (by simp at hi; omega); omega

/-- **Theorem 3.1 (`tv_tuple_base_dyadicOddMod3`) — Full Tuple-Level Power-Saving `2`-Adic CRT Coupling**:
For EVERY `Y m m' : ℕ` with `400 ≤ Real.log Y`, `m ≤ ⌊(1 / 5) * log Y / log 2⌋₊`,
`m' ≤ ⌊√(log Y)⌋₊`, EVERY `Z' : ZMod (3 ^ m')`, and EVERY tuple predicate `P : List ℕ → Prop`:
`|probDyadicOddMod3 Y m' Z' (fun N => P (syracuseVals m N)) - syrTupleLaw m P| ≤ 34 * Y^(-1/100)`. -/
theorem tv_tuple_base_dyadicOddMod3 {Y m m' : ℕ}
    (hlogY : 400 ≤ Real.log (Y : ℝ))
    (hm : m ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊)
    (hm' : m' ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊)
    (Z' : ZMod (3 ^ m')) (P : List ℕ → Prop) :
    |probDyadicOddMod3 Y m' Z' (fun N => P (syracuseVals m N)) - syrTupleLaw m P| ≤
      34 * (Y : ℝ) ^ (-(1 / 100 : ℝ)) := by
  have hY1 : 1 ≤ Y := by
    rcases Nat.eq_zero_or_pos Y with rfl | hp
    · simp at hlogY; linarith
    · exact hp
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
  have h3m'_le : ((3 ^ m' : ℕ) : ℝ) ≤ (Y : ℝ) ^ (1 / 10 : ℝ) := three_pow_le_rpow_tenth_dk hlogY hm'
  have hY_8m : 8 * 3 ^ m' ≤ Y := by
    have h1 : (8 : ℝ) * ((3 ^ m' : ℕ) : ℝ) ≤ (Y : ℝ) := by
      have hY_910 : (8 : ℝ) ≤ (Y : ℝ) ^ (9 / 10 : ℝ) := by
        have h1' : (8 : ℝ) ≤ Real.exp 360 := by linarith [Real.add_one_le_exp (360 : ℝ)]
        have h2' : Real.exp 360 ≤ (Y : ℝ) ^ (9 / 10 : ℝ) := by
          rw [Real.rpow_def_of_pos hY_pos]; exact Real.exp_le_exp.mpr (by linarith)
        linarith
      calc (8 : ℝ) * ((3 ^ m' : ℕ) : ℝ) ≤ (Y : ℝ) ^ (9 / 10 : ℝ) * (Y : ℝ) ^ (1 / 10 : ℝ) :=
            mul_le_mul hY_910 h3m'_le (by positivity) (by positivity)
        _ = (Y : ℝ) := by rw [← Real.rpow_add hY_pos]; norm_num
    exact_mod_cast (show ((8 * 3 ^ m' : ℕ) : ℝ) ≤ (Y : ℝ) by rw [Nat.cast_mul, Nat.cast_ofNat]; exact h1)
  have hcard_pos : 0 < (dyadicOddMod3 Y m' Z').card := card_dyadicOddMod3_pos hY_8m Z'
  by_cases hm0 : m = 0
  · subst hm0
    have hlaw0 : syrTupleLaw 0 P = if P [] then 1 else 0 := by
      apply le_antisymm
      · unfold syrTupleLaw; refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨L, rfl⟩; unfold syrTupleLawTrunc; simp only [↓reduceIte]
        by_cases hP : P [] <;> simp [hP]
        · split_ifs <;> norm_num
      · by_cases hP : P []
        · simp only [hP, ↓reduceIte]
          have h1 := syrTupleLawTrunc_le_syrTupleLaw 0 P 1
          unfold syrTupleLawTrunc at h1; simpa [hP] using h1
        · simp only [hP, ↓reduceIte]; exact syrTupleLaw_nonneg 0 P
    have hprob0 : probDyadicOddMod3 Y m' Z' (fun N => P (syracuseVals 0 N)) = if P [] then 1 else 0 := by
      by_cases hP : P []
      · simp only [hP, ↓reduceIte]
        rw [probDyadicOddMod3_congr Y m' Z' (F := fun _ => True) (fun _ _ => by simp [syracuseVals, hP])]
        exact probDyadicOddMod3_true hcard_pos
      · simp only [hP, ↓reduceIte]; unfold probDyadicOddMod3
        rw [div_eq_zero_iff]; left
        rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro N hN; exact hP (by simpa [syracuseVals] using (Finset.mem_filter.mp hN).2)
    rw [hlaw0, hprob0, sub_self, abs_zero]; positivity
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    set S_max := ⌊(3 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊
    set ε_crt : ℝ := 16 * ((3 ^ m' : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (Y : ℝ)
    have hε_crt_le : ε_crt ≤ 16 * (Y : ℝ) ^ (-(1 / 100 : ℝ)) := by
      dsimp only [ε_crt]
      have h2S : ((2 ^ S_max : ℕ) : ℝ) ≤ (Y : ℝ) ^ (3 / 5 : ℝ) := two_pow_Smax_le_rpow_dk hY1 (by norm_num)
      have hmul : ((3 ^ m' : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) ≤ (Y : ℝ) ^ (7 / 10 : ℝ) := by
        calc _ ≤ (Y : ℝ) ^ (1 / 10 : ℝ) * (Y : ℝ) ^ (3 / 5 : ℝ) := mul_le_mul h3m'_le h2S (by positivity) (by positivity)
          _ = (Y : ℝ) ^ (7 / 10 : ℝ) := by rw [← Real.rpow_add hY_pos]; norm_num
      have hdiv : ((3 ^ m' : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (Y : ℝ) ≤ (Y : ℝ) ^ (-(3 / 10 : ℝ)) := by
        rw [div_le_iff₀ hY_pos]
        calc _ ≤ (Y : ℝ) ^ (7 / 10 : ℝ) := hmul
          _ = (Y : ℝ) ^ (-(3 / 10 : ℝ)) * (Y : ℝ) := by
              conv_rhs => arg 2; rw [← Real.rpow_one (Y : ℝ)]
              rw [← Real.rpow_add hY_pos]; norm_num
      have hpow_le : (Y : ℝ) ^ (-(3 / 10 : ℝ)) ≤ (Y : ℝ) ^ (-(1 / 100 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY1) (by norm_num)
      have hrew : 16 * ((3 ^ m' : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (Y : ℝ) =
          16 * (((3 ^ m' : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (Y : ℝ)) := by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_left (le_trans hdiv hpow_le) (by norm_num)
    set D : ℝ := ((dyadicOddMod3 Y m' Z').card : ℝ)
    set M : ℝ := (Y : ℝ) / (4 * ((3 ^ m' : ℕ) : ℝ))
    have hD_approx := card_dyadicOddMod3_approx Y m' Z'
    have hM_ge2 : 2 ≤ M := by
      dsimp only [M]; rw [le_div_iff₀ (by positivity)]
      have h8 : ((8 * 3 ^ m' : ℕ) : ℝ) ≤ (Y : ℝ) := Nat.cast_le.mpr hY_8m
      rw [Nat.cast_mul, Nat.cast_ofNat] at h8; linarith
    have hD_ge_halfM : M / 2 ≤ D := by have := (abs_le.mp hD_approx).1; linarith
    have hD_pos : 0 < D := by linarith
    have hfiber_approx : ∀ S ≤ S_max,
        |probDyadicOddMod3 Y m' Z' (fun N => (syracuseVals m N).sum = S ∧ P (syracuseVals m N)) -
          ∑ u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
              (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
            (1 / 2 : ℝ) ^ S| ≤ syrSumProb m S * ε_crt := by
      intro S hSle
      set U_P : Finset (Fin m → Fin S) :=
        Finset.univ.filter (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1)))
      let asOf : (Fin m → Fin S) → List ℕ := fun u => List.ofFn (fun i : Fin m => (u i).val + 1)
      set p_S : ℝ := ∑ u ∈ U_P, (1 / 2 : ℝ) ^ S
      have hpS_le : p_S ≤ syrSumProb m S := by
        rw [syrSumProb_eq_trunc hm1 (le_refl S)]
        have hwt : ∀ u ∈ U_P, (1 / 2 : ℝ) ^ S = geomTupleWeight u := by
          intro u hu; unfold geomTupleWeight; rw [(Finset.mem_filter.mp hu).2.1]
        dsimp only [p_S]; rw [Finset.sum_congr rfl hwt]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
        · intro u _ _; unfold geomTupleWeight; positivity
      have hpS_nn : 0 ≤ p_S := Finset.sum_nonneg fun _ _ => by positivity
      have hcard_UP : (U_P.card : ℝ) = ((2 ^ S : ℕ) : ℝ) * p_S := by
        dsimp only [p_S]; rw [Finset.sum_const, nsmul_eq_mul, one_div, inv_pow]
        have h2S : ((2 ^ S : ℕ) : ℝ) = (2 : ℝ) ^ S := by push_cast; rfl
        rw [h2S]; field_simp [show (2 : ℝ) ^ S ≠ 0 by positivity]
      -- Count `dyadicOddMod3` fiber by partitioning over `u ∈ U_P`!
      have hcount_approx : |(((dyadicOddMod3 Y m' Z').filter
            (fun N => (syracuseVals m N).sum = S ∧ P (syracuseVals m N))).card : ℝ) - M * p_S| ≤
          ((2 ^ S : ℕ) : ℝ) * p_S := by
        by_cases hSlt : S < m
        · have hUP_empty : U_P = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
            have hsum := (Finset.mem_filter.mp hu).2.1
            have hge : m ≤ ∑ i : Fin m, ((u i).val + 1) := by
              calc m = ∑ _i : Fin m, 1 := by simp
                _ ≤ ∑ i : Fin m, ((u i).val + 1) := Finset.sum_le_sum fun _ _ => by omega
            omega
          have hflt_empty : (dyadicOddMod3 Y m' Z').filter (fun N => (syracuseVals m N).sum = S ∧ P (syracuseVals m N)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro N hN ⟨hsum, _⟩
            have hodd : Odd N := (Finset.mem_filter.mp hN).2.1
            have hpos := syracuseVals_pos_of_odd (k := m) hodd
            have hlen : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) → l.length ≤ l.sum := by
              intro l; induction l with
              | nil => intro _; simp
              | cons a r ih => intro hp; simp only [List.length_cons, List.sum_cons]; have := hp a (by simp); have := ih (fun b hb => hp b (by simp [hb])); omega
            have hge := hlen _ hpos; rw [syracuseVals_length] at hge; omega
          rw [hflt_empty]; dsimp only [p_S]; rw [hUP_empty]; simp
        · have hdisj : Set.PairwiseDisjoint (U_P : Set (Fin m → Fin S))
              (fun u => (dyadicOddMod3 Y m' Z').filter (fun N => syracuseVals m N = asOf u)) := by
            intro u₁ _ u₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]; intro N h1 h2
            have hlist : asOf u₁ = asOf u₂ := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
            apply hne; funext i
            have hget := congrArg (fun l => l[i.val]?) hlist
            simp only [asOf, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq, Fin.eta] at hget
            exact Fin.ext (by omega)
          have hbiU : U_P.biUnion (fun u => (dyadicOddMod3 Y m' Z').filter (fun N => syracuseVals m N = asOf u)) =
              (dyadicOddMod3 Y m' Z').filter (fun N => (syracuseVals m N).sum = S ∧ P (syracuseVals m N)) := by
            ext N; simp only [Finset.mem_biUnion, Finset.mem_filter]; constructor
            · rintro ⟨u, hu, hN, hvals⟩
              refine ⟨hN, ?_, ?_⟩
              · rw [hvals]; dsimp only [asOf]; rw [list_sum_ofFn_eq_sum_dk]; exact (Finset.mem_filter.mp hu).2.1
              · rw [hvals]; exact (Finset.mem_filter.mp hu).2.2
            · rintro ⟨hN, hsum, hP⟩
              have hodd : Odd N := (Finset.mem_filter.mp hN).2.1
              set as := syracuseVals m N
              have hlen : as.length = m := syracuseVals_length m N
              have hpos := syracuseVals_pos_of_odd (k := m) hodd
              let u : Fin m → Fin S := fun i =>
                ⟨as[i.val]'(by rw [hlen]; exact i.isLt) - 1, by
                  have h1 := hpos _ (List.getElem_mem (by rw [hlen]; exact i.isLt))
                  have h2 := list_getElem_le_sum_dk (by rw [hlen]; exact i.isLt)
                  omega⟩
              have has_eq : asOf u = as := by
                refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi1 hi2 => ?_
                rw [List.getElem_ofFn]; dsimp only [u]; have h1 := hpos _ (List.getElem_mem hi2); omega
              have hu_mem : u ∈ U_P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by rw [← list_sum_ofFn_eq_sum_dk]; change (asOf u).sum = S; rw [has_eq, hsum],
                by change P (asOf u); rw [has_eq]; exact hP⟩
              exact ⟨u, hu_mem, hN, has_eq.symm⟩
          have hcard_sum : (((dyadicOddMod3 Y m' Z').filter
                (fun N => (syracuseVals m N).sum = S ∧ P (syracuseVals m N))).card : ℝ) =
              ∑ u ∈ U_P, (((dyadicOddMod3 Y m' Z').filter (fun N => syracuseVals m N = asOf u)).card : ℝ) := by
            rw [← hbiU, Finset.card_biUnion hdisj, Nat.cast_sum]
          have hu_approx : ∀ u ∈ U_P,
              |(((dyadicOddMod3 Y m' Z').filter (fun N => syracuseVals m N = asOf u)).card : ℝ) -
                  M / ((2 ^ S : ℕ) : ℝ)| ≤ 1 := by
            intro u hu
            have hsum_as : (asOf u).sum = S := by dsimp only [asOf]; rw [list_sum_ofFn_eq_sum_dk]; exact (Finset.mem_filter.mp hu).2.1
            have hlen_as : (asOf u).length = m := List.length_ofFn
            have hpos_as : ∀ a ∈ asOf u, 1 ≤ a := by intro a ha; rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; omega
            obtain ⟨r₂, hr₂_lt, _, hr₂_iff⟩ := exists_unique_mod_of_syracuseVals (asOf u) hpos_as
            rw [hsum_as] at hr₂_lt hr₂_iff; rw [hlen_as] at hr₂_iff
            obtain ⟨r, hr_lt, hr_iff⟩ := exists_unique_mod_two_pow_mul_three_pow (1 + S) m' hr₂_lt Z'
            have hq_eq : 2 ^ (1 + S) * 3 ^ m' = 2 * (2 ^ S * 3 ^ m') := by rw [pow_add, pow_one]; ring
            rw [hq_eq] at hr_lt hr_iff
            have hflt : (dyadicOddMod3 Y m' Z').filter (fun N => syracuseVals m N = asOf u) =
                (Finset.Ioc (Y / 2) Y).filter (fun N => N % (2 * (2 ^ S * 3 ^ m')) = r) := by
              ext N; simp only [dyadicOddMod3, Finset.mem_filter]; constructor
              · rintro ⟨⟨hI, hodd, hZ⟩, hvals⟩; exact ⟨hI, (hr_iff N).mp ⟨(hr₂_iff N).mp ⟨hodd, hvals⟩, hZ⟩⟩
              · rintro ⟨hI, hmod⟩; rcases (hr_iff N).mpr hmod with ⟨h2, hZ⟩
                rcases (hr₂_iff N).mpr h2 with ⟨hodd, hvals⟩; exact ⟨⟨hI, hodd, hZ⟩, hvals⟩
            rw [hflt]
            have h1 := card_Ioc_dyadic_mod_two_mul_approx_dk (X := Y) (q := 2 ^ S * 3 ^ m') (r := r)
              (Nat.mul_pos (Nat.two_pow_pos S) (by positivity)) hr_lt
            have hden : (Y : ℝ) / (4 * ((2 ^ S * 3 ^ m' : ℕ) : ℝ)) = M / ((2 ^ S : ℕ) : ℝ) := by
              dsimp only [M]; push_cast; ring
            rwa [hden] at h1
          have hMp : M * p_S = ∑ _u ∈ U_P, M / ((2 ^ S : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_UP]
            field_simp [show ((2 ^ S : ℕ) : ℝ) ≠ 0 by positivity]
          rw [hcard_sum, hMp, ← Finset.sum_sub_distrib]
          calc |∑ u ∈ U_P, ((((dyadicOddMod3 Y m' Z').filter (fun N => syracuseVals m N = asOf u)).card : ℝ) - M / ((2 ^ S : ℕ) : ℝ))|
              ≤ ∑ u ∈ U_P, |(((dyadicOddMod3 Y m' Z').filter (fun N => syracuseVals m N = asOf u)).card : ℝ) - M / ((2 ^ S : ℕ) : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _u ∈ U_P, (1 : ℝ) := Finset.sum_le_sum hu_approx
            _ = (U_P.card : ℝ) := by simp
            _ = ((2 ^ S : ℕ) : ℝ) * p_S := hcard_UP
      -- Convert count approximation to probability approximation: `|C / D - p_S| ≤ 16 * p_S * 3^{m'} * 2^S / Y ≤ syrSumProb m S * ε_crt`!
      set C : ℝ := (((dyadicOddMod3 Y m' Z').filter
        (fun N => (syracuseVals m N).sum = S ∧ P (syracuseVals m N))).card : ℝ)
      have hprob_eq : probDyadicOddMod3 Y m' Z' (fun N => (syracuseVals m N).sum = S ∧ P (syracuseVals m N)) = C / D := by
        unfold probDyadicOddMod3; dsimp only [C, D]; congr 1
        apply congrArg (Nat.cast (R := ℝ)); apply congrArg Finset.card; ext N; simp
      rw [hprob_eq]
      have hnum : |C - p_S * D| ≤ (((2 ^ S : ℕ) : ℝ) + 1) * p_S := by
        have hsplit : C - p_S * D = (C - M * p_S) + p_S * (M - D) := by ring
        rw [hsplit]
        calc |(C - M * p_S) + p_S * (M - D)|
            ≤ |C - M * p_S| + |p_S * (M - D)| := abs_add_le _ _
          _ = |C - M * p_S| + p_S * |D - M| := by rw [abs_mul, abs_of_nonneg hpS_nn, abs_sub_comm M D]
          _ ≤ ((2 ^ S : ℕ) : ℝ) * p_S + p_S * 1 := add_le_add hcount_approx (mul_le_mul_of_nonneg_left hD_approx hpS_nn)
          _ = (((2 ^ S : ℕ) : ℝ) + 1) * p_S := by ring
      have hdiv : |C / D - p_S| ≤ 16 * p_S * ((3 ^ m' : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) / (Y : ℝ) := by
        rw [show C / D - p_S = (C - p_S * D) / D by field_simp [ne_of_gt hD_pos], abs_div, abs_of_pos hD_pos]
        have h2ge1 : (1 : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        have hnum2 : (((2 ^ S : ℕ) : ℝ) + 1) * p_S ≤ 2 * ((2 ^ S : ℕ) : ℝ) * p_S := by nlinarith
        calc |C - p_S * D| / D ≤ (2 * ((2 ^ S : ℕ) : ℝ) * p_S) / (M / 2) :=
              div_le_div₀ (by positivity) (le_trans hnum hnum2) (by positivity) hD_ge_halfM
          _ = 16 * p_S * ((3 ^ m' : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) / (Y : ℝ) := by
              dsimp only [M]; field_simp [ne_of_gt hY_pos, show ((3 ^ m' : ℕ) : ℝ) ≠ 0 by positivity]; ring
      have h2le : ((2 ^ S : ℕ) : ℝ) ≤ ((2 ^ S_max : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by decide) hSle
      calc |C / D - p_S| ≤ 16 * p_S * ((3 ^ m' : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) / (Y : ℝ) := hdiv
        _ ≤ 16 * syrSumProb m S * ((3 ^ m' : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (Y : ℝ) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hY_pos)
            have h1 := mul_le_mul_of_nonneg_left hpS_le (by norm_num : (0 : ℝ) ≤ 16)
            have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (3 ^ m'))
            have hsp_nn := syrSumProb_nonneg m S
            exact mul_le_mul h2 h2le (by positivity) (by positivity)
        _ = syrSumProb m S * ε_crt := by dsimp only [ε_crt]; ring
    have htrunc_diff : |probDyadicOddMod3 Y m' Z' (fun N => (syracuseVals m N).sum ≤ S_max ∧ P (syracuseVals m N)) -
        syrTupleLawTrunc m P (S_max + 1)| ≤ ε_crt := by
      have hprob_sum : probDyadicOddMod3 Y m' Z' (fun N => (syracuseVals m N).sum ≤ S_max ∧ P (syracuseVals m N)) =
          ∑ S ∈ Finset.range (S_max + 1),
            probDyadicOddMod3 Y m' Z' (fun N => (syracuseVals m N).sum = S ∧ P (syracuseVals m N)) := by
        unfold probDyadicOddMod3; rw [← Finset.sum_div]; congr 1
        have hdisj : Set.PairwiseDisjoint (Finset.range (S_max + 1) : Set ℕ)
            (fun S => (dyadicOddMod3 Y m' Z').filter (fun N => (syracuseVals m N).sum = S ∧ P (syracuseVals m N))) := by
          intro S₁ _ S₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro N h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
        have hbiU : (Finset.range (S_max + 1)).biUnion
              (fun S => (dyadicOddMod3 Y m' Z').filter (fun N => (syracuseVals m N).sum = S ∧ P (syracuseVals m N))) =
            (dyadicOddMod3 Y m' Z').filter (fun N => (syracuseVals m N).sum ≤ S_max ∧ P (syracuseVals m N)) := by
          ext N; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]; constructor
          · rintro ⟨S, hS, hN, hsum, hP⟩; exact ⟨hN, by omega, hP⟩
          · rintro ⟨hN, hle, hP⟩; exact ⟨(syracuseVals m N).sum, by omega, hN, rfl, hP⟩
        have hcard_eq : ((dyadicOddMod3 Y m' Z').filter (fun N => (syracuseVals m N).sum ≤ S_max ∧ P (syracuseVals m N))).card =
            ∑ S ∈ Finset.range (S_max + 1),
              ((dyadicOddMod3 Y m' Z').filter (fun N => (syracuseVals m N).sum = S ∧ P (syracuseVals m N))).card := by
          rw [← hbiU, Finset.card_biUnion hdisj]
        rw [← Nat.cast_sum]
        convert congrArg (Nat.cast (R := ℝ)) hcard_eq using 1
        · apply congrArg (Nat.cast (R := ℝ)); apply congrArg Finset.card; ext N; simp
        · apply congrArg (Nat.cast (R := ℝ)); apply Finset.sum_congr rfl; intro S _
          apply congrArg Finset.card; ext N; simp
      rw [hprob_sum]; unfold syrTupleLawTrunc; simp only [hm0, ↓reduceIte]
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ S ∈ Finset.range (S_max + 1),
            |probDyadicOddMod3 Y m' Z' (fun N => (syracuseVals m N).sum = S ∧ P (syracuseVals m N)) -
              ∑ _u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
                (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
                (1 / 2 : ℝ) ^ S| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ S ∈ Finset.range (S_max + 1), syrSumProb m S * ε_crt :=
            Finset.sum_le_sum fun S hS => hfiber_approx S (by have := Finset.mem_range.mp hS; omega)
        _ = (∑ S ∈ Finset.range (S_max + 1), syrSumProb m S) * ε_crt := by rw [← Finset.sum_mul]
        _ ≤ 1 * ε_crt := mul_le_mul_of_nonneg_right (sum_syrSumProb_le_one m (S_max + 1)) (by dsimp only [ε_crt]; positivity)
        _ = ε_crt := one_mul _
    have hlaw_tail : 1 - ∑ S ∈ Finset.range (S_max + 1), syrSumProb m S ≤ (Y : ℝ) ^ (-(1 / 100 : ℝ)) :=
      le_trans (one_sub_sum_syrSumProb_le_four_thirds hm1 S_max) (tail_four_thirds_le_rpow_neg_hundredth_dk hY1 hm)
    have hemp_tail : probDyadicOddMod3 Y m' Z' (fun N => S_max + 1 ≤ (syracuseVals m N).sum) ≤
        17 * (Y : ℝ) ^ (-(1 / 100 : ℝ)) := by
      have hadd_p : probDyadicOddMod3 Y m' Z' (fun N => (syracuseVals m N).sum ≤ S_max) +
          probDyadicOddMod3 Y m' Z' (fun N => S_max + 1 ≤ (syracuseVals m N).sum) = 1 := by
        unfold probDyadicOddMod3; rw [← add_div, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (ne_of_gt hcard_pos)), ← Nat.cast_add]
        have hsum_card : ((dyadicOddMod3 Y m' Z').filter (fun N => (syracuseVals m N).sum ≤ S_max)).card +
            ((dyadicOddMod3 Y m' Z').filter (fun N => S_max + 1 ≤ (syracuseVals m N).sum)).card =
            (dyadicOddMod3 Y m' Z').card := by
          have hnot : (dyadicOddMod3 Y m' Z').filter (fun N => S_max + 1 ≤ (syracuseVals m N).sum) =
              (dyadicOddMod3 Y m' Z').filter (fun N => ¬ (syracuseVals m N).sum ≤ S_max) := by
            ext N; simp only [Finset.mem_filter, not_le]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
          rw [hnot]
          exact Finset.card_filter_add_card_filter_not (s := dyadicOddMod3 Y m' Z') (fun N => (syracuseVals m N).sum ≤ S_max)
        convert congrArg (Nat.cast (R := ℝ)) hsum_card using 1
        apply congrArg (Nat.cast (R := ℝ)); congr 1
        · apply congrArg Finset.card; ext N; simp
        · apply congrArg Finset.card; ext N; simp
      have htrue_trunc : |probDyadicOddMod3 Y m' Z' (fun N => (syracuseVals m N).sum ≤ S_max) -
          ∑ S ∈ Finset.range (S_max + 1), syrSumProb m S| ≤ ε_crt := by
        have hprob_s : probDyadicOddMod3 Y m' Z' (fun N => (syracuseVals m N).sum ≤ S_max) =
            ∑ S ∈ Finset.range (S_max + 1), probDyadicOddMod3 Y m' Z' (fun N => (syracuseVals m N).sum = S) := by
          unfold probDyadicOddMod3; rw [← Finset.sum_div]; congr 1
          have hdisj : Set.PairwiseDisjoint (Finset.range (S_max + 1) : Set ℕ)
              (fun S => (dyadicOddMod3 Y m' Z').filter (fun N => (syracuseVals m N).sum = S)) := by
            intro S₁ _ S₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro N h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have hbiU : (Finset.range (S_max + 1)).biUnion
                (fun S => (dyadicOddMod3 Y m' Z').filter (fun N => (syracuseVals m N).sum = S)) =
              (dyadicOddMod3 Y m' Z').filter (fun N => (syracuseVals m N).sum ≤ S_max) := by
            ext N; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]; constructor
            · rintro ⟨S, hS, hN, hsum⟩; exact ⟨hN, by omega⟩
            · rintro ⟨hN, hle⟩; exact ⟨(syracuseVals m N).sum, by omega, hN, rfl⟩
          have hcard_s : ((dyadicOddMod3 Y m' Z').filter (fun N => (syracuseVals m N).sum ≤ S_max)).card =
              ∑ S ∈ Finset.range (S_max + 1),
                ((dyadicOddMod3 Y m' Z').filter (fun N => (syracuseVals m N).sum = S)).card := by
            rw [← hbiU, Finset.card_biUnion hdisj]
          rw [← Nat.cast_sum]
          convert congrArg (Nat.cast (R := ℝ)) hcard_s using 1
          · apply congrArg (Nat.cast (R := ℝ)); apply congrArg Finset.card; ext N; simp
          · apply congrArg (Nat.cast (R := ℝ)); apply Finset.sum_congr rfl; intro S _
            apply congrArg Finset.card; ext N; simp
        rw [hprob_s, ← Finset.sum_sub_distrib]
        calc _ ≤ ∑ S ∈ Finset.range (S_max + 1),
              |probDyadicOddMod3 Y m' Z' (fun N => (syracuseVals m N).sum = S) - syrSumProb m S| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ S ∈ Finset.range (S_max + 1), syrSumProb m S * ε_crt := by
              apply Finset.sum_le_sum; intro S hS
              have hSle : S ≤ S_max := by have := Finset.mem_range.mp hS; omega
              refine le_trans (probDyadicOddMod3_syrSum_approx hm1 hY_8m Z' S) ?_
              have h2le : ((2 ^ S : ℕ) : ℝ) ≤ ((2 ^ S_max : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by decide) hSle
              dsimp only [ε_crt]
              have hrew1 : 16 * syrSumProb m S * ((3 ^ m' : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) / (Y : ℝ) =
                  (16 * syrSumProb m S * ((3 ^ m' : ℕ) : ℝ) / (Y : ℝ)) * ((2 ^ S : ℕ) : ℝ) := by ring
              have hrew2 : syrSumProb m S * (16 * ((3 ^ m' : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (Y : ℝ)) =
                  (16 * syrSumProb m S * ((3 ^ m' : ℕ) : ℝ) / (Y : ℝ)) * ((2 ^ S_max : ℕ) : ℝ) := by ring
              rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left h2le (by have := syrSumProb_nonneg m S; positivity)
          _ = (∑ S ∈ Finset.range (S_max + 1), syrSumProb m S) * ε_crt := by rw [← Finset.sum_mul]
          _ ≤ ε_crt := by nlinarith [sum_syrSumProb_le_one m (S_max + 1), show 0 ≤ ε_crt by dsimp only [ε_crt]; positivity]
      linarith [(abs_le.mp htrue_trunc).1, hε_crt_le, hlaw_tail]
    have hemp_diff : 0 ≤ probDyadicOddMod3 Y m' Z' (fun N => P (syracuseVals m N)) -
        probDyadicOddMod3 Y m' Z' (fun N => (syracuseVals m N).sum ≤ S_max ∧ P (syracuseVals m N)) ∧
        probDyadicOddMod3 Y m' Z' (fun N => P (syracuseVals m N)) -
          probDyadicOddMod3 Y m' Z' (fun N => (syracuseVals m N).sum ≤ S_max ∧ P (syracuseVals m N)) ≤
          probDyadicOddMod3 Y m' Z' (fun N => S_max + 1 ≤ (syracuseVals m N).sum) := by
      constructor
      · have hmo := probDyadicOddMod3_mono Y m' Z'
          (E := fun N => (syracuseVals m N).sum ≤ S_max ∧ P (syracuseVals m N))
          (F := fun N => P (syracuseVals m N)) (fun _ _ h => h.2)
        linarith
      · have hle := probDyadicOddMod3_le_add_dk (X := Y) (m₀ := m') (Z₀ := Z')
          (P := fun N => P (syracuseVals m N))
          (Q := fun N => (syracuseVals m N).sum ≤ S_max ∧ P (syracuseVals m N))
          (R := fun N => S_max + 1 ≤ (syracuseVals m N).sum)
          (fun N _ hP => by
            by_cases hle : (syracuseVals m N).sum ≤ S_max
            · exact Or.inl ⟨hle, hP⟩
            · exact Or.inr (by omega))
        linarith
    have hlaw_diff_lo : 0 ≤ syrTupleLaw m P - syrTupleLawTrunc m P (S_max + 1) := by
      linarith [syrTupleLawTrunc_le_syrTupleLaw m P (S_max + 1)]
    have hlaw_diff_hi : syrTupleLaw m P - syrTupleLawTrunc m P (S_max + 1) ≤ (Y : ℝ) ^ (-(1 / 100 : ℝ)) :=
      le_trans (syrTupleLaw_sub_trunc_le m P (S_max + 1)) hlaw_tail
    exact abs_le.mpr ⟨by linarith [(abs_le.mp htrunc_diff).1, hε_crt_le, hemp_diff.1, hlaw_diff_hi],
      by linarith [(abs_le.mp htrunc_diff).2, hε_crt_le, hemp_diff.2, hemp_tail, hlaw_diff_lo]⟩

private theorem sum_geomTupleWeight_fin_dk (k R : ℕ) :
    ∑ u : Fin k → Fin R, geomTupleWeight u = (1 - (1 / 2 : ℝ) ^ R) ^ k := by
  have h1d : ∑ x : Fin R, (1 / 2 : ℝ) ^ (x.val + 1) = 1 - (1 / 2 : ℝ) ^ R := by
    have hfin : ∑ x : Fin R, (1 / 2 : ℝ) ^ (x.val + 1) = ∑ i ∈ Finset.range R, (1 / 2 : ℝ) ^ (i + 1) :=
      Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ (i + 1)) R
    rw [hfin]; clear hfin
    induction R with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hprod : ∑ u : Fin k → Fin R, geomTupleWeight u = ∏ _i : Fin k, ∑ x : Fin R, (1 / 2 : ℝ) ^ (x.val + 1) := by
    rw [Fintype.prod_sum]; apply Finset.sum_congr rfl; intro u _
    unfold geomTupleWeight; rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod, h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem syrTupleLaw_box_ge_trunc_dk (k : ℕ) (Q : List ℕ → Prop) (L R : ℕ) (hk : 1 ≤ k) (hLR : L ≤ R) :
    syrTupleLawTrunc k Q L ≤
      ∑ u ∈ (Finset.univ : Finset (Fin k → Fin R)).filter (fun u => Q (List.ofFn (fun i : Fin k => (u i).val + 1))),
        geomTupleWeight u := by
  unfold syrTupleLawTrunc; simp only [show k ≠ 0 by omega, ↓reduceIte]
  have hterm : ∀ S ∈ Finset.range L,
      ∑ _u ∈ (Finset.univ : Finset (Fin k → Fin S)).filter
          (fun u => (∑ i : Fin k, ((u i).val + 1)) = S ∧ Q (List.ofFn (fun i : Fin k => (u i).val + 1))),
        (1 / 2 : ℝ) ^ S =
      ∑ u ∈ (Finset.univ : Finset (Fin k → Fin R)).filter
          (fun u => (∑ i : Fin k, ((u i).val + 1)) = S ∧ Q (List.ofFn (fun i : Fin k => (u i).val + 1))),
        geomTupleWeight u := by
    intro S hS
    have hSR : S ≤ R := le_trans (le_of_lt (Finset.mem_range.mp hS)) hLR
    refine Finset.sum_bij (fun (u : Fin k → Fin S) _ => fun i => ⟨(u i).val, lt_of_lt_of_le (u i).isLt hSR⟩) ?_ ?_ ?_ ?_
    · intro u hu; rcases Finset.mem_filter.mp hu with ⟨_, hsum, hQ⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum, hQ⟩
    · intro u₁ _ u₂ _ heq; funext i
      exact Fin.ext (congrArg (Fin.val (n := R)) (congrFun heq i))
    · intro v hv; rcases Finset.mem_filter.mp hv with ⟨_, hsum, hQ⟩
      have hlt : ∀ i : Fin k, (v i).val < S := by
        intro i
        have hle : (v i).val + 1 ≤ ∑ j : Fin k, ((v j).val + 1) :=
          Finset.single_le_sum (f := fun j : Fin k => (v j).val + 1) (fun _ _ => by omega) (Finset.mem_univ i)
        omega
      refine ⟨fun i => ⟨(v i).val, hlt i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum, hQ⟩, by funext i; exact Fin.ext rfl⟩
    · intro u hu; unfold geomTupleWeight; rw [(Finset.mem_filter.mp hu).2.1]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro u hu; rcases Finset.mem_biUnion.mp hu with ⟨S, _, huS⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huS).2.2⟩
    · intro u _ _; unfold geomTupleWeight; positivity
  · intro S₁ _ S₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)

private theorem syrTupleLaw_box_le_trunc_dk (k : ℕ) (Q : List ℕ → Prop) (R : ℕ) (hk : 1 ≤ k) :
    ∑ u ∈ (Finset.univ : Finset (Fin k → Fin R)).filter (fun u => Q (List.ofFn (fun i : Fin k => (u i).val + 1))),
      geomTupleWeight u ≤ syrTupleLawTrunc k Q (k * R + 1) := by
  unfold syrTupleLawTrunc; simp only [show k ≠ 0 by omega, ↓reduceIte]
  have hpart : (Finset.univ : Finset (Fin k → Fin R)).filter (fun u => Q (List.ofFn (fun i : Fin k => (u i).val + 1))) =
      (Finset.range (k * R + 1)).biUnion (fun S =>
        (Finset.univ : Finset (Fin k → Fin R)).filter
          (fun u => (∑ i : Fin k, ((u i).val + 1)) = S ∧ Q (List.ofFn (fun i : Fin k => (u i).val + 1)))) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]; constructor
    · intro hQ; refine ⟨∑ i : Fin k, ((u i).val + 1), ?_, rfl, hQ⟩
      have hle : ∑ i : Fin k, ((u i).val + 1) ≤ ∑ _i : Fin k, R := Finset.sum_le_sum fun i _ => (u i).isLt
      simp at hle; omega
    · rintro ⟨_, _, _, hQ⟩; exact hQ
  rw [hpart, Finset.sum_biUnion]
  · apply Finset.sum_le_sum; intro S _
    set U_R := (Finset.univ : Finset (Fin k → Fin R)).filter
      (fun u => (∑ i : Fin k, ((u i).val + 1)) = S ∧ Q (List.ofFn (fun i : Fin k => (u i).val + 1)))
    set U_S := (Finset.univ : Finset (Fin k → Fin S)).filter
      (fun u => (∑ i : Fin k, ((u i).val + 1)) = S ∧ Q (List.ofFn (fun i : Fin k => (u i).val + 1)))
    rcases U_R.eq_empty_or_nonempty with hEmp | ⟨v₀, hv₀⟩
    · rw [hEmp, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ => by positivity
    · have hSpos : 0 < S := by
        have hsum0 := (Finset.mem_filter.mp hv₀).2.1
        have hle : (v₀ ⟨0, hk⟩).val + 1 ≤ ∑ i : Fin k, ((v₀ i).val + 1) :=
          Finset.single_le_sum (f := fun i : Fin k => (v₀ i).val + 1) (fun _ _ => by omega) (Finset.mem_univ _)
        omega
      let emb : (Fin k → Fin R) → (Fin k → Fin S) := fun v i => ⟨(v i).val % S, Nat.mod_lt _ hSpos⟩
      have hemb_val : ∀ v ∈ U_R, ∀ i : Fin k, (emb v i).val = (v i).val := by
        intro v hv i
        have hsum := (Finset.mem_filter.mp hv).2.1
        have hle : (v i).val + 1 ≤ ∑ j : Fin k, ((v j).val + 1) :=
          Finset.single_le_sum (f := fun j : Fin k => (v j).val + 1) (fun _ _ => by omega) (Finset.mem_univ i)
        exact Nat.mod_eq_of_lt (by omega)
      have hinj : Set.InjOn emb U_R := by
        intro v₁ hv₁ v₂ hv₂ heq; funext i; apply Fin.ext
        rw [← hemb_val v₁ hv₁ i, ← hemb_val v₂ hv₂ i, heq]
      have hsub : U_R.image emb ⊆ U_S := by
        intro u hu; rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
        rcases Finset.mem_filter.mp hv with ⟨_, hsum, hQ⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · trans (∑ i : Fin k, ((v i).val + 1))
          · apply Finset.sum_congr rfl; intro i _; rw [hemb_val v hv i]
          · exact hsum
        · have hlist : List.ofFn (fun i : Fin k => (emb v i).val + 1) =
              List.ofFn (fun i : Fin k => (v i).val + 1) := by
            congr 1; funext i; rw [hemb_val v hv i]
          rw [hlist]; exact hQ
      have hwt : ∑ v ∈ U_R, geomTupleWeight v = ∑ _v ∈ U_R, (1 / 2 : ℝ) ^ S := by
        apply Finset.sum_congr rfl; intro v hv; unfold geomTupleWeight; rw [(Finset.mem_filter.mp hv).2.1]
      rw [hwt, ← Finset.sum_image (f := fun _ : Fin k → Fin S => (1 / 2 : ℝ) ^ S) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  · intro S₁ _ S₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)

/-- **Exact Projection of `syrTupleLaw (a + b)` onto the Suffix of Length `b`**:
If a predicate on lists of length `a + b` depends only on `u.drop a`, its probability under
`syrTupleLaw (a + b)` equals the probability under `syrTupleLaw b`! -/
theorem syrTupleLaw_drop_eq (a b : ℕ) (P : List ℕ → Prop) :
    syrTupleLaw (a + b) (fun u => P (u.drop a)) = syrTupleLaw b P := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; rw [add_zero]
      have hcongr : ∀ L, syrTupleLawTrunc a (fun u => P (u.drop a)) L =
          if P [] then ∑ S ∈ Finset.range L, syrSumProb a S else 0 := by
        intro L; unfold syrTupleLawTrunc; simp only [ha, ↓reduceIte]
        by_cases hP : P []
        · simp only [hP, ↓reduceIte]
          apply Finset.sum_congr rfl; intro S _
          rw [syrSumProb_eq_trunc (Nat.pos_of_ne_zero ha) (le_refl S)]
          have hflt : (Finset.univ : Finset (Fin a → Fin S)).filter
              (fun u => (∑ i : Fin a, ((u i).val + 1)) = S ∧ P ((List.ofFn (fun i : Fin a => (u i).val + 1)).drop a)) =
              (Finset.univ : Finset (Fin a → Fin S)).filter (fun u => (∑ i : Fin a, ((u i).val + 1)) = S) := by
            ext u; simp [List.drop_of_length_le, hP]
          rw [hflt]; apply Finset.sum_congr rfl; intro u hu; unfold geomTupleWeight; rw [(Finset.mem_filter.mp hu).2]
        · simp only [hP, ↓reduceIte]
          apply Finset.sum_eq_zero; intro S _; apply Finset.sum_eq_zero; intro u hu
          exfalso; have h2 := (Finset.mem_filter.mp hu).2.2
          rw [List.drop_of_length_le (by simp)] at h2; exact hP h2
      have hlaw_lhs : syrTupleLaw a (fun u => P (u.drop a)) = if P [] then 1 else 0 := by
        unfold syrTupleLaw
        by_cases hP : P []
        · simp only [hP, ↓reduceIte]
          have hrg : Set.range (syrTupleLawTrunc a (fun u => P (u.drop a))) =
              Set.range (fun L => ∑ S ∈ Finset.range L, syrSumProb a S) := by
            ext x; simp only [Set.mem_range]; constructor <;> rintro ⟨L, rfl⟩ <;> exact ⟨L, by rw [hcongr L]; simp [hP]⟩
          rw [hrg]
          have htrue := syrSumLaw_true a
          unfold syrSumLaw at htrue
          convert htrue using 2; ext x; simp only [Set.mem_range]; constructor <;>
            rintro ⟨L, rfl⟩ <;> exact ⟨L, by unfold syrSumLawTrunc; simp⟩
        · simp only [hP, ↓reduceIte]
          have htr : syrTupleLawTrunc a (fun u => P (u.drop a)) = fun _ => (0 : ℝ) := by
            funext L; rw [hcongr L]; simp [hP]
          rw [htr, Set.range_const, csSup_singleton]
      have hlaw_rhs : syrTupleLaw 0 P = if P [] then 1 else 0 := by
        apply le_antisymm
        · unfold syrTupleLaw; refine csSup_le (Set.range_nonempty _) ?_
          rintro _ ⟨L, rfl⟩; unfold syrTupleLawTrunc; simp only [↓reduceIte]
          by_cases hP : P [] <;> simp [hP]
          · split_ifs <;> norm_num
        · by_cases hP : P []
          · simp only [hP, ↓reduceIte]; have h1 := syrTupleLawTrunc_le_syrTupleLaw 0 P 1
            unfold syrTupleLawTrunc at h1; simpa [hP] using h1
          · simp only [hP, ↓reduceIte]; exact syrTupleLaw_nonneg 0 P
      rw [hlaw_lhs, hlaw_rhs]
    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
      have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
      have hR_sum : ∀ (R : ℕ), 1 ≤ R →
          ∑ u ∈ (Finset.univ : Finset (Fin (a + b) → Fin R)).filter
              (fun u => P ((List.ofFn (fun i : Fin (a + b) => (u i).val + 1)).drop a)),
            geomTupleWeight u =
          (∑ u₁ : Fin a → Fin R, geomTupleWeight u₁) *
          (∑ u₂ ∈ (Finset.univ : Finset (Fin b → Fin R)).filter
              (fun u₂ => P (List.ofFn (fun j : Fin b => (u₂ j).val + 1))),
            geomTupleWeight u₂) := by
        intro R _
        let e : (Fin (a + b) → Fin R) ≃ (Fin a → Fin R) × (Fin b → Fin R) :=
          { toFun := fun u => (fun i => u ⟨i.val, by omega⟩, fun j => u ⟨a + j.val, by omega⟩)
            invFun := fun p r => if h : r.val < a then p.1 ⟨r.val, h⟩ else p.2 ⟨r.val - a, by omega⟩
            left_inv := fun u => by
              funext r; dsimp only; split_ifs with h
              · rfl
              · congr 1; exact Fin.ext (by dsimp only; omega)
            right_inv := fun ⟨p1, p2⟩ => by
              ext i
              · simp [i.isLt]
              · dsimp only; have hnot : ¬ (a + i.val < a) := by omega
                simp only [hnot, ↓reduceDIte]; exact congrArg (fun j => (p2 j).val) (Fin.ext (Nat.add_sub_cancel_left a i.val)) }
        have hdrop_eq : ∀ u : Fin (a + b) → Fin R,
            (List.ofFn (fun i : Fin (a + b) => (u i).val + 1)).drop a =
              List.ofFn (fun j : Fin b => ((e u).2 j).val + 1) := by
          intro u; refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
          rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]; rfl
        have hwt_eq : ∀ u : Fin (a + b) → Fin R, geomTupleWeight u = geomTupleWeight (e u).1 * geomTupleWeight (e u).2 := by
          intro u; unfold geomTupleWeight; rw [← pow_add]; congr 1
          have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (a + b)))
            (fun r => r.val < a) (fun r => (u r).val + 1)).symm
          rw [hpart]; congr 1
          · symm; refine Finset.sum_bij (fun (i : Fin a) _ => (⟨i.val, by omega⟩ : Fin (a + b)))
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
              (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := a + b)) h))
              (fun r hr => ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)
          · symm; refine Finset.sum_bij (fun (j : Fin b) _ => (⟨a + j.val, by omega⟩ : Fin (a + b)))
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
              (fun _ _ _ _ h => Fin.ext (by have := congrArg (Fin.val (n := a + b)) h; dsimp only at this; omega))
              (fun r hr => ⟨⟨r.val - a, by have := not_lt.mp (Finset.mem_filter.mp hr).2; omega⟩,
                Finset.mem_univ _, Fin.ext (by have := not_lt.mp (Finset.mem_filter.mp hr).2; dsimp only; omega)⟩)
              (fun _ _ => rfl)
        rw [Finset.sum_filter, Fintype.sum_equiv e _
          (fun p => if P (List.ofFn (fun j : Fin b => (p.2 j).val + 1)) then geomTupleWeight p.1 * geomTupleWeight p.2 else 0)
          (fun u => by simp only [hdrop_eq u, hwt_eq u]), Fintype.sum_prod_type, Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u₂ _
        by_cases hP : P (List.ofFn (fun j : Fin b => (u₂ j).val + 1))
        · simp only [hP, ↓reduceIte, Finset.sum_mul]
        · simp [hP]
      apply le_antisymm
      · unfold syrTupleLaw; refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨L, rfl⟩
        set R := max L 1
        calc syrTupleLawTrunc (a + b) (fun u => P (u.drop a)) L
            ≤ ∑ u ∈ (Finset.univ : Finset (Fin (a + b) → Fin R)).filter
                (fun u => P ((List.ofFn (fun i : Fin (a + b) => (u i).val + 1)).drop a)), geomTupleWeight u :=
              syrTupleLaw_box_ge_trunc_dk (a + b) _ L R (by omega) (le_max_left _ _)
          _ = (1 - (1 / 2 : ℝ) ^ R) ^ a *
                ∑ u₂ ∈ (Finset.univ : Finset (Fin b → Fin R)).filter (fun u₂ => P (List.ofFn (fun j : Fin b => (u₂ j).val + 1))),
                  geomTupleWeight u₂ := by rw [hR_sum R (le_max_right _ _), sum_geomTupleWeight_fin_dk]
          _ ≤ 1 * syrTupleLawTrunc b P (b * R + 1) := by
              have hq1 : (1 - (1 / 2 : ℝ) ^ R) ^ a ≤ 1 :=
                pow_le_one₀ (by have : (1 / 2 : ℝ) ^ R ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith)
                  (sub_le_self 1 (by positivity))
              exact mul_le_mul hq1 (syrTupleLaw_box_le_trunc_dk b P R hb1)
                (Finset.sum_nonneg fun _ _ => by unfold geomTupleWeight; positivity) zero_le_one
          _ ≤ syrTupleLaw b P := by rw [one_mul]; exact syrTupleLawTrunc_le_syrTupleLaw b P _
      · unfold syrTupleLaw; refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨L, rfl⟩
        have hlim : Filter.Tendsto (fun R : ℕ => (1 - (1 / 2 : ℝ) ^ R) ^ a * syrTupleLawTrunc b P L)
            Filter.atTop (nhds (1 * syrTupleLawTrunc b P L)) := by
          have h1 : Filter.Tendsto (fun R : ℕ => (1 / 2 : ℝ) ^ R) Filter.atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          have h2 : Filter.Tendsto (fun R : ℕ => (1 - (1 / 2 : ℝ) ^ R) ^ a) Filter.atTop (nhds ((1 - 0) ^ a)) :=
            (tendsto_const_nhds.sub h1).pow a
          rw [sub_zero, one_pow] at h2
          exact h2.mul tendsto_const_nhds
        rw [one_mul] at hlim
        refine le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨max L 1, fun R hR => ?_⟩)
        have hLR : L ≤ R := le_trans (le_max_left _ _) hR
        have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
        have h1nn : 0 ≤ (1 - (1 / 2 : ℝ) ^ R) ^ a := pow_nonneg (by have : (1 / 2 : ℝ) ^ R ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith) a
        calc (1 - (1 / 2 : ℝ) ^ R) ^ a * syrTupleLawTrunc b P L
            ≤ (1 - (1 / 2 : ℝ) ^ R) ^ a *
                ∑ u₂ ∈ (Finset.univ : Finset (Fin b → Fin R)).filter (fun u₂ => P (List.ofFn (fun j : Fin b => (u₂ j).val + 1))),
                  geomTupleWeight u₂ := mul_le_mul_of_nonneg_left (syrTupleLaw_box_ge_trunc_dk b P L R hb1 hLR) h1nn
          _ = ∑ u ∈ (Finset.univ : Finset (Fin (a + b) → Fin R)).filter
                (fun u => P ((List.ofFn (fun i : Fin (a + b) => (u i).val + 1)).drop a)), geomTupleWeight u := by
              rw [hR_sum R hR1, sum_geomTupleWeight_fin_dk]
          _ ≤ syrTupleLawTrunc (a + b) (fun u => P (u.drop a)) ((a + b) * R + 1) :=
              syrTupleLaw_box_le_trunc_dk (a + b) (fun u => P (u.drop a)) R (by omega)
          _ ≤ syrTupleLaw (a + b) (fun u => P (u.drop a)) := syrTupleLawTrunc_le_syrTupleLaw _ _ _

/-- **Theorem 3.2 (`syrTupleLaw_etemadi_maximal`) — Finite-Sum Etemadi Maximal Inequality**:
For every `m ≥ 1` and every `λ > 0`:
`syrTupleLaw m (∃ j ≤ m, |2 j - (u.take j).sum| ≥ 3 λ) ≤ 3 * sup_{1 ≤ j ≤ m} syrSumLaw j (|2 j - S| ≥ λ)`. -/
theorem syrTupleLaw_etemadi_maximal {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 < lam) :
    syrTupleLaw m (fun u => ∃ j ≤ m, 3 * lam ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|) ≤
      3 * ((Finset.Icc 1 m).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
        (fun j => syrSumLaw j (fun S => lam ≤ |(S : ℝ) - 2 * (j : ℝ)|))) := by
  set M_sup : ℝ := (Finset.Icc 1 m).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
    (fun j => syrSumLaw j (fun S => lam ≤ |(S : ℝ) - 2 * (j : ℝ)|))
  have hM_ge : ∀ j ∈ Finset.Icc 1 m, syrSumLaw j (fun S => lam ≤ |(S : ℝ) - 2 * (j : ℝ)|) ≤ M_sup :=
    fun j hj => Finset.le_sup' (fun j => syrSumLaw j (fun S => lam ≤ |(S : ℝ) - 2 * (j : ℝ)|)) hj
  have hM_nn : 0 ≤ M_sup := le_trans (syrSumLaw_nonneg 1 _) (hM_ge 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩))
  have hbox_sum_le : ∀ (j R : ℕ), 1 ≤ j →
      ∑ u ∈ (Finset.univ : Finset (Fin j → Fin R)).filter
          (fun u => lam ≤ |((∑ i : Fin j, ((u i).val + 1) : ℕ) : ℝ) - 2 * (j : ℝ)|),
        geomTupleWeight u ≤ syrSumLaw j (fun S => lam ≤ |(S : ℝ) - 2 * (j : ℝ)|) := by
    intro j R hj
    set Fset := (Finset.univ : Finset (Fin j → Fin R)).filter
      (fun u => lam ≤ |((∑ i : Fin j, ((u i).val + 1) : ℕ) : ℝ) - 2 * (j : ℝ)|)
    have hpart : Fset = ((Finset.range (j * R + 1)).filter (fun (S : ℕ) => lam ≤ |(S : ℝ) - 2 * (j : ℝ)|)).biUnion
        (fun S => (Finset.univ : Finset (Fin j → Fin R)).filter (fun u => (∑ i : Fin j, ((u i).val + 1)) = S)) := by
      ext u; simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]; constructor
      · intro hlamu; refine ⟨∑ i : Fin j, ((u i).val + 1), ⟨?_, hlamu⟩, rfl⟩
        have hle : ∑ i : Fin j, ((u i).val + 1) ≤ ∑ _i : Fin j, R := Finset.sum_le_sum fun i _ => (u i).isLt
        simp at hle; omega
      · rintro ⟨S, ⟨_, hlamS⟩, hsum⟩; rw [hsum]; exact hlamS
    rw [hpart, Finset.sum_biUnion]
    · refine le_trans ?_ (syrSumLawTrunc_le_syrSumLaw j (fun S => lam ≤ |(S : ℝ) - 2 * (j : ℝ)|) (j * R + 1))
      unfold syrSumLawTrunc
      apply Finset.sum_le_sum; intro S hS
      set P_big := max R S
      rw [syrSumProb_eq_trunc hj (le_max_right R S)]
      have hcard_le : ∑ u ∈ (Finset.univ : Finset (Fin j → Fin R)).filter (fun u => (∑ i : Fin j, ((u i).val + 1)) = S),
            geomTupleWeight u ≤
          ∑ u ∈ (Finset.univ : Finset (Fin j → Fin P_big)).filter (fun u => (∑ i : Fin j, ((u i).val + 1)) = S),
            geomTupleWeight u := by
        set U_R := (Finset.univ : Finset (Fin j → Fin R)).filter (fun u => (∑ i : Fin j, ((u i).val + 1)) = S)
        set U_P := (Finset.univ : Finset (Fin j → Fin P_big)).filter (fun u => (∑ i : Fin j, ((u i).val + 1)) = S)
        let emb : (Fin j → Fin R) → (Fin j → Fin P_big) :=
          fun u i => ⟨(u i).val, lt_of_lt_of_le (u i).isLt (le_max_left R S)⟩
        have hinj : Set.InjOn emb U_R := by
          intro u₁ _ u₂ _ heq; funext i; exact Fin.ext (congrArg (Fin.val (n := P_big)) (congrFun heq i))
        have hsub : U_R.image emb ⊆ U_P := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
        have hwt : ∑ u ∈ U_R, geomTupleWeight u = ∑ u ∈ U_R, geomTupleWeight (emb u) := by
          apply Finset.sum_congr rfl; intro u _; rfl
        rw [hwt, ← Finset.sum_image (f := geomTupleWeight) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold geomTupleWeight; positivity)
      exact hcard_le
    · intro S₁ _ S₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Main normalized finite-sum Etemadi bound on `Fin m → Fin R`, sending `R → ∞`!
  unfold syrTupleLaw
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  have hlim : Filter.Tendsto (fun R : ℕ => ((1 - (1 / 2 : ℝ) ^ R) ^ m)⁻¹ * (3 * M_sup))
      Filter.atTop (nhds (1⁻¹ * (3 * M_sup))) := by
    have h1 : Filter.Tendsto (fun R : ℕ => (1 / 2 : ℝ) ^ R) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Filter.Tendsto (fun R : ℕ => (1 - (1 / 2 : ℝ) ^ R) ^ m) Filter.atTop (nhds ((1 - 0) ^ m)) :=
      (tendsto_const_nhds.sub h1).pow m
    rw [sub_zero, one_pow] at h2
    exact (h2.inv₀ one_ne_zero).mul tendsto_const_nhds
  rw [inv_one, one_mul] at hlim
  refine ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨max L 1, fun R hR => ?_⟩)
  have hLR : L ≤ R := le_trans (le_max_left _ _) hR
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  set q : ℝ := 1 - (1 / 2 : ℝ) ^ R
  have hq_pos : 0 < q := by
    have hle : (1 / 2 : ℝ) ^ R ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ R ≤ (1 / 2 : ℝ) ^ (1 : ℕ) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hR1
        _ = 1 / 2 := pow_one _
    dsimp only [q]; linarith
  have hq_le1 : q ≤ 1 := by dsimp only [q]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ R by positivity]
  -- Embed `syrTupleLawTrunc m _ L` into `Fin m → Fin R` box sum:
  let D_j : (Fin m → Fin R) → ℕ → ℝ := fun u j =>
    2 * (j : ℝ) - ((∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.val < j), ((u i).val + 1) : ℕ) : ℝ)
  have htake_eq : ∀ (u : Fin m → Fin R) (j : ℕ), j ≤ m →
      ((List.ofFn (fun i : Fin m => (u i).val + 1)).take j).sum =
        ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.val < j), ((u i).val + 1) := by
    intro u j hj
    have h1 : (List.ofFn (fun i : Fin m => (u i).val + 1)).take j =
        List.ofFn (fun i : Fin j => (u ⟨i.val, by omega⟩).val + 1) := by
      refine List.ext_getElem (by simp [hj]) fun i hi1 hi2 => ?_
      simp [List.getElem_take, List.getElem_ofFn]
    rw [h1, list_sum_ofFn_eq_sum_dk]
    refine Finset.sum_bij (fun (i : Fin j) _ => (⟨i.val, by omega⟩ : Fin m))
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := m)) h))
      (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  have htrunc_le_box : syrTupleLawTrunc m (fun u => ∃ j ≤ m, 3 * lam ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|) L ≤
      ∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => ∃ j ∈ Finset.Icc 1 m, 3 * lam ≤ |D_j u j|),
        geomTupleWeight u := by
    refine le_trans (syrTupleLaw_box_ge_trunc_dk m (fun u => ∃ j ≤ m, 3 * lam ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|) L R hm hLR) ?_
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_le_sum; intro u _
    by_cases hL1 : ∃ j ≤ m, 3 * lam ≤ |2 * (j : ℝ) - ((((List.ofFn (fun i : Fin m => (u i).val + 1)).take j).sum : ℕ) : ℝ)|
    · have hR1 : ∃ j ∈ Finset.Icc 1 m, 3 * lam ≤ |D_j u j| := by
        rcases hL1 with ⟨j, hjm, hdev⟩
        refine ⟨j, Finset.mem_Icc.mpr ⟨?_, hjm⟩, ?_⟩
        · by_contra h0; have hj0 : j = 0 := by omega
          subst hj0; simp at hdev; linarith
        · dsimp only [D_j]; rw [← htake_eq u j hjm]; exact hdev
      rw [eq_true hL1, ite_true, eq_true hR1, ite_true]
    · rw [eq_false hL1, ite_false]
      split_ifs
      · unfold geomTupleWeight; positivity
      · exact le_rfl
  let A_ev : ℕ → (Fin m → Fin R) → Prop := fun k u =>
    3 * lam ≤ |D_j u k| ∧ ∀ j ∈ Finset.Icc 1 (k - 1), |D_j u j| < 3 * lam
  have hpart_A : (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => ∃ j ∈ Finset.Icc 1 m, 3 * lam ≤ |D_j u j|) =
      (Finset.Icc 1 m).biUnion (fun k => (Finset.univ : Finset (Fin m → Fin R)).filter (A_ev k)) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]; constructor
    · intro hex
      have hexN : ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ 3 * lam ≤ |D_j u k| := by
        rcases hex with ⟨j, hj, hd⟩; exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hd⟩
      let k₀ := Nat.find hexN
      have hk₀ := Nat.find_spec hexN
      refine ⟨k₀, Finset.mem_Icc.mpr ⟨hk₀.1, hk₀.2.1⟩, hk₀.2.2, fun j hj => ?_⟩
      by_contra hge; push Not at hge
      have hlt_k₀ : j < k₀ := by have := (Finset.mem_Icc.mp hj).2; omega
      exact Nat.find_min hexN hlt_k₀ ⟨(Finset.mem_Icc.mp hj).1, by omega, hge⟩
    · rintro ⟨k, hk, hAk, _⟩; exact ⟨k, hk, hAk⟩
  have hdisj_A : Set.PairwiseDisjoint (Finset.Icc 1 m : Set ℕ)
      (fun k => (Finset.univ : Finset (Fin m → Fin R)).filter (A_ev k)) := by
    intro k₁ hk₁ k₂ hk₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
    have ha1 := (Finset.mem_filter.mp h1).2; have ha2 := (Finset.mem_filter.mp h2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' := ha2.2 k₁ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk₁).1, by omega⟩); linarith [ha1.1]
    · have hlt' := ha1.2 k₂ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk₂).1, by omega⟩); linarith [ha2.1]
  have hE_split :
      ∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => ∃ j ∈ Finset.Icc 1 m, 3 * lam ≤ |D_j u j|),
        geomTupleWeight u ≤
      (∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => lam ≤ |D_j u m|), geomTupleWeight u) +
      ∑ k ∈ Finset.Icc 1 m,
        ∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => A_ev k u ∧ lam ≤ |D_j u m - D_j u k|),
          geomTupleWeight u := by
    rw [hpart_A, Finset.sum_biUnion hdisj_A]
    have hsplit_k : ∀ k ∈ Finset.Icc 1 m,
        ∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (A_ev k), geomTupleWeight u ≤
        (∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => A_ev k u ∧ lam ≤ |D_j u m|), geomTupleWeight u) +
        (∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => A_ev k u ∧ lam ≤ |D_j u m - D_j u k|), geomTupleWeight u) := by
      intro k _
      have hsub : (Finset.univ : Finset (Fin m → Fin R)).filter (A_ev k) ⊆
          (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => A_ev k u ∧ lam ≤ |D_j u m|) ∪
          (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => A_ev k u ∧ lam ≤ |D_j u m - D_j u k|) := by
        intro u hu; have hA := (Finset.mem_filter.mp hu).2
        by_cases hm_dev : lam ≤ |D_j u m|
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hm_dev⟩)
        · push Not at hm_dev
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, ?_⟩)
          have htri := abs_sub_le (D_j u k) (D_j u m) 0
          rw [sub_zero, sub_zero, abs_sub_comm (D_j u k) (D_j u m)] at htri; linarith [hA.1]
      have hunion_le : ∀ (s₁ s₂ : Finset (Fin m → Fin R)),
          ∑ u ∈ s₁ ∪ s₂, geomTupleWeight u ≤ (∑ u ∈ s₁, geomTupleWeight u) + ∑ u ∈ s₂, geomTupleWeight u := by
        intro s₁ s₂
        have hui := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := geomTupleWeight)
        have hinter : 0 ≤ ∑ u ∈ s₁ ∩ s₂, geomTupleWeight u := Finset.sum_nonneg fun _ _ => by unfold geomTupleWeight; positivity
        linarith
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold geomTupleWeight; positivity))
        (hunion_le _ _)
    have hsum1 := le_trans (Finset.sum_le_sum hsplit_k) (by rw [Finset.sum_add_distrib])
    have hdisj_m : Set.PairwiseDisjoint (Finset.Icc 1 m : Set ℕ)
        (fun k => (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => A_ev k u ∧ lam ≤ |D_j u m|)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      exact (hdisj_A hk₁ hk₂ hne).mono
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩)
    have hfirst_le : ∑ k ∈ Finset.Icc 1 m,
          ∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => A_ev k u ∧ lam ≤ |D_j u m|), geomTupleWeight u ≤
        ∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => lam ≤ |D_j u m|), geomTupleWeight u := by
      rw [← Finset.sum_biUnion hdisj_m]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro u hu; rcases Finset.mem_biUnion.mp hu with ⟨_, _, hu'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu').2.2⟩
      · intro _ _ _; unfold geomTupleWeight; positivity
    linarith
  have hfac_k : ∀ k ∈ Finset.Icc 1 m,
      ∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => A_ev k u ∧ lam ≤ |D_j u m - D_j u k|),
        geomTupleWeight u ≤
      (∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (A_ev k), geomTupleWeight u) * (q ^ (-(m : ℤ)) * M_sup) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    by_cases hkeq : k = m
    · rw [hkeq]
      have hemp : (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => A_ev m u ∧ lam ≤ |D_j u m - D_j u m|) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro u _ ⟨_, hdev⟩; simp at hdev; linarith
      rw [hemp, Finset.sum_empty]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => by unfold geomTupleWeight; positivity) (by positivity)
    · have hklt : k < m := by omega
      set r := m - k
      have hr1 : 1 ≤ r := by omega
      let e : (Fin m → Fin R) ≃ (Fin k → Fin R) × (Fin r → Fin R) :=
        { toFun := fun u => (fun i => u ⟨i.val, by omega⟩, fun j => u ⟨k + j.val, by omega⟩)
          invFun := fun p i => if h : i.val < k then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - k, by omega⟩
          left_inv := fun u => by
            funext i; dsimp only; split_ifs with h
            · rfl
            · congr 1; exact Fin.ext (by dsimp only; omega)
          right_inv := fun ⟨p1, p2⟩ => by
            ext i
            · simp [i.isLt]
            · dsimp only; have hnot : ¬ (k + i.val < k) := by omega
              simp only [hnot, ↓reduceDIte]; exact congrArg (fun j => (p2 j).val) (Fin.ext (Nat.add_sub_cancel_left k i.val)) }
      have hwt_e : ∀ u : Fin m → Fin R, geomTupleWeight u = geomTupleWeight (e u).1 * geomTupleWeight (e u).2 := by
        intro u; unfold geomTupleWeight; rw [← pow_add]; congr 1
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
          (fun i => i.val < k) (fun i => (u i).val + 1)).symm
        rw [hpart]; congr 1
        · symm; refine Finset.sum_bij (fun (i : Fin k) _ => (⟨i.val, by omega⟩ : Fin m))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := m)) h))
            (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
        · symm; refine Finset.sum_bij (fun (j : Fin r) _ => (⟨k + j.val, by omega⟩ : Fin m))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
            (fun _ _ _ _ h => Fin.ext (by have := congrArg (Fin.val (n := m)) h; dsimp only at this; omega))
            (fun i hi => ⟨⟨i.val - k, by have := not_lt.mp (Finset.mem_filter.mp hi).2; omega⟩,
              Finset.mem_univ _, Fin.ext (by have := not_lt.mp (Finset.mem_filter.mp hi).2; dsimp only; omega)⟩) (fun _ _ => rfl)
      let D_pre : (Fin k → Fin R) → ℕ → ℝ := fun u₁ j =>
        2 * (j : ℝ) - ((∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val < j), ((u₁ i).val + 1) : ℕ) : ℝ)
      let A_pre : (Fin k → Fin R) → Prop := fun u₁ =>
        3 * lam ≤ |D_pre u₁ k| ∧ ∀ j ∈ Finset.Icc 1 (k - 1), |D_pre u₁ j| < 3 * lam
      have hDj_pre : ∀ (u : Fin m → Fin R) (j : ℕ), j ≤ k → D_j u j = D_pre (e u).1 j := by
        intro u j hjk; dsimp only [D_j, D_pre, e]; congr 2; exact_mod_cast (by
          symm; refine Finset.sum_bij (fun (i : Fin k) _ => (⟨i.val, by omega⟩ : Fin m))
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := m)) h))
            (fun i hi => ⟨⟨i.val, by have := (Finset.mem_filter.mp hi).2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, Fin.ext rfl⟩) (fun _ _ => rfl))
      have hA_iff : ∀ u : Fin m → Fin R, A_ev k u ↔ A_pre (e u).1 := by
        intro u; dsimp only [A_ev, A_pre]; rw [hDj_pre u k le_rfl]
        refine and_congr Iff.rfl (forall₂_congr fun j hj => ?_)
        rw [hDj_pre u j (by have := (Finset.mem_Icc.mp hj).2; omega)]
      have hdiff_eq : ∀ u : Fin m → Fin R,
          |D_j u m - D_j u k| = |((∑ j : Fin r, (((e u).2 j).val + 1) : ℕ) : ℝ) - 2 * (r : ℝ)| := by
        intro u; dsimp only [D_j]
        have hsum_m : ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.val < m), ((u i).val + 1) =
            (∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.val < k), ((u i).val + 1)) +
            ∑ j : Fin r, (((e u).2 j).val + 1) := by
          have hflt_m : (Finset.univ : Finset (Fin m)).filter (fun i => i.val < m) = Finset.univ := by
            ext i; simp
          rw [hflt_m, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m)) (fun i => i.val < k)]
          congr 1; symm
          refine Finset.sum_bij (fun (j : Fin r) _ => (⟨k + j.val, by omega⟩ : Fin m))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
            (fun _ _ _ _ h => Fin.ext (by have := congrArg (Fin.val (n := m)) h; dsimp only at this; omega))
            (fun i hi => ⟨⟨i.val - k, by have := not_lt.mp (Finset.mem_filter.mp hi).2; omega⟩,
              Finset.mem_univ _, Fin.ext (by have := not_lt.mp (Finset.mem_filter.mp hi).2; dsimp only; omega)⟩)
            (fun _ _ => rfl)
        rw [hsum_m, Nat.cast_add, show (m : ℝ) = (k : ℝ) + (r : ℝ) by exact_mod_cast (by omega : m = k + r)]
        rw [show 2 * ((k : ℝ) + (r : ℝ)) - (((∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), ((u i).val + 1) : ℕ) : ℝ) +
              ((∑ j : Fin r, (((e u).2 j).val + 1) : ℕ) : ℝ)) -
            (2 * (k : ℝ) - ((∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), ((u i).val + 1) : ℕ) : ℝ)) =
            -(((∑ j : Fin r, (((e u).2 j).val + 1) : ℕ) : ℝ) - 2 * (r : ℝ)) by ring, abs_neg]
      have hprod_ev : ∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => A_ev k u ∧ lam ≤ |D_j u m - D_j u k|),
            geomTupleWeight u =
          (∑ u₁ ∈ (Finset.univ : Finset (Fin k → Fin R)).filter A_pre, geomTupleWeight u₁) *
          (∑ u₂ ∈ (Finset.univ : Finset (Fin r → Fin R)).filter
              (fun u₂ => lam ≤ |((∑ j : Fin r, ((u₂ j).val + 1) : ℕ) : ℝ) - 2 * (r : ℝ)|), geomTupleWeight u₂) := by
        rw [Finset.sum_filter, Fintype.sum_equiv e _
          (fun p => if A_pre p.1 ∧ lam ≤ |((∑ j : Fin r, ((p.2 j).val + 1) : ℕ) : ℝ) - 2 * (r : ℝ)|
            then geomTupleWeight p.1 * geomTupleWeight p.2 else 0)
          (fun u => by
            split_ifs with hA1 hA2 hA3
            · exact hwt_e u
            · exfalso; exact hA2 ⟨(hA_iff u).mp hA1.1, by rw [← hdiff_eq u]; exact hA1.2⟩
            · exfalso; exact hA1 ⟨(hA_iff u).mpr hA3.1, by rw [hdiff_eq u]; exact hA3.2⟩
            · rfl),
          Fintype.sum_prod_type]
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro u₁ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u₂ _
        have hite_mul : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (a b : ℝ),
            (if P ∧ Q then a * b else 0) = (if P then a else 0) * (if Q then b else 0) := by
          intro P Q _ _ a b; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
        exact hite_mul _ _ _ _
      have hAk_prod : ∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (A_ev k), geomTupleWeight u =
          (∑ u₁ ∈ (Finset.univ : Finset (Fin k → Fin R)).filter A_pre, geomTupleWeight u₁) * q ^ r := by
        rw [Finset.sum_filter, Fintype.sum_equiv e _
          (fun p => if A_pre p.1 then geomTupleWeight p.1 * geomTupleWeight p.2 else 0)
          (fun u => by
            split_ifs with hA1 hA2 hA3
            · exact hwt_e u
            · exfalso; exact hA2 ((hA_iff u).mp hA1)
            · exfalso; exact hA1 ((hA_iff u).mpr hA3)
            · rfl),
          Fintype.sum_prod_type, Finset.sum_filter, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro u₁ _
        dsimp only
        split_ifs
        · rw [← Finset.mul_sum, sum_geomTupleWeight_fin_dk r R]
        · simp
      have hsec_le : ∑ u₂ ∈ (Finset.univ : Finset (Fin r → Fin R)).filter
            (fun u₂ => lam ≤ |((∑ j : Fin r, ((u₂ j).val + 1) : ℕ) : ℝ) - 2 * (r : ℝ)|), geomTupleWeight u₂ ≤ M_sup :=
        le_trans (hbox_sum_le r R hr1) (hM_ge r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩))
      have hqr_inv : q ^ (-(r : ℤ)) ≤ q ^ (-(m : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hq_pos m) (pow_le_pow_of_le_one (le_of_lt hq_pos) hq_le1 (by omega : r ≤ m))
      have hpre_eq : ∑ u₁ ∈ (Finset.univ : Finset (Fin k → Fin R)).filter A_pre, geomTupleWeight u₁ =
          (∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (A_ev k), geomTupleWeight u) * q ^ (-(r : ℤ)) := by
        rw [hAk_prod, mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero r (ne_of_gt hq_pos)), mul_one]
      rw [hprod_ev, hpre_eq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => by unfold geomTupleWeight; positivity)
      exact mul_le_mul hqr_inv hsec_le (Finset.sum_nonneg fun _ _ => by unfold geomTupleWeight; positivity) (by positivity)
  -- Combine `hE_split` + `hfac_k` + `∑_k P(A_k) ≤ q^m ≤ 1`!
  have hfirst_m : ∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => lam ≤ |D_j u m|), geomTupleWeight u ≤ M_sup := by
    have hflt_m : (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => lam ≤ |D_j u m|) =
        (Finset.univ : Finset (Fin m → Fin R)).filter
          (fun u => lam ≤ |((∑ i : Fin m, ((u i).val + 1) : ℕ) : ℝ) - 2 * (m : ℝ)|) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, D_j]
      have hfl : (Finset.univ : Finset (Fin m)).filter (fun i => i.val < m) = Finset.univ := by ext i; simp
      rw [hfl, abs_sub_comm]
    rw [hflt_m]; exact le_trans (hbox_sum_le m R hm) (hM_ge m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩))
  have hsum_A_le1 : ∑ k ∈ Finset.Icc 1 m,
      ∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (A_ev k), geomTupleWeight u ≤ 1 := by
    rw [← Finset.sum_biUnion hdisj_A]
    calc _ ≤ ∑ u : Fin m → Fin R, geomTupleWeight u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by unfold geomTupleWeight; positivity)
      _ = q ^ m := sum_geomTupleWeight_fin_dk m R
      _ ≤ 1 := pow_le_one₀ (le_of_lt hq_pos) hq_le1
  have hsec_tot : ∑ k ∈ Finset.Icc 1 m,
        ∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => A_ev k u ∧ lam ≤ |D_j u m - D_j u k|),
          geomTupleWeight u ≤ q ^ (-(m : ℤ)) * M_sup := by
    calc _ ≤ ∑ k ∈ Finset.Icc 1 m,
          (∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (A_ev k), geomTupleWeight u) * (q ^ (-(m : ℤ)) * M_sup) :=
          Finset.sum_le_sum hfac_k
      _ = (∑ k ∈ Finset.Icc 1 m,
          ∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (A_ev k), geomTupleWeight u) * (q ^ (-(m : ℤ)) * M_sup) := by
          rw [← Finset.sum_mul]
      _ ≤ 1 * (q ^ (-(m : ℤ)) * M_sup) := mul_le_mul_of_nonneg_right hsum_A_le1 (by positivity)
      _ = q ^ (-(m : ℤ)) * M_sup := one_mul _
  have h1_le_inv : (1 : ℝ) ≤ (q ^ m)⁻¹ := (one_le_inv₀ (pow_pos hq_pos m)).mpr (pow_le_one₀ (le_of_lt hq_pos) hq_le1)
  have hM_le_inv : M_sup ≤ (q ^ m)⁻¹ * M_sup := by nlinarith [h1_le_inv, hM_nn]
  have hzm : q ^ (-(m : ℤ)) = (q ^ m)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [hzm] at hsec_tot
  dsimp only [q] at hM_le_inv hsec_tot ⊢
  linarith [htrunc_le_box, hE_split, hfirst_m, hsec_tot, hM_le_inv]

/-- **Sub-Gaussian Maximal Deviation Tail on `syrTupleLaw m`**:
Combining `syrTupleLaw_etemadi_maximal` with `syrSumLaw_two_sided_chernoff_dk`:
for every `m ≥ 1` and every `Λ > 0`,
`syrTupleLaw m (∃ j ≤ m, |2 j - (u.take j).sum| ≥ Λ) ≤ 12 * exp(-min(Λ^2 / (108 m), Λ / 18))`! -/
theorem syrTupleLaw_max_dev_tail {m : ℕ} (hm : 1 ≤ m) {Λ : ℝ} (hΛ : 0 < Λ) :
    syrTupleLaw m (fun u => ∃ j ≤ m, Λ ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|) ≤
      12 * Real.exp (-min (Λ ^ 2 / (108 * (m : ℝ))) (Λ / 18)) := by
  have he := syrTupleLaw_etemadi_maximal hm (lam := Λ / 3) (by positivity)
  rw [show 3 * (Λ / 3) = Λ by ring] at he
  have hsup_le : (Finset.Icc 1 m).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
        (fun j => syrSumLaw j (fun S => Λ / 3 ≤ |(S : ℝ) - 2 * (j : ℝ)|)) ≤
      4 * Real.exp (-min (Λ ^ 2 / (108 * (m : ℝ))) (Λ / 18)) := by
    refine Finset.sup'_le _ _ fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hch := syrSumLaw_two_sided_chernoff_dk hj1 (lam := Λ / 3) (by positivity)
    have h1 : Λ ^ 2 / (108 * (m : ℝ)) ≤ (Λ / 3) ^ 2 / (12 * (j : ℝ)) := by
      have hrew : (Λ / 3) ^ 2 / (12 * (j : ℝ)) = Λ ^ 2 / (108 * (j : ℝ)) := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_left (sq_nonneg Λ) (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjm) (by norm_num))
    have h2 : min (Λ ^ 2 / (108 * (m : ℝ))) (Λ / 18) ≤ (Λ / 3) ^ 2 / (12 * (j : ℝ)) :=
      le_trans (min_le_left _ _) h1
    have h3 : min (Λ ^ 2 / (108 * (m : ℝ))) (Λ / 18) ≤ (Λ / 3) / 6 := by
      rw [show (Λ / 3) / 6 = Λ / 18 by ring]; exact min_le_right _ _
    have he1 := Real.exp_le_exp.mpr (neg_le_neg h2)
    have he2 := Real.exp_le_exp.mpr (neg_le_neg h3)
    linarith
  linarith

end TupleBaseCRTAndEtemadi


/-! ### Section 3: Tier 2 `K`-Uniform Exponential Tightness & Diffusive-Scale Uniform FLLN Envelope -/

section Tier2TightnessAndDiffusiveFLLN

open scoped Classical

private theorem exp_neg_le_pow_div_dk {x : ℝ} (hx : 0 < x) {A : ℕ} (hA : 1 ≤ A) :
    Real.exp (-x) ≤ ((A : ℝ) / x) ^ A := by
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have h1 : x / (A : ℝ) ≤ Real.exp (x / (A : ℝ)) := by
    linarith [Real.add_one_le_exp (x / (A : ℝ))]
  have hpow : (x / (A : ℝ)) ^ A ≤ Real.exp x := by
    calc (x / (A : ℝ)) ^ A ≤ (Real.exp (x / (A : ℝ))) ^ A := pow_le_pow_left₀ (by positivity) h1 A
      _ = Real.exp ((A : ℝ) * (x / (A : ℝ))) := (Real.exp_nat_mul _ A).symm
      _ = Real.exp x := by congr 1; field_simp [ne_of_gt hApos]
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos x)]
  have hinv : ((A : ℝ) / x) ^ A * (x / (A : ℝ)) ^ A = 1 := by
    rw [← mul_pow, show ((A : ℝ) / x) * (x / (A : ℝ)) = 1 by field_simp [ne_of_gt hx, ne_of_gt hApos], one_pow]
  calc (1 : ℝ) = ((A : ℝ) / x) ^ A * (x / (A : ℝ)) ^ A := hinv.symm
    _ ≤ ((A : ℝ) / x) ^ A * Real.exp x := mul_le_mul_of_nonneg_left hpow (by positivity)

private theorem syrSumExp_const_dk (m : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    syrSumExp m (fun _ => c) = c := by
  have hone : syrSumExp m (fun _ => (1 : ℝ)) = 1 := by
    have h := syrSumExp_indicator m (fun _ => True)
    have h2 : syrSumExp m (fun _ => (1 : ℝ)) = syrSumLaw m (fun _ => True) := by
      convert h using 2; funext _; simp
    rw [h2, syrSumLaw_true]
  have h1 : (fun _ : ℕ => c) = fun _ : ℕ => c * (1 : ℝ) := by funext _; ring
  rw [h1, syrSumExp_mul_const_dk m hc0 hc1 (fun _ => zero_le_one) (fun _ => le_rfl), hone, mul_one]

private theorem syracuseVals_drop_add_dk : ∀ (a d N : ℕ),
    (syracuseVals (a + d) N).drop a = syracuseVals d (syracuseIter a N)
  | 0, d, N => by simp [syracuseIter_zero]
  | a + 1, d, N => by
      have hcons : ∀ (k n : ℕ), syracuseVals (k + 1) n = syracuseVal n :: syracuseVals k (syracuseStep n) := by
        intro k n; rfl
      rw [show a + 1 + d = (a + d) + 1 by omega, hcons (a + d) N, List.drop_succ_cons,
        syracuseVals_drop_add_dk a d (syracuseStep N)]
      rfl

private theorem probOddIcc_le_of_dyadic_dk {X K_sh : ℕ} (hX : 1 ≤ X) {E : ℕ → Prop}
    {B : ℝ} (hB0 : 0 ≤ B)
    (hshells : ∀ k < K_sh, probDyadicOddMod3 (X / 2 ^ k) 0 0 E ≤ B) :
    probOddIcc X E ≤ B + ((oddIcc (X / 2 ^ K_sh)).card : ℝ) / ((oddIcc X).card : ℝ) := by
  have hcard_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
    rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
  have hsub_tot : (oddIcc X).filter E ⊆
      oddIcc (X / 2 ^ K_sh) ∪ (Finset.range K_sh).biUnion (fun k => (dyadicOddMod3 (X / 2 ^ k) 0 0).filter E) := by
    intro N hN
    rcases Finset.mem_filter.mp hN with ⟨hNI, hE⟩
    rcases Finset.mem_filter.mp hNI with ⟨hIcc, hodd⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨hN1, hNX⟩
    by_cases hsmall : N ≤ X / 2 ^ K_sh
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hN1, hsmall⟩, hodd⟩)
    · push Not at hsmall
      apply Finset.mem_union_right
      have hex : ∃ k : ℕ, k < K_sh ∧ X / 2 ^ (k + 1) < N ∧ N ≤ X / 2 ^ k := by
        have hfind : ∃ k : ℕ, k ≤ K_sh ∧ X / 2 ^ k < N := ⟨K_sh, le_rfl, hsmall⟩
        set k₁ := Nat.find hfind
        have hk₁ : k₁ ≤ K_sh ∧ X / 2 ^ k₁ < N := Nat.find_spec hfind
        have hk₁_pos : 0 < k₁ := by
          by_contra h0; have hk0 : k₁ = 0 := by omega
          have hlt := hk₁.2; rw [hk0, pow_zero, Nat.div_one] at hlt; omega
        refine ⟨k₁ - 1, by omega, by rw [Nat.sub_add_cancel hk₁_pos]; exact hk₁.2, ?_⟩
        by_contra hgt; push Not at hgt
        exact Nat.find_min hfind (show k₁ - 1 < k₁ by omega) ⟨by omega, hgt⟩
      rcases hex with ⟨k, hk, hlo, hhi⟩
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, Finset.mem_filter.mpr ⟨?_, hE⟩⟩
      have hZ0 : (N : ZMod (3 ^ 0)) = 0 := by
        have hsub : Subsingleton (ZMod (3 ^ 0)) := by rw [pow_zero]; infer_instance
        exact @Subsingleton.elim _ hsub _ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hhi⟩, hodd, hZ0⟩
      rwa [Nat.div_div_eq_div_mul, ← pow_succ]
  have hcard_le : (((oddIcc X).filter E).card : ℝ) ≤
      ((oddIcc (X / 2 ^ K_sh)).card : ℝ) +
        ∑ k ∈ Finset.range K_sh, (((dyadicOddMod3 (X / 2 ^ k) 0 0).filter E).card : ℝ) := by
    have hnat : ((oddIcc X).filter E).card ≤
        (oddIcc (X / 2 ^ K_sh)).card +
          ∑ k ∈ Finset.range K_sh, ((dyadicOddMod3 (X / 2 ^ k) 0 0).filter E).card :=
      le_trans (Finset.card_le_card hsub_tot)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hR : (((oddIcc X).filter E).card : ℝ) ≤
        (((oddIcc (X / 2 ^ K_sh)).card +
          ∑ k ∈ Finset.range K_sh, ((dyadicOddMod3 (X / 2 ^ k) 0 0).filter E).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    rwa [Nat.cast_add, Nat.cast_sum] at hR
  have hshell_term : ∀ k ∈ Finset.range K_sh,
      (((dyadicOddMod3 (X / 2 ^ k) 0 0).filter E).card : ℝ) ≤
        B * ((dyadicOddMod3 (X / 2 ^ k) 0 0).card : ℝ) := by
    intro k hk
    have hbk := hshells k (Finset.mem_range.mp hk)
    by_cases hc0 : (dyadicOddMod3 (X / 2 ^ k) 0 0).card = 0
    · have hempty : dyadicOddMod3 (X / 2 ^ k) 0 0 = ∅ := Finset.card_eq_zero.mp hc0
      rw [hempty]; simp
    · have hpos : (0 : ℝ) < ((dyadicOddMod3 (X / 2 ^ k) 0 0).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
      unfold probDyadicOddMod3 at hbk
      have hbk' : (((dyadicOddMod3 (X / 2 ^ k) 0 0).filter E).card : ℝ) /
          ((dyadicOddMod3 (X / 2 ^ k) 0 0).card : ℝ) ≤ B := by
        convert hbk using 1
      exact (div_le_iff₀ hpos).mp hbk'
  have hsum_shells_le : ∑ k ∈ Finset.range K_sh, ((dyadicOddMod3 (X / 2 ^ k) 0 0).card : ℝ) ≤ ((oddIcc X).card : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (Finset.range K_sh : Set ℕ) (fun k => dyadicOddMod3 (X / 2 ^ k) 0 0) := by
      intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro N h1 h2
      have hb1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1
      have hb2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : X / 2 ^ k₂ ≤ (X / 2 ^ k₁) / 2 := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
          exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hlt) (by positivity)
        omega
      · have hle : X / 2 ^ k₁ ≤ (X / 2 ^ k₂) / 2 := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
          exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hgt) (by positivity)
        omega
    have hsub_odd : (Finset.range K_sh).biUnion (fun k => dyadicOddMod3 (X / 2 ^ k) 0 0) ⊆ oddIcc X := by
      intro N hN; rcases Finset.mem_biUnion.mp hN with ⟨k, _, hNk⟩
      rcases Finset.mem_filter.mp hNk with ⟨hIoc, hodd, _⟩
      rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_trans hhi (Nat.div_le_self X (2 ^ k))⟩, hodd⟩
    have hnat : ∑ k ∈ Finset.range K_sh, (dyadicOddMod3 (X / 2 ^ k) 0 0).card ≤ (oddIcc X).card := by
      rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_card hsub_odd
    rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hnat
  have hsum_bd : ∑ k ∈ Finset.range K_sh, (((dyadicOddMod3 (X / 2 ^ k) 0 0).filter E).card : ℝ) ≤
      B * ((oddIcc X).card : ℝ) := by
    calc _ ≤ ∑ k ∈ Finset.range K_sh, B * ((dyadicOddMod3 (X / 2 ^ k) 0 0).card : ℝ) := Finset.sum_le_sum hshell_term
      _ = B * ∑ k ∈ Finset.range K_sh, ((dyadicOddMod3 (X / 2 ^ k) 0 0).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ B * ((oddIcc X).card : ℝ) := mul_le_mul_of_nonneg_left hsum_shells_le hB0
  unfold probOddIcc
  have hfilt_eq : (((oddIcc X).filter E).card : ℝ) ≤
      B * ((oddIcc X).card : ℝ) + ((oddIcc (X / 2 ^ K_sh)).card : ℝ) := by linarith
  have hdiv := div_le_div_of_nonneg_right hfilt_eq (le_of_lt hcard_pos)
  rw [add_div, mul_div_cancel_right₀ B (ne_of_gt hcard_pos)] at hdiv
  convert hdiv using 1

private theorem oddIcc_core_ratio_le_pow_dk {X K_sh A : ℕ} {η : ℝ}
    (hX : 2 ≤ X) (hη4 : η ≤ 1 / 4) (hL400 : 400 ≤ Real.log (X : ℝ))
    (hKsh_ge : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (K_sh : ℝ) * Real.log 2)
    (hKsh_le : (K_sh : ℝ) * Real.log 2 + 2 ≤ η * Real.log (X : ℝ)) :
    ((oddIcc (X / 2 ^ K_sh)).card : ℝ) / ((oddIcc X).card : ℝ) ≤ 4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set L : ℝ := Real.log (X : ℝ)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := by linarith
  rw [oddIcc_card_eq, oddIcc_card_eq]
  have h2K_ge : L ^ (A : ℝ) ≤ ((2 ^ K_sh : ℕ) : ℝ) := by
    have h2pow : ((2 ^ K_sh : ℕ) : ℝ) = Real.exp ((K_sh : ℝ) * Real.log 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2pow, Real.rpow_def_of_pos hL_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hX_ge_4_2K : 4 * ((2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) := by
    have h2K_le : ((2 ^ K_sh : ℕ) : ℝ) ≤ Real.exp (η * L - 2) := by
      have h2pow : ((2 ^ K_sh : ℕ) : ℝ) = Real.exp ((K_sh : ℝ) * Real.log 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2pow]; exact Real.exp_le_exp.mpr (by linarith)
    have h4 : (4 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]
    have h1 : 4 * Real.exp (η * L - 2) ≤ Real.exp L := by
      calc 4 * Real.exp (η * L - 2)
          ≤ Real.exp 200 * Real.exp (η * L - 2) := mul_le_mul_of_nonneg_right h4 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (200 + (η * L - 2)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.exp_log hX_pos] at h1; linarith
  have hnum_le : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
    have hdiv : ((X / 2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X (2 ^ K_sh)
    have h2 : 2 * (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ K_sh : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show 2 * ((X / 2 ^ K_sh + 1) / 2) ≤ X / 2 ^ K_sh + 1 by omega)
    have hge2 : (1 : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hden_ge : (X : ℝ) / 4 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
    have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show X ≤ 2 * ((X + 1) / 2) by omega)
    linarith
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < (((X + 1) / 2 : ℕ) : ℝ)), Real.rpow_neg (le_of_lt hL_pos), ← div_eq_mul_inv]
  calc (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ)
      ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := hnum_le
    _ ≤ (X : ℝ) / L ^ (A : ℝ) := div_le_div_of_nonneg_left (le_of_lt hX_pos) (Real.rpow_pos_of_pos hL_pos _) h2K_ge
    _ = (4 / L ^ (A : ℝ)) * ((X : ℝ) / 4) := by ring
    _ ≤ (4 / L ^ (A : ℝ)) * (((X + 1) / 2 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hden_ge (by positivity)

private theorem ksh_pow_log_le_eta_dk {A : ℕ} (hA : 1 ≤ A) {L η : ℝ} (hL400 : 400 ≤ L) (hη0 : 0 < η)
    (hL_η : (16 * (A : ℝ) / η) ^ (4 : ℕ) ≤ L) :
    ((⌊(A : ℝ) * Real.log L / Real.log 2⌋₊ + 1 : ℕ) : ℝ) * Real.log 2 + 2 ≤ η * L := by
  have hLpos : 0 < L := by linarith
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hlogL : Real.log L ≤ 4 * L ^ ((1 / 4 : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos (1 / 4 : ℝ))
    rw [Real.log_rpow hLpos] at h1; linarith
  have hq : 16 * (A : ℝ) / η ≤ L ^ ((1 / 4 : ℝ)) := by
    have h := Real.rpow_le_rpow (by positivity) hL_η (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h; norm_num at h; exact h
  have h16A : 16 * (A : ℝ) ≤ η * L ^ ((1 / 4 : ℝ)) := by have := (div_le_iff₀ hη0).mp hq; linarith
  have hhalf : L ^ ((1 / 4 : ℝ)) * L ^ ((1 / 4 : ℝ)) ≤ L := by
    rw [← Real.rpow_add hLpos]
    calc L ^ ((1 / 4 : ℝ) + 1 / 4) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = L := Real.rpow_one L
  have hAlogL_η : (A : ℝ) * Real.log L ≤ (η / 4) * L := by
    have h1 : 4 * (A : ℝ) * L ^ ((1 / 4 : ℝ)) ≤ (η / 4) * L ^ ((1 / 4 : ℝ)) * L ^ ((1 / 4 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right h16A (show 0 ≤ L ^ ((1 / 4 : ℝ)) by positivity); linarith
    have h2 := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ η / 4 by positivity)
    have h3 : (A : ℝ) * Real.log L ≤ 4 * (A : ℝ) * L ^ ((1 / 4 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlogL (le_of_lt hApos); linarith
    linarith
  have hK_fl : (⌊(A : ℝ) * Real.log L / Real.log 2⌋₊ : ℝ) * Real.log 2 ≤ (A : ℝ) * Real.log L := by
    have hnn : 0 ≤ (A : ℝ) * Real.log L / Real.log 2 :=
      div_nonneg (mul_nonneg (le_of_lt hApos) (Real.log_nonneg (show (1 : ℝ) ≤ L by linarith))) (le_of_lt log_two_pos_dk)
    have := mul_le_mul_of_nonneg_right (Nat.floor_le hnn) (le_of_lt log_two_pos_dk)
    rwa [div_mul_cancel₀ _ (ne_of_gt log_two_pos_dk)] at this
  have hηL_16 : 16 ≤ η * L := by
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have hle1 : L ^ ((1 / 4 : ℝ)) ≤ L := by
      calc L ^ ((1 / 4 : ℝ)) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = L := Real.rpow_one L
    have := mul_le_mul_of_nonneg_left hle1 (le_of_lt hη0); nlinarith
  push_cast; linarith [log_two_lt_one_dk]

/-- Deterministic 3× sliding-window reduction: if any two times `i, j ≤ ⌊c L⌋₊` within
`⌊(c / K) L⌋₊` steps differ by `≥ η` in normalized walk height, then at least one of the `K`
grid cells `[m_{r-1}, m_r]` (`m_r := ⌊(r c / K) L⌋₊`) has a maximal internal deviation `≥ η / 3`. -/
private theorem syr_modulus_cell_reduction_dk {c L η : ℝ} {K N : ℕ}
    (hc : 0 < c) (hL : 0 < L) (hK : 1 ≤ K) (hη : 0 < η) :
    let m_grid : ℕ → ℕ := fun r => ⌊((r : ℝ) * c / (K : ℝ)) * L⌋₊
    (∃ i j : ℕ, i ≤ ⌊c * L⌋₊ ∧ j ≤ ⌊c * L⌋₊ ∧
        Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K : ℝ)) * L⌋₊ ∧
        η ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * L) -
             (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * L)|) →
      ∃ r ∈ Finset.Icc 1 K, ∃ u ≤ m_grid r - m_grid (r - 1),
        (η / 3) * Real.sqrt (2 * L) ≤ |2 * (u : ℝ) - ((syracuseVals u (syracuseIter (m_grid (r - 1)) N)).sum : ℝ)| := by
  intro m_grid ⟨i, j, hi, hj, hdist, hdev⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hrt_pos : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
  set W : ℕ → ℝ := fun t => (2 * (t : ℝ) - ((syracuseVals t N).sum : ℝ)) / Real.sqrt (2 * L)
  have hm0 : m_grid 0 = 0 := by simp [m_grid]
  have hmK : m_grid K = ⌊c * L⌋₊ := by
    dsimp only [m_grid]; congr 1; rw [mul_div_cancel_left₀ _ (ne_of_gt hKpos)]
  have hm_mono : ∀ {a b : ℕ}, a ≤ b → m_grid a ≤ m_grid b := by
    intro a b hab; apply Nat.floor_mono
    have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (le_of_lt hc)) (le_of_lt hKpos)) (le_of_lt hL)
  have hm_step : ∀ r : ℕ, m_grid r + ⌊(c / (K : ℝ)) * L⌋₊ ≤ m_grid (r + 1) := by
    intro r
    have hnn1 : 0 ≤ ((r : ℝ) * c / (K : ℝ)) * L := by positivity
    have hnn2 : 0 ≤ (c / (K : ℝ)) * L := by positivity
    have hadd : ((r : ℝ) * c / (K : ℝ)) * L + (c / (K : ℝ)) * L = (((r + 1 : ℕ) : ℝ) * c / (K : ℝ)) * L := by
      push_cast; ring
    have hle : (m_grid r : ℝ) + (⌊(c / (K : ℝ)) * L⌋₊ : ℝ) ≤ (((r + 1 : ℕ) : ℝ) * c / (K : ℝ)) * L := by
      rw [← hadd]; exact add_le_add (Nat.floor_le hnn1) (Nat.floor_le hnn2)
    exact Nat.le_floor (by exact_mod_cast hle)
  -- Helper: converting `|W(m_{r-1} + u) - W(m_{r-1})| ≥ η / 3` into the shifted Syracuse valuation deviation!
  have hshift_W : ∀ (a u : ℕ), |W (a + u) - W a| =
      |2 * (u : ℝ) - ((syracuseVals u (syracuseIter a N)).sum : ℝ)| / Real.sqrt (2 * L) := by
    intro a u; dsimp only [W]
    rw [← sub_div, abs_div, abs_of_pos hrt_pos, syracuseVals_sum_add, Nat.cast_add, Nat.cast_add]
    congr 2; ring
  have hgoal_of_cell : ∀ (r : ℕ), r ∈ Finset.Icc 1 K → ∀ (t : ℕ), m_grid (r - 1) ≤ t → t ≤ m_grid r →
      η / 3 ≤ |W t - W (m_grid (r - 1))| →
      ∃ r' ∈ Finset.Icc 1 K, ∃ u ≤ m_grid r' - m_grid (r' - 1),
        (η / 3) * Real.sqrt (2 * L) ≤ |2 * (u : ℝ) - ((syracuseVals u (syracuseIter (m_grid (r' - 1)) N)).sum : ℝ)| := by
    intro r hr t hlo hhi hW
    refine ⟨r, hr, t - m_grid (r - 1), by omega, ?_⟩
    have ht_eq : m_grid (r - 1) + (t - m_grid (r - 1)) = t := by omega
    rw [← ht_eq, hshift_W] at hW
    exact (le_div_iff₀ hrt_pos).mp hW
  -- WLOG `i ≤ j` by symmetry of `|W i - W j|`!
  have hord : ∃ p q : ℕ, p ≤ q ∧ q ≤ m_grid K ∧ q - p ≤ ⌊(c / (K : ℝ)) * L⌋₊ ∧ η ≤ |W q - W p| := by
    by_cases hij : i ≤ j
    · refine ⟨i, j, hij, by rwa [hmK], ?_, by rwa [abs_sub_comm]⟩
      have : (i : ℤ) - (j : ℤ) = -((j - i : ℕ) : ℤ) := by omega
      rw [this, Int.natAbs_neg, Int.natAbs_natCast] at hdist; exact hdist
    · refine ⟨j, i, by omega, by rwa [hmK], ?_, hdev⟩
      have : (i : ℤ) - (j : ℤ) = ((i - j : ℕ) : ℤ) := by omega
      rw [this, Int.natAbs_natCast] at hdist; exact hdist
  rcases hord with ⟨p, q, hpq, hqK, hqp, hWpq⟩
  -- Choose the smallest `r ∈ Icc 1 K` such that `p ≤ m_grid r` (so `m_grid (r - 1) ≤ p ≤ m_grid r`)!
  have hex_r : ∃ r : ℕ, 1 ≤ r ∧ r ≤ K ∧ p ≤ m_grid r := ⟨K, hK, le_rfl, le_trans hpq hqK⟩
  let r₁ := Nat.find hex_r
  have hr₁ := Nat.find_spec hex_r
  have hp_lo : m_grid (r₁ - 1) ≤ p := by
    by_cases h1 : r₁ = 1
    · rw [h1]; simp [hm0]
    · by_contra hlt; push Not at hlt
      exact Nat.find_min hex_r (show r₁ - 1 < r₁ by omega) ⟨by omega, by omega, le_of_lt hlt⟩
  have hp_hi : p ≤ m_grid r₁ := hr₁.2.2
  have hr₁_mem : r₁ ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hr₁.1, hr₁.2.1⟩
  by_cases hq_in : q ≤ m_grid r₁
  · -- Both `p` and `q` lie in cell `r₁`!
    have htri : |W q - W p| ≤ |W q - W (m_grid (r₁ - 1))| + |W p - W (m_grid (r₁ - 1))| := by
      have h1 := abs_sub_le (W q) (W (m_grid (r₁ - 1))) (W p)
      rwa [abs_sub_comm (W (m_grid (r₁ - 1))) (W p)] at h1
    by_cases h1 : η / 3 ≤ |W q - W (m_grid (r₁ - 1))|
    · exact hgoal_of_cell r₁ hr₁_mem q (le_trans hp_lo hpq) hq_in h1
    · exact hgoal_of_cell r₁ hr₁_mem p hp_lo hp_hi (by linarith)
  · push Not at hq_in
    -- Since `q > m_grid r₁` and `q ≤ m_grid K`, we MUST have `r₁ < K`!
    have hr₁_lt : r₁ < K := by
      by_contra hge
      have hEq : r₁ = K := by omega
      rw [hEq] at hq_in; omega
    -- Check `q ≤ m_grid (r₁ + 1)`: if `p = m_grid r₁` then `q ≤ p + h = m_grid r₁ + h ≤ m_grid (r₁ + 1)`;
    -- if `p < m_grid r₁` then `q ≤ p + h < m_grid r₁ + h ≤ m_grid (r₁ + 1)`!
    have hq_next : q ≤ m_grid (r₁ + 1) := by
      have hs := hm_step r₁; omega
    have hr₂_mem : r₁ + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have htri : |W q - W p| ≤
        |W q - W (m_grid r₁)| + |W (m_grid r₁) - W (m_grid (r₁ - 1))| + |W p - W (m_grid (r₁ - 1))| := by
      have h1 := abs_sub_le (W q) (W (m_grid r₁)) (W p)
      have h2 := abs_sub_le (W (m_grid r₁)) (W (m_grid (r₁ - 1))) (W p)
      rw [abs_sub_comm (W (m_grid (r₁ - 1))) (W p)] at h2
      linarith
    by_cases h1 : η / 3 ≤ |W q - W (m_grid r₁)|
    · exact hgoal_of_cell (r₁ + 1) hr₂_mem q (le_of_lt hq_in) hq_next (by simpa using h1)
    · by_cases h2 : η / 3 ≤ |W (m_grid r₁) - W (m_grid (r₁ - 1))|
      · exact hgoal_of_cell r₁ hr₁_mem (m_grid r₁) (hm_mono (by omega)) le_rfl h2
      · exact hgoal_of_cell r₁ hr₁_mem p hp_lo hp_hi (by linarith)

private theorem syr_cell_slack_dk {c ε_c η_sh D_A L Lk : ℝ} {a d : ℕ}
    (hεc_def : ε_c = 1 - c * Real.log (4 / 3 : ℝ)) (hεc_pos : 0 < ε_c) (hεc_lt1 : ε_c < 1)
    (hη_leε : η_sh ≤ ε_c / 8) (hη_le10 : η_sh ≤ 1 / 10) (hDA_pos : 0 < D_A)
    (hL4 : 4 ≤ L) (hL_DA : (16 * D_A / ε_c) ^ (4 : ℕ) ≤ L)
    (hLk_lo : (1 - η_sh) * L ≤ Lk) (hLk_hi : Lk ≤ L) (hLk_ge900 : 900 ≤ Lk)
    (had_le : (a : ℝ) + (d : ℝ) ≤ c * L) :
    (ε_c / 2) * Lk + D_A * Real.sqrt (Lk * Real.log Lk) ≤ Lk - (a : ℝ) * Real.log (4 / 3 : ℝ) := by
  have hL_pos : 0 < L := by linarith only [hL4]
  have hLk_pos : 0 < Lk := by linarith only [hLk_ge900]
  have hL_le_Lk : L ≤ (10 / 9 : ℝ) * Lk := by nlinarith only [hLk_lo, hη_le10, hL_pos]
  have ha_le : (a : ℝ) * Real.log (4 / 3 : ℝ) ≤ (1 - (3 / 4 : ℝ) * ε_c) * Lk := by
    have ha_cL : (a : ℝ) ≤ c * L := by linarith only [had_le, Nat.cast_nonneg (α := ℝ) d]
    have h1 : (a : ℝ) * Real.log (4 / 3 : ℝ) ≤ (1 - ε_c) * L := by
      have hmul := mul_le_mul_of_nonneg_right ha_cL (le_of_lt log_four_thirds_pos_dk)
      have hrew : c * L * Real.log (4 / 3 : ℝ) = (1 - ε_c) * L := by rw [hεc_def]; ring
      linarith only [hmul, hrew]
    have h2 : (1 - ε_c) ≤ (1 - (3 / 4 : ℝ) * ε_c) * (1 - η_sh) := by
      have hsq : (1 - (3 / 4 : ℝ) * ε_c) * (1 - ε_c / 8) = 1 - (7 / 8 : ℝ) * ε_c + (3 / 32 : ℝ) * ε_c ^ 2 := by ring
      have hmono_η : (1 - (3 / 4 : ℝ) * ε_c) * (1 - ε_c / 8) ≤ (1 - (3 / 4 : ℝ) * ε_c) * (1 - η_sh) :=
        mul_le_mul_of_nonneg_left (by linarith only [hη_leε]) (by linarith only [hεc_lt1])
      nlinarith only [hsq, hmono_η, hεc_pos, sq_nonneg ε_c]
    have h3 : (1 - ε_c) * L ≤ (1 - (3 / 4 : ℝ) * ε_c) * ((1 - η_sh) * L) := by
      have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hL_pos)
      linarith only [hmul]
    have h4 := mul_le_mul_of_nonneg_left hLk_lo (show 0 ≤ 1 - (3 / 4 : ℝ) * ε_c by linarith only [hεc_lt1])
    linarith only [h1, h3, h4]
  have hDA_le : D_A * Real.sqrt (Lk * Real.log Lk) ≤ (ε_c / 4) * Lk := by
    have hrt_mono : Real.sqrt (Lk * Real.log Lk) ≤ Real.sqrt (L * Real.log L) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul hLk_hi (Real.log_le_log hLk_pos hLk_hi) (Real.log_nonneg (by linarith only [hLk_ge900])) (le_of_lt hL_pos)
    have hrt_le := sqrt_mul_log_le_two_rpow_dk hL4
    have hq : 16 * D_A / ε_c ≤ L ^ ((1 / 4 : ℝ)) := by
      have h := Real.rpow_le_rpow (by positivity) hL_DA (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h; norm_num at h; exact h
    have h16 : 16 * D_A ≤ ε_c * L ^ ((1 / 4 : ℝ)) := by have := (div_le_iff₀ hεc_pos).mp hq; linarith only [this]
    have hmul : 16 * D_A * L ^ ((3 / 4 : ℝ)) ≤ ε_c * L := by
      have h1 := mul_le_mul_of_nonneg_right h16 (show 0 ≤ L ^ ((3 / 4 : ℝ)) by positivity)
      have hrew : ε_c * L ^ ((1 / 4 : ℝ)) * L ^ ((3 / 4 : ℝ)) = ε_c * L := by
        rw [mul_assoc, ← Real.rpow_add hL_pos]; norm_num
      linarith only [h1, hrew]
    have hD_L : D_A * (2 * L ^ ((3 / 4 : ℝ))) ≤ (ε_c / 8) * L := by linarith only [hmul]
    have hD_Lk := mul_le_mul_of_nonneg_left (le_trans hrt_mono hrt_le) (le_of_lt hDA_pos)
    have hLk_8 : (ε_c / 8) * L ≤ (ε_c / 4) * Lk := by nlinarith only [hL_le_Lk, hεc_pos, hLk_pos]
    linarith only [hD_Lk, hD_L, hLk_8]
  linarith only [ha_le, hDA_le]

/-- Universal per-cell oscillation bound on a single dyadic shell `X_k` (splitting early cells via
direct `tv_tuple_base_dyadicOddMod3` + `syrTupleLaw_drop_eq` vs later cells via `K`-independent
`dynamic_pushforward_transfer_general` at `ρ₀ := min ((2 / 5) * tvBeta) (1 / (12 * Real.log 2))`). -/
private theorem syr_single_cell_osc_dyadic_dk {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    (A : ℕ) (hA : 1 ≤ A) :
    let ε_c : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
    let η_sh : ℝ := min (ε_c / 8) (1 / 10 : ℝ)
    ∃ (L_thr C_cell : ℝ), 400 ≤ L_thr ∧ 0 < C_cell ∧
      ∀ {X Xk a d : ℕ} {Λ : ℝ},
        L_thr ≤ Real.log (X : ℝ) →
        (1 - η_sh) * Real.log (X : ℝ) ≤ Real.log (Xk : ℝ) →
        Real.log (Xk : ℝ) ≤ Real.log (X : ℝ) →
        (a : ℝ) + (d : ℝ) ≤ c * Real.log (X : ℝ) →
        (d : ℝ) ≤ (2 / 25 : ℝ) * (ε_c / Real.log 2) * Real.log (X : ℝ) →
        0 < Λ →
        probDyadicOddMod3 Xk 0 0
            (fun N => ∃ u ≤ d, Λ ≤ |2 * (u : ℝ) - ((syracuseVals u (syracuseIter a N)).sum : ℝ)|) ≤
          (if d = 0 then 0 else 12 * Real.exp (-min (Λ ^ 2 / (108 * (d : ℝ))) (Λ / 18))) +
            C_cell * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  intro ε_c η_sh
  have hεc_pos : 0 < ε_c := by dsimp only [ε_c]; have := (lt_div_iff₀ log_four_thirds_pos_dk).mp hc1; linarith
  have hεc_lt1 : ε_c < 1 := by dsimp only [ε_c]; have := mul_pos hc0 log_four_thirds_pos_dk; linarith
  have hη_pos : 0 < η_sh := lt_min (by positivity) (by norm_num)
  have hη_le10 : η_sh ≤ 1 / 10 := min_le_right _ _
  have hη_leε : η_sh ≤ ε_c / 8 := min_le_left _ _
  set ρ₀ : ℝ := min ((2 / 5 : ℝ) * tvBeta) (1 / (12 * Real.log 2))
  have hρ₀_pos : 0 < ρ₀ := lt_min (mul_pos (by norm_num) (by linarith [tvBeta_bounds_dk.1]))
    (div_pos one_pos (mul_pos (by norm_num) log_two_pos_dk))
  have hρ₀_le : ρ₀ ≤ (2 / 5 : ℝ) * tvBeta := min_le_left _ _
  have hρ₀_le12 : ρ₀ ≤ 1 / (12 * Real.log 2) := min_le_right _ _
  obtain ⟨D_A, L_0, C_dyn, hDA_pos, hL0_400, hCdyn_pos, htrans⟩ :=
    dynamic_pushforward_transfer_general A hA hρ₀_pos hρ₀_le
  set L_thr : ℝ := max (max 1000 (4 * L_0 / ε_c))
    (max (200 / ε_c) ((16 * D_A / ε_c) ^ (4 : ℕ)))
  have hLthr_ge : 400 ≤ L_thr := le_trans (by norm_num : (400 : ℝ) ≤ 1000)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  set C_cell : ℝ := C_dyn * (20 / (9 * ε_c)) ^ A + 34 * (2000 * (A : ℝ) / (9 * ε_c)) ^ A
  have hCcell_pos : 0 < C_cell := by positivity
  refine ⟨L_thr, C_cell, hLthr_ge, hCcell_pos, fun {X Xk a d Λ} hLthr hLk_lo hLk_hi had_le hd_le hΛ => ?_⟩
  set L : ℝ := Real.log (X : ℝ)
  set Lk : ℝ := Real.log (Xk : ℝ)
  have hL1000 : 1000 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hLthr)
  have hL_L0 : 4 * L_0 / ε_c ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hLthr)
  have hL_200 : 200 / ε_c ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hLthr)
  have hL_DA : (16 * D_A / ε_c) ^ (4 : ℕ) ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLthr)
  have hL_pos : 0 < L := by linarith only [hL1000]
  have hLk_ge900 : 900 ≤ Lk := by nlinarith only [hL1000, hLk_lo, hη_le10]
  have hLk_pos : 0 < Lk := by linarith only [hLk_ge900]
  have hXk_pos : (0 : ℝ) < (Xk : ℝ) := by
    by_contra hle; push Not at hle
    have hXk0 : Xk = 0 := by
      rcases Nat.eq_zero_or_pos Xk with rfl | hp
      · rfl
      · exfalso; have : (0 : ℝ) < (Xk : ℝ) := Nat.cast_pos.mpr hp; linarith only [this, hle]
    subst hXk0; simp [Lk] at hLk_ge900; linarith only [hLk_ge900]
  by_cases hd0 : d = 0
  · subst hd0; simp only [↓reduceIte, zero_add]
    have hzero : probDyadicOddMod3 Xk 0 0
        (fun N => ∃ u : ℕ, u ≤ 0 ∧ Λ ≤ |2 * (u : ℝ) - ((syracuseVals u (syracuseIter a N)).sum : ℝ)|) = 0 := by
      trans probDyadicOddMod3 Xk 0 0 (fun _ => False)
      · apply probDyadicOddMod3_congr; intro N _; constructor
        · rintro ⟨u, hu, hdev⟩
          have hu0 : u = 0 := by omega
          subst hu0; simp [syracuseVals] at hdev; linarith only [hdev, hΛ]
        · intro hf; exact False.elim hf
      · unfold probDyadicOddMod3; simp
    rw [hzero]; positivity
  · simp only [hd0, ↓reduceIte]
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    let P_cell : List ℕ → Prop := fun v => ∃ u ≤ d, Λ ≤ |2 * (u : ℝ) - ((v.take u).sum : ℝ)|
    have htail_P : syrTupleLaw d P_cell ≤ 12 * Real.exp (-min (Λ ^ 2 / (108 * (d : ℝ))) (Λ / 18)) :=
      syrTupleLaw_max_dev_tail hd1 hΛ
    have hcongr_ev : probDyadicOddMod3 Xk 0 0
          (fun N => ∃ u ≤ d, Λ ≤ |2 * (u : ℝ) - ((syracuseVals u (syracuseIter a N)).sum : ℝ)|) =
        probDyadicOddMod3 Xk 0 0 (fun N => P_cell (syracuseVals d (syracuseIter a N))) := by
      apply probDyadicOddMod3_congr; intro N _
      have htk : ∀ {u d' M : ℕ}, u ≤ d' → (syracuseVals d' M).take u = syracuseVals u M := by
        intro u; induction u with
        | zero => intro _ _ _; simp [syracuseVals]
        | succ u ih =>
            intro d' M hud
            have hcons : ∀ (k n : ℕ), syracuseVals (k + 1) n = syracuseVal n :: syracuseVals k (syracuseStep n) := fun _ _ => rfl
            have hd_eq : d' = (d' - 1) + 1 := by omega
            rw [hd_eq, hcons (d' - 1) M, hcons u M, List.take_succ_cons, ih (by omega)]
      dsimp only [P_cell]; constructor
      · rintro ⟨u, hud, hdev⟩; exact ⟨u, hud, by rwa [htk hud]⟩
      · rintro ⟨u, hud, hdev⟩; exact ⟨u, hud, by rwa [htk hud] at hdev⟩
    rw [hcongr_ev]
    have hexp_pow : ∀ {M_cur : ℝ}, (9 / 20 : ℝ) * ε_c * L ≤ M_cur →
        34 * Real.exp (-(1 / 100 : ℝ) * M_cur) ≤ 34 * (2000 * (A : ℝ) / (9 * ε_c)) ^ A * L ^ (-(A : ℝ)) := by
      intro M_cur hM
      have hM_pos : 0 < (1 / 100 : ℝ) * M_cur := by nlinarith only [hM, hεc_pos, hL_pos]
      have h1 := exp_neg_le_pow_div_dk hM_pos hA
      have h2 : (A : ℝ) / ((1 / 100 : ℝ) * M_cur) ≤ (2000 * (A : ℝ) / (9 * ε_c)) / L := by
        have hrew : (2000 * (A : ℝ) / (9 * ε_c)) / L = (A : ℝ) / ((1 / 100 : ℝ) * ((9 / 20 : ℝ) * ε_c * L)) := by
          field_simp [ne_of_gt hεc_pos, ne_of_gt hL_pos]; ring
        rw [hrew]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg A) (by positivity) (by nlinarith only [hM])
      have hpow : ((A : ℝ) / ((1 / 100 : ℝ) * M_cur)) ^ A ≤ (2000 * (A : ℝ) / (9 * ε_c)) ^ A * L ^ (-(A : ℝ)) := by
        calc ((A : ℝ) / ((1 / 100 : ℝ) * M_cur)) ^ A
            ≤ ((2000 * (A : ℝ) / (9 * ε_c)) / L) ^ A := pow_le_pow_left₀ (by positivity) h2 A
          _ = (2000 * (A : ℝ) / (9 * ε_c)) ^ A / L ^ A := div_pow _ _ A
          _ = (2000 * (A : ℝ) / (9 * ε_c)) ^ A * L ^ (-(A : ℝ)) := by
              rw [Real.rpow_neg (le_of_lt hL_pos), Real.rpow_natCast, div_eq_mul_inv]
      have hneg : -(1 / 100 : ℝ) * M_cur = -((1 / 100 : ℝ) * M_cur) := by ring
      rw [hneg]
      calc 34 * Real.exp (-((1 / 100 : ℝ) * M_cur))
          ≤ 34 * ((2000 * (A : ℝ) / (9 * ε_c)) ^ A * L ^ (-(A : ℝ))) :=
            mul_le_mul_of_nonneg_left (le_trans h1 hpow) (by norm_num)
        _ = 34 * (2000 * (A : ℝ) / (9 * ε_c)) ^ A * L ^ (-(A : ℝ)) := by ring
    by_cases hearly : a + d ≤ ⌊(1 / 5 : ℝ) * Lk / Real.log 2⌋₊
    · have hdrop_ev : probDyadicOddMod3 Xk 0 0 (fun N => P_cell (syracuseVals d (syracuseIter a N))) =
          probDyadicOddMod3 Xk 0 0 (fun N => P_cell ((syracuseVals (a + d) N).drop a)) := by
        apply probDyadicOddMod3_congr; intro N _; rw [syracuseVals_drop_add_dk]
      rw [hdrop_ev]
      have htv := tv_tuple_base_dyadicOddMod3 (Y := Xk) (m := a + d) (m' := 0) (by linarith only [hLk_ge900]) hearly (Nat.zero_le _) 0
        (fun u => P_cell (u.drop a))
      rw [syrTupleLaw_drop_eq a d P_cell] at htv
      have hpow_eq : (Xk : ℝ) ^ (-(1 / 100 : ℝ)) = Real.exp (-(1 / 100 : ℝ) * Lk) := by
        rw [Real.rpow_def_of_pos hXk_pos]; congr 1; dsimp only [Lk]; ring
      rw [hpow_eq] at htv
      have h910 : (9 / 10 : ℝ) * L ≤ Lk := by nlinarith only [hLk_lo, hη_le10, hL_pos]
      have hLk_ge_M : (9 / 20 : ℝ) * ε_c * L ≤ Lk := by nlinarith only [h910, hεc_lt1, hL_pos]
      have h34 := hexp_pow hLk_ge_M
      have hC_ge : 34 * (2000 * (A : ℝ) / (9 * ε_c)) ^ A * L ^ (-(A : ℝ)) ≤ C_cell * L ^ (-(A : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (le_of_lt hL_pos) _)
        dsimp only [C_cell]; linarith only [show 0 ≤ C_dyn * (20 / (9 * ε_c)) ^ A by positivity]
      linarith only [(abs_le.mp htv).2, htail_P, h34, hC_ge]
    · push Not at hearly
      set L_cur : ℝ := (ε_c / 2) * Lk
      have h910 : (9 / 10 : ℝ) * L ≤ Lk := by nlinarith only [hLk_lo, hη_le10, hL_pos]
      have hLcur_ge_M : (9 / 20 : ℝ) * ε_c * L ≤ L_cur := by
        dsimp only [L_cur]; nlinarith only [h910, hεc_pos]
      have hLcur_ge_L0 : L_0 ≤ L_cur := by
        have h1 : 4 * L_0 ≤ ε_c * L := by have := (div_le_iff₀ hεc_pos).mp hL_L0; linarith only [this]
        nlinarith only [h1, hLcur_ge_M, hL0_400]
      have hL_le_Lk : L ≤ (10 / 9 : ℝ) * Lk := by nlinarith only [h910]
      have hd_le_Lcur : d ≤ ⌊(1 / 5 : ℝ) * L_cur / Real.log 2⌋₊ := by
        have hd_Lk : (d : ℝ) ≤ (4 / 45 : ℝ) * (ε_c / Real.log 2) * Lk := by
          have h1 : (2 / 25 : ℝ) * (ε_c / Real.log 2) * L ≤ (2 / 25 : ℝ) * (ε_c / Real.log 2) * ((10 / 9 : ℝ) * Lk) :=
            mul_le_mul_of_nonneg_left hL_le_Lk (by have := log_two_pos_dk; positivity)
          linarith only [hd_le, h1]
        have hgap : (1 / 90 : ℝ) * (ε_c / Real.log 2) * Lk ≥ 1 := by
          have h200 : 200 ≤ ε_c * L := by have := (div_le_iff₀ hεc_pos).mp hL_200; linarith only [this]
          have h180 : 180 ≤ ε_c * Lk := by nlinarith only [h200, hL_le_Lk, hεc_pos]
          have hl2 := log_two_lt_one_dk
          have hdiv : ε_c * Lk / Real.log 2 ≥ ε_c * Lk := by
            rw [ge_iff_le, le_div_iff₀ log_two_pos_dk]; nlinarith only [h180, hl2]
          have hrew : (1 / 90 : ℝ) * (ε_c / Real.log 2) * Lk = (1 / 90 : ℝ) * (ε_c * Lk / Real.log 2) := by ring
          linarith only [hdiv, hrew, h180]
        have hrew_cur : (1 / 5 : ℝ) * L_cur / Real.log 2 = (1 / 10 : ℝ) * (ε_c / Real.log 2) * Lk := by
          dsimp only [L_cur]; ring
        have hlt_fl : (1 / 10 : ℝ) * (ε_c / Real.log 2) * Lk < (⌊(1 / 5 : ℝ) * L_cur / Real.log 2⌋₊ : ℝ) + 1 := by
          rw [← hrew_cur]; exact Nat.lt_floor_add_one _
        have hd_leR : (d : ℝ) < (⌊(1 / 5 : ℝ) * L_cur / Real.log 2⌋₊ : ℝ) + 1 := by linarith only [hd_Lk, hgap, hlt_fl]
        exact Nat.lt_succ_iff.mp (by exact_mod_cast (show (d : ℝ) < ((⌊(1 / 5 : ℝ) * L_cur / Real.log 2⌋₊ + 1 : ℕ) : ℝ) by push_cast; exact hd_leR))
      have ha_ge_ρ₀ : ρ₀ * Lk ≤ (a : ℝ) := by
        have hd_Lk : (d : ℝ) ≤ (4 / 45 : ℝ) * Lk / Real.log 2 := by
          have h2 : ε_c / Real.log 2 ≤ 1 / Real.log 2 := div_le_div_of_nonneg_right (le_of_lt hεc_lt1) (le_of_lt log_two_pos_dk)
          have h3 := mul_le_mul h2 hL_le_Lk (le_of_lt hL_pos) (div_nonneg zero_le_one (le_of_lt log_two_pos_dk))
          have hrew : (2 / 25 : ℝ) * (1 / Real.log 2) * ((10 / 9 : ℝ) * Lk) = (4 / 45 : ℝ) * Lk / Real.log 2 := by ring
          linarith only [hd_le, h3, hrew]
        have had_gt : (1 / 5 : ℝ) * Lk / Real.log 2 - 1 ≤ (a : ℝ) + (d : ℝ) := by
          have hfl := Nat.lt_floor_add_one ((1 / 5 : ℝ) * Lk / Real.log 2)
          have hnat : (⌊(1 / 5 : ℝ) * Lk / Real.log 2⌋₊ : ℝ) + 1 ≤ ((a + d : ℕ) : ℝ) := by exact_mod_cast hearly
          push_cast at hnat; linarith only [hfl, hnat]
        have hdiff_ge : (1 / 36 : ℝ) * Lk / Real.log 2 ≥ 1 := by
          have hl2 := log_two_lt_one_dk
          rw [ge_iff_le, le_div_iff₀ log_two_pos_dk]; linarith only [hLk_ge900, hl2]
        have h12 : (1 / (12 * Real.log 2)) * Lk ≤ (a : ℝ) := by
          have hrew : (1 / (12 * Real.log 2)) * Lk = (1 / 12 : ℝ) * Lk / Real.log 2 := by ring
          have hrew2 : (1 / 5 : ℝ) * Lk / Real.log 2 - (4 / 45 : ℝ) * Lk / Real.log 2 =
              (1 / 12 : ℝ) * Lk / Real.log 2 + (1 / 36 : ℝ) * Lk / Real.log 2 := by ring
          linarith only [had_gt, hd_Lk, hdiff_ge, hrew, hrew2]
        exact le_trans (mul_le_mul_of_nonneg_right hρ₀_le12 (le_of_lt hLk_pos)) h12
      have hslack_k : L_cur + D_A * Real.sqrt (Lk * Real.log Lk) ≤ Lk - (a : ℝ) * Real.log (4 / 3 : ℝ) :=
        syr_cell_slack_dk rfl hεc_pos hεc_lt1 hη_leε hη_le10 hDA_pos (by linarith only [hL1000])
          hL_DA hLk_lo hLk_hi hLk_ge900 had_le
      set ε_term : ℝ := 34 * Real.exp (-(1 / 100 : ℝ) * L_cur)
      have hterm_bd : ∀ (Y m' : ℕ) (Z' : ZMod (3 ^ m')) (_S : ℕ),
          L_cur ≤ Real.log (Y : ℝ) → Real.log (Y : ℝ) ≤ Lk →
          m' ≤ ⌊Real.sqrt (min 1 (100 * ρ₀) * Real.log (Y : ℝ))⌋₊ →
          |probDyadicOddMod3 Y m' Z' (fun M => P_cell (syracuseVals d M)) - syrTupleLaw d P_cell| ≤ ε_term := by
        intro Y m' Z' _ hY_lo _ hm'
        have hY_400 : 400 ≤ Real.log (Y : ℝ) := le_trans hL0_400 (le_trans hLcur_ge_L0 hY_lo)
        have hY_pos : (0 : ℝ) < (Y : ℝ) := by
          rcases Nat.eq_zero_or_pos Y with rfl | hp
          · simp at hY_400; linarith only [hY_400]
          · exact Nat.cast_pos.mpr hp
        have hd_Y : d ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ :=
          le_trans hd_le_Lcur (Nat.floor_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY_lo (by norm_num)) (le_of_lt log_two_pos_dk)))
        have hm'_Y : m' ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ := by
          refine le_trans hm' (Nat.floor_mono (Real.sqrt_le_sqrt ?_))
          have h1 : min (1 : ℝ) (100 * ρ₀) ≤ 1 := min_le_left _ _
          nlinarith only [h1, hY_400]
        have htv := tv_tuple_base_dyadicOddMod3 hY_400 hd_Y hm'_Y Z' P_cell
        have hpow_le : (Y : ℝ) ^ (-(1 / 100 : ℝ)) ≤ Real.exp (-(1 / 100 : ℝ) * L_cur) := by
          rw [Real.rpow_def_of_pos hY_pos]
          exact Real.exp_le_exp.mpr (by nlinarith only [hY_lo])
        dsimp only [ε_term]; linarith only [htv, hpow_le]
      have htr := htrans hLcur_ge_L0 hslack_k (Or.inr ha_ge_ρ₀) (Nat.zero_le _) (0 : ZMod (3 ^ 0))
        (fun _ M => P_cell (syracuseVals d M)) (fun _ => syrTupleLaw d P_cell) ε_term
        (fun _ => ⟨syrTupleLaw_nonneg d P_cell, syrTupleLaw_le_one d P_cell⟩)
        (by dsimp only [ε_term]; positivity) hterm_bd
      rw [syrSumExp_const_dk a (syrTupleLaw_nonneg d P_cell) (syrTupleLaw_le_one d P_cell)] at htr
      have hCdyn_bd : C_dyn * L_cur ^ (-(A : ℝ)) ≤ C_dyn * (20 / (9 * ε_c)) ^ A * L ^ (-(A : ℝ)) := by
        have hLcur_pos : 0 < L_cur := by linarith only [hLcur_ge_L0, hL0_400]
        have h1 : L_cur ^ (-(A : ℝ)) ≤ (20 / (9 * ε_c)) ^ A * L ^ (-(A : ℝ)) := by
          rw [Real.rpow_neg (le_of_lt hLcur_pos), Real.rpow_neg (le_of_lt hL_pos),
            Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv, inv_eq_one_div,
            div_le_div_iff₀ (pow_pos hLcur_pos A) (pow_pos hL_pos A), one_mul, ← mul_pow]
          exact pow_le_pow_left₀ (le_of_lt hL_pos) (by
            have hmul := mul_le_mul_of_nonneg_left hLcur_ge_M (show 0 ≤ 20 / (9 * ε_c) by positivity)
            have hcancel : (20 / (9 * ε_c)) * ((9 / 20 : ℝ) * ε_c * L) = L := by field_simp [ne_of_gt hεc_pos]
            linarith only [hmul, hcancel]) A
        calc C_dyn * L_cur ^ (-(A : ℝ)) ≤ C_dyn * ((20 / (9 * ε_c)) ^ A * L ^ (-(A : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (le_of_lt hCdyn_pos)
          _ = C_dyn * (20 / (9 * ε_c)) ^ A * L ^ (-(A : ℝ)) := by ring
      have h34_bd : ε_term ≤ 34 * (2000 * (A : ℝ) / (9 * ε_c)) ^ A * L ^ (-(A : ℝ)) := hexp_pow hLcur_ge_M
      have hsum_C : C_dyn * (20 / (9 * ε_c)) ^ A * L ^ (-(A : ℝ)) +
          34 * (2000 * (A : ℝ) / (9 * ε_c)) ^ A * L ^ (-(A : ℝ)) = C_cell * L ^ (-(A : ℝ)) := by
        dsimp only [C_cell]; ring
      linarith only [(abs_le.mp htr).2, htail_P, hCdyn_bd, h34_bd, hsum_C]

/-- **Tier 2 (`collatz_donsker_tightness_walk`) — `K`-Uniform Exponential Modulus-of-Continuity
Tightness for the Centered Syracuse Walk on `oddIcc X`**:
For every `0 < c < 1 / log(4/3)` and `A ≥ 1`, there exists `C > 0` (independent of `X, K, η`)
such that for EVERY `X ≥ 2`, EVERY `K ≥ ⌈25 c log 2 / (1 - c log(4/3))⌉₊ + 2`, and EVERY `η > 0`:
`P_{oddIcc X}(∃ i, j ≤ ⌊c log X⌋, |i - j| ≤ ⌊(c / K) log X⌋, |W_X(i) - W_X(j)| ≥ η)`
`≤ 12 K exp(-min(η^2 K / (972 c), η √(log X) / 54)) + C K (log X)^(-A)`. -/
theorem collatz_donsker_tightness_walk {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X K : ℕ}, 2 ≤ X →
        ⌈25 * c * Real.log 2 / (1 - c * Real.log (4 / 3 : ℝ))⌉₊ + 2 ≤ K →
        ∀ {η : ℝ}, 0 < η →
          probOddIcc X (fun N =>
            ∃ i j : ℕ, i ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧ j ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧
              Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K : ℝ)) * Real.log (X : ℝ)⌋₊ ∧
              η ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ)) -
                   (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ))|) ≤
            12 * (K : ℝ) * Real.exp (-min (η ^ 2 * (K : ℝ) / (972 * c)) (η * Real.sqrt (Real.log (X : ℝ)) / 54)) +
              C * (K : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set ε_c : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hεc_pos : 0 < ε_c := by dsimp only [ε_c]; have := (lt_div_iff₀ log_four_thirds_pos_dk).mp hc1; linarith
  set η_sh : ℝ := min (ε_c / 8) (1 / 10 : ℝ)
  have hη_pos : 0 < η_sh := lt_min (by positivity) (by norm_num)
  have hη_le10 : η_sh ≤ 1 / 10 := min_le_right _ _
  obtain ⟨L_c, C_cell, hLc_400, hCcell_pos, hcell⟩ := syr_single_cell_osc_dyadic_dk hc0 hc1 A hA
  set L_thr : ℝ := max L_c ((16 * (A : ℝ) / η_sh) ^ (4 : ℕ))
  have hLthr_pos : 0 < L_thr := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 400) (le_trans hLc_400 (le_max_left _ _))
  set C : ℝ := max (L_thr ^ A) (C_cell + 4)
  have hC_pos : 0 < C := lt_of_lt_of_le (pow_pos hLthr_pos A) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {X K} hX2 hK_ge {η} hη => ?_⟩
  set L : ℝ := Real.log (X : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  by_cases hKcL : c * L < (K : ℝ)
  · -- When `c * L < K`, `⌊(c / K) * L⌋₊ = 0`, forcing `i = j`, so the event is empty!
    have hfl0 : ⌊(c / (K : ℝ)) * L⌋₊ = 0 := by
      rw [Nat.floor_eq_zero]
      have h1 : (c / (K : ℝ)) * L = c * L / (K : ℝ) := by ring
      rw [h1, div_lt_one hKpos]; exact hKcL
    have hzero : probOddIcc X (fun N =>
        ∃ i j : ℕ, i ≤ ⌊c * L⌋₊ ∧ j ≤ ⌊c * L⌋₊ ∧
          Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K : ℝ)) * L⌋₊ ∧
          η ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * L) -
               (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * L)|) = 0 := by
      unfold probOddIcc; rw [div_eq_zero_iff]; left
      rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro N _ ⟨i, j, _, _, hdist, hdev⟩
      rw [hfl0] at hdist
      have hij : i = j := by omega
      subst hij; simp at hdev; linarith
    rw [hzero]; positivity
  · push Not at hKcL
    by_cases hlarge : L_thr ≤ L
    · have hL_Lc : L_c ≤ L := le_trans (le_max_left _ _) hlarge
      have hL_400 : 400 ≤ L := le_trans hLc_400 hL_Lc
      have hL_η : (16 * (A : ℝ) / η_sh) ^ (4 : ℕ) ≤ L := le_trans (le_max_right _ _) hlarge
      set K_sh : ℕ := ⌊(A : ℝ) * Real.log L / Real.log 2⌋₊ + 1
      have hKsh_ge : (A : ℝ) * Real.log L ≤ (K_sh : ℝ) * Real.log 2 := by
        have hfl := Nat.lt_floor_add_one ((A : ℝ) * Real.log L / Real.log 2)
        have h1 : (A : ℝ) * Real.log L / Real.log 2 ≤ (K_sh : ℝ) := by dsimp only [K_sh]; push_cast; linarith
        exact (div_le_iff₀ log_two_pos_dk).mp h1
      have hKsh_le : (K_sh : ℝ) * Real.log 2 + 2 ≤ η_sh * L := ksh_pow_log_le_eta_dk hA hL_400 hη_pos hL_η
      set Ev : ℕ → Prop := fun N =>
        ∃ i j : ℕ, i ≤ ⌊c * L⌋₊ ∧ j ≤ ⌊c * L⌋₊ ∧
          Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K : ℝ)) * L⌋₊ ∧
          η ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * L) -
               (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * L)|
      set m_grid : ℕ → ℕ := fun r => ⌊((r : ℝ) * c / (K : ℝ)) * L⌋₊
      set Λ : ℝ := (η / 3) * Real.sqrt (2 * L)
      have hΛ_pos : 0 < Λ := by positivity
      -- Bound every dyadic shell `k < K_sh` via `syr_modulus_cell_reduction_dk` + `hcell`!
      set B_sh : ℝ := 12 * (K : ℝ) * Real.exp (-min (η ^ 2 * (K : ℝ) / (972 * c)) (η * Real.sqrt L / 54)) +
        C_cell * (K : ℝ) * L ^ (-(A : ℝ))
      have hBsh_nn : 0 ≤ B_sh := by dsimp only [B_sh]; positivity
      have hshells : ∀ k < K_sh, probDyadicOddMod3 (X / 2 ^ k) 0 0 Ev ≤ B_sh := by
        intro k hk
        obtain ⟨hLk_lo, hLk_hi⟩ := dyadic_shell_log_bounds_dk hX2 hη_pos (by linarith) hL_400 hKsh_le hk
        have hred : probDyadicOddMod3 (X / 2 ^ k) 0 0 Ev ≤
            probDyadicOddMod3 (X / 2 ^ k) 0 0 (fun N => ∃ r ∈ Finset.Icc 1 K,
              ∃ u ≤ m_grid r - m_grid (r - 1),
                Λ ≤ |2 * (u : ℝ) - ((syracuseVals u (syracuseIter (m_grid (r - 1)) N)).sum : ℝ)|) :=
          probDyadicOddMod3_mono (X / 2 ^ k) 0 0 (fun N _ hN => syr_modulus_cell_reduction_dk hc0 hL_pos hK1 hη hN)
        have hunion := probDyadicOddMod3_exists_le_sum_dk (X := X / 2 ^ k) (m₀ := 0) (Z₀ := 0) (Finset.Icc 1 K)
          (fun r N => ∃ u ≤ m_grid r - m_grid (r - 1),
            Λ ≤ |2 * (u : ℝ) - ((syracuseVals u (syracuseIter (m_grid (r - 1)) N)).sum : ℝ)|)
        have hcell_sum : ∑ r ∈ Finset.Icc 1 K,
            probDyadicOddMod3 (X / 2 ^ k) 0 0 (fun N => ∃ u ≤ m_grid r - m_grid (r - 1),
              Λ ≤ |2 * (u : ℝ) - ((syracuseVals u (syracuseIter (m_grid (r - 1)) N)).sum : ℝ)|) ≤ B_sh := by
          have hterm : ∀ r ∈ Finset.Icc 1 K,
              probDyadicOddMod3 (X / 2 ^ k) 0 0 (fun N => ∃ u ≤ m_grid r - m_grid (r - 1),
                Λ ≤ |2 * (u : ℝ) - ((syracuseVals u (syracuseIter (m_grid (r - 1)) N)).sum : ℝ)|) ≤
              12 * Real.exp (-min (η ^ 2 * (K : ℝ) / (972 * c)) (η * Real.sqrt L / 54)) +
                C_cell * L ^ (-(A : ℝ)) := by
            intro r hr
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
            set a := m_grid (r - 1)
            set d := m_grid r - m_grid (r - 1)
            have hle_m : m_grid (r - 1) ≤ m_grid r := by
              apply Nat.floor_mono
              exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (le_of_lt hc0)) (le_of_lt hKpos)) (le_of_lt hL_pos)
            have had_le : (a : ℝ) + (d : ℝ) ≤ c * L := by
              have hnat : a + d = m_grid r := Nat.add_sub_of_le hle_m
              have hcast : (a : ℝ) + (d : ℝ) = (m_grid r : ℝ) := by exact_mod_cast hnat
              rw [hcast]
              calc (m_grid r : ℝ) ≤ ((r : ℝ) * c / (K : ℝ)) * L := Nat.floor_le (by positivity)
                _ ≤ ((K : ℝ) * c / (K : ℝ)) * L := mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrK) (le_of_lt hc0)) (le_of_lt hKpos))
                    (le_of_lt hL_pos)
                _ = c * L := by field_simp [ne_of_gt hKpos]
            have hd_2cK : (d : ℝ) ≤ 2 * (c / (K : ℝ)) * L := by
              have hfl1 := Nat.floor_le (show 0 ≤ ((r : ℝ) * c / (K : ℝ)) * L by positivity)
              have hlt2 := Nat.lt_floor_add_one ((((r - 1 : ℕ) : ℝ) * c / (K : ℝ)) * L)
              have hcast_d : (d : ℝ) = (m_grid r : ℝ) - (m_grid (r - 1) : ℝ) := by dsimp only [d]; exact Nat.cast_sub hle_m
              have hdiff : ((r : ℝ) * c / (K : ℝ)) * L - (((r - 1 : ℕ) : ℝ) * c / (K : ℝ)) * L = (c / (K : ℝ)) * L := by
                rw [Nat.cast_sub hr1, Nat.cast_one]; ring
              have h1_le : (1 : ℝ) ≤ (c / (K : ℝ)) * L := by
                have : (c / (K : ℝ)) * L = c * L / (K : ℝ) := by ring
                rw [this, one_le_div hKpos]; exact hKcL
              linarith
            have hd_ε : (d : ℝ) ≤ (2 / 25 : ℝ) * (ε_c / Real.log 2) * L := by
              have hK_gt : 25 * c * Real.log 2 / ε_c ≤ (K : ℝ) := by
                have h1 := Nat.le_ceil (25 * c * Real.log 2 / ε_c)
                have h2 : (⌈25 * c * Real.log 2 / ε_c⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show ⌈25 * c * Real.log 2 / ε_c⌉₊ ≤ K by omega)
                linarith
              have hdiv : c / (K : ℝ) ≤ (1 / 25 : ℝ) * (ε_c / Real.log 2) := by
                rw [div_le_iff₀ hKpos]
                have h1 := (div_le_iff₀ hεc_pos).mp hK_gt
                have h3 : 25 * c ≤ (K : ℝ) * ε_c / Real.log 2 :=
                  (le_div_iff₀ log_two_pos_dk).mpr (by linarith only [h1])
                have hrew : (1 / 25 : ℝ) * (ε_c / Real.log 2) * (K : ℝ) = ((K : ℝ) * ε_c / Real.log 2) / 25 := by ring
                linarith only [h3, hrew]
              have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2)) (le_of_lt hL_pos)
              linarith only [hd_2cK, hmul]
            have hLeq : Real.log (X : ℝ) = L := rfl
            have hc_res := hcell hL_Lc hLk_lo hLk_hi had_le hd_ε hΛ_pos
            rw [hLeq] at hc_res
            refine le_trans hc_res (add_le_add ?_ le_rfl)
            split_ifs with hd0
            · positivity
            · apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply Real.exp_le_exp.mpr; apply neg_le_neg
              apply le_min
              · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
                have hΛsq : Λ ^ 2 = (2 / 9 : ℝ) * η ^ 2 * L := by
                  dsimp only [Λ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
                have h1 : η ^ 2 * (K : ℝ) / (972 * c) ≤ Λ ^ 2 / (108 * (d : ℝ)) := by
                  rw [hΛsq]
                  have hrew : η ^ 2 * (K : ℝ) / (972 * c) = ((2 / 9 : ℝ) * η ^ 2 * L) / (108 * (2 * (c / (K : ℝ)) * L)) := by
                    field_simp [ne_of_gt hc0, ne_of_gt hKpos, ne_of_gt hL_pos]; ring
                  rw [hrew]
                  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
                exact le_trans (min_le_left _ _) h1
              · have hrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
                  have := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2); rwa [Real.sqrt_one] at this
                have h2 : η * Real.sqrt L / 54 ≤ Λ / 18 := by
                  dsimp only [Λ]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
                  have : η * Real.sqrt L ≤ η * (Real.sqrt 2 * Real.sqrt L) := by
                    have := mul_le_mul_of_nonneg_right hrt2 (Real.sqrt_nonneg L); nlinarith
                  linarith
                exact le_trans (min_le_right _ _) h2
          calc _ ≤ ∑ _r ∈ Finset.Icc 1 K,
                (12 * Real.exp (-min (η ^ 2 * (K : ℝ) / (972 * c)) (η * Real.sqrt L / 54)) +
                  C_cell * L ^ (-(A : ℝ))) := Finset.sum_le_sum hterm
            _ = (K : ℝ) * (12 * Real.exp (-min (η ^ 2 * (K : ℝ) / (972 * c)) (η * Real.sqrt L / 54)) +
                  C_cell * L ^ (-(A : ℝ))) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            _ = B_sh := by dsimp only [B_sh]; ring
        exact le_trans hred (le_trans hunion hcell_sum)
      have hlift := probOddIcc_le_of_dyadic_dk (X := X) (K_sh := K_sh) (by omega) hBsh_nn hshells
      have hcore := oddIcc_core_ratio_le_pow_dk hX2 (by linarith) hL_400 hKsh_ge hKsh_le
      have h4_le : 4 * L ^ (-(A : ℝ)) ≤ 4 * (K : ℝ) * L ^ (-(A : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        have hnn : 0 ≤ L ^ (-(A : ℝ)) := Real.rpow_nonneg (le_of_lt hL_pos) _
        nlinarith
      have hC_ge : (C_cell + 4) * (K : ℝ) * L ^ (-(A : ℝ)) ≤ C * (K : ℝ) * L ^ (-(A : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hKpos))
          (Real.rpow_nonneg (le_of_lt hL_pos) _)
      dsimp only [B_sh] at hlift; linarith
    · push Not at hlarge
      have hp1 := probOddIcc_le_one X (fun N =>
        ∃ i j : ℕ, i ≤ ⌊c * L⌋₊ ∧ j ≤ ⌊c * L⌋₊ ∧
          Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K : ℝ)) * L⌋₊ ∧
          η ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * L) -
               (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * L)|)
      have h1_le : (1 : ℝ) ≤ C * (K : ℝ) * L ^ (-(A : ℝ)) := by
        have hLA : L ^ A ≤ L_thr ^ A := pow_le_pow_left₀ (le_of_lt hL_pos) (le_of_lt hlarge) A
        have hCA : L ^ A ≤ C := le_trans hLA (le_max_left _ _)
        have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        rw [Real.rpow_neg (le_of_lt hL_pos), Real.rpow_natCast, ← div_eq_mul_inv, one_le_div (pow_pos hL_pos A)]
        nlinarith [hC_pos]
      have hexp_nn : 0 ≤ 12 * (K : ℝ) * Real.exp (-min (η ^ 2 * (K : ℝ) / (972 * c)) (η * Real.sqrt L / 54)) := by positivity
      linarith

/-- **Tier 2 (`collatz_donsker_tightness`) — `K`-Uniform Exponential Modulus-of-Continuity
Tightness for the Actual Detrended Syracuse Log-Orbit Process on `oddIcc X`**:
Transfers `collatz_donsker_tightness_walk` to `(log(S^i N) - log N + i log(4/3)) / (√2 log 2 √(log X))`
via `probOddIcc_log_orbit_approx`, unconditionally for ALL `X ≥ 2`, ALL `K ≥ ⌈25 c log 2 / (1 - c log(4/3))⌉₊ + 2`,
and ALL `η > 0`. -/
theorem collatz_donsker_tightness {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X K : ℕ}, 2 ≤ X →
        ⌈25 * c * Real.log 2 / (1 - c * Real.log (4 / 3 : ℝ))⌉₊ + 2 ≤ K →
        ∀ {η : ℝ}, 0 < η →
          probOddIcc X (fun N =>
            ∃ i j : ℕ, i ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧ j ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧
              Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K : ℝ)) * Real.log (X : ℝ)⌋₊ ∧
              η ≤ |(Real.log (syracuseIter i N : ℝ) - Real.log (N : ℝ) + (i : ℝ) * Real.log (4 / 3 : ℝ)) /
                     (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) -
                   (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) /
                     (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ)))|) ≤
            12 * (K : ℝ) * Real.exp (-min (η ^ 2 * (K : ℝ) / (3888 * c)) (η * Real.sqrt (Real.log (X : ℝ)) / 108)) +
              C * (K : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set ε_c : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hεc_pos : 0 < ε_c := by dsimp only [ε_c]; have := (lt_div_iff₀ log_four_thirds_pos_dk).mp hc1; linarith
  obtain ⟨C_w, hCw_pos, hw⟩ := collatz_donsker_tightness_walk hc0 hc1 A hA
  obtain ⟨K_lin, hKlin_pos, hlin⟩ := probOddIcc_log_orbit_approx A hA hc0 hc1
  set L_thr : ℝ := max 4 (4 / ε_c)
  set C : ℝ := max (L_thr ^ A) (C_w + K_lin)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun {X K} hX2 hK_ge {η} hη => ?_⟩
  set L : ℝ := Real.log (X : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hK2 : 2 ≤ K := by omega
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  by_cases hη_small : η ≤ 54 / Real.sqrt L
  · -- When `η ≤ 54 / √L`, `min(...) ≤ η √L / 108 ≤ 1 / 2 < 1`, so `12 K exp(-min) ≥ 24 e^(-1) > 1 ≥ probOddIcc`!
    have hmin_le : min (η ^ 2 * (K : ℝ) / (3888 * c)) (η * Real.sqrt L / 108) ≤ 1 := by
      refine le_trans (min_le_right _ _) ?_
      have h1 : η * Real.sqrt L ≤ 54 := (le_div_iff₀ (Real.sqrt_pos.mpr hL_pos)).mp hη_small
      linarith
    have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-min (η ^ 2 * (K : ℝ) / (3888 * c)) (η * Real.sqrt L / 108)) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hinv : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he3
      exact le_trans hinv (Real.exp_le_exp.mpr (neg_le_neg hmin_le))
    have h12K : (1 : ℝ) ≤ 12 * (K : ℝ) * Real.exp (-min (η ^ 2 * (K : ℝ) / (3888 * c)) (η * Real.sqrt L / 108)) := by
      nlinarith
    have hp1 := probOddIcc_le_one X (fun N =>
      ∃ i j : ℕ, i ≤ ⌊c * L⌋₊ ∧ j ≤ ⌊c * L⌋₊ ∧
        Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K : ℝ)) * L⌋₊ ∧
        η ≤ |(Real.log (syracuseIter i N : ℝ) - Real.log (N : ℝ) + (i : ℝ) * Real.log (4 / 3 : ℝ)) /
               (Real.sqrt 2 * Real.log 2 * Real.sqrt L) -
             (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) /
               (Real.sqrt 2 * Real.log 2 * Real.sqrt L)|)
    have hrem_nn : 0 ≤ C * (K : ℝ) * L ^ (-(A : ℝ)) := by positivity
    linarith
  · push Not at hη_small
    by_cases hlarge : L_thr ≤ L
    · have hL4 : 4 ≤ L := le_trans (le_max_left _ _) hlarge
      have hLε : 4 / ε_c ≤ L := le_trans (le_max_right _ _) hlarge
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      set m : ℕ := ⌊c * L⌋₊
      set Bad : ℕ → Prop := fun N => ∃ j ≤ m,
        (X : ℝ) ^ (-(ε_c / 4)) < Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
      have hBad : probOddIcc X Bad ≤ K_lin * L ^ (-(A : ℝ)) := by
        have h1 := hlin hX2 (le_rfl : m ≤ ⌊c * L⌋₊)
        have hLeq : Real.log (X : ℝ) = L := rfl
        rw [hLeq] at h1; exact h1
      have herr_le : 2 * (X : ℝ) ^ (-(ε_c / 4)) / (Real.sqrt 2 * Real.log 2 * Real.sqrt L) ≤ η / 2 := by
        have hpow1 : (X : ℝ) ^ (-(ε_c / 4)) ≤ 1 := by
          rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_one_iff.mpr (by nlinarith only [hεc_pos, hL_pos])
        have hden_ge : (1 / 2 : ℝ) * Real.sqrt L ≤ Real.sqrt 2 * Real.log 2 * Real.sqrt L := by
          have hrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
            have := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2); rwa [Real.sqrt_one] at this
          have hl2 := log_two_gt_half_dk
          have hmul : (1 / 2 : ℝ) ≤ Real.sqrt 2 * Real.log 2 := by nlinarith only [hrt2, hl2]
          exact mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg L)
        have h1 : 2 * (X : ℝ) ^ (-(ε_c / 4)) / (Real.sqrt 2 * Real.log 2 * Real.sqrt L) ≤
            2 / ((1 / 2 : ℝ) * Real.sqrt L) :=
          div_le_div₀ (by norm_num) (by linarith only [hpow1]) (by positivity) hden_ge
        have h2 : 2 / ((1 / 2 : ℝ) * Real.sqrt L) = 4 / Real.sqrt L := by ring
        have h3 : 4 / Real.sqrt L ≤ 27 / Real.sqrt L :=
          div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg L)
        have h4 : 27 / Real.sqrt L < η / 2 := by
          have hhalf : 27 / Real.sqrt L = (54 / Real.sqrt L) / 2 := by ring
          linarith only [hη_small, hhalf]
        linarith only [h1, h2, h3, h4]
      have hsplit := probOddIcc_le_add_dk (X := X)
        (P := fun N => ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K : ℝ)) * L⌋₊ ∧
          η ≤ |(Real.log (syracuseIter i N : ℝ) - Real.log (N : ℝ) + (i : ℝ) * Real.log (4 / 3 : ℝ)) /
                 (Real.sqrt 2 * Real.log 2 * Real.sqrt L) -
               (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) /
                 (Real.sqrt 2 * Real.log 2 * Real.sqrt L)|)
        (Q := fun N => ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K : ℝ)) * L⌋₊ ∧
          η / 2 ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * L) -
                   (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * L)|)
        (R := Bad) (by
          intro N hN ⟨i, j, hi, hj, hdist, hdev⟩
          by_cases hb : Bad N
          · exact Or.inr hb
          · left; refine ⟨i, j, hi, hj, hdist, ?_⟩
            have hModd : Odd N := (Finset.mem_filter.mp hN).2
            have hpt : ∀ u ≤ m,
                |(Real.log (syracuseIter u N : ℝ) - Real.log (N : ℝ) + (u : ℝ) * Real.log (4 / 3 : ℝ)) /
                   (Real.sqrt 2 * Real.log 2 * Real.sqrt L) -
                 (2 * (u : ℝ) - ((syracuseVals u N).sum : ℝ)) / Real.sqrt (2 * L)| ≤
                (X : ℝ) ^ (-(ε_c / 4)) / (Real.sqrt 2 * Real.log 2 * Real.sqrt L) := by
              intro u hu
              have hlo := log_syracuseIter_ge_linear (k := u) hModd
              have hhi : Real.log (syracuseIter u N : ℝ) -
                  (Real.log (N : ℝ) + (u : ℝ) * Real.log 3 - ((syracuseVals u N).sum : ℝ) * Real.log 2) ≤
                  (X : ℝ) ^ (-(ε_c / 4)) := by
                by_contra hgt; push Not at hgt; exact hb ⟨u, hu, hgt⟩
              have hden_pos : 0 < Real.sqrt 2 * Real.log 2 * Real.sqrt L :=
                mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) log_two_pos_dk) (Real.sqrt_pos.mpr hL_pos)
              have heq : (Real.log (syracuseIter u N : ℝ) - Real.log (N : ℝ) + (u : ℝ) * Real.log (4 / 3 : ℝ)) /
                    (Real.sqrt 2 * Real.log 2 * Real.sqrt L) -
                  (2 * (u : ℝ) - ((syracuseVals u N).sum : ℝ)) / Real.sqrt (2 * L) =
                  (Real.log (syracuseIter u N : ℝ) -
                    (Real.log (N : ℝ) + (u : ℝ) * Real.log 3 - ((syracuseVals u N).sum : ℝ) * Real.log 2)) /
                  (Real.sqrt 2 * Real.log 2 * Real.sqrt L) := by
                rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
                have hne1 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
                have hne2 : Real.log 2 ≠ 0 := ne_of_gt log_two_pos_dk
                have hne3 : Real.sqrt L ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL_pos)
                rw [log_four_thirds_eq_dk]; field_simp [hne1, hne2, hne3]; ring
              rw [heq, abs_div, abs_of_pos hden_pos, abs_of_nonneg (by linarith only [hlo])]
              exact div_le_div_of_nonneg_right hhi (le_of_lt hden_pos)
            have hpi := hpt i hi
            have hpj := hpt j hj
            set Bi := (Real.log (syracuseIter i N : ℝ) - Real.log (N : ℝ) + (i : ℝ) * Real.log (4 / 3 : ℝ)) /
              (Real.sqrt 2 * Real.log 2 * Real.sqrt L)
            set Bj := (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) /
              (Real.sqrt 2 * Real.log 2 * Real.sqrt L)
            set Wi := (2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * L)
            set Wj := (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * L)
            have htri : |Bi - Bj| ≤ |Wi - Wj| + |Bi - Wi| + |Bj - Wj| := by
              have h1 := abs_sub_le (Bi - Bj) (Wi - Wj) 0
              rw [sub_zero, sub_zero] at h1
              have h2 : (Bi - Bj) - (Wi - Wj) = (Bi - Wi) - (Bj - Wj) := by ring
              rw [h2] at h1
              have h3 := abs_sub (Bi - Wi) (Bj - Wj)
              linarith only [h1, h3]
            have h2add : (X : ℝ) ^ (-(ε_c / 4)) / (Real.sqrt 2 * Real.log 2 * Real.sqrt L) +
                (X : ℝ) ^ (-(ε_c / 4)) / (Real.sqrt 2 * Real.log 2 * Real.sqrt L) =
                2 * (X : ℝ) ^ (-(ε_c / 4)) / (Real.sqrt 2 * Real.log 2 * Real.sqrt L) := by ring
            linarith only [hdev, htri, hpi, hpj, h2add, herr_le])
      have hwalk := hw hX2 hK_ge (η := η / 2) (by positivity)
      have hLeq : Real.log (X : ℝ) = L := rfl
      rw [hLeq] at hwalk
      have hrew1 : (η / 2) ^ 2 * (K : ℝ) / (972 * c) = η ^ 2 * (K : ℝ) / (3888 * c) := by ring
      have hrew2 : (η / 2) * Real.sqrt L / 54 = η * Real.sqrt L / 108 := by ring
      rw [hrew1, hrew2] at hwalk
      have hKlin_K : K_lin * L ^ (-(A : ℝ)) ≤ K_lin * (K : ℝ) * L ^ (-(A : ℝ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hKlin_pos, hK_ge2]) (Real.rpow_nonneg (le_of_lt hL_pos) _)
      have hC_ge : (C_w + K_lin) * (K : ℝ) * L ^ (-(A : ℝ)) ≤ C * (K : ℝ) * L ^ (-(A : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hK_ge2]))
          (Real.rpow_nonneg (le_of_lt hL_pos) _)
      have hsum_w : C_w * (K : ℝ) * L ^ (-(A : ℝ)) + K_lin * (K : ℝ) * L ^ (-(A : ℝ)) =
          (C_w + K_lin) * (K : ℝ) * L ^ (-(A : ℝ)) := by ring
      linarith only [hsplit, hwalk, hBad, hKlin_K, hC_ge, hsum_w]
    · push Not at hlarge
      have hp1 := probOddIcc_le_one X (fun N =>
        ∃ i j : ℕ, i ≤ ⌊c * L⌋₊ ∧ j ≤ ⌊c * L⌋₊ ∧
          Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K : ℝ)) * L⌋₊ ∧
          η ≤ |(Real.log (syracuseIter i N : ℝ) - Real.log (N : ℝ) + (i : ℝ) * Real.log (4 / 3 : ℝ)) /
                 (Real.sqrt 2 * Real.log 2 * Real.sqrt L) -
               (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) /
                 (Real.sqrt 2 * Real.log 2 * Real.sqrt L)|)
      have h1_le : (1 : ℝ) ≤ C * (K : ℝ) * L ^ (-(A : ℝ)) := by
        have hLA : L ^ A ≤ L_thr ^ A := pow_le_pow_left₀ (le_of_lt hL_pos) (le_of_lt hlarge) A
        have hCA : L ^ A ≤ C := le_trans hLA (le_max_left _ _)
        rw [Real.rpow_neg (le_of_lt hL_pos), Real.rpow_natCast, ← div_eq_mul_inv, one_le_div (pow_pos hL_pos A)]
        nlinarith [hC_pos, hK_ge2]
      have hexp_nn : 0 ≤ 12 * (K : ℝ) * Real.exp (-min (η ^ 2 * (K : ℝ) / (3888 * c)) (η * Real.sqrt L / 108)) := by positivity
      linarith

/-- **Corollary 3.4(a) (`collatz_sup_dev_tail`) — Sub-Gaussian Supremum Deviation Tail on `oddIcc X`**:
For every `0 < c < 1 / log(4/3)` and `A ≥ 1`, there exist `C > 0` and `c₁ > 0` such that for all
`X ≥ 2` and all `z > 0`:
`P_{oddIcc X}(∃ j ≤ ⌊c log X⌋, |log(S^j N) - log N + j log(4/3)| ≥ z √(log X))`
`≤ C * (exp(-c₁ * min(z^2, z √(log X))) + (log X)^(-A))`. -/
theorem collatz_sup_dev_tail {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    (A : ℕ) (hA : 1 ≤ A) :
    ∃ (C c₁ : ℝ), 0 < C ∧ 0 < c₁ ∧
      ∀ {X : ℕ}, 2 ≤ X → ∀ {z : ℝ}, 0 < z →
        probOddIcc X (fun N =>
          ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            z * Real.sqrt (Real.log (X : ℝ)) ≤
              |Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)|) ≤
          C * (Real.exp (-c₁ * min (z ^ 2) (z * Real.sqrt (Real.log (X : ℝ)))) +
            (Real.log (X : ℝ)) ^ (-(A : ℝ))) := by
  set K₀ : ℕ := ⌈25 * c * Real.log 2 / (1 - c * Real.log (4 / 3 : ℝ))⌉₊ + 2
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨C_t, hCt_pos, ht⟩ := collatz_donsker_tightness hc0 hc1 A hA
  set κ : ℝ := Real.sqrt 2 * Real.log 2
  have hκ_pos : 0 < κ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) log_two_pos_dk
  set c₁ : ℝ := min (1 / (15552 * (K₀ : ℝ) * c * κ ^ 2)) (1 / (216 * (K₀ : ℝ) * κ))
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by positivity)
  set L_thr : ℝ := 2 * (K₀ : ℝ) / c
  have hLthr_pos : 0 < L_thr := by positivity
  set C : ℝ := max (L_thr ^ A) (max (12 * (K₀ : ℝ)) (C_t * (K₀ : ℝ)))
  have hC_pos : 0 < C := lt_of_lt_of_le (pow_pos hLthr_pos A) (le_max_left _ _)
  refine ⟨C, c₁, hC_pos, hc₁_pos, fun {X} hX2 {z} hz => ?_⟩
  set L : ℝ := Real.log (X : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_thr ≤ L
  · set h_step : ℕ := ⌊(c / (K₀ : ℝ)) * L⌋₊
    have hh_ge : (c / (2 * (K₀ : ℝ))) * L ≤ (h_step : ℝ) := by
      have h1 : (2 : ℝ) ≤ (c / (K₀ : ℝ)) * L := by
        have h2 : 2 * (K₀ : ℝ) ≤ L * c := (div_le_iff₀ hc0).mp hlarge
        have hrew : (c / (K₀ : ℝ)) * L = (L * c) / (K₀ : ℝ) := by ring
        rw [hrew, le_div_iff₀ hK₀_pos]; linarith only [h2]
      have hlt := Nat.lt_floor_add_one ((c / (K₀ : ℝ)) * L)
      have hhalf : (c / (2 * (K₀ : ℝ))) * L = ((c / (K₀ : ℝ)) * L) / 2 := by ring
      linarith only [h1, hlt, hhalf]
    have hcover : ⌊c * L⌋₊ ≤ 2 * K₀ * h_step := by
      have h1 : (⌊c * L⌋₊ : ℝ) ≤ ((2 * K₀ * h_step : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        calc (⌊c * L⌋₊ : ℝ) ≤ c * L := Nat.floor_le (by positivity)
          _ = 2 * (K₀ : ℝ) * ((c / (2 * (K₀ : ℝ))) * L) := by field_simp [ne_of_gt hK₀_pos]
          _ ≤ 2 * (K₀ : ℝ) * (h_step : ℝ) := mul_le_mul_of_nonneg_left hh_ge (by positivity)
      exact_mod_cast h1
    set η : ℝ := z / (2 * (K₀ : ℝ) * κ)
    have hη_pos : 0 < η := by positivity
    have hmono : probOddIcc X (fun N =>
        ∃ j ≤ ⌊c * L⌋₊, z * Real.sqrt L ≤
          |Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)|) ≤
      probOddIcc X (fun N =>
        ∃ i j : ℕ, i ≤ ⌊c * L⌋₊ ∧ j ≤ ⌊c * L⌋₊ ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ h_step ∧
          η ≤ |(Real.log (syracuseIter i N : ℝ) - Real.log (N : ℝ) + (i : ℝ) * Real.log (4 / 3 : ℝ)) / (κ * Real.sqrt L) -
               (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) / (κ * Real.sqrt L)|) := by
      apply probOddIcc_mono; intro N _ ⟨j, hj, hdev⟩
      set B : ℕ → ℝ := fun t =>
        (Real.log (syracuseIter t N : ℝ) - Real.log (N : ℝ) + (t : ℝ) * Real.log (4 / 3 : ℝ)) / (κ * Real.sqrt L)
      have hB0 : B 0 = 0 := by simp [B, syracuseIter_zero]
      have hBj : 2 * (K₀ : ℝ) * η ≤ |B j| := by
        dsimp only [B]; rw [abs_div, abs_of_pos (mul_pos hκ_pos (Real.sqrt_pos.mpr hL_pos)),
          le_div_iff₀ (mul_pos hκ_pos (Real.sqrt_pos.mpr hL_pos))]
        have hrew : 2 * (K₀ : ℝ) * η * (κ * Real.sqrt L) = z * Real.sqrt L := by
          dsimp only [η]; field_simp [ne_of_gt hK₀_pos, ne_of_gt hκ_pos]
        linarith only [hdev, hrew]
      let u : ℕ → ℕ := fun s => min j (s * h_step)
      have hu0 : u 0 = 0 := by simp [u]
      have huEnd : u (2 * K₀) = j := min_eq_left (le_trans hj hcover)
      have htele : B j = ∑ s ∈ Finset.range (2 * K₀), (B (u (s + 1)) - B (u s)) := by
        rw [Finset.sum_range_sub (fun s => B (u s)), huEnd, hu0, hB0, sub_zero]
      have hsum_abs : 2 * (K₀ : ℝ) * η ≤ ∑ s ∈ Finset.range (2 * K₀), |B (u (s + 1)) - B (u s)| :=
        le_trans hBj (by rw [htele]; exact Finset.abs_sum_le_sum_abs _ _)
      have hex_s : ∃ s ∈ Finset.range (2 * K₀), η ≤ |B (u (s + 1)) - B (u s)| := by
        by_contra hall; push Not at hall
        have hlt : ∑ s ∈ Finset.range (2 * K₀), |B (u (s + 1)) - B (u s)| <
            ∑ _s ∈ Finset.range (2 * K₀), η :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ hall
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hlt
        linarith
      rcases hex_s with ⟨s, _, hs_dev⟩
      refine ⟨u (s + 1), u s, le_trans (min_le_left _ _) hj, le_trans (min_le_left _ _) hj, ?_, hs_dev⟩
      have hu_mono : u s ≤ u (s + 1) := min_le_min_left j (Nat.mul_le_mul_right h_step (by omega))
      have hu_diff : u (s + 1) - u s ≤ h_step := by
        dsimp only [u]; rw [Nat.succ_mul]; omega
      have hcast_z : ((u (s + 1) : ℤ) - (u s : ℤ)) = ((u (s + 1) - u s : ℕ) : ℤ) := by omega
      rw [hcast_z, Int.natAbs_natCast]; exact hu_diff
    have ht_res := ht hX2 (le_refl K₀) hη_pos
    have hmin_ge : c₁ * min (z ^ 2) (z * Real.sqrt L) ≤
        min (η ^ 2 * (K₀ : ℝ) / (3888 * c)) (η * Real.sqrt L / 108) := by
      apply le_min
      · have hrew : η ^ 2 * (K₀ : ℝ) / (3888 * c) = (1 / (15552 * (K₀ : ℝ) * c * κ ^ 2)) * z ^ 2 := by
          dsimp only [η]; field_simp [ne_of_gt hK₀_pos, ne_of_gt hκ_pos, ne_of_gt hc0]; ring
        rw [hrew]
        exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hc₁_pos))
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg z))
      · have hrew : η * Real.sqrt L / 108 = (1 / (216 * (K₀ : ℝ) * κ)) * (z * Real.sqrt L) := by
          dsimp only [η]; field_simp [ne_of_gt hK₀_pos, ne_of_gt hκ_pos]; ring
        rw [hrew]
        exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hc₁_pos))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    have hexp_le : Real.exp (-min (η ^ 2 * (K₀ : ℝ) / (3888 * c)) (η * Real.sqrt L / 108)) ≤
        Real.exp (-c₁ * min (z ^ 2) (z * Real.sqrt L)) := by
      rw [neg_mul]; exact Real.exp_le_exp.mpr (neg_le_neg hmin_ge)
    have h12C : 12 * (K₀ : ℝ) ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    have hCtC : C_t * (K₀ : ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1 : 12 * (K₀ : ℝ) * Real.exp (-min (η ^ 2 * (K₀ : ℝ) / (3888 * c)) (η * Real.sqrt L / 108)) ≤
        C * Real.exp (-c₁ * min (z ^ 2) (z * Real.sqrt L)) :=
      mul_le_mul h12C hexp_le (le_of_lt (Real.exp_pos _)) (le_of_lt hC_pos)
    have h2 : C_t * (K₀ : ℝ) * L ^ (-(A : ℝ)) ≤ C * L ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_right hCtC (Real.rpow_nonneg (le_of_lt hL_pos) _)
    have htot := le_trans hmono ht_res
    linarith
  · push Not at hlarge
    have hp1 := probOddIcc_le_one X (fun N =>
      ∃ j ≤ ⌊c * L⌋₊, z * Real.sqrt L ≤
        |Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)|)
    have h1_le : (1 : ℝ) ≤ C * L ^ (-(A : ℝ)) := by
      have hLA : L ^ A ≤ L_thr ^ A := pow_le_pow_left₀ (le_of_lt hL_pos) (le_of_lt hlarge) A
      have hCA : L ^ A ≤ C := le_trans hLA (le_max_left _ _)
      rw [Real.rpow_neg (le_of_lt hL_pos), Real.rpow_natCast, ← div_eq_mul_inv, one_le_div (pow_pos hL_pos A)]
      exact hCA
    have hexp_nn : 0 ≤ C * Real.exp (-c₁ * min (z ^ 2) (z * Real.sqrt L)) := by positivity
    linarith

/-- **Corollary 3.4(b) (`collatz_diffusive_flln_envelope_odd_Icc`) — Diffusive-Scale Uniform
Functional Law of Large Numbers Envelope on `oddIcc X`**:
For every `0 < c < 1 / log(4/3)` and every diverging `ω : ℕ → ℝ` (`ω(N) → +∞`), the proportion
of odd `N ∈ [1, X]` satisfying `|log(S^j N) - log N + j log(4/3)| ≤ ω(N) √(log N)` uniformly
for ALL `j ≤ ⌊c log N⌋₊` converges to `1` as `X → ∞`. -/
theorem collatz_diffusive_flln_envelope_odd_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {ω : ℕ → ℝ} (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun X : ℕ =>
      probOddIcc X (fun N =>
        ∀ j ≤ ⌊c * Real.log (N : ℝ)⌋₊,
          |Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)| ≤
            ω N * Real.sqrt (Real.log (N : ℝ))))
      Filter.atTop (nhds 1) := by
  obtain ⟨C, c₁, hC_pos, hc₁_pos, hsup⟩ := collatz_sup_dev_tail hc0 hc1 1 (by omega)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `z > 0` large enough that `C * exp(-c₁ * z^2) ≤ ε / 4`!
  set z : ℝ := max 1 (Real.sqrt (Real.log (4 * C / ε + 1) / c₁) + 1)
  have hz_ge1 : 1 ≤ z := le_max_left _ _
  have hz_pos : 0 < z := by linarith
  have hexp_z : C * Real.exp (-c₁ * z ^ 2) ≤ ε / 4 := by
    have harg : Real.log (4 * C / ε + 1) / c₁ ≤ z ^ 2 := by
      have hz2 : Real.sqrt (Real.log (4 * C / ε + 1) / c₁) ≤ z :=
        le_trans (by linarith) (le_max_right _ _)
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hz2 2
      have hnn : 0 ≤ Real.log (4 * C / ε + 1) / c₁ :=
        div_nonneg (Real.log_nonneg (by
          have hpos : 0 < 4 * C / ε := by positivity
          linarith)) (le_of_lt hc₁_pos)
      rwa [Real.sq_sqrt hnn] at hsq
    have hmul : Real.log (4 * C / ε + 1) ≤ c₁ * z ^ 2 := (div_le_iff₀' hc₁_pos).mp harg
    have he1 : Real.exp (-c₁ * z ^ 2) ≤ 1 / (4 * C / ε + 1) := by
      rw [neg_mul, Real.exp_neg, one_div]
      refine inv_anti₀ (by positivity) ?_
      calc 4 * C / ε + 1 = Real.exp (Real.log (4 * C / ε + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (c₁ * z ^ 2) := Real.exp_le_exp.mpr hmul
    have h2 : 1 / (4 * C / ε + 1) ≤ ε / (4 * C) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hrew : ε * (4 * C / ε + 1) = 4 * C + ε := by field_simp [ne_of_gt hε]
      linarith
    calc C * Real.exp (-c₁ * z ^ 2) ≤ C * (ε / (4 * C)) := mul_le_mul_of_nonneg_left (le_trans he1 h2) (le_of_lt hC_pos)
      _ = ε / 4 := by field_simp [ne_of_gt hC_pos]
  -- Choose `N_ω` so that `∀ N ≥ N_ω, 2 * z ≤ ω N`!
  obtain ⟨N_ω, hNω⟩ := Filter.eventually_atTop.mp (hω.eventually_ge_atTop (2 * z))
  -- Choose `M_cut ≥ 2` so that `4 / M_cut ≤ ε / 4`, i.e., `M_cut := ⌈16 / ε⌉₊ + 2`!
  set M_cut : ℕ := ⌈16 / ε⌉₊ + 2
  have hMcut_ge : 16 / ε ≤ (M_cut : ℝ) := by
    have h1 := Nat.le_ceil (16 / ε); dsimp only [M_cut]; push_cast; linarith
  -- Choose `X₀` large enough that `log X ≥ max (z^2) (max (4 * C / ε) (4 * log M_cut))` and `X ≥ M_cut * max N_ω 2`!
  set L_req : ℝ := max (z ^ 2) (max (4 * C / ε) (4 * Real.log (M_cut : ℝ) + 4))
  set X₀ : ℕ := max (⌈Real.exp L_req⌉₊ + 2) (M_cut * (N_ω + 2))
  refine ⟨X₀, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hL_ge : L_req ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L_req ≤ (X : ℝ) := by
      have hceil := Nat.le_ceil (Real.exp L_req)
      have hle : (⌈Real.exp L_req⌉₊ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show ⌈Real.exp L_req⌉₊ ≤ X by omega)
      linarith
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  set L : ℝ := Real.log (X : ℝ)
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity : (0 : ℝ) < z ^ 2) (le_trans (le_max_left _ _) hL_ge)
  have hL_z2 : z ^ 2 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_C : 4 * C / ε ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge)
  have hL_M : 4 * Real.log (M_cut : ℝ) + 4 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge)
  have hz_le_rtL : z ≤ Real.sqrt L := by
    have := Real.sqrt_le_sqrt hL_z2; rwa [Real.sqrt_sq (le_of_lt hz_pos)] at this
  -- Complement probability `1 - probOddIcc X Good = probOddIcc X (¬ Good)`!
  set Good : ℕ → Prop := fun N =>
    ∀ j ≤ ⌊c * Real.log (N : ℝ)⌋₊,
      |Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)| ≤
        ω N * Real.sqrt (Real.log (N : ℝ))
  have hcompl : 1 - probOddIcc X Good = probOddIcc X (fun N => ¬ Good N) := by
    have hcard_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
    unfold probOddIcc
    have hadd := Finset.card_filter_add_card_filter_not (s := oddIcc X) Good
    have hR : (((oddIcc X).filter Good).card : ℝ) + (((oddIcc X).filter (fun N => ¬ Good N)).card : ℝ) =
        ((oddIcc X).card : ℝ) := by exact_mod_cast hadd
    have hdiv := congrArg (· / ((oddIcc X).card : ℝ)) hR
    rw [add_div, div_self (ne_of_gt hcard_pos)] at hdiv
    have hsub : 1 - (((oddIcc X).filter Good).card : ℝ) / ((oddIcc X).card : ℝ) =
        (((oddIcc X).filter (fun N => ¬ Good N)).card : ℝ) / ((oddIcc X).card : ℝ) := by linarith
    have heq1 : (((oddIcc X).filter Good).card : ℝ) = ((@Finset.filter _ Good (Classical.decPred _) (oddIcc X)).card : ℝ) := by
      congr 2; ext; simp
    have heq2 : (((oddIcc X).filter (fun N => ¬ Good N)).card : ℝ) =
        ((@Finset.filter _ (fun N => ¬ Good N) (Classical.decPred _) (oddIcc X)).card : ℝ) := by
      congr 2; ext; simp
    rw [heq1, heq2] at hsub
    exact hsub
  have hsplit := probOddIcc_le_add_dk (X := X)
    (P := fun N => ¬ Good N)
    (Q := fun N => N ≤ X / M_cut)
    (R := fun N => ∃ j ≤ ⌊c * L⌋₊, z * Real.sqrt L ≤
      |Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)|) (by
      intro N hN hnotG
      by_cases hsmall : N ≤ X / M_cut
      · exact Or.inl hsmall
      · right; push Not at hsmall
        have hN1 : 1 ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1
        have hNX : N ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).2
        have hN_ge_Nω : N_ω ≤ N := by
          have h1 : N_ω + 2 ≤ X / M_cut := by
            rw [Nat.le_div_iff_mul_le (by omega)]; exact le_trans (by rw [mul_comm]) (le_trans (le_max_right _ _) hX)
          omega
        have hωN : 2 * z ≤ ω N := hNω N hN_ge_Nω
        have hlogN_ge : L / 4 ≤ Real.log (N : ℝ) := by
          have hXM : (X : ℝ) / (M_cut : ℝ) ≤ (N : ℝ) := by
            have hnat : X < M_cut * N := by
              have h1 := Nat.lt_div_mul_add (a := X) (b := M_cut) (by omega)
              have h2 : (X / M_cut + 1) * M_cut ≤ N * M_cut := Nat.mul_le_mul_right M_cut hsmall
              linarith [Nat.mul_comm (X / M_cut) M_cut, Nat.mul_comm N M_cut]
            have hR : (X : ℝ) < (M_cut : ℝ) * (N : ℝ) := by exact_mod_cast hnat
            exact le_of_lt ((div_lt_iff₀' (Nat.cast_pos.mpr (by omega : 0 < M_cut))).mpr hR)
          have h1 := Real.log_le_log (by positivity) hXM
          rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))] at h1
          linarith
        have hrt_le : Real.sqrt L ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
          have h1 := Real.sqrt_le_sqrt hlogN_ge
          rw [Real.sqrt_div (le_of_lt hL_pos), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)] at h1
          linarith
        have hlogN_le : Real.log (N : ℝ) ≤ L := Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hNX)
        simp only [Good, not_forall, not_le] at hnotG
        rcases hnotG with ⟨j, hjN, hgt⟩
        refine ⟨j, le_trans hjN (Nat.floor_mono (mul_le_mul_of_nonneg_left hlogN_le (le_of_lt hc0))), ?_⟩
        have hmul1 : z * Real.sqrt L ≤ 2 * z * Real.sqrt (Real.log (N : ℝ)) := by nlinarith
        have hmul2 : 2 * z * Real.sqrt (Real.log (N : ℝ)) ≤ ω N * Real.sqrt (Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hωN (Real.sqrt_nonneg _)
        linarith)
  have hsmall_bd : probOddIcc X (fun N => N ≤ X / M_cut) ≤ ε / 4 := by
    unfold probOddIcc
    have hflt_sub : (oddIcc X).filter (fun N => N ≤ X / M_cut) ⊆ oddIcc (X / M_cut) := by
      intro N hN; rcases Finset.mem_filter.mp hN with ⟨hNI, hle⟩
      rcases Finset.mem_filter.mp hNI with ⟨hIcc, hodd⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, hle⟩, hodd⟩
    have hcard_le : (((oddIcc X).filter (fun N => N ≤ X / M_cut)).card : ℝ) ≤ (((X / M_cut + 1) / 2 : ℕ) : ℝ) := by
      rw [← oddIcc_card_eq]; exact Nat.cast_le.mpr (Finset.card_le_card hflt_sub)
    have hnum_le : (((X / M_cut + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / (M_cut : ℝ) := by
      have hdiv : ((X / M_cut : ℕ) : ℝ) ≤ (X : ℝ) / (M_cut : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < M_cut))]; exact_mod_cast Nat.div_mul_le_self X M_cut
      have h2 : 2 * (((X / M_cut + 1) / 2 : ℕ) : ℝ) ≤ ((X / M_cut : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show 2 * ((X / M_cut + 1) / 2) ≤ X / M_cut + 1 by omega)
      have hge2 : (1 : ℝ) ≤ (X : ℝ) / (M_cut : ℝ) := by
        rw [one_le_div (Nat.cast_pos.mpr (by omega : 0 < M_cut))]
        exact_mod_cast (show M_cut ≤ X by nlinarith [le_trans (le_max_right _ _) hX])
      linarith
    have hden_ge : (X : ℝ) / 4 ≤ ((oddIcc X).card : ℝ) := by
      rw [oddIcc_card_eq]
      have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show X ≤ 2 * ((X + 1) / 2) by omega)
      linarith
    have hden_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hden_pos]
    have h4M : 4 / (M_cut : ℝ) ≤ ε / 4 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < M_cut)) (by norm_num)]
      have := (div_le_iff₀ hε).mp hMcut_ge; linarith
    have hbd : (((oddIcc X).filter (fun N => N ≤ X / M_cut)).card : ℝ) ≤ (ε / 4) * ((oddIcc X).card : ℝ) :=
      calc (((oddIcc X).filter (fun N => N ≤ X / M_cut)).card : ℝ)
          ≤ (X : ℝ) / (M_cut : ℝ) := le_trans hcard_le hnum_le
        _ = (4 / (M_cut : ℝ)) * ((X : ℝ) / 4) := by ring
        _ ≤ (ε / 4) * ((oddIcc X).card : ℝ) := mul_le_mul h4M hden_ge (by positivity) (by positivity)
    have hfeq : ((@Finset.filter _ (fun N => N ≤ X / M_cut) (Classical.decPred _) (oddIcc X)).card : ℝ) =
        (((oddIcc X).filter (fun N => N ≤ X / M_cut)).card : ℝ) := by
      congr 2; ext; simp
    rw [hfeq]; exact hbd
  have hsup_bd := hsup hX2 hz_pos
  have hLeq : Real.log (X : ℝ) = L := rfl
  rw [hLeq] at hsup_bd
  have hmin_eq : min (z ^ 2) (z * Real.sqrt L) = z ^ 2 := min_eq_left (by nlinarith)
  rw [hmin_eq, Nat.cast_one, Real.rpow_neg_one] at hsup_bd
  have hCL_bd : C * (1 / L) ≤ ε / 4 := by
    rw [mul_one_div, div_le_iff₀ hL_pos]
    have := (div_le_iff₀ hε).mp hL_C; linarith
  have hCdiv : C * L⁻¹ ≤ ε / 4 := by simpa [one_div] using hCL_bd
  have hnotG_lt : probOddIcc X (fun N => ¬ Good N) < ε := by
    have h1 : C * (Real.exp (-c₁ * z ^ 2) + L⁻¹) = C * Real.exp (-c₁ * z ^ 2) + C * L⁻¹ := by ring
    linarith [hsplit, hsmall_bd, hsup_bd, hexp_z, hCdiv, h1]
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [probOddIcc_le_one X Good])]
  linarith [hcompl, hnotG_lt]

/-- **Corollary 3.4(c) (`collatz_diffusive_flln_envelope_natDensityOne`) — Diffusive-Scale
Uniform Functional Law of Large Numbers Envelope in Natural Density `1` on ALL `ℕ`**:
For every `0 < c < 1 / log(4/3)` and every diverging `ω : ℕ → ℝ` (`ω(n) → +∞`), the set of ALL
natural numbers `n` satisfying `|log(S^j (stripTwos n)) - log n + j log(4/3)| ≤ ω(n) √(log n)`
uniformly for ALL `j ≤ ⌊c log n⌋₊` has natural density `1` (`HasNatDensityOne`). -/
theorem collatz_diffusive_flln_envelope_natDensityOne {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {ω : ℕ → ℝ} (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n : ℕ =>
      ∀ j ≤ ⌊c * Real.log (n : ℝ)⌋₊,
        |Real.log (syracuseIter j (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)| ≤
          ω n * Real.sqrt (Real.log (n : ℝ))) := by
  set P : ℕ → Prop := fun n =>
    ∀ j ≤ ⌊c * Real.log (n : ℝ)⌋₊,
      |Real.log (syracuseIter j (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)| ≤
        ω n * Real.sqrt (Real.log (n : ℝ))
  -- Lift `collatz_diffusive_flln_envelope_odd_Icc` at `c' := (c + 1 / log(4/3)) / 2` across fixed `2^v`-shells!
  set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'0 : 0 < c' := by dsimp only [c']; have := div_pos one_pos log_four_thirds_pos_dk; linarith
  have hc'1 : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith
  have hc_lt_c' : c < c' := by dsimp only [c']; linarith
  intro M hM
  -- Pick `K₂` with `2 * M ≤ 2 ^ K₂`!
  set K₂ : ℕ := 2 * M + 1
  have h2K₂ : 2 * M ≤ 2 ^ K₂ := by
    have hlt : K₂ < 2 ^ K₂ := Nat.lt_two_pow_self; omega
  -- Define an odd-indexed diverging lower envelope `ω_odd m := min_{v < K₂} (ω (2^v * m) - K₂ log 2) / 2`!
  let ω_odd : ℕ → ℝ := fun m =>
    if h : K₂ = 0 then 0
    else ((Finset.range K₂).inf' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun v => ω (2 ^ v * m)) -
      (K₂ : ℝ) * Real.log 2) / 2
  have hω_odd : Filter.Tendsto ω_odd Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro R
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hω.eventually_ge_atTop (2 * R + (K₂ : ℝ) * Real.log 2))
    refine ⟨N₁, fun m hm => ?_⟩
    have hK₂ne : K₂ ≠ 0 := by omega
    dsimp only [ω_odd]; simp only [hK₂ne, ↓reduceDIte]
    have hinf : 2 * R + (K₂ : ℝ) * Real.log 2 ≤
        (Finset.range K₂).inf' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun v => ω (2 ^ v * m)) := by
      refine Finset.le_inf' _ _ fun v _ => hN₁ (2 ^ v * m) ?_
      have h1 : 1 ≤ 2 ^ v := Nat.one_le_two_pow
      nlinarith
    linarith
  have hodd_lim := collatz_diffusive_flln_envelope_odd_Icc hc'0 hc'1 hω_odd
  set ε : ℝ := 1 / (4 * (M : ℝ))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨Y₀, hY₀⟩ := Metric.tendsto_atTop.mp hodd_lim ε hε_pos
  -- Threshold `m_thr` so `∀ m ≥ m_thr, c * (log m + K₂ log 2) ≤ c' * log m` AND `1 ≤ log m`!
  set m_thr : ℕ := max 3 (⌈Real.exp (max 1 (c * (K₂ : ℝ) * Real.log 2 / (c' - c)))⌉₊ + 1)
  set X₀ : ℕ := max (2 ^ K₂ * max Y₀ 2) (4 * M * 2 ^ K₂ * m_thr + 4 * M)
  refine ⟨X₀, fun X hX => ?_⟩
  -- Decompose `(Icc 1 X).filter (¬ P)` into `v ≥ K₂` (`≤ X / 2^K₂`) and `v < K₂` (odd `m ∈ oddIcc (X / 2^v)`)!
  have hsub_tot : (Finset.Icc 1 X).filter (fun n => ¬ P n) ⊆
      ((Finset.Icc 1 X).filter (fun n => K₂ ≤ twoVal n)) ∪
      (Finset.range K₂).biUnion (fun v =>
        ((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).image (fun m => 2 ^ v * m)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIcc, hnotP⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨hn1, hnX⟩
    by_cases hv : K₂ ≤ twoVal n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hIcc, hv⟩)
    · push Not at hv
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨twoVal n, Finset.mem_range.mpr hv, Finset.mem_image.mpr ⟨stripTwos n, ?_, twoVal_mul_stripTwos n⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨stripTwos_pos (by omega), ?_⟩, ?_⟩, ?_⟩
      · rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm, twoVal_mul_stripTwos n]; exact hnX
      · exact Nat.odd_iff.mpr (stripTwos_mod_two (by omega))
      · rwa [twoVal_mul_stripTwos n]
  have htail_card : ((Finset.Icc 1 X).filter (fun n => K₂ ≤ twoVal n)).card ≤ X / 2 ^ K₂ := by
    have hcardIcc : (Finset.Icc 1 (X / 2 ^ K₂)).card = X / 2 ^ K₂ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [← hcardIcc]
    refine Finset.card_le_card_of_injOn (fun n => n / 2 ^ K₂) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hdvd : 2 ^ K₂ ∣ n := by
        have h1 : 2 ^ K₂ ∣ 2 ^ twoVal n := Nat.pow_dvd_pow 2 hn.2
        rw [← twoVal_mul_stripTwos n]; exact dvd_mul_of_dvd_left h1 _
      rcases hdvd with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        by_contra h0; have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq; omega
      have hdiv : n / 2 ^ K₂ = q := by rw [hq, Nat.mul_div_cancel_left _ (by positivity)]
      rw [hdiv]; exact ⟨hq_pos, by rw [Nat.le_div_iff_mul_le (by positivity), mul_comm, ← hq]; exact hn.1.2⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      have hd1 : 2 ^ K₂ ∣ n₁ := by rw [← twoVal_mul_stripTwos n₁]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hn₁.2) _
      have hd2 : 2 ^ K₂ ∣ n₂ := by rw [← twoVal_mul_stripTwos n₂]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hn₂.2) _
      have h1 := Nat.mul_div_cancel' hd1; have h2 := Nat.mul_div_cancel' hd2
      dsimp only at heq; rw [← h1, ← h2, heq]
  -- Bound each fixed `v < K₂` shell: either `m < m_thr` OR `m` fails the `oddIcc (X / 2^v)` envelope!
  have hshell_card : ∀ v ∈ Finset.range K₂,
      (((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).card : ℝ) ≤
        (m_thr : ℝ) + ε * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
    intro v hv
    have hvlt : v < K₂ := Finset.mem_range.mp hv
    set Yv : ℕ := X / 2 ^ v
    have hYv_ge : Y₀ ≤ Yv := by
      have h2v_le : 2 ^ v ≤ 2 ^ K₂ := Nat.pow_le_pow_right (by decide) (le_of_lt hvlt)
      have hmul : 2 ^ v * Y₀ ≤ X := by
        calc 2 ^ v * Y₀ ≤ 2 ^ K₂ * max Y₀ 2 := Nat.mul_le_mul h2v_le (le_max_left _ _)
          _ ≤ X₀ := le_max_left _ _
          _ ≤ X := hX
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hmul)
    have hYv_pos : 1 ≤ Yv := by
      have h2v_le : 2 ^ v ≤ 2 ^ K₂ := Nat.pow_le_pow_right (by decide) (le_of_lt hvlt)
      have hmul : 2 ^ v * 2 ≤ X := by
        calc 2 ^ v * 2 ≤ 2 ^ K₂ * max Y₀ 2 := Nat.mul_le_mul h2v_le (le_max_right _ _)
          _ ≤ X₀ := le_max_left _ _
          _ ≤ X := hX
      have : 2 ≤ Yv := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hmul)
      omega
    set Good_odd : ℕ → Prop := fun m =>
      ∀ j ≤ ⌊c' * Real.log (m : ℝ)⌋₊,
        |Real.log (syracuseIter j m : ℝ) - Real.log (m : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)| ≤
          ω_odd m * Real.sqrt (Real.log (m : ℝ))
    have hsub_v : (oddIcc Yv).filter (fun m => ¬ P (2 ^ v * m)) ⊆
        Finset.range m_thr ∪ (oddIcc Yv).filter (fun m => ¬ Good_odd m) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hnotP⟩
      by_cases hm_sm : m < m_thr
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hm_sm)
      · push Not at hm_sm
        apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hmI, fun hG => hnotP ?_⟩
        -- Show `Good_odd m` + `m_thr ≤ m` implies `P (2 ^ v * m)`!
        have hm_odd : Odd m := (Finset.mem_filter.mp hmI).2
        have hm_mod2 : m % 2 = 1 := Nat.odd_iff.mp hm_odd
        have hst_eq : stripTwos (2 ^ v * m) = m := by
          have hst_pow : ∀ k : ℕ, stripTwos (2 ^ k * m) = m := by
            intro k; induction k with
            | zero => simp [stripTwos_odd_self hm_mod2]
            | succ k ih =>
                have hne : 2 ^ (k + 1) * m ≠ 0 := by
                  have hmpos : 0 < m := by omega
                  positivity
                have hev : (2 ^ (k + 1) * m) % 2 = 0 := by
                  rw [pow_succ, mul_assoc, mul_left_comm]; exact Nat.mul_mod_right 2 _
                rw [stripTwos_even hne hev, show 2 ^ (k + 1) * m / 2 = 2 ^ k * m by
                  rw [pow_succ, mul_assoc, mul_left_comm, Nat.mul_div_cancel_left _ (by norm_num)]]
                exact ih
          exact hst_pow v
        have hlogm_ge : max 1 (c * (K₂ : ℝ) * Real.log 2 / (c' - c)) ≤ Real.log (m : ℝ) := by
          have h1 : Real.exp (max 1 (c * (K₂ : ℝ) * Real.log 2 / (c' - c))) ≤ (m : ℝ) := by
            have hceil := Nat.le_ceil (Real.exp (max 1 (c * (K₂ : ℝ) * Real.log 2 / (c' - c))))
            have hle : (⌈Real.exp (max 1 (c * (K₂ : ℝ) * Real.log 2 / (c' - c)))⌉₊ : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast (show ⌈Real.exp (max 1 (c * (K₂ : ℝ) * Real.log 2 / (c' - c)))⌉₊ ≤ m by omega)
            linarith
          have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
        have hlogm_ge1 : 1 ≤ Real.log (m : ℝ) := le_trans (le_max_left _ _) hlogm_ge
        have hlog_eq : Real.log ((2 ^ v * m : ℕ) : ℝ) = (v : ℝ) * Real.log 2 + Real.log (m : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
            Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (by omega)), Real.log_pow]
        have hlog_le : c * Real.log ((2 ^ v * m : ℕ) : ℝ) ≤ c' * Real.log (m : ℝ) := by
          rw [hlog_eq]
          have h1 : c * (K₂ : ℝ) * Real.log 2 / (c' - c) ≤ Real.log (m : ℝ) := le_trans (le_max_right _ _) hlogm_ge
          have h2 : c * (K₂ : ℝ) * Real.log 2 ≤ (c' - c) * Real.log (m : ℝ) := (div_le_iff₀' (by linarith)).mp h1
          have hv_le : (v : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.mpr (le_of_lt hvlt)
          have h3 : c * ((v : ℝ) * Real.log 2) ≤ c * (K₂ : ℝ) * Real.log 2 := by
            have := mul_le_mul_of_nonneg_right hv_le (le_of_lt log_two_pos_dk); nlinarith
          linarith
        intro j hj
        rw [hst_eq]
        have hj' : j ≤ ⌊c' * Real.log (m : ℝ)⌋₊ := le_trans hj (Nat.floor_mono hlog_le)
        have hGj := hG j hj'
        have hK₂ne : K₂ ≠ 0 := by omega
        have hω_le : 2 * ω_odd m + (K₂ : ℝ) * Real.log 2 ≤ ω (2 ^ v * m) := by
          dsimp only [ω_odd]; simp only [hK₂ne, ↓reduceDIte]
          have hinf_le := Finset.inf'_le (f := fun w => ω (2 ^ w * m)) (Finset.mem_range.mpr hvlt)
          linarith
        have hrt_mono : Real.sqrt (Real.log (m : ℝ)) ≤ Real.sqrt (Real.log ((2 ^ v * m : ℕ) : ℝ)) := by
          apply Real.sqrt_le_sqrt; rw [hlog_eq]
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) v) (le_of_lt log_two_pos_dk)]
        have hrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (m : ℝ)) := by
          have := Real.sqrt_le_sqrt hlogm_ge1; rwa [Real.sqrt_one] at this
        have hv_log : (v : ℝ) * Real.log 2 ≤ (K₂ : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hvlt)) (le_of_lt log_two_pos_dk)
        have htri : |Real.log (syracuseIter j m : ℝ) - Real.log ((2 ^ v * m : ℕ) : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)| ≤
            |Real.log (syracuseIter j m : ℝ) - Real.log (m : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)| + (v : ℝ) * Real.log 2 := by
          rw [hlog_eq]
          have hrew : Real.log (syracuseIter j m : ℝ) - ((v : ℝ) * Real.log 2 + Real.log (m : ℝ)) + (j : ℝ) * Real.log (4 / 3 : ℝ) =
              (Real.log (syracuseIter j m : ℝ) - Real.log (m : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) - (v : ℝ) * Real.log 2 := by ring
          rw [hrew]
          have h1 := abs_sub (Real.log (syracuseIter j m : ℝ) - Real.log (m : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ))
            ((v : ℝ) * Real.log 2)
          rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt log_two_pos_dk))] at h1
          exact h1
        have hω_odd_nn : 0 ≤ ω_odd m := by
          have h0 : (0 : ℝ) ≤ ω_odd m * Real.sqrt (Real.log (m : ℝ)) := le_trans (abs_nonneg _) hGj
          exact nonneg_of_mul_nonneg_left h0 (by linarith)
        have h1 : ω_odd m * Real.sqrt (Real.log (m : ℝ)) + (v : ℝ) * Real.log 2 ≤
            (2 * ω_odd m + (K₂ : ℝ) * Real.log 2) * Real.sqrt (Real.log (m : ℝ)) := by
          have hK2log_nn : 0 ≤ (K₂ : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt log_two_pos_dk)
          nlinarith only [hrt_ge1, hω_odd_nn, hv_log, hK2log_nn]
        have h2 : (2 * ω_odd m + (K₂ : ℝ) * Real.log 2) * Real.sqrt (Real.log (m : ℝ)) ≤
            ω (2 ^ v * m) * Real.sqrt (Real.log ((2 ^ v * m : ℕ) : ℝ)) := by
          have hnn : 0 ≤ 2 * ω_odd m + (K₂ : ℝ) * Real.log 2 := by have := log_two_pos_dk; positivity
          exact mul_le_mul hω_le hrt_mono (Real.sqrt_nonneg _) (le_trans hnn hω_le)
        exact le_trans htri (le_trans (add_le_add hGj le_rfl) (le_trans h1 h2))
    have hbad_v : (((oddIcc Yv).filter (fun m => ¬ Good_odd m)).card : ℝ) ≤ ε * ((oddIcc Yv).card : ℝ) := by
      have hdist := hY₀ Yv hYv_ge
      rw [Real.dist_eq] at hdist
      have hcard_pos : (0 : ℝ) < ((oddIcc Yv).card : ℝ) := by rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
      have hcompl : 1 - probOddIcc Yv Good_odd = (((oddIcc Yv).filter (fun m => ¬ Good_odd m)).card : ℝ) / ((oddIcc Yv).card : ℝ) := by
        unfold probOddIcc
        have hadd := Finset.card_filter_add_card_filter_not (s := oddIcc Yv) Good_odd
        have hR : (((oddIcc Yv).filter Good_odd).card : ℝ) + (((oddIcc Yv).filter (fun m => ¬ Good_odd m)).card : ℝ) =
            ((oddIcc Yv).card : ℝ) := by exact_mod_cast hadd
        have hdiv := congrArg (· / ((oddIcc Yv).card : ℝ)) hR
        rw [add_div, div_self (ne_of_gt hcard_pos)] at hdiv
        have hsub : 1 - (((oddIcc Yv).filter Good_odd).card : ℝ) / ((oddIcc Yv).card : ℝ) =
            (((oddIcc Yv).filter (fun m => ¬ Good_odd m)).card : ℝ) / ((oddIcc Yv).card : ℝ) := by linarith
        have heq1 : (((oddIcc Yv).filter Good_odd).card : ℝ) =
            ((@Finset.filter _ Good_odd (Classical.decPred _) (oddIcc Yv)).card : ℝ) := by
          congr 2; ext; simp
        rw [heq1] at hsub
        exact hsub
      have hlt : (((oddIcc Yv).filter (fun m => ¬ Good_odd m)).card : ℝ) / ((oddIcc Yv).card : ℝ) < ε := by
        have := (abs_lt.mp hdist).1; linarith
      exact le_of_lt ((div_lt_iff₀ hcard_pos).mp hlt)
    have hcard_nat : ((oddIcc Yv).filter (fun m => ¬ P (2 ^ v * m))).card ≤
        m_thr + ((oddIcc Yv).filter (fun m => ¬ Good_odd m)).card := by
      have h1 := le_trans (Finset.card_le_card hsub_v) (Finset.card_union_le _ _)
      rwa [Finset.card_range] at h1
    have hcard_R : (((oddIcc Yv).filter (fun m => ¬ P (2 ^ v * m))).card : ℝ) ≤
        (m_thr : ℝ) + (((oddIcc Yv).filter (fun m => ¬ Good_odd m)).card : ℝ) := by exact_mod_cast hcard_nat
    linarith
  have hsum_odd_le : ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (Finset.range K₂ : Set ℕ) (fun v => (oddIcc (X / 2 ^ v)).image (fun m => 2 ^ v * m)) := by
      intro v₁ _ v₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro n h1 h2
      rcases Finset.mem_image.mp h1 with ⟨m₁, hm₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨m₂, hm₂, heq⟩
      have ho1 : m₁ % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hm₁).2
      have ho2 : m₂ % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hm₂).2
      have hv_eq : ∀ k m, m % 2 = 1 → twoVal (2 ^ k * m) = k := by
        intro k m hm; induction k with
        | zero => simp [twoVal_odd hm]
        | succ k ih =>
            have hne0 : 2 ^ (k + 1) * m ≠ 0 := by
              have hmpos : 0 < m := by omega
              positivity
            have hev : (2 ^ (k + 1) * m) % 2 = 0 := by
              rw [pow_succ, mul_assoc, mul_left_comm]; exact Nat.mul_mod_right 2 _
            rw [twoVal_even hne0 hev, show 2 ^ (k + 1) * m / 2 = 2 ^ k * m by
              rw [pow_succ, mul_assoc, mul_left_comm, Nat.mul_div_cancel_left _ (by norm_num)], ih]
      have h1v := hv_eq v₁ m₁ ho1; have h2v := hv_eq v₂ m₂ ho2
      rw [heq] at h2v; exact hne (h1v.symm.trans h2v)
    have hsub_X : (Finset.range K₂).biUnion (fun v => (oddIcc (X / 2 ^ v)).image (fun m => 2 ^ v * m)) ⊆ Finset.Icc 1 X := by
      intro n hn; rcases Finset.mem_biUnion.mp hn with ⟨v, _, hnv⟩
      rcases Finset.mem_image.mp hnv with ⟨m, hm, rfl⟩
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1 with ⟨hm1, hmX⟩
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos (by positivity) hm1, ?_⟩
      have := (Nat.le_div_iff_mul_le (by positivity)).mp hmX; linarith [Nat.mul_comm m (2 ^ v)]
    have hcard_eq : ∀ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).image (fun m => 2 ^ v * m)).card = (oddIcc (X / 2 ^ v)).card := by
      intro v _; exact Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (by positivity) h)
    have hnat : ∑ v ∈ Finset.range K₂, (oddIcc (X / 2 ^ v)).card ≤ X := by
      calc ∑ v ∈ Finset.range K₂, (oddIcc (X / 2 ^ v)).card
          = ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).image (fun m => 2 ^ v * m)).card :=
            Finset.sum_congr rfl fun v hv => (hcard_eq v hv).symm
        _ = ((Finset.range K₂).biUnion (fun v => (oddIcc (X / 2 ^ v)).image (fun m => 2 ^ v * m))).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.Icc 1 X).card := Finset.card_le_card hsub_X
        _ = X := by rw [Nat.card_Icc]; omega
    rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hnat
  have htot_nat : ((Finset.Icc 1 X).filter (fun n => ¬ P n)).card ≤
      X / 2 ^ K₂ + ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).card := by
    calc ((Finset.Icc 1 X).filter (fun n => ¬ P n)).card
        ≤ ((Finset.Icc 1 X).filter (fun n => K₂ ≤ twoVal n)).card +
            ((Finset.range K₂).biUnion (fun v => ((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).image (fun m => 2 ^ v * m))).card :=
          le_trans (Finset.card_le_card hsub_tot) (Finset.card_union_le _ _)
      _ ≤ X / 2 ^ K₂ + ∑ v ∈ Finset.range K₂,
            (((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).image (fun m => 2 ^ v * m)).card :=
          Nat.add_le_add htail_card Finset.card_biUnion_le
      _ ≤ X / 2 ^ K₂ + ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Finset.card_image_le) _
  have htot_R : (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) ≤
      (X : ℝ) / (2 * (M : ℝ)) + (K₂ : ℝ) * (m_thr : ℝ) + ε * (X : ℝ) := by
    have h1 : (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) ≤
        ((X / 2 ^ K₂ : ℕ) : ℝ) + ∑ v ∈ Finset.range K₂, (((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).card : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr htot_nat; rwa [Nat.cast_add, Nat.cast_sum] at this
    have hdiv_le : ((X / 2 ^ K₂ : ℕ) : ℝ) ≤ (X : ℝ) / (2 * (M : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hnat : (X / 2 ^ K₂) * (2 * M) ≤ X := by
        calc (X / 2 ^ K₂) * (2 * M) ≤ (X / 2 ^ K₂) * 2 ^ K₂ := Nat.mul_le_mul_left _ h2K₂
          _ ≤ X := Nat.div_mul_le_self X (2 ^ K₂)
      exact_mod_cast hnat
    have hsum_bd : ∑ v ∈ Finset.range K₂, (((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).card : ℝ) ≤
        (K₂ : ℝ) * (m_thr : ℝ) + ε * (X : ℝ) := by
      calc _ ≤ ∑ v ∈ Finset.range K₂, ((m_thr : ℝ) + ε * ((oddIcc (X / 2 ^ v)).card : ℝ)) := Finset.sum_le_sum hshell_card
        _ = (K₂ : ℝ) * (m_thr : ℝ) + ε * ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
        _ ≤ (K₂ : ℝ) * (m_thr : ℝ) + ε * (X : ℝ) := by linarith [mul_le_mul_of_nonneg_left hsum_odd_le (le_of_lt hε_pos)]
    linarith
  have hKm_le : (M : ℝ) * ((K₂ : ℝ) * (m_thr : ℝ)) ≤ (X : ℝ) / 4 := by
    have hK₂_le : K₂ ≤ 2 ^ K₂ := le_of_lt Nat.lt_two_pow_self
    have hnat : 4 * M * (K₂ * m_thr) ≤ X := by
      calc 4 * M * (K₂ * m_thr) ≤ 4 * M * (2 ^ K₂ * m_thr) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK₂_le)
        _ = 4 * M * 2 ^ K₂ * m_thr := by ring
        _ ≤ X₀ := by omega
        _ ≤ X := hX
    have hR : 4 * (M : ℝ) * ((K₂ : ℝ) * (m_thr : ℝ)) ≤ (X : ℝ) := by exact_mod_cast hnat
    linarith
  have hM_tot : (M : ℝ) * (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) ≤ (X : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left htot_R (Nat.cast_nonneg M)
    have h1 : (M : ℝ) * ((X : ℝ) / (2 * (M : ℝ))) = (X : ℝ) / 2 := by field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hM)]
    have h2 : (M : ℝ) * (ε * (X : ℝ)) = (X : ℝ) / 4 := by dsimp only [ε]; field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hM)]
    linarith
  have hM_nat : M * ((Finset.Icc 1 X).filter (fun n => ¬ P n)).card ≤ X := by
    exact_mod_cast hM_tot
  refine le_trans (Nat.mul_le_mul_left M (le_of_eq ?_)) hM_nat
  congr 1; ext; simp

end Tier2TightnessAndDiffusiveFLLN
