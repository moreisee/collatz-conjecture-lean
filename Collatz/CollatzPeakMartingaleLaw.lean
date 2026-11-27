module

public import Collatz.Core
public import Collatz.Density
public import Collatz.TaoReduction
public import Collatz.CollatzMultiBlockTV
public import Collatz.CollatzDonskerTightness

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Syracuse Martingale, Unconditional Two-Sided Cramér–Lundberg Pareto-`1` Peak-Ratio Laws,
# and Exact `p_c = 1` Peak-Moment Phase Transition for Collatz

Building strictly on committed `Collatz.Core`, `Collatz.Density`, `Collatz.TaoReduction`,
`Collatz.CollatzMultiBlockTV`, and `Collatz.CollatzDonskerTightness` using purely finite sums and
elementary real analysis, this module establishes:

1. **§1 Exact Syracuse Martingale `Z_j = 3^j / 2^{S_j}` & Finite-Sum Optional Stopping**:
   - Exact finite-box martingale expectation `∑ p(u) Z_m(u) = (1 - 4^{-B})^m` and exact finite-sum
     Optional Stopping identity at the first hitting time `τ_R(u) = min {j ≤ m | Z_j(u) ≥ R}`
     exploiting the exact factorization `1 - 4^{-B} = (1 - 2^{-B})(1 + 2^{-B})`.
   - Doob maximal upper bound `syrTupleLaw_peak_le_inv`: `syrPeakProb m R ≤ 1 / R` for all `R > 0`.
   - Exact overshoot-controlled lower bound `syrTupleLaw_peak_ge_two_thirds_inv` via `Z_{τ_R} < (3/2) R`
     and exact exponential `L^{1/2}` decay `𝔼[√Z_m] ≤ (√3 / (2√2 - 1))^m`, yielding the exact
     Cramér–Lundberg Pareto-`1` sandwich `2 / (3 R) ≤ syrPeakLimit R ≤ 1 / R` for all `R ≥ 1`.
2. **§2 Unconditional Two-Sided Pareto-`1` Peak-Ratio Law for Syracuse `4.82×` Past Terras**:
   - Single-shot `2`-adic CRT tuple transfer on `oddIcc X`, orbit-error absorption via
     `probOddIcc_log_orbit_approx`, and late-peak elimination via
     `collatz_diffusive_flln_envelope_odd_Icc`, proving `syracuse_peak_pareto_continuity_bounds`,
     `syracuse_peak_pareto_sandwich_odd_Icc` (`2 / (3 R) - ε ≤ ... ≤ 1 / R + ε`), and
     `syracuse_peak_pareto_continuity_limit` across every horizon `0 < c < 1 / log(4/3)`.
3. **§3 Exact Two-Sided Pareto-`1` Peak-Ratio Laws for Standard & Compressed Collatz on ALL `[1, X]`**:
   - Exact odd-orbit peak correspondence between `syracuseIter`, `collatzIter`, and `compIter`,
     lifted to all `n = 2^v * m ∈ [1, X]` via dyadic `2^v`-shells (`∑ 2^{-(v+1)} 2^{-v} = 2/3`),
     proving `standard_collatz_peak_pareto_Icc` (`4 / (3 R) ≤ ... ≤ 2 / R` for `R > 3`,
     `0 < c_C < 3 / log(4/3)`) and `compressed_collatz_peak_pareto_Icc` (`2 / (3 R) ≤ ... ≤ 1 / R`
     for `R > 3/2`, `0 < c_T < 2 / log(4/3)`).
4. **§4 Exact `p_c = 1` Peak-Ratio Moment Phase Transition**:
   - Subcritical `0 < p < 1`: uniform dyadic layer-cake `L^p` boundedness both for truncated peaks
     across ALL `0 < c < 1 / log(4/3)` (`syrPeakRatio_trunc_Lp_bounded_of_lt_one`) and for
     untruncated raw `L^p` moments on the `2`-adic horizon `0 < c < 1 / (8 log 2)`
     (`syrPeakRatio_Lp_bounded_of_lt_one`).
   - Critical & supercritical `p ≥ 1`: exact harmonic divergence `→ +∞` for both Syracuse
     (`syrPeakRatio_mean_tendsto_atTop`) and Standard Collatz on ALL `[1, X]`
     (`collatzPeakRatio_mean_tendsto_atTop`).
5. **§5 `HasNatDensityOne` Sharp Maximal Excursion Threshold**:
   - `collatz_peak_sublinear_natDensityOne`: for every `0 < c_C < 3 / log(4/3)` and every diverging
     `g(n) → ∞`, almost all `n` satisfy `∀ k ≤ ⌊c_C log n⌋₊, collatzIter k n ≤ g(n) * n`.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## §1. Exact Syracuse Martingale `Z_j = 3^j / 2^{S_j}` & Finite-Sum Optional Stopping
-/

section SyracuseMartingaleAndOptionalStopping

/-- The multiplicative Syracuse martingale `Z_j(u) = 3^j / 2^{∑_{i < j} u_i}` evaluated on a
valuation list `u : List ℕ`. -/
noncomputable def syrMart (j : ℕ) (u : List ℕ) : ℝ :=
  (3 : ℝ) ^ j / (2 : ℝ) ^ ((u.take j).sum)

theorem syrMart_zero (u : List ℕ) : syrMart 0 u = 1 := by
  simp [syrMart]

theorem syrMart_pos (j : ℕ) (u : List ℕ) : 0 < syrMart j u := by
  unfold syrMart; positivity

theorem syrMart_nonneg (j : ℕ) (u : List ℕ) : 0 ≤ syrMart j u :=
  (syrMart_pos j u).le

/-- Exact `m`-step peak-exceedance probability under the i.i.d. `Geom(1/2)^m` Syracuse tuple law:
`syrPeakProb m R = syrTupleLaw m (fun u => ∃ j ≤ m, R ≤ syrMart j u)`. -/
noncomputable def syrPeakProb (m : ℕ) (R : ℝ) : ℝ :=
  syrTupleLaw m (fun u => ∃ j ≤ m, R ≤ syrMart j u)

theorem syrPeakProb_nonneg (m : ℕ) (R : ℝ) : 0 ≤ syrPeakProb m R :=
  syrTupleLaw_nonneg m _

theorem syrPeakProb_le_one (m : ℕ) (R : ℝ) : syrPeakProb m R ≤ 1 :=
  syrTupleLaw_le_one m _

theorem syrPeakProb_anti_R (m : ℕ) {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    syrPeakProb m R₂ ≤ syrPeakProb m R₁ :=
  syrTupleLaw_mono m fun _ ⟨j, hj, hR⟩ => ⟨j, hj, le_trans h hR⟩

/-- Finite-box probability on `Fin m → Fin B` (with entry `a_i = (u i).val + 1 ∈ {1, ..., B}`
and exact weight `geomTupleWeight u = ∏ i, (1/2)^(a_i)`). -/
private noncomputable def boxProb (m B : ℕ) (P : List ℕ → Prop) : ℝ :=
  ∑ u ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
      (fun u => P (List.ofFn (fun i : Fin m => (u i).val + 1))),
    geomTupleWeight u

private theorem geomTupleWeight_eq_pow_sum {m B : ℕ} (u : Fin m → Fin B) :
    geomTupleWeight u = (1 / 2 : ℝ) ^ (∑ i : Fin m, ((u i).val + 1)) := by
  unfold geomTupleWeight
  rfl

private theorem list_sum_ofFn_mart {m : ℕ} (f : Fin m → ℕ) :
    (List.ofFn f).sum = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private theorem syrTupleLawTrunc_le_boxProb {m L B : ℕ} (hm : 1 ≤ m) (hLB : L ≤ B)
    (P : List ℕ → Prop) :
    syrTupleLawTrunc m P L ≤ boxProb m B P := by
  unfold syrTupleLawTrunc boxProb
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  have hterm : ∀ S ∈ Finset.range L,
      ∑ _u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
          (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
        (1 / 2 : ℝ) ^ S =
      ∑ v ∈ ((Finset.univ : Finset (Fin m → Fin B)).filter
          (fun v => P (List.ofFn (fun i : Fin m => (v i).val + 1)))).filter
          (fun v => (∑ i : Fin m, ((v i).val + 1)) = S),
        geomTupleWeight v := by
    intro S hS
    have hSL : S < L := Finset.mem_range.mp hS
    have hSB : S < B := lt_of_lt_of_le hSL hLB
    refine Finset.sum_bij (fun u _ => fun i => ⟨(u i).val, lt_trans (u i).isLt hSB⟩) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨hu.2, hu.1⟩
    · intro u₁ _ u₂ _ heq
      funext i
      have hi := congrArg Fin.val (congrFun heq i)
      dsimp only at hi
      exact Fin.ext hi
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hv_lt : ∀ i : Fin m, (v i).val < S := by
        intro i
        have hle : (v i).val + 1 ≤ ∑ j : Fin m, ((v j).val + 1) :=
          Finset.single_le_sum (f := fun j : Fin m => (v j).val + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      refine ⟨fun i => ⟨(v i).val, hv_lt i⟩, ?_, by funext i; exact Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hv.2, hv.1⟩
    · intro u hu
      have hsum : (∑ i : Fin m, ((u i).val + 1)) = S := (Finset.mem_filter.mp hu).2.1
      rw [geomTupleWeight_eq_pow_sum]
      simp only [hsum]
  rw [Finset.sum_congr rfl hterm]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := ((Finset.univ : Finset (Fin m → Fin B)).filter
        (fun v => P (List.ofFn (fun i : Fin m => (v i).val + 1)))).filter
        (fun v => (∑ i : Fin m, ((v i).val + 1)) < L))
    (t := Finset.range L)
    (g := fun v : Fin m → Fin B => ∑ i : Fin m, ((v i).val + 1))
    (f := geomTupleWeight)
    (fun v hv => Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
  have hcongr :
      ∑ S ∈ Finset.range L,
        ∑ v ∈ ((Finset.univ : Finset (Fin m → Fin B)).filter
            (fun v => P (List.ofFn (fun i : Fin m => (v i).val + 1)))).filter
            (fun v => (∑ i : Fin m, ((v i).val + 1)) = S),
          geomTupleWeight v =
      ∑ v ∈ ((Finset.univ : Finset (Fin m → Fin B)).filter
          (fun v => P (List.ofFn (fun i : Fin m => (v i).val + 1)))).filter
          (fun v => (∑ i : Fin m, ((v i).val + 1)) < L),
        geomTupleWeight v := by
    rw [← hfib]
    refine Finset.sum_congr rfl fun S hS => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hSL : S < L := Finset.mem_range.mp hS
    exact ⟨fun ⟨hP, hEq⟩ => ⟨⟨hP, hEq ▸ hSL⟩, hEq⟩, fun ⟨⟨hP, _⟩, hEq⟩ => ⟨hP, hEq⟩⟩
  rw [hcongr]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => by unfold geomTupleWeight; positivity

private theorem boxProb_le_syrTupleLawTrunc {m B : ℕ} (hm : 1 ≤ m) (P : List ℕ → Prop) :
    boxProb m B P ≤ syrTupleLawTrunc m P (m * B + 1) := by
  unfold boxProb syrTupleLawTrunc
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  have hmaps : ∀ u ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
      (fun u => P (List.ofFn (fun i : Fin m => (u i).val + 1))),
      (∑ i : Fin m, ((u i).val + 1)) ∈ Finset.range (m * B + 1) := by
    intro u _
    rw [Finset.mem_range]
    have hle : ∑ i : Fin m, ((u i).val + 1) ≤ ∑ _i : Fin m, B :=
      Finset.sum_le_sum fun i _ => (u i).isLt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun S _ => ?_
  have hle :
      ∑ u ∈ ((Finset.univ : Finset (Fin m → Fin B)).filter
          (fun u => P (List.ofFn (fun i : Fin m => (u i).val + 1)))).filter
          (fun u => (∑ i : Fin m, ((u i).val + 1)) = S),
        geomTupleWeight u ≤
      ∑ _v ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
          (fun v => (∑ i : Fin m, ((v i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (v i).val + 1))),
        (1 / 2 : ℝ) ^ S := by
    have hinj :
        ∑ u ∈ ((Finset.univ : Finset (Fin m → Fin B)).filter
            (fun u => P (List.ofFn (fun i : Fin m => (u i).val + 1)))).filter
            (fun u => (∑ i : Fin m, ((u i).val + 1)) = S),
          geomTupleWeight u =
        ∑ v ∈ (((Finset.univ : Finset (Fin m → Fin B)).filter
            (fun u => P (List.ofFn (fun i : Fin m => (u i).val + 1)))).filter
            (fun u => (∑ i : Fin m, ((u i).val + 1)) = S)).attach.image
            (fun ⟨u, hu⟩ => (fun i : Fin m => (⟨(u i).val, by
              have hsum := (Finset.mem_filter.mp hu).2
              have hle' : (u i).val + 1 ≤ ∑ j : Fin m, ((u j).val + 1) :=
                Finset.single_le_sum (f := fun j : Fin m => (u j).val + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega⟩ : Fin S))),
          (1 / 2 : ℝ) ^ S := by
      rw [Finset.sum_image]
      · rw [← Finset.sum_attach]
        refine Finset.sum_congr rfl fun ⟨u, hu⟩ _ => ?_
        rw [geomTupleWeight_eq_pow_sum, (Finset.mem_filter.mp hu).2]
      · intro ⟨u₁, _⟩ _ ⟨u₂, _⟩ _ heq
        apply Subtype.ext; funext i
        have hi := congrArg Fin.val (congrFun heq i)
        dsimp only at hi
        exact Fin.ext hi
    rw [hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨u, hu⟩, _, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu.2, hu.1⟩
  exact hle

private theorem syrTupleLawTrunc_le_syrTupleLaw_mart (m : ℕ) (P : List ℕ → Prop) (L : ℕ) :
    syrTupleLawTrunc m P L ≤ syrTupleLaw m P := by
  have hbdd : BddAbove (Set.range (syrTupleLawTrunc m P)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨L', rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · unfold syrTupleLawTrunc; simp only [↓reduceIte]; split_ifs <;> norm_num
    · unfold syrTupleLawTrunc; simp only [show m ≠ 0 by omega, ↓reduceIte]
      have hle : ∑ S ∈ Finset.range L',
          ∑ _u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
              (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
            (1 / 2 : ℝ) ^ S ≤ ∑ S ∈ Finset.range L', syrSumProb m S := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [syrSumProb_eq_trunc hm le_rfl]
        have hwt : ∀ u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
            (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
            (1 / 2 : ℝ) ^ S = geomTupleWeight u := fun u hu => by
          rw [geomTupleWeight_eq_pow_sum, (Finset.mem_filter.mp hu).2.1]
        rw [Finset.sum_congr rfl hwt]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩)
          fun _ _ _ => by unfold geomTupleWeight; positivity
      exact le_trans hle (sum_syrSumProb_le_one m L')
  exact le_csSup hbdd ⟨L, rfl⟩

private theorem boxProb_le_syrTupleLaw {m B : ℕ} (hm : 1 ≤ m) (P : List ℕ → Prop) :
    boxProb m B P ≤ syrTupleLaw m P :=
  le_trans (boxProb_le_syrTupleLawTrunc hm P) (syrTupleLawTrunc_le_syrTupleLaw_mart m P (m * B + 1))

private theorem tendsto_boxProb_syrTupleLaw {m : ℕ} (hm : 1 ≤ m) (P : List ℕ → Prop) :
    Filter.Tendsto (fun B : ℕ => boxProb m B P) Filter.atTop (nhds (syrTupleLaw m P)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- By definition of `sSup`, there exists `L` with `syrTupleLaw m P - ε / 2 < syrTupleLawTrunc m P L`:
  have hex : ∃ L : ℕ, syrTupleLaw m P - ε / 2 < syrTupleLawTrunc m P L := by
    by_contra h
    push Not at h
    have hle : syrTupleLaw m P ≤ syrTupleLaw m P - ε / 2 := by
      unfold syrTupleLaw
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨L, rfl⟩; exact h L
    linarith only [hle, hε]
  rcases hex with ⟨L, hL⟩
  refine ⟨L, fun B hLB => ?_⟩
  have h1 : syrTupleLawTrunc m P L ≤ boxProb m B P := syrTupleLawTrunc_le_boxProb hm hLB P
  have h2 : boxProb m B P ≤ syrTupleLaw m P := boxProb_le_syrTupleLaw hm P
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hL, h1, hε], by linarith only [h2, hε]⟩

/-- Exact geometric sum `∑ a : Fin B, (1 / 2)^(a + 1) = 1 - (1 / 2)^B`. -/
private theorem sum_half_pow_fin (B : ℕ) :
    ∑ a : Fin B, (1 / 2 : ℝ) ^ (a.val + 1) = 1 - (1 / 2 : ℝ) ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]; ring

/-- Exact quadratic geometric sum `∑ a : Fin B, (1 / 2)^(a + 1) * (3 / 2^(a + 1)) = 1 - (1 / 4)^B`. -/
private theorem sum_three_quarter_pow_fin (B : ℕ) :
    ∑ a : Fin B, (1 / 2 : ℝ) ^ (a.val + 1) * (3 / (2 : ℝ) ^ (a.val + 1)) = 1 - (1 / 4 : ℝ) ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hterm : (1 / 2 : ℝ) ^ (B + 1) * (3 / (2 : ℝ) ^ (B + 1)) = 3 * (1 / 4 : ℝ) ^ (B + 1) := by
      rw [div_eq_mul_inv (3 : ℝ), ← inv_pow, ← one_div, mul_left_comm, ← mul_pow]; norm_num
    rw [hterm, pow_succ]; ring

/-- Exact `L^{1/2}` contraction factor `ρ_mart := √3 / (2√2 - 1) < 1`. -/
private noncomputable def rhoMart : ℝ :=
  Real.sqrt 3 / (2 * Real.sqrt 2 - 1)

private theorem two_sqrt_two_sub_one_pos : 0 < 2 * Real.sqrt 2 - 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith only [h1]

private theorem rhoMart_pos : 0 < rhoMart :=
  div_pos (Real.sqrt_pos.mpr (by norm_num)) two_sqrt_two_sub_one_pos

private theorem rhoMart_lt_one : rhoMart < 1 := by
  unfold rhoMart
  rw [div_lt_one two_sqrt_two_sub_one_pos]
  have hsq3 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : (Real.sqrt 3 + 1) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]
    linarith only [hsq3]
  have hlt : Real.sqrt 3 + 1 < 2 * Real.sqrt 2 := by
    nlinarith only [hsq, Real.sqrt_nonneg 3, Real.sqrt_nonneg 2]
  linarith only [hlt]

private theorem sqrt_two_pow_eq (k : ℕ) : Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

/-- Exact `L^{1/2}` single-step geometric sum bound `≤ rhoMart`. -/
private theorem sum_sqrt_mart_step_le (B : ℕ) :
    ∑ a : Fin B, (1 / 2 : ℝ) ^ (a.val + 1) * Real.sqrt (3 / (2 : ℝ) ^ (a.val + 1)) ≤ rhoMart := by
  set r : ℝ := 1 / (2 * Real.sqrt 2)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (by positivity)]
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith only [h1]
  have hterm : ∀ a : Fin B,
      (1 / 2 : ℝ) ^ (a.val + 1) * Real.sqrt (3 / (2 : ℝ) ^ (a.val + 1)) =
        Real.sqrt 3 * r ^ (a.val + 1) := by
    intro a
    rw [Real.sqrt_div (by norm_num), sqrt_two_pow_eq,
        show r = (1 / 2 : ℝ) * (Real.sqrt 2)⁻¹ by dsimp only [r]; rw [one_div, mul_inv, one_div],
        mul_pow, inv_pow, div_eq_mul_inv]
    ring
  rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum]
  have hgeom : ∑ a : Fin B, r ^ (a.val + 1) = r * (1 - r ^ B) / (1 - r) := by
    have h1 : ∑ a : Fin B, r ^ (a.val + 1) = r * ∑ a : Fin B, r ^ a.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [pow_succ']
    rw [h1, Fin.sum_univ_eq_sum_range (fun k => r ^ k), geom_sum_eq hr_lt1.ne]
    have hneg : (r ^ B - 1) / (r - 1) = (1 - r ^ B) / (1 - r) := by
      have hne : r - 1 ≠ 0 := by linarith only [hr_lt1]
      have hne' : 1 - r ≠ 0 := by linarith only [hr_lt1]
      field_simp [hne, hne']; ring
    rw [hneg]; ring
  rw [hgeom]
  have hle1 : r * (1 - r ^ B) / (1 - r) ≤ r / (1 - r) := by
    refine div_le_div_of_nonneg_right ?_ (by linarith only [hr_lt1])
    nlinarith only [hr_pos, pow_nonneg hr_pos.le B]
  have hreq : Real.sqrt 3 * (r / (1 - r)) = rhoMart := by
    unfold rhoMart; dsimp only [r]
    have hne1 : 2 * Real.sqrt 2 ≠ 0 := by positivity
    have hne2 : 2 * Real.sqrt 2 - 1 ≠ 0 := two_sqrt_two_sub_one_pos.ne'
    have hne3 : 1 - 1 / (2 * Real.sqrt 2) ≠ 0 := by
      rw [show (1 : ℝ) - 1 / (2 * Real.sqrt 2) = (2 * Real.sqrt 2 - 1) / (2 * Real.sqrt 2) by field_simp [hne1]]
      exact div_ne_zero hne2 hne1
    field_simp [hne1, hne2, hne3]
  calc Real.sqrt 3 * (r * (1 - r ^ B) / (1 - r))
      ≤ Real.sqrt 3 * (r / (1 - r)) := mul_le_mul_of_nonneg_left hle1 (Real.sqrt_nonneg 3)
    _ = rhoMart := hreq

/-- Non-dependent `snoc` on `Fin m → Fin B` for clean inductive splitting. -/
private def snocFin {m B : ℕ} (v : Fin m → Fin B) (a : Fin B) : Fin (m + 1) → Fin B :=
  fun i => if h : i.val < m then v ⟨i.val, h⟩ else a

private theorem snocFin_castSucc {m B : ℕ} (v : Fin m → Fin B) (a : Fin B) (i : Fin m) :
    snocFin v a i.castSucc = v i := by
  unfold snocFin; simp [i.isLt]

private theorem snocFin_last {m B : ℕ} (v : Fin m → Fin B) (a : Fin B) :
    snocFin v a (Fin.last m) = a := by
  unfold snocFin; simp

private def snocFinEquiv (m B : ℕ) : (Fin m → Fin B) × Fin B ≃ (Fin (m + 1) → Fin B) where
  toFun p := snocFin p.1 p.2
  invFun u := (fun i => u i.castSucc, u (Fin.last m))
  left_inv p := by
    rcases p with ⟨v, a⟩
    apply Prod.ext
    · funext i; exact snocFin_castSucc v a i
    · exact snocFin_last v a
  right_inv u := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · exact snocFin_last _ _
    · intro j; exact snocFin_castSucc _ _ j

private theorem list_ofFn_snocFin {m B : ℕ} (v : Fin m → Fin B) (a : Fin B) :
    List.ofFn (fun i : Fin (m + 1) => (snocFin v a i).val + 1) =
      List.ofFn (fun i : Fin m => (v i).val + 1) ++ [a.val + 1] := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.length_ofFn] at hk1
    by_cases hkm : k < m
    · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hkm]), List.getElem_ofFn]
      have hidx : (⟨k, hk1⟩ : Fin (m + 1)) = (⟨k, hkm⟩ : Fin m).castSucc := rfl
      rw [hidx, snocFin_castSucc]
    · have hkeq : k = m := by omega
      rw [List.getElem_ofFn, List.getElem_append_right (by simp; omega)]
      have hsub : k - (List.ofFn (fun i : Fin m => (v i).val + 1)).length = 0 := by simp; omega
      simp only [hsub, List.getElem_singleton]
      have hidx : (⟨k, hk1⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hkeq
      rw [hidx, snocFin_last]

/-- Box-martingale value `Z_box j u = syrMart j (List.ofFn (fun i => (u i).val + 1))`. -/
private noncomputable def Z_box {m B : ℕ} (j : ℕ) (u : Fin m → Fin B) : ℝ :=
  syrMart j (List.ofFn (fun i : Fin m => (u i).val + 1))

private theorem Z_box_snoc_le {m B : ℕ} (v : Fin m → Fin B) (a : Fin B) {j : ℕ} (hj : j ≤ m) :
    Z_box j (snocFin v a) = Z_box j v := by
  unfold Z_box syrMart
  congr 2
  rw [list_ofFn_snocFin, List.take_append_of_le_length (by simp [hj])]

private theorem Z_box_snoc_succ {m B : ℕ} (v : Fin m → Fin B) (a : Fin B) :
    Z_box (m + 1) (snocFin v a) = Z_box m v * (3 / (2 : ℝ) ^ (a.val + 1)) := by
  unfold Z_box syrMart
  rw [list_ofFn_snocFin, List.take_of_length_le (by simp), List.take_of_length_le (by simp),
      List.sum_append, List.sum_singleton, pow_succ, pow_add]
  ring

private theorem geomTupleWeight_snoc {m B : ℕ} (v : Fin m → Fin B) (a : Fin B) :
    geomTupleWeight (snocFin v a) = geomTupleWeight v * (1 / 2 : ℝ) ^ (a.val + 1) := by
  rw [geomTupleWeight_eq_pow_sum, geomTupleWeight_eq_pow_sum, Fin.sum_univ_castSucc, pow_add]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => by rw [snocFin_castSucc]
  · rw [snocFin_last]

/-- Exact finite-box stopped Syracuse martingale at first hitting time `τ_R(u) = min {j ≤ m | R ≤ Z_j(u)}`:
uses the exact factorization `1 - 4^{-B} = (1 - 2^{-B})(1 + 2^{-B})` so the stopped factor is
`(1 + (1 / 2)^B)^(m - τ_R(u))` with zero division. -/
private noncomputable def stoppedMartBox (R : ℝ) {m B : ℕ} (u : Fin m → Fin B) : ℝ :=
  if h : ∃ j ≤ m, R ≤ Z_box j u then
    Z_box (Nat.find h) u * (1 + (1 / 2 : ℝ) ^ B) ^ (m - Nat.find h)
  else
    Z_box m u

/-- **Exact Finite-Sum Optional Stopping Identity for the Syracuse Martingale**:
for EVERY `m, B : ℕ` and EVERY `R : ℝ`,
`∑ u : Fin m → Fin B, geomTupleWeight u * stoppedMartBox R u = (1 - (1 / 4)^B)^m`! -/
private theorem box_optional_stopping_identity (m B : ℕ) (R : ℝ) :
    ∑ u : Fin m → Fin B, geomTupleWeight u * stoppedMartBox R u = (1 - (1 / 4 : ℝ) ^ B) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]
    have huniq : ∀ u : Fin 0 → Fin B, u = Fin.elim0 := fun u => funext fun i => Fin.elim0 i
    rw [Fintype.sum_eq_single Fin.elim0 (fun u hu => absurd (huniq u) hu)]
    have hwt : geomTupleWeight (Fin.elim0 : Fin 0 → Fin B) = 1 := by
      rw [geomTupleWeight_eq_pow_sum]; simp
    have hst : stoppedMartBox R (Fin.elim0 : Fin 0 → Fin B) = 1 := by
      unfold stoppedMartBox
      split_ifs with h
      · have h0 : Nat.find h = 0 := by have := (Nat.find_spec h).1; omega
        rw [h0, Nat.sub_self, pow_zero, mul_one]; unfold Z_box; exact syrMart_zero _
      · unfold Z_box; exact syrMart_zero _
    rw [hwt, hst, mul_one]
  | succ m ih =>
    rw [← Equiv.sum_comp (snocFinEquiv m B), Fintype.sum_prod_type]
    have hinner : ∀ v : Fin m → Fin B,
        ∑ a : Fin B, geomTupleWeight (snocFin v a) * stoppedMartBox R (snocFin v a) =
          (geomTupleWeight v * stoppedMartBox R v) * (1 - (1 / 4 : ℝ) ^ B) := by
      intro v
      by_cases hv : ∃ j ≤ m, R ≤ Z_box j v
      · -- Case 1: `v` already hit `R` by time `m` at `τ = Nat.find hv ≤ m`:
        set τ := Nat.find hv
        have hτ_le : τ ≤ m := (Nat.find_spec hv).1
        have hτ_hit : R ≤ Z_box τ v := (Nat.find_spec hv).2
        have hstop_v : stoppedMartBox R v = Z_box τ v * (1 + (1 / 2 : ℝ) ^ B) ^ (m - τ) := by
          unfold stoppedMartBox; simp only [hv, ↓reduceDIte]; rfl
        have hstop_snoc : ∀ a : Fin B,
            stoppedMartBox R (snocFin v a) =
              Z_box τ v * (1 + (1 / 2 : ℝ) ^ B) ^ (m - τ) * (1 + (1 / 2 : ℝ) ^ B) := by
          intro a
          have ha : ∃ j ≤ m + 1, R ≤ Z_box j (snocFin v a) :=
            ⟨τ, by omega, by rw [Z_box_snoc_le v a hτ_le]; exact hτ_hit⟩
          have hfind : Nat.find ha = τ := by
            apply le_antisymm
            · exact Nat.find_min' ha (m := τ) ⟨by omega, by rw [Z_box_snoc_le v a hτ_le]; exact hτ_hit⟩
            · have hlt : Nat.find ha ≤ m := by
                have hle := Nat.find_min' ha (m := τ) ⟨by omega, by rw [Z_box_snoc_le v a hτ_le]; exact hτ_hit⟩
                omega
              exact Nat.find_min' hv ⟨hlt, by rw [← Z_box_snoc_le v a hlt]; exact (Nat.find_spec ha).2⟩
          unfold stoppedMartBox
          simp only [ha, ↓reduceDIte, hfind, Z_box_snoc_le v a hτ_le]
          rw [show m + 1 - τ = (m - τ) + 1 by omega, pow_succ]; ring
        have hsum_a :
            ∑ a : Fin B, geomTupleWeight (snocFin v a) * stoppedMartBox R (snocFin v a) =
            (geomTupleWeight v * (Z_box τ v * (1 + (1 / 2 : ℝ) ^ B) ^ (m - τ)) * (1 + (1 / 2 : ℝ) ^ B)) *
              ∑ a : Fin B, (1 / 2 : ℝ) ^ (a.val + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [geomTupleWeight_snoc, hstop_snoc a]; ring
        rw [hsum_a, sum_half_pow_fin, hstop_v]
        have hfac : (1 + (1 / 2 : ℝ) ^ B) * (1 - (1 / 2 : ℝ) ^ B) = 1 - (1 / 4 : ℝ) ^ B := by
          have hsq : ((1 / 2 : ℝ) ^ B) ^ 2 = (1 / 4 : ℝ) ^ B := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          linarith only [hsq, show (1 + (1 / 2 : ℝ) ^ B) * (1 - (1 / 2 : ℝ) ^ B) = 1 - ((1 / 2 : ℝ) ^ B) ^ 2 by ring]
        calc geomTupleWeight v * (Z_box τ v * (1 + (1 / 2 : ℝ) ^ B) ^ (m - τ)) * (1 + (1 / 2 : ℝ) ^ B) *
              (1 - (1 / 2 : ℝ) ^ B)
            = geomTupleWeight v * (Z_box τ v * (1 + (1 / 2 : ℝ) ^ B) ^ (m - τ)) *
              ((1 + (1 / 2 : ℝ) ^ B) * (1 - (1 / 2 : ℝ) ^ B)) := by ring
          _ = geomTupleWeight v * (Z_box τ v * (1 + (1 / 2 : ℝ) ^ B) ^ (m - τ)) * (1 - (1 / 4 : ℝ) ^ B) := by
              rw [hfac]
      · -- Case 2: `v` has NOT hit `R` by time `m`, so `stoppedMartBox R (snocFin v a) = Z_box (m+1) (snocFin v a)` ALWAYS!
        have hstop_v : stoppedMartBox R v = Z_box m v := by
          unfold stoppedMartBox; simp only [hv, ↓reduceDIte]
        have hstop_snoc : ∀ a : Fin B,
            stoppedMartBox R (snocFin v a) = Z_box m v * (3 / (2 : ℝ) ^ (a.val + 1)) := by
          intro a
          unfold stoppedMartBox
          split_ifs with ha
          · have hfind : Nat.find ha = m + 1 := by
              have hle := (Nat.find_spec ha).1
              by_contra hne
              have hlt : Nat.find ha ≤ m := by omega
              exact hv ⟨Nat.find ha, hlt, by rw [← Z_box_snoc_le v a hlt]; exact (Nat.find_spec ha).2⟩
            rw [hfind, Nat.sub_self, pow_zero, mul_one, Z_box_snoc_succ]
          · exact Z_box_snoc_succ v a
        have hsum_a :
            ∑ a : Fin B, geomTupleWeight (snocFin v a) * stoppedMartBox R (snocFin v a) =
            (geomTupleWeight v * Z_box m v) *
              ∑ a : Fin B, (1 / 2 : ℝ) ^ (a.val + 1) * (3 / (2 : ℝ) ^ (a.val + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [geomTupleWeight_snoc, hstop_snoc a]; ring
        rw [hsum_a, sum_three_quarter_pow_fin, hstop_v]
    have hrew : ∀ v : Fin m → Fin B,
        ∑ a : Fin B, geomTupleWeight (snocFinEquiv m B (v, a)) * stoppedMartBox R (snocFinEquiv m B (v, a)) =
          (geomTupleWeight v * stoppedMartBox R v) * (1 - (1 / 4 : ℝ) ^ B) := fun v => hinner v
    rw [Finset.sum_congr rfl fun v _ => hrew v, ← Finset.sum_mul, ih, pow_succ]

/-- Exact `L^{1/2}` finite-box decay: `∑ u : Fin m → Fin B, p(u) √(Z_m(u)) ≤ rhoMart^m`. -/
private theorem box_sqrt_mart_expectation_le (m B : ℕ) :
    ∑ u : Fin m → Fin B, geomTupleWeight u * Real.sqrt (Z_box m u) ≤ rhoMart ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]
    have huniq : ∀ u : Fin 0 → Fin B, u = Fin.elim0 := fun u => funext fun i => Fin.elim0 i
    rw [Fintype.sum_eq_single Fin.elim0 (fun u hu => absurd (huniq u) hu)]
    have hwt : geomTupleWeight (Fin.elim0 : Fin 0 → Fin B) = 1 := by
      rw [geomTupleWeight_eq_pow_sum]; simp
    have hZ : Z_box 0 (Fin.elim0 : Fin 0 → Fin B) = 1 := by unfold Z_box; exact syrMart_zero _
    rw [hwt, hZ, Real.sqrt_one, mul_one]
  | succ m ih =>
    rw [← Equiv.sum_comp (snocFinEquiv m B), Fintype.sum_prod_type]
    have hfact : ∀ v : Fin m → Fin B,
        ∑ a : Fin B, geomTupleWeight (snocFinEquiv m B (v, a)) * Real.sqrt (Z_box (m + 1) (snocFinEquiv m B (v, a))) =
          (geomTupleWeight v * Real.sqrt (Z_box m v)) *
            ∑ a : Fin B, (1 / 2 : ℝ) ^ (a.val + 1) * Real.sqrt (3 / (2 : ℝ) ^ (a.val + 1)) := by
      intro v
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change geomTupleWeight (snocFin v a) * Real.sqrt (Z_box (m + 1) (snocFin v a)) = _
      rw [geomTupleWeight_snoc, Z_box_snoc_succ,
          Real.sqrt_mul (show 0 ≤ Z_box m v from syrMart_nonneg _ _)]; ring
    rw [Finset.sum_congr rfl fun v _ => hfact v, ← Finset.sum_mul, pow_succ]
    exact mul_le_mul ih (sum_sqrt_mart_step_le B)
      (Finset.sum_nonneg fun _ _ => by positivity) (pow_nonneg rhoMart_pos.le m)

/-- **Theorem 1.1 (`syrTupleLaw_peak_le_inv`) — Exact Doob Maximal Upper Bound for Syracuse**:
for EVERY `m : ℕ` and EVERY `R > 0`, `syrPeakProb m R ≤ 1 / R`! -/
theorem syrTupleLaw_peak_le_inv (m : ℕ) {R : ℝ} (hR : 0 < R) :
    syrPeakProb m R ≤ 1 / R := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · unfold syrPeakProb syrTupleLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    unfold syrTupleLawTrunc; simp only [↓reduceIte]
    split_ifs with h
    · rcases h.2 with ⟨j, hj, hRj⟩
      have hj0 : j = 0 := by omega
      subst hj0; rw [syrMart_zero] at hRj
      exact (le_div_iff₀ hR).mpr (by linarith only [hRj])
    · positivity
  · have hbox : ∀ B : ℕ, boxProb m B (fun u => ∃ j ≤ m, R ≤ syrMart j u) ≤ 1 / R := by
      intro B
      have host := box_optional_stopping_identity m B R
      have hR_mul : R * boxProb m B (fun u => ∃ j ≤ m, R ≤ syrMart j u) ≤ (1 - (1 / 4 : ℝ) ^ B) ^ m := by
        rw [← host]; unfold boxProb; rw [Finset.mul_sum]
        set S_hit : Finset (Fin m → Fin B) :=
          (Finset.univ : Finset (Fin m → Fin B)).filter (fun u => ∃ j ≤ m, R ≤ Z_box j u)
        calc _
            = ∑ u ∈ S_hit, R * geomTupleWeight u := by
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext u; simp only [S_hit, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
          _ ≤ ∑ u ∈ S_hit, geomTupleWeight u * stoppedMartBox R u := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hhit : ∃ j ≤ m, R ≤ Z_box j u := (Finset.mem_filter.mp hu).2
              have hst : stoppedMartBox R u =
                  Z_box (Nat.find hhit) u * (1 + (1 / 2 : ℝ) ^ B) ^ (m - Nat.find hhit) := by
                unfold stoppedMartBox; simp only [hhit, ↓reduceDIte]
              rw [hst]
              have hZ_ge : R ≤ Z_box (Nat.find hhit) u := (Nat.find_spec hhit).2
              have hpow_ge : 1 ≤ (1 + (1 / 2 : ℝ) ^ B) ^ (m - Nat.find hhit) :=
                one_le_pow₀ (by linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) B])
              have hprod_ge : R ≤ Z_box (Nat.find hhit) u * (1 + (1 / 2 : ℝ) ^ B) ^ (m - Nat.find hhit) := by
                nlinarith only [hZ_ge, hpow_ge, hR]
              have hwt_nn : 0 ≤ geomTupleWeight u := by unfold geomTupleWeight; positivity
              nlinarith only [hprod_ge, hwt_nn]
          _ ≤ ∑ u : Fin m → Fin B, geomTupleWeight u * stoppedMartBox R u :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => by
                have hwt_nn : 0 ≤ geomTupleWeight u := by unfold geomTupleWeight; positivity
                have hst_nn : 0 ≤ stoppedMartBox R u := by
                  unfold stoppedMartBox; split_ifs
                  · exact mul_nonneg (syrMart_nonneg _ _) (by positivity)
                  · exact syrMart_nonneg _ _
                exact mul_nonneg hwt_nn hst_nn
      have hq_le1 : (1 - (1 / 4 : ℝ) ^ B) ^ m ≤ 1 := by
        refine pow_le_one₀ ?_ (by linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) B])
        have : (1 / 4 : ℝ) ^ B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith only [this]
      rw [le_div_iff₀ hR]; linarith only [hR_mul, hq_le1]
    exact le_of_tendsto (tendsto_boxProb_syrTupleLaw hm _) (Filter.Eventually.of_forall hbox)

/-- Single-step overshoot bound for `Z_box`: `Z_box (j + 1) u ≤ (3 / 2) * Z_box j u` for `j < m`. -/
private theorem Z_box_succ_le_three_halves {m B : ℕ} (u : Fin m → Fin B) {j : ℕ} (hj : j < m) :
    Z_box (j + 1) u ≤ (3 / 2 : ℝ) * Z_box j u := by
  unfold Z_box syrMart
  have htake : (List.ofFn (fun i : Fin m => (u i).val + 1)).take (j + 1) =
      (List.ofFn (fun i : Fin m => (u i).val + 1)).take j ++ [(u ⟨j, hj⟩).val + 1] := by
    rw [List.take_succ_eq_append_getElem (by simp [hj]), List.getElem_ofFn]
  rw [htake, List.sum_append, List.sum_singleton, pow_succ, pow_add]
  have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ ((u ⟨j, hj⟩).val + 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((u ⟨j, hj⟩).val + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hinv : ((2 : ℝ) ^ ((u ⟨j, hj⟩).val + 1))⁻¹ ≤ (2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) h2ge
  have hrew : (3 : ℝ) ^ j * 3 / ((2 : ℝ) ^ ((List.ofFn (fun i : Fin m => (u i).val + 1)).take j).sum *
      (2 : ℝ) ^ ((u ⟨j, hj⟩).val + 1)) =
      (3 * ((2 : ℝ) ^ ((u ⟨j, hj⟩).val + 1))⁻¹) *
        ((3 : ℝ) ^ j / (2 : ℝ) ^ ((List.ofFn (fun i : Fin m => (u i).val + 1)).take j).sum) := by ring
  rw [hrew]
  have hnn : 0 ≤ (3 : ℝ) ^ j / (2 : ℝ) ^ ((List.ofFn (fun i : Fin m => (u i).val + 1)).take j).sum := by positivity
  nlinarith only [hinv, hnn]

/-- **Theorem 1.2 (`syrTupleLaw_peak_ge_two_thirds_inv`) — Exact Overshoot-Controlled Lower Bound**:
for EVERY `m : ℕ` and EVERY `R > 1`,
`2 / (3 * R) - (2 / (3 * √R)) * (√3 / (2√2 - 1))^m ≤ syrPeakProb m R`! -/
theorem syrTupleLaw_peak_ge_two_thirds_inv (m : ℕ) {R : ℝ} (hR : 1 < R) :
    2 / (3 * R) - (2 / (3 * Real.sqrt R)) * (Real.sqrt 3 / (2 * Real.sqrt 2 - 1)) ^ m ≤
      syrPeakProb m R := by
  have hR_pos : 0 < R := by linarith only [hR]
  have hrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, mul_one]
    have h1 : (1 : ℝ) < Real.sqrt R := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hR
    have hle0 : 2 / (3 * R) - 2 / (3 * Real.sqrt R) ≤ 0 := by
      have hdiv : 2 / (3 * R) ≤ 2 / (3 * Real.sqrt R) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by nlinarith only [h1, Real.mul_self_sqrt hR_pos.le])
      linarith only [hdiv]
    exact le_trans hle0 (syrPeakProb_nonneg 0 R)
  · -- For every `B ≥ 1`, prove `(1 - 4^{-B})^m ≤ (3/2) R (1 + 2^{-B})^m * syrPeakProb m R + √R * rhoMart^m`:
    have hbox_ineq : ∀ B : ℕ,
        (1 - (1 / 4 : ℝ) ^ B) ^ m ≤
          (3 / 2 : ℝ) * R * (1 + (1 / 2 : ℝ) ^ B) ^ m * syrPeakProb m R + Real.sqrt R * rhoMart ^ m := by
      intro B
      rw [← box_optional_stopping_identity m B R]
      set hitS : Finset (Fin m → Fin B) :=
        (Finset.univ : Finset (Fin m → Fin B)).filter (fun u => ∃ j ≤ m, R ≤ Z_box j u)
      set missS : Finset (Fin m → Fin B) :=
        (Finset.univ : Finset (Fin m → Fin B)).filter (fun u => ¬ ∃ j ≤ m, R ≤ Z_box j u)
      have hsplit :
          ∑ u : Fin m → Fin B, geomTupleWeight u * stoppedMartBox R u =
          ∑ u ∈ hitS, geomTupleWeight u * stoppedMartBox R u +
          ∑ u ∈ missS, geomTupleWeight u * stoppedMartBox R u := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin m → Fin B => ∃ j ≤ m, R ≤ Z_box j u)]
      rw [hsplit]
      have hhit_ub :
          ∑ u ∈ hitS, geomTupleWeight u * stoppedMartBox R u ≤
            (3 / 2 : ℝ) * R * (1 + (1 / 2 : ℝ) ^ B) ^ m * syrPeakProb m R := by
        have hterm : ∀ u ∈ hitS,
            geomTupleWeight u * stoppedMartBox R u ≤
              ((3 / 2 : ℝ) * R * (1 + (1 / 2 : ℝ) ^ B) ^ m) * geomTupleWeight u := by
          intro u hu
          have hhit : ∃ j ≤ m, R ≤ Z_box j u := (Finset.mem_filter.mp hu).2
          have hst : stoppedMartBox R u =
              Z_box (Nat.find hhit) u * (1 + (1 / 2 : ℝ) ^ B) ^ (m - Nat.find hhit) := by
            unfold stoppedMartBox; simp only [hhit, ↓reduceDIte]
          rw [hst]
          have hτ_pos : 1 ≤ Nat.find hhit := by
            by_contra h0; push Not at h0
            have h0' : Nat.find hhit = 0 := by omega
            have hge := (Nat.find_spec hhit).2
            rw [h0'] at hge
            have hZ0 : Z_box 0 u = 1 := by unfold Z_box; exact syrMart_zero _
            linarith only [hge, hZ0, hR]
          have hτ_le : Nat.find hhit ≤ m := (Nat.find_spec hhit).1
          have hprev_lt : Z_box (Nat.find hhit - 1) u < R := by
            by_contra hge; push Not at hge
            have hmin := Nat.find_min hhit (show Nat.find hhit - 1 < Nat.find hhit by omega)
            exact hmin ⟨by omega, hge⟩
          have hZ_ub : Z_box (Nat.find hhit) u ≤ (3 / 2 : ℝ) * R := by
            have hstep := Z_box_succ_le_three_halves u (show Nat.find hhit - 1 < m by omega)
            rw [show Nat.find hhit - 1 + 1 = Nat.find hhit by omega] at hstep
            linarith only [hstep, hprev_lt]
          have hpow_ub : (1 + (1 / 2 : ℝ) ^ B) ^ (m - Nat.find hhit) ≤ (1 + (1 / 2 : ℝ) ^ B) ^ m :=
            pow_le_pow_right₀ (by linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) B]) (Nat.sub_le _ _)
          have hprod : Z_box (Nat.find hhit) u * (1 + (1 / 2 : ℝ) ^ B) ^ (m - Nat.find hhit) ≤
              (3 / 2 : ℝ) * R * (1 + (1 / 2 : ℝ) ^ B) ^ m :=
            mul_le_mul hZ_ub hpow_ub (by positivity) (by positivity)
          have hwt_nn : 0 ≤ geomTupleWeight u := by unfold geomTupleWeight; positivity
          nlinarith only [hprod, hwt_nn]
        calc ∑ u ∈ hitS, geomTupleWeight u * stoppedMartBox R u
            ≤ ∑ u ∈ hitS, ((3 / 2 : ℝ) * R * (1 + (1 / 2 : ℝ) ^ B) ^ m) * geomTupleWeight u :=
              Finset.sum_le_sum hterm
          _ = ((3 / 2 : ℝ) * R * (1 + (1 / 2 : ℝ) ^ B) ^ m) * boxProb m B (fun u => ∃ j ≤ m, R ≤ syrMart j u) := by
              rw [← Finset.mul_sum]; unfold boxProb; congr 1
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext u; simp only [hitS, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
          _ ≤ ((3 / 2 : ℝ) * R * (1 + (1 / 2 : ℝ) ^ B) ^ m) * syrPeakProb m R :=
              mul_le_mul_of_nonneg_left (boxProb_le_syrTupleLaw hm _) (by positivity)
      have hmiss_ub :
          ∑ u ∈ missS, geomTupleWeight u * stoppedMartBox R u ≤ Real.sqrt R * rhoMart ^ m := by
        have hterm : ∀ u ∈ missS,
            geomTupleWeight u * stoppedMartBox R u ≤
              Real.sqrt R * (geomTupleWeight u * Real.sqrt (Z_box m u)) := by
          intro u hu
          have hmiss : ¬ ∃ j ≤ m, R ≤ Z_box j u := (Finset.mem_filter.mp hu).2
          have hst : stoppedMartBox R u = Z_box m u := by
            unfold stoppedMartBox; simp only [hmiss, ↓reduceDIte]
          rw [hst]
          have hZm_lt : Z_box m u < R := by
            by_contra hge; push Not at hge; exact hmiss ⟨m, le_rfl, hge⟩
          have hrt_le : Real.sqrt (Z_box m u) ≤ Real.sqrt R := Real.sqrt_le_sqrt hZm_lt.le
          have hZ_eq : Z_box m u = Real.sqrt (Z_box m u) * Real.sqrt (Z_box m u) :=
            (Real.mul_self_sqrt (syrMart_nonneg _ _)).symm
          have hZ_le : Z_box m u ≤ Real.sqrt R * Real.sqrt (Z_box m u) := by
            conv_lhs => rw [hZ_eq]
            exact mul_le_mul_of_nonneg_right hrt_le (Real.sqrt_nonneg _)
          have hwt_nn : 0 ≤ geomTupleWeight u := by unfold geomTupleWeight; positivity
          nlinarith only [hZ_le, hwt_nn]
        calc ∑ u ∈ missS, geomTupleWeight u * stoppedMartBox R u
            ≤ ∑ u ∈ missS, Real.sqrt R * (geomTupleWeight u * Real.sqrt (Z_box m u)) :=
              Finset.sum_le_sum hterm
          _ = Real.sqrt R * ∑ u ∈ missS, geomTupleWeight u * Real.sqrt (Z_box m u) := by
              rw [← Finset.mul_sum]
          _ ≤ Real.sqrt R * ∑ u : Fin m → Fin B, geomTupleWeight u * Real.sqrt (Z_box m u) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
                  unfold geomTupleWeight; positivity) hrt_pos.le
          _ ≤ Real.sqrt R * rhoMart ^ m :=
              mul_le_mul_of_nonneg_left (box_sqrt_mart_expectation_le m B) hrt_pos.le
      linarith only [hhit_ub, hmiss_ub]
    -- Pass `B → ∞`:
    have hlim_l : Filter.Tendsto (fun B : ℕ => (1 - (1 / 4 : ℝ) ^ B) ^ m) Filter.atTop (nhds 1) := by
      have hq : Filter.Tendsto (fun B : ℕ => 1 - (1 / 4 : ℝ) ^ B) Filter.atTop (nhds 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num))
      simpa only [one_pow] using hq.pow m
    have hlim_r : Filter.Tendsto (fun B : ℕ =>
        (3 / 2 : ℝ) * R * (1 + (1 / 2 : ℝ) ^ B) ^ m * syrPeakProb m R + Real.sqrt R * rhoMart ^ m)
        Filter.atTop (nhds ((3 / 2 : ℝ) * R * syrPeakProb m R + Real.sqrt R * rhoMart ^ m)) := by
      have hw : Filter.Tendsto (fun B : ℕ => 1 + (1 / 2 : ℝ) ^ B) Filter.atTop (nhds 1) := by
        simpa only [add_zero] using tendsto_const_nhds.add
          (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
      have hpow : Filter.Tendsto (fun B : ℕ => (1 + (1 / 2 : ℝ) ^ B) ^ m) Filter.atTop (nhds 1) := by
        simpa only [one_pow] using hw.pow m
      simpa only [mul_one] using
        ((hpow.const_mul ((3 / 2 : ℝ) * R)).mul_const (syrPeakProb m R)).add
          (tendsto_const_nhds (x := Real.sqrt R * rhoMart ^ m))
    have hmain : (1 : ℝ) ≤ (3 / 2 : ℝ) * R * syrPeakProb m R + Real.sqrt R * rhoMart ^ m :=
      le_of_tendsto_of_tendsto' hlim_l hlim_r hbox_ineq
    have hdiv := div_le_div_of_nonneg_right (show 1 - Real.sqrt R * rhoMart ^ m ≤ (3 / 2 : ℝ) * R * syrPeakProb m R by
      linarith only [hmain]) (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) * R)
    have hlhs : (1 - Real.sqrt R * rhoMart ^ m) / ((3 / 2 : ℝ) * R) =
        2 / (3 * R) - (2 / (3 * Real.sqrt R)) * rhoMart ^ m := by
      have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR_pos.le
      field_simp [hR_pos.ne', hrt_pos.ne']
      rw [mul_sub, ← mul_assoc, hsq]; ring
    have hrhs : ((3 / 2 : ℝ) * R * syrPeakProb m R) / ((3 / 2 : ℝ) * R) = syrPeakProb m R := by
      field_simp [hR_pos.ne']
    rw [hlhs, hrhs] at hdiv
    exact hdiv

/-- Exact prefix projection for `syrTupleLaw`: adding one extra step preserves the law of the prefix. -/
private theorem syrTupleLaw_take_succ_eq (m : ℕ) (P : List ℕ → Prop) :
    syrTupleLaw (m + 1) (fun u => P (u.take m)) = syrTupleLaw m P := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hbox1 : ∀ B : ℕ, boxProb 1 B (fun u => P (u.take 0)) = if P [] then 1 - (1 / 2 : ℝ) ^ B else 0 := by
      intro B; unfold boxProb
      have hflt : (Finset.univ : Finset (Fin 1 → Fin B)).filter
            (fun u => P ((List.ofFn (fun i : Fin 1 => (u i).val + 1)).take 0)) =
          if P [] then Finset.univ else ∅ := by
        ext u; simp only [List.take_zero]
        split_ifs <;> simp_all
      rw [hflt]
      split_ifs with hP
      · let e : Fin B ≃ (Fin 1 → Fin B) := (Equiv.funUnique (Fin 1) (Fin B)).symm
        rw [← Equiv.sum_comp e]
        have hterm : ∀ a : Fin B, geomTupleWeight (e a) = (1 / 2 : ℝ) ^ (a.val + 1) := fun a => by
          rw [geomTupleWeight_eq_pow_sum]; simp [e]
        rw [Finset.sum_congr rfl fun a _ => hterm a, sum_half_pow_fin]
      · simp
    have hlim1 : Filter.Tendsto (fun B : ℕ => boxProb 1 B (fun u => P (u.take 0)))
        Filter.atTop (nhds (if P [] then 1 else 0)) := by
      simp_rw [hbox1]
      split_ifs
      · simpa only [sub_zero] using tendsto_const_nhds.sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
      · exact tendsto_const_nhds
    have h0 : syrTupleLaw 0 P = if P [] then 1 else 0 := by
      unfold syrTupleLaw
      split_ifs with hP
      · apply le_antisymm (syrTupleLaw_le_one 0 P)
        have h1 := syrTupleLawTrunc_le_syrTupleLaw_mart 0 P 1
        unfold syrTupleLawTrunc at h1; simpa [hP] using h1
      · apply le_antisymm _ (syrTupleLaw_nonneg 0 P)
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨L, rfl⟩; unfold syrTupleLawTrunc; simp [hP]
    rw [h0]
    exact tendsto_nhds_unique (tendsto_boxProb_syrTupleLaw (by omega) _) hlim1
  · have hbox : ∀ B : ℕ,
        boxProb (m + 1) B (fun u => P (u.take m)) = boxProb m B P * (1 - (1 / 2 : ℝ) ^ B) := by
      intro B; unfold boxProb
      have htake_snoc : ∀ (v : Fin m → Fin B) (a : Fin B),
          (List.ofFn (fun i : Fin (m + 1) => (snocFin v a i).val + 1)).take m =
            List.ofFn (fun i : Fin m => (v i).val + 1) := fun v a => by
        rw [list_ofFn_snocFin, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      rw [Finset.sum_filter, ← Equiv.sum_comp (snocFinEquiv m B), Fintype.sum_prod_type]
      have hinner : ∀ v : Fin m → Fin B,
          ∑ a : Fin B, (if P ((List.ofFn (fun i : Fin (m + 1) => (snocFinEquiv m B (v, a) i).val + 1)).take m)
              then geomTupleWeight (snocFinEquiv m B (v, a)) else 0) =
            (if P (List.ofFn (fun i : Fin m => (v i).val + 1)) then geomTupleWeight v else 0) *
              (1 - (1 / 2 : ℝ) ^ B) := by
        intro v
        have hstep : ∀ a : Fin B,
            (if P ((List.ofFn (fun i : Fin (m + 1) => (snocFinEquiv m B (v, a) i).val + 1)).take m)
              then geomTupleWeight (snocFinEquiv m B (v, a)) else 0) =
            (if P (List.ofFn (fun i : Fin m => (v i).val + 1))
              then geomTupleWeight v * (1 / 2 : ℝ) ^ (a.val + 1) else 0) := fun a => by
          change (if P ((List.ofFn (fun i : Fin (m + 1) => (snocFin v a i).val + 1)).take m)
            then geomTupleWeight (snocFin v a) else 0) = _
          rw [htake_snoc, geomTupleWeight_snoc]
        rw [Finset.sum_congr rfl fun a _ => hstep a]
        split_ifs
        · rw [← Finset.mul_sum, sum_half_pow_fin]
        · simp
      rw [Finset.sum_congr rfl fun v _ => hinner v, ← Finset.sum_mul, Finset.sum_filter]
    have hlim_rhs : Filter.Tendsto (fun B : ℕ => boxProb m B P * (1 - (1 / 2 : ℝ) ^ B))
        Filter.atTop (nhds (syrTupleLaw m P)) := by
      have hw : Filter.Tendsto (fun B : ℕ => 1 - (1 / 2 : ℝ) ^ B) Filter.atTop (nhds 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
      simpa only [mul_one] using (tendsto_boxProb_syrTupleLaw hm P).mul hw
    have hlim_lhs : Filter.Tendsto (fun B : ℕ => boxProb (m + 1) B (fun u => P (u.take m)))
        Filter.atTop (nhds (syrTupleLaw (m + 1) (fun u => P (u.take m)))) :=
      tendsto_boxProb_syrTupleLaw (by omega) _
    simp_rw [hbox] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs

theorem syrPeakProb_one (m : ℕ) : syrPeakProb m 1 = 1 := by
  have h1 : syrPeakProb 0 1 = 1 := by
    unfold syrPeakProb
    apply le_antisymm (syrTupleLaw_le_one 0 _)
    have hle := syrTupleLawTrunc_le_syrTupleLaw_mart 0 (fun u => ∃ j ≤ 0, (1 : ℝ) ≤ syrMart j u) 1
    unfold syrTupleLawTrunc at hle
    have hhit : 0 < 1 ∧ ∃ j ≤ 0, (1 : ℝ) ≤ syrMart j [] := ⟨by omega, 0, le_rfl, by rw [syrMart_zero]⟩
    simp only [↓reduceIte, hhit] at hle
    exact hle
  have hmono : ∀ k : ℕ, syrPeakProb k 1 ≤ syrPeakProb (k + 1) 1 := by
    intro k
    unfold syrPeakProb
    rw [← syrTupleLaw_take_succ_eq k]
    refine syrTupleLaw_mono (k + 1) fun u ⟨j, hj, hRj⟩ => ⟨j, by omega, ?_⟩
    unfold syrMart at hRj ⊢
    rwa [List.take_take, min_eq_left hj] at hRj
  apply le_antisymm (syrPeakProb_le_one m 1)
  induction m with
  | zero => exact h1.ge
  | succ m ih => exact le_trans ih (hmono m)

theorem syrPeakProb_mono_m {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (R : ℝ) :
    syrPeakProb m₁ R ≤ syrPeakProb m₂ R := by
  have hstep : ∀ k : ℕ, syrPeakProb k R ≤ syrPeakProb (k + 1) R := by
    intro k
    unfold syrPeakProb
    rw [← syrTupleLaw_take_succ_eq k]
    refine syrTupleLaw_mono (k + 1) fun u ⟨j, hj, hRj⟩ => ⟨j, by omega, ?_⟩
    unfold syrMart at hRj ⊢
    rwa [List.take_take, min_eq_left hj] at hRj
  exact monotone_nat_of_le_succ hstep h

/-- Exact infinite-horizon Cramér–Lundberg Syracuse peak-exceedance limit `syrPeakLimit R :=
sup_m syrPeakProb m R` (purely finite-sum supremum, no infinite-series or measure API). -/
noncomputable def syrPeakLimit (R : ℝ) : ℝ :=
  sSup (Set.range (fun m : ℕ => syrPeakProb m R))

theorem syrPeakLimit_one : syrPeakLimit 1 = 1 := by
  unfold syrPeakLimit
  have hrg : Set.range (fun m : ℕ => syrPeakProb m 1) = {1} := by
    ext x; simp [syrPeakProb_one]
  rw [hrg, csSup_singleton]

theorem syrPeakLimit_anti {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    syrPeakLimit R₂ ≤ syrPeakLimit R₁ := by
  unfold syrPeakLimit
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨m, rfl⟩
  exact le_trans (syrPeakProb_anti_R m h)
    (le_csSup ⟨1, by rintro _ ⟨k, rfl⟩; exact syrPeakProb_le_one k R₁⟩ ⟨m, rfl⟩)

theorem tendsto_syrPeakProb (R : ℝ) :
    Filter.Tendsto (fun m : ℕ => syrPeakProb m R) Filter.atTop (nhds (syrPeakLimit R)) := by
  have hmono : Monotone (fun m : ℕ => syrPeakProb m R) := fun _ _ h => syrPeakProb_mono_m h R
  have hbdd : BddAbove (Set.range (fun m : ℕ => syrPeakProb m R)) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact syrPeakProb_le_one m R⟩
  simpa only [syrPeakLimit, iSup] using tendsto_atTop_ciSup hmono hbdd

/-- **Theorem 1.3 (`syrPeakLimit_pareto_sandwich`) — Exact Infinite-Horizon Cramér–Lundberg
Pareto-`1` Sandwich**: for EVERY `R ≥ 1`, `2 / (3 * R) ≤ syrPeakLimit R ≤ 1 / R`! -/
theorem syrPeakLimit_pareto_sandwich {R : ℝ} (hR : 1 ≤ R) :
    2 / (3 * R) ≤ syrPeakLimit R ∧ syrPeakLimit R ≤ 1 / R := by
  rcases eq_or_lt_of_le hR with rfl | hR_gt
  · rw [syrPeakLimit_one]; norm_num
  · constructor
    · have hlim_lo : Filter.Tendsto (fun m : ℕ =>
          2 / (3 * R) - (2 / (3 * Real.sqrt R)) * (Real.sqrt 3 / (2 * Real.sqrt 2 - 1)) ^ m)
          Filter.atTop (nhds (2 / (3 * R))) := by
        have hpow : Filter.Tendsto (fun m : ℕ => rhoMart ^ m) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one rhoMart_pos.le rhoMart_lt_one
        have hmul : Filter.Tendsto (fun m : ℕ => (2 / (3 * Real.sqrt R)) * rhoMart ^ m) Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using hpow.const_mul (2 / (3 * Real.sqrt R))
        simpa only [sub_zero, rhoMart] using tendsto_const_nhds.sub hmul
      exact le_of_tendsto_of_tendsto' hlim_lo (tendsto_syrPeakProb R)
        fun m => syrTupleLaw_peak_ge_two_thirds_inv m hR_gt
    · exact le_of_tendsto (tendsto_syrPeakProb R)
        (Filter.Eventually.of_forall fun m => syrTupleLaw_peak_le_inv m (by linarith only [hR_gt]))

end SyracuseMartingaleAndOptionalStopping

/-!
## §2. Unconditional Two-Sided Pareto-`1` Peak-Ratio Law for Syracuse `4.82×` Past Terras
-/

section SyracusePeakParetoLaw

private theorem log_two_pos_pm : 0 < Real.log 2 := Real.log_pos (by norm_num)
private theorem log_four_thirds_pos_pm : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)

private theorem syracuseVals_take_eq {j m : ℕ} (hjm : j ≤ m) (n : ℕ) :
    (syracuseVals m n).take j = syracuseVals j n := by
  induction j generalizing m n with
  | zero => simp [syracuseVals]
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [syracuseVals, List.take_succ_cons]
      congr 1
      exact ih (by omega) (syracuseStep n)

private theorem syracuseVals_sum_eq_expSum (j n : ℕ) :
    (syracuseVals j n).sum = syracuseExpSum j n := by
  induction j generalizing n with
  | zero => simp [syracuseVals, syracuseExpSum]
  | succ j ih =>
    have hstep : syracuseExpSum (j + 1) n = syracuseVal n + syracuseExpSum j (syracuseStep n) := by
      rw [syracuseExpSum_eq_sum, syracuseExpSum_eq_sum, Finset.sum_range_succ']
      simp only [syracuseIter_zero, syracuseIter_succ]
      ring
    rw [syracuseVals, List.sum_cons, ih, hstep]

/-- Exact deterministic lower inequality from `syracuse_affine`:
`syrMart j (syracuseVals m n) * n ≤ syracuseIter j n` for EVERY `j ≤ m` and EVERY `n : ℕ`! -/
private theorem syrMart_mul_le_syracuseIter {j m : ℕ} (hjm : j ≤ m) (n : ℕ) :
    syrMart j (syracuseVals m n) * (n : ℝ) ≤ (syracuseIter j n : ℝ) := by
  unfold syrMart
  rw [syracuseVals_take_eq hjm, syracuseVals_sum_eq_expSum]
  have haff := syracuse_affine j n
  have hnat : 3 ^ j * n ≤ 2 ^ syracuseExpSum j n * syracuseIter j n := by omega
  have hR : (3 : ℝ) ^ j * (n : ℝ) ≤ (2 : ℝ) ^ syracuseExpSum j n * (syracuseIter j n : ℝ) := by
    exact_mod_cast hnat
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hR]

/-- Elementary residue-class count error in `Finset.Icc 1 X`: `|#{n ∈ Icc 1 X | n % M = r} - X / M| ≤ 1`. -/
private theorem card_Icc_mod_abs_diff_le_pm {M r : ℕ} (hM : 0 < M) (hr : r < M) (X : ℕ) :
    |(((Finset.Icc 1 X).filter (fun n => n % M = r)).card : ℝ) - (X : ℝ) / (M : ℝ)| ≤ 1 := by
  set q := X / M
  have hdm : M * q + X % M = X := Nat.div_add_mod X M
  have hxm : X % M < M := Nat.mod_lt X hM
  have hlo : q ≤ ((Finset.Icc 1 X).filter (fun n => n % M = r)).card := by
    by_cases hr0 : r = 0
    · subst hr0
      have hinj : (Finset.Icc 1 q).card ≤ ((Finset.Icc 1 X).filter (fun n => n % M = 0)).card := by
        refine Finset.card_le_card_of_injOn (fun j => M * j) ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_filter] at hj ⊢
          exact ⟨⟨Nat.mul_pos hM hj.1, le_trans (Nat.mul_le_mul_left M hj.2) (by omega)⟩, Nat.mul_mod_right M j⟩
        · intro j₁ _ j₂ _ h; exact Nat.eq_of_mul_eq_mul_left hM h
      simpa using hinj
    · have hinj : (Finset.range q).card ≤ ((Finset.Icc 1 X).filter (fun n => n % M = r)).card := by
        refine Finset.card_le_card_of_injOn (fun j => M * j + r) ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          refine ⟨⟨by omega, ?_⟩, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
          have h1 : M * (j + 1) ≤ M * q := Nat.mul_le_mul_left M hj
          rw [Nat.mul_succ] at h1; omega
        · intro j₁ _ j₂ _ h
          dsimp only at h
          exact Nat.eq_of_mul_eq_mul_left hM (by omega)
      simpa using hinj
  have hhi : ((Finset.Icc 1 X).filter (fun n => n % M = r)).card ≤ q + 1 := by
    have hinj : ((Finset.Icc 1 X).filter (fun n => n % M = r)).card ≤ (Finset.range (q + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun n => n / M) ?_ ?_
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
        have := Nat.div_le_div_right (c := M) hn.1.2; omega
      · intro n₁ hn₁ n₂ hn₂ hdiv
        simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
        have h1 := Nat.div_add_mod n₁ M; have h2 := Nat.div_add_mod n₂ M
        rw [hn₁.2] at h1; rw [hn₂.2] at h2; dsimp only at hdiv; rw [← h1, ← h2, hdiv]
    simpa using hinj
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hq_le : (q : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]; exact_mod_cast (show q * M ≤ X by rw [mul_comm]; omega)
  have hdiv_lt : (X : ℝ) / (M : ℝ) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hM_pos]
    have hnat : X < (q + 1) * M := by rw [Nat.succ_mul, mul_comm]; omega
    exact_mod_cast hnat
  have hloR : (q : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => n % M = r)).card : ℝ) := Nat.cast_le.mpr hlo
  have hhiR : (((Finset.Icc 1 X).filter (fun n => n % M = r)).card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hhi
  exact abs_le.mpr ⟨by linarith only [hloR, hdiv_lt], by linarith only [hhiR, hq_le]⟩

/-- Single-cylinder error on `oddIcc X`: for ANY tuple `as` with `∀ a ∈ as, 1 ≤ a` and sum `S`,
`|probOddIcc X (fun N => syracuseVals as.length N = as) - (1 / 2)^S| ≤ 4 / X`. -/
private theorem probOddIcc_syracuseVals_eq_abs_sub_le (as : List ℕ) (hpos : ∀ a ∈ as, 1 ≤ a)
    {X : ℕ} (hX : 1 ≤ X) :
    |probOddIcc X (fun N => syracuseVals as.length N = as) - (1 / 2 : ℝ) ^ as.sum| ≤ 4 / (X : ℝ) := by
  rcases exists_unique_mod_of_syracuseVals as hpos with ⟨r, hr_lt, hr_odd, hiff⟩
  have hflt : (@Finset.filter ℕ (fun N => syracuseVals as.length N = as) (fun _ => Classical.propDecidable _) (oddIcc X)) =
      (Finset.Icc 1 X).filter (fun N => N % 2 ^ (1 + as.sum) = r) := by
    ext N
    simp only [oddIcc, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hIcc, hodd⟩, hval⟩
      exact ⟨hIcc, (hiff N).mp ⟨hodd, hval⟩⟩
    · rintro ⟨hIcc, hmod⟩
      rcases (hiff N).mpr hmod with ⟨hodd, hval⟩
      exact ⟨⟨hIcc, hodd⟩, hval⟩
  have herr_Icc := card_Icc_mod_abs_diff_le_pm (Nat.two_pow_pos (1 + as.sum)) hr_lt X
  have hD_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
    rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hD_bounds : (X : ℝ) / 2 ≤ ((oddIcc X).card : ℝ) ∧ ((oddIcc X).card : ℝ) ≤ (X : ℝ) / 2 + 1 / 2 := by
    rw [oddIcc_card_eq]
    have h1 : X ≤ 2 * ((X + 1) / 2) := by omega
    have h2 : 2 * ((X + 1) / 2) ≤ X + 1 := by omega
    have h1R : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : 2 * (((X + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) + 1 := by exact_mod_cast h2
    exact ⟨by linarith only [h1R], by linarith only [h2R]⟩
  have hpow_eq : (X : ℝ) / ((2 ^ (1 + as.sum) : ℕ) : ℝ) = ((X : ℝ) / 2) * (1 / 2 : ℝ) ^ as.sum := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, pow_one, one_div, inv_pow]
    ring
  rw [hpow_eq] at herr_Icc
  unfold probOddIcc
  rw [hflt]
  set c : ℝ := (((Finset.Icc 1 X).filter (fun N => N % 2 ^ (1 + as.sum) = r)).card : ℝ)
  set D : ℝ := ((oddIcc X).card : ℝ)
  set p : ℝ := (1 / 2 : ℝ) ^ as.sum
  have hp_le1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp_nn : 0 ≤ p := pow_nonneg (by norm_num) _
  have hnum : |c - D * p| ≤ 2 := by
    have h1 : |c - (X : ℝ) / 2 * p| ≤ 1 := herr_Icc
    have h2 : |((X : ℝ) / 2 - D) * p| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hp_nn]
      have h3 : |(X : ℝ) / 2 - D| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hD_bounds.2], by linarith only [hD_bounds.1]⟩
      nlinarith only [h3, hp_le1, hp_nn]
    have htri := abs_add_le (c - (X : ℝ) / 2 * p) (((X : ℝ) / 2 - D) * p)
    have hrew : c - (X : ℝ) / 2 * p + ((X : ℝ) / 2 - D) * p = c - D * p := by ring
    rw [hrew] at htri
    linarith only [htri, h1, h2]
  have hrew2 : c / D - p = (c - D * p) / D := by field_simp [hD_pos.ne']
  rw [hrew2, abs_div, abs_of_pos hD_pos]
  calc |c - D * p| / D ≤ 2 / D := div_le_div_of_nonneg_right hnum hD_pos.le
    _ ≤ 2 / ((X : ℝ) / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hD_bounds.1
    _ = 4 / (X : ℝ) := by field_simp [hX_pos.ne']; ring

/-- **Truncated Single-Shot `2`-Adic CRT Tuple Bound on `oddIcc X`**:
for EVERY `m ≥ 1`, EVERY `S_max : ℕ`, EVERY `X ≥ 1`, and EVERY tuple predicate `P : List ℕ → Prop`,
`|probOddIcc X (fun N => (syracuseVals m N).sum < S_max ∧ P (syracuseVals m N)) - syrTupleLawTrunc m P S_max|
  ≤ 4 * 2^S_max / X`! -/
private theorem probOddIcc_trunc_tuple_abs_sub_le {m : ℕ} (hm : 1 ≤ m) (S_max : ℕ)
    {X : ℕ} (hX : 1 ≤ X) (P : List ℕ → Prop) :
    |probOddIcc X (fun N => (syracuseVals m N).sum < S_max ∧ P (syracuseVals m N)) -
        syrTupleLawTrunc m P S_max| ≤ 4 * (2 : ℝ) ^ S_max / (X : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hD_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
    rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
  let U : (S : ℕ) → Finset (Fin m → Fin S) := fun S =>
    (Finset.univ : Finset (Fin m → Fin S)).filter
      (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1)))
  -- Exact finite partition of the truncated event on `oddIcc X` by sum `S < S_max` and tuple `u ∈ U S`:
  have hprob_eq :
      probOddIcc X (fun N => (syracuseVals m N).sum < S_max ∧ P (syracuseVals m N)) =
      ∑ S ∈ Finset.range S_max, ∑ u ∈ U S,
        probOddIcc X (fun N => syracuseVals m N = List.ofFn (fun i : Fin m => (u i).val + 1)) := by
    unfold probOddIcc
    have hpart_S :
        (@Finset.filter ℕ (fun N => (syracuseVals m N).sum < S_max ∧ P (syracuseVals m N))
          (fun _ => Classical.propDecidable _) (oddIcc X)) =
        (Finset.range S_max).biUnion (fun S =>
          (U S).biUnion (fun u =>
            (@Finset.filter ℕ (fun N => syracuseVals m N = List.ofFn (fun i : Fin m => (u i).val + 1))
              (fun _ => Classical.propDecidable _) (oddIcc X)))) := by
      ext N
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, U, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hN, hS_lt, hP⟩
        have hodd : Odd N := (Finset.mem_filter.mp hN).2
        set S := (syracuseVals m N).sum
        have hlen : (syracuseVals m N).length = m := syracuseVals_length m N
        have hpos : ∀ a ∈ syracuseVals m N, 1 ≤ a := syracuseVals_pos_of_odd hodd
        have hlt_S : ∀ i : Fin m, (syracuseVals m N)[i.val]'(by omega) - 1 < S := by
          intro i
          have hmem : (syracuseVals m N)[i.val]'(by omega) ∈ syracuseVals m N := List.getElem_mem _
          have ha1 : 1 ≤ (syracuseVals m N)[i.val]'(by omega) := hpos _ hmem
          have hle : (syracuseVals m N)[i.val]'(by omega) ≤ S := List.le_sum_of_mem hmem
          omega
        let u : Fin m → Fin S := fun i => ⟨(syracuseVals m N)[i.val]'(by omega) - 1, hlt_S i⟩
        have hlist : List.ofFn (fun i : Fin m => (u i).val + 1) = syracuseVals m N := by
          apply List.ext_getElem
          · simp [hlen]
          · intro k hk1 hk2
            rw [List.getElem_ofFn]
            dsimp only [u]
            have hmem : (syracuseVals m N)[k]'hk2 ∈ syracuseVals m N := List.getElem_mem _
            have ha1 := hpos _ hmem
            omega
        have hsum_u : (∑ i : Fin m, ((u i).val + 1)) = S := by
          rw [← list_sum_ofFn_mart, hlist]
        refine ⟨S, hS_lt, u, ⟨hsum_u, hlist.symm ▸ hP⟩, hN, hlist.symm⟩
      · rintro ⟨S, hS_lt, u, ⟨hsum_u, hPu⟩, hN, heq⟩
        refine ⟨hN, ?_, heq.symm ▸ hPu⟩
        rw [heq, list_sum_ofFn_mart, hsum_u]; exact hS_lt
    have hdisj_S : Set.PairwiseDisjoint (Finset.range S_max : Set ℕ) (fun S =>
        (U S).biUnion (fun u =>
          (@Finset.filter ℕ (fun N => syracuseVals m N = List.ofFn (fun i : Fin m => (u i).val + 1))
            (fun _ => Classical.propDecidable _) (oddIcc X)))) := by
      intro S₁ _ S₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro N h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_filter, U, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨u₁, ⟨hs1, _⟩, _, heq1⟩
      rcases h2 with ⟨u₂, ⟨hs2, _⟩, _, heq2⟩
      have hs1' : (syracuseVals m N).sum = S₁ := by rw [heq1, list_sum_ofFn_mart, hs1]
      have hs2' : (syracuseVals m N).sum = S₂ := by rw [heq2, list_sum_ofFn_mart, hs2]
      exact hne (hs1'.symm.trans hs2')
    have hdisj_u : ∀ S, Set.PairwiseDisjoint (U S : Set (Fin m → Fin S)) (fun u =>
        (@Finset.filter ℕ (fun N => syracuseVals m N = List.ofFn (fun i : Fin m => (u i).val + 1))
          (fun _ => Classical.propDecidable _) (oddIcc X))) := by
      intro S u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro N h1 h2
      simp only [Finset.mem_filter] at h1 h2
      have hlist : List.ofFn (fun i : Fin m => (u₁ i).val + 1) = List.ofFn (fun i : Fin m => (u₂ i).val + 1) :=
        h1.2.symm.trans h2.2
      apply hne; funext i
      have hi := congrArg (fun l => l[i.val]?) hlist
      simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
      have hfin : (⟨i.val, i.isLt⟩ : Fin m) = i := rfl
      rw [hfin] at hi
      exact Fin.ext (by omega)
    rw [hpart_S, Finset.card_biUnion hdisj_S]
    simp_rw [Finset.card_biUnion (hdisj_u _), Nat.cast_sum, Finset.sum_div]
  rw [hprob_eq]
  unfold syrTupleLawTrunc; simp only [hm0, ↓reduceIte]
  rw [← Finset.sum_sub_distrib]
  calc |∑ S ∈ Finset.range S_max, (∑ u ∈ U S, probOddIcc X (fun N => syracuseVals m N = List.ofFn (fun i : Fin m => (u i).val + 1)) -
            ∑ _u ∈ U S, (1 / 2 : ℝ) ^ S)|
      ≤ ∑ S ∈ Finset.range S_max, |∑ u ∈ U S, (probOddIcc X (fun N => syracuseVals m N = List.ofFn (fun i : Fin m => (u i).val + 1)) -
            (1 / 2 : ℝ) ^ S)| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun S _ => ?_)
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ S ∈ Finset.range S_max, ∑ u ∈ U S,
          |probOddIcc X (fun N => syracuseVals m N = List.ofFn (fun i : Fin m => (u i).val + 1)) - (1 / 2 : ℝ) ^ S| :=
        Finset.sum_le_sum fun S _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ Finset.range S_max, ∑ _u ∈ U S, (4 / (X : ℝ)) := by
        refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun u hu => ?_
        set as := List.ofFn (fun i : Fin m => (u i).val + 1)
        have hlen : as.length = m := by simp [as]
        have hsum : as.sum = S := by rw [list_sum_ofFn_mart]; exact (Finset.mem_filter.mp hu).2.1
        have hpos : ∀ a ∈ as, 1 ≤ a := by
          intro a ha; simp only [as, List.mem_ofFn] at ha
          rcases ha with ⟨i, rfl⟩; omega
        have hcyl := probOddIcc_syracuseVals_eq_abs_sub_le as hpos hX
        rwa [hlen, hsum] at hcyl
    _ ≤ ∑ S ∈ Finset.range S_max, (2 : ℝ) ^ S * (4 / (X : ℝ)) := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        -- `(U S).card ≤ 2^S` because `(U S).card * (1 / 2)^S ≤ syrSumProb m S ≤ 1`!
        have hle_prob : ((U S).card : ℝ) * (1 / 2 : ℝ) ^ S ≤ syrSumProb m S := by
          rw [syrSumProb_eq_trunc hm le_rfl]
          have hwt : ((U S).card : ℝ) * (1 / 2 : ℝ) ^ S = ∑ u ∈ U S, geomTupleWeight u := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [geomTupleWeight_eq_pow_sum, (Finset.mem_filter.mp hu).2.1]
          rw [hwt]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩)
            fun _ _ _ => by unfold geomTupleWeight; positivity
        have hprob1 : syrSumProb m S ≤ 1 := by
          have := sum_syrSumProb_le_one m (S + 1)
          exact le_trans (Finset.single_le_sum (fun k _ => syrSumProb_nonneg m k) (Finset.mem_range.mpr (by omega))) this
        have h1 : ((U S).card : ℝ) * (1 / 2 : ℝ) ^ S ≤ 1 := le_trans hle_prob hprob1
        have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S)
        have hcancel : ((U S).card : ℝ) * (1 / 2 : ℝ) ^ S * (2 : ℝ) ^ S = ((U S).card : ℝ) := by
          rw [mul_assoc, ← mul_pow]; norm_num
        linarith only [hmul, hcancel]
    _ ≤ 4 * (2 : ℝ) ^ S_max / (X : ℝ) := by
        rw [← Finset.sum_mul]
        have hgeom : ∑ S ∈ Finset.range S_max, (2 : ℝ) ^ S ≤ (2 : ℝ) ^ S_max := by
          have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) S_max
          rw [h]; norm_num
        have hmul := mul_le_mul_of_nonneg_right hgeom (by positivity : (0 : ℝ) ≤ 4 / (X : ℝ))
        linarith only [hmul, show (2 : ℝ) ^ S_max * (4 / (X : ℝ)) = 4 * (2 : ℝ) ^ S_max / (X : ℝ) by ring]

private theorem syrTupleLaw_sub_trunc_le_pm {m : ℕ} (hm : 1 ≤ m) (P : List ℕ → Prop) (S_max : ℕ) :
    syrTupleLaw m P - syrTupleLawTrunc m P S_max ≤ 1 - ∑ S ∈ Finset.range S_max, syrSumProb m S := by
  have hm0 : m ≠ 0 := by omega
  have hle : syrTupleLaw m P ≤ syrTupleLawTrunc m P S_max + (1 - ∑ S ∈ Finset.range S_max, syrSumProb m S) := by
    unfold syrTupleLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    by_cases hLS : L ≤ S_max
    · have h1 : syrTupleLawTrunc m P L ≤ syrTupleLawTrunc m P S_max := by
        unfold syrTupleLawTrunc; simp only [hm0, ↓reduceIte]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hLS)
          fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have h2 := sum_syrSumProb_le_one m S_max
      linarith only [h1, h2]
    · push Not at hLS
      have hdiff : syrTupleLawTrunc m P L - syrTupleLawTrunc m P S_max ≤
          ∑ S ∈ Finset.range L, syrSumProb m S - ∑ S ∈ Finset.range S_max, syrSumProb m S := by
        unfold syrTupleLawTrunc; simp only [hm0, ↓reduceIte]
        rw [← Finset.sum_sdiff (Finset.range_mono hLS.le), ← Finset.sum_sdiff (Finset.range_mono hLS.le)]
        simp only [add_sub_cancel_right]
        refine Finset.sum_le_sum fun S _ => ?_
        rw [syrSumProb_eq_trunc hm le_rfl]
        have hwt : ∀ u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
            (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
            (1 / 2 : ℝ) ^ S = geomTupleWeight u := fun u hu => by
          rw [geomTupleWeight_eq_pow_sum, (Finset.mem_filter.mp hu).2.1]
        rw [Finset.sum_congr rfl hwt]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩)
          fun _ _ _ => by unfold geomTupleWeight; positivity
      have hL1 := sum_syrSumProb_le_one m L
      linarith only [hdiff, hL1]
  linarith only [hle]

/-- **Full Single-Shot `2`-Adic CRT Tuple Transfer on `oddIcc X`**:
for EVERY `m ≥ 1`, EVERY `S_max : ℕ`, EVERY `X ≥ 1`, and EVERY `P : List ℕ → Prop`,
`|probOddIcc X (fun N => P (syracuseVals m N)) - syrTupleLaw m P|
  ≤ 8 * 2^S_max / X + 2 * (1 - ∑ S ∈ Finset.range S_max, syrSumProb m S)`! -/
private theorem tv_tuple_odd_Icc {m : ℕ} (hm : 1 ≤ m) (S_max : ℕ) {X : ℕ} (hX : 1 ≤ X)
    (P : List ℕ → Prop) :
    |probOddIcc X (fun N => P (syracuseVals m N)) - syrTupleLaw m P| ≤
      8 * (2 : ℝ) ^ S_max / (X : ℝ) + 2 * (1 - ∑ S ∈ Finset.range S_max, syrSumProb m S) := by
  have hm0 : m ≠ 0 := by omega
  have htr_P := probOddIcc_trunc_tuple_abs_sub_le hm S_max hX P
  have htr_T := probOddIcc_trunc_tuple_abs_sub_le hm S_max hX (fun _ => True)
  have hlaw_T : syrTupleLawTrunc m (fun _ => True) S_max = ∑ S ∈ Finset.range S_max, syrSumProb m S := by
    unfold syrTupleLawTrunc; simp only [hm0, ↓reduceIte, and_true]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [syrSumProb_eq_trunc hm le_rfl]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [geomTupleWeight_eq_pow_sum, (Finset.mem_filter.mp hu).2]
  rw [hlaw_T] at htr_T
  have htail_odd : probOddIcc X (fun N => S_max ≤ (syracuseVals m N).sum) ≤
      (1 - ∑ S ∈ Finset.range S_max, syrSumProb m S) + 4 * (2 : ℝ) ^ S_max / (X : ℝ) := by
    have hD_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
      rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
    have hsum1 : probOddIcc X (fun N => (syracuseVals m N).sum < S_max ∧ True) +
        probOddIcc X (fun N => S_max ≤ (syracuseVals m N).sum) = 1 := by
      unfold probOddIcc; rw [← add_div, ← Nat.cast_add, div_eq_one_iff_eq hD_pos.ne']
      norm_cast
      have h1 := Finset.card_filter_add_card_filter_not (s := oddIcc X) (fun N => (syracuseVals m N).sum < S_max)
      convert h1 using 2
      · congr 1; ext N; simp
      · congr 1; ext N; simp
    have hlo := (abs_le.mp htr_T).1
    linarith only [hsum1, hlo]
  have hdiff_odd : 0 ≤ probOddIcc X (fun N => P (syracuseVals m N)) -
      probOddIcc X (fun N => (syracuseVals m N).sum < S_max ∧ P (syracuseVals m N)) ∧
      probOddIcc X (fun N => P (syracuseVals m N)) -
      probOddIcc X (fun N => (syracuseVals m N).sum < S_max ∧ P (syracuseVals m N)) ≤
      probOddIcc X (fun N => S_max ≤ (syracuseVals m N).sum) := by
    constructor
    · have hle : probOddIcc X (fun N => (syracuseVals m N).sum < S_max ∧ P (syracuseVals m N)) ≤
          probOddIcc X (fun N => P (syracuseVals m N)) :=
        probOddIcc_mono X fun _ _ h => h.2
      linarith only [hle]
    · have hadd : probOddIcc X (fun N => P (syracuseVals m N)) ≤
          probOddIcc X (fun N => (syracuseVals m N).sum < S_max ∧ P (syracuseVals m N)) +
          probOddIcc X (fun N => S_max ≤ (syracuseVals m N).sum) := by
        unfold probOddIcc; rw [← add_div, ← Nat.cast_add]
        refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
        have hsub : (@Finset.filter ℕ (fun N => P (syracuseVals m N)) (fun _ => Classical.propDecidable _) (oddIcc X)) ⊆
            (@Finset.filter ℕ (fun N => (syracuseVals m N).sum < S_max ∧ P (syracuseVals m N)) (fun _ => Classical.propDecidable _) (oddIcc X)) ∪
            (@Finset.filter ℕ (fun N => S_max ≤ (syracuseVals m N).sum) (fun _ => Classical.propDecidable _) (oddIcc X)) := by
          intro N hN; simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
          by_cases hlt : (syracuseVals m N).sum < S_max
          · exact Or.inl ⟨hN.1, hlt, hN.2⟩
          · exact Or.inr ⟨hN.1, by omega⟩
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      linarith only [hadd]
  have hlaw_diff_lo : 0 ≤ syrTupleLaw m P - syrTupleLawTrunc m P S_max := by
    linarith only [syrTupleLawTrunc_le_syrTupleLaw_mart m P S_max]
  have hlaw_diff_hi : syrTupleLaw m P - syrTupleLawTrunc m P S_max ≤
      1 - ∑ S ∈ Finset.range S_max, syrSumProb m S := syrTupleLaw_sub_trunc_le_pm hm P S_max
  have htr_abs := abs_le.mp htr_P
  have h84 : 8 * (2 : ℝ) ^ S_max / (X : ℝ) = 2 * (4 * (2 : ℝ) ^ S_max / (X : ℝ)) := by ring
  have htail_nn : 0 ≤ 1 - ∑ S ∈ Finset.range S_max, syrSumProb m S := by
    linarith only [sum_syrSumProb_le_one m S_max]
  rw [abs_le]
  exact ⟨by linarith only [hdiff_odd.1, htr_abs.1, hlaw_diff_hi, h84, htail_nn,
            show 0 ≤ 4 * (2 : ℝ) ^ S_max / (X : ℝ) by positivity],
         by linarith only [hdiff_odd.2, htail_odd, htr_abs.2, hlaw_diff_lo, h84, htail_nn]⟩

/-- Helper: `probOddIcc X (P) ≤ probOddIcc X (Q) + probOddIcc X (R)` whenever `P → Q ∨ R` on `oddIcc X`. -/
private theorem probOddIcc_union_pm {X : ℕ} {P Q R : ℕ → Prop}
    (h : ∀ N ∈ oddIcc X, P N → Q N ∨ R N) :
    probOddIcc X P ≤ probOddIcc X Q + probOddIcc X R := by
  unfold probOddIcc; rw [← add_div, ← Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  have hsub : (@Finset.filter ℕ P (fun _ => Classical.propDecidable _) (oddIcc X)) ⊆
      (@Finset.filter ℕ Q (fun _ => Classical.propDecidable _) (oddIcc X)) ∪
      (@Finset.filter ℕ R (fun _ => Classical.propDecidable _) (oddIcc X)) := by
    intro N hN; simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
    rcases h N hN.1 hN.2 with hQ | hR
    · exact Or.inl ⟨hN.1, hQ⟩
    · exact Or.inr ⟨hN.1, hR⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Helper: `probOddIcc X (fun N => N ≤ X / M_cut) ≤ 4 / M_cut` for `M_cut ≥ 1` and `X ≥ M_cut`. -/
private theorem probOddIcc_small_le {X M_cut : ℕ} (hM : 1 ≤ M_cut) (hXM : M_cut ≤ X) :
    probOddIcc X (fun N => N ≤ X / M_cut) ≤ 4 / (M_cut : ℝ) := by
  unfold probOddIcc
  have hflt : (@Finset.filter ℕ (fun N => N ≤ X / M_cut) (fun _ => Classical.propDecidable _) (oddIcc X)) ⊆
      oddIcc (X / M_cut) := by
    intro N hN
    simp only [oddIcc, Finset.mem_filter, Finset.mem_Icc] at hN ⊢
    exact ⟨⟨hN.1.1.1, hN.2⟩, hN.1.2⟩
  have hcard : (((@Finset.filter ℕ (fun N => N ≤ X / M_cut) (fun _ => Classical.propDecidable _) (oddIcc X)).card) : ℝ) ≤
      (((X / M_cut + 1) / 2 : ℕ) : ℝ) := by
    rw [← oddIcc_card_eq]; exact Nat.cast_le.mpr (Finset.card_le_card hflt)
  have hM_pos : (0 : ℝ) < (M_cut : ℝ) := Nat.cast_pos.mpr hM
  have hnum : (((X / M_cut + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / (M_cut : ℝ) := by
    have h1 : 2 * (((X / M_cut + 1) / 2 : ℕ) : ℝ) ≤ ((X / M_cut : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show 2 * ((X / M_cut + 1) / 2) ≤ X / M_cut + 1 by omega)
    have h2 : ((X / M_cut : ℕ) : ℝ) ≤ (X : ℝ) / (M_cut : ℝ) := by
      rw [le_div_iff₀ hM_pos]; exact_mod_cast Nat.div_mul_le_self X M_cut
    have h3 : (1 : ℝ) ≤ (X : ℝ) / (M_cut : ℝ) := by
      rw [one_le_div hM_pos]; exact_mod_cast hXM
    linarith only [h1, h2, h3]
  have hden : (X : ℝ) / 4 ≤ ((oddIcc X).card : ℝ) := by
    rw [oddIcc_card_eq]
    have h1 : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show X ≤ 2 * ((X + 1) / 2) by omega)
    linarith only [h1]
  have hden_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
    rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (((@Finset.filter ℕ (fun N => N ≤ X / M_cut) (fun _ => Classical.propDecidable _) (oddIcc X)).card) : ℝ) /
        ((oddIcc X).card : ℝ)
      ≤ ((X : ℝ) / (M_cut : ℝ)) / ((X : ℝ) / 4) :=
        div_le_div₀ (by positivity) (le_trans hcard hnum) (by positivity) hden
    _ = 4 / (M_cut : ℝ) := by
        field_simp [hX_pos.ne', hM_pos.ne']

/-- **Theorem 2.1 (`syracuse_peak_pareto_continuity_bounds`) — Exact Two-Sided Continuity-Envelope
Peak-Ratio Bounds for Syracuse `4.82×` Past Terras (`0 < c < 1 / log(4/3)`)**:
for EVERY `0 < c < 1 / log(4/3)`, EVERY `R > 1`, EVERY `0 < δ < R - 1`, and EVERY `ε > 0`,
eventually in `X`:
`syrPeakLimit R - ε ≤ probOddIcc X (∃ j ≤ ⌊c log X⌋₊, R * n ≤ syracuseIter j n) ≤ syrPeakLimit (R - δ) + ε`! -/
theorem syracuse_peak_pareto_continuity_bounds {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {R δ ε : ℝ} (hR : 1 < R) (hδ0 : 0 < δ) (hδR : δ < R - 1) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      syrPeakLimit R - ε ≤
        probOddIcc X (fun n => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (syracuseIter j n : ℝ)) ∧
      probOddIcc X (fun n => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (syracuseIter j n : ℝ)) ≤
        syrPeakLimit (R - δ) + ε := by
  have hlogX_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- PART A: Lower bound `syrPeakLimit R - ε ≤ probOddIcc X (...)` via fixed horizon `m₀`:
  have hlower : ∀ᶠ X : ℕ in Filter.atTop,
      syrPeakLimit R - ε ≤
        probOddIcc X (fun n => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (syracuseIter j n : ℝ)) := by
    obtain ⟨m₀_raw, hm₀_spec⟩ := Metric.tendsto_atTop.mp (tendsto_syrPeakProb R) (ε / 3) (by positivity)
    set m₀ : ℕ := max m₀_raw 1
    have hm₀1 : 1 ≤ m₀ := le_max_right _ _
    have hm₀_close : syrPeakLimit R - ε / 3 ≤ syrPeakProb m₀ R := by
      have hd := hm₀_spec m₀ (le_max_left _ _)
      rw [Real.dist_eq, abs_lt] at hd; linarith only [hd.1]
    -- Choose fixed `S₀` so `2 * (1 - ∑_{S < S₀} syrSumProb m₀ S) ≤ ε / 3`:
    have hpow_zero : Filter.Tendsto (fun S : ℕ => 2 * ((2 : ℝ) ^ m₀ * (3 / 4 : ℝ) ^ (S + 1))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun S : ℕ => (3 / 4 : ℝ) ^ (S + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num)).comp
          (Filter.tendsto_add_atTop_nat 1)
      simpa only [mul_zero] using (h1.const_mul ((2 : ℝ) ^ m₀)).const_mul 2
    obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp hpow_zero (ε / 3) (by positivity)
    have htail_S₀ : 2 * (1 - ∑ S ∈ Finset.range (S₀ + 1), syrSumProb m₀ S) ≤ ε / 3 := by
      have h1 := one_sub_sum_syrSumProb_le_four_thirds hm₀1 S₀
      have h2 := hS₀ S₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      linarith only [h1, h2]
    filter_upwards [Filter.eventually_ge_atTop (max 2 (⌈24 * (2 : ℝ) ^ (S₀ + 1) / ε⌉₊ + 1)),
      hlogX_top.eventually_ge_atTop (((m₀ : ℝ) + 1) / c)] with X hX hL
    have hX1 : 1 ≤ X := by omega
    have hm₀_le : m₀ ≤ ⌊c * Real.log (X : ℝ)⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]
      have := (div_le_iff₀ hc0).mp hL; linarith only [this]
    have hinc : probOddIcc X (fun n => ∃ j ≤ m₀, R ≤ syrMart j (syracuseVals m₀ n)) ≤
        probOddIcc X (fun n => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (syracuseIter j n : ℝ)) := by
      refine probOddIcc_mono X fun n hn ⟨j, hj, hRj⟩ => ⟨j, le_trans hj hm₀_le, ?_⟩
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact le_trans (mul_le_mul_of_nonneg_right hRj hn_nn) (syrMart_mul_le_syracuseIter hj n)
    have htv := (abs_le.mp (tv_tuple_odd_Icc hm₀1 (S₀ + 1) hX1 (fun u => ∃ j ≤ m₀, R ≤ syrMart j u))).1
    have hcrt_le : 8 * (2 : ℝ) ^ (S₀ + 1) / (X : ℝ) ≤ ε / 3 := by
      have hX_ge : 24 * (2 : ℝ) ^ (S₀ + 1) / ε ≤ (X : ℝ) := by
        have h1 : (⌈24 * (2 : ℝ) ^ (S₀ + 1) / ε⌉₊ : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast (show ⌈24 * (2 : ℝ) ^ (S₀ + 1) / ε⌉₊ ≤ X by omega)
        exact le_trans (Nat.le_ceil _) h1
      rw [div_le_iff₀ (Nat.cast_pos.mpr hX1)]
      have := (div_le_iff₀ hε).mp hX_ge
      linarith only [this]
    change -(8 * (2 : ℝ) ^ (S₀ + 1) / (X : ℝ) + 2 * (1 - ∑ S ∈ Finset.range (S₀ + 1), syrSumProb m₀ S)) ≤
      probOddIcc X (fun n => ∃ j ≤ m₀, R ≤ syrMart j (syracuseVals m₀ n)) - syrPeakProb m₀ R at htv
    linarith only [hm₀_close, hinc, htv, hcrt_le, htail_S₀]
  -- PART B: Upper bound `probOddIcc X (...) ≤ syrPeakLimit (R - δ) + ε` via early `m_base(X)` + late FLLN envelope!
  have hupper : ∀ᶠ X : ℕ in Filter.atTop,
      probOddIcc X (fun n => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (syracuseIter j n : ℝ)) ≤
        syrPeakLimit (R - δ) + ε := by
    set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
    have hc_lt_c' : c < c' := by dsimp only [c']; linarith only [hc_hi]
    have hc'0 : 0 < c' := lt_trans hc0 hc_lt_c'
    have hc'_hi : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith only [hc_hi]
    obtain ⟨K_orb, hK_orb_pos, horb⟩ := probOddIcc_log_orbit_approx 1 le_rfl hc0 hc_hi
    -- Diffusive FLLN envelope at `c'` with `ω(N) = (log N)^(1/4)`:
    have hω_top : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro B
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlogX_top.eventually_ge_atTop ((max B 1) ^ (4 : ℕ)))
      refine ⟨N₁, fun N hN => ?_⟩
      have hB1 : 0 ≤ max B 1 := by linarith only [le_max_right B 1]
      have hr := Real.rpow_le_rpow (pow_nonneg hB1 4) (hN₁ N hN) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB1,
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
      exact le_trans (le_max_left B 1) hr
    have hflln := collatz_diffusive_flln_envelope_odd_Icc hc'0 hc'_hi hω_top
    obtain ⟨X_flln, hXflln⟩ := Metric.tendsto_atTop.mp hflln (ε / 6) (by positivity)
    -- Small-`N` cutoff `M_cut`:
    set M_cut : ℕ := ⌈24 / ε⌉₊ + 1
    have hMcut1 : 1 ≤ M_cut := by dsimp only [M_cut]; omega
    have h4Mcut : 4 / (M_cut : ℝ) ≤ ε / 6 := by
      have hge : 24 / ε ≤ (M_cut : ℝ) := by
        have h1 : (⌈24 / ε⌉₊ : ℝ) ≤ (M_cut : ℝ) := by dsimp only [M_cut]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) ⌈24 / ε⌉₊]
        exact le_trans (Nat.le_ceil _) h1
      rw [div_le_iff₀ (Nat.cast_pos.mpr hMcut1)]
      have := (div_le_iff₀ hε).mp hge; linarith only [this]
    -- Exponential factor for `m_base(X) = ⌊(1 / 12) * log X / log 2⌋₊` and `S_base(X) = 6 * m_base(X)`:
    set α_orb : ℝ := (1 - c * Real.log (4 / 3 : ℝ)) / 4
    have hα_pos : 0 < α_orb := by
      dsimp only [α_orb]; have := (lt_div_iff₀ log_four_thirds_pos_pm).mp hc_hi; linarith only [this]
    have hlog_ratio_pos : 0 < Real.log (R / (R - δ)) :=
      Real.log_pos (by rw [one_lt_div (by linarith only [hR, hδR])]; linarith only [hδ0])
    have hm_base_top : Filter.Tendsto (fun X : ℕ => ⌊(1 / 12 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊)
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro M
      obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (hlogX_top.eventually_ge_atTop (12 * Real.log 2 * ((M : ℝ) + 1)))
      refine ⟨X₁, fun X hX => ?_⟩
      have hL := hX₁ X hX
      rw [Nat.le_floor_iff (by positivity)]
      rw [le_div_iff₀ log_two_pos_pm]; linarith only [hL, log_two_pos_pm]
    have htail_base_zero : Filter.Tendsto (fun X : ℕ =>
        2 * ((2 : ℝ) ^ ⌊(1 / 12 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ *
          (3 / 4 : ℝ) ^ (6 * ⌊(1 / 12 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ + 1)))
        Filter.atTop (nhds 0) := by
      have hrho : (0 : ℝ) ≤ 729 / 2048 ∧ (729 / 2048 : ℝ) < 1 := by norm_num
      have hpow0 : Filter.Tendsto (fun m : ℕ => 2 * (729 / 2048 : ℝ) ^ m) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hrho.1 hrho.2).const_mul 2
      refine squeeze_zero (fun X => by positivity) (fun X => ?_) (hpow0.comp hm_base_top)
      set mb := ⌊(1 / 12 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊
      have hstep : (2 : ℝ) ^ mb * (3 / 4 : ℝ) ^ (6 * mb + 1) ≤ (729 / 2048 : ℝ) ^ mb := by
        rw [pow_succ, pow_mul, ← mul_assoc, ← mul_pow]
        have hval : (2 : ℝ) * (3 / 4 : ℝ) ^ 6 = 729 / 2048 := by norm_num
        rw [hval]
        nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 729 / 2048) mb]
      dsimp only [Function.comp_apply]
      linarith only [hstep]
    -- Also `8 * X^(-1/2) → 0`, `X^(-α_orb) → 0`, `K_orb / log X → 0`, and late-regime FLLN gap:
    set L_late : ℝ := max 16 (max (Real.log (M_cut : ℝ) / (1 - c / c') + 4)
      (max (Real.log (1 / Real.log (R / (R - δ)) + 1) / α_orb + 4)
        (max (6 * K_orb / ε + 4)
          (max (2 * Real.log (96 / ε + 1) + 4)
            ((48 * Real.log 2 / Real.log (4 / 3 : ℝ) + 4) ^ (4 : ℕ) + 48 * Real.log 2 / Real.log (4 / 3 : ℝ) + 4)))))
    obtain ⟨X_t, hXt⟩ := Metric.tendsto_atTop.mp htail_base_zero (ε / 6) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop (max (max X_flln M_cut) (max X_t 16)),
      hm_base_top.eventually_ge_atTop 4,
      hlogX_top.eventually_ge_atTop L_late] with X hX hmb4 hL
    have hX2 : 2 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL16 : 16 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hL
    have hL_pos : 0 < Real.log (X : ℝ) := by linarith only [hL16]
    set m_b : ℕ := ⌊(1 / 12 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊
    set M_X : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
    -- Define the 4 bad events + main early martingale event:
    set E_tar : ℕ → Prop := fun n => ∃ j ≤ M_X, R * (n : ℝ) ≤ (syracuseIter j n : ℝ)
    set E_early : ℕ → Prop := fun n => ∃ j ≤ m_b, R - δ ≤ syrMart j (syracuseVals m_b n)
    set E_orb : ℕ → Prop := fun n => ∃ j ≤ M_X,
      (X : ℝ) ^ (-α_orb) < Real.log (syracuseIter j n : ℝ) -
        (Real.log (n : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j n).sum : ℝ) * Real.log 2)
    set E_small : ℕ → Prop := fun n => n ≤ X / M_cut
    set E_flln_bad : ℕ → Prop := fun n => ¬ ∀ j ≤ ⌊c' * Real.log (n : ℝ)⌋₊,
      |Real.log (syracuseIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)| ≤
        (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (n : ℝ))
    -- 1. Check inclusion `E_tar n → E_early n ∨ E_orb n ∨ E_small n ∨ E_flln_bad n` on `oddIcc X`:
    have h_imp : ∀ n ∈ oddIcc X, E_tar n → E_early n ∨ (E_orb n ∨ (E_small n ∨ E_flln_bad n)) := by
      intro n hn ⟨j, hjM, hRn⟩
      by_cases horb_n : E_orb n
      · exact Or.inr (Or.inl horb_n)
      · by_cases hsm_n : E_small n
        · exact Or.inr (Or.inr (Or.inl hsm_n))
        · by_cases hf_n : E_flln_bad n
          · exact Or.inr (Or.inr (Or.inr hf_n))
          · left
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
            have hn_leX : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
            have hsyr_pos : (0 : ℝ) < (syracuseIter j n : ℝ) := Nat.cast_pos.mpr (by
              cases j with
              | zero => rw [syracuseIter_zero]; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
              | succ j' => rw [syracuseIter_succ']; exact syracuseStep_pos _)
            -- First rule out `m_b < j`:
            have hj_le_mb : j ≤ m_b := by
              by_contra hgt; push Not at hgt
              -- From `¬ E_small n`, `X / M_cut < n`, hence `c * log X ≤ c' * log n` and `j ≤ ⌊c' * log n⌋₊`:
              have hX_lt_Mn : (X : ℝ) < (M_cut : ℝ) * (n : ℝ) := by
                have hgt_nat : X / M_cut < n := by dsimp only [E_small] at hsm_n; omega
                have h1 : X < (X / M_cut + 1) * M_cut := by
                  have := Nat.div_add_mod X M_cut; have := Nat.mod_lt X (by omega : 0 < M_cut)
                  nlinarith only [this, ‹M_cut * (X / M_cut) + X % M_cut = X›]
                have h2 : (X / M_cut + 1) * M_cut ≤ n * M_cut := Nat.mul_le_mul_right M_cut hgt_nat
                have hnat : X < M_cut * n := by linarith only [h1, h2, Nat.mul_comm n M_cut]
                exact_mod_cast hnat
              have hlogn_ge : Real.log (X : ℝ) - Real.log (M_cut : ℝ) ≤ Real.log (n : ℝ) := by
                have hdiv : (X : ℝ) / (M_cut : ℝ) < (n : ℝ) := (div_lt_iff₀' (Nat.cast_pos.mpr hMcut1)).mpr hX_lt_Mn
                have hlg := Real.log_le_log (by positivity) hdiv.le
                rwa [Real.log_div hX_pos.ne' (Nat.cast_ne_zero.mpr (by omega))] at hlg
              have hlogn_le : Real.log (n : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hn_pos (Nat.cast_le.mpr hn_leX)
              have hc_le_c' : c * Real.log (X : ℝ) ≤ c' * Real.log (n : ℝ) := by
                have h1 : Real.log (M_cut : ℝ) / (1 - c / c') ≤ Real.log (X : ℝ) := by
                  have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL); linarith only [this]
                have h1cc : 0 < 1 - c / c' := by rw [sub_pos, div_lt_one hc'0]; exact hc_lt_c'
                have h2 : Real.log (M_cut : ℝ) ≤ (1 - c / c') * Real.log (X : ℝ) := by
                  have := (div_le_iff₀ h1cc).mp h1; linarith only [this]
                have h3 : (c / c') * Real.log (X : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlogn_ge, h2]
                have hmul := mul_le_mul_of_nonneg_left h3 hc'0.le
                have hrew : c' * (c / c' * Real.log (X : ℝ)) = c * Real.log (X : ℝ) := by field_simp [hc'0.ne']
                linarith only [hmul, hrew]
              have hj_c' : j ≤ ⌊c' * Real.log (n : ℝ)⌋₊ := le_trans hjM (Nat.floor_mono hc_le_c')
              have hf_all : ∀ j' ≤ ⌊c' * Real.log (n : ℝ)⌋₊,
                  |Real.log (syracuseIter j' n : ℝ) - Real.log (n : ℝ) + (j' : ℝ) * Real.log (4 / 3 : ℝ)| ≤
                    (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
                dsimp only [E_flln_bad] at hf_n; push Not at hf_n; exact hf_n
              have hfj := (abs_le.mp (hf_all j hj_c')).2
              -- Since `j ≥ m_b ≥ (1 / 24) * log X / log 2` and `(log n)^(3/4) ≤ (log X)^(3/4)`:
              have hmb_ge : Real.log (X : ℝ) / (24 * Real.log 2) ≤ (m_b : ℝ) := by
                have hlt := Nat.lt_floor_add_one ((1 / 12 : ℝ) * Real.log (X : ℝ) / Real.log 2)
                have hmb_1 : (1 : ℝ) ≤ (m_b : ℝ) := by exact_mod_cast (show 1 ≤ m_b by omega)
                have hL_ge24 : 24 * Real.log 2 ≤ Real.log (X : ℝ) := by
                  have hlog2_lt1 : Real.log 2 < 1 := by
                    have : (2 : ℝ) < Real.exp 1 := by linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
                    have h := Real.log_lt_log (by norm_num) this; rwa [Real.log_exp] at h
                  have h3 : 48 * Real.log 2 / Real.log (4 / 3 : ℝ) ≤ Real.log (X : ℝ) := by
                    have hbase := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))))
                    have hnn : 0 ≤ (48 * Real.log 2 / Real.log (4 / 3 : ℝ) + 4) ^ (4 : ℕ) := by positivity
                    linarith only [hbase, hnn]
                  have hlog43_lt1 : Real.log (4 / 3 : ℝ) < 1 := by
                    have : (4 / 3 : ℝ) < Real.exp 1 := by linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
                    have h := Real.log_lt_log (by norm_num) this; rwa [Real.log_exp] at h
                  have hdiv : 24 * Real.log 2 ≤ 48 * Real.log 2 / Real.log (4 / 3 : ℝ) := by
                    rw [le_div_iff₀ log_four_thirds_pos_pm]; nlinarith only [hlog43_lt1, log_two_pos_pm]
                  linarith only [h3, hdiv]
                have h1 : (1 / 12 : ℝ) * Real.log (X : ℝ) / Real.log 2 - 1 ≥ Real.log (X : ℝ) / (24 * Real.log 2) := by
                  have hrew : (1 / 12 : ℝ) * Real.log (X : ℝ) / Real.log 2 - Real.log (X : ℝ) / (24 * Real.log 2) =
                      Real.log (X : ℝ) / (24 * Real.log 2) := by field_simp [log_two_pos_pm.ne']; ring
                  have hge1 : 1 ≤ Real.log (X : ℝ) / (24 * Real.log 2) := by
                    rw [one_le_div (by positivity)]; exact hL_ge24
                  linarith only [hrew, hge1]
                linarith only [hlt, h1]
              have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1)
              have hrpow_le : (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤
                  (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) := by
                have h1 : (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) :=
                  Real.rpow_le_rpow hlogn_nn hlogn_le (by norm_num)
                have h2 : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_le_sqrt hlogn_le
                have h3 : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ)) = (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]; norm_num
                rw [← h3]
                exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.rpow_nonneg hL_pos.le _)
              have hdrift_gt : (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) < (j : ℝ) * Real.log (4 / 3 : ℝ) := by
                have h4th : 48 * Real.log 2 / Real.log (4 / 3 : ℝ) < (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
                  have h4 : (48 * Real.log 2 / Real.log (4 / 3 : ℝ) + 4) ^ (4 : ℕ) ≤ Real.log (X : ℝ) := by
                    have hbase := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))))
                    have hnn : 0 ≤ 48 * Real.log 2 / Real.log (4 / 3 : ℝ) := by positivity
                    linarith only [hbase, hnn]
                  have hr := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
                  linarith only [hr]
                have hmul := mul_lt_mul_of_pos_right h4th (Real.rpow_pos_of_pos hL_pos (3 / 4 : ℝ))
                rw [← Real.rpow_add hL_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at hmul
                have hj_ge_mb : (m_b : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hgt.le
                have h2 : (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) <
                    (Real.log (X : ℝ) / (24 * Real.log 2)) * Real.log (4 / 3 : ℝ) := by
                  have h3 : (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) * (24 * Real.log 2) <
                      Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) := by
                    have hrew : 48 * Real.log 2 / Real.log (4 / 3 : ℝ) * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) =
                        (48 * Real.log 2 * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) / Real.log (4 / 3 : ℝ) := by ring
                    rw [hrew, div_lt_iff₀ log_four_thirds_pos_pm] at hmul
                    nlinarith only [hmul, Real.rpow_pos_of_pos hL_pos (3 / 4 : ℝ), log_two_pos_pm]
                  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
                  exact h3
                have h4 := mul_le_mul_of_nonneg_right (le_trans hmb_ge hj_ge_mb) log_four_thirds_pos_pm.le
                linarith only [h2, h4]
              have hlog_lt : Real.log (syracuseIter j n : ℝ) < Real.log (n : ℝ) := by
                linarith only [hfj, hrpow_le, hdrift_gt]
              have hlog_ge : Real.log (n : ℝ) < Real.log (syracuseIter j n : ℝ) := by
                have hlt : (n : ℝ) < (syracuseIter j n : ℝ) := by nlinarith only [hRn, hR, hn_pos]
                exact Real.log_lt_log hn_pos hlt
              linarith only [hlog_lt, hlog_ge]
            -- Now `j ≤ m_b`, and `¬ E_orb n` gives `log(Syr^j n) - (log n + j log 3 - S_j log 2) ≤ X^(-α_orb) ≤ log(R / (R - δ))`:
            refine ⟨j, hj_le_mb, ?_⟩
            have horb_j : Real.log (syracuseIter j n : ℝ) -
                (Real.log (n : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j n).sum : ℝ) * Real.log 2) ≤
                (X : ℝ) ^ (-α_orb) := by
              have hnot : ¬ ((X : ℝ) ^ (-α_orb) < Real.log (syracuseIter j n : ℝ) -
                  (Real.log (n : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j n).sum : ℝ) * Real.log 2)) :=
                fun h => horb_n ⟨j, hjM, h⟩
              linarith only [not_lt.mp hnot]
            have hXα_le : (X : ℝ) ^ (-α_orb) ≤ Real.log (R / (R - δ)) := by
              have hLα : Real.log (1 / Real.log (R / (R - δ)) + 1) ≤ α_orb * Real.log (X : ℝ) := by
                have h1 : Real.log (1 / Real.log (R / (R - δ)) + 1) / α_orb ≤ Real.log (X : ℝ) := by
                  have hbase := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
                  linarith only [hbase]
                have := (div_le_iff₀ hα_pos).mp h1; linarith only [this]
              rw [Real.rpow_def_of_pos hX_pos, show Real.log (X : ℝ) * -α_orb = -(α_orb * Real.log (X : ℝ)) by ring,
                  Real.exp_neg]
              calc (Real.exp (α_orb * Real.log (X : ℝ)))⁻¹
                  ≤ (1 / Real.log (R / (R - δ)) + 1)⁻¹ :=
                    inv_anti₀ (by positivity) (by
                      calc 1 / Real.log (R / (R - δ)) + 1
                          = Real.exp (Real.log (1 / Real.log (R / (R - δ)) + 1)) := (Real.exp_log (by positivity)).symm
                        _ ≤ Real.exp (α_orb * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hLα)
                _ ≤ Real.log (R / (R - δ)) := by
                    rw [inv_le_iff_one_le_mul₀ (by positivity)]
                    have hrew : (1 / Real.log (R / (R - δ)) + 1) * Real.log (R / (R - δ)) =
                        1 + Real.log (R / (R - δ)) := by field_simp [hlog_ratio_pos.ne']
                    linarith only [hrew, hlog_ratio_pos]
            have hlog_Rn : Real.log R + Real.log (n : ℝ) ≤ Real.log (syracuseIter j n : ℝ) := by
              rw [← Real.log_mul (by linarith only [hR]) hn_pos.ne']
              exact Real.log_le_log (by positivity) hRn
            have hlog_mart : Real.log (syrMart j (syracuseVals m_b n)) =
                (j : ℝ) * Real.log 3 - ((syracuseVals j n).sum : ℝ) * Real.log 2 := by
              unfold syrMart
              rw [syracuseVals_take_eq hj_le_mb, Real.log_div (by positivity) (by positivity),
                  Real.log_pow, Real.log_pow]
            have hlog_sub : Real.log (R / (R - δ)) = Real.log R - Real.log (R - δ) :=
              Real.log_div (by linarith only [hR]) (by linarith only [hR, hδR])
            have hlog_ge : Real.log (R - δ) ≤ Real.log (syrMart j (syracuseVals m_b n)) := by
              linarith only [horb_j, hXα_le, hlog_Rn, hlog_mart, hlog_sub]
            exact (Real.log_le_log_iff (by linarith only [hR, hδR]) (syrMart_pos _ _)).mp hlog_ge
    -- 2. Union bound on `oddIcc X`:
    have hu1 := probOddIcc_union_pm h_imp
    have hu2 := probOddIcc_union_pm (X := X) (P := fun n => E_orb n ∨ (E_small n ∨ E_flln_bad n))
      (Q := E_orb) (R := fun n => E_small n ∨ E_flln_bad n) (fun _ _ h => h)
    have hu3 := probOddIcc_union_pm (X := X) (P := fun n => E_small n ∨ E_flln_bad n)
      (Q := E_small) (R := E_flln_bad) (fun _ _ h => h)
    -- 3. Bound each of the 4 terms:
    have h_orb_bd : probOddIcc X E_orb ≤ ε / 6 := by
      have h1 := horb hX2 (m := M_X) le_rfl
      rw [Nat.cast_one, Real.rpow_neg_one] at h1
      have hL_orb : 6 * K_orb / ε ≤ Real.log (X : ℝ) := by
        have hbase := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)))
        linarith only [hbase]
      have hdiv : K_orb * (Real.log (X : ℝ))⁻¹ ≤ ε / 6 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hL_pos]
        have := (div_le_iff₀ hε).mp hL_orb; linarith only [this]
      exact le_trans h1 hdiv
    have h_small_bd : probOddIcc X E_small ≤ ε / 6 :=
      le_trans (probOddIcc_small_le hMcut1 (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))) h4Mcut
    have h_flln_bd : probOddIcc X E_flln_bad ≤ ε / 6 := by
      have hd := hXflln X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
      rw [Real.dist_eq, abs_lt] at hd
      have hD_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
        rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
      have hsum1 : probOddIcc X (fun n => ¬ E_flln_bad n) + probOddIcc X E_flln_bad = 1 := by
        unfold probOddIcc; rw [← add_div, ← Nat.cast_add, div_eq_one_iff_eq hD_pos.ne']
        norm_cast
        have h1 := Finset.card_filter_add_card_filter_not (s := oddIcc X) E_flln_bad
        rw [add_comm] at h1
        have hflt1 : (@Finset.filter ℕ (fun n => ¬ E_flln_bad n) (fun _ => Classical.propDecidable _) (oddIcc X)) =
            (oddIcc X).filter (fun n => ¬ E_flln_bad n) := by ext n; simp
        have hflt2 : (@Finset.filter ℕ E_flln_bad (fun _ => Classical.propDecidable _) (oddIcc X)) =
            (oddIcc X).filter E_flln_bad := by ext n; simp
        rw [hflt1, hflt2]; exact h1
      have hneg_eq : probOddIcc X (fun n => ¬ E_flln_bad n) =
          probOddIcc X (fun N => ∀ j ≤ ⌊c' * Real.log (N : ℝ)⌋₊,
            |Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)| ≤
              (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (N : ℝ))) :=
        probOddIcc_congr X fun n _ => by dsimp only [E_flln_bad]; exact not_not
      linarith only [hd.1, hsum1, hneg_eq]
    have h_early_bd : probOddIcc X E_early ≤ syrPeakLimit (R - δ) + ε / 2 := by
      have htv := (abs_le.mp (tv_tuple_odd_Icc (by omega : 1 ≤ m_b) (6 * m_b + 1) (by omega : 1 ≤ X)
        (fun u => ∃ j ≤ m_b, R - δ ≤ syrMart j u))).2
      change probOddIcc X E_early - syrPeakProb m_b (R - δ) ≤ _ at htv
      have hpeak_le : syrPeakProb m_b (R - δ) ≤ syrPeakLimit (R - δ) :=
        le_csSup ⟨1, by rintro _ ⟨k, rfl⟩; exact syrPeakProb_le_one k _⟩ ⟨m_b, rfl⟩
      have h2S_le : 8 * (2 : ℝ) ^ (6 * m_b + 1) / (X : ℝ) ≤ ε / 6 := by
        have h6mb : (6 * m_b : ℝ) * Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) := by
          have hfl : (m_b : ℝ) ≤ (1 / 12 : ℝ) * Real.log (X : ℝ) / Real.log 2 := Nat.floor_le (by positivity)
          have hmul := (le_div_iff₀ log_two_pos_pm).mp hfl
          linarith only [hmul]
        have h2pow : (2 : ℝ) ^ (6 * m_b + 1) ≤ 2 * Real.sqrt (X : ℝ) := by
          rw [pow_succ, show (2 : ℝ) ^ (6 * m_b) = Real.exp ((6 * m_b : ℝ) * Real.log 2) by
            rw [show (6 : ℝ) * (m_b : ℝ) = ((6 * m_b : ℕ) : ℝ) by push_cast; ring,
                Real.exp_nat_mul, Real.exp_log (by norm_num)]]
          have hexp : Real.exp ((6 * m_b : ℝ) * Real.log 2) ≤ Real.sqrt (X : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos]
            exact Real.exp_le_exp.mpr (by linarith only [h6mb])
          linarith only [hexp]
        have hrt_ge : 96 / ε ≤ Real.sqrt (X : ℝ) := by
          have hL_crt : 2 * Real.log (96 / ε + 1) ≤ Real.log (X : ℝ) := by
            have hbase := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))))
            linarith only [hbase]
          have h1 : 96 / ε + 1 ≤ Real.sqrt (X : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos]
            calc 96 / ε + 1 = Real.exp (Real.log (96 / ε + 1)) := (Real.exp_log (by positivity)).symm
              _ ≤ Real.exp (Real.log (X : ℝ) * (1 / 2)) := Real.exp_le_exp.mpr (by linarith only [hL_crt])
          linarith only [h1]
        have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
        calc 8 * (2 : ℝ) ^ (6 * m_b + 1) / (X : ℝ)
            ≤ 8 * (2 * Real.sqrt (X : ℝ)) / (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by
              rw [hsq]; exact div_le_div_of_nonneg_right (by linarith only [h2pow]) hX_pos.le
          _ = 16 / Real.sqrt (X : ℝ) := by field_simp [(Real.sqrt_pos.mpr hX_pos).ne']; ring
          _ ≤ ε / 6 := by
              rw [div_le_iff₀ (Real.sqrt_pos.mpr hX_pos)]
              have := (div_le_iff₀ hε).mp hrt_ge; linarith only [this]
      have htail_bd : 2 * (1 - ∑ S ∈ Finset.range (6 * m_b + 1), syrSumProb m_b S) ≤ ε / 6 := by
        have h1 := one_sub_sum_syrSumProb_le_four_thirds (by omega : 1 ≤ m_b) (6 * m_b)
        have h2 := hXt X (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
        linarith only [h1, h2]
      linarith only [htv, hpeak_le, h2S_le, htail_bd, hε]
    linarith only [hu1, hu2, hu3, h_orb_bd, h_small_bd, h_flln_bd, h_early_bd]
  exact hlower.and hupper

/-- **Theorem 2.2 (`syracuse_peak_pareto_sandwich_odd_Icc`) — Unconditional Two-Sided
Cramér–Lundberg Pareto-`1` Peak-Ratio Law for Syracuse `4.82×` Past Terras**:
for EVERY `0 < c < 1 / log(4/3)`, EVERY `R > 1`, and EVERY `ε > 0`, eventually in `X`:
`2 / (3 * R) - ε ≤ probOddIcc X (∃ j ≤ ⌊c log X⌋₊, R * n ≤ syracuseIter j n) ≤ 1 / R + ε`! -/
theorem syracuse_peak_pareto_sandwich_odd_Icc {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {R ε : ℝ} (hR : 1 < R) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      2 / (3 * R) - ε ≤
        probOddIcc X (fun n => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (syracuseIter j n : ℝ)) ∧
      probOddIcc X (fun n => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (syracuseIter j n : ℝ)) ≤
        1 / R + ε := by
  have hR_pos : 0 < R := by linarith only [hR]
  set δ : ℝ := min ((R - 1) / 2) (ε * R ^ 2 / (2 * (2 + ε * R)))
  have hδ0 : 0 < δ := lt_min (by linarith only [hR]) (by positivity)
  have hδR : δ < R - 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hR])
  have hRδ_gt1 : 1 < R - δ := by linarith only [hδR]
  have hinv_ub : 1 / (R - δ) ≤ 1 / R + ε / 2 := by
    have hδ_le : δ ≤ ε * R ^ 2 / (2 * (2 + ε * R)) := min_le_right _ _
    have hmul : δ * (2 * (2 + ε * R)) ≤ ε * R ^ 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * (2 + ε * R))).mp hδ_le; linarith only [this]
    have hdiff : 1 / (R - δ) - 1 / R = δ / ((R - δ) * R) := by
      field_simp [(by linarith only [hRδ_gt1] : R - δ ≠ 0), hR_pos.ne']; ring
    rw [show 1 / (R - δ) ≤ 1 / R + ε / 2 ↔ 1 / (R - δ) - 1 / R ≤ ε / 2 by constructor <;> intro h <;> linarith only [h],
        hdiff, div_le_iff₀ (by positivity : 0 < (R - δ) * R)]
    have hδ_half : R / 2 ≤ R - δ := by
      have h1 : δ ≤ (R - 1) / 2 := min_le_left _ _
      linarith only [h1, hR]
    nlinarith only [hmul, hδ_half, hR_pos, hε]
  have hbd := syracuse_peak_pareto_continuity_bounds hc0 hc_hi hR hδ0 hδR (show 0 < ε / 2 by positivity)
  filter_upwards [hbd] with X ⟨hlo, hhi⟩
  have hs1 := (syrPeakLimit_pareto_sandwich hR.le).1
  have hs2 := (syrPeakLimit_pareto_sandwich hRδ_gt1.le).2
  exact ⟨by linarith only [hlo, hs1, hε], by linarith only [hhi, hs2, hinv_ub]⟩

/-- **Theorem 2.3 (`syracuse_peak_pareto_continuity_limit`) — Exact Continuity-Point Limit**:
at every continuity point `R > 1` of `syrPeakLimit`,
`probOddIcc X (∃ j ≤ ⌊c log X⌋₊, R * n ≤ syracuseIter j n) → syrPeakLimit R` as `X → ∞`! -/
theorem syracuse_peak_pareto_continuity_limit {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {R : ℝ} (hR : 1 < R) (hcont : ContinuousAt syrPeakLimit R) :
    Filter.Tendsto (fun X : ℕ =>
      probOddIcc X (fun n => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (syracuseIter j n : ℝ)))
      Filter.atTop (nhds (syrPeakLimit R)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by positivity)
  set δ : ℝ := min (δ₀ / 2) ((R - 1) / 2)
  have hδ0 : 0 < δ := lt_min (by positivity) (by linarith only [hR])
  have hδR : δ < R - 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith only [hR])
  have hclose : syrPeakLimit (R - δ) < syrPeakLimit R + ε / 2 := by
    have hd : dist (R - δ) R < δ₀ := by
      rw [Real.dist_eq, show R - δ - R = -δ by ring, abs_neg, abs_of_pos hδ0]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith only [hδ₀_pos])
    have := hδ₀ hd
    rw [Real.dist_eq, abs_lt] at this
    linarith only [this.2]
  have hbd := syracuse_peak_pareto_continuity_bounds hc0 hc_hi hR hδ0 hδR (show 0 < ε / 2 by positivity)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hbd
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hlo, hhi⟩ := hX₀ X hX
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hlo, hε], by linarith only [hhi, hclose]⟩

end SyracusePeakParetoLaw

/-!
## §3. Exact Two-Sided Pareto-`1` Peak-Ratio Laws for Standard & Compressed Collatz on ALL `[1, X]`
-/

section StandardAndCompressedPeakLaws

private theorem syracuseCollatzSteps_eq_add_sum (j n : ℕ) :
    syracuseCollatzSteps j n = j + (syracuseVals j n).sum := by
  induction j generalizing n with
  | zero => simp [syracuseCollatzSteps, syracuseVals]
  | succ j ih =>
    simp only [syracuseCollatzSteps, syracuseVals, List.sum_cons, ih]
    omega

private theorem collatzIter_pow_two_mul_le (v m : ℕ) {k : ℕ} (hk : k ≤ v) :
    collatzIter k (2 ^ v * m) = 2 ^ (v - k) * m := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    cases v with
    | zero => omega
    | succ v =>
      rw [collatzIter_succ]
      have hev : (2 ^ (v + 1) * m) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      rw [collatzStep_even hev, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
      simpa only [Nat.succ_sub_succ_eq_sub] using ih v (by omega)

private theorem collatzIter_pow_two_mul_ge (v m : ℕ) {k : ℕ} (hk : v ≤ k) :
    collatzIter k (2 ^ v * m) = collatzIter (k - v) m := by
  have hk_eq : k = (k - v) + v := by omega
  conv_lhs => rw [hk_eq]
  rw [collatzIter_add, collatzIter_pow_two_mul_le v m le_rfl, Nat.sub_self, pow_zero, one_mul]

private theorem compIter_pow_two_mul_le (v m : ℕ) {k : ℕ} (hk : k ≤ v) :
    compIter k (2 ^ v * m) = 2 ^ (v - k) * m := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    cases v with
    | zero => omega
    | succ v =>
      rw [compIter_succ]
      have hev : (2 ^ (v + 1) * m) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      rw [compStep_even hev, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
      simpa only [Nat.succ_sub_succ_eq_sub] using ih v (by omega)

private theorem compIter_pow_two_mul_ge (v m : ℕ) {k : ℕ} (hk : v ≤ k) :
    compIter k (2 ^ v * m) = compIter (k - v) m := by
  have hk_eq : k = (k - v) + v := by omega
  conv_lhs => rw [hk_eq]
  rw [compIter_add, compIter_pow_two_mul_le v m le_rfl, Nat.sub_self, pow_zero, one_mul]

private theorem compIter_syracuseStep {x : ℕ} (hodd : x % 2 = 1) :
    compIter (syracuseVal x) x = syracuseStep x := by
  have hv1 : 1 ≤ syracuseVal x := syracuseVal_pos hodd
  have hfac := syracuseVal_mul_syracuseStep x
  have hdiv : (3 * x + 1) / 2 = 2 ^ (syracuseVal x - 1) * syracuseStep x := by
    have h2 : 2 ^ syracuseVal x = 2 * 2 ^ (syracuseVal x - 1) := by
      conv_lhs => rw [show syracuseVal x = (syracuseVal x - 1) + 1 by omega, pow_succ']
    rw [← hfac, h2, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  have hstep : syracuseVal x = (syracuseVal x - 1) + 1 := by omega
  conv_lhs => rw [hstep, compIter_succ, compStep_odd hodd, hdiv]
  rw [compIter_pow_two_mul_le (syracuseVal x - 1) (syracuseStep x) le_rfl, Nat.sub_self, pow_zero, one_mul]

private theorem compIter_syracuseVals_sum {m : ℕ} (hodd : m % 2 = 1) (j : ℕ) :
    compIter (syracuseVals j m).sum m = syracuseIter j m := by
  induction j generalizing m with
  | zero => simp [syracuseVals]
  | succ j ih =>
    rw [syracuseVals, List.sum_cons, add_comm, compIter_add, compIter_syracuseStep hodd,
        syracuseIter_succ]
    exact ih (syracuseStep_mod_two m)

private theorem syracuseVals_sum_succ_pm (j m : ℕ) :
    (syracuseVals (j + 1) m).sum = (syracuseVals j m).sum + syracuseVal (syracuseIter j m) := by
  rw [syracuseVals_sum_eq_expSum, syracuseVals_sum_eq_expSum, syracuseExpSum]

/-- **Theorem 3.1 (`collatz_peak_of_syracuse_peak`) — Exact Odd-Orbit Peak Correspondence for
Standard Collatz `collatzIter`**:
for every odd `m`, every `syracuseIter j m` appears at step `j + (syracuseVals j m).sum` and is
immediately followed by `3 * syracuseIter j m + 1`, while every `collatzIter k m` for
`1 ≤ k ≤ J + (syracuseVals J m).sum` is bounded above by `3 * syracuseIter j m + 1` for some `j < J`. -/
theorem collatz_peak_of_syracuse_peak {m : ℕ} (hodd : m % 2 = 1) :
    (∀ j : ℕ,
      collatzIter (j + (syracuseVals j m).sum) m = syracuseIter j m ∧
      collatzIter (j + (syracuseVals j m).sum + 1) m = 3 * syracuseIter j m + 1) ∧
    (∀ J k : ℕ, 1 ≤ k → k ≤ J + (syracuseVals J m).sum →
      ∃ j < J, collatzIter k m ≤ 3 * syracuseIter j m + 1) := by
  have h1 : ∀ j : ℕ,
      collatzIter (j + (syracuseVals j m).sum) m = syracuseIter j m ∧
      collatzIter (j + (syracuseVals j m).sum + 1) m = 3 * syracuseIter j m + 1 := by
    intro j
    have heq : collatzIter (j + (syracuseVals j m).sum) m = syracuseIter j m := by
      rw [← syracuseCollatzSteps_eq_add_sum]
      exact collatzIter_syracuseCollatzSteps hodd j
    refine ⟨heq, ?_⟩
    rw [collatzIter_succ', heq, collatzStep_odd (syracuseIter_mod_two hodd j)]
  refine ⟨h1, ?_⟩
  intro J
  induction J with
  | zero => intro k hk1 hk0; simp [syracuseVals] at hk0; omega
  | succ J ih =>
    intro k hk1 hk_le
    rw [syracuseVals_sum_succ_pm] at hk_le
    set tJ := J + (syracuseVals J m).sum
    by_cases hle : k ≤ tJ
    · rcases ih k hk1 hle with ⟨j, hjJ, hkj⟩
      exact ⟨j, by omega, hkj⟩
    · refine ⟨J, by omega, ?_⟩
      set r := k - (tJ + 1)
      have hr_le : r ≤ syracuseVal (syracuseIter J m) := by omega
      have hk_eq : k = r + (tJ + 1) := by omega
      conv_lhs => rw [hk_eq, collatzIter_add, (h1 J).2, ← syracuseVal_mul_syracuseStep (syracuseIter J m),
          collatzIter_pow_two_mul_le _ _ hr_le]
      have hpow : 2 ^ (syracuseVal (syracuseIter J m) - r) ≤ 2 ^ syracuseVal (syracuseIter J m) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      exact le_trans (Nat.mul_le_mul_right _ hpow) (le_of_eq (syracuseVal_mul_syracuseStep _))

/-- **Theorem 3.2 (`comp_peak_of_syracuse_peak`) — Exact Odd-Orbit Peak Correspondence for
Compressed Collatz `compIter`**:
for every odd `m`, every `syracuseIter j m` appears at step `(syracuseVals j m).sum` and is
immediately followed by `(3 * syracuseIter j m + 1) / 2`, while every `compIter k m` for
`1 ≤ k ≤ (syracuseVals J m).sum` is bounded above by `(3 * syracuseIter j m + 1) / 2` for some `j < J`. -/
theorem comp_peak_of_syracuse_peak {m : ℕ} (hodd : m % 2 = 1) :
    (∀ j : ℕ,
      compIter (syracuseVals j m).sum m = syracuseIter j m ∧
      compIter ((syracuseVals j m).sum + 1) m = (3 * syracuseIter j m + 1) / 2) ∧
    (∀ J k : ℕ, 1 ≤ k → k ≤ (syracuseVals J m).sum →
      ∃ j < J, compIter k m ≤ (3 * syracuseIter j m + 1) / 2) := by
  have h1 : ∀ j : ℕ,
      compIter (syracuseVals j m).sum m = syracuseIter j m ∧
      compIter ((syracuseVals j m).sum + 1) m = (3 * syracuseIter j m + 1) / 2 := by
    intro j
    have heq : compIter (syracuseVals j m).sum m = syracuseIter j m := compIter_syracuseVals_sum hodd j
    refine ⟨heq, ?_⟩
    rw [compIter_succ', heq, compStep_odd (syracuseIter_mod_two hodd j)]
  refine ⟨h1, ?_⟩
  intro J
  induction J with
  | zero => intro k hk1 hk0; simp [syracuseVals] at hk0; omega
  | succ J ih =>
    intro k hk1 hk_le
    rw [syracuseVals_sum_succ_pm] at hk_le
    set tJ := (syracuseVals J m).sum
    by_cases hle : k ≤ tJ
    · rcases ih k hk1 hle with ⟨j, hjJ, hkj⟩
      exact ⟨j, by omega, hkj⟩
    · refine ⟨J, by omega, ?_⟩
      set aJ := syracuseVal (syracuseIter J m)
      have haJ1 : 1 ≤ aJ := syracuseVal_pos (syracuseIter_mod_two hodd J)
      set r := k - (tJ + 1)
      have hr_le : r ≤ aJ - 1 := by omega
      have hk_eq : k = r + (tJ + 1) := by omega
      have hdiv : (3 * syracuseIter J m + 1) / 2 = 2 ^ (aJ - 1) * syracuseStep (syracuseIter J m) := by
        have hfac := syracuseVal_mul_syracuseStep (syracuseIter J m)
        have h2 : 2 ^ aJ = 2 * 2 ^ (aJ - 1) := by
          conv_lhs => rw [show aJ = (aJ - 1) + 1 by omega, pow_succ']
        rw [← hfac, h2, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [hk_eq, compIter_add, (h1 J).2, hdiv, compIter_pow_two_mul_le _ _ hr_le]
      have hpow : 2 ^ (aJ - 1 - r) ≤ 2 ^ (aJ - 1) := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      exact Nat.mul_le_mul_right _ hpow

/-- Lower-tail LLN for `syrValSum` at any horizon `0 < c_S < 1 / log(4/3)`:
for every `0 < η ≤ 1`, `probOddIcc X (fun m => ((syracuseVals ⌊c_S log X⌋₊ m).sum : ℝ) < (2 - η) * ⌊c_S log X⌋₊) → 0`. -/
private theorem probOddIcc_syrValSum_below_tendsto_zero {c_S η : ℝ}
    (hc0 : 0 < c_S) (hc_hi : c_S < 1 / Real.log (4 / 3 : ℝ)) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    Filter.Tendsto (fun X : ℕ =>
      probOddIcc X (fun m => ((syracuseVals ⌊c_S * Real.log (X : ℝ)⌋₊ m).sum : ℝ) <
        (2 - η) * (⌊c_S * Real.log (X : ℝ)⌋₊ : ℝ)))
      Filter.atTop (nhds 0) := by
  obtain ⟨K_tv, hK_tv_pos, htv⟩ := tv_fixed_horizon_odd_Icc 1 le_rfl hc0 hc_hi
  have hlogX_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ_top : Filter.Tendsto (fun X : ℕ => ⌊c_S * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro M
    obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (hlogX_top.eventually_ge_atTop (((M : ℝ) + 1) / c_S))
    refine ⟨X₁, fun X hX => ?_⟩
    rw [Nat.le_floor_iff (by positivity)]
    have := (div_le_iff₀ hc0).mp (hX₁ X hX); linarith only [this]
  -- Bound `syrSumLaw J (S < (2 - η) J) ≤ 2 * (exp(-(η^2/12) J) + exp(-(η/6) J))`:
  have hlaw_bd : ∀ {J : ℕ}, 1 ≤ J →
      syrSumLaw J (fun S => (S : ℝ) < (2 - η) * (J : ℝ)) ≤
        2 * (Real.exp (-(η ^ 2 / 12) * (J : ℝ)) + Real.exp (-(η / 6) * (J : ℝ))) := by
    intro J hJ1
    have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ1
    have hbdd : ∀ S : ℕ, (S : ℝ) < (2 - η) * (J : ℝ) → S < 3 * J + 1 := by
      intro S hS
      have h1 : (S : ℝ) < ((3 * J + 1 : ℕ) : ℝ) := by push_cast; nlinarith only [hS, hη0, hJ_pos]
      exact_mod_cast h1
    rw [syrSumLaw_eq_trunc_of_bdd hbdd]
    unfold syrSumLawTrunc
    have hdisj : Disjoint ((Finset.range (3 * J + 1)).filter (fun S : ℕ => (S : ℝ) < (2 - η) * (J : ℝ)))
        ((Finset.range (3 * J + 1)).filter (fun S : ℕ => |(S : ℝ) - 2 * (J : ℝ)| ≤ η * (J : ℝ))) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      have ha := (Finset.mem_filter.mp h1).2
      have hb := (abs_le.mp (Finset.mem_filter.mp h2).2).1
      linarith only [ha, hb, show (2 - η) * (J : ℝ) = 2 * (J : ℝ) - η * (J : ℝ) by ring]
    have hsub : ((Finset.range (3 * J + 1)).filter (fun S : ℕ => (S : ℝ) < (2 - η) * (J : ℝ))) ∪
        ((Finset.range (3 * J + 1)).filter (fun S : ℕ => |(S : ℝ) - 2 * (J : ℝ)| ≤ η * (J : ℝ))) ⊆
        Finset.range (3 * J + 1) :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_le1 : ∑ S ∈ (Finset.range (3 * J + 1)).filter (fun S : ℕ => (S : ℝ) < (2 - η) * (J : ℝ)), syrSumProb J S +
        ∑ S ∈ (Finset.range (3 * J + 1)).filter (fun S : ℕ => |(S : ℝ) - 2 * (J : ℝ)| ≤ η * (J : ℝ)), syrSumProb J S ≤ 1 := by
      rw [← Finset.sum_union hdisj]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => syrSumProb_nonneg J _)
        (sum_syrSumProb_le_one J (3 * J + 1))
    have hM_gt : 2 * (J : ℝ) + η * (J : ℝ) < ((3 * J + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith only [hη1, hJ_pos]
    have hch := syrSumProb_two_sided_chernoff hJ1 (by positivity : 0 ≤ η * (J : ℝ)) hM_gt
    have hrew1 : -((η * (J : ℝ)) ^ 2 / (12 * (J : ℝ))) = -(η ^ 2 / 12) * (J : ℝ) := by
      field_simp [hJ_pos.ne']
    have hrew2 : -(η * (J : ℝ) / 6) = -(η / 6) * (J : ℝ) := by ring
    rw [hrew1, hrew2] at hch
    linarith only [hsum_le1, hch]
  -- Squeeze `0 ≤ probOddIcc ≤ K_tv / log X + 2 * (exp(-...) + exp(-...)) → 0`:
  have hlim_rhs : Filter.Tendsto (fun X : ℕ =>
      K_tv * (Real.log (X : ℝ))⁻¹ +
        2 * (Real.exp (-(η ^ 2 / 12) * (⌊c_S * Real.log (X : ℝ)⌋₊ : ℝ)) +
             Real.exp (-(η / 6) * (⌊c_S * Real.log (X : ℝ)⌋₊ : ℝ))))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun X : ℕ => K_tv * (Real.log (X : ℝ))⁻¹) Filter.atTop (nhds 0) := by
      simpa only [mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp hlogX_top).const_mul K_tv
    have h2 : Filter.Tendsto (fun X : ℕ => Real.exp (-(η ^ 2 / 12) * (⌊c_S * Real.log (X : ℝ)⌋₊ : ℝ)))
        Filter.atTop (nhds 0) := by
      have ha : Filter.Tendsto (fun J : ℕ => Real.exp (-(η ^ 2 / 12)) ^ J) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by have := sq_pos_of_pos hη0; linarith only [this]))
      refine (ha.comp hJ_top).congr fun X => ?_
      dsimp only [Function.comp_apply]; rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Filter.Tendsto (fun X : ℕ => Real.exp (-(η / 6) * (⌊c_S * Real.log (X : ℝ)⌋₊ : ℝ)))
        Filter.atTop (nhds 0) := by
      have ha : Filter.Tendsto (fun J : ℕ => Real.exp (-(η / 6)) ^ J) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith only [hη0]))
      refine (ha.comp hJ_top).congr fun X => ?_
      dsimp only [Function.comp_apply]; rw [← Real.exp_nat_mul]; congr 1; ring
    have h23 : Filter.Tendsto (fun X : ℕ => 2 * (Real.exp (-(η ^ 2 / 12) * (⌊c_S * Real.log (X : ℝ)⌋₊ : ℝ)) +
        Real.exp (-(η / 6) * (⌊c_S * Real.log (X : ℝ)⌋₊ : ℝ)))) Filter.atTop (nhds 0) := by
      simpa only [add_zero, mul_zero] using (h2.add h3).const_mul 2
    simpa only [add_zero] using h1.add h23
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Filter.Eventually.of_forall fun X => probOddIcc_nonneg X _) ?_
  filter_upwards [Filter.eventually_ge_atTop 2, hJ_top.eventually_ge_atTop 1] with X hX2 hJ1
  set J := ⌊c_S * Real.log (X : ℝ)⌋₊
  have ht := (abs_le.mp (htv hX2 (m := J) le_rfl (fun S => (S : ℝ) < (2 - η) * (J : ℝ)))).2
  rw [Nat.cast_one, Real.rpow_neg_one] at ht
  linarith only [ht, hlaw_bd hJ1]

/-- **Odd-Integer Pareto-`1` Peak-Ratio Law for Standard Collatz `collatzIter`**:
for EVERY `0 < c_C < 3 / log(4/3)`, EVERY `R > 3`, and EVERY `ε > 0`, eventually in `X`:
`2 / R - ε ≤ probOddIcc X (∃ k ≤ ⌊c_C log X⌋₊, R * m ≤ collatzIter k m) ≤ 3 / R + ε`! -/
theorem standard_collatz_peak_pareto_odd_Icc {c_C : ℝ} (hc0 : 0 < c_C) (hc_hi : c_C < 3 / Real.log (4 / 3 : ℝ))
    {R ε : ℝ} (hR : 3 < R) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      2 / R - ε ≤
        probOddIcc X (fun m => ∃ k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, R * (m : ℝ) ≤ (collatzIter k m : ℝ)) ∧
      probOddIcc X (fun m => ∃ k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, R * (m : ℝ) ≤ (collatzIter k m : ℝ)) ≤
        3 / R + ε := by
  have hlogX_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hR_pos : 0 < R := by linarith only [hR]
  -- PART A: Lower bound `2 / R - ε` via fixed `m₀, S₀` and `collatz_peak_of_syracuse_peak`:
  have hlower : ∀ᶠ X : ℕ in Filter.atTop,
      2 / R - ε ≤
        probOddIcc X (fun m => ∃ k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, R * (m : ℝ) ≤ (collatzIter k m : ℝ)) := by
    have hR3 : 1 < R / 3 := by linarith only [hR]
    obtain ⟨m₀_raw, hm₀_spec⟩ := Metric.tendsto_atTop.mp (tendsto_syrPeakProb (R / 3)) (ε / 3) (by positivity)
    set m₀ : ℕ := max m₀_raw 1
    have hm₀1 : 1 ≤ m₀ := le_max_right _ _
    have hm₀_close : 2 / R - ε / 3 ≤ syrPeakProb m₀ (R / 3) := by
      have hd := hm₀_spec m₀ (le_max_left _ _)
      rw [Real.dist_eq, abs_lt] at hd
      have hs := (syrPeakLimit_pareto_sandwich hR3.le).1
      have hrew : 2 / (3 * (R / 3)) = 2 / R := by field_simp [hR_pos.ne']
      rw [hrew] at hs
      linarith only [hd.1, hs]
    have hpow_zero : Filter.Tendsto (fun S : ℕ => (2 : ℝ) ^ m₀ * (3 / 4 : ℝ) ^ (S + 1)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun S : ℕ => (3 / 4 : ℝ) ^ (S + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num)).comp
          (Filter.tendsto_add_atTop_nat 1)
      simpa only [mul_zero] using h1.const_mul ((2 : ℝ) ^ m₀)
    obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp hpow_zero (ε / 3) (by positivity)
    have htail_S₀ : 1 - ∑ S ∈ Finset.range (S₀ + 1), syrSumProb m₀ S ≤ ε / 3 := by
      have h1 := one_sub_sum_syrSumProb_le_four_thirds hm₀1 S₀
      have h2 := hS₀ S₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      linarith only [h1, h2]
    filter_upwards [Filter.eventually_ge_atTop (max 2 (⌈12 * (2 : ℝ) ^ (S₀ + 1) / ε⌉₊ + 1)),
      hlogX_top.eventually_ge_atTop ((((m₀ + S₀ + 2 : ℕ) : ℝ)) / c_C)] with X hX hL
    have hX1 : 1 ≤ X := by omega
    have hK_ge : m₀ + S₀ + 2 ≤ ⌊c_C * Real.log (X : ℝ)⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]
      have := (div_le_iff₀ hc0).mp hL; linarith only [this]
    have hinc : probOddIcc X (fun m => (syracuseVals m₀ m).sum < S₀ + 1 ∧
          ∃ j ≤ m₀, R / 3 ≤ syrMart j (syracuseVals m₀ m)) ≤
        probOddIcc X (fun m => ∃ k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, R * (m : ℝ) ≤ (collatzIter k m : ℝ)) := by
      refine probOddIcc_mono X fun m hm ⟨hS_lt, j, hj, hRj⟩ => ?_
      have hodd : m % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hm).2
      have hsum_le : (syracuseVals j m).sum ≤ (syracuseVals m₀ m).sum := by
        rw [syracuseVals_sum_eq_expSum, syracuseVals_sum_eq_expSum]
        exact (syracuseExpSum_strictMono_of_odd (Finset.mem_filter.mp hm).2).monotone hj
      refine ⟨j + (syracuseVals j m).sum + 1, by omega, ?_⟩
      rw [((collatz_peak_of_syracuse_peak hodd).1 j).2]
      have hmart := syrMart_mul_le_syracuseIter hj m
      have h1 : (R / 3) * (m : ℝ) ≤ (syracuseIter j m : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hRj (Nat.cast_nonneg m)) hmart
      push_cast; linarith only [h1]
    have htr := (abs_le.mp (probOddIcc_trunc_tuple_abs_sub_le hm₀1 (S₀ + 1) hX1
      (fun u => ∃ j ≤ m₀, R / 3 ≤ syrMart j u))).1
    have hdiff := syrTupleLaw_sub_trunc_le_pm hm₀1 (fun u => ∃ j ≤ m₀, R / 3 ≤ syrMart j u) (S₀ + 1)
    have hcrt_le : 4 * (2 : ℝ) ^ (S₀ + 1) / (X : ℝ) ≤ ε / 3 := by
      have hX_ge : 12 * (2 : ℝ) ^ (S₀ + 1) / ε ≤ (X : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈12 * (2 : ℝ) ^ (S₀ + 1) / ε⌉₊ ≤ X by omega))
      rw [div_le_iff₀ (Nat.cast_pos.mpr hX1)]
      have := (div_le_iff₀ hε).mp hX_ge; linarith only [this]
    change syrPeakProb m₀ (R / 3) - syrTupleLawTrunc m₀ (fun u => ∃ j ≤ m₀, R / 3 ≤ syrMart j u) (S₀ + 1) ≤ _ at hdiff
    linarith only [hm₀_close, hinc, htr, hdiff, htail_S₀, hcrt_le]
  -- PART B: Upper bound `3 / R + ε` via `c_S ∈ (c_C / 3, 1 / log(4/3))`:
  have hupper : ∀ᶠ X : ℕ in Filter.atTop,
      probOddIcc X (fun m => ∃ k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, R * (m : ℝ) ≤ (collatzIter k m : ℝ)) ≤
        3 / R + ε := by
    have hcC3 : c_C / 3 < 1 / Real.log (4 / 3 : ℝ) := by
      have hrew : 3 / Real.log (4 / 3 : ℝ) = 3 * (1 / Real.log (4 / 3 : ℝ)) := by ring
      linarith only [hc_hi, hrew]
    set c_S : ℝ := (c_C / 3 + 1 / Real.log (4 / 3 : ℝ)) / 2
    have hcS_gt : c_C / 3 < c_S := by dsimp only [c_S]; linarith only [hcC3]
    have hcS0 : 0 < c_S := lt_trans (by positivity) hcS_gt
    have hcS_hi : c_S < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_S]; linarith only [hcC3]
    set η : ℝ := min (1 / 2) ((3 * c_S - c_C) / (2 * c_S))
    have hη0 : 0 < η := lt_min (by norm_num) (div_pos (by linarith only [hcS_gt]) (by positivity))
    have hη1 : η ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    set δ : ℝ := min ((R - 3) / 2) (ε * R ^ 2 / (12 * (6 + ε * R)))
    have hδ0 : 0 < δ := lt_min (by linarith only [hR]) (by positivity)
    have hRδ_gt3 : 3 < R - δ := by have := min_le_left ((R - 3) / 2) (ε * R ^ 2 / (12 * (6 + ε * R))); linarith only [this, hR]
    have h3Rδ : 3 / (R - δ) ≤ 3 / R + ε / 3 := by
      have hδ_le : δ ≤ ε * R ^ 2 / (12 * (6 + ε * R)) := min_le_right _ _
      have hmul : δ * (12 * (6 + ε * R)) ≤ ε * R ^ 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 12 * (6 + ε * R))).mp hδ_le; linarith only [this]
      have hdiff : 3 / (R - δ) - 3 / R = 3 * δ / ((R - δ) * R) := by
        field_simp [(by linarith only [hRδ_gt3] : R - δ ≠ 0), hR_pos.ne']; ring
      rw [show 3 / (R - δ) ≤ 3 / R + ε / 3 ↔ 3 / (R - δ) - 3 / R ≤ ε / 3 by constructor <;> intro h <;> linarith only [h],
          hdiff, div_le_iff₀ (by positivity : 0 < (R - δ) * R)]
      have hhalf : R / 2 ≤ R - δ := by have := min_le_left ((R - 3) / 2) (ε * R ^ 2 / (12 * (6 + ε * R))); linarith only [this, hR]
      have h1 : (R / 2) * R ≤ (R - δ) * R := mul_le_mul_of_nonneg_right hhalf hR_pos.le
      have h2 : (ε / 3) * ((R / 2) * R) ≤ (ε / 3) * ((R - δ) * R) := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : 0 ≤ δ * (ε * R) := by positivity
      have h4 : (ε / 3) * ((R / 2) * R) = ε * R ^ 2 / 6 := by ring
      linarith only [hmul, h2, h3, h4, show δ * (12 * (6 + ε * R)) = 72 * δ + 12 * (δ * (ε * R)) by ring]
    have hsyr_up := syracuse_peak_pareto_sandwich_odd_Icc hcS0 hcS_hi (show 1 < (R - δ) / 3 by linarith only [hRδ_gt3])
      (show 0 < ε / 3 by positivity)
    have hlln := Metric.tendsto_atTop.mp (probOddIcc_syrValSum_below_tendsto_zero hcS0 hcS_hi hη0 hη1)
      (ε / 6) (by positivity)
    rcases hlln with ⟨X_lln, hXlln⟩
    set m_cut : ℕ := ⌈1 / δ⌉₊ + 1
    have hm_cut_gt : 1 / δ < (m_cut : ℝ) := by dsimp only [m_cut]; push_cast; linarith only [Nat.le_ceil (1 / δ)]
    have hgap_pos : 0 < (3 - η) * c_S - c_C := by
      have hη_le : η ≤ (3 * c_S - c_C) / (2 * c_S) := min_le_right _ _
      have hmul := (le_div_iff₀ (by positivity : 0 < 2 * c_S)).mp hη_le
      nlinarith only [hmul, hcS_gt]
    filter_upwards [Filter.eventually_ge_atTop (max (max X_lln (⌈24 * (m_cut : ℝ) / ε⌉₊ + 2)) 2),
      hlogX_top.eventually_ge_atTop (6 / ((3 - η) * c_S - c_C)), hsyr_up] with X hX hL hsyr
    set J := ⌊c_S * Real.log (X : ℝ)⌋₊
    set K := ⌊c_C * Real.log (X : ℝ)⌋₊
    have hK_le_time : (K : ℝ) ≤ (3 - η) * (J : ℝ) := by
      have hJ_gt : c_S * Real.log (X : ℝ) - 1 < (J : ℝ) := by linarith only [Nat.lt_floor_add_one (c_S * Real.log (X : ℝ))]
      have hK_le : (K : ℝ) ≤ c_C * Real.log (X : ℝ) := Nat.floor_le (by positivity)
      have hL_ge : 6 ≤ ((3 - η) * c_S - c_C) * Real.log (X : ℝ) := by
        have := (div_le_iff₀ hgap_pos).mp hL; linarith only [this]
      nlinarith only [hJ_gt, hK_le, hL_ge, hη0, hη1]
    have h_imp : ∀ m ∈ oddIcc X, (∃ k ≤ K, R * (m : ℝ) ≤ (collatzIter k m : ℝ)) →
        (∃ j ≤ J, ((R - δ) / 3) * (m : ℝ) ≤ (syracuseIter j m : ℝ)) ∨
        (((syracuseVals J m).sum : ℝ) < (2 - η) * (J : ℝ) ∨ m ≤ m_cut) := by
      intro m hm ⟨k, hkK, hRm⟩
      by_cases hll : ((syracuseVals J m).sum : ℝ) < (2 - η) * (J : ℝ)
      · exact Or.inr (Or.inl hll)
      · by_cases hsm : m ≤ m_cut
        · exact Or.inr (Or.inr hsm)
        · left; push Not at hll hsm
          have hodd : m % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hm).2
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
          have hk1 : 1 ≤ k := by
            by_contra hk0; push Not at hk0
            have h0 : k = 0 := by omega
            subst h0; rw [collatzIter_zero] at hRm; nlinarith only [hRm, hR, hm_pos]
          have hk_le_tJ : k ≤ J + (syracuseVals J m).sum := by
            have hKR : (k : ℝ) ≤ ((J + (syracuseVals J m).sum : ℕ) : ℝ) := by
              rw [Nat.cast_add]
              have hkKR : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hkK
              linarith only [hkKR, hK_le_time, hll]
            exact_mod_cast hKR
          rcases (collatz_peak_of_syracuse_peak hodd).2 J k hk1 hk_le_tJ with ⟨j, hjJ, hkj⟩
          refine ⟨j, hjJ.le, ?_⟩
          have h1_lt : 1 < δ * (m : ℝ) := by
            have hm_gt : 1 / δ < (m : ℝ) := lt_of_lt_of_le hm_cut_gt (Nat.cast_le.mpr hsm.le)
            have := (div_lt_iff₀ hδ0).mp hm_gt; linarith only [this]
          have hkjR : (collatzIter k m : ℝ) ≤ 3 * (syracuseIter j m : ℝ) + 1 := by exact_mod_cast hkj
          linarith only [hRm, hkjR, h1_lt]
    have hu1 := probOddIcc_union_pm h_imp
    have hu2 := probOddIcc_union_pm (X := X) (P := fun m => ((syracuseVals J m).sum : ℝ) < (2 - η) * (J : ℝ) ∨ m ≤ m_cut)
      (Q := fun m => ((syracuseVals J m).sum : ℝ) < (2 - η) * (J : ℝ)) (R := fun m => m ≤ m_cut) (fun _ _ h => h)
    have hll_bd : probOddIcc X (fun m => ((syracuseVals J m).sum : ℝ) < (2 - η) * (J : ℝ)) ≤ ε / 6 := by
      have hd := hXlln X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (probOddIcc_nonneg _ _)] at hd
      exact hd.le
    have hsm_bd : probOddIcc X (fun m => m ≤ m_cut) ≤ ε / 6 := by
      unfold probOddIcc
      have hcard : (((@Finset.filter ℕ (fun m => m ≤ m_cut) (fun _ => Classical.propDecidable _) (oddIcc X)).card) : ℝ) ≤
          (m_cut : ℝ) := by
        have hsub : (@Finset.filter ℕ (fun m => m ≤ m_cut) (fun _ => Classical.propDecidable _) (oddIcc X)) ⊆
            Finset.Icc 1 m_cut := by
          intro m hm; simp only [oddIcc, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
          exact ⟨hm.1.1.1, hm.2⟩
        have hnat : ((@Finset.filter ℕ (fun m => m ≤ m_cut) (fun _ => Classical.propDecidable _) (oddIcc X)).card) ≤ m_cut := by
          calc _ ≤ (Finset.Icc 1 m_cut).card := Finset.card_le_card hsub
            _ = m_cut := by simp
        exact_mod_cast hnat
      have hden : (X : ℝ) / 4 ≤ ((oddIcc X).card : ℝ) := by
        rw [oddIcc_card_eq]
        have h1 : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show X ≤ 2 * ((X + 1) / 2) by omega)
        linarith only [h1]
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hX_ge : 24 * (m_cut : ℝ) / ε ≤ (X : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈24 * (m_cut : ℝ) / ε⌉₊ ≤ X by omega))
      calc (((@Finset.filter ℕ (fun m => m ≤ m_cut) (fun _ => Classical.propDecidable _) (oddIcc X)).card) : ℝ) /
            ((oddIcc X).card : ℝ)
          ≤ (m_cut : ℝ) / ((X : ℝ) / 4) :=
            div_le_div₀ (Nat.cast_nonneg _) hcard (by positivity) hden
        _ ≤ ε / 6 := by
            rw [div_le_iff₀ (by positivity)]
            have := (div_le_iff₀ hε).mp hX_ge; linarith only [this]
    have hrew : 1 / ((R - δ) / 3) = 3 / (R - δ) := by field_simp [(by linarith only [hRδ_gt3] : R - δ ≠ 0)]
    have hsyr2 := hsyr.2; rw [hrew] at hsyr2
    linarith only [hu1, hu2, hsyr2, h3Rδ, hll_bd, hsm_bd]
  exact hlower.and hupper

/-- **Odd-Integer Pareto-`1` Peak-Ratio Law for Compressed Collatz `compIter`**:
for EVERY `0 < c_T < 2 / log(4/3)`, EVERY `R > 3 / 2`, and EVERY `ε > 0`, eventually in `X`:
`1 / R - ε ≤ probOddIcc X (∃ k ≤ ⌊c_T log X⌋₊, R * m ≤ compIter k m) ≤ 3 / (2 * R) + ε`! -/
theorem compressed_collatz_peak_pareto_odd_Icc {c_T : ℝ} (hc0 : 0 < c_T) (hc_hi : c_T < 2 / Real.log (4 / 3 : ℝ))
    {R ε : ℝ} (hR : 3 / 2 < R) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      1 / R - ε ≤
        probOddIcc X (fun m => ∃ k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, R * (m : ℝ) ≤ (compIter k m : ℝ)) ∧
      probOddIcc X (fun m => ∃ k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, R * (m : ℝ) ≤ (compIter k m : ℝ)) ≤
        3 / (2 * R) + ε := by
  have hlogX_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hR_pos : 0 < R := by linarith only [hR]
  -- PART A: Lower bound `1 / R - ε` via fixed `m₀, S₀` and `comp_peak_of_syracuse_peak`:
  have hlower : ∀ᶠ X : ℕ in Filter.atTop,
      1 / R - ε ≤
        probOddIcc X (fun m => ∃ k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, R * (m : ℝ) ≤ (compIter k m : ℝ)) := by
    have hR23 : 1 < 2 * R / 3 := by linarith only [hR]
    obtain ⟨m₀_raw, hm₀_spec⟩ := Metric.tendsto_atTop.mp (tendsto_syrPeakProb (2 * R / 3)) (ε / 3) (by positivity)
    set m₀ : ℕ := max m₀_raw 1
    have hm₀1 : 1 ≤ m₀ := le_max_right _ _
    have hm₀_close : 1 / R - ε / 3 ≤ syrPeakProb m₀ (2 * R / 3) := by
      have hd := hm₀_spec m₀ (le_max_left _ _)
      rw [Real.dist_eq, abs_lt] at hd
      have hs := (syrPeakLimit_pareto_sandwich hR23.le).1
      have hrew : 2 / (3 * (2 * R / 3)) = 1 / R := by field_simp [hR_pos.ne']
      rw [hrew] at hs
      linarith only [hd.1, hs]
    have hpow_zero : Filter.Tendsto (fun S : ℕ => (2 : ℝ) ^ m₀ * (3 / 4 : ℝ) ^ (S + 1)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun S : ℕ => (3 / 4 : ℝ) ^ (S + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num)).comp
          (Filter.tendsto_add_atTop_nat 1)
      simpa only [mul_zero] using h1.const_mul ((2 : ℝ) ^ m₀)
    obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp hpow_zero (ε / 3) (by positivity)
    have htail_S₀ : 1 - ∑ S ∈ Finset.range (S₀ + 1), syrSumProb m₀ S ≤ ε / 3 := by
      have h1 := one_sub_sum_syrSumProb_le_four_thirds hm₀1 S₀
      have h2 := hS₀ S₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      linarith only [h1, h2]
    filter_upwards [Filter.eventually_ge_atTop (max 2 (⌈12 * (2 : ℝ) ^ (S₀ + 1) / ε⌉₊ + 1)),
      hlogX_top.eventually_ge_atTop ((((S₀ + 2 : ℕ) : ℝ)) / c_T)] with X hX hL
    have hX1 : 1 ≤ X := by omega
    have hK_ge : S₀ + 2 ≤ ⌊c_T * Real.log (X : ℝ)⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]
      have := (div_le_iff₀ hc0).mp hL; linarith only [this]
    have hinc : probOddIcc X (fun m => (syracuseVals m₀ m).sum < S₀ + 1 ∧
          ∃ j ≤ m₀, 2 * R / 3 ≤ syrMart j (syracuseVals m₀ m)) ≤
        probOddIcc X (fun m => ∃ k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, R * (m : ℝ) ≤ (compIter k m : ℝ)) := by
      refine probOddIcc_mono X fun m hm ⟨hS_lt, j, hj, hRj⟩ => ?_
      have hodd : m % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hm).2
      have hsum_le : (syracuseVals j m).sum ≤ (syracuseVals m₀ m).sum := by
        rw [syracuseVals_sum_eq_expSum, syracuseVals_sum_eq_expSum]
        exact (syracuseExpSum_strictMono_of_odd (Finset.mem_filter.mp hm).2).monotone hj
      refine ⟨(syracuseVals j m).sum + 1, by omega, ?_⟩
      rw [((comp_peak_of_syracuse_peak hodd).1 j).2]
      have hmart := syrMart_mul_le_syracuseIter hj m
      have h1 : (2 * R / 3) * (m : ℝ) ≤ (syracuseIter j m : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hRj (Nat.cast_nonneg m)) hmart
      have hev : 2 ∣ (3 * syracuseIter j m + 1) := by
        have ho := syracuseIter_mod_two hodd j; omega
      have hdiv_cast : (((3 * syracuseIter j m + 1) / 2 : ℕ) : ℝ) = (3 * (syracuseIter j m : ℝ) + 1) / 2 := by
        have h2 : 2 * ((3 * syracuseIter j m + 1) / 2) = 3 * syracuseIter j m + 1 := Nat.mul_div_cancel' hev
        have h2R : 2 * (((3 * syracuseIter j m + 1) / 2 : ℕ) : ℝ) = 3 * (syracuseIter j m : ℝ) + 1 := by
          exact_mod_cast h2
        linarith only [h2R]
      rw [hdiv_cast]; linarith only [h1]
    have htr := (abs_le.mp (probOddIcc_trunc_tuple_abs_sub_le hm₀1 (S₀ + 1) hX1
      (fun u => ∃ j ≤ m₀, 2 * R / 3 ≤ syrMart j u))).1
    have hdiff := syrTupleLaw_sub_trunc_le_pm hm₀1 (fun u => ∃ j ≤ m₀, 2 * R / 3 ≤ syrMart j u) (S₀ + 1)
    have hcrt_le : 4 * (2 : ℝ) ^ (S₀ + 1) / (X : ℝ) ≤ ε / 3 := by
      have hX_ge : 12 * (2 : ℝ) ^ (S₀ + 1) / ε ≤ (X : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈12 * (2 : ℝ) ^ (S₀ + 1) / ε⌉₊ ≤ X by omega))
      rw [div_le_iff₀ (Nat.cast_pos.mpr hX1)]
      have := (div_le_iff₀ hε).mp hX_ge; linarith only [this]
    change syrPeakProb m₀ (2 * R / 3) - syrTupleLawTrunc m₀ (fun u => ∃ j ≤ m₀, 2 * R / 3 ≤ syrMart j u) (S₀ + 1) ≤ _ at hdiff
    linarith only [hm₀_close, hinc, htr, hdiff, htail_S₀, hcrt_le]
  -- PART B: Upper bound `3 / (2 * R) + ε` via `c_S ∈ (c_T / 2, 1 / log(4/3))`:
  have hupper : ∀ᶠ X : ℕ in Filter.atTop,
      probOddIcc X (fun m => ∃ k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, R * (m : ℝ) ≤ (compIter k m : ℝ)) ≤
        3 / (2 * R) + ε := by
    have hcT2 : c_T / 2 < 1 / Real.log (4 / 3 : ℝ) := by
      have hrew : 2 / Real.log (4 / 3 : ℝ) = 2 * (1 / Real.log (4 / 3 : ℝ)) := by ring
      linarith only [hc_hi, hrew]
    set c_S : ℝ := (c_T / 2 + 1 / Real.log (4 / 3 : ℝ)) / 2
    have hcS_gt : c_T / 2 < c_S := by dsimp only [c_S]; linarith only [hcT2]
    have hcS0 : 0 < c_S := lt_trans (by positivity) hcS_gt
    have hcS_hi : c_S < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_S]; linarith only [hcT2]
    set η : ℝ := min (1 / 2) ((2 * c_S - c_T) / (2 * c_S))
    have hη0 : 0 < η := lt_min (by norm_num) (div_pos (by linarith only [hcS_gt]) (by positivity))
    have hη1 : η ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    set δ : ℝ := min ((R - 3 / 2) / 2) (ε * R ^ 2 / (12 * (6 + ε * R)))
    have hδ0 : 0 < δ := lt_min (by linarith only [hR]) (by positivity)
    have hRδ_gt : 3 / 2 < R - δ := by have := min_le_left ((R - 3 / 2) / 2) (ε * R ^ 2 / (12 * (6 + ε * R))); linarith only [this, hR]
    have h32Rδ : 3 / (2 * (R - δ)) ≤ 3 / (2 * R) + ε / 3 := by
      have hδ_le : δ ≤ ε * R ^ 2 / (12 * (6 + ε * R)) := min_le_right _ _
      have hmul : δ * (12 * (6 + ε * R)) ≤ ε * R ^ 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 12 * (6 + ε * R))).mp hδ_le; linarith only [this]
      have hdiff : 3 / (2 * (R - δ)) - 3 / (2 * R) = 3 * δ / (2 * (R - δ) * R) := by
        field_simp [(by linarith only [hRδ_gt] : R - δ ≠ 0), hR_pos.ne']; ring
      rw [show 3 / (2 * (R - δ)) ≤ 3 / (2 * R) + ε / 3 ↔ 3 / (2 * (R - δ)) - 3 / (2 * R) ≤ ε / 3 by
          constructor <;> intro h <;> linarith only [h],
          hdiff, div_le_iff₀ (by positivity : 0 < 2 * (R - δ) * R)]
      have hhalf : R / 2 ≤ R - δ := by have := min_le_left ((R - 3 / 2) / 2) (ε * R ^ 2 / (12 * (6 + ε * R))); linarith only [this, hR]
      have h1 : (R / 2) * R ≤ (R - δ) * R := mul_le_mul_of_nonneg_right hhalf hR_pos.le
      have h2 : (ε / 3) * (2 * ((R / 2) * R)) ≤ (ε / 3) * (2 * ((R - δ) * R)) :=
        mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity)
      nlinarith only [hmul, h2, hδ0, hε, hR_pos]
    have hsyr_up := syracuse_peak_pareto_sandwich_odd_Icc hcS0 hcS_hi (show 1 < 2 * (R - δ) / 3 by linarith only [hRδ_gt])
      (show 0 < ε / 3 by positivity)
    have hlln := Metric.tendsto_atTop.mp (probOddIcc_syrValSum_below_tendsto_zero hcS0 hcS_hi hη0 hη1)
      (ε / 6) (by positivity)
    rcases hlln with ⟨X_lln, hXlln⟩
    set m_cut : ℕ := ⌈1 / δ⌉₊ + 1
    have hm_cut_gt : 1 / δ < (m_cut : ℝ) := by dsimp only [m_cut]; push_cast; linarith only [Nat.le_ceil (1 / δ)]
    have hgap_pos : 0 < (2 - η) * c_S - c_T := by
      have hη_le : η ≤ (2 * c_S - c_T) / (2 * c_S) := min_le_right _ _
      have hmul := (le_div_iff₀ (by positivity : 0 < 2 * c_S)).mp hη_le
      nlinarith only [hmul, hcS_gt]
    filter_upwards [Filter.eventually_ge_atTop (max (max X_lln (⌈24 * (m_cut : ℝ) / ε⌉₊ + 2)) 2),
      hlogX_top.eventually_ge_atTop (6 / ((2 - η) * c_S - c_T)), hsyr_up] with X hX hL hsyr
    set J := ⌊c_S * Real.log (X : ℝ)⌋₊
    set K := ⌊c_T * Real.log (X : ℝ)⌋₊
    have hK_le_time : (K : ℝ) ≤ (2 - η) * (J : ℝ) := by
      have hJ_gt : c_S * Real.log (X : ℝ) - 1 < (J : ℝ) := by linarith only [Nat.lt_floor_add_one (c_S * Real.log (X : ℝ))]
      have hK_le : (K : ℝ) ≤ c_T * Real.log (X : ℝ) := Nat.floor_le (by positivity)
      have hL_ge : 6 ≤ ((2 - η) * c_S - c_T) * Real.log (X : ℝ) := by
        have := (div_le_iff₀ hgap_pos).mp hL; linarith only [this]
      nlinarith only [hJ_gt, hK_le, hL_ge, hη0, hη1]
    have h_imp : ∀ m ∈ oddIcc X, (∃ k ≤ K, R * (m : ℝ) ≤ (compIter k m : ℝ)) →
        (∃ j ≤ J, (2 * (R - δ) / 3) * (m : ℝ) ≤ (syracuseIter j m : ℝ)) ∨
        (((syracuseVals J m).sum : ℝ) < (2 - η) * (J : ℝ) ∨ m ≤ m_cut) := by
      intro m hm ⟨k, hkK, hRm⟩
      by_cases hll : ((syracuseVals J m).sum : ℝ) < (2 - η) * (J : ℝ)
      · exact Or.inr (Or.inl hll)
      · by_cases hsm : m ≤ m_cut
        · exact Or.inr (Or.inr hsm)
        · left; push Not at hll hsm
          have hodd : m % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hm).2
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
          have hk1 : 1 ≤ k := by
            by_contra hk0; push Not at hk0
            have h0 : k = 0 := by omega
            subst h0; rw [compIter_zero] at hRm; nlinarith only [hRm, hR, hm_pos]
          have hk_le_tJ : k ≤ (syracuseVals J m).sum := by
            have hKR : (k : ℝ) ≤ ((syracuseVals J m).sum : ℝ) := by
              have hkKR : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hkK
              linarith only [hkKR, hK_le_time, hll]
            exact_mod_cast hKR
          rcases (comp_peak_of_syracuse_peak hodd).2 J k hk1 hk_le_tJ with ⟨j, hjJ, hkj⟩
          refine ⟨j, hjJ.le, ?_⟩
          have h1_lt : 1 < δ * (m : ℝ) := by
            have hm_gt : 1 / δ < (m : ℝ) := lt_of_lt_of_le hm_cut_gt (Nat.cast_le.mpr hsm.le)
            have := (div_lt_iff₀ hδ0).mp hm_gt; linarith only [this]
          have hkjR : (compIter k m : ℝ) ≤ (3 * (syracuseIter j m : ℝ) + 1) / 2 := by
            have hnat : 2 * compIter k m ≤ 3 * syracuseIter j m + 1 := by omega
            have hR' : 2 * (compIter k m : ℝ) ≤ 3 * (syracuseIter j m : ℝ) + 1 := by exact_mod_cast hnat
            linarith only [hR']
          linarith only [hRm, hkjR, h1_lt]
    have hu1 := probOddIcc_union_pm h_imp
    have hu2 := probOddIcc_union_pm (X := X) (P := fun m => ((syracuseVals J m).sum : ℝ) < (2 - η) * (J : ℝ) ∨ m ≤ m_cut)
      (Q := fun m => ((syracuseVals J m).sum : ℝ) < (2 - η) * (J : ℝ)) (R := fun m => m ≤ m_cut) (fun _ _ h => h)
    have hll_bd : probOddIcc X (fun m => ((syracuseVals J m).sum : ℝ) < (2 - η) * (J : ℝ)) ≤ ε / 6 := by
      have hd := hXlln X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (probOddIcc_nonneg _ _)] at hd
      exact hd.le
    have hsm_bd : probOddIcc X (fun m => m ≤ m_cut) ≤ ε / 6 := by
      unfold probOddIcc
      have hcard : (((@Finset.filter ℕ (fun m => m ≤ m_cut) (fun _ => Classical.propDecidable _) (oddIcc X)).card) : ℝ) ≤
          (m_cut : ℝ) := by
        have hsub : (@Finset.filter ℕ (fun m => m ≤ m_cut) (fun _ => Classical.propDecidable _) (oddIcc X)) ⊆
            Finset.Icc 1 m_cut := by
          intro m hm; simp only [oddIcc, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
          exact ⟨hm.1.1.1, hm.2⟩
        have hnat : ((@Finset.filter ℕ (fun m => m ≤ m_cut) (fun _ => Classical.propDecidable _) (oddIcc X)).card) ≤ m_cut := by
          calc _ ≤ (Finset.Icc 1 m_cut).card := Finset.card_le_card hsub
            _ = m_cut := by simp
        exact_mod_cast hnat
      have hden : (X : ℝ) / 4 ≤ ((oddIcc X).card : ℝ) := by
        rw [oddIcc_card_eq]
        have h1 : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show X ≤ 2 * ((X + 1) / 2) by omega)
        linarith only [h1]
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hX_ge : 24 * (m_cut : ℝ) / ε ≤ (X : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈24 * (m_cut : ℝ) / ε⌉₊ ≤ X by omega))
      calc (((@Finset.filter ℕ (fun m => m ≤ m_cut) (fun _ => Classical.propDecidable _) (oddIcc X)).card) : ℝ) /
            ((oddIcc X).card : ℝ)
          ≤ (m_cut : ℝ) / ((X : ℝ) / 4) :=
            div_le_div₀ (Nat.cast_nonneg _) hcard (by positivity) hden
        _ ≤ ε / 6 := by
            rw [div_le_iff₀ (by positivity)]
            have := (div_le_iff₀ hε).mp hX_ge; linarith only [this]
    have hrew : 1 / (2 * (R - δ) / 3) = 3 / (2 * (R - δ)) := by field_simp [(by linarith only [hRδ_gt] : R - δ ≠ 0)]
    have hsyr2 := hsyr.2; rw [hrew] at hsyr2
    linarith only [hu1, hu2, hsyr2, h32Rδ, hll_bd, hsm_bd]
  exact hlower.and hupper

private theorem twoVal_mul_pow_two_odd_pm {v m : ℕ} (hodd : Odd m) : twoVal (2 ^ v * m) = v := by
  have hm : m % 2 = 1 := Nat.odd_iff.mp hodd
  induction v with
  | zero => simpa using twoVal_odd hm
  | succ v ih =>
    have hne : 2 ^ (v + 1) * m ≠ 0 := by
      have hmpos : 0 < m := by omega
      positivity
    have hev : (2 ^ (v + 1) * m) % 2 = 0 := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
    rw [twoVal_even hne hev, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num), ih]

/-- Exact finite-shell dyadic sandwich on `probIcc X` for ANY predicate `P : ℕ → Prop` and ANY `K₂ : ℕ`. -/
private theorem probIcc_dyadic_shell_sandwich {X K₂ : ℕ} (hX : 1 ≤ X) (P : ℕ → Prop) :
    (∑ v ∈ Finset.range K₂, (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) *
        probOddIcc (X / 2 ^ v) (fun m => P (2 ^ v * m))) ≤ probIcc X P ∧
    probIcc X P ≤ (1 / 2 : ℝ) ^ K₂ +
      ∑ v ∈ Finset.range K₂, (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) *
        probOddIcc (X / 2 ^ v) (fun m => P (2 ^ v * m)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  let shP : ℕ → Finset ℕ := fun v =>
    ((oddIcc (X / 2 ^ v)).filter (fun m => P (2 ^ v * m))).image (fun m => 2 ^ v * m)
  have hpair : Set.PairwiseDisjoint (Finset.range K₂ : Set ℕ) shP := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro n h1 h2
    simp only [shP, Finset.mem_image, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨m₁, ⟨hm₁, _⟩, rfl⟩
    rcases h2 with ⟨m₂, ⟨hm₂, _⟩, heq⟩
    have hv1 : twoVal (2 ^ v₁ * m₁) = v₁ := twoVal_mul_pow_two_odd_pm (Finset.mem_filter.mp hm₁).2
    have hv2 : twoVal (2 ^ v₂ * m₂) = v₂ := twoVal_mul_pow_two_odd_pm (Finset.mem_filter.mp hm₂).2
    rw [heq] at hv2; exact hne (hv1.symm.trans hv2)
  have hcard_sh : ∀ v : ℕ, (shP v).card = ((oddIcc (X / 2 ^ v)).filter (fun m => P (2 ^ v * m))).card := fun v =>
    Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) h)
  have hsum_eq :
      ∑ v ∈ Finset.range K₂, (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) *
        probOddIcc (X / 2 ^ v) (fun m => P (2 ^ v * m)) =
      (((Finset.range K₂).biUnion shP).card : ℝ) / (X : ℝ) := by
    rw [Finset.card_biUnion hpair, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hcard_sh v]; unfold probOddIcc
    by_cases h0 : (oddIcc (X / 2 ^ v)).card = 0
    · have hempty : oddIcc (X / 2 ^ v) = ∅ := Finset.card_eq_zero.mp h0
      simp [hempty]
    · have hne : ((oddIcc (X / 2 ^ v)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      have hfeq : ((@Finset.filter ℕ (fun m => P (2 ^ v * m)) (fun _ => Classical.propDecidable _) (oddIcc (X / 2 ^ v))).card : ℝ) =
          (((oddIcc (X / 2 ^ v)).filter (fun m => P (2 ^ v * m))).card : ℝ) := rfl
      rw [hfeq]; field_simp [hne, hX_pos.ne']
  rw [hsum_eq]; unfold probIcc
  constructor
  · -- Lower bound: `biUnion shP ⊆ (Icc 1 X).filter P`:
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) hX_pos.le
    intro n hn
    simp only [Finset.mem_biUnion, Finset.mem_range, shP, Finset.mem_image, Finset.mem_filter, oddIcc, Finset.mem_Icc] at hn ⊢
    rcases hn with ⟨v, _, m, ⟨⟨⟨hm1, hmle⟩, _⟩, hPm⟩, rfl⟩
    have hmul : 2 ^ v * m ≤ X := le_trans (Nat.mul_le_mul_left _ hmle) (Nat.mul_div_le X (2 ^ v))
    exact ⟨⟨Nat.mul_pos (Nat.two_pow_pos v) hm1, hmul⟩, hPm⟩
  · -- Upper bound: `(Icc 1 X).filter P ⊆ deep ∪ biUnion shP`:
    let deep : Finset ℕ := (Finset.Icc 1 X).filter (fun n => K₂ ≤ twoVal n)
    have hsub : (@Finset.filter ℕ P (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)) ⊆
        deep ∪ (Finset.range K₂).biUnion shP := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, deep, Finset.mem_biUnion,
        Finset.mem_range, shP, Finset.mem_image, oddIcc] at hn ⊢
      by_cases hv : K₂ ≤ twoVal n
      · exact Or.inl ⟨hn.1, hv⟩
      · right
        have hfac := twoVal_mul_stripTwos n
        have hm_pos : 1 ≤ stripTwos n := stripTwos_pos hn.1.1
        have hm_odd : Odd (stripTwos n) := Nat.odd_iff.mpr (stripTwos_mod_two hn.1.1)
        have hm_le : stripTwos n ≤ X / 2 ^ twoVal n :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by rw [mul_comm, hfac]; exact hn.1.2)
        exact ⟨twoVal n, by omega, stripTwos n, ⟨⟨⟨hm_pos, hm_le⟩, hm_odd⟩, by rw [hfac]; exact hn.2⟩, hfac⟩
    have hdeep_le : (deep.card : ℝ) ≤ (1 / 2 : ℝ) ^ K₂ * (X : ℝ) := by
      have hinj : deep.card ≤ (Finset.Icc 1 (X / 2 ^ K₂)).card := by
        refine Finset.card_le_card_of_injOn (fun n => n / 2 ^ K₂) ?_ ?_
        · intro n hn
          simp only [Finset.mem_coe, deep, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          have hdvd : 2 ^ K₂ ∣ n := by rw [← twoVal_mul_stripTwos n]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hn.2) _
          rcases hdvd with ⟨q, hq⟩
          refine ⟨?_, Nat.div_le_div_right hn.1.2⟩
          rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos K₂)]
          have : 0 < n := by omega
          by_contra hq0; push Not at hq0; have : q = 0 := by omega
          rw [this, mul_zero] at hq; omega
        · intro n₁ hn₁ n₂ hn₂ hdiv
          simp only [Finset.mem_coe, deep, Finset.mem_filter] at hn₁ hn₂
          have hd1 : 2 ^ K₂ ∣ n₁ := by rw [← twoVal_mul_stripTwos n₁]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hn₁.2) _
          have hd2 : 2 ^ K₂ ∣ n₂ := by rw [← twoVal_mul_stripTwos n₂]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hn₂.2) _
          dsimp only at hdiv
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hdiv]
      have hcard_nat : deep.card ≤ X / 2 ^ K₂ := by simpa using hinj
      have hnat : deep.card * 2 ^ K₂ ≤ X := le_trans (Nat.mul_le_mul_right _ hcard_nat) (Nat.div_mul_le_self X _)
      have hR : (deep.card : ℝ) * (2 : ℝ) ^ K₂ ≤ (X : ℝ) := by exact_mod_cast hnat
      have hmul := mul_le_mul_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K₂)
      have hcancel : (deep.card : ℝ) * (2 : ℝ) ^ K₂ * (1 / 2 : ℝ) ^ K₂ = (deep.card : ℝ) := by
        rw [mul_assoc, ← mul_pow]; norm_num
      linarith only [hmul, hcancel, show (X : ℝ) * (1 / 2 : ℝ) ^ K₂ = (1 / 2 : ℝ) ^ K₂ * (X : ℝ) by ring]
    have hcard_union : (((@Finset.filter ℕ P (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)).card) : ℝ) ≤
        (deep.card : ℝ) + (((Finset.range K₂).biUnion shP).card : ℝ) := by
      have hnat := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right (le_trans hcard_union (add_le_add hdeep_le le_rfl)) hX_pos.le
    rw [add_div, mul_div_cancel_right₀ _ hX_pos.ne'] at hdiv
    exact hdiv

/-- Exact finite geometric sum `∑_{v < K₂} (1/2)^(v+1) * (1/2)^v = (2/3) * (1 - (1/4)^K₂)`. -/
private theorem sum_dyadic_shell_factor (K₂ : ℕ) :
    ∑ v ∈ Finset.range K₂, (1 / 2 : ℝ) ^ (v + 1) * (1 / (2 : ℝ) ^ v) =
      (2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ K₂) := by
  induction K₂ with
  | zero => simp
  | succ K₂ ih =>
    rw [Finset.sum_range_succ, ih]
    have hterm : (1 / 2 : ℝ) ^ (K₂ + 1) * (1 / (2 : ℝ) ^ K₂) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ K₂ := by
      rw [pow_succ, one_div ((2 : ℝ) ^ K₂), ← inv_pow, ← one_div, mul_right_comm, ← mul_pow]; norm_num; ring
    rw [hterm, pow_succ]; ring

/-- Universal `2^v`-shell Pareto-`1` lifting theorem from `oddIcc Y` to ALL `[1, X]` (`probIcc X`):
multiplies both Pareto constants `[A_lo / R, A_hi / R]` by the exact dyadic factor `2 / 3`! -/
private theorem probIcc_pareto_lift_of_odd {F : ℕ → ℕ → ℕ}
    (hF_le : ∀ v m k, k ≤ v → F k (2 ^ v * m) ≤ 2 ^ v * m)
    (hF_ge : ∀ v m k, v ≤ k → F k (2 ^ v * m) = F (k - v) m)
    {c_max R₀ A_lo A_hi : ℝ} (hR₀ : 1 ≤ R₀) (hAlo : 0 < A_lo) (hAhi : 0 < A_hi)
    (hodd_law : ∀ {c' R' ε' : ℝ}, 0 < c' → c' < c_max → R₀ < R' → 0 < ε' →
      ∀ᶠ Y : ℕ in Filter.atTop,
        A_lo / R' - ε' ≤ probOddIcc Y (fun m => ∃ k ≤ ⌊c' * Real.log (Y : ℝ)⌋₊, R' * (m : ℝ) ≤ (F k m : ℝ)) ∧
        probOddIcc Y (fun m => ∃ k ≤ ⌊c' * Real.log (Y : ℝ)⌋₊, R' * (m : ℝ) ≤ (F k m : ℝ)) ≤ A_hi / R' + ε')
    {c R ε : ℝ} (hc0 : 0 < c) (hc_hi : c < c_max) (hR : R₀ < R) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (2 / 3 : ℝ) * A_lo / R - ε ≤
        probIcc X (fun n => ∃ k ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (F k n : ℝ)) ∧
      probIcc X (fun n => ∃ k ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (F k n : ℝ)) ≤
        (2 / 3 : ℝ) * A_hi / R + ε := by
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith only [hR₀]) hR.le
  -- Choose fixed `K₂ ≥ 1` so `(1/2)^K₂ ≤ ε / 4` and `(2/3) * (A_lo / R) * (1/4)^K₂ ≤ ε / 4`:
  have hpow2 : Filter.Tendsto (fun K : ℕ => (1 / 2 : ℝ) ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hpow4 : Filter.Tendsto (fun K : ℕ => (2 / 3 : ℝ) * (A_lo / R) * (1 / 4 : ℝ) ^ K) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)).const_mul
      ((2 / 3 : ℝ) * (A_lo / R))
  obtain ⟨K_a, hKa⟩ := Metric.tendsto_atTop.mp hpow2 (ε / 4) (by positivity)
  obtain ⟨K_b, hKb⟩ := Metric.tendsto_atTop.mp hpow4 (ε / 4) (by positivity)
  set K₂ : ℕ := max (max K_a K_b) 1
  have hK₂_pos : 1 ≤ K₂ := le_max_right _ _
  have h2K₂ : (1 / 2 : ℝ) ^ K₂ ≤ ε / 4 := by
    have := hKa K₂ (le_trans (le_max_left _ _) (le_max_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this.le
  have h4K₂ : (2 / 3 : ℝ) * (A_lo / R) * (1 / 4 : ℝ) ^ K₂ ≤ ε / 4 := by
    have := hKb K₂ (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this.le
  -- Choose `c_lo < c < c_hi < c_max`:
  set c_lo : ℝ := c / 2
  set c_hi : ℝ := (c + c_max) / 2
  have hclo0 : 0 < c_lo := by dsimp only [c_lo]; linarith only [hc0]
  have hclo_lt : c_lo < c := by dsimp only [c_lo]; linarith only [hc0]
  have hchi0 : 0 < c_hi := by dsimp only [c_hi]; linarith only [hc0, hc_hi]
  have hchi_gt : c < c_hi := by dsimp only [c_hi]; linarith only [hc_hi]
  have hchi_lt : c_hi < c_max := by dsimp only [c_hi]; linarith only [hc_hi]
  -- For EVERY fixed `v < K₂`, obtain threshold `Y_v` for the odd-shell bounds at `R_v = 2^v * R` and `ε_v = ε / (4 * K₂)`:
  set ε_sh : ℝ := ε / (4 * (K₂ : ℝ))
  have hεsh_pos : 0 < ε_sh := by dsimp only [ε_sh]; positivity
  have hsh_ev : ∀ v : Fin K₂, ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
      A_lo / ((2 : ℝ) ^ v.val * R) - ε_sh ≤
        probOddIcc Y (fun m => ∃ k ≤ ⌊c_lo * Real.log (Y : ℝ)⌋₊, ((2 : ℝ) ^ v.val * R) * (m : ℝ) ≤ (F k m : ℝ)) ∧
      probOddIcc Y (fun m => ∃ k ≤ ⌊c_hi * Real.log (Y : ℝ)⌋₊, ((2 : ℝ) ^ v.val * R) * (m : ℝ) ≤ (F k m : ℝ)) ≤
        A_hi / ((2 : ℝ) ^ v.val * R) + ε_sh := by
    intro v
    have hRv : R₀ < (2 : ℝ) ^ v.val * R := by
      have h2v : (1 : ℝ) ≤ (2 : ℝ) ^ v.val := one_le_pow₀ (by norm_num)
      nlinarith only [hR, h2v, hR_pos]
    have h1 := hodd_law hclo0 (lt_trans hclo_lt hc_hi) hRv hεsh_pos
    have h2 := hodd_law hchi0 hchi_lt hRv hεsh_pos
    obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (h1.and h2)
    exact ⟨Y₀, fun Y hY => ⟨(hY₀ Y hY).1.1, (hY₀ Y hY).2.2⟩⟩
  choose Y_fn hY_fn using hsh_ev
  set Y_max : ℕ := (Finset.univ : Finset (Fin K₂)).sup Y_fn + 4
  have hlogX_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  set L_req : ℝ := max 16 (max (((K₂ : ℝ) + 4) / (c - c_lo))
    ((c_hi * ((K₂ : ℝ) * Real.log 2 + 2) + 4) / (c_hi - c)))
  filter_upwards [Filter.eventually_ge_atTop (max (2 ^ K₂ * Y_max) (⌈16 * (K₂ : ℝ) / ε⌉₊ + 4)),
    hlogX_top.eventually_ge_atTop L_req] with X hX hL
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hL16 : 16 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hL
  obtain ⟨hsand_lo, hsand_hi⟩ := probIcc_dyadic_shell_sandwich (K₂ := K₂) hX1
    (fun n => ∃ k ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (F k n : ℝ))
  -- Shell-by-shell bounds for every `v < K₂`:
  have hshell_bounds : ∀ v ∈ Finset.range K₂,
      (1 / 2 : ℝ) ^ (v + 1) * (A_lo / ((2 : ℝ) ^ v * R)) - 2 * ε_sh ≤
        (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) *
          probOddIcc (X / 2 ^ v) (fun m => ∃ k ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * ((2 ^ v * m : ℕ) : ℝ) ≤ (F k (2 ^ v * m) : ℝ)) ∧
      (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) *
          probOddIcc (X / 2 ^ v) (fun m => ∃ k ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * ((2 ^ v * m : ℕ) : ℝ) ≤ (F k (2 ^ v * m) : ℝ)) ≤
        (1 / 2 : ℝ) ^ (v + 1) * (A_hi / ((2 : ℝ) ^ v * R)) + 2 * ε_sh := by
    intro v hv
    have hvK : v < K₂ := Finset.mem_range.mp hv
    set Y := X / 2 ^ v
    have hY_ge : Y_max ≤ Y := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos v)]
      have hpow : 2 ^ v ≤ 2 ^ K₂ := Nat.pow_le_pow_right (by norm_num) hvK.le
      have hX_ge : 2 ^ K₂ * Y_max ≤ X := le_trans (le_max_left _ _) hX
      calc Y_max * 2 ^ v ≤ Y_max * 2 ^ K₂ := Nat.mul_le_mul_left _ hpow
        _ = 2 ^ K₂ * Y_max := mul_comm _ _
        _ ≤ X := hX_ge
    have hYv : Y_fn ⟨v, hvK⟩ ≤ Y := by
      have hsup : Y_fn ⟨v, hvK⟩ ≤ (Finset.univ : Finset (Fin K₂)).sup Y_fn :=
        Finset.le_sup (f := Y_fn) (Finset.mem_univ (⟨v, hvK⟩ : Fin K₂))
      dsimp only [Y_max] at hY_ge; omega
    have hY1 : 1 ≤ Y := by dsimp only [Y_max] at hY_ge; omega
    have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
    have hY_leX : Y ≤ X := Nat.div_le_self X _
    -- Compare horizons `⌊c_lo log Y⌋₊ ≤ ⌊c log X⌋₊ - v` and `⌊c log X⌋₊ - v ≤ ⌊c_hi log Y⌋₊`:
    have hv_le_K : v ≤ ⌊c * Real.log (X : ℝ)⌋₊ := by
      have h1 : ((K₂ : ℝ) + 4) / (c - c_lo) ≤ Real.log (X : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
      have h2 : (K₂ : ℝ) + 4 ≤ (c - c_lo) * Real.log (X : ℝ) := by
        have := (div_le_iff₀ (by linarith only [hclo_lt])).mp h1; linarith only [this]
      rw [Nat.le_floor_iff (by positivity)]
      have hvR : (v : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.mpr hvK.le
      nlinarith only [hvR, h2, hclo0, hL16]
    have hhor_lo : ⌊c_lo * Real.log (Y : ℝ)⌋₊ ≤ ⌊c * Real.log (X : ℝ)⌋₊ - v := by
      have hlogY_le : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hY_pos (Nat.cast_le.mpr hY_leX)
      have h1 : ((K₂ : ℝ) + 4) / (c - c_lo) ≤ Real.log (X : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
      have h2 : (K₂ : ℝ) + 4 ≤ (c - c_lo) * Real.log (X : ℝ) := by
        have := (div_le_iff₀ (by linarith only [hclo_lt])).mp h1; linarith only [this]
      have hvR : (v : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.mpr hvK.le
      have hfl : (⌊c_lo * Real.log (Y : ℝ)⌋₊ : ℝ) ≤ c_lo * Real.log (Y : ℝ) := Nat.floor_le (by positivity)
      have hlt : c * Real.log (X : ℝ) - 1 < (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by
        linarith only [Nat.lt_floor_add_one (c * Real.log (X : ℝ))]
      have hR' : (⌊c_lo * Real.log (Y : ℝ)⌋₊ : ℝ) + (v : ℝ) ≤ (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by
        nlinarith only [hfl, hlogY_le, h2, hvR, hlt, hclo0]
      have hnat : ⌊c_lo * Real.log (Y : ℝ)⌋₊ + v ≤ ⌊c * Real.log (X : ℝ)⌋₊ := by exact_mod_cast hR'
      omega
    have hhor_hi : ⌊c * Real.log (X : ℝ)⌋₊ - v ≤ ⌊c_hi * Real.log (Y : ℝ)⌋₊ := by
      have hhalf : (X : ℝ) / ((2 : ℝ) ^ v * 2) ≤ (Y : ℝ) := by
        have hnat : X ≤ 2 ^ v * (Y + 1) := by
          have h1 := Nat.div_add_mod X (2 ^ v); have h2 := Nat.mod_lt X (Nat.two_pow_pos v)
          dsimp only [Y]; nlinarith only [h1, h2]
        have hR' : (X : ℝ) ≤ (2 : ℝ) ^ v * ((Y : ℝ) + 1) := by exact_mod_cast hnat
        have hY2 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 2 ≤ Y by dsimp only [Y_max] at hY_ge; omega)
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hR', hY2, pow_pos (by norm_num : (0 : ℝ) < 2) v]
      have hlogY_ge : Real.log (X : ℝ) - ((K₂ : ℝ) * Real.log 2 + 2) ≤ Real.log (Y : ℝ) := by
        have hlg := Real.log_le_log (by positivity) hhalf
        rw [Real.log_div hX_pos.ne' (by positivity), Real.log_mul (by positivity) (by norm_num), Real.log_pow] at hlg
        have hlog2_lt1 : Real.log 2 < 1 := by
          have : (2 : ℝ) < Real.exp 1 := by linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
          have h := Real.log_lt_log (by norm_num) this; rwa [Real.log_exp] at h
        have hvR : (v : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.mpr hvK.le
        nlinarith only [hlg, hvR, hlog2_lt1, log_two_pos_pm]
      have h1 : (c_hi * ((K₂ : ℝ) * Real.log 2 + 2) + 4) / (c_hi - c) ≤ Real.log (X : ℝ) :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
      have h2 : c_hi * ((K₂ : ℝ) * Real.log 2 + 2) + 4 ≤ (c_hi - c) * Real.log (X : ℝ) := by
        have := (div_le_iff₀ (by linarith only [hchi_gt])).mp h1; linarith only [this]
      have hcmul : c * Real.log (X : ℝ) ≤ c_hi * Real.log (Y : ℝ) := by
        nlinarith only [hlogY_ge, h2, hchi0]
      exact le_trans (Nat.sub_le _ _) (Nat.floor_mono hcmul)
    -- Event equivalence on shell `v` using `hF_le` and `hF_ge`:
    have hev_lo : probOddIcc Y (fun m => ∃ k ≤ ⌊c_lo * Real.log (Y : ℝ)⌋₊, ((2 : ℝ) ^ v * R) * (m : ℝ) ≤ (F k m : ℝ)) ≤
        probOddIcc Y (fun m => ∃ k ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * ((2 ^ v * m : ℕ) : ℝ) ≤ (F k (2 ^ v * m) : ℝ)) := by
      refine probOddIcc_mono Y fun m _ ⟨k, hk, hRk⟩ => ⟨k + v, by omega, ?_⟩
      rw [hF_ge v m (k + v) (by omega), Nat.add_sub_cancel]
      push_cast; linarith only [hRk, show R * ((2 : ℝ) ^ v * (m : ℝ)) = (2 : ℝ) ^ v * R * (m : ℝ) by ring]
    have hev_hi : probOddIcc Y (fun m => ∃ k ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * ((2 ^ v * m : ℕ) : ℝ) ≤ (F k (2 ^ v * m) : ℝ)) ≤
        probOddIcc Y (fun m => ∃ k ≤ ⌊c_hi * Real.log (Y : ℝ)⌋₊, ((2 : ℝ) ^ v * R) * (m : ℝ) ≤ (F k m : ℝ)) := by
      refine probOddIcc_mono Y fun m hm ⟨k, hk, hRk⟩ => ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hvk : v ≤ k := by
        by_contra hlt; push Not at hlt
        have hle : (F k (2 ^ v * m) : ℝ) ≤ ((2 ^ v * m : ℕ) : ℝ) := Nat.cast_le.mpr (hF_le v m k hlt.le)
        have hpos2m : (0 : ℝ) < ((2 ^ v * m : ℕ) : ℝ) := by push_cast; positivity
        nlinarith only [hRk, hle, hR, hR₀, hpos2m]
      refine ⟨k - v, le_trans (Nat.sub_le_sub_right hk v) hhor_hi, ?_⟩
      rw [hF_ge v m k hvk] at hRk
      push_cast at hRk
      linarith only [hRk, show R * ((2 : ℝ) ^ v * (m : ℝ)) = (2 : ℝ) ^ v * R * (m : ℝ) by ring]
    -- Shell weight `((oddIcc Y).card : ℝ) / X` is within `2 / X ≤ ε_sh` of `(1/2)^(v+1)`:
    have hw_err : |((oddIcc Y).card : ℝ) / (X : ℝ) - (1 / 2 : ℝ) ^ (v + 1)| ≤ ε_sh := by
      rw [oddIcc_card_eq]
      have hY_lo : (X : ℝ) / (2 : ℝ) ^ v - 1 ≤ (Y : ℝ) := by
        have hnat : X < 2 ^ v * (Y + 1) := by
          have h1 := Nat.div_add_mod X (2 ^ v); have h2 := Nat.mod_lt X (Nat.two_pow_pos v)
          dsimp only [Y]; nlinarith only [h1, h2]
        have hR' : (X : ℝ) < (2 : ℝ) ^ v * ((Y : ℝ) + 1) := by exact_mod_cast hnat
        have := (div_lt_iff₀' (pow_pos (by norm_num : (0 : ℝ) < 2) v)).mpr hR'
        linarith only [this]
      have hY_hi : (Y : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ v := by
        rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) v)]
        exact_mod_cast Nat.div_mul_le_self X (2 ^ v)
      have hodd_lo : (Y : ℝ) / 2 ≤ (((Y + 1) / 2 : ℕ) : ℝ) := by
        have hnat : Y ≤ 2 * ((Y + 1) / 2) := by omega
        have hR' : (Y : ℝ) ≤ 2 * (((Y + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith only [hR']
      have hodd_hi : (((Y + 1) / 2 : ℕ) : ℝ) ≤ (Y : ℝ) / 2 + 1 / 2 := by
        have hnat : 2 * ((Y + 1) / 2) ≤ Y + 1 := by omega
        have hR' : 2 * (((Y + 1) / 2 : ℕ) : ℝ) ≤ (Y : ℝ) + 1 := by exact_mod_cast hnat
        linarith only [hR']
      have hpow_rew : ((X : ℝ) / (2 : ℝ) ^ v / 2) / (X : ℝ) = (1 / 2 : ℝ) ^ (v + 1) := by
        rw [pow_succ, one_div, inv_pow]; field_simp [hX_pos.ne']
      have hlo_div : (1 / 2 : ℝ) ^ (v + 1) - 1 / (X : ℝ) ≤ (((Y + 1) / 2 : ℕ) : ℝ) / (X : ℝ) := by
        have h1 : (X : ℝ) / (2 : ℝ) ^ v / 2 - 1 ≤ (((Y + 1) / 2 : ℕ) : ℝ) := by linarith only [hY_lo, hodd_lo]
        have hdiv := div_le_div_of_nonneg_right h1 hX_pos.le
        rw [sub_div, hpow_rew] at hdiv; exact hdiv
      have hhi_div : (((Y + 1) / 2 : ℕ) : ℝ) / (X : ℝ) ≤ (1 / 2 : ℝ) ^ (v + 1) + 1 / (X : ℝ) := by
        have h1 : (((Y + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ v / 2 + 1 := by linarith only [hY_hi, hodd_hi]
        have hdiv := div_le_div_of_nonneg_right h1 hX_pos.le
        rw [add_div, hpow_rew] at hdiv; exact hdiv
      have h1X_le : 1 / (X : ℝ) ≤ ε_sh := by
        have hX_ge : 16 * (K₂ : ℝ) / ε ≤ (X : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈16 * (K₂ : ℝ) / ε⌉₊ ≤ X by omega))
        dsimp only [ε_sh]
        rw [div_le_div_iff₀ hX_pos (by positivity)]
        have := (div_le_iff₀ hε).mp hX_ge; linarith only [this]
      exact abs_le.mpr ⟨by linarith only [hlo_div, h1X_le], by linarith only [hhi_div, h1X_le]⟩
    have ⟨hlo_Y, hhi_Y⟩ := hY_fn ⟨v, hvK⟩ Y hYv
    set w := ((oddIcc Y).card : ℝ) / (X : ℝ)
    set w₀ := (1 / 2 : ℝ) ^ (v + 1)
    set p := probOddIcc Y (fun m => ∃ k ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * ((2 ^ v * m : ℕ) : ℝ) ≤ (F k (2 ^ v * m) : ℝ))
    have hp0 : 0 ≤ p := probOddIcc_nonneg _ _
    have hp1 : p ≤ 1 := probOddIcc_le_one _ _
    have hw0_pos : 0 ≤ w₀ := by positivity
    have hw0_le1 : w₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hwe := abs_le.mp hw_err
    have hwp_diff : |w * p - w₀ * p| ≤ ε_sh := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hp0]
      calc |w - w₀| * p ≤ ε_sh * 1 := mul_le_mul hw_err hp1 hp0 hεsh_pos.le
        _ = ε_sh := mul_one _
    have hwp_abs := abs_le.mp hwp_diff
    constructor
    · have h1 : w₀ * (A_lo / ((2 : ℝ) ^ v * R) - ε_sh) ≤ w₀ * p :=
        mul_le_mul_of_nonneg_left (le_trans hlo_Y hev_lo) hw0_pos
      nlinarith only [h1, hwp_abs.1, hw0_le1, hεsh_pos]
    · have h1 : w₀ * p ≤ w₀ * (A_hi / ((2 : ℝ) ^ v * R) + ε_sh) :=
        mul_le_mul_of_nonneg_left (le_trans hev_hi hhi_Y) hw0_pos
      nlinarith only [h1, hwp_abs.2, hw0_le1, hεsh_pos]
  -- Sum over `v ∈ Finset.range K₂`:
  have hsum_eps : ∑ _v ∈ Finset.range K₂, (2 * ε_sh) = ε / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [ε_sh]; field_simp [(Nat.cast_pos.mpr hK₂_pos).ne']; ring
  constructor
  · have hsum_lo : ∑ v ∈ Finset.range K₂, ((1 / 2 : ℝ) ^ (v + 1) * (A_lo / ((2 : ℝ) ^ v * R)) - 2 * ε_sh) ≤
        ∑ v ∈ Finset.range K₂, (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) *
          probOddIcc (X / 2 ^ v) (fun m => ∃ k ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * ((2 ^ v * m : ℕ) : ℝ) ≤ (F k (2 ^ v * m) : ℝ)) :=
      Finset.sum_le_sum fun v hv => (hshell_bounds v hv).1
    rw [Finset.sum_sub_distrib, hsum_eps] at hsum_lo
    have hfac : ∑ v ∈ Finset.range K₂, (1 / 2 : ℝ) ^ (v + 1) * (A_lo / ((2 : ℝ) ^ v * R)) =
        (A_lo / R) * ∑ v ∈ Finset.range K₂, (1 / 2 : ℝ) ^ (v + 1) * (1 / (2 : ℝ) ^ v) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    rw [hfac, sum_dyadic_shell_factor] at hsum_lo
    have hrew : (A_lo / R) * ((2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ K₂)) =
        (2 / 3 : ℝ) * A_lo / R - (2 / 3 : ℝ) * (A_lo / R) * (1 / 4 : ℝ) ^ K₂ := by ring
    rw [hrew] at hsum_lo
    linarith only [hsand_lo, hsum_lo, h4K₂, hε]
  · have hsum_hi : ∑ v ∈ Finset.range K₂, (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) *
          probOddIcc (X / 2 ^ v) (fun m => ∃ k ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * ((2 ^ v * m : ℕ) : ℝ) ≤ (F k (2 ^ v * m) : ℝ)) ≤
        ∑ v ∈ Finset.range K₂, ((1 / 2 : ℝ) ^ (v + 1) * (A_hi / ((2 : ℝ) ^ v * R)) + 2 * ε_sh) :=
      Finset.sum_le_sum fun v hv => (hshell_bounds v hv).2
    rw [Finset.sum_add_distrib, hsum_eps] at hsum_hi
    have hfac : ∑ v ∈ Finset.range K₂, (1 / 2 : ℝ) ^ (v + 1) * (A_hi / ((2 : ℝ) ^ v * R)) =
        (A_hi / R) * ∑ v ∈ Finset.range K₂, (1 / 2 : ℝ) ^ (v + 1) * (1 / (2 : ℝ) ^ v) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    rw [hfac, sum_dyadic_shell_factor] at hsum_hi
    have hle_geo : (A_hi / R) * ((2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ K₂)) ≤ (2 / 3 : ℝ) * A_hi / R := by
      have hnn : 0 ≤ (1 / 4 : ℝ) ^ K₂ := by positivity
      have hAR : 0 ≤ A_hi / R := by positivity
      have hrew : (A_hi / R) * ((2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ K₂)) =
          (2 / 3 : ℝ) * A_hi / R - (2 / 3 : ℝ) * (A_hi / R) * (1 / 4 : ℝ) ^ K₂ := by ring
      nlinarith only [hrew, hnn, hAR]
    linarith only [hsand_hi, hsum_hi, hle_geo, h2K₂, hε]

/-- **Theorem 3.3 (`standard_collatz_peak_pareto_Icc`) — Exact Two-Sided Pareto-`1` Peak-Ratio Law
for Standard Collatz `collatzIter` on ALL `[1, X]`**:
for EVERY `0 < c_C < 3 / log(4/3)`, EVERY `R > 3`, and EVERY `ε > 0`, eventually in `X`:
`4 / (3 * R) - ε ≤ probIcc X (∃ k ≤ ⌊c_C log X⌋₊, R * n ≤ collatzIter k n) ≤ 2 / R + ε`! -/
theorem standard_collatz_peak_pareto_Icc {c_C : ℝ} (hc0 : 0 < c_C) (hc_hi : c_C < 3 / Real.log (4 / 3 : ℝ))
    {R ε : ℝ} (hR : 3 < R) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      4 / (3 * R) - ε ≤
        probIcc X (fun n => ∃ k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (collatzIter k n : ℝ)) ∧
      probIcc X (fun n => ∃ k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (collatzIter k n : ℝ)) ≤
        2 / R + ε := by
  have h := probIcc_pareto_lift_of_odd (F := collatzIter)
    (fun v m k hk => by rw [collatzIter_pow_two_mul_le v m hk]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
    (fun v m k hk => collatzIter_pow_two_mul_ge v m hk)
    (c_max := 3 / Real.log (4 / 3 : ℝ)) (R₀ := 3) (A_lo := 2) (A_hi := 3)
    (by norm_num) (by norm_num) (by norm_num)
    (fun h1 h2 h3 h4 => standard_collatz_peak_pareto_odd_Icc h1 h2 h3 h4)
    hc0 hc_hi hR hε
  filter_upwards [h] with X ⟨hlo, hhi⟩
  exact ⟨by linarith only [hlo, show (2 / 3 : ℝ) * 2 / R = 4 / (3 * R) by ring],
         by linarith only [hhi, show (2 / 3 : ℝ) * 3 / R = 2 / R by ring]⟩

/-- **Theorem 3.4 (`compressed_collatz_peak_pareto_Icc`) — Exact Two-Sided Pareto-`1` Peak-Ratio Law
for Compressed Collatz `compIter` on ALL `[1, X]`**:
for EVERY `0 < c_T < 2 / log(4/3)`, EVERY `R > 3 / 2`, and EVERY `ε > 0`, eventually in `X`:
`2 / (3 * R) - ε ≤ probIcc X (∃ k ≤ ⌊c_T log X⌋₊, R * n ≤ compIter k n) ≤ 1 / R + ε`! -/
theorem compressed_collatz_peak_pareto_Icc {c_T : ℝ} (hc0 : 0 < c_T) (hc_hi : c_T < 2 / Real.log (4 / 3 : ℝ))
    {R ε : ℝ} (hR : 3 / 2 < R) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      2 / (3 * R) - ε ≤
        probIcc X (fun n => ∃ k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (compIter k n : ℝ)) ∧
      probIcc X (fun n => ∃ k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (compIter k n : ℝ)) ≤
        1 / R + ε := by
  have h := probIcc_pareto_lift_of_odd (F := compIter)
    (fun v m k hk => by rw [compIter_pow_two_mul_le v m hk]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
    (fun v m k hk => compIter_pow_two_mul_ge v m hk)
    (c_max := 2 / Real.log (4 / 3 : ℝ)) (R₀ := 3 / 2) (A_lo := 1) (A_hi := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun h1 h2 h3 h4 => by simpa only [div_div] using compressed_collatz_peak_pareto_odd_Icc h1 h2 h3 h4)
    hc0 hc_hi hR hε
  filter_upwards [h] with X ⟨hlo, hhi⟩
  exact ⟨by linarith only [hlo, show (2 / 3 : ℝ) * 1 / R = 2 / (3 * R) by ring],
         by linarith only [hhi, show (2 / 3 : ℝ) * (3 / 2 : ℝ) / R = 1 / R by ring]⟩

end StandardAndCompressedPeakLaws

/-!
## §4. Exact `p_c = 1` Peak-Ratio Moment Phase Transition (Bounded for `0 < p < 1`, Divergent for `p ≥ 1`)
-/

section PeakMomentPhaseTransition

/-- Truncated `m`-step Syracuse peak ratio `max_{j ≤ m} Syr^j(n) / n`. -/
noncomputable def syrPeakRatio (m n : ℕ) : ℝ :=
  (((Finset.range (m + 1)).sup (fun j => syracuseIter j n) : ℕ) : ℝ) / (n : ℝ)

/-- Truncated `m`-step Standard Collatz peak ratio `max_{k ≤ m} C^k(n) / n`. -/
noncomputable def collatzPeakRatio (m n : ℕ) : ℝ :=
  (((Finset.range (m + 1)).sup (fun k => collatzIter k n) : ℕ) : ℝ) / (n : ℝ)

theorem syrPeakRatio_ge_one (m : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ syrPeakRatio m n := by
  unfold syrPeakRatio
  rw [one_le_div (Nat.cast_pos.mpr hn)]
  exact Nat.cast_le.mpr (by
    have h0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    simpa only [syracuseIter_zero] using Finset.le_sup (f := fun j => syracuseIter j n) h0)

theorem collatzPeakRatio_ge_one (m : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ collatzPeakRatio m n := by
  unfold collatzPeakRatio
  rw [one_le_div (Nat.cast_pos.mpr hn)]
  exact Nat.cast_le.mpr (by
    have h0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    simpa only [collatzIter_zero] using Finset.le_sup (f := fun k => collatzIter k n) h0)

theorem le_syrPeakRatio_iff (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    R ≤ syrPeakRatio m n ↔ ∃ j ≤ m, R * (n : ℝ) ≤ (syracuseIter j n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold syrPeakRatio
  rw [le_div_iff₀ hn_pos]
  constructor
  · intro hle
    have hne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range (m + 1)) hne (fun j => syracuseIter j n)
    refine ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ?_⟩
    rwa [← hsup]
  · rintro ⟨j, hj, hRj⟩
    have hle : syracuseIter j n ≤ (Finset.range (m + 1)).sup (fun j => syracuseIter j n) :=
      Finset.le_sup (f := fun j => syracuseIter j n) (Finset.mem_range.mpr (by omega))
    exact le_trans hRj (Nat.cast_le.mpr hle)

theorem le_collatzPeakRatio_iff (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    R ≤ collatzPeakRatio m n ↔ ∃ k ≤ m, R * (n : ℝ) ≤ (collatzIter k n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold collatzPeakRatio
  rw [le_div_iff₀ hn_pos]
  constructor
  · intro hle
    have hne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨k, hk, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range (m + 1)) hne (fun k => collatzIter k n)
    refine ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), ?_⟩
    rwa [← hsup]
  · rintro ⟨k, hk, hRk⟩
    have hle : collatzIter k n ≤ (Finset.range (m + 1)).sup (fun k => collatzIter k n) :=
      Finset.le_sup (f := fun k => collatzIter k n) (Finset.mem_range.mpr (by omega))
    exact le_trans hRk (Nat.cast_le.mpr hle)

/-- Elementary pointwise dyadic layer-cake upper bound for `min x (2^K) ^ p` (`p > 0`, `K ≥ 1`). -/
private theorem min_rpow_le_dyadic_layer_cake {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) {K : ℕ} (hK : 1 ≤ K) :
    (min x ((2 : ℝ) ^ K)) ^ p ≤
      (2 : ℝ) ^ p + ∑ k ∈ Finset.range K,
        (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) * (if (2 : ℝ) ^ (k + 1) ≤ x then (1 : ℝ) else 0) := by
  have hsum_nn : ∀ k ∈ Finset.range K,
      0 ≤ (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) * (if (2 : ℝ) ^ (k + 1) ≤ x then (1 : ℝ) else 0) := by
    intro k _; split_ifs <;> positivity
  by_cases hx2 : x < 2
  · have hmin : min x ((2 : ℝ) ^ K) ≤ 2 := le_trans (min_le_left _ _) hx2.le
    have h1 : (min x ((2 : ℝ) ^ K)) ^ p ≤ (2 : ℝ) ^ p :=
      Real.rpow_le_rpow (le_min hx (by positivity)) hmin hp.le
    have h2 : 0 ≤ ∑ k ∈ Finset.range K,
        (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) * (if (2 : ℝ) ^ (k + 1) ≤ x then (1 : ℝ) else 0) :=
      Finset.sum_nonneg hsum_nn
    linarith only [h1, h2]
  · push Not at hx2
    by_cases hxK : (2 : ℝ) ^ K ≤ x
    · have hmin : min x ((2 : ℝ) ^ K) = (2 : ℝ) ^ K := min_eq_right hxK
      rw [hmin]
      have hterm : ((2 : ℝ) ^ K) ^ p ≤
          (2 : ℝ) ^ (p * (((K - 1) + 2 : ℕ) : ℝ)) * (if (2 : ℝ) ^ ((K - 1) + 1) ≤ x then (1 : ℝ) else 0) := by
        have hsub : (K - 1) + 1 = K := by omega
        rw [hsub]
        simp only [hxK, ↓reduceIte, mul_one]
        rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (K : ℝ) ≤ (((K - 1) + 2 : ℕ) : ℝ) := by exact_mod_cast (show K ≤ (K - 1) + 2 by omega)
          nlinarith only [this, hp])
      have hsingle := Finset.single_le_sum hsum_nn (Finset.mem_range.mpr (show K - 1 < K by omega))
      linarith only [hterm, hsingle, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]
    · push Not at hxK
      set r := Nat.log 2 ⌊x⌋₊
      have hfl_ge2 : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).mpr hx2
      have hr1 : 1 ≤ r := Nat.le_log_of_pow_le (by norm_num) (by simpa using hfl_ge2)
      have h2r_le : (2 : ℝ) ^ r ≤ x := by
        have hnat : 2 ^ r ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 (by omega)
        exact le_trans (by exact_mod_cast hnat) (Nat.floor_le hx)
      have hx_lt_2r1 : x < (2 : ℝ) ^ (r + 1) := by
        have hnat : ⌊x⌋₊ < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊x⌋₊
        have hR : (⌊x⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (r + 1) := by exact_mod_cast hnat
        linarith only [Nat.lt_floor_add_one x, hR]
      have hrK : r < K := by
        by_contra hge; push Not at hge
        have hpow : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hge
        linarith only [hpow, h2r_le, hxK]
      set k := r - 1
      have hkK : k < K := by omega
      have hk1 : k + 1 = r := by omega
      have hk2 : k + 2 = r + 1 := by omega
      have hterm : (min x ((2 : ℝ) ^ K)) ^ p ≤
          (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) * (if (2 : ℝ) ^ (k + 1) ≤ x then (1 : ℝ) else 0) := by
        rw [hk1, hk2]
        simp only [h2r_le, ↓reduceIte, mul_one]
        have h1 : (min x ((2 : ℝ) ^ K)) ^ p ≤ ((2 : ℝ) ^ (r + 1)) ^ p :=
          Real.rpow_le_rpow (le_min hx (by positivity)) (le_trans (min_le_left _ _) hx_lt_2r1.le) hp.le
        rw [← Real.rpow_natCast (2 : ℝ) (r + 1), ← Real.rpow_mul (by norm_num), mul_comm ((r + 1 : ℕ) : ℝ) p] at h1
        exact h1
      have hsingle := Finset.single_le_sum hsum_nn (Finset.mem_range.mpr hkK)
      linarith only [hterm, hsingle, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]

/-- **Theorem 4.1 (`syrPeakRatio_trunc_Lp_bounded_of_lt_one`) — Uniform Subcritical `L^p` Moment
Boundedness (`0 < p < 1`) Across ALL Horizons `0 < c < 1 / log(4/3)`**:
there exists a uniform constant `C_p > 0` (independent of both cutoff `M ≥ 1` and `X`) such that
for EVERY `M ≥ 1`, eventually in `X`:
`(1 / |oddIcc X|) * ∑ n ∈ oddIcc X, (min (syrPeakRatio ⌊c log X⌋₊ n) M) ^ p ≤ C_p`! -/
theorem syrPeakRatio_trunc_Lp_bounded_of_lt_one {p c : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ M : ℝ, 1 ≤ M →
      ∀ᶠ X : ℕ in Filter.atTop,
        (1 / ((oddIcc X).card : ℝ)) *
          ∑ n ∈ oddIcc X, (min (syrPeakRatio ⌊c * Real.log (X : ℝ)⌋₊ n) M) ^ p ≤ C_p := by
  set r : ℝ := (2 : ℝ) ^ (p - 1)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hp1])
  set C_p : ℝ := (2 : ℝ) ^ p + (2 : ℝ) ^ p / (1 - r) + 1
  have hCp_pos : 0 < C_p := by
    have h1r : 0 < 1 - r := by linarith only [hr_lt1]
    dsimp only [C_p]; positivity
  refine ⟨C_p, hCp_pos, fun M hM => ?_⟩
  -- Pick `K ≥ 1` with `M ≤ 2^K`:
  obtain ⟨K_raw, hK_raw⟩ := exists_nat_gt (Real.log M / Real.log 2)
  set K : ℕ := max K_raw 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hM_le : M ≤ (2 : ℝ) ^ K := by
    have h1 : Real.log M ≤ (K : ℝ) * Real.log 2 := by
      have hK_ge : Real.log M / Real.log 2 ≤ (K : ℝ) :=
        le_trans hK_raw.le (Nat.cast_le.mpr (le_max_left _ _))
      exact (div_le_iff₀ log_two_pos_pm).mp hK_ge
    calc M = Real.exp (Real.log M) := (Real.exp_log (by linarith only [hM])).symm
      _ ≤ Real.exp ((K : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
      _ = (2 : ℝ) ^ K := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  -- For each `k : Fin K`, get eventual Pareto upper bound at `R = 2^(k + 1) ≥ 2 > 1`:
  have hsh : ∀ k : Fin K, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      probOddIcc X (fun n => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, (2 : ℝ) ^ (k.val + 1) * (n : ℝ) ≤ (syracuseIter j n : ℝ)) ≤
        1 / (2 : ℝ) ^ (k.val + 1) + 1 / ((K : ℝ) * (2 : ℝ) ^ (p * ((k.val + 2 : ℕ) : ℝ))) := by
    intro k
    have hRk : (1 : ℝ) < (2 : ℝ) ^ (k.val + 1) := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k.val + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (k.val + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [h2]
    have hεk : 0 < 1 / ((K : ℝ) * (2 : ℝ) ^ (p * ((k.val + 2 : ℕ) : ℝ))) := by positivity
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (syracuse_peak_pareto_sandwich_odd_Icc hc0 hc_hi hRk hεk)
    exact ⟨X₀, fun X hX => (hX₀ X hX).2⟩
  choose X_fn hX_fn using hsh
  set X_max : ℕ := max ((Finset.univ : Finset (Fin K)).sup X_fn) 2
  filter_upwards [Filter.eventually_ge_atTop X_max] with X hX
  have hX1 : 1 ≤ X := by dsimp only [X_max] at hX; omega
  have hD_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
    rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
  set mX := ⌊c * Real.log (X : ℝ)⌋₊
  have hpt : ∀ n ∈ oddIcc X,
      (min (syrPeakRatio mX n) M) ^ p ≤
        (2 : ℝ) ^ p + ∑ k ∈ Finset.range K,
          (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) * (if (2 : ℝ) ^ (k + 1) ≤ syrPeakRatio mX n then (1 : ℝ) else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hnn : 0 ≤ syrPeakRatio mX n := le_trans zero_le_one (syrPeakRatio_ge_one mX hn1)
    have hmin_le : min (syrPeakRatio mX n) M ≤ min (syrPeakRatio mX n) ((2 : ℝ) ^ K) :=
      min_le_min le_rfl hM_le
    exact le_trans (Real.rpow_le_rpow (le_min hnn (by linarith only [hM])) hmin_le hp0.le)
      (min_rpow_le_dyadic_layer_cake hnn hp0 hK1)
  have havg : (1 / ((oddIcc X).card : ℝ)) * ∑ n ∈ oddIcc X, (min (syrPeakRatio mX n) M) ^ p ≤
      (2 : ℝ) ^ p + ∑ k ∈ Finset.range K,
        (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) * probOddIcc X (fun n => (2 : ℝ) ^ (k + 1) ≤ syrPeakRatio mX n) := by
    calc (1 / ((oddIcc X).card : ℝ)) * ∑ n ∈ oddIcc X, (min (syrPeakRatio mX n) M) ^ p
        ≤ (1 / ((oddIcc X).card : ℝ)) * ∑ n ∈ oddIcc X, ((2 : ℝ) ^ p +
            ∑ k ∈ Finset.range K, (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) *
              (if (2 : ℝ) ^ (k + 1) ≤ syrPeakRatio mX n then (1 : ℝ) else 0)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = (2 : ℝ) ^ p + ∑ k ∈ Finset.range K, (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) *
            probOddIcc X (fun n => (2 : ℝ) ^ (k + 1) ≤ syrPeakRatio mX n) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm, mul_add]
          congr 1
          · field_simp [hD_pos.ne']
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum, Finset.sum_boole]
            unfold probOddIcc
            have hfeq : (((oddIcc X).filter (fun n => (2 : ℝ) ^ (k + 1) ≤ syrPeakRatio mX n)).card : ℝ) =
                ((@Finset.filter ℕ (fun n => (2 : ℝ) ^ (k + 1) ≤ syrPeakRatio mX n) (fun _ => Classical.propDecidable _) (oddIcc X)).card : ℝ) := rfl
            rw [hfeq]; ring
  have hsum_bd : ∑ k ∈ Finset.range K,
      (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) * probOddIcc X (fun n => (2 : ℝ) ^ (k + 1) ≤ syrPeakRatio mX n) ≤
      (2 : ℝ) ^ p / (1 - r) + 1 := by
    have hterm : ∀ k ∈ Finset.range K,
        (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) * probOddIcc X (fun n => (2 : ℝ) ^ (k + 1) ≤ syrPeakRatio mX n) ≤
          (2 : ℝ) ^ p * r ^ k + 1 / (K : ℝ) := by
      intro k hk
      have hkK : k < K := Finset.mem_range.mp hk
      have hXk : X_fn ⟨k, hkK⟩ ≤ X := le_trans (le_trans (Finset.le_sup (f := X_fn) (Finset.mem_univ (⟨k, hkK⟩ : Fin K))) (le_max_left _ _)) hX
      have hprob_eq : probOddIcc X (fun n => (2 : ℝ) ^ (k + 1) ≤ syrPeakRatio mX n) =
          probOddIcc X (fun n => ∃ j ≤ mX, (2 : ℝ) ^ (k + 1) * (n : ℝ) ≤ (syracuseIter j n : ℝ)) :=
        probOddIcc_congr X fun n hn => le_syrPeakRatio_iff mX (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1 _
      rw [hprob_eq]
      have hpar := hX_fn ⟨k, hkK⟩ X hXk
      have hmul := mul_le_mul_of_nonneg_left hpar
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p * ((k + 2 : ℕ) : ℝ)))
      have h1 : (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) * (1 / (2 : ℝ) ^ (k + 1)) ≤ (2 : ℝ) ^ p * r ^ k := by
        have hrew : (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) * (1 / (2 : ℝ) ^ (k + 1)) = (2 : ℝ) ^ p * r ^ (k + 1) := by
          have h2k : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) := (Real.rpow_natCast 2 (k + 1)).symm
          have hrk : r ^ (k + 1) = (2 : ℝ) ^ ((p - 1) * ((k + 1 : ℕ) : ℝ)) := by
            dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          rw [hrk, h2k, one_div, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num),
              ← Real.rpow_add (by norm_num)]
          congr 1; push_cast; ring
        rw [hrew, pow_succ]
        have hnn : 0 ≤ (2 : ℝ) ^ p * r ^ k := by positivity
        nlinarith only [hr_lt1, hnn]
      have h2 : (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) * (1 / ((K : ℝ) * (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)))) = 1 / (K : ℝ) := by
        have hne : (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp [hne, (Nat.cast_pos.mpr hK1).ne']
      rw [mul_add, h2] at hmul
      linarith only [hmul, h1]
    calc ∑ k ∈ Finset.range K, (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) * probOddIcc X (fun n => (2 : ℝ) ^ (k + 1) ≤ syrPeakRatio mX n)
        ≤ ∑ k ∈ Finset.range K, ((2 : ℝ) ^ p * r ^ k + 1 / (K : ℝ)) := Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ p * (∑ k ∈ Finset.range K, r ^ k) + 1 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              mul_one_div_cancel (Nat.cast_pos.mpr hK1).ne']
      _ ≤ (2 : ℝ) ^ p / (1 - r) + 1 := by
          have hgeo : ∑ k ∈ Finset.range K, r ^ k ≤ 1 / (1 - r) := by
            rw [geom_sum_eq hr_lt1.ne]
            have hneg : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
              have hne1 : r - 1 ≠ 0 := by linarith only [hr_lt1]
              have hne2 : 1 - r ≠ 0 := by linarith only [hr_lt1]
              field_simp [hne1, hne2]; ring
            rw [hneg]
            exact div_le_div_of_nonneg_right (by linarith only [pow_nonneg hr_pos.le K]) (by linarith only [hr_lt1])
          have hmul := mul_le_mul_of_nonneg_left hgeo (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)
          linarith only [hmul, show (2 : ℝ) ^ p * (1 / (1 - r)) = (2 : ℝ) ^ p / (1 - r) by ring]
  linarith only [havg, hsum_bd]

private theorem syracuseStep_le_two_mul {x : ℕ} (hodd : Odd x) : syracuseStep x ≤ 2 * x := by
  have hx1 : 1 ≤ x := by rcases hodd with ⟨k, rfl⟩; omega
  have hv1 : 1 ≤ syracuseVal x := syracuseVal_pos_of_odd hodd
  have hfac := syracuseVal_mul_syracuseStep x
  have h2le : 2 ≤ 2 ^ syracuseVal x := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ syracuseVal x := Nat.pow_le_pow_right (by norm_num) hv1
  have hmul : 2 * syracuseStep x ≤ 3 * x + 1 :=
    le_trans (Nat.mul_le_mul_right _ h2le) (le_of_eq hfac)
  omega

private theorem syracuseIter_le_pow_two_mul {n : ℕ} (hodd : Odd n) (j : ℕ) :
    syracuseIter j n ≤ 2 ^ j * n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [syracuseIter_succ']
    have hodd_j : Odd (syracuseIter j n) := Nat.odd_iff.mpr (syracuseIter_mod_two (Nat.odd_iff.mp hodd) j)
    calc syracuseStep (syracuseIter j n) ≤ 2 * syracuseIter j n := syracuseStep_le_two_mul hodd_j
      _ ≤ 2 * (2 ^ j * n) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (j + 1) * n := by rw [pow_succ']; ring

private theorem syrPeakRatio_le_pow_two {n : ℕ} (hodd : Odd n) (m : ℕ) :
    syrPeakRatio m n ≤ (2 : ℝ) ^ m := by
  have hn1 : 1 ≤ n := by rcases hodd with ⟨k, rfl⟩; omega
  unfold syrPeakRatio
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn1)]
  have hsup : (Finset.range (m + 1)).sup (fun j => syracuseIter j n) ≤ 2 ^ m * n := by
    rw [Finset.sup_le_iff]
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact le_trans (syracuseIter_le_pow_two_mul hodd j)
      (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by norm_num) hjm))
  exact_mod_cast hsup

private theorem syracuseNum_le_mul_pow {j m S_max n : ℕ} (hjm : j ≤ m)
    (hodd : Odd n) (hS : (syracuseVals m n).sum < S_max) :
    syracuseNum j n ≤ m * 3 ^ j * 2 ^ S_max := by
  rw [syracuseNum_eq_sum]
  calc ∑ i ∈ Finset.range j, 3 ^ (j - 1 - i) * 2 ^ syracuseExpSum i n
      ≤ ∑ _i ∈ Finset.range j, 3 ^ j * 2 ^ S_max := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : i < j := Finset.mem_range.mp hi
        have h3 : 3 ^ (j - 1 - i) ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hexp : syracuseExpSum i n ≤ S_max := by
          have h1 : syracuseExpSum i n ≤ syracuseExpSum m n :=
            (syracuseExpSum_strictMono_of_odd hodd).monotone (by omega)
          rw [← syracuseVals_sum_eq_expSum m n] at h1; omega
        exact Nat.mul_le_mul h3 (Nat.pow_le_pow_right (by norm_num) hexp)
    _ = j * (3 ^ j * 2 ^ S_max) := by simp
    _ ≤ m * (3 ^ j * 2 ^ S_max) := Nat.mul_le_mul_right _ hjm
    _ = m * 3 ^ j * 2 ^ S_max := by ring

/-- **Theorem 4.2 (`syrPeakRatio_Lp_bounded_of_lt_one`) — UNTRUNCATED Raw Subcritical `L^p` Moment
Boundedness (`0 < p < 1`) on the `2`-Adic Horizon `0 < c < 1 / (8 * log 2)`**:
without ANY cutoff `M`, there exists `C_p > 0` such that eventually in `X`:
`(1 / |oddIcc X|) * ∑ n ∈ oddIcc X, (syrPeakRatio ⌊c log X⌋₊ n) ^ p ≤ C_p`! -/
theorem syrPeakRatio_Lp_bounded_of_lt_one {p c : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hc0 : 0 < c) (hc_hi : c < 1 / (8 * Real.log 2)) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ᶠ X : ℕ in Filter.atTop,
      (1 / ((oddIcc X).card : ℝ)) *
        ∑ n ∈ oddIcc X, (syrPeakRatio ⌊c * Real.log (X : ℝ)⌋₊ n) ^ p ≤ C_p := by
  set r : ℝ := (2 : ℝ) ^ (p - 1)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hp1])
  set C_p : ℝ := (2 : ℝ) ^ p + (4 : ℝ) ^ p / (1 - r) + 1
  have hCp_pos : 0 < C_p := by
    have h1r : 0 < 1 - r := by linarith only [hr_lt1]
    dsimp only [C_p]; positivity
  refine ⟨C_p, hCp_pos, ?_⟩
  have hlogX_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hm_top : Filter.Tendsto (fun X : ℕ => ⌊c * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro M
    obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (hlogX_top.eventually_ge_atTop (((M : ℝ) + 1) / c))
    refine ⟨X₁, fun X hX => ?_⟩
    rw [Nat.le_floor_iff (by positivity)]
    have := (div_le_iff₀ hc0).mp (hX₁ X hX); linarith only [this]
  have h7c : 7 * c * Real.log 2 < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 8 * Real.log 2)).mp hc_hi
    nlinarith only [h1, hc0, log_two_pos_pm]
  set β : ℝ := 1 - 7 * c * Real.log 2
  have hβ_pos : 0 < β := by dsimp only [β]; linarith only [h7c]
  -- Two decaying error bounds: `(729 / 1024)^m → 0` and `(16 * (m + 1) + 4) * 2^(7 m + 1) / X → 0`:
  have hrho_zero : Filter.Tendsto (fun m : ℕ => (729 / 1024 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m_rho, hm_rho⟩ := Metric.tendsto_atTop.mp hrho_zero (1 / 4) (by norm_num)
  set L_req : ℝ := max 16 (2 * Real.log (2048 / β + 64) / β + 16)
  filter_upwards [Filter.eventually_ge_atTop 16, hm_top.eventually_ge_atTop (max m_rho 2),
    hlogX_top.eventually_ge_atTop L_req] with X hX16 hm_ge hL
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hL16 : 16 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hL
  have hL_pos : 0 < Real.log (X : ℝ) := by linarith only [hL16]
  have hD_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
    rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
  set m := ⌊c * Real.log (X : ℝ)⌋₊
  have hm1 : 1 ≤ m := by omega
  set S_max := 6 * m + 1
  -- Split `oddIcc X` into `Bad := {n | n < m * 2^S_max ∨ S_max ≤ (syracuseVals m n).sum}` and `Good := ¬ Bad`:
  set Bad : ℕ → Prop := fun n => n < m * 2 ^ S_max ∨ S_max ≤ (syracuseVals m n).sum
  -- 1. Key decay bound `(32 * (m + 1)) * 2^(7 * m + 1) / X ≤ 1 / 4`:
  have h2pow_decay : (32 * ((m + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (7 * m + 1) / (X : ℝ) ≤ 1 / 4 := by
    have hm_le : (m : ℝ) ≤ c * Real.log (X : ℝ) := Nat.floor_le (by positivity)
    have h7m_exp : (2 : ℝ) ^ (7 * m + 1) ≤ 2 * Real.exp ((7 * c * Real.log 2) * Real.log (X : ℝ)) := by
      rw [pow_succ, show (2 : ℝ) ^ (7 * m) = Real.exp (((7 * m : ℕ) : ℝ) * Real.log 2) by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
      have hexp : Real.exp (((7 * m : ℕ) : ℝ) * Real.log 2) ≤ Real.exp ((7 * c * Real.log 2) * Real.log (X : ℝ)) := by
        apply Real.exp_le_exp.mpr
        push_cast; nlinarith only [hm_le, log_two_pos_pm]
      linarith only [hexp]
    have hquot : (2 : ℝ) ^ (7 * m + 1) / (X : ℝ) ≤ 2 * Real.exp (-(β * Real.log (X : ℝ))) := by
      calc (2 : ℝ) ^ (7 * m + 1) / (X : ℝ)
          ≤ 2 * Real.exp ((7 * c * Real.log 2) * Real.log (X : ℝ)) / Real.exp (Real.log (X : ℝ)) := by
            rw [Real.exp_log hX_pos]; exact div_le_div_of_nonneg_right h7m_exp hX_pos.le
        _ = 2 * Real.exp ((7 * c * Real.log 2) * Real.log (X : ℝ) - Real.log (X : ℝ)) := by
            rw [mul_div_assoc, Real.exp_sub]
        _ = 2 * Real.exp (-(β * Real.log (X : ℝ))) := by congr 2; dsimp only [β]; ring
    have hL_ge_log : 2 * Real.log (2048 / β + 64) / β ≤ Real.log (X : ℝ) := by
      have hbase := le_trans (le_max_right _ _) hL
      linarith only [hbase]
    -- Use `exp(β L) = exp(β L / 2) * exp(β L / 2) ≥ (2048 / β + 64) * (β L / 2) ≥ 1024 * L ≥ 256 * (m + 1)`:
    have hexp_ge : 256 * ((m + 1 : ℕ) : ℝ) ≤ Real.exp (β * Real.log (X : ℝ)) := by
      have hhalf1 : 2048 / β + 64 ≤ Real.exp (β * Real.log (X : ℝ) / 2) := by
        have h1 : Real.log (2048 / β + 64) ≤ β * Real.log (X : ℝ) / 2 := by
          have := (div_le_iff₀ hβ_pos).mp hL_ge_log; linarith only [this]
        calc 2048 / β + 64 = Real.exp (Real.log (2048 / β + 64)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (β * Real.log (X : ℝ) / 2) := Real.exp_le_exp.mpr h1
      have hhalf2 : β * Real.log (X : ℝ) / 2 ≤ Real.exp (β * Real.log (X : ℝ) / 2) := by
        linarith only [Real.add_one_le_exp (β * Real.log (X : ℝ) / 2)]
      have hc_lt1 : c < 1 := by
        have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
          have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
            have hsq : Real.exp (1 / 2 : ℝ) ^ (2 : ℕ) < 2 ^ (2 : ℕ) := by
              rw [← Real.exp_nat_mul]; norm_num
              have h3 : Real.exp 1 < 4 := by
                have := Real.exp_one_lt_d9; linarith only [this]
              exact h3
            nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
          have hlg := Real.log_lt_log (Real.exp_pos _) h2
          rwa [Real.log_exp] at hlg
        have h8 : 1 < 8 * Real.log 2 := by linarith only [hlog2_gt]
        have := (lt_div_iff₀ (by positivity : 0 < 8 * Real.log 2)).mp hc_hi
        nlinarith only [this, h8, hc0]
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
        push_cast; nlinarith only [hm_le, hc_lt1, hL16]
      have hprod : 256 * ((m + 1 : ℕ) : ℝ) ≤ (2048 / β + 64) * (β * Real.log (X : ℝ) / 2) := by
        have h1 : (2048 / β + 64) * (β * Real.log (X : ℝ) / 2) = 1024 * Real.log (X : ℝ) + 32 * β * Real.log (X : ℝ) := by
          field_simp [hβ_pos.ne']; ring
        have hnn : 0 ≤ 32 * β * Real.log (X : ℝ) := by positivity
        linarith only [h1, hnn, hm1_le, hL16]
      rw [show β * Real.log (X : ℝ) = β * Real.log (X : ℝ) / 2 + β * Real.log (X : ℝ) / 2 by ring, Real.exp_add]
      exact le_trans hprod (mul_le_mul hhalf1 hhalf2 (by positivity) (by positivity))
    calc (32 * ((m + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (7 * m + 1) / (X : ℝ)
        = (32 * ((m + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (7 * m + 1) / (X : ℝ)) := by ring
      _ ≤ (32 * ((m + 1 : ℕ) : ℝ)) * (2 * Real.exp (-(β * Real.log (X : ℝ)))) :=
          mul_le_mul_of_nonneg_left hquot (by positivity)
      _ = (64 * ((m + 1 : ℕ) : ℝ)) / Real.exp (β * Real.log (X : ℝ)) := by
          rw [Real.exp_neg]; ring
      _ ≤ (64 * ((m + 1 : ℕ) : ℝ)) / (256 * ((m + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_ge
      _ = 1 / 4 := by field_simp [(Nat.cast_pos.mpr (by omega : 0 < m + 1)).ne']; ring
  -- 2. Bound `probOddIcc X Bad * (2^m)^p`:
  have hbad_prob : probOddIcc X Bad ≤
      2 * (m : ℝ) * (2 : ℝ) ^ S_max / (X : ℝ) +
      (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ S_max + 4 * (2 : ℝ) ^ S_max / (X : ℝ) := by
    have hu := probOddIcc_union_pm (X := X) (P := Bad) (Q := fun n => n < m * 2 ^ S_max)
      (R := fun n => S_max ≤ (syracuseVals m n).sum) (fun _ _ h => h)
    have hsm : probOddIcc X (fun n => n < m * 2 ^ S_max) ≤ 2 * (m : ℝ) * (2 : ℝ) ^ S_max / (X : ℝ) := by
      unfold probOddIcc
      have hsub : (@Finset.filter ℕ (fun n => n < m * 2 ^ S_max) (fun _ => Classical.propDecidable _) (oddIcc X)) ⊆
          Finset.range (m * 2 ^ S_max) := by
        intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; exact hn.2
      have hcard : (((@Finset.filter ℕ (fun n => n < m * 2 ^ S_max) (fun _ => Classical.propDecidable _) (oddIcc X)).card) : ℝ) ≤
          (m : ℝ) * (2 : ℝ) ^ S_max := by
        have hnat : ((@Finset.filter ℕ (fun n => n < m * 2 ^ S_max) (fun _ => Classical.propDecidable _) (oddIcc X)).card) ≤
            m * 2 ^ S_max := le_trans (Finset.card_le_card hsub) (by simp)
        exact_mod_cast hnat
      have hden : (X : ℝ) / 2 ≤ ((oddIcc X).card : ℝ) := by
        rw [oddIcc_card_eq]
        have h1 : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show X ≤ 2 * ((X + 1) / 2) by omega)
        linarith only [h1]
      calc (((@Finset.filter ℕ (fun n => n < m * 2 ^ S_max) (fun _ => Classical.propDecidable _) (oddIcc X)).card) : ℝ) /
            ((oddIcc X).card : ℝ)
          ≤ ((m : ℝ) * (2 : ℝ) ^ S_max) / ((X : ℝ) / 2) :=
            div_le_div₀ (by positivity) hcard (by positivity) hden
        _ = 2 * (m : ℝ) * (2 : ℝ) ^ S_max / (X : ℝ) := by field_simp [hX_pos.ne']
    have htail : probOddIcc X (fun n => S_max ≤ (syracuseVals m n).sum) ≤
        (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ S_max + 4 * (2 : ℝ) ^ S_max / (X : ℝ) := by
      have htr := (abs_le.mp (probOddIcc_trunc_tuple_abs_sub_le hm1 S_max hX1 (fun _ => True))).1
      have hlaw_T : syrTupleLawTrunc m (fun _ => True) S_max = ∑ S ∈ Finset.range S_max, syrSumProb m S := by
        unfold syrTupleLawTrunc; simp only [show m ≠ 0 by omega, ↓reduceIte, and_true]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [syrSumProb_eq_trunc hm1 le_rfl]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [geomTupleWeight_eq_pow_sum, (Finset.mem_filter.mp hu).2]
      rw [hlaw_T] at htr
      have hsum1 : probOddIcc X (fun N => (syracuseVals m N).sum < S_max ∧ True) +
          probOddIcc X (fun N => S_max ≤ (syracuseVals m N).sum) = 1 := by
        unfold probOddIcc; rw [← add_div, ← Nat.cast_add, div_eq_one_iff_eq hD_pos.ne']
        norm_cast
        have h1 := Finset.card_filter_add_card_filter_not (s := oddIcc X) (fun N => (syracuseVals m N).sum < S_max)
        have hflt1 : (@Finset.filter ℕ (fun N => (syracuseVals m N).sum < S_max ∧ True) (fun _ => Classical.propDecidable _) (oddIcc X)) =
            (oddIcc X).filter (fun N => (syracuseVals m N).sum < S_max) := by ext N; simp
        have hflt2 : (@Finset.filter ℕ (fun N => S_max ≤ (syracuseVals m N).sum) (fun _ => Classical.propDecidable _) (oddIcc X)) =
            (oddIcc X).filter (fun N => ¬ (syracuseVals m N).sum < S_max) := by ext N; simp
        rw [hflt1, hflt2]; exact h1
      have h43 := one_sub_sum_syrSumProb_le_four_thirds hm1 (6 * m)
      linarith only [htr, hsum1, h43]
    linarith only [hu, hsm, htail]
  have hbad_contrib : probOddIcc X Bad * (2 : ℝ) ^ m ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hbad_prob (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
    have hterm1 : (2 * (m : ℝ) * (2 : ℝ) ^ S_max / (X : ℝ) + 4 * (2 : ℝ) ^ S_max / (X : ℝ)) * (2 : ℝ) ^ m ≤ 1 / 4 := by
      have hpow : (2 : ℝ) ^ S_max * (2 : ℝ) ^ m = (2 : ℝ) ^ (7 * m + 1) := by
        dsimp only [S_max]; rw [← pow_add]; congr 1; omega
      have hrew : (2 * (m : ℝ) * (2 : ℝ) ^ S_max / (X : ℝ) + 4 * (2 : ℝ) ^ S_max / (X : ℝ)) * (2 : ℝ) ^ m =
          (2 * (m : ℝ) + 4) * (2 : ℝ) ^ (7 * m + 1) / (X : ℝ) := by
        rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc (2 * (m : ℝ)), mul_assoc (4 : ℝ), hpow]; ring
      rw [hrew]
      have hcoef : 2 * (m : ℝ) + 4 ≤ 32 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) m]
      exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) hX_pos.le) h2pow_decay
    have hterm2 : (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ S_max * (2 : ℝ) ^ m ≤ 1 / 4 := by
      have hstep : (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ S_max * (2 : ℝ) ^ m ≤ (729 / 1024 : ℝ) ^ m := by
        dsimp only [S_max]; rw [pow_succ, pow_mul]
        have hrew : (2 : ℝ) ^ m * (((3 / 4 : ℝ) ^ 6) ^ m * (3 / 4 : ℝ)) * (2 : ℝ) ^ m =
            (3 / 4 : ℝ) * (4 * (3 / 4 : ℝ) ^ 6) ^ m := by
          rw [mul_pow, show (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← mul_pow]; norm_num]; ring
        rw [hrew, show (4 : ℝ) * (3 / 4 : ℝ) ^ 6 = 729 / 1024 by norm_num]
        nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 729 / 1024) m]
      have hd := hm_rho m (le_trans (le_max_left _ _) hm_ge)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      linarith only [hstep, hd]
    linarith only [hmul, hterm1, hterm2]
  -- 3. Pointwise bound on ALL `n ∈ oddIcc X`:
  have hpt : ∀ n ∈ oddIcc X,
      (syrPeakRatio m n) ^ p ≤
        (if Bad n then (2 : ℝ) ^ m else 0) +
        (2 : ℝ) ^ p + ∑ k ∈ Finset.range (m + 1),
          (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) *
            (if (syracuseVals m n).sum < S_max ∧ ∃ j ≤ m, (2 : ℝ) ^ k ≤ syrMart j (syracuseVals m n) then (1 : ℝ) else 0) := by
    intro n hn
    have hodd : Odd n := (Finset.mem_filter.mp hn).2
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hnn : 0 ≤ syrPeakRatio m n := le_trans zero_le_one (syrPeakRatio_ge_one m hn1)
    have h2mp : (syrPeakRatio m n) ^ p ≤ (2 : ℝ) ^ m := by
      have h1 : (syrPeakRatio m n) ^ p ≤ ((2 : ℝ) ^ m) ^ p :=
        Real.rpow_le_rpow hnn (syrPeakRatio_le_pow_two hodd m) hp0.le
      have h2 : ((2 : ℝ) ^ m) ^ p ≤ (2 : ℝ) ^ m := by
        have h : ((2 : ℝ) ^ m) ^ p ≤ ((2 : ℝ) ^ m) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hp1.le
        rwa [Real.rpow_one] at h
      exact le_trans h1 h2
    by_cases hb : Bad n
    · simp only [hb, ↓reduceIte]
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
          (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) *
            (if (syracuseVals m n).sum < S_max ∧ ∃ j ≤ m, (2 : ℝ) ^ k ≤ syrMart j (syracuseVals m n) then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      linarith only [h2mp, hsum_nn, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]
    · simp only [hb, ↓reduceIte, zero_add]
      have hgood : m * 2 ^ S_max ≤ n ∧ (syracuseVals m n).sum < S_max := by
        dsimp only [Bad] at hb; push Not at hb; exact hb
      have hmin_eq : min (syrPeakRatio m n) ((2 : ℝ) ^ (m + 1)) = syrPeakRatio m n := by
        refine min_eq_left (le_trans (syrPeakRatio_le_pow_two hodd m) (pow_le_pow_right₀ (by norm_num) (by omega)))
      have hlc := min_rpow_le_dyadic_layer_cake hnn hp0 (show 1 ≤ m + 1 by omega)
      rw [hmin_eq] at hlc
      refine le_trans hlc (add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_))
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        refine ⟨hgood.2, ?_⟩
        obtain ⟨j, hj, hRj⟩ := (le_syrPeakRatio_iff m hn1 _).mp h1
        refine ⟨j, hj, ?_⟩
        -- Since `m * 2^S_max ≤ n`, `syracuseIter j n ≤ 2 * syrMart j (syracuseVals m n) * n`:
        have haff := syracuse_affine j n
        have hnum := syracuseNum_le_mul_pow hj hodd hgood.2
        have hnat : 2 ^ syracuseExpSum j n * syracuseIter j n ≤ 2 * (3 ^ j * n) := by
          have h1' : m * 3 ^ j * 2 ^ S_max ≤ 3 ^ j * n := by
            have := Nat.mul_le_mul_left (3 ^ j) hgood.1; linarith only [this, show m * 3 ^ j * 2 ^ S_max = 3 ^ j * (m * 2 ^ S_max) by ring]
          omega
        have hR' : (2 : ℝ) ^ syracuseExpSum j n * (syracuseIter j n : ℝ) ≤ 2 * ((3 : ℝ) ^ j * (n : ℝ)) := by
          exact_mod_cast hnat
        have hmart_ub : (syracuseIter j n : ℝ) ≤ 2 * syrMart j (syracuseVals m n) * (n : ℝ) := by
          unfold syrMart; rw [syracuseVals_take_eq hj, syracuseVals_sum_eq_expSum]
          have hdiv : (syracuseIter j n : ℝ) ≤ (2 * ((3 : ℝ) ^ j * (n : ℝ))) / (2 : ℝ) ^ syracuseExpSum j n :=
            (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ syracuseExpSum j n)).mpr
              (by linarith only [hR'])
          linarith only [hdiv, show 2 * ((3 : ℝ) ^ j * (n : ℝ)) / (2 : ℝ) ^ syracuseExpSum j n =
            2 * ((3 : ℝ) ^ j / (2 : ℝ) ^ syracuseExpSum j n) * (n : ℝ) by ring]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        rw [pow_succ] at hRj
        nlinarith only [hRj, hmart_ub, hn_pos]
      · norm_num
      · exact le_rfl
  -- 4. Average over `oddIcc X` and bound every `k ∈ Finset.range (m + 1)` via `probOddIcc_trunc_tuple_abs_sub_le`:
  have havg : (1 / ((oddIcc X).card : ℝ)) * ∑ n ∈ oddIcc X, (syrPeakRatio m n) ^ p ≤
      probOddIcc X Bad * (2 : ℝ) ^ m + (2 : ℝ) ^ p +
      ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) *
        probOddIcc X (fun n => (syracuseVals m n).sum < S_max ∧ ∃ j ≤ m, (2 : ℝ) ^ k ≤ syrMart j (syracuseVals m n)) := by
    calc (1 / ((oddIcc X).card : ℝ)) * ∑ n ∈ oddIcc X, (syrPeakRatio m n) ^ p
        ≤ (1 / ((oddIcc X).card : ℝ)) * ∑ n ∈ oddIcc X, ((if Bad n then (2 : ℝ) ^ m else 0) + (2 : ℝ) ^ p +
            ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) *
              (if (syracuseVals m n).sum < S_max ∧ ∃ j ≤ m, (2 : ℝ) ^ k ≤ syrMart j (syracuseVals m n) then (1 : ℝ) else 0)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = probOddIcc X Bad * (2 : ℝ) ^ m + (2 : ℝ) ^ p +
            ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) *
              probOddIcc X (fun n => (syracuseVals m n).sum < S_max ∧ ∃ j ≤ m, (2 : ℝ) ^ k ≤ syrMart j (syracuseVals m n)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              Finset.sum_comm, mul_add, mul_add]
          congr 1
          · congr 1
            · rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
              unfold probOddIcc
              have hfeq : (((oddIcc X).filter Bad).card : ℝ) =
                  ((@Finset.filter ℕ Bad (fun _ => Classical.propDecidable _) (oddIcc X)).card : ℝ) := by
                congr 2; ext n; simp
              rw [hfeq]; ring
            · field_simp [hD_pos.ne']
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum, Finset.sum_boole]
            unfold probOddIcc
            have hfeq : (((oddIcc X).filter (fun n => (syracuseVals m n).sum < S_max ∧
                  ∃ j ≤ m, (2 : ℝ) ^ k ≤ syrMart j (syracuseVals m n))).card : ℝ) =
                ((@Finset.filter ℕ (fun n => (syracuseVals m n).sum < S_max ∧
                  ∃ j ≤ m, (2 : ℝ) ^ k ≤ syrMart j (syracuseVals m n)) (fun _ => Classical.propDecidable _) (oddIcc X)).card : ℝ) := by
              congr 2; ext n; simp
            rw [hfeq]; ring
  have hsum_bd : ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) *
        probOddIcc X (fun n => (syracuseVals m n).sum < S_max ∧ ∃ j ≤ m, (2 : ℝ) ^ k ≤ syrMart j (syracuseVals m n)) ≤
      (4 : ℝ) ^ p / (1 - r) + 1 / 2 := by
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) *
          probOddIcc X (fun n => (syracuseVals m n).sum < S_max ∧ ∃ j ≤ m, (2 : ℝ) ^ k ≤ syrMart j (syracuseVals m n)) ≤
        (4 : ℝ) ^ p * r ^ k + (16 * (2 : ℝ) ^ (7 * m + 1) / (X : ℝ)) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have htr := (abs_le.mp (probOddIcc_trunc_tuple_abs_sub_le hm1 S_max hX1
        (fun u => ∃ j ≤ m, (2 : ℝ) ^ k ≤ syrMart j u))).2
      have hle_law : syrTupleLawTrunc m (fun u => ∃ j ≤ m, (2 : ℝ) ^ k ≤ syrMart j u) S_max ≤ 1 / (2 : ℝ) ^ k :=
        le_trans (syrTupleLawTrunc_le_syrTupleLaw_mart m _ S_max)
          (syrTupleLaw_peak_le_inv m (pow_pos (by norm_num) k))
      have hprob_le : probOddIcc X (fun n => (syracuseVals m n).sum < S_max ∧
            ∃ j ≤ m, (2 : ℝ) ^ k ≤ syrMart j (syracuseVals m n)) ≤
          1 / (2 : ℝ) ^ k + 4 * (2 : ℝ) ^ S_max / (X : ℝ) := by linarith only [htr, hle_law]
      have hmul := mul_le_mul_of_nonneg_left hprob_le
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p * ((k + 2 : ℕ) : ℝ)))
      have hmain_k : (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) * (1 / (2 : ℝ) ^ k) = (4 : ℝ) ^ p * r ^ k := by
        have h4p : (4 : ℝ) ^ p = (2 : ℝ) ^ (2 * p) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hrk : r ^ k = (2 : ℝ) ^ ((p - 1) * (k : ℝ)) := by
          dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
        rw [h4p, hrk, h2k, one_div, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      have herr_k : (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) * (4 * (2 : ℝ) ^ S_max / (X : ℝ)) ≤
          16 * (2 : ℝ) ^ (7 * m + 1) / (X : ℝ) := by
        have h2pk : (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) ≤ 4 * (2 : ℝ) ^ m := by
          have hexp : p * ((k + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
            have h1 : ((k + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show k + 2 ≤ m + 2 by omega)
            nlinarith only [hp1, h1]
          calc (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ ((m + 2 : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
            _ = (2 : ℝ) ^ (m + 2) := Real.rpow_natCast 2 (m + 2)
            _ = 4 * (2 : ℝ) ^ m := by rw [pow_add]; ring
        have hpow : (2 : ℝ) ^ m * (2 : ℝ) ^ S_max = (2 : ℝ) ^ (7 * m + 1) := by
          dsimp only [S_max]; rw [← pow_add]; congr 1; omega
        calc (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) * (4 * (2 : ℝ) ^ S_max / (X : ℝ))
            ≤ (4 * (2 : ℝ) ^ m) * (4 * (2 : ℝ) ^ S_max / (X : ℝ)) :=
              mul_le_mul_of_nonneg_right h2pk (by positivity)
          _ = 16 * ((2 : ℝ) ^ m * (2 : ℝ) ^ S_max) / (X : ℝ) := by ring
          _ = 16 * (2 : ℝ) ^ (7 * m + 1) / (X : ℝ) := by rw [hpow]
      rw [mul_add, hmain_k] at hmul
      linarith only [hmul, herr_k]
    calc ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) *
          probOddIcc X (fun n => (syracuseVals m n).sum < S_max ∧ ∃ j ≤ m, (2 : ℝ) ^ k ≤ syrMart j (syracuseVals m n))
        ≤ ∑ k ∈ Finset.range (m + 1), ((4 : ℝ) ^ p * r ^ k + 16 * (2 : ℝ) ^ (7 * m + 1) / (X : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (4 : ℝ) ^ p * (∑ k ∈ Finset.range (m + 1), r ^ k) +
            ((m + 1 : ℕ) : ℝ) * (16 * (2 : ℝ) ^ (7 * m + 1) / (X : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (4 : ℝ) ^ p / (1 - r) + 1 / 2 := by
          have hgeo : ∑ k ∈ Finset.range (m + 1), r ^ k ≤ 1 / (1 - r) := by
            rw [geom_sum_eq hr_lt1.ne]
            have hneg : (r ^ (m + 1) - 1) / (r - 1) = (1 - r ^ (m + 1)) / (1 - r) := by
              have hne1 : r - 1 ≠ 0 := by linarith only [hr_lt1]
              have hne2 : 1 - r ≠ 0 := by linarith only [hr_lt1]
              field_simp [hne1, hne2]; ring
            rw [hneg]
            exact div_le_div_of_nonneg_right (by linarith only [pow_nonneg hr_pos.le (m + 1)]) (by linarith only [hr_lt1])
          have hmul := mul_le_mul_of_nonneg_left hgeo (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) p)
          have herr2 : ((m + 1 : ℕ) : ℝ) * (16 * (2 : ℝ) ^ (7 * m + 1) / (X : ℝ)) ≤ 1 / 2 := by
            have hrew : ((m + 1 : ℕ) : ℝ) * (16 * (2 : ℝ) ^ (7 * m + 1) / (X : ℝ)) =
                (1 / 2 : ℝ) * ((32 * ((m + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (7 * m + 1) / (X : ℝ)) := by ring
            linarith only [hrew, h2pow_decay]
          linarith only [hmul, herr2, show (4 : ℝ) ^ p * (1 / (1 - r)) = (4 : ℝ) ^ p / (1 - r) by ring]
  linarith only [havg, hbad_contrib, hsum_bd]

/-- Elementary pointwise dyadic telescoping lower bound: for EVERY `x ≥ 0` and EVERY `K ≥ 1`,
`∑ r ∈ Finset.Icc a (a + K - 1), (2 : ℝ)^(r - 1) * (if (2 : ℝ)^r ≤ x then 1 else 0) ≤ x`! -/
private theorem dyadic_sum_indicators_le {x : ℝ} (hx : 0 ≤ x) {a K : ℕ} (ha : 1 ≤ a) :
    ∑ r ∈ Finset.Icc a (a + K), (2 : ℝ) ^ (r - 1) * (if (2 : ℝ) ^ r ≤ x then (1 : ℝ) else 0) ≤ x := by
  by_cases hex : ∃ r ∈ Finset.Icc a (a + K), (2 : ℝ) ^ r ≤ x
  · set S := (Finset.Icc a (a + K)).filter (fun r => (2 : ℝ) ^ r ≤ x)
    have hSne : S.Nonempty := by rcases hex with ⟨r, hr, hrx⟩; exact ⟨r, Finset.mem_filter.mpr ⟨hr, hrx⟩⟩
    set r₀ := S.max' hSne
    have hr₀_mem : r₀ ∈ S := Finset.max'_mem S hSne
    have hr₀_le_x : (2 : ℝ) ^ r₀ ≤ x := (Finset.mem_filter.mp hr₀_mem).2
    have hsum_eq : ∑ r ∈ Finset.Icc a (a + K), (2 : ℝ) ^ (r - 1) * (if (2 : ℝ) ^ r ≤ x then (1 : ℝ) else 0) =
        ∑ r ∈ S, (2 : ℝ) ^ (r - 1) := by
      have h1 : ∑ r ∈ Finset.Icc a (a + K), (2 : ℝ) ^ (r - 1) * (if (2 : ℝ) ^ r ≤ x then (1 : ℝ) else 0) =
          ∑ r ∈ Finset.Icc a (a + K), (if (2 : ℝ) ^ r ≤ x then (2 : ℝ) ^ (r - 1) else 0) :=
        Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      rw [h1, ← Finset.sum_filter]
    rw [hsum_eq]
    have hsub : S ⊆ Finset.Icc 1 r₀ := by
      intro r hr
      have h1 : a ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      have h2 : r ≤ r₀ := Finset.le_max' S r hr
      exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have hgeo : ∑ r ∈ Finset.Icc 1 r₀, (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r₀ - 1 := by
      have hbij : ∑ r ∈ Finset.Icc 1 r₀, (2 : ℝ) ^ (r - 1) = ∑ k ∈ Finset.range r₀, (2 : ℝ) ^ k := by
        refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hr; omega
        · intro r₁ hr₁ r₂ hr₂ h; have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega
        · intro k hk; refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hbij, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
    calc ∑ r ∈ S, (2 : ℝ) ^ (r - 1)
        ≤ ∑ r ∈ Finset.Icc 1 r₀, (2 : ℝ) ^ (r - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (2 : ℝ) ^ r₀ - 1 := hgeo
      _ ≤ x := by linarith only [hr₀_le_x]
  · push Not at hex
    have hzero : ∑ r ∈ Finset.Icc a (a + K), (2 : ℝ) ^ (r - 1) * (if (2 : ℝ) ^ r ≤ x then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr => by simp only [not_le.mpr (hex r hr), ↓reduceIte, mul_zero]
    linarith only [hzero, hx]

/-- **Theorem 4.3 (`syrPeakRatio_mean_tendsto_atTop`) — Exact Harmonic Divergence for ALL `p ≥ 1`
(Syracuse `4.82×` Past Terras)**:
for EVERY `p ≥ 1` and EVERY `0 < c < 1 / log(4/3)`,
`(1 / |oddIcc X|) * ∑ n ∈ oddIcc X, (syrPeakRatio ⌊c log X⌋₊ n) ^ p → +∞` as `X → ∞`! -/
theorem syrPeakRatio_mean_tendsto_atTop {p c : ℝ} (hp : 1 ≤ p)
    (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ)) :
    Filter.Tendsto (fun X : ℕ =>
      (1 / ((oddIcc X).card : ℝ)) *
        ∑ n ∈ oddIcc X, (syrPeakRatio ⌊c * Real.log (X : ℝ)⌋₊ n) ^ p)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  set K : ℕ := ⌈4 * max B 1⌉₊ + 1
  have hsh : ∀ r : Fin (K + 1), ∃ X₀ : ℕ, ∀ X ≥ X₀,
      1 / (2 * (2 : ℝ) ^ (r.val + 1)) ≤
        probOddIcc X (fun n => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, (2 : ℝ) ^ (r.val + 1) * (n : ℝ) ≤ (syracuseIter j n : ℝ)) := by
    intro r
    have hR : (1 : ℝ) < (2 : ℝ) ^ (r.val + 1) := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (r.val + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (r.val + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [this]
    have hε : 0 < 1 / (6 * (2 : ℝ) ^ (r.val + 1)) := by positivity
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (syracuse_peak_pareto_sandwich_odd_Icc hc0 hc_hi hR hε)
    refine ⟨X₀, fun X hX => ?_⟩
    have h1 := (hX₀ X hX).1
    have hrew : 2 / (3 * (2 : ℝ) ^ (r.val + 1)) - 1 / (6 * (2 : ℝ) ^ (r.val + 1)) = 1 / (2 * (2 : ℝ) ^ (r.val + 1)) := by
      field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) _).ne']; ring
    linarith only [h1, hrew]
  choose X_fn hX_fn using hsh
  refine ⟨max ((Finset.univ : Finset (Fin (K + 1))).sup X_fn) 2, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hD_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
    rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
  set mX := ⌊c * Real.log (X : ℝ)⌋₊
  have hpt : ∀ n ∈ oddIcc X,
      ∑ r ∈ Finset.Icc 1 (1 + K), (2 : ℝ) ^ (r - 1) * (if (2 : ℝ) ^ r ≤ syrPeakRatio mX n then (1 : ℝ) else 0) ≤
        (syrPeakRatio mX n) ^ p := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hge1 : 1 ≤ syrPeakRatio mX n := syrPeakRatio_ge_one mX hn1
    have hp_ge : syrPeakRatio mX n ≤ (syrPeakRatio mX n) ^ p := by
      calc syrPeakRatio mX n = (syrPeakRatio mX n) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (syrPeakRatio mX n) ^ p := Real.rpow_le_rpow_of_exponent_le hge1 hp
    exact le_trans (dyadic_sum_indicators_le (le_trans zero_le_one hge1) le_rfl) hp_ge
  have havg : ∑ r ∈ Finset.Icc 1 (1 + K), (2 : ℝ) ^ (r - 1) *
        probOddIcc X (fun n => (2 : ℝ) ^ r ≤ syrPeakRatio mX n) ≤
      (1 / ((oddIcc X).card : ℝ)) * ∑ n ∈ oddIcc X, (syrPeakRatio mX n) ^ p := by
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity : (0 : ℝ) ≤ 1 / ((oddIcc X).card : ℝ))
    refine le_trans ?_ hsum
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => le_of_eq ?_
    rw [← Finset.mul_sum, Finset.sum_boole]
    unfold probOddIcc
    have hfeq : (((oddIcc X).filter (fun n => (2 : ℝ) ^ r ≤ syrPeakRatio mX n)).card : ℝ) =
        ((@Finset.filter ℕ (fun n => (2 : ℝ) ^ r ≤ syrPeakRatio mX n) (fun _ => Classical.propDecidable _) (oddIcc X)).card : ℝ) := rfl
    rw [hfeq]; ring
  have hterm : ∀ r ∈ Finset.Icc 1 (1 + K),
      (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (r - 1) * probOddIcc X (fun n => (2 : ℝ) ^ r ≤ syrPeakRatio mX n) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrK : r - 1 < K + 1 := by have := (Finset.mem_Icc.mp hr).2; omega
    have hXr : X_fn ⟨r - 1, hrK⟩ ≤ X :=
      le_trans (le_trans (Finset.le_sup (f := X_fn) (Finset.mem_univ (⟨r - 1, hrK⟩ : Fin (K + 1)))) (le_max_left _ _)) hX
    have hprob_eq : probOddIcc X (fun n => (2 : ℝ) ^ r ≤ syrPeakRatio mX n) =
        probOddIcc X (fun n => ∃ j ≤ mX, (2 : ℝ) ^ r * (n : ℝ) ≤ (syracuseIter j n : ℝ)) :=
      probOddIcc_congr X fun n hn => le_syrPeakRatio_iff mX (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1 _
    rw [hprob_eq]
    have hpar := hX_fn ⟨r - 1, hrK⟩ X hXr
    have hr_eq : (r - 1) + 1 = r := by omega
    rw [hr_eq] at hpar
    have hmul := mul_le_mul_of_nonneg_left hpar (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (r - 1))
    have hrew : (2 : ℝ) ^ (r - 1) * (1 / (2 * (2 : ℝ) ^ r)) = 1 / 4 := by
      have h2r : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by conv_lhs => rw [← hr_eq, pow_succ']
      rw [h2r]; field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) (r - 1)).ne']; ring
    linarith only [hmul, hrew]
  have htot : ((K + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ≤
      ∑ r ∈ Finset.Icc 1 (1 + K), (2 : ℝ) ^ (r - 1) * probOddIcc X (fun n => (2 : ℝ) ^ r ≤ syrPeakRatio mX n) := by
    calc ((K + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) = ∑ _r ∈ Finset.Icc 1 (1 + K), (1 / 4 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2; omega
      _ ≤ ∑ r ∈ Finset.Icc 1 (1 + K), (2 : ℝ) ^ (r - 1) * probOddIcc X (fun n => (2 : ℝ) ^ r ≤ syrPeakRatio mX n) :=
          Finset.sum_le_sum hterm
  have hB_le : B ≤ ((K + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) := by
    have h1 : 4 * max B 1 ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; linarith only [Nat.le_ceil (4 * max B 1)]
    have h2 : B ≤ max B 1 := le_max_left B 1
    push_cast; linarith only [h1, h2]
  linarith only [hB_le, htot, havg]

/-- **Theorem 4.4 (`collatzPeakRatio_mean_tendsto_atTop`) — Exact Harmonic Divergence for ALL `p ≥ 1`
(Standard Collatz `collatzIter` on ALL `[1, X]`)**:
for EVERY `p ≥ 1` and EVERY `0 < c_C < 3 / log(4/3)`,
`(1 / X) * ∑ n ∈ Finset.Icc 1 X, (collatzPeakRatio ⌊c_C log X⌋₊ n) ^ p → +∞` as `X → ∞`! -/
theorem collatzPeakRatio_mean_tendsto_atTop {p c_C : ℝ} (hp : 1 ≤ p)
    (hc0 : 0 < c_C) (hc_hi : c_C < 3 / Real.log (4 / 3 : ℝ)) :
    Filter.Tendsto (fun X : ℕ =>
      (1 / (X : ℝ)) *
        ∑ n ∈ Finset.Icc 1 X, (collatzPeakRatio ⌊c_C * Real.log (X : ℝ)⌋₊ n) ^ p)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  set K : ℕ := ⌈2 * max B 1⌉₊ + 1
  have hsh : ∀ r : Fin (K + 1), ∃ X₀ : ℕ, ∀ X ≥ X₀,
      1 / (2 : ℝ) ^ (r.val + 2) ≤
        probIcc X (fun n => ∃ k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, (2 : ℝ) ^ (r.val + 2) * (n : ℝ) ≤ (collatzIter k n : ℝ)) := by
    intro r
    have hR : (3 : ℝ) < (2 : ℝ) ^ (r.val + 2) := by
      have : (4 : ℝ) ≤ (2 : ℝ) ^ (r.val + 2) := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (r.val + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [this]
    have hε : 0 < 1 / (3 * (2 : ℝ) ^ (r.val + 2)) := by positivity
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (standard_collatz_peak_pareto_Icc hc0 hc_hi hR hε)
    refine ⟨X₀, fun X hX => ?_⟩
    have h1 := (hX₀ X hX).1
    have hrew : 4 / (3 * (2 : ℝ) ^ (r.val + 2)) - 1 / (3 * (2 : ℝ) ^ (r.val + 2)) = 1 / (2 : ℝ) ^ (r.val + 2) := by
      field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) _).ne']; ring
    linarith only [h1, hrew]
  choose X_fn hX_fn using hsh
  refine ⟨max ((Finset.univ : Finset (Fin (K + 1))).sup X_fn) 2, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  set mX := ⌊c_C * Real.log (X : ℝ)⌋₊
  have hpt : ∀ n ∈ Finset.Icc 1 X,
      ∑ r ∈ Finset.Icc 2 (2 + K), (2 : ℝ) ^ (r - 1) * (if (2 : ℝ) ^ r ≤ collatzPeakRatio mX n then (1 : ℝ) else 0) ≤
        (collatzPeakRatio mX n) ^ p := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hge1 : 1 ≤ collatzPeakRatio mX n := collatzPeakRatio_ge_one mX hn1
    have hp_ge : collatzPeakRatio mX n ≤ (collatzPeakRatio mX n) ^ p := by
      calc collatzPeakRatio mX n = (collatzPeakRatio mX n) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (collatzPeakRatio mX n) ^ p := Real.rpow_le_rpow_of_exponent_le hge1 hp
    exact le_trans (dyadic_sum_indicators_le (le_trans zero_le_one hge1) (by omega)) hp_ge
  have havg : ∑ r ∈ Finset.Icc 2 (2 + K), (2 : ℝ) ^ (r - 1) *
        probIcc X (fun n => (2 : ℝ) ^ r ≤ collatzPeakRatio mX n) ≤
      (1 / (X : ℝ)) * ∑ n ∈ Finset.Icc 1 X, (collatzPeakRatio mX n) ^ p := by
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity : (0 : ℝ) ≤ 1 / (X : ℝ))
    refine le_trans ?_ hsum
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => le_of_eq ?_
    rw [← Finset.mul_sum, Finset.sum_boole]
    unfold probIcc
    have hfeq : (((Finset.Icc 1 X).filter (fun n => (2 : ℝ) ^ r ≤ collatzPeakRatio mX n)).card : ℝ) =
        ((@Finset.filter ℕ (fun n => (2 : ℝ) ^ r ≤ collatzPeakRatio mX n) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)).card : ℝ) := rfl
    rw [hfeq]; ring
  have hterm : ∀ r ∈ Finset.Icc 2 (2 + K),
      (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (r - 1) * probIcc X (fun n => (2 : ℝ) ^ r ≤ collatzPeakRatio mX n) := by
    intro r hr
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrK : r - 2 < K + 1 := by have := (Finset.mem_Icc.mp hr).2; omega
    have hXr : X_fn ⟨r - 2, hrK⟩ ≤ X :=
      le_trans (le_trans (Finset.le_sup (f := X_fn) (Finset.mem_univ (⟨r - 2, hrK⟩ : Fin (K + 1)))) (le_max_left _ _)) hX
    have hprob_eq : probIcc X (fun n => (2 : ℝ) ^ r ≤ collatzPeakRatio mX n) =
        probIcc X (fun n => ∃ k ≤ mX, (2 : ℝ) ^ r * (n : ℝ) ≤ (collatzIter k n : ℝ)) := by
      unfold probIcc
      congr 3; ext n; simp only [Finset.mem_filter]
      exact and_congr_right fun hn => le_collatzPeakRatio_iff mX (Finset.mem_Icc.mp hn).1 _
    rw [hprob_eq]
    have hpar := hX_fn ⟨r - 2, hrK⟩ X hXr
    have hr_eq : (r - 2) + 2 = r := by omega
    rw [hr_eq] at hpar
    have hmul := mul_le_mul_of_nonneg_left hpar (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (r - 1))
    have hrew : (2 : ℝ) ^ (r - 1) * (1 / (2 : ℝ) ^ r) = 1 / 2 := by
      have h2r : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      rw [h2r]; field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) (r - 1)).ne']
    linarith only [hmul, hrew]
  have htot : ((K + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤
      ∑ r ∈ Finset.Icc 2 (2 + K), (2 : ℝ) ^ (r - 1) * probIcc X (fun n => (2 : ℝ) ^ r ≤ collatzPeakRatio mX n) := by
    calc ((K + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) = ∑ _r ∈ Finset.Icc 2 (2 + K), (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2; omega
      _ ≤ ∑ r ∈ Finset.Icc 2 (2 + K), (2 : ℝ) ^ (r - 1) * probIcc X (fun n => (2 : ℝ) ^ r ≤ collatzPeakRatio mX n) :=
          Finset.sum_le_sum hterm
  have hB_le : B ≤ ((K + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
    have h1 : 2 * max B 1 ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; linarith only [Nat.le_ceil (2 * max B 1)]
    have h2 : B ≤ max B 1 := le_max_left B 1
    push_cast; linarith only [h1, h2]
  linarith only [hB_le, htot, havg]

end PeakMomentPhaseTransition

/-!
## §5. `HasNatDensityOne` Sharp Maximal Excursion Threshold
-/

section HasNatDensityOneMaximalExcursion

/-- **Theorem 5.1 (`collatz_peak_sublinear_natDensityOne`) — Sharp `HasNatDensityOne` Maximal
Excursion Threshold for Standard Collatz `collatzIter`**:
for EVERY `0 < c_C < 3 / log(4/3)` and EVERY diverging threshold `g : ℕ → ℝ` (`g(n) → +∞`),
the set of natural numbers `n` satisfying `∀ k ≤ ⌊c_C * log n⌋₊, collatzIter k n ≤ g(n) * n`
has natural density `1` (`HasNatDensityOne`) — sharp against `standard_collatz_peak_pareto_Icc`
which proves that ANY constant threshold `g(n) = R` fails with asymptotic density `∈ [4/(3R), 2/R]`! -/
theorem collatz_peak_sublinear_natDensityOne {c_C : ℝ} (hc0 : 0 < c_C) (hc_hi : c_C < 3 / Real.log (4 / 3 : ℝ))
    {g : ℕ → ℝ} (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n : ℕ =>
      ∀ k ≤ ⌊c_C * Real.log (n : ℝ)⌋₊, (collatzIter k n : ℝ) ≤ g n * (n : ℝ)) := by
  rw [hasNatDensityOne_iff_tendsto_one, Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := max 4 (8 / ε)
  have hR3 : 3 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h2R : 2 / R ≤ ε / 4 := by
    have hR_ge : 8 / ε ≤ R := le_max_right _ _
    rw [div_le_iff₀ (by linarith only [hR3])]
    have := (div_le_iff₀ hε).mp hR_ge; linarith only [this]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hg.eventually_ge_atTop R)
  obtain ⟨X_par, hXpar⟩ := Filter.eventually_atTop.mp
    (standard_collatz_peak_pareto_Icc hc0 hc_hi hR3 (show 0 < ε / 4 by positivity))
  refine ⟨max (max X_par 2) (⌈4 * (N₀ : ℝ) / ε⌉₊ + 1), fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  set P : ℕ → Prop := fun n => ∀ k ≤ ⌊c_C * Real.log (n : ℝ)⌋₊, (collatzIter k n : ℝ) ≤ g n * (n : ℝ)
  have hcompl : 1 - (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) = probIcc X (fun n => ¬ P n) := by
    unfold probIcc
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 X) P
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hadd
    have hR' : (((Finset.Icc 1 X).filter P).card : ℝ) + (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) = (X : ℝ) := by
      exact_mod_cast hadd
    have hfeq : (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) =
        ((@Finset.filter ℕ (fun n => ¬ P n) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)).card : ℝ) := by
      congr 2; ext n; simp
    rw [← hfeq]; field_simp [hX_pos.ne']; linarith only [hR']
  have hsub : (@Finset.filter ℕ (fun n => ¬ P n) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)) ⊆
      Finset.range N₀ ∪
      (@Finset.filter ℕ (fun n => ∃ k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (collatzIter k n : ℝ))
        (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range] at hn ⊢
    by_cases hlt : n < N₀
    · exact Or.inl hlt
    · right; push Not at hlt
      refine ⟨hn.1, ?_⟩
      have hnot : ∃ k ≤ ⌊c_C * Real.log (n : ℝ)⌋₊, g n * (n : ℝ) < (collatzIter k n : ℝ) := by
        dsimp only [P] at hn; push Not at hn; exact hn.2
      rcases hnot with ⟨k, hk, hgt⟩
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn.1).1
      have hnX : n ≤ X := (Finset.mem_Icc.mp hn.1).2
      have hlog_le : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hn1) (Nat.cast_le.mpr hnX)
      have hkX : k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊ :=
        le_trans hk (Nat.floor_mono (mul_le_mul_of_nonneg_left hlog_le hc0.le))
      have hRn : R * (n : ℝ) ≤ g n * (n : ℝ) := mul_le_mul_of_nonneg_right (hN₀ n hlt) (Nat.cast_nonneg n)
      exact ⟨k, hkX, le_trans hRn hgt.le⟩
  have hnot_le : probIcc X (fun n => ¬ P n) ≤
      (N₀ : ℝ) / (X : ℝ) + probIcc X (fun n => ∃ k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (collatzIter k n : ℝ)) := by
    unfold probIcc; rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hX_pos.le
    have hnat : ((@Finset.filter ℕ (fun n => ¬ P n) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)).card) ≤
        N₀ + ((@Finset.filter ℕ (fun n => ∃ k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (collatzIter k n : ℝ))
          (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)).card) := by
      have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      rwa [Finset.card_range] at h1
    exact_mod_cast hnat
  have hN₀X : (N₀ : ℝ) / (X : ℝ) ≤ ε / 4 := by
    have hX_ge : 4 * (N₀ : ℝ) / ε ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈4 * (N₀ : ℝ) / ε⌉₊ ≤ X by omega))
    rw [div_le_iff₀ hX_pos]
    have := (div_le_iff₀ hε).mp hX_ge; linarith only [this]
  have hpar := (hXpar X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))).2
  have hle1 : (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) ≤ 1 := by
    rw [div_le_one hX_pos]
    have hnat : ((Finset.Icc 1 X).filter P).card ≤ X := by
      calc _ ≤ (Finset.Icc 1 X).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = X := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact_mod_cast hnat
  have hdist_lt : dist ((((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ)) 1 < ε := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [hle1]), hcompl]
    linarith only [hnot_le, hN₀X, hpar, h2R, hε]
  refine lt_of_eq_of_lt ?_ hdist_lt
  congr 4; ext n; simp [P]

/-- **Theorem 5.2 (`comp_peak_sublinear_natDensityOne`) — Sharp `HasNatDensityOne` Maximal
Excursion Threshold for Compressed Collatz `compIter`**:
for EVERY `0 < c_T < 2 / log(4/3)` and EVERY diverging threshold `g : ℕ → ℝ` (`g(n) → +∞`),
the set of natural numbers `n` satisfying `∀ k ≤ ⌊c_T * log n⌋₊, compIter k n ≤ g(n) * n`
has natural density `1` (`HasNatDensityOne`). -/
theorem comp_peak_sublinear_natDensityOne {c_T : ℝ} (hc0 : 0 < c_T) (hc_hi : c_T < 2 / Real.log (4 / 3 : ℝ))
    {g : ℕ → ℝ} (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n : ℕ =>
      ∀ k ≤ ⌊c_T * Real.log (n : ℝ)⌋₊, (compIter k n : ℝ) ≤ g n * (n : ℝ)) := by
  rw [hasNatDensityOne_iff_tendsto_one, Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := max 2 (4 / ε)
  have hR32 : 3 / 2 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h1R : 1 / R ≤ ε / 4 := by
    have hR_ge : 4 / ε ≤ R := le_max_right _ _
    rw [div_le_iff₀ (by linarith only [hR32])]
    have := (div_le_iff₀ hε).mp hR_ge; linarith only [this]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hg.eventually_ge_atTop R)
  obtain ⟨X_par, hXpar⟩ := Filter.eventually_atTop.mp
    (compressed_collatz_peak_pareto_Icc hc0 hc_hi hR32 (show 0 < ε / 4 by positivity))
  refine ⟨max (max X_par 2) (⌈4 * (N₀ : ℝ) / ε⌉₊ + 1), fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  set P : ℕ → Prop := fun n => ∀ k ≤ ⌊c_T * Real.log (n : ℝ)⌋₊, (compIter k n : ℝ) ≤ g n * (n : ℝ)
  have hcompl : 1 - (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) = probIcc X (fun n => ¬ P n) := by
    unfold probIcc
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 X) P
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hadd
    have hR' : (((Finset.Icc 1 X).filter P).card : ℝ) + (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) = (X : ℝ) := by
      exact_mod_cast hadd
    have hfeq : (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) =
        ((@Finset.filter ℕ (fun n => ¬ P n) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)).card : ℝ) := by
      congr 2; ext n; simp
    rw [← hfeq]; field_simp [hX_pos.ne']; linarith only [hR']
  have hsub : (@Finset.filter ℕ (fun n => ¬ P n) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)) ⊆
      Finset.range N₀ ∪
      (@Finset.filter ℕ (fun n => ∃ k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (compIter k n : ℝ))
        (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range] at hn ⊢
    by_cases hlt : n < N₀
    · exact Or.inl hlt
    · right; push Not at hlt
      refine ⟨hn.1, ?_⟩
      have hnot : ∃ k ≤ ⌊c_T * Real.log (n : ℝ)⌋₊, g n * (n : ℝ) < (compIter k n : ℝ) := by
        dsimp only [P] at hn; push Not at hn; exact hn.2
      rcases hnot with ⟨k, hk, hgt⟩
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn.1).1
      have hnX : n ≤ X := (Finset.mem_Icc.mp hn.1).2
      have hlog_le : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hn1) (Nat.cast_le.mpr hnX)
      have hkX : k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊ :=
        le_trans hk (Nat.floor_mono (mul_le_mul_of_nonneg_left hlog_le hc0.le))
      have hRn : R * (n : ℝ) ≤ g n * (n : ℝ) := mul_le_mul_of_nonneg_right (hN₀ n hlt) (Nat.cast_nonneg n)
      exact ⟨k, hkX, le_trans hRn hgt.le⟩
  have hnot_le : probIcc X (fun n => ¬ P n) ≤
      (N₀ : ℝ) / (X : ℝ) + probIcc X (fun n => ∃ k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (compIter k n : ℝ)) := by
    unfold probIcc; rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hX_pos.le
    have hnat : ((@Finset.filter ℕ (fun n => ¬ P n) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)).card) ≤
        N₀ + ((@Finset.filter ℕ (fun n => ∃ k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (compIter k n : ℝ))
          (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)).card) := by
      have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      rwa [Finset.card_range] at h1
    exact_mod_cast hnat
  have hN₀X : (N₀ : ℝ) / (X : ℝ) ≤ ε / 4 := by
    have hX_ge : 4 * (N₀ : ℝ) / ε ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈4 * (N₀ : ℝ) / ε⌉₊ ≤ X by omega))
    rw [div_le_iff₀ hX_pos]
    have := (div_le_iff₀ hε).mp hX_ge; linarith only [this]
  have hpar := (hXpar X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))).2
  have hle1 : (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) ≤ 1 := by
    rw [div_le_one hX_pos]
    have hnat : ((Finset.Icc 1 X).filter P).card ≤ X := by
      calc _ ≤ (Finset.Icc 1 X).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = X := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact_mod_cast hnat
  have hdist_lt : dist ((((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ)) 1 < ε := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [hle1]), hcompl]
    linarith only [hnot_le, hN₀X, hpar, h1R, hε]
  refine lt_of_eq_of_lt ?_ hdist_lt
  congr 4; ext n; simp [P]

end HasNatDensityOneMaximalExcursion

end
