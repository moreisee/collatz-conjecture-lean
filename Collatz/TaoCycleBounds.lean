module

public import Collatz.TaoTheorem11
public import Collatz.DeepCycleBound
public import Collatz.LinearFormLog
public import Collatz.DeepMCycles

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic, Tao (2019), Baker–Schneider, Sparsity, and Structural Bounds on Arbitrary Collatz Cycles

This module formalizes Parts IV and V of `research/novel_cycle_techniques.md` **100% unconditionally**
with strictly standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`), zero
`MeasureTheory`, zero complex analysis, and default compiler limits:

1. **Exact Cycle-Log Representation & Distinctness**:
   - `syracuse_cycle_log_eq`: exact identity
     `S * Real.log 2 - k * Real.log 3 = ∑ j ∈ Finset.range k, Real.log (1 + 1 / (3 * n_j))`.
   - `syracuse_cycle_log_lt_harmonic`: strict harmonic upper bound
     `S * Real.log 2 - k * Real.log 3 < (1 / 3) * ∑ j ∈ Finset.range k, 1 / n_j`.
   - `syracuse_cycle_injOn`: primitive cycles visit `k` pairwise distinct odd integers coprime to `6`.

2. **Theorem 4.1 — Sharp Distinct-Coprime-to-6 Harmonic Cycle Bounds**:
   - `syracuse_cycle_distinct_harmonic_k_bound`:
     `S * Real.log 2 - k * Real.log 3 < (1 / 9) * Real.log (1 + 3 * k / n_min) + 1 / (3 * n_min)`.
   - `syracuse_cycle_distinct_harmonic_amp_bound`:
     `S * Real.log 2 - k * Real.log 3 < (1 / 9) * Real.log (n_max / n_min) + 2 / (3 * n_min)`.

3. **Theorem 4.2 — First Formal Tao (2019) Arbitrary-Cycle Block-Tail Coupling**:
   - `syracuse_cycle_tao_block_tail_bound`: coupling `TaoSection2.tao_block_tail_of_prop110` with
     `TaoTheorem11.tao_prop_110_unconditional` over geometric `taoAlpha`-blocks covering
     `[n_min, n_max]` yields universal constants `N_T : ℕ`, `C_T > 0` such that EVERY primitive
     nontrivial odd Syracuse cycle with `n_min ≥ N_T` satisfies
     `S * Real.log 2 - k * Real.log 3 ≤ C_T * (Real.log n_min)^(-1/5) * Real.log n_max`.

4. **Theorem 4.3 — Unconditional Stretched-Exponential Baker–Schneider Period Lower Bound**:
   - `syracuse_cycle_baker_min_lt` & `syracuse_cycle_baker_period_lower`:
     for EVERY nontrivial positive odd Syracuse cycle (arbitrary wave count `m`),
     `n_min < (k / 3) * Real.exp (60000 * (Nat.log2 k + 1)^4)` and
     `(Real.log n_min / 60001)^(1/4) < Nat.log2 k + 1`.

5. **Theorem 4.4 — Exponential Sparsity of Cycle Numerators Modulo `D = 2^S - 3^k`**:
   - `cycleNumeratorResidues`: image of all `(S - 1).choose (k - 1)` ascent vectors modulo `2^S - 3^k`.
   - `syracuse_cycle_numerator_density_le`:
     `|(cycleNumeratorResidues k S)| / (2^S - 3^k) ≤ (27/10) * (95/100)^k * exp(60000 * (log2 k + 1)^4)`.
   - `syracuse_cycle_numerator_density_tendsto_zero`: unconditional convergence to `0` as `k → ∞` at
     the minimal exponent `S = Nat.log2 (3^k) + 1`.

6. **Exact Cyclic-Shift Collapse Lemma (R1), Valuation-Variance Bound (Law 5.1), and `+1` Dual
   Ballot-Excursion Law (Law 5.2)**:
   - `syracuse_cycle_shift_eq` & `syracuse_cycle_shift_dvd_iff`: exact identity
     `2^(a r) * W_{r+1} = 3 * W_r + (2^S - 3^k)` proving `D ∣ W_0 ↔ ∀ r, D ∣ W_r`.
   - `syracuse_cycle_val_variance_le_log_amp_sq` & `syracuse_cycle_log_amp_ge_sqrt_excess`:
     purely real-elementary variance-vs-amplitude bound forcing large logarithmic amplitude from
     halvings `a_j ≥ 3`.
   - `syracuse_cycle_ballot_excursion_from_max` & `syracuse_cycle_ballot_excursion_from_min`:
     `3^j < 2^{A_j}` from `n_max` and `3^(k - j) < 2^{S - A_j}` from `n_min` (explicitly using
     `+1`-positivity; both fail on `3n - 1`).
-/

@[expose] public section

/-!
## 1. Exact Cycle-Log Identity, Harmonic Upper Bound, and Primitive Distinctness
-/

section CycleLogBasics

open scoped Classical

/-- Pairwise distinctness of the `k` Syracuse iterates along a primitive cycle. -/
theorem syracuse_cycle_injOn {n₀ k : ℕ}
    (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ j : ℕ, 0 < j → j < k → syracuseIter j n₀ ≠ n₀) :
    Set.InjOn (fun j : ℕ => syracuseIter j n₀) (Finset.range k) := by
  intro i hi j hj heq
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hstep := congrArg (syracuseIter (k - i)) heq
    have hlhs : syracuseIter (k - i) (syracuseIter i n₀) = n₀ := by
      rw [← syracuseIter_add, Nat.sub_add_cancel (le_of_lt hi), hcyc]
    have hrhs : syracuseIter (k - i) (syracuseIter j n₀) = syracuseIter (j - i) n₀ := by
      rw [← syracuseIter_add, show k - i + j = (j - i) + k by omega, syracuseIter_add, hcyc]
    rw [hlhs, hrhs] at hstep
    exact hprim (j - i) (by omega) (by omega) hstep.symm
  · have hstep := congrArg (syracuseIter (k - j)) heq
    have hrhs : syracuseIter (k - j) (syracuseIter j n₀) = n₀ := by
      rw [← syracuseIter_add, Nat.sub_add_cancel (le_of_lt hj), hcyc]
    have hlhs : syracuseIter (k - j) (syracuseIter i n₀) = syracuseIter (i - j) n₀ := by
      rw [← syracuseIter_add, show k - j + i = (i - j) + k by omega, syracuseIter_add, hcyc]
    rw [hlhs, hrhs] at hstep
    exact hprim (i - j) (by omega) (by omega) hstep

/-- Exact real-logarithm identity for any positive Syracuse cycle:
`S * Real.log 2 - k * Real.log 3 = ∑ j ∈ range k, Real.log (1 + 1 / (3 * n_j))`. -/
theorem syracuse_cycle_log_eq {n₀ k : ℕ} (hn : 0 < n₀)
    (hcyc : syracuseIter k n₀ = n₀) :
    (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 =
      ∑ j ∈ Finset.range k, Real.log (1 + 1 / (3 * (syracuseIter j n₀ : ℝ))) := by
  have hprod_nat := syracuse_cycle_prod hcyc
  have hprod_real :
      (2 : ℝ) ^ syracuseExpSum k n₀ * (∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ)) =
        ∏ j ∈ Finset.range k, (3 * (syracuseIter j n₀ : ℝ) + 1) := by
    have hcast :
        ((2 ^ syracuseExpSum k n₀ * ∏ j ∈ Finset.range k, syracuseIter j n₀ : ℕ) : ℝ) =
          ((∏ j ∈ Finset.range k, (3 * syracuseIter j n₀ + 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hprod_nat
    simpa [Nat.cast_prod] using hcast
  have hterm_pos : ∀ j ∈ Finset.range k, (0 : ℝ) < (syracuseIter j n₀ : ℝ) := fun j _ =>
    Nat.cast_pos.mpr (syracuseIter_pos hn j)
  have hP_pos : (0 : ℝ) < ∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ) :=
    Finset.prod_pos hterm_pos
  have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hratio :
      (2 : ℝ) ^ syracuseExpSum k n₀ / (3 : ℝ) ^ k =
        ∏ j ∈ Finset.range k, (1 + 1 / (3 * (syracuseIter j n₀ : ℝ))) := by
    have hfac :
        ∏ j ∈ Finset.range k, (3 * (syracuseIter j n₀ : ℝ) + 1) =
          (3 : ℝ) ^ k * (∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ)) *
            (∏ j ∈ Finset.range k, (1 + 1 / (3 * (syracuseIter j n₀ : ℝ)))) := by
      have h3k : (3 : ℝ) ^ k = ∏ _j ∈ Finset.range k, (3 : ℝ) := by simp
      rw [h3k, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      have hj_pos := hterm_pos j hj
      field_simp [ne_of_gt hj_pos]
    rw [div_eq_iff (ne_of_gt h3k_pos)]
    have heq :
        (2 : ℝ) ^ syracuseExpSum k n₀ * (∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ)) =
          ((∏ j ∈ Finset.range k, (1 + 1 / (3 * (syracuseIter j n₀ : ℝ)))) * (3 : ℝ) ^ k) *
            (∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ)) := by
      rw [hprod_real, hfac]; ring
    exact mul_right_cancel₀ (ne_of_gt hP_pos) heq
  have hlog_eq := congrArg Real.log hratio
  rw [Real.log_div (by positivity) (ne_of_gt h3k_pos), Real.log_pow, Real.log_pow] at hlog_eq
  rw [hlog_eq, Real.log_prod]
  intro j hj
  have hj_pos := hterm_pos j hj
  positivity

/-- Strict harmonic upper bound for any positive Syracuse cycle (`k ≥ 1`):
`S * Real.log 2 - k * Real.log 3 < (1 / 3) * ∑ j ∈ range k, 1 / n_j`. -/
theorem syracuse_cycle_log_lt_harmonic {n₀ k : ℕ} (hn : 0 < n₀) (hk : 0 < k)
    (hcyc : syracuseIter k n₀ = n₀) :
    (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 <
      (1 / 3 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / (syracuseIter j n₀ : ℝ) := by
  rw [syracuse_cycle_log_eq hn hcyc, Finset.mul_sum]
  apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
  intro j _
  have hj_pos : (0 : ℝ) < (syracuseIter j n₀ : ℝ) := Nat.cast_pos.mpr (syracuseIter_pos hn j)
  have harg_pos : (0 : ℝ) < 1 + 1 / (3 * (syracuseIter j n₀ : ℝ)) := by positivity
  have harg_ne : 1 + 1 / (3 * (syracuseIter j n₀ : ℝ)) ≠ 1 := by
    have : (0 : ℝ) < 1 / (3 * (syracuseIter j n₀ : ℝ)) := by positivity
    linarith
  have hlt := Real.log_lt_sub_one_of_pos harg_pos harg_ne
  have hsimp : (1 + 1 / (3 * (syracuseIter j n₀ : ℝ))) - 1 =
      (1 / 3 : ℝ) * ((1 : ℝ) / (syracuseIter j n₀ : ℝ)) := by ring
  rwa [hsimp] at hlt

end CycleLogBasics

/-!
## 2. Theorem 4.1 — Sharp Distinct-Coprime-to-6 Harmonic Cycle Bounds
-/

section DistinctHarmonicBounds

open scoped Classical

/-- Elementary strict midpoint logarithm inequality: `2 * (b - a) / (a + b) < Real.log (b / a)`
for all `0 < a < b`, derived directly from `Log23CF.atanhPoly_lt_log_div 1`. -/
private theorem two_mul_sub_div_add_lt_log_div {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    2 * (b - a) / (a + b) < Real.log (b / a) := by
  set x : ℝ := (b - a) / (a + b)
  have hab_pos : 0 < a + b := by linarith
  have hx0 : 0 < x := div_pos (by linarith) hab_pos
  have hx1 : x < 1 := (div_lt_one hab_pos).mpr (by linarith)
  have h1mx : 0 < 1 - x := by linarith
  have hratio : (1 + x) / (1 - x) = b / a := by
    dsimp only [x]
    have hnum : 1 + (b - a) / (a + b) = 2 * b / (a + b) := by
      field_simp [ne_of_gt hab_pos]; ring
    have hden : 1 - (b - a) / (a + b) = 2 * a / (a + b) := by
      field_simp [ne_of_gt hab_pos]; ring
    rw [hnum, hden]
    field_simp [ne_of_gt hab_pos, ne_of_gt ha]
  have hlt := atanhPoly_lt_log_div 1 hx0 hx1
  have hpoly : atanhPoly 1 x = 2 * x := by
    unfold atanhPoly
    simp
  rw [hpoly, hratio] at hlt
  simpa [x, mul_div_assoc] using hlt

/-- Elementary lower logarithm inequality: `(b - a) / b ≤ Real.log (b / a)` for all `0 < a ≤ b`. -/
private theorem sub_div_le_log_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)] at h1
  rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
  have hrew : a / b - 1 = -((b - a) / b) := by field_simp [ne_of_gt hb]; ring
  linarith

/-- Coprime-to-6 spacing lemma: for any strictly increasing sequence `x : Fin k → ℕ` of integers
with `x i % 6 ∈ {1, 5}` and `n_min ≤ x 0`, every index `j ≥ 1` satisfies `n_min + 3 * j - 1 ≤ x j`. -/
private theorem coprime_six_strictMono_lower {k n_min : ℕ} {x : Fin k → ℕ}
    (hmono : StrictMono x)
    (hmod : ∀ i : Fin k, x i % 6 = 1 ∨ x i % 6 = 5)
    (hge : ∀ i : Fin k, n_min ≤ x i) :
    ∀ j : Fin k, 1 ≤ j.1 → n_min + 3 * j.1 - 1 ≤ x j := by
  -- Prove stronger paired bound: `n_min + 6 * (j / 2) ≤ x j` and for odd `j`, `+ 2`.
  have hstrong : ∀ m : ℕ,
      (∀ hm : 2 * m < k, n_min + 6 * m ≤ x ⟨2 * m, hm⟩) ∧
      (∀ hm : 2 * m + 1 < k, n_min + 6 * m + 2 ≤ x ⟨2 * m + 1, hm⟩) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun hm => by simpa using hge ⟨0, hm⟩, fun hm => ?_⟩
      have h0 : 0 < k := by omega
      have h1 : 1 < k := by omega
      have hlt : x ⟨0, h0⟩ < x ⟨1, h1⟩ := hmono (show (⟨0, h0⟩ : Fin k) < ⟨1, h1⟩ by simp)
      have hge0 : n_min ≤ x ⟨0, h0⟩ := hge ⟨0, h0⟩
      have hm0 := hmod ⟨0, h0⟩
      have hm1 := hmod ⟨1, h1⟩
      have heq1 : x ⟨2 * 0 + 1, hm⟩ = x ⟨1, h1⟩ := congrArg x (Fin.ext rfl)
      rw [heq1]
      omega
    | succ m ih =>
      have heven : ∀ hm : 2 * (m + 1) < k, n_min + 6 * (m + 1) ≤ x ⟨2 * (m + 1), hm⟩ := by
        intro hm
        have h0 : 2 * m < k := by omega
        have h1 : 2 * m + 1 < k := by omega
        have hlt01 : x ⟨2 * m, h0⟩ < x ⟨2 * m + 1, h1⟩ :=
          hmono (show (⟨2 * m, h0⟩ : Fin k) < ⟨2 * m + 1, h1⟩ by simp [Fin.lt_def])
        have hlt12 : x ⟨2 * m + 1, h1⟩ < x ⟨2 * (m + 1), hm⟩ :=
          hmono (show (⟨2 * m + 1, h1⟩ : Fin k) < ⟨2 * (m + 1), hm⟩ by simp [Fin.lt_def]; omega)
        have hge0 := ih.1 h0
        have hm0 := hmod ⟨2 * m, h0⟩
        have hm1 := hmod ⟨2 * m + 1, h1⟩
        have hm2 := hmod ⟨2 * (m + 1), hm⟩
        omega
      refine ⟨heven, fun hm => ?_⟩
      have h2 : 2 * (m + 1) < k := by omega
      have hlt : x ⟨2 * (m + 1), h2⟩ < x ⟨2 * (m + 1) + 1, hm⟩ :=
        hmono (show (⟨2 * (m + 1), h2⟩ : Fin k) < ⟨2 * (m + 1) + 1, hm⟩ by simp [Fin.lt_def])
      have hge2 := heven h2
      have hm2 := hmod ⟨2 * (m + 1), h2⟩
      have hm3 := hmod ⟨2 * (m + 1) + 1, hm⟩
      omega
  intro ⟨j, hj⟩ hj1
  dsimp only at hj1 ⊢
  by_cases hev : j % 2 = 0
  · have hlt : 2 * (j / 2) < k := by omega
    have h := (hstrong (j / 2)).1 hlt
    have hidx : (⟨2 * (j / 2), hlt⟩ : Fin k) = ⟨j, hj⟩ := Fin.ext (show 2 * (j / 2) = j by omega)
    rw [hidx] at h
    omega
  · have hlt : 2 * (j / 2) + 1 < k := by omega
    have h := (hstrong (j / 2)).2 hlt
    have hidx : (⟨2 * (j / 2) + 1, hlt⟩ : Fin k) = ⟨j, hj⟩ :=
      Fin.ext (show 2 * (j / 2) + 1 = j by omega)
    rw [hidx] at h
    omega

/-- **Theorem 4.1(a) — Sharp Distinct-Coprime-to-6 Harmonic Cycle Bound (`k`-Form)**:
for EVERY primitive nontrivial odd Syracuse cycle with minimum `n_min ≥ 1`,
`S * Real.log 2 - k * Real.log 3 < (1 / 9) * Real.log (1 + 3 * k / n_min) + 1 / (3 * n_min)`. -/
theorem syracuse_cycle_distinct_harmonic_k_bound {n₀ k n_min : ℕ}
    (hn : 0 < n₀) (hodd : Odd n₀) (hk : 0 < k)
    (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ j : ℕ, 0 < j → j < k → syracuseIter j n₀ ≠ n₀)
    (hmin_pos : 1 ≤ n_min)
    (hmin : ∀ j < k, n_min ≤ syracuseIter j n₀) :
    (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 <
      (1 / 9 : ℝ) * Real.log (1 + 3 * (k : ℝ) / (n_min : ℝ)) + 1 / (3 * (n_min : ℝ)) := by
  have hlt_harm := syracuse_cycle_log_lt_harmonic hn hk hcyc
  -- Rewrite the harmonic sum via the sorted `k`-element image `C`.
  let C : Finset ℕ := (Finset.range k).image (fun j => syracuseIter j n₀)
  have hinj := syracuse_cycle_injOn hcyc hprim
  have hcard : C.card = k := by
    dsimp only [C]
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsum_eq : ∑ j ∈ Finset.range k, (1 : ℝ) / (syracuseIter j n₀ : ℝ) =
      ∑ x ∈ C, (1 : ℝ) / (x : ℝ) :=
    (Finset.sum_image (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) hinj).symm
  let e : Fin k ↪o ℕ := C.orderEmbOfFin hcard
  have hsum_fin : ∑ x ∈ C, (1 : ℝ) / (x : ℝ) = ∑ i : Fin k, (1 : ℝ) / (e i : ℝ) := by
    have hbij := Finset.sum_nbij (fun i : Fin k => e i)
      (s := Finset.univ) (t := C) (f := fun i => (1 : ℝ) / (e i : ℝ))
      (g := fun x => (1 : ℝ) / (x : ℝ))
      (fun i _ => Finset.orderEmbOfFin_mem C hcard i)
      (fun i₁ _ i₂ _ h => e.injective h)
      (fun x hx => by
        have hmem : x ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin C hcard]
          exact Finset.mem_coe.mpr hx
        rcases hmem with ⟨i, hi⟩
        exact ⟨i, Finset.mem_univ i, hi⟩)
      (fun _ _ => rfl)
    exact hbij.symm
  have he_mem : ∀ i : Fin k, e i ∈ C := fun i => Finset.orderEmbOfFin_mem C hcard i
  have he_mod : ∀ i : Fin k, e i % 6 = 1 ∨ e i % 6 = 5 := by
    intro i
    rcases Finset.mem_image.mp (he_mem i) with ⟨j, _, hj⟩
    rw [← hj]
    exact syracuse_cycle_mod_six hodd hk hcyc j
  have he_ge : ∀ i : Fin k, n_min ≤ e i := by
    intro i
    rcases Finset.mem_image.mp (he_mem i) with ⟨j, hj, hjeq⟩
    rw [← hjeq]
    exact hmin j (Finset.mem_range.mp hj)
  have hlow := coprime_six_strictMono_lower e.strictMono he_mod he_ge
  -- Bound `∑ i : Fin k, 1 / e i` by splitting off `i = 0` and telescoping `j = 1 .. k - 1`.
  have hmin_rpos : (0 : ℝ) < (n_min : ℝ) := by exact_mod_cast hmin_pos
  let f : ℕ → ℝ := fun j => if hj : j < k then (1 : ℝ) / (e ⟨j, hj⟩ : ℝ) else 0
  have hsum_le : ∑ i : Fin k, (1 : ℝ) / (e i : ℝ) ≤
      1 / (n_min : ℝ) + (1 / 3 : ℝ) * Real.log (1 + 3 * (k : ℝ) / (n_min : ℝ)) := by
    have hfin_range : ∑ i : Fin k, (1 : ℝ) / (e i : ℝ) = ∑ j ∈ Finset.range k, f j := by
      rw [← Fin.sum_univ_eq_sum_range f k]
      apply Finset.sum_congr rfl
      intro i _
      simp [f, i.isLt]
    rw [hfin_range]
    have hk_eq : k = (k - 1) + 1 := by omega
    have hsplit : ∑ j ∈ Finset.range k, f j =
        (∑ j ∈ Finset.range (k - 1), f (j + 1)) + f 0 := by
      conv_lhs => rw [hk_eq]
      exact Finset.sum_range_succ' f (k - 1)
    rw [hsplit]
    have h0_le : f 0 ≤ 1 / (n_min : ℝ) := by
      simp only [f, hk, ↓reduceDIte]
      exact one_div_le_one_div_of_le hmin_rpos (Nat.cast_le.mpr (he_ge ⟨0, hk⟩))
    have htail_le :
        ∑ j ∈ Finset.range (k - 1), f (j + 1) ≤
        ∑ j ∈ Finset.range (k - 1),
          (1 / 3 : ℝ) *
            (Real.log ((n_min : ℝ) + 3 * ((j + 1 : ℕ) : ℝ)) -
              Real.log ((n_min : ℝ) + 3 * (j : ℝ))) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjlt : j < k - 1 := Finset.mem_range.mp hj
      have hj1 : j + 1 < k := by omega
      simp only [f, hj1, ↓reduceDIte]
      have he_lb_nat : n_min + 3 * (j + 1) - 1 ≤ e ⟨j + 1, hj1⟩ := hlow ⟨j + 1, hj1⟩ (by dsimp only; omega)
      set a : ℝ := (n_min : ℝ) + 3 * (j : ℝ)
      set b : ℝ := (n_min : ℝ) + 3 * ((j + 1 : ℕ) : ℝ)
      have ha_pos : 0 < a := by dsimp only [a]; positivity
      have hab : a < b := by dsimp only [a, b]; push_cast; linarith
      have hlog_step := two_mul_sub_div_add_lt_log_div ha_pos hab
      rw [Real.log_div (ne_of_gt (lt_trans ha_pos hab)) (ne_of_gt ha_pos)] at hlog_step
      have hmid_le : (a + b) / 2 ≤ (e ⟨j + 1, hj1⟩ : ℝ) := by
        have hcast : ((n_min + 3 * (j + 1) - 1 : ℕ) : ℝ) ≤ (e ⟨j + 1, hj1⟩ : ℝ) :=
          Nat.cast_le.mpr he_lb_nat
        have hsub : ((n_min + 3 * (j + 1) - 1 : ℕ) : ℝ) = (n_min : ℝ) + 3 * (j : ℝ) + 2 := by
          have : n_min + 3 * (j + 1) - 1 = n_min + 3 * j + 2 := by omega
          rw [this]; push_cast; ring
        have hab_mid : (a + b) / 2 = (n_min : ℝ) + 3 * (j : ℝ) + 3 / 2 := by
          dsimp only [a, b]; push_cast; ring
        linarith
      have hmid_pos : 0 < (a + b) / 2 := by linarith
      have hrec : (1 : ℝ) / (e ⟨j + 1, hj1⟩ : ℝ) ≤ (1 : ℝ) / ((a + b) / 2) :=
        one_div_le_one_div_of_le hmid_pos hmid_le
      have hident : (1 : ℝ) / ((a + b) / 2) = (1 / 3 : ℝ) * (2 * (b - a) / (a + b)) := by
        have hba : b - a = 3 := by dsimp only [a, b]; push_cast; ring
        rw [hba]
        have hab_ne : a + b ≠ 0 := by linarith
        field_simp [hab_ne]
      linarith
    have htelesc :
        ∑ j ∈ Finset.range (k - 1),
          (1 / 3 : ℝ) *
            (Real.log ((n_min : ℝ) + 3 * ((j + 1 : ℕ) : ℝ)) -
              Real.log ((n_min : ℝ) + 3 * (j : ℝ))) =
        (1 / 3 : ℝ) *
          (Real.log ((n_min : ℝ) + 3 * ((k - 1 : ℕ) : ℝ)) - Real.log (n_min : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => Real.log ((n_min : ℝ) + 3 * (j : ℝ)))]
      simp
    have hlog_mono :
        Real.log ((n_min : ℝ) + 3 * ((k - 1 : ℕ) : ℝ)) - Real.log (n_min : ℝ) ≤
          Real.log (1 + 3 * (k : ℝ) / (n_min : ℝ)) := by
      have htop_pos : 0 < (n_min : ℝ) + 3 * ((k - 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div (ne_of_gt htop_pos) (ne_of_gt hmin_rpos)]
      apply Real.log_le_log (div_pos htop_pos hmin_rpos)
      have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
      have hrew : ((n_min : ℝ) + 3 * ((k - 1 : ℕ) : ℝ)) / (n_min : ℝ) =
          1 + 3 * ((k - 1 : ℕ) : ℝ) / (n_min : ℝ) := by
        field_simp [ne_of_gt hmin_rpos]
      rw [hrew]
      have hdiv_le : 3 * ((k - 1 : ℕ) : ℝ) / (n_min : ℝ) ≤ 3 * (k : ℝ) / (n_min : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hmin_rpos)
      linarith
    linarith
  rw [hsum_eq, hsum_fin] at hlt_harm
  have hmul3 := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hring :
      (1 / 3 : ℝ) * (1 / (n_min : ℝ) + (1 / 3 : ℝ) * Real.log (1 + 3 * (k : ℝ) / (n_min : ℝ))) =
        (1 / 9 : ℝ) * Real.log (1 + 3 * (k : ℝ) / (n_min : ℝ)) + 1 / (3 * (n_min : ℝ)) := by ring
  linarith

/-- Every block `[a, a + 6)` contains at most `2` integers with `x % 6 ∈ {1, 5}`. -/
private theorem card_block_six_coprime_le_two {C : Finset ℕ} {a : ℕ}
    (hmod : ∀ x ∈ C, x % 6 = 1 ∨ x % 6 = 5) :
    (C.filter (fun x => a ≤ x ∧ x < a + 6)).card ≤ 2 := by
  let B := C.filter (fun x => a ≤ x ∧ x < a + 6)
  have himg : B.image (fun x => x % 6) ⊆ ({1, 5} : Finset ℕ) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    have hxC : x ∈ C := (Finset.mem_filter.mp hx).1
    rcases hmod x hxC with h1 | h5
    · simp [h1]
    · simp [h5]
  have hinj : Set.InjOn (fun x : ℕ => x % 6) B := by
    intro x hx y hy hxy
    simp only [B, Finset.mem_coe, Finset.mem_filter] at hx hy
    dsimp only at hxy
    omega
  calc
    B.card = (B.image (fun x => x % 6)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({1, 5} : Finset ℕ).card := Finset.card_le_card himg
    _ ≤ 2 := by decide

/-- **Theorem 4.1(b) — Sharp Distinct-Coprime-to-6 Harmonic Cycle Bound (Amplitude Form)**:
for EVERY primitive nontrivial odd Syracuse cycle with `1 ≤ n_min ≤ n_j ≤ n_max`,
`S * Real.log 2 - k * Real.log 3 < (1 / 9) * Real.log (n_max / n_min) + 2 / (3 * n_min)`. -/
theorem syracuse_cycle_distinct_harmonic_amp_bound {n₀ k n_min n_max : ℕ}
    (hn : 0 < n₀) (hodd : Odd n₀) (hk : 0 < k)
    (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ j : ℕ, 0 < j → j < k → syracuseIter j n₀ ≠ n₀)
    (hmin_pos : 1 ≤ n_min)
    (hmin : ∀ j < k, n_min ≤ syracuseIter j n₀)
    (hmax : ∀ j < k, syracuseIter j n₀ ≤ n_max) :
    (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 <
      (1 / 9 : ℝ) * Real.log ((n_max : ℝ) / (n_min : ℝ)) + 2 / (3 * (n_min : ℝ)) := by
  have hlt_harm := syracuse_cycle_log_lt_harmonic hn hk hcyc
  let C : Finset ℕ := (Finset.range k).image (fun j => syracuseIter j n₀)
  have hinj := syracuse_cycle_injOn hcyc hprim
  have hsum_eq : ∑ j ∈ Finset.range k, (1 : ℝ) / (syracuseIter j n₀ : ℝ) =
      ∑ x ∈ C, (1 : ℝ) / (x : ℝ) :=
    (Finset.sum_image (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) hinj).symm
  have hC_mod : ∀ x ∈ C, x % 6 = 1 ∨ x % 6 = 5 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact syracuse_cycle_mod_six hodd hk hcyc j
  have hC_bounds : ∀ x ∈ C, n_min ≤ x ∧ x ≤ n_max := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    exact ⟨hmin j (Finset.mem_range.mp hj), hmax j (Finset.mem_range.mp hj)⟩
  have hmin_le_max : n_min ≤ n_max := le_trans (hmin 0 hk) (hmax 0 hk)
  let M : ℕ := (n_max - n_min) / 6
  let blk : ℕ → Finset ℕ := fun m => C.filter (fun x => n_min + 6 * m ≤ x ∧ x < n_min + 6 * (m + 1))
  -- Partition `C` into disjoint blocks `blk m` for `m ∈ range (M + 1)`.
  have hC_part : C = (Finset.range (M + 1)).biUnion blk := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, blk, Finset.mem_filter]
    constructor
    · intro hx
      have ⟨hlo, hhi⟩ := hC_bounds x hx
      refine ⟨(x - n_min) / 6, ?_, hx, by omega, by omega⟩
      dsimp only [M]
      have hdiv : (x - n_min) / 6 ≤ (n_max - n_min) / 6 := Nat.div_le_div_right (by omega)
      omega
    · rintro ⟨_, _, hx, _, _⟩
      exact hx
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (M + 1))) blk := by
    intro m₁ _ m₂ _ hne
    change Disjoint (blk m₁) (blk m₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [blk, Finset.mem_filter] at hx₁ hx₂
    omega
  have hsum_part : ∑ x ∈ C, (1 : ℝ) / (x : ℝ) =
      ∑ m ∈ Finset.range (M + 1), ∑ x ∈ blk m, (1 : ℝ) / (x : ℝ) := by
    conv_lhs => rw [hC_part]
    exact Finset.sum_biUnion hdisj
  have hmin_rpos : (0 : ℝ) < (n_min : ℝ) := by exact_mod_cast hmin_pos
  -- Split off block `m = 0` and bound `m = 1 .. M` by `(1/3) * (log(n_min + 6m) - log(n_min + 6(m-1)))`.
  have hsum_le : ∑ m ∈ Finset.range (M + 1), ∑ x ∈ blk m, (1 : ℝ) / (x : ℝ) ≤
      2 / (n_min : ℝ) + (1 / 3 : ℝ) * Real.log ((n_max : ℝ) / (n_min : ℝ)) := by
    rw [Finset.sum_range_succ']
    have h0_le : ∑ x ∈ blk 0, (1 : ℝ) / (x : ℝ) ≤ 2 / (n_min : ℝ) := by
      have hcard0 : (blk 0).card ≤ 2 := by
        simpa [blk] using card_block_six_coprime_le_two (a := n_min) hC_mod
      calc
        ∑ x ∈ blk 0, (1 : ℝ) / (x : ℝ)
            ≤ ∑ _x ∈ blk 0, (1 : ℝ) / (n_min : ℝ) := by
              apply Finset.sum_le_sum
              intro x hx
              have hx_ge : n_min ≤ x := (Finset.mem_filter.mp hx).2.1
              exact one_div_le_one_div_of_le hmin_rpos (Nat.cast_le.mpr hx_ge)
        _ = ((blk 0).card : ℝ) * (1 / (n_min : ℝ)) := by simp
        _ ≤ 2 * (1 / (n_min : ℝ)) := by
              apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard0) (by positivity)
        _ = 2 / (n_min : ℝ) := by ring
    have htail_le :
        ∑ m ∈ Finset.range M, ∑ x ∈ blk (m + 1), (1 : ℝ) / (x : ℝ) ≤
          ∑ m ∈ Finset.range M,
            (1 / 3 : ℝ) *
              (Real.log ((n_min : ℝ) + 6 * ((m + 1 : ℕ) : ℝ)) -
                Real.log ((n_min : ℝ) + 6 * (m : ℝ))) := by
      apply Finset.sum_le_sum
      intro m _
      have hcardm : (blk (m + 1)).card ≤ 2 := by
        have hrewrite : blk (m + 1) =
            C.filter (fun x => n_min + 6 * (m + 1) ≤ x ∧ x < (n_min + 6 * (m + 1)) + 6) := by
          ext x
          have hadd : n_min + 6 * (m + 1 + 1) = (n_min + 6 * (m + 1)) + 6 := by omega
          simp only [blk, Finset.mem_filter, hadd]
        rw [hrewrite]
        exact card_block_six_coprime_le_two (a := n_min + 6 * (m + 1)) hC_mod
      set a : ℝ := (n_min : ℝ) + 6 * (m : ℝ)
      set b : ℝ := (n_min : ℝ) + 6 * ((m + 1 : ℕ) : ℝ)
      have ha_pos : 0 < a := by dsimp only [a]; positivity
      have hb_pos : 0 < b := by dsimp only [b]; positivity
      have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
      have hlog_step := sub_div_le_log_div ha_pos hab
      rw [Real.log_div (ne_of_gt hb_pos) (ne_of_gt ha_pos)] at hlog_step
      have hba : b - a = 6 := by dsimp only [a, b]; push_cast; ring
      have hblk_le : ∑ x ∈ blk (m + 1), (1 : ℝ) / (x : ℝ) ≤ 2 / b := by
        calc
          ∑ x ∈ blk (m + 1), (1 : ℝ) / (x : ℝ)
              ≤ ∑ _x ∈ blk (m + 1), (1 : ℝ) / b := by
                apply Finset.sum_le_sum
                intro x hx
                have hx_ge : n_min + 6 * (m + 1) ≤ x := (Finset.mem_filter.mp hx).2.1
                have hx_ge_r : b ≤ (x : ℝ) := by
                  dsimp only [b]; exact_mod_cast hx_ge
                exact one_div_le_one_div_of_le hb_pos hx_ge_r
          _ = ((blk (m + 1)).card : ℝ) * (1 / b) := by simp
          _ ≤ 2 * (1 / b) := by
                apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcardm) (by positivity)
          _ = 2 / b := by ring
      have h2b : 2 / b = (1 / 3 : ℝ) * ((b - a) / b) := by rw [hba]; ring
      linarith
    have htelesc :
        ∑ m ∈ Finset.range M,
          (1 / 3 : ℝ) *
            (Real.log ((n_min : ℝ) + 6 * ((m + 1 : ℕ) : ℝ)) -
              Real.log ((n_min : ℝ) + 6 * (m : ℝ))) =
        (1 / 3 : ℝ) * (Real.log ((n_min : ℝ) + 6 * (M : ℝ)) - Real.log (n_min : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun m => Real.log ((n_min : ℝ) + 6 * (m : ℝ)))]
      simp
    have hM_le : (n_min : ℝ) + 6 * (M : ℝ) ≤ (n_max : ℝ) := by
      have hnat : n_min + 6 * M ≤ n_max := by dsimp only [M]; omega
      exact_mod_cast hnat
    have hlog_mono :
        Real.log ((n_min : ℝ) + 6 * (M : ℝ)) - Real.log (n_min : ℝ) ≤
          Real.log ((n_max : ℝ) / (n_min : ℝ)) := by
      have hmax_pos : (0 : ℝ) < (n_max : ℝ) := by exact_mod_cast (lt_of_lt_of_le hmin_pos hmin_le_max)
      rw [Real.log_div (ne_of_gt hmax_pos) (ne_of_gt hmin_rpos)]
      have hle := Real.log_le_log (by positivity) hM_le
      linarith
    linarith
  rw [hsum_eq, hsum_part] at hlt_harm
  have hmul3 := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hring :
      (1 / 3 : ℝ) * (2 / (n_min : ℝ) + (1 / 3 : ℝ) * Real.log ((n_max : ℝ) / (n_min : ℝ))) =
        (1 / 9 : ℝ) * Real.log ((n_max : ℝ) / (n_min : ℝ)) + 2 / (3 * (n_min : ℝ)) := by ring
  linarith

end DistinctHarmonicBounds

/-!
## 3. Theorem 4.2 — First Formal Tao (2019) Arbitrary-Cycle Block-Tail Coupling
-/

section TaoCycleCoupling

open scoped Classical

private theorem four_le_two_pow_1001 : (4 : ℝ) ≤ (2 : ℝ) ^ 1001 := by
  calc
    (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ (2 : ℝ) ^ 1001 := pow_le_pow_right₀ (by norm_num) (by decide)

private theorem one_lt_two_pow_1001_tcb : (1 : ℝ) < (2 : ℝ) ^ 1001 :=
  lt_of_lt_of_le (by norm_num) four_le_two_pow_1001

private theorem sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hinter_nn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
    linarith

private theorem two_mul_le_rpow_taoAlpha {x : ℝ} (hx : (2 : ℝ) ^ 1001 ≤ x) :
    2 * x ≤ x ^ taoAlpha := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h1000 : (2 : ℝ) ^ (1000 : ℝ) ≤ x := by
    have hle : (2 : ℝ) ^ 1000 ≤ (2 : ℝ) ^ 1001 := pow_le_pow_right₀ (by norm_num) (by decide)
    have hcast : (2 : ℝ) ^ (1000 : ℝ) = (2 : ℝ) ^ 1000 := Real.rpow_natCast (2 : ℝ) 1000
    rw [hcast]
    exact le_trans hle hx
  have hroot : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 1000) := by
    have hmono := Real.rpow_le_rpow (by positivity) h1000 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have hpow : ((2 : ℝ) ^ (1000 : ℝ)) ^ ((1 : ℝ) / 1000) = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hpow] at hmono
    exact hmono
  have hsplit : x ^ taoAlpha = x * x ^ ((1 : ℝ) / 1000) := by
    have ha : taoAlpha = 1 + (1 : ℝ) / 1000 := by unfold taoAlpha; norm_num
    rw [ha, Real.rpow_add hx_pos, Real.rpow_one]
  rw [hsplit, mul_comm (2 : ℝ) x]
  exact mul_le_mul_of_nonneg_left hroot (le_of_lt hx_pos)

private theorem logOddSum_taoAlpha_le {x : ℝ} (hx : (2 : ℝ) ^ 1001 ≤ x) :
    logOddSum x (x ^ taoAlpha) ≤ (taoAlpha - 1) * Real.log x := by
  have hx4 : 4 ≤ x := le_trans four_le_two_pow_1001 hx
  have hx2 : 2 * x ≤ x ^ taoAlpha := two_mul_le_rpow_taoAlpha hx
  have happrox := (abs_le.mp (logOddSum_approx_sharp hx4 hx2)).2
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx4
  have hlog_ratio : Real.log (x ^ taoAlpha / x) = (taoAlpha - 1) * Real.log x := by
    rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hx_pos _)) (ne_of_gt hx_pos),
        Real.log_rpow hx_pos]
    ring
  rw [hlog_ratio] at happrox
  have hlog_ge : (500 : ℝ) ≤ Real.log x := by
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
      have h1 := two_mul_sub_div_add_lt_log_div (a := 1) (b := 2) (by norm_num) (by norm_num)
      norm_num at h1
      linarith
    have hlog_pow : Real.log ((2 : ℝ) ^ 1001) ≤ Real.log x :=
      Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    linarith
  have h1x : 1 / x ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hx4
  have halpha_sub : taoAlpha - 1 = (1 : ℝ) / 1000 := by unfold taoAlpha; norm_num
  have hhalf_ge : (1 : ℝ) / 4 ≤ (1 / 2 : ℝ) * (taoAlpha - 1) * Real.log x := by
    rw [halpha_sub]; linarith
  linarith

/-- **Theorem 4.2 — First Formal Tao (2019) Arbitrary-Cycle Block-Tail Coupling (100% Unconditional)**:
there exist universal constants `N_T : ℕ` and `C_T > 0` (directly from
`TaoSection2.tao_block_tail_of_prop110` and `TaoTheorem11.tao_prop_110_unconditional`) such that
EVERY primitive nontrivial odd Syracuse cycle with `N_T ≤ n_min ≤ n_j ≤ n_max` satisfies
`S * Real.log 2 - k * Real.log 3 ≤ C_T * (Real.log n_min)^(-1/5) * Real.log n_max`. -/
theorem syracuse_cycle_tao_block_tail_bound :
    ∃ N_T : ℕ, ∃ C_T : ℝ, 0 < C_T ∧
      ∀ n₀ k n_min n_max : ℕ,
        0 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
        (∀ j : ℕ, 0 < j → j < k → syracuseIter j n₀ ≠ n₀) →
        N_T ≤ n_min →
        (∀ j < k, n_min ≤ syracuseIter j n₀) →
        (∀ j < k, syracuseIter j n₀ ≤ n_max) →
        (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤
          C_T * (Real.log (n_min : ℝ)) ^ (-(1 / 5 : ℝ)) * Real.log (n_max : ℝ) := by
  rcases tao_block_tail_of_prop110 tao_prop_110_unconditional with ⟨X₁, hX₁_ge2, C', hC'_pos, hblock⟩
  set N_T : ℕ := ⌈X₁ ^ taoAlpha⌉₊ + 2
  set C_T : ℝ := (1 / 3 : ℝ) * C' * (2 : ℝ) ^ ((1 : ℝ) / 5) * taoAlpha
  have hC_T_pos : 0 < C_T := by
    dsimp only [C_T]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos (by norm_num) _
    have ha := taoAlpha_pos
    positivity
  refine ⟨N_T, C_T, hC_T_pos, fun n₀ k n_min n_max hn hodd hk hcyc hprim hmin_NT hmin hmax => ?_⟩
  have hX₁_gt1 : (1 : ℝ) < X₁ := lt_of_lt_of_le one_lt_two_pow_1001_tcb hX₁_ge2
  have hX₁_le_pow : X₁ ≤ X₁ ^ taoAlpha := by
    have h := Real.rpow_le_rpow_of_exponent_le (le_of_lt hX₁_gt1) (le_of_lt taoAlpha_gt_one)
    rwa [Real.rpow_one] at h
  -- Set cutoff `N₀ := n_min - 1`.
  set N₀ : ℕ := n_min - 1
  have hN₀_ge : X₁ ^ taoAlpha ≤ (N₀ : ℝ) := by
    have hnat : ⌈X₁ ^ taoAlpha⌉₊ + 1 ≤ N₀ := by dsimp only [N₀, N_T] at *; omega
    have hcast : (⌈X₁ ^ taoAlpha⌉₊ : ℝ) + 1 ≤ (N₀ : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil (X₁ ^ taoAlpha)]
  have hN₀_ge2 : (2 : ℝ) ^ 1001 ≤ (N₀ : ℝ) := le_trans hX₁_ge2 (le_trans hX₁_le_pow hN₀_ge)
  have hnmin_ge2 : (2 : ℝ) ^ 1001 ≤ (n_min : ℝ) := by
    have hle : (N₀ : ℝ) ≤ (n_min : ℝ) := Nat.cast_le.mpr (Nat.sub_le n_min 1)
    exact le_trans hN₀_ge2 hle
  have hnmin_gt1 : (1 : ℝ) < (n_min : ℝ) := lt_of_lt_of_le one_lt_two_pow_1001_tcb hnmin_ge2
  have hnmin_pos : (0 : ℝ) < (n_min : ℝ) := lt_trans zero_lt_one hnmin_gt1
  have hmin_le_max : n_min ≤ n_max := le_trans (hmin 0 hk) (hmax 0 hk)
  have hlog_min_pos : 0 < Real.log (n_min : ℝ) := Real.log_pos hnmin_gt1
  have hlog_max_ge : Real.log (n_min : ℝ) ≤ Real.log (n_max : ℝ) :=
    Real.log_le_log hnmin_pos (Nat.cast_le.mpr hmin_le_max)
  -- Define geometric block sequence `x r := (n_min : ℝ) ^ (taoAlpha ^ r)`.
  let x : ℕ → ℝ := fun r => (n_min : ℝ) ^ (taoAlpha ^ r)
  have hx_succ : ∀ r : ℕ, x (r + 1) = (x r) ^ taoAlpha := by
    intro r
    dsimp only [x]
    rw [← Real.rpow_mul (le_of_lt hnmin_pos), pow_succ]
  have hx_ge_nmin : ∀ r : ℕ, (n_min : ℝ) ≤ x r := by
    intro r
    dsimp only [x]
    have hpow1 : (1 : ℝ) ≤ taoAlpha ^ r := one_le_pow₀ (le_of_lt taoAlpha_gt_one)
    have h := Real.rpow_le_rpow_of_exponent_le (le_of_lt hnmin_gt1) hpow1
    rwa [Real.rpow_one] at h
  have hx_ge_N0 : ∀ r : ℕ, (N₀ : ℝ) ≤ x r := fun r =>
    le_trans (Nat.cast_le.mpr (Nat.sub_le n_min 1)) (hx_ge_nmin r)
  have hx_ge2 : ∀ r : ℕ, (2 : ℝ) ^ 1001 ≤ x r := fun r =>
    le_trans hnmin_ge2 (hx_ge_nmin r)
  -- Find minimal `R ≥ 1` such that `(n_max : ℝ) ≤ x R`.
  have hexR : ∃ R : ℕ, 1 ≤ R ∧ (n_max : ℝ) ≤ x R := by
    have htend : Filter.Tendsto (fun R : ℕ => taoAlpha ^ R) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt taoAlpha_gt_one
    obtain ⟨R, hR⟩ := (Filter.tendsto_atTop_atTop.mp htend) (Real.log (n_max : ℝ) / Real.log (n_min : ℝ))
    refine ⟨R + 1, by omega, ?_⟩
    have hmono : taoAlpha ^ R ≤ taoAlpha ^ (R + 1) := by
      rw [pow_succ]; nlinarith [taoAlpha_gt_one, pow_pos taoAlpha_pos R]
    have hlog_le : Real.log (n_max : ℝ) ≤ taoAlpha ^ (R + 1) * Real.log (n_min : ℝ) :=
      (div_le_iff₀ hlog_min_pos).mp (le_trans (hR R le_rfl) hmono)
    have hmax_pos : (0 : ℝ) < (n_max : ℝ) := lt_of_lt_of_le hnmin_pos (Nat.cast_le.mpr hmin_le_max)
    have hlog_x : Real.log (x (R + 1)) = taoAlpha ^ (R + 1) * Real.log (n_min : ℝ) := by
      dsimp only [x]; exact Real.log_rpow hnmin_pos _
    rw [← hlog_x] at hlog_le
    exact (Real.log_le_log_iff hmax_pos (Real.rpow_pos_of_pos hnmin_pos _)).mp hlog_le
  let R : ℕ := Nat.find hexR
  have hR_spec : 1 ≤ R ∧ (n_max : ℝ) ≤ x R := Nat.find_spec hexR
  have halphaR_bound : taoAlpha ^ R * Real.log (n_min : ℝ) ≤ taoAlpha * Real.log (n_max : ℝ) := by
    by_cases hR1 : R = 1
    · rw [hR1, pow_one]
      exact mul_le_mul_of_nonneg_left hlog_max_ge (le_of_lt taoAlpha_pos)
    · have hRge2 : 2 ≤ R := by omega
      have hnot := Nat.find_min hexR (show R - 1 < R by omega)
      push Not at hnot
      have hlt : x (R - 1) < (n_max : ℝ) := hnot (by omega)
      have hlog_lt : Real.log (x (R - 1)) < Real.log (n_max : ℝ) :=
        Real.log_lt_log (Real.rpow_pos_of_pos hnmin_pos _) hlt
      have hlog_x : Real.log (x (R - 1)) = taoAlpha ^ (R - 1) * Real.log (n_min : ℝ) := by
        dsimp only [x]; exact Real.log_rpow hnmin_pos _
      rw [hlog_x] at hlog_lt
      have hpow_split : taoAlpha ^ R = taoAlpha * taoAlpha ^ (R - 1) := by
        conv_lhs => rw [show R = (R - 1) + 1 by omega, pow_succ']
      rw [hpow_split, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_of_lt hlog_lt) (le_of_lt taoAlpha_pos)
  -- Cover the cycle `C` by the `R` geometric `logOddSet` blocks intersected with `E`.
  let E : ℕ → Prop := fun N => ∀ t : ℕ, N₀ < syracuseIter t N
  let C : Finset ℕ := (Finset.range k).image (fun j => syracuseIter j n₀)
  have hinj := syracuse_cycle_injOn hcyc hprim
  have hsum_eq : ∑ j ∈ Finset.range k, (1 : ℝ) / (syracuseIter j n₀ : ℝ) =
      ∑ y ∈ C, (1 : ℝ) / (y : ℝ) :=
    (Finset.sum_image (f := fun y : ℕ => (1 : ℝ) / (y : ℝ)) hinj).symm
  have hcover : C ⊆ (Finset.range R).biUnion (fun r => (logOddSet (x r) (x r ^ taoAlpha)).filter E) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hjlt : j < k := Finset.mem_range.mp hj
    have hy_odd : Odd (syracuseIter j n₀) := syracuseIter_odd hodd j
    have hy_E : E (syracuseIter j n₀) := by
      intro t
      rw [← syracuseIter_add, ← syracuseIter_mod_period hcyc (t + j)]
      have hge := hmin ((t + j) % k) (Nat.mod_lt _ hk)
      have hnmin_pos_nat : 1 ≤ n_min := by
        have : (1 : ℝ) < (n_min : ℝ) := hnmin_gt1
        exact_mod_cast le_of_lt this
      dsimp only [N₀]
      omega
    have hy_lo : x 0 ≤ (syracuseIter j n₀ : ℝ) := by
      dsimp only [x]; rw [pow_zero, Real.rpow_one]; exact_mod_cast hmin j hjlt
    have hy_hi : (syracuseIter j n₀ : ℝ) ≤ x R :=
      le_trans (Nat.cast_le.mpr (hmax j hjlt)) hR_spec.2
    -- Find the largest `r < R` with `x r ≤ y` (equivalently minimal `r < R` with `y ≤ x (r + 1)`).
    have hex_blk : ∃ r : ℕ, r < R ∧ (syracuseIter j n₀ : ℝ) ≤ x (r + 1) :=
      ⟨R - 1, by omega, by rwa [show R - 1 + 1 = R by omega]⟩
    let r₀ := Nat.find hex_blk
    have hr₀ := Nat.find_spec hex_blk
    have hx_le_y : x r₀ ≤ (syracuseIter j n₀ : ℝ) := by
      by_cases hr0 : r₀ = 0
      · rwa [hr0]
      · have hprev := Nat.find_min hex_blk (show r₀ - 1 < r₀ by omega)
        push Not at hprev
        have hlt := hprev (by omega)
        rw [show r₀ - 1 + 1 = r₀ by omega] at hlt
        exact le_of_lt hlt
    rw [Finset.mem_biUnion]
    refine ⟨r₀, Finset.mem_range.mpr hr₀.1, Finset.mem_filter.mpr ⟨?_, hy_E⟩⟩
    unfold logOddSet
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hx_le_y, ?_⟩, hy_odd⟩
    exact Nat.le_floor (by rw [← hx_succ r₀]; exact hr₀.2)
  -- Sum `1 / y` over the covering blocks and invoke `hblock`.
  have hsum_blocks :
      ∑ y ∈ C, (1 : ℝ) / (y : ℝ) ≤
        ∑ r ∈ Finset.range R,
          C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) * ((taoAlpha - 1) * taoAlpha ^ r * Real.log (n_min : ℝ)) := by
    have h1 : ∑ y ∈ C, (1 : ℝ) / (y : ℝ) ≤
        ∑ y ∈ (Finset.range R).biUnion (fun r => (logOddSet (x r) (x r ^ taoAlpha)).filter E),
          (1 : ℝ) / (y : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
    have h2 :
        ∑ y ∈ (Finset.range R).biUnion (fun r => (logOddSet (x r) (x r ^ taoAlpha)).filter E),
          (1 : ℝ) / (y : ℝ) ≤
        ∑ r ∈ Finset.range R,
          ∑ y ∈ (logOddSet (x r) (x r ^ taoAlpha)).filter E, (1 : ℝ) / (y : ℝ) :=
      sum_biUnion_le_sum (Finset.range R) (fun r => (logOddSet (x r) (x r ^ taoAlpha)).filter E)
        (fun y => (1 : ℝ) / (y : ℝ)) (fun _ => by positivity)
    refine le_trans (le_trans h1 h2) (Finset.sum_le_sum fun r _ => ?_)
    have hxr2 := hx_ge2 r
    have hxr4 : 4 ≤ x r := le_trans four_le_two_pow_1001 hxr2
    have hxr_mul : 2 * x r ≤ (x r) ^ taoAlpha := two_mul_le_rpow_taoAlpha hxr2
    have hS_pos : 0 < logOddSum (x r) ((x r) ^ taoAlpha) := logOddSum_pos_of_ge_four hxr4 hxr_mul
    have hrew : ∑ y ∈ (logOddSet (x r) ((x r) ^ taoAlpha)).filter E, (1 : ℝ) / (y : ℝ) =
        logOddProb (x r) ((x r) ^ taoAlpha) E * logOddSum (x r) ((x r) ^ taoAlpha) := by
      unfold logOddProb
      exact (div_mul_cancel₀ _ (ne_of_gt hS_pos)).symm
    rw [hrew]
    have hp_le := hblock N₀ hN₀_ge (x r) (hx_ge_N0 r)
    have hs_le := logOddSum_taoAlpha_le hxr2
    have hlog_xr : Real.log (x r) = taoAlpha ^ r * Real.log (n_min : ℝ) := by
      dsimp only [x]; exact Real.log_rpow hnmin_pos _
    rw [hlog_xr] at hs_le
    have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two_pow_1001_tcb hN₀_ge2)
    have hC_nn : 0 ≤ C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by positivity
    calc
      logOddProb (x r) ((x r) ^ taoAlpha) E * logOddSum (x r) ((x r) ^ taoAlpha)
          ≤ (C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))) * logOddSum (x r) ((x r) ^ taoAlpha) :=
            mul_le_mul_of_nonneg_right hp_le (le_of_lt hS_pos)
      _ ≤ (C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))) *
            ((taoAlpha - 1) * (taoAlpha ^ r * Real.log (n_min : ℝ))) :=
            mul_le_mul_of_nonneg_left hs_le hC_nn
      _ = C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) *
            ((taoAlpha - 1) * taoAlpha ^ r * Real.log (n_min : ℝ)) := by ring
  -- Evaluate the finite geometric sum `∑_{r < R} (α - 1) α^r = α^R - 1 ≤ α^R`.
  have hgeom :
      ∑ r ∈ Finset.range R, (taoAlpha - 1) * taoAlpha ^ r = taoAlpha ^ R - 1 := by
    have hrew : ∀ r : ℕ, (taoAlpha - 1) * taoAlpha ^ r = taoAlpha ^ (r + 1) - taoAlpha ^ r := by
      intro r; rw [pow_succ]; ring
    simp_rw [hrew]
    rw [Finset.sum_range_sub (fun r => taoAlpha ^ r), pow_zero]
  have hsum_eval :
      ∑ r ∈ Finset.range R,
        C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) * ((taoAlpha - 1) * taoAlpha ^ r * Real.log (n_min : ℝ)) =
      C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) * ((taoAlpha ^ R - 1) * Real.log (n_min : ℝ)) := by
    have hpull :
        ∑ r ∈ Finset.range R,
          C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) *
            ((taoAlpha - 1) * taoAlpha ^ r * Real.log (n_min : ℝ)) =
        (C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) * Real.log (n_min : ℝ)) *
          ∑ r ∈ Finset.range R, (taoAlpha - 1) * taoAlpha ^ r := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _; ring
    rw [hpull, hgeom]; ring
  rw [hsum_eval] at hsum_blocks
  -- Relate `(Real.log N₀)^(-1/5) ≤ 2^(1/5) * (Real.log n_min)^(-1/5)` via `n_min ≤ N₀^2`.
  have hlog_N0_half : (1 / 2 : ℝ) * Real.log (n_min : ℝ) ≤ Real.log (N₀ : ℝ) := by
    have hN0_ge3 : (3 : ℝ) ≤ (N₀ : ℝ) := le_trans (by norm_num) (le_trans four_le_two_pow_1001 hN₀_ge2)
    have hsq : (n_min : ℝ) ≤ (N₀ : ℝ) ^ 2 := by
      have hnat : n_min = N₀ + 1 := by
        have : 1 ≤ n_min := by
          have : (1 : ℝ) < (n_min : ℝ) := hnmin_gt1
          exact_mod_cast le_of_lt this
        dsimp only [N₀]; omega
      rw [hnat]; push_cast
      nlinarith only [hN0_ge3]
    have hlog_sq := Real.log_le_log hnmin_pos hsq
    rw [Real.log_pow] at hlog_sq
    push_cast at hlog_sq
    linarith
  have hlogN0_pos : 0 < Real.log (N₀ : ℝ) := by linarith
  have hrpow_N0 :
      (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) ≤
        (2 : ℝ) ^ ((1 : ℝ) / 5) * (Real.log (n_min : ℝ)) ^ (-(1 / 5 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < (1 / 2 : ℝ) * Real.log (n_min : ℝ))
      hlog_N0_half (by norm_num : (-(1 / 5 : ℝ)) ≤ 0)
    rw [Real.mul_rpow (by norm_num) (le_of_lt hlog_min_pos)] at h1
    have hhalf : ((1 / 2 : ℝ)) ^ (-(1 / 5 : ℝ)) = (2 : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rwa [hhalf] at h1
  have hfac_le : (taoAlpha ^ R - 1) * Real.log (n_min : ℝ) ≤ taoAlpha * Real.log (n_max : ℝ) := by
    nlinarith [halphaR_bound, hlog_min_pos]
  have hfac_nn : 0 ≤ (taoAlpha ^ R - 1) * Real.log (n_min : ℝ) := by
    have h1 : (1 : ℝ) ≤ taoAlpha ^ R := one_le_pow₀ (le_of_lt taoAlpha_gt_one)
    nlinarith [hlog_min_pos]
  have hlt_harm := syracuse_cycle_log_lt_harmonic hn hk hcyc
  rw [hsum_eq] at hlt_harm
  have hcomb :
      ∑ y ∈ C, (1 : ℝ) / (y : ℝ) ≤
        C' * ((2 : ℝ) ^ ((1 : ℝ) / 5) * (Real.log (n_min : ℝ)) ^ (-(1 / 5 : ℝ))) *
          (taoAlpha * Real.log (n_max : ℝ)) := by
    calc
      ∑ y ∈ C, (1 : ℝ) / (y : ℝ)
          ≤ C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) * ((taoAlpha ^ R - 1) * Real.log (n_min : ℝ)) :=
            hsum_blocks
      _ ≤ C' * ((2 : ℝ) ^ ((1 : ℝ) / 5) * (Real.log (n_min : ℝ)) ^ (-(1 / 5 : ℝ))) *
            ((taoAlpha ^ R - 1) * Real.log (n_min : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ hfac_nn
            exact mul_le_mul_of_nonneg_left hrpow_N0 (le_of_lt hC'_pos)
      _ ≤ C' * ((2 : ℝ) ^ ((1 : ℝ) / 5) * (Real.log (n_min : ℝ)) ^ (-(1 / 5 : ℝ))) *
            (taoAlpha * Real.log (n_max : ℝ)) := by
            apply mul_le_mul_of_nonneg_left hfac_le
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos (by norm_num) _
            have hlpos : (0 : ℝ) < (Real.log (n_min : ℝ)) ^ (-(1 / 5 : ℝ)) :=
              Real.rpow_pos_of_pos hlog_min_pos _
            positivity
  have hmul_eq :
      (1 / 3 : ℝ) * (C' * ((2 : ℝ) ^ ((1 : ℝ) / 5) * (Real.log (n_min : ℝ)) ^ (-(1 / 5 : ℝ))) *
        (taoAlpha * Real.log (n_max : ℝ))) =
      C_T * (Real.log (n_min : ℝ)) ^ (-(1 / 5 : ℝ)) * Real.log (n_max : ℝ) := by
    dsimp only [C_T]; ring
  linarith

end TaoCycleCoupling

/-!
## 4. Theorem 4.3 — Unconditional Stretched-Exponential Baker–Schneider Period Bound
-/

section BakerPeriodBound

/-- **Theorem 4.3(a) — Unconditional Baker–Schneider Minimum-vs-Period Bound**:
for EVERY nontrivial positive odd Syracuse cycle (arbitrary wave count),
`n_min < (k / 3) * Real.exp (60000 * (Nat.log2 k + 1)^4)`. -/
theorem syracuse_cycle_baker_min_lt {n₀ k n_min : ℕ}
    (hn : 0 < n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hmin_pos : 1 ≤ n_min)
    (hmin : ∀ j < k, n_min ≤ syracuseIter j n₀) :
    (n_min : ℝ) < ((k : ℝ) / 3) * Real.exp (60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) := by
  have hpow : 3 ^ k < 2 ^ syracuseExpSum k n₀ := syracuse_cycle_pow_lt hk hcyc
  have hbaker := linear_form_log2_log3_baker_unconditional (k := k) (S := syracuseExpSum k n₀)
    hk hpow
  have hharm := syracuse_cycle_log_lt_harmonic hn hk hcyc
  have hmin_rpos : (0 : ℝ) < (n_min : ℝ) := by exact_mod_cast hmin_pos
  have hsum_le : ∑ j ∈ Finset.range k, (1 : ℝ) / (syracuseIter j n₀ : ℝ) ≤
      (k : ℝ) / (n_min : ℝ) := by
    calc
      ∑ j ∈ Finset.range k, (1 : ℝ) / (syracuseIter j n₀ : ℝ)
          ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) / (n_min : ℝ) := by
            apply Finset.sum_le_sum
            intro j hj
            exact one_div_le_one_div_of_le hmin_rpos (Nat.cast_le.mpr (hmin j (Finset.mem_range.mp hj)))
      _ = (k : ℝ) / (n_min : ℝ) := by simp [div_eq_mul_inv]
  have hlt : Real.exp (-(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) <
      ((k : ℝ) / 3) / (n_min : ℝ) := by
    have h1 : (1 / 3 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / (syracuseIter j n₀ : ℝ) ≤
        ((k : ℝ) / 3) / (n_min : ℝ) := by
      have : (1 / 3 : ℝ) * ((k : ℝ) / (n_min : ℝ)) = ((k : ℝ) / 3) / (n_min : ℝ) := by ring
      linarith [mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    linarith
  have hmul : (n_min : ℝ) * Real.exp (-(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) <
      (k : ℝ) / 3 := by
    have h := (lt_div_iff₀ hmin_rpos).mp hlt
    linarith
  have hexp_pos : 0 < Real.exp (60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) := Real.exp_pos _
  have hprod := mul_lt_mul_of_pos_right hmul hexp_pos
  have hcancel :
      (n_min : ℝ) * Real.exp (-(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) *
        Real.exp (60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) = (n_min : ℝ) := by
    rw [mul_assoc, ← Real.exp_add]
    have : -(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4 +
        60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4 = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  rwa [hcancel] at hprod

/-- **Theorem 4.3(b) — Unconditional Stretched-Exponential Period Lower Bound**:
for EVERY nontrivial positive odd Syracuse cycle with `1 ≤ n_min ≤ n_j`,
`(Real.log n_min / 60001) ^ (1 / 4) < Nat.log2 k + 1`. -/
theorem syracuse_cycle_baker_period_lower {n₀ k n_min : ℕ}
    (hn : 0 < n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hmin_pos : 1 ≤ n_min)
    (hmin : ∀ j < k, n_min ≤ syracuseIter j n₀) :
    (Real.log (n_min : ℝ) / 60001) ^ ((1 : ℝ) / 4) < ((Nat.log2 k + 1 : ℕ) : ℝ) := by
  have hlt := syracuse_cycle_baker_min_lt hn hk hcyc hmin_pos hmin
  have hmin_rpos : (0 : ℝ) < (n_min : ℝ) := by exact_mod_cast hmin_pos
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlog_lt : Real.log (n_min : ℝ) <
      Real.log ((k : ℝ) / 3) + 60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4 := by
    have h1 := Real.log_lt_log hmin_rpos hlt
    rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
    exact h1
  -- Bound `Real.log (k / 3) ≤ Real.log k < (Nat.log2 k + 1) ≤ (Nat.log2 k + 1)^4`.
  have hk_lt_pow : k < 2 ^ (Nat.log2 k + 1) := Nat.lt_log2_self
  have hlog_k_lt : Real.log (k : ℝ) < ((Nat.log2 k + 1 : ℕ) : ℝ) := by
    have hcast : (k : ℝ) < (2 : ℝ) ^ (Nat.log2 k + 1) := by exact_mod_cast hk_lt_pow
    have h1 := Real.log_lt_log hk_rpos hcast
    rw [Real.log_pow] at h1
    have hlog2_lt1 : Real.log 2 < 1 := by
      have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
        have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
      have h2e : (2 : ℝ) < Real.exp 1 := by
        have hsq : (3 / 2 : ℝ) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hhalf 2
        have hexp2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        rw [hexp2] at hsq
        linarith [show (2 : ℝ) < (3 / 2 : ℝ) ^ 2 by norm_num]
      have := Real.log_lt_log (by norm_num) h2e
      rwa [Real.log_exp] at this
    have hpos_m : (0 : ℝ) < ((Nat.log2 k + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hlog_div3_le : Real.log ((k : ℝ) / 3) ≤ Real.log (k : ℝ) :=
    Real.log_le_log (by positivity) (by linarith)
  set m : ℝ := ((Nat.log2 k + 1 : ℕ) : ℝ)
  have hm_ge1 : 1 ≤ m := by dsimp only [m]; push_cast; linarith
  have hm_le_m4 : m ≤ m ^ 4 := by
    have hm2 : m ≤ m ^ 2 := by nlinarith
    have hm4 : m ^ 2 ≤ m ^ 4 := by nlinarith
    linarith
  have hlog_60001 : Real.log (n_min : ℝ) < 60001 * m ^ 4 := by linarith
  have hdiv_lt : Real.log (n_min : ℝ) / 60001 < m ^ 4 := (div_lt_iff₀ (by norm_num)).mpr (by linarith)
  have hlog_nn : 0 ≤ Real.log (n_min : ℝ) / 60001 := by
    have : 0 ≤ Real.log (n_min : ℝ) := Real.log_nonneg (by exact_mod_cast hmin_pos)
    positivity
  have hrpow := Real.rpow_lt_rpow hlog_nn hdiv_lt (by norm_num : (0 : ℝ) < 1 / 4)
  have hm_rpow : (m ^ 4) ^ ((1 : ℝ) / 4) = m := by
    have hcast : m ^ 4 = m ^ (4 : ℝ) := by norm_cast
    rw [hcast, ← Real.rpow_mul (by linarith : 0 ≤ m)]
    norm_num
  rwa [hm_rpow] at hrpow

end BakerPeriodBound

/-!
## 5. Theorem 4.4 — Exponential Sparsity of Cycle Numerators Modulo `D = 2^S - 3^k`
-/

section NumeratorSparsity

open scoped Classical

/-- Exact cycle numerator `∑_{j=0}^{k-1} 3^{k - 1 - j} * 2^{A_j}` associated with a subset
`s ⊆ {1, ..., S - 1}` of `k - 1` positive ascent positions (`A_0 = 0 < A_1 < ... < A_{k-1}`). -/
def cycleNumeratorOfSet (k : ℕ) (s : Finset ℕ) : ℕ :=
  let t := (insert 0 s).sort (· ≤ ·)
  ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ (t.getD j 0)

/-- The finite set of all cycle numerator residues in `ZMod (2^S - 3^k)` realized by strictly
increasing ascent vectors `0 = A_0 < A_1 < ... < A_{k-1} < S`. -/
def cycleNumeratorResidues (k S : ℕ) : Finset (ZMod (2 ^ S - 3 ^ k)) :=
  ((Finset.Ioo 0 S).powersetCard (k - 1)).image (fun s => (cycleNumeratorOfSet k s : ZMod (2 ^ S - 3 ^ k)))

theorem card_cycleNumeratorResidues_le_choose (k S : ℕ) :
    (cycleNumeratorResidues k S).card ≤ (S - 1).choose (k - 1) := by
  unfold cycleNumeratorResidues
  calc
    (((Finset.Ioo 0 S).powersetCard (k - 1)).image _).card
        ≤ ((Finset.Ioo 0 S).powersetCard (k - 1)).card := Finset.card_image_le
    _ = (Finset.Ioo 0 S).card.choose (k - 1) := Finset.card_powersetCard _ _
    _ = (S - 1).choose (k - 1) := by simp

/-- Rational `x = 10/27` binomial bound: for `1 ≤ k`, `3^k < 2^S`, and `2^(S - 1) < 3^k`,
`(S - 1).choose (k - 1) / 3^k ≤ (27 / 10) * (95 / 100)^k`. -/
private theorem choose_div_three_pow_le {k S : ℕ}
    (hk : 1 ≤ k) (hlo : 3 ^ k < 2 ^ S) (hhi : 2 ^ (S - 1) < 3 ^ k) :
    (((S - 1).choose (k - 1) : ℕ) : ℝ) / (3 : ℝ) ^ k ≤
      (27 / 10 : ℝ) * (95 / 100 : ℝ) ^ k := by
  have hk_le_S : k ≤ S := by
    by_contra hgt
    push Not at hgt
    have h1 : 2 ^ S ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (le_of_lt hgt)
    have h2 : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  -- Pure-integer upper bound `17 * (S - 1) < 27 * k` from `3^17 < 2^27`.
  have h17S : 17 * S ≤ 27 * k + 16 := by
    have hpow17 : (2 ^ (S - 1)) ^ 17 < (3 ^ k) ^ 17 := Nat.pow_lt_pow_left hhi (by decide)
    have h3_17 : 3 ^ 17 < 2 ^ 27 := by norm_num
    have hpowk : (3 ^ 17) ^ k < (2 ^ 27) ^ k := Nat.pow_lt_pow_left h3_17 (by omega)
    have h2lhs : 2 ^ (17 * (S - 1)) < 2 ^ (27 * k) := by
      calc
        2 ^ (17 * (S - 1)) = (2 ^ (S - 1)) ^ 17 := by rw [Nat.mul_comm, pow_mul]
        _ < (3 ^ k) ^ 17 := hpow17
        _ = (3 ^ 17) ^ k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
        _ < (2 ^ 27) ^ k := hpowk
        _ = 2 ^ (27 * k) := by rw [← pow_mul]
    have hlt : 17 * (S - 1) < 27 * k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2lhs
    omega
  -- Binomial Chernoff bound with `p = 17/27`, `1 - p = 10/27`.
  have hbinom_term :
      (((S - 1).choose (k - 1) : ℕ) : ℝ) * ((17 / 27 : ℝ) ^ (k - 1)) * ((10 / 27 : ℝ) ^ (S - k)) ≤ 1 := by
    have hadd := add_pow (17 / 27 : ℝ) (10 / 27 : ℝ) (S - 1)
    have h1 : (17 / 27 : ℝ) + 10 / 27 = 1 := by norm_num
    rw [h1, one_pow] at hadd
    have hmem : k - 1 ∈ Finset.range (S - 1 + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum
      (f := fun m => (17 / 27 : ℝ) ^ m * (10 / 27 : ℝ) ^ (S - 1 - m) * ((S - 1).choose m : ℝ))
      (fun m _ => by positivity) hmem
    have hsub : S - 1 - (k - 1) = S - k := by omega
    rw [hsub] at hle
    linarith
  have hchoose_le :
      (((S - 1).choose (k - 1) : ℕ) : ℝ) ≤
        (17 / 27 : ℝ) * ((10 / 17 : ℝ) ^ k) * ((27 / 10 : ℝ) ^ S) := by
    have hrew :
        (17 / 27 : ℝ) * ((10 / 17 : ℝ) ^ k) * ((27 / 10 : ℝ) ^ S) *
          ((17 / 27 : ℝ) ^ (k - 1)) * ((10 / 27 : ℝ) ^ (S - k)) = 1 := by
      set a := k - 1
      set b := S - k
      have hk_eq : k = a + 1 := by dsimp only [a]; omega
      have hS_eq : S = b + (a + 1) := by dsimp only [a, b]; omega
      have hmul1 : (10 / 17 : ℝ) ^ a * (17 / 27 : ℝ) ^ a = (10 / 27 : ℝ) ^ a := by
        rw [← mul_pow]; norm_num
      have hmul2 : (27 / 10 : ℝ) ^ b * (10 / 27 : ℝ) ^ b = 1 := by
        rw [← mul_pow]; norm_num
      have hmul3 : (27 / 10 : ℝ) ^ a * (10 / 27 : ℝ) ^ a = 1 := by
        rw [← mul_pow]; norm_num
      rw [hS_eq, hk_eq]
      rw [pow_add (27 / 10 : ℝ) b (a + 1), pow_succ (10 / 17 : ℝ) a, pow_succ (27 / 10 : ℝ) a]
      calc
        (17 / 27 : ℝ) * ((10 / 17 : ℝ) ^ a * (10 / 17 : ℝ)) *
            ((27 / 10 : ℝ) ^ b * ((27 / 10 : ℝ) ^ a * (27 / 10 : ℝ))) *
            (17 / 27 : ℝ) ^ a * (10 / 27 : ℝ) ^ b
            = ((17 / 27 : ℝ) * (10 / 17 : ℝ) * (27 / 10 : ℝ)) *
              ((27 / 10 : ℝ) ^ b * (10 / 27 : ℝ) ^ b) *
              ((27 / 10 : ℝ) ^ a * ((10 / 17 : ℝ) ^ a * (17 / 27 : ℝ) ^ a)) := by ring
        _ = 1 := by rw [hmul1, hmul2, hmul3]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hbinom_term (by positivity : (0 : ℝ) ≤ (17 / 27 : ℝ) * ((10 / 17 : ℝ) ^ k) * ((27 / 10 : ℝ) ^ S))
    have hlhs_eq :
        (17 / 27 : ℝ) * ((10 / 17 : ℝ) ^ k) * ((27 / 10 : ℝ) ^ S) *
          ((((S - 1).choose (k - 1) : ℕ) : ℝ) * (17 / 27 : ℝ) ^ (k - 1) * (10 / 27 : ℝ) ^ (S - k)) =
        (((S - 1).choose (k - 1) : ℕ) : ℝ) := by
      calc
        (17 / 27 : ℝ) * ((10 / 17 : ℝ) ^ k) * ((27 / 10 : ℝ) ^ S) *
            ((((S - 1).choose (k - 1) : ℕ) : ℝ) * (17 / 27 : ℝ) ^ (k - 1) * (10 / 27 : ℝ) ^ (S - k))
            = (((S - 1).choose (k - 1) : ℕ) : ℝ) *
              ((17 / 27 : ℝ) * ((10 / 17 : ℝ) ^ k) * ((27 / 10 : ℝ) ^ S) *
                (17 / 27 : ℝ) ^ (k - 1) * (10 / 27 : ℝ) ^ (S - k)) := by ring
        _ = (((S - 1).choose (k - 1) : ℕ) : ℝ) := by rw [hrew, mul_one]
    linarith
  -- Compare 17th powers purely rationally using `17 * S ≤ 27 * k + 16`.
  have hrat17 : ((17 / 27 : ℝ) * ((10 / 17 : ℝ) ^ k) * ((27 / 10 : ℝ) ^ S) / (3 : ℝ) ^ k) ^ 17 ≤
      ((27 / 10 : ℝ) * (95 / 100 : ℝ) ^ k) ^ 17 := by
    have hbase : (10 / 17 : ℝ) ^ 17 * (27 / 10 : ℝ) ^ 27 / (3 : ℝ) ^ 17 ≤ (95 / 100 : ℝ) ^ 17 := by
      norm_num
    have hpre : (17 / 27 : ℝ) ^ 17 * (27 / 10 : ℝ) ^ 16 ≤ (27 / 10 : ℝ) ^ 17 := by
      norm_num
    have hS_pow : (27 / 10 : ℝ) ^ (17 * S) ≤ (27 / 10 : ℝ) ^ (27 * k + 16) :=
      pow_le_pow_right₀ (by norm_num) h17S
    have hlhs :
        ((17 / 27 : ℝ) * ((10 / 17 : ℝ) ^ k) * ((27 / 10 : ℝ) ^ S) / (3 : ℝ) ^ k) ^ 17 =
        (17 / 27 : ℝ) ^ 17 * ((10 / 17 : ℝ) ^ 17) ^ k * (27 / 10 : ℝ) ^ (17 * S) / ((3 : ℝ) ^ 17) ^ k := by
      rw [div_pow, mul_pow, mul_pow]
      have hA : ((10 / 17 : ℝ) ^ k) ^ 17 = ((10 / 17 : ℝ) ^ 17) ^ k := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
      have hB : ((27 / 10 : ℝ) ^ S) ^ 17 = (27 / 10 : ℝ) ^ (17 * S) := by
        rw [← pow_mul, Nat.mul_comm]
      have hC : ((3 : ℝ) ^ k) ^ 17 = ((3 : ℝ) ^ 17) ^ k := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
      rw [hA, hB, hC]
    rw [hlhs]
    have hmid_eq :
        (17 / 27 : ℝ) ^ 17 * ((10 / 17 : ℝ) ^ 17) ^ k * (27 / 10 : ℝ) ^ (27 * k + 16) /
            ((3 : ℝ) ^ 17) ^ k =
        ((17 / 27 : ℝ) ^ 17 * (27 / 10 : ℝ) ^ 16) *
          ((10 / 17 : ℝ) ^ 17 * (27 / 10 : ℝ) ^ 27 / (3 : ℝ) ^ 17) ^ k := by
      rw [pow_add, pow_mul,
          div_pow ((10 / 17 : ℝ) ^ 17 * (27 / 10 : ℝ) ^ 27) ((3 : ℝ) ^ 17) k,
          mul_pow ((10 / 17 : ℝ) ^ 17) ((27 / 10 : ℝ) ^ 27) k]
      ring
    calc
      (17 / 27 : ℝ) ^ 17 * ((10 / 17 : ℝ) ^ 17) ^ k * (27 / 10 : ℝ) ^ (17 * S) / ((3 : ℝ) ^ 17) ^ k
          ≤ (17 / 27 : ℝ) ^ 17 * ((10 / 17 : ℝ) ^ 17) ^ k * (27 / 10 : ℝ) ^ (27 * k + 16) /
              ((3 : ℝ) ^ 17) ^ k := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hS_pow (by positivity)
      _ = ((17 / 27 : ℝ) ^ 17 * (27 / 10 : ℝ) ^ 16) *
            ((10 / 17 : ℝ) ^ 17 * (27 / 10 : ℝ) ^ 27 / (3 : ℝ) ^ 17) ^ k := hmid_eq
      _ ≤ (27 / 10 : ℝ) ^ 17 * ((95 / 100 : ℝ) ^ 17) ^ k := by
            apply mul_le_mul hpre (pow_le_pow_left₀ (by positivity) hbase k) (by positivity) (by positivity)
      _ = ((27 / 10 : ℝ) * (95 / 100 : ℝ) ^ k) ^ 17 := by
            rw [mul_pow, ← pow_mul, Nat.mul_comm 17 k, pow_mul]
  have hdiv_le :
      (17 / 27 : ℝ) * ((10 / 17 : ℝ) ^ k) * ((27 / 10 : ℝ) ^ S) / (3 : ℝ) ^ k ≤
        (27 / 10 : ℝ) * (95 / 100 : ℝ) ^ k := by
    by_contra hgt
    push Not at hgt
    have h17 := pow_lt_pow_left₀ hgt (by positivity) (by decide : 17 ≠ 0)
    linarith
  have h1 := div_le_div_of_nonneg_right hchoose_le (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ k)
  linarith

/-- **Theorem 4.4(a) — Unconditional Exponential Sparsity of Cycle Numerators Modulo `D = 2^S - 3^k`**:
for EVERY `k ≥ 1` and canonical minimal exponent `S` (`2^(S - 1) < 3^k < 2^S`), the density of
realizable cycle numerator residues in `ZMod (2^S - 3^k)` is bounded unconditionally by
`(27 / 10) * (95 / 100)^k * exp(60000 * (Nat.log2 k + 1)^4)`. -/
theorem syracuse_cycle_numerator_density_le {k S : ℕ}
    (hk : 1 ≤ k) (hlo : 3 ^ k < 2 ^ S) (hhi : 2 ^ (S - 1) < 3 ^ k) :
    ((cycleNumeratorResidues k S).card : ℝ) / ((2 ^ S - 3 ^ k : ℕ) : ℝ) ≤
      (27 / 10 : ℝ) * (95 / 100 : ℝ) ^ k *
        Real.exp (60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) := by
  have hS : 1 ≤ S := by
    by_contra h0
    have hS0 : S = 0 := by omega
    subst hS0
    have : 3 ^ k ≥ 3 := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
    omega
  have hD_pos : (0 : ℝ) < ((2 ^ S - 3 ^ k : ℕ) : ℝ) := by
    have : 0 < 2 ^ S - 3 ^ k := by omega
    exact_mod_cast this
  have hD_cast : ((2 ^ S - 3 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ k := by
    rw [Nat.cast_sub (le_of_lt hlo)]
    push_cast; rfl
  have hbaker := abs_two_pow_sub_three_pow_lower_bound (k := k) (S := S) hk hS
  have h3_lt_2 : (3 : ℝ) ^ k < (2 : ℝ) ^ S := by exact_mod_cast hlo
  rw [min_eq_right (le_of_lt h3_lt_2), abs_of_pos (by linarith), ← hD_cast] at hbaker
  have hcard : ((cycleNumeratorResidues k S).card : ℝ) ≤ (((S - 1).choose (k - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_cycleNumeratorResidues_le_choose k S)
  have hchoose := choose_div_three_pow_le hk hlo hhi
  have hexp_pos : 0 < Real.exp (60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) := Real.exp_pos _
  have hinv_D :
      1 / ((2 ^ S - 3 ^ k : ℕ) : ℝ) ≤
        Real.exp (60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) / (3 : ℝ) ^ k := by
    rw [div_le_div_iff₀ hD_pos (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hbaker (le_of_lt hexp_pos)
    have hcancel :
        (3 : ℝ) ^ k * Real.exp (-(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) *
          Real.exp (60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) = (3 : ℝ) ^ k := by
      rw [mul_assoc, ← Real.exp_add]
      have : -(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4 +
          60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4 = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    linarith
  calc
    ((cycleNumeratorResidues k S).card : ℝ) / ((2 ^ S - 3 ^ k : ℕ) : ℝ)
        ≤ (((S - 1).choose (k - 1) : ℕ) : ℝ) * (1 / ((2 ^ S - 3 ^ k : ℕ) : ℝ)) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hcard (le_of_lt hD_pos)
    _ ≤ (((S - 1).choose (k - 1) : ℕ) : ℝ) *
          (Real.exp (60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) / (3 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hinv_D (Nat.cast_nonneg _)
    _ = ((((S - 1).choose (k - 1) : ℕ) : ℝ) / (3 : ℝ) ^ k) *
          Real.exp (60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) := by ring
    _ ≤ (27 / 10 : ℝ) * (95 / 100 : ℝ) ^ k *
          Real.exp (60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right hchoose (le_of_lt hexp_pos)

private theorem poly_four_le_two_pow {m : ℕ} (hm : 44 ≤ m) :
    2400000 * (m + 1) ^ 4 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 := by
      have ha : (m + 2) ^ 4 =
          (m + 1) ^ 4 + 4 * (m + 1) ^ 3 + 6 * (m + 1) ^ 2 + 4 * (m + 1) + 1 := by ring
      have hb : 4 * (m + 1) ^ 3 + 6 * (m + 1) ^ 2 + 4 * (m + 1) + 1 ≤ (m + 1) ^ 4 := by
        have h1 : 1 ≤ m + 1 := by omega
        have h2 : (m + 1) ^ 2 ≤ (m + 1) ^ 3 := by
          rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
        have h3 : 15 * (m + 1) ^ 3 ≤ (m + 1) ^ 4 := by
          rw [show (m + 1) ^ 4 = (m + 1) * (m + 1) ^ 3 by ring]
          exact Nat.mul_le_mul_right ((m + 1) ^ 3) (by omega)
        have h4 : m + 1 ≤ (m + 1) ^ 2 := by
          rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
      omega
    calc
      2400000 * (m + 1 + 1) ^ 4 = 2400000 * (m + 2) ^ 4 := rfl
      _ ≤ 2400000 * (2 * (m + 1) ^ 4) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (2400000 * (m + 1) ^ 4) := by ring
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

/-- **Theorem 4.4(b) — Unconditional Asymptotic Vanishing of Cycle Numerator Density**:
at the canonical minimal exponent `S(k) = Nat.log2 (3^k) + 1`, the density of all cycle numerator
residues modulo `2^(S(k)) - 3^k` converges to `0` as `k → ∞`. -/
theorem syracuse_cycle_numerator_density_tendsto_zero :
    Filter.Tendsto
      (fun k : ℕ =>
        ((cycleNumeratorResidues k (Nat.log2 (3 ^ k) + 1)).card : ℝ) /
          ((2 ^ (Nat.log2 (3 ^ k) + 1) - 3 ^ k : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  -- Upper envelope `(27/10) * exp(-k / 40) → 0` for `k ≥ 2^44`.
  have henv : Filter.Tendsto (fun k : ℕ => (27 / 10 : ℝ) * Real.exp (-(k : ℝ) / 40))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => -(k : ℝ) / 40) Filter.atTop Filter.atBot := by
      have hmul := tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by norm_num : (-(1 / 40 : ℝ)) < 0)
      refine hmul.congr fun k => ?_
      ring
    have h2 := Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul (27 / 10 : ℝ)
  refine squeeze_zero' (Filter.Eventually.of_forall fun k => by positivity) ?_ henv
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ 44, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (by decide) hk
  set S := Nat.log2 (3 ^ k) + 1
  have hlo : 3 ^ k < 2 ^ S := Nat.lt_log2_self
  have hhi : 2 ^ (S - 1) < 3 ^ k := by
    have hle : 2 ^ Nat.log2 (3 ^ k) ≤ 3 ^ k := Nat.log2_self_le (by positivity)
    have h3ge : 3 ≤ 3 ^ k := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hk1)
    have hlog_ge1 : 1 ≤ Nat.log2 (3 ^ k) := (Nat.le_log2 (by positivity)).mpr (by omega)
    have hne : 2 ^ Nat.log2 (3 ^ k) ≠ 3 ^ k := by
      intro heq
      have hev : (2 ^ Nat.log2 (3 ^ k)) % 2 = 0 := by
        rw [show Nat.log2 (3 ^ k) = (Nat.log2 (3 ^ k) - 1) + 1 by omega, pow_succ']
        exact Nat.mul_mod_right 2 _
      have hodd3 : (3 ^ k) % 2 = 1 := by
        have haux : ∀ t : ℕ, (3 ^ t) % 2 = 1 := by
          intro t
          induction t with
          | zero => simp
          | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
        exact haux k
      omega
    have hSsub : S - 1 = Nat.log2 (3 ^ k) := by dsimp only [S]; omega
    rw [hSsub]
    omega
  have hdens := syracuse_cycle_numerator_density_le hk1 hlo hhi
  have h95 : (95 / 100 : ℝ) ^ k ≤ Real.exp (-(k : ℝ) / 20) := by
    have h1 : (95 / 100 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 20 : ℝ))
      linarith
    calc
      (95 / 100 : ℝ) ^ k ≤ (Real.exp (-(1 / 20 : ℝ))) ^ k :=
        pow_le_pow_left₀ (by norm_num) h1 k
      _ = Real.exp (-(k : ℝ) / 20) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hlog2_ge : 44 ≤ Nat.log2 k := (Nat.le_log2 (by omega)).mpr hk
  have hpow_le_k : 2 ^ Nat.log2 k ≤ k := Nat.log2_self_le (by omega)
  have hpoly : 2400000 * (Nat.log2 k + 1) ^ 4 ≤ k :=
    le_trans (poly_four_le_two_pow hlog2_ge) hpow_le_k
  have hpoly_real : 60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4 ≤ (k : ℝ) / 40 := by
    have hcast : (2400000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4 ≤ (k : ℝ) := by
      exact_mod_cast hpoly
    linarith
  have hcomb :
      (95 / 100 : ℝ) ^ k * Real.exp (60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
        Real.exp (-(k : ℝ) / 40) := by
    calc
      (95 / 100 : ℝ) ^ k * Real.exp (60000 * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4)
          ≤ Real.exp (-(k : ℝ) / 20) * Real.exp ((k : ℝ) / 40) :=
            mul_le_mul h95 (Real.exp_le_exp.mpr hpoly_real) (le_of_lt (Real.exp_pos _))
              (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(k : ℝ) / 40) := by rw [← Real.exp_add]; congr 1; ring
  have hfinal := mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 27 / 10)
  linarith

end NumeratorSparsity

/-!
## 6. Exact Cyclic-Shift Collapse Identity (R1)
-/

section CyclicShiftCollapse

/-- Prefix valuation sum starting at shift `r` for `m` steps. -/
def shiftExpSum (a : ℕ → ℕ) (r m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, a (r + i)

/-- Cycle numerator starting at cyclic shift `r` for length `k`. -/
def shiftNumerator (a : ℕ → ℕ) (k r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ shiftExpSum a r j

private theorem shiftExpSum_succ_shift (a : ℕ → ℕ) (r j : ℕ) :
    shiftExpSum a r (j + 1) = a r + shiftExpSum a (r + 1) j := by
  unfold shiftExpSum
  rw [Finset.sum_range_succ']
  simp only [Nat.add_zero]
  rw [Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  omega

private theorem shiftExpSum_periodic {a : ℕ → ℕ} {k : ℕ}
    (hper : ∀ j : ℕ, a (j + k) = a j) (r : ℕ) :
    shiftExpSum a r k = shiftExpSum a 0 k := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hstep : shiftExpSum a (r + 1) k + a r = shiftExpSum a r k + a (r + k) := by
      have h1 : shiftExpSum a r (k + 1) = shiftExpSum a r k + a (r + k) := by
        unfold shiftExpSum; exact Finset.sum_range_succ _ k
      have h2 := shiftExpSum_succ_shift a r k
      omega
    rw [hper r] at hstep
    omega

/-- **Exact Cyclic-Shift Identity (R1)**:
for any `k`-periodic valuation sequence `a` (`k ≥ 1`),
`2 ^ (a r) * shiftNumerator a k (r + 1) + 3 ^ k = 3 * shiftNumerator a k r + 2 ^ S`. -/
theorem syracuse_cycle_shift_eq {a : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hper : ∀ j : ℕ, a (j + k) = a j) (r : ℕ) :
    2 ^ (a r) * shiftNumerator a k (r + 1) + 3 ^ k =
      3 * shiftNumerator a k r + 2 ^ shiftExpSum a 0 k := by
  have hk_eq : k = (k - 1) + 1 := by omega
  -- Expand `3 * shiftNumerator a k r` by splitting off `j = 0`.
  have hlhs_expand :
      3 * shiftNumerator a k r =
        3 ^ k + 2 ^ (a r) * ∑ i ∈ Finset.range (k - 1),
          3 ^ (k - 1 - i) * 2 ^ shiftExpSum a (r + 1) i := by
    unfold shiftNumerator
    conv_lhs => rw [hk_eq, Finset.sum_range_succ']
    rw [Nat.mul_add, Finset.mul_sum, Finset.mul_sum]
    have h0 : 3 * (3 ^ ((k - 1) + 1 - 1 - 0) * 2 ^ shiftExpSum a r 0) = 3 ^ k := by
      simp only [shiftExpSum, Finset.range_zero, Finset.sum_empty, pow_zero, mul_one]
      rw [show (k - 1) + 1 - 1 - 0 = k - 1 by omega, ← pow_succ', show k - 1 + 1 = k by omega]
    rw [h0, Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hilt : i < k - 1 := Finset.mem_range.mp hi
    rw [shiftExpSum_succ_shift a r i, pow_add]
    have hexp : (k - 1) + 1 - 1 - (i + 1) + 1 = k - 1 - i := by omega
    calc
      3 * (3 ^ ((k - 1) + 1 - 1 - (i + 1)) * (2 ^ a r * 2 ^ shiftExpSum a (r + 1) i))
          = 2 ^ a r * ((3 * 3 ^ ((k - 1) + 1 - 1 - (i + 1))) * 2 ^ shiftExpSum a (r + 1) i) := by
            ring
      _ = 2 ^ a r * (3 ^ (k - 1 - i) * 2 ^ shiftExpSum a (r + 1) i) := by
            rw [← pow_succ', hexp]
  -- Expand `2 ^ (a r) * shiftNumerator a k (r + 1)` by splitting off `i = k - 1`.
  have hrhs_expand :
      2 ^ (a r) * shiftNumerator a k (r + 1) =
        2 ^ (a r) * (∑ i ∈ Finset.range (k - 1), 3 ^ (k - 1 - i) * 2 ^ shiftExpSum a (r + 1) i) +
          2 ^ shiftExpSum a 0 k := by
    unfold shiftNumerator
    conv_lhs => rw [hk_eq, Finset.sum_range_succ]
    rw [Nat.mul_add]
    have hfirst :
        ∑ i ∈ Finset.range (k - 1), 3 ^ (k - 1 + 1 - 1 - i) * 2 ^ shiftExpSum a (r + 1) i =
        ∑ i ∈ Finset.range (k - 1), 3 ^ (k - 1 - i) * 2 ^ shiftExpSum a (r + 1) i := by
      apply Finset.sum_congr rfl
      intro i _
      have hexp : k - 1 + 1 - 1 - i = k - 1 - i := by omega
      rw [hexp]
    have hsecond :
        2 ^ a r * (3 ^ (k - 1 + 1 - 1 - (k - 1)) * 2 ^ shiftExpSum a (r + 1) (k - 1)) =
          2 ^ shiftExpSum a 0 k := by
      have hzero : k - 1 + 1 - 1 - (k - 1) = 0 := by omega
      rw [hzero, pow_zero, one_mul, ← pow_add, ← shiftExpSum_succ_shift,
          show k - 1 + 1 = k by omega, shiftExpSum_periodic hper r]
    rw [hfirst, hsecond]
  omega

/-- **Exact Collapse Corollary (R1)**:
writing `D := 2^S - 3^k` (with `3^k < 2^S`), simultaneous cyclic divisibility collapses identically
to the single congruence `D ∣ W_0`: `D ∣ shiftNumerator a k 0 ↔ ∀ r, D ∣ shiftNumerator a k r`. -/
theorem syracuse_cycle_shift_dvd_iff {a : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hper : ∀ j : ℕ, a (j + k) = a j)
    (hpow : 3 ^ k < 2 ^ shiftExpSum a 0 k) :
    (2 ^ shiftExpSum a 0 k - 3 ^ k) ∣ shiftNumerator a k 0 ↔
      ∀ r : ℕ, (2 ^ shiftExpSum a 0 k - 3 ^ k) ∣ shiftNumerator a k r := by
  set S := shiftExpSum a 0 k
  set D := 2 ^ S - 3 ^ k
  have hS : 1 ≤ S := by
    by_contra h0
    have hS0 : S = 0 := by omega
    rw [hS0] at hpow
    have : 3 ≤ 3 ^ k := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
    omega
  have hcop2 : Nat.Coprime D 2 := by
    rw [Nat.coprime_two_right, Nat.odd_iff]
    have h2S : (2 ^ S) % 2 = 0 := by
      rw [show S = (S - 1) + 1 by omega, pow_succ']; exact Nat.mul_mod_right 2 _
    have h3k : (3 ^ k) % 2 = 1 := by
      have haux : ∀ t : ℕ, (3 ^ t) % 2 = 1 := by
        intro t
        induction t with
        | zero => simp
        | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
      exact haux k
    omega
  have hcop3 : Nat.Coprime D 3 := by
    rw [Nat.coprime_comm]
    refine Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr ?_
    intro hdvd
    have h3k : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
    have h2S : 3 ∣ 2 ^ S := by
      have hadd : D + 3 ^ k = 2 ^ S := Nat.sub_add_cancel (le_of_lt hpow)
      rw [← hadd]
      exact dvd_add hdvd h3k
    have h32 : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h2S
    omega
  constructor
  · intro h0 r
    induction r with
    | zero => exact h0
    | succ r ih =>
      have hid := syracuse_cycle_shift_eq hk hper r
      have heq : 2 ^ (a r) * shiftNumerator a k (r + 1) = 3 * shiftNumerator a k r + D := by
        dsimp only [D, S] at *; omega
      have hdvd_rhs : D ∣ 2 ^ (a r) * shiftNumerator a k (r + 1) := by
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_right ih 3) (dvd_refl D)
      exact (hcop2.pow_right (a r)).dvd_of_dvd_mul_left hdvd_rhs
  · intro hall
    exact hall 0

end CyclicShiftCollapse

/-!
## 7. Law 5.1 — Valuation-Variance vs Logarithmic-Amplitude Bound (Purely Real-Elementary)
-/

section ValuationVarianceBound

/-- Elementary real-only periodic difference-square bound:
for any `y : ℕ → ℝ` with `y k = y 0` and `∀ j < k, y_min ≤ y j ≤ y_max`,
`∑ j ∈ range k, (y (j + 1) - y j)^2 ≤ k * (y_max - y_min)^2`. -/
private theorem sum_periodic_diff_sq_le {k : ℕ} {y : ℕ → ℝ} {y_min y_max : ℝ}
    (hper : y k = y 0)
    (hlo : ∀ j < k, y_min ≤ y j) (hhi : ∀ j < k, y j ≤ y_max) :
    ∑ j ∈ Finset.range k, (y (j + 1) - y j) ^ 2 ≤ (k : ℝ) * (y_max - y_min) ^ 2 := by
  let μ : ℝ := (y_min + y_max) / 2
  let z : ℕ → ℝ := fun j => y j - μ
  have hz_per : z k = z 0 := by simp [z, hper]
  have hz_sq_le : ∀ j < k, (z j) ^ 2 ≤ ((y_max - y_min) / 2) ^ 2 := by
    intro j hj
    have h1 := hlo j hj
    have h2 := hhi j hj
    dsimp only [z, μ]
    nlinarith
  have hshift : ∑ j ∈ Finset.range k, (z (j + 1)) ^ 2 = ∑ j ∈ Finset.range k, (z j) ^ 2 := by
    cases k with
    | zero => simp
    | succ k' =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ', hz_per, add_comm]
  have hstep :
      ∑ j ∈ Finset.range k, (y (j + 1) - y j) ^ 2 ≤
        4 * ∑ j ∈ Finset.range k, (z j) ^ 2 := by
    have h1 :
        ∑ j ∈ Finset.range k, (y (j + 1) - y j) ^ 2 ≤
          ∑ j ∈ Finset.range k, (2 * (z (j + 1)) ^ 2 + 2 * (z j) ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      have hdiff : y (j + 1) - y j = z (j + 1) - z j := by dsimp only [z]; ring
      rw [hdiff]
      nlinarith [sq_nonneg (z (j + 1) + z j)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hshift] at h1
    linarith
  have hsum_z : ∑ j ∈ Finset.range k, (z j) ^ 2 ≤ (k : ℝ) * ((y_max - y_min) / 2) ^ 2 := by
    calc
      ∑ j ∈ Finset.range k, (z j) ^ 2
          ≤ ∑ _j ∈ Finset.range k, ((y_max - y_min) / 2) ^ 2 := by
            apply Finset.sum_le_sum
            intro j hj
            exact hz_sq_le j (Finset.mem_range.mp hj)
      _ = (k : ℝ) * ((y_max - y_min) / 2) ^ 2 := by simp
  nlinarith

/-- Elementary finite-sum `ℓ²` triangle inequality:
if `∑ u_j^2 ≤ A^2` and `∑ v_j^2 ≤ B^2` (`A, B ≥ 0`), then `∑ (u_j + v_j)^2 ≤ (A + B)^2`. -/
private theorem sum_add_sq_le_sq_add {s : Finset ℕ} {u v : ℕ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∑ j ∈ s, (u j) ^ 2 ≤ A ^ 2) (hv : ∑ j ∈ s, (v j) ^ 2 ≤ B ^ 2) :
    ∑ j ∈ s, (u j + v j) ^ 2 ≤ (A + B) ^ 2 := by
  have hcs : (∑ j ∈ s, u j * v j) ^ 2 ≤ (∑ j ∈ s, (u j) ^ 2) * (∑ j ∈ s, (v j) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s u v
  have hprod : (∑ j ∈ s, (u j) ^ 2) * (∑ j ∈ s, (v j) ^ 2) ≤ (A * B) ^ 2 := by
    have : (A * B) ^ 2 = A ^ 2 * B ^ 2 := by ring
    rw [this]
    exact mul_le_mul hu hv (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg A)
  have huv_le : ∑ j ∈ s, u j * v j ≤ A * B := by
    by_contra hgt
    push Not at hgt
    have hsq : (A * B) ^ 2 < (∑ j ∈ s, u j * v j) ^ 2 := by nlinarith [mul_nonneg hA hB]
    linarith
  have hexp : ∑ j ∈ s, (u j + v j) ^ 2 =
      (∑ j ∈ s, (u j) ^ 2) + 2 * (∑ j ∈ s, u j * v j) + (∑ j ∈ s, (v j) ^ 2) := by
    have hterm : ∀ j, (u j + v j) ^ 2 = (u j) ^ 2 + 2 * (u j * v j) + (v j) ^ 2 := fun j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  nlinarith

/-- **Law 5.1(a) — Unconditional Valuation-Variance vs Logarithmic-Amplitude Bound**:
for EVERY positive odd Syracuse cycle with `1 ≤ n_min ≤ n_j ≤ n_max`,
`(1 / k) * ∑_{j < k} (a_j - S/k)^2 ≤ (log_2(n_max / n_min) + 1 / (3 * n_min * log 2))^2`. -/
theorem syracuse_cycle_val_variance_le_log_amp_sq {n₀ k n_min n_max : ℕ}
    (hn : 0 < n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hmin_pos : 1 ≤ n_min)
    (hmin : ∀ j < k, n_min ≤ syracuseIter j n₀)
    (hmax : ∀ j < k, syracuseIter j n₀ ≤ n_max) :
    ((1 : ℝ) / (k : ℝ)) *
        ∑ j ∈ Finset.range k,
          ((syracuseVal (syracuseIter j n₀) : ℝ) - (syracuseExpSum k n₀ : ℝ) / (k : ℝ)) ^ 2 ≤
      (Real.log ((n_max : ℝ) / (n_min : ℝ)) / Real.log 2 +
        1 / (3 * (n_min : ℝ) * Real.log 2)) ^ 2 := by
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hmin_rpos : (0 : ℝ) < (n_min : ℝ) := by exact_mod_cast hmin_pos
  have hmin_le_max : n_min ≤ n_max := le_trans (hmin 0 hk) (hmax 0 hk)
  have hmax_rpos : (0 : ℝ) < (n_max : ℝ) := by exact_mod_cast (lt_of_lt_of_le hmin_pos hmin_le_max)
  let y : ℕ → ℝ := fun j => Real.log (syracuseIter j n₀ : ℝ) / Real.log 2
  let eps : ℕ → ℝ := fun j => Real.log (1 + 1 / (3 * (syracuseIter j n₀ : ℝ))) / Real.log 2
  let epsBar : ℝ := (∑ j ∈ Finset.range k, eps j) / (k : ℝ)
  let aBar : ℝ := (syracuseExpSum k n₀ : ℝ) / (k : ℝ)
  -- Express `log 3 / log 2 = aBar - epsBar` from `syracuse_cycle_log_eq`.
  have hlog3_eq : Real.log 3 / Real.log 2 = aBar - epsBar := by
    have hlog := syracuse_cycle_log_eq hn hcyc
    have heps_sum : ∑ j ∈ Finset.range k, eps j =
        (∑ j ∈ Finset.range k, Real.log (1 + 1 / (3 * (syracuseIter j n₀ : ℝ)))) / Real.log 2 := by
      dsimp only [eps]
      rw [← Finset.sum_div]
    dsimp only [aBar, epsBar]
    rw [heps_sum, ← hlog]
    field_simp [ne_of_gt hk_rpos, ne_of_gt hlog2_pos]
    ring
  -- One-step logarithmic identity: `a_j - aBar = -(y(j+1) - y j) + (eps j - epsBar)`.
  have hstep_eq : ∀ j : ℕ,
      (syracuseVal (syracuseIter j n₀) : ℝ) - aBar =
        -(y (j + 1) - y j) + (eps j - epsBar) := by
    intro j
    have hnj_pos : (0 : ℝ) < (syracuseIter j n₀ : ℝ) := Nat.cast_pos.mpr (syracuseIter_pos hn j)
    have hnj1_pos : (0 : ℝ) < (syracuseIter (j + 1) n₀ : ℝ) :=
      Nat.cast_pos.mpr (syracuseIter_pos hn (j + 1))
    have hmul_nat : 2 ^ syracuseVal (syracuseIter j n₀) * syracuseIter (j + 1) n₀ =
        3 * syracuseIter j n₀ + 1 := by
      rw [syracuseIter_succ']
      exact syracuseVal_mul_syracuseStep (syracuseIter j n₀)
    have hmul_real :
        (2 : ℝ) ^ syracuseVal (syracuseIter j n₀) * (syracuseIter (j + 1) n₀ : ℝ) =
          3 * (syracuseIter j n₀ : ℝ) * (1 + 1 / (3 * (syracuseIter j n₀ : ℝ))) := by
      have hcast :
          ((2 ^ syracuseVal (syracuseIter j n₀) * syracuseIter (j + 1) n₀ : ℕ) : ℝ) =
            ((3 * syracuseIter j n₀ + 1 : ℕ) : ℝ) := congrArg Nat.cast hmul_nat
      push_cast at hcast
      rw [hcast]
      field_simp [ne_of_gt hnj_pos]
    have hlog := congrArg Real.log hmul_real
    rw [Real.log_mul (by positivity) (ne_of_gt hnj1_pos), Real.log_pow,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (ne_of_gt hnj_pos)] at hlog
    have hdiv := congrArg (· / Real.log 2) hlog
    have hlhs :
        ((syracuseVal (syracuseIter j n₀) : ℝ) * Real.log 2 + Real.log (syracuseIter (j + 1) n₀ : ℝ)) /
          Real.log 2 = (syracuseVal (syracuseIter j n₀) : ℝ) + y (j + 1) := by
      dsimp only [y]; field_simp [ne_of_gt hlog2_pos]
    have hrhs :
        (Real.log 3 + Real.log (syracuseIter j n₀ : ℝ) +
            Real.log (1 + 1 / (3 * (syracuseIter j n₀ : ℝ)))) / Real.log 2 =
          Real.log 3 / Real.log 2 + y j + eps j := by
      dsimp only [y, eps]; ring
    rw [hlhs, hrhs, hlog3_eq] at hdiv
    linarith
  -- Apply `sum_periodic_diff_sq_le` to `u j = -(y(j+1) - y j)`.
  have hu_le :
      ∑ j ∈ Finset.range k, (-(y (j + 1) - y j)) ^ 2 ≤
        (Real.sqrt (k : ℝ) * (Real.log ((n_max : ℝ) / (n_min : ℝ)) / Real.log 2)) ^ 2 := by
    have hper : y k = y 0 := by simp [y, hcyc]
    have hlo : ∀ j < k, Real.log (n_min : ℝ) / Real.log 2 ≤ y j := fun j hj =>
      div_le_div_of_nonneg_right
        (Real.log_le_log hmin_rpos (Nat.cast_le.mpr (hmin j hj))) (le_of_lt hlog2_pos)
    have hhi : ∀ j < k, y j ≤ Real.log (n_max : ℝ) / Real.log 2 := fun j hj =>
      div_le_div_of_nonneg_right
        (Real.log_le_log (Nat.cast_pos.mpr (syracuseIter_pos hn j)) (Nat.cast_le.mpr (hmax j hj)))
        (le_of_lt hlog2_pos)
    have hper_sq := sum_periodic_diff_sq_le hper hlo hhi
    have hsub : Real.log (n_max : ℝ) / Real.log 2 - Real.log (n_min : ℝ) / Real.log 2 =
        Real.log ((n_max : ℝ) / (n_min : ℝ)) / Real.log 2 := by
      rw [Real.log_div (ne_of_gt hmax_rpos) (ne_of_gt hmin_rpos)]; ring
    rw [hsub] at hper_sq
    have hneg : ∑ j ∈ Finset.range k, (-(y (j + 1) - y j)) ^ 2 =
        ∑ j ∈ Finset.range k, (y (j + 1) - y j) ^ 2 := by
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hneg, mul_pow, Real.sq_sqrt (le_of_lt hk_rpos)]
    exact hper_sq
  -- Bound `∑ (eps j - epsBar)^2 ≤ k * (1 / (3 * n_min * log 2))^2`.
  let E_max : ℝ := 1 / (3 * (n_min : ℝ) * Real.log 2)
  have hE_pos : 0 < E_max := by dsimp only [E_max]; positivity
  have heps_bounds : ∀ j < k, 0 ≤ eps j ∧ eps j ≤ E_max := by
    intro j hj
    have hj_ge : (n_min : ℝ) ≤ (syracuseIter j n₀ : ℝ) := Nat.cast_le.mpr (hmin j hj)
    have hj_pos : (0 : ℝ) < (syracuseIter j n₀ : ℝ) := lt_of_lt_of_le hmin_rpos hj_ge
    refine ⟨div_nonneg (Real.log_nonneg (by
      have : (0 : ℝ) < 1 / (3 * (syracuseIter j n₀ : ℝ)) := by positivity
      linarith)) (le_of_lt hlog2_pos), ?_⟩
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (syracuseIter j n₀ : ℝ)))
    have h2 : 1 / (3 * (syracuseIter j n₀ : ℝ)) ≤ 1 / (3 * (n_min : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    dsimp only [eps, E_max]
    calc
      Real.log (1 + 1 / (3 * (syracuseIter j n₀ : ℝ))) / Real.log 2
          ≤ (1 / (3 * (syracuseIter j n₀ : ℝ))) / Real.log 2 :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2_pos)
      _ ≤ (1 / (3 * (n_min : ℝ))) / Real.log 2 :=
            div_le_div_of_nonneg_right h2 (le_of_lt hlog2_pos)
      _ = 1 / (3 * (n_min : ℝ) * Real.log 2) := by ring
  have hepsBar_bounds : 0 ≤ epsBar ∧ epsBar ≤ E_max := by
    dsimp only [epsBar]
    constructor
    · exact div_nonneg
        (Finset.sum_nonneg fun j hj => (heps_bounds j (Finset.mem_range.mp hj)).1)
        (le_of_lt hk_rpos)
    · rw [div_le_iff₀ hk_rpos]
      calc
        ∑ j ∈ Finset.range k, eps j ≤ ∑ _j ∈ Finset.range k, E_max :=
          Finset.sum_le_sum fun j hj => (heps_bounds j (Finset.mem_range.mp hj)).2
        _ = (k : ℝ) * E_max := by simp
        _ = E_max * (k : ℝ) := by ring
  have hv_le :
      ∑ j ∈ Finset.range k, (eps j - epsBar) ^ 2 ≤ (Real.sqrt (k : ℝ) * E_max) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hk_rpos)]
    calc
      ∑ j ∈ Finset.range k, (eps j - epsBar) ^ 2
          ≤ ∑ _j ∈ Finset.range k, E_max ^ 2 := by
            apply Finset.sum_le_sum
            intro j hj
            have ⟨h0, h1⟩ := heps_bounds j (Finset.mem_range.mp hj)
            nlinarith [hepsBar_bounds.1, hepsBar_bounds.2]
      _ = (k : ℝ) * E_max ^ 2 := by simp
  -- Combine via `sum_add_sq_le_sq_add` and divide by `k`.
  have hamp_nn : 0 ≤ Real.log ((n_max : ℝ) / (n_min : ℝ)) / Real.log 2 := by
    have hge1 : (1 : ℝ) ≤ (n_max : ℝ) / (n_min : ℝ) :=
      (one_le_div hmin_rpos).mpr (Nat.cast_le.mpr hmin_le_max)
    exact div_nonneg (Real.log_nonneg hge1) (le_of_lt hlog2_pos)
  have hsum_comb := sum_add_sq_le_sq_add
    (mul_nonneg (Real.sqrt_nonneg _) hamp_nn)
    (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hE_pos))
    hu_le hv_le
  have hrew_sum :
      ∑ j ∈ Finset.range k,
        ((syracuseVal (syracuseIter j n₀) : ℝ) - (syracuseExpSum k n₀ : ℝ) / (k : ℝ)) ^ 2 =
      ∑ j ∈ Finset.range k, (-(y (j + 1) - y j) + (eps j - epsBar)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hstep_eq j]
  rw [hrew_sum]
  have hrhs_eq :
      (Real.sqrt (k : ℝ) * (Real.log ((n_max : ℝ) / (n_min : ℝ)) / Real.log 2) +
          Real.sqrt (k : ℝ) * E_max) ^ 2 =
      (k : ℝ) * (Real.log ((n_max : ℝ) / (n_min : ℝ)) / Real.log 2 + E_max) ^ 2 := by
    rw [← mul_add, mul_pow, Real.sq_sqrt (le_of_lt hk_rpos)]
  rw [hrhs_eq] at hsum_comb
  have hmul := mul_le_mul_of_nonneg_left hsum_comb (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  have hcancel :
      (1 / (k : ℝ)) * ((k : ℝ) * (Real.log ((n_max : ℝ) / (n_min : ℝ)) / Real.log 2 + E_max) ^ 2) =
      (Real.log ((n_max : ℝ) / (n_min : ℝ)) / Real.log 2 + E_max) ^ 2 := by
    field_simp [ne_of_gt hk_rpos]
  rwa [hcancel] at hmul

/-- Exact algebraic variance identity separating `{1, 2}` from large halvings `a_j ≥ 3`. -/
theorem syracuse_cycle_val_variance_eq_excess {n₀ k : ℕ} (hodd : Odd n₀) (hk : 0 < k) :
    ((1 : ℝ) / (k : ℝ)) *
        ∑ j ∈ Finset.range k,
          ((syracuseVal (syracuseIter j n₀) : ℝ) - (syracuseExpSum k n₀ : ℝ) / (k : ℝ)) ^ 2 =
      ((syracuseExpSum k n₀ : ℝ) / (k : ℝ) - 1) * (2 - (syracuseExpSum k n₀ : ℝ) / (k : ℝ)) +
        ((1 : ℝ) / (k : ℝ)) *
          ∑ j ∈ (Finset.range k).filter (fun j => 3 ≤ syracuseVal (syracuseIter j n₀)),
            ((syracuseVal (syracuseIter j n₀) : ℝ) - 1) *
              ((syracuseVal (syracuseIter j n₀) : ℝ) - 2) := by
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set aBar : ℝ := (syracuseExpSum k n₀ : ℝ) / (k : ℝ)
  have hsum_a : ∑ j ∈ Finset.range k, (syracuseVal (syracuseIter j n₀) : ℝ) = (k : ℝ) * aBar := by
    have hnat : (∑ j ∈ Finset.range k, syracuseVal (syracuseIter j n₀)) = syracuseExpSum k n₀ :=
      (syracuseExpSum_eq_sum k n₀).symm
    have hcast : ∑ j ∈ Finset.range k, (syracuseVal (syracuseIter j n₀) : ℝ) =
        (syracuseExpSum k n₀ : ℝ) := by exact_mod_cast hnat
    rw [hcast]
    dsimp only [aBar]
    field_simp [ne_of_gt hk_rpos]
  have hsplit_all :
      ∑ j ∈ Finset.range k, ((syracuseVal (syracuseIter j n₀) : ℝ) - aBar) ^ 2 =
        (k : ℝ) * ((aBar - 1) * (2 - aBar)) +
          ∑ j ∈ Finset.range k,
            ((syracuseVal (syracuseIter j n₀) : ℝ) - 1) *
              ((syracuseVal (syracuseIter j n₀) : ℝ) - 2) := by
    have hterm : ∀ j : ℕ,
        ((syracuseVal (syracuseIter j n₀) : ℝ) - aBar) ^ 2 =
          ((syracuseVal (syracuseIter j n₀) : ℝ) - 1) *
            ((syracuseVal (syracuseIter j n₀) : ℝ) - 2) +
          (3 - 2 * aBar) * (syracuseVal (syracuseIter j n₀) : ℝ) + (aBar ^ 2 - 2) := by
      intro j; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    rw [hsum_a]
    ring
  -- On `j ∈ range k` with `a_j < 3`, since `a_j ≥ 1` (odd iterates), `a_j ∈ {1, 2}` so `(a_j-1)(a_j-2)=0`.
  have hfilt :
      ∑ j ∈ Finset.range k,
          ((syracuseVal (syracuseIter j n₀) : ℝ) - 1) *
            ((syracuseVal (syracuseIter j n₀) : ℝ) - 2) =
        ∑ j ∈ (Finset.range k).filter (fun j => 3 ≤ syracuseVal (syracuseIter j n₀)),
          ((syracuseVal (syracuseIter j n₀) : ℝ) - 1) *
            ((syracuseVal (syracuseIter j n₀) : ℝ) - 2) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hnot
    simp only [Finset.mem_filter, hj, true_and, not_le] at hnot
    have hge1 : 1 ≤ syracuseVal (syracuseIter j n₀) :=
      syracuseVal_pos_of_odd (syracuseIter_odd hodd j)
    have h12 : syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = 2 := by
      omega
    rcases h12 with h | h <;> simp [h]
  rw [hsplit_all, hfilt, mul_add]
  congr 1
  field_simp [ne_of_gt hk_rpos]

/-- **Law 5.1(b) — Large-Halving Lower Bound on Logarithmic Amplitude**:
large halvings `a_j ≥ 3` quantitatively force large logarithmic amplitude `log_2(n_max / n_min)`. -/
theorem syracuse_cycle_log_amp_ge_sqrt_excess {n₀ k n_min n_max : ℕ}
    (hn : 0 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hmin_pos : 1 ≤ n_min)
    (hmin : ∀ j < k, n_min ≤ syracuseIter j n₀)
    (hmax : ∀ j < k, syracuseIter j n₀ ≤ n_max) :
    Real.sqrt
        (((syracuseExpSum k n₀ : ℝ) / (k : ℝ) - 1) * (2 - (syracuseExpSum k n₀ : ℝ) / (k : ℝ)) +
          ((1 : ℝ) / (k : ℝ)) *
            ∑ j ∈ (Finset.range k).filter (fun j => 3 ≤ syracuseVal (syracuseIter j n₀)),
              ((syracuseVal (syracuseIter j n₀) : ℝ) - 1) *
                ((syracuseVal (syracuseIter j n₀) : ℝ) - 2)) -
        1 / (3 * (n_min : ℝ) * Real.log 2) ≤
      Real.log ((n_max : ℝ) / (n_min : ℝ)) / Real.log 2 := by
  have hvar := syracuse_cycle_val_variance_le_log_amp_sq hn hk hcyc hmin_pos hmin hmax
  rw [syracuse_cycle_val_variance_eq_excess hodd hk] at hvar
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hmin_rpos : (0 : ℝ) < (n_min : ℝ) := by exact_mod_cast hmin_pos
  have hmin_le_max : n_min ≤ n_max := le_trans (hmin 0 hk) (hmax 0 hk)
  have hrhs_nn : 0 ≤ Real.log ((n_max : ℝ) / (n_min : ℝ)) / Real.log 2 +
      1 / (3 * (n_min : ℝ) * Real.log 2) := by
    have hge1 : (1 : ℝ) ≤ (n_max : ℝ) / (n_min : ℝ) :=
      (one_le_div hmin_rpos).mpr (Nat.cast_le.mpr hmin_le_max)
    have h1 : 0 ≤ Real.log ((n_max : ℝ) / (n_min : ℝ)) / Real.log 2 :=
      div_nonneg (Real.log_nonneg hge1) (le_of_lt hlog2_pos)
    positivity
  have hsqrt := Real.sqrt_le_sqrt hvar
  rw [Real.sqrt_sq hrhs_nn] at hsqrt
  linarith

end ValuationVarianceBound

/-!
## 8. Law 5.2 — Exact `+1`-Positivity Dual Ballot-Excursion Law
-/

section DualBallotExcursion

private theorem syracuseExpSum_add_eq (j m n : ℕ) :
    syracuseExpSum (j + m) n = syracuseExpSum j n + syracuseExpSum m (syracuseIter j n) := by
  rw [syracuseExpSum_eq_sum, syracuseExpSum_eq_sum, syracuseExpSum_eq_sum, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm j i, syracuseIter_add]

/-- **Law 5.2(a) — `+1` Ballot-Excursion Law from `n_max`**:
if a positive odd Syracuse cycle is rotated to start at its maximum (`∀ j < k, n_j ≤ n₀`), then
`3 ^ j < 2 ^ syracuseExpSum j n₀` for EVERY `1 ≤ j ≤ k`. (Fails on `3n - 1`!) -/
theorem syracuse_cycle_ballot_excursion_from_max {n₀ k : ℕ}
    (hn : 0 < n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hmax : ∀ j < k, syracuseIter j n₀ ≤ n₀) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k → 3 ^ j < 2 ^ syracuseExpSum j n₀ := by
  intro j hj1 hjk
  by_cases hjeq : j = k
  · subst hjeq
    exact syracuse_cycle_pow_lt hk hcyc
  · have hjlt : j < k := by omega
    have haff := syracuse_affine j n₀
    have hnum_pos : 0 < syracuseNum j n₀ := syracuseNum_pos hj1
    have hnj_pos : 0 < syracuseIter j n₀ := syracuseIter_pos hn j
    have hnj_le : syracuseIter j n₀ ≤ n₀ := hmax j hjlt
    have hmul_lt : 3 ^ j * syracuseIter j n₀ < 2 ^ syracuseExpSum j n₀ * syracuseIter j n₀ := by
      have h1 : 3 ^ j * syracuseIter j n₀ ≤ 3 ^ j * n₀ := Nat.mul_le_mul_left _ hnj_le
      omega
    exact Nat.lt_of_mul_lt_mul_right hmul_lt

/-- **Law 5.2(b) — `+1` Ballot-Excursion Law from `n_min`**:
if a positive odd Syracuse cycle is rotated to start at its minimum (`∀ j < k, n₀ ≤ n_j`), then
`3 ^ (k - j) < 2 ^ (syracuseExpSum k n₀ - syracuseExpSum j n₀)` for EVERY `j < k`.
(Fails on `3n - 1`!) -/
theorem syracuse_cycle_ballot_excursion_from_min {n₀ k : ℕ}
    (_hn : 0 < n₀) (hcyc : syracuseIter k n₀ = n₀)
    (hmin : ∀ j < k, n₀ ≤ syracuseIter j n₀) :
    ∀ j : ℕ, j < k →
      3 ^ (k - j) < 2 ^ (syracuseExpSum k n₀ - syracuseExpSum j n₀) := by
  intro j hjlt
  have hsplit_exp : syracuseExpSum k n₀ =
      syracuseExpSum j n₀ + syracuseExpSum (k - j) (syracuseIter j n₀) := by
    have hk_eq : k = j + (k - j) := (Nat.add_sub_cancel' (le_of_lt hjlt)).symm
    conv_lhs => rw [hk_eq]
    exact syracuseExpSum_add_eq j (k - j) n₀
  have hsub_exp : syracuseExpSum k n₀ - syracuseExpSum j n₀ =
      syracuseExpSum (k - j) (syracuseIter j n₀) := by omega
  rw [hsub_exp]
  have haff := syracuse_affine (k - j) (syracuseIter j n₀)
  have hiter_eq : syracuseIter (k - j) (syracuseIter j n₀) = n₀ := by
    rw [← syracuseIter_add, Nat.sub_add_cancel (le_of_lt hjlt), hcyc]
  rw [hiter_eq] at haff
  have hnum_pos : 0 < syracuseNum (k - j) (syracuseIter j n₀) := syracuseNum_pos (by omega)
  have hnj_ge : n₀ ≤ syracuseIter j n₀ := hmin j hjlt
  have hmul_lt : 3 ^ (k - j) * n₀ < 2 ^ syracuseExpSum (k - j) (syracuseIter j n₀) * n₀ := by
    have h1 : 3 ^ (k - j) * n₀ ≤ 3 ^ (k - j) * syracuseIter j n₀ := Nat.mul_le_mul_left _ hnj_ge
    omega
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

end DualBallotExcursion

end
