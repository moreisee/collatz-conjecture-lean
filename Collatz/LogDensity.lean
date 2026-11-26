module

public import Collatz.Density
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic Density, Syracuse Pullback Invariance, `L^(1/2)` Contraction, and Tao's `3`-adic Walk

Building on `Collatz.Density` (Terras 1976 & Korec 1994), this file formalizes the core
logarithmic-density and `3`-adic Syracuse random-walk machinery underlying Tao (2019):

1. **Harmonic Sums & Logarithmic Density**: `harmonicSum`, `logWeight`, `HasLogDensityZero`,
   `HasLogDensityOne`, divergence `harmonicSum_tendsto_atTop`, and dilation stability
   `harmonicSum_mul_ratio_tendsto_one`.
2. **Abel Summation Comparison Theorem**: exact summation-by-parts identity `logWeight_eq_abel_sum`,
   `hasLogDensityZero_of_hasNatDensityZero`, `hasLogDensityOne_of_hasNatDensityOne`, lifting
   Terras (1976) and Korec (1994) unconditionally to logarithmic density `1`.
3. **Exact Dilation, Affine, Collatz, and Syracuse Pullback Invariance**:
   - `hasLogDensityZero_image_mul_iff`: `HasLogDensityZero A ↔ HasLogDensityZero {m | ∃ n, A n ∧ m = c * n}`.
   - `hasLogDensityZero_preimage_mul` & `hasLogDensityZero_preimage_mul_iff`.
   - `hasLogDensityZero_affine_preimage`, `hasLogDensityZero_collatzIter_preimage`,
     `hasLogDensityZero_compIter_preimage`, `hasLogDensityOne_compIter_preimage`.
   - **Infinite-to-one Syracuse pullback**: `hasLogDensityZero_syracuseStep_preimage`,
     `hasLogDensityZero_syracuseIter_preimage`, `hasLogDensityOne_syracuseIter_preimage`.
4. **Exact `L^(1/2)` Transfer-Operator Contraction & Exponential Terras Tail Bound**:
   exact identity `(∑ r : Fin (2^k), √(3^(compOddCount k r) / 2^k)) / 2^k = ((1 + √3)/(2√2))^k`
   with `ρ(1/2) = (1 + √3)/(2√2) < 1`, upgrading Chebyshev's `O(1/k)` Terras bound to exponential
   decay `≤ ((1 + √3)/(2√2))^k ≈ 0.965926^k`.
5. **Tao's `3`-adic Syracuse Random Walk — Exact Finite-Time Nilpotent Mixing on `ZMod (3^m)`**:
   exact pathwise `3^k` contraction, exact realization of `syracuseIter`, exact finite rational
   geometric Markov operator `syrMarkov m`, exact finite-time nilpotent mixing
   `(syrMarkov m)^[k] p = syrMeasure m` for all `k ≥ m`, stationarity, uniqueness, vanishing on
   multiples of `3`, and explicit evaluation `μ₁ = (0, 1/3, 2/3)`.
-/

@[expose] public section

/-!
## 1. Harmonic Sums and Logarithmic Density Foundations
-/

/-- The `N`-th harmonic number `H(N) = ∑_{1 ≤ n ≤ N} 1/n`. -/
noncomputable def harmonicSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)

section HarmonicAndLogDensity

open scoped Classical

/-- The logarithmic weight `∑_{n ∈ [1, N], A n} 1/n` of a predicate `A : ℕ → Prop`. -/
noncomputable def logWeight (A : ℕ → Prop) (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter A, (1 : ℝ) / (n : ℝ)

/-- `A` has natural asymptotic density `0`. -/
def HasNatDensityZero (A : ℕ → Prop) : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (((Finset.Icc 1 N).filter A).card : ℝ) / (N : ℝ))
    Filter.atTop (nhds 0)

/-- `A` has logarithmic density `0`. -/
def HasLogDensityZero (A : ℕ → Prop) : Prop :=
  Filter.Tendsto (fun N : ℕ => logWeight A N / harmonicSum N) Filter.atTop (nhds 0)

/-- `A` has logarithmic density `1`. -/
def HasLogDensityOne (A : ℕ → Prop) : Prop :=
  Filter.Tendsto (fun N : ℕ => logWeight A N / harmonicSum N) Filter.atTop (nhds 1)

theorem harmonicSum_zero : harmonicSum 0 = 0 := by
  simp [harmonicSum]

theorem harmonicSum_one : harmonicSum 1 = 1 := by
  simp [harmonicSum]

theorem harmonicSum_succ (N : ℕ) :
    harmonicSum (N + 1) = harmonicSum N + (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  unfold harmonicSum
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

theorem harmonicSum_mono {M N : ℕ} (h : M ≤ N) : harmonicSum M ≤ harmonicSum N := by
  unfold harmonicSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · intro x _ _
    positivity

theorem harmonicSum_pos {N : ℕ} (hN : 1 ≤ N) : 0 < harmonicSum N := by
  calc
    (0 : ℝ) < 1 := by norm_num
    _ = harmonicSum 1 := harmonicSum_one.symm
    _ ≤ harmonicSum N := harmonicSum_mono hN

theorem harmonicSum_pow_two_ge (k : ℕ) : 1 + (k : ℝ) / 2 ≤ harmonicSum (2 ^ k) := by
  induction k with
  | zero =>
    simp [harmonicSum_one]
  | succ k ih =>
    have hsplit : Finset.Icc 1 (2 ^ (k + 1)) =
        Finset.Icc 1 (2 ^ k) ∪ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ k)) (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    have hblock : (1 : ℝ) / 2 ≤
        ∑ n ∈ (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) : Finset ℕ), (1 : ℝ) / (n : ℝ) := by
      have hcard : (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) : Finset ℕ).card = 2 ^ k := by
        rw [Nat.card_Icc]
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
        omega
      have hle :
          ∑ _n ∈ (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) : Finset ℕ),
            (1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) ≤
          ∑ n ∈ (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) : Finset ℕ), (1 : ℝ) / (n : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle_R : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hn.2
        exact one_div_le_one_div_of_le hn_pos hle_R
      rw [Finset.sum_const, nsmul_eq_mul, hcard] at hle
      have hval : ((2 ^ k : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) = 1 / 2 := by
        have h2 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
          push_cast [pow_succ]; ring
        have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        rw [h2]
        field_simp [hne]
      linarith
    have hsum : harmonicSum (2 ^ (k + 1)) =
        harmonicSum (2 ^ k) +
          ∑ n ∈ (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) : Finset ℕ), (1 : ℝ) / (n : ℝ) := by
      unfold harmonicSum
      rw [hsplit, Finset.sum_union hdisj]
    rw [hsum]
    push_cast
    linarith

/-- Harmonic sums diverge to `+∞`. -/
theorem harmonicSum_tendsto_atTop : Filter.Tendsto harmonicSum Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B)
  refine ⟨2 ^ k, fun N hN => ?_⟩
  have h1 := harmonicSum_pow_two_ge k
  have h2 := harmonicSum_mono hN
  linarith

/-- Scale-shift bound: for all `c ≥ 1` and `N ≥ 1`, `H(c * N) - H(N) ≤ c`. -/
theorem harmonicSum_mul_sub_le {c N : ℕ} (hc : 1 ≤ c) (hN : 1 ≤ N) :
    harmonicSum (c * N) - harmonicSum N ≤ (c : ℝ) := by
  have hle : N ≤ c * N := Nat.le_mul_of_pos_left N hc
  have hsplit : Finset.Icc 1 (c * N) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (c * N) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (c * N)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have hdiff : harmonicSum (c * N) - harmonicSum N =
      ∑ n ∈ Finset.Icc (N + 1) (c * N), (1 : ℝ) / (n : ℝ) := by
    unfold harmonicSum
    rw [hsplit, Finset.sum_union hdisj]
    ring
  rw [hdiff]
  have hcard : (Finset.Icc (N + 1) (c * N)).card = c * N - N := by
    rw [Nat.card_Icc]; omega
  have hbound : ∑ n ∈ Finset.Icc (N + 1) (c * N), (1 : ℝ) / (n : ℝ) ≤
      ∑ _n ∈ Finset.Icc (N + 1) (c * N), (1 : ℝ) / (N : ℝ) := by
    apply Finset.sum_le_sum
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    exact one_div_le_one_div_of_le hN_pos (Nat.cast_le.mpr (by omega))
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hbound
  have hsub_le : ((c * N - N : ℕ) : ℝ) ≤ (c : ℝ) * (N : ℝ) := by
    have : c * N - N ≤ c * N := Nat.sub_le _ _
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  calc
    ∑ n ∈ Finset.Icc (N + 1) (c * N), (1 : ℝ) / (n : ℝ)
        ≤ ((c * N - N : ℕ) : ℝ) * ((1 : ℝ) / (N : ℝ)) := hbound
    _ ≤ ((c : ℝ) * (N : ℝ)) * ((1 : ℝ) / (N : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hsub_le (by positivity)
    _ = (c : ℝ) := by field_simp [ne_of_gt hN_pos]

/-- Dilation invariance of harmonic sums: `H(c * N) / H(N) → 1` for every `c > 0`. -/
theorem harmonicSum_mul_ratio_tendsto_one {c : ℕ} (hc : 0 < c) :
    Filter.Tendsto (fun N : ℕ => harmonicSum (c * N) / harmonicSum N) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop_atTop.mp harmonicSum_tendsto_atTop) ((c : ℝ) / ε + 1)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hHN_pos : 0 < harmonicSum N := harmonicSum_pos hN1
  have hHN_big : (c : ℝ) / ε < harmonicSum N := by
    have := hN₀ N (le_trans (le_max_left _ _) hN)
    linarith
  have hmono : harmonicSum N ≤ harmonicSum (c * N) := harmonicSum_mono (Nat.le_mul_of_pos_left N hc)
  have hsub := harmonicSum_mul_sub_le hc hN1
  rw [Real.dist_eq]
  have hrew : harmonicSum (c * N) / harmonicSum N - 1 =
      (harmonicSum (c * N) - harmonicSum N) / harmonicSum N := by
    field_simp [ne_of_gt hHN_pos]
  rw [hrew, abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hHN_pos))]
  rw [div_lt_iff₀ hHN_pos]
  have h1 : (c : ℝ) < ε * harmonicSum N := by
    have := (div_lt_iff₀ hε).mp hHN_big
    linarith
  linarith

theorem logWeight_nonneg (A : ℕ → Prop) (N : ℕ) : 0 ≤ logWeight A N := by
  unfold logWeight
  apply Finset.sum_nonneg
  intro n _
  positivity

theorem logWeight_le_harmonicSum (A : ℕ → Prop) (N : ℕ) : logWeight A N ≤ harmonicSum N := by
  unfold logWeight harmonicSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)

theorem logWeight_add_compl (A : ℕ → Prop) (N : ℕ) :
    logWeight A N + logWeight (fun n => ¬ A n) N = harmonicSum N := by
  unfold logWeight harmonicSum
  have hsum := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) A (fun n : ℕ => (1 : ℝ) / (n : ℝ))
  convert hsum using 2
  congr 1
  ext x; simp

theorem logWeight_mono {A B : ℕ → Prop} (h : ∀ n, 1 ≤ n → A n → B n) (N : ℕ) :
    logWeight A N ≤ logWeight B N := by
  unfold logWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, h n hn.1.1 hn.2⟩
  · intro n _ _
    positivity

theorem hasLogDensityZero_mono {A B : ℕ → Prop} (hB : HasLogDensityZero B)
    (hsub : ∀ n, 1 ≤ n → A n → B n) : HasLogDensityZero A := by
  unfold HasLogDensityZero at hB ⊢
  rw [Metric.tendsto_atTop] at hB ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hB ε hε
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hHN_pos : 0 < harmonicSum N := harmonicSum_pos hN1
  have hdist := hN₀ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (logWeight_nonneg _ _) (le_of_lt hHN_pos))] at hdist ⊢
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (logWeight_mono hsub N) (le_of_lt hHN_pos)) hdist

theorem hasLogDensityOne_iff_compl_zero (A : ℕ → Prop) :
    HasLogDensityOne A ↔ HasLogDensityZero (fun n => ¬ A n) := by
  have hrew : ∀ N ≥ 1,
      logWeight A N / harmonicSum N = 1 - logWeight (fun n => ¬ A n) N / harmonicSum N := by
    intro N hN
    have hne : harmonicSum N ≠ 0 := ne_of_gt (harmonicSum_pos hN)
    have hadd := logWeight_add_compl A N
    field_simp [hne]
    linarith
  unfold HasLogDensityOne HasLogDensityZero
  constructor <;> intro h <;> rw [Metric.tendsto_atTop] at h ⊢ <;> intro ε hε
  · obtain ⟨N₀, hN₀⟩ := h ε hε
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hd := hN₀ N (le_trans (le_max_left _ _) hN)
    rw [hrew N hN1, Real.dist_eq] at hd
    rw [Real.dist_eq, sub_zero]
    have : (1 - logWeight (fun n => ¬ A n) N / harmonicSum N) - 1 =
        -(logWeight (fun n => ¬ A n) N / harmonicSum N) := by ring
    rw [this, abs_neg] at hd
    exact hd
  · obtain ⟨N₀, hN₀⟩ := h ε hε
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hd := hN₀ N (le_trans (le_max_left _ _) hN)
    rw [Real.dist_eq, sub_zero] at hd
    rw [hrew N hN1, Real.dist_eq]
    have : (1 - logWeight (fun n => ¬ A n) N / harmonicSum N) - 1 =
        -(logWeight (fun n => ¬ A n) N / harmonicSum N) := by ring
    rw [this, abs_neg]
    exact hd

theorem hasLogDensityZero_of_eventually_le {A : ℕ → Prop} {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds 0))
    (hle : ∃ N₀, ∀ N ≥ N₀, logWeight A N / harmonicSum N ≤ f N) :
    HasLogDensityZero A := by
  unfold HasLogDensityZero
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hf ε hε
  obtain ⟨N₂, hN₂⟩ := hle
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hHN_pos : 0 < harmonicSum N := harmonicSum_pos hN1
  have hnonneg : 0 ≤ logWeight A N / harmonicSum N :=
    div_nonneg (logWeight_nonneg A N) (le_of_lt hHN_pos)
  have hf_lt : |f N| < ε := by
    have := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
    simpa [Real.dist_eq] using this
  have hbound := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact lt_of_le_of_lt (le_trans hbound (le_abs_self (f N))) hf_lt

end HarmonicAndLogDensity

/-!
## 2. Abel Summation Comparison Theorem (`HasNatDensity → HasLogDensity`)
-/

section AbelComparison

open scoped Classical

/-- Counting function `C_A(N) = |{n ∈ [1, N] | A n}|` cast to `ℝ`. -/
noncomputable def natCount (A : ℕ → Prop) (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter A).card : ℝ)

private theorem natCount_zero (A : ℕ → Prop) : natCount A 0 = 0 := by
  simp [natCount]

private theorem natCount_le (A : ℕ → Prop) (N : ℕ) : natCount A N ≤ (N : ℝ) := by
  unfold natCount
  have h1 : ((Finset.Icc 1 N).filter A).card ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
  have h2 : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
  rw [h2] at h1
  exact_mod_cast h1

private theorem logWeight_succ (A : ℕ → Prop) (N : ℕ) :
    logWeight A (N + 1) =
      logWeight A N + (natCount A (N + 1) - natCount A N) / ((N + 1 : ℕ) : ℝ) := by
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
  by_cases hA : A (N + 1)
  · have hfilt : (Finset.Icc 1 (N + 1)).filter A = insert (N + 1) ((Finset.Icc 1 N).filter A) := by
      rw [hIcc, Finset.filter_insert]; simp [hA]
    have hnotmem' : N + 1 ∉ (Finset.Icc 1 N).filter A := fun h => hnotmem (Finset.mem_filter.mp h).1
    have hlw : logWeight A (N + 1) = logWeight A N + (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by
      unfold logWeight; rw [hfilt, Finset.sum_insert hnotmem', add_comm]
    have hnc : natCount A (N + 1) = natCount A N + 1 := by
      unfold natCount; rw [hfilt, Finset.card_insert_of_notMem hnotmem']; push_cast; ring
    rw [hlw, hnc]; ring
  · have hfilt : (Finset.Icc 1 (N + 1)).filter A = (Finset.Icc 1 N).filter A := by
      rw [hIcc, Finset.filter_insert]; simp [hA]
    have hlw : logWeight A (N + 1) = logWeight A N := by
      unfold logWeight; rw [hfilt]
    have hnc : natCount A (N + 1) = natCount A N := by
      unfold natCount; rw [hfilt]
    rw [hlw, hnc]; simp

/-- **Exact Abel Summation (Summation by Parts) Identity**:
for every `N ≥ 1`,
`∑_{n ∈ [1, N], A n} 1/n = C(N) / N + ∑_{n=1}^{N-1} C(n) / (n * (n + 1))`. -/
theorem logWeight_eq_abel_sum (A : ℕ → Prop) (N : ℕ) (hN : 1 ≤ N) :
    logWeight A N =
      natCount A N / (N : ℝ) +
        ∑ n ∈ Finset.Icc 1 (N - 1), natCount A n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
  induction N with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero =>
      rw [logWeight_succ, natCount_zero]
      simp [logWeight]
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1
      rw [logWeight_succ, hih]
      have hsub1 : k + 1 + 1 - 1 = k + 1 := by omega
      have hsub2 : k + 1 - 1 = k := by omega
      rw [hsub1]
      rw [hsub2] at hih ⊢
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne2 : ((k + 1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      field_simp [hne1, hne2]
      rw [hcast]
      ring

/-- **Abel Comparison Theorem (Density 0)**: natural density `0` implies logarithmic density `0`. -/
theorem hasLogDensityZero_of_hasNatDensityZero {A : ℕ → Prop} (h : HasNatDensityZero A) :
    HasLogDensityZero A := by
  rw [HasNatDensityZero, Metric.tendsto_atTop] at h
  rw [HasLogDensityZero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := h (ε / 2) (by linarith)
  let M₀ := max N₀ 1
  obtain ⟨N₁, hN₁⟩ := (Filter.tendsto_atTop_atTop.mp harmonicSum_tendsto_atTop)
    ((ε / 2 + harmonicSum M₀) / (ε / 2) + 1)
  refine ⟨max M₀ N₁, fun N hN => ?_⟩
  have hNM₀ : M₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hNM₀
  have hHN_pos : 0 < harmonicSum N := harmonicSum_pos hN1
  have hle_count : ∀ n, M₀ ≤ n → natCount A n / (n : ℝ) ≤ ε / 2 := by
    intro n hn
    have hdist := hN₀ n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero] at hdist
    change |natCount A n / (n : ℝ)| < ε / 2 at hdist
    have hnonneg : 0 ≤ natCount A n / (n : ℝ) := by unfold natCount; positivity
    rw [abs_of_nonneg hnonneg] at hdist
    exact le_of_lt hdist
  have hsplit : Finset.Icc 1 (N - 1) =
      Finset.Icc 1 (M₀ - 1) ∪ Finset.Icc M₀ (N - 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    have hM1 : 1 ≤ M₀ := le_max_right _ _
    omega
  have hdisj : Disjoint (Finset.Icc 1 (M₀ - 1)) (Finset.Icc M₀ (N - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have hhead : ∑ n ∈ Finset.Icc 1 (M₀ - 1), natCount A n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
      harmonicSum M₀ := by
    calc
      ∑ n ∈ Finset.Icc 1 (M₀ - 1), natCount A n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))
          ≤ ∑ n ∈ Finset.Icc 1 (M₀ - 1), (1 : ℝ) / (n : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            simp only [Finset.mem_Icc] at hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have h1 : natCount A n ≤ (n : ℝ) := natCount_le A n
            rw [div_le_div_iff₀ (mul_pos hn_pos hn1_pos) hn_pos]
            have hle_succ : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
            calc
              natCount A n * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right h1 (le_of_lt hn_pos)
              _ ≤ 1 * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by nlinarith
      _ ≤ harmonicSum M₀ := by
            unfold harmonicSum
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
            · intro _ _ _; positivity
  have htail : ∑ n ∈ Finset.Icc M₀ (N - 1), natCount A n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
      (ε / 2) * harmonicSum N := by
    calc
      ∑ n ∈ Finset.Icc M₀ (N - 1), natCount A n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))
          ≤ ∑ n ∈ Finset.Icc M₀ (N - 1), (ε / 2) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
            apply Finset.sum_le_sum
            intro n hn
            simp only [Finset.mem_Icc] at hn
            have hrew : natCount A n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) =
                (natCount A n / (n : ℝ)) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_right (hle_count n hn.1) (by positivity)
      _ = (ε / 2) * ∑ n ∈ Finset.Icc M₀ (N - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]
      _ ≤ (ε / 2) * harmonicSum N := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            unfold harmonicSum
            have hshift :
                ∑ n ∈ Finset.Icc M₀ (N - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) =
                  ∑ m ∈ Finset.Icc (M₀ + 1) N, (1 : ℝ) / (m : ℝ) := by
              refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
              · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
              · intro a _ b _ hab; omega
              · intro m hm; simp only [Finset.mem_Icc] at hm
                exact ⟨m - 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
              · intro n _; rfl
            rw [hshift]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
            · intro _ _ _; positivity
  have hlw_bound : logWeight A N ≤ (ε / 2 + harmonicSum M₀) + (ε / 2) * harmonicSum N := by
    rw [logWeight_eq_abel_sum A N hN1, hsplit, Finset.sum_union hdisj]
    have hlast := hle_count N hNM₀
    linarith
  have hHN_big : (ε / 2 + harmonicSum M₀) / (ε / 2) < harmonicSum N := by
    have := hN₁ N (le_trans (le_max_right _ _) hN)
    linarith
  have hconst_lt : ε / 2 + harmonicSum M₀ < (ε / 2) * harmonicSum N := by
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)).mp hHN_big
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (logWeight_nonneg A N) (le_of_lt hHN_pos))]
  rw [div_lt_iff₀ hHN_pos]
  linarith

/-- **Abel Comparison Theorem (Density 1)**: natural density `1` implies logarithmic density `1`. -/
theorem hasLogDensityOne_of_hasNatDensityOne {A : ℕ → Prop} (h : HasNatDensityOne A) :
    HasLogDensityOne A := by
  rw [hasLogDensityOne_iff_compl_zero]
  apply hasLogDensityZero_of_hasNatDensityZero
  have ht := (hasNatDensityOne_iff_tendsto_one A).mp h
  rw [HasNatDensityZero, Metric.tendsto_atTop]
  rw [Metric.tendsto_atTop] at ht
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := ht ε hε
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hadd := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N) (p := A)
  have hIcc : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
  rw [hIcc] at hadd
  have haddR :
      (((Finset.Icc 1 N).filter A).card : ℝ) +
        (((Finset.Icc 1 N).filter (fun n => ¬ A n)).card : ℝ) = (N : ℝ) := by
    exact_mod_cast hadd
  have hd := hN₀ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq] at hd ⊢
  have hrew : (((Finset.Icc 1 N).filter A).card : ℝ) / (N : ℝ) - 1 =
      -((((Finset.Icc 1 N).filter (fun n => ¬ A n)).card : ℝ) / (N : ℝ)) := by
    field_simp [hN_ne]; linarith
  rw [hrew, abs_neg] at hd
  rw [sub_zero]
  convert hd using 5
  ext x; simp

/-- **Terras (1976) in Logarithmic Density**: the set of integers with finite stopping time
has logarithmic density `1`. -/
theorem terras_stopping_time_logDensity_one :
    HasLogDensityOne HasFiniteDrop := by
  rw [hasLogDensityOne_iff_compl_zero]
  apply hasLogDensityZero_of_hasNatDensityZero
  unfold HasNatDensityZero HasFiniteDrop
  refine Filter.Tendsto.congr (fun N => ?_) terras_exceptional_density_tendsto_zero
  congr 3
  ext x; simp

/-- **Korec (1994) in Logarithmic Density**: for every `p, q > 0` with `3^q < 4^p`,
`{n | ∃ k, (compIter k n)^q < n^p}` has logarithmic density `1`. -/
theorem korec_logDensity_one (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (h34 : 3 ^ q < 4 ^ p) :
    HasLogDensityOne (fun n => ∃ k, (compIter k n) ^ q < n ^ p) :=
  hasLogDensityOne_of_hasNatDensityOne (korec_density_one p q hp hq h34)

theorem korec_four_fifths_logDensity_one :
    HasLogDensityOne (fun n => ∃ k, (compIter k n) ^ 5 < n ^ 4) :=
  hasLogDensityOne_of_hasNatDensityOne korec_four_fifths_density_one

theorem terras_arbitrary_contraction_logDensity_one (C : ℕ) (hC : 0 < C) :
    HasLogDensityOne (fun n => ∃ k, C * compIter k n < n) :=
  hasLogDensityOne_of_hasNatDensityOne (terras_arbitrary_contraction_density_one C hC)

end AbelComparison

/-!
## 3. Exact Multiplicative, Affine, Collatz, and Syracuse Pullback Invariance
-/

section PullbackInvariance

open scoped Classical

private theorem logWeight_image_mul (A : ℕ → Prop) {c : ℕ} (hc : 0 < c) (N : ℕ) :
    logWeight (fun m => ∃ n, A n ∧ m = c * n) N = (1 / (c : ℝ)) * logWeight A (N / c) := by
  unfold logWeight
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun m _ => m / c) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    rcases hm.2 with ⟨n, hAn, rfl⟩
    have hdiv : c * n / c = n := Nat.mul_div_right n hc
    rw [hdiv]
    have hn1 : 1 ≤ n := by nlinarith
    have hnN : n ≤ N / c := (Nat.le_div_iff_mul_le hc).mpr (by simpa [mul_comm] using hm.1.2)
    exact ⟨⟨hn1, hnN⟩, hAn⟩
  · intro m₁ hm₁ m₂ hm₂ hdiv
    simp only [Finset.mem_filter] at hm₁ hm₂
    rcases hm₁.2 with ⟨n₁, _, rfl⟩
    rcases hm₂.2 with ⟨n₂, _, rfl⟩
    rw [Nat.mul_div_right n₁ hc, Nat.mul_div_right n₂ hc] at hdiv
    rw [hdiv]
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    refine ⟨c * n, ?_, Nat.mul_div_right n hc⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hmul_le : c * n ≤ N := by
      have := (Nat.le_div_iff_mul_le hc).mp hn.1.2
      linarith [mul_comm n c]
    exact ⟨⟨by nlinarith, hmul_le⟩, ⟨n, hn.2, rfl⟩⟩
  · intro m hm
    simp only [Finset.mem_filter] at hm
    rcases hm.2 with ⟨n, _, rfl⟩
    rw [Nat.mul_div_right n hc]
    push_cast
    ring

/-- **Exact Multiplicative Image Dilation Equivalence**: for every `c > 0`,
`HasLogDensityZero A ↔ HasLogDensityZero {c * n | A n}`. -/
theorem hasLogDensityZero_image_mul_iff (A : ℕ → Prop) {c : ℕ} (hc : 0 < c) :
    HasLogDensityZero A ↔ HasLogDensityZero (fun m => ∃ n, A n ∧ m = c * n) := by
  constructor
  · intro hA
    apply hasLogDensityZero_of_eventually_le
      (f := fun N => (1 / (c : ℝ)) * (logWeight A (N / c) / harmonicSum (N / c)))
    · have hdiv_atTop : Filter.Tendsto (fun N : ℕ => N / c) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro B
        exact ⟨c * B, fun N hN => (Nat.le_div_iff_mul_le hc).mpr (by linarith [mul_comm B c])⟩
      have hcomp := hA.comp hdiv_atTop
      simpa using hcomp.const_mul (1 / (c : ℝ))
    · refine ⟨c, fun N hN => ?_⟩
      have hdiv1 : 1 ≤ N / c := (Nat.le_div_iff_mul_le hc).mpr (by omega)
      have hHN_pos : 0 < harmonicSum N := harmonicSum_pos (by omega)
      have hHdiv_pos : 0 < harmonicSum (N / c) := harmonicSum_pos hdiv1
      have hHle : harmonicSum (N / c) ≤ harmonicSum N := harmonicSum_mono (Nat.div_le_self N c)
      rw [logWeight_image_mul A hc N]
      have hnonneg : 0 ≤ (1 / (c : ℝ)) * logWeight A (N / c) :=
        mul_nonneg (by positivity) (logWeight_nonneg _ _)
      calc
        (1 / (c : ℝ)) * logWeight A (N / c) / harmonicSum N
            ≤ (1 / (c : ℝ)) * logWeight A (N / c) / harmonicSum (N / c) :=
              div_le_div_of_nonneg_left hnonneg hHdiv_pos hHle
        _ = (1 / (c : ℝ)) * (logWeight A (N / c) / harmonicSum (N / c)) := by ring
  · intro hB
    apply hasLogDensityZero_of_eventually_le
      (f := fun N =>
        (c : ℝ) * (logWeight (fun m => ∃ n, A n ∧ m = c * n) (c * N) / harmonicSum (c * N)) *
          (harmonicSum (c * N) / harmonicSum N))
    · have hmul_atTop : Filter.Tendsto (fun N : ℕ => c * N) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro B
        exact ⟨B, fun N hN => le_trans hN (Nat.le_mul_of_pos_left N hc)⟩
      have h1 := (hB.comp hmul_atTop).const_mul (c : ℝ)
      have h2 := harmonicSum_mul_ratio_tendsto_one hc
      simpa using h1.mul h2
    · refine ⟨1, fun N hN => ?_⟩
      have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hH_ne : harmonicSum (c * N) ≠ 0 := ne_of_gt (harmonicSum_pos (by nlinarith))
      have hHN_ne : harmonicSum N ≠ 0 := ne_of_gt (harmonicSum_pos hN)
      have himg := logWeight_image_mul A hc (c * N)
      rw [Nat.mul_div_right N hc] at himg
      rw [himg]
      have heq : (c : ℝ) * ((1 / (c : ℝ)) * logWeight A N / harmonicSum (c * N)) *
          (harmonicSum (c * N) / harmonicSum N) = logWeight A N / harmonicSum N := by
        field_simp [hc_ne, hH_ne, hHN_ne]
      linarith

/-- **Exact Multiplicative Preimage Equivalence (restricted to multiples of `c`)**:
`HasLogDensityZero {n | A (c * n)} ↔ HasLogDensityZero {m | c ∣ m ∧ A m}`. -/
theorem hasLogDensityZero_preimage_mul_iff (A : ℕ → Prop) {c : ℕ} (hc : 0 < c) :
    HasLogDensityZero (fun n => A (c * n)) ↔ HasLogDensityZero (fun m => c ∣ m ∧ A m) := by
  rw [hasLogDensityZero_image_mul_iff (fun n => A (c * n)) hc]
  have heq : (fun m => ∃ n, A (c * n) ∧ m = c * n) = (fun m => c ∣ m ∧ A m) := by
    funext m
    apply propext
    constructor
    · rintro ⟨n, hAn, rfl⟩
      exact ⟨⟨n, rfl⟩, hAn⟩
    · rintro ⟨⟨n, rfl⟩, hAm⟩
      exact ⟨n, hAm, rfl⟩
  rw [heq]

/-- Multiplicative preimage invariance: `HasLogDensityZero A → HasLogDensityZero {n | A (c * n)}`. -/
theorem hasLogDensityZero_preimage_mul {A : ℕ → Prop} (hA : HasLogDensityZero A)
    {c : ℕ} (hc : 0 < c) : HasLogDensityZero (fun n => A (c * n)) :=
  (hasLogDensityZero_preimage_mul_iff A hc).mpr (hasLogDensityZero_mono hA (fun _ _ h => h.2))

/-- **Exact Affine Preimage Invariance**: for every `a > 0` and `b`,
`HasLogDensityZero A → HasLogDensityZero {n | A (a * n + b)}`. -/
theorem hasLogDensityZero_affine_preimage {A : ℕ → Prop} (hA : HasLogDensityZero A)
    {a : ℕ} (ha : 0 < a) (b : ℕ) :
    HasLogDensityZero (fun n => A (a * n + b)) := by
  let C := a + b
  have hC : 0 < C := by omega
  apply hasLogDensityZero_of_eventually_le
    (f := fun N => (C : ℝ) * (logWeight A (C * N) / harmonicSum (C * N)) *
      (harmonicSum (C * N) / harmonicSum N))
  · have hmul_atTop : Filter.Tendsto (fun N : ℕ => C * N) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro B
      exact ⟨B, fun N hN => le_trans hN (Nat.le_mul_of_pos_left N hC)⟩
    simpa using ((hA.comp hmul_atTop).const_mul (C : ℝ)).mul (harmonicSum_mul_ratio_tendsto_one hC)
  · refine ⟨1, fun N hN => ?_⟩
    have hHN_pos : 0 < harmonicSum N := harmonicSum_pos hN
    have hHCN_ne : harmonicSum (C * N) ≠ 0 := ne_of_gt (harmonicSum_pos (by nlinarith))
    have hlw : logWeight (fun n => A (a * n + b)) N ≤ (C : ℝ) * logWeight A (C * N) := by
      unfold logWeight
      rw [Finset.mul_sum]
      let f : ℕ → ℕ := fun n => a * n + b
      have hmap :
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => A (a * n + b)), (1 : ℝ) / (n : ℝ) ≤
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n => A (a * n + b)), (C : ℝ) * ((1 : ℝ) / (f n : ℝ)) := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1.1
        have hf_pos : (0 : ℝ) < (f n : ℝ) := Nat.cast_pos.mpr (by dsimp only [f]; nlinarith)
        have hf_le : f n ≤ C * n := by dsimp only [f, C]; nlinarith
        have hf_le_R : (f n : ℝ) ≤ (C : ℝ) * (n : ℝ) := by exact_mod_cast hf_le
        rw [mul_one_div, div_le_div_iff₀ hn_pos hf_pos]
        linarith
      refine le_trans hmap ?_
      have hinj : Set.InjOn f ((Finset.Icc 1 N).filter (fun n => A (a * n + b))) := by
        intro x _ y _ hxy
        dsimp only [f] at hxy
        have : a * x = a * y := by omega
        exact Nat.eq_of_mul_eq_mul_left ha this
      rw [← Finset.sum_image (f := fun m : ℕ => (C : ℝ) * ((1 : ℝ) / (m : ℝ))) hinj]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        refine ⟨⟨?_, ?_⟩, hn.2⟩
        · dsimp only [f]; nlinarith
        · dsimp only [f, C]; nlinarith
      · intro _ _ _; positivity
    have heq : (C : ℝ) * (logWeight A (C * N) / harmonicSum (C * N)) *
        (harmonicSum (C * N) / harmonicSum N) = (C : ℝ) * logWeight A (C * N) / harmonicSum N := by
      field_simp [hHCN_ne, ne_of_gt hHN_pos]
    rw [heq]
    exact div_le_div_of_nonneg_right hlw (le_of_lt hHN_pos)

private theorem compIter_pos' {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 ≤ compIter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    rw [compIter_succ]
    apply ih
    unfold compStep
    split <;> omega

private theorem compConst_le_three_pow (k n : ℕ) : compConst k n ≤ 3 ^ k := by
  induction k generalizing n with
  | zero => simp [compConst]
  | succ k ih =>
    simp only [compConst]
    have hih := ih (compStep n)
    have h3le : 3 ^ compOddCount k (compStep n) ≤ 3 ^ k :=
      Nat.pow_le_pow_right (by decide) (compOddCount_le k _)
    have h3succ : 3 ^ (k + 1) = 3 ^ k + 2 * 3 ^ k := by rw [pow_succ]; ring
    split <;> omega

private theorem compIter_le_two_mul_three_pow (k n : ℕ) (hn : 1 ≤ n) :
    compIter k n ≤ 2 * 3 ^ k * n := by
  have haff : 2 ^ k * compIter k n = 3 ^ compOddCount k n * n + compConst k n := comp_affine k n
  have hc_le := compConst_le_three_pow k n
  have h3m_le : 3 ^ compOddCount k n ≤ 3 ^ k :=
    Nat.pow_le_pow_right (by decide) (compOddCount_le k n)
  have h2k_ge1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hmul : 1 * compIter k n ≤ 2 ^ k * compIter k n := Nat.mul_le_mul_right _ h2k_ge1
  have h3n : 3 ^ compOddCount k n * n ≤ 3 ^ k * n := Nat.mul_le_mul_right n h3m_le
  have h3k_le : 3 ^ k ≤ 3 ^ k * n := Nat.le_mul_of_pos_right _ hn
  have : 2 * 3 ^ k * n = 3 ^ k * n + 3 ^ k * n := by ring
  omega

/-- **Compressed-Collatz Pullback Invariance (`compIter k`)**: for every fixed `k`,
`HasLogDensityZero A → HasLogDensityZero {n | A (compIter k n)}`. -/
theorem hasLogDensityZero_compIter_preimage {A : ℕ → Prop} (hA : HasLogDensityZero A) (k : ℕ) :
    HasLogDensityZero (fun n => A (compIter k n)) := by
  let C := 2 * 3 ^ k
  have hC : 0 < C := by positivity
  let M : ℝ := (2 ^ k : ℝ) * (C : ℝ)
  apply hasLogDensityZero_of_eventually_le
    (f := fun N => M * (logWeight A (C * N) / harmonicSum (C * N)) *
      (harmonicSum (C * N) / harmonicSum N))
  · have hmul_atTop : Filter.Tendsto (fun N : ℕ => C * N) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro B
      exact ⟨B, fun N hN => le_trans hN (Nat.le_mul_of_pos_left N hC)⟩
    simpa using ((hA.comp hmul_atTop).const_mul M).mul (harmonicSum_mul_ratio_tendsto_one hC)
  · refine ⟨1, fun N hN => ?_⟩
    have hHN_pos : 0 < harmonicSum N := harmonicSum_pos hN
    have hHCN_ne : harmonicSum (C * N) ≠ 0 := ne_of_gt (harmonicSum_pos (by nlinarith))
    have hcomp_le : ∀ n ≥ 1, compIter k n ≤ C * n := fun n hn =>
      compIter_le_two_mul_three_pow k n hn
    -- Partition `Icc 1 N` by residue `r = n % 2^k`; on each residue, `compIter k` is injective!
    have hlw : logWeight (fun n => A (compIter k n)) N ≤ M * logWeight A (C * N) := by
      unfold logWeight
      let S := (Finset.Icc 1 N).filter (fun n => A (compIter k n))
      have hpart :
          ∑ n ∈ S, (1 : ℝ) / (n : ℝ) =
            ∑ r : Fin (2 ^ k), ∑ n ∈ S.filter (fun n => n % 2 ^ k = r.val), (1 : ℝ) / (n : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun n => (⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩ : Fin (2 ^ k)))
          (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext n
        simp [Fin.ext_iff]
      rw [hpart]
      have hfiber : ∀ r : Fin (2 ^ k),
          ∑ n ∈ S.filter (fun n => n % 2 ^ k = r.val), (1 : ℝ) / (n : ℝ) ≤
            (C : ℝ) * ∑ m ∈ (Finset.Icc 1 (C * N)).filter A, (1 : ℝ) / (m : ℝ) := by
        intro r
        rw [Finset.mul_sum]
        have hterm :
            ∑ n ∈ S.filter (fun n => n % 2 ^ k = r.val), (1 : ℝ) / (n : ℝ) ≤
              ∑ n ∈ S.filter (fun n => n % 2 ^ k = r.val),
                (C : ℝ) * ((1 : ℝ) / (compIter k n : ℝ)) := by
          apply Finset.sum_le_sum
          intro n hn
          have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
          have hnIcc := (Finset.mem_filter.mp hnS).1
          simp only [Finset.mem_Icc] at hnIcc
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnIcc.1
          have hck_pos : (0 : ℝ) < (compIter k n : ℝ) :=
            Nat.cast_pos.mpr (compIter_pos' hnIcc.1 k)
          have hle_R : (compIter k n : ℝ) ≤ (C : ℝ) * (n : ℝ) := by
            exact_mod_cast hcomp_le n hnIcc.1
          rw [mul_one_div, div_le_div_iff₀ hn_pos hck_pos]
          linarith
        refine le_trans hterm ?_
        have hinj : Set.InjOn (compIter k) (S.filter (fun n => n % 2 ^ k = r.val)) := by
          intro x hx y hy hxy
          have hxm : x % 2 ^ k = r.val := (Finset.mem_filter.mp hx).2
          have hym : y % 2 ^ k = r.val := (Finset.mem_filter.mp hy).2
          have hx_eq : x = r.val + 2 ^ k * (x / 2 ^ k) := by
            have := Nat.div_add_mod x (2 ^ k); omega
          have hy_eq : y = r.val + 2 ^ k * (y / 2 ^ k) := by
            have := Nat.div_add_mod y (2 ^ k); omega
          have hiter_x : compIter k x = compIter k r.val + 3 ^ compOddCount k r.val * (x / 2 ^ k) := by
            conv_lhs => rw [hx_eq]
            exact compIter_add_pow_two k r.val (x / 2 ^ k)
          have hiter_y : compIter k y = compIter k r.val + 3 ^ compOddCount k r.val * (y / 2 ^ k) := by
            conv_lhs => rw [hy_eq]
            exact compIter_add_pow_two k r.val (y / 2 ^ k)
          rw [hiter_x, hiter_y] at hxy
          have hmul_eq : 3 ^ compOddCount k r.val * (x / 2 ^ k) =
              3 ^ compOddCount k r.val * (y / 2 ^ k) := by omega
          have hq_eq : x / 2 ^ k = y / 2 ^ k :=
            Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hmul_eq
          rw [hx_eq, hy_eq, hq_eq]
        rw [← Finset.sum_image (f := fun m : ℕ => (C : ℝ) * ((1 : ℝ) / (m : ℝ))) hinj]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
          have hnS := (Finset.mem_filter.mp hn).1
          have hnIcc := (Finset.mem_filter.mp hnS).1
          have hAn := (Finset.mem_filter.mp hnS).2
          simp only [Finset.mem_Icc] at hnIcc
          simp only [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨compIter_pos' hnIcc.1 k, ?_⟩, hAn⟩
          exact le_trans (hcomp_le n hnIcc.1) (Nat.mul_le_mul_left C hnIcc.2)
        · intro _ _ _; positivity
      calc
        ∑ r : Fin (2 ^ k), ∑ n ∈ S.filter (fun n => n % 2 ^ k = r.val), (1 : ℝ) / (n : ℝ)
            ≤ ∑ _r : Fin (2 ^ k),
                (C : ℝ) * ∑ m ∈ (Finset.Icc 1 (C * N)).filter A, (1 : ℝ) / (m : ℝ) :=
              Finset.sum_le_sum (fun r _ => hfiber r)
        _ = M * ∑ m ∈ (Finset.Icc 1 (C * N)).filter A, (1 : ℝ) / (m : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp only [M]
              push_cast
              ring
    have heq : M * (logWeight A (C * N) / harmonicSum (C * N)) *
        (harmonicSum (C * N) / harmonicSum N) = M * logWeight A (C * N) / harmonicSum N := by
      field_simp [hHCN_ne, ne_of_gt hHN_pos]
    rw [heq]
    exact div_le_div_of_nonneg_right hlw (le_of_lt hHN_pos)

theorem hasLogDensityOne_compIter_preimage {A : ℕ → Prop} (hA : HasLogDensityOne A) (k : ℕ) :
    HasLogDensityOne (fun n => A (compIter k n)) := by
  rw [hasLogDensityOne_iff_compl_zero] at hA ⊢
  exact hasLogDensityZero_compIter_preimage hA k

/-- Standard Collatz step pullback invariance: `HasLogDensityZero A → HasLogDensityZero (A ∘ collatzStep)`. -/
theorem hasLogDensityZero_collatzStep_preimage {A : ℕ → Prop} (hA : HasLogDensityZero A) :
    HasLogDensityZero (fun n => A (collatzStep n)) := by
  have hev : HasLogDensityZero (fun n => n % 2 = 0 ∧ A (collatzStep n)) := by
    have h := hasLogDensityZero_image_mul_iff A (c := 2) (by decide)
    have h2 : HasLogDensityZero (fun m => ∃ n, A n ∧ m = 2 * n) := h.mp hA
    refine hasLogDensityZero_mono h2 (fun n _ ⟨he, hAn⟩ => ?_)
    rw [collatzStep_even he] at hAn
    exact ⟨n / 2, hAn, by omega⟩
  have hod : HasLogDensityZero (fun n => n % 2 = 1 ∧ A (collatzStep n)) := by
    have h3 := hasLogDensityZero_affine_preimage hA (a := 3) (by decide) 1
    refine hasLogDensityZero_mono h3 (fun n _ ⟨ho, hAn⟩ => ?_)
    rwa [collatzStep_odd ho] at hAn
  apply hasLogDensityZero_of_eventually_le
    (f := fun N =>
      logWeight (fun n => n % 2 = 0 ∧ A (collatzStep n)) N / harmonicSum N +
        logWeight (fun n => n % 2 = 1 ∧ A (collatzStep n)) N / harmonicSum N)
  · simpa using hev.add hod
  · refine ⟨1, fun N hN => ?_⟩
    have hHN_pos : 0 < harmonicSum N := harmonicSum_pos hN
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hHN_pos)
    let S0 := (Finset.Icc 1 N).filter (fun n => n % 2 = 0 ∧ A (collatzStep n))
    let S1 := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ A (collatzStep n))
    let SA := (Finset.Icc 1 N).filter (fun n => A (collatzStep n))
    have hlwA : logWeight (fun n => A (collatzStep n)) N = ∑ n ∈ SA, (1 : ℝ) / (n : ℝ) := rfl
    have hlw0 : logWeight (fun n => n % 2 = 0 ∧ A (collatzStep n)) N = ∑ n ∈ S0, (1 : ℝ) / (n : ℝ) := by
      unfold logWeight; congr 1; ext x; simp [S0]
    have hlw1 : logWeight (fun n => n % 2 = 1 ∧ A (collatzStep n)) N = ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) := by
      unfold logWeight; congr 1; ext x; simp [S1]
    rw [hlwA, hlw0, hlw1]
    have hsub : SA ⊆ S0 ∪ S1 := by
      intro n hn
      simp only [SA, S0, S1, Finset.mem_filter, Finset.mem_union] at hn ⊢
      by_cases h2 : n % 2 = 0
      · exact Or.inl ⟨hn.1, h2, hn.2⟩
      · exact Or.inr ⟨hn.1, by omega, hn.2⟩
    have hunion := Finset.sum_union_inter (s₁ := S0) (s₂ := S1) (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
    have hinter_nonneg : 0 ≤ ∑ n ∈ S0 ∩ S1, (1 : ℝ) / (n : ℝ) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hle_u : ∑ n ∈ SA, (1 : ℝ) / (n : ℝ) ≤ ∑ n ∈ S0 ∪ S1, (1 : ℝ) / (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    linarith

theorem hasLogDensityZero_collatzIter_preimage {A : ℕ → Prop} (hA : HasLogDensityZero A) (k : ℕ) :
    HasLogDensityZero (fun n => A (collatzIter k n)) := by
  induction k generalizing A with
  | zero =>
    have h0 : (fun n => A (collatzIter 0 n)) = A := funext fun n => congrArg A (collatzIter_zero n)
    rw [h0]
    exact hA
  | succ k ih =>
    have h1 : HasLogDensityZero (fun n => A (collatzIter k (collatzStep n))) :=
      hasLogDensityZero_collatzStep_preimage (A := fun n => A (collatzIter k n)) (ih hA)
    have hfun : (fun n => A (collatzIter (k + 1) n)) =
        (fun n => A (collatzIter k (collatzStep n))) :=
      funext fun n => congrArg A (collatzIter_succ k n)
    rw [hfun]
    exact h1

/-- Tail bound for a single residue class `2^K ∣ (3 * n + 1)`: its logarithmic weight in `[1, N]`
is at most `1 + (1 / 2^K) * H(N)`. -/
private theorem logWeight_three_mul_add_one_dvd_pow_two_le (K N : ℕ) :
    logWeight (fun n => 2 ^ K ∣ 3 * n + 1) N ≤ 1 + (1 / ((2 ^ K : ℕ) : ℝ)) * harmonicSum N := by
  unfold logWeight
  let S := (Finset.Icc 1 N).filter (fun n => 2 ^ K ∣ 3 * n + 1)
  have h2K_pos : 0 < 2 ^ K := Nat.two_pow_pos K
  -- Split off the smallest element `n < 2^K` (at most 1 such element since `gcd(3, 2^K) = 1`)
  have hunique_mod : ∀ x y, 2 ^ K ∣ 3 * x + 1 → 2 ^ K ∣ 3 * y + 1 → x % 2 ^ K = y % 2 ^ K := by
    intro x y hx hy
    have hcop : Nat.Coprime (2 ^ K) 3 := (by decide : Nat.Coprime 2 3).pow_left K
    rcases le_total x y with hle | hle
    · have hsub : 2 ^ K ∣ 3 * (y - x) := by
        rcases hx with ⟨a, ha⟩
        rcases hy with ⟨b, hb⟩
        refine ⟨b - a, ?_⟩
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        omega
      have hdvd : 2 ^ K ∣ y - x := hcop.dvd_of_dvd_mul_left hsub
      rcases hdvd with ⟨t, ht⟩
      have : y = x + 2 ^ K * t := by omega
      rw [this, Nat.add_mul_mod_self_left]
    · have hsub : 2 ^ K ∣ 3 * (x - y) := by
        rcases hx with ⟨a, ha⟩
        rcases hy with ⟨b, hb⟩
        refine ⟨a - b, ?_⟩
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        omega
      have hdvd : 2 ^ K ∣ x - y := hcop.dvd_of_dvd_mul_left hsub
      rcases hdvd with ⟨t, ht⟩
      have : x = y + 2 ^ K * t := by omega
      rw [this, Nat.add_mul_mod_self_left]
  let S0 := S.filter (fun n => n < 2 ^ K)
  let S1 := S.filter (fun n => ¬ (n < 2 ^ K))
  have hSeq : logWeight (fun n => 2 ^ K ∣ 3 * n + 1) N = ∑ n ∈ S, (1 : ℝ) / (n : ℝ) := by
    unfold logWeight; congr 1; ext x; simp [S]
  have hsplit : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) =
      ∑ n ∈ S0, (1 : ℝ) / (n : ℝ) + ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) := by
    have hs := (Finset.sum_filter_add_sum_filter_not S (fun n => n < 2 ^ K) (fun n : ℕ => (1 : ℝ) / (n : ℝ))).symm
    convert hs using 2
  change logWeight (fun n => 2 ^ K ∣ 3 * n + 1) N ≤ _
  rw [hSeq, hsplit]
  have hS0 : ∑ n ∈ S0, (1 : ℝ) / (n : ℝ) ≤ 1 := by
    have hcard : S0.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [S0, S, Finset.mem_filter] at hx hy
      have hm := hunique_mod x y hx.1.2 hy.1.2
      rw [Nat.mod_eq_of_lt hx.2, Nat.mod_eq_of_lt hy.2] at hm
      exact hm
    calc
      ∑ n ∈ S0, (1 : ℝ) / (n : ℝ) ≤ ∑ _n ∈ S0, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [S0, S, Finset.mem_filter, Finset.mem_Icc] at hn
        have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn.1.1.1
        exact div_le_one_of_le₀ this (by linarith)
      _ = (S0.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  have hS1 : ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) ≤ (1 / ((2 ^ K : ℕ) : ℝ)) * harmonicSum N := by
    unfold harmonicSum
    rw [Finset.mul_sum]
    have hstep : ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) ≤
        ∑ n ∈ S1, (1 / ((2 ^ K : ℕ) : ℝ)) * ((1 : ℝ) / ((n / 2 ^ K : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      simp only [S1, S, Finset.mem_filter, Finset.mem_Icc] at hn
      have hq_pos : 1 ≤ n / 2 ^ K := (Nat.le_div_iff_mul_le h2K_pos).mpr (by omega)
      have hmul_le : 2 ^ K * (n / 2 ^ K) ≤ n := Nat.mul_div_le n (2 ^ K)
      have hmul_le_R : ((2 ^ K : ℕ) : ℝ) * ((n / 2 ^ K : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hmul_le
      have hposL : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) * ((n / 2 ^ K : ℕ) : ℝ) := by positivity
      have : (1 / ((2 ^ K : ℕ) : ℝ)) * ((1 : ℝ) / ((n / 2 ^ K : ℕ) : ℝ)) =
          1 / (((2 ^ K : ℕ) : ℝ) * ((n / 2 ^ K : ℕ) : ℝ)) := by ring
      rw [this]
      exact one_div_le_one_div_of_le hposL hmul_le_R
    refine le_trans hstep ?_
    have hinj : Set.InjOn (fun n => n / 2 ^ K) S1 := by
      intro x hx y hy hxy
      simp only [S1, S, Finset.mem_coe, Finset.mem_filter] at hx hy
      dsimp only at hxy
      have hm := hunique_mod x y hx.1.2 hy.1.2
      have hdx := Nat.div_add_mod x (2 ^ K)
      have hdy := Nat.div_add_mod y (2 ^ K)
      rw [hxy, hm] at hdx
      omega
    rw [← Finset.sum_image (f := fun q : ℕ => (1 / ((2 ^ K : ℕ) : ℝ)) * ((1 : ℝ) / (q : ℝ))) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
      simp only [S1, S, Finset.mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_Icc]
      exact ⟨(Nat.le_div_iff_mul_le h2K_pos).mpr (by omega), le_trans (Nat.div_le_self n _) hn.1.1.2⟩
    · intro _ _ _; positivity
  linarith

/-- **Exact Infinite-to-One Syracuse Pullback Invariance (Tao 2019 Structural Lemma)**:
even though `syracuseStep` is infinite-to-one, logarithmic density `0` is strictly invariant
under `syracuseStep` preimages: `HasLogDensityZero A → HasLogDensityZero {n | A (syracuseStep n)}`. -/
theorem hasLogDensityZero_syracuseStep_preimage {A : ℕ → Prop} (hA : HasLogDensityZero A) :
    HasLogDensityZero (fun n => A (syracuseStep n)) := by
  rw [HasLogDensityZero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (1 : ℝ) / ((2 ^ (K + 1) : ℕ) : ℝ) < ε / 3 := by
    obtain ⟨M, hM⟩ := exists_nat_gt (3 / ε)
    refine ⟨M, ?_⟩
    have hM_lt : (M : ℝ) < ((2 ^ (M + 1) : ℕ) : ℝ) := by
      have : M < 2 ^ (M + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by decide) (by omega))
      exact_mod_cast this
    have hbig : 3 / ε < ((2 ^ (M + 1) : ℕ) : ℝ) := lt_trans hM hM_lt
    have h2pos : (0 : ℝ) < ((2 ^ (M + 1) : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ h2pos]
    have h1 := (div_lt_iff₀ hε).mp hbig
    linarith
  -- For fixed `K`, bound the head `syracuseVal n ≤ K` by `4 * (K + 1) * logWeight A (4 * N)`
  have hhead_tendsto :
      Filter.Tendsto
        (fun N => (4 * ((K + 1 : ℕ) : ℝ)) * (logWeight A (4 * N) / harmonicSum (4 * N)) *
          (harmonicSum (4 * N) / harmonicSum N))
        Filter.atTop (nhds 0) := by
    have hmul4 : Filter.Tendsto (fun N : ℕ => 4 * N) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro B; exact ⟨B, fun N hN => by omega⟩
    simpa using ((hA.comp hmul4).const_mul (4 * ((K + 1 : ℕ) : ℝ))).mul
      (harmonicSum_mul_ratio_tendsto_one (c := 4) (by decide))
  rw [Metric.tendsto_atTop] at hhead_tendsto
  obtain ⟨N₁, hN₁⟩ := hhead_tendsto (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := (Filter.tendsto_atTop_atTop.mp harmonicSum_tendsto_atTop) (3 / ε + 1)
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hHN_pos : 0 < harmonicSum N := harmonicSum_pos hN1
  have hH4N_ne : harmonicSum (4 * N) ≠ 0 := ne_of_gt (harmonicSum_pos (by omega))
  -- Split `S = {n ∈ [1, N] | A (syracuseStep n)}` into `syracuseVal n ≤ K` and `K < syracuseVal n`
  let S := (Finset.Icc 1 N).filter (fun n => A (syracuseStep n))
  have hsplit : logWeight (fun n => A (syracuseStep n)) N =
      ∑ n ∈ S.filter (fun n => syracuseVal n ≤ K), (1 : ℝ) / (n : ℝ) +
        ∑ n ∈ S.filter (fun n => ¬ (syracuseVal n ≤ K)), (1 : ℝ) / (n : ℝ) := by
    unfold logWeight
    simpa only [S, Finset.filter_congr_decidable] using
      (Finset.sum_filter_add_sum_filter_not S (fun n => syracuseVal n ≤ K) (fun n : ℕ => (1 : ℝ) / (n : ℝ))).symm
  -- Head bound: partition by `a = syracuseVal n ∈ [0, K]`
  have hhead_le :
      ∑ n ∈ S.filter (fun n => syracuseVal n ≤ K), (1 : ℝ) / (n : ℝ) ≤
        (4 * ((K + 1 : ℕ) : ℝ)) * logWeight A (4 * N) := by
    let Shead := S.filter (fun n => syracuseVal n ≤ K)
    have hfib :
        ∑ n ∈ Shead, (1 : ℝ) / (n : ℝ) =
          ∑ a ∈ Finset.range (K + 1),
            ∑ n ∈ Shead.filter (fun n => syracuseVal n = a), (1 : ℝ) / (n : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (K + 1)) (g := syracuseVal)
        (fun n hn => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hn).2; omega))]
    rw [hfib]
    have hper_a : ∀ a ∈ Finset.range (K + 1),
        ∑ n ∈ Shead.filter (fun n => syracuseVal n = a), (1 : ℝ) / (n : ℝ) ≤
          4 * logWeight A (4 * N) := by
      intro a _
      unfold logWeight
      rw [Finset.mul_sum]
      have hterm :
          ∑ n ∈ Shead.filter (fun n => syracuseVal n = a), (1 : ℝ) / (n : ℝ) ≤
            ∑ n ∈ Shead.filter (fun n => syracuseVal n = a),
              (4 : ℝ) * ((1 : ℝ) / (syracuseStep n : ℝ)) := by
        apply Finset.sum_le_sum
        intro n hn
        have hnIcc := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
        simp only [Finset.mem_Icc] at hnIcc
        have hstep_le : syracuseStep n ≤ 4 * n := by
          have hmul := syracuseVal_mul_syracuseStep n
          have h1 : 1 ≤ 2 ^ syracuseVal n := Nat.one_le_two_pow
          have : 1 * syracuseStep n ≤ 2 ^ syracuseVal n * syracuseStep n :=
            Nat.mul_le_mul_right _ h1
          omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnIcc.1
        have hs_pos : (0 : ℝ) < (syracuseStep n : ℝ) := Nat.cast_pos.mpr (syracuseStep_pos n)
        have hle_R : (syracuseStep n : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hstep_le
        rw [mul_one_div, div_le_div_iff₀ hn_pos hs_pos]
        linarith
      refine le_trans hterm ?_
      have hinj : Set.InjOn syracuseStep (Shead.filter (fun n => syracuseVal n = a)) := by
        intro x hx y hy hxy
        have hxa : syracuseVal x = a := (Finset.mem_filter.mp hx).2
        have hya : syracuseVal y = a := (Finset.mem_filter.mp hy).2
        have hxmul := syracuseVal_mul_syracuseStep x
        have hymul := syracuseVal_mul_syracuseStep y
        rw [hxa, hxy] at hxmul
        rw [hya] at hymul
        omega
      rw [← Finset.sum_image (f := fun m : ℕ => (4 : ℝ) * ((1 : ℝ) / (m : ℝ))) hinj]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        have hnS := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
        have hnIcc := (Finset.mem_filter.mp hnS).1
        have hAn := (Finset.mem_filter.mp hnS).2
        simp only [Finset.mem_Icc] at hnIcc
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨syracuseStep_pos n, ?_⟩, hAn⟩
        have hmul := syracuseVal_mul_syracuseStep n
        have h1 : 1 ≤ 2 ^ syracuseVal n := Nat.one_le_two_pow
        have : 1 * syracuseStep n ≤ 2 ^ syracuseVal n * syracuseStep n :=
          Nat.mul_le_mul_right _ h1
        omega
      · intro _ _ _; positivity
    calc
      ∑ a ∈ Finset.range (K + 1),
          ∑ n ∈ Shead.filter (fun n => syracuseVal n = a), (1 : ℝ) / (n : ℝ)
          ≤ ∑ _a ∈ Finset.range (K + 1), (4 : ℝ) * logWeight A (4 * N) :=
            Finset.sum_le_sum hper_a
      _ = (4 * ((K + 1 : ℕ) : ℝ)) * logWeight A (4 * N) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- Tail bound: `K < syracuseVal n` implies `2^(K + 1) ∣ (3 * n + 1)`
  have htail_le :
      ∑ n ∈ S.filter (fun n => ¬ (syracuseVal n ≤ K)), (1 : ℝ) / (n : ℝ) ≤
        1 + (1 / ((2 ^ (K + 1) : ℕ) : ℝ)) * harmonicSum N := by
    refine le_trans ?_ (logWeight_three_mul_add_one_dvd_pow_two_le (K + 1) N)
    unfold logWeight
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [S, Finset.mem_filter] at hn ⊢
      refine ⟨hn.1.1, ?_⟩
      have hgt : K + 1 ≤ syracuseVal n := by omega
      have hpow_dvd : 2 ^ (K + 1) ∣ 2 ^ syracuseVal n := Nat.pow_dvd_pow 2 hgt
      have hmul := syracuseVal_mul_syracuseStep n
      exact dvd_trans hpow_dvd ⟨syracuseStep n, hmul.symm⟩
    · intro _ _ _; positivity
  -- Combine head + tail bounds
  have h1_lt : (4 * ((K + 1 : ℕ) : ℝ)) * (logWeight A (4 * N) / harmonicSum (4 * N)) *
      (harmonicSum (4 * N) / harmonicSum N) < ε / 3 := by
    have hd := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
    rw [Real.dist_eq, sub_zero] at hd
    exact lt_of_le_of_lt (le_abs_self _) hd
  have h2_lt : 1 / harmonicSum N < ε / 3 := by
    have hbig : 3 / ε < harmonicSum N := by
      have := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
      linarith
    rw [div_lt_iff₀ hHN_pos]
    have := (div_lt_iff₀ hε).mp hbig
    linarith
  have htotal : logWeight (fun n => A (syracuseStep n)) N / harmonicSum N ≤
      (4 * ((K + 1 : ℕ) : ℝ)) * (logWeight A (4 * N) / harmonicSum (4 * N)) *
        (harmonicSum (4 * N) / harmonicSum N) +
        1 / harmonicSum N + (1 : ℝ) / ((2 ^ (K + 1) : ℕ) : ℝ) := by
    have hrew : (4 * ((K + 1 : ℕ) : ℝ)) * (logWeight A (4 * N) / harmonicSum (4 * N)) *
        (harmonicSum (4 * N) / harmonicSum N) +
        1 / harmonicSum N + (1 : ℝ) / ((2 ^ (K + 1) : ℕ) : ℝ) =
        ((4 * ((K + 1 : ℕ) : ℝ)) * logWeight A (4 * N) +
          (1 + (1 / ((2 ^ (K + 1) : ℕ) : ℝ)) * harmonicSum N)) / harmonicSum N := by
      field_simp [hH4N_ne, ne_of_gt hHN_pos]
      ring
    rw [hrew]
    apply div_le_div_of_nonneg_right _ (le_of_lt hHN_pos)
    rw [hsplit]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (logWeight_nonneg _ _) (le_of_lt hHN_pos))]
  linarith

theorem hasLogDensityZero_syracuseIter_preimage {A : ℕ → Prop} (hA : HasLogDensityZero A) (k : ℕ) :
    HasLogDensityZero (fun n => A (syracuseIter k n)) := by
  induction k generalizing A with
  | zero =>
    have h0 : (fun n => A (syracuseIter 0 n)) = A := funext fun n => congrArg A (syracuseIter_zero n)
    rw [h0]
    exact hA
  | succ k ih =>
    have h1 : HasLogDensityZero (fun n => A (syracuseIter k (syracuseStep n))) :=
      hasLogDensityZero_syracuseStep_preimage (A := fun n => A (syracuseIter k n)) (ih hA)
    have hfun : (fun n => A (syracuseIter (k + 1) n)) =
        (fun n => A (syracuseIter k (syracuseStep n))) :=
      funext fun n => congrArg A (syracuseIter_succ k n)
    rw [hfun]
    exact h1

theorem hasLogDensityOne_syracuseIter_preimage {A : ℕ → Prop} (hA : HasLogDensityOne A) (k : ℕ) :
    HasLogDensityOne (fun n => A (syracuseIter k n)) := by
  rw [hasLogDensityOne_iff_compl_zero] at hA ⊢
  exact hasLogDensityZero_syracuseIter_preimage hA k

end PullbackInvariance

/-!
## 4. Exact `L^(1/2)` Transfer-Operator Contraction and Exponential Terras Tail Bound
-/

/-- Algebraic `L^(1/2)` weighted transfer-operator contraction constant
`ρ(1/2) = (1 + √3) / (2√2) ≈ 0.965926 < 1`. -/
noncomputable def rhoHalf : ℝ :=
  (1 + Real.sqrt 3) / (2 * Real.sqrt 2)

section TransferLHalf

theorem rhoHalf_pos : 0 < rhoHalf := by
  unfold rhoHalf
  positivity

/-- Exact algebraic contraction: `ρ(1/2) = (1 + √3) / (2√2) < 1`. -/
theorem rhoHalf_lt_one : rhoHalf < 1 := by
  unfold rhoHalf
  rw [div_lt_one (by positivity)]
  have hsq : (1 + Real.sqrt 3) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt3_lt : Real.sqrt 3 < 2 := by
      have : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    nlinarith
  nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 2]

/-- **Exact `L^(1/2)` Moment Identity over `Fin (2^k)`**:
the exact average of `√(3^(compOddCount k r) / 2^k)` over all `2^k` residue classes mod `2^k`
equals `ρ(1/2)^k = ((1 + √3) / (2√2))^k`. -/
theorem compOddCount_Lhalf_moment (k : ℕ) :
    (∑ r : Fin (2 ^ k), Real.sqrt ((3 : ℝ) ^ compOddCount k r.1 / (2 : ℝ) ^ k)) / (2 : ℝ) ^ k =
      rhoHalf ^ k := by
  have hfib :
      ∑ r : Fin (2 ^ k), Real.sqrt ((3 : ℝ) ^ compOddCount k r.1 / (2 : ℝ) ^ k) =
        ∑ m ∈ Finset.range (k + 1),
          (Nat.choose k m : ℝ) * Real.sqrt ((3 : ℝ) ^ m / (2 : ℝ) ^ k) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun r : Fin (2 ^ k) => compOddCount k r.1)
      (fun r _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (compOddCount_le k r.1)))]
    apply Finset.sum_congr rfl
    intro m _
    have hconst :
        ∑ r ∈ (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => compOddCount k r.1 = m),
          Real.sqrt ((3 : ℝ) ^ compOddCount k r.1 / (2 : ℝ) ^ k) =
        ∑ _r ∈ (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => compOddCount k r.1 = m),
          Real.sqrt ((3 : ℝ) ^ m / (2 : ℝ) ^ k) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [(Finset.mem_filter.mp hr).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, card_compOddCount_eq k m]
  rw [hfib]
  have hsqrt_pow_aux : ∀ (x : ℝ), 0 ≤ x → ∀ n : ℕ, Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
    intro x hx n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih]
  have hsqrt_pow : ∀ m, Real.sqrt ((3 : ℝ) ^ m / (2 : ℝ) ^ k) =
      (Real.sqrt 3) ^ m / (Real.sqrt 2) ^ k := by
    intro m
    rw [Real.sqrt_div (by positivity), hsqrt_pow_aux 3 (by norm_num) m, hsqrt_pow_aux 2 (by norm_num) k]
  have hsum :
      ∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℝ) * Real.sqrt ((3 : ℝ) ^ m / (2 : ℝ) ^ k) =
        (1 + Real.sqrt 3) ^ k / (Real.sqrt 2) ^ k := by
    have hbinom := add_pow (Real.sqrt 3) (1 : ℝ) k
    rw [add_comm] at hbinom
    rw [hbinom, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro m _
    rw [hsqrt_pow m, one_pow, mul_one]
    ring
  rw [hsum]
  unfold rhoHalf
  rw [div_pow, mul_pow, div_div]
  ring

/-- **Exponential Terras Tail Bound**: the fraction of residue classes mod `2^k` that fail
coefficient stopping at horizon `k` decays **exponentially** as `≤ ρ(1/2)^k ≈ 0.965926^k`
(strictly strengthening Chebyshev's `O(1/k)` bound). -/
theorem card_non_coeff_stopping_exp_bound (k : ℕ) :
    (((Finset.univ : Finset (Fin (2 ^ k))).filter
      (fun r => 2 ^ k ≤ 3 ^ compOddCount k r.1)).card : ℝ) / (2 : ℝ) ^ k ≤
      rhoHalf ^ k := by
  rw [← compOddCount_Lhalf_moment k]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let S := (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => 2 ^ k ≤ 3 ^ compOddCount k r.1)
  calc
    (S.card : ℝ) = ∑ _r ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ r ∈ S, Real.sqrt ((3 : ℝ) ^ compOddCount k r.1 / (2 : ℝ) ^ k) := by
        apply Finset.sum_le_sum
        intro r hr
        have hle : 2 ^ k ≤ 3 ^ compOddCount k r.1 := (Finset.mem_filter.mp hr).2
        have hleR : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ compOddCount k r.1 := by exact_mod_cast hle
        have hge1 : (1 : ℝ) ≤ (3 : ℝ) ^ compOddCount k r.1 / (2 : ℝ) ^ k := by
          rw [one_le_div (by positivity)]; exact hleR
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((3 : ℝ) ^ compOddCount k r.1 / (2 : ℝ) ^ k) := Real.sqrt_le_sqrt hge1
    _ ≤ ∑ r : Fin (2 ^ k), Real.sqrt ((3 : ℝ) ^ compOddCount k r.1 / (2 : ℝ) ^ k) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro _ _ _
        exact Real.sqrt_nonneg _

end TransferLHalf

/-!
## 5. Tao's `3`-adic Syracuse Random Walk: Exact Finite-Time Nilpotent Mixing on `ZMod (3^m)`
-/

/-- Explicit inverse of `2` modulo `3^m`: `((3^m + 1) / 2 : ZMod (3^m))`. -/
def inv2ModThreePow (m : ℕ) : ZMod (3 ^ m) :=
  (((3 ^ m + 1) / 2 : ℕ) : ZMod (3 ^ m))

/-- One step of the `3`-adic Syracuse walk modulo `3^m` with `2`-adic valuation `a`:
`x ↦ 2^(-a) * (3 * x + 1) (mod 3^m)`. -/
def syrMod (m a : ℕ) (x : ZMod (3 ^ m)) : ZMod (3 ^ m) :=
  inv2ModThreePow m ^ a * (3 * x + 1)

/-- Multi-step `3`-adic Syracuse walk driven by valuation list `as : List ℕ`. -/
def syrWalkMod (m : ℕ) : List ℕ → ZMod (3 ^ m) → ZMod (3 ^ m)
  | [], x => x
  | a :: rest, x => syrWalkMod m rest (syrMod m a x)

/-- The list of the first `k` Syracuse `2`-adic valuations starting from `n`. -/
def syracuseVals : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => syracuseVal n :: syracuseVals k (syracuseStep n)

/-- Period `φ(3^m) = 2 * 3^(m - 1)` of powers of `2` modulo `3^m` (`m ≥ 1`). -/
def syrPeriod (m : ℕ) : ℕ :=
  2 * 3 ^ (m - 1)

/-- Exact finite rational geometric weight `w_r = 2^(P - 1 - r) / (2^P - 1)` for `r ∈ Fin P`,
resulting from collapsing `Geom(1/2)` modulo `P = φ(3^m)`. -/
noncomputable def geomWeight (P : ℕ) (r : Fin P) : ℝ :=
  ((2 ^ (P - 1 - r.val) : ℕ) : ℝ) / (((2 ^ P - 1 : ℕ) : ℝ))

/-- Exact `k`-step transition kernel `K_m(k, x, y)` of Tao's `3`-adic Syracuse Markov chain
on `ZMod (3^m)`. -/
noncomputable def syrKernel (m : ℕ) : ℕ → ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y =>
      ∑ r : Fin (syrPeriod m),
        geomWeight (syrPeriod m) r * syrKernel m k (syrMod m (r.val + 1) x) y

/-- One step of Tao's `3`-adic Syracuse Markov operator on probability vectors `ZMod (3^m) → ℝ`. -/
noncomputable def syrMarkov (m : ℕ) (p : ZMod (3 ^ m) → ℝ) (y : ZMod (3 ^ m)) : ℝ :=
  ∑ x : ZMod (3 ^ m), syrKernel m 1 x y * p x

/-- Tao's exact `3`-adic Syracuse limiting measure `μ_m` on `ZMod (3^m)`. -/
noncomputable def syrMeasure (m : ℕ) (y : ZMod (3 ^ m)) : ℝ :=
  syrKernel m m 0 y

section TaoSyracuseWalk

private theorem three_pow_odd (m : ℕ) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

theorem two_mul_inv2ModThreePow (m : ℕ) : (2 : ZMod (3 ^ m)) * inv2ModThreePow m = 1 := by
  unfold inv2ModThreePow
  have hodd := three_pow_odd m
  have h2 : 2 * ((3 ^ m + 1) / 2) = 3 ^ m + 1 := by omega
  have hcast : ((2 * ((3 ^ m + 1) / 2) : ℕ) : ZMod (3 ^ m)) = ((3 ^ m + 1 : ℕ) : ZMod (3 ^ m)) :=
    congrArg (Nat.cast : ℕ → ZMod (3 ^ m)) h2
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add] at hcast
  simpa using hcast

/-- Compatibility with the actual Collatz/Syracuse orbit on `ℕ`:
`(syracuseStep n : ZMod (3^m)) = syrMod m (syracuseVal n) (n : ZMod (3^m))`. -/
theorem syrMod_realizes_syracuseStep (m n : ℕ) :
    (syracuseStep n : ZMod (3 ^ m)) = syrMod m (syracuseVal n) (n : ZMod (3 ^ m)) := by
  have hmul := syracuseVal_mul_syracuseStep n
  have hcast : ((2 ^ syracuseVal n * syracuseStep n : ℕ) : ZMod (3 ^ m)) =
      ((3 * n + 1 : ℕ) : ZMod (3 ^ m)) :=
    congrArg (Nat.cast : ℕ → ZMod (3 ^ m)) hmul
  push_cast at hcast
  unfold syrMod
  calc
    (syracuseStep n : ZMod (3 ^ m))
        = (inv2ModThreePow m * (2 : ZMod (3 ^ m))) ^ syracuseVal n * (syracuseStep n : ZMod (3 ^ m)) := by
          rw [mul_comm (inv2ModThreePow m), two_mul_inv2ModThreePow, one_pow, one_mul]
    _ = inv2ModThreePow m ^ syracuseVal n *
          ((2 : ZMod (3 ^ m)) ^ syracuseVal n * (syracuseStep n : ZMod (3 ^ m))) := by
          rw [mul_pow]; ring
    _ = inv2ModThreePow m ^ syracuseVal n * (3 * (n : ZMod (3 ^ m)) + 1) := by rw [hcast]

/-- Multi-step realization: `(syracuseIter k n : ZMod (3^m)) = syrWalkMod m (syracuseVals k n) n`. -/
theorem syrWalkMod_realizes_syracuseIter (m k n : ℕ) :
    (syracuseIter k n : ZMod (3 ^ m)) = syrWalkMod m (syracuseVals k n) (n : ZMod (3 ^ m)) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [syracuseIter_succ, syracuseVals, syrWalkMod, ← syrMod_realizes_syracuseStep m n]
    exact ih (syracuseStep n)

/-- **Exact Pathwise `3^k` Contraction**:
`syrWalkMod m as x - syrWalkMod m as y = (inv2 m)^(as.sum) * 3^(as.length) * (x - y)`. -/
theorem syrWalkMod_sub (m : ℕ) (as : List ℕ) (x y : ZMod (3 ^ m)) :
    syrWalkMod m as x - syrWalkMod m as y =
      inv2ModThreePow m ^ as.sum * (3 : ZMod (3 ^ m)) ^ as.length * (x - y) := by
  induction as generalizing x y with
  | nil => simp [syrWalkMod]
  | cons a rest ih =>
    simp only [syrWalkMod, List.sum_cons, List.length_cons]
    rw [ih]
    have hstep : syrMod m a x - syrMod m a y = inv2ModThreePow m ^ a * 3 * (x - y) := by
      unfold syrMod; ring
    rw [hstep, pow_add, pow_succ]
    ring

/-- **Pathwise Finite-Time Nilpotent Mixing**: for every valuation list of length `≥ m`,
`syrWalkMod m as x` is completely independent of the starting state `x ∈ ZMod (3^m)`. -/
theorem syrWalkMod_indep_of_le_length (m : ℕ) (as : List ℕ) (hlen : m ≤ as.length)
    (x y : ZMod (3 ^ m)) :
    syrWalkMod m as x = syrWalkMod m as y := by
  have hsub := syrWalkMod_sub m as x y
  have h3pow : (3 : ZMod (3 ^ m)) ^ as.length = 0 := by
    have hdvd : 3 ^ m ∣ 3 ^ as.length := Nat.pow_dvd_pow 3 hlen
    have hcast : ((3 ^ as.length : ℕ) : ZMod (3 ^ m)) = 0 :=
      (ZMod.natCast_eq_zero_iff (3 ^ as.length) (3 ^ m)).mpr hdvd
    simpa using hcast
  rw [h3pow, mul_zero, zero_mul] at hsub
  exact sub_eq_zero.mp hsub

theorem geomWeight_nonneg (P : ℕ) (r : Fin P) : 0 ≤ geomWeight P r := by
  unfold geomWeight
  positivity

theorem sum_geomWeight {P : ℕ} (hP : 0 < P) : ∑ r : Fin P, geomWeight P r = 1 := by
  unfold geomWeight
  rw [← Finset.sum_div]
  have hsum_nat : ∑ r : Fin P, 2 ^ (P - 1 - r.val) = 2 ^ P - 1 := by
    have hrev : ∑ r : Fin P, 2 ^ (P - 1 - r.val) = ∑ j ∈ Finset.range P, 2 ^ j := by
      refine Finset.sum_bij (fun r _ => P - 1 - r.val) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_range.mpr (by omega)
      · intro a _ b _ hab; exact Fin.ext (by omega)
      · intro j hj
        have hlt := Finset.mem_range.mp hj
        exact ⟨⟨P - 1 - j, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro _ _; rfl
    rw [hrev]
    clear hrev hP
    induction P with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      omega
  have hsum_R : ∑ r : Fin P, ((2 ^ (P - 1 - r.val) : ℕ) : ℝ) = ((2 ^ P - 1 : ℕ) : ℝ) := by
    exact_mod_cast hsum_nat
  rw [hsum_R]
  have hne : ((2 ^ P - 1 : ℕ) : ℝ) ≠ 0 := by
    have h2 : 2 ≤ 2 ^ P := by
      calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hP
    exact Nat.cast_ne_zero.mpr (by omega)
  exact div_self hne

private theorem syrPeriod_pos (m : ℕ) : 0 < syrPeriod m := by
  unfold syrPeriod; positivity

theorem syrKernel_nonneg (m k : ℕ) (x y : ZMod (3 ^ m)) : 0 ≤ syrKernel m k x y := by
  induction k generalizing x with
  | zero => unfold syrKernel; split <;> norm_num
  | succ k ih =>
    unfold syrKernel
    apply Finset.sum_nonneg
    intro r _
    exact mul_nonneg (geomWeight_nonneg _ r) (ih _)

theorem sum_syrKernel (m k : ℕ) (x : ZMod (3 ^ m)) : ∑ y : ZMod (3 ^ m), syrKernel m k x y = 1 := by
  induction k generalizing x with
  | zero =>
    simp [syrKernel]
  | succ k ih =>
    unfold syrKernel
    rw [Finset.sum_comm]
    calc
      ∑ r : Fin (syrPeriod m), ∑ y : ZMod (3 ^ m),
          geomWeight (syrPeriod m) r * syrKernel m k (syrMod m (r.val + 1) x) y
          = ∑ r : Fin (syrPeriod m),
              geomWeight (syrPeriod m) r *
                ∑ y : ZMod (3 ^ m), syrKernel m k (syrMod m (r.val + 1) x) y := by
            apply Finset.sum_congr rfl; intro r _; rw [← Finset.mul_sum]
      _ = ∑ r : Fin (syrPeriod m), geomWeight (syrPeriod m) r * 1 := by
            apply Finset.sum_congr rfl; intro r _; rw [ih]
      _ = 1 := by simp [sum_geomWeight (syrPeriod_pos m)]

theorem syrKernel_add (m k₁ k₂ : ℕ) (x z : ZMod (3 ^ m)) :
    syrKernel m (k₁ + k₂) x z = ∑ y : ZMod (3 ^ m), syrKernel m k₁ x y * syrKernel m k₂ y z := by
  induction k₁ generalizing x with
  | zero =>
    simp [syrKernel]
  | succ k₁ ih =>
    rw [Nat.succ_add]
    calc
      syrKernel m (k₁ + k₂ + 1) x z
          = ∑ r : Fin (syrPeriod m), geomWeight (syrPeriod m) r * syrKernel m (k₁ + k₂) (syrMod m (r.val + 1) x) z := rfl
      _ = ∑ r : Fin (syrPeriod m), geomWeight (syrPeriod m) r *
              ∑ y : ZMod (3 ^ m), syrKernel m k₁ (syrMod m (r.val + 1) x) y * syrKernel m k₂ y z := by
            apply Finset.sum_congr rfl; intro r _; rw [ih]
      _ = ∑ r : Fin (syrPeriod m), ∑ y : ZMod (3 ^ m),
            geomWeight (syrPeriod m) r * syrKernel m k₁ (syrMod m (r.val + 1) x) y * syrKernel m k₂ y z := by
            apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro y _; ring
      _ = ∑ y : ZMod (3 ^ m), ∑ r : Fin (syrPeriod m),
            geomWeight (syrPeriod m) r * syrKernel m k₁ (syrMod m (r.val + 1) x) y * syrKernel m k₂ y z :=
            Finset.sum_comm
      _ = ∑ y : ZMod (3 ^ m),
            (∑ r : Fin (syrPeriod m), geomWeight (syrPeriod m) r * syrKernel m k₁ (syrMod m (r.val + 1) x) y) *
              syrKernel m k₂ y z := by
            apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_mul]
      _ = ∑ y : ZMod (3 ^ m), syrKernel m (k₁ + 1) x y * syrKernel m k₂ y z := rfl

/-- Exact kernel representation of `k`-step iteration of `syrMarkov m`. -/
theorem syrMarkov_iter_eq_sum_kernel (m k : ℕ) (p : ZMod (3 ^ m) → ℝ) (y : ZMod (3 ^ m)) :
    ((syrMarkov m)^[k]) p y = ∑ x : ZMod (3 ^ m), syrKernel m k x y * p x := by
  induction k generalizing p with
  | zero =>
    simp [syrKernel]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (syrMarkov m p)]
    calc
      ∑ z : ZMod (3 ^ m), syrKernel m k z y * syrMarkov m p z
          = ∑ z : ZMod (3 ^ m), syrKernel m k z y *
              ∑ x : ZMod (3 ^ m), syrKernel m 1 x z * p x := rfl
      _ = ∑ z : ZMod (3 ^ m), ∑ x : ZMod (3 ^ m),
            syrKernel m 1 x z * syrKernel m k z y * p x := by
            apply Finset.sum_congr rfl; intro z _; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _; ring
      _ = ∑ x : ZMod (3 ^ m), ∑ z : ZMod (3 ^ m),
            syrKernel m 1 x z * syrKernel m k z y * p x := Finset.sum_comm
      _ = ∑ x : ZMod (3 ^ m),
            (∑ z : ZMod (3 ^ m), syrKernel m 1 x z * syrKernel m k z y) * p x := by
            apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_mul]
      _ = ∑ x : ZMod (3 ^ m), syrKernel m (1 + k) x y * p x := by
            apply Finset.sum_congr rfl; intro x _; rw [← syrKernel_add m 1 k x y]
      _ = ∑ x : ZMod (3 ^ m), syrKernel m (k + 1) x y * p x := by
            rw [Nat.add_comm 1 k]

/-- Exact `3^k`-contraction invariance of `syrKernel`. -/
theorem syrKernel_eq_of_three_pow_mul_sub_eq_zero (m k : ℕ) (x x' y : ZMod (3 ^ m))
    (h : (3 : ZMod (3 ^ m)) ^ k * (x - x') = 0) :
    syrKernel m k x y = syrKernel m k x' y := by
  induction k generalizing x x' with
  | zero =>
    simp only [pow_zero, one_mul] at h
    have hx : x = x' := sub_eq_zero.mp h
    rw [hx]
  | succ k ih =>
    unfold syrKernel
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    apply ih
    have hstep : syrMod m (r.val + 1) x - syrMod m (r.val + 1) x' =
        inv2ModThreePow m ^ (r.val + 1) * (3 * (x - x')) := by
      unfold syrMod; ring
    rw [hstep]
    calc
      (3 : ZMod (3 ^ m)) ^ k * (inv2ModThreePow m ^ (r.val + 1) * (3 * (x - x')))
          = inv2ModThreePow m ^ (r.val + 1) * ((3 : ZMod (3 ^ m)) ^ (k + 1) * (x - x')) := by
            rw [pow_succ]; ring
      _ = 0 := by rw [h, mul_zero]

theorem syrKernel_indep_of_le (m k : ℕ) (hk : m ≤ k) (x x' y : ZMod (3 ^ m)) :
    syrKernel m k x y = syrKernel m k x' y := by
  apply syrKernel_eq_of_three_pow_mul_sub_eq_zero
  have hdvd : 3 ^ m ∣ 3 ^ k := Nat.pow_dvd_pow 3 hk
  have hcast : ((3 ^ k : ℕ) : ZMod (3 ^ m)) = 0 :=
    (ZMod.natCast_eq_zero_iff (3 ^ k) (3 ^ m)).mpr hdvd
  have h3 : (3 : ZMod (3 ^ m)) ^ k = 0 := by simpa using hcast
  rw [h3, zero_mul]

theorem syrMarkov_sum_eq (m : ℕ) (p : ZMod (3 ^ m) → ℝ) :
    ∑ y : ZMod (3 ^ m), syrMarkov m p y = ∑ x : ZMod (3 ^ m), p x := by
  unfold syrMarkov
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_mul, sum_syrKernel m 1 x, one_mul]

theorem syrMarkov_iter_sum_eq (m k : ℕ) (p : ZMod (3 ^ m) → ℝ) :
    ∑ y : ZMod (3 ^ m), ((syrMarkov m)^[k]) p y = ∑ x : ZMod (3 ^ m), p x := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, syrMarkov_sum_eq]

/-- **Tao's `3`-adic Syracuse Walk — Exact Finite-Time Nilpotent Mixing Theorem**:
for every `m`, every `k ≥ m`, and every probability vector `p` on `ZMod (3^m)` (`∑ x, p x = 1`),
`((syrMarkov m)^[k]) p = syrMeasure m` **identically**! -/
theorem syrMarkov_iter_eq_syrMeasure (m k : ℕ) (hk : m ≤ k) (p : ZMod (3 ^ m) → ℝ)
    (hp : ∑ x : ZMod (3 ^ m), p x = 1) :
    ((syrMarkov m)^[k]) p = syrMeasure m := by
  have hbase : ∀ q : ZMod (3 ^ m) → ℝ, (∑ x, q x = 1) → ((syrMarkov m)^[m]) q = syrMeasure m := by
    intro q hq
    funext y
    rw [syrMarkov_iter_eq_sum_kernel]
    calc
      ∑ x : ZMod (3 ^ m), syrKernel m m x y * q x
          = ∑ x : ZMod (3 ^ m), syrKernel m m 0 y * q x := by
            apply Finset.sum_congr rfl
            intro x _
            rw [syrKernel_indep_of_le m m le_rfl x 0 y]
      _ = syrKernel m m 0 y * ∑ x : ZMod (3 ^ m), q x := by rw [← Finset.mul_sum]
      _ = syrMeasure m y := by rw [hq, mul_one]; rfl
  have hsplit : k = m + (k - m) := by omega
  rw [hsplit, Function.iterate_add_apply]
  exact hbase _ (by rw [syrMarkov_iter_sum_eq, hp])

theorem syrMeasure_nonneg (m : ℕ) (y : ZMod (3 ^ m)) : 0 ≤ syrMeasure m y :=
  syrKernel_nonneg m m 0 y

theorem syrMeasure_sum_eq_one (m : ℕ) : ∑ y : ZMod (3 ^ m), syrMeasure m y = 1 :=
  sum_syrKernel m m 0

/-- Tao's limiting `3`-adic measure `μ_m` is stationary under `syrMarkov m`. -/
theorem syrMeasure_stationary (m : ℕ) : syrMarkov m (syrMeasure m) = syrMeasure m := by
  have h1 := syrMarkov_iter_eq_syrMeasure m (m + 1) (by omega) (syrMeasure m) (syrMeasure_sum_eq_one m)
  have h2 := syrMarkov_iter_eq_syrMeasure m m le_rfl (syrMeasure m) (syrMeasure_sum_eq_one m)
  rw [Function.iterate_succ_apply', h2] at h1
  exact h1

/-- Tao's limiting `3`-adic measure `μ_m` is the **unique** stationary probability distribution
of `syrMarkov m`. -/
theorem syrMeasure_unique (m : ℕ) (p : ZMod (3 ^ m) → ℝ)
    (hp_sum : ∑ x : ZMod (3 ^ m), p x = 1)
    (hp_stat : syrMarkov m p = p) :
    p = syrMeasure m := by
  have hfix : ∀ k, ((syrMarkov m)^[k]) p = p := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hp_stat]
  rw [← hfix m]
  exact syrMarkov_iter_eq_syrMeasure m m le_rfl p hp_sum

/-- For `m ≥ 1`, Tao's Syracuse measure `μ_m` vanishes identically on multiples of `3`
(`(3 : ZMod (3^m)) ∣ y`). -/
theorem syrMeasure_zero_of_three_dvd {m : ℕ} (hm : 1 ≤ m) {y : ZMod (3 ^ m)}
    (hdvd : (3 : ZMod (3 ^ m)) ∣ y) :
    syrMeasure m y = 0 := by
  rw [← syrMeasure_stationary m]
  unfold syrMarkov
  apply Finset.sum_eq_zero
  intro x _
  have hker : syrKernel m 1 x y = 0 := by
    unfold syrKernel
    apply Finset.sum_eq_zero
    intro r _
    have hne : syrMod m (r.val + 1) x ≠ y := by
      intro heq
      rcases hdvd with ⟨z, rfl⟩
      unfold syrMod at heq
      have hmul : (2 : ZMod (3 ^ m)) ^ (r.val + 1) * (3 * z) = 3 * x + 1 := by
        calc
          (2 : ZMod (3 ^ m)) ^ (r.val + 1) * (3 * z)
              = (2 : ZMod (3 ^ m)) ^ (r.val + 1) * (inv2ModThreePow m ^ (r.val + 1) * (3 * x + 1)) := by
                rw [← heq]
          _ = ((2 : ZMod (3 ^ m)) * inv2ModThreePow m) ^ (r.val + 1) * (3 * x + 1) := by
                rw [mul_pow]; ring
          _ = 3 * x + 1 := by rw [two_mul_inv2ModThreePow, one_pow, one_mul]
      have h3_dvd_one : (3 : ZMod (3 ^ m)) ∣ 1 := by
        refine ⟨(2 : ZMod (3 ^ m)) ^ (r.val + 1) * z - x, ?_⟩
        calc
          (1 : ZMod (3 ^ m)) = (2 : ZMod (3 ^ m)) ^ (r.val + 1) * (3 * z) - 3 * x := by
            rw [hmul]; ring
          _ = 3 * ((2 : ZMod (3 ^ m)) ^ (r.val + 1) * z - x) := by ring
      rcases h3_dvd_one with ⟨w, hw⟩
      have h3_pow : (3 : ZMod (3 ^ m)) ^ m = 0 := by
        have hcast : ((3 ^ m : ℕ) : ZMod (3 ^ m)) = 0 := ZMod.natCast_self (3 ^ m)
        rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
        exact hcast
      have h3_pow_eq : (3 : ZMod (3 ^ m)) ^ (m - 1) * 1 = (3 : ZMod (3 ^ m)) ^ (m - 1) * (3 * w) := by
        rw [← hw]
      have hlhs : (3 : ZMod (3 ^ m)) ^ (m - 1) * (3 * w) = 0 := by
        calc
          (3 : ZMod (3 ^ m)) ^ (m - 1) * (3 * w)
              = (3 : ZMod (3 ^ m)) ^ ((m - 1) + 1) * w := by rw [pow_succ]; ring
          _ = (3 : ZMod (3 ^ m)) ^ m * w := by rw [Nat.sub_add_cancel hm]
          _ = 0 := by rw [h3_pow, zero_mul]
      rw [mul_one, hlhs] at h3_pow_eq
      have hnat : ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)) = 0 := by simpa using h3_pow_eq
      have hdvd_nat : 3 ^ m ∣ 3 ^ (m - 1) := (ZMod.natCast_eq_zero_iff _ _).mp hnat
      have hle_nat : 3 ^ m ≤ 3 ^ (m - 1) := Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd_nat
      have hlt_nat : 3 ^ (m - 1) < 3 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    simp [syrKernel, hne]
  rw [hker, zero_mul]

/-- Exact evaluation of Tao's `m = 1` Syracuse measure mod `3`: `μ₁ = (0, 1/3, 2/3)`. -/
theorem syrMeasure_one_eval :
    syrMeasure 1 0 = 0 ∧ syrMeasure 1 1 = 1 / 3 ∧ syrMeasure 1 2 = 2 / 3 := by
  have hinv : inv2ModThreePow 1 = (2 : ZMod 3) := by decide
  have hm0 : syrMod 1 1 0 = (2 : ZMod 3) := by unfold syrMod; rw [hinv]; decide
  have hm1 : syrMod 1 2 0 = (1 : ZMod 3) := by unfold syrMod; rw [hinv]; decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · unfold syrMeasure syrKernel
    change ∑ r : Fin 2, geomWeight 2 r * syrKernel 1 0 (syrMod 1 (r.val + 1) 0) 0 = 0
    rw [Fin.sum_univ_two]
    simp [syrKernel, hm0, hm1, h20, h10]
  · unfold syrMeasure syrKernel
    change ∑ r : Fin 2, geomWeight 2 r * syrKernel 1 0 (syrMod 1 (r.val + 1) 0) 1 = 1 / 3
    rw [Fin.sum_univ_two]
    simp [geomWeight, syrKernel, hm0, hm1, h21]
  · unfold syrMeasure syrKernel
    change ∑ r : Fin 2, geomWeight 2 r * syrKernel 1 0 (syrMod 1 (r.val + 1) 0) 2 = 2 / 3
    rw [Fin.sum_univ_two]
    simp [geomWeight, syrKernel, hm0, hm1, h12]

end TaoSyracuseWalk

end
