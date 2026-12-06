module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Collatz.WallOneTelescopingKernelMinkowskiBarrierAndQuarterConeContraction

@[expose] public section

/-!
# Phase 25 Pillar 1 Wave 4 — Universal `ℤ`-Commutator Chasm (`[IV1A]`), Exact Real-Space Zero-Mean `3`-Fiber Identity (`[IV1B]`), Singular-Weight Blowup Barrier (`[IV1C]`), Barrier #6 (`[IW1A]`), & Exact Joint `k`-Step Commutator Cauchy–Schwarz Law (`[IW1B–C]`)

Pure deep Wall-1 operator, commutator, & `3`-adic Fourier theory (ZERO prime tables, ZERO `4ℤ` ladders):

1. **§1 `[IV1A]` Universal `ℤ`-Commutator Chasm & `ℚ`-Injectivity Theorem (`∀` odd `a ≥ 3`, ALL `k ≥ 1`)**:
   - **`TRUE` (`V ≥ 1`)**: `true_genWordRat_injective` proves 100% `ℚ`-injectivity (`W_a(v)/2^S` has ZERO collisions at ANY length `k ≥ 1`, ANY odd `a ≥ 3`!), and **`true_same_slope_diff_not_int`** proves that for EVERY distinct same-slope pair `v ≠ v'` (`∑ v = ∑ v' = S`), `2^S ∤ (W_a(v) - W_a(v'))`, hence `W_a(v)/2^S - W_a(v')/2^S ∉ ℤ` ALWAYS!
   - **`SHIFT` (`V ≥ 0`) Contrast**: `shift_universal_integer_commutator` constructs the universal `k = 3` integer same-slope commutator `Δ((1, 0, j-1), (0, 0, j)) = (a + 1) / 2^j ∈ ℤ_{>0}` for EVERY odd `a ≥ 3` and EVERY `1 ≤ j` with `2^j ∣ (a + 1)` (always `j = 1 → (a+1)/2 ∈ ℤ_{>0}`!), and `shift_mersenne_rational_collision` constructs the universal `L = 3` `x_0 = 0` exact `ℚ`-collision for ALL Mersenne `a = 2^t - 1` (`t ≥ 2`).

2. **§2 `[IV1B]` Exact Real-Space Zero-Mean `3`-Fiber Identity & Poisson Series Dual (BOTH `V ≥ 1` & `V ≥ 0`!)**:
   - `shellL2P_eq_fiberOsc_l2`: `shellL2P p m = 3^(m+1) ∑_x (fiberOsc m μ_{m+1} x)^2`.
   - `multLogKernel_half_eq_tsum_cos`: exact Poisson series `K_{1/2}(θ) = ∑_{k ≥ 0} 2 · 4^{-(k+1)} cos((k+1) θ)`.
   - **`shellL2_diff_eq_realSpace_fiberOsc_tsum`**: exact real-space zero-mean `3`-fiber autocorrelation identity
     `shellL2P (1/2) (m+1) - shellL2P (1/2) m = ∑_{k ≥ 0} 2 · 4^{-(k+1)} · 3^(m+1) ∑_x δ_{m+1}(x) δ_{m+1}(4^{k+1} x + (4^{k+1}-1)/3)`
     for BOTH `TRUE` (`V ≥ 1`, i.e. `shellL2 (n+1) - shellL2 n`) AND `SHIFT` (`V ≥ 0`)!

3. **§3 `[IV1C]` Universal Singular-Weight Operator-Norm Blowup Barrier (`∀ p ∈ (0, 1), ∀ γ > 0, ∀ n : ℕ`)**:
   - Exact cube-root-of-unity cancellation `‖1 + a ω + a^2 ω^2‖^2 / (1 - a^3)^2 = 1 / (1 + a + a^2) > 1/3`
     on the explicit unit preimage `x_* = (3^(n+2) + 1) / 2 ↦ 1 (mod 3^(n+2))`, proving
     **`singular_weight_operator_norm_blowup`**:
     `‖W_{n+1}^{(γ)} A_n^{(p)} (W_n^{(γ)})^{-1} e_{t_0}‖_2^2 ≥ (p^2 / 3) · (3^(n+1))^{2γ} → +∞`!

4. **§4 `[IW1A–C]` Barrier #6 (`3`-Fiber `L^∞` Floor `> 1`), Exact Joint `k`-Step Commutator Cauchy–Schwarz Law, & Wiener `p < 1/5` Threshold**:
   - **`barrier_six_zero_mean_three_fiber_linf_gt_one`**: exact closed forms for `syrMeasureP p 2 2` and
     `syrMeasureP p 2 8`, proving `((2 - p)/3) · max (9 · μ_2(2)) (9 · μ_2(8)) > 1` strictly for ALL `p ∈ (0, 1)`
     (exact `3r/(1+r^2+r^4)` at `x = 2`, exact `11/7` at `p = 1/2, x = 8`).
   - **`shellCharVecP_eq_shellOpPIter`**, **`shellOpPIter_joint_commutator_cauchy_schwarz`**,
     **`jointKernelEnergy_one_exact`**, & **`syrCharFunP_joint_commutator_bound`**:
     `‖syrCharFunP p (n + k + 1) (twoPowMod (n + k) s)‖^2 ≤ shellL2P p n · jointKernelEnergy p n k s`,
     with exact `k = 1` formula `jointKernelEnergy p n 1 s = (p / (2 - p)) · (1 - r^{2 L_n}) / (1 + r^{L_n} + r^{2 L_n}) < p / (2 - p)`!
   - **`wiener_algebra_threshold_iff_lt_one_fifth`**: `3 · Λ(3, p) < 1 ↔ p < 1 / 5` + conditional `ℓ^1` Fourier decay.
-/

namespace WallOneIntegerCommutatorChasmRealSpaceFiberSingularBarrierAndJointLaw

open scoped BigOperators
open Filter Topology
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder
open WallOneGeneralizedAPCriticalityOperatorNormIllusionAndFiftyOnePointLadder
open WallOneUnitaryShiftGramBarrierRationalInjectivityAndFiftyTwoPointLadder
open WallOneTwoAdicCollisionClassificationTwoStepTraceBarrierAndSubcriticalPhase
open WallOneAllDOperatorNormIllusionSubcriticalShiftedBlowupAndExactLqSharpness
open WallOneTelescopingKernelMinkowskiBarrierAndQuarterConeContraction

-- ============================================================================
-- §1. UNIVERSAL `ℤ`-COMMUTATOR CHASM & `ℚ`-INJECTIVITY (`[IV1A]`)
--     (`∀` odd `a ≥ 3`, ALL `k ≥ 1`, `TRUE` `V ≥ 1` vs `SHIFT` `V ≥ 0`!)
-- ============================================================================

/-- Prefix sum `s_j(v) = ∑_{i < j} v_i` of a `k`-step `2`-adic valuation word `v : Fin k → ℕ`. -/
def genPrefixSum {k : ℕ} (v : Fin k → ℕ) (j : Fin k) : ℕ :=
  ∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val < j.val), v i

/-- Total `2`-adic valuation sum `S(v) = ∑_{i} v_i`. -/
def genTotalSum {k : ℕ} (v : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, v i

/-- General-`a` Syracuse word numerator `W_a(v) = ∑_{j=0}^{k-1} a^{k - 1 - j} · 2^{s_j(v)}`. -/
def genWordNum (a : ℕ) {k : ℕ} (v : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, a ^ (k - 1 - j.val) * 2 ^ (genPrefixSum v j)

/-- Exact rational image `X_a(v) = W_a(v) / 2^{S(v)} ∈ ℚ` of `x_0 = 0` under word `v`. -/
def genWordRat (a : ℕ) {k : ℕ} (v : Fin k → ℕ) : ℚ :=
  (genWordNum a v : ℚ) / ((2 ^ (genTotalSum v) : ℕ) : ℚ)

private theorem genPrefixSum_zero {k : ℕ} (hk : 0 < k) (v : Fin k → ℕ) :
    genPrefixSum v ⟨0, hk⟩ = 0 := by
  unfold genPrefixSum
  have hempty : ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < 0)) = ∅ := by
    ext i; simp
  rw [hempty, Finset.sum_empty]

private theorem genPrefixSum_add_le_of_lt {k : ℕ} (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i)
    {j₁ j₂ : Fin k} (h : j₁.val < j₂.val) :
    genPrefixSum v j₁ + 1 ≤ genPrefixSum v j₂ := by
  unfold genPrefixSum
  let S1 := (Finset.univ : Finset (Fin k)).filter (fun i => i.val < j₁.val)
  let S2 := (Finset.univ : Finset (Fin k)).filter (fun i => i.val < j₂.val)
  have hmem : j₁ ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have hnot : j₁ ∉ S1 := by simp [S1]
  have hsub : insert j₁ S1 ⊆ S2 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi1
    · exact hmem
    · simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 ⊢
      omega
  have hle := Finset.sum_le_sum_of_subset (f := v) hsub
  rw [Finset.sum_insert hnot] at hle
  dsimp only [S1, S2] at hle
  have hv1 := hv j₁
  omega

private theorem genPrefixSum_add_one_le_total {k : ℕ} (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i)
    (j : Fin k) : genPrefixSum v j + 1 ≤ genTotalSum v := by
  unfold genPrefixSum genTotalSum
  let S := (Finset.univ : Finset (Fin k)).filter (fun i => i.val < j.val)
  have hnot : j ∉ S := by simp [S]
  have hsub : insert j S ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := v) hsub
  rw [Finset.sum_insert hnot] at hle
  dsimp only [S] at hle
  have hv1 := hv j
  omega

private theorem genPrefixSum_succ {k : ℕ} (v : Fin k → ℕ) (j : ℕ) (hj : j + 1 < k) :
    genPrefixSum v ⟨j + 1, hj⟩ = genPrefixSum v ⟨j, by omega⟩ + v ⟨j, by omega⟩ := by
  unfold genPrefixSum
  let S1 := (Finset.univ : Finset (Fin k)).filter (fun i => i.val < j)
  let S2 := (Finset.univ : Finset (Fin k)).filter (fun i => i.val < j + 1)
  have hnot : (⟨j, by omega⟩ : Fin k) ∉ S1 := by simp [S1]
  have heq : S2 = insert ⟨j, by omega⟩ S1 := by
    ext i
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  change ∑ i ∈ S2, v i = ∑ i ∈ S1, v i + v ⟨j, by omega⟩
  rw [heq, Finset.sum_insert hnot, add_comm]

private theorem genWordNum_odd_of_pos {a k : ℕ} (ha : Odd a) (hk : 1 ≤ k)
    (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i) : Odd (genWordNum a v) := by
  unfold genWordNum
  let j0 : Fin k := ⟨0, by omega⟩
  have hsplit : ∑ j : Fin k, a ^ (k - 1 - j.val) * 2 ^ genPrefixSum v j =
      a ^ (k - 1 - j0.val) * 2 ^ genPrefixSum v j0 +
      ∑ j ∈ (Finset.univ : Finset (Fin k)).erase j0, a ^ (k - 1 - j.val) * 2 ^ genPrefixSum v j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
  rw [hsplit, genPrefixSum_zero (by omega) v, pow_zero, mul_one]
  have hodd0 : Odd (a ^ (k - 1 - j0.val)) := ha.pow
  have heven_rest : Even (∑ j ∈ (Finset.univ : Finset (Fin k)).erase j0,
      a ^ (k - 1 - j.val) * 2 ^ genPrefixSum v j) := by
    have hdvd2 : 2 ∣ ∑ j ∈ (Finset.univ : Finset (Fin k)).erase j0,
        a ^ (k - 1 - j.val) * 2 ^ genPrefixSum v j := by
      refine Finset.dvd_sum fun j hj => ?_
      have hjne : j ≠ j0 := (Finset.mem_erase.mp hj).1
      have hjpos : 0 < j.val := by
        by_contra h0; exact hjne (Fin.ext (by dsimp only [j0]; omega))
      have hge1 : 1 ≤ genPrefixSum v j := by
        have h := genPrefixSum_add_le_of_lt v hv (j₁ := j0) (j₂ := j) hjpos
        rw [genPrefixSum_zero (by omega) v] at h; omega
      exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
    rcases hdvd2 with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  exact hodd0.add_even heven_rest

private theorem exists_prefix_diff_of_ne_same_sum {k : ℕ} {v v' : Fin k → ℕ}
    (hne : v ≠ v') (hsum : genTotalSum v = genTotalSum v') :
    ∃ j : Fin k, genPrefixSum v j ≠ genPrefixSum v' j := by
  by_contra hall
  push Not at hall
  have heq : ∀ i : Fin k, v i = v' i := by
    intro i
    by_cases hi : i.val + 1 < k
    · have h1 := genPrefixSum_succ v i.val hi
      have h2 := genPrefixSum_succ v' i.val hi
      have hp1 := hall ⟨i.val + 1, hi⟩
      have hp0 := hall i
      have hi_eq : (⟨i.val, by omega⟩ : Fin k) = i := Fin.ext rfl
      rw [hi_eq] at h1 h2
      omega
    · have hi_last : i.val + 1 = k := by omega
      have hsplit : ∀ w : Fin k → ℕ, genTotalSum w = genPrefixSum w i + w i := by
        intro w
        unfold genTotalSum genPrefixSum
        have huniv : (Finset.univ : Finset (Fin k)) =
            insert i ((Finset.univ : Finset (Fin k)).filter (fun r => r.val < i.val)) := by
          ext r
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
            Fin.ext_iff]
          have := r.isLt; omega
        have hnot : i ∉ (Finset.univ : Finset (Fin k)).filter (fun r => r.val < i.val) := by simp
        conv_lhs => rw [huniv, Finset.sum_insert hnot]
        omega
      have hv1 := hsplit v
      have hv2 := hsplit v'
      have hp := hall i
      omega
  exact hne (funext heq)

/-- **4-LINE `v_2` CHASM THEOREM FOR `TRUE` (`V ≥ 1`, `[IV1A]`)**:
For EVERY odd `a`, EVERY `k ≥ 1`, and EVERY distinct same-slope pair `v ≠ v' : Fin k → ℕ`
with `∀ i, 1 ≤ v i ∧ 1 ≤ v' i` and `genTotalSum v = genTotalSum v'`:
1. `(2 ^ (genTotalSum v) : ℤ) ∤ ((genWordNum a v : ℤ) - (genWordNum a v' : ℤ))`,
2. **`genWordRat a v - genWordRat a v' ∉ ℤ`** (`∀ n : ℤ, genWordRat a v - genWordRat a v' ≠ n`),
3. `genWordNum a v ≠ genWordNum a v'`! -/
theorem true_same_slope_diff_not_int {a k : ℕ} (ha : Odd a)
    {v v' : Fin k → ℕ} (hv : ∀ i, 1 ≤ v i) (hv' : ∀ i, 1 ≤ v' i)
    (hne : v ≠ v') (hsum : genTotalSum v = genTotalSum v') :
    ¬ (((2 ^ (genTotalSum v) : ℕ) : ℤ) ∣ ((genWordNum a v : ℤ) - (genWordNum a v' : ℤ))) ∧
    (∀ n : ℤ, genWordRat a v - genWordRat a v' ≠ (n : ℚ)) ∧
    genWordNum a v ≠ genWordNum a v' := by
  have hex : ∃ n : ℕ, ∃ h : n < k, genPrefixSum v ⟨n, h⟩ ≠ genPrefixSum v' ⟨n, h⟩ := by
    obtain ⟨j, hj⟩ := exists_prefix_diff_of_ne_same_sum hne hsum
    exact ⟨j.val, j.isLt, hj⟩
  classical
  let j0 : ℕ := Nat.find hex
  have hj0_spec := Nat.find_spec hex
  obtain ⟨hj0_lt, hj0_ne⟩ := hj0_spec
  let j0F : Fin k := ⟨j0, hj0_lt⟩
  change genPrefixSum v j0F ≠ genPrefixSum v' j0F at hj0_ne
  have hlt_eq : ∀ j : Fin k, j.val < j0 → genPrefixSum v j = genPrefixSum v' j := by
    intro j hj
    by_contra hne'
    exact Nat.find_min hex hj ⟨j.isLt, hne'⟩
  let d : ℕ := min (genPrefixSum v j0F) (genPrefixSum v' j0F)
  have hd_lt_S : d + 1 ≤ genTotalSum v := by
    have h1 := genPrefixSum_add_one_le_total v hv j0F
    have h2 := genPrefixSum_add_one_le_total v' hv' j0F
    dsimp only [d]; omega
  -- Show (2^(d+1) : ℤ) ∤ (genWordNum a v - genWordNum a v')!
  have hnot_dvd_d1 : ¬ (((2 ^ (d + 1) : ℕ) : ℤ) ∣ ((genWordNum a v : ℤ) - (genWordNum a v' : ℤ))) := by
    have hdiff_sum :
        ((genWordNum a v : ℤ) - (genWordNum a v' : ℤ)) =
          ∑ j : Fin k, (((a ^ (k - 1 - j.val) : ℕ) : ℤ) *
            (((2 ^ genPrefixSum v j : ℕ) : ℤ) - ((2 ^ genPrefixSum v' j : ℕ) : ℤ))) := by
      unfold genWordNum
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsplit :
        ((genWordNum a v : ℤ) - (genWordNum a v' : ℤ)) =
          (((a ^ (k - 1 - j0) : ℕ) : ℤ) *
            (((2 ^ genPrefixSum v j0F : ℕ) : ℤ) - ((2 ^ genPrefixSum v' j0F : ℕ) : ℤ))) +
          ∑ j ∈ (Finset.univ : Finset (Fin k)).erase j0F,
            (((a ^ (k - 1 - j.val) : ℕ) : ℤ) *
              (((2 ^ genPrefixSum v j : ℕ) : ℤ) - ((2 ^ genPrefixSum v' j : ℕ) : ℤ))) := by
      rw [hdiff_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0F)]
    have hrest_dvd : ((2 ^ (d + 1) : ℕ) : ℤ) ∣
        ∑ j ∈ (Finset.univ : Finset (Fin k)).erase j0F,
          (((a ^ (k - 1 - j.val) : ℕ) : ℤ) *
            (((2 ^ genPrefixSum v j : ℕ) : ℤ) - ((2 ^ genPrefixSum v' j : ℕ) : ℤ))) := by
      refine Finset.dvd_sum fun j hj => ?_
      have hjne : j ≠ j0F := (Finset.mem_erase.mp hj).1
      by_cases hlt : j.val < j0
      · rw [hlt_eq j hlt, sub_self, mul_zero]; exact dvd_zero _
      · have hgt : j0F.val < j.val := by
          have : j.val ≠ j0 := fun h => hjne (Fin.ext h)
          dsimp only [j0F]; omega
        have hv1 : d + 1 ≤ genPrefixSum v j := by
          have h := genPrefixSum_add_le_of_lt v hv hgt; dsimp only [d]; omega
        have hv2 : d + 1 ≤ genPrefixSum v' j := by
          have h := genPrefixSum_add_le_of_lt v' hv' hgt; dsimp only [d]; omega
        have hd1 : ((2 ^ (d + 1) : ℕ) : ℤ) ∣ ((2 ^ genPrefixSum v j : ℕ) : ℤ) := by
          exact_mod_cast pow_dvd_pow 2 hv1
        have hd2 : ((2 ^ (d + 1) : ℕ) : ℤ) ∣ ((2 ^ genPrefixSum v' j : ℕ) : ℤ) := by
          exact_mod_cast pow_dvd_pow 2 hv2
        exact dvd_mul_of_dvd_right (dvd_sub hd1 hd2) _
    intro hdvd_tot
    rw [hsplit] at hdvd_tot
    have hdvd_j0 : ((2 ^ (d + 1) : ℕ) : ℤ) ∣
        (((a ^ (k - 1 - j0) : ℕ) : ℤ) *
          (((2 ^ genPrefixSum v j0F : ℕ) : ℤ) - ((2 ^ genPrefixSum v' j0F : ℕ) : ℤ))) :=
      (dvd_add_left hrest_dvd).mp hdvd_tot
    have hpow_odd : Odd (a ^ (k - 1 - j0)) := ha.pow
    -- Extract the exact 2^d term from the j0 difference!
    have hj0_case : ((2 ^ (d + 1) : ℕ) : ℤ) ∣ (((a ^ (k - 1 - j0) : ℕ) : ℤ) * ((2 ^ d : ℕ) : ℤ)) := by
      rcases lt_or_gt_of_ne hj0_ne with hlt | hgt
      · have hd_eq : d = genPrefixSum v j0F := min_eq_left hlt.le
        have hd2 : d + 1 ≤ genPrefixSum v' j0F := by omega
        have hdvd2 : ((2 ^ (d + 1) : ℕ) : ℤ) ∣
            (((a ^ (k - 1 - j0) : ℕ) : ℤ) * ((2 ^ genPrefixSum v' j0F : ℕ) : ℤ)) :=
          dvd_mul_of_dvd_right (by exact_mod_cast pow_dvd_pow 2 hd2) _
        have hrew : ((a ^ (k - 1 - j0) : ℕ) : ℤ) * ((2 ^ d : ℕ) : ℤ) =
            (((a ^ (k - 1 - j0) : ℕ) : ℤ) *
              (((2 ^ genPrefixSum v j0F : ℕ) : ℤ) - ((2 ^ genPrefixSum v' j0F : ℕ) : ℤ))) +
            (((a ^ (k - 1 - j0) : ℕ) : ℤ) * ((2 ^ genPrefixSum v' j0F : ℕ) : ℤ)) := by
          rw [← hd_eq]; ring
        rw [hrew]; exact dvd_add hdvd_j0 hdvd2
      · have hd_eq : d = genPrefixSum v' j0F := min_eq_right hgt.le
        have hd1 : d + 1 ≤ genPrefixSum v j0F := by omega
        have hdvd1 : ((2 ^ (d + 1) : ℕ) : ℤ) ∣
            (((a ^ (k - 1 - j0) : ℕ) : ℤ) * ((2 ^ genPrefixSum v j0F : ℕ) : ℤ)) :=
          dvd_mul_of_dvd_right (by exact_mod_cast pow_dvd_pow 2 hd1) _
        have hrew : ((a ^ (k - 1 - j0) : ℕ) : ℤ) * ((2 ^ d : ℕ) : ℤ) =
            (((a ^ (k - 1 - j0) : ℕ) : ℤ) * ((2 ^ genPrefixSum v j0F : ℕ) : ℤ)) -
            (((a ^ (k - 1 - j0) : ℕ) : ℤ) *
              (((2 ^ genPrefixSum v j0F : ℕ) : ℤ) - ((2 ^ genPrefixSum v' j0F : ℕ) : ℤ))) := by
          rw [← hd_eq]; ring
        rw [hrew]; exact dvd_sub hdvd1 hdvd_j0
    rcases hj0_case with ⟨q, hq⟩
    have h2d_pos : (0 : ℤ) < ((2 ^ d : ℕ) : ℤ) := by positivity
    have hcast : ((2 ^ (d + 1) : ℕ) : ℤ) = 2 * ((2 ^ d : ℕ) : ℤ) := by
      rw [pow_succ']; push_cast; ring
    rw [hcast] at hq
    have hodd_even : ((a ^ (k - 1 - j0) : ℕ) : ℤ) = 2 * q := by
      have : (((a ^ (k - 1 - j0) : ℕ) : ℤ) - 2 * q) * ((2 ^ d : ℕ) : ℤ) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right h2d_pos.ne'
      linarith
    rcases hpow_odd with ⟨m, hm⟩
    have hmZ : ((a ^ (k - 1 - j0) : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
    omega
  have hnot_dvd_S : ¬ (((2 ^ (genTotalSum v) : ℕ) : ℤ) ∣ ((genWordNum a v : ℤ) - (genWordNum a v' : ℤ))) := by
    intro hS
    exact hnot_dvd_d1 (dvd_trans (by exact_mod_cast pow_dvd_pow 2 hd_lt_S) hS)
  refine ⟨hnot_dvd_S, ?_, ?_⟩
  · intro n hn
    unfold genWordRat at hn
    rw [← hsum] at hn
    have h2ne : (((2 ^ (genTotalSum v) : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hq : ((genWordNum a v : ℚ) - (genWordNum a v' : ℚ)) = (n : ℚ) * ((2 ^ (genTotalSum v) : ℕ) : ℚ) := by
      have hsub : (genWordNum a v : ℚ) / ((2 ^ genTotalSum v : ℕ) : ℚ) -
          (genWordNum a v' : ℚ) / ((2 ^ genTotalSum v : ℕ) : ℚ) =
          ((genWordNum a v : ℚ) - (genWordNum a v' : ℚ)) / ((2 ^ genTotalSum v : ℕ) : ℚ) := by ring
      rw [hsub, div_eq_iff h2ne] at hn
      exact hn
    have hz : ((genWordNum a v : ℤ) - (genWordNum a v' : ℤ)) = ((2 ^ (genTotalSum v) : ℕ) : ℤ) * n := by
      have hq' : ((((genWordNum a v : ℤ) - (genWordNum a v' : ℤ)) : ℤ) : ℚ) =
          ((((2 ^ (genTotalSum v) : ℕ) : ℤ) * n : ℤ) : ℚ) := by
        push_cast at hq ⊢; rw [hq]; ring
      exact_mod_cast hq'
    exact hnot_dvd_S ⟨n, hz⟩
  · intro heq
    apply hnot_dvd_S
    rw [heq, sub_self]
    exact dvd_zero _

/-- **UNIVERSAL `ℚ`-INJECTIVITY FOR `TRUE` (`V ≥ 1`, `[IV1A]`, ALL ODD `a`, ALL `k : ℕ`)**:
For EVERY odd `a`, EVERY length `k : ℕ`, and EVERY `v, v' : Fin k → ℕ` with `∀ i, 1 ≤ v i ∧ 1 ≤ v' i`:
`genWordRat a v = genWordRat a v' → v = v'` (ZERO exact `ℚ`-collisions at ANY length!)! -/
theorem true_genWordRat_injective {a k : ℕ} (ha : Odd a)
    {v v' : Fin k → ℕ} (hv : ∀ i, 1 ≤ v i) (hv' : ∀ i, 1 ≤ v' i)
    (heq : genWordRat a v = genWordRat a v') : v = v' := by
  rcases eq_or_ne k 0 with rfl | hk0
  · funext i; exact Fin.elim0 i
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    unfold genWordRat at heq
    have h1ne : (((2 ^ genTotalSum v : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have h2ne : (((2 ^ genTotalSum v' : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hcrossQ : (genWordNum a v : ℚ) * ((2 ^ genTotalSum v' : ℕ) : ℚ) =
        (genWordNum a v' : ℚ) * ((2 ^ genTotalSum v : ℕ) : ℚ) := by
      field_simp [h1ne, h2ne] at heq
      linarith
    have hcross : genWordNum a v * 2 ^ genTotalSum v' = genWordNum a v' * 2 ^ genTotalSum v := by
      exact_mod_cast hcrossQ
    have hodd1 : Odd (genWordNum a v) := genWordNum_odd_of_pos ha hk1 v hv
    have hodd2 : Odd (genWordNum a v') := genWordNum_odd_of_pos ha hk1 v' hv'
    -- Compare 2-adic factors: since both numerators are odd, total sums MUST be equal!
    have hsum_eq : genTotalSum v = genTotalSum v' := by
      by_contra hne_s
      rcases lt_or_gt_of_ne hne_s with hlt | hgt
      · have h2p : 2 ^ genTotalSum v' = 2 ^ genTotalSum v * 2 ^ (genTotalSum v' - genTotalSum v) := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le]
        rw [h2p, ← mul_assoc, mul_comm (genWordNum a v) (2 ^ genTotalSum v), mul_assoc] at hcross
        have hcancel : genWordNum a v * 2 ^ (genTotalSum v' - genTotalSum v) = genWordNum a v' := by
          have hpos : 0 < 2 ^ genTotalSum v := by positivity
          exact mul_left_cancel₀ hpos.ne' (by linarith)
        have heven : 2 ∣ genWordNum a v' := by
          rw [← hcancel]; exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
        rcases hodd2 with ⟨m, hm⟩; rcases heven with ⟨t, ht⟩; omega
      · have h2p : 2 ^ genTotalSum v = 2 ^ genTotalSum v' * 2 ^ (genTotalSum v - genTotalSum v') := by
          rw [← pow_add, Nat.add_sub_cancel' hgt.le]
        rw [h2p, ← mul_assoc, mul_comm (genWordNum a v') (2 ^ genTotalSum v'), mul_assoc] at hcross
        have hcancel : genWordNum a v = genWordNum a v' * 2 ^ (genTotalSum v - genTotalSum v') := by
          have hpos : 0 < 2 ^ genTotalSum v' := by positivity
          exact mul_left_cancel₀ hpos.ne' (by linarith)
        have heven : 2 ∣ genWordNum a v := by
          rw [hcancel]; exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
        rcases hodd1 with ⟨m, hm⟩; rcases heven with ⟨t, ht⟩; omega
    rw [hsum_eq] at hcross
    have hnum_eq : genWordNum a v = genWordNum a v' :=
      mul_right_cancel₀ (by positivity : (2 ^ genTotalSum v' : ℕ) ≠ 0) hcross
    by_contra hne
    exact (true_same_slope_diff_not_int ha hv hv' hne hsum_eq).2.2 hnum_eq

/-- **UNIVERSAL `SHIFT` (`V ≥ 0`) CONTRAST (`[IV1A]`, ALL ODD `a ≥ 3` & ALL MERSENNE `a = 2^t - 1`)**:
1. For EVERY odd `a ≥ 3` and EVERY `j ≥ 1` with `2^j ∣ (a + 1)`, the `k = 3` same-slope pair
   `v = ![1, 0, j - 1] ≠ v' = ![0, 0, j]` achieves the EXACT POSITIVE INTEGER commutator
   `genWordRat a v - genWordRat a v' = ((a + 1) / 2^j : ℤ)` (`≥ 1`), in particular `(a + 1)/2 ∈ ℤ_{>0}`
   at `j = 1` for EVERY odd `a ≥ 3`!
2. For EVERY Mersenne `a = 2^t - 1` (`t ≥ 2`), the `k = 3` pair `![0, t - 1, t] ≠ ![0, 2*t, 0]` achieves
   an EXACT `x_0 = 0` `ℚ`-collision at `(2^(t+1) - 1) / 2^t`! -/
theorem shift_universal_integer_commutator_and_mersenne_collision :
    (∀ (a j : ℕ), Odd a → 1 ≤ j → 2 ^ j ∣ (a + 1) →
      let v : Fin 3 → ℕ := ![1, 0, j - 1]
      let v' : Fin 3 → ℕ := ![0, 0, j]
      v ≠ v' ∧ genTotalSum v = genTotalSum v' ∧
      genWordRat a v - genWordRat a v' = (((a + 1) / 2 ^ j : ℕ) : ℚ) ∧
      1 ≤ (a + 1) / 2 ^ j) ∧
    (∀ (t : ℕ), 2 ≤ t →
      let a := 2 ^ t - 1
      let v : Fin 3 → ℕ := ![0, t - 1, t]
      let v' : Fin 3 → ℕ := ![0, 2 * t, 0]
      v ≠ v' ∧
      genWordRat a v = ((2 ^ (t + 1) - 1 : ℕ) : ℚ) / ((2 ^ t : ℕ) : ℚ) ∧
      genWordRat a v' = ((2 ^ (t + 1) - 1 : ℕ) : ℚ) / ((2 ^ t : ℕ) : ℚ)) := by
  have hprefix3 : ∀ (w : Fin 3 → ℕ),
      genPrefixSum w 0 = 0 ∧ genPrefixSum w 1 = w 0 ∧ genPrefixSum w 2 = w 0 + w 1 := by
    intro w
    refine ⟨genPrefixSum_zero (by decide) w, ?_, ?_⟩
    · unfold genPrefixSum
      have h1 : (Finset.univ : Finset (Fin 3)).filter (fun i => i.val < (1 : Fin 3).val) = {0} := by decide
      rw [h1, Finset.sum_singleton]
    · unfold genPrefixSum
      have h2 : (Finset.univ : Finset (Fin 3)).filter (fun i => i.val < (2 : Fin 3).val) = {0, 1} := by decide
      rw [h2, Finset.sum_pair (by decide)]
  have hnum3 : ∀ (a : ℕ) (w : Fin 3 → ℕ),
      genWordNum a w = a ^ 2 + a * 2 ^ (w 0) + 2 ^ (w 0 + w 1) := by
    intro a w
    unfold genWordNum
    rw [Fin.sum_univ_three]
    obtain ⟨p0, p1, p2⟩ := hprefix3 w
    rw [p0, p1, p2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one]
    norm_num
  have htot3 : ∀ (w : Fin 3 → ℕ), genTotalSum w = w 0 + w 1 + w 2 := by
    intro w; unfold genTotalSum; rw [Fin.sum_univ_three]
  refine ⟨fun a j _ hj hdvd => ?_, fun t ht => ?_⟩
  · intro v v'
    have hne : v ≠ v' := by
      intro h; have := congrFun h 0; dsimp only [v, v'] at this; simp at this
    have hsum_v : genTotalSum v = j := by rw [htot3]; dsimp only [v]; simp; omega
    have hsum_v' : genTotalSum v' = j := by rw [htot3]; dsimp only [v']; simp
    have hnum_v : genWordNum a v = a ^ 2 + 2 * a + 2 := by
      rw [hnum3]; dsimp only [v]; simp; ring
    have hnum_v' : genWordNum a v' = a ^ 2 + a + 1 := by
      rw [hnum3]; dsimp only [v']; simp
    refine ⟨hne, by omega, ?_, ?_⟩
    · unfold genWordRat
      rw [hsum_v, hsum_v', hnum_v, hnum_v']
      have h2ne : (2 : ℚ) ^ j ≠ 0 := by positivity
      rcases hdvd with ⟨q, hq⟩
      have hdiv : (a + 1) / 2 ^ j = q := by rw [hq, Nat.mul_div_cancel_left _ (by positivity)]
      rw [hdiv]
      have hqQ : (a : ℚ) + 1 = (2 : ℚ) ^ j * (q : ℚ) := by
        have h : ((a + 1 : ℕ) : ℚ) = ((2 ^ j * q : ℕ) : ℚ) := by exact_mod_cast hq
        push_cast at h; exact h
      push_cast
      field_simp [h2ne]
      linarith
    · rcases hdvd with ⟨q, hq⟩
      have hdiv : (a + 1) / 2 ^ j = q := by rw [hq, Nat.mul_div_cancel_left _ (by positivity)]
      rw [hdiv]
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq; omega
  · intro a v v'
    have hne : v ≠ v' := by
      intro h; have := congrFun h 2; dsimp only [v, v'] at this; simp at this; omega
    have h2t_ge : 4 ≤ 2 ^ t := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
    have ha_add : a + 1 = 2 ^ t := by dsimp only [a]; omega
    have hsum_v : genTotalSum v = 2 * t - 1 := by rw [htot3]; dsimp only [v]; simp; omega
    have hsum_v' : genTotalSum v' = 2 * t := by rw [htot3]; dsimp only [v']; simp
    have hnum_v : genWordNum a v = a ^ 2 + a + 2 ^ (t - 1) := by
      rw [hnum3]; dsimp only [v]; simp
    have hnum_v' : genWordNum a v' = a ^ 2 + a + 2 ^ (2 * t) := by
      rw [hnum3]; dsimp only [v']; simp
    have haQ : (a : ℚ) = (2 : ℚ) ^ t - 1 := by
      have : ((a + 1 : ℕ) : ℚ) = ((2 ^ t : ℕ) : ℚ) := by exact_mod_cast ha_add
      push_cast at this; linarith
    have h2t1Q : ((2 ^ (t + 1) - 1 : ℕ) : ℚ) = 2 * (2 : ℚ) ^ t - 1 := by
      have h1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow (t + 1) 2 (by decide)
      have h2 : (2 ^ (t + 1) - 1) + 1 = 2 * 2 ^ t := by rw [Nat.sub_add_cancel h1, pow_succ']
      have h3 : (((2 ^ (t + 1) - 1) + 1 : ℕ) : ℚ) = ((2 * 2 ^ t : ℕ) : ℚ) := by exact_mod_cast h2
      push_cast at h3; linarith
    have h2tm1 : 2 * (2 : ℚ) ^ (t - 1) = (2 : ℚ) ^ t := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h2t2 : (2 : ℚ) ^ (2 * t) = ((2 : ℚ) ^ t) ^ 2 := by rw [mul_comm, pow_mul]
    have h2t2m1 : 2 * (2 : ℚ) ^ (2 * t - 1) = ((2 : ℚ) ^ t) ^ 2 := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), mul_comm, pow_mul]
    have h2t_ne : (2 : ℚ) ^ t ≠ 0 := by positivity
    have h2t2m1_ne : (2 : ℚ) ^ (2 * t - 1) ≠ 0 := by positivity
    have h2t2_ne : (2 : ℚ) ^ (2 * t) ≠ 0 := by positivity
    refine ⟨hne, ?_, ?_⟩
    · unfold genWordRat
      rw [hsum_v, hnum_v, h2t1Q]
      push_cast
      rw [haQ, div_eq_div_iff h2t2m1_ne h2t_ne]
      nlinarith [h2tm1, h2t2m1]
    · unfold genWordRat
      rw [hsum_v', hnum_v', h2t1Q]
      push_cast
      rw [haQ, div_eq_div_iff h2t2_ne h2t_ne, h2t2]
      ring

-- ============================================================================
-- §2. EXACT REAL-SPACE ZERO-MEAN `3`-FIBER IDENTITY & POISSON DUAL (`[IV1B]`)
--     (EXACT FOR BOTH `TRUE` `V ≥ 1` & `SHIFT` `V ≥ 0`!)
-- ============================================================================

/-- Zero-mean `3`-fiber oscillation `δ_μ(x) = μ(x) - (1/3) ∑_{c < 3} μ(x mod 3^m + c · 3^m)`. -/
noncomputable def fiberOsc (m : ℕ) (μ : ZMod (3 ^ (m + 1)) → ℝ) (x : ZMod (3 ^ (m + 1))) : ℝ :=
  μ x - (1 / 3 : ℝ) * ∑ c : Fin 3, μ ((x.val % 3 ^ m + c.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))

/-- Affine `4^k`-shift `x ↦ 4^k x + (4^k - 1)/3` on `ZMod (3^(m+1))`, defined cleanly by
`affFour m 0 x = x`, `affFour m (k + 1) x = 4 * affFour m k x + 1`. -/
def affFour (m : ℕ) : ℕ → ZMod (3 ^ (m + 1)) → ZMod (3 ^ (m + 1))
  | 0, x => x
  | k + 1, x => 4 * affFour m k x + 1

/-- Exact orthogonality of zero-mean `3`-fiber oscillation:
for ANY `μ₁` with marginal `μ₀`, `3^(m+1) ∑_x (fiberOsc m μ₁ x)^2 = 3^(m+1) ∑ μ₁^2 - 3^m ∑ μ₀^2`! -/
theorem fiberOsc_l2_eq_shell_diff (m : ℕ) (μ₀ : ZMod (3 ^ m) → ℝ) (μ₁ : ZMod (3 ^ (m + 1)) → ℝ)
    (hmarg : ∀ y : ZMod (3 ^ m),
      ∑ c : Fin 3, μ₁ ((y.val + c.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) = μ₀ y) :
    ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (fiberOsc m μ₁ x) ^ 2 =
      ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (μ₁ x) ^ 2 -
      ((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (μ₀ y) ^ 2 := by
  let eSplit : ZMod (3 ^ m) × Fin 3 ≃ ZMod (3 ^ (m + 1)) :=
    { toFun := fun yc => ((yc.1.val + yc.2.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
      invFun := fun x => (((x.val % 3 ^ m : ℕ) : ZMod (3 ^ m)),
        ⟨x.val / 3 ^ m, by
          have h := x.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
          exact Nat.div_lt_of_lt_mul (by linarith)⟩)
      left_inv := fun ⟨y, c⟩ => by
        have hlt : y.val + c.val * 3 ^ m < 3 ^ (m + 1) := by
          have h1 := y.val_lt; have h2 := c.isLt
          have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; nlinarith
        apply Prod.ext
        · apply ZMod.val_injective; dsimp only
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.val_lt, Nat.mod_eq_of_lt y.val_lt]
        · apply Fin.ext; dsimp only
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ (by positivity),
            Nat.div_eq_of_lt y.val_lt, zero_add]
      right_inv := fun x => by
        dsimp only
        have hmod_lt : x.val % 3 ^ m < 3 ^ m := Nat.mod_lt _ (by positivity)
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmod_lt]
        have hd : x.val % 3 ^ m + x.val / 3 ^ m * 3 ^ m = x.val := by
          linarith [Nat.div_add_mod x.val (3 ^ m)]
        rw [hd, ZMod.natCast_zmod_val] }
  have hfib_eval : ∀ (y : ZMod (3 ^ m)) (c : Fin 3),
      fiberOsc m μ₁ (eSplit (y, c)) = μ₁ (eSplit (y, c)) - (1 / 3 : ℝ) * μ₀ y := by
    intro y c
    unfold fiberOsc
    dsimp only [eSplit, Equiv.coe_fn_mk]
    have hlt : y.val + c.val * 3 ^ m < 3 ^ (m + 1) := by
      have h1 := y.val_lt; have h2 := c.isLt
      have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; nlinarith
    have hmod : ((y.val + c.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))).val % 3 ^ m = y.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.val_lt]
    rw [hmod, hmarg y]
  have hsum_osc : ∑ x : ZMod (3 ^ (m + 1)), (fiberOsc m μ₁ x) ^ 2 =
      (∑ x : ZMod (3 ^ (m + 1)), (μ₁ x) ^ 2) - (1 / 3 : ℝ) * ∑ y : ZMod (3 ^ m), (μ₀ y) ^ 2 := by
    rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hmu_split : ∑ x : ZMod (3 ^ (m + 1)), (μ₁ x) ^ 2 =
        ∑ y : ZMod (3 ^ m), ∑ c : Fin 3, (μ₁ (eSplit (y, c))) ^ 2 := by
      rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [hmu_split, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hpt : ∀ c : Fin 3, (fiberOsc m μ₁ (eSplit (y, c))) ^ 2 =
        (μ₁ (eSplit (y, c))) ^ 2 - (2 / 3 : ℝ) * μ₀ y * μ₁ (eSplit (y, c)) +
          (1 / 9 : ℝ) * (μ₀ y) ^ 2 := by
      intro c; rw [hfib_eval y c]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcard : ∑ _c : Fin 3, (μ₀ y) ^ 2 = 3 * (μ₀ y) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
    rw [hcard, show ∑ c : Fin 3, μ₁ (eSplit (y, c)) = μ₀ y from hmarg y]
    ring
  rw [hsum_osc]
  have h3p : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
  rw [mul_sub, h3p]; ring

/-- Exact Poisson cosine series for `K_{1/2}(θ) = 2(4 cos θ - 1)/(17 - 8 cos θ)` (`[IV1B]`):
`HasSum (fun k => 2 * (1/4)^(k+1) * cos ((k+1) * θ)) (multLogKernel (1/2) θ)` for EVERY `θ : ℝ`! -/
theorem multLogKernel_half_eq_tsum_cos (θ : ℝ) :
    HasSum (fun k : ℕ => 2 * (1 / 4 : ℝ) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ))
      (multLogKernel (1 / 2) θ) := by
  let z : ℂ := ((1 / 4 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ < 1 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      Complex.norm_exp_ofReal_mul_I, mul_one]
    norm_num
  have hgeom : HasSum (fun k : ℕ => z ^ k) (1 - z)⁻¹ := hasSum_geometric_of_norm_lt_one hz_norm
  have hmul : HasSum (fun k : ℕ => (2 : ℂ) * z * z ^ k) ((2 : ℂ) * z * (1 - z)⁻¹) :=
    hgeom.mul_left ((2 : ℂ) * z)
  have hre := Complex.reCLM.hasSum hmul
  have hterm : (fun k : ℕ => Complex.reCLM ((2 : ℂ) * z * z ^ k)) =
      (fun k : ℕ => 2 * (1 / 4 : ℝ) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := by
    funext k
    change ((2 : ℂ) * z * z ^ k).re = _
    have hpow : (2 : ℂ) * z * z ^ k =
        ((2 * (1 / 4 : ℝ) ^ (k + 1) : ℝ) : ℂ) * Complex.exp ((((k + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) := by
      dsimp only [z]
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) =
          Complex.exp ((((k + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (2 : ℂ) * (((1 / 4 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (((1 / 4 : ℝ) : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)))
          = ((2 : ℂ) * ((1 / 4 : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) ^ k) *
            (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))) := by ring
        _ = ((2 * (1 / 4 : ℝ) ^ (k + 1) : ℝ) : ℂ) *
            Complex.exp ((((k + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) := by
            rw [hexp, pow_succ' (1 / 4 : ℝ) k]; push_cast; ring
    rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hlim : Complex.reCLM ((2 : ℂ) * z * (1 - z)⁻¹) = multLogKernel (1 / 2) θ := by
    change ((2 : ℂ) * z / (1 - z)).re = _
    rw [multLogKernel_half]
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
        ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hnum : (2 : ℂ) * z =
        ((1 / 2 * Real.cos θ : ℝ) : ℂ) + ((1 / 2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; rw [hexp]; push_cast; ring
    have hden : 1 - z =
        ((1 - 1 / 4 * Real.cos θ : ℝ) : ℂ) + ((-(1 / 4 * Real.sin θ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; rw [hexp]; push_cast; ring
    have hns : Complex.normSq (1 - z) = (17 - 8 * Real.cos θ) / 16 := by
      rw [hden, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [Complex.div_re, hns, hnum, hden]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have h17 : 17 - 8 * Real.cos θ ≠ 0 := by linarith [Real.cos_le_one θ]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hnum_eq : (1 / 2 * Real.cos θ) * (1 - 1 / 4 * Real.cos θ) +
        (1 / 2 * Real.sin θ) * -(1 / 4 * Real.sin θ) = (4 * Real.cos θ - 1) / 8 := by
      linear_combination -(1 / 8 : ℝ) * hsc
    rw [← add_div, hnum_eq]
    field_simp [h17]
    ring
  rw [hterm, hlim] at hre
  exact hre

private theorem fourPowMod_val_mod3_w4 (m : ℕ) (a : ZMod (3 ^ m)) :
    (fourPowMod m a).val % 3 = 1 := by
  unfold fourPowMod
  have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
  have hcast : (4 : ZMod (3 ^ (m + 1))) ^ a.val = ((4 ^ a.val : ℕ) : ZMod (3 ^ (m + 1))) := by
    push_cast; rfl
  rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
  induction a.val with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem four_pow_three_pow_zmod_one_w4 (m : ℕ) :
    (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = 1 := by
  have h2 : (2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = -1 := two_pow_three_pow_eq_neg_one m
  calc (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)
      = ((2 : ZMod (3 ^ (m + 1))) ^ 2) ^ (3 ^ m) := by norm_num
    _ = ((2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (-1) ^ 2 := by rw [h2]
    _ = 1 := by norm_num

private theorem fourPowMod_natCast_w4 (m k : ℕ) :
    fourPowMod m (k : ZMod (3 ^ m)) = (4 : ZMod (3 ^ (m + 1))) ^ k := by
  unfold fourPowMod
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k (3 ^ m)]
  rw [pow_add (4 : ZMod (3 ^ (m + 1))), pow_mul (4 : ZMod (3 ^ (m + 1))),
    four_pow_three_pow_zmod_one_w4 m, one_pow, one_mul]

private theorem fourPowMod_add_w4 (m : ℕ) (a b : ZMod (3 ^ m)) :
    fourPowMod m (a + b) = fourPowMod m a * fourPowMod m b := by
  have hab : a + b = ((a.val + b.val : ℕ) : ZMod (3 ^ m)) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hab, fourPowMod_natCast_w4, pow_add (4 : ZMod (3 ^ (m + 1))) a.val b.val]
  rfl

private theorem fourPowMod_injective_w4 (m : ℕ) : Function.Injective (fourPowMod m) := by
  intro a b h
  have h2a : twoPowMod m ((2 * a.val : ℕ) : ZMod (2 * 3 ^ m)) = fourPowMod m a := by
    rw [twoPowMod_natCast]; unfold fourPowMod
    rw [pow_mul (2 : ZMod (3 ^ (m + 1))) 2 a.val]; norm_num
  have h2b : twoPowMod m ((2 * b.val : ℕ) : ZMod (2 * 3 ^ m)) = fourPowMod m b := by
    rw [twoPowMod_natCast]; unfold fourPowMod
    rw [pow_mul (2 : ZMod (3 ^ (m + 1))) 2 b.val]; norm_num
  have h2eq : ((2 * a.val : ℕ) : ZMod (2 * 3 ^ m)) = ((2 * b.val : ℕ) : ZMod (2 * 3 ^ m)) :=
    twoPowMod_injective m (by rw [h2a, h2b, h])
  have hv := congrArg ZMod.val h2eq
  have ha_lt : 2 * a.val < 2 * 3 ^ m := by have := a.val_lt; omega
  have hb_lt : 2 * b.val < 2 * 3 ^ m := by have := b.val_lt; omega
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hv
  exact ZMod.val_injective (3 ^ m) (by omega)

private theorem multLog_affFour_step (m : ℕ) (a : ZMod (3 ^ (m + 1))) (k : ℕ) :
    (((fourPowMod (m + 1) (a + (k : ZMod (3 ^ (m + 1))))).val / 3 : ℕ) : ZMod (3 ^ (m + 1))) =
      affFour m k (((fourPowMod (m + 1) a).val / 3 : ℕ) : ZMod (3 ^ (m + 1))) := by
  induction k with
  | zero => simp [affFour]
  | succ k ih =>
      unfold affFour
      rw [← ih]
      let z := fourPowMod (m + 1) (a + (k : ZMod (3 ^ (m + 1))))
      have hz_mod3 : z.val % 3 = 1 := fourPowMod_val_mod3_w4 (m + 1) _
      have hz_eq : fourPowMod (m + 1) (a + ((k + 1 : ℕ) : ZMod (3 ^ (m + 1)))) = 4 * z := by
        dsimp only [z]
        rw [show a + ((k + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
            (a + (k : ZMod (3 ^ (m + 1)))) + ((1 : ℕ) : ZMod (3 ^ (m + 1))) by push_cast; ring,
          fourPowMod_add_w4, fourPowMod_natCast_w4, pow_one, mul_comm]
      rw [hz_eq]
      -- Show (4 * z).val / 3 ≡ 4 * (z.val / 3) + 1 (mod 3^(m+1))!
      have h4z_val : (4 * z).val = (4 * z.val) % 3 ^ (m + 2) := by
        have hc : (4 : ZMod (3 ^ (m + 2))) * z = ((4 * z.val : ℕ) : ZMod (3 ^ (m + 2))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hc, ZMod.val_natCast]
      let q := (4 * z.val) / 3 ^ (m + 2)
      have hdiv_mod := Nat.div_add_mod (4 * z.val) (3 ^ (m + 2))
      have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
      have hz3 : 3 * (z.val / 3) + 1 = z.val := by omega
      have h4z_mod3 : (4 * z).val % 3 = 1 := by
        rw [← hz_eq]; exact fourPowMod_val_mod3_w4 (m + 1) _
      have hnat : (4 * z).val / 3 + q * 3 ^ (m + 1) = 4 * (z.val / 3) + 1 := by
        have h3mul : 3 * ((4 * z).val / 3) + 1 = (4 * z).val := by omega
        have haux : ∀ n : ℕ, n = n % 3 ^ (m + 2) + 3 * ((n / 3 ^ (m + 2)) * 3 ^ (m + 1)) := by
          intro n
          have hd := Nat.div_add_mod n (3 ^ (m + 2))
          have hmul : ∀ qn : ℕ, 3 ^ (m + 2) * qn = 3 * (qn * 3 ^ (m + 1)) := by
            intro qn; rw [pow_succ' 3 (m + 1)]; ring
          linarith [hmul (n / 3 ^ (m + 2))]
        have h4 : 4 * z.val = (4 * z).val + 3 * (q * 3 ^ (m + 1)) := by
          dsimp only [q]; rw [h4z_val]; exact haux (4 * z.val)
        omega
      have hcast := congrArg (Nat.cast : ℕ → ZMod (3 ^ (m + 1))) hnat
      conv_lhs at hcast =>
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self (3 ^ (m + 1)), mul_zero, add_zero]
      rw [hcast]; push_cast; ring

private theorem dft3_autocorr_cos_real (m : ℕ) (f : ZMod (3 ^ (m + 1)) → ℝ) (k : ℕ) :
    ((3 ^ (m + 1) : ℕ) : ℝ) *
        ∑ a : ZMod (3 ^ (m + 1)), f a * f (a + (k : ZMod (3 ^ (m + 1)))) =
      ∑ η : ZMod (3 ^ (m + 1)),
        ‖dft3 (m + 1) (fun a => (f a : ℂ)) η‖ ^ 2 *
          Real.cos ((k : ℝ) * (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ))) := by
  let fc : ZMod (3 ^ (m + 1)) → ℂ := fun a => (f a : ℂ)
  have hstar_dft : ∀ η : ZMod (3 ^ (m + 1)),
      starRingEnd ℂ (dft3 (m + 1) fc η) = dft3 (m + 1) fc (-η) := by
    intro η; unfold dft3; rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, Complex.conj_ofReal, e3_conj]; congr 2; ring
  have hnorm_sq : ∀ η : ZMod (3 ^ (m + 1)),
      ((‖dft3 (m + 1) (fun a => (f a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) =
        dft3 (m + 1) fc (-η) * dft3 (m + 1) fc η := by
    intro η
    change ((‖dft3 (m + 1) fc η‖ ^ 2 : ℝ) : ℂ) = _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, hstar_dft]
  have hinv_sum : ∀ x : ZMod (3 ^ (m + 1)),
      ∑ η : ZMod (3 ^ (m + 1)), e3 (m + 1) (η * x) =
        if x = 0 then ((3 ^ (m + 1) : ℕ) : ℂ) else 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [ZMod.card]
    · simp only [hx, ↓reduceIte]
      have hne1 : e3 (m + 1) x ≠ 1 := e3_ne_one_of_ne_zero hx
      have hshift : e3 (m + 1) x * ∑ η : ZMod (3 ^ (m + 1)), e3 (m + 1) (η * x) =
          ∑ η : ZMod (3 ^ (m + 1)), e3 (m + 1) (η * x) := by
        rw [Finset.mul_sum]
        let e : ZMod (3 ^ (m + 1)) ≃ ZMod (3 ^ (m + 1)) := Equiv.addRight 1
        refine Fintype.sum_equiv e _ _ fun η => ?_
        have he : e η = η + 1 := rfl
        rw [he, ← e3_add]; congr 1; ring
      have hfac : (e3 (m + 1) x - 1) * ∑ η : ZMod (3 ^ (m + 1)), e3 (m + 1) (η * x) = 0 := by
        linear_combination hshift
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
  have hC :
      ∑ η : ZMod (3 ^ (m + 1)),
        ((‖dft3 (m + 1) (fun a => (f a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) *
          e3 (m + 1) (η * (k : ZMod (3 ^ (m + 1)))) =
      (((3 ^ (m + 1) : ℕ) : ℝ) *
        ∑ a : ZMod (3 ^ (m + 1)), f a * f (a + (k : ZMod (3 ^ (m + 1)))) : ℝ) := by
    simp_rw [hnorm_sq]
    have hexp :
        ∑ η : ZMod (3 ^ (m + 1)),
          dft3 (m + 1) fc (-η) * dft3 (m + 1) fc η * e3 (m + 1) (η * (k : ZMod (3 ^ (m + 1)))) =
        ∑ a : ZMod (3 ^ (m + 1)), ∑ b : ZMod (3 ^ (m + 1)),
          fc a * fc b * ∑ η : ZMod (3 ^ (m + 1)),
            e3 (m + 1) (η * (b + (k : ZMod (3 ^ (m + 1))) - a)) := by
      have hpt : ∀ η : ZMod (3 ^ (m + 1)),
          dft3 (m + 1) fc (-η) * dft3 (m + 1) fc η * e3 (m + 1) (η * (k : ZMod (3 ^ (m + 1)))) =
          ∑ a : ZMod (3 ^ (m + 1)), ∑ b : ZMod (3 ^ (m + 1)),
            fc a * fc b * e3 (m + 1) (η * (b + (k : ZMod (3 ^ (m + 1))) - a)) := by
        intro η; unfold dft3
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        have he : e3 (m + 1) (-η * a) * e3 (m + 1) (η * b) *
            e3 (m + 1) (η * (k : ZMod (3 ^ (m + 1)))) =
            e3 (m + 1) (η * (b + (k : ZMod (3 ^ (m + 1))) - a)) := by
          rw [← e3_add, ← e3_add]; congr 1; ring
        calc fc a * e3 (m + 1) (-η * a) * (fc b * e3 (m + 1) (η * b)) *
              e3 (m + 1) (η * (k : ZMod (3 ^ (m + 1))))
            = fc a * fc b * (e3 (m + 1) (-η * a) * e3 (m + 1) (η * b) *
              e3 (m + 1) (η * (k : ZMod (3 ^ (m + 1))))) := by ring
          _ = fc a * fc b * e3 (m + 1) (η * (b + (k : ZMod (3 ^ (m + 1))) - a)) := by rw [he]
      simp_rw [hpt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
    rw [hexp]
    simp_rw [hinv_sum]
    have hcoll :
        ∑ a : ZMod (3 ^ (m + 1)), ∑ b : ZMod (3 ^ (m + 1)),
            fc a * fc b * (if b + (k : ZMod (3 ^ (m + 1))) - a = 0 then ((3 ^ (m + 1) : ℕ) : ℂ) else 0) =
          ((3 ^ (m + 1) : ℕ) : ℂ) *
            ∑ a : ZMod (3 ^ (m + 1)), fc a * fc (a - (k : ZMod (3 ^ (m + 1)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (a - (k : ZMod (3 ^ (m + 1))))]
      · have h0 : (a - (k : ZMod (3 ^ (m + 1)))) + (k : ZMod (3 ^ (m + 1))) - a = 0 := by ring
        rw [h0]; simp; ring
      · intro b _ hne
        have hne0 : b + (k : ZMod (3 ^ (m + 1))) - a ≠ 0 := fun h0 => hne (by linear_combination h0)
        simp [hne0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcoll]
    have hsymm : ∑ a : ZMod (3 ^ (m + 1)), fc a * fc (a - (k : ZMod (3 ^ (m + 1)))) =
        ∑ a : ZMod (3 ^ (m + 1)), fc a * fc (a + (k : ZMod (3 ^ (m + 1)))) := by
      let e : ZMod (3 ^ (m + 1)) ≃ ZMod (3 ^ (m + 1)) := Equiv.addRight (-(k : ZMod (3 ^ (m + 1))))
      refine Fintype.sum_equiv e _ _ fun a => ?_
      have he : e a = a + -(k : ZMod (3 ^ (m + 1))) := rfl
      rw [he, sub_eq_add_neg]
      have hadd : a + -(k : ZMod (3 ^ (m + 1))) + (k : ZMod (3 ^ (m + 1))) = a := by ring
      rw [hadd, mul_comm]
    rw [hsymm, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => by dsimp only [fc]; rw [Complex.ofReal_mul]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum, Complex.ofReal_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  -- Show (e3 (m + 1) (η * k)).re = cos (k * (2π η / 3^(m+1)))!
  have he_pow_all : ∀ t : ℕ, e3 (m + 1) (η * (t : ZMod (3 ^ (m + 1)))) = (e3 (m + 1) η) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
        rw [pow_succ (e3 (m + 1) η) t, ← iht, ← e3_add]; congr 1; push_cast; ring
  rw [he_pow_all k, e3_eq_exp_ofReal, ← Complex.exp_nat_mul]
  have hmul : (k : ℂ) * (((2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ)) : ℝ) * Complex.I) =
      (((k : ℝ) * (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hmul, Complex.exp_ofReal_mul_I_re]

/-- **EXACT REAL-SPACE ZERO-MEAN `3`-FIBER IDENTITY FOR BOTH `TRUE` (`V ≥ 1`) & `SHIFT` (`V ≥ 0`) (`[IV1B]`)**:
For EVERY `m : ℕ`:
1. `HasSum (fun k => 2 * (1/4)^(k+1) * (3^(m+1) * ∑ x, δ(x) * δ(affFour m (k+1) x))) (shellL2P (1/2) (m+1) - shellL2P (1/2) m)`
   (where `δ = fiberOsc m (syrMeasureP (1/2) (m+1))`),
2. **IDENTICAL REAL-SPACE IDENTITY** for `shiftedSyrMeasureP (1/2)` (`V ≥ 0`)! -/
theorem shellL2_diff_eq_realSpace_fiberOsc_tsum (m : ℕ) :
    HasSum
      (fun k : ℕ =>
        2 * (1 / 4 : ℝ) ^ (k + 1) *
          (((3 ^ (m + 1) : ℕ) : ℝ) *
            ∑ x : ZMod (3 ^ (m + 1)),
              fiberOsc m (syrMeasureP (1 / 2) (m + 1)) x *
              fiberOsc m (syrMeasureP (1 / 2) (m + 1)) (affFour m (k + 1) x)))
      (shellL2P (1 / 2) (m + 1) - shellL2P (1 / 2) m) ∧
    HasSum
      (fun k : ℕ =>
        2 * (1 / 4 : ℝ) ^ (k + 1) *
          (((3 ^ (m + 1) : ℕ) : ℝ) *
            ∑ x : ZMod (3 ^ (m + 1)),
              fiberOsc m (shiftedSyrMeasureP (1 / 2) (m + 1)) x *
              fiberOsc m (shiftedSyrMeasureP (1 / 2) (m + 1)) (affFour m (k + 1) x)))
      (shiftedShellL2P (1 / 2) (m + 1) - shiftedShellL2P (1 / 2) m) := by
  have hcore : ∀ (μ₀ : ZMod (3 ^ m) → ℝ) (μ₁ : ZMod (3 ^ (m + 1)) → ℝ),
      (∀ y : ZMod (3 ^ m),
        ∑ c : Fin 3, μ₁ ((y.val + c.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) = μ₀ y) →
      HasSum
        (fun k : ℕ =>
          2 * (1 / 4 : ℝ) ^ (k + 1) *
            (((3 ^ (m + 1) : ℕ) : ℝ) *
              ∑ x : ZMod (3 ^ (m + 1)),
                fiberOsc m μ₁ x * fiberOsc m μ₁ (affFour m (k + 1) x)))
        (∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun η => η.val % 3 ≠ 0),
          ‖dft3 (m + 1) (fun a => (multLogVec (m + 1) μ₁ a : ℂ)) η‖ ^ 2 *
            multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ))) := by
    intro μ₀ μ₁ hmarg
    let δ := fiberOsc m μ₁
    -- Step A: Show dft3 (m+1) (multLogVec δ) η equals dft3 (m+1) (multLogVec μ₁) η if 3 ∤ η, else 0!
    -- Use four_pow_three_pow_lte m: shifting a by 3^m shifts ((fourPowMod (m+1) a).val / 3) by 3^m!
    have h4shift : ∀ (a : ZMod (3 ^ (m + 1))),
        (((fourPowMod (m + 1) (a + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))).val / 3 : ℕ) :
            ZMod (3 ^ (m + 1))) =
          (((fourPowMod (m + 1) a).val / 3 : ℕ) : ZMod (3 ^ (m + 1))) +
            ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
      intro a
      obtain ⟨k0, hk0, hmod0⟩ := four_pow_three_pow_lte m
      have h4z : (4 : ZMod (3 ^ (m + 2))) ^ (3 ^ m) = 1 + ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) := by
        have hcast : ((4 ^ (3 ^ m) : ℕ) : ZMod (3 ^ (m + 2))) =
            ((1 + k0 * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) := congrArg Nat.cast hk0
        have hdiv := Nat.div_add_mod k0 3; rw [hmod0] at hdiv
        have hkeq : 1 + k0 * 3 ^ (m + 1) = 1 + 3 ^ (m + 1) + (k0 / 3) * 3 ^ (m + 2) := by
          have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
          calc 1 + k0 * 3 ^ (m + 1)
              = 1 + (3 * (k0 / 3) + 1) * 3 ^ (m + 1) := by rw [hdiv]
            _ = 1 + 3 ^ (m + 1) + (k0 / 3) * 3 ^ (m + 2) := by rw [h3p]; ring
        rw [hkeq] at hcast; push_cast at hcast
        have h0 : ((3 ^ (m + 2) : ℕ) : ZMod (3 ^ (m + 2))) = 0 := ZMod.natCast_self _
        rw [show (3 : ZMod (3 ^ (m + 2))) ^ (m + 2) = ((3 ^ (m + 2) : ℕ) : ZMod (3 ^ (m + 2))) by push_cast; rfl,
          h0, mul_zero, add_zero] at hcast
        simpa using hcast
      have hmul : fourPowMod (m + 1) (a + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) =
          fourPowMod (m + 1) a + ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) := by
        rw [fourPowMod_add_w4, fourPowMod_natCast_w4, h4z, mul_add, mul_one]
        congr 1
        have hmod3 : (fourPowMod (m + 1) a).val % 3 = 1 := fourPowMod_val_mod3_w4 (m + 1) a
        have hdiv3 := Nat.div_add_mod (fourPowMod (m + 1) a).val 3; rw [hmod3] at hdiv3
        have hnat : (fourPowMod (m + 1) a).val * 3 ^ (m + 1) =
            3 ^ (m + 1) + ((fourPowMod (m + 1) a).val / 3) * 3 ^ (m + 2) := by
          have haux : ∀ n : ℕ, (3 * (n / 3) + 1) * 3 ^ (m + 1) = 3 ^ (m + 1) + (n / 3) * 3 ^ (m + 2) := by
            intro n; rw [pow_succ' 3 (m + 1)]; ring
          conv_lhs => rw [← hdiv3]
          exact haux (fourPowMod (m + 1) a).val
        have hc := congrArg (Nat.cast : ℕ → ZMod (3 ^ (m + 2))) hnat
        conv_rhs at hc => rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self (3 ^ (m + 2)), mul_zero, add_zero]
        conv_lhs at hc => rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        exact hc
      rw [hmul]
      let z := fourPowMod (m + 1) a
      have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
      have hz_lt := z.val_lt
      by_cases hwrap : z.val + 3 ^ (m + 1) < 3 ^ (m + 2)
      · have hval : (z + ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val = z.val + 3 ^ (m + 1) := by
          have hc : z + ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) =
              ((z.val + 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hwrap]
        rw [hval]
        have hdiv : (z.val + 3 ^ (m + 1)) / 3 = z.val / 3 + 3 ^ m := by
          rw [pow_succ' 3 m, Nat.add_mul_div_left _ _ (by decide)]
        rw [hdiv]; push_cast; rfl
      · have hsub_lt : z.val + 3 ^ (m + 1) - 3 ^ (m + 2) < 3 ^ (m + 2) := by omega
        have hval : (z + ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val =
            z.val + 3 ^ (m + 1) - 3 ^ (m + 2) := by
          have hc : z + ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) =
              ((z.val + 3 ^ (m + 1) - 3 ^ (m + 2) : ℕ) : ZMod (3 ^ (m + 2))) := by
            have hnat : z.val + 3 ^ (m + 1) = (z.val + 3 ^ (m + 1) - 3 ^ (m + 2)) + 3 ^ (m + 2) := by omega
            have hc' := congrArg (Nat.cast : ℕ → ZMod (3 ^ (m + 2))) hnat
            conv_rhs at hc' => rw [Nat.cast_add, ZMod.natCast_self (3 ^ (m + 2)), add_zero]
            conv_lhs at hc' => rw [Nat.cast_add, ZMod.natCast_zmod_val]
            exact hc'
          rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hsub_lt]
        rw [hval]
        have hnat : (z.val + 3 ^ (m + 1) - 3 ^ (m + 2)) / 3 + 3 ^ (m + 1) = z.val / 3 + 3 ^ m := by
          have haux : ∀ n : ℕ, 3 ^ (m + 2) ≤ n + 3 ^ (m + 1) →
              (n + 3 ^ (m + 1) - 3 ^ (m + 2)) / 3 + 3 ^ (m + 1) = n / 3 + 3 ^ m := by
            intro n hge
            have h1 : (n + 3 ^ (m + 1) - 3 ^ (m + 2)) + 3 ^ (m + 2) = n + 3 ^ (m + 1) := by omega
            have h2 : (n + 3 ^ (m + 1)) / 3 = n / 3 + 3 ^ m := by
              rw [pow_succ' 3 m, Nat.add_mul_div_left _ _ (by decide)]
            have h3 : ((n + 3 ^ (m + 1) - 3 ^ (m + 2)) + 3 ^ (m + 2)) / 3 =
                (n + 3 ^ (m + 1) - 3 ^ (m + 2)) / 3 + 3 ^ (m + 1) := by
              rw [pow_succ' 3 (m + 1), Nat.add_mul_div_left _ _ (by decide)]
            rw [← h3, h1, h2]
          exact haux z.val (by omega)
        have hc := congrArg (Nat.cast : ℕ → ZMod (3 ^ (m + 1))) hnat
        conv_lhs at hc => rw [Nat.cast_add, ZMod.natCast_self (3 ^ (m + 1)), add_zero]
        rw [hc]; push_cast; rfl
    have hcoarse_per : ∀ a : ZMod (3 ^ (m + 1)),
        (multLogVec (m + 1) μ₁ (a + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) -
          multLogVec (m + 1) δ (a + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))) =
        (multLogVec (m + 1) μ₁ a - multLogVec (m + 1) δ a) := by
      intro a
      unfold multLogVec; dsimp only [δ]; unfold fiberOsc
      rw [h4shift a]
      have hmod_same :
          ((((fourPowMod (m + 1) a).val / 3 : ℕ) : ZMod (3 ^ (m + 1))) +
              ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))).val % 3 ^ m =
          ((((fourPowMod (m + 1) a).val / 3 : ℕ) : ZMod (3 ^ (m + 1)))).val % 3 ^ m := by
        have h3dvd : 3 ^ m ∣ 3 ^ (m + 1) := by rw [pow_succ]; exact dvd_mul_right _ 3
        let x : ZMod (3 ^ (m + 1)) := (((fourPowMod (m + 1) a).val / 3 : ℕ) : ZMod (3 ^ (m + 1)))
        have hc : x + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
            ((x.val + 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.add_mod_right]
      rw [hmod_same]; ring
    have hdft_delta : ∀ η : ZMod (3 ^ (m + 1)),
        dft3 (m + 1) (fun a => (multLogVec (m + 1) δ a : ℂ)) η =
          if η.val % 3 ≠ 0 then dft3 (m + 1) (fun a => (multLogVec (m + 1) μ₁ a : ℂ)) η else 0 := by
      intro η
      split_ifs with hη
      · let g : ZMod (3 ^ (m + 1)) → ℝ := fun a => multLogVec (m + 1) μ₁ a - multLogVec (m + 1) δ a
        have hg_dft0 : dft3 (m + 1) (fun a => (g a : ℂ)) η = 0 := by
          have hshift : e3 (m + 1) (η * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) *
              dft3 (m + 1) (fun a => (g a : ℂ)) η = dft3 (m + 1) (fun a => (g a : ℂ)) η := by
            unfold dft3
            rw [Finset.mul_sum]
            let e : ZMod (3 ^ (m + 1)) ≃ ZMod (3 ^ (m + 1)) :=
              Equiv.addRight ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
            refine Fintype.sum_equiv e _ _ fun a => ?_
            have he : e a = a + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := rfl
            rw [he]
            dsimp only
            have hga : g (a + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) = g a := hcoarse_per a
            rw [hga]
            have hexp : e3 (m + 1) (η * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) * e3 (m + 1) (η * a) =
                e3 (m + 1) (η * (a + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))) := by
              rw [← e3_add]; congr 1; ring
            calc e3 (m + 1) (η * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) * ((g a : ℂ) * e3 (m + 1) (η * a))
                = (g a : ℂ) * (e3 (m + 1) (η * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) * e3 (m + 1) (η * a)) := by ring
              _ = (g a : ℂ) * e3 (m + 1) (η * (a + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))) := by rw [hexp]
          have hne0 : η * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) ≠ 0 := by
            intro h0
            have hv := congrArg ZMod.val h0
            have hc : η * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
                ((η.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
              push_cast; rw [ZMod.natCast_zmod_val]
            rw [hc, ZMod.val_natCast, ZMod.val_zero] at hv
            have hdvd : 3 ^ (m + 1) ∣ η.val * 3 ^ m := Nat.dvd_of_mod_eq_zero hv
            have h3aux : ∀ n : ℕ, 3 ^ (m + 1) ∣ n * 3 ^ m → 3 ∣ n := by
              intro n hd; rw [pow_succ'] at hd
              exact (Nat.mul_dvd_mul_iff_right (by positivity : 0 < 3 ^ m)).mp hd
            exact hη (Nat.mod_eq_zero_of_dvd (h3aux η.val hdvd))
          have hne1 : e3 (m + 1) (η * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) ≠ 1 := e3_ne_one_of_ne_zero hne0
          have hfac : (e3 (m + 1) (η * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) - 1) *
              dft3 (m + 1) (fun a => (g a : ℂ)) η = 0 := by linear_combination hshift
          exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
        have hlin : dft3 (m + 1) (fun a => (multLogVec (m + 1) μ₁ a : ℂ)) η -
            dft3 (m + 1) (fun a => (multLogVec (m + 1) δ a : ℂ)) η =
            dft3 (m + 1) (fun a => (g a : ℂ)) η := by
          unfold dft3; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by dsimp only [g]; push_cast; ring
        rw [hg_dft0] at hlin
        exact (sub_eq_zero.mp hlin).symm
      · push Not at hη
        -- 3 ∣ η.val, so e3 (m+1) (η * (a + 3^m)) = e3 (m+1) (η * a) and sum over 3-coset of δ is 0!
        have he_per : ∀ a : ZMod (3 ^ (m + 1)),
            e3 (m + 1) (η * (a + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))) = e3 (m + 1) (η * a) := by
          intro a
          have h0 : η * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by
            have hc : η * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
                ((η.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
              push_cast; rw [ZMod.natCast_zmod_val]
            rw [hc]
            have h3 : 3 ∣ η.val := Nat.dvd_of_mod_eq_zero hη
            rcases h3 with ⟨q, hq⟩
            have hnat : η.val * 3 ^ m = q * 3 ^ (m + 1) := by rw [hq, pow_succ']; ring
            rw [hnat, Nat.cast_mul, ZMod.natCast_self, mul_zero]
          congr 1; rw [mul_add, h0, add_zero]
        have hfib_zero : ∀ a : ZMod (3 ^ (m + 1)),
            multLogVec (m + 1) δ a +
            multLogVec (m + 1) δ (a + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) +
            multLogVec (m + 1) δ (a + ((2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) = 0 := by
          intro a
          have h2step : a + ((2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
              (a + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
            push_cast; ring
          unfold multLogVec
          rw [h2step, h4shift, h4shift, h4shift]
          let x : ZMod (3 ^ (m + 1)) := (((fourPowMod (m + 1) a).val / 3 : ℕ) : ZMod (3 ^ (m + 1)))
          change δ x + δ (x + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) +
            δ (x + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) = 0
          dsimp only [δ]; unfold fiberOsc
          have h3dvd : 3 ^ m ∣ 3 ^ (m + 1) := by rw [pow_succ]; exact dvd_mul_right _ 3
          have hmod1 : (x + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))).val % 3 ^ m = x.val % 3 ^ m := by
            have hc : x + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
                ((x.val + 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rw [ZMod.natCast_zmod_val]
            rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.add_mod_right]
          have hmod2 : (x + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))).val % 3 ^ m =
              x.val % 3 ^ m := by
            have hc : x + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
                ((x.val + 2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
              push_cast; rw [ZMod.natCast_zmod_val]; ring
            rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.add_mul_mod_self_right]
          rw [hmod1, hmod2]
          -- Express x, x + 3^m, x + 2*3^m as a permutation of x.val % 3^m + c * 3^m (c : Fin 3)!
          let q0 := x.val / 3 ^ m
          let eC : Fin 3 ≃ Fin 3 :=
            { toFun := fun c => ⟨(c.val + q0) % 3, Nat.mod_lt _ (by decide)⟩
              invFun := fun d => ⟨(d.val + 3 - q0 % 3) % 3, Nat.mod_lt _ (by decide)⟩
              left_inv := fun c => by apply Fin.ext; dsimp only; have := c.isLt; omega
              right_inv := fun d => by apply Fin.ext; dsimp only; have := d.isLt; omega }
          have hsum_eq :
              ∑ c : Fin 3, μ₁ ((x.val % 3 ^ m + c.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
                μ₁ x + μ₁ (x + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) +
                μ₁ (x + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) := by
            rw [← Fintype.sum_equiv eC _ _ (fun _ => rfl), Fin.sum_univ_three]
            have hshift_c : ∀ c : Fin 3,
                ((x.val % 3 ^ m + (eC c).val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
                  x + ((c.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
              intro c
              have hmod3 : ∃ t : ℕ, c.val + q0 = (eC c).val + 3 * t := by
                refine ⟨(c.val + q0) / 3, ?_⟩; dsimp only [eC, Equiv.coe_fn_mk]; omega
              rcases hmod3 with ⟨t, ht⟩
              have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
              have hdiv := Nat.div_add_mod x.val (3 ^ m)
              have hnat : x.val + c.val * 3 ^ m =
                  (x.val % 3 ^ m + (eC c).val * 3 ^ m) + t * 3 ^ (m + 1) := by
                have haux : ∀ n r0 : ℕ, c.val + n / 3 ^ m = r0 + 3 * t →
                    n + c.val * 3 ^ m = (n % 3 ^ m + r0 * 3 ^ m) + t * 3 ^ (m + 1) := by
                  intro n r0 hrt
                  have hd := Nat.div_add_mod n (3 ^ m)
                  have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
                  calc n + c.val * 3 ^ m
                      = n % 3 ^ m + (c.val + n / 3 ^ m) * 3 ^ m := by linarith
                    _ = n % 3 ^ m + (r0 + 3 * t) * 3 ^ m := by rw [hrt]
                    _ = (n % 3 ^ m + r0 * 3 ^ m) + t * 3 ^ (m + 1) := by rw [h3p]; ring
                exact haux x.val (eC c).val ht
              have hc := congrArg (Nat.cast : ℕ → ZMod (3 ^ (m + 1))) hnat
              conv_rhs at hc => rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self (3 ^ (m + 1)), mul_zero, add_zero]
              conv_lhs at hc => rw [Nat.cast_add, ZMod.natCast_zmod_val]
              exact hc.symm
            rw [hshift_c 0, hshift_c 1, hshift_c 2]
            simp only [Fin.val_zero, zero_mul, Nat.cast_zero, add_zero, Fin.val_one, one_mul,
              Fin.val_two]
            congr 2; push_cast; ring
          rw [hsum_eq]; ring
        -- Triple dft3 by shifting by 0, 3^m, 2*3^m!
        have h3mul : (3 : ℂ) * dft3 (m + 1) (fun a => (multLogVec (m + 1) δ a : ℂ)) η = 0 := by
          have hsh1 : dft3 (m + 1) (fun a => (multLogVec (m + 1) δ a : ℂ)) η =
              ∑ a : ZMod (3 ^ (m + 1)),
                (multLogVec (m + 1) δ (a + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) : ℂ) * e3 (m + 1) (η * a) := by
            unfold dft3
            let e : ZMod (3 ^ (m + 1)) ≃ ZMod (3 ^ (m + 1)) :=
              Equiv.addRight ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
            refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
            have he : e a = a + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := rfl
            rw [he, he_per a]
          have hsh2 : dft3 (m + 1) (fun a => (multLogVec (m + 1) δ a : ℂ)) η =
              ∑ a : ZMod (3 ^ (m + 1)),
                (multLogVec (m + 1) δ (a + ((2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) : ℂ) * e3 (m + 1) (η * a) := by
            unfold dft3
            let e : ZMod (3 ^ (m + 1)) ≃ ZMod (3 ^ (m + 1)) :=
              Equiv.addRight ((2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
            refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
            have he : e a = a + ((2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := rfl
            have h2step : a + ((2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
                (a + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
              push_cast; ring
            rw [he, h2step, he_per, he_per]
          have hsplit3 :
              (3 : ℂ) * dft3 (m + 1) (fun a => (multLogVec (m + 1) δ a : ℂ)) η =
                (∑ a : ZMod (3 ^ (m + 1)), (multLogVec (m + 1) δ a : ℂ) * e3 (m + 1) (η * a)) +
                (∑ a : ZMod (3 ^ (m + 1)),
                  (multLogVec (m + 1) δ (a + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) : ℂ) * e3 (m + 1) (η * a)) +
                (∑ a : ZMod (3 ^ (m + 1)),
                  (multLogVec (m + 1) δ (a + ((2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) : ℂ) * e3 (m + 1) (η * a)) := by
            rw [← hsh1, ← hsh2]; unfold dft3; ring
          calc (3 : ℂ) * dft3 (m + 1) (fun a => (multLogVec (m + 1) δ a : ℂ)) η
              = ∑ a : ZMod (3 ^ (m + 1)),
                  ((multLogVec (m + 1) δ a +
                    multLogVec (m + 1) δ (a + ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) +
                    multLogVec (m + 1) δ (a + ((2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) : ℝ) : ℂ) *
                    e3 (m + 1) (η * a) := by
                rw [hsplit3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun a _ => by push_cast; ring
            _ = 0 := Finset.sum_eq_zero fun a _ => by rw [hfib_zero a]; simp
        exact (mul_eq_zero.mp h3mul).resolve_left (by norm_num)
    -- Step B: Replace primitive sum by full sum over ZMod (3^(m+1)) using dft3 of δ!
    have hfull_eq :
        ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun η => η.val % 3 ≠ 0),
          ‖dft3 (m + 1) (fun a => (multLogVec (m + 1) μ₁ a : ℂ)) η‖ ^ 2 *
            multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ)) =
        ∑ η : ZMod (3 ^ (m + 1)),
          ‖dft3 (m + 1) (fun a => (multLogVec (m + 1) δ a : ℂ)) η‖ ^ 2 *
            multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [hdft_delta η]
      split_ifs <;> simp
    rw [hfull_eq]
    -- Step C: Sum the exact Poisson series over η ∈ ZMod (3^(m+1)) and evaluate each k via dft3_autocorr_cos_real!
    have hsum_has :
        HasSum
          (fun k : ℕ =>
            ∑ η : ZMod (3 ^ (m + 1)),
              ‖dft3 (m + 1) (fun a => (multLogVec (m + 1) δ a : ℂ)) η‖ ^ 2 *
                (2 * (1 / 4 : ℝ) ^ (k + 1) *
                  Real.cos (((k + 1 : ℕ) : ℝ) * (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ)))))
          (∑ η : ZMod (3 ^ (m + 1)),
            ‖dft3 (m + 1) (fun a => (multLogVec (m + 1) δ a : ℂ)) η‖ ^ 2 *
              multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ))) :=
      hasSum_sum fun η _ =>
        (multLogKernel_half_eq_tsum_cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ))).mul_left _
    -- Step D: Biject a ↦ ((fourPowMod (m+1) a).val / 3 : ZMod (3^(m+1))) to rewrite each k-th term!
    have hbij_log : Function.Bijective
        (fun a : ZMod (3 ^ (m + 1)) =>
          (((fourPowMod (m + 1) a).val / 3 : ℕ) : ZMod (3 ^ (m + 1)))) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro a₁ a₂ h
      have hlt1 : (fourPowMod (m + 1) a₁).val / 3 < 3 ^ (m + 1) := by
        have h' := (fourPowMod (m + 1) a₁).val_lt
        have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1); omega
      have hlt2 : (fourPowMod (m + 1) a₂).val / 3 < 3 ^ (m + 1) := by
        have h' := (fourPowMod (m + 1) a₂).val_lt
        have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1); omega
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hv
      have hm1 := fourPowMod_val_mod3_w4 (m + 1) a₁
      have hm2 := fourPowMod_val_mod3_w4 (m + 1) a₂
      exact fourPowMod_injective_w4 (m + 1) (ZMod.val_injective _ (by omega))
    have hterm_eq : ∀ k : ℕ,
        ∑ η : ZMod (3 ^ (m + 1)),
            ‖dft3 (m + 1) (fun a => (multLogVec (m + 1) δ a : ℂ)) η‖ ^ 2 *
              (2 * (1 / 4 : ℝ) ^ (k + 1) *
                Real.cos (((k + 1 : ℕ) : ℝ) * (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ)))) =
          2 * (1 / 4 : ℝ) ^ (k + 1) *
            (((3 ^ (m + 1) : ℕ) : ℝ) *
              ∑ x : ZMod (3 ^ (m + 1)), δ x * δ (affFour m (k + 1) x)) := by
      intro k
      have hpull :
          ∑ η : ZMod (3 ^ (m + 1)),
              ‖dft3 (m + 1) (fun a => (multLogVec (m + 1) δ a : ℂ)) η‖ ^ 2 *
                (2 * (1 / 4 : ℝ) ^ (k + 1) *
                  Real.cos (((k + 1 : ℕ) : ℝ) * (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ)))) =
            2 * (1 / 4 : ℝ) ^ (k + 1) *
              ∑ η : ZMod (3 ^ (m + 1)),
                ‖dft3 (m + 1) (fun a => (multLogVec (m + 1) δ a : ℂ)) η‖ ^ 2 *
                  Real.cos (((k + 1 : ℕ) : ℝ) * (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ => by ring
      rw [hpull, ← dft3_autocorr_cos_real m (multLogVec (m + 1) δ) (k + 1)]
      congr 2
      let eLog := Equiv.ofBijective _ hbij_log
      refine Fintype.sum_equiv eLog _ _ fun a => ?_
      have he : eLog a = (((fourPowMod (m + 1) a).val / 3 : ℕ) : ZMod (3 ^ (m + 1))) := rfl
      rw [he]
      unfold multLogVec
      rw [multLog_affFour_step m a (k + 1)]
    have hfun : (fun k : ℕ =>
        ∑ η : ZMod (3 ^ (m + 1)),
          ‖dft3 (m + 1) (fun a => (multLogVec (m + 1) δ a : ℂ)) η‖ ^ 2 *
            (2 * (1 / 4 : ℝ) ^ (k + 1) *
              Real.cos (((k + 1 : ℕ) : ℝ) * (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ))))) =
        (fun k : ℕ =>
          2 * (1 / 4 : ℝ) ^ (k + 1) *
            (((3 ^ (m + 1) : ℕ) : ℝ) *
              ∑ x : ZMod (3 ^ (m + 1)), δ x * δ (affFour m (k + 1) x))) := funext hterm_eq
    rwa [hfun] at hsum_has
  have htel := shellL2P_and_shifted_telescoping_multLog_kernel (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) m
  have hlam : apCriticalityLambda 3 (1 / 2) = 1 := by unfold apCriticalityLambda; norm_num
  simp only [hlam, one_mul] at htel
  refine ⟨?_, ?_⟩
  · rw [htel.1]
    exact hcore (syrMeasureP (1 / 2) m) (syrMeasureP (1 / 2) (m + 1))
      (syrMeasureP_marginal (by norm_num) (by norm_num) m)
  · rw [htel.2]
    exact hcore (shiftedSyrMeasureP (1 / 2) m) (shiftedSyrMeasureP (1 / 2) (m + 1))
      (shiftedSyrMeasureP_marginal (by norm_num) (by norm_num) m)

-- ============================================================================
-- §3. UNIVERSAL SINGULAR-WEIGHT OPERATOR-NORM BLOWUP BARRIER (`[IV1C]`)
--     (`W_m(t) = dist(2^t / 3^m, ℤ)^{-γ}`: `‖W_{n+1} A_n^{(p)} W_n^{-1}‖_2^2 ≥ (p^2/3) · (3^(n+1))^{2γ}`)
-- ============================================================================

/-- Torus distance `dist(2^t / 3^(n+1), ℤ) = min(2^t mod 3^(n+1), 3^(n+1) - 2^t mod 3^(n+1)) / 3^(n+1)`. -/
noncomputable def torusDist3 (n : ℕ) (t : ZMod (2 * 3 ^ n)) : ℝ :=
  ((min (twoPowMod n t).val (3 ^ (n + 1) - (twoPowMod n t).val) : ℕ) : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)

/-- Singular `0`-distance weight `W_n^{(γ)}(t) = dist(2^t / 3^(n+1), ℤ)^{-γ}`. -/
noncomputable def singWeight (γ : ℝ) (n : ℕ) (t : ZMod (2 * 3 ^ n)) : ℝ :=
  (torusDist3 n t) ^ (-γ)

private theorem e3_one_cube_root_norm_sq (a : ℝ) (c : ZMod (3 ^ 1)) (hc : c ≠ 0) :
    ‖(1 : ℂ) + (a : ℂ) * e3 1 c + ((a ^ 2 : ℝ) : ℂ) * e3 1 (2 * c)‖ ^ 2 =
      (1 - a) * (1 - a ^ 3) := by
  have hc12 : c = 1 ∨ c = 2 := by
    fin_cases c
    · exact absurd rfl hc
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hsum_zero : e3 1 c + e3 1 (2 * c) = -1 := by
    have hne : e3 1 1 - 1 ≠ 0 := sub_ne_zero.mpr (e3_ne_one_of_ne_zero (by decide))
    have hcube : (e3 1 1 - 1) * (1 + e3 1 1 + e3 1 2) = 0 := by
      have h11 : e3 1 1 * e3 1 1 = e3 1 2 := by rw [← e3_add]; congr 1
      have h12 : e3 1 1 * e3 1 2 = 1 := by
        rw [← e3_add]
        have h3 : (1 : ZMod (3 ^ 1)) + 2 = 0 := by decide
        rw [h3, e3_zero]
      linear_combination h11 + h12
    have h0 : 1 + e3 1 1 + e3 1 2 = 0 := (mul_eq_zero.mp hcube).resolve_left hne
    rcases hc12 with rfl | rfl
    · have h21 : (2 : ZMod (3 ^ 1)) * 1 = 2 := by decide
      rw [h21]; linear_combination h0
    · have h22 : (2 : ZMod (3 ^ 1)) * 2 = 1 := by decide
      rw [h22]; linear_combination h0
  have hconj1 : starRingEnd ℂ (e3 1 c) = e3 1 (2 * c) := by
    rw [e3_conj]; congr 1
    rcases hc12 with rfl | rfl <;> decide
  have hconj2 : starRingEnd ℂ (e3 1 (2 * c)) = e3 1 c := by
    rw [e3_conj]; congr 1
    rcases hc12 with rfl | rfl <;> decide
  have hprod : e3 1 c * e3 1 (2 * c) = 1 := by
    rw [← e3_add]
    have h3 : c + 2 * c = 0 := by rcases hc12 with rfl | rfl <;> decide
    rw [h3, e3_zero]
  have hsq1 : e3 1 c * e3 1 c = e3 1 (2 * c) := by
    rw [← e3_add]; congr 1; ring
  have hsq2 : e3 1 (2 * c) * e3 1 (2 * c) = e3 1 c := by
    rw [← e3_add]; congr 1; rcases hc12 with rfl | rfl <;> decide
  have hC :
      ((‖(1 : ℂ) + (a : ℂ) * e3 1 c + ((a ^ 2 : ℝ) : ℂ) * e3 1 (2 * c)‖ ^ 2 : ℝ) : ℂ) =
        (((1 - a) * (1 - a ^ 3) : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [map_add, map_one, map_mul, Complex.conj_ofReal, hconj1, hconj2]
    have hexp :
        (1 + (a : ℂ) * e3 1 (2 * c) + ((a ^ 2 : ℝ) : ℂ) * e3 1 c) *
          (1 + (a : ℂ) * e3 1 c + ((a ^ 2 : ℝ) : ℂ) * e3 1 (2 * c)) =
        1 + ((a : ℂ) ^ 2 + ((a ^ 2 : ℝ) : ℂ) ^ 2) * (e3 1 c * e3 1 (2 * c)) +
          ((a : ℂ) + ((a ^ 2 : ℝ) : ℂ)) * (e3 1 c + e3 1 (2 * c)) +
          ((a : ℂ) * ((a ^ 2 : ℝ) : ℂ)) * (e3 1 c * e3 1 c + e3 1 (2 * c) * e3 1 (2 * c)) := by ring
    rw [hexp, hprod, hsq1, hsq2, add_comm (e3 1 (2 * c)) (e3 1 c), hsum_zero]
    push_cast; ring
  exact Complex.ofReal_injective hC

private theorem twoPowMod_sub_coset_e3 (n : ℕ) (s : ZMod (2 * 3 ^ (n + 1))) (q : Fin 3) :
    e3 (n + 2) (twoPowMod (n + 1) (s - ((q.val * (2 * 3 ^ n) : ℕ) : ZMod (2 * 3 ^ (n + 1))))) =
      e3 (n + 2) (twoPowMod (n + 1) s) *
        e3 1 (((q.val * (2 * (twoPowMod (n + 1) s).val) : ℕ) : ZMod (3 ^ 1))) := by
  let L0 := 2 * 3 ^ n
  have hsub : s - ((q.val * L0 : ℕ) : ZMod (2 * 3 ^ (n + 1))) =
      s + (((2 * q.val) * L0 : ℕ) : ZMod (2 * 3 ^ (n + 1))) := by
    have h3 : (((3 * q.val) * L0 : ℕ) : ZMod (2 * 3 ^ (n + 1))) = 0 := by
      have hnat : (3 * q.val) * L0 = q.val * (2 * 3 ^ (n + 1)) := by
        dsimp only [L0]; rw [pow_succ']; ring
      rw [hnat, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have hadd : ((q.val * L0 : ℕ) : ZMod (2 * 3 ^ (n + 1))) +
        (((2 * q.val) * L0 : ℕ) : ZMod (2 * 3 ^ (n + 1))) = 0 := by
      rw [← Nat.cast_add, show q.val * L0 + 2 * q.val * L0 = (3 * q.val) * L0 by ring, h3]
    linear_combination -hadd
  rw [hsub, twoPowMod_add, twoPowMod_natCast]
  obtain ⟨k0, hk0, hmod0⟩ := four_pow_three_pow_lte n
  have h2L0 : (2 : ZMod (3 ^ (n + 2))) ^ L0 = 1 + ((3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2))) := by
    have h4 : (2 : ZMod (3 ^ (n + 2))) ^ L0 = (4 : ZMod (3 ^ (n + 2))) ^ (3 ^ n) := by
      dsimp only [L0]; rw [pow_mul (2 : ZMod (3 ^ (n + 2))) 2 (3 ^ n)]; norm_num
    rw [h4]
    have hcast : ((4 ^ (3 ^ n) : ℕ) : ZMod (3 ^ (n + 2))) =
        ((1 + k0 * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2))) := congrArg Nat.cast hk0
    have hdiv := Nat.div_add_mod k0 3; rw [hmod0] at hdiv
    have hkeq : 1 + k0 * 3 ^ (n + 1) = 1 + 3 ^ (n + 1) + (k0 / 3) * 3 ^ (n + 2) := by
      have h3p : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1)
      calc 1 + k0 * 3 ^ (n + 1)
          = 1 + (3 * (k0 / 3) + 1) * 3 ^ (n + 1) := by rw [hdiv]
        _ = 1 + 3 ^ (n + 1) + (k0 / 3) * 3 ^ (n + 2) := by rw [h3p]; ring
    rw [hkeq] at hcast; push_cast at hcast
    have h0 : ((3 ^ (n + 2) : ℕ) : ZMod (3 ^ (n + 2))) = 0 := ZMod.natCast_self _
    rw [show (3 : ZMod (3 ^ (n + 2))) ^ (n + 2) = ((3 ^ (n + 2) : ℕ) : ZMod (3 ^ (n + 2))) by push_cast; rfl,
      h0, mul_zero, add_zero] at hcast
    simpa using hcast
  have hpow : ∀ m : ℕ, ((2 : ZMod (3 ^ (n + 2))) ^ L0) ^ m =
      1 + ((m * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
        rw [pow_succ _ m, ihm, h2L0]
        have hsq : ((3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2))) *
            ((3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2))) = 0 := by
          have hdvd : 3 ^ (n + 2) ∣ 3 ^ (n + 1) * 3 ^ (n + 1) := by
            rw [← pow_add]; exact pow_dvd_pow 3 (by omega)
          rcases hdvd with ⟨t, ht⟩
          have hc' : ((3 ^ (n + 1) * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2))) = 0 := by
            rw [ht, Nat.cast_mul, ZMod.natCast_self, zero_mul]
          simpa [Nat.cast_mul] using hc'
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        linear_combination (m : ZMod (3 ^ (n + 2))) * hsq
  rw [mul_comm (2 * q.val) L0, pow_mul (2 : ZMod (3 ^ (n + 2))) L0 (2 * q.val), hpow (2 * q.val),
    mul_add, mul_one, e3_add]
  congr 1
  -- Show e3 (n + 2) (twoPowMod (n + 1) s * ((2 * q.val) * 3^(n+1))) = e3 1 (q.val * (2 * val))!
  let x := (twoPowMod (n + 1) s).val
  have hterm : twoPowMod (n + 1) s * ((2 * q.val * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2))) =
      (((q.val * (2 * x) % 3) * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2))) := by
    have hdiv := Nat.div_add_mod (q.val * (2 * x)) 3
    have h3p : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1)
    have hnat : x * (2 * q.val * 3 ^ (n + 1)) =
        (q.val * (2 * x) % 3) * 3 ^ (n + 1) + (q.val * (2 * x) / 3) * 3 ^ (n + 2) := by
      calc x * (2 * q.val * 3 ^ (n + 1))
          = (q.val * (2 * x)) * 3 ^ (n + 1) := by ring
        _ = (3 * (q.val * (2 * x) / 3) + q.val * (2 * x) % 3) * 3 ^ (n + 1) := by rw [hdiv]
        _ = (q.val * (2 * x) % 3) * 3 ^ (n + 1) + (q.val * (2 * x) / 3) * 3 ^ (n + 2) := by rw [h3p]; ring
    have hc := congrArg (Nat.cast : ℕ → ZMod (3 ^ (n + 2))) hnat
    conv_rhs at hc =>
      rw [Nat.cast_add, Nat.cast_mul (q.val * (2 * x) / 3) (3 ^ (n + 2)),
        ZMod.natCast_self (3 ^ (n + 2)), mul_zero, add_zero]
    conv_lhs at hc => rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact hc
  rw [hterm, e3_eq_exp_ofReal, e3_eq_exp_ofReal]
  congr 2
  have hlt1 : q.val * (2 * x) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hlt2 : (q.val * (2 * x) % 3) * 3 ^ (n + 1) < 3 ^ (n + 2) := by
    have h3p : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1)
    have h3pos : 0 < 3 ^ (n + 1) := by positivity
    nlinarith [hlt1, h3pos]
  have hv1 : (((q.val * (2 * x) % 3) * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2))).val =
      (q.val * (2 * x) % 3) * 3 ^ (n + 1) := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]
  have hv2 : ((q.val * (2 * x) : ℕ) : ZMod (3 ^ 1)).val = q.val * (2 * x) % 3 := by
    rw [ZMod.val_natCast, pow_one]
  rw [hv1, hv2]
  have h3p : ((3 ^ (n + 2) : ℕ) : ℝ) = 3 * ((3 ^ (n + 1) : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
  have h3ne : ((3 ^ (n + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [h3p]; push_cast; field_simp [h3ne]

/-- Exact 3-coset norm-squared formula for `shellOpP p n` applied to a point mass `δ_{t_0}`:
if `u_0 < 2 * 3^n` is the unique offset with `projShell n (s - (u_0 + 1)) = t_0`, then
`‖shellOpP p n δ_{t_0} s‖^2 = p^2 * (1 - p)^(2 * u_0) / (1 + (1 - p)^(2 * 3^n) + (1 - p)^(4 * 3^n))`! -/
private theorem shellOpP_delta_norm_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ)
    (t0 : ZMod (2 * 3 ^ n)) (s : ZMod (2 * 3 ^ (n + 1))) :
    let L0 := 2 * 3 ^ n
    let r : ℝ := 1 - p
    let u0 : ℕ := (projShell n s - t0 - 1 : ZMod L0).val
    ‖shellOpP p n (fun t => if t = t0 then (1 : ℂ) else 0) s‖ ^ 2 =
      p ^ 2 * r ^ (2 * u0) / (1 + r ^ L0 + r ^ (2 * L0)) := by
  intro L0 r u0
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  let L1 := 2 * 3 ^ (n + 1)
  have hL1 : L1 = 3 * L0 := by dsimp only [L1, L0]; rw [pow_succ']; ring
  have hL0_pos : 0 < L0 := by dsimp only [L0]; positivity
  have hden_pos : 0 < 1 - r ^ L1 := by
    have hlt : r ^ L1 < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
    linarith
  rw [shellOpP_eq_conv hp0 hp1 n _ s]
  -- Split range (3 * L0) into q ∈ Fin 3, a ∈ Finset.range L0 via u = q * L0 + a!
  have hsplit_sum :
      ∑ u ∈ Finset.range L1, ((r ^ u : ℝ) : ℂ) *
          shellLift n (fun t => if t = t0 then (1 : ℂ) else 0) (s - ((u + 1 : ℕ) : ZMod L1)) =
        ∑ q : Fin 3, ((r ^ (q.val * L0 + u0) : ℝ) : ℂ) *
          e3 (n + 2) (twoPowMod (n + 1) (s - ((u0 + 1 : ℕ) : ZMod L1) - ((q.val * L0 : ℕ) : ZMod L1))) := by
    have hbij :
        ∑ u ∈ Finset.range L1, ((r ^ u : ℝ) : ℂ) *
            shellLift n (fun t => if t = t0 then (1 : ℂ) else 0) (s - ((u + 1 : ℕ) : ZMod L1)) =
          ∑ q : Fin 3, ∑ a ∈ Finset.range L0,
            ((r ^ (q.val * L0 + a) : ℝ) : ℂ) *
              shellLift n (fun t => if t = t0 then (1 : ℂ) else 0)
                (s - (((q.val * L0 + a) + 1 : ℕ) : ZMod L1)) := by
      rw [← Finset.sum_product']
      refine (Finset.sum_bij (fun (qa : Fin 3 × ℕ) _ => qa.1.val * L0 + qa.2) ?_ ?_ ?_ ?_).symm
      · intro qa hqa
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hqa ⊢
        have hq := qa.1.isLt; rw [hL1]; nlinarith
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hp₁ hp₂
        have hd1 := Nat.add_mul_div_right p₁.2 p₁.1.val hL0_pos
        have hd2 := Nat.add_mul_div_right p₂.2 p₂.1.val hL0_pos
        rw [Nat.div_eq_of_lt hp₁, zero_add] at hd1
        rw [Nat.div_eq_of_lt hp₂, zero_add] at hd2
        have hq_eq : p₁.1 = p₂.1 := Fin.ext (by
          rw [← hd1, ← hd2, show p₁.2 + p₁.1.val * L0 = p₁.1.val * L0 + p₁.2 by ring,
            show p₂.2 + p₂.1.val * L0 = p₂.1.val * L0 + p₂.2 by ring, h])
        have ha_eq : p₁.2 = p₂.2 := by rw [hq_eq] at h; omega
        exact Prod.ext hq_eq ha_eq
      · intro u hu
        rw [Finset.mem_range] at hu
        have hq_lt : u / L0 < 3 := Nat.div_lt_of_lt_mul (by linarith [hL1])
        refine ⟨(⟨u / L0, hq_lt⟩, u % L0), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
          exact Nat.mod_lt u hL0_pos
        · dsimp only; linarith [Nat.div_add_mod u L0]
      · intro _ _; rfl
    rw [hbij]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hu0_mem : u0 ∈ Finset.range L0 := Finset.mem_range.mpr (ZMod.val_lt _)
    rw [Finset.sum_eq_single u0]
    · unfold shellLift
      have hproj : projShell n (s - (((q.val * L0 + u0) + 1 : ℕ) : ZMod L1)) = t0 := by
        rw [map_sub, map_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
          ZMod.natCast_self L0, mul_zero, zero_add, Nat.cast_one]
        dsimp only [u0]
        rw [ZMod.natCast_zmod_val]; ring
      rw [hproj]; simp only [↓reduceIte, mul_one]
      congr 1; congr 1; congr 1; push_cast; ring
    · intro a ha hne
      rw [Finset.mem_range] at ha
      unfold shellLift
      have hproj_ne : projShell n (s - (((q.val * L0 + a) + 1 : ℕ) : ZMod L1)) ≠ t0 := by
        rw [map_sub, map_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
          ZMod.natCast_self L0, mul_zero, zero_add, Nat.cast_one]
        intro h
        have ha_eq : (a : ZMod L0) = projShell n s - t0 - 1 := by linear_combination -h
        have hv := congrArg ZMod.val ha_eq
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha] at hv
        exact hne hv
      dsimp only
      split_ifs with h
      · exact absurd h hproj_ne
      · rw [mul_zero, mul_zero]
    · intro h; exact absurd hu0_mem h
  rw [hsplit_sum]
  let s0 : ZMod L1 := s - ((u0 + 1 : ℕ) : ZMod L1)
  have hcoset : ∀ q : Fin 3,
      ((r ^ (q.val * L0 + u0) : ℝ) : ℂ) * e3 (n + 2) (twoPowMod (n + 1) (s0 - ((q.val * L0 : ℕ) : ZMod L1))) =
        ((r ^ u0 : ℝ) : ℂ) * e3 (n + 2) (twoPowMod (n + 1) s0) *
          (((r ^ L0) ^ q.val : ℝ) : ℂ) * e3 1 (((q.val * (2 * (twoPowMod (n + 1) s0).val) : ℕ) : ZMod (3 ^ 1))) := by
    intro q
    rw [twoPowMod_sub_coset_e3 n s0 q, pow_add, pow_mul]
    push_cast; ring
  have hsum_fact :
      ∑ q : Fin 3, ((r ^ (q.val * L0 + u0) : ℝ) : ℂ) *
          e3 (n + 2) (twoPowMod (n + 1) (s0 - ((q.val * L0 : ℕ) : ZMod L1))) =
        ((r ^ u0 : ℝ) : ℂ) * e3 (n + 2) (twoPowMod (n + 1) s0) *
          ((1 : ℂ) + ((r ^ L0 : ℝ) : ℂ) * e3 1 (((2 * (twoPowMod (n + 1) s0).val : ℕ) : ZMod (3 ^ 1))) +
            (((r ^ L0) ^ 2 : ℝ) : ℂ) * e3 1 (2 * ((2 * (twoPowMod (n + 1) s0).val : ℕ) : ZMod (3 ^ 1)))) := by
    calc ∑ q : Fin 3, ((r ^ (q.val * L0 + u0) : ℝ) : ℂ) *
            e3 (n + 2) (twoPowMod (n + 1) (s0 - ((q.val * L0 : ℕ) : ZMod L1)))
        = ∑ q : Fin 3, ((r ^ u0 : ℝ) : ℂ) * e3 (n + 2) (twoPowMod (n + 1) s0) *
            ((((r ^ L0) ^ q.val : ℝ) : ℂ) *
              e3 1 (((q.val * (2 * (twoPowMod (n + 1) s0).val) : ℕ) : ZMod (3 ^ 1)))) :=
            Finset.sum_congr rfl fun q _ => by rw [hcoset q]; ring
      _ = ((r ^ u0 : ℝ) : ℂ) * e3 (n + 2) (twoPowMod (n + 1) s0) *
            ∑ q : Fin 3, (((r ^ L0) ^ q.val : ℝ) : ℂ) *
              e3 1 (((q.val * (2 * (twoPowMod (n + 1) s0).val) : ℕ) : ZMod (3 ^ 1))) := by
            rw [← Finset.mul_sum]
      _ = _ := by
            congr 1; rw [Fin.sum_univ_three]
            simp only [Fin.val_zero, pow_zero, zero_mul, Nat.cast_zero, e3_zero, mul_one,
              Complex.ofReal_one, Fin.val_one, pow_one, one_mul, Fin.val_two, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (∑ q : Fin 3, ((r ^ (q.val * L0 + u0) : ℝ) : ℂ) *
      e3 (n + 2) (twoPowMod (n + 1) (s - ((u0 + 1 : ℕ) : ZMod L1) - ((q.val * L0 : ℕ) : ZMod L1)))) = _ from hsum_fact]
  -- Evaluate norm^2 using e3_one_cube_root_norm_sq!
  have hc_ne0 : ((2 * (twoPowMod (n + 1) s0).val : ℕ) : ZMod (3 ^ 1)) ≠ 0 := by
    have hcop : (twoPowMod (n + 1) s0).val % 3 ≠ 0 := by
      unfold twoPowMod
      have h3dvd : 3 ∣ 3 ^ (n + 2) := by rw [pow_succ']; exact dvd_mul_right 3 _
      have hc : (2 : ZMod (3 ^ (n + 2))) ^ s0.val = ((2 ^ s0.val : ℕ) : ZMod (3 ^ (n + 2))) := by push_cast; rfl
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
      induction s0.val with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod]; omega
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast, pow_one, ZMod.val_zero] at hv
    omega
  rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos hp0 hden_pos), abs_of_pos (pow_pos hr0 u0),
    e3_norm, one_pow, mul_one, e3_one_cube_root_norm_sq (r ^ L0) _ hc_ne0]
  have hrL1 : r ^ L1 = (r ^ L0) ^ 3 := by rw [hL1, mul_comm, pow_mul]
  have hr2L0 : r ^ (2 * L0) = (r ^ L0) ^ 2 := by rw [mul_comm, pow_mul]
  have hr2u0 : (r ^ u0) ^ 2 = r ^ (2 * u0) := by rw [← pow_mul, mul_comm]
  have h1a3_pos : 0 < 1 - (r ^ L0) ^ 3 := by rwa [← hrL1]
  have hsum_pos : 0 < 1 + r ^ L0 + r ^ (2 * L0) := by positivity
  rw [hrL1, hr2L0, hr2u0]
  field_simp [h1a3_pos.ne', hsum_pos.ne']
  ring

/-- **UNIVERSAL SINGULAR-WEIGHT OPERATOR-NORM BLOWUP BARRIER (`[IV1C]`, `∀ p ∈ (0, 1), ∀ γ > 0, ∀ n : ℕ`)**:
For EVERY `p ∈ (0, 1)`, EVERY `γ > 0`, and EVERY `n : ℕ`, there exists an explicit unit vector
`v = e_{t_0}` (`∑_t ‖v t‖^2 = 1`, with `2^{t_0} ≡ (3^(n+2) + 1)/2 mod 3^(n+1)`) such that
`∑_s ‖W_{n+1}^{(γ)}(s) · (A_n^{(p)} ((W_n^{(γ)})⁻¹ · v))(s)‖^2 ≥ (p^2 / 3) · (3^(n+1))^(2γ)`
(exploding exponentially as `3^{2γ n} → +∞` — closing singular `0`-distance operator weights!),
AND at `p = 1/4, γ = 1/2` (`n ≥ 3`, i.e., `m = n + 2 ≥ 5`), exceeding `(1/32) · 3^(n+2)`! -/
theorem singular_weight_operator_norm_blowup {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hγ : 0 < γ)
    (n : ℕ) :
    ∃ v : ZMod (2 * 3 ^ n) → ℂ,
      (∑ t : ZMod (2 * 3 ^ n), ‖v t‖ ^ 2 = 1) ∧
      (p ^ 2 / 3) * (((3 ^ (n + 1) : ℕ) : ℝ) ^ (2 * γ)) ≤
        ∑ s : ZMod (2 * 3 ^ (n + 1)),
          ‖(singWeight γ (n + 1) s : ℂ) *
            shellOpP p n (fun t => ((singWeight γ n t)⁻¹ : ℂ) * v t) s‖ ^ 2 := by
  let M0 := 3 ^ (n + 1)
  let M1 := 3 ^ (n + 2)
  have h3M0 : M1 = 3 * M0 := pow_succ' 3 (n + 1)
  have hM0_ge3 : 3 ≤ M0 := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hM1_odd : Odd M1 := Odd.pow (by decide : Odd 3)
  have hM0_odd : Odd M0 := Odd.pow (by decide : Odd 3)
  let xStar : ℕ := (M1 + 1) / 2
  have h2xStar : 2 * xStar = M1 + 1 := by
    rcases hM1_odd with ⟨q, hq⟩; dsimp only [xStar]; omega
  have hxStar_lt : xStar < M1 := by omega
  have hxStar_cop : ((xStar : ZMod M1).val) % 3 ≠ 0 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxStar_lt]
    have h3dvd : 3 ∣ M1 := by rw [h3M0]; exact dvd_mul_right 3 _
    omega
  -- Find sStar with twoPowMod (n+1) sStar = xStar!
  have hsurj : ∀ z : ZMod M1, z.val % 3 ≠ 0 → ∃ s : ZMod (2 * 3 ^ (n + 1)), twoPowMod (n + 1) s = z := by
    intro z hz
    let Sp := (Finset.univ : Finset (ZMod M1)).filter (fun y => y.val % 3 ≠ 0)
    let S0 := (Finset.univ : Finset (ZMod M1)).filter (fun y => y.val % 3 = 0)
    have hsub : Finset.image (twoPowMod (n + 1)) Finset.univ ⊆ Sp := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold twoPowMod
      have h3dvd : 3 ∣ M1 := by rw [h3M0]; exact dvd_mul_right 3 _
      have hc : (2 : ZMod M1) ^ s.val = ((2 ^ s.val : ℕ) : ZMod M1) := by push_cast; rfl
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
      induction s.val with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod]; omega
    have hcard_im : (Finset.image (twoPowMod (n + 1)) Finset.univ).card = 2 * 3 ^ (n + 1) := by
      rw [Finset.card_image_of_injective _ (twoPowMod_injective (n + 1)), Finset.card_univ, ZMod.card]
    have hcard_S0 : S0.card = M0 := by
      have hbij : S0 = Finset.image (fun (j : ZMod M0) =>
          (3 : ZMod M1) * (j.val : ZMod M1)) Finset.univ := by
        ext y
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hy
          have hlt : y.val / 3 < M0 := by have := y.val_lt; omega
          refine ⟨((y.val / 3 : ℕ) : ZMod M0), ?_⟩
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          have hd : 3 * (y.val / 3) = y.val := by omega
          have hc : ((3 * (y.val / 3) : ℕ) : ZMod M1) = y := by rw [hd, ZMod.natCast_zmod_val]
          simpa using hc
        · rintro ⟨j, rfl⟩
          have hlt : 3 * j.val < M1 := by have := j.val_lt; omega
          have hc : (3 : ZMod M1) * (j.val : ZMod M1) = ((3 * j.val : ℕ) : ZMod M1) := by push_cast; rfl
          rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
      rw [hbij, Finset.card_image_of_injective]
      · rw [Finset.card_univ, ZMod.card]
      · intro j₁ j₂ h
        have hval : ∀ j : ZMod M0, ((3 : ZMod M1) * (j.val : ZMod M1)).val = 3 * j.val := by
          intro j
          have hlt : 3 * j.val < M1 := by have := j.val_lt; omega
          have hc : (3 : ZMod M1) * (j.val : ZMod M1) = ((3 * j.val : ℕ) : ZMod M1) := by push_cast; rfl
          rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have hv := congrArg ZMod.val h
        rw [hval j₁, hval j₂] at hv
        exact ZMod.val_injective M0 (by omega)
    have hpart : (Finset.univ : Finset (ZMod M1)) = S0 ∪ Sp := by
      ext y; simp only [S0, Sp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      exact em _
    have hdisj : Disjoint S0 Sp := by
      rw [Finset.disjoint_left]; intro y h0 hp
      simp only [S0, Sp, Finset.mem_filter] at h0 hp; exact hp.2 h0.2
    have hcard_Sp : Sp.card = 2 * 3 ^ (n + 1) := by
      have htot : S0.card + Sp.card = M1 := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hpart, Finset.card_univ, ZMod.card]
      have h2M0 : 2 * 3 ^ (n + 1) = 2 * M0 := rfl
      omega
    have heq : Finset.image (twoPowMod (n + 1)) Finset.univ = Sp :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_im, hcard_Sp])
    have hz_im : z ∈ Finset.image (twoPowMod (n + 1)) Finset.univ := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    rcases Finset.mem_image.mp hz_im with ⟨s, _, hs⟩
    exact ⟨s, hs⟩
  obtain ⟨sStar, hsStar⟩ := hsurj (xStar : ZMod M1) hxStar_cop
  let t0 : ZMod (2 * 3 ^ n) := projShell n sStar
  let v : ZMod (2 * 3 ^ n) → ℂ := fun t => if t = t0 then 1 else 0
  refine ⟨v, ?_, ?_⟩
  · rw [Finset.sum_eq_single t0]
    · simp [v]
    · intro b _ hb; simp [v, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Lower-bound the sum by the single term at s = sStar + 1!
    have hle_single :
        ‖(singWeight γ (n + 1) (sStar + 1) : ℂ) *
            shellOpP p n (fun t => ((singWeight γ n t)⁻¹ : ℂ) * v t) (sStar + 1)‖ ^ 2 ≤
          ∑ s : ZMod (2 * 3 ^ (n + 1)),
            ‖(singWeight γ (n + 1) s : ℂ) *
              shellOpP p n (fun t => ((singWeight γ n t)⁻¹ : ℂ) * v t) s‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun s : ZMod (2 * 3 ^ (n + 1)) =>
          ‖(singWeight γ (n + 1) s : ℂ) *
            shellOpP p n (fun t => ((singWeight γ n t)⁻¹ : ℂ) * v t) s‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (sStar + 1))
    refine le_trans ?_ hle_single
    -- 1. Evaluate torusDist3 (n + 1) (sStar + 1) = 1 / M1!
    have h2s1 : twoPowMod (n + 1) (sStar + 1) = 1 := by
      rw [twoPowMod_add, hsStar]
      have h1 : twoPowMod (n + 1) 1 = 2 := by
        have hc : (1 : ZMod (2 * 3 ^ (n + 1))) = ((1 : ℕ) : ZMod (2 * 3 ^ (n + 1))) := by simp
        rw [hc, twoPowMod_natCast, pow_one]
      rw [h1]
      have hc : ((xStar : ZMod M1) * 2) = ((2 * xStar : ℕ) : ZMod M1) := by push_cast; ring
      have hM1z : (M1 : ZMod M1) = 0 := ZMod.natCast_self M1
      rw [hc, h2xStar, Nat.cast_add, Nat.cast_one, hM1z, zero_add]
    have hdist1 : torusDist3 (n + 1) (sStar + 1) = 1 / (M1 : ℝ) := by
      unfold torusDist3
      rw [h2s1]
      have h1_lt : 1 < M1 := by omega
      have hv1 : (1 : ZMod M1).val = 1 := by
        have hc : (1 : ZMod M1) = ((1 : ℕ) : ZMod M1) := by simp
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt h1_lt]
      rw [hv1, min_eq_left (by omega : 1 ≤ M1 - 1)]
      dsimp only [M1]; simp
    -- 2. Evaluate torusDist3 n t0 = ((M0 - 1) / 2) / M0 ≥ 1 / 3!
    have ht0_val : (twoPowMod n t0).val = (M0 + 1) / 2 := by
      have h3dvd : M0 ∣ M1 := by rw [h3M0]; exact dvd_mul_left M0 3
      have hproj : projShell n sStar = (sStar.val : ZMod (2 * 3 ^ n)) := by
        unfold projShell; conv_lhs => rw [← ZMod.natCast_zmod_val sStar]; rw [map_natCast]
      have hmod : (twoPowMod (n + 1) sStar).val % M0 = (twoPowMod n t0).val := by
        dsimp only [t0]; rw [hproj, twoPowMod_natCast]; unfold twoPowMod
        have hc1 : (2 : ZMod M1) ^ sStar.val = ((2 ^ sStar.val : ℕ) : ZMod M1) := by push_cast; rfl
        have hc2 : (2 : ZMod M0) ^ sStar.val = ((2 ^ sStar.val : ℕ) : ZMod M0) := by push_cast; rfl
        rw [hc1, hc2, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
      rw [← hmod, hsStar, ZMod.val_natCast, Nat.mod_eq_of_lt hxStar_lt]
      rcases hM0_odd with ⟨q, hq⟩
      have hx_eq : xStar = (M0 + 1) / 2 + M0 := by dsimp only [xStar]; omega
      rw [hx_eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hdist0_ge : (1 / 3 : ℝ) ≤ torusDist3 n t0 := by
      unfold torusDist3
      rw [ht0_val]
      rcases hM0_odd with ⟨q, hq⟩
      have hmin : min ((M0 + 1) / 2) (M0 - (M0 + 1) / 2) = q := by omega
      rw [hmin]
      have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by positivity
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hM0_pos]
      have hqR : (M0 : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hq
      have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      linarith
    have hdist0_pos : 0 < torusDist3 n t0 := by linarith
    -- 3. Pull scalar (singWeight γ n t0)⁻¹ out of shellOpP p n!
    have hfn_eq : (fun t : ZMod (2 * 3 ^ n) => ((singWeight γ n t)⁻¹ : ℂ) * v t) =
        fun t => ((singWeight γ n t0)⁻¹ : ℂ) * (if t = t0 then (1 : ℂ) else 0) := by
      funext t; dsimp only [v]; split_ifs with ht
      · subst ht; rfl
      · simp
    have hlin : shellOpP p n (fun t => ((singWeight γ n t)⁻¹ : ℂ) * v t) (sStar + 1) =
        ((singWeight γ n t0)⁻¹ : ℂ) *
          shellOpP p n (fun t => if t = t0 then (1 : ℂ) else 0) (sStar + 1) := by
      rw [hfn_eq, shellOpP_eq_conv hp0 hp1 n _ (sStar + 1), shellOpP_eq_conv hp0 hp1 n _ (sStar + 1)]
      have hterm : ∀ u : ℕ,
          (((1 - p) ^ u : ℝ) : ℂ) *
              shellLift n (fun t => ((singWeight γ n t0)⁻¹ : ℂ) * (if t = t0 then (1 : ℂ) else 0))
                (sStar + 1 - ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + 1)))) =
            ((singWeight γ n t0)⁻¹ : ℂ) *
              ((((1 - p) ^ u : ℝ) : ℂ) *
                shellLift n (fun t => if t = t0 then (1 : ℂ) else 0)
                  (sStar + 1 - ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + 1))))) := by
        intro u; unfold shellLift; ring
      simp_rw [hterm, ← Finset.mul_sum]; ring
    rw [hlin]
    -- 4. Apply shellOpP_delta_norm_sq at s = sStar + 1 (where u0 = 0!)!
    have hdelta := shellOpP_delta_norm_sq hp0 hp1 n t0 (sStar + 1)
    have hu0 : (projShell n (sStar + 1) - t0 - 1 : ZMod (2 * 3 ^ n)).val = 0 := by
      dsimp only [t0]
      rw [map_add, map_one, show projShell n sStar + 1 - projShell n sStar - 1 = 0 by ring, ZMod.val_zero]
    dsimp only at hdelta
    rw [hu0, mul_zero, pow_zero, mul_one] at hdelta
    have hw1_pos : 0 < singWeight γ (n + 1) (sStar + 1) := by
      unfold singWeight; rw [hdist1]; exact Real.rpow_pos_of_pos (by positivity) (-γ)
    have hw0_pos : 0 < singWeight γ n t0 := by
      unfold singWeight; exact Real.rpow_pos_of_pos hdist0_pos (-γ)
    rw [norm_mul, norm_mul, mul_pow, mul_pow, hdelta, norm_inv,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hw1_pos, abs_of_pos hw0_pos]
    -- 5. Simplify weights: W_1 = M1^γ, W_0^{-1} = (torusDist3 n t0)^γ ≥ (1/3)^γ, so (W_1 * W_0^{-1})^2 ≥ M0^(2γ)!
    have hw1_eq : singWeight γ (n + 1) (sStar + 1) = (M1 : ℝ) ^ γ := by
      unfold singWeight; rw [hdist1, one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
    have hw0_inv_eq : (singWeight γ n t0)⁻¹ = (torusDist3 n t0) ^ γ := by
      unfold singWeight; rw [Real.rpow_neg hdist0_pos.le, inv_inv]
    have hratio_ge : (M0 : ℝ) ^ γ ≤ singWeight γ (n + 1) (sStar + 1) * (singWeight γ n t0)⁻¹ := by
      rw [hw1_eq, hw0_inv_eq]
      have hM1R : (M1 : ℝ) = 3 * (M0 : ℝ) := by exact_mod_cast h3M0
      have hpow_ge : (1 / 3 : ℝ) ^ γ ≤ (torusDist3 n t0) ^ γ :=
        Real.rpow_le_rpow (by norm_num) hdist0_ge hγ.le
      calc (M0 : ℝ) ^ γ = ((3 * (M0 : ℝ)) * (1 / 3 : ℝ)) ^ γ := by ring_nf
        _ = (3 * (M0 : ℝ)) ^ γ * (1 / 3 : ℝ) ^ γ := Real.mul_rpow (by positivity) (by norm_num)
        _ = (M1 : ℝ) ^ γ * (1 / 3 : ℝ) ^ γ := by rw [hM1R]
        _ ≤ (M1 : ℝ) ^ γ * (torusDist3 n t0) ^ γ := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    have hratio_sq : (M0 : ℝ) ^ (2 * γ) ≤ (singWeight γ (n + 1) (sStar + 1)) ^ 2 * ((singWeight γ n t0)⁻¹) ^ 2 := by
      have hsq : ((M0 : ℝ) ^ γ) ^ 2 = (M0 : ℝ) ^ (2 * γ) := by
        rw [← Real.rpow_natCast ((M0 : ℝ) ^ γ) 2, ← Real.rpow_mul (by positivity), mul_comm]; norm_num
      rw [← hsq, ← mul_pow]
      have h0 : 0 ≤ (M0 : ℝ) ^ γ := by positivity
      nlinarith
    have hdenom_le3 : 1 + (1 - p) ^ (2 * 3 ^ n) + (1 - p) ^ (2 * (2 * 3 ^ n)) ≤ 3 := by
      have h1 : (1 - p) ^ (2 * 3 ^ n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h2 : (1 - p) ^ (2 * (2 * 3 ^ n)) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    have hdenom_pos : 0 < 1 + (1 - p) ^ (2 * 3 ^ n) + (1 - p) ^ (2 * (2 * 3 ^ n)) := by
      have h1 : 0 ≤ (1 - p) ^ (2 * 3 ^ n) := pow_nonneg (by linarith) _
      have h2 : 0 ≤ (1 - p) ^ (2 * (2 * 3 ^ n)) := pow_nonneg (by linarith) _
      linarith
    have hfrac_ge : p ^ 2 / 3 ≤ p ^ 2 / (1 + (1 - p) ^ (2 * 3 ^ n) + (1 - p) ^ (2 * (2 * 3 ^ n))) :=
      div_le_div_of_nonneg_left (sq_nonneg p) hdenom_pos hdenom_le3
    have hrearr :
        (singWeight γ (n + 1) (sStar + 1)) ^ 2 *
            (((singWeight γ n t0)⁻¹) ^ 2 *
              (p ^ 2 / (1 + (1 - p) ^ (2 * 3 ^ n) + (1 - p) ^ (2 * (2 * 3 ^ n))))) =
          (p ^ 2 / (1 + (1 - p) ^ (2 * 3 ^ n) + (1 - p) ^ (2 * (2 * 3 ^ n)))) *
            ((singWeight γ (n + 1) (sStar + 1)) ^ 2 * ((singWeight γ n t0)⁻¹) ^ 2) := by ring
    rw [hrearr]
    exact mul_le_mul hfrac_ge hratio_sq (by positivity) (by positivity)

-- ============================================================================
-- §4. BARRIER #6 (`[IW1A]`), JOINT `k`-STEP COMMUTATOR CAUCHY–SCHWARZ LAW
--     (`[IW1C]`), & WIENER-ALGEBRA `p < 1/5` THRESHOLD (`[IW1B]`)
-- ============================================================================

private theorem barrier_six_max_poly_gt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    1 < max (3 * r / (1 + r ^ 2 + r ^ 4)) (3 * (1 + r ^ 5) / ((1 + r) * (1 + r ^ 2 + r ^ 4))) := by
  have h1r_pos : 0 < 1 + r := by linarith
  have h1r24_pos : 0 < 1 + r ^ 2 + r ^ 4 := by positivity
  by_cases hr_half : 1 / 2 ≤ r
  · refine lt_max_of_lt_left ?_
    rw [one_lt_div h1r24_pos]
    have hfac : 3 * r - (1 + r ^ 2 + r ^ 4) = (1 - r) * (r ^ 3 + r ^ 2 + 2 * r - 1) := by ring
    have hr2 : (1 / 4 : ℝ) ≤ r ^ 2 := by nlinarith
    have hr3 : (1 / 8 : ℝ) ≤ r ^ 3 := by nlinarith
    have hpos : 0 < (1 - r) * (r ^ 3 + r ^ 2 + 2 * r - 1) := mul_pos (by linarith) (by linarith)
    linarith
  · push Not at hr_half
    refine lt_max_of_lt_right ?_
    rw [one_lt_div (mul_pos h1r_pos h1r24_pos)]
    have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
    have hr3 : r ^ 3 ≤ 1 / 8 := by nlinarith
    have hr4 : r ^ 4 ≤ 1 / 16 := by nlinarith
    have hr5 : 0 ≤ r ^ 5 := pow_nonneg hr0.le 5
    have hexp : 3 * (1 + r ^ 5) - (1 + r) * (1 + r ^ 2 + r ^ 4) =
        2 - r - r ^ 2 - r ^ 3 - r ^ 4 + 2 * r ^ 5 := by ring
    linarith

/-- **BARRIER #6 EXACT LEVEL-`2` FORMULA & UNIVERSAL `> 1` FLOOR (`[IW1A]`, `∀ p ∈ (0, 1)`)**:
For EVERY `p ∈ (0, 1)` (with `r = 1 - p`), the exact `m = 2` Syracuse density values satisfy:
1. `((2 - p) / 3) * (9 * syrMeasureP p 2 2) = 3 * r / (1 + r^2 + r^4)` (strictly `> 1` for ALL `p ∈ (0, 1/2]`),
2. `((2 - p) / 3) * (9 * syrMeasureP p 2 8) = 3 * (1 + r^5) / ((1 + r) * (1 + r^2 + r^4))`
   (strictly `> 1` for ALL `p ∈ [1/2, 1)`, exact `11 / 7` at `p = 1/2`!),
3. **`1 < ((2 - p) / 3) * max (9 * syrMeasureP p 2 2) (9 * syrMeasureP p 2 8)` STRICTLY FOR EVERY `p ∈ (0, 1)`**! -/
theorem barrier_six_zero_mean_three_fiber_linf_gt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let r : ℝ := 1 - p
    ((2 - p) / 3) * (9 * syrMeasureP p 2 2) = 3 * r / (1 + r ^ 2 + r ^ 4) ∧
    ((2 - p) / 3) * (9 * syrMeasureP p 2 8) = 3 * (1 + r ^ 5) / ((1 + r) * (1 + r ^ 2 + r ^ 4)) ∧
    1 < ((2 - p) / 3) * max (9 * syrMeasureP p 2 2) (9 * syrMeasureP p 2 8) := by
  intro r
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h1r_pos : 0 < 1 + r := by linarith
  have h2p_eq : 2 - p = 1 + r := by dsimp only [r]; ring
  have h1r24_pos : 0 < 1 + r ^ 2 + r ^ 4 := by positivity
  -- Step 1: Exact level-1 values syrMeasureP p 1 0 = 0, syrMeasureP p 1 1 = r / (1 + r), syrMeasureP p 1 2 = 1 / (1 + r)!
  have hm1_0 : syrMeasureP p 1 0 = 0 := syrMeasureP_mod3_zero_eq_zero p 0 0 (by decide)
  have hm1_1 : syrMeasureP p 1 1 = r / (1 + r) := by
    have h1 := syrMeasureP_step_eq hp0 hp1 0 (1 : ZMod (3 ^ 1))
    have h2 := syrMeasureP_step_eq hp0 hp1 0 (2 : ZMod (3 ^ 1))
    have h0 : syrMeasureP p 0 0 = 1 := rfl
    have h21 : (2 : ZMod (3 ^ 1)) * 1 = 2 := by decide
    have h22 : (2 : ZMod (3 ^ 1)) * 2 = 1 := by decide
    rw [h21] at h1; rw [h22] at h2
    have hv2 : (2 : ZMod (3 ^ 1)).val = 2 := by decide
    have hv1 : (1 : ZMod (3 ^ 1)).val = 1 := by decide
    rw [hv2] at h1; rw [hv1] at h2
    have h1' : syrMeasureP p 1 1 = r * syrMeasureP p 1 2 := by
      dsimp only [r]; norm_num at h1; linarith
    have h2' : syrMeasureP p 1 2 = r * syrMeasureP p 1 1 + p := by
      dsimp only [r]
      have hcond : 1 % 3 = 1 := by decide
      simp only [hcond, ↓reduceIte] at h2
      have hz0 : ((1 / 3 : ℕ) : ZMod (3 ^ 0)) = 0 := Subsingleton.elim (α := ZMod 1) _ _
      rw [hz0, h0] at h2; linarith
    have hmul : (1 + r) * syrMeasureP p 1 1 = r := by
      have hp_eq : p = 1 - r := by dsimp only [r]; ring
      nlinarith
    exact (eq_div_iff h1r_pos.ne').mpr (by linarith)
  have hm1_2 : syrMeasureP p 1 2 = 1 / (1 + r) := by
    have h1 := syrMeasureP_step_eq hp0 hp1 0 (1 : ZMod (3 ^ 1))
    have h21 : (2 : ZMod (3 ^ 1)) * 1 = 2 := by decide
    have hv2 : (2 : ZMod (3 ^ 1)).val = 2 := by decide
    rw [h21, hv2] at h1
    have h1' : syrMeasureP p 1 1 = r * syrMeasureP p 1 2 := by
      dsimp only [r]; norm_num at h1; linarith
    rw [hm1_1] at h1'
    have hmul : r = r * ((1 + r) * syrMeasureP p 1 2) := by
      have := (div_eq_iff h1r_pos.ne').mp h1'
      linarith
    have h1eq : (1 + r) * syrMeasureP p 1 2 = 1 := by
      have : r * ((1 + r) * syrMeasureP p 1 2 - 1) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hr0.ne']
    exact (eq_div_iff h1r_pos.ne').mpr (by linarith)
  -- Step 2: 6 equations on the unit cycle (2 → 4 → 8 → 7 → 5 → 1 → 2) in ZMod 9!
  have heq_m2 : ∀ x : ZMod (3 ^ 2),
      syrMeasureP p 2 x = r * syrMeasureP p 2 (2 * x) +
        p * if ((2 : ZMod (3 ^ 2)) * x).val % 3 = 1 then
          syrMeasureP p 1 ((((2 : ZMod (3 ^ 2)) * x).val / 3 : ℕ) : ZMod (3 ^ 1)) else 0 :=
    fun x => syrMeasureP_step_eq hp0 hp1 1 x
  have e2 : syrMeasureP p 2 2 = r * syrMeasureP p 2 4 + p * syrMeasureP p 1 1 := by
    have h := heq_m2 2
    have h2x : (2 : ZMod (3 ^ 2)) * 2 = 4 := by decide
    have hv : (4 : ZMod (3 ^ 2)).val = 4 := by decide
    rw [h2x, hv] at h
    have hc : 4 % 3 = 1 := by decide
    have hd : ((4 / 3 : ℕ) : ZMod (3 ^ 1)) = 1 := by decide
    simp only [hc, ↓reduceIte, hd] at h; exact h
  have e4 : syrMeasureP p 2 4 = r * syrMeasureP p 2 8 := by
    have h := heq_m2 4
    have h2x : (2 : ZMod (3 ^ 2)) * 4 = 8 := by decide
    have hv : (8 : ZMod (3 ^ 2)).val = 8 := by decide
    rw [h2x, hv] at h; norm_num at h; exact h
  have e8 : syrMeasureP p 2 8 = r * syrMeasureP p 2 7 + p * syrMeasureP p 1 2 := by
    have h := heq_m2 8
    have h2x : (2 : ZMod (3 ^ 2)) * 8 = 7 := by decide
    have hv : (7 : ZMod (3 ^ 2)).val = 7 := by decide
    rw [h2x, hv] at h
    have hc : 7 % 3 = 1 := by decide
    have hd : ((7 / 3 : ℕ) : ZMod (3 ^ 1)) = 2 := by decide
    simp only [hc, ↓reduceIte, hd] at h; exact h
  have e7 : syrMeasureP p 2 7 = r * syrMeasureP p 2 5 := by
    have h := heq_m2 7
    have h2x : (2 : ZMod (3 ^ 2)) * 7 = 5 := by decide
    have hv : (5 : ZMod (3 ^ 2)).val = 5 := by decide
    rw [h2x, hv] at h; norm_num at h; exact h
  have e5 : syrMeasureP p 2 5 = r * syrMeasureP p 2 1 := by
    have h := heq_m2 5
    have h2x : (2 : ZMod (3 ^ 2)) * 5 = 1 := by decide
    have hv : (1 : ZMod (3 ^ 2)).val = 1 := by decide
    rw [h2x, hv] at h
    have hc : 1 % 3 = 1 := by decide
    have hd : ((1 / 3 : ℕ) : ZMod (3 ^ 1)) = 0 := by decide
    simp only [hc, ↓reduceIte, hd, hm1_0, mul_zero, add_zero] at h; exact h
  have e1 : syrMeasureP p 2 1 = r * syrMeasureP p 2 2 := by
    have h := heq_m2 1
    have h2x : (2 : ZMod (3 ^ 2)) * 1 = 2 := by decide
    have hv : (2 : ZMod (3 ^ 2)).val = 2 := by decide
    rw [h2x, hv] at h; norm_num at h; exact h
  -- Eliminate to solve for syrMeasureP p 2 2 and syrMeasureP p 2 8!
  have h1mr6_pos : 0 < 1 - r ^ 6 := by
    have : r ^ 6 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
    linarith
  have hfac6 : 1 - r ^ 6 = p * (1 + r) * (1 + r ^ 2 + r ^ 4) := by dsimp only [r]; ring
  have hsolve2 : (1 - r ^ 6) * syrMeasureP p 2 2 = p * (syrMeasureP p 1 1 + r ^ 2 * syrMeasureP p 1 2) := by
    linear_combination e2 + r * e4 + r ^ 2 * e8 + r ^ 3 * e7 + r ^ 4 * e5 + r ^ 5 * e1
  have hsolve8 : (1 - r ^ 6) * syrMeasureP p 2 8 = p * (syrMeasureP p 1 2 + r ^ 4 * syrMeasureP p 1 1) := by
    linear_combination e8 + r * e7 + r ^ 2 * e5 + r ^ 3 * e1 + r ^ 4 * e2 + r ^ 5 * e4
  have hval2 : ((2 - p) / 3) * (9 * syrMeasureP p 2 2) = 3 * r / (1 + r ^ 2 + r ^ 4) := by
    rw [hm1_1, hm1_2, hfac6] at hsolve2
    rw [h2p_eq]
    have hrhs2 : r / (1 + r) + r ^ 2 * (1 / (1 + r)) = r := by
      field_simp [h1r_pos.ne']
    rw [hrhs2] at hsolve2
    have hsim : (1 + r) * (1 + r ^ 2 + r ^ 4) * syrMeasureP p 2 2 = r := by
      have : p * ((1 + r) * (1 + r ^ 2 + r ^ 4) * syrMeasureP p 2 2) = p * r := by linarith
      exact mul_left_cancel₀ hp0.ne' this
    have hlhs : (1 + r) / 3 * (9 * syrMeasureP p 2 2) = 3 * (1 + r) * syrMeasureP p 2 2 := by ring
    rw [hlhs, eq_div_iff h1r24_pos.ne']
    linarith
  have hval8 : ((2 - p) / 3) * (9 * syrMeasureP p 2 8) =
      3 * (1 + r ^ 5) / ((1 + r) * (1 + r ^ 2 + r ^ 4)) := by
    rw [hm1_1, hm1_2, hfac6] at hsolve8
    rw [h2p_eq]
    have hrhs8 : 1 / (1 + r) + r ^ 4 * (r / (1 + r)) = (1 + r ^ 5) / (1 + r) := by
      field_simp [h1r_pos.ne']
    rw [hrhs8] at hsolve8
    have hsim : (1 + r) ^ 2 * (1 + r ^ 2 + r ^ 4) * syrMeasureP p 2 8 = 1 + r ^ 5 := by
      have h1 : p * ((1 + r) * (1 + r ^ 2 + r ^ 4) * syrMeasureP p 2 8) = p * ((1 + r ^ 5) / (1 + r)) := by
        linarith
      have h2 := mul_left_cancel₀ hp0.ne' h1
      have h3 := (eq_div_iff h1r_pos.ne').mp h2
      linarith
    have hlhs : (1 + r) / 3 * (9 * syrMeasureP p 2 8) = 3 * (1 + r) * syrMeasureP p 2 8 := by ring
    rw [hlhs, eq_div_iff (mul_pos h1r_pos h1r24_pos).ne']
    linarith
  refine ⟨hval2, hval8, ?_⟩
  rw [mul_max_of_nonneg _ _ (by linarith), hval2, hval8]
  exact barrier_six_max_poly_gt_one hr0 hr1

/-- `p`-parametric Syracuse characteristic function `syrCharFunP p m ξ = dft3 m (syrMeasureP p m) ξ`. -/
noncomputable def syrCharFunP (p : ℝ) (m : ℕ) (ξ : ZMod (3 ^ m)) : ℂ :=
  dft3 m (fun x => (syrMeasureP p m x : ℂ)) ξ

/-- `p`-parametric primitive shell Fourier vector `F_m^{(p)}(t) = syrCharFunP p (m + 1) (twoPowMod m t)`. -/
noncomputable def shellCharVecP (p : ℝ) (m : ℕ) (t : ZMod (2 * 3 ^ m)) : ℂ :=
  syrCharFunP p (m + 1) (twoPowMod m t)

/-- Joint `k`-step commutator Cauchy–Schwarz kernel energy `E_{n, k, p}(s)` (`[IW1C]`):
`∑_{t : ZMod (2·3^n)} ‖(A_{n+k-1}^{(p)} ⋯ A_n^{(p)} δ_t)(s)‖^2`. -/
noncomputable def jointKernelEnergy (p : ℝ) (n k : ℕ) (s : ZMod (2 * 3 ^ (n + k))) : ℝ :=
  ∑ t : ZMod (2 * 3 ^ n), ‖shellOpPIter p n k (fun u => if u = t then (1 : ℂ) else 0) s‖ ^ 2

/-- Exact operator evolution `shellCharVecP p (n + 1) = shellOpP p n (shellCharVecP p n)` (`∀ p ∈ (0, 1)`). -/
theorem shellCharVecP_succ_eq_shellOpP {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    shellCharVecP p (n + 1) = shellOpP p n (shellCharVecP p n) := by
  refine shellOpP_eq_unique hp0 hp1 n (shellCharVecP p n) (shellCharVecP p (n + 1)) fun t => ?_
  conv_lhs => unfold shellCharVecP syrCharFunP dft3
  have h2t : twoPowMod (n + 1) (t + 1) = (2 : ZMod (3 ^ (n + 2))) * twoPowMod (n + 1) t := by
    rw [twoPowMod_add]
    have h1 : twoPowMod (n + 1) 1 = 2 := by
      have hc : (1 : ZMod (2 * 3 ^ (n + 1))) = ((1 : ℕ) : ZMod (2 * 3 ^ (n + 1))) := by simp
      rw [hc, twoPowMod_natCast, pow_one]
    rw [h1, mul_comm]
  rw [h2t]
  -- Expand syrMeasureP p (n + 2) x via syrMeasureP_step_eq!
  have hstep_sum :
      ∑ x : ZMod (3 ^ (n + 2)), (syrMeasureP p (n + 2) x : ℂ) * e3 (n + 2) (2 * twoPowMod (n + 1) t * x) =
      ((1 - p : ℝ) : ℂ) *
        ∑ x : ZMod (3 ^ (n + 2)), (syrMeasureP p (n + 2) (2 * x) : ℂ) * e3 (n + 2) (2 * twoPowMod (n + 1) t * x) +
      (p : ℂ) *
        ∑ x : ZMod (3 ^ (n + 2)),
          ((if ((2 : ZMod (3 ^ (n + 2))) * x).val % 3 = 1 then
              syrMeasureP p (n + 1) ((((2 : ZMod (3 ^ (n + 2))) * x).val / 3 : ℕ) : ZMod (3 ^ (n + 1)))
            else 0 : ℝ) : ℂ) * e3 (n + 2) (2 * twoPowMod (n + 1) t * x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [syrMeasureP_step_eq hp0 hp1 (n + 1) x]
    push_cast; ring
  rw [hstep_sum]
  let eMul2 : ZMod (3 ^ (n + 2)) ≃ ZMod (3 ^ (n + 2)) :=
    { toFun := fun x => 2 * x
      invFun := fun x => inv2ModThreePow (n + 2) * x
      left_inv := fun x => by
        dsimp only; rw [← mul_assoc, mul_comm (inv2ModThreePow (n + 2)) 2, two_mul_inv2ModThreePow, one_mul]
      right_inv := fun x => by
        dsimp only; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul] }
  have hterm1 :
      ∑ x : ZMod (3 ^ (n + 2)), (syrMeasureP p (n + 2) (2 * x) : ℂ) * e3 (n + 2) (2 * twoPowMod (n + 1) t * x) =
        ∑ y : ZMod (3 ^ (n + 2)), (syrMeasureP p (n + 2) y : ℂ) * e3 (n + 2) (twoPowMod (n + 1) t * y) := by
    refine Fintype.sum_equiv eMul2 _ _ fun x => ?_
    have he : eMul2 x = 2 * x := rfl
    rw [he]; congr 2; ring
  have hterm2 :
      ∑ x : ZMod (3 ^ (n + 2)),
          ((if ((2 : ZMod (3 ^ (n + 2))) * x).val % 3 = 1 then
              syrMeasureP p (n + 1) ((((2 : ZMod (3 ^ (n + 2))) * x).val / 3 : ℕ) : ZMod (3 ^ (n + 1)))
            else 0 : ℝ) : ℂ) * e3 (n + 2) (2 * twoPowMod (n + 1) t * x) =
        shellLift n (shellCharVecP p n) t := by
    have hre :
        ∑ x : ZMod (3 ^ (n + 2)),
            ((if ((2 : ZMod (3 ^ (n + 2))) * x).val % 3 = 1 then
                syrMeasureP p (n + 1) ((((2 : ZMod (3 ^ (n + 2))) * x).val / 3 : ℕ) : ZMod (3 ^ (n + 1)))
              else 0 : ℝ) : ℂ) * e3 (n + 2) (2 * twoPowMod (n + 1) t * x) =
          ∑ y : ZMod (3 ^ (n + 2)),
            ((if y.val % 3 = 1 then
                syrMeasureP p (n + 1) ((y.val / 3 : ℕ) : ZMod (3 ^ (n + 1)))
              else 0 : ℝ) : ℂ) * e3 (n + 2) (twoPowMod (n + 1) t * y) := by
      refine Fintype.sum_equiv eMul2 _ _ fun x => ?_
      have he : eMul2 x = 2 * x := rfl
      rw [he]; congr 2; ring
    rw [hre]
    have hfilt :
        ∑ y : ZMod (3 ^ (n + 2)),
            ((if y.val % 3 = 1 then
                syrMeasureP p (n + 1) ((y.val / 3 : ℕ) : ZMod (3 ^ (n + 1)))
              else 0 : ℝ) : ℂ) * e3 (n + 2) (twoPowMod (n + 1) t * y) =
          ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 2)))).filter (fun y => y.val % 3 = 1),
            (syrMeasureP p (n + 1) ((y.val / 3 : ℕ) : ZMod (3 ^ (n + 1))) : ℂ) *
              e3 (n + 2) (twoPowMod (n + 1) t * y) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    rw [hfilt]
    unfold shellLift shellCharVecP syrCharFunP dft3
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun (z : ZMod (3 ^ (n + 1))) _ =>
        (3 : ZMod (3 ^ (n + 2))) * (z.val : ZMod (3 ^ (n + 2))) + 1) ?_ ?_ ?_ ?_).symm
    · intro z _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : 3 * z.val + 1 < 3 ^ (n + 2) := by
        have h := z.val_lt; have h3p : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1); omega
      have hc : (3 : ZMod (3 ^ (n + 2))) * (z.val : ZMod (3 ^ (n + 2))) + 1 =
          ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (n + 2))) := by push_cast; ring
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
    · intro z₁ _ z₂ _ h
      have hval : ∀ z : ZMod (3 ^ (n + 1)),
          ((3 : ZMod (3 ^ (n + 2))) * (z.val : ZMod (3 ^ (n + 2))) + 1).val = 3 * z.val + 1 := by
        intro z
        have hlt : 3 * z.val + 1 < 3 ^ (n + 2) := by
          have h := z.val_lt; have h3p : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1); omega
        have hc : (3 : ZMod (3 ^ (n + 2))) * (z.val : ZMod (3 ^ (n + 2))) + 1 =
            ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (n + 2))) := by push_cast; ring
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hv := congrArg ZMod.val h
      rw [hval z₁, hval z₂] at hv
      exact ZMod.val_injective (3 ^ (n + 1)) (by omega)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hlt : y.val / 3 < 3 ^ (n + 1) := by
        have h := y.val_lt; have h3p : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1); omega
      refine ⟨((y.val / 3 : ℕ) : ZMod (3 ^ (n + 1))), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hd : 3 * (y.val / 3) + 1 = y.val := by omega
      have hc : ((3 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ (n + 2))) = y := by
        rw [hd, ZMod.natCast_zmod_val]
      simpa using hc
    · intro z _
      have hlt : 3 * z.val + 1 < 3 ^ (n + 2) := by
        have h := z.val_lt; have h3p : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1); omega
      have hc : (3 : ZMod (3 ^ (n + 2))) * (z.val : ZMod (3 ^ (n + 2))) + 1 =
          ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (n + 2))) := by push_cast; ring
      have hdiv : ((3 : ZMod (3 ^ (n + 2))) * (z.val : ZMod (3 ^ (n + 2))) + 1).val / 3 = z.val := by
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
      rw [hdiv, ZMod.natCast_zmod_val]
      have he : e3 (n + 2) (twoPowMod (n + 1) t * (3 * (z.val : ZMod (3 ^ (n + 2))) + 1)) =
          e3 (n + 2) (twoPowMod (n + 1) t) * e3 (n + 1) (twoPowMod n (projShell n t) * z) := by
        rw [mul_add, mul_one, e3_add, mul_comm (e3 (n + 2) (twoPowMod (n + 1) t))]
        congr 1
        rw [show twoPowMod (n + 1) t * (3 * (z.val : ZMod (3 ^ (n + 2)))) =
            3 * (twoPowMod (n + 1) t * (z.val : ZMod (3 ^ (n + 2)))) by ring, e3_three_mul, map_mul]
        congr 1
        have hp1 : projThree (n + 1) (twoPowMod (n + 1) t) = twoPowMod n (projShell n t) := by
          have hproj : projShell n t = (t.val : ZMod (2 * 3 ^ n)) := by
            unfold projShell; conv_lhs => rw [← ZMod.natCast_zmod_val t]; rw [map_natCast]
          rw [hproj, twoPowMod_natCast]
          unfold projThree twoPowMod
          rw [map_pow, map_ofNat]
        have hp2 : projThree (n + 1) (z.val : ZMod (3 ^ (n + 2))) = z := by
          unfold projThree; rw [map_natCast, ZMod.natCast_zmod_val]
        rw [hp1, hp2]
      rw [he]; ring
  rw [hterm1, hterm2]; ring

theorem shellCharVecP_eq_shellOpPIter {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n k : ℕ) :
    shellCharVecP p (n + k) = shellOpPIter p n k (shellCharVecP p n) := by
  induction k with
  | zero => simp [shellOpPIter]
  | succ k ih =>
      unfold shellOpPIter
      rw [← ih, ← shellCharVecP_succ_eq_shellOpP hp0 hp1 (n + k)]
      rfl

/-- Exact `L^2` Parseval identity `∑ t, ‖shellCharVecP p n t‖^2 = shellL2P p n` (`∀ p ∈ (0, 1), n : ℕ`). -/
theorem shellCharVecP_l2_eq_shellL2P {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    ∑ t : ZMod (2 * 3 ^ n), ‖shellCharVecP p n t‖ ^ 2 = shellL2P p n := by
  unfold shellL2P syrL2P
  have hP : ∀ k : ℕ, ((3 ^ k : ℕ) : ℝ) * ∑ x : ZMod (3 ^ k), (syrMeasureP p k x) ^ 2 =
      ∑ ξ : ZMod (3 ^ k), ‖syrCharFunP p k ξ‖ ^ 2 := by
    intro k
    have h := (dft3_plancherel k (fun x => (syrMeasureP p k x : ℂ))).symm
    refine Eq.trans ?_ h
    congr 1
    refine Finset.sum_congr rfl fun x _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hP (n + 1), hP n]
  let S0 := (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun ξ => ξ.val % 3 = 0)
  let Sp := (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun ξ => ξ.val % 3 ≠ 0)
  have hpart : (Finset.univ : Finset (ZMod (3 ^ (n + 1)))) = S0 ∪ Sp := by
    ext ξ; simp only [S0, Sp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    exact em _
  have hdisj : Disjoint S0 Sp := by
    rw [Finset.disjoint_left]; intro ξ h0 hp
    simp only [S0, Sp, Finset.mem_filter] at h0 hp; exact hp.2 h0.2
  -- Show syrCharFunP p (n+1) (3 * η) = syrCharFunP p n η from syrMeasureP_marginal!
  have h3mul : ∀ η : ZMod (3 ^ n),
      syrCharFunP p (n + 1) ((3 : ZMod (3 ^ (n + 1))) * (η.val : ZMod (3 ^ (n + 1)))) =
        syrCharFunP p n η := by
    intro η
    unfold syrCharFunP dft3
    let eSplit : ZMod (3 ^ n) × Fin 3 ≃ ZMod (3 ^ (n + 1)) :=
      { toFun := fun yc => ((yc.1.val + yc.2.val * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))
        invFun := fun x => (((x.val % 3 ^ n : ℕ) : ZMod (3 ^ n)),
          ⟨x.val / 3 ^ n, by
            have h := x.val_lt; have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
            exact Nat.div_lt_of_lt_mul (by linarith)⟩)
        left_inv := fun ⟨y, c⟩ => by
          have hlt : y.val + c.val * 3 ^ n < 3 ^ (n + 1) := by
            have h1 := y.val_lt; have h2 := c.isLt
            have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; nlinarith
          apply Prod.ext
          · apply ZMod.val_injective; dsimp only
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.val_lt, Nat.mod_eq_of_lt y.val_lt]
          · apply Fin.ext; dsimp only
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ (by positivity),
              Nat.div_eq_of_lt y.val_lt, zero_add]
        right_inv := fun x => by
          dsimp only
          have hmod_lt : x.val % 3 ^ n < 3 ^ n := Nat.mod_lt _ (by positivity)
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmod_lt]
          have hd : x.val % 3 ^ n + x.val / 3 ^ n * 3 ^ n = x.val := by
            linarith [Nat.div_add_mod x.val (3 ^ n)]
          rw [hd, ZMod.natCast_zmod_val] }
    rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    have he_c : ∀ c : Fin 3,
        e3 (n + 1) (3 * (η.val : ZMod (3 ^ (n + 1))) * eSplit (y, c)) = e3 n (η * y) := by
      intro c
      rw [show 3 * (η.val : ZMod (3 ^ (n + 1))) * eSplit (y, c) =
          3 * ((η.val : ZMod (3 ^ (n + 1))) * eSplit (y, c)) by ring, e3_three_mul, map_mul]
      congr 1
      have hp1 : projThree n (η.val : ZMod (3 ^ (n + 1))) = η := by
        unfold projThree; rw [map_natCast, ZMod.natCast_zmod_val]
      have hp2 : projThree n (eSplit (y, c)) = y := by
        dsimp only [eSplit, Equiv.coe_fn_mk]; unfold projThree
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self (3 ^ n), mul_zero, add_zero,
          ZMod.natCast_zmod_val]
      rw [hp1, hp2]
    simp_rw [he_c, ← Finset.sum_mul]
    congr 1
    dsimp only [eSplit, Equiv.coe_fn_mk]
    rw [← Complex.ofReal_sum, syrMeasureP_marginal hp0 hp1 n y]
  have hS0 : ∑ ξ ∈ S0, ‖syrCharFunP p (n + 1) ξ‖ ^ 2 = ∑ η : ZMod (3 ^ n), ‖syrCharFunP p n η‖ ^ 2 := by
    refine (Finset.sum_bij (fun (η : ZMod (3 ^ n)) _ =>
        (3 : ZMod (3 ^ (n + 1))) * (η.val : ZMod (3 ^ (n + 1)))) ?_ ?_ ?_ ?_).symm
    · intro η _
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : 3 * η.val < 3 ^ (n + 1) := by
        have h := η.val_lt; have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; omega
      have hc : (3 : ZMod (3 ^ (n + 1))) * (η.val : ZMod (3 ^ (n + 1))) =
          ((3 * η.val : ℕ) : ZMod (3 ^ (n + 1))) := by push_cast; rfl
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
    · intro η₁ _ η₂ _ h
      have hval : ∀ η : ZMod (3 ^ n),
          ((3 : ZMod (3 ^ (n + 1))) * (η.val : ZMod (3 ^ (n + 1)))).val = 3 * η.val := by
        intro η
        have hlt : 3 * η.val < 3 ^ (n + 1) := by
          have h := η.val_lt; have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; omega
        have hc : (3 : ZMod (3 ^ (n + 1))) * (η.val : ZMod (3 ^ (n + 1))) =
            ((3 * η.val : ℕ) : ZMod (3 ^ (n + 1))) := by push_cast; rfl
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hv := congrArg ZMod.val h
      rw [hval η₁, hval η₂] at hv
      exact ZMod.val_injective (3 ^ n) (by omega)
    · intro ξ hξ
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hξ
      have hlt : ξ.val / 3 < 3 ^ n := by
        have h := ξ.val_lt; have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; omega
      refine ⟨((ξ.val / 3 : ℕ) : ZMod (3 ^ n)), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hd : 3 * (ξ.val / 3) = ξ.val := by omega
      have hc : ((3 * (ξ.val / 3) : ℕ) : ZMod (3 ^ (n + 1))) = ξ := by rw [hd, ZMod.natCast_zmod_val]
      simpa using hc
    · intro η _; rw [h3mul η]
  have hSp : ∑ ξ ∈ Sp, ‖syrCharFunP p (n + 1) ξ‖ ^ 2 = ∑ t : ZMod (2 * 3 ^ n), ‖shellCharVecP p n t‖ ^ 2 := by
    refine (Finset.sum_bij (fun (t : ZMod (2 * 3 ^ n)) _ => twoPowMod n t) ?_ ?_ ?_ ?_).symm
    · intro t _
      simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and]
      unfold twoPowMod
      have h3dvd : 3 ∣ 3 ^ (n + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
      have hc : (2 : ZMod (3 ^ (n + 1))) ^ t.val = ((2 ^ t.val : ℕ) : ZMod (3 ^ (n + 1))) := by push_cast; rfl
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
      induction t.val with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod]; omega
    · intro t₁ _ t₂ _ h; exact twoPowMod_injective n h
    · intro ξ hξ
      simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hξ
      have hsub : Finset.image (twoPowMod n) Finset.univ ⊆ Sp := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
        simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and]
        unfold twoPowMod
        have h3dvd : 3 ∣ 3 ^ (n + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
        have hc : (2 : ZMod (3 ^ (n + 1))) ^ t.val = ((2 ^ t.val : ℕ) : ZMod (3 ^ (n + 1))) := by push_cast; rfl
        rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
        induction t.val with
        | zero => decide
        | succ k ih => rw [pow_succ, Nat.mul_mod]; omega
      have hcard_im : (Finset.image (twoPowMod n) Finset.univ).card = 2 * 3 ^ n := by
        rw [Finset.card_image_of_injective _ (twoPowMod_injective n), Finset.card_univ, ZMod.card]
      have hcard_S0 : S0.card = 3 ^ n := by
        have hbij : S0 = Finset.image (fun (j : ZMod (3 ^ n)) =>
            (3 : ZMod (3 ^ (n + 1))) * (j.val : ZMod (3 ^ (n + 1)))) Finset.univ := by
          ext y
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hy
            have hlt : y.val / 3 < 3 ^ n := by
              have h := y.val_lt; have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; omega
            refine ⟨((y.val / 3 : ℕ) : ZMod (3 ^ n)), ?_⟩
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
            have hd : 3 * (y.val / 3) = y.val := by omega
            have hc : ((3 * (y.val / 3) : ℕ) : ZMod (3 ^ (n + 1))) = y := by rw [hd, ZMod.natCast_zmod_val]
            simpa using hc
          · rintro ⟨j, rfl⟩
            have hlt : 3 * j.val < 3 ^ (n + 1) := by
              have h := j.val_lt; have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; omega
            have hc : (3 : ZMod (3 ^ (n + 1))) * (j.val : ZMod (3 ^ (n + 1))) =
                ((3 * j.val : ℕ) : ZMod (3 ^ (n + 1))) := by push_cast; rfl
            rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_univ, ZMod.card]
        · intro j₁ j₂ h
          have hval : ∀ j : ZMod (3 ^ n),
              ((3 : ZMod (3 ^ (n + 1))) * (j.val : ZMod (3 ^ (n + 1)))).val = 3 * j.val := by
            intro j
            have hlt : 3 * j.val < 3 ^ (n + 1) := by
              have h := j.val_lt; have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; omega
            have hc : (3 : ZMod (3 ^ (n + 1))) * (j.val : ZMod (3 ^ (n + 1))) =
                ((3 * j.val : ℕ) : ZMod (3 ^ (n + 1))) := by push_cast; rfl
            rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          have hv := congrArg ZMod.val h
          rw [hval j₁, hval j₂] at hv
          exact ZMod.val_injective (3 ^ n) (by omega)
      have hcard_Sp : Sp.card = 2 * 3 ^ n := by
        have htot : S0.card + Sp.card = 3 ^ (n + 1) := by
          rw [← Finset.card_union_of_disjoint hdisj, ← hpart, Finset.card_univ, ZMod.card]
        have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; omega
      have heq : Finset.image (twoPowMod n) Finset.univ = Sp :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard_im, hcard_Sp])
      have hmem : ξ ∈ Finset.image (twoPowMod n) Finset.univ := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ⟩
      rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
      exact ⟨t, Finset.mem_univ t, ht⟩
    · intro _ _; rfl
  conv_rhs => rw [hpart, Finset.sum_union hdisj, hS0, hSp]
  ring

private theorem shellOpPIter_linear_comb {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n k : ℕ)
    (f : ZMod (2 * 3 ^ n) → ℂ) (s : ZMod (2 * 3 ^ (n + k))) :
    shellOpPIter p n k f s =
      ∑ t : ZMod (2 * 3 ^ n), f t * shellOpPIter p n k (fun u => if u = t then (1 : ℂ) else 0) s := by
  have h1step : ∀ (m : ℕ) (ι : Type) [Fintype ι] (c : ι → ℂ) (g : ι → ZMod (2 * 3 ^ m) → ℂ)
      (y : ZMod (2 * 3 ^ (m + 1))),
      shellOpP p m (fun u => ∑ i : ι, c i * g i u) y =
        ∑ i : ι, c i * shellOpP p m (g i) y := by
    intro m ι _ c g y
    rw [shellOpP_eq_conv hp0 hp1 m _ y]
    simp_rw [shellOpP_eq_conv hp0 hp1 m _ y]
    have hlhs :
        ∑ u ∈ Finset.range (2 * 3 ^ (m + 1)),
            (((1 - p) ^ u : ℝ) : ℂ) *
              shellLift m (fun z => ∑ i : ι, c i * g i z)
                (y - ((u + 1 : ℕ) : ZMod (2 * 3 ^ (m + 1)))) =
          ∑ i : ι, c i *
            ∑ u ∈ Finset.range (2 * 3 ^ (m + 1)),
              (((1 - p) ^ u : ℝ) : ℂ) *
                shellLift m (g i) (y - ((u + 1 : ℕ) : ZMod (2 * 3 ^ (m + 1)))) := by
      have hpt : ∀ u : ℕ,
          (((1 - p) ^ u : ℝ) : ℂ) *
              shellLift m (fun z => ∑ i : ι, c i * g i z)
                (y - ((u + 1 : ℕ) : ZMod (2 * 3 ^ (m + 1)))) =
            ∑ i : ι, c i *
              ((((1 - p) ^ u : ℝ) : ℂ) *
                shellLift m (g i) (y - ((u + 1 : ℕ) : ZMod (2 * 3 ^ (m + 1))))) := by
        intro u; unfold shellLift; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hpt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [hlhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  induction k with
  | zero =>
      let s' : ZMod (2 * 3 ^ n) := s
      change f s' = ∑ t : ZMod (2 * 3 ^ n), f t * (if s' = t then (1 : ℂ) else 0)
      symm
      rw [Finset.sum_eq_single s']
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  | succ k ih =>
      unfold shellOpPIter
      have hfn : shellOpPIter p n k f =
          fun u => ∑ t : ZMod (2 * 3 ^ n), f t * shellOpPIter p n k (fun z => if z = t then 1 else 0) u :=
        funext ih
      rw [hfn]
      exact h1step (n + k) (ZMod (2 * 3 ^ n)) f (fun t => shellOpPIter p n k (fun z => if z = t then 1 else 0)) s

/-- **EXACT JOINT `k`-STEP COMMUTATOR CAUCHY–SCHWARZ LAW (`[IW1C]`, `∀ p ∈ (0, 1), ∀ n, k : ℕ`)**:
1. For EVERY vector `f : ZMod (2 · 3^n) → ℂ` and EVERY `s : ZMod (2 · 3^(n+k))`:
   `‖shellOpPIter p n k f s‖^2 ≤ (∑ t, ‖f t‖^2) · jointKernelEnergy p n k s`,
2. Exact `k = 1` formula:
   `jointKernelEnergy p n 1 s = (p / (2 - p)) · (1 - (1 - p)^(2 · (2 · 3^n))) / (1 + (1 - p)^(2 · 3^n) + (1 - p)^(2 · (2 · 3^n))) < p / (2 - p)`!
3. Direct application to `syrCharFunP p (n + k + 1)`:
   `‖syrCharFunP p (n + k + 1) (twoPowMod (n + k) s)‖^2 ≤ shellL2P p n · jointKernelEnergy p n k s`
   (and `≤ syrL2P p (n + 1) · jointKernelEnergy p n k s`), specializing at `k = 1` to
   `‖syrCharFunP p (n + 2) (twoPowMod (n + 1) s)‖^2 ≤ (p / (2 - p)) · shellL2P p n`! -/
theorem shellOpPIter_joint_commutator_cauchy_schwarz_and_k1_exact {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ (n k : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ) (s : ZMod (2 * 3 ^ (n + k))),
      ‖shellOpPIter p n k f s‖ ^ 2 ≤
        (∑ t : ZMod (2 * 3 ^ n), ‖f t‖ ^ 2) * jointKernelEnergy p n k s) ∧
    (∀ (n : ℕ) (s : ZMod (2 * 3 ^ (n + 1))),
      jointKernelEnergy p n 1 s =
        (p / (2 - p)) *
          ((1 - (1 - p) ^ (2 * (2 * 3 ^ n))) /
            (1 + (1 - p) ^ (2 * 3 ^ n) + (1 - p) ^ (2 * (2 * 3 ^ n)))) ∧
      jointKernelEnergy p n 1 s < p / (2 - p)) ∧
    (∀ (n k : ℕ) (s : ZMod (2 * 3 ^ (n + k))),
      ‖syrCharFunP p (n + k + 1) (twoPowMod (n + k) s)‖ ^ 2 ≤
        shellL2P p n * jointKernelEnergy p n k s) := by
  have hcs : ∀ (n k : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ) (s : ZMod (2 * 3 ^ (n + k))),
      ‖shellOpPIter p n k f s‖ ^ 2 ≤
        (∑ t : ZMod (2 * 3 ^ n), ‖f t‖ ^ 2) * jointKernelEnergy p n k s := by
    intro n k f s
    rw [shellOpPIter_linear_comb hp0 hp1 n k f s]
    have htri : ‖∑ t : ZMod (2 * 3 ^ n), f t * shellOpPIter p n k (fun u => if u = t then 1 else 0) s‖ ≤
        ∑ t : ZMod (2 * 3 ^ n), ‖f t‖ * ‖shellOpPIter p n k (fun u => if u = t then 1 else 0) s‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      rw [norm_mul]
    have hsq : ‖∑ t : ZMod (2 * 3 ^ n), f t * shellOpPIter p n k (fun u => if u = t then 1 else 0) s‖ ^ 2 ≤
        (∑ t : ZMod (2 * 3 ^ n), ‖f t‖ * ‖shellOpPIter p n k (fun u => if u = t then 1 else 0) s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
  have hk1 : ∀ (n : ℕ) (s : ZMod (2 * 3 ^ (n + 1))),
      jointKernelEnergy p n 1 s =
        (p / (2 - p)) *
          ((1 - (1 - p) ^ (2 * (2 * 3 ^ n))) /
            (1 + (1 - p) ^ (2 * 3 ^ n) + (1 - p) ^ (2 * (2 * 3 ^ n)))) ∧
      jointKernelEnergy p n 1 s < p / (2 - p) := by
    intro n s
    let L0 := 2 * 3 ^ n
    let r : ℝ := 1 - p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have h2p_pos : 0 < 2 - p := by linarith
    have hden_pos : 0 < 1 + r ^ L0 + r ^ (2 * L0) := by positivity
    have hval : jointKernelEnergy p n 1 s =
        (p / (2 - p)) * ((1 - r ^ (2 * L0)) / (1 + r ^ L0 + r ^ (2 * L0))) := by
      unfold jointKernelEnergy
      have hterm : ∀ t : ZMod L0,
          ‖shellOpPIter p n 1 (fun u => if u = t then 1 else 0) s‖ ^ 2 =
            p ^ 2 * r ^ (2 * (projShell n s - t - 1 : ZMod L0).val) / (1 + r ^ L0 + r ^ (2 * L0)) := fun t =>
        shellOpP_delta_norm_sq hp0 hp1 n t s
      simp_rw [hterm]
      -- Reindex t ↦ projShell n s - t - 1 (bijection on ZMod L0)!
      let eIdx : ZMod L0 ≃ ZMod L0 :=
        { toFun := fun t => projShell n s - t - 1
          invFun := fun u => projShell n s - u - 1
          left_inv := fun t => by dsimp only; ring
          right_inv := fun u => by dsimp only; ring }
      have hreidx : ∑ t : ZMod L0, p ^ 2 * r ^ (2 * (projShell n s - t - 1 : ZMod L0).val) / (1 + r ^ L0 + r ^ (2 * L0)) =
          ∑ u : ZMod L0, p ^ 2 * r ^ (2 * u.val) / (1 + r ^ L0 + r ^ (2 * L0)) :=
        Fintype.sum_equiv eIdx _ _ fun _ => rfl
      rw [hreidx]
      have hsum_range : ∑ u : ZMod L0, p ^ 2 * r ^ (2 * u.val) / (1 + r ^ L0 + r ^ (2 * L0)) =
          (p ^ 2 / (1 + r ^ L0 + r ^ (2 * L0))) * ∑ k ∈ Finset.range L0, (r ^ 2) ^ k := by
        have hbij : ∑ u : ZMod L0, p ^ 2 * r ^ (2 * u.val) / (1 + r ^ L0 + r ^ (2 * L0)) =
            ∑ k ∈ Finset.range L0, p ^ 2 * r ^ (2 * k) / (1 + r ^ L0 + r ^ (2 * L0)) := by
          refine (Finset.sum_bij (fun (k : ℕ) _ => (k : ZMod L0)) ?_ ?_ ?_ ?_).symm
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ hk₁ k₂ hk₂ h
            rw [Finset.mem_range] at hk₁ hk₂
            have hv := congrArg ZMod.val h
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk₁, ZMod.val_natCast, Nat.mod_eq_of_lt hk₂] at hv
            exact hv
          · intro u _
            exact ⟨u.val, Finset.mem_range.mpr u.val_lt, ZMod.natCast_zmod_val u⟩
          · intro k hk
            rw [Finset.mem_range] at hk
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
        rw [hbij, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [pow_mul]; ring
      rw [hsum_range]
      have hr2_ne : r ^ 2 ≠ 1 := by
        have hlt : r ^ 2 < 1 := by nlinarith
        linarith
      rw [geom_sum_eq hr2_ne, ← pow_mul]
      have h1mr2 : r ^ 2 - 1 = -(p * (2 - p)) := by dsimp only [r]; ring
      have hne1 : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2_ne
      field_simp [hne1, h2p_pos.ne', hden_pos.ne']
      linarith [h1mr2]
    refine ⟨hval, ?_⟩
    rw [hval]
    have hfrac_lt1 : (1 - r ^ (2 * L0)) / (1 + r ^ L0 + r ^ (2 * L0)) < 1 := by
      rw [div_lt_one hden_pos]
      have h1 : 0 < r ^ L0 := pow_pos hr0 L0
      have h2 : 0 < r ^ (2 * L0) := pow_pos hr0 (2 * L0)
      linarith
    calc (p / (2 - p)) * ((1 - r ^ (2 * L0)) / (1 + r ^ L0 + r ^ (2 * L0)))
        < (p / (2 - p)) * 1 := mul_lt_mul_of_pos_left hfrac_lt1 (div_pos hp0 h2p_pos)
      _ = p / (2 - p) := mul_one _
  refine ⟨hcs, hk1, fun n k s => ?_⟩
  have h1 := hcs n k (shellCharVecP p n) s
  rw [← shellCharVecP_eq_shellOpPIter hp0 hp1 n k, shellCharVecP_l2_eq_shellL2P hp0 hp1 n] at h1
  exact h1

/-- **EXACT WIENER-ALGEBRA `p < 1 / 5` THRESHOLD & CONDITIONAL `ℓ^1` EXPONENTIAL DECAY (`[IW1B]`)**:
1. For EVERY `p ∈ (0, 1)`, `3 * apCriticalityLambda 3 p < 1 ↔ p < 1 / 5`,
2. For EVERY `p ∈ (0, 1)` and `n : ℕ`, by Cauchy–Schwarz on `2 · 3^n` primitive frequencies:
   `(∑ t : ZMod (2 * 3^n), ‖shellCharVecP p n t‖) ^ 2 ≤ 2 * (3^n : ℝ) * shellL2P p n`,
3. If `p < 1 / 5` and `∀ n, shellL2P p n ≤ C * (apCriticalityLambda 3 p) ^ n`, then
   `(∑ t, ‖shellCharVecP p n t‖) ^ 2 ≤ 2 * C * (3 * apCriticalityLambda 3 p) ^ n → 0` exponentially! -/
theorem wiener_algebra_threshold_and_l1_cauchy_schwarz {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (3 * apCriticalityLambda 3 p < 1 ↔ p < 1 / 5) ∧
    (∀ n : ℕ,
      (∑ t : ZMod (2 * 3 ^ n), ‖shellCharVecP p n t‖) ^ 2 ≤
        2 * ((3 ^ n : ℕ) : ℝ) * shellL2P p n) ∧
    (p < 1 / 5 → ∀ C : ℝ, (∀ n : ℕ, shellL2P p n ≤ C * (apCriticalityLambda 3 p) ^ n) →
      (∀ n : ℕ,
        (∑ t : ZMod (2 * 3 ^ n), ‖shellCharVecP p n t‖) ^ 2 ≤
          2 * C * (3 * apCriticalityLambda 3 p) ^ n) ∧
      Tendsto (fun n : ℕ => 2 * C * (3 * apCriticalityLambda 3 p) ^ n) atTop (nhds 0)) := by
  have h2p_pos : 0 < 2 - p := by linarith
  have hiff : 3 * apCriticalityLambda 3 p < 1 ↔ p < 1 / 5 := by
    unfold apCriticalityLambda
    rw [show (3 : ℝ) * (3 * p / (2 - p)) = 9 * p / (2 - p) by ring, div_lt_one h2p_pos]
    constructor <;> intro h <;> linarith
  have hcs : ∀ n : ℕ,
      (∑ t : ZMod (2 * 3 ^ n), ‖shellCharVecP p n t‖) ^ 2 ≤
        2 * ((3 ^ n : ℕ) : ℝ) * shellL2P p n := by
    intro n
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (2 * 3 ^ n)))
      (fun _ => (1 : ℝ)) (fun t => ‖shellCharVecP p n t‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one] at h1
    rw [shellCharVecP_l2_eq_shellL2P hp0 hp1 n] at h1
    simpa [Nat.cast_mul] using h1
  refine ⟨hiff, hcs, fun hp5 C hC => ?_⟩
  have hlam_nn : 0 ≤ apCriticalityLambda 3 p := by
    unfold apCriticalityLambda; positivity
  have h3lam_lt1 : 3 * apCriticalityLambda 3 p < 1 := hiff.mpr hp5
  have h3lam_nn : 0 ≤ 3 * apCriticalityLambda 3 p := by linarith
  refine ⟨fun n => ?_, ?_⟩
  · have h1 := hcs n
    have h2 := hC n
    have hmul : 2 * ((3 ^ n : ℕ) : ℝ) * shellL2P p n ≤
        2 * ((3 ^ n : ℕ) : ℝ) * (C * (apCriticalityLambda 3 p) ^ n) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have heq : 2 * ((3 ^ n : ℕ) : ℝ) * (C * (apCriticalityLambda 3 p) ^ n) =
        2 * C * (3 * apCriticalityLambda 3 p) ^ n := by
      rw [mul_pow]; push_cast; ring
    linarith
  · have hpow0 : Tendsto (fun n : ℕ => (3 * apCriticalityLambda 3 p) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h3lam_nn h3lam_lt1
    simpa using hpow0.const_mul (2 * C)

-- ============================================================================
-- §5. MASTER CAPSTONE — PHASE 25 PILLAR 1 WAVE 4
-- ============================================================================

/-- **PHASE 25 PILLAR 1 WAVE 4 MASTER CAPSTONE**:
Unifies unconditionally across ALL odd `a ≥ 3`, ALL `k, m, n : ℕ`, ALL `p ∈ (0, 1)`, and ALL `γ > 0`:
1. **`[IV1A]` Universal `ℤ`-Commutator Chasm & `ℚ`-Injectivity**: 100% `ℚ`-injectivity + ZERO integer
   same-slope commutators (`Δ(v, v') ∉ ℤ`) for `TRUE` (`V ≥ 1`), vs universal `k = 3` integer commutator
   `(a + 1)/2^j ∈ ℤ_{>0}` & Mersenne `L = 3` `ℚ`-collisions for `SHIFT` (`V ≥ 0`),
2. **`[IV1B]` Exact Real-Space Zero-Mean `3`-Fiber Identity & Poisson Dual** for BOTH `V ≥ 1` & `V ≥ 0`,
3. **`[IV1C]` Universal Singular-Weight Blowup Barrier**: `‖W_{n+1}^{(γ)} A_n^{(p)} (W_n^{(γ)})^{-1}‖_2^2 ≥ (p^2/3) · (3^(n+1))^{2γ}`,
4. **`[IW1A–C]` Barrier #6 (`((2-p)/3) · max(h_2(2), h_2(8)) > 1` ∀ `p ∈ (0, 1)`), Exact Joint `k`-Step
   Commutator Cauchy–Schwarz Law (`‖syrCharFunP‖^2 ≤ shellL2P · jointKernelEnergy`), & Wiener `p < 1/5` Threshold**! -/
theorem wall_one_integer_commutator_chasm_real_space_fiber_singular_barrier_and_joint_law_master :
    -- (1) [IV1A] Universal Z-commutator chasm & Q-injectivity (TRUE vs SHIFT)
    ((∀ {a k : ℕ}, Odd a → ∀ {v v' : Fin k → ℕ}, (∀ i, 1 ≤ v i) → (∀ i, 1 ≤ v' i) →
        genWordRat a v = genWordRat a v' → v = v') ∧
      (∀ {a k : ℕ}, Odd a → ∀ {v v' : Fin k → ℕ}, (∀ i, 1 ≤ v i) → (∀ i, 1 ≤ v' i) →
        v ≠ v' → genTotalSum v = genTotalSum v' → ∀ n : ℤ, genWordRat a v - genWordRat a v' ≠ (n : ℚ)) ∧
      (∀ (a j : ℕ), Odd a → 1 ≤ j → 2 ^ j ∣ (a + 1) →
        genWordRat a ![1, 0, j - 1] - genWordRat a ![0, 0, j] = (((a + 1) / 2 ^ j : ℕ) : ℚ))) ∧
    -- (2) [IV1B] Exact real-space zero-mean 3-fiber identity (TRUE & SHIFT)
    (∀ m : ℕ,
      HasSum
        (fun k : ℕ =>
          2 * (1 / 4 : ℝ) ^ (k + 1) *
            (((3 ^ (m + 1) : ℕ) : ℝ) *
              ∑ x : ZMod (3 ^ (m + 1)),
                fiberOsc m (syrMeasureP (1 / 2) (m + 1)) x *
                fiberOsc m (syrMeasureP (1 / 2) (m + 1)) (affFour m (k + 1) x)))
        (shellL2P (1 / 2) (m + 1) - shellL2P (1 / 2) m)) ∧
    -- (3) [IV1C] Universal singular-weight blowup barrier (∀ p ∈ (0,1), γ > 0, n)
    (∀ {p γ : ℝ}, 0 < p → p < 1 → 0 < γ → ∀ n : ℕ,
      ∃ v : ZMod (2 * 3 ^ n) → ℂ,
        (∑ t : ZMod (2 * 3 ^ n), ‖v t‖ ^ 2 = 1) ∧
        (p ^ 2 / 3) * (((3 ^ (n + 1) : ℕ) : ℝ) ^ (2 * γ)) ≤
          ∑ s : ZMod (2 * 3 ^ (n + 1)),
            ‖(singWeight γ (n + 1) s : ℂ) *
              shellOpP p n (fun t => ((singWeight γ n t)⁻¹ : ℂ) * v t) s‖ ^ 2) ∧
    -- (4) [IW1A-C] Barrier #6 + Joint k-step commutator Cauchy-Schwarz + Wiener p < 1/5 threshold
    ((∀ {p : ℝ}, 0 < p → p < 1 →
        1 < ((2 - p) / 3) * max (9 * syrMeasureP p 2 2) (9 * syrMeasureP p 2 8)) ∧
      (∀ {p : ℝ}, 0 < p → p < 1 → ∀ (n k : ℕ) (s : ZMod (2 * 3 ^ (n + k))),
        ‖syrCharFunP p (n + k + 1) (twoPowMod (n + k) s)‖ ^ 2 ≤
          shellL2P p n * jointKernelEnergy p n k s) ∧
      (∀ {p : ℝ}, 0 < p → p < 1 → (3 * apCriticalityLambda 3 p < 1 ↔ p < 1 / 5))) :=
  ⟨⟨fun {_ _} ha {_ _} hv hv' h => true_genWordRat_injective ha hv hv' h,
    fun {_ _} ha {_ _} hv hv' hne hs => (true_same_slope_diff_not_int ha hv hv' hne hs).2.1,
    fun a j ha hj hd => (shift_universal_integer_commutator_and_mersenne_collision.1 a j ha hj hd).2.2.1⟩,
   fun m => (shellL2_diff_eq_realSpace_fiberOsc_tsum m).1,
   fun hp0 hp1 hγ n => singular_weight_operator_norm_blowup hp0 hp1 hγ n,
   ⟨fun hp0 hp1 => (barrier_six_zero_mean_three_fiber_linf_gt_one hp0 hp1).2.2,
    fun hp0 hp1 n k s => (shellOpPIter_joint_commutator_cauchy_schwarz_and_k1_exact hp0 hp1).2.2 n k s,
    fun hp0 hp1 => (wiener_algebra_threshold_and_l1_cauchy_schwarz hp0 hp1).1⟩⟩

end WallOneIntegerCommutatorChasmRealSpaceFiberSingularBarrierAndJointLaw
end
