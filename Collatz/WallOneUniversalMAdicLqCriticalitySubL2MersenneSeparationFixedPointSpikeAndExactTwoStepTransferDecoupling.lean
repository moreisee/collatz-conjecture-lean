module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Collatz.LogDensity
public import Collatz.WallOneTFourParsevalEquivalenceUniversalMersenneShiftBlowupAndJacobian
public import Collatz.WallOneThreeAdicStationaryPhaseClosedFormTwoStepSemigroupCubicAiryGaussAndUniversalPhaseDiagram

@[expose] public section

/-!
# Phase 25 Pillar 1 Wave 17 — Universal `m`-Adic `L^q` Criticality at `q = 2` (`[KK1A]`), Universal All-Mersenne Sub-`L^2` `TRUE < 1 < SHIFT` Separation (`[KL1A]` + `[KM1B]`), Exact Fixed-Point Spike & Unconditional `L^q` Blowup on Tao's Actual `syrMeasure` (`[KK1B]`), & Exact Jacobi Parity / Diagonal Parseval / `v_min`-Independent `2`-Step Column Energy Decoupling (`Barrier #20`)

Pure deep Wall-1 `m`-adic / `3`-adic `L^q` criticality, `2`-adic collision phase separation,
exact `L^∞` spike localization directly on Tao's `syrMeasure`, and exact `3`-adic shell
transfer operator algebra (100% standalone on `HEAD`, ZERO prime tables, ZERO `4ℤ` ladders):

1. **§1 (`[KK1A]`) Universal `m`-Adic `L^q` Criticality at `q = 2` (Strict Convexity Proof, `∀` Real `m > 1`)**:
   - Proves `universal_madic_lq_criticality_strict_convexity_at_q_two`:
     At critical `p_2(m) = 2 / (m + 1)`, the single-step `L^q` multiplier
     `lamLqMAdic m p q = m^(q - 1) * p^q / (1 - (1 - p)^q)` equals `1` at `q ∈ {1, 2}`,
     is **strictly `< 1` for EVERY `q ∈ (1, 2)`**, and is **strictly `> 1` for EVERY `q > 2`**
     and every `q ∈ (0, 1)`, via a clean `2`-line strict convexity proof on
     `F_m(q) = (1/m)(2m/(m+1))^q + ((m-1)/(m+1))^q`!
   - Proves the exact `q = 2` transition `lamLqMAdic m p 2 = m * p / (2 - p)` and exact
     Collatz `m = 3, p = 1/2` values `1, 1, 9/7, 9/5` at `q = 1, 2, 3, 4`.

2. **§2 (`[KL1A]` + `[KM1B]`) Universal All-Mersenne & Collision-Driven Sub-`L^2` (`q < 2`) `TRUE < 1 < SHIFT` Separation**:
   - Defines the exact finite-horizon unreduced box-`L^q` functional `boxLqTrunc m v_min L V p q`.
   - Proves `universal_all_mersenne_and_collision_sub_l2_true_lt_one_lt_shift_separation`:
     * For **EVERY odd `m ≥ 3`**, `v_min ≥ 1`, `L ≥ 1`, `V ≥ 1`, `q ∈ (1, 2)`:
       `2`-adic injectivity yields the uniform contraction
       `boxLqTrunc m v_min L V (2/(m+1)) q < lamLqMAdic m (2/(m+1)) q ^ L < 1`!
     * For **EVERY odd `m ≥ 3`** having an `L = 4` `SHIFT` collision `(A, B)` with `1 ≤ B < A`
       and `m * (m + 1) = 2^A - 2^B`, there exist `V_0 : ℕ` and `q_0 ∈ (1, 2)` such that for
       **ALL `V ≥ V_0`**, **ALL `q ∈ [q_0, 2)`**, and **ALL `v_min ≥ 1`**:
       `boxLqTrunc m v_min 4 V (2/(m+1)) q < lamLqMAdic m (2/(m+1)) q ^ 4 < 1 < boxLqTrunc m 0 4 V (2/(m+1)) q`!
     * Immediate unconditional corollaries for **ALL Mersenne `m = 2^k - 1` (`∀ k ≥ 2`)** AND
       **non-Mersenne `m = 5`**!

3. **§3 (`[KK1B]`) Exact `L^∞` Fixed-Point Spike Localization & Unconditional `L^q` Blowup on Tao's Actual `syrMeasure`**:
   - Proves `exact_fixed_point_spike_localization_and_tao_syrMeasure_lq_blowup`:
     * **Unconditionally on Tao's actual `syrMeasure` (`Collatz.LogDensity`)**:
       `∀ m, (3 : ℝ)^m * syrMeasure m (-1) ≥ (3/2)^m` (strict `>` for `m ≥ 1`), and for **EVERY**
       `q > log 3 / log (3/2)`, `((3^m : ℝ)⁻¹) * ∑ u, (3^m * syrMeasure m u)^q ≥ ((3/2)^q / 3)^m → +∞`
       (including `(9/8)^m → +∞` at `q = 3`)!
     * **Universal ALL-`v_min` fixed-point spike** `uStar3 v_min N = (2^{v_min} - 3)⁻¹`: recovers
       `SHIFT = -1/2`, `TRUE = -1`, `V ≥ 2 = +1`, obeys `(2^{v_min} * uStar3 v_min (N+1)).val = 3 * (uStar3 v_min N).val + 1`,
       and drives `h_N(u_*) ≥ (3 p)^N` and exponential `L^q` blowup for all `q > log 3 / log (3 p)`!
     * **Universal `m`-adic spike threshold**: `∀ m > 1`, `log m / log (2m / (m + 1)) > 2` and
       `(2m / (m + 1))^q / m > 1 ↔ q > log m / log (2m / (m + 1))`.

4. **§4 (`Barrier #20` + `[KF1]`++) Exact Jacobi Parity, Diagonal Parseval Shell-Ratio Identity, & `v_min`-Independent `2`-Step Column Energy Decoupling**:
   - Directly on `HEAD`'s `jacobiHadamardKernel b` and `tFourParsevalKernel`, proves
     `exact_jacobi_parity_diagonal_parseval_and_vmin_independent_two_step_column_decoupling`:
     * Exact zero-leakage (`3 ∣ k ∧ 3 ∤ r → J_b(k, r) = 0`),
     * Exact half-period parity (`3 ∤ k ∧ 3 ∤ r → J_b(k, r + 3^{b+1}) = ± J_b(k, r)` by `k ≡ ± r (mod 3)`),
     * Exact column orthogonality & Poisson diagonalization `T_b^* T_b = diag(W_b(p, r))` (100% independent of `v_min`!),
     * Exact Parseval shell-ratio identity `‖T_b v‖_2^2 = ∑_r W_b(p, r) ‖v_r‖^2` for EVERY `v : HR_b → ℂ`,
     * Exact `k ↔ -k` parallelogram pairing `‖T_b(k, r)‖^2 + ‖T_b(-k, r)‖^2 = W_b(p, r) / 3^{b+1}`,
     * Exact even-weight decoupling, exact `2`-step column energy decoupling
       `∑_{k_2} ‖(T_{b+1} T_b)(k_2, r)‖^2 = W_b(p, r) * meanPoissonShell3W17 (b + 1) p` (100% independent of `v_min`!),
       and exact `2`-step Frobenius energy law `‖T_{b+1} T_b‖_F^2 = |HR_b| * W̄_b * W̄_{b+1}`!
-/

namespace WallOneUniversalMAdicLqCriticalitySubL2MersenneSeparationFixedPointSpikeAndExactTwoStepTransferDecoupling

open scoped BigOperators
open Filter Topology
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder
open WallOneTFourParsevalEquivalenceUniversalMersenneShiftBlowupAndJacobian
open WallOneThreeAdicStationaryPhaseClosedFormTwoStepSemigroupCubicAiryGaussAndUniversalPhaseDiagram

-- ============================================================================
-- §1. `[KK1A]` UNIVERSAL `m`-ADIC `L^q` CRITICALITY AT `q = 2`
--     (2-LINE STRICT CONVEXITY PROOF FOR ALL REAL `m > 1`)
-- ============================================================================

/-- Single-step `m`-adic `L^q` transfer multiplier `Λ_{m, q}(p) = m^(q - 1) * p^q / (1 - (1 - p)^q)`. -/
noncomputable def lamLqMAdic (m p q : ℝ) : ℝ :=
  m ^ (q - 1) * p ^ q / (1 - (1 - p) ^ q)

private theorem rpow_strictConvexOn_univ_w17 {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) :
    StrictConvexOn ℝ Set.univ (fun q : ℝ => a ^ q) := by
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv => ?_⟩
  have hlog_ne : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha0 ha1
  have hne : Real.log a * x ≠ Real.log a * y := fun h => hxy (mul_left_cancel₀ hlog_ne h)
  have hconv := strictConvexOn_exp.2 (Set.mem_univ (Real.log a * x)) (Set.mem_univ (Real.log a * y))
    hne hu hv huv
  simp only [smul_eq_mul] at hconv ⊢
  rw [Real.rpow_def_of_pos ha0, Real.rpow_def_of_pos ha0, Real.rpow_def_of_pos ha0]
  have hlin : Real.log a * (u * x + v * y) = u * (Real.log a * x) + v * (Real.log a * y) := by ring
  rw [hlin]
  exact hconv

private theorem lamLq_dual_sum_strictConvex_w17 {m : ℝ} (hm : 1 < m) :
    StrictConvexOn ℝ Set.univ
      (fun q : ℝ => m⁻¹ * (2 * m / (m + 1)) ^ q + ((m - 1) / (m + 1)) ^ q) := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m + 1 := by linarith
  have ha0 : 0 < 2 * m / (m + 1) := by positivity
  have ha_gt1 : 1 < 2 * m / (m + 1) := by rw [one_lt_div hm1]; linarith
  have hb0 : 0 < (m - 1) / (m + 1) := div_pos (by linarith) hm1
  have hb_lt1 : (m - 1) / (m + 1) < 1 := by rw [div_lt_one hm1]; linarith
  have hca : StrictConvexOn ℝ Set.univ (fun q : ℝ => (2 * m / (m + 1)) ^ q) :=
    rpow_strictConvexOn_univ_w17 ha0 ha_gt1.ne'
  have hcb : StrictConvexOn ℝ Set.univ (fun q : ℝ => ((m - 1) / (m + 1)) ^ q) :=
    rpow_strictConvexOn_univ_w17 hb0 hb_lt1.ne
  refine ⟨convex_univ, fun x hx y hy hxy u v hu hv huv => ?_⟩
  have h1 := hca.2 hx hy hxy hu hv huv
  have h2 := hcb.2 hx hy hxy hu hv huv
  simp only [smul_eq_mul] at h1 h2 ⊢
  have hinv_pos : 0 < m⁻¹ := inv_pos.mpr hm0
  nlinarith

/-- **UNIVERSAL `m`-ADIC `L^q` CRITICALITY AT `q = 2` (`[KK1A]`)**:
For EVERY real `m > 1` at the exact `L^2`-critical parameter `p_2(m) = 2 / (m + 1)`:
1. `lamLqMAdic m p_2 1 = 1` and `lamLqMAdic m p_2 2 = 1`;
2. **Sub-`L^2` Contraction (`∀ q ∈ (1, 2)`)**: `lamLqMAdic m p_2 q < 1`;
3. **Super-`L^2` Expansion (`∀ q > 2`)**: `lamLqMAdic m p_2 q > 1`;
4. **Sub-`L^1` Expansion (`∀ q ∈ (0, 1)`)**: `lamLqMAdic m p_2 q > 1`;
5. **Exact `q = 2` Phase Transition (`∀ m > 1, ∀ p ∈ (0, 1)`)**:
   `lamLqMAdic m p 2 = m * p / (2 - p)`, which is `< 1 ↔ p < 2 / (m + 1)`, `= 1 ↔ p = 2 / (m + 1)`,
   and `> 1 ↔ p > 2 / (m + 1)`;
6. **Exact Collatz `m = 3, p = 1/2` Evaluations**: `1, 1, 9/7, 9/5` at `q = 1, 2, 3, 4`! -/
theorem universal_madic_lq_criticality_strict_convexity_at_q_two :
    (∀ (m : ℝ), 1 < m →
      let p2 : ℝ := 2 / (m + 1)
      lamLqMAdic m p2 1 = 1 ∧
      lamLqMAdic m p2 2 = 1 ∧
      (∀ q : ℝ, 1 < q → q < 2 → lamLqMAdic m p2 q < 1) ∧
      (∀ q : ℝ, 2 < q → 1 < lamLqMAdic m p2 q) ∧
      (∀ q : ℝ, 0 < q → q < 1 → 1 < lamLqMAdic m p2 q)) ∧
    (∀ (m p : ℝ), 1 < m → 0 < p → p < 1 →
      lamLqMAdic m p 2 = m * p / (2 - p) ∧
      (lamLqMAdic m p 2 < 1 ↔ p < 2 / (m + 1)) ∧
      (lamLqMAdic m p 2 = 1 ↔ p = 2 / (m + 1)) ∧
      (1 < lamLqMAdic m p 2 ↔ 2 / (m + 1) < p)) ∧
    (lamLqMAdic 3 (1 / 2) 1 = 1 ∧ lamLqMAdic 3 (1 / 2) 2 = 1 ∧
     lamLqMAdic 3 (1 / 2) 3 = 9 / 7 ∧ lamLqMAdic 3 (1 / 2) 4 = 9 / 5) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm p2
    have hm0 : 0 < m := by linarith
    have hm1 : 0 < m + 1 := by linarith
    have hp2_pos : 0 < p2 := div_pos (by norm_num) hm1
    have h1mp2 : 1 - p2 = (m - 1) / (m + 1) := by dsimp only [p2]; field_simp [hm1.ne']; ring
    have hq2_pos : 0 < 1 - p2 := by rw [h1mp2]; exact div_pos (by linarith) hm1
    have hq2_lt1 : 1 - p2 < 1 := by linarith
    have hmp2 : m * p2 = 2 * m / (m + 1) := by dsimp only [p2]; ring
    let F : ℝ → ℝ := fun q => m⁻¹ * (2 * m / (m + 1)) ^ q + ((m - 1) / (m + 1)) ^ q
    have hF_conv : StrictConvexOn ℝ Set.univ F := lamLq_dual_sum_strictConvex_w17 hm
    have hF1 : F 1 = 1 := by
      dsimp only [F]; rw [Real.rpow_one, Real.rpow_one]; field_simp [hm0.ne', hm1.ne']; ring
    have hF2 : F 2 = 1 := by
      dsimp only [F]; rw [Real.rpow_two, Real.rpow_two]; field_simp [hm0.ne', hm1.ne']; ring
    have hnum_eq : ∀ q : ℝ, m ^ (q - 1) * p2 ^ q = m⁻¹ * (2 * m / (m + 1)) ^ q := fun q => by
      rw [← hmp2, Real.mul_rpow hm0.le hp2_pos.le, Real.rpow_sub hm0, Real.rpow_one]; ring
    have hden_pos : ∀ q : ℝ, 0 < q → 0 < 1 - (1 - p2) ^ q := fun q hq =>
      sub_pos.mpr (Real.rpow_lt_one hq2_pos.le hq2_lt1 hq)
    have hF_eq : ∀ q : ℝ, F q = m ^ (q - 1) * p2 ^ q + (1 - p2) ^ q := fun q => by
      dsimp only [F]; rw [hnum_eq q, h1mp2]
    have hlam1 : lamLqMAdic m p2 1 = 1 := by
      unfold lamLqMAdic
      have hd := hden_pos 1 (by norm_num)
      rw [div_eq_one_iff_eq hd.ne']
      have := hF_eq 1; rw [hF1] at this; linarith
    have hlam2 : lamLqMAdic m p2 2 = 1 := by
      unfold lamLqMAdic
      have hd := hden_pos 2 (by norm_num)
      rw [div_eq_one_iff_eq hd.ne']
      have := hF_eq 2; rw [hF2] at this; linarith
    refine ⟨hlam1, hlam2, ?_, ?_, ?_⟩
    · -- q ∈ (1, 2) ⇒ F(q) < 1 ⇒ lamLqMAdic < 1!
      intro q hq1 hq2
      have hlt : F q < 1 := by
        have h := hF_conv.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (2 : ℝ)) (by norm_num)
          (show 0 < 2 - q by linarith) (show 0 < q - 1 by linarith) (by ring)
        simp only [smul_eq_mul, hF1, hF2] at h
        have harg : (2 - q) * 1 + (q - 1) * 2 = q := by ring
        rw [harg] at h; linarith
      unfold lamLqMAdic
      have hd := hden_pos q (by linarith)
      rw [div_lt_one hd, hF_eq q] at *; linarith
    · -- q > 2 ⇒ F(q) > 1 ⇒ lamLqMAdic > 1!
      intro q hq2
      have hgt : 1 < F q := by
        have hq1_pos : 0 < q - 1 := by linarith
        have h := hF_conv.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ q) (by linarith)
          (div_pos (by linarith : 0 < q - 2) hq1_pos)
          (div_pos (by norm_num : (0 : ℝ) < 1) hq1_pos)
          (by field_simp [hq1_pos.ne']; ring)
        simp only [smul_eq_mul, hF1] at h
        have harg : (q - 2) / (q - 1) * 1 + 1 / (q - 1) * q = 2 := by field_simp [hq1_pos.ne']; ring
        rw [harg, hF2] at h
        have hmul := mul_lt_mul_of_pos_left h hq1_pos
        have hR : (q - 1) * ((q - 2) / (q - 1) * 1 + 1 / (q - 1) * F q) = (q - 2) + F q := by
          field_simp [hq1_pos.ne']
        linarith
      unfold lamLqMAdic
      have hd := hden_pos q (by linarith)
      rw [one_lt_div hd, hF_eq q] at *; linarith
    · -- q ∈ (0, 1) ⇒ F(q) > 1 ⇒ lamLqMAdic > 1!
      intro q hq0 hq1
      have hgt : 1 < F q := by
        have h2mq_pos : 0 < 2 - q := by linarith
        have h := hF_conv.2 (Set.mem_univ q) (Set.mem_univ (2 : ℝ)) (by linarith)
          (div_pos (by norm_num : (0 : ℝ) < 1) h2mq_pos)
          (div_pos (by linarith : 0 < 1 - q) h2mq_pos)
          (by field_simp [h2mq_pos.ne']; ring)
        simp only [smul_eq_mul, hF2] at h
        have harg : 1 / (2 - q) * q + (1 - q) / (2 - q) * 2 = 1 := by field_simp [h2mq_pos.ne']; ring
        rw [harg, hF1] at h
        have hmul := mul_lt_mul_of_pos_left h h2mq_pos
        have hR : (2 - q) * (1 / (2 - q) * F q + (1 - q) / (2 - q) * 1) = F q + (1 - q) := by
          field_simp [h2mq_pos.ne']
        linarith
      unfold lamLqMAdic
      have hd := hden_pos q hq0
      rw [one_lt_div hd, hF_eq q] at *; linarith
  · -- Exact q = 2 transition!
    intro m p hm hp0 hp1
    have h2mp : 0 < 2 - p := by linarith
    have hm1 : 0 < m + 1 := by linarith
    have hq2 : lamLqMAdic m p 2 = m * p / (2 - p) := by
      unfold lamLqMAdic
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, Real.rpow_two]
      have hfac : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
      rw [hfac]; field_simp [hp0.ne', h2mp.ne']
    rw [hq2]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [div_lt_one h2mp, lt_div_iff₀ hm1]; constructor <;> intro h <;> linarith
    · rw [div_eq_one_iff_eq h2mp.ne', eq_div_iff hm1.ne']; constructor <;> intro h <;> linarith
    · rw [one_lt_div h2mp, div_lt_iff₀ hm1]; constructor <;> intro h <;> linarith
  · -- Concrete Collatz m = 3, p = 1/2 evaluations at q = 1, 2, 3, 4!
    have hnat : ∀ n : ℕ, lamLqMAdic 3 (1 / 2) (n : ℝ) =
        (3 : ℝ) ^ ((n : ℝ) - 1) * (1 / 2 : ℝ) ^ n / (1 - (1 / 2 : ℝ) ^ n) := fun n => by
      unfold lamLqMAdic; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.rpow_natCast]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hnat 1; norm_num at h; exact h
    · have h := hnat 2; norm_num at h; exact h
    · have h := hnat 3; norm_num at h; exact h
    · have h := hnat 4; norm_num at h; exact h

-- ============================================================================
-- §2. `[KL1A]` + `[KM1B]` UNIVERSAL ALL-MERSENNE & COLLISION-DRIVEN SUB-`L^2`
--     (`q < 2`) `TRUE < 1 < SHIFT` PHASE SEPARATION AT `p_2(m) = 2 / (m + 1)`
-- ============================================================================

/-- Shifted valuation `v_i = v_min + t_i` at index `i` of a truncated tuple `t : Fin L → Fin V`. -/
def syrTupleVal (v_min L V : ℕ) (t : Fin L → Fin V) (i : Fin L) : ℕ :=
  v_min + (t i).val

/-- Prefix valuation sum `S_{< i}(t) = ∑_{j < i} (v_min + t_j)`. -/
def syrTuplePrefix (v_min L V : ℕ) (t : Fin L → Fin V) (i : Fin L) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < i.val), syrTupleVal v_min L V t j

/-- Exact unreduced `m`-adic affine numerator `W(t) = ∑_{i < L} m^(L - 1 - i) · 2^(S_{< i}(t))`. -/
def syrTupleNum (m v_min L V : ℕ) (t : Fin L → Fin V) : ℕ :=
  ∑ i : Fin L, m ^ (L - 1 - i.val) * 2 ^ syrTuplePrefix v_min L V t i

/-- Unreduced `(W, S)` collision key of a valuation tuple `t : Fin L → Fin V`. -/
def syrTupleKey (m v_min L V : ℕ) (t : Fin L → Fin V) : ℕ × ℕ :=
  (syrTupleNum m v_min L V t, ∑ i : Fin L, syrTupleVal v_min L V t i)

/-- Exact geometric probability weight `wt(t) = ∏_{i < L} p (1 - p)^(t_i)` of `t : Fin L → Fin V`. -/
noncomputable def syrTupleWt (L V : ℕ) (p : ℝ) (t : Fin L → Fin V) : ℝ :=
  ∏ i : Fin L, p * (1 - p) ^ (t i).val

/-- Exact finite-horizon truncated box-`L^q` functional:
`BoxL_q(m, v_min, L, V, p) = m^(L (q - 1)) * ∑_{κ ∈ Im(key)} (∑_{t : key(t) = κ} wt(t))^q`. -/
noncomputable def boxLqTrunc (m v_min L V : ℕ) (p q : ℝ) : ℝ :=
  (m : ℝ) ^ ((L : ℝ) * (q - 1)) *
    ∑ κ ∈ (Finset.univ : Finset (Fin L → Fin V)).image (syrTupleKey m v_min L V),
      (∑ t ∈ (Finset.univ : Finset (Fin L → Fin V)).filter (fun t => syrTupleKey m v_min L V t = κ),
        syrTupleWt L V p t) ^ q

private theorem pow_two_mul_odd_eq_w17 {a b u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (heq : 2 ^ a * u = 2 ^ b * v) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : b = a + ((b - a - 1) + 1) := by omega
    rw [h1, pow_add, pow_succ', mul_assoc] at heq
    have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) heq
    have hmod := congrArg (fun n => n % 2) hcancel
    rw [hu, mul_assoc, Nat.mul_mod_right] at hmod; omega
  · have h1 : a = b + ((a - b - 1) + 1) := by omega
    rw [h1, pow_add, pow_succ', mul_assoc] at heq
    have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) heq
    have hmod := congrArg (fun n => n % 2) hcancel
    rw [hv, mul_assoc, Nat.mul_mod_right] at hmod; omega

private theorem syrTuplePrefix_zero_w17 (v_min L V : ℕ) (t : Fin L → Fin V) (hL : 0 < L) :
    syrTuplePrefix v_min L V t ⟨0, hL⟩ = 0 := by
  unfold syrTuplePrefix
  apply Finset.sum_eq_zero; intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega

private theorem syrTuplePrefix_step_w17 (v_min L V : ℕ) (t : Fin L → Fin V)
    {k : ℕ} (hk : k + 1 < L) :
    syrTuplePrefix v_min L V t ⟨k + 1, hk⟩ =
      syrTuplePrefix v_min L V t ⟨k, by omega⟩ + syrTupleVal v_min L V t ⟨k, by omega⟩ := by
  unfold syrTuplePrefix
  have hset : Finset.univ.filter (fun j : Fin L => j.val < k + 1) =
      insert (⟨k, by omega⟩ : Fin L) (Finset.univ.filter (fun j : Fin L => j.val < k)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  have hnot : (⟨k, by omega⟩ : Fin L) ∉ Finset.univ.filter (fun j : Fin L => j.val < k) := by simp
  rw [hset, Finset.sum_insert hnot, add_comm]

private theorem syrTuplePrefix_mono_w17 (v_min L V : ℕ) (t : Fin L → Fin V)
    {i j : Fin L} (hij : i.val ≤ j.val) :
    syrTuplePrefix v_min L V t i ≤ syrTuplePrefix v_min L V t j := by
  unfold syrTuplePrefix
  refine Finset.sum_le_sum_of_subset ?_
  intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega

private theorem syrTuplePrefix_strict_w17 {v_min L V : ℕ} (hv : 1 ≤ v_min) (t : Fin L → Fin V)
    {i j : Fin L} (hij : i.val < j.val) :
    syrTuplePrefix v_min L V t i + 1 ≤ syrTuplePrefix v_min L V t j := by
  have h1 : i.val + 1 ≤ j.val := hij
  have hstep := syrTuplePrefix_step_w17 v_min L V t (show i.val + 1 < L by omega)
  have hmono := syrTuplePrefix_mono_w17 v_min L V t (i := ⟨i.val + 1, by omega⟩) (j := j) h1
  have hval : 1 ≤ syrTupleVal v_min L V t ⟨i.val, i.isLt⟩ := by unfold syrTupleVal; omega
  have hi_eq : (⟨i.val, i.isLt⟩ : Fin L) = i := rfl
  rw [hi_eq] at hstep hval; omega

private theorem syrTupleTotal_eq_last_w17 {v_min L V : ℕ} (hL : 0 < L) (t : Fin L → Fin V) :
    ∑ i : Fin L, syrTupleVal v_min L V t i =
      syrTuplePrefix v_min L V t ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ +
        syrTupleVal v_min L V t ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ := by
  unfold syrTuplePrefix
  have hset : (Finset.univ : Finset (Fin L)) =
      insert ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
        (Finset.univ.filter (fun j : Fin L => j.val < L - 1)) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, Fin.ext_iff]
    have := j.isLt; omega
  have hnot : (⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L) ∉
      Finset.univ.filter (fun j : Fin L => j.val < L - 1) := by simp
  conv_lhs => rw [hset]
  rw [Finset.sum_insert hnot, add_comm]

/-- Universal `2`-adic injectivity of `syrTupleKey` whenever `m` is odd and `v_min ≥ 1`! -/
private theorem syrTupleKey_injective_w17 {m v_min L V : ℕ} (hm_odd : m % 2 = 1) (hv : 1 ≤ v_min) :
    Function.Injective (syrTupleKey m v_min L V) := by
  intro t1 t2 hkey
  have hW : syrTupleNum m v_min L V t1 = syrTupleNum m v_min L V t2 := congrArg Prod.fst hkey
  have hS : ∑ i : Fin L, syrTupleVal v_min L V t1 i = ∑ i : Fin L, syrTupleVal v_min L V t2 i :=
    congrArg Prod.snd hkey
  have hstrong : ∀ k : ℕ, (hk : k < L) →
      syrTuplePrefix v_min L V t1 ⟨k, hk⟩ = syrTuplePrefix v_min L V t2 ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero => rw [syrTuplePrefix_zero_w17, syrTuplePrefix_zero_w17]
      | succ j =>
        have hpref : ∀ i : Fin L, i.val < j + 1 →
            syrTuplePrefix v_min L V t1 i = syrTuplePrefix v_min L V t2 i := fun i hi => by
          have := ih i.val hi i.isLt; simpa using this
        have hhead_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < j + 1),
              m ^ (L - 1 - i.val) * 2 ^ syrTuplePrefix v_min L V t1 i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < j + 1),
              m ^ (L - 1 - i.val) * 2 ^ syrTuplePrefix v_min L V t2 i :=
          Finset.sum_congr rfl fun i hi => by
            rw [hpref i (Finset.mem_filter.mp hi).2]
        have hsplit : ∀ f : Fin L → Fin V, syrTupleNum m v_min L V f =
            (∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < j + 1),
              m ^ (L - 1 - i.val) * 2 ^ syrTuplePrefix v_min L V f i) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin L => ¬(i.val < j + 1)),
              m ^ (L - 1 - i.val) * 2 ^ syrTuplePrefix v_min L V f i) := fun f => by
          unfold syrTupleNum
          exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin L => i.val < j + 1) _).symm
        rw [hsplit t1, hsplit t2, hhead_eq] at hW
        have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin L => ¬(i.val < j + 1)),
              m ^ (L - 1 - i.val) * 2 ^ syrTuplePrefix v_min L V t1 i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin L => ¬(i.val < j + 1)),
              m ^ (L - 1 - i.val) * 2 ^ syrTuplePrefix v_min L V t2 i := Nat.add_left_cancel hW
        let jj : Fin L := ⟨j + 1, hk⟩
        have hfact : ∀ f : Fin L → Fin V, ∃ u : ℕ, u % 2 = 1 ∧
            ∑ i ∈ Finset.univ.filter (fun i : Fin L => ¬(i.val < j + 1)),
              m ^ (L - 1 - i.val) * 2 ^ syrTuplePrefix v_min L V f i =
            2 ^ syrTuplePrefix v_min L V f jj * u := fun f => by
          have hmem : jj ∈ Finset.univ.filter (fun i : Fin L => ¬(i.val < j + 1)) := by
            simp [jj]
          have hsum_split := Finset.add_sum_erase _
            (fun i : Fin L => m ^ (L - 1 - i.val) * 2 ^ syrTuplePrefix v_min L V f i) hmem
          have hrest : 2 ^ syrTuplePrefix v_min L V f jj * 2 ∣
              ∑ i ∈ (Finset.univ.filter (fun i : Fin L => ¬(i.val < j + 1))).erase jj,
                m ^ (L - 1 - i.val) * 2 ^ syrTuplePrefix v_min L V f i := by
            refine Finset.dvd_sum fun i hi => ?_
            have hne : i ≠ jj := (Finset.mem_erase.mp hi).1
            have hge : ¬(i.val < j + 1) := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
            have hgt : jj.val < i.val := by
              have hval_ne : i.val ≠ jj.val := fun h => hne (Fin.ext h)
              dsimp only [jj] at hval_ne ⊢; omega
            have hstrict := syrTuplePrefix_strict_w17 hv f hgt
            refine ⟨m ^ (L - 1 - i.val) * 2 ^ (syrTuplePrefix v_min L V f i - syrTuplePrefix v_min L V f jj - 1), ?_⟩
            have hpow : 2 ^ syrTuplePrefix v_min L V f jj * (2 * 2 ^ (syrTuplePrefix v_min L V f i - syrTuplePrefix v_min L V f jj - 1)) =
                2 ^ syrTuplePrefix v_min L V f i := by
              rw [← pow_succ' 2, ← pow_add]; congr 1; omega
            calc m ^ (L - 1 - i.val) * 2 ^ syrTuplePrefix v_min L V f i
                = m ^ (L - 1 - i.val) * (2 ^ syrTuplePrefix v_min L V f jj *
                    (2 * 2 ^ (syrTuplePrefix v_min L V f i - syrTuplePrefix v_min L V f jj - 1))) := by rw [hpow]
              _ = 2 ^ syrTuplePrefix v_min L V f jj * 2 *
                    (m ^ (L - 1 - i.val) * 2 ^ (syrTuplePrefix v_min L V f i - syrTuplePrefix v_min L V f jj - 1)) := by ring
          obtain ⟨q, hq⟩ := hrest
          refine ⟨m ^ (L - 1 - jj.val) + 2 * q, ?_, ?_⟩
          · have hmpow_odd : m ^ (L - 1 - jj.val) % 2 = 1 := by
              induction (L - 1 - jj.val) with
              | zero => rfl
              | succ r ihr => rw [pow_succ, Nat.mul_mod, ihr, hm_odd]
            rw [Nat.add_mul_mod_self_left, hmpow_odd]
          · rw [← hsum_split, hq]; ring
        obtain ⟨u1, hu1, heq1⟩ := hfact t1
        obtain ⟨u2, hu2, heq2⟩ := hfact t2
        rw [heq1, heq2] at htail
        exact pow_two_mul_odd_eq_w17 hu1 hu2 htail
  funext i
  apply Fin.ext
  by_cases hlast : i.val + 1 < L
  · have h1 := hstrong i.val i.isLt
    have h2 := hstrong (i.val + 1) hlast
    rw [syrTuplePrefix_step_w17 v_min L V t1 hlast, syrTuplePrefix_step_w17 v_min L V t2 hlast] at h2
    have hi_eq : (⟨i.val, i.isLt⟩ : Fin L) = i := rfl
    rw [hi_eq] at h1 h2
    have hval_eq : syrTupleVal v_min L V t1 i = syrTupleVal v_min L V t2 i := by omega
    unfold syrTupleVal at hval_eq; omega
  · have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hi_last : i = ⟨L - 1, Nat.sub_lt hLpos Nat.one_pos⟩ :=
      Fin.ext (by dsimp only; have := i.isLt; omega)
    have h1 := hstrong (L - 1) (Nat.sub_lt hLpos Nat.one_pos)
    rw [syrTupleTotal_eq_last_w17 hLpos t1, syrTupleTotal_eq_last_w17 hLpos t2, h1] at hS
    have hval_eq : syrTupleVal v_min L V t1 i = syrTupleVal v_min L V t2 i := by rw [hi_last]; omega
    unfold syrTupleVal at hval_eq; omega

private theorem syrTupleWt_pos_w17 {L V : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : Fin L → Fin V) :
    0 < syrTupleWt L V p t := by
  unfold syrTupleWt
  refine Finset.prod_pos fun i _ => mul_pos hp0 (pow_pos (by linarith) _)

private theorem finset_prod_rpow_w17 {ι : Type} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (q : ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ q = ∏ i ∈ s, (f i) ^ q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem continuousAt_finset_sum_w17 {ι : Type} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (x : ℝ) (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | insert a t ha ih =>
    have h1 : (fun y => ∑ i ∈ insert a t, f i y) = fun y => f a y + ∑ i ∈ t, f i y := by
      funext y; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem sum_syrTupleWt_rpow_w17 (m L V : ℕ) {p q : ℝ} (hm : 1 < (m : ℝ))
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) :
    (m : ℝ) ^ ((L : ℝ) * (q - 1)) * ∑ t : Fin L → Fin V, (syrTupleWt L V p t) ^ q =
      (lamLqMAdic m p q * (1 - (1 - p) ^ (q * (V : ℝ)))) ^ L := by
  have hm0 : 0 < (m : ℝ) := by linarith
  have h1mp0 : 0 < 1 - p := by linarith
  have h1mp1 : 1 - p < 1 := by linarith
  have hprod : ∑ t : Fin L → Fin V, (syrTupleWt L V p t) ^ q =
      (∑ k : Fin V, (p * (1 - p) ^ k.val) ^ q) ^ L := by
    have hterm : ∀ t : Fin L → Fin V, (syrTupleWt L V p t) ^ q =
        ∏ i : Fin L, (p * (1 - p) ^ (t i).val) ^ q := fun t => by
      unfold syrTupleWt
      exact finset_prod_rpow_w17 Finset.univ _ q (fun i _ => mul_nonneg hp0.le (pow_nonneg h1mp0.le _))
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin L) (k : Fin V) => (p * (1 - p) ^ k.val) ^ q),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hgeom : ∑ k : Fin V, (p * (1 - p) ^ k.val) ^ q =
      p ^ q * ((1 - (1 - p) ^ (q * (V : ℝ))) / (1 - (1 - p) ^ q)) := by
    have hterm : ∀ k : Fin V, (p * (1 - p) ^ k.val) ^ q = p ^ q * ((1 - p) ^ q) ^ k.val := fun k => by
      rw [Real.mul_rpow hp0.le (pow_nonneg h1mp0.le _), ← Real.rpow_natCast (1 - p) k.val,
        ← Real.rpow_mul h1mp0.le, mul_comm (k.val : ℝ) q, Real.rpow_mul h1mp0.le, Real.rpow_natCast]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k => ((1 - p) ^ q) ^ k) V]
    have hlt1 : (1 - p) ^ q < 1 := Real.rpow_lt_one h1mp0.le h1mp1 hq
    have hne1 : (1 - p) ^ q ≠ 1 := hlt1.ne
    rw [geom_sum_eq hne1]
    have hpowV : ((1 - p) ^ q) ^ V = (1 - p) ^ (q * (V : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1mp0.le]
    rw [hpowV]
    have h1 : 1 - (1 - p) ^ q ≠ 0 := by linarith
    have h2 : (1 - p) ^ q - 1 ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  rw [hprod, hgeom]
  have hmpow : (m : ℝ) ^ ((L : ℝ) * (q - 1)) = ((m : ℝ) ^ (q - 1)) ^ L := by
    rw [mul_comm, Real.rpow_mul hm0.le, Real.rpow_natCast]
  rw [hmpow, ← mul_pow]
  congr 1
  unfold lamLqMAdic; ring

private theorem boxLqTrunc_eq_of_injective_w17 {m v_min L V : ℕ} {p q : ℝ}
    (hm : 1 < (m : ℝ)) (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (hinj : Function.Injective (syrTupleKey m v_min L V)) :
    boxLqTrunc m v_min L V p q =
      (lamLqMAdic m p q * (1 - (1 - p) ^ (q * (V : ℝ)))) ^ L := by
  unfold boxLqTrunc
  have hsum_eq : ∑ κ ∈ (Finset.univ : Finset (Fin L → Fin V)).image (syrTupleKey m v_min L V),
      (∑ t ∈ (Finset.univ : Finset (Fin L → Fin V)).filter (fun t => syrTupleKey m v_min L V t = κ),
        syrTupleWt L V p t) ^ q =
      ∑ t : Fin L → Fin V, (syrTupleWt L V p t) ^ q := by
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfilt : (Finset.univ : Finset (Fin L → Fin V)).filter
        (fun s => syrTupleKey m v_min L V s = syrTupleKey m v_min L V t) = {t} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hinj h, fun h => h ▸ rfl⟩
    rw [hfilt, Finset.sum_singleton]
  rw [hsum_eq]
  exact sum_syrTupleWt_rpow_w17 m L V hm hp0 hp1 hq

private theorem boxLqTrunc_mono_V_w17 {m v_min L V1 V2 : ℕ} (hV : V1 ≤ V2)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q) :
    boxLqTrunc m v_min L V1 p q ≤ boxLqTrunc m v_min L V2 p q := by
  unfold boxLqTrunc
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  let emb : (Fin L → Fin V1) → (Fin L → Fin V2) := fun t i => ⟨(t i).val, lt_of_lt_of_le (t i).isLt hV⟩
  have hemb_inj : Function.Injective emb := by
    intro t1 t2 heq; funext i
    have h := congrArg (fun f : Fin L → Fin V2 => (f i).val) heq
    exact Fin.ext h
  have hemb_key : ∀ t : Fin L → Fin V1, syrTupleKey m v_min L V2 (emb t) = syrTupleKey m v_min L V1 t :=
    fun _ => rfl
  have hemb_wt : ∀ t : Fin L → Fin V1, syrTupleWt L V2 p (emb t) = syrTupleWt L V1 p t := fun _ => rfl
  let Im1 := (Finset.univ : Finset (Fin L → Fin V1)).image (syrTupleKey m v_min L V1)
  let Im2 := (Finset.univ : Finset (Fin L → Fin V2)).image (syrTupleKey m v_min L V2)
  have hsub_im : Im1 ⊆ Im2 := by
    intro κ hκ
    rcases Finset.mem_image.mp hκ with ⟨t, _, rfl⟩
    exact Finset.mem_image.mpr ⟨emb t, Finset.mem_univ _, hemb_key t⟩
  calc ∑ κ ∈ Im1, (∑ t ∈ Finset.univ.filter (fun t => syrTupleKey m v_min L V1 t = κ), syrTupleWt L V1 p t) ^ q
      ≤ ∑ κ ∈ Im1, (∑ t ∈ Finset.univ.filter (fun t => syrTupleKey m v_min L V2 t = κ), syrTupleWt L V2 p t) ^ q := by
        refine Finset.sum_le_sum fun κ _ => ?_
        have hsum_le : ∑ t ∈ Finset.univ.filter (fun t => syrTupleKey m v_min L V1 t = κ), syrTupleWt L V1 p t ≤
            ∑ t ∈ Finset.univ.filter (fun t => syrTupleKey m v_min L V2 t = κ), syrTupleWt L V2 p t := by
          have h1 : ∑ t ∈ Finset.univ.filter (fun t => syrTupleKey m v_min L V1 t = κ), syrTupleWt L V1 p t =
              ∑ s ∈ (Finset.univ.filter (fun t => syrTupleKey m v_min L V1 t = κ)).image emb, syrTupleWt L V2 p s := by
            rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
            exact Finset.sum_congr rfl fun t _ => (hemb_wt t).symm
          rw [h1]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => (syrTupleWt_pos_w17 hp0 hp1 t).le)
          intro s hs
          rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hemb_key t]; exact (Finset.mem_filter.mp ht).2⟩
        exact Real.rpow_le_rpow (Finset.sum_nonneg fun t _ => (syrTupleWt_pos_w17 hp0 hp1 t).le) hsum_le hq
    _ ≤ ∑ κ ∈ Im2, (∑ t ∈ Finset.univ.filter (fun t => syrTupleKey m v_min L V2 t = κ), syrTupleWt L V2 p t) ^ q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_im fun κ _ _ =>
          Real.rpow_nonneg (Finset.sum_nonneg fun t _ => (syrTupleWt_pos_w17 hp0 hp1 t).le) q

/-- **UNIVERSAL ALL-MERSENNE & COLLISION-DRIVEN SUB-`L^2` (`q < 2`) `TRUE < 1 < SHIFT` SEPARATION (`[KL1A]` + `[KM1B]`)**:
1. **Universal `TRUE` (`v_min ≥ 1`) Sub-`L^2` Contraction**:
   For EVERY odd `m ≥ 3`, `v_min ≥ 1`, `L ≥ 1`, `V ≥ 1`, and `q ∈ (1, 2)`:
   `boxLqTrunc m v_min L V (2 / (m + 1)) q < lamLqMAdic m (2 / (m + 1)) q ^ L < 1`.
2. **Universal Collision-Driven Sub-`L^2` Separation**:
   For EVERY odd `m ≥ 3` having an `L = 4` `SHIFT` collision `(A, B)` with `1 ≤ B < A` and
   `m * (m + 1) = 2 ^ A - 2 ^ B`, there exist `V_0 : ℕ` and `q_0 ∈ (1, 2)` such that for **ALL `V ≥ V_0`**,
   **ALL `q ∈ [q_0, 2)`**, and **ALL `v_min ≥ 1`**:
   `boxLqTrunc m v_min 4 V (2 / (m + 1)) q < lamLqMAdic m (2 / (m + 1)) q ^ 4 < 1 < boxLqTrunc m 0 4 V (2 / (m + 1)) q`!
3. **Universal All-Mersenne Sub-`L^2` Separation (`∀ k ≥ 2`, `m = 2^k - 1`)** AND **Non-Mersenne `m = 5`**:
   Both obey the exact sub-`L^2` `TRUE < 1 < SHIFT` phase separation at `p_2(m) = 2 / (m + 1)`! -/
theorem universal_all_mersenne_and_collision_sub_l2_true_lt_one_lt_shift_separation :
    (∀ (m v_min L V : ℕ) (q : ℝ), 3 ≤ m → m % 2 = 1 → 1 ≤ v_min → 1 ≤ L → 1 ≤ V →
      1 < q → q < 2 →
      let p2 : ℝ := 2 / ((m : ℝ) + 1)
      boxLqTrunc m v_min L V p2 q < lamLqMAdic m p2 q ^ L ∧
      lamLqMAdic m p2 q ^ L < 1) ∧
    (∀ (m A B : ℕ), 3 ≤ m → m % 2 = 1 → 1 ≤ B → B < A → m * (m + 1) = 2 ^ A - 2 ^ B →
      ∃ (V0 : ℕ) (q0 : ℝ), 1 < q0 ∧ q0 < 2 ∧
        ∀ (V : ℕ) (q : ℝ) (v_min : ℕ), V0 ≤ V → q0 ≤ q → q < 2 → 1 ≤ v_min →
          let p2 : ℝ := 2 / ((m : ℝ) + 1)
          boxLqTrunc m v_min 4 V p2 q < lamLqMAdic m p2 q ^ 4 ∧
          lamLqMAdic m p2 q ^ 4 < 1 ∧
          1 < boxLqTrunc m 0 4 V p2 q) ∧
    (∀ (k : ℕ), 2 ≤ k →
      let m : ℕ := 2 ^ k - 1
      ∃ (V0 : ℕ) (q0 : ℝ), 1 < q0 ∧ q0 < 2 ∧
        ∀ (V : ℕ) (q : ℝ) (v_min : ℕ), V0 ≤ V → q0 ≤ q → q < 2 → 1 ≤ v_min →
          let p2 : ℝ := 2 / ((m : ℝ) + 1)
          boxLqTrunc m v_min 4 V p2 q < lamLqMAdic m p2 q ^ 4 ∧
          lamLqMAdic m p2 q ^ 4 < 1 ∧
          1 < boxLqTrunc m 0 4 V p2 q) ∧
    (∃ (V0 : ℕ) (q0 : ℝ), 1 < q0 ∧ q0 < 2 ∧
      ∀ (V : ℕ) (q : ℝ) (v_min : ℕ), V0 ≤ V → q0 ≤ q → q < 2 → 1 ≤ v_min →
        boxLqTrunc 5 v_min 4 V (1 / 3) q < lamLqMAdic 5 (1 / 3) q ^ 4 ∧
        lamLqMAdic 5 (1 / 3) q ^ 4 < 1 ∧
        1 < boxLqTrunc 5 0 4 V (1 / 3) q) := by
  have htrue : ∀ (m v_min L V : ℕ) (q : ℝ), 3 ≤ m → m % 2 = 1 → 1 ≤ v_min → 1 ≤ L → 1 ≤ V →
      1 < q → q < 2 →
      let p2 : ℝ := 2 / ((m : ℝ) + 1)
      boxLqTrunc m v_min L V p2 q < lamLqMAdic m p2 q ^ L ∧
      lamLqMAdic m p2 q ^ L < 1 := by
    intro m v_min L V q hm hm_odd hv hL hV hq1 hq2 p2
    have hmR : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    have hp0 : 0 < p2 := by dsimp only [p2]; positivity
    have hp1 : p2 < 1 := by dsimp only [p2]; rw [div_lt_one (by linarith)]; linarith
    have hinj := syrTupleKey_injective_w17 (L := L) (V := V) hm_odd hv
    rw [boxLqTrunc_eq_of_injective_w17 hmR hp0 hp1 (by linarith) hinj]
    have hlam_lt1 : lamLqMAdic m p2 q < 1 :=
      (universal_madic_lq_criticality_strict_convexity_at_q_two.1 m hmR).2.2.1 q hq1 hq2
    have hlam_pos : 0 < lamLqMAdic m p2 q := by
      unfold lamLqMAdic
      have h1mp0 : 0 < 1 - p2 := by linarith
      have hden : 0 < 1 - (1 - p2) ^ q := sub_pos.mpr (Real.rpow_lt_one h1mp0.le (by linarith) (by linarith))
      exact div_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hp0 _)) hden
    have hcut_pos : 0 < (1 - p2) ^ (q * (V : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have hcut_lt1 : (1 - p2) ^ (q * (V : ℝ)) < 1 :=
      Real.rpow_lt_one (by linarith) (by linarith) (mul_pos (by linarith) (by exact_mod_cast (show 0 < V by omega)))
    have hfac_lt : lamLqMAdic m p2 q * (1 - (1 - p2) ^ (q * (V : ℝ))) < lamLqMAdic m p2 q := by nlinarith
    have hfac_nn : 0 ≤ lamLqMAdic m p2 q * (1 - (1 - p2) ^ (q * (V : ℝ))) :=
      mul_nonneg hlam_pos.le (by linarith)
    refine ⟨pow_lt_pow_left₀ hfac_lt hfac_nn (by omega), pow_lt_one₀ hlam_pos.le hlam_lt1 (by omega)⟩
  have hcoll : ∀ (m A B : ℕ), 3 ≤ m → m % 2 = 1 → 1 ≤ B → B < A → m * (m + 1) = 2 ^ A - 2 ^ B →
      ∃ (V0 : ℕ) (q0 : ℝ), 1 < q0 ∧ q0 < 2 ∧
        ∀ (V : ℕ) (q : ℝ) (v_min : ℕ), V0 ≤ V → q0 ≤ q → q < 2 → 1 ≤ v_min →
          let p2 : ℝ := 2 / ((m : ℝ) + 1)
          boxLqTrunc m v_min 4 V p2 q < lamLqMAdic m p2 q ^ 4 ∧
          lamLqMAdic m p2 q ^ 4 < 1 ∧
          1 < boxLqTrunc m 0 4 V p2 q := by
    intro m A B hm hm_odd hB hBA hAB
    have hmR : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    let p2 : ℝ := 2 / ((m : ℝ) + 1)
    have hp0 : 0 < p2 := by dsimp only [p2]; positivity
    have hp1 : p2 < 1 := by dsimp only [p2]; rw [div_lt_one (by linarith)]; linarith
    have h1mp0 : 0 < 1 - p2 := by linarith
    have h1mp1 : 1 - p2 < 1 := by linarith
    -- Exact positive collision excess at q = 2 from the pair tA = ![0, 0, A, 0], tB = ![1, 0, B - 1, A - B]!
    let w0 : ℝ := p2 ^ 4 * (1 - p2) ^ A
    have hw0_pos : 0 < w0 := mul_pos (pow_pos hp0 4) (pow_pos h1mp0 A)
    let eps : ℝ := 2 * (m : ℝ) ^ 4 * w0 ^ 2
    have heps_pos : 0 < eps := by positivity
    -- Choose V0 > A large enough that (1 - (1 - p2)^(2 * V0))^4 > 1 - eps!
    have htend : Tendsto (fun V : ℕ => (1 - (1 - p2) ^ (2 * V)) ^ 4) atTop (𝓝 1) := by
      have h0 : Tendsto (fun V : ℕ => ((1 - p2) ^ 2) ^ V) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by nlinarith)
      have h1 : Tendsto (fun V : ℕ => (1 - ((1 - p2) ^ 2) ^ V) ^ 4) atTop (𝓝 ((1 - 0) ^ 4)) :=
        ((tendsto_const_nhds.sub h0).pow 4)
      simp only [sub_zero, one_pow] at h1
      exact h1.congr fun V => by rw [← pow_mul]
    have hev := (tendsto_order.mp htend).1 (1 - eps) (by linarith)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨V1, hV1⟩ := hev
    let V0 : ℕ := max V1 (A + 1)
    have hV0_ge : V1 ≤ V0 := le_max_left _ _
    have hA_lt : A < V0 := lt_of_lt_of_le (Nat.lt_succ_self A) (le_max_right _ _)
    have hbase_gt : 1 - eps < (1 - (1 - p2) ^ (2 * V0)) ^ 4 := hV1 V0 hV0_ge
    -- Show boxLqTrunc m 0 4 V0 p2 2 > 1!
    have hq2_gt1 : 1 < boxLqTrunc m 0 4 V0 p2 2 := by
      let tA : Fin 4 → Fin V0 := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨A, hA_lt⟩, ⟨0, by omega⟩]
      let tB : Fin 4 → Fin V0 := ![⟨1, by omega⟩, ⟨0, by omega⟩, ⟨B - 1, by omega⟩, ⟨A - B, by omega⟩]
      have htAB_ne : tA ≠ tB := by
        intro h; have h0 := congrArg (fun f => (f 0).val) h
        dsimp only [tA, tB] at h0; norm_num at h0
      have hkey_eq : syrTupleKey m 0 4 V0 tA = syrTupleKey m 0 4 V0 tB := by
        have hS_eq : ∑ i : Fin 4, syrTupleVal 0 4 V0 tA i = ∑ i : Fin 4, syrTupleVal 0 4 V0 tB i := by
          rw [Fin.sum_univ_four, Fin.sum_univ_four]; unfold syrTupleVal
          dsimp only [tA, tB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          omega
        have hA0 : syrTuplePrefix 0 4 V0 tA 0 = 0 := syrTuplePrefix_zero_w17 0 4 V0 tA (by decide)
        have hA1 : syrTuplePrefix 0 4 V0 tA 1 = 0 := by
          change syrTuplePrefix 0 4 V0 tA ⟨0 + 1, by decide⟩ = 0
          rw [syrTuplePrefix_step_w17 0 4 V0 tA (by decide)]; exact hA0
        have hA2 : syrTuplePrefix 0 4 V0 tA 2 = 0 := by
          change syrTuplePrefix 0 4 V0 tA ⟨1 + 1, by decide⟩ = 0
          rw [syrTuplePrefix_step_w17 0 4 V0 tA (by decide)]; exact hA1
        have hA3 : syrTuplePrefix 0 4 V0 tA 3 = A := by
          change syrTuplePrefix 0 4 V0 tA ⟨2 + 1, by decide⟩ = A
          rw [syrTuplePrefix_step_w17 0 4 V0 tA (by decide)]
          change syrTuplePrefix 0 4 V0 tA 2 + (0 + A) = A
          rw [hA2]; omega
        have hB0 : syrTuplePrefix 0 4 V0 tB 0 = 0 := syrTuplePrefix_zero_w17 0 4 V0 tB (by decide)
        have hB1 : syrTuplePrefix 0 4 V0 tB 1 = 1 := by
          change syrTuplePrefix 0 4 V0 tB ⟨0 + 1, by decide⟩ = 1
          rw [syrTuplePrefix_step_w17 0 4 V0 tB (by decide)]
          change syrTuplePrefix 0 4 V0 tB 0 + (0 + 1) = 1
          rw [hB0]
        have hB2 : syrTuplePrefix 0 4 V0 tB 2 = 1 := by
          change syrTuplePrefix 0 4 V0 tB ⟨1 + 1, by decide⟩ = 1
          rw [syrTuplePrefix_step_w17 0 4 V0 tB (by decide)]
          change syrTuplePrefix 0 4 V0 tB 1 + (0 + 0) = 1
          rw [hB1]
        have hB3 : syrTuplePrefix 0 4 V0 tB 3 = B := by
          change syrTuplePrefix 0 4 V0 tB ⟨2 + 1, by decide⟩ = B
          rw [syrTuplePrefix_step_w17 0 4 V0 tB (by decide)]
          change syrTuplePrefix 0 4 V0 tB 2 + (0 + (B - 1)) = B
          rw [hB2]; omega
        have hW_eq : syrTupleNum m 0 4 V0 tA = syrTupleNum m 0 4 V0 tB := by
          unfold syrTupleNum
          rw [Fin.sum_univ_four, Fin.sum_univ_four, hA0, hA1, hA2, hA3, hB0, hB1, hB2, hB3]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
          norm_num
          have h2le : 2 ^ B ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) (by omega)
          zify [h2le] at hAB ⊢; nlinarith
        exact Prod.ext hW_eq hS_eq
      have hwtA : syrTupleWt 4 V0 p2 tA = w0 := by
        unfold syrTupleWt; rw [Fin.prod_univ_four]
        dsimp only [tA, w0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      have hwtB : syrTupleWt 4 V0 p2 tB = w0 := by
        unfold syrTupleWt; rw [Fin.prod_univ_four]
        dsimp only [tB, w0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hpow : (1 - p2) ^ (1 : ℕ) * (1 - p2) ^ (0 : ℕ) * (1 - p2) ^ (B - 1) * (1 - p2) ^ (A - B) =
            (1 - p2) ^ A := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        calc (p2 * (1 - p2) ^ 1) * (p2 * (1 - p2) ^ 0) * (p2 * (1 - p2) ^ (B - 1)) * (p2 * (1 - p2) ^ (A - B))
            = p2 ^ 4 * ((1 - p2) ^ (1 : ℕ) * (1 - p2) ^ (0 : ℕ) * (1 - p2) ^ (B - 1) * (1 - p2) ^ (A - B)) := by ring
          _ = p2 ^ 4 * (1 - p2) ^ A := by rw [hpow]
      -- Fiber sum of squares inequality with strict +2*w0^2 excess on κ0 = key(tA)!
      let Im := (Finset.univ : Finset (Fin 4 → Fin V0)).image (syrTupleKey m 0 4 V0)
      let fib : ℕ × ℕ → Finset (Fin 4 → Fin V0) := fun κ =>
        Finset.univ.filter (fun t => syrTupleKey m 0 4 V0 t = κ)
      let κ0 := syrTupleKey m 0 4 V0 tA
      have hκ0_mem : κ0 ∈ Im := Finset.mem_image.mpr ⟨tA, Finset.mem_univ _, rfl⟩
      have hsq_ge : ∀ κ ∈ Im, (∑ t ∈ fib κ, syrTupleWt 4 V0 p2 t) ^ 2 ≥
          (∑ t ∈ fib κ, (syrTupleWt 4 V0 p2 t) ^ 2) + if κ = κ0 then 2 * w0 ^ 2 else 0 := by
        intro κ _
        have hpair : ∀ s : Finset (Fin 4 → Fin V0),
            (∑ t ∈ s, syrTupleWt 4 V0 p2 t) ^ 2 =
              (∑ t ∈ s, (syrTupleWt 4 V0 p2 t) ^ 2) +
              ∑ t1 ∈ s, ∑ t2 ∈ s.erase t1, syrTupleWt 4 V0 p2 t1 * syrTupleWt 4 V0 p2 t2 := fun s => by
          rw [sq, Finset.sum_mul]
          have h1 : ∀ t1 ∈ s, syrTupleWt 4 V0 p2 t1 * ∑ t2 ∈ s, syrTupleWt 4 V0 p2 t2 =
              (syrTupleWt 4 V0 p2 t1) ^ 2 +
              ∑ t2 ∈ s.erase t1, syrTupleWt 4 V0 p2 t1 * syrTupleWt 4 V0 p2 t2 := fun t1 ht1 => by
            rw [← Finset.add_sum_erase s _ ht1, mul_add, sq, Finset.mul_sum]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        rw [hpair (fib κ)]
        by_cases hκ : κ = κ0
        · subst hκ
          simp only [↓reduceIte, ge_iff_le]
          refine add_le_add le_rfl ?_
          have htA_mem : tA ∈ fib κ0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have htB_mem : tB ∈ fib κ0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkey_eq.symm⟩
          have htB_er : tB ∈ (fib κ0).erase tA := Finset.mem_erase.mpr ⟨htAB_ne.symm, htB_mem⟩
          have htA_er : tA ∈ (fib κ0).erase tB := Finset.mem_erase.mpr ⟨htAB_ne, htA_mem⟩
          have hnn : ∀ t1 t2 : Fin 4 → Fin V0, 0 ≤ syrTupleWt 4 V0 p2 t1 * syrTupleWt 4 V0 p2 t2 :=
            fun t1 t2 => mul_nonneg (syrTupleWt_pos_w17 hp0 hp1 t1).le (syrTupleWt_pos_w17 hp0 hp1 t2).le
          have hA_term : w0 ^ 2 ≤ ∑ t2 ∈ (fib κ0).erase tA, syrTupleWt 4 V0 p2 tA * syrTupleWt 4 V0 p2 t2 := by
            calc w0 ^ 2 = syrTupleWt 4 V0 p2 tA * syrTupleWt 4 V0 p2 tB := by rw [hwtA, hwtB, sq]
              _ ≤ _ := Finset.single_le_sum (fun t2 _ => hnn tA t2) htB_er
          have hB_term : w0 ^ 2 ≤ ∑ t2 ∈ (fib κ0).erase tB, syrTupleWt 4 V0 p2 tB * syrTupleWt 4 V0 p2 t2 := by
            calc w0 ^ 2 = syrTupleWt 4 V0 p2 tB * syrTupleWt 4 V0 p2 tA := by rw [hwtA, hwtB, sq]
              _ ≤ _ := Finset.single_le_sum (fun t2 _ => hnn tB t2) htA_er
          have hpair_sub : ({tA, tB} : Finset (Fin 4 → Fin V0)) ⊆ fib κ0 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact htA_mem; exact htB_mem
          calc 2 * w0 ^ 2 = w0 ^ 2 + w0 ^ 2 := by ring
            _ ≤ (∑ t2 ∈ (fib κ0).erase tA, syrTupleWt 4 V0 p2 tA * syrTupleWt 4 V0 p2 t2) +
                (∑ t2 ∈ (fib κ0).erase tB, syrTupleWt 4 V0 p2 tB * syrTupleWt 4 V0 p2 t2) := add_le_add hA_term hB_term
            _ = ∑ t1 ∈ ({tA, tB} : Finset (Fin 4 → Fin V0)),
                  ∑ t2 ∈ (fib κ0).erase t1, syrTupleWt 4 V0 p2 t1 * syrTupleWt 4 V0 p2 t2 := by
                rw [Finset.sum_pair htAB_ne]
            _ ≤ ∑ t1 ∈ fib κ0, ∑ t2 ∈ (fib κ0).erase t1, syrTupleWt 4 V0 p2 t1 * syrTupleWt 4 V0 p2 t2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun t1 _ _ =>
                  Finset.sum_nonneg fun t2 _ => hnn t1 t2
        · simp only [hκ, ↓reduceIte, add_zero, ge_iff_le]
          refine le_add_of_nonneg_right (Finset.sum_nonneg fun t1 _ => Finset.sum_nonneg fun t2 _ => ?_)
          exact mul_nonneg (syrTupleWt_pos_w17 hp0 hp1 t1).le (syrTupleWt_pos_w17 hp0 hp1 t2).le
      have hpart : ∑ κ ∈ Im, ∑ t ∈ fib κ, (syrTupleWt 4 V0 p2 t) ^ 2 =
          ∑ t : Fin 4 → Fin V0, (syrTupleWt 4 V0 p2 t) ^ 2 :=
        Finset.sum_fiberwise_of_maps_to (g := syrTupleKey m 0 4 V0)
          (fun t _ => Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
          (fun t => (syrTupleWt 4 V0 p2 t) ^ 2)
      have hbase_eval := sum_syrTupleWt_rpow_w17 m 4 V0 hmR hp0 hp1 (by norm_num : (0 : ℝ) < 2)
      have hlam2 := (universal_madic_lq_criticality_strict_convexity_at_q_two.1 m hmR).2.1
      rw [hlam2, one_mul] at hbase_eval
      have hpow2V : (1 - p2) ^ ((2 : ℝ) * (V0 : ℝ)) = (1 - p2) ^ (2 * V0) := by
        have h : (2 : ℝ) * (V0 : ℝ) = ((2 * V0 : ℕ) : ℝ) := by push_cast; ring
        rw [h, Real.rpow_natCast]
      rw [hpow2V] at hbase_eval
      have hbox2_lb : (1 - (1 - p2) ^ (2 * V0)) ^ 4 + eps ≤ boxLqTrunc m 0 4 V0 p2 2 := by
        unfold boxLqTrunc
        have hsum_lb : (∑ t : Fin 4 → Fin V0, (syrTupleWt 4 V0 p2 t) ^ 2) + 2 * w0 ^ 2 ≤
            ∑ κ ∈ Im, (∑ t ∈ fib κ, syrTupleWt 4 V0 p2 t) ^ (2 : ℝ) := by
          calc (∑ t : Fin 4 → Fin V0, (syrTupleWt 4 V0 p2 t) ^ 2) + 2 * w0 ^ 2
              = ∑ κ ∈ Im, ((∑ t ∈ fib κ, (syrTupleWt 4 V0 p2 t) ^ 2) + if κ = κ0 then 2 * w0 ^ 2 else 0) := by
                rw [Finset.sum_add_distrib, hpart, Finset.sum_ite_eq' Im κ0]
                simp only [hκ0_mem, ↓reduceIte]
            _ ≤ ∑ κ ∈ Im, (∑ t ∈ fib κ, syrTupleWt 4 V0 p2 t) ^ 2 := Finset.sum_le_sum fun κ hκ => hsq_ge κ hκ
            _ = ∑ κ ∈ Im, (∑ t ∈ fib κ, syrTupleWt 4 V0 p2 t) ^ (2 : ℝ) :=
                Finset.sum_congr rfl fun κ _ => (Real.rpow_two _).symm
        have hm4 : (m : ℝ) ^ (((4 : ℕ) : ℝ) * ((2 : ℝ) - 1)) = (m : ℝ) ^ 4 := by
          norm_num
        have hbase2 : (m : ℝ) ^ 4 * ∑ t : Fin 4 → Fin V0, (syrTupleWt 4 V0 p2 t) ^ 2 =
            (1 - (1 - p2) ^ (2 * V0)) ^ 4 := by
          rw [← hbase_eval, hm4]
          congr 1; exact Finset.sum_congr rfl fun t _ => (Real.rpow_two _).symm
        calc (1 - (1 - p2) ^ (2 * V0)) ^ 4 + eps
            = (m : ℝ) ^ 4 * ((∑ t : Fin 4 → Fin V0, (syrTupleWt 4 V0 p2 t) ^ 2) + 2 * w0 ^ 2) := by
              dsimp only [eps]; rw [mul_add, hbase2]; ring
          _ ≤ (m : ℝ) ^ 4 * ∑ κ ∈ Im, (∑ t ∈ fib κ, syrTupleWt 4 V0 p2 t) ^ (2 : ℝ) :=
              mul_le_mul_of_nonneg_left hsum_lb (by positivity)
          _ = (m : ℝ) ^ (((4 : ℕ) : ℝ) * ((2 : ℝ) - 1)) * _ := by rw [hm4]
      linarith
    -- Continuity of q ↦ boxLqTrunc m 0 4 V0 p2 q at q = 2 gives q0 ∈ (1, 2)!
    have hcont : ContinuousAt (fun q : ℝ => boxLqTrunc m 0 4 V0 p2 q) 2 := by
      unfold boxLqTrunc
      refine ContinuousAt.mul ?_ ?_
      · exact (continuousAt_const.rpow (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
          (Or.inl (by positivity : (m : ℝ) ≠ 0)))
      · refine continuousAt_finset_sum_w17 _ _ _ fun κ hκ => ?_
        rcases Finset.mem_image.mp hκ with ⟨t0, _, rfl⟩
        have hsum_pos : 0 < ∑ t ∈ Finset.univ.filter (fun t => syrTupleKey m 0 4 V0 t = syrTupleKey m 0 4 V0 t0),
            syrTupleWt 4 V0 p2 t :=
          Finset.sum_pos (fun t _ => syrTupleWt_pos_w17 hp0 hp1 t)
            ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        exact continuousAt_const.rpow continuousAt_id (Or.inl hsum_pos.ne')
    have hev_gt : ∀ᶠ q in 𝓝 (2 : ℝ), 1 < boxLqTrunc m 0 4 V0 p2 q :=
      hcont.eventually (lt_mem_nhds hq2_gt1)
    rw [Metric.eventually_nhds_iff] at hev_gt
    obtain ⟨δ, hδ_pos, hδ⟩ := hev_gt
    let q0 : ℝ := max (3 / 2) (2 - δ / 2)
    have hq0_gt1 : 1 < q0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hq0_lt2 : q0 < 2 := max_lt (by norm_num) (by linarith)
    refine ⟨V0, q0, hq0_gt1, hq0_lt2, fun V q v_min hV hq_ge hq_lt hv => ?_⟩
    have hT := htrue m v_min 4 V q hm hm_odd hv (by decide) (by omega) (lt_of_lt_of_le hq0_gt1 hq_ge) hq_lt
    have hdist : dist q 2 < δ := by
      rw [Real.dist_eq, abs_lt]
      have hge2 : 2 - δ / 2 ≤ q := le_trans (le_max_right _ _) hq_ge
      constructor <;> linarith
    have hS0 : 1 < boxLqTrunc m 0 4 V0 p2 q := hδ hdist
    have hS_mono : boxLqTrunc m 0 4 V0 p2 q ≤ boxLqTrunc m 0 4 V p2 q :=
      boxLqTrunc_mono_V_w17 hV hp0 hp1 (by linarith)
    exact ⟨hT.1, hT.2, lt_of_lt_of_le hS0 hS_mono⟩
  refine ⟨htrue, hcoll, ?_, ?_⟩
  · -- Universal ALL-Mersenne m = 2^k - 1 (∀ k ≥ 2)!
    intro k hk m
    have hm3 : 3 ≤ m := by
      have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      dsimp only [m]; omega
    have hm_odd : m % 2 = 1 := by
      have h2 : 2 ∣ 2 ^ k := by rw [show k = (k - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
      have hge1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      dsimp only [m]; omega
    have hAB : m * (m + 1) = 2 ^ (2 * k) - 2 ^ k := by
      have hge1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hle : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [m]
      zify [hge1, hle]
      rw [show 2 * k = k + k by ring, pow_add]; ring
    exact hcoll m (2 * k) k hm3 hm_odd (by omega) (by omega) hAB
  · -- Non-Mersenne m = 5 (A = 5, B = 1, p_2 = 1/3)!
    obtain ⟨V0, q0, hq1, hq2, hsep⟩ := hcoll 5 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨V0, q0, hq1, hq2, fun V q v_min hV hq_ge hq_lt hv => ?_⟩
    have h5 := hsep V q v_min hV hq_ge hq_lt hv
    have hp5 : (2 : ℝ) / ((5 : ℝ) + 1) = 1 / 3 := by norm_num
    simpa only [Nat.cast_ofNat, hp5] using h5

-- ============================================================================
-- §3. `[KK1B]` EXACT `L^∞` FIXED-POINT SPIKE LOCALIZATION (`u_* = -1/2, -1, +1`)
--     & UNCONDITIONAL `L^q` BLOWUP DIRECTLY ON TAO'S ACTUAL `syrMeasure`
-- ============================================================================

/-- Universal `3`-adic fixed point `u_*^{(v_min, N)} = (2^{v_min} - 3)⁻¹ ∈ ZMod (3^N)`:
- `v_min = 0` (`SHIFT`): `(3^N - 1)/2 = -1/2`,
- `v_min = 1` (`TRUE`): `3^N - 1 = -1`,
- `v_min = 2` (`V ≥ 2`): `1 = +1`. -/
def uStar3 (v_min N : ℕ) : ZMod (3 ^ N) :=
  (((2 ^ v_min : ℤ) - 3 : ZMod (3 ^ N))⁻¹)

/-- `1`-step concrete `(v_min, p)` Syracuse density lift from resolvent `G : ZMod (3^N) → ℝ`. -/
noncomputable def syrLift3StepW17 (N v_min : ℕ) (p : ℝ) (G : ZMod (3 ^ N) → ℝ) :
    ZMod (3 ^ (N + 1)) → ℝ := fun u =>
  if u.val % 3 = 0 then 0
  else
    let umin : ZMod (3 ^ (N + 1)) := ((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) * u
    if umin.val % 3 = 1 then
      3 * p * G (((umin.val / 3 : ℕ) : ZMod (3 ^ N)))
    else
      3 * p * (1 - p) * G ((((2 * umin).val / 3 : ℕ) : ZMod (3 ^ N)))

private theorem isUnit_two_pow_sub_three_w17 (v_min N : ℕ) :
    IsUnit (((2 ^ v_min : ℤ) - 3 : ZMod (3 ^ N))) := by
  cases N with
  | zero =>
    change IsUnit ((((2 ^ v_min : ℤ) - 3 : ZMod 1)))
    exact isUnit_of_subsingleton _
  | succ m =>
    have h3le : 3 ≤ 3 ^ (m + 1) := by
      calc 3 = 3 ^ 1 := rfl
        _ ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hcast : (((2 ^ v_min : ℤ) - 3 : ZMod (3 ^ (m + 1)))) =
        ((2 ^ v_min + 3 ^ (m + 1) - 3 : ℕ) : ZMod (3 ^ (m + 1))) := by
      have h1 : (2 ^ v_min + 3 ^ (m + 1) - 3 : ℕ) + 3 = 2 ^ v_min + 3 ^ (m + 1) :=
        Nat.sub_add_cancel (le_trans h3le (Nat.le_add_left _ _))
      have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (m + 1)))) h1
      rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero] at hc
      push_cast at hc ⊢; linear_combination -hc
    rw [hcast]
    have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    have hnot3 : ¬(3 ∣ (2 ^ v_min + 3 ^ (m + 1) - 3)) := by
      intro hd
      have h2_3 : 3 ∣ 2 ^ v_min := by
        have hsum_dvd : 3 ∣ (2 ^ v_min + 3 ^ (m + 1) - 3) + 3 := dvd_add hd (dvd_refl 3)
        rw [Nat.sub_add_cancel (le_trans h3le (Nat.le_add_left _ _))] at hsum_dvd
        exact (Nat.dvd_add_left h3dvd).mp hsum_dvd
      have hcop : Nat.Coprime (2 ^ v_min) 3 := (by decide : Nat.Coprime 2 3).pow_left v_min
      have := Nat.dvd_gcd h2_3 (dvd_refl 3)
      rw [hcop.gcd_eq_one] at this; have := Nat.le_of_dvd (by decide) this; omega
    have hcop3 : Nat.Coprime (2 ^ v_min + 3 ^ (m + 1) - 3) 3 :=
      ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hnot3).symm
    exact (ZMod.isUnit_iff_coprime _ _).mpr (hcop3.pow_right (m + 1))

private theorem syrMod_one_neg_one_w17 (m : ℕ) : syrMod m 1 (-1 : ZMod (3 ^ m)) = -1 := by
  unfold syrMod
  rw [pow_one]
  have h2 := two_mul_inv2ModThreePow m
  calc inv2ModThreePow m * (3 * (-1 : ZMod (3 ^ m)) + 1)
      = -(2 * inv2ModThreePow m) := by ring
    _ = -1 := by rw [h2]

private theorem geomWeight_zero_gt_half_w17 {P : ℕ} (hP : 1 ≤ P) :
    (1 / 2 : ℝ) < geomWeight P ⟨0, by omega⟩ := by
  unfold geomWeight
  simp only [Nat.sub_zero]
  have h2P : 2 ^ P = 2 * 2 ^ (P - 1) := by conv_lhs => rw [show P = (P - 1) + 1 by omega, pow_succ']
  have hge1 : 1 ≤ 2 ^ (P - 1) := Nat.one_le_two_pow
  have hden_pos : (0 : ℝ) < ((2 ^ P - 1 : ℕ) : ℝ) := by
    have : 1 < 2 ^ P := by omega
    exact_mod_cast (show 0 < 2 ^ P - 1 by omega)
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
  have hcast : ((2 ^ P - 1 : ℕ) : ℝ) = 2 * ((2 ^ (P - 1) : ℕ) : ℝ) - 1 := by
    have h1 : 1 ≤ 2 ^ P := by omega
    rw [Nat.cast_sub h1, h2P]; push_cast; ring
  rw [hcast]; linarith

private theorem syrKernel_neg_one_ge_w17 (m k : ℕ) :
    (geomWeight (syrPeriod m) ⟨0, by unfold syrPeriod; positivity⟩) ^ k ≤
      syrKernel m k (-1 : ZMod (3 ^ m)) (-1 : ZMod (3 ^ m)) := by
  induction k with
  | zero => simp [syrKernel]
  | succ k ih =>
    unfold syrKernel
    have h0_mem : (⟨0, by unfold syrPeriod; positivity⟩ : Fin (syrPeriod m)) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.single_le_sum
      (f := fun r : Fin (syrPeriod m) => geomWeight (syrPeriod m) r * syrKernel m k (syrMod m (r.val + 1) (-1)) (-1))
      (fun r _ => mul_nonneg (geomWeight_nonneg _ r) (syrKernel_nonneg _ _ _ _)) h0_mem
    dsimp only at hle
    rw [zero_add, syrMod_one_neg_one_w17] at hle
    calc geomWeight (syrPeriod m) ⟨0, _⟩ ^ (k + 1)
        = geomWeight (syrPeriod m) ⟨0, _⟩ * geomWeight (syrPeriod m) ⟨0, _⟩ ^ k := by rw [pow_succ']
      _ ≤ geomWeight (syrPeriod m) ⟨0, _⟩ * syrKernel m k (-1) (-1) :=
          mul_le_mul_of_nonneg_left ih (geomWeight_nonneg _ _)
      _ ≤ _ := hle

private theorem uStar3_lift_val_w17 (v_min N : ℕ) :
    (((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) * uStar3 v_min (N + 1)).val =
      3 * (uStar3 v_min N).val + 1 := by
  let aN : ZMod (3 ^ N) := ((2 ^ v_min : ℤ) - 3 : ZMod (3 ^ N))
  let aS : ZMod (3 ^ (N + 1)) := ((2 ^ v_min : ℤ) - 3 : ZMod (3 ^ (N + 1)))
  have huN : IsUnit aN := isUnit_two_pow_sub_three_w17 v_min N
  have huS : IsUnit aS := isUnit_two_pow_sub_three_w17 v_min (N + 1)
  have haS_inv : aS * uStar3 v_min (N + 1) = 1 := ZMod.mul_inv_of_unit aS huS
  have haN_inv : aN * uStar3 v_min N = 1 := ZMod.mul_inv_of_unit aN huN
  -- Show uStar3 v_min (N + 1) projects to uStar3 v_min N mod 3^N!
  have hproj : (((uStar3 v_min (N + 1)).val : ℕ) : ZMod (3 ^ N)) = uStar3 v_min N := by
    have hred : ZMod.castHom (show 3 ^ N ∣ 3 ^ (N + 1) by rw [pow_succ']; exact dvd_mul_left _ _)
        (ZMod (3 ^ N)) (aS * uStar3 v_min (N + 1)) = 1 := by rw [haS_inv, map_one]
    rw [map_mul] at hred
    have ha_map : ZMod.castHom (show 3 ^ N ∣ 3 ^ (N + 1) by rw [pow_succ']; exact dvd_mul_left _ _)
        (ZMod (3 ^ N)) aS = aN := by
      dsimp only [aS, aN]; simp only [map_sub, map_intCast, map_ofNat]
    have hu_map : ZMod.castHom (show 3 ^ N ∣ 3 ^ (N + 1) by rw [pow_succ']; exact dvd_mul_left _ _)
        (ZMod (3 ^ N)) (uStar3 v_min (N + 1)) = (((uStar3 v_min (N + 1)).val : ℕ) : ZMod (3 ^ N)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (uStar3 v_min (N + 1))]
      rw [map_natCast]
    rw [ha_map, hu_map] at hred
    exact huN.mul_left_cancel (by rw [hred, haN_inv])
  -- Hence 3 * uStar3 v_min (N + 1) = 3 * (uStar3 v_min N).val in ZMod (3^(N+1))!
  have h3eq : (3 : ZMod (3 ^ (N + 1))) * uStar3 v_min (N + 1) =
      ((3 * (uStar3 v_min N).val : ℕ) : ZMod (3 ^ (N + 1))) := by
    have hmod : (uStar3 v_min (N + 1)).val % 3 ^ N = (uStar3 v_min N).val := by
      have hv := congrArg ZMod.val hproj
      rwa [ZMod.val_natCast] at hv
    have h3p : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
    have hdiv := Nat.div_add_mod (uStar3 v_min (N + 1)).val (3 ^ N)
    rw [hmod] at hdiv
    have hnat : 3 * (uStar3 v_min (N + 1)).val =
        3 * (uStar3 v_min N).val + 3 ^ (N + 1) * ((uStar3 v_min (N + 1)).val / 3 ^ N) := by
      calc 3 * (uStar3 v_min (N + 1)).val
          = 3 * (3 ^ N * ((uStar3 v_min (N + 1)).val / 3 ^ N) + (uStar3 v_min N).val) := by rw [hdiv]
        _ = 3 * (uStar3 v_min N).val + (3 * 3 ^ N) * ((uStar3 v_min (N + 1)).val / 3 ^ N) := by ring
        _ = _ := by rw [← h3p]
    have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (N + 1)))) hnat
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val] at hc
    simpa using hc
  -- Now 2^v_min * uStar3 (N + 1) = (aS + 3) * uStar3 (N + 1) = 1 + 3 * uStar3 (N + 1) = 3 * (uStar3 N).val + 1!
  have h2eq : ((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) * uStar3 v_min (N + 1) =
      ((3 * (uStar3 v_min N).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    have hsplit : ((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) = aS + 3 := by
      dsimp only [aS]; push_cast; ring
    rw [hsplit, add_mul, haS_inv, h3eq]; push_cast; ring
  have hlt : 3 * (uStar3 v_min N).val + 1 < 3 ^ (N + 1) := by
    have h1 := (uStar3 v_min N).val_lt
    rw [pow_succ' 3 N]; omega
  rw [h2eq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- **EXACT `L^∞` FIXED-POINT SPIKE LOCALIZATION & UNCONDITIONAL `L^q` BLOWUP DIRECTLY ON TAO'S ACTUAL `syrMeasure` (`[KK1B]`)**:
1. **Unconditional `L^∞` Spike & Exponential `L^q` Blowup on Tao's Actual `syrMeasure` (`Collatz.LogDensity`)**:
   - `∀ m : ℕ`, `(3 / 2 : ℝ) ^ m ≤ (3 : ℝ) ^ m * syrMeasure m (-1)` (and STRICT `<` for `m ≥ 1`),
   - For EVERY `q > Real.log 3 / Real.log (3 / 2)`:
     `∀ m : ℕ, ((3 / 2 : ℝ) ^ q / 3) ^ m ≤ ((3 ^ m : ℕ) : ℝ)⁻¹ * ∑ u : ZMod (3 ^ m), ((3 : ℝ) ^ m * syrMeasure m u) ^ q`
     AND `Tendsto (fun m : ℕ => ((3 ^ m : ℕ) : ℝ)⁻¹ * ∑ u : ZMod (3 ^ m), ((3 : ℝ) ^ m * syrMeasure m u) ^ q) atTop atTop`,
   - Explicit `q = 3` exponential blowup: `∀ m : ℕ, (9 / 8 : ℝ) ^ m ≤ ((3 ^ m : ℕ) : ℝ)⁻¹ * ∑ u : ZMod (3 ^ m), ((3 : ℝ) ^ m * syrMeasure m u) ^ 3`!
2. **Universal ALL-`v_min` Fixed-Point Spike (`SHIFT = -1/2`, `TRUE = -1`, `V ≥ 2 = +1`, and ALL `v_min : ℕ`)**:
   - Exact identifications: `uStar3 0 N = (((3 ^ N - 1) / 2 : ℕ) : ZMod (3 ^ N))`, `uStar3 1 N = -1`, `uStar3 2 N = 1`,
   - Exact `1`-step lift: `(((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) * uStar3 v_min (N + 1)).val = 3 * (uStar3 v_min N).val + 1`,
   - On ANY nonnegative `(v_min, p)` Syracuse density sequence `(h_N, G_N)` with `h_0 0 = 1`, `G_N ≥ h_N`, and
     `h_{N+1} = syrLift3StepW17 N v_min p G_N`:
     `∀ N, (3 * p) ^ N ≤ h_N (uStar3 v_min N)` AND `∀ q > 0, ((3 * p) ^ q / 3) ^ N ≤ ((3 ^ N : ℕ) : ℝ)⁻¹ * ∑ u, (h_N u) ^ q`!
3. **Universal `m`-Adic Spike Threshold (`∀` real `m > 1`)**:
   `2 < Real.log m / Real.log (2 * m / (m + 1))` AND `1 < (2 * m / (m + 1)) ^ q / m ↔ Real.log m / Real.log (2 * m / (m + 1)) < q`! -/
theorem exact_fixed_point_spike_localization_and_tao_syrMeasure_lq_blowup :
    ((∀ m : ℕ, (3 / 2 : ℝ) ^ m ≤ (3 : ℝ) ^ m * syrMeasure m (-1)) ∧
     (∀ m : ℕ, 1 ≤ m → (3 / 2 : ℝ) ^ m < (3 : ℝ) ^ m * syrMeasure m (-1)) ∧
     (∀ q : ℝ, Real.log 3 / Real.log (3 / 2) < q →
       (∀ m : ℕ, ((3 / 2 : ℝ) ^ q / 3) ^ m ≤
         (((3 ^ m : ℕ) : ℝ)⁻¹) * ∑ u : ZMod (3 ^ m), ((3 : ℝ) ^ m * syrMeasure m u) ^ q) ∧
       Tendsto (fun m : ℕ => (((3 ^ m : ℕ) : ℝ)⁻¹) *
         ∑ u : ZMod (3 ^ m), ((3 : ℝ) ^ m * syrMeasure m u) ^ q) atTop atTop) ∧
     (∀ m : ℕ, (9 / 8 : ℝ) ^ m ≤
       (((3 ^ m : ℕ) : ℝ)⁻¹) * ∑ u : ZMod (3 ^ m), ((3 : ℝ) ^ m * syrMeasure m u) ^ 3)) ∧
    ((∀ N : ℕ, uStar3 0 N = (((3 ^ N - 1) / 2 : ℕ) : ZMod (3 ^ N))) ∧
     (∀ N : ℕ, uStar3 1 N = (-1 : ZMod (3 ^ N))) ∧
     (∀ N : ℕ, uStar3 2 N = (1 : ZMod (3 ^ N))) ∧
     (∀ v_min N : ℕ, (((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) * uStar3 v_min (N + 1)).val =
       3 * (uStar3 v_min N).val + 1) ∧
     (∀ (v_min : ℕ) (p : ℝ) (h : (N : ℕ) → ZMod (3 ^ N) → ℝ) (G : (N : ℕ) → ZMod (3 ^ N) → ℝ),
       0 < p → p < 1 → h 0 0 = 1 →
       (∀ N u, 0 ≤ h N u) → (∀ N u, h N u ≤ G N u) →
       (∀ N, h (N + 1) = syrLift3StepW17 N v_min p (G N)) →
       (∀ N : ℕ, (3 * p) ^ N ≤ h N (uStar3 v_min N)) ∧
       (∀ q : ℝ, 0 < q → ∀ N : ℕ, ((3 * p) ^ q / 3) ^ N ≤
         (((3 ^ N : ℕ) : ℝ)⁻¹) * ∑ u : ZMod (3 ^ N), (h N u) ^ q))) ∧
    (∀ m : ℝ, 1 < m →
      2 < Real.log m / Real.log (2 * m / (m + 1)) ∧
      ∀ q : ℝ, 1 < (2 * m / (m + 1)) ^ q / m ↔ Real.log m / Real.log (2 * m / (m + 1)) < q) := by
  -- Part 1: Unconditional Tao syrMeasure L^∞ spike & L^q blowup!
  have htao_ge : ∀ m : ℕ, (3 / 2 : ℝ) ^ m ≤ (3 : ℝ) ^ m * syrMeasure m (-1) := fun m => by
    have hP : 1 ≤ syrPeriod m := by unfold syrPeriod; have : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow _ 3 (by decide); omega
    have hgw := geomWeight_zero_gt_half_w17 hP
    have hk := syrKernel_neg_one_ge_w17 m m
    have hind : syrMeasure m (-1) = syrKernel m m (-1) (-1) :=
      syrKernel_indep_of_le m m le_rfl 0 (-1) (-1)
    rw [hind]
    calc (3 / 2 : ℝ) ^ m = (3 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := by rw [← mul_pow]; ring_nf
      _ ≤ (3 : ℝ) ^ m * (geomWeight (syrPeriod m) ⟨0, by omega⟩) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hgw.le m) (by positivity)
      _ ≤ (3 : ℝ) ^ m * syrKernel m m (-1) (-1) := mul_le_mul_of_nonneg_left hk (by positivity)
  have htao_gt : ∀ m : ℕ, 1 ≤ m → (3 / 2 : ℝ) ^ m < (3 : ℝ) ^ m * syrMeasure m (-1) := fun m hm => by
    have hP : 1 ≤ syrPeriod m := by unfold syrPeriod; have : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow _ 3 (by decide); omega
    have hgw := geomWeight_zero_gt_half_w17 hP
    have hk := syrKernel_neg_one_ge_w17 m m
    have hind : syrMeasure m (-1) = syrKernel m m (-1) (-1) :=
      syrKernel_indep_of_le m m le_rfl 0 (-1) (-1)
    rw [hind]
    calc (3 / 2 : ℝ) ^ m = (3 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := by rw [← mul_pow]; ring_nf
      _ < (3 : ℝ) ^ m * (geomWeight (syrPeriod m) ⟨0, by omega⟩) ^ m :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hgw (by norm_num) (by omega)) (by positivity)
      _ ≤ (3 : ℝ) ^ m * syrKernel m m (-1) (-1) := mul_le_mul_of_nonneg_left hk (by positivity)
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have htao_lq : ∀ q : ℝ, Real.log 3 / Real.log (3 / 2) < q →
      (∀ m : ℕ, ((3 / 2 : ℝ) ^ q / 3) ^ m ≤
        (((3 ^ m : ℕ) : ℝ)⁻¹) * ∑ u : ZMod (3 ^ m), ((3 : ℝ) ^ m * syrMeasure m u) ^ q) ∧
      Tendsto (fun m : ℕ => (((3 ^ m : ℕ) : ℝ)⁻¹) *
        ∑ u : ZMod (3 ^ m), ((3 : ℝ) ^ m * syrMeasure m u) ^ q) atTop atTop := by
    intro q hq
    have hq_pos : 0 < q := lt_trans (div_pos hlog3_pos hlog32_pos) hq
    have hlb : ∀ m : ℕ, ((3 / 2 : ℝ) ^ q / 3) ^ m ≤
        (((3 ^ m : ℕ) : ℝ)⁻¹) * ∑ u : ZMod (3 ^ m), ((3 : ℝ) ^ m * syrMeasure m u) ^ q := fun m => by
      have hsingle : ((3 : ℝ) ^ m * syrMeasure m (-1)) ^ q ≤
          ∑ u : ZMod (3 ^ m), ((3 : ℝ) ^ m * syrMeasure m u) ^ q :=
        Finset.single_le_sum (fun u _ => Real.rpow_nonneg (mul_nonneg (by positivity) (syrMeasure_nonneg m u)) q)
          (Finset.mem_univ (-1 : ZMod (3 ^ m)))
      have hsp : ((3 / 2 : ℝ) ^ q) ^ m ≤ ((3 : ℝ) ^ m * syrMeasure m (-1)) ^ q := by
        rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ q) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
          mul_comm q (m : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) (htao_ge m) hq_pos.le
      calc ((3 / 2 : ℝ) ^ q / 3) ^ m
          = (((3 ^ m : ℕ) : ℝ)⁻¹) * ((3 / 2 : ℝ) ^ q) ^ m := by
            rw [div_pow, Nat.cast_pow, Nat.cast_ofNat]; ring
        _ ≤ (((3 ^ m : ℕ) : ℝ)⁻¹) * ((3 : ℝ) ^ m * syrMeasure m (-1)) ^ q :=
            mul_le_mul_of_nonneg_left hsp (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (by positivity)
    have hbase_gt1 : 1 < (3 / 2 : ℝ) ^ q / 3 := by
      rw [one_lt_div (by norm_num : (0 : ℝ) < 3), ← Real.log_lt_log_iff (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _),
        Real.log_rpow (by norm_num : (0 : ℝ) < 3 / 2)]
      exact (div_lt_iff₀ hlog32_pos).mp hq
    exact ⟨hlb, tendsto_atTop_mono hlb (tendsto_pow_atTop_atTop_of_one_lt hbase_gt1)⟩
  have htao_l3 : ∀ m : ℕ, (9 / 8 : ℝ) ^ m ≤
      (((3 ^ m : ℕ) : ℝ)⁻¹) * ∑ u : ZMod (3 ^ m), ((3 : ℝ) ^ m * syrMeasure m u) ^ 3 := fun m => by
    have hsingle : ((3 : ℝ) ^ m * syrMeasure m (-1)) ^ 3 ≤
        ∑ u : ZMod (3 ^ m), ((3 : ℝ) ^ m * syrMeasure m u) ^ 3 :=
      Finset.single_le_sum (fun u _ => pow_nonneg (mul_nonneg (by positivity) (syrMeasure_nonneg m u)) 3)
        (Finset.mem_univ (-1 : ZMod (3 ^ m)))
    calc (9 / 8 : ℝ) ^ m = (((3 ^ m : ℕ) : ℝ)⁻¹) * ((3 / 2 : ℝ) ^ m) ^ 3 := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm m 3, pow_mul, ← inv_pow, ← mul_pow]
          congr 1; norm_num
      _ ≤ (((3 ^ m : ℕ) : ℝ)⁻¹) * ((3 : ℝ) ^ m * syrMeasure m (-1)) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (htao_ge m) 3) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (by positivity)
  refine ⟨⟨htao_ge, htao_gt, htao_lq, htao_l3⟩, ?_, ?_⟩
  · -- Part 2: Universal ALL-v_min fixed-point spike!
    have hu0 : ∀ N : ℕ, uStar3 0 N = (((3 ^ N - 1) / 2 : ℕ) : ZMod (3 ^ N)) := fun N => by
      have hu := isUnit_two_pow_sub_three_w17 0 N
      have hodd : 3 ^ N % 2 = 1 := by
        have hgen : ∀ n : ℕ, 3 ^ n % 2 = 1 := fun n => by
          induction n with
          | zero => rfl
          | succ r ih => rw [pow_succ, Nat.mul_mod, ih]
        exact hgen N
      have hge1 : 1 ≤ 3 ^ N := Nat.one_le_pow N 3 (by decide)
      have h2m : 2 * ((3 ^ N - 1) / 2) = 3 ^ N - 1 := by omega
      have hmul : (((2 ^ 0 : ℤ) - 3 : ZMod (3 ^ N))) * (((3 ^ N - 1) / 2 : ℕ) : ZMod (3 ^ N)) = 1 := by
        have hc : ((2 * ((3 ^ N - 1) / 2) + 1 : ℕ) : ZMod (3 ^ N)) = 0 := by
          rw [h2m, Nat.sub_add_cancel hge1, ZMod.natCast_self]
        push_cast at hc ⊢; linear_combination -hc
      unfold uStar3
      exact hu.mul_left_cancel (by rw [ZMod.mul_inv_of_unit _ hu, hmul])
    have hu1 : ∀ N : ℕ, uStar3 1 N = (-1 : ZMod (3 ^ N)) := fun N => by
      have hu := isUnit_two_pow_sub_three_w17 1 N
      have hmul : (((2 ^ 1 : ℤ) - 3 : ZMod (3 ^ N))) * (-1 : ZMod (3 ^ N)) = 1 := by norm_num
      unfold uStar3
      exact hu.mul_left_cancel (by rw [ZMod.mul_inv_of_unit _ hu, hmul])
    have hu2 : ∀ N : ℕ, uStar3 2 N = (1 : ZMod (3 ^ N)) := fun N => by
      have hu := isUnit_two_pow_sub_three_w17 2 N
      have hmul : (((2 ^ 2 : ℤ) - 3 : ZMod (3 ^ N))) * (1 : ZMod (3 ^ N)) = 1 := by norm_num
      unfold uStar3
      exact hu.mul_left_cancel (by rw [ZMod.mul_inv_of_unit _ hu, hmul])
    refine ⟨hu0, hu1, hu2, uStar3_lift_val_w17, ?_⟩
    intro v_min p h G hp0 hp1 hh0 hh_nn hG_ge hstep
    have hspike : ∀ N : ℕ, (3 * p) ^ N ≤ h N (uStar3 v_min N) := fun N => by
      induction N with
      | zero =>
        have hz : uStar3 v_min 0 = 0 := by
          apply ZMod.val_injective
          have h1 := (uStar3 v_min 0).val_lt
          have h2 := (0 : ZMod (3 ^ 0)).val_lt
          omega
        rw [pow_zero, hz, hh0]
      | succ k ih =>
        rw [hstep k]
        unfold syrLift3StepW17
        have hlift := uStar3_lift_val_w17 v_min k
        -- Show (uStar3 v_min (k + 1)).val % 3 ≠ 0!
        have hu_nz : (uStar3 v_min (k + 1)).val % 3 ≠ 0 := by
          intro h0
          have h3dvd : 3 ∣ 3 ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
          have hmul_mod : (((2 ^ v_min : ℕ) : ZMod (3 ^ (k + 1))) * uStar3 v_min (k + 1)).val % 3 = 0 := by
            have hc : ((2 ^ v_min : ℕ) : ZMod (3 ^ (k + 1))) * uStar3 v_min (k + 1) =
                ((2 ^ v_min * (uStar3 v_min (k + 1)).val : ℕ) : ZMod (3 ^ (k + 1))) := by
              push_cast; rw [ZMod.natCast_zmod_val]
            rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.mul_mod, h0, mul_zero, Nat.zero_mod]
          rw [hlift, Nat.mul_add_mod] at hmul_mod; omega
        have humin_mod1 : (((2 ^ v_min : ℕ) : ZMod (3 ^ (k + 1))) * uStar3 v_min (k + 1)).val % 3 = 1 := by
          rw [hlift, Nat.mul_add_mod]
        have humin_div : (((((2 ^ v_min : ℕ) : ZMod (3 ^ (k + 1))) * uStar3 v_min (k + 1)).val / 3 : ℕ) : ZMod (3 ^ k)) =
            uStar3 v_min k := by
          rw [hlift, show (3 * (uStar3 v_min k).val + 1) / 3 = (uStar3 v_min k).val by omega,
            ZMod.natCast_zmod_val]
        simp only [hu_nz, humin_mod1, ↓reduceIte, humin_div]
        calc (3 * p) ^ (k + 1) = 3 * p * (3 * p) ^ k := by rw [pow_succ']
          _ ≤ 3 * p * h k (uStar3 v_min k) := mul_le_mul_of_nonneg_left ih (by positivity)
          _ ≤ 3 * p * G k (uStar3 v_min k) := mul_le_mul_of_nonneg_left (hG_ge k _) (by positivity)
    refine ⟨hspike, fun q hq N => ?_⟩
    have hsingle : (h N (uStar3 v_min N)) ^ q ≤ ∑ u : ZMod (3 ^ N), (h N u) ^ q :=
      Finset.single_le_sum (fun u _ => Real.rpow_nonneg (hh_nn N u) q) (Finset.mem_univ _)
    have hsp : ((3 * p) ^ q) ^ N ≤ (h N (uStar3 v_min N)) ^ q := by
      rw [← Real.rpow_natCast ((3 * p) ^ q) N, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3 * p),
        mul_comm q (N : ℝ), Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3 * p), Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) (hspike N) hq.le
    calc ((3 * p) ^ q / 3) ^ N
        = (((3 ^ N : ℕ) : ℝ)⁻¹) * ((3 * p) ^ q) ^ N := by rw [div_pow, Nat.cast_pow, Nat.cast_ofNat]; ring
      _ ≤ (((3 ^ N : ℕ) : ℝ)⁻¹) * (h N (uStar3 v_min N)) ^ q := mul_le_mul_of_nonneg_left hsp (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (by positivity)
  · -- Part 3: Universal m-adic spike threshold > 2!
    intro m hm
    have hm0 : 0 < m := by linarith
    have hm1 : 0 < m + 1 := by linarith
    have ha_gt1 : 1 < 2 * m / (m + 1) := by rw [one_lt_div hm1]; linarith
    have hloga_pos : 0 < Real.log (2 * m / (m + 1)) := Real.log_pos ha_gt1
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hloga_pos]
      have hsq_lt : (2 * m / (m + 1)) ^ 2 < m := by
        rw [div_pow, div_lt_iff₀ (pow_pos hm1 2)]
        have hdiff : m * (m + 1) ^ 2 - (2 * m) ^ 2 = m * (m - 1) ^ 2 := by ring
        have hpos : 0 < m * (m - 1) ^ 2 := mul_pos hm0 (sq_pos_of_pos (by linarith))
        linarith
      have hlog := Real.log_lt_log (pow_pos (by linarith) 2) hsq_lt
      rw [Real.log_pow] at hlog; norm_num at hlog; exact hlog
    · intro q
      rw [one_lt_div hm0, ← Real.log_lt_log_iff hm0 (Real.rpow_pos_of_pos (by linarith) _),
        Real.log_rpow (by linarith : 0 < 2 * m / (m + 1)), div_lt_iff₀ hloga_pos]

-- ============================================================================
-- §4. `BARRIER #20` + `[KF1]`++ EXACT JACOBI PARITY, DIAGONAL PARSEVAL
--     SHELL-RATIO IDENTITY, & `v_min`-INDEPENDENT `2`-STEP COLUMN DECOUPLING
-- ============================================================================

/-- `3`-adic geometric transfer filter `H_p^{(v_min)}(r) = p · χ(-r)^{v_min} / (1 - (1 - p) χ(-r))`. -/
noncomputable def geomFilter3W17 (b v_min : ℕ) (p : ℝ) (r : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  (p : ℂ) * (charTwoThreePow b (-r)) ^ v_min / (1 - ((1 - p : ℝ) : ℂ) * charTwoThreePow b (-r))

/-- Concrete `3`-adic shell transfer operator `T_b^{(v_min)}(p)` directly on `HEAD`'s `jacobiHadamardKernel b`. -/
noncomputable def shellTransfer3W17 (b v_min : ℕ) (p : ℝ)
    (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  let h : ZMod (2 * 3 ^ (b + 1)) := ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  jacobiHadamardKernel b k r * geomFilter3W17 b v_min p r +
    jacobiHadamardKernel b k (r + h) * geomFilter3W17 b v_min p (r + h)

/-- Concrete `2`-step shell transfer composition `(T_{b+1}^{(v_min)} T_b^{(v_min)})(k_2, r)` on primitive modes. -/
noncomputable def twoStepShellTransfer3W17 (b v_min : ℕ) (p : ℝ)
    (k2 : ZMod (3 ^ (b + 3))) (r : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  ∑ k1 ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
    shellTransfer3W17 (b + 1) v_min p k2 ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) *
      shellTransfer3W17 b v_min p k1 r

/-- Uniform primitive-shell mean `W̄_b(p)` of the exact Poisson–Parseval weight `tFourParsevalKernel p`. -/
noncomputable def meanPoissonShell3W17 (b : ℕ) (p : ℝ) : ℝ :=
  let PR := (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun k => k.val % 3 ≠ 0)
  ((PR.card : ℝ)⁻¹) *
    ∑ k ∈ PR, tFourParsevalKernel p (2 * Real.pi * (k.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))

private theorem charTwoThreePow_zero_w17 (b : ℕ) : charTwoThreePow b 0 = 1 := by
  unfold charTwoThreePow; simp

private theorem charTwoThreePow_add_w17 (b : ℕ) (x y : ZMod (2 * 3 ^ (b + 1))) :
    charTwoThreePow b (x + y) = charTwoThreePow b x * charTwoThreePow b y := by
  unfold charTwoThreePow
  rw [← Complex.exp_add]
  have hT : 0 < 2 * 3 ^ (b + 1) := by positivity
  have hv : (x + y).val = (x.val + y.val) % (2 * 3 ^ (b + 1)) := by
    have hc : x + y = ((x.val + y.val : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
  have hdiv := Nat.div_add_mod (x.val + y.val) (2 * 3 ^ (b + 1))
  have hTne : ((2 * 3 ^ (b + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hdiff : 2 * Real.pi * Complex.I * (((x.val + y.val : ℕ) : ℂ)) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) -
      2 * Real.pi * Complex.I * (((x + y).val : ℂ)) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) =
      (((((x.val + y.val) / (2 * 3 ^ (b + 1)) : ℕ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
    have hnat : ((x.val + y.val : ℕ) : ℂ) =
        ((2 * 3 ^ (b + 1) : ℕ) : ℂ) * (((x.val + y.val) / (2 * 3 ^ (b + 1)) : ℕ) : ℂ) +
        ((x + y).val : ℂ) := by
      rw [hv]; exact_mod_cast hdiv.symm
    rw [hnat, Int.cast_natCast]; field_simp [hTne]; ring
  have harg : 2 * Real.pi * Complex.I * (x.val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) +
      2 * Real.pi * Complex.I * (y.val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) =
      2 * Real.pi * Complex.I * ((x + y).val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) +
      (((((x.val + y.val) / (2 * 3 ^ (b + 1)) : ℕ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
    rw [← hdiff]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem norm_charTwoThreePow_w17 (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    ‖charTwoThreePow b x‖ = 1 := by
  unfold charTwoThreePow
  have harg : 2 * Real.pi * Complex.I * (x.val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) =
      ((2 * Real.pi * (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem conj_charTwoThreePow_w17 (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    starRingEnd ℂ (charTwoThreePow b x) = charTwoThreePow b (-x) := by
  have h1 : charTwoThreePow b (-x) * charTwoThreePow b x = 1 := by
    rw [← charTwoThreePow_add_w17, neg_add_cancel, charTwoThreePow_zero_w17]
  have h2 : starRingEnd ℂ (charTwoThreePow b x) * charTwoThreePow b x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_charTwoThreePow_w17]; norm_num
  have hne : charTwoThreePow b x ≠ 0 := by unfold charTwoThreePow; exact Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (by rw [h1, h2])

private theorem charTwoThreePow_eq_one_iff_w17 (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    charTwoThreePow b x = 1 ↔ x = 0 := by
  constructor
  · intro h
    unfold charTwoThreePow at h
    have harg : 2 * Real.pi * Complex.I * (x.val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) =
        ((2 * Real.pi * (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_add, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have hTpos : (0 : ℝ) < ((2 * 3 ^ (b + 1) : ℕ) : ℝ) := by positivity
    have hdiv : (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ) = (n : ℝ) := by
      apply mul_left_cancel₀ hpi
      calc 2 * Real.pi * ((x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ))
          = 2 * Real.pi * (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ) := by ring
        _ = (n : ℝ) * (2 * Real.pi) := by linarith
        _ = 2 * Real.pi * (n : ℝ) := by ring
    have hxn : (x.val : ℝ) = (n : ℝ) * ((2 * 3 ^ (b + 1) : ℕ) : ℝ) := (div_eq_iff hTpos.ne').mp hdiv
    have hxlt : (x.val : ℝ) < ((2 * 3 ^ (b + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr x.val_lt
    have hxnn : (0 : ℝ) ≤ (x.val : ℝ) := Nat.cast_nonneg _
    have hn0 : n = 0 := by
      have h1 : (n : ℝ) < 1 := by nlinarith
      have h2 : (0 : ℝ) ≤ (n : ℝ) := by nlinarith
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : 0 ≤ n := by exact_mod_cast h2
      omega
    rw [hn0, Int.cast_zero, zero_mul] at hxn
    have hxv : x.val = 0 := by exact_mod_cast hxn
    exact ZMod.val_injective _ (by rw [ZMod.val_zero]; exact hxv)
  · rintro rfl; exact charTwoThreePow_zero_w17 b

private theorem sum_charTwoThreePow_w17 (b : ℕ) (r : ZMod (2 * 3 ^ (b + 1))) :
    ∑ t : ZMod (2 * 3 ^ (b + 1)), charTwoThreePow b (r * t) =
      if r = 0 then ((2 * 3 ^ (b + 1) : ℕ) : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst hr; simp [charTwoThreePow_zero_w17]
  · simp only [hr, ↓reduceIte]
    have hrot : charTwoThreePow b r * ∑ t : ZMod (2 * 3 ^ (b + 1)), charTwoThreePow b (r * t) =
        ∑ t : ZMod (2 * 3 ^ (b + 1)), charTwoThreePow b (r * t) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod (2 * 3 ^ (b + 1)))) _ _ fun t => ?_
      change charTwoThreePow b r * charTwoThreePow b (r * t) = charTwoThreePow b (r * (t + 1))
      rw [← charTwoThreePow_add_w17, mul_add, mul_one, add_comm]
    have hne : charTwoThreePow b r ≠ 1 := fun h => hr ((charTwoThreePow_eq_one_iff_w17 b r).mp h)
    exact (mul_eq_zero.mp (by linear_combination hrot)).resolve_left (sub_ne_zero.mpr hne)

private theorem charTwoThreePow_half_w17 (b : ℕ) :
    charTwoThreePow b ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) = -1 := by
  unfold charTwoThreePow
  have hpos : 0 < 3 ^ (b + 1) := by positivity
  have hv : ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))).val = 3 ^ (b + 1) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 3 ^ (b + 1) < 2 * 3 ^ (b + 1))]
  rw [hv]
  have hne : ((3 ^ (b + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have harg : 2 * Real.pi * Complex.I * ((3 ^ (b + 1) : ℕ) : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) =
      Real.pi * Complex.I := by
    have h2 : ((2 * 3 ^ (b + 1) : ℕ) : ℂ) = 2 * ((3 ^ (b + 1) : ℕ) : ℂ) := by push_cast; rfl
    rw [h2]; field_simp [hne]
  rw [harg, Complex.exp_pi_mul_I]

private theorem charTwoThreePow_half_mul_w17 (b : ℕ) (t : ZMod (2 * 3 ^ (b + 1))) :
    charTwoThreePow b (-(((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) * t)) = (-1 : ℂ) ^ t.val := by
  have hneg : -((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) = ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
    rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add, show 3 ^ (b + 1) + 3 ^ (b + 1) = 2 * 3 ^ (b + 1) by ring,
      ZMod.natCast_self]
  rw [← neg_mul, hneg]
  conv_lhs => rw [← ZMod.natCast_zmod_val t]
  have hgen : ∀ n : ℕ, charTwoThreePow b (((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) * (n : ZMod (2 * 3 ^ (b + 1)))) =
      (-1 : ℂ) ^ n := fun n => by
    induction n with
    | zero => simp [charTwoThreePow_zero_w17]
    | succ r ih =>
      rw [Nat.cast_succ, mul_add, mul_one, charTwoThreePow_add_w17, ih, charTwoThreePow_half_w17, pow_succ]
  exact hgen t.val

private theorem e3_conj_w17 (m : ℕ) (x : ZMod (3 ^ m)) : starRingEnd ℂ (e3 m x) = e3 m (-x) := by
  have h1 : e3 m (-x) * e3 m x = 1 := by rw [← e3_add, neg_add_cancel, e3_zero]
  have hnorm : ‖e3 m x‖ = 1 := by
    rw [e3_eq_exp_ofReal, Complex.norm_exp_ofReal_mul_I]
  have h2 : starRingEnd ℂ (e3 m x) * e3 m x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hne : e3 m x ≠ 0 := by rw [e3_eq_exp_ofReal]; exact Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (by rw [h1, h2])

private theorem e3_eq_one_iff_w17 (m : ℕ) (x : ZMod (3 ^ m)) : e3 m x = 1 ↔ x = 0 := by
  constructor
  · intro h
    rw [e3_eq_exp_ofReal, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_add, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have hTpos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := by positivity
    have hdiv : (x.val : ℝ) / ((3 ^ m : ℕ) : ℝ) = (n : ℝ) := by
      apply mul_left_cancel₀ hpi
      calc 2 * Real.pi * ((x.val : ℝ) / ((3 ^ m : ℕ) : ℝ))
          = 2 * Real.pi * (x.val : ℝ) / ((3 ^ m : ℕ) : ℝ) := by ring
        _ = (n : ℝ) * (2 * Real.pi) := by linarith
        _ = 2 * Real.pi * (n : ℝ) := by ring
    have hxn : (x.val : ℝ) = (n : ℝ) * ((3 ^ m : ℕ) : ℝ) := (div_eq_iff hTpos.ne').mp hdiv
    have hxlt : (x.val : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_lt.mpr x.val_lt
    have hxnn : (0 : ℝ) ≤ (x.val : ℝ) := Nat.cast_nonneg _
    have hn0 : n = 0 := by
      have h1 : (n : ℝ) < 1 := by nlinarith
      have h2 : (0 : ℝ) ≤ (n : ℝ) := by nlinarith
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : 0 ≤ n := by exact_mod_cast h2
      omega
    rw [hn0, Int.cast_zero, zero_mul] at hxn
    have hxv : x.val = 0 := by exact_mod_cast hxn
    exact ZMod.val_injective _ (by rw [ZMod.val_zero]; exact hxv)
  · rintro rfl; exact e3_zero m

private theorem sum_e3_w17 (m : ℕ) (x : ZMod (3 ^ m)) :
    ∑ k : ZMod (3 ^ m), e3 m (k * x) = if x = 0 then ((3 ^ m : ℕ) : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx; simp [e3_zero]
  · simp only [hx, ↓reduceIte]
    have hrot : e3 m x * ∑ k : ZMod (3 ^ m), e3 m (k * x) = ∑ k : ZMod (3 ^ m), e3 m (k * x) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod (3 ^ m))) _ _ fun k => ?_
      change e3 m x * e3 m (k * x) = e3 m ((k + 1) * x)
      rw [← e3_add, add_mul, one_mul, add_comm]
    have hne : e3 m x ≠ 1 := fun h => hx ((e3_eq_one_iff_w17 m x).mp h)
    exact (mul_eq_zero.mp (by linear_combination hrot)).resolve_left (sub_ne_zero.mpr hne)

private theorem four_pow_three_pow_lte_w17 (r : ℕ) :
    ∃ u : ℕ, 4 ^ (3 ^ r) = 1 + 3 ^ (r + 1) * u ∧ u % 3 = 1 := by
  induction r with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ r ih =>
    obtain ⟨u, hu, hmod⟩ := ih
    refine ⟨u + 3 ^ (r + 1) * u ^ 2 + 3 ^ (2 * r + 1) * u ^ 3, ?_, ?_⟩
    · rw [pow_succ 3 r, pow_mul, hu]
      have h0 : 3 ^ (r + 2) * u = 3 * (3 ^ (r + 1) * u) := by rw [pow_succ' 3 (r + 1)]; ring
      have h1 : 3 ^ (r + 2) * (3 ^ (r + 1) * u ^ 2) = 3 * (3 ^ (r + 1) * u) ^ 2 := by
        rw [mul_pow, ← pow_mul]
        have ha : 3 ^ (r + 2) * 3 ^ (r + 1) = 3 * 3 ^ ((r + 1) * 2) := by
          rw [← pow_add, ← pow_succ']; congr 1; omega
        calc 3 ^ (r + 2) * (3 ^ (r + 1) * u ^ 2) = (3 ^ (r + 2) * 3 ^ (r + 1)) * u ^ 2 := by ring
          _ = (3 * 3 ^ ((r + 1) * 2)) * u ^ 2 := by rw [ha]
          _ = _ := by ring
      have h2 : 3 ^ (r + 2) * (3 ^ (2 * r + 1) * u ^ 3) = (3 ^ (r + 1) * u) ^ 3 := by
        rw [mul_pow, ← pow_mul]
        have hb : 3 ^ (r + 2) * 3 ^ (2 * r + 1) = 3 ^ ((r + 1) * 3) := by rw [← pow_add]; congr 1; omega
        calc 3 ^ (r + 2) * (3 ^ (2 * r + 1) * u ^ 3) = (3 ^ (r + 2) * 3 ^ (2 * r + 1)) * u ^ 3 := by ring
          _ = 3 ^ ((r + 1) * 3) * u ^ 3 := by rw [hb]
      calc (1 + 3 ^ (r + 1) * u) ^ 3
          = 1 + 3 * (3 ^ (r + 1) * u) + 3 * (3 ^ (r + 1) * u) ^ 2 + (3 ^ (r + 1) * u) ^ 3 := by ring
        _ = 1 + 3 ^ (r + 2) * u + 3 ^ (r + 2) * (3 ^ (r + 1) * u ^ 2) +
              3 ^ (r + 2) * (3 ^ (2 * r + 1) * u ^ 3) := by rw [h0, h1, h2]
        _ = _ := by ring
    · obtain ⟨c1, hc1⟩ : 3 ∣ 3 ^ (r + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
      obtain ⟨c2, hc2⟩ : 3 ∣ 3 ^ (2 * r + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
      rw [show u + 3 ^ (r + 1) * u ^ 2 + 3 ^ (2 * r + 1) * u ^ 3 = u + 3 * (c1 * u ^ 2 + c2 * u ^ 3) by
        rw [hc1, hc2]; ring, Nat.add_mul_mod_self_left, hmod]

private theorem two_pow_two_mul_three_pow_w17 (m : ℕ) :
    (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m) = 1 := by
  have h := two_pow_three_pow_eq_neg_one m
  calc (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m) = ((2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) ^ 2 := by rw [mul_comm, pow_mul]
    _ = (-1) ^ 2 := by rw [h]
    _ = 1 := by norm_num

private theorem dlogFourThreeAdic_injective_w17 (b : ℕ) :
    Function.Injective (dlogFourThreeAdic b) := by
  intro t1 t2 heq
  let e := Equiv.ofBijective (fun a : ZMod (3 ^ (b + 2)) => tFourIter (b + 2) a.val 0)
    (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 2)).2.1
  have h2eq : (2 : ZMod (3 ^ (b + 2))) ^ t1.val = (2 : ZMod (3 ^ (b + 2))) ^ t2.val := by
    have h1 : e (dlogFourThreeAdic b t1) = (2 : ZMod (3 ^ (b + 2))) ^ t1.val := e.apply_symm_apply _
    have h2 : e (dlogFourThreeAdic b t2) = (2 : ZMod (3 ^ (b + 2))) ^ t2.val := e.apply_symm_apply _
    rw [← h1, ← h2, heq]
  have h2u : IsUnit (2 : ZMod (3 ^ (b + 2))) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((by decide : Nat.Coprime 2 3).pow_right (b + 2))
  -- Show for any d < 2 * 3^(b+1), (2 : ZMod (3^(b+2)))^d = 1 ⇒ d = 0!
  have hord : ∀ d : ℕ, d < 2 * 3 ^ (b + 1) → (2 : ZMod (3 ^ (b + 2))) ^ d = 1 → d = 0 := by
    intro d hd hpow1
    by_contra hd0
    let g := Nat.gcd d (2 * 3 ^ (b + 1))
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have hg_dvd : g ∣ 2 * 3 ^ (b + 1) := Nat.gcd_dvd_right _ _
    have hg_lt : g < 2 * 3 ^ (b + 1) := lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hd
    -- Bezout gives 2^g = 1 in ZMod (3^(b+2))!
    have h2g : (2 : ZMod (3 ^ (b + 2))) ^ g = 1 := by
      have hbez := Nat.gcd_eq_gcd_ab d (2 * 3 ^ (b + 1))
      obtain ⟨u2, hu2⟩ := h2u
      have hu_d : u2 ^ d = 1 := Units.ext (by simp [hu2, hpow1])
      have hu_T : u2 ^ (2 * 3 ^ (b + 1)) = 1 := Units.ext (by simp [hu2, two_pow_two_mul_three_pow_w17 (b + 1)])
      have hu_g : u2 ^ g = 1 := by
        have hz : (u2 : (ZMod (3 ^ (b + 2)))ˣ) ^ (g : ℤ) = 1 := by
          rw [show (g : ℤ) = (d : ℤ) * Nat.gcdA d (2 * 3 ^ (b + 1)) +
              ((2 * 3 ^ (b + 1) : ℕ) : ℤ) * Nat.gcdB d (2 * 3 ^ (b + 1)) from hbez,
            zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hu_d, hu_T, one_zpow, one_zpow, one_mul]
        simpa using hz
      have := congrArg Units.val hu_g
      simpa [hu2] using this
    -- Any proper divisor g of 2 * 3^(b+1) divides either 3^(b+1) or 2 * 3^b!
    have hdiv_or : g ∣ 3 ^ (b + 1) ∨ g ∣ 2 * 3 ^ b := by
      obtain ⟨q, hq⟩ := hg_dvd
      have hq_ge2 : 2 ≤ q := by
        have : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hq; omega
        have : q ≠ 1 := fun h1 => by rw [h1, mul_one] at hq; omega
        omega
      by_cases h2q : 2 ∣ q
      · obtain ⟨r, rfl⟩ := h2q
        left; refine ⟨r, ?_⟩; linarith
      · right
        have h3q : 3 ∣ q := by
          have hq_dvd : q ∣ 2 * 3 ^ (b + 1) := ⟨g, by linarith⟩
          have hcop2 : Nat.Coprime q 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2q).symm
          have hq_3 : q ∣ 3 ^ (b + 1) := hcop2.dvd_of_dvd_mul_left hq_dvd
          obtain ⟨k, hk_le, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hq_3
          have hk1 : 1 ≤ k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            subst hk0
            simp at hq_ge2
          rw [show k = (k - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 3 _
        obtain ⟨r, rfl⟩ := h3q
        refine ⟨r, ?_⟩
        have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
        linarith
    rcases hdiv_or with ⟨r, hr⟩ | ⟨r, hr⟩
    · -- g ∣ 3^(b+1) ⇒ 2^(3^(b+1)) = 1, contradicting two_pow_three_pow_eq_neg_one!
      have h1 : (2 : ZMod (3 ^ (b + 2))) ^ (3 ^ (b + 1)) = 1 := by rw [hr, pow_mul, h2g, one_pow]
      rw [two_pow_three_pow_eq_neg_one (b + 1)] at h1
      have h20 : (2 : ZMod (3 ^ (b + 2))) = 0 := by linear_combination -h1
      have hd2 : 3 ^ (b + 2) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (3 ^ (b + 2))).mp (by simpa using h20)
      have h9 : 9 ≤ 3 ^ (b + 2) := by
        calc 9 = 3 ^ 2 := rfl
          _ ≤ 3 ^ (b + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.le_of_dvd (by decide) hd2; omega
    · -- g ∣ 2 * 3^b ⇒ 4^(3^b) = 1 mod 3^(b+2), contradicting LTE!
      have h1 : (4 : ZMod (3 ^ (b + 2))) ^ (3 ^ b) = 1 := by
        calc (4 : ZMod (3 ^ (b + 2))) ^ (3 ^ b)
            = ((2 : ZMod (3 ^ (b + 2))) ^ 2) ^ (3 ^ b) := by norm_num
          _ = (2 : ZMod (3 ^ (b + 2))) ^ (2 * 3 ^ b) := by rw [← pow_mul]
          _ = ((2 : ZMod (3 ^ (b + 2))) ^ g) ^ r := by rw [hr, pow_mul]
          _ = 1 := by rw [h2g, one_pow]
      obtain ⟨u, hu, humod⟩ := four_pow_three_pow_lte_w17 b
      have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 2)))) hu
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, h1] at hc
      have hz : ((3 ^ (b + 1) * u : ℕ) : ZMod (3 ^ (b + 2))) = 0 := by linear_combination -hc
      have hdvd : 3 ^ (b + 2) ∣ 3 ^ (b + 1) * u := (ZMod.natCast_eq_zero_iff _ _).mp hz
      rw [pow_succ 3 (b + 1)] at hdvd
      have h3u : 3 ∣ u := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3 ^ (b + 1))).mp hdvd
      omega
  rcases le_or_gt t1.val t2.val with hle | hlt
  · have hsub : (2 : ZMod (3 ^ (b + 2))) ^ (t2.val - t1.val) = 1 := by
      have h1 : (2 : ZMod (3 ^ (b + 2))) ^ t1.val * (2 : ZMod (3 ^ (b + 2))) ^ (t2.val - t1.val) =
          (2 : ZMod (3 ^ (b + 2))) ^ t1.val * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, h2eq, mul_one]
      exact (h2u.pow t1.val).mul_left_cancel h1
    have hd0 := hord (t2.val - t1.val) (by have := t2.val_lt; omega) hsub
    exact ZMod.val_injective _ (by omega)
  · have hsub : (2 : ZMod (3 ^ (b + 2))) ^ (t1.val - t2.val) = 1 := by
      have h1 : (2 : ZMod (3 ^ (b + 2))) ^ t2.val * (2 : ZMod (3 ^ (b + 2))) ^ (t1.val - t2.val) =
          (2 : ZMod (3 ^ (b + 2))) ^ t2.val * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le, ← h2eq, mul_one]
      exact (h2u.pow t2.val).mul_left_cancel h1
    have hd0 := hord (t1.val - t2.val) (by have := t1.val_lt; omega) hsub
    exact ZMod.val_injective _ (by omega)

private theorem three_mul_tFourIter_add_one_w17 (m k : ℕ) :
    (4 : ZMod (3 ^ (m + 1))) ^ k =
      ((3 * (tFourIter m k 0).val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
  induction k with
  | zero =>
    unfold tFourIter
    have h0 : (0 : ZMod (3 ^ m)).val = 0 := ZMod.val_zero
    rw [h0]; simp
  | succ k ih =>
    have hstep : tFourIter m (k + 1) 0 = 4 * tFourIter m k 0 + 1 := rfl
    set u := tFourIter m k 0
    have hval : (4 * u + 1).val = (4 * u.val + 1) % 3 ^ m := by
      have hc : 4 * u + 1 = ((4 * u.val + 1 : ℕ) : ZMod (3 ^ m)) := by push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast]
    have hdiv := Nat.div_add_mod (4 * u.val + 1) (3 ^ m)
    have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have hnat : 3 * ((4 * u.val + 1) % 3 ^ m) + 1 + 3 ^ (m + 1) * ((4 * u.val + 1) / 3 ^ m) =
        4 * (3 * u.val + 1) := by rw [h3p]; nlinarith [hdiv]
    have hcast := congrArg (fun n : ℕ => (n : ZMod (3 ^ (m + 1)))) hnat
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, Nat.cast_mul] at hcast
    rw [hstep, hval]
    calc (4 : ZMod (3 ^ (m + 1))) ^ (k + 1)
        = (4 : ZMod (3 ^ (m + 1))) * (4 : ZMod (3 ^ (m + 1))) ^ k := pow_succ' _ _
      _ = (4 : ZMod (3 ^ (m + 1))) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by rw [ih]
      _ = _ := by simpa using hcast.symm

/-- Exact shift law `u_b(t + 2 · 3^b) = u_b(t) + 3^(b+1) · 2^t` in `ZMod (3^(b+2))`! -/
private theorem dlogFourThreeAdic_shift_third_w17 (b : ℕ) (t : ZMod (2 * 3 ^ (b + 1))) :
    dlogFourThreeAdic b (t + ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1)))) =
      dlogFourThreeAdic b t + ((3 ^ (b + 1) * 2 ^ t.val : ℕ) : ZMod (3 ^ (b + 2))) := by
  let e := Equiv.ofBijective (fun a : ZMod (3 ^ (b + 2)) => tFourIter (b + 2) a.val 0)
    (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 2)).2.1
  let s : ZMod (2 * 3 ^ (b + 1)) := ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  let a1 : ZMod (3 ^ (b + 2)) := dlogFourThreeAdic b (t + s)
  let a2 : ZMod (3 ^ (b + 2)) := dlogFourThreeAdic b t + ((3 ^ (b + 1) * 2 ^ t.val : ℕ) : ZMod (3 ^ (b + 2)))
  -- Compare 4^(a1.val) and 4^(a2.val) in ZMod (3^(b+3))!
  have h4ord : (4 : ZMod (3 ^ (b + 3))) ^ (3 ^ (b + 2)) = 1 := by
    have h := two_pow_two_mul_three_pow_w17 (b + 2)
    calc (4 : ZMod (3 ^ (b + 3))) ^ (3 ^ (b + 2))
        = ((2 : ZMod (3 ^ (b + 3))) ^ 2) ^ (3 ^ (b + 2)) := by norm_num
      _ = (2 : ZMod (3 ^ (b + 3))) ^ (2 * 3 ^ (b + 2)) := by rw [← pow_mul]
      _ = 1 := h
  have h4_eq_of_t : ∀ x : ZMod (2 * 3 ^ (b + 1)),
      (4 : ZMod (3 ^ (b + 3))) ^ (dlogFourThreeAdic b x).val =
        3 * (2 : ZMod (3 ^ (b + 3))) ^ x.val + 1 := fun x => by
    have ht4 : tFourIter (b + 2) (dlogFourThreeAdic b x).val 0 = (2 : ZMod (3 ^ (b + 2))) ^ x.val :=
      e.apply_symm_apply _
    rw [three_mul_tFourIter_add_one_w17 (b + 2) (dlogFourThreeAdic b x).val, ht4]
    have hv : ((2 : ZMod (3 ^ (b + 2))) ^ x.val).val = 2 ^ x.val % 3 ^ (b + 2) := by
      have hc : (2 : ZMod (3 ^ (b + 2))) ^ x.val = ((2 ^ x.val : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; rfl
      rw [hc, ZMod.val_natCast]
    rw [hv]
    have h3p : 3 ^ (b + 3) = 3 * 3 ^ (b + 2) := pow_succ' 3 (b + 2)
    have hdiv := Nat.div_add_mod (2 ^ x.val) (3 ^ (b + 2))
    have hnat : 3 * (2 ^ x.val % 3 ^ (b + 2)) + 1 + 3 ^ (b + 3) * (2 ^ x.val / 3 ^ (b + 2)) =
        3 * 2 ^ x.val + 1 := by rw [h3p]; nlinarith [hdiv]
    have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 3)))) hnat
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hc
    push_cast at hc ⊢; exact hc
  -- Compute 4^(a1.val) = 3 * 2^(t + s).val + 1 = 3 * 2^t * 4^(3^b) + 1 = (3 * 2^t + 1) + 3^(b+2) * 2^t!
  have h4_a1 : (4 : ZMod (3 ^ (b + 3))) ^ a1.val =
      (3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val + 1) + ((3 ^ (b + 2) * 2 ^ t.val : ℕ) : ZMod (3 ^ (b + 3))) := by
    rw [h4_eq_of_t (t + s)]
    -- 2^(t + s).val ≡ 2^t * 2^(2*3^b) mod 3^(b+2), hence 3 * ... ≡ ... mod 3^(b+3)!
    have h2mod : (2 : ZMod (3 ^ (b + 2))) ^ (t + s).val =
        (2 : ZMod (3 ^ (b + 2))) ^ t.val * (2 : ZMod (3 ^ (b + 2))) ^ (2 * 3 ^ b) := by
      have hsv : s.val = 2 * 3 ^ b := by
        dsimp only [s]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [pow_succ 3 b]; nlinarith [Nat.one_le_pow b 3 (by decide)])]
      have htv : (t + s).val = (t.val + 2 * 3 ^ b) % (2 * 3 ^ (b + 1)) := by
        have hc : t + s = ((t.val + 2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
          rw [← hsv]; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        rw [hc, ZMod.val_natCast]
      rw [htv, ← pow_add (2 : ZMod (3 ^ (b + 2)))]
      set n := t.val + 2 * 3 ^ b
      conv_rhs => rw [← Nat.div_add_mod n (2 * 3 ^ (b + 1))]
      rw [pow_add (2 : ZMod (3 ^ (b + 2))), pow_mul (2 : ZMod (3 ^ (b + 2))),
        two_pow_two_mul_three_pow_w17 (b + 1), one_pow, one_mul]
    have h3mul : (3 : ZMod (3 ^ (b + 3))) * (2 : ZMod (3 ^ (b + 3))) ^ (t + s).val =
        (3 : ZMod (3 ^ (b + 3))) * ((2 : ZMod (3 ^ (b + 3))) ^ t.val * (4 : ZMod (3 ^ (b + 3))) ^ (3 ^ b)) := by
      have hmod : 2 ^ (t + s).val % 3 ^ (b + 2) = (2 ^ t.val * 4 ^ (3 ^ b)) % 3 ^ (b + 2) := by
        have hv := congrArg ZMod.val h2mod
        have hc1 : (2 : ZMod (3 ^ (b + 2))) ^ (t + s).val = ((2 ^ (t + s).val : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; rfl
        have hc2 : (2 : ZMod (3 ^ (b + 2))) ^ t.val * (2 : ZMod (3 ^ (b + 2))) ^ (2 * 3 ^ b) =
            ((2 ^ t.val * 4 ^ (3 ^ b) : ℕ) : ZMod (3 ^ (b + 2))) := by
          rw [pow_mul (2 : ZMod (3 ^ (b + 2))) 2 (3 ^ b)]; norm_num
        rw [hc1, hc2, ZMod.val_natCast, ZMod.val_natCast] at hv; exact hv
      have h3p : 3 ^ (b + 3) = 3 * 3 ^ (b + 2) := pow_succ' 3 (b + 2)
      have h3m : (3 * 2 ^ (t + s).val) % 3 ^ (b + 3) = (3 * (2 ^ t.val * 4 ^ (3 ^ b))) % 3 ^ (b + 3) := by
        rw [h3p, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod]
      have hcast : ((3 * 2 ^ (t + s).val : ℕ) : ZMod (3 ^ (b + 3))) =
          ((3 * (2 ^ t.val * 4 ^ (3 ^ b)) : ℕ) : ZMod (3 ^ (b + 3))) := by
        apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]; exact h3m
      push_cast at hcast; exact hcast
    obtain ⟨u, hu, humod⟩ := four_pow_three_pow_lte_w17 b
    have h4lte : (4 : ZMod (3 ^ (b + 3))) ^ (3 ^ b) = 1 + ((3 ^ (b + 1) * u : ℕ) : ZMod (3 ^ (b + 3))) := by
      have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 3)))) hu
      simpa using hc
    rw [h3mul, h4lte]
    have h3u : (3 : ZMod (3 ^ (b + 3))) * ((2 : ZMod (3 ^ (b + 3))) ^ t.val * ((3 ^ (b + 1) * u : ℕ) : ZMod (3 ^ (b + 3)))) =
        ((3 ^ (b + 2) * 2 ^ t.val : ℕ) : ZMod (3 ^ (b + 3))) := by
      have hnat : 3 * (2 ^ t.val * (3 ^ (b + 1) * u)) =
          3 ^ (b + 2) * 2 ^ t.val + 3 ^ (b + 3) * (2 ^ t.val * (u / 3)) := by
        have hu1 : u = 3 * (u / 3) + 1 := by have := Nat.div_add_mod u 3; omega
        have h3p1 : 3 ^ (b + 2) = 3 * 3 ^ (b + 1) := pow_succ' 3 (b + 1)
        have h3p2 : 3 ^ (b + 3) = 3 * 3 ^ (b + 2) := pow_succ' 3 (b + 2)
        calc 3 * (2 ^ t.val * (3 ^ (b + 1) * u))
            = (3 * 3 ^ (b + 1)) * 2 ^ t.val * (3 * (u / 3) + 1) := by rw [← hu1]; ring
          _ = 3 ^ (b + 2) * 2 ^ t.val + (3 * 3 ^ (b + 2)) * (2 ^ t.val * (u / 3)) := by rw [← h3p1]; ring
          _ = _ := by rw [← h3p2]
      have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 3)))) hnat
      have h30 : (3 : ZMod (3 ^ (b + 3))) ^ (b + 3) = 0 := by
        have hself := ZMod.natCast_self (3 ^ (b + 3))
        rw [Nat.cast_pow, Nat.cast_ofNat] at hself; exact hself
      push_cast at hc ⊢
      rw [h30, zero_mul, add_zero] at hc
      exact hc
    calc (3 : ZMod (3 ^ (b + 3))) * ((2 : ZMod (3 ^ (b + 3))) ^ t.val * (1 + ((3 ^ (b + 1) * u : ℕ) : ZMod (3 ^ (b + 3))))) + 1
        = (3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val + 1) +
            (3 * ((2 : ZMod (3 ^ (b + 3))) ^ t.val * ((3 ^ (b + 1) * u : ℕ) : ZMod (3 ^ (b + 3))))) := by ring
      _ = _ := by rw [h3u]
  -- Compute 4^(a2.val) = 4^(u_b(t)) * (4^(3^(b+1)))^(2^t) = (3 * 2^t + 1) + 3^(b+2) * 2^t!
  have h4_a2 : (4 : ZMod (3 ^ (b + 3))) ^ a2.val =
      (3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val + 1) + ((3 ^ (b + 2) * 2 ^ t.val : ℕ) : ZMod (3 ^ (b + 3))) := by
    have ha2_pow : (4 : ZMod (3 ^ (b + 3))) ^ a2.val =
        (4 : ZMod (3 ^ (b + 3))) ^ (dlogFourThreeAdic b t).val *
          ((4 : ZMod (3 ^ (b + 3))) ^ (3 ^ (b + 1))) ^ (2 ^ t.val) := by
      have hv : a2.val = ((dlogFourThreeAdic b t).val + 3 ^ (b + 1) * 2 ^ t.val) % 3 ^ (b + 2) := by
        have hc : a2 = (((dlogFourThreeAdic b t).val + 3 ^ (b + 1) * 2 ^ t.val : ℕ) : ZMod (3 ^ (b + 2))) := by
          dsimp only [a2]; push_cast; rw [ZMod.natCast_zmod_val]
        rw [hc, ZMod.val_natCast]
      rw [hv, ← pow_mul (4 : ZMod (3 ^ (b + 3))), ← pow_add (4 : ZMod (3 ^ (b + 3)))]
      set n := (dlogFourThreeAdic b t).val + 3 ^ (b + 1) * 2 ^ t.val
      conv_rhs => rw [← Nat.div_add_mod n (3 ^ (b + 2))]
      rw [pow_add (4 : ZMod (3 ^ (b + 3))), pow_mul (4 : ZMod (3 ^ (b + 3))), h4ord, one_pow, one_mul]
    obtain ⟨u, hu, humod⟩ := four_pow_three_pow_lte_w17 (b + 1)
    let α : ZMod (3 ^ (b + 3)) := ((3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3)))
    have h4s : (4 : ZMod (3 ^ (b + 3))) ^ (3 ^ (b + 1)) = 1 + α := by
      have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 3)))) hu
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hc
      rw [hc]; congr 1
      have hnat : 3 ^ (b + 2) * u = 3 ^ (b + 2) + 3 ^ (b + 3) * (u / 3) := by
        have hu1 : u = 3 * (u / 3) + 1 := by have := Nat.div_add_mod u 3; omega
        have h3p2 : 3 ^ (b + 3) = 3 * 3 ^ (b + 2) := pow_succ' 3 (b + 2)
        calc 3 ^ (b + 2) * u = 3 ^ (b + 2) * (3 * (u / 3) + 1) := by rw [← hu1]
          _ = 3 ^ (b + 2) + (3 * 3 ^ (b + 2)) * (u / 3) := by ring
          _ = _ := by rw [← h3p2]
      have hc2 := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 3)))) hnat
      rw [Nat.cast_add, Nat.cast_mul (3 ^ (b + 3)), ZMod.natCast_self, zero_mul, add_zero] at hc2
      dsimp only [α]; exact hc2
    have h3α : (3 : ZMod (3 ^ (b + 3))) * α = 0 := by
      dsimp only [α]
      rw [show (3 : ZMod (3 ^ (b + 3))) = ((3 : ℕ) : ZMod (3 ^ (b + 3))) by rfl,
        ← Nat.cast_mul, ← pow_succ' 3 (b + 2), ZMod.natCast_self]
    have hα2 : α ^ 2 = 0 := by
      have hdvd : 3 ^ (b + 3) ∣ 3 ^ (b + 2) * 3 ^ (b + 2) := by
        rw [← pow_add]; exact Nat.pow_dvd_pow 3 (by omega)
      obtain ⟨q, hq⟩ := hdvd
      have hc : α ^ 2 = ((3 ^ (b + 3) * q : ℕ) : ZMod (3 ^ (b + 3))) := by
        dsimp only [α]; rw [sq, ← Nat.cast_mul, hq]
      rw [hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have h1α_pow : ∀ c : ℕ, (1 + α) ^ c = 1 + (c : ZMod (3 ^ (b + 3))) * α := fun c => by
      induction c with
      | zero => simp
      | succ r ih =>
        rw [pow_succ (1 + α) r, ih]
        calc (1 + (r : ZMod (3 ^ (b + 3))) * α) * (1 + α)
            = 1 + ((r + 1 : ℕ) : ZMod (3 ^ (b + 3))) * α + (r : ZMod (3 ^ (b + 3))) * α ^ 2 := by push_cast; ring
          _ = 1 + ((r + 1 : ℕ) : ZMod (3 ^ (b + 3))) * α := by rw [hα2, mul_zero, add_zero]
    rw [ha2_pow, h4_eq_of_t t, h4s, h1α_pow (2 ^ t.val)]
    have hcross : (3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val) * (((2 ^ t.val : ℕ) : ZMod (3 ^ (b + 3))) * α) = 0 := by
      calc (3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val) * (((2 ^ t.val : ℕ) : ZMod (3 ^ (b + 3))) * α)
          = (2 : ZMod (3 ^ (b + 3))) ^ t.val * ((2 ^ t.val : ℕ) : ZMod (3 ^ (b + 3))) * (3 * α) := by ring
        _ = 0 := by rw [h3α, mul_zero]
    have hterm : ((2 ^ t.val : ℕ) : ZMod (3 ^ (b + 3))) * α =
        ((3 ^ (b + 2) * 2 ^ t.val : ℕ) : ZMod (3 ^ (b + 3))) := by
      dsimp only [α]; push_cast; ring
    calc (3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val + 1) * (1 + ((2 ^ t.val : ℕ) : ZMod (3 ^ (b + 3))) * α)
        = (3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val + 1) + ((2 ^ t.val : ℕ) : ZMod (3 ^ (b + 3))) * α +
            (3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val) * (((2 ^ t.val : ℕ) : ZMod (3 ^ (b + 3))) * α) := by ring
      _ = _ := by rw [hcross, add_zero, hterm]
  -- Deduce e a1 = e a2 from 4^(a1.val) = 4^(a2.val) in ZMod (3^(b+3)), hence a1 = a2!
  have h4eq : (4 : ZMod (3 ^ (b + 3))) ^ a1.val = (4 : ZMod (3 ^ (b + 3))) ^ a2.val := by rw [h4_a1, h4_a2]
  rw [three_mul_tFourIter_add_one_w17 (b + 2) a1.val, three_mul_tFourIter_add_one_w17 (b + 2) a2.val] at h4eq
  have hlt1 : 3 * (tFourIter (b + 2) a1.val 0).val + 1 < 3 ^ (b + 3) := by
    have := (tFourIter (b + 2) a1.val 0).val_lt; rw [pow_succ' 3 (b + 2)]; omega
  have hlt2 : 3 * (tFourIter (b + 2) a2.val 0).val + 1 < 3 ^ (b + 3) := by
    have := (tFourIter (b + 2) a2.val 0).val_lt; rw [pow_succ' 3 (b + 2)]; omega
  have hv := congrArg ZMod.val h4eq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
  have hv' : (tFourIter (b + 2) a1.val 0).val = (tFourIter (b + 2) a2.val 0).val := by omega
  have ht4_eq : e a1 = e a2 := ZMod.val_injective _ hv'
  exact e.injective ht4_eq

private theorem jacobi_zero_leakage_w17 (b : ℕ) (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1)))
    (hk : k.val % 3 = 0) (hr : r.val % 3 ≠ 0) :
    jacobiHadamardKernel b k r = 0 := by
  unfold jacobiHadamardKernel
  suffices hsum : ∑ t : ZMod (2 * 3 ^ (b + 1)),
      e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)) = 0 by
    rw [hsum, mul_zero]
  let s : ZMod (2 * 3 ^ (b + 1)) := ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  have hk3 : k * ((3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) = 0 := by
    have hnat : k.val * 3 ^ (b + 1) = 3 ^ (b + 2) * (k.val / 3) := by
      have h3p : 3 ^ (b + 2) = 3 * 3 ^ (b + 1) := pow_succ' 3 (b + 1)
      have hdiv := Nat.div_add_mod k.val 3
      calc k.val * 3 ^ (b + 1) = (3 * (k.val / 3) + k.val % 3) * 3 ^ (b + 1) := by rw [hdiv]
        _ = (3 * 3 ^ (b + 1)) * (k.val / 3) := by rw [hk]; ring
        _ = _ := by rw [← h3p]
    have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 2)))) hnat
    rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul] at hc
    exact hc
  have hrot : charTwoThreePow b (-(r * s)) *
      ∑ t : ZMod (2 * 3 ^ (b + 1)), e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)) =
      ∑ t : ZMod (2 * 3 ^ (b + 1)), e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun t => ?_
    change charTwoThreePow b (-(r * s)) * (e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t))) =
      e3 (b + 2) (k * dlogFourThreeAdic b (t + s)) * charTwoThreePow b (-(r * (t + s)))
    rw [dlogFourThreeAdic_shift_third_w17, mul_add]
    have hzero : k * ((3 ^ (b + 1) * 2 ^ t.val : ℕ) : ZMod (3 ^ (b + 2))) = 0 := by
      rw [Nat.cast_mul, ← mul_assoc, hk3, zero_mul]
    rw [hzero, add_zero, mul_add, neg_add, charTwoThreePow_add_w17]; ring
  have hne : charTwoThreePow b (-(r * s)) ≠ 1 := by
    intro h1
    have h0 := (charTwoThreePow_eq_one_iff_w17 b (-(r * s))).mp h1
    have hrs0 : r * s = 0 := neg_eq_zero.mp h0
    have hcast : ((r.val * (2 * 3 ^ b) : ℕ) : ZMod (2 * 3 ^ (b + 1))) = 0 := by
      dsimp only [s] at hrs0; rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact hrs0
    have hdvd : 2 * 3 ^ (b + 1) ∣ r.val * (2 * 3 ^ b) := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have h3p : 2 * 3 ^ (b + 1) = 3 * (2 * 3 ^ b) := by rw [pow_succ' 3 b]; ring
    have hdvd' : 3 * (2 * 3 ^ b) ∣ r.val * (2 * 3 ^ b) := h3p ▸ hdvd
    have h3r : 3 ∣ r.val := (Nat.mul_dvd_mul_iff_right (by positivity : 0 < 2 * 3 ^ b)).mp hdvd'
    omega
  exact (mul_eq_zero.mp (by linear_combination hrot)).resolve_left (sub_ne_zero.mpr hne)

/-- Exact half-period parity law: `J_b(k, r + 3^(b+1)) = ± J_b(k, r)` according to `k % 3 = r % 3`! -/
private theorem jacobi_half_parity_w17 (b : ℕ) (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1)))
    (_hk : k.val % 3 ≠ 0) (hr : r.val % 3 ≠ 0) :
    jacobiHadamardKernel b k (r + ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))) =
      (if k.val % 3 = r.val % 3 then (1 : ℂ) else (-1 : ℂ)) * jacobiHadamardKernel b k r := by
  let h : ZMod (2 * 3 ^ (b + 1)) := ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  let s : ZMod (2 * 3 ^ (b + 1)) := ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  let sgn : ℂ := if k.val % 3 = r.val % 3 then 1 else -1
  -- Show J_b(k, r + h) - sgn * J_b(k, r) = 0!
  suffices hdiff : jacobiHadamardKernel b k (r + h) - sgn * jacobiHadamardKernel b k r = 0 by
    linear_combination hdiff
  unfold jacobiHadamardKernel
  rw [← mul_assoc, mul_comm sgn _, mul_assoc, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  suffices hsum : ∑ t : ZMod (2 * 3 ^ (b + 1)),
      (e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-((r + h) * t)) -
       sgn * (e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)))) = 0 by
    rw [hsum, mul_zero]
  have hterm : ∀ t : ZMod (2 * 3 ^ (b + 1)),
      e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-((r + h) * t)) -
        sgn * (e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t))) =
      ((-1 : ℂ) ^ t.val - sgn) * (e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t))) := fun t => by
    rw [add_mul, neg_add, charTwoThreePow_add_w17, charTwoThreePow_half_mul_w17]; ring
  simp_rw [hterm]
  -- Every term with (-1)^t - sgn ≠ 0 has fixed parity of t, hence fixed 2^t % 3 = c ∈ {1, 2}!
  let c : ℕ := if k.val % 3 = r.val % 3 then 2 else 1
  let ω : ℂ := e3 (b + 2) (k * ((3 ^ (b + 1) * c : ℕ) : ZMod (3 ^ (b + 2)))) * charTwoThreePow b (-(r * s))
  have h2_mod3 : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := fun n => by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hm : m % 2 = 0
      · simp only [hm, show ¬((m + 1) % 2 = 0) by omega, ↓reduceIte]
      · simp only [hm, show (m + 1) % 2 = 0 by omega, ↓reduceIte]
  have hshift_par : ∀ t : ZMod (2 * 3 ^ (b + 1)), (t + s).val % 2 = t.val % 2 := fun t => by
    have h2dvd : 2 ∣ 2 * 3 ^ (b + 1) := dvd_mul_right 2 _
    have hsv : s.val = 2 * 3 ^ b := by
      dsimp only [s]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [pow_succ 3 b]; nlinarith [Nat.one_le_pow b 3 (by decide)])]
    have htv : (t + s).val = (t.val + 2 * 3 ^ b) % (2 * 3 ^ (b + 1)) := by
      have hc : t + s = ((t.val + 2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
        rw [← hsv]; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast]
    rw [htv, Nat.mod_mod_of_dvd _ h2dvd, Nat.add_mul_mod_self_left]
  have hrot : ω * ∑ t : ZMod (2 * 3 ^ (b + 1)),
        ((-1 : ℂ) ^ t.val - sgn) * (e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t))) =
      ∑ t : ZMod (2 * 3 ^ (b + 1)),
        ((-1 : ℂ) ^ t.val - sgn) * (e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t))) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun t => ?_
    change ω * (((-1 : ℂ) ^ t.val - sgn) * (e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)))) =
      ((-1 : ℂ) ^ (t + s).val - sgn) * (e3 (b + 2) (k * dlogFourThreeAdic b (t + s)) * charTwoThreePow b (-(r * (t + s))))
    have hneg1_eq : (-1 : ℂ) ^ (t + s).val = (-1 : ℂ) ^ t.val := by
      have hpar := hshift_par t
      rcases Nat.even_or_odd t.val with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h1 : Even (t + s).val := Nat.even_iff.mpr (by omega)
        rw [Even.neg_one_pow h1, Even.neg_one_pow ⟨m, hm⟩]
      · have h1 : Odd (t + s).val := Nat.odd_iff.mpr (by omega)
        rw [Odd.neg_one_pow h1, Odd.neg_one_pow ⟨m, hm⟩]
    rw [hneg1_eq]
    by_cases hcoeff : (-1 : ℂ) ^ t.val - sgn = 0
    · simp only [hcoeff, zero_mul, mul_zero]
    · -- Surviving term: (-1)^t ≠ sgn ⇒ 2^t % 3 = c!
      have h2t_c : 2 ^ t.val % 3 = c := by
        rw [h2_mod3 t.val]
        by_cases hkr : k.val % 3 = r.val % 3
        · have hsgn1 : sgn = 1 := by dsimp only [sgn]; simp [hkr]
          have hc2 : c = 2 := by dsimp only [c]; simp [hkr]
          rw [hc2]
          have ht_odd : ¬(t.val % 2 = 0) := by
            intro hev; have h1 : (-1 : ℂ) ^ t.val = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
            exact hcoeff (by rw [h1, hsgn1, sub_self])
          simp [ht_odd]
        · have hsgnm : sgn = -1 := by dsimp only [sgn]; simp [hkr]
          have hc1 : c = 1 := by dsimp only [c]; simp [hkr]
          rw [hc1]
          have ht_ev : t.val % 2 = 0 := by
            by_contra hodd; have h1 : (-1 : ℂ) ^ t.val = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
            exact hcoeff (by rw [h1, hsgnm, sub_self])
          simp [ht_ev]
      have h3c : ((3 ^ (b + 1) * 2 ^ t.val : ℕ) : ZMod (3 ^ (b + 2))) =
          ((3 ^ (b + 1) * c : ℕ) : ZMod (3 ^ (b + 2))) := by
        apply ZMod.val_injective
        rw [ZMod.val_natCast, ZMod.val_natCast, pow_succ 3 (b + 1), Nat.mul_mod_mul_left,
          Nat.mul_mod_mul_left, h2t_c, show c % 3 = c by dsimp only [c]; split_ifs <;> decide]
      rw [dlogFourThreeAdic_shift_third_w17, h3c, mul_add, e3_add, mul_add, neg_add, charTwoThreePow_add_w17]
      dsimp only [ω]; ring
  -- Show ω ≠ 1 (since ω = exp(2πi/3 * (k * c - r)) and 3 ∤ (k * c - r))!
  have hω_ne : ω ≠ 1 := by
    intro h1
    have hω_exp : ω = Complex.exp (2 * Real.pi * Complex.I * (((k.val * c : ℤ) - (r.val : ℤ) : ℤ) : ℂ) / 3) := by
      dsimp only [ω, s]
      have he1 : e3 (b + 2) (k * ((3 ^ (b + 1) * c : ℕ) : ZMod (3 ^ (b + 2)))) =
          Complex.exp (2 * Real.pi * Complex.I * ((k.val * c : ℕ) : ℂ) / 3) := by
        rw [e3_eq_exp_ofReal]
        have hval : (k * ((3 ^ (b + 1) * c : ℕ) : ZMod (3 ^ (b + 2)))).val =
            3 ^ (b + 1) * ((k.val * c) % 3) := by
          have hc : k * ((3 ^ (b + 1) * c : ℕ) : ZMod (3 ^ (b + 2))) =
              ((3 ^ (b + 1) * (k.val * c) : ℕ) : ZMod (3 ^ (b + 2))) := by
            push_cast; rw [ZMod.natCast_zmod_val]; ring
          have hmod := Nat.mul_mod_mul_left (3 ^ (b + 1)) (k.val * c) 3
          rw [← pow_succ 3 (b + 1)] at hmod
          rw [hc, ZMod.val_natCast, hmod]
        rw [hval]
        have h3ne : ((3 ^ (b + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        have hdiv := Nat.div_add_mod (k.val * c) 3
        have harg : ((2 * Real.pi * ((3 ^ (b + 1) * ((k.val * c) % 3) : ℕ) : ℝ) / ((3 ^ (b + 2) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I =
            2 * Real.pi * Complex.I * ((k.val * c : ℕ) : ℂ) / 3 +
            ((-(((k.val * c) / 3 : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have hnat : ((k.val * c : ℕ) : ℂ) = 3 * (((k.val * c) / 3 : ℕ) : ℂ) + (((k.val * c) % 3 : ℕ) : ℂ) := by
            exact_mod_cast hdiv.symm
          have h3p : ((3 ^ (b + 2) : ℕ) : ℂ) = 3 * ((3 ^ (b + 1) : ℕ) : ℂ) := by
            rw [pow_succ' 3 (b + 1)]; push_cast; ring
          rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
            Complex.ofReal_natCast, Complex.ofReal_natCast, Int.cast_neg, Int.cast_natCast,
            h3p, hnat, Nat.cast_mul]
          field_simp [h3ne]; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have he2 : charTwoThreePow b (-(r * ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))))) =
          Complex.exp (2 * Real.pi * Complex.I * (-(r.val : ℂ)) / 3) := by
        rw [← conj_charTwoThreePow_w17]
        unfold charTwoThreePow
        rw [← Complex.exp_conj]
        have hval : (r * ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1)))).val =
            (2 * 3 ^ b) * (r.val % 3) := by
          have hc : r * ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))) =
              (((2 * 3 ^ b) * r.val : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
            push_cast; rw [ZMod.natCast_zmod_val]; ring
          have hmod := Nat.mul_mod_mul_left (2 * 3 ^ b) r.val 3
          rw [show (2 * 3 ^ b) * 3 = 2 * 3 ^ (b + 1) by rw [pow_succ 3 b]; ring] at hmod
          rw [hc, ZMod.val_natCast, hmod]
        rw [hval]
        have h23ne : ((2 * 3 ^ b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        have hdiv := Nat.div_add_mod r.val 3
        have harg : starRingEnd ℂ (2 * Real.pi * Complex.I * (((2 * 3 ^ b * (r.val % 3) : ℕ) : ℂ)) /
              ((2 * 3 ^ (b + 1) : ℕ) : ℂ)) =
            2 * Real.pi * Complex.I * (-(r.val : ℂ)) / 3 +
            ((((r.val / 3 : ℕ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
          simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
          have hnat : (r.val : ℂ) = 3 * ((r.val / 3 : ℕ) : ℂ) + ((r.val % 3 : ℕ) : ℂ) := by
            exact_mod_cast hdiv.symm
          have h3p : ((2 * 3 ^ (b + 1) : ℕ) : ℂ) = 3 * ((2 * 3 ^ b : ℕ) : ℂ) := by
            rw [pow_succ' 3 b]; push_cast; ring
          rw [h3p, hnat, Int.cast_natCast]; push_cast; field_simp [h23ne]; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [he1, he2, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hω_exp, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have him := congrArg Complex.im hn
    have hre : ((k.val * c : ℤ) - (r.val : ℤ) : ℝ) / 3 = (n : ℝ) := by
      have harg : 2 * Real.pi * Complex.I * ((((k.val * c : ℤ) - (r.val : ℤ) : ℤ) : ℂ)) / 3 =
          ((2 * Real.pi * (((k.val * c : ℤ) - (r.val : ℤ) : ℝ) / 3) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg] at hn
      have him2 := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_add, Complex.intCast_re, Complex.intCast_im,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him2
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      apply mul_left_cancel₀ hpi; linarith
    have hZ : (k.val * c : ℤ) - (r.val : ℤ) = 3 * n := by
      have hR : ((k.val * c : ℤ) - (r.val : ℤ) : ℝ) = (3 * n : ℝ) := by linarith
      exact_mod_cast hR
    have hmod3 : ((k.val * c : ℤ) - (r.val : ℤ)) % 3 = 0 := by rw [hZ]; omega
    dsimp only [c] at hmod3
    by_cases hkr : k.val % 3 = r.val % 3
    · simp only [hkr, ↓reduceIte] at hmod3; omega
    · simp only [hkr, ↓reduceIte] at hmod3; omega
  exact (mul_eq_zero.mp (by linear_combination hrot)).resolve_left (sub_ne_zero.mpr hω_ne)

private theorem jacobi_col_orthog_w17 (b : ℕ) (r1 r2 : ZMod (2 * 3 ^ (b + 1)))
    (_hr1 : r1.val % 3 ≠ 0) (hr2 : r2.val % 3 ≠ 0) :
    ∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
      starRingEnd ℂ (jacobiHadamardKernel b k r1) * jacobiHadamardKernel b k r2 =
    if r1 = r2 then ((3 / 2 : ℝ) : ℂ) else 0 := by
  -- Extend sum from PR_{b+2} to all of ZMod (3^(b+2)) via zero-leakage!
  have hext : ∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
        starRingEnd ℂ (jacobiHadamardKernel b k r1) * jacobiHadamardKernel b k r2 =
      ∑ k : ZMod (3 ^ (b + 2)),
        starRingEnd ℂ (jacobiHadamardKernel b k r1) * jacobiHadamardKernel b k r2 := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    have hk0 : k.val % 3 = 0 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega
    rw [jacobi_zero_leakage_w17 b k r2 hk0 hr2, mul_zero]
  rw [hext]
  let T : ℕ := 2 * 3 ^ (b + 1)
  let M : ℕ := 3 ^ (b + 2)
  have hTne : ((T : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hexp : ∀ k : ZMod M, starRingEnd ℂ (jacobiHadamardKernel b k r1) * jacobiHadamardKernel b k r2 =
      ((((T : ℕ) : ℂ) ^ 2)⁻¹) * ∑ t1 : ZMod T, ∑ t2 : ZMod T,
        e3 (b + 2) (k * (dlogFourThreeAdic b t2 - dlogFourThreeAdic b t1)) *
          charTwoThreePow b (r1 * t1 - r2 * t2) := fun k => by
    unfold jacobiHadamardKernel
    rw [map_mul, map_inv₀, map_natCast, map_sum, sq, mul_inv]
    calc ((((T : ℕ) : ℂ)⁻¹) * ∑ t1 : ZMod T, starRingEnd ℂ (e3 (b + 2) (k * dlogFourThreeAdic b t1) * charTwoThreePow b (-(r1 * t1)))) *
          ((((T : ℕ) : ℂ)⁻¹) * ∑ t2 : ZMod T, e3 (b + 2) (k * dlogFourThreeAdic b t2) * charTwoThreePow b (-(r2 * t2)))
        = ((((T : ℕ) : ℂ)⁻¹) * (((T : ℕ) : ℂ)⁻¹)) *
            ((∑ t1 : ZMod T, starRingEnd ℂ (e3 (b + 2) (k * dlogFourThreeAdic b t1) * charTwoThreePow b (-(r1 * t1)))) *
             (∑ t2 : ZMod T, e3 (b + 2) (k * dlogFourThreeAdic b t2) * charTwoThreePow b (-(r2 * t2)))) := by ring
      _ = _ := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t2 _ => ?_
          rw [map_mul, e3_conj_w17, conj_charTwoThreePow_w17, neg_neg]
          calc e3 (b + 2) (-(k * dlogFourThreeAdic b t1)) * charTwoThreePow b (r1 * t1) *
                (e3 (b + 2) (k * dlogFourThreeAdic b t2) * charTwoThreePow b (-(r2 * t2)))
              = (e3 (b + 2) (-(k * dlogFourThreeAdic b t1)) * e3 (b + 2) (k * dlogFourThreeAdic b t2)) *
                (charTwoThreePow b (r1 * t1) * charTwoThreePow b (-(r2 * t2))) := by ring
            _ = _ := by rw [← e3_add, ← charTwoThreePow_add_w17]; congr 2 <;> ring
  simp_rw [hexp, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ t1 : ZMod T,
      ∑ k : ZMod M, ∑ t2 : ZMod T,
        e3 (b + 2) (k * (dlogFourThreeAdic b t2 - dlogFourThreeAdic b t1)) *
          charTwoThreePow b (r1 * t1 - r2 * t2) =
      ((M : ℕ) : ℂ) * charTwoThreePow b ((r1 - r2) * t1) := fun t1 => by
    rw [Finset.sum_comm]
    have h2 : ∀ t2 : ZMod T,
        ∑ k : ZMod M, e3 (b + 2) (k * (dlogFourThreeAdic b t2 - dlogFourThreeAdic b t1)) *
          charTwoThreePow b (r1 * t1 - r2 * t2) =
        if t2 = t1 then ((M : ℕ) : ℂ) * charTwoThreePow b ((r1 - r2) * t1) else 0 := fun t2 => by
      rw [← Finset.sum_mul, sum_e3_w17]
      have hiff : dlogFourThreeAdic b t2 - dlogFourThreeAdic b t1 = 0 ↔ t2 = t1 := by
        rw [sub_eq_zero]
        exact ⟨fun h => dlogFourThreeAdic_injective_w17 b h, fun h => h ▸ rfl⟩
      by_cases ht : t2 = t1
      · subst ht; simp only [hiff.mpr rfl, ↓reduceIte]; congr 2; ring
      · have hne : dlogFourThreeAdic b t2 - dlogFourThreeAdic b t1 ≠ 0 := fun h => ht (hiff.mp h)
        simp only [ht, hne, ↓reduceIte, zero_mul]
    simp_rw [h2]
    rw [Finset.sum_ite_eq' Finset.univ t1]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl fun t1 _ => hinner t1, ← Finset.mul_sum, sum_charTwoThreePow_w17]
  by_cases hrr : r1 = r2
  · subst hrr
    simp only [sub_self, ↓reduceIte]
    have hMT : (2 : ℂ) * ((M : ℕ) : ℂ) = 3 * ((T : ℕ) : ℂ) := by
      dsimp only [M, T]; rw [pow_succ' 3 (b + 1)]; push_cast; ring
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp [hTne]
    dsimp only [T] at hMT ⊢
    linear_combination hMT * ((2 * 3 ^ (b + 1) : ℕ) : ℂ)
  · have hsub : r1 - r2 ≠ 0 := sub_ne_zero.mpr hrr
    simp only [hrr, hsub, ↓reduceIte, mul_zero]

private theorem geomFilter_sum_sq_eq_poisson_w17 (b v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (r : ZMod (2 * 3 ^ (b + 1))) :
    (3 / 2 : ℝ) * (‖geomFilter3W17 b v_min p r‖ ^ 2 +
      ‖geomFilter3W17 b v_min p (r + ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))))‖ ^ 2) =
    tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) := by
  let q : ℝ := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  let z : ℂ := charTwoThreePow b (-r)
  have hz_norm : ‖z‖ = 1 := norm_charTwoThreePow_w17 b (-r)
  have hzh : charTwoThreePow b (-(r + ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))))) = -z := by
    rw [neg_add, charTwoThreePow_add_w17]
    have hneg : -((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) = ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
      rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add, show 3 ^ (b + 1) + 3 ^ (b + 1) = 2 * 3 ^ (b + 1) by ring,
        ZMod.natCast_self]
    rw [hneg, charTwoThreePow_half_w17]; dsimp only [z]; ring
  have hnorm1 : ‖geomFilter3W17 b v_min p r‖ ^ 2 = p ^ 2 / ‖1 - (q : ℂ) * z‖ ^ 2 := by
    unfold geomFilter3W17
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0.le, norm_pow, hz_norm, one_pow, mul_one, div_pow]
  have hnorm2 : ‖geomFilter3W17 b v_min p (r + ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))))‖ ^ 2 =
      p ^ 2 / ‖1 + (q : ℂ) * z‖ ^ 2 := by
    unfold geomFilter3W17
    rw [hzh, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0.le, norm_pow, norm_neg,
      hz_norm, one_pow, mul_one, div_pow, show 1 - (q : ℂ) * -z = 1 + (q : ℂ) * z by ring]
  have hd1_ne : ‖1 - (q : ℂ) * z‖ ≠ 0 := by
    have hne : 1 - (q : ℂ) * z ≠ 0 := by
      intro h0; have : (q : ℂ) * z = 1 := by linear_combination -h0
      have hn := congrArg norm this
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le, hz_norm, mul_one, norm_one] at hn; linarith
    exact (norm_pos_iff.mpr hne).ne'
  have hd2_ne : ‖1 + (q : ℂ) * z‖ ≠ 0 := by
    have hne : 1 + (q : ℂ) * z ≠ 0 := by
      intro h0; have : (q : ℂ) * z = -1 := by linear_combination h0
      have hn := congrArg norm this
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le, hz_norm, mul_one, norm_neg, norm_one] at hn; linarith
    exact (norm_pos_iff.mpr hne).ne'
  have hd1_pos : 0 < ‖1 - (q : ℂ) * z‖ ^ 2 := sq_pos_of_ne_zero hd1_ne
  have hd2_pos : 0 < ‖1 + (q : ℂ) * z‖ ^ 2 := sq_pos_of_ne_zero hd2_ne
  -- Parallelogram identity: ‖1 - qz‖^2 + ‖1 + qz‖^2 = 2(1 + q^2) and ‖1 - qz‖^2 * ‖1 + qz‖^2 = ‖1 - q^2 z^2‖^2!
  have hpar : ‖1 - (q : ℂ) * z‖ ^ 2 + ‖1 + (q : ℂ) * z‖ ^ 2 = 2 * (1 + q ^ 2) := by
    have hC : ((‖1 - (q : ℂ) * z‖ ^ 2 + ‖1 + (q : ℂ) * z‖ ^ 2 : ℝ) : ℂ) = ((2 * (1 + q ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.mul_conj, ← Complex.mul_conj]
      simp only [map_sub, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_ofNat]
      have hzz : z * starRingEnd ℂ z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]; norm_num
      linear_combination (2 * (q : ℂ) ^ 2) * hzz
    exact Complex.ofReal_injective hC
  have hprod : ‖1 - (q : ℂ) * z‖ ^ 2 * ‖1 + (q : ℂ) * z‖ ^ 2 =
      1 - 2 * q ^ 2 * Real.cos (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) + q ^ 4 := by
    have h1 : ‖1 - (q : ℂ) * z‖ ^ 2 * ‖1 + (q : ℂ) * z‖ ^ 2 = ‖1 - (q ^ 2 : ℂ) * z ^ 2‖ ^ 2 := by
      rw [← mul_pow, ← norm_mul]; congr 2; ring
    rw [h1]
    have hz2 : z ^ 2 = Complex.exp (-(2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ) : ℝ) * Complex.I) := by
      dsimp only [z]
      rw [← conj_charTwoThreePow_w17]
      unfold charTwoThreePow
      rw [sq, ← Complex.exp_conj, ← Complex.exp_add]
      have harg : starRingEnd ℂ (2 * Real.pi * Complex.I * (r.val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ)) +
          starRingEnd ℂ (2 * Real.pi * Complex.I * (r.val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ)) =
          -(2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ) : ℝ) * Complex.I := by
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
        have h2 : ((2 * 3 ^ (b + 1) : ℕ) : ℂ) = 2 * ((3 ^ (b + 1) : ℕ) : ℂ) := by push_cast; rfl
        have hne : ((3 ^ (b + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        rw [h2]; push_cast; field_simp [hne]; ring
      rw [harg]
    have hC : ((‖1 - (q ^ 2 : ℂ) * z ^ 2‖ ^ 2 : ℝ) : ℂ) =
        ((1 - 2 * q ^ 2 * Real.cos (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) + q ^ 4 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      simp only [map_sub, map_one, map_mul, map_pow, Complex.conj_ofReal]
      have hzz : z ^ 2 * starRingEnd ℂ z ^ 2 = 1 := by
        rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]; norm_num
      have hsum : z ^ 2 + starRingEnd ℂ z ^ 2 =
          ((2 * Real.cos (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) : ℝ) : ℂ) := by
        rw [← map_pow, Complex.add_conj, hz2]
        have hre : (Complex.exp (-(2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ) : ℝ) * Complex.I)).re =
            Real.cos (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) := by
          rw [show (-(2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I =
            ((-(2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; rfl,
            Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        rw [hre]
      calc (1 - (q : ℂ) ^ 2 * z ^ 2) * (1 - (q : ℂ) ^ 2 * starRingEnd ℂ z ^ 2)
          = 1 - (q : ℂ) ^ 2 * (z ^ 2 + starRingEnd ℂ z ^ 2) + (q : ℂ) ^ 4 * (z ^ 2 * starRingEnd ℂ z ^ 2) := by ring
        _ = _ := by rw [hsum, hzz]; push_cast; ring
    exact Complex.ofReal_injective hC
  rw [hnorm1, hnorm2]
  unfold tFourParsevalKernel
  have hnum : (3 / 2 : ℝ) * (p ^ 2 * (2 * (1 + q ^ 2))) = 3 * p ^ 2 * (1 + q ^ 2) := by ring
  calc (3 / 2 : ℝ) * (p ^ 2 / ‖1 - (q : ℂ) * z‖ ^ 2 + p ^ 2 / ‖1 + (q : ℂ) * z‖ ^ 2)
      = (3 / 2 : ℝ) * (p ^ 2 * (‖1 - (q : ℂ) * z‖ ^ 2 + ‖1 + (q : ℂ) * z‖ ^ 2)) /
          (‖1 - (q : ℂ) * z‖ ^ 2 * ‖1 + (q : ℂ) * z‖ ^ 2) := by field_simp [hd1_ne, hd2_ne]; ring
    _ = 3 * p ^ 2 * (1 + q ^ 2) /
          (1 - 2 * q ^ 2 * Real.cos (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) + q ^ 4) := by
        rw [hpar, hprod, hnum]

/-- **EXACT JACOBI PARITY, DIAGONAL PARSEVAL SHELL-RATIO IDENTITY, & `v_min`-INDEPENDENT `2`-STEP COLUMN ENERGY DECOUPLING (`Barrier #20` + `[KF1]`++)**:
Directly on `HEAD`'s `jacobiHadamardKernel b` and `tFourParsevalKernel`, unconditionally for ALL `b, v_min : ℕ` and ALL `p ∈ (0, 1)`:
1. **Exact Zero-Leakage & Half-Period Parity**:
   - `3 ∣ k ∧ 3 ∤ r → jacobiHadamardKernel b k r = 0`,
   - `3 ∤ k ∧ 3 ∤ r → jacobiHadamardKernel b k (r + 3^(b+1)) = (if k % 3 = r % 3 then 1 else -1) * jacobiHadamardKernel b k r`!
2. **Exact Column Orthogonality & Poisson Diagonalization (`T_b^* T_b = diag(W_b)`, 100% independent of `v_min`!)**:
   For ALL `r1, r2 ∈ HR_b`:
   `∑ k ∈ PR_{b+2}, starRingEnd ℂ (shellTransfer3W17 b v_min p k r1) * shellTransfer3W17 b v_min p k r2 = if r1 = r2 then ((tFourParsevalKernel p (2π r1 / 3^(b+1)) : ℝ) : ℂ) else 0`!
3. **Exact Parseval Shell-Ratio Identity (`∀ v : ZMod (2 * 3^(b+1)) → ℂ`, 100% independent of `v_min`!)**:
   `∑ k ∈ PR_{b+2}, ‖∑ r ∈ HR_b, shellTransfer3W17 b v_min p k r * v r‖ ^ 2 = ∑ r ∈ HR_b, tFourParsevalKernel p (2π r / 3^(b+1)) * ‖v r‖ ^ 2`!
4. **Exact `k ↔ -k` Parallelogram Pairing & Universal Even-Weight Decoupling**:
   - `‖shellTransfer3W17 b v_min p k r‖ ^ 2 + ‖shellTransfer3W17 b v_min p (-k) r‖ ^ 2 = tFourParsevalKernel p (2π r / 3^(b+1)) / (3 ^ (b + 1) : ℝ)`,
   - For EVERY even `Φ : ZMod (3^(b+2)) → ℝ` (`∀ k, Φ (-k) = Φ k`):
     `∑ k ∈ PR_{b+2}, Φ k * ‖shellTransfer3W17 b v_min p k r‖ ^ 2 = tFourParsevalKernel p (2π r / 3^(b+1)) * ((PR_{b+2}.card : ℝ)⁻¹ * ∑ k ∈ PR_{b+2}, Φ k)`!
5. **Exact `v_min`-Independent `2`-Step Column Energy Decoupling & Exact `2`-Step Frobenius Law**:
   - For EVERY column `r ∈ HR_b`:
     `∑ k2 ∈ PR_{b+3}, ‖twoStepShellTransfer3W17 b v_min p k2 r‖ ^ 2 = tFourParsevalKernel p (2π r / 3^(b+1)) * meanPoissonShell3W17 (b + 1) p`!
   - Summing over all `r ∈ HR_b`:
     `∑ r ∈ HR_b, ∑ k2 ∈ PR_{b+3}, ‖twoStepShellTransfer3W17 b v_min p k2 r‖ ^ 2 = (HR_b.card : ℝ) * meanPoissonShell3W17 b p * meanPoissonShell3W17 (b + 1) p`! -/
theorem exact_jacobi_parity_diagonal_parseval_and_vmin_independent_two_step_column_decoupling :
    (∀ (b : ℕ) (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))),
      (k.val % 3 = 0 → r.val % 3 ≠ 0 → jacobiHadamardKernel b k r = 0) ∧
      (k.val % 3 ≠ 0 → r.val % 3 ≠ 0 →
        jacobiHadamardKernel b k (r + ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))) =
          (if k.val % 3 = r.val % 3 then (1 : ℂ) else (-1 : ℂ)) * jacobiHadamardKernel b k r)) ∧
    (∀ (b v_min : ℕ) (p : ℝ), 0 < p → p < 1 →
      let PR := (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0)
      let HR := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter
        (fun r => r.val % 3 ≠ 0 ∧ r.val < 3 ^ (b + 1))
      (∀ r1 ∈ HR, ∀ r2 ∈ HR,
        ∑ k ∈ PR, starRingEnd ℂ (shellTransfer3W17 b v_min p k r1) * shellTransfer3W17 b v_min p k r2 =
          if r1 = r2 then
            ((tFourParsevalKernel p (2 * Real.pi * (r1.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) : ℝ) : ℂ)
          else 0) ∧
      (∀ v : ZMod (2 * 3 ^ (b + 1)) → ℂ,
        ∑ k ∈ PR, ‖∑ r ∈ HR, shellTransfer3W17 b v_min p k r * v r‖ ^ 2 =
          ∑ r ∈ HR, tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) * ‖v r‖ ^ 2) ∧
      (∀ k ∈ PR, ∀ r ∈ HR,
        ‖shellTransfer3W17 b v_min p k r‖ ^ 2 + ‖shellTransfer3W17 b v_min p (-k) r‖ ^ 2 =
          tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) / ((3 ^ (b + 1) : ℕ) : ℝ)) ∧
      (∀ (Φ : ZMod (3 ^ (b + 2)) → ℝ), (∀ k : ZMod (3 ^ (b + 2)), Φ (-k) = Φ k) → ∀ r ∈ HR,
        ∑ k ∈ PR, Φ k * ‖shellTransfer3W17 b v_min p k r‖ ^ 2 =
          tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) *
            (((PR.card : ℝ)⁻¹) * ∑ k ∈ PR, Φ k)) ∧
      (∀ r ∈ HR,
        ∑ k2 ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 3)))).filter (fun k => k.val % 3 ≠ 0),
          ‖twoStepShellTransfer3W17 b v_min p k2 r‖ ^ 2 =
          tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) *
            meanPoissonShell3W17 (b + 1) p) ∧
      (∑ r ∈ HR, ∑ k2 ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 3)))).filter (fun k => k.val % 3 ≠ 0),
          ‖twoStepShellTransfer3W17 b v_min p k2 r‖ ^ 2 =
        (HR.card : ℝ) * meanPoissonShell3W17 b p * meanPoissonShell3W17 (b + 1) p)) := by
  have h1 : ∀ (b : ℕ) (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))),
      (k.val % 3 = 0 → r.val % 3 ≠ 0 → jacobiHadamardKernel b k r = 0) ∧
      (k.val % 3 ≠ 0 → r.val % 3 ≠ 0 →
        jacobiHadamardKernel b k (r + ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))) =
          (if k.val % 3 = r.val % 3 then (1 : ℂ) else (-1 : ℂ)) * jacobiHadamardKernel b k r) :=
    fun b k r => ⟨jacobi_zero_leakage_w17 b k r, jacobi_half_parity_w17 b k r⟩
  -- Helper: column orthogonality & Parseval for arbitrary b!
  have horth_all : ∀ (b v_min : ℕ) (p : ℝ), 0 < p → p < 1 →
      let PR := (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0)
      let HR := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter
        (fun r => r.val % 3 ≠ 0 ∧ r.val < 3 ^ (b + 1))
      (∀ r1 ∈ HR, ∀ r2 ∈ HR,
        ∑ k ∈ PR, starRingEnd ℂ (shellTransfer3W17 b v_min p k r1) * shellTransfer3W17 b v_min p k r2 =
          if r1 = r2 then
            ((tFourParsevalKernel p (2 * Real.pi * (r1.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) : ℝ) : ℂ)
          else 0) ∧
      (∀ v : ZMod (2 * 3 ^ (b + 1)) → ℂ,
        ∑ k ∈ PR, ‖∑ r ∈ HR, shellTransfer3W17 b v_min p k r * v r‖ ^ 2 =
          ∑ r ∈ HR, tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) * ‖v r‖ ^ 2) := by
    intro b v_min p hp0 hp1 PR HR
    let h : ZMod (2 * 3 ^ (b + 1)) := ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))
    have hrh_val : ∀ r ∈ HR, (r + h).val = r.val + 3 ^ (b + 1) := fun r hr => by
      have hlt : r.val < 3 ^ (b + 1) := (Finset.mem_filter.mp hr).2.2
      have hpos : 0 < 3 ^ (b + 1) := by positivity
      have hc : r + h = ((r.val + 3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
        dsimp only [h]; push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hrh_nz : ∀ r ∈ HR, (r + h).val % 3 ≠ 0 := fun r hr => by
      have hrnz : r.val % 3 ≠ 0 := (Finset.mem_filter.mp hr).2.1
      rw [hrh_val r hr]
      have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
      have hmod : (r.val + 3 ^ (b + 1)) % 3 = r.val % 3 := by
        have hstep : ∀ a c : ℕ, (a + 3 * c) % 3 = a % 3 := fun a c => Nat.add_mul_mod_self_left a 3 c
        have := hstep r.val (3 ^ b)
        rwa [← h3p] at this
      rw [hmod]; exact hrnz
    have hcol : ∀ r1 ∈ HR, ∀ r2 ∈ HR,
        ∑ k ∈ PR, starRingEnd ℂ (shellTransfer3W17 b v_min p k r1) * shellTransfer3W17 b v_min p k r2 =
          if r1 = r2 then
            ((tFourParsevalKernel p (2 * Real.pi * (r1.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) : ℝ) : ℂ)
          else 0 := by
      intro r1 hr1 r2 hr2
      have hr1_nz : r1.val % 3 ≠ 0 := (Finset.mem_filter.mp hr1).2.1
      have hr2_nz : r2.val % 3 ≠ 0 := (Finset.mem_filter.mp hr2).2.1
      have hr1_lt : r1.val < 3 ^ (b + 1) := (Finset.mem_filter.mp hr1).2.2
      have hr2_lt : r2.val < 3 ^ (b + 1) := (Finset.mem_filter.mp hr2).2.2
      have hne1 : r1 ≠ r2 + h := by
        intro heq; have hv := congrArg ZMod.val heq; rw [hrh_val r2 hr2] at hv; omega
      have hne2 : r1 + h ≠ r2 := by
        intro heq; have hv := congrArg ZMod.val heq; rw [hrh_val r1 hr1] at hv; omega
      have hexp : ∀ k : ZMod (3 ^ (b + 2)),
          starRingEnd ℂ (shellTransfer3W17 b v_min p k r1) * shellTransfer3W17 b v_min p k r2 =
          (starRingEnd ℂ (jacobiHadamardKernel b k r1) * jacobiHadamardKernel b k r2) *
            (starRingEnd ℂ (geomFilter3W17 b v_min p r1) * geomFilter3W17 b v_min p r2) +
          (starRingEnd ℂ (jacobiHadamardKernel b k r1) * jacobiHadamardKernel b k (r2 + h)) *
            (starRingEnd ℂ (geomFilter3W17 b v_min p r1) * geomFilter3W17 b v_min p (r2 + h)) +
          (starRingEnd ℂ (jacobiHadamardKernel b k (r1 + h)) * jacobiHadamardKernel b k r2) *
            (starRingEnd ℂ (geomFilter3W17 b v_min p (r1 + h)) * geomFilter3W17 b v_min p r2) +
          (starRingEnd ℂ (jacobiHadamardKernel b k (r1 + h)) * jacobiHadamardKernel b k (r2 + h)) *
            (starRingEnd ℂ (geomFilter3W17 b v_min p (r1 + h)) * geomFilter3W17 b v_min p (r2 + h)) := fun k => by
        unfold shellTransfer3W17; simp only [map_add, map_mul]; ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      rw [jacobi_col_orthog_w17 b r1 r2 hr1_nz hr2_nz,
        jacobi_col_orthog_w17 b r1 (r2 + h) hr1_nz (hrh_nz r2 hr2),
        jacobi_col_orthog_w17 b (r1 + h) r2 (hrh_nz r1 hr1) hr2_nz,
        jacobi_col_orthog_w17 b (r1 + h) (r2 + h) (hrh_nz r1 hr1) (hrh_nz r2 hr2)]
      simp only [hne1, hne2, ↓reduceIte, zero_mul, add_zero]
      by_cases hrr : r1 = r2
      · subst hrr
        simp only [↓reduceIte]
        have hsq1 : starRingEnd ℂ (geomFilter3W17 b v_min p r1) * geomFilter3W17 b v_min p r1 =
            ((‖geomFilter3W17 b v_min p r1‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hsq2 : starRingEnd ℂ (geomFilter3W17 b v_min p (r1 + h)) * geomFilter3W17 b v_min p (r1 + h) =
            ((‖geomFilter3W17 b v_min p (r1 + h)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hsq1, hsq2, ← mul_add, ← Complex.ofReal_add, ← Complex.ofReal_mul]
        exact congrArg Complex.ofReal (geomFilter_sum_sq_eq_poisson_w17 b v_min hp0 hp1 r1)
      · have hne_hh : r1 + h ≠ r2 + h := fun heq => hrr (add_right_cancel heq)
        simp only [hrr, hne_hh, ↓reduceIte, zero_mul, add_zero]
    refine ⟨hcol, fun v => ?_⟩
    -- Exact Parseval shell-ratio identity!
    have hC : ((∑ k ∈ PR, ‖∑ r ∈ HR, shellTransfer3W17 b v_min p k r * v r‖ ^ 2 : ℝ) : ℂ) =
        ((∑ r ∈ HR, tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) * ‖v r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      have hexp : ∀ k : ZMod (3 ^ (b + 2)),
          ((‖∑ r ∈ HR, shellTransfer3W17 b v_min p k r * v r‖ ^ 2 : ℝ) : ℂ) =
          ∑ r1 ∈ HR, ∑ r2 ∈ HR,
            (starRingEnd ℂ (shellTransfer3W17 b v_min p k r1) * shellTransfer3W17 b v_min p k r2) *
              (starRingEnd ℂ (v r1) * v r2) := fun k => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r2 _ => ?_
        rw [map_mul]; ring
      rw [Finset.sum_congr rfl fun k _ => hexp k]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r1 hr1 => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ r2 ∈ HR,
          ∑ k ∈ PR, (starRingEnd ℂ (shellTransfer3W17 b v_min p k r1) * shellTransfer3W17 b v_min p k r2) *
              (starRingEnd ℂ (v r1) * v r2) =
          if r1 = r2 then
            ((tFourParsevalKernel p (2 * Real.pi * (r1.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
              ((‖v r1‖ ^ 2 : ℝ) : ℂ)
          else 0 := fun r2 hr2 => by
        rw [← Finset.sum_mul, hcol r1 hr1 r2 hr2]
        by_cases hrr : r1 = r2
        · subst hrr; simp only [↓reduceIte]; congr 1
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · simp only [hrr, ↓reduceIte, zero_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq HR r1]
      simp only [hr1, ↓reduceIte, Complex.ofReal_mul]
    exact Complex.ofReal_injective hC
  refine ⟨h1, fun b v_min p hp0 hp1 => ?_⟩
  dsimp only
  let PR := (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0)
  let HR := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter
    (fun r => r.val % 3 ≠ 0 ∧ r.val < 3 ^ (b + 1))
  have hcol := (horth_all b v_min p hp0 hp1).1
  have hpars := (horth_all b v_min p hp0 hp1).2
  let h : ZMod (2 * 3 ^ (b + 1)) := ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  have hneg_val_eq : ∀ k : ZMod (3 ^ (b + 2)), k ≠ 0 → (-k).val = 3 ^ (b + 2) - k.val := fun k hk0 => by
    have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h0 => hk0 (ZMod.val_injective _ (by rw [h0, ZMod.val_zero])))
    have hlt : 3 ^ (b + 2) - k.val < 3 ^ (b + 2) := by have := k.val_lt; omega
    have hcast : -k = ((3 ^ (b + 2) - k.val : ℕ) : ZMod (3 ^ (b + 2))) := by
      rw [neg_eq_iff_add_eq_zero]
      have h1 : k + ((3 ^ (b + 2) - k.val : ℕ) : ZMod (3 ^ (b + 2))) =
          ((k.val + (3 ^ (b + 2) - k.val) : ℕ) : ZMod (3 ^ (b + 2))) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [h1, Nat.add_sub_of_le k.val_lt.le, ZMod.natCast_self]
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  -- Exact k ↔ -k parallelogram pairing!
  have hpair_k : ∀ k ∈ PR, ∀ r ∈ HR,
      ‖shellTransfer3W17 b v_min p k r‖ ^ 2 + ‖shellTransfer3W17 b v_min p (-k) r‖ ^ 2 =
        tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) / ((3 ^ (b + 1) : ℕ) : ℝ) := by
    intro k hk r hr
    have hk_nz : k.val % 3 ≠ 0 := (Finset.mem_filter.mp hk).2
    have hr_nz : r.val % 3 ≠ 0 := (Finset.mem_filter.mp hr).2.1
    have hnk_val : (-k).val = 3 ^ (b + 2) - k.val :=
      hneg_val_eq k (fun h0 => hk_nz (by rw [h0, ZMod.val_zero]))
    have hnk_nz : (-k).val % 3 ≠ 0 := by
      rw [hnk_val]
      have h3dvd : 3 ∣ 3 ^ (b + 2) := by rw [pow_succ']; exact dvd_mul_right 3 _
      have hlt : k.val < 3 ^ (b + 2) := k.val_lt
      obtain ⟨c, hc⟩ := h3dvd; omega
    have hnk_opp : (-k).val % 3 ≠ k.val % 3 := by
      rw [hnk_val]
      have h3dvd : 3 ∣ 3 ^ (b + 2) := by rw [pow_succ']; exact dvd_mul_right 3 _
      have hlt : k.val < 3 ^ (b + 2) := k.val_lt
      obtain ⟨c, hc⟩ := h3dvd; omega
    have hJk := (complete_three_adic_stationary_phase_amplitude_and_phase_closed_form b k r hk_nz hr_nz).2.2.2
    have hJnk := (complete_three_adic_stationary_phase_amplitude_and_phase_closed_form b (-k) r hnk_nz hr_nz).2.2.2
    have hTk : shellTransfer3W17 b v_min p k r =
        jacobiHadamardKernel b k r *
          (geomFilter3W17 b v_min p r +
            (if k.val % 3 = r.val % 3 then (1 : ℂ) else (-1 : ℂ)) * geomFilter3W17 b v_min p (r + h)) := by
      unfold shellTransfer3W17; dsimp only; rw [jacobi_half_parity_w17 b k r hk_nz hr_nz]; ring
    have hTnk : shellTransfer3W17 b v_min p (-k) r =
        jacobiHadamardKernel b (-k) r *
          (geomFilter3W17 b v_min p r +
            (if (-k).val % 3 = r.val % 3 then (1 : ℂ) else (-1 : ℂ)) * geomFilter3W17 b v_min p (r + h)) := by
      unfold shellTransfer3W17; dsimp only; rw [jacobi_half_parity_w17 b (-k) r hnk_nz hr_nz]; ring
    have hpar_C : ∀ (u w : ℂ), ‖u + w‖ ^ 2 + ‖u - w‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) := fun u w => by
      have hC : ((‖u + w‖ ^ 2 + ‖u - w‖ ^ 2 : ℝ) : ℂ) = ((2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat,
          ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj]
        simp only [map_add, map_sub]; ring
      exact Complex.ofReal_injective hC
    rw [hTk, hTnk, norm_mul, norm_mul, mul_pow, mul_pow, hJk, hJnk, ← mul_add]
    have hsum_norm : ‖geomFilter3W17 b v_min p r + (if k.val % 3 = r.val % 3 then (1 : ℂ) else (-1 : ℂ)) * geomFilter3W17 b v_min p (r + h)‖ ^ 2 +
        ‖geomFilter3W17 b v_min p r + (if (-k).val % 3 = r.val % 3 then (1 : ℂ) else (-1 : ℂ)) * geomFilter3W17 b v_min p (r + h)‖ ^ 2 =
        2 * (‖geomFilter3W17 b v_min p r‖ ^ 2 + ‖geomFilter3W17 b v_min p (r + h)‖ ^ 2) := by
      by_cases hkr : k.val % 3 = r.val % 3
      · have hnkr : ¬((-k).val % 3 = r.val % 3) := by omega
        simp only [hkr, hnkr, ↓reduceIte, one_mul, neg_one_mul, ← sub_eq_add_neg]
        exact hpar_C _ _
      · have hnkr : (-k).val % 3 = r.val % 3 := by omega
        simp only [hkr, hnkr, ↓reduceIte, one_mul, neg_one_mul, ← sub_eq_add_neg]
        rw [add_comm]; exact hpar_C _ _
    rw [hsum_norm, ← geomFilter_sum_sq_eq_poisson_w17 b v_min hp0 hp1 r]
    have h3p : ((3 ^ (b + 1) : ℕ) : ℝ) = 3 * ((3 ^ b : ℕ) : ℝ) := by rw [pow_succ' 3 b]; push_cast; ring
    have h3ne : ((3 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
    rw [h3p]; field_simp [h3ne]; ring
  -- Helper: PR.card = 2 * 3^(b + 1)!
  have hPR_card : ∀ m : ℕ, ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun k => k.val % 3 ≠ 0)).card = 2 * 3 ^ m := fun m => by
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod (3 ^ (m + 1))))
      (fun k : ZMod (3 ^ (m + 1)) => k.val % 3 = 0) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at htot
    have hcard_univ : (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).card = 3 ^ (m + 1) := ZMod.card _
    have hcard_zero : ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun k => k.val % 3 = 0)).card = 3 ^ m := by
      have hbij : ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun k => k.val % 3 = 0)).card =
          (Finset.univ : Finset (Fin (3 ^ m))).card := by
        refine Finset.card_bij (fun k _ => ⟨k.val / 3, Nat.div_lt_of_lt_mul (by rw [← pow_succ' 3 m]; exact k.val_lt)⟩)
          ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k1 hk1 k2 hk2 heq
          have h1 : k1.val % 3 = 0 := (Finset.mem_filter.mp hk1).2
          have h2 : k2.val % 3 = 0 := (Finset.mem_filter.mp hk2).2
          have hv := congrArg Fin.val heq; dsimp only at hv
          exact ZMod.val_injective _ (by omega)
        · intro j _
          have hlt : 3 * j.val < 3 ^ (m + 1) := by have := j.isLt; rw [pow_succ' 3 m]; omega
          refine ⟨((3 * j.val : ℕ) : ZMod (3 ^ (m + 1))),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_mod_right]⟩, ?_⟩
          ext; dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    rw [hcard_univ, hcard_zero] at htot
    change ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun k => ¬k.val % 3 = 0)).card = 2 * 3 ^ m
    omega
  -- Universal even-weight decoupling!
  have heven : ∀ (Φ : ZMod (3 ^ (b + 2)) → ℝ), (∀ k : ZMod (3 ^ (b + 2)), Φ (-k) = Φ k) → ∀ r ∈ HR,
      ∑ k ∈ PR, Φ k * ‖shellTransfer3W17 b v_min p k r‖ ^ 2 =
        tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) *
          (((PR.card : ℝ)⁻¹) * ∑ k ∈ PR, Φ k) := by
    intro Φ hΦ r hr
    have hneg_sum : ∑ k ∈ PR, Φ k * ‖shellTransfer3W17 b v_min p (-k) r‖ ^ 2 =
        ∑ k ∈ PR, Φ k * ‖shellTransfer3W17 b v_min p k r‖ ^ 2 := by
      refine Finset.sum_nbij (fun k => -k) ?_ ?_ ?_ ?_
      · intro k hk
        have hk_nz : k.val % 3 ≠ 0 := (Finset.mem_filter.mp hk).2
        have hk0 : k ≠ 0 := fun h0 => hk_nz (by rw [h0, ZMod.val_zero])
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hneg_val_eq k hk0]
        obtain ⟨c, hc⟩ : 3 ∣ 3 ^ (b + 2) := by rw [pow_succ']; exact dvd_mul_right 3 _
        have hlt := k.val_lt; omega
      · intro k1 _ k2 _ heq; exact neg_injective heq
      · intro k hk
        have hk_nz : k.val % 3 ≠ 0 := (Finset.mem_filter.mp hk).2
        have hk0 : k ≠ 0 := fun h0 => hk_nz (by rw [h0, ZMod.val_zero])
        refine ⟨-k, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), neg_neg k⟩
        rw [hneg_val_eq k hk0]
        obtain ⟨c, hc⟩ : 3 ∣ 3 ^ (b + 2) := by rw [pow_succ']; exact dvd_mul_right 3 _
        have hlt := k.val_lt; omega
      · intro k _; rw [hΦ k]
    have h2sum : 2 * ∑ k ∈ PR, Φ k * ‖shellTransfer3W17 b v_min p k r‖ ^ 2 =
        (tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) / ((3 ^ (b + 1) : ℕ) : ℝ)) *
          ∑ k ∈ PR, Φ k := by
      calc 2 * ∑ k ∈ PR, Φ k * ‖shellTransfer3W17 b v_min p k r‖ ^ 2
          = (∑ k ∈ PR, Φ k * ‖shellTransfer3W17 b v_min p k r‖ ^ 2) +
            (∑ k ∈ PR, Φ k * ‖shellTransfer3W17 b v_min p (-k) r‖ ^ 2) := by rw [hneg_sum]; ring
        _ = ∑ k ∈ PR, Φ k * (‖shellTransfer3W17 b v_min p k r‖ ^ 2 + ‖shellTransfer3W17 b v_min p (-k) r‖ ^ 2) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k ∈ PR, Φ k * (tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) / ((3 ^ (b + 1) : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun k hk => by rw [hpair_k k hk r hr]
        _ = _ := by rw [← Finset.sum_mul, mul_comm]
    have hcard : (PR.card : ℝ) = 2 * ((3 ^ (b + 1) : ℕ) : ℝ) := by
      dsimp only [PR]; rw [hPR_card (b + 1)]; push_cast; ring
    have h3ne : ((3 ^ (b + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hcard]
    have h1 : 2 * ∑ k ∈ PR, Φ k * ‖shellTransfer3W17 b v_min p k r‖ ^ 2 =
        2 * (tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) *
          (((2 * ((3 ^ (b + 1) : ℕ) : ℝ))⁻¹) * ∑ k ∈ PR, Φ k)) := by
      rw [h2sum]; field_simp [h3ne]
    linarith
  -- Concrete 2-step column decoupling!
  have h2step_col : ∀ r ∈ HR,
      ∑ k2 ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 3)))).filter (fun k => k.val % 3 ≠ 0),
        ‖twoStepShellTransfer3W17 b v_min p k2 r‖ ^ 2 =
        tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) *
          meanPoissonShell3W17 (b + 1) p := by
    intro r hr
    let HR1 := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 2)))).filter
      (fun r1 => r1.val % 3 ≠ 0 ∧ r1.val < 3 ^ (b + 2))
    let v : ZMod (2 * 3 ^ (b + 2)) → ℂ := fun r1 =>
      shellTransfer3W17 b v_min p ((r1.val : ℕ) : ZMod (3 ^ (b + 2))) r
    -- Bijection PR ↔ HR1 via k1 ↦ (k1.val : ZMod (2 * 3^(b+2)))!
    have hrew_2step : ∀ k2 : ZMod (3 ^ (b + 3)),
        twoStepShellTransfer3W17 b v_min p k2 r =
          ∑ r1 ∈ HR1, shellTransfer3W17 (b + 1) v_min p k2 r1 * v r1 := fun k2 => by
      unfold twoStepShellTransfer3W17
      refine Finset.sum_nbij (fun k1 : ZMod (3 ^ (b + 2)) => ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))))
        ?_ ?_ ?_ ?_
      · intro k1 hk1
        have hlt : k1.val < 3 ^ (b + 2) := k1.val_lt
        have hlt2 : k1.val < 2 * 3 ^ (b + 2) := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]; exact (Finset.mem_filter.mp hk1).2
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]; exact hlt
      · intro a _ c _ heq
        have hv := congrArg ZMod.val heq
        have ha : a.val < 2 * 3 ^ (b + 2) := lt_of_lt_of_le a.val_lt (Nat.le_mul_of_pos_left _ (by decide))
        have hc : c.val < 2 * 3 ^ (b + 2) := lt_of_lt_of_le c.val_lt (Nat.le_mul_of_pos_left _ (by decide))
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at hv
        exact ZMod.val_injective _ hv
      · intro r1 hr1
        have hr1_nz : r1.val % 3 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr1)).2.1
        have hr1_lt : r1.val < 3 ^ (b + 2) := (Finset.mem_filter.mp (Finset.mem_coe.mp hr1)).2.2
        refine ⟨((r1.val : ℕ) : ZMod (3 ^ (b + 2))),
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr1_lt]; exact hr1_nz⟩), ?_⟩
        dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr1_lt, ZMod.natCast_zmod_val]
      · intro k1 _
        dsimp only [v]
        have hlt2 : k1.val < 2 * 3 ^ (b + 2) := lt_of_lt_of_le k1.val_lt (Nat.le_mul_of_pos_left _ (by decide))
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2, ZMod.natCast_zmod_val]
    simp_rw [hrew_2step]
    rw [(horth_all (b + 1) v_min p hp0 hp1).2 v]
    -- Convert ∑ r1 ∈ HR1 back to ∑ k1 ∈ PR!
    have hback : ∑ r1 ∈ HR1, tFourParsevalKernel p (2 * Real.pi * (r1.val : ℝ) / ((3 ^ (b + 2) : ℕ) : ℝ)) * ‖v r1‖ ^ 2 =
        ∑ k1 ∈ PR, tFourParsevalKernel p (2 * Real.pi * (k1.val : ℝ) / ((3 ^ (b + 2) : ℕ) : ℝ)) *
          ‖shellTransfer3W17 b v_min p k1 r‖ ^ 2 := by
      symm
      refine Finset.sum_nbij (fun k1 : ZMod (3 ^ (b + 2)) => ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))))
        ?_ ?_ ?_ ?_
      · intro k1 hk1
        have hlt : k1.val < 3 ^ (b + 2) := k1.val_lt
        have hlt2 : k1.val < 2 * 3 ^ (b + 2) := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]; exact (Finset.mem_filter.mp hk1).2
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]; exact hlt
      · intro a _ c _ heq
        have hv := congrArg ZMod.val heq
        have ha : a.val < 2 * 3 ^ (b + 2) := lt_of_lt_of_le a.val_lt (Nat.le_mul_of_pos_left _ (by decide))
        have hc : c.val < 2 * 3 ^ (b + 2) := lt_of_lt_of_le c.val_lt (Nat.le_mul_of_pos_left _ (by decide))
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at hv
        exact ZMod.val_injective _ hv
      · intro r1 hr1
        have hr1_nz : r1.val % 3 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr1)).2.1
        have hr1_lt : r1.val < 3 ^ (b + 2) := (Finset.mem_filter.mp (Finset.mem_coe.mp hr1)).2.2
        refine ⟨((r1.val : ℕ) : ZMod (3 ^ (b + 2))),
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr1_lt]; exact hr1_nz⟩), ?_⟩
        dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr1_lt, ZMod.natCast_zmod_val]
      · intro k1 _
        dsimp only [v]
        have hlt2 : k1.val < 2 * 3 ^ (b + 2) := lt_of_lt_of_le k1.val_lt (Nat.le_mul_of_pos_left _ (by decide))
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2, ZMod.natCast_zmod_val]
    rw [hback]
    -- Apply even-weight decoupling to Φ(k1) = tFourParsevalKernel p (2π k1 / 3^(b+2))!
    have hΦ_even : ∀ k1 : ZMod (3 ^ (b + 2)),
        tFourParsevalKernel p (2 * Real.pi * ((-k1).val : ℝ) / ((3 ^ (b + 2) : ℕ) : ℝ)) =
        tFourParsevalKernel p (2 * Real.pi * (k1.val : ℝ) / ((3 ^ (b + 2) : ℕ) : ℝ)) := fun k1 => by
      by_cases hk0 : k1 = 0
      · subst hk0; simp
      · unfold tFourParsevalKernel; congr 3
        rw [hneg_val_eq k1 hk0]
        have hlt : k1.val ≤ 3 ^ (b + 2) := k1.val_lt.le
        rw [Nat.cast_sub hlt]
        have hne : ((3 ^ (b + 2) : ℕ) : ℝ) ≠ 0 := by positivity
        have harg : 2 * Real.pi * (((3 ^ (b + 2) : ℕ) : ℝ) - (k1.val : ℝ)) / ((3 ^ (b + 2) : ℕ) : ℝ) =
            2 * Real.pi - 2 * Real.pi * (k1.val : ℝ) / ((3 ^ (b + 2) : ℕ) : ℝ) := by field_simp [hne]
        rw [harg, Real.cos_two_pi_sub]
    exact heven (fun k1 => tFourParsevalKernel p (2 * Real.pi * (k1.val : ℝ) / ((3 ^ (b + 2) : ℕ) : ℝ))) hΦ_even r hr
  refine ⟨hcol, hpars, hpair_k, heven, h2step_col, ?_⟩
  -- Exact 2-step Frobenius energy law!
  rw [Finset.sum_congr rfl h2step_col, ← Finset.sum_mul]
  congr 1
  -- Show ∑ r ∈ HR, W_b(p, r) = HR.card * meanPoissonShell3W17 b p!
  let PR0 := (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun k => k.val % 3 ≠ 0)
  have hsum_HR : ∑ r ∈ HR, tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) =
      ∑ k ∈ PR0, tFourParsevalKernel p (2 * Real.pi * (k.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) := by
    symm
    refine Finset.sum_nbij (fun k : ZMod (3 ^ (b + 1)) => ((k.val : ℕ) : ZMod (2 * 3 ^ (b + 1))))
      ?_ ?_ ?_ ?_
    · intro k hk
      have hlt : k.val < 3 ^ (b + 1) := k.val_lt
      have hlt2 : k.val < 2 * 3 ^ (b + 1) := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]; exact (Finset.mem_filter.mp hk).2
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]; exact hlt
    · intro a _ c _ heq
      have hv := congrArg ZMod.val heq
      have ha : a.val < 2 * 3 ^ (b + 1) := lt_of_lt_of_le a.val_lt (Nat.le_mul_of_pos_left _ (by decide))
      have hc : c.val < 2 * 3 ^ (b + 1) := lt_of_lt_of_le c.val_lt (Nat.le_mul_of_pos_left _ (by decide))
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at hv
      exact ZMod.val_injective _ hv
    · intro r hr
      have hr_nz : r.val % 3 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2.1
      have hr_lt : r.val < 3 ^ (b + 1) := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2.2
      refine ⟨((r.val : ℕ) : ZMod (3 ^ (b + 1))),
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]; exact hr_nz⟩), ?_⟩
      dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt, ZMod.natCast_zmod_val]
    · intro k _
      have hlt2 : k.val < 2 * 3 ^ (b + 1) := lt_of_lt_of_le k.val_lt (Nat.le_mul_of_pos_left _ (by decide))
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]
  have hcard_HR : HR.card = PR0.card := by
    symm
    refine Finset.card_bij (fun k _ => ((k.val : ℕ) : ZMod (2 * 3 ^ (b + 1)))) ?_ ?_ ?_
    · intro k hk
      have hlt : k.val < 3 ^ (b + 1) := k.val_lt
      have hlt2 : k.val < 2 * 3 ^ (b + 1) := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]; exact (Finset.mem_filter.mp hk).2
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]; exact hlt
    · intro a _ c _ heq
      have hv := congrArg ZMod.val heq
      have ha : a.val < 2 * 3 ^ (b + 1) := lt_of_lt_of_le a.val_lt (Nat.le_mul_of_pos_left _ (by decide))
      have hc : c.val < 2 * 3 ^ (b + 1) := lt_of_lt_of_le c.val_lt (Nat.le_mul_of_pos_left _ (by decide))
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at hv
      exact ZMod.val_injective _ hv
    · intro r hr
      have hr_nz : r.val % 3 ≠ 0 := (Finset.mem_filter.mp hr).2.1
      have hr_lt : r.val < 3 ^ (b + 1) := (Finset.mem_filter.mp hr).2.2
      refine ⟨((r.val : ℕ) : ZMod (3 ^ (b + 1))),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]; exact hr_nz⟩, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt, ZMod.natCast_zmod_val]
  unfold meanPoissonShell3W17
  have hne : (PR0.card : ℝ) ≠ 0 := by
    dsimp only [PR0]; rw [hPR_card b]; positivity
  rw [hsum_HR, hcard_HR]
  dsimp only [PR0] at hne ⊢
  field_simp [hne]

-- ============================================================================
-- §5. PHASE 25 PILLAR 1 WAVE 17 MASTER CAPSTONE
-- ============================================================================

/-- **PHASE 25 PILLAR 1 WAVE 17 MASTER CAPSTONE (`[KK1]` + `[KL1A]` + `[KM1B]` + `Barrier #20`)**:
Unifies all four unconditional deep Wall-1 breakthroughs:
1. Universal `m`-adic `L^q` criticality at `q = 2` (`lamLqMAdic m (2/(m+1)) q < 1` for `q ∈ (1, 2)`,
   `= 1` at `q ∈ {1, 2}`, `> 1` for `q > 2`, for ALL real `m > 1`).
2. Universal ALL-Mersenne (`m = 2^k - 1`, `∀ k ≥ 2`) & non-Mersenne `m = 5` sub-`L^2` (`q < 2`)
   `TRUE < 1 < SHIFT` phase separation at exact critical `p_2(m) = 2 / (m + 1)`.
3. Unconditional `L^∞` spike lower bound `(3 / 2)^m ≤ 3^m * syrMeasure m (-1)` and exponential
   `L^q` blowup (`∀ q > log 3 / log (3 / 2)`, incl. `(9 / 8)^m` at `q = 3`) directly on Tao's
   actual `syrMeasure`, plus universal ALL-`v_min` fixed-point spike localization `uStar3 v_min N`.
4. Exact Jacobi half-period parity, exact diagonal Parseval shell-ratio identity `‖T_b v‖_2^2 = ∑ W_b ‖v_r‖^2`,
   exact `v_min`-independent `2`-step column energy decoupling `∑_{k_2} ‖(T_{b+1} T_b)(k_2, r)‖^2 = W_b(r) W̄_{b+1}`,
   and exact `2`-step Frobenius energy law directly on `HEAD`'s `jacobiHadamardKernel`. -/
theorem wall_one_universal_madic_lq_criticality_sub_l2_mersenne_separation_fixed_point_spike_and_two_step_decoupling_master :
    (∀ (m : ℝ), 1 < m →
      let p2 : ℝ := 2 / (m + 1)
      lamLqMAdic m p2 1 = 1 ∧ lamLqMAdic m p2 2 = 1 ∧
      (∀ q : ℝ, 1 < q → q < 2 → lamLqMAdic m p2 q < 1) ∧
      (∀ q : ℝ, 2 < q → 1 < lamLqMAdic m p2 q)) ∧
    (∀ (k : ℕ), 2 ≤ k →
      let m : ℕ := 2 ^ k - 1
      ∃ (V0 : ℕ) (q0 : ℝ), 1 < q0 ∧ q0 < 2 ∧
        ∀ (V : ℕ) (q : ℝ) (v_min : ℕ), V0 ≤ V → q0 ≤ q → q < 2 → 1 ≤ v_min →
          let p2 : ℝ := 2 / ((m : ℝ) + 1)
          boxLqTrunc m v_min 4 V p2 q < lamLqMAdic m p2 q ^ 4 ∧
          lamLqMAdic m p2 q ^ 4 < 1 ∧
          1 < boxLqTrunc m 0 4 V p2 q) ∧
    ((∀ m : ℕ, (3 / 2 : ℝ) ^ m ≤ (3 : ℝ) ^ m * syrMeasure m (-1)) ∧
     (∀ q : ℝ, Real.log 3 / Real.log (3 / 2) < q →
       Tendsto (fun m : ℕ => (((3 ^ m : ℕ) : ℝ)⁻¹) *
         ∑ u : ZMod (3 ^ m), ((3 : ℝ) ^ m * syrMeasure m u) ^ q) atTop atTop) ∧
     (∀ m : ℕ, (9 / 8 : ℝ) ^ m ≤
       (((3 ^ m : ℕ) : ℝ)⁻¹) * ∑ u : ZMod (3 ^ m), ((3 : ℝ) ^ m * syrMeasure m u) ^ 3)) ∧
    (∀ (b v_min : ℕ) (p : ℝ), 0 < p → p < 1 →
      let PR := (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0)
      let HR := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter
        (fun r => r.val % 3 ≠ 0 ∧ r.val < 3 ^ (b + 1))
      (∀ v : ZMod (2 * 3 ^ (b + 1)) → ℂ,
        ∑ k ∈ PR, ‖∑ r ∈ HR, shellTransfer3W17 b v_min p k r * v r‖ ^ 2 =
          ∑ r ∈ HR, tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) * ‖v r‖ ^ 2) ∧
      (∀ r ∈ HR,
        ∑ k2 ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 3)))).filter (fun k => k.val % 3 ≠ 0),
          ‖twoStepShellTransfer3W17 b v_min p k2 r‖ ^ 2 =
          tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) *
            meanPoissonShell3W17 (b + 1) p)) :=
  ⟨fun m hm =>
    let h := universal_madic_lq_criticality_strict_convexity_at_q_two.1 m hm
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
   universal_all_mersenne_and_collision_sub_l2_true_lt_one_lt_shift_separation.2.2.1,
   ⟨exact_fixed_point_spike_localization_and_tao_syrMeasure_lq_blowup.1.1,
    fun q hq => (exact_fixed_point_spike_localization_and_tao_syrMeasure_lq_blowup.1.2.2.1 q hq).2,
    exact_fixed_point_spike_localization_and_tao_syrMeasure_lq_blowup.1.2.2.2⟩,
   fun b v_min p hp0 hp1 =>
    let h := exact_jacobi_parity_diagonal_parseval_and_vmin_independent_two_step_column_decoupling.2 b v_min p hp0 hp1
    ⟨h.2.1, h.2.2.2.2.1⟩⟩

end WallOneUniversalMAdicLqCriticalitySubL2MersenneSeparationFixedPointSpikeAndExactTwoStepTransferDecoupling

end
