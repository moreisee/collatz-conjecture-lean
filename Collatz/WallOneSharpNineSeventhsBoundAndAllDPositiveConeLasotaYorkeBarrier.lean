module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Collatz.WallOneIntegerCommutatorChasmRealSpaceFiberSingularBarrierAndJointLaw

@[expose] public section

/-!
# Phase 25 Pillar 1 Wave 5 — Exact Sharp `9/7` Mod-`3` `L^2` Bound (`[IX1B]`) & Complete ALL-`d` Positive-Cone Lasota–Yorke Impossibility Barrier #7 (`T_4`-Orbit Sharpness `∀ p ∈ (0, 1)` + Single-Delta `δ_{-1}` `≥ 7/4 - (3/4)^d` `∀ d ≥ 2, ∀ m : ℕ`!)

Pure deep Wall-1 operator & Lasota–Yorke barrier theory (ZERO prime tables, ZERO `4ℤ` witness ladders):

1. **§1 Explicit `p`-Parametric Real-Space Syracuse Transfer Operator `markovOpP p m` & `d`-Step Iterate `markovOpPIter`**:
   - Proves exact recurrence `markovOpP_step_eq`, non-negativity, mass conservation, exact agreement
     `markovOpP p m (syrMeasureP p m) = syrMeasureP p (m + 1)`, exact mod-`3` laws (`μ(3z) = 0`,
     `μ(3z + 1) = (1 - p) μ(2(3z + 1))`), and exact `4^k`-autocorrelation formula `markovOpP_l2_autocorr_exact`.

2. **§2 Unconditional Sharp Mod-`3` `L^2` Upper Bound (`[IX1B]` — `9/7` at Critical `p = 1/2`!)**:
   - **`markovOpP_sharp_mod3_l2_upper_bound`**: via weighted AM-GM `0 ≤ (u(a) - r · u(a + s))^2`
     and exact cancellation of BOTH `(1 + r^2)` AND the finite-level denominator `1 - r^{6·3^m}`,
     proves for EVERY `p ∈ (0, 1)`, EVERY `m : ℕ`, and EVERY `μ` satisfying the mod-`3` `(0, r, 1)` law:
     `3^(m+2) ∑ (markovOpP p (m+1) μ)^2 ≤ (3(1 - r + r^2)/(1 + r + r^2)) · (3^(m+1) ∑ μ^2)`!
   - **`shellL2P_sharp_mod3_upper_bound`** & **`shellL2_le_nine_sevenths_prev`**:
     applies identically to the zero-mean `3`-fiber oscillation `fiberOsc`, proving UNCONDITIONALLY
     **`shellL2 (n + 1) ≤ (9 / 7) · shellL2 n`** for EVERY `n : ℕ` (beating the trivial `5/3` bound!).

3. **§3 Exact Sharpness on the `T_4`-Orbit Density `f_W` & `1`-Step Positive-Cone Lasota–Yorke Barrier (`∀ p ∈ (0, 1)`)**:
   - **`tFourOrbitMeasure_saturates_sharp_mod3_bound`** & **`no_one_step_positive_cone_lasota_yorke_all_p`**:
     constructs the explicit normalized probability density `tFourOrbitMeasure p m K` (`≥ 0`, `∑ = 1`,
     satisfying the exact mod-`3` law!) supported on `3 K` steps of the `T_4`-orbit, proving it saturates
     `3(1 - r + r^2)/(1 + r + r^2) = 1 + 2p^2/(3 - 3p + p^2) > 1` arbitrarily closely while `3^m ∑ μ^2 → ∞`,
     killing EVERY `1`-step positive-cone Lasota–Yorke inequality for ALL `p ∈ (0, 1)`!

4. **§4 Complete ALL-`d` (`∀ d ≥ 2`) Single-Delta `δ_{-1}` Exact Lower Bound & Positive-Cone Lasota–Yorke Barrier #7**:
   - Using ONLY non-negativity (`(a + b)^2 ≥ a^2 + 2ab + b^2`) + the disjoint step-`j` colliding families
     `(1^j, 1, v + 2, u) ↔ (1^j, 2, v, u)` (`0 ≤ j ≤ d - 2`) starting at `x_0 = -1`, proves for
     **EVERY `p ∈ (0, 1)`, EVERY `d ≥ 2`, AND EVERY SINGLE `m : ℕ`** (ZERO `m ≥ m_0` restriction!):
     `3^(m+d) ∑ (markovOpPIter p m d δ_{-1})^2 ≥ (Λ(3, p)^d + (18 p^3 r^3 / (2 - p)) · ∑_{j < d-1} (3 p^2)^j Λ(3, p)^{d-2-j}) · 3^m`!
   - At **CRITICAL COLLATZ `p = 1/2`**: **`≥ (7 / 4 - (3 / 4)^d) · 3^m`** for **ALL `d ≥ 2, ALL m : ℕ`**
     (`d = 2 → 19/16`, `d = 3 → 85/64`, `d = 4 → 367/256`, monotonically approaching `7/4`!), proving
     **`no_all_d_positive_cone_lasota_yorke_half`** for EVERY `d ≥ 2`, EVERY `θ < 7/4 - (3/4)^d`, EVERY `C : ℝ`!
-/

namespace WallOneSharpNineSeventhsBoundAndAllDPositiveConeLasotaYorkeBarrier

open scoped BigOperators
open Filter Topology
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder
open WallOneGeneralizedAPCriticalityOperatorNormIllusionAndFiftyOnePointLadder
open WallOneUnitaryShiftGramBarrierRationalInjectivityAndFiftyTwoPointLadder
open WallOneTwoAdicCollisionClassificationTwoStepTraceBarrierAndSubcriticalPhase
open WallOneAllDOperatorNormIllusionSubcriticalShiftedBlowupAndExactLqSharpness
open WallOneTelescopingKernelMinkowskiBarrierAndQuarterConeContraction
open WallOneIntegerCommutatorChasmRealSpaceFiberSingularBarrierAndJointLaw

-- ============================================================================
-- §1. EXPLICIT `p`-PARAMETRIC REAL-SPACE SYRACUSE TRANSFER OPERATOR `markovOpP`
-- ============================================================================

/-- Explicit `1`-step real-space `p`-Syracuse (`V ≥ 1`) transfer operator `P_p : ℝ^{3^m} → ℝ^{3^(m+1)}`:
unique solution `ν` of `ν(x) = (1 - p) ν(2 x) + p · [2x ≡ 1 mod 3] μ((2x)/3)`. -/
noncomputable def markovOpP (p : ℝ) (m : ℕ) (μ : ZMod (3 ^ m) → ℝ)
    (x : ZMod (3 ^ (m + 1))) : ℝ :=
  ((1 - (1 - p) ^ (2 * 3 ^ m))⁻¹) *
    ∑ j ∈ Finset.range (2 * 3 ^ m),
      p * (1 - p) ^ j *
        (if ((2 : ZMod (3 ^ (m + 1))) ^ (j + 1) * x).val % 3 = 1 then
          μ (((((2 : ZMod (3 ^ (m + 1))) ^ (j + 1) * x).val / 3 : ℕ) : ZMod (3 ^ m)))
        else 0)

/-- `d`-step iterated real-space `p`-Syracuse transfer operator `P_p^d : ℝ^{3^m} → ℝ^{3^(m+d)}`. -/
noncomputable def markovOpPIter (p : ℝ) (m : ℕ) :
    (d : ℕ) → (ZMod (3 ^ m) → ℝ) → (ZMod (3 ^ (m + d)) → ℝ)
  | 0, μ => μ
  | d + 1, μ => markovOpP p (m + d) (markovOpPIter p m d μ)

private theorem two_pow_two_mul_three_pow_zmod_w5 (m : ℕ) :
    (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m) = 1 := by
  have h : (2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = -1 := two_pow_three_pow_eq_neg_one m
  calc (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m)
      = ((2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) ^ 2 := by rw [mul_comm, pow_mul]
    _ = (-1) ^ 2 := by rw [h]
    _ = 1 := by norm_num

private theorem four_pow_three_pow_zmod_one_w5 (m : ℕ) :
    (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = 1 := by
  have h2 : (2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = -1 := two_pow_three_pow_eq_neg_one m
  calc (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)
      = ((2 : ZMod (3 ^ (m + 1))) ^ 2) ^ (3 ^ m) := by norm_num
    _ = ((2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (-1) ^ 2 := by rw [h2]
    _ = 1 := by norm_num

private theorem fourPowMod_natCast_w5 (m k : ℕ) :
    fourPowMod m (k : ZMod (3 ^ m)) = (4 : ZMod (3 ^ (m + 1))) ^ k := by
  unfold fourPowMod
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k (3 ^ m)]
  rw [pow_add (4 : ZMod (3 ^ (m + 1))), pow_mul (4 : ZMod (3 ^ (m + 1))),
    four_pow_three_pow_zmod_one_w5 m, one_pow, one_mul]

private theorem fourPowMod_add_w5 (m : ℕ) (a b : ZMod (3 ^ m)) :
    fourPowMod m (a + b) = fourPowMod m a * fourPowMod m b := by
  have hab : a + b = ((a.val + b.val : ℕ) : ZMod (3 ^ m)) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hab, fourPowMod_natCast_w5, pow_add (4 : ZMod (3 ^ (m + 1))) a.val b.val]
  rfl

private theorem fourPowMod_val_mod3_w5 (m : ℕ) (a : ZMod (3 ^ m)) :
    (fourPowMod m a).val % 3 = 1 := by
  unfold fourPowMod
  have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
  have hcast : (4 : ZMod (3 ^ (m + 1))) ^ a.val = ((4 ^ a.val : ℕ) : ZMod (3 ^ (m + 1))) := by
    push_cast; rfl
  rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
  induction a.val with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem fourPowMod_injective_w5 (m : ℕ) : Function.Injective (fourPowMod m) := by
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

theorem fourPowMod_bijective_div3 (m : ℕ) :
    Function.Bijective (fun a : ZMod (3 ^ m) => (((fourPowMod m a).val / 3 : ℕ) : ZMod (3 ^ m))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro a₁ a₂ h
  have hlt1 : (fourPowMod m a₁).val / 3 < 3 ^ m := by
    have h' := (fourPowMod m a₁).val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
  have hlt2 : (fourPowMod m a₂).val / 3 < 3 ^ m := by
    have h' := (fourPowMod m a₂).val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hv
  have hm1 := fourPowMod_val_mod3_w5 m a₁
  have hm2 := fourPowMod_val_mod3_w5 m a₂
  exact fourPowMod_injective_w5 m (ZMod.val_injective _ (by omega))

/-- Exact fixed-point recurrence for `markovOpP p m μ`. -/
theorem markovOpP_step_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (μ : ZMod (3 ^ m) → ℝ) (x : ZMod (3 ^ (m + 1))) :
    markovOpP p m μ x =
      (1 - p) * markovOpP p m μ (2 * x) +
        p * if ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 = 1 then
          μ ((((2 : ZMod (3 ^ (m + 1))) * x).val / 3 : ℕ) : ZMod (3 ^ m))
        else 0 := by
  let L := 2 * 3 ^ m
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hden_ne : 1 - r ^ L ≠ 0 := by
    have hlt : r ^ L < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
    linarith
  let src : ZMod (3 ^ (m + 1)) → ℝ := fun z =>
    if z.val % 3 = 1 then μ ((z.val / 3 : ℕ) : ZMod (3 ^ m)) else 0
  let term : ℕ → ℝ := fun j => p * r ^ j * src ((2 : ZMod (3 ^ (m + 1))) ^ (j + 1) * x)
  have hS2 :
      r * ∑ j ∈ Finset.range L, p * r ^ j * src ((2 : ZMod (3 ^ (m + 1))) ^ (j + 1) * (2 * x)) =
        ∑ j ∈ Finset.range L, term (j + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [term]
    have h2 : (2 : ZMod (3 ^ (m + 1))) ^ (j + 1) * (2 * x) =
        (2 : ZMod (3 ^ (m + 1))) ^ (j + 2) * x := by
      rw [pow_succ (2 : ZMod (3 ^ (m + 1))) (j + 1)]; ring
    rw [h2, pow_succ' r j]; ring
  have htele : ∑ j ∈ Finset.range L, term j - ∑ j ∈ Finset.range L, term (j + 1) =
      term 0 - term L := by
    have h1 : ∑ j ∈ Finset.range (L + 1), term j = (∑ j ∈ Finset.range L, term (j + 1)) + term 0 :=
      Finset.sum_range_succ' term L
    have h2 : ∑ j ∈ Finset.range (L + 1), term j = (∑ j ∈ Finset.range L, term j) + term L :=
      Finset.sum_range_succ term L
    linarith
  have hdiff : term 0 - term L = (1 - r ^ L) * (p * src (2 * x)) := by
    dsimp only [term, L]
    rw [pow_zero r, mul_one, zero_add, pow_one,
      pow_succ (2 : ZMod (3 ^ (m + 1))) (2 * 3 ^ m), two_pow_two_mul_three_pow_zmod_w5 m, one_mul]
    ring
  unfold markovOpP
  change (1 - r ^ L)⁻¹ * ∑ j ∈ Finset.range L, term j =
    r * ((1 - r ^ L)⁻¹ * ∑ j ∈ Finset.range L, p * r ^ j * src ((2 : ZMod (3 ^ (m + 1))) ^ (j + 1) * (2 * x))) +
    p * src (2 * x)
  rw [mul_left_comm, hS2]
  have hcalc : (1 - r ^ L)⁻¹ * (∑ j ∈ Finset.range L, term j - ∑ j ∈ Finset.range L, term (j + 1)) =
      p * src (2 * x) := by
    rw [htele, hdiff, ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
  linarith

theorem markovOpP_unique {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (μ : ZMod (3 ^ m) → ℝ) (ν : ZMod (3 ^ (m + 1)) → ℝ)
    (hstep : ∀ x : ZMod (3 ^ (m + 1)),
      ν x = (1 - p) * ν (2 * x) +
        p * if ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 = 1 then
          μ ((((2 : ZMod (3 ^ (m + 1))) * x).val / 3 : ℕ) : ZMod (3 ^ m))
        else 0) :
    ν = markovOpP p m μ := by
  let d : ZMod (3 ^ (m + 1)) → ℝ := fun x => ν x - markovOpP p m μ x
  have hd_step : ∀ x, d x = (1 - p) * d (2 * x) := fun x => by
    dsimp only [d]; linarith [hstep x, markovOpP_step_eq hp0 hp1 m μ x]
  have hd_pow : ∀ k : ℕ, ∀ x, d x = (1 - p) ^ k * d ((2 : ZMod (3 ^ (m + 1))) ^ k * x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ihk =>
        intro x
        rw [hd_step x, ihk (2 * x), pow_succ' (1 - p) k]
        have h2 : (2 : ZMod (3 ^ (m + 1))) ^ k * (2 * x) = (2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x := by
          rw [pow_succ (2 : ZMod (3 ^ (m + 1))) k]; ring
        rw [h2]; ring
  funext x
  have hper := hd_pow (2 * 3 ^ m) x
  rw [two_pow_two_mul_three_pow_zmod_w5 m, one_mul] at hper
  have hlt : (1 - p) ^ (2 * 3 ^ m) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by positivity)
  have h0 : d x = 0 := by nlinarith
  exact sub_eq_zero.mp h0

theorem markovOpP_syrMeasureP {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    markovOpP p m (syrMeasureP p m) = syrMeasureP p (m + 1) :=
  (markovOpP_unique hp0 hp1 m (syrMeasureP p m) (syrMeasureP p (m + 1))
    (syrMeasureP_step_eq hp0 hp1 m)).symm

theorem markovOpP_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (μ : ZMod (3 ^ m) → ℝ) (hμ : ∀ y, 0 ≤ μ y) (x : ZMod (3 ^ (m + 1))) :
    0 ≤ markovOpP p m μ x := by
  unfold markovOpP
  have hden_pos : 0 < 1 - (1 - p) ^ (2 * 3 ^ m) := by
    have : (1 - p) ^ (2 * 3 ^ m) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by positivity)
    linarith
  refine mul_nonneg (inv_nonneg.mpr hden_pos.le) (Finset.sum_nonneg fun j _ => ?_)
  refine mul_nonneg (by have : 0 ≤ (1 - p) ^ j := pow_nonneg (by linarith) j; positivity) ?_
  split_ifs
  · exact hμ _
  · exact le_rfl

theorem markovOpP_sum_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (μ : ZMod (3 ^ m) → ℝ) :
    ∑ x : ZMod (3 ^ (m + 1)), markovOpP p m μ x = ∑ y : ZMod (3 ^ m), μ y := by
  let eMul2 : ZMod (3 ^ (m + 1)) ≃ ZMod (3 ^ (m + 1)) :=
    { toFun := fun x => 2 * x
      invFun := fun x => inv2ModThreePow (m + 1) * x
      left_inv := fun x => by
        dsimp only; rw [← mul_assoc, mul_comm (inv2ModThreePow (m + 1)) 2, two_mul_inv2ModThreePow, one_mul]
      right_inv := fun x => by
        dsimp only; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul] }
  have hsum2 : ∑ x : ZMod (3 ^ (m + 1)), markovOpP p m μ (2 * x) =
      ∑ x : ZMod (3 ^ (m + 1)), markovOpP p m μ x :=
    Fintype.sum_equiv eMul2 _ _ fun _ => rfl
  have hsum_src :
      ∑ x : ZMod (3 ^ (m + 1)),
          (if ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 = 1 then
            μ ((((2 : ZMod (3 ^ (m + 1))) * x).val / 3 : ℕ) : ZMod (3 ^ m)) else 0) =
        ∑ y : ZMod (3 ^ m), μ y := by
    have hre :
        ∑ x : ZMod (3 ^ (m + 1)),
            (if ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 = 1 then
              μ ((((2 : ZMod (3 ^ (m + 1))) * x).val / 3 : ℕ) : ZMod (3 ^ m)) else 0) =
          ∑ z : ZMod (3 ^ (m + 1)),
            (if z.val % 3 = 1 then μ ((z.val / 3 : ℕ) : ZMod (3 ^ m)) else 0) :=
      Fintype.sum_equiv eMul2 _ _ fun _ => rfl
    rw [hre, ← Finset.sum_filter]
    refine (Finset.sum_bij (fun (y : ZMod (3 ^ m)) _ =>
        (3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1) ?_ ?_ ?_ ?_).symm
    · intro y _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : 3 * y.val + 1 < 3 ^ (m + 1) := by
        have h := y.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
      have hc : (3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1 =
          ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; ring
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
    · intro y₁ _ y₂ _ h
      have hval : ∀ y : ZMod (3 ^ m),
          ((3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1).val = 3 * y.val + 1 := by
        intro y
        have hlt : 3 * y.val + 1 < 3 ^ (m + 1) := by
          have h := y.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
        have hc : (3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1 =
            ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; ring
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hv := congrArg ZMod.val h
      rw [hval y₁, hval y₂] at hv
      exact ZMod.val_injective (3 ^ m) (by omega)
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hlt : z.val / 3 < 3 ^ m := by
        have h := z.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
      refine ⟨((z.val / 3 : ℕ) : ZMod (3 ^ m)), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hd : 3 * (z.val / 3) + 1 = z.val := by omega
      have hc : ((3 * (z.val / 3) + 1 : ℕ) : ZMod (3 ^ (m + 1))) = z := by rw [hd, ZMod.natCast_zmod_val]
      simpa using hc
    · intro y _
      have hlt : 3 * y.val + 1 < 3 ^ (m + 1) := by
        have h := y.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
      have hc : (3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1 =
          ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; ring
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, show (3 * y.val + 1) / 3 = y.val by omega,
        ZMod.natCast_zmod_val]
  have htot : ∑ x : ZMod (3 ^ (m + 1)), markovOpP p m μ x =
      (1 - p) * ∑ x : ZMod (3 ^ (m + 1)), markovOpP p m μ x + p * ∑ y : ZMod (3 ^ m), μ y := by
    calc ∑ x : ZMod (3 ^ (m + 1)), markovOpP p m μ x
        = ∑ x : ZMod (3 ^ (m + 1)), ((1 - p) * markovOpP p m μ (2 * x) +
            p * if ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 = 1 then
              μ ((((2 : ZMod (3 ^ (m + 1))) * x).val / 3 : ℕ) : ZMod (3 ^ m)) else 0) :=
            Finset.sum_congr rfl fun x _ => markovOpP_step_eq hp0 hp1 m μ x
      _ = (1 - p) * ∑ x : ZMod (3 ^ (m + 1)), markovOpP p m μ (2 * x) +
          p * ∑ x : ZMod (3 ^ (m + 1)),
            (if ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 = 1 then
              μ ((((2 : ZMod (3 ^ (m + 1))) * x).val / 3 : ℕ) : ZMod (3 ^ m)) else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [hsum2, hsum_src]
  nlinarith

theorem markovOpP_mod3_laws {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (μ : ZMod (3 ^ m) → ℝ) :
    (∀ x : ZMod (3 ^ (m + 1)), x.val % 3 = 0 → markovOpP p m μ x = 0) ∧
    (∀ x : ZMod (3 ^ (m + 1)), x.val % 3 = 1 →
      markovOpP p m μ x = (1 - p) * markovOpP p m μ (2 * x)) := by
  have h2m : ∀ (k : ℕ) (x : ZMod (3 ^ (m + 1))),
      ((2 : ZMod (3 ^ (m + 1))) ^ k * x).val % 3 = (2 ^ k * x.val) % 3 := by
    intro k x
    have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    have hc : (2 : ZMod (3 ^ (m + 1))) ^ k * x = ((2 ^ k * x.val : ℕ) : ZMod (3 ^ (m + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · unfold markovOpP
    have hzero : ∀ j ∈ Finset.range (2 * 3 ^ m),
        p * (1 - p) ^ j *
          (if ((2 : ZMod (3 ^ (m + 1))) ^ (j + 1) * x).val % 3 = 1 then
            μ (((((2 : ZMod (3 ^ (m + 1))) ^ (j + 1) * x).val / 3 : ℕ) : ZMod (3 ^ m))) else 0) = 0 := by
      intro j _
      have hm : ((2 : ZMod (3 ^ (m + 1))) ^ (j + 1) * x).val % 3 = 0 := by
        rw [h2m (j + 1) x, Nat.mul_mod, hx, mul_zero]; decide
      rw [hm]; simp
    rw [Finset.sum_eq_zero hzero, mul_zero]
  · have h := markovOpP_step_eq hp0 hp1 m μ x
    have hm : ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 = 2 := by
      have h1 := h2m 1 x
      rw [pow_one, pow_one] at h1
      rw [h1, Nat.mul_mod, hx]
    rw [hm] at h; norm_num at h; exact h

/-- Exact real-space `4^k`-autocorrelation formula for `markovOpP p m μ`:
`3^(m+1) ∑ (P_p μ)^2 = Λ(3, p) · 3^m ∑ μ^2 + (6 p (1 - p) / ((2 - p)(1 - (1 - p)^(2·3^m)))) · 3^m ∑_{k < 3^m} (1 - p)^(2k + 1) ⟨r_μ, S_{k+1} r_μ⟩`! -/
theorem markovOpP_l2_autocorr_exact {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (μ : ZMod (3 ^ m) → ℝ) :
    ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (markovOpP p m μ x) ^ 2 -
      apCriticalityLambda 3 p * (((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (μ y) ^ 2) =
    (6 * p * (1 - p) / ((2 - p) * (1 - (1 - p) ^ (2 * 3 ^ m)))) * ((3 ^ m : ℕ) : ℝ) *
      ∑ k ∈ Finset.range (3 ^ m),
        (1 - p) ^ (2 * k + 1) *
          ∑ a : ZMod (3 ^ m),
            multLogVec m μ a * multLogVec m μ (a + ((k + 1 : ℕ) : ZMod (3 ^ m))) := by
  -- Reduce V ≥ 1 to V ≥ 0 via v(y) = markovOpP p m μ (inv2 * y), then apply markovStepL2_eq_multLog_dft!
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h2p_pos : 0 < 2 - p := by linarith
  have hden_pos : 0 < 1 - r ^ (2 * 3 ^ m) := by
    have : r ^ (2 * 3 ^ m) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
    linarith
  let v : ZMod (3 ^ (m + 1)) → ℝ := fun y => markovOpP p m μ (inv2ModThreePow (m + 1) * y)
  have hv_step : ∀ y : ZMod (3 ^ (m + 1)),
      v y = (1 - p) * v (2 * y) +
        p * if y.val % 3 = 1 then μ ((y.val / 3 : ℕ) : ZMod (3 ^ m)) else 0 := by
    intro y
    have hs := markovOpP_step_eq hp0 hp1 m μ (inv2ModThreePow (m + 1) * y)
    have h1 : (2 : ZMod (3 ^ (m + 1))) * (inv2ModThreePow (m + 1) * y) = y := by
      rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
    have h2 : inv2ModThreePow (m + 1) * (2 * y) = y := by
      rw [← mul_assoc, mul_comm (inv2ModThreePow (m + 1)) 2, two_mul_inv2ModThreePow, one_mul]
    dsimp only [v]; rw [h1] at hs; rw [h2]; exact hs
  have hv_l2 : ∑ y : ZMod (3 ^ (m + 1)), (v y) ^ 2 =
      ∑ x : ZMod (3 ^ (m + 1)), (markovOpP p m μ x) ^ 2 := by
    let eInv2 : ZMod (3 ^ (m + 1)) ≃ ZMod (3 ^ (m + 1)) :=
      { toFun := fun y => inv2ModThreePow (m + 1) * y
        invFun := fun x => 2 * x
        left_inv := fun y => by dsimp only; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
        right_inv := fun x => by
          dsimp only; rw [← mul_assoc, mul_comm (inv2ModThreePow (m + 1)) 2, two_mul_inv2ModThreePow, one_mul] }
    exact Fintype.sum_equiv eInv2 _ _ fun _ => rfl
  have hdft := markovStepL2_eq_multLog_dft hp0 hp1 m μ v hv_step
  rw [hv_l2] at hdft
  rw [hdft]
  -- Convert DFT * multLogKernel back to exact finite 4^k-autocorrelation via geom_sum!
  let u := multLogVec m μ
  have hstar_dft : ∀ η : ZMod (3 ^ m),
      starRingEnd ℂ (dft3 m (fun a => (u a : ℂ)) η) = dft3 m (fun a => (u a : ℂ)) (-η) := by
    intro η; unfold dft3; rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, Complex.conj_ofReal, e3_conj]; congr 2; ring
  have hinv_sum : ∀ x : ZMod (3 ^ m),
      ∑ η : ZMod (3 ^ m), e3 m (η * x) = if x = 0 then ((3 ^ m : ℕ) : ℂ) else 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [ZMod.card]
    · simp only [hx, ↓reduceIte]
      have hne1 : e3 m x ≠ 1 := e3_ne_one_of_ne_zero hx
      have hshift : e3 m x * ∑ η : ZMod (3 ^ m), e3 m (η * x) = ∑ η : ZMod (3 ^ m), e3 m (η * x) := by
        rw [Finset.mul_sum]
        let e : ZMod (3 ^ m) ≃ ZMod (3 ^ m) := Equiv.addRight 1
        refine Fintype.sum_equiv e _ _ fun η => ?_
        have he : e η = η + 1 := rfl
        rw [he, ← e3_add]; congr 1; ring
      have hfac : (e3 m x - 1) * ∑ η : ZMod (3 ^ m), e3 m (η * x) = 0 := by linear_combination hshift
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
  have hautocorr : ∀ k : ℕ,
      (((3 ^ m : ℕ) : ℝ) * ∑ a : ZMod (3 ^ m), u a * u (a + ((k + 1 : ℕ) : ZMod (3 ^ m))) : ℂ) =
        ∑ η : ZMod (3 ^ m),
          ((‖dft3 m (fun a => (u a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) * e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m))) := by
    intro k
    have hns : ∀ η, ((‖dft3 m (fun a => (u a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) =
        dft3 m (fun a => (u a : ℂ)) (-η) * dft3 m (fun a => (u a : ℂ)) η := fun η => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, hstar_dft]
    simp_rw [hns]
    have hexp :
        ∑ η : ZMod (3 ^ m),
          dft3 m (fun a => (u a : ℂ)) (-η) * dft3 m (fun a => (u a : ℂ)) η *
            e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m))) =
        ∑ a : ZMod (3 ^ m), ∑ b : ZMod (3 ^ m),
          (u a : ℂ) * (u b : ℂ) *
            ∑ η : ZMod (3 ^ m), e3 m (η * (b + ((k + 1 : ℕ) : ZMod (3 ^ m)) - a)) := by
      have hpt : ∀ η : ZMod (3 ^ m),
          dft3 m (fun a => (u a : ℂ)) (-η) * dft3 m (fun a => (u a : ℂ)) η *
            e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m))) =
          ∑ a : ZMod (3 ^ m), ∑ b : ZMod (3 ^ m),
            (u a : ℂ) * (u b : ℂ) * e3 m (η * (b + ((k + 1 : ℕ) : ZMod (3 ^ m)) - a)) := by
        intro η; unfold dft3; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        have he : e3 m (-η * a) * e3 m (η * b) * e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m))) =
            e3 m (η * (b + ((k + 1 : ℕ) : ZMod (3 ^ m)) - a)) := by
          rw [← e3_add, ← e3_add]; congr 1; ring
        calc (u a : ℂ) * e3 m (-η * a) * ((u b : ℂ) * e3 m (η * b)) *
              e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m)))
            = (u a : ℂ) * (u b : ℂ) * (e3 m (-η * a) * e3 m (η * b) *
              e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m)))) := by ring
          _ = _ := by rw [he]
      simp_rw [hpt]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
    rw [hexp]; simp_rw [hinv_sum]
    have hcoll :
        ∑ a : ZMod (3 ^ m), ∑ b : ZMod (3 ^ m),
            (u a : ℂ) * (u b : ℂ) * (if b + ((k + 1 : ℕ) : ZMod (3 ^ m)) - a = 0 then ((3 ^ m : ℕ) : ℂ) else 0) =
          ((3 ^ m : ℕ) : ℂ) * ∑ a : ZMod (3 ^ m), (u a : ℂ) * (u (a - ((k + 1 : ℕ) : ZMod (3 ^ m))) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (a - ((k + 1 : ℕ) : ZMod (3 ^ m)))]
      · have h0 : (a - ((k + 1 : ℕ) : ZMod (3 ^ m))) + ((k + 1 : ℕ) : ZMod (3 ^ m)) - a = 0 := by ring
        rw [h0]; simp; ring
      · intro b _ hne
        have hne0 : b + ((k + 1 : ℕ) : ZMod (3 ^ m)) - a ≠ 0 := fun h0 => hne (by linear_combination h0)
        split_ifs with h0
        · exact (hne0 h0).elim
        · exact mul_zero _
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcoll]
    have hsymm : ∑ a : ZMod (3 ^ m), (u a : ℂ) * (u (a - ((k + 1 : ℕ) : ZMod (3 ^ m))) : ℂ) =
        ∑ a : ZMod (3 ^ m), (u a : ℂ) * (u (a + ((k + 1 : ℕ) : ZMod (3 ^ m))) : ℂ) := by
      let e : ZMod (3 ^ m) ≃ ZMod (3 ^ m) := Equiv.addRight (-((k + 1 : ℕ) : ZMod (3 ^ m)))
      refine Fintype.sum_equiv e _ _ fun a => ?_
      have he : e a = a + -((k + 1 : ℕ) : ZMod (3 ^ m)) := rfl
      rw [he, sub_eq_add_neg, show a + -((k + 1 : ℕ) : ZMod (3 ^ m)) + ((k + 1 : ℕ) : ZMod (3 ^ m)) = a by ring, mul_comm]
    rw [hsymm, Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_mul]
  -- Evaluate the geometric sum on the complex side and take .re!
  have hC :
      (((6 * p * r / ((2 - p) * (1 - r ^ (2 * 3 ^ m)))) * ((3 ^ m : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (3 ^ m), r ^ (2 * k + 1) *
          ∑ a : ZMod (3 ^ m), u a * u (a + ((k + 1 : ℕ) : ZMod (3 ^ m))) : ℝ) : ℂ) =
      ∑ η : ZMod (3 ^ m),
        ((‖dft3 m (fun a => (u a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) *
          (((6 * p * r ^ 2 / (2 - p) : ℝ) : ℂ) * (e3 m η / (1 - ((r ^ 2 : ℝ) : ℂ) * e3 m η))) := by
    have hstep1 :
        (((6 * p * r / ((2 - p) * (1 - r ^ (2 * 3 ^ m)))) * ((3 ^ m : ℕ) : ℝ) *
          ∑ k ∈ Finset.range (3 ^ m), r ^ (2 * k + 1) *
            ∑ a : ZMod (3 ^ m), u a * u (a + ((k + 1 : ℕ) : ZMod (3 ^ m))) : ℝ) : ℂ) =
        ((6 * p * r / ((2 - p) * (1 - r ^ (2 * 3 ^ m))) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (3 ^ m), ((r ^ (2 * k + 1) : ℝ) : ℂ) *
            (((3 ^ m : ℕ) : ℝ) * ∑ a : ZMod (3 ^ m), u a * u (a + ((k + 1 : ℕ) : ZMod (3 ^ m))) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [hstep1]
    simp_rw [hautocorr, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    have hpull :
        ∑ k ∈ Finset.range (3 ^ m),
          ((6 * p * r / ((2 - p) * (1 - r ^ (2 * 3 ^ m))) : ℝ) : ℂ) *
            (((r ^ (2 * k + 1) : ℝ) : ℂ) *
              (((‖dft3 m (fun a => (u a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) * e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m))))) =
        ((‖dft3 m (fun a => (u a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) *
          (((6 * p * r / ((2 - p) * (1 - r ^ (2 * 3 ^ m))) : ℝ) : ℂ) *
            ∑ k ∈ Finset.range (3 ^ m),
              ((r ^ (2 * k + 1) : ℝ) : ℂ) * e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m)))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull]; congr 1
    -- Geometric sum evaluation!
    let z : ℂ := ((r ^ 2 : ℝ) : ℂ) * e3 m η
    have hz_lt1 : ‖z‖ < 1 := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hr0), e3_norm, mul_one]
      nlinarith
    have hz_ne1 : z ≠ 1 := fun h1 => by rw [h1, norm_one] at hz_lt1; linarith
    have he_pow : ∀ t : ℕ, (e3 m η) ^ t = e3 m (η * (t : ZMod (3 ^ m))) := by
      intro t
      induction t with
      | zero => simp
      | succ t iht => rw [pow_succ, iht, ← e3_add]; congr 1; push_cast; ring
    have hzN : z ^ (3 ^ m) = ((r ^ (2 * 3 ^ m) : ℝ) : ℂ) := by
      dsimp only [z]; rw [mul_pow, he_pow, ZMod.natCast_self, mul_zero, e3_zero, mul_one,
        ← Complex.ofReal_pow, ← pow_mul]
    have hterm : ∀ k : ℕ, ((r ^ (2 * k + 1) : ℝ) : ℂ) * e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m))) =
        ((r : ℂ) * e3 m η) * z ^ k := by
      intro k
      have hek : e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m))) = e3 m η * (e3 m η) ^ k := by
        rw [he_pow, ← e3_add]; congr 1; push_cast; ring
      rw [hek]; dsimp only [z]; rw [mul_pow, ← Complex.ofReal_pow, ← pow_mul, pow_succ r (2 * k)]
      push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum, geom_sum_eq hz_ne1, hzN]
    have h2pC : ((2 - p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2p_pos.ne'
    have hdenC : ((1 - r ^ (2 * 3 ^ m) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    have hz1C : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
    have h1zC : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
    change ((6 * p * r / ((2 - p) * (1 - r ^ (2 * 3 ^ m))) : ℝ) : ℂ) *
        ((r : ℂ) * e3 m η * ((((r ^ (2 * 3 ^ m) : ℝ) : ℂ) - 1) / (z - 1))) =
      ((6 * p * r ^ 2 / (2 - p) : ℝ) : ℂ) * (e3 m η / (1 - z))
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_div]
    rw [Complex.ofReal_mul (2 - p) (1 - r ^ (2 * 3 ^ m))]
    field_simp [h2pC, hdenC, hz1C, h1zC]
    push_cast; ring
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  dsimp only [r, u] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  -- Evaluate (e3 m η / (1 - r^2 * e3 m η)).re!
  set θ : ℝ := 2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)
  have he : e3 m η = ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [e3_eq_exp_ofReal, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hden_eq : 1 - ((r ^ 2 : ℝ) : ℂ) * e3 m η =
      ((1 - r ^ 2 * Real.cos θ : ℝ) : ℂ) + ((-(r ^ 2 * Real.sin θ) : ℝ) : ℂ) * Complex.I := by
    rw [he]; push_cast; ring
  have hden_ns : Complex.normSq (1 - ((r ^ 2 : ℝ) : ℂ) * e3 m η) = 1 + r ^ 4 - 2 * r ^ 2 * Real.cos θ := by
    rw [hden_eq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have hsc := Real.sin_sq_add_cos_sq θ
    calc (1 - r ^ 2 * Real.cos θ) * (1 - r ^ 2 * Real.cos θ) +
          -(r ^ 2 * Real.sin θ) * -(r ^ 2 * Real.sin θ)
        = 1 - 2 * r ^ 2 * Real.cos θ + r ^ 4 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = _ := by rw [hsc]; ring
  have hdiv_re : (e3 m η / (1 - ((r ^ 2 : ℝ) : ℂ) * e3 m η)).re =
      (Real.cos θ - r ^ 2) / (1 + r ^ 4 - 2 * r ^ 2 * Real.cos θ) := by
    rw [Complex.div_re, hden_ns, hden_eq, he]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [← add_div]
    congr 1
    calc Real.cos θ * (1 - r ^ 2 * Real.cos θ) + Real.sin θ * -(r ^ 2 * Real.sin θ)
        = Real.cos θ - r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = Real.cos θ - r ^ 2 := by rw [hsc]; ring
  rw [hdiv_re]; unfold multLogKernel; dsimp only [r]

-- ============================================================================
-- §2. UNCONDITIONAL SHARP `9/7` MOD-`3` `L^2` UPPER BOUND (`[IX1B]`)
--     (`∀ p ∈ (0, 1), ∀ m : ℕ`: `3(1 - r + r^2) / (1 + r + r^2)`)
-- ============================================================================

/-- Sharp mod-`3` `1`-step `L^2` bound factor `B_3(p) = 3(1 - (1 - p) + (1 - p)^2)/(1 + (1 - p) + (1 - p)^2)`.
At `p = 1/2`, `B_3(1/2) = 9/7`! -/
noncomputable def sharpMod3Factor (p : ℝ) : ℝ :=
  3 * (1 - (1 - p) + (1 - p) ^ 2) / (1 + (1 - p) + (1 - p) ^ 2)

theorem sharpMod3Factor_half : sharpMod3Factor (1 / 2) = 9 / 7 := by
  unfold sharpMod3Factor; norm_num

theorem sharpMod3Factor_gt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 < sharpMod3Factor p := by
  unfold sharpMod3Factor
  have hr0 : 0 < 1 - p := by linarith
  have hden : 0 < 1 + (1 - p) + (1 - p) ^ 2 := by positivity
  rw [one_lt_div hden]
  have hdiff : 3 * (1 - (1 - p) + (1 - p) ^ 2) - (1 + (1 - p) + (1 - p) ^ 2) = 2 * p ^ 2 := by ring
  nlinarith [sq_pos_of_pos hp0]

private theorem fourPowMod_div3_mod3 (m : ℕ) (a : ZMod (3 ^ (m + 1))) :
    ((fourPowMod (m + 1) a).val / 3) % 3 = a.val % 3 := by
  have h9dvd : 9 ∣ 3 ^ (m + 2) := by
    have : 3 ^ (m + 2) = 9 * 3 ^ m := by rw [pow_add]; norm_num; ring
    rw [this]; exact dvd_mul_right 9 _
  have h4mod9 : ∀ n : ℕ, 4 ^ n % 9 = if n % 3 = 0 then 1 else if n % 3 = 1 then 4 else 7 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
        rw [pow_succ, Nat.mul_mod, ih]
        split_ifs <;> omega
  have hmod9 : (fourPowMod (m + 1) a).val % 9 = 4 ^ a.val % 9 := by
    unfold fourPowMod
    have hc : (4 : ZMod (3 ^ (m + 2))) ^ a.val = ((4 ^ a.val : ℕ) : ZMod (3 ^ (m + 2))) := by push_cast; rfl
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h9dvd]
  have hdiv9 : ∀ n : ℕ, (n / 3) % 3 = (n % 9) / 3 := by intro n; omega
  rw [hdiv9, hmod9, h4mod9 a.val]
  split_ifs <;> omega

/-- **SHARP `5`-LINE MOD-`3` `L^2` UPPER BOUND FOR ANY VECTOR SATISFYING THE MOD-`3` LAW (`[IX1B]`)**:
For EVERY `p ∈ (0, 1)`, EVERY `m : ℕ`, and EVERY `μ : ZMod (3^(m+1)) → ℝ` with
`μ(3z) = 0` and `μ(3z + 1) = (1 - p) · μ(2(3z + 1))` (automatically true for EVERY `μ` in the range
of `markovOpP p m` AND for every `fiberOsc`!):
1. Exact correlation bounds on `u = multLogVec (m + 1) μ`:
   - `3 ∣ s`: `⟨u, S_s u⟩ ≤ ‖u‖_2^2`,
   - `3 ∤ s`: `⟨u, S_s u⟩ ≤ ((1 - p) / (1 + (1 - p)^2)) · ‖u‖_2^2`,
2. Exact sharp upper bound:
   `3^(m+2) ∑ (markovOpP p (m+1) μ)^2 ≤ sharpMod3Factor p · (3^(m+1) ∑ μ^2)`! -/
theorem markovOpP_sharp_mod3_l2_upper_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (μ : ZMod (3 ^ (m + 1)) → ℝ)
    (h0 : ∀ x : ZMod (3 ^ (m + 1)), x.val % 3 = 0 → μ x = 0)
    (h1 : ∀ x : ZMod (3 ^ (m + 1)), x.val % 3 = 1 → μ x = (1 - p) * μ (2 * x)) :
    ((3 ^ (m + 2) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 2)), (markovOpP p (m + 1) μ x) ^ 2 ≤
      sharpMod3Factor p * (((3 ^ (m + 1) : ℕ) : ℝ) * ∑ y : ZMod (3 ^ (m + 1)), (μ y) ^ 2) := by
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h2p_pos : 0 < 2 - p := by linarith
  let u := multLogVec (m + 1) μ
  let E : ℝ := ∑ y : ZMod (3 ^ (m + 1)), (μ y) ^ 2
  have hE_u : ∑ a : ZMod (3 ^ (m + 1)), (u a) ^ 2 = E := by
    let eLog := Equiv.ofBijective _ (fourPowMod_bijective_div3 (m + 1))
    exact Fintype.sum_equiv eLog _ _ fun _ => rfl
  -- Partition u by a.val % 3 ∈ {0, 1, 2}: u(a) = 0 on 0, E1 = r^2 * E2!
  let A1 := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun a => a.val % 3 = 1)
  let A2 := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun a => a.val % 3 = 2)
  have hu0 : ∀ a : ZMod (3 ^ (m + 1)), a.val % 3 = 0 → u a = 0 := by
    intro a ha; unfold u multLogVec
    apply h0
    have hlt : (fourPowMod (m + 1) a).val / 3 < 3 ^ (m + 1) := by
      have h := (fourPowMod (m + 1) a).val_lt
      have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1); omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, fourPowMod_div3_mod3 m a, ha]
  have hE1_eq : ∑ a ∈ A1, (u a) ^ 2 = r ^ 2 * ∑ a ∈ A2, (u a) ^ 2 := by
    -- Map A1 → {x % 3 = 1} and A2 → {x % 3 = 2} via eLog, then use x ↦ 2 * x!
    let X1 := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => x.val % 3 = 1)
    let X2 := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => x.val % 3 = 2)
    have hbij_mod : ∀ c : ℕ,
        ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun a => a.val % 3 = c), (u a) ^ 2 =
          ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => x.val % 3 = c), (μ x) ^ 2 := by
      intro c
      let fLog : ZMod (3 ^ (m + 1)) → ZMod (3 ^ (m + 1)) :=
        fun a => (((fourPowMod (m + 1) a).val / 3 : ℕ) : ZMod (3 ^ (m + 1)))
      have hf_mod : ∀ a, (fLog a).val % 3 = a.val % 3 := by
        intro a; dsimp only [fLog]
        have hlt : (fourPowMod (m + 1) a).val / 3 < 3 ^ (m + 1) := by
          have h := (fourPowMod (m + 1) a).val_lt
          have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1); omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, fourPowMod_div3_mod3 m a]
      refine Finset.sum_bij (fun a _ => fLog a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [hf_mod a, ha]
      · intro a₁ _ a₂ _ h; exact (fourPowMod_bijective_div3 (m + 1)).1 h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨a, ha⟩ := (fourPowMod_bijective_div3 (m + 1)).2 x
        have ha' : fLog a = x := ha
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha'⟩
        rw [← hf_mod a, ha', hx]
      · intro _ _; rfl
    rw [hbij_mod 1, hbij_mod 2, Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => (2 : ZMod (3 ^ (m + 1))) * x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
      have hc : (2 : ZMod (3 ^ (m + 1))) * x = ((2 * x.val : ℕ) : ZMod (3 ^ (m + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.mul_mod, hx]
    · intro x₁ _ x₂ _ h
      have := congrArg (inv2ModThreePow (m + 1) * ·) h
      rw [← mul_assoc, ← mul_assoc, mul_comm (inv2ModThreePow (m + 1)) 2,
        two_mul_inv2ModThreePow, one_mul, one_mul] at this
      exact this
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨inv2ModThreePow (m + 1) * y, ?_, by rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
      have h2m : ((2 : ZMod (3 ^ (m + 1))) * (inv2ModThreePow (m + 1) * y)).val % 3 =
          (2 * (inv2ModThreePow (m + 1) * y).val) % 3 := by
        have hc : (2 : ZMod (3 ^ (m + 1))) * (inv2ModThreePow (m + 1) * y) =
            ((2 * (inv2ModThreePow (m + 1) * y).val : ℕ) : ZMod (3 ^ (m + 1))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
      rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul, hy] at h2m; omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [h1 x hx]; dsimp only [r]; ring
  have hE_split : E = ∑ a ∈ A1, (u a) ^ 2 + ∑ a ∈ A2, (u a) ^ 2 := by
    rw [← hE_u]
    have hdisj : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      simp only [A1, A2, Finset.mem_filter] at ha1 ha2; omega
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_).symm
    simp only [Finset.mem_union, A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have ha0 : a.val % 3 = 0 := by omega
    rw [hu0 a ha0, zero_pow (by decide)]
  have hE2_eq : ∑ a ∈ A2, (u a) ^ 2 = E / (1 + r ^ 2) := by
    have hpos : 0 < 1 + r ^ 2 := by positivity
    rw [eq_div_iff hpos.ne']; linarith [hE_split, hE1_eq]
  -- Exact autocorrelation bounds via 3-line weighted AM-GM (ZERO sqrt!):
  have hadd_mod3 : ∀ (a s : ZMod (3 ^ (m + 1))), (a + s).val % 3 = (a.val + s.val) % 3 := by
    intro a s
    have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    have hc : a + s = ((a.val + s.val : ℕ) : ZMod (3 ^ (m + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
  have hcorr0 : ∀ s : ZMod (3 ^ (m + 1)), ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + s) ≤ E := by
    intro s
    have hpt : ∀ a : ZMod (3 ^ (m + 1)), 2 * (u a * u (a + s)) ≤ (u a) ^ 2 + (u (a + s)) ^ 2 :=
      fun a => by nlinarith [sq_nonneg (u a - u (a + s))]
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt a
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hsh : ∑ a : ZMod (3 ^ (m + 1)), (u (a + s)) ^ 2 = ∑ a : ZMod (3 ^ (m + 1)), (u a) ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight s) _ _ fun _ => rfl
    rw [hsh, hE_u] at hsum; linarith
  have hcorr1 : ∀ s : ZMod (3 ^ (m + 1)), s.val % 3 = 1 →
      ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + s) ≤ (r / (1 + r ^ 2)) * E := by
    intro s hs
    have hsupp : ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + s) = ∑ a ∈ A1, u a * u (a + s) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_).symm
      simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      by_cases ha0 : a.val % 3 = 0
      · rw [hu0 a ha0, zero_mul]
      · have has0 : (a + s).val % 3 = 0 := by rw [hadd_mod3]; omega
        rw [hu0 (a + s) has0, mul_zero]
    rw [hsupp]
    have hpt : ∀ a ∈ A1, 2 * r * (u a * u (a + s)) ≤ (u a) ^ 2 + r ^ 2 * (u (a + s)) ^ 2 :=
      fun a _ => by nlinarith [sq_nonneg (u a - r * u (a + s))]
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hbij : ∑ a ∈ A1, (u (a + s)) ^ 2 = ∑ b ∈ A2, (u b) ^ 2 := by
      refine Finset.sum_bij (fun a _ => a + s) ?_ ?_ ?_ ?_
      · intro a ha; simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [hadd_mod3]; omega
      · intro a₁ _ a₂ _ h; exact add_right_cancel h
      · intro b hb; simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨b - s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
        have h := hadd_mod3 (b - s) s; rw [sub_add_cancel] at h; omega
      · intro _ _; rfl
    rw [hbij, hE1_eq] at hsum
    have hle : ∑ a ∈ A1, u a * u (a + s) ≤ r * ∑ b ∈ A2, (u b) ^ 2 := by nlinarith
    rw [hE2_eq] at hle; linarith [show r * (E / (1 + r ^ 2)) = (r / (1 + r ^ 2)) * E by ring]
  have hcorr2 : ∀ s : ZMod (3 ^ (m + 1)), s.val % 3 = 2 →
      ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + s) ≤ (r / (1 + r ^ 2)) * E := by
    intro s hs
    have hsupp : ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + s) = ∑ a ∈ A2, u a * u (a + s) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_).symm
      simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      by_cases ha0 : a.val % 3 = 0
      · rw [hu0 a ha0, zero_mul]
      · have has0 : (a + s).val % 3 = 0 := by rw [hadd_mod3]; omega
        rw [hu0 (a + s) has0, mul_zero]
    rw [hsupp]
    have hpt : ∀ a ∈ A2, 2 * r * (u a * u (a + s)) ≤ r ^ 2 * (u a) ^ 2 + (u (a + s)) ^ 2 :=
      fun a _ => by nlinarith [sq_nonneg (r * u a - u (a + s))]
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hbij : ∑ a ∈ A2, (u (a + s)) ^ 2 = ∑ b ∈ A1, (u b) ^ 2 := by
      refine Finset.sum_bij (fun a _ => a + s) ?_ ?_ ?_ ?_
      · intro a ha; simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [hadd_mod3]; omega
      · intro a₁ _ a₂ _ h; exact add_right_cancel h
      · intro b hb; simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨b - s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
        have h := hadd_mod3 (b - s) s; rw [sub_add_cancel] at h; omega
      · intro _ _; rfl
    rw [hbij, hE1_eq] at hsum
    have hle : ∑ a ∈ A2, u a * u (a + s) ≤ r * ∑ b ∈ A2, (u b) ^ 2 := by nlinarith
    rw [hE2_eq] at hle; linarith [show r * (E / (1 + r ^ 2)) = (r / (1 + r ^ 2)) * E by ring]
  -- Plug into markovOpP_l2_autocorr_exact and group range (3^(m+1)) = 3 * 3^m into triples!
  have hex := markovOpP_l2_autocorr_exact hp0 hp1 (m + 1) μ
  have hden_pos : 0 < 1 - r ^ (2 * 3 ^ (m + 1)) := by
    have : r ^ (2 * 3 ^ (m + 1)) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
    linarith
  have hsum_triples : ∀ (N : ℕ) (f : ℕ → ℝ),
      ∑ k ∈ Finset.range (3 * N), f k = ∑ q ∈ Finset.range N, (f (3 * q) + f (3 * q + 1) + f (3 * q + 2)) := by
    intro N f
    induction N with
    | zero => simp
    | succ N ih =>
        rw [show 3 * (N + 1) = (3 * N + 2) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
  have hsum_ub :
      ∑ k ∈ Finset.range (3 ^ (m + 1)),
          r ^ (2 * k + 1) * ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + ((k + 1 : ℕ) : ZMod (3 ^ (m + 1)))) ≤
        ((r ^ 2 + r ^ 5) * (1 - r ^ (2 * 3 ^ (m + 1))) / (1 - r ^ 6)) * E := by
    have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have hrew_sum :
        ∑ k ∈ Finset.range (3 ^ (m + 1)),
            r ^ (2 * k + 1) * ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + ((k + 1 : ℕ) : ZMod (3 ^ (m + 1)))) =
        ∑ k ∈ Finset.range (3 * 3 ^ m),
            r ^ (2 * k + 1) * ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + ((k + 1 : ℕ) : ZMod (3 ^ (m + 1)))) := by
      rw [show Finset.range (3 ^ (m + 1)) = Finset.range (3 * 3 ^ m) from congrArg Finset.range h3p]
    rw [hrew_sum, hsum_triples]
    have hmod_nat : ∀ k : ℕ, (((k + 1 : ℕ) : ZMod (3 ^ (m + 1))).val) % 3 = (k + 1) % 3 := by
      intro k
      have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
    have htriple_le : ∀ q ∈ Finset.range (3 ^ m),
        r ^ (2 * (3 * q) + 1) * ∑ a, u a * u (a + ((3 * q + 1 : ℕ) : ZMod (3 ^ (m + 1)))) +
        r ^ (2 * (3 * q + 1) + 1) * ∑ a, u a * u (a + ((3 * q + 1 + 1 : ℕ) : ZMod (3 ^ (m + 1)))) +
        r ^ (2 * (3 * q + 2) + 1) * ∑ a, u a * u (a + ((3 * q + 2 + 1 : ℕ) : ZMod (3 ^ (m + 1)))) ≤
          ((r ^ 6) ^ q * (r ^ 2 + r ^ 5)) * E := by
      intro q _
      have b0 := hcorr1 ((3 * q + 1 : ℕ) : ZMod (3 ^ (m + 1))) (by rw [hmod_nat (3 * q)]; omega)
      have b1 := hcorr2 ((3 * q + 1 + 1 : ℕ) : ZMod (3 ^ (m + 1))) (by rw [hmod_nat (3 * q + 1)]; omega)
      have b2 := hcorr0 ((3 * q + 2 + 1 : ℕ) : ZMod (3 ^ (m + 1)))
      have m0 := mul_le_mul_of_nonneg_left b0 (pow_nonneg hr0.le (2 * (3 * q) + 1))
      have m1 := mul_le_mul_of_nonneg_left b1 (pow_nonneg hr0.le (2 * (3 * q + 1) + 1))
      have m2 := mul_le_mul_of_nonneg_left b2 (pow_nonneg hr0.le (2 * (3 * q + 2) + 1))
      have hpow0 : r ^ (2 * (3 * q) + 1) = (r ^ 6) ^ q * r := by rw [← pow_mul, pow_succ]; ring
      have hpow1 : r ^ (2 * (3 * q + 1) + 1) = (r ^ 6) ^ q * r ^ 3 := by
        rw [show 2 * (3 * q + 1) + 1 = 6 * q + 3 by omega, pow_add, pow_mul]
      have hpow2 : r ^ (2 * (3 * q + 2) + 1) = (r ^ 6) ^ q * r ^ 5 := by
        rw [show 2 * (3 * q + 2) + 1 = 6 * q + 5 by omega, pow_add, pow_mul]
      have h1r2_ne : 1 + r ^ 2 ≠ 0 := by positivity
      have hcomb :
          r ^ (2 * (3 * q) + 1) * ((r / (1 + r ^ 2)) * E) +
          r ^ (2 * (3 * q + 1) + 1) * ((r / (1 + r ^ 2)) * E) +
          r ^ (2 * (3 * q + 2) + 1) * E = ((r ^ 6) ^ q * (r ^ 2 + r ^ 5)) * E := by
        rw [hpow0, hpow1, hpow2]; field_simp [h1r2_ne]
      linarith
    refine (Finset.sum_le_sum htriple_le).trans_eq ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hr6_ne : r ^ 6 ≠ 1 := by
      have : r ^ 6 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
      linarith
    rw [geom_sum_eq hr6_ne, ← pow_mul, show 6 * 3 ^ m = 2 * 3 ^ (m + 1) by rw [h3p]; ring]
    have h1r6_ne : 1 - r ^ 6 ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by decide : 6 ≠ 0)]
    have hr61_ne : r ^ 6 - 1 ≠ 0 := sub_ne_zero.mpr hr6_ne
    congr 1; field_simp [h1r6_ne, hr61_ne]; ring
  -- Combine with hex and cancel (1 - r^(2·3^(m+1))) and (1 + r^3) and (1 - r^2) cleanly!
  have hcoeff_nn : 0 ≤ (6 * p * r / ((2 - p) * (1 - r ^ (2 * 3 ^ (m + 1))))) * ((3 ^ (m + 1) : ℕ) : ℝ) := by
    positivity
  have hmul_ub := mul_le_mul_of_nonneg_left hsum_ub hcoeff_nn
  have halg :
      apCriticalityLambda 3 p +
        (6 * p * r / ((2 - p) * (1 - r ^ (2 * 3 ^ (m + 1))))) *
          ((r ^ 2 + r ^ 5) * (1 - r ^ (2 * 3 ^ (m + 1))) / (1 - r ^ 6)) =
      sharpMod3Factor p := by
    unfold apCriticalityLambda sharpMod3Factor
    have h1r6_ne : 1 - r ^ 6 ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by decide : 6 ≠ 0)]
    have h1r2_ne : 1 + r + r ^ 2 ≠ 0 := by positivity
    have hp_eq : p = 1 - r := by dsimp only [r]; ring
    change 3 * p / (2 - p) + (6 * p * r / ((2 - p) * (1 - r ^ (2 * 3 ^ (m + 1))))) *
      ((r ^ 2 + r ^ 5) * (1 - r ^ (2 * 3 ^ (m + 1))) / (1 - r ^ 6)) =
      3 * (1 - r + r ^ 2) / (1 + r + r ^ 2)
    field_simp [h2p_pos.ne', hden_pos.ne', h1r6_ne, h1r2_ne]
    rw [hp_eq]; ring
  have hrhs_eq :
      apCriticalityLambda 3 p * (((3 ^ (m + 1) : ℕ) : ℝ) * E) +
        (6 * p * r / ((2 - p) * (1 - r ^ (2 * 3 ^ (m + 1))))) * ((3 ^ (m + 1) : ℕ) : ℝ) *
          (((r ^ 2 + r ^ 5) * (1 - r ^ (2 * 3 ^ (m + 1))) / (1 - r ^ 6)) * E) =
      sharpMod3Factor p * (((3 ^ (m + 1) : ℕ) : ℝ) * E) := by
    rw [← halg]; ring
  change ((3 ^ (m + 2) : ℕ) : ℝ) * ∑ x, (markovOpP p (m + 1) μ x) ^ 2 ≤
    sharpMod3Factor p * (((3 ^ (m + 1) : ℕ) : ℝ) * E)
  dsimp only [r] at hmul_ub hrhs_eq
  linarith [hex, hmul_ub, hrhs_eq]

/-- **UNCONDITIONAL SHARP `9/7` SHELL `L^2` BOUND (`[IX1B]` — ALL `p ∈ (0, 1)`, ALL `m ≥ 1`, & CRITICAL `p = 1/2`!)**:
1. For EVERY `p ∈ (0, 1)` and EVERY `m ≥ 1`:
   `shellL2P p (m + 1) ≤ sharpMod3Factor p * shellL2P p m`!
2. At **CRITICAL COLLATZ `p = 1 / 2`**, for EVERY `n : ℕ`:
   **`shellL2 (n + 1) ≤ (9 / 7) * shellL2 n`**! -/
theorem shellL2P_sharp_mod3_upper_bound_and_critical_nine_sevenths :
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ m : ℕ, 1 ≤ m →
      shellL2P p (m + 1) ≤ sharpMod3Factor p * shellL2P p m) ∧
    (∀ n : ℕ, shellL2 (n + 1) ≤ (9 / 7 : ℝ) * shellL2 n) := by
  have hall : ∀ {p : ℝ}, 0 < p → p < 1 → ∀ m : ℕ, 1 ≤ m →
      shellL2P p (m + 1) ≤ sharpMod3Factor p * shellL2P p m := by
    intro p hp0 hp1 m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    let δ1 := fiberOsc (k + 1) (syrMeasureP p (k + 2))
    let δ2 := fiberOsc (k + 2) (syrMeasureP p (k + 3))
    have hδ_eval : ∀ (j : ℕ) (z : ZMod (3 ^ (j + 1))),
        fiberOsc j (syrMeasureP p (j + 1)) z =
          syrMeasureP p (j + 1) z - (1 / 3 : ℝ) * syrMeasureP p j ((z.val % 3 ^ j : ℕ) : ZMod (3 ^ j)) := by
      intro j z; unfold fiberOsc
      have hlt : z.val % 3 ^ j < 3 ^ j := Nat.mod_lt _ (by positivity)
      have hval : ((z.val % 3 ^ j : ℕ) : ZMod (3 ^ j)).val = z.val % 3 ^ j := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hm' := syrMeasureP_marginal hp0 hp1 j ((z.val % 3 ^ j : ℕ) : ZMod (3 ^ j))
      rw [hval] at hm'; rw [hm']
    -- 1. Show markovOpP p (k + 2) δ1 = δ2!
    have hδ_step : markovOpP p (k + 2) δ1 = δ2 := by
      refine (markovOpP_unique hp0 hp1 (k + 2) δ1 δ2 fun x => ?_).symm
      dsimp only [δ2, δ1]
      rw [hδ_eval (k + 2) x, hδ_eval (k + 2) (2 * x)]
      have hs2 := syrMeasureP_step_eq hp0 hp1 (k + 2) x
      let x0 : ZMod (3 ^ (k + 2)) := ((x.val % 3 ^ (k + 2) : ℕ) : ZMod (3 ^ (k + 2)))
      have hs1 := syrMeasureP_step_eq hp0 hp1 (k + 1) x0
      have h3dvd : 3 ^ (k + 2) ∣ 3 ^ (k + 3) := by rw [pow_succ]; exact dvd_mul_right _ 3
      have h2x0 : ((2 * x).val % 3 ^ (k + 2) : ℕ) = (2 * x0).val := by
        have hc1 : (2 : ZMod (3 ^ (k + 3))) * x = ((2 * x.val : ℕ) : ZMod (3 ^ (k + 3))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        have hc2 : (2 : ZMod (3 ^ (k + 2))) * x0 = ((2 * (x.val % 3 ^ (k + 2)) : ℕ) : ZMod (3 ^ (k + 2))) := by
          dsimp only [x0]; push_cast; rfl
        rw [hc1, hc2, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd,
          Nat.mul_mod, Nat.mul_mod 2 (x.val % 3 ^ (k + 2)), Nat.mod_mod]
      have h2x0_z : (((2 * x).val % 3 ^ (k + 2) : ℕ) : ZMod (3 ^ (k + 2))) = 2 * x0 := by
        rw [h2x0, ZMod.natCast_zmod_val]
      rw [h2x0_z]
      have hmod3_same : ((2 : ZMod (3 ^ (k + 3))) * x).val % 3 = ((2 : ZMod (3 ^ (k + 2))) * x0).val % 3 := by
        have h3d : 3 ∣ 3 ^ (k + 2) := by rw [pow_succ']; exact dvd_mul_right 3 _
        rw [← h2x0, Nat.mod_mod_of_dvd _ h3d]
      rw [← hmod3_same] at hs1
      split_ifs at hs1 hs2 ⊢ with hc
      · rw [hδ_eval (k + 1)]
        have hdiv_same : ((((2 : ZMod (3 ^ (k + 3))) * x).val / 3 : ℕ) : ZMod (3 ^ (k + 2))).val % 3 ^ (k + 1) =
            ((2 : ZMod (3 ^ (k + 2))) * x0).val / 3 := by
          have hlt : ((2 : ZMod (3 ^ (k + 3))) * x).val / 3 < 3 ^ (k + 2) := by
            have h := ((2 : ZMod (3 ^ (k + 3))) * x).val_lt
            have h3p : 3 ^ (k + 3) = 3 * 3 ^ (k + 2) := pow_succ' 3 (k + 2); omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ← h2x0]
          have haux : ∀ n : ℕ, (n / 3) % 3 ^ (k + 1) = (n % 3 ^ (k + 2)) / 3 := by
            intro n; rw [pow_succ 3 (k + 1), Nat.mod_mul_left_div_self]
          exact haux ((2 : ZMod (3 ^ (k + 3))) * x).val
        rw [hdiv_same]; linarith
      · linarith
    -- 2. Verify δ1 satisfies the exact mod-3 (0, r, 1) laws (both k + 2 ≥ 2 and k + 1 ≥ 1)!
    have hδ1_0 : ∀ y : ZMod (3 ^ (k + 2)), y.val % 3 = 0 → δ1 y = 0 := by
      intro y hy
      dsimp only [δ1]; rw [hδ_eval (k + 1) y, syrMeasureP_mod3_zero_eq_zero p (k + 1) y hy]
      have hlt : y.val % 3 ^ (k + 1) < 3 ^ (k + 1) := Nat.mod_lt _ (by positivity)
      have h3dvd : 3 ∣ 3 ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
      have hmod0 : ((y.val % 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1))).val % 3 = 0 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_mod_of_dvd _ h3dvd, hy]
      rw [syrMeasureP_mod3_zero_eq_zero p k _ hmod0]; ring
    have hδ1_1 : ∀ y : ZMod (3 ^ (k + 2)), y.val % 3 = 1 → δ1 y = (1 - p) * δ1 (2 * y) := by
      intro y hy
      dsimp only [δ1]; rw [hδ_eval (k + 1) y, hδ_eval (k + 1) (2 * y)]
      let y0 : ZMod (3 ^ (k + 1)) := ((y.val % 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1)))
      have hlt : y.val % 3 ^ (k + 1) < 3 ^ (k + 1) := Nat.mod_lt _ (by positivity)
      have h3dvd : 3 ∣ 3 ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
      have h3p_dvd : 3 ^ (k + 1) ∣ 3 ^ (k + 2) := by rw [pow_succ]; exact dvd_mul_right _ 3
      have hy0_mod : y0.val % 3 = 1 := by
        dsimp only [y0]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_mod_of_dvd _ h3dvd, hy]
      have h2y0 : (((2 * y).val % 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1))) = 2 * y0 := by
        have hc1 : (2 : ZMod (3 ^ (k + 2))) * y = ((2 * y.val : ℕ) : ZMod (3 ^ (k + 2))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        have hc2 : (2 : ZMod (3 ^ (k + 1))) * y0 = ((2 * (y.val % 3 ^ (k + 1)) : ℕ) : ZMod (3 ^ (k + 1))) := by
          dsimp only [y0]; push_cast; rfl
        apply ZMod.val_injective
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity)),
          hc1, hc2, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3p_dvd,
          Nat.mul_mod, Nat.mul_mod 2 (y.val % 3 ^ (k + 1)), Nat.mod_mod]
      rw [h2y0, syrMeasureP_mod3_one_eq_mul_two hp0 hp1 (k + 1) y hy,
        syrMeasureP_mod3_one_eq_mul_two hp0 hp1 k y0 hy0_mod]
      ring
    -- 3. Apply markovOpP_sharp_mod3_l2_upper_bound to δ1 and equate both sides to shellL2P!
    have hbd := markovOpP_sharp_mod3_l2_upper_bound hp0 hp1 (k + 1) δ1 hδ1_0 hδ1_1
    rw [hδ_step] at hbd
    have h1 := fiberOsc_l2_eq_shell_diff (k + 1) (syrMeasureP p (k + 1)) (syrMeasureP p (k + 2))
      (syrMeasureP_marginal hp0 hp1 (k + 1))
    have h2 := fiberOsc_l2_eq_shell_diff (k + 2) (syrMeasureP p (k + 2)) (syrMeasureP p (k + 3))
      (syrMeasureP_marginal hp0 hp1 (k + 2))
    change ((3 ^ (k + 3) : ℕ) : ℝ) * ∑ x, (fiberOsc (k + 2) (syrMeasureP p (k + 3)) x) ^ 2 ≤
      sharpMod3Factor p * (((3 ^ (k + 2) : ℕ) : ℝ) * ∑ y, (fiberOsc (k + 1) (syrMeasureP p (k + 2)) y) ^ 2) at hbd
    rw [h2, h1] at hbd
    unfold shellL2P syrL2P
    exact hbd
  refine ⟨hall, fun n => ?_⟩
  have h := hall (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (n + 1) (by omega)
  rw [sharpMod3Factor_half, shellL2P_half_eq_shellL2 (n + 1), shellL2P_half_eq_shellL2 n] at h
  exact h

-- ============================================================================
-- §3. EXACT SHARPNESS ON THE `T_4`-ORBIT DENSITY & `1`-STEP POSITIVE-CONE
--     LASOTA–YORKE IMPOSSIBILITY (`∀ p ∈ (0, 1)`)
-- ============================================================================

/-- Multiplicative-log profile supported on `3 * K` consecutive steps of the `T_4`-orbit,
normalized to sum to `1` and respecting the exact `(0, 1 - p, 1)` mod-`3` weights. -/
noncomputable def tFourOrbitLogVec (p : ℝ) (m K : ℕ) (a : ZMod (3 ^ (m + 1))) : ℝ :=
  if a.val < 3 * K then
    if a.val % 3 = 1 then (1 - p) / ((K : ℝ) * (2 - p))
    else if a.val % 3 = 2 then 1 / ((K : ℝ) * (2 - p))
    else 0
  else 0

/-- Normalized `T_4`-orbit probability density on `ZMod (3^(m+1))` obtained by pushing forward
`tFourOrbitLogVec p m K` along `a ↦ (4^a mod 3^(m+2)) / 3`. -/
noncomputable def tFourOrbitMeasure (p : ℝ) (m K : ℕ) (x : ZMod (3 ^ (m + 1))) : ℝ :=
  tFourOrbitLogVec p m K ((Equiv.ofBijective _ (fourPowMod_bijective_div3 (m + 1))).symm x)

private theorem multLogVec_tFourOrbitMeasure (p : ℝ) (m K : ℕ) :
    multLogVec (m + 1) (tFourOrbitMeasure p m K) = tFourOrbitLogVec p m K := by
  funext a
  unfold multLogVec tFourOrbitMeasure
  let eLog := Equiv.ofBijective _ (fourPowMod_bijective_div3 (m + 1))
  exact congrArg (tFourOrbitLogVec p m K) (eLog.symm_apply_apply a)

private theorem sum_range_triples (N : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (3 * N), f k =
      ∑ q ∈ Finset.range N, (f (3 * q) + f (3 * q + 1) + f (3 * q + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [show 3 * (N + 1) = (3 * N + 2) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

theorem tFourOrbitMeasure_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m K : ℕ)
    (x : ZMod (3 ^ (m + 1))) : 0 ≤ tFourOrbitMeasure p m K x := by
  unfold tFourOrbitMeasure tFourOrbitLogVec
  have hr0 : 0 < 1 - p := by linarith
  have h2p : 0 < 2 - p := by linarith
  split_ifs <;> positivity

theorem tFourOrbitMeasure_sum_and_l2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m K : ℕ)
    (hK1 : 1 ≤ K) (hKbd : 3 * K ≤ 3 ^ (m + 1)) :
    (∑ x : ZMod (3 ^ (m + 1)), tFourOrbitMeasure p m K x = 1) ∧
    (∑ x : ZMod (3 ^ (m + 1)), (tFourOrbitMeasure p m K x) ^ 2 =
      (1 + (1 - p) ^ 2) / ((K : ℝ) * (2 - p) ^ 2)) := by
  let eLog := Equiv.ofBijective _ (fourPowMod_bijective_div3 (m + 1))
  have hsum_zmod_to_range : ∀ (g : ℝ → ℝ), g 0 = 0 →
      ∑ x : ZMod (3 ^ (m + 1)), g (tFourOrbitMeasure p m K x) =
        ∑ n ∈ Finset.range (3 * K), g (tFourOrbitLogVec p m K (n : ZMod (3 ^ (m + 1)))) := by
    intro g hg0
    have h1 : ∑ x : ZMod (3 ^ (m + 1)), g (tFourOrbitMeasure p m K x) =
        ∑ a : ZMod (3 ^ (m + 1)), g (tFourOrbitLogVec p m K a) := by
      refine (Fintype.sum_equiv eLog _ _ fun a => ?_).symm
      unfold tFourOrbitMeasure; dsimp only [eLog]
      rw [(Equiv.ofBijective _ (fourPowMod_bijective_div3 (m + 1))).symm_apply_apply]
    rw [h1]
    have h2 : ∑ a : ZMod (3 ^ (m + 1)), g (tFourOrbitLogVec p m K a) =
        ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun a => a.val < 3 * K),
          g (tFourOrbitLogVec p m K a) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      unfold tFourOrbitLogVec; simp only [ha, ↓reduceIte, hg0]
    rw [h2]
    refine (Finset.sum_bij (fun (n : ℕ) _ => (n : ZMod (3 ^ (m + 1)))) ?_ ?_ ?_ ?_).symm
    · intro n hn
      simp only [Finset.mem_range] at hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hn hKbd)]; exact hn
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_range] at hn₁ hn₂
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hn₁ hKbd),
        Nat.mod_eq_of_lt (lt_of_lt_of_le hn₂ hKbd)] at hv
      exact hv
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ⟨a.val, Finset.mem_range.mpr ha, ZMod.natCast_zmod_val a⟩
    · intro _ _; rfl
  have hval_eval : ∀ n : ℕ, n < 3 * K →
      tFourOrbitLogVec p m K (n : ZMod (3 ^ (m + 1))) =
        if n % 3 = 1 then (1 - p) / ((K : ℝ) * (2 - p))
        else if n % 3 = 2 then 1 / ((K : ℝ) * (2 - p))
        else 0 := by
    intro n hn
    unfold tFourOrbitLogVec
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hn hKbd)]
    simp only [hn, ↓reduceIte]
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have h2p : 0 < 2 - p := by linarith
  constructor
  · rw [hsum_zmod_to_range (fun t => t) rfl, sum_range_triples]
    have htri : ∀ q ∈ Finset.range K,
        tFourOrbitLogVec p m K ((3 * q : ℕ) : ZMod (3 ^ (m + 1))) +
        tFourOrbitLogVec p m K ((3 * q + 1 : ℕ) : ZMod (3 ^ (m + 1))) +
        tFourOrbitLogVec p m K ((3 * q + 2 : ℕ) : ZMod (3 ^ (m + 1))) = 1 / (K : ℝ) := by
      intro q hq
      simp only [Finset.mem_range] at hq
      rw [hval_eval (3 * q) (by omega), hval_eval (3 * q + 1) (by omega), hval_eval (3 * q + 2) (by omega)]
      have h0 : (3 * q) % 3 = 0 := by omega
      have h1 : (3 * q + 1) % 3 = 1 := by omega
      have h2 : (3 * q + 2) % 3 = 2 := by omega
      rw [h0, h1, h2]
      split_ifs <;> first | contradiction | omega | (field_simp [hKpos.ne', h2p.ne']; ring)
    rw [Finset.sum_congr rfl htri, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hKpos.ne']
  · rw [hsum_zmod_to_range (fun t => t ^ 2) (by norm_num), sum_range_triples]
    have htri : ∀ q ∈ Finset.range K,
        (tFourOrbitLogVec p m K ((3 * q : ℕ) : ZMod (3 ^ (m + 1)))) ^ 2 +
        (tFourOrbitLogVec p m K ((3 * q + 1 : ℕ) : ZMod (3 ^ (m + 1)))) ^ 2 +
        (tFourOrbitLogVec p m K ((3 * q + 2 : ℕ) : ZMod (3 ^ (m + 1)))) ^ 2 =
          (1 + (1 - p) ^ 2) / ((K : ℝ) ^ 2 * (2 - p) ^ 2) := by
      intro q hq
      simp only [Finset.mem_range] at hq
      rw [hval_eval (3 * q) (by omega), hval_eval (3 * q + 1) (by omega), hval_eval (3 * q + 2) (by omega)]
      have h0 : (3 * q) % 3 = 0 := by omega
      have h1 : (3 * q + 1) % 3 = 1 := by omega
      have h2 : (3 * q + 2) % 3 = 2 := by omega
      rw [h0, h1, h2]
      split_ifs <;> first | contradiction | omega | (field_simp [hKpos.ne', h2p.ne']; ring)
    rw [Finset.sum_congr rfl htri, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hKpos.ne', h2p.ne']

/-- **EXACT QUANTITATIVE SHARPNESS LOWER BOUND ON `tFourOrbitMeasure p m K`**:
For EVERY `p ∈ (0, 1)`, EVERY `Q ≤ K` (`1 ≤ K`, `3 * K ≤ 3^(m+1)`):
`3^(m+2) ∑ (markovOpP p (m+1) (tFourOrbitMeasure p m K))^2`
`≥ (sharpMod3Factor p - A(p) * ((Q : ℝ) / K + (1 - p)^(6 * Q))) · (3^(m+1) ∑ (tFourOrbitMeasure p m K)^2)`! -/
theorem tFourOrbitMeasure_saturates_sharp_mod3_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m K Q : ℕ) (hK1 : 1 ≤ K) (hQK : Q ≤ K) (hKbd : 3 * K ≤ 3 ^ (m + 1)) :
    let r := 1 - p
    let A := 6 * p * r * (r ^ 2 + r ^ 5) / ((2 - p) * (1 - r ^ 6))
    (sharpMod3Factor p - A * ((Q : ℝ) / (K : ℝ) + r ^ (6 * Q))) *
      (((3 ^ (m + 1) : ℕ) : ℝ) * ∑ y : ZMod (3 ^ (m + 1)), (tFourOrbitMeasure p m K y) ^ 2) ≤
    ((3 ^ (m + 2) : ℕ) : ℝ) *
      ∑ x : ZMod (3 ^ (m + 2)), (markovOpP p (m + 1) (tFourOrbitMeasure p m K) x) ^ 2 := by
  dsimp only
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h2p_pos : 0 < 2 - p := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have h1r6_pos : 0 < 1 - r ^ 6 := by linarith [pow_lt_one₀ hr0.le hr1 (by decide : 6 ≠ 0)]
  have hden_pos : 0 < 1 - r ^ (2 * 3 ^ (m + 1)) := by
    linarith [pow_lt_one₀ hr0.le hr1 (by positivity : 2 * 3 ^ (m + 1) ≠ 0)]
  have hden_le1 : 1 - r ^ (2 * 3 ^ (m + 1)) ≤ 1 := by linarith [pow_nonneg hr0.le (2 * 3 ^ (m + 1))]
  let μ := tFourOrbitMeasure p m K
  let u := tFourOrbitLogVec p m K
  let E : ℝ := ∑ y : ZMod (3 ^ (m + 1)), (μ y) ^ 2
  have hE_eq : E = (1 + r ^ 2) / ((K : ℝ) * (2 - p) ^ 2) :=
    (tFourOrbitMeasure_sum_and_l2 hp0 hp1 m K hK1 hKbd).2
  have hE_pos : 0 < E := by rw [hE_eq]; positivity
  have hu_nn : ∀ a : ZMod (3 ^ (m + 1)), 0 ≤ u a := by
    intro a; unfold u tFourOrbitLogVec; split_ifs <;> positivity
  have hu_eval : ∀ n : ℕ, n < 3 * K →
      u (n : ZMod (3 ^ (m + 1))) =
        if n % 3 = 1 then r / ((K : ℝ) * (2 - p))
        else if n % 3 = 2 then 1 / ((K : ℝ) * (2 - p))
        else 0 := by
    intro n hn; unfold u tFourOrbitLogVec
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hn hKbd)]
    simp only [hn, ↓reduceIte]; rfl
  have h1r2_ne : 1 + r ^ 2 ≠ 0 := by positivity
  -- Lower bound ⟨u, S_s u⟩ by summing over j < K - Q (completely inside [0, 3*K) with ZERO wrap-around!):
  have hcorr_lb_sub : ∀ (s : ℕ) (b : ℕ), s ≤ 3 * Q → b < 3 →
      ∑ j ∈ Finset.range (K - Q),
        u ((3 * j + b : ℕ) : ZMod (3 ^ (m + 1))) * u ((3 * j + b + s : ℕ) : ZMod (3 ^ (m + 1))) ≤
      ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + (s : ZMod (3 ^ (m + 1)))) := by
    intro s b hs hb
    let S_sub : Finset (ZMod (3 ^ (m + 1))) :=
      (Finset.range (K - Q)).image (fun j => ((3 * j + b : ℕ) : ZMod (3 ^ (m + 1))))
    have hinj : Set.InjOn (fun j => ((3 * j + b : ℕ) : ZMod (3 ^ (m + 1)))) (Finset.range (K - Q)) := by
      intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have hv := congrArg ZMod.val h
      have hlt1 : 3 * j₁ + b < 3 ^ (m + 1) := by omega
      have hlt2 : 3 * j₂ + b < 3 ^ (m + 1) := by omega
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      omega
    have hsum_img : ∑ a ∈ S_sub, u a * u (a + (s : ZMod (3 ^ (m + 1)))) =
        ∑ j ∈ Finset.range (K - Q),
          u ((3 * j + b : ℕ) : ZMod (3 ^ (m + 1))) * u ((3 * j + b + s : ℕ) : ZMod (3 ^ (m + 1))) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
    rw [← hsum_img]
    exact Finset.sum_le_univ_sum_of_nonneg fun a => mul_nonneg (hu_nn a) (hu_nn _)
  have hcorr_lb_1 : ∀ q : ℕ, q < Q →
      (((K - Q : ℕ) : ℝ) / (K : ℝ)) * (r / (1 + r ^ 2)) * E ≤
        ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + ((3 * q + 1 : ℕ) : ZMod (3 ^ (m + 1)))) := by
    intro q hq
    refine le_trans ?_ (hcorr_lb_sub (3 * q + 1) 1 (by omega) (by omega))
    have hterm : ∀ j ∈ Finset.range (K - Q),
        u ((3 * j + 1 : ℕ) : ZMod (3 ^ (m + 1))) * u ((3 * j + 1 + (3 * q + 1) : ℕ) : ZMod (3 ^ (m + 1))) =
          r / ((K : ℝ) ^ 2 * (2 - p) ^ 2) := by
      intro j hj; simp only [Finset.mem_range] at hj
      rw [hu_eval (3 * j + 1) (by omega), hu_eval (3 * j + 1 + (3 * q + 1)) (by omega)]
      have hm1 : (3 * j + 1) % 3 = 1 := by omega
      have hm2 : (3 * j + 1 + (3 * q + 1)) % 3 = 2 := by omega
      rw [hm1, hm2]; split_ifs <;> try omega
      field_simp [hKpos.ne', h2p_pos.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hE_eq]
    refine le_of_eq ?_
    field_simp [hKpos.ne', h2p_pos.ne', h1r2_ne]
  have hcorr_lb_2 : ∀ q : ℕ, q < Q →
      (((K - Q : ℕ) : ℝ) / (K : ℝ)) * (r / (1 + r ^ 2)) * E ≤
        ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + ((3 * q + 2 : ℕ) : ZMod (3 ^ (m + 1)))) := by
    intro q hq
    refine le_trans ?_ (hcorr_lb_sub (3 * q + 2) 2 (by omega) (by omega))
    have hterm : ∀ j ∈ Finset.range (K - Q),
        u ((3 * j + 2 : ℕ) : ZMod (3 ^ (m + 1))) * u ((3 * j + 2 + (3 * q + 2) : ℕ) : ZMod (3 ^ (m + 1))) =
          r / ((K : ℝ) ^ 2 * (2 - p) ^ 2) := by
      intro j hj; simp only [Finset.mem_range] at hj
      rw [hu_eval (3 * j + 2) (by omega), hu_eval (3 * j + 2 + (3 * q + 2)) (by omega)]
      have hm1 : (3 * j + 2) % 3 = 2 := by omega
      have hm2 : (3 * j + 2 + (3 * q + 2)) % 3 = 1 := by omega
      rw [hm1, hm2]; split_ifs <;> try omega
      field_simp [hKpos.ne', h2p_pos.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hE_eq]
    refine le_of_eq ?_
    field_simp [hKpos.ne', h2p_pos.ne', h1r2_ne]
  have hcorr_lb_3 : ∀ q : ℕ, q < Q →
      (((K - Q : ℕ) : ℝ) / (K : ℝ)) * E ≤
        ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + ((3 * q + 3 : ℕ) : ZMod (3 ^ (m + 1)))) := by
    intro q hq
    -- Disjoint union of b = 1 and b = 2 images inside ZMod (3^(m+1))!
    let S1 : Finset (ZMod (3 ^ (m + 1))) :=
      (Finset.range (K - Q)).image (fun j => ((3 * j + 1 : ℕ) : ZMod (3 ^ (m + 1))))
    let S2 : Finset (ZMod (3 ^ (m + 1))) :=
      (Finset.range (K - Q)).image (fun j => ((3 * j + 2 : ℕ) : ZMod (3 ^ (m + 1))))
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      simp only [S1, S2, Finset.mem_image, Finset.mem_range] at ha1 ha2
      obtain ⟨j₁, hj₁, rfl⟩ := ha1; obtain ⟨j₂, hj₂, h⟩ := ha2
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega : 3 * j₁ + 1 < 3 ^ (m + 1)),
        Nat.mod_eq_of_lt (by omega : 3 * j₂ + 2 < 3 ^ (m + 1))] at hv
      omega
    have hle_univ : ∑ a ∈ S1 ∪ S2, u a * u (a + ((3 * q + 3 : ℕ) : ZMod (3 ^ (m + 1)))) ≤
        ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + ((3 * q + 3 : ℕ) : ZMod (3 ^ (m + 1)))) :=
      Finset.sum_le_univ_sum_of_nonneg fun a => mul_nonneg (hu_nn a) (hu_nn _)
    rw [Finset.sum_union hdisj] at hle_univ
    refine le_trans ?_ hle_univ
    have hinj1 : Set.InjOn (fun j => ((3 * j + 1 : ℕ) : ZMod (3 ^ (m + 1)))) (Finset.range (K - Q)) := by
      intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega : 3 * j₁ + 1 < 3 ^ (m + 1)),
        Nat.mod_eq_of_lt (by omega : 3 * j₂ + 1 < 3 ^ (m + 1))] at hv; omega
    have hinj2 : Set.InjOn (fun j => ((3 * j + 2 : ℕ) : ZMod (3 ^ (m + 1)))) (Finset.range (K - Q)) := by
      intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega : 3 * j₁ + 2 < 3 ^ (m + 1)),
        Nat.mod_eq_of_lt (by omega : 3 * j₂ + 2 < 3 ^ (m + 1))] at hv; omega
    rw [Finset.sum_image hinj1, Finset.sum_image hinj2]
    have ht1 : ∀ j ∈ Finset.range (K - Q),
        u ((3 * j + 1 : ℕ) : ZMod (3 ^ (m + 1))) *
          u (((3 * j + 1 : ℕ) : ZMod (3 ^ (m + 1))) + ((3 * q + 3 : ℕ) : ZMod (3 ^ (m + 1)))) =
        r ^ 2 / ((K : ℝ) ^ 2 * (2 - p) ^ 2) := by
      intro j hj; simp only [Finset.mem_range] at hj
      have hc : ((3 * j + 1 : ℕ) : ZMod (3 ^ (m + 1))) + ((3 * q + 3 : ℕ) : ZMod (3 ^ (m + 1))) =
          ((3 * j + 1 + (3 * q + 3) : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
      rw [hc, hu_eval (3 * j + 1) (by omega), hu_eval (3 * j + 1 + (3 * q + 3)) (by omega)]
      have hm1 : (3 * j + 1) % 3 = 1 := by omega
      have hm2 : (3 * j + 1 + (3 * q + 3)) % 3 = 1 := by omega
      rw [hm1, hm2]; simp only [↓reduceIte]; field_simp [hKpos.ne', h2p_pos.ne']
    have ht2 : ∀ j ∈ Finset.range (K - Q),
        u ((3 * j + 2 : ℕ) : ZMod (3 ^ (m + 1))) *
          u (((3 * j + 2 : ℕ) : ZMod (3 ^ (m + 1))) + ((3 * q + 3 : ℕ) : ZMod (3 ^ (m + 1)))) =
        1 / ((K : ℝ) ^ 2 * (2 - p) ^ 2) := by
      intro j hj; simp only [Finset.mem_range] at hj
      have hc : ((3 * j + 2 : ℕ) : ZMod (3 ^ (m + 1))) + ((3 * q + 3 : ℕ) : ZMod (3 ^ (m + 1))) =
          ((3 * j + 2 + (3 * q + 3) : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
      rw [hc, hu_eval (3 * j + 2) (by omega), hu_eval (3 * j + 2 + (3 * q + 3)) (by omega)]
      have hm1 : (3 * j + 2) % 3 = 2 := by omega
      have hm2 : (3 * j + 2 + (3 * q + 3)) % 3 = 2 := by omega
      rw [hm1, hm2]; simp only [↓reduceIte, Nat.reduceEqDiff]; field_simp [hKpos.ne', h2p_pos.ne']
    rw [Finset.sum_congr rfl ht1, Finset.sum_congr rfl ht2, Finset.sum_const, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, hE_eq]
    refine le_of_eq ?_
    field_simp [hKpos.ne', h2p_pos.ne']; ring
  -- Restrict ∑_{k < 3^(m+1)} to ∑_{k < 3*Q} (all dropped terms are ≥ 0!) and sum geometric series:
  have hsum_lb :
      (((K - Q : ℕ) : ℝ) / (K : ℝ)) * (1 - r ^ (6 * Q)) * ((r ^ 2 + r ^ 5) / (1 - r ^ 6)) * E ≤
        ∑ k ∈ Finset.range (3 ^ (m + 1)),
          r ^ (2 * k + 1) * ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + ((k + 1 : ℕ) : ZMod (3 ^ (m + 1)))) := by
    have hsub : Finset.range (3 * Q) ⊆ Finset.range (3 ^ (m + 1)) :=
      Finset.range_mono (by omega)
    have hdrop : ∑ k ∈ Finset.range (3 * Q),
          r ^ (2 * k + 1) * ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + ((k + 1 : ℕ) : ZMod (3 ^ (m + 1)))) ≤
        ∑ k ∈ Finset.range (3 ^ (m + 1)),
          r ^ (2 * k + 1) * ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + ((k + 1 : ℕ) : ZMod (3 ^ (m + 1)))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
        mul_nonneg (pow_nonneg hr0.le _) (Finset.sum_nonneg fun a _ => mul_nonneg (hu_nn a) (hu_nn _))
    refine le_trans ?_ hdrop
    rw [sum_range_triples]
    have htri_lb : ∀ q ∈ Finset.range Q,
        (((K - Q : ℕ) : ℝ) / (K : ℝ)) * ((r ^ 6) ^ q * (r ^ 2 + r ^ 5)) * E ≤
          r ^ (2 * (3 * q) + 1) * ∑ a, u a * u (a + ((3 * q + 1 : ℕ) : ZMod (3 ^ (m + 1)))) +
          r ^ (2 * (3 * q + 1) + 1) * ∑ a, u a * u (a + ((3 * q + 1 + 1 : ℕ) : ZMod (3 ^ (m + 1)))) +
          r ^ (2 * (3 * q + 2) + 1) * ∑ a, u a * u (a + ((3 * q + 2 + 1 : ℕ) : ZMod (3 ^ (m + 1)))) := by
      intro q hq; simp only [Finset.mem_range] at hq
      have b0 := mul_le_mul_of_nonneg_left (hcorr_lb_1 q hq) (pow_nonneg hr0.le (2 * (3 * q) + 1))
      have b1 := mul_le_mul_of_nonneg_left (hcorr_lb_2 q hq) (pow_nonneg hr0.le (2 * (3 * q + 1) + 1))
      have b2 := mul_le_mul_of_nonneg_left (hcorr_lb_3 q hq) (pow_nonneg hr0.le (2 * (3 * q + 2) + 1))
      have hpow0 : r ^ (2 * (3 * q) + 1) = (r ^ 6) ^ q * r := by rw [← pow_mul, pow_succ]; ring
      have hpow1 : r ^ (2 * (3 * q + 1) + 1) = (r ^ 6) ^ q * r ^ 3 := by
        rw [show 2 * (3 * q + 1) + 1 = 6 * q + 3 by omega, pow_add, pow_mul]
      have hpow2 : r ^ (2 * (3 * q + 2) + 1) = (r ^ 6) ^ q * r ^ 5 := by
        rw [show 2 * (3 * q + 2) + 1 = 6 * q + 5 by omega, pow_add, pow_mul]
      have hcomb :
          r ^ (2 * (3 * q) + 1) * ((((K - Q : ℕ) : ℝ) / (K : ℝ)) * (r / (1 + r ^ 2)) * E) +
          r ^ (2 * (3 * q + 1) + 1) * ((((K - Q : ℕ) : ℝ) / (K : ℝ)) * (r / (1 + r ^ 2)) * E) +
          r ^ (2 * (3 * q + 2) + 1) * ((((K - Q : ℕ) : ℝ) / (K : ℝ)) * E) =
          (((K - Q : ℕ) : ℝ) / (K : ℝ)) * ((r ^ 6) ^ q * (r ^ 2 + r ^ 5)) * E := by
        rw [hpow0, hpow1, hpow2]; field_simp [h1r2_ne]
      linarith
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum htri_lb)
    have hr6_ne : r ^ 6 ≠ 1 := by linarith [pow_lt_one₀ hr0.le hr1 (by decide : 6 ≠ 0)]
    have hr61_ne : r ^ 6 - 1 ≠ 0 := sub_ne_zero.mpr hr6_ne
    have hpull : ∑ q ∈ Finset.range Q, (((K - Q : ℕ) : ℝ) / (K : ℝ)) * ((r ^ 6) ^ q * (r ^ 2 + r ^ 5)) * E =
        (((K - Q : ℕ) : ℝ) / (K : ℝ)) * (r ^ 2 + r ^ 5) * E * ∑ q ∈ Finset.range Q, (r ^ 6) ^ q := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    rw [hpull, geom_sum_eq hr6_ne, ← pow_mul]
    have h1r6_ne : 1 - r ^ 6 ≠ 0 := h1r6_pos.ne'
    field_simp [h1r6_ne, hr61_ne]; ring
  -- Combine with markovOpP_l2_autocorr_exact and 1 / (1 - r^(2·3^(m+1))) ≥ 1!
  have hex := markovOpP_l2_autocorr_exact hp0 hp1 (m + 1) μ
  rw [multLogVec_tFourOrbitMeasure] at hex
  have h1_le_inv : (6 * p * r / (2 - p)) * ((3 ^ (m + 1) : ℕ) : ℝ) ≤
      (6 * p * r / ((2 - p) * (1 - r ^ (2 * 3 ^ (m + 1))))) * ((3 ^ (m + 1) : ℕ) : ℝ) := by
    have hdiv : 6 * p * r / (2 - p) ≤ 6 * p * r / ((2 - p) * (1 - r ^ (2 * 3 ^ (m + 1)))) := by
      rw [div_le_div_iff₀ h2p_pos (mul_pos h2p_pos hden_pos)]
      have hnum_nn : 0 ≤ 6 * p * r := by positivity
      have hmul : (2 - p) * (1 - r ^ (2 * 3 ^ (m + 1))) ≤ 2 - p := by nlinarith
      exact mul_le_mul_of_nonneg_left hmul hnum_nn
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  have hsum_nn : 0 ≤ (((K - Q : ℕ) : ℝ) / (K : ℝ)) * (1 - r ^ (6 * Q)) * ((r ^ 2 + r ^ 5) / (1 - r ^ 6)) * E := by
    have h1r6Q : 0 ≤ 1 - r ^ (6 * Q) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 6 * Q)]
    positivity
  have hchain :
      (6 * p * r / (2 - p)) * ((3 ^ (m + 1) : ℕ) : ℝ) *
        ((((K - Q : ℕ) : ℝ) / (K : ℝ)) * (1 - r ^ (6 * Q)) * ((r ^ 2 + r ^ 5) / (1 - r ^ 6)) * E) ≤
      (6 * p * r / ((2 - p) * (1 - r ^ (2 * 3 ^ (m + 1))))) * ((3 ^ (m + 1) : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (3 ^ (m + 1)),
          r ^ (2 * k + 1) * ∑ a : ZMod (3 ^ (m + 1)), u a * u (a + ((k + 1 : ℕ) : ZMod (3 ^ (m + 1)))) := by
    calc (6 * p * r / (2 - p)) * ((3 ^ (m + 1) : ℕ) : ℝ) *
            ((((K - Q : ℕ) : ℝ) / (K : ℝ)) * (1 - r ^ (6 * Q)) * ((r ^ 2 + r ^ 5) / (1 - r ^ 6)) * E)
        ≤ (6 * p * r / ((2 - p) * (1 - r ^ (2 * 3 ^ (m + 1))))) * ((3 ^ (m + 1) : ℕ) : ℝ) *
            ((((K - Q : ℕ) : ℝ) / (K : ℝ)) * (1 - r ^ (6 * Q)) * ((r ^ 2 + r ^ 5) / (1 - r ^ 6)) * E) :=
          mul_le_mul_of_nonneg_right h1_le_inv hsum_nn
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_lb (by positivity)
  -- Compare ((K - Q)/K) * (1 - r^(6Q)) ≥ 1 - (Q/K + r^(6Q))!
  have ht_ge : 1 - ((Q : ℝ) / (K : ℝ) + r ^ (6 * Q)) ≤ (((K - Q : ℕ) : ℝ) / (K : ℝ)) * (1 - r ^ (6 * Q)) := by
    rw [Nat.cast_sub hQK]
    have hq_nn : 0 ≤ (Q : ℝ) / (K : ℝ) := by positivity
    have hrQ_nn : 0 ≤ r ^ (6 * Q) := pow_nonneg hr0.le _
    have hsplit : ((K : ℝ) - (Q : ℝ)) / (K : ℝ) = 1 - (Q : ℝ) / (K : ℝ) := by field_simp [hKpos.ne']
    rw [hsplit]
    nlinarith [mul_nonneg hq_nn hrQ_nn]
  have hA_eq : apCriticalityLambda 3 p +
      6 * p * r * (r ^ 2 + r ^ 5) / ((2 - p) * (1 - r ^ 6)) = sharpMod3Factor p := by
    unfold apCriticalityLambda sharpMod3Factor
    have h1r2p_ne : 1 + r + r ^ 2 ≠ 0 := by positivity
    have hp_eq : p = 1 - r := by dsimp only [r]; ring
    change 3 * p / (2 - p) + 6 * p * r * (r ^ 2 + r ^ 5) / ((2 - p) * (1 - r ^ 6)) =
      3 * (1 - r + r ^ 2) / (1 + r + r ^ 2)
    field_simp [h2p_pos.ne', h1r6_pos.ne', h1r2p_ne]
    rw [hp_eq]; ring
  have hA_pos : 0 < 6 * p * r * (r ^ 2 + r ^ 5) / ((2 - p) * (1 - r ^ 6)) := by positivity
  have h3E_pos : 0 < ((3 ^ (m + 1) : ℕ) : ℝ) * E := by positivity
  have hfinal_alg :
      (sharpMod3Factor p -
        (6 * p * r * (r ^ 2 + r ^ 5) / ((2 - p) * (1 - r ^ 6))) * ((Q : ℝ) / (K : ℝ) + r ^ (6 * Q))) *
        (((3 ^ (m + 1) : ℕ) : ℝ) * E) ≤
      apCriticalityLambda 3 p * (((3 ^ (m + 1) : ℕ) : ℝ) * E) +
        (6 * p * r / (2 - p)) * ((3 ^ (m + 1) : ℕ) : ℝ) *
          ((((K - Q : ℕ) : ℝ) / (K : ℝ)) * (1 - r ^ (6 * Q)) * ((r ^ 2 + r ^ 5) / (1 - r ^ 6)) * E) := by
    have hmul1 :
        (6 * p * r * (r ^ 2 + r ^ 5) / ((2 - p) * (1 - r ^ 6))) * (1 - ((Q : ℝ) / (K : ℝ) + r ^ (6 * Q))) ≤
        (6 * p * r * (r ^ 2 + r ^ 5) / ((2 - p) * (1 - r ^ 6))) *
          ((((K - Q : ℕ) : ℝ) / (K : ℝ)) * (1 - r ^ (6 * Q))) :=
      mul_le_mul_of_nonneg_left ht_ge hA_pos.le
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 h3E_pos.le
    have hrew1 :
        (sharpMod3Factor p -
          (6 * p * r * (r ^ 2 + r ^ 5) / ((2 - p) * (1 - r ^ 6))) * ((Q : ℝ) / (K : ℝ) + r ^ (6 * Q))) *
          (((3 ^ (m + 1) : ℕ) : ℝ) * E) =
        apCriticalityLambda 3 p * (((3 ^ (m + 1) : ℕ) : ℝ) * E) +
          (6 * p * r * (r ^ 2 + r ^ 5) / ((2 - p) * (1 - r ^ 6))) *
            (1 - ((Q : ℝ) / (K : ℝ) + r ^ (6 * Q))) * (((3 ^ (m + 1) : ℕ) : ℝ) * E) := by
      rw [← hA_eq]; ring
    have hrew2 :
        (6 * p * r / (2 - p)) * ((3 ^ (m + 1) : ℕ) : ℝ) *
          ((((K - Q : ℕ) : ℝ) / (K : ℝ)) * (1 - r ^ (6 * Q)) * ((r ^ 2 + r ^ 5) / (1 - r ^ 6)) * E) =
        (6 * p * r * (r ^ 2 + r ^ 5) / ((2 - p) * (1 - r ^ 6))) *
          ((((K - Q : ℕ) : ℝ) / (K : ℝ)) * (1 - r ^ (6 * Q))) * (((3 ^ (m + 1) : ℕ) : ℝ) * E) := by
      field_simp [h2p_pos.ne', h1r6_pos.ne']
    rw [hrew1, hrew2]; linarith
  dsimp only [r, μ, E] at hfinal_alg hchain hex
  linarith

/-- **COMPLETE `1`-STEP POSITIVE-CONE LASOTA–YORKE IMPOSSIBILITY FOR ALL `p ∈ (0, 1)` (`[IX1B]`)**:
For EVERY `p ∈ (0, 1)`, EVERY `θ < sharpMod3Factor p` (in particular EVERY `θ ≤ 1`, and at
critical `p = 1/2` EVERY `θ < 9/7`!), and EVERY additive constant `C : ℝ`, there exist `m : ℕ` and
a normalized probability density `μ : ZMod (3^(m+1)) → ℝ` (`∀ x, 0 ≤ μ x`, `∑ x, μ x = 1`) such that
`3^(m+2) ∑ (markovOpP p (m+1) μ)^2 > θ · (3^(m+1) ∑ μ^2) + C`! -/
theorem no_one_step_positive_cone_lasota_yorke_all_p {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {θ : ℝ} (hθ : θ < sharpMod3Factor p) (C : ℝ) :
    ∃ (m : ℕ) (μ : ZMod (3 ^ (m + 1)) → ℝ),
      (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x = 1) ∧
      θ * (((3 ^ (m + 1) : ℕ) : ℝ) * ∑ y, (μ y) ^ 2) + C <
        ((3 ^ (m + 2) : ℕ) : ℝ) * ∑ x, (markovOpP p (m + 1) μ x) ^ 2 := by
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h2p_pos : 0 < 2 - p := by linarith
  have h1r6_pos : 0 < 1 - r ^ 6 := by linarith [pow_lt_one₀ hr0.le hr1 (by decide : 6 ≠ 0)]
  let A : ℝ := 6 * p * r * (r ^ 2 + r ^ 5) / ((2 - p) * (1 - r ^ 6))
  have hA_pos : 0 < A := by positivity
  let gap : ℝ := (sharpMod3Factor p - θ) / 2
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  let δ : ℝ := gap / A
  have hδ_pos : 0 < δ := div_pos hgap_pos hA_pos
  -- 1. Pick Q with (r^6)^Q < δ / 2!
  have hr6_lt1 : r ^ 6 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
  obtain ⟨Q, hQ⟩ := exists_pow_lt_of_lt_one (half_pos hδ_pos) hr6_lt1
  have hr6Q : r ^ (6 * Q) < δ / 2 := by rw [pow_mul]; exact hQ
  -- 2. Pick K ≥ max (Q + 1) (ceil (2*Q/δ) + 1) so Q / K < δ / 2!
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (Q : ℝ) / δ)
  let K : ℕ := max (Q + 1) N
  have hK1 : 1 ≤ K := le_trans (Nat.succ_le_succ (Nat.zero_le Q)) (le_max_left _ _)
  have hQK : Q ≤ K := le_trans (Nat.le_succ Q) (le_max_left _ _)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hQK_lt : (Q : ℝ) / (K : ℝ) < δ / 2 := by
    have hKN : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right (Q + 1) N
    rw [div_lt_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 2)]
    have h1 := (div_lt_iff₀ hδ_pos).mp hN
    nlinarith
  have hfactor : θ + gap < sharpMod3Factor p - A * ((Q : ℝ) / (K : ℝ) + r ^ (6 * Q)) := by
    have hsum_lt : (Q : ℝ) / (K : ℝ) + r ^ (6 * Q) < δ := by linarith
    have hmul_lt : A * ((Q : ℝ) / (K : ℝ) + r ^ (6 * Q)) < A * δ :=
      mul_lt_mul_of_pos_left hsum_lt hA_pos
    have hAδ : A * δ = gap := mul_div_cancel₀ gap hA_pos.ne'
    dsimp only [gap] at hAδ ⊢; linarith
  -- 3. Pick m large enough that 3 * K ≤ 3^(m+1) AND gap * (3^(m+1) * (1 + r^2) / (K * (2 - p)^2)) > C!
  let c0 : ℝ := gap * ((1 + r ^ 2) / ((K : ℝ) * (2 - p) ^ 2))
  have hc0_pos : 0 < c0 := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (max (3 * (K : ℝ)) (C / c0))
  let m : ℕ := M
  have hm_lt_3pow : m < 3 ^ (m + 1) := by
    have : m < 3 ^ m := Nat.lt_pow_self (by decide : 1 < 3)
    have h3 : 3 ^ m ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
    omega
  have hKbd : 3 * K ≤ 3 ^ (m + 1) := by
    have h1 : 3 * (K : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
    have h2 : 3 * K < M := by exact_mod_cast h1
    omega
  have hC_lt : C < c0 * ((3 ^ (m + 1) : ℕ) : ℝ) := by
    have h1 : C / c0 < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
    have h2 : (M : ℝ) < ((3 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hm_lt_3pow
    have h3 : C / c0 < ((3 ^ (m + 1) : ℕ) : ℝ) := lt_trans h1 h2
    have := (div_lt_iff₀ hc0_pos).mp h3
    linarith
  refine ⟨m, tFourOrbitMeasure p m K, tFourOrbitMeasure_nonneg hp0 hp1 m K,
    (tFourOrbitMeasure_sum_and_l2 hp0 hp1 m K hK1 hKbd).1, ?_⟩
  have hbd := tFourOrbitMeasure_saturates_sharp_mod3_bound hp0 hp1 m K Q hK1 hQK hKbd
  have hE := (tFourOrbitMeasure_sum_and_l2 hp0 hp1 m K hK1 hKbd).2
  have h3E_pos : 0 < ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ y, (tFourOrbitMeasure p m K y) ^ 2 := by
    rw [hE]; positivity
  have hstrict : (θ + gap) * (((3 ^ (m + 1) : ℕ) : ℝ) * ∑ y, (tFourOrbitMeasure p m K y) ^ 2) <
      (sharpMod3Factor p - A * ((Q : ℝ) / (K : ℝ) + r ^ (6 * Q))) *
        (((3 ^ (m + 1) : ℕ) : ℝ) * ∑ y, (tFourOrbitMeasure p m K y) ^ 2) :=
    mul_lt_mul_of_pos_right hfactor h3E_pos
  have hgap_gt_C : C < gap * (((3 ^ (m + 1) : ℕ) : ℝ) * ∑ y, (tFourOrbitMeasure p m K y) ^ 2) := by
    rw [hE]
    have heq : gap * (((3 ^ (m + 1) : ℕ) : ℝ) * ((1 + r ^ 2) / ((K : ℝ) * (2 - p) ^ 2))) =
        c0 * ((3 ^ (m + 1) : ℕ) : ℝ) := by dsimp only [c0, r]; ring
    dsimp only [r] at heq; rw [heq]; exact hC_lt
  dsimp only [A, r] at hstrict hbd
  linarith

-- ============================================================================
-- §4. COMPLETE ALL-`d` (`∀ d ≥ 2`) SINGLE-DELTA `δ_{-1}` EXACT LOWER BOUND
--     & POSITIVE-CONE LASOTA–YORKE BARRIER #7 (`≥ 7/4 - (3/4)^d` AT `p = 1/2`!)
-- ============================================================================

/-- Exact single `p`-Syracuse inverse step `y ↦ (3 y + 1) / 2^v (mod 3^(m+1))` from `ZMod (3^m)` to `ZMod (3^(m+1))`. -/
def syrStepZMod (m v : ℕ) (y : ZMod (3 ^ m)) : ZMod (3 ^ (m + 1)) :=
  (inv2ModThreePow (m + 1)) ^ v * ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))

/-- `d`-step Syracuse word pushforward `syrWordFrom m d y w : ZMod (3^(m+d))` along valuations `w : Fin d → ℕ`. -/
def syrWordFrom (m : ℕ) : (d : ℕ) → ZMod (3 ^ m) → (Fin d → ℕ) → ZMod (3 ^ (m + d))
  | 0, y, _ => y
  | d + 1, y, w =>
      syrStepZMod (m + d) (w (Fin.last d)) (syrWordFrom m d y (fun i => w i.castSucc))

private theorem syrStepZMod_eq_iff (m v : ℕ) (y : ZMod (3 ^ m)) (x : ZMod (3 ^ (m + 1))) :
    syrStepZMod m v y = x ↔
      ((2 : ZMod (3 ^ (m + 1))) ^ v * x).val % 3 = 1 ∧
      y = (((((2 : ZMod (3 ^ (m + 1))) ^ v * x).val / 3 : ℕ) : ZMod (3 ^ m))) := by
  have hmul : (2 : ZMod (3 ^ (m + 1))) ^ v * (inv2ModThreePow (m + 1)) ^ v = 1 := by
    rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
  have h3y_lt : 3 * y.val + 1 < 3 ^ (m + 1) := by
    have hy := y.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
  have hval_3y : ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))).val = 3 * y.val + 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h3y_lt]
  constructor
  · intro h
    have h2 : (2 : ZMod (3 ^ (m + 1))) ^ v * x = ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
      rw [← h]; unfold syrStepZMod; rw [← mul_assoc, hmul, one_mul]
    rw [h2, hval_3y]
    refine ⟨by omega, ?_⟩
    rw [show (3 * y.val + 1) / 3 = y.val by omega, ZMod.natCast_zmod_val]
  · rintro ⟨hmod, hy⟩
    have hdiv_lt : ((2 : ZMod (3 ^ (m + 1))) ^ v * x).val / 3 < 3 ^ m := by
      have hx := ((2 : ZMod (3 ^ (m + 1))) ^ v * x).val_lt
      have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
    have hy_val : y.val = ((2 : ZMod (3 ^ (m + 1))) ^ v * x).val / 3 := by
      rw [hy, ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
    have h3eq : 3 * y.val + 1 = ((2 : ZMod (3 ^ (m + 1))) ^ v * x).val := by omega
    unfold syrStepZMod
    rw [h3eq, ZMod.natCast_zmod_val, ← mul_assoc, mul_comm ((inv2ModThreePow (m + 1)) ^ v),
      hmul, one_mul]

private theorem markovOpP_ge_syrStep_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m B : ℕ)
    (μ : ZMod (3 ^ m) → ℝ) (hμ : ∀ y, 0 ≤ μ y) (x : ZMod (3 ^ (m + 1))) :
    ∑ v : Fin B,
      p * (1 - p) ^ v.val *
        (∑ y : ZMod (3 ^ m), if syrStepZMod m (v.val + 1) y = x then μ y else 0) ≤
    markovOpP p m μ x := by
  have h1step : ∀ (v : ℕ) (z : ZMod (3 ^ (m + 1))),
      (∑ y : ZMod (3 ^ m), if syrStepZMod m (v + 1) y = z then μ y else 0) =
        if ((2 : ZMod (3 ^ (m + 1))) ^ (v + 1) * z).val % 3 = 1 then
          μ (((((2 : ZMod (3 ^ (m + 1))) ^ (v + 1) * z).val / 3 : ℕ) : ZMod (3 ^ m)))
        else 0 := by
    intro v z
    split_ifs with hc
    · let y0 : ZMod (3 ^ m) := (((((2 : ZMod (3 ^ (m + 1))) ^ (v + 1) * z).val / 3 : ℕ) : ZMod (3 ^ m)))
      rw [Finset.sum_eq_single y0]
      · have h0 := (syrStepZMod_eq_iff m (v + 1) y0 z).mpr ⟨hc, rfl⟩
        simp only [h0, ↓reduceIte]; rfl
      · intro y _ hne
        split_ifs with h
        · exact (hne ((syrStepZMod_eq_iff m (v + 1) y z).mp h).2).elim
        · rfl
      · intro h; exact (h (Finset.mem_univ y0)).elim
    · refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with h
      · exact (hc ((syrStepZMod_eq_iff m (v + 1) y z).mp h).1).elim
      · rfl
  simp_rw [h1step]
  rw [Fin.sum_univ_eq_sum_range (fun v => p * (1 - p) ^ v *
    (if ((2 : ZMod (3 ^ (m + 1))) ^ (v + 1) * x).val % 3 = 1 then
      μ (((((2 : ZMod (3 ^ (m + 1))) ^ (v + 1) * x).val / 3 : ℕ) : ZMod (3 ^ m))) else 0))]
  induction B generalizing x with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact markovOpP_nonneg hp0 hp1 m μ hμ x
  | succ B ih =>
      rw [Finset.sum_range_succ']
      have hstep := markovOpP_step_eq hp0 hp1 m μ x
      have hih := ih (2 * x)
      have hr0 : 0 ≤ 1 - p := by linarith
      have hmul := mul_le_mul_of_nonneg_left hih hr0
      rw [Finset.mul_sum] at hmul
      have hshift :
          ∑ k ∈ Finset.range B,
            p * (1 - p) ^ (k + 1) *
              (if ((2 : ZMod (3 ^ (m + 1))) ^ (k + 1 + 1) * x).val % 3 = 1 then
                μ (((((2 : ZMod (3 ^ (m + 1))) ^ (k + 1 + 1) * x).val / 3 : ℕ) : ZMod (3 ^ m))) else 0) =
          ∑ k ∈ Finset.range B,
            (1 - p) * (p * (1 - p) ^ k *
              (if ((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * (2 * x)).val % 3 = 1 then
                μ (((((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * (2 * x)).val / 3 : ℕ) : ZMod (3 ^ m))) else 0)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h2p : (2 : ZMod (3 ^ (m + 1))) ^ (k + 1 + 1) * x =
            (2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * (2 * x) := by
          rw [pow_succ (2 : ZMod (3 ^ (m + 1))) (k + 1)]; ring
        rw [h2p, pow_succ]; ring
      rw [hshift, pow_zero, mul_one, pow_one]
      linarith

/-- **ALL-`B`, ALL-`d`, ALL-`m` PATH-SUM LOWER BOUND FOR `markovOpPIter p m d δ_{y₀}`**:
For EVERY `p ∈ (0, 1)`, EVERY `m, B, d : ℕ`, EVERY `y₀ : ZMod (3^m)`, and EVERY `x : ZMod (3^(m+d))`:
`markovOpPIter p m d δ_{y₀} x ≥ ∑_{w : Fin d → Fin B, syrWordFrom m d y₀ (w+1) = x} ∏ i, p (1 - p)^{w i}`! -/
theorem markovOpPIter_ge_word_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m B d : ℕ)
    (y₀ : ZMod (3 ^ m)) (x : ZMod (3 ^ (m + d))) :
    (∑ w : Fin d → Fin B,
      if syrWordFrom m d y₀ (fun i => (w i).val + 1) = x then
        ∏ i : Fin d, p * (1 - p) ^ (w i).val
      else 0) ≤
    markovOpPIter p m d (fun y => if y = y₀ then 1 else 0) x := by
  have hnonneg : ∀ (k : ℕ) (z : ZMod (3 ^ (m + k))),
      0 ≤ markovOpPIter p m k (fun y => if y = y₀ then 1 else 0) z := by
    intro k
    induction k with
    | zero => intro z; dsimp only [markovOpPIter]; split_ifs <;> norm_num
    | succ k ihk => intro z; exact markovOpP_nonneg hp0 hp1 (m + k) _ ihk z
  induction d with
  | zero =>
      dsimp only [markovOpPIter]
      have huniq : (Finset.univ : Finset (Fin 0 → Fin B)) = {Fin.elim0} := by
        ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact i.elim0
      rw [huniq, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
      have h0 : syrWordFrom m 0 y₀ (fun i => ((Fin.elim0 i : Fin B)).val + 1) = y₀ := rfl
      rw [h0]
      by_cases h : y₀ = x
      · subst h; simp only [↓reduceIte, le_rfl]
      · have h' : x ≠ y₀ := Ne.symm h
        simp only [h, h', ↓reduceIte, le_rfl]
  | succ d ih =>
      dsimp only [markovOpPIter]
      have h1 := markovOpP_ge_syrStep_sum hp0 hp1 (m + d) B _ (hnonneg d) x
      refine le_trans ?_ h1
      have hhr0 : 0 ≤ 1 - p := by linarith
      have hstep_ih :
          ∑ v : Fin B, p * (1 - p) ^ v.val *
            (∑ y : ZMod (3 ^ (m + d)),
              if syrStepZMod (m + d) (v.val + 1) y = x then
                ∑ w' : Fin d → Fin B,
                  if syrWordFrom m d y₀ (fun i => (w' i).val + 1) = y then
                    ∏ i : Fin d, p * (1 - p) ^ (w' i).val
                  else 0
              else 0) ≤
          ∑ v : Fin B, p * (1 - p) ^ v.val *
            (∑ y : ZMod (3 ^ (m + d)),
              if syrStepZMod (m + d) (v.val + 1) y = x then
                markovOpPIter p m d (fun y => if y = y₀ then 1 else 0) y
              else 0) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · exact ih y
        · exact le_rfl
      refine le_trans (le_of_eq ?_) hstep_ih
      -- Collapse ∑ y against syrWordFrom m d y₀ (...) = y, and biject (Fin d → Fin B) × Fin B ≃ (Fin (d+1) → Fin B)!
      have hcollapse : ∀ v : Fin B,
          p * (1 - p) ^ v.val *
            (∑ y : ZMod (3 ^ (m + d)),
              if syrStepZMod (m + d) (v.val + 1) y = x then
                ∑ w' : Fin d → Fin B,
                  if syrWordFrom m d y₀ (fun i => (w' i).val + 1) = y then
                    ∏ i : Fin d, p * (1 - p) ^ (w' i).val
                  else 0
              else 0) =
          ∑ w' : Fin d → Fin B,
            if syrStepZMod (m + d) (v.val + 1) (syrWordFrom m d y₀ (fun i => (w' i).val + 1)) = x then
              (∏ i : Fin d, p * (1 - p) ^ (w' i).val) * (p * (1 - p) ^ v.val)
            else 0 := by
        intro v
        have hswap : ∀ y : ZMod (3 ^ (m + d)),
            (if syrStepZMod (m + d) (v.val + 1) y = x then
              ∑ w' : Fin d → Fin B,
                if syrWordFrom m d y₀ (fun i => (w' i).val + 1) = y then
                  ∏ i : Fin d, p * (1 - p) ^ (w' i).val
                else 0
            else 0) =
            ∑ w' : Fin d → Fin B,
              if syrWordFrom m d y₀ (fun i => (w' i).val + 1) = y ∧ syrStepZMod (m + d) (v.val + 1) y = x then
                ∏ i : Fin d, p * (1 - p) ^ (w' i).val
              else 0 := by
          intro y
          split_ifs with hxy
          · refine Finset.sum_congr rfl fun w' _ => by simp [hxy]
          · symm; refine Finset.sum_eq_zero fun w' _ => by simp [hxy]
        simp_rw [hswap]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.sum_eq_single (syrWordFrom m d y₀ (fun i => (w' i).val + 1))]
        · split_ifs <;> simp_all [mul_comm]
        · intro y _ hne; split_ifs with h; exact (hne h.1.symm).elim; rfl
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hcollapse]
      rw [← Fintype.sum_prod_type']
      let eSnoc : (Fin (d + 1) → Fin B) ≃ Fin B × (Fin d → Fin B) :=
        { toFun := fun w => (w (Fin.last d), fun i => w i.castSucc)
          invFun := fun vw => Fin.snoc vw.2 vw.1
          left_inv := fun w => by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc]
            · intro j; simp [Fin.snoc]
          right_inv := fun ⟨v, w'⟩ => by
            apply Prod.ext
            · simp [Fin.snoc]
            · funext j; simp [Fin.snoc] }
      refine Fintype.sum_equiv eSnoc _ _ fun w => ?_
      dsimp only [eSnoc, Equiv.coe_fn_mk, syrWordFrom]
      simp only [Fin.prod_univ_castSucc]

private theorem neg_one_val_zmod_three_pow (k : ℕ) :
    (-1 : ZMod (3 ^ k)).val = 3 ^ k - 1 := by
  rcases k with _ | k
  · decide
  · have hpos : 0 < 3 ^ (k + 1) := by positivity
    have hlt : 3 ^ (k + 1) - 1 < 3 ^ (k + 1) := by omega
    have hcast : (((3 ^ (k + 1) - 1 : ℕ) : ZMod (3 ^ (k + 1)))) = -1 := by
      have h1 : (((3 ^ (k + 1) - 1 : ℕ) : ZMod (3 ^ (k + 1)))) + 1 = 0 := by
        have hadd : (3 ^ (k + 1) - 1) + 1 = 3 ^ (k + 1) := Nat.sub_add_cancel (by omega)
        have hc : ((3 ^ (k + 1) - 1 : ℕ) : ZMod (3 ^ (k + 1))) + (1 : ZMod (3 ^ (k + 1))) =
            (((3 ^ (k + 1) - 1) + 1 : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; rfl
        rw [hc, hadd, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left h1
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private theorem syrStepZMod_neg_one_one (k : ℕ) :
    syrStepZMod k 1 (-1 : ZMod (3 ^ k)) = (-1 : ZMod (3 ^ (k + 1))) := by
  unfold syrStepZMod
  rw [neg_one_val_zmod_three_pow, pow_one]
  have h1 : ((3 * (3 ^ k - 1) + 1 : ℕ) : ZMod (3 ^ (k + 1))) = -2 := by
    have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    have hadd : (3 * (3 ^ k - 1) + 1) + 2 = 3 ^ (k + 1) := by
      have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k; omega
    have hz : ((3 * (3 ^ k - 1) + 1 : ℕ) : ZMod (3 ^ (k + 1))) + (2 : ZMod (3 ^ (k + 1))) = 0 := by
      have hc : ((3 * (3 ^ k - 1) + 1 : ℕ) : ZMod (3 ^ (k + 1))) + (2 : ZMod (3 ^ (k + 1))) =
          (((3 * (3 ^ k - 1) + 1) + 2 : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; rfl
      rw [hc, hadd, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left hz
  rw [h1, mul_neg, mul_comm, two_mul_inv2ModThreePow]

/-- **EXACT UNIVERSAL `(-1)` TWO-STEP COLLISION IDENTITY (`∀ k : ℕ`, `∀ v : ℕ`!)**:
`(1, v + 2)` and `(2, v)` starting at `-1 ∈ ZMod (3^k)` land on the EXACT SAME residue
`-(inv2ModThreePow (k + 2))^(v + 1)` in `ZMod (3^(k+2))` for EVERY `k : ℕ` (including `k = 0`!) and EVERY `v : ℕ`! -/
theorem syrStepZMod_neg_one_collision (k v : ℕ) :
    syrStepZMod (k + 1) (v + 2) (syrStepZMod k 1 (-1 : ZMod (3 ^ k))) =
    syrStepZMod (k + 1) v (syrStepZMod k 2 (-1 : ZMod (3 ^ k))) := by
  -- 1. Evaluate LHS = -(inv2)^(v + 1)!
  rw [syrStepZMod_neg_one_one]
  have hlhs : syrStepZMod (k + 1) (v + 2) (-1 : ZMod (3 ^ (k + 1))) =
      -((inv2ModThreePow (k + 2)) ^ (v + 1)) := by
    unfold syrStepZMod
    rw [neg_one_val_zmod_three_pow]
    have h1 : ((3 * (3 ^ (k + 1) - 1) + 1 : ℕ) : ZMod (3 ^ (k + 2))) = -2 := by
      have hpos : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow (k + 1) 3 (by decide)
      have hadd : (3 * (3 ^ (k + 1) - 1) + 1) + 2 = 3 ^ (k + 2) := by
        have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); omega
      have hz : ((3 * (3 ^ (k + 1) - 1) + 1 : ℕ) : ZMod (3 ^ (k + 2))) + (2 : ZMod (3 ^ (k + 2))) = 0 := by
        have hc : ((3 * (3 ^ (k + 1) - 1) + 1 : ℕ) : ZMod (3 ^ (k + 2))) + (2 : ZMod (3 ^ (k + 2))) =
            (((3 * (3 ^ (k + 1) - 1) + 1) + 2 : ℕ) : ZMod (3 ^ (k + 2))) := by push_cast; rfl
        rw [hc, hadd, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hz
    rw [h1, pow_succ (inv2ModThreePow (k + 2)) (v + 1), mul_neg, mul_assoc,
      mul_comm (inv2ModThreePow (k + 2)) 2, two_mul_inv2ModThreePow, mul_one]
  rw [hlhs]
  -- 2. Evaluate syrStepZMod k 2 (-1) = ((3^(k+1) - 1) / 2 : ZMod (3^(k+1)))!
  have hodd : ∀ n : ℕ, 3 ^ n % 2 = 1 := by
    intro n; induction n with
    | zero => decide
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
  have hhalf_eq : syrStepZMod k 2 (-1 : ZMod (3 ^ k)) =
      (((3 ^ (k + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (k + 1))) := by
    unfold syrStepZMod
    rw [neg_one_val_zmod_three_pow]
    have h1 : ((3 * (3 ^ k - 1) + 1 : ℕ) : ZMod (3 ^ (k + 1))) = -2 := by
      have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
      have hadd : (3 * (3 ^ k - 1) + 1) + 2 = 3 ^ (k + 1) := by
        have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k; omega
      have hz : ((3 * (3 ^ k - 1) + 1 : ℕ) : ZMod (3 ^ (k + 1))) + (2 : ZMod (3 ^ (k + 1))) = 0 := by
        have hc : ((3 * (3 ^ k - 1) + 1 : ℕ) : ZMod (3 ^ (k + 1))) + (2 : ZMod (3 ^ (k + 1))) =
            (((3 * (3 ^ k - 1) + 1) + 2 : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; rfl
        rw [hc, hadd, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hz
    rw [h1, sq, mul_neg, mul_assoc, mul_comm (inv2ModThreePow (k + 1)) 2,
      two_mul_inv2ModThreePow, mul_one]
    -- Show -inv2ModThreePow (k + 1) = ((3^(k+1) - 1) / 2)!
    have h2mul : (2 : ZMod (3 ^ (k + 1))) * (((3 ^ (k + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (k + 1))) = -1 := by
      have h2nat : 2 * ((3 ^ (k + 1) - 1) / 2) + 1 = 3 ^ (k + 1) := by
        have ho := hodd (k + 1); have hpos : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ 3 (by decide); omega
      have hz : (2 : ZMod (3 ^ (k + 1))) * (((3 ^ (k + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (k + 1))) + 1 = 0 := by
        have hc : (2 : ZMod (3 ^ (k + 1))) * (((3 ^ (k + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (k + 1))) + 1 =
            ((2 * ((3 ^ (k + 1) - 1) / 2) + 1 : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; rfl
        rw [hc, h2nat, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hz
    have := congrArg (inv2ModThreePow (k + 1) * ·) h2mul
    rw [← mul_assoc, mul_comm (inv2ModThreePow (k + 1)) 2, two_mul_inv2ModThreePow, one_mul,
      mul_neg, mul_one] at this
    exact this.symm
  rw [hhalf_eq]
  unfold syrStepZMod
  have hlt : (3 ^ (k + 1) - 1) / 2 < 3 ^ (k + 1) := by
    have hpos : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ 3 (by decide); omega
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have h3half : ((3 * ((3 ^ (k + 1) - 1) / 2) + 1 : ℕ) : ZMod (3 ^ (k + 2))) =
      -(inv2ModThreePow (k + 2)) := by
    have h2nat : 2 * (3 * ((3 ^ (k + 1) - 1) / 2) + 1) + 1 = 3 ^ (k + 2) := by
      have ho := hodd (k + 1)
      have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
      have hpos : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ 3 (by decide)
      omega
    have h2mul : (2 : ZMod (3 ^ (k + 2))) * ((3 * ((3 ^ (k + 1) - 1) / 2) + 1 : ℕ) : ZMod (3 ^ (k + 2))) = -1 := by
      have hz : (2 : ZMod (3 ^ (k + 2))) * ((3 * ((3 ^ (k + 1) - 1) / 2) + 1 : ℕ) : ZMod (3 ^ (k + 2))) + 1 = 0 := by
        have hc : (2 : ZMod (3 ^ (k + 2))) * ((3 * ((3 ^ (k + 1) - 1) / 2) + 1 : ℕ) : ZMod (3 ^ (k + 2))) + 1 =
            ((2 * (3 * ((3 ^ (k + 1) - 1) / 2) + 1) + 1 : ℕ) : ZMod (3 ^ (k + 2))) := by push_cast; rfl
        rw [hc, h2nat, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hz
    have := congrArg (inv2ModThreePow (k + 2) * ·) h2mul
    rw [← mul_assoc, mul_comm (inv2ModThreePow (k + 2)) 2, two_mul_inv2ModThreePow, one_mul,
      mul_neg, mul_one] at this
    exact this
  rw [h3half, mul_neg, pow_succ (inv2ModThreePow (k + 2)) v]

private theorem syrWordFrom_const_one (m k : ℕ) (w : Fin k → ℕ) (hw : ∀ i, w i = 1) :
    syrWordFrom m k (-1 : ZMod (3 ^ m)) w = (-1 : ZMod (3 ^ (m + k))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [syrWordFrom]
      rw [ih (fun i => w i.castSucc) (fun i => hw i.castSucc), hw (Fin.last k),
        syrStepZMod_neg_one_one]

private theorem syrWordFrom_eq_of_coll (m d j v : ℕ) (hj : j + 1 < d)
    (w₁ w₂ : Fin d → ℕ)
    (hpre : ∀ i : Fin d, i.val < j → w₁ i = 1 ∧ w₂ i = 1)
    (hj0 : ∀ i : Fin d, i.val = j → w₁ i = 1 ∧ w₂ i = 2)
    (hj1 : ∀ i : Fin d, i.val = j + 1 → w₁ i = v + 3 ∧ w₂ i = v + 1)
    (hsuf : ∀ i : Fin d, j + 1 < i.val → w₁ i = w₂ i) :
    syrWordFrom m d (-1 : ZMod (3 ^ m)) w₁ = syrWordFrom m d (-1 : ZMod (3 ^ m)) w₂ := by
  induction d with
  | zero => omega
  | succ d ih =>
      by_cases hlt : j + 1 < d
      · dsimp only [syrWordFrom]
        have hlast : w₁ (Fin.last d) = w₂ (Fin.last d) := hsuf (Fin.last d) hlt
        rw [hlast, ih hlt (fun i => w₁ i.castSucc) (fun i => w₂ i.castSucc)
          (fun i hi => hpre i.castSucc hi) (fun i hi => hj0 i.castSucc hi)
          (fun i hi => hj1 i.castSucc hi) (fun i hi => hsuf i.castSucc hi)]
      · have hd : d = j + 1 := by omega
        subst hd
        dsimp only [syrWordFrom]
        have hp1 : syrWordFrom m j (-1 : ZMod (3 ^ m)) (fun i => w₁ i.castSucc.castSucc) = -1 :=
          syrWordFrom_const_one m j _ fun i => (hpre i.castSucc.castSucc i.isLt).1
        have hp2 : syrWordFrom m j (-1 : ZMod (3 ^ m)) (fun i => w₂ i.castSucc.castSucc) = -1 :=
          syrWordFrom_const_one m j _ fun i => (hpre i.castSucc.castSucc i.isLt).2
        have ⟨ha1, ha2⟩ := hj0 (Fin.last j).castSucc (by simp)
        have ⟨hb1, hb2⟩ := hj1 (Fin.last (j + 1)) (by simp)
        rw [hp1, hp2, ha1, ha2, hb1, hb2]
        exact syrStepZMod_neg_one_collision (m + j) (v + 1)

private theorem fin_prod_split_at_pair (d j : ℕ) (hj : j + 1 < d) (f : Fin d → ℝ) :
    ∏ i : Fin d, f i =
      (∏ k : Fin j, f ⟨k.val, by omega⟩) *
      f ⟨j, by omega⟩ * f ⟨j + 1, by omega⟩ *
      (∏ k : Fin (d - 2 - j), f ⟨j + 2 + k.val, by omega⟩) := by
  let e : (Fin (j + 2) ⊕ Fin (d - 2 - j)) ≃ Fin d :=
    { toFun := fun s => Sum.elim (fun k => ⟨k.val, by omega⟩) (fun k => ⟨j + 2 + k.val, by omega⟩) s
      invFun := fun i =>
        if h : i.val < j + 2 then Sum.inl ⟨i.val, h⟩
        else Sum.inr ⟨i.val - (j + 2), by omega⟩
      left_inv := fun s => by
        rcases s with k | k
        · dsimp only [Sum.elim_inl]; split_ifs with h
          · rfl
          · exact (h k.isLt).elim
        · dsimp only [Sum.elim_inr]; split_ifs with h
          · omega
          · congr 1; apply Fin.ext; simp
      right_inv := fun i => by
        dsimp only; split_ifs with h
        · apply Fin.ext; simp
        · apply Fin.ext; dsimp only [Sum.elim_inr]; omega }
  rw [← Fintype.prod_equiv e (fun s => f (e s)) f (fun _ => rfl), Fintype.prod_sum_type]
  dsimp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  rfl

/-- **COMPLETE ALL-`d` (`∀ d ≥ 2`), ALL-`p`, ALL-`m` SINGLE-DELTA `δ_{-1}` EXACT `L^2` LOWER BOUND**:
For EVERY `p ∈ (0, 1)`, EVERY `d ≥ 2`, AND EVERY `m : ℕ` (ZERO `m ≥ m_0` restriction!):
`3^(m+d) ∑ (markovOpPIter p m d δ_{-1})^2`
`≥ (Λ(3, p)^d + (18 p^3 (1 - p)^3 / (2 - p)) · ∑_{j < d-1} (3 p^2)^j · Λ(3, p)^{d - 2 - j}) · 3^m`! -/
theorem delta_neg_one_all_d_l2_lower_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (d : ℕ) (hd : 2 ≤ d) (m : ℕ) :
    (apCriticalityLambda 3 p ^ d +
      (18 * p ^ 3 * (1 - p) ^ 3 / (2 - p)) *
        ∑ j ∈ Finset.range (d - 1),
          (3 * p ^ 2) ^ j * apCriticalityLambda 3 p ^ (d - 2 - j)) * ((3 ^ m : ℕ) : ℝ) ≤
    ((3 ^ (m + d) : ℕ) : ℝ) *
      ∑ x : ZMod (3 ^ (m + d)),
        (markovOpPIter p m d (fun y : ZMod (3 ^ m) => if y = -1 then 1 else 0) x) ^ 2 := by
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h2p_pos : 0 < 2 - p := by linarith
  have h1r2_eq : 1 - r ^ 2 = p * (2 - p) := by dsimp only [r]; ring
  have h1r2_ne : 1 - r ^ 2 ≠ 0 := by rw [h1r2_eq]; positivity
  -- Prove the finite-truncation bound for EVERY B : ℕ, then let B → ∞!
  have hfin : ∀ B : ℕ,
      ((apCriticalityLambda 3 p * (1 - r ^ (2 * (B + 3)))) ^ d +
        (18 * p ^ 3 * r ^ 3 / (2 - p)) * (1 - r ^ (2 * B)) *
          ∑ j ∈ Finset.range (d - 1),
            (3 * p ^ 2) ^ j * (apCriticalityLambda 3 p * (1 - r ^ (2 * (B + 3)))) ^ (d - 2 - j)) *
        ((3 ^ m : ℕ) : ℝ) ≤
      ((3 ^ (m + d) : ℕ) : ℝ) *
        ∑ x : ZMod (3 ^ (m + d)),
          (markovOpPIter p m d (fun y : ZMod (3 ^ m) => if y = -1 then 1 else 0) x) ^ 2 := by
    intro B
    let W := Fin d → Fin (B + 3)
    let wt : W → ℝ := fun w => ∏ i : Fin d, p * r ^ (w i).val
    let endpt : W → ZMod (3 ^ (m + d)) := fun w => syrWordFrom m d (-1) (fun i => (w i).val + 1)
    have hwt_nn : ∀ w : W, 0 ≤ wt w := fun w => Finset.prod_nonneg fun i _ => by positivity
    -- Step 1: Lower bound ∑_x (P_p^d δ_{-1} x)^2 by ∑_{(w1, w2) : endpt w1 = endpt w2} wt w1 * wt w2!
    have hsq_ge :
        ∑ z : W × W, (if endpt z.1 = endpt z.2 then wt z.1 * wt z.2 else 0) ≤
        ∑ x : ZMod (3 ^ (m + d)),
          (markovOpPIter p m d (fun y : ZMod (3 ^ m) => if y = -1 then 1 else 0) x) ^ 2 := by
      have hpt : ∀ x : ZMod (3 ^ (m + d)),
          (∑ w : W, if endpt w = x then wt w else 0) ^ 2 ≤
          (markovOpPIter p m d (fun y : ZMod (3 ^ m) => if y = -1 then 1 else 0) x) ^ 2 := by
        intro x
        have hle := markovOpPIter_ge_word_sum hp0 hp1 m (B + 3) d (-1) x
        have hnn : 0 ≤ ∑ w : W, if endpt w = x then wt w else 0 :=
          Finset.sum_nonneg fun w _ => by split_ifs; exact hwt_nn w; exact le_rfl
        nlinarith
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun x _ => hpt x)
      have hexp : ∀ x : ZMod (3 ^ (m + d)),
          (∑ w : W, if endpt w = x then wt w else 0) ^ 2 =
            ∑ z : W × W, if endpt z.1 = x ∧ endpt z.2 = x then wt z.1 * wt z.2 else 0 := by
        intro x
        rw [sq, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        split_ifs <;> simp_all
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (endpt z.1)]
      · split_ifs <;> simp_all
      · intro x _ hne; split_ifs with h; exact (hne h.1.symm).elim; rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
    -- Step 2: Define the 3 pairwise-disjoint colliding subsets S_diag, S_fwd, S_bwd of W × W!
    let S_diag : Finset (W × W) := Finset.univ.image (fun w : W => (w, w))
    let Idx := Σ j : Fin (d - 1), Fin B × (Fin (d - 2 - j.val) → Fin (B + 3))
    let mkW1 : Idx → W := fun ⟨j, v, u⟩ i =>
      if h1 : i.val < j.val then ⟨0, by omega⟩
      else if h2 : i.val = j.val then ⟨0, by omega⟩
      else if h3 : i.val = j.val + 1 then ⟨v.val + 2, by omega⟩
      else u ⟨i.val - (j.val + 2), by omega⟩
    let mkW2 : Idx → W := fun ⟨j, v, u⟩ i =>
      if h1 : i.val < j.val then ⟨0, by omega⟩
      else if h2 : i.val = j.val then ⟨1, by omega⟩
      else if h3 : i.val = j.val + 1 then ⟨v.val, by omega⟩
      else u ⟨i.val - (j.val + 2), by omega⟩
    let collPair : Idx → W × W := fun idx => (mkW1 idx, mkW2 idx)
    let S_fwd : Finset (W × W) := Finset.univ.image collPair
    let S_bwd : Finset (W × W) := Finset.univ.image (fun idx => (mkW2 idx, mkW1 idx))
    have hcoll_eq : ∀ idx : Idx, endpt (mkW1 idx) = endpt (mkW2 idx) := by
      rintro ⟨j, v, u⟩
      refine syrWordFrom_eq_of_coll m d j.val v.val (by omega) _ _ ?_ ?_ ?_ ?_
      · intro i hi; dsimp only [mkW1, mkW2]; split_ifs; exact ⟨rfl, rfl⟩
      · intro i hi; dsimp only [mkW1, mkW2]; split_ifs <;> try omega
        exact ⟨rfl, rfl⟩
      · intro i hi; dsimp only [mkW1, mkW2]; split_ifs <;> try omega
        exact ⟨rfl, rfl⟩
      · intro i hi; dsimp only [mkW1, mkW2]; split_ifs <;> omega
    have hmk_lt : ∀ (idx : Idx) (i : Fin d), i.val < idx.1.val → mkW1 idx i = mkW2 idx i := by
      rintro ⟨j, v, u⟩ i hi; dsimp only [mkW1, mkW2]; split_ifs <;> omega
    have hmk_at : ∀ (idx : Idx),
        (mkW1 idx ⟨idx.1.val, by omega⟩).val = 0 ∧ (mkW2 idx ⟨idx.1.val, by omega⟩).val = 1 := by
      rintro ⟨j, v, u⟩; dsimp only [mkW1, mkW2]; split_ifs <;> try omega
      exact ⟨rfl, rfl⟩
    have hcoll_inj : Function.Injective collPair := by
      rintro ⟨j₁, v₁, u₁⟩ ⟨j₂, v₂, u₂⟩ h
      have hw1 : mkW1 ⟨j₁, v₁, u₁⟩ = mkW1 ⟨j₂, v₂, u₂⟩ := congrArg Prod.fst h
      have hw2 : mkW2 ⟨j₁, v₁, u₁⟩ = mkW2 ⟨j₂, v₂, u₂⟩ := congrArg Prod.snd h
      have hj_eq : j₁ = j₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have h1 := hmk_lt ⟨j₂, v₂, u₂⟩ ⟨j₁.val, by omega⟩ hlt
          rw [← hw1, ← hw2] at h1
          obtain ⟨ha, hb⟩ := hmk_at ⟨j₁, v₁, u₁⟩
          have hv : (mkW1 ⟨j₁, v₁, u₁⟩ ⟨j₁.val, by omega⟩).val =
              (mkW2 ⟨j₁, v₁, u₁⟩ ⟨j₁.val, by omega⟩).val := congrArg Fin.val h1
          rw [ha, hb] at hv; omega
        · have h1 := hmk_lt ⟨j₁, v₁, u₁⟩ ⟨j₂.val, by omega⟩ hgt
          rw [hw1, hw2] at h1
          obtain ⟨ha, hb⟩ := hmk_at ⟨j₂, v₂, u₂⟩
          have hv : (mkW1 ⟨j₂, v₂, u₂⟩ ⟨j₂.val, by omega⟩).val =
              (mkW2 ⟨j₂, v₂, u₂⟩ ⟨j₂.val, by omega⟩).val := congrArg Fin.val h1
          rw [ha, hb] at hv; omega
      subst hj_eq
      have hv_eq : v₁ = v₂ := by
        have h2 := congrFun hw2 ⟨j₁.val + 1, by omega⟩
        dsimp only [mkW2] at h2
        split_ifs at h2 <;> try omega
        have hv : v₁.val = v₂.val := congrArg (Fin.val (n := B + 3)) h2
        exact Fin.ext hv
      subst hv_eq
      have hu_eq : u₁ = u₂ := by
        funext k
        have h1 := congrFun hw1 ⟨j₁.val + 2 + k.val, by omega⟩
        dsimp only [mkW1] at h1
        split_ifs at h1 <;> try omega
        have hk : (⟨j₁.val + 2 + k.val - (j₁.val + 2), by omega⟩ : Fin (d - 2 - j₁.val)) = k := by
          apply Fin.ext; simp
        rw [hk] at h1; exact h1
      subst hu_eq; rfl
    have hdisj_df : Disjoint S_diag S_fwd := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [S_diag, S_fwd, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨w, rfl⟩ := h1; obtain ⟨idx, hidx⟩ := h2
      have h12 : mkW1 idx = mkW2 idx := (congrArg Prod.fst hidx).trans (congrArg Prod.snd hidx).symm
      obtain ⟨ha, hb⟩ := hmk_at idx
      have hv := congrArg (fun f => (f ⟨idx.1.val, by omega⟩).val) h12; omega
    have hdisj_db : Disjoint S_diag S_bwd := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [S_diag, S_bwd, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨w, rfl⟩ := h1; obtain ⟨idx, hidx⟩ := h2
      have h12 : mkW2 idx = mkW1 idx := (congrArg Prod.fst hidx).trans (congrArg Prod.snd hidx).symm
      obtain ⟨ha, hb⟩ := hmk_at idx
      have hv := congrArg (fun f => (f ⟨idx.1.val, by omega⟩).val) h12; omega
    have hdisj_fb : Disjoint S_fwd S_bwd := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [S_fwd, S_bwd, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨idx₁, rfl⟩ := h1; obtain ⟨idx₂, hidx⟩ := h2
      have hw1 : mkW2 idx₂ = mkW1 idx₁ := congrArg Prod.fst hidx
      have hw2 : mkW1 idx₂ = mkW2 idx₁ := congrArg Prod.snd hidx
      rcases lt_trichotomy idx₁.1.val idx₂.1.val with hlt | heq | hgt
      · have h1 := hmk_lt idx₂ ⟨idx₁.1.val, by omega⟩ hlt
        rw [hw1, hw2] at h1
        obtain ⟨ha, hb⟩ := hmk_at idx₁; have hv := congrArg Fin.val h1; omega
      · obtain ⟨ha1, hb1⟩ := hmk_at idx₁; obtain ⟨ha2, hb2⟩ := hmk_at idx₂
        have hi : (⟨idx₁.1.val, by omega⟩ : Fin d) = ⟨idx₂.1.val, by omega⟩ := by apply Fin.ext; exact heq
        have hv : (mkW2 idx₂ ⟨idx₂.1.val, by omega⟩).val = (mkW1 idx₁ ⟨idx₁.1.val, by omega⟩).val := by
          rw [← hi]; exact congrArg (fun f => (f ⟨idx₁.1.val, by omega⟩).val) hw1
        omega
      · have h1 := hmk_lt idx₁ ⟨idx₂.1.val, by omega⟩ hgt
        rw [← hw1, ← hw2] at h1
        obtain ⟨ha, hb⟩ := hmk_at idx₂; have hv := congrArg Fin.val h1; omega
    -- Step 3: Restrict ∑_{z : W × W} to S_diag ∪ S_fwd ∪ S_bwd!
    have hsub_ge :
        (∑ z ∈ S_diag, wt z.1 * wt z.2) +
        (∑ z ∈ S_fwd, wt z.1 * wt z.2) +
        (∑ z ∈ S_bwd, wt z.1 * wt z.2) ≤
        ∑ z : W × W, if endpt z.1 = endpt z.2 then wt z.1 * wt z.2 else 0 := by
      have hdisj_union : Disjoint (S_diag ∪ S_fwd) S_bwd := Finset.disjoint_union_left.mpr ⟨hdisj_db, hdisj_fb⟩
      have hrew :
          (∑ z ∈ S_diag, wt z.1 * wt z.2) +
          (∑ z ∈ S_fwd, wt z.1 * wt z.2) +
          (∑ z ∈ S_bwd, wt z.1 * wt z.2) =
          ∑ z ∈ (S_diag ∪ S_fwd) ∪ S_bwd, if endpt z.1 = endpt z.2 then wt z.1 * wt z.2 else 0 := by
        rw [Finset.sum_union hdisj_union, Finset.sum_union hdisj_df]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun z hz => ?_
          simp only [S_diag, Finset.mem_image] at hz; obtain ⟨w, _, rfl⟩ := hz
          simp only [↓reduceIte]
        · refine Finset.sum_congr rfl fun z hz => ?_
          simp only [S_fwd, Finset.mem_image] at hz; obtain ⟨idx, _, rfl⟩ := hz
          dsimp only [collPair]; simp only [hcoll_eq idx, ↓reduceIte]
        · refine Finset.sum_congr rfl fun z hz => ?_
          simp only [S_bwd, Finset.mem_image] at hz; obtain ⟨idx, _, rfl⟩ := hz
          simp only [(hcoll_eq idx).symm, ↓reduceIte]
      rw [hrew]
      exact Finset.sum_le_univ_sum_of_nonneg fun z => by
        split_ifs; exact mul_nonneg (hwt_nn z.1) (hwt_nn z.2); exact le_rfl
    -- Step 4: Evaluate the 3 sums explicitly!
    have hgeom_B : ∀ N : ℕ,
        ∑ v : Fin N, (p * r ^ v.val) ^ 2 = p * (1 - r ^ (2 * N)) / (2 - p) := by
      intro N
      rw [Fin.sum_univ_eq_sum_range (fun v => (p * r ^ v) ^ 2)]
      have hterm : ∀ v : ℕ, (p * r ^ v) ^ 2 = p ^ 2 * (r ^ 2) ^ v := by
        intro v; rw [mul_pow, ← pow_mul, mul_comm v 2, pow_mul]
      simp_rw [hterm, ← Finset.mul_sum]
      have hr2_ne : r ^ 2 ≠ 1 := by linarith [pow_lt_one₀ hr0.le hr1 (by decide : 2 ≠ 0)]
      rw [geom_sum_eq hr2_ne, ← pow_mul]
      have hr21_ne : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2_ne
      field_simp [hr21_ne, h2p_pos.ne']
      have hp_eq : p = 1 - r := by dsimp only [r]; ring
      rw [hp_eq]; ring
    have hgeom_r2 : ∑ v : Fin B, (r ^ 2) ^ v.val = (1 - r ^ (2 * B)) / (p * (2 - p)) := by
      rw [Fin.sum_univ_eq_sum_range (fun v => (r ^ 2) ^ v)]
      have hr2_ne : r ^ 2 ≠ 1 := by linarith [pow_lt_one₀ hr0.le hr1 (by decide : 2 ≠ 0)]
      rw [geom_sum_eq hr2_ne, ← pow_mul]
      have hr21_ne : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2_ne
      field_simp [hr21_ne, hp0.ne', h2p_pos.ne']
      have hp_eq : p = 1 - r := by dsimp only [r]; ring
      rw [hp_eq]; ring
    have hsum_diag : ∑ z ∈ S_diag, wt z.1 * wt z.2 =
        (p * (1 - r ^ (2 * (B + 3))) / (2 - p)) ^ d := by
      have hinj : Set.InjOn (fun w : W => (w, w)) (Finset.univ : Finset W) :=
        fun _ _ _ _ h => congrArg Prod.fst h
      rw [Finset.sum_image hinj]
      have hsq : ∀ w : W, wt w * wt w = ∏ i : Fin d, (p * r ^ (w i).val) ^ 2 := by
        intro w; unfold wt; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => (sq _).symm
      simp_rw [hsq]
      rw [← Fintype.prod_sum (fun (_ : Fin d) (v : Fin (B + 3)) => (p * r ^ v.val) ^ 2),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, hgeom_B (B + 3)]
    have hsum_bwd_eq_fwd : ∑ z ∈ S_bwd, wt z.1 * wt z.2 = ∑ z ∈ S_fwd, wt z.1 * wt z.2 := by
      have hinj1 : Set.InjOn collPair (Finset.univ : Finset Idx) := fun a _ b _ h => hcoll_inj h
      have hinj2 : Set.InjOn (fun idx => (mkW2 idx, mkW1 idx)) (Finset.univ : Finset Idx) := by
        intro a _ b _ h
        exact hcoll_inj (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      rw [Finset.sum_image hinj1, Finset.sum_image hinj2]
      exact Finset.sum_congr rfl fun idx _ => mul_comm _ _
    have hsum_fwd : ∑ z ∈ S_fwd, wt z.1 * wt z.2 =
        (p ^ 3 * r ^ 3 / (2 - p)) * (1 - r ^ (2 * B)) *
          ∑ j ∈ Finset.range (d - 1),
            (p ^ 2) ^ j * (p * (1 - r ^ (2 * (B + 3))) / (2 - p)) ^ (d - 2 - j) := by
      have hinj1 : Set.InjOn collPair (Finset.univ : Finset Idx) := fun a _ b _ h => hcoll_inj h
      rw [Finset.sum_image hinj1, Fintype.sum_sigma]
      have hterm_j : ∀ j : Fin (d - 1),
          ∑ vu : Fin B × (Fin (d - 2 - j.val) → Fin (B + 3)),
            wt (mkW1 ⟨j, vu⟩) * wt (mkW2 ⟨j, vu⟩) =
          (p ^ 3 * r ^ 3 / (2 - p)) * (1 - r ^ (2 * B)) *
            ((p ^ 2) ^ j.val * (p * (1 - r ^ (2 * (B + 3))) / (2 - p)) ^ (d - 2 - j.val)) := by
        intro j
        rw [Fintype.sum_prod_type]
        have hwt_prod : ∀ (v : Fin B) (u : Fin (d - 2 - j.val) → Fin (B + 3)),
            wt (mkW1 ⟨j, v, u⟩) * wt (mkW2 ⟨j, v, u⟩) =
              ((p ^ 2) ^ j.val * (p ^ 4 * r ^ 3)) * (r ^ 2) ^ v.val *
                ∏ k : Fin (d - 2 - j.val), (p * r ^ (u k).val) ^ 2 := by
          intro v u
          unfold wt
          rw [← Finset.prod_mul_distrib, fin_prod_split_at_pair d j.val (by omega)]
          have hp_pre : ∏ k : Fin j.val,
              (p * r ^ (mkW1 ⟨j, v, u⟩ ⟨k.val, by omega⟩).val *
                (p * r ^ (mkW2 ⟨j, v, u⟩ ⟨k.val, by omega⟩).val)) = (p ^ 2) ^ j.val := by
            have hpt : ∀ k : Fin j.val,
                p * r ^ (mkW1 ⟨j, v, u⟩ ⟨k.val, by omega⟩).val *
                  (p * r ^ (mkW2 ⟨j, v, u⟩ ⟨k.val, by omega⟩).val) = p ^ 2 := by
              intro k; dsimp only [mkW1, mkW2]; split_ifs <;> try omega
              ring
            simp_rw [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hp_j :
              p * r ^ (mkW1 ⟨j, v, u⟩ ⟨j.val, by omega⟩).val *
                (p * r ^ (mkW2 ⟨j, v, u⟩ ⟨j.val, by omega⟩).val) = p ^ 2 * r := by
            dsimp only [mkW1, mkW2]; split_ifs <;> try omega
            ring
          have hp_j1 :
              p * r ^ (mkW1 ⟨j, v, u⟩ ⟨j.val + 1, by omega⟩).val *
                (p * r ^ (mkW2 ⟨j, v, u⟩ ⟨j.val + 1, by omega⟩).val) = p ^ 2 * r ^ 2 * (r ^ 2) ^ v.val := by
            dsimp only [mkW1, mkW2]; split_ifs <;> try omega
            dsimp only
            rw [pow_add, show (r ^ 2) ^ v.val = r ^ v.val * r ^ v.val by rw [← pow_mul, two_mul, pow_add]]
            ring
          have hp_suf : ∏ k : Fin (d - 2 - j.val),
              (p * r ^ (mkW1 ⟨j, v, u⟩ ⟨j.val + 2 + k.val, by omega⟩).val *
                (p * r ^ (mkW2 ⟨j, v, u⟩ ⟨j.val + 2 + k.val, by omega⟩).val)) =
              ∏ k : Fin (d - 2 - j.val), (p * r ^ (u k).val) ^ 2 := by
            refine Finset.prod_congr rfl fun k _ => ?_
            dsimp only [mkW1, mkW2]; split_ifs <;> try omega
            have hk : (⟨j.val + 2 + k.val - (j.val + 2), by omega⟩ : Fin (d - 2 - j.val)) = k := by
              apply Fin.ext; dsimp only; omega
            rw [hk, sq]
          rw [hp_pre, hp_j, hp_j1, hp_suf]; ring
        simp_rw [hwt_prod, ← Finset.mul_sum, ← Finset.sum_mul,
          ← Fintype.prod_sum (fun (_ : Fin (d - 2 - j.val)) (v : Fin (B + 3)) => (p * r ^ v.val) ^ 2),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, hgeom_B (B + 3), ← Finset.mul_sum,
          hgeom_r2]
        field_simp [hp0.ne', h2p_pos.ne']
      dsimp only [collPair]
      simp_rw [hterm_j, ← Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => (p ^ 2) ^ j * (p * (1 - r ^ (2 * (B + 3))) / (2 - p)) ^ (d - 2 - j))]
    -- Step 5: Multiply by 3^(m+d) = 3^m * 3^d and match apCriticalityLambda 3 p = 3p/(2-p)!
    have hcomb := le_trans hsub_ge hsq_ge
    rw [hsum_diag, hsum_bwd_eq_fwd, hsum_fwd] at hcomb
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ ((3 ^ (m + d) : ℕ) : ℝ))
    refine le_trans (le_of_eq ?_) hmul
    have h3md : ((3 ^ (m + d) : ℕ) : ℝ) = ((3 ^ m : ℕ) : ℝ) * (3 : ℝ) ^ d := by
      rw [pow_add, Nat.cast_mul, Nat.cast_pow]; norm_num
    rw [h3md]
    have hlam : apCriticalityLambda 3 p = 3 * p / (2 - p) := by unfold apCriticalityLambda; ring
    have hdiag_scale :
        (3 : ℝ) ^ d * (p * (1 - r ^ (2 * (B + 3))) / (2 - p)) ^ d =
          (apCriticalityLambda 3 p * (1 - r ^ (2 * (B + 3)))) ^ d := by
      rw [← mul_pow, hlam]; congr 1; ring
    have hcoll_scale :
        (3 : ℝ) ^ d * (2 * ((p ^ 3 * r ^ 3 / (2 - p)) * (1 - r ^ (2 * B)) *
          ∑ j ∈ Finset.range (d - 1),
            (p ^ 2) ^ j * (p * (1 - r ^ (2 * (B + 3))) / (2 - p)) ^ (d - 2 - j))) =
        (18 * p ^ 3 * r ^ 3 / (2 - p)) * (1 - r ^ (2 * B)) *
          ∑ j ∈ Finset.range (d - 1),
            (3 * p ^ 2) ^ j * (apCriticalityLambda 3 p * (1 - r ^ (2 * (B + 3)))) ^ (d - 2 - j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have h3split : (3 : ℝ) ^ d = 9 * (3 : ℝ) ^ j * (3 : ℝ) ^ (d - 2 - j) := by
        have hsum : d = 2 + j + (d - 2 - j) := by omega
        conv_lhs => rw [hsum]
        rw [pow_add, pow_add]; norm_num
      rw [h3split, hlam, mul_pow (3 : ℝ) (p ^ 2) j]
      have hpow_d2 : (3 : ℝ) ^ (d - 2 - j) * (p * (1 - r ^ (2 * (B + 3))) / (2 - p)) ^ (d - 2 - j) =
          (3 * p / (2 - p) * (1 - r ^ (2 * (B + 3)))) ^ (d - 2 - j) := by
        rw [← mul_pow]; congr 1; ring
      calc 9 * (3 : ℝ) ^ j * (3 : ℝ) ^ (d - 2 - j) *
            (2 * ((p ^ 3 * r ^ 3 / (2 - p)) * (1 - r ^ (2 * B)) *
              ((p ^ 2) ^ j * (p * (1 - r ^ (2 * (B + 3))) / (2 - p)) ^ (d - 2 - j))))
          = (18 * p ^ 3 * r ^ 3 / (2 - p)) * (1 - r ^ (2 * B)) *
              ((3 : ℝ) ^ j * (p ^ 2) ^ j *
                ((3 : ℝ) ^ (d - 2 - j) * (p * (1 - r ^ (2 * (B + 3))) / (2 - p)) ^ (d - 2 - j))) := by ring
        _ = _ := by rw [hpow_d2]
    calc ((apCriticalityLambda 3 p * (1 - r ^ (2 * (B + 3)))) ^ d +
            (18 * p ^ 3 * r ^ 3 / (2 - p)) * (1 - r ^ (2 * B)) *
              ∑ j ∈ Finset.range (d - 1),
                (3 * p ^ 2) ^ j * (apCriticalityLambda 3 p * (1 - r ^ (2 * (B + 3)))) ^ (d - 2 - j)) *
            ((3 ^ m : ℕ) : ℝ)
        = ((3 ^ m : ℕ) : ℝ) *
            ((3 : ℝ) ^ d * (p * (1 - r ^ (2 * (B + 3))) / (2 - p)) ^ d +
              (3 : ℝ) ^ d * (2 * ((p ^ 3 * r ^ 3 / (2 - p)) * (1 - r ^ (2 * B)) *
                ∑ j ∈ Finset.range (d - 1),
                  (p ^ 2) ^ j * (p * (1 - r ^ (2 * (B + 3))) / (2 - p)) ^ (d - 2 - j)))) := by
          rw [hdiag_scale, hcoll_scale]; ring
      _ = _ := by ring
  -- Take B → ∞!
  have hr2_lt1 : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
  have ht_r2B : Tendsto (fun B : ℕ => r ^ (2 * B)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hr0.le 2) hr2_lt1
    simpa only [pow_mul] using h
  have ht_1B : Tendsto (fun B : ℕ => 1 - r ^ (2 * B)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub ht_r2B
  have ht_1B3 : Tendsto (fun B : ℕ => 1 - r ^ (2 * (B + 3))) atTop (𝓝 1) :=
    ht_1B.comp (tendsto_add_atTop_nat 3)
  have ht_lam : Tendsto (fun B : ℕ => apCriticalityLambda 3 p * (1 - r ^ (2 * (B + 3)))) atTop
      (𝓝 (apCriticalityLambda 3 p)) := by
    simpa only [mul_one] using tendsto_const_nhds.mul ht_1B3
  have ht_sum : Tendsto
      (fun B : ℕ => ∑ j ∈ Finset.range (d - 1),
        (3 * p ^ 2) ^ j * (apCriticalityLambda 3 p * (1 - r ^ (2 * (B + 3)))) ^ (d - 2 - j))
      atTop
      (𝓝 (∑ j ∈ Finset.range (d - 1), (3 * p ^ 2) ^ j * apCriticalityLambda 3 p ^ (d - 2 - j))) := by
    have haux : ∀ N : ℕ, Tendsto
        (fun B : ℕ => ∑ j ∈ Finset.range N,
          (3 * p ^ 2) ^ j * (apCriticalityLambda 3 p * (1 - r ^ (2 * (B + 3)))) ^ (d - 2 - j))
        atTop
        (𝓝 (∑ j ∈ Finset.range N, (3 * p ^ 2) ^ j * apCriticalityLambda 3 p ^ (d - 2 - j))) := by
      intro N
      induction N with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact tendsto_const_nhds
      | succ N ihN =>
          simp_rw [Finset.sum_range_succ]
          exact ihN.add (tendsto_const_nhds.mul (ht_lam.pow _))
    exact haux (d - 1)
  have ht_full : Tendsto
      (fun B : ℕ =>
        ((apCriticalityLambda 3 p * (1 - r ^ (2 * (B + 3)))) ^ d +
          (18 * p ^ 3 * r ^ 3 / (2 - p)) * (1 - r ^ (2 * B)) *
            ∑ j ∈ Finset.range (d - 1),
              (3 * p ^ 2) ^ j * (apCriticalityLambda 3 p * (1 - r ^ (2 * (B + 3)))) ^ (d - 2 - j)) *
          ((3 ^ m : ℕ) : ℝ))
      atTop
      (𝓝 ((apCriticalityLambda 3 p ^ d +
        (18 * p ^ 3 * r ^ 3 / (2 - p)) *
          ∑ j ∈ Finset.range (d - 1),
            (3 * p ^ 2) ^ j * apCriticalityLambda 3 p ^ (d - 2 - j)) * ((3 ^ m : ℕ) : ℝ))) := by
    have h1 := ht_lam.pow d
    have h2 : Tendsto (fun B : ℕ => (18 * p ^ 3 * r ^ 3 / (2 - p)) * (1 - r ^ (2 * B))) atTop
        (𝓝 (18 * p ^ 3 * r ^ 3 / (2 - p))) := by
      simpa only [mul_one] using tendsto_const_nhds.mul ht_1B
    exact ((h1.add (h2.mul ht_sum)).mul tendsto_const_nhds)
  exact le_of_tendsto ht_full (Eventually.of_forall hfin)

/-- **CRITICAL COLLATZ `p = 1/2` ALL-`d` (`∀ d ≥ 2`) EXACT `7/4 - (3/4)^d` LOWER BOUND & COMPLETE
POSITIVE-CONE LASOTA–YORKE IMPOSSIBILITY BARRIER #7 (`[IX1C]`)**:
1. For EVERY `d ≥ 2` AND EVERY `m : ℕ`:
   **`3^(m+d) ∑ (markovOpPIter (1/2) m d δ_{-1})^2 ≥ (7 / 4 - (3 / 4)^d) · 3^m`**
   (exact values: `d = 2 → 19/16`, `d = 3 → 85/64`, `d = 4 → 367/256`, strictly increasing `→ 7/4`!).
2. For EVERY `d ≥ 2`, EVERY `θ < 7 / 4 - (3 / 4)^d` (in particular EVERY `θ ≤ 1` and EVERY `θ < 19/16`!),
   and EVERY `C : ℝ`, there exist `m : ℕ` and a probability measure `μ` (`≥ 0`, `∑ = 1`) such that
   `3^(m+d) ∑ (markovOpPIter (1/2) m d μ)^2 > θ · (3^m ∑ μ^2) + C`!
3. Together with `no_one_step_positive_cone_lasota_yorke_all_p`, **EVERY `d ≥ 1` (`d = 1` AND ALL `d ≥ 2`)**
   has ZERO positive-cone Lasota–Yorke `L^2` contraction for ANY `θ ≤ 1` and ANY `C : ℝ`! -/
theorem delta_neg_one_critical_half_all_d_and_no_lasota_yorke :
    (∀ d : ℕ, 2 ≤ d → ∀ m : ℕ,
      ((7 / 4 : ℝ) - (3 / 4 : ℝ) ^ d) * ((3 ^ m : ℕ) : ℝ) ≤
      ((3 ^ (m + d) : ℕ) : ℝ) *
        ∑ x : ZMod (3 ^ (m + d)),
          (markovOpPIter (1 / 2) m d (fun y : ZMod (3 ^ m) => if y = -1 then 1 else 0) x) ^ 2) ∧
    ((7 / 4 : ℝ) - (3 / 4 : ℝ) ^ 2 = 19 / 16 ∧
     (7 / 4 : ℝ) - (3 / 4 : ℝ) ^ 3 = 85 / 64 ∧
     (7 / 4 : ℝ) - (3 / 4 : ℝ) ^ 4 = 367 / 256) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ {θ : ℝ}, θ < (7 / 4 : ℝ) - (3 / 4 : ℝ) ^ d → ∀ C : ℝ,
      ∃ (m : ℕ) (μ : ZMod (3 ^ m) → ℝ),
        (∀ y, 0 ≤ μ y) ∧ (∑ y, μ y = 1) ∧
        θ * (((3 ^ m : ℕ) : ℝ) * ∑ y, (μ y) ^ 2) + C <
          ((3 ^ (m + d) : ℕ) : ℝ) * ∑ x, (markovOpPIter (1 / 2) m d μ x) ^ 2) ∧
    (∀ d : ℕ, 1 ≤ d → ∀ {θ : ℝ}, θ ≤ 1 → ∀ C : ℝ,
      ∃ (m : ℕ) (μ : ZMod (3 ^ m) → ℝ),
        (∀ y, 0 ≤ μ y) ∧ (∑ y, μ y = 1) ∧
        θ * (((3 ^ m : ℕ) : ℝ) * ∑ y, (μ y) ^ 2) + C <
          ((3 ^ (m + d) : ℕ) : ℝ) * ∑ x, (markovOpPIter (1 / 2) m d μ x) ^ 2) := by
  have hhalf_lb : ∀ d : ℕ, 2 ≤ d → ∀ m : ℕ,
      ((7 / 4 : ℝ) - (3 / 4 : ℝ) ^ d) * ((3 ^ m : ℕ) : ℝ) ≤
      ((3 ^ (m + d) : ℕ) : ℝ) *
        ∑ x : ZMod (3 ^ (m + d)),
          (markovOpPIter (1 / 2) m d (fun y : ZMod (3 ^ m) => if y = -1 then 1 else 0) x) ^ 2 := by
    intro d hd m
    have h := delta_neg_one_all_d_l2_lower_bound (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) d hd m
    have hlam : apCriticalityLambda 3 (1 / 2) = 1 := by unfold apCriticalityLambda; norm_num
    rw [hlam, one_pow] at h
    have hsum_eq :
        ∑ j ∈ Finset.range (d - 1), (3 * ((1 / 2 : ℝ) ^ 2)) ^ j * (1 : ℝ) ^ (d - 2 - j) =
          4 * (1 - (3 / 4 : ℝ) ^ (d - 1)) := by
      have hrew : ∀ j ∈ Finset.range (d - 1),
          (3 * ((1 / 2 : ℝ) ^ 2)) ^ j * (1 : ℝ) ^ (d - 2 - j) = (3 / 4 : ℝ) ^ j := by
        intro j _; rw [one_pow, mul_one]; norm_num
      rw [Finset.sum_congr rfl hrew, geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
      ring
    rw [hsum_eq] at h
    have hcoeff :
        (1 : ℝ) + 18 * (1 / 2 : ℝ) ^ 3 * (1 - 1 / 2 : ℝ) ^ 3 / (2 - 1 / 2 : ℝ) *
          (4 * (1 - (3 / 4 : ℝ) ^ (d - 1))) = 7 / 4 - (3 / 4 : ℝ) ^ d := by
      have hpow : (3 / 4 : ℝ) ^ d = (3 / 4 : ℝ) ^ (d - 1) * (3 / 4 : ℝ) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      rw [hpow]; ring
    rw [hcoeff] at h
    exact h
  have hno_ly_ge2 : ∀ d : ℕ, 2 ≤ d → ∀ {θ : ℝ}, θ < (7 / 4 : ℝ) - (3 / 4 : ℝ) ^ d → ∀ C : ℝ,
      ∃ (m : ℕ) (μ : ZMod (3 ^ m) → ℝ),
        (∀ y, 0 ≤ μ y) ∧ (∑ y, μ y = 1) ∧
        θ * (((3 ^ m : ℕ) : ℝ) * ∑ y, (μ y) ^ 2) + C <
          ((3 ^ (m + d) : ℕ) : ℝ) * ∑ x, (markovOpPIter (1 / 2) m d μ x) ^ 2 := by
    intro d hd θ hθ C
    let gap : ℝ := ((7 / 4 : ℝ) - (3 / 4 : ℝ) ^ d) - θ
    have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (C / gap)
    have hm_lt : (m : ℝ) < ((3 ^ m : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_pow_self (by decide : 1 < 3)
    have hC_lt : C < gap * ((3 ^ m : ℕ) : ℝ) := by
      have h1 : C / gap < ((3 ^ m : ℕ) : ℝ) := lt_trans hm hm_lt
      have := (div_lt_iff₀ hgap_pos).mp h1; linarith
    let δ : ZMod (3 ^ m) → ℝ := fun y => if y = -1 then 1 else 0
    have hδ_nn : ∀ y, 0 ≤ δ y := fun y => by dsimp only [δ]; split_ifs <;> norm_num
    have hδ_sum : ∑ y : ZMod (3 ^ m), δ y = 1 := by
      dsimp only [δ]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hδ_l2 : ∑ y : ZMod (3 ^ m), (δ y) ^ 2 = 1 := by
      have hsq : ∀ y : ZMod (3 ^ m), (δ y) ^ 2 = δ y := fun y => by dsimp only [δ]; split_ifs <;> norm_num
      simp_rw [hsq]; exact hδ_sum
    refine ⟨m, δ, hδ_nn, hδ_sum, ?_⟩
    rw [hδ_l2, mul_one]
    have hbd := hhalf_lb d hd m
    dsimp only [gap] at hC_lt
    linarith
  refine ⟨hhalf_lb, ⟨by norm_num, by norm_num, by norm_num⟩, hno_ly_ge2, ?_⟩
  intro d hd θ hθ C
  by_cases hd1 : d = 1
  · subst hd1
    have hθ_lt : θ < sharpMod3Factor (1 / 2) := by rw [sharpMod3Factor_half]; linarith
    obtain ⟨m, μ, hnn, hsum, hlt⟩ := no_one_step_positive_cone_lasota_yorke_all_p
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hθ_lt C
    exact ⟨m + 1, μ, hnn, hsum, hlt⟩
  · have hd2 : 2 ≤ d := by omega
    have hpow_le : (3 / 4 : ℝ) ^ d ≤ (3 / 4 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hd2
    have hθ_lt : θ < (7 / 4 : ℝ) - (3 / 4 : ℝ) ^ d := by norm_num at hpow_le; linarith
    exact hno_ly_ge2 d hd2 hθ_lt C

/-- **SUPERCRITICAL ALL-`d` POSITIVE-CONE LASOTA–YORKE BARRIER (`∀ p ∈ [1/2, 1), ∀ d ≥ 2`)**:
For EVERY `p ∈ [1/2, 1)` and EVERY `d ≥ 2`, `δ_{-1}` strictly beats `1` with explicit margin
`ρ(p, d) > 1`, killing EVERY `d`-step positive-cone Lasota–Yorke inequality for ALL `θ ≤ 1`, ALL `C : ℝ`! -/
theorem no_all_d_positive_cone_lasota_yorke_supercritical {p : ℝ} (hp_ge : 1 / 2 ≤ p) (hp1 : p < 1)
    (d : ℕ) (hd : 2 ≤ d) {θ : ℝ} (hθ : θ ≤ 1) (C : ℝ) :
    ∃ (m : ℕ) (μ : ZMod (3 ^ m) → ℝ),
      (∀ y, 0 ≤ μ y) ∧ (∑ y, μ y = 1) ∧
      θ * (((3 ^ m : ℕ) : ℝ) * ∑ y, (μ y) ^ 2) + C <
        ((3 ^ (m + d) : ℕ) : ℝ) * ∑ x, (markovOpPIter p m d μ x) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < 1 - p := by linarith
  have h2p_pos : 0 < 2 - p := by linarith
  have hlam_ge1 : 1 ≤ apCriticalityLambda 3 p := by
    unfold apCriticalityLambda; rw [one_le_div h2p_pos]; linarith
  let ρ : ℝ := apCriticalityLambda 3 p ^ d +
    (18 * p ^ 3 * (1 - p) ^ 3 / (2 - p)) *
      ∑ j ∈ Finset.range (d - 1), (3 * p ^ 2) ^ j * apCriticalityLambda 3 p ^ (d - 2 - j)
  have hρ_gt1 : 1 < ρ := by
    have h1 : 1 ≤ apCriticalityLambda 3 p ^ d := one_le_pow₀ hlam_ge1
    have h0mem : 0 ∈ Finset.range (d - 1) := Finset.mem_range.mpr (by omega)
    have hsum_pos : 0 < ∑ j ∈ Finset.range (d - 1),
        (3 * p ^ 2) ^ j * apCriticalityLambda 3 p ^ (d - 2 - j) := by
      have hterm0 : 0 < (3 * p ^ 2) ^ 0 * apCriticalityLambda 3 p ^ (d - 2 - 0) := by
        rw [pow_zero, one_mul]; exact pow_pos (by linarith) _
      exact lt_of_lt_of_le hterm0
        (Finset.single_le_sum
          (f := fun j => (3 * p ^ 2) ^ j * apCriticalityLambda 3 p ^ (d - 2 - j))
          (fun j _ => mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) h0mem)
    have hcoll_pos : 0 < (18 * p ^ 3 * (1 - p) ^ 3 / (2 - p)) *
        ∑ j ∈ Finset.range (d - 1), (3 * p ^ 2) ^ j * apCriticalityLambda 3 p ^ (d - 2 - j) :=
      mul_pos (by positivity) hsum_pos
    dsimp only [ρ]; linarith
  let gap : ℝ := ρ - θ
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (C / gap)
  have hm_lt : (m : ℝ) < ((3 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 3)
  have hC_lt : C < gap * ((3 ^ m : ℕ) : ℝ) := by
    have := (div_lt_iff₀ hgap_pos).mp (lt_trans hm hm_lt); linarith
  let δ : ZMod (3 ^ m) → ℝ := fun y => if y = -1 then 1 else 0
  have hδ_nn : ∀ y, 0 ≤ δ y := fun y => by dsimp only [δ]; split_ifs <;> norm_num
  have hδ_sum : ∑ y : ZMod (3 ^ m), δ y = 1 := by
    dsimp only [δ]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hδ_l2 : ∑ y : ZMod (3 ^ m), (δ y) ^ 2 = 1 := by
    have hsq : ∀ y : ZMod (3 ^ m), (δ y) ^ 2 = δ y := fun y => by dsimp only [δ]; split_ifs <;> norm_num
    simp_rw [hsq]; exact hδ_sum
  refine ⟨m, δ, hδ_nn, hδ_sum, ?_⟩
  rw [hδ_l2, mul_one]
  have hbd := delta_neg_one_all_d_l2_lower_bound hp0 hp1 d hd m
  dsimp only [gap, ρ] at hC_lt; linarith

-- ============================================================================
-- §5. MASTER CAPSTONE (PHASE 25 PILLAR 1 WAVE 5)
-- ============================================================================

/-- **PHASE 25 PILLAR 1 WAVE 5 MASTER CAPSTONE**:
1. **Unconditional Sharp `9/7` Shell `L^2` Bound (`[IX1B]`)**:
   - `∀ p ∈ (0, 1), ∀ m ≥ 1: shellL2P p (m + 1) ≤ (3(1 - r + r^2) / (1 + r + r^2)) · shellL2P p m`
   - At critical `p = 1/2`: **`∀ n : ℕ, shellL2 (n + 1) ≤ (9 / 7) · shellL2 n`**!
2. **Exact Sharpness & `1`-Step Positive-Cone Lasota–Yorke Impossibility (`∀ p ∈ (0, 1)`)**:
   - `tFourOrbitMeasure p m K` saturates `sharpMod3Factor p > 1`, killing EVERY `1`-step
     positive-cone Lasota–Yorke inequality for ALL `p ∈ (0, 1)`, ALL `θ < sharpMod3Factor p`, ALL `C : ℝ`!
3. **Complete ALL-`d` (`∀ d ≥ 2`) Single-Delta `δ_{-1}` Exact Lower Bound & Positive-Cone Lasota–Yorke Barrier #7 (`[IX1C]`)**:
   - Exact ALL-`p`, ALL-`d ≥ 2`, ALL-`m` lower bound via disjoint `(1^j, 1, v+2, u) ↔ (1^j, 2, v, u)` collisions,
   - At critical `p = 1/2`: **`≥ (7/4 - (3/4)^d) · 3^m`** (`d = 2 → 19/16`, `d = 3 → 85/64`, `d = 4 → 367/256`),
   - Complete ALL-`d` (`∀ d ≥ 1`, `d = 1` AND ALL `d ≥ 2`) positive-cone Lasota–Yorke impossibility for ALL `θ ≤ 1, C : ℝ`! -/
theorem wall_one_sharp_nine_sevenths_bound_and_all_d_positive_cone_lasota_yorke_barrier_master :
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ m : ℕ, 1 ≤ m →
      shellL2P p (m + 1) ≤ sharpMod3Factor p * shellL2P p m) ∧
    (∀ n : ℕ, shellL2 (n + 1) ≤ (9 / 7 : ℝ) * shellL2 n) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ {θ : ℝ}, θ < sharpMod3Factor p → ∀ C : ℝ,
      ∃ (m : ℕ) (μ : ZMod (3 ^ (m + 1)) → ℝ),
        (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x = 1) ∧
        θ * (((3 ^ (m + 1) : ℕ) : ℝ) * ∑ y, (μ y) ^ 2) + C <
          ((3 ^ (m + 2) : ℕ) : ℝ) * ∑ x, (markovOpP p (m + 1) μ x) ^ 2) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ m : ℕ,
      ((7 / 4 : ℝ) - (3 / 4 : ℝ) ^ d) * ((3 ^ m : ℕ) : ℝ) ≤
      ((3 ^ (m + d) : ℕ) : ℝ) *
        ∑ x : ZMod (3 ^ (m + d)),
          (markovOpPIter (1 / 2) m d (fun y : ZMod (3 ^ m) => if y = -1 then 1 else 0) x) ^ 2) ∧
    (∀ d : ℕ, 1 ≤ d → ∀ {θ : ℝ}, θ ≤ 1 → ∀ C : ℝ,
      ∃ (m : ℕ) (μ : ZMod (3 ^ m) → ℝ),
        (∀ y, 0 ≤ μ y) ∧ (∑ y, μ y = 1) ∧
        θ * (((3 ^ m : ℕ) : ℝ) * ∑ y, (μ y) ^ 2) + C <
          ((3 ^ (m + d) : ℕ) : ℝ) * ∑ x, (markovOpPIter (1 / 2) m d μ x) ^ 2) :=
  ⟨shellL2P_sharp_mod3_upper_bound_and_critical_nine_sevenths.1,
   shellL2P_sharp_mod3_upper_bound_and_critical_nine_sevenths.2,
   fun {_p} hp0 hp1 {_θ} hθ C => no_one_step_positive_cone_lasota_yorke_all_p hp0 hp1 hθ C,
   delta_neg_one_critical_half_all_d_and_no_lasota_yorke.1,
   delta_neg_one_critical_half_all_d_and_no_lasota_yorke.2.2.2⟩

end WallOneSharpNineSeventhsBoundAndAllDPositiveConeLasotaYorkeBarrier
end
