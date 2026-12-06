module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Collatz.WallOneTwoAdicCollisionClassificationTwoStepTraceBarrierAndSubcriticalPhase

@[expose] public section

/-!
# Phase 25 Pillar 1 Wave 2 — Exact Mod-3 `L^q` Law & Unconditional Exact `q = 2` `L^q` Sharpness, Weighted 1-Step Fourier Barrier, ALL-`d` Operator-Norm Illusion Theorem, & Subcritical `p < 1/2` Shifted `V ≥ 0` Blowup Shockwave

Pure deep Wall-1 operator and `3`-adic density theory (ZERO prime tables, ZERO `4ℤ` witness ladders):

1. **§1 Exact `syrMeasureP (1/2) = syrMeasure`, Mod-`3` `1 : (1 - p)^q` Energy Law (`[IR1D]`), &
   Unconditional Exact `q = 2` `L^q` Sharpness + `p_∞^* = 1/3` `L^∞` Threshold (`[IS1C]`)**:
   - `syrMeasureP_half_eq_syrMeasure`: Exact identification `syrMeasureP (1 / 2) m z = syrMeasure m z`.
   - `syrMeasureP_mod3_zero_eq_zero`, `syrMeasureP_mod3_one_eq_mul_two`, and **`syrMeasureP_mod3_lq_ratio`**:
     `∑_{x ≡ 1 mod 3} (μ_{m+1}^{(p)}(x))^q = (1 - p)^q · ∑_{y ≡ 2 mod 3} (μ_{m+1}^{(p)}(y))^q`
     (specializing at `p = 1/2, q = 2` to the exact `1 : 4` Mod-3 `L^2` Energy Law!).
   - `syrDensMoment_eq_syrMeasure_lq`: Exact bridge `syrDensMoment n q = (3 / (2^q + 1)) · 3^{(q-1)(n+1)} ∑_z (μ_{n+1}(z))^q`.
   - **`syrMeasureP_lq_ge_lambdaQ_pow`**: By superadditivity alone, for EVERY `p ∈ (0, 1)`, `q ≥ 1`, `m`:
     `3^{(q - 1) m} ∑_z (μ_m^{(p)}(z))^q ≥ Λ_q(3, p)^m` where `Λ_q(3, p) = 3^{q - 1} p^q / (1 - (1 - p)^q)`.
   - **`lambdaQ_half_trichotomy`** & **`syrDensMoment_exact_q_gt_two_exponential_blowup`**:
     By strict convexity of `exp`, `Λ_q(3, 1/2) = 3^{q - 1} / (2^q - 1)` is `< 1` on `(1, 2)`, `= 1` at `q = 2`,
     and **STRICTLY `> 1` FOR EVERY `q > 2`**, proving UNCONDITIONALLY that Tao's `syrDensMoment n q → +∞`
     exponentially for EVERY `q > 2` (exact `q = 2` sharpness matching Stage 304/443's `∀ q ∈ (1, 2)` bound!).
   - **`syrMeasureP_linf_neg_one_ge_three_p_pow`**: Exact `L^∞` spike `(3 * p)^m ≤ 3^m * syrMeasureP p m (-1)`
     yielding exponential `L^∞` blowup for ALL `p > 1 / 3` (`p_∞^* = 1 / 3`).

2. **§2 Weighted `1`-Step Diagonal Fourier Barrier at `p = 1 / 2` (`[IR1B]`)**:
   - `fourierDiagOp`: diagonal multiplier in the `dftL` basis.
   - `fourierDiagOp_shiftVec_norm_sq`: exact shift-invariance `‖W (shiftVec k g)‖_2^2 = ‖W g‖_2^2`.
   - **`weighted_one_step_fourier_barrier`**: NO uniformly comparable family of diagonal Fourier weights
     `0 < c ≤ ‖w_n(k)‖ ≤ C` can contract `shellOp n` in `L^2` (since it would identically bound the
     exponentially blowing-up `shiftedShellOp n` from Stage 486!).

3. **§3 THE ALL-`d` OPERATOR-NORM ILLUSION THEOREM (`[IR1B]`, `∀ p ∈ (0, 1), ∀ d ≥ 1`)**:
   - Exact convolution representation `shellOpP_eq_conv`, exact `L^∞` contraction `shellOpP_norm_le_sup`,
     geometric `ρ = 1 - p/2` tail-envelope bound, causal flat-pulse deficit bound `∑_{t < W} (1 - g_j(t)) ≤ j / p`,
     and exact `3`-adic 3-block phase asymptotics via `four_pow_three_pow_lte`.
   - **`all_d_operator_norm_illusion_theorem`**: For EVERY `p ∈ (0, 1)`, EVERY `d ≥ 1`, and EVERY `ε > 0`,
     there exists `N₀` such that for ALL `n ≥ N₀`, there exists nonzero `f` with
     `‖A_{n+d-1}^{(p)} ⋯ A_n^{(p)} f‖_2^2 ≥ (3/2 + 3 p^2 / (2 (2 - p)^2) - ε) ‖f‖_2^2`
     (and strictly `> (3 / 2) ‖f‖_2^2 > ‖f‖_2^2` unconditionally!).

4. **§4 SUBCRITICAL SHIFTED `V ≥ 0` BLOWUP SHOCKWAVE (`p = 9993 / 20000 < 1/2`!) &
   GENERAL-`a` MERSENNE / RAMANUJAN-NAGELL `L = 4` COLLISION LAW (`[IR1C]`)**:
   - Constructive `shiftedSyrMeasureP p m`, exact `p`-parametric `L = 4` Family 1 + Family 2 collision
     lower bound `(Λ(3, p)^4 + 162 p^6 ((1 - p)^8 + (1 - p)^{12}) / (2 - p)^2)^q ≤ 3^{4q} ∑_z (μ̃_{4q}^{(p)}(z))^2`.
   - **`subcritical_shifted_v_ge_zero_exponential_blowup`**: At strictly subcritical `p = 9993 / 20000 < 1 / 2`
     where `Λ(3, p) < 1` AND `twoStepGramTraceP p n k / (2 · 3^n) < Λ(3, p)^2 < 1`, the shifted `V ≥ 0`
     measure STILL blows up exponentially (`→ +∞`)!
   - **`general_a_mersenne_and_five_len_four_collisions`**: Every Mersenne `a = 2^t - 1` (`t ≥ 2`) and
     Ramanujan-Nagell `a = 5` produces explicit `L = 4` shifted affine-map collisions on `ℚ`.
-/

namespace WallOneAllDOperatorNormIllusionSubcriticalShiftedBlowupAndExactLqSharpness

open scoped BigOperators
open Filter Topology
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder
open WallOneGeneralizedAPCriticalityOperatorNormIllusionAndFiftyOnePointLadder
open WallOneUnitaryShiftGramBarrierRationalInjectivityAndFiftyTwoPointLadder
open WallOneTwoAdicCollisionClassificationTwoStepTraceBarrierAndSubcriticalPhase

-- ============================================================================
-- §1. EXACT `syrMeasureP (1/2) = syrMeasure`, MOD-3 `L^q` LAW (`[IR1D]`),
--     UNCONDITIONAL EXACT `q = 2` `L^q` SHARPNESS & `p = 1/3` `L^∞` (`[IS1C]`)
-- ============================================================================

private theorem two_pow_two_mul_three_pow_zmod (m : ℕ) :
    (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m) = 1 := by
  have h1 : (2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = -1 := two_pow_three_pow_eq_neg_one m
  calc (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m)
      = ((2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) ^ 2 := by rw [mul_comm, pow_mul]
    _ = (-1) ^ 2 := by rw [h1]
    _ = 1 := by norm_num

private theorem zmod_val_mod3_mul_two (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 = (2 * x.val) % 3 := by
  have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
  have hcast : ((2 : ZMod (3 ^ (m + 1))) * x) = ((2 * x.val : ℕ) : ZMod (3 ^ (m + 1))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]

private theorem zmod_val_mod3_pow_two_mul (m k : ℕ) (x : ZMod (3 ^ (m + 1))) :
    ((2 : ZMod (3 ^ (m + 1))) ^ k * x).val % 3 = (2 ^ k * x.val) % 3 := by
  have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
  have hcast : ((2 : ZMod (3 ^ (m + 1))) ^ k * x) = ((2 ^ k * x.val : ℕ) : ZMod (3 ^ (m + 1))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]

/-- Exact identification: at `p = 1 / 2`, the constructive finite-sum measure `syrMeasureP (1 / 2)`
equals Tao's `3`-adic Syracuse measure `syrMeasure` pointwise at EVERY level `m : ℕ` and residue `z`! -/
theorem syrMeasureP_half_eq_syrMeasure (m : ℕ) (z : ZMod (3 ^ m)) :
    syrMeasureP (1 / 2) m z = syrMeasure m z := by
  induction m with
  | zero =>
      have hz0 : z = 0 := Subsingleton.elim (α := ZMod 1) z 0
      subst hz0
      have hs0 : syrMeasure 0 0 = 1 := by
        have hsum := syrMeasure_sum_eq_one 0
        have h1 : ∑ y : ZMod (3 ^ 0), syrMeasure 0 y = syrMeasure 0 0 := by
          rw [Finset.sum_eq_single (0 : ZMod (3 ^ 0))]
          · intro b _ hb; exact absurd (Subsingleton.elim (α := ZMod 1) b 0) hb
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
      simp [syrMeasureP, hs0]
  | succ m ih =>
      let d : ZMod (3 ^ (m + 1)) → ℝ := fun x => syrMeasureP (1 / 2) (m + 1) x - syrMeasure (m + 1) x
      have hd_step : ∀ x : ZMod (3 ^ (m + 1)), d x = (1 / 2 : ℝ) * d (2 * x) := by
        intro x
        have hP := syrMeasureP_step_eq (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) m x
        have hT := syrMeasure_inv2_mul_eq m ((2 : ZMod (3 ^ (m + 1))) * x)
        have hinv : inv2ModThreePow (m + 1) * ((2 : ZMod (3 ^ (m + 1))) * x) = x := by
          rw [← mul_assoc, mul_comm (inv2ModThreePow (m + 1)) 2, two_mul_inv2ModThreePow, one_mul]
        rw [hinv] at hT
        have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rw [h12] at hP
        have hih_if :
            (1 / 2 : ℝ) *
              (if ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 = 1 then
                syrMeasureP (1 / 2) m ((((2 : ZMod (3 ^ (m + 1))) * x).val / 3 : ℕ) : ZMod (3 ^ m))
              else 0) =
            (if ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 = 1 then
              (1 / 2 : ℝ) * syrMeasure m ((((2 : ZMod (3 ^ (m + 1))) * x).val / 3 : ℕ) : ZMod (3 ^ m))
            else 0) := by
          split_ifs
          · rw [ih]
          · ring
        dsimp only [d]
        linarith
      have hd_pow : ∀ k : ℕ, ∀ x : ZMod (3 ^ (m + 1)),
          d x = (1 / 2 : ℝ) ^ k * d ((2 : ZMod (3 ^ (m + 1))) ^ k * x) := by
        intro k
        induction k with
        | zero => intro x; simp
        | succ k ihk =>
            intro x
            rw [hd_step x, ihk (2 * x), pow_succ' (1 / 2 : ℝ) k]
            have hmul : (2 : ZMod (3 ^ (m + 1))) ^ k * (2 * x) =
                (2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x := by
              rw [pow_succ (2 : ZMod (3 ^ (m + 1))) k]; ring
            rw [hmul]; ring
      have hper := hd_pow (2 * 3 ^ m) z
      rw [two_pow_two_mul_three_pow_zmod m, one_mul] at hper
      have hlt : (1 / 2 : ℝ) ^ (2 * 3 ^ m) < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
      have hdz : d z = 0 := by nlinarith
      exact sub_eq_zero.mp hdz

/-- Exact vanishing on the `0 (mod 3)` fiber: for EVERY `p ∈ (0, 1)`, `m : ℕ`, and `x ≡ 0 (mod 3)`,
`syrMeasureP p (m + 1) x = 0`! -/
theorem syrMeasureP_mod3_zero_eq_zero (p : ℝ) (m : ℕ) (x : ZMod (3 ^ (m + 1)))
    (hx : x.val % 3 = 0) : syrMeasureP p (m + 1) x = 0 := by
  unfold syrMeasureP
  have hsum : ∑ k ∈ Finset.range (2 * 3 ^ m),
      p * (1 - p) ^ k *
        (if ((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x).val % 3 = 1 then
          syrMeasureP p m ((((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x).val / 3 : ℕ) : ZMod (3 ^ m))
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hm : ((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x).val % 3 = 0 := by
      rw [zmod_val_mod3_pow_two_mul, Nat.mul_mod, hx]; simp
    have hne : ((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x).val % 3 ≠ 1 := by omega
    simp [hne]
  rw [hsum, mul_zero]

/-- Exact `(1 - p)` scaling linking the `1 (mod 3)` and `2 (mod 3)` fibers of `syrMeasureP p`:
for EVERY `p ∈ (0, 1)`, `m : ℕ`, and `x ≡ 1 (mod 3)`, `μ_{m+1}^{(p)}(x) = (1 - p) · μ_{m+1}^{(p)}(2 x)`! -/
theorem syrMeasureP_mod3_one_eq_mul_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (x : ZMod (3 ^ (m + 1))) (hx : x.val % 3 = 1) :
    syrMeasureP p (m + 1) x = (1 - p) * syrMeasureP p (m + 1) (2 * x) := by
  have h := syrMeasureP_step_eq hp0 hp1 m x
  have hm : ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 = 2 := by
    rw [zmod_val_mod3_mul_two, Nat.mul_mod, hx]
  have hne : ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 ≠ 1 := by omega
  simp only [hne, ↓reduceIte, mul_zero, add_zero] at h
  exact h

/-- **EXACT MOD-3 `1 : (1 - p)^q` `L^q` ENERGY LAW (`[IR1D]`)**:
For EVERY `p ∈ (0, 1)`, EVERY `m : ℕ`, and EVERY exponent `q > 0`:
1. `∑_{x ≡ 1 mod 3} (μ_{m+1}^{(p)}(x))^q = (1 - p)^q · ∑_{y ≡ 2 mod 3} (μ_{m+1}^{(p)}(y))^q`,
2. `∑_{z : ZMod (3^(m+1))} (μ_{m+1}^{(p)}(z))^q = (1 + (1 - p)^q) · ∑_{y ≡ 2 mod 3} (μ_{m+1}^{(p)}(y))^q`,
3. At `p = 1/2, q = 2`, **EXACT `1 : 4` MOD-3 `L^2` LAW**:
   `∑_{y ≡ 2 mod 3} (syrMeasure (m + 1) y)^2 = 4 · ∑_{x ≡ 1 mod 3} (syrMeasure (m + 1) x)^2`! -/
theorem syrMeasureP_mod3_lq_ratio {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    {q : ℝ} (hq : 0 < q) :
    (∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => x.val % 3 = 1),
        (syrMeasureP p (m + 1) x) ^ q =
      (1 - p) ^ q *
        ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun y => y.val % 3 = 2),
          (syrMeasureP p (m + 1) y) ^ q) ∧
    (∑ z : ZMod (3 ^ (m + 1)), (syrMeasureP p (m + 1) z) ^ q =
      (1 + (1 - p) ^ q) *
        ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun y => y.val % 3 = 2),
          (syrMeasureP p (m + 1) y) ^ q) := by
  have h1p0 : 0 ≤ 1 - p := by linarith
  have hratio :
      ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => x.val % 3 = 1),
        (syrMeasureP p (m + 1) x) ^ q =
      (1 - p) ^ q *
        ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun y => y.val % 3 = 2),
          (syrMeasureP p (m + 1) y) ^ q := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => (2 : ZMod (3 ^ (m + 1))) * x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [zmod_val_mod3_mul_two, Nat.mul_mod, hx]
    · intro x₁ _ x₂ _ h
      have h1 : inv2ModThreePow (m + 1) * (2 * x₁) = inv2ModThreePow (m + 1) * (2 * x₂) :=
        congrArg (inv2ModThreePow (m + 1) * ·) h
      simpa only [← mul_assoc, mul_comm (inv2ModThreePow (m + 1)) 2, two_mul_inv2ModThreePow,
        one_mul] using h1
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨inv2ModThreePow (m + 1) * y, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h2 : (2 : ZMod (3 ^ (m + 1))) * (inv2ModThreePow (m + 1) * y) = y := by
          rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
        have hm := zmod_val_mod3_mul_two m (inv2ModThreePow (m + 1) * y)
        rw [h2, hy] at hm
        omega
      · rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [syrMeasureP_mod3_one_eq_mul_two hp0 hp1 m x hx,
        Real.mul_rpow h1p0 (syrMeasureP_nonneg hp0 hp1 (m + 1) (2 * x))]
  refine ⟨hratio, ?_⟩
  let S0 := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun z => z.val % 3 = 0)
  let S1 := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun z => z.val % 3 = 1)
  let S2 := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun z => z.val % 3 = 2)
  have hpart : (Finset.univ : Finset (ZMod (3 ^ (m + 1)))) = S0 ∪ (S1 ∪ S2) := by
    ext z
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    omega
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2
    omega
  have hd012 : Disjoint S0 (S1 ∪ S2) := by
    rw [Finset.disjoint_left]
    intro z h0 h12
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at h0 h12
    omega
  have hsum0 : ∑ z ∈ S0, (syrMeasureP p (m + 1) z) ^ q = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [syrMeasureP_mod3_zero_eq_zero p m z hz, Real.zero_rpow hq.ne']
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hd012, Finset.sum_union hd12, hsum0, zero_add]
  dsimp only [S1, S2]
  rw [hratio]; ring

/-- Exact `1 : 4` Mod-3 `L^2` Energy Law for Tao's `syrMeasure` (`[IR1D]`):
`∑_{y ≡ 2 mod 3} (syrMeasure (m + 1) y)^2 = 4 · ∑_{x ≡ 1 mod 3} (syrMeasure (m + 1) x)^2`
and `syrMeasure (m + 1) z = 0` for all `z ≡ 0 (mod 3)`. -/
theorem syrMeasure_mod3_one_to_four_l2_law (m : ℕ) :
    (∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun y => y.val % 3 = 2),
        (syrMeasure (m + 1) y) ^ 2 =
      4 * ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => x.val % 3 = 1),
        (syrMeasure (m + 1) x) ^ 2) ∧
    (∀ z : ZMod (3 ^ (m + 1)), z.val % 3 = 0 → syrMeasure (m + 1) z = 0) := by
  have h := (syrMeasureP_mod3_lq_ratio (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) m (by norm_num : (0 : ℝ) < 2)).1
  have hcast2 : ∀ r : ℝ, r ^ (2 : ℝ) = r ^ (2 : ℕ) := fun r => Real.rpow_two r
  simp_rw [hcast2, syrMeasureP_half_eq_syrMeasure] at h
  refine ⟨by linarith, fun z hz => ?_⟩
  rw [← syrMeasureP_half_eq_syrMeasure]
  exact syrMeasureP_mod3_zero_eq_zero (1 / 2) m z hz

private theorem three_mul_zmod_add_two_val (n : ℕ) (i : ZMod (3 ^ n)) :
    ((3 : ZMod (3 ^ (n + 1))) * (i.val : ZMod (3 ^ (n + 1))) + 2).val = 3 * i.val + 2 := by
  have hlt : 3 * i.val + 2 < 3 ^ (n + 1) := by
    have hi : i.val < 3 ^ n := i.val_lt
    rw [pow_succ']
    omega
  have hcast : (3 : ZMod (3 ^ (n + 1))) * (i.val : ZMod (3 ^ (n + 1))) + 2 =
      ((3 * i.val + 2 : ℕ) : ZMod (3 ^ (n + 1))) := by
    push_cast; ring
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Exact bridge between Tao's normalized `L^q` moment `syrDensMoment n q = E[h_n^q]` and the full
`ZMod (3^(n+1))` `L^q` sum of `syrMeasure (n + 1)` (`∀ n : ℕ, ∀ q > 0`):
`syrDensMoment n q = (3 / (2^q + 1)) · 3^{(q - 1)(n + 1)} · ∑_z (syrMeasure (n + 1) z)^q`! -/
theorem syrDensMoment_eq_syrMeasure_lq (n : ℕ) {q : ℝ} (hq : 0 < q) :
    syrDensMoment n q =
      (3 / ((2 : ℝ) ^ q + 1)) * (3 : ℝ) ^ ((q - 1) * ((n + 1 : ℕ) : ℝ)) *
        ∑ z : ZMod (3 ^ (n + 1)), (syrMeasure (n + 1) z) ^ q := by
  have hS2 :
      ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun y => y.val % 3 = 2),
        (syrMeasure (n + 1) y) ^ q =
      ∑ i : ZMod (3 ^ n), (syrMeasure (n + 1) (3 * (i.val : ZMod (3 ^ (n + 1))) + 2)) ^ q := by
    refine (Finset.sum_bij (fun (i : ZMod (3 ^ n)) _ =>
        (3 : ZMod (3 ^ (n + 1))) * (i.val : ZMod (3 ^ (n + 1))) + 2) ?_ ?_ ?_ ?_).symm
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [three_mul_zmod_add_two_val n i]; omega
    · intro i₁ _ i₂ _ h
      have heq : (3 * (i₁.val : ZMod (3 ^ (n + 1))) + 2).val =
          (3 * (i₂.val : ZMod (3 ^ (n + 1))) + 2).val := congrArg ZMod.val h
      rw [three_mul_zmod_add_two_val n i₁, three_mul_zmod_add_two_val n i₂] at heq
      have hval : i₁.val = i₂.val := by omega
      exact ZMod.val_injective (3 ^ n) hval
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hy_lt : y.val < 3 ^ (n + 1) := y.val_lt
      have hdiv_lt : y.val / 3 < 3 ^ n := by
        have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
        omega
      refine ⟨((y.val / 3 : ℕ) : ZMod (3 ^ n)), Finset.mem_univ _, ?_⟩
      have hval_i : (((y.val / 3 : ℕ) : ZMod (3 ^ n)).val) = y.val / 3 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      rw [hval_i]
      have hdecomp : 3 * (y.val / 3) + 2 = y.val := by omega
      have hcast : ((3 * (y.val / 3) + 2 : ℕ) : ZMod (3 ^ (n + 1))) = y := by
        rw [hdecomp, ZMod.natCast_zmod_val]
      simpa using hcast
    · intro _ _; rfl
  have htot := (syrMeasureP_mod3_lq_ratio (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) n hq).2
  simp_rw [syrMeasureP_half_eq_syrMeasure] at htot
  rw [hS2] at htot
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12] at htot
  unfold syrDensMoment syrDens
  have hpull :
      ∑ i : ZMod (3 ^ n),
        ((3 / 2 : ℝ) * ((3 ^ n : ℕ) : ℝ) *
          syrMeasure (n + 1) (3 * (i.val : ZMod (3 ^ (n + 1))) + 2)) ^ q =
      ((3 / 2 : ℝ) * ((3 ^ n : ℕ) : ℝ)) ^ q *
        ∑ i : ZMod (3 ^ n),
          (syrMeasure (n + 1) (3 * (i.val : ZMod (3 ^ (n + 1))) + 2)) ^ q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Real.mul_rpow (by positivity) (syrMeasure_nonneg _ _)
  rw [hpull, htot]
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
  have h2q1_ne : (2 : ℝ) ^ q + 1 ≠ 0 := by linarith
  have hinv2 : (1 / 2 : ℝ) ^ q = ((2 : ℝ) ^ q)⁻¹ := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  have h32 : ((3 / 2 : ℝ) * ((3 ^ n : ℕ) : ℝ)) ^ q =
      (3 : ℝ) ^ q * ((2 : ℝ) ^ q)⁻¹ * (3 : ℝ) ^ (q * (n : ℝ)) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (by positivity),
      Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2) q,
      div_eq_mul_inv]
    congr 1
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (3 : ℝ) n,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm]
  have h3pow_eq : (((3 ^ n : ℕ) : ℝ)⁻¹) * ((3 : ℝ) ^ q * (3 : ℝ) ^ (q * (n : ℝ))) =
      3 * (3 : ℝ) ^ ((q - 1) * ((n + 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (3 : ℝ) n,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    have hrhs : 3 * (3 : ℝ) ^ ((q - 1) * ((n + 1 : ℕ) : ℝ)) =
        (3 : ℝ) ^ (1 + (q - 1) * ((n + 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
    rw [hrhs]
    congr 1
    push_cast; ring
  rw [h32, hinv2]
  have hcomb :
      (((3 ^ n : ℕ) : ℝ)⁻¹) * ((3 : ℝ) ^ q * ((2 : ℝ) ^ q)⁻¹ * (3 : ℝ) ^ (q * (n : ℝ))) =
        (3 * (3 : ℝ) ^ ((q - 1) * ((n + 1 : ℕ) : ℝ))) * ((2 : ℝ) ^ q)⁻¹ := by
    calc (((3 ^ n : ℕ) : ℝ)⁻¹) * ((3 : ℝ) ^ q * ((2 : ℝ) ^ q)⁻¹ * (3 : ℝ) ^ (q * (n : ℝ)))
        = ((((3 ^ n : ℕ) : ℝ)⁻¹) * ((3 : ℝ) ^ q * (3 : ℝ) ^ (q * (n : ℝ)))) * ((2 : ℝ) ^ q)⁻¹ := by
            ring
      _ = (3 * (3 : ℝ) ^ ((q - 1) * ((n + 1 : ℕ) : ℝ))) * ((2 : ℝ) ^ q)⁻¹ := by
            rw [h3pow_eq]
  rw [← mul_assoc, hcomb]
  have hLHS :
      (3 * (3 : ℝ) ^ ((q - 1) * ((n + 1 : ℕ) : ℝ))) * ((2 : ℝ) ^ q)⁻¹ =
        (3 / ((2 : ℝ) ^ q + 1)) * (3 : ℝ) ^ ((q - 1) * ((n + 1 : ℕ) : ℝ)) *
          (1 + ((2 : ℝ) ^ q)⁻¹) := by
    field_simp [h2q_pos.ne', h2q1_ne]
  rw [hLHS, mul_assoc, mul_assoc]

/-- Elementary superadditivity of `x ↦ x^q` (`q ≥ 1`) on finite sums of nonnegative reals:
`∑_{i ∈ s} (f i)^q ≤ (∑_{i ∈ s} f i)^q`. -/
private theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {q : ℝ} (hq : 1 ≤ q) :
    ∑ i ∈ s, (f i) ^ q ≤ (∑ i ∈ s, f i) ^ q := by
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
  by_cases h0 : ∑ i ∈ s, f i = 0
  · have hzero : ∀ i ∈ s, f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).mp h0
    have hlhs : ∑ i ∈ s, (f i) ^ q = 0 := Finset.sum_eq_zero fun i hi => by
      rw [hzero i hi, Real.zero_rpow (by linarith)]
    rw [hlhs, h0, Real.zero_rpow (by linarith)]
  · have hpos : 0 < ∑ i ∈ s, f i := lt_of_le_of_ne hsum_nonneg (Ne.symm h0)
    have hdiv : ∑ i ∈ s, (f i / ∑ j ∈ s, f j) ^ q ≤ ∑ i ∈ s, (f i / ∑ j ∈ s, f j) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hfi : 0 ≤ f i := hf i hi
      have hle1 : f i / ∑ j ∈ s, f j ≤ 1 := by
        rw [div_le_one hpos]
        exact Finset.single_le_sum hf hi
      have hnn : 0 ≤ f i / ∑ j ∈ s, f j := div_nonneg hfi hpos.le
      calc (f i / ∑ j ∈ s, f j) ^ q
          ≤ (f i / ∑ j ∈ s, f j) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hnn hle1 (by norm_num) hq
        _ = f i / ∑ j ∈ s, f j := Real.rpow_one _
    have hrhs1 : ∑ i ∈ s, f i / ∑ j ∈ s, f j = 1 := by
      rw [← Finset.sum_div, div_self hpos.ne']
    rw [hrhs1] at hdiv
    have hpull : ∑ i ∈ s, (f i / ∑ j ∈ s, f j) ^ q =
        (∑ i ∈ s, (f i) ^ q) / (∑ j ∈ s, f j) ^ q := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => Real.div_rpow (hf i hi) hpos.le q
    rw [hpull, div_le_one (Real.rpow_pos_of_pos hpos q)] at hdiv
    exact hdiv

/-- Exact `L^q` criticality growth rate `Λ_q(3, p) := 3^{q - 1} · p^q / (1 - (1 - p)^q)`. -/
noncomputable def lambdaQ (p q : ℝ) : ℝ :=
  (3 : ℝ) ^ (q - 1) * p ^ q / (1 - (1 - p) ^ q)

/-- **UNCONDITIONAL SUPERADDITIVE `L^q` LOWER BOUND (`[IS1C]`, ZERO Assumptions!)**:
For EVERY `p ∈ (0, 1)`, EVERY `q ≥ 1`, and EVERY `m : ℕ`:
`(lambdaQ p q) ^ m ≤ 3^{(q - 1) m} · ∑_z (syrMeasureP p m z)^q`! -/
theorem syrMeasureP_lq_ge_lambdaQ_pow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {q : ℝ} (hq : 1 ≤ q) (m : ℕ) :
    (lambdaQ p q) ^ m ≤
      (3 : ℝ) ^ ((q - 1) * (m : ℝ)) * ∑ z : ZMod (3 ^ m), (syrMeasureP p m z) ^ q := by
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have h1pq_lt1 : (1 - p) ^ q < 1 := Real.rpow_lt_one h1p0.le h1p1 (by linarith)
  have h1pq_pos : 0 < (1 - p) ^ q := Real.rpow_pos_of_pos h1p0 q
  have hden_pos : 0 < 1 - (1 - p) ^ q := by linarith
  have hB_bound : ∀ B : ℕ,
      (lambdaQ p q * (1 - ((1 - p) ^ q) ^ B)) ^ m ≤
        (3 : ℝ) ^ ((q - 1) * (m : ℝ)) * ∑ z : ZMod (3 ^ m), (syrMeasureP p m z) ^ q := by
    intro B
    have hstep1 : ∀ z : ZMod (3 ^ m),
        ∑ w ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
            (fun w => syrWordZMod m (wordPlusOneList w) = z), (wordProbP p w) ^ q ≤
          (syrMeasureP p m z) ^ q := by
      intro z
      have hge := syrMeasureP_ge_wordProbP_sum hp0 hp1 m B z
      have hwp_nn : ∀ w ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
          (fun w => syrWordZMod m (wordPlusOneList w) = z), 0 ≤ wordProbP p w := by
        intro w _
        unfold wordProbP
        exact Finset.prod_nonneg fun i _ => mul_nonneg hp0.le (pow_nonneg h1p0.le _)
      calc ∑ w ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
              (fun w => syrWordZMod m (wordPlusOneList w) = z), (wordProbP p w) ^ q
          ≤ (∑ w ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
              (fun w => syrWordZMod m (wordPlusOneList w) = z), wordProbP p w) ^ q :=
            sum_rpow_le_rpow_sum _ _ hwp_nn hq
        _ ≤ (syrMeasureP p m z) ^ q :=
            Real.rpow_le_rpow (Finset.sum_nonneg hwp_nn) hge (by linarith)
    have hsum_z :
        ∑ w : Fin m → Fin B, (wordProbP p w) ^ q ≤
          ∑ z : ZMod (3 ^ m), (syrMeasureP p m z) ^ q := by
      have hfiber :
          ∑ z : ZMod (3 ^ m),
            ∑ w ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
              (fun w => syrWordZMod m (wordPlusOneList w) = z), (wordProbP p w) ^ q =
          ∑ w : Fin m → Fin B, (wordProbP p w) ^ q :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [← hfiber]
      exact Finset.sum_le_sum fun z _ => hstep1 z
    have hprod_eval :
        ∑ w : Fin m → Fin B, (wordProbP p w) ^ q =
          (p ^ q * ((1 - ((1 - p) ^ q) ^ B) / (1 - (1 - p) ^ q))) ^ m := by
      have hprod_rpow : ∀ (s : Finset (Fin m)) (f : Fin m → ℝ),
          (∀ i ∈ s, 0 ≤ f i) → (∏ i ∈ s, f i) ^ q = ∏ i ∈ s, (f i) ^ q := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha,
              Real.mul_rpow (hf a (Finset.mem_insert_self _ _))
                (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
              ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
      have hwp_pow : ∀ w : Fin m → Fin B,
          (wordProbP p w) ^ q = ∏ i : Fin m, (p ^ q * ((1 - p) ^ q) ^ (w i).val) := by
        intro w
        unfold wordProbP
        rw [hprod_rpow Finset.univ (fun i => p * (1 - p) ^ (w i).val)
          (fun i _ => mul_nonneg hp0.le (pow_nonneg h1p0.le _))]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.mul_rpow hp0.le (pow_nonneg h1p0.le _),
          ← Real.rpow_natCast (1 - p) (w i).val,
          ← Real.rpow_mul h1p0.le, mul_comm ((w i).val : ℝ) q,
          Real.rpow_mul h1p0.le, Real.rpow_natCast]
      simp_rw [hwp_pow]
      rw [← Fintype.prod_sum (fun (_ : Fin m) (a : Fin B) => p ^ q * ((1 - p) ^ q) ^ a.val)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => ((1 - p) ^ q) ^ k) B,
        geom_sum_eq h1pq_lt1.ne]
      have hneg : (((1 - p) ^ q) ^ B - 1) / ((1 - p) ^ q - 1) =
          (1 - ((1 - p) ^ q) ^ B) / (1 - (1 - p) ^ q) := by
        have hne1 : (1 - p) ^ q - 1 ≠ 0 := sub_ne_zero.mpr h1pq_lt1.ne
        field_simp [hden_pos.ne', hne1]
        ring
      rw [hneg]
    rw [hprod_eval] at hsum_z
    have hmul := mul_le_mul_of_nonneg_left hsum_z
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((q - 1) * (m : ℝ)))
    have hlhs_eq :
        (lambdaQ p q * (1 - ((1 - p) ^ q) ^ B)) ^ m =
          (3 : ℝ) ^ ((q - 1) * (m : ℝ)) *
            (p ^ q * ((1 - ((1 - p) ^ q) ^ B) / (1 - (1 - p) ^ q))) ^ m := by
      have h3m : (3 : ℝ) ^ ((q - 1) * (m : ℝ)) = ((3 : ℝ) ^ (q - 1)) ^ m := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]
      rw [h3m, ← mul_pow]
      congr 1
      unfold lambdaQ
      ring
    rw [hlhs_eq]
    exact hmul
  have htend : Tendsto (fun B : ℕ => (lambdaQ p q * (1 - ((1 - p) ^ q) ^ B)) ^ m)
      atTop (nhds ((lambdaQ p q) ^ m)) := by
    have hpow : Tendsto (fun B : ℕ => ((1 - p) ^ q) ^ B) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h1pq_pos.le h1pq_lt1
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul (lambdaQ p q)
    have h2 := h1.pow m
    simpa only [sub_zero, mul_one] using h2
  exact le_of_tendsto htend (Eventually.of_forall hB_bound)

/-- **EXACT `q = 2` TRICHOTOMY OF `Λ_q(3, 1/2) = 3^{q-1} / (2^q - 1)` (`[IS1C]`)**:
By strict convexity of `exp`:
- `q ∈ (1, 2) → lambdaQ (1 / 2) q < 1`,
- `q = 2 → lambdaQ (1 / 2) 2 = 1`,
- **`q > 2 → 1 < lambdaQ (1 / 2) q`**! -/
theorem lambdaQ_half_trichotomy :
    (∀ q : ℝ, 1 < q → lambdaQ (1 / 2) q = (3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1)) ∧
    (∀ q : ℝ, 1 < q → q < 2 → lambdaQ (1 / 2) q < 1) ∧
    (lambdaQ (1 / 2) 2 = 1) ∧
    (∀ q : ℝ, 2 < q → 1 < lambdaQ (1 / 2) q) := by
  have heq : ∀ q : ℝ, 0 < q → lambdaQ (1 / 2) q = (3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1) := by
    intro q hq
    unfold lambdaQ
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
    have h2q_gt1 : (1 : ℝ) < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) hq
    field_simp [h2q_pos.ne', (sub_pos.mpr h2q_gt1).ne']
  -- Strict convexity of g(q) = (1/3) (3/2)^q + (1/2)^q with g(1) = g(2) = 1!
  let g : ℝ → ℝ := fun q =>
    (1 / 3 : ℝ) * Real.exp (q * Real.log (3 / 2)) + Real.exp (q * Real.log (1 / 2))
  have hg_eq : ∀ q : ℝ, g q = (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ q + (1 / 2 : ℝ) ^ q := by
    intro q
    dsimp only [g]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      mul_comm q, mul_comm q]
  have hg1 : g 1 = 1 := by rw [hg_eq]; norm_num
  have hg2 : g 2 = 1 := by
    rw [hg_eq, Real.rpow_two, Real.rpow_two]; norm_num
  have hlog32_ne : Real.log (3 / 2 : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hlog12_ne : Real.log (1 / 2 : ℝ) ≠ 0 := by
    have h : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  have hg_strict : ∀ x y a b : ℝ, x ≠ y → 0 < a → 0 < b → a + b = 1 →
      g (a * x + b * y) < a * g x + b * g y := by
    intro x y a b hxy ha hb hab
    have h1 : Real.exp ((a * x + b * y) * Real.log (3 / 2)) <
        a * Real.exp (x * Real.log (3 / 2)) + b * Real.exp (y * Real.log (3 / 2)) := by
      have hne : x * Real.log (3 / 2) ≠ y * Real.log (3 / 2) := fun h => hxy (mul_right_cancel₀ hlog32_ne h)
      have hsc := strictConvexOn_exp.2 (Set.mem_univ (x * Real.log (3 / 2)))
        (Set.mem_univ (y * Real.log (3 / 2))) hne ha hb hab
      simpa only [smul_eq_mul, add_mul, mul_assoc] using hsc
    have h2 : Real.exp ((a * x + b * y) * Real.log (1 / 2)) <
        a * Real.exp (x * Real.log (1 / 2)) + b * Real.exp (y * Real.log (1 / 2)) := by
      have hne : x * Real.log (1 / 2) ≠ y * Real.log (1 / 2) := fun h => hxy (mul_right_cancel₀ hlog12_ne h)
      have hsc := strictConvexOn_exp.2 (Set.mem_univ (x * Real.log (1 / 2)))
        (Set.mem_univ (y * Real.log (1 / 2))) hne ha hb hab
      simpa only [smul_eq_mul, add_mul, mul_assoc] using hsc
    dsimp only [g]
    linarith
  have hg_iff : ∀ q : ℝ, 0 < q →
      (lambdaQ (1 / 2) q - 1) = (g q - 1) * (2 : ℝ) ^ q / ((2 : ℝ) ^ q - 1) := by
    intro q hq
    rw [heq q hq, hg_eq q]
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
    have h2q_gt1 : (1 : ℝ) < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) hq
    have h3q : (3 : ℝ) ^ (q - 1) = (1 / 3 : ℝ) * (3 : ℝ) ^ q := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]; ring
    have h32q : (3 / 2 : ℝ) ^ q * (2 : ℝ) ^ q = (3 : ℝ) ^ q := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h12q : (1 / 2 : ℝ) ^ q * (2 : ℝ) ^ q = 1 := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    field_simp [(sub_pos.mpr h2q_gt1).ne']
    rw [h3q]
    nlinarith [h32q, h12q]
  refine ⟨fun q hq => heq q (by linarith), ?_, ?_, ?_⟩
  · intro q hq1 hq2
    have hlt : g q < 1 := by
      have hsc := hg_strict 1 2 (2 - q) (q - 1) (by norm_num) (by linarith) (by linarith) (by ring)
      have hlin : (2 - q) * 1 + (q - 1) * 2 = q := by ring
      rw [hlin, hg1, hg2] at hsc
      linarith
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
    have h2q_gt1 : (1 : ℝ) < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) (by linarith)
    have hdiff := hg_iff q (by linarith)
    have hneg : (g q - 1) * (2 : ℝ) ^ q / ((2 : ℝ) ^ q - 1) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) h2q_pos) (by linarith)
    linarith
  · rw [heq 2 (by norm_num)]
    norm_num
  · intro q hq2
    have hgt : 1 < g q := by
      have ha : 0 < (q - 2) / (q - 1) := div_pos (by linarith) (by linarith)
      have hb : 0 < 1 / (q - 1) := div_pos (by norm_num) (by linarith)
      have hab : (q - 2) / (q - 1) + 1 / (q - 1) = 1 := by
        field_simp [(by linarith : q - 1 ≠ 0)]; ring
      have hsc := hg_strict 1 q ((q - 2) / (q - 1)) (1 / (q - 1)) (by linarith) ha hb hab
      have hlin : (q - 2) / (q - 1) * 1 + 1 / (q - 1) * q = 2 := by
        field_simp [(by linarith : q - 1 ≠ 0)]; ring
      rw [hlin, hg1, hg2] at hsc
      have hsub : 1 - (q - 2) / (q - 1) = 1 / (q - 1) := by
        field_simp [(by linarith : q - 1 ≠ 0)]; ring
      have h1 : 1 / (q - 1) < 1 / (q - 1) * g q := by linarith
      nlinarith
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
    have h2q_gt1 : (1 : ℝ) < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) (by linarith)
    have hdiff := hg_iff q (by linarith)
    have hpos : 0 < (g q - 1) * (2 : ℝ) ^ q / ((2 : ℝ) ^ q - 1) :=
      div_pos (mul_pos (by linarith) h2q_pos) (by linarith)
    linarith

/-- **UNCONDITIONAL EXACT `q = 2` `L^q` SHARPNESS & NON-`L^q` EXPONENTIAL BLOWUP FOR ALL `q > 2`
(`[IS1C]`, ZERO Assumptions!)**:
For EVERY `q > 2`:
1. `∀ n : ℕ, (3 / (2^q + 1)) * (3^{q - 1} / (2^q - 1))^{n + 1} ≤ syrDensMoment n q` (with base `> 1`),
2. `Tendsto (fun n => syrDensMoment n q) atTop atTop` (exponential blowup of Tao's `E[h_n^q]`!),
3. Explicit `q = 3` witness: `∀ n : ℕ, (1 / 3) * (9 / 7)^{n + 1} ≤ syrDensMoment n 3`! -/
theorem syrDensMoment_exact_q_gt_two_exponential_blowup :
    (∀ q : ℝ, 2 < q →
      1 < (3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1) ∧
      (∀ n : ℕ,
        (3 / ((2 : ℝ) ^ q + 1)) * ((3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1)) ^ (n + 1) ≤
          syrDensMoment n q) ∧
      Tendsto (fun n : ℕ => syrDensMoment n q) atTop atTop) ∧
    (∀ n : ℕ, (1 / 3 : ℝ) * (9 / 7 : ℝ) ^ (n + 1) ≤ syrDensMoment n 3) := by
  have htri := lambdaQ_half_trichotomy
  have hmain : ∀ q : ℝ, 2 < q →
      1 < (3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1) ∧
      (∀ n : ℕ,
        (3 / ((2 : ℝ) ^ q + 1)) * ((3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1)) ^ (n + 1) ≤
          syrDensMoment n q) ∧
      Tendsto (fun n : ℕ => syrDensMoment n q) atTop atTop := by
    intro q hq2
    have hlam_eq := htri.1 q (by linarith)
    have hlam_gt1 : 1 < (3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1) := by
      rw [← hlam_eq]; exact htri.2.2.2 q hq2
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
    have hc_pos : (0 : ℝ) < 3 / ((2 : ℝ) ^ q + 1) := div_pos (by norm_num) (by linarith)
    have hlb : ∀ n : ℕ,
        (3 / ((2 : ℝ) ^ q + 1)) * ((3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1)) ^ (n + 1) ≤
          syrDensMoment n q := by
      intro n
      rw [syrDensMoment_eq_syrMeasure_lq n (by linarith)]
      have hge := syrMeasureP_lq_ge_lambdaQ_pow (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (by linarith : (1 : ℝ) ≤ q) (n + 1)
      simp_rw [syrMeasureP_half_eq_syrMeasure] at hge
      rw [hlam_eq] at hge
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hge hc_pos.le
    have htend : Tendsto (fun n : ℕ => syrDensMoment n q) atTop atTop := by
      have hpow : Tendsto (fun n : ℕ => ((3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1)) ^ (n + 1))
          atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hlam_gt1).comp (tendsto_add_atTop_nat 1)
      have hmul := Tendsto.const_mul_atTop hc_pos hpow
      exact tendsto_atTop_mono hlb hmul
    exact ⟨hlam_gt1, hlb, htend⟩
  refine ⟨hmain, fun n => ?_⟩
  have h3 := (hmain 3 (by norm_num)).2.1 n
  have h3c : (3 / ((2 : ℝ) ^ (3 : ℝ) + 1)) = 1 / 3 := by
    have : (2 : ℝ) ^ (3 : ℝ) = 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [this]; norm_num
  have h3b : (3 : ℝ) ^ ((3 : ℝ) - 1) / ((2 : ℝ) ^ (3 : ℝ) - 1) = 9 / 7 := by
    have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have h32 : (3 : ℝ) ^ ((3 : ℝ) - 1) = 9 := by
      rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h23, h32]; norm_num
  rw [h3c, h3b] at h3
  exact h3

private theorem syrWordNum_replicate_one (m : ℕ) :
    syrWordNum (List.replicate m 1) + 2 ^ m = 3 ^ m := by
  induction m with
  | zero => simp [syrWordNum]
  | succ m ih =>
      rw [List.replicate_succ, syrWordNum, List.length_replicate, pow_one, pow_succ', pow_succ']
      omega

/-- Exact all-ones `3`-adic fixed point: `syrWordZMod m (List.replicate m 1) = -1` for EVERY `m : ℕ`! -/
private theorem syrWordZMod_replicate_one (m : ℕ) :
    syrWordZMod m (List.replicate m 1) = (-1 : ZMod (3 ^ m)) := by
  unfold syrWordZMod
  have hsum : (List.replicate m 1).sum = m := by simp
  rw [hsum]
  have hnum : ((syrWordNum (List.replicate m 1) : ℕ) : ZMod (3 ^ m)) +
      (2 : ZMod (3 ^ m)) ^ m = 0 := by
    have hnat := congrArg (Nat.cast : ℕ → ZMod (3 ^ m)) (syrWordNum_replicate_one m)
    push_cast at hnat
    rw [hnat]
    exact_mod_cast ZMod.natCast_self (3 ^ m)
  have hnum_eq : ((syrWordNum (List.replicate m 1) : ℕ) : ZMod (3 ^ m)) = -((2 : ZMod (3 ^ m)) ^ m) :=
    eq_neg_of_add_eq_zero_left hnum
  rw [hnum_eq, neg_mul, ← mul_pow, two_mul_inv2ModThreePow, one_pow]

/-- **EXACT `L^∞` `-1` SPIKE & `p_∞^* = 1 / 3` THRESHOLD (`[IS1C]`)**:
For EVERY `p ∈ (0, 1)` and EVERY `m : ℕ`:
`(3 * p)^m ≤ 3^m * syrMeasureP p m (-1)`,
hence for EVERY `p ∈ (1/3, 1)`, `3^m * syrMeasureP p m (-1) → +∞` exponentially
(and at Collatz `p = 1 / 2`, `syrDens n (-1) ≥ (3 / 4) * (3 / 2)^n → +∞`)! -/
theorem syrMeasureP_linf_neg_one_ge_three_p_pow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ m : ℕ, (3 * p) ^ m ≤ ((3 ^ m : ℕ) : ℝ) * syrMeasureP p m (-1)) ∧
    (1 / 3 < p → Tendsto (fun m : ℕ => ((3 ^ m : ℕ) : ℝ) * syrMeasureP p m (-1)) atTop atTop) := by
  have hlb : ∀ m : ℕ, (3 * p) ^ m ≤ ((3 ^ m : ℕ) : ℝ) * syrMeasureP p m (-1) := by
    intro m
    have hge := syrMeasureP_ge_wordProbP_sum hp0 hp1 m 1 (-1)
    let w0 : Fin m → Fin 1 := fun _ => 0
    have hlist : wordPlusOneList w0 = List.replicate m 1 := by
      unfold wordPlusOneList
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp [w0]
    have hmem : w0 ∈ (Finset.univ : Finset (Fin m → Fin 1)).filter
        (fun w => syrWordZMod m (wordPlusOneList w) = (-1 : ZMod (3 ^ m))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hlist, syrWordZMod_replicate_one]
    have hwp : wordProbP p w0 = p ^ m := by
      unfold wordProbP
      simp [w0]
    have hwp_nn : ∀ w ∈ (Finset.univ : Finset (Fin m → Fin 1)).filter
        (fun w => syrWordZMod m (wordPlusOneList w) = (-1 : ZMod (3 ^ m))),
        0 ≤ wordProbP p w := fun w _ =>
      Finset.prod_nonneg fun i _ => mul_nonneg hp0.le (pow_nonneg (by linarith) _)
    have hsingle : p ^ m ≤ syrMeasureP p m (-1) := by
      calc p ^ m
          = wordProbP p w0 := hwp.symm
        _ ≤ ∑ w ∈ (Finset.univ : Finset (Fin m → Fin 1)).filter
              (fun w => syrWordZMod m (wordPlusOneList w) = (-1 : ZMod (3 ^ m))),
              wordProbP p w :=
            Finset.single_le_sum (f := wordProbP p) hwp_nn hmem
        _ ≤ syrMeasureP p m (-1) := hge
    calc (3 * p) ^ m
        = ((3 ^ m : ℕ) : ℝ) * p ^ m := by rw [mul_pow]; push_cast; rfl
      _ ≤ ((3 ^ m : ℕ) : ℝ) * syrMeasureP p m (-1) :=
          mul_le_mul_of_nonneg_left hsingle (by positivity)
  refine ⟨hlb, fun hp3 => ?_⟩
  exact tendsto_atTop_mono hlb (tendsto_pow_atTop_atTop_of_one_lt (by linarith))

-- ============================================================================
-- §2. WEIGHTED 1-STEP DIAGONAL FOURIER BARRIER AT `p = 1 / 2` (`[IR1B]`)
-- ============================================================================

/-- Diagonal Fourier-multiplier operator `W` on `ZMod L → ℂ` with symbol `w : ZMod L → ℂ`:
`dftL L (fourierDiagOp L w f) k = w k * dftL L f k`. -/
noncomputable def fourierDiagOp (L : ℕ) [NeZero L] (w : ZMod L → ℂ) (f : ZMod L → ℂ)
    (t : ZMod L) : ℂ :=
  (((L : ℕ) : ℂ)⁻¹) * ∑ k : ZMod L, (w k * dftL L f k) * eL L (k * t)

/-- Exact DFT of `fourierDiagOp L w f`: diagonal multiplication by `w k`. -/
theorem dftL_fourierDiagOp (L : ℕ) [NeZero L] (w f : ZMod L → ℂ) (k : ZMod L) :
    dftL L (fourierDiagOp L w f) k = w k * dftL L f k := by
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  let c : ZMod L → ℂ := fun j => w j * dftL L f j
  change ∑ t : ZMod L, (((L : ℂ)⁻¹) * ∑ j : ZMod L, c j * eL L (j * t)) * eL L (-(k * t)) = c k
  have hpull :
      ∑ t : ZMod L, (((L : ℂ)⁻¹) * ∑ j : ZMod L, c j * eL L (j * t)) * eL L (-(k * t)) =
        ((L : ℂ)⁻¹) * ∑ j : ZMod L, c j * ∑ t : ZMod L, eL L ((j - k) * t) := by
    have h1 : ∀ t : ZMod L,
        (((L : ℂ)⁻¹) * ∑ j : ZMod L, c j * eL L (j * t)) * eL L (-(k * t)) =
          ((L : ℂ)⁻¹) * ∑ j : ZMod L, c j * eL L ((j - k) * t) := by
      intro t
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ← eL_add]
      congr 2; ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  rw [hpull]
  simp_rw [sum_eL_eq]
  have hcol : ∑ j : ZMod L, c j * (if j - k = 0 then (L : ℂ) else 0) = c k * (L : ℂ) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hne : j - k ≠ 0 := sub_ne_zero.mpr hjk
      simp [hne]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hcol]
  field_simp [hLne]

/-- Exact Plancherel formula for `fourierDiagOp`:
`∑ t, ‖fourierDiagOp L w f t‖^2 = L⁻¹ ∑ k, ‖w k‖^2 · ‖dftL L f k‖^2`. -/
theorem fourierDiagOp_norm_sq (L : ℕ) [NeZero L] (w f : ZMod L → ℂ) :
    ∑ t : ZMod L, ‖fourierDiagOp L w f t‖ ^ 2 =
      ((L : ℝ)⁻¹) * ∑ k : ZMod L, ‖w k‖ ^ 2 * ‖dftL L f k‖ ^ 2 := by
  have hP := dftL_plancherel L (fourierDiagOp L w f)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hrew : ∑ k : ZMod L, ‖dftL L (fourierDiagOp L w f) k‖ ^ 2 =
      ∑ k : ZMod L, ‖w k‖ ^ 2 * ‖dftL L f k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dftL_fourierDiagOp, norm_mul, mul_pow]
  rw [hrew] at hP
  have hinv : ((L : ℝ)⁻¹) * ((L : ℝ) * ∑ t : ZMod L, ‖fourierDiagOp L w f t‖ ^ 2) =
      ∑ t : ZMod L, ‖fourierDiagOp L w f t‖ ^ 2 := by
    field_simp [hLpos.ne']
  rw [← hinv, hP]

/-- Exact DFT of an arbitrary cyclic shift `shiftVec j g`:
`dftL L (shiftVec j g) k = eL L (j * k) * dftL L g k`. -/
theorem dftL_shiftVec (L : ℕ) [NeZero L] (j : ZMod L) (g : ZMod L → ℂ) (k : ZMod L) :
    dftL L (shiftVec j g) k = eL L (j * k) * dftL L g k := by
  unfold dftL shiftVec
  rw [Finset.mul_sum]
  let e : ZMod L ≃ ZMod L := Equiv.addRight j
  refine Fintype.sum_equiv e _ _ fun t => ?_
  have he : e t = t + j := rfl
  rw [he]
  have heq : eL L (-(k * t)) = eL L (j * k) * eL L (-(k * (t + j))) := by
    rw [← eL_add]
    congr 1; ring
  rw [heq]; ring

/-- Exact unitary shift-invariance of EVERY diagonal Fourier weight `fourierDiagOp L w`:
`‖W (shiftVec j g)‖_2^2 = ‖W g‖_2^2` identically! -/
theorem fourierDiagOp_shiftVec_norm_sq (L : ℕ) [NeZero L] (w : ZMod L → ℂ) (j : ZMod L)
    (g : ZMod L → ℂ) :
    ∑ t : ZMod L, ‖fourierDiagOp L w (shiftVec j g) t‖ ^ 2 =
      ∑ t : ZMod L, ‖fourierDiagOp L w g t‖ ^ 2 := by
  rw [fourierDiagOp_norm_sq, fourierDiagOp_norm_sq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dftL_shiftVec, norm_mul, eL_norm, one_mul]

/-- Exact indistinguishability of `shellOp n` and `shiftedShellOp n` under EVERY diagonal
Fourier weight `w`: `‖W (shiftedShellOp n f)‖_2^2 = ‖W (shellOp n f)‖_2^2`! -/
theorem fourierDiagOp_shiftedShellOp_norm_sq (n : ℕ) (w : ZMod (2 * 3 ^ (n + 1)) → ℂ)
    (f : ZMod (2 * 3 ^ n) → ℂ) :
    ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖fourierDiagOp (2 * 3 ^ (n + 1)) w (shiftedShellOp n f) t‖ ^ 2 =
      ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖fourierDiagOp (2 * 3 ^ (n + 1)) w (shellOp n f) t‖ ^ 2 := by
  have hsh : shiftedShellOp n f = shiftVec 1 (shellOp n f) := rfl
  rw [hsh]
  exact fourierDiagOp_shiftVec_norm_sq (2 * 3 ^ (n + 1)) w 1 (shellOp n f)

private theorem inv2_pow_two_mul_three_pow_zmod (m : ℕ) :
    (inv2ModThreePow (m + 1)) ^ (2 * 3 ^ m) = 1 := by
  have hmul : (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m) * (inv2ModThreePow (m + 1)) ^ (2 * 3 ^ m) = 1 := by
    rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
  rw [two_pow_two_mul_three_pow_zmod m, one_mul] at hmul
  exact hmul

/-- Exact projective compatibility of `shiftedSyrCharFun` along `η ↦ 3 η`:
`shiftedSyrCharFun (m + 1) (3 * η.val) = shiftedSyrCharFun m η` for EVERY `m, η`! -/
theorem shiftedSyrCharFun_three_mul (m : ℕ) (η : ZMod (3 ^ m)) :
    shiftedSyrCharFun (m + 1) (3 * (η.val : ZMod (3 ^ (m + 1)))) = shiftedSyrCharFun m η := by
  induction m with
  | zero =>
      have hη0 : η = 0 := Subsingleton.elim (α := ZMod 1) η 0
      subst hη0
      have hval0 : ((0 : ZMod (3 ^ 0)).val : ZMod (3 ^ 1)) = 0 := by simp
      rw [hval0, mul_zero]
      unfold shiftedSyrCharFun dft3
      simp only [zero_mul, e3_zero, mul_one]
      have hsum1 : ∑ x : ZMod (3 ^ 1), (shiftedSyrMeasure 1 x : ℂ) = 1 := by
        exact_mod_cast shiftedSyrMeasure_sum_eq_one 1
      have hsum0 : ∑ x : ZMod (3 ^ 0), (shiftedSyrMeasure 0 x : ℂ) = 1 := by
        exact_mod_cast shiftedSyrMeasure_sum_eq_one 0
      rw [hsum1, hsum0]
  | succ m ih =>
      let d : ZMod (3 ^ (m + 1)) → ℂ := fun x =>
        shiftedSyrCharFun (m + 2) (3 * (x.val : ZMod (3 ^ (m + 2)))) -
          shiftedSyrCharFun (m + 1) x
      have h3cast : ∀ x : ZMod (3 ^ (m + 1)),
          3 * ((inv2ModThreePow (m + 1) * x).val : ZMod (3 ^ (m + 2))) =
            inv2ModThreePow (m + 2) * (3 * (x.val : ZMod (3 ^ (m + 2)))) := by
        intro x
        have hmul2 : (2 : ZMod (3 ^ (m + 2))) *
            (3 * ((inv2ModThreePow (m + 1) * x).val : ZMod (3 ^ (m + 2)))) =
            3 * (x.val : ZMod (3 ^ (m + 2))) := by
          have hmod : (2 * (inv2ModThreePow (m + 1) * x).val) % 3 ^ (m + 1) = x.val := by
            have hz : ((2 * (inv2ModThreePow (m + 1) * x).val : ℕ) : ZMod (3 ^ (m + 1))) = x := by
              push_cast
              rw [ZMod.natCast_zmod_val, ← mul_assoc, two_mul_inv2ModThreePow, one_mul]
            have hv := congrArg ZMod.val hz
            rw [ZMod.val_natCast] at hv
            exact hv
          have hdiv := Nat.div_add_mod (2 * (inv2ModThreePow (m + 1) * x).val) (3 ^ (m + 1))
          rw [hmod] at hdiv
          have h3eq : 3 * (2 * (inv2ModThreePow (m + 1) * x).val) =
              3 ^ (m + 2) * (2 * (inv2ModThreePow (m + 1) * x).val / 3 ^ (m + 1)) + 3 * x.val := by
            have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
            calc 3 * (2 * (inv2ModThreePow (m + 1) * x).val)
                = 3 * (3 ^ (m + 1) * (2 * (inv2ModThreePow (m + 1) * x).val / 3 ^ (m + 1)) + x.val) := by
                    rw [hdiv]
              _ = 3 ^ (m + 2) * (2 * (inv2ModThreePow (m + 1) * x).val / 3 ^ (m + 1)) + 3 * x.val := by
                    rw [h3p]; ring
          have hcast := congrArg (Nat.cast : ℕ → ZMod (3 ^ (m + 2))) h3eq
          push_cast at hcast
          have hzero : ((3 ^ (m + 2) : ℕ) : ZMod (3 ^ (m + 2))) = 0 := ZMod.natCast_self (3 ^ (m + 2))
          rw [show (3 : ZMod (3 ^ (m + 2))) ^ (m + 2) = ((3 ^ (m + 2) : ℕ) : ZMod (3 ^ (m + 2))) by push_cast; rfl,
            hzero, zero_mul, zero_add] at hcast
          linear_combination hcast
        calc 3 * ((inv2ModThreePow (m + 1) * x).val : ZMod (3 ^ (m + 2)))
            = inv2ModThreePow (m + 2) * (2 * (3 * ((inv2ModThreePow (m + 1) * x).val : ZMod (3 ^ (m + 2))))) := by
                rw [← mul_assoc, mul_comm (inv2ModThreePow (m + 2)) 2, two_mul_inv2ModThreePow, one_mul]
          _ = inv2ModThreePow (m + 2) * (3 * (x.val : ZMod (3 ^ (m + 2)))) := by rw [hmul2]
      have hproj3 : ∀ x : ZMod (3 ^ (m + 1)),
          projThree (m + 1) (3 * (x.val : ZMod (3 ^ (m + 2)))) =
            3 * ((projThree m x).val : ZMod (3 ^ (m + 1))) := by
        intro x
        have hmod : (projThree m x).val = x.val % 3 ^ m := by
          unfold projThree
          have hcast : ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ 3) (ZMod (3 ^ m)) x =
              ((x.val : ℕ) : ZMod (3 ^ m)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val x]
            exact map_natCast _ x.val
          rw [hcast, ZMod.val_natCast]
        have hdiv := Nat.div_add_mod x.val (3 ^ m)
        have h3eq : 3 * x.val = 3 ^ (m + 1) * (x.val / 3 ^ m) + 3 * (x.val % 3 ^ m) := by
          have h3p : 3 * 3 ^ m = 3 ^ (m + 1) := (pow_succ' 3 m).symm
          calc 3 * x.val
              = 3 * (3 ^ m * (x.val / 3 ^ m) + x.val % 3 ^ m) := by rw [hdiv]
            _ = (3 * 3 ^ m) * (x.val / 3 ^ m) + 3 * (x.val % 3 ^ m) := by ring
            _ = 3 ^ (m + 1) * (x.val / 3 ^ m) + 3 * (x.val % 3 ^ m) := by
                congr 2
        have hL : projThree (m + 1) (3 * (x.val : ZMod (3 ^ (m + 2)))) =
            ((3 * x.val : ℕ) : ZMod (3 ^ (m + 1))) := by
          unfold projThree
          rw [map_mul, map_natCast, show (3 : ZMod (3 ^ (m + 2))) = ((3 : ℕ) : ZMod (3 ^ (m + 2))) by rfl,
            map_natCast]
          push_cast; rfl
        rw [hL, hmod, h3eq]
        push_cast
        have hzero : ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 1))) = 0 := ZMod.natCast_self (3 ^ (m + 1))
        rw [show (3 : ZMod (3 ^ (m + 1))) ^ (m + 1) = ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 1))) by push_cast; rfl,
          hzero, zero_mul, zero_add]
      have hd_step : ∀ x : ZMod (3 ^ (m + 1)), d x = (1 / 2 : ℂ) * d (inv2ModThreePow (m + 1) * x) := by
        intro x
        have h1 := shiftedSyrCharFun_step_eq (m + 1) (3 * (x.val : ZMod (3 ^ (m + 2))))
        have h2 := shiftedSyrCharFun_step_eq m x
        rw [← h3cast x, hproj3 x, ih (projThree m x)] at h1
        have he3 : e3 (m + 2) (3 * (x.val : ZMod (3 ^ (m + 2)))) = e3 (m + 1) x := by
          rw [e3_three_mul]
          congr 1
          unfold projThree
          rw [map_natCast, ZMod.natCast_zmod_val]
        rw [he3] at h1
        dsimp only [d]
        have hsub : 2 * (shiftedSyrCharFun (m + 2) (3 * (x.val : ZMod (3 ^ (m + 2)))) -
            shiftedSyrCharFun (m + 1) x) =
            shiftedSyrCharFun (m + 2) (3 * ((inv2ModThreePow (m + 1) * x).val : ZMod (3 ^ (m + 2)))) -
            shiftedSyrCharFun (m + 1) (inv2ModThreePow (m + 1) * x) := by
          linear_combination h1 - h2
        linear_combination (1 / 2 : ℂ) * hsub
      have hd_pow : ∀ k : ℕ, ∀ x : ZMod (3 ^ (m + 1)),
          d x = (1 / 2 : ℂ) ^ k * d ((inv2ModThreePow (m + 1)) ^ k * x) := by
        intro k
        induction k with
        | zero => intro x; simp
        | succ k ihk =>
            intro x
            rw [hd_step x, ihk (inv2ModThreePow (m + 1) * x), pow_succ' (1 / 2 : ℂ) k]
            have hmul : (inv2ModThreePow (m + 1)) ^ k * (inv2ModThreePow (m + 1) * x) =
                (inv2ModThreePow (m + 1)) ^ (k + 1) * x := by
              rw [pow_succ (inv2ModThreePow (m + 1)) k]; ring
            rw [hmul]; ring
      have hper := hd_pow (2 * 3 ^ m) η
      rw [inv2_pow_two_mul_three_pow_zmod m, one_mul] at hper
      have hfactor : (1 - (1 / 2 : ℂ) ^ (2 * 3 ^ m)) * d η = 0 := by linear_combination hper
      have hne : (1 : ℂ) - (1 / 2 : ℂ) ^ (2 * 3 ^ m) ≠ 0 := by
        intro h0
        have heq : (1 / 2 : ℂ) ^ (2 * 3 ^ m) = 1 := sub_eq_zero.mp h0 |>.symm
        have hnorm := congrArg norm heq
        rw [norm_pow, norm_one] at hnorm
        have hn12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [hn12] at hnorm
        have hlt : (1 / 2 : ℝ) ^ (2 * 3 ^ m) < 1 :=
          pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
        linarith
      have hdz : d η = 0 := (mul_eq_zero.mp hfactor).resolve_left hne
      exact sub_eq_zero.mp hdz

/-- Exact shell decomposition of the shifted Syracuse Fourier `L^2` energy:
`∑_{ξ : ZMod (3^(m+1))} ‖F̃_{m+1}(ξ)‖^2 = ∑_{η : ZMod (3^m)} ‖F̃_m(η)‖^2 + ∑_{t : ZMod (2·3^m)} ‖shiftedShellCharVec m t‖^2`. -/
theorem shiftedSyrCharFun_l2_shell_step (m : ℕ) :
    ∑ ξ : ZMod (3 ^ (m + 1)), ‖shiftedSyrCharFun (m + 1) ξ‖ ^ 2 =
      (∑ η : ZMod (3 ^ m), ‖shiftedSyrCharFun m η‖ ^ 2) +
        ∑ t : ZMod (2 * 3 ^ m), ‖shiftedShellCharVec m t‖ ^ 2 := by
  let S0 := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ξ.val % 3 = 0)
  let Sp := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ξ.val % 3 ≠ 0)
  have hpart : (Finset.univ : Finset (ZMod (3 ^ (m + 1)))) = S0 ∪ Sp := by
    ext ξ; simp only [S0, Sp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    exact em _
  have hdisj : Disjoint S0 Sp := by
    rw [Finset.disjoint_left]; intro ξ h0 hp
    simp only [S0, Sp, Finset.mem_filter] at h0 hp
    exact hp.2 h0.2
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · refine (Finset.sum_bij (fun (η : ZMod (3 ^ m)) _ =>
        (3 : ZMod (3 ^ (m + 1))) * (η.val : ZMod (3 ^ (m + 1)))) ?_ ?_ ?_ ?_).symm
    · intro η _
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : 3 * η.val < 3 ^ (m + 1) := by
        have h := η.val_lt; rw [pow_succ']; omega
      have hcast : (3 : ZMod (3 ^ (m + 1))) * (η.val : ZMod (3 ^ (m + 1))) =
          ((3 * η.val : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      omega
    · intro η₁ _ η₂ _ h
      have hval : ∀ η : ZMod (3 ^ m),
          ((3 : ZMod (3 ^ (m + 1))) * (η.val : ZMod (3 ^ (m + 1)))).val = 3 * η.val := by
        intro η
        have hlt : 3 * η.val < 3 ^ (m + 1) := by have h := η.val_lt; rw [pow_succ']; omega
        have hcast : (3 : ZMod (3 ^ (m + 1))) * (η.val : ZMod (3 ^ (m + 1))) =
            ((3 * η.val : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have heq := congrArg ZMod.val h
      rw [hval η₁, hval η₂] at heq
      exact ZMod.val_injective (3 ^ m) (by omega)
    · intro ξ hξ
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hξ
      have hdiv_lt : ξ.val / 3 < 3 ^ m := by
        have h := ξ.val_lt
        have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        omega
      refine ⟨((ξ.val / 3 : ℕ) : ZMod (3 ^ m)), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      have hdecomp : 3 * (ξ.val / 3) = ξ.val := by omega
      have hcast : ((3 * (ξ.val / 3) : ℕ) : ZMod (3 ^ (m + 1))) = ξ := by
        rw [hdecomp, ZMod.natCast_zmod_val]
      simpa using hcast
    · intro η _
      rw [shiftedSyrCharFun_three_mul m η]
  · refine (Finset.sum_bij (fun (t : ZMod (2 * 3 ^ m)) _ => twoPowMod m t) ?_ ?_ ?_ ?_).symm
    · intro t _
      simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmod : (twoPowMod m t).val % 3 = 2 ^ t.val % 3 := by
        unfold twoPowMod
        have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
        have hcast : (2 : ZMod (3 ^ (m + 1))) ^ t.val = ((2 ^ t.val : ℕ) : ZMod (3 ^ (m + 1))) := by
          push_cast; rfl
        rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
      rw [hmod]
      intro h0
      have hdvd : 3 ∣ 2 ^ t.val := Nat.dvd_of_mod_eq_zero h0
      have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
      omega
    · intro t₁ _ t₂ _ h
      exact twoPowMod_injective m h
    · intro ξ hξ
      simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hξ
      -- Primitive root surjectivity: image of twoPowMod m has cardinality 2 * 3^m = Sp.card!
      have hsub : Finset.image (twoPowMod m) Finset.univ ⊆ Sp := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
        simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmod : (twoPowMod m t).val % 3 = 2 ^ t.val % 3 := by
          unfold twoPowMod
          have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
          have hcast : (2 : ZMod (3 ^ (m + 1))) ^ t.val = ((2 ^ t.val : ℕ) : ZMod (3 ^ (m + 1))) := by
            push_cast; rfl
          rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
        rw [hmod]
        intro h0
        have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hcard_im : (Finset.image (twoPowMod m) Finset.univ).card = 2 * 3 ^ m := by
        rw [Finset.card_image_of_injective _ (twoPowMod_injective m), Finset.card_univ, ZMod.card]
      have hcard_S0 : S0.card = 3 ^ m := by
        have hbij : S0 = Finset.image (fun (η : ZMod (3 ^ m)) =>
            (3 : ZMod (3 ^ (m + 1))) * (η.val : ZMod (3 ^ (m + 1)))) Finset.univ := by
          ext y
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hy
            have hdiv_lt : y.val / 3 < 3 ^ m := by
              have h := y.val_lt
              have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
              omega
            refine ⟨((y.val / 3 : ℕ) : ZMod (3 ^ m)), ?_⟩
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
            have hdecomp : 3 * (y.val / 3) = y.val := by omega
            have hcast : ((3 * (y.val / 3) : ℕ) : ZMod (3 ^ (m + 1))) = y := by
              rw [hdecomp, ZMod.natCast_zmod_val]
            simpa using hcast
          · rintro ⟨η, rfl⟩
            have hlt : 3 * η.val < 3 ^ (m + 1) := by have h := η.val_lt; rw [pow_succ']; omega
            have hcast : (3 : ZMod (3 ^ (m + 1))) * (η.val : ZMod (3 ^ (m + 1))) =
                ((3 * η.val : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
            rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_univ, ZMod.card]
        · intro η₁ η₂ h
          have hval : ∀ η : ZMod (3 ^ m),
              ((3 : ZMod (3 ^ (m + 1))) * (η.val : ZMod (3 ^ (m + 1)))).val = 3 * η.val := by
            intro η
            have hlt : 3 * η.val < 3 ^ (m + 1) := by have h := η.val_lt; rw [pow_succ']; omega
            have hcast : (3 : ZMod (3 ^ (m + 1))) * (η.val : ZMod (3 ^ (m + 1))) =
                ((3 * η.val : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
            rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          have heq := congrArg ZMod.val h
          rw [hval η₁, hval η₂] at heq
          exact ZMod.val_injective (3 ^ m) (by omega)
      have hcard_tot : S0.card + Sp.card = 3 ^ (m + 1) := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hpart, Finset.card_univ, ZMod.card]
      have hcard_Sp : Sp.card = 2 * 3 ^ m := by
        have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        omega
      have heq_set : Finset.image (twoPowMod m) Finset.univ = Sp :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard_im, hcard_Sp])
      have hξ_im : ξ ∈ Finset.image (twoPowMod m) Finset.univ := by
        rw [heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ⟩
      rcases Finset.mem_image.mp hξ_im with ⟨t, _, ht⟩
      exact ⟨t, Finset.mem_univ t, ht⟩
    · intro t _; rfl

private theorem one_add_quad_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (q : ℕ) :
    1 + (q : ℝ) * δ + ((q : ℝ) * ((q : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [pow_succ (1 + δ) q]
      have h1δ : 0 ≤ 1 + δ := by linarith
      have hmul := mul_le_mul_of_nonneg_right ih h1δ
      have hquad : 0 ≤ ((q : ℝ) * ((q : ℝ) - 1) / 2) * δ ^ 3 := by
        have hqnn : 0 ≤ (q : ℝ) * ((q : ℝ) - 1) := by
          rcases q with _ | q'
          · norm_num
          · have hq1 : ((q' + 1 : ℕ) : ℝ) * (((q' + 1 : ℕ) : ℝ) - 1) = ((q' : ℝ) + 1) * (q' : ℝ) := by
              push_cast; ring
            rw [hq1]; positivity
        positivity
      have hexp :
          (1 + (q : ℝ) * δ + ((q : ℝ) * ((q : ℝ) - 1) / 2) * δ ^ 2) * (1 + δ) =
            1 + ((q + 1 : ℕ) : ℝ) * δ + (((q + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) - 1) / 2) * δ ^ 2 +
              ((q : ℝ) * ((q : ℝ) - 1) / 2) * δ ^ 3 := by
        push_cast; ring
      linarith

/-- **WEIGHTED 1-STEP DIAGONAL FOURIER BARRIER AT `p = 1 / 2` (`[IR1B]`)**:
NO uniformly comparable (`0 < c ≤ ‖w n k‖ ≤ C`) family of diagonal Fourier weights can satisfy a
`1`-step `L^2` contraction `‖W_{n+1} (shellOp n f)‖_2^2 ≤ ‖W_n f‖_2^2` for all `n, f`!
Proof: every diagonal Fourier weight commutes with the unitary shift `T`, so the identical
contraction applies to `shiftedShellOp n`, forcing `∑_ξ ‖shiftedSyrCharFun (4*q) ξ‖^2 = O(q)`,
contradicting Stage 486's exponential blowup `≥ (32,921 / 32,768)^q`! -/
theorem weighted_one_step_fourier_barrier {c C : ℝ} (hc : 0 < c)
    (w : (n : ℕ) → ZMod (2 * 3 ^ n) → ℂ)
    (hw : ∀ n k, c ≤ ‖w n k‖ ∧ ‖w n k‖ ≤ C) :
    ¬ (∀ (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ),
        ∑ t : ZMod (2 * 3 ^ (n + 1)),
            ‖fourierDiagOp (2 * 3 ^ (n + 1)) (w (n + 1)) (shellOp n f) t‖ ^ 2 ≤
          ∑ t : ZMod (2 * 3 ^ n),
            ‖fourierDiagOp (2 * 3 ^ n) (w n) f t‖ ^ 2) := by
  intro hcontr
  -- 1. Uniform upper bound on ‖shiftedShellCharVec n‖_2^2 for ALL n : ℕ!
  have hsh_step : ∀ n : ℕ,
      ∑ t : ZMod (2 * 3 ^ (n + 1)),
          ‖fourierDiagOp (2 * 3 ^ (n + 1)) (w (n + 1)) (shiftedShellCharVec (n + 1)) t‖ ^ 2 ≤
        ∑ t : ZMod (2 * 3 ^ n),
          ‖fourierDiagOp (2 * 3 ^ n) (w n) (shiftedShellCharVec n) t‖ ^ 2 := by
    intro n
    rw [shiftedShellCharVec_succ_eq_shiftedShellOp n,
      fourierDiagOp_shiftedShellOp_norm_sq n (w (n + 1)) (shiftedShellCharVec n)]
    exact hcontr n (shiftedShellCharVec n)
  have hsh_le0 : ∀ n : ℕ,
      ∑ t : ZMod (2 * 3 ^ n),
          ‖fourierDiagOp (2 * 3 ^ n) (w n) (shiftedShellCharVec n) t‖ ^ 2 ≤
        ∑ t : ZMod (2 * 3 ^ 0),
          ‖fourierDiagOp (2 * 3 ^ 0) (w 0) (shiftedShellCharVec 0) t‖ ^ 2 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (hsh_step n).trans ih
  have hcomp_lb : ∀ (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ),
      c ^ 2 * ∑ t : ZMod (2 * 3 ^ n), ‖f t‖ ^ 2 ≤
        ∑ t : ZMod (2 * 3 ^ n), ‖fourierDiagOp (2 * 3 ^ n) (w n) f t‖ ^ 2 := by
    intro n f
    rw [fourierDiagOp_norm_sq]
    have hP := dftL_plancherel (2 * 3 ^ n) f
    have hLpos : (0 : ℝ) < ((2 * 3 ^ n : ℕ) : ℝ) := by positivity
    have hsum_ge :
        c ^ 2 * ∑ k : ZMod (2 * 3 ^ n), ‖dftL (2 * 3 ^ n) f k‖ ^ 2 ≤
          ∑ k : ZMod (2 * 3 ^ n), ‖w n k‖ ^ 2 * ‖dftL (2 * 3 ^ n) f k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hwk := (hw n k).1
      have hsq : c ^ 2 ≤ ‖w n k‖ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    calc c ^ 2 * ∑ t : ZMod (2 * 3 ^ n), ‖f t‖ ^ 2
        = ((2 * 3 ^ n : ℕ) : ℝ)⁻¹ * (c ^ 2 * (((2 * 3 ^ n : ℕ) : ℝ) * ∑ t : ZMod (2 * 3 ^ n), ‖f t‖ ^ 2)) := by
            field_simp [hLpos.ne']
      _ = ((2 * 3 ^ n : ℕ) : ℝ)⁻¹ * (c ^ 2 * ∑ k : ZMod (2 * 3 ^ n), ‖dftL (2 * 3 ^ n) f k‖ ^ 2) := by
            rw [hP]
      _ ≤ ((2 * 3 ^ n : ℕ) : ℝ)⁻¹ * ∑ k : ZMod (2 * 3 ^ n), ‖w n k‖ ^ 2 * ‖dftL (2 * 3 ^ n) f k‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hLpos.le)
  let B₀ : ℝ :=
    (∑ t : ZMod (2 * 3 ^ 0), ‖fourierDiagOp (2 * 3 ^ 0) (w 0) (shiftedShellCharVec 0) t‖ ^ 2) / c ^ 2
  have hB₀_nn : 0 ≤ B₀ := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg c)
  have hshell_ub : ∀ n : ℕ, ∑ t : ZMod (2 * 3 ^ n), ‖shiftedShellCharVec n t‖ ^ 2 ≤ B₀ := by
    intro n
    have h1 := (hcomp_lb n (shiftedShellCharVec n)).trans (hsh_le0 n)
    rw [le_div_iff₀ (sq_pos_of_pos hc), mul_comm]
    exact h1
  -- 2. Linear O(M) bound on ∑_{ξ : ZMod (3^M)} ‖shiftedSyrCharFun M ξ‖^2!
  have hfull_lin : ∀ M : ℕ,
      ∑ ξ : ZMod (3 ^ M), ‖shiftedSyrCharFun M ξ‖ ^ 2 ≤ 1 + (M : ℝ) * B₀ := by
    intro M
    induction M with
    | zero =>
        have h0 : ∑ ξ : ZMod (3 ^ 0), ‖shiftedSyrCharFun 0 ξ‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single (0 : ZMod (3 ^ 0))]
          · unfold shiftedSyrCharFun dft3
            simp only [zero_mul, e3_zero, mul_one]
            have hs : ∑ x : ZMod (3 ^ 0), (shiftedSyrMeasure 0 x : ℂ) = 1 := by
              exact_mod_cast shiftedSyrMeasure_sum_eq_one 0
            rw [hs, norm_one, one_pow]
          · intro b _ hb; exact absurd (Subsingleton.elim (α := ZMod 1) b 0) hb
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h0]; simp
    | succ M ih =>
        rw [shiftedSyrCharFun_l2_shell_step M]
        have hsh := hshell_ub M
        push_cast; linarith
  -- 3. Contradict exponential blowup ≥ (32921 / 32768)^q!
  have hblow := shiftedSyrMeasure_l2_and_fourier_sharp_32921_blowup.2.1
  let δ : ℝ := 153 / 32768
  have hδ_pos : 0 < δ := by norm_num [δ]
  have h1δ : (32921 / 32768 : ℝ) = 1 + δ := by norm_num [δ]
  obtain ⟨q, hq⟩ := exists_nat_gt (1 + 8 * B₀ / δ ^ 2)
  have hlow := hblow q
  have hup := hfull_lin (4 * q)
  have hquad := one_add_quad_le_pow hδ_pos.le q
  rw [← h1δ] at hquad
  have hcomb : 1 + (q : ℝ) * δ + ((q : ℝ) * ((q : ℝ) - 1) / 2) * δ ^ 2 ≤ 1 + ((4 * q : ℕ) : ℝ) * B₀ :=
    hquad.trans (hlow.trans hup)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have hnn : 0 ≤ 8 * B₀ / δ ^ 2 := by positivity
    linarith
  have hq_gt : 8 * B₀ / δ ^ 2 < (q : ℝ) - 1 := by linarith
  have hmul_gt : 8 * B₀ < ((q : ℝ) - 1) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ_pos)).mp hq_gt
  have h4q : ((4 * q : ℕ) : ℝ) * B₀ = (q : ℝ) * (4 * B₀) := by push_cast; ring
  rw [h4q] at hcomb
  have hstrict : (q : ℝ) * (4 * B₀) < ((q : ℝ) * ((q : ℝ) - 1) / 2) * δ ^ 2 := by
    have hlt1 : 4 * B₀ < ((q : ℝ) - 1) * δ ^ 2 / 2 :=
      (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    have hlt2 : (q : ℝ) * (4 * B₀) < (q : ℝ) * (((q : ℝ) - 1) * δ ^ 2 / 2) :=
      mul_lt_mul_of_pos_left hlt1 hq_pos
    have heq : (q : ℝ) * (((q : ℝ) - 1) * δ ^ 2 / 2) = ((q : ℝ) * ((q : ℝ) - 1) / 2) * δ ^ 2 := by
      ring
    linarith
  have hqd_pos : 0 < (q : ℝ) * δ := mul_pos hq_pos hδ_pos
  linarith

-- ============================================================================
-- §3. THE ALL-`d` OPERATOR-NORM ILLUSION THEOREM (`[IR1B]`, `∀ p ∈ (0, 1), ∀ d ≥ 1`)
-- ============================================================================

/-- `d`-step iterated `p`-parametric shell operator `A_{n+d-1}^{(p)} ⋯ A_n^{(p)}`. -/
noncomputable def shellOpPIter (p : ℝ) (n : ℕ) :
    (d : ℕ) → (ZMod (2 * 3 ^ n) → ℂ) → (ZMod (2 * 3 ^ (n + d)) → ℂ)
  | 0, f => f
  | d + 1, f => shellOpP p (n + d) (shellOpPIter p n d f)

/-- Uniqueness of solutions to `u(t + 1) - (1 - p) · u(t) = p · shellLift n f t` on `ZMod (2 · 3^(n+1))`. -/
theorem shellOpP_eq_unique {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ)
    (f : ZMod (2 * 3 ^ n) → ℂ) (u : ZMod (2 * 3 ^ (n + 1)) → ℂ)
    (hu : ∀ t, u (t + 1) - ((1 - p : ℝ) : ℂ) * u t = (p : ℂ) * shellLift n f t) :
    u = shellOpP p n f := by
  let L := 2 * 3 ^ (n + 1)
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  let d : ZMod L → ℂ := fun t => u t - shellOpP p n f t
  have hd_step : ∀ t : ZMod L, d (t + 1) = (r : ℂ) * d t := by
    intro t
    have h1 := hu t
    have h2 := shellOpP_recurrence hp0 hp1.le n f t
    dsimp only [d, r]
    linear_combination h1 - h2
  have hd_pow : ∀ k : ℕ, ∀ t : ZMod L, d (t + (k : ZMod L)) = ((r : ℂ) ^ k) * d t := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ihk =>
        intro t
        have hadd : t + ((k + 1 : ℕ) : ZMod L) = (t + (k : ZMod L)) + 1 := by push_cast; ring
        rw [hadd, hd_step, ihk t, pow_succ' (r : ℂ) k]; ring
  funext t
  have hper := hd_pow L t
  have hLzero : (L : ZMod L) = 0 := ZMod.natCast_self L
  rw [hLzero, add_zero] at hper
  have hfac : (1 - (r : ℂ) ^ L) * d t = 0 := by linear_combination hper
  have hne : (1 : ℂ) - (r : ℂ) ^ L ≠ 0 := by
    intro h0
    have h1 : (r : ℂ) ^ L = 1 := sub_eq_zero.mp h0 |>.symm
    have h1r : r ^ L = 1 := by exact_mod_cast h1
    have hlt : r ^ L < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)

/-- Exact positive-kernel cyclic convolution formula for `shellOpP p n`:
`(A_n^{(p)} f)(t) = (p / (1 - (1 - p)^L)) ∑_{u = 0}^{L - 1} (1 - p)^u · shellLift n f (t - (u + 1))`! -/
theorem shellOpP_eq_conv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ)
    (f : ZMod (2 * 3 ^ n) → ℂ) (t : ZMod (2 * 3 ^ (n + 1))) :
    shellOpP p n f t =
      ((p / (1 - (1 - p) ^ (2 * 3 ^ (n + 1))) : ℝ) : ℂ) *
        ∑ u ∈ Finset.range (2 * 3 ^ (n + 1)),
          (((1 - p) ^ u : ℝ) : ℂ) * shellLift n f (t - ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + 1)))) := by
  let L := 2 * 3 ^ (n + 1)
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hden_ne : (1 - r ^ L : ℝ) ≠ 0 := by
    have hlt : r ^ L < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
    linarith
  have hden_neC : ((1 - r ^ L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_ne
  let uFn : ZMod L → ℂ := fun s =>
    ((p / (1 - r ^ L) : ℝ) : ℂ) *
      ∑ u ∈ Finset.range L, ((r ^ u : ℝ) : ℂ) * shellLift n f (s - ((u + 1 : ℕ) : ZMod L))
  have hu : ∀ s : ZMod L, uFn (s + 1) - ((1 - p : ℝ) : ℂ) * uFn s = (p : ℂ) * shellLift n f s := by
    intro s
    dsimp only [uFn]
    let term : ℕ → ℂ := fun u => ((r ^ u : ℝ) : ℂ) * shellLift n f (s - (u : ZMod L))
    have hS1 :
        ∑ u ∈ Finset.range L, ((r ^ u : ℝ) : ℂ) * shellLift n f (s + 1 - ((u + 1 : ℕ) : ZMod L)) =
          ∑ u ∈ Finset.range L, term u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [term]
      congr 2; push_cast; ring
    have hS2 :
        ((r : ℂ)) * ∑ u ∈ Finset.range L, ((r ^ u : ℝ) : ℂ) * shellLift n f (s - ((u + 1 : ℕ) : ZMod L)) =
          ∑ u ∈ Finset.range L, term (u + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [term]
      rw [← mul_assoc]
      congr 1
      push_cast; rw [pow_succ' (r : ℂ) u]
    have htele : ∑ u ∈ Finset.range L, term u - ∑ u ∈ Finset.range L, term (u + 1) =
        term 0 - term L := by
      have h1 : ∑ u ∈ Finset.range (L + 1), term u = (∑ u ∈ Finset.range L, term (u + 1)) + term 0 :=
        Finset.sum_range_succ' term L
      have h2 : ∑ u ∈ Finset.range (L + 1), term u = (∑ u ∈ Finset.range L, term u) + term L :=
        Finset.sum_range_succ term L
      linear_combination h1 - h2
    have hdiff : term 0 - term L = ((1 - r ^ L : ℝ) : ℂ) * shellLift n f s := by
      dsimp only [term]
      have hLzero : (L : ZMod L) = 0 := ZMod.natCast_self L
      rw [Nat.cast_zero, sub_zero, hLzero, sub_zero, pow_zero]
      push_cast; ring
    calc ((p / (1 - r ^ L) : ℝ) : ℂ) *
            ∑ u ∈ Finset.range L, ((r ^ u : ℝ) : ℂ) * shellLift n f (s + 1 - ((u + 1 : ℕ) : ZMod L)) -
          ((1 - p : ℝ) : ℂ) *
            (((p / (1 - r ^ L) : ℝ) : ℂ) *
              ∑ u ∈ Finset.range L, ((r ^ u : ℝ) : ℂ) * shellLift n f (s - ((u + 1 : ℕ) : ZMod L)))
        = ((p / (1 - r ^ L) : ℝ) : ℂ) *
            (∑ u ∈ Finset.range L, term u - ∑ u ∈ Finset.range L, term (u + 1)) := by
              rw [hS1, ← hS2]; dsimp only [r]; ring
      _ = ((p / (1 - r ^ L) : ℝ) : ℂ) * (((1 - r ^ L : ℝ) : ℂ) * shellLift n f s) := by
            rw [htele, hdiff]
      _ = (p : ℂ) * shellLift n f s := by
            rw [Complex.ofReal_div]
            field_simp [hden_neC]
  exact (congrFun (shellOpP_eq_unique hp0 hp1 n f uFn hu) t).symm

/-- Exact `L^∞` contraction of `shellOpP p n`: `∀ s, ‖f s‖ ≤ C → ∀ t, ‖shellOpP p n f t‖ ≤ C`! -/
theorem shellOpP_norm_le_sup {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ)
    {C : ℝ} (f : ZMod (2 * 3 ^ n) → ℂ) (hf : ∀ s, ‖f s‖ ≤ C)
    (t : ZMod (2 * 3 ^ (n + 1))) : ‖shellOpP p n f t‖ ≤ C := by
  let L := 2 * 3 ^ (n + 1)
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hden_pos : 0 < 1 - r ^ L := by
    have hlt : r ^ L < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
    linarith
  rw [shellOpP_eq_conv hp0 hp1 n f t, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hp0 hden_pos)]
  have hsum : ‖∑ u ∈ Finset.range L, ((r ^ u : ℝ) : ℂ) *
      shellLift n f (t - ((u + 1 : ℕ) : ZMod L))‖ ≤
      ∑ u ∈ Finset.range L, r ^ u * C := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 u)]
    unfold shellLift
    rw [norm_mul, e3_norm, one_mul]
    exact mul_le_mul_of_nonneg_left (hf _) (pow_nonneg hr0.le u)
  have hgeom : ∑ u ∈ Finset.range L, r ^ u = (1 - r ^ L) / p := by
    rw [geom_sum_eq hr1.ne]
    have hne : r - 1 ≠ 0 := by linarith
    field_simp [hp0.ne', hne]
    dsimp only [r]; ring
  calc (p / (1 - r ^ L)) * ‖∑ u ∈ Finset.range L, ((r ^ u : ℝ) : ℂ) *
            shellLift n f (t - ((u + 1 : ℕ) : ZMod L))‖
      ≤ (p / (1 - r ^ L)) * ∑ u ∈ Finset.range L, r ^ u * C :=
          mul_le_mul_of_nonneg_left hsum (div_pos hp0 hden_pos).le
    _ = (p / (1 - r ^ L)) * ((1 - r ^ L) / p * C) := by
          rw [← Finset.sum_mul, hgeom]
    _ = C := by field_simp [hp0.ne', hden_pos.ne']

/-- Zero-phase flat pulse `v_{n, W}(t) = 1_{0 ≤ t < W}` on `ZMod (2 · 3^n)`. -/
def flatPulse (n W : ℕ) (t : ZMod (2 * 3 ^ n)) : ℂ :=
  if t.val < W then 1 else 0

theorem shellOpPIter_flatPulse_norm_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n W j : ℕ) (t : ZMod (2 * 3 ^ (n + j))) :
    ‖shellOpPIter p n j (flatPulse n W) t‖ ≤ 1 := by
  induction j with
  | zero =>
      unfold shellOpPIter flatPulse
      split_ifs <;> simp
  | succ j ih =>
      exact shellOpP_norm_le_sup hp0 hp1 (n + j) _ ih t

private theorem sum_range_mul_eq (m n : ℕ) (hn : 0 < n) (f : ℕ → ℝ) :
    ∑ u ∈ Finset.range (m * n), f u =
      ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range n, f (n * i + k) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun (p : ℕ × ℕ) _ => n * p.1 + p.2) ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    nlinarith
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    have h1 : p₁.1 = p₂.1 := by nlinarith
    have h2 : p₁.2 = p₂.2 := by nlinarith
    exact Prod.ext h1 h2
  · intro u hu
    rw [Finset.mem_range] at hu
    refine ⟨(u / n, u % n), ?_, Nat.div_add_mod u n⟩
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt u hn⟩
  · intro _ _; rfl

/-- Geometric tail envelope `Ψ_{p, W}(a) = 1` for `a < W`, `(1 - p/2)^{a - W}` for `a ≥ W`. -/
noncomputable def tailEnv (p : ℝ) (W a : ℕ) : ℝ :=
  if a < W then 1 else (1 - p / 2) ^ (a - W)

/-- Exact `j`-step periodic geometric tail-envelope bound for `shellOpPIter p n j (flatPulse n W)`:
for EVERY `j : ℕ` and `t : ZMod (2 · 3^(n + j))`:
`‖(A_{n+j-1}^{(p)} ⋯ A_n^{(p)} v_{n, W})(t)‖ ≤ (3 / (1 - (1 - p)^{2·3^n}))^j · tailEnv p W (t.val % (2·3^n))`! -/
theorem shellOpPIter_flatPulse_tail_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n W j : ℕ) (t : ZMod (2 * 3 ^ (n + j))) :
    ‖shellOpPIter p n j (flatPulse n W) t‖ ≤
      (3 / (1 - (1 - p) ^ (2 * 3 ^ n))) ^ j * tailEnv p W (t.val % (2 * 3 ^ n)) := by
  let L0 := 2 * 3 ^ n
  let r : ℝ := 1 - p
  let ρ : ℝ := 1 - p / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hr_le_ρ : r ≤ ρ := by dsimp only [r, ρ]; linarith
  have hden0_pos : 0 < 1 - r ^ L0 := by
    have hlt : r ^ L0 < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
    linarith
  have hPsi_le1 : ∀ a : ℕ, tailEnv p W a ≤ 1 := by
    intro a; unfold tailEnv; split_ifs
    · exact le_rfl
    · exact pow_le_one₀ hρ0.le hρ1.le
  have hPsi_nn : ∀ a : ℕ, 0 ≤ tailEnv p W a := by
    intro a; unfold tailEnv; split_ifs
    · norm_num
    · exact pow_nonneg hρ0.le _
  induction j with
  | zero =>
      simp only [pow_zero, one_mul, shellOpPIter, flatPulse]
      have hmod : t.val % (2 * 3 ^ n) = t.val := Nat.mod_eq_of_lt t.val_lt
      rw [hmod]
      unfold tailEnv
      split_ifs
      · simp
      · simp only [norm_zero]
        exact pow_nonneg (by linarith) _
  | succ j ih =>
      let Lm := 2 * 3 ^ (n + j + 1)
      have hdenm_pos : 0 < 1 - r ^ Lm := by
        have hlt : r ^ Lm < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
        linarith
      change ‖shellOpP p (n + j) (shellOpPIter p n j (flatPulse n W)) t‖ ≤ _
      rw [shellOpP_eq_conv hp0 hp1 (n + j) _ t, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hp0 hdenm_pos)]
      have hdvd_j : L0 ∣ 2 * 3 ^ (n + j) := by
        dsimp only [L0]; rw [pow_add, ← mul_assoc]; exact dvd_mul_right _ _
      have hdvd_m : L0 ∣ Lm := by
        dsimp only [L0, Lm]
        rw [show n + j + 1 = n + (j + 1) by omega, pow_add, ← mul_assoc]
        exact dvd_mul_right _ _
      have hproj_mod : ∀ s : ZMod Lm, (projShell (n + j) s).val % L0 = s.val % L0 := by
        intro s
        have hval : (projShell (n + j) s).val = s.val % (2 * 3 ^ (n + j)) := by
          unfold projShell
          conv_lhs => rw [← ZMod.natCast_zmod_val s]
          rw [map_natCast, ZMod.val_natCast]
        rw [hval, Nat.mod_mod_of_dvd _ hdvd_j]
      have hsub_mod : ∀ u : ℕ,
          ((t - ((u + 1 : ℕ) : ZMod Lm)).val) % L0 =
            (((t.val % L0 : ℕ) : ZMod L0) - ((u + 1 : ℕ) : ZMod L0)).val := by
        intro u
        let φ : ZMod Lm →+* ZMod L0 := ZMod.castHom hdvd_m (ZMod L0)
        have h1 : (φ (t - ((u + 1 : ℕ) : ZMod Lm))).val = (t - ((u + 1 : ℕ) : ZMod Lm)).val % L0 := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (t - ((u + 1 : ℕ) : ZMod Lm))]
          rw [map_natCast, ZMod.val_natCast]
        have h2 : φ (t - ((u + 1 : ℕ) : ZMod Lm)) = ((t.val % L0 : ℕ) : ZMod L0) - ((u + 1 : ℕ) : ZMod L0) := by
          rw [map_sub, map_natCast]
          congr 1
          conv_lhs => rw [← ZMod.natCast_zmod_val t]
          rw [map_natCast]
          have hcast : ((t.val : ℕ) : ZMod L0) = ((t.val % L0 : ℕ) : ZMod L0) := by
            apply ZMod.val_injective; simp
          exact hcast
        rw [← h1, h2]
      have hsum_ub :
          ‖∑ u ∈ Finset.range Lm, ((r ^ u : ℝ) : ℂ) *
              shellLift (n + j) (shellOpPIter p n j (flatPulse n W))
                (t - ((u + 1 : ℕ) : ZMod Lm))‖ ≤
            (3 / (1 - r ^ L0)) ^ j *
              ∑ u ∈ Finset.range Lm,
                r ^ u * tailEnv p W ((((t.val % L0 : ℕ) : ZMod L0) - ((u + 1 : ℕ) : ZMod L0)).val) := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 u)]
        unfold shellLift
        rw [norm_mul, e3_norm, one_mul]
        have hih := ih (projShell (n + j) (t - ((u + 1 : ℕ) : ZMod Lm)))
        rw [hproj_mod, hsub_mod u] at hih
        calc r ^ u * ‖shellOpPIter p n j (flatPulse n W) (projShell (n + j) (t - ((u + 1 : ℕ) : ZMod Lm)))‖
            ≤ r ^ u * ((3 / (1 - r ^ L0)) ^ j * tailEnv p W
                ((((t.val % L0 : ℕ) : ZMod L0) - ((u + 1 : ℕ) : ZMod L0)).val)) :=
                mul_le_mul_of_nonneg_left hih (pow_nonneg hr0.le u)
          _ = (3 / (1 - r ^ L0)) ^ j * (r ^ u * tailEnv p W
                ((((t.val % L0 : ℕ) : ZMod L0) - ((u + 1 : ℕ) : ZMod L0)).val)) := by ring
      -- Collapse 3^{j+1} blocks of length L0 via exact geometric factor (1 - r^{Lm}) / (1 - r^{L0})!
      let a : ℕ := t.val % L0
      let gMod : ℕ → ℝ := fun u => tailEnv p W ((((a : ℕ) : ZMod L0) - ((u + 1 : ℕ) : ZMod L0)).val)
      have hLm_eq : Lm = 3 ^ (j + 1) * L0 := by
        dsimp only [Lm, L0]; rw [show n + j + 1 = n + (j + 1) by omega, pow_add]; ring
      have hblock :
          ∑ u ∈ Finset.range Lm, r ^ u * gMod u =
            ((1 - r ^ Lm) / (1 - r ^ L0)) * ∑ u' ∈ Finset.range L0, r ^ u' * gMod u' := by
        rw [hLm_eq, sum_range_mul_eq (3 ^ (j + 1)) L0 (by positivity)]
        have hper_g : ∀ q u', gMod (L0 * q + u') = gMod u' := by
          intro q u'
          dsimp only [gMod]
          rw [show L0 * q + u' + 1 = L0 * q + (u' + 1) by omega]
          rw [show ((L0 * q + (u' + 1) : ℕ) : ZMod L0) = ((u' + 1 : ℕ) : ZMod L0) by
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self L0, zero_mul, zero_add]]
        have hinner : ∀ q : ℕ,
            ∑ u' ∈ Finset.range L0, r ^ (L0 * q + u') * gMod (L0 * q + u') =
              (r ^ L0) ^ q * ∑ u' ∈ Finset.range L0, r ^ u' * gMod u' := by
          intro q
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u' _ => ?_
          rw [hper_g q u', pow_add, pow_mul, mul_assoc]
        simp_rw [hinner, ← Finset.sum_mul]
        congr 1
        have hrL0_lt : r ^ L0 < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
        rw [geom_sum_eq hrL0_lt.ne, ← pow_mul, mul_comm L0, ← hLm_eq]
        have hne : r ^ L0 - 1 ≠ 0 := by linarith
        field_simp [hden0_pos.ne', hne]
        ring
      -- Core 1-step envelope inequality: p * ∑_{u' < L0} r^{u'} gMod u' ≤ 3 * tailEnv p W a!
      have ha_lt : a < L0 := Nat.mod_lt t.val (by positivity)
      have hcore : p * ∑ u' ∈ Finset.range L0, r ^ u' * gMod u' ≤ 3 * tailEnv p W a := by
        by_cases haW : a < W
        · have h1 : tailEnv p W a = 1 := by unfold tailEnv; simp [haW]
          rw [h1, mul_one]
          have hle : ∑ u' ∈ Finset.range L0, r ^ u' * gMod u' ≤ ∑ u' ∈ Finset.range L0, r ^ u' :=
            Finset.sum_le_sum fun u' _ => mul_le_of_le_one_right (pow_nonneg hr0.le u') (hPsi_le1 _)
          have hgeom : p * ∑ u' ∈ Finset.range L0, r ^ u' = 1 - r ^ L0 := by
            rw [geom_sum_eq hr1.ne]
            have hne : r - 1 ≠ 0 := by linarith
            field_simp [hne]; dsimp only [r]; ring
          have hrpow_nn : 0 ≤ r ^ L0 := pow_nonneg hr0.le L0
          nlinarith [mul_le_mul_of_nonneg_left hle hp0.le]
        · have hWa : W ≤ a := Nat.le_of_not_lt haW
          have h1 : tailEnv p W a = ρ ^ (a - W) := by unfold tailEnv; simp [haW, ρ]
          rw [h1]
          let m0 : ℕ := a - W
          have hm0_le : m0 ≤ L0 := by omega
          have hsplit : ∑ u' ∈ Finset.range L0, r ^ u' * gMod u' =
              (∑ u' ∈ Finset.range m0, r ^ u' * gMod u') +
              (∑ u' ∈ Finset.Ico m0 L0, r ^ u' * gMod u') := by
            rw [← Finset.sum_union]
            · congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
            · rw [Finset.disjoint_left]; intro x hx1 hx2
              simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
          rw [hsplit, mul_add]
          -- Part 1: u' < a - W => p * ∑ ≤ 2 * ρ^(a - W)
          have hpart1 : p * ∑ u' ∈ Finset.range m0, r ^ u' * gMod u' ≤ 2 * ρ ^ m0 := by
            by_cases hm0 : m0 = 0
            · rw [hm0]; simp
            · have hm0_pos : 1 ≤ m0 := Nat.pos_of_ne_zero hm0
              have hterm : ∀ u' ∈ Finset.range m0,
                  r ^ u' * gMod u' = ρ ^ (m0 - 1) * (r / ρ) ^ u' := by
                intro u' hu'
                rw [Finset.mem_range] at hu'
                have hsub_val : ((((a : ℕ) : ZMod L0) - ((u' + 1 : ℕ) : ZMod L0)).val) = a - (u' + 1) := by
                  have hlt : a - (u' + 1) < L0 := by omega
                  have hnat : ((a - (u' + 1) : ℕ) : ZMod L0) =
                      ((a : ℕ) : ZMod L0) - ((u' + 1 : ℕ) : ZMod L0) := by
                    rw [Nat.cast_sub (by omega)]
                  rw [← hnat, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
                have hgeW : ¬ (a - (u' + 1) < W) := by omega
                have hexp : a - (u' + 1) - W = m0 - 1 - u' := by omega
                dsimp only [gMod]
                rw [hsub_val]
                unfold tailEnv
                simp only [hgeW, ↓reduceIte, hexp]
                change r ^ u' * ρ ^ (m0 - 1 - u') = ρ ^ (m0 - 1) * (r / ρ) ^ u'
                have hρ_split : ρ ^ (m0 - 1) = ρ ^ (m0 - 1 - u') * ρ ^ u' := by
                  rw [← pow_add]; congr 1; omega
                rw [div_pow, hρ_split]
                field_simp [(pow_pos hρ0 u').ne']
              rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
              have hrρ_lt : r / ρ < 1 := (div_lt_one hρ0).mpr (by dsimp only [r, ρ]; linarith)
              have hgeom1 : ∑ u' ∈ Finset.range m0, (r / ρ) ^ u' ≤ 1 / (1 - r / ρ) := by
                rw [geom_sum_eq hrρ_lt.ne]
                have hden : 0 < 1 - r / ρ := by linarith
                have hne : r / ρ - 1 ≠ 0 := by linarith
                have hrew : ((r / ρ) ^ m0 - 1) / (r / ρ - 1) = (1 - (r / ρ) ^ m0) / (1 - r / ρ) := by
                  field_simp [hden.ne', hne]; ring
                rw [hrew]
                exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (div_nonneg hr0.le hρ0.le) m0]) hden.le
              have hfac : p * (ρ ^ (m0 - 1) * (1 / (1 - r / ρ))) = 2 * ρ ^ m0 := by
                have h1 : 1 - r / ρ = p / (2 * ρ) := by
                  field_simp [hρ0.ne']; dsimp only [r, ρ]; ring
                have hρm : ρ ^ m0 = ρ ^ (m0 - 1) * ρ := by
                  conv_lhs => rw [show m0 = (m0 - 1) + 1 by omega, pow_succ]
                rw [h1, hρm]
                field_simp [hp0.ne', hρ0.ne']
              calc p * (ρ ^ (m0 - 1) * ∑ u' ∈ Finset.range m0, (r / ρ) ^ u')
                  ≤ p * (ρ ^ (m0 - 1) * (1 / (1 - r / ρ))) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hgeom1 (pow_nonneg hρ0.le _)) hp0.le
                _ = 2 * ρ ^ m0 := hfac
          -- Part 2: m0 ≤ u' < L0 => p * ∑ ≤ r^m0 ≤ ρ^m0
          have hpart2 : p * ∑ u' ∈ Finset.Ico m0 L0, r ^ u' * gMod u' ≤ ρ ^ m0 := by
            have hle : ∑ u' ∈ Finset.Ico m0 L0, r ^ u' * gMod u' ≤
                ∑ u' ∈ Finset.Ico m0 L0, r ^ u' :=
              Finset.sum_le_sum fun u' _ => mul_le_of_le_one_right (pow_nonneg hr0.le u') (hPsi_le1 _)
            have hIco : ∑ u' ∈ Finset.Ico m0 L0, r ^ u' = (r ^ m0 - r ^ L0) / p := by
              have hadd : (∑ u' ∈ Finset.range m0, r ^ u') + (∑ u' ∈ Finset.Ico m0 L0, r ^ u') =
                  ∑ u' ∈ Finset.range L0, r ^ u' := by
                rw [← Finset.sum_union]
                · congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
                · rw [Finset.disjoint_left]; intro x hx1 hx2
                  simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
              have hg1 := geom_sum_eq hr1.ne m0
              have hg2 := geom_sum_eq hr1.ne L0
              rw [hg1, hg2] at hadd
              have hne : r - 1 ≠ 0 := by linarith
              have hsub : ∑ u' ∈ Finset.Ico m0 L0, r ^ u' =
                  (r ^ L0 - 1) / (r - 1) - (r ^ m0 - 1) / (r - 1) := by linarith
              rw [hsub]
              field_simp [hp0.ne', hne]; dsimp only [r]; ring
            have hrm : r ^ m0 ≤ ρ ^ m0 := pow_le_pow_left₀ hr0.le hr_le_ρ m0
            calc p * ∑ u' ∈ Finset.Ico m0 L0, r ^ u' * gMod u'
                ≤ p * ∑ u' ∈ Finset.Ico m0 L0, r ^ u' := mul_le_mul_of_nonneg_left hle hp0.le
              _ = r ^ m0 - r ^ L0 := by rw [hIco]; field_simp [hp0.ne']
              _ ≤ r ^ m0 := by linarith [pow_nonneg hr0.le L0]
              _ ≤ ρ ^ m0 := hrm
          linarith
      -- Assemble the inductive step!
      calc (p / (1 - r ^ Lm)) *
              ‖∑ u ∈ Finset.range Lm, ((r ^ u : ℝ) : ℂ) *
                shellLift (n + j) (shellOpPIter p n j (flatPulse n W)) (t - ((u + 1 : ℕ) : ZMod Lm))‖
          ≤ (p / (1 - r ^ Lm)) *
              ((3 / (1 - r ^ L0)) ^ j * ∑ u ∈ Finset.range Lm, r ^ u * gMod u) :=
              mul_le_mul_of_nonneg_left hsum_ub (div_pos hp0 hdenm_pos).le
        _ = (3 / (1 - r ^ L0)) ^ j * ((1 - r ^ L0)⁻¹ * (p * ∑ u' ∈ Finset.range L0, r ^ u' * gMod u')) := by
              rw [hblock]; field_simp [hdenm_pos.ne', hden0_pos.ne']
        _ ≤ (3 / (1 - r ^ L0)) ^ j * ((1 - r ^ L0)⁻¹ * (3 * tailEnv p W a)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hcore (inv_nonneg.mpr hden0_pos.le)) (by positivity)
        _ = (3 / (1 - r ^ L0)) ^ (j + 1) * tailEnv p W a := by
              rw [pow_succ]; ring

/-- Causal `p`-geometric flat-pulse iterate `g_j(t)` on `ℕ` (the exact `n → ∞` limit of
`shellOpPIter p n j (flatPulse n W)` on `[0, W)`). -/
noncomputable def causalPulse (p : ℝ) (W : ℕ) : ℕ → ℕ → ℝ
  | 0, t => if t < W then 1 else 0
  | j + 1, t => ∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s) * causalPulse p W j s

private theorem causalPulse_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (W j t : ℕ) :
    0 ≤ causalPulse p W j t ∧ causalPulse p W j t ≤ 1 := by
  have hr0 : 0 < 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  induction j generalizing t with
  | zero =>
      unfold causalPulse; split_ifs <;> norm_num
  | succ j ih =>
      unfold causalPulse
      refine ⟨Finset.sum_nonneg fun s _ =>
          mul_nonneg (mul_nonneg hp0.le (pow_nonneg hr0.le _)) (ih s).1, ?_⟩
      have hle : ∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s) * causalPulse p W j s ≤
          ∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s) :=
        Finset.sum_le_sum fun s _ =>
          mul_le_of_le_one_right (mul_nonneg hp0.le (pow_nonneg hr0.le _)) (ih s).2
      have hrev : ∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s) =
          1 - (1 - p) ^ t := by
        rw [← Finset.mul_sum, Finset.sum_range_reflect (fun u => (1 - p) ^ u) t,
          geom_sum_eq hr1.ne]
        have hne : (1 - p) - 1 ≠ 0 := by linarith
        field_simp [hne]; ring
      linarith [pow_nonneg hr0.le t]

/-- Exact 4-line causal deficit bound: `∑_{t < W} (1 - causalPulse p W j t) ≤ j / p`! -/
private theorem causalPulse_deficit_sum_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (W j : ℕ) :
    ∑ t ∈ Finset.range W, (1 - causalPulse p W j t) ≤ (j : ℝ) / p := by
  have hr0 : 0 < 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  have hrev_geom : ∀ t : ℕ, ∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s) = 1 - (1 - p) ^ t := by
    intro t
    rw [← Finset.mul_sum, Finset.sum_range_reflect (fun u => (1 - p) ^ u) t, geom_sum_eq hr1.ne]
    have hne : (1 - p) - 1 ≠ 0 := by linarith
    field_simp [hne]; ring
  induction j with
  | zero =>
      have h0 : ∑ t ∈ Finset.range W, (1 - causalPulse p W 0 t) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          rw [Finset.mem_range] at ht; unfold causalPulse; simp [ht]
      rw [h0]; simp
  | succ j ih =>
      have hstep : ∀ t : ℕ,
          1 - causalPulse p W (j + 1) t =
            (1 - p) ^ t + ∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s) * (1 - causalPulse p W j s) := by
        intro t
        have hg := hrev_geom t
        simp only [causalPulse]
        have hsplit : ∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s) * (1 - causalPulse p W j s) =
            (∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s)) -
            (∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s) * causalPulse p W j s) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
        linarith
      simp_rw [hstep, Finset.sum_add_distrib]
      have h1 : ∑ t ∈ Finset.range W, (1 - p) ^ t ≤ 1 / p := by
        rw [geom_sum_eq hr1.ne]
        have hne : (1 - p) - 1 ≠ 0 := by linarith
        have hrew : ((1 - p) ^ W - 1) / ((1 - p) - 1) = (1 - (1 - p) ^ W) / p := by
          field_simp [hp0.ne', hne]; ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le W]) hp0.le
      have h2 : ∑ t ∈ Finset.range W,
            ∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s) * (1 - causalPulse p W j s) ≤
          ∑ s ∈ Finset.range W, (1 - causalPulse p W j s) := by
        have hswap :
            ∑ t ∈ Finset.range W,
              ∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s) * (1 - causalPulse p W j s) =
            ∑ s ∈ Finset.range W,
              (1 - causalPulse p W j s) * ∑ t ∈ Finset.Ico (s + 1) W, p * (1 - p) ^ (t - 1 - s) := by
          have h1s : ∀ t ∈ Finset.range W,
              ∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s) * (1 - causalPulse p W j s) =
                ∑ s ∈ Finset.range W,
                  if s < t then p * (1 - p) ^ (t - 1 - s) * (1 - causalPulse p W j s) else 0 := by
            intro t ht
            rw [Finset.mem_range] at ht
            rw [← Finset.sum_filter]
            congr 1; ext s; simp only [Finset.mem_range, Finset.mem_filter]; omega
          rw [Finset.sum_congr rfl h1s, Finset.sum_comm]
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hset : (Finset.range W).filter (fun t => s < t) = Finset.Ico (s + 1) W := by
            ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hset]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hswap]
        refine Finset.sum_le_sum fun s hs => ?_
        have hdef_nn : 0 ≤ 1 - causalPulse p W j s := by linarith [(causalPulse_bounds hp0 hp1 W j s).2]
        have hinner_le : ∑ t ∈ Finset.Ico (s + 1) W, p * (1 - p) ^ (t - 1 - s) ≤ 1 := by
          have hshift : ∑ t ∈ Finset.Ico (s + 1) W, p * (1 - p) ^ (t - 1 - s) =
              ∑ u ∈ Finset.range (W - (s + 1)), p * (1 - p) ^ u := by
            refine Finset.sum_bij (fun t _ => t - (s + 1)) ?_ ?_ ?_ ?_
            · intro t ht; simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢; omega
            · intro t₁ ht₁ t₂ ht₂ h; simp only [Finset.mem_Ico] at ht₁ ht₂; omega
            · intro u hu; simp only [Finset.mem_range] at hu
              refine ⟨u + (s + 1), by simp only [Finset.mem_Ico]; omega, by omega⟩
            · intro t ht; simp only [Finset.mem_Ico] at ht; congr 2; omega
          rw [hshift, ← Finset.mul_sum, geom_sum_eq hr1.ne]
          have hne : (1 - p) - 1 ≠ 0 := by linarith
          have hrew : p * (((1 - p) ^ (W - (s + 1)) - 1) / ((1 - p) - 1)) = 1 - (1 - p) ^ (W - (s + 1)) := by
            field_simp [hne]; ring
          rw [hrew]; linarith [pow_nonneg hr0.le (W - (s + 1))]
        exact mul_le_of_le_one_right hdef_nn hinner_le
      have hcast : ((j + 1 : ℕ) : ℝ) / p = 1 / p + (j : ℝ) / p := by push_cast; ring
      linarith

/-- Exact `3`-adic block phase `ω^{q · 2^s}` (`e3 1 (q · 2^s)`). -/
noncomputable def blockPhase (q s : ℕ) : ℂ :=
  e3 1 ((q * 2 ^ s : ℕ) : ZMod 3)

/-- Causal `3`-adic block limit at the final step `d + 1` on block `q ∈ {0, 1, 2}`. -/
noncomputable def causalBlock (p : ℝ) (W d q t : ℕ) : ℂ :=
  ∑ s ∈ Finset.range t,
    ((p * (1 - p) ^ (t - 1 - s) : ℝ) : ℂ) * blockPhase q s * (causalPulse p W d s : ℂ)

/-- Exact periodic-`2` steady-state limit on blocks `q = 1, 2`. -/
noncomputable def steadyBlock (p : ℝ) (q t : ℕ) : ℂ :=
  if t % 2 = 0 then
    (e3 1 ((2 * q : ℕ) : ZMod 3) + ((1 - p : ℝ) : ℂ) * e3 1 ((q : ℕ) : ZMod 3)) / ((2 - p : ℝ) : ℂ)
  else
    (e3 1 ((q : ℕ) : ZMod 3) + ((1 - p : ℝ) : ℂ) * e3 1 ((2 * q : ℕ) : ZMod 3)) / ((2 - p : ℝ) : ℂ)

private theorem e3_one_sum_eq_zero : e3 1 1 + e3 1 2 = -1 := by
  have hne : e3 1 1 - 1 ≠ 0 := sub_ne_zero.mpr (e3_ne_one_of_ne_zero (by decide))
  have hcube : (e3 1 1 - 1) * (1 + e3 1 1 + e3 1 2) = 0 := by
    have h11 : e3 1 1 * e3 1 1 = e3 1 2 := by rw [← e3_add]; congr 1
    have h12 : e3 1 1 * e3 1 2 = 1 := by
      rw [← e3_add]; have h3 : (1 : ZMod (3 ^ 1)) + 2 = 0 := by decide
      rw [h3, e3_zero]
    linear_combination h11 + h12
  have h0 : 1 + e3 1 1 + e3 1 2 = 0 := (mul_eq_zero.mp hcube).resolve_left hne
  linear_combination h0

private theorem steadyBlock_norm_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {q : ℕ}
    (hq : q = 1 ∨ q = 2) (t : ℕ) :
    ‖steadyBlock p q t‖ ^ 2 = (1 - p + p ^ 2) / (2 - p) ^ 2 ∧ ‖steadyBlock p q t‖ ≤ 1 := by
  have h2p : 0 < 2 - p := by linarith
  have hnorm_pair : ∀ (a b : ZMod (3 ^ 1)), (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) →
      ‖e3 1 a + ((1 - p : ℝ) : ℂ) * e3 1 b‖ ^ 2 = 1 - p + p ^ 2 := by
    intro a b hab
    have hstar : starRingEnd ℂ (e3 1 a) = e3 1 b ∧ starRingEnd ℂ (e3 1 b) = e3 1 a ∧
        e3 1 a * e3 1 b = 1 ∧ e3 1 a * e3 1 a + e3 1 b * e3 1 b = -1 := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by rw [e3_conj]; rfl, by rw [e3_conj]; rfl, ?_, ?_⟩
        · rw [← e3_add]; have h : (1 : ZMod (3 ^ 1)) + 2 = 0 := by decide
          rw [h, e3_zero]
        · rw [← e3_add, ← e3_add]
          have h1 : (1 : ZMod (3 ^ 1)) + 1 = 2 := by decide
          have h2 : (2 : ZMod (3 ^ 1)) + 2 = 1 := by decide
          rw [h1, h2, add_comm]; exact e3_one_sum_eq_zero
      · refine ⟨by rw [e3_conj]; rfl, by rw [e3_conj]; rfl, ?_, ?_⟩
        · rw [← e3_add]; have h : (2 : ZMod (3 ^ 1)) + 1 = 0 := by decide
          rw [h, e3_zero]
        · rw [← e3_add, ← e3_add]
          have h1 : (2 : ZMod (3 ^ 1)) + 2 = 1 := by decide
          have h2 : (1 : ZMod (3 ^ 1)) + 1 = 2 := by decide
          rw [h1, h2]; exact e3_one_sum_eq_zero
    have hC : ((‖e3 1 a + ((1 - p : ℝ) : ℂ) * e3 1 b‖ ^ 2 : ℝ) : ℂ) = ((1 - p + p ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_add, map_mul,
        Complex.conj_ofReal, hstar.1, hstar.2.1]
      have h1 : (e3 1 b + ((1 - p : ℝ) : ℂ) * e3 1 a) * (e3 1 a + ((1 - p : ℝ) : ℂ) * e3 1 b) =
          e3 1 a * e3 1 b * (1 + ((1 - p : ℝ) : ℂ) ^ 2) +
            ((1 - p : ℝ) : ℂ) * (e3 1 a * e3 1 a + e3 1 b * e3 1 b) := by ring
      rw [h1, hstar.2.2.1, hstar.2.2.2]; push_cast; ring
    exact Complex.ofReal_injective hC
  have hsq : ‖steadyBlock p q t‖ ^ 2 = (1 - p + p ^ 2) / (2 - p) ^ 2 := by
    unfold steadyBlock
    split_ifs
    · rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2p]
      congr 1
      rcases hq with rfl | rfl
      · exact hnorm_pair 2 1 (Or.inr ⟨rfl, rfl⟩)
      · have h22 : ((2 * 2 : ℕ) : ZMod (3 ^ 1)) = 1 := by decide
        have h21 : ((2 : ℕ) : ZMod (3 ^ 1)) = 2 := by decide
        rw [h22, h21]; exact hnorm_pair 1 2 (Or.inl ⟨rfl, rfl⟩)
    · rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2p]
      congr 1
      rcases hq with rfl | rfl
      · exact hnorm_pair 1 2 (Or.inl ⟨rfl, rfl⟩)
      · have h22 : ((2 * 2 : ℕ) : ZMod (3 ^ 1)) = 1 := by decide
        have h21 : ((2 : ℕ) : ZMod (3 ^ 1)) = 2 := by decide
        rw [h22, h21]; exact hnorm_pair 2 1 (Or.inr ⟨rfl, rfl⟩)
  refine ⟨hsq, ?_⟩
  have hle1 : ‖steadyBlock p q t‖ ^ 2 ≤ 1 ^ 2 := by
    rw [hsq, one_pow, div_le_one (sq_pos_of_pos h2p)]
    nlinarith
  nlinarith [norm_nonneg (steadyBlock p q t)]

private theorem steadyBlock_recurrence {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (q t : ℕ) :
    steadyBlock p q (t + 1) =
      ((1 - p : ℝ) : ℂ) * steadyBlock p q t + (p : ℂ) * blockPhase q t := by
  have h2p : ((2 - p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : (2 - p : ℝ) ≠ 0)
  have hbp : blockPhase q t =
      if t % 2 = 0 then e3 1 ((q : ℕ) : ZMod 3) else e3 1 ((2 * q : ℕ) : ZMod 3) := by
    unfold blockPhase
    have h2pow : ∀ k : ℕ, ((2 ^ k : ℕ) : ZMod 3) = if k % 2 = 0 then 1 else 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, Nat.cast_mul, ih]
          by_cases hk : k % 2 = 0
          · have hk1 : (k + 1) % 2 ≠ 0 := by omega
            simp [hk, hk1]
          · have hk1 : (k + 1) % 2 = 0 := by omega
            simp only [hk, hk1, ↓reduceIte]; decide
    have hcast : ((q * 2 ^ t : ℕ) : ZMod 3) = ((q : ℕ) : ZMod 3) * ((2 ^ t : ℕ) : ZMod 3) := by
      push_cast; rfl
    rw [hcast, h2pow t]
    split_ifs <;> (congr 1; push_cast; ring)
  unfold steadyBlock
  rw [hbp]
  by_cases ht : t % 2 = 0
  · have ht1 : (t + 1) % 2 ≠ 0 := by omega
    simp only [ht, ht1, ↓reduceIte]
    field_simp [h2p]; push_cast; ring
  · have ht1 : (t + 1) % 2 = 0 := by omega
    simp only [ht, ht1, ↓reduceIte]
    field_simp [h2p]; push_cast; ring

private theorem steadyBlock_sub_causalBlock_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (W d : ℕ) {q : ℕ} (hq : q = 1 ∨ q = 2) (t : ℕ) :
    ‖steadyBlock p q t - causalBlock p W d q t‖ ≤ 1 - causalPulse p W (d + 1) t := by
  have h1 : ∀ k : ℕ,
      steadyBlock p q k -
          ∑ s ∈ Finset.range k, ((p * (1 - p) ^ (k - 1 - s) : ℝ) : ℂ) * blockPhase q s =
        (((1 - p) ^ k : ℝ) : ℂ) * steadyBlock p q 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
          steadyBlock_recurrence hp0 hp1 q k]
        have hshift :
            ∑ s ∈ Finset.range k, ((p * (1 - p) ^ (k - s) : ℝ) : ℂ) * blockPhase q s =
              ((1 - p : ℝ) : ℂ) *
                ∑ s ∈ Finset.range k, ((p * (1 - p) ^ (k - 1 - s) : ℝ) : ℂ) * blockPhase q s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [Finset.mem_range] at hs
          have hexp : k - s = (k - 1 - s) + 1 := by omega
          rw [hexp, pow_succ' (1 - p) (k - 1 - s)]
          push_cast; ring
        rw [hshift]
        have hcalc :
            ((1 - p : ℝ) : ℂ) * steadyBlock p q k + (p : ℂ) * blockPhase q k -
              (((1 - p : ℝ) : ℂ) *
                ∑ s ∈ Finset.range k, ((p * (1 - p) ^ (k - 1 - s) : ℝ) : ℂ) * blockPhase q s +
                (p : ℂ) * blockPhase q k) =
              ((1 - p : ℝ) : ℂ) * (steadyBlock p q k -
                ∑ s ∈ Finset.range k, ((p * (1 - p) ^ (k - 1 - s) : ℝ) : ℂ) * blockPhase q s) := by
          ring
        rw [hcalc, ih, ← mul_assoc]
        congr 1
        rw [← Complex.ofReal_mul, pow_succ' (1 - p) k]
  have hdecomp :
      steadyBlock p q t - causalBlock p W d q t =
        (((1 - p) ^ t : ℝ) : ℂ) * steadyBlock p q 0 +
          ∑ s ∈ Finset.range t,
            ((p * (1 - p) ^ (t - 1 - s) : ℝ) : ℂ) * blockPhase q s *
              ((1 - causalPulse p W d s : ℝ) : ℂ) := by
    have h2 :
        (∑ s ∈ Finset.range t, ((p * (1 - p) ^ (t - 1 - s) : ℝ) : ℂ) * blockPhase q s) -
          causalBlock p W d q t =
        ∑ s ∈ Finset.range t,
          ((p * (1 - p) ^ (t - 1 - s) : ℝ) : ℂ) * blockPhase q s *
            ((1 - causalPulse p W d s : ℝ) : ℂ) := by
      unfold causalBlock
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by push_cast; ring
    linear_combination h1 t + h2
  have hr0 : 0 < 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  have hrev_geom : ∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s) = 1 - (1 - p) ^ t := by
    rw [← Finset.mul_sum, Finset.sum_range_reflect (fun u => (1 - p) ^ u) t, geom_sum_eq hr1.ne]
    have hne : (1 - p) - 1 ≠ 0 := by linarith
    field_simp [hne]; ring
  have hdef_eq : 1 - causalPulse p W (d + 1) t =
      (1 - p) ^ t + ∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s) * (1 - causalPulse p W d s) := by
    simp only [causalPulse]
    have hsplit : ∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s) * (1 - causalPulse p W d s) =
        (∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s)) -
        (∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s) * causalPulse p W d s) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    linarith
  rw [hdecomp, hdef_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 t)]
    exact mul_le_of_le_one_right (pow_nonneg hr0.le t) (steadyBlock_norm_sq hp0 hp1 hq 0).2
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hp0.le (pow_nonneg hr0.le _)),
      abs_of_nonneg (by linarith [(causalPulse_bounds hp0 hp1 W d s).2])]
    unfold blockPhase
    rw [e3_norm, mul_one]

/-- Exact 3-block asymptotic lower bound on `causalBlock`:
`W · (3/2 + 3 p^2 / (2 (2 - p)^2)) - 6 (d + 1) / p ≤ ∑_{q < 3} ∑_{t < W} ‖causalBlock p W d q t‖^2`! -/
private theorem causalBlock_three_sum_lower_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (W d : ℕ) :
    (W : ℝ) * (3 / 2 + 3 * p ^ 2 / (2 * (2 - p) ^ 2)) - 6 * ((d + 1 : ℕ) : ℝ) / p ≤
      ∑ q ∈ Finset.range 3, ∑ t ∈ Finset.range W, ‖causalBlock p W d q t‖ ^ 2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hdef := causalPulse_deficit_sum_le hp0 hp1 W (d + 1)
  have h0_eq : ∀ t : ℕ, ‖causalBlock p W d 0 t‖ ^ 2 = (causalPulse p W (d + 1) t) ^ 2 := by
    intro t
    have hb0 : ∀ s, blockPhase 0 s = 1 := fun s => by unfold blockPhase; simp
    simp only [causalBlock, causalPulse]
    simp_rw [hb0, mul_one]
    have hcast : ∑ s ∈ Finset.range t, ((p * (1 - p) ^ (t - 1 - s) : ℝ) : ℂ) * (causalPulse p W d s : ℂ) =
        ((∑ s ∈ Finset.range t, p * (1 - p) ^ (t - 1 - s) * causalPulse p W d s : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun s _ => by rw [← Complex.ofReal_mul]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hq0 : (W : ℝ) - 2 * ((d + 1 : ℕ) : ℝ) / p ≤ ∑ t ∈ Finset.range W, ‖causalBlock p W d 0 t‖ ^ 2 := by
    simp_rw [h0_eq]
    have hpt : ∀ t ∈ Finset.range W, 1 - 2 * (1 - causalPulse p W (d + 1) t) ≤ (causalPulse p W (d + 1) t) ^ 2 := by
      intro t _
      have hsq : 0 ≤ (1 - causalPulse p W (d + 1) t) ^ 2 := sq_nonneg _
      nlinarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum] at hsum
    have h2eq : 2 * (((d + 1 : ℕ) : ℝ) / p) = 2 * ((d + 1 : ℕ) : ℝ) / p := by ring
    linarith
  have hq12 : ∀ q : ℕ, q = 1 ∨ q = 2 →
      (W : ℝ) * ((1 - p + p ^ 2) / (2 - p) ^ 2) - 2 * ((d + 1 : ℕ) : ℝ) / p ≤
        ∑ t ∈ Finset.range W, ‖causalBlock p W d q t‖ ^ 2 := by
    intro q hq
    have hpt : ∀ t ∈ Finset.range W,
        (1 - p + p ^ 2) / (2 - p) ^ 2 - 2 * (1 - causalPulse p W (d + 1) t) ≤
          ‖causalBlock p W d q t‖ ^ 2 := by
      intro t _
      have hst := steadyBlock_norm_sq hp0 hp1 hq t
      have hdiff := steadyBlock_sub_causalBlock_le hp0 hp1 W d hq t
      have htri : ‖steadyBlock p q t‖ - ‖steadyBlock p q t - causalBlock p W d q t‖ ≤
          ‖causalBlock p W d q t‖ := by
        have h := norm_sub_norm_le (steadyBlock p q t) (steadyBlock p q t - causalBlock p W d q t)
        simp only [sub_sub_cancel] at h; exact h
      have hsub_ge : ‖steadyBlock p q t‖ ^ 2 - 2 * ‖steadyBlock p q t‖ * ‖steadyBlock p q t - causalBlock p W d q t‖ ≤
          ‖causalBlock p W d q t‖ ^ 2 := by
        by_cases hle : ‖steadyBlock p q t‖ ≤ ‖steadyBlock p q t - causalBlock p W d q t‖
        · nlinarith [norm_nonneg (steadyBlock p q t), norm_nonneg (causalBlock p W d q t)]
        · have hpos_diff : 0 ≤ ‖steadyBlock p q t‖ - ‖steadyBlock p q t - causalBlock p W d q t‖ := by
            linarith
          have hsq_le : (‖steadyBlock p q t‖ - ‖steadyBlock p q t - causalBlock p W d q t‖) ^ 2 ≤
              ‖causalBlock p W d q t‖ ^ 2 := by
            nlinarith [norm_nonneg (causalBlock p W d q t)]
          nlinarith [sq_nonneg ‖steadyBlock p q t - causalBlock p W d q t‖]
      have h2m : ‖steadyBlock p q t‖ * ‖steadyBlock p q t - causalBlock p W d q t‖ ≤
          1 - causalPulse p W (d + 1) t := by
        calc ‖steadyBlock p q t‖ * ‖steadyBlock p q t - causalBlock p W d q t‖
            ≤ 1 * (1 - causalPulse p W (d + 1) t) :=
                mul_le_mul hst.2 hdiff (norm_nonneg _) (by norm_num)
          _ = 1 - causalPulse p W (d + 1) t := one_mul _
      linarith [hst.1]
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum
    have h2eq : 2 * (((d + 1 : ℕ) : ℝ) / p) = 2 * ((d + 1 : ℕ) : ℝ) / p := by ring
    linarith
  have h1 := hq12 1 (Or.inl rfl)
  have h2 := hq12 2 (Or.inr rfl)
  have halg : 1 + 2 * ((1 - p + p ^ 2) / (2 - p) ^ 2) = 3 / 2 + 3 * p ^ 2 / (2 * (2 - p) ^ 2) := by
    have h2p : (2 - p : ℝ) ≠ 0 := by linarith
    field_simp [h2p]; ring
  have hlhs_split :
      (W : ℝ) * (1 + 2 * ((1 - p + p ^ 2) / (2 - p) ^ 2)) - 6 * ((d + 1 : ℕ) : ℝ) / p =
        ((W : ℝ) - 2 * ((d + 1 : ℕ) : ℝ) / p) +
        ((W : ℝ) * ((1 - p + p ^ 2) / (2 - p) ^ 2) - 2 * ((d + 1 : ℕ) : ℝ) / p) +
        ((W : ℝ) * ((1 - p + p ^ 2) / (2 - p) ^ 2) - 2 * ((d + 1 : ℕ) : ℝ) / p) := by ring
  have hcomb : (W : ℝ) * (1 + 2 * ((1 - p + p ^ 2) / (2 - p) ^ 2)) - 6 * ((d + 1 : ℕ) : ℝ) / p ≤
      (∑ t ∈ Finset.range W, ‖causalBlock p W d 0 t‖ ^ 2) +
        (∑ t ∈ Finset.range W, ‖causalBlock p W d 1 t‖ ^ 2) +
        (∑ t ∈ Finset.range W, ‖causalBlock p W d 2 t‖ ^ 2) := by
    rw [hlhs_split]; linarith
  rw [halg] at hcomb
  exact hcomb

/-- Exact `3`-adic block phase identity from Lifting-the-Exponent (`four_pow_three_pow_lte`):
`e3 (m + 2) (twoPowMod (m + 1) (q · 2·3^m + a)) = e3 (m + 2) (2^a) · blockPhase q a`! -/
private theorem e3_twoPowMod_block_eq (m q a : ℕ) :
    e3 (m + 2) (twoPowMod (m + 1) ((q * (2 * 3 ^ m) + a : ℕ) : ZMod (2 * 3 ^ (m + 1)))) =
      e3 (m + 2) ((2 ^ a : ℕ) : ZMod (3 ^ (m + 2))) * blockPhase q a := by
  rw [twoPowMod_natCast]
  obtain ⟨c, hc, hmod⟩ := four_pow_three_pow_lte m
  have h4z : (4 : ZMod (3 ^ (m + 2))) ^ (3 ^ m) = 1 + ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) := by
    have hcast : ((4 ^ (3 ^ m) : ℕ) : ZMod (3 ^ (m + 2))) =
        ((1 + c * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) := congrArg Nat.cast hc
    have hdiv := Nat.div_add_mod c 3
    rw [hmod] at hdiv
    have hceq : 1 + c * 3 ^ (m + 1) = 1 + 3 ^ (m + 1) + (c / 3) * 3 ^ (m + 2) := by
      have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
      calc 1 + c * 3 ^ (m + 1)
          = 1 + (3 * (c / 3) + 1) * 3 ^ (m + 1) := by rw [hdiv]
        _ = 1 + 3 ^ (m + 1) + (c / 3) * 3 ^ (m + 2) := by rw [h3p]; ring
    rw [hceq] at hcast
    push_cast at hcast
    have h0 : ((3 ^ (m + 2) : ℕ) : ZMod (3 ^ (m + 2))) = 0 := ZMod.natCast_self (3 ^ (m + 2))
    rw [show (3 : ZMod (3 ^ (m + 2))) ^ (m + 2) = ((3 ^ (m + 2) : ℕ) : ZMod (3 ^ (m + 2))) by push_cast; rfl,
      h0, mul_zero, add_zero] at hcast
    simpa using hcast
  have h4q : ∀ k : ℕ, ((4 : ZMod (3 ^ (m + 2))) ^ (3 ^ m)) ^ k =
      1 + (k : ZMod (3 ^ (m + 2))) * ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ ((4 : ZMod (3 ^ (m + 2))) ^ (3 ^ m)) k, ih, h4z]
        have hsq : ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) *
            ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) = 0 := by
          have hdvd : 3 ^ (m + 2) ∣ 3 ^ (m + 1) * 3 ^ (m + 1) := by
            rw [← pow_add]
            exact pow_dvd_pow 3 (by omega)
          rcases hdvd with ⟨t, ht⟩
          have hc' : ((3 ^ (m + 1) * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) = 0 := by
            rw [ht, Nat.cast_mul, ZMod.natCast_self, zero_mul]
          simpa [Nat.cast_mul] using hc'
        rw [Nat.cast_add, Nat.cast_one]
        linear_combination (k : ZMod (3 ^ (m + 2))) * hsq
  have h2eq : (2 : ZMod (3 ^ (m + 2))) ^ (q * (2 * 3 ^ m) + a) =
      ((2 ^ a : ℕ) : ZMod (3 ^ (m + 2))) +
        ((q * 2 ^ a * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) := by
    have h24 : (2 : ZMod (3 ^ (m + 2))) ^ (q * (2 * 3 ^ m)) =
        ((4 : ZMod (3 ^ (m + 2))) ^ (3 ^ m)) ^ q := by
      have hexp : q * (2 * 3 ^ m) = 2 * (3 ^ m * q) := by ring
      rw [hexp, pow_mul (2 : ZMod (3 ^ (m + 2))) 2 (3 ^ m * q),
        show (2 : ZMod (3 ^ (m + 2))) ^ 2 = 4 by norm_num,
        pow_mul (4 : ZMod (3 ^ (m + 2))) (3 ^ m) q]
    rw [pow_add (2 : ZMod (3 ^ (m + 2))) (q * (2 * 3 ^ m)) a, h24, h4q q]
    push_cast; ring
  rw [h2eq, e3_add]
  congr 1
  unfold blockPhase
  rw [e3_natCast, e3_natCast]
  congr 1
  have h3p : ((3 ^ (m + 2) : ℕ) : ℂ) = ((3 ^ (m + 1) : ℕ) : ℂ) * ((3 ^ 1 : ℕ) : ℂ) := by
    have hnat : 3 ^ (m + 2) = 3 ^ (m + 1) * 3 ^ 1 := by rw [pow_one, pow_succ]
    exact_mod_cast hnat
  have h3ne : ((3 ^ (m + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have h31ne : ((3 ^ 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  rw [h3p]
  push_cast
  field_simp [h3ne, h31ne]

private theorem tendsto_e3_two_pow_one (a : ℕ) :
    Tendsto (fun m : ℕ => e3 (m + 2) ((2 ^ a : ℕ) : ZMod (3 ^ (m + 2)))) atTop (nhds 1) := by
  have heq : ∀ m : ℕ, e3 (m + 2) ((2 ^ a : ℕ) : ZMod (3 ^ (m + 2))) =
      Complex.exp ((2 * Real.pi * Complex.I * (2 ^ a : ℂ)) * (((3 ^ (m + 2) : ℕ) : ℂ)⁻¹)) := by
    intro m; rw [e3_natCast, div_eq_mul_inv]; push_cast; rfl
  simp_rw [heq]
  have hinvR : Tendsto (fun m : ℕ => ((3 ^ (m + 2) : ℕ) : ℝ)⁻¹) atTop (nhds 0) := by
    have hpow : Tendsto (fun m : ℕ => ((1 / 3 : ℝ)) ^ (m + 2)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)
    refine hpow.congr fun m => ?_
    rw [one_div, inv_pow]; push_cast; rfl
  have hinvC : Tendsto (fun m : ℕ => (((3 ^ (m + 2) : ℕ) : ℂ)⁻¹)) atTop (nhds 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp hinvR
    simpa [Function.comp_def] using h
  have hmul : Tendsto (fun m : ℕ => (2 * Real.pi * Complex.I * (2 ^ a : ℂ)) * (((3 ^ (m + 2) : ℕ) : ℂ)⁻¹))
      atTop (nhds 0) := by
    simpa using hinvC.const_mul (2 * Real.pi * Complex.I * (2 ^ a : ℂ))
  have hexp := (Complex.continuous_exp.tendsto 0).comp hmul
  simpa [Function.comp_def] using hexp

private theorem tendsto_finset_sum_complex (s : Finset ℕ) (f : ℕ → ℕ → ℂ) (g : ℕ → ℂ)
    (hf : ∀ u ∈ s, Tendsto (f u) atTop (nhds (g u))) :
    Tendsto (fun n => ∑ u ∈ s, f u n) atTop (nhds (∑ u ∈ s, g u)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun u hu => hf u (Finset.mem_insert_of_mem hu))

private theorem tendsto_finset_sum_real (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (hf : ∀ u ∈ s, Tendsto (f u) atTop (nhds (g u))) :
    Tendsto (fun n => ∑ u ∈ s, f u n) atTop (nhds (∑ u ∈ s, g u)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun u hu => hf u (Finset.mem_insert_of_mem hu))

/-- Pointwise `n → ∞` convergence of `shellOpPIter p n (j + 1) (flatPulse n W)` on EVERY block
`q ∈ ℕ` and index `t < W` to `causalBlock p W j q t`! -/
private theorem tendsto_shellOpPIter_flatPulse_all {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (W : ℕ) :
    ∀ j : ℕ,
      (∀ t < W, Tendsto (fun n : ℕ =>
          shellOpPIter p n j (flatPulse n W) ((t : ℕ) : ZMod (2 * 3 ^ (n + j))))
        atTop (nhds (causalPulse p W j t : ℂ))) ∧
      (∀ q : ℕ, ∀ t < W, Tendsto (fun n : ℕ =>
          shellOpPIter p n (j + 1) (flatPulse n W)
            ((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))))
        atTop (nhds (causalBlock p W j q t))) := by
  let r : ℝ := 1 - p
  let ρ : ℝ := 1 - p / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hstep : ∀ (j : ℕ),
      (∀ s < W, Tendsto (fun n : ℕ =>
          shellOpPIter p n j (flatPulse n W) ((s : ℕ) : ZMod (2 * 3 ^ (n + j))))
        atTop (nhds (causalPulse p W j s : ℂ))) →
      (∀ q : ℕ, ∀ t < W, Tendsto (fun n : ℕ =>
          shellOpPIter p n (j + 1) (flatPulse n W)
            ((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))))
        atTop (nhds (causalBlock p W j q t))) := by
    intro j ih q t htW
    -- Split shellOpP_eq_conv at u < t (main causal sum -> causalBlock) vs t ≤ u < L (tail -> 0)!
    let mainSum : ℕ → ℂ := fun n =>
      ((p / (1 - r ^ (2 * 3 ^ (n + j + 1))) : ℝ) : ℂ) *
        ∑ u ∈ Finset.range t,
          ((r ^ u : ℝ) : ℂ) *
            shellLift (n + j) (shellOpPIter p n j (flatPulse n W))
              (((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) -
                ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + j + 1))))
    let tailSum : ℕ → ℂ := fun n =>
      ((p / (1 - r ^ (2 * 3 ^ (n + j + 1))) : ℝ) : ℂ) *
        ∑ u ∈ Finset.Ico t (2 * 3 ^ (n + j + 1)),
          ((r ^ u : ℝ) : ℂ) *
            shellLift (n + j) (shellOpPIter p n j (flatPulse n W))
              (((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) -
                ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + j + 1))))
    have hsplit_ev : ∀ᶠ n : ℕ in atTop,
        shellOpPIter p n (j + 1) (flatPulse n W)
          ((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) =
        mainSum n + tailSum n := by
      filter_upwards [Filter.eventually_ge_atTop W] with n hn
      have ht_le : t ≤ 2 * 3 ^ (n + j + 1) := by
        have h3 : n < 3 ^ n := Nat.lt_pow_self (by decide : 1 < 3)
        have h3le : 3 ^ n ≤ 3 ^ (n + j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      change shellOpP p (n + j) (shellOpPIter p n j (flatPulse n W)) _ = _
      rw [shellOpP_eq_conv hp0 hp1 (n + j)]
      dsimp only [mainSum, tailSum, r]
      rw [← mul_add]
      congr 1
      rw [← Finset.sum_union]
      · congr 1; ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      · rw [Finset.disjoint_left]; intro u h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    -- 1. mainSum n -> causalBlock p W j q t!
    have hden_tend : Tendsto (fun n : ℕ => ((p / (1 - r ^ (2 * 3 ^ (n + j + 1))) : ℝ) : ℂ))
        atTop (nhds (p : ℂ)) := by
      have hsub_t : Tendsto (fun n : ℕ => 2 * 3 ^ (n + j + 1)) atTop atTop := by
        refine tendsto_atTop_mono (fun n => ?_) tendsto_id
        change n ≤ 2 * 3 ^ (n + j + 1)
        have h3 : n < 3 ^ n := Nat.lt_pow_self (by decide : 1 < 3)
        have h3le : 3 ^ n ≤ 3 ^ (n + j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hrp : Tendsto (fun n : ℕ => r ^ (2 * 3 ^ (n + j + 1))) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp hsub_t
      have hreal : Tendsto (fun n : ℕ => p / (1 - r ^ (2 * 3 ^ (n + j + 1)))) atTop (nhds p) := by
        have h1 := (tendsto_const_nhds (x := p)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hrp) (by norm_num)
        have hlim : p / (1 - 0) = p := by norm_num
        rw [hlim] at h1; exact h1
      exact (Complex.continuous_ofReal.tendsto p).comp hreal
    have hmain_tend : Tendsto mainSum atTop (nhds (causalBlock p W j q t)) := by
      have hterm_tend : ∀ u ∈ Finset.range t,
          Tendsto (fun n : ℕ =>
            ((r ^ u : ℝ) : ℂ) *
              shellLift (n + j) (shellOpPIter p n j (flatPulse n W))
                (((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) -
                  ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + j + 1)))))
          atTop (nhds (((r ^ u : ℝ) : ℂ) * blockPhase q (t - 1 - u) *
            (causalPulse p W j (t - 1 - u) : ℂ))) := by
        intro u hu
        rw [Finset.mem_range] at hu
        let s : ℕ := t - 1 - u
        have hsW : s < W := by omega
        have hrew : ∀ n : ℕ,
            ((r ^ u : ℝ) : ℂ) *
              shellLift (n + j) (shellOpPIter p n j (flatPulse n W))
                (((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) -
                  ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + j + 1)))) =
            ((r ^ u : ℝ) : ℂ) *
              (e3 (n + j + 2) ((2 ^ s : ℕ) : ZMod (3 ^ (n + j + 2))) * blockPhase q s) *
              shellOpPIter p n j (flatPulse n W) ((s : ℕ) : ZMod (2 * 3 ^ (n + j))) := by
          intro n
          have hsub : ((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) -
                ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) =
              ((q * (2 * 3 ^ (n + j)) + s : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) := by
            have hnat : q * (2 * 3 ^ (n + j)) + t = q * (2 * 3 ^ (n + j)) + s + (u + 1) := by omega
            rw [hnat]; push_cast; ring
          rw [hsub]
          unfold shellLift
          rw [e3_twoPowMod_block_eq (n + j) q s]
          have hproj : projShell (n + j) ((q * (2 * 3 ^ (n + j)) + s : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) =
              ((s : ℕ) : ZMod (2 * 3 ^ (n + j))) := by
            unfold projShell
            rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self (2 * 3 ^ (n + j)),
              mul_zero, zero_add]
          rw [hproj]; ring
        simp_rw [hrew]
        have he3_t : Tendsto (fun n : ℕ => e3 (n + j + 2) ((2 ^ s : ℕ) : ZMod (3 ^ (n + j + 2))))
            atTop (nhds 1) :=
          (tendsto_e3_two_pow_one s).comp (tendsto_add_atTop_nat j)
        have h1 := ((he3_t.mul_const (blockPhase q s)).const_mul ((r ^ u : ℝ) : ℂ)).mul (ih s hsW)
        simpa only [one_mul] using h1
      have hsum_t := tendsto_finset_sum_complex (Finset.range t) _ _ hterm_tend
      have htot := hden_tend.mul hsum_t
      have hlim_eq :
          (p : ℂ) * ∑ u ∈ Finset.range t,
              ((r ^ u : ℝ) : ℂ) * blockPhase q (t - 1 - u) * (causalPulse p W j (t - 1 - u) : ℂ) =
            causalBlock p W j q t := by
        unfold causalBlock
        rw [Finset.mul_sum]
        conv_rhs =>
          rw [← Finset.sum_range_reflect
            (fun s => ((p * (1 - p) ^ (t - 1 - s) : ℝ) : ℂ) * blockPhase q s * (causalPulse p W j s : ℂ)) t]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mem_range] at hu
        have hexp : t - 1 - (t - 1 - u) = u := by omega
        rw [hexp]; dsimp only [r]; push_cast; ring
      rw [hlim_eq] at htot
      exact htot
    -- 2. tailSum n -> 0 via geometric envelope bound!
    have htail_tend : Tendsto tailSum atTop (nhds 0) := by
      have hbound_ev : ∀ᶠ n : ℕ in atTop,
          ‖tailSum n‖ ≤
            (p / (1 - r ^ (2 * 3 ^ (n + j + 1)))) *
              ((3 / (1 - r ^ (2 * 3 ^ n))) ^ j * ρ ^ (3 ^ n - W) * (1 / p) + r ^ (3 ^ n) / p) := by
        filter_upwards [Filter.eventually_ge_atTop (W + 1)] with n hn
        have h3n_gt : W < 3 ^ n := (Nat.lt_pow_self (by decide : 1 < 3)).trans_le' (by omega)
        have ht_le_3n : t ≤ 3 ^ n := by omega
        have h3n_le_L : 3 ^ n ≤ 2 * 3 ^ (n + j + 1) := by
          have : 3 ^ n ≤ 3 ^ (n + j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hdenm_pos : 0 < 1 - r ^ (2 * 3 ^ (n + j + 1)) := by
          have hlt : r ^ (2 * 3 ^ (n + j + 1)) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
          linarith
        dsimp only [tailSum]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hp0 hdenm_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (div_pos hp0 hdenm_pos).le
        have hIco_split : Finset.Ico t (2 * 3 ^ (n + j + 1)) =
            Finset.Ico t (3 ^ n) ∪ Finset.Ico (3 ^ n) (2 * 3 ^ (n + j + 1)) := by
          ext u; simp only [Finset.mem_Ico, Finset.mem_union]; omega
        have hIco_disj : Disjoint (Finset.Ico t (3 ^ n)) (Finset.Ico (3 ^ n) (2 * 3 ^ (n + j + 1))) := by
          rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
        rw [hIco_split, Finset.sum_union hIco_disj]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · -- Part A: t ≤ u < 3^n => tailEnv ≤ ρ^(3^n - W)
          refine (norm_sum_le _ _).trans ?_
          have htermA : ∀ u ∈ Finset.Ico t (3 ^ n),
              ‖((r ^ u : ℝ) : ℂ) *
                shellLift (n + j) (shellOpPIter p n j (flatPulse n W))
                  (((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) -
                    ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + j + 1))))‖ ≤
              ((3 / (1 - r ^ (2 * 3 ^ n))) ^ j * ρ ^ (3 ^ n - W)) * r ^ u := by
            intro u hu
            rw [Finset.mem_Ico] at hu
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 u)]
            unfold shellLift
            rw [norm_mul, e3_norm, one_mul]
            have htb := shellOpPIter_flatPulse_tail_bound hp0 hp1 n W j
              (projShell (n + j) (((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) -
                ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + j + 1)))))
            -- Compute (projShell ...).val % (2 * 3^n) = 2 * 3^n + t - (u + 1) ≥ 3^n!
            have hmod_val :
                (projShell (n + j) (((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) -
                  ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + j + 1))))).val % (2 * 3 ^ n) =
                2 * 3 ^ n + t - (u + 1) := by
              have hdvd_j : 2 * 3 ^ n ∣ 2 * 3 ^ (n + j) := by
                rw [pow_add, ← mul_assoc]; exact dvd_mul_right _ _
              have hdvd_m : 2 * 3 ^ n ∣ 2 * 3 ^ (n + j + 1) := by
                rw [show n + j + 1 = n + (j + 1) by omega, pow_add, ← mul_assoc]
                exact dvd_mul_right _ _
              let φ : ZMod (2 * 3 ^ (n + j + 1)) →+* ZMod (2 * 3 ^ n) := ZMod.castHom hdvd_m _
              have hval1 : (projShell (n + j) (((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) -
                  ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + j + 1))))).val % (2 * 3 ^ n) =
                  (φ (((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) -
                    ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + j + 1))))).val := by
                have hp : (projShell (n + j) (((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) -
                    ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + j + 1))))).val =
                    (((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) -
                      ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + j + 1)))).val % (2 * 3 ^ (n + j)) := by
                  unfold projShell
                  conv_lhs => rw [← ZMod.natCast_zmod_val (_ - _)]
                  rw [map_natCast, ZMod.val_natCast]
                rw [hp, Nat.mod_mod_of_dvd _ hdvd_j]
                conv_rhs => rw [← ZMod.natCast_zmod_val (_ - _)]
                rw [map_natCast, ZMod.val_natCast]
              rw [hval1]
              have hφ : φ (((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) -
                  ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + j + 1)))) =
                  ((2 * 3 ^ n + t - (u + 1) : ℕ) : ZMod (2 * 3 ^ n)) := by
                rw [map_sub, map_natCast, map_natCast, Nat.cast_sub (by omega)]
                have hq0 : ((q * (2 * 3 ^ (n + j)) : ℕ) : ZMod (2 * 3 ^ n)) = 0 := by
                  rcases hdvd_j with ⟨c, hc⟩
                  rw [hc, show q * (2 * 3 ^ n * c) = (2 * 3 ^ n) * (q * c) by ring,
                    Nat.cast_mul, ZMod.natCast_self, zero_mul]
                have h20 : ((2 * 3 ^ n : ℕ) : ZMod (2 * 3 ^ n)) = 0 := ZMod.natCast_self _
                conv_lhs => rw [Nat.cast_add, hq0, zero_add]
                conv_rhs => rw [Nat.cast_add, h20, zero_add]
              rw [hφ, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            rw [hmod_val] at htb
            have hgeW : ¬ (2 * 3 ^ n + t - (u + 1) < W) := by omega
            have hte : tailEnv p W (2 * 3 ^ n + t - (u + 1)) ≤ ρ ^ (3 ^ n - W) := by
              unfold tailEnv
              simp only [hgeW, ↓reduceIte]
              exact pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
            have htb2 : ‖shellOpPIter p n j (flatPulse n W)
                (projShell (n + j) (((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) -
                  ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + j + 1)))))‖ ≤
                (3 / (1 - r ^ (2 * 3 ^ n))) ^ j * ρ ^ (3 ^ n - W) := by
              have hden0 : 0 < 1 - r ^ (2 * 3 ^ n) := by
                have hlt : r ^ (2 * 3 ^ n) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
                linarith
              exact htb.trans (mul_le_mul_of_nonneg_left hte (by positivity))
            calc r ^ u * ‖shellOpPIter p n j (flatPulse n W) _‖
                ≤ r ^ u * ((3 / (1 - r ^ (2 * 3 ^ n))) ^ j * ρ ^ (3 ^ n - W)) :=
                    mul_le_mul_of_nonneg_left htb2 (pow_nonneg hr0.le u)
              _ = ((3 / (1 - r ^ (2 * 3 ^ n))) ^ j * ρ ^ (3 ^ n - W)) * r ^ u := by ring
          refine (Finset.sum_le_sum htermA).trans ?_
          rw [← Finset.mul_sum]
          have hsum_le : ∑ u ∈ Finset.Ico t (3 ^ n), r ^ u ≤ 1 / p := by
            have hsub : Finset.Ico t (3 ^ n) ⊆ Finset.range (3 ^ n) := fun u hu => by
              simp only [Finset.mem_Ico, Finset.mem_range] at hu ⊢; omega
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => pow_nonneg hr0.le u).trans ?_
            rw [geom_sum_eq hr1.ne]
            have hne : r - 1 ≠ 0 := by linarith
            have hrew : (r ^ (3 ^ n) - 1) / (r - 1) = (1 - r ^ (3 ^ n)) / p := by
              field_simp [hp0.ne', hne]; dsimp only [r]; ring
            rw [hrew]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le (3 ^ n)]) hp0.le
          have hden0 : 0 < 1 - r ^ (2 * 3 ^ n) := by
            have hlt : r ^ (2 * 3 ^ n) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
            linarith
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
        · -- Part B: 3^n ≤ u < L => ‖f_j‖ ≤ 1, ∑ r^u ≤ r^(3^n) / p
          refine (norm_sum_le _ _).trans ?_
          have htermB : ∀ u ∈ Finset.Ico (3 ^ n) (2 * 3 ^ (n + j + 1)),
              ‖((r ^ u : ℝ) : ℂ) *
                shellLift (n + j) (shellOpPIter p n j (flatPulse n W))
                  (((q * (2 * 3 ^ (n + j)) + t : ℕ) : ZMod (2 * 3 ^ (n + j + 1))) -
                    ((u + 1 : ℕ) : ZMod (2 * 3 ^ (n + j + 1))))‖ ≤ r ^ u := by
            intro u _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 u)]
            unfold shellLift
            rw [norm_mul, e3_norm, one_mul]
            exact mul_le_of_le_one_right (pow_nonneg hr0.le u)
              (shellOpPIter_flatPulse_norm_le_one hp0 hp1 n W j _)
          refine (Finset.sum_le_sum htermB).trans ?_
          have hshift : ∑ u ∈ Finset.Ico (3 ^ n) (2 * 3 ^ (n + j + 1)), r ^ u =
              r ^ (3 ^ n) * ∑ v ∈ Finset.range (2 * 3 ^ (n + j + 1) - 3 ^ n), r ^ v := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun u _ => u - 3 ^ n) ?_ ?_ ?_ ?_
            · intro u hu; simp only [Finset.mem_Ico, Finset.mem_range] at hu ⊢; omega
            · intro u₁ hu₁ u₂ hu₂ h; simp only [Finset.mem_Ico] at hu₁ hu₂; omega
            · intro v hv; simp only [Finset.mem_range] at hv
              refine ⟨v + 3 ^ n, by simp only [Finset.mem_Ico]; omega, by omega⟩
            · intro u hu; simp only [Finset.mem_Ico] at hu
              rw [← pow_add]; congr 1; omega
          rw [hshift, geom_sum_eq hr1.ne]
          have hne : r - 1 ≠ 0 := by linarith
          have hrew : (r ^ (2 * 3 ^ (n + j + 1) - 3 ^ n) - 1) / (r - 1) =
              (1 - r ^ (2 * 3 ^ (n + j + 1) - 3 ^ n)) / p := by
            field_simp [hp0.ne', hne]; dsimp only [r]; ring
          rw [hrew]
          have hle : (1 - r ^ (2 * 3 ^ (n + j + 1) - 3 ^ n)) / p ≤ 1 / p :=
            div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le (2 * 3 ^ (n + j + 1) - 3 ^ n)]) hp0.le
          calc r ^ (3 ^ n) * ((1 - r ^ (2 * 3 ^ (n + j + 1) - 3 ^ n)) / p)
              ≤ r ^ (3 ^ n) * (1 / p) := mul_le_mul_of_nonneg_left hle (pow_nonneg hr0.le _)
            _ = r ^ (3 ^ n) / p := by ring
      -- Bound sequence tends to 0!
      have h3n_top : Tendsto (fun n : ℕ => 3 ^ n) atTop atTop :=
        tendsto_atTop_mono (fun n => (Nat.lt_pow_self (by decide : 1 < 3)).le) tendsto_id
      have h3nW_top : Tendsto (fun n : ℕ => 3 ^ n - W) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp h3n_top (b + W)
        exact ⟨N, fun n hn => by have := hN n hn; omega⟩
      have h23n_top : Tendsto (fun n : ℕ => 2 * 3 ^ n) atTop atTop :=
        tendsto_atTop_mono (fun n => by omega : ∀ n, 3 ^ n ≤ 2 * 3 ^ n) h3n_top
      have h23nj_top : Tendsto (fun n : ℕ => 2 * 3 ^ (n + j + 1)) atTop atTop :=
        tendsto_atTop_mono (fun n => by
          have : 3 ^ n ≤ 3 ^ (n + j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega) h3n_top
      have hr_23nj : Tendsto (fun n : ℕ => r ^ (2 * 3 ^ (n + j + 1))) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp h23nj_top
      have hr_23n : Tendsto (fun n : ℕ => r ^ (2 * 3 ^ n)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp h23n_top
      have hρ_tend : Tendsto (fun n : ℕ => ρ ^ (3 ^ n - W)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp h3nW_top
      have hr_3n : Tendsto (fun n : ℕ => r ^ (3 ^ n)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp h3n_top
      have hfac1 : Tendsto (fun n : ℕ => p / (1 - r ^ (2 * 3 ^ (n + j + 1)))) atTop (nhds p) := by
        have h1 := (tendsto_const_nhds (x := p)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hr_23nj) (by norm_num)
        have hlim : p / (1 - 0) = p := by norm_num
        rw [hlim] at h1; exact h1
      have hfac2 : Tendsto (fun n : ℕ => (3 / (1 - r ^ (2 * 3 ^ n))) ^ j) atTop (nhds (3 ^ j)) := by
        have h := ((tendsto_const_nhds (x := (3 : ℝ))).div
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hr_23n) (by norm_num)).pow j
        simpa using h
      have hbound_zero : Tendsto (fun n : ℕ =>
          (p / (1 - r ^ (2 * 3 ^ (n + j + 1)))) *
            ((3 / (1 - r ^ (2 * 3 ^ n))) ^ j * ρ ^ (3 ^ n - W) * (1 / p) + r ^ (3 ^ n) / p))
          atTop (nhds 0) := by
        have hA := ((hfac2.mul hρ_tend).mul_const (1 / p)).add (hr_3n.div_const p)
        have hB := hfac1.mul hA
        simpa using hB
      have hnorm0 : Tendsto (fun n : ℕ => ‖tailSum n‖) atTop (nhds 0) :=
        squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound_ev hbound_zero
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
    have hsum_tend : Tendsto (fun n : ℕ => mainSum n + tailSum n) atTop (nhds (causalBlock p W j q t)) := by
      simpa using hmain_tend.add htail_tend
    exact hsum_tend.congr' (hsplit_ev.mono fun _ h => h.symm)
  intro j
  induction j with
  | zero =>
      have h0 : ∀ t < W, Tendsto (fun n : ℕ =>
          shellOpPIter p n 0 (flatPulse n W) ((t : ℕ) : ZMod (2 * 3 ^ (n + 0))))
        atTop (nhds (causalPulse p W 0 t : ℂ)) := by
        intro t htW
        have hev : ∀ᶠ n : ℕ in atTop,
            shellOpPIter p n 0 (flatPulse n W) ((t : ℕ) : ZMod (2 * 3 ^ (n + 0))) =
              (causalPulse p W 0 t : ℂ) := by
          filter_upwards [Filter.eventually_ge_atTop W] with n hn
          have ht_lt : t < 2 * 3 ^ n := by
            have h3 : n < 3 ^ n := Nat.lt_pow_self (by decide : 1 < 3)
            omega
          unfold shellOpPIter flatPulse causalPulse
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt]
          simp [htW]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      exact ⟨h0, hstep 0 h0⟩
  | succ j ih =>
      have hj1 : ∀ t < W, Tendsto (fun n : ℕ =>
          shellOpPIter p n (j + 1) (flatPulse n W) ((t : ℕ) : ZMod (2 * 3 ^ (n + (j + 1)))))
        atTop (nhds (causalPulse p W (j + 1) t : ℂ)) := by
        intro t htW
        have hq0 := ih.2 0 t htW
        have hcb0 : causalBlock p W j 0 t = (causalPulse p W (j + 1) t : ℂ) := by
          simp only [causalBlock, causalPulse]
          have hb0 : ∀ s, blockPhase 0 s = 1 := fun s => by unfold blockPhase; simp
          simp_rw [hb0, mul_one]
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun s _ => by rw [← Complex.ofReal_mul]
        rw [hcb0] at hq0
        simpa only [zero_mul, zero_add] using hq0
      exact ⟨hj1, hstep (j + 1) hj1⟩

/-- **THE ALL-`d` OPERATOR-NORM ILLUSION THEOREM (`[IR1B]`, UNCONDITIONAL FOR EVERY `p ∈ (0, 1)`,
EVERY `d ≥ 1`, AND EVERY `ε > 0`)**:
Using the constructive zero-phase flat pulse `v_{n, W}(t) = 1_{0 ≤ t < W}` (`1 ≪ W ≪ 3^n`),
for EVERY `p ∈ (0, 1)`, EVERY step count `d ≥ 1`, and EVERY `ε > 0`, there exists `N₀` such that
for ALL `n ≥ N₀`, there exists a nonzero vector `f : ZMod (2 · 3^n) → ℂ` with:
`‖A_{n+d-1}^{(p)} ⋯ A_n^{(p)} f‖_2^2 ≥ (3/2 + 3 p^2 / (2 (2 - p)^2) - ε) · ‖f‖_2^2`!
In particular, taking `ε = 3 p^2 / (2 (2 - p)^2) > 0`, **`‖A_{n+d-1}^{(p)} ⋯ A_n^{(p)}‖_2^2 > 3/2 > 1`**
for EVERY `d ≥ 1` and EVERY `p ∈ (0, 1)` (even `p = 10^{-100}`, `d = 10^{100}`!) — NO unweighted
finite-step `L^2` operator-norm contraction can EVER hold! -/
theorem all_d_operator_norm_illusion_theorem {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {d : ℕ} (hd : 1 ≤ d) :
    (∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∃ f : ZMod (2 * 3 ^ n) → ℂ,
          0 < (∑ t : ZMod (2 * 3 ^ n), ‖f t‖ ^ 2) ∧
          (3 / 2 + 3 * p ^ 2 / (2 * (2 - p) ^ 2) - ε) * (∑ t : ZMod (2 * 3 ^ n), ‖f t‖ ^ 2) ≤
            ∑ t : ZMod (2 * 3 ^ (n + d)), ‖shellOpPIter p n d f t‖ ^ 2) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ f : ZMod (2 * 3 ^ n) → ℂ,
        0 < (∑ t : ZMod (2 * 3 ^ n), ‖f t‖ ^ 2) ∧
        (3 / 2 : ℝ) * (∑ t : ZMod (2 * 3 ^ n), ‖f t‖ ^ 2) <
          ∑ t : ZMod (2 * 3 ^ (n + d)), ‖shellOpPIter p n d f t‖ ^ 2) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hmain : ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∃ f : ZMod (2 * 3 ^ n) → ℂ,
          0 < (∑ t : ZMod (2 * 3 ^ n), ‖f t‖ ^ 2) ∧
          (3 / 2 + 3 * p ^ 2 / (2 * (2 - p) ^ 2) - ε) * (∑ t : ZMod (2 * 3 ^ n), ‖f t‖ ^ 2) ≤
            ∑ t : ZMod (2 * 3 ^ (n + (d' + 1))), ‖shellOpPIter p n (d' + 1) f t‖ ^ 2 := by
    intro ε hε
    obtain ⟨W, hW⟩ := exists_nat_gt (12 * ((d' + 1 : ℕ) : ℝ) / (p * ε))
    have hW_pos : 0 < W := by
      have hpos : 0 < 12 * ((d' + 1 : ℕ) : ℝ) / (p * ε) := by positivity
      have hWR : (0 : ℝ) < (W : ℝ) := hpos.trans hW
      exact_mod_cast hWR
    have h6d : 6 * ((d' + 1 : ℕ) : ℝ) / p < (W : ℝ) * (ε / 2) := by
      have h1 : 12 * ((d' + 1 : ℕ) : ℝ) < (W : ℝ) * (p * ε) := (div_lt_iff₀ (mul_pos hp0 hε)).mp hW
      have h2 : 6 * ((d' + 1 : ℕ) : ℝ) < p * ((W : ℝ) * (ε / 2)) := by linarith
      exact (div_lt_iff₀ hp0).mpr (by linarith)
    let C₀ : ℝ := 3 / 2 + 3 * p ^ 2 / (2 * (2 - p) ^ 2)
    have hcb_lb : (W : ℝ) * (C₀ - ε / 2) <
        ∑ q ∈ Finset.range 3, ∑ t ∈ Finset.range W, ‖causalBlock p W d' q t‖ ^ 2 := by
      have h := causalBlock_three_sum_lower_bound hp0 hp1 W d'
      dsimp only [C₀]; linarith
    have htend_sum :
        Tendsto (fun n : ℕ =>
            ∑ q ∈ Finset.range 3, ∑ t ∈ Finset.range W,
              ‖shellOpPIter p n (d' + 1) (flatPulse n W)
                ((q * (2 * 3 ^ (n + d')) + t : ℕ) : ZMod (2 * 3 ^ (n + d' + 1)))‖ ^ 2)
          atTop
          (nhds (∑ q ∈ Finset.range 3, ∑ t ∈ Finset.range W, ‖causalBlock p W d' q t‖ ^ 2)) := by
      refine tendsto_finset_sum_real _ _ _ fun q _ => tendsto_finset_sum_real _ _ _ fun t ht => ?_
      rw [Finset.mem_range] at ht
      have ht1 := (tendsto_shellOpPIter_flatPulse_all hp0 hp1 W d').2 q t ht
      exact (ht1.norm).pow 2
    have hev_ge : ∀ᶠ n : ℕ in atTop,
        (W : ℝ) * (C₀ - ε) ≤
          ∑ q ∈ Finset.range 3, ∑ t ∈ Finset.range W,
            ‖shellOpPIter p n (d' + 1) (flatPulse n W)
              ((q * (2 * 3 ^ (n + d')) + t : ℕ) : ZMod (2 * 3 ^ (n + d' + 1)))‖ ^ 2 := by
      have hlt : (W : ℝ) * (C₀ - ε) <
          ∑ q ∈ Finset.range 3, ∑ t ∈ Finset.range W, ‖causalBlock p W d' q t‖ ^ 2 := by
        have hW_R : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW_pos
        nlinarith
      exact (htend_sum.eventually (Ioi_mem_nhds hlt)).mono fun _ h => le_of_lt h
    rcases (hev_ge.and (Filter.eventually_ge_atTop W)).exists_forall_of_atTop with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨hge_n, hnW⟩ := hN₀ n hn
    have hW_lt_Ln : W < 2 * 3 ^ n := by
      have h3 : n < 3 ^ n := Nat.lt_pow_self (by decide : 1 < 3)
      omega
    have hW_le_Lnd : W ≤ 2 * 3 ^ (n + d') := by
      have h3 : 3 ^ n ≤ 3 ^ (n + d') := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    refine ⟨flatPulse n W, ?_, ?_⟩
    · have hnorm_fp : ∑ t : ZMod (2 * 3 ^ n), ‖flatPulse n W t‖ ^ 2 = (W : ℝ) := by
        let S := (Finset.univ : Finset (ZMod (2 * 3 ^ n))).filter (fun t => t.val < W)
        have hrew : ∑ t : ZMod (2 * 3 ^ n), ‖flatPulse n W t‖ ^ 2 = ∑ _t ∈ S, (1 : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          unfold flatPulse; split_ifs <;> norm_num
        rw [hrew, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : S.card = W := by
          have hbij : S = Finset.image (fun k : ℕ => (k : ZMod (2 * 3 ^ n))) (Finset.range W) := by
            ext t
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
            constructor
            · intro ht; exact ⟨t.val, ht, ZMod.natCast_zmod_val t⟩
            · rintro ⟨k, hk, rfl⟩
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; exact hk
          rw [hbij, Finset.card_image_of_injOn]
          · exact Finset.card_range W
          · intro k₁ hk₁ k₂ hk₂ h
            rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
            have hv := congrArg ZMod.val h
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at hv
            exact hv
        rw [hcard]
      rw [hnorm_fp]
      exact Nat.cast_pos.mpr hW_pos
    · have hnorm_fp : ∑ t : ZMod (2 * 3 ^ n), ‖flatPulse n W t‖ ^ 2 = (W : ℝ) := by
        let S := (Finset.univ : Finset (ZMod (2 * 3 ^ n))).filter (fun t => t.val < W)
        have hrew : ∑ t : ZMod (2 * 3 ^ n), ‖flatPulse n W t‖ ^ 2 = ∑ _t ∈ S, (1 : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          unfold flatPulse; split_ifs <;> norm_num
        rw [hrew, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : S.card = W := by
          have hbij : S = Finset.image (fun k : ℕ => (k : ZMod (2 * 3 ^ n))) (Finset.range W) := by
            ext t
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
            constructor
            · intro ht; exact ⟨t.val, ht, ZMod.natCast_zmod_val t⟩
            · rintro ⟨k, hk, rfl⟩
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; exact hk
          rw [hbij, Finset.card_image_of_injOn]
          · exact Finset.card_range W
          · intro k₁ hk₁ k₂ hk₂ h
            rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
            have hv := congrArg ZMod.val h
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at hv
            exact hv
        rw [hcard]
      rw [hnorm_fp]
      -- The 3 * W block indices (q, t) inject into ZMod (2 * 3^(n + d' + 1))!
      let idx : ℕ × ℕ → ZMod (2 * 3 ^ (n + d' + 1)) := fun p =>
        ((p.1 * (2 * 3 ^ (n + d')) + p.2 : ℕ) : ZMod (2 * 3 ^ (n + d' + 1)))
      have hinj : Set.InjOn idx ((Finset.range 3 ×ˢ Finset.range W : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro x hx y hy h
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx hy
        have hlt_x : x.1 * (2 * 3 ^ (n + d')) + x.2 < 2 * 3 ^ (n + d' + 1) := by
          have h3p : 2 * 3 ^ (n + d' + 1) = 3 * (2 * 3 ^ (n + d')) := by rw [pow_succ]; ring
          nlinarith
        have hlt_y : y.1 * (2 * 3 ^ (n + d')) + y.2 < 2 * 3 ^ (n + d' + 1) := by
          have h3p : 2 * 3 ^ (n + d' + 1) = 3 * (2 * 3 ^ (n + d')) := by rw [pow_succ]; ring
          nlinarith
        have hv := congrArg ZMod.val h
        dsimp only [idx] at hv
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_x, Nat.mod_eq_of_lt hlt_y] at hv
        have h1 : x.1 = y.1 := by nlinarith
        have h2 : x.2 = y.2 := by nlinarith
        exact Prod.ext h1 h2
      have hsub_sum :
          ∑ q ∈ Finset.range 3, ∑ t ∈ Finset.range W,
            ‖shellOpPIter p n (d' + 1) (flatPulse n W)
              ((q * (2 * 3 ^ (n + d')) + t : ℕ) : ZMod (2 * 3 ^ (n + d' + 1)))‖ ^ 2 ≤
          ∑ z : ZMod (2 * 3 ^ (n + (d' + 1))), ‖shellOpPIter p n (d' + 1) (flatPulse n W) z‖ ^ 2 := by
        rw [← Finset.sum_product']
        have hrew : ∑ x ∈ Finset.range 3 ×ˢ Finset.range W,
            ‖shellOpPIter p n (d' + 1) (flatPulse n W) (idx x)‖ ^ 2 =
            ∑ z ∈ Finset.image idx (Finset.range 3 ×ˢ Finset.range W),
              ‖shellOpPIter p n (d' + 1) (flatPulse n W) z‖ ^ 2 :=
          (Finset.sum_image (f := fun z => ‖shellOpPIter p n (d' + 1) (flatPulse n W) z‖ ^ 2)
            (g := idx) hinj).symm
        rw [hrew]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have hlhs_comm : (C₀ - ε) * (W : ℝ) = (W : ℝ) * (C₀ - ε) := mul_comm _ _
      exact (hlhs_comm.le.trans hge_n).trans hsub_sum
  refine ⟨hmain, ?_⟩
  let ε₀ : ℝ := 3 * p ^ 2 / (4 * (2 - p) ^ 2)
  have hε₀ : 0 < ε₀ := by
    have h2p : 0 < 2 - p := by linarith
    positivity
  obtain ⟨N₀, hN₀⟩ := hmain ε₀ hε₀
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨f, hf_pos, hge⟩ := hN₀ n hn
  refine ⟨f, hf_pos, ?_⟩
  have hstrict : (3 / 2 : ℝ) < 3 / 2 + 3 * p ^ 2 / (2 * (2 - p) ^ 2) - ε₀ := by
    dsimp only [ε₀]
    have h2p : 0 < (2 - p) ^ 2 := sq_pos_of_pos (by linarith)
    have hpos : 0 < 3 * p ^ 2 / (4 * (2 - p) ^ 2) := by positivity
    have heq : 3 / 2 + 3 * p ^ 2 / (2 * (2 - p) ^ 2) - 3 * p ^ 2 / (4 * (2 - p) ^ 2) =
        3 / 2 + 3 * p ^ 2 / (4 * (2 - p) ^ 2) := by
      field_simp [h2p.ne']; ring
    linarith
  exact (mul_lt_mul_of_pos_right hstrict hf_pos).trans_le hge

-- ============================================================================
-- §4. SUBCRITICAL SHIFTED `V ≥ 0` BLOWUP SHOCKWAVE (`p = 9993 / 20000 < 1/2`!)
--     & GENERAL-`a` MERSENNE / RAMANUJAN-NAGELL `L = 4` COLLISION LAW (`[IR1C]`)
-- ============================================================================

/-- Constructive `p`-parameterized shifted `V ≥ 0` Syracuse measure `μ̃_m^{(p)}` on `ZMod (3^m)`,
defined purely by a `2 · 3^m`-term finite sum (ZERO `tsum`, ZERO `MeasureTheory`). -/
noncomputable def shiftedSyrMeasureP (p : ℝ) : (m : ℕ) → ZMod (3 ^ m) → ℝ
  | 0, _ => 1
  | m + 1, x =>
      (1 - (1 - p) ^ (2 * 3 ^ m))⁻¹ *
        ∑ k ∈ Finset.range (2 * 3 ^ m),
          p * (1 - p) ^ k *
            if ((2 : ZMod (3 ^ (m + 1))) ^ k * x).val % 3 = 1 then
              shiftedSyrMeasureP p m ((((2 : ZMod (3 ^ (m + 1))) ^ k * x).val / 3 : ℕ) : ZMod (3 ^ m))
            else 0

theorem shiftedSyrMeasureP_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (x : ZMod (3 ^ m)) : 0 ≤ shiftedSyrMeasureP p m x := by
  induction m with
  | zero => simp [shiftedSyrMeasureP]
  | succ m ih =>
      unfold shiftedSyrMeasureP
      have h1p0 : 0 < 1 - p := by linarith
      have h1p1 : 1 - p < 1 := by linarith
      have hden : 0 < 1 - (1 - p) ^ (2 * 3 ^ m) := by
        have hlt : (1 - p) ^ (2 * 3 ^ m) < 1 := pow_lt_one₀ h1p0.le h1p1 (by positivity)
        linarith
      refine mul_nonneg (inv_nonneg.mpr hden.le) (Finset.sum_nonneg fun k _ => ?_)
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact ih _
      · exact le_rfl

/-- Exact 1-step Markov recurrence of `shiftedSyrMeasureP p` (`∀ p ∈ (0, 1), ∀ m, ∀ x`):
`μ̃_{m+1}^{(p)}(x) = (1 - p) μ̃_{m+1}^{(p)}(2 x) + p · [x ≡ 1 mod 3] μ̃_m^{(p)}(x / 3)`! -/
theorem shiftedSyrMeasureP_step_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    shiftedSyrMeasureP p (m + 1) x =
      (1 - p) * shiftedSyrMeasureP p (m + 1) (2 * x) +
      p *
        if x.val % 3 = 1 then
          shiftedSyrMeasureP p m (((x.val / 3 : ℕ) : ZMod (3 ^ m)))
        else 0 := by
  let L := 2 * 3 ^ m
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hden_ne : 1 - (1 - p) ^ L ≠ 0 := by
    have hlt : (1 - p) ^ L < 1 := pow_lt_one₀ h1p0.le h1p1 (by positivity)
    linarith
  let g : ZMod (3 ^ (m + 1)) → ℝ := fun z =>
    if z.val % 3 = 1 then shiftedSyrMeasureP p m (((z.val / 3 : ℕ) : ZMod (3 ^ m))) else 0
  let f : ℕ → ℝ := fun k => p * (1 - p) ^ k * g ((2 : ZMod (3 ^ (m + 1))) ^ k * x)
  have hcur : shiftedSyrMeasureP p (m + 1) x = (1 - (1 - p) ^ L)⁻¹ * ∑ k ∈ Finset.range L, f k := rfl
  have hnext : (1 - p) * shiftedSyrMeasureP p (m + 1) (2 * x) =
      (1 - (1 - p) ^ L)⁻¹ * ∑ k ∈ Finset.range L, f (k + 1) := by
    change (1 - p) * ((1 - (1 - p) ^ L)⁻¹ *
      ∑ k ∈ Finset.range L, p * (1 - p) ^ k * g ((2 : ZMod (3 ^ (m + 1))) ^ k * (2 * x))) = _
    rw [← mul_assoc, mul_comm (1 - p), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [f]
    have h2pow : (2 : ZMod (3 ^ (m + 1))) ^ k * (2 * x) = (2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x := by
      rw [pow_succ (2 : ZMod (3 ^ (m + 1))) k]; ring
    rw [h2pow, pow_succ (1 - p) k]; ring
  have htele : ∑ k ∈ Finset.range L, f k - ∑ k ∈ Finset.range L, f (k + 1) = f 0 - f L := by
    have h1 : ∑ k ∈ Finset.range (L + 1), f k = (∑ k ∈ Finset.range L, f (k + 1)) + f 0 :=
      Finset.sum_range_succ' f L
    have h2 : ∑ k ∈ Finset.range (L + 1), f k = (∑ k ∈ Finset.range L, f k) + f L :=
      Finset.sum_range_succ f L
    linarith
  have hfL : f L = (1 - p) ^ L * f 0 := by
    dsimp only [f]
    rw [two_pow_two_mul_three_pow_zmod m, pow_zero, pow_zero, one_mul]; ring
  have hf0 : f 0 = p * g x := by dsimp only [f]; rw [pow_zero, pow_zero, one_mul, mul_one]
  rw [hcur, hnext]
  have hdiff : (1 - (1 - p) ^ L)⁻¹ * ∑ k ∈ Finset.range L, f k -
      (1 - (1 - p) ^ L)⁻¹ * ∑ k ∈ Finset.range L, f (k + 1) = p * g x := by
    rw [← mul_sub, htele, hfL, hf0]
    have hfac : p * g x - (1 - p) ^ L * (p * g x) = (1 - (1 - p) ^ L) * (p * g x) := by ring
    rw [hfac, ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
  change _ = _ + p * g x
  linarith

private theorem shiftedSyrMeasureP_ge_finite_push {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m B : ℕ) (z : ZMod (3 ^ (m + 1))) :
    ∑ v ∈ Finset.range B, ∑ y : ZMod (3 ^ m),
      (if stepZMod m v y = z then p * (1 - p) ^ v * shiftedSyrMeasureP p m y else 0) ≤
    shiftedSyrMeasureP p (m + 1) z := by
  have hiter : ∀ k : ℕ, ∀ x : ZMod (3 ^ (m + 1)),
      (∑ v ∈ Finset.range k,
        p * (1 - p) ^ v *
          if ((2 : ZMod (3 ^ (m + 1))) ^ v * x).val % 3 = 1 then
            shiftedSyrMeasureP p m ((((2 : ZMod (3 ^ (m + 1))) ^ v * x).val / 3 : ℕ) : ZMod (3 ^ m))
          else 0) +
      (1 - p) ^ k * shiftedSyrMeasureP p (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ k * x) =
      shiftedSyrMeasureP p (m + 1) x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
        intro x
        rw [Finset.sum_range_succ, add_assoc]
        have hstep := shiftedSyrMeasureP_step_eq hp0 hp1 m ((2 : ZMod (3 ^ (m + 1))) ^ k * x)
        have h2mul : (2 : ZMod (3 ^ (m + 1))) * ((2 : ZMod (3 ^ (m + 1))) ^ k * x) =
            (2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x := by
          rw [pow_succ (2 : ZMod (3 ^ (m + 1))) k]; ring
        rw [h2mul] at hstep
        have hmul := congrArg ((1 - p) ^ k * ·) hstep
        have hrhs :
            (1 - p) ^ k *
              ((1 - p) * shiftedSyrMeasureP p (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x) +
                p * if ((2 : ZMod (3 ^ (m + 1))) ^ k * x).val % 3 = 1 then
                  shiftedSyrMeasureP p m ((((2 : ZMod (3 ^ (m + 1))) ^ k * x).val / 3 : ℕ) : ZMod (3 ^ m))
                else 0) =
            p * (1 - p) ^ k *
              (if ((2 : ZMod (3 ^ (m + 1))) ^ k * x).val % 3 = 1 then
                shiftedSyrMeasureP p m ((((2 : ZMod (3 ^ (m + 1))) ^ k * x).val / 3 : ℕ) : ZMod (3 ^ m))
              else 0) +
            (1 - p) ^ (k + 1) * shiftedSyrMeasureP p (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x) := by
          rw [pow_succ (1 - p) k]; ring
        rw [hrhs] at hmul
        rw [← hmul]
        exact ih x
  have h1p0 : 0 < 1 - p := by linarith
  have hle_sum :
      ∑ v ∈ Finset.range B,
        p * (1 - p) ^ v *
          (if ((2 : ZMod (3 ^ (m + 1))) ^ v * z).val % 3 = 1 then
            shiftedSyrMeasureP p m ((((2 : ZMod (3 ^ (m + 1))) ^ v * z).val / 3 : ℕ) : ZMod (3 ^ m))
          else 0) ≤
      shiftedSyrMeasureP p (m + 1) z := by
    have hrem : 0 ≤ (1 - p) ^ B * shiftedSyrMeasureP p (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ B * z) :=
      mul_nonneg (pow_nonneg h1p0.le B) (shiftedSyrMeasureP_nonneg hp0 hp1 (m + 1) _)
    linarith [hiter B z]
  refine le_trans ?_ hle_sum
  refine Finset.sum_le_sum fun v _ => ?_
  have hstep_iff : ∀ y : ZMod (3 ^ m),
      stepZMod m v y = z ↔
        (3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1 =
          (2 : ZMod (3 ^ (m + 1))) ^ v * z := by
    intro y
    unfold stepZMod
    constructor
    · intro h
      have h1 := congrArg ((2 : ZMod (3 ^ (m + 1))) ^ v * ·) h
      rw [← mul_assoc, ← mul_pow, two_mul_inv2ModThreePow, one_pow, one_mul] at h1
      exact h1
    · intro h
      have h1 := congrArg ((inv2ModThreePow (m + 1)) ^ v * ·) h
      rw [← mul_assoc, ← mul_pow, mul_comm (inv2ModThreePow (m + 1)) 2, two_mul_inv2ModThreePow,
        one_pow, one_mul] at h1
      exact h1
  have hval31 : ∀ y : ZMod (3 ^ m),
      ((3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1).val = 3 * y.val + 1 := by
    intro y
    have hlt : 3 * y.val + 1 < 3 ^ (m + 1) := by
      have hy := y.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
    have hcast : (3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1 =
        ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; ring
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  by_cases hmod : ((2 : ZMod (3 ^ (m + 1))) ^ v * z).val % 3 = 1
  · simp only [hmod, ↓reduceIte]
    let y0 : ZMod (3 ^ m) := ((((2 : ZMod (3 ^ (m + 1))) ^ v * z).val / 3 : ℕ) : ZMod (3 ^ m))
    have hy0_lt : ((2 : ZMod (3 ^ (m + 1))) ^ v * z).val / 3 < 3 ^ m := by
      have hv := ((2 : ZMod (3 ^ (m + 1))) ^ v * z).val_lt
      have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      omega
    have hy0_val : y0.val = ((2 : ZMod (3 ^ (m + 1))) ^ v * z).val / 3 := by
      dsimp only [y0]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy0_lt]
    have hy0_eq : stepZMod m v y0 = z := by
      rw [hstep_iff]
      apply ZMod.val_injective
      rw [hval31, hy0_val]
      omega
    have huniq : ∀ y : ZMod (3 ^ m), stepZMod m v y = z → y = y0 := by
      intro y hy
      rw [hstep_iff] at hy
      have hv := congrArg ZMod.val hy
      rw [hval31] at hv
      apply ZMod.val_injective
      rw [hy0_val]; omega
    rw [Finset.sum_eq_single y0]
    · simp [hy0_eq, y0]
    · intro y _ hne
      have hne_z : stepZMod m v y ≠ z := fun h => hne (huniq y h)
      simp [hne_z]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hmod, ↓reduceIte, mul_zero]
    have hzero : ∑ y : ZMod (3 ^ m),
        (if stepZMod m v y = z then p * (1 - p) ^ v * shiftedSyrMeasureP p m y else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : stepZMod m v y ≠ z := by
        intro h
        rw [hstep_iff] at h
        have hv := congrArg ZMod.val h
        rw [hval31] at hv
        omega
      simp [hne]
    rw [hzero]

private theorem shiftedSyrMeasureP_ge_wordProbP_sum_aux {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m B : ℕ) (z : ZMod (3 ^ m)) :
    ∑ w ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
        (fun w => syrWordZMod m (wordToList w) = z), wordProbP p w ≤
      shiftedSyrMeasureP p m z := by
  induction m with
  | zero =>
      have hz0 : z = 0 := Subsingleton.elim (α := ZMod 1) z 0
      subst hz0
      have hcard : (Finset.univ : Finset (Fin 0 → Fin B)).filter
          (fun w => syrWordZMod 0 (wordToList w) = 0) = {Fin.elim0} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext i; exact Fin.elim0 i
        · intro _; exact Subsingleton.elim (α := ZMod 1) _ _
      rw [hcard, Finset.sum_singleton]
      simp [wordProbP, shiftedSyrMeasureP]
  | succ m ih =>
      have hsnoc_word : ∀ (u : Fin m → Fin B) (v : Fin B),
          wordToList (Fin.snoc u v) = wordToList u ++ [v.val] := by
        intro u v
        unfold wordToList
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
        by_cases hi : i < m
        · simp [hi, Fin.snoc]
        · have him : i = m := by simp only [List.length_ofFn] at hi1; omega
          subst him; simp [Fin.snoc]
      have hsnoc_zmod : ∀ (l : List ℕ) (v : ℕ),
          syrWordZMod (m + 1) (l ++ [v]) = stepZMod m v (syrWordZMod m l) := by
        intro l v
        have hnum_append : syrWordNum (l ++ [v]) = 3 * syrWordNum l + 2 ^ l.sum := by
          induction l with
          | nil => simp [syrWordNum]
          | cons a rest ihr =>
              simp only [List.cons_append, syrWordNum, List.length_append, List.length_singleton,
                List.sum_cons, pow_succ, pow_add]
              rw [ihr]; ring
        conv_lhs => unfold syrWordZMod
        conv_rhs => unfold stepZMod
        rw [List.sum_append, List.sum_singleton, hnum_append,
          pow_add (inv2ModThreePow (m + 1)) l.sum v]
        push_cast
        have h3val : (3 : ZMod (3 ^ (m + 1))) *
            ((syrWordZMod m l).val : ZMod (3 ^ (m + 1))) =
            (3 : ZMod (3 ^ (m + 1))) * (syrWordNum l : ZMod (3 ^ (m + 1))) *
              (inv2ModThreePow (m + 1)) ^ l.sum := by
          have hmul2 : (2 : ZMod (3 ^ (m + 1))) ^ l.sum *
              ((3 : ZMod (3 ^ (m + 1))) * ((syrWordZMod m l).val : ZMod (3 ^ (m + 1)))) =
              (3 : ZMod (3 ^ (m + 1))) * (syrWordNum l : ZMod (3 ^ (m + 1))) := by
            have hmod : (2 ^ l.sum * (syrWordZMod m l).val) % 3 ^ m = syrWordNum l % 3 ^ m := by
              have hz : ((2 ^ l.sum * (syrWordZMod m l).val : ℕ) : ZMod (3 ^ m)) =
                  (syrWordNum l : ZMod (3 ^ m)) := by
                push_cast
                rw [ZMod.natCast_zmod_val]
                unfold syrWordZMod
                rw [mul_comm ((2 : ZMod (3 ^ m)) ^ l.sum), mul_assoc, ← mul_pow,
                  mul_comm (inv2ModThreePow m) 2, two_mul_inv2ModThreePow, one_pow, mul_one]
              have hv := congrArg ZMod.val hz
              rw [ZMod.val_natCast, ZMod.val_natCast] at hv
              exact hv
            have hdiv1 := Nat.div_add_mod (2 ^ l.sum * (syrWordZMod m l).val) (3 ^ m)
            have hdiv2 := Nat.div_add_mod (syrWordNum l) (3 ^ m)
            rw [hmod] at hdiv1
            have h3eq : 3 * (2 ^ l.sum * (syrWordZMod m l).val) +
                3 ^ (m + 1) * (syrWordNum l / 3 ^ m) =
                3 * syrWordNum l + 3 ^ (m + 1) * (2 ^ l.sum * (syrWordZMod m l).val / 3 ^ m) := by
              have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
              calc 3 * (2 ^ l.sum * (syrWordZMod m l).val) + 3 ^ (m + 1) * (syrWordNum l / 3 ^ m)
                  = 3 * (3 ^ m * (2 ^ l.sum * (syrWordZMod m l).val / 3 ^ m) + syrWordNum l % 3 ^ m) +
                      (3 * 3 ^ m) * (syrWordNum l / 3 ^ m) := by rw [hdiv1, h3p]
                _ = 3 * (3 ^ m * (syrWordNum l / 3 ^ m) + syrWordNum l % 3 ^ m) +
                      (3 * 3 ^ m) * (2 ^ l.sum * (syrWordZMod m l).val / 3 ^ m) := by ring
                _ = 3 * syrWordNum l + 3 ^ (m + 1) * (2 ^ l.sum * (syrWordZMod m l).val / 3 ^ m) := by
                      rw [hdiv2, h3p]
            have hcast := congrArg (Nat.cast : ℕ → ZMod (3 ^ (m + 1))) h3eq
            push_cast at hcast
            have h0 : ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 1))) = 0 := ZMod.natCast_self _
            rw [show (3 : ZMod (3 ^ (m + 1))) ^ (m + 1) = ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 1))) by
              push_cast; rfl, h0, zero_mul, add_zero, zero_mul, add_zero] at hcast
            linear_combination hcast
          calc (3 : ZMod (3 ^ (m + 1))) * ((syrWordZMod m l).val : ZMod (3 ^ (m + 1)))
              = (inv2ModThreePow (m + 1)) ^ l.sum *
                  ((2 : ZMod (3 ^ (m + 1))) ^ l.sum *
                    ((3 : ZMod (3 ^ (m + 1))) * ((syrWordZMod m l).val : ZMod (3 ^ (m + 1))))) := by
                  rw [← mul_assoc, ← mul_pow, mul_comm (inv2ModThreePow (m + 1)) 2,
                    two_mul_inv2ModThreePow, one_pow, one_mul]
            _ = (inv2ModThreePow (m + 1)) ^ l.sum *
                  ((3 : ZMod (3 ^ (m + 1))) * (syrWordNum l : ZMod (3 ^ (m + 1)))) := by
                  rw [hmul2]
            _ = (3 : ZMod (3 ^ (m + 1))) * (syrWordNum l : ZMod (3 ^ (m + 1))) *
                  (inv2ModThreePow (m + 1)) ^ l.sum := by ring
        rw [h3val]
        have h2i : (2 : ZMod (3 ^ (m + 1))) ^ l.sum * (inv2ModThreePow (m + 1)) ^ l.sum = 1 := by
          rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
        calc (3 * (syrWordNum l : ZMod (3 ^ (m + 1))) + (2 : ZMod (3 ^ (m + 1))) ^ l.sum) *
                ((inv2ModThreePow (m + 1)) ^ l.sum * (inv2ModThreePow (m + 1)) ^ v)
            = (inv2ModThreePow (m + 1)) ^ v *
                (3 * (syrWordNum l : ZMod (3 ^ (m + 1))) * (inv2ModThreePow (m + 1)) ^ l.sum +
                  ((2 : ZMod (3 ^ (m + 1))) ^ l.sum * (inv2ModThreePow (m + 1)) ^ l.sum)) := by ring
          _ = (inv2ModThreePow (m + 1)) ^ v *
                (3 * (syrWordNum l : ZMod (3 ^ (m + 1))) * (inv2ModThreePow (m + 1)) ^ l.sum + 1) := by
                rw [h2i]
      have hsnoc_prob : ∀ (u : Fin m → Fin B) (v : Fin B),
          wordProbP p (Fin.snoc u v) = p * (1 - p) ^ v.val * wordProbP p u := by
        intro u v
        unfold wordProbP
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        ring
      let eSnoc : ((Fin m → Fin B) × Fin B) ≃ (Fin (m + 1) → Fin B) :=
        { toFun := fun uv => Fin.snoc uv.1 uv.2
          invFun := fun w => (fun i => w i.castSucc, w (Fin.last m))
          left_inv := fun ⟨u, v⟩ => by
            apply Prod.ext
            · funext i; simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun w => by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc_last]
            · intro j; simp [Fin.snoc_castSucc] }
      have hrew_sum :
          ∑ w ∈ (Finset.univ : Finset (Fin (m + 1) → Fin B)).filter
              (fun w => syrWordZMod (m + 1) (wordToList w) = z), wordProbP p w =
          ∑ v ∈ Finset.range B, ∑ y : ZMod (3 ^ m),
            if stepZMod m v y = z then
              p * (1 - p) ^ v *
                ∑ u ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
                  (fun u => syrWordZMod m (wordToList u) = y), wordProbP p u
            else 0 := by
        rw [Finset.sum_filter]
        have h1 :
            ∑ w : Fin (m + 1) → Fin B,
              (if syrWordZMod (m + 1) (wordToList w) = z then wordProbP p w else 0) =
            ∑ uv : (Fin m → Fin B) × Fin B,
              (if stepZMod m uv.2.val (syrWordZMod m (wordToList uv.1)) = z then
                p * (1 - p) ^ uv.2.val * wordProbP p uv.1 else 0) := by
          refine (Fintype.sum_equiv eSnoc _ _ fun ⟨u, v⟩ => ?_).symm
          dsimp only [eSnoc, Equiv.coe_fn_mk]
          rw [hsnoc_word, hsnoc_zmod, hsnoc_prob]
        rw [h1, Fintype.sum_prod_type_right]
        let inner : ℕ → ℝ := fun v =>
          ∑ u : Fin m → Fin B,
            (if stepZMod m v (syrWordZMod m (wordToList u)) = z then
              p * (1 - p) ^ v * wordProbP p u else 0)
        change ∑ v : Fin B, inner v.val = _
        rw [Fin.sum_univ_eq_sum_range inner B]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [inner]
        have hfib :
            ∑ u : Fin m → Fin B,
              (if stepZMod m v (syrWordZMod m (wordToList u)) = z then
                p * (1 - p) ^ v * wordProbP p u else 0) =
            ∑ y : ZMod (3 ^ m),
              ∑ u ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
                (fun u => syrWordZMod m (wordToList u) = y),
                (if stepZMod m v (syrWordZMod m (wordToList u)) = z then
                  p * (1 - p) ^ v * wordProbP p u else 0) :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
        rw [hfib]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : stepZMod m v y = z
        · simp only [hy, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          simp [hu, hy]
        · simp only [hy, ↓reduceIte]
          refine Finset.sum_eq_zero fun u hu => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          simp [hu, hy]
      rw [hrew_sum]
      refine le_trans ?_ (shiftedSyrMeasureP_ge_finite_push hp0 hp1 m B z)
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun y _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_left (ih y) (mul_nonneg hp0.le (pow_nonneg (by linarith) v))
      · exact le_rfl

/-- Exact finite-word truncation lower bound for `shiftedSyrMeasureP p`:
for EVERY `p ∈ (0, 1)`, `m, B : ℕ`, `z : ZMod (3^m)`:
`∑_{w : Fin m → Fin B, syrWordZMod m (wordToList w) = z} wordProbP p w ≤ shiftedSyrMeasureP p m z`! -/
theorem shiftedSyrMeasureP_ge_wordProbP_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m B : ℕ) (z : ZMod (3 ^ m)) :
    ∑ w ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
        (fun w => syrWordZMod m (wordToList w) = z), wordProbP p w ≤
      shiftedSyrMeasureP p m z :=
  shiftedSyrMeasureP_ge_wordProbP_sum_aux hp0 hp1 m B z

open scoped Classical in
/-- Exact `p`-parametric finite-`B` (`B ≥ 7`) `L = 4` shifted rational collision formula (`[IR1C]`):
`81 · ∑_{w₁, w₂ : Fin 4 → Fin B, affineCompose w₁ = affineCompose w₂} P_p(w₁) P_p(w₂) =`
`(Λ(3,p)(1 - r^{2B}))^4 + 162 p^6 r^8 (1 - r^{2(B-1)})(1 - r^{2(B-2)})/(2-p)^2 + 162 p^6 r^{12} (1 - r^{2(B-2)})^2/(2-p)^2`! -/
theorem shifted_v_ge_zero_rational_collision_four_exact_p {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {B : ℕ} (hB : 7 ≤ B) :
    ((3 ^ 4 : ℕ) : ℝ) *
      ∑ w₁ : Fin 4 → Fin B, ∑ w₂ : Fin 4 → Fin B,
        (if ∀ x : ℚ, affineCompose (wordToList w₁) x = affineCompose (wordToList w₂) x then
          wordProbP p w₁ * wordProbP p w₂
        else 0) =
      (apCriticalityLambda 3 p * (1 - ((1 - p) ^ 2) ^ B)) ^ 4 +
      162 * p ^ 6 * (1 - p) ^ 8 * (1 - ((1 - p) ^ 2) ^ (B - 1)) * (1 - ((1 - p) ^ 2) ^ (B - 2)) / (2 - p) ^ 2 +
      162 * p ^ 6 * (1 - p) ^ 12 * (1 - ((1 - p) ^ 2) ^ (B - 2)) ^ 2 / (2 - p) ^ 2 := by
  let Block := Fin 4 → Fin B
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h2p_pos : 0 < 2 - p := by linarith
  have hr2_lt1 : r ^ 2 < 1 := by nlinarith
  have hgeom_r2 : ∀ K : ℕ, ∑ i : Fin K, (r ^ 2) ^ i.val = (1 - (r ^ 2) ^ K) / (p * (2 - p)) := by
    intro K
    rw [Fin.sum_univ_eq_sum_range (fun k => (r ^ 2) ^ k) K, geom_sum_eq hr2_lt1.ne]
    have hne : r ^ 2 - 1 ≠ 0 := by linarith
    have hden : p * (2 - p) ≠ 0 := mul_ne_zero hp0.ne' h2p_pos.ne'
    field_simp [hne, hden]; dsimp only [r]; ring
  let Pcoll : Block → Block → Prop :=
    fun w₁ w₂ => ∀ x : ℚ, affineCompose (wordToList w₁) x = affineCompose (wordToList w₂) x
  let F1a : Block → Block → Prop :=
    fun w₁ w₂ => ∃ a : Fin (B - 1), ∃ b : Fin (B - 2), w₁ = fam1A hB a b ∧ w₂ = fam1B hB a b
  let F1b : Block → Block → Prop := fun w₁ w₂ => F1a w₂ w₁
  let F2a : Block → Block → Prop :=
    fun w₁ w₂ => ∃ a : Fin (B - 2), ∃ b : Fin (B - 2), w₁ = fam2A hB a b ∧ w₂ = fam2B hB a b
  let F2b : Block → Block → Prop := fun w₁ w₂ => F2a w₂ w₁
  have hword4 : ∀ w : Block, wordToList w = [(w 0).val, (w 1).val, (w 2).val, (w 3).val] := by
    intro w; unfold wordToList; simp [List.ofFn_succ]
  have hword_inj : Function.Injective (wordToList : Block → List ℕ) := by
    intro w₁ w₂ h
    rw [hword4, hword4] at h
    injection h with h0 h'; injection h' with h1 h''; injection h'' with h2 h'''; injection h''' with h3 _
    funext i; fin_cases i <;> exact Fin.ext (by assumption)
  have hPiff : ∀ w₁ w₂ : Block,
      Pcoll w₁ w₂ ↔ w₁ = w₂ ∨ F1a w₁ w₂ ∨ F1b w₁ w₂ ∨ F2a w₁ w₂ ∨ F2b w₁ w₂ := by
    intro w₁ w₂
    dsimp only [Pcoll, F1a, F1b, F2a, F2b]
    rw [shifted_v_ge_zero_len_four_classification (by simp [wordToList]) (by simp [wordToList])]
    constructor
    · rintro (heq | ⟨a, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨a, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
      · exact Or.inl (hword_inj heq)
      · rw [hword4] at h1 h2
        injection h1 with ha1 h1'; injection h1' with hb1 h1''; injection h1'' with hc1 h1'''
        injection h1''' with hd1 _
        injection h2 with ha2 h2'; injection h2' with hb2 h2''; injection h2'' with hc2 h2'''
        injection h2''' with hd2 _
        have ha_lt : a < B - 1 := by have := (w₂ 0).isLt; omega
        have hb_lt : b < B - 2 := by have := (w₂ 3).isLt; omega
        refine Or.inr (Or.inl ⟨⟨a, ha_lt⟩, ⟨b, hb_lt⟩, ?_, ?_⟩)
        · funext i; fin_cases i <;> exact Fin.ext (by simp [fam1A, ha1, hb1, hc1, hd1])
        · funext i; fin_cases i <;> exact Fin.ext (by simp [fam1B, ha2, hb2, hc2, hd2])
      · rw [hword4] at h1 h2
        injection h1 with ha1 h1'; injection h1' with hb1 h1''; injection h1'' with hc1 h1'''
        injection h1''' with hd1 _
        injection h2 with ha2 h2'; injection h2' with hb2 h2''; injection h2'' with hc2 h2'''
        injection h2''' with hd2 _
        have ha_lt : a < B - 1 := by have := (w₁ 0).isLt; omega
        have hb_lt : b < B - 2 := by have := (w₁ 3).isLt; omega
        refine Or.inr (Or.inr (Or.inl ⟨⟨a, ha_lt⟩, ⟨b, hb_lt⟩, ?_, ?_⟩))
        · funext i; fin_cases i <;> exact Fin.ext (by simp [fam1A, ha2, hb2, hc2, hd2])
        · funext i; fin_cases i <;> exact Fin.ext (by simp [fam1B, ha1, hb1, hc1, hd1])
      · rw [hword4] at h1 h2
        injection h1 with ha1 h1'; injection h1' with hb1 h1''; injection h1'' with hc1 h1'''
        injection h1''' with hd1 _
        injection h2 with ha2 h2'; injection h2' with hb2 h2''; injection h2'' with hc2 h2'''
        injection h2''' with hd2 _
        have ha_lt : a < B - 2 := by have := (w₂ 0).isLt; omega
        have hb_lt : b < B - 2 := by have := (w₂ 3).isLt; omega
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨a, ha_lt⟩, ⟨b, hb_lt⟩, ?_, ?_⟩)))
        · funext i; fin_cases i <;> exact Fin.ext (by simp [fam2A, ha1, hb1, hc1, hd1])
        · funext i; fin_cases i <;> exact Fin.ext (by simp [fam2B, ha2, hb2, hc2, hd2])
      · rw [hword4] at h1 h2
        injection h1 with ha1 h1'; injection h1' with hb1 h1''; injection h1'' with hc1 h1'''
        injection h1''' with hd1 _
        injection h2 with ha2 h2'; injection h2' with hb2 h2''; injection h2'' with hc2 h2'''
        injection h2''' with hd2 _
        have ha_lt : a < B - 2 := by have := (w₁ 0).isLt; omega
        have hb_lt : b < B - 2 := by have := (w₁ 3).isLt; omega
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨a, ha_lt⟩, ⟨b, hb_lt⟩, ?_, ?_⟩)))
        · funext i; fin_cases i <;> exact Fin.ext (by simp [fam2A, ha2, hb2, hc2, hd2])
        · funext i; fin_cases i <;> exact Fin.ext (by simp [fam2B, ha1, hb1, hc1, hd1])
    · rintro (rfl | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨a.val, b.val, Or.inl ⟨by simp [hword4, fam1A], by simp [hword4, fam1B]⟩⟩)
      · exact Or.inr (Or.inl ⟨a.val, b.val, Or.inr ⟨by simp [hword4, fam1B], by simp [hword4, fam1A]⟩⟩)
      · exact Or.inr (Or.inr ⟨a.val, b.val, Or.inl ⟨by simp [hword4, fam2A], by simp [hword4, fam2B]⟩⟩)
      · exact Or.inr (Or.inr ⟨a.val, b.val, Or.inr ⟨by simp [hword4, fam2B], by simp [hword4, fam2A]⟩⟩)
  have hsplit : ∀ w₁ w₂ : Block,
      (if Pcoll w₁ w₂ then wordProbP p w₁ * wordProbP p w₂ else 0) =
        (if w₁ = w₂ then wordProbP p w₁ * wordProbP p w₂ else 0) +
        (if F1a w₁ w₂ then wordProbP p w₁ * wordProbP p w₂ else 0) +
        (if F1b w₁ w₂ then wordProbP p w₁ * wordProbP p w₂ else 0) +
        (if F2a w₁ w₂ then wordProbP p w₁ * wordProbP p w₂ else 0) +
        (if F2b w₁ w₂ then wordProbP p w₁ * wordProbP p w₂ else 0) := by
    intro w₁ w₂
    have hdisj :
        (w₁ = w₂ → ¬ F1a w₁ w₂ ∧ ¬ F1b w₁ w₂ ∧ ¬ F2a w₁ w₂ ∧ ¬ F2b w₁ w₂) ∧
        (F1a w₁ w₂ → ¬ F1b w₁ w₂ ∧ ¬ F2a w₁ w₂ ∧ ¬ F2b w₁ w₂) ∧
        (F1b w₁ w₂ → ¬ F2a w₁ w₂ ∧ ¬ F2b w₁ w₂) ∧
        (F2a w₁ w₂ → ¬ F2b w₁ w₂) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl; refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨a, b, h1, h2⟩; have := congrArg (fun f : Block => (f 2).val) (h1.symm.trans h2); simp [fam1A, fam1B] at this
        · rintro ⟨a, b, h1, h2⟩; have := congrArg (fun f : Block => (f 2).val) (h1.symm.trans h2); simp [fam1A, fam1B] at this
        · rintro ⟨a, b, h1, h2⟩; have := congrArg (fun f : Block => (f 2).val) (h1.symm.trans h2); simp [fam2A, fam2B] at this
        · rintro ⟨a, b, h1, h2⟩; have := congrArg (fun f : Block => (f 2).val) (h1.symm.trans h2); simp [fam2A, fam2B] at this
      · rintro ⟨a, b, rfl, rfl⟩; refine ⟨?_, ?_, ?_⟩
        · rintro ⟨a', b', h1, h2⟩; have := congrArg (fun f : Block => (f 2).val) h2; simp [fam1A, fam1B] at this
        · rintro ⟨a', b', h1, h2⟩; have := congrArg (fun f : Block => (f 2).val) h1; simp [fam1A, fam2A] at this
        · rintro ⟨a', b', h1, h2⟩; have := congrArg (fun f : Block => (f 2).val) h2; simp [fam1A, fam2B] at this
      · rintro ⟨a, b, rfl, rfl⟩; refine ⟨?_, ?_⟩
        · rintro ⟨a', b', h1, h2⟩; have := congrArg (fun f : Block => (f 2).val) h1; simp [fam1B, fam2A] at this
        · rintro ⟨a', b', h1, h2⟩; have := congrArg (fun f : Block => (f 2).val) h1; simp [fam1A, fam2A] at this
      · rintro ⟨a, b, rfl, rfl⟩ ⟨a', b', h1, h2⟩; have := congrArg (fun f : Block => (f 2).val) h2; simp [fam2A, fam2B] at this
    by_cases h0 : w₁ = w₂
    · subst h0; have hp : Pcoll w₁ w₁ := (hPiff w₁ w₁).mpr (Or.inl rfl)
      obtain ⟨n1, n2, n3, n4⟩ := hdisj.1 rfl; simp only [hp, n1, n2, n3, n4, ↓reduceIte, add_zero]
    · by_cases h1 : F1a w₁ w₂
      · have hp : Pcoll w₁ w₂ := (hPiff w₁ w₂).mpr (Or.inr (Or.inl h1))
        obtain ⟨n2, n3, n4⟩ := hdisj.2.1 h1; simp only [hp, h0, h1, n2, n3, n4, ↓reduceIte, zero_add, add_zero]
      · by_cases h2 : F1b w₁ w₂
        · have hp : Pcoll w₁ w₂ := (hPiff w₁ w₂).mpr (Or.inr (Or.inr (Or.inl h2)))
          obtain ⟨n3, n4⟩ := hdisj.2.2.1 h2; simp only [hp, h0, h1, h2, n3, n4, ↓reduceIte, zero_add, add_zero]
        · by_cases h3 : F2a w₁ w₂
          · have hp : Pcoll w₁ w₂ := (hPiff w₁ w₂).mpr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
            have n4 := hdisj.2.2.2 h3; simp only [hp, h0, h1, h2, h3, n4, ↓reduceIte, zero_add, add_zero]
          · by_cases h4 : F2b w₁ w₂
            · have hp : Pcoll w₁ w₂ := (hPiff w₁ w₂).mpr (Or.inr (Or.inr (Or.inr (Or.inr h4))))
              simp only [hp, h0, h1, h2, h3, h4, ↓reduceIte, zero_add]
            · have hp : ¬ Pcoll w₁ w₂ := fun h => by
                rcases (hPiff w₁ w₂).mp h with h | h | h | h | h
                · exact h0 h
                · exact h1 h
                · exact h2 h
                · exact h3 h
                · exact h4 h
              simp only [hp, h0, h1, h2, h3, h4, ↓reduceIte, add_zero]
  change ((3 ^ 4 : ℕ) : ℝ) * ∑ w₁ : Block, ∑ w₂ : Block, (if Pcoll w₁ w₂ then wordProbP p w₁ * wordProbP p w₂ else 0) = _
  simp_rw [hsplit, Finset.sum_add_distrib]
  -- 1. Diagonal sum:
  have hS0 : ∑ w₁ : Block, ∑ w₂ : Block, (if w₁ = w₂ then wordProbP p w₁ * wordProbP p w₂ else 0) =
      (p * (1 - (r ^ 2) ^ B) / (2 - p)) ^ 4 := by
    have hi : ∀ w₁ : Block, ∑ w₂ : Block, (if w₁ = w₂ then wordProbP p w₁ * wordProbP p w₂ else 0) =
        (wordProbP p w₁) ^ 2 := fun w₁ => by
      rw [Finset.sum_eq_single w₁]
      · simp [sq]
      · intro w₂ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hi]
    have hsq : ∀ w : Block, (wordProbP p w) ^ 2 = ∏ i : Fin 4, (p ^ 2 * (r ^ 2) ^ (w i).val) := by
      intro w; unfold wordProbP; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [r]; rw [mul_pow, ← pow_mul, mul_comm (w i).val 2, pow_mul]
    simp_rw [hsq]
    rw [← Fintype.prod_sum (fun (_ : Fin 4) (a : Fin B) => p ^ 2 * (r ^ 2) ^ a.val)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Finset.mul_sum, hgeom_r2 B]
    field_simp [hp0.ne', h2p_pos.ne']
  -- 2. Family 1a sum (and F1b = F1a by symmetry):
  have hF1a_inj : Function.Injective (fun ab : Fin (B - 1) × Fin (B - 2) => (fam1A hB ab.1 ab.2, fam1B hB ab.1 ab.2)) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h1 := congrArg (fun pr : Block × Block => (pr.1 0).val) h
    have h2 := congrArg (fun pr : Block × Block => (pr.1 3).val) h
    simp only [fam1A] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hS1a : ∑ w₁ : Block, ∑ w₂ : Block, (if F1a w₁ w₂ then wordProbP p w₁ * wordProbP p w₂ else 0) =
      p ^ 6 * r ^ 8 * (1 - (r ^ 2) ^ (B - 1)) * (1 - (r ^ 2) ^ (B - 2)) / (2 - p) ^ 2 := by
    rw [← Fintype.sum_prod_type (fun pr : Block × Block =>
      if F1a pr.1 pr.2 then wordProbP p pr.1 * wordProbP p pr.2 else 0)]
    have hfilt : ∑ pr : Block × Block, (if F1a pr.1 pr.2 then wordProbP p pr.1 * wordProbP p pr.2 else 0) =
        ∑ ab : Fin (B - 1) × Fin (B - 2), wordProbP p (fam1A hB ab.1 ab.2) * wordProbP p (fam1B hB ab.1 ab.2) := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_bij (fun (ab : Fin (B - 1) × Fin (B - 2)) _ => (fam1A hB ab.1 ab.2, fam1B hB ab.1 ab.2))
        ?_ ?_ ?_ ?_).symm
      · intro ab _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨ab.1, ab.2, rfl, rfl⟩
      · intro ab₁ _ ab₂ _ h; exact hF1a_inj h
      · intro pr hpr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpr
        rcases hpr with ⟨a, b, h1, h2⟩
        exact ⟨(a, b), Finset.mem_univ _, Prod.ext h1.symm h2.symm⟩
      · intro _ _; rfl
    rw [hfilt, Fintype.sum_prod_type]
    have hterm : ∀ (a : Fin (B - 1)) (b : Fin (B - 2)),
        wordProbP p (fam1A hB a b) * wordProbP p (fam1B hB a b) =
          p ^ 8 * r ^ 8 * (r ^ 2) ^ a.val * (r ^ 2) ^ b.val := by
      intro a b
      unfold wordProbP
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      simp only [fam1A, fam1B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change (p * r ^ a.val * (p * r ^ 0) * (p * r ^ 4) * (p * r ^ b.val)) *
          (p * r ^ (a.val + 1) * (p * r ^ 0) * (p * r ^ 1) * (p * r ^ (b.val + 2))) = _
      have ha2 : r ^ a.val * r ^ (a.val + 1) = (r ^ 2) ^ a.val * r := by
        rw [pow_succ, ← pow_mul, mul_comm 2 a.val, pow_mul, sq]; ring
      have hb2 : r ^ b.val * r ^ (b.val + 2) = (r ^ 2) ^ b.val * r ^ 2 := by
        rw [pow_add, ← pow_mul, mul_comm 2 b.val, pow_mul, sq]; ring
      calc (p * r ^ a.val * (p * r ^ 0) * (p * r ^ 4) * (p * r ^ b.val)) *
              (p * r ^ (a.val + 1) * (p * r ^ 0) * (p * r ^ 1) * (p * r ^ (b.val + 2)))
          = p ^ 8 * r ^ 5 * (r ^ a.val * r ^ (a.val + 1)) * (r ^ b.val * r ^ (b.val + 2)) := by ring
        _ = p ^ 8 * r ^ 5 * ((r ^ 2) ^ a.val * r) * ((r ^ 2) ^ b.val * r ^ 2) := by rw [ha2, hb2]
        _ = p ^ 8 * r ^ 8 * (r ^ 2) ^ a.val * (r ^ 2) ^ b.val := by ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hgeom_r2 (B - 1), hgeom_r2 (B - 2)]
    field_simp [hp0.ne', h2p_pos.ne']
  have hS1b : ∑ w₁ : Block, ∑ w₂ : Block, (if F1b w₁ w₂ then wordProbP p w₁ * wordProbP p w₂ else 0) =
      p ^ 6 * r ^ 8 * (1 - (r ^ 2) ^ (B - 1)) * (1 - (r ^ 2) ^ (B - 2)) / (2 - p) ^ 2 := by
    rw [Finset.sum_comm]
    have hrew : ∀ w₁ w₂ : Block, (if F1b w₂ w₁ then wordProbP p w₂ * wordProbP p w₁ else 0) =
        (if F1a w₁ w₂ then wordProbP p w₁ * wordProbP p w₂ else 0) := fun w₁ w₂ => by
      dsimp only [F1b]; rw [mul_comm]
    simp_rw [hrew]; exact hS1a
  -- 3. Family 2a sum (and F2b = F2a by symmetry):
  have hF2a_inj : Function.Injective (fun ab : Fin (B - 2) × Fin (B - 2) => (fam2A hB ab.1 ab.2, fam2B hB ab.1 ab.2)) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h1 := congrArg (fun pr : Block × Block => (pr.1 0).val) h
    have h2 := congrArg (fun pr : Block × Block => (pr.1 3).val) h
    simp only [fam2A] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hS2a : ∑ w₁ : Block, ∑ w₂ : Block, (if F2a w₁ w₂ then wordProbP p w₁ * wordProbP p w₂ else 0) =
      p ^ 6 * r ^ 12 * (1 - (r ^ 2) ^ (B - 2)) ^ 2 / (2 - p) ^ 2 := by
    rw [← Fintype.sum_prod_type (fun pr : Block × Block =>
      if F2a pr.1 pr.2 then wordProbP p pr.1 * wordProbP p pr.2 else 0)]
    have hfilt : ∑ pr : Block × Block, (if F2a pr.1 pr.2 then wordProbP p pr.1 * wordProbP p pr.2 else 0) =
        ∑ ab : Fin (B - 2) × Fin (B - 2), wordProbP p (fam2A hB ab.1 ab.2) * wordProbP p (fam2B hB ab.1 ab.2) := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_bij (fun (ab : Fin (B - 2) × Fin (B - 2)) _ => (fam2A hB ab.1 ab.2, fam2B hB ab.1 ab.2))
        ?_ ?_ ?_ ?_).symm
      · intro ab _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨ab.1, ab.2, rfl, rfl⟩
      · intro ab₁ _ ab₂ _ h; exact hF2a_inj h
      · intro pr hpr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpr
        rcases hpr with ⟨a, b, h1, h2⟩
        exact ⟨(a, b), Finset.mem_univ _, Prod.ext h1.symm h2.symm⟩
      · intro _ _; rfl
    rw [hfilt, Fintype.sum_prod_type]
    have hterm : ∀ (a : Fin (B - 2)) (b : Fin (B - 2)),
        wordProbP p (fam2A hB a b) * wordProbP p (fam2B hB a b) =
          p ^ 8 * r ^ 12 * (r ^ 2) ^ a.val * (r ^ 2) ^ b.val := by
      intro a b
      unfold wordProbP
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      simp only [fam2A, fam2B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change (p * r ^ a.val * (p * r ^ 0) * (p * r ^ 6) * (p * r ^ b.val)) *
          (p * r ^ (a.val + 2) * (p * r ^ 1) * (p * r ^ 1) * (p * r ^ (b.val + 2))) = _
      have ha2 : r ^ a.val * r ^ (a.val + 2) = (r ^ 2) ^ a.val * r ^ 2 := by
        rw [pow_add, ← pow_mul, mul_comm 2 a.val, pow_mul, sq]; ring
      have hb2 : r ^ b.val * r ^ (b.val + 2) = (r ^ 2) ^ b.val * r ^ 2 := by
        rw [pow_add, ← pow_mul, mul_comm 2 b.val, pow_mul, sq]; ring
      calc (p * r ^ a.val * (p * r ^ 0) * (p * r ^ 6) * (p * r ^ b.val)) *
              (p * r ^ (a.val + 2) * (p * r ^ 1) * (p * r ^ 1) * (p * r ^ (b.val + 2)))
          = p ^ 8 * r ^ 8 * (r ^ a.val * r ^ (a.val + 2)) * (r ^ b.val * r ^ (b.val + 2)) := by ring
        _ = p ^ 8 * r ^ 8 * ((r ^ 2) ^ a.val * r ^ 2) * ((r ^ 2) ^ b.val * r ^ 2) := by rw [ha2, hb2]
        _ = p ^ 8 * r ^ 12 * (r ^ 2) ^ a.val * (r ^ 2) ^ b.val := by ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hgeom_r2 (B - 2)]
    field_simp [hp0.ne', h2p_pos.ne']
  have hS2b : ∑ w₁ : Block, ∑ w₂ : Block, (if F2b w₁ w₂ then wordProbP p w₁ * wordProbP p w₂ else 0) =
      p ^ 6 * r ^ 12 * (1 - (r ^ 2) ^ (B - 2)) ^ 2 / (2 - p) ^ 2 := by
    rw [Finset.sum_comm]
    have hrew : ∀ w₁ w₂ : Block, (if F2b w₂ w₁ then wordProbP p w₂ * wordProbP p w₁ else 0) =
        (if F2a w₁ w₂ then wordProbP p w₁ * wordProbP p w₂ else 0) := fun w₁ w₂ => by
      dsimp only [F2b]; rw [mul_comm]
    simp_rw [hrew]; exact hS2a
  rw [hS0, hS1a, hS1b, hS2a, hS2b]
  unfold apCriticalityLambda
  dsimp only [r]
  push_cast
  field_simp [h2p_pos.ne']
  ring

/-- **EXACT `p`-PARAMETRIC `L = 4` SHIFTED `V ≥ 0` EXPONENTIAL LOWER BOUND (`∀ p ∈ (0, 1), ∀ q`)**:
Using Stage 486's exact Family 1 + Family 2 `L = 4` classification:
`(Λ(3, p)^4 + 162 · p^6 · ((1 - p)^8 + (1 - p)^12) / (2 - p)^2)^q ≤ 3^{4q} ∑_z (μ̃_{4q}^{(p)}(z))^2`
`= ∑_ξ ‖dft3 (4q) (μ̃_{4q}^{(p)}) ξ‖^2`! -/
theorem shiftedSyrMeasureP_l2_and_fourier_family_lower_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (q : ℕ) :
    (apCriticalityLambda 3 p ^ 4 +
        162 * p ^ 6 * ((1 - p) ^ 8 + (1 - p) ^ 12) / (2 - p) ^ 2) ^ q ≤
      ((3 ^ (4 * q) : ℕ) : ℝ) *
        ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasureP p (4 * q) z) ^ 2 ∧
    ((3 ^ (4 * q) : ℕ) : ℝ) *
        ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasureP p (4 * q) z) ^ 2 =
      ∑ ξ : ZMod (3 ^ (4 * q)),
        ‖dft3 (4 * q) (fun z => (shiftedSyrMeasureP p (4 * q) z : ℂ)) ξ‖ ^ 2 := by
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hr2_lt1 : (1 - p) ^ 2 < 1 := by nlinarith
  have hr2_pos : 0 < (1 - p) ^ 2 := sq_pos_of_pos h1p0
  have hplanch :
      ((3 ^ (4 * q) : ℕ) : ℝ) *
        ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasureP p (4 * q) z) ^ 2 =
      ∑ ξ : ZMod (3 ^ (4 * q)),
        ‖dft3 (4 * q) (fun z => (shiftedSyrMeasureP p (4 * q) z : ℂ)) ξ‖ ^ 2 := by
    have hP := (dft3_plancherel (4 * q) (fun z => (shiftedSyrMeasureP p (4 * q) z : ℂ))).symm
    refine Eq.trans ?_ hP
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, hplanch⟩
  have htrunc : ∀ B : ℕ, 7 ≤ B →
      ((apCriticalityLambda 3 p * (1 - ((1 - p) ^ 2) ^ B)) ^ 4 +
        162 * p ^ 6 * (1 - p) ^ 8 * (1 - ((1 - p) ^ 2) ^ (B - 1)) * (1 - ((1 - p) ^ 2) ^ (B - 2)) / (2 - p) ^ 2 +
        162 * p ^ 6 * (1 - p) ^ 12 * (1 - ((1 - p) ^ 2) ^ (B - 2)) ^ 2 / (2 - p) ^ 2) ^ q ≤
      ((3 ^ (4 * q) : ℕ) : ℝ) *
        ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasureP p (4 * q) z) ^ 2 := by
    intro B hB
    open Classical in
    have hcoll_le :
        ∑ w₁ : Fin (4 * q) → Fin B, ∑ w₂ : Fin (4 * q) → Fin B,
          (if syrWordZMod (4 * q) (wordToList w₁) = syrWordZMod (4 * q) (wordToList w₂) then
            wordProbP p w₁ * wordProbP p w₂ else 0) ≤
        ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasureP p (4 * q) z) ^ 2 := by
      have hsq : ∀ z : ZMod (3 ^ (4 * q)),
          (∑ w ∈ (Finset.univ : Finset (Fin (4 * q) → Fin B)).filter
              (fun w => syrWordZMod (4 * q) (wordToList w) = z), wordProbP p w) ^ 2 ≤
          (shiftedSyrMeasureP p (4 * q) z) ^ 2 := by
        intro z
        have hge := shiftedSyrMeasureP_ge_wordProbP_sum hp0 hp1 (4 * q) B z
        have hnn : 0 ≤ ∑ w ∈ (Finset.univ : Finset (Fin (4 * q) → Fin B)).filter
            (fun w => syrWordZMod (4 * q) (wordToList w) = z), wordProbP p w :=
          Finset.sum_nonneg fun w _ => Finset.prod_nonneg fun i _ =>
            mul_nonneg hp0.le (pow_nonneg h1p0.le _)
        nlinarith
      have hfib :
          ∑ z : ZMod (3 ^ (4 * q)),
            (∑ w ∈ (Finset.univ : Finset (Fin (4 * q) → Fin B)).filter
                (fun w => syrWordZMod (4 * q) (wordToList w) = z), wordProbP p w) ^ 2 =
          ∑ w₁ : Fin (4 * q) → Fin B, ∑ w₂ : Fin (4 * q) → Fin B,
            (if syrWordZMod (4 * q) (wordToList w₁) = syrWordZMod (4 * q) (wordToList w₂) then
              wordProbP p w₁ * wordProbP p w₂ else 0) := by
        have h1 : ∀ z : ZMod (3 ^ (4 * q)),
            (∑ w ∈ (Finset.univ : Finset (Fin (4 * q) → Fin B)).filter
                (fun w => syrWordZMod (4 * q) (wordToList w) = z), wordProbP p w) ^ 2 =
            ∑ w₁ : Fin (4 * q) → Fin B, ∑ w₂ : Fin (4 * q) → Fin B,
              (if syrWordZMod (4 * q) (wordToList w₁) = z ∧ syrWordZMod (4 * q) (wordToList w₂) = z
                then wordProbP p w₁ * wordProbP p w₂ else 0) := by
          intro z
          rw [sq, Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          by_cases h1' : syrWordZMod (4 * q) (wordToList w₁) = z <;>
            by_cases h2' : syrWordZMod (4 * q) (wordToList w₂) = z <;>
            simp [h1', h2']
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        rw [Finset.sum_eq_single (syrWordZMod (4 * q) (wordToList w₁))]
        · by_cases h : syrWordZMod (4 * q) (wordToList w₁) = syrWordZMod (4 * q) (wordToList w₂)
          · simp [h]
          · have h' : syrWordZMod (4 * q) (wordToList w₂) ≠ syrWordZMod (4 * q) (wordToList w₁) :=
              Ne.symm h
            simp [h, h']
        · intro z _ hz
          have : ¬ (syrWordZMod (4 * q) (wordToList w₁) = z ∧ syrWordZMod (4 * q) (wordToList w₂) = z) :=
            fun h => hz h.1.symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hfib]
      exact Finset.sum_le_sum fun z _ => hsq z
    let Block := Fin 4 → Fin B
    let Pcoll : Block → Block → Prop :=
      fun b₁ b₂ => ∀ x : ℚ, affineCompose (wordToList b₁) x = affineCompose (wordToList b₂) x
    let eBlock : (Fin q → Block) ≃ (Fin (4 * q) → Fin B) :=
      { toFun := fun W idx =>
          W ⟨idx.val / 4, Nat.div_lt_of_lt_mul (by have := idx.isLt; omega)⟩
            ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩
        invFun := fun w i j =>
          w ⟨4 * i.val + j.val, by have hi := i.isLt; have hj := j.isLt; omega⟩
        left_inv := fun W => by
          funext i j
          have hj := j.isLt
          have hdiv : (4 * i.val + j.val) / 4 = i.val := by omega
          have hmod : (4 * i.val + j.val) % 4 = j.val := by omega
          simp [hdiv, hmod]
        right_inv := fun w => by
          funext idx
          have hrec : 4 * (idx.val / 4) + idx.val % 4 = idx.val := Nat.div_add_mod idx.val 4
          simp [hrec] }
    have hlist_blocks : ∀ (k : ℕ) (W : Fin k → Block),
        wordToList (fun idx : Fin (4 * k) =>
          W ⟨idx.val / 4, Nat.div_lt_of_lt_mul (by have := idx.isLt; omega)⟩
            ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩) =
        (List.ofFn fun i : Fin k => wordToList (W i)).flatten := by
      intro k
      induction k with
      | zero => intro W; simp [wordToList]
      | succ k ih =>
          intro W
          have hsplit_fl :
              (List.ofFn fun i : Fin (k + 1) => wordToList (W i)).flatten =
                (List.ofFn fun i : Fin k => wordToList (W i.castSucc)).flatten ++
                  wordToList (W (Fin.last k)) := by
            simp only [List.ofFn_succ', List.concat_eq_append, List.flatten_append,
              List.flatten_singleton]
          rw [hsplit_fl, ← ih (fun i => W i.castSucc)]
          refine List.ext_getElem (by simp [wordToList]) fun idx h1 h2 => ?_
          simp only [wordToList] at h1 h2 ⊢
          rw [List.getElem_ofFn]
          by_cases hlt : idx < 4 * k
          · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]; rfl
          · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
            have hdiv : idx / 4 = k := by simp only [List.length_ofFn] at h1; omega
            have hmod : idx % 4 = idx - 4 * k := by simp only [List.length_ofFn] at h1; omega
            simp [hdiv, hmod, Fin.last]
    have hcomp_coll : ∀ (k : ℕ) (W₁ W₂ : Fin k → Block),
        (∀ i : Fin k, Pcoll (W₁ i) (W₂ i)) →
        ∀ x : ℚ,
          affineCompose (List.ofFn fun i : Fin k => wordToList (W₁ i)).flatten x =
            affineCompose (List.ofFn fun i : Fin k => wordToList (W₂ i)).flatten x := by
      intro k
      induction k with
      | zero => intro _ _ _ x; simp
      | succ k ih =>
          intro W₁ W₂ hgood x
          simp only [List.ofFn_succ', List.concat_eq_append, List.flatten_append,
            List.flatten_singleton]
          rw [affineCompose_append, affineCompose_append,
            ih (fun i => W₁ i.castSucc) (fun i => W₂ i.castSucc) (fun i => hgood i.castSucc) x]
          exact hgood (Fin.last k) _
    have hprob_blocks : ∀ W : Fin q → Block, wordProbP p (eBlock W) = ∏ i : Fin q, wordProbP p (W i) := by
      intro W
      unfold wordProbP
      let eFin : Fin q × Fin 4 ≃ Fin (4 * q) :=
        { toFun := fun pr => ⟨4 * pr.1.val + pr.2.val, by have := pr.1.isLt; have := pr.2.isLt; omega⟩
          invFun := fun idx =>
            (⟨idx.val / 4, Nat.div_lt_of_lt_mul (by have := idx.isLt; omega)⟩,
              ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩)
          left_inv := fun ⟨i, j⟩ => by
            have hj := j.isLt
            apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
          right_inv := fun idx => by
            apply Fin.ext; dsimp only; exact Nat.div_add_mod idx.val 4 }
      rw [← Fintype.prod_equiv eFin _ _ (fun _ => rfl), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      dsimp only [eBlock, eFin, Equiv.coe_fn_mk]
      have hj := j.isLt
      have hdiv : (4 * i.val + j.val) / 4 = i.val := by omega
      have hmod : (4 * i.val + j.val) % 4 = j.val := by omega
      simp [hdiv, hmod]
    have hprod_eq :
        (∑ b₁ : Block, ∑ b₂ : Block, (if Pcoll b₁ b₂ then wordProbP p b₁ * wordProbP p b₂ else 0)) ^ q =
          ∑ W₁ : Fin q → Block, ∑ W₂ : Fin q → Block,
            (if ∀ i : Fin q, Pcoll (W₁ i) (W₂ i) then wordProbP p (eBlock W₁) * wordProbP p (eBlock W₂) else 0) := by
      have hpair_prod :
          (∑ b₁ : Block, ∑ b₂ : Block, (if Pcoll b₁ b₂ then wordProbP p b₁ * wordProbP p b₂ else 0)) ^ q =
            ∑ P : Fin q → Block × Block,
              ∏ i : Fin q, (if Pcoll (P i).1 (P i).2 then wordProbP p (P i).1 * wordProbP p (P i).2 else 0) := by
        have h1 :
            ∑ b₁ : Block, ∑ b₂ : Block, (if Pcoll b₁ b₂ then wordProbP p b₁ * wordProbP p b₂ else 0) =
              ∑ pr : Block × Block, (if Pcoll pr.1 pr.2 then wordProbP p pr.1 * wordProbP p pr.2 else 0) :=
          (Fintype.sum_prod_type (fun pr : Block × Block =>
            if Pcoll pr.1 pr.2 then wordProbP p pr.1 * wordProbP p pr.2 else 0)).symm
        rw [h1]
        have h2 := Fintype.prod_sum
          (fun (_ : Fin q) (pr : Block × Block) =>
            if Pcoll pr.1 pr.2 then wordProbP p pr.1 * wordProbP p pr.2 else 0)
        simpa [Finset.prod_const] using h2
      rw [hpair_prod]
      let ePair : (Fin q → Block) × (Fin q → Block) ≃ (Fin q → Block × Block) :=
        { toFun := fun W i => (W.1 i, W.2 i)
          invFun := fun P => (fun i => (P i).1, fun i => (P i).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_equiv ePair _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun W₁ _ => Finset.sum_congr rfl fun W₂ _ => ?_
      dsimp only [ePair, Equiv.coe_fn_mk]
      by_cases hall : ∀ i : Fin q, Pcoll (W₁ i) (W₂ i)
      · split_ifs
        rw [hprob_blocks, hprob_blocks, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by
          have hi := hall i; split_ifs; rfl
      · split_ifs
        obtain ⟨i₀, hi₀⟩ := Classical.not_forall.mp hall
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    have hzmod_of_rat : ∀ {l₁ l₂ : List ℕ}, syrWordRat l₁ = syrWordRat l₂ →
        syrWordZMod (4 * q) l₁ = syrWordZMod (4 * q) l₂ := by
      intro l₁ l₂ heq
      rw [syrWordRat_eq_num_div_pow, syrWordRat_eq_num_div_pow] at heq
      have h2₁ : (2 : ℚ) ^ l₁.sum ≠ 0 := by positivity
      have h2₂ : (2 : ℚ) ^ l₂.sum ≠ 0 := by positivity
      have hcrossN : syrWordNum l₁ * 2 ^ l₂.sum = syrWordNum l₂ * 2 ^ l₁.sum := by
        exact_mod_cast (div_eq_div_iff h2₁ h2₂).mp heq
      have hcrossZ : ((syrWordNum l₁ * 2 ^ l₂.sum : ℕ) : ZMod (3 ^ (4 * q))) =
          ((syrWordNum l₂ * 2 ^ l₁.sum : ℕ) : ZMod (3 ^ (4 * q))) := by rw [hcrossN]
      push_cast at hcrossZ
      unfold syrWordZMod
      have hinv : ∀ k : ℕ, (2 : ZMod (3 ^ (4 * q))) ^ k * (inv2ModThreePow (4 * q)) ^ k = 1 := fun k => by
        rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
      calc (syrWordNum l₁ : ZMod (3 ^ (4 * q))) * inv2ModThreePow (4 * q) ^ l₁.sum
          = (syrWordNum l₁ : ZMod (3 ^ (4 * q))) * inv2ModThreePow (4 * q) ^ l₁.sum *
              ((2 : ZMod (3 ^ (4 * q))) ^ l₂.sum * inv2ModThreePow (4 * q) ^ l₂.sum) := by
              rw [hinv l₂.sum, mul_one]
        _ = ((syrWordNum l₁ : ZMod (3 ^ (4 * q))) * (2 : ZMod (3 ^ (4 * q))) ^ l₂.sum) *
              (inv2ModThreePow (4 * q) ^ l₁.sum * inv2ModThreePow (4 * q) ^ l₂.sum) := by ring
        _ = ((syrWordNum l₂ : ZMod (3 ^ (4 * q))) * (2 : ZMod (3 ^ (4 * q))) ^ l₁.sum) *
              (inv2ModThreePow (4 * q) ^ l₁.sum * inv2ModThreePow (4 * q) ^ l₂.sum) := by rw [hcrossZ]
        _ = (syrWordNum l₂ : ZMod (3 ^ (4 * q))) * inv2ModThreePow (4 * q) ^ l₂.sum *
              ((2 : ZMod (3 ^ (4 * q))) ^ l₁.sum * inv2ModThreePow (4 * q) ^ l₁.sum) := by ring
        _ = (syrWordNum l₂ : ZMod (3 ^ (4 * q))) * inv2ModThreePow (4 * q) ^ l₂.sum := by
              rw [hinv l₁.sum, mul_one]
    have hgood_le_coll :
        (∑ b₁ : Block, ∑ b₂ : Block, (if Pcoll b₁ b₂ then wordProbP p b₁ * wordProbP p b₂ else 0)) ^ q ≤
          ∑ w₁ : Fin (4 * q) → Fin B, ∑ w₂ : Fin (4 * q) → Fin B,
            (if syrWordZMod (4 * q) (wordToList w₁) = syrWordZMod (4 * q) (wordToList w₂) then
              wordProbP p w₁ * wordProbP p w₂ else 0) := by
      rw [hprod_eq, ← Fintype.sum_equiv eBlock _ _ (fun _ => rfl)]
      refine Finset.sum_le_sum fun W₁ _ => ?_
      rw [← Fintype.sum_equiv eBlock _ _ (fun _ => rfl)]
      refine Finset.sum_le_sum fun W₂ _ => ?_
      by_cases hall : ∀ i : Fin q, Pcoll (W₁ i) (W₂ i)
      · have hrat_eq : syrWordRat (wordToList (eBlock W₁)) = syrWordRat (wordToList (eBlock W₂)) := by
          have h1 := affineCompose_eq (wordToList (eBlock W₁)) 0
          have h2 := affineCompose_eq (wordToList (eBlock W₂)) 0
          simp only [mul_zero, zero_div, zero_add] at h1 h2
          rw [← h1, ← h2]
          dsimp only [eBlock, Equiv.coe_fn_mk]
          rw [hlist_blocks q W₁, hlist_blocks q W₂]
          exact hcomp_coll q W₁ W₂ hall 0
        have hz_eq := hzmod_of_rat hrat_eq
        split_ifs
        exact le_rfl
      · split_ifs
        · exact mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg hp0.le (pow_nonneg h1p0.le _))
            (Finset.prod_nonneg fun _ _ => mul_nonneg hp0.le (pow_nonneg h1p0.le _))
        · exact le_rfl
    have hmul := mul_le_mul_of_nonneg_left (le_trans hgood_le_coll hcoll_le)
      (by positivity : (0 : ℝ) ≤ ((3 ^ (4 * q) : ℕ) : ℝ))
    have halg :
        ((3 ^ (4 * q) : ℕ) : ℝ) *
          (∑ b₁ : Block, ∑ b₂ : Block, (if Pcoll b₁ b₂ then wordProbP p b₁ * wordProbP p b₂ else 0)) ^ q =
        (((3 ^ 4 : ℕ) : ℝ) *
          ∑ b₁ : Block, ∑ b₂ : Block, (if Pcoll b₁ b₂ then wordProbP p b₁ * wordProbP p b₂ else 0)) ^ q := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul, ← mul_pow]; norm_num
    rw [halg, shifted_v_ge_zero_rational_collision_four_exact_p hp0 hp1 hB] at hmul
    exact hmul
  -- Send B → ∞!
  have hpow0 : Tendsto (fun B : ℕ => ((1 - p) ^ 2) ^ B) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr2_pos.le hr2_lt1
  have hpow1 := hpow0.comp (tendsto_sub_atTop_nat 1)
  have hpow2 := hpow0.comp (tendsto_sub_atTop_nat 2)
  have hbase_t :
      Tendsto
        (fun B : ℕ =>
          (apCriticalityLambda 3 p * (1 - ((1 - p) ^ 2) ^ B)) ^ 4 +
          162 * p ^ 6 * (1 - p) ^ 8 * (1 - ((1 - p) ^ 2) ^ (B - 1)) * (1 - ((1 - p) ^ 2) ^ (B - 2)) / (2 - p) ^ 2 +
          162 * p ^ 6 * (1 - p) ^ 12 * (1 - ((1 - p) ^ 2) ^ (B - 2)) ^ 2 / (2 - p) ^ 2)
        atTop
        (nhds (apCriticalityLambda 3 p ^ 4 +
          162 * p ^ 6 * ((1 - p) ^ 8 + (1 - p) ^ 12) / (2 - p) ^ 2)) := by
    have ht1 : Tendsto (fun B : ℕ => (apCriticalityLambda 3 p * (1 - ((1 - p) ^ 2) ^ B)) ^ 4)
        atTop (nhds ((apCriticalityLambda 3 p * (1 - 0)) ^ 4)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0).const_mul _).pow 4
    have ht2 : Tendsto (fun B : ℕ =>
          162 * p ^ 6 * (1 - p) ^ 8 * (1 - ((1 - p) ^ 2) ^ (B - 1)) * (1 - ((1 - p) ^ 2) ^ (B - 2)) / (2 - p) ^ 2)
        atTop (nhds (162 * p ^ 6 * (1 - p) ^ 8 * (1 - 0) * (1 - 0) / (2 - p) ^ 2)) :=
      (((((tendsto_const_nhds (x := (1 : ℝ))).sub hpow1).const_mul (162 * p ^ 6 * (1 - p) ^ 8)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow2)).div_const ((2 - p) ^ 2))
    have ht3 : Tendsto (fun B : ℕ =>
          162 * p ^ 6 * (1 - p) ^ 12 * (1 - ((1 - p) ^ 2) ^ (B - 2)) ^ 2 / (2 - p) ^ 2)
        atTop (nhds (162 * p ^ 6 * (1 - p) ^ 12 * (1 - 0) ^ 2 / (2 - p) ^ 2)) :=
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hpow2).pow 2).const_mul (162 * p ^ 6 * (1 - p) ^ 12)).div_const
        ((2 - p) ^ 2)
    have hsum := (ht1.add ht2).add ht3
    have hlim : (apCriticalityLambda 3 p * (1 - 0)) ^ 4 +
        162 * p ^ 6 * (1 - p) ^ 8 * (1 - 0) * (1 - 0) / (2 - p) ^ 2 +
        162 * p ^ 6 * (1 - p) ^ 12 * (1 - 0) ^ 2 / (2 - p) ^ 2 =
        apCriticalityLambda 3 p ^ 4 +
        162 * p ^ 6 * ((1 - p) ^ 8 + (1 - p) ^ 12) / (2 - p) ^ 2 := by ring
    rw [hlim] at hsum
    exact hsum
  exact le_of_tendsto (hbase_t.pow q) (Filter.eventually_atTop.mpr ⟨7, htrunc⟩)

/-- **SUBCRITICAL SHIFTED `V ≥ 0` BLOWUP SHOCKWAVE AT `p = 9993 / 20000 < 1 / 2` (`[IR1C]`)**:
At the strictly subcritical rational parameter `p = 9993 / 20000 < 1 / 2`:
1. `0 < p ∧ p < 1 / 2` and `Λ(3, p) = 29,979 / 30,007 < 1`,
2. EVERY 2-step Gram trace contracts strictly (`twoStepGramTraceP p n k / (2 · 3^n) < Λ(3, p)^2 < 1`),
3. **YET** the shifted `V ≥ 0` Syracuse measure STILL blows up EXPONENTIALLY in BOTH `L^2` and
   Fourier `L^2` (`3^{4q} ∑_z (μ̃_{4q}^{(p)}(z))^2 = ∑_ξ ‖dft3 (4q) μ̃_{4q}^{(p)} ξ‖^2 → +∞`)! -/
theorem subcritical_shifted_v_ge_zero_exponential_blowup :
    let p : ℝ := 9993 / 20000
    (0 < p ∧ p < 1 / 2) ∧
    (apCriticalityLambda 3 p < 1) ∧
    (∀ n k, twoStepGramTraceP p n k / ((2 * 3 ^ n : ℕ) : ℝ) < apCriticalityLambda 3 p ^ 2 ∧
      apCriticalityLambda 3 p ^ 2 < 1) ∧
    (1 < apCriticalityLambda 3 p ^ 4 +
      162 * p ^ 6 * ((1 - p) ^ 8 + (1 - p) ^ 12) / (2 - p) ^ 2) ∧
    Tendsto (fun q : ℕ =>
      ((3 ^ (4 * q) : ℕ) : ℝ) *
        ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasureP p (4 * q) z) ^ 2) atTop atTop := by
  intro p
  have hp0 : 0 < p := by norm_num [p]
  have hp_half : p < 1 / 2 := by norm_num [p]
  have hp1 : p < 1 := by norm_num [p]
  have hlam : apCriticalityLambda 3 p < 1 := by
    unfold apCriticalityLambda; norm_num [p]
  have hbase : 1 < apCriticalityLambda 3 p ^ 4 +
      162 * p ^ 6 * ((1 - p) ^ 8 + (1 - p) ^ 12) / (2 - p) ^ 2 := by
    unfold apCriticalityLambda; norm_num [p]
  refine ⟨⟨hp0, hp_half⟩, hlam, fun n k => ?_, hbase, ?_⟩
  · have hsub := twoStepGramTraceP_subcritical_contraction hp0 hp_half
    exact ⟨hsub.2.1 n k, hsub.1⟩
  · exact tendsto_atTop_mono
      (fun q => (shiftedSyrMeasureP_l2_and_fourier_family_lower_bound hp0 hp1 q).1)
      (tendsto_pow_atTop_atTop_of_one_lt hbase)

/-- General-`a` Syracuse affine step `x ↦ (a x + 1) / 2^v` on `ℚ`. -/
def affineStepA (a v : ℕ) (x : ℚ) : ℚ :=
  ((a : ℚ) * x + 1) / (2 : ℚ) ^ v

/-- General-`a` iterated Syracuse affine map along a valuation word `l : List ℕ`. -/
def affineComposeA (a : ℕ) : List ℕ → ℚ → ℚ
  | [], x => x
  | v :: rest, x => affineComposeA a rest (affineStepA a v x)

/-- **GENERAL-`a` MERSENNE & RAMANUJAN-NAGELL `L = 4` SHIFTED COLLISION LAW (`[IR1C]`)**:
1. For EVERY Mersenne multiplier `a = 2^t - 1` (`t ≥ 2`), the two distinct `L = 4` words
   `[0, 0, 2 * t, 0] ≠ [1, 0, t - 1, t]` induce the **IDENTICAL** affine map on ALL of `ℚ`!
   (At `t = 2, a = 3`, this recovers the exact Collatz Family 1 base collision `[0, 0, 4, 0] ↔ [1, 0, 1, 2]`!)
2. For the Ramanujan-Nagell multiplier `a = 5`, `[0, 0, 5, 0] ≠ [1, 0, 0, 4]` induce the
   **IDENTICAL** affine map on ALL of `ℚ`! -/
theorem general_a_mersenne_and_five_len_four_collisions :
    (∀ t : ℕ, 2 ≤ t →
      ([0, 0, 2 * t, 0] : List ℕ) ≠ [1, 0, t - 1, t] ∧
      ∀ x : ℚ, affineComposeA (2 ^ t - 1) [0, 0, 2 * t, 0] x =
        affineComposeA (2 ^ t - 1) [1, 0, t - 1, t] x) ∧
    (([0, 0, 5, 0] : List ℕ) ≠ [1, 0, 0, 4] ∧
      ∀ x : ℚ, affineComposeA 5 [0, 0, 5, 0] x = affineComposeA 5 [1, 0, 0, 4] x) := by
  refine ⟨fun t ht => ⟨fun h => by injection h with h0 _; omega, fun x => ?_⟩, ⟨by decide, fun x => ?_⟩⟩
  · simp only [affineComposeA, affineStepA, pow_zero, div_one, pow_one]
    have ha_cast : ((2 ^ t - 1 : ℕ) : ℚ) = (2 : ℚ) ^ t - 1 := by
      have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
      rw [Nat.cast_sub h1]; push_cast; rfl
    rw [ha_cast]
    have h2t_ne : (2 : ℚ) ^ t ≠ 0 := by positivity
    have h2tm1_ne : (2 : ℚ) ^ (t - 1) ≠ 0 := by positivity
    have h22t_ne : (2 : ℚ) ^ (2 * t) ≠ 0 := by positivity
    have hpow2 : (2 : ℚ) ^ (2 * t) = (2 : ℚ) ^ t * (2 : ℚ) ^ t := by
      rw [← pow_add]; congr 1; omega
    have hpow1 : (2 : ℚ) ^ t = 2 * (2 : ℚ) ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    field_simp [h2t_ne, h2tm1_ne, h22t_ne]
    rw [hpow2, hpow1]
    ring
  · simp only [affineComposeA, affineStepA]
    norm_num; ring

-- ============================================================================
-- §5. MASTER CAPSTONE (PHASE 25 PILLAR 1 WAVE 2)
-- ============================================================================

/-- **Phase 25 Pillar 1 Wave 2 Master Theorem**:
Bundles ALL four pure Wall-1 theorems into a single unconditional capstone:
1. Exact `1 : 4` Mod-`3` `L^2` Energy Law (`[IR1D]` / `[IT1C]`) + Exact `q = 2` `L^q` Sharpness &
   Unconditional Non-`L^q` Exponential Blowup of Tao's `syrDensMoment n q → +∞` for EVERY `q > 2`
   + Exact `p_∞^* = 1 / 3` `L^∞` threshold (`[IS1C]`),
2. Weighted `1`-Step Diagonal Fourier Barrier at `p = 1 / 2` (`[IR1B]`),
3. **THE ALL-`d` OPERATOR-NORM ILLUSION THEOREM** (`[IR1B]`): for EVERY `p ∈ (0, 1)`, `d ≥ 1`, `ε > 0`,
   `‖A_{n+d-1}^{(p)} ⋯ A_n^{(p)}‖_2^2 ≥ 3/2 + 3p^2/(2(2-p)^2) - ε` (and strictly `> 3/2 > 1`) for all large `n`,
4. **SUBCRITICAL SHIFTED `V ≥ 0` BLOWUP SHOCKWAVE** at `p = 9993 / 20000 < 1 / 2` (despite `Λ < 1`
   and 2-step Gram trace contraction `< Λ^2 < 1`!) + General-`a` Mersenne & Ramanujan-Nagell `L = 4`
   collision law (`[IR1C]`). -/
theorem wall_one_all_d_illusion_subcritical_blowup_and_exact_lq_sharpness_master :
    (∀ m : ℕ,
      (∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun y => y.val % 3 = 2),
          (syrMeasure (m + 1) y) ^ 2 =
        4 * ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => x.val % 3 = 1),
          (syrMeasure (m + 1) x) ^ 2) ∧
      (∀ z : ZMod (3 ^ (m + 1)), z.val % 3 = 0 → syrMeasure (m + 1) z = 0)) ∧
    ((∀ q : ℝ, 2 < q →
      1 < (3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1) ∧
      (∀ n : ℕ,
        (3 / ((2 : ℝ) ^ q + 1)) * ((3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1)) ^ (n + 1) ≤
          syrDensMoment n q) ∧
      Tendsto (fun n : ℕ => syrDensMoment n q) atTop atTop) ∧
      (∀ n : ℕ, (1 / 3 : ℝ) * (9 / 7 : ℝ) ^ (n + 1) ≤ syrDensMoment n 3)) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 →
      (∀ m : ℕ, (3 * p) ^ m ≤ ((3 ^ m : ℕ) : ℝ) * syrMeasureP p m (-1)) ∧
      (1 / 3 < p → Tendsto (fun m : ℕ => ((3 ^ m : ℕ) : ℝ) * syrMeasureP p m (-1)) atTop atTop)) ∧
    (∀ {c C : ℝ}, 0 < c → ∀ (w : (n : ℕ) → ZMod (2 * 3 ^ n) → ℂ),
      (∀ n k, c ≤ ‖w n k‖ ∧ ‖w n k‖ ≤ C) →
      ¬ (∀ (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ),
        ∑ t : ZMod (2 * 3 ^ (n + 1)),
            ‖fourierDiagOp (2 * 3 ^ (n + 1)) (w (n + 1)) (shellOp n f) t‖ ^ 2 ≤
          ∑ t : ZMod (2 * 3 ^ n),
            ‖fourierDiagOp (2 * 3 ^ n) (w n) f t‖ ^ 2)) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ {d : ℕ}, 1 ≤ d →
      (∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, ∀ n ≥ N₀,
          ∃ f : ZMod (2 * 3 ^ n) → ℂ,
            0 < (∑ t : ZMod (2 * 3 ^ n), ‖f t‖ ^ 2) ∧
            (3 / 2 + 3 * p ^ 2 / (2 * (2 - p) ^ 2) - ε) * (∑ t : ZMod (2 * 3 ^ n), ‖f t‖ ^ 2) ≤
              ∑ t : ZMod (2 * 3 ^ (n + d)), ‖shellOpPIter p n d f t‖ ^ 2) ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∃ f : ZMod (2 * 3 ^ n) → ℂ,
          0 < (∑ t : ZMod (2 * 3 ^ n), ‖f t‖ ^ 2) ∧
          (3 / 2 : ℝ) * (∑ t : ZMod (2 * 3 ^ n), ‖f t‖ ^ 2) <
            ∑ t : ZMod (2 * 3 ^ (n + d)), ‖shellOpPIter p n d f t‖ ^ 2)) ∧
    (let p : ℝ := 9993 / 20000;
      (0 < p ∧ p < 1 / 2) ∧
      (apCriticalityLambda 3 p < 1) ∧
      (∀ n k, twoStepGramTraceP p n k / ((2 * 3 ^ n : ℕ) : ℝ) < apCriticalityLambda 3 p ^ 2 ∧
        apCriticalityLambda 3 p ^ 2 < 1) ∧
      (1 < apCriticalityLambda 3 p ^ 4 +
        162 * p ^ 6 * ((1 - p) ^ 8 + (1 - p) ^ 12) / (2 - p) ^ 2) ∧
      Tendsto (fun q : ℕ =>
        ((3 ^ (4 * q) : ℕ) : ℝ) *
          ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasureP p (4 * q) z) ^ 2) atTop atTop) ∧
    ((∀ t : ℕ, 2 ≤ t →
      ([0, 0, 2 * t, 0] : List ℕ) ≠ [1, 0, t - 1, t] ∧
      ∀ x : ℚ, affineComposeA (2 ^ t - 1) [0, 0, 2 * t, 0] x =
        affineComposeA (2 ^ t - 1) [1, 0, t - 1, t] x) ∧
      (([0, 0, 5, 0] : List ℕ) ≠ [1, 0, 0, 4] ∧
        ∀ x : ℚ, affineComposeA 5 [0, 0, 5, 0] x = affineComposeA 5 [1, 0, 0, 4] x)) :=
  ⟨syrMeasure_mod3_one_to_four_l2_law,
   syrDensMoment_exact_q_gt_two_exponential_blowup,
   fun {_} hp0 hp1 => syrMeasureP_linf_neg_one_ge_three_p_pow hp0 hp1,
   fun {_ _} hc w hw => weighted_one_step_fourier_barrier hc w hw,
   fun {_} hp0 hp1 {_} hd => all_d_operator_norm_illusion_theorem hp0 hp1 hd,
   subcritical_shifted_v_ge_zero_exponential_blowup,
   general_a_mersenne_and_five_len_four_collisions⟩

end WallOneAllDOperatorNormIllusionSubcriticalShiftedBlowupAndExactLqSharpness
end
