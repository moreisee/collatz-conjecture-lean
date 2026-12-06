module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Collatz.WallOneTFourParsevalEquivalenceUniversalMersenneShiftBlowupAndJacobian

@[expose] public section

/-!
# Phase 25 Pillar 1 Wave 7 — Pure-Shell `T_4`-Orbit Parseval (`3 ∣ ω ⇒ δ̂_b(ω) = 0`), Exact Split-Half Parseval & Universal Submultiplicative Bound (`shellL2P p (a+b) ≤ syrL2P p a · shellL2P p b`), Exact 4-Way `OffDiag` Decomposition (`a = 4` `SHIFT` Permanent `ExactColl` Injection), & All-`d` Zero-Mean `L^2_0` Barrier #9

Pure deep Wall-1 `3`-adic Fourier, operator, and multiscale decomposition theory (ZERO prime tables,
ZERO `4ℤ` witness ladders):

1. **§1 `[JC1A]` Pure-Shell `T_4`-Orbit Parseval Identity, Exact `3`-Divisibility Annihilation, & Amplification Cone
   (`∀ p ∈ (0, 1), ∀ b : ℕ`, BOTH `TRUE` `V ≥ 1` & `SHIFT` `V ≥ 0`!)**:
   - `tFourIter_add_three_pow`: Unconditional exact `3`-fiber shift law
     `tFourIter (b + 1) (a + 3^b).val 0 = tFourIter (b + 1) a.val 0 + 3^b` in `ZMod (3^(b+1))` (via `3`-adic LTE!).
   - `dft3_tFourVec_eq_zero_of_dvd_three`: Exact `3`-divisibility annihilation — for ANY zero-`3`-fiber-sum function
     `δ : ZMod (3^(b+1)) → ℝ` and ANY `ω` with `ω.val % 3 = 0`: `dft3 (b + 1) (tFourVec (b + 1) δ) ω = 0`!
   - `markovOpP_lift3_comm` & `shiftedMarkovOpP_lift3_comm`: Both `TRUE` and `SHIFT` transfer operators commute
     with `3`-fiber lifting `lift3`, mapping pure-shell differences `δ_b = μ_{b+1} - lift3 μ_b` to `δ_{b+1}`!
   - **`pure_shell_tFour_parseval_and_amplification_cone`**:
     * `3 ∣ ω.val ⇒ dft3 (b + 1) (tFourVec (b + 1) δ_b) ω = 0` identically,
     * **`shellL2P p (b + 1) = ∑_{ω ∈ (ℤ/3^(b+1) ℤ)^×} ‖dft3 (b + 1) (tFourVec (b + 1) δ_b) ω‖^2 · tFourParsevalKernel p (2π ω / 3^(b+1))`**
       (and identically for `SHIFT` `shiftedShellL2P p (b + 1)`!),
     * Unconditional positivity `0 < shellL2P p b` & `0 < shiftedShellL2P p b` for ALL `p ∈ (0, 1), b : ℕ`,
       yielding the exact normalized pure-shell probability law `ν_b` with
       `shellL2P p (b + 1) / shellL2P p b = ∑_{ω ∈ (ℤ/3^(b+1) ℤ)^×} ν_b(ω) · tFourParsevalKernel p (2π ω / 3^(b+1))`,
     * **Exact Amplification Cone**: `tFourParsevalKernel p θ > apCriticalityLambda 3 p ↔ Real.cos θ > (1 - p)^2`,
     * **Unconditional Uniform Pure-Shell Sandwich**:
       `(3 p^2 / (1 + (1 - p)^2)) · shellL2P p b ≤ shellL2P p (b + 1) ≤ (3 (1 + (1 - p)^2) / (2 - p)^2) · shellL2P p b`
       (at critical `p = 1/2`: **`(3 / 5) · shellL2 b ≤ shellL2 (b + 1)`** for ALL `b : ℕ`!).

2. **§2 `[JB1]` Exact Split-Half Parseval Identity & `5`-Line Universal Submultiplicative Bound
   (`∀ a, b : ℕ, ∀ p ∈ (0, 1)`, BOTH `TRUE` & `SHIFT`!)**:
   - Exact finite-sum joint distribution `syrJointP v_min p b a : ZMod (3^(a + (b + 1))) → ZMod (2 * 3^b) → ℝ`
     of `(X_a mod 3^(a+b+1), S_a mod 2·3^b)` (ZERO infinite series, ZERO `MeasureTheory`!),
     proving exact `X_a mod 3^a` marginalization and exact split-half convolution
     `X_{a+b+1} = X_a + 3^a · 2^{-S_a} · X'_{b+1}` in `ZMod (3^(a+b+1))`.
   - **`exact_split_half_parseval_identity`**:
     `shellL2P p (a + b) = 3^a ∑_{x0 : ZMod (3^a)} ∑_{η ∈ (ℤ/3^(b+1) ℤ)^×} ‖splitHalfFiberAmp 1 p a b x0 η‖^2`
     (and identically for `SHIFT` `shiftedShellL2P p (a + b)`!).
   - **`shellL2P_universal_submultiplicative_bound`**: Via fiberwise weighted Cauchy–Schwarz + bijectivity of
     `η ↦ η · 2^{-s}` on `(ℤ/3^(b+1) ℤ)^×` (bypassing ALL operator-norm Barriers #1–#9!):
     * **`shellL2P p (a + b) ≤ syrL2P p a * shellL2P p b`** (`TRUE`, ∀ `a, b : ℕ, p ∈ (0, 1)`),
     * **`shiftedShellL2P p (a + b) ≤ shiftedSyrL2P p a * shiftedShellL2P p b`** (`SHIFT`, ∀ `a, b : ℕ, p ∈ (0, 1)`),
     * **`shellL2 (a + b) ≤ syrL2P (1 / 2) a * shellL2 b`** (critical Collatz `p = 1/2`, ∀ `a, b : ℕ`!).

3. **§3 `[JB1]` + `[JC1B]` Exact 4-Way `OffDiag` Decomposition (`Diagonal + ExactCollExcess + SameSlopeInterf + DiffSlope`)
   & Permanent `b`-Uniform `a = 4` `SHIFT` `ExactColl` Injection vs `TRUE` Zero-Collision Chasm**:
   - **`split_half_four_way_offdiag_decomposition`**: Exact algebraic identity
     `shellL2P p (a + b) = Λ(3, p)^a · shellL2P p b + ExactCollExcess + SameSlopeInterf + DiffSlope`,
     with unconditional `0 ≤ ExactCollExcess` for BOTH `TRUE` and `SHIFT`!
   - **`shift_a4_permanent_b_uniform_exact_coll_injection_vs_true`**: For EVERY `b : ℕ` and EVERY `p ∈ (0, 1)`,
     `SHIFT`'s `L = 4` collision family `(0, 0, 4, k) ↔ (1, 0, 1, k + 2)` injects a **strictly positive `b`-uniform**
     permanent excess `(162 p^8 (1 - p)^8 / (1 - (1 - p)^2)) · shiftedShellL2P p b ≤ splitHalfExactCollExcess 0 p 4 b`
     (at critical `p = 1/2`: **`≥ (27 / 8192) · shiftedShellL2P (1/2) b`** for ALL `b : ℕ`!),
     contrasted with `TRUE`'s ZERO affine collisions at ALL `a : ℕ`!

4. **§4 `[JA1]` Barrier #9 — All-`d` Zero-Mean `L^2_0` Multistep Lasota–Yorke Non-Contraction & Master Capstone**:
   - **`no_all_d_zero_mean_lasota_yorke_barrier_nine`**:
     * At critical `p = 1/2`, for EVERY `d ≥ 2`, EVERY `θ < 7/4 - (3/4)^d` (including EVERY `θ ≤ 1` & `< 19/16`!),
       and EVERY `C : ℝ`, there exist `m ≥ 1` and a **zero-mean** `f` (`∑ f = 0`, `‖f‖_2 > 0`) with
       `‖markovOpPIter (1/2) m d f‖_2^2 > θ · ‖f‖_2^2 + C`!
     * For EVERY `p ∈ [1/2, 1)` and EVERY `d ≥ 1`, zero-mean `L^2_0` Lasota–Yorke contraction FAILS for ALL `θ ≤ 1, C : ℝ`!
     * Even at strictly subcritical `p = 47 / 100 < 1/2` (`Λ(3, 47/100) = 47 / 51 < 1`), zero-mean `L^2_0`
       contraction FAILS strictly (`> 1`) for ALL `d ∈ {1, 2, 3, 4}`!
   - Master capstone: `wall_one_pure_shell_tFour_parseval_split_half_submult_and_offdiag_chasm_master`.
-/

namespace WallOnePureShellTFourParsevalSplitHalfSubmultiplicativityAndOffDiagChasm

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
open WallOneSharpNineSeventhsBoundAndAllDPositiveConeLasotaYorkeBarrier
open WallOneTFourParsevalEquivalenceUniversalMersenneShiftBlowupAndJacobian

-- ============================================================================
-- §1. `[JC1A]` PURE-SHELL `T_4`-ORBIT PARSEVAL IDENTITY, EXACT `3`-DIVISIBILITY
--     ANNIHILATION (`3 ∣ ω ⇒ δ̂_b(ω) = 0`), & AMPLIFICATION CONE (`∀ p ∈ (0, 1)`)
-- ============================================================================

/-- `3`-fiber lifting operator `lift3 b μ : ZMod (3^(b+1)) → ℝ`, normalizing by `1/3` so fiber sums equal `μ`. -/
noncomputable def lift3 (b : ℕ) (μ : ZMod (3 ^ b) → ℝ) (x : ZMod (3 ^ (b + 1))) : ℝ :=
  (1 / 3 : ℝ) * μ ((x.val : ℕ) : ZMod (3 ^ b))

/-- Pure-shell difference `shellDiff3 b μ μprev x = μ x - (1/3) μprev (x mod 3^b)` on `ZMod (3^(b+1))`. -/
noncomputable def shellDiff3 (b : ℕ) (μ : ZMod (3 ^ (b + 1)) → ℝ) (μprev : ZMod (3 ^ b) → ℝ)
    (x : ZMod (3 ^ (b + 1))) : ℝ :=
  μ x - lift3 b μprev x

/-- Explicit `1`-step real-space shifted (`V ≥ 0`) transfer operator `P̃_p : ℝ^{3^m} → ℝ^{3^(m+1)}`. -/
noncomputable def shiftedMarkovOpP (p : ℝ) (m : ℕ) (μ : ZMod (3 ^ m) → ℝ)
    (x : ZMod (3 ^ (m + 1))) : ℝ :=
  ((1 - (1 - p) ^ (2 * 3 ^ m))⁻¹) *
    ∑ j ∈ Finset.range (2 * 3 ^ m),
      p * (1 - p) ^ j *
        (if ((2 : ZMod (3 ^ (m + 1))) ^ j * x).val % 3 = 1 then
          μ (((((2 : ZMod (3 ^ (m + 1))) ^ j * x).val / 3 : ℕ) : ZMod (3 ^ m)))
        else 0)

private theorem two_pow_two_mul_three_pow_w7 (m : ℕ) :
    (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m) = 1 := by
  have h : (2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = -1 := two_pow_three_pow_eq_neg_one m
  calc (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m)
      = ((2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) ^ 2 := by rw [mul_comm, pow_mul]
    _ = (-1) ^ 2 := by rw [h]
    _ = 1 := by norm_num

private theorem four_pow_three_pow_lte_mod3 (r : ℕ) :
    ∃ u : ℕ, 4 ^ (3 ^ r) = 1 + 3 ^ (r + 1) * u ∧ u % 3 = 1 := by
  induction r with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ r ih =>
      obtain ⟨u, hu, hmod⟩ := ih
      refine ⟨u + 3 ^ (r + 1) * u ^ 2 + 3 ^ (2 * r + 1) * u ^ 3, ?_, ?_⟩
      · rw [pow_succ 3 r, pow_mul, hu]
        have hpow0 : 3 ^ (r + 2) * u = 3 * (3 ^ (r + 1) * u) := by
          rw [pow_succ' 3 (r + 1)]; ring
        have hpow1 : 3 ^ (r + 2) * (3 ^ (r + 1) * u ^ 2) = 3 * (3 ^ (r + 1) * u) ^ 2 := by
          rw [mul_pow, ← pow_mul]
          have h1 : 3 ^ (r + 2) * 3 ^ (r + 1) = 3 * 3 ^ ((r + 1) * 2) := by
            rw [← pow_add, ← pow_succ']; congr 1; omega
          calc 3 ^ (r + 2) * (3 ^ (r + 1) * u ^ 2)
              = (3 ^ (r + 2) * 3 ^ (r + 1)) * u ^ 2 := by ring
            _ = (3 * 3 ^ ((r + 1) * 2)) * u ^ 2 := by rw [h1]
            _ = _ := by ring
        have hpow2 : 3 ^ (r + 2) * (3 ^ (2 * r + 1) * u ^ 3) = (3 ^ (r + 1) * u) ^ 3 := by
          rw [mul_pow, ← pow_mul]
          have h2 : 3 ^ (r + 2) * 3 ^ (2 * r + 1) = 3 ^ ((r + 1) * 3) := by
            rw [← pow_add]; congr 1; omega
          calc 3 ^ (r + 2) * (3 ^ (2 * r + 1) * u ^ 3)
              = (3 ^ (r + 2) * 3 ^ (2 * r + 1)) * u ^ 3 := by ring
            _ = 3 ^ ((r + 1) * 3) * u ^ 3 := by rw [h2]
        calc (1 + 3 ^ (r + 1) * u) ^ 3
            = 1 + 3 * (3 ^ (r + 1) * u) + 3 * (3 ^ (r + 1) * u) ^ 2 + (3 ^ (r + 1) * u) ^ 3 := by ring
          _ = 1 + 3 ^ (r + 2) * u + 3 ^ (r + 2) * (3 ^ (r + 1) * u ^ 2) +
                3 ^ (r + 2) * (3 ^ (2 * r + 1) * u ^ 3) := by rw [hpow0, hpow1, hpow2]
          _ = _ := by ring
      · have h3_1 : 3 ∣ 3 ^ (r + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
        have h3_2 : 3 ∣ 3 ^ (2 * r + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
        obtain ⟨c1, hc1⟩ := h3_1
        obtain ⟨c2, hc2⟩ := h3_2
        have heq : u + 3 ^ (r + 1) * u ^ 2 + 3 ^ (2 * r + 1) * u ^ 3 =
            u + 3 * (c1 * u ^ 2 + c2 * u ^ 3) := by rw [hc1, hc2]; ring
        rw [heq, Nat.add_mul_mod_self_left, hmod]

/-- **EXACT `3`-FIBER SHIFT LAW FOR THE `T_4`-ORBIT (`[JC1A]`, ALL `b : ℕ`, ALL `a : ZMod (3^(b+1))`)**:
Shifting the `T_4`-orbit index by `3^b` shifts the `3`-adic value by **EXACTLY `+ 3^b`** in `ZMod (3^(b+1))`! -/
theorem tFourIter_add_three_pow (b : ℕ) (a : ZMod (3 ^ (b + 1))) :
    tFourIter (b + 1) (a + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))).val 0 =
      tFourIter (b + 1) a.val 0 + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
  have h1 := (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 1)).1 a
  have h2 := (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 1)).1
    (a + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1))))
  rw [h1, h2]
  have h4_ord : (4 : ZMod (3 ^ (b + 2))) ^ (3 ^ (b + 1)) = 1 := by
    have h2n := two_pow_three_pow_eq_neg_one (b + 1)
    calc (4 : ZMod (3 ^ (b + 2))) ^ (3 ^ (b + 1))
        = ((2 : ZMod (3 ^ (b + 2))) ^ 2) ^ (3 ^ (b + 1)) := by norm_num
      _ = ((2 : ZMod (3 ^ (b + 2))) ^ (3 ^ (b + 1))) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (-1) ^ 2 := by rw [h2n]
      _ = 1 := by norm_num
  have hfp_add : fourPowMod (b + 1) (a + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) =
      fourPowMod (b + 1) a * (4 : ZMod (3 ^ (b + 2))) ^ (3 ^ b) := by
    unfold fourPowMod
    have hval : (a + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))).val = (a.val + 3 ^ b) % 3 ^ (b + 1) := by
      have hc : a + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
          ((a.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast]
    rw [hval, ← pow_add (4 : ZMod (3 ^ (b + 2)))]
    set n := a.val + 3 ^ b
    conv_rhs => rw [← Nat.div_add_mod n (3 ^ (b + 1))]
    rw [pow_add (4 : ZMod (3 ^ (b + 2))), pow_mul (4 : ZMod (3 ^ (b + 2))),
      h4_ord, one_pow, one_mul]
  obtain ⟨u, hu, humod⟩ := four_pow_three_pow_lte_mod3 b
  have h4_3b : (4 : ZMod (3 ^ (b + 2))) ^ (3 ^ b) =
      1 + ((3 ^ (b + 1) * u : ℕ) : ZMod (3 ^ (b + 2))) := by
    have h := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 2)))) hu
    push_cast at h ⊢; exact h
  have hfp_mod3 : (fourPowMod (b + 1) a).val % 3 = 1 := by
    unfold fourPowMod
    have h3dvd : 3 ∣ 3 ^ (b + 2) := by rw [pow_succ']; exact dvd_mul_right 3 _
    have hc : (4 : ZMod (3 ^ (b + 2))) ^ a.val = ((4 ^ a.val : ℕ) : ZMod (3 ^ (b + 2))) := by
      push_cast; rfl
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
    induction a.val with
    | zero => decide
    | succ k ihk => rw [pow_succ, Nat.mul_mod, ihk]
  have hfp_eq : fourPowMod (b + 1) (a + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) =
      fourPowMod (b + 1) a + ((3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
    rw [hfp_add, h4_3b, mul_add, mul_one]
    congr 1
    -- Show fourPowMod (b + 1) a * (3^(b+1) * u) = 3^(b+1) in ZMod (3^(b+2))!
    have hcast : fourPowMod (b + 1) a * ((3 ^ (b + 1) * u : ℕ) : ZMod (3 ^ (b + 2))) =
        ((3 ^ (b + 1) * ((fourPowMod (b + 1) a).val * u) : ℕ) : ZMod (3 ^ (b + 2))) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [hcast]
    apply ZMod.val_injective
    have haux : ∀ k : ℕ, (3 ^ (b + 1) * k) % 3 ^ (b + 2) = 3 ^ (b + 1) * (k % 3) := fun k => by
      rw [pow_succ 3 (b + 1), Nat.mul_mod_mul_left]
    rw [ZMod.val_natCast, ZMod.val_natCast, haux, Nat.mul_mod, hfp_mod3, humod]
    have h1 : 3 ^ (b + 1) % 3 ^ (b + 2) = 3 ^ (b + 1) :=
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [h1]; norm_num
  -- Now divide mod 3^(b+2) by 3!
  set z := fourPowMod (b + 1) a
  have hz_lt : z.val < 3 ^ (b + 2) := z.val_lt
  have h3p2 : 3 ^ (b + 2) = 3 * 3 ^ (b + 1) := pow_succ' 3 (b + 1)
  have h3p1 : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
  have hval_sum : (z + ((3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))).val =
      (z.val + 3 ^ (b + 1)) % 3 ^ (b + 2) := by
    have hc : z + ((3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
        ((z.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
  rw [hfp_eq]
  change (((z + ((3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))).val / 3 : ℕ) : ZMod (3 ^ (b + 1))) =
    ((z.val / 3 : ℕ) : ZMod (3 ^ (b + 1))) + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))
  rw [hval_sum]
  have hc_rhs : ((z.val / 3 : ℕ) : ZMod (3 ^ (b + 1))) + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
      ((z.val / 3 + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by push_cast; rfl
  rw [hc_rhs]
  apply ZMod.val_injective
  rw [ZMod.val_natCast, ZMod.val_natCast]
  by_cases hlt : z.val + 3 ^ (b + 1) < 3 ^ (b + 2)
  · rw [Nat.mod_eq_of_lt hlt]
    have hdiv : (z.val + 3 ^ (b + 1)) / 3 = z.val / 3 + 3 ^ b := by omega
    rw [hdiv]
  · have hge : 3 ^ (b + 2) ≤ z.val + 3 ^ (b + 1) := Nat.le_of_not_lt hlt
    have hlt2 : z.val + 3 ^ (b + 1) - 3 ^ (b + 2) < 3 ^ (b + 2) := by omega
    have hmod_sub : (z.val + 3 ^ (b + 1)) % 3 ^ (b + 2) = z.val + 3 ^ (b + 1) - 3 ^ (b + 2) := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    rw [hmod_sub]
    have hdiv : (z.val + 3 ^ (b + 1) - 3 ^ (b + 2)) / 3 = z.val / 3 + 3 ^ b - 3 ^ (b + 1) := by omega
    have hge1 : 3 ^ (b + 1) ≤ z.val / 3 + 3 ^ b := by omega
    have hlt1 : z.val / 3 + 3 ^ b - 3 ^ (b + 1) < 3 ^ (b + 1) := by omega
    rw [hdiv, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1]

/-- **EXACT `3`-DIVISIBILITY ANNIHILATION ON THE `T_4`-ORBIT (`[JC1A]`)**:
For ANY `b : ℕ`, ANY zero-`3`-fiber-sum function `δ : ZMod (3^(b+1)) → ℝ`
(`∀ x, δ x + δ (x + 3^b) + δ (x + 2 * 3^b) = 0`), and ANY frequency `ω : ZMod (3^(b+1))` with
`ω.val % 3 = 0`: **`dft3 (b + 1) (tFourVec (b + 1) δ) ω = 0`** IDENTICALLY! -/
theorem dft3_tFourVec_eq_zero_of_dvd_three (b : ℕ) (δ : ZMod (3 ^ (b + 1)) → ℝ)
    (hfib : ∀ x : ZMod (3 ^ (b + 1)),
      δ x + δ (x + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) +
        δ (x + ((2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) = 0)
    (ω : ZMod (3 ^ (b + 1))) (hω : ω.val % 3 = 0) :
    dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω = 0 := by
  let s1 : ZMod (3 ^ (b + 1)) := ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))
  let s2 : ZMod (3 ^ (b + 1)) := ((2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))
  have hs2_eq : s2 = s1 + s1 := by
    dsimp only [s1, s2]; push_cast; ring
  have hω_s1 : ω * s1 = 0 := by
    have hmul : ω * s1 = ((3 ^ (b + 1) * (ω.val / 3) : ℕ) : ZMod (3 ^ (b + 1))) := by
      have hω_eq : ω.val = 3 * (ω.val / 3) := by omega
      have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
      have hc : ω * s1 = ((ω.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
        dsimp only [s1]; push_cast; rw [ZMod.natCast_zmod_val]
      have hnat : ω.val * 3 ^ b = 3 ^ (b + 1) * (ω.val / 3) := by
        calc ω.val * 3 ^ b = (3 * (ω.val / 3)) * 3 ^ b := congrArg (· * 3 ^ b) hω_eq
          _ = (3 * 3 ^ b) * (ω.val / 3) := by ring
          _ = 3 ^ (b + 1) * (ω.val / 3) := by rw [← h3p]
      rw [hc, hnat]
    rw [hmul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hω_s2 : ω * s2 = 0 := by rw [hs2_eq, mul_add, hω_s1, add_zero]
  have hshift : ∀ (c : ZMod (3 ^ (b + 1))), ω * c = 0 →
      dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω =
      ∑ a : ZMod (3 ^ (b + 1)), (tFourVec (b + 1) δ (a + c) : ℂ) * e3 (b + 1) (ω * a) := by
    intro c hc
    unfold dft3
    let e : ZMod (3 ^ (b + 1)) ≃ ZMod (3 ^ (b + 1)) := Equiv.addRight c
    refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
    have he : e a = a + c := rfl
    rw [he, show ω * (a + c) = ω * a by rw [mul_add, hc, add_zero]]
  have h1 := hshift s1 hω_s1
  have h2 := hshift s2 hω_s2
  have h3_zero : (3 : ℂ) * dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω = 0 := by
    have hsum3 : (3 : ℂ) * dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω =
        ∑ a : ZMod (3 ^ (b + 1)),
          ((tFourVec (b + 1) δ a + tFourVec (b + 1) δ (a + s1) + tFourVec (b + 1) δ (a + s2) : ℝ) : ℂ) *
            e3 (b + 1) (ω * a) := by
      have h0 : dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω =
          ∑ a : ZMod (3 ^ (b + 1)), (tFourVec (b + 1) δ a : ℂ) * e3 (b + 1) (ω * a) := rfl
      calc (3 : ℂ) * dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω
          = dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω +
            dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω +
            dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω := by ring
        _ = (∑ a, (tFourVec (b + 1) δ a : ℂ) * e3 (b + 1) (ω * a)) +
            (∑ a, (tFourVec (b + 1) δ (a + s1) : ℂ) * e3 (b + 1) (ω * a)) +
            (∑ a, (tFourVec (b + 1) δ (a + s2) : ℂ) * e3 (b + 1) (ω * a)) := by
              conv_lhs => arg 1; arg 1; rw [h0]
              conv_lhs => arg 1; arg 2; rw [h1]
              conv_lhs => arg 2; rw [h2]
        _ = _ := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              push_cast; ring
    rw [hsum3]
    refine Finset.sum_eq_zero fun a _ => ?_
    have ht1 : tFourVec (b + 1) δ (a + s1) = δ (tFourIter (b + 1) a.val 0 + s1) := by
      unfold tFourVec; rw [tFourIter_add_three_pow]
    have ht2 : tFourVec (b + 1) δ (a + s2) = δ (tFourIter (b + 1) a.val 0 + s2) := by
      unfold tFourVec
      rw [hs2_eq, ← add_assoc, tFourIter_add_three_pow, tFourIter_add_three_pow, add_assoc]
    have hzero : tFourVec (b + 1) δ a + tFourVec (b + 1) δ (a + s1) + tFourVec (b + 1) δ (a + s2) = 0 := by
      rw [ht1, ht2]; exact hfib (tFourIter (b + 1) a.val 0)
    rw [hzero, Complex.ofReal_zero, zero_mul]
  exact (mul_eq_zero.mp h3_zero).resolve_left (by norm_num)

private theorem unique_contraction_step_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    {u v : ZMod (3 ^ (m + 1)) → ℝ} {rhs : ZMod (3 ^ (m + 1)) → ℝ}
    (hu : ∀ x, u x = (1 - p) * u (2 * x) + rhs x)
    (hv : ∀ x, v x = (1 - p) * v (2 * x) + rhs x) : u = v := by
  funext x
  let d : ZMod (3 ^ (m + 1)) → ℝ := fun z => u z - v z
  have hd : ∀ z, d z = (1 - p) * d (2 * z) := fun z => by
    dsimp only [d]; linarith [hu z, hv z]
  have hpow : ∀ k : ℕ, ∀ z : ZMod (3 ^ (m + 1)), d z = (1 - p) ^ k * d ((2 : ZMod (3 ^ (m + 1))) ^ k * z) := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ihk =>
        intro z
        rw [hd z, ihk (2 * z), pow_succ' (1 - p) k]
        have h2k : (2 : ZMod (3 ^ (m + 1))) ^ k * (2 * z) = (2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * z := by
          rw [pow_succ (2 : ZMod (3 ^ (m + 1))) k]; ring
        rw [h2k]; ring
  have hT := hpow (2 * 3 ^ m) x
  rw [two_pow_two_mul_three_pow_w7 m, one_mul] at hT
  have hr_lt1 : (1 - p) ^ (2 * 3 ^ m) < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by positivity)
  have hdx0 : d x = 0 := by nlinarith
  dsimp only [d] at hdx0; linarith

private theorem unique_contraction_step_eq_of_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {M m : ℕ} (hM : M = m + 1)
    {u v rhs : ZMod (3 ^ M) → ℝ}
    (hu : ∀ x, u x = (1 - p) * u (2 * x) + rhs x)
    (hv : ∀ x, v x = (1 - p) * v (2 * x) + rhs x) : u = v := by
  subst hM; exact unique_contraction_step_eq hp0 hp1 m hu hv

private theorem shiftedMarkovOpP_step_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (μ : ZMod (3 ^ m) → ℝ) (x : ZMod (3 ^ (m + 1))) :
    shiftedMarkovOpP p m μ x =
      (1 - p) * shiftedMarkovOpP p m μ (2 * x) +
      p * (if x.val % 3 = 1 then μ ((x.val / 3 : ℕ) : ZMod (3 ^ m)) else 0) := by
  let T := 2 * 3 ^ m
  have hr0 : 0 < 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  have hden_pos : 0 < 1 - (1 - p) ^ T := by
    linarith [pow_lt_one₀ hr0.le hr1 (by positivity : T ≠ 0)]
  have h2T : (2 : ZMod (3 ^ (m + 1))) ^ T = 1 := two_pow_two_mul_three_pow_w7 m
  let g : ℕ → ℝ := fun j =>
    if ((2 : ZMod (3 ^ (m + 1))) ^ j * x).val % 3 = 1 then
      μ (((((2 : ZMod (3 ^ (m + 1))) ^ j * x).val / 3 : ℕ) : ZMod (3 ^ m)))
    else 0
  have hgT : g T = g 0 := by dsimp only [g]; rw [h2T, pow_zero]
  have hg0 : g 0 = if x.val % 3 = 1 then μ ((x.val / 3 : ℕ) : ZMod (3 ^ m)) else 0 := by
    dsimp only [g]; rw [pow_zero, one_mul]
  have hshift_2x :
      (∑ j ∈ Finset.range T, p * (1 - p) ^ j *
        (if ((2 : ZMod (3 ^ (m + 1))) ^ j * (2 * x)).val % 3 = 1 then
          μ (((((2 : ZMod (3 ^ (m + 1))) ^ j * (2 * x)).val / 3 : ℕ) : ZMod (3 ^ m)))
        else 0)) =
      ∑ j ∈ Finset.range T, p * (1 - p) ^ j * g (j + 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2j : (2 : ZMod (3 ^ (m + 1))) ^ j * (2 * x) = (2 : ZMod (3 ^ (m + 1))) ^ (j + 1) * x := by
      rw [pow_succ (2 : ZMod (3 ^ (m + 1))) j]; ring
    rw [h2j]
  have hsum_id :
      (1 - p) * (∑ j ∈ Finset.range T, p * (1 - p) ^ j * g (j + 1)) +
        (1 - (1 - p) ^ T) * (p * g 0) =
      ∑ j ∈ Finset.range T, p * (1 - p) ^ j * g j := by
    have hmul : (1 - p) * ∑ j ∈ Finset.range T, p * (1 - p) ^ j * g (j + 1) =
        ∑ j ∈ Finset.range T, p * (1 - p) ^ (j + 1) * g (j + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [hmul]
    have hpeel1 := Finset.sum_range_succ (fun j => p * (1 - p) ^ j * g j) T
    have hpeel2 := Finset.sum_range_succ' (fun j => p * (1 - p) ^ j * g j) T
    rw [hgT] at hpeel1; rw [pow_zero, mul_one] at hpeel2; linarith
  rw [← hg0]
  change ((1 - (1 - p) ^ T)⁻¹) * ∑ j ∈ Finset.range T, p * (1 - p) ^ j * g j =
    (1 - p) * (((1 - (1 - p) ^ T)⁻¹) * ∑ j ∈ Finset.range T, p * (1 - p) ^ j *
      (if ((2 : ZMod (3 ^ (m + 1))) ^ j * (2 * x)).val % 3 = 1 then
        μ (((((2 : ZMod (3 ^ (m + 1))) ^ j * (2 * x)).val / 3 : ℕ) : ZMod (3 ^ m)))
      else 0)) + p * g 0
  rw [hshift_2x, ← hsum_id]
  field_simp [hden_pos.ne']

theorem shiftedMarkovOpP_l2_eq_tFour_parseval {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (μ : ZMod (3 ^ m) → ℝ) :
    ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (shiftedMarkovOpP p m μ x) ^ 2 =
      ∑ η : ZMod (3 ^ m),
        ‖dft3 m (fun a => (tFourVec m μ a : ℂ)) η‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) := by
  have hrel : ∀ x : ZMod (3 ^ (m + 1)),
      shiftedMarkovOpP p m μ x = markovOpP p m μ (inv2ModThreePow (m + 1) * x) := by
    have hstep1 : ∀ x : ZMod (3 ^ (m + 1)),
        markovOpP p m μ (inv2ModThreePow (m + 1) * x) =
          (1 - p) * markovOpP p m μ (inv2ModThreePow (m + 1) * (2 * x)) +
          p * (if x.val % 3 = 1 then μ ((x.val / 3 : ℕ) : ZMod (3 ^ m)) else 0) := by
      intro x
      have hs := markovOpP_step_eq hp0 hp1 m μ (inv2ModThreePow (m + 1) * x)
      have h1 : (2 : ZMod (3 ^ (m + 1))) * (inv2ModThreePow (m + 1) * x) = x := by
        rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
      have h2 : inv2ModThreePow (m + 1) * (2 * x) = x := by
        rw [← mul_assoc, mul_comm (inv2ModThreePow (m + 1)) 2, two_mul_inv2ModThreePow, one_mul]
      rw [h1] at hs; rw [h2]; exact hs
    exact congrFun (unique_contraction_step_eq hp0 hp1 m (shiftedMarkovOpP_step_eq hp0 hp1 m μ) hstep1)
  have hsum : ∑ x : ZMod (3 ^ (m + 1)), (shiftedMarkovOpP p m μ x) ^ 2 =
      ∑ y : ZMod (3 ^ (m + 1)), (markovOpP p m μ y) ^ 2 := by
    simp_rw [hrel]
    let eInv2 : ZMod (3 ^ (m + 1)) ≃ ZMod (3 ^ (m + 1)) :=
      { toFun := fun x => inv2ModThreePow (m + 1) * x
        invFun := fun y => 2 * y
        left_inv := fun x => by dsimp only; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
        right_inv := fun y => by
          dsimp only; rw [← mul_assoc, mul_comm (inv2ModThreePow (m + 1)) 2,
            two_mul_inv2ModThreePow, one_mul] }
    exact Fintype.sum_equiv eInv2 _ _ fun _ => rfl
  rw [hsum]
  exact markovOpP_l2_eq_tFour_parseval hp0 hp1 m μ

private theorem shiftedMarkovOpP_shiftedSyrMeasureP (p : ℝ) (m : ℕ) :
    shiftedMarkovOpP p m (shiftedSyrMeasureP p m) = shiftedSyrMeasureP p (m + 1) := by
  funext x; rfl

private theorem markovOpP_sub (p : ℝ) (m : ℕ) (μ ν : ZMod (3 ^ m) → ℝ) :
    markovOpP p m (fun y => μ y - ν y) = fun x => markovOpP p m μ x - markovOpP p m ν x := by
  funext x; unfold markovOpP
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private theorem shiftedMarkovOpP_sub (p : ℝ) (m : ℕ) (μ ν : ZMod (3 ^ m) → ℝ) :
    shiftedMarkovOpP p m (fun y => μ y - ν y) =
      fun x => shiftedMarkovOpP p m μ x - shiftedMarkovOpP p m ν x := by
  funext x; unfold shiftedMarkovOpP
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private theorem zmod_div3_proj_comm (b : ℕ) (z : ZMod (3 ^ (b + 2))) :
    let z' : ZMod (3 ^ (b + 1)) := ((z.val : ℕ) : ZMod (3 ^ (b + 1)))
    z.val % 3 = z'.val % 3 ∧
    (((z.val / 3 : ℕ) : ZMod (3 ^ (b + 1))).val : ZMod (3 ^ b)) = ((z'.val / 3 : ℕ) : ZMod (3 ^ b)) := by
  dsimp only
  have h3dvd : 3 ∣ 3 ^ (b + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
  have hz'_val : ((z.val : ℕ) : ZMod (3 ^ (b + 1))).val = z.val % 3 ^ (b + 1) := by
    rw [ZMod.val_natCast]
  refine ⟨?_, ?_⟩
  · rw [hz'_val, Nat.mod_mod_of_dvd _ h3dvd]
  · have hdiv_lt : z.val / 3 < 3 ^ (b + 1) := by
      have := z.val_lt; have h3p : 3 ^ (b + 2) = 3 * 3 ^ (b + 1) := pow_succ' 3 (b + 1); omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt, hz'_val]
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_natCast]
    have hdm := Nat.div_add_mod z.val (3 ^ (b + 1))
    have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
    have hdiv_eq : z.val / 3 = (z.val / 3 ^ (b + 1)) * 3 ^ b + (z.val % 3 ^ (b + 1)) / 3 := by
      have h1 : 3 * ((z.val / 3 ^ (b + 1)) * 3 ^ b) = 3 ^ (b + 1) * (z.val / 3 ^ (b + 1)) := by
        rw [h3p]; ring
      omega
    rw [hdiv_eq, mul_comm (z.val / 3 ^ (b + 1)), Nat.mul_add_mod]

private theorem markovOpP_lift3_comm {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : ℕ)
    (μ : ZMod (3 ^ b) → ℝ) :
    markovOpP p (b + 1) (lift3 b μ) = lift3 (b + 1) (markovOpP p b μ) := by
  refine unique_contraction_step_eq hp0 hp1 (b + 1)
    (markovOpP_step_eq hp0 hp1 (b + 1) (lift3 b μ)) ?_
  intro x
  unfold lift3
  set x' : ZMod (3 ^ (b + 1)) := ((x.val : ℕ) : ZMod (3 ^ (b + 1)))
  have h2proj : (((2 : ZMod (3 ^ (b + 2))) * x).val : ZMod (3 ^ (b + 1))) = 2 * x' := by
    have h3dvd : 3 ^ (b + 1) ∣ 3 ^ (b + 2) := by rw [pow_succ]; exact dvd_mul_right _ 3
    have hc1 : (2 : ZMod (3 ^ (b + 2))) * x = ((2 * x.val : ℕ) : ZMod (3 ^ (b + 2))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    have hc2 : (2 : ZMod (3 ^ (b + 1))) * x' = ((2 * x.val : ℕ) : ZMod (3 ^ (b + 1))) := by
      dsimp only [x']; push_cast; rfl
    rw [hc1, hc2, ZMod.val_natCast]
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
  have hst := markovOpP_step_eq hp0 hp1 b μ x'
  have hcomm := zmod_div3_proj_comm b (2 * x)
  dsimp only at hcomm
  rw [h2proj] at hcomm
  rw [h2proj, hst, hcomm.1, hcomm.2]
  split_ifs <;> ring

private theorem shiftedMarkovOpP_lift3_comm {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : ℕ)
    (μ : ZMod (3 ^ b) → ℝ) :
    shiftedMarkovOpP p (b + 1) (lift3 b μ) = lift3 (b + 1) (shiftedMarkovOpP p b μ) := by
  refine unique_contraction_step_eq hp0 hp1 (b + 1)
    (shiftedMarkovOpP_step_eq hp0 hp1 (b + 1) (lift3 b μ)) ?_
  intro x
  unfold lift3
  set x' : ZMod (3 ^ (b + 1)) := ((x.val : ℕ) : ZMod (3 ^ (b + 1)))
  have h2proj : (((2 : ZMod (3 ^ (b + 2))) * x).val : ZMod (3 ^ (b + 1))) = 2 * x' := by
    have h3dvd : 3 ^ (b + 1) ∣ 3 ^ (b + 2) := by rw [pow_succ]; exact dvd_mul_right _ 3
    have hc1 : (2 : ZMod (3 ^ (b + 2))) * x = ((2 * x.val : ℕ) : ZMod (3 ^ (b + 2))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    have hc2 : (2 : ZMod (3 ^ (b + 1))) * x' = ((2 * x.val : ℕ) : ZMod (3 ^ (b + 1))) := by
      dsimp only [x']; push_cast; rfl
    rw [hc1, hc2, ZMod.val_natCast]
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
  have hst := shiftedMarkovOpP_step_eq hp0 hp1 b μ x'
  have hcomm := zmod_div3_proj_comm b x
  dsimp only at hcomm
  rw [h2proj, hst, hcomm.1, hcomm.2]
  split_ifs <;> ring

private theorem fiber_sum_zmod_succ (b : ℕ) (f : ZMod (3 ^ (b + 1)) → ℝ) :
    ∑ x : ZMod (3 ^ (b + 1)), f x =
      ∑ y : ZMod (3 ^ b),
        (f ((y.val : ℕ) : ZMod (3 ^ (b + 1))) +
         f ((y.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) +
         f ((y.val + 2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) := by
  have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
  let e : ZMod (3 ^ (b + 1)) ≃ ZMod (3 ^ b) × Fin 3 :=
    { toFun := fun x => (((x.val : ℕ) : ZMod (3 ^ b)),
        ⟨x.val / 3 ^ b, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h3p]; exact x.val_lt)⟩)
      invFun := fun yc => ((yc.1.val + yc.2.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))
      left_inv := fun x => by
        dsimp only
        have hmod : ((x.val : ℕ) : ZMod (3 ^ b)).val = x.val % 3 ^ b := by rw [ZMod.val_natCast]
        rw [hmod]
        have hdm := Nat.div_add_mod x.val (3 ^ b)
        have heq : x.val % 3 ^ b + x.val / 3 ^ b * 3 ^ b = x.val := by linarith
        rw [heq, ZMod.natCast_zmod_val]
      right_inv := fun ⟨y, c⟩ => by
        dsimp only
        have hlt : y.val + c.val * 3 ^ b < 3 ^ (b + 1) := by
          have hy := y.val_lt
          have hc1 : (c.val + 1) * 3 ^ b ≤ 3 * 3 ^ b := Nat.mul_le_mul_right _ c.isLt
          nlinarith [h3p]
        apply Prod.ext
        · apply ZMod.val_injective
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
            add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.val_lt]
        · apply Fin.ext; dsimp only
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
            add_comm, mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt y.val_lt, add_zero] }
  rw [Fintype.sum_equiv e f (fun yc => f (e.symm yc)) (fun x => by rw [e.symm_apply_apply]),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fin.sum_univ_three]
  dsimp only [e, Equiv.coe_fn_symm_mk]
  simp only [Fin.val_zero, zero_mul, add_zero, Fin.val_one, one_mul, Fin.val_two]

private theorem fiber_sum_markovOpP_gen {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_shift : Bool)
    (b : ℕ) (μ : ZMod (3 ^ (b + 1)) → ℝ) (μprev : ZMod (3 ^ b) → ℝ)
    (hstep : ∀ x : ZMod (3 ^ (b + 2)),
      let op := if v_shift then shiftedMarkovOpP p (b + 1) μ else markovOpP p (b + 1) μ
      op x = (1 - p) * op (2 * x) +
        p * (if ((if v_shift then x else 2 * x)).val % 3 = 1 then
          μ (((((if v_shift then x else 2 * x)).val / 3 : ℕ) : ZMod (3 ^ (b + 1))))
        else 0))
    (hmarg : ∀ y : ZMod (3 ^ b),
      μ ((y.val : ℕ) : ZMod (3 ^ (b + 1))) +
      μ ((y.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) +
      μ ((y.val + 2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) = μprev y) :
    let op := if v_shift then shiftedMarkovOpP p (b + 1) μ else markovOpP p (b + 1) μ
    let opPrev := if v_shift then shiftedMarkovOpP p b μprev else markovOpP p b μprev
    ∀ z : ZMod (3 ^ (b + 1)),
      op ((z.val : ℕ) : ZMod (3 ^ (b + 2))) +
      op ((z.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) +
      op ((z.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) = opPrev z := by
  dsimp only
  set op := if v_shift then shiftedMarkovOpP p (b + 1) μ else markovOpP p (b + 1) μ
  set opPrev := if v_shift then shiftedMarkovOpP p b μprev else markovOpP p b μprev
  let F : ZMod (3 ^ (b + 1)) → ℝ := fun z =>
    op ((z.val : ℕ) : ZMod (3 ^ (b + 2))) +
    op ((z.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) +
    op ((z.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))
  have hF_step : ∀ z : ZMod (3 ^ (b + 1)),
      F z = (1 - p) * F (2 * z) +
        p * (if ((if v_shift then z else 2 * z)).val % 3 = 1 then
          μprev (((((if v_shift then z else 2 * z)).val / 3 : ℕ) : ZMod (3 ^ b)))
        else 0) := by
    intro z
    have h3p2 : 3 ^ (b + 2) = 3 * 3 ^ (b + 1) := pow_succ' 3 (b + 1)
    have h3p1 : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
    have h2_perm : ∀ w : ZMod (3 ^ (b + 1)),
        op (2 * ((w.val : ℕ) : ZMod (3 ^ (b + 2)))) +
        op (2 * ((w.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) +
        op (2 * ((w.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) = F (2 * w) := by
      intro w
      set u := (2 : ZMod (3 ^ (b + 1))) * w
      have hu_eq : 2 * w.val = u.val + (2 * w.val / 3 ^ (b + 1)) * 3 ^ (b + 1) := by
        have huc : u = ((2 * w.val : ℕ) : ZMod (3 ^ (b + 1))) := by
          dsimp only [u]; push_cast; rw [ZMod.natCast_zmod_val]
        have huv : u.val = (2 * w.val) % 3 ^ (b + 1) := by rw [huc, ZMod.val_natCast]
        have hdm := Nat.div_add_mod (2 * w.val) (3 ^ (b + 1))
        linarith
      set q := 2 * w.val / 3 ^ (b + 1)
      have hq_lt : q < 2 := by have := w.val_lt; exact Nat.div_lt_of_lt_mul (by omega)
      have hpt : ∀ c : ℕ, 2 * ((w.val + c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
          ((u.val + ((q + 2 * c) % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
        intro c
        have h1 : (2 : ZMod (3 ^ (b + 2))) * ((w.val + c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
            ((2 * w.val + 2 * c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; ring
        rw [h1, hu_eq]
        have h2 : u.val + q * 3 ^ (b + 1) + 2 * c * 3 ^ (b + 1) =
            u.val + ((q + 2 * c) % 3) * 3 ^ (b + 1) + 3 ^ (b + 2) * ((q + 2 * c) / 3) := by
          have hdm := Nat.div_add_mod (q + 2 * c) 3
          rw [h3p2]
          calc u.val + q * 3 ^ (b + 1) + 2 * c * 3 ^ (b + 1)
              = u.val + (q + 2 * c) * 3 ^ (b + 1) := by ring
            _ = u.val + (3 * ((q + 2 * c) / 3) + (q + 2 * c) % 3) * 3 ^ (b + 1) := by rw [hdm]
            _ = _ := by ring
        rw [h2, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      have h0 := hpt 0; have h1 := hpt 1; have h2 := hpt 2
      simp only [zero_mul, add_zero, one_mul, mul_one] at h0 h1 h2
      rw [h0, h1, h2]
      dsimp only [F]
      rcases (Nat.lt_succ_iff.mp hq_lt).lt_or_eq with hq0 | hq1
      · rw [Nat.lt_one_iff.mp hq0, show 0 % 3 = 0 from rfl, show (0 + 2) % 3 = 2 from rfl,
          show (0 + 2 * 2) % 3 = 1 from rfl, zero_mul, add_zero, one_mul]; ring
      · rw [hq1, show 1 % 3 = 1 from rfl, show (1 + 2) % 3 = 0 from rfl,
          show (1 + 2 * 2) % 3 = 2 from rfl, zero_mul, add_zero, one_mul]; ring
    have hrhs_sum : ∀ w : ZMod (3 ^ (b + 1)),
        (if (((w.val : ℕ) : ZMod (3 ^ (b + 2))).val % 3 = 1) then
          μ (((((w.val : ℕ) : ZMod (3 ^ (b + 2))).val / 3 : ℕ) : ZMod (3 ^ (b + 1)))) else 0) +
        (if (((w.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))).val % 3 = 1) then
          μ (((((w.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))).val / 3 : ℕ) : ZMod (3 ^ (b + 1)))) else 0) +
        (if (((w.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))).val % 3 = 1) then
          μ (((((w.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))).val / 3 : ℕ) : ZMod (3 ^ (b + 1)))) else 0) =
        if w.val % 3 = 1 then μprev ((w.val / 3 : ℕ) : ZMod (3 ^ b)) else 0 := by
      intro w
      have hw0 : ((w.val : ℕ) : ZMod (3 ^ (b + 2))).val = w.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := w.val_lt; omega)]
      have hw1 : ((w.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))).val = w.val + 3 ^ (b + 1) := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := w.val_lt; omega)]
      have hw2 : ((w.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))).val = w.val + 2 * 3 ^ (b + 1) := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := w.val_lt; omega)]
      rw [hw0, hw1, hw2]
      have hm1 : (w.val + 3 ^ (b + 1)) % 3 = w.val % 3 := by omega
      have hm2 : (w.val + 2 * 3 ^ (b + 1)) % 3 = w.val % 3 := by omega
      have hd1 : (w.val + 3 ^ (b + 1)) / 3 = w.val / 3 + 3 ^ b := by omega
      have hd2 : (w.val + 2 * 3 ^ (b + 1)) / 3 = w.val / 3 + 2 * 3 ^ b := by omega
      rw [hm1, hm2, hd1, hd2]
      split_ifs with hw
      · have hylt : w.val / 3 < 3 ^ b := by have := w.val_lt; omega
        have hyval : ((w.val / 3 : ℕ) : ZMod (3 ^ b)).val = w.val / 3 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hylt]
        have hm := hmarg ((w.val / 3 : ℕ) : ZMod (3 ^ b))
        rw [hyval] at hm; exact hm
      · ring
    dsimp only [F]
    rw [hstep ((z.val : ℕ) : ZMod (3 ^ (b + 2))),
      hstep ((z.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))),
      hstep ((z.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))]
    have hpull :
        ((1 - p) * op (2 * ((z.val : ℕ) : ZMod (3 ^ (b + 2)))) + p * (if (if v_shift then ((z.val : ℕ) : ZMod (3 ^ (b + 2))) else 2 * ((z.val : ℕ) : ZMod (3 ^ (b + 2)))).val % 3 = 1 then μ (((((if v_shift then ((z.val : ℕ) : ZMod (3 ^ (b + 2))) else 2 * ((z.val : ℕ) : ZMod (3 ^ (b + 2)))).val / 3 : ℕ) : ZMod (3 ^ (b + 1))))) else 0)) +
        ((1 - p) * op (2 * ((z.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) + p * (if (if v_shift then ((z.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) else 2 * ((z.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))).val % 3 = 1 then μ (((((if v_shift then ((z.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) else 2 * ((z.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))).val / 3 : ℕ) : ZMod (3 ^ (b + 1))))) else 0)) +
        ((1 - p) * op (2 * ((z.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) + p * (if (if v_shift then ((z.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) else 2 * ((z.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))).val % 3 = 1 then μ (((((if v_shift then ((z.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) else 2 * ((z.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))).val / 3 : ℕ) : ZMod (3 ^ (b + 1))))) else 0)) =
        (1 - p) * (op (2 * ((z.val : ℕ) : ZMod (3 ^ (b + 2)))) +
          op (2 * ((z.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) +
          op (2 * ((z.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))) +
        p * ((if (if v_shift then ((z.val : ℕ) : ZMod (3 ^ (b + 2))) else 2 * ((z.val : ℕ) : ZMod (3 ^ (b + 2)))).val % 3 = 1 then μ (((((if v_shift then ((z.val : ℕ) : ZMod (3 ^ (b + 2))) else 2 * ((z.val : ℕ) : ZMod (3 ^ (b + 2)))).val / 3 : ℕ) : ZMod (3 ^ (b + 1))))) else 0) +
          (if (if v_shift then ((z.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) else 2 * ((z.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))).val % 3 = 1 then μ (((((if v_shift then ((z.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) else 2 * ((z.val + 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))).val / 3 : ℕ) : ZMod (3 ^ (b + 1))))) else 0) +
          (if (if v_shift then ((z.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) else 2 * ((z.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))).val % 3 = 1 then μ (((((if v_shift then ((z.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) else 2 * ((z.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))).val / 3 : ℕ) : ZMod (3 ^ (b + 1))))) else 0)) := by
      ring
    rw [hpull, h2_perm z]
    congr 1; congr 1
    cases v_shift
    · -- v_shift = false (TRUE): permute 2 * (z.val + c * 3^(b+1)) across the 3 fibers of 2 * z!
      simp only [Bool.false_eq_true, ↓reduceIte]
      set u := (2 : ZMod (3 ^ (b + 1))) * z
      have hu_eq : 2 * z.val = u.val + (2 * z.val / 3 ^ (b + 1)) * 3 ^ (b + 1) := by
        have huc : u = ((2 * z.val : ℕ) : ZMod (3 ^ (b + 1))) := by
          dsimp only [u]; push_cast; rw [ZMod.natCast_zmod_val]
        have huv : u.val = (2 * z.val) % 3 ^ (b + 1) := by rw [huc, ZMod.val_natCast]
        have hdm := Nat.div_add_mod (2 * z.val) (3 ^ (b + 1)); linarith
      set q := 2 * z.val / 3 ^ (b + 1)
      have hq_lt : q < 2 := by have := z.val_lt; exact Nat.div_lt_of_lt_mul (by omega)
      have hpt : ∀ c : ℕ, 2 * ((z.val + c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
          ((u.val + ((q + 2 * c) % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
        intro c
        have h1 : (2 : ZMod (3 ^ (b + 2))) * ((z.val + c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
            ((2 * z.val + 2 * c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; ring
        rw [h1, hu_eq]
        have h2 : u.val + q * 3 ^ (b + 1) + 2 * c * 3 ^ (b + 1) =
            u.val + ((q + 2 * c) % 3) * 3 ^ (b + 1) + 3 ^ (b + 2) * ((q + 2 * c) / 3) := by
          have hdm := Nat.div_add_mod (q + 2 * c) 3
          rw [h3p2]
          calc u.val + q * 3 ^ (b + 1) + 2 * c * 3 ^ (b + 1)
              = u.val + (q + 2 * c) * 3 ^ (b + 1) := by ring
            _ = u.val + (3 * ((q + 2 * c) / 3) + (q + 2 * c) % 3) * 3 ^ (b + 1) := by rw [hdm]
            _ = _ := by ring
        rw [h2, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      have h0 := hpt 0; have h1 := hpt 1; have h2 := hpt 2
      simp only [zero_mul, add_zero, one_mul, mul_one] at h0 h1 h2
      rw [h0, h1, h2]
      rcases (Nat.lt_succ_iff.mp hq_lt).lt_or_eq with hq0 | hq1
      · rw [Nat.lt_one_iff.mp hq0, show 0 % 3 = 0 from rfl, show (0 + 2) % 3 = 2 from rfl,
          show (0 + 2 * 2) % 3 = 1 from rfl, zero_mul, add_zero, one_mul]
        linarith [hrhs_sum u]
      · rw [hq1, show 1 % 3 = 1 from rfl, show (1 + 2) % 3 = 0 from rfl,
          show (1 + 2 * 2) % 3 = 2 from rfl, zero_mul, add_zero, one_mul]
        linarith [hrhs_sum u]
    · -- v_shift = true (SHIFT): directly apply hrhs_sum z!
      simp only [↓reduceIte]
      exact hrhs_sum z
  have hop_step : ∀ z : ZMod (3 ^ (b + 1)),
      opPrev z = (1 - p) * opPrev (2 * z) +
        p * (if ((if v_shift then z else 2 * z)).val % 3 = 1 then
          μprev (((((if v_shift then z else 2 * z)).val / 3 : ℕ) : ZMod (3 ^ b)))
        else 0) := by
    intro z
    cases v_shift
    · simp only [Bool.false_eq_true, ↓reduceIte] at opPrev ⊢
      exact markovOpP_step_eq hp0 hp1 b μprev z
    · simp only [↓reduceIte] at opPrev ⊢
      exact shiftedMarkovOpP_step_eq hp0 hp1 b μprev z
  exact congrFun (unique_contraction_step_eq hp0 hp1 b hF_step hop_step)

/-- Exact `3`-fiber marginalization for BOTH `syrMeasureP` (`TRUE`) and `shiftedSyrMeasureP` (`SHIFT`):
summing over the `3` lifts `y + c · 3^b` recovers the level-`b` measure! -/
theorem syrMeasureP_and_shifted_marginal_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : ℕ) :
    (∀ y : ZMod (3 ^ b),
      syrMeasureP p (b + 1) ((y.val : ℕ) : ZMod (3 ^ (b + 1))) +
      syrMeasureP p (b + 1) ((y.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) +
      syrMeasureP p (b + 1) ((y.val + 2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) = syrMeasureP p b y) ∧
    (∀ y : ZMod (3 ^ b),
      shiftedSyrMeasureP p (b + 1) ((y.val : ℕ) : ZMod (3 ^ (b + 1))) +
      shiftedSyrMeasureP p (b + 1) ((y.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) +
      shiftedSyrMeasureP p (b + 1) ((y.val + 2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
        shiftedSyrMeasureP p b y) := by
  induction b with
  | zero =>
      constructor
      · intro y
        have hy0 : y.val = 0 := by
          have hlt : y.val < 1 := by simpa only [pow_zero] using y.val_lt
          omega
        rw [hy0]; simp only [pow_zero, zero_add, mul_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
        have htot := syrMeasureP_sum_eq_one hp0 hp1 1
        have hsum3 : ∑ x : ZMod (3 ^ 1), syrMeasureP p 1 x =
            syrMeasureP p 1 0 + syrMeasureP p 1 1 + syrMeasureP p 1 2 := by
          have h := fiber_sum_zmod_succ 0 (syrMeasureP p 1)
          rw [h, Finset.sum_eq_single (0 : ZMod (3 ^ 0))]
          · simp
          · intro b _ hb; exact (hb (Subsingleton.elim (α := ZMod 1) b 0)).elim
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        have h0eq : syrMeasureP p 0 y = 1 := rfl
        rw [h0eq]; linarith
      · intro y
        have hy0 : y.val = 0 := by
          have hlt : y.val < 1 := by simpa only [pow_zero] using y.val_lt
          omega
        rw [hy0]; simp only [pow_zero, zero_add, mul_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
        have htot : ∑ x : ZMod (3 ^ 1), shiftedSyrMeasureP p 1 x = 1 := by
          have hstep : ∑ x : ZMod (3 ^ 1), shiftedSyrMeasureP p 1 x =
              (1 - p) * ∑ x : ZMod (3 ^ 1), shiftedSyrMeasureP p 1 (2 * x) +
              p * ∑ x : ZMod (3 ^ 1),
                if x.val % 3 = 1 then shiftedSyrMeasureP p 0 ((x.val / 3 : ℕ) : ZMod (3 ^ 0)) else 0 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => shiftedSyrMeasureP_step_eq hp0 hp1 0 x
          have h2 : ∑ x : ZMod (3 ^ 1), shiftedSyrMeasureP p 1 (2 * x) =
              ∑ x : ZMod (3 ^ 1), shiftedSyrMeasureP p 1 x := by
            let e2 : ZMod (3 ^ 1) ≃ ZMod (3 ^ 1) :=
              { toFun := fun x => 2 * x
                invFun := fun y => inv2ModThreePow 1 * y
                left_inv := fun x => by
                  dsimp only; rw [← mul_assoc, mul_comm (inv2ModThreePow 1) 2,
                    two_mul_inv2ModThreePow, one_mul]
                right_inv := fun y => by
                  dsimp only; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul] }
            exact Fintype.sum_equiv e2 _ _ fun _ => rfl
          have h1 : ∑ x : ZMod (3 ^ 1),
              (if x.val % 3 = 1 then shiftedSyrMeasureP p 0 ((x.val / 3 : ℕ) : ZMod (3 ^ 0)) else 0) = 1 := by
            rw [Finset.sum_eq_single (1 : ZMod (3 ^ 1))]
            · have h1v : (1 : ZMod (3 ^ 1)).val = 1 := by decide
              rw [h1v]; rfl
            · intro x _ hx
              have hxne : x.val % 3 ≠ 1 := by
                intro h; apply hx; apply ZMod.val_injective
                have hlt := x.val_lt; have h1v : (1 : ZMod (3 ^ 1)).val = 1 := by decide
                omega
              simp only [hxne, ↓reduceIte]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [h2, h1] at hstep; nlinarith
        have hsum3 : ∑ x : ZMod (3 ^ 1), shiftedSyrMeasureP p 1 x =
            shiftedSyrMeasureP p 1 0 + shiftedSyrMeasureP p 1 1 + shiftedSyrMeasureP p 1 2 := by
          have h := fiber_sum_zmod_succ 0 (shiftedSyrMeasureP p 1)
          rw [h, Finset.sum_eq_single (0 : ZMod (3 ^ 0))]
          · simp
          · intro b _ hb; exact (hb (Subsingleton.elim (α := ZMod 1) b 0)).elim
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        have h0eq : shiftedSyrMeasureP p 0 y = 1 := rfl
        rw [h0eq]; linarith
  | succ b ih =>
      constructor
      · have h := fiber_sum_markovOpP_gen hp0 hp1 false b (syrMeasureP p (b + 1)) (syrMeasureP p b)
          (fun x => by
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact markovOpP_step_eq hp0 hp1 (b + 1) (syrMeasureP p (b + 1)) x)
          ih.1
        dsimp only at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hm1 : markovOpP p (b + 1) (syrMeasureP p (b + 1)) = syrMeasureP p (b + 2) :=
          markovOpP_syrMeasureP hp0 hp1 (b + 1)
        have hm0 : markovOpP p b (syrMeasureP p b) = syrMeasureP p (b + 1) :=
          markovOpP_syrMeasureP hp0 hp1 b
        rw [hm1, hm0] at h; exact h
      · have h := fiber_sum_markovOpP_gen hp0 hp1 true b (shiftedSyrMeasureP p (b + 1)) (shiftedSyrMeasureP p b)
          (fun x => by
            simp only [↓reduceIte]
            exact shiftedMarkovOpP_step_eq hp0 hp1 (b + 1) (shiftedSyrMeasureP p (b + 1)) x)
          ih.2
        dsimp only at h
        simp only [↓reduceIte] at h
        rw [shiftedMarkovOpP_shiftedSyrMeasureP, shiftedMarkovOpP_shiftedSyrMeasureP] at h
        exact h

private theorem shellDiff3_pythagoras_and_zero_fiber (b : ℕ)
    (μ : ZMod (3 ^ (b + 1)) → ℝ) (μprev : ZMod (3 ^ b) → ℝ)
    (hmarg : ∀ y : ZMod (3 ^ b),
      μ ((y.val : ℕ) : ZMod (3 ^ (b + 1))) +
      μ ((y.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) +
      μ ((y.val + 2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) = μprev y) :
    (∀ x : ZMod (3 ^ (b + 1)),
      shellDiff3 b μ μprev x +
      shellDiff3 b μ μprev (x + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) +
      shellDiff3 b μ μprev (x + ((2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) = 0) ∧
    (((3 ^ (b + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (b + 1)), (shellDiff3 b μ μprev x) ^ 2 =
      ((3 ^ (b + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (b + 1)), (μ x) ^ 2 -
        ((3 ^ b : ℕ) : ℝ) * ∑ y : ZMod (3 ^ b), (μprev y) ^ 2) := by
  have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
  constructor
  · intro x
    set y : ZMod (3 ^ b) := ((x.val : ℕ) : ZMod (3 ^ b))
    have hy_val : y.val = x.val % 3 ^ b := by rw [ZMod.val_natCast]
    set q := x.val / 3 ^ b
    have hq_lt : q < 3 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h3p]; exact x.val_lt)
    have hpt : ∀ c : ℕ, x + ((c * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
        ((y.val + ((q + c) % 3) * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
      intro c
      have hc : x + ((c * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
          ((x.val + c * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, hy_val]
      have hdm1 := Nat.div_add_mod x.val (3 ^ b)
      have hdm2 := Nat.div_add_mod (q + c) 3
      have heq : x.val + c * 3 ^ b =
          x.val % 3 ^ b + ((q + c) % 3) * 3 ^ b + 3 ^ (b + 1) * ((q + c) / 3) := by
        calc x.val + c * 3 ^ b
            = (3 ^ b * q + x.val % 3 ^ b) + c * 3 ^ b := congrArg (· + c * 3 ^ b) hdm1.symm
          _ = x.val % 3 ^ b + (q + c) * 3 ^ b := by ring
          _ = x.val % 3 ^ b + (3 * ((q + c) / 3) + (q + c) % 3) * 3 ^ b := by rw [hdm2]
          _ = x.val % 3 ^ b + ((q + c) % 3) * 3 ^ b + (3 * 3 ^ b) * ((q + c) / 3) := by ring
          _ = x.val % 3 ^ b + ((q + c) % 3) * 3 ^ b + 3 ^ (b + 1) * ((q + c) / 3) := by rw [← h3p]
      rw [heq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    have hlift_eq : ∀ c : ℕ, lift3 b μprev (x + ((c * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) =
        (1 / 3 : ℝ) * μprev y := by
      intro c; unfold lift3; rw [hpt c]
      congr 2
      have hlt : y.val + ((q + c) % 3) * 3 ^ b < 3 ^ (b + 1) := by
        have hc1 : ((q + c) % 3 + 1) * 3 ^ b ≤ 3 * 3 ^ b :=
          Nat.mul_le_mul_right _ (Nat.mod_lt _ (by decide))
        nlinarith [y.val_lt, h3p]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      apply ZMod.val_injective
      rw [ZMod.val_natCast, add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.val_lt]
    have hx0 : x = ((y.val + (q % 3) * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
      have h := hpt 0; simp only [zero_mul, Nat.cast_zero, add_zero] at h; exact h
    have hx1 : x + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
        ((y.val + ((q + 1) % 3) * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
      have h := hpt 1; simp only [one_mul] at h; exact h
    have hx2 : x + ((2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
        ((y.val + ((q + 2) % 3) * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := hpt 2
    have hsum_μ : μ x + μ (x + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) +
        μ (x + ((2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) = μprev y := by
      conv_lhs => arg 1; arg 1; rw [hx0]
      rw [hx1, hx2]
      have hmy := hmarg y
      have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by
        rcases (Nat.lt_succ_iff.mp hq_lt).lt_or_eq with hlt2 | h2
        · rcases (Nat.lt_succ_iff.mp hlt2).lt_or_eq with hlt1 | h1
          · exact Or.inl (Nat.lt_one_iff.mp hlt1)
          · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
      rcases hq_cases with hq | hq | hq
      · rw [hq, show 0 % 3 = 0 from rfl, show (0 + 1) % 3 = 1 from rfl,
          show (0 + 2) % 3 = 2 from rfl, zero_mul, add_zero, one_mul]; exact hmy
      · rw [hq, show 1 % 3 = 1 from rfl, show (1 + 1) % 3 = 2 from rfl,
          show (1 + 2) % 3 = 0 from rfl, zero_mul, add_zero, one_mul]; linarith
      · rw [hq, show 2 % 3 = 2 from rfl, show (2 + 1) % 3 = 0 from rfl,
          show (2 + 2) % 3 = 1 from rfl, zero_mul, add_zero, one_mul]; linarith
    unfold shellDiff3
    have hl0 := hlift_eq 0; have hl1 := hlift_eq 1; have hl2 := hlift_eq 2
    simp only [zero_mul, Nat.cast_zero, add_zero, one_mul] at hl0 hl1 hl2
    rw [hl0, hl1, hl2]; linarith
  · rw [fiber_sum_zmod_succ b (fun x => (shellDiff3 b μ μprev x) ^ 2),
      fiber_sum_zmod_succ b (fun x => (μ x) ^ 2)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hl : ∀ c : ℕ, c < 3 → lift3 b μprev ((y.val + c * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
        (1 / 3 : ℝ) * μprev y := by
      intro c hc; unfold lift3; congr 2
      have hlt : y.val + c * 3 ^ b < 3 ^ (b + 1) := by
        have hc1 : (c + 1) * 3 ^ b ≤ 3 * 3 ^ b := Nat.mul_le_mul_right _ hc
        nlinarith [y.val_lt, h3p]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      apply ZMod.val_injective
      rw [ZMod.val_natCast, add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.val_lt]
    have hl0 := hl 0 (by decide); have hl1 := hl 1 (by decide); have hl2 := hl 2 (by decide)
    simp only [zero_mul, add_zero, one_mul] at hl0 hl1 hl2
    unfold shellDiff3
    rw [hl0, hl1, hl2, show ((3 ^ (b + 1) : ℕ) : ℝ) = 3 * ((3 ^ b : ℕ) : ℝ) by rw [h3p]; push_cast; rfl]
    have hmy := hmarg y
    set a0 := μ ((y.val : ℕ) : ZMod (3 ^ (b + 1)))
    set a1 := μ ((y.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))
    set a2 := μ ((y.val + 2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))
    rw [← hmy]; ring

/-- **EXACT AMPLIFICATION CONE & SHARP GLOBAL RANGE OF `tFourParsevalKernel p θ` (`[JC1A]`)**:
For EVERY `p ∈ (0, 1)` and EVERY `θ : ℝ`:
1. **`tFourParsevalKernel p θ > apCriticalityLambda 3 p ↔ Real.cos θ > (1 - p)^2`**,
2. **`3 p^2 / (1 + (1 - p)^2) ≤ tFourParsevalKernel p θ ≤ 3 (1 + (1 - p)^2) / (2 - p)^2`**! -/
theorem tFourParsevalKernel_cone_iff_and_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (θ : ℝ) :
    (apCriticalityLambda 3 p < tFourParsevalKernel p θ ↔ (1 - p) ^ 2 < Real.cos θ) ∧
    (3 * p ^ 2 / (1 + (1 - p) ^ 2) ≤ tFourParsevalKernel p θ ∧
     tFourParsevalKernel p θ ≤ 3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2) := by
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h2p : 0 < 2 - p := by linarith
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hden_pos : 0 < 1 - 2 * r ^ 2 * Real.cos θ + r ^ 4 := by
    have h1 : 0 < (1 - r ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
    have h2 : 2 * r ^ 2 * Real.cos θ ≤ 2 * r ^ 2 := by nlinarith
    linarith [show (1 - r ^ 2) ^ 2 = 1 - 2 * r ^ 2 + r ^ 4 by ring]
  refine ⟨?_, ?_, ?_⟩
  · rw [← tFourParsevalKernel_eq_lambda_add_multLogKernel hp0 hp1 θ]
    have hiff : apCriticalityLambda 3 p < apCriticalityLambda 3 p + multLogKernel p θ ↔
        0 < multLogKernel p θ := by constructor <;> intro h <;> linarith
    rw [hiff]; unfold multLogKernel
    have hc_pos : 0 < 6 * p * (1 - p) ^ 2 / (2 - p) := by positivity
    have hden' : 0 < 1 + (1 - p) ^ 4 - 2 * (1 - p) ^ 2 * Real.cos θ := by
      dsimp only [r] at hden_pos; linarith
    rw [mul_pos_iff_of_pos_left hc_pos, div_pos_iff_of_pos_right hden']
    constructor <;> intro h <;> linarith
  · unfold tFourParsevalKernel
    have h1r2 : 0 < 1 + (1 - p) ^ 2 := by positivity
    rw [div_le_div_iff₀ h1r2 hden_pos]
    have hdiff : 3 * p ^ 2 * (1 + r ^ 2) * (1 + r ^ 2) - 3 * p ^ 2 * (1 - 2 * r ^ 2 * Real.cos θ + r ^ 4) =
        6 * p ^ 2 * r ^ 2 * (1 + Real.cos θ) := by ring
    dsimp only [r] at hdiff ⊢
    have hnn : 0 ≤ 6 * p ^ 2 * (1 - p) ^ 2 * (1 + Real.cos θ) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  · unfold tFourParsevalKernel
    rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos h2p)]
    have hden_lb : p ^ 2 * (2 - p) ^ 2 ≤ 1 - 2 * r ^ 2 * Real.cos θ + r ^ 4 := by
      have h1 : p ^ 2 * (2 - p) ^ 2 = 1 - 2 * r ^ 2 + r ^ 4 := by dsimp only [r]; ring
      nlinarith [sq_pos_of_pos hr0]
    have hnum_pos : 0 < 3 * (1 + (1 - p) ^ 2) := by positivity
    dsimp only [r] at hden_lb ⊢
    nlinarith

/-- **PURE-SHELL `T_4`-ORBIT PARSEVAL IDENTITY, EXACT `3`-DIVISIBILITY ANNIHILATION, POSITIVITY, &
UNIFORM RATIO SANDWICH (`[JC1A]`, ALL `p ∈ (0, 1)`, ALL `b : ℕ`, BOTH `TRUE` & `SHIFT`!)**:
For EVERY `p ∈ (0, 1)` and EVERY `b : ℕ`, setting `δ_b := shellDiff3 b (syrMeasureP p (b + 1)) (syrMeasureP p b)`
and `δ̃_b := shellDiff3 b (shiftedSyrMeasureP p (b + 1)) (shiftedSyrMeasureP p b)`:
1. **`3 ∣ ω.val ⇒ dft3 (b + 1) (tFourVec (b + 1) δ_b) ω = 0`** (and identically for `δ̃_b`),
2. **`shellL2P p (b + 1) = ∑_{ω ∈ (ℤ/3^(b+1) ℤ)^×} ‖dft3 (b + 1) (tFourVec (b + 1) δ_b) ω‖^2 · tFourParsevalKernel p (2π ω / 3^(b+1))`**
   (and identically for `shiftedShellL2P p (b + 1)` with `δ̃_b`!),
3. **Unconditional Positivity**: `0 < shellL2P p b` AND `0 < shiftedShellL2P p b`,
   with exact pure-shell probability measure `ν_b(ω) := ‖dft3 (b + 1) (tFourVec (b + 1) δ_b) ω‖^2 / shellL2P p b`
   satisfying `∑_{ω ∈ (ℤ/3^(b+1) ℤ)^×} ν_b(ω) = 1` and
   **`shellL2P p (b + 1) / shellL2P p b = ∑_{ω ∈ (ℤ/3^(b+1) ℤ)^×} ν_b(ω) · tFourParsevalKernel p (2π ω / 3^(b+1))`**!
4. **Uniform Pure-Shell Ratio Sandwich**:
   `(3 p^2 / (1 + (1 - p)^2)) · shellL2P p b ≤ shellL2P p (b + 1) ≤ (3 (1 + (1 - p)^2) / (2 - p)^2) · shellL2P p b`
   (and identically for `shiftedShellL2P`; specializing at `p = 1/2` to **`(3 / 5) · shellL2 b ≤ shellL2 (b + 1)`** ∀ `b : ℕ`!)! -/
theorem pure_shell_tFour_parseval_and_amplification_cone {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ b : ℕ,
      let δ := shellDiff3 b (syrMeasureP p (b + 1)) (syrMeasureP p b)
      let δs := shellDiff3 b (shiftedSyrMeasureP p (b + 1)) (shiftedSyrMeasureP p b)
      let U := (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω => ω.val % 3 ≠ 0)
      (∀ ω : ZMod (3 ^ (b + 1)), ω.val % 3 = 0 →
        dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω = 0 ∧
        dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω = 0) ∧
      (shellL2P p (b + 1) = ∑ ω ∈ U,
        ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (ω.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))) ∧
      (shiftedShellL2P p (b + 1) = ∑ ω ∈ U,
        ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (ω.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))) ∧
      (0 < shellL2P p b ∧ 0 < shiftedShellL2P p b) ∧
      (∑ ω ∈ U, ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω‖ ^ 2 / shellL2P p b = 1) ∧
      (shellL2P p (b + 1) / shellL2P p b = ∑ ω ∈ U,
        (‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω‖ ^ 2 / shellL2P p b) *
          tFourParsevalKernel p (2 * Real.pi * (ω.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))) ∧
      (3 * p ^ 2 / (1 + (1 - p) ^ 2) * shellL2P p b ≤ shellL2P p (b + 1) ∧
       shellL2P p (b + 1) ≤ 3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2 * shellL2P p b)) ∧
    (∀ b : ℕ, (3 / 5 : ℝ) * shellL2 b ≤ shellL2 (b + 1)) := by
  have hparseval_real : ∀ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
      ∑ η : ZMod (3 ^ m), ‖dft3 m (fun a => (f a : ℂ)) η‖ ^ 2 =
        ((3 ^ m : ℕ) : ℝ) * ∑ a : ZMod (3 ^ m), (f a) ^ 2 := by
    intro m f
    have h0 := markovOpP_l2_eq_tFour_parseval hp0 hp1 m (fun y =>
      f ((Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle m).2.1).symm y))
    -- Wait: simpler direct 10-line Parseval via e3 orthogonality!
    have hC : ((∑ η : ZMod (3 ^ m), ‖dft3 m (fun a => (f a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) =
        (((3 ^ m : ℕ) : ℝ) * ∑ a : ZMod (3 ^ m), (f a) ^ 2 : ℝ) := by
      have hstar : ∀ η : ZMod (3 ^ m),
          starRingEnd ℂ (dft3 m (fun a => (f a : ℂ)) η) = dft3 m (fun a => (f a : ℂ)) (-η) := by
        intro η; unfold dft3; rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, Complex.conj_ofReal, e3_conj]; congr 2; ring
      have hns : ∀ η : ZMod (3 ^ m),
          ((‖dft3 m (fun a => (f a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) =
            dft3 m (fun a => (f a : ℂ)) (-η) * dft3 m (fun a => (f a : ℂ)) η := by
        intro η; rw [← hstar η, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_sum]; simp_rw [hns]
      have hinv : ∀ x : ZMod (3 ^ m), ∑ η : ZMod (3 ^ m), e3 m (η * x) =
          if x = 0 then ((3 ^ m : ℕ) : ℂ) else 0 := by
        intro x
        by_cases hx : x = 0
        · subst hx; simp [ZMod.card]
        · simp only [hx, ↓reduceIte]
          have hne1 : e3 m x ≠ 1 := e3_ne_one_of_ne_zero hx
          have hsh : e3 m x * ∑ η : ZMod (3 ^ m), e3 m (η * x) = ∑ η : ZMod (3 ^ m), e3 m (η * x) := by
            rw [Finset.mul_sum]
            refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun η => ?_
            have he : (Equiv.addRight 1 : ZMod (3 ^ m) ≃ ZMod (3 ^ m)) η = η + 1 := rfl
            rw [he, ← e3_add]; congr 1; ring
          exact (mul_eq_zero.mp (by linear_combination hsh : (e3 m x - 1) * _ = 0)).resolve_left
            (sub_ne_zero.mpr hne1)
      have hexp :
          ∑ η : ZMod (3 ^ m), dft3 m (fun a => (f a : ℂ)) (-η) * dft3 m (fun a => (f a : ℂ)) η =
          ∑ a : ZMod (3 ^ m), ∑ b : ZMod (3 ^ m),
            (f a : ℂ) * (f b : ℂ) * ∑ η : ZMod (3 ^ m), e3 m (η * (b - a)) := by
        have hpt : ∀ η : ZMod (3 ^ m),
            dft3 m (fun a => (f a : ℂ)) (-η) * dft3 m (fun a => (f a : ℂ)) η =
            ∑ a : ZMod (3 ^ m), ∑ b : ZMod (3 ^ m),
              (f a : ℂ) * (f b : ℂ) * e3 m (η * (b - a)) := by
          intro η; unfold dft3; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have he : e3 m (-η * a) * e3 m (η * b) = e3 m (η * (b - a)) := by
            rw [← e3_add]; congr 1; ring
          calc (f a : ℂ) * e3 m (-η * a) * ((f b : ℂ) * e3 m (η * b))
              = (f a : ℂ) * (f b : ℂ) * (e3 m (-η * a) * e3 m (η * b)) := by ring
            _ = _ := by rw [he]
        simp_rw [hpt]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
      rw [hexp]; simp_rw [hinv]
      have hcoll :
          ∑ a : ZMod (3 ^ m), ∑ b : ZMod (3 ^ m),
            (f a : ℂ) * (f b : ℂ) * (if b - a = 0 then ((3 ^ m : ℕ) : ℂ) else 0) =
          ((3 ^ m : ℕ) : ℂ) * ∑ a : ZMod (3 ^ m), ((f a) ^ 2 : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp only [sub_self, ↓reduceIte]; ring
        · intro b _ hne; simp only [sub_ne_zero.mpr hne, ↓reduceIte, mul_zero]
        · intro h; exact (h (Finset.mem_univ a)).elim
      rw [hcoll, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ => by push_cast; rfl
    exact_mod_cast hC
  -- Prove exact parseval + sandwich for every b : ℕ!
  have hcore : ∀ b : ℕ,
      let δ := shellDiff3 b (syrMeasureP p (b + 1)) (syrMeasureP p b)
      let δs := shellDiff3 b (shiftedSyrMeasureP p (b + 1)) (shiftedSyrMeasureP p b)
      let U := (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω => ω.val % 3 ≠ 0)
      (∀ ω : ZMod (3 ^ (b + 1)), ω.val % 3 = 0 →
        dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω = 0 ∧
        dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω = 0) ∧
      (∑ ω ∈ U, ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω‖ ^ 2 = shellL2P p b) ∧
      (∑ ω ∈ U, ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω‖ ^ 2 = shiftedShellL2P p b) ∧
      (shellL2P p (b + 1) = ∑ ω ∈ U,
        ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (ω.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))) ∧
      (shiftedShellL2P p (b + 1) = ∑ ω ∈ U,
        ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (ω.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))) := by
    intro b
    dsimp only
    let δ := shellDiff3 b (syrMeasureP p (b + 1)) (syrMeasureP p b)
    let δs := shellDiff3 b (shiftedSyrMeasureP p (b + 1)) (shiftedSyrMeasureP p b)
    let U := (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω => ω.val % 3 ≠ 0)
    have hmarg_b := syrMeasureP_and_shifted_marginal_eq hp0 hp1 b
    have hmarg_b1 := syrMeasureP_and_shifted_marginal_eq hp0 hp1 (b + 1)
    have hpyth_t := shellDiff3_pythagoras_and_zero_fiber b (syrMeasureP p (b + 1)) (syrMeasureP p b) hmarg_b.1
    have hpyth_s := shellDiff3_pythagoras_and_zero_fiber b (shiftedSyrMeasureP p (b + 1))
      (shiftedSyrMeasureP p b) hmarg_b.2
    have hpyth_t1 := shellDiff3_pythagoras_and_zero_fiber (b + 1) (syrMeasureP p (b + 2))
      (syrMeasureP p (b + 1)) hmarg_b1.1
    have hpyth_s1 := shellDiff3_pythagoras_and_zero_fiber (b + 1) (shiftedSyrMeasureP p (b + 2))
      (shiftedSyrMeasureP p (b + 1)) hmarg_b1.2
    have hdiv3 : ∀ ω : ZMod (3 ^ (b + 1)), ω.val % 3 = 0 →
        dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω = 0 ∧
        dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω = 0 := fun ω hω =>
      ⟨dft3_tFourVec_eq_zero_of_dvd_three b δ hpyth_t.1 ω hω,
       dft3_tFourVec_eq_zero_of_dvd_three b δs hpyth_s.1 ω hω⟩
    have hsum_t : ∑ ω ∈ U, ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω‖ ^ 2 = shellL2P p b := by
      have hsub : ∑ ω ∈ U, ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω‖ ^ 2 =
          ∑ ω : ZMod (3 ^ (b + 1)), ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω‖ ^ 2 := by
        refine Finset.sum_subset (Finset.subset_univ U) fun ω _ hω => ?_
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hω
        rw [(hdiv3 ω hω).1, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      rw [hsub, hparseval_real]
      let eT4 := Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 1)).2.1
      rw [Fintype.sum_equiv eT4 (fun a => (tFourVec (b + 1) δ a) ^ 2) (fun x => (δ x) ^ 2) (fun _ => rfl)]
      exact hpyth_t.2
    have hsum_s : ∑ ω ∈ U, ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω‖ ^ 2 =
        shiftedShellL2P p b := by
      have hsub : ∑ ω ∈ U, ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω‖ ^ 2 =
          ∑ ω : ZMod (3 ^ (b + 1)), ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω‖ ^ 2 := by
        refine Finset.sum_subset (Finset.subset_univ U) fun ω _ hω => ?_
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hω
        rw [(hdiv3 ω hω).2, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      rw [hsub, hparseval_real]
      let eT4 := Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 1)).2.1
      rw [Fintype.sum_equiv eT4 (fun a => (tFourVec (b + 1) δs a) ^ 2) (fun x => (δs x) ^ 2) (fun _ => rfl)]
      exact hpyth_s.2
    have hop_t : markovOpP p (b + 1) δ = shellDiff3 (b + 1) (syrMeasureP p (b + 2)) (syrMeasureP p (b + 1)) := by
      have hm2 : markovOpP p (b + 1) (syrMeasureP p (b + 1)) = syrMeasureP p (b + 2) :=
        markovOpP_syrMeasureP hp0 hp1 (b + 1)
      have hm1 : markovOpP p b (syrMeasureP p b) = syrMeasureP p (b + 1) :=
        markovOpP_syrMeasureP hp0 hp1 b
      have hδ : δ = fun x => syrMeasureP p (b + 1) x - lift3 b (syrMeasureP p b) x := rfl
      rw [hδ, markovOpP_sub, markovOpP_lift3_comm hp0 hp1 b, hm2, hm1]; rfl
    have hop_s : shiftedMarkovOpP p (b + 1) δs =
        shellDiff3 (b + 1) (shiftedSyrMeasureP p (b + 2)) (shiftedSyrMeasureP p (b + 1)) := by
      have hδs : δs = fun x => shiftedSyrMeasureP p (b + 1) x - lift3 b (shiftedSyrMeasureP p b) x := rfl
      rw [hδs, shiftedMarkovOpP_sub, shiftedMarkovOpP_lift3_comm hp0 hp1 b,
        shiftedMarkovOpP_shiftedSyrMeasureP, shiftedMarkovOpP_shiftedSyrMeasureP]; rfl
    have hpars_t : shellL2P p (b + 1) = ∑ ω ∈ U,
        ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (ω.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) := by
      have h1 := markovOpP_l2_eq_tFour_parseval hp0 hp1 (b + 1) δ
      rw [hop_t, hpyth_t1.2] at h1
      change shellL2P p (b + 1) = _ at h1
      rw [h1]
      refine (Finset.sum_subset (Finset.subset_univ U) fun ω _ hω => ?_).symm
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hω
      rw [(hdiv3 ω hω).1, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    have hpars_s : shiftedShellL2P p (b + 1) = ∑ ω ∈ U,
        ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (ω.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) := by
      have h1 := shiftedMarkovOpP_l2_eq_tFour_parseval hp0 hp1 (b + 1) δs
      rw [hop_s, hpyth_s1.2] at h1
      change shiftedShellL2P p (b + 1) = _ at h1
      rw [h1]
      refine (Finset.sum_subset (Finset.subset_univ U) fun ω _ hω => ?_).symm
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hω
      rw [(hdiv3 ω hω).2, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact ⟨hdiv3, hsum_t, hsum_s, hpars_t, hpars_s⟩
  -- Prove strict positivity 0 < shellL2P p b ∧ 0 < shiftedShellL2P p b for ALL b : ℕ by induction!
  have hpos : ∀ b : ℕ, 0 < shellL2P p b ∧ 0 < shiftedShellL2P p b := by
    intro b
    induction b with
    | zero =>
        -- At b = 0: μ_1(0) = 0 and ∑ μ_1 = 1 ⇒ 3 ∑ μ_1^2 ≥ 3/2 > 1 = syrL2P p 0!
        have h0_t : syrL2P p 0 = 1 := by
          unfold syrL2P; simp only [pow_zero, Nat.cast_one, one_mul]
          rw [Finset.sum_eq_single (0 : ZMod (3 ^ 0))]
          · change (1 : ℝ) ^ 2 = 1; norm_num
          · intro y _ hy; exact (hy (Subsingleton.elim (α := ZMod 1) y 0)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h0_s : shiftedSyrL2P p 0 = 1 := by
          unfold shiftedSyrL2P; simp only [pow_zero, Nat.cast_one, one_mul]
          rw [Finset.sum_eq_single (0 : ZMod (3 ^ 0))]
          · change (1 : ℝ) ^ 2 = 1; norm_num
          · intro y _ hy; exact (hy (Subsingleton.elim (α := ZMod 1) y 0)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hcs3 : ∀ f : ZMod (3 ^ 1) → ℝ, f 0 = 0 → f 0 + f 1 + f 2 = 1 →
            1 < (3 : ℝ) * (f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2) := by
          intro f hf0 hsum
          rw [hf0] at hsum ⊢
          have hsq : 0 ≤ (f 1 - f 2) ^ 2 := sq_nonneg _
          nlinarith
        have ht_sum : syrMeasureP p 1 0 + syrMeasureP p 1 1 + syrMeasureP p 1 2 = 1 := by
          have hm := (syrMeasureP_and_shifted_marginal_eq hp0 hp1 0).1 0
          simp only [ZMod.val_zero, pow_zero, zero_add, mul_one, Nat.cast_zero, Nat.cast_one,
            Nat.cast_ofNat] at hm
          exact hm
        have hs_sum : shiftedSyrMeasureP p 1 0 + shiftedSyrMeasureP p 1 1 + shiftedSyrMeasureP p 1 2 = 1 := by
          have hm := (syrMeasureP_and_shifted_marginal_eq hp0 hp1 0).2 0
          simp only [ZMod.val_zero, pow_zero, zero_add, mul_one, Nat.cast_zero, Nat.cast_one,
            Nat.cast_ofNat] at hm
          exact hm
        have ht_0 : syrMeasureP p 1 0 = 0 := syrMeasureP_mod3_zero_eq_zero p 0 0 (by decide)
        have hs_0 : shiftedSyrMeasureP p 1 0 = 0 := by
          unfold shiftedSyrMeasureP
          have hzero : ∀ j ∈ Finset.range (2 * 3 ^ 0),
              p * (1 - p) ^ j * (if ((2 : ZMod (3 ^ 1)) ^ j * 0).val % 3 = 1 then
                shiftedSyrMeasureP p 0 (((((2 : ZMod (3 ^ 1)) ^ j * 0).val / 3 : ℕ) : ZMod (3 ^ 0)))
              else 0) = 0 := by
            intro j _
            rw [mul_zero, ZMod.val_zero]
            simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte, mul_zero]
          rw [Finset.sum_eq_zero hzero, mul_zero]
        have hsum_sq_eq : ∀ f : ZMod (3 ^ 1) → ℝ,
            ∑ x : ZMod (3 ^ 1), (f x) ^ 2 = (f 0) ^ 2 + (f 1) ^ 2 + (f 2) ^ 2 := by
          intro f
          rw [fiber_sum_zmod_succ 0 (fun x => (f x) ^ 2), Finset.sum_eq_single (0 : ZMod (3 ^ 0))]
          · simp
          · intro y _ hy; exact (hy (Subsingleton.elim (α := ZMod 1) y 0)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h3_1 : ((3 ^ (0 + 1) : ℕ) : ℝ) = 3 := by norm_num
        constructor
        · unfold shellL2P; rw [h0_t]; unfold syrL2P; rw [hsum_sq_eq, h3_1]
          linarith [hcs3 _ ht_0 ht_sum]
        · unfold shiftedShellL2P; rw [h0_s]; unfold shiftedSyrL2P; rw [hsum_sq_eq, h3_1]
          linarith [hcs3 _ hs_0 hs_sum]
    | succ b ih =>
        obtain ⟨_, hst, hss, hpt, hps⟩ := hcore b
        have hlb_pos : 0 < 3 * p ^ 2 / (1 + (1 - p) ^ 2) := by positivity
        have hgt_t : 3 * p ^ 2 / (1 + (1 - p) ^ 2) * shellL2P p b ≤ shellL2P p (b + 1) := by
          rw [hpt, ← hst, Finset.mul_sum]
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (tFourParsevalKernel_cone_iff_and_bounds hp0 hp1 _).2.1 (sq_nonneg _)
        have hgt_s : 3 * p ^ 2 / (1 + (1 - p) ^ 2) * shiftedShellL2P p b ≤ shiftedShellL2P p (b + 1) := by
          rw [hps, ← hss, Finset.mul_sum]
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (tFourParsevalKernel_cone_iff_and_bounds hp0 hp1 _).2.1 (sq_nonneg _)
        exact ⟨lt_of_lt_of_le (mul_pos hlb_pos ih.1) hgt_t,
               lt_of_lt_of_le (mul_pos hlb_pos ih.2) hgt_s⟩
  have hall_b : ∀ b : ℕ,
      let δ := shellDiff3 b (syrMeasureP p (b + 1)) (syrMeasureP p b)
      let δs := shellDiff3 b (shiftedSyrMeasureP p (b + 1)) (shiftedSyrMeasureP p b)
      let U := (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω => ω.val % 3 ≠ 0)
      (∀ ω : ZMod (3 ^ (b + 1)), ω.val % 3 = 0 →
        dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω = 0 ∧
        dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω = 0) ∧
      (shellL2P p (b + 1) = ∑ ω ∈ U,
        ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (ω.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))) ∧
      (shiftedShellL2P p (b + 1) = ∑ ω ∈ U,
        ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (ω.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))) ∧
      (0 < shellL2P p b ∧ 0 < shiftedShellL2P p b) ∧
      (∑ ω ∈ U, ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω‖ ^ 2 / shellL2P p b = 1) ∧
      (shellL2P p (b + 1) / shellL2P p b = ∑ ω ∈ U,
        (‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω‖ ^ 2 / shellL2P p b) *
          tFourParsevalKernel p (2 * Real.pi * (ω.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))) ∧
      (3 * p ^ 2 / (1 + (1 - p) ^ 2) * shellL2P p b ≤ shellL2P p (b + 1) ∧
       shellL2P p (b + 1) ≤ 3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2 * shellL2P p b) := by
    intro b; dsimp only
    obtain ⟨hdiv3, hst, _, hpt, hps⟩ := hcore b
    obtain ⟨hpt_pos, hps_pos⟩ := hpos b
    refine ⟨hdiv3, hpt, hps, ⟨hpt_pos, hps_pos⟩, ?_, ?_, ?_, ?_⟩
    · rw [← Finset.sum_div, hst, div_self hpt_pos.ne']
    · rw [hpt, Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => by ring
    · rw [hpt, ← hst, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (tFourParsevalKernel_cone_iff_and_bounds hp0 hp1 _).2.1 (sq_nonneg _)
    · rw [hpt, ← hst, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (tFourParsevalKernel_cone_iff_and_bounds hp0 hp1 _).2.2 (sq_nonneg _)
  refine ⟨hall_b, ?_⟩
  intro b
  -- Specialize the lower sandwich at p = 1/2 (level b + 1, since shellL2P (1/2) (b + 1) = shellL2 b)!
  have h12_0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h12_1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hm := syrMeasureP_and_shifted_marginal_eq h12_0 h12_1 (b + 1)
  have hm1 := syrMeasureP_and_shifted_marginal_eq h12_0 h12_1 (b + 2)
  have hpyth := shellDiff3_pythagoras_and_zero_fiber (b + 1) (syrMeasureP (1 / 2) (b + 2))
    (syrMeasureP (1 / 2) (b + 1)) hm.1
  have hpyth1 := shellDiff3_pythagoras_and_zero_fiber (b + 2) (syrMeasureP (1 / 2) (b + 3))
    (syrMeasureP (1 / 2) (b + 2)) hm1.1
  let δ := shellDiff3 (b + 1) (syrMeasureP (1 / 2) (b + 2)) (syrMeasureP (1 / 2) (b + 1))
  have hop : markovOpP (1 / 2) (b + 2) δ =
      shellDiff3 (b + 2) (syrMeasureP (1 / 2) (b + 3)) (syrMeasureP (1 / 2) (b + 2)) := by
    have hm2 : markovOpP (1 / 2) (b + 2) (syrMeasureP (1 / 2) (b + 2)) = syrMeasureP (1 / 2) (b + 3) :=
      markovOpP_syrMeasureP h12_0 h12_1 (b + 2)
    have hm0 : markovOpP (1 / 2) (b + 1) (syrMeasureP (1 / 2) (b + 1)) = syrMeasureP (1 / 2) (b + 2) :=
      markovOpP_syrMeasureP h12_0 h12_1 (b + 1)
    have hδ : δ = fun x => syrMeasureP (1 / 2) (b + 2) x - lift3 (b + 1) (syrMeasureP (1 / 2) (b + 1)) x := rfl
    rw [hδ, markovOpP_sub, markovOpP_lift3_comm h12_0 h12_1 (b + 1), hm2, hm0]; rfl
  have hpars := markovOpP_l2_eq_tFour_parseval h12_0 h12_1 (b + 2) δ
  rw [hop, hpyth1.2] at hpars
  have hsum_δ : ∑ η : ZMod (3 ^ (b + 2)), ‖dft3 (b + 2) (fun a => (tFourVec (b + 2) δ a : ℂ)) η‖ ^ 2 =
      shellL2P (1 / 2) (b + 1) := by
    rw [hparseval_real]
    let eT4 := Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 2)).2.1
    rw [Fintype.sum_equiv eT4 (fun a => (tFourVec (b + 2) δ a) ^ 2) (fun x => (δ x) ^ 2) (fun _ => rfl)]
    exact hpyth.2
  rw [← shellL2P_half_eq_shellL2 b, ← shellL2P_half_eq_shellL2 (b + 1)]
  change (3 / 5 : ℝ) * shellL2P (1 / 2) (b + 1) ≤ shellL2P (1 / 2) (b + 2)
  change shellL2P (1 / 2) (b + 2) = _ at hpars
  rw [hpars, ← hsum_δ, Finset.mul_sum]
  refine Finset.sum_le_sum fun η _ => ?_
  have hlb := (tFourParsevalKernel_cone_iff_and_bounds h12_0 h12_1
    (2 * Real.pi * (η.val : ℝ) / ((3 ^ (b + 2) : ℕ) : ℝ))).2.1
  have h35 : 3 * (1 / 2 : ℝ) ^ 2 / (1 + (1 - 1 / 2 : ℝ) ^ 2) = 3 / 5 := by norm_num
  rw [h35] at hlb
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hlb (sq_nonneg _)

-- ============================================================================
-- §2. `[JB1]` EXACT SPLIT-HALF PARSEVAL IDENTITY & `5`-LINE UNIVERSAL
--     SUBMULTIPLICATIVE BOUND (`shellL2P p (a + b) ≤ syrL2P p a · shellL2P p b`)
-- ============================================================================

/-- Exact finite-sum joint distribution `syrJointP v_min p b a x s` of the `a`-step Syracuse pair
`(X_a mod 3^(a + b + 1), S_a mod 2 · 3^b)` starting from `(0, 0)` (ZERO infinite series, ZERO `MeasureTheory`!).
- `v_min = 1`: `TRUE` (`V ≥ 1`, geometric `p (1 - p)^{v - 1}`),
- `v_min = 0`: `SHIFT` (`V ≥ 0`, geometric `p (1 - p)^v`). -/
noncomputable def syrJointP (v_min : ℕ) (p : ℝ) (b : ℕ) :
    (a : ℕ) → ZMod (3 ^ (a + (b + 1))) → ZMod (2 * 3 ^ b) → ℝ
  | 0 => fun x s => if x = 0 ∧ s = 0 then 1 else 0
  | a + 1 => fun x s =>
      let T := 2 * 3 ^ (a + (b + 1))
      ((1 - (1 - p) ^ T)⁻¹) *
        ∑ j ∈ Finset.range T,
          p * (1 - p) ^ j *
            (if ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + j) * x).val % 3 = 1 then
              syrJointP v_min p b a
                (((((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + j) * x).val / 3 : ℕ) :
                  ZMod (3 ^ (a + (b + 1)))))
                (s - ((v_min + j : ℕ) : ZMod (2 * 3 ^ b)))
            else 0)

theorem syrJointP_nonneg (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b a : ℕ)
    (x : ZMod (3 ^ (a + (b + 1)))) (s : ZMod (2 * 3 ^ b)) :
    0 ≤ syrJointP v_min p b a x s := by
  induction a generalizing s with
  | zero => dsimp only [syrJointP]; split_ifs <;> norm_num
  | succ a ih =>
      dsimp only [syrJointP]
      have hden : 0 < 1 - (1 - p) ^ (2 * 3 ^ (a + (b + 1))) := by
        linarith [pow_lt_one₀ (by linarith : (0 : ℝ) ≤ 1 - p) (by linarith : 1 - p < 1)
          (by positivity : 2 * 3 ^ (a + (b + 1)) ≠ 0)]
      refine mul_nonneg (inv_nonneg.mpr hden.le) (Finset.sum_nonneg fun j _ => ?_)
      refine mul_nonneg (mul_nonneg hp0.le (pow_nonneg (by linarith) _)) ?_
      split_ifs
      · exact ih _ _
      · exact le_rfl

theorem syrJointP_step_eq (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b a : ℕ)
    (x : ZMod (3 ^ (a + 1 + (b + 1)))) (s : ZMod (2 * 3 ^ b)) :
    syrJointP v_min p b (a + 1) x s =
      (1 - p) * syrJointP v_min p b (a + 1) (2 * x) (s - 1) +
      p * (if ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ v_min * x).val % 3 = 1 then
        syrJointP v_min p b a
          (((((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ v_min * x).val / 3 : ℕ) : ZMod (3 ^ (a + (b + 1)))))
          (s - (v_min : ZMod (2 * 3 ^ b)))
      else 0) := by
  let T := 2 * 3 ^ (a + (b + 1))
  have hr0 : 0 < 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  have hden_pos : 0 < 1 - (1 - p) ^ T := by linarith [pow_lt_one₀ hr0.le hr1 (by positivity : T ≠ 0)]
  have h2T : (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ T = 1 := by
    have h := two_pow_two_mul_three_pow_w7 (a + (b + 1))
    have hexp : a + (b + 1) + 1 = a + 1 + (b + 1) := by omega
    rwa [hexp] at h
  have hT_zmod : (T : ZMod (2 * 3 ^ b)) = 0 := by
    have hdvd : 2 * 3 ^ b ∣ T := by
      dsimp only [T]
      exact Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 (by omega))
    exact (ZMod.natCast_eq_zero_iff T (2 * 3 ^ b)).mpr hdvd
  let g : ℕ → ℝ := fun j =>
    if ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + j) * x).val % 3 = 1 then
      syrJointP v_min p b a
        (((((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + j) * x).val / 3 : ℕ) :
          ZMod (3 ^ (a + (b + 1)))))
        (s - ((v_min + j : ℕ) : ZMod (2 * 3 ^ b)))
    else 0
  have hgT : g T = g 0 := by
    dsimp only [g]
    rw [pow_add (2 : ZMod (3 ^ (a + 1 + (b + 1)))) v_min T, h2T, mul_one, add_zero,
      Nat.cast_add, hT_zmod, add_zero]
  have hshift_2x :
      (∑ j ∈ Finset.range T, p * (1 - p) ^ j *
        (if ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + j) * (2 * x)).val % 3 = 1 then
          syrJointP v_min p b a
            (((((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + j) * (2 * x)).val / 3 : ℕ) :
              ZMod (3 ^ (a + (b + 1)))))
            ((s - 1) - ((v_min + j : ℕ) : ZMod (2 * 3 ^ b)))
        else 0)) =
      ∑ j ∈ Finset.range T, p * (1 - p) ^ j * g (j + 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2j : (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + j) * (2 * x) =
        (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + (j + 1)) * x := by
      rw [show v_min + (j + 1) = (v_min + j) + 1 by omega, pow_succ (2 : ZMod (3 ^ (a + 1 + (b + 1))))]; ring
    have hsj : (s - 1) - ((v_min + j : ℕ) : ZMod (2 * 3 ^ b)) =
        s - ((v_min + (j + 1) : ℕ) : ZMod (2 * 3 ^ b)) := by push_cast; ring
    rw [h2j, hsj]
  have hsum_id :
      (1 - p) * (∑ j ∈ Finset.range T, p * (1 - p) ^ j * g (j + 1)) +
        (1 - (1 - p) ^ T) * (p * g 0) =
      ∑ j ∈ Finset.range T, p * (1 - p) ^ j * g j := by
    have hmul : (1 - p) * ∑ j ∈ Finset.range T, p * (1 - p) ^ j * g (j + 1) =
        ∑ j ∈ Finset.range T, p * (1 - p) ^ (j + 1) * g (j + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [hmul]
    have hpeel1 := Finset.sum_range_succ (fun j => p * (1 - p) ^ j * g j) T
    have hpeel2 := Finset.sum_range_succ' (fun j => p * (1 - p) ^ j * g j) T
    rw [hgT] at hpeel1; rw [pow_zero, mul_one] at hpeel2; linarith
  have hg0 : g 0 = if ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ v_min * x).val % 3 = 1 then
      syrJointP v_min p b a
        (((((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ v_min * x).val / 3 : ℕ) : ZMod (3 ^ (a + (b + 1)))))
        (s - (v_min : ZMod (2 * 3 ^ b)))
    else 0 := by dsimp only [g]; rw [add_zero]
  rw [← hg0]
  change ((1 - (1 - p) ^ T)⁻¹) * ∑ j ∈ Finset.range T, p * (1 - p) ^ j * g j =
    (1 - p) * (((1 - (1 - p) ^ T)⁻¹) * ∑ j ∈ Finset.range T, p * (1 - p) ^ j *
      (if ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + j) * (2 * x)).val % 3 = 1 then
        syrJointP v_min p b a
          (((((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + j) * (2 * x)).val / 3 : ℕ) :
            ZMod (3 ^ (a + (b + 1)))))
          ((s - 1) - ((v_min + j : ℕ) : ZMod (2 * 3 ^ b)))
      else 0)) + p * g 0
  rw [hshift_2x, ← hsum_id]
  field_simp [hden_pos.ne']

/-- Exact `X_a mod 3^a` marginalization of `syrJointP`: summing `syrJointP` over all `s` and all `x ≡ x0 (mod 3^a)`
recovers `syrMeasureP p a x0` (for `v_min = 1`) and `shiftedSyrMeasureP p a x0` (for `v_min = 0`)! -/
theorem syrJointP_marginal_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b a : ℕ) :
    (∀ x0 : ZMod (3 ^ a),
      ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (a + (b + 1))))).filter (fun x => ((x.val : ℕ) : ZMod (3 ^ a)) = x0),
        ∑ s : ZMod (2 * 3 ^ b), syrJointP 1 p b a x s = syrMeasureP p a x0) ∧
    (∀ x0 : ZMod (3 ^ a),
      ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (a + (b + 1))))).filter (fun x => ((x.val : ℕ) : ZMod (3 ^ a)) = x0),
        ∑ s : ZMod (2 * 3 ^ b), syrJointP 0 p b a x s = shiftedSyrMeasureP p a x0) := by
  -- Prove a unified marginalization lemma for both v_min = 1 and v_min = 0!
  have hgen : ∀ (v_min : ℕ) (μ : (k : ℕ) → ZMod (3 ^ k) → ℝ),
      (∀ z, μ 0 z = 1) →
      (∀ k (z : ZMod (3 ^ (k + 1))),
        μ (k + 1) z = (1 - p) * μ (k + 1) (2 * z) +
          p * (if ((2 : ZMod (3 ^ (k + 1))) ^ v_min * z).val % 3 = 1 then
            μ k (((((2 : ZMod (3 ^ (k + 1))) ^ v_min * z).val / 3 : ℕ) : ZMod (3 ^ k))) else 0)) →
      ∀ k (x0 : ZMod (3 ^ k)),
        ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (k + (b + 1))))).filter (fun x => ((x.val : ℕ) : ZMod (3 ^ k)) = x0),
          ∑ s : ZMod (2 * 3 ^ b), syrJointP v_min p b k x s = μ k x0 := by
    intro v_min μ hμ0 hμ_step k
    induction k with
    | zero =>
        intro x0
        have hall : (Finset.univ : Finset (ZMod (3 ^ (0 + (b + 1))))).filter
            (fun x => ((x.val : ℕ) : ZMod (3 ^ 0)) = x0) = Finset.univ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Subsingleton.elim (α := ZMod 1) _ _
        rw [hall, Finset.sum_eq_single (0 : ZMod (3 ^ (0 + (b + 1))))]
        · rw [Finset.sum_eq_single (0 : ZMod (2 * 3 ^ b))]
          · dsimp only [syrJointP]; simp only [and_self, ↓reduceIte, hμ0]
          · intro s _ hs; dsimp only [syrJointP]; simp only [hs, and_false, ↓reduceIte]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; refine Finset.sum_eq_zero fun s _ => ?_
          dsimp only [syrJointP]; simp only [hx, false_and, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
    | succ k ihk =>
        let M : ZMod (3 ^ (k + 1)) → ℝ := fun x0 =>
          ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (k + 1 + (b + 1))))).filter
            (fun x => ((x.val : ℕ) : ZMod (3 ^ (k + 1))) = x0),
            ∑ s : ZMod (2 * 3 ^ b), syrJointP v_min p b (k + 1) x s
        have hM_step : ∀ x0 : ZMod (3 ^ (k + 1)),
            M x0 = (1 - p) * M (2 * x0) +
              p * (if ((2 : ZMod (3 ^ (k + 1))) ^ v_min * x0).val % 3 = 1 then
                μ k (((((2 : ZMod (3 ^ (k + 1))) ^ v_min * x0).val / 3 : ℕ) : ZMod (3 ^ k))) else 0) := by
          intro x0
          have h3dvd : 3 ^ (k + 1) ∣ 3 ^ (k + 1 + (b + 1)) := Nat.pow_dvd_pow 3 (by omega)
          have h3dvd3 : 3 ∣ 3 ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
          -- Push step equation through the (x, s) sum!
          have hsum_s : ∀ x : ZMod (3 ^ (k + 1 + (b + 1))),
              ∑ s : ZMod (2 * 3 ^ b), syrJointP v_min p b (k + 1) x s =
              (1 - p) * (∑ s : ZMod (2 * 3 ^ b), syrJointP v_min p b (k + 1) (2 * x) s) +
              p * (if ((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * x).val % 3 = 1 then
                ∑ s : ZMod (2 * 3 ^ b), syrJointP v_min p b k
                  (((((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * x).val / 3 : ℕ) :
                    ZMod (3 ^ (k + (b + 1))))) s
              else 0) := by
            intro x
            have hpt : ∀ s : ZMod (2 * 3 ^ b),
                syrJointP v_min p b (k + 1) x s =
                  (1 - p) * syrJointP v_min p b (k + 1) (2 * x) (s - 1) +
                  p * (if ((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * x).val % 3 = 1 then
                    syrJointP v_min p b k
                      (((((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * x).val / 3 : ℕ) :
                        ZMod (3 ^ (k + (b + 1)))))
                      (s - (v_min : ZMod (2 * 3 ^ b)))
                  else 0) := fun s => syrJointP_step_eq v_min hp0 hp1 b k x s
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            · congr 1
              exact Fintype.sum_equiv (Equiv.subRight (1 : ZMod (2 * 3 ^ b))) _ _ fun _ => rfl
            · congr 1
              split_ifs
              · exact Fintype.sum_equiv (Equiv.subRight (v_min : ZMod (2 * 3 ^ b))) _ _ fun _ => rfl
              · simp only [Finset.sum_const_zero]
          dsimp only [M]
          rw [Finset.sum_congr rfl fun x _ => hsum_s x, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
          congr 1
          · congr 1
            -- Multiplication by 2 bijects the fiber over x0 onto the fiber over 2 * x0!
            refine Finset.sum_bij (fun x _ => (2 : ZMod (3 ^ (k + 1 + (b + 1)))) * x) ?_ ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              have hc : (2 : ZMod (3 ^ (k + 1 + (b + 1)))) * x =
                  ((2 * x.val : ℕ) : ZMod (3 ^ (k + 1 + (b + 1)))) := by
                push_cast; rw [ZMod.natCast_zmod_val]
              rw [hc, ZMod.val_natCast]
              have hred : (((2 * x.val) % 3 ^ (k + 1 + (b + 1)) : ℕ) : ZMod (3 ^ (k + 1))) =
                  ((2 * x.val : ℕ) : ZMod (3 ^ (k + 1))) := by
                apply ZMod.val_injective
                rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
              rw [hred]; push_cast; rw [hx]
            · intro x₁ _ x₂ _ h
              have := congrArg (inv2ModThreePow (k + 1 + (b + 1)) * ·) h
              rw [← mul_assoc, ← mul_assoc, mul_comm (inv2ModThreePow _) 2,
                two_mul_inv2ModThreePow, one_mul, one_mul] at this
              exact this
            · intro y hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              refine ⟨inv2ModThreePow (k + 1 + (b + 1)) * y, ?_,
                by rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              set z := inv2ModThreePow (k + 1 + (b + 1)) * y
              have h2z : (2 : ZMod (3 ^ (k + 1 + (b + 1)))) * z = y := by
                dsimp only [z]; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
              have hc : (2 : ZMod (3 ^ (k + 1))) * ((z.val : ℕ) : ZMod (3 ^ (k + 1))) = 2 * x0 := by
                have h1 : (2 : ZMod (3 ^ (k + 1 + (b + 1)))) * z =
                    ((2 * z.val : ℕ) : ZMod (3 ^ (k + 1 + (b + 1)))) := by
                  push_cast; rw [ZMod.natCast_zmod_val]
                have h2 : (((2 * z.val : ℕ) : ZMod (3 ^ (k + 1 + (b + 1)))).val : ZMod (3 ^ (k + 1))) =
                    2 * x0 := by rw [← h1, h2z]; exact hy
                rw [ZMod.val_natCast] at h2
                have hred : (((2 * z.val) % 3 ^ (k + 1 + (b + 1)) : ℕ) : ZMod (3 ^ (k + 1))) =
                    ((2 * z.val : ℕ) : ZMod (3 ^ (k + 1))) := by
                  apply ZMod.val_injective
                  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
                rw [hred] at h2; push_cast at h2; exact h2
              have hinv := congrArg (inv2ModThreePow (k + 1) * ·) hc
              rw [← mul_assoc, ← mul_assoc, mul_comm (inv2ModThreePow _) 2,
                two_mul_inv2ModThreePow, one_mul, one_mul] at hinv
              exact hinv
            · intro _ _; rfl
          · congr 1
            -- For every x in fiber over x0: (2^{v_min} * x) projects to (2^{v_min} * x0) mod 3^(k+1)!
            have hproj_v : ∀ x : ZMod (3 ^ (k + 1 + (b + 1))),
                ((x.val : ℕ) : ZMod (3 ^ (k + 1))) = x0 →
                (((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * x).val : ZMod (3 ^ (k + 1))) =
                  (2 : ZMod (3 ^ (k + 1))) ^ v_min * x0 := by
              intro x hx
              have hc : (2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * x =
                  ((2 ^ v_min * x.val : ℕ) : ZMod (3 ^ (k + 1 + (b + 1)))) := by
                push_cast; rw [ZMod.natCast_zmod_val]
              rw [hc, ZMod.val_natCast]
              have hred : (((2 ^ v_min * x.val) % 3 ^ (k + 1 + (b + 1)) : ℕ) : ZMod (3 ^ (k + 1))) =
                  ((2 ^ v_min * x.val : ℕ) : ZMod (3 ^ (k + 1))) := by
                apply ZMod.val_injective
                rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
              rw [hred]; push_cast; rw [hx]
            have hmod3_eq : ∀ x : ZMod (3 ^ (k + 1 + (b + 1))),
                ((x.val : ℕ) : ZMod (3 ^ (k + 1))) = x0 →
                ((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * x).val % 3 =
                  ((2 : ZMod (3 ^ (k + 1))) ^ v_min * x0).val % 3 := by
              intro x hx
              have hpv := hproj_v x hx
              have h1 := congrArg (fun z : ZMod (3 ^ (k + 1)) => z.val % 3) hpv
              rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd3] at h1
              exact h1
            split_ifs with hc0
            · -- Biject the fiber over x0 onto the fiber over ((2^{v_min} * x0).val / 3) in ZMod (3^(k+(b+1)))!
              rw [← ihk (((((2 : ZMod (3 ^ (k + 1))) ^ v_min * x0).val / 3 : ℕ) : ZMod (3 ^ k)))]
              have hcongr :
                  ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (k + 1 + (b + 1))))).filter
                    (fun x => ((x.val : ℕ) : ZMod (3 ^ (k + 1))) = x0),
                    (if ((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * x).val % 3 = 1 then
                      ∑ s : ZMod (2 * 3 ^ b), syrJointP v_min p b k
                        (((((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * x).val / 3 : ℕ) :
                          ZMod (3 ^ (k + (b + 1))))) s
                    else 0) =
                  ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (k + 1 + (b + 1))))).filter
                    (fun x => ((x.val : ℕ) : ZMod (3 ^ (k + 1))) = x0),
                    ∑ s : ZMod (2 * 3 ^ b), syrJointP v_min p b k
                      (((((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * x).val / 3 : ℕ) :
                        ZMod (3 ^ (k + (b + 1))))) s := by
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [hmod3_eq x (Finset.mem_filter.mp hx).2, hc0]; simp only [↓reduceIte]
              rw [hcongr]
              set y0 : ZMod (3 ^ k) := ((((2 : ZMod (3 ^ (k + 1))) ^ v_min * x0).val / 3 : ℕ) : ZMod (3 ^ k))
              set z0 : ZMod (3 ^ (k + 1)) := (2 : ZMod (3 ^ (k + 1))) ^ v_min * x0
              have h3pk : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
              have h3pab : 3 ^ (k + 1 + (b + 1)) = 3 * 3 ^ (k + (b + 1)) := by
                rw [show k + 1 + (b + 1) = (k + (b + 1)) + 1 by omega, pow_succ']
              refine Finset.sum_bij
                (fun x _ => (((((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * x).val / 3 : ℕ) :
                  ZMod (3 ^ (k + (b + 1)))))) ?_ ?_ ?_ ?_
              · intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                have hpv := hproj_v x hx
                set w := (2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * x
                have hw_lt : w.val / 3 < 3 ^ (k + (b + 1)) := by have := w.val_lt; omega
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt hw_lt]
                have hzv : z0.val = w.val % 3 ^ (k + 1) := by
                  rw [← hpv, ZMod.val_natCast]
                apply ZMod.val_injective
                rw [ZMod.val_natCast, ZMod.val_natCast, hzv]
                have hdm := Nat.div_add_mod w.val (3 ^ (k + 1))
                have hdiv_eq : w.val / 3 = (w.val / 3 ^ (k + 1)) * 3 ^ k + (w.val % 3 ^ (k + 1)) / 3 := by
                  have h1 : 3 * ((w.val / 3 ^ (k + 1)) * 3 ^ k) = 3 ^ (k + 1) * (w.val / 3 ^ (k + 1)) := by
                    rw [h3pk]; ring
                  omega
                rw [hdiv_eq, mul_comm (w.val / 3 ^ (k + 1)), Nat.mul_add_mod]
              · intro x₁ hx₁ x₂ hx₂ h
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
                have hm1 := (hmod3_eq x₁ hx₁).trans hc0
                have hm2 := (hmod3_eq x₂ hx₂).trans hc0
                set w₁ := (2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * x₁
                set w₂ := (2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * x₂
                have hlt1 : w₁.val / 3 < 3 ^ (k + (b + 1)) := by have := w₁.val_lt; omega
                have hlt2 : w₂.val / 3 < 3 ^ (k + (b + 1)) := by have := w₂.val_lt; omega
                have hdv := congrArg ZMod.val h
                rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hdv
                have hw_eq : w₁ = w₂ := ZMod.val_injective _ (by omega)
                have hmul := congrArg ((inv2ModThreePow (k + 1 + (b + 1))) ^ v_min * ·) hw_eq
                dsimp only [w₁, w₂] at hmul
                have hinv : (inv2ModThreePow (k + 1 + (b + 1))) ^ v_min *
                    (2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min = 1 := by
                  rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
                rw [← mul_assoc, ← mul_assoc, hinv, one_mul, one_mul] at hmul
                exact hmul
              · intro y hy
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
                let w : ZMod (3 ^ (k + 1 + (b + 1))) := ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (k + 1 + (b + 1))))
                let x : ZMod (3 ^ (k + 1 + (b + 1))) := (inv2ModThreePow (k + 1 + (b + 1))) ^ v_min * w
                have h2x : (2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * x = w := by
                  dsimp only [x]; rw [← mul_assoc, ← mul_pow, two_mul_inv2ModThreePow, one_pow, one_mul]
                have hw_val : w.val = 3 * y.val + 1 := by
                  dsimp only [w]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := y.val_lt; omega)]
                refine ⟨x, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  have hw_proj : ((w.val : ℕ) : ZMod (3 ^ (k + 1))) = z0 := by
                    have hy_eq : ((y.val : ℕ) : ZMod (3 ^ k)) = y0 := hy
                    have hz0_div_lt : z0.val / 3 < 3 ^ k := by
                      have := z0.val_lt; omega
                    have hyv : y.val % 3 ^ k = z0.val / 3 := by
                      have h1 := congrArg ZMod.val hy_eq
                      dsimp only [y0] at h1
                      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hz0_div_lt] at h1
                      exact h1
                    apply ZMod.val_injective
                    rw [hw_val, ZMod.val_natCast]
                    have hmod : (3 * y.val + 1) % 3 ^ (k + 1) = 3 * (y.val % 3 ^ k) + 1 := by
                      have hdm := Nat.div_add_mod y.val (3 ^ k)
                      have h1 : 3 * y.val + 1 = 3 ^ (k + 1) * (y.val / 3 ^ k) + (3 * (y.val % 3 ^ k) + 1) := by
                        rw [h3pk]; linarith
                      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt y.val (by positivity : 0 < 3 ^ k); omega)]
                    rw [hmod, hyv]; omega
                  have h2xp : (2 : ZMod (3 ^ (k + 1))) ^ v_min * ((x.val : ℕ) : ZMod (3 ^ (k + 1))) = z0 := by
                    rw [← hw_proj, ← h2x]
                    have hc : (2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * x =
                        ((2 ^ v_min * x.val : ℕ) : ZMod (3 ^ (k + 1 + (b + 1)))) := by
                      push_cast; rw [ZMod.natCast_zmod_val]
                    rw [hc, ZMod.val_natCast]
                    have hred : (((2 ^ v_min * x.val) % 3 ^ (k + 1 + (b + 1)) : ℕ) : ZMod (3 ^ (k + 1))) =
                        ((2 ^ v_min * x.val : ℕ) : ZMod (3 ^ (k + 1))) := by
                      apply ZMod.val_injective
                      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
                    rw [hred]; push_cast; rfl
                  have hmul := congrArg ((inv2ModThreePow (k + 1)) ^ v_min * ·) h2xp
                  have hinv : (inv2ModThreePow (k + 1)) ^ v_min * (2 : ZMod (3 ^ (k + 1))) ^ v_min = 1 := by
                    rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
                  dsimp only [z0] at hmul
                  rw [← mul_assoc, ← mul_assoc, hinv, one_mul, one_mul] at hmul
                  exact hmul
                · rw [h2x, hw_val, show (3 * y.val + 1) / 3 = y.val by omega, ZMod.natCast_zmod_val]
              · intro _ _; rfl
            · refine Finset.sum_eq_zero fun x hx => ?_
              rw [hmod3_eq x (Finset.mem_filter.mp hx).2]; simp only [hc0, ↓reduceIte]
        exact congrFun (unique_contraction_step_eq hp0 hp1 k hM_step (hμ_step k))
  refine ⟨hgen 1 (syrMeasureP p) (fun _ => rfl) (fun k z => ?_) a,
          hgen 0 (shiftedSyrMeasureP p) (fun _ => rfl) (fun k z => ?_) a⟩
  · rw [pow_one]; exact syrMeasureP_step_eq hp0 hp1 k z
  · rw [pow_zero, one_mul]; exact shiftedSyrMeasureP_step_eq hp0 hp1 k z

/-- Exact split-half shift term `3^a · ((inv2ModThreePow (b+1))^s.val * y).val` in `ZMod (3^(a + (b + 1)))`. -/
def splitShiftTerm (a b : ℕ) (s : ZMod (2 * 3 ^ b)) (y : ZMod (3 ^ (b + 1))) :
    ZMod (3 ^ (a + (b + 1))) :=
  ((3 ^ a * ((inv2ModThreePow (b + 1)) ^ s.val * y).val : ℕ) : ZMod (3 ^ (a + (b + 1))))

private theorem two_mul_splitShiftTerm (a b : ℕ) (s : ZMod (2 * 3 ^ b)) (y : ZMod (3 ^ (b + 1))) :
    (2 : ZMod (3 ^ (a + 1 + (b + 1)))) * splitShiftTerm (a + 1) b s y =
      splitShiftTerm (a + 1) b (s - 1) y := by
  unfold splitShiftTerm
  have hinv_T : (inv2ModThreePow (b + 1)) ^ (2 * 3 ^ b) = 1 := by
    have h2 := two_pow_two_mul_three_pow_w7 b
    have hmul : (2 : ZMod (3 ^ (b + 1))) ^ (2 * 3 ^ b) * (inv2ModThreePow (b + 1)) ^ (2 * 3 ^ b) = 1 := by
      rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
    rw [h2, one_mul] at hmul; exact hmul
  have hmod_b : (2 : ZMod (3 ^ (b + 1))) * ((inv2ModThreePow (b + 1)) ^ s.val * y) =
      (inv2ModThreePow (b + 1)) ^ (s - 1).val * y := by
    by_cases hs0 : s.val = 0
    · have hs_eq0 : s = 0 := ZMod.val_injective _ (by rw [ZMod.val_zero]; exact hs0)
      subst hs_eq0
      have hT_pos : 0 < 2 * 3 ^ b := by positivity
      have hm1 : ((0 : ZMod (2 * 3 ^ b)) - 1).val = 2 * 3 ^ b - 1 := by
        have hlt : 2 * 3 ^ b - 1 < 2 * 3 ^ b := by omega
        have hc : ((2 * 3 ^ b - 1 : ℕ) : ZMod (2 * 3 ^ b)) = 0 - 1 := by
          have hadd : ((2 * 3 ^ b - 1 : ℕ) : ZMod (2 * 3 ^ b)) + 1 = 0 := by
            have hsum : (2 * 3 ^ b - 1) + 1 = 2 * 3 ^ b := by omega
            have hc' : ((2 * 3 ^ b - 1 : ℕ) : ZMod (2 * 3 ^ b)) + 1 =
                (((2 * 3 ^ b - 1) + 1 : ℕ) : ZMod (2 * 3 ^ b)) := by push_cast; rfl
            rw [hc', hsum, ZMod.natCast_self]
          linear_combination hadd
        rw [← hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [ZMod.val_zero, pow_zero, one_mul, hm1]
      have hpow : (inv2ModThreePow (b + 1)) ^ (2 * 3 ^ b - 1) = 2 := by
        have h1 : (inv2ModThreePow (b + 1)) * (inv2ModThreePow (b + 1)) ^ (2 * 3 ^ b - 1) = 1 := by
          rw [← pow_succ', show (2 * 3 ^ b - 1) + 1 = 2 * 3 ^ b by omega, hinv_T]
        have h2 := congrArg ((2 : ZMod (3 ^ (b + 1))) * ·) h1
        rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul, mul_one] at h2
        exact h2
      rw [hpow]
    · have hs1 : 1 ≤ s.val := by omega
      have hsub_val : (s - 1).val = s.val - 1 := by
        have hc : s - 1 = ((s.val - 1 : ℕ) : ZMod (2 * 3 ^ b)) := by
          have h1 : ((s.val - 1 : ℕ) : ZMod (2 * 3 ^ b)) + 1 = s := by
            have hc' : ((s.val - 1 : ℕ) : ZMod (2 * 3 ^ b)) + 1 =
                (((s.val - 1) + 1 : ℕ) : ZMod (2 * 3 ^ b)) := by push_cast; rfl
            rw [hc', Nat.sub_add_cancel hs1, ZMod.natCast_zmod_val]
          linear_combination -h1
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := s.val_lt; omega)]
      rw [hsub_val, ← mul_assoc]
      have hpow : (2 : ZMod (3 ^ (b + 1))) * (inv2ModThreePow (b + 1)) ^ s.val =
          (inv2ModThreePow (b + 1)) ^ (s.val - 1) := by
        have hsp : (inv2ModThreePow (b + 1)) ^ s.val =
            (inv2ModThreePow (b + 1)) * (inv2ModThreePow (b + 1)) ^ (s.val - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hs1]
        rw [hsp, ← mul_assoc, two_mul_inv2ModThreePow, one_mul]
      rw [hpow]
  have hcast : (2 : ZMod (3 ^ (a + 1 + (b + 1)))) *
      ((3 ^ (a + 1) * ((inv2ModThreePow (b + 1)) ^ s.val * y).val : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) =
      ((3 ^ (a + 1) * (2 * ((inv2ModThreePow (b + 1)) ^ s.val * y).val) : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) := by
    push_cast; ring
  rw [hcast]
  apply ZMod.val_injective
  rw [ZMod.val_natCast, ZMod.val_natCast, pow_add 3 (a + 1) (b + 1),
    Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  congr 1
  have hv := congrArg ZMod.val hmod_b
  have hc2 : (2 : ZMod (3 ^ (b + 1))) * ((inv2ModThreePow (b + 1)) ^ s.val * y) =
      ((2 * ((inv2ModThreePow (b + 1)) ^ s.val * y).val : ℕ) : ZMod (3 ^ (b + 1))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hc2, ZMod.val_natCast] at hv
  rw [hv, Nat.mod_eq_of_lt ((inv2ModThreePow (b + 1)) ^ (s - 1).val * y).val_lt]

private theorem sub_splitShiftTerm_mod3_and_div3 (a b : ℕ)
    (z : ZMod (3 ^ (a + 1 + (b + 1)))) (s : ZMod (2 * 3 ^ b)) (y : ZMod (3 ^ (b + 1))) :
    (z - splitShiftTerm (a + 1) b s y).val % 3 = z.val % 3 ∧
    ((((z - splitShiftTerm (a + 1) b s y).val / 3 : ℕ) : ZMod (3 ^ (a + (b + 1))))) =
      ((z.val / 3 : ℕ) : ZMod (3 ^ (a + (b + 1)))) - splitShiftTerm a b s y := by
  set q := ((inv2ModThreePow (b + 1)) ^ s.val * y).val
  have hq_lt : q < 3 ^ (b + 1) := ((inv2ModThreePow (b + 1)) ^ s.val * y).val_lt
  have h3p1 : 3 ^ (a + 1) = 3 * 3 ^ a := pow_succ' 3 a
  have h3pM : 3 ^ (a + 1 + (b + 1)) = 3 * 3 ^ (a + (b + 1)) := by
    rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega, pow_succ']
  have hw_lt : 3 ^ (a + 1) * q < 3 ^ (a + 1 + (b + 1)) := by
    rw [pow_add 3 (a + 1) (b + 1)]
    exact Nat.mul_lt_mul_of_pos_left hq_lt (by positivity)
  have hw_val : (splitShiftTerm (a + 1) b s y).val = 3 * (3 ^ a * q) := by
    unfold splitShiftTerm; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hw_lt, h3p1]; ring
  have hw_cast : ((3 * (3 ^ a * q) : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) =
      splitShiftTerm (a + 1) b s y := by rw [← hw_val, ZMod.natCast_zmod_val]
  have hsub_val : (z - splitShiftTerm (a + 1) b s y).val =
      if 3 * (3 ^ a * q) ≤ z.val then z.val - 3 * (3 ^ a * q)
      else z.val + 3 * (3 ^ (a + (b + 1)) - 3 ^ a * q) := by
    have hqa_lt : 3 ^ a * q < 3 ^ (a + (b + 1)) := by
      rw [pow_add 3 a (b + 1)]; exact Nat.mul_lt_mul_of_pos_left hq_lt (by positivity)
    split_ifs with hle
    · have hc : z - splitShiftTerm (a + 1) b s y =
          ((z.val - 3 * (3 ^ a * q) : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) := by
        have hadd : ((z.val - 3 * (3 ^ a * q) : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) +
            splitShiftTerm (a + 1) b s y = z := by
          rw [← hw_cast, ← Nat.cast_add, Nat.sub_add_cancel hle, ZMod.natCast_zmod_val]
        linear_combination -hadd
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := z.val_lt; omega)]
    · have hc : z - splitShiftTerm (a + 1) b s y =
          ((z.val + 3 * (3 ^ (a + (b + 1)) - 3 ^ a * q) : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) := by
        have hadd : ((z.val + 3 * (3 ^ (a + (b + 1)) - 3 ^ a * q) : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) +
            splitShiftTerm (a + 1) b s y = z := by
          have hsum : z.val + 3 * (3 ^ (a + (b + 1)) - 3 ^ a * q) + 3 * (3 ^ a * q) =
              z.val + 3 ^ (a + 1 + (b + 1)) := by omega
          rw [← hw_cast, ← Nat.cast_add, hsum, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
        linear_combination -hadd
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [hsub_val]
  split_ifs with hle
  · refine ⟨by omega, ?_⟩
    have hdiv : (z.val - 3 * (3 ^ a * q)) / 3 = z.val / 3 - 3 ^ a * q := by omega
    rw [hdiv]
    have hle_div : 3 ^ a * q ≤ z.val / 3 := by omega
    have hadd : ((z.val / 3 - 3 ^ a * q : ℕ) : ZMod (3 ^ (a + (b + 1)))) + splitShiftTerm a b s y =
        ((z.val / 3 : ℕ) : ZMod (3 ^ (a + (b + 1)))) := by
      unfold splitShiftTerm
      have hc : ((z.val / 3 - 3 ^ a * q : ℕ) : ZMod (3 ^ (a + (b + 1)))) +
          ((3 ^ a * q : ℕ) : ZMod (3 ^ (a + (b + 1)))) =
          (((z.val / 3 - 3 ^ a * q) + 3 ^ a * q : ℕ) : ZMod (3 ^ (a + (b + 1)))) := by push_cast; rfl
      rw [hc, Nat.sub_add_cancel hle_div]
    linear_combination hadd
  · refine ⟨by omega, ?_⟩
    have hqa_lt : 3 ^ a * q < 3 ^ (a + (b + 1)) := by
      rw [pow_add 3 a (b + 1)]; exact Nat.mul_lt_mul_of_pos_left hq_lt (by positivity)
    have hdiv : (z.val + 3 * (3 ^ (a + (b + 1)) - 3 ^ a * q)) / 3 =
        z.val / 3 + (3 ^ (a + (b + 1)) - 3 ^ a * q) := by omega
    rw [hdiv]
    have hadd : ((z.val / 3 + (3 ^ (a + (b + 1)) - 3 ^ a * q) : ℕ) : ZMod (3 ^ (a + (b + 1)))) +
        splitShiftTerm a b s y = ((z.val / 3 : ℕ) : ZMod (3 ^ (a + (b + 1)))) := by
      unfold splitShiftTerm
      have hc : ((z.val / 3 + (3 ^ (a + (b + 1)) - 3 ^ a * q) : ℕ) : ZMod (3 ^ (a + (b + 1)))) +
          ((3 ^ a * q : ℕ) : ZMod (3 ^ (a + (b + 1)))) =
          ((z.val / 3 + 3 ^ (a + (b + 1)) : ℕ) : ZMod (3 ^ (a + (b + 1)))) := by
        have : z.val / 3 + (3 ^ (a + (b + 1)) - 3 ^ a * q) + 3 ^ a * q =
            z.val / 3 + 3 ^ (a + (b + 1)) := by omega
        rw [← this]; push_cast; rfl
      rw [hc, Nat.cast_add, ZMod.natCast_self, add_zero]
    linear_combination hadd

/-- **EXACT SPLIT-HALF CONVOLUTION IDENTITY (`X_{a+b+1} = X_a + 3^a · 2^{-S_a} · X'_{b+1}`, `[JB1]`)**:
For EVERY `p ∈ (0, 1)` and EVERY `a, b : ℕ`, convolving `syrJointP` with the `(b+1)`-level Syracuse measure
reproduces the `(a + b + 1)`-level Syracuse measure EXACTLY (for BOTH `TRUE` and `SHIFT`!)! -/
theorem syrJointP_conv_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b a : ℕ) :
    (∀ z : ZMod (3 ^ (a + (b + 1))),
      ∑ s : ZMod (2 * 3 ^ b), ∑ y : ZMod (3 ^ (b + 1)),
        syrJointP 1 p b a (z - splitShiftTerm a b s y) s * syrMeasureP p (b + 1) y =
      syrMeasureP p (a + (b + 1)) z) ∧
    (∀ z : ZMod (3 ^ (a + (b + 1))),
      ∑ s : ZMod (2 * 3 ^ b), ∑ y : ZMod (3 ^ (b + 1)),
        syrJointP 0 p b a (z - splitShiftTerm a b s y) s * shiftedSyrMeasureP p (b + 1) y =
      shiftedSyrMeasureP p (a + (b + 1)) z) := by
  have hgen : ∀ (v_min : ℕ) (μ : (k : ℕ) → ZMod (3 ^ k) → ℝ),
      (∀ k (z : ZMod (3 ^ (k + 1))),
        μ (k + 1) z = (1 - p) * μ (k + 1) (2 * z) +
          p * (if ((2 : ZMod (3 ^ (k + 1))) ^ v_min * z).val % 3 = 1 then
            μ k (((((2 : ZMod (3 ^ (k + 1))) ^ v_min * z).val / 3 : ℕ) : ZMod (3 ^ k))) else 0)) →
      ∀ k (z : ZMod (3 ^ (k + (b + 1)))),
        ∑ s : ZMod (2 * 3 ^ b), ∑ y : ZMod (3 ^ (b + 1)),
          syrJointP v_min p b k (z - splitShiftTerm k b s y) s * μ (b + 1) y =
        μ (k + (b + 1)) z := by
    intro v_min μ hμ_step k
    induction k with
    | zero =>
        intro z
        have hμ_cast : ∀ (n m : ℕ) (h : n = m) (w : ZMod (3 ^ n)),
            μ n w = μ m ((w.val : ℕ) : ZMod (3 ^ m)) := by
          intro n m h w; subst h; simp only [ZMod.natCast_zmod_val]
        set z' : ZMod (3 ^ (b + 1)) := ((z.val : ℕ) : ZMod (3 ^ (b + 1)))
        have hz'_val : z'.val = z.val := by
          dsimp only [z']
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa only [zero_add] using z.val_lt)]
        rw [Finset.sum_eq_single (0 : ZMod (2 * 3 ^ b))]
        · rw [Finset.sum_eq_single z']
          · have hsh0 : splitShiftTerm 0 b 0 z' = z := by
              unfold splitShiftTerm
              simp only [pow_zero, one_mul, ZMod.val_zero]
              rw [hz'_val, ZMod.natCast_zmod_val]
            dsimp only [syrJointP]
            rw [hsh0, sub_self]
            simp only [and_self, ↓reduceIte, one_mul]
            exact (hμ_cast (0 + (b + 1)) (b + 1) (zero_add (b + 1)) z).symm
          · intro y _ hy
            have hsh0 : splitShiftTerm 0 b 0 y = ((y.val : ℕ) : ZMod (3 ^ (0 + (b + 1)))) := by
              unfold splitShiftTerm; simp only [pow_zero, one_mul, ZMod.val_zero]
            have hne : z - splitShiftTerm 0 b 0 y ≠ 0 := by
              intro h0
              have heq := eq_of_sub_eq_zero h0
              rw [hsh0] at heq
              have hv := congrArg ZMod.val heq
              rw [ZMod.val_natCast,
                Nat.mod_eq_of_lt (by simpa only [zero_add] using y.val_lt)] at hv
              exact hy (ZMod.val_injective _ (hv.symm.trans hz'_val.symm))
            dsimp only [syrJointP]; simp only [hne, false_and, ↓reduceIte, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro s _ hs; refine Finset.sum_eq_zero fun y _ => ?_
          dsimp only [syrJointP]; simp only [hs, and_false, ↓reduceIte, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
    | succ k ihk =>
        let C : ZMod (3 ^ (k + 1 + (b + 1))) → ℝ := fun z =>
          ∑ s : ZMod (2 * 3 ^ b), ∑ y : ZMod (3 ^ (b + 1)),
            syrJointP v_min p b (k + 1) (z - splitShiftTerm (k + 1) b s y) s * μ (b + 1) y
        have hC_step : ∀ z : ZMod (3 ^ (k + 1 + (b + 1))),
            C z = (1 - p) * C (2 * z) +
              p * (if ((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * z).val % 3 = 1 then
                μ (k + (b + 1)) (((((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * z).val / 3 : ℕ) :
                  ZMod (3 ^ (k + (b + 1))))) else 0) := by
          intro z
          have hpow2_sh : ∀ (r : ℕ) (s : ZMod (2 * 3 ^ b)) (y : ZMod (3 ^ (b + 1))),
              (2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ r * splitShiftTerm (k + 1) b s y =
                splitShiftTerm (k + 1) b (s - (r : ZMod (2 * 3 ^ b))) y := by
            intro r
            induction r with
            | zero => intro s y; simp
            | succ r ihr =>
                intro s y
                rw [pow_succ' (2 : ZMod _), mul_assoc, ihr s y, two_mul_splitShiftTerm]
                congr 1; push_cast; ring
          have hpt : ∀ (s : ZMod (2 * 3 ^ b)) (y : ZMod (3 ^ (b + 1))),
              syrJointP v_min p b (k + 1) (z - splitShiftTerm (k + 1) b s y) s * μ (b + 1) y =
                (1 - p) * (syrJointP v_min p b (k + 1) (2 * z - splitShiftTerm (k + 1) b (s - 1) y) (s - 1) * μ (b + 1) y) +
                p * (if ((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * z).val % 3 = 1 then
                  syrJointP v_min p b k
                    (((((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * z).val / 3 : ℕ) : ZMod (3 ^ (k + (b + 1)))) -
                      splitShiftTerm k b (s - (v_min : ZMod (2 * 3 ^ b))) y)
                    (s - (v_min : ZMod (2 * 3 ^ b))) * μ (b + 1) y
                else 0) := by
            intro s y
            rw [syrJointP_step_eq v_min hp0 hp1 b k (z - splitShiftTerm (k + 1) b s y) s]
            rw [mul_sub, two_mul_splitShiftTerm]
            rw [mul_sub, hpow2_sh v_min s y]
            have hmd := sub_splitShiftTerm_mod3_and_div3 k b
              ((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * z) (s - (v_min : ZMod (2 * 3 ^ b))) y
            rw [hmd.1, hmd.2]
            split_ifs <;> ring
          have hinner : ∀ s : ZMod (2 * 3 ^ b),
              ∑ y : ZMod (3 ^ (b + 1)),
                syrJointP v_min p b (k + 1) (z - splitShiftTerm (k + 1) b s y) s * μ (b + 1) y =
              (1 - p) * (∑ y : ZMod (3 ^ (b + 1)),
                syrJointP v_min p b (k + 1) (2 * z - splitShiftTerm (k + 1) b (s - 1) y) (s - 1) * μ (b + 1) y) +
              p * (if ((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * z).val % 3 = 1 then
                ∑ y : ZMod (3 ^ (b + 1)),
                  syrJointP v_min p b k
                    (((((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * z).val / 3 : ℕ) : ZMod (3 ^ (k + (b + 1)))) -
                      splitShiftTerm k b (s - (v_min : ZMod (2 * 3 ^ b))) y)
                    (s - (v_min : ZMod (2 * 3 ^ b))) * μ (b + 1) y
              else 0) := by
            intro s
            rw [Finset.sum_congr rfl fun y _ => hpt s y, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
            by_cases hc : ((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * z).val % 3 = 1
            · simp only [hc, ↓reduceIte]
            · simp only [hc, ↓reduceIte, Finset.sum_const_zero]
          dsimp only [C]
          rw [Finset.sum_congr rfl fun s _ => hinner s, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
          congr 1
          · congr 1
            exact Fintype.sum_equiv (Equiv.subRight (1 : ZMod (2 * 3 ^ b))) _ _ fun _ => rfl
          · congr 1
            by_cases hc : ((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * z).val % 3 = 1
            · simp only [hc, ↓reduceIte]
              rw [← ihk (((((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * z).val / 3 : ℕ) :
                ZMod (3 ^ (k + (b + 1)))))]
              exact Fintype.sum_equiv (Equiv.subRight (v_min : ZMod (2 * 3 ^ b))) _ _ fun _ => rfl
            · simp only [hc, ↓reduceIte, Finset.sum_const_zero]
        have hstep_rhs : ∀ z : ZMod (3 ^ (k + 1 + (b + 1))),
            μ (k + 1 + (b + 1)) z = (1 - p) * μ (k + 1 + (b + 1)) (2 * z) +
              p * (if ((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * z).val % 3 = 1 then
                μ (k + (b + 1)) (((((2 : ZMod (3 ^ (k + 1 + (b + 1)))) ^ v_min * z).val / 3 : ℕ) :
                  ZMod (3 ^ (k + (b + 1))))) else 0) := by
          have h := hμ_step (k + (b + 1))
          have hexp : k + (b + 1) + 1 = k + 1 + (b + 1) := by omega
          revert h; rw [hexp]; intro h; exact h
        exact congrFun (unique_contraction_step_eq_of_eq hp0 hp1
          (by omega : k + 1 + (b + 1) = (k + (b + 1)) + 1) hC_step hstep_rhs)
  refine ⟨hgen 1 (syrMeasureP p) (fun k z => by rw [pow_one]; exact syrMeasureP_step_eq hp0 hp1 k z) a,
          hgen 0 (shiftedSyrMeasureP p) (fun k z => by rw [pow_zero, one_mul]; exact shiftedSyrMeasureP_step_eq hp0 hp1 k z) a⟩

/-- Exact Plancherel identity on primitive frequencies `(ℤ/3^(b+1) ℤ)^×`:
`shellL2P p b = ∑_{η : η.val % 3 ≠ 0} ‖dft3 (b + 1) (syrMeasureP p (b + 1)) η‖^2` (and same for `SHIFT`)! -/
theorem shellL2P_and_shifted_eq_dft3_units_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : ℕ) :
    (shellL2P p b = ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun η => η.val % 3 ≠ 0),
      ‖dft3 (b + 1) (fun y => (syrMeasureP p (b + 1) y : ℂ)) η‖ ^ 2) ∧
    (shiftedShellL2P p b = ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun η => η.val % 3 ≠ 0),
      ‖dft3 (b + 1) (fun y => (shiftedSyrMeasureP p (b + 1) y : ℂ)) η‖ ^ 2) := by
  have hgen : ∀ (μ : ZMod (3 ^ (b + 1)) → ℝ) (μprev : ZMod (3 ^ b) → ℝ),
      (∀ y : ZMod (3 ^ b),
        μ ((y.val : ℕ) : ZMod (3 ^ (b + 1))) +
        μ ((y.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) +
        μ ((y.val + 2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) = μprev y) →
      ((3 ^ (b + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (b + 1)), (μ x) ^ 2 -
        ((3 ^ b : ℕ) : ℝ) * ∑ y : ZMod (3 ^ b), (μprev y) ^ 2 =
      ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun η => η.val % 3 ≠ 0),
        ‖dft3 (b + 1) (fun y => (μ y : ℂ)) η‖ ^ 2 := by
    intro μ μprev hmarg
    have hparseval : ∀ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
        ∑ η : ZMod (3 ^ m), ‖dft3 m (fun a => (f a : ℂ)) η‖ ^ 2 =
          ((3 ^ m : ℕ) : ℝ) * ∑ a : ZMod (3 ^ m), (f a) ^ 2 := by
      intro m f
      have hC : ((∑ η : ZMod (3 ^ m), ‖dft3 m (fun a => (f a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) =
          (((3 ^ m : ℕ) : ℝ) * ∑ a : ZMod (3 ^ m), (f a) ^ 2 : ℝ) := by
        have hstar : ∀ η : ZMod (3 ^ m),
            starRingEnd ℂ (dft3 m (fun a => (f a : ℂ)) η) = dft3 m (fun a => (f a : ℂ)) (-η) := by
          intro η; unfold dft3; rw [map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_mul, Complex.conj_ofReal, e3_conj]; congr 2; ring
        have hns : ∀ η : ZMod (3 ^ m),
            ((‖dft3 m (fun a => (f a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) =
              dft3 m (fun a => (f a : ℂ)) (-η) * dft3 m (fun a => (f a : ℂ)) η := fun η => by
          rw [← hstar η, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        rw [Complex.ofReal_sum]; simp_rw [hns]
        have hinv : ∀ x : ZMod (3 ^ m), ∑ η : ZMod (3 ^ m), e3 m (η * x) =
            if x = 0 then ((3 ^ m : ℕ) : ℂ) else 0 := by
          intro x; by_cases hx : x = 0
          · subst hx; simp [ZMod.card]
          · simp only [hx, ↓reduceIte]
            have hne1 : e3 m x ≠ 1 := e3_ne_one_of_ne_zero hx
            have hsh : e3 m x * ∑ η : ZMod (3 ^ m), e3 m (η * x) = ∑ η : ZMod (3 ^ m), e3 m (η * x) := by
              rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun η => ?_
              have he : (Equiv.addRight 1 : ZMod (3 ^ m) ≃ ZMod (3 ^ m)) η = η + 1 := rfl
              rw [he, ← e3_add]; congr 1; ring
            exact (mul_eq_zero.mp (by linear_combination hsh : (e3 m x - 1) * _ = 0)).resolve_left
              (sub_ne_zero.mpr hne1)
        have hexp :
            ∑ η : ZMod (3 ^ m), dft3 m (fun a => (f a : ℂ)) (-η) * dft3 m (fun a => (f a : ℂ)) η =
            ∑ a : ZMod (3 ^ m), ∑ c : ZMod (3 ^ m),
              (f a : ℂ) * (f c : ℂ) * ∑ η : ZMod (3 ^ m), e3 m (η * (c - a)) := by
          have hpt : ∀ η : ZMod (3 ^ m),
              dft3 m (fun a => (f a : ℂ)) (-η) * dft3 m (fun a => (f a : ℂ)) η =
              ∑ a : ZMod (3 ^ m), ∑ c : ZMod (3 ^ m),
                (f a : ℂ) * (f c : ℂ) * e3 m (η * (c - a)) := by
            intro η; unfold dft3; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have he : e3 m (-η * a) * e3 m (η * c) = e3 m (η * (c - a)) := by
              rw [← e3_add]; congr 1; ring
            calc (f a : ℂ) * e3 m (-η * a) * ((f c : ℂ) * e3 m (η * c))
                = (f a : ℂ) * (f c : ℂ) * (e3 m (-η * a) * e3 m (η * c)) := by ring
              _ = _ := by rw [he]
          simp_rw [hpt]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
        rw [hexp]; simp_rw [hinv]
        have hcoll :
            ∑ a : ZMod (3 ^ m), ∑ c : ZMod (3 ^ m),
              (f a : ℂ) * (f c : ℂ) * (if c - a = 0 then ((3 ^ m : ℕ) : ℂ) else 0) =
            ((3 ^ m : ℕ) : ℂ) * ∑ a : ZMod (3 ^ m), ((f a) ^ 2 : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp only [sub_self, ↓reduceIte]; ring
          · intro c _ hne; simp only [sub_ne_zero.mpr hne, ↓reduceIte, mul_zero]
          · intro h; exact (h (Finset.mem_univ a)).elim
        rw [hcoll, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
        congr 1; refine Finset.sum_congr rfl fun a _ => by push_cast; rfl
      exact_mod_cast hC
    rw [← hparseval (b + 1) μ, ← hparseval b μprev]
    have hsplit : ∑ η : ZMod (3 ^ (b + 1)), ‖dft3 (b + 1) (fun y => (μ y : ℂ)) η‖ ^ 2 =
        (∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun η => η.val % 3 = 0),
          ‖dft3 (b + 1) (fun y => (μ y : ℂ)) η‖ ^ 2) +
        (∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun η => η.val % 3 ≠ 0),
          ‖dft3 (b + 1) (fun y => (μ y : ℂ)) η‖ ^ 2) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    have hdiv3_eq : ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun η => η.val % 3 = 0),
          ‖dft3 (b + 1) (fun y => (μ y : ℂ)) η‖ ^ 2 =
        ∑ ξ : ZMod (3 ^ b), ‖dft3 b (fun y => (μprev y : ℂ)) ξ‖ ^ 2 := by
      have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
      refine (Finset.sum_bij (fun (ξ : ZMod (3 ^ b)) _ => ((3 * ξ.val : ℕ) : ZMod (3 ^ (b + 1))))
        ?_ ?_ ?_ ?_).symm
      · intro ξ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : 3 * ξ.val < 3 ^ (b + 1) := by have := ξ.val_lt; omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
      · intro ξ₁ _ ξ₂ _ h
        have hv := congrArg ZMod.val h
        have hlt1 : 3 * ξ₁.val < 3 ^ (b + 1) := by have := ξ₁.val_lt; omega
        have hlt2 : 3 * ξ₂.val < 3 ^ (b + 1) := by have := ξ₂.val_lt; omega
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        exact ZMod.val_injective (3 ^ b) (by omega)
      · intro η hη
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη
        refine ⟨((η.val / 3 : ℕ) : ZMod (3 ^ b)), Finset.mem_univ _, ?_⟩
        apply ZMod.val_injective
        have hdiv_lt : η.val / 3 < 3 ^ b := by have := η.val_lt; omega
        have hv1 : ((η.val / 3 : ℕ) : ZMod (3 ^ b)).val = η.val / 3 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
        rw [hv1, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := η.val_lt; omega)]; omega
      · intro ξ _
        congr 2
        -- Prove dft3 (b + 1) μ (3 * ξ) = dft3 b μprev ξ!
        have he3_3 : ∀ x : ZMod (3 ^ (b + 1)),
            e3 (b + 1) (((3 * ξ.val : ℕ) : ZMod (3 ^ (b + 1))) * x) =
              e3 b (ξ * ((x.val : ℕ) : ZMod (3 ^ b))) := by
          intro x
          have hc1 : ((3 * ξ.val : ℕ) : ZMod (3 ^ (b + 1))) * x =
              ((3 * (ξ.val * x.val) : ℕ) : ZMod (3 ^ (b + 1))) := by
            push_cast; rw [ZMod.natCast_zmod_val]; ring
          have hc2 : ξ * ((x.val : ℕ) : ZMod (3 ^ b)) = ((ξ.val * x.val : ℕ) : ZMod (3 ^ b)) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          have hmod3 : ∀ k : ℕ, (3 * k) % 3 ^ (b + 1) = 3 * (k % 3 ^ b) := fun k => by
            rw [pow_succ' 3 b, Nat.mul_mod_mul_left]
          rw [hc1, hc2, e3_eq_exp_ofReal, e3_eq_exp_ofReal, ZMod.val_natCast, ZMod.val_natCast, hmod3]
          congr 1; push_cast
          have h3ne : (3 : ℂ) ≠ 0 := by norm_num
          rw [pow_succ' (3 : ℂ) b]
          field_simp [h3ne]
        unfold dft3
        simp_rw [he3_3]
        -- Group x by fiber over y : ZMod (3 ^ b)!
        have hC_fib : ∑ x : ZMod (3 ^ (b + 1)),
            (μ x : ℂ) * e3 b (ξ * ((x.val : ℕ) : ZMod (3 ^ b))) =
            ∑ y : ZMod (3 ^ b), (μprev y : ℂ) * e3 b (ξ * y) := by
          let e : ZMod (3 ^ (b + 1)) ≃ ZMod (3 ^ b) × Fin 3 :=
            { toFun := fun x => (((x.val : ℕ) : ZMod (3 ^ b)),
                ⟨x.val / 3 ^ b, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h3p]; exact x.val_lt)⟩)
              invFun := fun yc => ((yc.1.val + yc.2.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))
              left_inv := fun x => by
                dsimp only
                have hmod : ((x.val : ℕ) : ZMod (3 ^ b)).val = x.val % 3 ^ b := by rw [ZMod.val_natCast]
                rw [hmod]
                have hdm := Nat.div_add_mod x.val (3 ^ b)
                have heq : x.val % 3 ^ b + x.val / 3 ^ b * 3 ^ b = x.val := by linarith
                rw [heq, ZMod.natCast_zmod_val]
              right_inv := fun ⟨y, c⟩ => by
                dsimp only
                have hlt : y.val + c.val * 3 ^ b < 3 ^ (b + 1) := by
                  have hc1 : (c.val + 1) * 3 ^ b ≤ 3 * 3 ^ b := Nat.mul_le_mul_right _ c.isLt
                  nlinarith [y.val_lt, h3p]
                apply Prod.ext
                · apply ZMod.val_injective
                  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
                    add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.val_lt]
                · apply Fin.ext; dsimp only
                  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
                    add_comm, mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt y.val_lt, add_zero] }
          rw [Fintype.sum_equiv e _ (fun yc => (μ (e.symm yc) : ℂ) * e3 b (ξ * yc.1)) (fun x => by
              rw [e.symm_apply_apply]; rfl),
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Fin.sum_univ_three]
          dsimp only [e, Equiv.coe_fn_symm_mk]
          simp only [Fin.val_zero, zero_mul, add_zero, Fin.val_one, one_mul, Fin.val_two]
          rw [← hmarg y]; push_cast; ring
        exact hC_fib.symm
    linarith
  have hm := syrMeasureP_and_shifted_marginal_eq hp0 hp1 b
  exact ⟨hgen _ _ hm.1, hgen _ _ hm.2⟩

/-- Exact split-half fiber amplitude `F_{a,b}(x_0, η) ∈ ℂ` (`[JB1]`):
`∑_{x ≡ x_0 (mod 3^a)} ∑_{s : ZMod (2·3^b)} syrJointP v_min p b a x s · e3 (a+b+1) (η.val * x) · dft3 (b+1) μ_{b+1} (η · 2^{-s})`! -/
noncomputable def splitHalfFiberAmp (v_min : ℕ) (p : ℝ) (a b : ℕ)
    (ν : ZMod (3 ^ (b + 1)) → ℝ) (x0 : ZMod (3 ^ a)) (η : ZMod (3 ^ (b + 1))) : ℂ :=
  ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (a + (b + 1))))).filter (fun x => ((x.val : ℕ) : ZMod (3 ^ a)) = x0),
    ∑ s : ZMod (2 * 3 ^ b),
      (syrJointP v_min p b a x s : ℂ) *
        e3 (a + (b + 1)) (((η.val : ℕ) : ZMod (3 ^ (a + (b + 1)))) * x) *
        dft3 (b + 1) (fun y => (ν y : ℂ)) (η * (inv2ModThreePow (b + 1)) ^ s.val)

private theorem dft3_convJoint_eq (v_min : ℕ) (p : ℝ) (a b : ℕ)
    (ν : ZMod (3 ^ (b + 1)) → ℝ) (ξ : ZMod (3 ^ (a + (b + 1)))) :
    dft3 (a + (b + 1))
      (fun z => ((∑ s : ZMod (2 * 3 ^ b), ∑ y : ZMod (3 ^ (b + 1)),
        syrJointP v_min p b a (z - splitShiftTerm a b s y) s * ν y : ℝ) : ℂ)) ξ =
      ∑ x : ZMod (3 ^ (a + (b + 1))), ∑ s : ZMod (2 * 3 ^ b),
        (syrJointP v_min p b a x s : ℂ) * e3 (a + (b + 1)) (ξ * x) *
          dft3 (b + 1) (fun y => (ν y : ℂ))
            (((ξ.val : ℕ) : ZMod (3 ^ (b + 1))) * (inv2ModThreePow (b + 1)) ^ s.val) := by
  unfold dft3
  have hpush : ∀ z : ZMod (3 ^ (a + (b + 1))),
      ((∑ s : ZMod (2 * 3 ^ b), ∑ y : ZMod (3 ^ (b + 1)),
        syrJointP v_min p b a (z - splitShiftTerm a b s y) s * ν y : ℝ) : ℂ) *
        e3 (a + (b + 1)) (ξ * z) =
      ∑ s : ZMod (2 * 3 ^ b), ∑ y : ZMod (3 ^ (b + 1)),
        (syrJointP v_min p b a (z - splitShiftTerm a b s y) s : ℂ) * (ν y : ℂ) *
          e3 (a + (b + 1)) (ξ * z) := by
    intro z; rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by rw [Complex.ofReal_mul]
  simp_rw [hpush]
  rw [Finset.sum_comm]
  have hinner : ∀ s : ZMod (2 * 3 ^ b),
      ∑ z : ZMod (3 ^ (a + (b + 1))), ∑ y : ZMod (3 ^ (b + 1)),
        (syrJointP v_min p b a (z - splitShiftTerm a b s y) s : ℂ) * (ν y : ℂ) *
          e3 (a + (b + 1)) (ξ * z) =
      ∑ x : ZMod (3 ^ (a + (b + 1))),
        (syrJointP v_min p b a x s : ℂ) * e3 (a + (b + 1)) (ξ * x) *
          ∑ y : ZMod (3 ^ (b + 1)), (ν y : ℂ) *
            e3 (b + 1) ((((ξ.val : ℕ) : ZMod (3 ^ (b + 1))) * (inv2ModThreePow (b + 1)) ^ s.val) * y) := by
    intro s
    rw [Finset.sum_comm]
    have hshift_z : ∀ y : ZMod (3 ^ (b + 1)),
        ∑ z : ZMod (3 ^ (a + (b + 1))),
          (syrJointP v_min p b a (z - splitShiftTerm a b s y) s : ℂ) * (ν y : ℂ) *
            e3 (a + (b + 1)) (ξ * z) =
        ∑ x : ZMod (3 ^ (a + (b + 1))),
          (syrJointP v_min p b a x s : ℂ) * e3 (a + (b + 1)) (ξ * x) *
            ((ν y : ℂ) *
              e3 (b + 1) ((((ξ.val : ℕ) : ZMod (3 ^ (b + 1))) * (inv2ModThreePow (b + 1)) ^ s.val) * y)) := by
      intro y
      let e : ZMod (3 ^ (a + (b + 1))) ≃ ZMod (3 ^ (a + (b + 1))) :=
        Equiv.subRight (splitShiftTerm a b s y)
      refine Fintype.sum_equiv e _ _ fun z => ?_
      have he : e z = z - splitShiftTerm a b s y := rfl
      rw [he]
      have hz_eq : z = (z - splitShiftTerm a b s y) + splitShiftTerm a b s y := by ring
      have he3_shift : e3 (a + (b + 1)) (ξ * splitShiftTerm a b s y) =
          e3 (b + 1) ((((ξ.val : ℕ) : ZMod (3 ^ (b + 1))) * (inv2ModThreePow (b + 1)) ^ s.val) * y) := by
        unfold splitShiftTerm
        have hc1 : ξ * ((3 ^ a * ((inv2ModThreePow (b + 1)) ^ s.val * y).val : ℕ) : ZMod (3 ^ (a + (b + 1)))) =
            ((3 ^ a * (ξ.val * ((inv2ModThreePow (b + 1)) ^ s.val * y).val) : ℕ) : ZMod (3 ^ (a + (b + 1)))) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        have hc2 : (((ξ.val : ℕ) : ZMod (3 ^ (b + 1))) * (inv2ModThreePow (b + 1)) ^ s.val) * y =
            ((ξ.val * ((inv2ModThreePow (b + 1)) ^ s.val * y).val : ℕ) : ZMod (3 ^ (b + 1))) := by
          rw [mul_assoc]; push_cast; rw [ZMod.natCast_zmod_val]
        have hmod_a : ∀ k : ℕ, (3 ^ a * k) % 3 ^ (a + (b + 1)) = 3 ^ a * (k % 3 ^ (b + 1)) := fun k => by
          rw [pow_add 3 a (b + 1), Nat.mul_mod_mul_left]
        rw [hc1, hc2, e3_eq_exp_ofReal, e3_eq_exp_ofReal, ZMod.val_natCast, ZMod.val_natCast, hmod_a]
        congr 1; push_cast
        have h3ne : (3 : ℂ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
        rw [pow_add (3 : ℂ) a (b + 1)]
        field_simp [h3ne]
      have harg : e3 (a + (b + 1)) (ξ * z) =
          e3 (a + (b + 1)) (ξ * (z - splitShiftTerm a b s y)) *
          e3 (b + 1) ((((ξ.val : ℕ) : ZMod (3 ^ (b + 1))) * (inv2ModThreePow (b + 1)) ^ s.val) * y) := by
        conv_lhs => rw [hz_eq]
        rw [mul_add, e3_add, he3_shift]
      rw [harg]; ring
    simp_rw [hshift_z]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
  simp_rw [hinner]
  rw [Finset.sum_comm]

/-- **EXACT SPLIT-HALF PARSEVAL IDENTITY (`[JB1]`, ALL `a, b : ℕ`, ALL `p ∈ (0, 1)`, BOTH `TRUE` & `SHIFT`!)**:
`shellL2P p (a + b) = 3^a · ∑_{x0 : ZMod (3^a)} ∑_{η ∈ (ℤ/3^(b+1) ℤ)^×} ‖splitHalfFiberAmp 1 p a b (syrMeasureP p (b+1)) x0 η‖^2`
(and identically for `SHIFT` `shiftedShellL2P p (a + b)` with `v_min = 0`!)! -/
theorem exact_split_half_parseval_identity {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a b : ℕ) :
    (shellL2P p (a + b) =
      ((3 ^ a : ℕ) : ℝ) * ∑ x0 : ZMod (3 ^ a),
        ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun η => η.val % 3 ≠ 0),
          ‖splitHalfFiberAmp 1 p a b (syrMeasureP p (b + 1)) x0 η‖ ^ 2) ∧
    (shiftedShellL2P p (a + b) =
      ((3 ^ a : ℕ) : ℝ) * ∑ x0 : ZMod (3 ^ a),
        ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun η => η.val % 3 ≠ 0),
          ‖splitHalfFiberAmp 0 p a b (shiftedSyrMeasureP p (b + 1)) x0 η‖ ^ 2) := by
  -- Prove a unified split-half Parseval lemma for any (v_min, ν, μ_ab) satisfying the convolution identity!
  have hgen : ∀ (v_min : ℕ) (ν : ZMod (3 ^ (b + 1)) → ℝ),
      let μ_ab : ZMod (3 ^ (a + (b + 1))) → ℝ := fun z =>
        ∑ s : ZMod (2 * 3 ^ b), ∑ y : ZMod (3 ^ (b + 1)),
          syrJointP v_min p b a (z - splitShiftTerm a b s y) s * ν y
      ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ (a + (b + 1))))).filter (fun ξ => ξ.val % 3 ≠ 0),
        ‖dft3 (a + (b + 1)) (fun z => (μ_ab z : ℂ)) ξ‖ ^ 2 =
      ((3 ^ a : ℕ) : ℝ) * ∑ x0 : ZMod (3 ^ a),
        ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun η => η.val % 3 ≠ 0),
          ‖splitHalfFiberAmp v_min p a b ν x0 η‖ ^ 2 := by
    intro v_min ν μ_ab
    -- Complex Parseval on ZMod (3^a)!
    have hparseval_C : ∀ (f : ZMod (3 ^ a) → ℂ),
        ∑ j : ZMod (3 ^ a), ‖∑ x0 : ZMod (3 ^ a), f x0 * e3 a (j * x0)‖ ^ 2 =
          ((3 ^ a : ℕ) : ℝ) * ∑ x0 : ZMod (3 ^ a), ‖f x0‖ ^ 2 := by
      intro f
      have hC : ((∑ j : ZMod (3 ^ a), ‖∑ x0 : ZMod (3 ^ a), f x0 * e3 a (j * x0)‖ ^ 2 : ℝ) : ℂ) =
          (((3 ^ a : ℕ) : ℝ) * ∑ x0 : ZMod (3 ^ a), ‖f x0‖ ^ 2 : ℝ) := by
        have hinv : ∀ x : ZMod (3 ^ a), ∑ j : ZMod (3 ^ a), e3 a (j * x) =
            if x = 0 then ((3 ^ a : ℕ) : ℂ) else 0 := by
          intro x; by_cases hx : x = 0
          · subst hx; simp [ZMod.card]
          · simp only [hx, ↓reduceIte]
            have hne1 : e3 a x ≠ 1 := e3_ne_one_of_ne_zero hx
            have hsh : e3 a x * ∑ j : ZMod (3 ^ a), e3 a (j * x) = ∑ j : ZMod (3 ^ a), e3 a (j * x) := by
              rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun j => ?_
              have he : (Equiv.addRight 1 : ZMod (3 ^ a) ≃ ZMod (3 ^ a)) j = j + 1 := rfl
              rw [he, ← e3_add]; congr 1; ring
            exact (mul_eq_zero.mp (by linear_combination hsh : (e3 a x - 1) * _ = 0)).resolve_left
              (sub_ne_zero.mpr hne1)
        have hpt : ∀ j : ZMod (3 ^ a),
            ((‖∑ x0 : ZMod (3 ^ a), f x0 * e3 a (j * x0)‖ ^ 2 : ℝ) : ℂ) =
            ∑ x0 : ZMod (3 ^ a), ∑ y0 : ZMod (3 ^ a),
              starRingEnd ℂ (f x0) * f y0 * e3 a (j * (y0 - x0)) := by
          intro j
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x0 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y0 _ => ?_
          rw [map_mul, e3_conj]
          have he : e3 a (-(j * x0)) * e3 a (j * y0) = e3 a (j * (y0 - x0)) := by
            rw [← e3_add]; congr 1; ring
          calc starRingEnd ℂ (f x0) * e3 a (-(j * x0)) * (f y0 * e3 a (j * y0))
              = starRingEnd ℂ (f x0) * f y0 * (e3 a (-(j * x0)) * e3 a (j * y0)) := by ring
            _ = _ := by rw [he]
        rw [Complex.ofReal_sum]; simp_rw [hpt]
        rw [Finset.sum_comm]
        have hswap : ∀ x0 : ZMod (3 ^ a),
            ∑ j : ZMod (3 ^ a), ∑ y0 : ZMod (3 ^ a),
              starRingEnd ℂ (f x0) * f y0 * e3 a (j * (y0 - x0)) =
            ∑ y0 : ZMod (3 ^ a),
              starRingEnd ℂ (f x0) * f y0 * ∑ j : ZMod (3 ^ a), e3 a (j * (y0 - x0)) := by
          intro x0; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y0 _ => by rw [Finset.mul_sum]
        simp_rw [hswap, hinv]
        have hcoll : ∀ x0 : ZMod (3 ^ a),
            ∑ y0 : ZMod (3 ^ a),
              starRingEnd ℂ (f x0) * f y0 * (if y0 - x0 = 0 then ((3 ^ a : ℕ) : ℂ) else 0) =
            ((3 ^ a : ℕ) : ℂ) * ((‖f x0‖ ^ 2 : ℝ) : ℂ) := by
          intro x0
          rw [Finset.sum_eq_single x0]
          · simp only [sub_self, ↓reduceIte, ← Complex.normSq_eq_conj_mul_self,
              Complex.normSq_eq_norm_sq]; ring
          · intro y0 _ hne; simp only [sub_ne_zero.mpr hne, ↓reduceIte, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hcoll, ← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
      exact_mod_cast hC
    -- Biject ξ ∈ U_{a+b+1} with (η ∈ U_{b+1}, j : ZMod (3^a)) via ξ = η.val + 3^(b+1) * j.val!
    have h3ab : 3 ^ (a + (b + 1)) = 3 ^ (b + 1) * 3 ^ a := by rw [pow_add, mul_comm]
    let Ub := (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun η => η.val % 3 ≠ 0)
    let Uab := (Finset.univ : Finset (ZMod (3 ^ (a + (b + 1))))).filter (fun ξ => ξ.val % 3 ≠ 0)
    have hbij :
        ∑ ξ ∈ Uab, ‖dft3 (a + (b + 1)) (fun z => (μ_ab z : ℂ)) ξ‖ ^ 2 =
        ∑ η ∈ Ub, ∑ j : ZMod (3 ^ a),
          ‖dft3 (a + (b + 1)) (fun z => (μ_ab z : ℂ))
            ((η.val + 3 ^ (b + 1) * j.val : ℕ) : ZMod (3 ^ (a + (b + 1))))‖ ^ 2 := by
      rw [← Finset.sum_product']
      refine (Finset.sum_bij
        (fun (ηj : ZMod (3 ^ (b + 1)) × ZMod (3 ^ a)) _ =>
          ((ηj.1.val + 3 ^ (b + 1) * ηj.2.val : ℕ) : ZMod (3 ^ (a + (b + 1)))))
        ?_ ?_ ?_ ?_).symm
      · intro ⟨η, j⟩ hηj
        simp only [Finset.mem_product, Ub, Uab, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hηj ⊢
        have hlt : η.val + 3 ^ (b + 1) * j.val < 3 ^ (a + (b + 1)) := by
          have h1 := η.val_lt; have h2 := j.val_lt
          have h3 : (j.val + 1) * 3 ^ (b + 1) ≤ 3 ^ a * 3 ^ (b + 1) := Nat.mul_le_mul_right _ h2
          nlinarith [h3ab]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have hmod3 : ∀ m n : ℕ, (m + 3 ^ (b + 1) * n) % 3 = m % 3 := fun m n => by
          rw [pow_succ' 3 b, mul_assoc, Nat.add_mul_mod_self_left]
        rw [hmod3]; exact hηj
      · intro ⟨η₁, j₁⟩ _ ⟨η₂, j₂⟩ _ h
        have hlt1 : η₁.val + 3 ^ (b + 1) * j₁.val < 3 ^ (a + (b + 1)) := by
          have h1 := η₁.val_lt; have h2 := j₁.val_lt
          have h3 : (j₁.val + 1) * 3 ^ (b + 1) ≤ 3 ^ a * 3 ^ (b + 1) := Nat.mul_le_mul_right _ h2
          nlinarith [h3ab]
        have hlt2 : η₂.val + 3 ^ (b + 1) * j₂.val < 3 ^ (a + (b + 1)) := by
          have h1 := η₂.val_lt; have h2 := j₂.val_lt
          have h3 : (j₂.val + 1) * 3 ^ (b + 1) ≤ 3 ^ a * 3 ^ (b + 1) := Nat.mul_le_mul_right _ h2
          nlinarith [h3ab]
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        have hmod := congrArg (· % 3 ^ (b + 1)) hv
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt η₁.val_lt, Nat.mod_eq_of_lt η₂.val_lt] at hmod
        have hdiv := congrArg (· / 3 ^ (b + 1)) hv
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt η₁.val_lt, Nat.div_eq_of_lt η₂.val_lt, zero_add, zero_add] at hdiv
        exact Prod.ext (ZMod.val_injective _ hmod) (ZMod.val_injective _ hdiv)
      · intro ξ hξ
        simp only [Uab, Finset.mem_filter, Finset.mem_univ, true_and] at hξ
        let η : ZMod (3 ^ (b + 1)) := ((ξ.val % 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 1)))
        let j : ZMod (3 ^ a) := ((ξ.val / 3 ^ (b + 1) : ℕ) : ZMod (3 ^ a))
        have hηv : η.val = ξ.val % 3 ^ (b + 1) := by
          dsimp only [η]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
        have hjlt : ξ.val / 3 ^ (b + 1) < 3 ^ a := by
          exact Nat.div_lt_of_lt_mul (by rw [← h3ab]; exact ξ.val_lt)
        have hjv : j.val = ξ.val / 3 ^ (b + 1) := by
          dsimp only [j]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjlt]
        refine ⟨(η, j), ?_, ?_⟩
        · simp only [Finset.mem_product, Ub, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          have h3dvd : 3 ∣ 3 ^ (b + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
          rw [hηv, Nat.mod_mod_of_dvd _ h3dvd]; exact hξ
        · have heq_nat : η.val + 3 ^ (b + 1) * j.val = ξ.val := by
            rw [hηv, hjv, add_comm]; exact Nat.div_add_mod ξ.val (3 ^ (b + 1))
          rw [heq_nat, ZMod.natCast_zmod_val]
      · intro _ _; rfl
    rw [hbij]
    -- For each fixed η ∈ Ub, express dft3 at η.val + 3^(b+1) * j.val as a ZMod (3^a) DFT of splitHalfFiberAmp!
    have hfor_η : ∀ η ∈ Ub,
        ∑ j : ZMod (3 ^ a),
          ‖dft3 (a + (b + 1)) (fun z => (μ_ab z : ℂ))
            ((η.val + 3 ^ (b + 1) * j.val : ℕ) : ZMod (3 ^ (a + (b + 1))))‖ ^ 2 =
        ((3 ^ a : ℕ) : ℝ) * ∑ x0 : ZMod (3 ^ a), ‖splitHalfFiberAmp v_min p a b ν x0 η‖ ^ 2 := by
      intro η _
      rw [← hparseval_C (fun x0 => splitHalfFiberAmp v_min p a b ν x0 η)]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      set ξ : ZMod (3 ^ (a + (b + 1))) := ((η.val + 3 ^ (b + 1) * j.val : ℕ) : ZMod (3 ^ (a + (b + 1))))
      rw [dft3_convJoint_eq]
      have hξ_proj : ((ξ.val : ℕ) : ZMod (3 ^ (b + 1))) = η := by
        have hlt : η.val + 3 ^ (b + 1) * j.val < 3 ^ (a + (b + 1)) := by
          have h1 := η.val_lt; have h2 := j.val_lt
          have h3 : (j.val + 1) * 3 ^ (b + 1) ≤ 3 ^ a * 3 ^ (b + 1) := Nat.mul_le_mul_right _ h2
          nlinarith [h3ab]
        apply ZMod.val_injective
        dsimp only [ξ]
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt η.val_lt]
      have he3_split : ∀ x : ZMod (3 ^ (a + (b + 1))),
          e3 (a + (b + 1)) (ξ * x) =
            e3 (a + (b + 1)) (((η.val : ℕ) : ZMod (3 ^ (a + (b + 1)))) * x) *
            e3 a (j * ((x.val : ℕ) : ZMod (3 ^ a))) := by
        intro x
        have hξ_eq : ξ = ((η.val : ℕ) : ZMod (3 ^ (a + (b + 1)))) +
            ((3 ^ (b + 1) * j.val : ℕ) : ZMod (3 ^ (a + (b + 1)))) := by
          dsimp only [ξ]; push_cast; rfl
        rw [hξ_eq, add_mul, e3_add]
        congr 1
        have hc1 : ((3 ^ (b + 1) * j.val : ℕ) : ZMod (3 ^ (a + (b + 1)))) * x =
            ((3 ^ (b + 1) * (j.val * x.val) : ℕ) : ZMod (3 ^ (a + (b + 1)))) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        have hc2 : j * ((x.val : ℕ) : ZMod (3 ^ a)) = ((j.val * x.val : ℕ) : ZMod (3 ^ a)) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        have hmod_b : ∀ k : ℕ, (3 ^ (b + 1) * k) % 3 ^ (a + (b + 1)) = 3 ^ (b + 1) * (k % 3 ^ a) := fun k => by
          rw [h3ab, Nat.mul_mod_mul_left]
        rw [hc1, hc2, e3_eq_exp_ofReal, e3_eq_exp_ofReal, ZMod.val_natCast, ZMod.val_natCast, hmod_b]
        congr 1; push_cast
        have h3ne : (3 : ℂ) ^ (b + 1) ≠ 0 := pow_ne_zero (b + 1) (by norm_num)
        rw [pow_add (3 : ℂ) a (b + 1)]
        field_simp [h3ne]
      simp_rw [hξ_proj, he3_split]
      -- Partition x : ZMod (3^(a+(b+1))) by fiber x0 = (x.val : ZMod (3^a))!
      have hpart :
          ∑ x : ZMod (3 ^ (a + (b + 1))), ∑ s : ZMod (2 * 3 ^ b),
            (syrJointP v_min p b a x s : ℂ) *
              (e3 (a + (b + 1)) (((η.val : ℕ) : ZMod (3 ^ (a + (b + 1)))) * x) *
                e3 a (j * ((x.val : ℕ) : ZMod (3 ^ a)))) *
              dft3 (b + 1) (fun y => (ν y : ℂ)) (η * (inv2ModThreePow (b + 1)) ^ s.val) =
          ∑ x0 : ZMod (3 ^ a),
            ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (a + (b + 1))))).filter
              (fun x => ((x.val : ℕ) : ZMod (3 ^ a)) = x0),
              (∑ s : ZMod (2 * 3 ^ b),
                (syrJointP v_min p b a x s : ℂ) *
                  e3 (a + (b + 1)) (((η.val : ℕ) : ZMod (3 ^ (a + (b + 1)))) * x) *
                  dft3 (b + 1) (fun y => (ν y : ℂ)) (η * (inv2ModThreePow (b + 1)) ^ s.val)) *
                e3 a (j * x0) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod (3 ^ (a + (b + 1))) =>
            ((x.val : ℕ) : ZMod (3 ^ a))) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x hx => ?_
        have hxeq : ((x.val : ℕ) : ZMod (3 ^ a)) = x0 := (Finset.mem_filter.mp hx).2
        rw [hxeq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hpart]
      refine Finset.sum_congr rfl fun x0 _ => by unfold splitHalfFiberAmp; rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl hfor_η, ← Finset.mul_sum, Finset.sum_comm]
  have hconv := syrJointP_conv_eq hp0 hp1 b a
  have hsh_ab := shellL2P_and_shifted_eq_dft3_units_sum hp0 hp1 (a + b)
  have hexp : a + b + 1 = a + (b + 1) := by omega
  constructor
  · have h1 := hgen 1 (syrMeasureP p (b + 1))
    dsimp only at h1; simp_rw [hconv.1] at h1
    rw [hsh_ab.1]; revert h1; rw [← hexp]; intro h1; exact h1
  · have h2 := hgen 0 (shiftedSyrMeasureP p (b + 1))
    dsimp only at h2; simp_rw [hconv.2] at h2
    rw [hsh_ab.2]; revert h2; rw [← hexp]; intro h2; exact h2

/-- **`5`-LINE UNIVERSAL SUBMULTIPLICATIVE SHELL BOUND (`[JB1]`, ALL `a, b : ℕ`, ALL `p ∈ (0, 1)`, BOTH `TRUE` & `SHIFT`!)**:
Bypassing ALL transfer-operator Barriers #1–#9 via fiberwise weighted Cauchy–Schwarz + bijectivity of
`η ↦ η · 2^{-s}` on `(ℤ/3^(b+1) ℤ)^×`:
1. **`shellL2P p (a + b) ≤ syrL2P p a * shellL2P p b`** (`TRUE`),
2. **`shiftedShellL2P p (a + b) ≤ shiftedSyrL2P p a * shiftedShellL2P p b`** (`SHIFT`),
3. **`shellL2 (a + b) ≤ syrL2P (1 / 2) a * shellL2 b`** (critical Collatz `p = 1/2`!)! -/
theorem shellL2P_universal_submultiplicative_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a b : ℕ) :
    shellL2P p (a + b) ≤ syrL2P p a * shellL2P p b ∧
    shiftedShellL2P p (a + b) ≤ shiftedSyrL2P p a * shiftedShellL2P p b ∧
    shellL2 (a + b) ≤ syrL2P (1 / 2) a * shellL2 b := by
  -- Helper: weighted Cauchy–Schwarz on a finite sum of nonneg real weights w_i times complex vectors z_i!
  have hcs_fin : ∀ {ι : Type} (S : Finset ι) (w : ι → ℝ) (z : ι → ℂ),
      (∀ i ∈ S, 0 ≤ w i) →
      ‖∑ i ∈ S, (w i : ℂ) * z i‖ ^ 2 ≤ (∑ i ∈ S, w i) * (∑ i ∈ S, w i * ‖z i‖ ^ 2) := by
    intro ι S w z hw
    have htri : ‖∑ i ∈ S, (w i : ℂ) * z i‖ ≤ ∑ i ∈ S, w i * ‖z i‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i hi => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
    have hnn1 : 0 ≤ ‖∑ i ∈ S, (w i : ℂ) * z i‖ := norm_nonneg _
    have hsq_le : ‖∑ i ∈ S, (w i : ℂ) * z i‖ ^ 2 ≤ (∑ i ∈ S, w i * ‖z i‖) ^ 2 := by nlinarith
    refine le_trans hsq_le ?_
    -- Standard weighted Cauchy–Schwarz: (∑ w_i a_i)^2 ≤ (∑ w_i)(∑ w_i a_i^2) via double sum!
    have hdiff : (∑ i ∈ S, w i) * (∑ j ∈ S, w j * ‖z j‖ ^ 2) - (∑ i ∈ S, w i * ‖z i‖) ^ 2 =
        (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S, w i * w j * (‖z i‖ - ‖z j‖) ^ 2 := by
      have h1 : ∑ i ∈ S, ∑ j ∈ S, w i * w j * (‖z i‖ - ‖z j‖) ^ 2 =
          (∑ i ∈ S, w i * ‖z i‖ ^ 2) * (∑ j ∈ S, w j) +
          (∑ i ∈ S, w i) * (∑ j ∈ S, w j * ‖z j‖ ^ 2) -
          2 * (∑ i ∈ S, w i * ‖z i‖) * (∑ j ∈ S, w j * ‖z j‖) := by
        have hpt : ∀ i ∈ S, ∑ j ∈ S, w i * w j * (‖z i‖ - ‖z j‖) ^ 2 =
            (w i * ‖z i‖ ^ 2) * (∑ j ∈ S, w j) + w i * (∑ j ∈ S, w j * ‖z j‖ ^ 2) -
              2 * (w i * ‖z i‖) * (∑ j ∈ S, w j * ‖z j‖) := by
          intro i _
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [h1]; ring
    have hnn : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * (‖z i‖ - ‖z j‖) ^ 2 :=
      Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
        mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
    linarith
  -- Helper: bijectivity of η ↦ η * (inv2ModThreePow (b'+1))^s.val on U_{b'} = {η : η.val % 3 ≠ 0}!
  have hrot_sum : ∀ (b' : ℕ) (ν : ZMod (3 ^ (b' + 1)) → ℝ) (s : ZMod (2 * 3 ^ b')),
      ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (b' + 1)))).filter (fun η => η.val % 3 ≠ 0),
        ‖dft3 (b' + 1) (fun y => (ν y : ℂ)) (η * (inv2ModThreePow (b' + 1)) ^ s.val)‖ ^ 2 =
      ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (b' + 1)))).filter (fun η => η.val % 3 ≠ 0),
        ‖dft3 (b' + 1) (fun y => (ν y : ℂ)) η‖ ^ 2 := by
    intro b' ν s
    have h3dvd : 3 ∣ 3 ^ (b' + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    have h2inv : (2 : ZMod (3 ^ (b' + 1))) ^ s.val * (inv2ModThreePow (b' + 1)) ^ s.val = 1 := by
      rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
    have h2m_all : ∀ k : ℕ, 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
      intro k
      induction k with
      | zero => left; decide
      | succ k ihk => rw [pow_succ, Nat.mul_mod]; rcases ihk with h | h <;> rw [h] <;> decide
    have hmod3_mul2 : ∀ (k : ℕ) (u : ZMod (3 ^ (b' + 1))),
        ((2 : ZMod (3 ^ (b' + 1))) ^ k * u).val % 3 = 0 ↔ u.val % 3 = 0 := by
      intro k u
      have hc : (2 : ZMod (3 ^ (b' + 1))) ^ k * u = ((2 ^ k * u.val : ℕ) : ZMod (3 ^ (b' + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.mul_mod]
      rcases h2m_all k with h | h <;> rw [h] <;> omega
    refine Finset.sum_bij (fun η _ => η * (inv2ModThreePow (b' + 1)) ^ s.val) ?_ ?_ ?_ ?_
    · intro η hη
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη ⊢
      intro h0
      have h1 : ((2 : ZMod (3 ^ (b' + 1))) ^ s.val * (η * (inv2ModThreePow (b' + 1)) ^ s.val)).val % 3 = 0 :=
        (hmod3_mul2 s.val _).mpr h0
      have h2 : (2 : ZMod (3 ^ (b' + 1))) ^ s.val * (η * (inv2ModThreePow (b' + 1)) ^ s.val) = η := by
        calc (2 : ZMod (3 ^ (b' + 1))) ^ s.val * (η * (inv2ModThreePow (b' + 1)) ^ s.val)
            = η * ((2 : ZMod (3 ^ (b' + 1))) ^ s.val * (inv2ModThreePow (b' + 1)) ^ s.val) := by ring
          _ = η := by rw [h2inv, mul_one]
      rw [h2] at h1; exact hη h1
    · intro η₁ _ η₂ _ h
      have hmul := congrArg (· * (2 : ZMod (3 ^ (b' + 1))) ^ s.val) h
      have hinv2 : (inv2ModThreePow (b' + 1)) ^ s.val * (2 : ZMod (3 ^ (b' + 1))) ^ s.val = 1 := by
        rw [mul_comm]; exact h2inv
      rw [mul_assoc, mul_assoc, hinv2, mul_one, mul_one] at hmul
      exact hmul
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨(2 : ZMod (3 ^ (b' + 1))) ^ s.val * u, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro h0; exact hu ((hmod3_mul2 s.val u).mp h0)
      · calc (2 : ZMod (3 ^ (b' + 1))) ^ s.val * u * (inv2ModThreePow (b' + 1)) ^ s.val
            = u * ((2 : ZMod (3 ^ (b' + 1))) ^ s.val * (inv2ModThreePow (b' + 1)) ^ s.val) := by ring
          _ = u := by rw [h2inv, mul_one]
    · intro _ _; rfl
  -- Unified submultiplicative bound for any (v_min, p', b', μ_a, ν)!
  have hsub_gen : ∀ (v_min b' : ℕ) (p' : ℝ), 0 < p' → p' < 1 →
      ∀ (μ_a : ZMod (3 ^ a) → ℝ) (ν : ZMod (3 ^ (b' + 1)) → ℝ),
      (∀ x0 : ZMod (3 ^ a),
        ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (a + (b' + 1))))).filter (fun x => ((x.val : ℕ) : ZMod (3 ^ a)) = x0),
          ∑ s : ZMod (2 * 3 ^ b'), syrJointP v_min p' b' a x s = μ_a x0) →
      ((3 ^ a : ℕ) : ℝ) * ∑ x0 : ZMod (3 ^ a),
        ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (b' + 1)))).filter (fun η => η.val % 3 ≠ 0),
          ‖splitHalfFiberAmp v_min p' a b' ν x0 η‖ ^ 2 ≤
      (((3 ^ a : ℕ) : ℝ) * ∑ x0 : ZMod (3 ^ a), (μ_a x0) ^ 2) *
        (∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (b' + 1)))).filter (fun η => η.val % 3 ≠ 0),
          ‖dft3 (b' + 1) (fun y => (ν y : ℂ)) η‖ ^ 2) := by
    intro v_min b' p' hp'0 hp'1 μ_a ν hmarg
    let Ub := (Finset.univ : Finset (ZMod (3 ^ (b' + 1)))).filter (fun η => η.val % 3 ≠ 0)
    have hper_x0 : ∀ x0 : ZMod (3 ^ a),
        ∑ η ∈ Ub, ‖splitHalfFiberAmp v_min p' a b' ν x0 η‖ ^ 2 ≤
          (μ_a x0) ^ 2 * ∑ η ∈ Ub, ‖dft3 (b' + 1) (fun y => (ν y : ℂ)) η‖ ^ 2 := by
      intro x0
      let Fx := (Finset.univ : Finset (ZMod (3 ^ (a + (b' + 1))))).filter
        (fun x => ((x.val : ℕ) : ZMod (3 ^ a)) = x0)
      let P := Fx ×ˢ (Finset.univ : Finset (ZMod (2 * 3 ^ b')))
      have hsum_w : ∑ xs ∈ P, syrJointP v_min p' b' a xs.1 xs.2 = μ_a x0 := by
        dsimp only [P]; rw [Finset.sum_product]; exact hmarg x0
      have hpt : ∀ η ∈ Ub, ‖splitHalfFiberAmp v_min p' a b' ν x0 η‖ ^ 2 ≤
          μ_a x0 * ∑ xs ∈ P, syrJointP v_min p' b' a xs.1 xs.2 *
            ‖dft3 (b' + 1) (fun y => (ν y : ℂ)) (η * (inv2ModThreePow (b' + 1)) ^ xs.2.val)‖ ^ 2 := by
        intro η _
        have hrew : splitHalfFiberAmp v_min p' a b' ν x0 η =
            ∑ xs ∈ P, (syrJointP v_min p' b' a xs.1 xs.2 : ℂ) *
              (e3 (a + (b' + 1)) (((η.val : ℕ) : ZMod (3 ^ (a + (b' + 1)))) * xs.1) *
                dft3 (b' + 1) (fun y => (ν y : ℂ)) (η * (inv2ModThreePow (b' + 1)) ^ xs.2.val)) := by
          unfold splitHalfFiberAmp; dsimp only [P, Fx]; rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => by ring
        rw [hrew]
        have hcs := hcs_fin P (fun xs => syrJointP v_min p' b' a xs.1 xs.2)
          (fun xs => e3 (a + (b' + 1)) (((η.val : ℕ) : ZMod (3 ^ (a + (b' + 1)))) * xs.1) *
            dft3 (b' + 1) (fun y => (ν y : ℂ)) (η * (inv2ModThreePow (b' + 1)) ^ xs.2.val))
          (fun xs _ => syrJointP_nonneg v_min hp'0 hp'1 b' a xs.1 xs.2)
        rw [hsum_w] at hcs
        refine le_trans hcs (le_of_eq ?_)
        congr 1; refine Finset.sum_congr rfl fun xs _ => ?_
        rw [norm_mul, e3_norm, one_mul]
      refine le_trans (Finset.sum_le_sum hpt) (le_of_eq ?_)
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ xs ∈ P,
          ∑ η ∈ Ub, syrJointP v_min p' b' a xs.1 xs.2 *
            ‖dft3 (b' + 1) (fun y => (ν y : ℂ)) (η * (inv2ModThreePow (b' + 1)) ^ xs.2.val)‖ ^ 2 =
          syrJointP v_min p' b' a xs.1 xs.2 *
            ∑ η ∈ Ub, ‖dft3 (b' + 1) (fun y => (ν y : ℂ)) η‖ ^ 2 := fun xs _ => by
        rw [← Finset.mul_sum, hrot_sum b' ν xs.2]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, hsum_w]; ring
    have hsum_x0 := Finset.sum_le_sum fun x0 (_ : x0 ∈ Finset.univ) => hper_x0 x0
    rw [← Finset.sum_mul] at hsum_x0
    have hmul := mul_le_mul_of_nonneg_left hsum_x0 (by positivity : (0 : ℝ) ≤ ((3 ^ a : ℕ) : ℝ))
    linarith
  have hsplit := exact_split_half_parseval_identity hp0 hp1 a b
  have hmarg := syrJointP_marginal_eq hp0 hp1 b a
  have hsh_b := shellL2P_and_shifted_eq_dft3_units_sum hp0 hp1 b
  have h1 : shellL2P p (a + b) ≤ syrL2P p a * shellL2P p b := by
    rw [hsplit.1, hsh_b.1]; exact hsub_gen 1 b p hp0 hp1 _ _ hmarg.1
  have h2 : shiftedShellL2P p (a + b) ≤ shiftedSyrL2P p a * shiftedShellL2P p b := by
    rw [hsplit.2, hsh_b.2]; exact hsub_gen 0 b p hp0 hp1 _ _ hmarg.2
  have hhalf : shellL2 (a + b) ≤ syrL2P (1 / 2) a * shellL2 b := by
    have h12_0 : (0 : ℝ) < 1 / 2 := by norm_num
    have h12_1 : (1 / 2 : ℝ) < 1 := by norm_num
    have hs12 := exact_split_half_parseval_identity h12_0 h12_1 a (b + 1)
    have hm12 := syrJointP_marginal_eq h12_0 h12_1 (b + 1) a
    have hb12 := shellL2P_and_shifted_eq_dft3_units_sum h12_0 h12_1 (b + 1)
    rw [← shellL2P_half_eq_shellL2 (a + b), ← shellL2P_half_eq_shellL2 b,
      show a + b + 1 = a + (b + 1) by omega, hs12.1, hb12.1]
    exact hsub_gen 1 (b + 1) (1 / 2) h12_0 h12_1 _ _ hm12.1
  exact ⟨h1, h2, hhalf⟩

-- ============================================================================
-- §3. `[JB1]` + `[JC1B]` EXACT 4-WAY `OffDiag` DECOMPOSITION & PERMANENT
--     `b`-UNIFORM `a = 4` `SHIFT` `ExactColl` INJECTION VS `TRUE` ZERO COLLISIONS
-- ============================================================================

/-- Fixed-slope `(x_0, s)` fiber amplitude in the `[JC1B]` decomposition of `splitHalfFiberAmp`. -/
noncomputable def splitHalfSlopeAmp (v_min : ℕ) (p : ℝ) (a b : ℕ)
    (ν : ZMod (3 ^ (b + 1)) → ℝ) (x0 : ZMod (3 ^ a)) (s : ZMod (2 * 3 ^ b)) (η : ZMod (3 ^ (b + 1))) : ℂ :=
  (∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (a + (b + 1))))).filter (fun x => ((x.val : ℕ) : ZMod (3 ^ a)) = x0),
    (syrJointP v_min p b a x s : ℂ) * e3 (a + (b + 1)) (((η.val : ℕ) : ZMod (3 ^ (a + (b + 1)))) * x)) *
    dft3 (b + 1) (fun y => (ν y : ℂ)) (η * (inv2ModThreePow (b + 1)) ^ s.val)

/-- Same-slope total `L^2` contribution `3^a ∑_{x_0, s, η ∈ U_b} ‖splitHalfSlopeAmp‖^2`. -/
noncomputable def splitHalfSameSlopeTotal (v_min : ℕ) (p : ℝ) (a b : ℕ)
    (ν : ZMod (3 ^ (b + 1)) → ℝ) : ℝ :=
  ((3 ^ a : ℕ) : ℝ) * ∑ x0 : ZMod (3 ^ a), ∑ s : ZMod (2 * 3 ^ b),
    ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun η => η.val % 3 ≠ 0),
      ‖splitHalfSlopeAmp v_min p a b ν x0 s η‖ ^ 2

/-- Exact collision excess over the diagonal `Λ(3, p)^a`:
`(3^a ∑_{x, s} (syrJointP v_min p b a x s)^2 - Λ(3, p)^a) · shell_b`. -/
noncomputable def splitHalfExactCollExcess (v_min : ℕ) (p : ℝ) (a b : ℕ) (sh_b : ℝ) : ℝ :=
  (((3 ^ a : ℕ) : ℝ) *
    ∑ x : ZMod (3 ^ (a + (b + 1))), ∑ s : ZMod (2 * 3 ^ b), (syrJointP v_min p b a x s) ^ 2 -
    apCriticalityLambda 3 p ^ a) * sh_b

/-- Same-slope non-zero-offset phase interference `SameSlopeTotal - (3^a ∑_{x,s} J_a(x,s)^2) · shell_b`. -/
noncomputable def splitHalfSameSlopeInterf (v_min : ℕ) (p : ℝ) (a b : ℕ)
    (ν : ZMod (3 ^ (b + 1)) → ℝ) (sh_b : ℝ) : ℝ :=
  splitHalfSameSlopeTotal v_min p a b ν -
    (((3 ^ a : ℕ) : ℝ) *
      ∑ x : ZMod (3 ^ (a + (b + 1))), ∑ s : ZMod (2 * 3 ^ b), (syrJointP v_min p b a x s) ^ 2) * sh_b

/-- Cross-slope (`s ≠ s'`) interference `shell(a + b) - SameSlopeTotal`. -/
noncomputable def splitHalfDiffSlope (v_min : ℕ) (p : ℝ) (a b : ℕ)
    (ν : ZMod (3 ^ (b + 1)) → ℝ) (sh_ab : ℝ) : ℝ :=
  sh_ab - splitHalfSameSlopeTotal v_min p a b ν

/-- Exact word endpoint in `ZMod (3^(a + (b + 1)))` for `a`-step word `w : Fin a → ℕ` with shift `v_min`. -/
def jointWordEnd (v_min b : ℕ) : (a : ℕ) → (Fin a → ℕ) → ZMod (3 ^ (a + (b + 1)))
  | 0, _ => 0
  | a + 1, w =>
      (inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + w (Fin.last a)) *
        ((3 * (jointWordEnd v_min b a (fun i => w i.castSucc)).val + 1 : ℕ) : ZMod (3 ^ (a + 1 + (b + 1))))

private theorem jointWordEnd_step_iff (v_min b a v : ℕ) (y : ZMod (3 ^ (a + (b + 1))))
    (x : ZMod (3 ^ (a + 1 + (b + 1)))) :
    (inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + v) *
        ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) = x ↔
      ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + v) * x).val % 3 = 1 ∧
      (((((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + v) * x).val / 3 : ℕ) :
        ZMod (3 ^ (a + (b + 1))))) = y := by
  have hmul : (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + v) *
      (inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + v) = 1 := by
    rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
  have h3p : 3 ^ (a + 1 + (b + 1)) = 3 * 3 ^ (a + (b + 1)) := by
    rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega, pow_succ']
  constructor
  · intro h
    have h2x : (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + v) * x =
        ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) := by
      rw [← h, ← mul_assoc, hmul, one_mul]
    have hlt : 3 * y.val + 1 < 3 ^ (a + 1 + (b + 1)) := by have := y.val_lt; omega
    have hv : ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + v) * x).val = 3 * y.val + 1 := by
      rw [h2x, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hv]
    exact ⟨by omega, by rw [show (3 * y.val + 1) / 3 = y.val by omega, ZMod.natCast_zmod_val]⟩
  · rintro ⟨hmod, hy⟩
    have hlt : ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + v) * x).val / 3 < 3 ^ (a + (b + 1)) := by
      have := ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + v) * x).val_lt; omega
    have hyv : y.val = ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + v) * x).val / 3 := by
      rw [← hy, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have h3eq : 3 * y.val + 1 = ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + v) * x).val := by omega
    rw [h3eq, ZMod.natCast_zmod_val, ← mul_assoc, mul_comm ((inv2ModThreePow _) ^ _), hmul, one_mul]

private theorem syrJointP_ge_word_sum (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (b a B : ℕ) (x : ZMod (3 ^ (a + (b + 1)))) (s : ZMod (2 * 3 ^ b)) :
    (∑ w : Fin a → Fin B,
      if jointWordEnd v_min b a (fun i => (w i).val) = x ∧
         ((∑ i : Fin a, (v_min + (w i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s then
        ∏ i : Fin a, p * (1 - p) ^ (w i).val
      else 0) ≤
    syrJointP v_min p b a x s := by
  induction a generalizing s with
  | zero =>
      have huniq : (Finset.univ : Finset (Fin 0 → Fin B)) = {Fin.elim0} := by
        ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact i.elim0
      rw [huniq, Finset.sum_singleton, Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty,
        Nat.cast_zero]
      dsimp only [jointWordEnd, syrJointP]
      by_cases hx : x = 0 ∧ s = 0
      · simp only [hx.1, hx.2, and_self, ↓reduceIte, le_rfl]
      · have hx' : ¬ ((0 : ZMod (3 ^ (0 + (b + 1)))) = x ∧ (0 : ZMod (2 * 3 ^ b)) = s) := by
          rintro ⟨h1, h2⟩; exact hx ⟨h1.symm, h2.symm⟩
        simp only [hx, hx', ↓reduceIte, le_rfl]
  | succ a ih =>
      -- Finite-K truncation bound for 1 step of syrJointP!
      have hB_step : ∀ (K : ℕ) (z : ZMod (3 ^ (a + 1 + (b + 1)))) (t : ZMod (2 * 3 ^ b)),
          ∑ v ∈ Finset.range K,
            p * (1 - p) ^ v *
              (if ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + v) * z).val % 3 = 1 then
                syrJointP v_min p b a
                  (((((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + v) * z).val / 3 : ℕ) :
                    ZMod (3 ^ (a + (b + 1)))))
                  (t - ((v_min + v : ℕ) : ZMod (2 * 3 ^ b)))
              else 0) ≤
          syrJointP v_min p b (a + 1) z t := by
        intro K
        induction K with
        | zero => intro z t; simp only [Finset.range_zero, Finset.sum_empty]; exact syrJointP_nonneg v_min hp0 hp1 b (a + 1) z t
        | succ K ihK =>
            intro z t
            rw [Finset.sum_range_succ']
            have hst := syrJointP_step_eq v_min hp0 hp1 b a z t
            have hih := ihK (2 * z) (t - 1)
            have hmul := mul_le_mul_of_nonneg_left hih (by linarith : (0 : ℝ) ≤ 1 - p)
            rw [Finset.mul_sum] at hmul
            have hsh :
                ∑ k ∈ Finset.range K, p * (1 - p) ^ (k + 1) *
                  (if ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + (k + 1)) * z).val % 3 = 1 then
                    syrJointP v_min p b a
                      (((((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + (k + 1)) * z).val / 3 : ℕ) :
                        ZMod (3 ^ (a + (b + 1)))))
                      (t - ((v_min + (k + 1) : ℕ) : ZMod (2 * 3 ^ b)))
                  else 0) =
                ∑ k ∈ Finset.range K, (1 - p) * (p * (1 - p) ^ k *
                  (if ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + k) * (2 * z)).val % 3 = 1 then
                    syrJointP v_min p b a
                      (((((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + k) * (2 * z)).val / 3 : ℕ) :
                        ZMod (3 ^ (a + (b + 1)))))
                      ((t - 1) - ((v_min + k : ℕ) : ZMod (2 * 3 ^ b)))
                  else 0)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have h2k : (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + (k + 1)) * z =
                  (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + k) * (2 * z) := by
                rw [show v_min + (k + 1) = (v_min + k) + 1 by omega, pow_succ (2 : ZMod _)]; ring
              have htk : t - ((v_min + (k + 1) : ℕ) : ZMod (2 * 3 ^ b)) =
                  (t - 1) - ((v_min + k : ℕ) : ZMod (2 * 3 ^ b)) := by push_cast; ring
              rw [h2k, htk, pow_succ]; ring
            rw [hsh, pow_zero, mul_one, add_zero]
            linarith
      -- Rewrite 1-step sum via indicator over (y, s') and apply ih!
      have h1 :
          ∑ v : Fin B, p * (1 - p) ^ v.val *
            (∑ y : ZMod (3 ^ (a + (b + 1))), ∑ t : ZMod (2 * 3 ^ b),
              if (inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + v.val) *
                   ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) = x ∧
                 t + ((v_min + v.val : ℕ) : ZMod (2 * 3 ^ b)) = s then
                syrJointP v_min p b a y t
              else 0) ≤
          syrJointP v_min p b (a + 1) x s := by
        have hcoll_ys : ∀ v : ℕ,
            (∑ y : ZMod (3 ^ (a + (b + 1))), ∑ t : ZMod (2 * 3 ^ b),
              if (inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + v) *
                   ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) = x ∧
                 t + ((v_min + v : ℕ) : ZMod (2 * 3 ^ b)) = s then
                syrJointP v_min p b a y t
              else 0) =
            if ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + v) * x).val % 3 = 1 then
              syrJointP v_min p b a
                (((((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + v) * x).val / 3 : ℕ) :
                  ZMod (3 ^ (a + (b + 1)))))
                (s - ((v_min + v : ℕ) : ZMod (2 * 3 ^ b)))
            else 0 := by
          intro v
          split_ifs with hc
          · let y0 : ZMod (3 ^ (a + (b + 1))) :=
              ((((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + v) * x).val / 3 : ℕ) :
                ZMod (3 ^ (a + (b + 1))))
            let t0 : ZMod (2 * 3 ^ b) := s - ((v_min + v : ℕ) : ZMod (2 * 3 ^ b))
            rw [Finset.sum_eq_single y0]
            · rw [Finset.sum_eq_single t0]
              · have hy0 := (jointWordEnd_step_iff v_min b a v y0 x).mpr ⟨hc, rfl⟩
                have ht0 : t0 + ((v_min + v : ℕ) : ZMod (2 * 3 ^ b)) = s := by dsimp only [t0]; ring
                simp only [hy0, ht0, and_self, ↓reduceIte]; rfl
              · intro t _ hne; split_ifs with h
                · exact (hne (by dsimp only [t0]; linear_combination h.2)).elim
                · rfl
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro y _ hne; refine Finset.sum_eq_zero fun t _ => ?_
              split_ifs with h
              · exact (hne ((jointWordEnd_step_iff v_min b a v y x).mp h.1).2.symm).elim
              · rfl
            · intro h; exact (h (Finset.mem_univ _)).elim
          · refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun t _ => ?_
            split_ifs with h
            · exact (hc ((jointWordEnd_step_iff v_min b a v y x).mp h.1).1).elim
            · rfl
        simp_rw [hcoll_ys]
        rw [Fin.sum_univ_eq_sum_range (fun v => p * (1 - p) ^ v *
          (if ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + v) * x).val % 3 = 1 then
            syrJointP v_min p b a
              (((((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ (v_min + v) * x).val / 3 : ℕ) :
                ZMod (3 ^ (a + (b + 1)))))
              (s - ((v_min + v : ℕ) : ZMod (2 * 3 ^ b)))
          else 0))]
        exact hB_step B x s
      refine le_trans ?_ h1
      have hstep_ih :
          ∑ v : Fin B, p * (1 - p) ^ v.val *
            (∑ y : ZMod (3 ^ (a + (b + 1))), ∑ t : ZMod (2 * 3 ^ b),
              if (inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + v.val) *
                   ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) = x ∧
                 t + ((v_min + v.val : ℕ) : ZMod (2 * 3 ^ b)) = s then
                ∑ w' : Fin a → Fin B,
                  if jointWordEnd v_min b a (fun i => (w' i).val) = y ∧
                     ((∑ i : Fin a, (v_min + (w' i).val) : ℕ) : ZMod (2 * 3 ^ b)) = t then
                    ∏ i : Fin a, p * (1 - p) ^ (w' i).val
                  else 0
              else 0) ≤
          ∑ v : Fin B, p * (1 - p) ^ v.val *
            (∑ y : ZMod (3 ^ (a + (b + 1))), ∑ t : ZMod (2 * 3 ^ b),
              if (inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + v.val) *
                   ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) = x ∧
                 t + ((v_min + v.val : ℕ) : ZMod (2 * 3 ^ b)) = s then
                syrJointP v_min p b a y t
              else 0) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_
          (mul_nonneg hp0.le (pow_nonneg (by linarith) _))
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun t _ => ?_
        split_ifs
        · exact ih y t
        · exact le_rfl
      refine le_trans (le_of_eq ?_) hstep_ih
      have hcollapse : ∀ v : Fin B,
          p * (1 - p) ^ v.val *
            (∑ y : ZMod (3 ^ (a + (b + 1))), ∑ t : ZMod (2 * 3 ^ b),
              if (inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + v.val) *
                   ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) = x ∧
                 t + ((v_min + v.val : ℕ) : ZMod (2 * 3 ^ b)) = s then
                ∑ w' : Fin a → Fin B,
                  if jointWordEnd v_min b a (fun i => (w' i).val) = y ∧
                     ((∑ i : Fin a, (v_min + (w' i).val) : ℕ) : ZMod (2 * 3 ^ b)) = t then
                    ∏ i : Fin a, p * (1 - p) ^ (w' i).val
                  else 0
              else 0) =
          ∑ w' : Fin a → Fin B,
            if (inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + v.val) *
                 ((3 * (jointWordEnd v_min b a (fun i => (w' i).val)).val + 1 : ℕ) :
                   ZMod (3 ^ (a + 1 + (b + 1)))) = x ∧
               ((∑ i : Fin a, (v_min + (w' i).val) : ℕ) : ZMod (2 * 3 ^ b)) +
                 ((v_min + v.val : ℕ) : ZMod (2 * 3 ^ b)) = s then
              (∏ i : Fin a, p * (1 - p) ^ (w' i).val) * (p * (1 - p) ^ v.val)
            else 0 := by
        intro v
        have hswap : ∀ (y : ZMod (3 ^ (a + (b + 1)))) (t : ZMod (2 * 3 ^ b)),
            (if (inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + v.val) *
                   ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) = x ∧
                 t + ((v_min + v.val : ℕ) : ZMod (2 * 3 ^ b)) = s then
              ∑ w' : Fin a → Fin B,
                if jointWordEnd v_min b a (fun i => (w' i).val) = y ∧
                   ((∑ i : Fin a, (v_min + (w' i).val) : ℕ) : ZMod (2 * 3 ^ b)) = t then
                  ∏ i : Fin a, p * (1 - p) ^ (w' i).val
                else 0
            else 0) =
            ∑ w' : Fin a → Fin B,
              if (jointWordEnd v_min b a (fun i => (w' i).val) = y ∧
                  ((∑ i : Fin a, (v_min + (w' i).val) : ℕ) : ZMod (2 * 3 ^ b)) = t) ∧
                 ((inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + v.val) *
                   ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) = x ∧
                 t + ((v_min + v.val : ℕ) : ZMod (2 * 3 ^ b)) = s) then
                ∏ i : Fin a, p * (1 - p) ^ (w' i).val
              else 0 := by
          intro y t; split_ifs with hyt
          · refine Finset.sum_congr rfl fun w' _ => by simp only [hyt, and_true]
          · symm; refine Finset.sum_eq_zero fun w' _ => by simp only [hyt, and_false, ↓reduceIte]
        simp_rw [hswap]
        have hswap2 : ∀ y : ZMod (3 ^ (a + (b + 1))),
            ∑ t : ZMod (2 * 3 ^ b), ∑ w' : Fin a → Fin B,
              (if (jointWordEnd v_min b a (fun i => (w' i).val) = y ∧
                   ((∑ i : Fin a, (v_min + (w' i).val) : ℕ) : ZMod (2 * 3 ^ b)) = t) ∧
                  ((inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + v.val) *
                    ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) = x ∧
                  t + ((v_min + v.val : ℕ) : ZMod (2 * 3 ^ b)) = s) then
                ∏ i : Fin a, p * (1 - p) ^ (w' i).val
              else 0) =
            ∑ w' : Fin a → Fin B, ∑ t : ZMod (2 * 3 ^ b),
              (if (jointWordEnd v_min b a (fun i => (w' i).val) = y ∧
                   ((∑ i : Fin a, (v_min + (w' i).val) : ℕ) : ZMod (2 * 3 ^ b)) = t) ∧
                  ((inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + v.val) *
                    ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) = x ∧
                  t + ((v_min + v.val : ℕ) : ZMod (2 * 3 ^ b)) = s) then
                ∏ i : Fin a, p * (1 - p) ^ (w' i).val
              else 0) := fun y => Finset.sum_comm
        simp_rw [hswap2]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.sum_eq_single (jointWordEnd v_min b a (fun i => (w' i).val))]
        · rw [Finset.sum_eq_single (((∑ i : Fin a, (v_min + (w' i).val) : ℕ) : ZMod (2 * 3 ^ b)))]
          · by_cases hc : (inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + v.val) *
                ((3 * (jointWordEnd v_min b a (fun i => (w' i).val)).val + 1 : ℕ) :
                  ZMod (3 ^ (a + 1 + (b + 1)))) = x ∧
              ((∑ i : Fin a, (v_min + (w' i).val) : ℕ) : ZMod (2 * 3 ^ b)) +
                ((v_min + v.val : ℕ) : ZMod (2 * 3 ^ b)) = s
            · simp only [hc, and_self, ↓reduceIte, mul_comm]
            · simp only [hc, and_false, ↓reduceIte, mul_zero]
          · intro t _ hne; split_ifs with h; exact (hne h.1.2.symm).elim; rfl
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro y _ hne; refine Finset.sum_eq_zero fun t _ => ?_
          split_ifs with h; exact (hne h.1.1.symm).elim; rfl
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hcollapse]
      rw [← Fintype.sum_prod_type']
      let eSnoc : (Fin (a + 1) → Fin B) ≃ Fin B × (Fin a → Fin B) :=
        { toFun := fun w => (w (Fin.last a), fun i => w i.castSucc)
          invFun := fun vw => Fin.snoc vw.2 vw.1
          left_inv := fun w => by
            funext i; refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc]
            · intro j; simp [Fin.snoc]
          right_inv := fun ⟨v, w'⟩ => by
            apply Prod.ext
            · simp [Fin.snoc]
            · funext j; simp [Fin.snoc] }
      refine Fintype.sum_equiv eSnoc _ _ fun w => ?_
      dsimp only [eSnoc, Equiv.coe_fn_mk, jointWordEnd]
      simp only [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Nat.cast_add]

private theorem jointWordEnd_eq_wordNumA (v_min b a : ℕ) (w : Fin a → ℕ) :
    jointWordEnd v_min b a w =
      ((wordNumA 3 (List.ofFn (fun i => v_min + w i)) : ℕ) : ZMod (3 ^ (a + (b + 1)))) *
        (inv2ModThreePow (a + (b + 1))) ^ (List.ofFn (fun i => v_min + w i)).sum := by
  induction a with
  | zero =>
      dsimp only [jointWordEnd]
      rw [List.ofFn_zero]; dsimp only [wordNumA]; rw [Nat.cast_zero, zero_mul]
  | succ a ih =>
      dsimp only [jointWordEnd]
      rw [List.ofFn_succ', List.concat_eq_append]
      have hwn : ∀ l : List ℕ, ∀ v : ℕ, wordNumA 3 (l ++ [v]) = 3 * wordNumA 3 l + 2 ^ l.sum := by
        intro l v
        induction l with
        | nil => simp [wordNumA]
        | cons u rest ihr =>
            simp only [List.cons_append, wordNumA, List.length_append, List.length_singleton,
              List.sum_cons, ihr, pow_add, pow_one, mul_one]; ring
      rw [hwn, List.sum_append, List.sum_singleton]
      set w' : Fin a → ℕ := fun i => w i.castSucc
      set S' : ℕ := (List.ofFn (fun i => v_min + w' i)).sum
      set N' : ℕ := wordNumA 3 (List.ofFn (fun i => v_min + w' i))
      have h3p : 3 ^ (a + 1 + (b + 1)) = 3 * 3 ^ (a + (b + 1)) := by
        rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega, pow_succ']
      have hlift : ((3 * (jointWordEnd v_min b a w').val : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) =
          (3 : ZMod (3 ^ (a + 1 + (b + 1)))) * (N' : ZMod (3 ^ (a + 1 + (b + 1)))) *
            (inv2ModThreePow (a + 1 + (b + 1))) ^ S' := by
        have hmul2 : (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ S' *
            ((3 * (jointWordEnd v_min b a w').val : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) =
            (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ S' *
              ((3 : ZMod (3 ^ (a + 1 + (b + 1)))) * (N' : ZMod (3 ^ (a + 1 + (b + 1)))) *
                (inv2ModThreePow (a + 1 + (b + 1))) ^ S') := by
          have hmod_a : (2 ^ S' * (jointWordEnd v_min b a w').val) % 3 ^ (a + (b + 1)) =
              N' % 3 ^ (a + (b + 1)) := by
            have h1 := ih w'
            have h2 := congrArg ((2 : ZMod (3 ^ (a + (b + 1)))) ^ S' * ·) h1
            have hinv : (2 : ZMod (3 ^ (a + (b + 1)))) ^ S' * (inv2ModThreePow (a + (b + 1))) ^ S' = 1 := by
              rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
            have h2' : (2 : ZMod (3 ^ (a + (b + 1)))) ^ S' * jointWordEnd v_min b a w' =
                (N' : ZMod (3 ^ (a + (b + 1)))) := by
              calc (2 : ZMod (3 ^ (a + (b + 1)))) ^ S' * jointWordEnd v_min b a w'
                  = (N' : ZMod (3 ^ (a + (b + 1)))) *
                      ((2 : ZMod (3 ^ (a + (b + 1)))) ^ S' * (inv2ModThreePow (a + (b + 1))) ^ S') := by
                        rw [h2]; ring
                _ = (N' : ZMod (3 ^ (a + (b + 1)))) := by rw [hinv, mul_one]
            have hv := congrArg ZMod.val h2'
            have hc : (2 : ZMod (3 ^ (a + (b + 1)))) ^ S' * jointWordEnd v_min b a w' =
                ((2 ^ S' * (jointWordEnd v_min b a w').val : ℕ) : ZMod (3 ^ (a + (b + 1)))) := by
              push_cast; rw [ZMod.natCast_zmod_val]
            rw [hc, ZMod.val_natCast, ZMod.val_natCast] at hv; exact hv
          have hrhs : (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ S' *
              ((3 : ZMod (3 ^ (a + 1 + (b + 1)))) * (N' : ZMod (3 ^ (a + 1 + (b + 1)))) *
                (inv2ModThreePow (a + 1 + (b + 1))) ^ S') =
              ((3 * N' : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) := by
            have hinv : (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ S' *
                (inv2ModThreePow (a + 1 + (b + 1))) ^ S' = 1 := by
              rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
            calc (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ S' *
                  ((3 : ZMod (3 ^ (a + 1 + (b + 1)))) * (N' : ZMod (3 ^ (a + 1 + (b + 1)))) *
                    (inv2ModThreePow (a + 1 + (b + 1))) ^ S')
                = 3 * (N' : ZMod (3 ^ (a + 1 + (b + 1)))) *
                    ((2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ S' *
                      (inv2ModThreePow (a + 1 + (b + 1))) ^ S') := by ring
              _ = ((3 * N' : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) := by rw [hinv, mul_one]; push_cast; rfl
          rw [hrhs]
          have hlhs : (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ S' *
              ((3 * (jointWordEnd v_min b a w').val : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) =
              ((3 * (2 ^ S' * (jointWordEnd v_min b a w').val) : ℕ) : ZMod (3 ^ (a + 1 + (b + 1)))) := by
            push_cast; ring
          rw [hlhs]
          apply ZMod.val_injective
          rw [ZMod.val_natCast, ZMod.val_natCast, h3p, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod_a]
        have hinv := congrArg ((inv2ModThreePow (a + 1 + (b + 1))) ^ S' * ·) hmul2
        have h1 : (inv2ModThreePow (a + 1 + (b + 1))) ^ S' *
            (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ S' = 1 := by
          rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
        rw [← mul_assoc, ← mul_assoc, h1, one_mul, one_mul] at hinv
        exact hinv
      have hinvS : (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ S' *
          (inv2ModThreePow (a + 1 + (b + 1))) ^ S' = 1 := by
        rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
      rw [Nat.cast_add, hlift, pow_add (inv2ModThreePow (a + 1 + (b + 1))) S' (v_min + w (Fin.last a))]
      push_cast
      calc (inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + w (Fin.last a)) *
            (3 * (N' : ZMod (3 ^ (a + 1 + (b + 1)))) * (inv2ModThreePow (a + 1 + (b + 1))) ^ S' + 1)
          = (3 * (N' : ZMod (3 ^ (a + 1 + (b + 1)))) * (inv2ModThreePow (a + 1 + (b + 1))) ^ S' +
              (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ S' * (inv2ModThreePow (a + 1 + (b + 1))) ^ S') *
              (inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + w (Fin.last a)) := by rw [hinvS]; ring
        _ = (3 * (N' : ZMod (3 ^ (a + 1 + (b + 1)))) + (2 : ZMod (3 ^ (a + 1 + (b + 1)))) ^ S') *
              ((inv2ModThreePow (a + 1 + (b + 1))) ^ S' *
                (inv2ModThreePow (a + 1 + (b + 1))) ^ (v_min + w (Fin.last a))) := by ring

/-- **EXACT 4-WAY `OffDiag` DECOMPOSITION (`[JB1]` + `[JC1B]`, ALL `a, b : ℕ`, ALL `p ∈ (0, 1)`, BOTH `TRUE` & `SHIFT`!)**:
`shellL2P p (a + b) = apCriticalityLambda 3 p ^ a * shellL2P p b + ExactCollExcess + SameSlopeInterf + DiffSlope`,
with unconditional **`0 ≤ ExactCollExcess`** (for BOTH `TRUE` and `SHIFT`)! -/
theorem split_half_four_way_offdiag_decomposition {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a b : ℕ) :
    (shellL2P p (a + b) =
      apCriticalityLambda 3 p ^ a * shellL2P p b +
      splitHalfExactCollExcess 1 p a b (shellL2P p b) +
      splitHalfSameSlopeInterf 1 p a b (syrMeasureP p (b + 1)) (shellL2P p b) +
      splitHalfDiffSlope 1 p a b (syrMeasureP p (b + 1)) (shellL2P p (a + b))) ∧
    (shiftedShellL2P p (a + b) =
      apCriticalityLambda 3 p ^ a * shiftedShellL2P p b +
      splitHalfExactCollExcess 0 p a b (shiftedShellL2P p b) +
      splitHalfSameSlopeInterf 0 p a b (shiftedSyrMeasureP p (b + 1)) (shiftedShellL2P p b) +
      splitHalfDiffSlope 0 p a b (shiftedSyrMeasureP p (b + 1)) (shiftedShellL2P p (a + b))) ∧
    (0 ≤ splitHalfExactCollExcess 1 p a b (shellL2P p b) ∧
     0 ≤ splitHalfExactCollExcess 0 p a b (shiftedShellL2P p b)) := by
  have hdiag_ge : ∀ v_min : ℕ,
      apCriticalityLambda 3 p ^ a ≤
        ((3 ^ a : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (a + (b + 1))), ∑ s : ZMod (2 * 3 ^ b),
          (syrJointP v_min p b a x s) ^ 2 := by
    intro v_min
    let r : ℝ := 1 - p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hr2_lt1 : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
    have h2p_pos : 0 < 2 - p := by linarith
    have hfin : ∀ B : ℕ, (apCriticalityLambda 3 p * (1 - r ^ (2 * B))) ^ a ≤
        ((3 ^ a : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (a + (b + 1))), ∑ s : ZMod (2 * 3 ^ b),
          (syrJointP v_min p b a x s) ^ 2 := by
      intro B
      let wt : (Fin a → Fin B) → ℝ := fun w => ∏ i : Fin a, p * r ^ (w i).val
      have hwt_nn : ∀ w, 0 ≤ wt w := fun w => Finset.prod_nonneg fun i _ => by positivity
      have hsq : ∑ w : Fin a → Fin B, (wt w) ^ 2 ≤
          ∑ x : ZMod (3 ^ (a + (b + 1))), ∑ s : ZMod (2 * 3 ^ b), (syrJointP v_min p b a x s) ^ 2 := by
        have hpt : ∀ (x : ZMod (3 ^ (a + (b + 1)))) (s : ZMod (2 * 3 ^ b)),
            (∑ w : Fin a → Fin B,
              if jointWordEnd v_min b a (fun i => (w i).val) = x ∧
                 ((∑ i : Fin a, (v_min + (w i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s then
                wt w else 0) ^ 2 ≤
            (syrJointP v_min p b a x s) ^ 2 := by
          intro x s
          have hle := syrJointP_ge_word_sum v_min hp0 hp1 b a B x s
          have hnn : 0 ≤ ∑ w : Fin a → Fin B,
              if jointWordEnd v_min b a (fun i => (w i).val) = x ∧
                 ((∑ i : Fin a, (v_min + (w i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s then
                wt w else 0 := Finset.sum_nonneg fun w _ => by split_ifs; exact hwt_nn w; exact le_rfl
          nlinarith
        have hdiag_le : ∀ (x : ZMod (3 ^ (a + (b + 1)))) (s : ZMod (2 * 3 ^ b)),
            ∑ w : Fin a → Fin B,
              (if jointWordEnd v_min b a (fun i => (w i).val) = x ∧
                  ((∑ i : Fin a, (v_min + (w i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s then
                (wt w) ^ 2 else 0) ≤
            (∑ w : Fin a → Fin B,
              if jointWordEnd v_min b a (fun i => (w i).val) = x ∧
                 ((∑ i : Fin a, (v_min + (w i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s then
                wt w else 0) ^ 2 := by
          intro x s
          rw [sq, Finset.sum_mul]
          refine Finset.sum_le_sum fun w₁ _ => ?_
          rw [Finset.mul_sum]
          have h1 := Finset.single_le_sum
            (f := fun w₂ : Fin a → Fin B =>
              (if jointWordEnd v_min b a (fun i => (w₁ i).val) = x ∧
                  ((∑ i : Fin a, (v_min + (w₁ i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s then wt w₁ else 0) *
              (if jointWordEnd v_min b a (fun i => (w₂ i).val) = x ∧
                  ((∑ i : Fin a, (v_min + (w₂ i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s then wt w₂ else 0))
            (fun w₂ _ => mul_nonneg (by split_ifs; exact hwt_nn w₁; exact le_rfl)
              (by split_ifs; exact hwt_nn w₂; exact le_rfl))
            (Finset.mem_univ w₁)
          refine le_trans (le_of_eq ?_) h1
          split_ifs <;> ring
        refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ =>
          le_trans (hdiag_le x s) (hpt x s))
        symm
        have hswap1 : ∀ x : ZMod (3 ^ (a + (b + 1))),
            ∑ s : ZMod (2 * 3 ^ b), ∑ w : Fin a → Fin B,
              (if jointWordEnd v_min b a (fun i => (w i).val) = x ∧
                  ((∑ i : Fin a, (v_min + (w i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s then
                (wt w) ^ 2 else 0) =
            ∑ w : Fin a → Fin B, ∑ s : ZMod (2 * 3 ^ b),
              (if jointWordEnd v_min b a (fun i => (w i).val) = x ∧
                  ((∑ i : Fin a, (v_min + (w i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s then
                (wt w) ^ 2 else 0) := fun x => Finset.sum_comm
        simp_rw [hswap1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_eq_single (jointWordEnd v_min b a (fun i => (w i).val))]
        · rw [Finset.sum_eq_single (((∑ i : Fin a, (v_min + (w i).val) : ℕ) : ZMod (2 * 3 ^ b)))]
          · simp only [and_self, ↓reduceIte]
          · intro s _ hne; simp only [hne.symm, and_false, ↓reduceIte]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hne; refine Finset.sum_eq_zero fun s _ => by simp only [hne.symm, false_and, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hgeom : ∑ v : Fin B, (p * r ^ v.val) ^ 2 = p * (1 - r ^ (2 * B)) / (2 - p) := by
        rw [Fin.sum_univ_eq_sum_range (fun v => (p * r ^ v) ^ 2)]
        have ht : ∀ v : ℕ, (p * r ^ v) ^ 2 = p ^ 2 * (r ^ 2) ^ v := fun v => by
          rw [mul_pow, ← pow_mul, mul_comm v 2, pow_mul]
        simp_rw [ht, ← Finset.mul_sum]
        rw [geom_sum_eq hr2_lt1.ne, ← pow_mul]
        have hr21 : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2_lt1.ne
        field_simp [hr21, h2p_pos.ne']
        have hp_eq : p = 1 - r := by dsimp only [r]; ring
        rw [hp_eq]; ring
      have heval : ∑ w : Fin a → Fin B, (wt w) ^ 2 = (p * (1 - r ^ (2 * B)) / (2 - p)) ^ a := by
        have hpw : ∀ w : Fin a → Fin B, (wt w) ^ 2 = ∏ i : Fin a, (p * r ^ (w i).val) ^ 2 := fun w => by
          dsimp only [wt]; rw [Finset.prod_pow]
        simp_rw [hpw]
        rw [← Fintype.prod_sum (fun (_ : Fin a) (v : Fin B) => (p * r ^ v.val) ^ 2),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, hgeom]
      rw [heval] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ ((3 ^ a : ℕ) : ℝ))
      have hscale : ((3 ^ a : ℕ) : ℝ) * (p * (1 - r ^ (2 * B)) / (2 - p)) ^ a =
          (apCriticalityLambda 3 p * (1 - r ^ (2 * B))) ^ a := by
        unfold apCriticalityLambda
        rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
        congr 1; ring
      linarith
    have ht_r2B : Tendsto (fun B : ℕ => r ^ (2 * B)) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hr0.le 2) hr2_lt1
      simpa only [pow_mul] using h
    have ht_1B : Tendsto (fun B : ℕ => 1 - r ^ (2 * B)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub ht_r2B
    have ht_lam : Tendsto (fun B : ℕ => (apCriticalityLambda 3 p * (1 - r ^ (2 * B))) ^ a) atTop
        (𝓝 (apCriticalityLambda 3 p ^ a)) := by
      have h := ((tendsto_const_nhds (x := apCriticalityLambda 3 p)).mul ht_1B).pow a
      simpa only [mul_one] using h
    exact le_of_tendsto ht_lam (Eventually.of_forall hfin)
  have hpos := ((pure_shell_tFour_parseval_and_amplification_cone hp0 hp1).1 b).2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold splitHalfExactCollExcess splitHalfSameSlopeInterf splitHalfDiffSlope; ring
  · unfold splitHalfExactCollExcess splitHalfSameSlopeInterf splitHalfDiffSlope; ring
  · unfold splitHalfExactCollExcess; exact mul_nonneg (by linarith [hdiag_ge 1]) hpos.1.le
  · unfold splitHalfExactCollExcess; exact mul_nonneg (by linarith [hdiag_ge 0]) hpos.2.le

/-- **PERMANENT `b`-UNIFORM `a = 4` `SHIFT` `ExactColl` INJECTION VS `TRUE` ZERO AFFINE COLLISIONS (`[JB1]` + `[JC1B]`)**:
1. For **`SHIFT` (`v_min = 0`) at `a = 4`**, for **EVERY `b : ℕ`** and **EVERY `p ∈ (0, 1)`**:
   `162 * p^8 * (1 - p)^8 / (1 - (1 - p)^2) * shiftedShellL2P p b ≤ splitHalfExactCollExcess 0 p 4 b`
   (strictly `> 0`, **INDEPENDENT OF `b`** — at critical `p = 1/2`: **`≥ (27 / 8192) · shiftedShellL2P (1 / 2) b`** ∀ `b : ℕ`!)!
2. Contrasted with **`TRUE` (`v_min = 1`)**, where **ZERO** pairs of distinct words have equal affine maps at ANY `a : ℕ`! -/
theorem shift_a4_permanent_b_uniform_exact_coll_injection_vs_true :
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ b : ℕ,
      (162 * p ^ 8 * (1 - p) ^ 8 / (1 - (1 - p) ^ 2)) * shiftedShellL2P p b ≤
        splitHalfExactCollExcess 0 p 4 b (shiftedShellL2P p b)) ∧
    (∀ b : ℕ,
      (27 / 8192 : ℝ) * shiftedShellL2P (1 / 2) b ≤
        splitHalfExactCollExcess 0 (1 / 2) 4 b (shiftedShellL2P (1 / 2) b)) ∧
    (∀ (a : ℕ) (w₁ w₂ : Fin a → ℕ),
      (∀ i, 1 ≤ w₁ i) → (∀ i, 1 ≤ w₂ i) →
      (∀ x : ℚ, affineComposeA 3 (List.ofFn w₁) x = affineComposeA 3 (List.ofFn w₂) x) →
      w₁ = w₂) := by
  have hall_p : ∀ {p : ℝ}, 0 < p → p < 1 → ∀ b : ℕ,
      (162 * p ^ 8 * (1 - p) ^ 8 / (1 - (1 - p) ^ 2)) * shiftedShellL2P p b ≤
        splitHalfExactCollExcess 0 p 4 b (shiftedShellL2P p b) := by
    intro p hp0 hp1 b
    let r : ℝ := 1 - p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hr2_lt1 : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
    have h2p_pos : 0 < 2 - p := by linarith
    have hsh_pos : 0 < shiftedShellL2P p b :=
      ((pure_shell_tFour_parseval_and_amplification_cone hp0 hp1).1 b).2.2.2.1.2
    -- Prove 81 * ∑_{x,s} (syrJointP 0 p b 4 x s)^2 ≥ Λ(3, p)^4 + 162 p^8 r^8 / (1 - r^2) via K → ∞!
    have hcoeff_ge :
        apCriticalityLambda 3 p ^ 4 + 162 * p ^ 8 * r ^ 8 / (1 - r ^ 2) ≤
        ((3 ^ 4 : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (4 + (b + 1))), ∑ s : ZMod (2 * 3 ^ b),
          (syrJointP 0 p b 4 x s) ^ 2 := by
      have hfin : ∀ K : ℕ,
          (apCriticalityLambda 3 p * (1 - r ^ (2 * (5 + K)))) ^ 4 +
            162 * p ^ 8 * r ^ 8 * (1 - r ^ (2 * K)) / (1 - r ^ 2) ≤
          ((3 ^ 4 : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (4 + (b + 1))), ∑ s : ZMod (2 * 3 ^ b),
            (syrJointP 0 p b 4 x s) ^ 2 := by
        intro K
        let B := 5 + K
        let W := Fin 4 → Fin B
        let wt : W → ℝ := fun w => ∏ i : Fin 4, p * r ^ (w i).val
        have hwt_nn : ∀ w : W, 0 ≤ wt w := fun w => Finset.prod_nonneg fun i _ => by positivity
        let mk1 : Fin K → W := fun k =>
          ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩, ⟨k.val, by have := k.isLt; omega⟩]
        let mk2 : Fin K → W := fun k =>
          ![⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k.val + 2, by have := k.isLt; omega⟩]
        -- Verify IDENTICAL (jointWordEnd, sum) for mk1 k and mk2 k!
        have hcoll : ∀ k : Fin K,
            jointWordEnd 0 b 4 (fun i => (mk1 k i).val) = jointWordEnd 0 b 4 (fun i => (mk2 k i).val) ∧
            ((∑ i : Fin 4, (0 + (mk1 k i).val) : ℕ) : ZMod (2 * 3 ^ b)) =
              ((∑ i : Fin 4, (0 + (mk2 k i).val) : ℕ) : ZMod (2 * 3 ^ b)) := by
          intro k
          have hl1 : List.ofFn (fun i : Fin 4 => 0 + (mk1 k i).val) = [0, 0, 4, k.val] := by
            simp [mk1]
          have hl2 : List.ofFn (fun i : Fin 4 => 0 + (mk2 k i).val) = [1, 0, 1, k.val + 2] := by
            simp [mk2]
          have hsum_eq : ∑ i : Fin 4, (0 + (mk1 k i).val) = ∑ i : Fin 4, (0 + (mk2 k i).val) := by
            rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [mk1, mk2, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]; omega
          have hnum_eq : wordNumA 3 [0, 0, 4, k.val] = wordNumA 3 [1, 0, 1, k.val + 2] := by
            simp only [wordNumA, List.length_cons, List.length_nil]; norm_num
          have hlsum_eq : ([0, 0, 4, k.val] : List ℕ).sum = ([1, 0, 1, k.val + 2] : List ℕ).sum := by
            simp; omega
          refine ⟨?_, by rw [hsum_eq]⟩
          rw [jointWordEnd_eq_wordNumA, jointWordEnd_eq_wordNumA, hl1, hl2, hnum_eq, hlsum_eq]
        -- Three pairwise-disjoint colliding sets in W × W!
        let S_diag : Finset (W × W) := Finset.univ.image (fun w : W => (w, w))
        let S_fwd : Finset (W × W) := Finset.univ.image (fun k : Fin K => (mk1 k, mk2 k))
        let S_bwd : Finset (W × W) := Finset.univ.image (fun k : Fin K => (mk2 k, mk1 k))
        have hdisj_df : Disjoint S_diag S_fwd := by
          rw [Finset.disjoint_left]; intro z h1 h2
          simp only [S_diag, S_fwd, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
          obtain ⟨w, rfl⟩ := h1; obtain ⟨k, hk⟩ := h2
          have h12 : mk1 k = mk2 k := (congrArg Prod.fst hk).trans (congrArg Prod.snd hk).symm
          have hv : (mk1 k 0).val = (mk2 k 0).val := congrArg (fun f => (f 0).val) h12
          simp only [mk1, mk2, Matrix.cons_val_zero] at hv; omega
        have hdisj_db : Disjoint S_diag S_bwd := by
          rw [Finset.disjoint_left]; intro z h1 h2
          simp only [S_diag, S_bwd, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
          obtain ⟨w, rfl⟩ := h1; obtain ⟨k, hk⟩ := h2
          have h12 : mk2 k = mk1 k := (congrArg Prod.fst hk).trans (congrArg Prod.snd hk).symm
          have hv : (mk2 k 0).val = (mk1 k 0).val := congrArg (fun f => (f 0).val) h12
          simp only [mk1, mk2, Matrix.cons_val_zero] at hv; omega
        have hdisj_fb : Disjoint S_fwd S_bwd := by
          rw [Finset.disjoint_left]; intro z h1 h2
          simp only [S_fwd, S_bwd, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
          obtain ⟨k₁, rfl⟩ := h1; obtain ⟨k₂, hk⟩ := h2
          have h12 : mk2 k₂ = mk1 k₁ := congrArg Prod.fst hk
          have hv : (mk2 k₂ 0).val = (mk1 k₁ 0).val := congrArg (fun f => (f 0).val) h12
          simp only [mk1, mk2, Matrix.cons_val_zero] at hv; omega
        have hinj_fwd : Set.InjOn (fun k : Fin K => (mk1 k, mk2 k)) ↑(Finset.univ : Finset (Fin K)) := by
          intro k₁ _ k₂ _ h
          have hv : (mk1 k₁ 3).val = (mk1 k₂ 3).val := congrArg (fun p => (p.1 3).val) h
          simp only [mk1, Matrix.cons_val] at hv
          exact Fin.ext hv
        have hinj_bwd : Set.InjOn (fun k : Fin K => (mk2 k, mk1 k)) ↑(Finset.univ : Finset (Fin K)) := by
          intro k₁ _ k₂ _ h
          exact hinj_fwd (Finset.mem_univ k₁) (Finset.mem_univ k₂)
            (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        -- Pair-sum lower bound for ∑_{x, s} (syrJointP 0 p b 4 x s)^2!
        have hsq_ge :
            ∑ z : W × W,
              (if jointWordEnd 0 b 4 (fun i => (z.1 i).val) = jointWordEnd 0 b 4 (fun i => (z.2 i).val) ∧
                  ((∑ i : Fin 4, (0 + (z.1 i).val) : ℕ) : ZMod (2 * 3 ^ b)) =
                    ((∑ i : Fin 4, (0 + (z.2 i).val) : ℕ) : ZMod (2 * 3 ^ b)) then
                wt z.1 * wt z.2 else 0) ≤
            ∑ x : ZMod (3 ^ (4 + (b + 1))), ∑ s : ZMod (2 * 3 ^ b), (syrJointP 0 p b 4 x s) ^ 2 := by
          have hpt : ∀ (x : ZMod (3 ^ (4 + (b + 1)))) (s : ZMod (2 * 3 ^ b)),
              (∑ w : W,
                if jointWordEnd 0 b 4 (fun i => (w i).val) = x ∧
                   ((∑ i : Fin 4, (0 + (w i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s then
                  wt w else 0) ^ 2 ≤
              (syrJointP 0 p b 4 x s) ^ 2 := by
            intro x s
            have hle := syrJointP_ge_word_sum 0 hp0 hp1 b 4 B x s
            have hnn : 0 ≤ ∑ w : W,
                if jointWordEnd 0 b 4 (fun i => (w i).val) = x ∧
                   ((∑ i : Fin 4, (0 + (w i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s then
                  wt w else 0 := Finset.sum_nonneg fun w _ => by split_ifs; exact hwt_nn w; exact le_rfl
            nlinarith
          refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ => hpt x s)
          have hexp : ∀ (x : ZMod (3 ^ (4 + (b + 1)))) (s : ZMod (2 * 3 ^ b)),
              (∑ w : W,
                if jointWordEnd 0 b 4 (fun i => (w i).val) = x ∧
                   ((∑ i : Fin 4, (0 + (w i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s then
                  wt w else 0) ^ 2 =
              ∑ z : W × W,
                if (jointWordEnd 0 b 4 (fun i => (z.1 i).val) = x ∧
                    ((∑ i : Fin 4, (0 + (z.1 i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s) ∧
                   (jointWordEnd 0 b 4 (fun i => (z.2 i).val) = x ∧
                    ((∑ i : Fin 4, (0 + (z.2 i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s) then
                  wt z.1 * wt z.2 else 0 := by
            intro x s; rw [sq, Finset.sum_mul, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun w₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w₂ _ => ?_
            split_ifs <;> simp_all
          simp_rw [hexp]
          symm
          have hswap1 : ∀ x : ZMod (3 ^ (4 + (b + 1))),
              ∑ s : ZMod (2 * 3 ^ b), ∑ z : W × W,
                (if (jointWordEnd 0 b 4 (fun i => (z.1 i).val) = x ∧
                     ((∑ i : Fin 4, (0 + (z.1 i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s) ∧
                    (jointWordEnd 0 b 4 (fun i => (z.2 i).val) = x ∧
                     ((∑ i : Fin 4, (0 + (z.2 i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s) then
                  wt z.1 * wt z.2 else 0) =
              ∑ z : W × W, ∑ s : ZMod (2 * 3 ^ b),
                (if (jointWordEnd 0 b 4 (fun i => (z.1 i).val) = x ∧
                     ((∑ i : Fin 4, (0 + (z.1 i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s) ∧
                    (jointWordEnd 0 b 4 (fun i => (z.2 i).val) = x ∧
                     ((∑ i : Fin 4, (0 + (z.2 i).val) : ℕ) : ZMod (2 * 3 ^ b)) = s) then
                  wt z.1 * wt z.2 else 0) := fun x => Finset.sum_comm
          simp_rw [hswap1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single (jointWordEnd 0 b 4 (fun i => (z.1 i).val))]
          · rw [Finset.sum_eq_single (((∑ i : Fin 4, (0 + (z.1 i).val) : ℕ) : ZMod (2 * 3 ^ b)))]
            · by_cases h12 : jointWordEnd 0 b 4 (fun i => (z.1 i).val) =
                  jointWordEnd 0 b 4 (fun i => (z.2 i).val) ∧
                ((∑ i : Fin 4, (0 + (z.1 i).val) : ℕ) : ZMod (2 * 3 ^ b)) =
                  ((∑ i : Fin 4, (0 + (z.2 i).val) : ℕ) : ZMod (2 * 3 ^ b))
              · simp only [h12.1, h12.2, and_self, ↓reduceIte]
              · simp only [h12, ↓reduceIte]
                split_ifs with h
                · exact (h12 ⟨h.2.1.symm, h.2.2.symm⟩).elim
                · rfl
            · intro s _ hne; split_ifs with h; exact (hne h.1.2.symm).elim; rfl
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro x _ hne; refine Finset.sum_eq_zero fun s _ => ?_
            split_ifs with h; exact (hne h.1.1.symm).elim; rfl
          · intro h; exact (h (Finset.mem_univ _)).elim
        -- Evaluate sums on S_diag ∪ S_fwd ∪ S_bwd!
        have hgeom : ∑ v : Fin B, (p * r ^ v.val) ^ 2 = p * (1 - r ^ (2 * B)) / (2 - p) := by
          rw [Fin.sum_univ_eq_sum_range (fun v => (p * r ^ v) ^ 2)]
          have ht : ∀ v : ℕ, (p * r ^ v) ^ 2 = p ^ 2 * (r ^ 2) ^ v := fun v => by
            rw [mul_pow, ← pow_mul, mul_comm v 2, pow_mul]
          simp_rw [ht, ← Finset.mul_sum]
          rw [geom_sum_eq hr2_lt1.ne, ← pow_mul]
          have hr21 : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2_lt1.ne
          field_simp [hr21, h2p_pos.ne']
          have hp_eq : p = 1 - r := by dsimp only [r]; ring
          rw [hp_eq]; ring
        have hdiag_val : ∑ z ∈ S_diag, wt z.1 * wt z.2 = (p * (1 - r ^ (2 * B)) / (2 - p)) ^ 4 := by
          have hinj : Set.InjOn (fun w : W => (w, w)) ↑(Finset.univ : Finset W) :=
            fun _ _ _ _ h => congrArg Prod.fst h
          rw [Finset.sum_image hinj]
          have hsq : ∀ w : W, wt w * wt w = ∏ i : Fin 4, (p * r ^ (w i).val) ^ 2 := fun w => by
            dsimp only [wt]; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => (sq _).symm
          simp_rw [hsq]
          rw [← Fintype.prod_sum (fun (_ : Fin 4) (v : Fin B) => (p * r ^ v.val) ^ 2),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, hgeom]
        have hwt_mk : ∀ k : Fin K, wt (mk1 k) * wt (mk2 k) = p ^ 8 * r ^ 8 * (r ^ 2) ^ k.val := by
          intro k
          have h1 : wt (mk1 k) = p ^ 4 * r ^ (4 + k.val) := by
            dsimp only [wt, mk1]; rw [Fin.prod_univ_four]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              pow_zero, mul_one]
            rw [pow_add r 4 k.val]; ring
          have h2 : wt (mk2 k) = p ^ 4 * r ^ (4 + k.val) := by
            dsimp only [wt, mk2]; rw [Fin.prod_univ_four]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              pow_zero, pow_one, mul_one]
            rw [pow_add r 4 k.val, pow_add r k.val 2]; ring
          rw [h1, h2]
          calc p ^ 4 * r ^ (4 + k.val) * (p ^ 4 * r ^ (4 + k.val))
              = p ^ 8 * (r ^ (4 + k.val) * r ^ (4 + k.val)) := by ring
            _ = p ^ 8 * r ^ (8 + 2 * k.val) := by
                rw [← pow_add r, show 4 + k.val + (4 + k.val) = 8 + 2 * k.val by omega]
            _ = p ^ 8 * r ^ 8 * (r ^ 2) ^ k.val := by rw [pow_add r, pow_mul r 2 k.val]; ring
        have hfwd_val : ∑ z ∈ S_fwd, wt z.1 * wt z.2 = p ^ 8 * r ^ 8 * (1 - r ^ (2 * K)) / (1 - r ^ 2) := by
          rw [Finset.sum_image hinj_fwd]
          simp_rw [hwt_mk, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (r ^ 2) ^ k),
            geom_sum_eq hr2_lt1.ne, ← pow_mul]
          have hr21 : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2_lt1.ne
          have h1r2 : 1 - r ^ 2 ≠ 0 := by linarith
          field_simp [hr21, h1r2]; ring
        have hbwd_val : ∑ z ∈ S_bwd, wt z.1 * wt z.2 = ∑ z ∈ S_fwd, wt z.1 * wt z.2 := by
          rw [Finset.sum_image hinj_fwd, Finset.sum_image hinj_bwd]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        have hsub : (∑ z ∈ S_diag, wt z.1 * wt z.2) + (∑ z ∈ S_fwd, wt z.1 * wt z.2) +
            (∑ z ∈ S_bwd, wt z.1 * wt z.2) ≤
            ∑ z : W × W,
              (if jointWordEnd 0 b 4 (fun i => (z.1 i).val) = jointWordEnd 0 b 4 (fun i => (z.2 i).val) ∧
                  ((∑ i : Fin 4, (0 + (z.1 i).val) : ℕ) : ZMod (2 * 3 ^ b)) =
                    ((∑ i : Fin 4, (0 + (z.2 i).val) : ℕ) : ZMod (2 * 3 ^ b)) then
                wt z.1 * wt z.2 else 0) := by
          have hdu : Disjoint (S_diag ∪ S_fwd) S_bwd := Finset.disjoint_union_left.mpr ⟨hdisj_db, hdisj_fb⟩
          have hrew :
              (∑ z ∈ S_diag, wt z.1 * wt z.2) + (∑ z ∈ S_fwd, wt z.1 * wt z.2) +
              (∑ z ∈ S_bwd, wt z.1 * wt z.2) =
              ∑ z ∈ (S_diag ∪ S_fwd) ∪ S_bwd,
                (if jointWordEnd 0 b 4 (fun i => (z.1 i).val) = jointWordEnd 0 b 4 (fun i => (z.2 i).val) ∧
                    ((∑ i : Fin 4, (0 + (z.1 i).val) : ℕ) : ZMod (2 * 3 ^ b)) =
                      ((∑ i : Fin 4, (0 + (z.2 i).val) : ℕ) : ZMod (2 * 3 ^ b)) then
                  wt z.1 * wt z.2 else 0) := by
            rw [Finset.sum_union hdu, Finset.sum_union hdisj_df]
            congr 1; congr 1
            · refine Finset.sum_congr rfl fun z hz => ?_
              simp only [S_diag, Finset.mem_image] at hz; obtain ⟨w, _, rfl⟩ := hz
              simp only [and_self, ↓reduceIte]
            · refine Finset.sum_congr rfl fun z hz => ?_
              simp only [S_fwd, Finset.mem_image] at hz; obtain ⟨k, _, rfl⟩ := hz
              obtain ⟨h1, h2⟩ := hcoll k; simp only [h1, h2, and_self, ↓reduceIte]
            · refine Finset.sum_congr rfl fun z hz => ?_
              simp only [S_bwd, Finset.mem_image] at hz; obtain ⟨k, _, rfl⟩ := hz
              obtain ⟨h1, h2⟩ := hcoll k; simp only [h1.symm, h2.symm, and_self, ↓reduceIte]
          rw [hrew]
          exact Finset.sum_le_univ_sum_of_nonneg fun z => by
            split_ifs; exact mul_nonneg (hwt_nn z.1) (hwt_nn z.2); exact le_rfl
        have hcomb := le_trans hsub hsq_ge
        rw [hdiag_val, hbwd_val, hfwd_val] at hcomb
        have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ ((3 ^ 4 : ℕ) : ℝ))
        have hscale : ((3 ^ 4 : ℕ) : ℝ) * (p * (1 - r ^ (2 * B)) / (2 - p)) ^ 4 =
            (apCriticalityLambda 3 p * (1 - r ^ (2 * B))) ^ 4 := by
          unfold apCriticalityLambda; norm_num; ring
        have h81 : ((3 ^ 4 : ℕ) : ℝ) = 81 := by norm_num
        rw [mul_add, mul_add, hscale, h81] at hmul
        have heq_alg : 81 * (p ^ 8 * r ^ 8 * (1 - r ^ (2 * K)) / (1 - r ^ 2)) +
            81 * (p ^ 8 * r ^ 8 * (1 - r ^ (2 * K)) / (1 - r ^ 2)) =
            162 * p ^ 8 * r ^ 8 * (1 - r ^ (2 * K)) / (1 - r ^ 2) := by ring
        rw [add_assoc, heq_alg] at hmul
        rw [h81]; dsimp only [B] at hmul; linarith
      have ht_r2K : Tendsto (fun K : ℕ => r ^ (2 * K)) atTop (𝓝 0) := by
        have h := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hr0.le 2) hr2_lt1
        simpa only [pow_mul] using h
      have ht_1K : Tendsto (fun K : ℕ => 1 - r ^ (2 * K)) atTop (𝓝 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub ht_r2K
      have ht_1MK : Tendsto (fun K : ℕ => 1 - r ^ (2 * (5 + K))) atTop (𝓝 1) := by
        have h := ht_1K.comp (tendsto_add_atTop_nat 5)
        simpa only [Function.comp_def, add_comm] using h
      have ht_lam : Tendsto (fun K : ℕ => (apCriticalityLambda 3 p * (1 - r ^ (2 * (5 + K)))) ^ 4) atTop
          (𝓝 (apCriticalityLambda 3 p ^ 4)) := by
        have h := ((tendsto_const_nhds (x := apCriticalityLambda 3 p)).mul ht_1MK).pow 4
        simpa only [mul_one] using h
      have ht_exc : Tendsto (fun K : ℕ => 162 * p ^ 8 * r ^ 8 * (1 - r ^ (2 * K)) / (1 - r ^ 2)) atTop
          (𝓝 (162 * p ^ 8 * r ^ 8 / (1 - r ^ 2))) := by
        have h := ((tendsto_const_nhds (x := 162 * p ^ 8 * r ^ 8)).mul ht_1K).div_const (1 - r ^ 2)
        simpa only [mul_one] using h
      exact le_of_tendsto (ht_lam.add ht_exc) (Eventually.of_forall hfin)
    unfold splitHalfExactCollExcess
    exact mul_le_mul_of_nonneg_right (by dsimp only [r] at hcoeff_ge; linarith) hsh_pos.le
  refine ⟨hall_p, ?_, ?_⟩
  · intro b
    have h := hall_p (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) b
    have hc : 162 * (1 / 2 : ℝ) ^ 8 * (1 - (1 / 2 : ℝ)) ^ 8 / (1 - (1 - (1 / 2 : ℝ)) ^ 2) = 27 / 8192 := by
      norm_num
    rw [hc] at h; exact h
  · exact non_mersenne_five_and_nine_shift_a_subcritical_l2_blowup_and_true_contrast.2.2 3 (by decide) (by decide)

-- ============================================================================
-- §4. `[JA1]` BARRIER #9 — ALL-`d` ZERO-MEAN `L^2_0` MULTISTEP LASOTA–YORKE
--     NON-CONTRACTION & PHASE 25 PILLAR 1 WAVE 7 MASTER CAPSTONE
-- ============================================================================

private theorem markovOpPIter_sub (p : ℝ) (m d : ℕ) (μ ν : ZMod (3 ^ m) → ℝ) :
    markovOpPIter p m d (fun y => μ y - ν y) =
      fun x => markovOpPIter p m d μ x - markovOpPIter p m d ν x := by
  induction d with
  | zero => rfl
  | succ d ihd =>
      dsimp only [markovOpPIter]
      rw [ihd, markovOpP_sub]
      rfl

private theorem markovOpPIter_l2_upper_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m d : ℕ)
    (μ : ZMod (3 ^ m) → ℝ) :
    ((3 ^ (m + d) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + d)), (markovOpPIter p m d μ x) ^ 2 ≤
      (3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2) ^ d *
        (((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (μ y) ^ 2) := by
  have h1step : ∀ (k : ℕ) (f : ZMod (3 ^ k) → ℝ),
      ((3 ^ (k + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (k + 1)), (markovOpP p k f x) ^ 2 ≤
        (3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2) *
          (((3 ^ k : ℕ) : ℝ) * ∑ y : ZMod (3 ^ k), (f y) ^ 2) := by
    intro k f
    rw [markovOpP_l2_eq_tFour_parseval hp0 hp1 k f]
    have hparseval : ∑ η : ZMod (3 ^ k), ‖dft3 k (fun a => (tFourVec k f a : ℂ)) η‖ ^ 2 =
        ((3 ^ k : ℕ) : ℝ) * ∑ y : ZMod (3 ^ k), (f y) ^ 2 := by
      have hC : ((∑ η : ZMod (3 ^ k), ‖dft3 k (fun a => (tFourVec k f a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) =
          (((3 ^ k : ℕ) : ℝ) * ∑ a : ZMod (3 ^ k), (tFourVec k f a) ^ 2 : ℝ) := by
        have hstar : ∀ η : ZMod (3 ^ k),
            starRingEnd ℂ (dft3 k (fun a => (tFourVec k f a : ℂ)) η) =
              dft3 k (fun a => (tFourVec k f a : ℂ)) (-η) := by
          intro η; unfold dft3; rw [map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_mul, Complex.conj_ofReal, e3_conj]; congr 2; ring
        have hns : ∀ η : ZMod (3 ^ k),
            ((‖dft3 k (fun a => (tFourVec k f a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) =
              dft3 k (fun a => (tFourVec k f a : ℂ)) (-η) * dft3 k (fun a => (tFourVec k f a : ℂ)) η := fun η => by
          rw [← hstar η, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        rw [Complex.ofReal_sum]; simp_rw [hns]
        have hinv : ∀ x : ZMod (3 ^ k), ∑ η : ZMod (3 ^ k), e3 k (η * x) =
            if x = 0 then ((3 ^ k : ℕ) : ℂ) else 0 := by
          intro x; by_cases hx : x = 0
          · subst hx; simp [ZMod.card]
          · simp only [hx, ↓reduceIte]
            have hne1 : e3 k x ≠ 1 := e3_ne_one_of_ne_zero hx
            have hsh : e3 k x * ∑ η : ZMod (3 ^ k), e3 k (η * x) = ∑ η : ZMod (3 ^ k), e3 k (η * x) := by
              rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun η => ?_
              have he : (Equiv.addRight 1 : ZMod (3 ^ k) ≃ ZMod (3 ^ k)) η = η + 1 := rfl
              rw [he, ← e3_add]; congr 1; ring
            exact (mul_eq_zero.mp (by linear_combination hsh : (e3 k x - 1) * _ = 0)).resolve_left
              (sub_ne_zero.mpr hne1)
        have hexp :
            ∑ η : ZMod (3 ^ k), dft3 k (fun a => (tFourVec k f a : ℂ)) (-η) *
              dft3 k (fun a => (tFourVec k f a : ℂ)) η =
            ∑ a : ZMod (3 ^ k), ∑ c : ZMod (3 ^ k),
              (tFourVec k f a : ℂ) * (tFourVec k f c : ℂ) * ∑ η : ZMod (3 ^ k), e3 k (η * (c - a)) := by
          have hpt : ∀ η : ZMod (3 ^ k),
              dft3 k (fun a => (tFourVec k f a : ℂ)) (-η) * dft3 k (fun a => (tFourVec k f a : ℂ)) η =
              ∑ a : ZMod (3 ^ k), ∑ c : ZMod (3 ^ k),
                (tFourVec k f a : ℂ) * (tFourVec k f c : ℂ) * e3 k (η * (c - a)) := by
            intro η; unfold dft3; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have he : e3 k (-η * a) * e3 k (η * c) = e3 k (η * (c - a)) := by
              rw [← e3_add]; congr 1; ring
            calc (tFourVec k f a : ℂ) * e3 k (-η * a) * ((tFourVec k f c : ℂ) * e3 k (η * c))
                = (tFourVec k f a : ℂ) * (tFourVec k f c : ℂ) * (e3 k (-η * a) * e3 k (η * c)) := by ring
              _ = _ := by rw [he]
          simp_rw [hpt]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
        rw [hexp]; simp_rw [hinv]
        have hcoll :
            ∑ a : ZMod (3 ^ k), ∑ c : ZMod (3 ^ k),
              (tFourVec k f a : ℂ) * (tFourVec k f c : ℂ) * (if c - a = 0 then ((3 ^ k : ℕ) : ℂ) else 0) =
            ((3 ^ k : ℕ) : ℂ) * ∑ a : ZMod (3 ^ k), ((tFourVec k f a) ^ 2 : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp only [sub_self, ↓reduceIte]; ring
          · intro c _ hne; simp only [sub_ne_zero.mpr hne, ↓reduceIte, mul_zero]
          · intro h; exact (h (Finset.mem_univ a)).elim
        rw [hcoll, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
        congr 1; refine Finset.sum_congr rfl fun a _ => by push_cast; rfl
      have hR : ∑ η : ZMod (3 ^ k), ‖dft3 k (fun a => (tFourVec k f a : ℂ)) η‖ ^ 2 =
          ((3 ^ k : ℕ) : ℝ) * ∑ a : ZMod (3 ^ k), (tFourVec k f a) ^ 2 := by exact_mod_cast hC
      rw [hR]; congr 1
      let eT4 := Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle k).2.1
      exact Fintype.sum_equiv eT4 _ _ fun _ => rfl
    rw [← hparseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun η _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (tFourParsevalKernel_cone_iff_and_bounds hp0 hp1 _).2.2 (sq_nonneg _)
  induction d with
  | zero => simp [markovOpPIter]
  | succ d ihd =>
      dsimp only [markovOpPIter]
      have h2p : 0 < 2 - p := by linarith
      have hK_nn : 0 ≤ 3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2 := by positivity
      have hstep := h1step (m + d) (markovOpPIter p m d μ)
      have hmul := mul_le_mul_of_nonneg_left ihd hK_nn
      have h3eq : ((3 ^ (m + (d + 1)) : ℕ) : ℝ) = ((3 ^ (m + d + 1) : ℕ) : ℝ) := by
        rw [add_assoc]
      rw [h3eq, pow_succ' (3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2) d, mul_assoc]
      exact le_trans hstep hmul

/-- **BARRIER #9 — ALL-`d` ZERO-MEAN `L^2_0` MULTISTEP LASOTA–YORKE NON-CONTRACTION (`[JA1]`)**:
Using the zero-mean spike `f_m := δ_{-1} - uniform_m` (`∑ f_m = 0`, `‖f_m‖_2^2 = 3^m - 1`) together with
Stage 505's `[IX1C]` all-`d` `δ_{-1}` lower bound and Wave 6's zero-mean `tFourCosMode`:
1. **Critical `p = 1/2` (ALL `d ≥ 2`, ALL `θ < 7/4 - (3/4)^d`, ALL `C : ℝ`)**: there exist `m ≥ 1` and a
   **ZERO-MEAN** `f : ZMod (3^m) → ℝ` (`∑ f = 0`, `0 < 3^m ∑ f^2`) with
   `θ · (3^m ∑ f^2) + C < 3^(m+d) ∑ (markovOpPIter (1/2) m d f)^2`!
2. **All `p ∈ [1/2, 1)` AND ALL `d ≥ 1`**: NO zero-mean `L^2_0` Lasota–Yorke contraction holds for ANY
   `θ ≤ 1` and ANY `C : ℝ`!
3. **Strictly Subcritical `p = 47 / 100 < 1/2` (`Λ(3, 47/100) = 47/51 < 1`)**: zero-mean `L^2_0` Lasota–Yorke
   contraction STILL FAILS for EVERY `d ∈ {1, 2, 3, 4}`, EVERY `θ ≤ 1`, and EVERY `C : ℝ`! -/
theorem no_all_d_zero_mean_lasota_yorke_barrier_nine :
    (∀ d : ℕ, 2 ≤ d → ∀ {θ : ℝ}, θ < (7 / 4 : ℝ) - (3 / 4 : ℝ) ^ d → ∀ C : ℝ,
      ∃ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
        1 ≤ m ∧ (∑ y : ZMod (3 ^ m), f y = 0) ∧
        0 < ((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2 ∧
        θ * (((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2) + C <
          ((3 ^ (m + d) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + d)), (markovOpPIter (1 / 2) m d f x) ^ 2) ∧
    (∀ {p : ℝ}, 1 / 2 ≤ p → p < 1 → ∀ d : ℕ, 1 ≤ d → ∀ {θ : ℝ}, θ ≤ 1 → ∀ C : ℝ,
      ∃ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
        1 ≤ m ∧ (∑ y : ZMod (3 ^ m), f y = 0) ∧
        0 < ((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2 ∧
        θ * (((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2) + C <
          ((3 ^ (m + d) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + d)), (markovOpPIter p m d f x) ^ 2) ∧
    (apCriticalityLambda 3 (47 / 100) = 47 / 51 ∧
      ∀ d ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ {θ : ℝ}, θ ≤ 1 → ∀ C : ℝ,
        ∃ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
          1 ≤ m ∧ (∑ y : ZMod (3 ^ m), f y = 0) ∧
          0 < ((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2 ∧
          θ * (((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2) + C <
            ((3 ^ (m + d) : ℕ) : ℝ) *
              ∑ x : ZMod (3 ^ (m + d)), (markovOpPIter (47 / 100) m d f x) ^ 2) := by
  -- Reusable zero-mean spike engine: given ρ > 0 with ‖P_p^d δ_{-1}‖_2^2 ≥ ρ · 3^m ∀ m,
  -- for ANY θ < ρ and ANY C : ℝ, f_m = δ_{-1} - 1/3^m beats θ ‖f_m‖_2^2 + C!
  have hspike_engine : ∀ {p : ℝ}, 0 < p → p < 1 → ∀ (d : ℕ) {ρ : ℝ}, 0 < ρ →
      (∀ m : ℕ, ρ * ((3 ^ m : ℕ) : ℝ) ≤
        ((3 ^ (m + d) : ℕ) : ℝ) *
          ∑ x : ZMod (3 ^ (m + d)),
            (markovOpPIter p m d (fun y : ZMod (3 ^ m) => if y = -1 then 1 else 0) x) ^ 2) →
      ∀ {θ : ℝ}, θ < ρ → ∀ C : ℝ,
        ∃ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
          1 ≤ m ∧ (∑ y : ZMod (3 ^ m), f y = 0) ∧
          0 < ((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2 ∧
          θ * (((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2) + C <
            ((3 ^ (m + d) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + d)), (markovOpPIter p m d f x) ^ 2 := by
    intro p hp0 hp1 d ρ hρ_pos hlb θ hθ C
    let gap : ℝ := ρ - θ
    have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
    -- Choose ε ∈ (0, 1) with (1 - ε) * ρ > θ, namely ε = min (1/2) (gap / (2 * ρ))!
    let ε : ℝ := min (1 / 2) (gap / (2 * ρ))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hgap_pos (by linarith))
    have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hmargin_pos : 0 < (1 - ε) * ρ - θ := by
      have hε_le : ε ≤ gap / (2 * ρ) := min_le_right _ _
      have hερ : ε * ρ ≤ gap / 2 := by
        have h1 := mul_le_mul_of_nonneg_right hε_le hρ_pos.le
        have h2 : gap / (2 * ρ) * ρ = gap / 2 := by field_simp [hρ_pos.ne']
        linarith
      dsimp only [gap] at hερ; linarith
    let Kmax : ℝ := 3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2
    let Bconst : ℝ := ((1 - ε) / ε) * Kmax ^ d + max C 0 + |θ|
    have hm_ex : ∃ m : ℕ, 1 ≤ m ∧ Bconst < ((1 - ε) * ρ - θ) * ((3 ^ m : ℕ) : ℝ) := by
      obtain ⟨m0, hm0⟩ := exists_nat_gt (Bconst / ((1 - ε) * ρ - θ))
      refine ⟨m0 + 1, by omega, ?_⟩
      have hlt1 : (m0 : ℝ) < ((3 ^ (m0 + 1) : ℕ) : ℝ) := by
        have h1 : m0 < 3 ^ m0 := Nat.lt_pow_self (by decide : 1 < 3)
        have h2 : 3 ^ m0 ≤ 3 ^ (m0 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast lt_of_lt_of_le h1 h2
      have h2 := lt_trans hm0 hlt1
      have h3 := (div_lt_iff₀ hmargin_pos).mp h2
      linarith
    obtain ⟨m, hm1, hm_big⟩ := hm_ex
    let δ : ZMod (3 ^ m) → ℝ := fun y => if y = -1 then 1 else 0
    let unif : ZMod (3 ^ m) → ℝ := fun _ => (1 : ℝ) / ((3 ^ m : ℕ) : ℝ)
    let f : ZMod (3 ^ m) → ℝ := fun y => δ y - unif y
    have h3m_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := by positivity
    have h3m_ge3 : (3 : ℝ) ≤ ((3 ^ m : ℕ) : ℝ) := by
      exact_mod_cast le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hm1)
    have hmean0 : ∑ y : ZMod (3 ^ m), f y = 0 := by
      dsimp only [f]; rw [Finset.sum_sub_distrib]
      have hδ1 : ∑ y : ZMod (3 ^ m), δ y = 1 := by
        dsimp only [δ]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hu1 : ∑ _ : ZMod (3 ^ m), unif 0 = 1 := by
        dsimp only [unif]; simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        field_simp [h3m_pos.ne']
      rw [hδ1]; change 1 - ∑ _ : ZMod (3 ^ m), unif 0 = 0; rw [hu1]; ring
    have hf_l2 : ((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2 = ((3 ^ m : ℕ) : ℝ) - 1 := by
      have hexp : ∑ y : ZMod (3 ^ m), (f y) ^ 2 =
          (∑ y : ZMod (3 ^ m), (δ y) ^ 2) - 2 * (1 / ((3 ^ m : ℕ) : ℝ)) * (∑ y : ZMod (3 ^ m), δ y) +
            ∑ _ : ZMod (3 ^ m), ((1 : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ 2 := by
        dsimp only [f, unif]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hδ1 : ∑ y : ZMod (3 ^ m), δ y = 1 := by
        dsimp only [δ]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hδ2 : ∑ y : ZMod (3 ^ m), (δ y) ^ 2 = 1 := by
        have hsq : ∀ y : ZMod (3 ^ m), (δ y) ^ 2 = δ y := fun y => by
          dsimp only [δ]; split_ifs <;> norm_num
        simp_rw [hsq]; exact hδ1
      rw [hexp, hδ1, hδ2, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp [h3m_pos.ne']; ring
    have hu_l2 : ((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (unif y) ^ 2 = 1 := by
      dsimp only [unif]; rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp [h3m_pos.ne']
    -- Pointwise reverse-triangle square inequality: (a - b)^2 ≥ (1 - ε) a^2 - ((1 - ε)/ε) b^2!
    have hsq_sub : ∀ a b : ℝ, (1 - ε) * a ^ 2 - ((1 - ε) / ε) * b ^ 2 ≤ (a - b) ^ 2 := by
      intro a b
      have h1 : ε * (a - b) ^ 2 - (ε * (1 - ε) * a ^ 2 - (1 - ε) * b ^ 2) = (ε * a - b) ^ 2 := by ring
      have h2 : 0 ≤ (ε * a - b) ^ 2 := sq_nonneg _
      have h3 : ε * (1 - ε) * a ^ 2 - (1 - ε) * b ^ 2 ≤ ε * (a - b) ^ 2 := by linarith
      have h4 := div_le_div_of_nonneg_right h3 hε_pos.le
      have hl : (ε * (1 - ε) * a ^ 2 - (1 - ε) * b ^ 2) / ε = (1 - ε) * a ^ 2 - ((1 - ε) / ε) * b ^ 2 := by
        field_simp [hε_pos.ne']
      have hr : ε * (a - b) ^ 2 / ε = (a - b) ^ 2 := by field_simp [hε_pos.ne']
      rw [hl, hr] at h4; exact h4
    have hpf_lb :
        (1 - ε) * (((3 ^ (m + d) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + d)), (markovOpPIter p m d δ x) ^ 2) -
        ((1 - ε) / ε) * (((3 ^ (m + d) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + d)), (markovOpPIter p m d unif x) ^ 2) ≤
        ((3 ^ (m + d) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + d)), (markovOpPIter p m d f x) ^ 2 := by
      have hlin : markovOpPIter p m d f = fun x => markovOpPIter p m d δ x - markovOpPIter p m d unif x :=
        markovOpPIter_sub p m d δ unif
      rw [hlin]
      have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
        hsq_sub (markovOpPIter p m d δ x) (markovOpPIter p m d unif x)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ ((3 ^ (m + d) : ℕ) : ℝ))
      linarith
    have hδ_lb := hlb m
    have hu_ub := markovOpPIter_l2_upper_bound hp0 hp1 m d unif
    rw [hu_l2, mul_one] at hu_ub
    have h1ε_nn : 0 ≤ 1 - ε := by linarith
    have hrat_nn : 0 ≤ (1 - ε) / ε := div_nonneg h1ε_nn hε_pos.le
    have hcomb1 : (1 - ε) * (ρ * ((3 ^ m : ℕ) : ℝ)) - ((1 - ε) / ε) * Kmax ^ d ≤
        ((3 ^ (m + d) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + d)), (markovOpPIter p m d f x) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hδ_lb h1ε_nn
      have h2 := mul_le_mul_of_nonneg_left hu_ub hrat_nn
      dsimp only [Kmax] at *; linarith
    refine ⟨m, f, hm1, hmean0, by rw [hf_l2]; linarith, ?_⟩
    rw [hf_l2]
    have hθ_bd : θ * (((3 ^ m : ℕ) : ℝ) - 1) ≤ θ * ((3 ^ m : ℕ) : ℝ) + |θ| := by
      have : -θ ≤ |θ| := neg_le_abs θ
      linarith
    have hC_bd : C ≤ max C 0 := le_max_left C 0
    dsimp only [Bconst] at hm_big
    linarith
  -- Helper for d = 1 across ALL p ∈ (0, 1) using Wave 6's zero-mean tFourCosMode!
  have hd1_all_p : ∀ {p : ℝ}, 0 < p → p < 1 → ∀ {θ : ℝ}, θ ≤ 1 → ∀ C : ℝ,
      ∃ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
        1 ≤ m ∧ (∑ y : ZMod (3 ^ m), f y = 0) ∧
        0 < ((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2 ∧
        θ * (((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2) + C <
          ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (markovOpPIter p m 1 f x) ^ 2 := by
    intro p hp0 hp1 θ hθ C
    obtain ⟨hm_prop, ⟨htend, hgt⟩, _⟩ := zero_mean_tFour_cosine_amplification_barrier_eight hp0 hp1
    have hgt1 : 1 < 3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2 := by linarith
    have hev : ∀ᶠ m in atTop, (5 / 4 : ℝ) < tFourParsevalKernel p (2 * Real.pi / ((3 ^ m : ℕ) : ℝ)) :=
      htend.eventually (Ioi_mem_nhds (by linarith))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M0, hM0⟩ := hev
    obtain ⟨M1, hM1⟩ := exists_nat_gt (8 * max C 0)
    let m := max (max M0 M1) 2
    have hm2 : 2 ≤ m := le_max_right _ _
    have hmM0 : M0 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    have hmM1 : M1 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
    obtain ⟨hmean0, hl2, hstep⟩ := hm_prop m hm2
    have hK_gt : (5 / 4 : ℝ) < tFourParsevalKernel p (2 * Real.pi / ((3 ^ m : ℕ) : ℝ)) := hM0 m hmM0
    have hl2_pos : 0 < ((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), (tFourCosMode m x) ^ 2 := by
      rw [hl2]; positivity
    have h3_2m : (m : ℝ) < ((3 ^ (2 * m) : ℕ) : ℝ) := by
      have h1 : m < 3 ^ m := Nat.lt_pow_self (by decide : 1 < 3)
      have h2 : 3 ^ m ≤ 3 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast lt_of_lt_of_le h1 h2
    have hC_lt : C < (1 / 4 : ℝ) * (((3 ^ (2 * m) : ℕ) : ℝ) / 2) := by
      have h1 : (M1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmM1
      have h2 : C ≤ max C 0 := le_max_left C 0
      linarith
    refine ⟨m, tFourCosMode m, by omega, hmean0, hl2_pos, ?_⟩
    change θ * (((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (tFourCosMode m y) ^ 2) + C <
      ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (markovOpP p m (tFourCosMode m) x) ^ 2
    rw [hstep, hl2] at *
    nlinarith
  -- Part 1: Critical p = 1/2, ALL d ≥ 2, θ < 7/4 - (3/4)^d!
  have hpart1 : ∀ d : ℕ, 2 ≤ d → ∀ {θ : ℝ}, θ < (7 / 4 : ℝ) - (3 / 4 : ℝ) ^ d → ∀ C : ℝ,
      ∃ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
        1 ≤ m ∧ (∑ y : ZMod (3 ^ m), f y = 0) ∧
        0 < ((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2 ∧
        θ * (((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2) + C <
          ((3 ^ (m + d) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + d)), (markovOpPIter (1 / 2) m d f x) ^ 2 := by
    intro d hd θ hθ C
    have hpow_le : (3 / 4 : ℝ) ^ d ≤ (3 / 4 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
    have hρ_pos : 0 < (7 / 4 : ℝ) - (3 / 4 : ℝ) ^ d := by norm_num at hpow_le; linarith
    exact hspike_engine (by norm_num) (by norm_num) d hρ_pos
      (delta_neg_one_critical_half_all_d_and_no_lasota_yorke.1 d hd) hθ C
  -- Part 2: ALL p ∈ [1/2, 1), ALL d ≥ 1, ALL θ ≤ 1!
  have hpart2 : ∀ {p : ℝ}, 1 / 2 ≤ p → p < 1 → ∀ d : ℕ, 1 ≤ d → ∀ {θ : ℝ}, θ ≤ 1 → ∀ C : ℝ,
      ∃ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
        1 ≤ m ∧ (∑ y : ZMod (3 ^ m), f y = 0) ∧
        0 < ((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2 ∧
        θ * (((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2) + C <
          ((3 ^ (m + d) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + d)), (markovOpPIter p m d f x) ^ 2 := by
    intro p hp_ge hp1 d hd θ hθ C
    have hp0 : 0 < p := by linarith
    by_cases hd1 : d = 1
    · subst hd1; exact hd1_all_p hp0 hp1 hθ C
    · have hd2 : 2 ≤ d := by omega
      let ρ : ℝ := apCriticalityLambda 3 p ^ d +
        (18 * p ^ 3 * (1 - p) ^ 3 / (2 - p)) *
          ∑ j ∈ Finset.range (d - 1), (3 * p ^ 2) ^ j * apCriticalityLambda 3 p ^ (d - 2 - j)
      have h2p : 0 < 2 - p := by linarith
      have hr0 : 0 < 1 - p := by linarith
      have hlam_ge1 : 1 ≤ apCriticalityLambda 3 p := by
        unfold apCriticalityLambda; rw [one_le_div h2p]; linarith
      have hρ_gt1 : 1 < ρ := by
        have h1 : 1 ≤ apCriticalityLambda 3 p ^ d := one_le_pow₀ hlam_ge1
        have hsum_pos : 0 < ∑ j ∈ Finset.range (d - 1),
            (3 * p ^ 2) ^ j * apCriticalityLambda 3 p ^ (d - 2 - j) := by
          have h0 : 0 < (3 * p ^ 2) ^ 0 * apCriticalityLambda 3 p ^ (d - 2 - 0) := by
            rw [pow_zero, one_mul]; exact pow_pos (by linarith) _
          exact lt_of_lt_of_le h0 (Finset.single_le_sum
            (f := fun j => (3 * p ^ 2) ^ j * apCriticalityLambda 3 p ^ (d - 2 - j))
            (fun j _ => mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
            (Finset.mem_range.mpr (by omega)))
        have hcoll : 0 < (18 * p ^ 3 * (1 - p) ^ 3 / (2 - p)) *
            ∑ j ∈ Finset.range (d - 1), (3 * p ^ 2) ^ j * apCriticalityLambda 3 p ^ (d - 2 - j) :=
          mul_pos (by positivity) hsum_pos
        dsimp only [ρ]; linarith
      exact hspike_engine hp0 hp1 d (by linarith)
        (delta_neg_one_all_d_l2_lower_bound hp0 hp1 d hd2) (by linarith) C
  -- Part 3: Strictly subcritical p = 47 / 100 < 1/2 (Λ = 47 / 51 < 1), ALL d ∈ {1, 2, 3, 4}!
  have hpart3 : apCriticalityLambda 3 (47 / 100) = 47 / 51 ∧
      ∀ d ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ {θ : ℝ}, θ ≤ 1 → ∀ C : ℝ,
        ∃ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
          1 ≤ m ∧ (∑ y : ZMod (3 ^ m), f y = 0) ∧
          0 < ((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2 ∧
          θ * (((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2) + C <
            ((3 ^ (m + d) : ℕ) : ℝ) *
              ∑ x : ZMod (3 ^ (m + d)), (markovOpPIter (47 / 100) m d f x) ^ 2 := by
    have hlam47 : apCriticalityLambda 3 (47 / 100) = 47 / 51 := by unfold apCriticalityLambda; norm_num
    refine ⟨hlam47, ?_⟩
    intro d hd θ hθ C
    have hp0 : (0 : ℝ) < 47 / 100 := by norm_num
    have hp1 : (47 / 100 : ℝ) < 1 := by norm_num
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hd1_all_p hp0 hp1 hθ C
    · have hρ_gt1 : (1 : ℝ) < apCriticalityLambda 3 (47 / 100) ^ 2 +
          (18 * (47 / 100 : ℝ) ^ 3 * (1 - 47 / 100 : ℝ) ^ 3 / (2 - 47 / 100 : ℝ)) *
            ∑ j ∈ Finset.range (2 - 1), (3 * (47 / 100 : ℝ) ^ 2) ^ j * apCriticalityLambda 3 (47 / 100) ^ (2 - 2 - j) := by
        rw [hlam47, show (2 : ℕ) - 1 = 1 by decide, Finset.sum_range_one]; norm_num
      exact hspike_engine hp0 hp1 2 (by linarith)
        (delta_neg_one_all_d_l2_lower_bound hp0 hp1 2 (by decide)) (by linarith) C
    · have hρ_gt1 : (1 : ℝ) < apCriticalityLambda 3 (47 / 100) ^ 3 +
          (18 * (47 / 100 : ℝ) ^ 3 * (1 - 47 / 100 : ℝ) ^ 3 / (2 - 47 / 100 : ℝ)) *
            ∑ j ∈ Finset.range (3 - 1), (3 * (47 / 100 : ℝ) ^ 2) ^ j * apCriticalityLambda 3 (47 / 100) ^ (3 - 2 - j) := by
        rw [hlam47, show (3 : ℕ) - 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
      exact hspike_engine hp0 hp1 3 (by linarith)
        (delta_neg_one_all_d_l2_lower_bound hp0 hp1 3 (by decide)) (by linarith) C
    · have hρ_gt1 : (1 : ℝ) < apCriticalityLambda 3 (47 / 100) ^ 4 +
          (18 * (47 / 100 : ℝ) ^ 3 * (1 - 47 / 100 : ℝ) ^ 3 / (2 - 47 / 100 : ℝ)) *
            ∑ j ∈ Finset.range (4 - 1), (3 * (47 / 100 : ℝ) ^ 2) ^ j * apCriticalityLambda 3 (47 / 100) ^ (4 - 2 - j) := by
        rw [hlam47, show (4 : ℕ) - 1 = 3 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]; norm_num
      exact hspike_engine hp0 hp1 4 (by linarith)
        (delta_neg_one_all_d_l2_lower_bound hp0 hp1 4 (by decide)) (by linarith) C
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **PHASE 25 PILLAR 1 WAVE 7 MASTER CAPSTONE**:
1. **`[JC1A]` Pure-Shell `T_4`-Orbit Parseval, `3`-Divisibility Annihilation, Amplification Cone, & Uniform Sandwich**:
   - `3 ∣ ω.val ⇒ dft3 (b + 1) (tFourVec (b + 1) δ_b) ω = 0` identically (BOTH `TRUE` & `SHIFT`),
   - `shellL2P p (b + 1) = ∑_{ω ∈ (ℤ/3^(b+1) ℤ)^×} ‖δ̂_b(ω)‖^2 · tFourParsevalKernel p (2π ω / 3^(b+1))`,
   - `tFourParsevalKernel p θ > apCriticalityLambda 3 p ↔ Real.cos θ > (1 - p)^2`,
   - `(3 / 5) · shellL2 b ≤ shellL2 (b + 1)` unconditionally for ALL `b : ℕ`!
2. **`[JB1]` Exact Split-Half Parseval Identity & `5`-Line Universal Submultiplicative Bound**:
   - `∀ p ∈ (0, 1), ∀ a, b : ℕ`: `shellL2P p (a + b) ≤ syrL2P p a * shellL2P p b` (`TRUE`)
     AND `shiftedShellL2P p (a + b) ≤ shiftedSyrL2P p a * shiftedShellL2P p b` (`SHIFT`),
   - Critical Collatz `p = 1/2`: `∀ a, b : ℕ, shellL2 (a + b) ≤ syrL2P (1 / 2) a * shellL2 b`!
3. **`[JB1]` + `[JC1B]` Exact 4-Way `OffDiag` Decomposition & Permanent `b`-Uniform `a = 4` `SHIFT` `ExactColl` Injection**:
   - `∀ b : ℕ, (27 / 8192) · shiftedShellL2P (1 / 2) b ≤ splitHalfExactCollExcess 0 (1 / 2) 4 b`
     (vs `TRUE`'s ZERO affine collisions at ALL `a : ℕ`)!
4. **`[JA1]` Barrier #9 — All-`d` Zero-Mean `L^2_0` Multistep Lasota–Yorke Non-Contraction**:
   - Critical `p = 1/2` (`∀ d ≥ 2`, `θ < 7/4 - (3/4)^d`), ALL `p ∈ [1/2, 1)` (`∀ d ≥ 1`, `θ ≤ 1`),
     AND strictly subcritical `p = 47/100 < 1/2` (`d ∈ {1, 2, 3, 4}`, `θ ≤ 1`)! -/
theorem wall_one_pure_shell_tFour_parseval_split_half_submult_and_offdiag_chasm_master :
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ b : ℕ,
      let δ := shellDiff3 b (syrMeasureP p (b + 1)) (syrMeasureP p b)
      let U := (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω => ω.val % 3 ≠ 0)
      (∀ ω : ZMod (3 ^ (b + 1)), ω.val % 3 = 0 →
        dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω = 0) ∧
      (shellL2P p (b + 1) = ∑ ω ∈ U,
        ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (ω.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)))) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ θ : ℝ,
      apCriticalityLambda 3 p < tFourParsevalKernel p θ ↔ (1 - p) ^ 2 < Real.cos θ) ∧
    (∀ b : ℕ, (3 / 5 : ℝ) * shellL2 b ≤ shellL2 (b + 1)) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ a b : ℕ,
      shellL2P p (a + b) ≤ syrL2P p a * shellL2P p b ∧
      shiftedShellL2P p (a + b) ≤ shiftedSyrL2P p a * shiftedShellL2P p b) ∧
    (∀ a b : ℕ, shellL2 (a + b) ≤ syrL2P (1 / 2) a * shellL2 b) ∧
    (∀ b : ℕ, (27 / 8192 : ℝ) * shiftedShellL2P (1 / 2) b ≤
      splitHalfExactCollExcess 0 (1 / 2) 4 b (shiftedShellL2P (1 / 2) b)) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ {θ : ℝ}, θ < (7 / 4 : ℝ) - (3 / 4 : ℝ) ^ d → ∀ C : ℝ,
      ∃ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
        1 ≤ m ∧ (∑ y : ZMod (3 ^ m), f y = 0) ∧
        0 < ((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2 ∧
        θ * (((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (f y) ^ 2) + C <
          ((3 ^ (m + d) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + d)), (markovOpPIter (1 / 2) m d f x) ^ 2) :=
  ⟨fun hp0 hp1 b =>
      ⟨fun ω hω => (((pure_shell_tFour_parseval_and_amplification_cone hp0 hp1).1 b).1 ω hω).1,
       ((pure_shell_tFour_parseval_and_amplification_cone hp0 hp1).1 b).2.1⟩,
   fun hp0 hp1 θ => (tFourParsevalKernel_cone_iff_and_bounds hp0 hp1 θ).1,
   (pure_shell_tFour_parseval_and_amplification_cone
     (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).2,
   fun hp0 hp1 a b =>
      ⟨(shellL2P_universal_submultiplicative_bound hp0 hp1 a b).1,
       (shellL2P_universal_submultiplicative_bound hp0 hp1 a b).2.1⟩,
   fun a b =>
      (shellL2P_universal_submultiplicative_bound
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) a b).2.2,
   shift_a4_permanent_b_uniform_exact_coll_injection_vs_true.2.1,
   no_all_d_zero_mean_lasota_yorke_barrier_nine.1⟩

end WallOnePureShellTFourParsevalSplitHalfSubmultiplicativityAndOffDiagChasm
end
