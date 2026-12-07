module

public import Collatz.WallOneThreeLineShiftBlowupFractionalMomentContractionDyadicFloorAndBarrierThirteen

@[expose] public section

/-!
# Phase 25 Pillar 1 Wave 11 — All-`p` Exact Zero-Cutoff Shell-Cancellation Identity, All-`m ≥ 1` Exact Coset-Lumping & Rank-`1` `{v_3(β) = 0}` Excursion Schur Operator `E_B^{(m)}(γ)` (Universal Sharpening & `12×` Phase Chasm), and `7`-Path Multi-Path Dual-Walk `SHIFT` Blowup (`p ≥ 0.497138`, `9.23×` Wave 6, ZERO Fourier!) (`[JK1A–C]` + `[JL1B–C]`)

Pure deep Wall-1 `3`-adic, `2`-adic, and spectral dual-walk theory (ZERO prime tables, ZERO `4ℤ` witness ladders):

1. **§1 `[JK1A]` + `[JL1B]` Exact General-`p` Zero-Cutoff Shell-Cancellation Identity (ALL `v_min : ℕ`, ALL `p ∈ (0, 1)`, ALL `N : ℕ`)**:
   - `shellCancelCoeffP`: Exact damping coefficient
     `c_k(p) = (y + y^2 - 2 y^3) / (1 - y^3) ∈ (0, 1)` where `y = (1 - p)^{2 · 3^k}`,
     with critical values `c_0(1/2) = 2 / 7` and `c_1(1/2) = 22 / 1387` (`= 1386 / 87381`).
   - `pureShellDispCorr`: Exact level-`k` pure-shell displaced autocorrelation
     `3^{k + 1} ∑_u δ_k(u) δ_k(T_4^d u)`.
   - `pure_shell_fiber_shift_corr_eq_neg_half`: Uses the exact `T_4`-orbit fiber shift law
     `tFourIter_add_three_pow` to prove that for EVERY `v_min`, `p ∈ (0, 1)`, `k`, and `D`:
     * `3^{k + 1} ∣ D ⇒ pureShellDispCorr v_min p k D = vMinShellL2P v_min p k`,
     * `3^k ∣ D ∧ ¬ (3^{k + 1} ∣ D) ⇒ pureShellDispCorr v_min p k D = -(1 / 2) * vMinShellL2P v_min p k`!
   - **`exact_general_p_zero_cutoff_shell_cancellation_identity`**:
     For EVERY `v_min : ℕ`, EVERY `p ∈ (0, 1)`, and EVERY `N : ℕ` (ZERO truncation!):
     `HasSum (fun d => 2 Λ r^{2(d+1)} ∑_{k < N} [¬ 3^k ∣ d+1] pureShellDispCorr v_min p k (d+1))`
     `  (s_N + ∑_{k < N} ((1 - Λ) + Λ c_k(p)) s_k - (Λ (1 + r^2) / (1 - r^2) - 1))`,
     with EVERY damping weight `(1 - Λ) + Λ c_k(p) > 0` strictly on ALL of `p ∈ (0, 1 / 2]`,
     plus the exact `N = 0, 1` closed forms (`s_0 = 2 / 3`, `s_1 = 10 / 21` at `p = 1 / 2` for ALL `v_min`).

2. **§2 `[JK1B]` + `[JL1C]` Exact All-`m ≥ 1` Coset-Lumping & Rank-`1` `{v_3(β) = 0}` Excursion Schur Operator `E_B^{(m)}(γ)`**:
   - `aff3ExcursionP0`, `aff3ExcursionP1`, `aff3ExcursionWEven`, `aff3ExcursionWOdd`,
     `aff3ExcursionW11`, `aff3ExcursionW21`, `aff3ExcursionRho`, `aff3ExcursionRowVec`, `aff3ExcursionColVec`:
     Exact closed-form `Aff(ℤ / 3ℤ)` parity/well/boundary parameters (`w_11 + w_21 = Φ_{v_min, p}(γ)`,
     `ρ(E_B) = w_11 + w_21^2 / (1 - w_11)`).
   - `cosetSumAff3`, `wellMask`, `boundaryMask`, `fracDualWalkWW`, `fracDualWalkExcursionOp`:
     Exact level-`m` well/boundary partition and full excursion operator
     `E_B^{(m)}(γ) = M_{BB}^{(m)} + ∑_{t = 0}^∞ M_{BW}^{(m)} (M_{WW}^{(m)})^t M_{WB}^{(m)}` on `Aff(ℤ / 3^m ℤ)`.
   - **`fracDualWalkAvgOp_coset_lumping_all_m`**:
     EXACT ALL-`m ≥ 1` intertwining `π_* (M_m(γ) φ) = M_1(γ) (π_* φ)` for EVERY `m ≥ 1`, `v_min`, `p ∈ (0, 1)`, `γ ≥ 0`!
   - **`excursion_schur_operator_rank_one_all_m_invariance_and_chasm`**:
     * Exact rank-`1` Schur complement `π_* (E_B^{(m)}(γ) φ) = u_B ⊗ v_B^T (π_* φ)` for EVERY `m ≥ 1` (`w_11 < 1`),
     * **EXACT ALL-`m ≥ 1` `m`-INVARIANCE**: Strictly positive left eigenvector `V_m(α, β) = v_B(α mod 3) > 0` on `B_m`
       satisfying `∑_{B_m} V_m · ((E_B^{(m)})^k φ) = ρ(E_B)^k ∑_{B_m} V_m · φ` for ALL `m ≥ 1` and ALL `k : ℕ`,
       so EVERY nonnegative nonzero eigenfunction of `E_B^{(m)}(γ)` at ANY level `m ≥ 1` has eigenvalue `ρ(E_B(γ))`!
     * **UNIVERSAL SHARPENING IDENTITY**:
       `1 - ρ(E_B) = (1 - Φ) * (1 - w_11 + w_21) / (1 - w_11)`,
       proving `ρ(E_B) < Φ < 1` strictly whenever `w_11 < 1 ∧ Φ < 1` (ALL `γ ∈ (0, 1)` on `TRUE`, ALL `γ > 0` on `V ≥ 2`)
       and `1 < Φ < ρ(E_B)` strictly whenever `w_11 < 1 ∧ 1 < Φ`!
     * **EXACT CRITICAL `p = 1 / 2` BENCHMARKS & `12×` PHASE CHASM**:
       - `TRUE (γ = 1/2)`: `w_11 < 55 / 100` & **`ρ(E_B) < 901 / 1000 < 1`**,
       - `V ≥ 2 (γ = 1/2)`: `w_11 < 39 / 100`, **`ρ(E_B) < 518 / 1000 < 1`**, AND **unweighted `L^∞` row-sum contraction `< 964 / 1000 < 1`** at `m = 1`,
       - `SHIFT (γ = 1/2)`: `w_11 < 78 / 100` & **`2195 / 1000 < ρ(E_B)`**,
       - **`γ = 3/4` `12×` CHASM**: `TRUE ρ(E_B) < 932 / 1000` vs `SHIFT 113 / 10 < ρ(E_B)` ⇒ **`12 * ρ_TRUE < ρ_SHIFT`**!

3. **§3 `[JK1C]` `7`-Path Multi-Path Dual-Walk `SHIFT` Blowup (`p ≥ 0.497138`, `9.23×` Wave 6, ZERO Fourier!)**:
   - `shift_beta0_inv2_pow_summed_lb`: Generalized summed-`k` `{β = 0}` lower bound
     `(3 p^2 (1 - p)^s / (1 - (1 - p)^2)) E_N ≤ B_{N + 1}(2^{-s}, 0)` for ALL `s ≤ 2 · 3^N` via the exact `1`-line
     positive periodic-excess identity `r^s (1 - r^{2M - 2s}) + r^{M - s} (1 - r^{2s}) = r^s (1 - r^M)^2 + r^{M - s} (1 - r^M) (1 + r^{2s})`.
   - `shift_seven_path_dual_walk_lower_bounds`: Pairwise-disjoint `5`-path `d = 1` + `2`-path `d = 2` positive dual-walk lower bounds!
   - **`multi_path_dual_walk_shift_blowup`**:
     * `5`-step inequality `Λ(3, p) (1 + multiPathShiftCorr p) E_N ≤ E_{N + 5}` (`∀ N ≥ 1, p ∈ (0, 1)`),
     * Critical `p = 1 / 2`: **`(1 + 495 / 65536) E_N ≤ E_{N + 5}`** (`∀ N ≥ 1`),
     * **Subcritical Blowup (`9.23×` Wave 6, ZERO Fourier!)**: For **EVERY `p ∈ [497138 / 1000000, 1)`**,
       `∀ M, ∃ N, M < vMinSyrL2P 0 p N`!

4. **§4 Master Capstone**:
   `wall_one_zero_cutoff_shell_cancellation_excursion_schur_and_multi_path_shift_blowup_master`.
-/

namespace WallOneZeroCutoffShellCancellationExcursionSchurOperatorAndMultiPathShiftBlowup

open scoped BigOperators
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
open WallOnePureShellTFourParsevalSplitHalfSubmultiplicativityAndOffDiagChasm
open WallOneThreeFiberSliceContractionTwoStepConjugationBlockHadamardAndTwoStepIsometry
open WallOnePositiveDisplacedCollisionDualAffineWalkTwoAdicTrapAndBellmanBarrier
open WallOneThreeLineShiftBlowupFractionalMomentContractionDyadicFloorAndBarrierThirteen

-- ============================================================================
-- §1. `[JK1A]` + `[JL1B]` EXACT GENERAL-`p` ZERO-CUTOFF SHELL-CANCELLATION
-- ============================================================================

/-- Exact level-`k` general-`p` shell-cancellation damping coefficient
`c_k(p) = (y + y^2 - 2 y^3) / (1 - y^3)` where `y = (1 - p)^{2 · 3^k}`. -/
noncomputable def shellCancelCoeffP (p : ℝ) (k : ℕ) : ℝ :=
  let y : ℝ := (1 - p) ^ (2 * 3 ^ k)
  (y + y ^ 2 - 2 * y ^ 3) / (1 - y ^ 3)

/-- Exact level-`k` pure-shell displaced autocorrelation
`3^{k + 1} ∑_{u : ZMod (3^{k + 1})} δ_k(u) δ_k(T_4^d u)`. -/
noncomputable def pureShellDispCorr (v_min : ℕ) (p : ℝ) (k d : ℕ) : ℝ :=
  let δ := shellDiff3 k (vMinSyrMeasureP v_min p (k + 1)) (vMinSyrMeasureP v_min p k)
  ((3 ^ (k + 1) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ (k + 1)), δ u * δ (tFourIter (k + 1) d u)

private theorem tFourIter_add_w11 (N a b : ℕ) (u : ZMod (3 ^ N)) :
    tFourIter N (a + b) u = tFourIter N a (tFourIter N b u) := by
  induction a with
  | zero => simp [tFourIter]
  | succ a ih =>
      rw [Nat.succ_add]; dsimp only [tFourIter]; rw [ih]

private theorem tFourIter_periodic_w11 (N d : ℕ) (u : ZMod (3 ^ N)) :
    tFourIter N (d + 3 ^ N) u = tFourIter N d u := by
  have hbij := (tFourIter_eq_fourPowMod_div3_and_full_cycle N).2.1
  have hper0 := (tFourIter_eq_fourPowMod_div3_and_full_cycle N).2.2
  obtain ⟨a, ha⟩ := hbij.2 u
  rw [← ha, ← tFourIter_add_w11, ← tFourIter_add_w11]
  have hcomm : d + 3 ^ N + a.val = (d + a.val) + 3 ^ N := by omega
  rw [hcomm, tFourIter_add_w11, hper0]

private theorem tFourIter_mod_period_w11 (N d : ℕ) (u : ZMod (3 ^ N)) :
    tFourIter N d u = tFourIter N (d % 3 ^ N) u := by
  have hstep : ∀ q r : ℕ, tFourIter N (r + q * 3 ^ N) u = tFourIter N r u := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Nat.succ_mul, ← add_assoc, tFourIter_periodic_w11, ih]
  conv_lhs => rw [← Nat.mod_add_div d (3 ^ N), mul_comm (3 ^ N)]
  exact hstep (d / 3 ^ N) (d % 3 ^ N)

private theorem tFourIter_shift_three_pow_w11 (k : ℕ) (u : ZMod (3 ^ (k + 1))) :
    tFourIter (k + 1) (3 ^ k) u = u + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
  have hbij := (tFourIter_eq_fourPowMod_div3_and_full_cycle (k + 1)).2.1
  obtain ⟨a, ha⟩ := hbij.2 u
  have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
  have hadd := tFourIter_add_three_pow k a
  have hval : (a + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))).val = (a.val + 3 ^ k) % 3 ^ (k + 1) := by
    have hc : a + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
        ((a.val + 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
  rw [← ha, ← tFourIter_add_w11, add_comm (3 ^ k) a.val, tFourIter_mod_period_w11, ← hval, hadd]

private theorem tFourIter_mul_three_pow_w11 (k q : ℕ) (u : ZMod (3 ^ (k + 1))) :
    tFourIter (k + 1) (3 ^ k * q) u = u + ((q * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
  induction q with
  | zero => simp [tFourIter]
  | succ q ih =>
      rw [Nat.mul_succ, add_comm (3 ^ k * q) (3 ^ k), tFourIter_add_w11, ih,
        tFourIter_shift_three_pow_w11]
      push_cast; ring

private theorem mul_two_pow_bijective_w11 (N k : ℕ) :
    Function.Bijective (fun x : ZMod (3 ^ N) => (2 : ZMod (3 ^ N)) ^ k * x) := by
  have h2i : (2 : ZMod (3 ^ N)) ^ k * (inv2ModThreePow N) ^ k = 1 := by
    rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y => (inv2ModThreePow N) ^ k * y, ?_, ?_⟩
  · intro x
    calc (inv2ModThreePow N) ^ k * ((2 : ZMod (3 ^ N)) ^ k * x)
        = ((2 : ZMod (3 ^ N)) ^ k * (inv2ModThreePow N) ^ k) * x := by ring
      _ = x := by rw [h2i, one_mul]
  · intro y
    calc (2 : ZMod (3 ^ N)) ^ k * ((inv2ModThreePow N) ^ k * y)
        = ((2 : ZMod (3 ^ N)) ^ k * (inv2ModThreePow N) ^ k) * y := by ring
      _ = y := by rw [h2i, one_mul]

private theorem vMinSyrMeasureP_marginalize_w11 (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (k : ℕ) (y : ZMod (3 ^ k)),
      vMinSyrMeasureP v_min p (k + 1) ((y.val : ℕ) : ZMod (3 ^ (k + 1))) +
      vMinSyrMeasureP v_min p (k + 1) ((y.val + 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) +
      vMinSyrMeasureP v_min p (k + 1) ((y.val + 2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
      vMinSyrMeasureP v_min p k y := by
  intro k
  induction k with
  | zero =>
      intro y
      have hy : y = 0 := Subsingleton.elim (α := ZMod 1) y 0
      subst hy
      have h1 : vMinSyrMeasureP v_min p 1 0 + vMinSyrMeasureP v_min p 1 1 + vMinSyrMeasureP v_min p 1 2 =
          ∑ x : ZMod (3 ^ 1), vMinSyrMeasureP v_min p 1 x := by
        have hcard : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
        rw [hcard]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, show (0 : ZMod (3 ^ 1)) ≠ 1 by decide,
          show (0 : ZMod (3 ^ 1)) ≠ 2 by decide, show (1 : ZMod (3 ^ 1)) ≠ 2 by decide,
          or_self, not_false_eq_true]; ring
      have hsum_sh : ∑ x : ZMod (3 ^ 1), vMinSyrMeasureP v_min p 1 x =
          ∑ x : ZMod (3 ^ 1), shiftedSyrMeasureP p 1 x := by
        let e := Equiv.ofBijective _ (mul_two_pow_bijective_w11 1 v_min)
        exact Fintype.sum_equiv e _ _ fun x => by
          dsimp only [vMinSyrMeasureP]; rw [vMinMarkovOpP_eq_shifted_mul_two_pow]; rfl
      have hsh_tot : ∑ x : ZMod (3 ^ 1), shiftedSyrMeasureP p 1 x = 1 := by
        have hcard : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
        rw [hcard]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, show (0 : ZMod (3 ^ 1)) ≠ 1 by decide,
          show (0 : ZMod (3 ^ 1)) ≠ 2 by decide, show (1 : ZMod (3 ^ 1)) ≠ 2 by decide,
          or_self, not_false_eq_true]
        have hm := (syrMeasureP_and_shifted_marginal_eq hp0 hp1 0).2 0
        simp only [ZMod.val_zero, pow_zero, zero_add, mul_one, Nat.cast_zero, Nat.cast_one,
          Nat.cast_ofNat] at hm
        change shiftedSyrMeasureP p 1 0 + shiftedSyrMeasureP p 1 1 + shiftedSyrMeasureP p 1 2 = 1 at hm
        linarith
      simp only [ZMod.val_zero, pow_zero, zero_add, mul_one, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat]
      rw [h1, hsum_sh, hsh_tot]; rfl
  | succ k ihk =>
      intro y
      set δk : ZMod (3 ^ (k + 1)) → ℝ :=
        shellDiff3 k (vMinSyrMeasureP v_min p (k + 1)) (vMinSyrMeasureP v_min p k)
      have hδk_ps : IsPureShell k δk := by
        intro x
        have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
        set y0 : ZMod (3 ^ k) := ((x.val : ℕ) : ZMod (3 ^ k))
        set q := x.val / 3 ^ k
        have hq_lt : q < 3 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h3p]; exact x.val_lt)
        have hpt : ∀ c : ℕ, x + ((c * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
            ((y0.val + ((q + c) % 3) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
          intro c
          have hc : x + ((c * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
              ((x.val + c * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; rw [ZMod.natCast_zmod_val]
          have hy0v : y0.val = x.val % 3 ^ k := by dsimp only [y0]; rw [ZMod.val_natCast]
          rw [hc, hy0v]
          have hdm1 := Nat.div_add_mod x.val (3 ^ k)
          have hdm2 := Nat.div_add_mod (q + c) 3
          have heq : x.val + c * 3 ^ k =
              x.val % 3 ^ k + ((q + c) % 3) * 3 ^ k + 3 ^ (k + 1) * ((q + c) / 3) := by
            calc x.val + c * 3 ^ k
                = (3 ^ k * q + x.val % 3 ^ k) + c * 3 ^ k := congrArg (· + c * 3 ^ k) hdm1.symm
              _ = x.val % 3 ^ k + (q + c) * 3 ^ k := by ring
              _ = x.val % 3 ^ k + (3 * ((q + c) / 3) + (q + c) % 3) * 3 ^ k := by rw [hdm2]
              _ = x.val % 3 ^ k + ((q + c) % 3) * 3 ^ k + (3 * 3 ^ k) * ((q + c) / 3) := by ring
              _ = _ := by rw [← h3p]
          have h0z : ((3 ^ (k + 1) * ((q + c) / 3) : ℕ) : ZMod (3 ^ (k + 1))) = 0 := by
            rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
          rw [heq, Nat.cast_add, h0z, add_zero]
        have hlift_eq : ∀ c : ℕ, lift3 k (vMinSyrMeasureP v_min p k) (x + ((c * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
            (1 / 3 : ℝ) * vMinSyrMeasureP v_min p k y0 := by
          intro c; unfold lift3; rw [hpt c]; congr 2
          have hlt : y0.val + ((q + c) % 3) * 3 ^ k < 3 ^ (k + 1) := by
            have hc1 : ((q + c) % 3 + 1) * 3 ^ k ≤ 3 * 3 ^ k :=
              Nat.mul_le_mul_right _ (Nat.mod_lt _ (by decide))
            nlinarith [y0.val_lt, h3p]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          apply ZMod.val_injective
          rw [ZMod.val_natCast, add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y0.val_lt]
        have h0 := hpt 0; simp only [zero_mul, Nat.cast_zero, add_zero] at h0
        have h1 := hpt 1; simp only [one_mul] at h1
        have h2 := hpt 2
        have hl0 := hlift_eq 0; simp only [zero_mul, Nat.cast_zero, add_zero] at hl0
        have hl1 := hlift_eq 1; simp only [one_mul] at hl1
        have hl2 := hlift_eq 2
        dsimp only [δk]; unfold shellDiff3
        rw [hl0, hl1, hl2]
        have hmy := ihk y0
        have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by
          rcases (Nat.lt_succ_iff.mp hq_lt).lt_or_eq with hlt2 | h2'
          · rcases (Nat.lt_succ_iff.mp hlt2).lt_or_eq with hlt1 | h1'
            · exact Or.inl (Nat.lt_one_iff.mp hlt1)
            · exact Or.inr (Or.inl h1')
          · exact Or.inr (Or.inr h2')
        have hsum_v : vMinSyrMeasureP v_min p (k + 1) x +
            vMinSyrMeasureP v_min p (k + 1) (x + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) +
            vMinSyrMeasureP v_min p (k + 1) (x + ((2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
            vMinSyrMeasureP v_min p k y0 := by
          conv_lhs => arg 1; arg 1; rw [h0]
          rw [h1, h2]
          rcases hq_cases with hq | hq | hq
          · rw [hq, show 0 % 3 = 0 from rfl, show (0 + 1) % 3 = 1 from rfl,
              show (0 + 2) % 3 = 2 from rfl, zero_mul, add_zero, one_mul]; exact hmy
          · rw [hq, show 1 % 3 = 1 from rfl, show (1 + 1) % 3 = 2 from rfl,
              show (1 + 2) % 3 = 0 from rfl, zero_mul, add_zero, one_mul]; linarith
          · rw [hq, show 2 % 3 = 2 from rfl, show (2 + 1) % 3 = 0 from rfl,
              show (2 + 2) % 3 = 1 from rfl, zero_mul, add_zero, one_mul]; linarith
        linarith
      have hcomm : vMinMarkovOpP v_min p (k + 1) (lift3 k (vMinSyrMeasureP v_min p k)) =
          lift3 (k + 1) (vMinMarkovOpP v_min p k (vMinSyrMeasureP v_min p k)) := by
        funext x
        rw [vMinMarkovOpP_eq_shifted_mul_two_pow]
        have hsh_comm : ∀ (f : ZMod (3 ^ k) → ℝ) (z : ZMod (3 ^ (k + 2))),
            shiftedMarkovOpP p (k + 1) (lift3 k f) z = lift3 (k + 1) (shiftedMarkovOpP p k f) z := by
          intro f z
          have h3p2 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
          have h3p1 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
          have h3dvd : 3 ^ (k + 1) ∣ 3 ^ (k + 2) := Nat.pow_dvd_pow 3 (by omega)
          have h3dvd3 : 3 ∣ 3 ^ (k + 1) := by rw [h3p1]; exact dvd_mul_right 3 _
          unfold shiftedMarkovOpP lift3
          have hrange_split : ∀ (H : ℕ → ℝ),
              ∑ j ∈ Finset.range (2 * 3 ^ (k + 1)), H j =
              ∑ q ∈ Finset.range 3, ∑ r0 ∈ Finset.range (2 * 3 ^ k), H (r0 + q * (2 * 3 ^ k)) := by
            intro H
            have h3eq : 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by rw [h3p1]; ring
            rw [h3eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
            simp only [zero_mul, add_zero, one_mul]
            rw [show 3 * (2 * 3 ^ k) = (2 * 3 ^ k + 2 * 3 ^ k) + 2 * 3 ^ k by ring,
              Finset.sum_range_add, Finset.sum_range_add]
            have h2 : ∑ j ∈ Finset.range (2 * 3 ^ k), H (2 * 3 ^ k + j) =
                ∑ r0 ∈ Finset.range (2 * 3 ^ k), H (r0 + 2 * 3 ^ k) :=
              Finset.sum_congr rfl fun r0 _ => congrArg H (by ring)
            have h3 : ∑ j ∈ Finset.range (2 * 3 ^ k), H (2 * 3 ^ k + 2 * 3 ^ k + j) =
                ∑ r0 ∈ Finset.range (2 * 3 ^ k), H (r0 + 2 * (2 * 3 ^ k)) :=
              Finset.sum_congr rfl fun r0 _ => congrArg H (by ring)
            rw [h2, h3]
          have hper_z : ∀ (q r0 : ℕ),
              (((2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z).val % 3 =
                ((2 : ZMod (3 ^ (k + 1))) ^ r0 * ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val % 3) ∧
              (((((2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z).val / 3 : ℕ) : ZMod (3 ^ k)) =
                ((((2 : ZMod (3 ^ (k + 1))) ^ r0 * ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val / 3 : ℕ) : ZMod (3 ^ k))) := by
            intro q r0
            have h2ord : (2 : ZMod (3 ^ (k + 1))) ^ (2 * 3 ^ k) = 1 := by
              have h2 := two_pow_three_pow_eq_neg_one k
              calc (2 : ZMod (3 ^ (k + 1))) ^ (2 * 3 ^ k)
                  = ((2 : ZMod (3 ^ (k + 1))) ^ (3 ^ k)) ^ 2 := by rw [mul_comm, pow_mul]
                _ = (-1) ^ 2 := by rw [h2]
                _ = 1 := by norm_num
            have hmod_eq : (((2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z).val) % 3 ^ (k + 1) =
                ((2 : ZMod (3 ^ (k + 1))) ^ r0 * ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val := by
              have hL : (2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z =
                  ((2 ^ (r0 + q * (2 * 3 ^ k)) * z.val : ℕ) : ZMod (3 ^ (k + 2))) := by
                push_cast; rw [ZMod.natCast_zmod_val]
              have hR : (2 : ZMod (3 ^ (k + 1))) ^ r0 * ((z.val : ℕ) : ZMod (3 ^ (k + 1))) =
                  ((2 ^ (r0 + q * (2 * 3 ^ k)) * z.val : ℕ) : ZMod (3 ^ (k + 1))) := by
                push_cast; rw [pow_add (2 : ZMod (3 ^ (k + 1))), mul_comm q, pow_mul, h2ord, one_pow, mul_one]
              rw [hL, hR, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
            set A := ((2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z).val
            set B := ((2 : ZMod (3 ^ (k + 1))) ^ r0 * ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val
            constructor
            · rw [← hmod_eq, Nat.mod_mod_of_dvd _ h3dvd3]
            · apply ZMod.val_injective
              rw [ZMod.val_natCast, ZMod.val_natCast]
              have hdm := Nat.div_add_mod A (3 ^ (k + 1))
              have hdiv : A / 3 = 3 ^ k * (A / 3 ^ (k + 1)) + B / 3 := by
                rw [← hmod_eq]
                have h1 : (3 * 3 ^ k * (A / 3 ^ (k + 1)) + A % 3 ^ (k + 1)) / 3 =
                    3 ^ k * (A / 3 ^ (k + 1)) + A % 3 ^ (k + 1) / 3 := by
                  rw [show 3 * 3 ^ k * (A / 3 ^ (k + 1)) + A % 3 ^ (k + 1) =
                    A % 3 ^ (k + 1) + 3 * (3 ^ k * (A / 3 ^ (k + 1))) by ring,
                    Nat.add_mul_div_left _ _ (by decide)]; omega
                rw [← h3p1, hdm] at h1; exact h1
              rw [hdiv, Nat.mul_add_mod]
          rw [hrange_split]
          have hterm : ∀ q ∈ Finset.range 3,
              ∑ r0 ∈ Finset.range (2 * 3 ^ k),
                p * (1 - p) ^ (r0 + q * (2 * 3 ^ k)) *
                  (if ((2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z).val % 3 = 1 then
                    (1 / 3 : ℝ) * f ((((((2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z).val / 3 : ℕ) : ZMod (3 ^ (k + 1))).val : ℕ) : ZMod (3 ^ k))
                  else 0) =
              (1 / 3 : ℝ) * ((1 - p) ^ (2 * 3 ^ k)) ^ q *
                ∑ r0 ∈ Finset.range (2 * 3 ^ k),
                  p * (1 - p) ^ r0 *
                    (if ((2 : ZMod (3 ^ (k + 1))) ^ r0 * ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val % 3 = 1 then
                      f (((((2 : ZMod (3 ^ (k + 1))) ^ r0 * ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val / 3 : ℕ) : ZMod (3 ^ k)))
                    else 0) := by
            intro q _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r0 _ => ?_
            have hp := hper_z q r0
            have hcast_k : ((((((2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z).val / 3 : ℕ) : ZMod (3 ^ (k + 1))).val : ℕ) : ZMod (3 ^ k)) =
                ((((2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z).val / 3 : ℕ) : ZMod (3 ^ k)) := by
              apply ZMod.val_injective
              rw [ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast,
                Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega))]
            rw [hp.1, hcast_k, hp.2, pow_add, mul_comm q, pow_mul]
            split_ifs <;> ring
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_one]
          set R : ℝ := (1 - p) ^ (2 * 3 ^ k)
          have hR_lt1 : R < 1 := pow_lt_one₀ (by linarith) (by linarith) (by positivity)
          have hR3 : (1 - p) ^ (2 * 3 ^ (k + 1)) = R ^ 3 := by
            dsimp only [R]; rw [← pow_mul, h3p1]; congr 1; ring
          rw [hR3]
          have h1R : 1 - R ≠ 0 := by linarith
          have h1R3 : 1 - R ^ 3 ≠ 0 := by
            have : R ^ 3 < 1 := pow_lt_one₀ (pow_nonneg (by linarith) _) hR_lt1 (by decide); linarith
          have hfac : (1 - R ^ 3)⁻¹ * (1 / 3 * R ^ 0 + 1 / 3 * R ^ 1 + 1 / 3 * R ^ 2) =
              1 / 3 * (1 - R)⁻¹ := by
            field_simp [h1R, h1R3]; ring
          rw [← mul_assoc, hfac, mul_assoc]
        rw [hsh_comm]
        unfold lift3; congr 1
        rw [vMinMarkovOpP_eq_shifted_mul_two_pow]
        congr 1
        have h3dvd : 3 ^ (k + 1) ∣ 3 ^ (k + 2) := Nat.pow_dvd_pow 3 (by omega)
        apply ZMod.val_injective
        have hL : (2 : ZMod (3 ^ (k + 2))) ^ v_min * x = ((2 ^ v_min * x.val : ℕ) : ZMod (3 ^ (k + 2))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        have hR : (2 : ZMod (3 ^ (k + 1))) ^ v_min * ((x.val : ℕ) : ZMod (3 ^ (k + 1))) =
            ((2 ^ v_min * x.val : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; rfl
        rw [hL, hR, ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
      have hlin : ∀ (f₁ f₂ : ZMod (3 ^ (k + 1)) → ℝ),
          vMinMarkovOpP v_min p (k + 1) (fun u => f₁ u - f₂ u) =
            fun x => vMinMarkovOpP v_min p (k + 1) f₁ x - vMinMarkovOpP v_min p (k + 1) f₂ x := by
        intro f₁ f₂; funext x; unfold vMinMarkovOpP
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have hδk_next : IsPureShell (k + 1)
          (shellDiff3 (k + 1) (vMinSyrMeasureP v_min p (k + 2)) (vMinSyrMeasureP v_min p (k + 1))) := by
        have heq : shellDiff3 (k + 1) (vMinSyrMeasureP v_min p (k + 2)) (vMinSyrMeasureP v_min p (k + 1)) =
            vMinMarkovOpP v_min p (k + 1) δk := by
          funext x; unfold shellDiff3; dsimp only [vMinSyrMeasureP]
          have hδ_eq : δk = fun u => vMinSyrMeasureP v_min p (k + 1) u - lift3 k (vMinSyrMeasureP v_min p k) u := rfl
          rw [← congrFun hcomm x, hδ_eq, hlin]; rfl
        rw [heq]
        exact vMinMarkovOpP_preserves_isPureShell v_min hp0 hp1 k δk hδk_ps
      have hps_y := hδk_next ((y.val : ℕ) : ZMod (3 ^ (k + 2)))
      unfold shellDiff3 at hps_y
      have hlift_c : ∀ c : ℕ, c < 3 →
          lift3 (k + 1) (vMinSyrMeasureP v_min p (k + 1))
            (((y.val : ℕ) : ZMod (3 ^ (k + 2))) + ((c * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) =
          (1 / 3 : ℝ) * vMinSyrMeasureP v_min p (k + 1) y := by
        intro c hc; unfold lift3; congr 2
        have h3p2 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
        have hlt : y.val + c * 3 ^ (k + 1) < 3 ^ (k + 2) := by
          have hc1 : (c + 1) * 3 ^ (k + 1) ≤ 3 * 3 ^ (k + 1) := Nat.mul_le_mul_right _ hc
          nlinarith [y.val_lt, h3p2]
        have hsum_cast : ((y.val : ℕ) : ZMod (3 ^ (k + 2))) + ((c * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) =
            ((y.val + c * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by push_cast; rfl
        rw [hsum_cast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        apply ZMod.val_injective
        rw [ZMod.val_natCast, add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.val_lt]
      have hl0 := hlift_c 0 (by decide); simp only [zero_mul, Nat.cast_zero, add_zero] at hl0
      have hl1 := hlift_c 1 (by decide); simp only [one_mul] at hl1
      have hl2 := hlift_c 2 (by decide)
      have ha1 : ((y.val : ℕ) : ZMod (3 ^ (k + 2))) + ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) =
          ((y.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by push_cast; rfl
      have ha2 : ((y.val : ℕ) : ZMod (3 ^ (k + 2))) + ((2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) =
          ((y.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by push_cast; rfl
      rw [hl0, hl1, hl2, ha1, ha2] at hps_y
      linarith

private theorem shellDiff3_fiber_sum_zero_w11 (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (y : ZMod (3 ^ k)) :
    let δ := shellDiff3 k (vMinSyrMeasureP v_min p (k + 1)) (vMinSyrMeasureP v_min p k)
    δ ((y.val : ℕ) : ZMod (3 ^ (k + 1))) +
    δ ((y.val + 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) +
    δ ((y.val + 2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) = 0 := by
  dsimp only
  set μ := vMinSyrMeasureP v_min p (k + 1)
  set μprev := vMinSyrMeasureP v_min p k
  have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
  have h3dvd : 3 ^ k ∣ 3 ^ (k + 1) := by rw [h3p]; exact dvd_mul_left _ 3
  have hlift : ∀ c : Fin 3,
      lift3 k μprev ((y.val + c.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) = (1 / 3 : ℝ) * μprev y := by
    intro c
    unfold lift3
    congr 1; congr 1
    have hmod : (((y.val + c.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))).val : ℕ) % 3 ^ k = y.val := by
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.val_lt]
    apply ZMod.val_injective
    rw [ZMod.val_natCast, hmod]
  have hl0 := hlift ⟨0, by decide⟩
  have hl1 := hlift ⟨1, by decide⟩
  have hl2 := hlift ⟨2, by decide⟩
  simp only [zero_mul, add_zero, one_mul] at hl0 hl1 hl2
  unfold shellDiff3
  rw [hl0, hl1, hl2]
  have hm := vMinSyrMeasureP_marginalize_w11 v_min hp0 hp1 k y
  dsimp only [μ, μprev] at *
  linarith

/-- **EXACT PURE-SHELL `3^k`-FIBER SHIFT CORRELATION THEOREM (`[JK1A]` + `[JL1B]`)**:
For EVERY `v_min : ℕ`, EVERY `p ∈ (0, 1)`, EVERY `k : ℕ`, and EVERY `D : ℕ`:
1. If `3^{k + 1} ∣ D`, then `pureShellDispCorr v_min p k D = vMinShellL2P v_min p k`,
2. If `3^k ∣ D` and `¬ (3^{k + 1} ∣ D)`, then
   **`pureShellDispCorr v_min p k D = -(1 / 2 : ℝ) * vMinShellL2P v_min p k`**! -/
theorem pure_shell_fiber_shift_corr_eq_neg_half (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (k D : ℕ) :
    (3 ^ (k + 1) ∣ D → pureShellDispCorr v_min p k D = vMinShellL2P v_min p k) ∧
    (3 ^ k ∣ D → ¬ (3 ^ (k + 1) ∣ D) →
      pureShellDispCorr v_min p k D = -(1 / 2 : ℝ) * vMinShellL2P v_min p k) := by
  set δ := shellDiff3 k (vMinSyrMeasureP v_min p (k + 1)) (vMinSyrMeasureP v_min p k)
  have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
  have hvMinShell_eq : vMinShellL2P v_min p k =
      ((3 ^ (k + 1) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ (k + 1)), (δ u) ^ 2 := by
    have ht := displacedCorrA_telescoping v_min hp0 hp1 k 0
    dsimp only at ht
    have hA0 : ∀ n, displacedCorrA v_min p n 0 = vMinSyrL2P v_min p n := fun n => by
      unfold displacedCorrA vMinSyrL2P; congr 1
      refine Finset.sum_congr rfl fun u _ => by dsimp only [tFourIter]; rw [sq]
    rw [hA0, hA0] at ht
    unfold vMinShellL2P; rw [← ht]; congr 1
    refine Finset.sum_congr rfl fun u _ => by dsimp only [tFourIter]; rw [sq]
  refine ⟨?_, ?_⟩
  · intro hdvd
    obtain ⟨q, rfl⟩ := hdvd
    unfold pureShellDispCorr; dsimp only
    rw [hvMinShell_eq]
    congr 1; refine Finset.sum_congr rfl fun u _ => ?_
    have hper : tFourIter (k + 1) (3 ^ (k + 1) * q) u = u := by
      rw [tFourIter_mod_period_w11, Nat.mul_mod_right]; rfl
    rw [hper, sq]
  · intro hdvd hndvd
    obtain ⟨q, rfl⟩ := hdvd
    have hq_ne0 : q % 3 ≠ 0 := by
      intro h0
      apply hndvd
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h0
      exact ⟨m, by rw [hm, h3p]; ring⟩
    -- Decompose sum over ZMod (3^(k+1)) into 3^k fibers {y, y + 3^k, y + 2*3^k}!
    let e : ZMod (3 ^ k) × Fin 3 ≃ ZMod (3 ^ (k + 1)) :=
      { toFun := fun yc => ((yc.1.val + yc.2.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))
        invFun := fun u => (((u.val : ℕ) : ZMod (3 ^ k)),
          ⟨u.val / 3 ^ k, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h3p]; exact u.val_lt)⟩)
        left_inv := fun ⟨y, c⟩ => by
          have hlt : y.val + c.val * 3 ^ k < 3 ^ (k + 1) := by
            have hy := y.val_lt; have hc := c.isLt; nlinarith
          have hval : ((y.val + c.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))).val = y.val + c.val * 3 ^ k := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          refine Prod.ext (ZMod.val_injective _ ?_) (Fin.ext ?_)
          · dsimp only; rw [hval, ZMod.val_natCast, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.val_lt]
          · dsimp only; rw [hval]
            have hpos : 0 < 3 ^ k := by positivity
            rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt y.val_lt, zero_add]
        right_inv := fun u => by
          have hmod : (((u.val : ℕ) : ZMod (3 ^ k))).val = u.val % 3 ^ k := by rw [ZMod.val_natCast]
          dsimp only; rw [hmod]
          have hdm : u.val % 3 ^ k + (u.val / 3 ^ k) * 3 ^ k = u.val := by
            rw [mul_comm]; exact Nat.mod_add_div u.val (3 ^ k)
          rw [hdm, ZMod.natCast_zmod_val] }
    have hsum_eq : ∀ f : ZMod (3 ^ (k + 1)) → ℝ,
        ∑ u : ZMod (3 ^ (k + 1)), f u =
          ∑ y : ZMod (3 ^ k),
            (f ((y.val : ℕ) : ZMod (3 ^ (k + 1))) +
             f ((y.val + 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) +
             f ((y.val + 2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) := by
      intro f
      rw [← Fintype.sum_equiv e (fun yc => f (e yc)) f (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fin.sum_univ_three]
      change f ((y.val + 0 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) +
          f ((y.val + 1 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) +
          f ((y.val + 2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) = _
      rw [zero_mul, add_zero, one_mul]
    have hshift : ∀ (y : ZMod (3 ^ k)) (c : Fin 3),
        tFourIter (k + 1) (3 ^ k * q) ((y.val + c.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
          ((y.val + ((c.val + q) % 3) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
      intro y c
      rw [tFourIter_mul_three_pow_w11]
      have h1 : ((y.val + c.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) +
          ((q * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
          ((y.val + (c.val + q) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; ring
      rw [h1]
      have hdm : (c.val + q) * 3 ^ k = ((c.val + q) % 3) * 3 ^ k + ((c.val + q) / 3) * 3 ^ (k + 1) := by
        have h := (Nat.mod_add_div (c.val + q) 3).symm
        calc (c.val + q) * 3 ^ k = ((c.val + q) % 3 + 3 * ((c.val + q) / 3)) * 3 ^ k := by rw [← h]
          _ = ((c.val + q) % 3) * 3 ^ k + ((c.val + q) / 3) * (3 * 3 ^ k) := by ring
          _ = _ := by rw [← h3p]
      rw [hdm, ← add_assoc, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    rw [hvMinShell_eq]; unfold pureShellDispCorr
    dsimp only
    rw [hsum_eq (fun u => δ u * δ (tFourIter (k + 1) (3 ^ k * q) u)),
      hsum_eq (fun u => (δ u) ^ 2)]
    have hfib : ∀ y : ZMod (3 ^ k),
        δ ((y.val : ℕ) : ZMod (3 ^ (k + 1))) *
          δ (tFourIter (k + 1) (3 ^ k * q) ((y.val : ℕ) : ZMod (3 ^ (k + 1)))) +
        δ ((y.val + 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) *
          δ (tFourIter (k + 1) (3 ^ k * q) ((y.val + 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) +
        δ ((y.val + 2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) *
          δ (tFourIter (k + 1) (3 ^ k * q) ((y.val + 2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
        -(1 / 2 : ℝ) *
          (δ ((y.val : ℕ) : ZMod (3 ^ (k + 1))) ^ 2 +
           δ ((y.val + 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) ^ 2 +
           δ ((y.val + 2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) ^ 2) := by
      intro y
      have h0 := hshift y ⟨0, by decide⟩
      have h1 := hshift y ⟨1, by decide⟩
      have h2 := hshift y ⟨2, by decide⟩
      simp only [zero_mul, add_zero, one_mul, zero_add] at h0 h1 h2
      rw [h0, h1, h2]
      have hz := shellDiff3_fiber_sum_zero_w11 v_min hp0 hp1 k y
      dsimp only at hz
      have hq_cases : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hq_cases with hq1 | hq2
      · rw [hq1, show (1 + q) % 3 = 2 by omega, show (2 + q) % 3 = 0 by omega]
        simp only [zero_mul, add_zero, one_mul]
        set a := δ ((y.val : ℕ) : ZMod (3 ^ (k + 1)))
        set b := δ ((y.val + 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))
        set c := δ ((y.val + 2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))
        have hsq : (a + b + c) ^ 2 = 0 := by rw [hz]; norm_num
        linarith [hsq]
      · rw [hq2, show (1 + q) % 3 = 0 by omega, show (2 + q) % 3 = 1 by omega]
        simp only [zero_mul, add_zero, one_mul]
        set a := δ ((y.val : ℕ) : ZMod (3 ^ (k + 1)))
        set b := δ ((y.val + 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))
        set c := δ ((y.val + 2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))
        have hsq : (a + b + c) ^ 2 = 0 := by rw [hz]; norm_num
        linarith [hsq]
    calc ((3 ^ (k + 1) : ℕ) : ℝ) * ∑ y : ZMod (3 ^ k),
          (δ ((y.val : ℕ) : ZMod (3 ^ (k + 1))) *
            δ (tFourIter (k + 1) (3 ^ k * q) ((y.val : ℕ) : ZMod (3 ^ (k + 1)))) +
           δ ((y.val + 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) *
            δ (tFourIter (k + 1) (3 ^ k * q) ((y.val + 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) +
           δ ((y.val + 2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) *
            δ (tFourIter (k + 1) (3 ^ k * q) ((y.val + 2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))))
        = ((3 ^ (k + 1) : ℕ) : ℝ) * ∑ y : ZMod (3 ^ k),
            (-(1 / 2 : ℝ) *
              (δ ((y.val : ℕ) : ZMod (3 ^ (k + 1))) ^ 2 +
               δ ((y.val + 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) ^ 2 +
               δ ((y.val + 2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) ^ 2)) := by
            congr 1; exact Finset.sum_congr rfl fun y _ => hfib y
      _ = -(1 / 2 : ℝ) * (((3 ^ (k + 1) : ℕ) : ℝ) * ∑ y : ZMod (3 ^ k),
            (δ ((y.val : ℕ) : ZMod (3 ^ (k + 1))) ^ 2 +
             δ ((y.val + 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) ^ 2 +
             δ ((y.val + 2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) ^ 2)) := by
            rw [← Finset.mul_sum]; ring

private theorem hasSum_geom_dvd_w11 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {M : ℕ} (hM : 1 ≤ M) :
    HasSum (fun d : ℕ => if M ∣ d + 1 then q ^ (d + 1) else 0) (q ^ M / (1 - q ^ M)) := by
  let g : ℕ → ℕ := fun m => M * (m + 1) - 1
  have hg_inj : Function.Injective g := by
    intro a b hab; dsimp only [g] at hab
    have ha : 1 ≤ M * (a + 1) := Nat.mul_pos hM (Nat.succ_pos a)
    have hb : 1 ≤ M * (b + 1) := Nat.mul_pos hM (Nat.succ_pos b)
    have hmul : M * (a + 1) = M * (b + 1) := by omega
    have h1 := Nat.eq_of_mul_eq_mul_left hM hmul; omega
  have hzero : ∀ d : ℕ, d ∉ Set.range g → (if M ∣ d + 1 then q ^ (d + 1) else 0) = 0 := by
    intro d hd
    have hndvd : ¬ (M ∣ d + 1) := by
      intro ⟨c, hc⟩
      have hc0 : 1 ≤ c := by
        rcases c with _ | c
        · simp at hc
        · omega
      apply hd; refine ⟨c - 1, ?_⟩; dsimp only [g]
      have : c - 1 + 1 = c := by omega
      rw [this, ← hc]; omega
    simp [hndvd]
  rw [← hg_inj.hasSum_iff hzero]
  change HasSum (fun m : ℕ => if M ∣ g m + 1 then q ^ (g m + 1) else 0) (q ^ M / (1 - q ^ M))
  have hcomp : (fun m : ℕ => if M ∣ g m + 1 then q ^ (g m + 1) else 0) =
      fun m : ℕ => q ^ M * (q ^ M) ^ m := by
    funext m
    have hgm : g m + 1 = M * (m + 1) := by
      dsimp only [g]; have : 1 ≤ M * (m + 1) := Nat.mul_pos hM (Nat.succ_pos m); omega
    rw [hgm]; simp only [dvd_mul_right, ↓reduceIte]
    rw [Nat.mul_succ, pow_add, pow_mul, mul_comm]
  rw [hcomp]
  have hqM0 : 0 ≤ q ^ M := pow_nonneg hq0 M
  have hqM1 : q ^ M < 1 := pow_lt_one₀ hq0 hq1 (by omega)
  have hgeom := (hasSum_geometric_of_lt_one hqM0 hqM1).mul_left (q ^ M)
  simpa only [div_eq_mul_inv] using hgeom

/-- **EXACT GENERAL-`p` ZERO-CUTOFF SHELL-CANCELLATION IDENTITY (`[JK1A]` + `[JL1B]`)**:
For EVERY `v_min : ℕ`, EVERY `p ∈ (0, 1)`, and EVERY `N : ℕ`:
1. `0 < shellCancelCoeffP p k ∧ shellCancelCoeffP p k < 1`,
   with critical evaluations `shellCancelCoeffP (1 / 2) 0 = 2 / 7` and
   `shellCancelCoeffP (1 / 2) 1 = 22 / 1387`,
2. For ALL `p ∈ (0, 1 / 2]` and ALL `k : ℕ`, every damping weight is **strictly positive**:
   `0 < (1 - apCriticalityLambda 3 p) + apCriticalityLambda 3 p * shellCancelCoeffP p k`,
3. **Exact Zero-Cutoff Identity (`∀ v_min, p ∈ (0, 1), N : ℕ`, ZERO truncation)**:
   `HasSum (fun d => 2 * Λ * (1 - p)^(2(d+1)) * ∑ k ∈ range N, if 3^k ∣ d+1 then 0 else pureShellDispCorr v_min p k (d+1))`
   `  (vMinShellL2P v_min p N + ∑ k ∈ range N, ((1 - Λ) + Λ * shellCancelCoeffP p k) * vMinShellL2P v_min p k - (Λ * (1 + (1 - p)^2) / (1 - (1 - p)^2) - 1))`,
4. **Critical `p = 1 / 2` Specialization (`Λ = 1`)** + **Exact `N = 0, 1` Closed Forms (`T(0) = T(1) = 0`)**:
   - `vMinShellL2P v_min p 0 = apCriticalityLambda 3 p * (1 + (1 - p)^2) / (1 - (1 - p)^2) - 1`,
   - `vMinShellL2P v_min p 1 + ((1 - Λ) + Λ * shellCancelCoeffP p 0) * vMinShellL2P v_min p 0 = apCriticalityLambda 3 p * (1 + (1 - p)^2) / (1 - (1 - p)^2) - 1`,
   - At `p = 1 / 2`: `vMinShellL2P v_min (1 / 2) 0 = 2 / 3` and `vMinShellL2P v_min (1 / 2) 1 = 10 / 21` for EVERY `v_min : ℕ`! -/
theorem exact_general_p_zero_cutoff_shell_cancellation_identity :
    ((∀ {p : ℝ}, 0 < p → p < 1 → ∀ k : ℕ, 0 < shellCancelCoeffP p k ∧ shellCancelCoeffP p k < 1) ∧
      shellCancelCoeffP (1 / 2) 0 = 2 / 7 ∧ shellCancelCoeffP (1 / 2) 1 = 22 / 1387) ∧
    (∀ {p : ℝ}, 0 < p → p ≤ 1 / 2 → ∀ k : ℕ,
      0 < (1 - apCriticalityLambda 3 p) + apCriticalityLambda 3 p * shellCancelCoeffP p k) ∧
    (∀ (v_min : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ N : ℕ,
      HasSum
        (fun d : ℕ =>
          2 * apCriticalityLambda 3 p * (1 - p) ^ (2 * (d + 1)) *
            ∑ k ∈ Finset.range N, if 3 ^ k ∣ d + 1 then 0 else pureShellDispCorr v_min p k (d + 1))
        (vMinShellL2P v_min p N +
          ∑ k ∈ Finset.range N,
            ((1 - apCriticalityLambda 3 p) + apCriticalityLambda 3 p * shellCancelCoeffP p k) *
              vMinShellL2P v_min p k -
          (apCriticalityLambda 3 p * (1 + (1 - p) ^ 2) / (1 - (1 - p) ^ 2) - 1))) ∧
    ((∀ (v_min N : ℕ),
      HasSum
        (fun d : ℕ =>
          2 * (1 / 4 : ℝ) ^ (d + 1) *
            ∑ k ∈ Finset.range N,
              if 3 ^ k ∣ d + 1 then 0 else pureShellDispCorr v_min (1 / 2) k (d + 1))
        (vMinShellL2P v_min (1 / 2) N +
          ∑ k ∈ Finset.range N, shellCancelCoeffP (1 / 2) k * vMinShellL2P v_min (1 / 2) k - 2 / 3)) ∧
      (∀ (v_min : ℕ) {p : ℝ}, 0 < p → p < 1 →
        vMinShellL2P v_min p 0 = apCriticalityLambda 3 p * (1 + (1 - p) ^ 2) / (1 - (1 - p) ^ 2) - 1 ∧
        vMinShellL2P v_min p 1 +
          ((1 - apCriticalityLambda 3 p) + apCriticalityLambda 3 p * shellCancelCoeffP p 0) *
            vMinShellL2P v_min p 0 =
          apCriticalityLambda 3 p * (1 + (1 - p) ^ 2) / (1 - (1 - p) ^ 2) - 1) ∧
      (∀ v_min : ℕ, vMinShellL2P v_min (1 / 2) 0 = 2 / 3 ∧ vMinShellL2P v_min (1 / 2) 1 = 10 / 21)) := by
  have hc_bounds : ∀ {p : ℝ}, 0 < p → p < 1 → ∀ k : ℕ,
      0 < shellCancelCoeffP p k ∧ shellCancelCoeffP p k < 1 := by
    intro p hp0 hp1 k
    unfold shellCancelCoeffP
    set y : ℝ := (1 - p) ^ (2 * 3 ^ k)
    have hy0 : 0 < y := pow_pos (by linarith) _
    have hy1 : y < 1 := pow_lt_one₀ (by linarith) (by linarith) (by positivity)
    have hden_pos : 0 < 1 - y ^ 3 := by
      have : y ^ 3 < 1 := pow_lt_one₀ hy0.le hy1 (by decide); linarith
    have hnum_pos : 0 < y + y ^ 2 - 2 * y ^ 3 := by
      have hfac : y + y ^ 2 - 2 * y ^ 3 = y * (1 - y) * (1 + 2 * y) := by ring
      rw [hfac]; positivity
    have hlt : y + y ^ 2 - 2 * y ^ 3 < 1 - y ^ 3 := by
      have hdiff : (1 - y ^ 3) - (y + y ^ 2 - 2 * y ^ 3) = (1 - y) * (1 - y ^ 2) := by ring
      have hy2 : y ^ 2 < 1 := pow_lt_one₀ hy0.le hy1 (by decide)
      nlinarith
    exact ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr hlt⟩
  have hc0 : shellCancelCoeffP (1 / 2) 0 = 2 / 7 := by unfold shellCancelCoeffP; norm_num
  have hc1 : shellCancelCoeffP (1 / 2) 1 = 22 / 1387 := by unfold shellCancelCoeffP; norm_num
  have hdamp_pos : ∀ {p : ℝ}, 0 < p → p ≤ 1 / 2 → ∀ k : ℕ,
      0 < (1 - apCriticalityLambda 3 p) + apCriticalityLambda 3 p * shellCancelCoeffP p k := by
    intro p hp0 hp_half k
    have hp1 : p < 1 := by linarith
    have hlam_pos : 0 < apCriticalityLambda 3 p := by
      unfold apCriticalityLambda
      have hden : 0 < 2 - p := by linarith
      positivity
    have hlam_le1 : apCriticalityLambda 3 p ≤ 1 := by
      unfold apCriticalityLambda
      have hden : 0 < 2 - p := by linarith
      rw [div_le_one hden]; linarith
    have hck := (hc_bounds hp0 hp1 k).1
    have hprod : 0 < apCriticalityLambda 3 p * shellCancelCoeffP p k := mul_pos hlam_pos hck
    linarith
  have hmain : ∀ (v_min : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ N : ℕ,
      HasSum
        (fun d : ℕ =>
          2 * apCriticalityLambda 3 p * (1 - p) ^ (2 * (d + 1)) *
            ∑ k ∈ Finset.range N, if 3 ^ k ∣ d + 1 then 0 else pureShellDispCorr v_min p k (d + 1))
        (vMinShellL2P v_min p N +
          ∑ k ∈ Finset.range N,
            ((1 - apCriticalityLambda 3 p) + apCriticalityLambda 3 p * shellCancelCoeffP p k) *
              vMinShellL2P v_min p k -
          (apCriticalityLambda 3 p * (1 + (1 - p) ^ 2) / (1 - (1 - p) ^ 2) - 1)) := by
    intro v_min p hp0 hp1 N
    set r : ℝ := 1 - p
    set Λ : ℝ := apCriticalityLambda 3 p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
    have hr2_1 : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
    -- Step 1: Telescoping of displacedCorrA and vMinSyrL2P!
    have hA0 : ∀ D : ℕ, displacedCorrA v_min p 0 D = 1 := by
      intro D; unfold displacedCorrA
      have hcard : (Finset.univ : Finset (ZMod (3 ^ 0))) = {0} := by decide
      rw [hcard, Finset.sum_singleton]; simp [vMinSyrMeasureP]
    have hA_tele : ∀ (n D : ℕ),
        displacedCorrA v_min p n D = 1 + ∑ k ∈ Finset.range n, pureShellDispCorr v_min p k D := by
      intro n D
      induction n with
      | zero => simp [hA0]
      | succ n ih =>
          rw [Finset.sum_range_succ, ← add_assoc, ← ih]
          have ht := displacedCorrA_telescoping v_min hp0 hp1 n D
          dsimp only at ht
          have hp_eq : pureShellDispCorr v_min p n D =
              displacedCorrA v_min p (n + 1) D - displacedCorrA v_min p n D := ht
          linarith
    have hE_tele : vMinSyrL2P v_min p N = 1 + ∑ k ∈ Finset.range N, vMinShellL2P v_min p k := by
      have h0 : displacedCorrA v_min p N 0 = vMinSyrL2P v_min p N := by
        unfold displacedCorrA vMinSyrL2P; congr 1
        refine Finset.sum_congr rfl fun u _ => by dsimp only [tFourIter]; rw [sq]
      rw [← h0, hA_tele N 0]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      exact (pure_shell_fiber_shift_corr_eq_neg_half v_min hp0 hp1 k 0).1 (dvd_zero _)
    -- Step 2: HasSum of the constant-1 term!
    have hconst_sum : HasSum (fun d : ℕ => 2 * Λ * r ^ (2 * (d + 1))) (2 * Λ * (r ^ 2 / (1 - r ^ 2))) := by
      have h1 := hasSum_geom_dvd_w11 hr2_0 hr2_1 (M := 1) le_rfl
      have h1' : (fun d : ℕ => if 1 ∣ d + 1 then (r ^ 2) ^ (d + 1) else 0) =
          fun d : ℕ => r ^ (2 * (d + 1)) := by
        funext d; rw [← pow_mul]; simp only [one_dvd, ↓reduceIte]
      rw [h1', pow_one] at h1
      have h2 := h1.mul_left (2 * Λ)
      simpa only [mul_assoc] using h2
    -- Step 3: For each k, HasSum of the 3^k-divisible shell-cancellation term!
    have hshell_k_sum : ∀ k : ℕ,
        HasSum
          (fun d : ℕ =>
            2 * Λ * r ^ (2 * (d + 1)) *
              (if 3 ^ k ∣ d + 1 then pureShellDispCorr v_min p k (d + 1) else 0))
          (-(Λ * shellCancelCoeffP p k * vMinShellL2P v_min p k)) := by
      intro k
      set y : ℝ := r ^ (2 * 3 ^ k)
      have hy0 : 0 < y := pow_pos hr0 _
      have hy1 : y < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
      have h1my : 1 - y ≠ 0 := by linarith
      have h1my3 : 1 - y ^ 3 ≠ 0 := by
        have : y ^ 3 < 1 := pow_lt_one₀ hy0.le hy1 (by decide); linarith
      have hpow_k : (r ^ 2) ^ (3 ^ k) = y := by dsimp only [y]; rw [← pow_mul]
      have hpow_k1 : (r ^ 2) ^ (3 ^ (k + 1)) = y ^ 3 := by
        dsimp only [y]; rw [← pow_mul, ← pow_mul, pow_succ]; congr 1; ring
      have hsum_k := hasSum_geom_dvd_w11 hr2_0 hr2_1 (M := 3 ^ k) (Nat.one_le_pow k 3 (by decide))
      have hsum_k1 := hasSum_geom_dvd_w11 hr2_0 hr2_1 (M := 3 ^ (k + 1)) (Nat.one_le_pow (k + 1) 3 (by decide))
      rw [hpow_k] at hsum_k
      rw [hpow_k1] at hsum_k1
      have hcomb := (hsum_k1.mul_left (3 * Λ * vMinShellL2P v_min p k)).sub
        (hsum_k.mul_left (Λ * vMinShellL2P v_min p k))
      have hfn_eq : (fun d : ℕ =>
            3 * Λ * vMinShellL2P v_min p k * (if 3 ^ (k + 1) ∣ d + 1 then (r ^ 2) ^ (d + 1) else 0) -
            Λ * vMinShellL2P v_min p k * (if 3 ^ k ∣ d + 1 then (r ^ 2) ^ (d + 1) else 0)) =
          fun d : ℕ =>
            2 * Λ * r ^ (2 * (d + 1)) *
              (if 3 ^ k ∣ d + 1 then pureShellDispCorr v_min p k (d + 1) else 0) := by
        funext d
        have hfib := pure_shell_fiber_shift_corr_eq_neg_half v_min hp0 hp1 k (d + 1)
        rw [← pow_mul]
        by_cases h1 : 3 ^ (k + 1) ∣ d + 1
        · have h0 : 3 ^ k ∣ d + 1 := dvd_trans (Nat.pow_dvd_pow 3 (Nat.le_succ k)) h1
          simp only [h1, h0, ↓reduceIte]; rw [hfib.1 h1]; ring
        · by_cases h0 : 3 ^ k ∣ d + 1
          · simp only [h1, h0, ↓reduceIte]; rw [hfib.2 h0 h1]; ring
          · simp only [h1, h0, ↓reduceIte]; ring
      have hval_eq :
          3 * Λ * vMinShellL2P v_min p k * (y ^ 3 / (1 - y ^ 3)) -
          Λ * vMinShellL2P v_min p k * (y / (1 - y)) =
          -(Λ * shellCancelCoeffP p k * vMinShellL2P v_min p k) := by
        unfold shellCancelCoeffP
        have hy_eq : (1 - p) ^ (2 * 3 ^ k) = y := rfl
        rw [hy_eq]
        field_simp [h1my, h1my3]; ring
      rw [hfn_eq, hval_eq] at hcomb
      exact hcomb
    -- Step 4: Combine constant-1 + finite sum over k ∈ range N and subtract from Wave 9's HasSum!
    have hcancel_sum :
        HasSum
          (fun d : ℕ =>
            2 * Λ * r ^ (2 * (d + 1)) +
              ∑ k ∈ Finset.range N,
                2 * Λ * r ^ (2 * (d + 1)) *
                  (if 3 ^ k ∣ d + 1 then pureShellDispCorr v_min p k (d + 1) else 0))
          (2 * Λ * (r ^ 2 / (1 - r ^ 2)) +
            ∑ k ∈ Finset.range N, -(Λ * shellCancelCoeffP p k * vMinShellL2P v_min p k)) :=
      hconst_sum.add (hasSum_sum fun k _ => hshell_k_sum k)
    have hfull := (exact_positive_displaced_collision_identity.2.1 v_min hp0 hp1 N)
    have hsub := hfull.sub hcancel_sum
    have hfn_sub :
        (fun d : ℕ =>
          2 * Λ * r ^ (2 * (d + 1)) * displacedCorrA v_min p N (d + 1) -
          (2 * Λ * r ^ (2 * (d + 1)) +
            ∑ k ∈ Finset.range N,
              2 * Λ * r ^ (2 * (d + 1)) *
                (if 3 ^ k ∣ d + 1 then pureShellDispCorr v_min p k (d + 1) else 0))) =
        fun d : ℕ =>
          2 * Λ * r ^ (2 * (d + 1)) *
            ∑ k ∈ Finset.range N, if 3 ^ k ∣ d + 1 then 0 else pureShellDispCorr v_min p k (d + 1) := by
      funext d
      rw [hA_tele N (d + 1), mul_add, mul_one, ← Finset.mul_sum]
      have hsplit : ∑ k ∈ Finset.range N, pureShellDispCorr v_min p k (d + 1) -
          ∑ k ∈ Finset.range N, (if 3 ^ k ∣ d + 1 then pureShellDispCorr v_min p k (d + 1) else 0) =
          ∑ k ∈ Finset.range N, (if 3 ^ k ∣ d + 1 then 0 else pureShellDispCorr v_min p k (d + 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      linear_combination (2 * Λ * r ^ (2 * (d + 1))) * hsplit
    have hval_sub :
        vMinShellL2P v_min p N - (Λ - 1) * vMinSyrL2P v_min p N -
        (2 * Λ * (r ^ 2 / (1 - r ^ 2)) +
          ∑ k ∈ Finset.range N, -(Λ * shellCancelCoeffP p k * vMinShellL2P v_min p k)) =
        vMinShellL2P v_min p N +
          ∑ k ∈ Finset.range N, ((1 - Λ) + Λ * shellCancelCoeffP p k) * vMinShellL2P v_min p k -
          (Λ * (1 + r ^ 2) / (1 - r ^ 2) - 1) := by
      rw [hE_tele, Finset.sum_neg_distrib]
      have h1mr2 : 1 - r ^ 2 ≠ 0 := by linarith
      have hsum_comb :
          ∑ k ∈ Finset.range N, ((1 - Λ) + Λ * shellCancelCoeffP p k) * vMinShellL2P v_min p k =
          (1 - Λ) * ∑ k ∈ Finset.range N, vMinShellL2P v_min p k +
            ∑ k ∈ Finset.range N, Λ * shellCancelCoeffP p k * vMinShellL2P v_min p k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum_comb]
      have hconst_eq : -(Λ - 1) - 2 * Λ * (r ^ 2 / (1 - r ^ 2)) = -(Λ * (1 + r ^ 2) / (1 - r ^ 2) - 1) := by
        field_simp [h1mr2]; ring
      linarith
    rw [hfn_sub, hval_sub] at hsub
    exact hsub
  -- Critical p = 1/2 specialization and N = 0, 1 exact closed forms!
  have hcrit : ∀ (v_min N : ℕ),
      HasSum
        (fun d : ℕ =>
          2 * (1 / 4 : ℝ) ^ (d + 1) *
            ∑ k ∈ Finset.range N,
              if 3 ^ k ∣ d + 1 then 0 else pureShellDispCorr v_min (1 / 2) k (d + 1))
        (vMinShellL2P v_min (1 / 2) N +
          ∑ k ∈ Finset.range N, shellCancelCoeffP (1 / 2) k * vMinShellL2P v_min (1 / 2) k - 2 / 3) := by
    intro v_min N
    have h := hmain v_min (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) N
    have hlam : apCriticalityLambda 3 (1 / 2) = 1 := by unfold apCriticalityLambda; norm_num
    rw [hlam] at h
    have hfn : (fun d : ℕ =>
          2 * 1 * (1 - 1 / 2 : ℝ) ^ (2 * (d + 1)) *
            ∑ k ∈ Finset.range N, if 3 ^ k ∣ d + 1 then 0 else pureShellDispCorr v_min (1 / 2) k (d + 1)) =
        fun d : ℕ =>
          2 * (1 / 4 : ℝ) ^ (d + 1) *
            ∑ k ∈ Finset.range N, if 3 ^ k ∣ d + 1 then 0 else pureShellDispCorr v_min (1 / 2) k (d + 1) := by
      funext d
      have h4 : (1 - 1 / 2 : ℝ) ^ (2 * (d + 1)) = (1 / 4 : ℝ) ^ (d + 1) := by
        rw [pow_mul]; norm_num
      rw [h4, mul_one]
    have hval : vMinShellL2P v_min (1 / 2) N +
          ∑ k ∈ Finset.range N, ((1 - 1) + 1 * shellCancelCoeffP (1 / 2) k) * vMinShellL2P v_min (1 / 2) k -
          (1 * (1 + (1 - 1 / 2 : ℝ) ^ 2) / (1 - (1 - 1 / 2 : ℝ) ^ 2) - 1) =
        vMinShellL2P v_min (1 / 2) N +
          ∑ k ∈ Finset.range N, shellCancelCoeffP (1 / 2) k * vMinShellL2P v_min (1 / 2) k - 2 / 3 := by
      have hc : (1 : ℝ) * (1 + (1 - 1 / 2 : ℝ) ^ 2) / (1 - (1 - 1 / 2 : ℝ) ^ 2) - 1 = 2 / 3 := by norm_num
      rw [hc]; simp only [sub_self, zero_add, one_mul]
    rw [hfn, hval] at h
    exact h
  have hN01 : ∀ (v_min : ℕ) {p : ℝ}, 0 < p → p < 1 →
      vMinShellL2P v_min p 0 = apCriticalityLambda 3 p * (1 + (1 - p) ^ 2) / (1 - (1 - p) ^ 2) - 1 ∧
      vMinShellL2P v_min p 1 +
        ((1 - apCriticalityLambda 3 p) + apCriticalityLambda 3 p * shellCancelCoeffP p 0) *
          vMinShellL2P v_min p 0 =
        apCriticalityLambda 3 p * (1 + (1 - p) ^ 2) / (1 - (1 - p) ^ 2) - 1 := by
    intro v_min p hp0 hp1
    have h0 := hmain v_min hp0 hp1 0
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at h0
    have h0eq : vMinShellL2P v_min p 0 -
        (apCriticalityLambda 3 p * (1 + (1 - p) ^ 2) / (1 - (1 - p) ^ 2) - 1) = 0 :=
      h0.unique hasSum_zero
    have h1 := hmain v_min hp0 hp1 1
    have h1fn : (fun d : ℕ =>
          2 * apCriticalityLambda 3 p * (1 - p) ^ (2 * (d + 1)) *
            ∑ k ∈ Finset.range 1, if 3 ^ k ∣ d + 1 then 0 else pureShellDispCorr v_min p k (d + 1)) =
        fun _ => 0 := by
      funext d; rw [Finset.sum_range_one, pow_zero]; simp only [one_dvd, ↓reduceIte, mul_zero]
    rw [h1fn, Finset.sum_range_one] at h1
    have h1eq : vMinShellL2P v_min p 1 +
        ((1 - apCriticalityLambda 3 p) + apCriticalityLambda 3 p * shellCancelCoeffP p 0) *
          vMinShellL2P v_min p 0 -
        (apCriticalityLambda 3 p * (1 + (1 - p) ^ 2) / (1 - (1 - p) ^ 2) - 1) = 0 :=
      h1.unique hasSum_zero
    exact ⟨sub_eq_zero.mp h0eq, sub_eq_zero.mp h1eq⟩
  have hN01_half : ∀ v_min : ℕ, vMinShellL2P v_min (1 / 2) 0 = 2 / 3 ∧ vMinShellL2P v_min (1 / 2) 1 = 10 / 21 := by
    intro v_min
    have h := hN01 v_min (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hlam : apCriticalityLambda 3 (1 / 2) = 1 := by unfold apCriticalityLambda; norm_num
    rw [hlam, hc0] at h
    have hs0 : vMinShellL2P v_min (1 / 2) 0 = 2 / 3 := by linarith [h.1]
    have hs1 : vMinShellL2P v_min (1 / 2) 1 = 10 / 21 := by rw [hs0] at h; linarith [h.2]
    exact ⟨hs0, hs1⟩
  exact ⟨⟨hc_bounds, hc0, hc1⟩, hdamp_pos, hmain, ⟨hcrit, hN01, hN01_half⟩⟩

-- ============================================================================
-- §2. `[JK1B]` + `[JL1C]` ALL-`m ≥ 1` COSET-LUMPING & RANK-`1` EXCURSION SCHUR
-- ============================================================================

/-- Exact mod-`2` even-step weight `P_0(p) = 1 / (2 - p)` of `dualWalkWeight` (exact for ALL `m ≥ 1`). -/
noncomputable def aff3ExcursionP0 (p : ℝ) : ℝ := 1 / (2 - p)

/-- Exact mod-`2` odd-step weight `P_1(p) = (1 - p) / (2 - p)` of `dualWalkWeight` (exact for ALL `m ≥ 1`). -/
noncomputable def aff3ExcursionP1 (p : ℝ) : ℝ := (1 - p) / (2 - p)

/-- Exact mod-`2` even-step fractional weight `W_even(v_min, p, γ)` of `fracDualWalkWeight`. -/
noncomputable def aff3ExcursionWEven (v_min : ℕ) (p γ : ℝ) : ℝ :=
  (3 : ℝ) ^ γ * p * (2 : ℝ) ^ (-γ * (v_min : ℝ)) / (1 - ((1 - p) * (2 : ℝ) ^ (-γ)) ^ 2)

/-- Exact mod-`2` odd-step fractional weight `W_odd(v_min, p, γ)` of `fracDualWalkWeight`. -/
noncomputable def aff3ExcursionWOdd (v_min : ℕ) (p γ : ℝ) : ℝ :=
  aff3ExcursionWEven v_min p γ * ((1 - p) * (2 : ℝ) ^ (-γ))

/-- Exact `(1, 0) → (1, 0)` well spectral radius `w_11 = W_even P_0 + W_odd P_1`. -/
noncomputable def aff3ExcursionW11 (v_min : ℕ) (p γ : ℝ) : ℝ :=
  aff3ExcursionWEven v_min p γ * aff3ExcursionP0 p +
    aff3ExcursionWOdd v_min p γ * aff3ExcursionP1 p

/-- Exact `(2, 0) → (1, 0)` well cross-transfer `w_21 = W_even P_1 + W_odd P_0`. -/
noncomputable def aff3ExcursionW21 (v_min : ℕ) (p γ : ℝ) : ℝ :=
  aff3ExcursionWEven v_min p γ * aff3ExcursionP1 p +
    aff3ExcursionWOdd v_min p γ * aff3ExcursionP0 p

/-- Exact Perron–Frobenius eigenvalue `ρ(E_B^{(m)}(γ)) = w_11 + w_21^2 / (1 - w_11)` (invariant across ALL `m ≥ 1`!). -/
noncomputable def aff3ExcursionRho (v_min : ℕ) (p γ : ℝ) : ℝ :=
  aff3ExcursionW11 v_min p γ +
    (aff3ExcursionW21 v_min p γ) ^ 2 / (1 - aff3ExcursionW11 v_min p γ)

/-- Exact rank-`1` row vector `u_B(a, b)` of `E_B^{(1)}(γ)` on `B_1 = {1, 2} × {1, 2}` (and `0` elsewhere). -/
noncomputable def aff3ExcursionRowVec (v_min : ℕ) (p γ : ℝ) (a b : ZMod 3) : ℝ :=
  if a = 1 ∧ b = 1 then
    if Even v_min then aff3ExcursionWOdd v_min p γ * aff3ExcursionP0 p
    else aff3ExcursionWEven v_min p γ * aff3ExcursionP1 p
  else if a = 1 ∧ b = 2 then
    if Even v_min then aff3ExcursionWEven v_min p γ * aff3ExcursionP1 p
    else aff3ExcursionWOdd v_min p γ * aff3ExcursionP0 p
  else if a = 2 ∧ b = 1 then
    if Even v_min then aff3ExcursionWOdd v_min p γ * aff3ExcursionP1 p
    else aff3ExcursionWEven v_min p γ * aff3ExcursionP0 p
  else if a = 2 ∧ b = 2 then
    if Even v_min then aff3ExcursionWEven v_min p γ * aff3ExcursionP0 p
    else aff3ExcursionWOdd v_min p γ * aff3ExcursionP1 p
  else 0

/-- Exact positive left-eigenvector weight `v_B(a) = w_21 / (1 - w_11)` (`a = 1`) and `1` (`a = 2`). -/
noncomputable def aff3ExcursionColVec (v_min : ℕ) (p γ : ℝ) (a : ZMod 3) : ℝ :=
  if a = 1 then aff3ExcursionW21 v_min p γ / (1 - aff3ExcursionW11 v_min p γ)
  else if a = 2 then 1
  else 0

/-- Exact mod-`3` coset-sum projection `π_* : ℝ^{Aff(ℤ/3^m ℤ)} → ℝ^{U_1 × ZMod 3}`. -/
noncomputable def cosetSumAff3 (m : ℕ) (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (a b : ZMod 3) : ℝ :=
  ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
    ∑ β ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b),
      φ α β

/-- Well projection `1_{W_m}` (`3 ∣ β`). -/
noncomputable def wellMask (m : ℕ) (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (α β : ZMod (3 ^ m)) : ℝ :=
  if β.val % 3 = 0 then φ α β else 0

/-- Boundary projection `1_{B_m}` (`¬ 3 ∣ β`, i.e., `v_3(β) = 0`). -/
noncomputable def boundaryMask (m : ℕ) (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (α β : ZMod (3 ^ m)) : ℝ :=
  if β.val % 3 ≠ 0 then φ α β else 0

/-- Level-`m` well-to-well block operator `M_{WW}^{(m)}(γ) = 1_{W_m} M_m(γ) 1_{W_m}`. -/
noncomputable def fracDualWalkWW (v_min : ℕ) (p γ : ℝ) (m : ℕ)
    (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ :=
  wellMask m (fracDualWalkAvgOp v_min p γ m (wellMask m φ))

/-- Full level-`m` `{v_3(β) = 0}` return-time / excursion Schur-complement operator
`E_B^{(m)}(γ) = M_{BB}^{(m)} + ∑_{t = 0}^∞ M_{BW}^{(m)} (M_{WW}^{(m)})^t M_{WB}^{(m)}` on `Aff(ℤ / 3^m ℤ)`. -/
noncomputable def fracDualWalkExcursionOp (v_min : ℕ) (p γ : ℝ) (m : ℕ)
    (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (α β : ZMod (3 ^ m)) : ℝ :=
  boundaryMask m (fracDualWalkAvgOp v_min p γ m (boundaryMask m φ)) α β +
    ∑' t : ℕ,
      boundaryMask m
        (fracDualWalkAvgOp v_min p γ m
          ((fracDualWalkWW v_min p γ m)^[t]
            (wellMask m (fracDualWalkAvgOp v_min p γ m (boundaryMask m φ))))) α β

private theorem dualWalkWeight_parity_sum_w11 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    (∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = 0), dualWalkWeight p m j =
      aff3ExcursionP0 p) ∧
    (∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = 1), dualWalkWeight p m j =
      aff3ExcursionP1 p) := by
  set r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hden_pos : 0 < 1 - r ^ (2 * 3 ^ m) := by
    have : r ^ (2 * 3 ^ m) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity); linarith
  have h1r2 : 1 - r ^ 2 ≠ 0 := by
    have : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide); linarith
  have h2mp : 2 - p ≠ 0 := by linarith
  have hgeom : ∑ t ∈ Finset.range (3 ^ m), (r ^ 2) ^ t = (1 - r ^ (2 * 3 ^ m)) / (1 - r ^ 2) := by
    rw [geom_sum_eq (ne_of_lt (pow_lt_one₀ hr0.le hr1 (by decide))), ← pow_mul]
    have h1 : r ^ 2 - 1 ≠ 0 := by have : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide); linarith
    field_simp [h1, h1r2]; ring
  have heven : ∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = 0), dualWalkWeight p m j =
      aff3ExcursionP0 p := by
    have hbij : ∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = 0), dualWalkWeight p m j =
        ∑ t ∈ Finset.range (3 ^ m), dualWalkWeight p m (2 * t) := by
      refine Finset.sum_nbij (fun j => j / 2) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ hEq
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hj₁) with ⟨_, hm1⟩
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hj₂) with ⟨_, hm2⟩
        dsimp only at hEq; omega
      · intro t ht; have ht' := Finset.mem_range.mp (Finset.mem_coe.mp ht)
        refine ⟨2 * t, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩), by dsimp only; omega⟩
      · intro j hj; have hm := (Finset.mem_filter.mp hj).2; congr 1; omega
    rw [hbij]; unfold dualWalkWeight aff3ExcursionP0
    have hpull : ∑ t ∈ Finset.range (3 ^ m), (1 - r ^ (2 * 3 ^ m))⁻¹ * (p * r ^ (2 * t)) =
        (1 - r ^ (2 * 3 ^ m))⁻¹ * p * ∑ t ∈ Finset.range (3 ^ m), (r ^ 2) ^ t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by rw [pow_mul r 2 t]; ring
    change ∑ t ∈ Finset.range (3 ^ m), (1 - r ^ (2 * 3 ^ m))⁻¹ * (p * r ^ (2 * t)) = 1 / (2 - p)
    rw [hpull, hgeom]
    have hfac : 1 - r ^ 2 = p * (2 - p) := by dsimp only [r]; ring
    rw [hfac]; field_simp [hden_pos.ne', hp0.ne', h2mp]
  have hodd : ∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = 1), dualWalkWeight p m j =
      aff3ExcursionP1 p := by
    have hbij : ∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = 1), dualWalkWeight p m j =
        ∑ t ∈ Finset.range (3 ^ m), dualWalkWeight p m (2 * t + 1) := by
      refine Finset.sum_nbij (fun j => j / 2) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ hEq
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hj₁) with ⟨_, hm1⟩
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hj₂) with ⟨_, hm2⟩
        dsimp only at hEq; omega
      · intro t ht; have ht' := Finset.mem_range.mp (Finset.mem_coe.mp ht)
        refine ⟨2 * t + 1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩), by dsimp only; omega⟩
      · intro j hj; have hm := (Finset.mem_filter.mp hj).2; congr 1; omega
    rw [hbij]; unfold dualWalkWeight aff3ExcursionP1
    have hpull : ∑ t ∈ Finset.range (3 ^ m), (1 - r ^ (2 * 3 ^ m))⁻¹ * (p * r ^ (2 * t + 1)) =
        (1 - r ^ (2 * 3 ^ m))⁻¹ * p * r * ∑ t ∈ Finset.range (3 ^ m), (r ^ 2) ^ t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by rw [pow_succ, pow_mul r 2 t]; ring
    change ∑ t ∈ Finset.range (3 ^ m), (1 - r ^ (2 * 3 ^ m))⁻¹ * (p * r ^ (2 * t + 1)) = r / (2 - p)
    rw [hpull, hgeom]
    have hfac : 1 - r ^ 2 = p * (2 - p) := by dsimp only [r]; ring
    rw [hfac]; field_simp [hden_pos.ne', hp0.ne', h2mp]
  exact ⟨heven, hodd⟩

private theorem fracDualWalkWeight_parity_sum_w11 (v_min m : ℕ) {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hγ0 : 0 ≤ γ) :
    (∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = 0), fracDualWalkWeight v_min p γ m j =
      aff3ExcursionWEven v_min p γ) ∧
    (∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = 1), fracDualWalkWeight v_min p γ m j =
      aff3ExcursionWOdd v_min p γ) := by
  set q : ℝ := (1 - p) * (2 : ℝ) ^ (-γ)
  set C : ℝ := (3 : ℝ) ^ γ * p * (2 : ℝ) ^ (-γ * (v_min : ℝ))
  have h2neg_pos : 0 < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2neg_le1 : (2 : ℝ) ^ (-γ) ≤ 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hγ0)
  have hq0 : 0 < q := mul_pos (by linarith) h2neg_pos
  have hq1 : q < 1 := by
    calc q = (1 - p) * (2 : ℝ) ^ (-γ) := rfl
      _ ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left h2neg_le1 (by linarith)
      _ < 1 := by linarith
  have hden_pos : 0 < 1 - q ^ (2 * 3 ^ m) := by
    have : q ^ (2 * 3 ^ m) < 1 := pow_lt_one₀ hq0.le hq1 (by positivity); linarith
  have h1q2 : 1 - q ^ 2 ≠ 0 := by
    have : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide); linarith
  have hgeom : ∑ t ∈ Finset.range (3 ^ m), (q ^ 2) ^ t = (1 - q ^ (2 * 3 ^ m)) / (1 - q ^ 2) := by
    rw [geom_sum_eq (ne_of_lt (pow_lt_one₀ hq0.le hq1 (by decide))), ← pow_mul]
    have h1 : q ^ 2 - 1 ≠ 0 := by have : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide); linarith
    field_simp [h1, h1q2]; ring
  have heven : ∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = 0), fracDualWalkWeight v_min p γ m j =
      aff3ExcursionWEven v_min p γ := by
    have hbij : ∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = 0), fracDualWalkWeight v_min p γ m j =
        ∑ t ∈ Finset.range (3 ^ m), fracDualWalkWeight v_min p γ m (2 * t) := by
      refine Finset.sum_nbij (fun j => j / 2) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ hEq
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hj₁) with ⟨_, hm1⟩
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hj₂) with ⟨_, hm2⟩
        dsimp only at hEq; omega
      · intro t ht; have ht' := Finset.mem_range.mp (Finset.mem_coe.mp ht)
        refine ⟨2 * t, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩), by dsimp only; omega⟩
      · intro j hj; have hm := (Finset.mem_filter.mp hj).2; congr 1; omega
    rw [hbij]; unfold fracDualWalkWeight aff3ExcursionWEven
    have hpull : ∑ t ∈ Finset.range (3 ^ m), C * q ^ (2 * t) / (1 - q ^ (2 * 3 ^ m)) =
        C / (1 - q ^ (2 * 3 ^ m)) * ∑ t ∈ Finset.range (3 ^ m), (q ^ 2) ^ t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by rw [pow_mul]; ring
    change ∑ t ∈ Finset.range (3 ^ m), C * q ^ (2 * t) / (1 - q ^ (2 * 3 ^ m)) = C / (1 - q ^ 2)
    rw [hpull, hgeom]; field_simp [hden_pos.ne', h1q2]
  have hodd : ∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = 1), fracDualWalkWeight v_min p γ m j =
      aff3ExcursionWOdd v_min p γ := by
    have hbij : ∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = 1), fracDualWalkWeight v_min p γ m j =
        ∑ t ∈ Finset.range (3 ^ m), fracDualWalkWeight v_min p γ m (2 * t + 1) := by
      refine Finset.sum_nbij (fun j => j / 2) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ hEq
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hj₁) with ⟨_, hm1⟩
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hj₂) with ⟨_, hm2⟩
        dsimp only at hEq; omega
      · intro t ht; have ht' := Finset.mem_range.mp (Finset.mem_coe.mp ht)
        refine ⟨2 * t + 1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩), by dsimp only; omega⟩
      · intro j hj; have hm := (Finset.mem_filter.mp hj).2; congr 1; omega
    rw [hbij]; unfold fracDualWalkWeight aff3ExcursionWOdd aff3ExcursionWEven
    have hpull : ∑ t ∈ Finset.range (3 ^ m), C * q ^ (2 * t + 1) / (1 - q ^ (2 * 3 ^ m)) =
        C * q / (1 - q ^ (2 * 3 ^ m)) * ∑ t ∈ Finset.range (3 ^ m), (q ^ 2) ^ t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by rw [pow_succ, pow_mul]; ring
    change ∑ t ∈ Finset.range (3 ^ m), C * q ^ (2 * t + 1) / (1 - q ^ (2 * 3 ^ m)) = C / (1 - q ^ 2) * q
    rw [hpull, hgeom]; field_simp [hden_pos.ne', h1q2]
  exact ⟨heven, hodd⟩

private theorem coset_lift_sum_w11 (m : ℕ) (hm : 1 ≤ m) (a0 : ZMod 3)
    (G : ZMod (3 ^ (m + 1)) → ℝ) :
    ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun x => ((x.val : ℕ) : ZMod 3) = a0),
      ∑ ℓ : Fin 3, G ((x.val + ℓ.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
    ∑ x_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => ((x.val : ℕ) : ZMod 3) = a0),
      G x_u := by
  have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  have h3dvd_m : 3 ∣ 3 ^ m := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ']; exact dvd_mul_right 3 _
  rw [← Finset.sum_product']
  refine Finset.sum_nbij (fun p => ((p.1.val + p.2.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) ?_ ?_ ?_ ?_
  · intro ⟨x, ℓ⟩ hmem
    rw [Finset.mem_product, Finset.mem_filter] at hmem
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hlt : x.val + ℓ.val * 3 ^ m < 3 ^ (m + 1) := by
      have hx := x.val_lt; have hℓ := ℓ.isLt; nlinarith
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have heq : ((x.val + ℓ.val * 3 ^ m : ℕ) : ZMod 3) = ((x.val : ℕ) : ZMod 3) := by
      push_cast
      rw [show (3 : ZMod 3) = 0 by decide, zero_pow (by omega : m ≠ 0)]; ring
    rw [heq, hmem.1.2]
  · intro ⟨x₁, ℓ₁⟩ _ ⟨x₂, ℓ₂⟩ _ hEq
    have hlt1 : x₁.val + ℓ₁.val * 3 ^ m < 3 ^ (m + 1) := by
      have hx := x₁.val_lt; have hℓ := ℓ₁.isLt; nlinarith
    have hlt2 : x₂.val + ℓ₂.val * 3 ^ m < 3 ^ (m + 1) := by
      have hx := x₂.val_lt; have hℓ := ℓ₂.isLt; nlinarith
    have hv := congrArg ZMod.val hEq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    have hpos : 0 < 3 ^ m := by positivity
    have hℓ_eq : ℓ₁.val = ℓ₂.val := by
      have h1 : (x₁.val + ℓ₁.val * 3 ^ m) / 3 ^ m = ℓ₁.val := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt x₁.val_lt, zero_add]
      have h2 : (x₂.val + ℓ₂.val * 3 ^ m) / 3 ^ m = ℓ₂.val := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt x₂.val_lt, zero_add]
      rw [← h1, hv, h2]
    have hx_eq : x₁.val = x₂.val := by rw [hℓ_eq] at hv; omega
    exact Prod.ext (ZMod.val_injective _ hx_eq) (Fin.ext hℓ_eq)
  · intro x_u hmem
    rw [Finset.mem_coe, Finset.mem_filter] at hmem
    let x : ZMod (3 ^ m) := ((x_u.val : ℕ) : ZMod (3 ^ m))
    let ℓ : Fin 3 := ⟨x_u.val / 3 ^ m, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h3p]; exact x_u.val_lt)⟩
    refine ⟨(x, ℓ), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      have hxval : x.val = x_u.val % 3 ^ m := by dsimp only [x]; rw [ZMod.val_natCast]
      rw [hxval]
      have hmod : (x_u.val % 3 ^ m) % 3 = x_u.val % 3 := Nat.mod_mod_of_dvd x_u.val h3dvd_m
      have hcast : ((x_u.val % 3 ^ m : ℕ) : ZMod 3) = ((x_u.val : ℕ) : ZMod 3) := by
        apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast, hmod]
      rw [hcast, hmem.2]
    · have hxval : x.val = x_u.val % 3 ^ m := by dsimp only [x]; rw [ZMod.val_natCast]
      dsimp only [ℓ]; rw [hxval]
      have hdm : x_u.val % 3 ^ m + (x_u.val / 3 ^ m) * 3 ^ m = x_u.val := by
        rw [mul_comm]; exact Nat.mod_add_div x_u.val (3 ^ m)
      rw [hdm, ZMod.natCast_zmod_val]
  · intro _ _; rfl

private theorem fracDualWalkAvgOp_inner_coset_w11 (v_min m : ℕ) (hm : 1 ≤ m)
    (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (a b : ZMod 3) (j j' : ℕ) :
    let a' : ZMod 3 := a * (2 : ZMod 3) ^ (j' % 2) * (2 : ZMod 3) ^ (j % 2)
    let c3 : ZMod 3 := a' + (2 : ZMod 3) ^ ((v_min + j') % 2) * b
    ∑ α_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
      ∑ β_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b),
        (let α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
         let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
         if c.val % 3 = 1 then
           φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
         else 0) =
    if c3 = 1 then 3 * ∑ b' : ZMod 3, cosetSumAff3 m φ a' b' else 0 := by
  have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  have h3dvd_m1 : 3 ∣ 3 ^ (m + 1) := by rw [h3p]; exact dvd_mul_right 3 _
  have hlift_coset := coset_lift_sum_w11 m hm
  have hz3_cases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  have hmod3_cast : ∀ (x : ZMod (3 ^ (m + 1))), ((x.val : ℕ) : ZMod 3) = ZMod.castHom h3dvd_m1 (ZMod 3) x := by
    intro x; rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  have hinv2_mod3 : ((inv2ModThreePow (m + 1)).val : ZMod 3) = 2 := by
    have h2i := two_mul_inv2ModThreePow (m + 1)
    have hcast := congrArg (ZMod.castHom h3dvd_m1 (ZMod 3)) h2i
    rw [map_mul, map_ofNat, map_one, ← hmod3_cast] at hcast
    rcases hz3_cases ((inv2ModThreePow (m + 1)).val : ZMod 3) with h0 | h1 | h2
    · rw [h0] at hcast; exact absurd hcast (by decide)
    · rw [h1] at hcast; exact absurd hcast (by decide)
    · exact h2
  dsimp only
  set a' : ZMod 3 := a * (2 : ZMod 3) ^ (j' % 2) * (2 : ZMod 3) ^ (j % 2)
  set c3 : ZMod 3 := a' + (2 : ZMod 3) ^ ((v_min + j') % 2) * b
  have h2pow3 : ∀ k : ℕ, (2 : ZMod 3) ^ k = (2 : ZMod 3) ^ (k % 2) := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k 2]
    rw [pow_add, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, mul_one]
  have hα'_mod3 : ∀ α_u : ZMod (3 ^ (m + 1)), ((α_u.val : ℕ) : ZMod 3) = a →
      (((α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j).val : ℕ) : ZMod 3) = a' := by
    intro α_u hα
    rw [hmod3_cast, map_mul, map_mul, map_pow, map_pow, map_ofNat, ← hmod3_cast, ← hmod3_cast,
      hα, hinv2_mod3, h2pow3 j', h2pow3 j]
  have hc_mod3 : ∀ α_u β_u : ZMod (3 ^ (m + 1)),
      ((α_u.val : ℕ) : ZMod 3) = a → ((β_u.val : ℕ) : ZMod 3) = b →
      (((α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j +
          (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u).val : ℕ) : ZMod 3) = c3 := by
    intro α_u β_u hα hβ
    rw [hmod3_cast, map_add, ← hmod3_cast, hα'_mod3 α_u hα, map_mul, map_pow, map_ofNat,
      ← hmod3_cast, hβ, h2pow3 (v_min + j')]
  by_cases hc1 : c3 = 1
  · simp only [hc1, ↓reduceIte]
    have hβ_bij : ∀ α_u : ZMod (3 ^ (m + 1)), ((α_u.val : ℕ) : ZMod 3) = a →
        ∑ β_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b),
          (let α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
           let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
           if c.val % 3 = 1 then
             φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
           else 0) =
        ∑ β' : ZMod (3 ^ m),
          φ (((α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j).val : ℕ) : ZMod (3 ^ m)) β' := by
      intro α_u hα
      set α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
      have hcond : ∀ β_u : ZMod (3 ^ (m + 1)), ((β_u.val : ℕ) : ZMod 3) = b →
          (α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u).val % 3 = 1 := by
        intro β_u hβ
        have hm3 := hc_mod3 α_u β_u hα hβ
        rw [hc1] at hm3
        have hv := congrArg ZMod.val hm3
        rw [ZMod.val_natCast, show (1 : ZMod 3).val = 1 by decide] at hv
        exact hv
      have hsum_simp :
          ∑ β_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b),
            (let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
             if c.val % 3 = 1 then
               φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
             else 0) =
          ∑ β_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b),
            φ ((α'.val : ℕ) : ZMod (3 ^ m))
              ((((α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u).val / 3 : ℕ) : ZMod (3 ^ m))) := by
        refine Finset.sum_congr rfl fun β_u hβ => ?_
        rw [Finset.mem_filter] at hβ; dsimp only; simp only [hcond β_u hβ.2, ↓reduceIte]
      rw [hsum_simp]
      refine Finset.sum_nbij
        (fun β_u => ((((α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u).val / 3 : ℕ) : ZMod (3 ^ m))))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro β₁ hβ₁ β₂ hβ₂ hEq
        rw [Finset.mem_coe, Finset.mem_filter] at hβ₁ hβ₂
        set c₁ := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β₁
        set c₂ := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β₂
        have h1m : c₁.val % 3 = 1 := hcond β₁ hβ₁.2
        have h2m : c₂.val % 3 = 1 := hcond β₂ hβ₂.2
        have hq1 : c₁.val / 3 < 3 ^ m := Nat.div_lt_of_lt_mul (by rw [← h3p]; exact c₁.val_lt)
        have hq2 : c₂.val / 3 < 3 ^ m := Nat.div_lt_of_lt_mul (by rw [← h3p]; exact c₂.val_lt)
        have hv := congrArg ZMod.val hEq
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] at hv
        have hc_eq : c₁ = c₂ := ZMod.val_injective _ (by omega)
        have hmul_eq : (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β₁ =
            (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β₂ := add_left_cancel hc_eq
        have h2i : (inv2ModThreePow (m + 1)) ^ (v_min + j') * (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') = 1 := by
          rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
        have hres := congrArg ((inv2ModThreePow (m + 1)) ^ (v_min + j') * ·) hmul_eq
        simpa only [← mul_assoc, h2i, one_mul] using hres
      · intro β' _
        set target : ZMod (3 ^ (m + 1)) := ((3 * β'.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))
        set β_u : ZMod (3 ^ (m + 1)) := (inv2ModThreePow (m + 1)) ^ (v_min + j') * (target - α')
        have h2i : (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * (inv2ModThreePow (m + 1)) ^ (v_min + j') = 1 := by
          rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
        have hc_eq : α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u = target := by
          dsimp only [β_u]; rw [← mul_assoc, h2i, one_mul]; ring
        have hβ_mem : ((β_u.val : ℕ) : ZMod 3) = b := by
          have ht3 : ((target.val : ℕ) : ZMod 3) = 1 := by
            dsimp only [target]
            have hlt : 3 * β'.val + 1 < 3 ^ (m + 1) := by have := β'.val_lt; omega
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
            push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring
          have hcast := congrArg (ZMod.castHom h3dvd_m1 (ZMod 3)) hc_eq
          rw [map_add, ← hmod3_cast, hα'_mod3 α_u hα, map_mul, map_pow, map_ofNat,
            ← hmod3_cast, ← hmod3_cast, ht3, h2pow3 (v_min + j')] at hcast
          have hsub : (2 : ZMod 3) ^ ((v_min + j') % 2) * ((β_u.val : ℕ) : ZMod 3) =
              (2 : ZMod 3) ^ ((v_min + j') % 2) * b := by
            have hc1' : a' + (2 : ZMod 3) ^ ((v_min + j') % 2) * b = 1 := hc1
            linear_combination hcast - hc1'
          have hunit := congrArg ((2 : ZMod 3) ^ ((v_min + j') % 2) * ·) hsub
          have hsq : (2 : ZMod 3) ^ ((v_min + j') % 2) * (2 : ZMod 3) ^ ((v_min + j') % 2) = 1 := by
            have : (v_min + j') % 2 = 0 ∨ (v_min + j') % 2 = 1 := by omega
            rcases this with h | h <;> rw [h] <;> decide
          simpa only [← mul_assoc, hsq, one_mul] using hunit
        refine ⟨β_u, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ_mem⟩), ?_⟩
        dsimp only; rw [hc_eq]
        have hlt : 3 * β'.val + 1 < 3 ^ (m + 1) := by have := β'.val_lt; omega
        have htv : target.val = 3 * β'.val + 1 := by
          dsimp only [target]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [htv, show (3 * β'.val + 1) / 3 = β'.val by omega, ZMod.natCast_zmod_val]
    have hα_sum :
        ∑ α_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
          ∑ β' : ZMod (3 ^ m),
            φ (((α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j).val : ℕ) : ZMod (3 ^ m)) β' =
        3 * ∑ b' : ZMod 3, cosetSumAff3 m φ a' b' := by
      have hstep1 :
          ∑ α_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
            ∑ β' : ZMod (3 ^ m),
              φ (((α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j).val : ℕ) : ZMod (3 ^ m)) β' =
          ∑ α' ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a'),
            ∑ β' : ZMod (3 ^ m), φ ((α'.val : ℕ) : ZMod (3 ^ m)) β' := by
        refine Finset.sum_nbij
          (fun α_u => α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j)
          ?_ ?_ ?_ (fun _ _ => rfl)
        · intro α_u hα; rw [Finset.mem_filter] at hα ⊢
          exact ⟨Finset.mem_univ _, hα'_mod3 α_u hα.2⟩
        · intro x₁ _ x₂ _ hEq
          have h2i1 : (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j' = 1 := by
            rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
          have h2i2 : (inv2ModThreePow (m + 1)) ^ j * (2 : ZMod (3 ^ (m + 1))) ^ j = 1 := by
            rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
          have hres := congrArg (· * (2 : ZMod (3 ^ (m + 1))) ^ j * (inv2ModThreePow (m + 1)) ^ j') hEq
          have hsimp : ∀ x : ZMod (3 ^ (m + 1)),
              x * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j *
                (2 : ZMod (3 ^ (m + 1))) ^ j * (inv2ModThreePow (m + 1)) ^ j' = x := by
            intro x
            calc x * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j *
                  (2 : ZMod (3 ^ (m + 1))) ^ j * (inv2ModThreePow (m + 1)) ^ j'
                = x * ((2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j') *
                    ((inv2ModThreePow (m + 1)) ^ j * (2 : ZMod (3 ^ (m + 1))) ^ j) := by ring
              _ = x := by rw [h2i1, h2i2, mul_one, mul_one]
          simpa only [hsimp] using hres
        · intro α' hα'; rw [Finset.mem_coe, Finset.mem_filter] at hα'
          set α_u := α' * (2 : ZMod (3 ^ (m + 1))) ^ j * (inv2ModThreePow (m + 1)) ^ j'
          have h2i1 : (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j' = 1 := by
            rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
          have h2i2 : (inv2ModThreePow (m + 1)) ^ j * (2 : ZMod (3 ^ (m + 1))) ^ j = 1 := by
            rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
          have himg : α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j = α' := by
            dsimp only [α_u]
            calc α' * (2 : ZMod (3 ^ (m + 1))) ^ j * (inv2ModThreePow (m + 1)) ^ j' *
                  (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
                = α' * ((2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j') *
                    ((inv2ModThreePow (m + 1)) ^ j * (2 : ZMod (3 ^ (m + 1))) ^ j) := by ring
              _ = α' := by rw [h2i1, h2i2, mul_one, mul_one]
          have hαu_mod : ((α_u.val : ℕ) : ZMod 3) = a := by
            dsimp only [α_u]
            rw [hmod3_cast, map_mul, map_mul, map_pow, map_pow, map_ofNat, ← hmod3_cast,
              ← hmod3_cast, hα'.2, hinv2_mod3, h2pow3 j, h2pow3 j']
            dsimp only [a']
            have hsq : ∀ t : ℕ, (2 : ZMod 3) ^ (t % 2) * (2 : ZMod 3) ^ (t % 2) = 1 := by
              intro t; have : t % 2 = 0 ∨ t % 2 = 1 := by omega
              rcases this with h | h <;> rw [h] <;> decide
            calc a * (2 : ZMod 3) ^ (j' % 2) * (2 : ZMod 3) ^ (j % 2) *
                  (2 : ZMod 3) ^ (j % 2) * (2 : ZMod 3) ^ (j' % 2)
                = a * ((2 : ZMod 3) ^ (j' % 2) * (2 : ZMod 3) ^ (j' % 2)) *
                    ((2 : ZMod 3) ^ (j % 2) * (2 : ZMod 3) ^ (j % 2)) := by ring
              _ = a := by rw [hsq j', hsq j, mul_one, mul_one]
          exact ⟨α_u, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαu_mod⟩), himg⟩
      rw [hstep1, ← hlift_coset a']
      have hproj : ∀ (x : ZMod (3 ^ m)) (ℓ : Fin 3),
          (((((x.val + ℓ.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))).val : ℕ)) : ZMod (3 ^ m)) = x := by
        intro x ℓ
        have hlt : x.val + ℓ.val * 3 ^ m < 3 ^ (m + 1) := by
          have hx := x.val_lt; have hℓ := ℓ.isLt; nlinarith
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_mul,
          ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
      simp only [hproj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, ← Finset.mul_sum]
      congr 1
      have hpart : ∀ x : ZMod (3 ^ m),
          ∑ β' : ZMod (3 ^ m), φ x β' =
            ∑ b' : ZMod 3,
              ∑ β' ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b'),
                φ x β' := by
        intro x
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun β : ZMod (3 ^ m) => ((β.val : ℕ) : ZMod 3))
          (fun _ _ => Finset.mem_univ _)]
      simp_rw [hpart]
      rw [Finset.sum_comm]
      rfl
    calc _ = ∑ α_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
              ∑ β' : ZMod (3 ^ m),
                φ (((α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j).val : ℕ) : ZMod (3 ^ m)) β' := by
            refine Finset.sum_congr rfl fun α_u hα => hβ_bij α_u (Finset.mem_filter.mp hα).2
      _ = 3 * ∑ b' : ZMod 3, cosetSumAff3 m φ a' b' := hα_sum
  · simp only [hc1, ↓reduceIte]
    refine Finset.sum_eq_zero fun α_u hα => Finset.sum_eq_zero fun β_u hβ => ?_
    rw [Finset.mem_filter] at hα hβ
    have hne : (α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j +
        (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u).val % 3 ≠ 1 := by
      intro h1
      apply hc1
      rw [← hc_mod3 α_u β_u hα.2 hβ.2]
      apply ZMod.val_injective; rw [ZMod.val_natCast, h1]; rfl
    simp only [hne, ↓reduceIte]

private theorem coset_lift_sum2_w11 (m : ℕ) (hm : 1 ≤ m) (a b : ZMod 3)
    (G : ZMod (3 ^ (m + 1)) → ZMod (3 ^ (m + 1)) → ℝ) :
    ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
      ∑ β ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b),
        ∑ ℓ₁ : Fin 3, ∑ ℓ₂ : Fin 3,
          G ((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
            ((β.val + ℓ₂.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
    ∑ α_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
      ∑ β_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b),
        G α_u β_u := by
  have hlift := coset_lift_sum_w11 m hm
  calc _ = ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
            ∑ ℓ₁ : Fin 3,
              ∑ β ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b),
                ∑ ℓ₂ : Fin 3,
                  G ((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
                    ((β.val + ℓ₂.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) :=
          Finset.sum_congr rfl fun α _ => Finset.sum_comm
    _ = ∑ α_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
          ∑ β ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b),
            ∑ ℓ₂ : Fin 3, G α_u ((β.val + ℓ₂.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) :=
          hlift a (fun α_u => ∑ β ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b),
            ∑ ℓ₂ : Fin 3, G α_u ((β.val + ℓ₂.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))
    _ = _ := Finset.sum_congr rfl fun α_u _ => hlift b (fun β_u => G α_u β_u)

private theorem fracDualWalkAvgOp_coset_master_w11 (v_min m : ℕ) (hm : 1 ≤ m) {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hγ0 : 0 ≤ γ) (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ)
    (a b : ZMod 3) :
    cosetSumAff3 m (fracDualWalkAvgOp v_min p γ m φ) a b =
      ∑ rj ∈ ({0, 1} : Finset ℕ), ∑ rj' ∈ ({0, 1} : Finset ℕ),
        let a' : ZMod 3 := a * (2 : ZMod 3) ^ rj' * (2 : ZMod 3) ^ rj
        let c3 : ZMod 3 := a' + (2 : ZMod 3) ^ ((v_min + rj') % 2) * b
        if c3 = 1 then
          (if rj = 0 then aff3ExcursionP0 p else aff3ExcursionP1 p) *
          (if rj' = 0 then aff3ExcursionWEven v_min p γ else aff3ExcursionWOdd v_min p γ) *
          ∑ b' : ZMod 3, cosetSumAff3 m φ a' b'
        else 0 := by
  have hinner_coset := fracDualWalkAvgOp_inner_coset_w11 v_min m hm φ a b
  -- Abstract inner summand K so Finset.sum_comm & coset_lift_sum2_w11 unify in O(1) heartbeats!
  let K : ZMod (3 ^ (m + 1)) → ZMod (3 ^ (m + 1)) → ℕ → ℕ → ℝ := fun α_u β_u j j' =>
    let α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
    let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
    if c.val % 3 = 1 then
      φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
    else 0
  let W : ℕ → ℕ → ℝ := fun j j' => dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j'
  have h1 : cosetSumAff3 m (fracDualWalkAvgOp v_min p γ m φ) a b =
      (1 / 3 : ℝ) *
        ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
          W j j' *
            ∑ α_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
              ∑ β_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b),
                K α_u β_u j j' := by
    have hpt_avg : ∀ α β : ZMod (3 ^ m),
        fracDualWalkAvgOp v_min p γ m φ α β =
          (1 / 3 : ℝ) * ∑ ℓ₁ : Fin 3, ∑ ℓ₂ : Fin 3,
            ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
              W j j' *
                K ((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
                  ((β.val + ℓ₂.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) j j' := by
      intro α β
      unfold fracDualWalkAvgOp fracDualWalkLiftOp
      have h3pull : ∀ (α_u β_u : ZMod (3 ^ (m + 1))),
          3 * ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
            (let α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
             let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
             if c.val % 3 = 1 then
               dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j' *
                 φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
             else 0) =
          3 * ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m), W j j' * K α_u β_u j j' := by
        intro α_u β_u; congr 1
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        dsimp only [W, K]; split_ifs <;> ring
      simp_rw [h3pull, ← Finset.mul_sum]
      ring
    have hrewrite : cosetSumAff3 m (fracDualWalkAvgOp v_min p γ m φ) a b =
        (1 / 3 : ℝ) *
          ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
            ∑ β ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b),
              ∑ ℓ₁ : Fin 3, ∑ ℓ₂ : Fin 3,
                ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
                  W j j' *
                    K ((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
                      ((β.val + ℓ₂.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) j j' := by
      unfold cosetSumAff3
      simp_rw [hpt_avg, ← Finset.mul_sum]
    rw [hrewrite]; congr 1
    have hlift2 := coset_lift_sum2_w11 m hm a b
      (fun α_u β_u => ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m), W j j' * K α_u β_u j j')
    rw [hlift2]
    have hsw_ab :
        ∑ α_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
          ∑ β_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b),
            ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m), W j j' * K α_u β_u j j' =
        ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
          ∑ α_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
            ∑ β_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b),
              W j j' * K α_u β_u j j' := by
      trans ∑ α_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
          ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
            ∑ β_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b),
              W j j' * K α_u β_u j j'
      · refine Finset.sum_congr rfl fun α_u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hsw_ab]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α_u _ => (Finset.mul_sum _ _ _).symm
  rw [h1]
  have hinner_K : ∀ j j',
      ∑ α_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
        ∑ β_u ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b),
          K α_u β_u j j' =
      if a * (2 : ZMod 3) ^ (j' % 2) * (2 : ZMod 3) ^ (j % 2) + (2 : ZMod 3) ^ ((v_min + j') % 2) * b = 1 then
        3 * ∑ b' : ZMod 3, cosetSumAff3 m φ (a * (2 : ZMod 3) ^ (j' % 2) * (2 : ZMod 3) ^ (j % 2)) b'
      else 0 := hinner_coset
  simp_rw [hinner_K]
  have hsplit_par : ∀ (g : ℕ → ℝ),
      ∑ j ∈ Finset.range (2 * 3 ^ m), g j =
        ∑ rj ∈ ({0, 1} : Finset ℕ),
          ∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = rj), g j := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => j % 2) (s := Finset.range (2 * 3 ^ m))
      (t := ({0, 1} : Finset ℕ)) (fun j _ => by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
  rw [hsplit_par]
  simp_rw [hsplit_par]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun rj hrj => ?_
  have hsw : ∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = rj),
      ∑ rj' ∈ ({0, 1} : Finset ℕ),
        ∑ j' ∈ (Finset.range (2 * 3 ^ m)).filter (fun j' => j' % 2 = rj'),
          W j j' *
            (if a * (2 : ZMod 3) ^ (j' % 2) * (2 : ZMod 3) ^ (j % 2) +
                  (2 : ZMod 3) ^ ((v_min + j') % 2) * b = 1 then
                3 * ∑ b' : ZMod 3, cosetSumAff3 m φ
                  (a * (2 : ZMod 3) ^ (j' % 2) * (2 : ZMod 3) ^ (j % 2)) b'
              else 0) =
      ∑ rj' ∈ ({0, 1} : Finset ℕ),
        ∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = rj),
          ∑ j' ∈ (Finset.range (2 * 3 ^ m)).filter (fun j' => j' % 2 = rj'),
            W j j' *
              (if a * (2 : ZMod 3) ^ rj' * (2 : ZMod 3) ^ rj +
                    (2 : ZMod 3) ^ ((v_min + rj') % 2) * b = 1 then
                  3 * ∑ b' : ZMod 3, cosetSumAff3 m φ
                    (a * (2 : ZMod 3) ^ rj' * (2 : ZMod 3) ^ rj) b'
                else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun rj' _ =>
      Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun j' hj' => ?_
    rw [Finset.mem_filter] at hj hj'
    have hmod_add : (v_min + j') % 2 = (v_min + rj') % 2 := by omega
    rw [hj.2, hj'.2, hmod_add]
  rw [hsw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rj' hrj' => ?_
  set val : ℝ :=
    if a * (2 : ZMod 3) ^ rj' * (2 : ZMod 3) ^ rj +
        (2 : ZMod 3) ^ ((v_min + rj') % 2) * b = 1 then
      ∑ b' : ZMod 3, cosetSumAff3 m φ (a * (2 : ZMod 3) ^ rj' * (2 : ZMod 3) ^ rj) b'
    else 0
  have hfactor :
      ∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = rj),
        ∑ j' ∈ (Finset.range (2 * 3 ^ m)).filter (fun j' => j' % 2 = rj'),
          W j j' *
            (if a * (2 : ZMod 3) ^ rj' * (2 : ZMod 3) ^ rj +
                  (2 : ZMod 3) ^ ((v_min + rj') % 2) * b = 1 then
                3 * ∑ b' : ZMod 3, cosetSumAff3 m φ
                  (a * (2 : ZMod 3) ^ rj' * (2 : ZMod 3) ^ rj) b'
              else 0) =
      3 * val *
        (∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = rj), dualWalkWeight p m j) *
        (∑ j' ∈ (Finset.range (2 * 3 ^ m)).filter (fun j' => j' % 2 = rj'),
          fracDualWalkWeight v_min p γ m j') := by
    symm
    calc 3 * val * (∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = rj), dualWalkWeight p m j) *
            (∑ j' ∈ (Finset.range (2 * 3 ^ m)).filter (fun j' => j' % 2 = rj'), fracDualWalkWeight v_min p γ m j')
        = (∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = rj), 3 * val * dualWalkWeight p m j) *
            (∑ j' ∈ (Finset.range (2 * 3 ^ m)).filter (fun j' => j' % 2 = rj'), fracDualWalkWeight v_min p γ m j') := by
            congr 1; exact Finset.mul_sum _ _ _
      _ = ∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = rj),
            (3 * val * dualWalkWeight p m j) *
              (∑ j' ∈ (Finset.range (2 * 3 ^ m)).filter (fun j' => j' % 2 = rj'), fracDualWalkWeight v_min p γ m j') :=
            Finset.sum_mul _ _ _
      _ = ∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = rj),
            ∑ j' ∈ (Finset.range (2 * 3 ^ m)).filter (fun j' => j' % 2 = rj'),
              (3 * val * dualWalkWeight p m j) * fracDualWalkWeight v_min p γ m j' :=
            Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by
            dsimp only [W, val]; split_ifs <;> ring
  rw [hfactor]
  have hP := dualWalkWeight_parity_sum_w11 hp0 hp1 m
  have hW := fracDualWalkWeight_parity_sum_w11 v_min m hp0 hp1 hγ0
  have hP_eq : ∑ j ∈ (Finset.range (2 * 3 ^ m)).filter (fun j => j % 2 = rj), dualWalkWeight p m j =
      if rj = 0 then aff3ExcursionP0 p else aff3ExcursionP1 p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrj
    rcases hrj with rfl | rfl
    · simpa using hP.1
    · simpa using hP.2
  have hW_eq : ∑ j' ∈ (Finset.range (2 * 3 ^ m)).filter (fun j' => j' % 2 = rj'),
        fracDualWalkWeight v_min p γ m j' =
      if rj' = 0 then aff3ExcursionWEven v_min p γ else aff3ExcursionWOdd v_min p γ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrj'
    rcases hrj' with rfl | rfl
    · simpa using hW.1
    · simpa using hW.2
  rw [hP_eq, hW_eq]; dsimp only [val]; split_ifs <;> ring

/-- **EXACT ALL-`m ≥ 1` COSET-LUMPING INTERTWINING THEOREM (`[JL1C]` + `[JM1A]`, ALL `m ≥ 1`, `v_min`, `p ∈ (0, 1)`, `γ ≥ 0`)**:
Projecting the level-`m` fractional dual-walk transfer operator `M_m(γ)` onto its `6` mod-`3` coset sums
`π_* = cosetSumAff3 m` collapses it **EXACTLY** onto the `m`-independent `6 × 6` quotient operator `M_1(γ)`:
1. `π_* (M_m(γ) φ) (1, 0) = w_11 · ∑_{b'} (π_* φ)(1, b')`,
2. `π_* (M_m(γ) φ) (2, 0) = w_21 · ∑_{b'} (π_* φ)(1, b')`,
3. For ALL `a ≠ 0` and `b ≠ 0` in `ZMod 3`:
   `π_* (M_m(γ) φ) (a, b) = u_B(a, b) · ∑_{b'} (π_* φ)(2, b')`! -/
theorem fracDualWalkAvgOp_coset_lumping_all_m (v_min m : ℕ) (hm : 1 ≤ m) {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hγ0 : 0 ≤ γ) (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) :
    (cosetSumAff3 m (fracDualWalkAvgOp v_min p γ m φ) 1 0 =
      aff3ExcursionW11 v_min p γ * ∑ b' : ZMod 3, cosetSumAff3 m φ 1 b') ∧
    (cosetSumAff3 m (fracDualWalkAvgOp v_min p γ m φ) 2 0 =
      aff3ExcursionW21 v_min p γ * ∑ b' : ZMod 3, cosetSumAff3 m φ 1 b') ∧
    (∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 →
      cosetSumAff3 m (fracDualWalkAvgOp v_min p γ m φ) a b =
        aff3ExcursionRowVec v_min p γ a b * ∑ b' : ZMod 3, cosetSumAff3 m φ 2 b') := by
  have hcoset_master := fracDualWalkAvgOp_coset_master_w11 v_min m hm hp0 hp1 hγ0 φ
  have hsum01 : ∀ f : ℕ → ℝ, ∑ r ∈ ({0, 1} : Finset ℕ), f r = f 0 + f 1 := fun f => by
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoset_master 1 0]; simp only [hsum01]
    have h10 : (1 : ZMod 3) * 2 ^ 0 * 2 ^ 0 + 2 ^ ((v_min + 0) % 2) * 0 = 1 := by ring
    have h11 : (1 : ZMod 3) * 2 ^ 1 * 2 ^ 0 + 2 ^ ((v_min + 1) % 2) * 0 ≠ 1 := by
      simp only [mul_zero, add_zero]; decide
    have h12 : (1 : ZMod 3) * 2 ^ 0 * 2 ^ 1 + 2 ^ ((v_min + 0) % 2) * 0 ≠ 1 := by
      simp only [mul_zero, add_zero]; decide
    have h13 : (1 : ZMod 3) * 2 ^ 1 * 2 ^ 1 + 2 ^ ((v_min + 1) % 2) * 0 = 1 := by
      simp only [mul_zero, add_zero]; decide
    simp only [h10, h11, h12, h13, ↓reduceIte]
    simp only [show (1 : ZMod 3) * 2 ^ 0 * 2 ^ 0 = 1 by decide,
      show (1 : ZMod 3) * 2 ^ 1 * 2 ^ 1 = 1 by decide, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    unfold aff3ExcursionW11; ring
  · rw [hcoset_master 2 0]; simp only [hsum01]
    have h20 : (2 : ZMod 3) * 2 ^ 0 * 2 ^ 0 + 2 ^ ((v_min + 0) % 2) * 0 ≠ 1 := by
      simp only [mul_zero, add_zero]; decide
    have h21 : (2 : ZMod 3) * 2 ^ 1 * 2 ^ 0 + 2 ^ ((v_min + 1) % 2) * 0 = 1 := by
      simp only [mul_zero, add_zero]; decide
    have h22 : (2 : ZMod 3) * 2 ^ 0 * 2 ^ 1 + 2 ^ ((v_min + 0) % 2) * 0 = 1 := by
      simp only [mul_zero, add_zero]; decide
    have h23 : (2 : ZMod 3) * 2 ^ 1 * 2 ^ 1 + 2 ^ ((v_min + 1) % 2) * 0 ≠ 1 := by
      simp only [mul_zero, add_zero]; decide
    simp only [h20, h21, h22, h23, ↓reduceIte]
    simp only [show (2 : ZMod 3) * 2 ^ 1 * 2 ^ 0 = 1 by decide,
      show (2 : ZMod 3) * 2 ^ 0 * 2 ^ 1 = 1 by decide, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    unfold aff3ExcursionW21; ring
  · intro a b ha hb
    have hz3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    rw [hcoset_master a b]; simp only [hsum01]
    rcases Nat.even_or_odd v_min with hev | hodd
    · have hv0 : (v_min + 0) % 2 = 0 := by rcases hev with ⟨k, rfl⟩; omega
      have hv1 : (v_min + 1) % 2 = 1 := by rcases hev with ⟨k, rfl⟩; omega
      rw [hv0, hv1]; unfold aff3ExcursionRowVec; simp only [hev, ↓reduceIte]
      rcases hz3 a with rfl | rfl | rfl <;> rcases hz3 b with rfl | rfl | rfl
      · exact absurd rfl ha
      · exact absurd rfl ha
      · exact absurd rfl ha
      · exact absurd rfl hb
      · rw [show (1 : ZMod 3) * 2 ^ 0 * 2 ^ 0 + 2 ^ 0 * 1 = 2 by decide,
            show (1 : ZMod 3) * 2 ^ 1 * 2 ^ 0 + 2 ^ 1 * 1 = 1 by decide,
            show (1 : ZMod 3) * 2 ^ 0 * 2 ^ 1 + 2 ^ 0 * 1 = 0 by decide,
            show (1 : ZMod 3) * 2 ^ 1 * 2 ^ 1 + 2 ^ 1 * 1 = 0 by decide,
            show (1 : ZMod 3) * 2 ^ 1 * 2 ^ 0 = 2 by decide]
        simp only [show (0 : ZMod 3) ≠ 1 by decide, show (2 : ZMod 3) ≠ 1 by decide,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, and_self]; ring
      · rw [show (1 : ZMod 3) * 2 ^ 0 * 2 ^ 0 + 2 ^ 0 * 2 = 0 by decide,
            show (1 : ZMod 3) * 2 ^ 1 * 2 ^ 0 + 2 ^ 1 * 2 = 0 by decide,
            show (1 : ZMod 3) * 2 ^ 0 * 2 ^ 1 + 2 ^ 0 * 2 = 1 by decide,
            show (1 : ZMod 3) * 2 ^ 1 * 2 ^ 1 + 2 ^ 1 * 2 = 2 by decide,
            show (1 : ZMod 3) * 2 ^ 0 * 2 ^ 1 = 2 by decide]
        simp only [show (0 : ZMod 3) ≠ 1 by decide, show (2 : ZMod 3) ≠ 1 by decide,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, and_self, and_false]; ring
      · exact absurd rfl hb
      · rw [show (2 : ZMod 3) * 2 ^ 0 * 2 ^ 0 + 2 ^ 0 * 1 = 0 by decide,
            show (2 : ZMod 3) * 2 ^ 1 * 2 ^ 0 + 2 ^ 1 * 1 = 0 by decide,
            show (2 : ZMod 3) * 2 ^ 0 * 2 ^ 1 + 2 ^ 0 * 1 = 2 by decide,
            show (2 : ZMod 3) * 2 ^ 1 * 2 ^ 1 + 2 ^ 1 * 1 = 1 by decide,
            show (2 : ZMod 3) * 2 ^ 1 * 2 ^ 1 = 2 by decide]
        simp only [show (0 : ZMod 3) ≠ 1 by decide, show (2 : ZMod 3) ≠ 1 by decide,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, and_self, false_and]; ring
      · rw [show (2 : ZMod 3) * 2 ^ 0 * 2 ^ 0 + 2 ^ 0 * 2 = 1 by decide,
            show (2 : ZMod 3) * 2 ^ 1 * 2 ^ 0 + 2 ^ 1 * 2 = 2 by decide,
            show (2 : ZMod 3) * 2 ^ 0 * 2 ^ 1 + 2 ^ 0 * 2 = 0 by decide,
            show (2 : ZMod 3) * 2 ^ 1 * 2 ^ 1 + 2 ^ 1 * 2 = 0 by decide,
            show (2 : ZMod 3) * 2 ^ 0 * 2 ^ 0 = 2 by decide]
        simp only [show (0 : ZMod 3) ≠ 1 by decide, show (2 : ZMod 3) ≠ 1 by decide,
          ↓reduceIte, and_self, and_false, false_and]; ring
    · have hnev : ¬ Even v_min := Nat.not_even_iff_odd.mpr hodd
      have hv0 : (v_min + 0) % 2 = 1 := by rcases hodd with ⟨k, rfl⟩; omega
      have hv1 : (v_min + 1) % 2 = 0 := by rcases hodd with ⟨k, rfl⟩; omega
      rw [hv0, hv1]; unfold aff3ExcursionRowVec; simp only [hnev, ↓reduceIte]
      rcases hz3 a with rfl | rfl | rfl <;> rcases hz3 b with rfl | rfl | rfl
      · exact absurd rfl ha
      · exact absurd rfl ha
      · exact absurd rfl ha
      · exact absurd rfl hb
      · rw [show (1 : ZMod 3) * 2 ^ 0 * 2 ^ 0 + 2 ^ 1 * 1 = 0 by decide,
            show (1 : ZMod 3) * 2 ^ 1 * 2 ^ 0 + 2 ^ 0 * 1 = 0 by decide,
            show (1 : ZMod 3) * 2 ^ 0 * 2 ^ 1 + 2 ^ 1 * 1 = 1 by decide,
            show (1 : ZMod 3) * 2 ^ 1 * 2 ^ 1 + 2 ^ 0 * 1 = 2 by decide,
            show (1 : ZMod 3) * 2 ^ 0 * 2 ^ 1 = 2 by decide]
        simp only [show (0 : ZMod 3) ≠ 1 by decide, show (2 : ZMod 3) ≠ 1 by decide,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, and_self]; ring
      · rw [show (1 : ZMod 3) * 2 ^ 0 * 2 ^ 0 + 2 ^ 1 * 2 = 2 by decide,
            show (1 : ZMod 3) * 2 ^ 1 * 2 ^ 0 + 2 ^ 0 * 2 = 1 by decide,
            show (1 : ZMod 3) * 2 ^ 0 * 2 ^ 1 + 2 ^ 1 * 2 = 0 by decide,
            show (1 : ZMod 3) * 2 ^ 1 * 2 ^ 1 + 2 ^ 0 * 2 = 0 by decide,
            show (1 : ZMod 3) * 2 ^ 1 * 2 ^ 0 = 2 by decide]
        simp only [show (0 : ZMod 3) ≠ 1 by decide, show (2 : ZMod 3) ≠ 1 by decide,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, and_self, and_false]; ring
      · exact absurd rfl hb
      · rw [show (2 : ZMod 3) * 2 ^ 0 * 2 ^ 0 + 2 ^ 1 * 1 = 1 by decide,
            show (2 : ZMod 3) * 2 ^ 1 * 2 ^ 0 + 2 ^ 0 * 1 = 2 by decide,
            show (2 : ZMod 3) * 2 ^ 0 * 2 ^ 1 + 2 ^ 1 * 1 = 0 by decide,
            show (2 : ZMod 3) * 2 ^ 1 * 2 ^ 1 + 2 ^ 0 * 1 = 0 by decide,
            show (2 : ZMod 3) * 2 ^ 0 * 2 ^ 0 = 2 by decide]
        simp only [show (0 : ZMod 3) ≠ 1 by decide, show (2 : ZMod 3) ≠ 1 by decide,
          ↓reduceIte, and_self, false_and]; ring
      · rw [show (2 : ZMod 3) * 2 ^ 0 * 2 ^ 0 + 2 ^ 1 * 2 = 0 by decide,
            show (2 : ZMod 3) * 2 ^ 1 * 2 ^ 0 + 2 ^ 0 * 2 = 0 by decide,
            show (2 : ZMod 3) * 2 ^ 0 * 2 ^ 1 + 2 ^ 1 * 2 = 2 by decide,
            show (2 : ZMod 3) * 2 ^ 1 * 2 ^ 1 + 2 ^ 0 * 2 = 1 by decide,
            show (2 : ZMod 3) * 2 ^ 1 * 2 ^ 1 = 2 by decide]
        simp only [show (0 : ZMod 3) ≠ 1 by decide, show (2 : ZMod 3) ≠ 1 by decide,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, and_self, and_false, false_and]; ring

private theorem aff3Excursion_pos_and_identities_w11 (v_min : ℕ) {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hγ0 : 0 ≤ γ) :
    0 < aff3ExcursionP0 p ∧ 0 < aff3ExcursionP1 p ∧
    0 < aff3ExcursionWEven v_min p γ ∧ 0 < aff3ExcursionWOdd v_min p γ ∧
    0 < aff3ExcursionW11 v_min p γ ∧ 0 < aff3ExcursionW21 v_min p γ ∧
    aff3ExcursionW11 v_min p γ + aff3ExcursionW21 v_min p γ = fracMomentPhi v_min p γ ∧
    aff3ExcursionRowVec v_min p γ 1 1 + aff3ExcursionRowVec v_min p γ 1 2 = aff3ExcursionW21 v_min p γ ∧
    aff3ExcursionRowVec v_min p γ 2 1 + aff3ExcursionRowVec v_min p γ 2 2 = aff3ExcursionW11 v_min p γ := by
  have h2mp : 0 < 2 - p := by linarith
  have hP0 : 0 < aff3ExcursionP0 p := by unfold aff3ExcursionP0; positivity
  have hP1 : 0 < aff3ExcursionP1 p := by
    unfold aff3ExcursionP1
    exact div_pos (by linarith) h2mp
  set q : ℝ := (1 - p) * (2 : ℝ) ^ (-γ)
  have h2neg_pos : 0 < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2neg_le1 : (2 : ℝ) ^ (-γ) ≤ 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hγ0)
  have hq0 : 0 < q := mul_pos (by linarith) h2neg_pos
  have hq1 : q < 1 := by
    calc q = (1 - p) * (2 : ℝ) ^ (-γ) := rfl
      _ ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left h2neg_le1 (by linarith)
      _ < 1 := by linarith
  have h1q2 : 0 < 1 - q ^ 2 := by have : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide); linarith
  have hWe : 0 < aff3ExcursionWEven v_min p γ := by
    unfold aff3ExcursionWEven
    have h3 : 0 < (3 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < (2 : ℝ) ^ (-γ * (v_min : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hWo : 0 < aff3ExcursionWOdd v_min p γ := mul_pos hWe hq0
  have hw11 : 0 < aff3ExcursionW11 v_min p γ := by unfold aff3ExcursionW11; positivity
  have hw21 : 0 < aff3ExcursionW21 v_min p γ := by unfold aff3ExcursionW21; positivity
  have hsum : aff3ExcursionW11 v_min p γ + aff3ExcursionW21 v_min p γ = fracMomentPhi v_min p γ := by
    unfold aff3ExcursionW11 aff3ExcursionW21 aff3ExcursionP0 aff3ExcursionP1
      aff3ExcursionWOdd aff3ExcursionWEven fracMomentPhi
    have h1mq : 1 - q ≠ 0 := by linarith
    have h1pq : 1 + q ≠ 0 := by linarith
    have hfac : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
    change ((3 : ℝ) ^ γ * p * (2 : ℝ) ^ (-γ * (v_min : ℝ)) / (1 - q ^ 2)) * (1 / (2 - p)) +
        ((3 : ℝ) ^ γ * p * (2 : ℝ) ^ (-γ * (v_min : ℝ)) / (1 - q ^ 2) * q) * ((1 - p) / (2 - p)) +
        (((3 : ℝ) ^ γ * p * (2 : ℝ) ^ (-γ * (v_min : ℝ)) / (1 - q ^ 2)) * ((1 - p) / (2 - p)) +
          ((3 : ℝ) ^ γ * p * (2 : ℝ) ^ (-γ * (v_min : ℝ)) / (1 - q ^ 2) * q) * (1 / (2 - p))) =
      (3 : ℝ) ^ γ * p * (2 : ℝ) ^ (-γ * (v_min : ℝ)) / (1 - q)
    rw [hfac]; field_simp [h1mq, h1pq, h2mp.ne']; ring
  have hu1 : aff3ExcursionRowVec v_min p γ 1 1 + aff3ExcursionRowVec v_min p γ 1 2 =
      aff3ExcursionW21 v_min p γ := by
    unfold aff3ExcursionRowVec aff3ExcursionW21
    simp only [show (2 : ZMod 3) ≠ 1 by decide, and_self, and_false, ↓reduceIte]
    by_cases hev : Even v_min
    · simp only [hev, ↓reduceIte]; ring
    · simp only [hev, ↓reduceIte]
  have hu2 : aff3ExcursionRowVec v_min p γ 2 1 + aff3ExcursionRowVec v_min p γ 2 2 =
      aff3ExcursionW11 v_min p γ := by
    unfold aff3ExcursionRowVec aff3ExcursionW11
    simp only [show (2 : ZMod 3) ≠ 1 by decide, and_self, and_false, false_and, ↓reduceIte]
    by_cases hev : Even v_min
    · simp only [hev, ↓reduceIte]; ring
    · simp only [hev, ↓reduceIte]
  exact ⟨hP0, hP1, hWe, hWo, hw11, hw21, hsum, hu1, hu2⟩

private theorem cosetSumAff3_masks_w11 (m : ℕ) (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (a b : ZMod 3) :
    (cosetSumAff3 m (wellMask m φ) a b = if b = 0 then cosetSumAff3 m φ a 0 else 0) ∧
    (cosetSumAff3 m (boundaryMask m φ) a b = if b ≠ 0 then cosetSumAff3 m φ a b else 0) := by
  have hmod3_zero : ∀ β : ZMod (3 ^ m), ((β.val : ℕ) : ZMod 3) = 0 ↔ β.val % 3 = 0 := by
    intro β; constructor
    · intro h; have hv := congrArg ZMod.val h; rw [ZMod.val_natCast] at hv; simpa using hv
    · intro h; apply ZMod.val_injective; rw [ZMod.val_natCast, h]; rfl
  refine ⟨?_, ?_⟩
  · unfold cosetSumAff3 wellMask
    by_cases hb : b = 0
    · subst hb; simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β hβ => ?_
      rw [Finset.mem_filter] at hβ; simp only [(hmod3_zero β).mp hβ.2, ↓reduceIte]
    · simp only [hb, ↓reduceIte]
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β hβ => ?_
      rw [Finset.mem_filter] at hβ
      have hne : β.val % 3 ≠ 0 := fun h0 => hb (hβ.2.symm.trans ((hmod3_zero β).mpr h0))
      simp only [hne, ↓reduceIte]
  · unfold cosetSumAff3 boundaryMask
    by_cases hb : b = 0
    · subst hb
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β hβ => ?_
      rw [Finset.mem_filter] at hβ
      simp only [(hmod3_zero β).mp hβ.2, not_true_eq_false, ↓reduceIte]
    · simp only [hb, ne_eq, not_false_eq_true, ↓reduceIte]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β hβ => ?_
      rw [Finset.mem_filter] at hβ
      have hne : β.val % 3 ≠ 0 := fun h0 => hb (hβ.2.symm.trans ((hmod3_zero β).mpr h0))
      simp only [hne, not_false_eq_true, ↓reduceIte]

private theorem fracDualWalkAvgOp_abs_le_w11 (v_min m : ℕ) {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hγ0 : 0 ≤ γ) (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ)
    (α β : ZMod (3 ^ m)) :
    |fracDualWalkAvgOp v_min p γ m φ α β| ≤
      fracDualWalkAvgOp v_min p γ m (fun x y => |φ x y|) α β := by
  have hw_pos := (exact_dual_affine_walk_recursion hp0 hp1).2.2.2.1 m |>.1
  have hW_pos : ∀ j' : ℕ, 0 ≤ fracDualWalkWeight v_min p γ m j' := by
    intro j'; unfold fracDualWalkWeight
    have h2neg_pos : 0 < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
    have h2neg_le1 : (2 : ℝ) ^ (-γ) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hγ0)
    have hq0 : 0 < (1 - p) * (2 : ℝ) ^ (-γ) := mul_pos (by linarith) h2neg_pos
    have hq1 : (1 - p) * (2 : ℝ) ^ (-γ) < 1 := by
      calc (1 - p) * (2 : ℝ) ^ (-γ) ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left h2neg_le1 (by linarith)
        _ < 1 := by linarith
    have hden : 0 < 1 - ((1 - p) * (2 : ℝ) ^ (-γ)) ^ (2 * 3 ^ m) := by
      have : ((1 - p) * (2 : ℝ) ^ (-γ)) ^ (2 * 3 ^ m) < 1 := pow_lt_one₀ hq0.le hq1 (by positivity); linarith
    have h3 : 0 < (3 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < (2 : ℝ) ^ (-γ * (v_min : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  unfold fracDualWalkAvgOp fracDualWalkLiftOp
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9)]
  gcongr
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ℓ₁ _ => ?_)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ℓ₂ _ => ?_)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  gcongr
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j' _ => ?_)
  dsimp only; split_ifs
  · rw [abs_mul, abs_of_nonneg (mul_nonneg (hw_pos j).le (hW_pos j'))]
  · simp

private theorem fracDualWalkAvgOp_mono_w11 (v_min m : ℕ) {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hγ0 : 0 ≤ γ) {φ ψ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ}
    (h : ∀ x y, φ x y ≤ ψ x y) (α β : ZMod (3 ^ m)) :
    fracDualWalkAvgOp v_min p γ m φ α β ≤ fracDualWalkAvgOp v_min p γ m ψ α β := by
  have hw_pos := (exact_dual_affine_walk_recursion hp0 hp1).2.2.2.1 m |>.1
  have hW_pos : ∀ j' : ℕ, 0 ≤ fracDualWalkWeight v_min p γ m j' := by
    intro j'; unfold fracDualWalkWeight
    have h2neg_pos : 0 < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
    have h2neg_le1 : (2 : ℝ) ^ (-γ) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hγ0)
    have hq0 : 0 < (1 - p) * (2 : ℝ) ^ (-γ) := mul_pos (by linarith) h2neg_pos
    have hq1 : (1 - p) * (2 : ℝ) ^ (-γ) < 1 := by
      calc (1 - p) * (2 : ℝ) ^ (-γ) ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left h2neg_le1 (by linarith)
        _ < 1 := by linarith
    have hden : 0 < 1 - ((1 - p) * (2 : ℝ) ^ (-γ)) ^ (2 * 3 ^ m) := by
      have : ((1 - p) * (2 : ℝ) ^ (-γ)) ^ (2 * 3 ^ m) < 1 := pow_lt_one₀ hq0.le hq1 (by positivity); linarith
    have h3 : 0 < (3 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < (2 : ℝ) ^ (-γ * (v_min : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  unfold fracDualWalkAvgOp fracDualWalkLiftOp
  gcongr with ℓ₁ _ ℓ₂ _ j _ j' _
  dsimp only; split_ifs
  · exact mul_le_mul_of_nonneg_left (h _ _) (mul_nonneg (hw_pos j).le (hW_pos j'))
  · exact le_rfl

private theorem fracDualWalkAvgOp_nonneg_w11 (v_min m : ℕ) {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hγ0 : 0 ≤ γ) {φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ}
    (h : ∀ x y, 0 ≤ φ x y) (α β : ZMod (3 ^ m)) :
    0 ≤ fracDualWalkAvgOp v_min p γ m φ α β := by
  have h0 : fracDualWalkAvgOp v_min p γ m (fun _ _ => 0) α β = 0 := by
    unfold fracDualWalkAvgOp fracDualWalkLiftOp
    simp
  rw [← h0]; exact fracDualWalkAvgOp_mono_w11 v_min m hp0 hp1 hγ0 h α β

private theorem wellMask_abs_le_w11 (m : ℕ) (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ)
    (α β : ZMod (3 ^ m)) :
    |wellMask m φ α β| = wellMask m (fun x y => |φ x y|) α β := by
  unfold wellMask; split_ifs <;> simp

private theorem boundaryMask_abs_le_w11 (m : ℕ) (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ)
    (α β : ZMod (3 ^ m)) :
    |boundaryMask m φ α β| = boundaryMask m (fun x y => |φ x y|) α β := by
  unfold boundaryMask; split_ifs <;> simp

private theorem fracDualWalkWW_coset_pow_w11 (v_min m : ℕ) (hm : 1 ≤ m) {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hγ0 : 0 ≤ γ) (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) :
    ∀ t : ℕ,
      (cosetSumAff3 m ((fracDualWalkWW v_min p γ m)^[t + 1] φ) 1 0 =
        (aff3ExcursionW11 v_min p γ) ^ (t + 1) * cosetSumAff3 m φ 1 0) ∧
      (cosetSumAff3 m ((fracDualWalkWW v_min p γ m)^[t + 1] φ) 2 0 =
        aff3ExcursionW21 v_min p γ * (aff3ExcursionW11 v_min p γ) ^ t * cosetSumAff3 m φ 1 0) := by
  have h1step : ∀ ψ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ,
      cosetSumAff3 m (fracDualWalkWW v_min p γ m ψ) 1 0 =
        aff3ExcursionW11 v_min p γ * cosetSumAff3 m ψ 1 0 ∧
      cosetSumAff3 m (fracDualWalkWW v_min p γ m ψ) 2 0 =
        aff3ExcursionW21 v_min p γ * cosetSumAff3 m ψ 1 0 := by
    intro ψ
    unfold fracDualWalkWW
    rw [(cosetSumAff3_masks_w11 m _ 1 0).1, (cosetSumAff3_masks_w11 m _ 2 0).1]
    simp only [↓reduceIte]
    have hl := fracDualWalkAvgOp_coset_lumping_all_m v_min m hm hp0 hp1 hγ0 (wellMask m ψ)
    rw [hl.1, hl.2.1]
    have hsum : ∑ b' : ZMod 3, cosetSumAff3 m (wellMask m ψ) 1 b' = cosetSumAff3 m ψ 1 0 := by
      rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
        show (1 : ZMod 3) ≠ 2 by decide, or_self, not_false_eq_true]
      rw [(cosetSumAff3_masks_w11 m ψ 1 0).1, (cosetSumAff3_masks_w11 m ψ 1 1).1,
        (cosetSumAff3_masks_w11 m ψ 1 2).1]
      simp [show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide]
    rw [hsum]; exact ⟨rfl, rfl⟩
  intro t
  induction t with
  | zero =>
      simp only [zero_add, Function.iterate_one, pow_one, pow_zero, mul_one]
      exact h1step φ
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      have h := h1step ((fracDualWalkWW v_min p γ m)^[t + 1] φ)
      rw [h.1, h.2, ih.1]
      exact ⟨by rw [pow_succ']; ring, by rw [pow_succ]; ring⟩

private theorem fracDualWalkExcursion_term_summable_w11 (v_min m : ℕ) (hm : 1 ≤ m) {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hγ0 : 0 ≤ γ) (hw11_lt : aff3ExcursionW11 v_min p γ < 1)
    (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (α β : ZMod (3 ^ m)) (hα_ne0 : ((α.val : ℕ) : ZMod 3) ≠ 0) :
    Summable fun t : ℕ =>
      boundaryMask m
        (fracDualWalkAvgOp v_min p γ m
          ((fracDualWalkWW v_min p γ m)^[t]
            (wellMask m (fracDualWalkAvgOp v_min p γ m (boundaryMask m φ))))) α β := by
  have hpos := aff3Excursion_pos_and_identities_w11 v_min hp0 hp1 hγ0
  set aφ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ := fun x y => |φ x y|
  have haφ_nn : ∀ x y, 0 ≤ aφ x y := fun x y => abs_nonneg _
  set ψ₀ := wellMask m (fracDualWalkAvgOp v_min p γ m (boundaryMask m φ))
  set aψ₀ := wellMask m (fracDualWalkAvgOp v_min p γ m (boundaryMask m aφ))
  have hψ₀_le : ∀ x y, |ψ₀ x y| ≤ aψ₀ x y := by
    intro x y; dsimp only [ψ₀, aψ₀]
    rw [wellMask_abs_le_w11]
    unfold wellMask; split_ifs
    · refine le_trans (fracDualWalkAvgOp_abs_le_w11 v_min m hp0 hp1 hγ0 _ x y) ?_
      refine fracDualWalkAvgOp_mono_w11 v_min m hp0 hp1 hγ0 (fun u v => ?_) x y
      rw [boundaryMask_abs_le_w11]
    · exact le_rfl
  have hWW_iter_le : ∀ t x y,
      |((fracDualWalkWW v_min p γ m)^[t] ψ₀) x y| ≤ ((fracDualWalkWW v_min p γ m)^[t] aψ₀) x y := by
    intro t
    induction t with
    | zero => exact hψ₀_le
    | succ t ih =>
        intro x y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        unfold fracDualWalkWW wellMask; split_ifs
        · refine le_trans (fracDualWalkAvgOp_abs_le_w11 v_min m hp0 hp1 hγ0 _ x y) ?_
          refine fracDualWalkAvgOp_mono_w11 v_min m hp0 hp1 hγ0 (fun u v => ?_) x y
          split_ifs
          · exact ih u v
          · simp
        · simp
  have haψ_iter_nn : ∀ t x y, 0 ≤ ((fracDualWalkWW v_min p γ m)^[t] aψ₀) x y := by
    intro t
    induction t with
    | zero =>
        intro x y; simp only [Function.iterate_zero_apply]; dsimp only [aψ₀]; unfold wellMask; split_ifs
        · refine fracDualWalkAvgOp_nonneg_w11 v_min m hp0 hp1 hγ0 (fun u v => ?_) x y
          unfold boundaryMask; split_ifs
          · exact haφ_nn u v
          · exact le_rfl
        · exact le_rfl
    | succ t ih =>
        intro x y; rw [Function.iterate_succ_apply']; unfold fracDualWalkWW wellMask; split_ifs
        · refine fracDualWalkAvgOp_nonneg_w11 v_min m hp0 hp1 hγ0 (fun u v => ?_) x y
          split_ifs
          · exact ih u v
          · exact le_rfl
        · exact le_rfl
  -- Bound |term t| by C * w_11^(t - 1) for all t ≥ 1 (using coset sum on (a, b))!
  set a : ZMod 3 := ((α.val : ℕ) : ZMod 3)
  set b : ZMod 3 := ((β.val : ℕ) : ZMod 3)
  have hterm_le : ∀ t : ℕ,
      ‖boundaryMask m
          (fracDualWalkAvgOp v_min p γ m ((fracDualWalkWW v_min p γ m)^[t] ψ₀)) α β‖ ≤
        boundaryMask m
          (fracDualWalkAvgOp v_min p γ m ((fracDualWalkWW v_min p γ m)^[t] aψ₀)) α β := by
    intro t; rw [Real.norm_eq_abs, boundaryMask_abs_le_w11]
    unfold boundaryMask; split_ifs
    · refine le_trans (fracDualWalkAvgOp_abs_le_w11 v_min m hp0 hp1 hγ0 _ α β) ?_
      exact fracDualWalkAvgOp_mono_w11 v_min m hp0 hp1 hγ0 (hWW_iter_le t) α β
    · exact le_rfl
  -- Compare with the summable geometric majorant on t + 1!
  rw [← summable_nat_add_iff 1]
  have hmaj : ∀ t : ℕ,
      ‖boundaryMask m
          (fracDualWalkAvgOp v_min p γ m ((fracDualWalkWW v_min p γ m)^[t + 1] ψ₀)) α β‖ ≤
        (aff3ExcursionRowVec v_min p γ a b * aff3ExcursionW21 v_min p γ * cosetSumAff3 m aψ₀ 1 0) *
          (aff3ExcursionW11 v_min p γ) ^ t := by
    intro t
    refine le_trans (hterm_le (t + 1)) ?_
    set F := boundaryMask m (fracDualWalkAvgOp v_min p γ m ((fracDualWalkWW v_min p γ m)^[t + 1] aψ₀))
    have hF_nn : ∀ x y, 0 ≤ F x y := by
      intro x y; dsimp only [F]; unfold boundaryMask; split_ifs
      · exact fracDualWalkAvgOp_nonneg_w11 v_min m hp0 hp1 hγ0 (haψ_iter_nn (t + 1)) x y
      · exact le_rfl
    have hle_coset : F α β ≤ cosetSumAff3 m F a b := by
      unfold cosetSumAff3
      have hα_mem : α ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun x => ((x.val : ℕ) : ZMod 3) = a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hβ_mem : β ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun y => ((y.val : ℕ) : ZMod 3) = b) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      exact le_trans (Finset.single_le_sum (fun y _ => hF_nn α y) hβ_mem)
        (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => hF_nn x y) hα_mem)
    refine le_trans hle_coset ?_
    dsimp only [F]
    rw [(cosetSumAff3_masks_w11 m _ a b).2]
    by_cases hb : b ≠ 0
    · split_ifs
      have hl := (fracDualWalkAvgOp_coset_lumping_all_m v_min m hm hp0 hp1 hγ0
        ((fracDualWalkWW v_min p γ m)^[t + 1] aψ₀)).2.2 a b hα_ne0 hb
      rw [hl]
      have hsum_b' : ∑ b' : ZMod 3, cosetSumAff3 m ((fracDualWalkWW v_min p γ m)^[t + 1] aψ₀) 2 b' =
          cosetSumAff3 m ((fracDualWalkWW v_min p γ m)^[t + 1] aψ₀) 2 0 := by
        rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
          show (1 : ZMod 3) ≠ 2 by decide, or_self, not_false_eq_true]
        have hzero : ∀ b' : ZMod 3, b' ≠ 0 →
            cosetSumAff3 m ((fracDualWalkWW v_min p γ m)^[t + 1] aψ₀) 2 b' = 0 := by
          intro b' hb'
          rw [Function.iterate_succ_apply']; unfold fracDualWalkWW
          rw [(cosetSumAff3_masks_w11 m _ 2 b').1]; simp only [hb', ↓reduceIte]
        rw [hzero 1 (by decide), hzero 2 (by decide), add_zero, add_zero]
      rw [hsum_b', (fracDualWalkWW_coset_pow_w11 v_min m hm hp0 hp1 hγ0 aψ₀ t).2]
      exact le_of_eq (by ring)
    · split_ifs
      have hrow_nn : 0 ≤ aff3ExcursionRowVec v_min p γ a b := by
        have hP0 := hpos.1; have hP1 := hpos.2.1; have hWe := hpos.2.2.1; have hWo := hpos.2.2.2.1
        unfold aff3ExcursionRowVec; split_ifs <;> positivity
      have haψ_cos_nn : 0 ≤ cosetSumAff3 m aψ₀ 1 0 :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => haψ_iter_nn 0 x y
      have hw11_nn : 0 ≤ aff3ExcursionW11 v_min p γ := hpos.2.2.2.2.1.le
      have hw21_nn : 0 ≤ aff3ExcursionW21 v_min p γ := hpos.2.2.2.2.2.1.le
      positivity
  have hgeom : Summable fun t : ℕ =>
      (aff3ExcursionRowVec v_min p γ a b * aff3ExcursionW21 v_min p γ * cosetSumAff3 m aψ₀ 1 0) *
        (aff3ExcursionW11 v_min p γ) ^ t :=
    (summable_geometric_of_lt_one hpos.2.2.2.2.1.le hw11_lt).mul_left _
  exact Summable.of_norm_bounded hgeom hmaj

private theorem excursion_part1_w11 (v_min m : ℕ) (hm : 1 ≤ m) {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hγ0 : 0 ≤ γ) (hw11_lt : aff3ExcursionW11 v_min p γ < 1) :
    (∀ (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (a b : ZMod 3), a ≠ 0 → b ≠ 0 →
      cosetSumAff3 m (fracDualWalkExcursionOp v_min p γ m φ) a b =
        aff3ExcursionRowVec v_min p γ a b *
          ∑ a' ∈ ({1, 2} : Finset (ZMod 3)), ∑ b' ∈ ({1, 2} : Finset (ZMod 3)),
            aff3ExcursionColVec v_min p γ a' * cosetSumAff3 m φ a' b') ∧
    (∀ (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (k : ℕ),
      let Um : Finset (ZMod (3 ^ m)) := Finset.univ.filter (fun α => ((α.val : ℕ) : ZMod 3) ≠ 0)
      let Bm : Finset (ZMod (3 ^ m)) := Finset.univ.filter (fun β => ((β.val : ℕ) : ZMod 3) ≠ 0)
      let V : ZMod (3 ^ m) → ℝ := fun α => aff3ExcursionColVec v_min p γ ((α.val : ℕ) : ZMod 3)
      (∀ α ∈ Um, 0 < V α) ∧
      ∑ α ∈ Um, ∑ β ∈ Bm, V α * ((fracDualWalkExcursionOp v_min p γ m)^[k] φ α β) =
        (aff3ExcursionRho v_min p γ) ^ k * ∑ α ∈ Um, ∑ β ∈ Bm, V α * φ α β) ∧
    (∀ (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (lam : ℝ),
      (∀ α β, ((α.val : ℕ) : ZMod 3) ≠ 0 → ((β.val : ℕ) : ZMod 3) ≠ 0 → 0 ≤ φ α β) →
      (∃ α β, ((α.val : ℕ) : ZMod 3) ≠ 0 ∧ ((β.val : ℕ) : ZMod 3) ≠ 0 ∧ 0 < φ α β) →
      (∀ α β, ((α.val : ℕ) : ZMod 3) ≠ 0 → ((β.val : ℕ) : ZMod 3) ≠ 0 →
        fracDualWalkExcursionOp v_min p γ m φ α β = lam * φ α β) →
      lam = aff3ExcursionRho v_min p γ) := by
  have hpos := aff3Excursion_pos_and_identities_w11 v_min hp0 hp1 hγ0
  have hz3_cases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  set w11 := aff3ExcursionW11 v_min p γ
  set w21 := aff3ExcursionW21 v_min p γ
  have hw11_pos : 0 < w11 := hpos.2.2.2.2.1
  have hw21_pos : 0 < w21 := hpos.2.2.2.2.2.1
  have h1mw11 : 0 < 1 - w11 := by linarith
  have hrank1 : ∀ (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (a b : ZMod 3), a ≠ 0 → b ≠ 0 →
      cosetSumAff3 m (fracDualWalkExcursionOp v_min p γ m φ) a b =
        aff3ExcursionRowVec v_min p γ a b *
          ∑ a' ∈ ({1, 2} : Finset (ZMod 3)), ∑ b' ∈ ({1, 2} : Finset (ZMod 3)),
            aff3ExcursionColVec v_min p γ a' * cosetSumAff3 m φ a' b' := by
    intro φ a b ha hb
    set ψ₀ := wellMask m (fracDualWalkAvgOp v_min p γ m (boundaryMask m φ))
    -- Exchange finite coset sum with tsum over t : ℕ!
    have htsum_exch :
        cosetSumAff3 m (fracDualWalkExcursionOp v_min p γ m φ) a b =
          cosetSumAff3 m (boundaryMask m (fracDualWalkAvgOp v_min p γ m (boundaryMask m φ))) a b +
            ∑' t : ℕ,
              cosetSumAff3 m
                (boundaryMask m (fracDualWalkAvgOp v_min p γ m ((fracDualWalkWW v_min p γ m)^[t] ψ₀))) a b := by
      let G : ZMod (3 ^ m) → ZMod (3 ^ m) → ℕ → ℝ := fun α β t =>
        boundaryMask m (fracDualWalkAvgOp v_min p γ m ((fracDualWalkWW v_min p γ m)^[t] ψ₀)) α β
      let Sa : Finset (ZMod (3 ^ m)) := Finset.univ.filter (fun α => ((α.val : ℕ) : ZMod 3) = a)
      let Sb : Finset (ZMod (3 ^ m)) := Finset.univ.filter (fun β => ((β.val : ℕ) : ZMod 3) = b)
      have hG_sum : ∀ α ∈ Sa, ∀ β ∈ Sb, Summable (G α β) := fun α hα β _ =>
        fracDualWalkExcursion_term_summable_w11 v_min m hm hp0 hp1 hγ0 hw11_lt φ α β
          (by rw [(Finset.mem_filter.mp hα).2]; exact ha)
      unfold cosetSumAff3 fracDualWalkExcursionOp
      simp_rw [Finset.sum_add_distrib]
      congr 1
      change ∑ α ∈ Sa, ∑ β ∈ Sb, ∑' t : ℕ, G α β t = ∑' t : ℕ, ∑ α ∈ Sa, ∑ β ∈ Sb, G α β t
      have hinner : ∀ α ∈ Sa, ∑ β ∈ Sb, ∑' t : ℕ, G α β t = ∑' t : ℕ, ∑ β ∈ Sb, G α β t :=
        fun α hα => (Summable.tsum_finsetSum (hG_sum α hα)).symm
      rw [Finset.sum_congr rfl hinner]
      exact (Summable.tsum_finsetSum fun α hα => summable_sum fun β hβ => hG_sum α hα β hβ).symm
    rw [htsum_exch]
    -- Evaluate M_BB term!
    have hBB : cosetSumAff3 m (boundaryMask m (fracDualWalkAvgOp v_min p γ m (boundaryMask m φ))) a b =
        aff3ExcursionRowVec v_min p γ a b * (cosetSumAff3 m φ 2 1 + cosetSumAff3 m φ 2 2) := by
      rw [(cosetSumAff3_masks_w11 m _ a b).2]; split_ifs
      rw [(fracDualWalkAvgOp_coset_lumping_all_m v_min m hm hp0 hp1 hγ0 (boundaryMask m φ)).2.2 a b ha hb]
      congr 1
      rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
        show (1 : ZMod 3) ≠ 2 by decide, or_self, not_false_eq_true]
      rw [(cosetSumAff3_masks_w11 m φ 2 0).2, (cosetSumAff3_masks_w11 m φ 2 1).2,
        (cosetSumAff3_masks_w11 m φ 2 2).2]
      simp [show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide]
    -- Evaluate ψ₀ coset sums on (1, 0) and (2, 0)!
    have hsum_B1 : ∑ b' : ZMod 3, cosetSumAff3 m (boundaryMask m φ) 1 b' =
        cosetSumAff3 m φ 1 1 + cosetSumAff3 m φ 1 2 := by
      rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
        show (1 : ZMod 3) ≠ 2 by decide, or_self, not_false_eq_true]
      rw [(cosetSumAff3_masks_w11 m φ 1 0).2, (cosetSumAff3_masks_w11 m φ 1 1).2,
        (cosetSumAff3_masks_w11 m φ 1 2).2]
      simp [show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide]
    have hψ₀_10 : cosetSumAff3 m ψ₀ 1 0 = w11 * (cosetSumAff3 m φ 1 1 + cosetSumAff3 m φ 1 2) := by
      dsimp only [ψ₀]; rw [(cosetSumAff3_masks_w11 m _ 1 0).1]; simp only [↓reduceIte]
      rw [(fracDualWalkAvgOp_coset_lumping_all_m v_min m hm hp0 hp1 hγ0 (boundaryMask m φ)).1, hsum_B1]
    have hψ₀_20 : cosetSumAff3 m ψ₀ 2 0 = w21 * (cosetSumAff3 m φ 1 1 + cosetSumAff3 m φ 1 2) := by
      dsimp only [ψ₀]; rw [(cosetSumAff3_masks_w11 m _ 2 0).1]; simp only [↓reduceIte]
      rw [(fracDualWalkAvgOp_coset_lumping_all_m v_min m hm hp0 hp1 hγ0 (boundaryMask m φ)).2.1, hsum_B1]
    -- Evaluate each t-th excursion term!
    have hterm_t : ∀ t : ℕ,
        cosetSumAff3 m
          (boundaryMask m (fracDualWalkAvgOp v_min p γ m ((fracDualWalkWW v_min p γ m)^[t] ψ₀))) a b =
        (aff3ExcursionRowVec v_min p γ a b * w21 * (cosetSumAff3 m φ 1 1 + cosetSumAff3 m φ 1 2)) *
          w11 ^ t := by
      intro t
      rw [(cosetSumAff3_masks_w11 m _ a b).2]; split_ifs
      rw [(fracDualWalkAvgOp_coset_lumping_all_m v_min m hm hp0 hp1 hγ0
        ((fracDualWalkWW v_min p γ m)^[t] ψ₀)).2.2 a b ha hb]
      have honly0 : ∑ b' : ZMod 3, cosetSumAff3 m ((fracDualWalkWW v_min p γ m)^[t] ψ₀) 2 b' =
          cosetSumAff3 m ((fracDualWalkWW v_min p γ m)^[t] ψ₀) 2 0 := by
        rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
          show (1 : ZMod 3) ≠ 2 by decide, or_self, not_false_eq_true]
        have hz : ∀ b' : ZMod 3, b' ≠ 0 →
            cosetSumAff3 m ((fracDualWalkWW v_min p γ m)^[t] ψ₀) 2 b' = 0 := by
          intro b' hb'
          cases t with
          | zero =>
              simp only [Function.iterate_zero_apply]; dsimp only [ψ₀]
              rw [(cosetSumAff3_masks_w11 m _ 2 b').1]; simp only [hb', ↓reduceIte]
          | succ t =>
              rw [Function.iterate_succ_apply']; unfold fracDualWalkWW
              rw [(cosetSumAff3_masks_w11 m _ 2 b').1]; simp only [hb', ↓reduceIte]
        rw [hz 1 (by decide), hz 2 (by decide), add_zero, add_zero]
      rw [honly0]
      cases t with
      | zero =>
          simp only [Function.iterate_zero_apply, pow_zero, mul_one]
          rw [hψ₀_20]; ring
      | succ t =>
          rw [(fracDualWalkWW_coset_pow_w11 v_min m hm hp0 hp1 hγ0 ψ₀ t).2, hψ₀_10, pow_succ]
          ring
    simp_rw [hterm_t]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hw11_pos.le hw11_lt, hBB]
    rw [Finset.sum_pair (by decide : (1 : ZMod 3) ≠ 2)]
    simp only [Finset.sum_pair (by decide : (1 : ZMod 3) ≠ 2)]
    unfold aff3ExcursionColVec
    simp only [↓reduceIte, show (2 : ZMod 3) ≠ 1 by decide, one_mul]
    dsimp only [w11, w21]; field_simp [h1mw11.ne']; ring
  -- Part 1b: Exact ALL-m ≥ 1 positive left eigenvector & k-step iteration!
  have hleft_eig : ∀ (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (k : ℕ),
      let Um : Finset (ZMod (3 ^ m)) := Finset.univ.filter (fun α => ((α.val : ℕ) : ZMod 3) ≠ 0)
      let Bm : Finset (ZMod (3 ^ m)) := Finset.univ.filter (fun β => ((β.val : ℕ) : ZMod 3) ≠ 0)
      let V : ZMod (3 ^ m) → ℝ := fun α => aff3ExcursionColVec v_min p γ ((α.val : ℕ) : ZMod 3)
      (∀ α ∈ Um, 0 < V α) ∧
      ∑ α ∈ Um, ∑ β ∈ Bm, V α * ((fracDualWalkExcursionOp v_min p γ m)^[k] φ α β) =
        (aff3ExcursionRho v_min p γ) ^ k * ∑ α ∈ Um, ∑ β ∈ Bm, V α * φ α β := by
    intro φ k
    set Um : Finset (ZMod (3 ^ m)) := Finset.univ.filter (fun α => ((α.val : ℕ) : ZMod 3) ≠ 0)
    set Bm : Finset (ZMod (3 ^ m)) := Finset.univ.filter (fun β => ((β.val : ℕ) : ZMod 3) ≠ 0)
    set V : ZMod (3 ^ m) → ℝ := fun α => aff3ExcursionColVec v_min p γ ((α.val : ℕ) : ZMod 3)
    have hV_pos : ∀ α ∈ Um, 0 < V α := by
      intro α hα; rw [Finset.mem_filter] at hα
      dsimp only [V]; unfold aff3ExcursionColVec
      rcases hz3_cases ((α.val : ℕ) : ZMod 3) with h0 | h1 | h2
      · exact absurd h0 hα.2
      · simp only [h1, ↓reduceIte]; exact div_pos hw21_pos h1mw11
      · simp only [h2, show (2 : ZMod 3) ≠ 1 by decide, ↓reduceIte]; norm_num
    have hsum_coset : ∀ ψ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ,
        ∑ α ∈ Um, ∑ β ∈ Bm, V α * ψ α β =
          ∑ a ∈ ({1, 2} : Finset (ZMod 3)), ∑ b ∈ ({1, 2} : Finset (ZMod 3)),
            aff3ExcursionColVec v_min p γ a * cosetSumAff3 m ψ a b := by
      intro ψ
      have hUm_split : ∀ g : ZMod (3 ^ m) → ℝ,
          ∑ α ∈ Um, g α =
            ∑ a ∈ ({1, 2} : Finset (ZMod 3)),
              ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a), g α := by
        intro g
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun α : ZMod (3 ^ m) => ((α.val : ℕ) : ZMod 3))
          (s := Um) (t := ({1, 2} : Finset (ZMod 3))) ?_]
        · refine Finset.sum_congr rfl fun a ha => Finset.sum_congr ?_ fun _ _ => rfl
          ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Um]
          have ha0 : a ≠ 0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl <;> decide
          exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact ha0, h⟩⟩
        · intro α hα; rw [Finset.mem_filter] at hα
          rcases hz3_cases ((α.val : ℕ) : ZMod 3) with h0 | h1 | h2
          · exact absurd h0 hα.2
          · rw [h1]; simp
          · rw [h2]; simp
      have hBm_split : ∀ g : ZMod (3 ^ m) → ℝ,
          ∑ β ∈ Bm, g β =
            ∑ b ∈ ({1, 2} : Finset (ZMod 3)),
              ∑ β ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b), g β :=
        hUm_split
      rw [hUm_split]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hconst :
          ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
            ∑ β ∈ Bm, V α * ψ α β =
          aff3ExcursionColVec v_min p γ a *
            ∑ b ∈ ({1, 2} : Finset (ZMod 3)), cosetSumAff3 m ψ a b := by
        have h1 : ∀ α ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun α => ((α.val : ℕ) : ZMod 3) = a),
            ∑ β ∈ Bm, V α * ψ α β =
            aff3ExcursionColVec v_min p γ a *
              ∑ b ∈ ({1, 2} : Finset (ZMod 3)),
                ∑ β ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun β => ((β.val : ℕ) : ZMod 3) = b), ψ α β := by
          intro α hα; rw [Finset.mem_filter] at hα
          dsimp only [V]; rw [hα.2, ← Finset.mul_sum, hBm_split]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
        rfl
      rw [hconst, Finset.mul_sum]
    have h1step : ∀ ψ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ,
        ∑ α ∈ Um, ∑ β ∈ Bm, V α * (fracDualWalkExcursionOp v_min p γ m ψ α β) =
          aff3ExcursionRho v_min p γ * ∑ α ∈ Um, ∑ β ∈ Bm, V α * ψ α β := by
      intro ψ
      rw [hsum_coset (fracDualWalkExcursionOp v_min p γ m ψ), hsum_coset ψ]
      set S : ℝ := ∑ a' ∈ ({1, 2} : Finset (ZMod 3)), ∑ b' ∈ ({1, 2} : Finset (ZMod 3)),
        aff3ExcursionColVec v_min p γ a' * cosetSumAff3 m ψ a' b'
      have hrw :
          ∑ a ∈ ({1, 2} : Finset (ZMod 3)), ∑ b ∈ ({1, 2} : Finset (ZMod 3)),
            aff3ExcursionColVec v_min p γ a * cosetSumAff3 m (fracDualWalkExcursionOp v_min p γ m ψ) a b =
          (∑ a ∈ ({1, 2} : Finset (ZMod 3)), ∑ b ∈ ({1, 2} : Finset (ZMod 3)),
            aff3ExcursionColVec v_min p γ a * aff3ExcursionRowVec v_min p γ a b) * S := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b hb => ?_
        have ha0 : a ≠ 0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl <;> decide
        have hb0 : b ≠ 0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with rfl | rfl <;> decide
        rw [hrank1 ψ a b ha0 hb0]; ring
      rw [hrw]; congr 1
      rw [Finset.sum_pair (by decide : (1 : ZMod 3) ≠ 2)]
      simp only [Finset.sum_pair (by decide : (1 : ZMod 3) ≠ 2), ← mul_add, hpos.2.2.2.2.2.2.2.1, hpos.2.2.2.2.2.2.2.2]
      unfold aff3ExcursionColVec aff3ExcursionRho
      simp only [↓reduceIte, show (2 : ZMod 3) ≠ 1 by decide, one_mul]
      dsimp only [w11, w21]; field_simp [h1mw11.ne']; ring
    refine ⟨hV_pos, ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply', h1step, ih, pow_succ']; ring
  -- Part 1c: Eigenvalue uniqueness for ANY nonnegative nonzero eigenfunction on B_m!
  have heig_uniq : ∀ (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (lam : ℝ),
      (∀ α β, ((α.val : ℕ) : ZMod 3) ≠ 0 → ((β.val : ℕ) : ZMod 3) ≠ 0 → 0 ≤ φ α β) →
      (∃ α β, ((α.val : ℕ) : ZMod 3) ≠ 0 ∧ ((β.val : ℕ) : ZMod 3) ≠ 0 ∧ 0 < φ α β) →
      (∀ α β, ((α.val : ℕ) : ZMod 3) ≠ 0 → ((β.val : ℕ) : ZMod 3) ≠ 0 →
        fracDualWalkExcursionOp v_min p γ m φ α β = lam * φ α β) →
      lam = aff3ExcursionRho v_min p γ := by
    intro φ lam hnn ⟨α₀, β₀, hα₀, hβ₀, hφ₀⟩ heig
    have hl1 := hleft_eig φ 1
    dsimp only at hl1
    simp only [Function.iterate_one, pow_one] at hl1
    set Um : Finset (ZMod (3 ^ m)) := Finset.univ.filter (fun α => ((α.val : ℕ) : ZMod 3) ≠ 0)
    set Bm : Finset (ZMod (3 ^ m)) := Finset.univ.filter (fun β => ((β.val : ℕ) : ZMod 3) ≠ 0)
    set V : ZMod (3 ^ m) → ℝ := fun α => aff3ExcursionColVec v_min p γ ((α.val : ℕ) : ZMod 3)
    have hS_pos : 0 < ∑ α ∈ Um, ∑ β ∈ Bm, V α * φ α β := by
      have hα₀_mem : α₀ ∈ Um := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα₀⟩
      have hβ₀_mem : β₀ ∈ Bm := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ₀⟩
      have hterm_pos : 0 < V α₀ * φ α₀ β₀ := mul_pos (hl1.1 α₀ hα₀_mem) hφ₀
      have hterm_nn : ∀ α ∈ Um, ∀ β ∈ Bm, 0 ≤ V α * φ α β := fun α hα β hβ =>
        mul_nonneg (hl1.1 α hα).le (hnn α β (Finset.mem_filter.mp hα).2 (Finset.mem_filter.mp hβ).2)
      calc 0 < V α₀ * φ α₀ β₀ := hterm_pos
        _ ≤ ∑ β ∈ Bm, V α₀ * φ α₀ β := Finset.single_le_sum (fun β hβ => hterm_nn α₀ hα₀_mem β hβ) hβ₀_mem
        _ ≤ ∑ α ∈ Um, ∑ β ∈ Bm, V α * φ α β :=
            Finset.single_le_sum (fun α hα => Finset.sum_nonneg fun β hβ => hterm_nn α hα β hβ) hα₀_mem
    have hL : ∑ α ∈ Um, ∑ β ∈ Bm, V α * fracDualWalkExcursionOp v_min p γ m φ α β =
        lam * ∑ α ∈ Um, ∑ β ∈ Bm, V α * φ α β := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [heig α β (Finset.mem_filter.mp hα).2 (Finset.mem_filter.mp hβ).2]; ring
    rw [hL] at hl1
    exact mul_right_cancel₀ hS_pos.ne' hl1.2
  exact ⟨hrank1, hleft_eig, heig_uniq⟩

private theorem excursion_part2_w11 (v_min : ℕ) {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hγ0 : 0 ≤ γ) (hw11_lt : aff3ExcursionW11 v_min p γ < 1) :
    (1 - aff3ExcursionRho v_min p γ =
      (1 - fracMomentPhi v_min p γ) *
        (1 - aff3ExcursionW11 v_min p γ + aff3ExcursionW21 v_min p γ) /
        (1 - aff3ExcursionW11 v_min p γ)) ∧
    (fracMomentPhi v_min p γ < 1 →
      aff3ExcursionRho v_min p γ < fracMomentPhi v_min p γ ∧ aff3ExcursionRho v_min p γ < 1) ∧
    (1 < fracMomentPhi v_min p γ →
      fracMomentPhi v_min p γ < aff3ExcursionRho v_min p γ) := by
  have hpos := aff3Excursion_pos_and_identities_w11 v_min hp0 hp1 hγ0
  set w11 := aff3ExcursionW11 v_min p γ
  set w21 := aff3ExcursionW21 v_min p γ
  set Φ := fracMomentPhi v_min p γ
  have hw21_pos : 0 < w21 := hpos.2.2.2.2.2.1
  have hsum : w11 + w21 = Φ := hpos.2.2.2.2.2.2.1
  have h1mw11 : 0 < 1 - w11 := by linarith
  have hid : 1 - aff3ExcursionRho v_min p γ = (1 - Φ) * (1 - w11 + w21) / (1 - w11) := by
    unfold aff3ExcursionRho
    change 1 - (w11 + w21 ^ 2 / (1 - w11)) = (1 - Φ) * (1 - w11 + w21) / (1 - w11)
    rw [← hsum]; field_simp [h1mw11.ne']; ring
  have hdiff : aff3ExcursionRho v_min p γ - Φ = w21 * (Φ - 1) / (1 - w11) := by
    unfold aff3ExcursionRho
    change (w11 + w21 ^ 2 / (1 - w11)) - Φ = w21 * (Φ - 1) / (1 - w11)
    rw [← hsum]; field_simp [h1mw11.ne']; ring
  refine ⟨hid, ?_, ?_⟩
  · intro hΦ1
    have hneg : aff3ExcursionRho v_min p γ - Φ < 0 := by
      rw [hdiff]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw21_pos (by linarith)) h1mw11
    exact ⟨by linarith, by linarith⟩
  · intro hΦ1
    have hgt : 0 < aff3ExcursionRho v_min p γ - Φ := by
      rw [hdiff]; exact div_pos (mul_pos hw21_pos (by linarith)) h1mw11
    linarith

private theorem aff3_w_half_exact_w11 :
    (aff3ExcursionP0 (1 / 2) = 2 / 3) ∧
    (aff3ExcursionP1 (1 / 2) = 1 / 3) ∧
    (∀ (vm : ℕ) (γ : ℝ),
      aff3ExcursionWEven vm (1 / 2) γ =
        (3 : ℝ) ^ γ / (2 * ((2 : ℝ) ^ γ) ^ vm * (1 - 1 / (4 * ((2 : ℝ) ^ γ) ^ 2))) ∧
      aff3ExcursionWOdd vm (1 / 2) γ =
        aff3ExcursionWEven vm (1 / 2) γ / (2 * (2 : ℝ) ^ γ)) ∧
    (((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 ∧ ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 3 ∧
      (141421 / 100000 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) ∧ (2 : ℝ) ^ (1 / 2 : ℝ) < 141422 / 100000 ∧
      (173205 / 100000 : ℝ) < (3 : ℝ) ^ (1 / 2 : ℝ) ∧ (3 : ℝ) ^ (1 / 2 : ℝ) < 173206 / 100000) ∧
    (∀ vm : ℕ,
      aff3ExcursionWEven vm (1 / 2) (1 / 2) =
        (4 / 7 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) / ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ vm ∧
      aff3ExcursionWOdd vm (1 / 2) (1 / 2) =
        (2 / 7 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) / ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (vm + 1)) := by
  have hP0_half : aff3ExcursionP0 (1 / 2) = 2 / 3 := by unfold aff3ExcursionP0; norm_num
  have hP1_half : aff3ExcursionP1 (1 / 2) = 1 / 3 := by unfold aff3ExcursionP1; norm_num
  have hWe_exact : ∀ (vm : ℕ) (γ : ℝ),
      aff3ExcursionWEven vm (1 / 2) γ =
        (3 : ℝ) ^ γ / (2 * ((2 : ℝ) ^ γ) ^ vm * (1 - 1 / (4 * ((2 : ℝ) ^ γ) ^ 2))) ∧
      aff3ExcursionWOdd vm (1 / 2) γ =
        aff3ExcursionWEven vm (1 / 2) γ / (2 * (2 : ℝ) ^ γ) := by
    intro vm γ
    set b : ℝ := (2 : ℝ) ^ γ
    have hb_pos : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
    have h2neg : (2 : ℝ) ^ (-γ) = b⁻¹ := by
      dsimp only [b]; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have h2neg_vm : (2 : ℝ) ^ (-γ * (vm : ℝ)) = (b ^ vm)⁻¹ := by
      rw [show -γ * (vm : ℝ) = -(γ * (vm : ℝ)) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hsq : ((1 - (1 / 2 : ℝ)) * (2 : ℝ) ^ (-γ)) ^ 2 = 1 / (4 * b ^ 2) := by
      rw [h2neg]; field_simp [hb_pos.ne']; ring
    refine ⟨?_, ?_⟩
    · unfold aff3ExcursionWEven; rw [h2neg_vm, hsq]
      simp only [div_eq_mul_inv, mul_inv]; ring
    · unfold aff3ExcursionWOdd; rw [h2neg]; ring
  have h2h_sq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h3h_sq : ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have h2h_pos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h3h_pos : 0 < (3 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2h_lo : (141421 / 100000 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by nlinarith [h2h_sq]
  have h2h_hi : (2 : ℝ) ^ (1 / 2 : ℝ) < 141422 / 100000 := by nlinarith [h2h_sq]
  have h3h_lo : (173205 / 100000 : ℝ) < (3 : ℝ) ^ (1 / 2 : ℝ) := by nlinarith [h3h_sq]
  have h3h_hi : (3 : ℝ) ^ (1 / 2 : ℝ) < 173206 / 100000 := by nlinarith [h3h_sq]
  have hWe_half_exact : ∀ vm : ℕ,
      aff3ExcursionWEven vm (1 / 2) (1 / 2) = (4 / 7 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) / ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ vm ∧
      aff3ExcursionWOdd vm (1 / 2) (1 / 2) =
        (2 / 7 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) / ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (vm + 1) := by
    intro vm
    have h := hWe_exact vm (1 / 2)
    rw [h2h_sq] at h
    have h1 : aff3ExcursionWEven vm (1 / 2) (1 / 2) =
        (4 / 7 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) / ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ vm := by
      rw [h.1]; ring
    have h2 : aff3ExcursionWOdd vm (1 / 2) (1 / 2) =
        (2 / 7 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) / ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (vm + 1) := by
      rw [h.2, h1, pow_succ]; ring
    exact ⟨h1, h2⟩
  exact ⟨hP0_half, hP1_half, hWe_exact, ⟨h2h_sq, h3h_sq, h2h_lo, h2h_hi, h3h_lo, h3h_hi⟩, hWe_half_exact⟩

private theorem excursion_part3_true_shift_half_w11 :
    (aff3ExcursionW11 1 (1 / 2) (1 / 2) < 55 / 100 ∧
      aff3ExcursionRho 1 (1 / 2) (1 / 2) < 901 / 1000) ∧
    (aff3ExcursionW11 0 (1 / 2) (1 / 2) < 78 / 100 ∧
      2195 / 1000 < aff3ExcursionRho 0 (1 / 2) (1 / 2)) := by
  rcases aff3_w_half_exact_w11 with ⟨hP0_half, hP1_half, _, ⟨h2h_sq, _, h2h_lo, h2h_hi, h3h_lo, h3h_hi⟩, hWe_half_exact⟩
  have h2h_pos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  -- (a) TRUE (vm = 1, γ = 1/2):
  have hTRUE_half : aff3ExcursionW11 1 (1 / 2) (1 / 2) < 55 / 100 ∧
      aff3ExcursionRho 1 (1 / 2) (1 / 2) < 901 / 1000 := by
    have hW := hWe_half_exact 1
    have hWe_hi : aff3ExcursionWEven 1 (1 / 2) (1 / 2) < 6999 / 10000 := by
      rw [hW.1, pow_one, div_lt_iff₀ h2h_pos]; nlinarith
    have hWo_hi : aff3ExcursionWOdd 1 (1 / 2) (1 / 2) < 2475 / 10000 := by
      rw [hW.2, h2h_sq]; nlinarith
    have hw11_hi : aff3ExcursionW11 1 (1 / 2) (1 / 2) < 5491 / 10000 := by
      unfold aff3ExcursionW11; rw [hP0_half, hP1_half]; linarith
    have hw21_hi : aff3ExcursionW21 1 (1 / 2) (1 / 2) < 3983 / 10000 := by
      unfold aff3ExcursionW21; rw [hP0_half, hP1_half]; linarith
    have hpos1 := aff3Excursion_pos_and_identities_w11 1 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hw21_pos : 0 < aff3ExcursionW21 1 (1 / 2) (1 / 2) := hpos1.2.2.2.2.2.1
    have h1mw_lo : (4509 / 10000 : ℝ) < 1 - aff3ExcursionW11 1 (1 / 2) (1 / 2) := by linarith
    have hsq_lt : (aff3ExcursionW21 1 (1 / 2) (1 / 2)) ^ 2 < (3983 / 10000 : ℝ) ^ 2 := by nlinarith
    have hq : (aff3ExcursionW21 1 (1 / 2) (1 / 2)) ^ 2 / (1 - aff3ExcursionW11 1 (1 / 2) (1 / 2)) <
        (3983 / 10000 : ℝ) ^ 2 / (4509 / 10000) :=
      lt_of_lt_of_le (div_lt_div_of_pos_right hsq_lt (by linarith))
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) h1mw_lo.le)
    have hrho_hi : aff3ExcursionRho 1 (1 / 2) (1 / 2) < 901 / 1000 := by
      unfold aff3ExcursionRho
      have hnum : (5491 / 10000 : ℝ) + (3983 / 10000) ^ 2 / (4509 / 10000) < 901 / 1000 := by norm_num
      linarith
    exact ⟨by linarith, hrho_hi⟩
  -- (c) SHIFT (vm = 0, γ = 1/2):
  have hSHIFT_half : aff3ExcursionW11 0 (1 / 2) (1 / 2) < 78 / 100 ∧
      2195 / 1000 < aff3ExcursionRho 0 (1 / 2) (1 / 2) := by
    have hW := hWe_half_exact 0
    have hWe_lo : (98974 / 100000 : ℝ) < aff3ExcursionWEven 0 (1 / 2) (1 / 2) := by
      rw [hW.1, pow_zero, div_one]; nlinarith
    have hWe_hi : aff3ExcursionWEven 0 (1 / 2) (1 / 2) < 98975 / 100000 := by
      rw [hW.1, pow_zero, div_one]; nlinarith
    have hWo_lo : (34992 / 100000 : ℝ) < aff3ExcursionWOdd 0 (1 / 2) (1 / 2) := by
      rw [hW.2, pow_one, lt_div_iff₀ h2h_pos]; nlinarith
    have hWo_hi : aff3ExcursionWOdd 0 (1 / 2) (1 / 2) < 34993 / 100000 := by
      rw [hW.2, pow_one, div_lt_iff₀ h2h_pos]; nlinarith
    have hw11_lo : (77646 / 100000 : ℝ) < aff3ExcursionW11 0 (1 / 2) (1 / 2) := by
      unfold aff3ExcursionW11; rw [hP0_half, hP1_half]; linarith
    have hw11_hi : aff3ExcursionW11 0 (1 / 2) (1 / 2) < 77648 / 100000 := by
      unfold aff3ExcursionW11; rw [hP0_half, hP1_half]; linarith
    have hw21_lo : (56319 / 100000 : ℝ) < aff3ExcursionW21 0 (1 / 2) (1 / 2) := by
      unfold aff3ExcursionW21; rw [hP0_half, hP1_half]; linarith
    have h1mw_hi : 1 - aff3ExcursionW11 0 (1 / 2) (1 / 2) < 22354 / 100000 := by linarith
    have h1mw_pos : 0 < 1 - aff3ExcursionW11 0 (1 / 2) (1 / 2) := by linarith
    have hsq_gt : (56319 / 100000 : ℝ) ^ 2 < (aff3ExcursionW21 0 (1 / 2) (1 / 2)) ^ 2 := by nlinarith
    have hq : (56319 / 100000 : ℝ) ^ 2 / (22354 / 100000) <
        (aff3ExcursionW21 0 (1 / 2) (1 / 2)) ^ 2 / (1 - aff3ExcursionW11 0 (1 / 2) (1 / 2)) :=
      lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) h1mw_pos h1mw_hi.le)
        (div_lt_div_of_pos_right hsq_gt h1mw_pos)
    have hrho_lo : (2195 / 1000 : ℝ) < aff3ExcursionRho 0 (1 / 2) (1 / 2) := by
      unfold aff3ExcursionRho
      have hnum : (2195 / 1000 : ℝ) < (77646 / 100000 : ℝ) + (56319 / 100000) ^ 2 / (22354 / 100000) := by norm_num
      linarith
    exact ⟨by linarith, hrho_lo⟩
  exact ⟨hTRUE_half, hSHIFT_half⟩

private theorem excursion_part3_v2_half_w11 :
    aff3ExcursionW11 2 (1 / 2) (1 / 2) < 39 / 100 ∧
    aff3ExcursionRho 2 (1 / 2) (1 / 2) < 518 / 1000 ∧
    ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 →
      fracDualWalkExcursionOp 2 (1 / 2) (1 / 2) 1 (fun _ _ => 1) a b < 964 / 1000 := by
  rcases aff3_w_half_exact_w11 with ⟨hP0_half, hP1_half, _, ⟨h2h_sq, _, h2h_lo, h2h_hi, h3h_lo, h3h_hi⟩, hWe_half_exact⟩
  have h2h_pos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hW := hWe_half_exact 2
  have hWe_lo : (49487 / 100000 : ℝ) < aff3ExcursionWEven 2 (1 / 2) (1 / 2) := by
    rw [hW.1, h2h_sq]; nlinarith [h3h_lo]
  have hWe_hi : aff3ExcursionWEven 2 (1 / 2) (1 / 2) < 49488 / 100000 := by
    rw [hW.1, h2h_sq]; nlinarith [h3h_hi]
  have h2h_3 : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 3 = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [pow_succ, h2h_sq]
  have hWo_lo : (17496 / 100000 : ℝ) < aff3ExcursionWOdd 2 (1 / 2) (1 / 2) := by
    rw [hW.2, h2h_3, lt_div_iff₀ (by positivity : 0 < 2 * (2 : ℝ) ^ (1 / 2 : ℝ))]; nlinarith [h2h_hi, h3h_lo]
  have hWo_hi : aff3ExcursionWOdd 2 (1 / 2) (1 / 2) < 17497 / 100000 := by
    rw [hW.2, h2h_3, div_lt_iff₀ (by positivity : 0 < 2 * (2 : ℝ) ^ (1 / 2 : ℝ))]; nlinarith [h2h_lo, h3h_hi]
  have hw11_lo : (38823 / 100000 : ℝ) < aff3ExcursionW11 2 (1 / 2) (1 / 2) := by
    unfold aff3ExcursionW11; rw [hP0_half, hP1_half]; linarith
  have hw11_hi : aff3ExcursionW11 2 (1 / 2) (1 / 2) < 38825 / 100000 := by
    unfold aff3ExcursionW11; rw [hP0_half, hP1_half]; linarith
  have hw21_hi : aff3ExcursionW21 2 (1 / 2) (1 / 2) < 28161 / 100000 := by
    unfold aff3ExcursionW21; rw [hP0_half, hP1_half]; linarith
  have hpos2 := aff3Excursion_pos_and_identities_w11 2 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hw21_pos : 0 < aff3ExcursionW21 2 (1 / 2) (1 / 2) := hpos2.2.2.2.2.2.1
  have h1mw_lo : (61175 / 100000 : ℝ) < 1 - aff3ExcursionW11 2 (1 / 2) (1 / 2) := by linarith
  have hsq_lt : (aff3ExcursionW21 2 (1 / 2) (1 / 2)) ^ 2 < (28161 / 100000 : ℝ) ^ 2 := by nlinarith [hw21_pos, hw21_hi]
  have hq : (aff3ExcursionW21 2 (1 / 2) (1 / 2)) ^ 2 / (1 - aff3ExcursionW11 2 (1 / 2) (1 / 2)) <
      (28161 / 100000 : ℝ) ^ 2 / (61175 / 100000) :=
    lt_of_lt_of_le (div_lt_div_of_pos_right hsq_lt (by linarith))
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) h1mw_lo.le)
  have hrho_hi : aff3ExcursionRho 2 (1 / 2) (1 / 2) < 518 / 1000 := by
    unfold aff3ExcursionRho
    have hnum : (38825 / 100000 : ℝ) + (28161 / 100000) ^ 2 / (61175 / 100000) < 518 / 1000 := by norm_num
    linarith
  have hrow_lt : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 →
      fracDualWalkExcursionOp 2 (1 / 2) (1 / 2) 1 (fun _ _ => 1) a b < 964 / 1000 := by
    intro a b ha hb
    have hcos1 : ∀ (ψ : ZMod (3 ^ 1) → ZMod (3 ^ 1) → ℝ) (x y : ZMod 3),
        cosetSumAff3 1 ψ x y = ψ x y := by
      intro ψ x y; unfold cosetSumAff3
      have hfilt : ∀ z : ZMod 3,
          (Finset.univ : Finset (ZMod (3 ^ 1))).filter (fun u => ((u.val : ℕ) : ZMod 3) = z) = {z} := by
        intro z; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; exact (ZMod.natCast_zmod_val (u : ZMod 3)).symm.trans h
        · intro h; rw [h]; exact ZMod.natCast_zmod_val z
      rw [hfilt x, hfilt y, Finset.sum_singleton, Finset.sum_singleton]
    rw [← hcos1 (fracDualWalkExcursionOp 2 (1 / 2) (1 / 2) 1 (fun _ _ => 1)) a b]
    have hr1 := (excursion_part1_w11 2 1 le_rfl (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith)).1 (fun _ _ => 1) a b ha hb
    rw [hr1]
    have hsum_one :
        ∑ a' ∈ ({1, 2} : Finset (ZMod 3)), ∑ b' ∈ ({1, 2} : Finset (ZMod 3)),
          aff3ExcursionColVec 2 (1 / 2) (1 / 2) a' * cosetSumAff3 1 (fun _ _ => 1) a' b' =
        2 * (1 - aff3ExcursionW11 2 (1 / 2) (1 / 2) + aff3ExcursionW21 2 (1 / 2) (1 / 2)) /
          (1 - aff3ExcursionW11 2 (1 / 2) (1 / 2)) := by
      simp_rw [hcos1]
      rw [Finset.sum_pair (by decide : (1 : ZMod 3) ≠ 2)]
      simp only [Finset.sum_pair (by decide : (1 : ZMod 3) ≠ 2), mul_one]
      unfold aff3ExcursionColVec
      simp only [↓reduceIte, show (2 : ZMod 3) ≠ 1 by decide]
      have h1mw_ne : 1 - aff3ExcursionW11 2 (1 / 2) (1 / 2) ≠ 0 := by linarith
      field_simp [h1mw_ne]; ring
    rw [hsum_one]
    have hEv2 : Even (2 : ℕ) := ⟨1, rfl⟩
    have hu_le : aff3ExcursionRowVec 2 (1 / 2) (1 / 2) a b ≤ aff3ExcursionWEven 2 (1 / 2) (1 / 2) * (2 / 3) := by
      unfold aff3ExcursionRowVec
      rw [hP0_half, hP1_half]; simp only [hEv2, ↓reduceIte]
      split_ifs <;> linarith [hWe_lo, hWo_hi]
    have hu_nn : 0 ≤ aff3ExcursionRowVec 2 (1 / 2) (1 / 2) a b := by
      have hP0 := hpos2.1; have hP1 := hpos2.2.1; have hWe := hpos2.2.2.1; have hWo := hpos2.2.2.2.1
      unfold aff3ExcursionRowVec; simp only [hEv2, ↓reduceIte]
      split_ifs <;> positivity
    have hfac_lt :
        2 * (1 - aff3ExcursionW11 2 (1 / 2) (1 / 2) + aff3ExcursionW21 2 (1 / 2) (1 / 2)) /
          (1 - aff3ExcursionW11 2 (1 / 2) (1 / 2)) <
        2 * (1 - (38823 / 100000 : ℝ) + 28161 / 100000) / (61175 / 100000) := by
      have hnum_lt : 2 * (1 - aff3ExcursionW11 2 (1 / 2) (1 / 2) + aff3ExcursionW21 2 (1 / 2) (1 / 2)) <
          2 * (1 - (38823 / 100000 : ℝ) + 28161 / 100000) := by linarith
      exact lt_of_lt_of_le (div_lt_div_of_pos_right hnum_lt (by linarith))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1mw_lo.le)
    have hfac_pos : 0 < 2 * (1 - aff3ExcursionW11 2 (1 / 2) (1 / 2) + aff3ExcursionW21 2 (1 / 2) (1 / 2)) /
        (1 - aff3ExcursionW11 2 (1 / 2) (1 / 2)) := div_pos (by linarith) (by linarith)
    have hprod_lt :
        aff3ExcursionRowVec 2 (1 / 2) (1 / 2) a b *
          (2 * (1 - aff3ExcursionW11 2 (1 / 2) (1 / 2) + aff3ExcursionW21 2 (1 / 2) (1 / 2)) /
            (1 - aff3ExcursionW11 2 (1 / 2) (1 / 2))) <
        ((49488 / 100000 : ℝ) * (2 / 3)) * (2 * (1 - (38823 / 100000 : ℝ) + 28161 / 100000) / (61175 / 100000)) := by
      have hu_lt : aff3ExcursionRowVec 2 (1 / 2) (1 / 2) a b < (49488 / 100000 : ℝ) * (2 / 3) := by linarith
      exact mul_lt_mul'' hu_lt hfac_lt hu_nn hfac_pos.le
    have hnum : ((49488 / 100000 : ℝ) * (2 / 3)) *
        (2 * (1 - (38823 / 100000 : ℝ) + 28161 / 100000) / (61175 / 100000)) < 964 / 1000 := by norm_num
    linarith
  exact ⟨by linarith, hrho_hi, hrow_lt⟩

private theorem chasm34_ab_bounds_w11 :
    (227950 / 100000 : ℝ) < (3 : ℝ) ^ (3 / 4 : ℝ) ∧
    (3 : ℝ) ^ (3 / 4 : ℝ) < 227951 / 100000 ∧
    (168179 / 100000 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) ∧
    (2 : ℝ) ^ (3 / 4 : ℝ) < 168180 / 100000 ∧
    (91161 / 100000 : ℝ) < 1 - 1 / (4 * ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 2) ∧
    1 - 1 / (4 * ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 2) < 91162 / 100000 := by
  set a : ℝ := (3 : ℝ) ^ (3 / 4 : ℝ)
  set b : ℝ := (2 : ℝ) ^ (3 / 4 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have ha4 : a ^ 4 = 27 := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hb4 : b ^ 4 = 8 := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hpow4_lt : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 4 < y ^ 4 → x < y := by
    intro x y hx hy hlt
    by_contra hge; push Not at hge
    have : y ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ hy hge 4
    linarith
  have ha_lo : (227950 / 100000 : ℝ) < a :=
    hpow4_lt _ _ (by norm_num) ha_pos.le (by rw [ha4]; norm_num)
  have ha_hi : a < 227951 / 100000 :=
    hpow4_lt _ _ ha_pos.le (by norm_num) (by rw [ha4]; norm_num)
  have hb_lo : (168179 / 100000 : ℝ) < b :=
    hpow4_lt _ _ (by norm_num) hb_pos.le (by rw [hb4]; norm_num)
  have hb_hi : b < 168180 / 100000 :=
    hpow4_lt _ _ hb_pos.le (by norm_num) (by rw [hb4]; norm_num)
  have hden_lo : (91161 / 100000 : ℝ) < 1 - 1 / (4 * b ^ 2) := by
    have h4b2 : (4 * (168179 / 100000 : ℝ) ^ 2) < 4 * b ^ 2 := by nlinarith [hb_lo]
    have hinv : 1 / (4 * b ^ 2) < 1 / (4 * (168179 / 100000 : ℝ) ^ 2) :=
      one_div_lt_one_div_of_lt (by norm_num) h4b2
    have hnum : (91161 / 100000 : ℝ) < 1 - 1 / (4 * (168179 / 100000 : ℝ) ^ 2) := by norm_num
    linarith
  have hden_hi : 1 - 1 / (4 * b ^ 2) < 91162 / 100000 := by
    have h4b2 : 4 * b ^ 2 < 4 * (168180 / 100000 : ℝ) ^ 2 := by nlinarith [hb_pos, hb_hi]
    have hinv : 1 / (4 * (168180 / 100000 : ℝ) ^ 2) < 1 / (4 * b ^ 2) :=
      one_div_lt_one_div_of_lt (by positivity) h4b2
    have hnum : 1 - 1 / (4 * (168180 / 100000 : ℝ) ^ 2) < 91162 / 100000 := by norm_num
    linarith
  exact ⟨ha_lo, ha_hi, hb_lo, hb_hi, hden_lo, hden_hi⟩

private theorem chasm34_true_w11 :
    aff3ExcursionW11 1 (1 / 2) (3 / 4) < 57 / 100 ∧
    aff3ExcursionRho 1 (1 / 2) (3 / 4) < 932 / 1000 := by
  rcases aff3_w_half_exact_w11 with ⟨hP0_half, hP1_half, hWe_exact, _, _⟩
  rcases chasm34_ab_bounds_w11 with ⟨_, ha_hi, hb_lo, _, hden_lo, _⟩
  have hb_pos : 0 < (2 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hW1 := hWe_exact 1 (3 / 4)
  have hWe1_hi : aff3ExcursionWEven 1 (1 / 2) (3 / 4) < 74345 / 100000 := by
    rw [hW1.1, pow_one]
    have hden1_lo : (2 * (168179 / 100000 : ℝ) * (91161 / 100000)) <
        2 * (2 : ℝ) ^ (3 / 4 : ℝ) * (1 - 1 / (4 * ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 2)) :=
      mul_lt_mul'' (by linarith) hden_lo (by norm_num) (by norm_num)
    rw [div_lt_iff₀ (by linarith)]
    calc (3 : ℝ) ^ (3 / 4 : ℝ) < 227951 / 100000 := ha_hi
      _ ≤ (74345 / 100000) * (2 * (168179 / 100000) * (91161 / 100000)) := by norm_num
      _ < _ := by linarith
  have hWo1_hi : aff3ExcursionWOdd 1 (1 / 2) (3 / 4) < 22104 / 100000 := by
    rw [hW1.2, div_lt_iff₀ (by positivity : 0 < 2 * (2 : ℝ) ^ (3 / 4 : ℝ))]
    calc aff3ExcursionWEven 1 (1 / 2) (3 / 4) < 74345 / 100000 := hWe1_hi
      _ ≤ (22104 / 100000) * (2 * (168179 / 100000)) := by norm_num
      _ < _ := by linarith
  have hw11_1_hi : aff3ExcursionW11 1 (1 / 2) (3 / 4) < 56932 / 100000 := by
    unfold aff3ExcursionW11; rw [hP0_half, hP1_half]; linarith
  have hw21_1_hi : aff3ExcursionW21 1 (1 / 2) (3 / 4) < 39518 / 100000 := by
    unfold aff3ExcursionW21; rw [hP0_half, hP1_half]; linarith
  have hpos1_34 := aff3Excursion_pos_and_identities_w11 1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hw21_1_pos : 0 < aff3ExcursionW21 1 (1 / 2) (3 / 4) := hpos1_34.2.2.2.2.2.1
  have h1mw1_lo : (43068 / 100000 : ℝ) < 1 - aff3ExcursionW11 1 (1 / 2) (3 / 4) := by linarith
  have hsq1 : (aff3ExcursionW21 1 (1 / 2) (3 / 4)) ^ 2 < (39518 / 100000 : ℝ) ^ 2 := by
    rw [sq, sq]; exact mul_lt_mul'' hw21_1_hi hw21_1_hi hw21_1_pos.le hw21_1_pos.le
  have hq1 : (aff3ExcursionW21 1 (1 / 2) (3 / 4)) ^ 2 / (1 - aff3ExcursionW11 1 (1 / 2) (3 / 4)) <
      (39518 / 100000 : ℝ) ^ 2 / (43068 / 100000) :=
    lt_of_lt_of_le (div_lt_div_of_pos_right hsq1 (by linarith))
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) h1mw1_lo.le)
  have hrho1_hi : aff3ExcursionRho 1 (1 / 2) (3 / 4) < 932 / 1000 := by
    unfold aff3ExcursionRho
    have hnum' : (56932 / 100000 : ℝ) + (39518 / 100000) ^ 2 / (43068 / 100000) < 932 / 1000 := by norm_num
    linarith
  exact ⟨by linarith, hrho1_hi⟩

private theorem chasm34_shift_w11 :
    aff3ExcursionW11 0 (1 / 2) (3 / 4) < 96 / 100 ∧
    113 / 10 < aff3ExcursionRho 0 (1 / 2) (3 / 4) := by
  rcases aff3_w_half_exact_w11 with ⟨hP0_half, hP1_half, hWe_exact, _, _⟩
  rcases chasm34_ab_bounds_w11 with ⟨ha_lo, ha_hi, hb_lo, hb_hi, hden_lo, hden_hi⟩
  have hb_pos : 0 < (2 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hW0 := hWe_exact 0 (3 / 4)
  have hWe0_lo : (125024 / 100000 : ℝ) < aff3ExcursionWEven 0 (1 / 2) (3 / 4) := by
    rw [hW0.1, pow_zero, mul_one, lt_div_iff₀ (by linarith)]
    calc (125024 / 100000 : ℝ) * (2 * (1 - 1 / (4 * ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 2)))
        < (125024 / 100000) * (2 * (91162 / 100000)) := by linarith
      _ ≤ 227950 / 100000 := by norm_num
      _ < _ := ha_lo
  have hWe0_hi : aff3ExcursionWEven 0 (1 / 2) (3 / 4) < 125040 / 100000 := by
    rw [hW0.1, pow_zero, mul_one, div_lt_iff₀ (by linarith)]
    calc (3 : ℝ) ^ (3 / 4 : ℝ) < 227951 / 100000 := ha_hi
      _ ≤ (125040 / 100000) * (2 * (91161 / 100000)) := by norm_num
      _ < _ := by linarith
  have hWo0_lo : (37169 / 100000 : ℝ) < aff3ExcursionWOdd 0 (1 / 2) (3 / 4) := by
    rw [hW0.2, lt_div_iff₀ (by positivity : 0 < 2 * (2 : ℝ) ^ (3 / 4 : ℝ))]
    calc (37169 / 100000 : ℝ) * (2 * (2 : ℝ) ^ (3 / 4 : ℝ))
        < (37169 / 100000) * (2 * (168180 / 100000)) := by linarith
      _ ≤ 125024 / 100000 := by norm_num
      _ < _ := hWe0_lo
  have hWo0_hi : aff3ExcursionWOdd 0 (1 / 2) (3 / 4) < 37180 / 100000 := by
    rw [hW0.2, div_lt_iff₀ (by positivity : 0 < 2 * (2 : ℝ) ^ (3 / 4 : ℝ))]
    calc aff3ExcursionWEven 0 (1 / 2) (3 / 4) < 125040 / 100000 := hWe0_hi
      _ ≤ (37180 / 100000) * (2 * (168179 / 100000)) := by norm_num
      _ < _ := by linarith
  have hw11_0_lo : (95739 / 100000 : ℝ) < aff3ExcursionW11 0 (1 / 2) (3 / 4) := by
    unfold aff3ExcursionW11; rw [hP0_half, hP1_half]; linarith
  have hw11_0_hi : aff3ExcursionW11 0 (1 / 2) (3 / 4) < 95760 / 100000 := by
    unfold aff3ExcursionW11; rw [hP0_half, hP1_half]; linarith
  have hw21_0_lo : (66454 / 100000 : ℝ) < aff3ExcursionW21 0 (1 / 2) (3 / 4) := by
    unfold aff3ExcursionW21; rw [hP0_half, hP1_half]; linarith
  have h1mw0_pos : 0 < 1 - aff3ExcursionW11 0 (1 / 2) (3 / 4) := by linarith
  have h1mw0_hi : 1 - aff3ExcursionW11 0 (1 / 2) (3 / 4) < 4261 / 100000 := by linarith
  have hsq0 : (66454 / 100000 : ℝ) ^ 2 < (aff3ExcursionW21 0 (1 / 2) (3 / 4)) ^ 2 := by
    rw [sq, sq]; exact mul_lt_mul'' hw21_0_lo hw21_0_lo (by norm_num) (by norm_num)
  have hq0 : (66454 / 100000 : ℝ) ^ 2 / (4261 / 100000) <
      (aff3ExcursionW21 0 (1 / 2) (3 / 4)) ^ 2 / (1 - aff3ExcursionW11 0 (1 / 2) (3 / 4)) :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) h1mw0_pos h1mw0_hi.le)
      (div_lt_div_of_pos_right hsq0 h1mw0_pos)
  have hrho0_lo : (113 / 10 : ℝ) < aff3ExcursionRho 0 (1 / 2) (3 / 4) := by
    unfold aff3ExcursionRho
    have hnum : (113 / 10 : ℝ) < (95739 / 100000 : ℝ) + (66454 / 100000) ^ 2 / (4261 / 100000) := by norm_num
    linarith
  exact ⟨by linarith, hrho0_lo⟩

private theorem excursion_part3_chasm34_w11 :
    aff3ExcursionW11 1 (1 / 2) (3 / 4) < 57 / 100 ∧
    aff3ExcursionW11 0 (1 / 2) (3 / 4) < 96 / 100 ∧
    aff3ExcursionRho 1 (1 / 2) (3 / 4) < 932 / 1000 ∧
    113 / 10 < aff3ExcursionRho 0 (1 / 2) (3 / 4) ∧
    12 * aff3ExcursionRho 1 (1 / 2) (3 / 4) < aff3ExcursionRho 0 (1 / 2) (3 / 4) :=
  ⟨chasm34_true_w11.1, chasm34_shift_w11.1, chasm34_true_w11.2, chasm34_shift_w11.2,
    by linarith [chasm34_true_w11.2, chasm34_shift_w11.2]⟩

private theorem excursion_part3_w11 :
    (aff3ExcursionW11 1 (1 / 2) (1 / 2) < 55 / 100 ∧
      aff3ExcursionRho 1 (1 / 2) (1 / 2) < 901 / 1000) ∧
    (aff3ExcursionW11 2 (1 / 2) (1 / 2) < 39 / 100 ∧
      aff3ExcursionRho 2 (1 / 2) (1 / 2) < 518 / 1000 ∧
      ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 →
        fracDualWalkExcursionOp 2 (1 / 2) (1 / 2) 1 (fun _ _ => 1) a b < 964 / 1000) ∧
    (aff3ExcursionW11 0 (1 / 2) (1 / 2) < 78 / 100 ∧
      2195 / 1000 < aff3ExcursionRho 0 (1 / 2) (1 / 2)) ∧
    (aff3ExcursionW11 1 (1 / 2) (3 / 4) < 57 / 100 ∧
      aff3ExcursionW11 0 (1 / 2) (3 / 4) < 96 / 100 ∧
      aff3ExcursionRho 1 (1 / 2) (3 / 4) < 932 / 1000 ∧
      113 / 10 < aff3ExcursionRho 0 (1 / 2) (3 / 4) ∧
      12 * aff3ExcursionRho 1 (1 / 2) (3 / 4) < aff3ExcursionRho 0 (1 / 2) (3 / 4)) :=
  ⟨excursion_part3_true_shift_half_w11.1, excursion_part3_v2_half_w11,
    excursion_part3_true_shift_half_w11.2, excursion_part3_chasm34_w11⟩

/-- **EXACT RANK-`1` `{v_3(β) = 0}` EXCURSION SCHUR OPERATOR, ALL-`m ≥ 1` SPECTRAL `m`-INVARIANCE, UNIVERSAL SHARPENING, AND `12×` PHASE CHASM (`[JK1B]` + `[JL1C]`)**:
1. **Exact ALL-`m ≥ 1` Rank-`1` Coset-Projected Schur Complement**:
   For EVERY `v_min`, `m ≥ 1`, `p ∈ (0, 1)`, `γ ≥ 0` with `w_11 < 1`, every `φ`, and every `(a, b) ∈ B_1`:
   `cosetSumAff3 m (fracDualWalkExcursionOp v_min p γ m φ) a b = aff3ExcursionRowVec v_min p γ a b * ∑ a' ∈ {1, 2}, ∑ b' ∈ {1, 2}, aff3ExcursionColVec v_min p γ a' * cosetSumAff3 m φ a' b'`,
   specializing at `m = 1` to exact rank-`1` `E_B^{(1)} u_B = ρ(E_B) • u_B` and exact row sums
   `E_B^{(1)}(1)(a, b) = 2 * u_B(a, b) * (1 - w_11 + w_21) / (1 - w_11)`.
2. **EXACT ALL-`m ≥ 1` `m`-INVARIANT SPECTRUM & POSITIVE WEIGHTED `L^1` CONTRACTION**:
   For EVERY `m ≥ 1`, `φ`, and `k : ℕ`, with strictly positive weight `V_m(α) = v_B(α mod 3) > 0` on `B_m`:
   `∑_{α ∈ U_m, β ∈ B_m} V_m(α) · ((E_B^{(m)}(γ))^k φ)(α, β) = ρ(E_B(γ))^k · ∑_{α ∈ U_m, β ∈ B_m} V_m(α) · φ(α, β)`,
   so **EVERY nonnegative nonzero eigenfunction `E_B^{(m)}(γ) φ = λ • φ` on `B_m` at ANY level `m ≥ 1` MUST have `λ = aff3ExcursionRho v_min p γ`**!
3. **UNIVERSAL SHARPENING IDENTITY**:
   `1 - ρ(E_B) = (1 - Φ) * (1 - w_11 + w_21) / (1 - w_11)`:
   whenever `w_11 < 1`, `Φ < 1 ⇒ ρ(E_B) < Φ < 1` strictly (ALL `γ ∈ (0, 1)` on `TRUE`, ALL `γ > 0` on `V ≥ 2`)
   and `1 < Φ ⇒ 1 < Φ < ρ(E_B)` strictly!
4. **EXACT CRITICAL `p = 1 / 2` BENCHMARKS & `γ = 3 / 4` `12×` PHASE CHASM**:
   - `TRUE (γ = 1/2)`: `w_11 < 55 / 100` & **`ρ(E_B) < 901 / 1000 < 1`**,
   - `V ≥ 2 (γ = 1/2)`: `w_11 < 39 / 100`, **`ρ(E_B) < 518 / 1000 < 1`**, AND **unweighted `L^∞` row sum `< 964 / 1000 < 1`** on `B_1`,
   - `SHIFT (γ = 1/2)`: `w_11 < 78 / 100` & **`2195 / 1000 < ρ(E_B)`**,
   - **`γ = 3/4` `12×` CHASM**: `TRUE ρ(E_B) < 932 / 1000`, `SHIFT 113 / 10 < ρ(E_B)`, and **`12 * ρ_TRUE < ρ_SHIFT`**! -/
theorem excursion_schur_operator_rank_one_all_m_invariance_and_chasm :
    (∀ (v_min m : ℕ), 1 ≤ m → ∀ {p γ : ℝ}, 0 < p → p < 1 → 0 ≤ γ →
      aff3ExcursionW11 v_min p γ < 1 →
      (∀ (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (a b : ZMod 3), a ≠ 0 → b ≠ 0 →
        cosetSumAff3 m (fracDualWalkExcursionOp v_min p γ m φ) a b =
          aff3ExcursionRowVec v_min p γ a b *
            ∑ a' ∈ ({1, 2} : Finset (ZMod 3)), ∑ b' ∈ ({1, 2} : Finset (ZMod 3)),
              aff3ExcursionColVec v_min p γ a' * cosetSumAff3 m φ a' b') ∧
      (∀ (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (k : ℕ),
        let Um : Finset (ZMod (3 ^ m)) := Finset.univ.filter (fun α => ((α.val : ℕ) : ZMod 3) ≠ 0)
        let Bm : Finset (ZMod (3 ^ m)) := Finset.univ.filter (fun β => ((β.val : ℕ) : ZMod 3) ≠ 0)
        let V : ZMod (3 ^ m) → ℝ := fun α => aff3ExcursionColVec v_min p γ ((α.val : ℕ) : ZMod 3)
        (∀ α ∈ Um, 0 < V α) ∧
        ∑ α ∈ Um, ∑ β ∈ Bm, V α * ((fracDualWalkExcursionOp v_min p γ m)^[k] φ α β) =
          (aff3ExcursionRho v_min p γ) ^ k * ∑ α ∈ Um, ∑ β ∈ Bm, V α * φ α β) ∧
      (∀ (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (lam : ℝ),
        (∀ α β, ((α.val : ℕ) : ZMod 3) ≠ 0 → ((β.val : ℕ) : ZMod 3) ≠ 0 → 0 ≤ φ α β) →
        (∃ α β, ((α.val : ℕ) : ZMod 3) ≠ 0 ∧ ((β.val : ℕ) : ZMod 3) ≠ 0 ∧ 0 < φ α β) →
        (∀ α β, ((α.val : ℕ) : ZMod 3) ≠ 0 → ((β.val : ℕ) : ZMod 3) ≠ 0 →
          fracDualWalkExcursionOp v_min p γ m φ α β = lam * φ α β) →
        lam = aff3ExcursionRho v_min p γ)) ∧
    (∀ (v_min : ℕ) {p γ : ℝ}, 0 < p → p < 1 → 0 ≤ γ → aff3ExcursionW11 v_min p γ < 1 →
      (1 - aff3ExcursionRho v_min p γ =
        (1 - fracMomentPhi v_min p γ) *
          (1 - aff3ExcursionW11 v_min p γ + aff3ExcursionW21 v_min p γ) /
          (1 - aff3ExcursionW11 v_min p γ)) ∧
      (fracMomentPhi v_min p γ < 1 →
        aff3ExcursionRho v_min p γ < fracMomentPhi v_min p γ ∧ aff3ExcursionRho v_min p γ < 1) ∧
      (1 < fracMomentPhi v_min p γ →
        fracMomentPhi v_min p γ < aff3ExcursionRho v_min p γ)) ∧
    ((aff3ExcursionW11 1 (1 / 2) (1 / 2) < 55 / 100 ∧
        aff3ExcursionRho 1 (1 / 2) (1 / 2) < 901 / 1000) ∧
      (aff3ExcursionW11 2 (1 / 2) (1 / 2) < 39 / 100 ∧
        aff3ExcursionRho 2 (1 / 2) (1 / 2) < 518 / 1000 ∧
        ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 →
          fracDualWalkExcursionOp 2 (1 / 2) (1 / 2) 1 (fun _ _ => 1) a b < 964 / 1000) ∧
      (aff3ExcursionW11 0 (1 / 2) (1 / 2) < 78 / 100 ∧
        2195 / 1000 < aff3ExcursionRho 0 (1 / 2) (1 / 2)) ∧
      (aff3ExcursionW11 1 (1 / 2) (3 / 4) < 57 / 100 ∧
        aff3ExcursionW11 0 (1 / 2) (3 / 4) < 96 / 100 ∧
        aff3ExcursionRho 1 (1 / 2) (3 / 4) < 932 / 1000 ∧
        113 / 10 < aff3ExcursionRho 0 (1 / 2) (3 / 4) ∧
        12 * aff3ExcursionRho 1 (1 / 2) (3 / 4) < aff3ExcursionRho 0 (1 / 2) (3 / 4))) :=
  ⟨fun v_min m hm {_p _γ} hp0 hp1 hγ0 hw => excursion_part1_w11 v_min m hm hp0 hp1 hγ0 hw,
    fun v_min {_p _γ} hp0 hp1 hγ0 hw => excursion_part2_w11 v_min hp0 hp1 hγ0 hw,
    excursion_part3_w11⟩

-- ============================================================================
-- §3. `[JK1C]` `7`-PATH MULTI-PATH DUAL-WALK `SHIFT` BLOWUP (`9.23×` WAVE 6!)
-- ============================================================================

/-- Exact `7`-path positive dual-walk correction term `multiPathShiftCorr p` for `SHIFT` (`v_min = 0`):
`5` pairwise-disjoint `d = 1` paths + `2` pairwise-disjoint `d = 2` paths (`ZERO` Fourier!). -/
noncomputable def multiPathShiftCorr (p : ℝ) : ℝ :=
  (54 * p ^ 6 * (1 - p) ^ 8 + 54 * p ^ 6 * (1 - p) ^ 12 +
    486 * p ^ 8 * (1 - p) ^ 10 + 324 * p ^ 8 * (1 - p) ^ 12) / (1 - (1 - p) ^ 2)

private theorem zmod_proj_dyadic_w11 (m : ℕ) (α' : ZMod (3 ^ (m + 1))) (a : ℤ) (k : ℕ)
    (heq : (2 : ZMod (3 ^ (m + 1))) ^ k * α' = (a : ZMod (3 ^ (m + 1)))) :
    ((α'.val : ℕ) : ZMod (3 ^ m)) = (a : ZMod (3 ^ m)) * (inv2ModThreePow m) ^ k := by
  have h3dvd : 3 ^ m ∣ 3 ^ (m + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ m)
  have hcast := congrArg (ZMod.castHom h3dvd (ZMod (3 ^ m))) heq
  rw [map_mul, map_pow, map_ofNat, map_intCast] at hcast
  have hα_cast : ZMod.castHom h3dvd (ZMod (3 ^ m)) α' = ((α'.val : ℕ) : ZMod (3 ^ m)) := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [hα_cast] at hcast
  have h2i : (inv2ModThreePow m) ^ k * (2 : ZMod (3 ^ m)) ^ k = 1 := by
    rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
  have hres := congrArg ((inv2ModThreePow m) ^ k * ·) hcast
  rw [← mul_assoc, h2i, one_mul, mul_comm] at hres
  exact hres

private theorem zmod_div3_of_eq_three_mul_add_one_w11 (m : ℕ) (c : ZMod (3 ^ (m + 1)))
    (a : ℤ) (k : ℕ)
    (heq : (2 : ZMod (3 ^ (m + 1))) ^ k * c = ((3 * a + 2 ^ k : ℤ) : ZMod (3 ^ (m + 1)))) :
    c.val % 3 = 1 ∧
      ((c.val / 3 : ℕ) : ZMod (3 ^ m)) = (a : ZMod (3 ^ m)) * (inv2ModThreePow m) ^ k := by
  have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [h3p]; exact dvd_mul_right 3 _
  -- Step 1: c.val % 3 = 1 by projecting to ZMod 3!
  have hcmod : c.val % 3 = 1 := by
    have hcast := congrArg (ZMod.castHom h3dvd (ZMod 3)) heq
    rw [map_mul, map_pow, map_ofNat, map_intCast] at hcast
    have hc_cast : ZMod.castHom h3dvd (ZMod 3) c = ((c.val : ℕ) : ZMod 3) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [hc_cast] at hcast
    have hrhs : ((3 * a + 2 ^ k : ℤ) : ZMod 3) = (2 : ZMod 3) ^ k := by
      push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring
    rw [hrhs] at hcast
    have hunit : (2 : ZMod 3) ^ k * (2 : ZMod 3) ^ k = 1 := by
      rw [← mul_pow, show (2 : ZMod 3) * 2 = 1 by decide, one_pow]
    have h1 := congrArg ((2 : ZMod 3) ^ k * ·) hcast
    rw [← mul_assoc, hunit, one_mul] at h1
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_natCast, show (1 : ZMod 3).val = 1 by decide] at hv
    exact hv
  -- Step 2: 3 * (2^k * q - a) = 0 in ZMod (3^(m+1)) ⇒ 2^k * q = a in ZMod (3^m)!
  set q : ℕ := c.val / 3
  have hc_decomp : c = ((3 * q + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
    have hdm : 3 * q + 1 = c.val := by dsimp only [q]; omega
    rw [hdm, ZMod.natCast_zmod_val]
  have h3zero : (((3 * ((2 : ℤ) ^ k * (q : ℤ) - a)) : ℤ) : ZMod (3 ^ (m + 1))) = 0 := by
    push_cast
    have h1 : (2 : ZMod (3 ^ (m + 1))) ^ k * (3 * (q : ZMod (3 ^ (m + 1))) + 1) =
        3 * (a : ZMod (3 ^ (m + 1))) + (2 : ZMod (3 ^ (m + 1))) ^ k := by
      have hL : ((3 * q + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
          3 * (q : ZMod (3 ^ (m + 1))) + 1 := by push_cast; rfl
      have hR : ((3 * a + 2 ^ k : ℤ) : ZMod (3 ^ (m + 1))) =
          3 * (a : ZMod (3 ^ (m + 1))) + (2 : ZMod (3 ^ (m + 1))) ^ k := by push_cast; rfl
      rw [hc_decomp, hL, hR] at heq; exact heq
    linear_combination h1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3zero
  have hdvd_nat : 3 ^ (m + 1) ∣ Int.natAbs (3 * ((2 : ℤ) ^ k * (q : ℤ) - a)) :=
    Int.natCast_dvd.mp h3zero
  rw [Int.natAbs_mul, show (3 : ℤ).natAbs = 3 by decide, h3p] at hdvd_nat
  have hdvd_m : 3 ^ m ∣ Int.natAbs ((2 : ℤ) ^ k * (q : ℤ) - a) :=
    (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hdvd_nat
  have hzero_m : ((((2 : ℤ) ^ k * (q : ℤ) - a) : ℤ) : ZMod (3 ^ m)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact Int.natCast_dvd.mpr hdvd_m
  have hmul_m : (2 : ZMod (3 ^ m)) ^ k * (q : ZMod (3 ^ m)) = (a : ZMod (3 ^ m)) := by
    push_cast at hzero_m; exact sub_eq_zero.mp hzero_m
  have h2i : (inv2ModThreePow m) ^ k * (2 : ZMod (3 ^ m)) ^ k = 1 := by
    rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
  have hres := congrArg ((inv2ModThreePow m) ^ k * ·) hmul_m
  rw [← mul_assoc, h2i, one_mul, mul_comm] at hres
  exact ⟨hcmod, hres⟩

/-- **GENERALIZED SUMMED-`k` `{β = 0}` LOWER BOUND (`[JK1C]`, ALL `p ∈ (0, 1)`, ALL `s ≤ 2 · 3^N`)**:
Summing over ALL `2 · 3^N` diagonal pairs `(k, (k + s) mod 2 · 3^N)` at `α = 2^{-s}, β = 0` yields
`(3 p^2 (1 - p)^s / (1 - (1 - p)^2)) · E_N ≤ B_{N + 1}^{(SHIFT)}(2^{-s}, 0)`
via the exact `1`-line positive periodic-excess identity
`r^s (1 - r^{2M - 2s}) + r^{M - s} (1 - r^{2s}) = r^s (1 - r^M)^2 + r^{M - s} (1 - r^M) (1 + r^{2s})`! -/
theorem shift_beta0_inv2_pow_summed_lb {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (N s : ℕ)
    (hs : s ≤ 2 * 3 ^ N) :
    (3 * p ^ 2 * (1 - p) ^ s / (1 - (1 - p) ^ 2)) * vMinSyrL2P 0 p N ≤
      affineCorrB 0 p (N + 1) ((inv2ModThreePow (N + 1)) ^ s) 0 := by
  have hrec := exact_dual_affine_walk_recursion hp0 hp1
  have hBnn := hrec.1
  have hB10 := hrec.2.1
  have hw_pos := (hrec.2.2.2.1 N).1
  have hstep := hrec.2.2.2.2.1 0 N ((inv2ModThreePow (N + 1)) ^ s) 0
  set r : ℝ := 1 - p
  set M : ℕ := 2 * 3 ^ N
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have h1mrM_pos : 0 < 1 - r ^ M := by
    have : r ^ M < 1 := pow_lt_one₀ hr0.le hr1 hM_pos.ne'; linarith
  have h1mr2_pos : 0 < 1 - r ^ 2 := by
    have : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide); linarith
  have h2M : (2 : ZMod (3 ^ (N + 1))) ^ M = 1 := by
    dsimp only [M]
    have h := two_pow_three_pow_eq_neg_one N
    calc (2 : ZMod (3 ^ (N + 1))) ^ (2 * 3 ^ N)
        = ((2 : ZMod (3 ^ (N + 1))) ^ (3 ^ N)) ^ 2 := by rw [mul_comm, pow_mul]
      _ = (-1) ^ 2 := by rw [h]
      _ = 1 := by norm_num
  have hterm_nn : ∀ j j' : ℕ,
      0 ≤ (let α' := (inv2ModThreePow (N + 1)) ^ s * (2 : ZMod (3 ^ (N + 1))) ^ j' *
              (inv2ModThreePow (N + 1)) ^ j
           let c := α' + (2 : ZMod (3 ^ (N + 1))) ^ (0 + j') * (0 : ZMod (3 ^ (N + 1)))
           if c.val % 3 = 1 then
             dualWalkWeight p N j * dualWalkWeight p N j' *
               affineCorrB 0 p N ((α'.val : ℕ) : ZMod (3 ^ N)) ((c.val / 3 : ℕ) : ZMod (3 ^ N))
           else 0) := by
    intro j j'; dsimp only; split_ifs
    · exact mul_nonneg (mul_nonneg (hw_pos j).le (hw_pos j').le) (hBnn _ _ _ _)
    · exact le_rfl
  -- Keep j' = (k + s) % M for each k ∈ range M!
  have hpick :
      ∑ k ∈ Finset.range M,
        dualWalkWeight p N k * dualWalkWeight p N ((k + s) % M) * vMinSyrL2P 0 p N ≤
      ∑ j ∈ Finset.range M, ∑ j' ∈ Finset.range M,
        let α' := (inv2ModThreePow (N + 1)) ^ s * (2 : ZMod (3 ^ (N + 1))) ^ j' *
          (inv2ModThreePow (N + 1)) ^ j
        let c := α' + (2 : ZMod (3 ^ (N + 1))) ^ (0 + j') * (0 : ZMod (3 ^ (N + 1)))
        if c.val % 3 = 1 then
          dualWalkWeight p N j * dualWalkWeight p N j' *
            affineCorrB 0 p N ((α'.val : ℕ) : ZMod (3 ^ N)) ((c.val / 3 : ℕ) : ZMod (3 ^ N))
        else 0 := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_mod : (k + s) % M ∈ Finset.range M := Finset.mem_range.mpr (Nat.mod_lt _ hM_pos)
    refine le_trans ?_ (Finset.single_le_sum (fun j' _ => hterm_nn k j') hk_mod)
    dsimp only
    have h2pow_mod : (2 : ZMod (3 ^ (N + 1))) ^ ((k + s) % M) = (2 : ZMod (3 ^ (N + 1))) ^ (k + s) := by
      conv_rhs => rw [← Nat.mod_add_div (k + s) M]
      rw [pow_add (2 : ZMod (3 ^ (N + 1))), pow_mul, h2M, one_pow, mul_one]
    have hα'_eq : (inv2ModThreePow (N + 1)) ^ s * (2 : ZMod (3 ^ (N + 1))) ^ ((k + s) % M) *
        (inv2ModThreePow (N + 1)) ^ k = 1 := by
      rw [h2pow_mod, pow_add (2 : ZMod (3 ^ (N + 1))) k s]
      have h2i := two_mul_inv2ModThreePow (N + 1)
      have h2k : (2 : ZMod (3 ^ (N + 1))) ^ k * (inv2ModThreePow (N + 1)) ^ k = 1 := by
        rw [← mul_pow, h2i, one_pow]
      have h2s : (2 : ZMod (3 ^ (N + 1))) ^ s * (inv2ModThreePow (N + 1)) ^ s = 1 := by
        rw [← mul_pow, h2i, one_pow]
      calc (inv2ModThreePow (N + 1)) ^ s * ((2 : ZMod (3 ^ (N + 1))) ^ k * (2 : ZMod (3 ^ (N + 1))) ^ s) *
            (inv2ModThreePow (N + 1)) ^ k
          = ((2 : ZMod (3 ^ (N + 1))) ^ s * (inv2ModThreePow (N + 1)) ^ s) *
              ((2 : ZMod (3 ^ (N + 1))) ^ k * (inv2ModThreePow (N + 1)) ^ k) := by ring
        _ = 1 := by rw [h2s, h2k, mul_one]
    have hgt1 : 1 < 3 ^ (N + 1) := by
      have : 3 ^ 1 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
    have h1val : (1 : ZMod (3 ^ (N + 1))).val = 1 := @ZMod.val_one (3 ^ (N + 1)) ⟨hgt1⟩
    rw [hα'_eq, mul_zero, add_zero, h1val,
      show (1 / 3 : ℕ) = 0 by decide, Nat.cast_one, Nat.cast_zero, hB10]
    simp only [show 1 % 3 = 1 by decide, ↓reduceIte, le_rfl]
  -- Exact periodic-excess identity for ∑_{k < M} dualWalkWeight p N k * dualWalkWeight p N ((k + s) % M)!
  have hsum_w : p ^ 2 * r ^ s / (1 - r ^ 2) ≤
      ∑ k ∈ Finset.range M, dualWalkWeight p N k * dualWalkWeight p N ((k + s) % M) := by
    have hsplit : ∑ k ∈ Finset.range M, r ^ k * r ^ ((k + s) % M) =
        r ^ s * ∑ k ∈ Finset.range (M - s), (r ^ 2) ^ k +
        r ^ (M - s) * ∑ t ∈ Finset.range s, (r ^ 2) ^ t := by
      have hM_eq : M = (M - s) + s := (Nat.sub_add_cancel hs).symm
      conv_lhs => arg 1; rw [hM_eq]
      rw [Finset.sum_range_add]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [Nat.mod_eq_of_lt (by omega : k + s < M)]
        calc r ^ k * r ^ (k + s) = r ^ s * (r * r) ^ k := by rw [pow_add, mul_pow]; ring
          _ = r ^ s * (r ^ 2) ^ k := by rw [sq]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_range] at ht
        have hmod : (M - s + t + s) % M = t := by
          rw [show M - s + t + s = t + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        calc r ^ (M - s + t) * r ^ t = r ^ (M - s) * (r * r) ^ t := by rw [pow_add, mul_pow]; ring
          _ = r ^ (M - s) * (r ^ 2) ^ t := by rw [sq]
    have hg1 : ∑ k ∈ Finset.range (M - s), (r ^ 2) ^ k = (1 - r ^ (2 * (M - s))) / (1 - r ^ 2) := by
      rw [geom_sum_eq (ne_of_lt (pow_lt_one₀ hr0.le hr1 (by decide))), ← pow_mul]
      have h1 : r ^ 2 - 1 ≠ 0 := by linarith
      field_simp [h1, h1mr2_pos.ne']; ring
    have hg2 : ∑ t ∈ Finset.range s, (r ^ 2) ^ t = (1 - r ^ (2 * s)) / (1 - r ^ 2) := by
      rw [geom_sum_eq (ne_of_lt (pow_lt_one₀ hr0.le hr1 (by decide))), ← pow_mul]
      have h1 : r ^ 2 - 1 ≠ 0 := by linarith
      field_simp [h1, h1mr2_pos.ne']; ring
    have hexact : ∑ k ∈ Finset.range M, r ^ k * r ^ ((k + s) % M) =
        (r ^ s * (1 - r ^ M) ^ 2 + r ^ (M - s) * (1 - r ^ M) * (1 + r ^ (2 * s))) / (1 - r ^ 2) := by
      rw [hsplit, hg1, hg2]
      have hpowA : r ^ s * r ^ (2 * (M - s)) = r ^ (M - s) * r ^ M := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hpowB : r ^ (M - s) * r ^ (2 * s) = r ^ M * r ^ s := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hpowC : r ^ (M - s) * r ^ M * r ^ (2 * s) = r ^ s * r ^ (2 * M) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      have hpow2M : (r ^ M) ^ 2 = r ^ (2 * M) := by rw [← pow_mul, mul_comm]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      congr 1
      calc r ^ s * (1 - r ^ (2 * (M - s))) + r ^ (M - s) * (1 - r ^ (2 * s))
          = r ^ s - r ^ s * r ^ (2 * (M - s)) + r ^ (M - s) - r ^ (M - s) * r ^ (2 * s) := by ring
        _ = r ^ s - r ^ (M - s) * r ^ M + r ^ (M - s) - r ^ M * r ^ s := by rw [hpowA, hpowB]
        _ = r ^ s - 2 * r ^ M * r ^ s + r ^ s * r ^ (2 * M) +
            r ^ (M - s) + r ^ M * r ^ s - r ^ (M - s) * r ^ M - r ^ s * r ^ (2 * M) := by ring
        _ = r ^ s - 2 * r ^ M * r ^ s + r ^ s * (r ^ M) ^ 2 +
            r ^ (M - s) + r ^ (M - s) * r ^ (2 * s) - r ^ (M - s) * r ^ M -
            r ^ (M - s) * r ^ M * r ^ (2 * s) := by rw [hpow2M, ← hpowB, ← hpowC]
        _ = r ^ s * (1 - r ^ M) ^ 2 + r ^ (M - s) * (1 - r ^ M) * (1 + r ^ (2 * s)) := by ring
    have hpull : ∑ k ∈ Finset.range M, dualWalkWeight p N k * dualWalkWeight p N ((k + s) % M) =
        (1 - r ^ M)⁻¹ ^ 2 * p ^ 2 * ∑ k ∈ Finset.range M, r ^ k * r ^ ((k + s) % M) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by unfold dualWalkWeight; ring
    rw [hpull, hexact]
    have hge : r ^ s * (1 - r ^ M) ^ 2 ≤
        r ^ s * (1 - r ^ M) ^ 2 + r ^ (M - s) * (1 - r ^ M) * (1 + r ^ (2 * s)) := by
      have hextra : 0 ≤ r ^ (M - s) * (1 - r ^ M) * (1 + r ^ (2 * s)) := by positivity
      linarith
    have hsimp : (1 - r ^ M)⁻¹ ^ 2 * p ^ 2 * (r ^ s * (1 - r ^ M) ^ 2 / (1 - r ^ 2)) =
        p ^ 2 * r ^ s / (1 - r ^ 2) := by
      field_simp [h1mrM_pos.ne', h1mr2_pos.ne']
    rw [← hsimp]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hge h1mr2_pos.le) (by positivity)
  rw [hstep]
  have hE_nn : 0 ≤ vMinSyrL2P 0 p N := le_trans (by norm_num) ((vMinSyrL2P_mono 0 hp0 hp1).2.2 N)
  calc (3 * p ^ 2 * r ^ s / (1 - r ^ 2)) * vMinSyrL2P 0 p N
      = 3 * (p ^ 2 * r ^ s / (1 - r ^ 2) * vMinSyrL2P 0 p N) := by ring
    _ ≤ 3 * ((∑ k ∈ Finset.range M, dualWalkWeight p N k * dualWalkWeight p N ((k + s) % M)) *
          vMinSyrL2P 0 p N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_w hE_nn) (by norm_num)
    _ = 3 * ∑ k ∈ Finset.range M,
          dualWalkWeight p N k * dualWalkWeight p N ((k + s) % M) * vMinSyrL2P 0 p N := by
        rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpick (by norm_num)

private theorem dualWalkWeight_ge_raw_w11 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (N j : ℕ) :
    p * (1 - p) ^ j ≤ dualWalkWeight p N j := by
  unfold dualWalkWeight
  have hr0 : 0 < 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  have hpow : (1 - p) ^ (2 * 3 ^ N) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
  have hden_pos : 0 < 1 - (1 - p) ^ (2 * 3 ^ N) := by linarith
  have hden_le1 : 1 - (1 - p) ^ (2 * 3 ^ N) ≤ 1 := by
    have : 0 ≤ (1 - p) ^ (2 * 3 ^ N) := by positivity
    linarith
  have hinv_ge1 : 1 ≤ (1 - (1 - p) ^ (2 * 3 ^ N))⁻¹ :=
    one_le_inv₀ hden_pos |>.mpr hden_le1
  have hraw_nn : 0 ≤ p * (1 - p) ^ j := by positivity
  calc p * (1 - p) ^ j = 1 * (p * (1 - p) ^ j) := (one_mul _).symm
    _ ≤ (1 - (1 - p) ^ (2 * 3 ^ N))⁻¹ * (p * (1 - p) ^ j) := mul_le_mul_of_nonneg_right hinv_ge1 hraw_nn

private theorem shift_one_step_lb_w11 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (α β : ZMod (3 ^ (m + 1))) (j j' : ℕ) (hj : j < 2 * 3 ^ m) (hj' : j' < 2 * 3 ^ m)
    (α_next β_next : ZMod (3 ^ m))
    (hstep_eq :
      let α' := α * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
      let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ j' * β
      c.val % 3 = 1 ∧ ((α'.val : ℕ) : ZMod (3 ^ m)) = α_next ∧ ((c.val / 3 : ℕ) : ZMod (3 ^ m)) = β_next) :
    3 * p ^ 2 * (1 - p) ^ (j + j') * affineCorrB 0 p m α_next β_next ≤
      affineCorrB 0 p (m + 1) α β := by
  have hrec := exact_dual_affine_walk_recursion hp0 hp1
  have hBnn := hrec.1
  have hw_pos := (hrec.2.2.2.1 m).1
  rw [hrec.2.2.2.2.1 0 m α β]
  have hterm_nn : ∀ a b : ℕ,
      0 ≤ (let α' := α * (2 : ZMod (3 ^ (m + 1))) ^ b * (inv2ModThreePow (m + 1)) ^ a
           let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (0 + b) * β
           if c.val % 3 = 1 then
             dualWalkWeight p m a * dualWalkWeight p m b *
               affineCorrB 0 p m ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
           else 0) := by
    intro a b; dsimp only; split_ifs
    · exact mul_nonneg (mul_nonneg (hw_pos a).le (hw_pos b).le) (hBnn _ _ _ _)
    · exact le_rfl
  have hpick := le_trans
    (Finset.single_le_sum (fun b _ => hterm_nn j b) (Finset.mem_range.mpr hj'))
    (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hterm_nn a b) (Finset.mem_range.mpr hj))
  dsimp only at hpick hstep_eq
  rw [zero_add] at hpick
  simp only [hstep_eq.1, ↓reduceIte, hstep_eq.2.1, hstep_eq.2.2] at hpick
  have hw_prod : p ^ 2 * (1 - p) ^ (j + j') ≤ dualWalkWeight p m j * dualWalkWeight p m j' := by
    have h1 := dualWalkWeight_ge_raw_w11 hp0 hp1 m j
    have h2 := dualWalkWeight_ge_raw_w11 hp0 hp1 m j'
    have h1mp : 0 < 1 - p := by linarith
    have hraw_eq : p ^ 2 * (1 - p) ^ (j + j') = (p * (1 - p) ^ j) * (p * (1 - p) ^ j') := by
      rw [pow_add]; ring
    rw [hraw_eq]
    exact mul_le_mul h1 h2 (by positivity) (hw_pos j).le
  calc 3 * p ^ 2 * (1 - p) ^ (j + j') * affineCorrB 0 p m α_next β_next
      = 3 * (p ^ 2 * (1 - p) ^ (j + j') * affineCorrB 0 p m α_next β_next) := by ring
    _ ≤ 3 * (dualWalkWeight p m j * dualWalkWeight p m j' * affineCorrB 0 p m α_next β_next) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw_prod (hBnn _ _ _ _)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left hpick (by norm_num)

private theorem shift_two_step_disjoint_lb_w11 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (α β : ZMod (3 ^ (m + 1))) (j₁ j'₁ j₂ j'₂ : ℕ)
    (hne : j₁ ≠ j₂)
    (hj₁ : j₁ < 2 * 3 ^ m) (hj'₁ : j'₁ < 2 * 3 ^ m)
    (hj₂ : j₂ < 2 * 3 ^ m) (hj'₂ : j'₂ < 2 * 3 ^ m)
    (α₁ β₁ α₂ β₂ : ZMod (3 ^ m))
    (h1 :
      let α' := α * (2 : ZMod (3 ^ (m + 1))) ^ j'₁ * (inv2ModThreePow (m + 1)) ^ j₁
      let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ j'₁ * β
      c.val % 3 = 1 ∧ ((α'.val : ℕ) : ZMod (3 ^ m)) = α₁ ∧ ((c.val / 3 : ℕ) : ZMod (3 ^ m)) = β₁)
    (h2 :
      let α' := α * (2 : ZMod (3 ^ (m + 1))) ^ j'₂ * (inv2ModThreePow (m + 1)) ^ j₂
      let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ j'₂ * β
      c.val % 3 = 1 ∧ ((α'.val : ℕ) : ZMod (3 ^ m)) = α₂ ∧ ((c.val / 3 : ℕ) : ZMod (3 ^ m)) = β₂) :
    3 * p ^ 2 * (1 - p) ^ (j₁ + j'₁) * affineCorrB 0 p m α₁ β₁ +
    3 * p ^ 2 * (1 - p) ^ (j₂ + j'₂) * affineCorrB 0 p m α₂ β₂ ≤
      affineCorrB 0 p (m + 1) α β := by
  have hrec := exact_dual_affine_walk_recursion hp0 hp1
  have hBnn := hrec.1
  have hw_pos := (hrec.2.2.2.1 m).1
  have h1mp : 0 < 1 - p := by linarith
  rw [hrec.2.2.2.2.1 0 m α β]
  set F : ℕ → ℕ → ℝ := fun a b =>
    let α' := α * (2 : ZMod (3 ^ (m + 1))) ^ b * (inv2ModThreePow (m + 1)) ^ a
    let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (0 + b) * β
    if c.val % 3 = 1 then
      dualWalkWeight p m a * dualWalkWeight p m b *
        affineCorrB 0 p m ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
    else 0
  have hF_nn : ∀ a b, 0 ≤ F a b := by
    intro a b; dsimp only [F]; split_ifs
    · exact mul_nonneg (mul_nonneg (hw_pos a).le (hw_pos b).le) (hBnn _ _ _ _)
    · exact le_rfl
  have hsub : ({j₁, j₂} : Finset ℕ) ⊆ Finset.range (2 * 3 ^ m) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum2 : F j₁ j'₁ + F j₂ j'₂ ≤ ∑ a ∈ Finset.range (2 * 3 ^ m), ∑ b ∈ Finset.range (2 * 3 ^ m), F a b := by
    calc F j₁ j'₁ + F j₂ j'₂
        ≤ (∑ b ∈ Finset.range (2 * 3 ^ m), F j₁ b) + (∑ b ∈ Finset.range (2 * 3 ^ m), F j₂ b) :=
          add_le_add (Finset.single_le_sum (fun b _ => hF_nn j₁ b) (Finset.mem_range.mpr hj'₁))
            (Finset.single_le_sum (fun b _ => hF_nn j₂ b) (Finset.mem_range.mpr hj'₂))
      _ = ∑ a ∈ ({j₁, j₂} : Finset ℕ), ∑ b ∈ Finset.range (2 * 3 ^ m), F a b := by
          rw [Finset.sum_pair hne]
      _ ≤ ∑ a ∈ Finset.range (2 * 3 ^ m), ∑ b ∈ Finset.range (2 * 3 ^ m), F a b :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => Finset.sum_nonneg fun b _ => hF_nn a b
  have hF1 : p ^ 2 * (1 - p) ^ (j₁ + j'₁) * affineCorrB 0 p m α₁ β₁ ≤ F j₁ j'₁ := by
    dsimp only [F]; dsimp only at h1; rw [zero_add]; simp only [h1.1, ↓reduceIte, h1.2.1, h1.2.2]
    have hw : p ^ 2 * (1 - p) ^ (j₁ + j'₁) ≤ dualWalkWeight p m j₁ * dualWalkWeight p m j'₁ := by
      rw [show p ^ 2 * (1 - p) ^ (j₁ + j'₁) = (p * (1 - p) ^ j₁) * (p * (1 - p) ^ j'₁) by rw [pow_add]; ring]
      exact mul_le_mul (dualWalkWeight_ge_raw_w11 hp0 hp1 m j₁) (dualWalkWeight_ge_raw_w11 hp0 hp1 m j'₁)
        (by positivity) (hw_pos j₁).le
    exact mul_le_mul_of_nonneg_right hw (hBnn _ _ _ _)
  have hF2 : p ^ 2 * (1 - p) ^ (j₂ + j'₂) * affineCorrB 0 p m α₂ β₂ ≤ F j₂ j'₂ := by
    dsimp only [F]; dsimp only at h2; rw [zero_add]; simp only [h2.1, ↓reduceIte, h2.2.1, h2.2.2]
    have hw : p ^ 2 * (1 - p) ^ (j₂ + j'₂) ≤ dualWalkWeight p m j₂ * dualWalkWeight p m j'₂ := by
      rw [show p ^ 2 * (1 - p) ^ (j₂ + j'₂) = (p * (1 - p) ^ j₂) * (p * (1 - p) ^ j'₂) by rw [pow_add]; ring]
      exact mul_le_mul (dualWalkWeight_ge_raw_w11 hp0 hp1 m j₂) (dualWalkWeight_ge_raw_w11 hp0 hp1 m j'₂)
        (by positivity) (hw_pos j₂).le
    exact mul_le_mul_of_nonneg_right hw (hBnn _ _ _ _)
  have hcomb : p ^ 2 * (1 - p) ^ (j₁ + j'₁) * affineCorrB 0 p m α₁ β₁ +
      p ^ 2 * (1 - p) ^ (j₂ + j'₂) * affineCorrB 0 p m α₂ β₂ ≤
      ∑ a ∈ Finset.range (2 * 3 ^ m), ∑ b ∈ Finset.range (2 * 3 ^ m), F a b :=
    le_trans (add_le_add hF1 hF2) hsum2
  linarith

private theorem shift_base_half_N2_w11 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (N : ℕ) (hN : 1 ≤ N) :
    let r : ℝ := 1 - p
    ((3 * p ^ 2 * r / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
        affineCorrB 0 p (N + 1) (inv2ModThreePow (N + 1)) 0) ∧
    ((3 * p ^ 2 * r ^ 2 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
        affineCorrB 0 p (N + 1) ((inv2ModThreePow (N + 1)) ^ 2) 0) ∧
    ((3 * p ^ 2 * r / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
        affineCorrB 0 p (N + 2) (inv2ModThreePow (N + 2)) 0) ∧
    ((3 * p ^ 2 * r ^ 2 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
        affineCorrB 0 p (N + 2) ((inv2ModThreePow (N + 2)) ^ 2) 0) ∧
    ((9 * p ^ 4 * r / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
        affineCorrB 0 p (N + 2) (inv2ModThreePow (N + 2)) (inv2ModThreePow (N + 2))) := by
  dsimp only
  set r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by have : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide); linarith
  have hmono := (vMinSyrL2P_mono 0 hp0 hp1).2.1
  have hE_le1 : vMinSyrL2P 0 p N ≤ vMinSyrL2P 0 p (N + 1) := hmono N (N + 1) (Nat.le_succ N)
  have h2m_ge : ∀ m : ℕ, 1 ≤ m → 6 ≤ 2 * 3 ^ m := fun m hm => by
    have : 3 ^ 1 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm; omega
  have hbase_s1_N1 : (3 * p ^ 2 * r / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
      affineCorrB 0 p (N + 1) (inv2ModThreePow (N + 1)) 0 := by
    have h := shift_beta0_inv2_pow_summed_lb hp0 hp1 N 1 (by have := h2m_ge N hN; omega)
    simpa only [pow_one] using h
  have hbase_s2_N1 : (3 * p ^ 2 * r ^ 2 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
      affineCorrB 0 p (N + 1) ((inv2ModThreePow (N + 1)) ^ 2) 0 :=
    shift_beta0_inv2_pow_summed_lb hp0 hp1 N 2 (by have := h2m_ge N hN; omega)
  have hbase_s1_N2 : (3 * p ^ 2 * r / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
      affineCorrB 0 p (N + 2) (inv2ModThreePow (N + 2)) 0 := by
    have h := shift_beta0_inv2_pow_summed_lb hp0 hp1 (N + 1) 1 (by have := h2m_ge (N + 1) (by omega); omega)
    simp only [pow_one] at h
    exact le_trans (mul_le_mul_of_nonneg_left hE_le1 (by positivity)) h
  have hbase_s2_N2 : (3 * p ^ 2 * r ^ 2 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
      affineCorrB 0 p (N + 2) ((inv2ModThreePow (N + 2)) ^ 2) 0 := by
    have h := shift_beta0_inv2_pow_summed_lb hp0 hp1 (N + 1) 2 (by have := h2m_ge (N + 1) (by omega); omega)
    exact le_trans (mul_le_mul_of_nonneg_left hE_le1 (by positivity)) h
  have hhalf_step : 3 * p ^ 2 * affineCorrB 0 p (N + 1) (inv2ModThreePow (N + 1)) 0 ≤
      affineCorrB 0 p (N + 2) (inv2ModThreePow (N + 2)) (inv2ModThreePow (N + 2)) := by
    have h := shift_one_step_lb_w11 hp0 hp1 (N + 1) (inv2ModThreePow (N + 2)) (inv2ModThreePow (N + 2))
      0 0 (by have := h2m_ge (N + 1) (by omega); omega) (by have := h2m_ge (N + 1) (by omega); omega)
      (inv2ModThreePow (N + 1)) 0 ?_
    · simpa only [add_zero, pow_zero, mul_one] using h
    · dsimp only; simp only [pow_zero, mul_one, one_mul]
      have hα := zmod_proj_dyadic_w11 (N + 1) (inv2ModThreePow (N + 2)) 1 1 (by
        rw [pow_one, two_mul_inv2ModThreePow]; norm_num)
      have hc := zmod_div3_of_eq_three_mul_add_one_w11 (N + 1)
        (inv2ModThreePow (N + 2) + inv2ModThreePow (N + 2)) 0 0 (by
          rw [pow_zero, one_mul]
          calc inv2ModThreePow (N + 2) + inv2ModThreePow (N + 2)
              = 2 * inv2ModThreePow (N + 2) := by ring
            _ = 1 := two_mul_inv2ModThreePow (N + 2)
            _ = ((3 * 0 + 2 ^ 0 : ℤ) : ZMod (3 ^ (N + 2))) := by norm_num)
      exact ⟨hc.1, by simpa using hα, by simpa using hc.2⟩
  have hB_half_N2 : (9 * p ^ 4 * r / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
      affineCorrB 0 p (N + 2) (inv2ModThreePow (N + 2)) (inv2ModThreePow (N + 2)) := by
    calc (9 * p ^ 4 * r / (1 - r ^ 2)) * vMinSyrL2P 0 p N
        = 3 * p ^ 2 * ((3 * p ^ 2 * r / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by ring
      _ ≤ 3 * p ^ 2 * affineCorrB 0 p (N + 1) (inv2ModThreePow (N + 1)) 0 :=
          mul_le_mul_of_nonneg_left hbase_s1_N1 (by positivity)
      _ ≤ _ := hhalf_step
  exact ⟨hbase_s1_N1, hbase_s2_N1, hbase_s1_N2, hbase_s2_N2, hB_half_N2⟩

private theorem shift_five_path_d1_lb_w11 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (N : ℕ) (hN : 1 ≤ N) :
    let r : ℝ := 1 - p
    ((27 * p ^ 6 * r ^ 6 + 27 * p ^ 6 * r ^ 10 + 162 * p ^ 8 * r ^ 8 + 81 * p ^ 8 * r ^ 10) /
        (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤ displacedCorrA 0 p (N + 4) 1 := by
  dsimp only
  set r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by have : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide); linarith
  have hrec := exact_dual_affine_walk_recursion hp0 hp1
  have hBnn := hrec.1
  have hBt4 := hrec.2.2.1
  have hw_pos := (hrec.2.2.2.1 (N + 3)).1
  have h2m_ge : ∀ m : ℕ, 1 ≤ m → 6 ≤ 2 * 3 ^ m := fun m hm => by
    have : 3 ^ 1 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm; omega
  have h2m2_ge : ∀ m : ℕ, 2 ≤ m → 18 ≤ 2 * 3 ^ m := fun m hm => by
    have : 3 ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm; omega
  have h2m3_ge : ∀ m : ℕ, 3 ≤ m → 54 ≤ 2 * 3 ^ m := fun m hm => by
    have : 3 ^ 3 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm; omega
  rcases shift_base_half_N2_w11 hp0 hp1 N hN with ⟨_, hbase_s2_N1, hbase_s1_N2, hbase_s2_N2, hB_half_N2⟩
  -- Disjoint 2-branch bound at (1/2, 1/2) at level N + 3: (0, 0) → (1/2, 0) [Path 1] + (2, 2) → (1/2, 1/2) [Path 1b]!
  have hB_half_N3 : ((9 * p ^ 4 * r + 27 * p ^ 6 * r ^ 5) / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
      affineCorrB 0 p (N + 3) (inv2ModThreePow (N + 3)) (inv2ModThreePow (N + 3)) := by
    have h2b := shift_two_step_disjoint_lb_w11 hp0 hp1 (N + 2)
      (inv2ModThreePow (N + 3)) (inv2ModThreePow (N + 3))
      0 0 2 2 (by decide)
      (by have := h2m2_ge (N + 2) (by omega); omega) (by have := h2m2_ge (N + 2) (by omega); omega)
      (by have := h2m2_ge (N + 2) (by omega); omega) (by have := h2m2_ge (N + 2) (by omega); omega)
      (inv2ModThreePow (N + 2)) 0 (inv2ModThreePow (N + 2)) (inv2ModThreePow (N + 2)) ?_ ?_
    · have hterm1 : (9 * p ^ 4 * r / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
          3 * p ^ 2 * r ^ (0 + 0) * affineCorrB 0 p (N + 2) (inv2ModThreePow (N + 2)) 0 := by
        calc (9 * p ^ 4 * r / (1 - r ^ 2)) * vMinSyrL2P 0 p N
            = 3 * p ^ 2 * r ^ (0 + 0) * ((3 * p ^ 2 * r / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by
                simp only [add_zero, pow_zero, mul_one]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hbase_s1_N2 (by positivity)
      have hterm2 : (27 * p ^ 6 * r ^ 5 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
          3 * p ^ 2 * r ^ (2 + 2) *
            affineCorrB 0 p (N + 2) (inv2ModThreePow (N + 2)) (inv2ModThreePow (N + 2)) := by
        calc (27 * p ^ 6 * r ^ 5 / (1 - r ^ 2)) * vMinSyrL2P 0 p N
            = 3 * p ^ 2 * r ^ (2 + 2) * ((9 * p ^ 4 * r / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hB_half_N2 (by positivity)
      have hsum_eq : ((9 * p ^ 4 * r + 27 * p ^ 6 * r ^ 5) / (1 - r ^ 2)) * vMinSyrL2P 0 p N =
          (9 * p ^ 4 * r / (1 - r ^ 2)) * vMinSyrL2P 0 p N +
          (27 * p ^ 6 * r ^ 5 / (1 - r ^ 2)) * vMinSyrL2P 0 p N := by ring
      rw [hsum_eq]; exact le_trans (add_le_add hterm1 hterm2) h2b
    · dsimp only; simp only [pow_zero, mul_one, one_mul]
      have hα := zmod_proj_dyadic_w11 (N + 2) (inv2ModThreePow (N + 3)) 1 1 (by
        rw [pow_one, two_mul_inv2ModThreePow]; norm_num)
      have hc := zmod_div3_of_eq_three_mul_add_one_w11 (N + 2)
        (inv2ModThreePow (N + 3) + inv2ModThreePow (N + 3)) 0 0 (by
          rw [pow_zero, one_mul]
          calc inv2ModThreePow (N + 3) + inv2ModThreePow (N + 3)
              = 2 * inv2ModThreePow (N + 3) := by ring
            _ = 1 := two_mul_inv2ModThreePow (N + 3)
            _ = ((3 * 0 + 2 ^ 0 : ℤ) : ZMod (3 ^ (N + 3))) := by norm_num)
      exact ⟨hc.1, by simpa using hα, by simpa using hc.2⟩
    · dsimp only
      have h2i := two_mul_inv2ModThreePow (N + 3)
      have hα' : inv2ModThreePow (N + 3) * (2 : ZMod (3 ^ (N + 3))) ^ 2 * (inv2ModThreePow (N + 3)) ^ 2 =
          inv2ModThreePow (N + 3) := by
        calc inv2ModThreePow (N + 3) * (2 : ZMod (3 ^ (N + 3))) ^ 2 * (inv2ModThreePow (N + 3)) ^ 2
            = ((2 : ZMod (3 ^ (N + 3))) * inv2ModThreePow (N + 3)) ^ 2 * inv2ModThreePow (N + 3) := by ring
          _ = inv2ModThreePow (N + 3) := by rw [h2i, one_pow, one_mul]
      rw [hα']
      have hα := zmod_proj_dyadic_w11 (N + 2) (inv2ModThreePow (N + 3)) 1 1 (by
        rw [pow_one, two_mul_inv2ModThreePow]; norm_num)
      have hc := zmod_div3_of_eq_three_mul_add_one_w11 (N + 2)
        (inv2ModThreePow (N + 3) + (2 : ZMod (3 ^ (N + 3))) ^ 2 * inv2ModThreePow (N + 3)) 1 1 (by
          rw [pow_one]
          calc (2 : ZMod (3 ^ (N + 3))) *
                (inv2ModThreePow (N + 3) + (2 : ZMod (3 ^ (N + 3))) ^ 2 * inv2ModThreePow (N + 3))
              = 5 * (2 * inv2ModThreePow (N + 3)) := by ring
            _ = 5 := by rw [h2i, mul_one]
            _ = ((3 * 1 + 2 ^ 1 : ℤ) : ZMod (3 ^ (N + 3))) := by norm_num)
      exact ⟨hc.1, by simpa using hα, by simpa using hc.2⟩
  -- Path 3 node: (2, 1) at N + 3 →^{(3, 1)} (1/2, 1/2) at N + 2!
  have hB_2_1_N3 : (27 * p ^ 6 * r ^ 5 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
      affineCorrB 0 p (N + 3) 2 1 := by
    have h1 := shift_one_step_lb_w11 hp0 hp1 (N + 2) 2 1 3 1
      (by have := h2m2_ge (N + 2) (by omega); omega) (by have := h2m2_ge (N + 2) (by omega); omega)
      (inv2ModThreePow (N + 2)) (inv2ModThreePow (N + 2)) ?_
    · calc (27 * p ^ 6 * r ^ 5 / (1 - r ^ 2)) * vMinSyrL2P 0 p N
          = 3 * p ^ 2 * r ^ (3 + 1) * ((9 * p ^ 4 * r / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by ring
        _ ≤ 3 * p ^ 2 * r ^ (3 + 1) *
            affineCorrB 0 p (N + 2) (inv2ModThreePow (N + 2)) (inv2ModThreePow (N + 2)) :=
            mul_le_mul_of_nonneg_left hB_half_N2 (by positivity)
        _ ≤ _ := h1
    · dsimp only
      have h2i := two_mul_inv2ModThreePow (N + 3)
      have hα' : (2 : ZMod (3 ^ (N + 3))) * (2 : ZMod (3 ^ (N + 3))) ^ 1 * (inv2ModThreePow (N + 3)) ^ 3 =
          inv2ModThreePow (N + 3) := by
        calc (2 : ZMod (3 ^ (N + 3))) * (2 : ZMod (3 ^ (N + 3))) ^ 1 * (inv2ModThreePow (N + 3)) ^ 3
            = ((2 : ZMod (3 ^ (N + 3))) * inv2ModThreePow (N + 3)) ^ 2 * inv2ModThreePow (N + 3) := by ring
          _ = inv2ModThreePow (N + 3) := by rw [h2i, one_pow, one_mul]
      rw [hα']
      have hα := zmod_proj_dyadic_w11 (N + 2) (inv2ModThreePow (N + 3)) 1 1 (by
        rw [pow_one, h2i]; norm_num)
      have hc := zmod_div3_of_eq_three_mul_add_one_w11 (N + 2)
        (inv2ModThreePow (N + 3) + (2 : ZMod (3 ^ (N + 3))) ^ 1 * 1) 1 1 (by
          rw [pow_one]
          calc (2 : ZMod (3 ^ (N + 3))) * (inv2ModThreePow (N + 3) + 2 * 1)
              = (2 * inv2ModThreePow (N + 3)) + 4 := by ring
            _ = 5 := by rw [h2i]; ring
            _ = ((3 * 1 + 2 ^ 1 : ℤ) : ZMod (3 ^ (N + 3))) := by norm_num)
      exact ⟨hc.1, by simpa using hα, by simpa using hc.2⟩
  -- Path 4 nodes: (8, 3) at N + 3 →^{(5, 0)} (1/4, 3/4) at N + 2 →^{(0, 0)} (1/4, 0) at N + 1!
  have hB_q_3q_N2 : (9 * p ^ 4 * r ^ 2 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
      affineCorrB 0 p (N + 2) ((inv2ModThreePow (N + 2)) ^ 2) (3 * (inv2ModThreePow (N + 2)) ^ 2) := by
    have h1 := shift_one_step_lb_w11 hp0 hp1 (N + 1)
      ((inv2ModThreePow (N + 2)) ^ 2) (3 * (inv2ModThreePow (N + 2)) ^ 2) 0 0
      (by have := h2m_ge (N + 1) (by omega); omega) (by have := h2m_ge (N + 1) (by omega); omega)
      ((inv2ModThreePow (N + 1)) ^ 2) 0 ?_
    · calc (9 * p ^ 4 * r ^ 2 / (1 - r ^ 2)) * vMinSyrL2P 0 p N
          = 3 * p ^ 2 * r ^ (0 + 0) * ((3 * p ^ 2 * r ^ 2 / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by
              simp only [add_zero, pow_zero, mul_one]; ring
        _ ≤ 3 * p ^ 2 * r ^ (0 + 0) * affineCorrB 0 p (N + 1) ((inv2ModThreePow (N + 1)) ^ 2) 0 :=
            mul_le_mul_of_nonneg_left hbase_s2_N1 (by positivity)
        _ ≤ _ := h1
    · dsimp only; simp only [pow_zero, mul_one, one_mul]
      have h2i := two_mul_inv2ModThreePow (N + 2)
      have hα := zmod_proj_dyadic_w11 (N + 1) ((inv2ModThreePow (N + 2)) ^ 2) 1 2 (by
        calc (2 : ZMod (3 ^ (N + 2))) ^ 2 * (inv2ModThreePow (N + 2)) ^ 2
            = (2 * inv2ModThreePow (N + 2)) ^ 2 := by ring
          _ = 1 := by rw [h2i, one_pow]
          _ = ((1 : ℤ) : ZMod (3 ^ (N + 2))) := by norm_num)
      have hc := zmod_div3_of_eq_three_mul_add_one_w11 (N + 1)
        ((inv2ModThreePow (N + 2)) ^ 2 + 3 * (inv2ModThreePow (N + 2)) ^ 2) 0 0 (by
          rw [pow_zero, one_mul]
          calc (inv2ModThreePow (N + 2)) ^ 2 + 3 * (inv2ModThreePow (N + 2)) ^ 2
              = (2 * inv2ModThreePow (N + 2)) ^ 2 := by ring
            _ = 1 := by rw [h2i, one_pow]
            _ = ((3 * 0 + 2 ^ 0 : ℤ) : ZMod (3 ^ (N + 2))) := by norm_num)
      exact ⟨hc.1, by simpa using hα, by simpa using hc.2⟩
  have hB_8_3_N3 : (27 * p ^ 6 * r ^ 7 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
      affineCorrB 0 p (N + 3) 8 3 := by
    have h1 := shift_one_step_lb_w11 hp0 hp1 (N + 2) 8 3 5 0
      (by have := h2m2_ge (N + 2) (by omega); omega) (by have := h2m2_ge (N + 2) (by omega); omega)
      ((inv2ModThreePow (N + 2)) ^ 2) (3 * (inv2ModThreePow (N + 2)) ^ 2) ?_
    · calc (27 * p ^ 6 * r ^ 7 / (1 - r ^ 2)) * vMinSyrL2P 0 p N
          = 3 * p ^ 2 * r ^ (5 + 0) * ((9 * p ^ 4 * r ^ 2 / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by ring
        _ ≤ 3 * p ^ 2 * r ^ (5 + 0) *
            affineCorrB 0 p (N + 2) ((inv2ModThreePow (N + 2)) ^ 2) (3 * (inv2ModThreePow (N + 2)) ^ 2) :=
            mul_le_mul_of_nonneg_left hB_q_3q_N2 (by positivity)
        _ ≤ _ := h1
    · dsimp only; simp only [pow_zero, mul_one, one_mul]
      have h2i := two_mul_inv2ModThreePow (N + 3)
      have hα' : (8 : ZMod (3 ^ (N + 3))) * (inv2ModThreePow (N + 3)) ^ 5 = (inv2ModThreePow (N + 3)) ^ 2 := by
        calc (8 : ZMod (3 ^ (N + 3))) * (inv2ModThreePow (N + 3)) ^ 5
            = (2 * inv2ModThreePow (N + 3)) ^ 3 * (inv2ModThreePow (N + 3)) ^ 2 := by ring
          _ = (inv2ModThreePow (N + 3)) ^ 2 := by rw [h2i, one_pow, one_mul]
      rw [hα']
      have hα := zmod_proj_dyadic_w11 (N + 2) ((inv2ModThreePow (N + 3)) ^ 2) 1 2 (by
        calc (2 : ZMod (3 ^ (N + 3))) ^ 2 * (inv2ModThreePow (N + 3)) ^ 2
            = (2 * inv2ModThreePow (N + 3)) ^ 2 := by ring
          _ = 1 := by rw [h2i, one_pow]
          _ = ((1 : ℤ) : ZMod (3 ^ (N + 3))) := by norm_num)
      have hc := zmod_div3_of_eq_three_mul_add_one_w11 (N + 2)
        ((inv2ModThreePow (N + 3)) ^ 2 + 3) 3 2 (by
          calc (2 : ZMod (3 ^ (N + 3))) ^ 2 * ((inv2ModThreePow (N + 3)) ^ 2 + 3)
              = (2 * inv2ModThreePow (N + 3)) ^ 2 + 12 := by ring
            _ = 13 := by rw [h2i]; ring
            _ = ((3 * 3 + 2 ^ 2 : ℤ) : ZMod (3 ^ (N + 3))) := by norm_num)
      exact ⟨hc.1, by simpa using hα, by simpa using hc.2⟩
  -- Path 5 node: (1/8, 3/8) at N + 3 →^{(0, 1)} (1/4, 0) at N + 2!
  have hB_e_3e_N3 : (9 * p ^ 4 * r ^ 3 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
      affineCorrB 0 p (N + 3) ((inv2ModThreePow (N + 3)) ^ 3) (3 * (inv2ModThreePow (N + 3)) ^ 3) := by
    have h1 := shift_one_step_lb_w11 hp0 hp1 (N + 2)
      ((inv2ModThreePow (N + 3)) ^ 3) (3 * (inv2ModThreePow (N + 3)) ^ 3) 0 1
      (by have := h2m2_ge (N + 2) (by omega); omega) (by have := h2m2_ge (N + 2) (by omega); omega)
      ((inv2ModThreePow (N + 2)) ^ 2) 0 ?_
    · calc (9 * p ^ 4 * r ^ 3 / (1 - r ^ 2)) * vMinSyrL2P 0 p N
          = 3 * p ^ 2 * r ^ (0 + 1) * ((3 * p ^ 2 * r ^ 2 / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by ring
        _ ≤ 3 * p ^ 2 * r ^ (0 + 1) * affineCorrB 0 p (N + 2) ((inv2ModThreePow (N + 2)) ^ 2) 0 :=
            mul_le_mul_of_nonneg_left hbase_s2_N2 (by positivity)
        _ ≤ _ := h1
    · dsimp only; simp only [pow_zero, mul_one, pow_one]
      have h2i := two_mul_inv2ModThreePow (N + 3)
      have hα' : (inv2ModThreePow (N + 3)) ^ 3 * (2 : ZMod (3 ^ (N + 3))) = (inv2ModThreePow (N + 3)) ^ 2 := by
        calc (inv2ModThreePow (N + 3)) ^ 3 * (2 : ZMod (3 ^ (N + 3)))
            = (2 * inv2ModThreePow (N + 3)) * (inv2ModThreePow (N + 3)) ^ 2 := by ring
          _ = (inv2ModThreePow (N + 3)) ^ 2 := by rw [h2i, one_mul]
      rw [hα']
      have hα := zmod_proj_dyadic_w11 (N + 2) ((inv2ModThreePow (N + 3)) ^ 2) 1 2 (by
        calc (2 : ZMod (3 ^ (N + 3))) ^ 2 * (inv2ModThreePow (N + 3)) ^ 2
            = (2 * inv2ModThreePow (N + 3)) ^ 2 := by ring
          _ = 1 := by rw [h2i, one_pow]
          _ = ((1 : ℤ) : ZMod (3 ^ (N + 3))) := by norm_num)
      have hc := zmod_div3_of_eq_three_mul_add_one_w11 (N + 2)
        ((inv2ModThreePow (N + 3)) ^ 2 + 2 * (3 * (inv2ModThreePow (N + 3)) ^ 3)) 0 0 (by
          rw [pow_zero, one_mul]
          calc (inv2ModThreePow (N + 3)) ^ 2 + 2 * (3 * (inv2ModThreePow (N + 3)) ^ 3)
              = (inv2ModThreePow (N + 3)) ^ 2 + 3 * (2 * inv2ModThreePow (N + 3)) * (inv2ModThreePow (N + 3)) ^ 2 := by ring
            _ = 4 * (inv2ModThreePow (N + 3)) ^ 2 := by rw [h2i, mul_one]; ring
            _ = (2 * inv2ModThreePow (N + 3)) ^ 2 := by ring
            _ = 1 := by rw [h2i, one_pow]
            _ = ((3 * 0 + 2 ^ 0 : ℤ) : ZMod (3 ^ (N + 3))) := by norm_num)
      exact ⟨hc.1, by simpa using hα, by simpa using hc.2⟩
  -- Combine ALL 4 distinct step-1 j ∈ {0, 2, 4, 6} (with j' = 1) at A_1(N + 4) = B_{N+4}(4, 1)!
  have hA1_eq : displacedCorrA 0 p (N + 4) 1 = affineCorrB 0 p (N + 4) 4 1 := by
    have h := hBt4 0 (N + 4) 1
    rw [pow_one] at h; dsimp only [tFourIter] at h; rw [mul_zero, zero_add] at h
    exact h.symm
  rw [hA1_eq, hrec.2.2.2.2.1 0 (N + 3) 4 1]
  set F : ℕ → ℕ → ℝ := fun a b =>
    let α' := (4 : ZMod (3 ^ (N + 4))) * (2 : ZMod (3 ^ (N + 4))) ^ b * (inv2ModThreePow (N + 4)) ^ a
    let c := α' + (2 : ZMod (3 ^ (N + 4))) ^ (0 + b) * (1 : ZMod (3 ^ (N + 4)))
    if c.val % 3 = 1 then
      dualWalkWeight p (N + 3) a * dualWalkWeight p (N + 3) b *
        affineCorrB 0 p (N + 3) ((α'.val : ℕ) : ZMod (3 ^ (N + 3))) ((c.val / 3 : ℕ) : ZMod (3 ^ (N + 3)))
    else 0
  have hF_nn : ∀ a b, 0 ≤ F a b := by
    intro a b; dsimp only [F]; split_ifs
    · exact mul_nonneg (mul_nonneg (hw_pos a).le (hw_pos b).le) (hBnn _ _ _ _)
    · exact le_rfl
  have h54 := h2m3_ge (N + 3) (by omega)
  have hsub : ({0, 2, 4, 6} : Finset ℕ) ⊆ Finset.range (2 * 3 ^ (N + 3)) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum4 : F 0 1 + F 2 1 + F 4 1 + F 6 1 ≤
      ∑ a ∈ Finset.range (2 * 3 ^ (N + 3)), ∑ b ∈ Finset.range (2 * 3 ^ (N + 3)), F a b := by
    have h1mem : 1 ∈ Finset.range (2 * 3 ^ (N + 3)) := Finset.mem_range.mpr (by omega)
    calc F 0 1 + F 2 1 + F 4 1 + F 6 1
        ≤ (∑ b ∈ Finset.range (2 * 3 ^ (N + 3)), F 0 b) +
          (∑ b ∈ Finset.range (2 * 3 ^ (N + 3)), F 2 b) +
          (∑ b ∈ Finset.range (2 * 3 ^ (N + 3)), F 4 b) +
          (∑ b ∈ Finset.range (2 * 3 ^ (N + 3)), F 6 b) := by
            have hb0 := Finset.single_le_sum (fun b _ => hF_nn 0 b) h1mem
            have hb2 := Finset.single_le_sum (fun b _ => hF_nn 2 b) h1mem
            have hb4 := Finset.single_le_sum (fun b _ => hF_nn 4 b) h1mem
            have hb6 := Finset.single_le_sum (fun b _ => hF_nn 6 b) h1mem
            linarith
      _ = ∑ a ∈ ({0, 2, 4, 6} : Finset ℕ), ∑ b ∈ Finset.range (2 * 3 ^ (N + 3)), F a b := by
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
            show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 6 by decide,
            show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 6 by decide, show (4 : ℕ) ≠ 6 by decide,
            or_self, not_false_eq_true]; ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => Finset.sum_nonneg fun b _ => hF_nn a b
  have h2i := two_mul_inv2ModThreePow (N + 4)
  have hF_bound : ∀ (j : ℕ) (αn βn : ZMod (3 ^ (N + 3))),
      (let α' := (4 : ZMod (3 ^ (N + 4))) * (2 : ZMod (3 ^ (N + 4))) ^ 1 * (inv2ModThreePow (N + 4)) ^ j
       let c := α' + (2 : ZMod (3 ^ (N + 4))) ^ 1 * 1
       c.val % 3 = 1 ∧ ((α'.val : ℕ) : ZMod (3 ^ (N + 3))) = αn ∧ ((c.val / 3 : ℕ) : ZMod (3 ^ (N + 3))) = βn) →
      p ^ 2 * r ^ (j + 1) * affineCorrB 0 p (N + 3) αn βn ≤ F j 1 := by
    intro j αn βn h
    dsimp only [F]; dsimp only at h; rw [zero_add]; simp only [h.1, ↓reduceIte, h.2.1, h.2.2]
    have hw : p ^ 2 * r ^ (j + 1) ≤ dualWalkWeight p (N + 3) j * dualWalkWeight p (N + 3) 1 := by
      rw [show p ^ 2 * r ^ (j + 1) = (p * r ^ j) * (p * r ^ 1) by rw [pow_add]; ring]
      exact mul_le_mul (dualWalkWeight_ge_raw_w11 hp0 hp1 (N + 3) j)
        (dualWalkWeight_ge_raw_w11 hp0 hp1 (N + 3) 1) (by positivity) (hw_pos j).le
    exact mul_le_mul_of_nonneg_right hw (hBnn _ _ _ _)
  have hF0 : p ^ 2 * r ^ 1 * affineCorrB 0 p (N + 3) 8 3 ≤ F 0 1 :=
    hF_bound 0 8 3 (by
      dsimp only; simp only [pow_zero, mul_one, pow_one]
      have hα := zmod_proj_dyadic_w11 (N + 3) ((4 : ZMod (3 ^ (N + 4))) * 2) 8 0 (by norm_num)
      have hc := zmod_div3_of_eq_three_mul_add_one_w11 (N + 3) ((4 : ZMod (3 ^ (N + 4))) * 2 + 2) 3 0 (by norm_num)
      exact ⟨hc.1, by simpa using hα, by simpa using hc.2⟩)
  have hF2 : p ^ 2 * r ^ 3 * affineCorrB 0 p (N + 3) 2 1 ≤ F 2 1 :=
    hF_bound 2 2 1 (by
      dsimp only; simp only [pow_one, mul_one]
      have hα' : (4 : ZMod (3 ^ (N + 4))) * 2 * (inv2ModThreePow (N + 4)) ^ 2 = 2 := by
        calc (4 : ZMod (3 ^ (N + 4))) * 2 * (inv2ModThreePow (N + 4)) ^ 2
            = (2 * inv2ModThreePow (N + 4)) ^ 2 * 2 := by ring
          _ = 2 := by rw [h2i, one_pow, one_mul]
      rw [hα']
      have hα := zmod_proj_dyadic_w11 (N + 3) 2 2 0 (by norm_num)
      have hc := zmod_div3_of_eq_three_mul_add_one_w11 (N + 3) (2 + 2) 1 0 (by norm_num)
      exact ⟨hc.1, by simpa using hα, by simpa using hc.2⟩)
  have hF4 : p ^ 2 * r ^ 5 * affineCorrB 0 p (N + 3) (inv2ModThreePow (N + 3)) (inv2ModThreePow (N + 3)) ≤ F 4 1 :=
    hF_bound 4 (inv2ModThreePow (N + 3)) (inv2ModThreePow (N + 3)) (by
      dsimp only; simp only [pow_one, mul_one]
      have hα' : (4 : ZMod (3 ^ (N + 4))) * 2 * (inv2ModThreePow (N + 4)) ^ 4 = inv2ModThreePow (N + 4) := by
        calc (4 : ZMod (3 ^ (N + 4))) * 2 * (inv2ModThreePow (N + 4)) ^ 4
            = (2 * inv2ModThreePow (N + 4)) ^ 3 * inv2ModThreePow (N + 4) := by ring
          _ = inv2ModThreePow (N + 4) := by rw [h2i, one_pow, one_mul]
      rw [hα']
      have hα := zmod_proj_dyadic_w11 (N + 3) (inv2ModThreePow (N + 4)) 1 1 (by rw [pow_one, h2i]; norm_num)
      have hc := zmod_div3_of_eq_three_mul_add_one_w11 (N + 3) (inv2ModThreePow (N + 4) + 2) 1 1 (by
        rw [pow_one]
        calc (2 : ZMod (3 ^ (N + 4))) * (inv2ModThreePow (N + 4) + 2)
            = (2 * inv2ModThreePow (N + 4)) + 4 := by ring
          _ = 5 := by rw [h2i]; ring
          _ = ((3 * 1 + 2 ^ 1 : ℤ) : ZMod (3 ^ (N + 4))) := by norm_num)
      exact ⟨hc.1, by simpa using hα, by simpa using hc.2⟩)
  have hF6 : p ^ 2 * r ^ 7 *
      affineCorrB 0 p (N + 3) ((inv2ModThreePow (N + 3)) ^ 3) (3 * (inv2ModThreePow (N + 3)) ^ 3) ≤ F 6 1 :=
    hF_bound 6 ((inv2ModThreePow (N + 3)) ^ 3) (3 * (inv2ModThreePow (N + 3)) ^ 3) (by
      dsimp only; simp only [pow_one, mul_one]
      have hα' : (4 : ZMod (3 ^ (N + 4))) * 2 * (inv2ModThreePow (N + 4)) ^ 6 = (inv2ModThreePow (N + 4)) ^ 3 := by
        calc (4 : ZMod (3 ^ (N + 4))) * 2 * (inv2ModThreePow (N + 4)) ^ 6
            = (2 * inv2ModThreePow (N + 4)) ^ 3 * (inv2ModThreePow (N + 4)) ^ 3 := by ring
          _ = (inv2ModThreePow (N + 4)) ^ 3 := by rw [h2i, one_pow, one_mul]
      rw [hα']
      have hα := zmod_proj_dyadic_w11 (N + 3) ((inv2ModThreePow (N + 4)) ^ 3) 1 3 (by
        calc (2 : ZMod (3 ^ (N + 4))) ^ 3 * (inv2ModThreePow (N + 4)) ^ 3
            = (2 * inv2ModThreePow (N + 4)) ^ 3 := by ring
          _ = 1 := by rw [h2i, one_pow]
          _ = ((1 : ℤ) : ZMod (3 ^ (N + 4))) := by norm_num)
      have hc := zmod_div3_of_eq_three_mul_add_one_w11 (N + 3) ((inv2ModThreePow (N + 4)) ^ 3 + 2) 3 3 (by
        calc (2 : ZMod (3 ^ (N + 4))) ^ 3 * ((inv2ModThreePow (N + 4)) ^ 3 + 2)
            = (2 * inv2ModThreePow (N + 4)) ^ 3 + 16 := by ring
          _ = 17 := by rw [h2i]; ring
          _ = ((3 * 3 + 2 ^ 3 : ℤ) : ZMod (3 ^ (N + 4))) := by norm_num)
      exact ⟨hc.1, by simpa using hα, by simpa using hc.2⟩)
  have ht0 : (27 * p ^ 8 * r ^ 8 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤ F 0 1 := by
    refine le_trans ?_ hF0
    calc (27 * p ^ 8 * r ^ 8 / (1 - r ^ 2)) * vMinSyrL2P 0 p N
        = p ^ 2 * r ^ 1 * ((27 * p ^ 6 * r ^ 7 / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB_8_3_N3 (by positivity)
  have ht2 : (27 * p ^ 8 * r ^ 8 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤ F 2 1 := by
    refine le_trans ?_ hF2
    calc (27 * p ^ 8 * r ^ 8 / (1 - r ^ 2)) * vMinSyrL2P 0 p N
        = p ^ 2 * r ^ 3 * ((27 * p ^ 6 * r ^ 5 / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB_2_1_N3 (by positivity)
  have ht4 : ((9 * p ^ 6 * r ^ 6 + 27 * p ^ 8 * r ^ 10) / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤ F 4 1 := by
    refine le_trans ?_ hF4
    calc ((9 * p ^ 6 * r ^ 6 + 27 * p ^ 8 * r ^ 10) / (1 - r ^ 2)) * vMinSyrL2P 0 p N
        = p ^ 2 * r ^ 5 * (((9 * p ^ 4 * r + 27 * p ^ 6 * r ^ 5) / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB_half_N3 (by positivity)
  have ht6 : (9 * p ^ 6 * r ^ 10 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤ F 6 1 := by
    refine le_trans ?_ hF6
    calc (9 * p ^ 6 * r ^ 10 / (1 - r ^ 2)) * vMinSyrL2P 0 p N
        = p ^ 2 * r ^ 7 * ((9 * p ^ 4 * r ^ 3 / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB_e_3e_N3 (by positivity)
  have hcomb :
      ((27 * p ^ 6 * r ^ 6 + 27 * p ^ 6 * r ^ 10 + 162 * p ^ 8 * r ^ 8 + 81 * p ^ 8 * r ^ 10) /
        (1 - r ^ 2)) * vMinSyrL2P 0 p N =
      3 * ((27 * p ^ 8 * r ^ 8 / (1 - r ^ 2)) * vMinSyrL2P 0 p N +
        (27 * p ^ 8 * r ^ 8 / (1 - r ^ 2)) * vMinSyrL2P 0 p N +
        ((9 * p ^ 6 * r ^ 6 + 27 * p ^ 8 * r ^ 10) / (1 - r ^ 2)) * vMinSyrL2P 0 p N +
        (9 * p ^ 6 * r ^ 10 / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by ring
  rw [hcomb]; linarith

private theorem shift_two_path_d2_lb_w11 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (N : ℕ) (hN : 1 ≤ N) :
    let r : ℝ := 1 - p
    ((81 * p ^ 8 * r ^ 6 + 81 * p ^ 8 * r ^ 8) / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
      displacedCorrA 0 p (N + 4) 2 := by
  dsimp only
  set r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by have : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide); linarith
  have hrec := exact_dual_affine_walk_recursion hp0 hp1
  have hBt4 := hrec.2.2.1
  have h2m_ge : ∀ m : ℕ, 1 ≤ m → 6 ≤ 2 * 3 ^ m := fun m hm => by
    have : 3 ^ 1 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm; omega
  have h2m2_ge : ∀ m : ℕ, 2 ≤ m → 18 ≤ 2 * 3 ^ m := fun m hm => by
    have : 3 ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm; omega
  have h2m3_ge : ∀ m : ℕ, 3 ≤ m → 54 ≤ 2 * 3 ^ m := fun m hm => by
    have : 3 ^ 3 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm; omega
  rcases shift_base_half_N2_w11 hp0 hp1 N hN with ⟨hbase_s1_N1, _, _, _, hB_half_N2⟩
  -- Path 2: (16, 5) →^{(3, 0)} (2, 2) →^{(2, 0)} (1/2, 1/2) →^{(0, 0)} (1/2, 0)!
  have hB_2_2_N3 : (27 * p ^ 6 * r ^ 3 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
      affineCorrB 0 p (N + 3) 2 2 := by
    have h1 := shift_one_step_lb_w11 hp0 hp1 (N + 2) 2 2 2 0
      (by have := h2m2_ge (N + 2) (by omega); omega) (by have := h2m2_ge (N + 2) (by omega); omega)
      (inv2ModThreePow (N + 2)) (inv2ModThreePow (N + 2)) ?_
    · calc (27 * p ^ 6 * r ^ 3 / (1 - r ^ 2)) * vMinSyrL2P 0 p N
          = 3 * p ^ 2 * r ^ (2 + 0) * ((9 * p ^ 4 * r / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by ring
        _ ≤ 3 * p ^ 2 * r ^ (2 + 0) *
            affineCorrB 0 p (N + 2) (inv2ModThreePow (N + 2)) (inv2ModThreePow (N + 2)) :=
            mul_le_mul_of_nonneg_left hB_half_N2 (by positivity)
        _ ≤ _ := h1
    · dsimp only; simp only [pow_zero, mul_one, one_mul]
      have h2i := two_mul_inv2ModThreePow (N + 3)
      have hα' : (2 : ZMod (3 ^ (N + 3))) * (inv2ModThreePow (N + 3)) ^ 2 = inv2ModThreePow (N + 3) := by
        calc (2 : ZMod (3 ^ (N + 3))) * (inv2ModThreePow (N + 3)) ^ 2
            = (2 * inv2ModThreePow (N + 3)) * inv2ModThreePow (N + 3) := by ring
          _ = inv2ModThreePow (N + 3) := by rw [h2i, one_mul]
      rw [hα']
      have hα := zmod_proj_dyadic_w11 (N + 2) (inv2ModThreePow (N + 3)) 1 1 (by rw [pow_one, h2i]; norm_num)
      have hc := zmod_div3_of_eq_three_mul_add_one_w11 (N + 2) (inv2ModThreePow (N + 3) + 2) 1 1 (by
        rw [pow_one]
        calc (2 : ZMod (3 ^ (N + 3))) * (inv2ModThreePow (N + 3) + 2)
            = (2 * inv2ModThreePow (N + 3)) + 4 := by ring
          _ = 5 := by rw [h2i]; ring
          _ = ((3 * 1 + 2 ^ 1 : ℤ) : ZMod (3 ^ (N + 3))) := by norm_num)
      exact ⟨hc.1, by simpa using hα, by simpa using hc.2⟩
  -- Path 6: (16, 5) →^{(5, 0)} (1/2, 3/2) →^{(1, 0)} (1/4, 1/4) →^{(0, 1)} (1/2, 0)!
  have hB_q_q_N2 : (9 * p ^ 4 * r ^ 2 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
      affineCorrB 0 p (N + 2) ((inv2ModThreePow (N + 2)) ^ 2) ((inv2ModThreePow (N + 2)) ^ 2) := by
    have h1 := shift_one_step_lb_w11 hp0 hp1 (N + 1)
      ((inv2ModThreePow (N + 2)) ^ 2) ((inv2ModThreePow (N + 2)) ^ 2) 0 1
      (by have := h2m_ge (N + 1) (by omega); omega) (by have := h2m_ge (N + 1) (by omega); omega)
      (inv2ModThreePow (N + 1)) 0 ?_
    · calc (9 * p ^ 4 * r ^ 2 / (1 - r ^ 2)) * vMinSyrL2P 0 p N
          = 3 * p ^ 2 * r ^ (0 + 1) * ((3 * p ^ 2 * r / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by ring
        _ ≤ 3 * p ^ 2 * r ^ (0 + 1) * affineCorrB 0 p (N + 1) (inv2ModThreePow (N + 1)) 0 :=
            mul_le_mul_of_nonneg_left hbase_s1_N1 (by positivity)
        _ ≤ _ := h1
    · dsimp only; simp only [pow_zero, mul_one, pow_one]
      have h2i := two_mul_inv2ModThreePow (N + 2)
      have hα' : (inv2ModThreePow (N + 2)) ^ 2 * (2 : ZMod (3 ^ (N + 2))) = inv2ModThreePow (N + 2) := by
        calc (inv2ModThreePow (N + 2)) ^ 2 * (2 : ZMod (3 ^ (N + 2)))
            = (2 * inv2ModThreePow (N + 2)) * inv2ModThreePow (N + 2) := by ring
          _ = inv2ModThreePow (N + 2) := by rw [h2i, one_mul]
      rw [hα']
      have hα := zmod_proj_dyadic_w11 (N + 1) (inv2ModThreePow (N + 2)) 1 1 (by rw [pow_one, h2i]; norm_num)
      have hc := zmod_div3_of_eq_three_mul_add_one_w11 (N + 1)
        (inv2ModThreePow (N + 2) + 2 * (inv2ModThreePow (N + 2)) ^ 2) 0 0 (by
          rw [pow_zero, one_mul]
          calc inv2ModThreePow (N + 2) + 2 * (inv2ModThreePow (N + 2)) ^ 2
              = inv2ModThreePow (N + 2) + (2 * inv2ModThreePow (N + 2)) * inv2ModThreePow (N + 2) := by ring
            _ = inv2ModThreePow (N + 2) + inv2ModThreePow (N + 2) := by rw [h2i, one_mul]
            _ = 2 * inv2ModThreePow (N + 2) := by ring
            _ = 1 := h2i
            _ = ((3 * 0 + 2 ^ 0 : ℤ) : ZMod (3 ^ (N + 2))) := by norm_num)
      exact ⟨hc.1, by simpa using hα, by simpa using hc.2⟩
  have hB_h_3h_N3 : (27 * p ^ 6 * r ^ 3 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
      affineCorrB 0 p (N + 3) (inv2ModThreePow (N + 3)) (3 * inv2ModThreePow (N + 3)) := by
    have h1 := shift_one_step_lb_w11 hp0 hp1 (N + 2)
      (inv2ModThreePow (N + 3)) (3 * inv2ModThreePow (N + 3)) 1 0
      (by have := h2m2_ge (N + 2) (by omega); omega) (by have := h2m2_ge (N + 2) (by omega); omega)
      ((inv2ModThreePow (N + 2)) ^ 2) ((inv2ModThreePow (N + 2)) ^ 2) ?_
    · calc (27 * p ^ 6 * r ^ 3 / (1 - r ^ 2)) * vMinSyrL2P 0 p N
          = 3 * p ^ 2 * r ^ (1 + 0) * ((9 * p ^ 4 * r ^ 2 / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by ring
        _ ≤ 3 * p ^ 2 * r ^ (1 + 0) *
            affineCorrB 0 p (N + 2) ((inv2ModThreePow (N + 2)) ^ 2) ((inv2ModThreePow (N + 2)) ^ 2) :=
            mul_le_mul_of_nonneg_left hB_q_q_N2 (by positivity)
        _ ≤ _ := h1
    · dsimp only; simp only [pow_zero, mul_one, one_mul, pow_one]
      have h2i := two_mul_inv2ModThreePow (N + 3)
      have hα' : inv2ModThreePow (N + 3) * inv2ModThreePow (N + 3) = (inv2ModThreePow (N + 3)) ^ 2 := by ring
      rw [hα']
      have hα := zmod_proj_dyadic_w11 (N + 2) ((inv2ModThreePow (N + 3)) ^ 2) 1 2 (by
        calc (2 : ZMod (3 ^ (N + 3))) ^ 2 * (inv2ModThreePow (N + 3)) ^ 2
            = (2 * inv2ModThreePow (N + 3)) ^ 2 := by ring
          _ = 1 := by rw [h2i, one_pow]
          _ = ((1 : ℤ) : ZMod (3 ^ (N + 3))) := by norm_num)
      have hc := zmod_div3_of_eq_three_mul_add_one_w11 (N + 2)
        ((inv2ModThreePow (N + 3)) ^ 2 + 3 * inv2ModThreePow (N + 3)) 1 2 (by
          calc (2 : ZMod (3 ^ (N + 3))) ^ 2 *
                ((inv2ModThreePow (N + 3)) ^ 2 + 3 * inv2ModThreePow (N + 3))
              = (2 * inv2ModThreePow (N + 3)) ^ 2 + 6 * (2 * inv2ModThreePow (N + 3)) := by ring
            _ = 7 := by rw [h2i]; ring
            _ = ((3 * 1 + 2 ^ 2 : ℤ) : ZMod (3 ^ (N + 3))) := by norm_num)
      exact ⟨hc.1, by simpa using hα, by simpa using hc.2⟩
  have hA2_eq : displacedCorrA 0 p (N + 4) 2 = affineCorrB 0 p (N + 4) 16 5 := by
    have h := hBt4 0 (N + 4) 2
    have h16 : (4 : ZMod (3 ^ (N + 4))) ^ 2 = 16 := by norm_num
    have h5 : tFourIter (N + 4) 2 0 = 5 := by dsimp only [tFourIter]; ring
    rw [h16, h5] at h; exact h.symm
  rw [hA2_eq]
  have h2b := shift_two_step_disjoint_lb_w11 hp0 hp1 (N + 3) 16 5
    3 0 5 0 (by decide)
    (by have := h2m3_ge (N + 3) (by omega); omega) (by have := h2m3_ge (N + 3) (by omega); omega)
    (by have := h2m3_ge (N + 3) (by omega); omega) (by have := h2m3_ge (N + 3) (by omega); omega)
    2 2 (inv2ModThreePow (N + 3)) (3 * inv2ModThreePow (N + 3)) ?_ ?_
  · have ht1 : (81 * p ^ 8 * r ^ 6 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
        3 * p ^ 2 * r ^ (3 + 0) * affineCorrB 0 p (N + 3) 2 2 := by
      calc (81 * p ^ 8 * r ^ 6 / (1 - r ^ 2)) * vMinSyrL2P 0 p N
          = 3 * p ^ 2 * r ^ (3 + 0) * ((27 * p ^ 6 * r ^ 3 / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hB_2_2_N3 (by positivity)
    have ht2 : (81 * p ^ 8 * r ^ 8 / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
        3 * p ^ 2 * r ^ (5 + 0) *
          affineCorrB 0 p (N + 3) (inv2ModThreePow (N + 3)) (3 * inv2ModThreePow (N + 3)) := by
      calc (81 * p ^ 8 * r ^ 8 / (1 - r ^ 2)) * vMinSyrL2P 0 p N
          = 3 * p ^ 2 * r ^ (5 + 0) * ((27 * p ^ 6 * r ^ 3 / (1 - r ^ 2)) * vMinSyrL2P 0 p N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hB_h_3h_N3 (by positivity)
    have hsum_eq : ((81 * p ^ 8 * r ^ 6 + 81 * p ^ 8 * r ^ 8) / (1 - r ^ 2)) * vMinSyrL2P 0 p N =
        (81 * p ^ 8 * r ^ 6 / (1 - r ^ 2)) * vMinSyrL2P 0 p N +
        (81 * p ^ 8 * r ^ 8 / (1 - r ^ 2)) * vMinSyrL2P 0 p N := by ring
    rw [hsum_eq]; exact le_trans (add_le_add ht1 ht2) h2b
  · dsimp only; simp only [pow_zero, mul_one, one_mul]
    have h2i := two_mul_inv2ModThreePow (N + 4)
    have hα' : (16 : ZMod (3 ^ (N + 4))) * (inv2ModThreePow (N + 4)) ^ 3 = 2 := by
      calc (16 : ZMod (3 ^ (N + 4))) * (inv2ModThreePow (N + 4)) ^ 3
          = (2 * inv2ModThreePow (N + 4)) ^ 3 * 2 := by ring
        _ = 2 := by rw [h2i, one_pow, one_mul]
    rw [hα']
    have hα := zmod_proj_dyadic_w11 (N + 3) 2 2 0 (by norm_num)
    have hc := zmod_div3_of_eq_three_mul_add_one_w11 (N + 3) (2 + 5) 2 0 (by norm_num)
    exact ⟨hc.1, by simpa using hα, by simpa using hc.2⟩
  · dsimp only; simp only [pow_zero, mul_one, one_mul]
    have h2i := two_mul_inv2ModThreePow (N + 4)
    have hα' : (16 : ZMod (3 ^ (N + 4))) * (inv2ModThreePow (N + 4)) ^ 5 = inv2ModThreePow (N + 4) := by
      calc (16 : ZMod (3 ^ (N + 4))) * (inv2ModThreePow (N + 4)) ^ 5
          = (2 * inv2ModThreePow (N + 4)) ^ 4 * inv2ModThreePow (N + 4) := by ring
        _ = inv2ModThreePow (N + 4) := by rw [h2i, one_pow, one_mul]
    rw [hα']
    have hα := zmod_proj_dyadic_w11 (N + 3) (inv2ModThreePow (N + 4)) 1 1 (by rw [pow_one, h2i]; norm_num)
    have hc := zmod_div3_of_eq_three_mul_add_one_w11 (N + 3) (inv2ModThreePow (N + 4) + 5) 3 1 (by
      rw [pow_one]
      calc (2 : ZMod (3 ^ (N + 4))) * (inv2ModThreePow (N + 4) + 5)
          = (2 * inv2ModThreePow (N + 4)) + 10 := by ring
        _ = 11 := by rw [h2i]; ring
        _ = ((3 * 3 + 2 ^ 1 : ℤ) : ZMod (3 ^ (N + 4))) := by norm_num)
    exact ⟨hc.1, by simpa using hα, by simpa using hc.2⟩

/-- **PAIRWISE-DISJOINT `7`-PATH DUAL-WALK `SHIFT` LOWER BOUNDS (`[JK1C]`, ALL `p ∈ (0, 1)`, ALL `N ≥ 1`)**:
- **`d = 1` (`5` pairwise-disjoint paths)**:
  `((27 p^6 r^6 + 27 p^6 r^{10} + 162 p^8 r^8 + 81 p^8 r^{10}) / (1 - r^2)) E_N ≤ A_1^{(SHIFT)}(N + 4)`,
- **`d = 2` (`2` pairwise-disjoint paths)**:
  `((81 p^8 r^6 + 81 p^8 r^8) / (1 - r^2)) E_N ≤ A_2^{(SHIFT)}(N + 4)`! -/
theorem shift_seven_path_dual_walk_lower_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (N : ℕ) (hN : 1 ≤ N) :
    let r : ℝ := 1 - p
    ((27 * p ^ 6 * r ^ 6 + 27 * p ^ 6 * r ^ 10 + 162 * p ^ 8 * r ^ 8 + 81 * p ^ 8 * r ^ 10) /
        (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤ displacedCorrA 0 p (N + 4) 1 ∧
    ((81 * p ^ 8 * r ^ 6 + 81 * p ^ 8 * r ^ 8) / (1 - r ^ 2)) * vMinSyrL2P 0 p N ≤
      displacedCorrA 0 p (N + 4) 2 :=
  ⟨shift_five_path_d1_lb_w11 hp0 hp1 N hN, shift_two_path_d2_lb_w11 hp0 hp1 N hN⟩

private theorem pow_succ_sub_le_w11 {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    ∀ m : ℕ, a ^ (m + 1) - b ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * a ^ m * (a - b) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      have ha : 0 ≤ a := le_trans hb hba
      have hbm : b ^ (m + 1) ≤ a ^ (m + 1) := pow_le_pow_left₀ hb hba (m + 1)
      have hfac : a ^ (m + 2) - b ^ (m + 2) = a * (a ^ (m + 1) - b ^ (m + 1)) + b ^ (m + 1) * (a - b) := by
        rw [pow_succ' a (m + 1), pow_succ' b (m + 1)]; ring
      rw [hfac]
      have h1 : a * (a ^ (m + 1) - b ^ (m + 1)) ≤ a * (((m + 1 : ℕ) : ℝ) * a ^ m * (a - b)) :=
        mul_le_mul_of_nonneg_left ih ha
      have h2 : b ^ (m + 1) * (a - b) ≤ a ^ (m + 1) * (a - b) :=
        mul_le_mul_of_nonneg_right hbm (sub_nonneg.mpr hba)
      have h3 : a * (((m + 1 : ℕ) : ℝ) * a ^ m * (a - b)) + a ^ (m + 1) * (a - b) =
          ((m + 2 : ℕ) : ℝ) * a ^ (m + 1) * (a - b) := by
        push_cast; rw [pow_succ' a m]; ring
      linarith

/-- **MULTI-PATH DUAL-WALK `SHIFT` BLOWUP (`[JK1C]`, `p ≥ 0.497138`, `9.23×` WAVE 6, ZERO FOURIER!)**:
1. **Exact `5`-Step Positive Inequality (ALL `p ∈ (0, 1)`, ALL `N ≥ 1`)**:
   `apCriticalityLambda 3 p * (1 + multiPathShiftCorr p) * E_N ≤ E_{N + 5}`,
2. **Critical `p = 1 / 2` Exponential Growth**:
   **`(1 + 495 / 65536) * E_N ≤ E_{N + 5}`** for ALL `N ≥ 1`!
3. **Subcritical Blowup (`9.23×` Wave 6!)**:
   For **EVERY `p ∈ [497138 / 1000000, 1)`**, `vMinSyrL2P 0 p N` grows exponentially to `+∞`:
   `∀ M : ℝ, ∃ N : ℕ, M < vMinSyrL2P 0 p N`! -/
theorem multi_path_dual_walk_shift_blowup :
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ N : ℕ, 1 ≤ N →
      apCriticalityLambda 3 p * (1 + multiPathShiftCorr p) * vMinSyrL2P 0 p N ≤
        vMinSyrL2P 0 p (N + 5)) ∧
    (∀ N : ℕ, 1 ≤ N → (1 + 495 / 65536 : ℝ) * vMinSyrL2P 0 (1 / 2) N ≤ vMinSyrL2P 0 (1 / 2) (N + 5)) ∧
    (∀ {p : ℝ}, 497138 / 1000000 ≤ p → p < 1 → ∀ M : ℝ, ∃ N : ℕ, M < vMinSyrL2P 0 p N) := by
  have h5step : ∀ {p : ℝ}, 0 < p → p < 1 → ∀ N : ℕ, 1 ≤ N →
      apCriticalityLambda 3 p * (1 + multiPathShiftCorr p) * vMinSyrL2P 0 p N ≤
        vMinSyrL2P 0 p (N + 5) := by
    intro p hp0 hp1 N hN
    set r : ℝ := 1 - p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have h1mr2 : 0 < 1 - r ^ 2 := by have : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide); linarith
    have hlam_pos : 0 < apCriticalityLambda 3 p := by
      unfold apCriticalityLambda
      have h2mp : 0 < 2 - p := by linarith
      positivity
    have hpos_id := exact_positive_displaced_collision_identity.1 0 hp0 hp1 (N + 4)
    have hsh_eq : vMinShellL2P 0 p (N + 4) = vMinSyrL2P 0 p (N + 5) - vMinSyrL2P 0 p (N + 4) := rfl
    have hE_eq : vMinSyrL2P 0 p (N + 5) =
        apCriticalityLambda 3 p * vMinSyrL2P 0 p (N + 4) +
        2 * apCriticalityLambda 3 p * (1 - r ^ (2 * 3 ^ (N + 4)))⁻¹ *
          ∑ d ∈ Finset.range (3 ^ (N + 4)), r ^ (2 * (d + 1)) * displacedCorrA 0 p (N + 4) (d + 1) := by
      linarith [hpos_id, hsh_eq]
    have hE_mono : vMinSyrL2P 0 p N ≤ vMinSyrL2P 0 p (N + 4) :=
      (vMinSyrL2P_mono 0 hp0 hp1).2.1 N (N + 4) (by omega)
    have hAnn : ∀ d, 0 ≤ displacedCorrA 0 p (N + 4) d := fun d => by
      rw [← (exact_dual_affine_walk_recursion hp0 hp1).2.2.1 0 (N + 4) d]
      exact (exact_dual_affine_walk_recursion hp0 hp1).1 0 (N + 4) _ _
    have hinv_ge1 : 1 ≤ (1 - r ^ (2 * 3 ^ (N + 4)))⁻¹ := by
      have hpow : r ^ (2 * 3 ^ (N + 4)) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
      have hden_pos : 0 < 1 - r ^ (2 * 3 ^ (N + 4)) := by linarith
      have hden_le1 : 1 - r ^ (2 * 3 ^ (N + 4)) ≤ 1 := by
        have : 0 ≤ r ^ (2 * 3 ^ (N + 4)) := by positivity
        linarith
      exact one_le_inv₀ hden_pos |>.mpr hden_le1
    have h3ge : 2 ≤ 3 ^ (N + 4) := by
      have : 3 ^ 1 ≤ 3 ^ (N + 4) := Nat.pow_le_pow_right (by decide) (by omega); omega
    have hsub01 : ({0, 1} : Finset ℕ) ⊆ Finset.range (3 ^ (N + 4)) := by
      intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hsum_d12 :
        r ^ 2 * displacedCorrA 0 p (N + 4) 1 + r ^ 4 * displacedCorrA 0 p (N + 4) 2 ≤
          ∑ d ∈ Finset.range (3 ^ (N + 4)), r ^ (2 * (d + 1)) * displacedCorrA 0 p (N + 4) (d + 1) := by
      calc r ^ 2 * displacedCorrA 0 p (N + 4) 1 + r ^ 4 * displacedCorrA 0 p (N + 4) 2
          = ∑ d ∈ ({0, 1} : Finset ℕ), r ^ (2 * (d + 1)) * displacedCorrA 0 p (N + 4) (d + 1) := by
              rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub01 fun d _ _ =>
              mul_nonneg (by positivity) (hAnn _)
    have h7 := shift_seven_path_dual_walk_lower_bounds hp0 hp1 N hN
    dsimp only at h7
    have hterm2 :
        2 * apCriticalityLambda 3 p *
            (r ^ 2 * (((27 * p ^ 6 * r ^ 6 + 27 * p ^ 6 * r ^ 10 + 162 * p ^ 8 * r ^ 8 +
                81 * p ^ 8 * r ^ 10) / (1 - r ^ 2)) * vMinSyrL2P 0 p N) +
             r ^ 4 * (((81 * p ^ 8 * r ^ 6 + 81 * p ^ 8 * r ^ 8) / (1 - r ^ 2)) * vMinSyrL2P 0 p N)) ≤
        2 * apCriticalityLambda 3 p * (1 - r ^ (2 * 3 ^ (N + 4)))⁻¹ *
          ∑ d ∈ Finset.range (3 ^ (N + 4)), r ^ (2 * (d + 1)) * displacedCorrA 0 p (N + 4) (d + 1) := by
      have h1 : 2 * apCriticalityLambda 3 p ≤ 2 * apCriticalityLambda 3 p * (1 - r ^ (2 * 3 ^ (N + 4)))⁻¹ := by
        calc 2 * apCriticalityLambda 3 p = 2 * apCriticalityLambda 3 p * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hinv_ge1 (by positivity)
      have h2 :
          r ^ 2 * (((27 * p ^ 6 * r ^ 6 + 27 * p ^ 6 * r ^ 10 + 162 * p ^ 8 * r ^ 8 +
              81 * p ^ 8 * r ^ 10) / (1 - r ^ 2)) * vMinSyrL2P 0 p N) +
          r ^ 4 * (((81 * p ^ 8 * r ^ 6 + 81 * p ^ 8 * r ^ 8) / (1 - r ^ 2)) * vMinSyrL2P 0 p N) ≤
          ∑ d ∈ Finset.range (3 ^ (N + 4)), r ^ (2 * (d + 1)) * displacedCorrA 0 p (N + 4) (d + 1) :=
        le_trans (add_le_add (mul_le_mul_of_nonneg_left h7.1 (by positivity))
          (mul_le_mul_of_nonneg_left h7.2 (by positivity))) hsum_d12
      have hE_nn : 0 ≤ vMinSyrL2P 0 p N := le_trans (by norm_num) ((vMinSyrL2P_mono 0 hp0 hp1).2.2 N)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hterm1 : apCriticalityLambda 3 p * vMinSyrL2P 0 p N ≤ apCriticalityLambda 3 p * vMinSyrL2P 0 p (N + 4) :=
      mul_le_mul_of_nonneg_left hE_mono hlam_pos.le
    rw [hE_eq]
    have hcomb :
        apCriticalityLambda 3 p * (1 + multiPathShiftCorr p) * vMinSyrL2P 0 p N =
        apCriticalityLambda 3 p * vMinSyrL2P 0 p N +
          2 * apCriticalityLambda 3 p *
            (r ^ 2 * (((27 * p ^ 6 * r ^ 6 + 27 * p ^ 6 * r ^ 10 + 162 * p ^ 8 * r ^ 8 +
                81 * p ^ 8 * r ^ 10) / (1 - r ^ 2)) * vMinSyrL2P 0 p N) +
             r ^ 4 * (((81 * p ^ 8 * r ^ 6 + 81 * p ^ 8 * r ^ 8) / (1 - r ^ 2)) * vMinSyrL2P 0 p N)) := by
      unfold multiPathShiftCorr; dsimp only [r]; ring
    linarith
  refine ⟨h5step, ?_, ?_⟩
  · intro N hN
    have h := h5step (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) N hN
    have hlam : apCriticalityLambda 3 (1 / 2) = 1 := by unfold apCriticalityLambda; norm_num
    have hcoeff : (1 : ℝ) * (1 + multiPathShiftCorr (1 / 2)) = 1 + 495 / 65536 := by
      unfold multiPathShiftCorr; norm_num
    rw [hlam, hcoeff] at h; exact h
  · intro p hp_lo hp1
    have hp0 : 0 < p := by linarith
    set g : ℝ → ℝ := fun x => apCriticalityLambda 3 x * (1 + multiPathShiftCorr x)
    have hg_gt1 : 1 < g p := by
      by_cases hp_half : p ≤ 1 / 2
      · set p0 : ℝ := 497138 / 1000000
        have hg_p0 : (1 : ℝ) < g p0 := by
          dsimp only [g, p0]; unfold apCriticalityLambda multiPathShiftCorr; norm_num
        have hg_split : ∀ x : ℝ, 0 < x → x < 1 →
            g x = 3 * x / (2 - x) +
              (162 * x ^ 6 * (1 - x) ^ 8 + 162 * x ^ 6 * (1 - x) ^ 12 +
                1458 * x ^ 8 * (1 - x) ^ 10 + 972 * x ^ 8 * (1 - x) ^ 12) / (2 - x) ^ 2 := by
          intro x hx0 hx1; dsimp only [g]; unfold apCriticalityLambda multiPathShiftCorr
          have h2mx : 2 - x ≠ 0 := by linarith
          have h1m : 1 - (1 - x) ^ 2 = x * (2 - x) := by ring
          rw [h1m]; field_simp [hx0.ne', h2mx]; ring
        have hlam_gain : (25 / 10 : ℝ) * (p - p0) ≤ 3 * p / (2 - p) - 3 * p0 / (2 - p0) := by
          have h1 : 2 - p ≠ 0 := by linarith
          have h2 : 2 - p0 ≠ 0 := by dsimp only [p0]; norm_num
          have hdiff : 6 * (p - p0) / ((2 - p) * (2 - p0)) = 3 * p / (2 - p) - 3 * p0 / (2 - p0) := by
            field_simp [h1, h2]; ring
          rw [← hdiff]
          have hden_pos : 0 < (2 - p) * (2 - p0) := by
            have : 0 < 2 - p := by linarith
            have : 0 < 2 - p0 := by dsimp only [p0]; norm_num
            positivity
          have hden_le : (2 - p) * (2 - p0) ≤ 24 / 10 := by
            have hp_lo' : (497138 / 1000000 : ℝ) ≤ p := hp_lo
            dsimp only [p0]; nlinarith
          rw [le_div_iff₀ hden_pos]
          have hmul := mul_le_mul_of_nonneg_left hden_le
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 25 / 10) (sub_nonneg.mpr hp_lo))
          linarith
        -- Uniform Lipschitz drop bound for any monomial C * x^a * (1 - x)^(b+1) / (2 - x)^2!
        have hterm_drop : ∀ (C : ℝ) (a b : ℕ), 0 ≤ C →
            C * p0 ^ a * (1 - p0) ^ (b + 1) / (2 - p0) ^ 2 -
            C * p ^ a * (1 - p) ^ (b + 1) / (2 - p) ^ 2 ≤
            (C * (p0 ^ a / (2 - p0) ^ 2) * ((b + 1 : ℕ) : ℝ) * (1 - p0) ^ b) * (p - p0) := by
          intro C a b hC
          have h2p : 0 < 2 - p := by linarith
          have h2p0 : 0 < 2 - p0 := by dsimp only [p0]; norm_num
          have hmono_x : p0 ^ a / (2 - p0) ^ 2 ≤ p ^ a / (2 - p) ^ 2 := by
            have hnum : p0 ^ a ≤ p ^ a := pow_le_pow_left₀ (by dsimp only [p0]; norm_num) hp_lo a
            have hden : (2 - p) ^ 2 ≤ (2 - p0) ^ 2 := by nlinarith
            exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos h2p) hden
          have hsub_r : (1 - p0) ^ (b + 1) - (1 - p) ^ (b + 1) ≤
              ((b + 1 : ℕ) : ℝ) * (1 - p0) ^ b * (p - p0) := by
            have h := pow_succ_sub_le_w11 (a := 1 - p0) (b := 1 - p) (by linarith) (by linarith) b
            have heq : (1 - p0) - (1 - p) = p - p0 := by ring
            rw [heq] at h; exact h
          have h1mp : 0 ≤ 1 - p := by linarith
          have h1 : C * (p0 ^ a / (2 - p0) ^ 2) * (1 - p) ^ (b + 1) ≤
              C * (p ^ a / (2 - p) ^ 2) * (1 - p) ^ (b + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono_x hC) (by positivity)
          have h2 : C * (p0 ^ a / (2 - p0) ^ 2) * ((1 - p0) ^ (b + 1) - (1 - p) ^ (b + 1)) ≤
              C * (p0 ^ a / (2 - p0) ^ 2) * (((b + 1 : ℕ) : ℝ) * (1 - p0) ^ b * (p - p0)) :=
            mul_le_mul_of_nonneg_left hsub_r (by dsimp only [p0]; positivity)
          have hL : C * p0 ^ a * (1 - p0) ^ (b + 1) / (2 - p0) ^ 2 =
              C * (p0 ^ a / (2 - p0) ^ 2) * (1 - p0) ^ (b + 1) := by ring
          have hR : C * p ^ a * (1 - p) ^ (b + 1) / (2 - p) ^ 2 =
              C * (p ^ a / (2 - p) ^ 2) * (1 - p) ^ (b + 1) := by ring
          rw [hL, hR]; linarith
        have hd1 := hterm_drop 162 6 7 (by norm_num)
        have hd2 := hterm_drop 162 6 11 (by norm_num)
        have hd3 := hterm_drop 1458 8 9 (by norm_num)
        have hd4 := hterm_drop 972 8 11 (by norm_num)
        have hconst_le :
            162 * (p0 ^ 6 / (2 - p0) ^ 2) * ((8 : ℕ) : ℝ) * (1 - p0) ^ 7 +
            162 * (p0 ^ 6 / (2 - p0) ^ 2) * ((12 : ℕ) : ℝ) * (1 - p0) ^ 11 +
            1458 * (p0 ^ 8 / (2 - p0) ^ 2) * ((10 : ℕ) : ℝ) * (1 - p0) ^ 9 +
            972 * (p0 ^ 8 / (2 - p0) ^ 2) * ((12 : ℕ) : ℝ) * (1 - p0) ^ 11 ≤ 25 / 10 := by
          dsimp only [p0]; norm_num
        have hdrop_tot :
            (162 * p0 ^ 6 * (1 - p0) ^ 8 + 162 * p0 ^ 6 * (1 - p0) ^ 12 +
              1458 * p0 ^ 8 * (1 - p0) ^ 10 + 972 * p0 ^ 8 * (1 - p0) ^ 12) / (2 - p0) ^ 2 -
            (162 * p ^ 6 * (1 - p) ^ 8 + 162 * p ^ 6 * (1 - p) ^ 12 +
              1458 * p ^ 8 * (1 - p) ^ 10 + 972 * p ^ 8 * (1 - p) ^ 12) / (2 - p) ^ 2 ≤
            (25 / 10 : ℝ) * (p - p0) := by
          have hmul := mul_le_mul_of_nonneg_right hconst_le (sub_nonneg.mpr hp_lo)
          have hspl0 :
              (162 * p0 ^ 6 * (1 - p0) ^ 8 + 162 * p0 ^ 6 * (1 - p0) ^ 12 +
                1458 * p0 ^ 8 * (1 - p0) ^ 10 + 972 * p0 ^ 8 * (1 - p0) ^ 12) / (2 - p0) ^ 2 =
              162 * p0 ^ 6 * (1 - p0) ^ 8 / (2 - p0) ^ 2 +
              162 * p0 ^ 6 * (1 - p0) ^ 12 / (2 - p0) ^ 2 +
              1458 * p0 ^ 8 * (1 - p0) ^ 10 / (2 - p0) ^ 2 +
              972 * p0 ^ 8 * (1 - p0) ^ 12 / (2 - p0) ^ 2 := by ring
          have hspl :
              (162 * p ^ 6 * (1 - p) ^ 8 + 162 * p ^ 6 * (1 - p) ^ 12 +
                1458 * p ^ 8 * (1 - p) ^ 10 + 972 * p ^ 8 * (1 - p) ^ 12) / (2 - p) ^ 2 =
              162 * p ^ 6 * (1 - p) ^ 8 / (2 - p) ^ 2 +
              162 * p ^ 6 * (1 - p) ^ 12 / (2 - p) ^ 2 +
              1458 * p ^ 8 * (1 - p) ^ 10 / (2 - p) ^ 2 +
              972 * p ^ 8 * (1 - p) ^ 12 / (2 - p) ^ 2 := by ring
          rw [hspl0, hspl]; linarith
        rw [hg_split p hp0 hp1, hg_split p0 (by dsimp only [p0]; norm_num) (by dsimp only [p0]; norm_num)] at *
        linarith
      · push Not at hp_half
        have h2mp : 0 < 2 - p := by linarith
        have hlam_gt1 : 1 < apCriticalityLambda 3 p := by
          unfold apCriticalityLambda
          rw [one_lt_div h2mp]
          linarith
        have h1mp : 0 < 1 - p := by linarith
        have hden : 0 < 1 - (1 - p) ^ 2 := by nlinarith
        have hcorr_pos : 0 < multiPathShiftCorr p := by
          unfold multiPathShiftCorr
          positivity
        dsimp only [g]; nlinarith
    -- Iterate 5-step exponential blowup from N = 1: (g p)^k * E_1 ≤ E_{1 + 5k}!
    have hpow_lb : ∀ k : ℕ, (g p) ^ k ≤ vMinSyrL2P 0 p (1 + 5 * k) := by
      intro k
      induction k with
      | zero =>
          simp only [mul_zero, add_zero, pow_zero]
          exact (vMinSyrL2P_mono 0 hp0 hp1).2.2 1
      | succ k ih =>
          have hstepk := h5step hp0 hp1 (1 + 5 * k) (by omega)
          have hidx : 1 + 5 * (k + 1) = (1 + 5 * k) + 5 := by omega
          rw [hidx, pow_succ']
          exact le_trans (mul_le_mul_of_nonneg_left ih (by linarith)) hstepk
    intro M
    have hε : 0 < g p - 1 := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((max M 0) / (g p - 1))
    refine ⟨1 + 5 * k, ?_⟩
    have hbern : 1 + (k : ℝ) * (g p - 1) ≤ (g p) ^ k := by
      have h := one_add_mul_le_pow (a := g p - 1) (by linarith) k
      simpa only [add_sub_cancel] using h
    have h1 : max M 0 < (k : ℝ) * (g p - 1) := (div_lt_iff₀ hε).mp hk
    have h2 : M ≤ max M 0 := le_max_left M 0
    linarith [hpow_lb k]

-- ============================================================================
-- §4. MASTER CAPSTONE — PHASE 25 PILLAR 1 WAVE 11
-- ============================================================================

/-- **PHASE 25 PILLAR 1 WAVE 11 MASTER CAPSTONE (`[JK1A–C]` + `[JL1B–C]`)**:
Unifies ALL THREE Wall-1 breakthroughs:
1. **Exact General-`p` Zero-Cutoff Shell-Cancellation Identity (`[JK1A]` + `[JL1B]`)**:
   ALL `v_min : ℕ`, ALL `p ∈ (0, 1)`, ALL `N : ℕ`, strictly positive damping on `(0, 1 / 2]`,
   and exact `N = 0, 1` closed forms (`2 / 3`, `10 / 21` at `p = 1 / 2`),
2. **Exact All-`m ≥ 1` Coset-Lumping & Rank-`1` `{v_3(β) = 0}` Excursion Schur Operator `E_B^{(m)}(γ)` (`[JK1B]` + `[JL1C]`)**:
   ALL-`m ≥ 1` spectral `m`-invariance (`ρ(E_B^{(m)}) = w_11 + w_21^2 / (1 - w_11)` via strictly positive left
   eigenvector `V_m` for ALL `m ≥ 1`), universal sharpening `1 - ρ(E_B) = (1 - Φ)(1 - w_11 + w_21) / (1 - w_11)`,
   `TRUE < 901 / 1000`, `V ≥ 2 < 518 / 1000` + unweighted `L^∞` row sum `< 964 / 1000 < 1`,
   `SHIFT > 2195 / 1000`, and `γ = 3 / 4` `12×` phase chasm `12 * ρ_TRUE < ρ_SHIFT`,
3. **`7`-Path Multi-Path Dual-Walk `SHIFT` Blowup (`[JK1C]`, ZERO Fourier!)**:
   Critical `(1 + 495 / 65536) E_N ≤ E_{N + 5}` AND subcritical blowup for **ALL `p ∈ [497138 / 1000000, 1)` (`9.23×` Wave 6!)**. -/
theorem wall_one_zero_cutoff_shell_cancellation_excursion_schur_and_multi_path_shift_blowup_master :
    -- (1) [JK1A] + [JL1B] Exact General-p Zero-Cutoff Shell-Cancellation Identity
    ((∀ {p : ℝ}, 0 < p → p ≤ 1 / 2 → ∀ k : ℕ,
        0 < (1 - apCriticalityLambda 3 p) + apCriticalityLambda 3 p * shellCancelCoeffP p k) ∧
      (∀ (v_min : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ N : ℕ,
        HasSum
          (fun d : ℕ =>
            2 * apCriticalityLambda 3 p * (1 - p) ^ (2 * (d + 1)) *
              ∑ k ∈ Finset.range N, if 3 ^ k ∣ d + 1 then 0 else pureShellDispCorr v_min p k (d + 1))
          (vMinShellL2P v_min p N +
            ∑ k ∈ Finset.range N,
              ((1 - apCriticalityLambda 3 p) + apCriticalityLambda 3 p * shellCancelCoeffP p k) *
                vMinShellL2P v_min p k -
            (apCriticalityLambda 3 p * (1 + (1 - p) ^ 2) / (1 - (1 - p) ^ 2) - 1))) ∧
      (∀ v_min : ℕ, vMinShellL2P v_min (1 / 2) 0 = 2 / 3 ∧ vMinShellL2P v_min (1 / 2) 1 = 10 / 21)) ∧
    -- (2) [JK1B] + [JL1C] All-m ≥ 1 Rank-1 Excursion Schur Operator, m-Invariance, Sharpening & 12× Chasm
    ((∀ (v_min m : ℕ), 1 ≤ m → ∀ {p γ : ℝ}, 0 < p → p < 1 → 0 ≤ γ →
        aff3ExcursionW11 v_min p γ < 1 →
        ∀ (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (lam : ℝ),
          (∀ α β, ((α.val : ℕ) : ZMod 3) ≠ 0 → ((β.val : ℕ) : ZMod 3) ≠ 0 → 0 ≤ φ α β) →
          (∃ α β, ((α.val : ℕ) : ZMod 3) ≠ 0 ∧ ((β.val : ℕ) : ZMod 3) ≠ 0 ∧ 0 < φ α β) →
          (∀ α β, ((α.val : ℕ) : ZMod 3) ≠ 0 → ((β.val : ℕ) : ZMod 3) ≠ 0 →
            fracDualWalkExcursionOp v_min p γ m φ α β = lam * φ α β) →
          lam = aff3ExcursionRho v_min p γ) ∧
      (∀ (v_min : ℕ) {p γ : ℝ}, 0 < p → p < 1 → 0 ≤ γ → aff3ExcursionW11 v_min p γ < 1 →
        fracMomentPhi v_min p γ < 1 →
        aff3ExcursionRho v_min p γ < fracMomentPhi v_min p γ ∧ aff3ExcursionRho v_min p γ < 1) ∧
      (aff3ExcursionRho 1 (1 / 2) (1 / 2) < 901 / 1000 ∧
        aff3ExcursionRho 2 (1 / 2) (1 / 2) < 518 / 1000 ∧
        (∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 →
          fracDualWalkExcursionOp 2 (1 / 2) (1 / 2) 1 (fun _ _ => 1) a b < 964 / 1000) ∧
        2195 / 1000 < aff3ExcursionRho 0 (1 / 2) (1 / 2) ∧
        12 * aff3ExcursionRho 1 (1 / 2) (3 / 4) < aff3ExcursionRho 0 (1 / 2) (3 / 4))) ∧
    -- (3) [JK1C] 7-Path Multi-Path Dual-Walk SHIFT Blowup (9.23× Wave 6, ZERO Fourier!)
    ((∀ N : ℕ, 1 ≤ N → (1 + 495 / 65536 : ℝ) * vMinSyrL2P 0 (1 / 2) N ≤ vMinSyrL2P 0 (1 / 2) (N + 5)) ∧
      (∀ {p : ℝ}, 497138 / 1000000 ≤ p → p < 1 → ∀ M : ℝ, ∃ N : ℕ, M < vMinSyrL2P 0 p N)) := by
  have h1 := exact_general_p_zero_cutoff_shell_cancellation_identity
  have h2 := excursion_schur_operator_rank_one_all_m_invariance_and_chasm
  have h3 := multi_path_dual_walk_shift_blowup
  exact ⟨⟨h1.2.1, h1.2.2.1, h1.2.2.2.2.2⟩,
    ⟨fun v_min m hm {_p _γ} hp0 hp1 hγ0 hw => (h2.1 v_min m hm hp0 hp1 hγ0 hw).2.2,
      fun v_min {_p _γ} hp0 hp1 hγ0 hw => (h2.2.1 v_min hp0 hp1 hγ0 hw).2.1,
      ⟨h2.2.2.1.2, h2.2.2.2.1.2.1, h2.2.2.2.1.2.2, h2.2.2.2.2.1.2, h2.2.2.2.2.2.2.2.2.2⟩⟩,
    ⟨h3.2.1, h3.2.2⟩⟩

end WallOneZeroCutoffShellCancellationExcursionSchurOperatorAndMultiPathShiftBlowup

end
