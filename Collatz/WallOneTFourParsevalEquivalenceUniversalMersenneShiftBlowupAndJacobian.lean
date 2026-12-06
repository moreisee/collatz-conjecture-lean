module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Collatz.WallOneSharpNineSeventhsBoundAndAllDPositiveConeLasotaYorkeBarrier

@[expose] public section

/-!
# Phase 25 Pillar 1 Wave 6 — Exact `T_4`-Orbit Parseval Equivalence (`shellL2 = 10/21 + T4exc`), Universal All-Odd-`a` Supermultiplicative Affine-Collision Blowup (ALL Mersenne `a = 2^t - 1` + `a = 5, 9`), Exact `3`-Adic `T_4`-Jacobian `2^{v_min}`, & Zero-Mean Pure `T_4`-Cosine Barrier #8 (`[IY1A–B]` + `[IZ1A–B]`)

Pure deep Wall-1 operator, Fourier, and `a`-adic transfer theory (ZERO prime tables, ZERO `4ℤ` witness ladders):

1. **§1 Exact `T_4`-Orbit Parseval Identity & Exact Critical Wall-1 Equivalence (`[IY1A]`)**:
   - Proves `T_4(u) = 4u + 1` is a single full `3^m`-cycle on `ZMod (3^m)` coinciding identically with
     `a ↦ (4^a mod 3^(m+1)) / 3`.
   - Proves the exact `T_4`-orbit Parseval identity for ANY `μ` under `markovOpP p m`, and for BOTH
     `syrL2P p (m + 1)` (`TRUE`, `V ≥ 1`) AND `shiftedSyrL2P p (m + 1)` (`SHIFT`, `V ≥ 0`) across ALL `p ∈ (0, 1)`:
     `E[h_{m+1}^2] = ∑_η ‖dft3 m (tFourVec m μ_m) η‖^2 · tFourParsevalKernel p (2π η / 3^m)`,
     where `tFourParsevalKernel p θ = 3 p^2 (1 + (1 - p)^2) / (1 - 2 (1 - p)^2 cos θ + (1 - p)^4) > 0`.
   - At critical Collatz `p = 1/2`, separates the 3 exact modes `η ∈ {0, ±3^n}` (`1 · (2/3) + 2 · (1/3) · (-2/7) = 10/21`),
     proving UNCONDITIONALLY for EVERY `n : ℕ`:
     **`shellL2 n = 10 / 21 + tFourExcess n`** AND **`shiftedShellL2P (1/2) (n + 1) = 10 / 21 + shiftedTFourExcess n`**,
     yielding the exact Wall-1 equivalence `(∃ C, ∀ n, shellL2 n ≤ C) ↔ (∃ C, ∀ n, tFourExcess n ≤ C)`!

2. **§2 Universal All-Odd-`a` Supermultiplicative Affine-Collision Blowup Engine + Universal Mersenne `a = 2^t - 1` (`∀ t ≥ 2`) & Non-Mersenne `a = 5, 9` Subcritical `SHIFT_a` Blowup (`[IY1B]` + `[IZ1B]`)**:
   - Constructs `shiftedSyrMeasureAP a p m : ZMod (a ^ m) → ℝ` for EVERY odd `a ≥ 3` and proves
     the exact `1`-step functional equation, non-negativity, finite-word lower bound, AND the universal
     supermultiplicative affine-collision lower bound `a^{q L} ∑ (shiftedSyrMeasureAP a p (q * L))^2 ≥ Z_{L, B}^{(a)}(p)^q`.
   - Proves the reusable single-collision-family blowup theorem: ANY single `L`-step affine collision
     with `w₁ 0 ≠ w₂ 0` forces strictly subcritical blowup `∃ p < 2/(a + 1)` (`Λ(a, p) < 1`) with `a^{q L} ∑ (μ̃_{qL}^{(a,p)})^2 → +∞`!
   - Fires on:
     * **ALL infinitely many Mersenne multipliers `a = 2^t - 1` (`∀ t ≥ 2`: `3, 7, 15, 31, 63, ...`)** via `L = 4`
       `(0, 0, 2t, k) ↔ (1, 0, t - 1, k + t)` (`W_a = a^3 + 2a^2 + 3a + 1`),
     * **Collatz `a = 3`**: exact `Z_4(1/2) ≥ 1 + 27/8192` & explicit `p = 4997 / 10000 < 1/2` blowup,
     * **Non-Mersenne `a = 5` (`L = 4`, `W = 187`, `p < 1/3`)** and **`a = 9` (`L = 5`, `W = 8203`, `p < 1/5`)**,
     contrasted with `TRUE_a`'s ZERO affine collisions for ALL odd `a ≥ 3` (`true_genWordRat_injective`)!

3. **§3 Exact All-`m ≥ 4`, All-`v_min` `3`-Adic `T_4`-Orbit Jacobian `2^{v_min}` & All-`p` Zero-Mean Pure `T_4`-Cosine Amplification Barrier #8 (`[IZ1A]`)**:
   - Proves via exact `3`-adic LTE (`4^{3^{r+1}} - 1 = 3^{r+2} u_{r+1}` with `u_{r+1} ≡ u_r mod 9`) that for
     EVERY `v_min : ℕ` and EVERY `m ≥ 4`, the leading-branch `T_4`-orbit pullback `pi_lead` satisfies
     **`pi_lead (k_* + 3^(m-2)) - pi_lead k_* = 2^{v_min} · 3^(m-3)` in `ZMod (3^(m-1))`**,
     separating neutral `SHIFT` (`v_min = 0 ⇒ 1:1` lock) from hyperbolic `TRUE` (`v_min = 1 ⇒ 2×` stretch) and `V ≥ 2, 3` (`4×, 8×`).
   - Proves **Barrier #8** unconditionally for ALL `p ∈ (0, 1)` and ALL `m ≥ 2`: the explicit zero-mean
     pure `T_4`-cosine mode `tFourCosMode m` (`∑ = 0`) has exact `1`-step `L^2` amplification factor
     `tFourParsevalKernel p (2π / 3^m) → 3 (1 + (1 - p)^2) / (2 - p)^2 > 3/2 > 1` (and at critical `p = 1/2`,
     `> 25 / 19` for ALL `m ≥ 2` and `→ 5/3`)!
-/

namespace WallOneTFourParsevalEquivalenceUniversalMersenneShiftBlowupAndJacobian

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

-- ============================================================================
-- §1. EXACT `T_4`-ORBIT PARSEVAL IDENTITY & `shellL2 = 10/21 + T4exc` (`[IY1A]`)
-- ============================================================================

/-- `k`-th iterate of `T_4(u) = 4u + 1` on `ZMod (3^m)`. -/
def tFourIter (m : ℕ) : ℕ → ZMod (3 ^ m) → ZMod (3 ^ m)
  | 0, u => u
  | k + 1, u => 4 * tFourIter m k u + 1

/-- Pullback of `μ : ZMod (3^m) → ℝ` along the single full `T_4`-orbit `a ↦ T_4^{a.val}(0)`. -/
def tFourVec (m : ℕ) (μ : ZMod (3 ^ m) → ℝ) (a : ZMod (3 ^ m)) : ℝ :=
  μ (tFourIter m a.val 0)

/-- Strictly positive `T_4`-orbit Parseval kernel `K_p(θ) = 3 p^2 (1 + (1 - p)^2) / (1 - 2(1 - p)^2 cos θ + (1 - p)^4)`. -/
noncomputable def tFourParsevalKernel (p θ : ℝ) : ℝ :=
  3 * p ^ 2 * (1 + (1 - p) ^ 2) / (1 - 2 * (1 - p) ^ 2 * Real.cos θ + (1 - p) ^ 4)

/-- Exact critical `p = 1/2` `T_4`-orbit excess `T4exc(n)` over `η ∉ {0, 3^n, 2 · 3^n}` for `TRUE` (`V ≥ 1`). -/
noncomputable def tFourExcess (n : ℕ) : ℝ :=
  ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter
      (fun η => η ≠ 0 ∧ η ≠ ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) ∧
                η ≠ ((2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))),
    ‖dft3 (n + 1) (fun a => (tFourVec (n + 1) (syrMeasureP (1 / 2) (n + 1)) a : ℂ)) η‖ ^ 2 *
      ((8 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)) - 2) /
       (17 - 8 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ))))

/-- Exact critical `p = 1/2` `T_4`-orbit excess `T4exc^{SH}(n)` over `η ∉ {0, 3^n, 2 · 3^n}` for `SHIFT` (`V ≥ 0`). -/
noncomputable def shiftedTFourExcess (n : ℕ) : ℝ :=
  ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter
      (fun η => η ≠ 0 ∧ η ≠ ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) ∧
                η ≠ ((2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))),
    ‖dft3 (n + 1) (fun a => (tFourVec (n + 1) (shiftedSyrMeasureP (1 / 2) (n + 1)) a : ℂ)) η‖ ^ 2 *
      ((8 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)) - 2) /
       (17 - 8 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ))))

private theorem three_mul_tFourIter_add_one (m k : ℕ) :
    ((3 * (tFourIter m k 0).val + 1 : ℕ) : ZMod (3 ^ (m + 1))) = (4 : ZMod (3 ^ (m + 1))) ^ k := by
  induction k with
  | zero => simp [tFourIter]
  | succ k ih =>
      dsimp only [tFourIter]
      set u := tFourIter m k 0
      have h3m_dvd : 3 ^ (m + 1) ∣ 3 * 3 ^ m := by rw [pow_succ']
      have hmod : (4 * u + 1 : ZMod (3 ^ m)).val = (4 * u.val + 1) % 3 ^ m := by
        have hc : (4 * u + 1 : ZMod (3 ^ m)) = ((4 * u.val + 1 : ℕ) : ZMod (3 ^ m)) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hc, ZMod.val_natCast]
      have hdiv := Nat.div_add_mod (4 * u.val + 1) (3 ^ m)
      have h3eq : 3 * ((4 * u.val + 1) % 3 ^ m) + 1 + 3 ^ (m + 1) * ((4 * u.val + 1) / 3 ^ m) =
          4 * (3 * u.val + 1) := by
        have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        rw [h3p]
        nlinarith [hdiv]
      have hcast := congrArg (fun n : ℕ => (n : ZMod (3 ^ (m + 1)))) h3eq
      have hzero : ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 1))) = 0 := ZMod.natCast_self _
      rw [Nat.cast_add, Nat.cast_mul, hzero, zero_mul, add_zero] at hcast
      push_cast at hcast
      rw [hmod]
      have hlhs : ((3 * ((4 * u.val + 1) % 3 ^ m) + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
          3 * (((4 * u.val + 1) % 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) + 1 := by push_cast; rfl
      have hrhs : (4 : ZMod (3 ^ (m + 1))) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
          4 * (3 * (u.val : ZMod (3 ^ (m + 1))) + 1) := by push_cast; rfl
      rw [hlhs, hcast, ← hrhs, ih, ← pow_succ']

/-- Exact equivalence between the `T_4`-orbit `a ↦ T_4^{a.val}(0)` and the multiplicative-log map
`a ↦ (4^a mod 3^(m+1)) / 3`, proving `T_4(u) = 4u + 1` is a single full `3^m`-cycle on `ZMod (3^m)`! -/
theorem tFourIter_eq_fourPowMod_div3_and_full_cycle (m : ℕ) :
    (∀ a : ZMod (3 ^ m),
      tFourIter m a.val 0 = (((fourPowMod m a).val / 3 : ℕ) : ZMod (3 ^ m))) ∧
    Function.Bijective (fun a : ZMod (3 ^ m) => tFourIter m a.val 0) ∧
    tFourIter m (3 ^ m) 0 = 0 := by
  have heq : ∀ a : ZMod (3 ^ m),
      tFourIter m a.val 0 = (((fourPowMod m a).val / 3 : ℕ) : ZMod (3 ^ m)) := by
    intro a
    have hlt : 3 * (tFourIter m a.val 0).val + 1 < 3 ^ (m + 1) := by
      have hu := (tFourIter m a.val 0).val_lt
      have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
    have hval : (fourPowMod m a).val = 3 * (tFourIter m a.val 0).val + 1 := by
      unfold fourPowMod
      rw [← three_mul_tFourIter_add_one m a.val, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval, show (3 * (tFourIter m a.val 0).val + 1) / 3 = (tFourIter m a.val 0).val by omega,
      ZMod.natCast_zmod_val]
  refine ⟨heq, ?_, ?_⟩
  · have hf : (fun a : ZMod (3 ^ m) => tFourIter m a.val 0) =
        (fun a : ZMod (3 ^ m) => (((fourPowMod m a).val / 3 : ℕ) : ZMod (3 ^ m))) := funext heq
    rw [hf]; exact fourPowMod_bijective_div3 m
  · have h4 : (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = 1 := by
      have h2 : (2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = -1 := two_pow_three_pow_eq_neg_one m
      calc (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)
          = ((2 : ZMod (3 ^ (m + 1))) ^ 2) ^ (3 ^ m) := by norm_num
        _ = ((2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
        _ = (-1) ^ 2 := by rw [h2]
        _ = 1 := by norm_num
    have h1 := three_mul_tFourIter_add_one m (3 ^ m)
    rw [h4] at h1
    have hlt : 3 * (tFourIter m (3 ^ m) 0).val + 1 < 3 ^ (m + 1) := by
      have hu := (tFourIter m (3 ^ m) 0).val_lt
      have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hv
    have h1val : (1 : ZMod (3 ^ (m + 1))).val = 1 := by
      have hgt1 : 1 < 3 ^ (m + 1) := by
        have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide); omega
      have : Fact (1 < 3 ^ (m + 1)) := ⟨hgt1⟩
      exact ZMod.val_one (3 ^ (m + 1))
    rw [h1val] at hv
    exact ZMod.val_injective (3 ^ m) (by rw [ZMod.val_zero]; omega)

theorem tFourVec_eq_multLogVec (m : ℕ) (μ : ZMod (3 ^ m) → ℝ) :
    tFourVec m μ = multLogVec m μ := by
  funext a; unfold tFourVec multLogVec
  rw [(tFourIter_eq_fourPowMod_div3_and_full_cycle m).1 a]

theorem tFourParsevalKernel_eq_lambda_add_multLogKernel {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (θ : ℝ) :
    apCriticalityLambda 3 p + multLogKernel p θ = tFourParsevalKernel p θ := by
  unfold apCriticalityLambda multLogKernel tFourParsevalKernel
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h2p : 0 < 2 - p := by linarith
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hden1 : 0 < 1 + r ^ 4 - 2 * r ^ 2 * Real.cos θ := by
    have h1 : (1 - r ^ 2) ^ 2 > 0 := sq_pos_of_pos (by nlinarith)
    have h2 : 2 * r ^ 2 * Real.cos θ ≤ 2 * r ^ 2 := by nlinarith
    linarith [show (1 - r ^ 2) ^ 2 = 1 + r ^ 4 - 2 * r ^ 2 by ring]
  have hden2 : 1 - 2 * r ^ 2 * Real.cos θ + r ^ 4 = 1 + r ^ 4 - 2 * r ^ 2 * Real.cos θ := by ring
  change 3 * p / (2 - p) + 6 * p * r ^ 2 / (2 - p) * ((Real.cos θ - r ^ 2) / (1 + r ^ 4 - 2 * r ^ 2 * Real.cos θ)) =
    3 * p ^ 2 * (1 + r ^ 2) / (1 - 2 * r ^ 2 * Real.cos θ + r ^ 4)
  rw [hden2]
  field_simp [h2p.ne', hden1.ne']
  have hp_eq : p = 1 - r := by dsimp only [r]; ring
  rw [hp_eq]; ring

theorem tFourParsevalKernel_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (θ : ℝ) :
    0 < tFourParsevalKernel p θ := by
  unfold tFourParsevalKernel
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hden : 0 < 1 - 2 * r ^ 2 * Real.cos θ + r ^ 4 := by
    have h1 : (1 - r ^ 2) ^ 2 > 0 := sq_pos_of_pos (by nlinarith)
    have h2 : 2 * r ^ 2 * Real.cos θ ≤ 2 * r ^ 2 := by nlinarith
    linarith [show (1 - r ^ 2) ^ 2 = 1 - 2 * r ^ 2 + r ^ 4 by ring]
  exact div_pos (by positivity) hden

private theorem sum_e3_mul_eq_zero (m : ℕ) (x : ZMod (3 ^ m)) (hx : x ≠ 0) :
    ∑ η : ZMod (3 ^ m), e3 m (η * x) = 0 := by
  have hne1 : e3 m x ≠ 1 := e3_ne_one_of_ne_zero hx
  have hshift : e3 m x * ∑ η : ZMod (3 ^ m), e3 m (η * x) = ∑ η : ZMod (3 ^ m), e3 m (η * x) := by
    rw [Finset.mul_sum]
    let e : ZMod (3 ^ m) ≃ ZMod (3 ^ m) := Equiv.addRight 1
    refine Fintype.sum_equiv e _ _ fun η => ?_
    have he : e η = η + 1 := rfl
    rw [he, ← e3_add]; congr 1; ring
  have hfac : (e3 m x - 1) * ∑ η : ZMod (3 ^ m), e3 m (η * x) = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)

private theorem parseval_dft3_real (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    ∑ η : ZMod (3 ^ m), ‖dft3 m (fun a => (f a : ℂ)) η‖ ^ 2 =
      ((3 ^ m : ℕ) : ℝ) * ∑ a : ZMod (3 ^ m), (f a) ^ 2 := by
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
    rw [Complex.ofReal_sum]
    simp_rw [hns]
    have hinv : ∀ x : ZMod (3 ^ m), ∑ η : ZMod (3 ^ m), e3 m (η * x) =
        if x = 0 then ((3 ^ m : ℕ) : ℂ) else 0 := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp only [mul_zero, e3_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one, ↓reduceIte]
      · simp only [hx, ↓reduceIte]; exact sum_e3_mul_eq_zero m x hx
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
      · intro b _ hne
        have hne0 : b - a ≠ 0 := sub_ne_zero.mpr hne
        simp only [hne0, ↓reduceIte, mul_zero]
      · intro h; exact (h (Finset.mem_univ a)).elim
    rw [hcoll, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun a _ => by push_cast; rfl
  exact_mod_cast hC

/-- **EXACT `T_4`-ORBIT PARSEVAL IDENTITY FOR `markovOpP p m` (`∀ p ∈ (0, 1)`, `∀ m : ℕ`, `∀ μ`)**:
`3^(m+1) ∑_x (markovOpP p m μ x)^2 = ∑_η ‖dft3 m (tFourVec m μ) η‖^2 · tFourParsevalKernel p (2π η / 3^m)`! -/
theorem markovOpP_l2_eq_tFour_parseval {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (μ : ZMod (3 ^ m) → ℝ) :
    ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (markovOpP p m μ x) ^ 2 =
      ∑ η : ZMod (3 ^ m),
        ‖dft3 m (fun a => (tFourVec m μ a : ℂ)) η‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) := by
  -- Use markovOpP_l2_eq_multLog_dft_general (via markovOpP_l2_autocorr_exact + step reduction)!
  -- Actually even simpler: directly invoke the proof via v(y) = markovOpP p m μ (inv2 * y) and
  -- syrL2P_step_eq_multLog_dft_general! Wait: we can derive it directly from markovOpP_l2_autocorr_exact
  -- OR prove it in 15 lines from step_eq_multLog_dft_w5? Let's check!
  have hdft :
      ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (markovOpP p m μ x) ^ 2 -
        apCriticalityLambda 3 p * (((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (μ y) ^ 2) =
      ∑ η : ZMod (3 ^ m),
        ‖dft3 m (fun a => (tFourVec m μ a : ℂ)) η‖ ^ 2 *
          multLogKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) := by
    let v : ZMod (3 ^ (m + 1)) → ℝ := fun y => markovOpP p m μ (inv2ModThreePow (m + 1) * y)
    have hv_step : ∀ y : ZMod (3 ^ (m + 1)),
        v y = (1 - p) * v (2 * y) +
          p * if y.val % 3 = 1 then μ ((y.val / 3 : ℕ) : ZMod (3 ^ m)) else 0 := by
      intro y
      have hs := markovOpP_step_eq hp0 hp1 m μ (inv2ModThreePow (m + 1) * y)
      have h2i : (2 : ZMod (3 ^ (m + 1))) * (inv2ModThreePow (m + 1) * y) = y := by
        rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
      have h2v : inv2ModThreePow (m + 1) * (2 * y) = y := by
        rw [← mul_assoc, mul_comm (inv2ModThreePow (m + 1)) 2, two_mul_inv2ModThreePow, one_mul]
      dsimp only [v]; rw [h2i] at hs; rw [h2v]; exact hs
    have hv_l2 : ∑ y : ZMod (3 ^ (m + 1)), (v y) ^ 2 =
        ∑ x : ZMod (3 ^ (m + 1)), (markovOpP p m μ x) ^ 2 := by
      let eInv2 : ZMod (3 ^ (m + 1)) ≃ ZMod (3 ^ (m + 1)) :=
        { toFun := fun y => inv2ModThreePow (m + 1) * y
          invFun := fun x => 2 * x
          left_inv := fun y => by dsimp only; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
          right_inv := fun x => by
            dsimp only; rw [← mul_assoc, mul_comm (inv2ModThreePow (m + 1)) 2,
              two_mul_inv2ModThreePow, one_mul] }
      exact Fintype.sum_equiv eInv2 _ _ fun _ => rfl
    have hgen := markovStepL2_eq_multLog_dft hp0 hp1 m μ v hv_step
    rw [hv_l2, ← tFourVec_eq_multLogVec] at hgen
    exact hgen
  have hbij : ∑ a : ZMod (3 ^ m), (tFourVec m μ a) ^ 2 = ∑ y : ZMod (3 ^ m), (μ y) ^ 2 := by
    let eT4 := Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle m).2.1
    exact Fintype.sum_equiv eT4 _ _ fun _ => rfl
  have hpars := parseval_dft3_real m (tFourVec m μ)
  rw [hbij] at hpars
  have hadd :
      apCriticalityLambda 3 p * (((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (μ y) ^ 2) +
        ∑ η : ZMod (3 ^ m),
          ‖dft3 m (fun a => (tFourVec m μ a : ℂ)) η‖ ^ 2 *
            multLogKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) =
      ∑ η : ZMod (3 ^ m),
        ‖dft3 m (fun a => (tFourVec m μ a : ℂ)) η‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) := by
    rw [← hpars, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [← tFourParsevalKernel_eq_lambda_add_multLogKernel hp0 hp1]; ring
  linarith

/-- **EXACT `T_4`-ORBIT PARSEVAL IDENTITY FOR BOTH `TRUE` (`syrL2P`) AND `SHIFT` (`shiftedSyrL2P`) (`[IY1A]`)**:
For EVERY `p ∈ (0, 1)` and EVERY `m : ℕ`:
1. `syrL2P p (m + 1) = ∑ η, ‖dft3 m (tFourVec m (syrMeasureP p m)) η‖^2 · tFourParsevalKernel p (2π η / 3^m)`,
2. `shiftedSyrL2P p (m + 1) = ∑ η, ‖dft3 m (tFourVec m (shiftedSyrMeasureP p m)) η‖^2 · tFourParsevalKernel p (2π η / 3^m)`! -/
theorem syrL2P_and_shifted_eq_tFour_parseval {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    (syrL2P p (m + 1) =
      ∑ η : ZMod (3 ^ m),
        ‖dft3 m (fun a => (tFourVec m (syrMeasureP p m) a : ℂ)) η‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))) ∧
    (shiftedSyrL2P p (m + 1) =
      ∑ η : ZMod (3 ^ m),
        ‖dft3 m (fun a => (tFourVec m (shiftedSyrMeasureP p m) a : ℂ)) η‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))) := by
  have hboth := syrL2P_and_shifted_step_eq_multLog_dft hp0 hp1 m
  have hbij : ∀ (μ : ZMod (3 ^ m) → ℝ),
      ∑ η : ZMod (3 ^ m), ‖dft3 m (fun a => (tFourVec m μ a : ℂ)) η‖ ^ 2 =
        ((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (μ y) ^ 2 := by
    intro μ
    rw [parseval_dft3_real]
    congr 1
    let eT4 := Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle m).2.1
    exact Fintype.sum_equiv eT4 _ _ fun _ => rfl
  constructor
  · have h1 := hboth.1
    rw [← tFourVec_eq_multLogVec] at h1
    have hp1' : syrL2P p m = ∑ η : ZMod (3 ^ m),
        ‖dft3 m (fun a => (tFourVec m (syrMeasureP p m) a : ℂ)) η‖ ^ 2 := (hbij _).symm
    have hsum :
        apCriticalityLambda 3 p * syrL2P p m +
          ∑ η : ZMod (3 ^ m),
            ‖dft3 m (fun a => (tFourVec m (syrMeasureP p m) a : ℂ)) η‖ ^ 2 *
              multLogKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) =
        ∑ η : ZMod (3 ^ m),
          ‖dft3 m (fun a => (tFourVec m (syrMeasureP p m) a : ℂ)) η‖ ^ 2 *
            tFourParsevalKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) := by
      rw [hp1', Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [← tFourParsevalKernel_eq_lambda_add_multLogKernel hp0 hp1]; ring
    linarith
  · have h2 := hboth.2
    rw [← tFourVec_eq_multLogVec] at h2
    have hp2' : shiftedSyrL2P p m = ∑ η : ZMod (3 ^ m),
        ‖dft3 m (fun a => (tFourVec m (shiftedSyrMeasureP p m) a : ℂ)) η‖ ^ 2 := (hbij _).symm
    have hsum :
        apCriticalityLambda 3 p * shiftedSyrL2P p m +
          ∑ η : ZMod (3 ^ m),
            ‖dft3 m (fun a => (tFourVec m (shiftedSyrMeasureP p m) a : ℂ)) η‖ ^ 2 *
              multLogKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) =
        ∑ η : ZMod (3 ^ m),
          ‖dft3 m (fun a => (tFourVec m (shiftedSyrMeasureP p m) a : ℂ)) η‖ ^ 2 *
            tFourParsevalKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) := by
      rw [hp2', Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [← tFourParsevalKernel_eq_lambda_add_multLogKernel hp0 hp1]; ring
    linarith

private theorem multLogKernel_half_eq (θ : ℝ) :
    multLogKernel (1 / 2) θ = (8 * Real.cos θ - 2) / (17 - 8 * Real.cos θ) := by
  unfold multLogKernel
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have h1 : (1 + (1 - (1 / 2 : ℝ)) ^ 4 - 2 * (1 - (1 / 2 : ℝ)) ^ 2 * Real.cos θ) ≠ 0 := by linarith
  have h2 : (17 - 8 * Real.cos θ) ≠ 0 := by linarith
  field_simp [h1, h2]; ring

private theorem cos_two_pi_div_three_val : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private theorem sin_two_pi_div_three_val : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private theorem three_mode_dft_norm_sq_mod3_law (n : ℕ) (u : ZMod (3 ^ (n + 1)) → ℝ)
    (h0 : ∀ a : ZMod (3 ^ (n + 1)), a.val % 3 = 0 → u a = 0)
    (hsum1 : ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun a => a.val % 3 = 1), u a = 1 / 3 ∨
             ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun a => a.val % 3 = 1), u a = 2 / 3)
    (htot : ∑ a : ZMod (3 ^ (n + 1)), u a = 1) :
    ‖dft3 (n + 1) (fun a => (u a : ℂ)) 0‖ ^ 2 = 1 ∧
    ‖dft3 (n + 1) (fun a => (u a : ℂ)) ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))‖ ^ 2 = 1 / 3 ∧
    ‖dft3 (n + 1) (fun a => (u a : ℂ)) ((2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))‖ ^ 2 = 1 / 3 := by
  let A1 := (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun a => a.val % 3 = 1)
  let A2 := (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun a => a.val % 3 = 2)
  have hdisj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [A1, A2, Finset.mem_filter] at ha1 ha2; omega
  have hsplit : ∀ f : ZMod (3 ^ (n + 1)) → ℂ, (∀ a, a.val % 3 = 0 → f a = 0) →
      ∑ a : ZMod (3 ^ (n + 1)), f a = ∑ a ∈ A1, f a + ∑ a ∈ A2, f a := by
    intro f hf0
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_).symm
    simp only [Finset.mem_union, A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact hf0 a (by omega)
  let S1 : ℝ := ∑ a ∈ A1, u a
  let S2 : ℝ := ∑ a ∈ A2, u a
  have hS12 : S1 + S2 = 1 := by
    have hsplitR : ∑ a : ZMod (3 ^ (n + 1)), u a = S1 + S2 := by
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_).symm
      simp only [Finset.mem_union, A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact h0 a (by omega)
    linarith
  have hdft0 : ‖dft3 (n + 1) (fun a => (u a : ℂ)) 0‖ ^ 2 = 1 := by
    unfold dft3
    simp only [zero_mul, e3_zero, mul_one, ← Complex.ofReal_sum, htot, Complex.ofReal_one,
      norm_one, one_pow]
  -- Evaluate e3 (n + 1) ((c * 3^n) * a) using ω = exp(2πi/3)!
  have he3_third : ∀ (c : ℕ) (a : ZMod (3 ^ (n + 1))),
      e3 (n + 1) (((c * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) * a) =
        Complex.exp (Complex.I * (2 * Real.pi * (((c * a.val) % 3 : ℕ) : ℝ) / 3)) := by
    intro c a
    have hc : ((c * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) * a =
        ((c * a.val * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [hc, e3_eq_exp_ofReal]
    have hmod : (c * a.val * 3 ^ n) % 3 ^ (n + 1) = ((c * a.val) % 3) * 3 ^ n := by
      have haux : ∀ k : ℕ, (k * 3 ^ n) % 3 ^ (n + 1) = (k % 3) * 3 ^ n := fun k => by
        rw [pow_succ' 3 n, Nat.mul_mod_mul_right]
      exact haux (c * a.val)
    rw [ZMod.val_natCast, hmod]
    congr 1; push_cast
    have h3ne : (3 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    rw [pow_succ' (3 : ℂ) n]
    field_simp [h3ne]
  let ω : ℂ := Complex.exp (Complex.I * (2 * Real.pi / 3))
  have hω_re_im : ω = ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [ω]
    rw [show Complex.I * (2 * (Real.pi : ℂ) / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      cos_two_pi_div_three_val, sin_two_pi_div_three_val]
  have hω2_re_im : Complex.exp (Complex.I * (2 * Real.pi * 2 / 3)) =
      ((-1 / 2 : ℝ) : ℂ) + ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I := by
    rw [show Complex.I * (2 * (Real.pi : ℂ) * 2 / 3) = ((2 * Real.pi * 2 / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hc2 : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
      rw [show 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
        Real.cos_two_pi_sub, cos_two_pi_div_three_val]
    have hs2 : Real.sin (2 * Real.pi * 2 / 3) = -(Real.sqrt 3 / 2) := by
      rw [show 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
        Real.sin_two_pi_sub, sin_two_pi_div_three_val]
    rw [hc2, hs2]
  have hnorm_pair : ∀ (x y : ℝ), (x = 1 / 3 ∧ y = 2 / 3 ∨ x = 2 / 3 ∧ y = 1 / 3) →
      ‖(x : ℂ) * ω + (y : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * 2 / 3))‖ ^ 2 = 1 / 3 := by
    intro x y hxy
    rw [← Complex.normSq_eq_norm_sq, hω_re_im, hω2_re_im, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul, Complex.add_im, Complex.mul_im,
      zero_add]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · nlinarith
    · nlinarith
  have hdft1 : ‖dft3 (n + 1) (fun a => (u a : ℂ)) ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))‖ ^ 2 = 1 / 3 := by
    unfold dft3
    rw [hsplit _ (fun a ha => by dsimp only; rw [h0 a ha, Complex.ofReal_zero, zero_mul])]
    have hA1 : ∑ a ∈ A1, (u a : ℂ) * e3 (n + 1) (((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) * a) = (S1 : ℂ) * ω := by
      have hpt : ∀ a ∈ A1, (u a : ℂ) * e3 (n + 1) (((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) * a) = (u a : ℂ) * ω := by
        intro a ha; simp only [A1, Finset.mem_filter] at ha
        have h1 : ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) = ((1 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by simp
        rw [h1, he3_third 1 a, one_mul, ha.2]; dsimp only [ω]; push_cast; simp only [mul_one]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, ← Complex.ofReal_sum]
    have hA2 : ∑ a ∈ A2, (u a : ℂ) * e3 (n + 1) (((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) * a) =
        (S2 : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * 2 / 3)) := by
      have hpt : ∀ a ∈ A2, (u a : ℂ) * e3 (n + 1) (((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) * a) =
          (u a : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * 2 / 3)) := by
        intro a ha; simp only [A2, Finset.mem_filter] at ha
        have h1 : ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) = ((1 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by simp
        rw [h1, he3_third 1 a, one_mul, ha.2]; push_cast; rfl
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, ← Complex.ofReal_sum]
    rw [hA1, hA2]
    exact hnorm_pair S1 S2 (by rcases hsum1 with h | h; left; exact ⟨h, by linarith⟩; right; exact ⟨h, by linarith⟩)
  have hdft2 : ‖dft3 (n + 1) (fun a => (u a : ℂ)) ((2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))‖ ^ 2 = 1 / 3 := by
    unfold dft3
    rw [hsplit _ (fun a ha => by dsimp only; rw [h0 a ha, Complex.ofReal_zero, zero_mul])]
    have hA1 : ∑ a ∈ A1, (u a : ℂ) * e3 (n + 1) (((2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) * a) =
        (S1 : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * 2 / 3)) := by
      have hpt : ∀ a ∈ A1, (u a : ℂ) * e3 (n + 1) (((2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) * a) =
          (u a : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * 2 / 3)) := by
        intro a ha; simp only [A1, Finset.mem_filter] at ha
        rw [he3_third 2 a, show (2 * a.val) % 3 = 2 by omega]; push_cast; rfl
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, ← Complex.ofReal_sum]
    have hA2 : ∑ a ∈ A2, (u a : ℂ) * e3 (n + 1) (((2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) * a) = (S2 : ℂ) * ω := by
      have hpt : ∀ a ∈ A2, (u a : ℂ) * e3 (n + 1) (((2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) * a) = (u a : ℂ) * ω := by
        intro a ha; simp only [A2, Finset.mem_filter] at ha
        rw [he3_third 2 a, show (2 * a.val) % 3 = 1 by omega]; dsimp only [ω]; push_cast; simp only [mul_one]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, ← Complex.ofReal_sum]
    rw [hA1, hA2, add_comm]
    exact hnorm_pair S2 S1 (by rcases hsum1 with h | h; right; exact ⟨by linarith, h⟩; left; exact ⟨by linarith, h⟩)
  exact ⟨hdft0, hdft1, hdft2⟩

private theorem shiftedSyrMeasureP_mod3_zero_and_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    (∀ x : ZMod (3 ^ (n + 1)), x.val % 3 = 0 → shiftedSyrMeasureP p (n + 1) x = 0) ∧
    (∀ x : ZMod (3 ^ (n + 1)), x.val % 3 = 2 →
      shiftedSyrMeasureP p (n + 1) x = (1 - p) * shiftedSyrMeasureP p (n + 1) (2 * x)) ∧
    (∑ x : ZMod (3 ^ (n + 1)), shiftedSyrMeasureP p (n + 1) x = 1) := by
  have hmod3_2 : ∀ (j : ℕ) (z : ZMod (3 ^ (n + 1))), ((2 : ZMod (3 ^ (n + 1))) ^ j * z).val % 3 =
      (2 ^ j * z.val) % 3 := by
    intro j z
    have h3dvd : 3 ∣ 3 ^ (n + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    have hc : (2 : ZMod (3 ^ (n + 1))) ^ j * z = ((2 ^ j * z.val : ℕ) : ZMod (3 ^ (n + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
  have h0 : ∀ x : ZMod (3 ^ (n + 1)), x.val % 3 = 0 → shiftedSyrMeasureP p (n + 1) x = 0 := by
    intro x hx
    unfold shiftedSyrMeasureP
    have hzero : ∀ j ∈ Finset.range (2 * 3 ^ n),
        p * (1 - p) ^ j *
          (if ((2 : ZMod (3 ^ (n + 1))) ^ j * x).val % 3 = 1 then
            shiftedSyrMeasureP p n (((((2 : ZMod (3 ^ (n + 1))) ^ j * x).val / 3 : ℕ) : ZMod (3 ^ n)))
          else 0) = 0 := by
      intro j _
      have hm0 : ((2 : ZMod (3 ^ (n + 1))) ^ j * x).val % 3 = 0 := by
        rw [hmod3_2, Nat.mul_mod, hx, mul_zero, Nat.zero_mod]
      rw [hm0]; simp only [Nat.zero_ne_one, ↓reduceIte, mul_zero]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  have h2 : ∀ x : ZMod (3 ^ (n + 1)), x.val % 3 = 2 →
      shiftedSyrMeasureP p (n + 1) x = (1 - p) * shiftedSyrMeasureP p (n + 1) (2 * x) := by
    intro x hx
    have hs := shiftedSyrMeasureP_step_eq hp0 hp1 n x
    rw [hx] at hs; simp only [Nat.reduceEqDiff, ↓reduceIte, mul_zero, add_zero] at hs
    exact hs
  have hsum_all : ∀ k : ℕ, ∑ x : ZMod (3 ^ k), shiftedSyrMeasureP p k x = 1 := by
    intro k
    induction k with
    | zero =>
        unfold shiftedSyrMeasureP
        simp only [pow_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
          Nat.cast_one, mul_one]
    | succ k ihk =>
        have hstep_sum : ∑ x : ZMod (3 ^ (k + 1)), shiftedSyrMeasureP p (k + 1) x =
            (1 - p) * ∑ x : ZMod (3 ^ (k + 1)), shiftedSyrMeasureP p (k + 1) (2 * x) +
            p * ∑ x : ZMod (3 ^ (k + 1)),
              if x.val % 3 = 1 then shiftedSyrMeasureP p k ((x.val / 3 : ℕ) : ZMod (3 ^ k)) else 0 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => shiftedSyrMeasureP_step_eq hp0 hp1 k x
        have hmul2 : ∑ x : ZMod (3 ^ (k + 1)), shiftedSyrMeasureP p (k + 1) (2 * x) =
            ∑ x : ZMod (3 ^ (k + 1)), shiftedSyrMeasureP p (k + 1) x := by
          let e2 : ZMod (3 ^ (k + 1)) ≃ ZMod (3 ^ (k + 1)) :=
            { toFun := fun x => 2 * x
              invFun := fun y => inv2ModThreePow (k + 1) * y
              left_inv := fun x => by
                dsimp only; rw [← mul_assoc, mul_comm (inv2ModThreePow (k + 1)) 2,
                  two_mul_inv2ModThreePow, one_mul]
              right_inv := fun y => by dsimp only; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul] }
          exact Fintype.sum_equiv e2 _ _ fun _ => rfl
        have hmod1 : ∑ x : ZMod (3 ^ (k + 1)),
            (if x.val % 3 = 1 then shiftedSyrMeasureP p k ((x.val / 3 : ℕ) : ZMod (3 ^ k)) else 0) =
            ∑ y : ZMod (3 ^ k), shiftedSyrMeasureP p k y := by
          have hsub : ∑ x : ZMod (3 ^ (k + 1)),
              (if x.val % 3 = 1 then shiftedSyrMeasureP p k ((x.val / 3 : ℕ) : ZMod (3 ^ k)) else 0) =
              ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (k + 1)))).filter (fun x => x.val % 3 = 1),
                shiftedSyrMeasureP p k ((x.val / 3 : ℕ) : ZMod (3 ^ k)) := by
            rw [← Finset.sum_filter]
          rw [hsub]
          refine (Finset.sum_bij (fun (y : ZMod (3 ^ k)) _ => ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (k + 1))))
            ?_ ?_ ?_ ?_).symm
          · intro y _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hlt : 3 * y.val + 1 < 3 ^ (k + 1) := by
              have := y.val_lt; have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k; omega
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
          · intro y₁ _ y₂ _ h
            have hv := congrArg ZMod.val h
            have hlt1 : 3 * y₁.val + 1 < 3 ^ (k + 1) := by
              have := y₁.val_lt; have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k; omega
            have hlt2 : 3 * y₂.val + 1 < 3 ^ (k + 1) := by
              have := y₂.val_lt; have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k; omega
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
            exact ZMod.val_injective (3 ^ k) (by omega)
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            have hlt : x.val / 3 < 3 ^ k := by
              have := x.val_lt; have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k; omega
            refine ⟨((x.val / 3 : ℕ) : ZMod (3 ^ k)), Finset.mem_univ _, ?_⟩
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, show 3 * (x.val / 3) + 1 = x.val by omega,
              ZMod.natCast_zmod_val]
          · intro y _
            have hlt : 3 * y.val + 1 < 3 ^ (k + 1) := by
              have := y.val_lt; have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k; omega
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
              show (3 * y.val + 1) / 3 = y.val by omega, ZMod.natCast_zmod_val]
        rw [hmul2, hmod1, ihk] at hstep_sum
        nlinarith
  exact ⟨h0, h2, hsum_all (n + 1)⟩

/-- **EXACT CRITICAL `p = 1/2` WALL-1 `T_4`-ORBIT EQUIVALENCE (`[IY1A]` — ALL `n : ℕ`, BOTH `TRUE` & `SHIFT`!)**:
1. For EVERY `n : ℕ`: **`shellL2 n = 10 / 21 + tFourExcess n`** (`TRUE`, `V ≥ 1`),
2. For EVERY `n : ℕ`: **`shiftedShellL2P (1 / 2) (n + 1) = 10 / 21 + shiftedTFourExcess n`** (`SHIFT`, `V ≥ 0`),
3. Exact base values at `n = 0`: **`shellL2 0 = 10 / 21`** and **`shiftedShellL2P (1 / 2) 1 = 10 / 21`**,
4. **EXACT WALL-1 EQUIVALENCE**: **`(∃ C, ∀ n, shellL2 n ≤ C) ↔ (∃ C, ∀ n, tFourExcess n ≤ C)`**! -/
theorem shellL2_eq_ten_twentyfirsts_add_tFourExcess_and_wall_one_iff :
    (∀ n : ℕ, shellL2 n = 10 / 21 + tFourExcess n) ∧
    (∀ n : ℕ, shiftedShellL2P (1 / 2) (n + 1) = 10 / 21 + shiftedTFourExcess n) ∧
    (shellL2 0 = 10 / 21 ∧ shiftedShellL2P (1 / 2) 1 = 10 / 21) ∧
    ((∃ C : ℝ, ∀ n : ℕ, shellL2 n ≤ C) ↔ (∃ C : ℝ, ∀ n : ℕ, tFourExcess n ≤ C)) := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hlam : apCriticalityLambda 3 (1 / 2) = 1 := by unfold apCriticalityLambda; norm_num
  -- Shared 3-mode extraction helper for ANY u satisfying mod-3 (0, 1/3, 2/3) or (0, 2/3, 1/3)!
  have hsplit_3modes : ∀ (n : ℕ) (u : ZMod (3 ^ (n + 1)) → ℝ),
      (∀ a : ZMod (3 ^ (n + 1)), a.val % 3 = 0 → u a = 0) →
      (∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun a => a.val % 3 = 1), u a = 1 / 3 ∨
       ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun a => a.val % 3 = 1), u a = 2 / 3) →
      (∑ a : ZMod (3 ^ (n + 1)), u a = 1) →
      ∑ η : ZMod (3 ^ (n + 1)),
          ‖dft3 (n + 1) (fun a => (u a : ℂ)) η‖ ^ 2 *
            multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)) =
        10 / 21 +
        ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter
            (fun η => η ≠ 0 ∧ η ≠ ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) ∧
                      η ≠ ((2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))),
          ‖dft3 (n + 1) (fun a => (u a : ℂ)) η‖ ^ 2 *
            ((8 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)) - 2) /
             (17 - 8 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)))) := by
    intro n u hu0 hus1 hutot
    let η1 : ZMod (3 ^ (n + 1)) := ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))
    let η2 : ZMod (3 ^ (n + 1)) := ((2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))
    have h3pos : 0 < 3 ^ n := by positivity
    have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
    have hη1_val : η1.val = 3 ^ n := by dsimp only [η1]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hη2_val : η2.val = 2 * 3 ^ n := by dsimp only [η2]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hne01 : (0 : ZMod (3 ^ (n + 1))) ≠ η1 := fun h => by
      have hv := congrArg ZMod.val h; rw [ZMod.val_zero, hη1_val] at hv; omega
    have hne02 : (0 : ZMod (3 ^ (n + 1))) ≠ η2 := fun h => by
      have hv := congrArg ZMod.val h; rw [ZMod.val_zero, hη2_val] at hv; omega
    have hne12 : η1 ≠ η2 := fun h => by
      have hv := congrArg ZMod.val h; rw [hη1_val, hη2_val] at hv; omega
    let S3 : Finset (ZMod (3 ^ (n + 1))) := {0, η1, η2}
    let Rest := (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter
      (fun η => η ≠ 0 ∧ η ≠ η1 ∧ η ≠ η2)
    have hdisj : Disjoint S3 Rest := by
      rw [Finset.disjoint_left]; intro η h1 h2
      simp only [S3, Rest, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2
      rcases h1 with rfl | rfl | rfl
      · exact h2.1 rfl
      · exact h2.2.1 rfl
      · exact h2.2.2 rfl
    have hunion : S3 ∪ Rest = Finset.univ := by
      ext η; simp only [Finset.mem_union, S3, Rest, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h0' : η = 0
      · left; left; exact h0'
      · by_cases h1' : η = η1
        · left; right; left; exact h1'
        · by_cases h2' : η = η2
          · left; right; right; exact h2'
          · right; exact ⟨h0', h1', h2'⟩
    have hsum_split :
        ∑ η : ZMod (3 ^ (n + 1)),
            ‖dft3 (n + 1) (fun a => (u a : ℂ)) η‖ ^ 2 *
              multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)) =
        (∑ η ∈ S3,
            ‖dft3 (n + 1) (fun a => (u a : ℂ)) η‖ ^ 2 *
              multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ))) +
        (∑ η ∈ Rest,
            ‖dft3 (n + 1) (fun a => (u a : ℂ)) η‖ ^ 2 *
              multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ))) := by
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsum_split]
    have hrest_eq :
        ∑ η ∈ Rest,
            ‖dft3 (n + 1) (fun a => (u a : ℂ)) η‖ ^ 2 *
              multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)) =
        ∑ η ∈ Rest,
            ‖dft3 (n + 1) (fun a => (u a : ℂ)) η‖ ^ 2 *
              ((8 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)) - 2) /
               (17 - 8 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)))) :=
      Finset.sum_congr rfl fun η _ => by rw [multLogKernel_half_eq]
    rw [hrest_eq]; congr 1
    have hS3_eval :
        ∑ η ∈ S3,
            ‖dft3 (n + 1) (fun a => (u a : ℂ)) η‖ ^ 2 *
              multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)) =
        ‖dft3 (n + 1) (fun a => (u a : ℂ)) 0‖ ^ 2 *
          multLogKernel (1 / 2) (2 * Real.pi * ((0 : ZMod (3 ^ (n + 1))).val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)) +
        ‖dft3 (n + 1) (fun a => (u a : ℂ)) η1‖ ^ 2 *
          multLogKernel (1 / 2) (2 * Real.pi * (η1.val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)) +
        ‖dft3 (n + 1) (fun a => (u a : ℂ)) η2‖ ^ 2 *
          multLogKernel (1 / 2) (2 * Real.pi * (η2.val : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)) := by
      dsimp only [S3]
      rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
        Finset.sum_singleton]; ring
    rw [hS3_eval]
    obtain ⟨hn0, hn1, hn2⟩ := three_mode_dft_norm_sq_mod3_law n u hu0 hus1 hutot
    rw [hn0, hn1, hn2, ZMod.val_zero, hη1_val, hη2_val]
    have hK0 : multLogKernel (1 / 2) (2 * Real.pi * ((0 : ℕ) : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)) = 2 / 3 := by
      rw [multLogKernel_half_eq]; simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]; norm_num
    have hK1 : multLogKernel (1 / 2) (2 * Real.pi * ((3 ^ n : ℕ) : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)) = -2 / 7 := by
      rw [multLogKernel_half_eq]
      have harg : 2 * Real.pi * ((3 ^ n : ℕ) : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ) = 2 * Real.pi / 3 := by
        rw [h3p]; push_cast; have hpos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
        field_simp [hpos.ne']
      rw [harg, cos_two_pi_div_three_val]; norm_num
    have hK2 : multLogKernel (1 / 2) (2 * Real.pi * ((2 * 3 ^ n : ℕ) : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)) = -2 / 7 := by
      rw [multLogKernel_half_eq]
      have harg : 2 * Real.pi * ((2 * 3 ^ n : ℕ) : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ) = 2 * Real.pi - 2 * Real.pi / 3 := by
        rw [h3p]; push_cast; have hpos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
        field_simp [hpos.ne']; ring
      rw [harg, Real.cos_two_pi_sub, cos_two_pi_div_three_val]; norm_num
    rw [hK0, hK1, hK2]; norm_num
  -- Helper: tFourIter preserves mod 3!
  have ht4_mod3 : ∀ (n : ℕ) (a : ZMod (3 ^ (n + 1))), (tFourIter (n + 1) a.val 0).val % 3 = a.val % 3 := by
    intro n a
    have h1 := (tFourIter_eq_fourPowMod_div3_and_full_cycle (n + 1)).1 a
    rw [h1]
    have hlt : (fourPowMod (n + 1) a).val / 3 < 3 ^ (n + 1) := by
      have h := (fourPowMod (n + 1) a).val_lt; have h3p : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1); omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have h9dvd : 9 ∣ 3 ^ (n + 2) := by
      have : 3 ^ (n + 2) = 9 * 3 ^ n := by rw [pow_add]; norm_num; ring
      rw [this]; exact dvd_mul_right 9 _
    have h4mod9 : ∀ k : ℕ, 4 ^ k % 9 = if k % 3 = 0 then 1 else if k % 3 = 1 then 4 else 7 := by
      intro k; induction k with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega
    have hmod9 : (fourPowMod (n + 1) a).val % 9 = 4 ^ a.val % 9 := by
      unfold fourPowMod
      have hc : (4 : ZMod (3 ^ (n + 2))) ^ a.val = ((4 ^ a.val : ℕ) : ZMod (3 ^ (n + 2))) := by push_cast; rfl
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h9dvd]
    have hdiv9 : ∀ k : ℕ, (k / 3) % 3 = (k % 9) / 3 := fun k => by omega
    rw [hdiv9, hmod9, h4mod9 a.val]; split_ifs <;> omega
  have hbij_mod_sum : ∀ (n c : ℕ) (μ : ZMod (3 ^ (n + 1)) → ℝ),
      ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun a => a.val % 3 = c), tFourVec (n + 1) μ a =
      ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun x => x.val % 3 = c), μ x := by
    intro n c μ
    refine Finset.sum_bij (fun a _ => tFourIter (n + 1) a.val 0) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [ht4_mod3, ha]
    · intro a₁ _ a₂ _ h; exact (tFourIter_eq_fourPowMod_div3_and_full_cycle (n + 1)).2.1.1 h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨a, ha⟩ := (tFourIter_eq_fourPowMod_div3_and_full_cycle (n + 1)).2.1.2 x
      dsimp only at ha
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha⟩
      rw [← ht4_mod3 n a, ha, hx]
    · intro _ _; rfl
  have hbij_mul2 : ∀ (n : ℕ) (μ : ZMod (3 ^ (n + 1)) → ℝ),
      ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun x => x.val % 3 = 1), μ (2 * x) =
      ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun y => y.val % 3 = 2), μ y := by
    intro n μ
    have h3dvd : 3 ∣ 3 ^ (n + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    refine Finset.sum_bij (fun x _ => (2 : ZMod (3 ^ (n + 1))) * x) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hc : (2 : ZMod (3 ^ (n + 1))) * x = ((2 * x.val : ℕ) : ZMod (3 ^ (n + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.mul_mod, hx]
    · intro x₁ _ x₂ _ h
      have := congrArg (inv2ModThreePow (n + 1) * ·) h
      rw [← mul_assoc, ← mul_assoc, mul_comm (inv2ModThreePow (n + 1)) 2,
        two_mul_inv2ModThreePow, one_mul, one_mul] at this
      exact this
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨inv2ModThreePow (n + 1) * y, ?_, by rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hc : (2 : ZMod (3 ^ (n + 1))) * (inv2ModThreePow (n + 1) * y) =
          ((2 * (inv2ModThreePow (n + 1) * y).val : ℕ) : ZMod (3 ^ (n + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      have h2m := congrArg (fun z : ZMod (3 ^ (n + 1)) => z.val % 3) hc
      rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul, hy, ZMod.val_natCast,
        Nat.mod_mod_of_dvd _ h3dvd] at h2m; omega
    · intro _ _; rfl
  -- 1. TRUE (V ≥ 1): shellL2 n = 10/21 + tFourExcess n
  have htrue : ∀ n : ℕ, shellL2 n = 10 / 21 + tFourExcess n := by
    intro n
    rw [← shellL2P_half_eq_shellL2 n]
    unfold shellL2P
    have hstep := (syrL2P_and_shifted_step_eq_multLog_dft hp0 hp1 (n + 1)).1
    rw [hlam, one_mul, ← tFourVec_eq_multLogVec] at hstep
    rw [hstep]
    let μ := syrMeasureP (1 / 2) (n + 1)
    have hμ0 : ∀ x : ZMod (3 ^ (n + 1)), x.val % 3 = 0 → μ x = 0 :=
      syrMeasureP_mod3_zero_eq_zero (1 / 2) n
    have hμ1 : ∀ x : ZMod (3 ^ (n + 1)), x.val % 3 = 1 → μ x = (1 / 2 : ℝ) * μ (2 * x) := by
      intro x hx
      have h := syrMeasureP_mod3_one_eq_mul_two hp0 hp1 n x hx
      linarith
    have hμtot : ∑ x : ZMod (3 ^ (n + 1)), μ x = 1 := syrMeasureP_sum_eq_one hp0 hp1 (n + 1)
    have hu0 : ∀ a : ZMod (3 ^ (n + 1)), a.val % 3 = 0 → tFourVec (n + 1) μ a = 0 := by
      intro a ha; unfold tFourVec; apply hμ0; rw [ht4_mod3]; exact ha
    have hutot : ∑ a : ZMod (3 ^ (n + 1)), tFourVec (n + 1) μ a = 1 := by
      let eT4 := Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle (n + 1)).2.1
      rw [Fintype.sum_equiv eT4 (tFourVec (n + 1) μ) μ fun _ => rfl]; exact hμtot
    have hS1_eq : ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun a => a.val % 3 = 1),
        tFourVec (n + 1) μ a = 1 / 3 := by
      rw [hbij_mod_sum]
      have hrel : ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun x => x.val % 3 = 1), μ x =
          (1 / 2 : ℝ) * ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun y => y.val % 3 = 2), μ y := by
        rw [← hbij_mul2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => hμ1 x (Finset.mem_filter.mp hx).2
      have hsplit : ∑ x : ZMod (3 ^ (n + 1)), μ x =
          (∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun x => x.val % 3 = 1), μ x) +
          (∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun x => x.val % 3 = 2), μ x) := by
        have hdisj : Disjoint
            ((Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun x => x.val % 3 = 1))
            ((Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun x => x.val % 3 = 2)) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
        rw [← Finset.sum_union hdisj]
        refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hμ0 x (by omega)
      linarith
    exact hsplit_3modes n (tFourVec (n + 1) μ) hu0 (Or.inl hS1_eq) hutot
  -- 2. SHIFT (V ≥ 0): shiftedShellL2P (1/2) (n + 1) = 10/21 + shiftedTFourExcess n
  have hshift : ∀ n : ℕ, shiftedShellL2P (1 / 2) (n + 1) = 10 / 21 + shiftedTFourExcess n := by
    intro n
    unfold shiftedShellL2P
    have hstep := (syrL2P_and_shifted_step_eq_multLog_dft hp0 hp1 (n + 1)).2
    rw [hlam, one_mul, ← tFourVec_eq_multLogVec] at hstep
    rw [hstep]
    let μ := shiftedSyrMeasureP (1 / 2) (n + 1)
    obtain ⟨hμ0, hμ2', hμtot⟩ := shiftedSyrMeasureP_mod3_zero_and_two hp0 hp1 n
    have hμ2 : ∀ x : ZMod (3 ^ (n + 1)), x.val % 3 = 2 → μ x = (1 / 2 : ℝ) * μ (2 * x) := by
      intro x hx; have h := hμ2' x hx; linarith
    have hu0 : ∀ a : ZMod (3 ^ (n + 1)), a.val % 3 = 0 → tFourVec (n + 1) μ a = 0 := by
      intro a ha; unfold tFourVec; apply hμ0; rw [ht4_mod3]; exact ha
    have hutot : ∑ a : ZMod (3 ^ (n + 1)), tFourVec (n + 1) μ a = 1 := by
      let eT4 := Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle (n + 1)).2.1
      rw [Fintype.sum_equiv eT4 (tFourVec (n + 1) μ) μ fun _ => rfl]; exact hμtot
    have hS1_eq : ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun a => a.val % 3 = 1),
        tFourVec (n + 1) μ a = 2 / 3 := by
      rw [hbij_mod_sum]
      have hbij21 : ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun x => x.val % 3 = 2), μ (2 * x) =
          ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun y => y.val % 3 = 1), μ y := by
        have h3dvd : 3 ∣ 3 ^ (n + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
        refine Finset.sum_bij (fun x _ => (2 : ZMod (3 ^ (n + 1))) * x) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have hc : (2 : ZMod (3 ^ (n + 1))) * x = ((2 * x.val : ℕ) : ZMod (3 ^ (n + 1))) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.mul_mod, hx]
        · intro x₁ _ x₂ _ h
          have := congrArg (inv2ModThreePow (n + 1) * ·) h
          rw [← mul_assoc, ← mul_assoc, mul_comm (inv2ModThreePow (n + 1)) 2,
            two_mul_inv2ModThreePow, one_mul, one_mul] at this
          exact this
        · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨inv2ModThreePow (n + 1) * y, ?_, by rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hc : (2 : ZMod (3 ^ (n + 1))) * (inv2ModThreePow (n + 1) * y) =
              ((2 * (inv2ModThreePow (n + 1) * y).val : ℕ) : ZMod (3 ^ (n + 1))) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          have h2m := congrArg (fun z : ZMod (3 ^ (n + 1)) => z.val % 3) hc
          rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul, hy, ZMod.val_natCast,
            Nat.mod_mod_of_dvd _ h3dvd] at h2m; omega
        · intro _ _; rfl
      have hrel : ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun x => x.val % 3 = 2), μ x =
          (1 / 2 : ℝ) * ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun y => y.val % 3 = 1), μ y := by
        rw [← hbij21, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => hμ2 x (Finset.mem_filter.mp hx).2
      have hsplit : ∑ x : ZMod (3 ^ (n + 1)), μ x =
          (∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun x => x.val % 3 = 1), μ x) +
          (∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun x => x.val % 3 = 2), μ x) := by
        have hdisj : Disjoint
            ((Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun x => x.val % 3 = 1))
            ((Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun x => x.val % 3 = 2)) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
        rw [← Finset.sum_union hdisj]
        refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hμ0 x (by omega)
      linarith
    exact hsplit_3modes n (tFourVec (n + 1) μ) hu0 (Or.inr hS1_eq) hutot
  have hbase0 : tFourExcess 0 = 0 ∧ shiftedTFourExcess 0 = 0 := by
    have hemp : (Finset.univ : Finset (ZMod (3 ^ 1))).filter
        (fun η => η ≠ 0 ∧ η ≠ ((3 ^ 0 : ℕ) : ZMod (3 ^ 1)) ∧ η ≠ ((2 * 3 ^ 0 : ℕ) : ZMod (3 ^ 1))) = ∅ := by
      decide
    constructor
    · unfold tFourExcess; rw [hemp, Finset.sum_empty]
    · unfold shiftedTFourExcess; rw [hemp, Finset.sum_empty]
  refine ⟨htrue, hshift, ⟨by rw [htrue 0, hbase0.1, add_zero], by rw [hshift 0, hbase0.2, add_zero]⟩, ?_⟩
  constructor
  · rintro ⟨C, hC⟩; exact ⟨C - 10 / 21, fun n => by linarith [htrue n, hC n]⟩
  · rintro ⟨C, hC⟩; exact ⟨C + 10 / 21, fun n => by linarith [htrue n, hC n]⟩

-- ============================================================================
-- §2. UNIVERSAL ALL-ODD-`a` SUPERMULTIPLICATIVE AFFINE-COLLISION BLOWUP ENGINE
--     + ALL MERSENNE `a = 2^t - 1` (`∀ t ≥ 2`) & `a = 5, 9` (`[IY1B]` + `[IZ1B]`)
-- ============================================================================

/-- Multiplicative inverse of `2` modulo `a ^ m` for any odd `a`: `((a^m + 1) / 2 : ZMod (a^m))`. -/
def inv2ModOddPow (a m : ℕ) : ZMod (a ^ m) :=
  (((a ^ m + 1) / 2 : ℕ) : ZMod (a ^ m))

theorem two_mul_inv2ModOddPow {a : ℕ} (ha : a % 2 = 1) (m : ℕ) :
    (2 : ZMod (a ^ m)) * inv2ModOddPow a m = 1 := by
  have hodd : a ^ m % 2 = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih, ha]
  have hnat : 2 * ((a ^ m + 1) / 2) = a ^ m + 1 := by omega
  unfold inv2ModOddPow
  have hc : (2 : ZMod (a ^ m)) * (((a ^ m + 1) / 2 : ℕ) : ZMod (a ^ m)) =
      ((2 * ((a ^ m + 1) / 2) : ℕ) : ZMod (a ^ m)) := by push_cast; rfl
  rw [hc, hnat, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private theorem two_pow_totient_eq_one {a : ℕ} (ha : a % 2 = 1) (ha3 : 3 ≤ a) (m : ℕ) :
    (2 : ZMod (a ^ (m + 1))) ^ (Nat.totient (a ^ (m + 1))) = 1 := by
  have hne : NeZero (a ^ (m + 1)) := ⟨by positivity⟩
  have hcop : Nat.Coprime 2 (a ^ (m + 1)) := by
    refine Nat.Coprime.pow_right (m + 1) ?_
    exact (Nat.coprime_two_left).mpr (Nat.odd_iff.mpr ha)
  let u : (ZMod (a ^ (m + 1)))ˣ := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod (a ^ (m + 1))) = 2 := ZMod.coe_unitOfCoprime 2 hcop
  have h1 := ZMod.pow_totient u
  have h2 := congrArg Units.val h1
  rw [Units.val_pow_eq_pow_val, hu, Units.val_one] at h2
  exact h2

/-- General odd-`a` shifted (`V ≥ 0`, geometric `p (1 - p)^v`) `a`-adic Syracuse measure on `ZMod (a ^ m)`. -/
noncomputable def shiftedSyrMeasureAP (a : ℕ) (p : ℝ) : (m : ℕ) → ZMod (a ^ m) → ℝ
  | 0 => fun _ => 1
  | m + 1 => fun x =>
      let T := Nat.totient (a ^ (m + 1))
      ((1 - (1 - p) ^ T)⁻¹) *
        ∑ j ∈ Finset.range T,
          p * (1 - p) ^ j *
            (if ((2 : ZMod (a ^ (m + 1))) ^ j * x).val % a = 1 then
              shiftedSyrMeasureAP a p m
                (((((2 : ZMod (a ^ (m + 1))) ^ j * x).val / a : ℕ) : ZMod (a ^ m)))
            else 0)

/-- General odd-`a` shifted (`V ≥ 0`, geometric `p (1 - p)^v`) `a`-adic Syracuse `L^2` energy:
`a^m ∑_{k = 0}^{a^m - 1} (shiftedSyrMeasureAP a p m k)^2` (typeclass-free across all `a : ℕ`). -/
noncomputable def shiftedSyrL2AP (a : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  ((a ^ m : ℕ) : ℝ) *
    ∑ k ∈ Finset.range (a ^ m), (shiftedSyrMeasureAP a p m (k : ZMod (a ^ m))) ^ 2

theorem shiftedSyrL2AP_eq_sum_zmod {a : ℕ} [NeZero a] (p : ℝ) (m : ℕ) :
    shiftedSyrL2AP a p m =
      ((a ^ m : ℕ) : ℝ) * ∑ z : ZMod (a ^ m), (shiftedSyrMeasureAP a p m z) ^ 2 := by
  unfold shiftedSyrL2AP
  congr 1
  refine Finset.sum_bij (fun (k : ℕ) _ => (k : ZMod (a ^ m))) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.mem_range] at hk₁ hk₂
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at hv
    exact hv
  · intro z _
    exact ⟨z.val, Finset.mem_range.mpr z.val_lt, ZMod.natCast_zmod_val z⟩
  · intro _ _; rfl

theorem shiftedSyrMeasureAP_three_eq (p : ℝ) (m : ℕ) :
    shiftedSyrMeasureAP 3 p m = shiftedSyrMeasureP p m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      funext x
      dsimp only [shiftedSyrMeasureAP, shiftedSyrMeasureP]
      have htot : Nat.totient (3 ^ (m + 1)) = 2 * 3 ^ m := by
        rw [Nat.totient_prime_pow Nat.prime_three (Nat.succ_pos m)]
        simp only [Nat.succ_sub_one]; ring
      rw [htot, ih]

theorem shiftedSyrL2AP_three_eq_shiftedSyrL2P (p : ℝ) (m : ℕ) :
    shiftedSyrL2AP 3 p m = shiftedSyrL2P p m := by
  rw [shiftedSyrL2AP_eq_sum_zmod, shiftedSyrMeasureAP_three_eq]; rfl

theorem shiftedSyrMeasureAP_nonneg {a : ℕ} (ha3 : 3 ≤ a) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (x : ZMod (a ^ m)) : 0 ≤ shiftedSyrMeasureAP a p m x := by
  induction m with
  | zero => dsimp only [shiftedSyrMeasureAP]; norm_num
  | succ m ih =>
      dsimp only [shiftedSyrMeasureAP]
      have hT : 0 < Nat.totient (a ^ (m + 1)) := Nat.totient_pos.mpr (by positivity)
      have hr0 : 0 < 1 - p := by linarith
      have hr1 : 1 - p < 1 := by linarith
      have hden : 0 < 1 - (1 - p) ^ Nat.totient (a ^ (m + 1)) := by
        linarith [pow_lt_one₀ hr0.le hr1 hT.ne']
      refine mul_nonneg (inv_nonneg.mpr hden.le) (Finset.sum_nonneg fun j _ => ?_)
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact ih _
      · exact le_rfl

theorem shiftedSyrMeasureAP_step_eq {a : ℕ} (ha : a % 2 = 1) (ha3 : 3 ≤ a)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (x : ZMod (a ^ (m + 1))) :
    shiftedSyrMeasureAP a p (m + 1) x =
      (1 - p) * shiftedSyrMeasureAP a p (m + 1) (2 * x) +
      p * (if x.val % a = 1 then
        shiftedSyrMeasureAP a p m ((x.val / a : ℕ) : ZMod (a ^ m)) else 0) := by
  let T := Nat.totient (a ^ (m + 1))
  have hT_pos : 0 < T := Nat.totient_pos.mpr (by positivity)
  have hr0 : 0 < 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  have hden_pos : 0 < 1 - (1 - p) ^ T := by linarith [pow_lt_one₀ hr0.le hr1 hT_pos.ne']
  have h2T : (2 : ZMod (a ^ (m + 1))) ^ T = 1 := two_pow_totient_eq_one ha ha3 m
  let g : ℕ → ℝ := fun j =>
    if ((2 : ZMod (a ^ (m + 1))) ^ j * x).val % a = 1 then
      shiftedSyrMeasureAP a p m (((((2 : ZMod (a ^ (m + 1))) ^ j * x).val / a : ℕ) : ZMod (a ^ m)))
    else 0
  have hgT : g T = g 0 := by dsimp only [g]; rw [h2T, pow_zero]
  have hshift_2x :
      (∑ j ∈ Finset.range T, p * (1 - p) ^ j *
        (if ((2 : ZMod (a ^ (m + 1))) ^ j * (2 * x)).val % a = 1 then
          shiftedSyrMeasureAP a p m (((((2 : ZMod (a ^ (m + 1))) ^ j * (2 * x)).val / a : ℕ) : ZMod (a ^ m)))
        else 0)) =
      ∑ j ∈ Finset.range T, p * (1 - p) ^ j * g (j + 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2j : (2 : ZMod (a ^ (m + 1))) ^ j * (2 * x) = (2 : ZMod (a ^ (m + 1))) ^ (j + 1) * x := by
      rw [pow_succ (2 : ZMod (a ^ (m + 1))) j]; ring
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
    rw [hgT] at hpeel1
    rw [pow_zero, mul_one] at hpeel2
    linarith
  have hg0 : g 0 = if x.val % a = 1 then
      shiftedSyrMeasureAP a p m ((x.val / a : ℕ) : ZMod (a ^ m)) else 0 := by
    dsimp only [g]; rw [pow_zero, one_mul]
  rw [← hg0]
  change ((1 - (1 - p) ^ T)⁻¹) * ∑ j ∈ Finset.range T, p * (1 - p) ^ j * g j =
    (1 - p) * (((1 - (1 - p) ^ T)⁻¹) * ∑ j ∈ Finset.range T, p * (1 - p) ^ j *
      (if ((2 : ZMod (a ^ (m + 1))) ^ j * (2 * x)).val % a = 1 then
        shiftedSyrMeasureAP a p m (((((2 : ZMod (a ^ (m + 1))) ^ j * (2 * x)).val / a : ℕ) : ZMod (a ^ m)))
      else 0)) + p * g 0
  rw [hshift_2x, ← hsum_id]
  field_simp [hden_pos.ne']

/-- Exact general-`a` single shifted step `y ↦ (a y + 1) / 2^v (mod a^(m+1))`. -/
def syrStepAZMod (a m v : ℕ) (y : ZMod (a ^ m)) : ZMod (a ^ (m + 1)) :=
  (inv2ModOddPow a (m + 1)) ^ v * ((a * y.val + 1 : ℕ) : ZMod (a ^ (m + 1)))

/-- Exact general-`a` `m`-step word endpoint in `ZMod (a^m)` starting from `0 : ZMod 1`. -/
def syrWordAZMod (a : ℕ) : (m : ℕ) → (Fin m → ℕ) → ZMod (a ^ m)
  | 0, _ => 0
  | m + 1, w => syrStepAZMod a m (w (Fin.last m)) (syrWordAZMod a m (fun i => w i.castSucc))

/-- Exact `ℕ` numerator `wordNumA a l` and total shift `l.sum` such that
`affineComposeA a l x = (a^{l.length} * x + wordNumA a l) / 2^{l.sum}`! -/
def wordNumA (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: rest => a ^ rest.length * 1 + 2 ^ v * wordNumA a rest

private theorem affineComposeA_closed_form (a : ℕ) (l : List ℕ) (x : ℚ) :
    affineComposeA a l x = ((a ^ l.length : ℕ) * x + (wordNumA a l : ℚ)) / (2 : ℚ) ^ l.sum := by
  induction l generalizing x with
  | nil => simp [affineComposeA, wordNumA]
  | cons v rest ih =>
      simp only [affineComposeA, List.length_cons, List.sum_cons, wordNumA]
      rw [ih (affineStepA a v x)]
      unfold affineStepA
      have h2v : (2 : ℚ) ^ v ≠ 0 := by positivity
      have h2r : (2 : ℚ) ^ rest.sum ≠ 0 := by positivity
      rw [pow_add (2 : ℚ) v rest.sum, pow_succ' (a : ℕ) rest.length]
      push_cast
      field_simp [h2v, h2r]; ring

private theorem wordNumA_append_singleton (a : ℕ) (l : List ℕ) (v : ℕ) :
    wordNumA a (l ++ [v]) = a * wordNumA a l + 2 ^ l.sum := by
  induction l with
  | nil => simp [wordNumA]
  | cons u rest ih =>
      simp only [List.cons_append, wordNumA, List.length_append, List.length_singleton,
        List.sum_cons, ih, pow_add, pow_one, mul_one]
      ring

private theorem syrWordAZMod_eq_wordNumA {a : ℕ} (ha : a % 2 = 1) (ha3 : 3 ≤ a) (m : ℕ)
    (w : Fin m → ℕ) :
    syrWordAZMod a m w =
      ((wordNumA a (List.ofFn w) : ℕ) : ZMod (a ^ m)) *
        (inv2ModOddPow a m) ^ (List.ofFn w).sum := by
  induction m with
  | zero =>
      dsimp only [syrWordAZMod]
      rw [List.ofFn_zero]
      dsimp only [wordNumA]
      rw [Nat.cast_zero, zero_mul]
  | succ m ih =>
      dsimp only [syrWordAZMod]
      rw [List.ofFn_succ', List.concat_eq_append, wordNumA_append_singleton,
        List.sum_append, List.sum_singleton]
      unfold syrStepAZMod
      have h2inv_m : (2 : ZMod (a ^ m)) * inv2ModOddPow a m = 1 := two_mul_inv2ModOddPow ha m
      have h2inv_m1 : (2 : ZMod (a ^ (m + 1))) * inv2ModOddPow a (m + 1) = 1 :=
        two_mul_inv2ModOddPow ha (m + 1)
      have hne_m : NeZero (a ^ m) := ⟨by positivity⟩
      have hne_m1 : NeZero (a ^ (m + 1)) := ⟨by positivity⟩
      -- Lift (syrWordAZMod a m w').val from ZMod (a^m) to ZMod (a^(m+1)) after multiplying by a!
      set w' : Fin m → ℕ := fun i => w i.castSucc
      set S' : ℕ := (List.ofFn w').sum
      set N' : ℕ := wordNumA a (List.ofFn w')
      have hlift : ((a * (syrWordAZMod a m w').val : ℕ) : ZMod (a ^ (m + 1))) =
          (a : ZMod (a ^ (m + 1))) * (N' : ZMod (a ^ (m + 1))) * (inv2ModOddPow a (m + 1)) ^ S' := by
        -- Multiply both sides by 2^S' in ZMod (a^(m+1))!
        have hmul2 : (2 : ZMod (a ^ (m + 1))) ^ S' *
            ((a * (syrWordAZMod a m w').val : ℕ) : ZMod (a ^ (m + 1))) =
            (2 : ZMod (a ^ (m + 1))) ^ S' *
              ((a : ZMod (a ^ (m + 1))) * (N' : ZMod (a ^ (m + 1))) * (inv2ModOddPow a (m + 1)) ^ S') := by
          have hinv_pow : (2 : ZMod (a ^ (m + 1))) ^ S' * (inv2ModOddPow a (m + 1)) ^ S' = 1 := by
            rw [← mul_pow, h2inv_m1, one_pow]
          have hrhs : (2 : ZMod (a ^ (m + 1))) ^ S' *
              ((a : ZMod (a ^ (m + 1))) * (N' : ZMod (a ^ (m + 1))) * (inv2ModOddPow a (m + 1)) ^ S') =
              (a : ZMod (a ^ (m + 1))) * (N' : ZMod (a ^ (m + 1))) := by
            calc _ = ((2 : ZMod (a ^ (m + 1))) ^ S' * (inv2ModOddPow a (m + 1)) ^ S') *
                      ((a : ZMod (a ^ (m + 1))) * (N' : ZMod (a ^ (m + 1)))) := by ring
              _ = _ := by rw [hinv_pow, one_mul]
          rw [hrhs]
          -- Show 2^S' * (syrWordAZMod a m w').val ≡ N' (mod a^m), then multiply by a to get mod a^(m+1)!
          have hmod_m : (2 ^ S' * (syrWordAZMod a m w').val) % a ^ m = N' % a ^ m := by
            have hz : ((2 ^ S' * (syrWordAZMod a m w').val : ℕ) : ZMod (a ^ m)) = (N' : ZMod (a ^ m)) := by
              push_cast; rw [ZMod.natCast_zmod_val, ih w']
              have hinv_m_pow : (2 : ZMod (a ^ m)) ^ S' * (inv2ModOddPow a m) ^ S' = 1 := by
                rw [← mul_pow, h2inv_m, one_pow]
              calc (2 : ZMod (a ^ m)) ^ S' * ((N' : ZMod (a ^ m)) * inv2ModOddPow a m ^ S')
                  = ((2 : ZMod (a ^ m)) ^ S' * inv2ModOddPow a m ^ S') * (N' : ZMod (a ^ m)) := by ring
                _ = (N' : ZMod (a ^ m)) := by rw [hinv_m_pow, one_mul]
            have hv := congrArg ZMod.val hz
            rw [ZMod.val_natCast, ZMod.val_natCast] at hv; exact hv
          have hmod_m1 : (a * (2 ^ S' * (syrWordAZMod a m w').val)) % a ^ (m + 1) =
              (a * N') % a ^ (m + 1) := by
            rw [pow_succ' a m, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod_m]
          have hc1 : (2 : ZMod (a ^ (m + 1))) ^ S' * ((a * (syrWordAZMod a m w').val : ℕ) : ZMod (a ^ (m + 1))) =
              ((a * (2 ^ S' * (syrWordAZMod a m w').val) : ℕ) : ZMod (a ^ (m + 1))) := by push_cast; ring
          have hc2 : (a : ZMod (a ^ (m + 1))) * (N' : ZMod (a ^ (m + 1))) =
              ((a * N' : ℕ) : ZMod (a ^ (m + 1))) := by push_cast; rfl
          rw [hc1, hc2]
          apply ZMod.val_injective
          rw [ZMod.val_natCast, ZMod.val_natCast]; exact hmod_m1
        have hres := congrArg ((inv2ModOddPow a (m + 1)) ^ S' * ·) hmul2
        have hinv_pow : (inv2ModOddPow a (m + 1)) ^ S' * (2 : ZMod (a ^ (m + 1))) ^ S' = 1 := by
          rw [← mul_pow, mul_comm, h2inv_m1, one_pow]
        rw [← mul_assoc, ← mul_assoc, hinv_pow, one_mul, one_mul] at hres
        exact hres
      have hc_add : ((a * (syrWordAZMod a m w').val + 1 : ℕ) : ZMod (a ^ (m + 1))) =
          ((a * (syrWordAZMod a m w').val : ℕ) : ZMod (a ^ (m + 1))) + 1 := by push_cast; rfl
      rw [hc_add, hlift]
      have h2S : (2 : ZMod (a ^ (m + 1))) ^ S' * (inv2ModOddPow a (m + 1)) ^ S' = 1 := by
        rw [← mul_pow, h2inv_m1, one_pow]
      have hc_num : ((a * N' + 2 ^ S' : ℕ) : ZMod (a ^ (m + 1))) =
          (a : ZMod (a ^ (m + 1))) * (N' : ZMod (a ^ (m + 1))) + (2 : ZMod (a ^ (m + 1))) ^ S' := by
        push_cast; rfl
      rw [hc_num, pow_add (inv2ModOddPow a (m + 1)) S' (w (Fin.last m))]
      calc inv2ModOddPow a (m + 1) ^ w (Fin.last m) *
              ((a : ZMod (a ^ (m + 1))) * (N' : ZMod (a ^ (m + 1))) * inv2ModOddPow a (m + 1) ^ S' + 1)
          = inv2ModOddPow a (m + 1) ^ w (Fin.last m) *
              ((a : ZMod (a ^ (m + 1))) * (N' : ZMod (a ^ (m + 1))) * inv2ModOddPow a (m + 1) ^ S' +
                (2 : ZMod (a ^ (m + 1))) ^ S' * inv2ModOddPow a (m + 1) ^ S') := by rw [h2S]
        _ = _ := by ring

private theorem syrWordAZMod_eq_of_affineComposeA_eq {a : ℕ} (ha : a % 2 = 1) (ha3 : 3 ≤ a)
    (m : ℕ) (w₁ w₂ : Fin m → ℕ)
    (haff : ∀ x : ℚ, affineComposeA a (List.ofFn w₁) x = affineComposeA a (List.ofFn w₂) x) :
    syrWordAZMod a m w₁ = syrWordAZMod a m w₂ := by
  have h0 := haff 0
  rw [affineComposeA_closed_form, affineComposeA_closed_form] at h0
  simp only [mul_zero, zero_add] at h0
  have h2_1 : (2 : ℚ) ^ (List.ofFn w₁).sum ≠ 0 := by positivity
  have h2_2 : (2 : ℚ) ^ (List.ofFn w₂).sum ≠ 0 := by positivity
  have hcrossQ : (wordNumA a (List.ofFn w₁) : ℚ) * (2 : ℚ) ^ (List.ofFn w₂).sum =
      (wordNumA a (List.ofFn w₂) : ℚ) * (2 : ℚ) ^ (List.ofFn w₁).sum := by
    field_simp [h2_1, h2_2] at h0; linarith
  have hcrossN : wordNumA a (List.ofFn w₁) * 2 ^ (List.ofFn w₂).sum =
      wordNumA a (List.ofFn w₂) * 2 ^ (List.ofFn w₁).sum := by exact_mod_cast hcrossQ
  have hcrossZ : ((wordNumA a (List.ofFn w₁) : ℕ) : ZMod (a ^ m)) * (2 : ZMod (a ^ m)) ^ (List.ofFn w₂).sum =
      ((wordNumA a (List.ofFn w₂) : ℕ) : ZMod (a ^ m)) * (2 : ZMod (a ^ m)) ^ (List.ofFn w₁).sum := by
    have := congrArg (fun n : ℕ => (n : ZMod (a ^ m))) hcrossN
    push_cast at this; exact this
  rw [syrWordAZMod_eq_wordNumA ha ha3 m w₁, syrWordAZMod_eq_wordNumA ha ha3 m w₂]
  have hinv_pow : ∀ k : ℕ, (2 : ZMod (a ^ m)) ^ k * (inv2ModOddPow a m) ^ k = 1 := fun k => by
    rw [← mul_pow, two_mul_inv2ModOddPow ha m, one_pow]
  calc ((wordNumA a (List.ofFn w₁) : ℕ) : ZMod (a ^ m)) * inv2ModOddPow a m ^ (List.ofFn w₁).sum
      = ((wordNumA a (List.ofFn w₁) : ℕ) : ZMod (a ^ m)) * inv2ModOddPow a m ^ (List.ofFn w₁).sum *
          ((2 : ZMod (a ^ m)) ^ (List.ofFn w₂).sum * inv2ModOddPow a m ^ (List.ofFn w₂).sum) := by
        rw [hinv_pow, mul_one]
    _ = (((wordNumA a (List.ofFn w₁) : ℕ) : ZMod (a ^ m)) * (2 : ZMod (a ^ m)) ^ (List.ofFn w₂).sum) *
          (inv2ModOddPow a m ^ (List.ofFn w₁).sum * inv2ModOddPow a m ^ (List.ofFn w₂).sum) := by ring
    _ = (((wordNumA a (List.ofFn w₂) : ℕ) : ZMod (a ^ m)) * (2 : ZMod (a ^ m)) ^ (List.ofFn w₁).sum) *
          (inv2ModOddPow a m ^ (List.ofFn w₁).sum * inv2ModOddPow a m ^ (List.ofFn w₂).sum) := by rw [hcrossZ]
    _ = ((wordNumA a (List.ofFn w₂) : ℕ) : ZMod (a ^ m)) * inv2ModOddPow a m ^ (List.ofFn w₂).sum *
          ((2 : ZMod (a ^ m)) ^ (List.ofFn w₁).sum * inv2ModOddPow a m ^ (List.ofFn w₁).sum) := by ring
    _ = _ := by rw [hinv_pow, mul_one]

private theorem syrStepAZMod_eq_iff {a : ℕ} (ha : a % 2 = 1) (ha3 : 3 ≤ a) (m v : ℕ)
    (y : ZMod (a ^ m)) (x : ZMod (a ^ (m + 1))) :
    syrStepAZMod a m v y = x ↔
      ((2 : ZMod (a ^ (m + 1))) ^ v * x).val % a = 1 ∧
      y = (((((2 : ZMod (a ^ (m + 1))) ^ v * x).val / a : ℕ) : ZMod (a ^ m))) := by
  have hne_m : NeZero (a ^ m) := ⟨by positivity⟩
  have hne_m1 : NeZero (a ^ (m + 1)) := ⟨by positivity⟩
  have hmul : (2 : ZMod (a ^ (m + 1))) ^ v * (inv2ModOddPow a (m + 1)) ^ v = 1 := by
    rw [← mul_pow, two_mul_inv2ModOddPow ha (m + 1), one_pow]
  have hay_lt : a * y.val + 1 < a ^ (m + 1) := by
    have hy := y.val_lt; have hap : a ^ (m + 1) = a * a ^ m := pow_succ' a m
    have hle : a * y.val + a ≤ a * a ^ m := by nlinarith
    omega
  have hval_ay : ((a * y.val + 1 : ℕ) : ZMod (a ^ (m + 1))).val = a * y.val + 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hay_lt]
  constructor
  · intro h
    have h2 : (2 : ZMod (a ^ (m + 1))) ^ v * x = ((a * y.val + 1 : ℕ) : ZMod (a ^ (m + 1))) := by
      rw [← h]; unfold syrStepAZMod; rw [← mul_assoc, hmul, one_mul]
    rw [h2, hval_ay]
    have hmod1 : (a * y.val + 1) % a = 1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdiv1 : (a * y.val + 1) / a = y.val := by
      have : (1 : ℕ) / a = 0 := Nat.div_eq_of_lt (by omega)
      rw [Nat.mul_add_div (by omega), this, add_zero]
    exact ⟨hmod1, by rw [hdiv1, ZMod.natCast_zmod_val]⟩
  · rintro ⟨hmod, hy⟩
    have hdiv_lt : ((2 : ZMod (a ^ (m + 1))) ^ v * x).val / a < a ^ m := by
      have hx := ((2 : ZMod (a ^ (m + 1))) ^ v * x).val_lt
      have hap : a ^ (m + 1) = a * a ^ m := pow_succ' a m
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hy_val : y.val = ((2 : ZMod (a ^ (m + 1))) ^ v * x).val / a := by
      rw [hy, ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
    have haeq : a * y.val + 1 = ((2 : ZMod (a ^ (m + 1))) ^ v * x).val := by
      rw [hy_val]; linarith [Nat.div_add_mod ((2 : ZMod (a ^ (m + 1))) ^ v * x).val a]
    unfold syrStepAZMod
    rw [haeq, ZMod.natCast_zmod_val, ← mul_assoc, mul_comm ((inv2ModOddPow a (m + 1)) ^ v),
      hmul, one_mul]

/-- Exact finite-truncation path-sum lower bound for `shiftedSyrMeasureAP a p m` (`∀ odd a ≥ 3, ∀ m, B : ℕ`). -/
theorem shiftedSyrMeasureAP_ge_word_sum {a : ℕ} (ha : a % 2 = 1) (ha3 : 3 ≤ a)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m B : ℕ) (x : ZMod (a ^ m)) :
    (∑ w : Fin m → Fin B,
      if syrWordAZMod a m (fun i => (w i).val) = x then
        ∏ i : Fin m, p * (1 - p) ^ (w i).val
      else 0) ≤
    shiftedSyrMeasureAP a p m x := by
  have : NeZero a := ⟨by omega⟩
  induction m with
  | zero =>
      dsimp only [shiftedSyrMeasureAP]
      have huniq : (Finset.univ : Finset (Fin 0 → Fin B)) = {Fin.elim0} := by
        ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact i.elim0
      rw [huniq, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
      have hx0 : syrWordAZMod a 0 (fun i => ((Fin.elim0 i : Fin B)).val) = x := by
        apply ZMod.val_injective (a ^ 0)
        have h1 : (syrWordAZMod a 0 (fun i => ((Fin.elim0 i : Fin B)).val)).val < 1 := by
          simpa only [pow_zero] using (syrWordAZMod a 0 (fun i => ((Fin.elim0 i : Fin B)).val)).val_lt
        have h2 : x.val < 1 := by simpa only [pow_zero] using x.val_lt
        omega
      simp only [hx0, ↓reduceIte, le_rfl]
  | succ m ih =>
      -- 1-step truncation for shiftedSyrMeasureAP a p (m + 1) x!
      have h1step : ∀ (v : ℕ) (z : ZMod (a ^ (m + 1))),
          (∑ y : ZMod (a ^ m), if syrStepAZMod a m v y = z then shiftedSyrMeasureAP a p m y else 0) =
            if ((2 : ZMod (a ^ (m + 1))) ^ v * z).val % a = 1 then
              shiftedSyrMeasureAP a p m (((((2 : ZMod (a ^ (m + 1))) ^ v * z).val / a : ℕ) : ZMod (a ^ m)))
            else 0 := by
        intro v z
        split_ifs with hc
        · let y0 : ZMod (a ^ m) := (((((2 : ZMod (a ^ (m + 1))) ^ v * z).val / a : ℕ) : ZMod (a ^ m)))
          rw [Finset.sum_eq_single y0]
          · have h0 := (syrStepAZMod_eq_iff ha ha3 m v y0 z).mpr ⟨hc, rfl⟩
            simp only [h0, ↓reduceIte]; rfl
          · intro y _ hne; split_ifs with h
            · exact (hne ((syrStepAZMod_eq_iff ha ha3 m v y z).mp h).2).elim
            · rfl
          · intro h; exact (h (Finset.mem_univ y0)).elim
        · refine Finset.sum_eq_zero fun y _ => ?_
          split_ifs with h
          · exact (hc ((syrStepAZMod_eq_iff ha ha3 m v y z).mp h).1).elim
          · rfl
      have hB_step : ∀ (K : ℕ) (z : ZMod (a ^ (m + 1))),
          ∑ v ∈ Finset.range K,
            p * (1 - p) ^ v *
              (if ((2 : ZMod (a ^ (m + 1))) ^ v * z).val % a = 1 then
                shiftedSyrMeasureAP a p m (((((2 : ZMod (a ^ (m + 1))) ^ v * z).val / a : ℕ) : ZMod (a ^ m)))
              else 0) ≤
          shiftedSyrMeasureAP a p (m + 1) z := by
        intro K
        induction K with
        | zero => intro z; simp only [Finset.range_zero, Finset.sum_empty]; exact shiftedSyrMeasureAP_nonneg ha3 hp0 hp1 (m + 1) z
        | succ K ihK =>
            intro z
            rw [Finset.sum_range_succ']
            have hst := shiftedSyrMeasureAP_step_eq ha ha3 hp0 hp1 m z
            have hih := ihK (2 * z)
            have hr0 : 0 ≤ 1 - p := by linarith
            have hmul := mul_le_mul_of_nonneg_left hih hr0
            rw [Finset.mul_sum] at hmul
            have hsh :
                ∑ k ∈ Finset.range K,
                  p * (1 - p) ^ (k + 1) *
                    (if ((2 : ZMod (a ^ (m + 1))) ^ (k + 1) * z).val % a = 1 then
                      shiftedSyrMeasureAP a p m (((((2 : ZMod (a ^ (m + 1))) ^ (k + 1) * z).val / a : ℕ) : ZMod (a ^ m)))
                    else 0) =
                ∑ k ∈ Finset.range K,
                  (1 - p) * (p * (1 - p) ^ k *
                    (if ((2 : ZMod (a ^ (m + 1))) ^ k * (2 * z)).val % a = 1 then
                      shiftedSyrMeasureAP a p m (((((2 : ZMod (a ^ (m + 1))) ^ k * (2 * z)).val / a : ℕ) : ZMod (a ^ m)))
                    else 0)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have h2k : (2 : ZMod (a ^ (m + 1))) ^ (k + 1) * z = (2 : ZMod (a ^ (m + 1))) ^ k * (2 * z) := by
                rw [pow_succ (2 : ZMod (a ^ (m + 1))) k]; ring
              rw [h2k, pow_succ]; ring
            rw [hsh, pow_zero, mul_one, pow_zero, one_mul]
            linarith
      have h1 :
          ∑ v : Fin B,
            p * (1 - p) ^ v.val *
              (∑ y : ZMod (a ^ m), if syrStepAZMod a m v.val y = x then shiftedSyrMeasureAP a p m y else 0) ≤
          shiftedSyrMeasureAP a p (m + 1) x := by
        simp_rw [h1step]
        rw [Fin.sum_univ_eq_sum_range (fun v => p * (1 - p) ^ v *
          (if ((2 : ZMod (a ^ (m + 1))) ^ v * x).val % a = 1 then
            shiftedSyrMeasureAP a p m (((((2 : ZMod (a ^ (m + 1))) ^ v * x).val / a : ℕ) : ZMod (a ^ m)))
          else 0))]
        exact hB_step B x
      refine le_trans ?_ h1
      have hr0 : 0 ≤ 1 - p := by linarith
      have hstep_ih :
          ∑ v : Fin B, p * (1 - p) ^ v.val *
            (∑ y : ZMod (a ^ m),
              if syrStepAZMod a m v.val y = x then
                ∑ w' : Fin m → Fin B,
                  if syrWordAZMod a m (fun i => (w' i).val) = y then
                    ∏ i : Fin m, p * (1 - p) ^ (w' i).val
                  else 0
              else 0) ≤
          ∑ v : Fin B, p * (1 - p) ^ v.val *
            (∑ y : ZMod (a ^ m),
              if syrStepAZMod a m v.val y = x then shiftedSyrMeasureAP a p m y else 0) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · exact ih y
        · exact le_rfl
      refine le_trans (le_of_eq ?_) hstep_ih
      have hcollapse : ∀ v : Fin B,
          p * (1 - p) ^ v.val *
            (∑ y : ZMod (a ^ m),
              if syrStepAZMod a m v.val y = x then
                ∑ w' : Fin m → Fin B,
                  if syrWordAZMod a m (fun i => (w' i).val) = y then
                    ∏ i : Fin m, p * (1 - p) ^ (w' i).val
                  else 0
              else 0) =
          ∑ w' : Fin m → Fin B,
            if syrStepAZMod a m v.val (syrWordAZMod a m (fun i => (w' i).val)) = x then
              (∏ i : Fin m, p * (1 - p) ^ (w' i).val) * (p * (1 - p) ^ v.val)
            else 0 := by
        intro v
        have hswap : ∀ y : ZMod (a ^ m),
            (if syrStepAZMod a m v.val y = x then
              ∑ w' : Fin m → Fin B,
                if syrWordAZMod a m (fun i => (w' i).val) = y then
                  ∏ i : Fin m, p * (1 - p) ^ (w' i).val
                else 0
            else 0) =
            ∑ w' : Fin m → Fin B,
              if syrWordAZMod a m (fun i => (w' i).val) = y ∧ syrStepAZMod a m v.val y = x then
                ∏ i : Fin m, p * (1 - p) ^ (w' i).val
              else 0 := by
          intro y; split_ifs with hxy
          · refine Finset.sum_congr rfl fun w' _ => by simp [hxy]
          · symm; refine Finset.sum_eq_zero fun w' _ => by simp [hxy]
        simp_rw [hswap]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.sum_eq_single (syrWordAZMod a m (fun i => (w' i).val))]
        · by_cases hstep : syrStepAZMod a m v.val (syrWordAZMod a m (fun i => (w' i).val)) = x
          · simp only [hstep, true_and, ↓reduceIte, mul_comm]
          · simp only [hstep, and_false, ↓reduceIte, mul_zero]
        · intro y _ hne; split_ifs with h; exact (hne h.1.symm).elim; rfl
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hcollapse]
      rw [← Fintype.sum_prod_type']
      let eSnoc : (Fin (m + 1) → Fin B) ≃ Fin B × (Fin m → Fin B) :=
        { toFun := fun w => (w (Fin.last m), fun i => w i.castSucc)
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
      dsimp only [eSnoc, Equiv.coe_fn_mk, syrWordAZMod]
      simp only [Fin.prod_univ_castSucc]

private theorem affineComposeA_append (a : ℕ) (l₁ l₂ : List ℕ) (x : ℚ) :
    affineComposeA a (l₁ ++ l₂) x = affineComposeA a l₂ (affineComposeA a l₁ x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons v rest ih => simp only [List.cons_append, affineComposeA]; exact ih _

open scoped Classical in
/-- **UNCONDITIONAL ALL-ODD-`a` SUPERMULTIPLICATIVE AFFINE-COLLISION LOWER BOUND (`[IY1B]` + `[IZ1B]`)**:
For EVERY odd `a ≥ 3`, EVERY `p ∈ (0, 1)`, EVERY block length `L ≥ 1`, EVERY truncation `B : ℕ`,
and EVERY `q : ℕ`:
`a^{q L} ∑_{z : ZMod (a^{q L})} (shiftedSyrMeasureAP a p (q * L) z)^2 ≥ (Z_{L, B}^{(a)}(p)) ^ q`,
where `Z_{L, B}^{(a)}(p) = a^L ∑_{w₁, w₂ : Fin L → Fin B, affineComposeA a w₁ = affineComposeA a w₂} P_p(w₁) P_p(w₂)`! -/
theorem shiftedSyrMeasureAP_supermult_affine_collision_lower_bound
    {a : ℕ} (ha : a % 2 = 1) (ha3 : 3 ≤ a) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (L : ℕ) (hL : 1 ≤ L) (B q : ℕ) :
    (((a ^ L : ℕ) : ℝ) *
      ∑ w₁ : Fin L → Fin B, ∑ w₂ : Fin L → Fin B,
        if (∀ x : ℚ, affineComposeA a (List.ofFn (fun i => (w₁ i).val)) x =
                     affineComposeA a (List.ofFn (fun i => (w₂ i).val)) x) then
          (∏ i : Fin L, p * (1 - p) ^ (w₁ i).val) * (∏ i : Fin L, p * (1 - p) ^ (w₂ i).val)
        else 0) ^ q ≤
    shiftedSyrL2AP a p (q * L) := by
  have : NeZero a := ⟨by omega⟩
  rw [shiftedSyrL2AP_eq_sum_zmod]
  let Block := Fin L → Fin B
  let wtB : Block → ℝ := fun b => ∏ i : Fin L, p * (1 - p) ^ (b i).val
  let wtQ : (Fin (q * L) → Fin B) → ℝ := fun w => ∏ i : Fin (q * L), p * (1 - p) ^ (w i).val
  have hr0 : 0 < 1 - p := by linarith
  have hwtB_nn : ∀ b : Block, 0 ≤ wtB b := fun b => Finset.prod_nonneg fun i _ => by positivity
  have hwtQ_nn : ∀ w : Fin (q * L) → Fin B, 0 ≤ wtQ w := fun w => Finset.prod_nonneg fun i _ => by positivity
  -- Bijection (Fin q → Block) ≃ (Fin (q * L) → Fin B) via divMod!
  let eIdx : Fin (q * L) ≃ Fin q × Fin L :=
    { toFun := fun i => (⟨i.val / L, Nat.div_lt_of_lt_mul (by have := i.isLt; nlinarith)⟩,
                         ⟨i.val % L, Nat.mod_lt _ (by omega)⟩)
      invFun := fun jk => ⟨jk.1.val * L + jk.2.val, by
        have h1 := jk.1.isLt; have h2 := jk.2.isLt
        have : (jk.1.val + 1) * L ≤ q * L := Nat.mul_le_mul_right L h1
        linarith⟩
      left_inv := fun i => by apply Fin.ext; dsimp only; linarith [Nat.div_add_mod i.val L]
      right_inv := fun ⟨j, k⟩ => by
        apply Prod.ext
        · apply Fin.ext; dsimp only
          rw [Nat.mul_comm j.val L, Nat.mul_add_div (by omega), Nat.div_eq_of_lt k.isLt, add_zero]
        · apply Fin.ext; dsimp only
          rw [Nat.mul_comm j.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt] }
  let flatten : (Fin q → Block) ≃ (Fin (q * L) → Fin B) :=
    { toFun := fun f i => f (eIdx i).1 (eIdx i).2
      invFun := fun w j k => w (eIdx.symm (j, k))
      left_inv := fun f => by funext j k; dsimp only; rw [eIdx.apply_symm_apply]
      right_inv := fun w => by funext i; dsimp only; rw [eIdx.symm_apply_apply] }
  -- Prove List.ofFn (flatten f) = (List.ofFn (fun j => List.ofFn (f j))).flatten, so block-wise affine eq ⇒ global affine eq!
  have hflatten_aff : ∀ (f₁ f₂ : Fin q → Block),
      (∀ j : Fin q, ∀ x : ℚ,
        affineComposeA a (List.ofFn (fun k => (f₁ j k).val)) x =
        affineComposeA a (List.ofFn (fun k => (f₂ j k).val)) x) →
      ∀ x : ℚ,
        affineComposeA a (List.ofFn (fun i => (flatten f₁ i).val)) x =
        affineComposeA a (List.ofFn (fun i => (flatten f₂ i).val)) x := by
    have haux : ∀ (r : ℕ) (g₁ g₂ : Fin r → Block),
        (∀ j : Fin r, ∀ x : ℚ,
          affineComposeA a (List.ofFn (fun k => (g₁ j k).val)) x =
          affineComposeA a (List.ofFn (fun k => (g₂ j k).val)) x) →
        ∀ x : ℚ,
          affineComposeA a (List.ofFn (fun i : Fin (r * L) =>
            (g₁ ⟨i.val / L, Nat.div_lt_of_lt_mul (by have := i.isLt; nlinarith)⟩
                ⟨i.val % L, Nat.mod_lt _ (by omega)⟩).val)) x =
          affineComposeA a (List.ofFn (fun i : Fin (r * L) =>
            (g₂ ⟨i.val / L, Nat.div_lt_of_lt_mul (by have := i.isLt; nlinarith)⟩
                ⟨i.val % L, Nat.mod_lt _ (by omega)⟩).val)) x := by
      intro r
      induction r with
      | zero => intro _ _ _ x; simp
      | succ r ihr =>
          intro g₁ g₂ hg x
          have hsplit_ofFn : ∀ (g : Fin (r + 1) → Block),
              List.ofFn (fun i : Fin ((r + 1) * L) =>
                (g ⟨i.val / L, Nat.div_lt_of_lt_mul (by have := i.isLt; nlinarith)⟩
                   ⟨i.val % L, Nat.mod_lt _ (by omega)⟩).val) =
              List.ofFn (fun i : Fin (r * L) =>
                (g (⟨i.val / L, Nat.div_lt_of_lt_mul (by have := i.isLt; nlinarith)⟩ : Fin r).castSucc
                   ⟨i.val % L, Nat.mod_lt _ (by omega)⟩).val) ++
              List.ofFn (fun k : Fin L => (g (Fin.last r) k).val) := by
            intro g
            apply List.ext_getElem
            · simp [Nat.add_mul]
            · intro n h1 h2
              simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
              split_ifs with hlt
              · rfl
              · have hdiv : n / L = r := by
                  simp only [List.length_ofFn] at h1
                  have hle : r * L ≤ n := Nat.le_of_not_lt hlt
                  have hlt' : n < r * L + L := by linarith [show (r + 1) * L = r * L + L by ring]
                  have hge : r ≤ n / L := (Nat.le_div_iff_mul_le (by omega)).mpr hle
                  have hlt2 : n / L < r + 1 := Nat.div_lt_of_lt_mul (by linarith)
                  omega
                have hmod : n % L = n - r * L := by
                  have hdm := Nat.div_add_mod n L
                  rw [hdiv, mul_comm L r] at hdm; omega
                congr 1
                · congr 1
                  · exact Fin.ext hdiv
                  · exact Fin.ext hmod
          rw [hsplit_ofFn g₁, hsplit_ofFn g₂, affineComposeA_append, affineComposeA_append]
          rw [ihr (fun j => g₁ j.castSucc) (fun j => g₂ j.castSucc) (fun j => hg j.castSucc) x]
          exact hg (Fin.last r) _
    intro f₁ f₂ hf x; exact haux q f₁ f₂ hf x
  -- Weight of flatten f equals ∏ j : Fin q, wtB (f j)!
  have hwt_flat : ∀ f : Fin q → Block, wtQ (flatten f) = ∏ j : Fin q, wtB (f j) := by
    intro f
    unfold wtQ wtB
    rw [Fintype.prod_equiv eIdx (fun i => p * (1 - p) ^ (flatten f i).val)
      (fun jk => p * (1 - p) ^ (f jk.1 jk.2).val) (fun _ => rfl)]
    exact Fintype.prod_prod_type _
  -- Expand ∑ z, (shiftedSyrMeasureAP ... z)^2 ≥ ∑_{w₁, w₂ : endpt w₁ = endpt w₂} wtQ w₁ * wtQ w₂!
  have hsq_ge :
      ∑ w₁ : Fin (q * L) → Fin B, ∑ w₂ : Fin (q * L) → Fin B,
        (if syrWordAZMod a (q * L) (fun i => (w₁ i).val) =
            syrWordAZMod a (q * L) (fun i => (w₂ i).val) then wtQ w₁ * wtQ w₂ else 0) ≤
      ∑ z : ZMod (a ^ (q * L)), (shiftedSyrMeasureAP a p (q * L) z) ^ 2 := by
    have hpt : ∀ z : ZMod (a ^ (q * L)),
        (∑ w : Fin (q * L) → Fin B, if syrWordAZMod a (q * L) (fun i => (w i).val) = z then wtQ w else 0) ^ 2 ≤
        (shiftedSyrMeasureAP a p (q * L) z) ^ 2 := by
      intro z
      have hle := shiftedSyrMeasureAP_ge_word_sum ha ha3 hp0 hp1 (q * L) B z
      have hnn : 0 ≤ ∑ w : Fin (q * L) → Fin B,
          if syrWordAZMod a (q * L) (fun i => (w i).val) = z then wtQ w else 0 :=
        Finset.sum_nonneg fun w _ => by split_ifs; exact hwtQ_nn w; exact le_rfl
      nlinarith
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun z _ => hpt z)
    have hexp : ∀ z : ZMod (a ^ (q * L)),
        (∑ w : Fin (q * L) → Fin B, if syrWordAZMod a (q * L) (fun i => (w i).val) = z then wtQ w else 0) ^ 2 =
        ∑ w₁ : Fin (q * L) → Fin B, ∑ w₂ : Fin (q * L) → Fin B,
          if syrWordAZMod a (q * L) (fun i => (w₁ i).val) = z ∧
             syrWordAZMod a (q * L) (fun i => (w₂ i).val) = z then wtQ w₁ * wtQ w₂ else 0 := by
      intro z; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      split_ifs <;> simp_all
    simp_rw [hexp]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [Finset.sum_eq_single (syrWordAZMod a (q * L) (fun i => (w₁ i).val))]
    · by_cases h12 : syrWordAZMod a (q * L) (fun i => (w₁ i).val) =
          syrWordAZMod a (q * L) (fun i => (w₂ i).val)
      · simp only [h12, and_self, ↓reduceIte]
      · simp only [h12, true_and, ↓reduceIte, Eq.comm (a := syrWordAZMod a (q * L) (fun i => (w₂ i).val))]
    · intro z _ hne; split_ifs with h; exact (hne h.1.symm).elim; rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Lower bound ∑_{w₁, w₂} via flatten bijection and block-wise affine equality!
  have hblock_le :
      (∑ w₁ : Block, ∑ w₂ : Block,
        if (∀ x : ℚ, affineComposeA a (List.ofFn (fun i => (w₁ i).val)) x =
                     affineComposeA a (List.ofFn (fun i => (w₂ i).val)) x) then
          wtB w₁ * wtB w₂ else 0) ^ q ≤
      ∑ w₁ : Fin (q * L) → Fin B, ∑ w₂ : Fin (q * L) → Fin B,
        (if syrWordAZMod a (q * L) (fun i => (w₁ i).val) =
            syrWordAZMod a (q * L) (fun i => (w₂ i).val) then wtQ w₁ * wtQ w₂ else 0) := by
    -- Express LHS as ∑_{f₁, f₂ : Fin q → Block} ∏ j, [affEq (f₁ j) (f₂ j)] wtB(f₁ j) wtB(f₂ j)!
    let pairRel : Block × Block → ℝ := fun bb =>
      if (∀ x : ℚ, affineComposeA a (List.ofFn (fun i => (bb.1 i).val)) x =
                   affineComposeA a (List.ofFn (fun i => (bb.2 i).val)) x) then
        wtB bb.1 * wtB bb.2 else 0
    have hlhs_eq :
        (∑ w₁ : Block, ∑ w₂ : Block,
          if (∀ x : ℚ, affineComposeA a (List.ofFn (fun i => (w₁ i).val)) x =
                       affineComposeA a (List.ofFn (fun i => (w₂ i).val)) x) then
            wtB w₁ * wtB w₂ else 0) ^ q =
        ∑ f₁ : Fin q → Block, ∑ f₂ : Fin q → Block,
          ∏ j : Fin q, pairRel (f₁ j, f₂ j) := by
      have h1 : (∑ bb : Block × Block, pairRel bb) ^ q =
          ∑ F : Fin q → Block × Block, ∏ j : Fin q, pairRel (F j) := by
        rw [← Fintype.prod_sum (fun (_ : Fin q) (bb : Block × Block) => pairRel bb),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Fintype.sum_prod_type', h1]
      let ePair : (Fin q → Block × Block) ≃ (Fin q → Block) × (Fin q → Block) :=
        { toFun := fun F => (fun j => (F j).1, fun j => (F j).2)
          invFun := fun ff j => (ff.1 j, ff.2 j)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv ePair (fun F => ∏ j : Fin q, pairRel (F j))
        (fun ff => ∏ j : Fin q, pairRel (ff.1 j, ff.2 j)) (fun _ => rfl),
        Fintype.sum_prod_type]
    rw [hlhs_eq]
    rw [← Fintype.sum_equiv flatten
      (fun f₁ => ∑ f₂ : Fin q → Block,
        if syrWordAZMod a (q * L) (fun i => (flatten f₁ i).val) =
           syrWordAZMod a (q * L) (fun i => (flatten f₂ i).val) then
          wtQ (flatten f₁) * wtQ (flatten f₂) else 0)
      (fun w₁ => ∑ w₂ : Fin (q * L) → Fin B,
        if syrWordAZMod a (q * L) (fun i => (w₁ i).val) =
           syrWordAZMod a (q * L) (fun i => (w₂ i).val) then wtQ w₁ * wtQ w₂ else 0)
      (fun f₁ => Fintype.sum_equiv flatten _ _ fun _ => rfl)]
    refine Finset.sum_le_sum fun f₁ _ => Finset.sum_le_sum fun f₂ _ => ?_
    by_cases hall : ∀ j : Fin q, ∀ x : ℚ,
        affineComposeA a (List.ofFn (fun k => (f₁ j k).val)) x =
        affineComposeA a (List.ofFn (fun k => (f₂ j k).val)) x
    · have hprod_eq : ∏ j : Fin q, pairRel (f₁ j, f₂ j) = wtQ (flatten f₁) * wtQ (flatten f₂) := by
        rw [hwt_flat f₁, hwt_flat f₂, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [pairRel]; simp only [hall j, implies_true, ↓reduceIte]
      have hend : syrWordAZMod a (q * L) (fun i => (flatten f₁ i).val) =
          syrWordAZMod a (q * L) (fun i => (flatten f₂ i).val) :=
        syrWordAZMod_eq_of_affineComposeA_eq ha ha3 (q * L) _ _ (hflatten_aff f₁ f₂ hall)
      rw [hprod_eq]; simp only [hend, ↓reduceIte, le_rfl]
    · push Not at hall
      obtain ⟨j₀, x₀, hne⟩ := hall
      have hzero : ∏ j : Fin q, pairRel (f₁ j, f₂ j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        dsimp only [pairRel]
        have hnot : ¬ (∀ x : ℚ, affineComposeA a (List.ofFn (fun k => (f₁ j₀ k).val)) x =
                                affineComposeA a (List.ofFn (fun k => (f₂ j₀ k).val)) x) :=
          fun h => hne (h x₀)
        simp only [hnot, ↓reduceIte]
      rw [hzero]; split_ifs
      · exact mul_nonneg (hwtQ_nn _) (hwtQ_nn _)
      · exact le_rfl
  -- Scale by (a^L)^q = a^(q * L)!
  have hcomb := le_trans hblock_le hsq_ge
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ ((a ^ (q * L) : ℕ) : ℝ))
  have hpow : (((a ^ L : ℕ) : ℝ) ^ q) = ((a ^ (q * L) : ℕ) : ℝ) := by
    rw [← Nat.cast_pow, ← pow_mul, mul_comm L q]
  rw [mul_pow, hpow]
  exact hmul

open scoped Classical in
/-- **REUSABLE SINGLE-COLLISION-FAMILY SUBCRITICAL `SHIFT_a` BLOWUP THEOREM (`[IY1B]` + `[IZ1B]`)**:
For ANY odd `a ≥ 3`, ANY `L ≥ 2`, and ANY single pair of `L`-step words `w₁, w₂ : Fin L → ℕ` with
`w₁ 0 ≠ w₂ 0`, `∑ i, w₁ i = ∑ i, w₂ i = S`, and `∀ x : ℚ, affineComposeA a (List.ofFn w₁) x = affineComposeA a (List.ofFn w₂) x`:
1. For EVERY `p ∈ (0, 1)` and EVERY `q : ℕ`:
   `a^{q L} ∑ (shiftedSyrMeasureAP a p (q * L))^2 ≥ (Λ(a, p)^L + 2 a^L p^{2 L} (1 - p)^{2 S} / (1 - (1 - p)^2))^q`,
2. Consequently, there exists a **STRICTLY SUBCRITICAL** `p ∈ (0, 2 / (a + 1))` with `apCriticalityLambda a p < 1`
   where `a^{q L} ∑ (shiftedSyrMeasureAP a p (q * L))^2 → +∞` exponentially! -/
theorem shiftedSyrMeasureAP_single_collision_family_blowup
    {a : ℕ} (ha : a % 2 = 1) (ha3 : 3 ≤ a) {L : ℕ} (hL : 2 ≤ L)
    (w₁ w₂ : Fin L → ℕ)
    (h0 : w₁ ⟨0, by omega⟩ ≠ w₂ ⟨0, by omega⟩)
    (hS : ∑ i : Fin L, w₁ i = ∑ i : Fin L, w₂ i)
    (haff : ∀ x : ℚ, affineComposeA a (List.ofFn w₁) x = affineComposeA a (List.ofFn w₂) x) :
    let S := ∑ i : Fin L, w₁ i
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ q : ℕ,
      (apCriticalityLambda a p ^ L +
        2 * ((a ^ L : ℕ) : ℝ) * p ^ (2 * L) * (1 - p) ^ (2 * S) / (1 - (1 - p) ^ 2)) ^ q ≤
      shiftedSyrL2AP a p (q * L)) ∧
    (∃ p : ℝ, 0 < p ∧ p < 2 / ((a : ℝ) + 1) ∧ apCriticalityLambda a p < 1 ∧
      Tendsto (fun q : ℕ => shiftedSyrL2AP a p (q * L)) atTop atTop) := by
  dsimp only
  set S : ℕ := ∑ i : Fin L, w₁ i
  have hS2 : ∑ i : Fin L, w₂ i = S := hS.symm
  -- Step 1: Prove the infinite-B lower bound for every p ∈ (0, 1) and q : ℕ!
  have hall : ∀ {p : ℝ}, 0 < p → p < 1 → ∀ q : ℕ,
      (apCriticalityLambda a p ^ L +
        2 * ((a ^ L : ℕ) : ℝ) * p ^ (2 * L) * (1 - p) ^ (2 * S) / (1 - (1 - p) ^ 2)) ^ q ≤
      shiftedSyrL2AP a p (q * L) := by
    intro p hp0 hp1 q
    let r : ℝ := 1 - p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have h2p_pos : 0 < 2 - p := by linarith
    have h1r2_eq : 1 - r ^ 2 = p * (2 - p) := by dsimp only [r]; ring
    have hr2_lt1 : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
    -- Bound M = max entry of w₁, w₂ + 1 so for B ≥ M + K, all shifted words fit in Fin B!
    let M : ℕ := max (Finset.univ.sup w₁) (Finset.univ.sup w₂) + 1
    have hw1_lt : ∀ i : Fin L, w₁ i < M := fun i =>
      Nat.lt_succ_of_le (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_left _ _))
    have hw2_lt : ∀ i : Fin L, w₂ i < M := fun i =>
      Nat.lt_succ_of_le (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _))
    -- Shifted last-step affine collision identity for EVERY k : ℕ!
    let iLast : Fin L := ⟨L - 1, by omega⟩
    have hi0_ne_last : (⟨0, by omega⟩ : Fin L) ≠ iLast := by
      intro h; have hv := congrArg Fin.val h; dsimp only [iLast] at hv; omega
    have hshift_aff : ∀ (k : ℕ) (x : ℚ),
        affineComposeA a (List.ofFn (fun i : Fin L => if i = iLast then w₁ i + k else w₁ i)) x =
        affineComposeA a (List.ofFn (fun i : Fin L => if i = iLast then w₂ i + k else w₂ i)) x := by
      have hlast_div : ∀ (w : Fin L → ℕ) (k : ℕ) (x : ℚ),
          affineComposeA a (List.ofFn (fun i : Fin L => if i = iLast then w i + k else w i)) x =
          affineComposeA a (List.ofFn w) x / (2 : ℚ) ^ k := by
        intro w k x
        obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
        subst hL'
        have hiLast_eq : iLast = Fin.last L' := by apply Fin.ext; simp [iLast]
        rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append,
          affineComposeA_append, affineComposeA_append]
        have hpref : (fun i : Fin L' => if i.castSucc = iLast then w i.castSucc + k else w i.castSucc) =
            (fun i : Fin L' => w i.castSucc) := by
          funext i
          have hne : i.castSucc ≠ iLast := by
            rw [hiLast_eq]; exact Fin.castSucc_ne_last i
          simp only [hne, ↓reduceIte]
        rw [hpref, hiLast_eq]; simp only [↓reduceIte, affineComposeA, affineStepA]
        rw [pow_add (2 : ℚ)]; ring
      intro k x; rw [hlast_div w₁ k x, hlast_div w₂ k x, haff x]
    -- Finite-K truncation bound (with B = M + K)!
    have hfin : ∀ K : ℕ,
        ((apCriticalityLambda a p * (1 - r ^ (2 * (M + K)))) ^ L +
          2 * ((a ^ L : ℕ) : ℝ) * p ^ (2 * L) * r ^ (2 * S) * (1 - r ^ (2 * K)) / (1 - r ^ 2)) ^ q ≤
        shiftedSyrL2AP a p (q * L) := by
      intro K
      let B := M + K
      let Block := Fin L → Fin B
      let wtB : Block → ℝ := fun b => ∏ i : Fin L, p * r ^ (b i).val
      have hwtB_nn : ∀ b : Block, 0 ≤ wtB b := fun b => Finset.prod_nonneg fun i _ => by positivity
      -- Define the 3 pairwise-disjoint colliding sets in Block × Block!
      let mk1 : Fin K → Block := fun k i =>
        if i = iLast then ⟨w₁ i + k.val, by have := hw1_lt i; have := k.isLt; omega⟩
        else ⟨w₁ i, by have := hw1_lt i; omega⟩
      let mk2 : Fin K → Block := fun k i =>
        if i = iLast then ⟨w₂ i + k.val, by have := hw2_lt i; have := k.isLt; omega⟩
        else ⟨w₂ i, by have := hw2_lt i; omega⟩
      let S_diag : Finset (Block × Block) := Finset.univ.image (fun b : Block => (b, b))
      let S_fwd : Finset (Block × Block) := Finset.univ.image (fun k : Fin K => (mk1 k, mk2 k))
      let S_bwd : Finset (Block × Block) := Finset.univ.image (fun k : Fin K => (mk2 k, mk1 k))
      have hmk_0 : ∀ k : Fin K,
          (mk1 k ⟨0, by omega⟩).val = w₁ ⟨0, by omega⟩ ∧
          (mk2 k ⟨0, by omega⟩).val = w₂ ⟨0, by omega⟩ := by
        intro k; dsimp only [mk1, mk2]; simp only [hi0_ne_last, ↓reduceIte, and_self]
      have hdisj_df : Disjoint S_diag S_fwd := by
        rw [Finset.disjoint_left]; intro z h1 h2
        simp only [S_diag, S_fwd, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨b, rfl⟩ := h1; obtain ⟨k, hk⟩ := h2
        have h12 : mk1 k = mk2 k := (congrArg Prod.fst hk).trans (congrArg Prod.snd hk).symm
        obtain ⟨ha1, ha2⟩ := hmk_0 k
        have hv := congrArg (fun f => (f ⟨0, by omega⟩).val) h12; omega
      have hdisj_db : Disjoint S_diag S_bwd := by
        rw [Finset.disjoint_left]; intro z h1 h2
        simp only [S_diag, S_bwd, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨b, rfl⟩ := h1; obtain ⟨k, hk⟩ := h2
        have h12 : mk2 k = mk1 k := (congrArg Prod.fst hk).trans (congrArg Prod.snd hk).symm
        obtain ⟨ha1, ha2⟩ := hmk_0 k
        have hv := congrArg (fun f => (f ⟨0, by omega⟩).val) h12; omega
      have hdisj_fb : Disjoint S_fwd S_bwd := by
        rw [Finset.disjoint_left]; intro z h1 h2
        simp only [S_fwd, S_bwd, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨k₁, rfl⟩ := h1; obtain ⟨k₂, hk⟩ := h2
        have h12 : mk2 k₂ = mk1 k₁ := congrArg Prod.fst hk
        obtain ⟨ha1, _⟩ := hmk_0 k₁; obtain ⟨_, hb2⟩ := hmk_0 k₂
        have hv := congrArg (fun f => (f ⟨0, by omega⟩).val) h12; omega
      have hinj_fwd : Set.InjOn (fun k : Fin K => (mk1 k, mk2 k)) ↑(Finset.univ : Finset (Fin K)) := by
        intro k₁ _ k₂ _ h
        have h1 := congrFun (congrArg Prod.fst h) iLast
        dsimp only [mk1] at h1; simp only [↓reduceIte] at h1
        have hv : w₁ iLast + k₁.val = w₁ iLast + k₂.val := congrArg (Fin.val (n := B)) h1
        exact Fin.ext (by omega)
      have hinj_bwd : Set.InjOn (fun k : Fin K => (mk2 k, mk1 k)) ↑(Finset.univ : Finset (Fin K)) := by
        intro k₁ _ k₂ _ h
        exact hinj_fwd (Finset.mem_univ k₁) (Finset.mem_univ k₂)
          (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      -- Weight evaluations!
      have hgeom : ∀ N : ℕ, ∑ v : Fin N, (p * r ^ v.val) ^ 2 = p * (1 - r ^ (2 * N)) / (2 - p) := by
        intro N
        rw [Fin.sum_univ_eq_sum_range (fun v => (p * r ^ v) ^ 2)]
        have ht : ∀ v : ℕ, (p * r ^ v) ^ 2 = p ^ 2 * (r ^ 2) ^ v := fun v => by
          rw [mul_pow, ← pow_mul, mul_comm v 2, pow_mul]
        simp_rw [ht, ← Finset.mul_sum]
        rw [geom_sum_eq hr2_lt1.ne, ← pow_mul]
        have hr21 : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2_lt1.ne
        field_simp [hr21, h2p_pos.ne']
        have hp_eq : p = 1 - r := by dsimp only [r]; ring
        rw [hp_eq]; ring
      have hdiag_val : ∑ z ∈ S_diag, wtB z.1 * wtB z.2 = (p * (1 - r ^ (2 * B)) / (2 - p)) ^ L := by
        have hinj : Set.InjOn (fun b : Block => (b, b)) ↑(Finset.univ : Finset Block) :=
          fun _ _ _ _ h => congrArg Prod.fst h
        rw [Finset.sum_image hinj]
        have hsq : ∀ b : Block, wtB b * wtB b = ∏ i : Fin L, (p * r ^ (b i).val) ^ 2 := fun b => by
          unfold wtB; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => (sq _).symm
        simp_rw [hsq]
        rw [← Fintype.prod_sum (fun (_ : Fin L) (v : Fin B) => (p * r ^ v.val) ^ 2),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, hgeom B]
      have hwt_mk : ∀ k : Fin K, wtB (mk1 k) * wtB (mk2 k) = p ^ (2 * L) * r ^ (2 * S) * (r ^ 2) ^ k.val := by
        intro k
        have hprod_split : ∀ (w : Fin L → ℕ) (f : Block),
            (∀ i, (f i).val = if i = iLast then w i + k.val else w i) →
            wtB f = p ^ L * r ^ (∑ i : Fin L, w i + k.val) := by
          intro w f hf
          unfold wtB
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum]
          congr 2
          have hpt : ∀ i : Fin L, (f i).val = w i + (if i = iLast then k.val else 0) := fun i => by
            rw [hf i]; split_ifs <;> omega
          rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hw1k := hprod_split w₁ (mk1 k) (fun i => by dsimp only [mk1]; split_ifs <;> rfl)
        have hw2k := hprod_split w₂ (mk2 k) (fun i => by dsimp only [mk2]; split_ifs <;> rfl)
        rw [hw1k, hw2k, hS2]
        calc p ^ L * r ^ (S + k.val) * (p ^ L * r ^ (S + k.val))
            = (p ^ L * p ^ L) * (r ^ (S + k.val) * r ^ (S + k.val)) := by ring
          _ = p ^ (2 * L) * r ^ (2 * S + 2 * k.val) := by
              rw [← pow_add p, ← two_mul, ← pow_add r,
                show S + k.val + (S + k.val) = 2 * S + 2 * k.val by omega]
          _ = p ^ (2 * L) * r ^ (2 * S) * (r ^ 2) ^ k.val := by
              rw [pow_add r, pow_mul r 2 k.val]; ring
      have hfwd_val : ∑ z ∈ S_fwd, wtB z.1 * wtB z.2 =
          p ^ (2 * L) * r ^ (2 * S) * (1 - r ^ (2 * K)) / (1 - r ^ 2) := by
        rw [Finset.sum_image hinj_fwd]
        simp_rw [hwt_mk, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (r ^ 2) ^ k),
          geom_sum_eq hr2_lt1.ne, ← pow_mul]
        have hr21 : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2_lt1.ne
        have h1r2 : 1 - r ^ 2 ≠ 0 := by linarith
        field_simp [hr21, h1r2]; ring
      have hbwd_val : ∑ z ∈ S_bwd, wtB z.1 * wtB z.2 = ∑ z ∈ S_fwd, wtB z.1 * wtB z.2 := by
        rw [Finset.sum_image hinj_fwd, Finset.sum_image hinj_bwd]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      -- Compare our subset sum to the full affine-collision sum and invoke supermultiplicativity!
      have hbase_le :
          (apCriticalityLambda a p * (1 - r ^ (2 * B))) ^ L +
            2 * ((a ^ L : ℕ) : ℝ) * p ^ (2 * L) * r ^ (2 * S) * (1 - r ^ (2 * K)) / (1 - r ^ 2) ≤
          ((a ^ L : ℕ) : ℝ) *
            ∑ w₁' : Block, ∑ w₂' : Block,
              if (∀ x : ℚ, affineComposeA a (List.ofFn (fun i => (w₁' i).val)) x =
                           affineComposeA a (List.ofFn (fun i => (w₂' i).val)) x) then
                wtB w₁' * wtB w₂' else 0 := by
        have hsub :
            (∑ z ∈ S_diag, wtB z.1 * wtB z.2) +
            (∑ z ∈ S_fwd, wtB z.1 * wtB z.2) +
            (∑ z ∈ S_bwd, wtB z.1 * wtB z.2) ≤
            ∑ z : Block × Block,
              if (∀ x : ℚ, affineComposeA a (List.ofFn (fun i => (z.1 i).val)) x =
                           affineComposeA a (List.ofFn (fun i => (z.2 i).val)) x) then
                wtB z.1 * wtB z.2 else 0 := by
          have hdu : Disjoint (S_diag ∪ S_fwd) S_bwd := Finset.disjoint_union_left.mpr ⟨hdisj_db, hdisj_fb⟩
          have hrew :
              (∑ z ∈ S_diag, wtB z.1 * wtB z.2) +
              (∑ z ∈ S_fwd, wtB z.1 * wtB z.2) +
              (∑ z ∈ S_bwd, wtB z.1 * wtB z.2) =
              ∑ z ∈ (S_diag ∪ S_fwd) ∪ S_bwd,
                if (∀ x : ℚ, affineComposeA a (List.ofFn (fun i => (z.1 i).val)) x =
                             affineComposeA a (List.ofFn (fun i => (z.2 i).val)) x) then
                  wtB z.1 * wtB z.2 else 0 := by
            rw [Finset.sum_union hdu, Finset.sum_union hdisj_df]
            congr 1; congr 1
            · refine Finset.sum_congr rfl fun z hz => ?_
              simp only [S_diag, Finset.mem_image] at hz; obtain ⟨b, _, rfl⟩ := hz
              simp only [implies_true, ↓reduceIte]
            · refine Finset.sum_congr rfl fun z hz => ?_
              simp only [S_fwd, Finset.mem_image] at hz; obtain ⟨k, _, rfl⟩ := hz
              have heq_f : ∀ x : ℚ, affineComposeA a (List.ofFn (fun i => (mk1 k i).val)) x =
                  affineComposeA a (List.ofFn (fun i => (mk2 k i).val)) x := by
                intro x
                have h1 : (fun i : Fin L => (mk1 k i).val) = (fun i => if i = iLast then w₁ i + k.val else w₁ i) := by
                  funext i; dsimp only [mk1]; split_ifs <;> rfl
                have h2 : (fun i : Fin L => (mk2 k i).val) = (fun i => if i = iLast then w₂ i + k.val else w₂ i) := by
                  funext i; dsimp only [mk2]; split_ifs <;> rfl
                rw [h1, h2]; exact hshift_aff k.val x
              simp only [heq_f, implies_true, ↓reduceIte]
            · refine Finset.sum_congr rfl fun z hz => ?_
              simp only [S_bwd, Finset.mem_image] at hz; obtain ⟨k, _, rfl⟩ := hz
              have heq_b : ∀ x : ℚ, affineComposeA a (List.ofFn (fun i => (mk2 k i).val)) x =
                  affineComposeA a (List.ofFn (fun i => (mk1 k i).val)) x := by
                intro x
                have h1 : (fun i : Fin L => (mk1 k i).val) = (fun i => if i = iLast then w₁ i + k.val else w₁ i) := by
                  funext i; dsimp only [mk1]; split_ifs <;> rfl
                have h2 : (fun i : Fin L => (mk2 k i).val) = (fun i => if i = iLast then w₂ i + k.val else w₂ i) := by
                  funext i; dsimp only [mk2]; split_ifs <;> rfl
                rw [h1, h2]; exact (hshift_aff k.val x).symm
              simp only [heq_b, implies_true, ↓reduceIte]
          rw [hrew]
          exact Finset.sum_le_univ_sum_of_nonneg fun z => by
            split_ifs; exact mul_nonneg (hwtB_nn z.1) (hwtB_nn z.2); exact le_rfl
        rw [Fintype.sum_prod_type] at hsub
        rw [hdiag_val, hbwd_val, hfwd_val] at hsub
        have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ ((a ^ L : ℕ) : ℝ))
        refine le_trans (le_of_eq ?_) hmul
        have ha_scale : ((a ^ L : ℕ) : ℝ) * (p * (1 - r ^ (2 * B)) / (2 - p)) ^ L =
            (apCriticalityLambda a p * (1 - r ^ (2 * B))) ^ L := by
          unfold apCriticalityLambda; rw [Nat.cast_pow, ← mul_pow]; congr 1; ring
        rw [← ha_scale]; ring
      have hbase_nn : 0 ≤ (apCriticalityLambda a p * (1 - r ^ (2 * B))) ^ L +
          2 * ((a ^ L : ℕ) : ℝ) * p ^ (2 * L) * r ^ (2 * S) * (1 - r ^ (2 * K)) / (1 - r ^ 2) := by
        have h1 : 0 ≤ 1 - r ^ (2 * B) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 2 * B)]
        have h2 : 0 ≤ 1 - r ^ (2 * K) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 2 * K)]
        have h3 : 0 < 1 - r ^ 2 := by linarith
        have h4 : 0 ≤ apCriticalityLambda a p := by unfold apCriticalityLambda; positivity
        positivity
      have hpow_le := pow_le_pow_left₀ hbase_nn hbase_le q
      exact le_trans hpow_le
        (shiftedSyrMeasureAP_supermult_affine_collision_lower_bound ha ha3 hp0 hp1 L (by omega) B q)
    -- Let K → ∞!
    have ht_r2K : Tendsto (fun K : ℕ => r ^ (2 * K)) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hr0.le 2) hr2_lt1
      simpa only [pow_mul] using h
    have ht_1K : Tendsto (fun K : ℕ => 1 - r ^ (2 * K)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub ht_r2K
    have ht_1MK : Tendsto (fun K : ℕ => 1 - r ^ (2 * (M + K))) atTop (𝓝 1) := by
      have h := ht_1K.comp (tendsto_add_atTop_nat M)
      simpa only [Function.comp_def, add_comm] using h
    have ht_lam : Tendsto (fun K : ℕ => (apCriticalityLambda a p * (1 - r ^ (2 * (M + K)))) ^ L) atTop
        (𝓝 (apCriticalityLambda a p ^ L)) := by
      have h := ((tendsto_const_nhds (x := apCriticalityLambda a p)).mul ht_1MK).pow L
      simpa only [mul_one] using h
    have ht_exc : Tendsto
        (fun K : ℕ => 2 * ((a ^ L : ℕ) : ℝ) * p ^ (2 * L) * r ^ (2 * S) * (1 - r ^ (2 * K)) / (1 - r ^ 2))
        atTop
        (𝓝 (2 * ((a ^ L : ℕ) : ℝ) * p ^ (2 * L) * r ^ (2 * S) / (1 - r ^ 2))) := by
      have h := ((tendsto_const_nhds (x := 2 * ((a ^ L : ℕ) : ℝ) * p ^ (2 * L) * r ^ (2 * S))).mul ht_1K).div_const (1 - r ^ 2)
      simpa only [mul_one] using h
    exact le_of_tendsto ((ht_lam.add ht_exc).pow q) (Eventually.of_forall hfin)
  -- Step 2: Continuity at the critical point p_c = 2 / (a + 1) gives strictly subcritical blowup!
  refine ⟨hall, ?_⟩
  let pc : ℝ := 2 / ((a : ℝ) + 1)
  have ha_ge3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
  have hpc_pos : 0 < pc := by dsimp only [pc]; positivity
  have hpc_le_half : pc ≤ 1 / 2 := by
    dsimp only [pc]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hpc_lt1 : pc < 1 := by linarith
  have hlam_pc : apCriticalityLambda a pc = 1 := by
    unfold apCriticalityLambda; dsimp only [pc]
    have ha1 : (a : ℝ) + 1 ≠ 0 := by linarith
    have ha0 : (a : ℝ) ≠ 0 := by linarith
    field_simp [ha1, ha0]; ring
  let G : ℝ → ℝ := fun p =>
    apCriticalityLambda a p ^ L +
      2 * ((a ^ L : ℕ) : ℝ) * p ^ (2 * L) * (1 - p) ^ (2 * S) / (1 - (1 - p) ^ 2)
  have hG_pc_gt1 : 1 < G pc := by
    dsimp only [G]; rw [hlam_pc, one_pow]
    have h1 : 0 < 1 - pc := by linarith
    have h2 : 0 < 1 - (1 - pc) ^ 2 := by nlinarith
    have haL : (0 : ℝ) < ((a ^ L : ℕ) : ℝ) := by positivity
    have hexc : 0 < 2 * ((a ^ L : ℕ) : ℝ) * pc ^ (2 * L) * (1 - pc) ^ (2 * S) / (1 - (1 - pc) ^ 2) := by
      positivity
    linarith
  have hG_cont : ContinuousAt G pc := by
    have h2pc : 2 - pc ≠ 0 := by linarith
    have h1rpc : 1 - (1 - pc) ^ 2 ≠ 0 := by nlinarith
    have hlam_c : ContinuousAt (fun p => apCriticalityLambda a p) pc := by
      unfold apCriticalityLambda
      exact (continuousAt_const.mul continuousAt_id).div (continuousAt_const.sub continuousAt_id) h2pc
    have hnum_c : ContinuousAt
        (fun p => 2 * ((a ^ L : ℕ) : ℝ) * p ^ (2 * L) * (1 - p) ^ (2 * S)) pc :=
      ((continuousAt_const.mul (continuousAt_id.pow _)).mul ((continuousAt_const.sub continuousAt_id).pow _))
    have hden_c : ContinuousAt (fun p => 1 - (1 - p) ^ 2) pc :=
      continuousAt_const.sub ((continuousAt_const.sub continuousAt_id).pow 2)
    exact (hlam_c.pow L).add (hnum_c.div hden_c h1rpc)
  have hev := (hG_cont.tendsto.eventually (Ioi_mem_nhds hG_pc_gt1))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let p0 : ℝ := pc - min (pc / 2) (δ / 2)
  have hp0_pos : 0 < p0 := by
    dsimp only [p0]; have : min (pc / 2) (δ / 2) ≤ pc / 2 := min_le_left _ _; linarith
  have hp0_lt_pc : p0 < pc := by
    dsimp only [p0]; have : 0 < min (pc / 2) (δ / 2) := lt_min (half_pos hpc_pos) (half_pos hδ_pos); linarith
  have hp0_lt1 : p0 < 1 := lt_trans hp0_lt_pc hpc_lt1
  have hp0_dist : dist p0 pc < δ := by
    rw [Real.dist_eq]
    have h1 : p0 - pc = -min (pc / 2) (δ / 2) := by dsimp only [p0]; ring
    have h2 : 0 ≤ min (pc / 2) (δ / 2) := le_min (by linarith) (by linarith)
    have h3 : min (pc / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    rw [h1, abs_neg, abs_of_nonneg h2]; linarith
  have hG_p0 : 1 < G p0 := hδ hp0_dist
  have hlam_p0 : apCriticalityLambda a p0 < 1 := by
    unfold apCriticalityLambda
    have h2p0 : 0 < 2 - p0 := by linarith
    rw [div_lt_one h2p0]
    have hpc_eq : ((a : ℝ) + 1) * pc = 2 := by dsimp only [pc]; field_simp [show (a : ℝ) + 1 ≠ 0 by linarith]
    nlinarith
  refine ⟨p0, hp0_pos, hp0_lt_pc, hlam_p0, ?_⟩
  exact tendsto_atTop_mono (fun q => hall hp0_pos hp0_lt1 q) (tendsto_pow_atTop_atTop_of_one_lt hG_p0)

/-- **UNIVERSAL MERSENNE `a = 2^t - 1` (`∀ t ≥ 2`: `3, 7, 15, 31, 63, ...`) SUBCRITICAL `SHIFT_a` BLOWUP (`[IY1B]` + `[IZ1B]`)**:
1. For **EVERY `t ≥ 2`** (`a := 2^t - 1`), the single `L = 4` family `(0, 0, 2t, k) ↔ (1, 0, t - 1, k + t)`
   proves for EVERY `p ∈ (0, 1)` and `q : ℕ`:
   `a^{4q} ∑ (shiftedSyrMeasureAP a p (4*q))^2 ≥ (Λ(a, p)^4 + 2 a^4 p^8 (1 - p)^{4 t} / (1 - (1 - p)^2))^q`,
   yielding a **STRICTLY SUBCRITICAL `p < 2 / (a + 1) = 2^{1 - t}`** (`Λ(a, p) < 1`) where `SHIFT_a` blows up exponentially!
2. At **Collatz `t = 2, a = 3`**: exact critical margin **`Z_4(1/2) ≥ 1 + 27 / 8192`** AND explicit subcritical
   blowup at **`p = 4997 / 10000 < 1/2`**! -/
theorem universal_mersenne_shift_a_subcritical_l2_blowup :
    (∀ t : ℕ, 2 ≤ t →
      let a : ℕ := 2 ^ t - 1
      (∀ {p : ℝ}, 0 < p → p < 1 → ∀ q : ℕ,
        (apCriticalityLambda a p ^ 4 +
          2 * ((a ^ 4 : ℕ) : ℝ) * p ^ 8 * (1 - p) ^ (4 * t) / (1 - (1 - p) ^ 2)) ^ q ≤
        shiftedSyrL2AP a p (4 * q)) ∧
      (∃ p : ℝ, 0 < p ∧ p < 2 / ((a : ℝ) + 1) ∧ apCriticalityLambda a p < 1 ∧
        Tendsto (fun q : ℕ => shiftedSyrL2AP a p (4 * q)) atTop atTop)) ∧
    (apCriticalityLambda 3 (1 / 2) ^ 4 +
        2 * ((3 ^ 4 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 8 * (1 - (1 / 2 : ℝ)) ^ 8 / (1 - (1 - (1 / 2 : ℝ)) ^ 2) =
      1 + 27 / 8192) ∧
    (Tendsto (fun q : ℕ => shiftedSyrL2P (4997 / 10000) (4 * q)) atTop atTop) := by
  have hall_mers : ∀ t : ℕ, 2 ≤ t →
      let a : ℕ := 2 ^ t - 1
      (∀ {p : ℝ}, 0 < p → p < 1 → ∀ q : ℕ,
        (apCriticalityLambda a p ^ 4 +
          2 * ((a ^ 4 : ℕ) : ℝ) * p ^ 8 * (1 - p) ^ (4 * t) / (1 - (1 - p) ^ 2)) ^ q ≤
        shiftedSyrL2AP a p (4 * q)) ∧
      (∃ p : ℝ, 0 < p ∧ p < 2 / ((a : ℝ) + 1) ∧ apCriticalityLambda a p < 1 ∧
        Tendsto (fun q : ℕ => shiftedSyrL2AP a p (4 * q)) atTop atTop) := by
    intro t ht
    dsimp only
    let a : ℕ := 2 ^ t - 1
    have h2t_ge4 : 4 ≤ 2 ^ t := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ht)
    have ha3 : 3 ≤ a := by dsimp only [a]; omega
    have ha_odd : a % 2 = 1 := by
      have h2dvd : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
      dsimp only [a]; omega
    let w₁ : Fin 4 → ℕ := ![0, 0, 2 * t, 0]
    let w₂ : Fin 4 → ℕ := ![1, 0, t - 1, t]
    have hlist1 : List.ofFn w₁ = [0, 0, 2 * t, 0] := by simp [w₁]
    have hlist2 : List.ofFn w₂ = [1, 0, t - 1, t] := by simp [w₂]
    have hS1 : ∑ i : Fin 4, w₁ i = 2 * t := by
      rw [Fin.sum_univ_four]; dsimp only [w₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]; omega
    have hS2 : ∑ i : Fin 4, w₂ i = 2 * t := by
      rw [Fin.sum_univ_four]; dsimp only [w₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]; omega
    have haff : ∀ x : ℚ, affineComposeA a (List.ofFn w₁) x = affineComposeA a (List.ofFn w₂) x := by
      rw [hlist1, hlist2]; exact (general_a_mersenne_and_five_len_four_collisions.1 t ht).2
    have hres := shiftedSyrMeasureAP_single_collision_family_blowup ha_odd ha3 (by decide : 2 ≤ 4)
      w₁ w₂ (by simp [w₁, w₂]) (hS1.trans hS2.symm) haff
    dsimp only at hres
    rw [hS1, show 2 * (2 * t) = 4 * t by omega] at hres
    refine ⟨fun hp0 hp1 q => ?_, ?_⟩
    · have h := hres.1 hp0 hp1 q
      simpa only [mul_comm q 4] using h
    · obtain ⟨p, hp0, hpc, hlam, htend⟩ := hres.2
      exact ⟨p, hp0, hpc, hlam, by simpa only [mul_comm _ 4] using htend⟩
  refine ⟨hall_mers, ?_, ?_⟩
  · unfold apCriticalityLambda; norm_num
  · have h3 := (hall_mers 2 (by decide)).1
      (by norm_num : (0 : ℝ) < 4997 / 10000) (by norm_num : (4997 / 10000 : ℝ) < 1)
    have hbase : 1 < apCriticalityLambda ((2 ^ 2 - 1 : ℕ)) (4997 / 10000) ^ 4 +
        2 * ((((2 ^ 2 - 1 : ℕ)) ^ 4 : ℕ) : ℝ) * (4997 / 10000 : ℝ) ^ 8 *
          (1 - (4997 / 10000 : ℝ)) ^ (4 * 2) / (1 - (1 - (4997 / 10000 : ℝ)) ^ 2) := by
      unfold apCriticalityLambda; norm_num
    have ht : Tendsto (fun q : ℕ => shiftedSyrL2AP 3 (4997 / 10000) (4 * q)) atTop atTop :=
      tendsto_atTop_mono (fun q => h3 q) (tendsto_pow_atTop_atTop_of_one_lt hbase)
    simpa only [shiftedSyrL2AP_three_eq_shiftedSyrL2P] using ht

/-- **EXPLICIT NON-MERSENNE `a = 5` (`L = 4`, `W = 187`, `p < 1/3`) AND `a = 9` (`L = 5`, `W = 8203`, `p < 1/5`)
SUBCRITICAL `SHIFT_a` BLOWUP + CONTRAST WITH `TRUE_a`'S ZERO AFFINE COLLISIONS FOR ALL ODD `a ≥ 3` (`[IZ1B]`)**! -/
theorem non_mersenne_five_and_nine_shift_a_subcritical_l2_blowup_and_true_contrast :
    (∃ p : ℝ, 0 < p ∧ p < 1 / 3 ∧ apCriticalityLambda 5 p < 1 ∧
      Tendsto (fun q : ℕ => shiftedSyrL2AP 5 p (4 * q)) atTop atTop) ∧
    (∃ p : ℝ, 0 < p ∧ p < 1 / 5 ∧ apCriticalityLambda 9 p < 1 ∧
      Tendsto (fun q : ℕ => shiftedSyrL2AP 9 p (5 * q)) atTop atTop) ∧
    (∀ a : ℕ, a % 2 = 1 → 3 ≤ a → ∀ (L : ℕ) (w₁ w₂ : Fin L → ℕ),
      (∀ i, 1 ≤ w₁ i) → (∀ i, 1 ≤ w₂ i) →
      (∀ x : ℚ, affineComposeA a (List.ofFn w₁) x = affineComposeA a (List.ofFn w₂) x) →
      w₁ = w₂) := by
  refine ⟨?_, ?_, ?_⟩
  · -- a = 5, L = 4: [0, 0, 5, 0] <-> [1, 0, 0, 4]
    let w₁ : Fin 4 → ℕ := ![0, 0, 5, 0]
    let w₂ : Fin 4 → ℕ := ![1, 0, 0, 4]
    have hlist1 : List.ofFn w₁ = [0, 0, 5, 0] := by simp [w₁]
    have hlist2 : List.ofFn w₂ = [1, 0, 0, 4] := by simp [w₂]
    have hS : ∑ i : Fin 4, w₁ i = ∑ i : Fin 4, w₂ i := by decide
    have haff : ∀ x : ℚ, affineComposeA 5 (List.ofFn w₁) x = affineComposeA 5 (List.ofFn w₂) x := by
      rw [hlist1, hlist2]; exact general_a_mersenne_and_five_len_four_collisions.2.2
    obtain ⟨p, hp0, hpc, hlam, ht⟩ :=
      (shiftedSyrMeasureAP_single_collision_family_blowup (by decide) (by decide) (by decide : 2 ≤ 4)
        w₁ w₂ (by decide) hS haff).2
    refine ⟨p, hp0, ?_, hlam, by simpa only [mul_comm _ 4] using ht⟩
    norm_num at hpc; exact hpc
  · -- a = 9, L = 5: [0, 0, 6, 2, 0] <-> [1, 0, 0, 1, 6] (W = 8203, S = 8)
    let w₁ : Fin 5 → ℕ := ![0, 0, 6, 2, 0]
    let w₂ : Fin 5 → ℕ := ![1, 0, 0, 1, 6]
    have hlist1 : List.ofFn w₁ = [0, 0, 6, 2, 0] := by simp [w₁]
    have hlist2 : List.ofFn w₂ = [1, 0, 0, 1, 6] := by simp [w₂]
    have hS : ∑ i : Fin 5, w₁ i = ∑ i : Fin 5, w₂ i := by decide
    have haff : ∀ x : ℚ, affineComposeA 9 (List.ofFn w₁) x = affineComposeA 9 (List.ofFn w₂) x := by
      intro x; rw [hlist1, hlist2]; simp only [affineComposeA, affineStepA]; ring
    obtain ⟨p, hp0, hpc, hlam, ht⟩ :=
      (shiftedSyrMeasureAP_single_collision_family_blowup (by decide) (by decide) (by decide : 2 ≤ 5)
        w₁ w₂ (by decide) hS haff).2
    refine ⟨p, hp0, ?_, hlam, by simpa only [mul_comm _ 5] using ht⟩
    norm_num at hpc; exact hpc
  · -- Sharp TRUE_a contrast: ZERO affine collisions for ALL odd a ≥ 3, ALL L!
    intro a ha _ L w₁ w₂ hw1 hw2 haff
    have h0 := haff 0
    have hsum_eq : ∀ (k : ℕ) (w : Fin k → ℕ), (List.ofFn w).sum = genTotalSum w := by
      intro k
      induction k with
      | zero => intro w; simp [genTotalSum]
      | succ k ihk =>
          intro w
          rw [List.ofFn_succ', List.concat_eq_append, List.sum_append, List.sum_singleton, ihk]
          unfold genTotalSum; rw [Fin.sum_univ_castSucc]
    have hnum_eq : ∀ (k : ℕ) (w : Fin k → ℕ), wordNumA a (List.ofFn w) = genWordNum a w := by
      intro k
      induction k with
      | zero => intro w; simp [wordNumA, genWordNum]
      | succ k ihk =>
          intro w
          rw [List.ofFn_succ', List.concat_eq_append, wordNumA_append_singleton,
            ihk, hsum_eq]
          unfold genWordNum
          rw [Fin.sum_univ_castSucc, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            have hpow : a * a ^ (k - 1 - j.val) = a ^ (k + 1 - 1 - j.castSucc.val) := by
              rw [← pow_succ']; congr 1; simp only [Fin.val_castSucc]; omega
            have hpref : genPrefixSum w j.castSucc = genPrefixSum (fun i => w i.castSucc) j := by
              unfold genPrefixSum
              refine (Finset.sum_bij (fun (i : Fin k) _ => i.castSucc) ?_ ?_ ?_ ?_).symm
              · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Fin.val_castSucc] at hi ⊢; exact hi
              · intro _ _ _ _ h; exact Fin.castSucc_injective k h
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have hjlt : j.castSucc.val < k := j.isLt
                refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi
              · intro _ _; rfl
            rw [hpref, ← mul_assoc, hpow]
          · simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
            congr 1
            unfold genTotalSum genPrefixSum
            refine Finset.sum_bij (fun (i : Fin k) _ => i.castSucc) ?_ ?_ ?_ ?_
            · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Fin.val_castSucc, Fin.val_last, i.isLt]
            · intro _ _ _ _ h; exact Fin.castSucc_injective k h
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last] at hi
              exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro _ _; rfl
    have hclosed_eq : ∀ (w : Fin L → ℕ), affineComposeA a (List.ofFn w) 0 = genWordRat a w := by
      intro w
      rw [affineComposeA_closed_form]; simp only [mul_zero, zero_add]
      unfold genWordRat
      rw [hnum_eq L w, hsum_eq L w]
      push_cast; rfl
    rw [hclosed_eq w₁, hclosed_eq w₂] at h0
    exact true_genWordRat_injective (Nat.odd_iff.mpr ha) hw1 hw2 h0

-- ============================================================================
-- §3. EXACT ALL-`m ≥ 4`, ALL-`v_min` `3`-ADIC `T_4`-ORBIT JACOBIAN `2^{v_min}`
--     & ALL-`p` ZERO-MEAN PURE `T_4`-COSINE AMPLIFICATION BARRIER #8 (`[IZ1A]`)
-- ============================================================================

private theorem four_pow_three_pow_lte_unit (r : ℕ) :
    ∃ u : ℕ, 4 ^ (3 ^ r) = 1 + 3 ^ (r + 1) * u ∧
      (1 ≤ r → u % 9 = 7) := by
  induction r with
  | zero => exact ⟨1, by decide, fun h => by omega⟩
  | succ r ih =>
      obtain ⟨u, hu, hmod⟩ := ih
      rcases r with _ | r'
      · exact ⟨7, by decide, fun _ => by decide⟩
      · have hmod7 : u % 9 = 7 := hmod (by omega)
        have h3_dvd : 9 ∣ 3 ^ (r' + 2) := by
          have : 3 ^ (r' + 2) = 9 * 3 ^ r' := by rw [pow_add]; norm_num; ring
          rw [this]; exact dvd_mul_right 9 _
        refine ⟨u + 3 ^ (r' + 2) * u ^ 2 + 3 ^ (2 * r' + 3) * u ^ 3, ?_, ?_⟩
        · rw [pow_succ 3 (r' + 1), pow_mul, hu]
          have hpow1 : 3 ^ (r' + 1 + 1 + 1) * (3 ^ (r' + 2) * u ^ 2) =
              3 * (3 ^ (r' + 1 + 1) * u) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            have h1 : 3 ^ (r' + 1 + 1 + 1) * 3 ^ (r' + 2) = 3 * 3 ^ ((r' + 1 + 1) * 2) := by
              rw [← pow_add, ← pow_succ']; congr 1; omega
            calc 3 ^ (r' + 1 + 1 + 1) * (3 ^ (r' + 2) * u ^ 2)
                = (3 ^ (r' + 1 + 1 + 1) * 3 ^ (r' + 2)) * u ^ 2 := by ring
              _ = (3 * 3 ^ ((r' + 1 + 1) * 2)) * u ^ 2 := by rw [h1]
              _ = _ := by ring
          have hpow2 : 3 ^ (r' + 1 + 1 + 1) * (3 ^ (2 * r' + 3) * u ^ 3) =
              (3 ^ (r' + 1 + 1) * u) ^ 3 := by
            rw [mul_pow, ← pow_mul]
            have h2 : 3 ^ (r' + 1 + 1 + 1) * 3 ^ (2 * r' + 3) = 3 ^ ((r' + 1 + 1) * 3) := by
              rw [← pow_add]; congr 1; omega
            calc 3 ^ (r' + 1 + 1 + 1) * (3 ^ (2 * r' + 3) * u ^ 3)
                = (3 ^ (r' + 1 + 1 + 1) * 3 ^ (2 * r' + 3)) * u ^ 3 := by ring
              _ = 3 ^ ((r' + 1 + 1) * 3) * u ^ 3 := by rw [h2]
          have hpow0 : 3 ^ (r' + 1 + 1 + 1) * u = 3 * (3 ^ (r' + 1 + 1) * u) := by
            rw [pow_succ' 3 (r' + 1 + 1)]; ring
          calc (1 + 3 ^ (r' + 1 + 1) * u) ^ 3
              = 1 + 3 * (3 ^ (r' + 1 + 1) * u) + 3 * (3 ^ (r' + 1 + 1) * u) ^ 2 +
                  (3 ^ (r' + 1 + 1) * u) ^ 3 := by ring
            _ = 1 + 3 ^ (r' + 1 + 1 + 1) * u + 3 ^ (r' + 1 + 1 + 1) * (3 ^ (r' + 2) * u ^ 2) +
                  3 ^ (r' + 1 + 1 + 1) * (3 ^ (2 * r' + 3) * u ^ 3) := by rw [hpow0, hpow1, hpow2]
            _ = _ := by ring
        · intro _
          have h9_2 : 9 ∣ 3 ^ (2 * r' + 3) := by
            have : 3 ^ (2 * r' + 3) = 9 * 3 ^ (2 * r' + 1) := by
              rw [show 2 * r' + 3 = 2 + (2 * r' + 1) by omega, pow_add]; norm_num
            rw [this]; exact dvd_mul_right 9 _
          obtain ⟨c1, hc1⟩ := h3_dvd
          obtain ⟨c2, hc2⟩ := h9_2
          have heq : u + 3 ^ (r' + 2) * u ^ 2 + 3 ^ (2 * r' + 3) * u ^ 3 =
              u + 9 * (c1 * u ^ 2 + c2 * u ^ 3) := by rw [hc1, hc2]; ring
          rw [heq, Nat.add_mul_mod_self_left, hmod7]

/-- **EXACT ALL-`m ≥ 4`, ALL-`v_min` `3`-ADIC `T_4`-ORBIT JACOBIAN THEOREM (`[IZ1A]`)**:
For EVERY `v_min : ℕ` (`0` = `SHIFT`, `1` = `TRUE`, `2, 3, ...`) and EVERY `m ≥ 4`:
Let `k_* : ZMod (3^m)` be the unique `T_4`-orbit coordinate of the leading-branch fixed point `y_*`
satisfying `(2^{v_min} - 3) * y_* = 1` in `ZMod (3^m)`.
If `t_*, t' : ZMod (3^(m-1))` are the leading-branch `T_4`-orbit images of `k_*` and `k_* + 3^(m-2)`
(characterized uniquely by `4^{t_*} ≡ 2^{v_min} * y(k_*) (mod 3^m)` and
`4^{t'} ≡ 2^{v_min} * y(k_* + 3^(m-2)) (mod 3^m)`), then **EXACTLY IN `ZMod (3^(m-1))`**:
**`t' - t_* = ((2 ^ v_min * 3 ^ (m - 3) : ℕ) : ZMod (3 ^ (m - 1)))`**!
- `v_min = 0` (`SHIFT`): multiplier **`1`** (`3^(m-3)` — **NEUTRAL `1:1` LOCK**!),
- `v_min = 1` (`TRUE`): multiplier **`2`** (`2 · 3^(m-3)` — **HYPERBOLIC `2×` STRETCH**!),
- `v_min = 2, 3`: multipliers **`4, 8`** (**HYPERBOLIC `4×, 8×` STRETCH**!). -/
theorem tFour_orbit_jacobian_exact_all_vmin (v_min m : ℕ) (hm : 4 ≤ m) :
    ∀ (k_star : ZMod (3 ^ m)) (t_star t_pert : ZMod (3 ^ (m - 1))),
      let y_star := tFourIter m k_star.val 0
      let y_pert := tFourIter m (k_star + ((3 ^ (m - 2) : ℕ) : ZMod (3 ^ m))).val 0
      ((2 : ZMod (3 ^ m)) ^ v_min - 3) * y_star = 1 →
      (4 : ZMod (3 ^ m)) ^ t_star.val = (2 : ZMod (3 ^ m)) ^ v_min * y_star →
      (4 : ZMod (3 ^ m)) ^ t_pert.val = (2 : ZMod (3 ^ m)) ^ v_min * y_pert →
      t_pert - t_star = ((2 ^ v_min * 3 ^ (m - 3) : ℕ) : ZMod (3 ^ (m - 1))) := by
  rcases m with _ | _ | _ | _ | m'
  · omega
  · omega
  · omega
  · omega
  change ∀ (k_star : ZMod (3 ^ (m' + 4))) (t_star t_pert : ZMod (3 ^ (m' + 3))),
    let y_star := tFourIter (m' + 4) k_star.val 0
    let y_pert := tFourIter (m' + 4) (k_star + ((3 ^ (m' + 2) : ℕ) : ZMod (3 ^ (m' + 4)))).val 0
    ((2 : ZMod (3 ^ (m' + 4))) ^ v_min - 3) * y_star = 1 →
    (4 : ZMod (3 ^ (m' + 4))) ^ t_star.val = (2 : ZMod (3 ^ (m' + 4))) ^ v_min * y_star →
    (4 : ZMod (3 ^ (m' + 4))) ^ t_pert.val = (2 : ZMod (3 ^ (m' + 4))) ^ v_min * y_pert →
    t_pert - t_star = ((2 ^ v_min * 3 ^ (m' + 1) : ℕ) : ZMod (3 ^ (m' + 3)))
  intro k_star t_star t_pert y_star y_pert hfix ht_star ht_pert
  -- Step 1: Show 4^{t_star} = 4^{k_star} in ZMod (3^(m'+4))!
  have hk_star_4 : (4 : ZMod (3 ^ (m' + 5))) ^ k_star.val =
      ((3 * y_star.val + 1 : ℕ) : ZMod (3 ^ (m' + 5))) := (three_mul_tFourIter_add_one (m' + 4) k_star.val).symm
  have hk_pert_4 : (4 : ZMod (3 ^ (m' + 5))) ^ (k_star + ((3 ^ (m' + 2) : ℕ) : ZMod (3 ^ (m' + 4)))).val =
      ((3 * y_pert.val + 1 : ℕ) : ZMod (3 ^ (m' + 5))) :=
    (three_mul_tFourIter_add_one (m' + 4) _).symm
  -- Note 4^(3^(m'+4)) = 1 in ZMod (3^(m'+5)), so 4^(k_star + 3^(m'+2)).val = 4^(k_star.val) * 4^(3^(m'+2))!
  have h4_ord : (4 : ZMod (3 ^ (m' + 5))) ^ (3 ^ (m' + 4)) = 1 := by
    have h2 := two_pow_three_pow_eq_neg_one (m' + 4)
    calc (4 : ZMod (3 ^ (m' + 5))) ^ (3 ^ (m' + 4))
        = ((2 : ZMod (3 ^ (m' + 5))) ^ 2) ^ (3 ^ (m' + 4)) := by norm_num
      _ = ((2 : ZMod (3 ^ (m' + 5))) ^ (3 ^ (m' + 4))) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (-1) ^ 2 := by rw [h2]
      _ = 1 := by norm_num
  have h4_pert_split :
      (4 : ZMod (3 ^ (m' + 5))) ^ (k_star + ((3 ^ (m' + 2) : ℕ) : ZMod (3 ^ (m' + 4)))).val =
      (4 : ZMod (3 ^ (m' + 5))) ^ k_star.val * (4 : ZMod (3 ^ (m' + 5))) ^ (3 ^ (m' + 2)) := by
    have hval_add : (k_star + ((3 ^ (m' + 2) : ℕ) : ZMod (3 ^ (m' + 4)))).val =
        (k_star.val + 3 ^ (m' + 2)) % 3 ^ (m' + 4) := by
      have hc : k_star + ((3 ^ (m' + 2) : ℕ) : ZMod (3 ^ (m' + 4))) =
          ((k_star.val + 3 ^ (m' + 2) : ℕ) : ZMod (3 ^ (m' + 4))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast]
    rw [hval_add, ← pow_add]
    set n := k_star.val + 3 ^ (m' + 2)
    have hdiv := Nat.div_add_mod n (3 ^ (m' + 4))
    conv_rhs => rw [← hdiv]
    rw [pow_add (4 : ZMod (3 ^ (m' + 5))), pow_mul (4 : ZMod (3 ^ (m' + 5))), h4_ord, one_pow, one_mul]
  -- Step 2: Obtain the exact 3-adic LTE units u2 (for 4^(3^(m'+2))) and u1 (for 4^(3^(m'+1))) with u2 % 9 = u1 % 9 = 7!
  obtain ⟨u2, hu2, hmod_u2⟩ := four_pow_three_pow_lte_unit (m' + 2)
  obtain ⟨u1, hu1, hmod_u1⟩ := four_pow_three_pow_lte_unit (m' + 1)
  have hu2_mod9 : u2 % 9 = 7 := hmod_u2 (by omega)
  have hu1_mod9 : u1 % 9 = 7 := hmod_u1 (by omega)
  -- Step 3: Prove 4^{t_pert} = 4^{t_star} * 4^{2^v_min * 3^(m'+1)} in ZMod (3^(m'+4))!
  have h4_target : (4 : ZMod (3 ^ (m' + 4))) ^ t_pert.val =
      (4 : ZMod (3 ^ (m' + 4))) ^ t_star.val *
        (4 : ZMod (3 ^ (m' + 4))) ^ (2 ^ v_min * 3 ^ (m' + 1)) := by
    -- Compute both sides via 3 * (LHS - RHS) = 0 in ZMod (3^(m'+5))? Even cleaner: lift directly in ZMod (3^(m'+4))!
    -- From hk_pert_4 & hk_star_4: 3 * (y_pert.val - y_star.val) ≡ 4^{k_star} * (3^(m'+3) * u2) (mod 3^(m'+5))!
    have h3diff :
        ((3 * y_pert.val + 1 : ℕ) : ZMod (3 ^ (m' + 5))) -
        ((3 * y_star.val + 1 : ℕ) : ZMod (3 ^ (m' + 5))) =
        (4 : ZMod (3 ^ (m' + 5))) ^ k_star.val * ((3 ^ (m' + 3) * u2 : ℕ) : ZMod (3 ^ (m' + 5))) := by
      rw [← hk_pert_4, ← hk_star_4, h4_pert_split]
      have hu2Z : (4 : ZMod (3 ^ (m' + 5))) ^ (3 ^ (m' + 2)) =
          1 + ((3 ^ (m' + 3) * u2 : ℕ) : ZMod (3 ^ (m' + 5))) := by
        have h := congrArg (fun n : ℕ => (n : ZMod (3 ^ (m' + 5)))) hu2
        push_cast at h ⊢; exact h
      rw [hu2Z]; ring
    -- Divide the congruence mod 3^(m'+5) by 3 to get an exact equation in ZMod (3^(m'+4))!
    have hdiff_m4 : (y_pert - y_star : ZMod (3 ^ (m' + 4))) =
        (4 : ZMod (3 ^ (m' + 4))) ^ k_star.val * ((3 ^ (m' + 2) * u2 : ℕ) : ZMod (3 ^ (m' + 4))) := by
      -- Prove 3 * (y_pert.val) ≡ 3 * (y_star.val + 4^k_star * 3^(m'+2) * u2) (mod 3^(m'+5)) in ℕ, then cancel 3!
      have hcast_eq :
          ((3 * y_pert.val : ℕ) : ZMod (3 ^ (m' + 5))) =
          ((3 * (y_star.val + 4 ^ k_star.val * (3 ^ (m' + 2) * u2)) : ℕ) : ZMod (3 ^ (m' + 5))) := by
        have h1 : ((3 * y_pert.val : ℕ) : ZMod (3 ^ (m' + 5))) - ((3 * y_star.val : ℕ) : ZMod (3 ^ (m' + 5))) =
            (4 : ZMod (3 ^ (m' + 5))) ^ k_star.val * ((3 ^ (m' + 3) * u2 : ℕ) : ZMod (3 ^ (m' + 5))) := by
          have hstep : ((3 * y_pert.val + 1 : ℕ) : ZMod (3 ^ (m' + 5))) -
              ((3 * y_star.val + 1 : ℕ) : ZMod (3 ^ (m' + 5))) =
              ((3 * y_pert.val : ℕ) : ZMod (3 ^ (m' + 5))) - ((3 * y_star.val : ℕ) : ZMod (3 ^ (m' + 5))) := by
            push_cast; ring
          rw [← hstep]; exact h3diff
        have h2 : ((3 * (y_star.val + 4 ^ k_star.val * (3 ^ (m' + 2) * u2)) : ℕ) : ZMod (3 ^ (m' + 5))) =
            ((3 * y_star.val : ℕ) : ZMod (3 ^ (m' + 5))) +
              (4 : ZMod (3 ^ (m' + 5))) ^ k_star.val * ((3 ^ (m' + 3) * u2 : ℕ) : ZMod (3 ^ (m' + 5))) := by
          have hpow : 3 * (3 ^ (m' + 2) * u2) = 3 ^ (m' + 3) * u2 := by rw [pow_succ' 3 (m' + 2)]; ring
          push_cast; rw [pow_succ' (3 : ZMod (3 ^ (m' + 5))) (m' + 2)]; ring
        rw [h2]; linear_combination h1
      have hv := congrArg ZMod.val hcast_eq
      rw [ZMod.val_natCast, ZMod.val_natCast, pow_succ' 3 (m' + 4),
        Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hv
      have hmod_cancel : y_pert.val % 3 ^ (m' + 4) =
          (y_star.val + 4 ^ k_star.val * (3 ^ (m' + 2) * u2)) % 3 ^ (m' + 4) := by omega
      have hz_m4 : (y_pert : ZMod (3 ^ (m' + 4))) =
          ((y_star.val + 4 ^ k_star.val * (3 ^ (m' + 2) * u2) : ℕ) : ZMod (3 ^ (m' + 4))) := by
        apply ZMod.val_injective
        rw [ZMod.val_natCast, ← hmod_cancel, Nat.mod_eq_of_lt y_pert.val_lt]
      rw [hz_m4]; push_cast; rw [ZMod.natCast_zmod_val]; ring
    -- Show 4^{k_star} = 4^{t_star} in ZMod (3^(m'+4))!
    have h4k_eq_4t : (4 : ZMod (3 ^ (m' + 4))) ^ k_star.val = (4 : ZMod (3 ^ (m' + 4))) ^ t_star.val := by
      rw [ht_star]
      have h3y_eq : (4 : ZMod (3 ^ (m' + 4))) ^ k_star.val = 3 * y_star + 1 := by
        have h3dvd : 3 ^ (m' + 4) ∣ 3 ^ (m' + 5) := by rw [pow_succ]; exact dvd_mul_right _ 3
        have hmod : (4 ^ k_star.val) % 3 ^ (m' + 4) = (3 * y_star.val + 1) % 3 ^ (m' + 4) := by
          have hv := congrArg ZMod.val hk_star_4
          have hc : (4 : ZMod (3 ^ (m' + 5))) ^ k_star.val = ((4 ^ k_star.val : ℕ) : ZMod (3 ^ (m' + 5))) := by
            push_cast; rfl
          rw [hc, ZMod.val_natCast, ZMod.val_natCast] at hv
          have h1 := congrArg (· % 3 ^ (m' + 4)) hv
          rw [Nat.mod_mod_of_dvd _ h3dvd, Nat.mod_mod_of_dvd _ h3dvd] at h1; exact h1
        have hc1 : (4 : ZMod (3 ^ (m' + 4))) ^ k_star.val = ((4 ^ k_star.val : ℕ) : ZMod (3 ^ (m' + 4))) := by
          push_cast; rfl
        have hc2 : 3 * y_star + 1 = ((3 * y_star.val + 1 : ℕ) : ZMod (3 ^ (m' + 4))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hc1, hc2]; apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]; exact hmod
      rw [h3y_eq]; linear_combination -hfix
    -- Show (4^(3^(m'+1)))^(2^v_min) = 1 + 2^v_min * 3^(m'+2) * u2 in ZMod (3^(m'+4))!
    have hbin : (4 : ZMod (3 ^ (m' + 4))) ^ (2 ^ v_min * 3 ^ (m' + 1)) =
        1 + (2 : ZMod (3 ^ (m' + 4))) ^ v_min * ((3 ^ (m' + 2) * u2 : ℕ) : ZMod (3 ^ (m' + 4))) := by
      have hsq_zero : ((3 ^ (m' + 2) * u1 : ℕ) : ZMod (3 ^ (m' + 4))) ^ 2 = 0 := by
        have hdvd : 3 ^ (m' + 4) ∣ (3 ^ (m' + 2) * u1) ^ 2 := by
          rw [mul_pow, ← pow_mul]
          have hle : m' + 4 ≤ (m' + 2) * 2 := by omega
          exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hle) _
        have hc : ((3 ^ (m' + 2) * u1 : ℕ) : ZMod (3 ^ (m' + 4))) ^ 2 =
            (((3 ^ (m' + 2) * u1) ^ 2 : ℕ) : ZMod (3 ^ (m' + 4))) := by push_cast; rfl
        rw [hc, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd]
      have hpow_nilp : ∀ (n : ℕ) (x : ZMod (3 ^ (m' + 4))), x ^ 2 = 0 →
          (1 + x) ^ n = 1 + (n : ZMod (3 ^ (m' + 4))) * x := by
        intro n x hx
        induction n with
        | zero => simp
        | succ n ihn =>
            rw [pow_succ (1 + x) n, ihn]; push_cast
            calc (1 + (n : ZMod (3 ^ (m' + 4))) * x) * (1 + x)
                = 1 + ((n : ZMod (3 ^ (m' + 4))) + 1) * x + (n : ZMod (3 ^ (m' + 4))) * x ^ 2 := by ring
              _ = 1 + ((n : ZMod (3 ^ (m' + 4))) + 1) * x := by rw [hx, mul_zero, add_zero]
      have hu1Z : (4 : ZMod (3 ^ (m' + 4))) ^ (3 ^ (m' + 1)) =
          1 + ((3 ^ (m' + 2) * u1 : ℕ) : ZMod (3 ^ (m' + 4))) := by
        have h := congrArg (fun n : ℕ => (n : ZMod (3 ^ (m' + 4)))) hu1
        push_cast at h ⊢; exact h
      rw [mul_comm (2 ^ v_min), pow_mul, hu1Z, hpow_nilp (2 ^ v_min) _ hsq_zero]
      -- Replace u1 with u2 using u1 % 9 = u2 % 9 = 7 ⇒ 3^(m'+2) * u1 ≡ 3^(m'+2) * u2 (mod 3^(m'+4))!
      have hu12 : ((3 ^ (m' + 2) * u1 : ℕ) : ZMod (3 ^ (m' + 4))) =
          ((3 ^ (m' + 2) * u2 : ℕ) : ZMod (3 ^ (m' + 4))) := by
        apply ZMod.val_injective
        have h9 : 3 ^ (m' + 4) = 3 ^ (m' + 2) * 9 := by
          rw [show m' + 4 = (m' + 2) + 2 by omega, pow_add]; norm_num
        rw [ZMod.val_natCast, ZMod.val_natCast, h9, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
          hu1_mod9, hu2_mod9]
      rw [hu12]; push_cast; rfl
    -- Combine ht_pert, ht_star, hdiff_m4, h4k_eq_4t, and hbin!
    rw [ht_pert, hbin, ← h4k_eq_4t]
    have hdiff_mul : (2 : ZMod (3 ^ (m' + 4))) ^ v_min * y_pert -
        (2 : ZMod (3 ^ (m' + 4))) ^ v_min * y_star =
        (2 : ZMod (3 ^ (m' + 4))) ^ v_min * (y_pert - y_star) := by ring
    have hsum : (2 : ZMod (3 ^ (m' + 4))) ^ v_min * y_pert =
        (4 : ZMod (3 ^ (m' + 4))) ^ t_star.val +
          (2 : ZMod (3 ^ (m' + 4))) ^ v_min * (y_pert - y_star) := by
      rw [ht_star]; ring
    rw [hsum, hdiff_m4, h4k_eq_4t]; ring
  -- Step 4: Cancel 4^(t_star + 2^v_min * 3^(m'+1)) = 4^(t_pert) via injectivity of fourPowMod (m'+3)!
  have h4_ord_m3 : (4 : ZMod (3 ^ (m' + 4))) ^ (3 ^ (m' + 3)) = 1 := by
    have h2 := two_pow_three_pow_eq_neg_one (m' + 3)
    calc (4 : ZMod (3 ^ (m' + 4))) ^ (3 ^ (m' + 3))
        = ((2 : ZMod (3 ^ (m' + 4))) ^ 2) ^ (3 ^ (m' + 3)) := by norm_num
      _ = ((2 : ZMod (3 ^ (m' + 4))) ^ (3 ^ (m' + 3))) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (-1) ^ 2 := by rw [h2]
      _ = 1 := by norm_num
  have h4_eq_fourPowMod :
      fourPowMod (m' + 3) t_pert =
      fourPowMod (m' + 3) (t_star + ((2 ^ v_min * 3 ^ (m' + 1) : ℕ) : ZMod (3 ^ (m' + 3)))) := by
    unfold fourPowMod
    rw [h4_target, ← pow_add (4 : ZMod (3 ^ (m' + 4)))]
    have hval_add : (t_star + ((2 ^ v_min * 3 ^ (m' + 1) : ℕ) : ZMod (3 ^ (m' + 3)))).val =
        (t_star.val + 2 ^ v_min * 3 ^ (m' + 1)) % 3 ^ (m' + 3) := by
      have hc : t_star + ((2 ^ v_min * 3 ^ (m' + 1) : ℕ) : ZMod (3 ^ (m' + 3))) =
          ((t_star.val + 2 ^ v_min * 3 ^ (m' + 1) : ℕ) : ZMod (3 ^ (m' + 3))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast]
    rw [hval_add]
    set n := t_star.val + 2 ^ v_min * 3 ^ (m' + 1)
    have hdiv := Nat.div_add_mod n (3 ^ (m' + 3))
    conv_lhs => rw [← hdiv]
    rw [pow_add (4 : ZMod (3 ^ (m' + 4))), pow_mul (4 : ZMod (3 ^ (m' + 4))),
      h4_ord_m3, one_pow, one_mul]
  -- Extract equality in ZMod (3^(m'+3)) using fourPowMod_bijective_div3 (m' + 3)!
  have hEq : t_pert = t_star + ((2 ^ v_min * 3 ^ (m' + 1) : ℕ) : ZMod (3 ^ (m' + 3))) := by
    apply (fourPowMod_bijective_div3 (m' + 3)).1
    dsimp only
    rw [h4_eq_fourPowMod]
  linear_combination hEq

/-- Explicit zero-mean pure `T_4`-cosine mode on `ZMod (3^m)`: `x ↦ cos(2π · (eT4^{-1} x) / 3^m)`. -/
noncomputable def tFourCosMode (m : ℕ) (x : ZMod (3 ^ m)) : ℝ :=
  Real.cos (2 * Real.pi *
    (((Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle m).2.1).symm x).val : ℝ) /
    ((3 ^ m : ℕ) : ℝ))

/-- **BARRIER #8 — ALL-`p`, ALL-`m ≥ 2` ZERO-MEAN PURE `T_4`-COSINE AMPLIFICATION (`[IZ1A]`)**:
For EVERY `p ∈ (0, 1)` and EVERY `m ≥ 2`, the explicit zero-mean pure `T_4`-cosine mode `tFourCosMode m`:
1. Has **EXACT ZERO MEAN**: `∑ x : ZMod (3^m), tFourCosMode m x = 0`,
2. Has **EXACT `L^2` NORM**: `3^m ∑ x, (tFourCosMode m x)^2 = 3^(2 m) / 2 > 0`,
3. Has **EXACT `1`-STEP `L^2` AMPLIFICATION**:
   `3^(m+1) ∑ x, (markovOpP p m (tFourCosMode m) x)^2 = tFourParsevalKernel p (2π / 3^m) · (3^m ∑ x, (tFourCosMode m x)^2)`,
4. Satisfies **`Tendsto (fun m => tFourParsevalKernel p (2π / 3^m)) atTop (𝓝 (3 (1 + (1 - p)^2) / (2 - p)^2))`**
   with limit **`> 3 / 2 > 1`** for EVERY `p ∈ (0, 1)` (and **`= 5 / 3`** at critical `p = 1/2`!),
5. At **CRITICAL COLLATZ `p = 1/2`**, for **EVERY `m ≥ 2`**:
   **`tFourParsevalKernel (1 / 2) (2π / 3^m) > 25 / 19 > 1`** (so even restricting to zero-mean functions
   `∑ f = 0`, `markovOpP (1/2) m` amplifies in `L^2` by `> 25/19 → 5/3`!)! -/
theorem zero_mean_tFour_cosine_amplification_barrier_eight {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ m : ℕ, 2 ≤ m →
      (∑ x : ZMod (3 ^ m), tFourCosMode m x = 0) ∧
      (((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), (tFourCosMode m x) ^ 2 = ((3 ^ (2 * m) : ℕ) : ℝ) / 2) ∧
      (((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (markovOpP p m (tFourCosMode m) x) ^ 2 =
        tFourParsevalKernel p (2 * Real.pi / ((3 ^ m : ℕ) : ℝ)) *
          (((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), (tFourCosMode m x) ^ 2))) ∧
    (Tendsto (fun m : ℕ => tFourParsevalKernel p (2 * Real.pi / ((3 ^ m : ℕ) : ℝ))) atTop
      (𝓝 (3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2)) ∧
      3 / 2 < 3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2) ∧
    (∀ m : ℕ, 2 ≤ m → (25 / 19 : ℝ) < tFourParsevalKernel (1 / 2) (2 * Real.pi / ((3 ^ m : ℕ) : ℝ))) := by
  have hall_m : ∀ m : ℕ, 2 ≤ m →
      (∑ x : ZMod (3 ^ m), tFourCosMode m x = 0) ∧
      (((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), (tFourCosMode m x) ^ 2 = ((3 ^ (2 * m) : ℕ) : ℝ) / 2) ∧
      (((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (markovOpP p m (tFourCosMode m) x) ^ 2 =
        tFourParsevalKernel p (2 * Real.pi / ((3 ^ m : ℕ) : ℝ)) *
          (((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), (tFourCosMode m x) ^ 2)) := by
    intro m hm
    let eT4 := Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle m).2.1
    have h3m_ge9 : 9 ≤ 3 ^ m := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) hm)
    have ht4_cos : ∀ a : ZMod (3 ^ m),
        tFourVec m (tFourCosMode m) a = Real.cos (2 * Real.pi * (a.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) := by
      intro a; unfold tFourVec tFourCosMode
      change Real.cos (2 * Real.pi * ((eT4.symm (eT4 a)).val : ℝ) / ((3 ^ m : ℕ) : ℝ)) = _
      rw [eT4.symm_apply_apply]
    -- Complex cosine formula: (cos (2π a / 3^m) : ℂ) = (e3 m a + e3 m (-a)) / 2!
    have hcos_e3 : ∀ a : ZMod (3 ^ m),
        ((tFourVec m (tFourCosMode m) a : ℝ) : ℂ) = (e3 m a + e3 m (-a)) / 2 := by
      intro a; rw [ht4_cos a]
      have h1 : e3 m a = ((Real.cos (2 * Real.pi * (a.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) : ℝ) : ℂ) +
          ((Real.sin (2 * Real.pi * (a.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
        rw [e3_eq_exp_ofReal, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have h2 : e3 m (-a) = starRingEnd ℂ (e3 m a) := (e3_conj m a).symm
      rw [h2, h1, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring
    -- Exact DFT of tFourVec m (tFourCosMode m): (3^m / 2) at η = ±1, 0 everywhere else!
    have h1_ne_neg1 : (1 : ZMod (3 ^ m)) ≠ -1 := by
      intro h
      have h2 : (2 : ZMod (3 ^ m)) = 0 := by linear_combination h
      have hdvd : 3 ^ m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (3 ^ m)).mp h2
      have hle := Nat.le_of_dvd (by decide) hdvd; omega
    have h1_ne_0 : (1 : ZMod (3 ^ m)) ≠ 0 := by
      intro h; have hdvd := (ZMod.natCast_eq_zero_iff 1 (3 ^ m)).mp (by simpa using h)
      have hle := Nat.le_of_dvd (by decide) hdvd; omega
    have hneg1_ne_0 : (-1 : ZMod (3 ^ m)) ≠ 0 := by intro h; exact h1_ne_0 (neg_eq_zero.mp h)
    have hdft_exact : ∀ η : ZMod (3 ^ m),
        dft3 m (fun a => (tFourVec m (tFourCosMode m) a : ℂ)) η =
          if η = 1 ∨ η = -1 then ((3 ^ m : ℕ) : ℂ) / 2 else 0 := by
      intro η
      unfold dft3
      simp_rw [hcos_e3]
      have hsplit : ∑ a : ZMod (3 ^ m), (e3 m a + e3 m (-a)) / 2 * e3 m (η * a) =
          (1 / 2 : ℂ) * (∑ a : ZMod (3 ^ m), e3 m ((η + 1) * a) +
                         ∑ a : ZMod (3 ^ m), e3 m ((η - 1) * a)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h1 : e3 m a * e3 m (η * a) = e3 m ((η + 1) * a) := by rw [← e3_add]; congr 1; ring
        have h2 : e3 m (-a) * e3 m (η * a) = e3 m ((η - 1) * a) := by rw [← e3_add]; congr 1; ring
        rw [← h1, ← h2]; ring
      rw [hsplit]
      have hsum_e3 : ∀ c : ZMod (3 ^ m), ∑ a : ZMod (3 ^ m), e3 m (c * a) =
          if c = 0 then ((3 ^ m : ℕ) : ℂ) else 0 := by
        intro c
        by_cases hc : c = 0
        · subst hc; simp only [zero_mul, e3_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
            nsmul_eq_mul, mul_one, ↓reduceIte]
        · simp only [hc, ↓reduceIte]
          have h := sum_e3_mul_eq_zero m c hc
          simpa only [mul_comm] using h
      rw [hsum_e3 (η + 1), hsum_e3 (η - 1)]
      by_cases h1 : η = 1
      · subst h1
        have hne2 : (1 + 1 : ZMod (3 ^ m)) ≠ 0 := by intro h; exact h1_ne_neg1 (eq_neg_of_add_eq_zero_left h)
        simp only [hne2, sub_self, ↓reduceIte, zero_add, true_or]; ring
      · by_cases h2 : η = -1
        · subst h2
          have hne2 : (-1 - 1 : ZMod (3 ^ m)) ≠ 0 := by
            intro h; exact h1_ne_neg1 (by linear_combination -h)
          simp only [neg_add_cancel, hne2, ↓reduceIte, add_zero, or_true]; ring
        · have ha : η + 1 ≠ 0 := fun h => h2 (eq_neg_of_add_eq_zero_left h)
          have hb : η - 1 ≠ 0 := sub_ne_zero.mpr h1
          simp only [ha, hb, h1, h2, or_self, ↓reduceIte, add_zero, mul_zero]
    -- 1. Zero mean = dft3 at η = 0!
    have hmean0 : ∑ x : ZMod (3 ^ m), tFourCosMode m x = 0 := by
      have hbij : ∑ x : ZMod (3 ^ m), tFourCosMode m x = ∑ a : ZMod (3 ^ m), tFourVec m (tFourCosMode m) a :=
        (Fintype.sum_equiv eT4 _ _ fun _ => rfl).symm
      rw [hbij]
      have hC : ((∑ a : ZMod (3 ^ m), tFourVec m (tFourCosMode m) a : ℝ) : ℂ) = 0 := by
        have h0 := hdft_exact 0
        unfold dft3 at h0
        simp only [zero_mul, e3_zero, mul_one, ← Complex.ofReal_sum] at h0
        have hne : ¬ ((0 : ZMod (3 ^ m)) = 1 ∨ (0 : ZMod (3 ^ m)) = -1) := by
          rintro (h | h); exact h1_ne_0 h.symm; exact hneg1_ne_0 h.symm
        simp only [hne, ↓reduceIte] at h0; exact h0
      exact_mod_cast hC
    -- 2. Exact L^2 norm via Parseval!
    have hsum_norm_sq : ∀ (g : ZMod (3 ^ m) → ℝ),
        ∑ η : ZMod (3 ^ m), ‖dft3 m (fun a => (tFourVec m (tFourCosMode m) a : ℂ)) η‖ ^ 2 * g η =
          (((3 ^ (2 * m) : ℕ) : ℝ) / 4) * (g 1 + g (-1)) := by
      intro g
      let S2 : Finset (ZMod (3 ^ m)) := {1, -1}
      have hsub : ∑ η : ZMod (3 ^ m), ‖dft3 m (fun a => (tFourVec m (tFourCosMode m) a : ℂ)) η‖ ^ 2 * g η =
          ∑ η ∈ S2, ‖dft3 m (fun a => (tFourVec m (tFourCosMode m) a : ℂ)) η‖ ^ 2 * g η := by
        refine (Finset.sum_subset (Finset.subset_univ S2) fun η _ hη => ?_).symm
        simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at hη
        rw [hdft_exact η]
        simp only [hη.1, hη.2, or_self, ↓reduceIte, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
      rw [hsub]
      dsimp only [S2]
      rw [Finset.sum_pair h1_ne_neg1, hdft_exact 1, hdft_exact (-1)]
      simp only [true_or, or_true, ↓reduceIte]
      have hnorm : ‖((3 ^ m : ℕ) : ℂ) / 2‖ ^ 2 = ((3 ^ (2 * m) : ℕ) : ℝ) / 4 := by
        rw [norm_div, Complex.norm_natCast, Complex.norm_ofNat, div_pow]
        rw [show (2 : ℝ) ^ 2 = 4 by norm_num, ← Nat.cast_pow, ← pow_mul, mul_comm m 2]
      rw [hnorm]; ring
    have hl2_eq : ((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), (tFourCosMode m x) ^ 2 =
        ((3 ^ (2 * m) : ℕ) : ℝ) / 2 := by
      have hbij : ∑ x : ZMod (3 ^ m), (tFourCosMode m x) ^ 2 =
          ∑ a : ZMod (3 ^ m), (tFourVec m (tFourCosMode m) a) ^ 2 :=
        (Fintype.sum_equiv eT4 _ _ fun _ => rfl).symm
      rw [hbij, ← parseval_dft3_real]
      have h1 := hsum_norm_sq (fun _ => 1)
      simp only [mul_one] at h1; rw [h1]; ring
    -- 3. Exact 1-step amplification via markovOpP_l2_eq_tFour_parseval!
    have hstep_eq : ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (markovOpP p m (tFourCosMode m) x) ^ 2 =
        tFourParsevalKernel p (2 * Real.pi / ((3 ^ m : ℕ) : ℝ)) *
          (((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), (tFourCosMode m x) ^ 2) := by
      rw [markovOpP_l2_eq_tFour_parseval hp0 hp1 m (tFourCosMode m), hsum_norm_sq, hl2_eq]
      have hval1 : (1 : ZMod (3 ^ m)).val = 1 := by
        rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hvalm1 : (-1 : ZMod (3 ^ m)).val = 3 ^ m - 1 := by
        have hlt : 3 ^ m - 1 < 3 ^ m := by omega
        have hc : ((3 ^ m - 1 : ℕ) : ZMod (3 ^ m)) = -1 := by
          have h1 : ((3 ^ m - 1 : ℕ) : ZMod (3 ^ m)) + 1 = 0 := by
            have ha : (3 ^ m - 1) + 1 = 3 ^ m := by omega
            have h' : ((3 ^ m - 1 : ℕ) : ZMod (3 ^ m)) + (1 : ZMod (3 ^ m)) =
                (((3 ^ m - 1) + 1 : ℕ) : ZMod (3 ^ m)) := by push_cast; rfl
            rw [h', ha, ZMod.natCast_self]
          exact eq_neg_of_add_eq_zero_left h1
        rw [← hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hK_symm :
          tFourParsevalKernel p (2 * Real.pi * ((-1 : ZMod (3 ^ m)).val : ℝ) / ((3 ^ m : ℕ) : ℝ)) =
          tFourParsevalKernel p (2 * Real.pi / ((3 ^ m : ℕ) : ℝ)) := by
        rw [hvalm1, Nat.cast_sub (by omega : 1 ≤ 3 ^ m), Nat.cast_one]
        have h3pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := by positivity
        have harg : 2 * Real.pi * (((3 ^ m : ℕ) : ℝ) - 1) / ((3 ^ m : ℕ) : ℝ) =
            2 * Real.pi - 2 * Real.pi / ((3 ^ m : ℕ) : ℝ) := by
          field_simp [h3pos.ne']
        unfold tFourParsevalKernel
        rw [harg, Real.cos_two_pi_sub]
      rw [hval1, Nat.cast_one, mul_one, hK_symm]; ring
    exact ⟨hmean0, hl2_eq, hstep_eq⟩
  -- 4. Limit as m → ∞ and strict > 3/2 > 1 for ALL p ∈ (0, 1)!
  have hr0 : 0 < 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  have h2p : 0 < 2 - p := by linarith
  have hK0_eq : tFourParsevalKernel p 0 = 3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2 := by
    unfold tFourParsevalKernel
    rw [Real.cos_zero]
    have hden : 1 - 2 * (1 - p) ^ 2 * 1 + (1 - p) ^ 4 = p ^ 2 * (2 - p) ^ 2 := by ring
    rw [hden]; field_simp [hp0.ne', h2p.ne']
  have htend_lim : Tendsto (fun m : ℕ => tFourParsevalKernel p (2 * Real.pi / ((3 ^ m : ℕ) : ℝ))) atTop
      (𝓝 (3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2)) := by
    rw [← hK0_eq]
    have ht_zero : Tendsto (fun m : ℕ => 2 * Real.pi / ((3 ^ m : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun m : ℕ => ((3 ^ m : ℕ) : ℝ)) atTop atTop := by
        have h := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
      exact tendsto_const_nhds.div_atTop h3
    have hcont : ContinuousAt (fun θ => tFourParsevalKernel p θ) 0 := by
      unfold tFourParsevalKernel
      have hden0 : 1 - 2 * (1 - p) ^ 2 * Real.cos 0 + (1 - p) ^ 4 ≠ 0 := by
        rw [Real.cos_zero]
        have : 1 - 2 * (1 - p) ^ 2 * 1 + (1 - p) ^ 4 = p ^ 2 * (2 - p) ^ 2 := by ring
        rw [this]; positivity
      exact continuousAt_const.div
        ((continuousAt_const.sub (continuousAt_const.mul Real.continuous_cos.continuousAt)).add continuousAt_const)
        hden0
    exact hcont.tendsto.comp ht_zero
  have hgt_32 : 3 / 2 < 3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos h2p)]
    have hdiff : 2 * (3 * (1 + (1 - p) ^ 2)) - 3 * (2 - p) ^ 2 = 3 * p ^ 2 := by ring
    nlinarith [sq_pos_of_pos hp0]
  -- 5. Explicit > 25/19 bound at critical p = 1/2 for EVERY m ≥ 2!
  have hcrit : ∀ m : ℕ, 2 ≤ m →
      (25 / 19 : ℝ) < tFourParsevalKernel (1 / 2) (2 * Real.pi / ((3 ^ m : ℕ) : ℝ)) := by
    intro m hm
    have h3m_ge9 : (9 : ℝ) ≤ ((3 ^ m : ℕ) : ℝ) := by
      exact_mod_cast le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) hm)
    have harg_pos : 0 < 2 * Real.pi / ((3 ^ m : ℕ) : ℝ) := div_pos (by positivity) (by linarith)
    have harg_le : 2 * Real.pi / ((3 ^ m : ℕ) : ℝ) ≤ Real.pi / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (2 * Real.pi / ((3 ^ m : ℕ) : ℝ)) := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi harg_pos.le (by linarith [Real.pi_pos]) harg_le
    have hsqrt2 : (7 / 10 : ℝ) < Real.sqrt 2 / 2 := by
      have : (7 / 5 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hcos_gt : (7 / 10 : ℝ) < Real.cos (2 * Real.pi / ((3 ^ m : ℕ) : ℝ)) := lt_of_lt_of_le hsqrt2 hcos_ge
    have hcos_le1 : Real.cos (2 * Real.pi / ((3 ^ m : ℕ) : ℝ)) ≤ 1 := Real.cos_le_one _
    unfold tFourParsevalKernel
    have hden_pos : 0 < 1 - 2 * (1 - (1 / 2 : ℝ)) ^ 2 * Real.cos (2 * Real.pi / ((3 ^ m : ℕ) : ℝ)) +
        (1 - (1 / 2 : ℝ)) ^ 4 := by linarith
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    nlinarith
  exact ⟨hall_m, ⟨htend_lim, hgt_32⟩, hcrit⟩

-- ============================================================================
-- §4. MASTER CAPSTONE (PHASE 25 PILLAR 1 WAVE 6)
-- ============================================================================

/-- **PHASE 25 PILLAR 1 WAVE 6 MASTER CAPSTONE**:
1. **Exact `T_4`-Orbit Parseval Identity & Critical Wall-1 Equivalence (`[IY1A]`)**:
   - `∀ n : ℕ, shellL2 n = 10 / 21 + tFourExcess n` AND `shiftedShellL2P (1/2) (n + 1) = 10 / 21 + shiftedTFourExcess n`,
   - `(∃ C, ∀ n, shellL2 n ≤ C) ↔ (∃ C, ∀ n, tFourExcess n ≤ C)`!
2. **Universal Mersenne `a = 2^t - 1` (`∀ t ≥ 2`) & Non-Mersenne `a = 5, 9` Subcritical `SHIFT_a` Blowup (`[IY1B]` + `[IZ1B]`)**:
   - For EVERY `t ≥ 2` (`a = 2^t - 1`), AND for `a = 5` & `a = 9`, `SHIFT_a` blows up exponentially
     at strictly subcritical `p < 2 / (a + 1)` (`Λ(a, p) < 1`), with `Z_4^{(3)}(1/2) ≥ 1 + 27/8192`
     and explicit `p = 4997 / 10000` blowup — contrasted with `TRUE_a`'s ZERO affine collisions for ALL odd `a ≥ 3`!
3. **Exact All-`m ≥ 4`, All-`v_min` `3`-Adic `T_4`-Orbit Jacobian `2^{v_min}` & All-`p` Zero-Mean Pure `T_4`-Cosine Barrier #8 (`[IZ1A]`)**:
   - Exact `t' - t_* = 2^{v_min} · 3^(m-3)` in `ZMod (3^(m-1))` separating neutral `SHIFT` (`1`) from hyperbolic `TRUE` (`2`),
   - Zero-mean pure `T_4`-cosine mode amplifies by `tFourParsevalKernel p (2π / 3^m) → 3(1+(1-p)^2)/(2-p)^2 > 3/2 > 1`
     for ALL `p ∈ (0, 1)` (and `> 25 / 19 → 5 / 3` at critical `p = 1/2` for ALL `m ≥ 2`)! -/
theorem wall_one_tFour_parseval_mersenne_shift_blowup_and_jacobian_master :
    (∀ n : ℕ, shellL2 n = 10 / 21 + tFourExcess n) ∧
    ((∃ C : ℝ, ∀ n : ℕ, shellL2 n ≤ C) ↔ (∃ C : ℝ, ∀ n : ℕ, tFourExcess n ≤ C)) ∧
    (∀ t : ℕ, 2 ≤ t →
      let a : ℕ := 2 ^ t - 1
      ∃ p : ℝ, 0 < p ∧ p < 2 / ((a : ℝ) + 1) ∧ apCriticalityLambda a p < 1 ∧
        Tendsto (fun q : ℕ => shiftedSyrL2AP a p (4 * q)) atTop atTop) ∧
    (∃ p : ℝ, 0 < p ∧ p < 1 / 3 ∧ apCriticalityLambda 5 p < 1 ∧
      Tendsto (fun q : ℕ => shiftedSyrL2AP 5 p (4 * q)) atTop atTop) ∧
    (∃ p : ℝ, 0 < p ∧ p < 1 / 5 ∧ apCriticalityLambda 9 p < 1 ∧
      Tendsto (fun q : ℕ => shiftedSyrL2AP 9 p (5 * q)) atTop atTop) ∧
    (∀ v_min m : ℕ, 4 ≤ m → ∀ (k_star : ZMod (3 ^ m)) (t_star t_pert : ZMod (3 ^ (m - 1))),
      let y_star := tFourIter m k_star.val 0
      let y_pert := tFourIter m (k_star + ((3 ^ (m - 2) : ℕ) : ZMod (3 ^ m))).val 0
      ((2 : ZMod (3 ^ m)) ^ v_min - 3) * y_star = 1 →
      (4 : ZMod (3 ^ m)) ^ t_star.val = (2 : ZMod (3 ^ m)) ^ v_min * y_star →
      (4 : ZMod (3 ^ m)) ^ t_pert.val = (2 : ZMod (3 ^ m)) ^ v_min * y_pert →
      t_pert - t_star = ((2 ^ v_min * 3 ^ (m - 3) : ℕ) : ZMod (3 ^ (m - 1)))) ∧
    (∀ m : ℕ, 2 ≤ m →
      (∑ x : ZMod (3 ^ m), tFourCosMode m x = 0) ∧
      (25 / 19 : ℝ) < tFourParsevalKernel (1 / 2) (2 * Real.pi / ((3 ^ m : ℕ) : ℝ)) ∧
      ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (markovOpP (1 / 2) m (tFourCosMode m) x) ^ 2 =
        tFourParsevalKernel (1 / 2) (2 * Real.pi / ((3 ^ m : ℕ) : ℝ)) *
          (((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), (tFourCosMode m x) ^ 2)) := by
  have hb8 := zero_mean_tFour_cosine_amplification_barrier_eight
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨shellL2_eq_ten_twentyfirsts_add_tFourExcess_and_wall_one_iff.1,
    shellL2_eq_ten_twentyfirsts_add_tFourExcess_and_wall_one_iff.2.2.2,
    fun t ht => (universal_mersenne_shift_a_subcritical_l2_blowup.1 t ht).2,
    non_mersenne_five_and_nine_shift_a_subcritical_l2_blowup_and_true_contrast.1,
    non_mersenne_five_and_nine_shift_a_subcritical_l2_blowup_and_true_contrast.2.1,
    tFour_orbit_jacobian_exact_all_vmin,
    fun m hm => ⟨(hb8.1 m hm).1, hb8.2.2 m hm, (hb8.1 m hm).2.2⟩⟩

end WallOneTFourParsevalEquivalenceUniversalMersenneShiftBlowupAndJacobian
end
