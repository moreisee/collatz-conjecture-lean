module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.TwoAdic
public import Collatz.BernsteinTwoAdic
public import Collatz.IntegerCollatzAnd3nPlusD
public import Collatz.PadicConjugacyNonDifferentiability
public import Collatz.TwoAdicMahlerAndVanDerPut
public import Collatz.TwoAdicBitFlipInvolutionAndLocalization
public import Collatz.BitFlipLevelSetTowerThreeAdicPoleBarrierAndGeneralAEmptyTower
public import Collatz.DyadicRecoveryZ2CycleChasmNowhereDiffAndSharpSAdelicBarrier
public import Collatz.ThreeAdicDensityPhiOscillationAllOddMahlerVanDerPutAndLevelSetExpGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Topology.MetricSpace.PiNat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 3 Batch 8: Exact All-Odd `(a, b)` All-`k ≥ 2` Mahler Spectrum of `Φ_{a,b}`, `[IZ3A]`++ Universal `3`-Step Closed-Form Law & Sharp `4`-Direction Quantitative Jump `≥ ‖a - 1‖_2 / 4`, Additive & Hölder `(log n)^β` `S`-Finite Adelic Sub-Logarithmic Barriers, and Negative Level-Set Tower `S_d^-` Exponential Sandwich

This pure-theory module establishes four unconditional Phase 25 Pillar 3 breakthroughs:

1. **§1 Exact All-Odd `(a, b)` All-`k ≥ 2` Mahler Non-`C^1` Spectrum of `Φ_{a,b}` (`[IY3B]`++)**:
   - Defines `phiDefect a b ha hb x := (b : ℤ_[2]) * affPhi a b ha hb x + x` and exact odd-step counter
     `affPadicOddCount a b ha hb x r`.
   - Proves exact `r`-step `Φ_{a,b}` difference cocycle `affPhi_add_two_pow_cocycle` and `phiDefect`
     valuations (`2^v ∣ g x`, `g(2w) = 2 g(w)`, `g(2w + 1) ≡ 2^v (mod 2^{v+1})`).
   - Proves **`affPhi_mahlerCoeff_two_pow_exact_all_odd`**: via diagonal-vanishing symmetric `R_h^2 g(0)`
     and the unique surviving `j = 2^{k-2}` term in `2 R_h D_h g(0)` (`D_h^2 g(0) = 0` identically!),
     for EVERY odd `a ≠ 1`, EVERY odd `b : ℤ` (`a - 1 = 2^v * u`, `v ≥ 1, Odd u`), and EVERY `k ≥ 2`:
     **`‖mahlerCoeff (affPhi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1 + v)`** AND
     **`(2 : ℝ) ^ k * ‖mahlerCoeff (affPhi a b ha hb) (2 ^ k)‖ = ‖((a - 1 : ℤ) : ℤ_[2])‖ / 2 > 0`**!
2. **§2 `[IZ3A]`++ Universal All-Odd `(a, b)` `3`-Step Closed-Form Law, Quantitative `4`-Direction Jump `≥ ‖a - 1‖_2 / 4`, & Minimality of `{-1, 3, 5}`**:
   - `phiDefect_three_step_exact_mod`: for EVERY odd `a, b : ℤ` (`a - 1 = 2^v * u`) and EVERY `x : ℤ_[2]`,
     `(2 : ℤ_[2]) ^ (v + 3) ∣ (b * Φ_{a,b}(x) + x + (a - 1) * ∑_{j < 3, T^j x odd} 2^j * T^j x)`!
   - `affPhi_four_direction_quantitative_jump_all_odd`: for EVERY odd `a ≠ 1`, EVERY odd `b : ℤ`,
     EVERY `x : ℤ_[2]`, and EVERY scale `r : ℕ`, there exists `c ∈ {-1, 3, 5}` such that
     **`‖D_{r, c}(Φ_{a,b}, x) - D_{r, 1}(Φ_{a,b}, x)‖ ≥ ‖((a - 1 : ℤ) : ℤ_[2])‖ / 4`**!
   - `collatz_Phi_three_directions_sharp_minimality`: proves EVERY 2-subset of `{-1, 3, 5}` ties mod `8`
     at an explicit residue `u ∈ {0..7}` for Collatz `(a = 3, b = 1)`, certifying sharpness of 3 test directions.
3. **§3 Additive `S`-Finite Adelic Logarithmic Potential & Hölder-Weighted `(log n)^β` Sub-Power Obstructions Up to Sharp `(1 - ε) log_2 n` Horizon**:
   - `no_singular_S_adelic_additive_log_lyapunov_sharp_sublog_horizon`: for ANY finite prime family
     `P : ι → ℕ`, ANY `g : (∀ i, ℤ_[P i]) → ℝ` continuous ONLY at `fun _ => (-1)` (NO positivity, NO Lipschitz!),
     ANY `p < q`, ANY `H` with `2 ^ (q * H n) ≤ n ^ p`, arbitrarily large `n` obey
     **`Real.log n + g(n) < Real.log (T^j n) + g(T^j n)`** for ALL `1 ≤ j ≤ H n`!
   - `no_holder_S_adelic_log_pow_lyapunov_sharp_sublog_horizon`: for ANY `θ`-Hölder (`θ > 0`) `S`-adelic
     weight `W` at `(-1, ..., -1)` (`W(-1) > 0`), ANY `β > 0` (`(log n)^β` for ALL `β > 0`, incl. `log n`,
     `√(log n)`, `(log n)^{0.001}`!), ANY `p < q`, ANY `H` with `2 ^ (q * H n) ≤ n ^ p`, arbitrarily large
     `n` obey **`W(n) * (Real.log n) ^ β < W(T^j n) * (Real.log (T^j n)) ^ β`** for ALL `1 ≤ j ≤ H n`!
4. **§4 Unconditional Negative Level-Set Tower `S_d^-` Exponential Growth Sandwich (`2 ^ (d / 6) ≤ |S_d^-| ≤ 2 ^ d`)**:
   - Computable collision-free negative odd binary tree `negLevelTreeChild`, `negLevelTreeWord` rooted at `-1 ∈ S_0^-`.
   - `bitFlipLevelSet_neg_two_sided_exponential_sandwich`: unconditionally for ALL `d : ℕ`,
     **`2 ^ (d / 6) ≤ ((bitFlipLevelSet d).filter (· < 0)).card ≤ 2 ^ d`**, while `-5, -17 ∉ bitFlipLevelSet d`!
5. **§5 Master Capstone**: `all_odd_phi_mahler_four_dir_jump_log_S_adelic_and_neg_tower_master`.
-/

@[expose] public section

namespace AllOddPhiMahlerSpectrumFourDirJumpLogSAdelicBarriersAndNegTowerGrowth

open scoped BigOperators Classical
open Filter Topology
open TwoAdicMahlerAndVanDerPut
open TwoAdicBitFlipInvolutionAndLocalization
open BitFlipLevelSetTowerThreeAdicPoleBarrierAndGeneralAEmptyTower
open DyadicRecoveryZ2CycleChasmNowhereDiffAndSharpSAdelicBarrier
open ThreeAdicDensityPhiOscillationAllOddMahlerVanDerPutAndLevelSetExpGrowth

private instance instFactPrimeTwoP3B8 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-!
## §1. Exact All-Odd `(a, b)` All-`k ≥ 2` Mahler Non-`C^1` Spectrum of `Φ_{a,b}` (`[IY3B]`++)
-/

section AllOddPhiMahlerSpectrum

/-- Linear defect `g_{a,b}(x) := b * Φ_{a,b}(x) + x ∈ ℤ_[2]` (vanishes identically iff `a = 1`). -/
noncomputable def phiDefect (a b : ℤ) (ha : Odd a) (hb : Odd b) (x : ℤ_[2]) : ℤ_[2] :=
  (b : ℤ_[2]) * affPhi a b ha hb x + x

/-- Number of odd steps among the first `r` iterates of `affStep2 a b` starting at `x : ℤ_[2]`. -/
noncomputable def affPadicOddCount (a b : ℤ) (ha : Odd a) (hb : Odd b) (x : ℤ_[2]) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, if (2 : ℤ_[2]) ∣ ((affStep2 a b ha hb)^[j]) x then 0 else 1

private theorem isUnit_odd_intCast_b8 {c : ℤ} (hc : Odd c) : IsUnit (c : ℤ_[2]) :=
  isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hc)

private theorem norm_odd_intCast_b8 {c : ℤ} (hc : Odd c) : ‖(c : ℤ_[2])‖ = 1 :=
  (PadicInt.isUnit_iff (p := 2)).mp (isUnit_odd_intCast_b8 hc)

private theorem two_not_dvd_two_mul_add_one_b8 (x : ℤ_[2]) :
    ¬ (2 : ℤ_[2]) ∣ (2 * x + 1) := by
  intro h
  have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
    have heq : (1 : ℤ_[2]) = (2 * x + 1) - 2 * x := by ring
    rw [heq]; exact dvd_sub h (dvd_mul_right 2 x)
  have h2 := two_dvd_natCast_iff 1
  simp only [Nat.cast_one] at h2
  exact absurd (h2.mp h1) (by decide)

private theorem affStep2_two_mul_b8 {a b : ℤ} (ha : Odd a) (hb : Odd b) (w : ℤ_[2]) :
    affStep2 a b ha hb (2 * w) = w := by
  apply mul_left_cancel₀ two_ne_zero_padic
  exact affStep2_even ha hb (dvd_mul_right 2 w)

private theorem affStep2_two_mul_add_one_b8 {a b : ℤ} (ha : Odd a) (hb : Odd b) (w : ℤ_[2]) :
    affStep2 a b ha hb (2 * w + 1) = (a : ℤ_[2]) * w + (((a + b) / 2 : ℤ) : ℤ_[2]) := by
  have h2ab : 2 * ((a + b) / 2) = a + b := by
    rcases ha with ⟨ka, rfl⟩; rcases hb with ⟨kb, rfl⟩; omega
  apply mul_left_cancel₀ two_ne_zero_padic
  rw [affStep2_odd ha hb (two_not_dvd_two_mul_add_one_b8 w)]
  have h2abP : (2 : ℤ_[2]) * (((a + b) / 2 : ℤ) : ℤ_[2]) = (a : ℤ_[2]) + (b : ℤ_[2]) := by
    exact_mod_cast h2ab
  linear_combination -h2abP

private theorem affPhi_zero_b8 {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    affPhi a b ha hb 0 = 0 := by
  have hstep := affPhi_step_even ha hb (x := 0) (dvd_zero _)
  have hm0 : affStep2 a b ha hb 0 = 0 := by
    simpa using affStep2_two_mul_b8 ha hb 0
  rw [hm0] at hstep
  linear_combination -hstep

private theorem affPhi_two_mul_b8 {a b : ℤ} (ha : Odd a) (hb : Odd b) (w : ℤ_[2]) :
    affPhi a b ha hb (2 * w) = 2 * affPhi a b ha hb w := by
  rw [affPhi_step_even ha hb (dvd_mul_right 2 w), affStep2_two_mul_b8 ha hb w]

private theorem affPhi_two_mul_add_one_b8 {a b : ℤ} (ha : Odd a) (hb : Odd b) (w : ℤ_[2]) :
    affPhi a b ha hb (2 * w + 1) =
      1 + 2 * affPhi a b ha hb ((a : ℤ_[2]) * w + (((a + b) / 2 : ℤ) : ℤ_[2])) := by
  rw [affPhi_step_odd ha hb (two_not_dvd_two_mul_add_one_b8 w), affStep2_two_mul_add_one_b8 ha hb w]

private theorem phiDefect_zero_b8 {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    phiDefect a b ha hb 0 = 0 := by
  unfold phiDefect; rw [affPhi_zero_b8 ha hb]; ring

private theorem phiDefect_two_mul_b8 {a b : ℤ} (ha : Odd a) (hb : Odd b) (w : ℤ_[2]) :
    phiDefect a b ha hb (2 * w) = 2 * phiDefect a b ha hb w := by
  unfold phiDefect; rw [affPhi_two_mul_b8 ha hb w]; ring

private theorem phiDefect_two_pow_mul_b8 {a b : ℤ} (ha : Odd a) (hb : Odd b) (r : ℕ) (w : ℤ_[2]) :
    phiDefect a b ha hb ((2 : ℤ_[2]) ^ r * w) = (2 : ℤ_[2]) ^ r * phiDefect a b ha hb w := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, phiDefect_two_mul_b8 ha hb, ih, mul_assoc]

private theorem phiDefect_two_mul_add_one_b8 {a b : ℤ} (ha : Odd a) (hb : Odd b) (w : ℤ_[2]) :
    phiDefect a b ha hb (2 * w + 1) =
      2 * phiDefect a b ha hb (affStep2 a b ha hb (2 * w + 1)) -
        ((a - 1 : ℤ) : ℤ_[2]) * (2 * w + 1) := by
  have hodd := two_not_dvd_two_mul_add_one_b8 w
  have hstep := affStep2_odd ha hb hodd
  have hphi := affPhi_step_odd ha hb hodd
  unfold phiDefect
  rw [hphi]
  push_cast
  linear_combination -hstep

private theorem phiDefect_step_b8 {a b : ℤ} (ha : Odd a) (hb : Odd b) (x : ℤ_[2]) :
    phiDefect a b ha hb x =
      2 * phiDefect a b ha hb (affStep2 a b ha hb x) -
        (if (2 : ℤ_[2]) ∣ x then 0 else ((a - 1 : ℤ) : ℤ_[2]) * x) := by
  by_cases hx : (2 : ℤ_[2]) ∣ x
  · rcases hx with ⟨w, rfl⟩
    simp only [dvd_mul_right, ↓reduceIte, sub_zero, affStep2_two_mul_b8 ha hb]
    exact phiDefect_two_mul_b8 ha hb w
  · rcases two_dvd_sub_one_of_not_dvd hx with ⟨w, hw⟩
    have hx_eq : x = 2 * w + 1 := by linear_combination hw
    rw [hx_eq]
    simp only [two_not_dvd_two_mul_add_one_b8, ↓reduceIte]
    exact phiDefect_two_mul_add_one_b8 ha hb w

private theorem affPadicOddCount_succ_b8 {a b : ℤ} (ha : Odd a) (hb : Odd b) (x : ℤ_[2]) (r : ℕ) :
    affPadicOddCount a b ha hb x (r + 1) =
      (if (2 : ℤ_[2]) ∣ x then 0 else 1) + affPadicOddCount a b ha hb (affStep2 a b ha hb x) r := by
  unfold affPadicOddCount
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply]
  exact add_comm _ _

/-- **Exact `r`-Step Difference Cocycle for `affPhi a b` (ALL odd `a, b : ℤ`, ALL `r : ℕ`)**:
for EVERY `x, c : ℤ_[2]`:
`Φ_{a,b}(x + c * 2^r) - Φ_{a,b}(x) = 2^r * (Φ_{a,b}(T^r x + c * a^o) - Φ_{a,b}(T^r x))`,
where `o = affPadicOddCount a b ha hb x r`! -/
theorem affPhi_add_two_pow_cocycle {a b : ℤ} (ha : Odd a) (hb : Odd b) (r : ℕ) (x c : ℤ_[2]) :
    affPhi a b ha hb (x + c * (2 : ℤ_[2]) ^ r) - affPhi a b ha hb x =
      (2 : ℤ_[2]) ^ r *
        (affPhi a b ha hb (((affStep2 a b ha hb)^[r]) x +
            c * (a : ℤ_[2]) ^ (affPadicOddCount a b ha hb x r)) -
         affPhi a b ha hb (((affStep2 a b ha hb)^[r]) x)) := by
  induction r generalizing x c with
  | zero => simp [affPadicOddCount]
  | succ r ih =>
    rw [affPadicOddCount_succ_b8 ha hb x r, Function.iterate_succ_apply]
    by_cases hx : (2 : ℤ_[2]) ∣ x
    · rcases hx with ⟨w, rfl⟩
      simp only [dvd_mul_right, ↓reduceIte, zero_add, affStep2_two_mul_b8 ha hb]
      have harg : 2 * w + c * (2 : ℤ_[2]) ^ (r + 1) = 2 * (w + c * (2 : ℤ_[2]) ^ r) := by
        rw [pow_succ']; ring
      rw [harg, affPhi_two_mul_b8 ha hb, affPhi_two_mul_b8 ha hb]
      have hih := ih w c
      have h2p : 2 * (2 : ℤ_[2]) ^ r = (2 : ℤ_[2]) ^ (r + 1) := by rw [pow_succ']
      linear_combination 2 * hih +
        (affPhi a b ha hb (((affStep2 a b ha hb)^[r]) w + c * (a : ℤ_[2]) ^ affPadicOddCount a b ha hb w r) -
          affPhi a b ha hb (((affStep2 a b ha hb)^[r]) w)) * h2p
    · rcases two_dvd_sub_one_of_not_dvd hx with ⟨w, hw⟩
      have hx_eq : x = 2 * w + 1 := by linear_combination hw
      subst hx_eq
      simp only [two_not_dvd_two_mul_add_one_b8, ↓reduceIte, affStep2_two_mul_add_one_b8 ha hb]
      set w' : ℤ_[2] := (a : ℤ_[2]) * w + (((a + b) / 2 : ℤ) : ℤ_[2])
      have harg : 2 * w + 1 + c * (2 : ℤ_[2]) ^ (r + 1) = 2 * (w + c * (2 : ℤ_[2]) ^ r) + 1 := by
        rw [pow_succ']; ring
      rw [harg, affPhi_two_mul_add_one_b8 ha hb, affPhi_two_mul_add_one_b8 ha hb]
      have harg' : (a : ℤ_[2]) * (w + c * (2 : ℤ_[2]) ^ r) + (((a + b) / 2 : ℤ) : ℤ_[2]) =
          w' + (c * (a : ℤ_[2])) * (2 : ℤ_[2]) ^ r := by
        dsimp only [w']; ring
      rw [harg']
      have hih := ih w' (c * (a : ℤ_[2]))
      have ha_pow : (c * (a : ℤ_[2])) * (a : ℤ_[2]) ^ affPadicOddCount a b ha hb w' r =
          c * (a : ℤ_[2]) ^ (1 + affPadicOddCount a b ha hb w' r) := by
        rw [pow_add, pow_one]; ring
      rw [ha_pow] at hih
      have h2p : 2 * (2 : ℤ_[2]) ^ r = (2 : ℤ_[2]) ^ (r + 1) := by rw [pow_succ']
      linear_combination 2 * hih +
        (affPhi a b ha hb (((affStep2 a b ha hb)^[r]) w' +
            c * (a : ℤ_[2]) ^ (1 + affPadicOddCount a b ha hb w' r)) -
          affPhi a b ha hb (((affStep2 a b ha hb)^[r]) w')) * h2p

/-- **Exact `r`-Step Cocycle & Divisibility Laws for `phiDefect a b`**:
for EVERY odd `a ≠ 1`, odd `b : ℤ` (`a - 1 = 2^v * u`, `v ≥ 1, Odd u`):
1. `∀ x : ℤ_[2], (2 : ℤ_[2]) ^ v ∣ phiDefect a b ha hb x`,
2. `∀ x : ℤ_[2], (2 : ℤ_[2]) ∣ x → (2 : ℤ_[2]) ^ (v + 1) ∣ phiDefect a b ha hb x`,
3. `∀ x : ℤ_[2], ¬ (2 : ℤ_[2]) ∣ x → (2 : ℤ_[2]) ^ (v + 1) ∣ (phiDefect a b ha hb x - (2 : ℤ_[2]) ^ v)`,
4. `∀ r x c, phiDefect a b ha hb (x + c * 2^r) - phiDefect a b ha hb x = 2^r * (phiDefect a b ha hb (T^r x + c * a^o) - phiDefect a b ha hb (T^r x) + c * (1 - a^o))`,
5. `∀ r x c, (2 : ℤ_[2]) ^ (r + v) ∣ (phiDefect a b ha hb (x + c * 2^r) - phiDefect a b ha hb x)`! -/
theorem phiDefect_dvd_and_cocycle {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {v : ℕ} {u : ℤ} (_hv : 1 ≤ v) (hu : Odd u) (hfac : a - 1 = (2 : ℤ) ^ v * u) :
    let g := phiDefect a b ha hb
    (∀ x : ℤ_[2], (2 : ℤ_[2]) ^ v ∣ g x) ∧
    (∀ x : ℤ_[2], (2 : ℤ_[2]) ∣ x → (2 : ℤ_[2]) ^ (v + 1) ∣ g x) ∧
    (∀ x : ℤ_[2], ¬ (2 : ℤ_[2]) ∣ x → (2 : ℤ_[2]) ^ (v + 1) ∣ (g x - (2 : ℤ_[2]) ^ v)) ∧
    (∀ (r : ℕ) (x c : ℤ_[2]),
      g (x + c * (2 : ℤ_[2]) ^ r) - g x =
        (2 : ℤ_[2]) ^ r *
          (g (((affStep2 a b ha hb)^[r]) x + c * (a : ℤ_[2]) ^ (affPadicOddCount a b ha hb x r)) -
           g (((affStep2 a b ha hb)^[r]) x) +
           c * (1 - (a : ℤ_[2]) ^ (affPadicOddCount a b ha hb x r)))) ∧
    (∀ (r : ℕ) (x c : ℤ_[2]), (2 : ℤ_[2]) ^ (r + v) ∣ (g (x + c * (2 : ℤ_[2]) ^ r) - g x)) := by
  dsimp only
  set g := phiDefect a b ha hb
  have hfacP : ((a - 1 : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) ^ v * (u : ℤ_[2]) := by exact_mod_cast hfac
  have hdvd_am1 : (2 : ℤ_[2]) ^ v ∣ ((a - 1 : ℤ) : ℤ_[2]) := ⟨(u : ℤ_[2]), hfacP⟩
  -- Part 1: Induction `m = 0 .. v` showing `2^m ∣ g x`
  have hg_dvd : ∀ m : ℕ, m ≤ v → ∀ x : ℤ_[2], (2 : ℤ_[2]) ^ m ∣ g x := by
    intro m
    induction m with
    | zero => intro _ x; simp
    | succ m ih =>
      intro hm x
      have ihm := ih (by omega)
      dsimp only [g]
      rw [phiDefect_step_b8 ha hb x]
      have h1 : (2 : ℤ_[2]) ^ (m + 1) ∣ 2 * g (affStep2 a b ha hb x) := by
        rw [pow_succ']; exact mul_dvd_mul_left 2 (ihm _)
      have h2 : (2 : ℤ_[2]) ^ (m + 1) ∣ (if (2 : ℤ_[2]) ∣ x then 0 else ((a - 1 : ℤ) : ℤ_[2]) * x) := by
        split_ifs
        · exact dvd_zero _
        · exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 2 hm) hdvd_am1) x
      exact dvd_sub h1 h2
  have h1 : ∀ x : ℤ_[2], (2 : ℤ_[2]) ^ v ∣ g x := hg_dvd v le_rfl
  -- Part 2: even `x`
  have h2 : ∀ x : ℤ_[2], (2 : ℤ_[2]) ∣ x → (2 : ℤ_[2]) ^ (v + 1) ∣ g x := by
    intro x hx
    rcases hx with ⟨w, rfl⟩
    dsimp only [g]
    rw [phiDefect_two_mul_b8 ha hb w, pow_succ']
    exact mul_dvd_mul_left 2 (h1 w)
  -- Part 3: odd `x`
  have h3 : ∀ x : ℤ_[2], ¬ (2 : ℤ_[2]) ∣ x → (2 : ℤ_[2]) ^ (v + 1) ∣ (g x - (2 : ℤ_[2]) ^ v) := by
    intro x hx
    rcases two_dvd_sub_one_of_not_dvd hx with ⟨w, hw⟩
    have hx_eq : x = 2 * w + 1 := by linear_combination hw
    rw [hx_eq]
    dsimp only [g]
    rw [phiDefect_two_mul_add_one_b8 ha hb w]
    have hrew : 2 * g (affStep2 a b ha hb (2 * w + 1)) - ((a - 1 : ℤ) : ℤ_[2]) * (2 * w + 1) -
        (2 : ℤ_[2]) ^ v =
        2 * g (affStep2 a b ha hb (2 * w + 1)) -
          (2 : ℤ_[2]) ^ v * (2 * (u : ℤ_[2]) * w + ((u + 1 : ℤ) : ℤ_[2])) := by
      rw [hfacP]; push_cast; ring
    rw [hrew]
    have ha1 : (2 : ℤ_[2]) ^ (v + 1) ∣ 2 * g (affStep2 a b ha hb (2 * w + 1)) := by
      rw [pow_succ']; exact mul_dvd_mul_left 2 (h1 _)
    have hu1_ev : Even (u + 1) := by rcases hu with ⟨k, rfl⟩; exact ⟨k + 1, by ring⟩
    rcases hu1_ev with ⟨c, hc⟩
    have hcP : ((u + 1 : ℤ) : ℤ_[2]) = 2 * (c : ℤ_[2]) := by
      have : u + 1 = 2 * c := by omega
      exact_mod_cast this
    have ha2 : (2 : ℤ_[2]) ^ (v + 1) ∣ (2 : ℤ_[2]) ^ v * (2 * (u : ℤ_[2]) * w + ((u + 1 : ℤ) : ℤ_[2])) := by
      rw [hcP, pow_succ]
      refine ⟨(u : ℤ_[2]) * w + (c : ℤ_[2]), ?_⟩
      ring
    exact dvd_sub ha1 ha2
  -- Part 4: exact cocycle for `g`
  have h4 : ∀ (r : ℕ) (x c : ℤ_[2]),
      g (x + c * (2 : ℤ_[2]) ^ r) - g x =
        (2 : ℤ_[2]) ^ r *
          (g (((affStep2 a b ha hb)^[r]) x + c * (a : ℤ_[2]) ^ (affPadicOddCount a b ha hb x r)) -
           g (((affStep2 a b ha hb)^[r]) x) +
           c * (1 - (a : ℤ_[2]) ^ (affPadicOddCount a b ha hb x r))) := by
    intro r x c
    have hcoc := affPhi_add_two_pow_cocycle ha hb r x c
    dsimp only [g, phiDefect]
    linear_combination (b : ℤ_[2]) * hcoc
  -- Part 5: `2^{r + v} ∣ (g(x + c * 2^r) - g x)`
  have h5 : ∀ (r : ℕ) (x c : ℤ_[2]), (2 : ℤ_[2]) ^ (r + v) ∣ (g (x + c * (2 : ℤ_[2]) ^ r) - g x) := by
    intro r x c
    rw [h4 r x c, pow_add]
    apply mul_dvd_mul_left
    have ha_o : (2 : ℤ_[2]) ^ v ∣ (1 - (a : ℤ_[2]) ^ (affPadicOddCount a b ha hb x r)) := by
      have hsub : ((a : ℤ_[2]) - 1) ∣ ((a : ℤ_[2]) ^ (affPadicOddCount a b ha hb x r) - 1 ^ (affPadicOddCount a b ha hb x r)) :=
        sub_dvd_pow_sub_pow (a : ℤ_[2]) 1 _
      rw [one_pow] at hsub
      have hd1 : (2 : ℤ_[2]) ^ v ∣ ((a : ℤ_[2]) - 1) := by simpa using hdvd_am1
      have hd2 := dvd_trans hd1 hsub
      have hneg : 1 - (a : ℤ_[2]) ^ (affPadicOddCount a b ha hb x r) =
          -((a : ℤ_[2]) ^ (affPadicOddCount a b ha hb x r) - 1) := by ring
      rw [hneg]; exact dvd_neg.mpr hd2
    exact dvd_add (dvd_sub (h1 _) (h1 _)) (dvd_mul_of_dvd_right ha_o c)
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### Operator-Split Helpers & Diagonal-Vanishing Symmetry for `R_h^2` -/

private noncomputable def fwdDiffB8 (f : ℤ_[2] → ℤ_[2]) (n : ℕ) (x : ℤ_[2]) : ℤ_[2] :=
  mahlerCoeff (fun y => f (x + y)) n

private noncomputable def stepDiffB8 (h : ℕ) (f : ℤ_[2] → ℤ_[2]) (x : ℤ_[2]) : ℤ_[2] :=
  f (x + (h : ℤ_[2])) - f x

private noncomputable def remDiffB8 (h : ℕ) (f : ℤ_[2] → ℤ_[2]) (x : ℤ_[2]) : ℤ_[2] :=
  ∑ j ∈ Finset.Ico 1 h, (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * (f (x + (j : ℤ_[2])) - f x)

private theorem fwdDiffB8_add_index (f : ℤ_[2] → ℤ_[2]) (m n : ℕ) (x : ℤ_[2]) :
    fwdDiffB8 f (m + n) x = fwdDiffB8 (fwdDiffB8 f n) m x := by
  induction m generalizing x with
  | zero => simp [fwdDiffB8, mahlerCoeff_zero]
  | succ m ih =>
    have h1 : fwdDiffB8 f (m + 1 + n) x = fwdDiffB8 f (m + n) (x + 1) - fwdDiffB8 f (m + n) x := by
      unfold fwdDiffB8
      rw [show m + 1 + n = (m + n) + 1 by omega, mahlerCoeff_succ]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring_nf
    have h2 : fwdDiffB8 (fwdDiffB8 f n) (m + 1) x =
        fwdDiffB8 (fwdDiffB8 f n) m (x + 1) - fwdDiffB8 (fwdDiffB8 f n) m x := by
      unfold fwdDiffB8
      rw [mahlerCoeff_succ]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring_nf
    rw [h1, h2, ih (x + 1), ih x]

private theorem fwdDiffB8_eq_step_add_rem {h : ℕ} (hh : 1 ≤ h) (f : ℤ_[2] → ℤ_[2]) (x : ℤ_[2]) :
    fwdDiffB8 f h x = stepDiffB8 h f x + remDiffB8 h f x := by
  unfold fwdDiffB8 mahlerCoeff stepDiffB8 remDiffB8
  have halt : ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) = 0 := by
    have hbin := add_pow (1 : ℤ_[2]) (-1 : ℤ_[2]) h
    rw [add_neg_cancel, zero_pow (by omega : h ≠ 0)] at hbin
    rw [hbin]; refine Finset.sum_congr rfl fun j _ => by simp only [one_pow, one_mul]
  have hsub :
      ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * f (x + (j : ℤ_[2])) =
      ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * (f (x + (j : ℤ_[2])) - f x) := by
    have h0 : ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * f x = 0 := by
      rw [← Finset.sum_mul, halt, zero_mul]
    have heq :
        ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * (f (x + (j : ℤ_[2])) - f x) =
        (∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * f (x + (j : ℤ_[2]))) -
          ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * f x := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq, h0, sub_zero]
  rw [hsub, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_mul]
  have hrange : Finset.range h = insert 0 (Finset.Ico 1 h) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, add_zero, sub_self, mul_zero, zero_add, add_comm]

private theorem mahlerCoeff_two_mul_split_b8 {h : ℕ} (hh : 1 ≤ h) (f : ℤ_[2] → ℤ_[2]) :
    mahlerCoeff f (2 * h) =
      stepDiffB8 h (stepDiffB8 h f) 0 +
      2 * remDiffB8 h (stepDiffB8 h f) 0 +
      remDiffB8 h (remDiffB8 h f) 0 := by
  have h2h : mahlerCoeff f (2 * h) = fwdDiffB8 (fwdDiffB8 f h) h 0 := by
    have h0 : mahlerCoeff f (2 * h) = fwdDiffB8 f (h + h) 0 := by
      unfold fwdDiffB8; rw [two_mul]; congr 1; funext y; rw [zero_add]
    rw [h0, fwdDiffB8_add_index]
  rw [h2h, fwdDiffB8_eq_step_add_rem hh]
  have hfun : fwdDiffB8 f h = fun x => stepDiffB8 h f x + remDiffB8 h f x :=
    funext (fwdDiffB8_eq_step_add_rem hh f)
  rw [hfun]
  have hstep_add : stepDiffB8 h (fun x => stepDiffB8 h f x + remDiffB8 h f x) 0 =
      stepDiffB8 h (stepDiffB8 h f) 0 + stepDiffB8 h (remDiffB8 h f) 0 := by
    unfold stepDiffB8; ring
  have hrem_add : remDiffB8 h (fun x => stepDiffB8 h f x + remDiffB8 h f x) 0 =
      remDiffB8 h (stepDiffB8 h f) 0 + remDiffB8 h (remDiffB8 h f) 0 := by
    unfold remDiffB8; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcomm : stepDiffB8 h (remDiffB8 h f) 0 = remDiffB8 h (stepDiffB8 h f) 0 := by
    unfold stepDiffB8 remDiffB8; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (0 : ℤ_[2]) + (h : ℤ_[2]) + (j : ℤ_[2]) = 0 + (j : ℤ_[2]) + (h : ℤ_[2]) := by ring
    rw [h1]; ring
  rw [hstep_add, hrem_add, hcomm]; ring

private theorem symm_diag_zero_double_sum_b8 {s : Finset ℕ} {F : ℕ → ℕ → ℤ_[2]}
    (hdiag : ∀ i ∈ s, F i i = 0) (hsymm : ∀ i ∈ s, ∀ j ∈ s, F i j = F j i) :
    ∑ i ∈ s, ∑ j ∈ s, F i j =
      2 * ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 < p.2), F p.1 p.2 := by
  rw [← Finset.sum_product']
  set Slt := (s ×ˢ s).filter (fun p => p.1 < p.2)
  set Sgt := (s ×ˢ s).filter (fun p => p.2 < p.1)
  set Seq := (s ×ˢ s).filter (fun p => p.1 = p.2)
  have hdisj1 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
  have hdisj2 : Disjoint (Slt ∪ Sgt) Seq := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_union, Finset.mem_filter, Slt, Sgt, Seq] at hp1 hp2
    rcases hp1 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
  have hunion : s ×ˢ s = (Slt ∪ Sgt) ∪ Seq := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Slt, Sgt, Seq]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · exact Or.inr ⟨hp, h2⟩
      · exact Or.inl (Or.inr ⟨hp, h3⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hsum_eq : ∑ p ∈ Seq, F p.1 p.2 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Seq] at hp
    rw [hp.2]
    exact hdiag p.2 hp.1.2
  have hsum_gt : ∑ p ∈ Sgt, F p.1 p.2 = ∑ p ∈ Slt, F p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Sgt, Slt] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p1 _ p2 _ heq
      ext
      · exact congrArg Prod.snd heq
      · exact congrArg Prod.fst heq
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Slt] at hq
      exact ⟨(q.2, q.1), by simp only [Finset.mem_filter, Finset.mem_product, Sgt]; exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Sgt] at hp
      exact hsymm p.1 hp.1.1 p.2 hp.1.2
  rw [hsum_eq, add_zero, hsum_gt, two_mul]

private theorem affPadicOddCount_two_pow_sub_one_b8 {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {r : ℕ} (hr : 1 ≤ r) :
    affPadicOddCount a b ha hb ((2 : ℤ_[2]) ^ (r - 1)) r = 1 := by
  have haux : ∀ m : ℕ, affPadicOddCount a b ha hb ((2 : ℤ_[2]) ^ m) (m + 1) = 1 := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, affPadicOddCount_succ_b8 ha hb 1 0]
      have h1 : ¬ (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
        simpa using two_not_dvd_two_mul_add_one_b8 0
      simp [h1, affPadicOddCount]
    | succ m ih =>
      rw [affPadicOddCount_succ_b8 ha hb ((2 : ℤ_[2]) ^ (m + 1)) (m + 1)]
      have h2m : (2 : ℤ_[2]) ^ (m + 1) = 2 * (2 : ℤ_[2]) ^ m := by rw [pow_succ']
      rw [h2m, affStep2_two_mul_b8 ha hb]
      simp only [dvd_mul_right, ↓reduceIte, zero_add]
      exact ih
  have hr_eq : r = (r - 1) + 1 := by omega
  conv_lhs => rw [hr_eq]
  exact haux (r - 1)

/-- **Exact All-Odd `(a, b)` All-`k ≥ 2` Mahler Non-`C^1` Spectrum of `Φ_{a,b}` (`[IY3B]`++)**:
for EVERY odd `a ≠ 1`, EVERY odd `b : ℤ` (`a - 1 = 2^v * u`, `v ≥ 1, Odd u`), and EVERY `k ≥ 2`:
1. **`‖mahlerCoeff (affPhi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1 + v)`** EXACTLY,
2. **`(2 : ℝ) ^ k * ‖mahlerCoeff (affPhi a b ha hb) (2 ^ k)‖ = ‖((a - 1 : ℤ) : ℤ_[2])‖ / 2 > 0`**! -/
theorem affPhi_mahlerCoeff_two_pow_exact_all_odd {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {v : ℕ} {u : ℤ} (hv : 1 ≤ v) (hu : Odd u) (hfac : a - 1 = (2 : ℤ) ^ v * u)
    {k : ℕ} (hk : 2 ≤ k) :
    ‖mahlerCoeff (affPhi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1 + v) ∧
    (2 : ℝ) ^ k * ‖mahlerCoeff (affPhi a b ha hb) (2 ^ k)‖ = ‖((a - 1 : ℤ) : ℤ_[2])‖ / 2 ∧
    0 < ‖((a - 1 : ℤ) : ℤ_[2])‖ / 2 := by
  have h2n : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
    change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2
    rw [PadicInt.norm_p]; norm_num
  have hfacP : ((a - 1 : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) ^ v * (u : ℤ_[2]) := by exact_mod_cast hfac
  have hnorm_am1 : ‖((a - 1 : ℤ) : ℤ_[2])‖ = (1 / 2 : ℝ) ^ v := by
    rw [hfacP, norm_mul, norm_pow, h2n, norm_odd_intCast_b8 hu, mul_one]
  -- Relate `mahlerCoeff (phiDefect a b) (2^k)` to `b * mahlerCoeff (affPhi a b) (2^k)`!
  set g := phiDefect a b ha hb
  have hmg_eq : mahlerCoeff g (2 ^ k) = (b : ℤ_[2]) * mahlerCoeff (affPhi a b ha hb) (2 ^ k) := by
    have hfun : g = fun x => (b : ℤ_[2]) * affPhi a b ha hb x + x := rfl
    rw [hfun, mahlerCoeff_add, mahlerCoeff_const_mul]
    have hid : mahlerCoeff (fun x : ℤ_[2] => x) (2 ^ k) = 0 := by
      have h2k_ge2 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : ∀ n : ℕ, mahlerCoeff (fun x : ℤ_[2] => x) (n + 2) = 0 := by
        intro n
        have hf1 : (fun x : ℤ_[2] => (x + 1) - x) = (fun _ : ℤ_[2] => (1 : ℤ_[2])) := by
          funext x; ring
        rw [mahlerCoeff_succ, ← mahlerCoeff_sub, hf1]
        exact mahlerCoeff_const (1 : ℤ_[2]) (by omega : 1 ≤ n + 1)
      rw [show 2 ^ k = (2 ^ k - 2) + 2 by omega]
      exact h1 (2 ^ k - 2)
    rw [hid, add_zero]
  suffices hmain_g : ‖mahlerCoeff g (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1 + v) by
    have hmain : ‖mahlerCoeff (affPhi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1 + v) := by
      rw [hmg_eq, norm_mul, norm_odd_intCast_b8 hb, one_mul] at hmain_g
      exact hmain_g
    refine ⟨hmain, ?_, ?_⟩
    · rw [hmain, hnorm_am1, show k + 1 + v = k + (1 + v) by omega, pow_add, pow_add, pow_one]
      have hmul : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      have hrew : (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ v)) =
          ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ v) := by ring
      rw [hrew, hmul, one_mul]; ring
    · rw [hnorm_am1]; positivity
  obtain ⟨hg_v, hg_ev, hg_odd, hg_coc, hg_dvdr⟩ := phiDefect_dvd_and_cocycle ha hb hv hu hfac
  set h : ℕ := 2 ^ (k - 1)
  have hh1 : 1 ≤ h := Nat.one_le_pow (k - 1) 2 (by decide)
  have h2h : 2 ^ k = 2 * h := by
    dsimp only [h]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [h2h, mahlerCoeff_two_mul_split_b8 hh1]
  -- Piece 1: `D_h^2 g(0) = 0` IDENTICALLY!
  have hP1 : stepDiffB8 h (stepDiffB8 h g) 0 = 0 := by
    unfold stepDiffB8
    have h0 : g 0 = 0 := phiDefect_zero_b8 ha hb
    have h2 : g ((0 : ℤ_[2]) + (h : ℤ_[2]) + (h : ℤ_[2])) = 2 * g (h : ℤ_[2]) := by
      have : (0 : ℤ_[2]) + (h : ℤ_[2]) + (h : ℤ_[2]) = 2 * (h : ℤ_[2]) := by ring
      rw [this]; exact phiDefect_two_mul_b8 ha hb (h : ℤ_[2])
    rw [h2, zero_add, h0]; ring
  -- Piece 3: `2^{k + v + 2} ∣ R_h^2 g(0)` via diagonal-vanishing symmetry!
  have hP3 : (2 : ℤ_[2]) ^ (k + v + 2) ∣ remDiffB8 h (remDiffB8 h g) 0 := by
    have hexpand : remDiffB8 h (remDiffB8 h g) 0 =
        ∑ i ∈ Finset.Ico 1 h, ∑ j ∈ Finset.Ico 1 h,
          (-1 : ℤ_[2]) ^ (h - i) * (-1 : ℤ_[2]) ^ (h - j) *
            (Nat.choose h i : ℤ_[2]) * (Nat.choose h j : ℤ_[2]) *
            (g ((i + j : ℕ) : ℤ_[2]) - g (i : ℤ_[2]) - g (j : ℤ_[2]) + g 0) := by
      unfold remDiffB8
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; rw [zero_add, zero_add]; ring
    rw [hexpand]
    set F : ℕ → ℕ → ℤ_[2] := fun i j =>
      (-1 : ℤ_[2]) ^ (h - i) * (-1 : ℤ_[2]) ^ (h - j) *
        (Nat.choose h i : ℤ_[2]) * (Nat.choose h j : ℤ_[2]) *
        (g ((i + j : ℕ) : ℤ_[2]) - g (i : ℤ_[2]) - g (j : ℤ_[2]) + g 0)
    have hdiag : ∀ i ∈ Finset.Ico 1 h, F i i = 0 := by
      intro i _
      dsimp only [F]
      have h2i : g ((i + i : ℕ) : ℤ_[2]) = 2 * g (i : ℤ_[2]) := by
        have : ((i + i : ℕ) : ℤ_[2]) = 2 * (i : ℤ_[2]) := by push_cast; ring
        rw [this]; exact phiDefect_two_mul_b8 ha hb _
      have h0 : g 0 = 0 := phiDefect_zero_b8 ha hb
      rw [h2i, h0]; ring
    have hsymm : ∀ i ∈ Finset.Ico 1 h, ∀ j ∈ Finset.Ico 1 h, F i j = F j i := by
      intro i _ j _
      dsimp only [F]
      rw [add_comm i j]; ring
    rw [symm_diag_zero_double_sum_b8 hdiag hsymm]
    rw [show k + v + 2 = (k + v + 1) + 1 by omega, pow_succ']
    apply mul_dvd_mul_left 2
    refine Finset.dvd_sum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
    rcases hp with ⟨⟨⟨hi1, hih⟩, ⟨hj1, hjh⟩⟩, hij_lt⟩
    set i := p.1; set j := p.2
    have hk3 : 3 ≤ k := by
      by_contra hle
      have hk2 : k = 2 := by omega
      subst hk2
      have h21 : (2 : ℕ) ^ (2 - 1) = 2 := by decide
      dsimp only [h] at hjh
      rw [h21] at hjh
      omega
    set ei : ℕ := multiplicity 2 i
    set ej : ℕ := multiplicity 2 j
    have hei_dvd : 2 ^ ei ∣ i := pow_multiplicity_dvd 2 i
    have hej_dvd : 2 ^ ej ∣ j := pow_multiplicity_dvd 2 j
    have hei_le : ei ≤ k - 2 := by
      have hlt : 2 ^ ei < 2 ^ (k - 1) := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hei_dvd) hih
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt; omega
    have hej_le : ej ≤ k - 2 := by
      have hlt : 2 ^ ej < 2 ^ (k - 1) := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hej_dvd) hjh
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt; omega
    -- Cannot have BOTH `ei = k - 2` and `ej = k - 2` because `i < j < 2 * 2^{k - 2}`!
    have hmin_le : min ei ej ≤ k - 3 := by
      by_contra hgt
      have hei_eq : ei = k - 2 := by omega
      have hej_eq : ej = k - 2 := by omega
      have hi_eq : i = 2 ^ (k - 2) := by
        rw [hei_eq] at hei_dvd
        rcases hei_dvd with ⟨qi, hqi⟩
        have h2pow : 2 ^ (k - 1) = 2 ^ (k - 2) * 2 := by
          conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
        have hqi1 : qi = 1 := by
          have : 1 ≤ qi := by
            by_contra h0; have : qi = 0 := by omega
            rw [this, mul_zero] at hqi; omega
          have : qi < 2 := by
            by_contra hge2
            have : 2 ^ (k - 2) * 2 ≤ 2 ^ (k - 2) * qi := Nat.mul_le_mul_left _ (by omega)
            omega
          omega
        rw [hqi, hqi1, mul_one]
      have hj_eq : j = 2 ^ (k - 2) := by
        rw [hej_eq] at hej_dvd
        rcases hej_dvd with ⟨qj, hqj⟩
        have h2pow : 2 ^ (k - 1) = 2 ^ (k - 2) * 2 := by
          conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
        have hqj1 : qj = 1 := by
          have : 1 ≤ qj := by
            by_contra h0; have : qj = 0 := by omega
            rw [this, mul_zero] at hqj; omega
          have : qj < 2 := by
            by_contra hge2
            have : 2 ^ (k - 2) * 2 ≤ 2 ^ (k - 2) * qj := Nat.mul_le_mul_left _ (by omega)
            omega
          omega
        rw [hqj, hqj1, mul_one]
      omega
    have hci_dvd : (2 : ℤ_[2]) ^ (k - 1 - ei) ∣ (Nat.choose h i : ℤ_[2]) := by
      rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by rfl, p_pow_dvd_natCast_iff]
      have hm := multiplicity_two_choose_two_pow (m := k - 1) (j := i) (by omega) hi1 hih
      rw [← hm]; exact pow_multiplicity_dvd 2 _
    have hcj_dvd : (2 : ℤ_[2]) ^ (k - 1 - ej) ∣ (Nat.choose h j : ℤ_[2]) := by
      rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by rfl, p_pow_dvd_natCast_iff]
      have hm := multiplicity_two_choose_two_pow (m := k - 1) (j := j) (by omega) hj1 hjh
      rw [← hm]; exact pow_multiplicity_dvd 2 _
    have hdiff_of : ∀ {e u_n v_n : ℕ}, 2 ^ e ∣ v_n →
        (2 : ℤ_[2]) ^ (e + v) ∣ (g ((u_n + v_n : ℕ) : ℤ_[2]) - g (u_n : ℤ_[2]) - g (v_n : ℤ_[2]) + g 0) := by
      intro e u_n v_n hdv
      rcases hdv with ⟨m, rfl⟩
      have h1 := hg_dvdr e (u_n : ℤ_[2]) (m : ℤ_[2])
      have h2 := hg_dvdr e 0 (m : ℤ_[2])
      have heq : g ((u_n + 2 ^ e * m : ℕ) : ℤ_[2]) - g (u_n : ℤ_[2]) - g ((2 ^ e * m : ℕ) : ℤ_[2]) + g 0 =
          (g ((u_n : ℤ_[2]) + (m : ℤ_[2]) * (2 : ℤ_[2]) ^ e) - g (u_n : ℤ_[2])) -
          (g (0 + (m : ℤ_[2]) * (2 : ℤ_[2]) ^ e) - g 0) := by
        push_cast; rw [zero_add, mul_comm (m : ℤ_[2])]; ring
      rw [heq]; exact dvd_sub h1 h2
    have hd_max : (2 : ℤ_[2]) ^ (max ei ej + v) ∣
        (g ((i + j : ℕ) : ℤ_[2]) - g (i : ℤ_[2]) - g (j : ℤ_[2]) + g 0) := by
      rcases le_total ei ej with hle | hle
      · rw [max_eq_right hle]; exact hdiff_of hej_dvd
      · rw [max_eq_left hle, add_comm i j]
        have hrew : g ((j + i : ℕ) : ℤ_[2]) - g (i : ℤ_[2]) - g (j : ℤ_[2]) + g 0 =
            g ((j + i : ℕ) : ℤ_[2]) - g (j : ℤ_[2]) - g (i : ℤ_[2]) + g 0 := by ring
        rw [hrew]; exact hdiff_of hei_dvd
    have hprod := mul_dvd_mul (mul_dvd_mul hci_dvd hcj_dvd) hd_max
    rw [← pow_add, ← pow_add] at hprod
    have hexp : k + v + 1 ≤ (k - 1 - ei) + (k - 1 - ej) + (max ei ej + v) := by omega
    have hpow := dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hexp) hprod
    dsimp only [F]
    have hrearr :
        (-1 : ℤ_[2]) ^ (h - i) * (-1 : ℤ_[2]) ^ (h - j) *
          (Nat.choose h i : ℤ_[2]) * (Nat.choose h j : ℤ_[2]) *
          (g ((i + j : ℕ) : ℤ_[2]) - g (i : ℤ_[2]) - g (j : ℤ_[2]) + g 0) =
        ((-1 : ℤ_[2]) ^ (h - i) * (-1 : ℤ_[2]) ^ (h - j)) *
          ((Nat.choose h i : ℤ_[2]) * (Nat.choose h j : ℤ_[2]) *
            (g ((i + j : ℕ) : ℤ_[2]) - g (i : ℤ_[2]) - g (j : ℤ_[2]) + g 0)) := by ring
    rw [hrearr]; exact dvd_mul_of_dvd_right hpow _
  -- Piece 2: `2 * R_h (D_h g)(0)` has EXACT valuation `k + 1 + v` from unique term `j₀ = 2^{k - 2}`!
  set j0 : ℕ := 2 ^ (k - 2)
  have hj0_mem : j0 ∈ Finset.Ico 1 h := by
    rw [Finset.mem_Ico]
    refine ⟨Nat.one_le_pow _ 2 (by decide), ?_⟩
    dsimp only [j0, h]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hP2_split : remDiffB8 h (stepDiffB8 h g) 0 =
      ((-1 : ℤ_[2]) ^ (h - j0) * (Nat.choose h j0 : ℤ_[2]) *
        (stepDiffB8 h g (0 + (j0 : ℤ_[2])) - stepDiffB8 h g 0)) +
      ∑ j ∈ (Finset.Ico 1 h).erase j0,
        (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) *
          (stepDiffB8 h g (0 + (j : ℤ_[2])) - stepDiffB8 h g 0) := by
    unfold remDiffB8
    exact (Finset.add_sum_erase _ _ hj0_mem).symm
  -- Every `j ≠ j0` in `Ico 1 h` has `v_2(j) ≤ k - 3`, hence `2^2 ∣ C(h, j)`, hence `2^{k + v + 1} ∣ term`!
  have hP2_rest : (2 : ℤ_[2]) ^ (k + v + 1) ∣
      ∑ j ∈ (Finset.Ico 1 h).erase j0,
        (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) *
          (stepDiffB8 h g (0 + (j : ℤ_[2])) - stepDiffB8 h g 0) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj_ne : j ≠ j0 := (Finset.mem_erase.mp hj).1
    have hj_ico := (Finset.mem_erase.mp hj).2
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj_ico).1
    have hjh : j < 2 ^ (k - 1) := (Finset.mem_Ico.mp hj_ico).2
    have hk3 : 3 ≤ k := by
      by_contra hle
      have hk2 : k = 2 := by omega
      subst hk2
      have h21 : (2 : ℕ) ^ (2 - 1) = 2 := by decide
      have hj01 : j0 = 1 := by dsimp only [j0]; decide
      rw [h21] at hjh; rw [hj01] at hj_ne
      omega
    set ej : ℕ := multiplicity 2 j
    have hej_dvd : 2 ^ ej ∣ j := pow_multiplicity_dvd 2 j
    have hej_le3 : ej ≤ k - 3 := by
      have hej_le2 : ej ≤ k - 2 := by
        have hlt : 2 ^ ej < 2 ^ (k - 1) := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hej_dvd) hjh
        have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt; omega
      by_contra hgt
      have hej_eq : ej = k - 2 := by omega
      rw [hej_eq] at hej_dvd
      rcases hej_dvd with ⟨q, hq⟩
      have h2pow : 2 ^ (k - 1) = 2 ^ (k - 2) * 2 := by
        conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
      have hq1 : q = 1 := by
        have hq_ge1 : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq
          omega
        have hq_lt2 : q < 2 := by
          by_contra hge2
          have : 2 ^ (k - 2) * 2 ≤ 2 ^ (k - 2) * q := Nat.mul_le_mul_left _ (by omega)
          omega
        omega
      exact hj_ne (by dsimp only [j0]; rw [hq, hq1, mul_one])
    have hcj_dvd : (2 : ℤ_[2]) ^ 2 ∣ (Nat.choose h j : ℤ_[2]) := by
      rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by rfl, p_pow_dvd_natCast_iff]
      have hm := multiplicity_two_choose_two_pow (m := k - 1) (j := j) (by omega) hj1 hjh
      have hle : 2 ≤ multiplicity 2 (Nat.choose h j) := by rw [hm]; omega
      exact dvd_trans (pow_dvd_pow 2 hle) (pow_multiplicity_dvd 2 _)
    have hdiff_j : (2 : ℤ_[2]) ^ (k - 1 + v) ∣ (stepDiffB8 h g (0 + (j : ℤ_[2])) - stepDiffB8 h g 0) := by
      unfold stepDiffB8
      have hh_cast : (h : ℤ_[2]) = 1 * (2 : ℤ_[2]) ^ (k - 1) := by dsimp only [h]; push_cast; ring
      rw [zero_add, hh_cast]
      exact dvd_sub (hg_dvdr (k - 1) (j : ℤ_[2]) 1) (hg_dvdr (k - 1) 0 1)
    have hprod := mul_dvd_mul hcj_dvd hdiff_j
    rw [← pow_add, show 2 + (k - 1 + v) = k + v + 1 by omega] at hprod
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hprod _
  -- Unique term `j0 = 2^{k - 2}`: `2^{k + v} ∣ (stepDiff h g j0 - stepDiff h g 0 + 2^{k - 1 + v})`
  -- AND `v_2(C(2^{k-1}, 2^{k-2})) = 1`!
  have hj0_exact : (2 : ℤ_[2]) ^ (k + v) ∣
      (stepDiffB8 h g (0 + (j0 : ℤ_[2])) - stepDiffB8 h g 0 + (2 : ℤ_[2]) ^ (k - 1 + v)) := by
    unfold stepDiffB8
    have hh_cast : (h : ℤ_[2]) = (2 : ℤ_[2]) ^ (k - 1) := by dsimp only [h]; push_cast; rfl
    have hj0_cast : (j0 : ℤ_[2]) = (2 : ℤ_[2]) ^ (k - 2) := by dsimp only [j0]; push_cast; rfl
    have hg0 : g 0 = 0 := phiDefect_zero_b8 ha hb
    rw [zero_add, zero_add, hh_cast, hj0_cast, hg0, sub_zero]
    -- Part A: `2^{k + v} ∣ (g(2^{k-2} + 2^{k-1}) - g(2^{k-2}))` since `affPadicOddCount (2^{k-2}) (k-1) = 1`!
    have hA : (2 : ℤ_[2]) ^ (k + v) ∣
        (g ((2 : ℤ_[2]) ^ (k - 2) + (2 : ℤ_[2]) ^ (k - 1)) - g ((2 : ℤ_[2]) ^ (k - 2))) := by
      have hcoc := hg_coc (k - 1) ((2 : ℤ_[2]) ^ (k - 2)) 1
      have hsub2 : k - 1 - 1 = k - 2 := by omega
      have hoc : affPadicOddCount a b ha hb ((2 : ℤ_[2]) ^ (k - 2)) (k - 1) = 1 := by
        simpa [hsub2] using affPadicOddCount_two_pow_sub_one_b8 ha hb (r := k - 1) (by omega)
      rw [one_mul, hoc, pow_one, one_mul, one_mul] at hcoc
      rw [hcoc, show k + v = (k - 1) + (v + 1) by omega, pow_add]
      apply mul_dvd_mul_left
      set w0 := ((affStep2 a b ha hb)^[k - 1]) ((2 : ℤ_[2]) ^ (k - 2))
      have h1ma : (2 : ℤ_[2]) ^ (v + 1) ∣ ((1 - (a : ℤ_[2])) + (2 : ℤ_[2]) ^ v) := by
        have hu_ev : Even (u - 1) := by rcases hu with ⟨m, rfl⟩; exact ⟨m, by ring⟩
        rcases hu_ev with ⟨c, hc⟩
        have hZ : (1 - a) + (2 : ℤ) ^ v = -((2 : ℤ) ^ (v + 1) * c) := by
          have : u - 1 = 2 * c := by omega
          rw [pow_succ]; linear_combination -hfac - (2 : ℤ) ^ v * this
        refine ⟨-(c : ℤ_[2]), ?_⟩
        have hP : ((1 - a + (2 : ℤ) ^ v : ℤ) : ℤ_[2]) = -((2 : ℤ_[2]) ^ (v + 1) * (c : ℤ_[2])) := by
          exact_mod_cast hZ
        push_cast at hP; linear_combination hP
      have hgw_opp : (2 : ℤ_[2]) ^ (v + 1) ∣ (g (w0 + (a : ℤ_[2])) - g w0 - (2 : ℤ_[2]) ^ v) := by
        have ha_odd2 : ¬ (2 : ℤ_[2]) ∣ (a : ℤ_[2]) := by
          intro hd
          have h1 : ‖(a : ℤ_[2])‖ = 1 := norm_odd_intCast_b8 ha
          have h2 : ‖(a : ℤ_[2])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr hd
          linarith
        by_cases hw : (2 : ℤ_[2]) ∣ w0
        · have hw_add : ¬ (2 : ℤ_[2]) ∣ (w0 + (a : ℤ_[2])) := fun h => ha_odd2 (by
            have : (a : ℤ_[2]) = (w0 + (a : ℤ_[2])) - w0 := by ring
            rw [this]; exact dvd_sub h hw)
          have hrew : g (w0 + (a : ℤ_[2])) - g w0 - (2 : ℤ_[2]) ^ v =
              (g (w0 + (a : ℤ_[2])) - (2 : ℤ_[2]) ^ v) - g w0 := by ring
          rw [hrew]; exact dvd_sub (hg_odd _ hw_add) (hg_ev _ hw)
        · have hw_add : (2 : ℤ_[2]) ∣ (w0 + (a : ℤ_[2])) := by
            have h1 := two_dvd_sub_one_of_not_dvd hw
            have h2 := two_dvd_sub_one_of_not_dvd ha_odd2
            have : w0 + (a : ℤ_[2]) = (w0 - 1) + ((a : ℤ_[2]) - 1) + 2 := by ring
            rw [this]; exact dvd_add (dvd_add h1 h2) (dvd_refl 2)
          have hrew : g (w0 + (a : ℤ_[2])) - g w0 - (2 : ℤ_[2]) ^ v =
              g (w0 + (a : ℤ_[2])) - (g w0 - (2 : ℤ_[2]) ^ v) - (2 : ℤ_[2]) ^ (v + 1) := by
            rw [pow_succ']; ring
          rw [hrew]; exact dvd_sub (dvd_sub (hg_ev _ hw_add) (hg_odd _ hw)) (dvd_refl _)
      have hsum : phiDefect a b ha hb (w0 + (a : ℤ_[2])) - phiDefect a b ha hb w0 + (1 - (a : ℤ_[2])) =
          (g (w0 + (a : ℤ_[2])) - g w0 - (2 : ℤ_[2]) ^ v) + ((1 - (a : ℤ_[2])) + (2 : ℤ_[2]) ^ v) := by
        dsimp only [g]; ring
      rw [hsum]; exact dvd_add hgw_opp h1ma
    -- Part B: `2^{k + v} ∣ (g(2^{k-1}) - 2^{k-1+v})` since `g(2^{k-1}) = 2^{k-1} * g(1)`!
    have hB : (2 : ℤ_[2]) ^ (k + v) ∣ (g ((2 : ℤ_[2]) ^ (k - 1)) - (2 : ℤ_[2]) ^ (k - 1 + v)) := by
      have hg2 : g ((2 : ℤ_[2]) ^ (k - 1)) = (2 : ℤ_[2]) ^ (k - 1) * g 1 := by
        simpa using phiDefect_two_pow_mul_b8 ha hb (k - 1) 1
      have h1_odd : ¬ (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by simpa using two_not_dvd_two_mul_add_one_b8 0
      rw [hg2, pow_add (2 : ℤ_[2]) (k - 1) v, ← mul_sub, show k + v = (k - 1) + (v + 1) by omega, pow_add]
      exact mul_dvd_mul_left _ (hg_odd 1 h1_odd)
    have hcomb : (g ((2 : ℤ_[2]) ^ (k - 2) + (2 : ℤ_[2]) ^ (k - 1)) - g ((2 : ℤ_[2]) ^ (k - 2))) -
        g ((2 : ℤ_[2]) ^ (k - 1)) + (2 : ℤ_[2]) ^ (k - 1 + v) =
        (g ((2 : ℤ_[2]) ^ (k - 2) + (2 : ℤ_[2]) ^ (k - 1)) - g ((2 : ℤ_[2]) ^ (k - 2))) -
        (g ((2 : ℤ_[2]) ^ (k - 1)) - (2 : ℤ_[2]) ^ (k - 1 + v)) := by ring
    rw [hcomb]; exact dvd_sub hA hB
  -- Exact `v_2(C(2^{k-1}, 2^{k-2})) = 1`!
  have hC_j0 : ∃ c_odd : ℕ, c_odd % 2 = 1 ∧ Nat.choose h j0 = 2 * c_odd := by
    have hm := multiplicity_two_choose_two_pow (m := k - 1) (j := j0) (by omega)
      (Nat.one_le_pow _ 2 (by decide)) (Nat.pow_lt_pow_right (by decide) (by omega))
    have hmj0 : multiplicity 2 j0 = k - 2 := by
      dsimp only [j0]
      apply multiplicity_eq_of_dvd_of_not_dvd (dvd_refl _)
      intro hnd
      have hle := Nat.le_of_dvd (Nat.two_pow_pos _) hnd
      have hlt : 2 ^ (k - 2) < 2 ^ ((k - 2) + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    have hm1 : multiplicity 2 (Nat.choose h j0) = 1 := by
      dsimp only [h]; rw [hm, hmj0]; omega
    have h2dvd : 2 ∣ Nat.choose h j0 := by
      have := pow_multiplicity_dvd 2 (Nat.choose h j0)
      rwa [hm1, pow_one] at this
    rcases h2dvd with ⟨c_odd, hc_odd⟩
    refine ⟨c_odd, ?_, hc_odd⟩
    by_contra hev
    have h4dvd : 2 ^ 2 ∣ Nat.choose h j0 := by
      have : 2 ∣ c_odd := by omega
      rcases this with ⟨r, hr⟩
      exact ⟨r, by rw [hc_odd, hr]; ring⟩
    have hpos_ch : Nat.choose h j0 ≠ 0 := (Nat.choose_pos (by
      dsimp only [j0, h]; exact Nat.pow_le_pow_right (by decide) (by omega))).ne'
    have hle := (multiplicity_dvd_iff_le hpos_ch).mp h4dvd
    omega
  obtain ⟨c_odd, hc_odd_par, hchoose_eq⟩ := hC_j0
  -- Combine ALL pieces: `total = 2^{k + 1 + v} * (unit + 2 * Q)`!
  rcases hj0_exact with ⟨qj0, hqj0⟩
  rcases hP2_rest with ⟨qrest, hqrest⟩
  rcases hP3 with ⟨q3, hq3⟩
  set U : ℤ_[2] := -((-1 : ℤ_[2]) ^ (h - j0) * (c_odd : ℤ_[2]))
  have hU_norm : ‖U‖ = 1 := by
    dsimp only [U]
    rw [norm_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have htot_fac :
      stepDiffB8 h (stepDiffB8 h g) 0 + 2 * remDiffB8 h (stepDiffB8 h g) 0 +
        remDiffB8 h (remDiffB8 h g) 0 =
      (2 : ℤ_[2]) ^ (k + 1 + v) *
        (U + 2 * (((-1 : ℤ_[2]) ^ (h - j0) * (c_odd : ℤ_[2])) * qj0 + qrest + q3)) := by
    rw [hP1, zero_add, hP2_split, hqrest, hq3, hchoose_eq]
    have hj0_val : stepDiffB8 h g (0 + (j0 : ℤ_[2])) - stepDiffB8 h g 0 =
        -(2 : ℤ_[2]) ^ (k - 1 + v) + (2 : ℤ_[2]) ^ (k + v) * qj0 := by
      linear_combination hqj0
    rw [hj0_val]
    have hp1 : (2 : ℤ_[2]) ^ (k + 1 + v) = 4 * (2 : ℤ_[2]) ^ (k - 1 + v) := by
      rw [show k + 1 + v = 2 + (k - 1 + v) by omega, pow_add]; norm_num
    have hp2 : (2 : ℤ_[2]) ^ (k + v + 1) = (2 : ℤ_[2]) ^ (k + 1 + v) := by
      congr 1; omega
    have hp3 : (2 : ℤ_[2]) ^ (k + v + 2) = 2 * (2 : ℤ_[2]) ^ (k + 1 + v) := by
      rw [show k + v + 2 = (k + 1 + v) + 1 by omega, pow_succ']
    have hp4 : (2 : ℤ_[2]) ^ (k + v) = 2 * (2 : ℤ_[2]) ^ (k - 1 + v) := by
      rw [show k + v = (k - 1 + v) + 1 by omega, pow_succ']
    dsimp only [U]
    push_cast
    linear_combination ((-1 : ℤ_[2]) ^ (h - j0) * (c_odd : ℤ_[2])) * hp1 -
      4 * ((-1 : ℤ_[2]) ^ (h - j0) * (c_odd : ℤ_[2])) * qj0 * hp4 +
      2 * ((-1 : ℤ_[2]) ^ (h - j0) * (c_odd : ℤ_[2])) * qj0 * hp1 +
      2 * qrest * hp2 + q3 * hp3
  have hunit_tot :
      ‖U + 2 * (((-1 : ℤ_[2]) ^ (h - j0) * (c_odd : ℤ_[2])) * qj0 + qrest + q3)‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    by_contra hnu
    have hlt1 : ‖U + 2 * (((-1 : ℤ_[2]) ^ (h - j0) * (c_odd : ℤ_[2])) * qj0 + qrest + q3)‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one _) (fun h' => hnu (PadicInt.isUnit_iff.mpr h'))
    have hd := (PadicInt.norm_lt_one_iff_dvd _).mp hlt1
    have hUd : (2 : ℤ_[2]) ∣ U := by
      have : U = (U + 2 * (((-1 : ℤ_[2]) ^ (h - j0) * (c_odd : ℤ_[2])) * qj0 + qrest + q3)) -
          2 * (((-1 : ℤ_[2]) ^ (h - j0) * (c_odd : ℤ_[2])) * qj0 + qrest + q3) := by ring
      rw [this]; exact dvd_sub hd (dvd_mul_right 2 _)
    have hltU : ‖U‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr hUd
    linarith
  rw [htot_fac, norm_mul, hunit_tot, mul_one, norm_pow, h2n]

end AllOddPhiMahlerSpectrum

/-!
## §2. `[IZ3A]`++ Universal All-Odd `(a, b)` `3`-Step Closed-Form Law, Quantitative `4`-Direction Jump `≥ ‖a - 1‖_2 / 4`, & Sharpness of `{-1, 3, 5}`
-/

section FourDirectionQuantitativeJump

/-- `3`-step odd-weighted sum `∑_{j < 3, T^j x odd} 2^j * T^j x` in `ℤ_[2]`. -/
noncomputable def affThreeStepPadic (a b : ℤ) (ha : Odd a) (hb : Odd b) (x : ℤ_[2]) : ℤ_[2] :=
  ∑ j ∈ Finset.range 3,
    if (2 : ℤ_[2]) ∣ ((affStep2 a b ha hb)^[j]) x then 0
    else (2 : ℤ_[2]) ^ j * ((affStep2 a b ha hb)^[j]) x

/-- Computable `mod 8` shadow of `affThreeStepPadic` on `(a, b, x : ℕ)`. -/
def affThreeStepNat (a b x : ℕ) : ℕ :=
  let s0 := if x % 2 = 0 then 0 else x
  let x1 := if x % 2 = 0 then x / 2 else (a * x + b) / 2
  let s1 := if x1 % 2 = 0 then 0 else 2 * x1
  let x2 := if x1 % 2 = 0 then x1 / 2 else (a * x1 + b) / 2
  let s2 := if x2 % 2 = 0 then 0 else 4 * x2
  (s0 + s1 + s2) % 8

/-- **Universal All-Odd `(a, b)` `3`-Step Closed-Form Congruence (`[IZ3A]`++)**:
for EVERY odd `a ≠ 1`, odd `b : ℤ` (`a - 1 = 2^v * u`, `v ≥ 1, Odd u`), and EVERY `x : ℤ_[2]`:
`(2 : ℤ_[2]) ^ (v + 3) ∣ (b * Φ_{a,b}(x) + x + (a - 1) * affThreeStepPadic a b ha hb x)`! -/
theorem phiDefect_three_step_exact_mod {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {v : ℕ} {u : ℤ} (hv : 1 ≤ v) (hu : Odd u) (hfac : a - 1 = (2 : ℤ) ^ v * u)
    (x : ℤ_[2]) :
    (2 : ℤ_[2]) ^ (v + 3) ∣
      (phiDefect a b ha hb x + ((a - 1 : ℤ) : ℤ_[2]) * affThreeStepPadic a b ha hb x) := by
  have hg_v := (phiDefect_dvd_and_cocycle ha hb hv hu hfac).1
  set T := affStep2 a b ha hb
  set g := phiDefect a b ha hb
  have h0 := phiDefect_step_b8 ha hb x
  have h1 := phiDefect_step_b8 ha hb (T x)
  have h2 := phiDefect_step_b8 ha hb (T (T x))
  have hunroll : g x + ((a - 1 : ℤ) : ℤ_[2]) * affThreeStepPadic a b ha hb x =
      8 * g (T (T (T x))) := by
    unfold affThreeStepPadic
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    rw [zero_add, pow_zero, one_mul, pow_one]
    change g x + ((a - 1 : ℤ) : ℤ_[2]) *
      ((if (2 : ℤ_[2]) ∣ x then 0 else x) +
       (if (2 : ℤ_[2]) ∣ T x then 0 else 2 * T x) +
       (if (2 : ℤ_[2]) ∣ T (T x) then 0 else (2 : ℤ_[2]) ^ 2 * T (T x))) = 8 * g (T (T (T x)))
    have hmul0 : ((a - 1 : ℤ) : ℤ_[2]) * (if (2 : ℤ_[2]) ∣ x then 0 else x) =
        if (2 : ℤ_[2]) ∣ x then 0 else ((a - 1 : ℤ) : ℤ_[2]) * x := by
      split_ifs <;> ring
    have hmul1 : ((a - 1 : ℤ) : ℤ_[2]) * (if (2 : ℤ_[2]) ∣ T x then 0 else 2 * T x) =
        2 * (if (2 : ℤ_[2]) ∣ T x then 0 else ((a - 1 : ℤ) : ℤ_[2]) * T x) := by
      split_ifs <;> ring
    have hmul2 : ((a - 1 : ℤ) : ℤ_[2]) * (if (2 : ℤ_[2]) ∣ T (T x) then 0 else (2 : ℤ_[2]) ^ 2 * T (T x)) =
        4 * (if (2 : ℤ_[2]) ∣ T (T x) then 0 else ((a - 1 : ℤ) : ℤ_[2]) * T (T x)) := by
      split_ifs <;> ring
    rw [mul_add, mul_add, hmul0, hmul1, hmul2]
    linear_combination h0 + 2 * h1 + 4 * h2
  rw [hunroll, show v + 3 = 3 + v by omega, pow_add]
  have h8 : (2 : ℤ_[2]) ^ 3 = 8 := by norm_num
  rw [h8]
  exact mul_dvd_mul_left 8 (hg_v _)

private theorem affStep2_mod_transfer_b8 {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {k : ℕ} {x y : ℤ_[2]} (h : (2 : ℤ_[2]) ^ (k + 1) ∣ (x - y)) :
    (2 : ℤ_[2]) ^ k ∣ (affStep2 a b ha hb x - affStep2 a b ha hb y) := by
  have h2dvd : (2 : ℤ_[2]) ∣ (x - y) := dvd_trans (dvd_pow_self 2 (by omega)) h
  have hpar : (2 : ℤ_[2]) ∣ x ↔ (2 : ℤ_[2]) ∣ y := by
    constructor
    · intro hx
      have hy : y = x - (x - y) := by ring
      rw [hy]; exact dvd_sub hx h2dvd
    · intro hy
      have hx : x = y + (x - y) := by ring
      rw [hx]; exact dvd_add hy h2dvd
  rcases h with ⟨q, hq⟩
  by_cases hx : (2 : ℤ_[2]) ∣ x
  · have hy : (2 : ℤ_[2]) ∣ y := hpar.mp hx
    have h2 : 2 * (affStep2 a b ha hb x - affStep2 a b ha hb y) = 2 * ((2 : ℤ_[2]) ^ k * q) := by
      rw [mul_sub, affStep2_even ha hb hx, affStep2_even ha hb hy, hq, pow_succ']; ring
    exact ⟨q, mul_left_cancel₀ two_ne_zero_padic h2⟩
  · have hy : ¬ (2 : ℤ_[2]) ∣ y := fun h' => hx (hpar.mpr h')
    have h2 : 2 * (affStep2 a b ha hb x - affStep2 a b ha hb y) =
        2 * ((2 : ℤ_[2]) ^ k * ((a : ℤ_[2]) * q)) := by
      rw [mul_sub, affStep2_odd ha hb hx, affStep2_odd ha hb hy]
      have hpow : (2 : ℤ_[2]) ^ (k + 1) = 2 * (2 : ℤ_[2]) ^ k := by rw [pow_succ']
      linear_combination (a : ℤ_[2]) * hq + (a : ℤ_[2]) * q * hpow
    exact ⟨(a : ℤ_[2]) * q, mul_left_cancel₀ two_ne_zero_padic h2⟩

private theorem affThreeStepPadic_congr_nat_b8 {a b : ℤ} (ha : Odd a) (hb : Odd b)
    (a0 b0 x0 : ℕ) (ha_mod : (8 : ℤ) ∣ (a - (a0 : ℤ))) (hb_mod : (8 : ℤ) ∣ (b - (b0 : ℤ)))
    {x : ℤ_[2]} (hx_mod : (8 : ℤ_[2]) ∣ (x - (x0 : ℤ_[2]))) :
    (8 : ℤ_[2]) ∣ (affThreeStepPadic a b ha hb x - (affThreeStepNat a0 b0 x0 : ℤ_[2])) := by
  have ha0_odd : a0 % 2 = 1 := by
    rcases ha with ⟨k, rfl⟩; rcases ha_mod with ⟨q, hq⟩; omega
  have hb0_odd : b0 % 2 = 1 := by
    rcases hb with ⟨k, rfl⟩; rcases hb_mod with ⟨q, hq⟩; omega
  set x1 : ℕ := if x0 % 2 = 0 then x0 / 2 else (a0 * x0 + b0) / 2
  set x2 : ℕ := if x1 % 2 = 0 then x1 / 2 else (a0 * x1 + b0) / 2
  have hpar_eq : ∀ {z : ℤ_[2]} {m : ℕ}, (2 : ℤ_[2]) ∣ (z - (m : ℤ_[2])) →
      ((2 : ℤ_[2]) ∣ z ↔ m % 2 = 0) := by
    intro z m h
    have hzm : (2 : ℤ_[2]) ∣ z ↔ (2 : ℤ_[2]) ∣ (m : ℤ_[2]) := by
      constructor
      · intro hz
        have hm : (m : ℤ_[2]) = z - (z - (m : ℤ_[2])) := by ring
        rw [hm]; exact dvd_sub hz h
      · intro hm
        have hz : z = (m : ℤ_[2]) + (z - (m : ℤ_[2])) := by ring
        rw [hz]; exact dvd_add hm h
    rw [hzm, two_dvd_natCast_iff]
  -- Step 1: `4 ∣ (T x - x1)`
  have hT1 : (4 : ℤ_[2]) ∣ (affStep2 a b ha hb x - (x1 : ℤ_[2])) := by
    have h2x : (2 : ℤ_[2]) ∣ (x - (x0 : ℤ_[2])) := dvd_trans (⟨4, by norm_num⟩ : (2 : ℤ_[2]) ∣ 8) hx_mod
    have hp0 := hpar_eq h2x
    rcases hx_mod with ⟨qx, hqx⟩
    rcases ha_mod with ⟨qa, hqa⟩
    rcases hb_mod with ⟨qb, hqb⟩
    have hqaP : (a : ℤ_[2]) = (a0 : ℤ_[2]) + 8 * (qa : ℤ_[2]) := by
      have : a = (a0 : ℤ) + 8 * qa := by omega
      exact_mod_cast this
    have hqbP : (b : ℤ_[2]) = (b0 : ℤ_[2]) + 8 * (qb : ℤ_[2]) := by
      have : b = (b0 : ℤ) + 8 * qb := by omega
      exact_mod_cast this
    by_cases hev : x0 % 2 = 0
    · have hx2 : (2 : ℤ_[2]) ∣ x := hp0.mpr hev
      have hx1_eq : 2 * x1 = x0 := by dsimp only [x1]; simp only [hev, ↓reduceIte]; omega
      have h2eq : 2 * (affStep2 a b ha hb x - (x1 : ℤ_[2])) = 2 * (4 * qx) := by
        rw [mul_sub, affStep2_even ha hb hx2]
        have hx1P : (2 : ℤ_[2]) * (x1 : ℤ_[2]) = (x0 : ℤ_[2]) := by exact_mod_cast hx1_eq
        linear_combination hqx - hx1P
      exact ⟨qx, mul_left_cancel₀ two_ne_zero_padic h2eq⟩
    · have hx2 : ¬ (2 : ℤ_[2]) ∣ x := fun h => hev (hp0.mp h)
      have hx1_eq : 2 * x1 = a0 * x0 + b0 := by
        dsimp only [x1]; simp only [hev, ↓reduceIte]
        have : (a0 * x0 + b0) % 2 = 0 := by
          have hx0_odd : x0 % 2 = 1 := by omega
          have hmul : (a0 * x0) % 2 = 1 := by rw [Nat.mul_mod, ha0_odd, hx0_odd]
          omega
        omega
      have h2eq : 2 * (affStep2 a b ha hb x - (x1 : ℤ_[2])) =
          2 * (4 * ((a : ℤ_[2]) * qx + (x0 : ℤ_[2]) * (qa : ℤ_[2]) + (qb : ℤ_[2]))) := by
        rw [mul_sub, affStep2_odd ha hb hx2]
        have hx1P : (2 : ℤ_[2]) * (x1 : ℤ_[2]) = (a0 : ℤ_[2]) * (x0 : ℤ_[2]) + (b0 : ℤ_[2]) := by
          exact_mod_cast hx1_eq
        linear_combination (a : ℤ_[2]) * hqx + (x0 : ℤ_[2]) * hqaP + hqbP - hx1P
      exact ⟨(a : ℤ_[2]) * qx + (x0 : ℤ_[2]) * (qa : ℤ_[2]) + (qb : ℤ_[2]),
        mul_left_cancel₀ two_ne_zero_padic h2eq⟩
  -- Step 2: `2 ∣ (T (T x) - x2)`
  have hT2 : (2 : ℤ_[2]) ∣ (affStep2 a b ha hb (affStep2 a b ha hb x) - (x2 : ℤ_[2])) := by
    have h2x1 : (2 : ℤ_[2]) ∣ (affStep2 a b ha hb x - (x1 : ℤ_[2])) :=
      dvd_trans (⟨2, by norm_num⟩ : (2 : ℤ_[2]) ∣ 4) hT1
    have hp1 := hpar_eq h2x1
    rcases hT1 with ⟨q1, hq1⟩
    rcases ha_mod with ⟨qa, hqa⟩
    rcases hb_mod with ⟨qb, hqb⟩
    have hqaP : (a : ℤ_[2]) = (a0 : ℤ_[2]) + 8 * (qa : ℤ_[2]) := by
      have : a = (a0 : ℤ) + 8 * qa := by omega
      exact_mod_cast this
    have hqbP : (b : ℤ_[2]) = (b0 : ℤ_[2]) + 8 * (qb : ℤ_[2]) := by
      have : b = (b0 : ℤ) + 8 * qb := by omega
      exact_mod_cast this
    by_cases hev : x1 % 2 = 0
    · have hx2 : (2 : ℤ_[2]) ∣ affStep2 a b ha hb x := hp1.mpr hev
      have hx2_eq : 2 * x2 = x1 := by dsimp only [x2]; simp only [hev, ↓reduceIte]; omega
      have h2eq : 2 * (affStep2 a b ha hb (affStep2 a b ha hb x) - (x2 : ℤ_[2])) = 2 * (2 * q1) := by
        rw [mul_sub, affStep2_even ha hb hx2]
        have hx2P : (2 : ℤ_[2]) * (x2 : ℤ_[2]) = (x1 : ℤ_[2]) := by exact_mod_cast hx2_eq
        linear_combination hq1 - hx2P
      exact ⟨q1, mul_left_cancel₀ two_ne_zero_padic h2eq⟩
    · have hx2 : ¬ (2 : ℤ_[2]) ∣ affStep2 a b ha hb x := fun h => hev (hp1.mp h)
      have hx2_eq : 2 * x2 = a0 * x1 + b0 := by
        dsimp only [x2]; simp only [hev, ↓reduceIte]
        have hx1_odd : x1 % 2 = 1 := by omega
        have hmul : (a0 * x1) % 2 = 1 := by rw [Nat.mul_mod, ha0_odd, hx1_odd]
        omega
      have h2eq : 2 * (affStep2 a b ha hb (affStep2 a b ha hb x) - (x2 : ℤ_[2])) =
          2 * (2 * ((a : ℤ_[2]) * q1 + 2 * (x1 : ℤ_[2]) * (qa : ℤ_[2]) + 2 * (qb : ℤ_[2]))) := by
        rw [mul_sub, affStep2_odd ha hb hx2]
        have hx2P : (2 : ℤ_[2]) * (x2 : ℤ_[2]) = (a0 : ℤ_[2]) * (x1 : ℤ_[2]) + (b0 : ℤ_[2]) := by
          exact_mod_cast hx2_eq
        linear_combination (a : ℤ_[2]) * hq1 + (x1 : ℤ_[2]) * hqaP + hqbP - hx2P
      exact ⟨(a : ℤ_[2]) * q1 + 2 * (x1 : ℤ_[2]) * (qa : ℤ_[2]) + 2 * (qb : ℤ_[2]),
        mul_left_cancel₀ two_ne_zero_padic h2eq⟩
  -- Combine all 3 terms mod 8!
  have hp0 := hpar_eq (dvd_trans (⟨4, by norm_num⟩ : (2 : ℤ_[2]) ∣ 8) hx_mod)
  have hp1 := hpar_eq (dvd_trans (⟨2, by norm_num⟩ : (2 : ℤ_[2]) ∣ 4) hT1)
  have hp2 := hpar_eq hT2
  have hd0 : (8 : ℤ_[2]) ∣ ((if (2 : ℤ_[2]) ∣ x then 0 else x) -
      ((if x0 % 2 = 0 then 0 else x0 : ℕ) : ℤ_[2])) := by
    by_cases h0 : x0 % 2 = 0
    · simp only [h0, hp0.mpr h0, ↓reduceIte, Nat.cast_zero, sub_self, dvd_zero]
    · have h0' : ¬ (2 : ℤ_[2]) ∣ x := fun h => h0 (hp0.mp h)
      simp only [h0, h0', ↓reduceIte]; exact hx_mod
  have hd1 : (8 : ℤ_[2]) ∣ ((if (2 : ℤ_[2]) ∣ affStep2 a b ha hb x then 0 else 2 * affStep2 a b ha hb x) -
      ((if x1 % 2 = 0 then 0 else 2 * x1 : ℕ) : ℤ_[2])) := by
    by_cases h1 : x1 % 2 = 0
    · simp only [h1, hp1.mpr h1, ↓reduceIte, Nat.cast_zero, sub_self, dvd_zero]
    · have h1' : ¬ (2 : ℤ_[2]) ∣ affStep2 a b ha hb x := fun h => h1 (hp1.mp h)
      simp only [h1, h1', ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      rw [← mul_sub, show (8 : ℤ_[2]) = 2 * 4 by norm_num]
      exact mul_dvd_mul_left 2 hT1
  have hd2 : (8 : ℤ_[2]) ∣ ((if (2 : ℤ_[2]) ∣ affStep2 a b ha hb (affStep2 a b ha hb x) then 0
      else (2 : ℤ_[2]) ^ 2 * affStep2 a b ha hb (affStep2 a b ha hb x)) -
      ((if x2 % 2 = 0 then 0 else 4 * x2 : ℕ) : ℤ_[2])) := by
    by_cases h2 : x2 % 2 = 0
    · simp only [h2, hp2.mpr h2, ↓reduceIte, Nat.cast_zero, sub_self, dvd_zero]
    · have h2' : ¬ (2 : ℤ_[2]) ∣ affStep2 a b ha hb (affStep2 a b ha hb x) := fun h => h2 (hp2.mp h)
      simp only [h2, h2', ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      rw [show (2 : ℤ_[2]) ^ 2 = 4 by norm_num, ← mul_sub, show (8 : ℤ_[2]) = 4 * 2 by norm_num]
      exact mul_dvd_mul_left 4 hT2
  have hmod_nat : (8 : ℤ_[2]) ∣ ((((if x0 % 2 = 0 then 0 else x0) +
      (if x1 % 2 = 0 then 0 else 2 * x1) + (if x2 % 2 = 0 then 0 else 4 * x2) : ℕ) : ℤ_[2]) -
      (affThreeStepNat a0 b0 x0 : ℤ_[2])) := by
    set S := (if x0 % 2 = 0 then 0 else x0) +
      (if x1 % 2 = 0 then 0 else 2 * x1) + (if x2 % 2 = 0 then 0 else 4 * x2)
    have hdiv : S = S % 8 + 8 * (S / 8) := by omega
    refine ⟨((S / 8 : ℕ) : ℤ_[2]), ?_⟩
    have hcast : (S : ℤ_[2]) = ((S % 8 : ℕ) : ℤ_[2]) + 8 * ((S / 8 : ℕ) : ℤ_[2]) := by exact_mod_cast hdiv
    change (S : ℤ_[2]) - ((S % 8 : ℕ) : ℤ_[2]) = 8 * ((S / 8 : ℕ) : ℤ_[2])
    linear_combination hcast
  have hsum_eq : affThreeStepPadic a b ha hb x - (affThreeStepNat a0 b0 x0 : ℤ_[2]) =
      ((if (2 : ℤ_[2]) ∣ x then 0 else x) - ((if x0 % 2 = 0 then 0 else x0 : ℕ) : ℤ_[2])) +
      ((if (2 : ℤ_[2]) ∣ affStep2 a b ha hb x then 0 else 2 * affStep2 a b ha hb x) -
        ((if x1 % 2 = 0 then 0 else 2 * x1 : ℕ) : ℤ_[2])) +
      ((if (2 : ℤ_[2]) ∣ affStep2 a b ha hb (affStep2 a b ha hb x) then 0
        else (2 : ℤ_[2]) ^ 2 * affStep2 a b ha hb (affStep2 a b ha hb x)) -
        ((if x2 % 2 = 0 then 0 else 4 * x2 : ℕ) : ℤ_[2])) +
      ((((if x0 % 2 = 0 then 0 else x0) + (if x1 % 2 = 0 then 0 else 2 * x1) +
        (if x2 % 2 = 0 then 0 else 4 * x2) : ℕ) : ℤ_[2]) - (affThreeStepNat a0 b0 x0 : ℤ_[2])) := by
    unfold affThreeStepPadic
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    rw [zero_add, pow_zero, one_mul, pow_one]
    change ((if (2 : ℤ_[2]) ∣ x then 0 else x) +
      (if (2 : ℤ_[2]) ∣ affStep2 a b ha hb x then 0 else 2 * affStep2 a b ha hb x) +
      (if (2 : ℤ_[2]) ∣ affStep2 a b ha hb (affStep2 a b ha hb x) then 0
        else (2 : ℤ_[2]) ^ 2 * affStep2 a b ha hb (affStep2 a b ha hb x))) -
      (affThreeStepNat a0 b0 x0 : ℤ_[2]) = _
    push_cast
    ring
  rw [hsum_eq]
  exact dvd_add (dvd_add (dvd_add hd0 hd1) hd2) hmod_nat

private def checkFourDirMod8 : Bool :=
  ([1, 3, 5, 7] : List ℕ).all fun a =>
    ([1, 3, 5, 7] : List ℕ).all fun b =>
      (List.range 8).all fun u =>
        ([1, 3, 5, 7] : List ℕ).all fun s =>
          let d1 := (affThreeStepNat a b ((u + s) % 8) + 8 - affThreeStepNat a b u) % 8
          ([7, 3, 5] : List ℕ).any fun c =>
            let dc := (affThreeStepNat a b ((u + c * s) % 8) + 8 - affThreeStepNat a b u) % 8
            (dc + 8 - (c * d1) % 8) % 8 != 0

private theorem checkFourDirMod8_true : checkFourDirMod8 = true := by decide

/-- **Universal All-Odd `(a, b)` Quantitative `4`-Direction Jump Theorem (`[IZ3A]`++)**:
for EVERY odd `a ≠ 1`, EVERY odd `b : ℤ` (`a - 1 = 2^v * u`, `v ≥ 1, Odd u`), EVERY `x : ℤ_[2]`,
and EVERY scale `r : ℕ`, there exists `c ∈ {-1, 3, 5}` such that:
`‖(Φ_{a,b}(x + c·2^r) - Φ_{a,b}(x)) / (c·2^r) - (Φ_{a,b}(x + 2^r) - Φ_{a,b}(x)) / 2^r‖ ≥ ‖((a - 1 : ℤ) : ℤ_[2])‖ / 4`! -/
theorem affPhi_four_direction_quantitative_jump_all_odd {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {v : ℕ} {u : ℤ} (hv : 1 ≤ v) (hu : Odd u) (hfac : a - 1 = (2 : ℤ) ^ v * u)
    (x : ℤ_[2]) (r : ℕ) :
    ∃ c : ℤ, (c = -1 ∨ c = 3 ∨ c = 5) ∧
      ‖((a - 1 : ℤ) : ℤ_[2])‖ / 4 ≤
        ‖(((affPhi a b ha hb (x + (c : ℤ_[2]) * (2 : ℤ_[2]) ^ r) - affPhi a b ha hb x : ℤ_[2]) : ℚ_[2]) /
            (((c : ℤ_[2]) * (2 : ℤ_[2]) ^ r : ℤ_[2]) : ℚ_[2])) -
          (((affPhi a b ha hb (x + (2 : ℤ_[2]) ^ r) - affPhi a b ha hb x : ℤ_[2]) : ℚ_[2]) /
            ((2 : ℤ_[2]) ^ r : ℚ_[2]))‖ := by
  set a0 : ℕ := (a % 8).toNat
  set b0 : ℕ := (b % 8).toNat
  set w : ℤ_[2] := ((affStep2 a b ha hb)^[r]) x
  set u0 : ℕ := w.appr 3
  set o : ℕ := affPadicOddCount a b ha hb x r
  set s0 : ℕ := ((a ^ o) % 8).toNat
  have ha0_mem : a0 ∈ ([1, 3, 5, 7] : List ℕ) := by
    have h1 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by rcases ha with ⟨k, rfl⟩; omega
    dsimp only [a0]; rcases h1 with h | h | h | h <;> rw [h] <;> decide
  have hb0_mem : b0 ∈ ([1, 3, 5, 7] : List ℕ) := by
    have h1 : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by rcases hb with ⟨k, rfl⟩; omega
    dsimp only [b0]; rcases h1 with h | h | h | h <;> rw [h] <;> decide
  have hu0_mem : u0 ∈ List.range 8 := by
    rw [List.mem_range]; dsimp only [u0]; exact PadicInt.appr_lt w 3
  have hs0_mem : s0 ∈ ([1, 3, 5, 7] : List ℕ) := by
    have hodd_ao : Odd (a ^ o) := Odd.pow ha
    have h1 : a ^ o % 8 = 1 ∨ a ^ o % 8 = 3 ∨ a ^ o % 8 = 5 ∨ a ^ o % 8 = 7 := by
      rcases hodd_ao with ⟨k, hk⟩; omega
    dsimp only [s0]; rcases h1 with h | h | h | h <;> rw [h] <;> decide
  have hchk := checkFourDirMod8_true
  unfold checkFourDirMod8 at hchk
  simp only [List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at hchk
  obtain ⟨cN, hcN_mem, hcN_ne⟩ := hchk a0 ha0_mem b0 hb0_mem u0 hu0_mem s0 hs0_mem
  -- Map `cN ∈ {7, 3, 5}` to `c ∈ {-1, 3, 5}` (`c ≡ cN mod 8`)!
  let c : ℤ := if cN = 7 then -1 else (cN : ℤ)
  have hc_cases : c = -1 ∨ c = 3 ∨ c = 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcN_mem
    dsimp only [c]
    rcases hcN_mem with rfl | rfl | rfl <;> simp
  have hc_odd : Odd c := by rcases hc_cases with h | h | h <;> rw [h] <;> decide
  have hc_mod8 : (8 : ℤ) ∣ (c - (cN : ℤ)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcN_mem
    dsimp only [c]
    rcases hcN_mem with rfl | rfl | rfl <;> decide
  refine ⟨c, hc_cases, ?_⟩
  -- Reduce the difference quotient gap via `affPhi_add_two_pow_cocycle`!
  have hcoc_c := affPhi_add_two_pow_cocycle ha hb r x (c : ℤ_[2])
  have hcoc_1 := affPhi_add_two_pow_cocycle ha hb r x 1
  rw [one_mul, one_mul] at hcoc_1
  set Δ_Z : ℤ_[2] :=
    (b : ℤ_[2]) * ((affPhi a b ha hb (w + (c : ℤ_[2]) * (a : ℤ_[2]) ^ o) - affPhi a b ha hb w) -
      (c : ℤ_[2]) * (affPhi a b ha hb (w + (a : ℤ_[2]) ^ o) - affPhi a b ha hb w))
  have hΔ_eq_g : Δ_Z =
      (phiDefect a b ha hb (w + (c : ℤ_[2]) * (a : ℤ_[2]) ^ o) - phiDefect a b ha hb w) -
        (c : ℤ_[2]) * (phiDefect a b ha hb (w + (a : ℤ_[2]) ^ o) - phiDefect a b ha hb w) := by
    dsimp only [Δ_Z, phiDefect]; ring
  -- Show `¬ (2^{v+3} ∣ Δ_Z)` from `hcN_ne`!
  have hndvd : ¬ (2 : ℤ_[2]) ^ (v + 3) ∣ Δ_Z := by
    have ha_mod : (8 : ℤ) ∣ (a - (a0 : ℤ)) := by
      dsimp only [a0]
      have hnn : 0 ≤ a % 8 := Int.emod_nonneg a (by decide)
      rw [Int.toNat_of_nonneg hnn]
      exact ⟨a / 8, by omega⟩
    have hb_mod : (8 : ℤ) ∣ (b - (b0 : ℤ)) := by
      dsimp only [b0]
      have hnn : 0 ≤ b % 8 := Int.emod_nonneg b (by decide)
      rw [Int.toNat_of_nonneg hnn]
      exact ⟨b / 8, by omega⟩
    have hs_mod : (8 : ℤ_[2]) ∣ ((a : ℤ_[2]) ^ o - (s0 : ℤ_[2])) := by
      have hZ : (8 : ℤ) ∣ (a ^ o - (s0 : ℤ)) := by
        dsimp only [s0]
        have hnn : 0 ≤ a ^ o % 8 := Int.emod_nonneg _ (by decide)
        rw [Int.toNat_of_nonneg hnn]
        exact ⟨a ^ o / 8, by omega⟩
      rcases hZ with ⟨q, hq⟩
      refine ⟨(q : ℤ_[2]), ?_⟩
      have hcast := congrArg (Int.cast : ℤ → ℤ_[2]) hq
      push_cast at hcast; exact hcast
    have hw_mod : (8 : ℤ_[2]) ∣ (w - (u0 : ℤ_[2])) := by
      have h := two_dvd_sub_appr w 3
      simpa [u0, show (2 : ℤ_[2]) ^ 3 = 8 by norm_num] using h
    have hw1_mod : (8 : ℤ_[2]) ∣ ((w + (a : ℤ_[2]) ^ o) - (((u0 + s0) % 8 : ℕ) : ℤ_[2])) := by
      have hdiv : u0 + s0 = (u0 + s0) % 8 + 8 * ((u0 + s0) / 8) := by omega
      have hnat : (8 : ℤ_[2]) ∣ (((u0 : ℤ_[2]) + (s0 : ℤ_[2])) - (((u0 + s0) % 8 : ℕ) : ℤ_[2])) := by
        refine ⟨(((u0 + s0) / 8 : ℕ) : ℤ_[2]), ?_⟩
        have hc' : ((u0 + s0 : ℕ) : ℤ_[2]) = (((u0 + s0) % 8 : ℕ) : ℤ_[2]) + 8 * (((u0 + s0) / 8 : ℕ) : ℤ_[2]) := by
          exact_mod_cast hdiv
        rw [Nat.cast_add] at hc'; linear_combination hc'
      have hrew : (w + (a : ℤ_[2]) ^ o) - (((u0 + s0) % 8 : ℕ) : ℤ_[2]) =
          (w - (u0 : ℤ_[2])) + ((a : ℤ_[2]) ^ o - (s0 : ℤ_[2])) +
          (((u0 : ℤ_[2]) + (s0 : ℤ_[2])) - (((u0 + s0) % 8 : ℕ) : ℤ_[2])) := by ring
      rw [hrew]; exact dvd_add (dvd_add hw_mod hs_mod) hnat
    have hwc_mod : (8 : ℤ_[2]) ∣ ((w + (c : ℤ_[2]) * (a : ℤ_[2]) ^ o) - (((u0 + cN * s0) % 8 : ℕ) : ℤ_[2])) := by
      have hdiv : u0 + cN * s0 = (u0 + cN * s0) % 8 + 8 * ((u0 + cN * s0) / 8) := by omega
      have hnat : (8 : ℤ_[2]) ∣ (((u0 : ℤ_[2]) + (cN : ℤ_[2]) * (s0 : ℤ_[2])) - (((u0 + cN * s0) % 8 : ℕ) : ℤ_[2])) := by
        refine ⟨(((u0 + cN * s0) / 8 : ℕ) : ℤ_[2]), ?_⟩
        have hc' : ((u0 + cN * s0 : ℕ) : ℤ_[2]) =
            (((u0 + cN * s0) % 8 : ℕ) : ℤ_[2]) + 8 * (((u0 + cN * s0) / 8 : ℕ) : ℤ_[2]) := by
          exact_mod_cast hdiv
        rw [Nat.cast_add, Nat.cast_mul] at hc'; linear_combination hc'
      have hcP : (8 : ℤ_[2]) ∣ ((c : ℤ_[2]) - (cN : ℤ_[2])) := by
        rcases hc_mod8 with ⟨q, hq⟩
        refine ⟨(q : ℤ_[2]), ?_⟩
        have hcast := congrArg (Int.cast : ℤ → ℤ_[2]) hq
        push_cast at hcast; exact hcast
      have hrew : (w + (c : ℤ_[2]) * (a : ℤ_[2]) ^ o) - (((u0 + cN * s0) % 8 : ℕ) : ℤ_[2]) =
          (w - (u0 : ℤ_[2])) + ((c : ℤ_[2]) - (cN : ℤ_[2])) * (a : ℤ_[2]) ^ o +
          (cN : ℤ_[2]) * ((a : ℤ_[2]) ^ o - (s0 : ℤ_[2])) +
          (((u0 : ℤ_[2]) + (cN : ℤ_[2]) * (s0 : ℤ_[2])) - (((u0 + cN * s0) % 8 : ℕ) : ℤ_[2])) := by ring
      rw [hrew]
      exact dvd_add (dvd_add (dvd_add hw_mod (dvd_mul_of_dvd_left hcP _)) (dvd_mul_of_dvd_right hs_mod _)) hnat
    -- Use `phiDefect_three_step_exact_mod` + `affThreeStepPadic_congr_nat_b8` on all 3 points!
    have hm_w := phiDefect_three_step_exact_mod ha hb hv hu hfac w
    have hm_1 := phiDefect_three_step_exact_mod ha hb hv hu hfac (w + (a : ℤ_[2]) ^ o)
    have hm_c := phiDefect_three_step_exact_mod ha hb hv hu hfac (w + (c : ℤ_[2]) * (a : ℤ_[2]) ^ o)
    have hS_w := affThreeStepPadic_congr_nat_b8 ha hb a0 b0 u0 ha_mod hb_mod hw_mod
    have hS_1 := affThreeStepPadic_congr_nat_b8 ha hb a0 b0 ((u0 + s0) % 8) ha_mod hb_mod hw1_mod
    have hS_c := affThreeStepPadic_congr_nat_b8 ha hb a0 b0 ((u0 + cN * s0) % 8) ha_mod hb_mod hwc_mod
    set N_w := affThreeStepNat a0 b0 u0
    set N_1 := affThreeStepNat a0 b0 ((u0 + s0) % 8)
    set N_c := affThreeStepNat a0 b0 ((u0 + cN * s0) % 8)
    have hfacP : ((a - 1 : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) ^ v * (u : ℤ_[2]) := by exact_mod_cast hfac
    have h8_mul : ∀ z : ℤ_[2], (8 : ℤ_[2]) ∣ z → (2 : ℤ_[2]) ^ (v + 3) ∣ (((a - 1 : ℤ) : ℤ_[2]) * z) := by
      intro z hz
      rw [hfacP, pow_add, show (2 : ℤ_[2]) ^ 3 = 8 by norm_num]
      rcases hz with ⟨q, hq⟩
      refine ⟨(u : ℤ_[2]) * q, ?_⟩
      rw [hq]; ring
    have hgc_nat : (2 : ℤ_[2]) ^ (v + 3) ∣ (phiDefect a b ha hb (w + (c : ℤ_[2]) * (a : ℤ_[2]) ^ o) +
        ((a - 1 : ℤ) : ℤ_[2]) * (N_c : ℤ_[2])) := by
      have : phiDefect a b ha hb (w + (c : ℤ_[2]) * (a : ℤ_[2]) ^ o) + ((a - 1 : ℤ) : ℤ_[2]) * (N_c : ℤ_[2]) =
          (phiDefect a b ha hb (w + (c : ℤ_[2]) * (a : ℤ_[2]) ^ o) +
            ((a - 1 : ℤ) : ℤ_[2]) * affThreeStepPadic a b ha hb (w + (c : ℤ_[2]) * (a : ℤ_[2]) ^ o)) -
          ((a - 1 : ℤ) : ℤ_[2]) * (affThreeStepPadic a b ha hb (w + (c : ℤ_[2]) * (a : ℤ_[2]) ^ o) - (N_c : ℤ_[2])) := by
        ring
      rw [this]; exact dvd_sub hm_c (h8_mul _ hS_c)
    have hg1_nat : (2 : ℤ_[2]) ^ (v + 3) ∣ (phiDefect a b ha hb (w + (a : ℤ_[2]) ^ o) +
        ((a - 1 : ℤ) : ℤ_[2]) * (N_1 : ℤ_[2])) := by
      have : phiDefect a b ha hb (w + (a : ℤ_[2]) ^ o) + ((a - 1 : ℤ) : ℤ_[2]) * (N_1 : ℤ_[2]) =
          (phiDefect a b ha hb (w + (a : ℤ_[2]) ^ o) +
            ((a - 1 : ℤ) : ℤ_[2]) * affThreeStepPadic a b ha hb (w + (a : ℤ_[2]) ^ o)) -
          ((a - 1 : ℤ) : ℤ_[2]) * (affThreeStepPadic a b ha hb (w + (a : ℤ_[2]) ^ o) - (N_1 : ℤ_[2])) := by
        ring
      rw [this]; exact dvd_sub hm_1 (h8_mul _ hS_1)
    have hgw_nat : (2 : ℤ_[2]) ^ (v + 3) ∣ (phiDefect a b ha hb w + ((a - 1 : ℤ) : ℤ_[2]) * (N_w : ℤ_[2])) := by
      have : phiDefect a b ha hb w + ((a - 1 : ℤ) : ℤ_[2]) * (N_w : ℤ_[2]) =
          (phiDefect a b ha hb w + ((a - 1 : ℤ) : ℤ_[2]) * affThreeStepPadic a b ha hb w) -
          ((a - 1 : ℤ) : ℤ_[2]) * (affThreeStepPadic a b ha hb w - (N_w : ℤ_[2])) := by ring
      rw [this]; exact dvd_sub hm_w (h8_mul _ hS_w)
    intro hdvd_Δ
    rw [hΔ_eq_g] at hdvd_Δ
    have hd_num : (2 : ℤ_[2]) ^ (v + 3) ∣
        (((a - 1 : ℤ) : ℤ_[2]) * (((N_c : ℤ_[2]) - (N_w : ℤ_[2])) - (c : ℤ_[2]) * ((N_1 : ℤ_[2]) - (N_w : ℤ_[2])))) := by
      have hcomb : ((a - 1 : ℤ) : ℤ_[2]) * (((N_c : ℤ_[2]) - (N_w : ℤ_[2])) -
          (c : ℤ_[2]) * ((N_1 : ℤ_[2]) - (N_w : ℤ_[2]))) =
          ((phiDefect a b ha hb (w + (c : ℤ_[2]) * (a : ℤ_[2]) ^ o) + ((a - 1 : ℤ) : ℤ_[2]) * (N_c : ℤ_[2])) -
            (phiDefect a b ha hb w + ((a - 1 : ℤ) : ℤ_[2]) * (N_w : ℤ_[2]))) -
          (c : ℤ_[2]) * ((phiDefect a b ha hb (w + (a : ℤ_[2]) ^ o) + ((a - 1 : ℤ) : ℤ_[2]) * (N_1 : ℤ_[2])) -
            (phiDefect a b ha hb w + ((a - 1 : ℤ) : ℤ_[2]) * (N_w : ℤ_[2]))) -
          ((phiDefect a b ha hb (w + (c : ℤ_[2]) * (a : ℤ_[2]) ^ o) - phiDefect a b ha hb w) -
            (c : ℤ_[2]) * (phiDefect a b ha hb (w + (a : ℤ_[2]) ^ o) - phiDefect a b ha hb w)) := by ring
      rw [hcomb]
      exact dvd_sub (dvd_sub (dvd_sub hgc_nat hgw_nat) (dvd_mul_of_dvd_right (dvd_sub hg1_nat hgw_nat) _)) hdvd_Δ
    -- Cancel `2^v * u` to get `8 ∣ ((N_c - N_w) - c * (N_1 - N_w))` in `ℤ`, contradicting `hcN_ne`!
    rw [hfacP, pow_add] at hd_num
    have h2v_ne : (2 : ℤ_[2]) ^ v ≠ 0 := pow_ne_zero v two_ne_zero_padic
    have hd8_u : (2 : ℤ_[2]) ^ 3 ∣ ((u : ℤ_[2]) * (((N_c : ℤ_[2]) - (N_w : ℤ_[2])) -
        (c : ℤ_[2]) * ((N_1 : ℤ_[2]) - (N_w : ℤ_[2])))) := by
      rcases hd_num with ⟨q, hq⟩
      refine ⟨q, mul_left_cancel₀ h2v_ne ?_⟩
      linear_combination hq
    have hd8 : (2 : ℤ_[2]) ^ 3 ∣ (((N_c : ℤ_[2]) - (N_w : ℤ_[2])) -
        (c : ℤ_[2]) * ((N_1 : ℤ_[2]) - (N_w : ℤ_[2]))) :=
      (isUnit_odd_intCast_b8 hu).dvd_mul_left.mp hd8_u
    have hd8_Z : (8 : ℤ) ∣ (((N_c : ℤ) - (N_w : ℤ)) - c * ((N_1 : ℤ) - (N_w : ℤ))) := by
      set z : ℤ := ((N_c : ℤ) - (N_w : ℤ)) - c * ((N_1 : ℤ) - (N_w : ℤ))
      have hcast : (z : ℤ_[2]) =
          ((N_c : ℤ_[2]) - (N_w : ℤ_[2])) - (c : ℤ_[2]) * ((N_1 : ℤ_[2]) - (N_w : ℤ_[2])) := by
        dsimp only [z]; push_cast; rfl
      rw [← hcast, show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by rfl] at hd8
      have hZ := (p_pow_dvd_intCast_iff (p := 2) 3 z).mp hd8
      have h8 : (8 : ℕ) ∣ z.natAbs := by simpa using hZ
      have h8Z : ((8 : ℕ) : ℤ) ∣ z := Int.natCast_dvd.mpr h8
      simpa [z] using h8Z
    rcases hc_mod8 with ⟨qc, hqc⟩
    have hd8_cN : (8 : ℤ) ∣ (((N_c : ℤ) - (N_w : ℤ)) - (cN : ℤ) * ((N_1 : ℤ) - (N_w : ℤ))) := by
      have hrew : ((N_c : ℤ) - (N_w : ℤ)) - (cN : ℤ) * ((N_1 : ℤ) - (N_w : ℤ)) =
          (((N_c : ℤ) - (N_w : ℤ)) - c * ((N_1 : ℤ) - (N_w : ℤ))) + 8 * (qc * ((N_1 : ℤ) - (N_w : ℤ))) := by
        linear_combination ((N_1 : ℤ) - (N_w : ℤ)) * hqc
      rw [hrew]; exact dvd_add hd8_Z (dvd_mul_right 8 _)
    have hNw_lt : N_w < 8 := Nat.mod_lt _ (by decide)
    have hN1_lt : N_1 < 8 := Nat.mod_lt _ (by decide)
    have hNc_lt : N_c < 8 := Nat.mod_lt _ (by decide)
    have hmod_zero : ((N_c + 8 - N_w) % 8 + 8 - (cN * ((N_1 + 8 - N_w) % 8)) % 8) % 8 = 0 := by
      rcases hd8_cN with ⟨q, hq⟩
      have hZ1 : ((N_c + 8 - N_w : ℕ) : ℤ) = (N_c : ℤ) + 8 - (N_w : ℤ) := by omega
      have hZ2 : ((N_1 + 8 - N_w : ℕ) : ℤ) = (N_1 : ℤ) + 8 - (N_w : ℤ) := by omega
      have h1 : (((N_c + 8 - N_w) % 8 : ℕ) : ℤ) ≡ (N_c : ℤ) - (N_w : ℤ) [ZMOD 8] := by
        rw [Int.modEq_iff_dvd]
        have : (N_c + 8 - N_w) = (N_c + 8 - N_w) % 8 + 8 * ((N_c + 8 - N_w) / 8) := by omega
        exact ⟨((N_c + 8 - N_w) / 8 : ℤ) - 1, by omega⟩
      have h2 : (((N_1 + 8 - N_w) % 8 : ℕ) : ℤ) ≡ (N_1 : ℤ) - (N_w : ℤ) [ZMOD 8] := by
        rw [Int.modEq_iff_dvd]
        have : (N_1 + 8 - N_w) = (N_1 + 8 - N_w) % 8 + 8 * ((N_1 + 8 - N_w) / 8) := by omega
        exact ⟨((N_1 + 8 - N_w) / 8 : ℤ) - 1, by omega⟩
      have h3 : (((cN * ((N_1 + 8 - N_w) % 8)) % 8 : ℕ) : ℤ) ≡ (cN : ℤ) * ((N_1 : ℤ) - (N_w : ℤ)) [ZMOD 8] := by
        have hstep := (Int.ModEq.refl (cN : ℤ)).mul h2
        have hrem : (((cN * ((N_1 + 8 - N_w) % 8)) % 8 : ℕ) : ℤ) ≡
            (cN : ℤ) * (((N_1 + 8 - N_w) % 8 : ℕ) : ℤ) [ZMOD 8] := by
          rw [Int.modEq_iff_dvd]
          set M := cN * ((N_1 + 8 - N_w) % 8)
          have hM : M = M % 8 + 8 * (M / 8) := by omega
          have hMZ : (M : ℤ) = ((M % 8 : ℕ) : ℤ) + 8 * ((M / 8 : ℕ) : ℤ) := by exact_mod_cast hM
          have hM_mul : (M : ℤ) = (cN : ℤ) * (((N_1 + 8 - N_w) % 8 : ℕ) : ℤ) := by
            dsimp only [M]; push_cast; rfl
          exact ⟨((M / 8 : ℕ) : ℤ), by linarith⟩
        exact hrem.trans hstep
      have hsub := h1.sub h3
      have hzero : ((N_c : ℤ) - (N_w : ℤ)) - (cN : ℤ) * ((N_1 : ℤ) - (N_w : ℤ)) ≡ 0 [ZMOD 8] := by
        rw [Int.modEq_iff_dvd]; exact ⟨-q, by linarith⟩
      have htot := hsub.trans hzero
      rw [Int.modEq_iff_dvd] at htot
      rcases htot with ⟨t, ht⟩
      have hlt_a : (N_c + 8 - N_w) % 8 < 8 := Nat.mod_lt _ (by decide)
      have hlt_b : (cN * ((N_1 + 8 - N_w) % 8)) % 8 < 8 := Nat.mod_lt _ (by decide)
      omega
    exact hcN_ne hmod_zero
  -- Convert `¬ (2^{v+3} ∣ Δ_Z)` to `‖Δ_Z‖ ≥ (1/2)^{v+2} = ‖a - 1‖ / 4`!
  have h2n : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
    change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2
    rw [PadicInt.norm_p]; norm_num
  have hnorm_Δ_ge : (1 / 2 : ℝ) ^ (v + 2) ≤ ‖Δ_Z‖ := by
    by_contra hlt
    push Not at hlt
    have hlt_zpow : ‖Δ_Z‖ < (2 : ℝ) ^ (-((v + 2 : ℕ) : ℤ)) := by
      have hpeq : (1 / 2 : ℝ) ^ (v + 2) = (2 : ℝ) ^ (-((v + 2 : ℕ) : ℤ)) := by
        rw [one_div, inv_pow, zpow_neg, zpow_natCast]
      rwa [← hpeq]
    have hle_zpow : ‖Δ_Z‖ ≤ (2 : ℝ) ^ (-((v + 2 : ℕ) : ℤ) - 1) :=
      (PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one Δ_Z (-((v + 2 : ℕ) : ℤ))).mp hlt_zpow
    have hnorm_le : ‖Δ_Z‖ ≤ (2 : ℝ) ^ (-((v + 3 : ℕ) : ℤ)) := by
      have hexp : -((v + 2 : ℕ) : ℤ) - 1 = -((v + 3 : ℕ) : ℤ) := by push_cast; ring
      rwa [← hexp]
    have hmem : Δ_Z ∈ Ideal.span {(2 : ℤ_[2]) ^ (v + 3)} :=
      (PadicInt.norm_le_pow_iff_mem_span_pow Δ_Z (v + 3)).mp hnorm_le
    rw [Ideal.mem_span_singleton] at hmem
    exact hndvd hmem
  -- Bridge `‖Δ_Z‖` to the difference quotient norm (since `b` and `c` are `2`-adic units!)
  have hQ_rel :
      (((b : ℤ_[2]) : ℚ_[2]) * ((c : ℤ_[2]) : ℚ_[2])) *
        ((((affPhi a b ha hb (x + (c : ℤ_[2]) * (2 : ℤ_[2]) ^ r) - affPhi a b ha hb x : ℤ_[2]) : ℚ_[2]) /
            (((c : ℤ_[2]) * (2 : ℤ_[2]) ^ r : ℤ_[2]) : ℚ_[2])) -
          (((affPhi a b ha hb (x + (2 : ℤ_[2]) ^ r) - affPhi a b ha hb x : ℤ_[2]) : ℚ_[2]) /
            ((2 : ℤ_[2]) ^ r : ℚ_[2]))) = (Δ_Z : ℚ_[2]) := by
    have hc_ne : ((c : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
      have h1 : ‖((c : ℤ_[2]) : ℚ_[2])‖ = 1 := by
        rw [← PadicInt.norm_def]; exact norm_odd_intCast_b8 hc_odd
      exact norm_pos_iff.mp (by linarith)
    have h2r_ne : (((2 : ℤ_[2]) ^ r : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
      push_cast
      have h2ne : ((2 : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
        have : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
        rw [this]; norm_num
      exact pow_ne_zero r h2ne
    have hZc := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hcoc_c
    have hZ1 := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hcoc_1
    simp only [PadicInt.coe_mul, PadicInt.coe_sub] at hZc hZ1 ⊢
    rw [hZc, hZ1]
    dsimp only [Δ_Z, w, o]
    simp only [PadicInt.coe_mul, PadicInt.coe_sub]
    have hc_ne' : (c : ℚ_[2]) ≠ 0 := by simpa using hc_ne
    have h2r_ne' : (2 : ℚ_[2]) ^ r ≠ 0 := by simp
    push_cast
    field_simp [hc_ne', h2r_ne']
  have hnorm_bc : ‖(((b : ℤ_[2]) : ℚ_[2]) * ((c : ℤ_[2]) : ℚ_[2]))‖ = 1 := by
    rw [norm_mul, ← PadicInt.norm_def, ← PadicInt.norm_def,
      norm_odd_intCast_b8 hb, norm_odd_intCast_b8 hc_odd, mul_one]
  have hnorm_eq :
      ‖(((affPhi a b ha hb (x + (c : ℤ_[2]) * (2 : ℤ_[2]) ^ r) - affPhi a b ha hb x : ℤ_[2]) : ℚ_[2]) /
          (((c : ℤ_[2]) * (2 : ℤ_[2]) ^ r : ℤ_[2]) : ℚ_[2])) -
        (((affPhi a b ha hb (x + (2 : ℤ_[2]) ^ r) - affPhi a b ha hb x : ℤ_[2]) : ℚ_[2]) /
          ((2 : ℤ_[2]) ^ r : ℚ_[2]))‖ = ‖Δ_Z‖ := by
    have h1 := congrArg norm hQ_rel
    rw [norm_mul, hnorm_bc, one_mul, ← PadicInt.norm_def] at h1
    exact h1
  have hnorm_am1_div4 : ‖((a - 1 : ℤ) : ℤ_[2])‖ / 4 = (1 / 2 : ℝ) ^ (v + 2) := by
    have hfacP : ((a - 1 : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) ^ v * (u : ℤ_[2]) := by exact_mod_cast hfac
    rw [hfacP, norm_mul, norm_pow, h2n, norm_odd_intCast_b8 hu, mul_one, pow_add]
    norm_num; ring
  rw [hnorm_eq, hnorm_am1_div4]
  exact hnorm_Δ_ge

/-- **Sharp Minimality of the `3` Test Directions `{-1, 3, 5}` on Collatz `(a = 3, b = 1)` (`[IZ3A]`)**:
EVERY 2-element subset of `{-1, 3, 5}` (`{-1, 3}`, `{-1, 5}`, `{3, 5}`) has an explicit residue
`u ∈ {0..7}` where BOTH test directions tie with `c = 1` modulo `8`! -/
theorem collatz_Phi_three_directions_sharp_minimality :
    (∃ u < 8, ∀ c ∈ ([7, 3] : List ℕ),
      let d1 := (affThreeStepNat 3 1 ((u + 1) % 8) + 8 - affThreeStepNat 3 1 u) % 8
      let dc := (affThreeStepNat 3 1 ((u + c) % 8) + 8 - affThreeStepNat 3 1 u) % 8
      (dc + 8 - (c * d1) % 8) % 8 = 0) ∧
    (∃ u < 8, ∀ c ∈ ([7, 5] : List ℕ),
      let d1 := (affThreeStepNat 3 1 ((u + 1) % 8) + 8 - affThreeStepNat 3 1 u) % 8
      let dc := (affThreeStepNat 3 1 ((u + c) % 8) + 8 - affThreeStepNat 3 1 u) % 8
      (dc + 8 - (c * d1) % 8) % 8 = 0) ∧
    (∃ u < 8, ∀ c ∈ ([3, 5] : List ℕ),
      let d1 := (affThreeStepNat 3 1 ((u + 1) % 8) + 8 - affThreeStepNat 3 1 u) % 8
      let dc := (affThreeStepNat 3 1 ((u + c) % 8) + 8 - affThreeStepNat 3 1 u) % 8
      (dc + 8 - (c * d1) % 8) % 8 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Check witness in `0..7`
    have hex : (List.range 8).any (fun u =>
        ([7, 3] : List ℕ).all fun c =>
          let d1 := (affThreeStepNat 3 1 ((u + 1) % 8) + 8 - affThreeStepNat 3 1 u) % 8
          let dc := (affThreeStepNat 3 1 ((u + c) % 8) + 8 - affThreeStepNat 3 1 u) % 8
          (dc + 8 - (c * d1) % 8) % 8 == 0) = true := by decide
    simp only [List.any_eq_true, List.mem_range, List.all_eq_true, beq_iff_eq] at hex
    exact hex
  · have hex : (List.range 8).any (fun u =>
        ([7, 5] : List ℕ).all fun c =>
          let d1 := (affThreeStepNat 3 1 ((u + 1) % 8) + 8 - affThreeStepNat 3 1 u) % 8
          let dc := (affThreeStepNat 3 1 ((u + c) % 8) + 8 - affThreeStepNat 3 1 u) % 8
          (dc + 8 - (c * d1) % 8) % 8 == 0) = true := by decide
    simp only [List.any_eq_true, List.mem_range, List.all_eq_true, beq_iff_eq] at hex
    exact hex
  · have hex : (List.range 8).any (fun u =>
        ([3, 5] : List ℕ).all fun c =>
          let d1 := (affThreeStepNat 3 1 ((u + 1) % 8) + 8 - affThreeStepNat 3 1 u) % 8
          let dc := (affThreeStepNat 3 1 ((u + c) % 8) + 8 - affThreeStepNat 3 1 u) % 8
          (dc + 8 - (c * d1) % 8) % 8 == 0) = true := by decide
    simp only [List.any_eq_true, List.mem_range, List.all_eq_true, beq_iff_eq] at hex
    exact hex

end FourDirectionQuantitativeJump

/-!
## §3. Additive `S`-Finite Adelic Logarithmic Potential & Hölder-Weighted `(log n)^β` Sub-Power Obstructions Up to Sharp `(1 - ε) log_2 n` Horizon
-/

section LogAndHolderSAdelicBarriers

/-- **Additive `S`-Finite Adelic Logarithmic Potential Obstruction Up to Sharp `(1 - ε) log_2 n`**:
for ANY finite prime family `P : ι → ℕ`, ANY `S`-adelic potential `g : (∀ i, ℤ_[P i]) → ℝ` continuous
ONLY at `fun _ => (-1)` (NO positivity, NO Lipschitz, arbitrary poles/discontinuities everywhere else!),
ANY slope `p / q < 1`, and ANY horizon `H` with `∀ n ≥ 2, 2 ^ (q * H n) ≤ n ^ p`:
there exist arbitrarily large `n ≥ N` (`2 ≤ n`) such that for EVERY `1 ≤ j ≤ H n`:
**`Real.log (n : ℝ) + g (fun i => (n : ℤ_[P i])) < Real.log (compIter j n : ℝ) + g (fun i => (compIter j n : ℤ_[P i]))`**! -/
theorem no_singular_S_adelic_additive_log_lyapunov_sharp_sublog_horizon
    {ι : Type*} [Fintype ι] (P : ι → ℕ) [∀ i, Fact (Nat.Prime (P i))]
    (g : (∀ i, ℤ_[P i]) → ℝ)
    (hg_cont : ContinuousAt g (fun _ => (-1 : ℤ_[P _])))
    {p q : ℕ} (hpq : p < q)
    (H : ℕ → ℕ) (hH : ∀ n : ℕ, 2 ≤ n → 2 ^ (q * H n) ≤ n ^ p) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ H n →
        Real.log (n : ℝ) + g (fun i => (n : ℤ_[P i])) <
          Real.log (compIter j n : ℝ) + g (fun i => (compIter j n : ℤ_[P i])) := by
  intro N
  have hW_cont : ContinuousAt (fun z => Real.exp (g z)) (fun _ => (-1 : ℤ_[P _])) :=
    (Real.continuous_exp.continuousAt).comp hg_cont
  have hW_pos : 0 < Real.exp (g (fun _ => (-1 : ℤ_[P _]))) := Real.exp_pos _
  obtain ⟨n, hnN, _, hstrict⟩ :=
    no_singular_S_adelic_rpow_lyapunov_sharp_sublog_horizon P (fun z => Real.exp (g z))
      hW_cont hW_pos (α := 1) one_pos hpq H hH (max N 2)
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hnN
  refine ⟨n, le_trans (le_max_left N 2) hnN, hn2, ?_⟩
  intro j hj1 hjH
  have hlt := hstrict j hj1 hjH
  simp only [Real.rpow_one] at hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < (compIter j n : ℝ) := by
    have hci_pos : 0 < compIter j n := by
      have hstep_pos : ∀ m : ℕ, 0 < m → 0 < compStep m := fun m hm => by
        unfold compStep; split_ifs <;> omega
      clear hlt hj1 hjH
      induction j with
      | zero => simpa using (by omega : 0 < n)
      | succ k ih => rw [compIter_succ']; exact hstep_pos _ ih
    exact_mod_cast hci_pos
  have hlog_lt := Real.log_lt_log (mul_pos (Real.exp_pos _) hn_pos) hlt
  rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hn_pos),
    Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hm_pos),
    Real.log_exp, Real.log_exp] at hlog_lt
  linarith

private theorem compIter_odd_mul_two_pow_sub_one_b8 (M K j : ℕ) (hM : M % 2 = 1) (hj : j ≤ K) :
    compIter j (M * 2 ^ K - 1) = 3 ^ j * M * 2 ^ (K - j) - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjK : j < K := by omega
    rw [compIter_succ', ih (le_of_lt hjK)]
    have hpow : 2 ^ (K - j) = 2 * 2 ^ (K - (j + 1)) := by
      have : K - j = (K - (j + 1)) + 1 := by omega
      rw [this, pow_succ']
    have hpos : 1 ≤ 3 ^ j * M * 2 ^ (K - (j + 1)) :=
      Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow j 3 (by decide)) (by omega)) (Nat.two_pow_pos _)
    have hEq2 : 3 ^ j * M * 2 ^ (K - j) = 2 * (3 ^ j * M * 2 ^ (K - (j + 1))) := by
      rw [hpow]; ring
    have hEq : 3 ^ (j + 1) * M * 2 ^ (K - (j + 1)) = 3 * (3 ^ j * M * 2 ^ (K - (j + 1))) := by
      rw [pow_succ']; ring
    have hodd : (3 ^ j * M * 2 ^ (K - j) - 1) % 2 = 1 := by omega
    rw [compStep_odd hodd]
    have h1 : 3 * (3 ^ j * M * 2 ^ (K - j) - 1) + 1 =
        2 * (3 ^ (j + 1) * M * 2 ^ (K - (j + 1)) - 1) := by omega
    rw [h1, Nat.mul_div_right _ (by decide)]

private theorem three_pow_ge_three_mul_two_pow_sub_one_b8 {j : ℕ} (hj : 1 ≤ j) :
    3 * 2 ^ (j - 1) ≤ 3 ^ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => norm_num
    | succ j' =>
      have hih := ih (by omega)
      have h1 : j' + 1 + 1 - 1 = (j' + 1 - 1) + 1 := by omega
      rw [h1, pow_succ, pow_succ]
      calc 3 * (2 ^ (j' + 1 - 1) * 2) = (3 * 2 ^ (j' + 1 - 1)) * 2 := by ring
        _ ≤ 3 ^ (j' + 1) * 2 := Nat.mul_le_mul_right 2 hih
        _ ≤ 3 ^ (j' + 1) * 3 := Nat.mul_le_mul_left _ (by decide)

private theorem padicInt_norm_natCast_le_b8 {p : ℕ} [Fact (Nat.Prime p)] {r m : ℕ}
    (hdvd : p ^ r ∣ m) : ‖(m : ℤ_[p])‖ ≤ (1 / 2 : ℝ) ^ r := by
  rcases hdvd with ⟨q, rfl⟩
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
  have hp_norm : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := PadicInt.norm_p
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).two_le
  have hinv_le : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp_ge2
  calc ‖(p : ℤ_[p])‖ ^ r * ‖(q : ℤ_[p])‖
      ≤ ‖(p : ℤ_[p])‖ ^ r * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
    _ = (p : ℝ)⁻¹ ^ r := by rw [mul_one, hp_norm]
    _ ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hinv_le r

private theorem one_add_rpow_linear_lower_b8 {β t : ℝ} (hβ : 0 < β) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + min 1 ((2 : ℝ) ^ β - 1) * t ≤ (1 + t) ^ β := by
  by_cases hβ1 : 1 ≤ β
  · have h1 : (1 + t) ^ (1 : ℝ) ≤ (1 + t) ^ β :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1
    rw [Real.rpow_one] at h1
    have hmin : min 1 ((2 : ℝ) ^ β - 1) ≤ 1 := min_le_left _ _
    have hmul : min 1 ((2 : ℝ) ^ β - 1) * t ≤ 1 * t := mul_le_mul_of_nonneg_right hmin ht0
    linarith
  · push Not at hβ1
    have hconc := Real.concaveOn_rpow (le_of_lt hβ) (le_of_lt hβ1)
    have hmem1 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
    have hmem2 : (2 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
    have hineq := hconc.2 hmem1 hmem2 (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at hineq
    have harg : 1 - t + t * 2 = 1 + t := by ring
    rw [harg] at hineq
    have hmin : min 1 ((2 : ℝ) ^ β - 1) ≤ (2 : ℝ) ^ β - 1 := min_le_right _ _
    have hmul : min 1 ((2 : ℝ) ^ β - 1) * t ≤ ((2 : ℝ) ^ β - 1) * t :=
      mul_le_mul_of_nonneg_right hmin ht0
    linarith

private theorem exists_exp_beats_linear_b8 {a B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → (r : ℝ) * a ^ r < B ∨ B ≤ 0 := by
  by_cases hB : B ≤ 0
  · exact ⟨0, fun _ _ => Or.inr hB⟩
  · push Not at hB
    set η : ℝ := a⁻¹ - 1
    have hη : 0 < η := by
      have : 1 < a⁻¹ := one_lt_inv₀ ha0 |>.mpr ha1
      dsimp only [η]; linarith
    -- For all `r ≥ 2`, `(1 + η)^r ≥ (r * (r - 1) / 2) * η^2` (4-line elementary induction!)
    have hquad : ∀ r : ℕ, 1 + (r : ℝ) * η + ((r : ℝ) * ((r : ℝ) - 1) / 2) * η ^ 2 ≤ (1 + η) ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ (1 + η) r, Nat.cast_succ]
        have hstep : (1 + (r : ℝ) * η + ((r : ℝ) * ((r : ℝ) - 1) / 2) * η ^ 2) * (1 + η) =
            (1 + ((r : ℝ) + 1) * η + (((r : ℝ) + 1) * ((r : ℝ) + 1 - 1) / 2) * η ^ 2) +
              ((r : ℝ) * ((r : ℝ) - 1) / 2) * η ^ 3 := by ring
        have h3nn : 0 ≤ ((r : ℝ) * ((r : ℝ) - 1) / 2) * η ^ 3 := by
          cases r with
          | zero => simp
          | succ r' =>
            have : (0 : ℝ) ≤ (r' : ℝ) := Nat.cast_nonneg r'
            have : (0 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            have hsub : ((r' + 1 : ℕ) : ℝ) - 1 = (r' : ℝ) := by push_cast; ring
            rw [hsub]; positivity
        have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + η)
        linarith
    obtain ⟨R0, hR0⟩ := exists_nat_gt (2 / (B * η ^ 2) + 2)
    refine ⟨max R0 2, fun r hr => Or.inl ?_⟩
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_trans (le_max_right R0 2) hr
    have hrR0 : (R0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_trans (le_max_left R0 2) hr
    have hrm1 : 2 / (B * η ^ 2) < (r : ℝ) - 1 := by linarith
    have hpow_inv : (1 + η) ^ r = (a ^ r)⁻¹ := by
      have : 1 + η = a⁻¹ := by dsimp only [η]; ring
      rw [this, inv_pow]
    have h1 : (r : ℝ) / B < (1 + η) ^ r := by
      have hlow := hquad r
      have hmul_pos : 0 < B * η ^ 2 := by positivity
      have hdiv : 2 < ((r : ℝ) - 1) * (B * η ^ 2) := (div_lt_iff₀ hmul_pos).mp hrm1
      have hmid : (r : ℝ) / B < ((r : ℝ) * ((r : ℝ) - 1) / 2) * η ^ 2 := by
        rw [div_lt_iff₀ hB]
        have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
        nlinarith
      have hnn1 : 0 ≤ 1 + (r : ℝ) * η := by positivity
      linarith
    rw [hpow_inv] at h1
    have har_pos : 0 < a ^ r := pow_pos ha0 r
    have h2 := mul_lt_mul_of_pos_right h1 har_pos
    rw [inv_mul_cancel₀ (ne_of_gt har_pos)] at h2
    have h3 := mul_lt_mul_of_pos_right h2 hB
    have hrew : (r : ℝ) / B * a ^ r * B = (r : ℝ) * a ^ r := by field_simp [ne_of_gt hB]
    linarith

private theorem holder_log_pow_combine_b8
    {W0 C ar A rr cβ log43 Wn Wj Ln Lj : ℝ}
    (hW0 : 0 < W0) (hC : 0 ≤ C) (har0 : 0 < ar) (hA : 0 < A) (hrr : 0 < rr)
    (hcβ : 0 < cβ) (hlog43 : 0 < log43) (hLn : 0 < Ln) (hLj : 0 < Lj)
    (har_small : ar < W0 / (2 * (C + 1)))
    (hrar_lt : rr * ar < W0 * cβ * log43 / (4 * (C + 1) * A))
    (hWn_le : Wn ≤ W0 + C * ar) (hWj_ge : W0 - C * ar ≤ Wj)
    (hpow_grow : (1 + cβ * (log43 / (A * rr))) * Ln < Lj) :
    Wn * Ln < Wj * Lj := by
  have hC1_pos : 0 < C + 1 := by linarith
  have hCar_lt : C * ar < W0 / 2 := by
    have h1 : C * ar ≤ (C + 1) * ar := by nlinarith
    have h2 : (C + 1) * ar < (C + 1) * (W0 / (2 * (C + 1))) := mul_lt_mul_of_pos_left har_small hC1_pos
    have h3 : (C + 1) * (W0 / (2 * (C + 1))) = W0 / 2 := by field_simp [ne_of_gt hC1_pos]
    linarith
  have hWj_pos : 0 < W0 - C * ar := by linarith
  have hstep1 : 2 * C * ar ≤ (W0 / 2) * (cβ * (log43 / (A * rr))) := by
    have h1 : (C + 1) * (rr * ar) < (C + 1) * (W0 * cβ * log43 / (4 * (C + 1) * A)) :=
      mul_lt_mul_of_pos_left hrar_lt hC1_pos
    have h1r : (C + 1) * (W0 * cβ * log43 / (4 * (C + 1) * A)) = W0 * cβ * log43 / (4 * A) := by
      field_simp [ne_of_gt hC1_pos, ne_of_gt hA]
    have h2 : 2 * A * ((C + 1) * (rr * ar)) < 2 * A * (W0 * cβ * log43 / (4 * A)) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith : 0 < 2 * A)
    have h2r : 2 * A * (W0 * cβ * log43 / (4 * A)) = (W0 / 2) * cβ * log43 := by
      field_simp [ne_of_gt hA]; ring
    have h3 : (2 * C * ar) * (A * rr) ≤ 2 * A * ((C + 1) * (rr * ar)) := by
      have hle : C * ar ≤ (C + 1) * ar := by nlinarith
      have hArr : 0 < 2 * A * rr := by positivity
      calc (2 * C * ar) * (A * rr) = (2 * A * rr) * (C * ar) := by ring
        _ ≤ (2 * A * rr) * ((C + 1) * ar) := mul_le_mul_of_nonneg_left hle (le_of_lt hArr)
        _ = 2 * A * ((C + 1) * (rr * ar)) := by ring
    have h4 : (2 * C * ar) * (A * rr) < (W0 / 2) * cβ * log43 := by linarith
    have hdiv := (lt_div_iff₀ (mul_pos hA hrr)).mpr h4
    have hrew : (W0 / 2) * cβ * log43 / (A * rr) = (W0 / 2) * (cβ * (log43 / (A * rr))) := by ring
    linarith
  have hterm : (W0 / 2) * (cβ * (log43 / (A * rr))) ≤ (W0 - C * ar) * (cβ * (log43 / (A * rr))) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hkey : W0 + C * ar ≤ (W0 - C * ar) * (1 + cβ * (log43 / (A * rr))) := by linarith
  calc Wn * Ln
      ≤ (W0 + C * ar) * Ln := mul_le_mul_of_nonneg_right hWn_le (le_of_lt hLn)
    _ ≤ ((W0 - C * ar) * (1 + cβ * (log43 / (A * rr)))) * Ln := mul_le_mul_of_nonneg_right hkey (le_of_lt hLn)
    _ = (W0 - C * ar) * ((1 + cβ * (log43 / (A * rr))) * Ln) := by ring
    _ < (W0 - C * ar) * Lj := mul_lt_mul_of_pos_left hpow_grow hWj_pos
    _ ≤ Wj * Lj := mul_le_mul_of_nonneg_right hWj_ge (le_of_lt hLj)

/-- **Hölder-Weighted Sub-Power `(log n)^β` `S`-Finite Adelic Lyapunov Obstruction Up to Sharp `(1 - ε) log_2 n`**:
for ANY finite prime family `P : ι → ℕ`, ANY `θ`-Hölder (`θ > 0`) `S`-adelic weight `W : (∀ i, ℤ_[P i]) → ℝ`
at `L := fun _ => (-1)` with `0 < W L` (may have arbitrary poles/discontinuities outside any small ball
around `L`!), ANY log-exponent `β > 0` (`(log n)^β` for ALL `β > 0`, incl. `log n`, `√(log n)`!),
ANY rational slope `p / q < 1`, and ANY horizon `H` with `∀ n ≥ 2, 2 ^ (q * H n) ≤ n ^ p`:
there exist arbitrarily large `n ≥ N` (`2 ≤ n`) such that for EVERY `1 ≤ j ≤ H n`:
**`W (fun i => (n : ℤ_[P i])) * (Real.log (n : ℝ)) ^ β < W (fun i => (compIter j n : ℤ_[P i])) * (Real.log (compIter j n : ℝ)) ^ β`**! -/
theorem no_holder_S_adelic_log_pow_lyapunov_sharp_sublog_horizon
    {ι : Type*} [Fintype ι] (P : ι → ℕ) [∀ i, Fact (Nat.Prime (P i))]
    (W : (∀ i, ℤ_[P i]) → ℝ)
    {C δ₀ θ β : ℝ} (hC : 0 ≤ C) (hδ₀ : 0 < δ₀) (hθ : 0 < θ) (hβ : 0 < β)
    (hW_pos : 0 < W (fun _ => (-1 : ℤ_[P _])))
    (hW_holder : ∀ z : ∀ i, ℤ_[P i], dist z (fun _ => (-1 : ℤ_[P _])) < δ₀ →
      |W z - W (fun _ => (-1 : ℤ_[P _]))| ≤ C * (dist z (fun _ => (-1 : ℤ_[P _]))) ^ θ)
    {p q : ℕ} (hpq : p < q)
    (H : ℕ → ℕ) (hH : ∀ n : ℕ, 2 ≤ n → 2 ^ (q * H n) ≤ n ^ p) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ H n →
        W (fun i => (n : ℤ_[P i])) * (Real.log (n : ℝ)) ^ β <
          W (fun i => (compIter j n : ℤ_[P i])) * (Real.log (compIter j n : ℝ)) ^ β := by
  intro N
  set L : ∀ i, ℤ_[P i] := fun _ => (-1 : ℤ_[P _])
  set W0 : ℝ := W L
  set Q : ℕ := ∏ i : ι, if P i = 2 then 1 else P i
  have hQ_odd : Q % 2 = 1 := by
    suffices hodd : Odd Q by rcases hodd with ⟨k, hk⟩; omega
    dsimp only [Q]
    refine Finset.prod_induction (fun i => if P i = 2 then 1 else P i) Odd
      (fun _ _ ha hb => ha.mul hb) odd_one fun i _ => ?_
    by_cases h2 : P i = 2
    · simp [h2]
    · simp only [h2, ↓reduceIte]; exact (Fact.out : Nat.Prime (P i)).odd_of_ne_two h2
  have hQ_pos : 1 ≤ Q := by omega
  have hP_dvd_Q : ∀ i : ι, P i ≠ 2 → P i ∣ Q := fun i hne => by
    have hd := Finset.dvd_prod_of_mem (fun j : ι => if P j = 2 then 1 else P j) (Finset.mem_univ i)
    simpa [hne] using hd
  -- Linear upper coefficient `A > 0` such that `Real.log n_r < A * r` for all `r ≥ 1`
  set A : ℝ := (((q + p * Q + 1 + Q + 2 : ℕ) : ℝ)) * Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  set cβ : ℝ := min 1 ((2 : ℝ) ^ β - 1)
  have hcβ_pos : 0 < cβ := by
    dsimp only [cβ]
    refine lt_min one_pos ?_
    have : (1 : ℝ) < (2 : ℝ) ^ β := Real.one_lt_rpow (by norm_num) hβ
    linarith
  set a : ℝ := (1 / 2 : ℝ) ^ θ
  have ha0 : 0 < a := Real.rpow_pos_of_pos (by norm_num) θ
  have ha1 : a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hθ
  set B_goal : ℝ := (W0 * cβ * Real.log (4 / 3 : ℝ)) / (4 * (C + 1) * A)
  have hB_pos : 0 < B_goal := by dsimp only [B_goal]; positivity
  obtain ⟨R1, hR1⟩ := exists_exp_beats_linear_b8 (B := B_goal) ha0 ha1
  obtain ⟨R2, hR2⟩ : ∃ R2 : ℕ, (1 / 2 : ℝ) ^ R2 < δ₀ :=
    exists_pow_lt_of_lt_one hδ₀ (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨R3, hR3⟩ : ∃ R3 : ℕ, a ^ R3 < W0 / (2 * (C + 1)) :=
    exists_pow_lt_of_lt_one (by positivity) ha1
  set r : ℕ := max (max (max R1 R2) (max R3 (N + 2))) 2
  have hr_ge1 : 1 ≤ r := by omega
  have hr_ge2 : 2 ≤ r := le_max_right _ _
  have hr_R1 : R1 ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hr_R2 : R2 ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hr_R3 : R3 ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hr_N : N + 2 ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hhalf_lt : (1 / 2 : ℝ) ^ r < δ₀ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr_R2) hR2
  have har_small : a ^ r < W0 / (2 * (C + 1)) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (le_of_lt ha0) (le_of_lt ha1) hr_R3) hR3
  have hrar_lt : (r : ℝ) * a ^ r < B_goal := by
    rcases hR1 r hr_R1 with hlt | hle
    · exact hlt
    · linarith
  -- Construct `K, M, n` identically to Batch 6!
  set K : ℕ := r * (q + p * Q + 1) + 2
  have hK_ge_r : r ≤ K := by
    dsimp only [K]; have : r * 1 ≤ r * (q + p * Q + 1) := Nat.mul_le_mul_left r (by omega); omega
  set M : ℕ := Q ^ r
  have hM_odd : M % 2 = 1 := Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr hQ_odd))
  have hM_pos : 1 ≤ M := by omega
  have h2K_ge4 : 4 ≤ 2 ^ K := by
    have hK2 : 2 ≤ K := by dsimp only [K]; omega
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK2
  set n : ℕ := M * 2 ^ K - 1
  have hn_ge3 : 3 ≤ n := by
    have : 4 ≤ M * 2 ^ K := by
      calc 4 = 1 * 4 := by ring
        _ ≤ M * 2 ^ K := Nat.mul_le_mul hM_pos h2K_ge4
    dsimp only [n]; omega
  have hn_ge_N : N ≤ n := by
    have h2r : r < 2 ^ r := Nat.lt_two_pow_self
    have h2K : 2 ^ r ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK_ge_r
    have hM2K : 2 ^ K ≤ M * 2 ^ K := Nat.le_mul_of_pos_left _ hM_pos
    dsimp only [n]; omega
  -- Upper bound `n < 2^(K + r*Q)` and horizon bound `H n + r ≤ K`
  have hQ_lt : Q < 2 ^ Q := Nat.lt_two_pow_self
  have hM_lt : M < 2 ^ (r * Q) := by
    dsimp only [M]
    calc Q ^ r < (2 ^ Q) ^ r := Nat.pow_lt_pow_left hQ_lt (by omega)
      _ = 2 ^ (r * Q) := by rw [← pow_mul, mul_comm]
  have hn_lt_pow : n < 2 ^ (K + r * Q) := by
    dsimp only [n]
    calc M * 2 ^ K - 1 < M * 2 ^ K := by
          have : 1 ≤ M * 2 ^ K := Nat.mul_pos hM_pos (Nat.two_pow_pos K)
          omega
      _ < 2 ^ (r * Q) * 2 ^ K := Nat.mul_lt_mul_of_pos_right hM_lt (Nat.two_pow_pos K)
      _ = 2 ^ (K + r * Q) := by rw [← pow_add, add_comm]
  have hH_le : H n + r ≤ K := by
    have hexp_lt : p * (K + r * Q) < q * (K - r) := by
      have hsub : q * (K - r) = q * K - q * r := Nat.mul_sub_left_distrib q K r
      have hqr_le : q * r ≤ q * K := Nat.mul_le_mul_left q hK_ge_r
      have hK_eq : K = r * q + r * (p * Q) + r + 2 := by dsimp only [K]; ring
      have hqK_ge : (p + 1) * K ≤ q * K := Nat.mul_le_mul_right K hpq
      have hadd_lt : p * (K + r * Q) + q * r < q * K := by
        calc p * (K + r * Q) + q * r = p * K + (r * q + r * (p * Q)) := by ring
          _ < p * K + (r * q + r * (p * Q) + r + 2) := by omega
          _ = (p + 1) * K := by rw [← hK_eq]; ring
          _ ≤ q * K := hqK_ge
      omega
    have h2H : 2 ^ (q * H n) < 2 ^ (q * (K - r)) := by
      calc 2 ^ (q * H n) ≤ n ^ p := hH n (by omega)
        _ ≤ (2 ^ (K + r * Q)) ^ p := Nat.pow_le_pow_left (le_of_lt hn_lt_pow) p
        _ = 2 ^ (p * (K + r * Q)) := by rw [← pow_mul, mul_comm]
        _ < 2 ^ (q * (K - r)) := Nat.pow_lt_pow_right (by decide) hexp_lt
    have hqH : q * H n < q * (K - r) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2H
    have hHlt : H n < K - r := Nat.lt_of_mul_lt_mul_left hqH
    omega
  -- Uniform Hölder bound on `W` along `0 ≤ j ≤ H n`: `|W(T^j n) - W0| ≤ C * a^r`!
  have hW_bound : ∀ j : ℕ, j ≤ H n → |W (fun i => (compIter j n : ℤ_[P i])) - W0| ≤ C * a ^ r := by
    intro j hj
    have htraj : compIter j n = 3 ^ j * M * 2 ^ (K - j) - 1 :=
      compIter_odd_mul_two_pow_sub_one_b8 M K j hM_odd (by omega)
    have hpos_prod : 1 ≤ 3 ^ j * M * 2 ^ (K - j) :=
      Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow j 3 (by decide)) hM_pos) (Nat.two_pow_pos _)
    have hdist_le : dist (fun i => (compIter j n : ℤ_[P i])) L ≤ (1 / 2 : ℝ) ^ r := by
      rw [dist_pi_le_iff (by positivity)]
      intro i
      rw [dist_eq_norm]
      have hsub_eq : (compIter j n : ℤ_[P i]) - L i =
          ((3 ^ j * M * 2 ^ (K - j) : ℕ) : ℤ_[P i]) := by
        dsimp only [L]; rw [htraj, sub_neg_eq_add]
        have hnat : (3 ^ j * M * 2 ^ (K - j) - 1) + 1 = 3 ^ j * M * 2 ^ (K - j) :=
          Nat.sub_add_cancel hpos_prod
        exact_mod_cast hnat
      rw [hsub_eq]
      have hdvd : (P i) ^ r ∣ 3 ^ j * M * 2 ^ (K - j) := by
        by_cases h2 : P i = 2
        · rw [h2]; exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hP_dvd_Q i h2) r) _) _
      exact padicInt_norm_natCast_le_b8 hdvd
    have hdist_lt : dist (fun i => (compIter j n : ℤ_[P i])) L < δ₀ :=
      lt_of_le_of_lt hdist_le hhalf_lt
    have hhol := hW_holder _ hdist_lt
    have hpow_le : (dist (fun i => (compIter j n : ℤ_[P i])) L) ^ θ ≤ a ^ r := by
      calc (dist (fun i => (compIter j n : ℤ_[P i])) L) ^ θ
          ≤ ((1 / 2 : ℝ) ^ r) ^ θ := Real.rpow_le_rpow dist_nonneg hdist_le (le_of_lt hθ)
        _ = ((1 / 2 : ℝ) ^ θ) ^ r := by
            rw [← Real.rpow_natCast (1 / 2 : ℝ) r, ← Real.rpow_mul (by norm_num), mul_comm,
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
        _ = a ^ r := rfl
    exact le_trans hhol (mul_le_mul_of_nonneg_left hpow_le hC)
  -- `Real.log n < A * r` and `Real.log (4 / 3) ≤ Real.log n` (since `n ≥ 3 > 4/3`)!
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn_ge : Real.log (4 / 3 : ℝ) ≤ Real.log (n : ℝ) := by
    apply Real.log_le_log (by norm_num)
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge3
    linarith
  have hlogn_lt : Real.log (n : ℝ) < A * (r : ℝ) := by
    have hn_R : (n : ℝ) < (2 : ℝ) ^ (K + r * Q) := by exact_mod_cast hn_lt_pow
    have h1 : Real.log (n : ℝ) < ((K + r * Q : ℕ) : ℝ) * Real.log 2 := by
      have := Real.log_lt_log (by positivity : (0 : ℝ) < (n : ℝ)) hn_R
      rwa [Real.log_pow] at this
    have h2 : K + r * Q ≤ r * (q + p * Q + 1 + Q + 2) := by
      dsimp only [K]
      have : 2 ≤ r * 2 := by omega
      have hrew : r * (q + p * Q + 1 + Q + 2) = r * (q + p * Q + 1) + r * Q + r * 2 := by ring
      omega
    have h2R : ((K + r * Q : ℕ) : ℝ) ≤ (r : ℝ) * ((q + p * Q + 1 + Q + 2 : ℕ) : ℝ) := by
      exact_mod_cast h2
    calc Real.log (n : ℝ) < ((K + r * Q : ℕ) : ℝ) * Real.log 2 := h1
      _ ≤ ((r : ℝ) * ((q + p * Q + 1 + Q + 2 : ℕ) : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right h2R (le_of_lt hlog2_pos)
      _ = A * (r : ℝ) := by dsimp only [A]; ring
  refine ⟨n, hn_ge_N, by omega, ?_⟩
  intro j hj1 hjH
  -- `4 * n ≤ 3 * compIter j n`
  have htraj : compIter j n = 3 ^ j * M * 2 ^ (K - j) - 1 :=
    compIter_odd_mul_two_pow_sub_one_b8 M K j hM_odd (by omega)
  have h4n_le : 4 * n ≤ 3 * compIter j n := by
    have h3j : 3 * 2 ^ (j - 1) ≤ 3 ^ j := three_pow_ge_three_mul_two_pow_sub_one_b8 hj1
    have hprod_ge : 3 * M * 2 ^ (K - 1) ≤ 3 ^ j * M * 2 ^ (K - j) := by
      have hpow_eq : 2 ^ (K - 1) = 2 ^ (j - 1) * 2 ^ (K - j) := by rw [← pow_add]; congr 1; omega
      calc 3 * M * 2 ^ (K - 1) = (3 * 2 ^ (j - 1)) * (M * 2 ^ (K - j)) := by rw [hpow_eq]; ring
        _ ≤ 3 ^ j * (M * 2 ^ (K - j)) := Nat.mul_le_mul_right _ h3j
        _ = 3 ^ j * M * 2 ^ (K - j) := by ring
    have h2K_eq : 2 ^ K = 2 * 2 ^ (K - 1) := by
      have : K = (K - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have h2cmp : 3 * (M * 2 ^ K) ≤ 2 * (3 ^ j * M * 2 ^ (K - j)) := by
      calc 3 * (M * 2 ^ K) = 2 * (3 * M * 2 ^ (K - 1)) := by rw [h2K_eq]; ring
        _ ≤ 2 * (3 ^ j * M * 2 ^ (K - j)) := Nat.mul_le_mul_left 2 hprod_ge
    have hpos1 : 1 ≤ M * 2 ^ K := by omega
    have hpos2 : 1 ≤ 3 ^ j * M * 2 ^ (K - j) := by omega
    rw [htraj]; dsimp only [n]; omega
  -- Log-power growth ratio `(log (T^j n) / log n)^β ≥ 1 + cβ * log(4/3) / (A * r)`!
  have hlogj_ge : Real.log (n : ℝ) + Real.log (4 / 3 : ℝ) ≤ Real.log (compIter j n : ℝ) := by
    have hmul_le : (4 / 3 : ℝ) * (n : ℝ) ≤ (compIter j n : ℝ) := by
      have hR : (4 : ℝ) * (n : ℝ) ≤ (3 : ℝ) * (compIter j n : ℝ) := by exact_mod_cast h4n_le
      linarith
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (4 / 3 : ℝ) * (n : ℝ)) hmul_le
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    linarith
  set t : ℝ := Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have ht1 : t ≤ 1 := (div_le_one hlogn_pos).mpr hlogn_ge
  have ht_gt : Real.log (4 / 3 : ℝ) / (A * (r : ℝ)) < t := by
    dsimp only [t]
    exact div_lt_div_of_pos_left hlog43_pos hlogn_pos hlogn_lt
  have hpow_grow : (1 + cβ * (Real.log (4 / 3 : ℝ) / (A * (r : ℝ)))) * (Real.log (n : ℝ)) ^ β <
      (Real.log (compIter j n : ℝ)) ^ β := by
    have h1 := one_add_rpow_linear_lower_b8 hβ ht0 ht1
    have h2 : (1 + t) ^ β * (Real.log (n : ℝ)) ^ β = (Real.log (n : ℝ) + Real.log (4 / 3 : ℝ)) ^ β := by
      rw [← Real.mul_rpow (by linarith) (le_of_lt hlogn_pos)]
      congr 1; dsimp only [t]; field_simp [ne_of_gt hlogn_pos]
    have h3 : (Real.log (n : ℝ) + Real.log (4 / 3 : ℝ)) ^ β ≤ (Real.log (compIter j n : ℝ)) ^ β :=
      Real.rpow_le_rpow (by positivity) hlogj_ge (le_of_lt hβ)
    have h4 : 1 + cβ * (Real.log (4 / 3 : ℝ) / (A * (r : ℝ))) < 1 + cβ * t := by
      have := mul_lt_mul_of_pos_left ht_gt hcβ_pos; linarith
    have hlogb_pos : 0 < (Real.log (n : ℝ)) ^ β := Real.rpow_pos_of_pos hlogn_pos β
    calc (1 + cβ * (Real.log (4 / 3 : ℝ) / (A * (r : ℝ)))) * (Real.log (n : ℝ)) ^ β
        < (1 + cβ * t) * (Real.log (n : ℝ)) ^ β := mul_lt_mul_of_pos_right h4 hlogb_pos
      _ ≤ (1 + t) ^ β * (Real.log (n : ℝ)) ^ β := mul_le_mul_of_nonneg_right h1 (le_of_lt hlogb_pos)
      _ = (Real.log (n : ℝ) + Real.log (4 / 3 : ℝ)) ^ β := h2
      _ ≤ (Real.log (compIter j n : ℝ)) ^ β := h3
  -- Combine with Hölder bounds `W(n) ≤ W0 + C*a^r`, `W(T^j n) ≥ W0 - C*a^r`!
  have hW0_n := hW_bound 0 (Nat.zero_le _)
  rw [compIter_zero] at hW0_n
  have hW0_j := hW_bound j hjH
  have hWn_le : W (fun i => (n : ℤ_[P i])) ≤ W0 + C * a ^ r := by linarith [(abs_le.mp hW0_n).2]
  have hWj_ge : W0 - C * a ^ r ≤ W (fun i => (compIter j n : ℤ_[P i])) := by
    linarith [(abs_le.mp hW0_j).1]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlogb_pos : 0 < (Real.log (n : ℝ)) ^ β := Real.rpow_pos_of_pos hlogn_pos β
  have hlogjb_pos : 0 < (Real.log (compIter j n : ℝ)) ^ β :=
    Real.rpow_pos_of_pos (by linarith) β
  exact holder_log_pow_combine_b8 hW_pos hC (pow_pos ha0 r) hA_pos hr_pos hcβ_pos hlog43_pos
    hlogb_pos hlogjb_pos har_small hrar_lt hWn_le hWj_ge hpow_grow

end LogAndHolderSAdelicBarriers

/-!
## §4. Unconditional Negative Level-Set Tower `S_d^-` Exponential Growth Sandwich (`2 ^ (d / 6) ≤ |S_d^-| ≤ 2 ^ d`)
-/

section NegLevelSetTowerExponentialGrowth

/-- Computable negative odd-only binary child map `u ↦ (2 ^ levelTreeExp (u % 9).toNat b * u - 1) / 3`. -/
def negLevelTreeChild (u : ℤ) (b : Bool) : ℤ :=
  ((2 : ℤ) ^ levelTreeExp (u % 9).toNat b * u - 1) / 3

/-- Depth-`m` leaf of the negative odd-only binary tree rooted at `-1 ∈ S_0^-`. -/
def negLevelTreeWord : ∀ {m : ℕ}, (Fin m → Bool) → ℤ
  | 0, _ => -1
  | _ + 1, w => negLevelTreeChild (negLevelTreeWord (fun i => w i.castSucc)) (w (Fin.last _))

private theorem negLevelTreeChild_spec {u : ℤ} (hu : u ≤ -1) (hodd : u % 2 = 1) (h3 : u % 3 ≠ 0) (b : Bool) :
    let a : ℕ := levelTreeExp (u % 9).toNat b
    let c : ℤ := negLevelTreeChild u b
    2 ≤ a ∧ a ≤ 7 ∧
    3 * c + 1 = (2 : ℤ) ^ a * u ∧
    c ≤ -5 ∧ c % 2 = 1 ∧ c % 3 ≠ 0 := by
  dsimp only
  have hmod9 : u % 9 = 1 ∨ u % 9 = 2 ∨ u % 9 = 4 ∨ u % 9 = 5 ∨ u % 9 = 7 ∨ u % 9 = 8 := by omega
  rcases hmod9 with h | h | h | h | h | h <;> cases b <;>
    simp only [negLevelTreeChild, levelTreeExp, h] <;> norm_num <;> omega

private theorem odd_part_unique_int_b8 {a1 a2 : ℕ} {u1 u2 : ℤ}
    (hu1 : u1 % 2 = 1) (hu2 : u2 % 2 = 1)
    (heq : (2 : ℤ) ^ a1 * u1 = (2 : ℤ) ^ a2 * u2) : a1 = a2 ∧ u1 = u2 := by
  induction a1 generalizing a2 with
  | zero =>
    cases a2 with
    | zero => simpa using heq
    | succ a2' =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq; omega
  | succ a1' ih =>
    cases a2 with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq; omega
    | succ a2' =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at heq
      have h1 : (2 : ℤ) ^ a1' * u1 = (2 : ℤ) ^ a2' * u2 := by omega
      obtain ⟨ha, hu⟩ := ih h1
      exact ⟨by omega, hu⟩

private theorem negLevelTreeChild_injective {u1 u2 : ℤ} {b1 b2 : Bool}
    (h1 : u1 ≤ -1 ∧ u1 % 2 = 1 ∧ u1 % 3 ≠ 0)
    (h2 : u2 ≤ -1 ∧ u2 % 2 = 1 ∧ u2 % 3 ≠ 0)
    (heq : negLevelTreeChild u1 b1 = negLevelTreeChild u2 b2) :
    u1 = u2 ∧ b1 = b2 := by
  have hs1 := negLevelTreeChild_spec h1.1 h1.2.1 h1.2.2 b1
  have hs2 := negLevelTreeChild_spec h2.1 h2.2.1 h2.2.2 b2
  have hpow : (2 : ℤ) ^ levelTreeExp (u1 % 9).toNat b1 * u1 =
      (2 : ℤ) ^ levelTreeExp (u2 % 9).toNat b2 * u2 := by
    rw [← hs1.2.2.1, ← hs2.2.2.1, heq]
  obtain ⟨hexp, hu⟩ := odd_part_unique_int_b8 h1.2.1 h2.2.1 hpow
  subst hu
  refine ⟨rfl, ?_⟩
  have hmod9 : u1 % 9 = 1 ∨ u1 % 9 = 2 ∨ u1 % 9 = 4 ∨ u1 % 9 = 5 ∨ u1 % 9 = 7 ∨ u1 % 9 = 8 := by
    omega
  rcases hmod9 with h | h | h | h | h | h <;> cases b1 <;> cases b2 <;>
    simp only [levelTreeExp, h] at hexp ⊢ <;> norm_num at hexp

private theorem bitFlipLevelSet_step_odd_child_b8 {d : ℕ} {u c : ℤ} {a : ℕ}
    (hu_mem : u ∈ bitFlipLevelSet d) (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hc_odd : c % 2 = 1)
    (h3c : 3 * c + 1 = (2 : ℤ) ^ a * u) :
    c ∈ bitFlipLevelSet (d + 6) := by
  rw [mem_bitFlipLevelSet_iff] at hu_mem ⊢
  rcases hu_mem with ⟨m0, hm0⟩
  -- First show `∀ k, ∃ mk : ℤ, 3^(d + k) * J(2^k * u) = mk` by induction on `k`!
  have hmul2 : ∀ k : ℕ, ∃ mk : ℤ,
      (3 : ℤ_[2]) ^ (d + k) * bitFlipInvolution ((2 : ℤ_[2]) ^ k * (u : ℤ_[2])) = (mk : ℤ_[2]) := by
    intro k
    induction k with
    | zero => exact ⟨m0, by simpa using hm0⟩
    | succ k ih =>
      rcases ih with ⟨mk, hmk⟩
      refine ⟨2 * mk - (3 : ℤ) ^ (d + k), ?_⟩
      have hstep := bitFlipInvolution_two_mul ((2 : ℤ_[2]) ^ k * (u : ℤ_[2]))
      have h2k : (2 : ℤ_[2]) ^ (k + 1) * (u : ℤ_[2]) = 2 * ((2 : ℤ_[2]) ^ k * (u : ℤ_[2])) := by
        rw [pow_succ']; ring
      rw [h2k, show d + (k + 1) = (d + k) + 1 by omega, pow_succ']
      push_cast
      linear_combination (3 : ℤ_[2]) ^ (d + k) * hstep + 2 * hmk
  obtain ⟨m1, hm1⟩ := hmul2 (a - 1)
  -- Since `c` is odd and `3 * c + 1 = 2^a * u`, `c = 2*w + 1` with `3*w + 2 = 2^(a-1) * u`,
  -- so `J(c) = 2 * J(2^(a-1) * u)`!
  have hcw : c = 2 * (c / 2) + 1 := by omega
  have h3w : 3 * (c / 2) + 2 = (2 : ℤ) ^ (a - 1) * u := by
    have h2p : (2 : ℤ) ^ a = 2 * (2 : ℤ) ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
    rw [h2p, mul_assoc] at h3c
    omega
  have hJc : bitFlipInvolution (c : ℤ_[2]) =
      2 * bitFlipInvolution ((2 : ℤ_[2]) ^ (a - 1) * (u : ℤ_[2])) := by
    have hcP : (c : ℤ_[2]) = 2 * ((c / 2 : ℤ) : ℤ_[2]) + 1 := by exact_mod_cast hcw
    have h3wP : 3 * ((c / 2 : ℤ) : ℤ_[2]) + 2 = (2 : ℤ_[2]) ^ (a - 1) * (u : ℤ_[2]) := by
      exact_mod_cast h3w
    rw [hcP, bitFlipInvolution_two_mul_add_one, h3wP]
  refine ⟨2 * m1 * (3 : ℤ) ^ (6 - (a - 1)), ?_⟩
  have hpow : (3 : ℤ_[2]) ^ (d + 6) = (3 : ℤ_[2]) ^ (6 - (a - 1)) * (3 : ℤ_[2]) ^ (d + (a - 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [hJc, hpow]
  push_cast
  linear_combination 2 * (3 : ℤ_[2]) ^ (6 - (a - 1)) * hm1

private theorem negLevelTreeWord_spec : ∀ {m : ℕ} (w : Fin m → Bool),
    negLevelTreeWord w ≤ -1 ∧ negLevelTreeWord w % 2 = 1 ∧ negLevelTreeWord w % 3 ≠ 0 ∧
    negLevelTreeWord w ∈ bitFlipLevelSet (6 * m) := by
  intro m
  induction m with
  | zero =>
    intro w
    change (-1 : ℤ) ≤ -1 ∧ (-1 : ℤ) % 2 = 1 ∧ (-1 : ℤ) % 3 ≠ 0 ∧ (-1 : ℤ) ∈ bitFlipLevelSet 0
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [bitFlipLevelSet_exact_small.1]; simp
  | succ m ih =>
    intro w
    set w0 : Fin m → Bool := fun i => w i.castSucc
    obtain ⟨hu1, huodd, hu3, humem⟩ := ih w0
    have hs := negLevelTreeChild_spec hu1 huodd hu3 (w (Fin.last m))
    obtain ⟨ha2, ha7, h3c, hc5, hcodd, hc3⟩ := hs
    change negLevelTreeChild (negLevelTreeWord w0) (w (Fin.last m)) ≤ -1 ∧
      negLevelTreeChild (negLevelTreeWord w0) (w (Fin.last m)) % 2 = 1 ∧
      negLevelTreeChild (negLevelTreeWord w0) (w (Fin.last m)) % 3 ≠ 0 ∧
      negLevelTreeChild (negLevelTreeWord w0) (w (Fin.last m)) ∈ bitFlipLevelSet (6 * (m + 1))
    refine ⟨by omega, hcodd, hc3, ?_⟩
    have hmem := bitFlipLevelSet_step_odd_child_b8 humem ha2 ha7 hcodd h3c
    rwa [show 6 * m + 6 = 6 * (m + 1) by omega] at hmem

private theorem negLevelTreeWord_injective {m : ℕ} : Function.Injective (@negLevelTreeWord m) := by
  induction m with
  | zero => intro w1 w2 _; funext i; exact Fin.elim0 i
  | succ m ih =>
    intro w1 w2 heq
    set w10 : Fin m → Bool := fun i => w1 i.castSucc
    set w20 : Fin m → Bool := fun i => w2 i.castSucc
    have hs1 := negLevelTreeWord_spec w10
    have hs2 := negLevelTreeWord_spec w20
    have hch := negLevelTreeChild_injective ⟨hs1.1, hs1.2.1, hs1.2.2.1⟩ ⟨hs2.1, hs2.2.1, hs2.2.2.1⟩ heq
    have hw0 : w10 = w20 := ih hch.1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hch.2
    · exact congrFun hw0 j

private theorem bitFlipLevelSet_mono_b8 {d1 d2 : ℕ} (h : d1 ≤ d2) :
    bitFlipLevelSet d1 ⊆ bitFlipLevelSet d2 := by
  intro n hn
  rw [mem_bitFlipLevelSet_iff] at hn ⊢
  rcases hn with ⟨m, hm⟩
  refine ⟨m * (3 : ℤ) ^ (d2 - d1), ?_⟩
  have hpow : (3 : ℤ_[2]) ^ d2 = (3 : ℤ_[2]) ^ (d2 - d1) * (3 : ℤ_[2]) ^ d1 := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hpow, mul_assoc, hm]; push_cast; ring

/-- **Unconditional Two-Sided Exponential Growth Sandwich on the Negative `J`-Level-Set Tower `S_d^-`**:
for EVERY `d : ℕ`:
1. **`2 ^ (d / 6) ≤ ((bitFlipLevelSet d).filter (· < 0)).card`**,
2. **`((bitFlipLevelSet d).filter (· < 0)).card ≤ 2 ^ d`**, AND
3. **`(-5 : ℤ) ∉ bitFlipLevelSet d ∧ (-17 : ℤ) ∉ bitFlipLevelSet d`** (permanent cycle exclusion)! -/
theorem bitFlipLevelSet_neg_two_sided_exponential_sandwich :
    (∀ d : ℕ, ((bitFlipLevelSet d).filter (· < 0)).card ≤ 2 ^ d) ∧
    (∀ m : ℕ, 2 ^ m ≤ ((bitFlipLevelSet (6 * m)).filter (· < 0)).card) ∧
    (∀ d : ℕ,
      2 ^ (d / 6) ≤ ((bitFlipLevelSet d).filter (· < 0)).card ∧
      ((bitFlipLevelSet d).filter (· < 0)).card ≤ 2 ^ d ∧
      (-5 : ℤ) ∉ bitFlipLevelSet d ∧ (-17 : ℤ) ∉ bitFlipLevelSet d) := by
  have hupper : ∀ d : ℕ, ((bitFlipLevelSet d).filter (· < 0)).card ≤ 2 ^ d := by
    intro d
    have hsub : (bitFlipLevelSet d).filter (· < 0) ⊆ Finset.Icc (-((2 : ℤ) ^ d)) (-1) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_Icc]
      have hlo := (bitFlipLevelSet_envelope_and_unique_extrema d).1 n hn.1 |>.1
      exact ⟨hlo, by omega⟩
    calc ((bitFlipLevelSet d).filter (· < 0)).card
        ≤ (Finset.Icc (-((2 : ℤ) ^ d)) (-1)).card := Finset.card_le_card hsub
      _ = 2 ^ d := by
          rw [Int.card_Icc]
          have : (-1 : ℤ) + 1 - -((2 : ℤ) ^ d) = ((2 ^ d : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.toNat_natCast]
  have hlower_m : ∀ m : ℕ, 2 ^ m ≤ ((bitFlipLevelSet (6 * m)).filter (· < 0)).card := by
    intro m
    let emb : (Fin m → Bool) ↪ ℤ := ⟨@negLevelTreeWord m, negLevelTreeWord_injective⟩
    have hsub : Finset.univ.map emb ⊆ (bitFlipLevelSet (6 * m)).filter (· < 0) := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨w, _, rfl⟩
      rw [Finset.mem_filter]
      obtain ⟨hneg, _, _, hmem⟩ := negLevelTreeWord_spec w
      exact ⟨hmem, by change negLevelTreeWord w < 0; omega⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    exact hcard
  refine ⟨hupper, hlower_m, ?_⟩
  intro d
  set m : ℕ := d / 6
  have hle : 6 * m ≤ d := by dsimp only [m]; omega
  have hsub : (bitFlipLevelSet (6 * m)).filter (· < 0) ⊆ (bitFlipLevelSet d).filter (· < 0) :=
    Finset.filter_subset_filter _ (bitFlipLevelSet_mono_b8 hle)
  have hexcl := bitFlipLevelSet_pos_neg_decomposition_and_collatz_iff.2.2.2.1 d
  exact ⟨le_trans (hlower_m m) (Finset.card_le_card hsub), hupper d, hexcl.1, hexcl.2⟩

end NegLevelSetTowerExponentialGrowth

/-!
## §5. Master Capstone
-/

/-- **Master Capstone (Phase 25 Pillar 3 Batch 8)**:
bundles (1) Exact all-odd `(a, b)` all-`k ≥ 2` Mahler non-`C^1` spectrum of `Φ_{a,b}`
(`‖mahlerCoeff (affPhi a b) (2^k)‖ = 2^{-(k + 1 + v)}`),
(2) `[IZ3A]`++ universal all-odd `(a, b)` `3`-step closed-form congruence, quantitative `4`-direction jump
`≥ ‖a - 1‖_2 / 4`, and minimality of `{-1, 3, 5}` on Collatz,
(3) Additive `S`-finite adelic logarithmic potential (`log n + g(n)`) and Hölder-weighted `(log n)^β`
sub-power obstructions up to sharp `(1 - ε) log_2 n` horizon, and
(4) Unconditional negative level-set tower exponential growth sandwich `2^(d/6) ≤ |S_d^-| ≤ 2^d`! -/
theorem all_odd_phi_mahler_four_dir_jump_log_S_adelic_and_neg_tower_master :
    (∀ {a b : ℤ} (ha : Odd a) (hb : Odd b) {v : ℕ} {u : ℤ},
      1 ≤ v → Odd u → a - 1 = (2 : ℤ) ^ v * u →
      (∀ {k : ℕ}, 2 ≤ k → ‖mahlerCoeff (affPhi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1 + v)) ∧
      (∀ (x : ℤ_[2]) (r : ℕ), ∃ c : ℤ, (c = -1 ∨ c = 3 ∨ c = 5) ∧
        ‖((a - 1 : ℤ) : ℤ_[2])‖ / 4 ≤
          ‖(((affPhi a b ha hb (x + (c : ℤ_[2]) * (2 : ℤ_[2]) ^ r) - affPhi a b ha hb x : ℤ_[2]) : ℚ_[2]) /
              (((c : ℤ_[2]) * (2 : ℤ_[2]) ^ r : ℤ_[2]) : ℚ_[2])) -
            (((affPhi a b ha hb (x + (2 : ℤ_[2]) ^ r) - affPhi a b ha hb x : ℤ_[2]) : ℚ_[2]) /
              ((2 : ℤ_[2]) ^ r : ℚ_[2]))‖)) ∧
    (∀ {ι : Type} [Fintype ι] (P : ι → ℕ) [∀ i, Fact (Nat.Prime (P i))]
      (g : (∀ i, ℤ_[P i]) → ℝ),
      ContinuousAt g (fun _ => (-1 : ℤ_[P _])) →
      ∀ {p q : ℕ}, p < q → ∀ (H : ℕ → ℕ), (∀ n : ℕ, 2 ≤ n → 2 ^ (q * H n) ≤ n ^ p) →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ ∀ j : ℕ, 1 ≤ j → j ≤ H n →
        Real.log (n : ℝ) + g (fun i => (n : ℤ_[P i])) <
          Real.log (compIter j n : ℝ) + g (fun i => (compIter j n : ℤ_[P i]))) ∧
    (∀ {ι : Type} [Fintype ι] (P : ι → ℕ) [∀ i, Fact (Nat.Prime (P i))]
      (W : (∀ i, ℤ_[P i]) → ℝ) {C δ₀ θ β : ℝ},
      0 ≤ C → 0 < δ₀ → 0 < θ → 0 < β → 0 < W (fun _ => (-1 : ℤ_[P _])) →
      (∀ z : ∀ i, ℤ_[P i], dist z (fun _ => (-1 : ℤ_[P _])) < δ₀ →
        |W z - W (fun _ => (-1 : ℤ_[P _]))| ≤ C * (dist z (fun _ => (-1 : ℤ_[P _]))) ^ θ) →
      ∀ {p q : ℕ}, p < q → ∀ (H : ℕ → ℕ), (∀ n : ℕ, 2 ≤ n → 2 ^ (q * H n) ≤ n ^ p) →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ ∀ j : ℕ, 1 ≤ j → j ≤ H n →
        W (fun i => (n : ℤ_[P i])) * (Real.log (n : ℝ)) ^ β <
          W (fun i => (compIter j n : ℤ_[P i])) * (Real.log (compIter j n : ℝ)) ^ β) ∧
    (∀ d : ℕ,
      2 ^ (d / 6) ≤ ((bitFlipLevelSet d).filter (· < 0)).card ∧
      ((bitFlipLevelSet d).filter (· < 0)).card ≤ 2 ^ d ∧
      (-5 : ℤ) ∉ bitFlipLevelSet d ∧ (-17 : ℤ) ∉ bitFlipLevelSet d) := by
  refine ⟨?_, ?_, ?_, bitFlipLevelSet_neg_two_sided_exponential_sandwich.2.2⟩
  · intro a b ha hb v u hv hu hfac
    exact ⟨fun hk => (affPhi_mahlerCoeff_two_pow_exact_all_odd ha hb hv hu hfac hk).1,
      fun x r => affPhi_four_direction_quantitative_jump_all_odd ha hb hv hu hfac x r⟩
  · intro ι _ P _ g hgc p q hpq H hH N
    exact no_singular_S_adelic_additive_log_lyapunov_sharp_sublog_horizon P g hgc hpq H hH N
  · intro ι _ P _ W C δ₀ θ β hC hδ₀ hθ hβ hWp hWh p q hpq H hH N
    exact no_holder_S_adelic_log_pow_lyapunov_sharp_sublog_horizon P W hC hδ₀ hθ hβ hWp hWh hpq H hH N

end AllOddPhiMahlerSpectrumFourDirJumpLogSAdelicBarriersAndNegTowerGrowth

end
