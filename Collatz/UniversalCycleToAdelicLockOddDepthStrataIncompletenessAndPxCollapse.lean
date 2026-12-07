module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
public import Collatz.TwoAdicBitFlipInvolutionAndLocalization
public import Collatz.ModNineLevelSetTreeTwoPointTwoFiveXRuelleZetaCriticalityAndMersenneVsFiveAdicDensity

/-!
# Phase 25 Pillar 3 Batch 13: Universal Cycle-to-Adelic-Lock Theorem Over ALL of `ℤ_[2]`, Odd-Depth Stratum `S_d^+` Adelic Incompleteness & `d = 2` Miracle, and `1x + 1` / `5x + 1` Collapse (`[JJ3]` + `[JK3]` + `[JL3]`)

## Main Results
1. **§1 (`[JJ3]`) Universal Cycle-to-Adelic-Lock Theorem Over ALL of `ℤ`, `ℤ_{(2)}`, and `ℤ_[2]`**:
   - `periodic_two_adic_collatz_reduced_den_classification`: For EVERY periodic point `x0 : ℤ_[2]`
     of `compStep2` (`(compStep2^[S]) x0 = x0`, `S ≥ 1`), writing `Φ_3(x0) = -a_C / d_C` in lowest
     terms (`d_C = (2^S - 1) / gcd(phiNat x0 S, 2^S - 1)`), `d_C` is odd and:
       * `d_C = 1 ↔ x0 = 0 ∨ x0 = -1`,
       * `d_C = 3 ↔ x0 = 1 ∨ x0 = 2`,
       * `5 ≤ d_C ↔ x0 ∉ {0, -1, 1, 2}`.
   - `universal_cycle_to_adelic_lock_over_Z2`: For EVERY `n : ℤ_[2]` reaching `x0` in `k` steps,
     `d_C · Φ_3(n) = Z ∈ ℤ` with exact `q`-adic pole `‖Φ_rat(n)‖_q = q^{v_q(d_C)} ≥ q > 1` AND
     permanent `mod q` multiplicative coset lock `Z mod q ∈ -a_C · ⟨2⟩_q` (size `ord_q(2) < q`,
     never hitting `0 mod q`) at EVERY prime `q ∣ d_C`; and `‖Φ_rat(n)‖_q ≤ 1` for every `q ∤ d_C`.
     Hence `C = {1, 2}` (`B_3(1)`) is the **UNIQUE** `T_3`-cycle in ALL of `ℤ_[2]` (covering every
     cycle in `ℤ` and `ℤ_{(2)}`) whose `Φ_3`-profile has `‖Φ_3‖_3 = 3` and `‖Φ_3‖_q ≤ 1` ∀ prime `q ≥ 5`!
   - `negative_collatz_basins_neg1_neg5_neg17_adelic_locks`: Explicit locks on `B_3(-1)` (`d_C = 1`,
     no `3`-adic pole), `B_3(-5)` (`d_C = 7`, exact `3/7` mod-`7` coset lock `{4, 1, 2}`), and
     `B_3(-17)` (`d_C = 2047 = 23 · 89`, simultaneous `11/23` mod-`23` and `11/89` mod-`89` locks!).
2. **§2 (`[JK3]`) Odd-Depth Stratum `S_d^{(p)+}` Exact Closed Form, `d = 2` Pure-Power-of-`2` Miracle, `d = 3` Dichotomy, & Universal Finite-Depth Adelic Incompleteness**:
   - `mersenne_odd_depth_strata_exact_formula_and_d2_miracle`: Exact ALL-`d` closed form
     `p^d n - (-p Φ_p(n)) = ∑_{m < d} mersenneStratumCoeff p m · 2^{L[m]}` for EVERY Mersenne prime
     `p = 2^r - 1` (`r ≥ 2`), where `mersenneStratumCoeff p 1 = p - p = 0` vanishes identically —
     yielding the **`d = 2` Pure-Power-of-`2` Miracle** `p^2 n - z = (p - 1) · 2^c` on `100%` of
     `S_2^{(p)+}` (missing `p^2 n ≡ z (mod q)` at EVERY prime `q ∤ 2(p - 1)`!).
   - `collatz_d3_stratum_dichotomy_and_d1_mod3_surjectivity`: Exact constructive `d = 3` dichotomy
     `(∃ n ∈ S_3^+, 27 n ≡ z (mod q)) ↔ 3 ∈ ⟨2⟩_q` for EVERY prime `q ≥ 5` (hitting `{5, 11, 13, 23}`
     and missing `{7, 17, 31}`), contrasted with `d = 1` ALREADY surjecting onto `6/6` of `ZMod 3 × (ZMod 3)ˣ`!
   - `universal_finite_depth_strata_adelic_incompleteness`: Single-stratum `≤ M · t^{max 1 (d - 1)}`
     and union `⋃_{j ≤ d} S_j^{(p)+}` `≤ M · (1 + ∑_{j=1}^d t^{max 1 (j - 1)})` bounds at ALL odd
     moduli `M ≥ 2`, explicit Mersenne-prime gaps at `q ∈ {31, 127, 8191}`, AND unconditional
     ALL-`d` arbitrarily-small-density collapse (`∀ d, ∀ ε > 0, ∃ M` with `gcd(M, 2 p (p - 1)) = 1`
     where `⋃_{j ≤ d} S_j^{(p)+}` covers `< ε` of `(ZMod M)^2`)!
3. **§3 (`[JL3]`) Complete `px + 1` Spectrum Closure: `1x + 1` Total Collapse & `5x + 1` `S_1^{(5)+}` Accidental `7`-Adic Collapse**:
   - `one_x_plus_one_total_collapse`: `∀ x : ℤ_[2], affPhi 1 1 _ _ x = -x` on `100%` of `ℤ_[2]`,
     universal `1/M` antidiagonal collapse at every `M ≥ 1`, and commutator annihilation `τ₁ = τ₂`!
   - `five_x_plus_one_strata_accidental_seven_lock_and_incompleteness`: Exact ALL-`d` closed form
     `3 · 5^d n + 31 Φ_5(n) = ∑_{m < d} (31 - 3 · 5^m) · 2^{L[m]}`, `d = 1` accidental `7`-adic
     collapse (`7 ∣ 28 = 31 - 3` locks `100%` of `S_1^{(5)+}` onto `n + 31 Φ_5(n) ≡ 0 (mod 7)`),
     strict breaking at `d = 2` (`n = 19, k = 9, n + z5 ≡ 3 (mod 7)`), and general `5x + 1`
     finite-depth incompleteness bound `≤ M · ∑_{j=0}^d t^j`!
4. **§4 Master Capstone**: `universal_cycle_to_adelic_lock_odd_depth_strata_and_px_collapse_master`.
-/

@[expose] public section

open scoped BigOperators Classical
open TwoAdicBitFlipInvolutionAndLocalization
open ModNineLevelSetTreeTwoPointTwoFiveXRuelleZetaCriticalityAndMersenneVsFiveAdicDensity

namespace UniversalCycleToAdelicLockOddDepthStrataIncompletenessAndPxCollapse

/-! ## §0. Public Definitions & Core Arithmetic Helpers -/

/-- Strictly increasing list of forward step indices `j < k` where `(affCompStepNat p)^[j] n` is odd. -/
def oddStepIndices (p : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n =>
    let rest := (oddStepIndices p k (affCompStepNat p n)).map (· + 1)
    if n % 2 = 1 then 0 :: rest else rest

/-- Exact number of odd steps in the first `k` forward steps of `n` under `affCompStepNat p`. -/
def oddStepCount (p k n : ℕ) : ℕ :=
  (oddStepIndices p k n).length

/-- Exact stratum recurrence coefficient for Mersenne `p x + 1`: note `mersenneStratumCoeff p 1 = 0`! -/
def mersenneStratumCoeff (p : ℤ) (m : ℕ) : ℤ :=
  if m = 0 then p - 1 else p - p ^ m

private theorem two_dvd_natCast_b13 (n : ℕ) : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) ↔ n % 2 = 0 := by
  have h1 : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) ↔ ‖((n : ℤ) : ℤ_[2])‖ < 1 := by
    simpa using (PadicInt.norm_lt_one_iff_dvd (p := 2) (n : ℤ_[2])).symm
  rw [h1, PadicInt.norm_int_lt_one_iff_dvd]
  omega

private theorem mersenne_ge_three_b13 {r : ℕ} (hr : 2 ≤ r) : 3 ≤ 2 ^ r - 1 := by
  have h4 : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  omega

private theorem mersenne_odd_b13 {r : ℕ} (hr : 2 ≤ r) : Odd ((2 ^ r - 1 : ℕ) : ℤ) := by
  have h4 : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hev : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
  rcases hev with ⟨m, hm⟩
  refine ⟨(m : ℤ) - 1, ?_⟩
  have hcast : ((2 ^ r - 1 : ℕ) : ℤ) = (2 ^ r : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ r), Nat.cast_one]
    push_cast; rfl
  rw [hcast]
  have hmZ : (2 ^ r : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hm
  omega

private theorem affStep2_nat_eq_b13 {a : ℕ} (ha : Odd (a : ℤ)) (n : ℕ) :
    affStep2 (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = ((affCompStepNat a n : ℕ) : ℤ_[2]) := by
  have ha_odd : a % 2 = 1 := by rcases ha with ⟨k, hk⟩; omega
  by_cases hev : n % 2 = 0
  · have hdvd : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := (two_dvd_natCast_b13 n).mpr hev
    have h2eq := affStep2_even ha (by decide : Odd (1 : ℤ)) hdvd
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [h2eq]
    unfold affCompStepNat; simp only [hev, ↓reduceIte]
    have hnat : n = 2 * (n / 2) := by omega
    exact_mod_cast hnat
  · have hndvd : ¬ (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := fun hd => hev ((two_dvd_natCast_b13 n).mp hd)
    have h2eq := affStep2_odd ha (by decide : Odd (1 : ℤ)) hndvd
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [h2eq]
    unfold affCompStepNat; simp only [hev, ↓reduceIte]
    have hnat : a * n + 1 = 2 * ((a * n + 1) / 2) := by
      have hn1 : n % 2 = 1 := by omega
      have hmul : (a * n) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, hn1]
      omega
    have hcast : (((a * n + 1 : ℕ) : ℤ_[2])) = 2 * ((((a * n + 1) / 2 : ℕ) : ℤ_[2])) := by
      exact_mod_cast hnat
    push_cast at hcast; exact hcast

private theorem affPhi_nat_unroll_b13 {a : ℕ} (ha : Odd (a : ℤ)) (m n : ℕ) :
    affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) =
      (affPhiPrefixNat a m n : ℤ_[2]) +
        (2 : ℤ_[2]) ^ m * affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (((affCompStepNat a)^[m] n : ℕ) : ℤ_[2]) := by
  induction m generalizing n with
  | zero => simp [affPhiPrefixNat]
  | succ m ih =>
    rw [Function.iterate_succ_apply, affPhiPrefixNat]
    have hstep_eq := affStep2_nat_eq_b13 ha n
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte, zero_add]
      have hdvd : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := (two_dvd_natCast_b13 n).mpr hev
      rw [affPhi_step_even ha (by decide : Odd (1 : ℤ)) hdvd, hstep_eq, ih (affCompStepNat a n)]
      push_cast; rw [pow_succ']; ring
    · simp only [hev, ↓reduceIte]
      have hndvd : ¬ (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := fun hd => hev ((two_dvd_natCast_b13 n).mp hd)
      rw [affPhi_step_odd ha (by decide : Odd (1 : ℤ)) hndvd, hstep_eq, ih (affCompStepNat a n)]
      push_cast; rw [pow_succ']; ring

private theorem affCompStepNat_two_pow_b13 (a t : ℕ) :
    (affCompStepNat a)^[t] (2 ^ t) = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have hstep : affCompStepNat a (2 ^ (t + 1)) = 2 ^ t := by
      unfold affCompStepNat
      have hev : 2 ^ (t + 1) % 2 = 0 := by rw [pow_succ]; omega
      simp only [hev, ↓reduceIte]
      rw [pow_succ]; exact Nat.mul_div_cancel (2 ^ t) (by decide : 0 < 2)
    rw [hstep, ih]

private theorem affPhiPrefixNat_two_pow_b13 (a t : ℕ) :
    affPhiPrefixNat a t (2 ^ t) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [affPhiPrefixNat]
    have hev : 2 ^ (t + 1) % 2 = 0 := by rw [pow_succ]; omega
    have hstep : affCompStepNat a (2 ^ (t + 1)) = 2 ^ t := by
      unfold affCompStepNat
      simp only [hev, ↓reduceIte]
      rw [pow_succ]; exact Nat.mul_div_cancel (2 ^ t) (by decide : 0 < 2)
    simp only [hev, ↓reduceIte, hstep, ih, mul_zero, add_zero]

private theorem mersenne_phi_one_exact_b13 {r : ℕ} (hr : 2 ≤ r) :
    (((2 ^ r - 1 : ℕ) : ℤ_[2])) *
      affPhi ((2 ^ r - 1 : ℕ) : ℤ) 1 (mersenne_odd_b13 hr) (by decide : Odd (1 : ℤ)) (1 : ℤ_[2]) = -1 := by
  set p : ℕ := 2 ^ r - 1
  have hp3 : 3 ≤ p := mersenne_ge_three_b13 hr
  have ha : Odd (p : ℤ) := mersenne_odd_b13 hr
  have hstep1 : affCompStepNat p 1 = 2 ^ (r - 1) := by
    unfold affCompStepNat
    simp only [show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte, mul_one]
    have hadd : p + 1 = 2 * 2 ^ (r - 1) := by
      have h1 : p + 1 = 2 ^ r := by dsimp only [p]; omega
      conv_lhs => rw [h1, show r = (r - 1) + 1 by omega, pow_succ']
    rw [hadd, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hiter : (affCompStepNat p)^[r] 1 = 1 := by
    rw [show r = (r - 1) + 1 by omega, Function.iterate_succ_apply, hstep1]
    exact affCompStepNat_two_pow_b13 p (r - 1)
  have hpref : affPhiPrefixNat p r 1 = 1 := by
    rw [show r = (r - 1) + 1 by omega, affPhiPrefixNat]
    simp only [show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte, hstep1, affPhiPrefixNat_two_pow_b13, mul_zero, add_zero]
  have hunroll := affPhi_nat_unroll_b13 ha r 1
  rw [hiter, hpref] at hunroll
  have h2r : (((p : ℕ) : ℤ_[2])) = (2 : ℤ_[2]) ^ r - 1 := by
    have h1 : p + 1 = 2 ^ r := by dsimp only [p]; omega
    have h1' : ((p + 1 : ℕ) : ℤ_[2]) = ((2 ^ r : ℕ) : ℤ_[2]) := congrArg Nat.cast h1
    push_cast at h1'
    linear_combination h1'
  rw [h2r]
  push_cast at hunroll
  linear_combination -hunroll

private theorem five_phi_one_exact_b13 :
    (31 : ℤ_[2]) * affPhi (5 : ℤ) 1 (by decide) (by decide) (1 : ℤ_[2]) = -3 := by
  have hiter : (affCompStepNat 5)^[5] 1 = 1 := by decide
  have hpref : affPhiPrefixNat 5 5 1 = 3 := by decide
  have hunroll := affPhi_nat_unroll_b13 (a := 5) (by decide) 5 1
  rw [hiter, hpref] at hunroll
  push_cast at hunroll
  linear_combination -hunroll

private theorem padic_norm_rat_div_exact_b13 {q : ℕ} [Fact (Nat.Prime q)]
    {Z : ℤ} {d : ℕ} (hd : 1 ≤ d) :
    (q ∣ d → ¬ (q : ℤ) ∣ Z → ‖(((Z : ℚ) / (d : ℚ)) : ℚ_[q])‖ = (q : ℝ) ^ (d.factorization q)) ∧
    (¬ q ∣ d → ‖(((Z : ℚ) / (d : ℚ)) : ℚ_[q])‖ ≤ 1) := by
  have hq : Nat.Prime q := Fact.out
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  set e : ℕ := d.factorization q
  have hqe_dvd : q ^ e ∣ d := Nat.ordProj_dvd d q
  set m : ℕ := d / q ^ e
  have hd_eq : d = q ^ e * m := (Nat.mul_div_cancel' hqe_dvd).symm
  have hm_ndvd : ¬ q ∣ m := by
    intro hqm
    have hqe1 : q ^ (e + 1) ∣ d := by
      rcases hqm with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [hd_eq, ht, pow_succ]; ring
    have hle : e + 1 ≤ d.factorization q :=
      (hq.pow_dvd_iff_le_factorization (by omega)).mp hqe1
    dsimp only [e] at hle; omega
  have hm_cop : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr hm_ndvd
  have hnorm_m : ‖(m : ℚ_[q])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr hm_cop
  have hnorm_d : ‖(d : ℚ_[q])‖ = ((q : ℝ) ^ e)⁻¹ := by
    have hd_cast : (d : ℚ_[q]) = (q : ℚ_[q]) ^ e * (m : ℚ_[q]) := by
      exact_mod_cast hd_eq
    rw [hd_cast, norm_mul, hnorm_m, mul_one, Padic.norm_p_pow, zpow_neg, zpow_natCast]
  have hrat_cast : (((Z : ℚ) / (d : ℚ)) : ℚ_[q]) = (Z : ℚ_[q]) / (d : ℚ_[q]) := by
    push_cast; rfl
  constructor
  · intro hqd hndZ
    have hnorm_Z : ‖(Z : ℚ_[q])‖ = 1 :=
      le_antisymm (Padic.norm_int_le_one Z) (not_lt.mp (mt Padic.norm_intCast_lt_one_iff.mp hndZ))
    rw [hrat_cast, norm_div, hnorm_Z, hnorm_d, one_div, inv_inv]
  · intro hnd_d
    have he0 : e = 0 := Nat.factorization_eq_zero_of_not_dvd hnd_d
    rw [he0, pow_zero, inv_one] at hnorm_d
    rw [hrat_cast, norm_div, hnorm_d, div_one]
    exact Padic.norm_int_le_one Z

/-! ## §1 (`[JJ3]`): Universal Cycle-to-Adelic-Lock Theorem Over ALL of `ℤ`, `ℤ_{(2)}`, & `ℤ_[2]` -/

private theorem Phi_unroll_b13 (k : ℕ) (x : ℤ_[2]) :
    Phi x = (phiNat x k : ℤ_[2]) + (2 : ℤ_[2]) ^ k * Phi ((compStep2^[k]) x) := by
  induction k generalizing x with
  | zero => simp [phiNat]
  | succ k ih =>
    have hstep : phiNat x (k + 1) = collatzBit2 x 0 + 2 * phiNat (compStep2 x) k := by
      unfold phiNat
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one]
      have htail :
          (∑ j ∈ Finset.range k, collatzBit2 x (j + 1) * 2 ^ (j + 1)) =
            2 * ∑ j ∈ Finset.range k, collatzBit2 (compStep2 x) j * 2 ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hb : collatzBit2 x (j + 1) = collatzBit2 (compStep2 x) j := by
          unfold collatzBit2; rw [Function.iterate_succ_apply]
        rw [hb]; ring
      rw [htail]; ring
    rw [hstep, Function.iterate_succ_apply]
    have h1 := two_mul_Phi_compStep2 x
    have h2 := ih (compStep2 x)
    push_cast
    rw [pow_succ']
    linear_combination -h1 + 2 * h2

private theorem compStep2_zero_b13 : compStep2 (0 : ℤ_[2]) = 0 := by
  apply mul_left_cancel₀ two_ne_zero_padic
  rw [two_mul_compStep2_even (dvd_zero _), mul_zero]

private theorem compStep2_neg_one_b13 : compStep2 (-1 : ℤ_[2]) = -1 := by
  have hnd : ¬ (2 : ℤ_[2]) ∣ (-1 : ℤ_[2]) := by
    rw [show (-1 : ℤ_[2]) = ((-1 : ℤ) : ℤ_[2]) by norm_num, two_dvd_intCast_iff]; decide
  apply mul_left_cancel₀ two_ne_zero_padic
  rw [two_mul_compStep2_odd hnd]; ring

private theorem Phi_zero_b13 : Phi (0 : ℤ_[2]) = 0 := by
  have h := two_mul_Phi_compStep2 (0 : ℤ_[2])
  rw [compStep2_zero_b13] at h
  have hb : collatzBit2 (0 : ℤ_[2]) 0 = 0 := by
    simp [collatzBit2, dvd_zero]
  rw [hb, Nat.cast_zero, add_zero] at h
  linear_combination h

private theorem Phi_neg_one_b13 : Phi (-1 : ℤ_[2]) = -1 := by
  have h := two_mul_Phi_compStep2 (-1 : ℤ_[2])
  rw [compStep2_neg_one_b13] at h
  have hnd : ¬ (2 : ℤ_[2]) ∣ (-1 : ℤ_[2]) := by
    rw [show (-1 : ℤ_[2]) = ((-1 : ℤ) : ℤ_[2]) by norm_num, two_dvd_intCast_iff]; decide
  have hb : collatzBit2 (-1 : ℤ_[2]) 0 = 1 := by
    simp [collatzBit2, hnd]
  rw [hb, Nat.cast_one] at h
  linear_combination h

private theorem three_mul_Phi_one_b13 : (3 : ℤ_[2]) * Phi (1 : ℤ_[2]) = -1 := by
  have h := mersenne_phi_one_exact_b13 (r := 2) (by decide)
  have h3 : (2 ^ 2 - 1 : ℕ) = 3 := by decide
  have heq : affPhi (3 : ℤ) 1 (by decide) (by decide) = Phi := affPhi_three_one_eq_Phi
  simpa only [h3, Nat.cast_ofNat, heq] using h

private theorem three_mul_Phi_two_b13 : (3 : ℤ_[2]) * Phi (2 : ℤ_[2]) = -2 := by
  have hstep : compStep2 (2 : ℤ_[2]) = 1 := by
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [two_mul_compStep2_even (dvd_refl _), mul_one]
  have h := two_mul_Phi_compStep2 (2 : ℤ_[2])
  rw [hstep] at h
  have hb : collatzBit2 (2 : ℤ_[2]) 0 = 0 := by simp [collatzBit2]
  rw [hb, Nat.cast_zero, add_zero] at h
  linear_combination -3 * h + 2 * three_mul_Phi_one_b13

private theorem intCast_padic_inj_b13 {a b : ℤ} (h : (a : ℤ_[2]) = (b : ℤ_[2])) : a = b := by
  exact Int.cast_injective h

/-- **§1A (`[JJ3]`): Exact `3`-Line Classification of Periodic `T_3`-Orbits Over ALL of `ℤ_[2]`**.
For EVERY `S ≥ 1` and EVERY `x0 : ℤ_[2]` with `(compStep2^[S]) x0 = x0`, letting
`N_C := phiNat x0 S`, `M_S := 2^S - 1`, `g := Nat.gcd N_C M_S`, `a_C := N_C / g`, `d_C := M_S / g`:
- `d_C ≥ 1` is odd, `Nat.Coprime a_C d_C`, and `(d_C : ℤ_[2]) * Phi x0 = -(a_C : ℤ_[2])`;
- `d_C = 1 ↔ (x0 = 0 ∨ x0 = -1)`;
- `d_C = 3 ↔ (x0 = 1 ∨ x0 = 2)`;
- `5 ≤ d_C ↔ (x0 ≠ 0 ∧ x0 ≠ -1 ∧ x0 ≠ 1 ∧ x0 ≠ 2)`. -/
theorem periodic_two_adic_collatz_reduced_den_classification
    {S : ℕ} (hS : 1 ≤ S) {x0 : ℤ_[2]} (hper : (compStep2^[S]) x0 = x0) :
    let N_C : ℕ := phiNat x0 S
    let M_S : ℕ := 2 ^ S - 1
    let g : ℕ := Nat.gcd N_C M_S
    let a_C : ℕ := N_C / g
    let d_C : ℕ := M_S / g
    (1 ≤ d_C ∧ d_C % 2 = 1 ∧ Nat.Coprime a_C d_C ∧ (d_C : ℤ_[2]) * Phi x0 = -(a_C : ℤ_[2])) ∧
    (d_C = 1 ↔ (x0 = 0 ∨ x0 = -1)) ∧
    (d_C = 3 ↔ (x0 = 1 ∨ x0 = 2)) ∧
    (5 ≤ d_C ↔ (x0 ≠ 0 ∧ x0 ≠ -1 ∧ x0 ≠ 1 ∧ x0 ≠ 2)) := by
  intro N_C M_S g a_C d_C
  have h2S_ge2 : 2 ≤ 2 ^ S := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
  have hMS_pos : 0 < M_S := by dsimp only [M_S]; omega
  have hMS_odd : M_S % 2 = 1 := by
    have hev : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
    rcases hev with ⟨m, hm⟩
    dsimp only [M_S]; omega
  have hN_le : N_C ≤ M_S := by
    have hlt := phiNat_lt x0 S
    dsimp only [N_C, M_S]; omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right N_C hMS_pos
  have hg_dvd_N : g ∣ N_C := Nat.gcd_dvd_left N_C M_S
  have hg_dvd_M : g ∣ M_S := Nat.gcd_dvd_right N_C M_S
  have ha_mul : a_C * g = N_C := Nat.div_mul_cancel hg_dvd_N
  have hd_mul : d_C * g = M_S := Nat.div_mul_cancel hg_dvd_M
  have ha_le_d : a_C ≤ d_C := by
    have : a_C * g ≤ d_C * g := by rw [ha_mul, hd_mul]; exact hN_le
    exact Nat.le_of_mul_le_mul_right this hg_pos
  have hd_pos : 1 ≤ d_C := Nat.pos_of_ne_zero fun hd0 => by
    rw [hd0, zero_mul] at hd_mul; omega
  have hd_odd : d_C % 2 = 1 := by
    have hprod : (d_C * g) % 2 = 1 := by rw [hd_mul]; exact hMS_odd
    rw [Nat.mul_mod] at hprod
    have hcases : d_C % 2 = 0 ∨ d_C % 2 = 1 := Nat.mod_two_eq_zero_or_one d_C
    rcases hcases with h0 | h1
    · rw [h0, zero_mul, Nat.zero_mod] at hprod; exact absurd hprod (by decide)
    · exact h1
  have hcop : Nat.Coprime a_C d_C := Nat.coprime_div_gcd_div_gcd hg_pos
  -- Exact 2-adic equation `(d_C : ℤ_[2]) * Phi x0 = -(a_C : ℤ_[2])`!
  have hPhi_MS : (M_S : ℤ_[2]) * Phi x0 = -(N_C : ℤ_[2]) := by
    have hunr := Phi_unroll_b13 S x0
    rw [hper] at hunr
    have hMS_cast : (M_S : ℤ_[2]) = (2 : ℤ_[2]) ^ S - 1 := by
      have h1 : M_S + 1 = 2 ^ S := by dsimp only [M_S]; omega
      have h1' : ((M_S + 1 : ℕ) : ℤ_[2]) = ((2 ^ S : ℕ) : ℤ_[2]) := congrArg Nat.cast h1
      push_cast at h1'; linear_combination h1'
    rw [hMS_cast]
    linear_combination -hunr
  have hg_ne0 : (g : ℤ_[2]) ≠ 0 := by
    intro hg0
    have : (g : ℤ) = 0 := intCast_padic_inj_b13 (by simpa using hg0)
    omega
  have hPhi_dC : (d_C : ℤ_[2]) * Phi x0 = -(a_C : ℤ_[2]) := by
    apply mul_left_cancel₀ hg_ne0
    have h1 : (g : ℤ_[2]) * ((d_C : ℤ_[2]) * Phi x0) = (M_S : ℤ_[2]) * Phi x0 := by
      have hcast : (g : ℤ_[2]) * (d_C : ℤ_[2]) = (M_S : ℤ_[2]) := by
        rw [← hd_mul]; push_cast; ring
      rw [← mul_assoc, hcast]
    have h2 : (g : ℤ_[2]) * (-(a_C : ℤ_[2])) = -(N_C : ℤ_[2]) := by
      have hcast : (g : ℤ_[2]) * (a_C : ℤ_[2]) = (N_C : ℤ_[2]) := by
        rw [← ha_mul]; push_cast; ring
      linear_combination -hcast
    rw [h1, h2, hPhi_MS]
  have hd1_iff : d_C = 1 ↔ (x0 = 0 ∨ x0 = -1) := by
    constructor
    · intro hd1
      rw [hd1, Nat.cast_one, one_mul] at hPhi_dC
      have ha_le1 : a_C ≤ 1 := by rw [← hd1]; exact ha_le_d
      have ha_cases : a_C = 0 ∨ a_C = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp ha_le1
      rcases ha_cases with ha0 | ha1
      · rw [ha0, Nat.cast_zero, neg_zero] at hPhi_dC
        left; exact Phi_bijective.1 (hPhi_dC.trans Phi_zero_b13.symm)
      · rw [ha1, Nat.cast_one] at hPhi_dC
        right; exact Phi_bijective.1 (hPhi_dC.trans Phi_neg_one_b13.symm)
    · rintro (rfl | rfl)
      · rw [Phi_zero_b13, mul_zero] at hPhi_dC
        have ha0 : a_C = 0 := by
          have : -(a_C : ℤ) = 0 := intCast_padic_inj_b13 (by simpa using hPhi_dC.symm)
          omega
        rw [ha0] at hcop
        simpa using hcop
      · rw [Phi_neg_one_b13, mul_neg_one] at hPhi_dC
        have haeq : (a_C : ℤ) = (d_C : ℤ) :=
          intCast_padic_inj_b13 (by push_cast; linear_combination hPhi_dC)
        have haeqN : a_C = d_C := by omega
        rw [haeqN] at hcop
        simpa using hcop
  have hd3_iff : d_C = 3 ↔ (x0 = 1 ∨ x0 = 2) := by
    constructor
    · intro hd3
      rw [hd3, Nat.cast_ofNat] at hPhi_dC
      have ha_le3 : a_C ≤ 3 := by rw [← hd3]; exact ha_le_d
      have ha_cases : a_C = 0 ∨ a_C = 1 ∨ a_C = 2 ∨ a_C = 3 := by
        cases h : a_C with
        | zero => exact Or.inl rfl
        | succ n1 =>
          cases n1 with
          | zero => exact Or.inr (Or.inl rfl)
          | succ n2 =>
            cases n2 with
            | zero => exact Or.inr (Or.inr (Or.inl rfl))
            | succ n3 =>
              cases n3 with
              | zero => exact Or.inr (Or.inr (Or.inr rfl))
              | succ n4 => rw [h] at ha_le3; omega
      rcases ha_cases with ha0 | ha1 | ha2 | ha3
      · rw [ha0, hd3] at hcop; norm_num at hcop
      · rw [ha1, Nat.cast_one] at hPhi_dC
        have h3ne : (3 : ℤ_[2]) ≠ 0 := by
          intro h30
          have : (3 : ℤ) = 0 := intCast_padic_inj_b13 (by exact_mod_cast h30)
          omega
        left; exact Phi_bijective.1 (mul_left_cancel₀ h3ne (hPhi_dC.trans three_mul_Phi_one_b13.symm))
      · rw [ha2, Nat.cast_ofNat] at hPhi_dC
        have h3ne : (3 : ℤ_[2]) ≠ 0 := by
          intro h30
          have : (3 : ℤ) = 0 := intCast_padic_inj_b13 (by exact_mod_cast h30)
          omega
        right; exact Phi_bijective.1 (mul_left_cancel₀ h3ne (hPhi_dC.trans three_mul_Phi_two_b13.symm))
      · rw [ha3, hd3] at hcop; norm_num at hcop
    · rintro (rfl | rfl)
      · have heq : ((3 * a_C : ℕ) : ℤ_[2]) = (d_C : ℤ_[2]) := by
          push_cast; linear_combination 3 * hPhi_dC - (d_C : ℤ_[2]) * three_mul_Phi_one_b13
        have hN : 3 * a_C = d_C := by
          have : (3 * a_C : ℤ) = (d_C : ℤ) := intCast_padic_inj_b13 (by simpa using heq)
          omega
        have ha_dvd : a_C ∣ d_C := ⟨3, by omega⟩
        have ha1 : a_C = 1 := by
          have h1 : a_C ∣ Nat.gcd a_C d_C := Nat.dvd_gcd (dvd_refl a_C) ha_dvd
          rw [hcop.gcd_eq_one] at h1; exact Nat.dvd_one.mp h1
        omega
      · have heq : ((3 * a_C : ℕ) : ℤ_[2]) = ((2 * d_C : ℕ) : ℤ_[2]) := by
          push_cast; linear_combination 3 * hPhi_dC - (d_C : ℤ_[2]) * three_mul_Phi_two_b13
        have hN : 3 * a_C = 2 * d_C := by
          have : (3 * a_C : ℤ) = (2 * d_C : ℤ) := intCast_padic_inj_b13 (by simpa using heq)
          omega
        have hd_dvd_3 : d_C ∣ 3 := by
          have hd_dvd_3a : d_C ∣ 3 * a_C := ⟨2, by omega⟩
          exact hcop.symm.dvd_of_dvd_mul_right hd_dvd_3a
        have hd_le3 : d_C ≤ 3 := Nat.le_of_dvd (by decide) hd_dvd_3
        have hd_ne1 : d_C ≠ 1 := by omega
        omega
  have hd5_iff : 5 ≤ d_C ↔ (x0 ≠ 0 ∧ x0 ≠ -1 ∧ x0 ≠ 1 ∧ x0 ≠ 2) := by
    constructor
    · intro h5
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := hd1_iff.mpr (Or.inl h); omega
      · have := hd1_iff.mpr (Or.inr h); omega
      · have := hd3_iff.mpr (Or.inl h); omega
      · have := hd3_iff.mpr (Or.inr h); omega
    · rintro ⟨h0, hm1, h1, h2⟩
      have hne1 : d_C ≠ 1 := fun hd1 => by rcases hd1_iff.mp hd1 with rfl | rfl <;> contradiction
      have hne3 : d_C ≠ 3 := fun hd3 => by rcases hd3_iff.mp hd3 with rfl | rfl <;> contradiction
      omega
  exact ⟨⟨hd_pos, hd_odd, hcop, hPhi_dC⟩, hd1_iff, hd3_iff, hd5_iff⟩

/-- **§1B (`[JJ3]`): Universal Cycle-to-Adelic-Lock Theorem Over ALL of `ℤ_[2]` (and `ℤ`, `ℤ_{(2)}`)**.
For EVERY `T_3`-periodic point `x0 : ℤ_[2]` (`(compStep2^[S]) x0 = x0`, `S ≥ 1`):
1. For EVERY `n : ℤ_[2]` reaching `x0` in `k` steps (`(compStep2^[k]) n = x0`), the integer
   `Z := d_C · phiNat n k - 2^k · a_C` satisfies `(d_C : ℤ_[2]) * Phi n = (Z : ℤ_[2])` and
   `qPhi := (Z : ℚ) / (d_C : ℚ)` obeys:
   - At EVERY prime `q ∣ d_C`: permanent `q`-adic POLE `‖(qPhi : ℚ_[q])‖ = q^{v_q(d_C)} ≥ q > 1`
     AND permanent `mod q` multiplicative coset lock `(Z : ZMod q) = -(a_C : ZMod q) * 2^k ≠ 0`
     confined to a coset of exact size `orderOf (2 : ZMod q) < q` (strictly missing `0` and
     `q - orderOf (2 : ZMod q) ≥ 1` full residue classes mod `q`!);
   - At EVERY prime `q ∤ d_C`: `‖(qPhi : ℚ_[q])‖ ≤ 1` (NO `q`-adic pole!).
2. **UNIQUE ADELIC PROFILE CHARACTERIZATION**: Letting `qPhi0 := -(a_C : ℚ) / (d_C : ℚ)` (and
   equivalently for EVERY `n` in the basin of `x0`!),
   `(‖(qPhi0 : ℚ_[3])‖ = 3 ∧ ∀ q [Fact (Nat.Prime q)], 5 ≤ q → ‖(qPhi0 : ℚ_[q])‖ ≤ 1) ↔ (x0 = 1 ∨ x0 = 2)`! -/
theorem universal_cycle_to_adelic_lock_over_Z2
    {S : ℕ} (hS : 1 ≤ S) {x0 : ℤ_[2]} (hper : (compStep2^[S]) x0 = x0) :
    let N_C : ℕ := phiNat x0 S
    let M_S : ℕ := 2 ^ S - 1
    let g : ℕ := Nat.gcd N_C M_S
    let a_C : ℕ := N_C / g
    let d_C : ℕ := M_S / g
    let qPhi0 : ℚ := -(a_C : ℚ) / (d_C : ℚ)
    (∀ (n : ℤ_[2]) (k : ℕ), (compStep2^[k]) n = x0 →
      let Z : ℤ := (d_C : ℤ) * (phiNat n k : ℤ) - (2 : ℤ) ^ k * (a_C : ℤ)
      let qPhi : ℚ := (Z : ℚ) / (d_C : ℚ)
      (d_C : ℤ_[2]) * Phi n = (Z : ℤ_[2]) ∧
      (∀ (q : ℕ) [Fact (Nat.Prime q)], q ∣ d_C →
        3 ≤ q ∧
        ‖(qPhi : ℚ_[q])‖ = (q : ℝ) ^ (d_C.factorization q) ∧
        (q : ℝ) ≤ ‖(qPhi : ℚ_[q])‖ ∧
        (Z : ZMod q) = -((a_C : ℕ) : ZMod q) * (2 : ZMod q) ^ k ∧
        (Z : ZMod q) ≠ 0 ∧
        (∃ j < orderOf (2 : ZMod q), (Z : ZMod q) = -((a_C : ℕ) : ZMod q) * (2 : ZMod q) ^ j) ∧
        orderOf (2 : ZMod q) < q) ∧
      (∀ (q : ℕ) [Fact (Nat.Prime q)], ¬ q ∣ d_C → ‖(qPhi : ℚ_[q])‖ ≤ 1)) ∧
    ((‖(qPhi0 : ℚ_[3])‖ = 3 ∧ ∀ (q : ℕ) [Fact (Nat.Prime q)], 5 ≤ q → ‖(qPhi0 : ℚ_[q])‖ ≤ 1) ↔
      (x0 = 1 ∨ x0 = 2)) := by
  intro N_C M_S g a_C d_C qPhi0
  have hcls := periodic_two_adic_collatz_reduced_den_classification hS hper
  change (1 ≤ d_C ∧ d_C % 2 = 1 ∧ Nat.Coprime a_C d_C ∧ (d_C : ℤ_[2]) * Phi x0 = -(a_C : ℤ_[2])) ∧
      (d_C = 1 ↔ (x0 = 0 ∨ x0 = -1)) ∧ (d_C = 3 ↔ (x0 = 1 ∨ x0 = 2)) ∧
      (5 ≤ d_C ↔ (x0 ≠ 0 ∧ x0 ≠ -1 ∧ x0 ≠ 1 ∧ x0 ≠ 2)) at hcls
  rcases hcls with ⟨⟨hd_pos, hd_odd, hcop, hPhi_dC⟩, _, hd3_iff, _⟩
  have hpart1 : ∀ (n : ℤ_[2]) (k : ℕ), (compStep2^[k]) n = x0 →
      let Z : ℤ := (d_C : ℤ) * (phiNat n k : ℤ) - (2 : ℤ) ^ k * (a_C : ℤ)
      let qPhi : ℚ := (Z : ℚ) / (d_C : ℚ)
      (d_C : ℤ_[2]) * Phi n = (Z : ℤ_[2]) ∧
      (∀ (q : ℕ) [Fact (Nat.Prime q)], q ∣ d_C →
        3 ≤ q ∧
        ‖(qPhi : ℚ_[q])‖ = (q : ℝ) ^ (d_C.factorization q) ∧
        (q : ℝ) ≤ ‖(qPhi : ℚ_[q])‖ ∧
        (Z : ZMod q) = -((a_C : ℕ) : ZMod q) * (2 : ZMod q) ^ k ∧
        (Z : ZMod q) ≠ 0 ∧
        (∃ j < orderOf (2 : ZMod q), (Z : ZMod q) = -((a_C : ℕ) : ZMod q) * (2 : ZMod q) ^ j) ∧
        orderOf (2 : ZMod q) < q) ∧
      (∀ (q : ℕ) [Fact (Nat.Prime q)], ¬ q ∣ d_C → ‖(qPhi : ℚ_[q])‖ ≤ 1) := by
    intro n k hreach Z qPhi
    have h2adic : (d_C : ℤ_[2]) * Phi n = (Z : ℤ_[2]) := by
      have hunr := Phi_unroll_b13 k n
      rw [hreach] at hunr
      dsimp only [Z]
      push_cast
      linear_combination (d_C : ℤ_[2]) * hunr + (2 : ℤ_[2]) ^ k * hPhi_dC
    refine ⟨h2adic, ?_, ?_⟩
    · intro q hqf hqd
      have hq : Nat.Prime q := hqf.out
      have hq3 : 3 ≤ q := by
        have hq2 := hq.two_le
        by_contra hlt
        have hqeq2 : q = 2 := by omega
        rw [hqeq2] at hqd
        omega
      have hq_nd_a : ¬ q ∣ a_C := by
        intro hqa
        have h1 : q ∣ Nat.gcd a_C d_C := Nat.dvd_gcd hqa hqd
        rw [hcop.gcd_eq_one] at h1
        exact absurd (Nat.le_of_dvd (by decide) h1) (by omega)
      have hq_nd_2 : ¬ q ∣ 2 := fun h2 => absurd (Nat.le_of_dvd (by decide) h2) (by omega)
      have hq_nd_Z : ¬ (q : ℤ) ∣ Z := by
        intro hqZ
        have hqdZ : (q : ℤ) ∣ (d_C : ℤ) := Int.ofNat_dvd.mpr hqd
        have hterm1 : (q : ℤ) ∣ (d_C : ℤ) * (phiNat n k : ℤ) := dvd_mul_of_dvd_left hqdZ _
        have hterm2 : (q : ℤ) ∣ (2 : ℤ) ^ k * (a_C : ℤ) := by
          have heq : (2 : ℤ) ^ k * (a_C : ℤ) = (d_C : ℤ) * (phiNat n k : ℤ) - Z := by
            dsimp only [Z]; ring
          rw [heq]; exact dvd_sub hterm1 hqZ
        have hqN : q ∣ 2 ^ k * a_C := Int.ofNat_dvd.mp (by exact_mod_cast hterm2)
        rcases hq.dvd_mul.mp hqN with hq2k | hqa
        · exact hq_nd_2 (hq.dvd_of_dvd_pow hq2k)
        · exact hq_nd_a hqa
      have hnorm_eq : ‖(qPhi : ℚ_[q])‖ = (q : ℝ) ^ (d_C.factorization q) := by
        simpa [qPhi] using (padic_norm_rat_div_exact_b13 (q := q) (Z := Z) hd_pos).1 hqd hq_nd_Z
      have he_pos : 1 ≤ d_C.factorization q :=
        hq.factorization_pos_of_dvd (by omega) hqd
      have hnorm_ge : (q : ℝ) ≤ ‖(qPhi : ℚ_[q])‖ := by
        rw [hnorm_eq]
        calc (q : ℝ) = (q : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (q : ℝ) ^ (d_C.factorization q) := by
              exact_mod_cast Nat.pow_le_pow_right hq.pos he_pos
      have hZ_mod : (Z : ZMod q) = -((a_C : ℕ) : ZMod q) * (2 : ZMod q) ^ k := by
        have hd0 : ((d_C : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff d_C q).mpr hqd
        dsimp only [Z]
        push_cast
        rw [hd0, zero_mul, zero_sub]
        ring
      have hZ_ne0 : (Z : ZMod q) ≠ 0 := by
        intro h0
        exact hq_nd_Z ((ZMod.intCast_zmod_eq_zero_iff_dvd Z q).mp h0)
      have hcop2q : Nat.Coprime 2 q := (hq.coprime_iff_not_dvd.mpr hq_nd_2).symm
      have hu2 : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop2q
      have hord_pos : 0 < orderOf (2 : ZMod q) := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
        (by
          have hfin : IsOfFinOrder hu2.unit := isOfFinOrder_of_finite hu2.unit
          rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨m, hm, hpow⟩
          refine ⟨m, hm, ?_⟩
          have hc := congrArg Units.val hpow
          simpa [hu2.unit_spec] using hc))
      have hord_lt : orderOf (2 : ZMod q) < q := by
        have : NeZero q := ⟨hq.ne_zero⟩
        have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
          rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
        have hdvd_card : orderOf hu2.unit ∣ q - 1 := by
          rw [← hcard]; exact orderOf_dvd_card
        have hord_eq : orderOf (2 : ZMod q) = orderOf hu2.unit := by
          have h := orderOf_units (y := hu2.unit)
          rw [hu2.unit_spec] at h
          exact h
        have hle : orderOf hu2.unit ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd_card
        omega
      have hcoset : ∃ j < orderOf (2 : ZMod q), (Z : ZMod q) = -((a_C : ℕ) : ZMod q) * (2 : ZMod q) ^ j := by
        refine ⟨k % orderOf (2 : ZMod q), Nat.mod_lt k hord_pos, ?_⟩
        rw [hZ_mod, pow_mod_orderOf]
      exact ⟨hq3, hnorm_eq, hnorm_ge, hZ_mod, hZ_ne0, hcoset, hord_lt⟩
    · intro q _ hnd
      simpa [qPhi] using (padic_norm_rat_div_exact_b13 (q := q) (Z := Z) hd_pos).2 hnd
  refine ⟨hpart1, ?_⟩
  have hqPhi0_eq : qPhi0 = (((-(a_C : ℤ) : ℤ) : ℚ) / (d_C : ℚ)) := by
    dsimp only [qPhi0]; push_cast; rfl
  have hspec0 := hpart1 x0 0 rfl
  have hZ0 : (d_C : ℤ) * (phiNat x0 0 : ℤ) - (2 : ℤ) ^ 0 * (a_C : ℤ) = -(a_C : ℤ) := by
    simp [phiNat]
  constructor
  · rintro ⟨h3, hall⟩
    have hno_ge5 : ∀ q : ℕ, Nat.Prime q → 5 ≤ q → ¬ q ∣ d_C := by
      intro q hq hq5 hqd
      have : Fact (Nat.Prime q) := ⟨hq⟩
      have hge := (hspec0.2.1 q hqd).2.2.1
      have hle := hall q hq5
      have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
      have hsame : (((-(a_C : ℤ) : ℤ) : ℚ) / (d_C : ℚ)) = qPhi0 := hqPhi0_eq.symm
      rw [hZ0, hsame] at hge
      linarith
    -- Every prime dividing `d_C` must equal `3`, hence `d_C = 3 ^ (d_C.factorization 3)`!
    have hd_pow3 : d_C = 3 ^ (d_C.factorization 3) := by
      set e3 : ℕ := d_C.factorization 3
      have h3e_dvd : 3 ^ e3 ∣ d_C := Nat.ordProj_dvd d_C 3
      set m : ℕ := d_C / 3 ^ e3
      have hmul : 3 ^ e3 * m = d_C := Nat.mul_div_cancel' h3e_dvd
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by
        rw [hm0, mul_zero] at hmul; omega
      have hm_eq1 : m = 1 := by
        by_contra hm1
        set q := m.minFac
        have hq_prime : Nat.Prime q := Nat.minFac_prime hm1
        have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
        have hq_dvd_d : q ∣ d_C := dvd_trans hq_dvd_m ⟨3 ^ e3, by rw [← hmul, mul_comm]⟩
        have hq_ne2 : q ≠ 2 := by
          intro hq2; rw [hq2] at hq_dvd_d; omega
        have hq_ne3 : q ≠ 3 := by
          intro hq3
          rw [hq3] at hq_dvd_m
          rcases hq_dvd_m with ⟨t, ht⟩
          have h3e1 : 3 ^ (e3 + 1) ∣ d_C := ⟨t, by rw [← hmul, ht, pow_succ]; ring⟩
          have hle := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp h3e1
          dsimp only [e3] at hle; omega
        have hq5 : 5 ≤ q := by
          have hq2 := hq_prime.two_le
          have hq4 : q ≠ 4 := fun h4 => by rw [h4] at hq_prime; exact absurd hq_prime (by decide)
          omega
        exact hno_ge5 q hq_prime hq5 hq_dvd_d
      rw [← hmul, hm_eq1, mul_one]
    have h3_dvd : 3 ∣ d_C := by
      by_contra hnd3
      have hle := hspec0.2.2 3 hnd3
      rw [hZ0, hqPhi0_eq.symm] at hle
      linarith
    have hnorm3 : ‖(qPhi0 : ℚ_[3])‖ = (3 : ℝ) ^ (d_C.factorization 3) := by
      have h := (hspec0.2.1 3 h3_dvd).2.1
      rw [hZ0, hqPhi0_eq.symm] at h
      simpa using h
    have hpow_eq : (3 : ℝ) ^ (d_C.factorization 3) = (3 : ℝ) ^ 1 := by
      rw [pow_one, ← hnorm3, h3]
    have hpow_nat : 3 ^ (d_C.factorization 3) = 3 ^ 1 := by exact_mod_cast hpow_eq
    have hd3 : d_C = 3 := by rw [hd_pow3, hpow_nat, pow_one]
    exact hd3_iff.mp hd3
  · rintro hx
    have hd3 : d_C = 3 := hd3_iff.mpr hx
    have h3_dvd : 3 ∣ d_C := by omega
    have hnorm3 := (hspec0.2.1 3 h3_dvd).2.1
    rw [hZ0, hqPhi0_eq.symm] at hnorm3
    have hfact3 : d_C.factorization 3 = 1 := by rw [hd3]; exact Nat.Prime.factorization_self Nat.prime_three
    rw [hfact3, pow_one] at hnorm3
    refine ⟨by simpa using hnorm3, ?_⟩
    intro q hqf hq5
    have hnd : ¬ q ∣ d_C := by
      intro hdvd; rw [hd3] at hdvd
      exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
    have hle := hspec0.2.2 q hnd
    rw [hZ0, hqPhi0_eq.symm] at hle
    exact hle

private def phiIntPrefix_b13 : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k + 1, m => (if m % 2 = 0 then 0 else 1) + 2 * phiIntPrefix_b13 k (compStepInt m)

private theorem phiNat_intCast_eq_b13 (k : ℕ) (m : ℤ) :
    phiNat (m : ℤ_[2]) k = phiIntPrefix_b13 k m := by
  induction k generalizing m with
  | zero => simp [phiNat, phiIntPrefix_b13]
  | succ k ih =>
    have hstep : phiNat (m : ℤ_[2]) (k + 1) =
        collatzBit2 (m : ℤ_[2]) 0 + 2 * phiNat (compStep2 (m : ℤ_[2])) k := by
      unfold phiNat
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one]
      have htail :
          (∑ j ∈ Finset.range k, collatzBit2 (m : ℤ_[2]) (j + 1) * 2 ^ (j + 1)) =
            2 * ∑ j ∈ Finset.range k, collatzBit2 (compStep2 (m : ℤ_[2])) j * 2 ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hb : collatzBit2 (m : ℤ_[2]) (j + 1) = collatzBit2 (compStep2 (m : ℤ_[2])) j := by
          unfold collatzBit2; rw [Function.iterate_succ_apply]
        rw [hb]; ring
      rw [htail]; ring
    rw [hstep, compStep2_intCast, ih (compStepInt m), phiIntPrefix_b13]
    congr 1
    unfold collatzBit2
    simp only [Function.iterate_zero_apply, two_dvd_intCast_iff]

private theorem compStep2_iter_int_b13 (k : ℕ) (m : ℤ) :
    (compStep2^[k]) (m : ℤ_[2]) = (((compStepInt^[k]) m : ℤ) : ℤ_[2]) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, compStep2_intCast, ih]

/-- **§1C (`[JJ3]`): Explicit Adelic Obstructions & Coset Locks on `B_3(-1)`, `B_3(-5)`, and `B_3(-17)`**.
1. **`B_3(-1)`** (`d_C = 1`): `Φ_3(n) ∈ ℤ` (NO `3`-adic pole: `‖Φ_3(n)‖_3 ≤ 1`).
2. **`B_3(-5)`** (`d_C = 7`, `a_C = 3`): NO `3`-adic pole, permanent `7`-adic pole `‖Φ_3(n)‖_7 = 7`,
   AND exact `3/7` mod-`7` coset lock `(7 · Φ_3(n) : ZMod 7) ∈ {4, 1, 2}` (missing `4/7` of `ZMod 7`!).
3. **`B_3(-17)`** (`d_C = 2047 = 23 · 89`, `a_C = 239`): NO `3`-adic pole, simultaneous permanent
   poles `‖Φ_3(n)‖_{23} = 23` AND `‖Φ_3(n)‖_{89} = 89`, AND simultaneous coset locks
   `11/23` mod `23` (`orderOf (2 : ZMod 23) = 11`) AND `11/89` mod `89` (`orderOf (2 : ZMod 89) = 11`)! -/
theorem negative_collatz_basins_neg1_neg5_neg17_adelic_locks :
    (∀ (n : ℤ) (k : ℕ), (compStepInt^[k]) n = -1 →
      ∃ Z : ℤ, Phi (n : ℤ_[2]) = (Z : ℤ_[2]) ∧ ‖((Z : ℚ) : ℚ_[3])‖ ≤ 1) ∧
    (∀ (n : ℤ) (k : ℕ), (compStepInt^[k]) n = -5 →
      ∃ Z : ℤ,
        (7 : ℤ_[2]) * Phi (n : ℤ_[2]) = (Z : ℤ_[2]) ∧
        ‖(((Z : ℚ) / 7) : ℚ_[3])‖ ≤ 1 ∧
        (∀ (q : ℕ) [Fact (Nat.Prime q)], q = 7 → ‖(((Z : ℚ) / 7) : ℚ_[q])‖ = 7) ∧
        ((Z : ZMod 7) = 4 ∨ (Z : ZMod 7) = 1 ∨ (Z : ZMod 7) = 2)) ∧
    (∀ (n : ℤ) (k : ℕ), (compStepInt^[k]) n = -17 →
      ∃ Z : ℤ,
        (2047 : ℤ_[2]) * Phi (n : ℤ_[2]) = (Z : ℤ_[2]) ∧
        ‖(((Z : ℚ) / 2047) : ℚ_[3])‖ ≤ 1 ∧
        (∀ (q : ℕ) [Fact (Nat.Prime q)], q = 23 → ‖(((Z : ℚ) / 2047) : ℚ_[q])‖ = 23) ∧
        (∀ (q : ℕ) [Fact (Nat.Prime q)], q = 89 → ‖(((Z : ℚ) / 2047) : ℚ_[q])‖ = 89) ∧
        (∃ j < 11, (Z : ZMod 23) = -(239 : ZMod 23) * (2 : ZMod 23) ^ j) ∧
        (∃ j < 11, (Z : ZMod 89) = -(239 : ZMod 89) * (2 : ZMod 89) ^ j)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- B_3(-1)
    intro n k hreach
    have hper1 : (compStep2^[1]) (-1 : ℤ_[2]) = (-1 : ℤ_[2]) := by
      rw [Function.iterate_one]; exact compStep2_neg_one_b13
    have hreach2 : (compStep2^[k]) (n : ℤ_[2]) = (-1 : ℤ_[2]) := by
      rw [compStep2_iter_int_b13, hreach]; push_cast; rfl
    have hspec := (universal_cycle_to_adelic_lock_over_Z2 (S := 1) (by decide) hper1).1 (n : ℤ_[2]) k hreach2
    have hphi1 : phiNat (-1 : ℤ_[2]) 1 = 1 := by
      have := phiNat_intCast_eq_b13 1 (-1); simpa [phiIntPrefix_b13, compStepInt] using this
    simp only [hphi1] at hspec
    norm_num at hspec
    refine ⟨(phiNat (n : ℤ_[2]) k : ℤ) - (2 : ℤ) ^ k, ?_, ?_⟩
    · simpa using hspec.1
    · simpa using hspec.2.2 3 (by decide)
  · -- B_3(-5)
    intro n k hreach
    have hper5_int : (compStepInt^[3]) (-5) = -5 := by decide
    have hper5 : (compStep2^[3]) (-5 : ℤ_[2]) = (-5 : ℤ_[2]) := by
      have hc := compStep2_iter_int_b13 3 (-5)
      rw [hper5_int] at hc; simpa using hc
    have hreach2 : (compStep2^[k]) (n : ℤ_[2]) = (-5 : ℤ_[2]) := by
      rw [compStep2_iter_int_b13, hreach]; push_cast; rfl
    have hspec := (universal_cycle_to_adelic_lock_over_Z2 (S := 3) (by decide) hper5).1 (n : ℤ_[2]) k hreach2
    have hphi5 : phiNat (-5 : ℤ_[2]) 3 = 3 := by
      have h1 := phiNat_intCast_eq_b13 3 (-5)
      have h2 : phiIntPrefix_b13 3 (-5) = 3 := by decide
      simpa [h2] using h1
    simp only [hphi5] at hspec
    have h7_eq : (2 ^ 3 - 1 : ℕ) = 7 := by decide
    have hg5 : Nat.gcd 3 7 = 1 := by decide
    simp only [h7_eq, hg5, Nat.div_one] at hspec
    set Z : ℤ := (7 : ℤ) * (phiNat (n : ℤ_[2]) k : ℤ) - (2 : ℤ) ^ k * 3
    refine ⟨Z, hspec.1, ?_, ?_, ?_⟩
    · have hnd3 : ¬ 3 ∣ 7 := by decide
      simpa [Z] using hspec.2.2 3 hnd3
    · intro q hqf hq7
      subst hq7
      have h7spec := hspec.2.1 7 (dvd_refl 7)
      have hf7 : (7 : ℕ).factorization 7 = 1 := Nat.Prime.factorization_self (by decide)
      simpa [Z, hf7] using h7spec.2.1
    · have h2_3 : (2 : ZMod 7) ^ 3 = 1 := rfl
      have hm0 : -(3 : ZMod 7) * (2 : ZMod 7) ^ 0 = 4 := rfl
      have hm1 : -(3 : ZMod 7) * (2 : ZMod 7) ^ 1 = 1 := rfl
      have hm2 : -(3 : ZMod 7) * (2 : ZMod 7) ^ 2 = 2 := rfl
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      have h7mod : (Z : ZMod 7) = -(3 : ZMod 7) * (2 : ZMod 7) ^ k := by
        simpa [Z] using (hspec.2.1 7 (dvd_refl 7)).2.2.2.1
      have hpow : (2 : ZMod 7) ^ k = (2 : ZMod 7) ^ (k % 3) := by
        have hsplit : k = k % 3 + 3 * (k / 3) := by linarith [Nat.mod_add_div k 3]
        conv_lhs => rw [hsplit, pow_add, pow_mul, h2_3, one_pow, mul_one]
      have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
      have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hcases with hm | hm | hm
      · left; rw [h7mod, hpow, hm, hm0]
      · right; left; rw [h7mod, hpow, hm, hm1]
      · right; right; rw [h7mod, hpow, hm, hm2]
  · -- B_3(-17)
    intro n k hreach
    have hper17_int : (compStepInt^[11]) (-17) = -17 := by decide
    have hper17 : (compStep2^[11]) (-17 : ℤ_[2]) = (-17 : ℤ_[2]) := by
      have hc := compStep2_iter_int_b13 11 (-17)
      rw [hper17_int] at hc; simpa using hc
    have hreach2 : (compStep2^[k]) (n : ℤ_[2]) = (-17 : ℤ_[2]) := by
      rw [compStep2_iter_int_b13, hreach]; push_cast; rfl
    have hspec := (universal_cycle_to_adelic_lock_over_Z2 (S := 11) (by decide) hper17).1 (n : ℤ_[2]) k hreach2
    have hphi17 : phiNat (-17 : ℤ_[2]) 11 = 239 := by
      have h1 := phiNat_intCast_eq_b13 11 (-17)
      have h2 : phiIntPrefix_b13 11 (-17) = 239 := by decide
      simpa [h2] using h1
    simp only [hphi17] at hspec
    have h2047_eq : (2 ^ 11 - 1 : ℕ) = 2047 := by decide
    have hg17 : Nat.gcd 239 2047 = 1 := by decide
    simp only [h2047_eq, hg17, Nat.div_one] at hspec
    set Z : ℤ := (2047 : ℤ) * (phiNat (n : ℤ_[2]) k : ℤ) - (2 : ℤ) ^ k * 239
    refine ⟨Z, hspec.1, ?_, ?_, ?_, ?_, ?_⟩
    · have hnd3 : ¬ 3 ∣ 2047 := by decide
      simpa [Z] using hspec.2.2 3 hnd3
    · intro q hqf hq23
      subst hq23
      have h23spec := hspec.2.1 23 (by decide)
      have hf23 : (2047 : ℕ).factorization 23 = 1 := by
        have hfac : (2047 : ℕ) = 23 * 89 := by decide
        rw [hfac, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_self (by decide),
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 23 ∣ 89)]
      simpa [Z, hf23] using h23spec.2.1
    · intro q hqf hq89
      subst hq89
      have h89spec := hspec.2.1 89 (by decide)
      have hf89 : (2047 : ℕ).factorization 89 = 1 := by
        have hfac : (2047 : ℕ) = 23 * 89 := by decide
        rw [hfac, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 89 ∣ 23),
          Nat.Prime.factorization_self (by decide)]
      simpa [Z, hf89] using h89spec.2.1
    · have h2_11 : (2 : ZMod 23) ^ 11 = 1 := rfl
      have : Fact (Nat.Prime 23) := ⟨by decide⟩
      have h23mod : (Z : ZMod 23) = -(239 : ZMod 23) * (2 : ZMod 23) ^ k := by
        simpa [Z] using (hspec.2.1 23 (by decide)).2.2.2.1
      refine ⟨k % 11, Nat.mod_lt k (by decide), ?_⟩
      rw [h23mod]
      have hsplit : k = k % 11 + 11 * (k / 11) := by linarith [Nat.mod_add_div k 11]
      conv_lhs => rw [hsplit, pow_add, pow_mul, h2_11, one_pow, mul_one]
    · have h2_11 : (2 : ZMod 89) ^ 11 = 1 := rfl
      have : Fact (Nat.Prime 89) := ⟨by decide⟩
      have h89mod : (Z : ZMod 89) = -(239 : ZMod 89) * (2 : ZMod 89) ^ k := by
        simpa [Z] using (hspec.2.1 89 (by decide)).2.2.2.1
      refine ⟨k % 11, Nat.mod_lt k (by decide), ?_⟩
      rw [h89mod]
      have hsplit : k = k % 11 + 11 * (k / 11) := by linarith [Nat.mod_add_div k 11]
      conv_lhs => rw [hsplit, pow_add, pow_mul, h2_11, one_pow, mul_one]

/-! ## §2 (`[JK3]`): Odd-Depth Stratum `S_d^{(p)+}` Exact Closed Form, `d = 2` Miracle, `d = 3` Dichotomy, & Universal Finite-Depth Adelic Incompleteness -/

private theorem oddStepIndices_reverse_step_even_b13 {p k n : ℕ} (hev : n % 2 = 0) :
    (oddStepIndices p (k + 1) n).reverse =
      ((oddStepIndices p k (affCompStepNat p n)).reverse).map (· + 1) := by
  rw [oddStepIndices]
  have hne : ¬ n % 2 = 1 := by omega
  simp only [hne, ↓reduceIte, List.map_reverse]

private theorem oddStepIndices_reverse_step_odd_b13 {p k n : ℕ} (hodd : n % 2 = 1) :
    (oddStepIndices p (k + 1) n).reverse =
      ((oddStepIndices p k (affCompStepNat p n)).reverse).map (· + 1) ++ [0] := by
  rw [oddStepIndices]
  simp only [hodd, ↓reduceIte, List.reverse_cons, List.map_reverse]

private theorem list_getD_map_succ_b13 (L : List ℕ) (m : ℕ) (hm : m < L.length) :
    (L.map (· + 1)).getD m 0 = L.getD m 0 + 1 := by
  induction L generalizing m with
  | nil => simp at hm
  | cons a t ih =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih m (by simpa using hm)

private theorem list_getD_append_left_b13 (L1 L2 : List ℕ) (m : ℕ) (hm : m < L1.length) :
    (L1 ++ L2).getD m 0 = L1.getD m 0 := by
  induction L1 generalizing m with
  | nil => simp at hm
  | cons a t ih =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih m (by simpa using hm)

private theorem list_getD_append_right_zero_b13 (L1 : List ℕ) :
    (L1 ++ [0]).getD L1.length 0 = 0 := by
  induction L1 with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, List.length_cons, List.getD_cons_succ]
    exact ih

private theorem oddStepIndices_pairwise_lt_b13 (p k n : ℕ) :
    List.Pairwise (· < ·) (oddStepIndices p k n) := by
  induction k generalizing n with
  | zero => simp [oddStepIndices]
  | succ k ih =>
    unfold oddStepIndices
    have hmap : List.Pairwise (· < ·) ((oddStepIndices p k (affCompStepNat p n)).map (· + 1)) := by
      rw [List.pairwise_map]
      exact (ih (affCompStepNat p n)).imp (fun {a b} hab => by omega)
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte, List.pairwise_cons]
      refine ⟨?_, hmap⟩
      intro y hy
      rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
      omega
    · simp only [hodd, ↓reduceIte]
      exact hmap

private theorem mersenne_strata_exact_sum_b13 {p : ℕ} (hp_odd : p % 2 = 1) :
    ∀ (k n : ℕ), (affCompStepNat p)^[k] n = 1 →
      let L : List ℕ := (oddStepIndices p k n).reverse
      let z : ℤ := (2 : ℤ) ^ k - (p : ℤ) * (affPhiPrefixNat p k n : ℤ)
      (p : ℤ) ^ L.length * (n : ℤ) - z =
        ∑ m ∈ Finset.range L.length, mersenneStratumCoeff (p : ℤ) m * (2 : ℤ) ^ (L.getD m 0) := by
  intro k
  induction k with
  | zero =>
    intro n h1
    have hn1 : n = 1 := by simpa using h1
    subst hn1
    simp [oddStepIndices, affPhiPrefixNat]
  | succ k ih =>
    intro n h1
    rw [Function.iterate_succ_apply] at h1
    set n' : ℕ := affCompStepNat p n
    have ih' := ih n' h1
    set L' : List ℕ := (oddStepIndices p k n').reverse
    set z' : ℤ := (2 : ℤ) ^ k - (p : ℤ) * (affPhiPrefixNat p k n' : ℤ)
    by_cases hev : n % 2 = 0
    · have hL : (oddStepIndices p (k + 1) n).reverse = L'.map (· + 1) :=
        oddStepIndices_reverse_step_even_b13 hev
      have hlen : ((oddStepIndices p (k + 1) n).reverse).length = L'.length := by rw [hL, List.length_map]
      have hn_eq : (n : ℤ) = 2 * (n' : ℤ) := by
        have hN : n = 2 * n' := by dsimp only [n', affCompStepNat]; simp only [hev, ↓reduceIte]; omega
        exact_mod_cast hN
      have hz_eq : ((2 : ℤ) ^ (k + 1) - (p : ℤ) * (affPhiPrefixNat p (k + 1) n : ℤ)) = 2 * z' := by
        rw [affPhiPrefixNat]; simp only [hev, ↓reduceIte, zero_add]
        dsimp only [z', n']; push_cast; rw [pow_succ']; ring
      change (p : ℤ) ^ ((oddStepIndices p (k + 1) n).reverse).length * (n : ℤ) -
          ((2 : ℤ) ^ (k + 1) - (p : ℤ) * (affPhiPrefixNat p (k + 1) n : ℤ)) = _
      rw [hz_eq, hn_eq, hlen]
      have hsum_eq :
          (∑ m ∈ Finset.range L'.length,
            mersenneStratumCoeff (p : ℤ) m * (2 : ℤ) ^ (((oddStepIndices p (k + 1) n).reverse).getD m 0)) =
          2 * ∑ m ∈ Finset.range L'.length,
            mersenneStratumCoeff (p : ℤ) m * (2 : ℤ) ^ (L'.getD m 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hm_lt : m < L'.length := Finset.mem_range.mp hm
        rw [hL, list_getD_map_succ_b13 L' m hm_lt, pow_succ']; ring
      rw [hsum_eq]
      linear_combination 2 * ih'
    · have hodd : n % 2 = 1 := by omega
      have hL : (oddStepIndices p (k + 1) n).reverse = L'.map (· + 1) ++ [0] :=
        oddStepIndices_reverse_step_odd_b13 hodd
      have hlen : ((oddStepIndices p (k + 1) n).reverse).length = L'.length + 1 := by
        rw [hL, List.length_append, List.length_map, List.length_singleton]
      have hpn_eq : (p : ℤ) * (n : ℤ) = 2 * (n' : ℤ) - 1 := by
        have hN : p * n + 1 = 2 * n' := by
          dsimp only [n', affCompStepNat]; simp only [hev, ↓reduceIte]
          have hmul : (p * n) % 2 = 1 := by rw [Nat.mul_mod, hp_odd, hodd]
          omega
        have hZ : (p : ℤ) * (n : ℤ) + 1 = 2 * (n' : ℤ) := by exact_mod_cast hN
        linarith
      have hz_eq : ((2 : ℤ) ^ (k + 1) - (p : ℤ) * (affPhiPrefixNat p (k + 1) n : ℤ)) = 2 * z' - (p : ℤ) := by
        rw [affPhiPrefixNat]; simp only [hev, ↓reduceIte]
        dsimp only [z', n']; push_cast; rw [pow_succ']; ring
      change (p : ℤ) ^ ((oddStepIndices p (k + 1) n).reverse).length * (n : ℤ) -
          ((2 : ℤ) ^ (k + 1) - (p : ℤ) * (affPhiPrefixNat p (k + 1) n : ℤ)) = _
      rw [hz_eq, hlen, Finset.sum_range_succ]
      have hprefix :
          (∑ m ∈ Finset.range L'.length,
            mersenneStratumCoeff (p : ℤ) m * (2 : ℤ) ^ (((oddStepIndices p (k + 1) n).reverse).getD m 0)) =
          2 * ∑ m ∈ Finset.range L'.length,
            mersenneStratumCoeff (p : ℤ) m * (2 : ℤ) ^ (L'.getD m 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hm_lt : m < L'.length := Finset.mem_range.mp hm
        have hlen_map : (L'.map (· + 1)).length = L'.length := List.length_map _
        rw [hL, list_getD_append_left_b13 (L'.map (· + 1)) [0] m (by omega),
          list_getD_map_succ_b13 L' m hm_lt, pow_succ']; ring
      have hlast : ((oddStepIndices p (k + 1) n).reverse).getD L'.length 0 = 0 := by
        rw [hL]
        have hlen_map : L'.length = (L'.map (· + 1)).length := (List.length_map _).symm
        conv_lhs => rw [hlen_map]
        exact list_getD_append_right_zero_b13 (L'.map (· + 1))
      rw [hprefix, hlast, pow_zero, mul_one]
      have hcoeff_eq : mersenneStratumCoeff (p : ℤ) L'.length = (p : ℤ) - (p : ℤ) ^ L'.length := by
        unfold mersenneStratumCoeff
        split_ifs with h0
        · rw [h0, pow_zero]
        · rfl
      rw [hcoeff_eq, pow_succ]
      linear_combination 2 * ih' + (p : ℤ) ^ L'.length * hpn_eq

/-- **§2A (`[JK3]`): Exact ALL-`d` Mersenne Odd-Depth Stratum Closed Form & `d = 2` Pure-Power-of-`2` Miracle**.
For EVERY Mersenne prime `p = 2^r - 1` (`r ≥ 2`), EVERY `n, k : ℕ` with `(affCompStepNat p)^[k] n = 1`,
letting `L := (oddStepIndices p k n).reverse`, `d := oddStepCount p k n`, and
`z := 2^k - p * affPhiPrefixNat p k n`:
1. `(p : ℤ_[2]) * affPhi p 1 _ _ n = -(z : ℤ_[2])`;
2. **Exact ALL-`d` Closed Form**:
   `(p : ℤ)^d * n - z = ∑ m ∈ Finset.range d, mersenneStratumCoeff p m * 2^{L.getD m 0}`;
3. **`d = 0`**: `n = z`;
4. **`d = 1`**: `∃ c, p * n - z = (p - 1) * 2^c`;
5. **`d = 2` (PURE-POWER-OF-`2` MIRACLE)**: because `mersenneStratumCoeff p 1 = p - p = 0`,
   `∃ c, p^2 * n - z = (p - 1) * 2^c`, AND for EVERY modulus `q ≥ 2` coprime to `2 * (p - 1)`,
   `((p : ℤ)^2 * n - z : ZMod q) ≠ 0` (BOTH `S_1^{(p)+}` and `S_2^{(p)+}` strictly miss `p^d n ≡ z (mod q)`!). -/
theorem mersenne_odd_depth_strata_exact_formula_and_d2_miracle
    {r : ℕ} (hr : 2 ≤ r) {n k : ℕ} (hreach : (affCompStepNat (2 ^ r - 1))^[k] n = 1) :
    let p : ℕ := 2 ^ r - 1
    let L : List ℕ := (oddStepIndices p k n).reverse
    let d : ℕ := oddStepCount p k n
    let z : ℤ := (2 : ℤ) ^ k - (p : ℤ) * (affPhiPrefixNat p k n : ℤ)
    (∀ ha : Odd (p : ℤ), (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = -(z : ℤ_[2])) ∧
    (p : ℤ) ^ d * (n : ℤ) - z =
      ∑ m ∈ Finset.range d, mersenneStratumCoeff (p : ℤ) m * (2 : ℤ) ^ (L.getD m 0) ∧
    (d = 0 → (n : ℤ) = z) ∧
    (d = 1 → ∃ c : ℕ, (p : ℤ) * (n : ℤ) - z = ((p : ℤ) - 1) * (2 : ℤ) ^ c) ∧
    (d = 2 → (∃ c : ℕ, (p : ℤ) ^ 2 * (n : ℤ) - z = ((p : ℤ) - 1) * (2 : ℤ) ^ c) ∧
      ∀ q : ℕ, 2 ≤ q → Nat.Coprime q (2 * (p - 1)) →
        (((p : ℤ) ^ 2 * (n : ℤ) - z : ℤ) : ZMod q) ≠ 0) := by
  intro p L d z
  have hp3 : 3 ≤ p := mersenne_ge_three_b13 hr
  have ha0 : Odd (p : ℤ) := mersenne_odd_b13 hr
  have hp_odd : p % 2 = 1 := by rcases ha0 with ⟨t, ht⟩; omega
  have hPhi_eq : ∀ ha : Odd (p : ℤ),
      (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = -(z : ℤ_[2]) := by
    intro ha
    have hunr := affPhi_nat_unroll_b13 ha k n
    rw [hreach] at hunr
    have hone : (p : ℤ_[2]) * affPhi (p : ℤ) 1 ha (by decide : Odd (1 : ℤ)) ((1 : ℕ) : ℤ_[2]) = -1 := by
      simpa [p] using mersenne_phi_one_exact_b13 hr
    dsimp only [z]
    push_cast
    linear_combination (p : ℤ_[2]) * hunr + (2 : ℤ_[2]) ^ k * hone
  have hL_len : L.length = d := by dsimp only [L, d, oddStepCount]; exact List.length_reverse
  have hsum := mersenne_strata_exact_sum_b13 hp_odd k n hreach
  dsimp only at hsum
  rw [hL_len] at hsum
  refine ⟨hPhi_eq, hsum, ?_, ?_, ?_⟩
  · intro hd0
    rw [hd0, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty] at hsum
    linarith
  · intro hd1
    rw [hd1, pow_one, Finset.range_one, Finset.sum_singleton] at hsum
    refine ⟨L.getD 0 0, ?_⟩
    simpa [mersenneStratumCoeff] using hsum
  · intro hd2
    rw [hd2, show Finset.range 2 = {0, 1} by decide, Finset.sum_pair (by decide : 0 ≠ 1)] at hsum
    have hc0 : mersenneStratumCoeff (p : ℤ) 0 = (p : ℤ) - 1 := rfl
    have hc1 : mersenneStratumCoeff (p : ℤ) 1 = 0 := by unfold mersenneStratumCoeff; simp
    rw [hc0, hc1, zero_mul, add_zero] at hsum
    refine ⟨⟨L.getD 0 0, hsum⟩, ?_⟩
    intro q hq2 hcop h0
    rw [hsum] at h0
    have hdvdZ : (q : ℤ) ∣ (((p : ℤ) - 1) * (2 : ℤ) ^ (L.getD 0 0)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
    have hpm1_cast : ((p : ℤ) - 1) = ((p - 1 : ℕ) : ℤ) := by omega
    rw [hpm1_cast] at hdvdZ
    have hdvdN : q ∣ (p - 1) * 2 ^ (L.getD 0 0) := Int.ofNat_dvd.mp (by exact_mod_cast hdvdZ)
    have hcop_2 : Nat.Coprime q 2 := hcop.coprime_dvd_right (dvd_mul_right 2 (p - 1))
    have hcop_pm1 : Nat.Coprime q (p - 1) := hcop.coprime_dvd_right (dvd_mul_left (p - 1) 2)
    have hcop_prod : Nat.Coprime q ((p - 1) * 2 ^ (L.getD 0 0)) :=
      hcop_pm1.mul_right (hcop_2.pow_right _)
    have hq1 : q ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl q) hdvdN
      rwa [hcop_prod.gcd_eq_one] at this
    exact absurd (Nat.le_of_dvd (by decide) hq1) (by omega)

private theorem affCompStepNat_three_two_pow_mul_b13 (t m : ℕ) :
    (affCompStepNat 3)^[t] (m * 2 ^ t) = m := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have hstep : affCompStepNat 3 (m * 2 ^ (t + 1)) = m * 2 ^ t := by
      unfold affCompStepNat
      have hev : (m * 2 ^ (t + 1)) % 2 = 0 := by rw [pow_succ, ← mul_assoc]; omega
      simp only [hev, ↓reduceIte]
      rw [pow_succ, ← mul_assoc]
      exact Nat.mul_div_cancel (m * 2 ^ t) (by decide : 0 < 2)
    rw [hstep, ih]

private theorem oddStepIndices_three_two_pow_mul_b13 (t k m : ℕ) :
    oddStepIndices 3 (t + k) (m * 2 ^ t) = (oddStepIndices 3 k m).map (· + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show t + 1 + k = (t + k) + 1 by omega, oddStepIndices]
    have hev : (m * 2 ^ (t + 1)) % 2 = 0 := by rw [pow_succ, ← mul_assoc]; omega
    have hne1 : ¬ (m * 2 ^ (t + 1)) % 2 = 1 := by omega
    have hstep : affCompStepNat 3 (m * 2 ^ (t + 1)) = m * 2 ^ t := by
      unfold affCompStepNat
      simp only [hev, ↓reduceIte]
      rw [pow_succ, ← mul_assoc]
      exact Nat.mul_div_cancel (m * 2 ^ t) (by decide : 0 < 2)
    simp only [hne1, ↓reduceIte, hstep, ih, List.map_map]
    apply List.map_congr_left
    intro x _; dsimp only [Function.comp]; omega

/-- **§2B (`[JK3]`): Exact Constructive `d = 3` Dichotomy for `3x + 1` & `d = 1` `mod 3` Surjectivity Contrast**.
1. **Exact `d = 3` Formula**: For EVERY `n, k` with `(affCompStepNat 3)^[k] n = 1` and
   `oddStepCount 3 k n = 3`:
   `∃ a b, 2 ≤ a ∧ 27 * n - (2^k - 3 * affPhiPrefixNat 3 k n) = 2^(b + 1) * (2^a - 3)`.
2. **Exact Constructive `d = 3` Dichotomy (ALL primes `q ≥ 5`)**:
   `(∃ n k, 1 < n ∧ (affCompStepNat 3)^[k] n = 1 ∧ oddStepCount 3 k n = 3 ∧ ((27 * n - z) : ZMod q) = 0) ↔ (∃ m : ℕ, (2 : ZMod q) ^ m = 3)`!
   (Hits `q ∈ {5, 11, 13, 23}` and strictly misses `q ∈ {7, 17, 31}`!)
3. **Sharp Contrast at `q = 3` (`d = 1` Already Surjects!)**:
   For EVERY `u : ZMod 3` and EVERY `v : ZMod 3` with `v ≠ 0`, `S_1^{(3)+}` ALREADY hits `(u, v)`! -/
theorem collatz_d3_stratum_dichotomy_and_d1_mod3_surjectivity :
    (∀ n k : ℕ, (affCompStepNat 3)^[k] n = 1 → oddStepCount 3 k n = 3 →
      ∃ a b : ℕ, 2 ≤ a ∧
        27 * (n : ℤ) - ((2 : ℤ) ^ k - 3 * (affPhiPrefixNat 3 k n : ℤ)) =
          (2 : ℤ) ^ (b + 1) * ((2 : ℤ) ^ a - 3)) ∧
    (∀ q : ℕ, Nat.Prime q → 5 ≤ q →
      ((∃ n k : ℕ, 1 < n ∧ (affCompStepNat 3)^[k] n = 1 ∧ oddStepCount 3 k n = 3 ∧
          (((27 * (n : ℤ) - ((2 : ℤ) ^ k - 3 * (affPhiPrefixNat 3 k n : ℤ))) : ℤ) : ZMod q) = 0) ↔
        (∃ m : ℕ, (2 : ZMod q) ^ m = 3))) ∧
    ((∃ m : ℕ, (2 : ZMod 5) ^ m = 3) ∧ (∃ m : ℕ, (2 : ZMod 11) ^ m = 3) ∧
      (∃ m : ℕ, (2 : ZMod 13) ^ m = 3) ∧ (∃ m : ℕ, (2 : ZMod 23) ^ m = 3) ∧
      (¬ ∃ m : ℕ, (2 : ZMod 7) ^ m = 3) ∧ (¬ ∃ m : ℕ, (2 : ZMod 17) ^ m = 3) ∧
      (¬ ∃ m : ℕ, (2 : ZMod 31) ^ m = 3)) ∧
    (∀ u v : ZMod 3, v ≠ 0 →
      ∃ n k : ℕ, 1 < n ∧ (affCompStepNat 3)^[k] n = 1 ∧ oddStepCount 3 k n = 1 ∧
        (n : ZMod 3) = u ∧ (((2 : ℤ) ^ k - 3 * (affPhiPrefixNat 3 k n : ℤ) : ℤ) : ZMod 3) = v) := by
  have hd3_form : ∀ n k : ℕ, (affCompStepNat 3)^[k] n = 1 → oddStepCount 3 k n = 3 →
      ∃ a b : ℕ, 2 ≤ a ∧
        27 * (n : ℤ) - ((2 : ℤ) ^ k - 3 * (affPhiPrefixNat 3 k n : ℤ)) =
          (2 : ℤ) ^ (b + 1) * ((2 : ℤ) ^ a - 3) := by
    intro n k hreach hd3
    have hspec := mersenne_odd_depth_strata_exact_formula_and_d2_miracle (r := 2) (by decide) hreach
    have hsum := hspec.2.1
    have h3 : (2 ^ 2 - 1 : ℕ) = 3 := by decide
    simp only [h3, hd3] at hsum
    have hlen : (oddStepIndices 3 k n).length = 3 := hd3
    have hpw := oddStepIndices_pairwise_lt_b13 3 k n
    rcases List.length_eq_three.mp hlen with ⟨x0, x1, x2, hlist⟩
    rw [hlist] at hpw
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
    have hx01 : x0 < x1 := hpw.1.1
    have hx12 : x1 < x2 := hpw.2.1
    have hrev : (oddStepIndices 3 k n).reverse = [x2, x1, x0] := by rw [hlist]; rfl
    rw [hrev] at hsum
    have hr3 : Finset.range 3 = {0, 1, 2} := by decide
    rw [hr3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hsum
    have hc0 : mersenneStratumCoeff ((3 : ℕ) : ℤ) 0 = 2 := rfl
    have hc1 : mersenneStratumCoeff ((3 : ℕ) : ℤ) 1 = 0 := rfl
    have hc2 : mersenneStratumCoeff ((3 : ℕ) : ℤ) 2 = -6 := rfl
    rw [hc0, hc1, hc2, zero_mul, zero_add] at hsum
    have h3_cast : ((3 : ℕ) : ℤ) = 3 := rfl
    have h27 : (3 : ℤ) ^ 3 = 27 := by decide
    rw [h3_cast, h27] at hsum
    refine ⟨x2 - x0, x0, by omega, ?_⟩
    have hx2_eq : x2 = x0 + (x2 - x0) := by omega
    rw [hsum]
    conv_lhs => rw [hx2_eq]
    rw [pow_add, pow_succ]
    ring
  refine ⟨hd3_form, ?_, ?_, ?_⟩
  · -- Constructive iff dichotomy for all primes q >= 5
    intro q hq hq5
    constructor
    · rintro ⟨n, k, _, hreach, hd3, hmod0⟩
      rcases hd3_form n k hreach hd3 with ⟨a, b, _, heq⟩
      rw [heq] at hmod0
      push_cast at hmod0
      have h2_ne0 : (2 : ZMod q) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
        exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
      have : Fact (Nat.Prime q) := ⟨hq⟩
      have hpow_ne0 : (2 : ZMod q) ^ (b + 1) ≠ 0 := pow_ne_zero (b + 1) h2_ne0
      have hsub0 : (2 : ZMod q) ^ a - 3 = 0 := (mul_eq_zero.mp hmod0).resolve_left hpow_ne0
      exact ⟨a, sub_eq_zero.mp hsub0⟩
    · rintro ⟨m, hm⟩
      have hq_nd2 : ¬ q ∣ 2 := fun h2 => absurd (Nat.le_of_dvd (by decide) h2) (by omega)
      have hcop2q : Nat.Coprime 2 q := (hq.coprime_iff_not_dvd.mpr hq_nd2).symm
      have hu2 : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop2q
      have hord_pos : 0 < orderOf (2 : ZMod q) := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
        (by
          have hfin : IsOfFinOrder hu2.unit := isOfFinOrder_of_finite hu2.unit
          rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨e, he, hpow⟩
          refine ⟨e, he, ?_⟩
          have hc := congrArg Units.val hpow
          simpa [hu2.unit_spec] using hc))
      set a : ℕ := m + 5 * orderOf (2 : ZMod q)
      have ha5 : 5 ≤ a := by dsimp only [a]; omega
      have h2a : (2 : ZMod q) ^ a = 3 := by
        dsimp only [a]
        rw [pow_add, mul_comm 5, pow_mul, pow_orderOf_eq_one, one_pow, mul_one, hm]
      by_cases ha_odd : a % 2 = 1
      · -- Odd `a = 5 + 2*j`: explicit `n = (52 * 4^j - 1) / 3`!
        set j : ℕ := (a - 5) / 2
        have ha_eq : a = 2 * j + 5 := by omega
        have h4j_mod3 : (52 * 4 ^ j) % 3 = 1 := by
          have h4m : 4 ^ j % 3 = 1 := by
            induction j with
            | zero => rfl
            | succ j ih => rw [pow_succ, Nat.mul_mod, ih]
          rw [Nat.mul_mod, h4m]
        set n : ℕ := (52 * 4 ^ j - 1) / 3
        have h3n1 : 3 * n + 1 = 52 * 4 ^ j := by
          have h4pos : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
          dsimp only [n]; omega
        have hn_gt1 : 1 < n := by
          have h4pos : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
          omega
        have hn_odd : n % 2 = 1 := by
          have h4pos : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
          have hev : (52 * 4 ^ j) % 2 = 0 := by omega
          omega
        have hstep1 : affCompStepNat 3 n = 13 * 2 ^ (2 * j + 1) := by
          unfold affCompStepNat
          have hne0 : ¬ n % 2 = 0 := by omega
          simp only [hne0, ↓reduceIte, h3n1]
          have hrew : 52 * 4 ^ j = 2 * (13 * 2 ^ (2 * j + 1)) := by
            have h42 : 4 ^ j = 2 ^ (2 * j) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
            rw [h42, pow_succ]; ring
          rw [hrew, Nat.mul_div_right _ (by decide : 0 < 2)]
        have h13_reach : (affCompStepNat 3)^[7] 13 = 1 := by decide
        have h13_idx : oddStepIndices 3 7 13 = [0, 3] := by decide
        set k : ℕ := 2 * j + 9
        have hk_split : k = 1 + ((2 * j + 1) + 7) := by omega
        have hreach : (affCompStepNat 3)^[k] n = 1 := by
          rw [hk_split, show 1 + ((2 * j + 1) + 7) = ((2 * j + 1) + 7) + 1 by omega,
            Function.iterate_succ_apply, hstep1, add_comm (2 * j + 1) 7,
            Function.iterate_add_apply, affCompStepNat_three_two_pow_mul_b13, h13_reach]
        have hidx : oddStepIndices 3 k n = [0, 2 * j + 2, 2 * j + 5] := by
          rw [show k = ((2 * j + 1) + 7) + 1 by omega, oddStepIndices]
          simp only [hn_odd, ↓reduceIte, hstep1]
          rw [oddStepIndices_three_two_pow_mul_b13 (2 * j + 1) 7 13, h13_idx]
          simp only [List.map_cons, List.map_nil]
          congr 1; congr 1
          · omega
          · congr 1; omega
        have hd3 : oddStepCount 3 k n = 3 := by unfold oddStepCount; rw [hidx]; rfl
        have hspec := (mersenne_odd_depth_strata_exact_formula_and_d2_miracle (r := 2) (by decide) hreach).2.1
        have h3 : (2 ^ 2 - 1 : ℕ) = 3 := by decide
        simp only [h3, hd3, hidx] at hspec
        have hrev : [0, 2 * j + 2, 2 * j + 5].reverse = [2 * j + 5, 2 * j + 2, 0] := rfl
        rw [hrev, show Finset.range 3 = {0, 1, 2} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hspec
        simp only [List.getD_cons_zero, List.getD_cons_succ] at hspec
        have hc0 : mersenneStratumCoeff ((3 : ℕ) : ℤ) 0 = 2 := rfl
        have hc1 : mersenneStratumCoeff ((3 : ℕ) : ℤ) 1 = 0 := rfl
        have hc2 : mersenneStratumCoeff ((3 : ℕ) : ℤ) 2 = -6 := rfl
        rw [hc0, hc1, hc2, zero_mul, zero_add, pow_zero, mul_one] at hspec
        have h3_cast : ((3 : ℕ) : ℤ) = 3 := rfl
        have h27 : (3 : ℤ) ^ 3 = 27 := by decide
        rw [h3_cast, h27] at hspec
        refine ⟨n, k, hn_gt1, hreach, hd3, ?_⟩
        rw [hspec, ← ha_eq]
        push_cast
        rw [h2a]; ring
      · -- Even `a = 6 + 2*j`: explicit `n = (106 * 4^j - 1) / 3`!
        set j : ℕ := (a - 6) / 2
        have ha_eq : a = 2 * j + 6 := by omega
        have h4j_mod3 : (106 * 4 ^ j) % 3 = 1 := by
          have h4m : 4 ^ j % 3 = 1 := by
            induction j with
            | zero => rfl
            | succ j ih => rw [pow_succ, Nat.mul_mod, ih]
          rw [Nat.mul_mod, h4m]
        set n : ℕ := (106 * 4 ^ j - 1) / 3
        have h3n1 : 3 * n + 1 = 106 * 4 ^ j := by
          have h4pos : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
          dsimp only [n]; omega
        have hn_gt1 : 1 < n := by
          have h4pos : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
          omega
        have hn_odd : n % 2 = 1 := by
          have h4pos : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
          omega
        have hstep1 : affCompStepNat 3 n = 53 * 2 ^ (2 * j) := by
          unfold affCompStepNat
          have hne0 : ¬ n % 2 = 0 := by omega
          simp only [hne0, ↓reduceIte, h3n1]
          have hrew : 106 * 4 ^ j = 2 * (53 * 2 ^ (2 * j)) := by
            have h42 : 4 ^ j = 2 ^ (2 * j) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
            rw [h42]; ring
          rw [hrew, Nat.mul_div_right _ (by decide : 0 < 2)]
        have h53_reach : (affCompStepNat 3)^[9] 53 = 1 := by decide
        have h53_idx : oddStepIndices 3 9 53 = [0, 5] := by decide
        set k : ℕ := 2 * j + 10
        have hreach : (affCompStepNat 3)^[k] n = 1 := by
          rw [show k = (2 * j + 9) + 1 by omega,
            Function.iterate_succ_apply, hstep1, add_comm (2 * j) 9,
            Function.iterate_add_apply, affCompStepNat_three_two_pow_mul_b13, h53_reach]
        have hidx : oddStepIndices 3 k n = [0, 2 * j + 1, 2 * j + 6] := by
          rw [show k = (2 * j + 9) + 1 by omega, oddStepIndices]
          simp only [hn_odd, ↓reduceIte, hstep1]
          rw [oddStepIndices_three_two_pow_mul_b13 (2 * j) 9 53, h53_idx]
          simp only [List.map_cons, List.map_nil]
          congr 1; congr 1
          · omega
          · congr 1; omega
        have hd3 : oddStepCount 3 k n = 3 := by unfold oddStepCount; rw [hidx]; rfl
        have hspec := (mersenne_odd_depth_strata_exact_formula_and_d2_miracle (r := 2) (by decide) hreach).2.1
        have h3 : (2 ^ 2 - 1 : ℕ) = 3 := by decide
        simp only [h3, hd3, hidx] at hspec
        have hrev : [0, 2 * j + 1, 2 * j + 6].reverse = [2 * j + 6, 2 * j + 1, 0] := rfl
        rw [hrev, show Finset.range 3 = {0, 1, 2} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hspec
        simp only [List.getD_cons_zero, List.getD_cons_succ] at hspec
        have hc0 : mersenneStratumCoeff ((3 : ℕ) : ℤ) 0 = 2 := rfl
        have hc1 : mersenneStratumCoeff ((3 : ℕ) : ℤ) 1 = 0 := rfl
        have hc2 : mersenneStratumCoeff ((3 : ℕ) : ℤ) 2 = -6 := rfl
        rw [hc0, hc1, hc2, zero_mul, zero_add, pow_zero, mul_one] at hspec
        have h3_cast : ((3 : ℕ) : ℤ) = 3 := rfl
        have h27 : (3 : ℤ) ^ 3 = 27 := by decide
        rw [h3_cast, h27] at hspec
        refine ⟨n, k, hn_gt1, hreach, hd3, ?_⟩
        rw [hspec, ← ha_eq]
        push_cast
        rw [h2a]; ring
  · -- Explicit prime verification: hits {5, 11, 13, 23}, misses {7, 17, 31}
    refine ⟨⟨3, by decide⟩, ⟨8, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ?_, ?_, ?_⟩
    · rintro ⟨m, hm⟩
      have h2_3 : (2 : ZMod 7) ^ 3 = 1 := by decide
      have hsplit : m = m % 3 + 3 * (m / 3) := by linarith [Nat.mod_add_div m 3]
      rw [hsplit, pow_add, pow_mul, h2_3, one_pow, mul_one] at hm
      have hlt : m % 3 < 3 := Nat.mod_lt m (by decide)
      interval_cases (m % 3) <;> exact absurd hm (by decide)
    · rintro ⟨m, hm⟩
      have h2_8 : (2 : ZMod 17) ^ 8 = 1 := by decide
      have hsplit : m = m % 8 + 8 * (m / 8) := by linarith [Nat.mod_add_div m 8]
      rw [hsplit, pow_add, pow_mul, h2_8, one_pow, mul_one] at hm
      have hlt : m % 8 < 8 := Nat.mod_lt m (by decide)
      interval_cases (m % 8) <;> exact absurd hm (by decide)
    · rintro ⟨m, hm⟩
      have h2_5 : (2 : ZMod 31) ^ 5 = 1 := by decide
      have hsplit : m = m % 5 + 5 * (m / 5) := by linarith [Nat.mod_add_div m 5]
      rw [hsplit, pow_add, pow_mul, h2_5, one_pow, mul_one] at hm
      have hlt : m % 5 < 5 := Nat.mod_lt m (by decide)
      interval_cases (m % 5) <;> exact absurd hm (by decide)
  · -- Sharp contrast at q = 3: d = 1 ALREADY surjects onto all 6 pairs of ZMod 3 x (ZMod 3)^*!
    intro u v hv
    have hu : u = 0 ∨ u = 1 ∨ u = 2 := by
      fin_cases u
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hv' : v = 1 ∨ v = 2 := by
      fin_cases v
      · exact absurd rfl hv
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hu with rfl | rfl | rfl <;> rcases hv' with rfl | rfl
    · exact ⟨21, 6, by decide, by decide, by decide, by decide, by
        have hp : affPhiPrefixNat 3 6 21 = 1 := by decide
        rw [hp]; decide⟩
    · exact ⟨42, 7, by decide, by decide, by decide, by decide, by
        have hp : affPhiPrefixNat 3 7 42 = 2 := by decide
        rw [hp]; decide⟩
    · exact ⟨85, 8, by decide, by decide, by decide, by decide, by
        have hp : affPhiPrefixNat 3 8 85 = 1 := by decide
        rw [hp]; decide⟩
    · exact ⟨10, 5, by decide, by decide, by decide, by decide, by
        have hp : affPhiPrefixNat 3 5 10 = 2 := by decide
        rw [hp]; decide⟩
    · exact ⟨5, 4, by decide, by decide, by decide, by decide, by
        have hp : affPhiPrefixNat 3 4 5 = 1 := by decide
        rw [hp]; decide⟩
    · exact ⟨170, 9, by decide, by decide, by decide, by decide, by
        have hp : affPhiPrefixNat 3 9 170 = 2 := by decide
        rw [hp]; decide⟩

private theorem orderOf_two_pos_odd_b13 {M : ℕ} (_hM2 : 2 ≤ M) (hModd : M % 2 = 1) :
    0 < orderOf (2 : ZMod M) := by
  have : NeZero M := ⟨by omega⟩
  have hcop : Nat.Coprime 2 M := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hu2 : IsUnit (2 : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).mpr hcop
  apply orderOf_pos_iff.mpr
  apply isOfFinOrder_iff_pow_eq_one.mpr
  have hfin : IsOfFinOrder hu2.unit := isOfFinOrder_of_finite hu2.unit
  rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨e, he, hpow⟩
  refine ⟨e, he, ?_⟩
  have hc := congrArg Units.val hpow
  simpa [hu2.unit_spec] using hc

private theorem mersenne_single_stratum_card_bound_b13 {r d M : ℕ} (hr : 2 ≤ r)
    (hM2 : 2 ≤ M) (hModd : M % 2 = 1) :
    let p : ℕ := 2 ^ r - 1
    let t : ℕ := orderOf (2 : ZMod M)
    ∃ A : Finset (ZMod M × ZMod M),
      A.card ≤ M * (if d = 0 then 1 else t ^ (max 1 (d - 1))) ∧
      ∀ n k : ℕ, (affCompStepNat p)^[k] n = 1 → oddStepCount p k n = d →
        ((n : ZMod M), (((2 : ℤ) ^ k - (p : ℤ) * (affPhiPrefixNat p k n : ℤ) : ℤ) : ZMod M)) ∈ A := by
  intro p t
  have : NeZero M := ⟨by omega⟩
  have ht_pos : 0 < t := orderOf_two_pos_odd_b13 hM2 hModd
  -- Helper: given a finset `R : Finset (ZMod M)` of allowed values of `p^d n - z`,
  -- the set of pairs `(u, p^d * u - r)` for `u ∈ univ, r ∈ R` has card `≤ M * R.card`!
  have hlift : ∀ R : Finset (ZMod M),
      ∃ A : Finset (ZMod M × ZMod M), A.card ≤ M * R.card ∧
        ∀ u v : ZMod M, ((p : ZMod M) ^ d * u - v) ∈ R → (u, v) ∈ A := by
    intro R
    set g : ZMod M × ZMod M → ZMod M × ZMod M := fun ur => (ur.1, (p : ZMod M) ^ d * ur.1 - ur.2)
    refine ⟨((Finset.univ : Finset (ZMod M)) ×ˢ R).image g, ?_, ?_⟩
    · calc (((Finset.univ : Finset (ZMod M)) ×ˢ R).image g).card
          ≤ ((Finset.univ : Finset (ZMod M)) ×ˢ R).card := Finset.card_image_le
        _ = (Finset.univ : Finset (ZMod M)).card * R.card := Finset.card_product _ _
        _ = M * R.card := by rw [Finset.card_univ, ZMod.card M]
    · intro u v hmem
      refine Finset.mem_image.mpr ⟨(u, (p : ZMod M) ^ d * u - v),
        Finset.mem_product.mpr ⟨Finset.mem_univ u, hmem⟩, ?_⟩
      dsimp only [g]; ext <;> [rfl; ring]
  by_cases hd0 : d = 0
  · subst hd0
    rcases hlift ({0} : Finset (ZMod M)) with ⟨A, hcard, hmem⟩
    refine ⟨A, by simpa using hcard, ?_⟩
    intro n k hreach hcnt
    have h0 := (mersenne_odd_depth_strata_exact_formula_and_d2_miracle hr hreach).2.2.1 hcnt
    apply hmem
    simp only [Finset.mem_singleton, pow_zero, one_mul]
    have hc : (((n : ℤ) - ((2 : ℤ) ^ k - (p : ℤ) * (affPhiPrefixNat p k n : ℤ)) : ℤ) : ZMod M) = 0 := by
      rw [h0, sub_self, Int.cast_zero]
    push_cast at hc ⊢; exact hc
  · by_cases hd1 : d = 1
    · subst hd1
      set f1 : Fin t → ZMod M := fun e => (((p : ℤ) - 1 : ℤ) : ZMod M) * (2 : ZMod M) ^ e.1
      set R1 : Finset (ZMod M) := (Finset.univ : Finset (Fin t)).image f1
      have hR1_card : R1.card ≤ t := by
        calc R1.card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
          _ = t := Fintype.card_fin t
      rcases hlift R1 with ⟨A, hcard, hmem⟩
      refine ⟨A, ?_, ?_⟩
      · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show max 1 (1 - 1) = 1 by decide, pow_one]
        exact le_trans hcard (Nat.mul_le_mul_left M hR1_card)
      · intro n k hreach hcnt
        rcases (mersenne_odd_depth_strata_exact_formula_and_d2_miracle hr hreach).2.2.2.1 hcnt with ⟨c, hc⟩
        apply hmem
        refine Finset.mem_image.mpr ⟨⟨c % t, Nat.mod_lt c ht_pos⟩, Finset.mem_univ _, ?_⟩
        dsimp only [f1]
        have hcast := congrArg (Int.cast : ℤ → ZMod M) hc
        push_cast at hcast ⊢
        rw [pow_one, hcast, ← pow_mod_orderOf (2 : ZMod M) c]
    · -- General `d ≥ 2`: `mersenneStratumCoeff p 1 = 0`, so sum depends ONLY on `d - 1` exponents!
      have hd2 : 2 ≤ d := by omega
      set fD : (Fin (d - 1) → Fin t) → ZMod M := fun e =>
        (((p : ℤ) - 1 : ℤ) : ZMod M) * (2 : ZMod M) ^ (e ⟨0, by omega⟩).1 +
          ∑ i : Fin (d - 2),
            (((p : ℤ) - (p : ℤ) ^ (i.1 + 2) : ℤ) : ZMod M) * (2 : ZMod M) ^ (e ⟨i.1 + 1, by omega⟩).1
      set RD : Finset (ZMod M) := (Finset.univ : Finset (Fin (d - 1) → Fin t)).image fD
      have hRD_card : RD.card ≤ t ^ (d - 1) := by
        calc RD.card ≤ (Finset.univ : Finset (Fin (d - 1) → Fin t)).card := Finset.card_image_le
          _ = Fintype.card (Fin (d - 1) → Fin t) := rfl
          _ = t ^ (d - 1) := by simp [Fintype.card_fin]
      rcases hlift RD with ⟨A, hcard, hmem⟩
      refine ⟨A, ?_, ?_⟩
      · simp only [hd0, ↓reduceIte, show max 1 (d - 1) = d - 1 by omega]
        exact le_trans hcard (Nat.mul_le_mul_left M hRD_card)
      · intro n k hreach hcnt
        have hsum := (mersenne_odd_depth_strata_exact_formula_and_d2_miracle hr hreach).2.1
        rw [hcnt] at hsum
        set L : List ℕ := (oddStepIndices p k n).reverse
        let e : Fin (d - 1) → Fin t := fun j =>
          if j.1 = 0 then ⟨L.getD 0 0 % t, Nat.mod_lt _ ht_pos⟩
          else ⟨L.getD (j.1 + 1) 0 % t, Nat.mod_lt _ ht_pos⟩
        apply hmem
        refine Finset.mem_image.mpr ⟨e, Finset.mem_univ e, ?_⟩
        have hcast := congrArg (Int.cast : ℤ → ZMod M) hsum
        push_cast at hcast ⊢
        rw [hcast]
        -- Split `Finset.range d` into `m = 0`, `m = 1` (coeff 0!), and `m = i + 2` (`i < d - 2`)!
        have hd_split : d = (d - 2) + 2 := by omega
        have hrange_split :
            (∑ m ∈ Finset.range d, (mersenneStratumCoeff (p : ℤ) m : ZMod M) * (2 : ZMod M) ^ (L.getD m 0)) =
            (((p : ℤ) - 1 : ℤ) : ZMod M) * (2 : ZMod M) ^ (L.getD 0 0) +
              ∑ i ∈ Finset.range (d - 2),
                (((p : ℤ) - (p : ℤ) ^ (i + 2) : ℤ) : ZMod M) * (2 : ZMod M) ^ (L.getD (i + 2) 0) := by
          conv_lhs => rw [hd_split, show (d - 2) + 2 = ((d - 2) + 1) + 1 by omega, Finset.sum_range_succ']
          rw [Finset.sum_range_succ']
          have hc0 : mersenneStratumCoeff (p : ℤ) 0 = (p : ℤ) - 1 := rfl
          have hc1 : mersenneStratumCoeff (p : ℤ) 1 = 0 := by unfold mersenneStratumCoeff; simp
          rw [hc0, hc1, Int.cast_zero, zero_mul, add_zero, add_comm]
          congr 1
        rw [hrange_split]
        dsimp only [fD]
        have he0 : (e ⟨0, by omega⟩).1 = L.getD 0 0 % t := by dsimp only [e]; simp
        rw [he0, pow_mod_orderOf]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range (fun i =>
          (((p : ℤ) - (p : ℤ) ^ (i + 2) : ℤ) : ZMod M) * (2 : ZMod M) ^ (L.getD (i + 2) 0)) (d - 2)]
        apply Finset.sum_congr rfl
        intro i _
        have hei : (e ⟨i.1 + 1, by omega⟩).1 = L.getD (i.1 + 2) 0 % t := by
          dsimp only [e]
          simp only [show i.1 + 1 ≠ 0 by omega, ↓reduceIte, show i.1 + 1 + 1 = i.1 + 2 by omega]
        rw [hei, pow_mod_orderOf]

private theorem two_pow_sub_one_coprime_prime_gt_b13 {r t : ℕ} (hr : 2 ≤ r)
    (ht_prime : Nat.Prime t) (ht_gt : 2 ^ r - 1 < t) :
    Nat.Coprime (2 ^ t - 1) (2 * (2 ^ r - 1) * ((2 ^ r - 1) - 1)) := by
  set p : ℕ := 2 ^ r - 1
  have hp3 : 3 ≤ p := mersenne_ge_three_b13 hr
  have ht3 : 3 ≤ t := by omega
  have h2t_ge2 : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
  -- Helper: any prime `q ≤ p` does NOT divide `2^t - 1`!
  have hno_small_prime : ∀ q : ℕ, Nat.Prime q → q ≤ p → ¬ q ∣ (2 ^ t - 1) := by
    intro q hq hqp hqd
    have hq_ne2 : q ≠ 2 := by
      intro hq2; rw [hq2] at hqd
      have hev : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
      rcases hev with ⟨m, hm⟩; omega
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have : NeZero q := ⟨hq.ne_zero⟩
    have hpow1 : (2 : ZMod q) ^ t = 1 := by
      have hmod : 2 ^ t ≡ 1 [MOD q] := by
        rcases hqd with ⟨c, hc⟩
        have h1 : 2 ^ t = 1 + q * c := by omega
        rw [h1, Nat.ModEq, Nat.add_mul_mod_self_left]
      simpa using (ZMod.natCast_eq_natCast_iff (2 ^ t) 1 q).mpr hmod
    have hdvd_t : orderOf (2 : ZMod q) ∣ t := orderOf_dvd_of_pow_eq_one hpow1
    have hord_ne1 : orderOf (2 : ZMod q) ≠ 1 := by
      intro h1
      have h21 : (2 : ZMod q) = 1 := by simpa [h1] using pow_orderOf_eq_one (2 : ZMod q)
      have hmod := (ZMod.natCast_eq_natCast_iff 2 1 q).mp (by simpa using h21)
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 2 < q), Nat.mod_eq_of_lt (by omega : 1 < q)] at hmod
      omega
    have hord_eq_t : orderOf (2 : ZMod q) = t := (ht_prime.eq_one_or_self_of_dvd _ hdvd_t).resolve_left hord_ne1
    have hcop2q : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
      intro h2q; exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm)
    have hu2 : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop2q
    have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
    have hdvd_card : orderOf hu2.unit ∣ q - 1 := by rw [← hcard]; exact orderOf_dvd_card
    have hord_eq_u : orderOf (2 : ZMod q) = orderOf hu2.unit := by
      have h := orderOf_units (y := hu2.unit)
      rw [hu2.unit_spec] at h
      exact h
    have hle : orderOf hu2.unit ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd_card
    omega
  -- Now prove coprimality by contradiction on a shared prime factor!
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  set q := (Nat.gcd (2 ^ t - 1) (2 * p * (p - 1))).minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime hne1
  have hq_dvd_g : q ∣ Nat.gcd (2 ^ t - 1) (2 * p * (p - 1)) := Nat.minFac_dvd _
  have hq_dvd_L : q ∣ 2 ^ t - 1 := dvd_trans hq_dvd_g (Nat.gcd_dvd_left _ _)
  have hq_dvd_R : q ∣ 2 * p * (p - 1) := dvd_trans hq_dvd_g (Nat.gcd_dvd_right _ _)
  have hq_le_p : q ≤ p := by
    rcases hq_prime.dvd_mul.mp hq_dvd_R with h2p | hpm1
    · rcases hq_prime.dvd_mul.mp h2p with h2 | hp'
      · have := Nat.le_of_dvd (by decide) h2; omega
      · exact Nat.le_of_dvd (by omega) hp'
    · have := Nat.le_of_dvd (by omega) hpm1; omega
  exact hno_small_prime q hq_prime hq_le_p hq_dvd_L

/-- **§2C (`[JK3]`): Universal Finite-Depth Odd-Stratum `S_d^+` Adelic Incompleteness Theorem**.
For EVERY Mersenne prime `p = 2^r - 1` (`r ≥ 2`) and EVERY depth bound `d : ℕ`:
1. **Single-Stratum & Union Cardinality Bounds (ALL odd moduli `M ≥ 2`)**:
   - If `1 ≤ d`: `S_d^{(p)+}` projects to `≤ M * ord_M(2)^{max 1 (d - 1)}` pairs in `(ZMod M)^2`;
   - For ALL `d : ℕ`: `⋃_{j ≤ d} S_j^{(p)+}` projects to
     `≤ M * (1 + ∑ j ∈ Finset.Icc 1 d, ord_M(2)^{max 1 (j - 1)})` pairs in `(ZMod M)^2`!
2. **Explicit Mersenne-Prime Incompleteness (`q = 31, 127, 8191`)**:
   - `q = 31` (`ord = 5`): `⋃_{j ≤ 2} S_j^{(p)+}` hits `≤ 31 * 11 < 31^2` (`≤ 11/31`) and `S_3^{(p)+}` hits `≤ 31 * 25 < 31^2`;
   - `q = 127` (`ord = 7`): `⋃_{j ≤ 3} S_j^{(p)+}` hits `≤ 127 * 64 < 127^2`;
   - `q = 8191` (`ord = 13`): `⋃_{j ≤ 4} S_j^{(p)+}` hits `≤ 8191 * 2393 < 8191^2`!
3. **Unconditional ALL-`d` Arbitrarily-Small-Density Profinite Collapse (`∀ d, ∀ ε > 0`)**:
   For EVERY `d : ℕ` and EVERY `ε > 0`, there exists an odd modulus `M ≥ 2` with
   `Nat.Coprime M (2 * p * (p - 1))` such that `⋃_{j ≤ d} S_j^{(p)+}` covers strictly less than
   `ε` of `(ZMod M)^2` (whereas full `B_p(1)` covers `100%` of `(ZMod M)^2`!) — proving `d → ∞` is
   strictly necessary for adelic density! -/
theorem universal_finite_depth_strata_adelic_incompleteness {r : ℕ} (hr : 2 ≤ r) :
    let p : ℕ := 2 ^ r - 1
    (∀ d M : ℕ, 1 ≤ d → 2 ≤ M → M % 2 = 1 →
      ∃ A : Finset (ZMod M × ZMod M),
        A.card ≤ M * (orderOf (2 : ZMod M)) ^ (max 1 (d - 1)) ∧
        ∀ n k : ℕ, (affCompStepNat p)^[k] n = 1 → oddStepCount p k n = d →
          ((n : ZMod M), (((2 : ℤ) ^ k - (p : ℤ) * (affPhiPrefixNat p k n : ℤ) : ℤ) : ZMod M)) ∈ A) ∧
    (∀ d M : ℕ, 2 ≤ M → M % 2 = 1 →
      ∃ U : Finset (ZMod M × ZMod M),
        U.card ≤ M * (1 + ∑ j ∈ Finset.Icc 1 d, (orderOf (2 : ZMod M)) ^ (max 1 (j - 1))) ∧
        ∀ n k : ℕ, (affCompStepNat p)^[k] n = 1 → oddStepCount p k n ≤ d →
          ((n : ZMod M), (((2 : ℤ) ^ k - (p : ℤ) * (affPhiPrefixNat p k n : ℤ) : ℤ) : ZMod M)) ∈ U) ∧
    ((∃ U : Finset (ZMod 31 × ZMod 31), U.card ≤ 31 * 11 ∧ U.card < 31 * 31 ∧
        ∀ n k : ℕ, (affCompStepNat p)^[k] n = 1 → oddStepCount p k n ≤ 2 →
          ((n : ZMod 31), (((2 : ℤ) ^ k - (p : ℤ) * (affPhiPrefixNat p k n : ℤ) : ℤ) : ZMod 31)) ∈ U) ∧
      (∃ A : Finset (ZMod 31 × ZMod 31), A.card ≤ 31 * 25 ∧ A.card < 31 * 31 ∧
        ∀ n k : ℕ, (affCompStepNat p)^[k] n = 1 → oddStepCount p k n = 3 →
          ((n : ZMod 31), (((2 : ℤ) ^ k - (p : ℤ) * (affPhiPrefixNat p k n : ℤ) : ℤ) : ZMod 31)) ∈ A) ∧
      (∃ U : Finset (ZMod 127 × ZMod 127), U.card ≤ 127 * 64 ∧ U.card < 127 * 127 ∧
        ∀ n k : ℕ, (affCompStepNat p)^[k] n = 1 → oddStepCount p k n ≤ 3 →
          ((n : ZMod 127), (((2 : ℤ) ^ k - (p : ℤ) * (affPhiPrefixNat p k n : ℤ) : ℤ) : ZMod 127)) ∈ U) ∧
      (∃ U : Finset (ZMod 8191 × ZMod 8191), U.card ≤ 8191 * 2393 ∧ U.card < 8191 * 8191 ∧
        ∀ n k : ℕ, (affCompStepNat p)^[k] n = 1 → oddStepCount p k n ≤ 4 →
          ((n : ZMod 8191), (((2 : ℤ) ^ k - (p : ℤ) * (affPhiPrefixNat p k n : ℤ) : ℤ) : ZMod 8191)) ∈ U)) ∧
    (∀ (d : ℕ) (ε : ℝ), 0 < ε →
      ∃ M : ℕ, 2 ≤ M ∧ Nat.Coprime M (2 * p * (p - 1)) ∧
        ∃ U : Finset (ZMod M × ZMod M),
          (U.card : ℝ) < ε * ((M * M : ℕ) : ℝ) ∧
          ∀ n k : ℕ, (affCompStepNat p)^[k] n = 1 → oddStepCount p k n ≤ d →
            ((n : ZMod M), (((2 : ℤ) ^ k - (p : ℤ) * (affPhiPrefixNat p k n : ℤ) : ℤ) : ZMod M)) ∈ U) := by
  intro p
  have hsingle : ∀ d M : ℕ, 1 ≤ d → 2 ≤ M → M % 2 = 1 →
      ∃ A : Finset (ZMod M × ZMod M),
        A.card ≤ M * (orderOf (2 : ZMod M)) ^ (max 1 (d - 1)) ∧
        ∀ n k : ℕ, (affCompStepNat p)^[k] n = 1 → oddStepCount p k n = d →
          ((n : ZMod M), (((2 : ℤ) ^ k - (p : ℤ) * (affPhiPrefixNat p k n : ℤ) : ℤ) : ZMod M)) ∈ A := by
    intro d M hd1 hM2 hModd
    rcases mersenne_single_stratum_card_bound_b13 (d := d) hr hM2 hModd with ⟨A, hcard, hmem⟩
    have hd0 : d ≠ 0 := by omega
    simp only [hd0, ↓reduceIte] at hcard
    exact ⟨A, hcard, hmem⟩
  have hunion : ∀ d M : ℕ, 2 ≤ M → M % 2 = 1 →
      ∃ U : Finset (ZMod M × ZMod M),
        U.card ≤ M * (1 + ∑ j ∈ Finset.Icc 1 d, (orderOf (2 : ZMod M)) ^ (max 1 (j - 1))) ∧
        ∀ n k : ℕ, (affCompStepNat p)^[k] n = 1 → oddStepCount p k n ≤ d →
          ((n : ZMod M), (((2 : ℤ) ^ k - (p : ℤ) * (affPhiPrefixNat p k n : ℤ) : ℤ) : ZMod M)) ∈ U := by
    intro d M hM2 hModd
    have hex : ∀ j : ℕ, ∃ A : Finset (ZMod M × ZMod M),
        A.card ≤ M * (if j = 0 then 1 else (orderOf (2 : ZMod M)) ^ (max 1 (j - 1))) ∧
        ∀ n k : ℕ, (affCompStepNat p)^[k] n = 1 → oddStepCount p k n = j →
          ((n : ZMod M), (((2 : ℤ) ^ k - (p : ℤ) * (affPhiPrefixNat p k n : ℤ) : ℤ) : ZMod M)) ∈ A :=
      fun j => mersenne_single_stratum_card_bound_b13 (d := j) hr hM2 hModd
    choose A hA_card hA_mem using hex
    refine ⟨(Finset.range (d + 1)).biUnion A, ?_, ?_⟩
    · calc ((Finset.range (d + 1)).biUnion A).card
          ≤ ∑ j ∈ Finset.range (d + 1), (A j).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.range (d + 1),
              M * (if j = 0 then 1 else (orderOf (2 : ZMod M)) ^ (max 1 (j - 1))) :=
            Finset.sum_le_sum fun j _ => hA_card j
        _ = M * ∑ j ∈ Finset.range (d + 1),
              (if j = 0 then 1 else (orderOf (2 : ZMod M)) ^ (max 1 (j - 1))) := by
            rw [← Finset.mul_sum]
        _ = M * (1 + ∑ j ∈ Finset.Icc 1 d, (orderOf (2 : ZMod M)) ^ (max 1 (j - 1))) := by
            congr 1
            rw [Finset.sum_range_succ']
            simp only [↓reduceIte, add_comm]
            congr 1
            have hbi : (Finset.range d).image (· + 1) = Finset.Icc 1 d := by
              ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
              constructor
              · rintro ⟨a, ha, rfl⟩; omega
              · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
            rw [← hbi, Finset.sum_image (fun a _ b _ hab => by omega)]
            apply Finset.sum_congr rfl
            intro a _
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    · intro n k hreach hle
      exact Finset.mem_biUnion.mpr ⟨oddStepCount p k n, Finset.mem_range.mpr (by omega),
        hA_mem (oddStepCount p k n) n k hreach rfl⟩
  refine ⟨hsingle, hunion, ?_, ?_⟩
  · -- Explicit Mersenne primes 31 (ord 5), 127 (ord 7), 8191 (ord 13)
    have hord31 : orderOf (2 : ZMod 31) ≤ 5 :=
      Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod 31) ^ 5 = 1))
    have hord127 : orderOf (2 : ZMod 127) ≤ 7 :=
      Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod 127) ^ 7 = 1))
    have hord8191 : orderOf (2 : ZMod 8191) ≤ 13 :=
      Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod 8191) ^ 13 = 1))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hunion 2 31 (by decide) (by decide) with ⟨U, hcard, hmem⟩
      have hsum : 1 + ∑ j ∈ Finset.Icc 1 2, (orderOf (2 : ZMod 31)) ^ (max 1 (j - 1)) ≤ 11 := by
        rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : 1 ≠ 2)]
        have h1 : orderOf (2 : ZMod 31) ^ max 1 (1 - 1) ≤ 5 := by simpa using hord31
        have h2 : orderOf (2 : ZMod 31) ^ max 1 (2 - 1) ≤ 5 := by simpa using hord31
        omega
      have hle : U.card ≤ 31 * 11 := le_trans hcard (Nat.mul_le_mul_left 31 hsum)
      exact ⟨U, hle, by omega, hmem⟩
    · rcases hsingle 3 31 (by decide) (by decide) (by decide) with ⟨A, hcard, hmem⟩
      have hpow : orderOf (2 : ZMod 31) ^ max 1 (3 - 1) ≤ 25 := by
        calc orderOf (2 : ZMod 31) ^ max 1 (3 - 1) = orderOf (2 : ZMod 31) ^ 2 := rfl
          _ ≤ 5 ^ 2 := Nat.pow_le_pow_left hord31 2
          _ = 25 := by decide
      have hle : A.card ≤ 31 * 25 := le_trans hcard (Nat.mul_le_mul_left 31 hpow)
      exact ⟨A, hle, by omega, hmem⟩
    · rcases hunion 3 127 (by decide) (by decide) with ⟨U, hcard, hmem⟩
      have hsum : 1 + ∑ j ∈ Finset.Icc 1 3, (orderOf (2 : ZMod 127)) ^ (max 1 (j - 1)) ≤ 64 := by
        rw [show Finset.Icc 1 3 = {1, 2, 3} by decide,
          Finset.sum_insert (by decide), Finset.sum_pair (by decide : 2 ≠ 3)]
        have h1 : orderOf (2 : ZMod 127) ^ max 1 (1 - 1) ≤ 7 := by simpa using hord127
        have h2 : orderOf (2 : ZMod 127) ^ max 1 (2 - 1) ≤ 7 := by simpa using hord127
        have h3 : orderOf (2 : ZMod 127) ^ max 1 (3 - 1) ≤ 49 := by
          calc orderOf (2 : ZMod 127) ^ max 1 (3 - 1) = orderOf (2 : ZMod 127) ^ 2 := rfl
            _ ≤ 7 ^ 2 := Nat.pow_le_pow_left hord127 2
            _ = 49 := by decide
        omega
      have hle : U.card ≤ 127 * 64 := le_trans hcard (Nat.mul_le_mul_left 127 hsum)
      exact ⟨U, hle, by omega, hmem⟩
    · rcases hunion 4 8191 (by decide) (by decide) with ⟨U, hcard, hmem⟩
      have hsum : 1 + ∑ j ∈ Finset.Icc 1 4, (orderOf (2 : ZMod 8191)) ^ (max 1 (j - 1)) ≤ 2393 := by
        rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_pair (by decide : 3 ≠ 4)]
        have h1 : orderOf (2 : ZMod 8191) ^ max 1 (1 - 1) ≤ 13 := by simpa using hord8191
        have h2 : orderOf (2 : ZMod 8191) ^ max 1 (2 - 1) ≤ 13 := by simpa using hord8191
        have h3 : orderOf (2 : ZMod 8191) ^ max 1 (3 - 1) ≤ 169 := by
          calc orderOf (2 : ZMod 8191) ^ max 1 (3 - 1) = orderOf (2 : ZMod 8191) ^ 2 := rfl
            _ ≤ 13 ^ 2 := Nat.pow_le_pow_left hord8191 2
            _ = 169 := by decide
        have h4 : orderOf (2 : ZMod 8191) ^ max 1 (4 - 1) ≤ 2197 := by
          calc orderOf (2 : ZMod 8191) ^ max 1 (4 - 1) = orderOf (2 : ZMod 8191) ^ 3 := rfl
            _ ≤ 13 ^ 3 := Nat.pow_le_pow_left hord8191 3
            _ = 2197 := by decide
        omega
      have hle : U.card ≤ 8191 * 2393 := le_trans hcard (Nat.mul_le_mul_left 8191 hsum)
      exact ⟨U, hle, by omega, hmem⟩
  · -- Unconditional ALL-`d` arbitrarily-small-density collapse (`∀ d, ∀ ε > 0`)!
    intro d ε hε
    set k : ℕ := max 1 (d - 1)
    have hk1 : 1 ≤ k := le_max_left 1 (d - 1)
    set B : ℕ := Nat.ceil (1 / ε) + 1
    have hB_pos : 1 ≤ B := by dsimp only [B]; omega
    have hB_gt : 1 / ε < (B : ℝ) := by
      have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
      have h2 : (Nat.ceil (1 / ε) : ℝ) < (B : ℝ) := by dsimp only [B]; push_cast; linarith
      linarith
    have hB_eps : (1 : ℝ) < (B : ℝ) * ε := by
      have hmul := mul_lt_mul_of_pos_right hB_gt hε
      rwa [one_div_mul_cancel hε.ne'] at hmul
    set C : ℕ := 2 * B * (d + 1) * (2 * (k + 1)) ^ k
    set N0 : ℕ := max (p + 1) ((k + 1) * (C + 1))
    obtain ⟨t, ht_ge, ht_prime⟩ := Nat.exists_infinite_primes N0
    have ht_gt_p : p < t := by
      have : p + 1 ≤ N0 := le_max_left _ _
      omega
    have hp3 : 3 ≤ p := mersenne_ge_three_b13 hr
    have ht_ge3 : 3 ≤ t := by omega
    set M : ℕ := 2 ^ t - 1
    have h2t_ge8 : 8 ≤ 2 ^ t := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht_ge3
    have hM2 : 2 ≤ M := by dsimp only [M]; omega
    have hModd : M % 2 = 1 := by
      have hev : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
      rcases hev with ⟨q0, hq0⟩; dsimp only [M]; omega
    have hM_cop : Nat.Coprime M (2 * p * (p - 1)) :=
      two_pow_sub_one_coprime_prime_gt_b13 hr ht_prime ht_gt_p
    rcases hunion d M hM2 hModd with ⟨U, hU_card, hU_mem⟩
    have hord_le : orderOf (2 : ZMod M) ≤ t := by
      have : NeZero M := ⟨by omega⟩
      have hpow1 : (2 : ZMod M) ^ t = 1 := by
        have hmod : 2 ^ t ≡ 1 [MOD M] := by
          have h1 : 2 ^ t = 1 + M := by dsimp only [M]; omega
          rw [h1, Nat.ModEq, Nat.add_mod_right]
        simpa using (ZMod.natCast_eq_natCast_iff (2 ^ t) 1 M).mpr hmod
      exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow1)
    have hsum_le : 1 + ∑ j ∈ Finset.Icc 1 d, (orderOf (2 : ZMod M)) ^ (max 1 (j - 1)) ≤ (d + 1) * t ^ k := by
      have hterm : ∀ j ∈ Finset.Icc 1 d, (orderOf (2 : ZMod M)) ^ (max 1 (j - 1)) ≤ t ^ k := by
        intro j hj
        have hj_le : j ≤ d := (Finset.mem_Icc.mp hj).2
        have hexp_le : max 1 (j - 1) ≤ k := by dsimp only [k]; omega
        calc (orderOf (2 : ZMod M)) ^ (max 1 (j - 1))
            ≤ t ^ (max 1 (j - 1)) := Nat.pow_le_pow_left hord_le _
          _ ≤ t ^ k := Nat.pow_le_pow_right (by omega) hexp_le
      have hsum_bd : ∑ j ∈ Finset.Icc 1 d, (orderOf (2 : ZMod M)) ^ (max 1 (j - 1)) ≤ d * t ^ k := by
        calc ∑ j ∈ Finset.Icc 1 d, (orderOf (2 : ZMod M)) ^ (max 1 (j - 1))
            ≤ ∑ _j ∈ Finset.Icc 1 d, t ^ k := Finset.sum_le_sum hterm
          _ = (Finset.Icc 1 d).card * t ^ k := Finset.sum_const _
          _ = d * t ^ k := by simp
      have h1_le : 1 ≤ t ^ k := Nat.one_le_pow k t (by omega)
      calc 1 + ∑ j ∈ Finset.Icc 1 d, (orderOf (2 : ZMod M)) ^ (max 1 (j - 1))
          ≤ t ^ k + d * t ^ k := by omega
        _ = (d + 1) * t ^ k := by ring
    -- Elementary `2 * B * (d + 1) * t^k ≤ 2^t` via `m = t / (k + 1)` and `m < 2^m`!
    set m : ℕ := t / (k + 1)
    have hm_ge : C + 1 ≤ m := by
      have hN0_le : (k + 1) * (C + 1) ≤ t := le_trans (le_max_right _ _) ht_ge
      exact (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr (by rw [mul_comm]; exact hN0_le)
    have hm_pos : 1 ≤ m := by omega
    have ht_le_mul : t ≤ 2 * (k + 1) * m := by
      have hdm := Nat.div_add_mod t (k + 1)
      have hmod_lt : t % (k + 1) < k + 1 := Nat.mod_lt t (by omega)
      have hkm : (k + 1) * 1 ≤ (k + 1) * m := Nat.mul_le_mul_left (k + 1) hm_pos
      have h1 : (k + 1) * m + t % (k + 1) ≤ (k + 1) * m + (k + 1) * m := by omega
      calc t = (k + 1) * m + t % (k + 1) := hdm.symm
        _ ≤ (k + 1) * m + (k + 1) * m := h1
        _ = 2 * (k + 1) * m := by ring
    have htk_le : t ^ k ≤ (2 * (k + 1)) ^ k * 2 ^ (k * m) := by
      have hm_le_2m : m ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
      calc t ^ k ≤ (2 * (k + 1) * m) ^ k := Nat.pow_le_pow_left ht_le_mul k
        _ = (2 * (k + 1)) ^ k * m ^ k := Nat.mul_pow _ _ k
        _ ≤ (2 * (k + 1)) ^ k * (2 ^ m) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_le_2m k)
        _ = (2 * (k + 1)) ^ k * 2 ^ (k * m) := by rw [← pow_mul, mul_comm m k]
    have hC_lt_2m : C < 2 ^ m := by
      have := Nat.lt_two_pow_self (n := m)
      omega
    have h2t_ge : 2 ^ m * 2 ^ (k * m) ≤ 2 ^ t := by
      have hle_exp : m + k * m ≤ t := by
        have hdm := Nat.div_add_mod t (k + 1)
        have hm_def : m = t / (k + 1) := rfl
        rw [← hm_def] at hdm
        have : m + k * m = (k + 1) * m := by ring
        omega
      calc 2 ^ m * 2 ^ (k * m) = 2 ^ (m + k * m) := (pow_add 2 m (k * m)).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) hle_exp
    have hbound_nat : B * ((d + 1) * t ^ k) < M := by
      have h1 : 2 * (B * ((d + 1) * t ^ k)) ≤ C * 2 ^ (k * m) := by
        have hrew : 2 * (B * ((d + 1) * t ^ k)) = (2 * B * (d + 1)) * t ^ k := by ring
        have hrew2 : C * 2 ^ (k * m) = (2 * B * (d + 1)) * ((2 * (k + 1)) ^ k * 2 ^ (k * m)) := by
          dsimp only [C]; ring
        rw [hrew, hrew2]
        exact Nat.mul_le_mul_left _ htk_le
      have h2 : C * 2 ^ (k * m) < 2 ^ m * 2 ^ (k * m) :=
        Nat.mul_lt_mul_of_pos_right hC_lt_2m (Nat.two_pow_pos (k * m))
      have h3 : 2 * (B * ((d + 1) * t ^ k)) < 2 ^ t := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h2t_ge)
      dsimp only [M]; omega
    have hU_lt : B * U.card < M * M := by
      have hU_le : U.card ≤ M * ((d + 1) * t ^ k) := le_trans hU_card (Nat.mul_le_mul_left M hsum_le)
      calc B * U.card ≤ B * (M * ((d + 1) * t ^ k)) := Nat.mul_le_mul_left B hU_le
        _ = M * (B * ((d + 1) * t ^ k)) := by ring
        _ < M * M := Nat.mul_lt_mul_of_pos_left hbound_nat (by omega)
    refine ⟨M, hM2, hM_cop, U, ?_, hU_mem⟩
    have hU_lt_R : (B : ℝ) * (U.card : ℝ) < ((M * M : ℕ) : ℝ) := by exact_mod_cast hU_lt
    have hB_pos_R : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
    have hmul_eps := mul_lt_mul_of_pos_right hU_lt_R hε
    have h1 : (U.card : ℝ) ≤ (B : ℝ) * ε * (U.card : ℝ) := by
      have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg U.card
      calc (U.card : ℝ) = 1 * (U.card : ℝ) := (one_mul _).symm
        _ ≤ ((B : ℝ) * ε) * (U.card : ℝ) := mul_le_mul_of_nonneg_right hB_eps.le hU0
    have h2 : (B : ℝ) * ε * (U.card : ℝ) < ε * ((M * M : ℕ) : ℝ) := by
      linarith
    linarith

/-! ## §3 (`[JL3]`): Complete `px + 1` Adelic Spectrum Closure (`1x + 1` Total Collapse & `5x + 1` `d = 1` `7`-Adic Collapse) -/

/-- **§3A (`[JL3A]`): `1x + 1` Total Adelic Collapse (`Φ_1(x) = -x` on 100% of `ℤ_[2]`)**.
1. **Exact `ℤ_[2]` Identity**: `∀ x : ℤ_[2], affPhi 1 1 _ _ x = -x`!
2. **Universal `1/M` Antidiagonal Collapse**: For EVERY `M ≥ 1`, `((n : ZMod M) + (-(n : ℤ) : ZMod M)) = 0`
   and the image of `n ↦ ((n : ZMod M), (-(n : ℤ) : ZMod M))` has exact cardinality `M` (`1/M` of `(ZMod M)^2`).
3. **Commutator Annihilation (`p = 1`)**: For EVERY odd `M ≥ 1` and `c : ℤ`, the two `2D`
   commutators `τ₁(u, z) = (u + (2·1)⁻¹, z - 2⁻¹ c)` and `τ₂(u, z) = (u + (2·1²)⁻¹, z - 2⁻¹ c)`
   are IDENTICAL (`τ₁ = τ₂`), annihilating the horizontal commutator `τ₁ τ₂⁻¹ = 1`! -/
theorem one_x_plus_one_total_collapse :
    (∀ x : ℤ_[2], affPhi 1 1 (by decide : Odd (1 : ℤ)) (by decide : Odd (1 : ℤ)) x = -x) ∧
    (∀ (M : ℕ) [NeZero M],
      (∀ n : ℕ, ((n : ZMod M) + (-(n : ℤ) : ZMod M)) = 0) ∧
      ((Finset.univ : Finset (ZMod M)).image (fun u : ZMod M => (u, -u))).card = M) ∧
    (∀ (M : ℕ) (c : ℤ), 1 ≤ M → M % 2 = 1 →
      ∀ (u2 : (ZMod M)ˣ) (u z : ZMod M),
        (u + (u2⁻¹ : (ZMod M)ˣ) * (1 : ZMod M), z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M)) =
          (u + (u2⁻¹ : (ZMod M)ˣ) * (1 : ZMod M) ^ 2, z - (u2⁻¹ : (ZMod M)ˣ) * (c : ZMod M))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Full ℤ_[2] identity `affPhi 1 1 _ _ x = -x`!
    intro x
    have hdvd_all : ∀ k : ℕ, ∀ w : ℤ_[2],
        (2 : ℤ_[2]) ^ k ∣ (affPhi 1 1 (by decide) (by decide) w - (-w)) := by
      intro k
      induction k with
      | zero => intro w; simp
      | succ k ih =>
        intro w
        set y : ℤ_[2] := affStep2 1 1 (by decide) (by decide) w
        have hih := ih y
        by_cases h2w : (2 : ℤ_[2]) ∣ w
        · have hstep := affStep2_even (by decide : Odd (1 : ℤ)) (by decide : Odd (1 : ℤ)) h2w
          have hphi := affPhi_step_even (by decide : Odd (1 : ℤ)) (by decide : Odd (1 : ℤ)) h2w
          have hrew : affPhi 1 1 (by decide) (by decide) w - (-w) =
              2 * (affPhi 1 1 (by decide) (by decide) y - (-y)) := by
            dsimp only [y] at hstep hphi ⊢
            linear_combination hphi - hstep
          rw [hrew, pow_succ']
          exact mul_dvd_mul_left 2 hih
        · have hstep := affStep2_odd (by decide : Odd (1 : ℤ)) (by decide : Odd (1 : ℤ)) h2w
          have hphi := affPhi_step_odd (by decide : Odd (1 : ℤ)) (by decide : Odd (1 : ℤ)) h2w
          have hrew : affPhi 1 1 (by decide) (by decide) w - (-w) =
              2 * (affPhi 1 1 (by decide) (by decide) y - (-y)) := by
            dsimp only [y] at hstep hphi ⊢
            push_cast at hstep
            linear_combination hphi - hstep
          rw [hrew, pow_succ']
          exact mul_dvd_mul_left 2 hih
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    exact two_pow_dvd_iff_toZModPow.mp (hdvd_all k x)
  · intro M _
    refine ⟨fun n => by push_cast; ring, ?_⟩
    rw [Finset.card_image_of_injective _ (fun a b hab => congrArg Prod.fst hab), Finset.card_univ, ZMod.card M]
  · intro M c _ _ u2 u z
    simp

private theorem five_strata_exact_sum_b13 :
    ∀ (k n : ℕ), (affCompStepNat 5)^[k] n = 1 →
      let L : List ℕ := (oddStepIndices 5 k n).reverse
      let z5 : ℤ := 31 * (affPhiPrefixNat 5 k n : ℤ) - 3 * (2 : ℤ) ^ k
      3 * (5 : ℤ) ^ L.length * (n : ℤ) + z5 =
        ∑ m ∈ Finset.range L.length, ((31 : ℤ) - 3 * (5 : ℤ) ^ m) * (2 : ℤ) ^ (L.getD m 0) := by
  intro k
  induction k with
  | zero =>
    intro n h1
    have hn1 : n = 1 := by simpa using h1
    subst hn1
    simp [oddStepIndices, affPhiPrefixNat]
  | succ k ih =>
    intro n h1
    rw [Function.iterate_succ_apply] at h1
    set n' : ℕ := affCompStepNat 5 n
    have ih' := ih n' h1
    set L' : List ℕ := (oddStepIndices 5 k n').reverse
    set z5' : ℤ := 31 * (affPhiPrefixNat 5 k n' : ℤ) - 3 * (2 : ℤ) ^ k
    by_cases hev : n % 2 = 0
    · have hL : (oddStepIndices 5 (k + 1) n).reverse = L'.map (· + 1) :=
        oddStepIndices_reverse_step_even_b13 hev
      have hlen : ((oddStepIndices 5 (k + 1) n).reverse).length = L'.length := by rw [hL, List.length_map]
      have hn_eq : (n : ℤ) = 2 * (n' : ℤ) := by
        have hN : n = 2 * n' := by dsimp only [n', affCompStepNat]; simp only [hev, ↓reduceIte]; omega
        exact_mod_cast hN
      have hz_eq : (31 * (affPhiPrefixNat 5 (k + 1) n : ℤ) - 3 * (2 : ℤ) ^ (k + 1)) = 2 * z5' := by
        rw [affPhiPrefixNat]; simp only [hev, ↓reduceIte, zero_add]
        dsimp only [z5', n']; push_cast; rw [pow_succ']; ring
      change 3 * (5 : ℤ) ^ ((oddStepIndices 5 (k + 1) n).reverse).length * (n : ℤ) +
          (31 * (affPhiPrefixNat 5 (k + 1) n : ℤ) - 3 * (2 : ℤ) ^ (k + 1)) = _
      rw [hz_eq, hn_eq, hlen]
      have hsum_eq :
          (∑ m ∈ Finset.range L'.length,
            ((31 : ℤ) - 3 * (5 : ℤ) ^ m) * (2 : ℤ) ^ (((oddStepIndices 5 (k + 1) n).reverse).getD m 0)) =
          2 * ∑ m ∈ Finset.range L'.length,
            ((31 : ℤ) - 3 * (5 : ℤ) ^ m) * (2 : ℤ) ^ (L'.getD m 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hm_lt : m < L'.length := Finset.mem_range.mp hm
        rw [hL, list_getD_map_succ_b13 L' m hm_lt, pow_succ']; ring
      rw [hsum_eq]
      linear_combination 2 * ih'
    · have hodd : n % 2 = 1 := by omega
      have hL : (oddStepIndices 5 (k + 1) n).reverse = L'.map (· + 1) ++ [0] :=
        oddStepIndices_reverse_step_odd_b13 hodd
      have hlen : ((oddStepIndices 5 (k + 1) n).reverse).length = L'.length + 1 := by
        rw [hL, List.length_append, List.length_map, List.length_singleton]
      have h5n_eq : 5 * (n : ℤ) = 2 * (n' : ℤ) - 1 := by
        have hN : 5 * n + 1 = 2 * n' := by
          dsimp only [n', affCompStepNat]; simp only [hev, ↓reduceIte]; omega
        have hZ : 5 * (n : ℤ) + 1 = 2 * (n' : ℤ) := by exact_mod_cast hN
        linarith
      have hz_eq : (31 * (affPhiPrefixNat 5 (k + 1) n : ℤ) - 3 * (2 : ℤ) ^ (k + 1)) = 2 * z5' + 31 := by
        rw [affPhiPrefixNat]; simp only [hev, ↓reduceIte]
        dsimp only [z5', n']; push_cast; rw [pow_succ']; ring
      change 3 * (5 : ℤ) ^ ((oddStepIndices 5 (k + 1) n).reverse).length * (n : ℤ) +
          (31 * (affPhiPrefixNat 5 (k + 1) n : ℤ) - 3 * (2 : ℤ) ^ (k + 1)) = _
      rw [hz_eq, hlen, Finset.sum_range_succ]
      have hprefix :
          (∑ m ∈ Finset.range L'.length,
            ((31 : ℤ) - 3 * (5 : ℤ) ^ m) * (2 : ℤ) ^ (((oddStepIndices 5 (k + 1) n).reverse).getD m 0)) =
          2 * ∑ m ∈ Finset.range L'.length,
            ((31 : ℤ) - 3 * (5 : ℤ) ^ m) * (2 : ℤ) ^ (L'.getD m 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hm_lt : m < L'.length := Finset.mem_range.mp hm
        have hlen_map : (L'.map (· + 1)).length = L'.length := List.length_map _
        rw [hL, list_getD_append_left_b13 (L'.map (· + 1)) [0] m (by omega),
          list_getD_map_succ_b13 L' m hm_lt, pow_succ']; ring
      have hlast : ((oddStepIndices 5 (k + 1) n).reverse).getD L'.length 0 = 0 := by
        rw [hL]
        have hlen_map : L'.length = (L'.map (· + 1)).length := (List.length_map _).symm
        conv_lhs => rw [hlen_map]
        exact list_getD_append_right_zero_b13 (L'.map (· + 1))
      rw [hprefix, hlast, pow_zero, mul_one, pow_succ]
      linear_combination 2 * ih' + 3 * (5 : ℤ) ^ L'.length * h5n_eq

/-- **§3B (`[JL3B]`): `5x + 1` Odd-Depth Stratum Closed Form, `d = 1` Accidental `7`-Adic Collapse (`7 ∣ 28`), `d = 2` Lock-Breaking, & Finite-Depth Incompleteness**.
1. **Exact ALL-`d` Closed Form**: For EVERY `n, k` with `(affCompStepNat 5)^[k] n = 1`, letting
   `z5 := 31 * affPhiPrefixNat 5 k n - 3 * 2^k` (`(31 : ℤ_[2]) * Φ_5(n) = z5`):
   `3 * 5^d * n + z5 = ∑_{m < d} (31 - 3 * 5^m) * 2^{L[m]}`.
2. **`d = 1` Accidental `7`-Adic Miracle**: Since `31 - 3 = 28 = 4 · 7` and `15 ≡ 1 (mod 7)`,
   on `100%` of `S_1^{(5)+}`, `15 * n + z5 = 28 * 2^c` AND **`((n : ℤ) + z5 : ZMod 7) = 0`**
   (collapsing `(ZMod 7)^2` onto `7/49 = 1/7` antidiagonal!).
3. **`d = 2` Strictly Breaks the `7`-Adic Lock**: Explicitly `n = 19, k = 9` lies in `S_2^{(5)+}`
   with `((19 : ℤ) + z5 : ZMod 7) = 3 ≠ 0`!
4. **General `5x + 1` Finite-Depth Incompleteness**: For EVERY `d : ℕ` and odd `M ≥ 2`,
   `⋃_{j ≤ d} S_j^{(5)+}` projects to `≤ M * ∑_{j=0}^d (orderOf (2 : ZMod M))^j` pairs in `(ZMod M)^2`! -/
theorem five_x_plus_one_strata_accidental_seven_lock_and_incompleteness :
    (∀ n k : ℕ, (affCompStepNat 5)^[k] n = 1 →
      let L : List ℕ := (oddStepIndices 5 k n).reverse
      let d : ℕ := oddStepCount 5 k n
      let z5 : ℤ := 31 * (affPhiPrefixNat 5 k n : ℤ) - 3 * (2 : ℤ) ^ k
      (31 : ℤ_[2]) * affPhi (5 : ℤ) 1 (by decide) (by decide) (n : ℤ_[2]) = (z5 : ℤ_[2]) ∧
      3 * (5 : ℤ) ^ d * (n : ℤ) + z5 =
        ∑ m ∈ Finset.range d, ((31 : ℤ) - 3 * (5 : ℤ) ^ m) * (2 : ℤ) ^ (L.getD m 0) ∧
      (d = 1 → (∃ c : ℕ, 15 * (n : ℤ) + z5 = 28 * (2 : ℤ) ^ c) ∧
        (((n : ℤ) + z5 : ℤ) : ZMod 7) = 0)) ∧
    ((affCompStepNat 5)^[9] 19 = 1 ∧ oddStepCount 5 9 19 = 2 ∧
      ((((19 : ℤ) + (31 * (affPhiPrefixNat 5 9 19 : ℤ) - 3 * (2 : ℤ) ^ 9)) : ℤ) : ZMod 7) = 3 ∧
      ((((19 : ℤ) + (31 * (affPhiPrefixNat 5 9 19 : ℤ) - 3 * (2 : ℤ) ^ 9)) : ℤ) : ZMod 7) ≠ 0) ∧
    (∀ d M : ℕ, 2 ≤ M → M % 2 = 1 →
      ∃ U : Finset (ZMod M × ZMod M),
        U.card ≤ M * ∑ j ∈ Finset.range (d + 1), (orderOf (2 : ZMod M)) ^ j ∧
        ∀ n k : ℕ, (affCompStepNat 5)^[k] n = 1 → oddStepCount 5 k n ≤ d →
          ((n : ZMod M), ((31 * (affPhiPrefixNat 5 k n : ℤ) - 3 * (2 : ℤ) ^ k : ℤ) : ZMod M)) ∈ U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n k hreach L d z5
    have hPhi : (31 : ℤ_[2]) * affPhi (5 : ℤ) 1 (by decide) (by decide) (n : ℤ_[2]) = (z5 : ℤ_[2]) := by
      have hunr := affPhi_nat_unroll_b13 (a := 5) (by decide) k n
      rw [hreach] at hunr
      have hone : (31 : ℤ_[2]) * affPhi ((5 : ℕ) : ℤ) 1 (by decide) (by decide) ((1 : ℕ) : ℤ_[2]) = -3 := by
        simpa using five_phi_one_exact_b13
      dsimp only [z5]
      push_cast
      linear_combination (31 : ℤ_[2]) * hunr + (2 : ℤ_[2]) ^ k * hone
    have hL_len : L.length = d := by dsimp only [L, d, oddStepCount]; exact List.length_reverse
    have hsum := five_strata_exact_sum_b13 k n hreach
    dsimp only at hsum
    rw [hL_len] at hsum
    refine ⟨hPhi, hsum, ?_⟩
    intro hd1
    rw [hd1, pow_one, Finset.range_one, Finset.sum_singleton] at hsum
    norm_num at hsum
    refine ⟨⟨L.getD 0 0, hsum⟩, ?_⟩
    have hc := congrArg (Int.cast : ℤ → ZMod 7) hsum
    dsimp only [z5]
    push_cast at hc ⊢
    have h15 : (15 : ZMod 7) = 1 := by decide
    have h28 : (28 : ZMod 7) = 0 := by decide
    rw [h15, h28, one_mul, zero_mul] at hc
    exact hc
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have hpref : affPhiPrefixNat 5 9 19 = 33 := by decide
      rw [hpref]; decide
    · have hpref : affPhiPrefixNat 5 9 19 = 33 := by decide
      rw [hpref]; decide
  · intro d M hM2 hModd
    have : NeZero M := ⟨by omega⟩
    set t : ℕ := orderOf (2 : ZMod M)
    have ht_pos : 0 < t := orderOf_two_pos_odd_b13 hM2 hModd
    have hex : ∀ j : ℕ, ∃ A : Finset (ZMod M × ZMod M),
        A.card ≤ M * t ^ j ∧
        ∀ n k : ℕ, (affCompStepNat 5)^[k] n = 1 → oddStepCount 5 k n = j →
          ((n : ZMod M), ((31 * (affPhiPrefixNat 5 k n : ℤ) - 3 * (2 : ℤ) ^ k : ℤ) : ZMod M)) ∈ A := by
      intro j
      set fJ : (Fin j → Fin t) → ZMod M := fun e =>
        ∑ i : Fin j, ((31 : ZMod M) - 3 * (5 : ZMod M) ^ i.1) * (2 : ZMod M) ^ (e i).1
      set RJ : Finset (ZMod M) := (Finset.univ : Finset (Fin j → Fin t)).image fJ
      have hRJ_card : RJ.card ≤ t ^ j := by
        calc RJ.card ≤ (Finset.univ : Finset (Fin j → Fin t)).card := Finset.card_image_le
          _ = Fintype.card (Fin j → Fin t) := rfl
          _ = t ^ j := by simp [Fintype.card_fin]
      set g : ZMod M × ZMod M → ZMod M × ZMod M :=
        fun ur => (ur.1, ur.2 - (3 : ZMod M) * (5 : ZMod M) ^ j * ur.1)
      refine ⟨((Finset.univ : Finset (ZMod M)) ×ˢ RJ).image g, ?_, ?_⟩
      · calc (((Finset.univ : Finset (ZMod M)) ×ˢ RJ).image g).card
            ≤ ((Finset.univ : Finset (ZMod M)) ×ˢ RJ).card := Finset.card_image_le
          _ = M * RJ.card := by rw [Finset.card_product, Finset.card_univ, ZMod.card M]
          _ ≤ M * t ^ j := Nat.mul_le_mul_left M hRJ_card
      · intro n k hreach hcnt
        have hsum := five_strata_exact_sum_b13 k n hreach
        dsimp only at hsum
        set L : List ℕ := (oddStepIndices 5 k n).reverse
        have hlen : L.length = j := by rw [List.length_reverse]; exact hcnt
        rw [hlen] at hsum
        have hcast := congrArg (Int.cast : ℤ → ZMod M) hsum
        push_cast at hcast
        let e : Fin j → Fin t := fun i => ⟨L.getD i.1 0 % t, Nat.mod_lt _ ht_pos⟩
        have hmem_R : (3 : ZMod M) * (5 : ZMod M) ^ j * (n : ZMod M) +
            ((31 * (affPhiPrefixNat 5 k n : ℤ) - 3 * (2 : ℤ) ^ k : ℤ) : ZMod M) ∈ RJ := by
          refine Finset.mem_image.mpr ⟨e, Finset.mem_univ e, ?_⟩
          push_cast
          rw [hcast, ← Fin.sum_univ_eq_sum_range (fun i =>
            ((31 : ZMod M) - 3 * (5 : ZMod M) ^ i) * (2 : ZMod M) ^ (L.getD i 0)) j]
          dsimp only [fJ, e]
          apply Finset.sum_congr rfl
          intro i _
          rw [pow_mod_orderOf]
        refine Finset.mem_image.mpr ⟨((n : ZMod M),
            (3 : ZMod M) * (5 : ZMod M) ^ j * (n : ZMod M) +
              ((31 * (affPhiPrefixNat 5 k n : ℤ) - 3 * (2 : ℤ) ^ k : ℤ) : ZMod M)),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem_R⟩, ?_⟩
        dsimp only [g]; ext <;> [rfl; ring]
    choose A hA_card hA_mem using hex
    refine ⟨(Finset.range (d + 1)).biUnion A, ?_, ?_⟩
    · calc ((Finset.range (d + 1)).biUnion A).card
          ≤ ∑ j ∈ Finset.range (d + 1), (A j).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.range (d + 1), M * t ^ j := Finset.sum_le_sum fun j _ => hA_card j
        _ = M * ∑ j ∈ Finset.range (d + 1), t ^ j := by rw [← Finset.mul_sum]
    · intro n k hreach hle
      exact Finset.mem_biUnion.mpr ⟨oddStepCount 5 k n, Finset.mem_range.mpr (by omega),
        hA_mem (oddStepCount 5 k n) n k hreach rfl⟩

/-! ## §4. Master Capstone -/

/-- **Phase 25 Pillar 3 Batch 13 Master Capstone (`[JJ3]` + `[JK3]` + `[JL3]`)**:
Unifies:
1. Universal `3`-line `ℤ_[2]` periodic-orbit classification & Cycle-to-Adelic-Lock Theorem proving
   `C = {1, 2}` (`B_3(1)`) is the UNIQUE cycle in ALL of `ℤ_[2]` (and `ℤ`, `ℤ_{(2)}`) with
   `‖Φ_3‖_3 = 3` and `‖Φ_3‖_q ≤ 1` ∀ prime `q ≥ 5`, plus explicit negative-basin locks on `B_3(-1)`,
   `B_3(-5)` (`3/7` lock), and `B_3(-17)` (`11/23` & `11/89` locks);
2. Odd-depth stratum `S_d^{(p)+}` exact closed form, `d = 2` Pure-Power-of-`2` Miracle, constructive
   `d = 3` `3 ∈ ⟨2⟩_q` dichotomy vs `d = 1` `mod 3` surjectivity, and unconditional ALL-`d`
   arbitrarily-small-density finite-depth adelic incompleteness (`∀ d, ∀ ε > 0`);
3. Complete `px + 1` spectrum closure: `1x + 1` total collapse (`Φ_1(x) = -x` on 100% of `ℤ_[2]`)
   and `5x + 1` `S_1^{(5)+}` accidental `7`-adic collapse (`7 ∣ 28`) strictly broken at `d = 2`! -/
theorem universal_cycle_to_adelic_lock_odd_depth_strata_and_px_collapse_master :
    (∀ {S : ℕ} (_ : 1 ≤ S) {x0 : ℤ_[2]} (_ : (compStep2^[S]) x0 = x0),
      let N_C : ℕ := phiNat x0 S
      let M_S : ℕ := 2 ^ S - 1
      let g : ℕ := Nat.gcd N_C M_S
      let a_C : ℕ := N_C / g
      let d_C : ℕ := M_S / g
      let qPhi0 : ℚ := -(a_C : ℚ) / (d_C : ℚ)
      (‖(qPhi0 : ℚ_[3])‖ = 3 ∧ ∀ (q : ℕ) [Fact (Nat.Prime q)], 5 ≤ q → ‖(qPhi0 : ℚ_[q])‖ ≤ 1) ↔
        (x0 = 1 ∨ x0 = 2)) ∧
    (∀ (n : ℤ) (k : ℕ), (compStepInt^[k]) n = -5 →
      ∃ Z : ℤ, (7 : ℤ_[2]) * Phi (n : ℤ_[2]) = (Z : ℤ_[2]) ∧
        ((Z : ZMod 7) = 4 ∨ (Z : ZMod 7) = 1 ∨ (Z : ZMod 7) = 2)) ∧
    (∀ {r : ℕ} (_ : 2 ≤ r) {n k : ℕ}, (affCompStepNat (2 ^ r - 1))^[k] n = 1 →
      oddStepCount (2 ^ r - 1) k n = 2 →
      ∃ c : ℕ, ((2 ^ r - 1 : ℕ) : ℤ) ^ 2 * (n : ℤ) -
        ((2 : ℤ) ^ k - ((2 ^ r - 1 : ℕ) : ℤ) * (affPhiPrefixNat (2 ^ r - 1) k n : ℤ)) =
        (((2 ^ r - 1 : ℕ) : ℤ) - 1) * (2 : ℤ) ^ c) ∧
    (∀ q : ℕ, Nat.Prime q → 5 ≤ q →
      ((∃ n k : ℕ, 1 < n ∧ (affCompStepNat 3)^[k] n = 1 ∧ oddStepCount 3 k n = 3 ∧
          (((27 * (n : ℤ) - ((2 : ℤ) ^ k - 3 * (affPhiPrefixNat 3 k n : ℤ))) : ℤ) : ZMod q) = 0) ↔
        (∃ m : ℕ, (2 : ZMod q) ^ m = 3))) ∧
    (∀ {r : ℕ} (_ : 2 ≤ r) (d : ℕ) (ε : ℝ), 0 < ε →
      ∃ M : ℕ, 2 ≤ M ∧ Nat.Coprime M (2 * (2 ^ r - 1) * ((2 ^ r - 1) - 1)) ∧
        ∃ U : Finset (ZMod M × ZMod M),
          (U.card : ℝ) < ε * ((M * M : ℕ) : ℝ) ∧
          ∀ n k : ℕ, (affCompStepNat (2 ^ r - 1))^[k] n = 1 → oddStepCount (2 ^ r - 1) k n ≤ d →
            ((n : ZMod M), (((2 : ℤ) ^ k - ((2 ^ r - 1 : ℕ) : ℤ) * (affPhiPrefixNat (2 ^ r - 1) k n : ℤ) : ℤ) : ZMod M)) ∈ U) ∧
    (∀ x : ℤ_[2], affPhi 1 1 (by decide : Odd (1 : ℤ)) (by decide : Odd (1 : ℤ)) x = -x) ∧
    (∀ n k : ℕ, (affCompStepNat 5)^[k] n = 1 → oddStepCount 5 k n = 1 →
      ((((n : ℤ) + (31 * (affPhiPrefixNat 5 k n : ℤ) - 3 * (2 : ℤ) ^ k)) : ℤ) : ZMod 7) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS x0 hper
    simpa using (universal_cycle_to_adelic_lock_over_Z2 hS hper).2
  · intro n k hreach
    rcases (negative_collatz_basins_neg1_neg5_neg17_adelic_locks).2.1 n k hreach with ⟨Z, hZ, _, _, hcos⟩
    exact ⟨Z, hZ, hcos⟩
  · intro r hr n k hreach hd2
    exact ((mersenne_odd_depth_strata_exact_formula_and_d2_miracle hr hreach).2.2.2.2 hd2).1
  · exact collatz_d3_stratum_dichotomy_and_d1_mod3_surjectivity.2.1
  · intro r hr d ε hε
    exact (universal_finite_depth_strata_adelic_incompleteness hr).2.2.2 d ε hε
  · exact one_x_plus_one_total_collapse.1
  · intro n k hreach hd1
    exact ((five_x_plus_one_strata_accidental_seven_lock_and_incompleteness.1 n k hreach).2.2 hd1).2

end UniversalCycleToAdelicLockOddDepthStrataIncompletenessAndPxCollapse

end
