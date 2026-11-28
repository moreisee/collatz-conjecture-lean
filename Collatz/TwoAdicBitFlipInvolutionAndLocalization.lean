module

public import Collatz.Basic
public import Collatz.BernsteinTwoAdic
public import Collatz.NegativeCollatzMCycles
public import Collatz.PadicConjugacyNonDifferentiability
public import Collatz.RationalCyclesAndLagarias1990
public import Collatz.RationalLocalizationAndSIntegerCollatz
public import Collatz.TwoAdic
public import Collatz.TwoAdicMahlerAndVanDerPut
public import Collatz.TwoAdicVolkenbornIntegrals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# The Commuting `2`-Adic Bit-Flip Isometric Involution `J(z) = Φ⁻¹(-1 - Φ(z))`, Strict-Descent Integer Classification, `ℤ[1/3]` Localization Reformulation of the Collatz Conjecture, Periodic-Orbit Sign Duality, and All-`k` Mahler Non-`C^1` Rigidity

This standalone module develops five unconditional pillars around the commuting `2`-adic bit-flip
isometric involution `J(z) := Φ⁻¹(-1 - Φ(z))` (and its affine family `J_{a,b}(z) := Φ_{a,b}⁻¹(-1 - Φ_{a,b}(z))`),
using standard Lean foundations only (`{propext, Classical.choice, Quot.sound}`):

1. **Part 1 — Exact `2`-Adic Commuting Bit-Flip Isometric Involution `J(z) = Φ⁻¹(-1 - Φ(z))`**:
   - Defines `affBitFlip a b ha hb z` and Collatz `bitFlipInvolution z = Psi (-1 - Phi z)`,
     proving exact involution `J (J z) = z`, exact `T`-commutation `J (compStep2 z) = compStep2 (J z)`,
     exact `2`-adic isometry `‖J x - J y‖ = ‖x - y‖`, exact opposite parity `(2 : ℤ_[2]) ∣ (J z + z - 1)`,
     fixed-point-freeness `∀ z, J z ≠ z`, exact branch recurrences (`3 * J (2 * x) + 1 = 2 * J x` and
     `J (2 * x + 1) = 2 * J (3 * x + 2)`), and certified small rational values
     (`J 0 = -1, J (-1) = 0, J 1 = 2, J 2 = 1, J (-2) = -1/3, J 4 = 1/3, J 3 = -4/9, J 5 = -2/9, J 7 = -2344/243`).
2. **Part 2 — THEOREM A (Unconditional Strict-Descent Integer Classification)**:
   - Proves the `7 / 8` opposite-parity product descent
     `8 * (|compStepInt a| * |compStepInt b|) ≤ 7 * (|a| * |b|)` whenever `|a| ≥ 2` and `|b| ≥ 2`.
   - Deduces unconditionally (with ZERO Collatz assumption):
     **`∀ m : ℤ, (∃ k : ℤ, bitFlipInvolution (m : ℤ_[2]) = (k : ℤ_[2])) ↔ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2`**.
3. **Part 3 — THEOREM B (Unconditional `2`-Adic Localization Reformulation of `CollatzConjecture`)**:
   - Defines `InZInv3 (z : ℤ_[2]) : Prop := ∃ (p : ℤ) (e : ℕ), (3 : ℤ_[2]) ^ e * z = (p : ℤ_[2])`,
     proves exact equivalence with `IsThreeLocalInt`, and combines Theorem A with committed
     `threeLocalInt_reaches_int` to prove on all of `ℤ`:
     `InZInv3 (bitFlipInvolution (m : ℤ_[2])) ↔ ∃ t, compIterInt t m ∈ ({-1, 0, 1, 2} : Finset ℤ)`,
     together with exact `-v_3(J(n)) = e_first(n)` denominator tracking on `ℕ⁺`.
   - Headline reformulations:
     * **`reachesOne_iff_bitFlip_in_ZInv3`**: `∀ n > 0, ReachesOne n ↔ InZInv3 (bitFlipInvolution n)`,
     * **`collatzConjecture_iff_forall_bitFlip_in_ZInv3`**: `CollatzConjecture ↔ ∀ n > 0, InZInv3 (bitFlipInvolution n)`.
   - Reflected `3x - 1` separation (`negBitFlip z = -(bitFlipInvolution (-z))`, `{m ∈ ℤ : J_{3,-1}(m) ∈ ℤ} = {-2, -1, 0, 1}`,
     `B(1)` in `ℤ[1/3]` vs `J(-5) = 4/5 ∉ ℤ[1/3]` and `J(-17) = 5296/1967 ∉ ℤ[1/3]`) and `5x + 1` contrast
     (`J_{a,1}(0) = -1/(a - 2) ∈ ℤ ↔ a = 3`).
4. **Part 4 — Periodic-Orbit Zero-`(-,-)` Sign Duality & All-`k` Mahler Non-`C^1` Rigidity**:
   - Proves `bitFlipInvolution (ratToPadicInt (bsRat w)) = ratToPadicInt (bsRat (fun i => !(w i)))`
     for every `p ≥ 1` and `w : Fin p → Bool`, yielding unconditional **Zero-`(-,-)` Sign Duality**
     `¬ (bsRat w < 0 ∧ bsRat (fun i => !(w i)) < 0)` (with strict positivity whenever `bsRat w ≠ -1`),
     plus self-dual `(+, +)` witnesses `{1, 2}` (`p = 2`) and `{5/7, 11/7, 20/7, 10/7}` (`p = 4`).
   - Proves the universal congruence `J(z + 2^b * m) - J(z) ≡ (-1)^{b - 1} * 2^b * m (mod 2^{b + 2})`
     for all `b ≥ 1`, and via the exact operator split `Δ^{2h} = D^2 + 2 R D + R^2` (`h = 2^{k-1}`)
     establishes **THEOREM C**:
     **`∀ k ≥ 1, ‖mahlerCoeff bitFlipInvolution (2 ^ k)‖ = (1 / 2) ^ (k + 1)`**,
     hence `2^k * ‖a_{2^k}(J)‖ = 1 / 2` and `¬ Tendsto (fun n => n * ‖a_n(J)‖) atTop (nhds 0)` (`J ∉ C^1(ℤ_2)`).
5. **Part 5 — Master Capstone**: `two_adic_bit_flip_involution_and_localization_master`.
-/

@[expose] public section

namespace TwoAdicBitFlipInvolutionAndLocalization

open scoped BigOperators Classical
open Filter Topology TwoAdicMahlerAndVanDerPut

private instance fact_prime_two_bf : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-!
## Part 1: Exact `2`-Adic Commuting Bit-Flip Isometric Involution `J(z) = Φ⁻¹(-1 - Φ(z))`
-/

section Part1BitFlipInvolution

/-- General `2`-adic bit-flip involution `J_{a,b}(z) := Φ_{a,b}⁻¹(-1 - Φ_{a,b}(z))` for odd `a, b : ℤ`. -/
noncomputable def affBitFlip (a b : ℤ) (ha : Odd a) (hb : Odd b) (z : ℤ_[2]) : ℤ_[2] :=
  affPsi a b ha hb (-1 - affPhi a b ha hb z)

/-- Collatz `2`-adic bit-flip isometric involution `J(z) := Ψ(-1 - Φ(z))`. -/
noncomputable def bitFlipInvolution (z : ℤ_[2]) : ℤ_[2] :=
  Psi (-1 - Phi z)

/-- Exact agreement of `affBitFlip 3 1` with `bitFlipInvolution`. -/
theorem affBitFlip_three_one_eq :
    affBitFlip 3 1 (by decide) (by decide) = bitFlipInvolution := by
  funext z
  unfold affBitFlip bitFlipInvolution
  rw [affPhi_three_one_eq_Phi, affPsi_three_one_eq_Psi]

private theorem affPhi_affPsi_id {a b : ℤ} (ha : Odd a) (hb : Odd b) (w : ℤ_[2]) :
    affPhi a b ha hb (affPsi a b ha hb w) = w :=
  mwPadicConj_comp_inv (affTwoMW a b ha hb) (p := 2) rfl (affTwoMW_isCoprime ha hb) w

private theorem affPsi_affPhi_id {a b : ℤ} (ha : Odd a) (hb : Odd b) (z : ℤ_[2]) :
    affPsi a b ha hb (affPhi a b ha hb z) = z :=
  mwPadicConjInv_comp (affTwoMW a b ha hb) (p := 2) rfl (affTwoMW_isCoprime ha hb) z

/-- `affBitFlip a b` is an exact involution: `J_{a,b}(J_{a,b}(z)) = z`. -/
theorem affBitFlip_involutive {a b : ℤ} (ha : Odd a) (hb : Odd b) (z : ℤ_[2]) :
    affBitFlip a b ha hb (affBitFlip a b ha hb z) = z := by
  unfold affBitFlip
  rw [affPhi_affPsi_id ha hb]
  have h : -1 - (-1 - affPhi a b ha hb z) = affPhi a b ha hb z := by ring
  rw [h, affPsi_affPhi_id ha hb]

/-- `bitFlipInvolution` is an exact involution: `J(J(z)) = z`. -/
theorem bitFlipInvolution_involutive (z : ℤ_[2]) :
    bitFlipInvolution (bitFlipInvolution z) = z := by
  unfold bitFlipInvolution
  rw [Phi_Psi]
  have h : -1 - (-1 - Phi z) = Phi z := by ring
  rw [h, Psi_Phi]

/-- `bitFlipInvolution` is bijective (being its own inverse). -/
theorem bitFlipInvolution_bijective : Function.Bijective bitFlipInvolution :=
  Function.Involutive.bijective bitFlipInvolution_involutive

private theorem not_two_dvd_one_bf : ¬ (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
  have h := two_dvd_natCast_iff 1
  simpa using h

private theorem two_dvd_neg_one_sub_iff (w : ℤ_[2]) :
    (2 : ℤ_[2]) ∣ (-1 - w) ↔ ¬ (2 : ℤ_[2]) ∣ w := by
  constructor
  · intro h h2
    have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
      have heq : (1 : ℤ_[2]) = -((-1 - w) + w) := by ring
      rw [heq]; exact dvd_neg.mpr (dvd_add h h2)
    exact not_two_dvd_one_bf h1
  · intro hodd
    have hsub := two_dvd_sub_one_of_not_dvd hodd
    have heq : (-1 - w : ℤ_[2]) = -(w - 1) - 2 := by ring
    rw [heq]
    exact dvd_sub (dvd_neg.mpr hsub) (dvd_refl 2)

/-- Exact binary-shift commutation with bitwise complement `w ↦ -1 - w` on `ℤ_[2]`. -/
theorem shift2_neg_one_sub (w : ℤ_[2]) : shift2 (-1 - w) = -1 - shift2 w := by
  apply mul_left_cancel₀ two_ne_zero_padic
  by_cases h2 : (2 : ℤ_[2]) ∣ w
  · have hodd : ¬ (2 : ℤ_[2]) ∣ (-1 - w) := fun hc => ((two_dvd_neg_one_sub_iff w).mp hc) h2
    rw [two_mul_shift2_odd hodd, mul_sub, mul_neg_one, two_mul_shift2_even h2]
    ring
  · have hev : (2 : ℤ_[2]) ∣ (-1 - w) := (two_dvd_neg_one_sub_iff w).mpr h2
    rw [two_mul_shift2_even hev, mul_sub, mul_neg_one, two_mul_shift2_odd h2]
    ring

/-- Exact `T`-commutation for `bitFlipInvolution`: `J(compStep2 z) = compStep2 (J z)`. -/
theorem bitFlipInvolution_compStep2 (z : ℤ_[2]) :
    bitFlipInvolution (compStep2 z) = compStep2 (bitFlipInvolution z) := by
  apply Phi_bijective.1
  unfold bitFlipInvolution
  rw [Phi_Psi, Phi_compStep2, Phi_compStep2, Phi_Psi, shift2_neg_one_sub]

/-- Iterated `T`-commutation for `bitFlipInvolution`: `J(T^k z) = T^k (J z)`. -/
theorem bitFlipInvolution_compStep2_iter (k : ℕ) (z : ℤ_[2]) :
    bitFlipInvolution ((compStep2^[k]) z) = (compStep2^[k]) (bitFlipInvolution z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, bitFlipInvolution_compStep2]

/-- General `T_{a,b}`-commutation for `affBitFlip a b`: `J_{a,b}(T_{a,b} z) = T_{a,b}(J_{a,b} z)`. -/
theorem affBitFlip_affStep2 {a b : ℤ} (ha : Odd a) (hb : Odd b) (z : ℤ_[2]) :
    affBitFlip a b ha hb (affStep2 a b ha hb z) =
      affStep2 a b ha hb (affBitFlip a b ha hb z) := by
  set y := affBitFlip a b ha hb z
  have hpy : affPhi a b ha hb y = -1 - affPhi a b ha hb z := affPhi_affPsi_id ha hb _
  have hstep_phi : affPhi a b ha hb (affStep2 a b ha hb y) = -1 - affPhi a b ha hb (affStep2 a b ha hb z) := by
    apply mul_left_cancel₀ two_ne_zero_padic
    by_cases hz : (2 : ℤ_[2]) ∣ z
    · have hy : ¬ (2 : ℤ_[2]) ∣ y := by
        intro hc
        have h1 := (affPhi_two_dvd_iff ha hb y).mpr hc
        rw [hpy, two_dvd_neg_one_sub_iff] at h1
        exact h1 ((affPhi_two_dvd_iff ha hb z).mpr hz)
      have h1 := affPhi_step_even ha hb hz
      have h2 := affPhi_step_odd ha hb hy
      rw [hpy] at h2
      linear_combination -h1 - h2
    · have hy : (2 : ℤ_[2]) ∣ y := by
        rw [← affPhi_two_dvd_iff ha hb y, hpy, two_dvd_neg_one_sub_iff, affPhi_two_dvd_iff ha hb z]
        exact hz
      have h1 := affPhi_step_odd ha hb hz
      have h2 := affPhi_step_even ha hb hy
      rw [hpy] at h2
      linear_combination -h1 - h2
  have h := congrArg (affPsi a b ha hb) hstep_phi
  rw [affPsi_affPhi_id ha hb] at h
  exact h.symm

/-- Exact mod-`2^k` congruence preservation for `bitFlipInvolution`. -/
theorem bitFlipInvolution_dvd_iff (k : ℕ) (x y : ℤ_[2]) :
    (2 : ℤ_[2]) ^ k ∣ (bitFlipInvolution x - bitFlipInvolution y) ↔ (2 : ℤ_[2]) ^ k ∣ (x - y) := by
  rw [← Phi_dvd_iff k (bitFlipInvolution x) (bitFlipInvolution y)]
  unfold bitFlipInvolution
  rw [Phi_Psi, Phi_Psi]
  have h : (-1 - Phi x) - (-1 - Phi y) = -(Phi x - Phi y) := by ring
  rw [h, dvd_neg, Phi_dvd_iff]

/-- Exact `2`-adic isometry of `bitFlipInvolution`: `‖J x - J y‖ = ‖x - y‖`. -/
theorem norm_bitFlipInvolution_sub (x y : ℤ_[2]) :
    ‖bitFlipInvolution x - bitFlipInvolution y‖ = ‖x - y‖ := by
  rw [← norm_Phi_sub (bitFlipInvolution x) (bitFlipInvolution y)]
  unfold bitFlipInvolution
  rw [Phi_Psi, Phi_Psi]
  have h : (-1 - Phi x) - (-1 - Phi y) = -(Phi x - Phi y) := by ring
  rw [h, norm_neg, norm_Phi_sub]

/-- `bitFlipInvolution` is a `2`-adic isometry of `ℤ_[2]`. -/
theorem isometry_bitFlipInvolution : Isometry bitFlipInvolution :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, norm_bitFlipInvolution_sub]

/-- Exact opposite-parity property: `(2 : ℤ_[2]) ∣ J z ↔ ¬ (2 : ℤ_[2]) ∣ z`. -/
theorem two_dvd_bitFlipInvolution_iff (z : ℤ_[2]) :
    (2 : ℤ_[2]) ∣ bitFlipInvolution z ↔ ¬ (2 : ℤ_[2]) ∣ z := by
  have h := affPhi_two_dvd_iff (a := 3) (b := 1) (by decide) (by decide)
  rw [affPhi_three_one_eq_Phi] at h
  rw [← h (bitFlipInvolution z)]
  unfold bitFlipInvolution
  rw [Phi_Psi, two_dvd_neg_one_sub_iff, h z]

/-- Exact opposite-parity congruence: `J z + z ≡ 1 (mod 2)` for every `z : ℤ_[2]`. -/
theorem two_dvd_bitFlipInvolution_add_sub_one (z : ℤ_[2]) :
    (2 : ℤ_[2]) ∣ (bitFlipInvolution z + z - 1) := by
  by_cases hz : (2 : ℤ_[2]) ∣ z
  · have hJodd : ¬ (2 : ℤ_[2]) ∣ bitFlipInvolution z := by
      rw [two_dvd_bitFlipInvolution_iff]; exact not_not.mpr hz
    have hsub := two_dvd_sub_one_of_not_dvd hJodd
    have heq : bitFlipInvolution z + z - 1 = (bitFlipInvolution z - 1) + z := by ring
    rw [heq]; exact dvd_add hsub hz
  · have hJev : (2 : ℤ_[2]) ∣ bitFlipInvolution z := (two_dvd_bitFlipInvolution_iff z).mpr hz
    have hsub := two_dvd_sub_one_of_not_dvd hz
    have heq : bitFlipInvolution z + z - 1 = bitFlipInvolution z + (z - 1) := by ring
    rw [heq]; exact dvd_add hJev hsub

/-- `bitFlipInvolution` is fixed-point-free on `ℤ_[2]`: `∀ z, J z ≠ z`. -/
theorem bitFlipInvolution_ne_self (z : ℤ_[2]) : bitFlipInvolution z ≠ z := by
  intro heq
  have h := two_dvd_bitFlipInvolution_iff z
  rw [heq] at h
  exact iff_not_self h

/-- General even-branch recurrence in `ℤ_[2]`: `a * J_{a,b}(2 * x) + b = 2 * J_{a,b}(x)`. -/
theorem affBitFlip_two_mul {a b : ℤ} (ha : Odd a) (hb : Odd b) (x : ℤ_[2]) :
    (a : ℤ_[2]) * affBitFlip a b ha hb (2 * x) + (b : ℤ_[2]) = 2 * affBitFlip a b ha hb x := by
  have hstep : affStep2 a b ha hb (2 * x) = x := by
    apply mul_left_cancel₀ two_ne_zero_padic
    exact affStep2_even ha hb (dvd_mul_right 2 x)
  have hphi2 : affPhi a b ha hb (2 * x) = 2 * affPhi a b ha hb x := by
    rw [affPhi_step_even ha hb (dvd_mul_right 2 x), hstep]
  unfold affBitFlip
  rw [hphi2]
  have heq : -1 - 2 * affPhi a b ha hb x = 2 * (-1 - affPhi a b ha hb x) + 1 := by ring
  rw [heq]
  exact affPsi_two_mul_add_one ha hb (-1 - affPhi a b ha hb x)

/-- Collatz even-branch recurrence in `ℤ_[2]`: `3 * J(2 * x) + 1 = 2 * J(x)`. -/
theorem bitFlipInvolution_two_mul (x : ℤ_[2]) :
    3 * bitFlipInvolution (2 * x) + 1 = 2 * bitFlipInvolution x := by
  have h := affBitFlip_two_mul (a := 3) (b := 1) (by decide) (by decide) x
  rw [affBitFlip_three_one_eq] at h
  simpa using h

/-- Collatz even-branch recurrence in `ℚ_[2]`: `J(2 * x) = (2 * J(x) - 1) / 3`. -/
theorem bitFlipInvolution_two_mul_Q2 (x : ℤ_[2]) :
    (bitFlipInvolution (2 * x) : ℚ_[2]) = (2 * (bitFlipInvolution x : ℚ_[2]) - 1) / 3 := by
  have hZ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) (bitFlipInvolution_two_mul x)
  have h3ne : (3 : ℚ_[2]) ≠ 0 := by norm_num
  have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := rfl
  have h3c : ((3 : ℤ_[2]) : ℚ_[2]) = 3 := rfl
  simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_one, h2c, h3c] at hZ
  rw [eq_div_iff h3ne]
  linear_combination hZ

/-- Collatz odd-branch recurrence in `ℤ_[2]`: `J(2 * x + 1) = 2 * J(3 * x + 2)`. -/
theorem bitFlipInvolution_two_mul_add_one (x : ℤ_[2]) :
    bitFlipInvolution (2 * x + 1) = 2 * bitFlipInvolution (3 * x + 2) := by
  have hodd : ¬ (2 : ℤ_[2]) ∣ (2 * x + 1) := by
    intro h
    have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
      have heq : (1 : ℤ_[2]) = (2 * x + 1) - 2 * x := by ring
      rw [heq]; exact dvd_sub h (dvd_mul_right 2 x)
    exact not_two_dvd_one_bf h1
  have hstep : compStep2 (2 * x + 1) = 3 * x + 2 := by
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [two_mul_compStep2_odd hodd]; ring
  have hJev : (2 : ℤ_[2]) ∣ bitFlipInvolution (2 * x + 1) :=
    (two_dvd_bitFlipInvolution_iff _).mpr hodd
  have hcomm := bitFlipInvolution_compStep2 (2 * x + 1)
  rw [hstep] at hcomm
  rw [hcomm, two_mul_compStep2_even hJev]

/-- Certified exact small values of `bitFlipInvolution`:
`J 0 = -1, J (-1) = 0, J 1 = 2, J 2 = 1, 3 * J (-2) = -1, 3 * J 4 = 1, 9 * J 3 = -4, 9 * J 5 = -2, 243 * J 7 = -2344`. -/
theorem bitFlipInvolution_small_values :
    bitFlipInvolution 0 = -1 ∧
    bitFlipInvolution (-1) = 0 ∧
    bitFlipInvolution 1 = 2 ∧
    bitFlipInvolution 2 = 1 ∧
    3 * bitFlipInvolution (-2) = -1 ∧
    3 * bitFlipInvolution 4 = 1 ∧
    9 * bitFlipInvolution 3 = -4 ∧
    9 * bitFlipInvolution 5 = -2 ∧
    243 * bitFlipInvolution 7 = -2344 := by
  have h0 : bitFlipInvolution 0 = -1 := by
    unfold bitFlipInvolution
    conv_lhs => rw [Phi_zero, sub_zero, ← Phi_neg_one, Psi_Phi]
  have hm1 : bitFlipInvolution (-1) = 0 := by
    rw [← h0, bitFlipInvolution_involutive]
  have h1 : bitFlipInvolution 1 = 2 := by
    unfold bitFlipInvolution
    have hphi2 : Phi 2 = 2 * Phi 1 := by simpa using Phi_two_mul 1
    have h3 : 3 * (-1 - Phi 1) = 3 * Phi 2 := by
      rw [hphi2]; linear_combination -3 * three_mul_Phi_one
    have heq : -1 - Phi 1 = Phi 2 := mul_left_cancel₀ isUnit_three_padic.ne_zero h3
    rw [heq, Psi_Phi]
  have h2 : bitFlipInvolution 2 = 1 := by
    rw [← h1, bitFlipInvolution_involutive]
  have hm2 : 3 * bitFlipInvolution (-2) = -1 := by
    have h := bitFlipInvolution_two_mul (-1)
    rw [show (2 : ℤ_[2]) * (-1) = -2 by ring, hm1] at h
    linear_combination h
  have h4 : 3 * bitFlipInvolution 4 = 1 := by
    have h := bitFlipInvolution_two_mul 2
    rw [show (2 : ℤ_[2]) * 2 = 4 by norm_num, h2] at h
    linear_combination h
  have h8 : 9 * bitFlipInvolution 8 = -1 := by
    have h := bitFlipInvolution_two_mul 4
    rw [show (2 : ℤ_[2]) * 4 = 8 by norm_num] at h
    linear_combination 3 * h + 2 * h4
  have h5 : 9 * bitFlipInvolution 5 = -2 := by
    have h := bitFlipInvolution_two_mul_add_one 2
    rw [show (2 : ℤ_[2]) * 2 + 1 = 5 by norm_num, show (3 : ℤ_[2]) * 2 + 2 = 8 by norm_num] at h
    linear_combination 9 * h + 2 * h8
  have h3 : 9 * bitFlipInvolution 3 = -4 := by
    have h := bitFlipInvolution_two_mul_add_one 1
    rw [show (2 : ℤ_[2]) * 1 + 1 = 3 by norm_num, show (3 : ℤ_[2]) * 1 + 2 = 5 by norm_num] at h
    linear_combination 9 * h + 2 * h5
  have h7 : 243 * bitFlipInvolution 7 = -2344 := by
    have h10 : 3 * bitFlipInvolution 10 + 1 = 2 * bitFlipInvolution 5 := by
      simpa [show (2 : ℤ_[2]) * 5 = 10 by norm_num] using bitFlipInvolution_two_mul 5
    have h20 : 3 * bitFlipInvolution 20 + 1 = 2 * bitFlipInvolution 10 := by
      simpa [show (2 : ℤ_[2]) * 10 = 20 by norm_num] using bitFlipInvolution_two_mul 10
    have h13 : bitFlipInvolution 13 = 2 * bitFlipInvolution 20 := by
      simpa [show (2 : ℤ_[2]) * 6 + 1 = 13 by norm_num, show (3 : ℤ_[2]) * 6 + 2 = 20 by norm_num]
        using bitFlipInvolution_two_mul_add_one 6
    have h26 : 3 * bitFlipInvolution 26 + 1 = 2 * bitFlipInvolution 13 := by
      simpa [show (2 : ℤ_[2]) * 13 = 26 by norm_num] using bitFlipInvolution_two_mul 13
    have h17 : bitFlipInvolution 17 = 2 * bitFlipInvolution 26 := by
      simpa [show (2 : ℤ_[2]) * 8 + 1 = 17 by norm_num, show (3 : ℤ_[2]) * 8 + 2 = 26 by norm_num]
        using bitFlipInvolution_two_mul_add_one 8
    have h11 : bitFlipInvolution 11 = 2 * bitFlipInvolution 17 := by
      simpa [show (2 : ℤ_[2]) * 5 + 1 = 11 by norm_num, show (3 : ℤ_[2]) * 5 + 2 = 17 by norm_num]
        using bitFlipInvolution_two_mul_add_one 5
    have h7s : bitFlipInvolution 7 = 2 * bitFlipInvolution 11 := by
      simpa [show (2 : ℤ_[2]) * 3 + 1 = 7 by norm_num, show (3 : ℤ_[2]) * 3 + 2 = 11 by norm_num]
        using bitFlipInvolution_two_mul_add_one 3
    linear_combination
      243 * h7s + 486 * h11 + 972 * h17 + 648 * h26 + 1296 * h13 + 864 * h20 + 576 * h10 + 128 * h5
  exact ⟨h0, hm1, h1, h2, hm2, h4, h3, h5, h7⟩

end Part1BitFlipInvolution

/-!
## Part 2: THEOREM A — Strict-Descent Classification `{m ∈ ℤ : J(m) ∈ ℤ} == {-1, 0, 1, 2}`
-/

section Part2StrictDescentIntegerClassification

/-- Integer parity equivalence in `ℤ_[2]`: `(2 : ℤ_[2]) ∣ (m : ℤ_[2]) ↔ m % 2 = 0`. -/
theorem two_dvd_intCast_iff (m : ℤ) : (2 : ℤ_[2]) ∣ (m : ℤ_[2]) ↔ m % 2 = 0 := by
  have h := PadicInt.pow_p_dvd_int_iff (p := 2) 1 m
  simp only [pow_one, Nat.cast_ofNat] at h
  rw [h]
  omega

/-- Compatibility of `compStep2` with `compStepInt` under `ℤ ↪ ℤ_[2]`. -/
theorem compStep2_intCast (m : ℤ) : compStep2 (m : ℤ_[2]) = (compStepInt m : ℤ_[2]) := by
  apply mul_left_cancel₀ two_ne_zero_padic
  by_cases h : m % 2 = 0
  · have h2 : (2 : ℤ_[2]) ∣ (m : ℤ_[2]) := (two_dvd_intCast_iff m).mpr h
    rw [two_mul_compStep2_even h2]
    unfold compStepInt
    simp only [h, ↓reduceIte]
    have hZ : 2 * (m / 2) = m := by omega
    exact_mod_cast hZ.symm
  · have h2 : ¬ (2 : ℤ_[2]) ∣ (m : ℤ_[2]) := fun hd => h ((two_dvd_intCast_iff m).mp hd)
    rw [two_mul_compStep2_odd h2]
    unfold compStepInt
    simp only [h, ↓reduceIte]
    have hZ : 2 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
    exact_mod_cast hZ.symm

/-- Iterated compatibility of `compStep2` with `compIterInt` under `ℤ ↪ ℤ_[2]`. -/
theorem compStep2_iter_intCast (t : ℕ) (m : ℤ) :
    (compStep2^[t]) (m : ℤ_[2]) = (compIterInt t m : ℤ_[2]) := by
  induction t generalizing m with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, compStep2_intCast, ih, compIterInt_succ]

/-- **1-Step `7 / 8` Opposite-Parity Strict Product Descent**:
for ANY opposite-parity integers `a, b : ℤ` with `2 ≤ |a|` and `2 ≤ |b|`,
`8 * (|compStepInt a| * |compStepInt b|) ≤ 7 * (|a| * |b|)` and strictly
`|compStepInt a| * |compStepInt b| < |a| * |b|`. -/
theorem int_opposite_parity_product_descent {a b : ℤ}
    (hopp : (a % 2 = 0 ∧ b % 2 ≠ 0) ∨ (a % 2 ≠ 0 ∧ b % 2 = 0))
    (ha : 2 ≤ a.natAbs) (hb : 2 ≤ b.natAbs) :
    8 * ((compStepInt a).natAbs * (compStepInt b).natAbs) ≤ 7 * (a.natAbs * b.natAbs) ∧
    (compStepInt a).natAbs * (compStepInt b).natAbs < a.natAbs * b.natAbs := by
  have heven_abs : ∀ x : ℤ, x % 2 = 0 → 2 * (compStepInt x).natAbs = x.natAbs := by
    intro x hx
    unfold compStepInt; simp only [hx, ↓reduceIte]
    have hZ : 2 * (x / 2) = x := by omega
    have := congrArg Int.natAbs hZ
    rw [Int.natAbs_mul] at this
    simpa using this
  have hodd_abs : ∀ y : ℤ, y % 2 ≠ 0 → 2 * (compStepInt y).natAbs ≤ 3 * y.natAbs + 1 := by
    intro y hy
    unfold compStepInt; simp only [hy, ↓reduceIte]
    have hZ : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
    have h1 : 2 * ((3 * y + 1) / 2).natAbs = (3 * y + 1).natAbs := by
      have := congrArg Int.natAbs hZ
      rw [Int.natAbs_mul] at this
      simpa using this
    rw [h1]
    omega
  have hcore : ∀ u v : ℤ, u % 2 = 0 → v % 2 ≠ 0 → 2 ≤ u.natAbs → 2 ≤ v.natAbs →
      8 * ((compStepInt u).natAbs * (compStepInt v).natAbs) ≤ 7 * (u.natAbs * v.natAbs) := by
    intro u v hu hv hu2 hv2
    have h1 := heven_abs u hu
    have h2 := hodd_abs v hv
    nlinarith
  have h87 : 8 * ((compStepInt a).natAbs * (compStepInt b).natAbs) ≤ 7 * (a.natAbs * b.natAbs) := by
    rcases hopp with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
    · exact hcore a b ha0 hb1 ha hb
    · rw [mul_comm (compStepInt a).natAbs, mul_comm a.natAbs]
      exact hcore b a hb0 ha1 hb ha
  refine ⟨h87, ?_⟩
  have hpos : 0 < a.natAbs * b.natAbs := by nlinarith
  omega

/-- Every integer pair `(m, k)` with `J(m) = k` enters `{-1, 0, 1, 2}` in finitely many steps. -/
theorem bitFlip_int_orbit_hits_small {m k : ℤ} (hmk : bitFlipInvolution (m : ℤ_[2]) = (k : ℤ_[2])) :
    ∃ t : ℕ, compIterInt t m ∈ ({-1, 0, 1, 2} : Finset ℤ) := by
  suffices h : ∀ N : ℕ, ∀ a b : ℤ, a.natAbs * b.natAbs = N →
      bitFlipInvolution (a : ℤ_[2]) = (b : ℤ_[2]) →
      ∃ t : ℕ, compIterInt t a ∈ ({-1, 0, 1, 2} : Finset ℤ) from
    h (m.natAbs * k.natAbs) m k rfl hmk
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b hab hJ
    by_cases ha : a.natAbs ≤ 1
    · refine ⟨0, ?_⟩
      simp only [compIterInt_zero, Finset.mem_insert, Finset.mem_singleton]
      omega
    · by_cases hb : b.natAbs ≤ 1
      · have hJb : bitFlipInvolution (b : ℤ_[2]) = (a : ℤ_[2]) := by
          rw [← hJ, bitFlipInvolution_involutive]
        obtain ⟨h0, hm1, h1, _, _, _, _, _, _⟩ := bitFlipInvolution_small_values
        have ha_small : a = -1 ∨ a = 0 ∨ a = 2 := by
          have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 := by omega
          rcases hb_cases with rfl | rfl | rfl
          · right; left
            have heq : (a : ℤ_[2]) = ((0 : ℤ) : ℤ_[2]) := by simpa [hm1] using hJb.symm
            exact Int.cast_injective heq
          · left
            have heq : (a : ℤ_[2]) = ((-1 : ℤ) : ℤ_[2]) := by simpa [h0] using hJb.symm
            exact Int.cast_injective heq
          · right; right
            have heq : (a : ℤ_[2]) = ((2 : ℤ) : ℤ_[2]) := by simpa [h1] using hJb.symm
            exact Int.cast_injective heq
        refine ⟨0, ?_⟩
        simp only [compIterInt_zero, Finset.mem_insert, Finset.mem_singleton]
        omega
      · have hopp : (a % 2 = 0 ∧ b % 2 ≠ 0) ∨ (a % 2 ≠ 0 ∧ b % 2 = 0) := by
          have hpar := two_dvd_bitFlipInvolution_iff (a : ℤ_[2])
          rw [hJ, two_dvd_intCast_iff, two_dvd_intCast_iff] at hpar
          by_cases ha0 : a % 2 = 0
          · left; exact ⟨ha0, fun hb0 => (hpar.mp hb0) ha0⟩
          · right; exact ⟨ha0, hpar.mpr ha0⟩
        have hdesc := (int_opposite_parity_product_descent hopp (by omega) (by omega)).2
        have hJ' : bitFlipInvolution ((compStepInt a : ℤ) : ℤ_[2]) = ((compStepInt b : ℤ) : ℤ_[2]) := by
          rw [← compStep2_intCast, ← compStep2_intCast, bitFlipInvolution_compStep2, hJ]
        rcases ih ((compStepInt a).natAbs * (compStepInt b).natAbs) (hab ▸ hdesc)
          (compStepInt a) (compStepInt b) rfl hJ' with ⟨t, ht⟩
        exact ⟨t + 1, by rwa [compIterInt_succ]⟩

/-- **THEOREM A (Unconditional Complete Integer Classification of `J`)**:
`{m ∈ ℤ : J(m) ∈ ℤ} = {-1, 0, 1, 2}` — 100% unconditional, ZERO Collatz assumption! -/
theorem bitFlip_int_iff (m : ℤ) :
    (∃ k : ℤ, bitFlipInvolution (m : ℤ_[2]) = (k : ℤ_[2])) ↔
      m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 := by
  obtain ⟨h0, hm1, h1, h2, hm2, h4, _, _, _⟩ := bitFlipInvolution_small_values
  constructor
  · rintro ⟨k, hmk⟩
    by_contra hnot
    have hex : ∃ t : ℕ, compIterInt t m ∈ ({-1, 0, 1, 2} : Finset ℤ) :=
      bitFlip_int_orbit_hits_small hmk
    let t₀ := Nat.find hex
    have ht₀ : compIterInt t₀ m ∈ ({-1, 0, 1, 2} : Finset ℤ) := Nat.find_spec hex
    have ht₀_pos : 1 ≤ t₀ := by
      by_contra hlt
      have htz : t₀ = 0 := by omega
      rw [htz, compIterInt_zero] at ht₀
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht₀
      exact hnot ht₀
    set u : ℤ := compIterInt (t₀ - 1) m
    have hu_not : u ∉ ({-1, 0, 1, 2} : Finset ℤ) := Nat.find_min hex (by omega)
    have hu_step : compStepInt u ∈ ({-1, 0, 1, 2} : Finset ℤ) := by
      have hsucc : compStepInt u = compIterInt t₀ m := by
        dsimp only [u]
        rw [← compIterInt_succ', Nat.sub_add_cancel ht₀_pos]
      rwa [hsucc]
    have hu_val : u = -2 ∨ u = 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_not hu_step
      unfold compStepInt at hu_step
      by_cases hev : u % 2 = 0
      · simp only [hev, ↓reduceIte] at hu_step; omega
      · simp only [hev, ↓reduceIte] at hu_step; omega
    have hu_int : bitFlipInvolution (u : ℤ_[2]) = ((compIterInt (t₀ - 1) k : ℤ) : ℤ_[2]) := by
      dsimp only [u]
      rw [← compStep2_iter_intCast, ← compStep2_iter_intCast, bitFlipInvolution_compStep2_iter, hmk]
    rcases hu_val with hu_m2 | hu_4
    · rw [hu_m2] at hu_int
      have h3 : (((3 * compIterInt (t₀ - 1) k : ℤ) : ℤ_[2])) = (-1 : ℤ_[2]) := by
        push_cast; rw [← hu_int]; simpa using hm2
      have hZ : 3 * compIterInt (t₀ - 1) k = -1 := Int.cast_injective h3
      omega
    · rw [hu_4] at hu_int
      have h3 : (((3 * compIterInt (t₀ - 1) k : ℤ) : ℤ_[2])) = (1 : ℤ_[2]) := by
        push_cast; rw [← hu_int]; simpa using h4
      have hZ : 3 * compIterInt (t₀ - 1) k = 1 := Int.cast_injective h3
      omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simpa using hm1⟩
    · exact ⟨-1, by simpa using h0⟩
    · exact ⟨2, by simpa using h1⟩
    · exact ⟨1, by simpa using h2⟩

end Part2StrictDescentIntegerClassification

/-!
## Part 3: THEOREM B — Unconditional `2`-Adic Localization Reformulation of `CollatzConjecture`
-/

section Part3LocalizationEquivalence

/-- Membership of a `2`-adic integer in the `3`-localized ring `ℤ[1/3] ⊂ ℤ_[2]`:
`∃ p : ℤ, ∃ e : ℕ, 3^e * z = p`. -/
def InZInv3 (z : ℤ_[2]) : Prop :=
  ∃ (p : ℤ) (e : ℕ), (3 : ℤ_[2]) ^ e * z = (p : ℤ_[2])

private theorem compStepQ_eq_ratCollatzStep (q : ℚ) : compStepQ q = ratCollatzStep q := by
  unfold compStepQ ratCollatzStep
  have h : q.num % 2 = 0 ↔ Even q.num := by rw [Int.even_iff]
  by_cases h0 : q.num % 2 = 0
  · simp [h0, h.mp h0]
  · simp [h0, mt h.mpr h0]

private theorem compStepQ_iter_eq_ratCollatzIter (t : ℕ) (q : ℚ) :
    (compStepQ^[t]) q = ratCollatzIter t q := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ratCollatzIter_succ, compStepQ_eq_ratCollatzStep, ih]

/-- Exact bridge between `InZInv3` in `ℤ_[2]` and `IsThreeLocalInt` in `ℚ`. -/
theorem inZInv3_iff_exists_threeLocalInt (z : ℤ_[2]) :
    InZInv3 z ↔ ∃ q : ℚ, IsThreeLocalInt q ∧ z = ratToPadicInt q := by
  constructor
  · rintro ⟨p, e, hpe⟩
    set q : ℚ := (p : ℚ) / (((3 : ℕ) ^ e : ℕ) : ℚ)
    have h3e_odd : (((3 : ℕ) ^ e : ℕ) : ℤ) % 2 ≠ 0 := by
      have hodd : Odd (3 ^ e) := Odd.pow (by decide : Odd 3)
      rcases hodd with ⟨t, ht⟩; omega
    have hdiv := isTwoLocal_int_div_odd (a := p) (b := ((3 ^ e : ℕ) : ℤ)) h3e_odd
    have hq_eq : ((p : ℚ) / ((((3 ^ e : ℕ) : ℤ) : ℚ))) = q := by dsimp only [q]; push_cast; rfl
    rw [hq_eq] at hdiv
    have hden_dvd : q.den ∣ 3 ^ e := by
      have h3ne : (((3 ^ e : ℕ) : ℤ)) ≠ 0 := by positivity
      have hd := (rat_div_int_den_dvd p h3ne).1
      have hq_eq' : ((p : ℚ) / (((3 ^ e : ℕ) : ℤ) : ℚ)) = q := hq_eq
      rw [hq_eq'] at hd
      simpa using hd
    obtain ⟨e', _, he'⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hden_dvd
    have h3loc : IsThreeLocalInt q := ⟨e', he'⟩
    have hz_eq : z = ratToPadicInt q := by
      have h3e_ne : (3 : ℤ_[2]) ^ e ≠ 0 := pow_ne_zero e isUnit_three_padic.ne_zero
      apply mul_left_cancel₀ h3e_ne
      rw [hpe]
      have hmul := hdiv.2
      push_cast at hmul
      exact hmul.symm
    exact ⟨q, h3loc, hz_eq⟩
  · rintro ⟨q, ⟨e, he⟩, rfl⟩
    refine ⟨q.num, e, ?_⟩
    have hloc := isTwoLocal_of_isThreeLocalInt ⟨e, he⟩
    have hmul := den_mul_ratToPadicInt hloc
    rw [he] at hmul
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hmul

private theorem inZInv3_step_back {m : ℤ} (h : InZInv3 (bitFlipInvolution ((compStepInt m : ℤ) : ℤ_[2]))) :
    InZInv3 (bitFlipInvolution (m : ℤ_[2])) := by
  rcases h with ⟨p, e, hpe⟩
  by_cases hm : m % 2 = 0
  · set u : ℤ := m / 2
    have hm_eq : m = 2 * u := by omega
    have hstep : compStepInt m = u := by unfold compStepInt; simp only [hm, ↓reduceIte]; rfl
    rw [hstep] at hpe
    refine ⟨2 * p - 3 ^ e, e + 1, ?_⟩
    have h2m : 3 * bitFlipInvolution (2 * (u : ℤ_[2])) + 1 = 2 * bitFlipInvolution (u : ℤ_[2]) :=
      bitFlipInvolution_two_mul (u : ℤ_[2])
    have hm_cast : (m : ℤ_[2]) = 2 * (u : ℤ_[2]) := by exact_mod_cast hm_eq
    rw [hm_cast, pow_succ]
    push_cast
    linear_combination (3 : ℤ_[2]) ^ e * h2m + 2 * hpe
  · set u : ℤ := (m - 1) / 2
    have hm_eq : m = 2 * u + 1 := by omega
    have hstep : compStepInt m = 3 * u + 2 := by unfold compStepInt; simp only [hm, ↓reduceIte]; omega
    rw [hstep] at hpe
    refine ⟨2 * p, e, ?_⟩
    have hodd := bitFlipInvolution_two_mul_add_one (u : ℤ_[2])
    have hm_cast : (m : ℤ_[2]) = 2 * (u : ℤ_[2]) + 1 := by exact_mod_cast hm_eq
    have hst_cast : ((3 * u + 2 : ℤ) : ℤ_[2]) = 3 * (u : ℤ_[2]) + 2 := by push_cast; ring
    rw [hst_cast] at hpe
    rw [hm_cast, hodd]
    push_cast
    linear_combination 2 * hpe

/-- **Unconditional `ℤ[1/3]` Localization Equivalence on ALL of `ℤ`**:
`J(m) ∈ ℤ[1/3]` holds **IFF** the `3x + 1` orbit of `m` hits `{-1, 0, 1, 2}`! -/
theorem bitFlip_in_ZInv3_iff_reaches_small_int (m : ℤ) :
    InZInv3 (bitFlipInvolution (m : ℤ_[2])) ↔
      ∃ t : ℕ, compIterInt t m ∈ ({-1, 0, 1, 2} : Finset ℤ) := by
  constructor
  · intro hin
    rcases (inZInv3_iff_exists_threeLocalInt _).mp hin with ⟨q, h3q, hJq⟩
    rcases threeLocalInt_reaches_int h3q with ⟨t, ht⟩
    have hden1 : (ratCollatzIter t q).den = 1 := by simpa using ht 0
    have hlocq : IsTwoLocal q := isTwoLocal_of_isThreeLocalInt h3q
    set k : ℤ := (ratCollatzIter t q).num
    have hq_int : ratCollatzIter t q = (k : ℚ) := by
      have h := (Rat.num_div_den (ratCollatzIter t q)).symm
      rw [hden1, Nat.cast_one, div_one] at h
      exact h
    have hJt : bitFlipInvolution ((compIterInt t m : ℤ) : ℤ_[2]) = (k : ℤ_[2]) := by
      rw [← compStep2_iter_intCast, bitFlipInvolution_compStep2_iter, hJq,
        ← ratToPadicInt_compStepQ_iter t hlocq, compStepQ_iter_eq_ratCollatzIter, hq_int,
        ratToPadicInt_intCast]
    have hmem := (bitFlip_int_iff (compIterInt t m)).mp ⟨k, hJt⟩
    refine ⟨t, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hmem
  · rintro ⟨t, ht⟩
    induction t generalizing m with
    | zero =>
      rw [compIterInt_zero] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases (bitFlip_int_iff m).mpr ht with ⟨k, hk⟩
      exact ⟨k, 0, by simp [hk]⟩
    | succ t ih =>
      rw [compIterInt_succ] at ht
      exact inZInv3_step_back (ih (compStepInt m) ht)

private theorem compIterInt_natCast_eq (t n : ℕ) :
    compIterInt t (n : ℤ) = (compIter t n : ℤ) := by
  apply Int.cast_injective (α := ℤ_[2])
  rw [← compStep2_iter_intCast, Int.cast_natCast, compStep2_iter_natCast, Int.cast_natCast]

/-- **THEOREM B — Brand-New Unconditional `2`-Adic Localization Characterization of `ReachesOne`**:
for EVERY positive integer `n > 0`:
**`ReachesOne n ⟺ J(n) ∈ ℤ[1/3]`**! -/
theorem reachesOne_iff_bitFlip_in_ZInv3 {n : ℕ} (hn : 0 < n) :
    ReachesOne n ↔ InZInv3 (bitFlipInvolution (n : ℤ_[2])) := by
  rw [reachesOne_iff_compReachesOne hn]
  have hiff := bitFlip_in_ZInv3_iff_reaches_small_int (n : ℤ)
  rw [Int.cast_natCast] at hiff
  rw [hiff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [compIterInt_natCast_eq, ht]
    simp
  · rintro ⟨t, ht⟩
    rw [compIterInt_natCast_eq] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    have hpos : 0 < compIter t n := by
      have hcomp_pos : ∀ k m : ℕ, 0 < m → 0 < compIter k m := by
        intro k
        induction k with
        | zero => intro m hm; exact hm
        | succ k ih =>
          intro m hm
          rw [compIter_succ]
          apply ih
          unfold compStep
          split_ifs <;> omega
      exact hcomp_pos t n hn
    have h12 : compIter t n = 1 ∨ compIter t n = 2 := by omega
    rcases h12 with h1 | h2
    · exact ⟨t, h1⟩
    · refine ⟨t + 1, ?_⟩
      rw [compIter_succ', h2]; rfl

/-- **Headline `2`-Adic Localization Reformulation of the Collatz Conjecture**:
`CollatzConjecture ↔ ∀ n : ℕ, 0 < n → InZInv3 (bitFlipInvolution (n : ℤ_[2]))`! -/
theorem collatzConjecture_iff_forall_bitFlip_in_ZInv3 :
    CollatzConjecture ↔ ∀ n : ℕ, 0 < n → InZInv3 (bitFlipInvolution (n : ℤ_[2])) := by
  constructor
  · intro h n hn; exact (reachesOne_iff_bitFlip_in_ZInv3 hn).mp (h n hn)
  · intro h n hn; exact (reachesOne_iff_bitFlip_in_ZInv3 hn).mpr (h n hn)

/-- Exact `-v_3(J(n)) == e_first(n)` Denominator Formula:
for EVERY positive integer `n > 0` with `ReachesOne n`, if `t₀` is the first time `compIter t₀ n ∈ {1, 2}`
(i.e. `∀ j < t₀, compIter j n ≠ 1 ∧ compIter j n ≠ 2`) and `e_first` counts the even steps before `t₀`,
then `J(n)` is the `2`-adic image of a reduced rational `q ∈ ℤ[1/3]` with exact reduced denominator
`q.den = 3 ^ e_first`! -/
theorem bitFlip_exact_three_pow_den_of_first_hit {n t₀ : ℕ} (hn : 0 < n)
    (hhit : compIter t₀ n = 1 ∨ compIter t₀ n = 2)
    (hfirst : ∀ j < t₀, compIter j n ≠ 1 ∧ compIter j n ≠ 2) :
    ∃ q : ℚ, IsThreeLocalInt q ∧ bitFlipInvolution (n : ℤ_[2]) = ratToPadicInt q ∧
      q.den = 3 ^ ((Finset.range t₀).filter (fun j => compIter j n % 2 = 0)).card := by
  have hcomp_pos : ∀ k m : ℕ, 0 < m → 0 < compIter k m := by
    intro k
    induction k with
    | zero => intro m hm; exact hm
    | succ k ih =>
      intro m hm; rw [compIter_succ]; apply ih; unfold compStep; split_ifs <;> omega
  induction t₀ generalizing n with
  | zero =>
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, pow_zero]
    obtain ⟨_, _, h1, h2, _, _, _, _, _⟩ := bitFlipInvolution_small_values
    rcases hhit with hn1 | hn2
    · rw [compIter_zero] at hn1; subst hn1
      refine ⟨2, ⟨0, by norm_num⟩, ?_, by norm_num⟩
      have h2q : ratToPadicInt (2 : ℚ) = (2 : ℤ_[2]) := by
        simpa using ratToPadicInt_natCast 2
      simpa [h2q] using h1
    · rw [compIter_zero] at hn2; subst hn2
      refine ⟨1, ⟨0, by norm_num⟩, ?_, by norm_num⟩
      have h1q : ratToPadicInt (1 : ℚ) = (1 : ℤ_[2]) := by
        simpa using ratToPadicInt_natCast 1
      simpa [h1q] using h2
  | succ t ih =>
    have hnot0 : n ≠ 1 ∧ n ≠ 2 := hfirst 0 (Nat.zero_lt_succ t)
    have hnext_pos : 0 < compStep n := by unfold compStep; split_ifs <;> omega
    have hnext_hit : compIter t (compStep n) = 1 ∨ compIter t (compStep n) = 2 := by
      rwa [← compIter_succ]
    have hnext_first : ∀ j < t, compIter j (compStep n) ≠ 1 ∧ compIter j (compStep n) ≠ 2 := by
      intro j hj
      have h := hfirst (j + 1) (by omega)
      rwa [compIter_succ] at h
    obtain ⟨q', h3q', hJq', hden'⟩ := ih hnext_pos hnext_hit hnext_first
    have hIn : InZInv3 (bitFlipInvolution (n : ℤ_[2])) := by
      have h1 : InZInv3 (bitFlipInvolution ((compStepInt (n : ℤ) : ℤ) : ℤ_[2])) := by
        have hs : compStepInt (n : ℤ) = (compStep n : ℤ) := by
          simpa [compIterInt_succ, compIter_succ] using compIterInt_natCast_eq 1 n
        rw [hs, Int.cast_natCast]
        exact (inZInv3_iff_exists_threeLocalInt _).mpr ⟨q', h3q', hJq'⟩
      simpa using inZInv3_step_back h1
    obtain ⟨q, h3q, hJq⟩ := (inZInv3_iff_exists_threeLocalInt _).mp hIn
    have hloc_q : IsTwoLocal q := isTwoLocal_of_isThreeLocalInt h3q
    have hloc_q' : IsTwoLocal q' := isTwoLocal_of_isThreeLocalInt h3q'
    have hstep_q : ratCollatzStep q = q' := by
      apply ratToPadicInt_injective (ratCollatzStep_isTwoLocal hloc_q) hloc_q'
      rw [← compStepQ_eq_ratCollatzStep, ratToPadicInt_compStepQ hloc_q, ← hJq,
        ← bitFlipInvolution_compStep2, compStep2_natCast, hJq']
    have hcard_shift :
        ((Finset.range (t + 1)).filter (fun j => compIter j n % 2 = 0)).card =
          (if n % 2 = 0 then 1 else 0) +
            ((Finset.range t).filter (fun j => compIter j (compStep n) % 2 = 0)).card := by
      rw [Finset.range_eq_Ico]
      have hsplit : Finset.Ico 0 (t + 1) = insert 0 ((Finset.range t).image (· + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hx
          by_cases hx0 : x = 0
          · left; exact hx0
          · right; exact ⟨x - 1, by omega, by omega⟩
        · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
      rw [hsplit, Finset.filter_insert]
      have h0not : (0 : ℕ) ∉ ((Finset.range t).image (· + 1)).filter (fun j => compIter j n % 2 = 0) := by
        simp
      have himg : (((Finset.range t).image (· + 1)).filter (fun j => compIter j n % 2 = 0)).card =
          ((Finset.range t).filter (fun j => compIter j (compStep n) % 2 = 0)).card := by
        rw [Finset.filter_image]
        rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
        congr 1
      simp only [compIter_zero]
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte]
        rw [Finset.card_insert_of_notMem h0not, himg]; omega
      · simp only [hev, ↓reduceIte]
        rw [himg, zero_add]
    refine ⟨q, h3q, hJq, ?_⟩
    rw [hcard_shift]
    by_cases hnev : n % 2 = 0
    · simp only [hnev, ↓reduceIte]
      have hq_odd : ¬ Even q.num := by
        have h2n : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := (two_dvd_natCast_iff n).mpr hnev
        have h2q : ¬ (2 : ℤ_[2]) ∣ ratToPadicInt q := by
          rw [← hJq, two_dvd_bitFlipInvolution_iff]; exact not_not.mpr h2n
        rw [two_dvd_ratToPadicInt_iff hloc_q] at h2q
        rw [Int.even_iff]; exact h2q
      have h3dvd : 3 ∣ q.den := by
        rcases h3q with ⟨e, he⟩
        cases e with
        | zero =>
          simp only [pow_zero] at he
          have hqZ : q = (q.num : ℚ) := by
            have := (Rat.num_div_den q).symm; rw [he, Nat.cast_one, div_one] at this; exact this
          have hJint : bitFlipInvolution ((n : ℤ) : ℤ_[2]) = (q.num : ℤ_[2]) := by
            rw [Int.cast_natCast, hJq]
            conv_lhs => rw [hqZ]
            exact ratToPadicInt_intCast q.num
          have hsmall := (bitFlip_int_iff (n : ℤ)).mp ⟨q.num, hJint⟩
          omega
        | succ e => exact ⟨3 ^ e, by rw [he, pow_succ]; ring⟩
      have hdiv3 := ratCollatzStep_odd_den_div_three hloc_q h3dvd hq_odd
      rw [hstep_q, hden'] at hdiv3
      rcases h3dvd with ⟨c, hc⟩
      rw [hc, Nat.mul_div_right c (by decide : 0 < 3)] at hdiv3
      rw [hc, ← hdiv3, pow_add, pow_one]
    · simp only [hnev, ↓reduceIte, zero_add]
      have hq_ev : Even q.num := by
        have h2n : ¬ (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := fun hd => hnev ((two_dvd_natCast_iff n).mp hd)
        have h2q : (2 : ℤ_[2]) ∣ ratToPadicInt q := by
          rw [← hJq, two_dvd_bitFlipInvolution_iff]; exact h2n
        rw [two_dvd_ratToPadicInt_iff hloc_q] at h2q
        exact Int.even_iff.mpr h2q
      have hsame := (ratCollatzStep_even_num_den hq_ev).2
      rw [hstep_q, hden'] at hsame
      exact hsame.symm

/-! ### Reflected `3x - 1` Basin Separation & `5x + 1` Contrast -/

/-- The `3x - 1` `2`-adic bit-flip involution `J_{3,-1}(z) := affBitFlip 3 (-1) z`. -/
noncomputable def negBitFlip (z : ℤ_[2]) : ℤ_[2] :=
  affBitFlip 3 (-1) (by decide) (by decide) z

private theorem affStep2_neg_b {a b : ℤ} (ha : Odd a) (hb : Odd b) (x : ℤ_[2]) :
    affStep2 a (-b) ha hb.neg (-x) = -(affStep2 a b ha hb x) := by
  apply mul_left_cancel₀ two_ne_zero_padic
  by_cases hx : (2 : ℤ_[2]) ∣ x
  · have hnx : (2 : ℤ_[2]) ∣ (-x) := dvd_neg.mpr hx
    rw [affStep2_even ha hb.neg hnx, mul_neg, affStep2_even ha hb hx]
  · have hnx : ¬ (2 : ℤ_[2]) ∣ (-x) := fun hc => hx (by simpa using dvd_neg.mpr hc)
    rw [affStep2_odd ha hb.neg hnx, mul_neg (2 : ℤ_[2]), affStep2_odd ha hb hx]
    push_cast; ring

private theorem affStep2_iter_neg_b {a b : ℤ} (ha : Odd a) (hb : Odd b) (j : ℕ) (x : ℤ_[2]) :
    ((affStep2 a (-b) ha hb.neg)^[j]) (-x) = -(((affStep2 a b ha hb)^[j]) x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, affStep2_neg_b, ih]

private theorem padicDigit_two_neg (y : ℤ_[2]) : padicDigit 2 (-y) = padicDigit 2 y := by
  have h1 : (padicDigit 2 (-y)).val = 0 ↔ (2 : ℤ_[2]) ∣ (-y) := by
    change (-y).appr 1 = 0 ↔ (2 : ℤ_[2]) ∣ (-y); exact (two_dvd_iff_appr_one (-y)).symm
  have h2 : (padicDigit 2 y).val = 0 ↔ (2 : ℤ_[2]) ∣ y := by
    change y.appr 1 = 0 ↔ (2 : ℤ_[2]) ∣ y; exact (two_dvd_iff_appr_one y).symm
  have hlt1 := (padicDigit 2 (-y)).isLt
  have hlt2 := (padicDigit 2 y).isLt
  ext
  by_cases hy : (2 : ℤ_[2]) ∣ y
  · rw [h1.mpr (dvd_neg.mpr hy), h2.mpr hy]
  · have hne1 : (padicDigit 2 (-y)).val ≠ 0 := fun hc => hy (by simpa using dvd_neg.mpr (h1.mp hc))
    have hne2 : (padicDigit 2 y).val ≠ 0 := fun hc => hy (h2.mp hc)
    omega

/-- Exact reflection identity for `affPhi`: `Φ_{a,-b}(-x) = Φ_{a,b}(x)`. -/
theorem affPhi_neg_b {a b : ℤ} (ha : Odd a) (hb : Odd b) (x : ℤ_[2]) :
    affPhi a (-b) ha hb.neg (-x) = affPhi a b ha hb x := by
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  unfold affPhi mwPadicConj
  rw [toZModPow_padicOfDigits, toZModPow_padicOfDigits]
  congr 1
  unfold digitsPrefixNat
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  change (padicDigit 2 (((affStep2 a (-b) ha hb.neg)^[j]) (-x))).val =
    (padicDigit 2 (((affStep2 a b ha hb)^[j]) x)).val
  rw [affStep2_iter_neg_b, padicDigit_two_neg]

/-- Exact reflection identity for `affPsi`: `Ψ_{a,-b}(w) = -Ψ_{a,b}(w)`. -/
theorem affPsi_neg_b {a b : ℤ} (ha : Odd a) (hb : Odd b) (w : ℤ_[2]) :
    affPsi a (-b) ha hb.neg w = -(affPsi a b ha hb w) := by
  have h : affPhi a (-b) ha hb.neg (-(affPsi a b ha hb w)) = w := by
    rw [affPhi_neg_b ha hb, affPhi_affPsi_id ha hb]
  have h' := congrArg (affPsi a (-b) ha hb.neg) h
  rw [affPsi_affPhi_id ha hb.neg] at h'
  exact h'.symm

/-- Exact reflection identity for `affBitFlip`: `J_{a,-b}(z) = -J_{a,b}(-z)`. -/
theorem affBitFlip_neg_b {a b : ℤ} (ha : Odd a) (hb : Odd b) (z : ℤ_[2]) :
    affBitFlip a (-b) ha hb.neg z = -(affBitFlip a b ha hb (-z)) := by
  unfold affBitFlip
  rw [affPsi_neg_b ha hb]
  have hphi : affPhi a (-b) ha hb.neg z = affPhi a b ha hb (-z) := by
    have := affPhi_neg_b ha hb (-z)
    simpa only [neg_neg] using this
  rw [hphi]

/-- Exact Collatz-to-`3x - 1` reflection identity: `J_{3,-1}(z) = -J(-z)`. -/
theorem negBitFlip_eq_neg_bitFlip_neg (z : ℤ_[2]) :
    negBitFlip z = -(bitFlipInvolution (-z)) := by
  unfold negBitFlip
  have h := affBitFlip_neg_b (a := 3) (b := 1) (by decide) (by decide) z
  rw [affBitFlip_three_one_eq] at h
  exact h

/-- Complete unconditional integer classification for `3x - 1`:
`{m ∈ ℤ : J_{3,-1}(m) ∈ ℤ} = {-2, -1, 0, 1}`. -/
theorem negBitFlip_int_iff (m : ℤ) :
    (∃ k : ℤ, negBitFlip (m : ℤ_[2]) = (k : ℤ_[2])) ↔
      m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 := by
  have h := bitFlip_int_iff (-m)
  constructor
  · rintro ⟨k, hk⟩
    rw [negBitFlip_eq_neg_bitFlip_neg] at hk
    have hk' : bitFlipInvolution ((-m : ℤ) : ℤ_[2]) = ((-k : ℤ) : ℤ_[2]) := by
      push_cast; linear_combination -hk
    rcases h.mp ⟨-k, hk'⟩ with hm | hm | hm | hm <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · rcases h.mpr (Or.inr (Or.inr (Or.inr rfl))) with ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      rw [negBitFlip_eq_neg_bitFlip_neg]
      simp only [Int.cast_neg, neg_neg] at hk ⊢
      linear_combination -hk
    · rcases h.mpr (Or.inr (Or.inr (Or.inl rfl))) with ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      rw [negBitFlip_eq_neg_bitFlip_neg]
      simp only [Int.cast_neg, neg_neg] at hk ⊢
      linear_combination -hk
    · rcases h.mpr (Or.inr (Or.inl rfl)) with ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      rw [negBitFlip_eq_neg_bitFlip_neg]
      simp only [Int.cast_neg, Int.cast_zero, neg_zero] at hk ⊢
      linear_combination -hk
    · rcases h.mpr (Or.inl rfl) with ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      rw [negBitFlip_eq_neg_bitFlip_neg]
      simp only [Int.cast_neg] at hk ⊢
      linear_combination -hk

/-- Exact `ℤ[1/3]` characterization of the `B(1)` basin of `3x - 1`:
for ALL `n ≥ 1`, `(∃ k, negCompIter k n = 1) ↔ InZInv3 (negBitFlip n)`! -/
theorem negCompIter_reaches_one_iff_negBitFlip_in_ZInv3 {n : ℕ} (hn : 1 ≤ n) :
    (∃ k : ℕ, negCompIter k n = 1) ↔ InZInv3 (negBitFlip (n : ℤ_[2])) := by
  have hin_neg : InZInv3 (negBitFlip (n : ℤ_[2])) ↔ InZInv3 (bitFlipInvolution ((-(n : ℤ) : ℤ) : ℤ_[2])) := by
    rw [negBitFlip_eq_neg_bitFlip_neg]
    push_cast
    constructor
    · rintro ⟨p, e, hpe⟩; exact ⟨-p, e, by push_cast; linear_combination -hpe⟩
    · rintro ⟨p, e, hpe⟩; exact ⟨-p, e, by push_cast; linear_combination -hpe⟩
  rw [hin_neg, bitFlip_in_ZInv3_iff_reaches_small_int (-(n : ℤ))]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [compIterInt_neg_ofNat, hk]
    simp
  · rintro ⟨k, hk⟩
    rw [compIterInt_neg_ofNat] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    have hpos : 1 ≤ negCompIter k n := negCompIter_pos hn k
    have h1 : negCompIter k n = 1 := by omega
    exact ⟨k, h1⟩

/-- **Exact Non-`ℤ[1/3]` Separation of the `3x - 1` Attractors `{5, 7, 10}` and `{17, …, 34}`**:
`J(-5) = 4 / 5 ∉ ℤ[1/3]` and `J(-17) = 5296 / 1967 ∉ ℤ[1/3]`, cleanly separating `B(1)` from
both `B(5)` and `B(17)`! -/
theorem bitFlip_neg_five_and_seventeen_not_in_ZInv3 :
    (5 * bitFlipInvolution (-5) = 4 ∧ ¬ InZInv3 (bitFlipInvolution (-5)) ∧ ¬ InZInv3 (negBitFlip 5)) ∧
    (1967 * bitFlipInvolution (-17) = 5296 ∧ ¬ InZInv3 (bitFlipInvolution (-17)) ∧ ¬ InZInv3 (negBitFlip 17)) := by
  have h5_eq : 5 * bitFlipInvolution (-5) = 4 := by
    have h5 : bitFlipInvolution (-5) = 2 * bitFlipInvolution (-7) := by
      have h := bitFlipInvolution_two_mul_add_one (-3)
      rw [show (2 : ℤ_[2]) * (-3) + 1 = -5 by ring, show (3 : ℤ_[2]) * (-3) + 2 = -7 by ring] at h
      exact h
    have h7 : bitFlipInvolution (-7) = 2 * bitFlipInvolution (-10) := by
      have h := bitFlipInvolution_two_mul_add_one (-4)
      rw [show (2 : ℤ_[2]) * (-4) + 1 = -7 by ring, show (3 : ℤ_[2]) * (-4) + 2 = -10 by ring] at h
      exact h
    have h10 : 3 * bitFlipInvolution (-10) + 1 = 2 * bitFlipInvolution (-5) := by
      have h := bitFlipInvolution_two_mul (-5)
      rw [show (2 : ℤ_[2]) * (-5) = -10 by ring] at h
      exact h
    linear_combination -3 * h5 - 6 * h7 - 4 * h10
  have h5_not : ¬ InZInv3 (bitFlipInvolution (-5)) := by
    rintro ⟨p, e, hpe⟩
    have hpadic : (((5 * p : ℤ) : ℤ_[2])) = (((4 * (3 : ℤ) ^ e : ℤ) : ℤ_[2])) := by
      push_cast; linear_combination -5 * hpe + (3 : ℤ_[2]) ^ e * h5_eq
    have hZ : 5 * p = 4 * (3 : ℤ) ^ e := Int.cast_injective hpadic
    have h5dvd : (5 : ℤ) ∣ 4 * (3 : ℤ) ^ e := ⟨p, hZ.symm⟩
    have h5nat : 5 ∣ 4 * 3 ^ e := by
      have := Int.natCast_dvd.mp h5dvd
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop : Nat.Coprime 5 (4 * 3 ^ e) :=
      Nat.Coprime.mul_right (by decide) (Nat.Coprime.pow_right e (by decide))
    have : 5 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl 5) h5nat
      rwa [hcop.gcd_eq_one] at this
    omega
  have h5_neg_not : ¬ InZInv3 (negBitFlip 5) := by
    rintro ⟨p, e, hpe⟩
    apply h5_not
    rw [negBitFlip_eq_neg_bitFlip_neg] at hpe
    exact ⟨-p, e, by push_cast; linear_combination -hpe⟩
  have h17_eq : 1967 * bitFlipInvolution (-17) = 5296 := by
    have hs1 : bitFlipInvolution (-17) = 2 * bitFlipInvolution (-25) := by
      have h := bitFlipInvolution_two_mul_add_one (-9)
      rw [show (2 : ℤ_[2]) * (-9) + 1 = -17 by ring, show (3 : ℤ_[2]) * (-9) + 2 = -25 by ring] at h
      exact h
    have hs2 : bitFlipInvolution (-25) = 2 * bitFlipInvolution (-37) := by
      have h := bitFlipInvolution_two_mul_add_one (-13)
      rw [show (2 : ℤ_[2]) * (-13) + 1 = -25 by ring, show (3 : ℤ_[2]) * (-13) + 2 = -37 by ring] at h
      exact h
    have hs3 : bitFlipInvolution (-37) = 2 * bitFlipInvolution (-55) := by
      have h := bitFlipInvolution_two_mul_add_one (-19)
      rw [show (2 : ℤ_[2]) * (-19) + 1 = -37 by ring, show (3 : ℤ_[2]) * (-19) + 2 = -55 by ring] at h
      exact h
    have hs4 : bitFlipInvolution (-55) = 2 * bitFlipInvolution (-82) := by
      have h := bitFlipInvolution_two_mul_add_one (-28)
      rw [show (2 : ℤ_[2]) * (-28) + 1 = -55 by ring, show (3 : ℤ_[2]) * (-28) + 2 = -82 by ring] at h
      exact h
    have hs5 : 3 * bitFlipInvolution (-82) + 1 = 2 * bitFlipInvolution (-41) := by
      have h := bitFlipInvolution_two_mul (-41)
      rw [show (2 : ℤ_[2]) * (-41) = -82 by ring] at h
      exact h
    have hs6 : bitFlipInvolution (-41) = 2 * bitFlipInvolution (-61) := by
      have h := bitFlipInvolution_two_mul_add_one (-21)
      rw [show (2 : ℤ_[2]) * (-21) + 1 = -41 by ring, show (3 : ℤ_[2]) * (-21) + 2 = -61 by ring] at h
      exact h
    have hs7 : bitFlipInvolution (-61) = 2 * bitFlipInvolution (-91) := by
      have h := bitFlipInvolution_two_mul_add_one (-31)
      rw [show (2 : ℤ_[2]) * (-31) + 1 = -61 by ring, show (3 : ℤ_[2]) * (-31) + 2 = -91 by ring] at h
      exact h
    have hs8 : bitFlipInvolution (-91) = 2 * bitFlipInvolution (-136) := by
      have h := bitFlipInvolution_two_mul_add_one (-46)
      rw [show (2 : ℤ_[2]) * (-46) + 1 = -91 by ring, show (3 : ℤ_[2]) * (-46) + 2 = -136 by ring] at h
      exact h
    have hs9 : 3 * bitFlipInvolution (-136) + 1 = 2 * bitFlipInvolution (-68) := by
      have h := bitFlipInvolution_two_mul (-68)
      rw [show (2 : ℤ_[2]) * (-68) = -136 by ring] at h
      exact h
    have hs10 : 3 * bitFlipInvolution (-68) + 1 = 2 * bitFlipInvolution (-34) := by
      have h := bitFlipInvolution_two_mul (-34)
      rw [show (2 : ℤ_[2]) * (-34) = -68 by ring] at h
      exact h
    have hs11 : 3 * bitFlipInvolution (-34) + 1 = 2 * bitFlipInvolution (-17) := by
      have h := bitFlipInvolution_two_mul (-17)
      rw [show (2 : ℤ_[2]) * (-17) = -34 by ring] at h
      exact h
    have h3mul : 3 * (1967 * bitFlipInvolution (-17)) = 3 * 5296 := by
      linear_combination
        -243 * hs1 - 486 * hs2 - 972 * hs3 - 1944 * hs4 - 1296 * hs5
        - 2592 * hs6 - 5184 * hs7 - 10368 * hs8 - 6912 * hs9 - 4608 * hs10 - 3072 * hs11
    exact mul_left_cancel₀ isUnit_three_padic.ne_zero h3mul
  have h17_not : ¬ InZInv3 (bitFlipInvolution (-17)) := by
    rintro ⟨p, e, hpe⟩
    have hpadic : (((1967 * p : ℤ) : ℤ_[2])) = (((5296 * (3 : ℤ) ^ e : ℤ) : ℤ_[2])) := by
      push_cast; linear_combination -1967 * hpe + (3 : ℤ_[2]) ^ e * h17_eq
    have hZ : 1967 * p = 5296 * (3 : ℤ) ^ e := Int.cast_injective hpadic
    have h7dvd : (7 : ℤ) ∣ 5296 * (3 : ℤ) ^ e := ⟨281 * p, by linarith⟩
    have h7nat : 7 ∣ 5296 * 3 ^ e := by
      have := Int.natCast_dvd.mp h7dvd
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop : Nat.Coprime 7 (5296 * 3 ^ e) :=
      Nat.Coprime.mul_right (by decide) (Nat.Coprime.pow_right e (by decide))
    have : 7 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl 7) h7nat
      rwa [hcop.gcd_eq_one] at this
    omega
  have h17_neg_not : ¬ InZInv3 (negBitFlip 17) := by
    rintro ⟨p, e, hpe⟩
    apply h17_not
    rw [negBitFlip_eq_neg_bitFlip_neg] at hpe
    exact ⟨-p, e, by push_cast; linear_combination -hpe⟩
  exact ⟨⟨h5_eq, h5_not, h5_neg_not⟩, ⟨h17_eq, h17_not, h17_neg_not⟩⟩

/-- **`5x + 1` & General `ax + 1` Contrast (`J_{a,1}(0) = -1 / (a - 2) ∈ ℤ ↔ a = 3`)**:
for EVERY odd `a : ℤ` with `3 ≤ a`, `(a - 2) * J_{a,1}(0) = -1`, so `J_{a,1}(0) ∈ ℤ ↔ a = 3`
(in particular `3 * J_{5,1}(0) = -1`, hence `J_{5,1}(0) = -1/3 ∉ ℤ`)! -/
theorem affBitFlip_odd_one_zero_int_iff {a : ℤ} (ha : Odd a) (ha3 : 3 ≤ a) :
    ((a - 2 : ℤ) : ℤ_[2]) * affBitFlip a 1 ha (by decide) 0 = -1 ∧
    ((∃ k : ℤ, affBitFlip a 1 ha (by decide) 0 = (k : ℤ_[2])) ↔ a = 3) := by
  have heq : ((a - 2 : ℤ) : ℤ_[2]) * affBitFlip a 1 ha (by decide) 0 = -1 := by
    unfold affBitFlip
    rw [affPhi_zero ha (by decide), sub_zero]
    have h := affPsi_two_mul_add_one ha (by decide : Odd (1 : ℤ)) (-1)
    rw [show (2 : ℤ_[2]) * (-1) + 1 = -1 by ring] at h
    push_cast
    linear_combination h
  refine ⟨heq, ?_⟩
  constructor
  · rintro ⟨k, hk⟩
    have hpadic : ((((a - 2) * k : ℤ) : ℤ_[2])) = (-1 : ℤ_[2]) := by
      rw [Int.cast_mul, ← hk]; exact heq
    have hZ : (a - 2) * k = -1 := Int.cast_injective hpadic
    have hpos : 1 ≤ a - 2 := by omega
    have hk_neg : k ≤ -1 := by nlinarith
    nlinarith
  · rintro rfl
    refine ⟨-1, ?_⟩
    rw [affBitFlip_three_one_eq]
    exact bitFlipInvolution_small_values.1

end Part3LocalizationEquivalence

/-!
## Part 4: Periodic-Orbit Zero-`(-,-)` Sign Duality & All-`k` Mahler Non-`C^1` Rigidity (`‖a_{2^k}(J)‖ = 2^{-(k+1)}`)
-/

section Part4SignDualityAndMahlerRigidity

/-- Exact action of `bitFlipInvolution` on Böhm–Sontacchi periodic rational points `bsRat w`:
`J(bsRat w) = bsRat (fun i => !(w i))` for EVERY `p ≥ 1` and `w : Fin p → Bool`! -/
theorem bitFlipInvolution_bsRat {p : ℕ} (hp : 1 ≤ p) (w : Fin p → Bool) :
    bitFlipInvolution (ratToPadicInt (bsRat w)) = ratToPadicInt (bsRat (fun i => !(w i))) := by
  set w' : Fin p → Bool := fun i => !(w i)
  have hp0 : 0 < p := hp
  have hloc_w : IsTwoLocal (bsRat w) :=
    (isTwoLocal_iff_isOddDen _).mpr (bsRat_isOddDen hp w).1
  have hloc_w' : IsTwoLocal (bsRat w') :=
    (isTwoLocal_iff_isOddDen _).mpr (bsRat_isOddDen hp w').1
  set x := ratToPadicInt (bsRat w)
  set y := ratToPadicInt (bsRat w')
  have hbit_eq : ∀ j : ℕ, collatzBit2 x j + collatzBit2 y j = 1 := by
    intro j
    have hbit_rat : ∀ (u : Fin p → Bool) (hu : IsTwoLocal (bsRat u)),
        collatzBit2 (ratToPadicInt (bsRat u)) j = if u ⟨j % p, Nat.mod_lt j hp0⟩ then 1 else 0 := by
      intro u hu
      unfold collatzBit2
      rw [← ratToPadicInt_compStepQ_iter j hu, compStepQ_iter_eq_ratCollatzIter,
        ratCollatzIter_eq_collatzQIter, collatzQIter_bsRat hp0 j u]
      have hloc_j : IsTwoLocal (bsRat ((bsRot1^[j]) u)) :=
        (isTwoLocal_iff_isOddDen _).mpr (bsRat_isOddDen hp _).1
      rw [two_dvd_ratToPadicInt_iff hloc_j]
      have hqb := collatzQBit_bsRat hp0 ((bsRot1^[j]) u)
      have hrot_j : ((bsRot1^[j]) u) ⟨0, hp0⟩ = u ⟨j % p, Nat.mod_lt j hp0⟩ := by
        have hgen : ∀ (t : ℕ) (v : Fin p → Bool) (i : Fin p),
            ((bsRot1^[t]) v) i = v ⟨(i.val + t) % p, Nat.mod_lt _ hp0⟩ := by
          intro t
          induction t with
          | zero =>
            intro v i; simp only [Function.iterate_zero, id_eq, add_zero]
            congr 1; ext; exact (Nat.mod_eq_of_lt i.isLt).symm
          | succ t ih =>
            intro v i; rw [Function.iterate_succ_apply, ih (bsRot1 v) i]
            unfold bsRot1; congr 1; ext; dsimp only
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        simpa using hgen j u ⟨0, hp0⟩
      rw [hrot_j] at hqb
      unfold collatzQBit at hqb
      cases hu_bit : u ⟨j % p, Nat.mod_lt j hp0⟩
      · rw [hu_bit, decide_eq_false_iff_not, Int.not_odd_iff_even, Int.even_iff] at hqb
        simp [hqb]
      · rw [hu_bit, decide_eq_true_iff, Int.odd_iff] at hqb
        have hne : (bsRat ((bsRot1^[j]) u)).num % 2 ≠ 0 := by omega
        simp [hne]
    rw [hbit_rat w hloc_w, hbit_rat w' hloc_w']
    dsimp only [w']
    by_cases hb : w ⟨j % p, Nat.mod_lt j hp0⟩ = true <;> simp [hb]
  have hsum_phi : Phi x + Phi y = -1 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    rw [map_add, toZModPow_Phi, toZModPow_Phi, map_neg, map_one, ← Nat.cast_add]
    have hnat : phiNat x k + phiNat y k + 1 = 2 ^ k := by
      unfold phiNat
      rw [← Finset.sum_add_distrib]
      have h1 : ∑ j ∈ Finset.range k, (collatzBit2 x j * 2 ^ j + collatzBit2 y j * 2 ^ j) =
          ∑ j ∈ Finset.range k, 2 ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_mul, hbit_eq j, one_mul]
      rw [h1]
      clear h1
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have hcast : ((phiNat x k + phiNat y k + 1 : ℕ) : ZMod (2 ^ k)) = ((2 ^ k : ℕ) : ZMod (2 ^ k)) :=
      congrArg Nat.cast hnat
    rw [ZMod.natCast_self] at hcast
    rw [Nat.cast_add]
    push_cast at hcast
    linear_combination hcast
  unfold bitFlipInvolution
  have hy_phi : -1 - Phi x = Phi y := by linear_combination -hsum_phi
  rw [hy_phi, Psi_Phi]

/-- **Periodic-Orbit Zero-`(-,-)` Sign Duality**:
for EVERY period `p ≥ 1` and EVERY parity word `w : Fin p → Bool` with bitwise complement `w' = !w`:
1. ZERO `(-,-)` pairs exist: `¬ (bsRat w < 0 ∧ bsRat w' < 0)`!
2. Every non-`-1` negative periodic point (`bsRat w < 0 ∧ bsRat w ≠ -1`) maps strictly to a
   POSITIVE periodic point (`0 < bsRat w'`)! -/
theorem bitFlip_bsRat_zero_neg_neg {p : ℕ} (hp : 1 ≤ p) (w : Fin p → Bool) :
    ¬ (bsRat w < 0 ∧ bsRat (fun i => !(w i)) < 0) ∧
    (bsRat w < 0 → bsRat w ≠ -1 → 0 < bsRat (fun i => !(w i))) := by
  set w' : Fin p → Bool := fun i => !(w i)
  have hsum_wt : bsWordWeight w + bsWordWeight w' = p := by
    unfold bsWordWeight
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin p => w i = true)
        (Finset.univ.filter fun i : Fin p => w' i = true) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; dsimp only [w'] at h2; rw [h1] at h2; exact Bool.noConfusion h2
    have hunion : (Finset.univ.filter fun i : Fin p => w i = true) ∪
        (Finset.univ.filter fun i : Fin p => w' i = true) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, w']
      cases w i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have h3_lt_2 : bsRat w < 0 → 3 ^ bsWordWeight w' < 2 ^ p := by
    intro hneg
    have hgt : 2 ^ p < 3 ^ bsWordWeight w := (bsRat_sign_trichotomy hp w).2.2.mp hneg
    have h34 : 3 ^ p < 4 ^ p := Nat.pow_lt_pow_left (by decide) (by omega)
    have hmul : 3 ^ bsWordWeight w * 3 ^ bsWordWeight w' < 3 ^ bsWordWeight w * 2 ^ p := by
      calc
        3 ^ bsWordWeight w * 3 ^ bsWordWeight w' = 3 ^ p := by rw [← pow_add, hsum_wt]
        _ < 4 ^ p := h34
        _ = 2 ^ p * 2 ^ p := by rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow]
        _ < 3 ^ bsWordWeight w * 2 ^ p := Nat.mul_lt_mul_of_pos_right hgt (Nat.two_pow_pos p)
    exact Nat.lt_of_mul_lt_mul_left hmul
  constructor
  · rintro ⟨hneg1, hneg2⟩
    have h1 := h3_lt_2 hneg1
    have h2 := (bsRat_sign_trichotomy hp w').2.2.mp hneg2
    omega
  · intro hneg hne
    have h1 := h3_lt_2 hneg
    have hwt_pos : 1 ≤ bsWordWeight w' := by
      by_contra h0
      have h0' : bsWordWeight w' = 0 := by omega
      have hall : w = fun _ => true := by
        funext i
        by_contra hfalse
        have hfi : w i = false := by cases hw : w i <;> simp_all
        have hmem : i ∈ Finset.univ.filter (fun j : Fin p => w' j = true) := by
          simp [w', hfi]
        have hpos : 0 < bsWordWeight w' := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      rw [hall, bsRat_all_true hp] at hne
      exact hne rfl
    exact (bsRat_sign_trichotomy hp w').2.1.mpr ⟨hwt_pos, h1⟩

/-- Concrete self-dual `(+, +)` rational cycles:
`{1, 2}` (`p = 2`, `J(1) = 2`) and `{5/7, 11/7, 20/7, 10/7}` (`p = 4`, `J(20/7) = 5/7`). -/
theorem bitFlip_self_dual_pos_cycles :
    (bitFlipInvolution 1 = 2 ∧ compStepInt 1 = 2 ∧ compStepInt 2 = 1) ∧
    (bitFlipInvolution (ratToPadicInt (20 / 7 : ℚ)) = ratToPadicInt (5 / 7 : ℚ) ∧
      ratCollatzIter 2 (20 / 7 : ℚ) = 5 / 7 ∧ ratCollatzIter 4 (20 / 7 : ℚ) = 20 / 7) := by
  have h12 : bitFlipInvolution 1 = 2 ∧ compStepInt 1 = 2 ∧ compStepInt 2 = 1 :=
    ⟨bitFlipInvolution_small_values.2.2.1, by decide, by decide⟩
  obtain ⟨_, h5_11, h11_20, h20_10, h10_5, hper5, _⟩ := ratCollatz_orbit_one_seventh
  have h20_to_5 : ratCollatzIter 2 (20 / 7 : ℚ) = 5 / 7 := by
    rw [ratCollatzIter_succ, h20_10, ratCollatzIter_succ, h10_5, ratCollatzIter_zero]
  have h5_to_20 : ratCollatzIter 2 (5 / 7 : ℚ) = 20 / 7 := by
    rw [ratCollatzIter_succ, h5_11, ratCollatzIter_succ, h11_20, ratCollatzIter_zero]
  have hper20 : ratCollatzIter 4 (20 / 7 : ℚ) = 20 / 7 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, ratCollatzIter_add, h20_to_5, h5_to_20]
  -- Identify `20/7 = bsRat ![false, false, true, true]` and `5/7 = bsRat ![true, true, false, false]`.
  let w : Fin 4 → Bool := ![false, false, true, true]
  have hw20 : bsRat w = 20 / 7 := by
    have hword : collatzQWord 4 (20 / 7 : ℚ) = w := by
      funext i
      fin_cases i
      · unfold collatzQWord collatzQBit; rw [collatzQIter_zero]
        have hnum : (20 / 7 : ℚ).num = 20 := by norm_num
        rw [hnum]; decide
      · unfold collatzQWord collatzQBit
        rw [← ratCollatzIter_eq_collatzQIter, ratCollatzIter_succ, h20_10, ratCollatzIter_zero]
        have hnum : (10 / 7 : ℚ).num = 10 := by norm_num
        rw [hnum]; decide
      · unfold collatzQWord collatzQBit
        rw [← ratCollatzIter_eq_collatzQIter, h20_to_5]
        have hnum : (5 / 7 : ℚ).num = 5 := by norm_num
        rw [hnum]; decide
      · unfold collatzQWord collatzQBit
        dsimp only
        have h3 : ratCollatzIter 3 (20 / 7 : ℚ) = 11 / 7 := by
          rw [show (3 : ℕ) = 1 + 2 by rfl, ratCollatzIter_add, h20_to_5, ratCollatzIter_succ,
            h5_11, ratCollatzIter_zero]
        rw [← ratCollatzIter_eq_collatzQIter, h3]
        have hnum : (11 / 7 : ℚ).num = 11 := by norm_num
        rw [hnum]; decide
    rw [← hword]
    exact bsRat_collatzQWord_of_periodic (by decide) (by rwa [← ratCollatzIter_eq_collatzQIter])
  have hw5 : bsRat (fun i => !(w i)) = 5 / 7 := by
    have hword : collatzQWord 4 (5 / 7 : ℚ) = fun i => !(w i) := by
      funext i
      fin_cases i
      · unfold collatzQWord collatzQBit; rw [collatzQIter_zero]
        have hnum : (5 / 7 : ℚ).num = 5 := by norm_num
        rw [hnum]; decide
      · unfold collatzQWord collatzQBit
        rw [← ratCollatzIter_eq_collatzQIter, ratCollatzIter_succ, h5_11, ratCollatzIter_zero]
        have hnum : (11 / 7 : ℚ).num = 11 := by norm_num
        rw [hnum]; decide
      · unfold collatzQWord collatzQBit
        rw [← ratCollatzIter_eq_collatzQIter, h5_to_20]
        have hnum : (20 / 7 : ℚ).num = 20 := by norm_num
        rw [hnum]; decide
      · unfold collatzQWord collatzQBit
        dsimp only
        have h3 : ratCollatzIter 3 (5 / 7 : ℚ) = 10 / 7 := by
          rw [show (3 : ℕ) = 1 + 2 by rfl, ratCollatzIter_add, h5_to_20, ratCollatzIter_succ,
            h20_10, ratCollatzIter_zero]
        rw [← ratCollatzIter_eq_collatzQIter, h3]
        have hnum : (10 / 7 : ℚ).num = 10 := by norm_num
        rw [hnum]; decide
    rw [← hword]
    exact bsRat_collatzQWord_of_periodic (by decide) (by rwa [← ratCollatzIter_eq_collatzQIter])
  have hJ20 : bitFlipInvolution (ratToPadicInt (20 / 7 : ℚ)) = ratToPadicInt (5 / 7 : ℚ) := by
    rw [← hw20, ← hw5]
    exact bitFlipInvolution_bsRat (by decide) w
  exact ⟨h12, hJ20, h20_to_5, hper20⟩

/-! ### All-`k` Mahler Non-`C^1` Rigidity (`‖a_{2^k}(J)‖ = 2^{-(k+1)}`) -/

private theorem oddCount2_bitFlip_add (b : ℕ) (z : ℤ_[2]) :
    oddCount2 (Phi (bitFlipInvolution z)) b + oddCount2 (Phi z) b = b := by
  unfold oddCount2
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ j ∈ Finset.range b, bit2 (Phi (bitFlipInvolution z)) j + bit2 (Phi z) j = 1 := by
    intro j _
    rw [bit2_Phi_eq_collatzBit2, bit2_Phi_eq_collatzBit2]
    unfold collatzBit2
    rw [← bitFlipInvolution_compStep2_iter]
    by_cases h2 : (2 : ℤ_[2]) ∣ (compStep2^[j]) z
    · have hodd : ¬ (2 : ℤ_[2]) ∣ bitFlipInvolution ((compStep2^[j]) z) := by
        rw [two_dvd_bitFlipInvolution_iff]; exact not_not.mpr h2
      simp [h2, hodd]
    · have hev : (2 : ℤ_[2]) ∣ bitFlipInvolution ((compStep2^[j]) z) :=
        (two_dvd_bitFlipInvolution_iff _).mpr h2
      simp [h2, hev]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private theorem three_pow_congr_neg_one_pow_mod_four (s : ℕ) :
    (4 : ℤ_[2]) ∣ ((3 : ℤ_[2]) ^ s - (-1 : ℤ_[2]) ^ s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have heq : (3 : ℤ_[2]) ^ (s + 1) - (-1 : ℤ_[2]) ^ (s + 1) =
        3 * ((3 : ℤ_[2]) ^ s - (-1 : ℤ_[2]) ^ s) + 4 * (-1 : ℤ_[2]) ^ s := by
      rw [pow_succ', pow_succ']; ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right ih 3) (dvd_mul_right 4 _)

/-- **Key `2`-Adic Difference Congruence for `J`**:
for ALL `b ≥ 1` and ALL `z, m : ℤ_[2]`:
`J(z + 2^b * m) - J(z) ≡ (-1)^{b - 1} * 2^b * m (mod 2^{b + 2})`! -/
theorem bitFlip_add_two_pow_mul_congr {b : ℕ} (hb : 1 ≤ b) (z m : ℤ_[2]) :
    (2 : ℤ_[2]) ^ (b + 2) ∣
      (bitFlipInvolution (z + (2 : ℤ_[2]) ^ b * m) - bitFlipInvolution z -
        (-1 : ℤ_[2]) ^ (b - 1) * (2 : ℤ_[2]) ^ b * m) := by
  set y := bitFlipInvolution z
  set w := bitFlipInvolution (z + (2 : ℤ_[2]) ^ b * m)
  have hdvd_wy : (2 : ℤ_[2]) ^ b ∣ (w - y) := by
    rw [bitFlipInvolution_dvd_iff]
    exact ⟨m, by ring⟩
  rcases hdvd_wy with ⟨d, hd⟩
  have hw_eq : w = y + (2 : ℤ_[2]) ^ b * d := by linear_combination hd
  have hphi_eq : Phi (y + (2 : ℤ_[2]) ^ b * d) - Phi y = -(Phi (z + (2 : ℤ_[2]) ^ b * m) - Phi z) := by
    rw [← hw_eq]
    dsimp only [w, y]
    unfold bitFlipInvolution
    rw [Phi_Psi, Phi_Psi]; ring
  rw [Phi_add_two_pow_mul b y d, Phi_add_two_pow_mul b z m] at hphi_eq
  have hcancel :
      Phi ((compStep2^[b]) y + (3 : ℤ_[2]) ^ oddCount2 (Phi y) b * d) - Phi ((compStep2^[b]) y) =
        -(Phi ((compStep2^[b]) z + (3 : ℤ_[2]) ^ oddCount2 (Phi z) b * m) - Phi ((compStep2^[b]) z)) := by
    rw [← mul_neg] at hphi_eq
    exact mul_left_cancel₀ (pow_ne_zero b two_ne_zero_padic) hphi_eq
  set s_y := oddCount2 (Phi y) b
  set s_z := oddCount2 (Phi z) b
  have hs_sum : s_y + s_z = b := oddCount2_bitFlip_add b z
  have h4_lhs : (4 : ℤ_[2]) ∣
      ((Phi ((compStep2^[b]) y + (3 : ℤ_[2]) ^ s_y * d) - Phi ((compStep2^[b]) y)) -
        (3 : ℤ_[2]) ^ s_y * d) := by
    have h1 := Phi_mod_four_eq_id ((compStep2^[b]) y + (3 : ℤ_[2]) ^ s_y * d)
    have h2 := Phi_mod_four_eq_id ((compStep2^[b]) y)
    have heq :
        (Phi ((compStep2^[b]) y + (3 : ℤ_[2]) ^ s_y * d) - Phi ((compStep2^[b]) y)) -
          (3 : ℤ_[2]) ^ s_y * d =
        (Phi ((compStep2^[b]) y + (3 : ℤ_[2]) ^ s_y * d) - ((compStep2^[b]) y + (3 : ℤ_[2]) ^ s_y * d)) -
          (Phi ((compStep2^[b]) y) - (compStep2^[b]) y) := by ring
    rw [heq]; exact dvd_sub h1 h2
  have h4_rhs : (4 : ℤ_[2]) ∣
      ((Phi ((compStep2^[b]) z + (3 : ℤ_[2]) ^ s_z * m) - Phi ((compStep2^[b]) z)) -
        (3 : ℤ_[2]) ^ s_z * m) := by
    have h1 := Phi_mod_four_eq_id ((compStep2^[b]) z + (3 : ℤ_[2]) ^ s_z * m)
    have h2 := Phi_mod_four_eq_id ((compStep2^[b]) z)
    have heq :
        (Phi ((compStep2^[b]) z + (3 : ℤ_[2]) ^ s_z * m) - Phi ((compStep2^[b]) z)) -
          (3 : ℤ_[2]) ^ s_z * m =
        (Phi ((compStep2^[b]) z + (3 : ℤ_[2]) ^ s_z * m) - ((compStep2^[b]) z + (3 : ℤ_[2]) ^ s_z * m)) -
          (Phi ((compStep2^[b]) z) - (compStep2^[b]) z) := by ring
    rw [heq]; exact dvd_sub h1 h2
  have h4_comb : (4 : ℤ_[2]) ∣ ((3 : ℤ_[2]) ^ s_y * d + (3 : ℤ_[2]) ^ s_z * m) := by
    have heq : (3 : ℤ_[2]) ^ s_y * d + (3 : ℤ_[2]) ^ s_z * m =
        -(((Phi ((compStep2^[b]) y + (3 : ℤ_[2]) ^ s_y * d) - Phi ((compStep2^[b]) y)) -
            (3 : ℤ_[2]) ^ s_y * d) +
          ((Phi ((compStep2^[b]) z + (3 : ℤ_[2]) ^ s_z * m) - Phi ((compStep2^[b]) z)) -
            (3 : ℤ_[2]) ^ s_z * m)) := by
      linear_combination hcancel
    rw [heq]; exact dvd_neg.mpr (dvd_add h4_lhs h4_rhs)
  have h4_sign : (4 : ℤ_[2]) ∣ ((-1 : ℤ_[2]) ^ s_y * d + (-1 : ℤ_[2]) ^ s_z * m) := by
    have heq : (-1 : ℤ_[2]) ^ s_y * d + (-1 : ℤ_[2]) ^ s_z * m =
        ((3 : ℤ_[2]) ^ s_y * d + (3 : ℤ_[2]) ^ s_z * m) -
          ((3 : ℤ_[2]) ^ s_y - (-1 : ℤ_[2]) ^ s_y) * d -
          ((3 : ℤ_[2]) ^ s_z - (-1 : ℤ_[2]) ^ s_z) * m := by ring
    rw [heq]
    exact dvd_sub (dvd_sub h4_comb
      (dvd_mul_of_dvd_left (three_pow_congr_neg_one_pow_mod_four s_y) d))
      (dvd_mul_of_dvd_left (three_pow_congr_neg_one_pow_mod_four s_z) m)
  have h4_d : (4 : ℤ_[2]) ∣ (d - (-1 : ℤ_[2]) ^ (b - 1) * m) := by
    have hmul := dvd_mul_of_dvd_right h4_sign ((-1 : ℤ_[2]) ^ s_y)
    have hsq : (-1 : ℤ_[2]) ^ s_y * (-1 : ℤ_[2]) ^ s_y = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hpow_b : (-1 : ℤ_[2]) ^ s_y * (-1 : ℤ_[2]) ^ s_z = -((-1 : ℤ_[2]) ^ (b - 1)) := by
      rw [← pow_add, hs_sum]
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
      ring
    have heq : (-1 : ℤ_[2]) ^ s_y * ((-1 : ℤ_[2]) ^ s_y * d + (-1 : ℤ_[2]) ^ s_z * m) =
        d - (-1 : ℤ_[2]) ^ (b - 1) * m := by
      calc
        (-1 : ℤ_[2]) ^ s_y * ((-1 : ℤ_[2]) ^ s_y * d + (-1 : ℤ_[2]) ^ s_z * m)
            = ((-1 : ℤ_[2]) ^ s_y * (-1 : ℤ_[2]) ^ s_y) * d +
              ((-1 : ℤ_[2]) ^ s_y * (-1 : ℤ_[2]) ^ s_z) * m := by ring
        _ = 1 * d + (-((-1 : ℤ_[2]) ^ (b - 1))) * m := by rw [hsq, hpow_b]
        _ = d - (-1 : ℤ_[2]) ^ (b - 1) * m := by ring
    rwa [heq] at hmul
  rcases h4_d with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hgoal : w - y - (-1 : ℤ_[2]) ^ (b - 1) * (2 : ℤ_[2]) ^ b * m =
      (2 : ℤ_[2]) ^ b * (d - (-1 : ℤ_[2]) ^ (b - 1) * m) := by
    rw [hd]; ring
  change w - y - (-1 : ℤ_[2]) ^ (b - 1) * (2 : ℤ_[2]) ^ b * m = (2 : ℤ_[2]) ^ (b + 2) * q
  rw [hgoal, hq, pow_add]
  norm_num; ring

/-! ### Exact Operator-Split Identity `Δ^{2h} = D_h^2 + 2 R_h D_h + R_h^2` -/

private noncomputable def fwdDiff (f : ℤ_[2] → ℤ_[2]) (n : ℕ) (x : ℤ_[2]) : ℤ_[2] :=
  mahlerCoeff (fun y => f (x + y)) n

private noncomputable def stepDiff (h : ℕ) (f : ℤ_[2] → ℤ_[2]) (x : ℤ_[2]) : ℤ_[2] :=
  f (x + (h : ℤ_[2])) - f x

private noncomputable def remDiff (h : ℕ) (f : ℤ_[2] → ℤ_[2]) (x : ℤ_[2]) : ℤ_[2] :=
  ∑ j ∈ Finset.Ico 1 h, (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * (f (x + (j : ℤ_[2])) - f x)

private theorem fwdDiff_add_index (f : ℤ_[2] → ℤ_[2]) (m n : ℕ) (x : ℤ_[2]) :
    fwdDiff f (m + n) x = fwdDiff (fwdDiff f n) m x := by
  induction m generalizing x with
  | zero => simp [fwdDiff, mahlerCoeff_zero]
  | succ m ih =>
    have h1 : fwdDiff f (m + 1 + n) x = fwdDiff f (m + n) (x + 1) - fwdDiff f (m + n) x := by
      unfold fwdDiff
      rw [show m + 1 + n = (m + n) + 1 by omega, mahlerCoeff_succ]
      congr 1
      apply Finset.sum_congr rfl; intro j _; ring_nf
    have h2 : fwdDiff (fwdDiff f n) (m + 1) x =
        fwdDiff (fwdDiff f n) m (x + 1) - fwdDiff (fwdDiff f n) m x := by
      unfold fwdDiff
      rw [mahlerCoeff_succ]
      congr 1
      apply Finset.sum_congr rfl; intro j _; ring_nf
    rw [h1, h2, ih (x + 1), ih x]

private theorem fwdDiff_eq_stepDiff_add_remDiff {h : ℕ} (hh : 1 ≤ h) (f : ℤ_[2] → ℤ_[2]) (x : ℤ_[2]) :
    fwdDiff f h x = stepDiff h f x + remDiff h f x := by
  unfold fwdDiff mahlerCoeff stepDiff remDiff
  have halt : ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) = 0 := by
    have hbin := add_pow (1 : ℤ_[2]) (-1 : ℤ_[2]) h
    rw [add_neg_cancel, zero_pow (by omega : h ≠ 0)] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [one_pow, one_mul]
  have hsub :
      ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * f (x + (j : ℤ_[2])) =
      ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * (f (x + (j : ℤ_[2])) - f x) := by
    have h0 : ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * f x = 0 := by
      rw [← Finset.sum_mul, halt, zero_mul]
    have heq :
        ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * (f (x + (j : ℤ_[2])) - f x) =
        (∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * f (x + (j : ℤ_[2]))) -
          ∑ j ∈ Finset.range (h + 1), (-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) * f x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq, h0, sub_zero]
  rw [hsub, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_mul]
  have hrange : Finset.range h = insert 0 (Finset.Ico 1 h) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, add_zero, sub_self, mul_zero, zero_add, add_comm]

private theorem mahlerCoeff_two_mul_split {h : ℕ} (hh : 1 ≤ h) (f : ℤ_[2] → ℤ_[2]) :
    mahlerCoeff f (2 * h) =
      stepDiff h (stepDiff h f) 0 +
      2 * remDiff h (stepDiff h f) 0 +
      remDiff h (remDiff h f) 0 := by
  have h2h : mahlerCoeff f (2 * h) = fwdDiff (fwdDiff f h) h 0 := by
    have h0 : mahlerCoeff f (2 * h) = fwdDiff f (h + h) 0 := by
      unfold fwdDiff; rw [two_mul]; congr 1; funext y; rw [zero_add]
    rw [h0, fwdDiff_add_index]
  rw [h2h, fwdDiff_eq_stepDiff_add_remDiff hh]
  have hfun : fwdDiff f h = fun x => stepDiff h f x + remDiff h f x :=
    funext (fwdDiff_eq_stepDiff_add_remDiff hh f)
  rw [hfun]
  have hstep_add : stepDiff h (fun x => stepDiff h f x + remDiff h f x) 0 =
      stepDiff h (stepDiff h f) 0 + stepDiff h (remDiff h f) 0 := by
    unfold stepDiff; ring
  have hrem_add : remDiff h (fun x => stepDiff h f x + remDiff h f x) 0 =
      remDiff h (stepDiff h f) 0 + remDiff h (remDiff h f) 0 := by
    unfold remDiff
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcomm : stepDiff h (remDiff h f) 0 = remDiff h (stepDiff h f) 0 := by
    unfold stepDiff remDiff
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (0 : ℤ_[2]) + (h : ℤ_[2]) + (j : ℤ_[2]) = 0 + (j : ℤ_[2]) + (h : ℤ_[2]) := by ring
    rw [h1]; ring
  rw [hstep_add, hrem_add, hcomm]; ring

private theorem two_pow_multiplicity_dvd_nat (n : ℕ) (hn : n ≠ 0) :
    2 ^ (multiplicity 2 n) ∣ n := by
  have hfin : FiniteMultiplicity 2 n :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero hn⟩
  exact pow_multiplicity_dvd 2 n

/-- **THEOREM C (Exact `2`-Power Divisibility of `mahlerCoeff bitFlipInvolution (2 ^ k)`)**:
for ALL `k ≥ 1`, `2^(k + 1) ∣ a_{2^k}(J)` and `¬ 2^(k + 2) ∣ a_{2^k}(J)`! -/
theorem mahlerCoeff_bitFlip_two_pow_exact_dvd {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℤ_[2]) ^ (k + 1) ∣ mahlerCoeff bitFlipInvolution (2 ^ k) ∧
    ¬ (2 : ℤ_[2]) ^ (k + 2) ∣ mahlerCoeff bitFlipInvolution (2 ^ k) := by
  obtain ⟨h0, _, h1, h2, _, h4, h3, _, _⟩ := bitFlipInvolution_small_values
  by_cases hk1 : k = 1
  · subst hk1
    have ha2 : mahlerCoeff bitFlipInvolution 2 = -4 := by
      rw [mahlerCoeff_two, h2, h1, h0]; ring
    simp only [pow_one, ha2]
    refine ⟨⟨-1, by norm_num⟩, ?_⟩
    intro hd
    have hZ := (p_pow_dvd_intCast_iff (p := 2) 3 (-4)).mp (by simpa using hd)
    norm_num at hZ
  · by_cases hk2 : k = 2
    · subst hk2
      have ha4_mul : 9 * mahlerCoeff bitFlipInvolution 4 = -8 := by
        unfold mahlerCoeff
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one]
        have hc42 : Nat.choose 4 2 = 6 := by decide
        rw [hc42]
        simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
        norm_num
        linear_combination 3 * h4 - 4 * h3 + 54 * h2 - 36 * h1 + 9 * h0
      have h9u : IsUnit (9 : ℤ_[2]) := by
        simpa [show (9 : ℤ_[2]) = 3 * 3 by norm_num] using isUnit_three_padic.mul isUnit_three_padic
      have hd3 : (2 : ℤ_[2]) ^ 3 ∣ mahlerCoeff bitFlipInvolution 4 := by
        refine ⟨h9u.unit⁻¹ * (-1 : ℤ_[2]), ?_⟩
        apply mul_left_cancel₀ h9u.ne_zero
        calc
          (9 : ℤ_[2]) * mahlerCoeff bitFlipInvolution 4 = -8 := ha4_mul
          _ = 1 * ((2 : ℤ_[2]) ^ 3 * (-1)) := by norm_num
          _ = ((h9u.unit : ℤ_[2]) * ((h9u.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2])) * ((2 : ℤ_[2]) ^ 3 * (-1)) := by
                rw [show (h9u.unit : ℤ_[2]) * ((h9u.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) = 1 from by
                  exact_mod_cast Units.mul_inv h9u.unit]
          _ = (9 : ℤ_[2]) * ((2 : ℤ_[2]) ^ 3 * (((h9u.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (-1))) := by
                rw [h9u.unit_spec]; ring
      have hnd4 : ¬ (2 : ℤ_[2]) ^ 4 ∣ mahlerCoeff bitFlipInvolution 4 := by
        intro hd
        have hd9 : (2 : ℤ_[2]) ^ 4 ∣ ((-8 : ℤ) : ℤ_[2]) := by
          have := dvd_mul_of_dvd_right hd 9
          rwa [ha4_mul] at this
        have hZ := (p_pow_dvd_intCast_iff (p := 2) 4 (-8)).mp hd9
        norm_num at hZ
      simpa using And.intro hd3 hnd4
    · -- General case `k ≥ 3`: exact operator split `Δ^{2h} = D_h^2 + 2 R_h D_h + R_h^2` (`h = 2^{k-1}`)!
      have hk3 : 3 ≤ k := by omega
      set h : ℕ := 2 ^ (k - 1)
      have hh1 : 1 ≤ h := Nat.one_le_pow (k - 1) 2 (by decide)
      have h2h : 2 ^ k = 2 * h := by dsimp only [h]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [h2h, mahlerCoeff_two_mul_split hh1]
      -- Piece 1: `2^{k + 2} ∣ (D_h^2 J(0) - (-1)^{k - 1} * 2^{k + 1})`.
      have hP1 : (2 : ℤ_[2]) ^ (k + 2) ∣
          (stepDiff h (stepDiff h bitFlipInvolution) 0 - (-1 : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ (k + 1)) := by
        have h1_cong := bitFlip_add_two_pow_mul_congr (b := k) (by omega) 0 1
        have h2_cong := bitFlip_add_two_pow_mul_congr (b := k - 1) (by omega) 0 1
        simp only [zero_add, mul_one] at h1_cong h2_cong
        have h2_mul : (2 : ℤ_[2]) ^ (k + 2) ∣
            2 * (bitFlipInvolution ((2 : ℤ_[2]) ^ (k - 1)) - bitFlipInvolution 0 -
              (-1 : ℤ_[2]) ^ (k - 1 - 1) * (2 : ℤ_[2]) ^ (k - 1)) := by
          rcases h2_cong with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          rw [hq, show k + 2 = (k - 1 + 2) + 1 by omega, pow_succ]; ring
        have hD2_eq : stepDiff h (stepDiff h bitFlipInvolution) 0 =
            (bitFlipInvolution ((2 : ℤ_[2]) ^ k) - bitFlipInvolution 0) -
              2 * (bitFlipInvolution ((2 : ℤ_[2]) ^ (k - 1)) - bitFlipInvolution 0) := by
          unfold stepDiff
          have hh_cast : (h : ℤ_[2]) = (2 : ℤ_[2]) ^ (k - 1) := by dsimp only [h]; push_cast; rfl
          have h2h_cast : (0 : ℤ_[2]) + (h : ℤ_[2]) + (h : ℤ_[2]) = (2 : ℤ_[2]) ^ k := by
            rw [zero_add, hh_cast, show (2 : ℤ_[2]) ^ k = (2 : ℤ_[2]) ^ (k - 1) * 2 by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
            ring
          rw [h2h_cast, zero_add, hh_cast]; ring
        have hsign : (-1 : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ k -
            2 * ((-1 : ℤ_[2]) ^ (k - 1 - 1) * (2 : ℤ_[2]) ^ (k - 1)) =
            (-1 : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ (k + 1) := by
          have hs1 : (-1 : ℤ_[2]) ^ (k - 1) = -((-1 : ℤ_[2]) ^ (k - 1 - 1)) := by
            conv_lhs => rw [show k - 1 = (k - 1 - 1) + 1 by omega, pow_succ]
            ring
          have hp2 : (2 : ℤ_[2]) * (2 : ℤ_[2]) ^ (k - 1) = (2 : ℤ_[2]) ^ k := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          rw [pow_succ, hs1, ← hp2]
          ring
        have hcomb : stepDiff h (stepDiff h bitFlipInvolution) 0 -
            (-1 : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ (k + 1) =
            (bitFlipInvolution ((2 : ℤ_[2]) ^ k) - bitFlipInvolution 0 -
              (-1 : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ k) -
            2 * (bitFlipInvolution ((2 : ℤ_[2]) ^ (k - 1)) - bitFlipInvolution 0 -
              (-1 : ℤ_[2]) ^ (k - 1 - 1) * (2 : ℤ_[2]) ^ (k - 1)) := by
          rw [hD2_eq, ← hsign]; ring
        rw [hcomb]
        exact dvd_sub h1_cong h2_mul
      -- Piece 2: `2^{k + 2} ∣ 2 * R_h (D_h J)(0)`.
      have hP2 : (2 : ℤ_[2]) ^ (k + 2) ∣ (2 * remDiff h (stepDiff h bitFlipInvolution) 0) := by
        have hterm : ∀ j ∈ Finset.Ico 1 h,
            (2 : ℤ_[2]) ^ (k + 1) ∣
              ((-1 : ℤ_[2]) ^ (h - j) * (Nat.choose h j : ℤ_[2]) *
                (stepDiff h bitFlipInvolution (0 + (j : ℤ_[2])) - stepDiff h bitFlipInvolution 0)) := by
          intro j hj
          have hj_pos : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hj_lt : j < 2 ^ (k - 1) := (Finset.mem_Ico.mp hj).2
          have hcj : (2 : ℤ_[2]) ^ (k - 1 + 2) ∣
              (stepDiff h bitFlipInvolution (0 + (j : ℤ_[2])) - stepDiff h bitFlipInvolution 0) := by
            have h1 := bitFlip_add_two_pow_mul_congr (b := k - 1) (by omega) (j : ℤ_[2]) 1
            have h2 := bitFlip_add_two_pow_mul_congr (b := k - 1) (by omega) 0 1
            simp only [mul_one] at h1 h2
            have heq : stepDiff h bitFlipInvolution (0 + (j : ℤ_[2])) - stepDiff h bitFlipInvolution 0 =
                (bitFlipInvolution ((j : ℤ_[2]) + (2 : ℤ_[2]) ^ (k - 1)) - bitFlipInvolution (j : ℤ_[2]) -
                  (-1 : ℤ_[2]) ^ (k - 1 - 1) * (2 : ℤ_[2]) ^ (k - 1)) -
                (bitFlipInvolution (0 + (2 : ℤ_[2]) ^ (k - 1)) - bitFlipInvolution 0 -
                  (-1 : ℤ_[2]) ^ (k - 1 - 1) * (2 : ℤ_[2]) ^ (k - 1)) := by
              unfold stepDiff
              have hh_cast : (h : ℤ_[2]) = (2 : ℤ_[2]) ^ (k - 1) := by dsimp only [h]; push_cast; rfl
              rw [zero_add, hh_cast]; ring
            rw [heq]; exact dvd_sub h1 h2
          rw [show k - 1 + 2 = k + 1 by omega] at hcj
          exact dvd_mul_of_dvd_right hcj _
        have hsum := Finset.dvd_sum hterm
        rcases hsum with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        unfold remDiff; rw [hq, pow_succ]; ring
      -- Piece 3: `2^{k + 2} ∣ R_h^2 J(0)`!
      have hP3 : (2 : ℤ_[2]) ^ (k + 2) ∣ remDiff h (remDiff h bitFlipInvolution) 0 := by
        have hexpand : remDiff h (remDiff h bitFlipInvolution) 0 =
            ∑ i ∈ Finset.Ico 1 h, ∑ j ∈ Finset.Ico 1 h,
              (-1 : ℤ_[2]) ^ (h - i) * (-1 : ℤ_[2]) ^ (h - j) *
                (Nat.choose h i : ℤ_[2]) * (Nat.choose h j : ℤ_[2]) *
                (bitFlipInvolution ((i + j : ℕ) : ℤ_[2]) - bitFlipInvolution (i : ℤ_[2]) -
                  bitFlipInvolution (j : ℤ_[2]) + bitFlipInvolution 0) := by
          unfold remDiff
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast
          have h0i : (0 : ℤ_[2]) + (i : ℤ_[2]) = (i : ℤ_[2]) := zero_add _
          have h0j : (0 : ℤ_[2]) + (j : ℤ_[2]) = (j : ℤ_[2]) := zero_add _
          rw [h0i, h0j]; ring
        rw [hexpand]
        refine Finset.dvd_sum fun i hi => Finset.dvd_sum fun j hj => ?_
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hih : i < 2 ^ (k - 1) := (Finset.mem_Ico.mp hi).2
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hjh : j < 2 ^ (k - 1) := (Finset.mem_Ico.mp hj).2
        set a := multiplicity 2 i
        set b := multiplicity 2 j
        have ha_dvd : 2 ^ a ∣ i := two_pow_multiplicity_dvd_nat i (by omega)
        have hb_dvd : 2 ^ b ∣ j := two_pow_multiplicity_dvd_nat j (by omega)
        have ha_le : a ≤ k - 2 := by
          have hle : 2 ^ a ≤ i := Nat.le_of_dvd (by omega) ha_dvd
          have hlt : 2 ^ a < 2 ^ (k - 1) := lt_of_le_of_lt hle hih
          have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
          omega
        have hb_le : b ≤ k - 2 := by
          have hle : 2 ^ b ≤ j := Nat.le_of_dvd (by omega) hb_dvd
          have hlt : 2 ^ b < 2 ^ (k - 1) := lt_of_le_of_lt hle hjh
          have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
          omega
        have hci_dvd : (2 : ℤ_[2]) ^ (k - 1 - a) ∣ (Nat.choose h i : ℤ_[2]) := by
          rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by rfl, p_pow_dvd_natCast_iff]
          have hm := multiplicity_two_choose_two_pow (m := k - 1) (j := i) (by omega) hi1 hih
          rw [← hm]
          exact two_pow_multiplicity_dvd_nat _ (Nat.choose_pos (by omega)).ne'
        have hcj_dvd : (2 : ℤ_[2]) ^ (k - 1 - b) ∣ (Nat.choose h j : ℤ_[2]) := by
          rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by rfl, p_pow_dvd_natCast_iff]
          have hm := multiplicity_two_choose_two_pow (m := k - 1) (j := j) (by omega) hj1 hjh
          rw [← hm]
          exact two_pow_multiplicity_dvd_nat _ (Nat.choose_pos (by omega)).ne'
        -- Helper: `2^{e + 2} ∣ (J(u + v) - J(u) - J(v) + J(0))` whenever `1 ≤ e` and `2^e ∣ v`!
        have hdiff_of_dvd : ∀ {e u v : ℕ}, 1 ≤ e → 2 ^ e ∣ v →
            (2 : ℤ_[2]) ^ (e + 2) ∣
              (bitFlipInvolution ((u + v : ℕ) : ℤ_[2]) - bitFlipInvolution (u : ℤ_[2]) -
                bitFlipInvolution (v : ℤ_[2]) + bitFlipInvolution 0) := by
          intro e u v he hdv
          rcases hdv with ⟨m, rfl⟩
          have h1 := bitFlip_add_two_pow_mul_congr he (u : ℤ_[2]) (m : ℤ_[2])
          have h2 := bitFlip_add_two_pow_mul_congr he 0 (m : ℤ_[2])
          have heq :
              bitFlipInvolution ((u + 2 ^ e * m : ℕ) : ℤ_[2]) - bitFlipInvolution (u : ℤ_[2]) -
                bitFlipInvolution ((2 ^ e * m : ℕ) : ℤ_[2]) + bitFlipInvolution 0 =
              (bitFlipInvolution ((u : ℤ_[2]) + (2 : ℤ_[2]) ^ e * (m : ℤ_[2])) -
                  bitFlipInvolution (u : ℤ_[2]) - (-1 : ℤ_[2]) ^ (e - 1) * (2 : ℤ_[2]) ^ e * (m : ℤ_[2])) -
              (bitFlipInvolution (0 + (2 : ℤ_[2]) ^ e * (m : ℤ_[2])) -
                  bitFlipInvolution 0 - (-1 : ℤ_[2]) ^ (e - 1) * (2 : ℤ_[2]) ^ e * (m : ℤ_[2])) := by
            push_cast; rw [zero_add]; ring
          rw [heq]; exact dvd_sub h1 h2
        by_cases hb1 : 1 ≤ b
        · have hd3 := hdiff_of_dvd hb1 hb_dvd (u := i)
          have hprod := mul_dvd_mul (mul_dvd_mul hci_dvd hcj_dvd) hd3
          rw [← pow_add, ← pow_add] at hprod
          have hexp : k + 2 ≤ (k - 1 - a) + (k - 1 - b) + (b + 2) := by omega
          have hpow := dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hexp) hprod
          have hrearr :
              (-1 : ℤ_[2]) ^ (h - i) * (-1 : ℤ_[2]) ^ (h - j) *
                (Nat.choose h i : ℤ_[2]) * (Nat.choose h j : ℤ_[2]) *
                (bitFlipInvolution ((i + j : ℕ) : ℤ_[2]) - bitFlipInvolution (i : ℤ_[2]) -
                  bitFlipInvolution (j : ℤ_[2]) + bitFlipInvolution 0) =
              ((-1 : ℤ_[2]) ^ (h - i) * (-1 : ℤ_[2]) ^ (h - j)) *
                ((Nat.choose h i : ℤ_[2]) * (Nat.choose h j : ℤ_[2]) *
                  (bitFlipInvolution ((i + j : ℕ) : ℤ_[2]) - bitFlipInvolution (i : ℤ_[2]) -
                    bitFlipInvolution (j : ℤ_[2]) + bitFlipInvolution 0)) := by ring
          rw [hrearr]; exact dvd_mul_of_dvd_right hpow _
        · by_cases ha1 : 1 ≤ a
          · have hd3 := hdiff_of_dvd ha1 ha_dvd (u := j)
            rw [add_comm j i] at hd3
            have hsym :
                bitFlipInvolution ((i + j : ℕ) : ℤ_[2]) - bitFlipInvolution (i : ℤ_[2]) -
                  bitFlipInvolution (j : ℤ_[2]) + bitFlipInvolution 0 =
                bitFlipInvolution ((i + j : ℕ) : ℤ_[2]) - bitFlipInvolution (j : ℤ_[2]) -
                  bitFlipInvolution (i : ℤ_[2]) + bitFlipInvolution 0 := by ring
            rw [hsym]
            have hprod := mul_dvd_mul (mul_dvd_mul hci_dvd hcj_dvd) hd3
            rw [← pow_add, ← pow_add] at hprod
            have hexp : k + 2 ≤ (k - 1 - a) + (k - 1 - b) + (a + 2) := by omega
            have hpow := dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hexp) hprod
            have hrearr :
                (-1 : ℤ_[2]) ^ (h - i) * (-1 : ℤ_[2]) ^ (h - j) *
                  (Nat.choose h i : ℤ_[2]) * (Nat.choose h j : ℤ_[2]) *
                  (bitFlipInvolution ((i + j : ℕ) : ℤ_[2]) - bitFlipInvolution (j : ℤ_[2]) -
                    bitFlipInvolution (i : ℤ_[2]) + bitFlipInvolution 0) =
                ((-1 : ℤ_[2]) ^ (h - i) * (-1 : ℤ_[2]) ^ (h - j)) *
                  ((Nat.choose h i : ℤ_[2]) * (Nat.choose h j : ℤ_[2]) *
                    (bitFlipInvolution ((i + j : ℕ) : ℤ_[2]) - bitFlipInvolution (j : ℤ_[2]) -
                      bitFlipInvolution (i : ℤ_[2]) + bitFlipInvolution 0)) := by ring
            rw [hrearr]; exact dvd_mul_of_dvd_right hpow _
          · -- Both `a = 0` and `b = 0`: `2 ∣ (J(i + j) - J(i) - J(j) + J(0))` and `2*(k - 1) + 1 = 2k - 1 ≥ k + 2`!
            have ha0 : a = 0 := by omega
            have hb0 : b = 0 := by omega
            have hd2 : (2 : ℤ_[2]) ^ 1 ∣
                (bitFlipInvolution ((i + j : ℕ) : ℤ_[2]) - bitFlipInvolution (i : ℤ_[2]) -
                  bitFlipInvolution (j : ℤ_[2]) + bitFlipInvolution 0) := by
              rw [pow_one]
              have c1 := two_dvd_bitFlipInvolution_add_sub_one ((i + j : ℕ) : ℤ_[2])
              have c2 := two_dvd_bitFlipInvolution_add_sub_one (i : ℤ_[2])
              have c3 := two_dvd_bitFlipInvolution_add_sub_one (j : ℤ_[2])
              have c4 := two_dvd_bitFlipInvolution_add_sub_one 0
              have heq :
                  bitFlipInvolution ((i + j : ℕ) : ℤ_[2]) - bitFlipInvolution (i : ℤ_[2]) -
                    bitFlipInvolution (j : ℤ_[2]) + bitFlipInvolution 0 =
                  (bitFlipInvolution ((i + j : ℕ) : ℤ_[2]) + ((i + j : ℕ) : ℤ_[2]) - 1) -
                    (bitFlipInvolution (i : ℤ_[2]) + (i : ℤ_[2]) - 1) -
                    (bitFlipInvolution (j : ℤ_[2]) + (j : ℤ_[2]) - 1) +
                    (bitFlipInvolution 0 + 0 - 1) := by push_cast; ring
              rw [heq]; exact dvd_add (dvd_sub (dvd_sub c1 c2) c3) c4
            have hprod := mul_dvd_mul (mul_dvd_mul hci_dvd hcj_dvd) hd2
            rw [← pow_add, ← pow_add, ha0, hb0] at hprod
            have hexp : k + 2 ≤ (k - 1 - 0) + (k - 1 - 0) + 1 := by omega
            have hpow := dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hexp) hprod
            have hrearr :
                (-1 : ℤ_[2]) ^ (h - i) * (-1 : ℤ_[2]) ^ (h - j) *
                  (Nat.choose h i : ℤ_[2]) * (Nat.choose h j : ℤ_[2]) *
                  (bitFlipInvolution ((i + j : ℕ) : ℤ_[2]) - bitFlipInvolution (i : ℤ_[2]) -
                    bitFlipInvolution (j : ℤ_[2]) + bitFlipInvolution 0) =
                ((-1 : ℤ_[2]) ^ (h - i) * (-1 : ℤ_[2]) ^ (h - j)) *
                  ((Nat.choose h i : ℤ_[2]) * (Nat.choose h j : ℤ_[2]) *
                    (bitFlipInvolution ((i + j : ℕ) : ℤ_[2]) - bitFlipInvolution (i : ℤ_[2]) -
                      bitFlipInvolution (j : ℤ_[2]) + bitFlipInvolution 0)) := by ring
            rw [hrearr]; exact dvd_mul_of_dvd_right hpow _
      -- Combine Pieces 1, 2, 3!
      have htot_congr : (2 : ℤ_[2]) ^ (k + 2) ∣
          ((stepDiff h (stepDiff h bitFlipInvolution) 0 +
            2 * remDiff h (stepDiff h bitFlipInvolution) 0 +
            remDiff h (remDiff h bitFlipInvolution) 0) -
            (-1 : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ (k + 1)) := by
        have heq :
            (stepDiff h (stepDiff h bitFlipInvolution) 0 +
              2 * remDiff h (stepDiff h bitFlipInvolution) 0 +
              remDiff h (remDiff h bitFlipInvolution) 0) -
              (-1 : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ (k + 1) =
            (stepDiff h (stepDiff h bitFlipInvolution) 0 -
              (-1 : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ (k + 1)) +
              2 * remDiff h (stepDiff h bitFlipInvolution) 0 +
              remDiff h (remDiff h bitFlipInvolution) 0 := by ring
        rw [heq]; exact dvd_add (dvd_add hP1 hP2) hP3
      constructor
      · have hmain : (2 : ℤ_[2]) ^ (k + 1) ∣ ((-1 : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ (k + 1)) :=
          dvd_mul_left _ _
        have hrem : (2 : ℤ_[2]) ^ (k + 1) ∣
            ((stepDiff h (stepDiff h bitFlipInvolution) 0 +
              2 * remDiff h (stepDiff h bitFlipInvolution) 0 +
              remDiff h (remDiff h bitFlipInvolution) 0) -
              (-1 : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ (k + 1)) :=
          dvd_trans (pow_dvd_pow 2 (by omega)) htot_congr
        simpa using dvd_add hrem hmain
      · intro hd
        have hbad : (2 : ℤ_[2]) ^ (k + 2) ∣ ((-1 : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ (k + 1)) := by
          have := dvd_sub hd htot_congr
          simpa using this
        rcases hbad with ⟨q, hq⟩
        have h1 : (2 : ℤ_[2]) ∣ ((-1 : ℤ_[2]) ^ (k - 1)) := by
          refine ⟨q, mul_left_cancel₀ (pow_ne_zero (k + 1) two_ne_zero_padic) ?_⟩
          calc
            (2 : ℤ_[2]) ^ (k + 1) * (-1 : ℤ_[2]) ^ (k - 1)
                = (-1 : ℤ_[2]) ^ (k - 1) * (2 : ℤ_[2]) ^ (k + 1) := by ring
            _ = (2 : ℤ_[2]) ^ (k + 2) * q := hq
            _ = (2 : ℤ_[2]) ^ (k + 1) * (2 * q) := by rw [pow_succ]; ring
        have hunit : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
          have := dvd_mul_of_dvd_left h1 ((-1 : ℤ_[2]) ^ (k - 1))
          have hsq : (-1 : ℤ_[2]) ^ (k - 1) * (-1 : ℤ_[2]) ^ (k - 1) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          rwa [hsq] at this
        exact not_two_dvd_one_bf hunit

/-- **THEOREM C (Exact All-`k` Mahler Norm Law for `J`)**:
for ALL `k ≥ 1`:
1. `‖mahlerCoeff bitFlipInvolution (2 ^ k)‖ = (1 / 2) ^ (k + 1)`,
2. `‖(mahlerCoeff bitFlipInvolution (2 ^ k) : ℚ_[2])‖ = (1 / 2) ^ (k + 1)`,
3. `2 ^ k * ‖mahlerCoeff bitFlipInvolution (2 ^ k)‖ = 1 / 2`! -/
theorem mahlerCoeff_bitFlip_two_pow_exact_norm {k : ℕ} (hk : 1 ≤ k) :
    ‖mahlerCoeff bitFlipInvolution (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1) ∧
    ‖(mahlerCoeff bitFlipInvolution (2 ^ k) : ℚ_[2])‖ = (1 / 2 : ℝ) ^ (k + 1) ∧
    ((2 ^ k : ℕ) : ℝ) * ‖mahlerCoeff bitFlipInvolution (2 ^ k)‖ = 1 / 2 := by
  obtain ⟨hd, hnd⟩ := mahlerCoeff_bitFlip_two_pow_exact_dvd hk
  have hn : ‖mahlerCoeff bitFlipInvolution (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1) := by
    simpa using norm_eq_p_inv_pow_of_exact_dvd (p := 2) hd hnd
  have hnQ : ‖(mahlerCoeff bitFlipInvolution (2 ^ k) : ℚ_[2])‖ = (1 / 2 : ℝ) ^ (k + 1) := by
    rw [← PadicInt.norm_def, hn]
  have hprod : ((2 ^ k : ℕ) : ℝ) * ‖mahlerCoeff bitFlipInvolution (2 ^ k)‖ = 1 / 2 := by
    rw [hn, Nat.cast_pow, Nat.cast_ofNat, pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  exact ⟨hn, hnQ, hprod⟩

/-- **Mahler Non-`C^1(ℤ_2)` Rigidity of `J`**:
`n * ‖a_n(J)‖_2` does NOT converge to `0` as `n → ∞` (its `n = 2^k` subsequence is identically `1 / 2`),
refuting continuous differentiability `C^1(ℤ_2)` via Mahler's theorem! -/
theorem bitFlip_mahler_not_C1 :
    ¬ Filter.Tendsto (fun n : ℕ => (n : ℝ) * ‖mahlerCoeff bitFlipInvolution n‖)
      Filter.atTop (nhds 0) := by
  intro htend
  have hlt : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) * ‖mahlerCoeff bitFlipInvolution n‖ < 1 / 4 :=
    htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  rcases Filter.eventually_atTop.mp hlt with ⟨N, hN⟩
  set k := max 1 N
  have hk1 : 1 ≤ k := le_max_left 1 N
  have hN_le : N ≤ 2 ^ k := by
    calc N ≤ k := le_max_right 1 N
      _ ≤ 2 ^ k := le_of_lt (Nat.lt_two_pow_self)
  have h1 := hN (2 ^ k) hN_le
  have h2 := (mahlerCoeff_bitFlip_two_pow_exact_norm hk1).2.2
  linarith

end Part4SignDualityAndMahlerRigidity

/-!
## Part 5: Master Capstone — Commuting `2`-Adic Bit-Flip Involution & Localization Reformulation
-/

section Part5MasterCapstone

/-- **Master Capstone Theorem (`two_adic_bit_flip_involution_and_localization_master`)**:
unites all four pillars of this module into a single unconditional theorem:
1. **Commuting Isometric Involution**: `J(J z) = z`, `J(compStep2 z) = compStep2 (J z)`,
   `‖J x - J y‖ = ‖x - y‖`, `∀ z, J z ≠ z`, and exact small values `J 0 = -1, J 1 = 2, 3 * J 4 = 1`.
2. **THEOREM A (`{m ∈ ℤ : J(m) ∈ ℤ} = {-1, 0, 1, 2}`)**: 100% unconditional classification via
   the `7 / 8` opposite-parity product descent.
3. **THEOREM B (Brand-New Unconditional `2`-Adic Localization Reformulation of `CollatzConjecture`)**:
   `∀ n > 0, ReachesOne n ↔ InZInv3 (J n)`, `CollatzConjecture ↔ ∀ n > 0, InZInv3 (J n)`,
   exact reflected `3x - 1` separation (`B(1)` in `ℤ[1/3]` vs `J(-5) = 4/5 ∉ ℤ[1/3]` and
   `J(-17) = 5296/1967 ∉ ℤ[1/3]`), and `5x + 1` contrast (`J_{a,1}(0) ∈ ℤ ↔ a = 3`).
4. **Periodic-Orbit Zero-`(-,-)` Sign Duality & THEOREM C (All-`k` Mahler Non-`C^1` Rigidity)**:
   zero `(-,-)` periodic pairs for ALL `p ≥ 1`, exact `‖a_{2^k}(J)‖ = (1 / 2) ^ (k + 1)` and
   `2^k * ‖a_{2^k}(J)‖ = 1 / 2` for ALL `k ≥ 1`, refuting `C^1(ℤ_2)`. -/
theorem two_adic_bit_flip_involution_and_localization_master :
    ((∀ z : ℤ_[2], bitFlipInvolution (bitFlipInvolution z) = z) ∧
      (∀ z : ℤ_[2], bitFlipInvolution (compStep2 z) = compStep2 (bitFlipInvolution z)) ∧
      (∀ x y : ℤ_[2], ‖bitFlipInvolution x - bitFlipInvolution y‖ = ‖x - y‖) ∧
      (∀ z : ℤ_[2], bitFlipInvolution z ≠ z)) ∧
    (∀ m : ℤ, (∃ k : ℤ, bitFlipInvolution (m : ℤ_[2]) = (k : ℤ_[2])) ↔
      m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2) ∧
    ((∀ n : ℕ, 0 < n → (ReachesOne n ↔ InZInv3 (bitFlipInvolution (n : ℤ_[2])))) ∧
      (CollatzConjecture ↔ ∀ n : ℕ, 0 < n → InZInv3 (bitFlipInvolution (n : ℤ_[2]))) ∧
      (∀ n : ℕ, 1 ≤ n → ((∃ k, negCompIter k n = 1) ↔ InZInv3 (negBitFlip (n : ℤ_[2])))) ∧
      (¬ InZInv3 (bitFlipInvolution (-5)) ∧ ¬ InZInv3 (bitFlipInvolution (-17)))) ∧
    ((∀ {p : ℕ}, 1 ≤ p → ∀ w : Fin p → Bool,
        ¬ (bsRat w < 0 ∧ bsRat (fun i => !(w i)) < 0)) ∧
      (∀ {k : ℕ}, 1 ≤ k → ‖mahlerCoeff bitFlipInvolution (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1)) ∧
      ¬ Filter.Tendsto (fun n : ℕ => (n : ℝ) * ‖mahlerCoeff bitFlipInvolution n‖)
        Filter.atTop (nhds 0)) :=
  ⟨⟨bitFlipInvolution_involutive, bitFlipInvolution_compStep2,
      norm_bitFlipInvolution_sub, bitFlipInvolution_ne_self⟩,
    bitFlip_int_iff,
    ⟨fun _ hn => reachesOne_iff_bitFlip_in_ZInv3 hn,
      collatzConjecture_iff_forall_bitFlip_in_ZInv3,
      fun _ hn => negCompIter_reaches_one_iff_negBitFlip_in_ZInv3 hn,
      ⟨bitFlip_neg_five_and_seventeen_not_in_ZInv3.1.2.1,
        bitFlip_neg_five_and_seventeen_not_in_ZInv3.2.2.1⟩⟩,
    ⟨fun hp w => (bitFlip_bsRat_zero_neg_neg hp w).1,
      fun hk => (mahlerCoeff_bitFlip_two_pow_exact_norm hk).1,
      bitFlip_mahler_not_C1⟩⟩

end Part5MasterCapstone

end TwoAdicBitFlipInvolutionAndLocalization

end
