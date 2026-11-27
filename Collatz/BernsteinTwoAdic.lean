module

public import Collatz.TwoAdic
public import Collatz.TaoDivergence
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernstein (1994) & Bernstein–Lagarias (1996): Deep 2-Adic Conjugacy, Rational Cycles, Nowhere-Differentiability & Local Permutations

Extending `Collatz/TwoAdic.lean`, this module establishes four unconditional pillars of the
2-adic dynamics of the compressed Collatz map on `ℤ_[2]` (`PadicInt 2`) using strictly standard
Lean foundations `{propext, Classical.choice, Quot.sound}`:

1. **Bernstein (1994) Exact Non-Archimedean Inverse Formula (§1)**:
   - Exact mod-`2^L` truncation `bernstein_psi_mod_two_pow` (`2^L ∣ (Psi y - bernsteinPartialSum y L)`)
     and universal `Filter.Tendsto` convergence `tendsto_bernsteinPartialSum` for EVERY `y : ℤ_[2]`.
   - Exact closed-form equality `bernstein_psi_finite_exact` for finite `1`-bit words `y ∈ ℕ`
     and exact infinite-series `Filter.Tendsto` `bernstein_psi_infinite_tendsto` (`-∑ 2^{d_k} / 3^{k+1}`).
2. **Exact Rational `ℤ_{(2)}`-Cycle Bijection & Lagarias–Bernstein Periodicity Equivalences (§2)**:
   - `2`-local rationals `IsTwoLocal q := q.den % 2 = 1`, injective ring-compatible map
     `ratToPadicInt : ℚ → ℤ_[2]`, and rational maps `compStepQ`, `shiftQ`.
   - Unconditional equivalence `shift2_eventuallyPeriodic_iff_isTwoLocal`: `y : ℤ_[2]` is eventually
     periodic under `shift2` iff `y` is a `2`-local rational.
   - Exact bijection `rational_cycle_bijection` between periodic binary words `w^∞` (`y_w = -N_w / (2^L - 1)`)
     and rational `compStepQ`-cycles `q_w = c_w / (2^L - 3^k)`.
   - Unconditional inclusion `Psi_maps_twoLocal_to_twoLocal` (`Psi(ℤ_{(2)} ∩ ℚ) ⊆ ℤ_{(2)} ∩ ℚ`)
     and exact equivalences for Lagarias–Bernstein Rational Periodicity, `IsBoundedOrbit` on `ℕ_{>0}`,
     and `NoNontrivialCycles`.
3. **Quantitative `2`-Adic Nowhere-Differentiability of Both `Phi` and `Psi` (§3)**:
   - Exact scale-`n` difference-quotient formula `Phi_add_two_pow_mul`, `Phi_mod_four_eq_id`,
     `Phi_mod_eight_formula` (`Phi_3 = swap 1 5`), odd jump norm `2^{-(n+2)}`, and even jump norm `2^{-(n+2)}`.
   - Quantitative nowhere-differentiability `Phi_nowhere_differentiable_quant` and
     `Psi_nowhere_differentiable_quant`: at EVERY point, EVERY candidate derivative `L : ℤ_[2]`,
     and EVERY scale `n`, there exists `0 < ‖h‖ ≤ 2^{-n}` with `(1 / 4) * ‖h‖ ≤ ‖f (x + h) - f x - L * h‖`.
4. **Local Permutation Structure of `PhiPerm n : Equiv.Perm (ZMod (2 ^ n))` (§4)**:
   - Exact reduction equivariance `PhiPerm_castHom_comm` and translation lift law
     `PhiPerm_add_half` (`PhiPerm (n + 1) (r + 2^n) = PhiPerm (n + 1) r + 2^n`).
   - Sylow-`2` power-of-`2` order: `PhiPerm_pow_two_eq_one` (`(PhiPerm n)^(2^(n-2)) = 1`) and
     `orderOf_PhiPerm_eq_two_pow`.
   - **Bernstein–Lagarias (1996) Odd Permutation Theorem** (`sign_PhiPerm_eq_neg_one`):
     `Equiv.Perm.sign (PhiPerm n) = -1` for EVERY `n ≥ 3` (via wreath-product `α * β` factorization
     and exact quotient sum `∑_{j < M} (3 j + 2) / M = M + 1`).
   - Exact `2`-homogeneity `Phi_two_mul`, infinite explicit fixed-point family `{0} ∪ {-2^k} ∪ {2^k / 3}`,
     infinite explicit `2`-cycle family `{(2^k, -2^k / 3)}`, even fixed-point count
     `even_card_fixedPoints_PhiPerm` with linear lower bound `2 * n - 1 ≤ #Fix(PhiPerm n)`,
     and the finite-order barrier `bounded_orbits_of_Phi_finite_order`.
-/

@[expose] public section

open scoped Classical

private instance fact_prime_two_bta : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance neZero_two_pow_bta (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos n)⟩

/-!
## 1. Exact Bernstein (1994) Non-Archimedean Inverse Formula
-/

/-- The inverse of `3` in the 2-adic integers `ℤ_[2]`. -/
noncomputable def inv3Padic : ℤ_[2] :=
  ((isUnit_three_padic.unit)⁻¹ : ℤ_[2]ˣ)

/-- The `j`-th binary digit (`0` or `1`) of a 2-adic integer `y : ℤ_[2]`. -/
noncomputable def bit2 (y : ℤ_[2]) (j : ℕ) : ℕ :=
  (y.appr (j + 1) / 2 ^ j) % 2

/-- Number of `1`-bits of `y : ℤ_[2]` strictly below position `L`. -/
noncomputable def oddCount2 (y : ℤ_[2]) (L : ℕ) : ℕ :=
  ∑ j ∈ Finset.range L, bit2 y j

/-- Finite length-`L` Bernstein partial sum `-∑_{j < L, bit2 y j = 1} 2^j / 3^{count(j) + 1}` in `ℤ_[2]`. -/
noncomputable def bernsteinPartialSum (y : ℤ_[2]) (L : ℕ) : ℤ_[2] :=
  -(∑ j ∈ Finset.range L,
      if bit2 y j = 1 then (2 : ℤ_[2]) ^ j * inv3Padic ^ (oddCount2 y j + 1) else 0)

/-- Finite `N`-term Bernstein partial sum along a sequence of `1`-bit positions `d : ℕ → ℕ`. -/
noncomputable def bernsteinSeqSum (d : ℕ → ℕ) (N : ℕ) : ℤ_[2] :=
  -(∑ k ∈ Finset.range N, (2 : ℤ_[2]) ^ (d k) * inv3Padic ^ (k + 1))

section BernsteinInverse

theorem three_mul_inv3Padic : (3 : ℤ_[2]) * inv3Padic = 1 := by
  unfold inv3Padic
  simp

theorem inv3Padic_mul_three : inv3Padic * (3 : ℤ_[2]) = 1 := by
  rw [mul_comm, three_mul_inv3Padic]

theorem norm_three_padic : ‖(3 : ℤ_[2])‖ = 1 :=
  (PadicInt.isUnit_iff (p := 2)).mp isUnit_three_padic

theorem norm_inv3Padic : ‖inv3Padic‖ = 1 := by
  have h1 : ‖(3 : ℤ_[2]) * inv3Padic‖ = 1 := by rw [three_mul_inv3Padic, norm_one]
  rw [norm_mul, norm_three_padic, one_mul] at h1
  exact h1

theorem bit2_le_one (y : ℤ_[2]) (j : ℕ) : bit2 y j ≤ 1 := by
  unfold bit2; omega

theorem bit2_eq_zero_or_one (y : ℤ_[2]) (j : ℕ) : bit2 y j = 0 ∨ bit2 y j = 1 := by
  have := bit2_le_one y j; omega

/-- Consistency of binary digit extraction across approximations `y.appr k` for any `j < k`. -/
theorem bit2_eq_appr_div {y : ℤ_[2]} {j k : ℕ} (hjk : j < k) :
    bit2 y j = (y.appr k / 2 ^ j) % 2 := by
  unfold bit2
  have hdvd : 2 ^ (j + 1) ∣ y.appr k - y.appr (j + 1) :=
    PadicInt.dvd_appr_sub_appr y (j + 1) k (by omega)
  have hmono : y.appr (j + 1) ≤ y.appr k := PadicInt.appr_mono y (by omega)
  rcases hdvd with ⟨q, hq⟩
  have hsum : y.appr k = y.appr (j + 1) + 2 ^ j * (2 * q) := by
    calc
      y.appr k = y.appr (j + 1) + 2 ^ (j + 1) * q := by omega
      _ = y.appr (j + 1) + 2 ^ j * (2 * q) := by ring
  rw [hsum, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
  omega

/-- Exact binary expansion of `y.appr k` from `bit2 y j`. -/
theorem appr_eq_sum_bit2 (y : ℤ_[2]) (k : ℕ) :
    y.appr k = ∑ j ∈ Finset.range k, bit2 y j * 2 ^ j := by
  have hpack := packBits_unpack k (y.appr k) (PadicInt.appr_lt y k)
  unfold packBits at hpack
  rw [Fin.sum_univ_eq_sum_range (fun j => (if decide ((y.appr k / 2 ^ j) % 2 = 1) = true then 1 else 0) * 2 ^ j)] at hpack
  rw [← hpack]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j < k := Finset.mem_range.mp hj
  rw [bit2_eq_appr_div hjk]
  have hlt : (y.appr k / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h1 : (y.appr k / 2 ^ j) % 2 = 1
  · simp [h1]
  · have h0 : (y.appr k / 2 ^ j) % 2 = 0 := by omega
    simp [h0]

/-- The `j`-th binary digit of `Phi x` equals `collatzBit2 x j`. -/
theorem bit2_Phi_eq_collatzBit2 (x : ℤ_[2]) (j : ℕ) :
    bit2 (Phi x) j = collatzBit2 x j := by
  have hmod : PadicInt.toZModPow (j + 1) (Phi x) = (phiNat x (j + 1) : ZMod (2 ^ (j + 1))) :=
    toZModPow_Phi x (j + 1)
  rw [toZModPow_appr] at hmod
  have hm := (ZMod.natCast_eq_natCast_iff' ((Phi x).appr (j + 1)) (phiNat x (j + 1)) (2 ^ (j + 1))).mp hmod
  rw [Nat.mod_eq_of_lt (PadicInt.appr_lt (Phi x) (j + 1)),
      Nat.mod_eq_of_lt (phiNat_lt x (j + 1))] at hm
  have hpack1 : packBits (j + 1) (fun i => decide (bit2 (Phi x) i.1 = 1)) = (Phi x).appr (j + 1) := by
    rw [appr_eq_sum_bit2 (Phi x) (j + 1)]
    unfold packBits
    rw [Fin.sum_univ_eq_sum_range (fun i => (if decide (bit2 (Phi x) i = 1) = true then 1 else 0) * 2 ^ i)]
    apply Finset.sum_congr rfl; intro i _
    rcases bit2_eq_zero_or_one (Phi x) i with h0 | h1 <;> simp [*]
  have hpack2 : packBits (j + 1) (fun i => decide (collatzBit2 x i.1 = 1)) = phiNat x (j + 1) := by
    unfold packBits phiNat
    rw [Fin.sum_univ_eq_sum_range (fun i => (if decide (collatzBit2 x i = 1) = true then 1 else 0) * 2 ^ i)]
    apply Finset.sum_congr rfl; intro i _
    have hle := collatzBit2_le_one x i
    by_cases h1 : collatzBit2 x i = 1
    · simp [h1]
    · have h0 : collatzBit2 x i = 0 := by omega
      simp [h0]
  have hvec := packBits_injective (j + 1) (hpack1.trans (hm.trans hpack2.symm))
  have hlast := congrFun hvec (Fin.last j)
  simp only [Fin.val_last, decide_eq_decide] at hlast
  have hb1 := bit2_le_one (Phi x) j
  have hb2 := collatzBit2_le_one x j
  omega

/-- Parity characterization via `bit2 y 0`. -/
theorem two_dvd_iff_bit2_zero (y : ℤ_[2]) : (2 : ℤ_[2]) ∣ y ↔ bit2 y 0 = 0 := by
  rw [two_dvd_iff_appr_one]
  unfold bit2
  have hlt : y.appr 1 < 2 := by simpa using PadicInt.appr_lt y 1
  simp only [zero_add, pow_zero, Nat.div_one]
  omega

/-- Shift compatibility of `bit2`: `bit2 (shift2 y) j = bit2 y (j + 1)`. -/
theorem bit2_shift2 (y : ℤ_[2]) (j : ℕ) : bit2 (shift2 y) j = bit2 y (j + 1) := by
  have hxy : y = Phi (Psi y) := (Phi_Psi y).symm
  rw [hxy, ← Phi_compStep2, bit2_Phi_eq_collatzBit2, bit2_Phi_eq_collatzBit2]
  unfold collatzBit2
  rw [Function.iterate_succ_apply]

theorem bit2_shift2_iter (y : ℤ_[2]) (m j : ℕ) :
    bit2 ((shift2^[m]) y) j = bit2 y (m + j) := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, bit2_shift2]
    congr 1; omega

/-- Helper: `2^L * shift2^[L] y + ∑_{j < L} bit2 y j * 2^j = y`. -/
theorem two_pow_mul_shift2_iter_add_appr (y : ℤ_[2]) (L : ℕ) :
    (2 : ℤ_[2]) ^ L * (shift2^[L]) y + (y.appr L : ℤ_[2]) = y := by
  induction L generalizing y with
  | zero =>
    have hlt : y.appr 0 < 1 := by simpa using PadicInt.appr_lt y 0
    have h0 : y.appr 0 = 0 := by omega
    simp [h0]
  | succ L ih =>
    rw [appr_eq_sum_bit2 y (L + 1), Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have htail : (∑ x ∈ Finset.range L, (bit2 y (x + 1) : ℤ_[2]) * (2 : ℤ_[2]) ^ (x + 1)) =
        2 * ((shift2 y).appr L : ℤ_[2]) := by
      rw [appr_eq_sum_bit2 (shift2 y) L, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [bit2_shift2]
      push_cast; ring
    rw [htail, Function.iterate_succ_apply]
    have hih := ih (shift2 y)
    have hstep : 2 * shift2 y + (bit2 y 0 : ℤ_[2]) = y := by
      by_cases h2 : (2 : ℤ_[2]) ∣ y
      · have hb : bit2 y 0 = 0 := (two_dvd_iff_bit2_zero y).mp h2
        rw [hb, Nat.cast_zero, add_zero, two_mul_shift2_even h2]
      · have hb : bit2 y 0 = 1 := by
          rcases bit2_eq_zero_or_one y 0 with h0 | h1
          · exact absurd ((two_dvd_iff_bit2_zero y).mpr h0) h2
          · exact h1
        rw [hb, Nat.cast_one, two_mul_shift2_odd h2]; ring
    calc
      (2 : ℤ_[2]) ^ (L + 1) * (shift2^[L]) (shift2 y) + (2 * ((shift2 y).appr L : ℤ_[2]) + (bit2 y 0 : ℤ_[2]))
          = 2 * ((2 : ℤ_[2]) ^ L * (shift2^[L]) (shift2 y) + ((shift2 y).appr L : ℤ_[2])) + (bit2 y 0 : ℤ_[2]) := by ring
      _ = 2 * shift2 y + (bit2 y 0 : ℤ_[2]) := by rw [hih]
      _ = y := hstep

/-- **Exact `ℤ_[2]` Affine Identity for `compStep2^[L]`**:
`2^L * compStep2^[L] x = 3^(oddCount2 (Phi x) L) * x + ∑_{j < L, bit2 = 1} 3^(s_L - s_j - 1) * 2^j`. -/
theorem compStep2_iter_affine_padic (x : ℤ_[2]) (L : ℕ) :
    (2 : ℤ_[2]) ^ L * (compStep2^[L]) x =
      (3 : ℤ_[2]) ^ oddCount2 (Phi x) L * x +
      ∑ j ∈ Finset.range L,
        if bit2 (Phi x) j = 1 then
          (3 : ℤ_[2]) ^ (oddCount2 (Phi x) L - oddCount2 (Phi x) j - 1) * (2 : ℤ_[2]) ^ j
        else 0 := by
  induction L with
  | zero => simp [oddCount2]
  | succ L ih =>
    rw [Function.iterate_succ_apply']
    have hodd_succ : oddCount2 (Phi x) (L + 1) = oddCount2 (Phi x) L + bit2 (Phi x) L := by
      unfold oddCount2; rw [Finset.sum_range_succ]
    have hbit_L : bit2 (Phi x) L = collatzBit2 x L := bit2_Phi_eq_collatzBit2 x L
    have hmono : ∀ j ∈ Finset.range L, oddCount2 (Phi x) j + bit2 (Phi x) j ≤ oddCount2 (Phi x) L := by
      intro j hj
      have hjL : j + 1 ≤ L := Finset.mem_range.mp hj
      have hsub : Finset.range (j + 1) ⊆ Finset.range L := Finset.range_mono hjL
      unfold oddCount2
      have hle := Finset.sum_le_sum_of_subset hsub (f := bit2 (Phi x))
      rw [Finset.sum_range_succ] at hle
      exact hle
    by_cases h2 : (2 : ℤ_[2]) ∣ (compStep2^[L]) x
    · have hb0 : bit2 (Phi x) L = 0 := by rw [hbit_L]; simp [collatzBit2, h2]
      rw [hodd_succ, hb0, add_zero, Finset.sum_range_succ]
      simp only [hb0, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero]
      calc
        (2 : ℤ_[2]) ^ (L + 1) * compStep2 ((compStep2^[L]) x)
            = (2 : ℤ_[2]) ^ L * (2 * compStep2 ((compStep2^[L]) x)) := by ring
        _ = (2 : ℤ_[2]) ^ L * (compStep2^[L]) x := by rw [two_mul_compStep2_even h2]
        _ = _ := ih
    · have hb1 : bit2 (Phi x) L = 1 := by rw [hbit_L]; simp [collatzBit2, h2]
      rw [hodd_succ, hb1, Finset.sum_range_succ]
      simp only [hb1, ↓reduceIte]
      have hlast_exp : oddCount2 (Phi x) L + 1 - oddCount2 (Phi x) L - 1 = 0 := by omega
      rw [hlast_exp, pow_zero, one_mul]
      have hsum_mul :
          (3 : ℤ_[2]) * (∑ j ∈ Finset.range L,
            if bit2 (Phi x) j = 1 then
              (3 : ℤ_[2]) ^ (oddCount2 (Phi x) L - oddCount2 (Phi x) j - 1) * (2 : ℤ_[2]) ^ j
            else 0) =
          ∑ j ∈ Finset.range L,
            if bit2 (Phi x) j = 1 then
              (3 : ℤ_[2]) ^ (oddCount2 (Phi x) L + 1 - oddCount2 (Phi x) j - 1) * (2 : ℤ_[2]) ^ j
            else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j hj
        split_ifs with h1
        · have hle := hmono j hj
          rw [h1] at hle
          have hexp : oddCount2 (Phi x) L + 1 - oddCount2 (Phi x) j - 1 =
              (oddCount2 (Phi x) L - oddCount2 (Phi x) j - 1) + 1 := by omega
          rw [hexp, pow_succ']; ring
        · ring
      calc
        (2 : ℤ_[2]) ^ (L + 1) * compStep2 ((compStep2^[L]) x)
            = (2 : ℤ_[2]) ^ L * (2 * compStep2 ((compStep2^[L]) x)) := by ring
        _ = (2 : ℤ_[2]) ^ L * (3 * (compStep2^[L]) x + 1) := by rw [two_mul_compStep2_odd h2]
        _ = 3 * ((2 : ℤ_[2]) ^ L * (compStep2^[L]) x) + (2 : ℤ_[2]) ^ L := by ring
        _ = 3 * ((3 : ℤ_[2]) ^ oddCount2 (Phi x) L * x +
              ∑ j ∈ Finset.range L,
                if bit2 (Phi x) j = 1 then
                  (3 : ℤ_[2]) ^ (oddCount2 (Phi x) L - oddCount2 (Phi x) j - 1) * (2 : ℤ_[2]) ^ j
                else 0) + (2 : ℤ_[2]) ^ L := by rw [ih]
        _ = (3 : ℤ_[2]) ^ (oddCount2 (Phi x) L + 1) * x +
              (3 * (∑ j ∈ Finset.range L,
                if bit2 (Phi x) j = 1 then
                  (3 : ℤ_[2]) ^ (oddCount2 (Phi x) L - oddCount2 (Phi x) j - 1) * (2 : ℤ_[2]) ^ j
                else 0) + (2 : ℤ_[2]) ^ L) := by rw [pow_succ']; ring
        _ = _ := by rw [hsum_mul]

/-- Exact algebraic remainder identity for Bernstein's partial sum. -/
theorem Psi_sub_bernsteinPartialSum_eq (y : ℤ_[2]) (L : ℕ) :
    Psi y - bernsteinPartialSum y L =
      (2 : ℤ_[2]) ^ L * (inv3Padic ^ oddCount2 y L * (compStep2^[L]) (Psi y)) := by
  have haff := compStep2_iter_affine_padic (Psi y) L
  rw [Phi_Psi] at haff
  have hmul := congrArg (fun z => inv3Padic ^ oddCount2 y L * z) haff
  have hcancel : inv3Padic ^ oddCount2 y L * ((3 : ℤ_[2]) ^ oddCount2 y L * Psi y) = Psi y := by
    rw [← mul_assoc, ← mul_pow, inv3Padic_mul_three, one_pow, one_mul]
  have hsum : inv3Padic ^ oddCount2 y L *
      (∑ j ∈ Finset.range L,
        if bit2 y j = 1 then
          (3 : ℤ_[2]) ^ (oddCount2 y L - oddCount2 y j - 1) * (2 : ℤ_[2]) ^ j
        else 0) = -bernsteinPartialSum y L := by
    unfold bernsteinPartialSum
    rw [neg_neg, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j hj
    split_ifs with h1
    · have hjL : j + 1 ≤ L := Finset.mem_range.mp hj
      have hle : oddCount2 y j + 1 ≤ oddCount2 y L := by
        have hsub : Finset.range (j + 1) ⊆ Finset.range L := Finset.range_mono hjL
        unfold oddCount2
        have h := Finset.sum_le_sum_of_subset hsub (f := bit2 y)
        rw [Finset.sum_range_succ, h1] at h
        exact h
      have hsplit : oddCount2 y L = (oddCount2 y L - oddCount2 y j - 1) + (oddCount2 y j + 1) := by omega
      conv_lhs => arg 1; rw [hsplit, pow_add]
      calc
        inv3Padic ^ (oddCount2 y L - oddCount2 y j - 1) * inv3Padic ^ (oddCount2 y j + 1) *
            ((3 : ℤ_[2]) ^ (oddCount2 y L - oddCount2 y j - 1) * (2 : ℤ_[2]) ^ j)
            = (inv3Padic * 3) ^ (oddCount2 y L - oddCount2 y j - 1) *
                ((2 : ℤ_[2]) ^ j * inv3Padic ^ (oddCount2 y j + 1)) := by rw [mul_pow]; ring
        _ = (2 : ℤ_[2]) ^ j * inv3Padic ^ (oddCount2 y j + 1) := by
              rw [inv3Padic_mul_three, one_pow, one_mul]
    · ring
  rw [mul_add, hcancel, hsum] at hmul
  linear_combination -hmul

/-- **Bernstein (1994) Exact Mod-`2^L` Inverse Truncation**:
`(2 : ℤ_[2])^L ∣ (Psi y - bernsteinPartialSum y L)` for EVERY `y : ℤ_[2]` and EVERY `L : ℕ`. -/
theorem bernstein_psi_mod_two_pow (y : ℤ_[2]) (L : ℕ) :
    (2 : ℤ_[2]) ^ L ∣ (Psi y - bernsteinPartialSum y L) :=
  ⟨inv3Padic ^ oddCount2 y L * (compStep2^[L]) (Psi y), Psi_sub_bernsteinPartialSum_eq y L⟩

/-- Quantitative 2-adic norm error bound for Bernstein's partial sum. -/
theorem norm_Psi_sub_bernsteinPartialSum_le (y : ℤ_[2]) (L : ℕ) :
    ‖Psi y - bernsteinPartialSum y L‖ ≤ (2 : ℝ) ^ (-L : ℤ) := by
  have hmem : Psi y - bernsteinPartialSum y L ∈ Ideal.span {((2 : ℤ_[2]) ^ L)} := by
    rw [Ideal.mem_span_singleton]
    exact bernstein_psi_mod_two_pow y L
  simpa using (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (Psi y - bernsteinPartialSum y L) L).mpr hmem

/-- **Universal Bernstein (1994) Convergence Theorem**:
for EVERY `y : ℤ_[2]`, `bernsteinPartialSum y L → Psi y` in the 2-adic metric topology. -/
theorem tendsto_bernsteinPartialSum (y : ℤ_[2]) :
    Filter.Tendsto (bernsteinPartialSum y) Filter.atTop (nhds (Psi y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N + 1, fun L hL => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have h1 := norm_Psi_sub_bernsteinPartialSum_le y L
  have h2 : (2 : ℝ) ^ (-L : ℤ) < ε := by
    rw [zpow_neg, zpow_natCast, inv_lt_iff_one_lt_mul₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)]
    have hlin : (L : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast Nat.lt_two_pow_self
    have hNL : (N : ℝ) < (L : ℝ) := by exact_mod_cast (show N < L by omega)
    have hinv : 1 / ε < (2 : ℝ) ^ L := lt_trans hN (lt_trans hNL hlin)
    have hmul := (div_lt_iff₀ hε).mp hinv
    linarith
  exact lt_of_le_of_lt h1 h2

/-- Helper: exact `bit2` and `oddCount2` for a finite sum of distinct powers of `2`. -/
private theorem bit2_finite_sum {m : ℕ} {d : Fin m → ℕ} (hd : StrictMono d) (j : ℕ) :
    bit2 (∑ k : Fin m, (2 : ℤ_[2]) ^ (d k)) j = if ∃ k : Fin m, d k = j then 1 else 0 := by
  let N : ℕ := ∑ k : Fin m, 2 ^ (d k)
  have hcast : (∑ k : Fin m, (2 : ℤ_[2]) ^ (d k)) = (N : ℤ_[2]) := by
    dsimp only [N]; push_cast; rfl
  rw [hcast]
  let L : ℕ := (Finset.univ.sup d) + j + 2
  have hN_lt : N < 2 ^ L := by
    -- Every `d k ≤ Finset.univ.sup d`, so `N ≤ ∑_{t < sup d + 1} 2^t < 2^(sup d + 1) < 2^L`!
    have hinj : Set.InjOn d ((Finset.univ : Finset (Fin m)) : Set (Fin m)) :=
      fun a _ b _ h => hd.injective h
    have hsub : Finset.univ.image d ⊆ Finset.range (Finset.univ.sup d + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ k)))
    have h1 : N = ∑ x ∈ Finset.univ.image d, 2 ^ x := (Finset.sum_image hinj).symm
    have h2 : ∑ x ∈ Finset.univ.image d, 2 ^ x ≤ ∑ x ∈ Finset.range (Finset.univ.sup d + 1), 2 ^ x :=
      Finset.sum_le_sum_of_subset hsub
    have hgeom : ∀ M : ℕ, ∑ x ∈ Finset.range M, 2 ^ x < 2 ^ M := by
      intro M
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, pow_succ']; omega
    have h3 : 2 ^ (Finset.univ.sup d + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by dsimp only [L]; omega)
    have h4 := hgeom (Finset.univ.sup d + 1)
    omega
  have happr : (N : ℤ_[2]).appr L = N := by
    have hmod := toZModPow_appr (N : ℤ_[2]) L
    rw [map_natCast] at hmod
    have hm := (ZMod.natCast_eq_natCast_iff' N ((N : ℤ_[2]).appr L) (2 ^ L)).mp hmod
    rw [Nat.mod_eq_of_lt hN_lt, Nat.mod_eq_of_lt (PadicInt.appr_lt (N : ℤ_[2]) L)] at hm
    exact hm.symm
  have hpack : packBits L (fun i : Fin L => decide (∃ k : Fin m, d k = i.1)) = N := by
    unfold packBits
    have hsub : Finset.univ.image (fun k : Fin m => (⟨d k, by
        have := Finset.le_sup (f := d) (Finset.mem_univ k); dsimp only [L]; omega⟩ : Fin L)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin L)),
        i ∉ Finset.univ.image (fun k : Fin m => (⟨d k, by
          have := Finset.le_sup (f := d) (Finset.mem_univ k); dsimp only [L]; omega⟩ : Fin L)) →
        (if decide (∃ k : Fin m, d k = i.1) = true then 1 else 0) * 2 ^ i.1 = 0 := by
      intro i _ hnot
      have hne : ¬ ∃ k : Fin m, d k = i.1 := by
        rintro ⟨k, hk⟩
        apply hnot
        refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Fin.ext hk⟩
      simp [hne]
    rw [← Finset.sum_subset hsub hzero]
    rw [Finset.sum_image]
    · dsimp only [N]
      apply Finset.sum_congr rfl; intro k _
      have hex : ∃ k' : Fin m, d k' = d k := ⟨k, rfl⟩
      simp [hex]
    · intro a _ b _ hab
      exact hd.injective (congrArg Fin.val hab)
  have hpack2 : packBits L (fun i : Fin L => decide (bit2 (N : ℤ_[2]) i.1 = 1)) = N := by
    conv_rhs => rw [← happr, appr_eq_sum_bit2 (N : ℤ_[2]) L]
    unfold packBits
    rw [Fin.sum_univ_eq_sum_range (fun i => (if decide (bit2 (N : ℤ_[2]) i = 1) = true then 1 else 0) * 2 ^ i)]
    apply Finset.sum_congr rfl; intro i _
    rcases bit2_eq_zero_or_one (N : ℤ_[2]) i with h0 | h1 <;> simp [*]
  have hvec := packBits_injective L (hpack2.trans hpack.symm)
  have hjL : j < L := by dsimp only [L]; omega
  have hval := congrFun hvec ⟨j, hjL⟩
  simp only [decide_eq_decide] at hval
  by_cases hex : ∃ k : Fin m, d k = j
  · simp only [hex, ↓reduceIte]; exact hval.mpr hex
  · simp only [hex, ↓reduceIte]
    rcases bit2_eq_zero_or_one (N : ℤ_[2]) j with h0 | h1
    · exact h0
    · exact absurd (hval.mp h1) hex

/-- **Bernstein (1994) Exact Finite Closed Form**:
for every finite sum `y = ∑_{k < m} 2^{d_k}` with strictly increasing `d_0 < ... < d_{m-1}`,
`Psi y = -∑_{k < m} 2^{d_k} * inv3Padic^{k + 1}` holds with EXACT equality in `ℤ_[2]`. -/
theorem bernstein_psi_finite_exact {m : ℕ} {d : Fin m → ℕ} (hd : StrictMono d) :
    Psi (∑ k : Fin m, (2 : ℤ_[2]) ^ (d k)) =
      -(∑ k : Fin m, (2 : ℤ_[2]) ^ (d k) * inv3Padic ^ (k.1 + 1)) := by
  let y : ℤ_[2] := ∑ k : Fin m, (2 : ℤ_[2]) ^ (d k)
  let rhs : ℤ_[2] := -(∑ k : Fin m, (2 : ℤ_[2]) ^ (d k) * inv3Padic ^ (k.1 + 1))
  have hbit : ∀ j, bit2 y j = if ∃ k : Fin m, d k = j then 1 else 0 := bit2_finite_sum hd
  have hcnt : ∀ k : Fin m, oddCount2 y (d k) = k.1 := by
    intro k
    unfold oddCount2
    have hcongr : ∑ j ∈ Finset.range (d k), bit2 y j =
        ((Finset.range (d k)).filter (fun j => ∃ i : Fin m, d i = j)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl; intro j _; exact hbit j
    rw [hcongr]
    have himg : (Finset.range (d k)).filter (fun j => ∃ i : Fin m, d i = j) =
        ((Finset.univ : Finset (Fin m)).filter (fun i => i.1 < k.1)).image d := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hjk, i, rfl⟩
        exact ⟨i, hd.lt_iff_lt.mp hjk, rfl⟩
      · rintro ⟨i, hik, rfl⟩
        exact ⟨hd hik, i, rfl⟩
    rw [himg, Finset.card_image_of_injective _ hd.injective]
    have hcard : ((Finset.univ : Finset (Fin m)).filter (fun i => i.1 < k.1)).card = k.1 := by
      have hbij : ((Finset.univ : Finset (Fin m)).filter (fun i => i.1 < k.1)).image Fin.val =
          Finset.range k.1 := by
        ext t
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨i, hik, rfl⟩; exact hik
        · intro htk; exact ⟨⟨t, lt_trans htk k.2⟩, htk, rfl⟩
      calc
        ((Finset.univ : Finset (Fin m)).filter (fun i => i.1 < k.1)).card
            = (((Finset.univ : Finset (Fin m)).filter (fun i => i.1 < k.1)).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ = (Finset.range k.1).card := by rw [hbij]
        _ = k.1 := Finset.card_range k.1
    exact hcard
  have hpart : ∀ L : ℕ, (∀ k : Fin m, d k < L) → bernsteinPartialSum y L = rhs := by
    intro L hL
    unfold bernsteinPartialSum
    dsimp only [rhs]
    congr 1
    have hsub : Finset.univ.image d ⊆ Finset.range L := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact Finset.mem_range.mpr (hL k)
    have hzero : ∀ j ∈ Finset.range L, j ∉ Finset.univ.image d →
        (if bit2 y j = 1 then (2 : ℤ_[2]) ^ j * inv3Padic ^ (oddCount2 y j + 1) else 0) = 0 := by
      intro j _ hnot
      have hne : ¬ ∃ k : Fin m, d k = j := by
        rintro ⟨k, rfl⟩; exact hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
      rw [hbit j]; simp [hne]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun a _ b _ h => hd.injective h)]
    apply Finset.sum_congr rfl; intro k _
    have h1 : bit2 y (d k) = 1 := by rw [hbit (d k)]; simp [show ∃ k' : Fin m, d k' = d k from ⟨k, rfl⟩]
    rw [h1, hcnt k]; simp
  apply PadicInt.ext_of_toZModPow.mp
  intro L
  rw [← two_pow_dvd_iff_toZModPow]
  let L' := max L (Finset.univ.sup d + 1)
  have hL_le : L ≤ L' := le_max_left _ _
  have hd_lt : ∀ k : Fin m, d k < L' := fun k =>
    lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ k)) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hdvd := bernstein_psi_mod_two_pow y L'
  rw [hpart L' hd_lt] at hdvd
  exact dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hL_le) hdvd

/-- **Bernstein (1994) Infinite-Series Theorem**:
for every `y : ℤ_[2]` with infinitely many `1`-bits enumerated strictly increasingly by `d : ℕ → ℕ`,
`bernsteinSeqSum d N → Psi y` in `ℤ_[2]` with explicit rate `‖Psi y - bernsteinSeqSum d N‖ ≤ 2^{-N}`. -/
theorem bernstein_psi_infinite_tendsto {y : ℤ_[2]} {d : ℕ → ℕ}
    (hd : StrictMono d) (hbits : ∀ j : ℕ, bit2 y j = 1 ↔ ∃ k : ℕ, d k = j) :
    (∀ N : ℕ, ‖Psi y - bernsteinSeqSum d N‖ ≤ (2 : ℝ) ^ (-N : ℤ)) ∧
    Filter.Tendsto (bernsteinSeqSum d) Filter.atTop (nhds (Psi y)) := by
  have hcnt : ∀ k : ℕ, oddCount2 y (d k) = k := by
    intro k
    unfold oddCount2
    have hcongr : ∑ j ∈ Finset.range (d k), bit2 y j =
        ((Finset.range (d k)).filter (fun j => bit2 y j = 1)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl; intro j _
      rcases bit2_eq_zero_or_one y j with h0 | h1 <;> simp [*]
    rw [hcongr]
    have himg : (Finset.range (d k)).filter (fun j => bit2 y j = 1) = (Finset.range k).image d := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hj, h1⟩
        rcases (hbits j).mp h1 with ⟨i, rfl⟩
        exact ⟨i, hd.lt_iff_lt.mp hj, rfl⟩
      · rintro ⟨i, hik, rfl⟩
        exact ⟨hd hik, (hbits (d i)).mpr ⟨i, rfl⟩⟩
    rw [himg, Finset.card_image_of_injective _ hd.injective, Finset.card_range]
  have hseq_eq : ∀ N : ℕ, 1 ≤ N → bernsteinSeqSum d N = bernsteinPartialSum y (d (N - 1) + 1) := by
    intro N hN
    unfold bernsteinSeqSum bernsteinPartialSum
    congr 1
    let L := d (N - 1) + 1
    have hsub : (Finset.range N).image d ⊆ Finset.range L := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      have hkN : k ≤ N - 1 := by have := Finset.mem_range.mp hk; omega
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hd.monotone hkN))
    have hzero : ∀ j ∈ Finset.range L, j ∉ (Finset.range N).image d →
        (if bit2 y j = 1 then (2 : ℤ_[2]) ^ j * inv3Padic ^ (oddCount2 y j + 1) else 0) = 0 := by
      intro j hj hnot
      have hjL : j ≤ d (N - 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne1 : bit2 y j ≠ 1 := by
        intro h1
        rcases (hbits j).mp h1 with ⟨k, rfl⟩
        have hkN : k ≤ N - 1 := hd.le_iff_le.mp hjL
        exact hnot (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
      simp [hne1]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun a _ b _ h => hd.injective h)]
    apply Finset.sum_congr rfl; intro k _
    have h1 : bit2 y (d k) = 1 := (hbits (d k)).mpr ⟨k, rfl⟩
    rw [h1, hcnt k]; simp
  have hnorm : ∀ N : ℕ, ‖Psi y - bernsteinSeqSum d N‖ ≤ (2 : ℝ) ^ (-N : ℤ) := by
    intro N
    cases N with
    | zero =>
      simp only [bernsteinSeqSum, Finset.range_zero, Finset.sum_empty, neg_zero, sub_zero,
        CharP.cast_eq_zero, neg_zero, zpow_zero]
      exact PadicInt.norm_le_one (Psi y)
    | succ m =>
      rw [hseq_eq (m + 1) (by omega)]
      simp only [Nat.add_sub_cancel]
      have h1 := norm_Psi_sub_bernsteinPartialSum_le y (d m + 1)
      have hdm : m ≤ d m := hd.id_le m
      have h2 : (2 : ℝ) ^ (-(d m + 1 : ℕ) : ℤ) ≤ (2 : ℝ) ^ (-(m + 1 : ℕ) : ℤ) := by
        apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        omega
      exact le_trans h1 h2
  refine ⟨hnorm, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have h1 := hnorm N
  have h2 : (2 : ℝ) ^ (-N : ℤ) < ε := by
    rw [zpow_neg, zpow_natCast, inv_lt_iff_one_lt_mul₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
    have hlin : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have hNN : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast (show N₀ < N by omega)
    have hinv : 1 / ε < (2 : ℝ) ^ N := lt_trans hN₀ (lt_trans hNN hlin)
    have hmul := (div_lt_iff₀ hε).mp hinv
    linarith
  exact lt_of_le_of_lt h1 h2

end BernsteinInverse

/-!
## 2. Exact Rational `ℤ_{(2)}`-Cycle Bijection & Lagarias–Bernstein Periodicity Equivalences
-/

/-- A rational number `q : ℚ` lies in the 2-local subring `ℤ_{(2)}` iff its reduced denominator is odd. -/
def IsTwoLocal (q : ℚ) : Prop :=
  q.den % 2 = 1

/-- Any odd natural number is a unit in `ℤ_[2]`. -/
theorem isUnit_odd_nat_padic {d : ℕ} (hd : d % 2 = 1) : IsUnit (d : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  have hcop : Nat.Coprime 2 d := by
    rw [Nat.coprime_comm]
    exact Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  exact (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := d)).mpr hcop

/-- Canonical embedding of `2`-local rationals (`ℤ_{(2)} ∩ ℚ`) into `ℤ_[2]` (`0` off `IsTwoLocal`). -/
noncomputable def ratToPadicInt (q : ℚ) : ℤ_[2] :=
  if h : IsTwoLocal q then
    (q.num : ℤ_[2]) * (((isUnit_odd_nat_padic h).unit)⁻¹ : ℤ_[2]ˣ)
  else 0

/-- Compressed Collatz step on `ℚ` (`q / 2` if `q.num` even, `(3 q + 1) / 2` if `q.num` odd). -/
def compStepQ (q : ℚ) : ℚ :=
  if q.num % 2 = 0 then q / 2 else (3 * q + 1) / 2

/-- Binary 2-adic shift on `ℚ` (`q / 2` if `q.num` even, `(q - 1) / 2` if `q.num` odd). -/
def shiftQ (q : ℚ) : ℚ :=
  if q.num % 2 = 0 then q / 2 else (q - 1) / 2

/-- Exact affine numerator `c_w = ∑_{j < L, w j = true} 3^{#{t > j | w t}} * 2^j` of a binary word `w`. -/
def wordConstOfVec {L : ℕ} (w : Fin L → Bool) : ℕ :=
  ∑ j : Fin L,
    if w j then
      3 ^ ((Finset.univ.filter (fun t : Fin L => j.1 < t.1 ∧ w t = true)).card) * 2 ^ j.1
    else 0

/-- Hamming weight (number of `true` entries) of a finite binary word `w : Fin L → Bool`. -/
def vecOddCount {L : ℕ} (w : Fin L → Bool) : ℕ :=
  (Finset.univ.filter (fun j : Fin L => w j = true)).card

/-- The unique rational cycle point `q_w = c_w / (2^L - 3^k) ∈ ℤ_{(2)} ∩ ℚ` for a binary word `w`. -/
def rationalCyclePoint {L : ℕ} (w : Fin L → Bool) : ℚ :=
  (wordConstOfVec w : ℚ) / ((2 : ℚ) ^ L - (3 : ℚ) ^ (vecOddCount w))

section RationalCycles

theorem den_mul_ratToPadicInt {q : ℚ} (hq : IsTwoLocal q) :
    (q.den : ℤ_[2]) * ratToPadicInt q = (q.num : ℤ_[2]) := by
  unfold ratToPadicInt
  simp only [hq, ↓reduceDIte]
  have hu : ((isUnit_odd_nat_padic hq).unit : ℤ_[2]) = (q.den : ℤ_[2]) :=
    (isUnit_odd_nat_padic hq).unit_spec
  calc
    (q.den : ℤ_[2]) * ((q.num : ℤ_[2]) * (((isUnit_odd_nat_padic hq).unit)⁻¹ : ℤ_[2]ˣ))
        = (q.num : ℤ_[2]) * (((isUnit_odd_nat_padic hq).unit : ℤ_[2]) *
            (((isUnit_odd_nat_padic hq).unit)⁻¹ : ℤ_[2]ˣ)) := by rw [hu]; ring
    _ = (q.num : ℤ_[2]) * 1 := by
          congr 1; exact_mod_cast Units.mul_inv (isUnit_odd_nat_padic hq).unit
    _ = (q.num : ℤ_[2]) := mul_one _

/-- Any ratio `a / b` with `b : ℤ` odd lies in `ℤ_{(2)}` and satisfies `b * ratToPadicInt (a/b) = a`. -/
theorem isTwoLocal_int_div_odd {a b : ℤ} (hb : b % 2 ≠ 0) :
    IsTwoLocal ((a : ℚ) / (b : ℚ)) ∧
      (b : ℤ_[2]) * ratToPadicInt ((a : ℚ) / (b : ℚ)) = (a : ℤ_[2]) := by
  have hb0 : b ≠ 0 := by omega
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hmulQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hb0Q : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
    field_simp [hden0, hb0Q] at h1
    linarith
  have hmulZ : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hmulQ
  have hcop : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using q.reduced
  have hdvd : (q.den : ℤ) ∣ b := by
    have h1 : (q.den : ℤ) ∣ q.num * b := ⟨a, by linarith⟩
    exact hcop.symm.dvd_of_dvd_mul_left h1
  have hq_odd : IsTwoLocal q := by
    unfold IsTwoLocal
    rcases hdvd with ⟨t, ht⟩
    by_contra hne
    have h2 : (2 : ℤ) ∣ (q.den : ℤ) := by omega
    have h2b : (2 : ℤ) ∣ b := dvd_trans h2 ⟨t, ht⟩
    omega
  refine ⟨hq_odd, ?_⟩
  have hden_ne : (q.den : ℤ_[2]) ≠ 0 := by
    have := isUnit_odd_nat_padic hq_odd
    exact this.ne_zero
  apply mul_left_cancel₀ hden_ne
  calc
    (q.den : ℤ_[2]) * ((b : ℤ_[2]) * ratToPadicInt q)
        = (b : ℤ_[2]) * ((q.den : ℤ_[2]) * ratToPadicInt q) := by ring
    _ = (b : ℤ_[2]) * (q.num : ℤ_[2]) := by rw [den_mul_ratToPadicInt hq_odd]
    _ = ((q.num * b : ℤ) : ℤ_[2]) := by push_cast; ring
    _ = ((a * (q.den : ℤ) : ℤ) : ℤ_[2]) := by rw [hmulZ]
    _ = (q.den : ℤ_[2]) * (a : ℤ_[2]) := by push_cast; ring

theorem isTwoLocal_natCast (n : ℕ) : IsTwoLocal (n : ℚ) := by
  unfold IsTwoLocal; simp

theorem ratToPadicInt_natCast (n : ℕ) : ratToPadicInt (n : ℚ) = (n : ℤ_[2]) := by
  have h := den_mul_ratToPadicInt (isTwoLocal_natCast n)
  simpa using h

theorem isTwoLocal_intCast (z : ℤ) : IsTwoLocal (z : ℚ) := by
  unfold IsTwoLocal; simp

theorem ratToPadicInt_intCast (z : ℤ) : ratToPadicInt (z : ℚ) = (z : ℤ_[2]) := by
  have h := den_mul_ratToPadicInt (isTwoLocal_intCast z)
  simpa using h

/-- `ratToPadicInt` is injective on `IsTwoLocal`. -/
theorem ratToPadicInt_injective {q₁ q₂ : ℚ} (h₁ : IsTwoLocal q₁) (h₂ : IsTwoLocal q₂)
    (heq : ratToPadicInt q₁ = ratToPadicInt q₂) : q₁ = q₂ := by
  have hZ : ((q₁.num * (q₂.den : ℤ) : ℤ) : ℤ_[2]) = ((q₂.num * (q₁.den : ℤ) : ℤ) : ℤ_[2]) := by
    push_cast
    calc
      (q₁.num : ℤ_[2]) * (q₂.den : ℤ_[2])
          = ((q₁.den : ℤ_[2]) * ratToPadicInt q₁) * (q₂.den : ℤ_[2]) := by rw [den_mul_ratToPadicInt h₁]
      _ = ((q₂.den : ℤ_[2]) * ratToPadicInt q₂) * (q₁.den : ℤ_[2]) := by rw [heq]; ring
      _ = (q₂.num : ℤ_[2]) * (q₁.den : ℤ_[2]) := by rw [den_mul_ratToPadicInt h₂]
  have hZ' : q₁.num * (q₂.den : ℤ) = q₂.num * (q₁.den : ℤ) := Int.cast_injective hZ
  have hQ : (q₁.num : ℚ) / (q₁.den : ℚ) = (q₂.num : ℚ) / (q₂.den : ℚ) := by
    have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
    have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
    field_simp [hd1, hd2]
    have hZ'Q : (q₁.num : ℚ) * (q₂.den : ℚ) = (q₂.num : ℚ) * (q₁.den : ℚ) := by exact_mod_cast hZ'
    linarith
  rwa [Rat.num_div_den, Rat.num_div_den] at hQ

theorem two_dvd_ratToPadicInt_iff {q : ℚ} (hq : IsTwoLocal q) :
    (2 : ℤ_[2]) ∣ ratToPadicInt q ↔ q.num % 2 = 0 := by
  have hdvd_iff : (2 : ℤ_[2]) ∣ ratToPadicInt q ↔ (2 : ℤ_[2]) ∣ (q.num : ℤ_[2]) := by
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨(q.den : ℤ_[2]) * c, ?_⟩
      rw [← den_mul_ratToPadicInt hq, hc]; ring
    · rintro ⟨c, hc⟩
      have hu := isUnit_odd_nat_padic hq
      refine ⟨((hu.unit)⁻¹ : ℤ_[2]ˣ) * c, ?_⟩
      apply mul_left_cancel₀ hu.ne_zero
      rw [den_mul_ratToPadicInt hq, hc]
      have hspec : (hu.unit : ℤ_[2]) = (q.den : ℤ_[2]) := hu.unit_spec
      calc
        2 * c = (1 : ℤ_[2]) * (2 * c) := (one_mul _).symm
        _ = ((hu.unit : ℤ_[2]) * ((hu.unit)⁻¹ : ℤ_[2]ˣ)) * (2 * c) := by
              congr 1; exact_mod_cast (Units.mul_inv hu.unit).symm
        _ = (q.den : ℤ_[2]) * (2 * (((hu.unit)⁻¹ : ℤ_[2]ˣ) * c)) := by rw [hspec]; ring
  rw [hdvd_iff]
  have h2 := PadicInt.pow_p_dvd_int_iff (p := 2) 1 q.num
  simp only [pow_one, Nat.cast_ofNat] at h2
  rw [h2]
  omega

/-- `compStepQ` preserves `IsTwoLocal` and commutes with `ratToPadicInt`. -/
theorem isTwoLocal_and_ratToPadicInt_compStepQ {q : ℚ} (hq : IsTwoLocal q) :
    IsTwoLocal (compStepQ q) ∧ ratToPadicInt (compStepQ q) = compStep2 (ratToPadicInt q) := by
  have hd_odd : (q.den : ℤ) % 2 ≠ 0 := by unfold IsTwoLocal at hq; omega
  by_cases he : q.num % 2 = 0
  · have hstep : compStepQ q = ((q.num / 2 : ℤ) : ℚ) / (q.den : ℚ) := by
      unfold compStepQ; simp only [he, ↓reduceIte]
      have hqeq := (Rat.num_div_den q).symm
      have h2a : (2 : ℤ) * (q.num / 2) = q.num := by omega
      have h2Q : (q.num : ℚ) = 2 * ((q.num / 2 : ℤ) : ℚ) := by exact_mod_cast h2a.symm
      conv_lhs => rw [hqeq, h2Q]
      ring
    rcases isTwoLocal_int_div_odd (a := q.num / 2) hd_odd with ⟨hloc, hmul⟩
    push_cast at hloc hmul
    rw [← hstep] at hloc hmul
    refine ⟨hloc, ?_⟩
    have h2p : (2 : ℤ_[2]) ∣ ratToPadicInt q := (two_dvd_ratToPadicInt_iff hq).mpr he
    apply mul_left_cancel₀ (isUnit_odd_nat_padic hq).ne_zero
    apply mul_left_cancel₀ two_ne_zero_padic
    have h2a : (2 : ℤ) * (q.num / 2) = q.num := by omega
    calc
      2 * ((q.den : ℤ_[2]) * ratToPadicInt (compStepQ q))
          = 2 * ((q.num / 2 : ℤ) : ℤ_[2]) := by rw [hmul]
      _ = (q.num : ℤ_[2]) := by exact_mod_cast h2a
      _ = (q.den : ℤ_[2]) * ratToPadicInt q := (den_mul_ratToPadicInt hq).symm
      _ = (q.den : ℤ_[2]) * (2 * compStep2 (ratToPadicInt q)) := by rw [two_mul_compStep2_even h2p]
      _ = 2 * ((q.den : ℤ_[2]) * compStep2 (ratToPadicInt q)) := by ring
  · have hodd_num : q.num % 2 = 1 := by omega
    have h2even : (3 * q.num + (q.den : ℤ)) % 2 = 0 := by omega
    have hstep : compStepQ q = (((3 * q.num + (q.den : ℤ)) / 2 : ℤ) : ℚ) / (q.den : ℚ) := by
      unfold compStepQ; simp only [he, ↓reduceIte]
      have hqeq := (Rat.num_div_den q).symm
      have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have h2a : (2 : ℤ) * ((3 * q.num + (q.den : ℤ)) / 2) = 3 * q.num + (q.den : ℤ) := by omega
      have h2Q : (3 : ℚ) * q.num + q.den = 2 * (((3 * q.num + (q.den : ℤ)) / 2 : ℤ) : ℚ) := by
        exact_mod_cast h2a.symm
      conv_lhs => rw [hqeq]
      field_simp [hd0]; linarith
    rcases isTwoLocal_int_div_odd (a := (3 * q.num + (q.den : ℤ)) / 2) hd_odd with ⟨hloc, hmul⟩
    push_cast at hloc hmul
    rw [← hstep] at hloc hmul
    refine ⟨hloc, ?_⟩
    have h2p : ¬ (2 : ℤ_[2]) ∣ ratToPadicInt q := by rw [two_dvd_ratToPadicInt_iff hq]; exact he
    apply mul_left_cancel₀ (isUnit_odd_nat_padic hq).ne_zero
    apply mul_left_cancel₀ two_ne_zero_padic
    have h2a : (2 : ℤ) * ((3 * q.num + (q.den : ℤ)) / 2) = 3 * q.num + (q.den : ℤ) := by omega
    calc
      2 * ((q.den : ℤ_[2]) * ratToPadicInt (compStepQ q))
          = 2 * (((3 * q.num + (q.den : ℤ)) / 2 : ℤ) : ℤ_[2]) := by rw [hmul]
      _ = 3 * (q.num : ℤ_[2]) + (q.den : ℤ_[2]) := by exact_mod_cast h2a
      _ = 3 * ((q.den : ℤ_[2]) * ratToPadicInt q) + (q.den : ℤ_[2]) := by rw [den_mul_ratToPadicInt hq]
      _ = (q.den : ℤ_[2]) * (3 * ratToPadicInt q + 1) := by ring
      _ = (q.den : ℤ_[2]) * (2 * compStep2 (ratToPadicInt q)) := by rw [two_mul_compStep2_odd h2p]
      _ = 2 * ((q.den : ℤ_[2]) * compStep2 (ratToPadicInt q)) := by ring

theorem isTwoLocal_compStepQ {q : ℚ} (hq : IsTwoLocal q) : IsTwoLocal (compStepQ q) :=
  (isTwoLocal_and_ratToPadicInt_compStepQ hq).1

theorem ratToPadicInt_compStepQ {q : ℚ} (hq : IsTwoLocal q) :
    ratToPadicInt (compStepQ q) = compStep2 (ratToPadicInt q) :=
  (isTwoLocal_and_ratToPadicInt_compStepQ hq).2

theorem isTwoLocal_compStepQ_iter (k : ℕ) {q : ℚ} (hq : IsTwoLocal q) :
    IsTwoLocal ((compStepQ^[k]) q) := by
  induction k generalizing q with
  | zero => exact hq
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (isTwoLocal_compStepQ hq)

theorem ratToPadicInt_compStepQ_iter (k : ℕ) {q : ℚ} (hq : IsTwoLocal q) :
    ratToPadicInt ((compStepQ^[k]) q) = (compStep2^[k]) (ratToPadicInt q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        ih (isTwoLocal_compStepQ hq), ratToPadicInt_compStepQ hq]

/-- `shiftQ` preserves `IsTwoLocal` and commutes with `ratToPadicInt`. -/
theorem isTwoLocal_and_ratToPadicInt_shiftQ {q : ℚ} (hq : IsTwoLocal q) :
    IsTwoLocal (shiftQ q) ∧ ratToPadicInt (shiftQ q) = shift2 (ratToPadicInt q) := by
  have hd_odd : (q.den : ℤ) % 2 ≠ 0 := by unfold IsTwoLocal at hq; omega
  by_cases he : q.num % 2 = 0
  · have hstep : shiftQ q = ((q.num / 2 : ℤ) : ℚ) / (q.den : ℚ) := by
      unfold shiftQ; simp only [he, ↓reduceIte]
      have hqeq := (Rat.num_div_den q).symm
      have h2a : (2 : ℤ) * (q.num / 2) = q.num := by omega
      have h2Q : (q.num : ℚ) = 2 * ((q.num / 2 : ℤ) : ℚ) := by exact_mod_cast h2a.symm
      conv_lhs => rw [hqeq, h2Q]
      ring
    rcases isTwoLocal_int_div_odd (a := q.num / 2) hd_odd with ⟨hloc, hmul⟩
    push_cast at hloc hmul
    rw [← hstep] at hloc hmul
    refine ⟨hloc, ?_⟩
    have h2p : (2 : ℤ_[2]) ∣ ratToPadicInt q := (two_dvd_ratToPadicInt_iff hq).mpr he
    apply mul_left_cancel₀ (isUnit_odd_nat_padic hq).ne_zero
    apply mul_left_cancel₀ two_ne_zero_padic
    have h2a : (2 : ℤ) * (q.num / 2) = q.num := by omega
    calc
      2 * ((q.den : ℤ_[2]) * ratToPadicInt (shiftQ q))
          = 2 * ((q.num / 2 : ℤ) : ℤ_[2]) := by rw [hmul]
      _ = (q.num : ℤ_[2]) := by exact_mod_cast h2a
      _ = (q.den : ℤ_[2]) * ratToPadicInt q := (den_mul_ratToPadicInt hq).symm
      _ = (q.den : ℤ_[2]) * (2 * shift2 (ratToPadicInt q)) := by rw [two_mul_shift2_even h2p]
      _ = 2 * ((q.den : ℤ_[2]) * shift2 (ratToPadicInt q)) := by ring
  · have h2even : (q.num - (q.den : ℤ)) % 2 = 0 := by omega
    have hstep : shiftQ q = (((q.num - (q.den : ℤ)) / 2 : ℤ) : ℚ) / (q.den : ℚ) := by
      unfold shiftQ; simp only [he, ↓reduceIte]
      have hqeq := (Rat.num_div_den q).symm
      have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have h2a : (2 : ℤ) * ((q.num - (q.den : ℤ)) / 2) = q.num - (q.den : ℤ) := by omega
      have h2Q : (q.num : ℚ) - q.den = 2 * (((q.num - (q.den : ℤ)) / 2 : ℤ) : ℚ) := by
        exact_mod_cast h2a.symm
      conv_lhs => rw [hqeq]
      field_simp [hd0]; linarith
    rcases isTwoLocal_int_div_odd (a := (q.num - (q.den : ℤ)) / 2) hd_odd with ⟨hloc, hmul⟩
    push_cast at hloc hmul
    rw [← hstep] at hloc hmul
    refine ⟨hloc, ?_⟩
    have h2p : ¬ (2 : ℤ_[2]) ∣ ratToPadicInt q := by rw [two_dvd_ratToPadicInt_iff hq]; exact he
    apply mul_left_cancel₀ (isUnit_odd_nat_padic hq).ne_zero
    apply mul_left_cancel₀ two_ne_zero_padic
    have h2a : (2 : ℤ) * ((q.num - (q.den : ℤ)) / 2) = q.num - (q.den : ℤ) := by omega
    calc
      2 * ((q.den : ℤ_[2]) * ratToPadicInt (shiftQ q))
          = 2 * (((q.num - (q.den : ℤ)) / 2 : ℤ) : ℤ_[2]) := by rw [hmul]
      _ = (q.num : ℤ_[2]) - (q.den : ℤ_[2]) := by exact_mod_cast h2a
      _ = (q.den : ℤ_[2]) * ratToPadicInt q - (q.den : ℤ_[2]) := by rw [den_mul_ratToPadicInt hq]
      _ = (q.den : ℤ_[2]) * (ratToPadicInt q - 1) := by ring
      _ = (q.den : ℤ_[2]) * (2 * shift2 (ratToPadicInt q)) := by rw [two_mul_shift2_odd h2p]
      _ = 2 * ((q.den : ℤ_[2]) * shift2 (ratToPadicInt q)) := by ring

theorem isTwoLocal_shiftQ {q : ℚ} (hq : IsTwoLocal q) : IsTwoLocal (shiftQ q) :=
  (isTwoLocal_and_ratToPadicInt_shiftQ hq).1

theorem ratToPadicInt_shiftQ {q : ℚ} (hq : IsTwoLocal q) :
    ratToPadicInt (shiftQ q) = shift2 (ratToPadicInt q) :=
  (isTwoLocal_and_ratToPadicInt_shiftQ hq).2

theorem isTwoLocal_shiftQ_iter (k : ℕ) {q : ℚ} (hq : IsTwoLocal q) :
    IsTwoLocal ((shiftQ^[k]) q) := by
  induction k generalizing q with
  | zero => exact hq
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (isTwoLocal_shiftQ hq)

theorem ratToPadicInt_shiftQ_iter (k : ℕ) {q : ℚ} (hq : IsTwoLocal q) :
    ratToPadicInt ((shiftQ^[k]) q) = (shift2^[k]) (ratToPadicInt q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        ih (isTwoLocal_shiftQ hq), ratToPadicInt_shiftQ hq]

theorem compStepQ_natCast (n : ℕ) : compStepQ (n : ℚ) = (compStep n : ℚ) := by
  apply ratToPadicInt_injective (isTwoLocal_compStepQ (isTwoLocal_natCast n)) (isTwoLocal_natCast _)
  rw [ratToPadicInt_compStepQ (isTwoLocal_natCast n), ratToPadicInt_natCast,
      ratToPadicInt_natCast, compStep2_natCast]

theorem compStepQ_iter_natCast (k n : ℕ) : (compStepQ^[k]) (n : ℚ) = (compIter k n : ℚ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, compStepQ_natCast, ih, compIter_succ]

/-- **Unconditional `2`-Adic Rationality Criterion**:
`y : ℤ_[2]` is eventually periodic under `shift2` iff `y` lies in `ℤ_{(2)} ∩ ℚ`. -/
theorem shift2_eventuallyPeriodic_iff_isTwoLocal (y : ℤ_[2]) :
    (∃ m L : ℕ, 0 < L ∧ (shift2^[m + L]) y = (shift2^[m]) y) ↔
      ∃ q : ℚ, IsTwoLocal q ∧ ratToPadicInt q = y := by
  constructor
  · rintro ⟨m, L, hL, hper⟩
    let y' := (shift2^[m]) y
    have hper' : (shift2^[L]) y' = y' := by
      dsimp only [y']; rwa [← Function.iterate_add_apply, Nat.add_comm]
    have hrel := two_pow_mul_shift2_iter_add_appr y' L
    rw [hper'] at hrel
    have hy'_eq : (((2 : ℤ) ^ L - 1 : ℤ) : ℤ_[2]) * y' = (-(y'.appr L : ℤ) : ℤ_[2]) := by
      push_cast; linear_combination hrel
    have hodd_b : ((2 : ℤ) ^ L - 1) % 2 ≠ 0 := by
      have h2L : (2 : ℤ) ∣ (2 : ℤ) ^ L := dvd_pow_self 2 (by omega)
      omega
    rcases isTwoLocal_int_div_odd (a := -(y'.appr L : ℤ)) hodd_b with ⟨hloc', hmul'⟩
    have hy'_rat : y' = ratToPadicInt ((-(y'.appr L : ℤ) : ℚ) / (((2 : ℤ) ^ L - 1 : ℤ) : ℚ)) := by
      have hu : IsUnit (((2 : ℤ) ^ L - 1 : ℤ) : ℤ_[2]) := by
        rw [PadicInt.isUnit_iff, PadicInt.norm_intCast_eq_one_iff]
        have hpos : 0 < (2 : ℤ) ^ L - 1 := by
          have : (2 : ℤ) ≤ (2 : ℤ) ^ L := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL; exact_mod_cast this
          omega
        have hodd_nat : ((2 ^ L - 1 : ℕ) : ℤ) = (2 : ℤ) ^ L - 1 := by
          have : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
          rw [Nat.cast_sub this]; simp
        rw [← hodd_nat]
        have hcop : Nat.Coprime (2 ^ L - 1) 2 := by
          rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
          have : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
          have : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
          omega
        exact Nat.isCoprime_iff_coprime.mpr hcop
      exact mul_left_cancel₀ hu.ne_zero (hy'_eq.trans hmul'.symm)
    -- Lift from `y' = shift2^[m] y` back to `y = y.appr m + 2^m * y'`:
    have hy_rel := two_pow_mul_shift2_iter_add_appr y m
    let numZ : ℤ := (y.appr m : ℤ) * ((2 : ℤ) ^ L - 1) - (2 : ℤ) ^ m * (y'.appr L : ℤ)
    rcases isTwoLocal_int_div_odd (a := numZ) hodd_b with ⟨hloc, hmul⟩
    refine ⟨(numZ : ℚ) / (((2 : ℤ) ^ L - 1 : ℤ) : ℚ), hloc, ?_⟩
    have hu : IsUnit (((2 : ℤ) ^ L - 1 : ℤ) : ℤ_[2]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_intCast_eq_one_iff]
      have hodd_nat : ((2 ^ L - 1 : ℕ) : ℤ) = (2 : ℤ) ^ L - 1 := by
        have : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
        rw [Nat.cast_sub this]; simp
      rw [← hodd_nat]
      have hcop : Nat.Coprime (2 ^ L - 1) 2 := by
        rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
        have : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
        have : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
        omega
      exact Nat.isCoprime_iff_coprime.mpr hcop
    apply mul_left_cancel₀ hu.ne_zero
    rw [hmul]
    dsimp only [numZ]
    push_cast at hy'_eq ⊢
    calc
      ((y.appr m : ℤ_[2]) * ((2 : ℤ_[2]) ^ L - 1) - (2 : ℤ_[2]) ^ m * (y'.appr L : ℤ_[2]))
          = ((2 : ℤ_[2]) ^ L - 1) * (y.appr m : ℤ_[2]) +
              (2 : ℤ_[2]) ^ m * (-(y'.appr L : ℤ_[2])) := by ring
      _ = ((2 : ℤ_[2]) ^ L - 1) * (y.appr m : ℤ_[2]) +
            (2 : ℤ_[2]) ^ m * (((2 : ℤ_[2]) ^ L - 1) * y') := by rw [← hy'_eq]
      _ = ((2 : ℤ_[2]) ^ L - 1) * ((2 : ℤ_[2]) ^ m * y' + (y.appr m : ℤ_[2])) := by ring
      _ = ((2 : ℤ_[2]) ^ L - 1) * y := by rw [hy_rel]
  · rintro ⟨q, hq, rfl⟩
    -- All iterates `(shiftQ^[k]) q` have the same denominator divisor `d = q.den` and bounded numerator!
    set d : ℕ := q.den
    set B : ℕ := max q.num.natAbs d
    have hstep_bnd : ∀ r : ℚ, (∃ a : ℤ, a.natAbs ≤ B ∧ r = (a : ℚ) / (d : ℚ)) →
        ∃ a' : ℤ, a'.natAbs ≤ B ∧ shiftQ r = (a' : ℚ) / (d : ℚ) := by
      rintro r ⟨a, haB, rfl⟩
      have hd_odd : d % 2 = 1 := hq
      have hloc_r : IsTwoLocal ((a : ℚ) / (d : ℚ)) :=
        (isTwoLocal_int_div_odd (a := a) (b := (d : ℤ)) (by omega)).1
      have ha_par : ((a : ℚ) / (d : ℚ)).num % 2 = 0 ↔ a % 2 = 0 := by
        rw [← two_dvd_ratToPadicInt_iff hloc_r]
        have hmul := (isTwoLocal_int_div_odd (a := a) (b := (d : ℤ)) (by omega)).2
        push_cast at hmul
        have hd_unit : IsUnit (d : ℤ_[2]) := isUnit_odd_nat_padic hd_odd
        have hiff : (2 : ℤ_[2]) ∣ ratToPadicInt ((a : ℚ) / (d : ℚ)) ↔ (2 : ℤ_[2]) ∣ (a : ℤ_[2]) := by
          constructor
          · rintro ⟨c, hc⟩; refine ⟨(d : ℤ_[2]) * c, ?_⟩; rw [← hmul, hc]; ring
          · rintro ⟨c, hc⟩
            refine ⟨((hd_unit.unit)⁻¹ : ℤ_[2]ˣ) * c, ?_⟩
            apply mul_left_cancel₀ hd_unit.ne_zero
            rw [hmul, hc]
            have hspec : (hd_unit.unit : ℤ_[2]) = (d : ℤ_[2]) := hd_unit.unit_spec
            calc
              2 * c = (1 : ℤ_[2]) * (2 * c) := (one_mul _).symm
              _ = ((hd_unit.unit : ℤ_[2]) * ((hd_unit.unit)⁻¹ : ℤ_[2]ˣ)) * (2 * c) := by
                    congr 1; exact_mod_cast (Units.mul_inv hd_unit.unit).symm
              _ = (d : ℤ_[2]) * (2 * (((hd_unit.unit)⁻¹ : ℤ_[2]ˣ) * c)) := by rw [hspec]; ring
        rw [hiff]
        have h2 := PadicInt.pow_p_dvd_int_iff (p := 2) 1 a
        simp only [pow_one, Nat.cast_ofNat] at h2
        rw [h2]; omega
      by_cases he : a % 2 = 0
      · refine ⟨a / 2, by omega, ?_⟩
        unfold shiftQ
        simp only [ha_par.mpr he, ↓reduceIte]
        have h2a : (2 : ℤ) * (a / 2) = a := by omega
        have h2Q : (a : ℚ) = 2 * ((a / 2 : ℤ) : ℚ) := by exact_mod_cast h2a.symm
        rw [h2Q]; ring
      · refine ⟨(a - (d : ℤ)) / 2, by omega, ?_⟩
        unfold shiftQ
        simp only [mt ha_par.mp he, ↓reduceIte]
        have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have h2a : (2 : ℤ) * ((a - (d : ℤ)) / 2) = a - (d : ℤ) := by omega
        have h2Q : (a : ℚ) - (d : ℚ) = 2 * (((a - (d : ℤ)) / 2 : ℤ) : ℚ) := by exact_mod_cast h2a.symm
        field_simp [hd0]; linarith
    have hall : ∀ k : ℕ, ∃ a : ℤ, a.natAbs ≤ B ∧ (shiftQ^[k]) q = (a : ℚ) / (d : ℚ) := by
      intro k
      induction k with
      | zero => exact ⟨q.num, le_max_left _ _, (Rat.num_div_den q).symm⟩
      | succ k ih => rw [Function.iterate_succ_apply']; exact hstep_bnd _ ih
    -- Map `k : Fin (2 * B + 2)` to `Fin (2 * B + 1)` via `(a + B).toNat` and apply pigeonhole!
    let aFun (k : ℕ) : ℤ := Classical.choose (hall k)
    have haSpec (k : ℕ) : (aFun k).natAbs ≤ B ∧ (shiftQ^[k]) q = (aFun k : ℚ) / (d : ℚ) :=
      Classical.choose_spec (hall k)
    let g : Fin (2 * B + 2) → Fin (2 * B + 1) := fun k =>
      ⟨(aFun k.1 + (B : ℤ)).toNat, by have := (haSpec k.1).1; omega⟩
    have hlt : Fintype.card (Fin (2 * B + 1)) < Fintype.card (Fin (2 * B + 2)) := by simp
    rcases Fintype.exists_ne_map_eq_of_card_lt g hlt with ⟨i, j, hne, hgeq⟩
    have ha_eq : aFun i.1 = aFun j.1 := by
      have hval := congrArg Fin.val hgeq
      dsimp only [g] at hval
      have hi := (haSpec i.1).1
      have hj := (haSpec j.1).1
      omega
    have hq_eq : (shiftQ^[i.1]) q = (shiftQ^[j.1]) q := by
      rw [(haSpec i.1).2, (haSpec j.1).2, ha_eq]
    have hij_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · refine ⟨i.1, j.1 - i.1, by omega, ?_⟩
      rw [← ratToPadicInt_shiftQ_iter _ hq, ← ratToPadicInt_shiftQ_iter _ hq,
          Nat.add_sub_cancel' (le_of_lt hij), hq_eq]
    · refine ⟨j.1, i.1 - j.1, by omega, ?_⟩
      rw [← ratToPadicInt_shiftQ_iter _ hq, ← ratToPadicInt_shiftQ_iter _ hq,
          Nat.add_sub_cancel' (le_of_lt hji), hq_eq]

/-- Helper: `wordConstOfVec` matches the affine sum in `compStep2_iter_affine_padic`. -/
private theorem wordConstOfVec_eq_affine_sum {L : ℕ} (x : ℤ_[2]) :
    (wordConstOfVec (fun j : Fin L => decide (bit2 (Phi x) j.1 = 1)) : ℤ_[2]) =
      ∑ j ∈ Finset.range L,
        if bit2 (Phi x) j = 1 then
          (3 : ℤ_[2]) ^ (oddCount2 (Phi x) L - oddCount2 (Phi x) j - 1) * (2 : ℤ_[2]) ^ j
        else 0 := by
  unfold wordConstOfVec
  rw [Nat.cast_sum]
  conv_rhs => rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro j _
  simp only [decide_eq_true_eq]
  split_ifs with h1
  · push_cast; congr 2
    have hcard_eq : (Finset.univ.filter (fun t : Fin L => j.1 < t.1 ∧ bit2 (Phi x) t.1 = 1)).card =
        ∑ t ∈ Finset.Ico (j.1 + 1) L, bit2 (Phi x) t := by
      have hbij : (Finset.univ.filter (fun t : Fin L => j.1 < t.1 ∧ bit2 (Phi x) t.1 = 1)).image Fin.val =
          (Finset.Ico (j.1 + 1) L).filter (fun t => bit2 (Phi x) t = 1) := by
        ext t
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        constructor
        · rintro ⟨a, ⟨hja, ha1⟩, rfl⟩; exact ⟨⟨hja, a.2⟩, ha1⟩
        · rintro ⟨⟨hjt, htL⟩, ht1⟩; exact ⟨⟨t, htL⟩, ⟨hjt, ht1⟩, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_filter]
      apply Finset.sum_congr rfl; intro t _
      rcases bit2_eq_zero_or_one (Phi x) t with h0 | h1' <;> simp [*]
    rw [hcard_eq]
    unfold oddCount2
    have hsplit : ∑ t ∈ Finset.range (j.1 + 1), bit2 (Phi x) t + ∑ t ∈ Finset.Ico (j.1 + 1) L, bit2 (Phi x) t =
        ∑ t ∈ Finset.range L, bit2 (Phi x) t :=
      Finset.sum_range_add_sum_Ico (bit2 (Phi x)) j.2
    rw [Finset.sum_range_succ, h1] at hsplit
    omega
  · simp

private theorem vecOddCount_eq_oddCount2 {L : ℕ} (y : ℤ_[2]) :
    vecOddCount (fun j : Fin L => decide (bit2 y j.1 = 1)) = oddCount2 y L := by
  unfold vecOddCount oddCount2
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun j => if decide (bit2 y j = 1) = true then 1 else 0)]
  apply Finset.sum_congr rfl; intro j _
  rcases bit2_eq_zero_or_one y j with h0 | h1 <;> simp [*]

/-- **Exact Rational `ℤ_{(2)}`-Cycle Bijection**:
every nonempty binary word `w : Fin L → Bool` (`L ≥ 1`) corresponds bijectively to the unique
`2`-local rational cycle point `q_w = c_w / (2^L - 3^k)` of `(compStepQ^[L]) q = q`, with
`Phi (ratToPadicInt q_w) = -packBits L w / (2^L - 1)`! -/
theorem rational_cycle_bijection {L : ℕ} (hL : 0 < L) :
    (∀ w : Fin L → Bool,
      let y_w : ℤ_[2] := ratToPadicInt (-(packBits L w : ℚ) / ((2 : ℚ) ^ L - 1))
      let q_w : ℚ := rationalCyclePoint w
      IsTwoLocal q_w ∧
      (shift2^[L]) y_w = y_w ∧
      (∀ j : Fin L, bit2 y_w j.1 = if w j then 1 else 0) ∧
      Psi y_w = ratToPadicInt q_w ∧
      (compStepQ^[L]) q_w = q_w) ∧
    (∀ q : ℚ, IsTwoLocal q → (compStepQ^[L]) q = q →
      let w : Fin L → Bool := fun j => decide (bit2 (Phi (ratToPadicInt q)) j.1 = 1)
      q = rationalCyclePoint w ∧
      Phi (ratToPadicInt q) = ratToPadicInt (-(packBits L w : ℚ) / ((2 : ℚ) ^ L - 1))) := by
  have hodd_2L1 : ((2 : ℤ) ^ L - 1) % 2 ≠ 0 := by
    have : (2 : ℤ) ∣ (2 : ℤ) ^ L := dvd_pow_self 2 (by omega)
    omega
  have hu_2L1 : IsUnit (((2 : ℤ) ^ L - 1 : ℤ) : ℤ_[2]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_intCast_eq_one_iff]
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    have hcast : ((2 ^ L - 1 : ℕ) : ℤ) = (2 : ℤ) ^ L - 1 := by rw [Nat.cast_sub h1]; simp
    rw [← hcast]
    have hcop : Nat.Coprime (2 ^ L - 1) 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      have : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega); omega
    exact Nat.isCoprime_iff_coprime.mpr hcop
  constructor
  · intro w
    dsimp only
    let N_w : ℕ := packBits L w
    let y_w : ℤ_[2] := ratToPadicInt (-(N_w : ℚ) / ((2 : ℚ) ^ L - 1))
    let q_w : ℚ := rationalCyclePoint w
    have hrat_y : (-(N_w : ℚ) / ((2 : ℚ) ^ L - 1)) = ((-(N_w : ℤ) : ℚ) / (((2 : ℤ) ^ L - 1 : ℤ) : ℚ)) := by
      push_cast; rfl
    have hy_mul : (((2 : ℤ) ^ L - 1 : ℤ) : ℤ_[2]) * y_w = (-(N_w : ℤ) : ℤ_[2]) := by
      dsimp only [y_w]; rw [hrat_y]; exact (isTwoLocal_int_div_odd hodd_2L1).2
    -- Show `y_w.appr L = N_w` and `(shift2^[L]) y_w = y_w`:
    have hy_mod : (2 : ℤ_[2]) ^ L ∣ (y_w - (N_w : ℤ_[2])) := by
      refine ⟨y_w, ?_⟩
      have h1 : ((2 : ℤ_[2]) ^ L - 1) * y_w = -(N_w : ℤ_[2]) := by simpa using hy_mul
      linear_combination -h1
    have hy_appr : y_w.appr L = N_w := by
      have h1 := two_pow_dvd_iff_toZModPow.mp hy_mod
      rw [toZModPow_appr, map_natCast] at h1
      have hm := (ZMod.natCast_eq_natCast_iff' (y_w.appr L) N_w (2 ^ L)).mp h1
      rw [Nat.mod_eq_of_lt (PadicInt.appr_lt y_w L), Nat.mod_eq_of_lt (packBits_lt L w)] at hm
      exact hm
    have hshift_y : (shift2^[L]) y_w = y_w := by
      have hrel := two_pow_mul_shift2_iter_add_appr y_w L
      rw [hy_appr] at hrel
      have h1 : ((2 : ℤ_[2]) ^ L - 1) * y_w = -(N_w : ℤ_[2]) := by simpa using hy_mul
      have h2 : (2 : ℤ_[2]) ^ L * ((shift2^[L]) y_w - y_w) = 0 := by linear_combination hrel - h1
      have h2L_ne : (2 : ℤ_[2]) ^ L ≠ 0 := pow_ne_zero L two_ne_zero_padic
      exact sub_eq_zero.mp (mul_left_cancel₀ h2L_ne (by simpa using h2))
    have hbits_y : ∀ j : Fin L, bit2 y_w j.1 = if w j then 1 else 0 := by
      have hpack2 : packBits L (fun j : Fin L => decide (bit2 y_w j.1 = 1)) = packBits L w := by
        change packBits L (fun j : Fin L => decide (bit2 y_w j.1 = 1)) = N_w
        rw [← hy_appr, appr_eq_sum_bit2 y_w L]
        unfold packBits
        rw [Fin.sum_univ_eq_sum_range (fun j => (if decide (bit2 y_w j = 1) = true then 1 else 0) * 2 ^ j)]
        apply Finset.sum_congr rfl; intro j _
        rcases bit2_eq_zero_or_one y_w j with h0 | h1 <;> simp [*]
      have hvec := packBits_injective L hpack2
      intro j
      have hj := congrFun hvec j
      cases hwj : w j
      · simp only [hwj, Bool.false_eq_true, ↓reduceIte] at hj ⊢
        rcases bit2_eq_zero_or_one y_w j.1 with h0 | h1
        · exact h0
        · simp [h1] at hj
      · simp only [hwj, ↓reduceIte] at hj ⊢
        exact of_decide_eq_true hj
    -- Show `IsTwoLocal q_w`, `Psi y_w = ratToPadicInt q_w`, and `(compStepQ^[L]) q_w = q_w`:
    let k := vecOddCount w
    have hodd_den : ((2 : ℤ) ^ L - (3 : ℤ) ^ k) % 2 ≠ 0 := by
      have h2L : (2 : ℤ) ∣ (2 : ℤ) ^ L := dvd_pow_self 2 (by omega)
      have h3odd : (3 : ℤ) ^ k % 2 = 1 := by
        have : 3 ^ k % 2 = 1 := by
          induction k with
          | zero => rfl
          | succ m ih => rw [pow_succ]; omega
        exact_mod_cast this
      omega
    have hqw_eq : q_w = ((wordConstOfVec w : ℤ) : ℚ) / (((2 : ℤ) ^ L - (3 : ℤ) ^ k : ℤ) : ℚ) := by
      dsimp only [q_w, rationalCyclePoint, k]; push_cast; rfl
    rcases isTwoLocal_int_div_odd (a := (wordConstOfVec w : ℤ)) hodd_den with ⟨hloc_q, hmul_q⟩
    rw [← hqw_eq] at hloc_q hmul_q
    have hcomp_psi : (compStep2^[L]) (Psi y_w) = Psi y_w := by
      apply Phi_bijective.1
      rw [Phi_compStep2_iter, Phi_Psi, hshift_y]
    have haff := compStep2_iter_affine_padic (Psi y_w) L
    rw [hcomp_psi, Phi_Psi] at haff
    have hw_eq : (fun j : Fin L => decide (bit2 (Phi (Psi y_w)) j.1 = 1)) = w := by
      funext j; rw [Phi_Psi, hbits_y j]; cases w j <;> rfl
    have hconst_eq : (wordConstOfVec w : ℤ_[2]) =
        ∑ j ∈ Finset.range L,
          if bit2 y_w j = 1 then
            (3 : ℤ_[2]) ^ (oddCount2 y_w L - oddCount2 y_w j - 1) * (2 : ℤ_[2]) ^ j
          else 0 := by
      have h1 := wordConstOfVec_eq_affine_sum (L := L) (Psi y_w)
      rw [hw_eq, Phi_Psi] at h1
      exact h1
    have hcnt_eq : oddCount2 y_w L = k := by
      have h1 := vecOddCount_eq_oddCount2 (L := L) y_w
      rw [show (fun j : Fin L => decide (bit2 y_w j.1 = 1)) = w by
        funext j; rw [hbits_y j]; cases w j <;> rfl] at h1
      exact h1.symm
    rw [← hconst_eq, hcnt_eq] at haff
    have hpsi_mul : (((2 : ℤ) ^ L - (3 : ℤ) ^ k : ℤ) : ℤ_[2]) * Psi y_w = ((wordConstOfVec w : ℤ) : ℤ_[2]) := by
      push_cast; linear_combination haff
    have hu_den : IsUnit (((2 : ℤ) ^ L - (3 : ℤ) ^ k : ℤ) : ℤ_[2]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_intCast_eq_one_iff, Int.isCoprime_iff_gcd_eq_one]
      have h2not : ¬ (2 : ℤ) ∣ ((2 : ℤ) ^ L - (3 : ℤ) ^ k) := by omega
      have hnat : ¬ 2 ∣ ((2 : ℤ) ^ L - (3 : ℤ) ^ k).natAbs := by
        intro h; exact h2not (Int.ofNat_dvd_left.mpr h)
      have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr hnat
      simpa [Int.gcd, Nat.gcd_comm] using hcop
    have hpsi_eq : Psi y_w = ratToPadicInt q_w :=
      mul_left_cancel₀ hu_den.ne_zero (hpsi_mul.trans hmul_q.symm)
    have hper_q : (compStepQ^[L]) q_w = q_w := by
      apply ratToPadicInt_injective (isTwoLocal_compStepQ_iter L hloc_q) hloc_q
      rw [ratToPadicInt_compStepQ_iter L hloc_q, ← hpsi_eq, hcomp_psi]
    exact ⟨hloc_q, hshift_y, hbits_y, hpsi_eq, hper_q⟩
  · intro q hq hper
    dsimp only
    let x : ℤ_[2] := ratToPadicInt q
    let y : ℤ_[2] := Phi x
    let w : Fin L → Bool := fun j => decide (bit2 y j.1 = 1)
    have hper_x : (compStep2^[L]) x = x := by
      dsimp only [x]; rw [← ratToPadicInt_compStepQ_iter L hq, hper]
    have hper_y : (shift2^[L]) y = y := by
      dsimp only [y]; rw [← Phi_compStep2_iter, hper_x]
    -- Show `y = ratToPadicInt (-packBits L w / (2^L - 1))`:
    have hy_pack : y.appr L = packBits L w := by
      rw [appr_eq_sum_bit2 y L]; unfold packBits
      rw [Fin.sum_univ_eq_sum_range (fun j => (if decide (bit2 y j = 1) = true then 1 else 0) * 2 ^ j)]
      apply Finset.sum_congr rfl; intro j _
      rcases bit2_eq_zero_or_one y j with h0 | h1 <;> simp [*]
    have hrel := two_pow_mul_shift2_iter_add_appr y L
    rw [hper_y, hy_pack] at hrel
    have hy_mul : (((2 : ℤ) ^ L - 1 : ℤ) : ℤ_[2]) * y = (-(packBits L w : ℤ) : ℤ_[2]) := by
      push_cast; linear_combination hrel
    have hrat_y : (((-(packBits L w : ℤ) : ℤ) : ℚ) / (((2 : ℤ) ^ L - 1 : ℤ) : ℚ)) =
        (-(packBits L w : ℚ) / ((2 : ℚ) ^ L - 1)) := by push_cast; rfl
    have hy_eq : y = ratToPadicInt (-(packBits L w : ℚ) / ((2 : ℚ) ^ L - 1)) := by
      apply mul_left_cancel₀ hu_2L1.ne_zero
      have hmul_y := (isTwoLocal_int_div_odd (a := -(packBits L w : ℤ)) hodd_2L1).2
      rw [hrat_y] at hmul_y
      exact hy_mul.trans hmul_y.symm
    -- Show `q = rationalCyclePoint w` via `compStep2_iter_affine_padic`:
    have haff := compStep2_iter_affine_padic x L
    rw [hper_x, ← wordConstOfVec_eq_affine_sum (L := L) x] at haff
    have hcnt : oddCount2 y L = vecOddCount w := (vecOddCount_eq_oddCount2 (L := L) y).symm
    change (2 : ℤ_[2]) ^ L * x = (3 : ℤ_[2]) ^ oddCount2 y L * x + (wordConstOfVec w : ℤ_[2]) at haff
    rw [hcnt] at haff
    have hodd_den : ((2 : ℤ) ^ L - (3 : ℤ) ^ (vecOddCount w)) % 2 ≠ 0 := by
      have h2L : (2 : ℤ) ∣ (2 : ℤ) ^ L := dvd_pow_self 2 (by omega)
      have h3odd : (3 : ℤ) ^ (vecOddCount w) % 2 = 1 := by
        have : 3 ^ (vecOddCount w) % 2 = 1 := by
          induction vecOddCount w with
          | zero => rfl
          | succ m ih => rw [pow_succ]; omega
        exact_mod_cast this
      omega
    have hu_den : IsUnit (((2 : ℤ) ^ L - (3 : ℤ) ^ (vecOddCount w) : ℤ) : ℤ_[2]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_intCast_eq_one_iff, Int.isCoprime_iff_gcd_eq_one]
      have h2not : ¬ (2 : ℤ) ∣ ((2 : ℤ) ^ L - (3 : ℤ) ^ (vecOddCount w)) := by omega
      have hnat : ¬ 2 ∣ ((2 : ℤ) ^ L - (3 : ℤ) ^ (vecOddCount w)).natAbs := by
        intro h; exact h2not (Int.ofNat_dvd_left.mpr h)
      have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr hnat
      simpa [Int.gcd, Nat.gcd_comm] using hcop
    have hqw_eq : rationalCyclePoint w =
        ((wordConstOfVec w : ℤ) : ℚ) / (((2 : ℤ) ^ L - (3 : ℤ) ^ (vecOddCount w) : ℤ) : ℚ) := by
      unfold rationalCyclePoint; push_cast; rfl
    rcases isTwoLocal_int_div_odd (a := (wordConstOfVec w : ℤ)) hodd_den with ⟨hloc_qw, hmul_qw⟩
    rw [← hqw_eq] at hloc_qw hmul_qw
    have hx_eq : x = ratToPadicInt (rationalCyclePoint w) := by
      apply mul_left_cancel₀ hu_den.ne_zero
      rw [hmul_qw]; push_cast; linear_combination haff
    exact ⟨ratToPadicInt_injective hq hloc_qw hx_eq, hy_eq⟩

/-- **Unconditional Inclusion `Psi (ℤ_{(2)} ∩ ℚ) ⊆ ℤ_{(2)} ∩ ℚ`**:
every `2`-local rational `y` maps under `Psi` to an eventually periodic `2`-local rational `q'`. -/
theorem Psi_maps_twoLocal_to_twoLocal {q : ℚ} (hq : IsTwoLocal q) :
    ∃ q' : ℚ, IsTwoLocal q' ∧ Psi (ratToPadicInt q) = ratToPadicInt q' ∧
      ∃ m L : ℕ, 0 < L ∧ (compStepQ^[m + L]) q' = (compStepQ^[m]) q' := by
  let y := ratToPadicInt q
  rcases (shift2_eventuallyPeriodic_iff_isTwoLocal y).mpr ⟨q, hq, rfl⟩ with ⟨m, L, hL, hper⟩
  let y' := (shift2^[m]) y
  let w : Fin L → Bool := fun j => decide (bit2 y' j.1 = 1)
  have hper' : (shift2^[L]) y' = y' := by
    dsimp only [y']; rwa [← Function.iterate_add_apply, Nat.add_comm]
  have hy'_eq : y' = ratToPadicInt (-(packBits L w : ℚ) / ((2 : ℚ) ^ L - 1)) := by
    have hy_pack : y'.appr L = packBits L w := by
      rw [appr_eq_sum_bit2 y' L]; unfold packBits
      rw [Fin.sum_univ_eq_sum_range (fun j => (if decide (bit2 y' j = 1) = true then 1 else 0) * 2 ^ j)]
      apply Finset.sum_congr rfl; intro j _
      rcases bit2_eq_zero_or_one y' j with h0 | h1 <;> simp [*]
    have hrel := two_pow_mul_shift2_iter_add_appr y' L
    rw [hper', hy_pack] at hrel
    have hodd_2L1 : ((2 : ℤ) ^ L - 1) % 2 ≠ 0 := by
      have : (2 : ℤ) ∣ (2 : ℤ) ^ L := dvd_pow_self 2 (by omega); omega
    have hu_2L1 : IsUnit (((2 : ℤ) ^ L - 1 : ℤ) : ℤ_[2]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_intCast_eq_one_iff]
      have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
      have hcast : ((2 ^ L - 1 : ℕ) : ℤ) = (2 : ℤ) ^ L - 1 := by rw [Nat.cast_sub h1]; simp
      rw [← hcast]
      have hcop : Nat.Coprime (2 ^ L - 1) 2 := by
        rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
        have : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega); omega
      exact Nat.isCoprime_iff_coprime.mpr hcop
    have hrat_y : (((-(packBits L w : ℤ) : ℤ) : ℚ) / (((2 : ℤ) ^ L - 1 : ℤ) : ℚ)) =
        (-(packBits L w : ℚ) / ((2 : ℚ) ^ L - 1)) := by push_cast; rfl
    apply mul_left_cancel₀ hu_2L1.ne_zero
    have hmul_y := (isTwoLocal_int_div_odd (a := -(packBits L w : ℤ)) hodd_2L1).2
    rw [hrat_y] at hmul_y
    rw [hmul_y]; push_cast; linear_combination hrel
  rcases (rational_cycle_bijection hL).1 w with ⟨hloc_qw, _, _, hpsi_qw, _⟩
  rw [← hy'_eq] at hpsi_qw
  -- Pull back `x' = Psi y' = compStep2^[m] (Psi y)` to `x = Psi y` via `compStep2_iter_affine_padic`:
  have hx'_eq : (compStep2^[m]) (Psi y) = ratToPadicInt (rationalCyclePoint w) := by
    rw [← hpsi_qw]; apply Phi_bijective.1; rw [Phi_compStep2_iter, Phi_Psi, Phi_Psi]
  have haff := compStep2_iter_affine_padic (Psi y) m
  rw [hx'_eq, Phi_Psi] at haff
  let w_pre : Fin m → Bool := fun j => decide (bit2 y j.1 = 1)
  have hconst_pre : (wordConstOfVec w_pre : ℤ_[2]) =
      ∑ j ∈ Finset.range m,
        if bit2 y j = 1 then
          (3 : ℤ_[2]) ^ (oddCount2 y m - oddCount2 y j - 1) * (2 : ℤ_[2]) ^ j
        else 0 := by
    have h1 := wordConstOfVec_eq_affine_sum (L := m) (Psi y)
    rw [Phi_Psi] at h1; exact h1
  rw [← hconst_pre] at haff
  let s_m := oddCount2 y m
  let q_w := rationalCyclePoint w
  -- Solve `3^s_m * x = 2^m * q_w - c_pre` as a 2-local rational `(2^m * q_w.num - c_pre * q_w.den) / (3^s_m * q_w.den)`:
  let numZ : ℤ := (2 : ℤ) ^ m * q_w.num - (wordConstOfVec w_pre : ℤ) * (q_w.den : ℤ)
  let denZ : ℤ := (3 : ℤ) ^ s_m * (q_w.den : ℤ)
  have h3odd : (3 : ℤ) ^ s_m % 2 = 1 := by
    have : 3 ^ s_m % 2 = 1 := by
      induction s_m with
      | zero => rfl
      | succ t ih => rw [pow_succ]; omega
    exact_mod_cast this
  have hden_odd : denZ % 2 ≠ 0 := by
    dsimp only [denZ, q_w]
    have hd : ((rationalCyclePoint w).den : ℤ) % 2 = 1 := by
      unfold IsTwoLocal at hloc_qw; exact_mod_cast hloc_qw
    have hmul : ((3 : ℤ) ^ s_m * ((rationalCyclePoint w).den : ℤ)) % 2 = 1 := by
      rw [Int.mul_emod, h3odd, hd]; norm_num
    omega
  rcases isTwoLocal_int_div_odd (a := numZ) hden_odd with ⟨hloc_q', hmul_q'⟩
  let q' : ℚ := (numZ : ℚ) / (denZ : ℚ)
  have hpsi_eq : Psi y = ratToPadicInt q' := by
    have hu_den : IsUnit (denZ : ℤ_[2]) := by
      dsimp only [denZ]; push_cast
      exact (isUnit_three_padic.pow s_m).mul (isUnit_odd_nat_padic hloc_qw)
    apply mul_left_cancel₀ hu_den.ne_zero
    rw [show (denZ : ℤ_[2]) * ratToPadicInt q' = (numZ : ℤ_[2]) from hmul_q']
    dsimp only [denZ, numZ]; push_cast
    calc
      (3 : ℤ_[2]) ^ s_m * (q_w.den : ℤ_[2]) * Psi y
          = (q_w.den : ℤ_[2]) * ((3 : ℤ_[2]) ^ s_m * Psi y) := by ring
      _ = (q_w.den : ℤ_[2]) * ((2 : ℤ_[2]) ^ m * ratToPadicInt q_w - (wordConstOfVec w_pre : ℤ_[2])) := by
            linear_combination (q_w.den : ℤ_[2]) * (-haff)
      _ = (2 : ℤ_[2]) ^ m * ((q_w.den : ℤ_[2]) * ratToPadicInt q_w) -
            (wordConstOfVec w_pre : ℤ_[2]) * (q_w.den : ℤ_[2]) := by ring
      _ = (2 : ℤ_[2]) ^ m * (q_w.num : ℤ_[2]) - (wordConstOfVec w_pre : ℤ_[2]) * (q_w.den : ℤ_[2]) := by
            rw [den_mul_ratToPadicInt hloc_qw]
  have hper_q' : (compStepQ^[m + L]) q' = (compStepQ^[m]) q' := by
    apply ratToPadicInt_injective (isTwoLocal_compStepQ_iter (m + L) hloc_q')
      (isTwoLocal_compStepQ_iter m hloc_q')
    rw [ratToPadicInt_compStepQ_iter (m + L) hloc_q', ratToPadicInt_compStepQ_iter m hloc_q', ← hpsi_eq]
    apply Phi_bijective.1
    rw [Phi_compStep2_iter, Phi_compStep2_iter, Phi_Psi, hper]
  exact ⟨q', hloc_q', hpsi_eq, m, L, hL, hper_q'⟩

/-- **Lagarias–Bernstein Rational Periodicity Equivalence**:
`Phi` maps `ℤ_{(2)} ∩ ℚ` into itself iff every `2`-local rational has an eventually periodic `compStepQ`-orbit. -/
theorem lagarias_bernstein_rational_periodicity_iff :
    (∀ q : ℚ, IsTwoLocal q → ∃ q' : ℚ, IsTwoLocal q' ∧ Phi (ratToPadicInt q) = ratToPadicInt q') ↔
      (∀ q : ℚ, IsTwoLocal q → ∃ m L : ℕ, 0 < L ∧ (compStepQ^[m + L]) q = (compStepQ^[m]) q) := by
  constructor
  · intro h q hq
    rcases h q hq with ⟨q', hq', hphi⟩
    rcases (shift2_eventuallyPeriodic_iff_isTwoLocal (Phi (ratToPadicInt q))).mpr ⟨q', hq', hphi.symm⟩ with
      ⟨m, L, hL, hper⟩
    refine ⟨m, L, hL, ?_⟩
    apply ratToPadicInt_injective (isTwoLocal_compStepQ_iter (m + L) hq) (isTwoLocal_compStepQ_iter m hq)
    rw [ratToPadicInt_compStepQ_iter (m + L) hq, ratToPadicInt_compStepQ_iter m hq]
    apply Phi_bijective.1
    rw [Phi_compStep2_iter, Phi_compStep2_iter, hper]
  · intro h q hq
    rcases h q hq with ⟨m, L, hL, hper⟩
    have hshift : (shift2^[m + L]) (Phi (ratToPadicInt q)) = (shift2^[m]) (Phi (ratToPadicInt q)) := by
      rw [← Phi_compStep2_iter, ← Phi_compStep2_iter,
          ← ratToPadicInt_compStepQ_iter (m + L) hq, ← ratToPadicInt_compStepQ_iter m hq, hper]
    rcases (shift2_eventuallyPeriodic_iff_isTwoLocal (Phi (ratToPadicInt q))).mp ⟨m, L, hL, hshift⟩ with
      ⟨q', hq', hq'eq⟩
    exact ⟨q', hq', hq'eq.symm⟩

/-- **Bounded-Orbit Equivalence on `ℕ_{>0}`**:
`Phi (n : ℤ_[2])` is a `2`-local rational for every `n > 0` iff every positive natural has a bounded Collatz orbit! -/
theorem Phi_nat_isTwoLocal_iff_bounded :
    (∀ n : ℕ, 0 < n → ∃ q : ℚ, IsTwoLocal q ∧ Phi (n : ℤ_[2]) = ratToPadicInt q) ↔
      (∀ n : ℕ, 0 < n → IsBoundedOrbit n) := by
  constructor
  · intro h n hn
    rcases h n hn with ⟨q, hq, hphi⟩
    rcases (shift2_eventuallyPeriodic_iff_isTwoLocal (Phi (n : ℤ_[2]))).mpr ⟨q, hq, hphi.symm⟩ with
      ⟨m, L, hL, hper⟩
    have hcomp_per : compIter (m + L) n = compIter m n := by
      have hpad : (compIter (m + L) n : ℤ_[2]) = (compIter m n : ℤ_[2]) := by
        rw [← compStep2_iter_natCast, ← compStep2_iter_natCast]
        apply Phi_bijective.1
        rw [Phi_compStep2_iter, Phi_compStep2_iter, hper]
      exact_mod_cast hpad
    -- Periodicity of `compIter` implies `collatzIter` is eventually periodic and hence bounded!
    have hcol_per : ∃ m' p' : ℕ, 0 < p' ∧ collatzIter p' (collatzIter m' n) = collatzIter m' n := by
      let m' := m + compOddCount m n
      have hstep : collatzIter m' n = compIter m n := collatzIter_compIter m n
      let p' := L + compOddCount L (compIter m n)
      have hp' : 0 < p' := by dsimp only [p']; omega
      refine ⟨m', p', hp', ?_⟩
      rw [hstep, collatzIter_compIter, ← compIter_add, Nat.add_comm, hcomp_per]
    rcases hcol_per with ⟨m', p', hp', hcyc⟩
    -- Bounded prefix up to `m' + p'` bounds all iterates!
    let B := (Finset.range (m' + p')).sup (fun k => collatzIter k n)
    refine ⟨B, fun k => ?_⟩
    by_cases hkm : k < m'
    · exact Finset.le_sup (f := fun j => collatzIter j n) (Finset.mem_range.mpr (by omega))
    · have hkm' : m' ≤ k := by omega
      have hmul : ∀ t : ℕ, collatzIter (t * p') (collatzIter m' n) = collatzIter m' n := by
        intro t
        induction t with
        | zero => simp
        | succ t ih => rw [Nat.succ_mul, Nat.add_comm, collatzIter_add, ih, hcyc]
      have hdiv : k = m' + ((k - m') % p' + ((k - m') / p') * p') := by
        have := Nat.div_add_mod (k - m') p'; rw [Nat.mul_comm] at this; omega
      have heq : collatzIter k n = collatzIter (m' + (k - m') % p') n := by
        conv_lhs => rw [hdiv, show m' + ((k - m') % p' + (k - m') / p' * p') =
            (k - m') % p' + ((k - m') / p' * p' + m') by omega,
          collatzIter_add, collatzIter_add, hmul, ← collatzIter_add, Nat.add_comm]
      rw [heq]
      exact Finset.le_sup (f := fun j => collatzIter j n)
        (Finset.mem_range.mpr (by have := Nat.mod_lt (k - m') hp'; omega))
  · intro h n hn
    have hevp := isEventuallyPeriodic_of_isBoundedOrbit (h n hn)
    rcases hevp with ⟨m, p, hp, hcyc⟩
    -- Build a `compIter` periodicity from `collatzIter` boundedness (since `compIter k n = collatzIter (k + ...) n ≤ B`)!
    rcases h n hn with ⟨B, hB⟩
    have hcomp_bnd : ∀ k : ℕ, compIter k n ≤ B := fun k => by
      rw [← collatzIter_compIter]; exact hB _
    rcases eventually_periodic_of_bounded compStep n ⟨B, hcomp_bnd⟩ with ⟨m', L, hL, hper⟩
    have hshift : (shift2^[m' + L]) (Phi (n : ℤ_[2])) = (shift2^[m']) (Phi (n : ℤ_[2])) := by
      rw [← Phi_compStep2_iter, ← Phi_compStep2_iter, compStep2_iter_natCast, compStep2_iter_natCast]
      congr 1
      have : compIter (m' + L) n = compIter m' n := by
        rw [Nat.add_comm, compIter_add]; exact hper
      exact_mod_cast this
    rcases (shift2_eventuallyPeriodic_iff_isTwoLocal (Phi (n : ℤ_[2]))).mp ⟨m', L, hL, hshift⟩ with
      ⟨q, hq, hqeq⟩
    exact ⟨q, hq, hqeq.symm⟩

/-- **No-Nontrivial-Cycles Rational-Word Equivalence**:
there are no nontrivial Collatz cycles iff no nonempty binary word `w` has `rationalCyclePoint w = n ∈ ℕ \ {0, 1, 2}`! -/
theorem noNontrivialCycles_iff_rational_cycle_words :
    (∀ n : ℕ, 0 < n → ¬ ReachesNontrivialCycle n) ↔
      (∀ L : ℕ, 0 < L → ∀ w : Fin L → Bool, ∀ n : ℕ, 0 < n →
        rationalCyclePoint w = (n : ℚ) → n = 1 ∨ n = 2) := by
  constructor
  · intro hno L hL w n hn hqw
    rcases (rational_cycle_bijection hL).1 w with ⟨_, _, _, _, hper⟩
    rw [hqw, compStepQ_iter_natCast] at hper
    have hnat : compIter L n = n := by exact_mod_cast hper
    have hcol_per : IsPeriodic n := by
      refine ⟨L + compOddCount L n, by omega, ?_⟩
      rw [collatzIter_compIter, hnat]
    have hreach : ReachesOne n := by
      by_contra hnr
      exact hno n hn ⟨0, hcol_per, hnr⟩
    rcases (isPeriodic_reachesOne_iff hcol_per).mp hreach with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · -- Wait: `n = 4` has `compIter L 4 = 4` impossible (`4 → 2 → 1 → 2 → 1`), check!
      exfalso
      have h4_le2 : ∀ k ≥ 1, compIter k 4 ≤ 2 := by
        intro k hk
        cases k with
        | zero => omega
        | succ k =>
          rw [compIter_succ, show compStep 4 = 2 by rfl]
          induction k with
          | zero => simp
          | succ t ih =>
            rw [compIter_succ']
            have hcases : compIter t 2 = 0 ∨ compIter t 2 = 1 ∨ compIter t 2 = 2 := by omega
            rcases hcases with h0 | h1 | h2
            · rw [h0]; decide
            · rw [h1]; decide
            · rw [h2]; decide
      have := h4_le2 L hL
      omega
  · intro hwords n hn hnc
    rcases hnc with ⟨m, hper, hnr⟩
    set a := collatzIter m n
    have ha_pos : 0 < a := collatzIter_pos hn m
    have ha_bnd : IsBoundedOrbit a := by
      rcases hper with ⟨p, hp, hcyc⟩
      let B := (Finset.range p).sup (fun k => collatzIter k a)
      refine ⟨B, fun k => ?_⟩
      have hmul : ∀ t : ℕ, collatzIter (t * p) a = a := by
        intro t; induction t with | zero => simp | succ t ih => rw [Nat.succ_mul, Nat.add_comm, collatzIter_add, ih, hcyc]
      have hdiv : k = k % p + (k / p) * p := by have := Nat.div_add_mod k p; rw [Nat.mul_comm] at this; omega
      have heq : collatzIter k a = collatzIter (k % p) a := by
        conv_lhs => rw [hdiv, collatzIter_add, hmul]
      rw [heq]
      exact Finset.le_sup (f := fun j => collatzIter j a) (Finset.mem_range.mpr (Nat.mod_lt k hp))
    rcases ha_bnd with ⟨B, hB⟩
    have hcomp_bnd : ∀ k, compIter k a ≤ B := fun k => by rw [← collatzIter_compIter]; exact hB _
    rcases eventually_periodic_of_bounded compStep a ⟨B, hcomp_bnd⟩ with ⟨r, L, hL, hcycL⟩
    let b := compIter r a
    have hb_pos : 0 < b := by
      dsimp only [b]; rw [← collatzIter_compIter]; exact collatzIter_pos ha_pos _
    have hper_bQ : (compStepQ^[L]) (b : ℚ) = (b : ℚ) := by
      rw [compStepQ_iter_natCast]; exact_mod_cast hcycL
    rcases (rational_cycle_bijection hL).2 (b : ℚ) (isTwoLocal_natCast b) hper_bQ with ⟨hqw, _⟩
    have hb12 := hwords L hL _ b hb_pos hqw.symm
    have hb_reach : ReachesOne b := by
      rcases hb12 with h1 | h2
      · rw [h1]; exact reachesOne_one
      · rw [h2]; exact ⟨1, rfl⟩
    have ha_reach : ReachesOne a := by
      have : collatzIter (r + compOddCount r a) a = b := collatzIter_compIter r a
      exact reachesOne_of_collatzIter (this.symm ▸ hb_reach)
    exact hnr ha_reach

end RationalCycles

/-!
## 3. Quantitative `2`-Adic Nowhere-Differentiability of Both `Phi` and `Psi`
-/

section NowhereDifferentiable

/-- Exact 2-adic Terras shift identity on `ℤ_[2]`:
`(compStep2^[n]) (x + 2^n * m) = (compStep2^[n]) x + 3^(oddCount2 (Phi x) n) * m`. -/
theorem compStep2_iter_add_two_pow (n : ℕ) (x m : ℤ_[2]) :
    (compStep2^[n]) (x + (2 : ℤ_[2]) ^ n * m) =
      (compStep2^[n]) x + (3 : ℤ_[2]) ^ oddCount2 (Phi x) n * m := by
  induction n generalizing x m with
  | zero => simp [oddCount2]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hodd_split : oddCount2 (Phi x) (n + 1) = bit2 (Phi x) 0 + oddCount2 (Phi (compStep2 x)) n := by
      unfold oddCount2
      rw [Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      rw [Phi_compStep2, bit2_shift2]
    rw [hodd_split]
    have hsplit : x + (2 : ℤ_[2]) ^ (n + 1) * m = x + 2 * ((2 : ℤ_[2]) ^ n * m) := by ring
    rw [hsplit]
    by_cases h2 : (2 : ℤ_[2]) ∣ x
    · have h2' : (2 : ℤ_[2]) ∣ (x + 2 * ((2 : ℤ_[2]) ^ n * m)) := dvd_add h2 (dvd_mul_right 2 _)
      have hstep : compStep2 (x + 2 * ((2 : ℤ_[2]) ^ n * m)) = compStep2 x + (2 : ℤ_[2]) ^ n * m := by
        apply mul_left_cancel₀ two_ne_zero_padic
        rw [two_mul_compStep2_even h2', mul_add, two_mul_compStep2_even h2]
      have hb0 : bit2 (Phi x) 0 = 0 := by rw [bit2_Phi_eq_collatzBit2]; simp [collatzBit2, h2]
      rw [hstep, hb0, zero_add, ih (compStep2 x) m]
    · have h2' : ¬ (2 : ℤ_[2]) ∣ (x + 2 * ((2 : ℤ_[2]) ^ n * m)) := by
        intro hd
        have : x = (x + 2 * ((2 : ℤ_[2]) ^ n * m)) - 2 * ((2 : ℤ_[2]) ^ n * m) := by ring
        exact h2 (this ▸ dvd_sub hd (dvd_mul_right 2 _))
      have hstep : compStep2 (x + 2 * ((2 : ℤ_[2]) ^ n * m)) = compStep2 x + (2 : ℤ_[2]) ^ n * (3 * m) := by
        apply mul_left_cancel₀ two_ne_zero_padic
        conv_rhs => rw [mul_add, two_mul_compStep2_odd h2]
        rw [two_mul_compStep2_odd h2']; ring
      have hb1 : bit2 (Phi x) 0 = 1 := by rw [bit2_Phi_eq_collatzBit2]; simp [collatzBit2, h2]
      rw [hstep, hb1, ih (compStep2 x) (3 * m), pow_add, pow_one]; ring

/-- **Exact Scale-`n` Difference-Quotient Identity for `Phi`**:
`Phi (x + 2^n * m) - Phi x = 2^n * (Phi (u + 3^s * m) - Phi u)` where `u = compStep2^[n] x`, `s = oddCount2 (Phi x) n`. -/
theorem Phi_add_two_pow_mul (n : ℕ) (x m : ℤ_[2]) :
    Phi (x + (2 : ℤ_[2]) ^ n * m) - Phi x =
      (2 : ℤ_[2]) ^ n *
        (Phi ((compStep2^[n]) x + (3 : ℤ_[2]) ^ oddCount2 (Phi x) n * m) - Phi ((compStep2^[n]) x)) := by
  have hrel1 := two_pow_mul_shift2_iter_add_appr (Phi (x + (2 : ℤ_[2]) ^ n * m)) n
  have hrel2 := two_pow_mul_shift2_iter_add_appr (Phi x) n
  have hdvd_x : (2 : ℤ_[2]) ^ n ∣ ((x + (2 : ℤ_[2]) ^ n * m) - x) := ⟨m, by ring⟩
  have hdvd_phi : (2 : ℤ_[2]) ^ n ∣ (Phi (x + (2 : ℤ_[2]) ^ n * m) - Phi x) :=
    (Phi_dvd_iff n _ _).mpr hdvd_x
  have happr_eq : (Phi (x + (2 : ℤ_[2]) ^ n * m)).appr n = (Phi x).appr n := by
    have h1 := two_pow_dvd_iff_toZModPow.mp hdvd_phi
    rw [toZModPow_appr, toZModPow_appr] at h1
    have hm := (ZMod.natCast_eq_natCast_iff' ((Phi (x + (2 : ℤ_[2]) ^ n * m)).appr n) ((Phi x).appr n) (2 ^ n)).mp h1
    rw [Nat.mod_eq_of_lt (PadicInt.appr_lt _ n), Nat.mod_eq_of_lt (PadicInt.appr_lt _ n)] at hm
    exact hm
  rw [happr_eq] at hrel1
  rw [← Phi_compStep2_iter] at hrel1 hrel2
  rw [compStep2_iter_add_two_pow] at hrel1
  linear_combination hrel2 - hrel1

/-- `Phi u ≡ u (mod 4)` for every `u : ℤ_[2]` (`Phi_2 = id`). -/
theorem Phi_mod_four_eq_id (u : ℤ_[2]) : (4 : ℤ_[2]) ∣ (Phi u - u) := by
  have h1 : (2 : ℤ_[2]) ^ 2 ∣ (Phi u - u) := by
    rw [two_pow_dvd_iff_toZModPow, toZModPow_Phi, toZModPow_appr, phiNat_eq_packBits]
    have hlt : u.appr 2 < 4 := by simpa using PadicInt.appr_lt u 2
    have heq : packBits 2 (compParityVec 2 (u.appr 2)) = u.appr 2 := by
      have : ∀ r < 4, packBits 2 (compParityVec 2 r) = r := by decide
      exact this (u.appr 2) hlt
    rw [heq]
  simpa [show (4 : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 by norm_num] using h1

/-- Exact `mod 8` formula for `Phi` (`Phi_3` is the single transposition `(1 5)`):
`8 ∣ (Phi u - u - if u.appr 2 = 1 then 4 else 0)`. -/
theorem Phi_mod_eight_formula (u : ℤ_[2]) :
    (8 : ℤ_[2]) ∣ (Phi u - u - (if u.appr 2 = 1 then (4 : ℤ_[2]) else 0)) := by
  have h1 : (2 : ℤ_[2]) ^ 3 ∣ (Phi u - (u + (if u.appr 2 = 1 then (4 : ℤ_[2]) else 0))) := by
    rw [two_pow_dvd_iff_toZModPow, map_add, toZModPow_Phi, toZModPow_appr, phiNat_eq_packBits]
    have hlt3 : u.appr 3 < 8 := by simpa using PadicInt.appr_lt u 3
    have happr2 : u.appr 2 = u.appr 3 % 4 := by
      have hdvd : 4 ∣ u.appr 3 - u.appr 2 := by simpa using PadicInt.dvd_appr_sub_appr u 2 3 (by decide)
      have hmono : u.appr 2 ≤ u.appr 3 := PadicInt.appr_mono u (by decide)
      have hlt2 : u.appr 2 < 4 := by simpa using PadicInt.appr_lt u 2
      omega
    rw [happr2]
    have htab : ∀ r < 8, packBits 3 (compParityVec 3 r) % 8 = (r + if r % 4 = 1 then 4 else 0) % 8 := by
      decide
    have hcast : ((packBits 3 (compParityVec 3 (u.appr 3)) : ℕ) : ZMod (2 ^ 3)) =
        (((u.appr 3 + if u.appr 3 % 4 = 1 then 4 else 0 : ℕ) : ℕ) : ZMod (2 ^ 3)) := by
      exact (ZMod.natCast_eq_natCast_iff' _ _ 8).mpr (htab (u.appr 3) hlt3)
    rw [hcast]; split_ifs <;> simp [map_ofNat]
  have hsub : Phi u - u - (if u.appr 2 = 1 then (4 : ℤ_[2]) else 0) =
      Phi u - (u + (if u.appr 2 = 1 then (4 : ℤ_[2]) else 0)) := by ring
  rw [hsub]
  simpa [show (8 : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 by norm_num] using h1

/-- Universal `mod 4` difference-quotient congruence:
`(4 : ℤ_[2]) ∣ (Phi (u + 3^s) - Phi u - 3^s)` (so `Q_n^{(1)}(x) ≡ (-1)^s (mod 4)`). -/
theorem Phi_diff_quotient_mod_four (u : ℤ_[2]) (s : ℕ) :
    (4 : ℤ_[2]) ∣ (Phi (u + (3 : ℤ_[2]) ^ s) - Phi u - (3 : ℤ_[2]) ^ s) := by
  have h1 := Phi_mod_four_eq_id (u + (3 : ℤ_[2]) ^ s)
  have h2 := Phi_mod_four_eq_id u
  have heq : Phi (u + (3 : ℤ_[2]) ^ s) - Phi u - (3 : ℤ_[2]) ^ s =
      (Phi (u + (3 : ℤ_[2]) ^ s) - (u + (3 : ℤ_[2]) ^ s)) - (Phi u - u) := by ring
  rw [heq]
  exact dvd_sub h1 h2

/-- Helper: exact norm of `2^k * v` when `v` is a 2-adic unit (`‖v‖ = 1`). -/
private theorem norm_two_pow_mul_unit {k : ℕ} {v : ℤ_[2]} (hv : ‖v‖ = 1) :
    ‖(2 : ℤ_[2]) ^ k * v‖ = (2 : ℝ) ^ (-k : ℤ) := by
  rw [norm_mul, hv, mul_one]
  simpa using PadicInt.norm_p_pow (p := 2) k

/-- Helper: exact norm `‖z‖ = 2^{-k}` when `2^k ∣ z` and `¬ 2^(k+1) ∣ z`. -/
private theorem norm_eq_two_zpow_neg_of_dvd_not_dvd {k : ℕ} {z : ℤ_[2]}
    (hdvd : (2 : ℤ_[2]) ^ k ∣ z) (hndvd : ¬ (2 : ℤ_[2]) ^ (k + 1) ∣ z) :
    ‖z‖ = (2 : ℝ) ^ (-k : ℤ) := by
  rcases hdvd with ⟨v, rfl⟩
  have hv_odd : ¬ (2 : ℤ_[2]) ∣ v := by
    intro h2; rcases h2 with ⟨w, rfl⟩
    exact hndvd ⟨w, by ring⟩
  have hv_unit : ‖v‖ = 1 := by
    have hlt := PadicInt.norm_le_one v
    by_contra hne
    have hlt1 : ‖v‖ < 1 := lt_of_le_of_ne hlt hne
    have hmem : v ∈ Ideal.span {(2 : ℤ_[2]) ^ 1} := by
      have h1 := PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) v 1
      have hle : ‖v‖ ≤ (2 : ℝ) ^ (-(1 : ℕ) : ℤ) := by
        by_cases hv0 : v = 0
        · subst hv0; simp
        · rw [PadicInt.norm_eq_zpow_neg_valuation hv0] at hlt1 ⊢
          have hv_pos : 1 ≤ v.valuation := by
            by_contra h0; have : v.valuation = 0 := by omega
            rw [this] at hlt1; norm_num at hlt1
          apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2); omega
      exact h1.mp (by simpa using hle)
    rw [Ideal.mem_span_singleton, pow_one] at hmem
    exact hv_odd hmem
  exact norm_two_pow_mul_unit hv_unit

/-- **Odd-`u` Scale Jump (Exact Norm `2^{-(n + 2)}`)**:
when `¬ (2 : ℤ_[2]) ∣ (compStep2^[n]) x`,
`‖2 * (Phi (x + 2^n) - Phi x) - (Phi (x + 2^(n+1)) - Phi x)‖ = 2^{-(n + 2)}`. -/
theorem Phi_odd_jump_norm_eq {x : ℤ_[2]} {n : ℕ} (hodd : ¬ (2 : ℤ_[2]) ∣ (compStep2^[n]) x) :
    ‖2 * (Phi (x + (2 : ℤ_[2]) ^ n) - Phi x) - (Phi (x + (2 : ℤ_[2]) ^ (n + 1)) - Phi x)‖ =
      (2 : ℝ) ^ (-(n + 2 : ℕ) : ℤ) := by
  let u := (compStep2^[n]) x
  let s := oddCount2 (Phi x) n
  have h1 := Phi_add_two_pow_mul n x 1
  have h2 := Phi_add_two_pow_mul (n + 1) x 1
  simp only [mul_one] at h1 h2
  have hs1 : oddCount2 (Phi x) (n + 1) = s + 1 := by
    dsimp only [s]; unfold oddCount2
    rw [Finset.sum_range_succ, bit2_Phi_eq_collatzBit2]
    simp [collatzBit2, hodd]
  rw [hs1] at h2
  let q1 := Phi (u + (3 : ℤ_[2]) ^ s) - Phi u
  let q2 := Phi ((compStep2^[n + 1]) x + (3 : ℤ_[2]) ^ (s + 1)) - Phi ((compStep2^[n + 1]) x)
  have hq1 := Phi_diff_quotient_mod_four u s
  have hq2 := Phi_diff_quotient_mod_four ((compStep2^[n + 1]) x) (s + 1)
  -- `q1 - q2 = (q1 - 3^s) - (q2 - 3^(s+1)) - 2 * 3^s`:
  have hdiff_eq : 2 * (Phi (x + (2 : ℤ_[2]) ^ n) - Phi x) - (Phi (x + (2 : ℤ_[2]) ^ (n + 1)) - Phi x) =
      (2 : ℤ_[2]) ^ (n + 1) * (q1 - q2) := by
    rw [h1, h2]; dsimp only [q1, q2, u, s]; ring
  rw [hdiff_eq]
  have hqdiff_dvd : (2 : ℤ_[2]) ∣ (q1 - q2) := by
    have h4 : (4 : ℤ_[2]) ∣ ((q1 - (3 : ℤ_[2]) ^ s) - (q2 - (3 : ℤ_[2]) ^ (s + 1))) :=
      dvd_sub hq1 hq2
    have h2a : (2 : ℤ_[2]) ∣ ((q1 - (3 : ℤ_[2]) ^ s) - (q2 - (3 : ℤ_[2]) ^ (s + 1))) :=
      dvd_trans ⟨2, by norm_num⟩ h4
    have hrewrite : q1 - q2 = ((q1 - (3 : ℤ_[2]) ^ s) - (q2 - (3 : ℤ_[2]) ^ (s + 1))) -
        2 * (3 : ℤ_[2]) ^ s := by rw [pow_succ']; ring
    rw [hrewrite]
    exact dvd_sub h2a (dvd_mul_right 2 _)
  have hqdiff_ndvd4 : ¬ (4 : ℤ_[2]) ∣ (q1 - q2) := by
    intro h4q
    have h4a : (4 : ℤ_[2]) ∣ ((q1 - (3 : ℤ_[2]) ^ s) - (q2 - (3 : ℤ_[2]) ^ (s + 1))) :=
      dvd_sub hq1 hq2
    have h23 : (4 : ℤ_[2]) ∣ (2 * (3 : ℤ_[2]) ^ s) := by
      have : 2 * (3 : ℤ_[2]) ^ s = ((q1 - (3 : ℤ_[2]) ^ s) - (q2 - (3 : ℤ_[2]) ^ (s + 1))) - (q1 - q2) := by
        rw [pow_succ']; ring
      rw [this]; exact dvd_sub h4a h4q
    rcases h23 with ⟨c, hc⟩
    have h2_3s : (2 : ℤ_[2]) ∣ (3 : ℤ_[2]) ^ s := ⟨c, mul_left_cancel₀ two_ne_zero_padic (by linear_combination hc)⟩
    have hunit : IsUnit ((3 : ℤ_[2]) ^ s) := isUnit_three_padic.pow s
    have h2_1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := dvd_trans h2_3s hunit.dvd
    have hZ := (PadicInt.pow_p_dvd_int_iff (p := 2) 1 1).mp (by simpa using h2_1)
    norm_num at hZ
  have hdvd : (2 : ℤ_[2]) ^ (n + 2) ∣ ((2 : ℤ_[2]) ^ (n + 1) * (q1 - q2)) := by
    rcases hqdiff_dvd with ⟨c, hc⟩; exact ⟨c, by rw [hc]; ring⟩
  have hndvd : ¬ (2 : ℤ_[2]) ^ (n + 3) ∣ ((2 : ℤ_[2]) ^ (n + 1) * (q1 - q2)) := by
    rintro ⟨c, hc⟩
    apply hqdiff_ndvd4
    refine ⟨c, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (n + 1) two_ne_zero_padic)
    calc
      (2 : ℤ_[2]) ^ (n + 1) * (q1 - q2) = (2 : ℤ_[2]) ^ (n + 3) * c := hc
      _ = (2 : ℤ_[2]) ^ (n + 1) * (4 * c) := by ring
  exact norm_eq_two_zpow_neg_of_dvd_not_dvd hdvd hndvd

/-- **Even-`u` Scale Jump (Exact Norm `2^{-(n + 2)}`)**:
when `(2 : ℤ_[2]) ∣ (compStep2^[n]) x`,
`‖(Phi (x + 3 * 2^n) - Phi x) - 3 * (Phi (x + 2^n) - Phi x)‖ = 2^{-(n + 2)}`. -/
theorem Phi_even_jump_norm_eq {x : ℤ_[2]} {n : ℕ} (heven : (2 : ℤ_[2]) ∣ (compStep2^[n]) x) :
    ‖(Phi (x + (2 : ℤ_[2]) ^ n * 3) - Phi x) - 3 * (Phi (x + (2 : ℤ_[2]) ^ n) - Phi x)‖ =
      (2 : ℝ) ^ (-(n + 2 : ℕ) : ℤ) := by
  let u := (compStep2^[n]) x
  let a := (3 : ℤ_[2]) ^ oddCount2 (Phi x) n
  have h1 := Phi_add_two_pow_mul n x 1
  have h3 := Phi_add_two_pow_mul n x 3
  simp only [mul_one] at h1
  let Δ : ℤ_[2] := Phi (u + a * 3) - 3 * Phi (u + a) + 2 * Phi u
  have hdiff_eq : (Phi (x + (2 : ℤ_[2]) ^ n * 3) - Phi x) - 3 * (Phi (x + (2 : ℤ_[2]) ^ n) - Phi x) =
      (2 : ℤ_[2]) ^ n * Δ := by
    rw [h1, h3]; dsimp only [Δ, u, a]; ring
  rw [hdiff_eq]
  -- Compute `Δ mod 8` using `Phi_mod_eight_formula`:
  have hm0 := Phi_mod_eight_formula u
  have hm1 := Phi_mod_eight_formula (u + a)
  have hm3 := Phi_mod_eight_formula (u + a * 3)
  -- Since `u` is even (`u.appr 2 ∈ {0, 2}`) and `a` is odd (`a.appr 2 ∈ {1, 3}`),
  -- `(u + a).appr 2` and `(u + 3 a).appr 2` are `{1, 3}` in some order!
  have hu_even2 : u.appr 2 % 2 = 0 := by
    have h1 := two_dvd_sub_appr u 2
    have h2 : (2 : ℤ_[2]) ∣ (u.appr 2 : ℤ_[2]) := by
      have : (u.appr 2 : ℤ_[2]) = u - (u - (u.appr 2 : ℤ_[2])) := by ring
      rw [this]; exact dvd_sub heven (dvd_trans ⟨2, by ring⟩ h1)
    exact (two_dvd_natCast_iff (u.appr 2)).mp h2
  have ha_odd2 : a.appr 2 % 2 = 1 := by
    have ha_unit : IsUnit a := isUnit_three_padic.pow _
    have ha_ndvd : ¬ (2 : ℤ_[2]) ∣ a := by
      intro h2
      have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := dvd_trans h2 ha_unit.dvd
      have hZ := (PadicInt.pow_p_dvd_int_iff (p := 2) 1 1).mp (by simpa using h1)
      norm_num at hZ
    have hsub := two_dvd_sub_appr a 2
    have hnd : ¬ (2 : ℤ_[2]) ∣ (a.appr 2 : ℤ_[2]) := by
      intro h2
      have : a = (a - (a.appr 2 : ℤ_[2])) + (a.appr 2 : ℤ_[2]) := by ring
      exact ha_ndvd (this ▸ dvd_add (dvd_trans ⟨2, by ring⟩ hsub) h2)
    have hne0 : a.appr 2 % 2 ≠ 0 := mt (two_dvd_natCast_iff _).mpr hnd
    omega
  have hu2_lt : u.appr 2 < 4 := by simpa using PadicInt.appr_lt u 2
  have ha2_lt : a.appr 2 < 4 := by simpa using PadicInt.appr_lt a 2
  have hua1 : (u + a).appr 2 = (u.appr 2 + a.appr 2) % 4 := by
    have hmod : PadicInt.toZModPow 2 (u + a) = ((u.appr 2 + a.appr 2 : ℕ) : ZMod (2 ^ 2)) := by
      rw [map_add, toZModPow_appr, toZModPow_appr]; push_cast; rfl
    rw [toZModPow_appr] at hmod
    have hm := (ZMod.natCast_eq_natCast_iff' ((u + a).appr 2) (u.appr 2 + a.appr 2) 4).mp hmod
    have hlt1 : (u + a).appr 2 < 4 := by have := PadicInt.appr_lt (u + a) 2; omega
    rw [Nat.mod_eq_of_lt hlt1] at hm
    exact hm
  have hua3 : (u + a * 3).appr 2 = (u.appr 2 + a.appr 2 * 3) % 4 := by
    have hmod : PadicInt.toZModPow 2 (u + a * 3) = ((u.appr 2 + a.appr 2 * 3 : ℕ) : ZMod (2 ^ 2)) := by
      rw [map_add, map_mul, toZModPow_appr, toZModPow_appr, map_ofNat]; push_cast; rfl
    rw [toZModPow_appr] at hmod
    have hm := (ZMod.natCast_eq_natCast_iff' ((u + a * 3).appr 2) (u.appr 2 + a.appr 2 * 3) 4).mp hmod
    have hlt3 : (u + a * 3).appr 2 < 4 := by have := PadicInt.appr_lt (u + a * 3) 2; omega
    rw [Nat.mod_eq_of_lt hlt3] at hm
    exact hm
  have hu_ne1 : u.appr 2 ≠ 1 := by omega
  have hxor : ((u + a).appr 2 = 1 ∧ (u + a * 3).appr 2 ≠ 1) ∨
      ((u + a).appr 2 ≠ 1 ∧ (u + a * 3).appr 2 = 1) := by
    rw [hua1, hua3]; omega
  -- Hence `(if (u + 3a).appr 2 = 1 then 4 else 0) - 3 * (if (u + a).appr 2 = 1 then 4 else 0) + 2 * 0 ≡ 4 (mod 8)`!
  have hΔ_mod8 : (8 : ℤ_[2]) ∣ (Δ - 4) := by
    have hcomb : (8 : ℤ_[2]) ∣
        ((Phi (u + a * 3) - (u + a * 3) - (if (u + a * 3).appr 2 = 1 then (4 : ℤ_[2]) else 0)) -
          3 * (Phi (u + a) - (u + a) - (if (u + a).appr 2 = 1 then (4 : ℤ_[2]) else 0)) +
          2 * (Phi u - u - (if u.appr 2 = 1 then (4 : ℤ_[2]) else 0))) :=
      dvd_add (dvd_sub hm3 (dvd_mul_of_dvd_right hm1 3)) (dvd_mul_of_dvd_right hm0 2)
    rcases hxor with ⟨h1t, h3f⟩ | ⟨h1f, h3t⟩
    · simp only [h1t, h3f, hu_ne1, ↓reduceIte, sub_zero] at hcomb
      have heq : Δ - 4 = ((Phi (u + a * 3) - (u + a * 3)) - 3 * (Phi (u + a) - (u + a) - 4) +
          2 * (Phi u - u)) - 8 * 2 := by dsimp only [Δ]; ring
      rw [heq]; exact dvd_sub hcomb (dvd_mul_right 8 2)
    · simp only [h1f, h3t, hu_ne1, ↓reduceIte, sub_zero] at hcomb
      have heq : Δ - 4 = (Phi (u + a * 3) - (u + a * 3) - 4) - 3 * (Phi (u + a) - (u + a)) +
          2 * (Phi u - u) := by dsimp only [Δ]; ring
      rwa [heq]
  have hΔ_dvd4 : (4 : ℤ_[2]) ∣ Δ := by
    have h4 : (4 : ℤ_[2]) ∣ (Δ - 4) := dvd_trans ⟨2, by norm_num⟩ hΔ_mod8
    have : Δ = (Δ - 4) + 4 := by ring
    rw [this]; exact dvd_add h4 (dvd_refl 4)
  have hΔ_ndvd8 : ¬ (8 : ℤ_[2]) ∣ Δ := by
    intro h8
    have h8_4 : (8 : ℤ_[2]) ∣ (4 : ℤ_[2]) := by
      have : (4 : ℤ_[2]) = Δ - (Δ - 4) := by ring
      rw [this]; exact dvd_sub h8 hΔ_mod8
    have hZ := (PadicInt.pow_p_dvd_int_iff (p := 2) 3 4).mp (by simpa [show (2 : ℤ_[2]) ^ 3 = 8 by norm_num] using h8_4)
    norm_num at hZ
  have hdvd : (2 : ℤ_[2]) ^ (n + 2) ∣ ((2 : ℤ_[2]) ^ n * Δ) := by
    rcases hΔ_dvd4 with ⟨c, hc⟩; exact ⟨c, by rw [hc]; ring⟩
  have hndvd : ¬ (2 : ℤ_[2]) ^ (n + 3) ∣ ((2 : ℤ_[2]) ^ n * Δ) := by
    rintro ⟨c, hc⟩
    apply hΔ_ndvd8
    refine ⟨c, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero n two_ne_zero_padic)
    calc
      (2 : ℤ_[2]) ^ n * Δ = (2 : ℤ_[2]) ^ (n + 3) * c := hc
      _ = (2 : ℤ_[2]) ^ n * (8 * c) := by ring
  exact norm_eq_two_zpow_neg_of_dvd_not_dvd hdvd hndvd

/-- **Quantitative `2`-Adic Nowhere-Differentiability of `Phi`**:
for EVERY `x : ℤ_[2]`, EVERY candidate derivative `L : ℤ_[2]`, and EVERY scale `n : ℕ`,
there exists `h ≠ 0` with `‖h‖ ≤ 2^{-n}` and `(1 / 4) * ‖h‖ ≤ ‖Phi (x + h) - Phi x - L * h‖`. -/
theorem Phi_nowhere_differentiable_quant (x L : ℤ_[2]) (n : ℕ) :
    ∃ h : ℤ_[2], h ≠ 0 ∧ ‖h‖ ≤ (2 : ℝ) ^ (-n : ℤ) ∧
      (1 / 4 : ℝ) * ‖h‖ ≤ ‖Phi (x + h) - Phi x - L * h‖ := by
  have h2n_ne : (2 : ℤ_[2]) ^ n ≠ 0 := pow_ne_zero n two_ne_zero_padic
  have h2n_norm : ‖(2 : ℤ_[2]) ^ n‖ = (2 : ℝ) ^ (-n : ℤ) := by
    simpa using PadicInt.norm_p_pow (p := 2) n
  have h2n2_eq : (2 : ℝ) ^ (-(n + 2 : ℕ) : ℤ) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-n : ℤ) := by
    rw [show (-(n + 2 : ℕ) : ℤ) = (-n : ℤ) + (-2 : ℤ) by omega, zpow_add₀ (by norm_num)]
    norm_num; ring
  by_cases heven : (2 : ℤ_[2]) ∣ (compStep2^[n]) x
  · have hjump := Phi_even_jump_norm_eq heven
    let h1 : ℤ_[2] := (2 : ℤ_[2]) ^ n
    let h3 : ℤ_[2] := (2 : ℤ_[2]) ^ n * 3
    let E1 := Phi (x + h1) - Phi x - L * h1
    let E3 := Phi (x + h3) - Phi x - L * h3
    have hcomb : E3 + (-3 * E1) = (Phi (x + h3) - Phi x) - 3 * (Phi (x + h1) - Phi x) := by
      dsimp only [E1, E3, h1, h3]; ring
    have hmax := PadicInt.nonarchimedean E3 (-3 * E1)
    rw [hcomb, hjump, norm_mul, norm_neg, norm_three_padic, one_mul] at hmax
    have hh3_norm : ‖h3‖ = (2 : ℝ) ^ (-n : ℤ) := by
      dsimp only [h3]; rw [norm_mul, h2n_norm, norm_three_padic, mul_one]
    have hh3_ne : h3 ≠ 0 := mul_ne_zero h2n_ne isUnit_three_padic.ne_zero
    rcases le_max_iff.mp hmax with hE3 | hE1
    · refine ⟨h3, hh3_ne, le_of_eq hh3_norm, ?_⟩
      rw [hh3_norm, ← h2n2_eq]; exact hE3
    · refine ⟨h1, h2n_ne, le_of_eq h2n_norm, ?_⟩
      rw [h2n_norm, ← h2n2_eq]; exact hE1
  · have hjump := Phi_odd_jump_norm_eq heven
    let h1 : ℤ_[2] := (2 : ℤ_[2]) ^ n
    let h2 : ℤ_[2] := (2 : ℤ_[2]) ^ (n + 1)
    let E1 := Phi (x + h1) - Phi x - L * h1
    let E2 := Phi (x + h2) - Phi x - L * h2
    have hcomb : 2 * E1 + (-E2) = 2 * (Phi (x + h1) - Phi x) - (Phi (x + h2) - Phi x) := by
      dsimp only [E1, E2, h1, h2]; ring
    have hmax := PadicInt.nonarchimedean (2 * E1) (-E2)
    rw [hcomb, hjump, norm_mul, norm_neg] at hmax
    have hnorm2 : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by
      simpa using PadicInt.norm_p (p := 2)
    rw [hnorm2] at hmax
    have hh2_norm : ‖h2‖ = (2 : ℝ) ^ (-(n + 1 : ℕ) : ℤ) := by
      dsimp only [h2]; simpa using PadicInt.norm_p_pow (p := 2) (n + 1)
    have hh2_le : ‖h2‖ ≤ (2 : ℝ) ^ (-n : ℤ) := by
      rw [hh2_norm]; apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2); omega
    have hh2_ne : h2 ≠ 0 := pow_ne_zero (n + 1) two_ne_zero_padic
    rcases le_max_iff.mp hmax with hE1 | hE2
    · refine ⟨h1, h2n_ne, le_of_eq h2n_norm, ?_⟩
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-n : ℤ) := by positivity
      rw [h2n_norm]; rw [h2n2_eq] at hE1; dsimp only [E1] at hE1; linarith
    · refine ⟨h2, hh2_ne, hh2_le, ?_⟩
      have h14 : (1 / 4 : ℝ) * ‖h2‖ ≤ (2 : ℝ) ^ (-(n + 2 : ℕ) : ℤ) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n + 1 : ℕ) : ℤ) := by positivity
        calc
          (1 / 4 : ℝ) * ‖h2‖ = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(n + 1 : ℕ) : ℤ) := by rw [hh2_norm]
          _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n + 1 : ℕ) : ℤ) := by linarith
          _ = (2 : ℝ) ^ (-(n + 2 : ℕ) : ℤ) := by
                rw [show (-(n + 2 : ℕ) : ℤ) = (-(n + 1 : ℕ) : ℤ) + (-1 : ℤ) by omega,
                    zpow_add₀ (by norm_num)]
                norm_num; ring
      exact le_trans h14 hE2

/-- `Phi` has NO 2-adic derivative at ANY point `x : ℤ_[2]`. -/
theorem Phi_not_differentiable_at (x : ℤ_[2]) :
    ¬ ∃ L : ℤ_[2], ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ h : ℤ_[2], h ≠ 0 → ‖h‖ < δ → ‖Phi (x + h) - Phi x - L * h‖ < ε * ‖h‖ := by
  rintro ⟨L, hL⟩
  rcases hL (1 / 4) (by norm_num) with ⟨δ, hδ, hbound⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  rcases Phi_nowhere_differentiable_quant x L (n + 1) with ⟨h, hh_ne, hh_le, hge⟩
  have hh_lt : ‖h‖ < δ := by
    have h2 : (2 : ℝ) ^ (-(n + 1 : ℕ) : ℤ) < δ := by
      rw [zpow_neg, zpow_natCast, inv_lt_iff_one_lt_mul₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1))]
      have hlin : ((n + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (n + 1) := by exact_mod_cast Nat.lt_two_pow_self
      have h1 : 1 / δ < (2 : ℝ) ^ (n + 1) := by push_cast at hlin; linarith
      have h2' := (div_lt_iff₀ hδ).mp h1; linarith
    exact lt_of_le_of_lt hh_le h2
  linarith [hbound h hh_ne hh_lt]

/-- **Quantitative `2`-Adic Nowhere-Differentiability of `Psi = Phi⁻¹`**:
for EVERY `y : ℤ_[2]`, EVERY candidate derivative `M : ℤ_[2]`, and EVERY scale `n : ℕ`,
there exists `k ≠ 0` with `‖k‖ ≤ 2^{-n}` and `(1 / 4) * ‖k‖ ≤ ‖Psi (y + k) - Psi y - M * k‖`. -/
theorem Psi_nowhere_differentiable_quant (y M : ℤ_[2]) (n : ℕ) :
    ∃ k : ℤ_[2], k ≠ 0 ∧ ‖k‖ ≤ (2 : ℝ) ^ (-n : ℤ) ∧
      (1 / 4 : ℝ) * ‖k‖ ≤ ‖Psi (y + k) - Psi y - M * k‖ := by
  by_cases hM : ‖M‖ = 1
  · have hM_unit : IsUnit M := (PadicInt.isUnit_iff (p := 2)).mpr hM
    let L : ℤ_[2] := ((hM_unit.unit)⁻¹ : ℤ_[2]ˣ)
    rcases Phi_nowhere_differentiable_quant (Psi y) L n with ⟨h, hh_ne, hh_le, hge⟩
    let k : ℤ_[2] := Phi (Psi y + h) - y
    have hk_norm : ‖k‖ = ‖h‖ := by
      have hsub : k = Phi (Psi y + h) - Phi (Psi y) := by dsimp only [k]; rw [Phi_Psi]
      rw [hsub, norm_Phi_sub (Psi y + h) (Psi y), add_sub_cancel_left]
    have hk_ne : k ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hk_norm
      exact hh_ne (norm_eq_zero.mp hk_norm.symm)
    have hpsi_k : Psi (y + k) - Psi y = h := by
      have : y + k = Phi (Psi y + h) := by dsimp only [k]; ring
      rw [this, Psi_Phi]; ring
    refine ⟨k, hk_ne, hk_norm.le.trans hh_le, ?_⟩
    rw [hpsi_k, hk_norm]
    have hML : M * L = 1 := by
      simp [L]
    have heq : M * (Phi (Psi y + h) - y - L * h) = -(h - M * k) := by
      dsimp only [k]
      calc
        M * (Phi (Psi y + h) - y - L * h) = M * (Phi (Psi y + h) - y) - (M * L) * h := by ring
        _ = M * (Phi (Psi y + h) - y) - h := by rw [hML, one_mul]
        _ = -(h - M * (Phi (Psi y + h) - y)) := by ring
    have hnorm_eq : ‖h - M * k‖ = ‖Phi (Psi y + h) - Phi (Psi y) - L * h‖ := by
      rw [Phi_Psi, ← norm_neg, ← heq, norm_mul, hM, one_mul]
    rw [hnorm_eq]; exact hge
  · -- `‖M‖ < 1`, hence `‖M‖ ≤ 1 / 2`, so pick `k = 2^n` directly!
    have hM_le : ‖M‖ ≤ 1 / 2 := by
      have hle1 := PadicInt.norm_le_one M
      have hlt1 : ‖M‖ < 1 := lt_of_le_of_ne hle1 hM
      by_cases hM0 : M = 0
      · subst hM0; simp
      · rw [PadicInt.norm_eq_zpow_neg_valuation hM0] at hlt1 ⊢
        have hv : 1 ≤ M.valuation := by
          by_contra h0; have : M.valuation = 0 := by omega
          rw [this] at hlt1; norm_num at hlt1
        calc
          (2 : ℝ) ^ (-(M.valuation : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          _ = 1 / 2 := by norm_num
    let k : ℤ_[2] := (2 : ℤ_[2]) ^ n
    have hk_ne : k ≠ 0 := pow_ne_zero n two_ne_zero_padic
    have hk_norm : ‖k‖ = (2 : ℝ) ^ (-n : ℤ) := by dsimp only [k]; simpa using PadicInt.norm_p_pow (p := 2) n
    have hpsi_norm : ‖Psi (y + k) - Psi y‖ = ‖k‖ := by
      have h1 := norm_Phi_sub (Psi (y + k)) (Psi y)
      rw [Phi_Psi, Phi_Psi, add_sub_cancel_left] at h1
      exact h1.symm
    have htri := PadicInt.nonarchimedean (Psi (y + k) - Psi y - M * k) (M * k)
    rw [sub_add_cancel, hpsi_norm, norm_mul] at htri
    have hMk_lt : ‖M‖ * ‖k‖ < ‖k‖ := by
      have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk_ne
      nlinarith
    have hge : ‖k‖ ≤ ‖Psi (y + k) - Psi y - M * k‖ := by
      rcases le_max_iff.mp htri with h1 | h2
      · exact h1
      · linarith
    refine ⟨k, hk_ne, le_of_eq hk_norm, ?_⟩
    have hk_nn : 0 ≤ ‖k‖ := norm_nonneg k
    linarith

/-- `Psi` has NO 2-adic derivative at ANY point `y : ℤ_[2]`. -/
theorem Psi_not_differentiable_at (y : ℤ_[2]) :
    ¬ ∃ M : ℤ_[2], ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ k : ℤ_[2], k ≠ 0 → ‖k‖ < δ → ‖Psi (y + k) - Psi y - M * k‖ < ε * ‖k‖ := by
  rintro ⟨M, hM⟩
  rcases hM (1 / 4) (by norm_num) with ⟨δ, hδ, hbound⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  rcases Psi_nowhere_differentiable_quant y M (n + 1) with ⟨k, hk_ne, hk_le, hge⟩
  have hk_lt : ‖k‖ < δ := by
    have h2 : (2 : ℝ) ^ (-(n + 1 : ℕ) : ℤ) < δ := by
      rw [zpow_neg, zpow_natCast, inv_lt_iff_one_lt_mul₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1))]
      have hlin : ((n + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (n + 1) := by exact_mod_cast Nat.lt_two_pow_self
      have h1 : 1 / δ < (2 : ℝ) ^ (n + 1) := by push_cast at hlin; linarith
      have h2' := (div_lt_iff₀ hδ).mp h1; linarith
    exact lt_of_le_of_lt hk_le h2
  linarith [hbound k hk_ne hk_lt]

end NowhereDifferentiable

/-!
## 4. Local Permutation Structure of `PhiPerm n : Equiv.Perm (ZMod (2 ^ n))` & Fixed Points
-/

/-- The induced local bijection `Φ_n : ZMod (2^n) ≃ ZMod (2^n)` of `Phi` modulo `2^n`. -/
noncomputable def PhiPerm (n : ℕ) : Equiv.Perm (ZMod (2 ^ n)) where
  toFun r := PadicInt.toZModPow n (Phi (r.val : ℤ_[2]))
  invFun r := PadicInt.toZModPow n (Psi (r.val : ℤ_[2]))
  left_inv r := by
    have hdvd : (2 : ℤ_[2]) ^ n ∣
        (((PadicInt.toZModPow n (Phi (r.val : ℤ_[2]))).val : ℤ_[2]) - Phi (r.val : ℤ_[2])) := by
      rw [two_pow_dvd_iff_toZModPow, map_natCast, ZMod.natCast_zmod_val]
    have hpsi_dvd : (2 : ℤ_[2]) ^ n ∣
        (Psi ((PadicInt.toZModPow n (Phi (r.val : ℤ_[2]))).val : ℤ_[2]) - Psi (Phi (r.val : ℤ_[2]))) := by
      rw [← Phi_dvd_iff, Phi_Psi, Phi_Psi]; exact hdvd
    rw [Psi_Phi] at hpsi_dvd
    have heq := two_pow_dvd_iff_toZModPow.mp hpsi_dvd
    dsimp only
    rw [heq, map_natCast, ZMod.natCast_zmod_val]
  right_inv r := by
    have hdvd : (2 : ℤ_[2]) ^ n ∣
        (((PadicInt.toZModPow n (Psi (r.val : ℤ_[2]))).val : ℤ_[2]) - Psi (r.val : ℤ_[2])) := by
      rw [two_pow_dvd_iff_toZModPow, map_natCast, ZMod.natCast_zmod_val]
    have hphi_dvd : (2 : ℤ_[2]) ^ n ∣
        (Phi ((PadicInt.toZModPow n (Psi (r.val : ℤ_[2]))).val : ℤ_[2]) - Phi (Psi (r.val : ℤ_[2]))) :=
      (Phi_dvd_iff n _ _).mpr hdvd
    rw [Phi_Psi] at hphi_dvd
    have heq := two_pow_dvd_iff_toZModPow.mp hphi_dvd
    dsimp only
    rw [heq, map_natCast, ZMod.natCast_zmod_val]

section LocalPermutations

/-- Compatibility of `PhiPerm n` with `PadicInt.toZModPow n`. -/
theorem PhiPerm_toZModPow (n : ℕ) (x : ℤ_[2]) :
    PhiPerm n (PadicInt.toZModPow n x) = PadicInt.toZModPow n (Phi x) := by
  change PadicInt.toZModPow n (Phi (((PadicInt.toZModPow n x).val : ℕ) : ℤ_[2])) =
    PadicInt.toZModPow n (Phi x)
  rw [← two_pow_dvd_iff_toZModPow, Phi_dvd_iff, two_pow_dvd_iff_toZModPow, map_natCast, ZMod.natCast_zmod_val]

theorem PhiPerm_natCast (n m : ℕ) :
    PhiPerm n (m : ZMod (2 ^ n)) = (phiNat (m : ℤ_[2]) n : ZMod (2 ^ n)) := by
  rw [← map_natCast (PadicInt.toZModPow n), PhiPerm_toZModPow, toZModPow_Phi]

theorem PhiPerm_val_eq_packBits (n m : ℕ) :
    PhiPerm n (m : ZMod (2 ^ n)) = (packBits n (compParityVec n m) : ZMod (2 ^ n)) := by
  rw [PhiPerm_natCast, phiNat_eq_packBits]
  have hmod : ((m : ℤ_[2]).appr n) = m % 2 ^ n := by
    have h := toZModPow_appr (m : ℤ_[2]) n
    rw [map_natCast] at h
    have hm := (ZMod.natCast_eq_natCast_iff' m ((m : ℤ_[2]).appr n) (2 ^ n)).mp h
    rw [Nat.mod_eq_of_lt (PadicInt.appr_lt (m : ℤ_[2]) n)] at hm
    exact hm.symm
  rw [hmod, compParityVec_mod]

/-- **Reduction Equivariance**: `PhiPerm (n + 1)` commutes with projection `ZMod (2^(n+1)) → ZMod (2^n)`. -/
theorem PhiPerm_castHom_comm (n : ℕ) (r : ZMod (2 ^ (n + 1))) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n)) (PhiPerm (n + 1) r) =
      PhiPerm n (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n)) r) := by
  have hr : r = (r.val : ZMod (2 ^ (n + 1))) := (ZMod.natCast_zmod_val r).symm
  rw [hr, map_natCast (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))),
      PhiPerm_natCast, PhiPerm_natCast, map_natCast]
  unfold phiNat
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]

/-- **Exact Translation Lift Law**:
`PhiPerm (n + 1) (r + 2^n) = PhiPerm (n + 1) r + 2^n` for every `r : ZMod (2^(n+1))`. -/
theorem PhiPerm_add_half (n : ℕ) (r : ZMod (2 ^ (n + 1))) :
    PhiPerm (n + 1) (r + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))) =
      PhiPerm (n + 1) r + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by
  have hr : r = PadicInt.toZModPow (n + 1) (r.val : ℤ_[2]) := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [hr, ← map_natCast (PadicInt.toZModPow (n + 1)) (2 ^ n), ← map_add,
      PhiPerm_toZModPow, PhiPerm_toZModPow, ← map_add]
  rw [← two_pow_dvd_iff_toZModPow]
  have hdiff := Phi_add_two_pow_mul n (r.val : ℤ_[2]) 1
  simp only [mul_one] at hdiff
  -- `Phi (x + 2^n) - (Phi x + 2^n) = 2^n * (Phi (u + 3^s) - Phi u - 1)`, and `Phi(u + 3^s) - Phi u` is odd!
  have hq := Phi_diff_quotient_mod_four ((compStep2^[n]) (r.val : ℤ_[2])) (oddCount2 (Phi (r.val : ℤ_[2])) n)
  have h2_q : (2 : ℤ_[2]) ∣
      (Phi ((compStep2^[n]) (r.val : ℤ_[2]) + (3 : ℤ_[2]) ^ oddCount2 (Phi (r.val : ℤ_[2])) n) -
        Phi ((compStep2^[n]) (r.val : ℤ_[2])) - 1) := by
    have h3odd : (2 : ℤ_[2]) ∣ ((3 : ℤ_[2]) ^ oddCount2 (Phi (r.val : ℤ_[2])) n - 1) := by
      have h3m1 : 3 ^ oddCount2 (Phi (r.val : ℤ_[2])) n % 2 = 1 := by
        induction oddCount2 (Phi (r.val : ℤ_[2])) n with
        | zero => rfl
        | succ m ih => rw [pow_succ]; omega
      have h1 : (2 : ℤ) ∣ ((3 : ℤ) ^ oddCount2 (Phi (r.val : ℤ_[2])) n - 1) := by
        have : (3 : ℤ) ^ oddCount2 (Phi (r.val : ℤ_[2])) n % 2 = 1 := by exact_mod_cast h3m1
        omega
      simpa using (PadicInt.pow_p_dvd_int_iff (p := 2) 1
        ((3 : ℤ) ^ oddCount2 (Phi (r.val : ℤ_[2])) n - 1)).mpr h1
    have h2a := dvd_trans (show (2 : ℤ_[2]) ∣ 4 from ⟨2, by norm_num⟩) hq
    have heq : (Phi ((compStep2^[n]) (r.val : ℤ_[2]) + (3 : ℤ_[2]) ^ oddCount2 (Phi (r.val : ℤ_[2])) n) -
          Phi ((compStep2^[n]) (r.val : ℤ_[2])) - 1) =
        (Phi ((compStep2^[n]) (r.val : ℤ_[2]) + (3 : ℤ_[2]) ^ oddCount2 (Phi (r.val : ℤ_[2])) n) -
          Phi ((compStep2^[n]) (r.val : ℤ_[2])) - (3 : ℤ_[2]) ^ oddCount2 (Phi (r.val : ℤ_[2])) n) +
        ((3 : ℤ_[2]) ^ oddCount2 (Phi (r.val : ℤ_[2])) n - 1) := by ring
    rw [heq]
    exact dvd_add h2a h3odd
  rcases h2_q with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  have hcast2 : ((2 ^ n : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) ^ n := by push_cast; rfl
  rw [hcast2]
  calc
    Phi ((r.val : ℤ_[2]) + (2 : ℤ_[2]) ^ n) - (Phi (r.val : ℤ_[2]) + (2 : ℤ_[2]) ^ n)
        = (Phi ((r.val : ℤ_[2]) + (2 : ℤ_[2]) ^ n) - Phi (r.val : ℤ_[2])) - (2 : ℤ_[2]) ^ n := by ring
    _ = (2 : ℤ_[2]) ^ n *
          (Phi ((compStep2^[n]) (r.val : ℤ_[2]) + (3 : ℤ_[2]) ^ oddCount2 (Phi (r.val : ℤ_[2])) n) -
            Phi ((compStep2^[n]) (r.val : ℤ_[2])) - 1) := by rw [hdiff]; ring
    _ = (2 : ℤ_[2]) ^ n * (2 * c) := by rw [hc]
    _ = (2 : ℤ_[2]) ^ (n + 1) * c := by ring

theorem PhiPerm_zero_eq_one : PhiPerm 0 = 1 := by
  ext r
  apply ZMod.val_injective (2 ^ 0)
  have h1 : (PhiPerm 0 r).val < 1 := (PhiPerm 0 r).val_lt
  have h2 : ((1 : Equiv.Perm (ZMod (2 ^ 0))) r).val < 1 := ((1 : Equiv.Perm (ZMod (2 ^ 0))) r).val_lt
  omega

theorem PhiPerm_one_eq_one : PhiPerm 1 = 1 := by
  ext r
  rw [← ZMod.natCast_zmod_val r, PhiPerm_val_eq_packBits, Equiv.Perm.one_apply]
  have hlt : r.val < 2 := r.val_lt
  have : ∀ m < 2, packBits 1 (compParityVec 1 m) = m := by decide
  rw [this r.val hlt]

theorem PhiPerm_two_eq_one : PhiPerm 2 = 1 := by
  ext r
  rw [← ZMod.natCast_zmod_val r, PhiPerm_val_eq_packBits, Equiv.Perm.one_apply]
  have hlt : r.val < 4 := r.val_lt
  have : ∀ m < 4, packBits 2 (compParityVec 2 m) = m := by decide
  rw [this r.val hlt]

theorem PhiPerm_three_eq_swap : PhiPerm 3 = Equiv.swap (1 : ZMod (2 ^ 3)) (5 : ZMod (2 ^ 3)) := by
  ext r
  rw [← ZMod.natCast_zmod_val r, PhiPerm_val_eq_packBits]
  have hlt : r.val < 8 := r.val_lt
  interval_cases h : r.val <;> decide

theorem PhiPerm_four_sq_eq_one : (PhiPerm 4) ^ 2 = 1 := by
  ext r
  rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  rw [← ZMod.natCast_zmod_val r, PhiPerm_val_eq_packBits, PhiPerm_val_eq_packBits]
  have hlt : r.val < 16 := r.val_lt
  interval_cases h : r.val <;> decide

/-- Helper: power-of-2 lifting of `PhiPerm_castHom_comm` & `PhiPerm_add_half`. -/
private theorem PhiPerm_pow_castHom_comm (n k : ℕ) (r : ZMod (2 ^ (n + 1))) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n)) (((PhiPerm (n + 1)) ^ k) r) =
      ((PhiPerm n) ^ k) (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n)) r) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (PhiPerm (n + 1)) k, pow_succ' (PhiPerm n) k,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, PhiPerm_castHom_comm, ih]

private theorem PhiPerm_pow_add_half (n k : ℕ) (r : ZMod (2 ^ (n + 1))) :
    ((PhiPerm (n + 1)) ^ k) (r + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))) =
      ((PhiPerm (n + 1)) ^ k) r + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (PhiPerm (n + 1)) k, Equiv.Perm.mul_apply, ih, PhiPerm_add_half]
    simp only [Equiv.Perm.mul_apply]

/-- **Sylow-2 Power-of-2 Order Bound**:
for every `n ≥ 2`, `(PhiPerm n) ^ (2 ^ (n - 2)) = 1`! -/
theorem PhiPerm_pow_two_eq_one {n : ℕ} (hn : 2 ≤ n) :
    (PhiPerm n) ^ (2 ^ (n - 2)) = 1 := by
  induction n, hn using Nat.le_induction with
  | base => simpa using PhiPerm_two_eq_one
  | succ n hn ih =>
    have hexp : n + 1 - 2 = (n - 2) + 1 := by omega
    have hpow_eq : (PhiPerm (n + 1)) ^ (2 ^ (n + 1 - 2)) =
        (PhiPerm (n + 1)) ^ (2 ^ (n - 2)) * (PhiPerm (n + 1)) ^ (2 ^ (n - 2)) := by
      rw [hexp, pow_succ 2 (n - 2), pow_mul, pow_two]
    rw [hpow_eq]
    ext r
    set M := 2 ^ (n - 2)
    have hproj := PhiPerm_pow_castHom_comm n M r
    rw [ih, Equiv.Perm.one_apply] at hproj
    -- Since `((PhiPerm (n + 1))^M r)` and `r` have the same image mod `2^n`, their difference is `0` or `2^n`!
    have hdiff_mod : (((PhiPerm (n + 1)) ^ M) r).val % 2 ^ n = r.val % 2 ^ n := by
      have hcast : (((((PhiPerm (n + 1)) ^ M) r).val : ℕ) : ZMod (2 ^ n)) = ((r.val : ℕ) : ZMod (2 ^ n)) := by
        simpa [ZMod.natCast_zmod_val] using hproj
      exact (ZMod.natCast_eq_natCast_iff' _ _ (2 ^ n)).mp hcast
    have hlt1 : (((PhiPerm (n + 1)) ^ M) r).val < 2 ^ (n + 1) := ZMod.val_lt _
    have hlt2 : r.val < 2 ^ (n + 1) := ZMod.val_lt _
    have h2n1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have hcases : ((PhiPerm (n + 1)) ^ M) r = r ∨
        ((PhiPerm (n + 1)) ^ M) r = r + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by
      have hval_cases : (((PhiPerm (n + 1)) ^ M) r).val = r.val ∨
          (((PhiPerm (n + 1)) ^ M) r).val = r.val + 2 ^ n ∨
          (((PhiPerm (n + 1)) ^ M) r).val + 2 ^ n = r.val := by
        have hdm1 := Nat.div_add_mod (((PhiPerm (n + 1)) ^ M) r).val (2 ^ n)
        have hdm2 := Nat.div_add_mod r.val (2 ^ n)
        have hq1 : (((PhiPerm (n + 1)) ^ M) r).val / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hq2 : r.val / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hlt2 : ∀ k : ℕ, k < 2 → k = 0 ∨ k = 1 := fun k hk => by omega
        have hq1_c := hlt2 _ hq1
        have hq2_c := hlt2 _ hq2
        rcases hq1_c with h1 | h1 <;> rcases hq2_c with h2 | h2 <;>
          rw [h1] at hdm1 <;> rw [h2] at hdm2 <;> omega
      rcases hval_cases with heq | hadd | hsub
      · left; rw [← ZMod.natCast_zmod_val (((PhiPerm (n + 1)) ^ M) r), heq, ZMod.natCast_zmod_val]
      · right
        rw [← ZMod.natCast_zmod_val (((PhiPerm (n + 1)) ^ M) r), hadd, Nat.cast_add, ZMod.natCast_zmod_val]
      · right
        have h2zero : ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) = 0 := by
          rw [← Nat.cast_add, ← h2n1, ZMod.natCast_self]
        have hsum : (((PhiPerm (n + 1)) ^ M) r) + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) = r := by
          rw [← ZMod.natCast_zmod_val (((PhiPerm (n + 1)) ^ M) r), ← Nat.cast_add, hsub, ZMod.natCast_zmod_val]
        calc
          ((PhiPerm (n + 1)) ^ M) r
              = (((PhiPerm (n + 1)) ^ M) r) + (((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) +
                  ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))) := by rw [h2zero, add_zero]
          _ = (((PhiPerm (n + 1)) ^ M) r + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))) +
                ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by ring
          _ = r + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by rw [hsum]
    rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    rcases hcases with heq | hshift
    · rw [heq, heq]
    · rw [hshift, PhiPerm_pow_add_half, hshift]
      have h2zero : ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) = 0 := by
        rw [← Nat.cast_add, ← h2n1, ZMod.natCast_self]
      rw [add_assoc, h2zero, add_zero]

/-- For EVERY `n : ℕ`, `orderOf (PhiPerm n)` is a power of `2`! -/
theorem orderOf_PhiPerm_eq_two_pow (n : ℕ) :
    ∃ e : ℕ, orderOf (PhiPerm n) = 2 ^ e := by
  by_cases hn : 2 ≤ n
  · have hdvd : orderOf (PhiPerm n) ∣ 2 ^ (n - 2) :=
      orderOf_dvd_of_pow_eq_one (PhiPerm_pow_two_eq_one hn)
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨e, _, he⟩
    exact ⟨e, he⟩
  · have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨0, by rw [PhiPerm_zero_eq_one, orderOf_one]; rfl⟩
    · exact ⟨0, by rw [PhiPerm_one_eq_one, orderOf_one]; rfl⟩

theorem sign_PhiPerm_one : Equiv.Perm.sign (PhiPerm 1) = 1 := by
  rw [PhiPerm_one_eq_one, map_one]

theorem sign_PhiPerm_two : Equiv.Perm.sign (PhiPerm 2) = 1 := by
  rw [PhiPerm_two_eq_one, map_one]

/-- Exact quotient sum identity: `∑_{j < M} (3 j + 2) / M = M + 1` for every power of `2`, `M = 2^m`. -/
private theorem sum_three_mul_add_two_div_two_pow (m : ℕ) :
    ∑ j ∈ Finset.range (2 ^ m), (3 * j + 2) / 2 ^ m = 2 ^ m + 1 := by
  set M := 2 ^ m
  have hM_pos : 0 < M := Nat.two_pow_pos m
  have hcop : Nat.Coprime 3 M := by
    rw [Nat.coprime_comm]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by decide : ¬ 2 ∣ 3)).pow_left m
  -- `j ↦ (3 j + 2) % M` is a bijection on `Finset.range M`!
  have hmod_sum : ∑ j ∈ Finset.range M, (3 * j + 2) % M = ∑ r ∈ Finset.range M, r := by
    refine Finset.sum_nbij (fun j => (3 * j + 2) % M) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hM_pos)
    · intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      have h1 : Nat.ModEq M (3 * a) (3 * b) := Nat.ModEq.add_right_cancel' 2 hab
      have h2 : Nat.ModEq M a b := Nat.ModEq.cancel_left_of_coprime hcop.symm h1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h2
    · intro y hy
      have hy' := Finset.mem_range.mp hy
      let u3 : (ZMod M)ˣ := ZMod.unitOfCoprime 3 hcop
      let jZ : ZMod M := ((u3⁻¹ : (ZMod M)ˣ) : ZMod M) * ((y : ZMod M) - 2)
      refine ⟨jZ.val, Finset.mem_range.mpr jZ.val_lt, ?_⟩
      have hZ : ((3 * jZ.val + 2 : ℕ) : ZMod M) = (y : ZMod M) := by
        push_cast; rw [ZMod.natCast_zmod_val]
        dsimp only [jZ]
        have hu : (u3 : ZMod M) = 3 := ZMod.coe_unitOfCoprime 3 hcop
        calc
          3 * (((u3⁻¹ : (ZMod M)ˣ) : ZMod M) * ((y : ZMod M) - 2)) + 2
              = ((u3 : ZMod M) * ((u3⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((y : ZMod M) - 2) + 2 := by rw [hu]; ring
          _ = 1 * ((y : ZMod M) - 2) + 2 := by congr 2; exact_mod_cast Units.mul_inv u3
          _ = (y : ZMod M) := by ring
      have hm := (ZMod.natCast_eq_natCast_iff' (3 * jZ.val + 2) y M).mp hZ
      rwa [Nat.mod_eq_of_lt hy'] at hm
  -- Multiply by `M`: `M * ∑ q_j + ∑ r_j = ∑ (3 j + 2)`.
  have hdiv_sum : M * (∑ j ∈ Finset.range M, (3 * j + 2) / M) + ∑ j ∈ Finset.range M, (3 * j + 2) % M =
      ∑ j ∈ Finset.range M, (3 * j + 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    exact Nat.div_add_mod (3 * j + 2) M
  have h3sum : ∑ j ∈ Finset.range M, (3 * j + 2) = 3 * (∑ j ∈ Finset.range M, j) + 2 * M := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  have hgauss : 2 * (∑ j ∈ Finset.range M, j) = M * (M - 1) := by
    have h := Finset.sum_range_id_mul_two M
    linarith
  have hmul : M * (∑ j ∈ Finset.range M, (3 * j + 2) / M) = M * (M + 1) := by
    rw [hmod_sum, h3sum] at hdiv_sum
    have hM1 : M * (M - 1) + 2 * M = M * (M + 1) := by
      cases M with | zero => omega | succ t => simp; ring
    omega
  exact Nat.eq_of_mul_eq_mul_left hM_pos hmul

/-- Exact parity of `S(k + 1) = ∑_{r < 2^k} (compIter k r % 2)` is ODD for every `k ≥ 2`. -/
private theorem sum_compIter_mod_two_odd {k : ℕ} (hk : 2 ≤ k) :
    (∑ r ∈ Finset.range (2 ^ k), compIter k r % 2) % 2 = 1 := by
  let m := k - 1
  have hm1 : 1 ≤ m := by omega
  have hk_eq : k = m + 1 := by omega
  set M := 2 ^ m
  have h2k : 2 ^ k = 2 * M := by rw [hk_eq, pow_succ']
  have hsum_mod : (∑ r ∈ Finset.range (2 ^ k), compIter k r % 2) % 2 =
      (∑ r ∈ Finset.range (2 * M), compIter (m + 1) r) % 2 := by
    rw [h2k, hk_eq]
    have hcong : ∀ s : Finset ℕ, ∀ f : ℕ → ℕ, (∑ r ∈ s, f r % 2) % 2 = (∑ r ∈ s, f r) % 2 := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, ih, ← Nat.add_mod]
        omega
    exact hcong _ _
  rw [hsum_mod]
  -- Split `range (2 * M)` into even `2 * j` and odd `2 * j + 1`:
  have hsplit : ∑ r ∈ Finset.range (2 * M), compIter (m + 1) r =
      (∑ j ∈ Finset.range M, compIter m j) + ∑ j ∈ Finset.range M, compIter m (3 * j + 2) := by
    have h2 : ∀ N : ℕ, ∑ r ∈ Finset.range (2 * N), compIter (m + 1) r =
        (∑ j ∈ Finset.range N, compIter m j) + ∑ j ∈ Finset.range N, compIter m (3 * j + 2) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have heven : compIter (m + 1) (2 * N) = compIter m N := by
          rw [compIter_succ, compStep_even (by omega), show 2 * N / 2 = N by omega]
        have hodd : compIter (m + 1) (2 * N + 1) = compIter m (3 * N + 2) := by
          rw [compIter_succ, compStep_odd (by omega), show (3 * (2 * N + 1) + 1) / 2 = 3 * N + 2 by omega]
        rw [heven, hodd]; ring
    exact h2 M
  rw [hsplit]
  -- Expand `compIter m (3 j + 2)` via `compIter_add_pow_two`:
  have hodd_step : ∀ j : ℕ,
      compIter m (3 * j + 2) % 2 = (compIter m ((3 * j + 2) % M) + (3 * j + 2) / M) % 2 := by
    intro j
    have hdm : 3 * j + 2 = (3 * j + 2) % M + 2 ^ m * ((3 * j + 2) / M) := (Nat.mod_add_div (3 * j + 2) M).symm
    conv_lhs => rw [hdm]
    change (compStep^[m]) ((3 * j + 2) % M + 2 ^ m * ((3 * j + 2) / M)) % 2 = _
    rw [compIter_add_pow_two]
    have h3odd : 3 ^ compOddCount m ((3 * j + 2) % M) % 2 = 1 := by
      induction compOddCount m ((3 * j + 2) % M) with
      | zero => rfl
      | succ t ih => rw [pow_succ]; omega
    change (compIter m ((3 * j + 2) % M) + 3 ^ compOddCount m ((3 * j + 2) % M) * ((3 * j + 2) / M)) % 2 = _
    rw [Nat.add_mod, Nat.mul_mod, h3odd, one_mul, Nat.mod_mod, ← Nat.add_mod]
  have hsum_mod2 : (∑ j ∈ Finset.range M, compIter m (3 * j + 2)) % 2 =
      ((∑ j ∈ Finset.range M, compIter m ((3 * j + 2) % M)) + ∑ j ∈ Finset.range M, (3 * j + 2) / M) % 2 := by
    have hcong : ∀ s : Finset ℕ, ∀ f g : ℕ → ℕ, (∀ x ∈ s, f x % 2 = g x % 2) →
        (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, g x) % 2 := by
      intro s f g hfg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod,
            hfg a (Finset.mem_insert_self a s), ih (fun x hx => hfg x (Finset.mem_insert_of_mem hx)),
            ← Nat.add_mod]
    rw [← Finset.sum_add_distrib]
    exact hcong _ _ _ fun j _ => hodd_step j
  have hbij_sum : ∑ j ∈ Finset.range M, compIter m ((3 * j + 2) % M) = ∑ r ∈ Finset.range M, compIter m r := by
    have hM_pos : 0 < M := Nat.two_pow_pos m
    have hcop : Nat.Coprime 3 M := by
      rw [Nat.coprime_comm]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by decide : ¬ 2 ∣ 3)).pow_left m
    refine Finset.sum_nbij (fun j => (3 * j + 2) % M) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hM_pos)
    · intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have h1 : Nat.ModEq M (3 * a) (3 * b) := Nat.ModEq.add_right_cancel' 2 hab
      have h2 : Nat.ModEq M a b := Nat.ModEq.cancel_left_of_coprime hcop.symm h1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h2
    · intro y hy
      have hy' := Finset.mem_range.mp hy
      let u3 : (ZMod M)ˣ := ZMod.unitOfCoprime 3 hcop
      let jZ : ZMod M := ((u3⁻¹ : (ZMod M)ˣ) : ZMod M) * ((y : ZMod M) - 2)
      refine ⟨jZ.val, Finset.mem_range.mpr jZ.val_lt, ?_⟩
      have hZ : ((3 * jZ.val + 2 : ℕ) : ZMod M) = (y : ZMod M) := by
        push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [jZ]
        have hu : (u3 : ZMod M) = 3 := ZMod.coe_unitOfCoprime 3 hcop
        calc
          3 * (((u3⁻¹ : (ZMod M)ˣ) : ZMod M) * ((y : ZMod M) - 2)) + 2
              = ((u3 : ZMod M) * ((u3⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((y : ZMod M) - 2) + 2 := by rw [hu]; ring
          _ = 1 * ((y : ZMod M) - 2) + 2 := by congr 2; exact_mod_cast Units.mul_inv u3
          _ = (y : ZMod M) := by ring
      have hm := (ZMod.natCast_eq_natCast_iff' (3 * jZ.val + 2) y M).mp hZ
      rwa [Nat.mod_eq_of_lt hy'] at hm
  rw [Nat.add_mod, hsum_mod2, hbij_sum, sum_three_mul_add_two_div_two_pow m]
  have hM_even : M % 2 = 0 := by
    have : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    exact Nat.mod_eq_zero_of_dvd this
  omega

/-- **Bernstein–Lagarias (1996) Odd Permutation Theorem**:
for EVERY `n ≥ 3`, `PhiPerm n : Equiv.Perm (ZMod (2 ^ n))` is an ODD permutation (`sign = -1`)! -/
theorem sign_PhiPerm_eq_neg_one {n : ℕ} (hn : 3 ≤ n) :
    Equiv.Perm.sign (PhiPerm n) = -1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk2 : 2 ≤ k := by omega
  -- Equivalence `e : ZMod (2^(k+1)) ≃ ZMod (2^k) × Bool` via `(r % 2^k, 2^k ≤ r.val)`.
  let e : ZMod (2 ^ (k + 1)) ≃ ZMod (2 ^ k) × Bool :=
    { toFun := fun r => (((r.val % 2 ^ k : ℕ) : ZMod (2 ^ k)), decide (2 ^ k ≤ r.val))
      invFun := fun p => ((p.1.val + if p.2 then 2 ^ k else 0 : ℕ) : ZMod (2 ^ (k + 1)))
      left_inv := fun r => by
        dsimp only
        have hlt : r.val < 2 ^ (k + 1) := r.val_lt
        have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        have hval_mod : ((r.val % 2 ^ k : ℕ) : ZMod (2 ^ k)).val = r.val % 2 ^ k := by
          rw [ZMod.val_natCast, Nat.mod_mod]
        rw [hval_mod]
        by_cases hge : 2 ^ k ≤ r.val
        · simp only [decide_eq_true_eq, hge, ↓reduceIte]
          have : r.val % 2 ^ k + 2 ^ k = r.val := by
            have hdm := Nat.div_add_mod r.val (2 ^ k)
            have hq : r.val / 2 ^ k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
            rw [hq, mul_one] at hdm; omega
          rw [this, ZMod.natCast_zmod_val]
        · simp only [decide_eq_true_eq, hge, ↓reduceIte, add_zero]
          have : r.val % 2 ^ k = r.val := Nat.mod_eq_of_lt (by omega)
          rw [this, ZMod.natCast_zmod_val]
      right_inv := fun p => by
        rcases p with ⟨u, b⟩
        dsimp only
        have hu : u.val < 2 ^ k := u.val_lt
        have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          have hv : ((u.val : ℕ) : ZMod (2 ^ (k + 1))).val = u.val := by
            rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
          rw [hv, Nat.mod_eq_of_lt hu, ZMod.natCast_zmod_val]
          simp [show ¬ 2 ^ k ≤ u.val by omega]
        · simp only [↓reduceIte]
          have hv : ((u.val + 2 ^ k : ℕ) : ZMod (2 ^ (k + 1))).val = u.val + 2 ^ k := by
            rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
          rw [hv]
          have hmod : (u.val + 2 ^ k) % 2 ^ k = u.val := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu]
          rw [hmod, ZMod.natCast_zmod_val]
          simp [show 2 ^ k ≤ u.val + 2 ^ k by omega] }
  have he_apply : ∀ r : ZMod (2 ^ (k + 1)),
      e r = (((r.val % 2 ^ k : ℕ) : ZMod (2 ^ k)), decide (2 ^ k ≤ r.val)) := fun _ => rfl
  have he_symm : ∀ u : ZMod (2 ^ k), ∀ b : Bool,
      e.symm (u, b) = ((u.val + if b then 2 ^ k else 0 : ℕ) : ZMod (2 ^ (k + 1))) := fun _ _ => rfl
  -- Wreath factorization `e.permCongr (PhiPerm (k + 1)) = α * β`!
  let f : ZMod (2 ^ k) → Bool := fun u => decide (compIter k u.val % 2 = 1)
  let α : Equiv.Perm (ZMod (2 ^ k) × Bool) := Equiv.prodCongrLeft (fun _ : Bool => PhiPerm k)
  let β : Equiv.Perm (ZMod (2 ^ k) × Bool) :=
    Equiv.prodCongrRight (fun u : ZMod (2 ^ k) => if f u then Equiv.swap false true else 1)
  have hfact : e.permCongr (PhiPerm (k + 1)) = α * β := by
    apply Equiv.ext; intro p
    rcases p with ⟨u, b⟩
    have hu : u.val < 2 ^ k := u.val_lt
    have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    -- First compute `PhiPerm (k + 1) (u.val : ZMod (2^(k+1)))` via `phiNat`!
    have hbase : PhiPerm (k + 1) (u.val : ZMod (2 ^ (k + 1))) =
        ((phiNat (u.val : ℤ_[2]) k + (if f u then 2 ^ k else 0) : ℕ) : ZMod (2 ^ (k + 1))) := by
      rw [PhiPerm_natCast]
      unfold phiNat
      rw [Finset.sum_range_succ]
      have hbit : collatzBit2 (u.val : ℤ_[2]) k = if f u then 1 else 0 := by
        unfold collatzBit2 f
        rw [compStep2_iter_natCast, two_dvd_natCast_iff]
        by_cases he : compIter k u.val % 2 = 0
        · simp [he]
        · have ho : compIter k u.val % 2 = 1 := by omega
          simp [ho]
      rw [hbit]
      cases hfu : f u <;> simp
    have hbase_val : (PhiPerm (k + 1) (u.val : ZMod (2 ^ (k + 1)))).val =
        phiNat (u.val : ℤ_[2]) k + (if f u then 2 ^ k else 0) := by
      rw [hbase, ZMod.val_natCast]
      have hlt_phi := phiNat_lt (u.val : ℤ_[2]) k
      apply Nat.mod_eq_of_lt
      cases hfu : f u
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
      · simp only [↓reduceIte]; omega
    have hphi_k_eq : ((phiNat (u.val : ℤ_[2]) k : ℕ) : ZMod (2 ^ k)) = PhiPerm k u := by
      rw [← PhiPerm_natCast, ZMod.natCast_zmod_val]
    have hlhs_eq : (e.permCongr (PhiPerm (k + 1))) (u, b) = (PhiPerm k u, xor b (f u)) := by
      rw [Equiv.permCongr_apply, he_symm, he_apply]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.false_xor]
        rw [hbase_val]
        have hlt_phi := phiNat_lt (u.val : ℤ_[2]) k
        cases hfu : f u
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          rw [Nat.mod_eq_of_lt hlt_phi, hphi_k_eq]
          simp [phiNat_lt]
        · simp only [↓reduceIte]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt_phi, hphi_k_eq]
          simp
      · simp only [↓reduceIte, Bool.true_xor]
        rw [Nat.cast_add, PhiPerm_add_half, hbase, ← Nat.cast_add]
        have hlt_phi := phiNat_lt (u.val : ℤ_[2]) k
        cases hfu : f u
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false]
          have hv : ((phiNat (u.val : ℤ_[2]) k + 2 ^ k : ℕ) : ZMod (2 ^ (k + 1))).val =
              phiNat (u.val : ℤ_[2]) k + 2 ^ k := by
            rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
          rw [hv, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_phi, hphi_k_eq]
          simp
        · simp only [↓reduceIte, Bool.not_true]
          have hwrap : ((phiNat (u.val : ℤ_[2]) k + 2 ^ k + 2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) =
              ((phiNat (u.val : ℤ_[2]) k : ℕ) : ZMod (2 ^ (k + 1))) := by
            rw [show phiNat (u.val : ℤ_[2]) k + 2 ^ k + 2 ^ k =
              phiNat (u.val : ℤ_[2]) k + 2 ^ (k + 1) by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
          rw [hwrap]
          have hv : ((phiNat (u.val : ℤ_[2]) k : ℕ) : ZMod (2 ^ (k + 1))).val =
              phiNat (u.val : ℤ_[2]) k := by
            rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
          rw [hv, Nat.mod_eq_of_lt hlt_phi, hphi_k_eq]
          simp [phiNat_lt]
    have hrhs_eq : (α * β) (u, b) = (PhiPerm k u, xor b (f u)) := by
      simp only [Equiv.Perm.mul_apply, α, β, Equiv.prodCongrLeft_apply, Equiv.prodCongrRight_apply]
      cases hfu : f u <;> cases b <;> simp
    rw [hlhs_eq, hrhs_eq]
  -- Compute `sign (PhiPerm (k + 1)) = sign α * sign β = 1 * (-1)^(S(k+1)) = -1`!
  have hsign_eq : Equiv.Perm.sign (PhiPerm (k + 1)) = Equiv.Perm.sign α * Equiv.Perm.sign β := by
    rw [← Equiv.Perm.sign_permCongr e (PhiPerm (k + 1)), hfact, Equiv.Perm.sign_mul]
  have hsign_α : Equiv.Perm.sign α = 1 := by
    dsimp only [α]
    rw [Equiv.Perm.sign_prodCongrLeft, Fintype.prod_bool]
    have hsq : ∀ s : ℤˣ, s * s = 1 := fun s => by
      rcases Int.units_eq_one_or s with rfl | rfl <;> decide
    exact hsq _
  have hsign_β : Equiv.Perm.sign β = (-1 : ℤˣ) ^ (∑ r ∈ Finset.range (2 ^ k), compIter k r % 2) := by
    dsimp only [β]
    rw [Equiv.Perm.sign_prodCongrRight]
    have hprod_eq : ∏ u : ZMod (2 ^ k), Equiv.Perm.sign (if f u then Equiv.swap false true else 1) =
        ∏ u : ZMod (2 ^ k), (-1 : ℤˣ) ^ (compIter k u.val % 2) := by
      apply Finset.prod_congr rfl; intro u _
      dsimp only [f]
      by_cases h1 : compIter k u.val % 2 = 1
      · simp [h1, Equiv.Perm.sign_swap (by decide : false ≠ true)]
      · have h0 : compIter k u.val % 2 = 0 := by omega
        simp [h0]
    rw [hprod_eq, ← Finset.prod_pow_eq_pow_sum]
    -- Reindex `∏ u : ZMod (2^k)` to `∏ r ∈ Finset.range (2^k)` via `ZMod.val`:
    refine Finset.prod_nbij ZMod.val ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u _; exact Finset.mem_range.mpr u.val_lt
    · intro a _ b _ hab; exact ZMod.val_injective (2 ^ k) hab
    · intro r hr
      refine ⟨(r : ZMod (2 ^ k)), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (Finset.mem_range.mp hr)
  rw [hsign_eq, hsign_α, one_mul, hsign_β]
  have hodd := sum_compIter_mod_two_odd hk2
  have hsplit : ∑ r ∈ Finset.range (2 ^ k), compIter k r % 2 =
      2 * ((∑ r ∈ Finset.range (2 ^ k), compIter k r % 2) / 2) + 1 := by omega
  rw [hsplit, pow_add, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow, one_mul, pow_one]

/-! ### Exact `2`-Homogeneity, Infinite Fixed-Point & `2`-Cycle Families, and Finite-Order Barrier -/

/-- **Exact `2`-Homogeneity**: `Phi (2 * x) = 2 * Phi x` for every `x : ℤ_[2]`. -/
theorem Phi_two_mul (x : ℤ_[2]) : Phi (2 * x) = 2 * Phi x := by
  have h := two_mul_Phi_compStep2 (2 * x)
  have h2 : (2 : ℤ_[2]) ∣ (2 * x) := dvd_mul_right 2 x
  have hstep : compStep2 (2 * x) = x := by
    apply mul_left_cancel₀ two_ne_zero_padic
    exact two_mul_compStep2_even h2
  have hb0 : collatzBit2 (2 * x) 0 = 0 := by simp [collatzBit2, h2]
  rw [hstep, hb0, Nat.cast_zero, add_zero] at h
  exact h.symm

theorem Phi_two_pow_mul (k : ℕ) (x : ℤ_[2]) :
    Phi ((2 : ℤ_[2]) ^ k * x) = (2 : ℤ_[2]) ^ k * Phi x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, Phi_two_mul, ih, mul_assoc]

theorem Phi_zero : Phi 0 = 0 := by
  have h := Phi_two_mul 0
  rw [mul_zero] at h
  linear_combination -h

theorem Phi_neg_one : Phi (-1) = -1 := by
  have hodd : ¬ (2 : ℤ_[2]) ∣ (-1 : ℤ_[2]) := by
    intro h2
    have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by simpa using dvd_neg.mpr h2
    have hZ := (PadicInt.pow_p_dvd_int_iff (p := 2) 1 1).mp (by simpa using h1)
    norm_num at hZ
  have hstep : compStep2 (-1 : ℤ_[2]) = -1 := by
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [two_mul_compStep2_odd hodd]; ring
  have h := two_mul_Phi_compStep2 (-1 : ℤ_[2])
  have hb1 : collatzBit2 (-1 : ℤ_[2]) 0 = 1 := by simp [collatzBit2, hodd]
  rw [hstep, hb1, Nat.cast_one] at h
  linear_combination h

theorem Phi_one_eq_neg_inv3 : Phi 1 = -inv3Padic := by
  apply mul_left_cancel₀ isUnit_three_padic.ne_zero
  rw [three_mul_Phi_one, mul_neg, three_mul_inv3Padic]

theorem Phi_inv3Padic : Phi inv3Padic = inv3Padic := by
  have hodd : ¬ (2 : ℤ_[2]) ∣ inv3Padic := by
    intro h2
    have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
      rw [← three_mul_inv3Padic]; exact dvd_mul_of_dvd_right h2 3
    have hZ := (PadicInt.pow_p_dvd_int_iff (p := 2) 1 1).mp (by simpa using h1)
    norm_num at hZ
  have hstep : compStep2 inv3Padic = 1 := by
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [two_mul_compStep2_odd hodd, three_mul_inv3Padic]; ring
  have h := two_mul_Phi_compStep2 inv3Padic
  have hb1 : collatzBit2 inv3Padic 0 = 1 := by simp [collatzBit2, hodd]
  rw [hstep, hb1, Nat.cast_one, Phi_one_eq_neg_inv3] at h
  apply mul_left_cancel₀ isUnit_three_padic.ne_zero
  rw [three_mul_inv3Padic]
  calc
    3 * Phi inv3Padic = 3 * (2 * -inv3Padic + 1) := by rw [← h]
    _ = -2 * (3 * inv3Padic) + 3 := by ring
    _ = 1 := by rw [three_mul_inv3Padic]; ring

/-- Infinite explicit fixed-point family `-(2^k)` of `Phi`. -/
theorem Phi_fixed_neg_two_pow (k : ℕ) : Phi (-(2 : ℤ_[2]) ^ k) = -(2 : ℤ_[2]) ^ k := by
  have h := Phi_two_pow_mul k (-1)
  rw [Phi_neg_one] at h; simpa using h

/-- Infinite explicit fixed-point family `2^k / 3` of `Phi`. -/
theorem Phi_fixed_two_pow_mul_inv3 (k : ℕ) :
    Phi ((2 : ℤ_[2]) ^ k * inv3Padic) = (2 : ℤ_[2]) ^ k * inv3Padic := by
  rw [Phi_two_pow_mul, Phi_inv3Padic]

/-- Infinite explicit `2`-cycle family `{(2^k, -2^k / 3)}` of `Phi` on `ℤ_[2]`. -/
theorem Phi_two_cycle_two_pow (k : ℕ) :
    Phi ((2 : ℤ_[2]) ^ k) = -((2 : ℤ_[2]) ^ k * inv3Padic) ∧
    Phi (-((2 : ℤ_[2]) ^ k * inv3Padic)) = (2 : ℤ_[2]) ^ k := by
  have h1 : Phi ((2 : ℤ_[2]) ^ k) = -((2 : ℤ_[2]) ^ k * inv3Padic) := by
    have := Phi_two_pow_mul k 1
    rw [mul_one, Phi_one_eq_neg_inv3] at this
    simpa [mul_neg] using this
  have hneg_inv3 : Phi (-inv3Padic) = 1 := by
    have hodd : ¬ (2 : ℤ_[2]) ∣ (-inv3Padic) := by
      intro h2
      have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
        have := dvd_mul_of_dvd_right (dvd_neg.mp h2) 3
        rwa [three_mul_inv3Padic] at this
      have hZ := (PadicInt.pow_p_dvd_int_iff (p := 2) 1 1).mp (by simpa using h1)
      norm_num at hZ
    have hstep : compStep2 (-inv3Padic) = 0 := by
      apply mul_left_cancel₀ two_ne_zero_padic
      rw [two_mul_compStep2_odd hodd, mul_neg, three_mul_inv3Padic]; ring
    have h := two_mul_Phi_compStep2 (-inv3Padic)
    have hb1 : collatzBit2 (-inv3Padic) 0 = 1 := by simp [collatzBit2, hodd]
    rw [hstep, Phi_zero, mul_zero, zero_add, hb1, Nat.cast_one] at h
    exact h.symm
  have h2 : Phi (-((2 : ℤ_[2]) ^ k * inv3Padic)) = (2 : ℤ_[2]) ^ k := by
    have := Phi_two_pow_mul k (-inv3Padic)
    rw [hneg_inv3, mul_one] at this
    simpa [mul_neg] using this
  exact ⟨h1, h2⟩

/-- **Fixed-Point Parity Theorem**: for EVERY `n ≥ 1`, `#Fix(PhiPerm n)` is EVEN! -/
theorem even_card_fixedPoints_PhiPerm {n : ℕ} (hn : 1 ≤ n) :
    Even (Fintype.card {r : ZMod (2 ^ n) // PhiPerm n r = r}) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let h : ZMod (2 ^ (m + 1)) := ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))
  have hh_ne : h ≠ 0 := by
    intro h0
    have hdvd : 2 ^ (m + 1) ∣ 2 ^ m := (ZMod.natCast_eq_zero_iff (2 ^ m) (2 ^ (m + 1))).mp h0
    have hle := Nat.le_of_dvd (Nat.two_pow_pos m) hdvd
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have := Nat.two_pow_pos m; omega
  have h2h : h + h = 0 := by
    dsimp only [h]; rw [← Nat.cast_add, show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by ring, ZMod.natCast_self]
  -- Fixed-point-free involution `r ↦ r + 2^m` on `{r | PhiPerm (m+1) r = r}`!
  let F : Finset (ZMod (2 ^ (m + 1))) := Finset.univ.filter (fun r => PhiPerm (m + 1) r = r)
  have hcard_eq : Fintype.card {r : ZMod (2 ^ (m + 1)) // PhiPerm (m + 1) r = r} = F.card := by
    rw [Fintype.card_subtype]
  rw [hcard_eq]
  let F_lo := F.filter (fun r => r.val < 2 ^ m)
  let F_hi := F.filter (fun r => 2 ^ m ≤ r.val)
  have hdisj : Disjoint F_lo F_hi := by
    rw [Finset.disjoint_left]; intro r h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hunion : F = F_lo ∪ F_hi := by
    ext r; simp only [F_lo, F_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hr; by_cases hlt : r.val < 2 ^ m; exact Or.inl ⟨hr, hlt⟩; exact Or.inr ⟨hr, by omega⟩
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
  have hbij : F_lo.card = F_hi.card := by
    refine Finset.card_bij (fun r _ => r + h) ?_ ?_ ?_
    · intro r hr
      have hrF := (Finset.mem_filter.mp hr).1
      have hfix := (Finset.mem_filter.mp hrF).2
      have hrlt := (Finset.mem_filter.mp hr).2
      have hfix' : PhiPerm (m + 1) (r + h) = r + h := by rw [PhiPerm_add_half, hfix]
      have hval' : (r + h).val = r.val + 2 ^ m := by
        have h2m1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        conv_lhs => rw [← ZMod.natCast_zmod_val r]
        dsimp only [h]; rw [← Nat.cast_add, ZMod.val_natCast]
        exact Nat.mod_eq_of_lt (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix'⟩, by omega⟩
    · intro a _ b _ hab; exact add_right_cancel hab
    · intro y hy
      have hyF := (Finset.mem_filter.mp hy).1
      have hfix := (Finset.mem_filter.mp hyF).2
      have hyge := (Finset.mem_filter.mp hy).2
      have hfix' : PhiPerm (m + 1) (y + h) = y + h := by rw [PhiPerm_add_half, hfix]
      have hval' : (y + h).val = y.val - 2 ^ m := by
        have hylt := y.val_lt
        have h2m1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        have heq : y + h = ((y.val - 2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val y]
          dsimp only [h]; rw [← Nat.cast_add]
          have hsub : y.val + 2 ^ m = (y.val - 2 ^ m) + 2 ^ (m + 1) := by omega
          rw [hsub, Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [heq, ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
      have hylt := y.val_lt; have h2m1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      refine ⟨y + h, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix'⟩, by omega⟩, ?_⟩
      rw [add_assoc, h2h, add_zero]
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← hbij]
  exact ⟨F_lo.card, rfl⟩

/-- **Linear Lower Bound on Fixed Points of `PhiPerm n`**:
for EVERY `n ≥ 2`, `2 * n - 1 ≤ Fintype.card {r : ZMod (2^n) // PhiPerm n r = r}`
(realized explicitly by `0`, `-2^k` (`0 ≤ k < n`), and `2^k / 3` (`0 ≤ k < n - 2`)). -/
theorem card_fixedPoints_PhiPerm_ge {n : ℕ} (hn : 2 ≤ n) :
    2 * n - 1 ≤ Fintype.card {r : ZMod (2 ^ n) // PhiPerm n r = r} := by
  let F : Finset (ZMod (2 ^ n)) := Finset.univ.filter (fun r => PhiPerm n r = r)
  have hcard_eq : Fintype.card {r : ZMod (2 ^ n) // PhiPerm n r = r} = F.card := by
    rw [Fintype.card_subtype]
  rw [hcard_eq]
  let S1 : Finset (ZMod (2 ^ n)) := (Finset.range n).image (fun k => PadicInt.toZModPow n (-(2 : ℤ_[2]) ^ k))
  let S2 : Finset (ZMod (2 ^ n)) :=
    (Finset.range (n - 2)).image (fun k => PadicInt.toZModPow n ((2 : ℤ_[2]) ^ k * inv3Padic))
  have hsub0 : (0 : ZMod (2 ^ n)) ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [show (0 : ZMod (2 ^ n)) = PadicInt.toZModPow n 0 by simp, PhiPerm_toZModPow, Phi_zero]
  have hsub1 : S1 ⊆ F := by
    intro r hr; rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [PhiPerm_toZModPow, Phi_fixed_neg_two_pow]
  have hsub2 : S2 ⊆ F := by
    intro r hr; rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [PhiPerm_toZModPow, Phi_fixed_two_pow_mul_inv3]
  -- Helper: `2^k * u ≡ 2^j * v (mod 2^n)` with `k, j < n` and units `u, v` forces `k = j`!
  have hval_eq_of_mod : ∀ {k j : ℕ} {u v : ℤ_[2]}, k < n → j < n → ‖u‖ = 1 → ‖v‖ = 1 →
      PadicInt.toZModPow n ((2 : ℤ_[2]) ^ k * u) = PadicInt.toZModPow n ((2 : ℤ_[2]) ^ j * v) → k = j := by
    intro k j u v hk hj hu hv heq
    have hdvd := two_pow_dvd_iff_toZModPow.mpr heq
    have hle : ‖(2 : ℤ_[2]) ^ k * u - (2 : ℤ_[2]) ^ j * v‖ ≤ (2 : ℝ) ^ (-n : ℤ) := by
      have hmem : (2 : ℤ_[2]) ^ k * u - (2 : ℤ_[2]) ^ j * v ∈ Ideal.span {((2 : ℤ_[2]) ^ n)} :=
        Ideal.mem_span_singleton.mpr hdvd
      simpa using (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) _ n).mpr hmem
    by_contra hne
    rcases lt_or_gt_of_ne hne with hkj | hjk
    · have hnorm_k : ‖(2 : ℤ_[2]) ^ k * u‖ = (2 : ℝ) ^ (-k : ℤ) := norm_two_pow_mul_unit hu
      have hnorm_j : ‖(2 : ℤ_[2]) ^ j * v‖ = (2 : ℝ) ^ (-j : ℤ) := norm_two_pow_mul_unit hv
      have htri := PadicInt.nonarchimedean ((2 : ℤ_[2]) ^ k * u - (2 : ℤ_[2]) ^ j * v) ((2 : ℤ_[2]) ^ j * v)
      rw [sub_add_cancel, hnorm_k, hnorm_j] at htri
      have h1 : (2 : ℝ) ^ (-n : ℤ) < (2 : ℝ) ^ (-k : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-j : ℤ) < (2 : ℝ) ^ (-k : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
      rcases le_max_iff.mp htri with ha | hb <;> linarith
    · have hnorm_k : ‖(2 : ℤ_[2]) ^ k * u‖ = (2 : ℝ) ^ (-k : ℤ) := norm_two_pow_mul_unit hu
      have hnorm_j : ‖(2 : ℤ_[2]) ^ j * v‖ = (2 : ℝ) ^ (-j : ℤ) := norm_two_pow_mul_unit hv
      have htri := PadicInt.nonarchimedean ((2 : ℤ_[2]) ^ j * v - (2 : ℤ_[2]) ^ k * u) ((2 : ℤ_[2]) ^ k * u)
      rw [sub_add_cancel, norm_sub_rev, hnorm_k, hnorm_j] at htri
      have h1 : (2 : ℝ) ^ (-n : ℤ) < (2 : ℝ) ^ (-j : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-k : ℤ) < (2 : ℝ) ^ (-j : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
      rcases le_max_iff.mp htri with ha | hb <;> linarith
  have hcard1 : S1.card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    have h1 : (-(2 : ℤ_[2]) ^ a) = (2 : ℤ_[2]) ^ a * (-1) := by ring
    have h2 : (-(2 : ℤ_[2]) ^ b) = (2 : ℤ_[2]) ^ b * (-1) := by ring
    dsimp only at hab; rw [h1, h2] at hab
    exact hval_eq_of_mod (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) (by simp) (by simp) hab
  have hcard2 : S2.card = n - 2 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact hval_eq_of_mod (by have := Finset.mem_range.mp ha; omega)
      (by have := Finset.mem_range.mp hb; omega) norm_inv3Padic norm_inv3Padic hab
  have h0_not_S1 : (0 : ZMod (2 ^ n)) ∉ S1 := by
    intro h0; rcases Finset.mem_image.mp h0 with ⟨k, hk, hkeq⟩
    have hkeq' : PadicInt.toZModPow n ((2 : ℤ_[2]) ^ k * (-1)) = PadicInt.toZModPow n 0 := by
      simpa [mul_neg, mul_one] using hkeq
    have hdvd := two_pow_dvd_iff_toZModPow.mpr hkeq'
    rw [sub_zero] at hdvd
    have hle : ‖(2 : ℤ_[2]) ^ k * (-1)‖ ≤ (2 : ℝ) ^ (-n : ℤ) := by
      simpa using (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) _ n).mpr (Ideal.mem_span_singleton.mpr hdvd)
    rw [norm_two_pow_mul_unit (by simp : ‖(-1 : ℤ_[2])‖ = 1)] at hle
    have hlt : (2 : ℝ) ^ (-n : ℤ) < (2 : ℝ) ^ (-k : ℤ) :=
      zpow_lt_zpow_right₀ (by norm_num) (by have := Finset.mem_range.mp hk; omega)
    linarith
  have h0_not_S2 : (0 : ZMod (2 ^ n)) ∉ S2 := by
    intro h0; rcases Finset.mem_image.mp h0 with ⟨k, hk, hkeq⟩
    have hkeq' : PadicInt.toZModPow n ((2 : ℤ_[2]) ^ k * inv3Padic) = PadicInt.toZModPow n 0 := by simpa using hkeq
    have hdvd := two_pow_dvd_iff_toZModPow.mpr hkeq'
    rw [sub_zero] at hdvd
    have hle : ‖(2 : ℤ_[2]) ^ k * inv3Padic‖ ≤ (2 : ℝ) ^ (-n : ℤ) := by
      simpa using (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) _ n).mpr (Ideal.mem_span_singleton.mpr hdvd)
    rw [norm_two_pow_mul_unit norm_inv3Padic] at hle
    have hlt : (2 : ℝ) ^ (-n : ℤ) < (2 : ℝ) ^ (-k : ℤ) :=
      zpow_lt_zpow_right₀ (by norm_num) (by have := Finset.mem_range.mp hk; omega)
    linarith
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    rcases Finset.mem_image.mp hr1 with ⟨k, hk, rfl⟩
    rcases Finset.mem_image.mp hr2 with ⟨j, hj, hjeq⟩
    have hk' : k < n := Finset.mem_range.mp hk
    have hj' : j < n - 2 := Finset.mem_range.mp hj
    have h1 : (-(2 : ℤ_[2]) ^ k) = (2 : ℤ_[2]) ^ k * (-1) := by ring
    have heq' : PadicInt.toZModPow n ((2 : ℤ_[2]) ^ k * (-1)) =
        PadicInt.toZModPow n ((2 : ℤ_[2]) ^ j * inv3Padic) := by rw [← h1]; exact hjeq.symm
    have hkj : k = j := hval_eq_of_mod hk' (by omega) (by simp) norm_inv3Padic heq'
    subst hkj
    -- Now `2^n ∣ 2^k * (-1 - inv3Padic)` ⇒ `2^(n - k) ∣ (3 * (-1 - inv3Padic)) = -4`, contradicting `n - k ≥ 3`!
    have hdvd := two_pow_dvd_iff_toZModPow.mpr heq'
    have hmul3 : (2 : ℤ_[2]) ^ n ∣ (3 * ((2 : ℤ_[2]) ^ k * (-1) - (2 : ℤ_[2]) ^ k * inv3Padic)) :=
      dvd_mul_of_dvd_right hdvd 3
    have hsimp : 3 * ((2 : ℤ_[2]) ^ k * (-1) - (2 : ℤ_[2]) ^ k * inv3Padic) = -((2 : ℤ_[2]) ^ (k + 2)) := by
      calc
        3 * ((2 : ℤ_[2]) ^ k * (-1) - (2 : ℤ_[2]) ^ k * inv3Padic)
            = -(2 : ℤ_[2]) ^ k * (3 + 3 * inv3Padic) := by ring
        _ = -(2 : ℤ_[2]) ^ k * (3 + 1) := by rw [three_mul_inv3Padic]
        _ = -((2 : ℤ_[2]) ^ (k + 2)) := by ring
    rw [hsimp] at hmul3
    have hle : ‖-((2 : ℤ_[2]) ^ (k + 2))‖ ≤ (2 : ℝ) ^ (-n : ℤ) := by
      simpa using (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) _ n).mpr (Ideal.mem_span_singleton.mpr hmul3)
    rw [norm_neg, show ‖(2 : ℤ_[2]) ^ (k + 2)‖ = (2 : ℝ) ^ (-(k + 2 : ℕ) : ℤ) by
      simpa using PadicInt.norm_p_pow (p := 2) (k + 2)] at hle
    have hlt : (2 : ℝ) ^ (-n : ℤ) < (2 : ℝ) ^ (-(k + 2 : ℕ) : ℤ) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hsub : insert (0 : ZMod (2 ^ n)) (S1 ∪ S2) ⊆ F := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | h12
    · exact hsub0
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hsub1 h1
      · exact hsub2 h2
  have h0_not_12 : (0 : ZMod (2 ^ n)) ∉ S1 ∪ S2 := by
    rw [Finset.mem_union]; push Not; exact ⟨h0_not_S1, h0_not_S2⟩
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem h0_not_12, Finset.card_union_of_disjoint hdisj12, hcard1, hcard2] at hcard_le
  omega

/-- **Finite-Order Barrier for `Phi`**:
if `Phi` had any finite order `M ≥ 1` on `ℤ_[2]` (`Phi^[M] = id`), then `Phi = Psi^[M - 1]`
would preserve `ℤ_{(2)} ∩ ℚ`, unconditionally proving that EVERY positive natural has a bounded
Collatz orbit (no divergent orbits)! -/
theorem bounded_orbits_of_Phi_finite_order {M : ℕ} (hM : 1 ≤ M)
    (hord : ∀ x : ℤ_[2], (Phi^[M]) x = x) :
    ∀ n : ℕ, 0 < n → IsBoundedOrbit n := by
  have hPhi_eq_Psi : ∀ x : ℤ_[2], Phi x = (Psi^[M - 1]) x := by
    intro x
    have hinv : ∀ k : ℕ, ∀ z : ℤ_[2], (Phi^[k]) ((Psi^[k]) z) = z := by
      intro k
      induction k with
      | zero => intro z; rfl
      | succ k ih =>
        intro z
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Phi_Psi]
    have hM_split : (M - 1).succ = M := by omega
    have hPhi_inj : Function.Injective (Phi^[M - 1]) := Phi_bijective.1.iterate (M - 1)
    apply hPhi_inj
    rw [hinv (M - 1) x, ← Function.iterate_succ_apply, hM_split, hord x]
  have hPsi_iter_loc : ∀ k : ℕ, ∀ q : ℚ, IsTwoLocal q →
      ∃ q' : ℚ, IsTwoLocal q' ∧ (Psi^[k]) (ratToPadicInt q) = ratToPadicInt q' := by
    intro k
    induction k with
    | zero => intro q hq; exact ⟨q, hq, rfl⟩
    | succ k ih =>
      intro q hq
      rcases Psi_maps_twoLocal_to_twoLocal hq with ⟨q1, hq1, hpsi1, _⟩
      rcases ih q1 hq1 with ⟨q2, hq2, hpsi2⟩
      exact ⟨q2, hq2, by rw [Function.iterate_succ_apply, hpsi1, hpsi2]⟩
  rw [← Phi_nat_isTwoLocal_iff_bounded]
  intro n _
  rw [hPhi_eq_Psi (n : ℤ_[2]), ← ratToPadicInt_natCast n]
  exact hPsi_iter_loc (M - 1) (n : ℚ) (isTwoLocal_natCast n)

end LocalPermutations

end
