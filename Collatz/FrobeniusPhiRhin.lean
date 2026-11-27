module

public import Collatz.PrimeBandPNT
public import Collatz.CycleAmplitudeComplexity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Frobenius Prime-Band Denominator Cancellation (`Φ_n`) for `{1, log 2, log 3}` (`κ = 7995 / 1000 < 8.00`)

This module formalizes two original results with zero complex contour integrals, zero
measure-theoretic machinery, and zero compiler-option overrides:

1. **The General `(ZMod p)[X]` Frobenius Prime-Band Cancellation Theorem (`frobenius_coeff_dvd_of_mod_deg_lt`)**:
   For ANY integer shift `S ∈ ℤ[X]`, any list of polynomial factors `fs : List (ℤ[X] × ℕ)`,
   any pole order `D : ℕ`, and any prime `p` satisfying
   `S.natDegree + ∑ (f, e) ∈ fs, f.natDegree * (e % p) < D % p`,
   we prove `(p : ℤ) ∣ (S * ∏ f^e).coeff (D + k * p)` for **every** integer `k ∈ ℤ` with
   `0 ≤ D + k * p`. In particular, for `p > √(M * n)` (`p ∤ a * b * c`), `p` divides `q_n` AND
   cancels completely out of `lcmUpTo (M * n)` in BOTH rational parts `P₁, P₂` of
   `∫_{a_i}^{b_i} B_n(z) / z^(D n + 1) dz`.

2. **First Live `PrimeBandPNT` `Φ_n` Diophantine Engine (`frobenius_phi_rhin_linear_form_log2_log3_7995`,
   `frobenius_phi_rhin_linear_independence_1_log2_log3_7995`, `frobenius_phi_syracuse_cycle_period_1_9`)**:
   Using ONLY the 4-factor linear polynomial
   `B_n(z) = (z - 3)^(6 n) * (z - 4)^(8 n) * (z - 6)^(6 n) * (z - 5)^(2 n)` (`D_n = 11 * n`,
   no quadratics, 3 strictly concave lobes!) and 10 explicit disjoint Frobenius prime bands
   (`4` from `(k + 1/6, k + 2/11)` and `6` from `(k + 1/2, k + 6/11)`, shrunk by `δ = 10⁻⁵`),
   `PrimeBandPNT.eventually_lcmUpTo_div_prod_primeBandProd_le_exp` (`M = 11`) cancels `6.5065%`
   of `lcmUpTo (11 * n)` (`M_eff / M < 0.9350`), slashing the linear-form exponent from
   `κ = 9.428` (zero-`Φ_n`) down to **`κ = 7995 / 1000 < 8.00`** (`-1.433` gain!).
-/

@[expose] public section

open scoped BigOperators
open Polynomial

/-!
## 1. General `(ZMod p)[X]` Frobenius Prime-Band Cancellation Theorem
-/

section FrobeniusTheorem

/-- Over `ZMod p` (`p` prime), `f ^ p = Polynomial.expand (ZMod p) p f` for every polynomial `f`. -/
theorem zmod_poly_pow_prime_eq_expand {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) :
    f ^ p = Polynomial.expand (ZMod p) p f := by
  induction f using Polynomial.induction_on' with
  | add g h hg hh =>
    rw [add_pow_char, map_add, hg, hh]
  | monomial n a =>
    rw [Polynomial.monomial_pow, ZMod.pow_card, Polynomial.expand_monomial, mul_comm]

private noncomputable def mapZMod (p : ℕ) : ℤ[X] →+* (ZMod p)[X] :=
  Polynomial.mapRingHom (Int.castRingHom (ZMod p))

private theorem natDegree_mapZMod_le (p : ℕ) (f : ℤ[X]) :
    (mapZMod p f).natDegree ≤ f.natDegree :=
  Polynomial.natDegree_map_le

/-- Factor `mapZMod p (∏ (f, e) ∈ fs, f ^ e)` as `expand p H * L` with
`L.natDegree ≤ ∑ (f, e) ∈ fs, f.natDegree * (e % p)`. -/
private theorem exists_frobenius_decomp {p : ℕ} [Fact p.Prime] (fs : List (ℤ[X] × ℕ)) :
    ∃ H L : (ZMod p)[X],
      mapZMod p (fs.map fun x => x.1 ^ x.2).prod = Polynomial.expand (ZMod p) p H * L ∧
      L.natDegree ≤ (fs.map fun x => x.1.natDegree * (x.2 % p)).sum := by
  induction fs with
  | nil =>
    refine ⟨1, 1, ?_, ?_⟩
    · simp [mapZMod]
    · simp
  | cons hd tl ih =>
    rcases ih with ⟨H, L, hEq, hDeg⟩
    rcases hd with ⟨f, e⟩
    have hsplit : e = p * (e / p) + e % p := (Nat.div_add_mod e p).symm
    have hpow : mapZMod p (f ^ e) =
        Polynomial.expand (ZMod p) p (mapZMod p f ^ (e / p)) * (mapZMod p f ^ (e % p)) := by
      conv_lhs => rw [hsplit]
      rw [pow_add, pow_mul, map_mul, map_pow, map_pow, map_pow,
        zmod_poly_pow_prime_eq_expand, ← map_pow]
    refine ⟨mapZMod p f ^ (e / p) * H, mapZMod p f ^ (e % p) * L, ?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons, map_mul, hpow, hEq, map_mul]
      ring
    · simp only [List.map_cons, List.sum_cons]
      have h1 := Polynomial.natDegree_mul_le (p := mapZMod p f ^ (e % p)) (q := L)
      have h2 := Polynomial.natDegree_pow_le (p := mapZMod p f) (n := e % p)
      have h3 := natDegree_mapZMod_le p f
      have h2' : (mapZMod p f ^ (e % p)).natDegree ≤ f.natDegree * (e % p) := by
        calc (mapZMod p f ^ (e % p)).natDegree
            ≤ (e % p) * (mapZMod p f).natDegree := h2
          _ ≤ (e % p) * f.natDegree := Nat.mul_le_mul_left _ h3
          _ = f.natDegree * (e % p) := Nat.mul_comm _ _
      omega

/-- **General Frobenius Prime-Band Cancellation Theorem**:
If `S.natDegree + ∑ (f, e) ∈ fs, f.natDegree * (e % p) < D % p` for a prime `p`, then `p`
divides the `m`-th coefficient of `S * ∏ f^e` for EVERY `m : ℕ` congruent to `D` modulo `p`
(equivalently `m = (D + k * p).toNat` for any `k : ℤ` with `0 ≤ D + k * p`). -/
theorem frobenius_coeff_dvd_of_mod_deg_lt {p : ℕ} [Fact p.Prime]
    (S : ℤ[X]) (fs : List (ℤ[X] × ℕ)) (D m : ℕ)
    (hdeg : S.natDegree + (fs.map fun x => x.1.natDegree * (x.2 % p)).sum < D % p)
    (hm : m % p = D % p) :
    (p : ℤ) ∣ (S * (fs.map fun x => x.1 ^ x.2).prod).coeff m := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rcases exists_frobenius_decomp (p := p) fs with ⟨H, L, hEq, hLDeg⟩
  set P : ℤ[X] := S * (fs.map fun x => x.1 ^ x.2).prod
  have hmap : mapZMod p P = Polynomial.expand (ZMod p) p H * (mapZMod p S * L) := by
    dsimp only [P]
    rw [map_mul, hEq]
    ring
  have hSL_deg : (mapZMod p S * L).natDegree < D % p := by
    have h1 := Polynomial.natDegree_mul_le (p := mapZMod p S) (q := L)
    have h2 := natDegree_mapZMod_le p S
    omega
  have hcoeff0 : (mapZMod p P).coeff m = 0 := by
    rw [hmap, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    by_cases hdvd : p ∣ x.1
    · rcases hdvd with ⟨q, hq⟩
      have hx2_mod : x.2 % p = D % p := by
        rw [← hm, ← hsum, hq, Nat.mul_add_mod]
      have hx2_ge : D % p ≤ x.2 := by
        rw [← hx2_mod]
        exact Nat.mod_le x.2 p
      have hL0 : (mapZMod p S * L).coeff x.2 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hSL_deg hx2_ge)
      rw [hL0, mul_zero]
    · have hH0 : (Polynomial.expand (ZMod p) p H).coeff x.1 = 0 := by
        rw [Polynomial.coeff_expand hp_pos]
        simp [hdvd]
      rw [hH0, zero_mul]
  have hcast0 : ((P.coeff m : ℤ) : ZMod p) = 0 := by
    simpa [mapZMod, Polynomial.coeff_map] using hcoeff0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (P.coeff m) p).mp hcast0

end FrobeniusTheorem

/-!
## 2. The 4-Factor Linear Base Polynomial `B(z) = (z-3)^6 (z-4)^8 (z-6)^6 (z-5)^2` (`D₁ = 11`)
-/

section BasePolynomial

private noncomputable def fac3 : ℤ[X] := X - C 3
private noncomputable def fac4 : ℤ[X] := X - C 4
private noncomputable def fac6 : ℤ[X] := X - C 6
private noncomputable def fac5 : ℤ[X] := X - C 5

/-- All-even 4-factor linear base polynomial `B(z) ∈ ℤ[X]` (`D₁ = 11`, `deg(B) = 22`). -/
private noncomputable def basePolyB : ℤ[X] :=
  fac3 ^ 6 * fac4 ^ 8 * fac6 ^ 6 * fac5 ^ 2

/-- Four quadrant shift factors `S_j(z) ∈ {1, z - 3, z - 4, (z - 3)(z - 4)}`. -/
private noncomputable def shiftPoly : Fin 4 → ℤ[X]
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => X - C 3
  | ⟨2, _⟩ => X - C 4
  | ⟨3, _⟩ => (X - C 3) * (X - C 4)

/-- Shifted polynomial family `P_n^{(j)}(z) = S_j(z) * B(z)^n` (`D_n = 11 * n`, `deg ≤ 22 * n + 2`). -/
private noncomputable def polyP (j : Fin 4) (n : ℕ) : ℤ[X] :=
  shiftPoly j * basePolyB ^ n

/-- Real evaluation of `B(z)`. -/
private def evalB (z : ℝ) : ℝ :=
  (z - 3) ^ 6 * (z - 4) ^ 8 * (z - 6) ^ 6 * (z - 5) ^ 2

private def evalShift : Fin 4 → ℝ → ℝ
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, z => z - 3
  | ⟨2, _⟩, z => z - 4
  | ⟨3, _⟩, z => (z - 3) * (z - 4)

private theorem aeval_basePolyB (z : ℝ) : Polynomial.aeval z basePolyB = evalB z := by
  simp only [basePolyB, fac3, fac4, fac6, fac5, evalB, map_mul, map_pow, map_sub, aeval_X,
    map_ofNat]

private theorem aeval_shiftPoly (j : Fin 4) (z : ℝ) :
    Polynomial.aeval z (shiftPoly j) = evalShift j z := by
  fin_cases j <;> simp [shiftPoly, evalShift, map_mul, map_sub, aeval_X, map_ofNat]

private theorem aeval_polyP (j : Fin 4) (n : ℕ) (z : ℝ) :
    Polynomial.aeval z (polyP j n) = evalShift j z * evalB z ^ n := by
  simp only [polyP, map_mul, map_pow, aeval_shiftPoly, aeval_basePolyB]

private theorem natDegree_fac3 : fac3.natDegree ≤ 1 := by unfold fac3; compute_degree!
private theorem natDegree_fac4 : fac4.natDegree ≤ 1 := by unfold fac4; compute_degree!
private theorem natDegree_fac6 : fac6.natDegree ≤ 1 := by unfold fac6; compute_degree!
private theorem natDegree_fac5 : fac5.natDegree ≤ 1 := by unfold fac5; compute_degree!

private theorem natDegree_basePolyB_le : basePolyB.natDegree ≤ 22 := by
  unfold basePolyB
  have h1 := Polynomial.natDegree_mul_le (p := fac3 ^ 6 * fac4 ^ 8 * fac6 ^ 6) (q := fac5 ^ 2)
  have h2 := Polynomial.natDegree_mul_le (p := fac3 ^ 6 * fac4 ^ 8) (q := fac6 ^ 6)
  have h3 := Polynomial.natDegree_mul_le (p := fac3 ^ 6) (q := fac4 ^ 8)
  have p3 : (fac3 ^ 6).natDegree ≤ 6 := le_trans (Polynomial.natDegree_pow_le) (by linarith [natDegree_fac3])
  have p4 : (fac4 ^ 8).natDegree ≤ 8 := le_trans (Polynomial.natDegree_pow_le) (by linarith [natDegree_fac4])
  have p6 : (fac6 ^ 6).natDegree ≤ 6 := le_trans (Polynomial.natDegree_pow_le) (by linarith [natDegree_fac6])
  have p5 : (fac5 ^ 2).natDegree ≤ 2 := le_trans (Polynomial.natDegree_pow_le) (by linarith [natDegree_fac5])
  omega

private theorem natDegree_shiftPoly_le (j : Fin 4) : (shiftPoly j).natDegree ≤ 2 := by
  fin_cases j <;> simp only [shiftPoly] <;> compute_degree!

private theorem natDegree_polyP_le (j : Fin 4) (n : ℕ) :
    (polyP j n).natDegree ≤ 22 * n + 2 := by
  unfold polyP
  have h1 := Polynomial.natDegree_mul_le (p := shiftPoly j) (q := basePolyB ^ n)
  have h2 := Polynomial.natDegree_pow_le (p := basePolyB) (n := n)
  have h3 := natDegree_basePolyB_le
  have h4 := natDegree_shiftPoly_le j
  have h2' : (basePolyB ^ n).natDegree ≤ 22 * n := by
    calc (basePolyB ^ n).natDegree ≤ n * basePolyB.natDegree := h2
      _ ≤ n * 22 := Nat.mul_le_mul_left n h3
      _ = 22 * n := Nat.mul_comm _ _
  omega

/-- Common integer residue `q_n^{(j)} = [z^(11 n)] P_n^{(j)}(z)`. -/
private noncomputable def coeffQ (j : Fin 4) (n : ℕ) : ℤ :=
  (polyP j n).coeff (11 * n)

/-- Exact rational part `P₁` in `∫_3^4 P(z) / z^(11 n + 1) dz = q * log(4/3) + P₁`. -/
private noncomputable def ratP1 (j : Fin 4) (n : ℕ) : ℚ :=
  ∑ m ∈ (Finset.range (22 * n + 3)).erase (11 * n),
    ((polyP j n).coeff m : ℚ) *
      ((4 : ℚ) ^ ((m : ℤ) - (11 * n : ℤ)) - (3 : ℚ) ^ ((m : ℤ) - (11 * n : ℤ))) /
      (((m : ℤ) - (11 * n : ℤ) : ℤ) : ℚ)

/-- Exact rational part `P₂` in `∫_4^6 P(z) / z^(11 n + 1) dz = q * log(3/2) + P₂`. -/
private noncomputable def ratP2 (j : Fin 4) (n : ℕ) : ℚ :=
  ∑ m ∈ (Finset.range (22 * n + 3)).erase (11 * n),
    ((polyP j n).coeff m : ℚ) *
      ((6 : ℚ) ^ ((m : ℤ) - (11 * n : ℤ)) - (4 : ℚ) ^ ((m : ℤ) - (11 * n : ℤ))) /
      (((m : ℤ) - (11 * n : ℤ) : ℤ) : ℚ)

/-- Exact antiderivative `F_n^{(j)}(z)` of `P_n^{(j)}(z) / z^(11 n + 1)` on `(0, ∞)`. -/
private noncomputable def antiDerivF (j : Fin 4) (n : ℕ) (z : ℝ) : ℝ :=
  (coeffQ j n : ℝ) * Real.log z +
    ∑ m ∈ (Finset.range (22 * n + 3)).erase (11 * n),
      ((polyP j n).coeff m : ℝ) * z ^ ((m : ℤ) - (11 * n : ℤ)) /
        (((m : ℤ) - (11 * n : ℤ) : ℤ) : ℝ)

private theorem hasDerivAt_zpow_div (k : ℤ) (hk : k ≠ 0) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun x : ℝ => x ^ k / (k : ℝ)) (z ^ (k - 1)) z := by
  have hd := (hasDerivAt_zpow k z (Or.inl hz)).div_const (k : ℝ)
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have heq : (k : ℝ) * z ^ (k - 1) / (k : ℝ) = z ^ (k - 1) := by field_simp [hkR]
  rwa [heq] at hd

private theorem hasDerivAt_antiDerivF (j : Fin 4) (n : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (antiDerivF j n) (evalShift j z * evalB z ^ n / z ^ (11 * n + 1)) z := by
  have hz_ne : z ≠ 0 := ne_of_gt hz
  have hlog : HasDerivAt (fun x : ℝ => (coeffQ j n : ℝ) * Real.log x)
      ((coeffQ j n : ℝ) * z⁻¹) z := (Real.hasDerivAt_log hz_ne).const_mul _
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ m ∈ (Finset.range (22 * n + 3)).erase (11 * n),
        ((polyP j n).coeff m : ℝ) * x ^ ((m : ℤ) - (11 * n : ℤ)) /
          (((m : ℤ) - (11 * n : ℤ) : ℤ) : ℝ))
      (∑ m ∈ (Finset.range (22 * n + 3)).erase (11 * n),
        ((polyP j n).coeff m : ℝ) * z ^ (((m : ℤ) - (11 * n : ℤ)) - 1)) z := by
    have h1 := HasDerivAt.fun_sum
      (u := (Finset.range (22 * n + 3)).erase (11 * n))
      (A := fun m x => ((polyP j n).coeff m : ℝ) * (x ^ ((m : ℤ) - (11 * n : ℤ)) /
          (((m : ℤ) - (11 * n : ℤ) : ℤ) : ℝ)))
      (A' := fun m => ((polyP j n).coeff m : ℝ) * z ^ (((m : ℤ) - (11 * n : ℤ)) - 1))
      (fun m hm => by
        have hne : (m : ℤ) - (11 * n : ℤ) ≠ 0 := by
          have hm' := (Finset.mem_erase.mp hm).1
          omega
        exact (hasDerivAt_zpow_div _ hne hz_ne).const_mul _)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have htot := hlog.add hsum
  have hval : (coeffQ j n : ℝ) * z⁻¹ +
      ∑ m ∈ (Finset.range (22 * n + 3)).erase (11 * n),
        ((polyP j n).coeff m : ℝ) * z ^ (((m : ℤ) - (11 * n : ℤ)) - 1) =
      evalShift j z * evalB z ^ n / z ^ (11 * n + 1) := by
    have hmem : 11 * n ∈ Finset.range (22 * n + 3) := Finset.mem_range.mpr (by omega)
    have hD_term : (coeffQ j n : ℝ) * z⁻¹ =
        ((polyP j n).coeff (11 * n) : ℝ) * z ^ ((((11 * n : ℕ) : ℤ) - (11 * n : ℤ)) - 1) := by
      simp [coeffQ]
    rw [hD_term, Finset.add_sum_erase (Finset.range (22 * n + 3))
      (fun m => ((polyP j n).coeff m : ℝ) * z ^ (((m : ℤ) - (11 * n : ℤ)) - 1)) hmem]
    have hpoly : evalShift j z * evalB z ^ n =
        ∑ m ∈ Finset.range (22 * n + 3), ((polyP j n).coeff m : ℝ) * z ^ m := by
      rw [← aeval_polyP j n z, Polynomial.aeval_eq_sum_range' (n := 22 * n + 3)
        (Nat.lt_succ_of_le (natDegree_polyP_le j n))]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Algebra.smul_def]
    rw [hpoly, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_div_assoc]
    congr 1
    have hsub : ((m : ℤ) - (11 * n : ℤ)) - 1 = (m : ℤ) - ((11 * n + 1 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_sub₀ hz_ne, zpow_natCast, zpow_natCast]
  rwa [hval] at htot

private theorem antiDerivF_sub_34 (j : Fin 4) (n : ℕ) :
    antiDerivF j n 4 - antiDerivF j n 3 =
      (coeffQ j n : ℝ) * Real.log ((4 : ℝ) / 3) + (ratP1 j n : ℝ) := by
  unfold antiDerivF ratP1
  rw [Real.log_div (by norm_num) (by norm_num), mul_sub]
  push_cast
  have hsum :
      (∑ m ∈ (Finset.range (22 * n + 3)).erase (11 * n),
          ((polyP j n).coeff m : ℝ) * (4 : ℝ) ^ ((m : ℤ) - (11 * n : ℤ)) /
            (((m : ℤ) - (11 * n : ℤ) : ℤ) : ℝ)) -
      (∑ m ∈ (Finset.range (22 * n + 3)).erase (11 * n),
          ((polyP j n).coeff m : ℝ) * (3 : ℝ) ^ ((m : ℤ) - (11 * n : ℤ)) /
            (((m : ℤ) - (11 * n : ℤ) : ℤ) : ℝ)) =
      ∑ m ∈ (Finset.range (22 * n + 3)).erase (11 * n),
          ((polyP j n).coeff m : ℝ) *
            ((4 : ℝ) ^ ((m : ℤ) - (11 * n : ℤ)) - (3 : ℝ) ^ ((m : ℤ) - (11 * n : ℤ))) /
            (((m : ℤ) - (11 * n : ℤ) : ℤ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  push_cast at hsum ⊢
  linarith

private theorem antiDerivF_sub_46 (j : Fin 4) (n : ℕ) :
    antiDerivF j n 6 - antiDerivF j n 4 =
      (coeffQ j n : ℝ) * Real.log ((3 : ℝ) / 2) + (ratP2 j n : ℝ) := by
  unfold antiDerivF ratP2
  have hlog : Real.log ((3 : ℝ) / 2) = Real.log 6 - Real.log 4 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1; norm_num
  rw [hlog, mul_sub]
  push_cast
  have hsum :
      (∑ m ∈ (Finset.range (22 * n + 3)).erase (11 * n),
          ((polyP j n).coeff m : ℝ) * (6 : ℝ) ^ ((m : ℤ) - (11 * n : ℤ)) /
            (((m : ℤ) - (11 * n : ℤ) : ℤ) : ℝ)) -
      (∑ m ∈ (Finset.range (22 * n + 3)).erase (11 * n),
          ((polyP j n).coeff m : ℝ) * (4 : ℝ) ^ ((m : ℤ) - (11 * n : ℤ)) /
            (((m : ℤ) - (11 * n : ℤ) : ℤ) : ℝ)) =
      ∑ m ∈ (Finset.range (22 * n + 3)).erase (11 * n),
          ((polyP j n).coeff m : ℝ) *
            ((6 : ℝ) ^ ((m : ℤ) - (11 * n : ℤ)) - (4 : ℝ) ^ ((m : ℤ) - (11 * n : ℤ))) /
            (((m : ℤ) - (11 * n : ℤ) : ℤ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  push_cast at hsum ⊢
  linarith

end BasePolynomial

/-!
## 3. Exact `3, 4, 6`-Adic Integrality & Frobenius `Φ_n`-Reduced Integrality
-/

section Integrality

private theorem coeff_comp_C_mul_X (p : ℤ[X]) (a : ℤ) (m : ℕ) :
    (p.comp (C a * X)).coeff m = p.coeff m * a ^ m := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hf, hg, add_mul]
  | monomial k c =>
    rw [Polynomial.monomial_comp, mul_pow, ← C_pow, ← C_mul_X_pow_eq_monomial,
      ← mul_assoc, ← C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

private theorem coeff_dvd_of_comp_C_mul_X_dvd {p : ℤ[X]} {a : ℤ} (ha : a ≠ 0) {D m : ℕ}
    (hm : m ≤ D) (hdvd : C (a ^ D) ∣ p.comp (C a * X)) :
    a ^ (D - m) ∣ p.coeff m := by
  rcases hdvd with ⟨q, hq⟩
  have hc := congrArg (fun f => f.coeff m) hq
  rw [coeff_comp_C_mul_X, Polynomial.coeff_C_mul] at hc
  have hsplit : a ^ D = a ^ (D - m) * a ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hsplit] at hc
  have hmul : (p.coeff m) * a ^ m = (a ^ (D - m) * q.coeff m) * a ^ m := by linarith
  exact ⟨q.coeff m, mul_right_cancel₀ (pow_ne_zero m ha) hmul⟩

private theorem basePolyB_comp_3_dvd : C ((3 : ℤ) ^ 11) ∣ basePolyB.comp (C 3 * X) := by
  have h3 : C (3 : ℤ) ∣ fac3.comp (C 3 * X) :=
    ⟨X - 1, by simp [fac3, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h6 : C (3 : ℤ) ∣ fac6.comp (C 3 * X) :=
    ⟨X - C 2, by simp [fac6, Polynomial.sub_comp, map_ofNat]; ring⟩
  have hp3 := pow_dvd_pow_of_dvd h3 6
  have hp6 := pow_dvd_pow_of_dvd h6 6
  have hprod : C (3 : ℤ) ^ 6 * C (3 : ℤ) ^ 6 ∣
      (fac3.comp (C 3 * X)) ^ 6 * (fac6.comp (C 3 * X)) ^ 6 := mul_dvd_mul hp3 hp6
  have hpow : C ((3 : ℤ) ^ 11) ∣ C (3 : ℤ) ^ 6 * C (3 : ℤ) ^ 6 := by
    refine ⟨C (3 : ℤ), ?_⟩
    rw [← map_pow, ← map_mul, ← map_mul]
    congr 1
  have hexp : basePolyB.comp (C 3 * X) =
      ((fac3.comp (C 3 * X)) ^ 6 * (fac6.comp (C 3 * X)) ^ 6) *
        ((fac4.comp (C 3 * X)) ^ 8 * (fac5.comp (C 3 * X)) ^ 2) := by
    simp only [basePolyB, Polynomial.mul_comp, Polynomial.pow_comp]; ring
  rw [hexp]
  exact dvd_trans hpow (dvd_mul_of_dvd_left hprod _)

private theorem basePolyB_comp_4_dvd : C ((4 : ℤ) ^ 11) ∣ basePolyB.comp (C 4 * X) := by
  have h4 : C (4 : ℤ) ∣ fac4.comp (C 4 * X) :=
    ⟨X - 1, by simp [fac4, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h6 : C (2 : ℤ) ∣ fac6.comp (C 4 * X) :=
    ⟨C 2 * X - C 3, by simp [fac6, Polynomial.sub_comp, map_ofNat]; ring⟩
  have hp4 := pow_dvd_pow_of_dvd h4 8
  have hp6 := pow_dvd_pow_of_dvd h6 6
  have hprod : C (4 : ℤ) ^ 8 * C (2 : ℤ) ^ 6 ∣
      (fac4.comp (C 4 * X)) ^ 8 * (fac6.comp (C 4 * X)) ^ 6 := mul_dvd_mul hp4 hp6
  have hpow : C ((4 : ℤ) ^ 11) = C (4 : ℤ) ^ 8 * C (2 : ℤ) ^ 6 := by
    rw [← map_pow, ← map_pow, ← map_mul]; congr 1
  rw [hpow]
  have hexp : basePolyB.comp (C 4 * X) =
      ((fac4.comp (C 4 * X)) ^ 8 * (fac6.comp (C 4 * X)) ^ 6) *
        ((fac3.comp (C 4 * X)) ^ 6 * (fac5.comp (C 4 * X)) ^ 2) := by
    simp only [basePolyB, Polynomial.mul_comp, Polynomial.pow_comp]; ring
  rw [hexp]
  exact dvd_mul_of_dvd_left hprod _

private theorem basePolyB_comp_6_dvd : C ((6 : ℤ) ^ 11) ∣ basePolyB.comp (C 6 * X) := by
  have h3 : C (3 : ℤ) ∣ fac3.comp (C 6 * X) :=
    ⟨C 2 * X - 1, by simp [fac3, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h4 : C (2 : ℤ) ∣ fac4.comp (C 6 * X) :=
    ⟨C 3 * X - C 2, by simp [fac4, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h6 : C (6 : ℤ) ∣ fac6.comp (C 6 * X) :=
    ⟨X - 1, by simp [fac6, Polynomial.sub_comp, map_ofNat]; ring⟩
  have hprod : C (3 : ℤ) ^ 6 * C (2 : ℤ) ^ 8 * C (6 : ℤ) ^ 6 ∣
      (fac3.comp (C 6 * X)) ^ 6 * (fac4.comp (C 6 * X)) ^ 8 * (fac6.comp (C 6 * X)) ^ 6 :=
    mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h3 6) (pow_dvd_pow_of_dvd h4 8))
      (pow_dvd_pow_of_dvd h6 6)
  have hpow : C ((6 : ℤ) ^ 11) ∣ C (3 : ℤ) ^ 6 * C (2 : ℤ) ^ 8 * C (6 : ℤ) ^ 6 := by
    refine ⟨C ((3 : ℤ) * (2 : ℤ) ^ 3), ?_⟩
    rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul]
    congr 1
  have hexp : basePolyB.comp (C 6 * X) =
      ((fac3.comp (C 6 * X)) ^ 6 * (fac4.comp (C 6 * X)) ^ 8 * (fac6.comp (C 6 * X)) ^ 6) *
        (fac5.comp (C 6 * X)) ^ 2 := by
    simp only [basePolyB, Polynomial.mul_comp, Polynomial.pow_comp]
  rw [hexp]
  exact dvd_trans hpow (dvd_mul_of_dvd_left hprod _)

private theorem polyP_comp_dvd (j : Fin 4) (n : ℕ) {a : ℤ}
    (hB : C (a ^ 11) ∣ basePolyB.comp (C a * X)) :
    C (a ^ (11 * n)) ∣ (polyP j n).comp (C a * X) := by
  unfold polyP
  rw [Polynomial.mul_comp, Polynomial.pow_comp]
  have hpow : C (a ^ (11 * n)) = C (a ^ 11) ^ n := by rw [← map_pow, ← pow_mul]
  rw [hpow]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hB n) _

/-- Express `polyP j n` as `shiftPoly j * ([(fac3, 6n), (fac4, 8n), (fac6, 6n), (fac5, 2n)].map ...).prod`. -/
private theorem polyP_eq_list_prod (j : Fin 4) (n : ℕ) :
    polyP j n = shiftPoly j *
      ([(fac3, 6 * n), (fac4, 8 * n), (fac6, 6 * n), (fac5, 2 * n)].map fun x => x.1 ^ x.2).prod := by
  unfold polyP basePolyB
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring

/-- Any prime `p > 3` satisfying the Frobenius condition `2 + (6n%p) + (8n%p) + (6n%p) + (2n%p) < 11n%p`
divides `(polyP j n).coeff m` whenever `m % p = (11 * n) % p`. -/
private theorem frobenius_dvd_polyP_coeff (j : Fin 4) (n m p : ℕ) [Fact p.Prime]
    (hfrob : 2 + (6 * n % p + 8 * n % p + 6 * n % p + 2 * n % p) < 11 * n % p)
    (hm : m % p = (11 * n) % p) :
    (p : ℤ) ∣ (polyP j n).coeff m := by
  rw [polyP_eq_list_prod]
  apply frobenius_coeff_dvd_of_mod_deg_lt (p := p) (shiftPoly j)
    [(fac3, 6 * n), (fac4, 8 * n), (fac6, 6 * n), (fac5, 2 * n)] (11 * n) m _ hm
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hS := natDegree_shiftPoly_le j
  have h3 := natDegree_fac3
  have h4 := natDegree_fac4
  have h6 := natDegree_fac6
  have h5 := natDegree_fac5
  have m3 : fac3.natDegree * (6 * n % p) ≤ 6 * n % p := by
    calc fac3.natDegree * (6 * n % p) ≤ 1 * (6 * n % p) := Nat.mul_le_mul_right _ h3
      _ = 6 * n % p := one_mul _
  have m4 : fac4.natDegree * (8 * n % p) ≤ 8 * n % p := by
    calc fac4.natDegree * (8 * n % p) ≤ 1 * (8 * n % p) := Nat.mul_le_mul_right _ h4
      _ = 8 * n % p := one_mul _
  have m6 : fac6.natDegree * (6 * n % p) ≤ 6 * n % p := by
    calc fac6.natDegree * (6 * n % p) ≤ 1 * (6 * n % p) := Nat.mul_le_mul_right _ h6
      _ = 6 * n % p := one_mul _
  have m5 : fac5.natDegree * (2 * n % p) ≤ 2 * n % p := by
    calc fac5.natDegree * (2 * n % p) ≤ 1 * (2 * n % p) := Nat.mul_le_mul_right _ h5
      _ = 2 * n % p := one_mul _
  omega

/-- Endpoint-cleared integer term `T_m` for `(a, b) ∈ {(3, 4), (4, 6)}`, preserving divisibility
by every prime `p > 3` that divides `(polyP j n).coeff m`. -/
private theorem endpoint_term_int_and_dvd {c : ℤ} {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    {D m : ℕ}
    (hda : m ≤ D → a ^ (D - m) ∣ c) (hdb : m ≤ D → b ^ (D - m) ∣ c) :
    ∃ T : ℤ,
      (T : ℚ) = (c : ℚ) * ((b : ℚ) ^ ((m : ℤ) - (D : ℤ)) - (a : ℚ) ^ ((m : ℤ) - (D : ℤ))) ∧
      ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ a) → ¬ ((p : ℤ) ∣ b) → (p : ℤ) ∣ c → (p : ℤ) ∣ T := by
  by_cases hlt : m < D
  · set k : ℕ := D - m
    have hle : m ≤ D := le_of_lt hlt
    rcases hda hle with ⟨qa, hqa⟩
    rcases hdb hle with ⟨qb, hqb⟩
    refine ⟨qb - qa, ?_, ?_⟩
    · have hsub : (m : ℤ) - (D : ℤ) = -(k : ℤ) := by omega
      have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
      have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
      have hqaQ : (c : ℚ) = (a : ℚ) ^ k * (qa : ℚ) := by exact_mod_cast hqa
      have hqbQ : (c : ℚ) = (b : ℚ) ^ k * (qb : ℚ) := by exact_mod_cast hqb
      rw [hsub, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, mul_sub]
      have tb : (c : ℚ) * ((b : ℚ) ^ k)⁻¹ = (qb : ℚ) := by
        rw [hqbQ]; field_simp [pow_ne_zero k hbQ]
      have ta : (c : ℚ) * ((a : ℚ) ^ k)⁻¹ = (qa : ℚ) := by
        rw [hqaQ]; field_simp [pow_ne_zero k haQ]
      rw [tb, ta]; push_cast; rfl
    · intro p hp hpa hpb hpc
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hpa_pow : ¬ ((p : ℤ) ∣ a ^ k) := fun h => hpa (hp_int.dvd_of_dvd_pow h)
      have hpb_pow : ¬ ((p : ℤ) ∣ b ^ k) := fun h => hpb (hp_int.dvd_of_dvd_pow h)
      have hdvd_qa : (p : ℤ) ∣ qa := by
        rw [hqa] at hpc
        exact (hp_int.dvd_or_dvd hpc).resolve_left hpa_pow
      have hdvd_qb : (p : ℤ) ∣ qb := by
        rw [hqb] at hpc
        exact (hp_int.dvd_or_dvd hpc).resolve_left hpb_pow
      exact dvd_sub hdvd_qb hdvd_qa
  · set k : ℕ := m - D
    refine ⟨c * (b ^ k - a ^ k), ?_, ?_⟩
    · have hsub : (m : ℤ) - (D : ℤ) = (k : ℤ) := by omega
      rw [hsub, zpow_natCast, zpow_natCast]
      push_cast; rfl
    · intro p _ _ _ hpc
      exact dvd_mul_of_dvd_left hpc _

/-- Pure-`ℕ` key divisibility lemma for squarefree prime products `Φ ∣ lcmUpTo (11 * n)`:
If `1 ≤ k ≤ 11 * n`, `Φ` is a product of distinct primes all dividing `lcmUpTo (11 * n)`,
and every prime `p ∣ Φ` with `p ∣ k` also divides `T`, then `k ∣ (lcmUpTo (11 * n) / Φ) * T`! -/
private theorem dvd_lcm_div_phi_mul {M k Φ T : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    (hΦ_dvd : Φ ∣ lcmUpTo M) (hΦ_sf : Squarefree Φ)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ Φ → p ∣ k → p ∣ T) :
    k ∣ (lcmUpTo M / Φ) * T := by
  set g : ℕ := Nat.gcd k Φ
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_left k Φ
  have hg_dvd_Φ : g ∣ Φ := Nat.gcd_dvd_right k Φ
  have hΦ_pos : 0 < Φ := Nat.pos_of_dvd_of_pos hΦ_dvd (lcmUpTo_pos M)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_Φ hΦ_pos
  -- Step 1: `g ∣ T` because `g` is squarefree and every prime dividing `g` divides `T`!
  have hg_sf : Squarefree g := hΦ_sf.squarefree_of_dvd hg_dvd_Φ
  have hg_dvd_T : g ∣ T := by
    have hsf_prod : ∏ p ∈ g.primeFactors, p = g := Nat.prod_primeFactors_of_squarefree hg_sf
    rw [← hsf_prod]
    refine Finset.prod_primes_dvd T (fun p hp => (Nat.mem_primeFactors.mp hp).1.prime) fun p hp => ?_
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp_g : p ∣ g := (Nat.mem_primeFactors.mp hp).2.1
    exact hdiv p hp_prime (dvd_trans hp_g hg_dvd_Φ) (dvd_trans hp_g hg_dvd_k)
  -- Step 2: `k / g ∣ lcmUpTo M / Φ` because `k ∣ lcmUpTo M = Φ * (lcmUpTo M / Φ)`!
  have hkg_dvd : k / g ∣ lcmUpTo M / Φ := by
    have hk_lcm : k ∣ lcmUpTo M := dvd_lcmUpTo hk1 hkM
    have hmul_eq : Φ * (lcmUpTo M / Φ) = lcmUpTo M := Nat.mul_div_cancel' hΦ_dvd
    have h1 : g * (k / g) ∣ g * ((Φ / g) * (lcmUpTo M / Φ)) := by
      rw [Nat.mul_div_cancel' hg_dvd_k, ← mul_assoc, Nat.mul_div_cancel' hg_dvd_Φ, hmul_eq]
      exact hk_lcm
    have h2 : k / g ∣ (Φ / g) * (lcmUpTo M / Φ) := (mul_dvd_mul_iff_left hg_pos.ne').mp h1
    have hcop : Nat.Coprime (k / g) (Φ / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    exact hcop.dvd_of_dvd_mul_left h2
  -- Step 3: combine `k = (k / g) * g ∣ (lcmUpTo M / Φ) * T`.
  rw [← Nat.div_mul_cancel hg_dvd_k]
  exact mul_dvd_mul hkg_dvd hg_dvd_T

/-- General Frobenius `Φ_n`-reduced integrality for BOTH `ratP1` and `ratP2`:
For ANY finite set `S : Finset ℕ` of primes `p > 3` such that every `p ∈ S` satisfies
`p ∣ lcmUpTo (11 * n)` and the Frobenius inequality `2 + (6n%p + 8n%p + 6n%p + 2n%p) < 11n%p`,
setting `Φ := ∏ p ∈ S, p` gives:
`((11 * n + 1) * (11 * n + 2) * (lcmUpTo (11 * n) / Φ)) * ratP_i ∈ ℤ`! -/
private theorem phi_reduced_mul_ratP_int (j : Fin 4) (n : ℕ) (S : Finset ℕ)
    (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_gt3 : ∀ p ∈ S, 3 < p)
    (hS_le : ∀ p ∈ S, p ≤ 11 * n)
    (hS_frob : ∀ p ∈ S, 2 + (6 * n % p + 8 * n % p + 6 * n % p + 2 * n % p) < 11 * n % p) :
    let Φ := ∏ p ∈ S, p
    let N := (11 * n + 1) * (11 * n + 2) * (lcmUpTo (11 * n) / Φ)
    (∃ z1 : ℤ, (N : ℚ) * ratP1 j n = (z1 : ℚ)) ∧
    (∃ z2 : ℤ, (N : ℚ) * ratP2 j n = (z2 : ℚ)) := by
  intro Φ N
  -- `Φ` is squarefree and divides `lcmUpTo (11 * n)`!
  have hΦ_dvd : Φ ∣ lcmUpTo (11 * n) := by
    refine Finset.prod_primes_dvd (lcmUpTo (11 * n)) (fun p hp => (hS_prime p hp).prime) fun p hp => ?_
    exact dvd_lcmUpTo (hS_prime p hp).pos (hS_le p hp)
  have hΦ_sf : Squarefree Φ := by
    have hprod_sf : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := by
      intro T
      induction T using Finset.cons_induction with
      | empty => intro _; simp
      | cons a s ha ih =>
        intro hT
        rw [Finset.prod_cons]
        have ha_p : a.Prime := hT a (Finset.mem_cons_self a s)
        have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_cons_of_mem hp)
        have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (ha_p.coprime_iff_not_dvd).mpr fun hdvd =>
              ha (((hs_p p hp).dvd_iff_eq ha_p.ne_one).mp hdvd ▸ hp)
        exact (Nat.squarefree_mul hcop).mpr ⟨ha_p.squarefree, ih hs_p⟩
    exact hprod_sf S hS_prime
  have hprime_mem : ∀ p : ℕ, p.Prime → p ∣ Φ → p ∈ S := by
    have haux : ∀ (T : Finset ℕ) (p : ℕ), p.Prime → (∀ q ∈ T, q.Prime) → p ∣ ∏ q ∈ T, q → p ∈ T := by
      intro T
      induction T using Finset.cons_induction with
      | empty =>
        intro p hp _ hdvd
        simp only [Finset.prod_empty] at hdvd
        exact absurd (Nat.eq_one_of_dvd_one hdvd) hp.ne_one
      | cons a s ha ih =>
        intro p hp hT hdvd
        rw [Finset.prod_cons] at hdvd
        rcases hp.dvd_mul.mp hdvd with hpa | hps
        · have ha_p : a.Prime := hT a (Finset.mem_cons_self a s)
          have hEq : p = a := ((ha_p.dvd_iff_eq hp.ne_one).mp hpa).symm
          rw [hEq]; exact Finset.mem_cons_self a s
        · exact Finset.mem_cons_of_mem (ih p hp (fun q hq => hT q (Finset.mem_cons_of_mem hq)) hps)
    intro p hp hdvd
    exact haux S p hp hS_prime hdvd
  -- Helper that proves integrality of `(N : ℚ) * ∑ m, coeff m * (b^(m-11n) - a^(m-11n)) / (m-11n)`
  have h_gen : ∀ (a b : ℤ), a ≠ 0 → b ≠ 0 →
      (∀ p : ℕ, p.Prime → 3 < p → ¬ ((p : ℤ) ∣ a) ∧ ¬ ((p : ℤ) ∣ b)) →
      C (a ^ 11) ∣ basePolyB.comp (C a * X) →
      C (b ^ 11) ∣ basePolyB.comp (C b * X) →
      ∃ z : ℤ, (N : ℚ) * (∑ m ∈ (Finset.range (22 * n + 3)).erase (11 * n),
        ((polyP j n).coeff m : ℚ) *
          ((b : ℚ) ^ ((m : ℤ) - (11 * n : ℤ)) - (a : ℚ) ^ ((m : ℤ) - (11 * n : ℤ))) /
          (((m : ℤ) - (11 * n : ℤ) : ℤ) : ℚ)) = (z : ℚ) := by
    intro a b ha hb hcop_ab hBa hBb
    have hterm : ∀ m ∈ (Finset.range (22 * n + 3)).erase (11 * n),
        ∃ z : ℤ, (N : ℚ) * (((polyP j n).coeff m : ℚ) *
          ((b : ℚ) ^ ((m : ℤ) - (11 * n : ℤ)) - (a : ℚ) ^ ((m : ℤ) - (11 * n : ℤ))) /
          (((m : ℤ) - (11 * n : ℤ) : ℤ) : ℚ)) = (z : ℚ) := by
      intro m hm
      have hm_ne : m ≠ 11 * n := (Finset.mem_erase.mp hm).1
      have hm_lt : m < 22 * n + 3 := Finset.mem_range.mp (Finset.mem_erase.mp hm).2
      have hda : m ≤ 11 * n → a ^ (11 * n - m) ∣ (polyP j n).coeff m := fun hle =>
        coeff_dvd_of_comp_C_mul_X_dvd ha hle (polyP_comp_dvd j n hBa)
      have hdb : m ≤ 11 * n → b ^ (11 * n - m) ∣ (polyP j n).coeff m := fun hle =>
        coeff_dvd_of_comp_C_mul_X_dvd hb hle (polyP_comp_dvd j n hBb)
      rcases endpoint_term_int_and_dvd ha hb hda hdb with ⟨T, hT_eq, hT_dvd⟩
      set kZ : ℤ := (m : ℤ) - (11 * n : ℤ)
      have hkZ_ne : kZ ≠ 0 := by omega
      set k : ℕ := kZ.natAbs
      have hk1 : 1 ≤ k := Int.natAbs_pos.mpr hkZ_ne
      have hk_le : k ≤ 11 * n + 2 := by dsimp only [k, kZ]; omega
      -- Show `(k : ℤ) ∣ (N : ℤ) * T` (hence `kZ ∣ (N : ℤ) * T`)!
      have hdvd_k : (k : ℤ) ∣ (N : ℤ) * T := by
        by_cases hk_hi : k ≤ 11 * n
        · have hNat : k ∣ (lcmUpTo (11 * n) / Φ) * T.natAbs := by
            refine dvd_lcm_div_phi_mul hk1 hk_hi hΦ_dvd hΦ_sf fun p hp hpΦ hpk => ?_
            have hpS : p ∈ S := hprime_mem p hp hpΦ
            have : Fact p.Prime := ⟨hp⟩
            have hmod : m % p = (11 * n) % p := by
              have h1 : (p : ℤ) ∣ kZ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpk)
              have h2 : (m : ℤ) % (p : ℤ) = ((11 * n : ℕ) : ℤ) % (p : ℤ) :=
                Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by simpa [kZ] using h1))
              exact_mod_cast h2
            have hcoeff_dvd : (p : ℤ) ∣ (polyP j n).coeff m :=
              frobenius_dvd_polyP_coeff j n m p (hS_frob p hpS) hmod
            have ⟨hpa, hpb⟩ := hcop_ab p hp (hS_gt3 p hpS)
            exact Int.natCast_dvd.mp (hT_dvd p hp hpa hpb hcoeff_dvd)
          have hNat' : k ∣ N * T.natAbs := by
            dsimp only [N]
            rw [mul_assoc]
            exact dvd_mul_of_dvd_right hNat _
          exact Int.dvd_natAbs.mp (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Int.natCast_dvd_natCast.mpr hNat')
        · have hcases : k = 11 * n + 1 ∨ k = 11 * n + 2 := by omega
          have hkN : k ∣ N := by
            dsimp only [N]
            rcases hcases with hk1' | hk2'
            · rw [hk1']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
            · rw [hk2']; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
          exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hkN) T
      have hkZ_dvd : kZ ∣ (N : ℤ) * T := Int.natAbs_dvd.mp hdvd_k
      rcases hkZ_dvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hT_eq' : (T : ℚ) = ((polyP j n).coeff m : ℚ) * ((b : ℚ) ^ kZ - (a : ℚ) ^ kZ) := by
        simpa [kZ] using hT_eq
      change (N : ℚ) * (((polyP j n).coeff m : ℚ) * ((b : ℚ) ^ kZ - (a : ℚ) ^ kZ) / (kZ : ℚ)) = (q : ℚ)
      rw [← hT_eq', ← mul_div_assoc]
      have hkQ : (kZ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hkZ_ne
      have hqQ : (N : ℚ) * (T : ℚ) = (kZ : ℚ) * (q : ℚ) := by exact_mod_cast hq
      rw [hqQ]; field_simp [hkQ]
    choose f hf using hterm
    refine ⟨∑ m ∈ ((Finset.range (22 * n + 3)).erase (11 * n)).attach, f m.1 m.2, ?_⟩
    rw [Finset.mul_sum, ← Finset.sum_attach (s := (Finset.range (22 * n + 3)).erase (11 * n))]
    push_cast
    exact Finset.sum_congr rfl fun m _ => by simpa using hf m.1 m.2
  have hcop34 : ∀ p : ℕ, p.Prime → 3 < p → ¬ ((p : ℤ) ∣ 3) ∧ ¬ ((p : ℤ) ∣ 4) := by
    intro p hp hp3
    constructor <;> intro h
    · have h' : p ∣ 3 := by exact_mod_cast h
      have := Nat.le_of_dvd (by decide) h'; omega
    · have h' : p ∣ 2 * 2 := by exact_mod_cast h
      have h2 : p ∣ 2 := (hp.dvd_mul.mp h').elim id id
      have := Nat.le_of_dvd (by decide) h2; omega
  have hcop46 : ∀ p : ℕ, p.Prime → 3 < p → ¬ ((p : ℤ) ∣ 4) ∧ ¬ ((p : ℤ) ∣ 6) := by
    intro p hp hp3
    constructor <;> intro h
    · have h' : p ∣ 2 * 2 := by exact_mod_cast h
      have h2 : p ∣ 2 := (hp.dvd_mul.mp h').elim id id
      have := Nat.le_of_dvd (by decide) h2; omega
    · have h' : p ∣ 2 * 3 := by exact_mod_cast h
      rcases hp.dvd_mul.mp h' with h2 | h3
      · have := Nat.le_of_dvd (by decide) h2; omega
      · have := Nat.le_of_dvd (by decide) h3; omega
  exact ⟨h_gen 3 4 (by norm_num) (by norm_num) hcop34 basePolyB_comp_3_dvd basePolyB_comp_4_dvd,
         h_gen 4 6 (by norm_num) (by norm_num) hcop46 basePolyB_comp_4_dvd basePolyB_comp_6_dvd⟩

end Integrality

/-!
## 4. The 10 Explicit Shrunk Frobenius Prime Bands & `PrimeBandPNT` Cancellation (`M_eff / 11 < 0.9350`)
-/

section TenFrobeniusBands

/-- Left endpoints `a_i` of the 10 disjoint shrunk Frobenius bands (`δ = 10⁻⁵`):
4 from `(k + 1/6, k + 2/11)` (`k = 0..3`) and 6 from `(k + 1/2, k + 6/11)` (`k = 0..5`). -/
private noncomputable def bandA : Fin 10 → ℝ
  | ⟨0, _⟩ => (1 : ℝ) / 6 + 1 / 100000
  | ⟨1, _⟩ => (1 : ℝ) / 2 + 1 / 100000
  | ⟨2, _⟩ => (7 : ℝ) / 6 + 1 / 100000
  | ⟨3, _⟩ => (3 : ℝ) / 2 + 1 / 100000
  | ⟨4, _⟩ => (13 : ℝ) / 6 + 1 / 100000
  | ⟨5, _⟩ => (5 : ℝ) / 2 + 1 / 100000
  | ⟨6, _⟩ => (19 : ℝ) / 6 + 1 / 100000
  | ⟨7, _⟩ => (7 : ℝ) / 2 + 1 / 100000
  | ⟨8, _⟩ => (9 : ℝ) / 2 + 1 / 100000
  | ⟨9, _⟩ => (11 : ℝ) / 2 + 1 / 100000

/-- Right endpoints `b_i` of the 10 disjoint shrunk Frobenius bands (`δ = 10⁻⁵`). -/
private noncomputable def bandB : Fin 10 → ℝ
  | ⟨0, _⟩ => (2 : ℝ) / 11 - 1 / 100000
  | ⟨1, _⟩ => (6 : ℝ) / 11 - 1 / 100000
  | ⟨2, _⟩ => (13 : ℝ) / 11 - 1 / 100000
  | ⟨3, _⟩ => (17 : ℝ) / 11 - 1 / 100000
  | ⟨4, _⟩ => (24 : ℝ) / 11 - 1 / 100000
  | ⟨5, _⟩ => (28 : ℝ) / 11 - 1 / 100000
  | ⟨6, _⟩ => (35 : ℝ) / 11 - 1 / 100000
  | ⟨7, _⟩ => (39 : ℝ) / 11 - 1 / 100000
  | ⟨8, _⟩ => (50 : ℝ) / 11 - 1 / 100000
  | ⟨9, _⟩ => (61 : ℝ) / 11 - 1 / 100000

private theorem bandA_pos (i : Fin 10) : 0 < bandA i := by
  fin_cases i <;> simp only [bandA] <;> norm_num

private theorem bandA_lt_bandB (i : Fin 10) : bandA i < bandB i := by
  fin_cases i <;> simp only [bandA, bandB] <;> norm_num

private theorem bandA_inv_le_11 (i : Fin 10) : 1 / bandA i ≤ (11 : ℝ) := by
  fin_cases i <;> simp only [bandA] <;> norm_num

private theorem bandB_le_6 (i : Fin 10) : bandB i ≤ 6 := by
  fin_cases i <;> simp only [bandB] <;> norm_num

private theorem bandB_lt_next_bandA {i j : Fin 10} (hij : i < j) : bandB i < bandA j := by
  fin_cases i <;> fin_cases j <;> simp only [bandA, bandB] at * <;> first | contradiction | norm_num

/-- Pairwise disjointness of the 10 prime-band sets for every `n : ℕ`. -/
private theorem bands_pairwiseDisjoint (n : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 10)) : Set (Fin 10))
      (fun i => primeBandSet n (bandA i) (bandB i)) := by
  intro i _ j _ hij
  change Disjoint (primeBandSet n (bandA i) (bandB i)) (primeBandSet n (bandA j) (bandB j))
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have hpi' := (mem_primeBandSet_iff (bandA_pos i) (lt_trans (bandA_pos i) (bandA_lt_bandB i))).mp hpi
  have hpj' := (mem_primeBandSet_iff (bandA_pos j) (lt_trans (bandA_pos j) (bandA_lt_bandB j))).mp hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hsep := bandB_lt_next_bandA hlt
    have h1 : (n : ℝ) / bandB i < (p : ℝ) := hpi'.2.1
    have h2 : (p : ℝ) ≤ (n : ℝ) / bandA j := hpj'.2.2
    have h3 : (n : ℝ) / bandA j < (n : ℝ) / bandB i := by
      have hn : 0 < (n : ℝ) := by
        by_contra h0
        push Not at h0
        have hn0 : (n : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg n)
        rw [hn0, zero_div] at h2
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpj'.1.pos
        linarith
      exact div_lt_div_of_pos_left hn (lt_trans (bandA_pos i) (bandA_lt_bandB i)) hsep
    linarith
  · have hsep := bandB_lt_next_bandA hgt
    have h1 : (n : ℝ) / bandB j < (p : ℝ) := hpj'.2.1
    have h2 : (p : ℝ) ≤ (n : ℝ) / bandA i := hpi'.2.2
    have h3 : (n : ℝ) / bandA i < (n : ℝ) / bandB j := by
      have hn : 0 < (n : ℝ) := by
        by_contra h0
        push Not at h0
        have hn0 : (n : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg n)
        rw [hn0, zero_div] at h2
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpi'.1.pos
        linarith
      exact div_lt_div_of_pos_left hn (lt_trans (bandA_pos j) (bandA_lt_bandB j)) hsep
    linarith

/-- Helper: if `(q : ℝ) * p ≤ m` and `m < (q + 1 : ℝ) * p` (with `p > 0`), then `m % p = m - q * p`. -/
private theorem nat_mod_eq_sub_of_bounds {m p q : ℕ} (_hp : 0 < p)
    (hlo : (q : ℝ) * (p : ℝ) ≤ (m : ℝ)) (hhi : (m : ℝ) < ((q : ℝ) + 1) * (p : ℝ)) :
    m % p = m - q * p := by
  have hloN : q * p ≤ m := by exact_mod_cast hlo
  have hhiN : m < (q + 1) * p := by
    have : (m : ℝ) < (((q + 1) * p : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hdiv : m / p = q := by
    apply Nat.div_eq_of_lt_le
    · simpa [mul_comm] using hloN
    · simpa [mul_comm] using hhiN
  have hmod := Nat.div_add_mod m p
  rw [hdiv, mul_comm] at hmod
  omega

/-- Family-1 Frobenius check: every `p ∈ primeBandSet n (k + 1/6 + 10⁻⁵) (k + 2/11 - 10⁻⁵)`
with `n ≥ 180000` (and `k ≤ 3`) satisfies `2 + (6n%p + 8n%p + 6n%p + 2n%p) < 11n%p`. -/
private theorem frobenius_family1 {n p k : ℕ} (hn : 180000 ≤ n) (hk : k ≤ 3)
    (hp : p ∈ primeBandSet n ((k : ℝ) + 1 / 6 + 1 / 100000) ((k : ℝ) + 2 / 11 - 1 / 100000)) :
    3 < p ∧ p ≤ 11 * n ∧ 2 + (6 * n % p + 8 * n % p + 6 * n % p + 2 * n % p) < 11 * n % p := by
  have ha : 0 < (k : ℝ) + 1 / 6 + 1 / 100000 := by positivity
  have hb : 0 < (k : ℝ) + 2 / 11 - 1 / 100000 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmem := (mem_primeBandSet_iff ha hb).mp hp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hmem.1.pos
  have hlo : ((k : ℝ) + 1 / 6 + 1 / 100000) * p ≤ n := by
    have h := (le_div_iff₀ ha).mp hmem.2.2; linarith
  have hhi : (n : ℝ) < ((k : ℝ) + 2 / 11 - 1 / 100000) * p := by
    have h := (div_lt_iff₀ hb).mp hmem.2.1; linarith
  have hkR : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  have hnR : (180000 : ℝ) ≤ n := by exact_mod_cast hn
  have hp_gt : (27273 : ℝ) < p := by nlinarith
  have hp3 : 3 < p := by
    have : (3 : ℝ) < p := by linarith
    exact_mod_cast this
  have hp11 : p ≤ 11 * n := by
    have : (p : ℝ) ≤ ((11 * n : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have h6 := nat_mod_eq_sub_of_bounds hmem.1.pos (m := 6 * n) (q := 6 * k + 1)
    (by push_cast; nlinarith) (by push_cast; nlinarith)
  have h8 := nat_mod_eq_sub_of_bounds hmem.1.pos (m := 8 * n) (q := 8 * k + 1)
    (by push_cast; nlinarith) (by push_cast; nlinarith)
  have h2 := nat_mod_eq_sub_of_bounds hmem.1.pos (m := 2 * n) (q := 2 * k)
    (by push_cast; nlinarith) (by push_cast; nlinarith)
  have h11 := nat_mod_eq_sub_of_bounds hmem.1.pos (m := 11 * n) (q := 11 * k + 1)
    (by push_cast; nlinarith) (by push_cast; nlinarith)
  refine ⟨hp3, hp11, ?_⟩
  rw [h6, h8, h2, h11]
  have h6le : (6 * k + 1) * p ≤ 6 * n := by
    have : (((6 * k + 1) * p : ℕ) : ℝ) ≤ ((6 * n : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have h8le : (8 * k + 1) * p ≤ 8 * n := by
    have : (((8 * k + 1) * p : ℕ) : ℝ) ≤ ((8 * n : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have h2le : (2 * k) * p ≤ 2 * n := by
    have : (((2 * k) * p : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have h11le : (11 * k + 1) * p ≤ 11 * n := by
    have : (((11 * k + 1) * p : ℕ) : ℝ) ≤ ((11 * n : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have hgap : 2 + 11 * n < (11 * k + 2) * p := by
    have : ((2 + 11 * n : ℕ) : ℝ) < (((11 * k + 2) * p : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have hlin : (6 * k + 1) * p + (8 * k + 1) * p + (6 * k + 1) * p + (2 * k) * p =
      (11 * k + 1) * p + (11 * k + 2) * p := by ring
  omega

/-- Family-2 Frobenius check: every `p ∈ primeBandSet n (k + 1/2 + 10⁻⁵) (k + 6/11 - 10⁻⁵)`
with `n ≥ 180000` (and `k ≤ 5`) satisfies `2 + (6n%p + 8n%p + 6n%p + 2n%p) < 11n%p`. -/
private theorem frobenius_family2 {n p k : ℕ} (hn : 180000 ≤ n) (hk : k ≤ 5)
    (hp : p ∈ primeBandSet n ((k : ℝ) + 1 / 2 + 1 / 100000) ((k : ℝ) + 6 / 11 - 1 / 100000)) :
    3 < p ∧ p ≤ 11 * n ∧ 2 + (6 * n % p + 8 * n % p + 6 * n % p + 2 * n % p) < 11 * n % p := by
  have ha : 0 < (k : ℝ) + 1 / 2 + 1 / 100000 := by positivity
  have hb : 0 < (k : ℝ) + 6 / 11 - 1 / 100000 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmem := (mem_primeBandSet_iff ha hb).mp hp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hmem.1.pos
  have hlo : ((k : ℝ) + 1 / 2 + 1 / 100000) * p ≤ n := by
    have h := (le_div_iff₀ ha).mp hmem.2.2; linarith
  have hhi : (n : ℝ) < ((k : ℝ) + 6 / 11 - 1 / 100000) * p := by
    have h := (div_lt_iff₀ hb).mp hmem.2.1; linarith
  have hkR : (k : ℝ) ≤ 5 := by exact_mod_cast hk
  have hnR : (180000 : ℝ) ≤ n := by exact_mod_cast hn
  have hp_gt : (27273 : ℝ) < p := by nlinarith
  have hp3 : 3 < p := by
    have : (3 : ℝ) < p := by linarith
    exact_mod_cast this
  have hp11 : p ≤ 11 * n := by
    have : (p : ℝ) ≤ ((11 * n : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have h6 := nat_mod_eq_sub_of_bounds hmem.1.pos (m := 6 * n) (q := 6 * k + 3)
    (by push_cast; nlinarith) (by push_cast; nlinarith)
  have h8 := nat_mod_eq_sub_of_bounds hmem.1.pos (m := 8 * n) (q := 8 * k + 4)
    (by push_cast; nlinarith) (by push_cast; nlinarith)
  have h2 := nat_mod_eq_sub_of_bounds hmem.1.pos (m := 2 * n) (q := 2 * k + 1)
    (by push_cast; nlinarith) (by push_cast; nlinarith)
  have h11 := nat_mod_eq_sub_of_bounds hmem.1.pos (m := 11 * n) (q := 11 * k + 5)
    (by push_cast; nlinarith) (by push_cast; nlinarith)
  refine ⟨hp3, hp11, ?_⟩
  rw [h6, h8, h2, h11]
  have h6le : (6 * k + 3) * p ≤ 6 * n := by
    have : (((6 * k + 3) * p : ℕ) : ℝ) ≤ ((6 * n : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have h8le : (8 * k + 4) * p ≤ 8 * n := by
    have : (((8 * k + 4) * p : ℕ) : ℝ) ≤ ((8 * n : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have h2le : (2 * k + 1) * p ≤ 2 * n := by
    have : (((2 * k + 1) * p : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have h11le : (11 * k + 5) * p ≤ 11 * n := by
    have : (((11 * k + 5) * p : ℕ) : ℝ) ≤ ((11 * n : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have hgap : 2 + 11 * n < (11 * k + 6) * p := by
    have : ((2 + 11 * n : ℕ) : ℝ) < (((11 * k + 6) * p : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have hlin : (6 * k + 3) * p + (8 * k + 4) * p + (6 * k + 3) * p + (2 * k + 1) * p =
      (11 * k + 5) * p + (11 * k + 6) * p := by ring
  omega

/-- Combined 10-band prime set `phiSet n` and product `phiProd n = ∏_{i : Fin 10} primeBandProd n (bandA i) (bandB i)`. -/
private noncomputable def phiSet (n : ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun i : Fin 10 => primeBandSet n (bandA i) (bandB i)

private noncomputable def phiProd (n : ℕ) : ℕ :=
  ∏ i : Fin 10, primeBandProd n (bandA i) (bandB i)

private theorem prod_phiSet_eq_phiProd (n : ℕ) :
    ∏ p ∈ phiSet n, p = phiProd n := by
  unfold phiSet phiProd primeBandProd
  rw [Finset.prod_biUnion]
  intro i _ j _ hij
  exact bands_pairwiseDisjoint n (Finset.mem_coe.mpr (Finset.mem_univ i))
    (Finset.mem_coe.mpr (Finset.mem_univ j)) hij

/-- Effective `Φ_n`-reduced integer multiplier `effDen n = (11*n+1)*(11*n+2)*(lcmUpTo(11*n) / phiProd n)`. -/
private noncomputable def effDen (n : ℕ) : ℕ :=
  (11 * n + 1) * (11 * n + 2) * (lcmUpTo (11 * n) / phiProd n)

private theorem effDen_pos (n : ℕ) : 0 < effDen n := by
  unfold effDen
  have hΦ_dvd : phiProd n ∣ lcmUpTo (11 * n) := by
    rw [← prod_phiSet_eq_phiProd]
    refine Finset.prod_primes_dvd (lcmUpTo (11 * n)) ?_ ?_
    · intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
      exact (prime_of_mem_primeBandSet hpi).prime
    · intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
      have hmem := (mem_primeBandSet_iff (bandA_pos i) (lt_trans (bandA_pos i) (bandA_lt_bandB i))).mp hpi
      have hp_le : p ≤ 11 * n := by
        have h1 : (p : ℝ) ≤ (n : ℝ) / bandA i := hmem.2.2
        have h2 : (n : ℝ) / bandA i ≤ (11 : ℝ) * n := by
          rw [div_eq_mul_inv]
          have hinv : (bandA i)⁻¹ ≤ 11 := by simpa [one_div] using bandA_inv_le_11 i
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have h3 : (p : ℝ) ≤ ((11 * n : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h3
      exact dvd_lcmUpTo hmem.1.pos hp_le
  have hdiv_pos : 0 < lcmUpTo (11 * n) / phiProd n :=
    Nat.div_pos (Nat.le_of_dvd (lcmUpTo_pos _) hΦ_dvd)
      (Nat.pos_of_dvd_of_pos hΦ_dvd (lcmUpTo_pos _))
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hdiv_pos

/-- Unified Frobenius verification across all 10 explicit shrunk bands. -/
private theorem frobenius_band_props {n p : ℕ} (hn : 180000 ≤ n) (i : Fin 10)
    (hpi : p ∈ primeBandSet n (bandA i) (bandB i)) :
    3 < p ∧ p ≤ 11 * n ∧ 2 + (6 * n % p + 8 * n % p + 6 * n % p + 2 * n % p) < 11 * n % p := by
  fin_cases i
  · exact frobenius_family1 hn (k := 0) (by decide)
      (by convert hpi using 2 <;> [unfold bandA; unfold bandB] <;> norm_num)
  · exact frobenius_family2 hn (k := 0) (by decide)
      (by convert hpi using 2 <;> [unfold bandA; unfold bandB] <;> norm_num)
  · exact frobenius_family1 hn (k := 1) (by decide)
      (by convert hpi using 2 <;> [unfold bandA; unfold bandB] <;> norm_num)
  · exact frobenius_family2 hn (k := 1) (by decide)
      (by convert hpi using 2 <;> [unfold bandA; unfold bandB] <;> norm_num)
  · exact frobenius_family1 hn (k := 2) (by decide)
      (by convert hpi using 2 <;> [unfold bandA; unfold bandB] <;> norm_num)
  · exact frobenius_family2 hn (k := 2) (by decide)
      (by convert hpi using 2 <;> [unfold bandA; unfold bandB] <;> norm_num)
  · exact frobenius_family1 hn (k := 3) (by decide)
      (by convert hpi using 2 <;> [unfold bandA; unfold bandB] <;> norm_num)
  · exact frobenius_family2 hn (k := 3) (by decide)
      (by convert hpi using 2 <;> [unfold bandA; unfold bandB] <;> norm_num)
  · exact frobenius_family2 hn (k := 4) (by decide)
      (by convert hpi using 2 <;> [unfold bandA; unfold bandB] <;> norm_num)
  · exact frobenius_family2 hn (k := 5) (by decide)
      (by convert hpi using 2 <;> [unfold bandA; unfold bandB] <;> norm_num)

/-- For ALL `n ≥ 180000` and ALL `j : Fin 4`, `effDen n * ratP1 j n ∈ ℤ` and `effDen n * ratP2 j n ∈ ℤ`! -/
private theorem effDen_mul_ratP_int (j : Fin 4) {n : ℕ} (hn : 180000 ≤ n) :
    (∃ z1 : ℤ, (effDen n : ℚ) * ratP1 j n = (z1 : ℚ)) ∧
    (∃ z2 : ℤ, (effDen n : ℚ) * ratP2 j n = (z2 : ℚ)) := by
  have hmain := phi_reduced_mul_ratP_int j n (phiSet n)
    (fun p hp => by
      rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
      exact prime_of_mem_primeBandSet hpi)
    (fun p hp => by
      rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
      exact (frobenius_band_props hn i hpi).1)
    (fun p hp => by
      rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
      exact (frobenius_band_props hn i hpi).2.1)
    (fun p hp => by
      rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
      exact (frobenius_band_props hn i hpi).2.2)
  simpa only [effDen, prod_phiSet_eq_phiProd] using hmain

/-- Exact rational arithmetic verification of the 10-band saving:
`11 - ∑_{i : Fin 10} (1 / bandA i - 1 / bandB i) < 102844 / 10000`. -/
private theorem ten_band_rate_lt :
    (11 : ℝ) - ∑ i : Fin 10, (1 / bandA i - 1 / bandB i) < 102844 / 10000 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, bandA, bandB]
  norm_num

/-- Elementary 8-term Taylor upper bound on `Real.exp y` for `0 ≤ y ≤ 1`. -/
private theorem exp_le_taylor8 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤ (∑ m ∈ Finset.range 8, y ^ m / (m.factorial : ℝ)) +
      y ^ 8 * (9 / (Nat.factorial 8 * 8 : ℝ)) := by
  have hb := Real.exp_bound (x := y) (n := 8) (by rw [abs_of_nonneg hy0]; exact hy1) (by decide)
  rw [abs_le] at hb
  have h1 := hb.2
  rw [abs_of_nonneg hy0] at h1
  have h9 : ((8 : ℕ).succ : ℝ) / ((Nat.factorial 8 : ℝ) * (8 : ℕ)) =
      9 / (Nat.factorial 8 * 8 : ℝ) := by norm_num
  rw [h9] at h1
  linarith

/-- Certified rational bound `Real.exp (102845 / 10000) ≤ 29285`. -/
private theorem exp_102845_le : Real.exp ((102845 : ℝ) / 10000) ≤ 29285 := by
  have h1 : Real.exp ((102845 : ℝ) / 110000) ≤ 254715 / 100000 := by
    have ht := exp_le_taylor8 (y := 102845 / 110000) (by norm_num) (by norm_num)
    have hnum : (∑ m ∈ Finset.range 8, ((102845 : ℝ) / 110000) ^ m / (m.factorial : ℝ)) +
        ((102845 : ℝ) / 110000) ^ 8 * (9 / (Nat.factorial 8 * 8 : ℝ)) ≤ 254715 / 100000 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    exact le_trans ht hnum
  have hsplit : Real.exp ((102845 : ℝ) / 10000) = (Real.exp ((102845 : ℝ) / 110000)) ^ 11 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hsplit]
  calc (Real.exp ((102845 : ℝ) / 110000)) ^ 11
      ≤ (254715 / 100000 : ℝ) ^ 11 := pow_le_pow_left₀ (Real.exp_pos _).le h1 11
    _ ≤ 29285 := by norm_num

/-- **Live `PrimeBandPNT` `Φ_n` Asymptotic Bound**: eventually `effDen n ≤ 29285 ^ n`! -/
private theorem eventually_effDen_le_29285_pow :
    ∃ N₀ : ℕ, 180000 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → (effDen n : ℝ) ≤ (29285 : ℝ) ^ n := by
  have hPNT := eventually_lcmUpTo_div_prod_primeBandProd_le_exp
    (s := (Finset.univ : Finset (Fin 10))) (a := bandA) (b := bandB) (M := 11) (by decide)
    (fun i _ => bandA_pos i)
    (fun i _ => le_of_lt (bandA_lt_bandB i))
    (fun i _ => bandA_inv_le_11 i)
    bands_pairwiseDisjoint
    (L := 102844 / 10000) ten_band_rate_lt
  -- Absorb `(11*n + 1)*(11*n + 2) ≤ exp(n / 10000)` eventually (via `e^x ≥ x^3 / 6` for `x ≥ 0`)!
  have hpoly : ∀ᶠ n : ℕ in Filter.atTop,
      (((11 * n + 1) * (11 * n + 2) : ℕ) : ℝ) ≤ Real.exp ((1 : ℝ) / 10000 * (n : ℝ)) := by
    rw [Filter.eventually_atTop]
    refine ⟨10 ^ 15, fun n hn => ?_⟩
    have hnR : (10 ^ 15 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hx : (0 : ℝ) ≤ (1 : ℝ) / 10000 * (n : ℝ) := by positivity
    have hcube := Real.sum_le_exp_of_nonneg hx 4
    have hsum : (∑ i ∈ Finset.range 4, ((1 : ℝ) / 10000 * (n : ℝ)) ^ i / (i.factorial : ℝ)) =
        1 + (1 / 10000) * n + (1 / 10000 * n) ^ 2 / 2 + (1 / 10000 * n) ^ 3 / 6 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
    rw [hsum] at hcube
    have hge : (((11 * n + 1) * (11 * n + 2) : ℕ) : ℝ) ≤ ((1 : ℝ) / 10000 * (n : ℝ)) ^ 3 / 6 := by
      push_cast
      have h1 : (11 * (n : ℝ) + 1) * (11 * n + 2) ≤ 144 * n ^ 2 := by nlinarith
      have h2 : 144 * (n : ℝ) ^ 2 ≤ ((1 : ℝ) / 10000 * n) ^ 3 / 6 := by
        have h3 : (144 * 6 * 10 ^ 12 : ℝ) ≤ n := by linarith
        nlinarith [sq_nonneg (n : ℝ)]
      linarith
    have hnn : (0 : ℝ) ≤ 1 + (1 / 10000) * (n : ℝ) + (1 / 10000 * (n : ℝ)) ^ 2 / 2 := by positivity
    linarith
  have hcomb := (hPNT.and hpoly).and (Filter.eventually_ge_atTop 180000)
  rw [Filter.eventually_atTop] at hcomb
  rcases hcomb with ⟨N₀, hN₀⟩
  refine ⟨N₀, (hN₀ N₀ le_rfl).2, fun n hn => ?_⟩
  rcases hN₀ n hn with ⟨⟨h1, h2⟩, _⟩
  unfold effDen
  rw [Nat.cast_mul]
  calc (((11 * n + 1) * (11 * n + 2) : ℕ) : ℝ) * ((lcmUpTo (11 * n) / phiProd n : ℕ) : ℝ)
      ≤ Real.exp ((1 : ℝ) / 10000 * (n : ℝ)) * Real.exp ((102844 / 10000 : ℝ) * (n : ℝ)) :=
        mul_le_mul h2 (by simpa only [phiProd] using h1) (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp ((102845 : ℝ) / 10000 * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ = (Real.exp ((102845 : ℝ) / 10000)) ^ n := by rw [mul_comm, Real.exp_nat_mul]
    _ ≤ (29285 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le exp_102845_le n

end TenFrobeniusBands

/-!
## 5. Positive-Coefficient Saddle Bound on `|q_n^{(j)}|` and Exact Alternating Signs
-/

section SaddleAndSigns

/-- Positive-coefficient companion `posPolyB(X) = B(-X) = (X+3)^6 (X+4)^8 (X+6)^6 (X+5)^2`. -/
private noncomputable def posPolyB : ℤ[X] :=
  (X + C 3) ^ 6 * (X + C 4) ^ 8 * (X + C 6) ^ 6 * (X + C 5) ^ 2

private noncomputable def posShiftPoly : Fin 4 → ℤ[X]
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => X + C 3
  | ⟨2, _⟩ => X + C 4
  | ⟨3, _⟩ => (X + C 3) * (X + C 4)

private def shiftDeg : Fin 4 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2

private noncomputable def posPolyP (j : Fin 4) (n : ℕ) : ℤ[X] :=
  posShiftPoly j * posPolyB ^ n

/-- Predicate: `p` has strictly positive coefficients on `[0, d]` and vanishes above `d`. -/
private def AllPosUpTo (d : ℕ) (p : ℤ[X]) : Prop :=
  (∀ m, m ≤ d → 0 < p.coeff m) ∧ (∀ m, d < m → p.coeff m = 0)

private theorem allPosUpTo_one : AllPosUpTo 0 (1 : ℤ[X]) := by
  constructor
  · intro m hm
    have hm0 : m = 0 := by omega
    subst hm0; simp
  · intro m hm
    simp [Polynomial.coeff_one, Nat.ne_of_gt hm]

private theorem allPosUpTo_X_add_C {c : ℤ} (hc : 0 < c) : AllPosUpTo 1 (X + C c) := by
  constructor
  · intro m hm
    rcases m with _ | _ | m
    · rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]; simpa using hc
    · rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]; simp
    · omega
  · intro m hm
    rcases m with _ | _ | m
    · omega
    · omega
    · rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]; simp

private theorem allPosUpTo_mul {d₁ d₂ : ℕ} {p q : ℤ[X]}
    (hp : AllPosUpTo d₁ p) (hq : AllPosUpTo d₂ q) :
    AllPosUpTo (d₁ + d₂) (p * q) := by
  constructor
  · intro m hm
    rw [Polynomial.coeff_mul]
    have hnn : ∀ x ∈ Finset.antidiagonal m, 0 ≤ p.coeff x.1 * q.coeff x.2 := by
      intro x _
      have hp0 : 0 ≤ p.coeff x.1 := by
        by_cases h1 : x.1 ≤ d₁
        · exact le_of_lt (hp.1 x.1 h1)
        · rw [hp.2 x.1 (by omega)]
      have hq0 : 0 ≤ q.coeff x.2 := by
        by_cases h2 : x.2 ≤ d₂
        · exact le_of_lt (hq.1 x.2 h2)
        · rw [hq.2 x.2 (by omega)]
      exact mul_nonneg hp0 hq0
    set a : ℕ := min m d₁
    have ha1 : a ≤ d₁ := min_le_right m d₁
    have ha2 : m - a ≤ d₂ := by dsimp only [a]; omega
    have hmem : (a, m - a) ∈ Finset.antidiagonal m :=
      Finset.mem_antidiagonal.mpr (by dsimp only [a]; omega)
    have hpos : 0 < p.coeff a * q.coeff (m - a) := mul_pos (hp.1 a ha1) (hq.1 (m - a) ha2)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hnn hmem)
  · intro m hm
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    by_cases h1 : d₁ < x.1
    · rw [hp.2 x.1 h1, zero_mul]
    · rw [hq.2 x.2 (by omega), mul_zero]

private theorem allPosUpTo_pow {d : ℕ} {p : ℤ[X]} (hp : AllPosUpTo d p) (k : ℕ) :
    AllPosUpTo (k * d) (p ^ k) := by
  induction k with
  | zero => simpa using allPosUpTo_one
  | succ k ih =>
    have heq : (k + 1) * d = k * d + d := by ring
    rw [heq, pow_succ]
    exact allPosUpTo_mul ih hp

private theorem allPosUpTo_posPolyB : AllPosUpTo 22 posPolyB := by
  unfold posPolyB
  have h3 := allPosUpTo_pow (allPosUpTo_X_add_C (c := 3) (by norm_num)) 6
  have h4 := allPosUpTo_pow (allPosUpTo_X_add_C (c := 4) (by norm_num)) 8
  have h6 := allPosUpTo_pow (allPosUpTo_X_add_C (c := 6) (by norm_num)) 6
  have h5 := allPosUpTo_pow (allPosUpTo_X_add_C (c := 5) (by norm_num)) 2
  simpa using allPosUpTo_mul (allPosUpTo_mul (allPosUpTo_mul h3 h4) h6) h5

private theorem allPosUpTo_posShiftPoly (j : Fin 4) : AllPosUpTo (shiftDeg j) (posShiftPoly j) := by
  fin_cases j
  · exact allPosUpTo_one
  · exact allPosUpTo_X_add_C (by norm_num)
  · exact allPosUpTo_X_add_C (by norm_num)
  · exact allPosUpTo_mul (allPosUpTo_X_add_C (by norm_num)) (allPosUpTo_X_add_C (by norm_num))

private theorem allPosUpTo_posPolyP (j : Fin 4) (n : ℕ) :
    AllPosUpTo (shiftDeg j + 22 * n) (posPolyP j n) := by
  unfold posPolyP
  have hBn := allPosUpTo_pow allPosUpTo_posPolyB n
  rw [show n * 22 = 22 * n by omega] at hBn
  exact allPosUpTo_mul (allPosUpTo_posShiftPoly j) hBn

private theorem fac_comp_neg_X (c : ℤ) : (X - C c).comp (-X) = -(X + C c) := by
  simp [Polynomial.sub_comp]; ring

private theorem basePolyB_comp_neg_X : basePolyB.comp (-X) = posPolyB := by
  unfold basePolyB posPolyB fac3 fac4 fac6 fac5
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, fac_comp_neg_X]
  rw [show (-(X + C (3 : ℤ))) ^ 6 = (X + C 3) ^ 6 by rw [neg_pow]; norm_num,
      show (-(X + C (4 : ℤ))) ^ 8 = (X + C 4) ^ 8 by rw [neg_pow]; norm_num,
      show (-(X + C (6 : ℤ))) ^ 6 = (X + C 6) ^ 6 by rw [neg_pow]; norm_num,
      show (-(X + C (5 : ℤ))) ^ 2 = (X + C 5) ^ 2 by rw [neg_pow]; norm_num]

private theorem shiftPoly_comp_neg_X (j : Fin 4) :
    (shiftPoly j).comp (-X) = (-1 : ℤ[X]) ^ shiftDeg j * posShiftPoly j := by
  fin_cases j
  · simp [shiftPoly, shiftDeg, posShiftPoly]
  · simp only [shiftPoly, shiftDeg, posShiftPoly, fac_comp_neg_X]; ring
  · simp only [shiftPoly, shiftDeg, posShiftPoly, fac_comp_neg_X]; ring
  · simp only [shiftPoly, shiftDeg, posShiftPoly, Polynomial.mul_comp, fac_comp_neg_X]; ring

private theorem polyP_comp_neg_X (j : Fin 4) (n : ℕ) :
    (polyP j n).comp (-X) = (-1 : ℤ[X]) ^ shiftDeg j * posPolyP j n := by
  simp only [polyP, posPolyP, Polynomial.mul_comp, Polynomial.pow_comp,
    shiftPoly_comp_neg_X, basePolyB_comp_neg_X, mul_assoc]

/-- Exact alternating sign formula `(-1)^n * coeffQ j n = (-1)^(shiftDeg j) * (posPolyP j n).coeff (11 * n)`. -/
private theorem neg_one_pow_mul_coeffQ (j : Fin 4) (n : ℕ) :
    (-1 : ℤ) ^ n * coeffQ j n = (-1 : ℤ) ^ shiftDeg j * (posPolyP j n).coeff (11 * n) := by
  have hcomp := congrArg (fun f => f.coeff (11 * n)) (polyP_comp_neg_X j n)
  have hlhs : ((polyP j n).comp (-X)).coeff (11 * n) = (-1 : ℤ) ^ n * coeffQ j n := by
    have h1 : (-X : ℤ[X]) = C (-1 : ℤ) * X := by simp
    rw [h1, coeff_comp_C_mul_X]
    have hpow : (-1 : ℤ) ^ (11 * n) = (-1 : ℤ) ^ n := by
      have h10 : (-1 : ℤ) ^ (10 * n) = 1 := by
        rw [show 10 * n = 2 * (5 * n) by omega, pow_mul]; norm_num
      rw [show 11 * n = 10 * n + n by omega, pow_add, h10, one_mul]
    rw [hpow, mul_comm]; rfl
  have hrhs : ((-1 : ℤ[X]) ^ shiftDeg j * posPolyP j n).coeff (11 * n) =
      (-1 : ℤ) ^ shiftDeg j * (posPolyP j n).coeff (11 * n) := by
    rw [show (-1 : ℤ[X]) ^ shiftDeg j = C ((-1 : ℤ) ^ shiftDeg j) by simp, Polynomial.coeff_C_mul]
  rw [hlhs, hrhs] at hcomp
  exact hcomp

private theorem posPolyP_coeff_11n_pos (j : Fin 4) (n : ℕ) :
    0 < (posPolyP j n).coeff (11 * n) :=
  (allPosUpTo_posPolyP j n).1 (11 * n) (by omega)

/-- Exact signs of `(-1)^n * q_n^{(j)}` across the 4 shifts: `+, -, -, +` for ALL `n`. -/
private theorem coeffQ_signed_0 (n : ℕ) : 0 < (-1 : ℤ) ^ n * coeffQ ⟨0, by decide⟩ n := by
  rw [neg_one_pow_mul_coeffQ]; simpa [shiftDeg] using posPolyP_coeff_11n_pos ⟨0, by decide⟩ n
private theorem coeffQ_signed_1 (n : ℕ) : (-1 : ℤ) ^ n * coeffQ ⟨1, by decide⟩ n < 0 := by
  rw [neg_one_pow_mul_coeffQ]
  have h := posPolyP_coeff_11n_pos ⟨1, by decide⟩ n
  simp only [shiftDeg, pow_one, neg_mul, one_mul]; linarith
private theorem coeffQ_signed_2 (n : ℕ) : (-1 : ℤ) ^ n * coeffQ ⟨2, by decide⟩ n < 0 := by
  rw [neg_one_pow_mul_coeffQ]
  have h := posPolyP_coeff_11n_pos ⟨2, by decide⟩ n
  simp only [shiftDeg, pow_one, neg_mul, one_mul]; linarith
private theorem coeffQ_signed_3 (n : ℕ) : 0 < (-1 : ℤ) ^ n * coeffQ ⟨3, by decide⟩ n := by
  rw [neg_one_pow_mul_coeffQ]
  have h := posPolyP_coeff_11n_pos ⟨3, by decide⟩ n
  simp only [shiftDeg]; norm_num; exact h

private theorem aeval_posPolyB (r : ℝ) :
    Polynomial.aeval r posPolyB =
      (r + 3) ^ 6 * (r + 4) ^ 8 * (r + 6) ^ 6 * (r + 5) ^ 2 := by
  simp only [posPolyB, map_mul, map_pow, map_add, aeval_X, map_ofNat]

private theorem posPolyB_at_17_4_le :
    Polynomial.aeval ((17 : ℝ) / 4) posPolyB / ((17 : ℝ) / 4) ^ 11 ≤ (37845 * 10 ^ 9 : ℝ) := by
  rw [aeval_posPolyB]; norm_num

/-- **Elementary Real Saddle Bound on `|q_n^{(j)}|`** (zero complex analysis!):
for ALL `n : ℕ` and `j : Fin 4`, `|(coeffQ j n : ℝ)| ≤ 60 * (37845 * 10 ^ 9 : ℝ) ^ n`. -/
private theorem abs_coeffQ_le (j : Fin 4) (n : ℕ) :
    |(coeffQ j n : ℝ)| ≤ 60 * (37845 * 10 ^ 9 : ℝ) ^ n := by
  have habs : |(coeffQ j n : ℝ)| = ((posPolyP j n).coeff (11 * n) : ℝ) := by
    have h1 := congrArg (fun x : ℤ => |(x : ℝ)|) (neg_one_pow_mul_coeffQ j n)
    push_cast at h1
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Int.cast_pos.mpr (posPolyP_coeff_11n_pos j n))] at h1
    exact h1
  rw [habs]
  set r : ℝ := 17 / 4
  have hr_pos : 0 < r := by dsimp only [r]; norm_num
  have hdeg : (posPolyP j n).natDegree < 22 * n + 3 := by
    have hle : (posPolyP j n).natDegree ≤ shiftDeg j + 22 * n :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => (allPosUpTo_posPolyP j n).2 m hm
    have hs : shiftDeg j ≤ 2 := by fin_cases j <;> decide
    omega
  have hsingle : ((posPolyP j n).coeff (11 * n) : ℝ) * r ^ (11 * n) ≤
      Polynomial.aeval r (posPolyP j n) := by
    rw [Polynomial.aeval_eq_sum_range' hdeg]
    have hnn : ∀ m ∈ Finset.range (22 * n + 3),
        0 ≤ ((posPolyP j n).coeff m : ℝ) * r ^ m := by
      intro m _
      have hc : 0 ≤ ((posPolyP j n).coeff m : ℝ) := by
        by_cases hm : m ≤ shiftDeg j + 22 * n
        · exact le_of_lt (Int.cast_pos.mpr ((allPosUpTo_posPolyP j n).1 m hm))
        · rw [(allPosUpTo_posPolyP j n).2 m (by omega)]; simp
      exact mul_nonneg hc (pow_nonneg hr_pos.le m)
    have hmem : 11 * n ∈ Finset.range (22 * n + 3) := Finset.mem_range.mpr (by omega)
    simpa [Algebra.smul_def] using Finset.single_le_sum hnn hmem
  have hsh : Polynomial.aeval r (posShiftPoly j) ≤ 60 := by
    fin_cases j <;> simp [posShiftPoly, r, map_ofNat] <;> norm_num
  have hB_nn : 0 ≤ Polynomial.aeval r posPolyB := by
    rw [aeval_posPolyB]; dsimp only [r]; positivity
  have hdiv : ((posPolyP j n).coeff (11 * n) : ℝ) ≤
      Polynomial.aeval r (posShiftPoly j) * (Polynomial.aeval r posPolyB / r ^ 11) ^ n := by
    have haev : Polynomial.aeval r (posPolyP j n) =
        Polynomial.aeval r (posShiftPoly j) * (Polynomial.aeval r posPolyB) ^ n := by
      simp only [posPolyP, map_mul, map_pow]
    rw [div_pow, ← pow_mul, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith [hsingle, haev]
  have hpow := pow_le_pow_left₀ (by positivity) posPolyB_at_17_4_le n
  exact le_trans hdiv (mul_le_mul hsh hpow (by positivity) (by norm_num))

end SaddleAndSigns

/-!
## 6. Three-Lobe Strict Concavity Supremum Bound `|B(z)| / z^11 ≤ 1888 / 10^10` on `[3, 6]`
-/

section ThreeLobeConcavity

/-- Logarithmic derivative `g'(z) = B'(z) / B(z) - 11 / z`. -/
private noncomputable def logDerivB (z : ℝ) : ℝ :=
  6 / (z - 3) + 8 / (z - 4) + 6 / (z - 6) + 2 / (z - 5) - 11 / z

/-- Second logarithmic derivative `g''(z)`. -/
private noncomputable def logDeriv2B (z : ℝ) : ℝ :=
  -(6 / (z - 3) ^ 2) - 8 / (z - 4) ^ 2 - 6 / (z - 6) ^ 2 - 2 / (z - 5) ^ 2 + 11 / z ^ 2

private theorem hasDerivAt_log_abs_comp {f : ℝ → ℝ} {f' z : ℝ}
    (hf : HasDerivAt f f' z) (hne : f z ≠ 0) :
    HasDerivAt (fun x => Real.log |f x|) (f' / f z) z := by
  have h1 := (Real.hasDerivAt_log hne).comp z hf
  have h2 : (Real.log ∘ f) = (fun x => Real.log |f x|) := by
    ext x; exact (Real.log_abs (f x)).symm
  rw [h2] at h1
  simpa [div_eq_mul_inv, mul_comm] using h1

private theorem hasDerivAt_log_B_over_z11 {z : ℝ} (hz : 0 < z)
    (h1 : z - 3 ≠ 0) (h2 : z - 4 ≠ 0) (h3 : z - 6 ≠ 0) (h4 : z - 5 ≠ 0) :
    HasDerivAt (fun x => Real.log (|evalB x| / x ^ 11)) (logDerivB z) z := by
  have hd1 := (hasDerivAt_log_abs_comp ((hasDerivAt_id z).sub_const 3) h1).const_mul 6
  have hd2 := (hasDerivAt_log_abs_comp ((hasDerivAt_id z).sub_const 4) h2).const_mul 8
  have hd3 := (hasDerivAt_log_abs_comp ((hasDerivAt_id z).sub_const 6) h3).const_mul 6
  have hd4 := (hasDerivAt_log_abs_comp ((hasDerivAt_id z).sub_const 5) h4).const_mul 2
  have hdz := (Real.hasDerivAt_log (ne_of_gt hz)).const_mul 11
  have hsum := (((hd1.add hd2).add hd3).add hd4).sub hdz
  simp only [id_eq] at hsum
  have hval : 6 * (1 / (z - 3)) + 8 * (1 / (z - 4)) + 6 * (1 / (z - 6)) +
      2 * (1 / (z - 5)) - 11 * z⁻¹ = logDerivB z := by
    unfold logDerivB; ring
  rw [hval] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  have hev_pos : ∀ᶠ x in nhds z, 0 < x := IsOpen.eventually_mem isOpen_Ioi hz
  have hev1 : ∀ᶠ x in nhds z, x - 3 ≠ 0 :=
    (continuous_id.sub continuous_const).continuousAt.eventually_ne h1
  have hev2 : ∀ᶠ x in nhds z, x - 4 ≠ 0 :=
    (continuous_id.sub continuous_const).continuousAt.eventually_ne h2
  have hev3 : ∀ᶠ x in nhds z, x - 6 ≠ 0 :=
    (continuous_id.sub continuous_const).continuousAt.eventually_ne h3
  have hev4 : ∀ᶠ x in nhds z, x - 5 ≠ 0 :=
    (continuous_id.sub continuous_const).continuousAt.eventually_ne h4
  filter_upwards [hev_pos, hev1, hev2, hev3, hev4] with x hx hx1 hx2 hx3 hx4
  have ha1 : |x - 3| ≠ 0 := abs_ne_zero.mpr hx1
  have ha2 : |x - 4| ≠ 0 := abs_ne_zero.mpr hx2
  have ha3 : |x - 6| ≠ 0 := abs_ne_zero.mpr hx3
  have ha4 : |x - 5| ≠ 0 := abs_ne_zero.mpr hx4
  have hB_ne : |evalB x| ≠ 0 := by
    unfold evalB
    simp only [abs_mul, abs_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ ha1) (pow_ne_zero _ ha2)) (pow_ne_zero _ ha3)) (pow_ne_zero _ ha4)
  rw [Real.log_div hB_ne (pow_ne_zero 11 (ne_of_gt hx)), Real.log_pow]
  unfold evalB
  simp only [abs_mul, abs_pow]
  rw [Real.log_mul (by positivity) (pow_ne_zero _ ha4),
      Real.log_mul (by positivity) (pow_ne_zero _ ha3),
      Real.log_mul (pow_ne_zero _ ha1) (pow_ne_zero _ ha2),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [Pi.add_apply, Pi.sub_apply]
  push_cast; ring

private theorem hasDerivAt_logDerivB {z : ℝ} (hz : z ≠ 0)
    (h1 : z - 3 ≠ 0) (h2 : z - 4 ≠ 0) (h3 : z - 6 ≠ 0) (h4 : z - 5 ≠ 0) :
    HasDerivAt logDerivB (logDeriv2B z) z := by
  have hd_lin : ∀ (c a : ℝ), z - a ≠ 0 →
      HasDerivAt (fun x : ℝ => c / (x - a)) (-(c / (z - a) ^ 2)) z := by
    intro c a hne
    have h := (hasDerivAt_const z c).div ((hasDerivAt_id z).sub_const a) hne
    convert h using 1
    · ext x; simp
    · simp; ring
  have d1 := hd_lin 6 3 h1
  have d2 := hd_lin 8 4 h2
  have d3 := hd_lin 6 6 h3
  have d4 := hd_lin 2 5 h4
  have dz : HasDerivAt (fun x : ℝ => 11 / x) (-(11 / z ^ 2)) z := by
    have h := (hasDerivAt_const z (11 : ℝ)).div (hasDerivAt_id z) hz
    convert h using 1
    · ext x; simp
    · simp [neg_div]
  have htot := (((d1.add d2).add d3).add d4).sub dz
  convert htot using 1
  · ext x; unfold logDerivB; rfl
  · unfold logDeriv2B; ring

/-- Universal strict concavity `g''(z) < 0` on `(3, 6) \ {4, 5}`! -/
private theorem logDeriv2B_neg {z : ℝ} (h3 : 3 < z) (h6 : z < 6) (h4 : z ≠ 4) :
    logDeriv2B z < 0 := by
  unfold logDeriv2B
  have h5_nn : 0 ≤ 2 / (z - 5) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  have h3_nn : 0 ≤ 6 / (z - 3) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  have h6_nn : 0 ≤ 6 / (z - 6) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  have hdom : 11 / z ^ 2 < 6 / (z - 3) ^ 2 + 8 / (z - 4) ^ 2 + 6 / (z - 6) ^ 2 := by
    by_cases hlt4 : z < 4
    · have hz2 : (9 : ℝ) < z ^ 2 := by nlinarith
      have h11 : 11 / z ^ 2 < 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hsq1 : (z - 3) ^ 2 < 1 := by nlinarith
      have h6_gt : (6 : ℝ) < 6 / (z - 3) ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith
      have h4_nn : 0 ≤ 8 / (z - 4) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
      linarith
    · have hgt4 : 4 < z := lt_of_le_of_ne (le_of_not_gt hlt4) (Ne.symm h4)
      have hz2 : (16 : ℝ) < z ^ 2 := by nlinarith
      have h11 : 11 / z ^ 2 < 1 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hsq2 : (z - 4) ^ 2 < 4 := by nlinarith
      have h8_gt : (2 : ℝ) < 8 / (z - 4) ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith
      linarith
  linarith

/-- Single-lobe concavity tangent-bracket lemma for Template II (`|evalB z| / z^11 ≤ M`). -/
private theorem lobe_bound_of_concave {a b u v M : ℝ}
    (ha3 : 3 ≤ a) (hb6 : b ≤ 6)
    (hno4 : ∀ z, a < z → z < b → z ≠ 4)
    (hno5 : ∀ z, a < z → z < b → z ≠ 5)
    (hu_lo : a < u) (huv : u < v) (hv_hi : v < b)
    (hgpu : 0 < logDerivB u) (hgpv : logDerivB v < 0)
    (ht : logDerivB u * (v - u) < 1)
    (hM : |evalB u| / u ^ 11 / (1 - logDerivB u * (v - u)) ≤ M) :
    ∀ z, a < z → z < b → |evalB z| / z ^ 11 ≤ M := by
  let g : ℝ → ℝ := fun x => Real.log (|evalB x| / x ^ 11)
  have hg_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (logDerivB x) x := by
    intro x hx
    have hx3 : 3 < x := lt_of_le_of_lt ha3 hx.1
    have hx6 : x < 6 := lt_of_lt_of_le hx.2 hb6
    exact hasDerivAt_log_B_over_z11 (by linarith) (by linarith)
      (sub_ne_zero.mpr (hno4 x hx.1 hx.2)) (by linarith) (sub_ne_zero.mpr (hno5 x hx.1 hx.2))
  have hgp_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt logDerivB (logDeriv2B x) x := by
    intro x hx
    have hx3 : 3 < x := lt_of_le_of_lt ha3 hx.1
    have hx6 : x < 6 := lt_of_lt_of_le hx.2 hb6
    exact hasDerivAt_logDerivB (by linarith) (by linarith)
      (sub_ne_zero.mpr (hno4 x hx.1 hx.2)) (by linarith) (sub_ne_zero.mpr (hno5 x hx.1 hx.2))
  have hgp_anti : StrictAntiOn logDerivB (Set.Ioo a b) :=
    strictAntiOn_of_deriv_neg (convex_Ioo a b)
      (fun x hx => (hgp_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ioo] at hx
        rw [(hgp_deriv x hx).deriv]
        exact logDeriv2B_neg (lt_of_le_of_lt ha3 hx.1) (lt_of_lt_of_le hx.2 hb6)
          (hno4 x hx.1 hx.2))
  have hg_le : ∀ z, a < z → z < b → g z ≤ g u + logDerivB u * (v - u) := by
    intro z hza hzb
    have hu_mem : u ∈ Set.Ioo a b := ⟨hu_lo, lt_trans huv hv_hi⟩
    have hv_mem : v ∈ Set.Ioo a b := ⟨lt_trans hu_lo huv, hv_hi⟩
    have hzu_le : ∀ w, u < w → w < b → w ≤ v → g w ≤ g u + logDerivB u * (v - u) := by
      intro w huw hwb hwv
      have hsub : Set.Icc u w ⊆ Set.Ioo a b := fun x hx =>
        ⟨lt_of_lt_of_le hu_lo hx.1, lt_of_le_of_lt hx.2 hwb⟩
      have hcont : ContinuousOn g (Set.Icc u w) :=
        fun x hx => (hg_deriv x (hsub hx)).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo u w, HasDerivAt g (logDerivB x) x :=
        fun x hx => hg_deriv x (hsub (Set.Ioo_subset_Icc_self hx))
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g logDerivB huw hcont hdiff
      have hgp_c : logDerivB c ≤ logDerivB u :=
        le_of_lt (hgp_anti hu_mem (hsub (Set.Ioo_subset_Icc_self hc)) hc.1)
      have hdiff_eq : g w - g u = logDerivB c * (w - u) := by
        have hne : w - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt huw)
        field_simp [hne] at hslope; linarith
      have hwu_pos : 0 < w - u := sub_pos.mpr huw
      nlinarith
    by_cases h1 : z < u
    · have hsub : Set.Icc z u ⊆ Set.Ioo a b := fun x hx =>
        ⟨lt_of_lt_of_le hza hx.1, lt_of_le_of_lt hx.2 (lt_trans huv hv_hi)⟩
      have hcont : ContinuousOn g (Set.Icc z u) :=
        fun x hx => (hg_deriv x (hsub hx)).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo z u, HasDerivAt g (logDerivB x) x :=
        fun x hx => hg_deriv x (hsub (Set.Ioo_subset_Icc_self hx))
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g logDerivB h1 hcont hdiff
      have hgp_c : 0 < logDerivB c :=
        lt_trans hgpu (hgp_anti (hsub (Set.Ioo_subset_Icc_self hc)) hu_mem hc.2)
      have hdiff_eq : g u - g z = logDerivB c * (u - z) := by
        have hne : u - z ≠ 0 := sub_ne_zero.mpr (ne_of_gt h1)
        field_simp [hne] at hslope; linarith
      have hpos : 0 < logDerivB u * (v - u) := mul_pos hgpu (sub_pos.mpr huv)
      nlinarith
    · by_cases h2 : z = u
      · subst h2; linarith [mul_pos hgpu (sub_pos.mpr huv)]
      · have huz : u < z := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
        by_cases h3 : z ≤ v
        · exact hzu_le z huz hzb h3
        · have hvz : v < z := lt_of_not_ge h3
          have hsub : Set.Icc v z ⊆ Set.Ioo a b := fun x hx =>
            ⟨lt_of_lt_of_le (lt_trans hu_lo huv) hx.1, lt_of_le_of_lt hx.2 hzb⟩
          have hcont : ContinuousOn g (Set.Icc v z) :=
            fun x hx => (hg_deriv x (hsub hx)).continuousAt.continuousWithinAt
          have hdiff : ∀ x ∈ Set.Ioo v z, HasDerivAt g (logDerivB x) x :=
            fun x hx => hg_deriv x (hsub (Set.Ioo_subset_Icc_self hx))
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g logDerivB hvz hcont hdiff
          have hgp_c : logDerivB c < 0 :=
            lt_trans (hgp_anti hv_mem (hsub (Set.Ioo_subset_Icc_self hc)) hc.1) hgpv
          have hdiff_eq : g z - g v = logDerivB c * (z - v) := by
            have hne : z - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt hvz)
            field_simp [hne] at hslope; linarith
          have hgv := hzu_le v huv hv_hi le_rfl
          nlinarith
  intro z hza hzb
  have hz_pos : 0 < z := by linarith
  have hu_pos : 0 < u := by linarith
  have hBz_pos : 0 < |evalB z| / z ^ 11 := by
    have hne : evalB z ≠ 0 := by
      unfold evalB
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero _ (by linarith)) (pow_ne_zero _ (sub_ne_zero.mpr (hno4 z hza hzb))))
        (pow_ne_zero _ (by linarith))) (pow_ne_zero _ (sub_ne_zero.mpr (hno5 z hza hzb)))
    exact div_pos (abs_pos.mpr hne) (pow_pos hz_pos 11)
  have hBu_pos : 0 < |evalB u| / u ^ 11 := by
    have hu_b : u < b := lt_trans huv hv_hi
    have hne : evalB u ≠ 0 := by
      unfold evalB
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero _ (by linarith)) (pow_ne_zero _ (sub_ne_zero.mpr (hno4 u hu_lo hu_b))))
        (pow_ne_zero _ (by linarith))) (pow_ne_zero _ (sub_ne_zero.mpr (hno5 u hu_lo hu_b)))
    exact div_pos (abs_pos.mpr hne) (pow_pos hu_pos 11)
  have hexp := Real.exp_le_exp.mpr (hg_le z hza hzb)
  rw [Real.exp_log hBz_pos, Real.exp_add, Real.exp_log hBu_pos] at hexp
  have ht_pos : 0 < 1 - logDerivB u * (v - u) := by linarith
  have hexp_t : Real.exp (logDerivB u * (v - u)) ≤ 1 / (1 - logDerivB u * (v - u)) := by
    have h1 := Real.add_one_le_exp (-(logDerivB u * (v - u)))
    have h2 : (1 - logDerivB u * (v - u)) * Real.exp (logDerivB u * (v - u)) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (logDerivB u * (v - u))))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
      linarith
    rw [le_div_iff₀' ht_pos]; exact h2
  calc |evalB z| / z ^ 11
      ≤ |evalB u| / u ^ 11 * Real.exp (logDerivB u * (v - u)) := hexp
    _ ≤ |evalB u| / u ^ 11 * (1 / (1 - logDerivB u * (v - u))) :=
        mul_le_mul_of_nonneg_left hexp_t hBu_pos.le
    _ = |evalB u| / u ^ 11 / (1 - logDerivB u * (v - u)) := by ring
    _ ≤ M := hM

private theorem lobe1_bound {z : ℝ} (hlo : 3 < z) (hhi : z < 4) :
    |evalB z| / z ^ 11 ≤ 1888 / (10 : ℝ) ^ 10 := by
  have hgu : 0 < logDerivB (33231 / 10000) := by unfold logDerivB; norm_num
  have hgv : logDerivB (33232 / 10000) < 0 := by unfold logDerivB; norm_num
  have hgp_le : logDerivB (33231 / 10000) * (33232 / 10000 - 33231 / 10000) ≤ 1 / 10000 := by
    unfold logDerivB; norm_num
  have hval : |evalB (33231 / 10000)| / (33231 / 10000 : ℝ) ^ 11 / (1 - 1 / 10000) ≤
      1888 / (10 : ℝ) ^ 10 := by unfold evalB; norm_num
  have hM : |evalB (33231 / 10000)| / (33231 / 10000 : ℝ) ^ 11 /
      (1 - logDerivB (33231 / 10000) * (33232 / 10000 - 33231 / 10000)) ≤ 1888 / (10 : ℝ) ^ 10 :=
    le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)) hval
  exact lobe_bound_of_concave (a := 3) (b := 4) (u := 33231 / 10000) (v := 33232 / 10000)
    le_rfl (by norm_num) (fun _ _ hx => by linarith) (fun _ _ hx => by linarith)
    (by norm_num) (by norm_num) (by norm_num) hgu hgv (by linarith) hM z hlo hhi

private theorem lobe2_bound {z : ℝ} (hlo : 4 < z) (hhi : z < 5) :
    |evalB z| / z ^ 11 ≤ 1888 / (10 : ℝ) ^ 10 := by
  have hgu : 0 < logDerivB (47293 / 10000) := by unfold logDerivB; norm_num
  have hgv : logDerivB (47294 / 10000) < 0 := by unfold logDerivB; norm_num
  have hgp_le : logDerivB (47293 / 10000) * (47294 / 10000 - 47293 / 10000) ≤ 1 / 10000 := by
    unfold logDerivB; norm_num
  have hval : |evalB (47293 / 10000)| / (47293 / 10000 : ℝ) ^ 11 / (1 - 1 / 10000) ≤
      1888 / (10 : ℝ) ^ 10 := by unfold evalB; norm_num
  have hM : |evalB (47293 / 10000)| / (47293 / 10000 : ℝ) ^ 11 /
      (1 - logDerivB (47293 / 10000) * (47294 / 10000 - 47293 / 10000)) ≤ 1888 / (10 : ℝ) ^ 10 :=
    le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)) hval
  exact lobe_bound_of_concave (a := 4) (b := 5) (u := 47293 / 10000) (v := 47294 / 10000)
    (by norm_num) (by norm_num) (fun _ hx _ => by linarith) (fun _ _ hx => by linarith)
    (by norm_num) (by norm_num) (by norm_num) hgu hgv (by linarith) hM z hlo hhi

private theorem lobe3_bound {z : ℝ} (hlo : 5 < z) (hhi : z < 6) :
    |evalB z| / z ^ 11 ≤ 1888 / (10 : ℝ) ^ 10 := by
  have hgu : 0 < logDerivB (54348 / 10000) := by unfold logDerivB; norm_num
  have hgv : logDerivB (54349 / 10000) < 0 := by unfold logDerivB; norm_num
  have hgp_le : logDerivB (54348 / 10000) * (54349 / 10000 - 54348 / 10000) ≤ 1 / 10000 := by
    unfold logDerivB; norm_num
  have hval : |evalB (54348 / 10000)| / (54348 / 10000 : ℝ) ^ 11 / (1 - 1 / 10000) ≤
      1888 / (10 : ℝ) ^ 10 := by unfold evalB; norm_num
  have hM : |evalB (54348 / 10000)| / (54348 / 10000 : ℝ) ^ 11 /
      (1 - logDerivB (54348 / 10000) * (54349 / 10000 - 54348 / 10000)) ≤ 1888 / (10 : ℝ) ^ 10 :=
    le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)) hval
  exact lobe_bound_of_concave (a := 5) (b := 6) (u := 54348 / 10000) (v := 54349 / 10000)
    (by norm_num) le_rfl (fun _ hx _ => by linarith) (fun _ hx _ => by linarith)
    (by norm_num) (by norm_num) (by norm_num) hgu hgv (by linarith) hM z hlo hhi

/-- **Global Supremum Bound on `[3, 6]`**: `|evalB z| / z^11 ≤ 1888 / 10^10` for all `z ∈ [3, 6]`. -/
private theorem abs_evalB_div_z11_le {z : ℝ} (hz3 : 3 ≤ z) (hz6 : z ≤ 6) :
    |evalB z| / z ^ 11 ≤ 1888 / (10 : ℝ) ^ 10 := by
  have hzero : ∀ w : ℝ, evalB w = 0 → |evalB w| / w ^ 11 ≤ 1888 / (10 : ℝ) ^ 10 := by
    intro w hw; rw [hw, abs_zero, zero_div]; positivity
  by_cases e3 : z = 3; · exact hzero z (by subst e3; unfold evalB; simp)
  by_cases e4 : z = 4; · exact hzero z (by subst e4; unfold evalB; simp)
  by_cases e5 : z = 5; · exact hzero z (by subst e5; unfold evalB; simp)
  by_cases e6 : z = 6; · exact hzero z (by subst e6; unfold evalB; simp)
  rcases lt_or_gt_of_ne e4 with h4 | h4
  · exact lobe1_bound (lt_of_le_of_ne hz3 (Ne.symm e3)) h4
  rcases lt_or_gt_of_ne e5 with h5 | h5
  · exact lobe2_bound h4 h5
  exact lobe3_bound h5 (lt_of_le_of_ne hz6 e6)

end ThreeLobeConcavity

/-!
## 7. Integral Magnitude Bounds and Parity-Agnostic 4-Quadrant Non-Degeneracy
-/

section FourQuadrants

private theorem abs_I1_le (j : Fin 4) (n : ℕ) :
    |antiDerivF j n 4 - antiDerivF j n 3| ≤ (1888 / (10 : ℝ) ^ 10) ^ n := by
  have hcont : ContinuousOn (antiDerivF j n) (Set.Icc 3 4) := fun x hx =>
    (hasDerivAt_antiDerivF j n (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (3 : ℝ) 4, HasDerivAt (antiDerivF j n)
      (evalShift j x * evalB x ^ n / x ^ (11 * n + 1)) x :=
    fun x hx => hasDerivAt_antiDerivF j n (by linarith [hx.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (antiDerivF j n) _ (by norm_num) hcont hdiff
  have heq : antiDerivF j n 4 - antiDerivF j n 3 =
      evalShift j c * evalB c ^ n / c ^ (11 * n + 1) := by linarith
  rw [heq]
  have hc_pos : 0 < c := by linarith [hc.1]
  have hsh : |evalShift j c| / c ≤ 1 := by
    fin_cases j
    · simp only [evalShift, abs_one]; rw [div_le_one hc_pos]; linarith [hc.1]
    · simp only [evalShift]; rw [abs_of_pos (by linarith [hc.1]), div_le_one hc_pos]; linarith [hc.2]
    · simp only [evalShift]; rw [abs_of_neg (by linarith [hc.2]), div_le_one hc_pos]; linarith [hc.1]
    · simp only [evalShift, abs_mul]
      rw [abs_of_pos (by linarith [hc.1]), abs_of_neg (by linarith [hc.2]), div_le_one hc_pos]
      nlinarith [hc.1, hc.2]
  have hB := abs_evalB_div_z11_le (z := c) (le_of_lt hc.1) (by linarith [hc.2])
  have hBpow : (|evalB c| / c ^ 11) ^ n ≤ (1888 / (10 : ℝ) ^ 10) ^ n :=
    pow_le_pow_left₀ (by positivity) hB n
  have hrew : |evalShift j c * evalB c ^ n / c ^ (11 * n + 1)| =
      (|evalShift j c| / c) * (|evalB c| / c ^ 11) ^ n := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (pow_pos hc_pos _), div_pow, ← pow_mul, pow_succ]
    ring
  rw [hrew]
  calc (|evalShift j c| / c) * (|evalB c| / c ^ 11) ^ n
      ≤ 1 * (1888 / (10 : ℝ) ^ 10) ^ n := mul_le_mul hsh hBpow (by positivity) (by norm_num)
    _ = (1888 / (10 : ℝ) ^ 10) ^ n := one_mul _

private theorem abs_I2_le (j : Fin 4) (n : ℕ) :
    |antiDerivF j n 6 - antiDerivF j n 4| ≤ 3 * (1888 / (10 : ℝ) ^ 10) ^ n := by
  have hcont : ContinuousOn (antiDerivF j n) (Set.Icc 4 6) := fun x hx =>
    (hasDerivAt_antiDerivF j n (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (4 : ℝ) 6, HasDerivAt (antiDerivF j n)
      (evalShift j x * evalB x ^ n / x ^ (11 * n + 1)) x :=
    fun x hx => hasDerivAt_antiDerivF j n (by linarith [hx.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (antiDerivF j n) _ (by norm_num) hcont hdiff
  have heq : antiDerivF j n 6 - antiDerivF j n 4 =
      2 * (evalShift j c * evalB c ^ n / c ^ (11 * n + 1)) := by linarith
  rw [heq]
  have hc_pos : 0 < c := by linarith [hc.1]
  have hsh : 2 * (|evalShift j c| / c) ≤ 3 := by
    fin_cases j
    · simp only [evalShift, abs_one]; rw [mul_div_assoc', div_le_iff₀ hc_pos]; linarith [hc.1]
    · simp only [evalShift]; rw [abs_of_pos (by linarith [hc.1]), mul_div_assoc', div_le_iff₀ hc_pos]
      linarith [hc.2]
    · simp only [evalShift]; rw [abs_of_pos (by linarith [hc.1]), mul_div_assoc', div_le_iff₀ hc_pos]
      linarith [hc.2]
    · simp only [evalShift, abs_mul]
      rw [abs_of_pos (by linarith [hc.1]), abs_of_pos (by linarith [hc.1]),
        mul_div_assoc', div_le_iff₀ hc_pos]
      nlinarith [hc.1, hc.2]
  have hB := abs_evalB_div_z11_le (z := c) (by linarith [hc.1]) (le_of_lt hc.2)
  have hBpow : (|evalB c| / c ^ 11) ^ n ≤ (1888 / (10 : ℝ) ^ 10) ^ n :=
    pow_le_pow_left₀ (by positivity) hB n
  have hrew : |2 * (evalShift j c * evalB c ^ n / c ^ (11 * n + 1))| =
      (2 * (|evalShift j c| / c)) * (|evalB c| / c ^ 11) ^ n := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_mul, abs_pow,
      abs_of_pos (pow_pos hc_pos _), div_pow, ← pow_mul, pow_succ]
    ring
  rw [hrew]
  exact mul_le_mul hsh hBpow (by positivity) (by norm_num)

private theorem evalB_nonneg (x : ℝ) : 0 ≤ evalB x := by
  unfold evalB
  have h3 : 0 ≤ (x - 3) ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul]; positivity
  have h4 : 0 ≤ (x - 4) ^ 8 := by rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul]; positivity
  have h6 : 0 ≤ (x - 6) ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul]; positivity
  have h5 : 0 ≤ (x - 5) ^ 2 := sq_nonneg _
  positivity

private theorem evalB_pos_of_ne {x : ℝ} (h3 : x ≠ 3) (h4 : x ≠ 4) (h5 : x ≠ 5) (h6 : x ≠ 6) :
    0 < evalB x := by
  unfold evalB
  have p3 : 0 < (x - 3) ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h3)) 3
  have p4 : 0 < (x - 4) ^ 8 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h4)) 4
  have p6 : 0 < (x - 6) ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h6)) 3
  have p5 : 0 < (x - 5) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h5)
  positivity

private theorem antiDerivF_strict_pos_of_deriv_nonneg {F F' : ℝ → ℝ} {a u v b : ℝ}
    (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ F' x)
    (hpos : ∀ x ∈ Set.Ioo u v, 0 < F' x) :
    0 < F b - F a := by
  have hmono : MonotoneOn F (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hderiv x (Set.Ioo_subset_Icc_self hx)).deriv]; exact hnn x hx)
  have h1 : F a ≤ F u := hmono ⟨le_rfl, by linarith⟩ ⟨hau, by linarith⟩ hau
  have h2 : F v ≤ F b := hmono ⟨by linarith, hvb⟩ ⟨by linarith, le_rfl⟩ hvb
  have hsub : Set.Icc u v ⊆ Set.Icc a b := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' huv
    (fun x hx => (hderiv x (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x (hsub (Set.Ioo_subset_Icc_self hx)))
  have h3 : 0 < F v - F u := by
    have hne : v - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt huv)
    have hdiff : F v - F u = F' c * (v - u) := by field_simp [hne] at hslope; linarith
    rw [hdiff]; exact mul_pos (hpos c hc) (sub_pos.mpr huv)
  linarith

private theorem I1_pos_01 (j : Fin 4) (hj : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩) (n : ℕ) :
    0 < antiDerivF j n 4 - antiDerivF j n 3 := by
  refine antiDerivF_strict_pos_of_deriv_nonneg (u := 35 / 10) (v := 36 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => hasDerivAt_antiDerivF j n (by linarith [hx.1])) ?_ ?_
  · intro x hx
    have hsh : 0 ≤ evalShift j x := by
      rcases hj with rfl | rfl <;> simp [evalShift]
      linarith [hx.1]
    exact div_nonneg (mul_nonneg hsh (pow_nonneg (evalB_nonneg x) n)) (pow_nonneg (by linarith [hx.1]) _)
  · intro x hx
    have hsh : 0 < evalShift j x := by
      rcases hj with rfl | rfl <;> simp [evalShift]
      linarith [hx.1]
    have hB : 0 < evalB x := evalB_pos_of_ne (by linarith [hx.1]) (by linarith [hx.2])
      (by linarith [hx.2]) (by linarith [hx.2])
    exact div_pos (mul_pos hsh (pow_pos hB n)) (pow_pos (by linarith [hx.1]) _)

private theorem I1_neg_23 (j : Fin 4) (hj : j = ⟨2, by decide⟩ ∨ j = ⟨3, by decide⟩) (n : ℕ) :
    antiDerivF j n 4 - antiDerivF j n 3 < 0 := by
  have h := antiDerivF_strict_pos_of_deriv_nonneg (F := fun x => -antiDerivF j n x)
    (F' := fun x => -(evalShift j x * evalB x ^ n / x ^ (11 * n + 1)))
    (a := 3) (u := 35 / 10) (v := 36 / 10) (b := 4)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => (hasDerivAt_antiDerivF j n (by linarith [hx.1])).neg) ?_ ?_
  · linarith
  · intro x hx
    have hsh : evalShift j x ≤ 0 := by
      rcases hj with rfl | rfl <;> simp [evalShift]
      · linarith [hx.2]
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
    have : evalShift j x * evalB x ^ n / x ^ (11 * n + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hsh (pow_nonneg (evalB_nonneg x) n))
        (pow_nonneg (by linarith [hx.1]) _)
    linarith
  · intro x hx
    have hsh : evalShift j x < 0 := by
      rcases hj with rfl | rfl <;> simp [evalShift]
      · linarith [hx.2]
      · exact mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2])
    have hB : 0 < evalB x := evalB_pos_of_ne (by linarith [hx.1]) (by linarith [hx.2])
      (by linarith [hx.2]) (by linarith [hx.2])
    have : evalShift j x * evalB x ^ n / x ^ (11 * n + 1) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hsh (pow_pos hB n)) (pow_pos (by linarith [hx.1]) _)
    linarith

private theorem I2_pos_all (j : Fin 4) (n : ℕ) :
    0 < antiDerivF j n 6 - antiDerivF j n 4 := by
  refine antiDerivF_strict_pos_of_deriv_nonneg (u := 45 / 10) (v := 46 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => hasDerivAt_antiDerivF j n (by linarith [hx.1])) ?_ ?_
  · intro x hx
    have hsh : 0 ≤ evalShift j x := by
      fin_cases j <;> simp [evalShift]
      · linarith [hx.1]
      · linarith [hx.1]
      · exact mul_nonneg (by linarith [hx.1]) (by linarith [hx.1])
    exact div_nonneg (mul_nonneg hsh (pow_nonneg (evalB_nonneg x) n)) (pow_nonneg (by linarith [hx.1]) _)
  · intro x hx
    have hsh : 0 < evalShift j x := by
      fin_cases j <;> simp [evalShift]
      · linarith [hx.1]
      · linarith [hx.1]
      · exact mul_pos (by linarith [hx.1]) (by linarith [hx.1])
    have hB : 0 < evalB x := evalB_pos_of_ne (by linarith [hx.1]) (by linarith [hx.1])
      (by linarith [hx.2]) (by linarith [hx.2])
    exact div_pos (mul_pos hsh (pow_pos hB n)) (pow_pos (by linarith [hx.1]) _)

/-- **Parity-Agnostic 4-Quadrant Non-Degeneracy Theorem** (handles BOTH even and odd `n` uniformly!):
for EVERY `n : ℕ` and EVERY `(w0, w1, w2) ∈ ℤ^3 \ {(0, 0, 0)}`, there exists `j : Fin 4` with
`w0 * q_n^{(j)} - w1 * ratP1_n^{(j)} - w2 * ratP2_n^{(j)} ≠ 0`. -/
private theorem exists_quadrant_nonzero (n : ℕ) (w0 w1 w2 : ℤ)
    (hne : w0 ≠ 0 ∨ w1 ≠ 0 ∨ w2 ≠ 0) :
    ∃ j : Fin 4,
      (w0 : ℚ) * (coeffQ j n : ℚ) - (w1 : ℚ) * ratP1 j n - (w2 : ℚ) * ratP2 j n ≠ 0 := by
  by_contra hall
  push Not at hall
  set s : ℝ := (-1 : ℝ) ^ n
  have hs_sq : s * s = 1 := by
    dsimp only [s]; rw [← pow_add, show n + n = 2 * n by omega, pow_mul]; norm_num
  have hs_ne : s ≠ 0 := by dsimp only [s]; positivity
  have hq0_pos : 0 < s * (coeffQ ⟨0, by decide⟩ n : ℝ) := by
    have h := Int.cast_pos (R := ℝ).mpr (coeffQ_signed_0 n); simpa [s] using h
  have hq1_neg : s * (coeffQ ⟨1, by decide⟩ n : ℝ) < 0 := by
    have h := Int.cast_lt_zero (R := ℝ).mpr (coeffQ_signed_1 n); simpa [s] using h
  have hq2_neg : s * (coeffQ ⟨2, by decide⟩ n : ℝ) < 0 := by
    have h := Int.cast_lt_zero (R := ℝ).mpr (coeffQ_signed_2 n); simpa [s] using h
  have hq3_pos : 0 < s * (coeffQ ⟨3, by decide⟩ n : ℝ) := by
    have h := Int.cast_pos (R := ℝ).mpr (coeffQ_signed_3 n); simpa [s] using h
  by_cases hw : w1 = 0 ∧ w2 = 0
  · rcases hw with ⟨rfl, rfl⟩
    have hw0 : w0 ≠ 0 := by tauto
    have h0 := hall ⟨0, by decide⟩
    simp only [Int.cast_zero, zero_mul, sub_zero, mul_eq_zero, Int.cast_eq_zero] at h0
    rcases h0 with h0 | hq0
    · exact hw0 h0
    · rw [hq0, Int.cast_zero, mul_zero] at hq0_pos; linarith
  · let L : ℝ := s * ((w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2))
    have hL_eq : ∀ j : Fin 4,
        L = (w1 : ℝ) * ((antiDerivF j n 4 - antiDerivF j n 3) / (s * (coeffQ j n : ℝ))) +
            (w2 : ℝ) * ((antiDerivF j n 6 - antiDerivF j n 4) / (s * (coeffQ j n : ℝ))) := by
      intro j
      have hsq_ne : s * (coeffQ j n : ℝ) ≠ 0 := by
        fin_cases j
        · exact ne_of_gt hq0_pos
        · exact ne_of_lt hq1_neg
        · exact ne_of_lt hq2_neg
        · exact ne_of_gt hq3_pos
      have hq_ne : (coeffQ j n : ℝ) ≠ 0 := right_ne_zero_of_mul hsq_ne
      have h0R : (w0 : ℝ) * (coeffQ j n : ℝ) - (w1 : ℝ) * (ratP1 j n : ℝ) -
          (w2 : ℝ) * (ratP2 j n : ℝ) = 0 := by
        have := congrArg (fun x : ℚ => (x : ℝ)) (hall j)
        simpa using this
      rw [antiDerivF_sub_34, antiDerivF_sub_46]
      dsimp only [L]
      field_simp [hs_ne, hq_ne]
      have hs2 : s ^ 2 = 1 := by rw [sq, hs_sq]
      rw [hs2, one_mul]
      linarith
    have q0p : 0 < (antiDerivF ⟨0, by decide⟩ n 4 - antiDerivF ⟨0, by decide⟩ n 3) /
        (s * (coeffQ ⟨0, by decide⟩ n : ℝ)) ∧
        0 < (antiDerivF ⟨0, by decide⟩ n 6 - antiDerivF ⟨0, by decide⟩ n 4) /
        (s * (coeffQ ⟨0, by decide⟩ n : ℝ)) :=
      ⟨div_pos (I1_pos_01 _ (Or.inl rfl) n) hq0_pos, div_pos (I2_pos_all _ n) hq0_pos⟩
    have q1p : (antiDerivF ⟨1, by decide⟩ n 4 - antiDerivF ⟨1, by decide⟩ n 3) /
        (s * (coeffQ ⟨1, by decide⟩ n : ℝ)) < 0 ∧
        (antiDerivF ⟨1, by decide⟩ n 6 - antiDerivF ⟨1, by decide⟩ n 4) /
        (s * (coeffQ ⟨1, by decide⟩ n : ℝ)) < 0 :=
      ⟨div_neg_of_pos_of_neg (I1_pos_01 _ (Or.inr rfl) n) hq1_neg,
       div_neg_of_pos_of_neg (I2_pos_all _ n) hq1_neg⟩
    have q2p : 0 < (antiDerivF ⟨2, by decide⟩ n 4 - antiDerivF ⟨2, by decide⟩ n 3) /
        (s * (coeffQ ⟨2, by decide⟩ n : ℝ)) ∧
        (antiDerivF ⟨2, by decide⟩ n 6 - antiDerivF ⟨2, by decide⟩ n 4) /
        (s * (coeffQ ⟨2, by decide⟩ n : ℝ)) < 0 :=
      ⟨div_pos_of_neg_of_neg (I1_neg_23 _ (Or.inl rfl) n) hq2_neg,
       div_neg_of_pos_of_neg (I2_pos_all _ n) hq2_neg⟩
    have q3p : (antiDerivF ⟨3, by decide⟩ n 4 - antiDerivF ⟨3, by decide⟩ n 3) /
        (s * (coeffQ ⟨3, by decide⟩ n : ℝ)) < 0 ∧
        0 < (antiDerivF ⟨3, by decide⟩ n 6 - antiDerivF ⟨3, by decide⟩ n 4) /
        (s * (coeffQ ⟨3, by decide⟩ n : ℝ)) :=
      ⟨div_neg_of_neg_of_pos (I1_neg_23 _ (Or.inr rfl) n) hq3_pos,
       div_pos (I2_pos_all _ n) hq3_pos⟩
    have h0 := hL_eq ⟨0, by decide⟩
    have h1 := hL_eq ⟨1, by decide⟩
    have h2 := hL_eq ⟨2, by decide⟩
    have h3 := hL_eq ⟨3, by decide⟩
    rcases lt_trichotomy (w1 : ℝ) 0 with h1n | h1z | h1p
    · rcases lt_trichotomy (w2 : ℝ) 0 with h2n | h2z | h2p
      · nlinarith [q0p.1, q0p.2, q1p.1, q1p.2]
      · nlinarith [q0p.1, q1p.1]
      · nlinarith [q2p.1, q2p.2, q3p.1, q3p.2]
    · have hw2 : (w2 : ℝ) ≠ 0 := by
        have h1' : w1 = 0 := Int.cast_eq_zero.mp h1z
        exact Int.cast_ne_zero.mpr (fun h2' => hw ⟨h1', h2'⟩)
      rcases lt_or_gt_of_ne hw2 with h2n | h2p
      · nlinarith [q0p.2, q1p.2]
      · nlinarith [q0p.2, q1p.2]
    · rcases lt_trichotomy (w2 : ℝ) 0 with h2n | h2z | h2p
      · nlinarith [q2p.1, q2p.2, q3p.1, q3p.2]
      · nlinarith [q0p.1, q1p.1]
      · nlinarith [q0p.1, q0p.2, q1p.1, q1p.2]

end FourQuadrants

/-!
## 8. Master `Φ_n`-Reduced Linear-Form Measure (`κ = 7995 / 1000 < 8.00`) & Syracuse Cycle Bound
-/

section MasterReduction

private noncomputable def rQVal : ℝ := 11083 * 10 ^ 14
private noncomputable def rEVal : ℝ := 55291 / 10 ^ 7

/-- Master single-step inequality using the `Φ_n`-reduced denominator `effDen n ≤ 29285 ^ n`. -/
private theorem master_step_ineq {n : ℕ} (hn : 180000 ≤ n)
    (heff : (effDen n : ℝ) ≤ (29285 : ℝ) ^ n) (w0 w1 w2 : ℤ)
    (hne : w0 ≠ 0 ∨ w1 ≠ 0 ∨ w2 ≠ 0) :
    (1 : ℝ) ≤
      60 * rQVal ^ n *
        |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| +
      (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * rEVal ^ n := by
  obtain ⟨j, hj_ne⟩ := exists_quadrant_nonzero n w0 w1 w2 hne
  obtain ⟨⟨z1, hz1⟩, ⟨z2, hz2⟩⟩ := effDen_mul_ratP_int j hn
  set L_nat : ℕ := effDen n
  have hL_pos : (0 : ℝ) < (L_nat : ℝ) := Nat.cast_pos.mpr (effDen_pos n)
  set N_int : ℤ := w0 * (L_nat : ℤ) * coeffQ j n - w1 * z1 - w2 * z2
  have hN_cast : (N_int : ℚ) = (L_nat : ℚ) *
      ((w0 : ℚ) * (coeffQ j n : ℚ) - (w1 : ℚ) * ratP1 j n - (w2 : ℚ) * ratP2 j n) := by
    dsimp only [N_int]
    push_cast
    rw [mul_sub, mul_sub, show (L_nat : ℚ) * ((w1 : ℚ) * ratP1 j n) =
        (w1 : ℚ) * ((L_nat : ℚ) * ratP1 j n) by ring,
      show (L_nat : ℚ) * ((w2 : ℚ) * ratP2 j n) =
        (w2 : ℚ) * ((L_nat : ℚ) * ratP2 j n) by ring, hz1, hz2]
    ring
  have hN_ne : N_int ≠ 0 := by
    intro h0
    have hq0 : (N_int : ℚ) = 0 := by exact_mod_cast h0
    rw [hN_cast, mul_eq_zero] at hq0
    rcases hq0 with hL0 | hzero
    · exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (effDen_pos n))) hL0
    · exact hj_ne hzero
  have hN_abs_ge1 : (1 : ℝ) ≤ |(N_int : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |N_int| := Int.one_le_abs hN_ne
    have h1R : (1 : ℝ) ≤ ((|N_int| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h1R
  have hN_eq : (N_int : ℝ) = (L_nat : ℝ) * (coeffQ j n : ℝ) *
      ((w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)) -
      (L_nat : ℝ) * ((w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3) +
        (w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4)) := by
    have hNR : (N_int : ℝ) = (L_nat : ℝ) *
        ((w0 : ℝ) * (coeffQ j n : ℝ) - (w1 : ℝ) * (ratP1 j n : ℝ) - (w2 : ℝ) * (ratP2 j n : ℝ)) := by
      have := congrArg (fun x : ℚ => (x : ℝ)) hN_cast
      simpa using this
    rw [hNR, antiDerivF_sub_34, antiDerivF_sub_46]; ring
  have htri : |(N_int : ℝ)| ≤
      (L_nat : ℝ) * |(coeffQ j n : ℝ)| *
        |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| +
      (L_nat : ℝ) * (|(w1 : ℝ)| * |antiDerivF j n 4 - antiDerivF j n 3| +
        |(w2 : ℝ)| * |antiDerivF j n 6 - antiDerivF j n 4|) := by
    rw [hN_eq]
    calc |(L_nat : ℝ) * (coeffQ j n : ℝ) *
            ((w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)) -
          (L_nat : ℝ) * ((w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3) +
            (w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4))|
        ≤ |(L_nat : ℝ) * (coeffQ j n : ℝ) *
            ((w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2))| +
          |(L_nat : ℝ) * ((w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3) +
            (w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4))| := abs_sub _ _
      _ = (L_nat : ℝ) * |(coeffQ j n : ℝ)| *
            |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| +
          (L_nat : ℝ) * |(w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3) +
            (w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hL_pos]
      _ ≤ (L_nat : ℝ) * |(coeffQ j n : ℝ)| *
            |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| +
          (L_nat : ℝ) * (|(w1 : ℝ)| * |antiDerivF j n 4 - antiDerivF j n 3| +
            |(w2 : ℝ)| * |antiDerivF j n 6 - antiDerivF j n 4|) := by
          gcongr
          calc |(w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3) +
                (w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4)|
              ≤ |(w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3)| +
                |(w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4)| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul]
  have hQ := abs_coeffQ_le j n
  have hI1 := abs_I1_le j n
  have hI2 := abs_I2_le j n
  have hQ_prod : (29285 : ℝ) ^ n * (37845 * 10 ^ 9 : ℝ) ^ n ≤ rQVal ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by unfold rQVal; norm_num) n
  have hE_prod : (29285 : ℝ) ^ n * (1888 / (10 : ℝ) ^ 10) ^ n ≤ rEVal ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by unfold rEVal; norm_num) n
  have hterm1 : (L_nat : ℝ) * |(coeffQ j n : ℝ)| *
      |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| ≤
      60 * rQVal ^ n *
        |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| := by
    have hmul : (L_nat : ℝ) * |(coeffQ j n : ℝ)| ≤ 60 * rQVal ^ n := by
      calc (L_nat : ℝ) * |(coeffQ j n : ℝ)|
          ≤ (29285 : ℝ) ^ n * (60 * (37845 * 10 ^ 9 : ℝ) ^ n) :=
            mul_le_mul heff hQ (abs_nonneg _) (by positivity)
        _ = 60 * ((29285 : ℝ) ^ n * (37845 * 10 ^ 9 : ℝ) ^ n) := by ring
        _ ≤ 60 * rQVal ^ n := mul_le_mul_of_nonneg_left hQ_prod (by norm_num)
    exact mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
  have hterm2 : (L_nat : ℝ) * (|(w1 : ℝ)| * |antiDerivF j n 4 - antiDerivF j n 3| +
      |(w2 : ℝ)| * |antiDerivF j n 6 - antiDerivF j n 4|) ≤
      (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * rEVal ^ n := by
    have hsum : |(w1 : ℝ)| * |antiDerivF j n 4 - antiDerivF j n 3| +
        |(w2 : ℝ)| * |antiDerivF j n 6 - antiDerivF j n 4| ≤
        (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * (1888 / (10 : ℝ) ^ 10) ^ n := by
      have s1 := mul_le_mul_of_nonneg_left hI1 (abs_nonneg (w1 : ℝ))
      have s2 := mul_le_mul_of_nonneg_left hI2 (abs_nonneg (w2 : ℝ))
      linarith
    calc (L_nat : ℝ) * (|(w1 : ℝ)| * |antiDerivF j n 4 - antiDerivF j n 3| +
            |(w2 : ℝ)| * |antiDerivF j n 6 - antiDerivF j n 4|)
        ≤ (29285 : ℝ) ^ n * ((|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * (1888 / (10 : ℝ) ^ 10) ^ n) :=
          mul_le_mul heff hsum (by positivity) (by positivity)
      _ = (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * ((29285 : ℝ) ^ n * (1888 / (10 : ℝ) ^ 10) ^ n) := by ring
      _ ≤ (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * rEVal ^ n :=
          mul_le_mul_of_nonneg_left hE_prod (by positivity)
  linarith

/-- Chunked 5-line `norm_num` certification of `rQVal ^ 200 * rEVal ^ 1599 ≤ 1` (`1599 / 200 = 7.995`). -/
private theorem rQ_200_rE_1599_le_one : rQVal ^ 200 * rEVal ^ 1599 ≤ 1 := by
  have hc8 : rQVal * rEVal ^ 8 ≤ 969 / 1000 := by unfold rQVal rEVal; norm_num
  have hc7 : rQVal * rEVal ^ 7 ≤ 176 := by unfold rQVal rEVal; norm_num
  have h25 : ((969 : ℝ) / 1000) ^ 25 ≤ 46 / 100 := by norm_num
  have h24 : ((969 : ℝ) / 1000) ^ 24 ≤ 47 / 100 := by norm_num
  have h199 : (rQVal * rEVal ^ 8) ^ 199 ≤ (46 / 100 : ℝ) ^ 7 * (47 / 100) := by
    have h1 := pow_le_pow_left₀ (by unfold rQVal rEVal; positivity) hc8 199
    have hsplit : ((969 : ℝ) / 1000) ^ 199 = (((969 : ℝ) / 1000) ^ 25) ^ 7 * ((969 : ℝ) / 1000) ^ 24 := by
      rw [← pow_mul, ← pow_add]
    rw [hsplit] at h1
    have h2 : (((969 : ℝ) / 1000) ^ 25) ^ 7 ≤ (46 / 100 : ℝ) ^ 7 :=
      pow_le_pow_left₀ (by positivity) h25 7
    exact le_trans h1 (mul_le_mul h2 h24 (by positivity) (by positivity))
  have hfac : rQVal ^ 200 * rEVal ^ 1599 = (rQVal * rEVal ^ 8) ^ 199 * (rQVal * rEVal ^ 7) := by
    rw [mul_pow, ← pow_mul]; ring
  rw [hfac]
  calc (rQVal * rEVal ^ 8) ^ 199 * (rQVal * rEVal ^ 7)
      ≤ ((46 / 100 : ℝ) ^ 7 * (47 / 100)) * 176 :=
        mul_le_mul h199 hc7 (by unfold rQVal rEVal; positivity) (by positivity)
    _ ≤ 1 := by norm_num

/-- Master parameter-choice lemma for `effDen`: yields `c * H ^ (-(7995 / 1000)) ≤ |L|`. -/
private theorem linear_form_lower_of_effDen {N₀ : ℕ} (hN₀ : 180000 ≤ N₀)
    (heff : ∀ n : ℕ, N₀ ≤ n → (effDen n : ℝ) ≤ (29285 : ℝ) ^ n)
    {B H : ℝ} (hB : 1 ≤ B) (hH : 1 ≤ H)
    {w0 w1 w2 : ℤ} (hne : w0 ≠ 0 ∨ w1 ≠ 0 ∨ w2 ≠ 0)
    (hw_le : |(w1 : ℝ)| + 3 * |(w2 : ℝ)| ≤ B * H) :
    (1 / (120 * rQVal ^ N₀ * (2 * B) ^ ((7995 : ℝ) / 1000))) * H ^ (-(7995 / 1000 : ℝ)) ≤
      |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| := by
  set κ : ℝ := (7995 : ℝ) / 1000
  have hκ_eq : κ = (1599 : ℝ) / 200 := by dsimp only [κ]; norm_num
  have hrQ_pos : 0 < rQVal := by unfold rQVal; norm_num
  have hrQ_ge1 : 1 ≤ rQVal := by unfold rQVal; norm_num
  have hrE_pos : 0 < rEVal := by unfold rEVal; norm_num
  have hrE_lt1 : rEVal < 1 := by unfold rEVal; norm_num
  have hQ_le_E : ∀ m : ℕ, rQVal ^ m ≤ (rEVal ^ m) ^ (-κ) := by
    intro m
    have hpow200 : (rQVal ^ m) ^ (200 : ℕ) * (rEVal ^ m) ^ 1599 ≤ 1 := by
      calc (rQVal ^ m) ^ 200 * (rEVal ^ m) ^ 1599
          = (rQVal ^ 200) ^ m * (rEVal ^ 1599) ^ m := by
              rw [← pow_mul, ← pow_mul, mul_comm m 200, mul_comm m 1599, pow_mul, pow_mul]
        _ = (rQVal ^ 200 * rEVal ^ 1599) ^ m := (mul_pow _ _ _).symm
        _ ≤ 1 ^ m := pow_le_pow_left₀ (by positivity) rQ_200_rE_1599_le_one m
        _ = 1 := one_pow m
    have hrE_m_pos : 0 < rEVal ^ m := pow_pos hrE_pos m
    have hle1 : (rQVal ^ m) ^ (200 : ℝ) * (rEVal ^ m) ^ (1599 : ℝ) ≤ 1 := by
      rw [show (200 : ℝ) = ((200 : ℕ) : ℝ) by norm_num,
          show (1599 : ℝ) = ((1599 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast]
      exact hpow200
    have hle2 : rQVal ^ m ≤ ((rEVal ^ m) ^ (-(1599 : ℝ))) ^ ((1 : ℝ) / 200) := by
      have h1 : (rQVal ^ m) ^ (200 : ℝ) ≤ (rEVal ^ m) ^ (-(1599 : ℝ)) := by
        rw [Real.rpow_neg hrE_m_pos.le, ← one_div, le_div_iff₀ (by positivity)]
        exact hle1
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 200)
      rw [← Real.rpow_mul (by positivity)] at h2
      simpa using h2
    rw [← Real.rpow_mul hrE_m_pos.le] at hle2
    have hexp : -(1599 : ℝ) * (1 / 200 : ℝ) = -κ := by rw [hκ_eq]; ring
    rwa [hexp] at hle2
  have hex : ∃ n : ℕ, N₀ ≤ n ∧ 2 * B * H * rEVal ^ n ≤ 1 := by
    have htend : Filter.Tendsto (fun n : ℕ => 2 * B * H * rEVal ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrE_pos.le hrE_lt1).const_mul (2 * B * H)
    have hev := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
      (Filter.eventually_ge_atTop N₀)
    rcases hev.exists with ⟨n, hn1, hn2⟩
    exact ⟨n, hn2, le_of_lt hn1⟩
  classical
  set n := Nat.find hex
  have hn_spec : N₀ ≤ n ∧ 2 * B * H * rEVal ^ n ≤ 1 := Nat.find_spec hex
  have hstep := master_step_ineq (le_trans hN₀ hn_spec.1) (heff n hn_spec.1) w0 w1 w2 hne
  have herr_le : (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * rEVal ^ n ≤ 1 / 2 := by
    calc (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * rEVal ^ n
        ≤ (B * H) * rEVal ^ n := mul_le_mul_of_nonneg_right hw_le (pow_nonneg hrE_pos.le n)
      _ = (2 * B * H * rEVal ^ n) / 2 := by
          rw [mul_assoc 2, mul_assoc 2, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      _ ≤ 1 / 2 := div_le_div_of_nonneg_right hn_spec.2 (by norm_num)
  have hL_ge : 1 / 2 ≤ 60 * rQVal ^ n *
      |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| := by
    linarith
  have hrQ_bound : rQVal ^ n ≤ rQVal ^ N₀ * (2 * B * H) ^ κ := by
    by_cases hne_N : n = N₀
    · rw [hne_N]
      have hge1 : 1 ≤ (2 * B * H) ^ κ :=
        Real.one_le_rpow (by nlinarith) (by dsimp only [κ]; positivity)
      nlinarith [pow_pos hrQ_pos N₀]
    · have hgt : N₀ < n := lt_of_le_of_ne hn_spec.1 (Ne.symm hne_N)
      have hmin := Nat.find_min hex (show n - 1 < n by omega)
      push Not at hmin
      have hprev : 1 < 2 * B * H * rEVal ^ (n - 1) := hmin (by omega)
      have hinv : (2 * B * H)⁻¹ < rEVal ^ (n - 1) := by
        rw [inv_lt_iff_one_lt_mul₀' (by positivity)]; exact hprev
      have hE_neg : (rEVal ^ (n - 1)) ^ (-κ) ≤ (2 * B * H) ^ κ := by
        have hκ_nn : 0 ≤ κ := by dsimp only [κ]; positivity
        have h1 : (rEVal ^ (n - 1)) ^ (-κ) ≤ ((2 * B * H)⁻¹) ^ (-κ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hinv.le hκ_nn)
        rwa [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg] at h1
      have hQ_prev : rQVal ^ (n - 1) ≤ (2 * B * H) ^ κ :=
        le_trans (hQ_le_E (n - 1)) hE_neg
      have hsplit : n = 1 + (n - 1) := by omega
      have hN0_pow : rQVal ^ 1 ≤ rQVal ^ N₀ := pow_le_pow_right₀ hrQ_ge1 (by omega)
      conv_lhs => rw [hsplit, pow_add]
      exact mul_le_mul hN0_pow hQ_prev (by positivity) (by positivity)
  have hmul_pow : (2 * B * H) ^ κ = (2 * B) ^ κ * H ^ κ :=
    Real.mul_rpow (by positivity) (by positivity)
  have hden_pos : 0 < 120 * rQVal ^ N₀ * (2 * B) ^ κ := by positivity
  have hL_ge2 : 1 ≤ 120 * (rQVal ^ N₀ * (2 * B * H) ^ κ) *
      |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrQ_bound (by norm_num : (0 : ℝ) ≤ 60))
      (abs_nonneg ((w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)))
    linarith
  rw [hmul_pow] at hL_ge2
  have hH_pos : 0 < H ^ κ := by positivity
  rw [Real.rpow_neg (by positivity), div_mul_eq_mul_div, one_mul,
    div_le_iff₀ hden_pos, inv_le_iff_one_le_mul₀' hH_pos]
  linarith [show H ^ κ * (|(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) +
      (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| * (120 * rQVal ^ N₀ * (2 * B) ^ κ)) =
    120 * (rQVal ^ N₀ * ((2 * B) ^ κ * H ^ κ)) *
      |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| by ring]

private theorem basis_change_log2_log3 (u0 u1 u2 : ℤ) :
    (u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3 =
      (u0 : ℝ) + ((u1 + u2 : ℤ) : ℝ) * Real.log ((4 : ℝ) / 3) +
        ((u1 + 2 * u2 : ℤ) : ℝ) * Real.log ((3 : ℝ) / 2) := by
  have h2 : Real.log (2 : ℝ) = Real.log ((4 : ℝ) / 3) + Real.log ((3 : ℝ) / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; congr 1; norm_num
  have h3 : Real.log (3 : ℝ) = Real.log ((4 : ℝ) / 3) + 2 * Real.log ((3 : ℝ) / 2) := by
    rw [show 2 * Real.log ((3 : ℝ) / 2) = Real.log (((3 : ℝ) / 2) ^ 2) by
        rw [Real.log_pow]; push_cast; ring,
      ← Real.log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  rw [h2, h3]; push_cast; ring

private theorem basis_change_2term (k S : ℕ) :
    (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 =
      (0 : ℤ) + (((S : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.log ((4 : ℝ) / 3) +
        (((S : ℤ) - 2 * (k : ℤ) : ℤ) : ℝ) * Real.log ((3 : ℝ) / 2) := by
  have h := basis_change_log2_log3 0 (S : ℤ) (-(k : ℤ))
  push_cast at h ⊢
  linarith

private theorem log_4_3_gt_quarter : (1 / 4 : ℝ) < Real.log ((4 : ℝ) / 3) := by
  have h : Real.exp ((1 : ℝ) / 4) < 4 / 3 := by
    have ht := exp_le_taylor8 (y := 1 / 4) (by norm_num) (by norm_num)
    have hn : (∑ m ∈ Finset.range 8, ((1 : ℝ) / 4) ^ m / (m.factorial : ℝ)) +
        ((1 : ℝ) / 4) ^ 8 * (9 / (Nat.factorial 8 * 8 : ℝ)) < 4 / 3 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    exact lt_of_le_of_lt ht hn
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  exact h

private theorem log_3_2_gt_quarter : (1 / 4 : ℝ) < Real.log ((3 : ℝ) / 2) :=
  lt_trans log_4_3_gt_quarter (Real.log_lt_log (by norm_num) (by norm_num))

private theorem two_term_easy_cases {k S : ℕ} (hk : 1 ≤ k) (h : S ≤ k ∨ 2 * k ≤ S) :
    (1 / 4 : ℝ) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases h with hle | hge
  · have hleR : (S : ℝ) ≤ k := by exact_mod_cast hle
    have hdiff : (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 ≥ (k : ℝ) * Real.log ((3 : ℝ) / 2) := by
      rw [Real.log_div (by norm_num) (by norm_num)]; nlinarith
    have hge14 : (1 / 4 : ℝ) ≤ (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
      nlinarith [log_3_2_gt_quarter]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hge14
  · have hgeR : 2 * (k : ℝ) ≤ S := by exact_mod_cast hge
    have hdiff : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≥ (k : ℝ) * Real.log ((4 : ℝ) / 3) := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show Real.log (4 : ℝ) = 2 * Real.log 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
      nlinarith
    have hge14 : (1 / 4 : ℝ) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
      nlinarith [log_4_3_gt_quarter]
    rw [abs_of_nonneg (by linarith)]
    exact hge14

private theorem cycle_period_from_rhin {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hRhin : ∀ k S : ℕ, 1 ≤ k → 1 ≤ S →
      c * (k : ℝ) ^ (-κ) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|)
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (3 * c) ^ (1 / (κ + 1)) * (syrCycleMin n₀ k : ℝ) ^ (1 / (κ + 1)) < (k : ℝ) := by
  have hS_pos : 1 ≤ syracuseExpSum k n₀ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simp only [syracuseExpSum]
    have hv := syracuseVal_pos (Nat.odd_iff.mp (syracuseIter_odd hodd m))
    omega
  have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  have hlow := hRhin k (syracuseExpSum k n₀) hk hS_pos
  have hpos_gap : 0 < (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have hpow := syracuse_cycle_pow_lt hk hcyc
    have hpowR : (3 : ℝ) ^ k < (2 : ℝ) ^ syracuseExpSum k n₀ := by exact_mod_cast hpow
    have hlog := Real.log_lt_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  rw [abs_of_pos hpos_gap] at hlow
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) := by
    rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, _, hj⟩
    have hj_gt1 := syracuseIter_gt_one_of_cycle hn hodd hk hcyc j
    rw [hj] at hj_gt1
    exact Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcomb : c * (k : ℝ) ^ (-κ) < (k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) := lt_of_le_of_lt hlow hgap
  have hmul : 3 * c * (syrCycleMin n₀ k : ℝ) < (k : ℝ) ^ (κ + 1) := by
    have h1 : 3 * (syrCycleMin n₀ k : ℝ) * (c * (k : ℝ) ^ (-κ)) < (k : ℝ) := by
      rwa [lt_div_iff₀' (by positivity)] at hcomb
    have h2 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hk_pos κ)
    rw [mul_assoc, mul_assoc, mul_assoc c, ← Real.rpow_add hk_pos, neg_add_cancel,
      Real.rpow_zero, mul_one] at h2
    have h3 : (k : ℝ) * (k : ℝ) ^ κ = (k : ℝ) ^ (κ + 1) := by
      rw [Real.rpow_add hk_pos, Real.rpow_one, mul_comm]
    linarith
  have hpow := Real.rpow_lt_rpow (by positivity) hmul (by positivity : (0 : ℝ) < 1 / (κ + 1))
  rw [Real.mul_rpow (by positivity) hnmin_pos.le, ← Real.rpow_mul hk_pos.le,
    mul_one_div_cancel (by positivity : κ + 1 ≠ 0), Real.rpow_one] at hpow
  exact hpow

/-- **First Live `PrimeBandPNT` Frobenius `Φ_n` Linear-Form Measure (`κ = 7995 / 1000 < 8.00`)**:
using ONLY the 4-factor linear polynomial `(z-3)^6 (z-4)^8 (z-6)^6 (z-5)^2` (`D₁ = 11`) plus 10
Frobenius prime-band cancellations (slashing `9.428 → 7.995`, `-1.433` gain!), there exists
`c > 0` such that for ALL `k ≥ 1, S ≥ 1`,
`c * (k : ℝ) ^ (-(7995 / 1000 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|`. -/
theorem frobenius_phi_rhin_linear_form_log2_log3_7995 :
    ∃ c : ℝ, 0 < c ∧ ∀ k S : ℕ, 1 ≤ k → 1 ≤ S →
      c * (k : ℝ) ^ (-(7995 / 1000 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  rcases eventually_effDen_le_29285_pow with ⟨N₀, hN₀, heff⟩
  let c0 : ℝ := 1 / (120 * rQVal ^ N₀ * (2 * 4 : ℝ) ^ ((7995 : ℝ) / 1000))
  have hrQ_pos : 0 < rQVal := by unfold rQVal; norm_num
  refine ⟨min c0 (1 / 4), lt_min (by positivity) (by norm_num), fun k S hk _ => ?_⟩
  by_cases hband : S ≤ k ∨ 2 * k ≤ S
  · have h14 := two_term_easy_cases hk hband
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpow_le1 : (k : ℝ) ^ (-(7995 / 1000 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
    calc min c0 (1 / 4) * (k : ℝ) ^ (-(7995 / 1000 : ℝ))
        ≤ (1 / 4 : ℝ) * 1 := mul_le_mul (min_le_right _ _) hpow_le1 (by positivity) (by norm_num)
      _ ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by linarith
  · push Not at hband
    have hw : |(((S : ℤ) - (k : ℤ) : ℤ) : ℝ)| + 3 * |(((S : ℤ) - 2 * (k : ℤ) : ℤ) : ℝ)| ≤
        4 * (k : ℝ) := by
      have h1 : (k : ℝ) < S := by exact_mod_cast hband.1
      have h2 : (S : ℝ) < 2 * k := by exact_mod_cast hband.2
      push_cast
      rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
      linarith
    have hne : (0 : ℤ) ≠ 0 ∨ (S : ℤ) - (k : ℤ) ≠ 0 ∨ (S : ℤ) - 2 * (k : ℤ) ≠ 0 :=
      Or.inr (Or.inl (by omega))
    have hmain := linear_form_lower_of_effDen hN₀ heff (B := 4) (H := (k : ℝ))
      (by norm_num) (by exact_mod_cast hk) hne hw
    rw [← basis_change_2term k S] at hmain
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hmain

/-- **First Live `PrimeBandPNT` Frobenius `Φ_n` Full 3-Term Linear Independence Measure (`κ = 7995 / 1000`)**:
there exists `c > 0` such that for ALL integers `u0, u1, u2` with `u1 ≠ 0 ∨ u2 ≠ 0`,
`c * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(7995 / 1000 : ℝ)) ≤ |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3|`. -/
theorem frobenius_phi_rhin_linear_independence_1_log2_log3_7995 :
    ∃ c : ℝ, 0 < c ∧ ∀ u0 u1 u2 : ℤ, u1 ≠ 0 ∨ u2 ≠ 0 →
      c * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(7995 / 1000 : ℝ)) ≤
        |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
  rcases eventually_effDen_le_29285_pow with ⟨N₀, hN₀, heff⟩
  let c0 : ℝ := 1 / (120 * rQVal ^ N₀ * (2 * 11 : ℝ) ^ ((7995 : ℝ) / 1000))
  have hrQ_pos : 0 < rQVal := by unfold rQVal; norm_num
  refine ⟨c0, by positivity, fun u0 u1 u2 h => ?_⟩
  set H_nat : ℕ := max u1.natAbs u2.natAbs
  have hH_ge1 : 1 ≤ H_nat := by
    rcases h with h1 | h2
    · exact le_trans (Int.natAbs_pos.mpr h1) (le_max_left _ _)
    · exact le_trans (Int.natAbs_pos.mpr h2) (le_max_right _ _)
  have hH1 : (1 : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast hH_ge1
  have hu1 : |(u1 : ℝ)| ≤ (H_nat : ℝ) := by
    have hR : (u1.natAbs : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast le_max_left u1.natAbs u2.natAbs
    simpa [Nat.cast_natAbs] using hR
  have hu2 : |(u2 : ℝ)| ≤ (H_nat : ℝ) := by
    have hR : (u2.natAbs : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast le_max_right u1.natAbs u2.natAbs
    simpa [Nat.cast_natAbs] using hR
  have hw : |((u1 + u2 : ℤ) : ℝ)| + 3 * |((u1 + 2 * u2 : ℤ) : ℝ)| ≤ 11 * (H_nat : ℝ) := by
    push_cast
    have t1 : |(u1 : ℝ) + (u2 : ℝ)| ≤ |(u1 : ℝ)| + |(u2 : ℝ)| := abs_add_le _ _
    have t2 : |(u1 : ℝ) + 2 * (u2 : ℝ)| ≤ |(u1 : ℝ)| + 2 * |(u2 : ℝ)| := by
      calc |(u1 : ℝ) + 2 * (u2 : ℝ)| ≤ |(u1 : ℝ)| + |2 * (u2 : ℝ)| := abs_add_le _ _
        _ = |(u1 : ℝ)| + 2 * |(u2 : ℝ)| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hne : u0 ≠ 0 ∨ u1 + u2 ≠ 0 ∨ u1 + 2 * u2 ≠ 0 := by
    by_contra h0; push Not at h0; omega
  have hmain := linear_form_lower_of_effDen hN₀ heff (B := 11) (H := (H_nat : ℝ))
    (by norm_num) hH1 hne hw
  rwa [← basis_change_log2_log3 u0 u1 u2] at hmain

/-- **Frobenius `Φ_n` Universal Syracuse Cycle-Period Lower Bound (`1000 / 8995 > 1 / 9`)**:
there exists `c > 0` such that EVERY nontrivial positive odd Syracuse cycle satisfies
`c * (syrCycleMin n₀ k : ℝ) ^ ((1000 : ℝ) / 8995) ≤ (k : ℝ)`. -/
theorem frobenius_phi_syracuse_cycle_period_7995 :
    ∃ c : ℝ, 0 < c ∧ ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c * (syrCycleMin n₀ k : ℝ) ^ ((1000 : ℝ) / 8995) ≤ (k : ℝ) := by
  rcases frobenius_phi_rhin_linear_form_log2_log3_7995 with ⟨c0, hc0, hRhin⟩
  refine ⟨(3 * c0) ^ ((1000 : ℝ) / 8995), by positivity, fun hn hodd hk hcyc => ?_⟩
  have h := cycle_period_from_rhin hc0 (by norm_num : (0 : ℝ) < 7995 / 1000) hRhin hn hodd hk hcyc
  have hexp : (1 : ℝ) / ((7995 : ℝ) / 1000 + 1) = 1000 / 8995 := by norm_num
  rw [hexp] at h
  exact le_of_lt h

/-- **Frobenius `Φ_n` Clean `1 / 9` Universal Syracuse Cycle-Period Lower Bound**:
there exists `c > 0` such that EVERY nontrivial positive odd Syracuse cycle satisfies
`c * (syrCycleMin n₀ k : ℝ) ^ ((1 : ℝ) / 9) ≤ (k : ℝ)`. -/
theorem frobenius_phi_syracuse_cycle_period_1_9 :
    ∃ c : ℝ, 0 < c ∧ ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c * (syrCycleMin n₀ k : ℝ) ^ ((1 : ℝ) / 9) ≤ (k : ℝ) := by
  rcases frobenius_phi_syracuse_cycle_period_7995 with ⟨c, hc, hbound⟩
  refine ⟨c, hc, fun {n₀ k} hn hodd hk hcyc => ?_⟩
  have h1 : (1 : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := by
    rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, _, hj⟩
    have hj_gt1 := syracuseIter_gt_one_of_cycle hn hodd hk hcyc j
    rw [hj] at hj_gt1
    exact_mod_cast (show 1 ≤ syrCycleMin n₀ k by omega)
  have hpow : (syrCycleMin n₀ k : ℝ) ^ ((1 : ℝ) / 9) ≤
      (syrCycleMin n₀ k : ℝ) ^ ((1000 : ℝ) / 8995) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_left hpow hc.le) (hbound hn hodd hk hcyc)

end MasterReduction

end
