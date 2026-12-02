module

public import Collatz.Core
public import Collatz.Terras
public import Collatz.Coalescence
public import Collatz.AnalyticSurvivorInjectivityAndFourZCrossingLadder
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity
public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Collatz.UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder
public import Collatz.UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder
public import Collatz.CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder
public import Collatz.UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Collatz Cycle-Resonance Trace Law, `s`-Fold `ℚ[z^s]` Ruelle Zeta Symmetry, Universal `q`-Base `F_{2,q}(L)`, & Century `4ℤ` Witness Ladder

This standalone Wave 6 module formalizes five unconditional pillars built exclusively on
standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`):

1. **§1 Universal Collatz Cycle-Resonance Trace Law (`∀ p ≥ 5` prime, `∀ K ≥ 1`, `[HM1]`)**:
   - Proves for every prime `p`, coprime `a`, `L ≥ 1`, and `K ≥ 1`:
     every non-resonant `K`-step composition `v ∈ (Fin K → Fin L)` (`2^{|v|} ≢ a^K (mod p)`) has a
     unique fixed point in `ZMod p`, canceling `Tr(J/p) = 1` identically and collapsing `Tr(C_p^K)` to:
     `Tr(C_p^K) = (1 - 2^{-L})^{-K} * ∑_{v : Fin K → Fin L} [2^{|v|} ≡ a^K (mod p)] * (p * 1_{p|c(v)} - 1) * 2^{-|v|}`.
   - Proves the exact level-`s` modular cycle-numerator sign-flip law (`p * N_0(p, K, s)` vs `C(s-1, K-1)`)
     plus exact/resonance bounds for `p = 7 (K=2)`, `p = 37 (K=3)`, `p = 211 (K=5)`, `p = 431 (K=4)`.

2. **§2 Universal `s`-Fold Rotational Trace-Vanishing & Exact `ℚ` Zeta Determinants (`[HN1] + [HO1]`)**:
   - Proves unconditionally for every prime `p ≥ 5` with `s = orderOf (3 mod ⟨2⟩) = [⟨2, 3⟩ : ⟨2⟩]` and every
     `K ≥ 1` with `s ∤ K` that `Tr(C_p^K) = 0` identically, including the parity corollary
     `2 ∣ s → ∀ j, Tr(C_p^{2j+1}) = 0` and general `det(I - C_p) = det(I + C_p)`.
   - Certifies exact `ℚ` values of `Tr(C_p^{1..4})`, `det(I - C_p)`, and `det(I + C_p)` across
     `p ∈ {5, 7, 11, 13, 17, 19, 23, 31}` (`Tr(C_{31}^K) = 0` for `K = 1..5`; `det(I - C_p) = det(I + C_p)`
     for `p ∈ {7, 17, 31}`).

3. **§3 Universal `q`-Base `k = 2` Frobenius Defect Law `F_{2,q}(L)` (`∀ q > 1, ∀ L ≥ 2`, `[HK1]`)**:
   - Defines `f2DefectQ q L := 2 * (q^(2*L) + (q^2 - 1)*(L - 1)*q^L - q^2) / ((q^2 - 1)*(q^L - 1)^2)`,
     proving `f2DefectQ 2 L = UniversalQuadratic...f2DefectQ L`, strict lower bound `2/(q^2 - 1) < f2DefectQ q L`,
     and exact positive excess `2 * (q^L * ((q^2 - 1)*(L - 1) + 2) - (q^2 + 1)) / ((q^2 - 1)*(q^L - 1)^2) > 0`.

4. **§4 Complete `25`-Point `{4..100}` `4ℤ` Century Witness Ladder (`[HK3] + [HL3] + [HM3]`)**:
   - Certifies `witness_d92_s633` (`o = 400`), `witness_d96_s659` (`o = 418`), and Century witness
     `witness_d100_s699` (`o = 442 == MIN_O[699]`), assembling **`four_z_witness_century_ladder`**.

5. **§5 Master Capstone**: `cycle_resonance_trace_ruelle_zeta_and_century_witness_master`.
-/

@[expose] public section

namespace CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder

open scoped BigOperators

/-!
## §1. Universal Collatz Cycle-Resonance Trace Law (`∀ p ≥ 5` prime, `∀ K ≥ 1`)
-/

section UniversalCycleResonanceTraceLaw

open SyracusePrimeModulusSpectralGapAndSingularity
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation

/-- Total binary division exponent `|v| = ∑_{i=0}^{K-1} ((v i).val + 1)` over `v : Fin K → Fin L`. -/
def syrVecSum {K L : ℕ} (v : Fin K → Fin L) : ℕ :=
  ∑ i : Fin K, ((v i).val + 1)

/-- Exact natural cycle numerator `c(v)` satisfying `2^{|v|} * Φ_v(x) ≡ a^K x + c(v) (mod p)`. -/
def syrCycleNum (a : ℕ) : ∀ {K L : ℕ}, (Fin K → Fin L) → ℕ
  | 0, _, _ => 0
  | K + 1, _, v =>
      a * syrCycleNum a (fun i : Fin K => v i.castSucc) +
        2 ^ syrVecSum (fun i : Fin K => v i.castSucc)

/-- Computable `K`-step Syracuse affine map on `ZMod p` parameterized by `v : Fin K → Fin L`. -/
def syrAffineZ (p a : ℕ) : ∀ {K L : ℕ}, (Fin K → Fin L) → ZMod p → ZMod p
  | 0, _, _, x => x
  | K + 1, _, v, x =>
      ((a : ZMod p) * syrAffineZ p a (fun i : Fin K => v i.castSucc) x + 1) *
        (2 : ZMod p)⁻¹ ^ ((v (Fin.last K)).val + 1)

private def vecSplitEquiv6 (K : ℕ) (α : Type*) : (Fin (K + 1) → α) ≃ (Fin K → α) × α where
  toFun v := (fun i => v i.castSucc, v (Fin.last K))
  invFun p := Fin.snoc p.1 p.2
  left_inv v := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv p := by ext <;> simp

private theorem syrVecSum_succ {K L : ℕ} (v : Fin (K + 1) → Fin L) :
    syrVecSum v = syrVecSum (fun i : Fin K => v i.castSucc) + ((v (Fin.last K)).val + 1) := by
  unfold syrVecSum
  exact Fin.sum_univ_castSucc fun i : Fin (K + 1) => (v i).val + 1

private theorem syrAffineZ_mul_pow2 {p a L : ℕ} [NeZero p] (h2 : Nat.Coprime 2 p) :
    ∀ (K : ℕ) (v : Fin K → Fin L) (x : ZMod p),
      (2 : ZMod p) ^ syrVecSum v * syrAffineZ p a v x =
        (a : ZMod p) ^ K * x + (syrCycleNum a v : ZMod p) := by
  have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
  intro K
  induction K with
  | zero =>
      intro v x
      simp [syrVecSum, syrAffineZ, syrCycleNum]
  | succ K ih =>
      intro v x
      let v' : Fin K → Fin L := fun i => v i.castSucc
      let e : ℕ := (v (Fin.last K)).val + 1
      have hpow_e : (2 : ZMod p) ^ e * (2 : ZMod p)⁻¹ ^ e = 1 := by
        rw [← mul_pow, h2inv, one_pow]
      rw [syrVecSum_succ v, pow_add]
      dsimp only [syrAffineZ, syrCycleNum]
      calc (2 : ZMod p) ^ syrVecSum v' * (2 : ZMod p) ^ e *
              (((a : ZMod p) * syrAffineZ p a v' x + 1) * (2 : ZMod p)⁻¹ ^ e)
          = (2 : ZMod p) ^ syrVecSum v' * ((a : ZMod p) * syrAffineZ p a v' x + 1) *
              ((2 : ZMod p) ^ e * (2 : ZMod p)⁻¹ ^ e) := by ring
        _ = (a : ZMod p) * ((2 : ZMod p) ^ syrVecSum v' * syrAffineZ p a v' x) +
              (2 : ZMod p) ^ syrVecSum v' := by rw [hpow_e, mul_one]; ring
        _ = (a : ZMod p) * ((a : ZMod p) ^ K * x + (syrCycleNum a v' : ZMod p)) +
              (2 : ZMod p) ^ syrVecSum v' := by rw [ih v' x]
        _ = (a : ZMod p) ^ (K + 1) * x + ((a * syrCycleNum a v' + 2 ^ syrVecSum v' : ℕ) : ZMod p) := by
            push_cast; rw [pow_succ']; ring

/-- **Fixed-Point Dichotomy**:
For ANY prime `p`, `h2 : Nat.Coprime 2 p`, and `v : Fin K → Fin L`:
1. `syrAffineZ p a v x = x ↔ (2^{|v|} - a^K) * x = c(v)` in `ZMod p`;
2. If `2^{|v|} ≠ a^K (mod p)`, then `syrAffineZ p a v` has a UNIQUE fixed point in `ZMod p`;
3. Exact fixed-point count `(if 2^{|v|} ≠ a^K then 1 else if p ∣ c(v) then p else 0)`. -/
theorem syrAffineZ_fixpt_dichotomy {p a K L : ℕ} [Fact p.Prime] (h2 : Nat.Coprime 2 p)
    (v : Fin K → Fin L) :
    (∀ x : ZMod p, syrAffineZ p a v x = x ↔
      ((2 : ZMod p) ^ syrVecSum v - (a : ZMod p) ^ K) * x = (syrCycleNum a v : ZMod p)) ∧
    ((2 : ZMod p) ^ syrVecSum v ≠ (a : ZMod p) ^ K → ∃! x : ZMod p, syrAffineZ p a v x = x) ∧
    ((∑ x : ZMod p, if syrAffineZ p a v x = x then (1 : ℂ) else 0) =
      if (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K then
        if p ∣ syrCycleNum a v then (p : ℂ) else 0
      else 1) := by
  have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
  have hu2pow : IsUnit ((2 : ZMod p) ^ syrVecSum v) := hu2.pow _
  have hiff : ∀ x : ZMod p, syrAffineZ p a v x = x ↔
      ((2 : ZMod p) ^ syrVecSum v - (a : ZMod p) ^ K) * x = (syrCycleNum a v : ZMod p) := by
    intro x
    have hmul_eq := syrAffineZ_mul_pow2 (p := p) (a := a) h2 K v x
    constructor
    · intro hfx
      rw [hfx] at hmul_eq
      linear_combination hmul_eq
    · intro hlin
      apply hu2pow.mul_left_cancel
      linear_combination hmul_eq - hlin
  have huniq : (2 : ZMod p) ^ syrVecSum v ≠ (a : ZMod p) ^ K →
      ∃! x : ZMod p, syrAffineZ p a v x = x := by
    intro hne
    have hdiff_ne : (2 : ZMod p) ^ syrVecSum v - (a : ZMod p) ^ K ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨((2 : ZMod p) ^ syrVecSum v - (a : ZMod p) ^ K)⁻¹ * (syrCycleNum a v : ZMod p), ?_, ?_⟩
    · exact (hiff _).mpr (by rw [← mul_assoc, mul_inv_cancel₀ hdiff_ne, one_mul])
    · intro y hy
      rw [hiff] at hy
      calc y = ((2 : ZMod p) ^ syrVecSum v - (a : ZMod p) ^ K)⁻¹ *
              (((2 : ZMod p) ^ syrVecSum v - (a : ZMod p) ^ K) * y) := by
            rw [← mul_assoc, inv_mul_cancel₀ hdiff_ne, one_mul]
        _ = ((2 : ZMod p) ^ syrVecSum v - (a : ZMod p) ^ K)⁻¹ * (syrCycleNum a v : ZMod p) := by rw [hy]
  have hsum : (∑ x : ZMod p, if syrAffineZ p a v x = x then (1 : ℂ) else 0) =
      if (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K then
        if p ∣ syrCycleNum a v then (p : ℂ) else 0
      else 1 := by
    simp_rw [hiff]
    by_cases hres : (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K
    · simp only [hres, sub_self, zero_mul, ↓reduceIte]
      by_cases hdvd : p ∣ syrCycleNum a v
      · have hc0 : (syrCycleNum a v : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
        simp [hdvd, hc0]
      · have hc_ne : (syrCycleNum a v : ZMod p) ≠ 0 := fun h => hdvd ((ZMod.natCast_eq_zero_iff _ p).mp h)
        simp [hdvd, hc_ne.symm]
    · simp only [hres, ↓reduceIte]
      have hdiff_ne : (2 : ZMod p) ^ syrVecSum v - (a : ZMod p) ^ K ≠ 0 := sub_ne_zero.mpr hres
      let x0 := ((2 : ZMod p) ^ syrVecSum v - (a : ZMod p) ^ K)⁻¹ * (syrCycleNum a v : ZMod p)
      have hx0_eq : ∀ x : ZMod p,
          (((2 : ZMod p) ^ syrVecSum v - (a : ZMod p) ^ K) * x = (syrCycleNum a v : ZMod p)) ↔ x = x0 := by
        intro x; constructor
        · intro hx
          calc x = ((2 : ZMod p) ^ syrVecSum v - (a : ZMod p) ^ K)⁻¹ *
                  (((2 : ZMod p) ^ syrVecSum v - (a : ZMod p) ^ K) * x) := by
                rw [← mul_assoc, inv_mul_cancel₀ hdiff_ne, one_mul]
            _ = x0 := by rw [hx]
        · intro hx; subst hx; simp [x0, ← mul_assoc, mul_inv_cancel₀ hdiff_ne]
      simp [hx0_eq, Finset.sum_ite_eq', Finset.mem_univ]
  exact ⟨hiff, huniq, hsum⟩

private theorem syrModMatC_pow_apply {p a L : ℕ} [NeZero p] :
    ∀ (K : ℕ) (x y : ZMod p),
      (syrModMatC p a L ^ K) x y =
        ∑ v : Fin K → Fin L,
          if syrAffineZ p a v x = y then ∏ i : Fin K, syrGeomWt L ((v i).val + 1) else 0 := by
  intro K
  induction K with
  | zero =>
      intro x y
      rw [Fintype.sum_unique]
      simp [pow_zero, Matrix.one_apply, syrAffineZ]
  | succ K ih =>
      intro x y
      rw [pow_succ, Matrix.mul_apply]
      have hlhs :
          ∑ z : ZMod p, (syrModMatC p a L ^ K) x z * syrModMatC p a L z y =
            ∑ z : ZMod p,
              (∑ v' : Fin K → Fin L,
                if syrAffineZ p a v' x = z then ∏ i : Fin K, syrGeomWt L ((v' i).val + 1) else 0) *
              (∑ r ∈ Finset.Icc 1 L,
                if ((a : ZMod p) * z + 1) * (2 : ZMod p)⁻¹ ^ r = y then syrGeomWt L r else 0) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [ih x z]; rfl
      rw [hlhs]
      have hsplit_sum :
          ∑ z : ZMod p,
              (∑ v' : Fin K → Fin L,
                if syrAffineZ p a v' x = z then ∏ i : Fin K, syrGeomWt L ((v' i).val + 1) else 0) *
              (∑ r ∈ Finset.Icc 1 L,
                if ((a : ZMod p) * z + 1) * (2 : ZMod p)⁻¹ ^ r = y then syrGeomWt L r else 0) =
            ∑ v' : Fin K → Fin L, ∑ r ∈ Finset.Icc 1 L,
              if ((a : ZMod p) * syrAffineZ p a v' x + 1) * (2 : ZMod p)⁻¹ ^ r = y then
                (∏ i : Fin K, syrGeomWt L ((v' i).val + 1)) * syrGeomWt L r
              else 0 := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hterm : ∀ z : ZMod p,
            (if syrAffineZ p a v' x = z then ∏ i : Fin K, syrGeomWt L ((v' i).val + 1) else 0) *
            (if ((a : ZMod p) * z + 1) * (2 : ZMod p)⁻¹ ^ r = y then syrGeomWt L r else 0) =
            if z = syrAffineZ p a v' x then
              if ((a : ZMod p) * syrAffineZ p a v' x + 1) * (2 : ZMod p)⁻¹ ^ r = y then
                (∏ i : Fin K, syrGeomWt L ((v' i).val + 1)) * syrGeomWt L r
              else 0
            else 0 := by
          intro z
          by_cases hz : z = syrAffineZ p a v' x
          · subst hz; split_ifs <;> simp
          · simp [hz, Ne.symm hz]
        simp_rw [hterm]
        simp [Finset.sum_ite_eq', Finset.mem_univ]
      rw [hsplit_sum]
      have hrhs_equiv :
          ∑ v : Fin (K + 1) → Fin L,
            (if syrAffineZ p a v x = y then ∏ i : Fin (K + 1), syrGeomWt L ((v i).val + 1) else 0) =
            ∑ p' : (Fin K → Fin L) × Fin L,
              if ((a : ZMod p) * syrAffineZ p a p'.1 x + 1) * (2 : ZMod p)⁻¹ ^ (p'.2.val + 1) = y then
                (∏ i : Fin K, syrGeomWt L ((p'.1 i).val + 1)) * syrGeomWt L (p'.2.val + 1)
              else 0 := by
        refine Fintype.sum_equiv (vecSplitEquiv6 K (Fin L)) _ _ fun v => ?_
        dsimp only [vecSplitEquiv6, syrAffineZ]
        rw [Fin.prod_univ_castSucc]; rfl
      rw [hrhs_equiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v' _ => ?_
      symm
      refine Finset.sum_bij (fun (e : Fin L) _ => e.val + 1) ?_ ?_ ?_ ?_
      · intro e _
        have he := e.isLt
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro e₁ _ e₂ _ h
        ext; omega
      · intro r hr
        have hr' := Finset.mem_Icc.mp hr
        refine ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp [Nat.sub_add_cancel hr'.1]
      · intro e _
        rfl

private theorem syrCenteredC_pow_eq {p a L : ℕ} [NeZero p] (hL : 0 < L)
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p) :
    ∀ {K : ℕ}, 1 ≤ K →
      syrCenteredC p a L ^ K = syrModMatC p a L ^ K - (1 / (p : ℂ)) • Matrix.of (fun _ _ => 1) := by
  let J : Matrix (ZMod p) (ZMod p) ℂ := (1 / (p : ℂ)) • Matrix.of (fun _ _ => 1)
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hds := syrModMatC_doublyStochastic (p := p) (a := a) hL ha h2
  have hPJ : syrModMatC p a L * J = J := by
    ext x y
    simp only [Matrix.mul_apply, J, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    rw [← Finset.sum_mul, hds.1 x, one_mul]
  have hJP : J * syrModMatC p a L = J := by
    ext x y
    simp only [Matrix.mul_apply, J, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [← Finset.mul_sum, hds.2 y, mul_one]
  have hJJ : J * J = J := by
    ext x y
    simp only [Matrix.mul_apply, J, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hp_ne]
  have hPkJ : ∀ m : ℕ, 1 ≤ m → syrModMatC p a L ^ m * J = J := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ihm =>
        cases m with
        | zero => simpa using hPJ
        | succ m' => rw [pow_succ, Matrix.mul_assoc, hPJ, ihm (by omega)]
  intro K hK
  induction K with
  | zero => omega
  | succ K ih =>
      cases K with
      | zero => rw [pow_one, pow_one]; rfl
      | succ K' =>
          have ih' := ih (by omega)
          rw [pow_succ, ih', pow_succ]
          calc (syrModMatC p a L ^ (K' + 1) - J) * syrCenteredC p a L
              = syrModMatC p a L ^ (K' + 1) * (syrModMatC p a L - J) - J * (syrModMatC p a L - J) := by
                  rw [Matrix.sub_mul]; rfl
            _ = syrModMatC p a L ^ (K' + 1) * syrModMatC p a L - syrModMatC p a L ^ (K' + 1) * J -
                  (J * syrModMatC p a L - J * J) := by rw [Matrix.mul_sub, Matrix.mul_sub]
            _ = syrModMatC p a L ^ (K' + 1) * syrModMatC p a L - J := by
                rw [hPkJ (K' + 1) (by omega), hJP, hJJ, sub_self, sub_zero]

private theorem syrCenteredC_trace_eq_modMat_sub_one {p a L K : ℕ} [NeZero p] (hL : 0 < L)
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p) (hK : 1 ≤ K) :
    Matrix.trace (syrCenteredC p a L ^ K) = Matrix.trace (syrModMatC p a L ^ K) - 1 := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [syrCenteredC_pow_eq hL ha h2 hK]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [mul_one_div_cancel hp_ne]

private theorem syrGeomWt_factor {L r : ℕ} (hL : 0 < L) (_hr1 : 1 ≤ r) (hrL : r ≤ L) :
    syrGeomWt L r = (1 - (2 : ℂ)⁻¹ ^ L)⁻¹ * (2 : ℂ)⁻¹ ^ r := by
  unfold syrGeomWt
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2L_ne : (2 : ℂ) ^ L ≠ 0 := pow_ne_zero L h2_ne
  have h2r_ne : (2 : ℂ) ^ r ≠ 0 := pow_ne_zero r h2_ne
  have hsub_ne : ((2 ^ L - 1 : ℕ) : ℂ) ≠ 0 := by
    have h1 : 1 < 2 ^ L := Nat.one_lt_pow hL.ne' (by norm_num)
    exact_mod_cast (by omega : 2 ^ L - 1 ≠ 0)
  have hden : 1 - (2 : ℂ)⁻¹ ^ L = ((2 ^ L - 1 : ℕ) : ℂ) / (2 : ℂ) ^ L := by
    have hle : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    rw [Nat.cast_sub hle, inv_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    field_simp [h2L_ne]
  have hden_ne : 1 - (2 : ℂ)⁻¹ ^ L ≠ 0 := by rw [hden]; exact div_ne_zero hsub_ne h2L_ne
  rw [eq_inv_mul_iff_mul_eq₀ hden_ne, hden]
  have hsplit : (2 : ℂ) ^ (L - r) * (2 : ℂ) ^ r = (2 : ℂ) ^ L := by
    rw [← pow_add, Nat.sub_add_cancel hrL]
  have hr_cast : ((2 ^ (L - r) : ℕ) : ℂ) = (2 : ℂ) ^ (L - r) := by push_cast; rfl
  rw [hr_cast, inv_pow]
  field_simp [hsub_ne, h2L_ne, h2r_ne]
  exact hsplit

private theorem syrGeomWt_prod_eq {K L : ℕ} (hL : 0 < L) (v : Fin K → Fin L) :
    ∏ i : Fin K, syrGeomWt L ((v i).val + 1) =
      (1 - (2 : ℂ)⁻¹ ^ L)⁻¹ ^ K * (2 : ℂ)⁻¹ ^ syrVecSum v := by
  have hf : ∀ i : Fin K, syrGeomWt L ((v i).val + 1) =
      (1 - (2 : ℂ)⁻¹ ^ L)⁻¹ * (2 : ℂ)⁻¹ ^ ((v i).val + 1) := fun i =>
    syrGeomWt_factor hL (by omega) (by omega)
  simp_rw [hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  unfold syrVecSum
  rw [← Finset.prod_pow_eq_pow_sum]

private theorem sum_syrGeomWt_prod_eq_one {K L : ℕ} (hL : 0 < L) :
    ∑ v : Fin K → Fin L, ∏ i : Fin K, syrGeomWt L ((v i).val + 1) = 1 := by
  have hprod : ∑ v : Fin K → Fin L, ∏ i : Fin K, syrGeomWt L ((v i).val + 1) =
      ∏ _i : Fin K, ∑ e : Fin L, syrGeomWt L (e.val + 1) :=
    (Fintype.prod_sum fun _i (e : Fin L) => syrGeomWt L (e.val + 1)).symm
  have hinner : ∑ e : Fin L, syrGeomWt L (e.val + 1) = 1 := by
    rw [← sum_syrGeomWt hL]
    refine Finset.sum_bij (fun (e : Fin L) _ => e.val + 1) ?_ ?_ ?_ ?_
    · intro e _; have := e.isLt; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro e₁ _ e₂ _ h; ext; omega
    · intro r hr
      have hr' := Finset.mem_Icc.mp hr
      refine ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      simp [Nat.sub_add_cancel hr'.1]
    · intro _ _; rfl
  rw [hprod, hinner, Finset.prod_const_one]

/-- **Universal Collatz Cycle-Resonance Trace Law (`∀ p` prime, `∀ K ≥ 1`, `[HM1]`)**:
For every prime `p`, every coprime `a`, every `L ≥ 1`, and every `K ≥ 1`:
1. `Tr(C_p^K) = (1 - 2^{-L})^{-K} * ∑_{v : Fin K → Fin L} [2^{|v|} ≡ a^K (mod p)] * (p * 1_{p | c(v)} - 1) * 2^{-|v|}`;
2. Exact rational formula over `ℚ` casting to `Tr(C_p^K) : ℂ`. -/
theorem universal_cycle_resonance_trace_law {p a L K : ℕ} [Fact p.Prime] (hL : 0 < L)
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p) (hK : 1 ≤ K) :
    (Matrix.trace (syrCenteredC p a L ^ K) =
      (1 - (2 : ℂ)⁻¹ ^ L)⁻¹ ^ K *
        ∑ v : Fin K → Fin L,
          if (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K then
            (if p ∣ syrCycleNum a v then (p : ℂ) - 1 else -1) * (2 : ℂ)⁻¹ ^ syrVecSum v
          else 0) ∧
    (Matrix.trace (syrCenteredC p a L ^ K) =
      ((((1 - (2 : ℚ)⁻¹ ^ L)⁻¹ ^ K *
        ∑ v : Fin K → Fin L,
          if (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K then
            (if p ∣ syrCycleNum a v then (p : ℚ) - 1 else -1) * (2 : ℚ)⁻¹ ^ syrVecSum v
          else 0 : ℚ) : ℂ))) := by
  have hmain : Matrix.trace (syrCenteredC p a L ^ K) =
      (1 - (2 : ℂ)⁻¹ ^ L)⁻¹ ^ K *
        ∑ v : Fin K → Fin L,
          if (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K then
            (if p ∣ syrCycleNum a v then (p : ℂ) - 1 else -1) * (2 : ℂ)⁻¹ ^ syrVecSum v
          else 0 := by
    rw [syrCenteredC_trace_eq_modMat_sub_one hL ha h2 hK]
    have htr_mod : Matrix.trace (syrModMatC p a L ^ K) =
        ∑ v : Fin K → Fin L,
          (∏ i : Fin K, syrGeomWt L ((v i).val + 1)) *
            ∑ x : ZMod p, if syrAffineZ p a v x = x then (1 : ℂ) else 0 := by
      unfold Matrix.trace
      simp only [Matrix.diag_apply, syrModMatC_pow_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    have hsum1 : (1 : ℂ) = ∑ v : Fin K → Fin L, ∏ i : Fin K, syrGeomWt L ((v i).val + 1) :=
      (sum_syrGeomWt_prod_eq_one hL).symm
    rw [htr_mod]
    conv_lhs => rhs; rw [hsum1]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hdic := (syrAffineZ_fixpt_dichotomy (p := p) (a := a) h2 v).2.2
    rw [← mul_sub_one, hdic, syrGeomWt_prod_eq hL v]
    by_cases hres : (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K
    · simp only [hres, ↓reduceIte]
      by_cases hdvd : p ∣ syrCycleNum a v <;> simp only [hdvd, ↓reduceIte] <;> ring
    · simp only [hres, ↓reduceIte, sub_self, mul_zero]
  refine ⟨hmain, hmain.trans ?_⟩
  push_cast
  simp only [apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_inv,
    Rat.cast_natCast, Rat.cast_neg, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat]

/-- Computable list of positive compositions of `s` into `K` parts `[e₀, ..., e_{K-1}]` (`e_i ≥ 1`). -/
def compsPos : ℕ → ℕ → List (List ℕ)
  | 0, s => if s == 0 then [[]] else []
  | K + 1, s =>
      (List.range s).flatMap fun r =>
        let e := r + 1
        (compsPos K (s - e)).map fun rest => rest ++ [e]

/-- Computable natural cycle numerator `c(v)` on a list `[e₀, ..., e_{K-1}]`. -/
def syrCycleNumList (a : ℕ) (l : List ℕ) : ℕ :=
  (l.foldl (fun st e => (a * st.1 + st.2, st.2 * 2 ^ e)) (0, 1)).1

/-- Exact modular cycle-numerator hit count `N_0(p, a, K, s)` at level `s` (`|v| = s`, `p ∣ c(v)`). -/
def levelN0Count (p a K s : ℕ) : ℕ :=
  (compsPos K s).countP (fun l => decide (p ∣ syrCycleNumList a l))

private theorem mem_compsPos_iff :
    ∀ (K s : ℕ) (l : List ℕ), l ∈ compsPos K s ↔ l.length = K ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum = s := by
  intro K
  induction K with
  | zero =>
      intro s l
      cases s with
      | zero =>
          simp only [compsPos, beq_self_eq_true, ↓reduceIte, List.mem_singleton, List.length_eq_zero_iff]
          constructor
          · rintro rfl; simp
          · rintro ⟨rfl, _⟩; rfl
      | succ s =>
          simp [compsPos]
          rintro rfl; simp
  | succ K ih =>
      intro s l
      simp only [compsPos, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨r, hr, rest, hrest, rfl⟩
        obtain ⟨hlen, hge, hsum⟩ := (ih (s - (r + 1)) rest).mp hrest
        refine ⟨by simp [hlen], ?_, ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hge x hx
          · omega
        · simp [hsum]; omega
      · rintro ⟨hlen, hge, hsum⟩
        have hne : l ≠ [] := fun h => by simp [h] at hlen
        have hl_eq : l = l.dropLast ++ [l.getLast hne] := (List.dropLast_append_getLast hne).symm
        let rest := l.dropLast
        let e := l.getLast hne
        have he1 : 1 ≤ e := hge e (List.getLast_mem hne)
        have hrest_len : rest.length = K := by simp [rest, hlen]
        have hrest_ge : ∀ x ∈ rest, 1 ≤ x := fun x hx => hge x (List.mem_of_mem_dropLast hx)
        have hsum_split : rest.sum + e = s := by
          have := congrArg List.sum hl_eq
          simpa [rest, e, hsum] using this.symm
        refine ⟨e - 1, by omega, rest, ?_, ?_⟩
        · rw [ih (s - (e - 1 + 1)) rest]
          exact ⟨hrest_len, hrest_ge, by omega⟩
        · simp [rest, e, show e - 1 + 1 = e by omega, hl_eq.symm]

private theorem list_range_map_sum (f : ℕ → ℕ) :
    ∀ n : ℕ, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]

private theorem nodup_compsPos : ∀ (K s : ℕ), (compsPos K s).Nodup := by
  intro K
  induction K with
  | zero =>
      intro s; cases s <;> simp [compsPos]
  | succ K ih =>
      intro s
      simp only [compsPos, List.nodup_flatMap]
      refine ⟨fun r _ => (ih (s - (r + 1))).map (fun a b hab => by simpa using hab), ?_⟩
      refine List.nodup_range.pairwise_of_forall_ne fun r₁ _ r₂ _ hne => ?_
      intro l hl₁ hl₂
      simp only [List.mem_map] at hl₁ hl₂
      rcases hl₁ with ⟨rest₁, _, rfl⟩
      rcases hl₂ with ⟨rest₂, _, heq⟩
      have hlast := congrArg List.getLast? heq
      simp at hlast
      omega

private theorem length_compsPos :
    ∀ (K s : ℕ), 1 ≤ K → K ≤ s → (compsPos K s).length = Nat.choose (s - 1) (K - 1) := by
  intro K
  induction K with
  | zero => intro s h1; omega
  | succ K ih =>
      intro s _ hKs
      cases K with
      | zero =>
          simp only [compsPos, Nat.sub_self, Nat.choose_zero_right]
          have hfilter : ∀ r ∈ List.range s,
              ((if s - (r + 1) == 0 then [[]] else []).map fun rest => rest ++ [r + 1]).length =
                if r = s - 1 then 1 else 0 := by
            intro r hr
            have hr' := List.mem_range.mp hr
            by_cases hrs : r = s - 1
            · subst hrs; simp [show s - (s - 1 + 1) = 0 by omega]
            · simp [hrs, show s - (r + 1) ≠ 0 by omega]
          rw [List.length_flatMap]
          have h1 : ((List.range s).map fun r =>
              ((if s - (r + 1) == 0 then [[]] else []).map fun rest => rest ++ [r + 1]).length) =
              (List.range s).map fun r => if r = s - 1 then 1 else 0 :=
            List.map_congr_left hfilter
          rw [h1, list_range_map_sum, Finset.sum_ite_eq']
          simp [Finset.mem_range.mpr (by omega : s - 1 < s)]
      | succ K' =>
          conv_lhs => unfold compsPos
          rw [List.length_flatMap]
          have hmap_len : (List.range s).map (fun r =>
              ((compsPos (K' + 1) (s - (r + 1))).map fun rest => rest ++ [r + 1]).length) =
              (List.range s).map (fun r => (compsPos (K' + 1) (s - (r + 1))).length) := by
            refine List.map_congr_left fun r _ => List.length_map _
          rw [hmap_len]
          have hzero : ∀ r ∈ Finset.Ico (s - (K' + 1)) s, (compsPos (K' + 1) (s - (r + 1))).length = 0 := by
            intro r hr
            have hr' := Finset.mem_Ico.mp hr
            rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
            intro l hl
            obtain ⟨hlen, hge, hsum⟩ := (mem_compsPos_iff (K' + 1) (s - (r + 1)) l).mp hl
            have hsum_ge : K' + 1 ≤ l.sum := by
              have : ∀ m : ℕ, ∀ xs : List ℕ, xs.length = m → (∀ x ∈ xs, 1 ≤ x) → m ≤ xs.sum := by
                intro m xs hln hgx
                induction xs generalizing m with
                | nil => simp at hln; omega
                | cons a as ihas =>
                    cases m with
                    | zero => simp at hln
                    | succ m' =>
                        have h1 := hgx a List.mem_cons_self
                        have h2 := ihas m' (by simp at hln; exact hln) fun x hx => hgx x (List.mem_cons_of_mem _ hx)
                        simp; omega
              exact this (K' + 1) l hlen hge
            omega
          have hsum_nat :
              ((List.range s).map (fun r => (compsPos (K' + 1) (s - (r + 1))).length)).sum =
                ∑ r ∈ Finset.range (s - (K' + 1)), Nat.choose (s - r - 2) K' := by
            rw [list_range_map_sum]
            have hsub : Finset.range s = Finset.range (s - (K' + 1)) ∪ Finset.Ico (s - (K' + 1)) s := by
              ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
            have hdisj : Disjoint (Finset.range (s - (K' + 1))) (Finset.Ico (s - (K' + 1)) s) := by
              rw [Finset.disjoint_left]; intro r h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
            rw [hsub, Finset.sum_union hdisj, Finset.sum_eq_zero hzero, add_zero]
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [Finset.mem_range] at hr
            rw [ih (s - (r + 1)) (by omega) (by omega)]
            simp [show s - (r + 1) - 1 = s - r - 2 by omega]
          rw [hsum_nat]
          have hbij : ∑ r ∈ Finset.range (s - (K' + 1)), Nat.choose (s - r - 2) K' =
              ∑ i ∈ Finset.range (s - K' - 2 + 1), Nat.choose (i + K') K' := by
            refine Finset.sum_bij (fun r _ => s - r - 2 - K') ?_ ?_ ?_ ?_
            · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
            · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_range] at hr₁ hr₂; omega
            · intro i hi; rw [Finset.mem_range] at hi
              refine ⟨s - 2 - K' - i, Finset.mem_range.mpr (by omega), by omega⟩
            · intro r hr; rw [Finset.mem_range] at hr; rw [show s - r - 2 - K' + K' = s - r - 2 by omega]
          rw [hbij, Nat.sum_range_add_choose]
          simp [show s - K' - 2 + K' + 1 = s - 1 by omega]

private theorem syrCycleNumList_ofFn (a : ℕ) :
    ∀ (K L : ℕ) (v : Fin K → Fin L),
      syrCycleNumList a (List.ofFn fun i => (v i).val + 1) = syrCycleNum a v ∧
      (List.ofFn fun i => (v i).val + 1).sum = syrVecSum v := by
  intro K
  induction K with
  | zero =>
      intro L v
      simp [syrCycleNumList, syrCycleNum, syrVecSum]
  | succ K ih =>
      intro L v
      let v' : Fin K → Fin L := fun i => v i.castSucc
      let e : ℕ := (v (Fin.last K)).val + 1
      have hof : (List.ofFn fun i : Fin (K + 1) => (v i).val + 1) =
          (List.ofFn fun i : Fin K => (v' i).val + 1) ++ [e] := by
        rw [List.ofFn_succ' fun i : Fin (K + 1) => (v i).val + 1, List.concat_eq_append]
      have hih := ih L v'
      have hsum_eq : (List.ofFn fun i : Fin (K + 1) => (v i).val + 1).sum = syrVecSum v := by
        rw [hof, List.sum_append, List.sum_singleton, hih.2, syrVecSum_succ]
      have hfold : (List.ofFn fun i : Fin (K + 1) => (v i).val + 1).foldl
            (fun st x => (a * st.1 + st.2, st.2 * 2 ^ x)) (0, 1) =
          (syrCycleNum a v, 2 ^ syrVecSum v) := by
        have hfold_pair : ∀ (l : List ℕ),
            l.foldl (fun st x => (a * st.1 + st.2, st.2 * 2 ^ x)) (0, 1) =
              ((l.foldl (fun st x => (a * st.1 + st.2, st.2 * 2 ^ x)) (0, 1)).1, 2 ^ l.sum) := by
          intro l
          induction l using List.reverseRecOn with
          | nil => simp
          | append_singleton xs x ihxs =>
              rw [List.foldl_append, ihxs, List.sum_append, List.sum_singleton, pow_add]
              rfl
        have hp_prev := hfold_pair (List.ofFn fun i : Fin K => (v' i).val + 1)
        rw [hih.2] at hp_prev
        rw [hof, List.foldl_append, hp_prev]
        simp only [List.foldl_cons, List.foldl_nil, syrCycleNum, syrVecSum_succ, pow_add]
        congr 1; exact congrArg (fun z => a * z + 2 ^ syrVecSum v') hih.1
      refine ⟨?_, hsum_eq⟩
      unfold syrCycleNumList
      rw [hfold]

private theorem list_sum_ge_len_of_ge_one :
    ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
  intro l hge
  induction l with
  | nil => simp
  | cons a as ih =>
      have h1 := hge a List.mem_cons_self
      have h2 := ih fun x hx => hge x (List.mem_cons_of_mem _ hx)
      simp; omega

private theorem syrVecSum_elem_le {K L : ℕ} (v : Fin K → Fin L) (j : Fin K) :
    (v j).val + 1 + (K - 1) ≤ syrVecSum v := by
  unfold syrVecSum
  have hmem : j ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ j
  rw [← Finset.add_sum_erase Finset.univ (fun i : Fin K => (v i).val + 1) hmem]
  have hrest : K - 1 ≤ ∑ i ∈ (Finset.univ : Finset (Fin K)).erase j, ((v i).val + 1) := by
    calc K - 1 = ((Finset.univ : Finset (Fin K)).erase j).card := by
            simp [Finset.card_erase_of_mem hmem, Fintype.card_fin]
      _ = ∑ _i ∈ (Finset.univ : Finset (Fin K)).erase j, 1 := by simp
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin K)).erase j, ((v i).val + 1) :=
            Finset.sum_le_sum fun i _ => by omega
  omega

/-- **Exact Level-`s` Modular Cycle-Numerator Sign-Flip Law (`[HM1]`)**:
For all `1 ≤ K`, `K ≤ s`, and `s - K + 1 ≤ L`:
1. The exact level-`s` sum over `{v : Fin K → Fin L | syrVecSum v = s}` equals
   `((p : ℚ) * levelN0Count p a K s - Nat.choose (s - 1) (K - 1)) * 2⁻¹ ^ s`;
2. Positivity (`> 0`), negativity (`< 0`), and vanishing (`= 0`) are equivalent to
   `Nat.choose (s - 1) (K - 1) < p * levelN0Count p a K s`, `<`, and `=` respectively. -/
theorem level_s_sum_exact {p a K L s : ℕ} (hK : 1 ≤ K) (hKs : K ≤ s) (hsL : s - K + 1 ≤ L) :
    (∑ v : Fin K → Fin L,
      if syrVecSum v = s then
        (if p ∣ syrCycleNum a v then (p : ℚ) - 1 else -1) * (2 : ℚ)⁻¹ ^ s
      else 0) =
      ((p : ℚ) * (levelN0Count p a K s : ℚ) - (Nat.choose (s - 1) (K - 1) : ℚ)) * (2 : ℚ)⁻¹ ^ s := by
  let f : (Fin K → Fin L) → List ℕ := fun v => List.ofFn fun i => (v i).val + 1
  have hf_mem : ∀ v : Fin K → Fin L, syrVecSum v = s → f v ∈ compsPos K s := by
    intro v hv
    rw [mem_compsPos_iff]
    refine ⟨List.length_ofFn, ?_, ?_⟩
    · intro x hx
      rw [List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      omega
    · rw [(syrCycleNumList_ofFn a K L v).2, hv]
  have hf_inj : ∀ v₁ v₂ : Fin K → Fin L, f v₁ = f v₂ → v₁ = v₂ := by
    intro v₁ v₂ heq
    have hfn := List.ofFn_inj.mp heq
    exact funext fun i => Fin.ext (Nat.succ_injective (congrFun hfn i))
  have hf_surj : ∀ l ∈ compsPos K s, ∃ v : Fin K → Fin L, syrVecSum v = s ∧ f v = l := by
    intro l hl
    obtain ⟨hlen, hge, hsum⟩ := (mem_compsPos_iff K s l).mp hl
    have helem_le : ∀ (i : Fin K), l[i.val]'(by omega) ≤ L := by
      intro i
      let x := l[i.val]'(by omega)
      have hx_mem : x ∈ l := List.getElem_mem (by omega)
      have hge1 : ∀ y ∈ l.erase x, 1 ≤ y := fun y hy => hge y (List.mem_of_mem_erase hy)
      have her_len : (l.erase x).length = K - 1 := by
        rw [List.length_erase_of_mem hx_mem, hlen]
      have hsum_er : s = (l.erase x).sum + x := by
        have hperm := List.perm_cons_erase hx_mem
        have hs := hperm.sum_eq
        simp only [List.sum_cons] at hs
        rw [← hsum, hs]
        omega
      have hlen_er := list_sum_ge_len_of_ge_one (l.erase x) hge1
      rw [her_len] at hlen_er
      change x ≤ L
      omega
    let v : Fin K → Fin L := fun i => ⟨l[i.val]'(by omega) - 1, by
      have hi := helem_le i; omega⟩
    have hfv : f v = l := by
      refine List.ext_getElem (by simp [f, hlen]) fun n hn1 hn2 => ?_
      have hge_n : 1 ≤ l[n]'hn2 := hge (l[n]'hn2) (List.getElem_mem hn2)
      simp only [f, List.getElem_ofFn, v]
      omega
    have hsum_v : syrVecSum v = s := by
      rw [← (syrCycleNumList_ofFn a K L v).2]
      change (f v).sum = s
      rw [hfv, hsum]
    exact ⟨v, hsum_v, hfv⟩
  let S : Finset (Fin K → Fin L) := Finset.univ.filter (fun v => syrVecSum v = s)
  let S0 : Finset (Fin K → Fin L) := S.filter (fun v => p ∣ syrCycleNum a v)
  have hS_card : S.card = Nat.choose (s - 1) (K - 1) := by
    have hbij_card : S.card = (compsPos K s).toFinset.card := by
      refine Finset.card_nbij' f (fun l => if hl : l ∈ compsPos K s then Classical.choose (hf_surj l hl) else fun _ => ⟨0, by omega⟩)
        ?_ ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_coe, List.mem_toFinset]
        exact hf_mem v (Finset.mem_filter.mp hv).2
      · intro l hl
        rw [Finset.mem_coe, List.mem_toFinset] at hl
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [dite_eq_left hl]
        exact (Classical.choose_spec (hf_surj l hl)).1
      · intro v hv
        have hl : f v ∈ compsPos K s := hf_mem v (Finset.mem_filter.mp hv).2
        simp only [dite_eq_left hl]
        exact hf_inj _ _ (Classical.choose_spec (hf_surj (f v) hl)).2
      · intro l hl
        rw [Finset.mem_coe, List.mem_toFinset] at hl
        simp only [dite_eq_left hl]
        exact (Classical.choose_spec (hf_surj l hl)).2
    rw [hbij_card, List.toFinset_card_of_nodup (nodup_compsPos K s), length_compsPos K s hK hKs]
  have hS0_card : S0.card = levelN0Count p a K s := by
    have hpred : levelN0Count p a K s = ((compsPos K s).filter (fun l => decide (p ∣ syrCycleNumList a l))).length := by
      unfold levelN0Count; rw [List.countP_eq_length_filter]
    rw [hpred]
    have hnodup_f : ((compsPos K s).filter (fun l => decide (p ∣ syrCycleNumList a l))).Nodup :=
      (nodup_compsPos K s).filter _
    rw [← List.toFinset_card_of_nodup hnodup_f]
    refine Finset.card_nbij' f (fun l => if hl : l ∈ compsPos K s then Classical.choose (hf_surj l hl) else fun _ => ⟨0, by omega⟩)
      ?_ ?_ ?_ ?_
    · intro v hv
      have hv1 := (Finset.mem_filter.mp hv).1
      have hv2 := (Finset.mem_filter.mp hv).2
      have hvs : syrVecSum v = s := (Finset.mem_filter.mp hv1).2
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter]
      refine ⟨hf_mem v hvs, ?_⟩
      rw [decide_eq_true_eq, (syrCycleNumList_ofFn a K L v).1]
      exact hv2
    · intro l hl
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hl
      have hl_mem := hl.1
      have hl_dvd : p ∣ syrCycleNumList a l := decide_eq_true_eq.mp hl.2
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
      simp only [dite_eq_left hl_mem]
      have hspec := Classical.choose_spec (hf_surj l hl_mem)
      refine ⟨⟨Finset.mem_univ _, hspec.1⟩, ?_⟩
      rw [← (syrCycleNumList_ofFn a K L _).1]
      exact (congrArg (fun xs => p ∣ syrCycleNumList a xs) hspec.2).mpr hl_dvd
    · intro v hv
      have hvs : syrVecSum v = s := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have hl := hf_mem v hvs
      simp only [dite_eq_left hl]
      exact hf_inj _ _ (Classical.choose_spec (hf_surj (f v) hl)).2
    · intro l hl
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hl
      simp only [dite_eq_left hl.1]
      exact (Classical.choose_spec (hf_surj l hl.1)).2
  calc (∑ v : Fin K → Fin L,
        if syrVecSum v = s then (if p ∣ syrCycleNum a v then (p : ℚ) - 1 else -1) * (2 : ℚ)⁻¹ ^ s else 0)
      = ∑ v ∈ S, ((if p ∣ syrCycleNum a v then (p : ℚ) else 0) - 1) * (2 : ℚ)⁻¹ ^ s := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> ring
    _ = ((∑ v ∈ S, (if p ∣ syrCycleNum a v then (p : ℚ) else 0)) - (S.card : ℚ)) * (2 : ℚ)⁻¹ ^ s := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ((S0.card : ℚ) * (p : ℚ) - (S.card : ℚ)) * (2 : ℚ)⁻¹ ^ s := by
          congr 2
          rw [← Finset.sum_filter]
          change ∑ _v ∈ S0, (p : ℚ) = (S0.card : ℚ) * (p : ℚ)
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((p : ℚ) * (levelN0Count p a K s : ℚ) - (Nat.choose (s - 1) (K - 1) : ℚ)) * (2 : ℚ)⁻¹ ^ s := by
          rw [hS_card, hS0_card]; ring

/-- Analytic tail-bound lemma for `universal_cycle_resonance_trace_law`:
If `s0` is the unique resonance level `< s1` among compositions `v : Fin K → Fin L` satisfying
`2^{|v|} ≡ a^K (mod p)`, then `Tr(C_p^K)` stays within explicit `ℚ` error of the level-`s0` sum. -/
theorem trace_resonance_tail_bound {p a K L s0 s1 : ℕ} [Fact p.Prime]
    (hL : 0 < L) (hK : 1 ≤ K) (hKs0 : K ≤ s0) (hs0L : s0 - K + 1 ≤ L)
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p)
    (hs0_res : (2 : ZMod p) ^ s0 = (a : ZMod p) ^ K)
    (hgap : ∀ v : Fin K → Fin L, (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K →
      syrVecSum v = s0 ∨ s1 ≤ syrVecSum v)
    {M : ℚ} (hgeom_ub : (1 - (2 : ℚ)⁻¹ ^ L)⁻¹ ^ K ≤ M) :
    let levelQ : ℚ := ((p : ℚ) * (levelN0Count p a K s0 : ℚ) -
      (Nat.choose (s0 - 1) (K - 1) : ℚ)) * (2 : ℚ)⁻¹ ^ s0
    ‖Matrix.trace (syrCenteredC p a L ^ K) - (levelQ : ℂ)‖ ≤
      (((M - 1) * |levelQ| + M * ((L : ℚ) ^ K * (p : ℚ) * (2 : ℚ)⁻¹ ^ s1) : ℚ) : ℝ) := by
  intro levelQ
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hlaw := (universal_cycle_resonance_trace_law (p := p) (a := a) hL ha h2 hK).2
  let g : ℚ := (1 - (2 : ℚ)⁻¹ ^ L)⁻¹ ^ K
  let T : ℚ := ∑ v : Fin K → Fin L,
    if (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K then
      (if p ∣ syrCycleNum a v then (p : ℚ) - 1 else -1) * (2 : ℚ)⁻¹ ^ syrVecSum v
    else 0
  have htr_c : Matrix.trace (syrCenteredC p a L ^ K) = ((g * T : ℚ) : ℂ) := hlaw
  have hnorm_eq : ‖Matrix.trace (syrCenteredC p a L ^ K) - (levelQ : ℂ)‖ =
      ((|g * T - levelQ| : ℚ) : ℝ) := by
    rw [htr_c]
    have hsub_c : ((g * T : ℚ) : ℂ) - (levelQ : ℂ) = (((g * T - levelQ : ℚ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsub_c, Complex.norm_real, Real.norm_eq_abs]
    push_cast; rfl
  rw [hnorm_eq]
  have hpow2L_pos : (0 : ℚ) < (2 : ℚ)⁻¹ ^ L := by positivity
  have hpow2L_lt : (2 : ℚ)⁻¹ ^ L < 1 := pow_lt_one₀ (by positivity) (by norm_num) hL.ne'
  have hinv_ge1 : 1 ≤ (1 - (2 : ℚ)⁻¹ ^ L)⁻¹ := by
    rw [one_le_inv₀ (sub_pos.mpr hpow2L_lt)]
    linarith
  have hg_ge1 : 1 ≤ g := one_le_pow₀ hinv_ge1
  have hg_nonneg : 0 ≤ g := by linarith
  have hT_split : T = levelQ + ∑ v : Fin K → Fin L,
      if syrVecSum v ≠ s0 ∧ (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K then
        (if p ∣ syrCycleNum a v then (p : ℚ) - 1 else -1) * (2 : ℚ)⁻¹ ^ syrVecSum v
      else 0 := by
    have hsplit : ∀ v : Fin K → Fin L,
        (if (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K then
          (if p ∣ syrCycleNum a v then (p : ℚ) - 1 else -1) * (2 : ℚ)⁻¹ ^ syrVecSum v else 0) =
        (if syrVecSum v = s0 then
          (if p ∣ syrCycleNum a v then (p : ℚ) - 1 else -1) * (2 : ℚ)⁻¹ ^ s0 else 0) +
        (if syrVecSum v ≠ s0 ∧ (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K then
          (if p ∣ syrCycleNum a v then (p : ℚ) - 1 else -1) * (2 : ℚ)⁻¹ ^ syrVecSum v else 0) := by
      intro v
      by_cases hvs : syrVecSum v = s0
      · simp [hvs, hs0_res]
      · simp [hvs]
    dsimp only [T]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [level_s_sum_exact hK hKs0 hs0L]
  have htail_le : |T - levelQ| ≤ (L : ℚ) ^ K * (p : ℚ) * (2 : ℚ)⁻¹ ^ s1 := by
    have hsub_eq : T - levelQ = ∑ v : Fin K → Fin L,
        if syrVecSum v ≠ s0 ∧ (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K then
          (if p ∣ syrCycleNum a v then (p : ℚ) - 1 else -1) * (2 : ℚ)⁻¹ ^ syrVecSum v
        else 0 := by linarith [hT_split]
    rw [hsub_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v : Fin K → Fin L,
          |if syrVecSum v ≠ s0 ∧ (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K then
            (if p ∣ syrCycleNum a v then (p : ℚ) - 1 else -1) * (2 : ℚ)⁻¹ ^ syrVecSum v else 0|
        ≤ ∑ _v : Fin K → Fin L, (p : ℚ) * (2 : ℚ)⁻¹ ^ s1 := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hcond : syrVecSum v ≠ s0 ∧ (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K
          · have hc1 : syrVecSum v ≠ s0 := hcond.1
            have hc2 : (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K := hcond.2
            simp only [hc1, hc2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            have hs1_le : s1 ≤ syrVecSum v := (hgap v hc2).resolve_left hc1
            have hc_le : |if p ∣ syrCycleNum a v then (p : ℚ) - 1 else -1| ≤ (p : ℚ) := by
              have hpq : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
              split_ifs
              · rw [abs_of_nonneg (by linarith)]; linarith
              · rw [abs_of_neg (by linarith)]; linarith
            have hpow_le : |(2 : ℚ)⁻¹ ^ syrVecSum v| ≤ (2 : ℚ)⁻¹ ^ s1 := by
              rw [abs_of_nonneg (by positivity)]
              exact pow_le_pow_of_le_one (by positivity) (by norm_num) hs1_le
            rw [abs_mul]
            exact mul_le_mul hc_le hpow_le (by positivity) (by positivity)
          · simp only [hcond, ↓reduceIte, abs_zero]
            positivity
      _ = (L : ℚ) ^ K * (p : ℚ) * (2 : ℚ)⁻¹ ^ s1 := by
          simp [Finset.sum_const, Fintype.card_pi, Fintype.card_fin, mul_assoc]
  have hg_le : g ≤ M := hgeom_ub
  have hrat_le : |g * T - levelQ| ≤ (M - 1) * |levelQ| + M * ((L : ℚ) ^ K * (p : ℚ) * (2 : ℚ)⁻¹ ^ s1) := by
    have htri : |g * T - levelQ| = |(g - 1) * levelQ + g * (T - levelQ)| := by ring_nf
    rw [htri]
    calc |(g - 1) * levelQ + g * (T - levelQ)|
        ≤ |(g - 1) * levelQ| + |g * (T - levelQ)| := abs_add_le _ _
      _ = (g - 1) * |levelQ| + g * |T - levelQ| := by
          congr 1
          · rw [abs_mul, abs_of_nonneg (by linarith)]
          · rw [abs_mul, abs_of_nonneg hg_nonneg]
      _ ≤ (M - 1) * |levelQ| + M * ((L : ℚ) ^ K * (p : ℚ) * (2 : ℚ)⁻¹ ^ s1) := by
          refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) ?_
          exact mul_le_mul hg_le htail_le (abs_nonneg _) (by linarith)
  exact_mod_cast hrat_le

private theorem syrVecSum_bounds {K L : ℕ} (v : Fin K → Fin L) :
    K ≤ syrVecSum v ∧ syrVecSum v ≤ K * L := by
  unfold syrVecSum
  constructor
  · calc K = ∑ _i : Fin K, 1 := by simp
      _ ≤ ∑ i : Fin K, ((v i).val + 1) := Finset.sum_le_sum fun i _ => by omega
  · calc ∑ i : Fin K, ((v i).val + 1) ≤ ∑ _i : Fin K, L :=
          Finset.sum_le_sum fun i _ => by have := (v i).isLt; omega
      _ = K * L := by simp [Finset.sum_const, Fintype.card_fin]

private def checkNoResStep (p targetMod : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, cur =>
      match cur == targetMod with
      | true => false
      | false => checkNoResStep p targetMod k ((2 * cur) % p)

private theorem checkNoResStep_sound (p target : ℕ) :
    ∀ (k base : ℕ),
      checkNoResStep p (target % p) k ((2 ^ base) % p) = true →
      ∀ j : ℕ, j < k → (2 : ZMod p) ^ (base + j) ≠ (target : ZMod p) := by
  intro k
  induction k with
  | zero => intro _ _ _ hj; omega
  | succ k ih =>
      intro base hchk j hj
      dsimp only [checkNoResStep] at hchk
      have hcur_mod : (2 * ((2 ^ base) % p)) % p = (2 ^ (base + 1)) % p := by
        rw [Nat.mul_mod_mod, pow_succ']
      cases heq : ((2 ^ base) % p == target % p) with
      | true => simp [heq] at hchk
      | false =>
          rw [heq] at hchk
          dsimp only at hchk
          rw [hcur_mod] at hchk
          cases j with
          | zero =>
              intro hcon
              have hmod_eq : (2 ^ base) % p = target % p := by
                have hz : ((2 ^ base : ℕ) : ZMod p) = ((target : ℕ) : ZMod p) := by simpa using hcon
                exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp hz
              simp [hmod_eq] at heq
          | succ j' =>
              have ih' := ih (base + 1) hchk j' (by omega)
              rwa [show base + 1 + j' = base + (j' + 1) by omega] at ih'

private theorem resonance_gap_of_checks {p a K L s0 : ℕ}
    (_hres : (2 : ZMod p) ^ s0 = (a : ZMod p) ^ K)
    (_hKs0 : K ≤ s0)
    (hlow : checkNoResStep p ((a ^ K) % p) (s0 - K) ((2 ^ K) % p) = true)
    (hgap : checkNoResStep p ((a ^ K) % p) (L - 1) ((2 ^ (s0 + 1)) % p) = true)
    (v : Fin K → Fin L) (hv : (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K) :
    syrVecSum v = s0 ∨ s0 + L ≤ syrVecSum v := by
  have hb := (syrVecSum_bounds v).1
  by_cases hlt : syrVecSum v < s0
  · exfalso
    have hno := checkNoResStep_sound p (a ^ K) (s0 - K) K hlow (syrVecSum v - K) (by omega)
    rw [show K + (syrVecSum v - K) = syrVecSum v by omega] at hno
    exact hno (by simpa using hv)
  · by_cases heq : syrVecSum v = s0
    · exact Or.inl heq
    · right
      by_contra hlt2
      have hno := checkNoResStep_sound p (a ^ K) (L - 1) (s0 + 1) hgap (syrVecSum v - (s0 + 1)) (by omega)
      rw [show s0 + 1 + (syrVecSum v - (s0 + 1)) = syrVecSum v by omega] at hno
      exact hno (by simpa using hv)

private theorem level_s_sum_exact_sub1 {p a K L s : ℕ} (hp1 : 1 ≤ p) (hK : 1 ≤ K)
    (hKs : K ≤ s) (hsL : s - K + 1 ≤ L) :
    (∑ v : Fin K → Fin L,
      if syrVecSum v = s then
        (if p ∣ syrCycleNum a v then ((p - 1 : ℕ) : ℚ) else -1) * (2 : ℚ)⁻¹ ^ s
      else 0) =
      ((p : ℚ) * (levelN0Count p a K s : ℚ) - (Nat.choose (s - 1) (K - 1) : ℚ)) * (2 : ℚ)⁻¹ ^ s := by
  have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub hp1, Nat.cast_one]
  simp_rw [hcast]
  exact level_s_sum_exact hK hKs hsL

/-- **Exact Level-`s` Modular Sign-Flip Catalog (`[HM1]`)**:
Certifies `levelN0Count` vs `Nat.choose (s - 1) (K - 1)` sign flips across:
`p = 7 (K=2, s=4: +1/4)`, `p = 37 (K=3, s=6: +27/64)`, `p = 97 (K=3, s=9: +69/512)`,
`p = 47 (K=4, s=7: -5/32)`, `p = 431 (K=4, s=9: -7/64)`, and `p = 211 (K=5, s=5: +105/16)`. -/
theorem level_s_sign_flip_and_resonances :
    (levelN0Count 7 3 2 4 = 1 ∧ 7 * levelN0Count 7 3 2 4 > Nat.choose 3 1 ∧
      (∑ v : Fin 2 → Fin 3, if syrVecSum v = 4 then
        (if 7 ∣ syrCycleNum 3 v then (6 : ℚ) else -1) * (2 : ℚ)⁻¹ ^ 4 else 0) = 1 / 4) ∧
    (levelN0Count 37 3 3 6 = 1 ∧ 37 * levelN0Count 37 3 3 6 > Nat.choose 5 2 ∧
      (∑ v : Fin 3 → Fin 36, if syrVecSum v = 6 then
        (if 37 ∣ syrCycleNum 3 v then (36 : ℚ) else -1) * (2 : ℚ)⁻¹ ^ 6 else 0) = 27 / 64) ∧
    (levelN0Count 97 3 3 9 = 1 ∧ 97 * levelN0Count 97 3 3 9 > Nat.choose 8 2 ∧
      (∑ v : Fin 3 → Fin 48, if syrVecSum v = 9 then
        (if 97 ∣ syrCycleNum 3 v then (96 : ℚ) else -1) * (2 : ℚ)⁻¹ ^ 9 else 0) = 69 / 512) ∧
    (levelN0Count 47 3 4 7 = 0 ∧ 47 * levelN0Count 47 3 4 7 < Nat.choose 6 3 ∧
      (∑ v : Fin 4 → Fin 23, if syrVecSum v = 7 then
        (if 47 ∣ syrCycleNum 3 v then (46 : ℚ) else -1) * (2 : ℚ)⁻¹ ^ 7 else 0) = -5 / 32) ∧
    (levelN0Count 431 3 4 9 = 0 ∧ 431 * levelN0Count 431 3 4 9 < Nat.choose 8 3 ∧
      (∑ v : Fin 4 → Fin 43, if syrVecSum v = 9 then
        (if 431 ∣ syrCycleNum 3 v then (430 : ℚ) else -1) * (2 : ℚ)⁻¹ ^ 9 else 0) = -7 / 64) ∧
    (levelN0Count 211 3 5 5 = 1 ∧ 211 * levelN0Count 211 3 5 5 > Nat.choose 4 4 ∧
      (∑ v : Fin 5 → Fin 210, if syrVecSum v = 5 then
        (if 211 ∣ syrCycleNum 3 v then (210 : ℚ) else -1) * (2 : ℚ)⁻¹ ^ 5 else 0) = 105 / 16) := by
  have h7 := level_s_sum_exact_sub1 (p := 7) (a := 3) (K := 2) (L := 3) (s := 4) (by omega) (by omega) (by omega) (by omega)
  have h37 := level_s_sum_exact_sub1 (p := 37) (a := 3) (K := 3) (L := 36) (s := 6) (by omega) (by omega) (by omega) (by omega)
  have h97 := level_s_sum_exact_sub1 (p := 97) (a := 3) (K := 3) (L := 48) (s := 9) (by omega) (by omega) (by omega) (by omega)
  have h47 := level_s_sum_exact_sub1 (p := 47) (a := 3) (K := 4) (L := 23) (s := 7) (by omega) (by omega) (by omega) (by omega)
  have h431 := level_s_sum_exact_sub1 (p := 431) (a := 3) (K := 4) (L := 43) (s := 9) (by omega) (by omega) (by omega) (by omega)
  have h211 := level_s_sum_exact_sub1 (p := 211) (a := 3) (K := 5) (L := 210) (s := 5) (by omega) (by omega) (by omega) (by omega)
  have hn7 : levelN0Count 7 3 2 4 = 1 := by decide
  have hn37 : levelN0Count 37 3 3 6 = 1 := by decide
  have hn97 : levelN0Count 97 3 3 9 = 1 := by decide
  have hn47 : levelN0Count 47 3 4 7 = 0 := by decide
  have hn431 : levelN0Count 431 3 4 9 = 0 := by decide
  have hn211 : levelN0Count 211 3 5 5 = 1 := by decide
  rw [hn7] at h7; rw [hn37] at h37; rw [hn97] at h97
  rw [hn47] at h47; rw [hn431] at h431; rw [hn211] at h211
  rw [show Nat.choose (4 - 1) (2 - 1) = 3 from rfl] at h7
  rw [show Nat.choose (6 - 1) (3 - 1) = 10 from rfl] at h37
  rw [show Nat.choose (9 - 1) (3 - 1) = 28 from rfl] at h97
  rw [show Nat.choose (7 - 1) (4 - 1) = 20 from rfl] at h47
  rw [show Nat.choose (9 - 1) (4 - 1) = 56 from rfl] at h431
  rw [show Nat.choose (5 - 1) (5 - 1) = 1 from rfl] at h211
  have hlt47 : 47 * levelN0Count 47 3 4 7 < Nat.choose 6 3 := by rw [hn47]; decide
  have hlt431 : 431 * levelN0Count 431 3 4 9 < Nat.choose 8 3 := by rw [hn431]; decide
  have hc7 : 7 * levelN0Count 7 3 2 4 > Nat.choose 3 1 := by rw [hn7]; decide
  have hc37 : 37 * levelN0Count 37 3 3 6 > Nat.choose 5 2 := by rw [hn37]; decide
  have hc97 : 97 * levelN0Count 97 3 3 9 > Nat.choose 8 2 := by rw [hn97]; decide
  have hc211 : 211 * levelN0Count 211 3 5 5 > Nat.choose 4 4 := by rw [hn211]; decide
  exact ⟨⟨hn7, hc7, h7.trans (by norm_num)⟩,
    ⟨hn37, hc37, h37.trans (by norm_num)⟩,
    ⟨hn97, hc97, h97.trans (by norm_num)⟩,
    ⟨hn47, hlt47, h47.trans (by norm_num)⟩,
    ⟨hn431, hlt431, h431.trans (by norm_num)⟩,
    ⟨hn211, hc211, h211.trans (by norm_num)⟩⟩

private theorem inv_one_sub_two_inv_pow_le {A L K : ℕ} (hA : 4 ≤ A) (hAL : A ≤ L) :
    (1 - (2 : ℚ)⁻¹ ^ L)⁻¹ ^ K ≤ ((1 - (2 : ℚ)⁻¹ ^ A)⁻¹ : ℚ) ^ K := by
  have h1 : (2 : ℚ)⁻¹ ^ L ≤ (2 : ℚ)⁻¹ ^ A :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hAL
  have hA_lt : (2 : ℚ)⁻¹ ^ A < 1 := pow_lt_one₀ (by positivity) (by norm_num) (by omega)
  have hL_pos : 0 < 1 - (2 : ℚ)⁻¹ ^ L := by linarith
  have hinv_le : (1 - (2 : ℚ)⁻¹ ^ L)⁻¹ ≤ (1 - (2 : ℚ)⁻¹ ^ A)⁻¹ := by
    rw [inv_le_inv₀ hL_pos (sub_pos.mpr hA_lt)]
    linarith
  exact pow_le_pow_left₀ (by positivity) hinv_le K

private theorem trace_res_norm_lt_from_tail {p a K L s0 s1 n0 c0 : ℕ} [NeZero p]
    (hp_prime : Nat.Prime p)
    (hL : 0 < L) (hK : 1 ≤ K) (hKs0 : K ≤ s0) (hs0L : s0 - K + 1 ≤ L)
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p)
    (hs0_res : (2 : ZMod p) ^ s0 = ((a : ℕ) : ZMod p) ^ K)
    (hgap : ∀ v : Fin K → Fin L, (2 : ZMod p) ^ syrVecSum v = ((a : ℕ) : ZMod p) ^ K →
      syrVecSum v = s0 ∨ s1 ≤ syrVecSum v)
    (hn0 : levelN0Count p a K s0 = n0)
    (hc0 : Nat.choose (s0 - 1) (K - 1) = c0)
    {q M eps : ℚ}
    (hq : ((p : ℚ) * (n0 : ℚ) - (c0 : ℚ)) * (2 : ℚ)⁻¹ ^ s0 = q)
    (hgeom : (1 - (2 : ℚ)⁻¹ ^ L)⁻¹ ^ K ≤ M)
    (herr : (M - 1) * |q| + M * ((L : ℚ) ^ K * (p : ℚ) * (2 : ℚ)⁻¹ ^ s1) < eps)
    {epsR : ℝ} (heps : (eps : ℝ) ≤ epsR) :
    ‖Matrix.trace (syrCenteredC p a L ^ K) - (q : ℂ)‖ < epsR := by
  have hbd := @trace_resonance_tail_bound p a K L s0 s1 ⟨hp_prime⟩
    hL hK hKs0 hs0L ha h2 (by simpa using hs0_res) (fun v hv => hgap v (by simpa using hv)) M hgeom
  dsimp only at hbd
  have hbd_clean : ‖Matrix.trace (syrCenteredC p a L ^ K) -
      ((((p : ℚ) * (levelN0Count p a K s0 : ℚ) - (Nat.choose (s0 - 1) (K - 1) : ℚ)) *
        (2 : ℚ)⁻¹ ^ s0 : ℚ) : ℂ)‖ ≤
      (((M - 1) * |((p : ℚ) * (levelN0Count p a K s0 : ℚ) - (Nat.choose (s0 - 1) (K - 1) : ℚ)) *
        (2 : ℚ)⁻¹ ^ s0| + M * ((L : ℚ) ^ K * (p : ℚ) * (2 : ℚ)⁻¹ ^ s1) : ℚ) : ℝ) := by
    convert hbd
  have hlv : ((p : ℚ) * (levelN0Count p a K s0 : ℚ) - (Nat.choose (s0 - 1) (K - 1) : ℚ)) *
      (2 : ℚ)⁻¹ ^ s0 = q := by
    rw [hn0, hc0, hq]
  rw [hlv] at hbd_clean
  have herrR : (((M - 1) * |q| + M * ((L : ℚ) ^ K * (p : ℚ) * (2 : ℚ)⁻¹ ^ s1) : ℚ) : ℝ) < (eps : ℝ) :=
    Rat.cast_lt.mpr herr
  exact lt_of_lt_of_le (lt_of_le_of_lt hbd_clean herrR) heps

private theorem trace_res_lo_norm_from_tail {p a K L s0 s1 n0 c0 : ℕ} [NeZero p]
    (hp_prime : Nat.Prime p)
    (hL : 0 < L) (hK : 1 ≤ K) (hKs0 : K ≤ s0) (hs0L : s0 - K + 1 ≤ L)
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p)
    (hs0_res : (2 : ZMod p) ^ s0 = ((a : ℕ) : ZMod p) ^ K)
    (hgap : ∀ v : Fin K → Fin L, (2 : ZMod p) ^ syrVecSum v = ((a : ℕ) : ZMod p) ^ K →
      syrVecSum v = s0 ∨ s1 ≤ syrVecSum v)
    (hn0 : levelN0Count p a K s0 = n0)
    (hc0 : Nat.choose (s0 - 1) (K - 1) = c0)
    {q M eps : ℚ}
    (hq : ((p : ℚ) * (n0 : ℚ) - (c0 : ℚ)) * (2 : ℚ)⁻¹ ^ s0 = q)
    (hgeom : (1 - (2 : ℚ)⁻¹ ^ L)⁻¹ ^ K ≤ M)
    (herr : (M - 1) * |q| + M * ((L : ℚ) ^ K * (p : ℚ) * (2 : ℚ)⁻¹ ^ s1) < eps)
    {epsR lo : ℝ} (heps : (eps : ℝ) ≤ epsR) (hlo : lo ≤ (q : ℝ) - epsR) :
    lo < (Matrix.trace (syrCenteredC p a L ^ K)).re ∧
      ‖Matrix.trace (syrCenteredC p a L ^ K) - (q : ℂ)‖ < epsR := by
  have hnorm := trace_res_norm_lt_from_tail hp_prime hL hK hKs0 hs0L ha h2 hs0_res hgap hn0 hc0
    hq hgeom herr heps
  have hre : |(Matrix.trace (syrCenteredC p a L ^ K)).re - (q : ℝ)| ≤
      ‖Matrix.trace (syrCenteredC p a L ^ K) - (q : ℂ)‖ := by
    calc |(Matrix.trace (syrCenteredC p a L ^ K)).re - (q : ℝ)|
        = |((Matrix.trace (syrCenteredC p a L ^ K)) - (q : ℂ)).re| := by simp
      _ ≤ ‖Matrix.trace (syrCenteredC p a L ^ K) - (q : ℂ)‖ := Complex.abs_re_le_norm _
  have hlt := abs_sub_lt_iff.mp (lt_of_le_of_lt hre hnorm)
  exact ⟨by linarith only [hlt.2, hlo], hnorm⟩

private theorem trace_res_hi_norm_from_tail {p a K L s0 s1 n0 c0 : ℕ} [NeZero p]
    (hp_prime : Nat.Prime p)
    (hL : 0 < L) (hK : 1 ≤ K) (hKs0 : K ≤ s0) (hs0L : s0 - K + 1 ≤ L)
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p)
    (hs0_res : (2 : ZMod p) ^ s0 = ((a : ℕ) : ZMod p) ^ K)
    (hgap : ∀ v : Fin K → Fin L, (2 : ZMod p) ^ syrVecSum v = ((a : ℕ) : ZMod p) ^ K →
      syrVecSum v = s0 ∨ s1 ≤ syrVecSum v)
    (hn0 : levelN0Count p a K s0 = n0)
    (hc0 : Nat.choose (s0 - 1) (K - 1) = c0)
    {q M eps : ℚ}
    (hq : ((p : ℚ) * (n0 : ℚ) - (c0 : ℚ)) * (2 : ℚ)⁻¹ ^ s0 = q)
    (hgeom : (1 - (2 : ℚ)⁻¹ ^ L)⁻¹ ^ K ≤ M)
    (herr : (M - 1) * |q| + M * ((L : ℚ) ^ K * (p : ℚ) * (2 : ℚ)⁻¹ ^ s1) < eps)
    {epsR hi : ℝ} (heps : (eps : ℝ) ≤ epsR) (hhi : (q : ℝ) + epsR ≤ hi) :
    (Matrix.trace (syrCenteredC p a L ^ K)).re < hi ∧
      ‖Matrix.trace (syrCenteredC p a L ^ K) - (q : ℂ)‖ < epsR := by
  have hnorm := trace_res_norm_lt_from_tail hp_prime hL hK hKs0 hs0L ha h2 hs0_res hgap hn0 hc0
    hq hgeom herr heps
  have hre : |(Matrix.trace (syrCenteredC p a L ^ K)).re - (q : ℝ)| ≤
      ‖Matrix.trace (syrCenteredC p a L ^ K) - (q : ℂ)‖ := by
    calc |(Matrix.trace (syrCenteredC p a L ^ K)).re - (q : ℝ)|
        = |((Matrix.trace (syrCenteredC p a L ^ K)) - (q : ℂ)).re| := by simp
      _ ≤ ‖Matrix.trace (syrCenteredC p a L ^ K) - (q : ℂ)‖ := Complex.abs_re_le_norm _
  have hlt := abs_sub_lt_iff.mp (lt_of_le_of_lt hre hnorm)
  exact ⟨by linarith only [hlt.1, hhi], hnorm⟩

private theorem zmod_pow_eq_pow_of_mod (p s a K : ℕ) [NeZero p]
    (hmod : (2 ^ s) % p = (a ^ K) % p) :
    (2 : ZMod p) ^ s = ((a : ℕ) : ZMod p) ^ K := by
  have h := (ZMod.natCast_eq_natCast_iff' (2 ^ s) (a ^ K) p).mpr hmod
  simpa using h

private theorem trace_res_7_exact :
    Matrix.trace (syrCenteredC 7 3 3 ^ 2) = ((16 / 49 : ℚ) : ℂ) := by
  have hlaw := (@universal_cycle_resonance_trace_law 7 3 3 2 ⟨by norm_num⟩
    (by omega) (by norm_num) (by norm_num) (by omega)).2
  have hres7 : (2 : ZMod 7) ^ 4 = ((3 : ℕ) : ZMod 7) ^ 2 := zmod_pow_eq_pow_of_mod 7 4 3 2 rfl
  have hgap7 : ∀ v : Fin 2 → Fin 3, (2 : ZMod 7) ^ syrVecSum v = ((3 : ℕ) : ZMod 7) ^ 2 → syrVecSum v = 4 := by
    intro v hv
    have hb := (syrVecSum_bounds v).2
    have hres := resonance_gap_of_checks hres7 (by omega) rfl rfl v hv
    omega
  have hsum7 : (∑ v : Fin 2 → Fin 3,
      if (2 : ZMod 7) ^ syrVecSum v = ((3 : ℕ) : ZMod 7) ^ 2 then
        (if 7 ∣ syrCycleNum 3 v then (7 : ℚ) - 1 else -1) * (2 : ℚ)⁻¹ ^ syrVecSum v else 0) = 1 / 4 := by
    rw [← level_s_sign_flip_and_resonances.1.2.2]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hvs : syrVecSum v = 4
    · simp only [hvs, hres7, ↓reduceIte]
      have h6 : (7 : ℚ) - 1 = 6 := by norm_num
      rw [h6]
    · have hne : (2 : ZMod 7) ^ syrVecSum v ≠ ((3 : ℕ) : ZMod 7) ^ 2 := fun h => hvs (hgap7 v h)
      simp only [hvs, hne, ↓reduceIte]
  rw [hlaw]
  have hq : (1 - (2 : ℚ)⁻¹ ^ 3)⁻¹ ^ 2 *
      (∑ v : Fin 2 → Fin 3, if (2 : ZMod 7) ^ syrVecSum v = ((3 : ℕ) : ZMod 7) ^ 2 then
        (if 7 ∣ syrCycleNum 3 v then ((7 : ℕ) : ℚ) - 1 else -1) * (2 : ℚ)⁻¹ ^ syrVecSum v else 0) =
      16 / 49 := by
    have h7c : ((7 : ℕ) : ℚ) = 7 := by norm_num
    simp_rw [h7c, hsum7]; norm_num
  rw [hq]

private theorem trace_res_37_bound :
    0 < (Matrix.trace (syrCenteredC 37 3 36 ^ 3)).re ∧
      ‖Matrix.trace (syrCenteredC 37 3 36 ^ 3) - ((27 / 64 : ℚ) : ℂ)‖ < 1 / 1000 := by
  have h37_res : (2 : ZMod 37) ^ 6 = ((3 : ℕ) : ZMod 37) ^ 3 := zmod_pow_eq_pow_of_mod 37 6 3 3 rfl
  have h37_gap : ∀ v : Fin 3 → Fin 36, (2 : ZMod 37) ^ syrVecSum v = ((3 : ℕ) : ZMod 37) ^ 3 →
      syrVecSum v = 6 ∨ 42 ≤ syrVecSum v :=
    resonance_gap_of_checks h37_res (by omega) rfl rfl
  have h37_m : (1 - (2 : ℚ)⁻¹ ^ 36)⁻¹ ^ 3 ≤ (100001 / 100000 : ℚ) := by
    refine (inv_one_sub_two_inv_pow_le (A := 20) (L := 36) (K := 3) (by omega) (by omega)).trans ?_
    norm_num
  have h37_err : ((100001 / 100000 : ℚ) - 1) * |(27 / 64 : ℚ)| +
      (100001 / 100000 : ℚ) * ((36 : ℚ) ^ 3 * (37 : ℚ) * (2 : ℚ)⁻¹ ^ 42) < (1 / 1000 : ℚ) := by
    have hpow42 : (2 : ℚ)⁻¹ ^ 42 ≤ (2 : ℚ)⁻¹ ^ 35 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have h1 : (100001 / 100000 : ℚ) * ((36 : ℚ) ^ 3 * (37 : ℚ) * (2 : ℚ)⁻¹ ^ 42) ≤
        (100001 / 100000 : ℚ) * ((36 : ℚ) ^ 3 * (37 : ℚ) * (2 : ℚ)⁻¹ ^ 35) := by gcongr
    have h2 : ((100001 / 100000 : ℚ) - 1) * |(27 / 64 : ℚ)| +
        (100001 / 100000 : ℚ) * ((36 : ℚ) ^ 3 * (37 : ℚ) * (2 : ℚ)⁻¹ ^ 35) < (1 / 1000 : ℚ) := by norm_num
    linarith only [h1, h2]
  exact trace_res_lo_norm_from_tail (p := 37) (a := 3) (K := 3) (L := 36) (s0 := 6) (s1 := 42)
    (n0 := 1) (c0 := 10) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    h37_res h37_gap level_s_sign_flip_and_resonances.2.1.1 rfl
    (q := (27 / 64 : ℚ)) (by norm_num) h37_m h37_err (epsR := (1 / 1000 : ℝ)) (lo := (0 : ℝ))
    (by norm_num) (by norm_num)

private theorem trace_res_211_bound :
    (6 : ℝ) < (Matrix.trace (syrCenteredC 211 3 210 ^ 5)).re ∧
      ‖Matrix.trace (syrCenteredC 211 3 210 ^ 5) - ((105 / 16 : ℚ) : ℂ)‖ < (2⁻¹ : ℝ) ^ 100 := by
  have h211_res : (2 : ZMod 211) ^ 5 = ((3 : ℕ) : ZMod 211) ^ 5 := zmod_pow_eq_pow_of_mod 211 5 3 5 rfl
  have h211_gap : ∀ v : Fin 5 → Fin 210, (2 : ZMod 211) ^ syrVecSum v = ((3 : ℕ) : ZMod 211) ^ 5 →
      syrVecSum v = 5 ∨ 215 ≤ syrVecSum v :=
    resonance_gap_of_checks h211_res (by omega) rfl rfl
  have h211_inv110 : (1 - (2 : ℚ)⁻¹ ^ 110)⁻¹ ^ 5 ≤ 1 + (2 : ℚ)⁻¹ ^ 104 := by
    have h2_110 : (2 : ℚ) ^ 110 = ((2 ^ 22 : ℚ)) ^ 5 := by rw [← pow_mul]
    have hgt : (2 : ℚ) ^ 110 ≥ 1000 := by rw [h2_110]; norm_num
    have hinv_eq : (1 - (2 : ℚ)⁻¹ ^ 110)⁻¹ = 1 + ((2 : ℚ) ^ 110 - 1)⁻¹ := by
      have hne : (2 : ℚ) ^ 110 ≠ 0 := by positivity
      have hne1 : (2 : ℚ) ^ 110 - 1 ≠ 0 := by linarith only [hgt]
      rw [inv_pow]
      field_simp [hne, hne1]; ring
    have hsm : ((2 : ℚ) ^ 110 - 1)⁻¹ ≤ 2 * (2 : ℚ)⁻¹ ^ 110 := by
      rw [inv_pow, ← one_div, div_le_iff₀ (by positivity)]
      have hne : (2 : ℚ) ^ 110 ≠ 0 := by positivity
      calc (1 : ℚ) = 2 * ((2 : ℚ) ^ 110)⁻¹ * ((2 : ℚ) ^ 110 / 2) := by field_simp [hne]
        _ ≤ 2 * ((2 : ℚ) ^ 110)⁻¹ * ((2 : ℚ) ^ 110 - 1) := by gcongr; linarith only [hgt]
    have htiny : ((2 : ℚ) ^ 110 - 1)⁻¹ ≤ 1 / 100 := by
      have hpow_le : (2 : ℚ)⁻¹ ^ 110 ≤ (2 : ℚ)⁻¹ ^ 10 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      have h10 : (2 : ℚ)⁻¹ ^ 10 ≤ 1 / 1000 := by norm_num
      linarith only [hsm, hpow_le, h10]
    have hpow5 : (1 + ((2 : ℚ) ^ 110 - 1)⁻¹) ^ 5 ≤ 1 + 8 * ((2 : ℚ) ^ 110 - 1)⁻¹ := by
      have hx0 : 0 ≤ ((2 : ℚ) ^ 110 - 1)⁻¹ := by positivity
      nlinarith [sq_nonneg ((2 : ℚ) ^ 110 - 1)⁻¹, mul_nonneg hx0 (sq_nonneg ((2 : ℚ) ^ 110 - 1)⁻¹)]
    have h64 : 16 * (2 : ℚ)⁻¹ ^ 110 = (2 : ℚ)⁻¹ ^ 106 := by
      rw [show (110 : ℕ) = 4 + 106 by omega, pow_add]; norm_num
    have h106 : (2 : ℚ)⁻¹ ^ 106 ≤ (2 : ℚ)⁻¹ ^ 104 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    rw [hinv_eq]
    linarith only [hsm, hpow5, h64, h106]
  have h211_m : (1 - (2 : ℚ)⁻¹ ^ 210)⁻¹ ^ 5 ≤ (1 + (2 : ℚ)⁻¹ ^ 104 : ℚ) :=
    (inv_one_sub_two_inv_pow_le (A := 110) (L := 210) (K := 5) (by omega) (by omega)).trans h211_inv110
  have hrat211 : ((1 + (2 : ℚ)⁻¹ ^ 104 : ℚ) - 1) * |(105 / 16 : ℚ)| +
      (1 + (2 : ℚ)⁻¹ ^ 104 : ℚ) * ((210 : ℚ) ^ 5 * (211 : ℚ) * (2 : ℚ)⁻¹ ^ 215) < (2 : ℚ)⁻¹ ^ 100 := by
    have hterm1 : ((1 + (2 : ℚ)⁻¹ ^ 104 : ℚ) - 1) * |(105 / 16 : ℚ)| ≤ 7 * (2 : ℚ)⁻¹ ^ 104 := by
      have habs : |(105 / 16 : ℚ)| ≤ 7 := by norm_num
      nlinarith [pow_nonneg (by positivity : (0 : ℚ) ≤ (2 : ℚ)⁻¹) 104]
    have h210_bd : (210 : ℚ) ^ 5 * (211 : ℚ) ≤ (2 : ℚ) ^ 50 := by
      rw [show (2 : ℚ) ^ 50 = ((2 ^ 25 : ℚ)) ^ 2 by rw [← pow_mul]]; norm_num
    have hM_le2 : (1 + (2 : ℚ)⁻¹ ^ 104 : ℚ) ≤ 2 := by
      have : (2 : ℚ)⁻¹ ^ 104 ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith only [this]
    have h215_bd : (2 : ℚ) ^ 50 * (2 : ℚ)⁻¹ ^ 215 = (2 : ℚ)⁻¹ ^ 165 := by
      rw [show (215 : ℕ) = 50 + 165 by omega, pow_add]
      have hinv_mul : (2 : ℚ) ^ 50 * ((2 : ℚ)⁻¹ ^ 50 * (2 : ℚ)⁻¹ ^ 165) =
          ((2 : ℚ) * (2 : ℚ)⁻¹) ^ 50 * (2 : ℚ)⁻¹ ^ 165 := by rw [mul_pow]; ring
      rw [hinv_mul]; norm_num
    have hterm2 : (1 + (2 : ℚ)⁻¹ ^ 104 : ℚ) * ((210 : ℚ) ^ 5 * (211 : ℚ) * (2 : ℚ)⁻¹ ^ 215) ≤
        2 * (2 : ℚ)⁻¹ ^ 165 := by
      have hpos_p : 0 ≤ (2 : ℚ)⁻¹ ^ 215 := by positivity
      calc (1 + (2 : ℚ)⁻¹ ^ 104 : ℚ) * ((210 : ℚ) ^ 5 * (211 : ℚ) * (2 : ℚ)⁻¹ ^ 215)
          ≤ 2 * ((2 : ℚ) ^ 50 * (2 : ℚ)⁻¹ ^ 215) := by
              refine mul_le_mul hM_le2 (mul_le_mul_of_nonneg_right h210_bd hpos_p) (by positivity) (by positivity)
        _ = 2 * (2 : ℚ)⁻¹ ^ 165 := by rw [h215_bd]
    have h165_lt : (2 : ℚ)⁻¹ ^ 165 ≤ (2 : ℚ)⁻¹ ^ 104 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have hsum_bd : 7 * (2 : ℚ)⁻¹ ^ 104 + 2 * (2 : ℚ)⁻¹ ^ 104 < (2 : ℚ)⁻¹ ^ 100 := by
      have hsplit : (2 : ℚ)⁻¹ ^ 100 = 16 * (2 : ℚ)⁻¹ ^ 104 := by
        calc (2 : ℚ)⁻¹ ^ 100 = 16 * ((2 : ℚ)⁻¹ ^ 4 * (2 : ℚ)⁻¹ ^ 100) := by norm_num
          _ = 16 * (2 : ℚ)⁻¹ ^ 104 := by rw [← pow_add]
      rw [hsplit]
      have hp : 0 < (2 : ℚ)⁻¹ ^ 104 := by positivity
      linarith only [hp]
    linarith only [hterm1, hterm2, h165_lt, hsum_bd]
  have heps : (((2 : ℚ)⁻¹ ^ 100 : ℚ) : ℝ) ≤ (2⁻¹ : ℝ) ^ 100 := by push_cast; rfl
  have hpow_q : ((2 : ℚ)⁻¹ ^ 100 : ℚ) ≤ (1 / 10 : ℚ) :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : 10 ≤ 100)).trans (by norm_num)
  have h2q : (((2 : ℚ)⁻¹ ^ 100 : ℚ) : ℝ) = (2⁻¹ : ℝ) ^ 100 := by push_cast; rfl
  have hlo211 : (6 : ℝ) ≤ ((105 / 16 : ℚ) : ℝ) - (2⁻¹ : ℝ) ^ 100 := by
    rw [← h2q]
    have hq_le : (6 : ℚ) ≤ (105 / 16 : ℚ) - (2 : ℚ)⁻¹ ^ 100 := by linarith only [hpow_q]
    exact_mod_cast hq_le
  exact trace_res_lo_norm_from_tail (p := 211) (a := 3) (K := 5) (L := 210) (s0 := 5) (s1 := 215)
    (n0 := 1) (c0 := 1) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    h211_res h211_gap level_s_sign_flip_and_resonances.2.2.2.2.2.1 rfl
    (q := (105 / 16 : ℚ)) (by norm_num) h211_m hrat211 heps
    (lo := (6 : ℝ)) hlo211

private theorem trace_res_431_bound :
    (Matrix.trace (syrCenteredC 431 3 43 ^ 4)).re < -1 / 10 ∧
      ‖Matrix.trace (syrCenteredC 431 3 43 ^ 4) - ((-7 / 64 : ℚ) : ℂ)‖ < 1 / 10000 := by
  have h431_res : (2 : ZMod 431) ^ 9 = ((3 : ℕ) : ZMod 431) ^ 4 := zmod_pow_eq_pow_of_mod 431 9 3 4 rfl
  have h431_gap : ∀ v : Fin 4 → Fin 43, (2 : ZMod 431) ^ syrVecSum v = ((3 : ℕ) : ZMod 431) ^ 4 →
      syrVecSum v = 9 ∨ 52 ≤ syrVecSum v :=
    resonance_gap_of_checks h431_res (by omega) rfl rfl
  have h431_m : (1 - (2 : ℚ)⁻¹ ^ 43)⁻¹ ^ 4 ≤ (100001 / 100000 : ℚ) := by
    refine (inv_one_sub_two_inv_pow_le (A := 22) (L := 43) (K := 4) (by omega) (by omega)).trans ?_
    norm_num
  have hrat431 : ((100001 / 100000 : ℚ) - 1) * |(-7 / 64 : ℚ)| +
      (100001 / 100000 : ℚ) * ((43 : ℚ) ^ 4 * (431 : ℚ) * (2 : ℚ)⁻¹ ^ 52) < (1 / 10000 : ℚ) := by
    have hpow52 : (2 : ℚ)⁻¹ ^ 52 ≤ (2 : ℚ)⁻¹ ^ 50 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have h2_50 : (2 : ℚ)⁻¹ ^ 50 = ((2 : ℚ)⁻¹ ^ 25) ^ 2 := by rw [← pow_mul]
    have h1 : (100001 / 100000 : ℚ) * ((43 : ℚ) ^ 4 * (431 : ℚ) * (2 : ℚ)⁻¹ ^ 52) ≤
        (100001 / 100000 : ℚ) * ((43 : ℚ) ^ 4 * (431 : ℚ) * ((2 : ℚ)⁻¹ ^ 25) ^ 2) := by
      rw [← h2_50]; gcongr
    have h2 : ((100001 / 100000 : ℚ) - 1) * |(-7 / 64 : ℚ)| +
        (100001 / 100000 : ℚ) * ((43 : ℚ) ^ 4 * (431 : ℚ) * ((2 : ℚ)⁻¹ ^ 25) ^ 2) < (1 / 10000 : ℚ) := by norm_num
    linarith only [h1, h2]
  exact trace_res_hi_norm_from_tail (p := 431) (a := 3) (K := 4) (L := 43) (s0 := 9) (s1 := 52)
    (n0 := 0) (c0 := 56) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    h431_res h431_gap level_s_sign_flip_and_resonances.2.2.2.2.1.1 rfl
    (q := (-7 / 64 : ℚ)) (by norm_num) h431_m hrat431 (epsR := (1 / 10000 : ℝ))
    (hi := (-1 / 10 : ℝ)) (by norm_num) (by norm_num)

/-- **Certified Resonance Specializations (`p = 7, 37, 211, 431`, `[HM1]`)**:
1. `p = 7, K = 2, L = 3`: exact `Tr(C_7^2) = 16/49`;
2. `p = 37, K = 3, L = 36`: `0 < Tr(C_{37}^3).re` and `‖Tr(C_{37}^3) - 27/64‖ < 1/1000`;
3. `p = 211 = 3^5 - 2^5, K = 5, L = 210`: `6 < Tr(C_{211}^5).re` and `‖Tr(C_{211}^5) - 105/16‖ < 2⁻¹ ^ 100`;
4. `p = 431 = 2^9 - 3^4, K = 4, L = 43`: `Tr(C_{431}^4).re < -1/10` and `‖Tr(C_{431}^4) + 7/64‖ < 1/10000`. -/
theorem trace_resonance_specializations :
    (Matrix.trace (syrCenteredC 7 3 3 ^ 2) = ((16 / 49 : ℚ) : ℂ)) ∧
    (0 < (Matrix.trace (syrCenteredC 37 3 36 ^ 3)).re ∧
      ‖Matrix.trace (syrCenteredC 37 3 36 ^ 3) - ((27 / 64 : ℚ) : ℂ)‖ < 1 / 1000) ∧
    ((6 : ℝ) < (Matrix.trace (syrCenteredC 211 3 210 ^ 5)).re ∧
      ‖Matrix.trace (syrCenteredC 211 3 210 ^ 5) - ((105 / 16 : ℚ) : ℂ)‖ < (2⁻¹ : ℝ) ^ 100) ∧
    ((Matrix.trace (syrCenteredC 431 3 43 ^ 4)).re < -1 / 10 ∧
      ‖Matrix.trace (syrCenteredC 431 3 43 ^ 4) - ((-7 / 64 : ℚ) : ℂ)‖ < 1 / 10000) :=
  ⟨trace_res_7_exact, trace_res_37_bound, trace_res_211_bound, trace_res_431_bound⟩

end UniversalCycleResonanceTraceLaw

/-!
## §2. Universal `s`-Fold Rotational Trace-Vanishing & Exact `ℚ` Zeta Table (`p = 5..31`)
-/

section SFoldSymmetryAndZetaTable

open SyracusePrimeModulusSpectralGapAndSingularity
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation

def sFoldPred (p a k : ℕ) : Bool :=
  (List.range p).any fun n => (2 ^ n) % p == (a ^ (k + 1)) % p

/-- Computable `s`-fold rotational index `s = [⟨2, a⟩ : ⟨2⟩] = ord(a mod ⟨2⟩)` in `(ZMod p)ˣ`. -/
def sFoldIndex (p a : ℕ) : ℕ :=
  ((List.range p).find? (sFoldPred p a)).getD 0 + 1

private theorem zpow_eq_natMod_orderOf {G : Type*} [Group G] (x : G) (hx : 0 < orderOf x) (z : ℤ) :
    x ^ z = x ^ (z.natMod (orderOf x)) := by
  have hmod : ((z.natMod (orderOf x) : ℕ) : ℤ) = z % (orderOf x : ℤ) := by
    dsimp only [Int.natMod]
    exact Int.toNat_of_nonneg (Int.emod_nonneg z (by positivity))
  calc x ^ z = x ^ (z % (orderOf x : ℤ)) := (zpow_mod_orderOf x z).symm
    _ = x ^ ((z.natMod (orderOf x) : ℕ) : ℤ) := by rw [← hmod]
    _ = x ^ (z.natMod (orderOf x)) := zpow_natCast x _

private theorem sFoldPred_iff_mem_zpowers {p a k : ℕ} [Fact p.Prime]
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p) :
    sFoldPred p a k = true ↔
      (ZMod.unitOfCoprime a ha) ^ (k + 1) ∈ Subgroup.zpowers (ZMod.unitOfCoprime 2 h2) := by
  let u2 : (ZMod p)ˣ := ZMod.unitOfCoprime 2 h2
  let ua : (ZMod p)ˣ := ZMod.unitOfCoprime a ha
  change sFoldPred p a k = true ↔ ua ^ (k + 1) ∈ Subgroup.zpowers u2
  have hcast_eq : ∀ n : ℕ, ((2 ^ n) % p = (a ^ (k + 1)) % p) ↔ u2 ^ n = ua ^ (k + 1) := by
    intro n
    constructor
    · intro hmod
      have hz : (2 : ZMod p) ^ n = (a : ZMod p) ^ (k + 1) := by
        simpa using (ZMod.natCast_eq_natCast_iff' (2 ^ n) (a ^ (k + 1)) p).mpr hmod
      ext; simp [u2, ua, hz]
    · intro hu
      have hz : (2 : ZMod p) ^ n = (a : ZMod p) ^ (k + 1) := by
        have hv := congrArg Units.val hu
        simpa [u2, ua] using hv
      exact (ZMod.natCast_eq_natCast_iff' (2 ^ n) (a ^ (k + 1)) p).mp (by simpa using hz)
  constructor
  · intro hpred
    rw [sFoldPred, List.any_eq_true] at hpred
    obtain ⟨n, _, hn⟩ := hpred
    have hmod : (2 ^ n) % p = (a ^ (k + 1)) % p := beq_iff_eq.mp hn
    exact ⟨(n : ℤ), by simpa using (hcast_eq n).mp hmod⟩
  · intro hmem
    rw [Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨z, hz⟩ := hmem
    have hord_pos : 0 < orderOf u2 := orderOf_pos u2
    have hcard_lt : Fintype.card (ZMod p)ˣ < p := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
      have := (Fact.out : p.Prime).one_lt; omega
    have hord_lt : orderOf u2 < p := lt_of_le_of_lt (orderOf_le_card_univ) hcard_lt
    let n : ℕ := z.natMod (orderOf u2)
    have hn_lt : n < orderOf u2 := Int.natMod_lt hord_pos.ne'
    have hu_n : u2 ^ n = ua ^ (k + 1) := by
      rw [← zpow_eq_natMod_orderOf u2 hord_pos z, hz]
    rw [sFoldPred, List.any_eq_true]
    refine ⟨n, List.mem_range.mpr (lt_trans hn_lt hord_lt), ?_⟩
    exact beq_iff_eq.mpr ((hcast_eq n).mpr hu_n)

private theorem find?_range_eq_some_of_min {f : ℕ → Bool} {n m : ℕ}
    (hm_lt : m < n) (hmin : ∀ k < m, f k = false) (hm : f m = true) :
    (List.range n).find? f = some m := by
  have hsplit : List.range n = List.range m ++ (m :: (List.range (n - m - 1)).map (fun i => m + (i + 1))) := by
    have hn : n = m + (1 + (n - m - 1)) := by omega
    conv_lhs => rw [hn, List.range_add]
    congr 1
    rw [show 1 + (n - m - 1) = (n - m - 1) + 1 by omega, List.range_succ_eq_map]
    simp only [List.map_cons, Nat.add_zero, List.map_map, Function.comp_def]
  rw [hsplit, List.find?_append]
  have hnone : (List.range m).find? f = none := by
    rw [List.find?_eq_none]
    intro k hk
    exact hmin k (List.mem_range.mp hk) ▸ Bool.false_ne_true
  rw [hnone]
  simp [hm]

theorem sFoldIndex_spec {p a : ℕ} [Fact p.Prime] (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p) :
    let u2 : (ZMod p)ˣ := ZMod.unitOfCoprime 2 h2
    let ua : (ZMod p)ˣ := ZMod.unitOfCoprime a ha
    let H : Subgroup (ZMod p)ˣ := Subgroup.zpowers u2
    0 < sFoldIndex p a ∧
      sFoldIndex p a = orderOf (QuotientGroup.mk ua : (ZMod p)ˣ ⧸ H) ∧
      sFoldIndex p a = H.relIndex (Subgroup.closure {u2, ua}) ∧
      ∀ K : ℕ, (sFoldIndex p a ∣ K ↔ ∃ n : ℕ, (2 : ZMod p) ^ n = ((a : ℕ) : ZMod p) ^ K) := by
  intro u2 ua H
  let q : (ZMod p)ˣ ⧸ H := QuotientGroup.mk ua
  have hord_q_pos : 0 < orderOf q := orderOf_pos q
  have hcard_u : Fintype.card (ZMod p)ˣ < p := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
    have := (Fact.out : p.Prime).one_lt; omega
  have hcard_q : Fintype.card ((ZMod p)ˣ ⧸ H) ≤ Fintype.card (ZMod p)ˣ := by
    have hdvd : Fintype.card ((ZMod p)ˣ ⧸ H) ∣ Fintype.card (ZMod p)ˣ := by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_quotient_dvd_card H
    exact Nat.le_of_dvd (Fintype.card_pos) hdvd
  have hord_q_lt : orderOf q < p := lt_of_le_of_lt (le_trans (orderOf_le_card_univ) hcard_q) hcard_u
  have hs_pos : 0 < sFoldIndex p a := by simp [sFoldIndex]
  have hfind : (List.range p).find? (sFoldPred p a) = some (orderOf q - 1) := by
    refine find?_range_eq_some_of_min (by omega) ?_ ?_
    · intro k hk
      by_contra htf
      have htrue : sFoldPred p a k = true := Bool.eq_true_of_not_eq_false htf
      have hmem : ua ^ (k + 1) ∈ H := (sFoldPred_iff_mem_zpowers ha h2).mp htrue
      have hq1 : q ^ (k + 1) = 1 := by
        change (QuotientGroup.mk ua : (ZMod p)ˣ ⧸ H) ^ (k + 1) = 1
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        exact hmem
      have hdvd := orderOf_dvd_of_pow_eq_one hq1
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · refine (sFoldPred_iff_mem_zpowers ha h2).mpr ?_
      rw [Nat.sub_add_cancel hord_q_pos]
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      exact pow_orderOf_eq_one q
  have hseq : sFoldIndex p a = orderOf q := by
    simp [sFoldIndex, hfind, Nat.sub_add_cancel hord_q_pos]
  have hrel : sFoldIndex p a = H.relIndex (Subgroup.closure {u2, ua}) := by
    rw [hseq]
    let K : Subgroup (ZMod p)ˣ := Subgroup.closure {u2, ua}
    have hmap : K.map (QuotientGroup.mk' H) = Subgroup.zpowers q := by
      apply le_antisymm
      · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
        rintro y (rfl | rfl)
        · have hu2q : QuotientGroup.mk' H u2 = 1 :=
            (QuotientGroup.eq_one_iff u2).mpr (Subgroup.mem_zpowers u2)
          change (QuotientGroup.mk' H) u2 ∈ Subgroup.zpowers q
          rw [hu2q]
          exact Subgroup.one_mem _
        · exact Subgroup.mem_zpowers q
      · rw [Subgroup.zpowers_le]
        exact ⟨ua, Subgroup.subset_closure (by simp), rfl⟩
    let φ : K →* Subgroup.zpowers q :=
      { toFun := fun x => ⟨QuotientGroup.mk' H x.1, hmap ▸ ⟨x.1, x.2, rfl⟩⟩
        map_one' := by ext; rfl
        map_mul' := fun x y => by ext; rfl }
    have hsurj : Function.Surjective φ := by
      rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      have huaK : ua ∈ K := Subgroup.subset_closure (by simp)
      refine ⟨⟨ua ^ z, K.zpow_mem huaK z⟩, ?_⟩
      ext; simp [φ, q, QuotientGroup.mk_zpow]
    have hker : φ.ker = H.subgroupOf K := by
      ext ⟨x, hx⟩
      simp [φ, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
    have heqv := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
    have hcard_eq : Nat.card (K ⧸ H.subgroupOf K) = Nat.card (Subgroup.zpowers q) := by
      rw [← hker]
      exact Nat.card_congr heqv.toEquiv
    rw [Subgroup.relIndex, Subgroup.index_eq_card, hcard_eq, Nat.card_zpowers]
  refine ⟨hs_pos, hseq, hrel, fun K => ?_⟩
  rw [hseq]
  constructor
  · intro ⟨m, hm⟩
    have hqK : q ^ K = 1 := by rw [hm, pow_mul, pow_orderOf_eq_one, one_pow]
    have hmem : ua ^ K ∈ H := by rwa [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hord_pos := orderOf_pos u2
    let n := z.natMod (orderOf u2)
    have hn : u2 ^ n = ua ^ K := by
      rw [← zpow_eq_natMod_orderOf u2 hord_pos z, hz]
    refine ⟨n, ?_⟩
    have hv := congrArg Units.val hn
    simpa [u2, ua] using hv
  · rintro ⟨n, hn⟩
    have hu : u2 ^ n = ua ^ K := by ext; simpa [u2, ua] using hn
    have hmem : ua ^ K ∈ H := ⟨(n : ℤ), by simpa using hu⟩
    have hqK : q ^ K = 1 := by
      change (QuotientGroup.mk ua : (ZMod p)ˣ ⧸ H) ^ K = 1
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact hmem
    exact orderOf_dvd_of_pow_eq_one hqK


/-- **Universal `s`-Fold Rotational Trace-Vanishing Theorem (`[HN1]`)**:
For every prime `p`, coprime `a`, `L ≥ 1`, and `K ≥ 1`, if `sFoldIndex p a ∤ K`, then
no `K`-step composition resonates (`2^{|v|} ≠ a^K` in `ZMod p`), so `Tr(C_p^K) = 0` identically. -/
theorem universal_sfold_trace_vanishing {p a L K : ℕ} [Fact p.Prime] (hL : 0 < L)
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p) (hK : 1 ≤ K)
    (hnd : ¬ sFoldIndex p a ∣ K) :
    Matrix.trace (syrCenteredC p a L ^ K) = 0 := by
  rw [(universal_cycle_resonance_trace_law hL ha h2 hK).1]
  have hno : ∀ v : Fin K → Fin L, (2 : ZMod p) ^ syrVecSum v ≠ ((a : ℕ) : ZMod p) ^ K := by
    intro v hv
    exact hnd (((sFoldIndex_spec ha h2).2.2.2 K).mpr ⟨syrVecSum v, hv⟩)
  have hzero : ∑ v : Fin K → Fin L,
      (if (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K then
        (if p ∣ syrCycleNum a v then (p : ℂ) - 1 else -1) * (2 : ℂ)⁻¹ ^ syrVecSum v
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    have hne := hno v
    simp only [hne, ↓reduceIte]
  rw [hzero, mul_zero]

/-- Whenever `2 ∣ sFoldIndex p a`, every odd power of `C_p` has identically zero trace (`[HN1]`). -/
theorem syrCenteredC_odd_trace_zero_of_even_sFold {p a L : ℕ} [Fact p.Prime] (hL : 0 < L)
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p) (hs_even : 2 ∣ sFoldIndex p a) (j : ℕ) :
    Matrix.trace (syrCenteredC p a L ^ (2 * j + 1)) = 0 := by
  refine universal_sfold_trace_vanishing hL ha h2 (by omega) ?_
  intro hdvd
  obtain ⟨k, hk⟩ := dvd_trans hs_even hdvd
  omega

private def splitTwoPow : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
      if (n + 1) % 2 == 0 then
        let res := splitTwoPow ((n + 1) / 2)
        (res.1 + 1, res.2)
      else
        (0, n + 1)

private theorem splitTwoPow_spec : ∀ n : ℕ, 0 < n →
    2 ^ (splitTwoPow n).1 * (splitTwoPow n).2 = n ∧ (splitTwoPow n).2 % 2 = 1 := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih hn
  cases n with
  | zero => omega
  | succ m =>
      unfold splitTwoPow
      by_cases hev : (m + 1) % 2 = 0
      · have hbeq : ((m + 1) % 2 == 0) = true := beq_iff_eq.mpr hev
        simp only [hbeq, ↓reduceIte]
        have hhalf_pos : 0 < (m + 1) / 2 := by omega
        have hhalf_lt : (m + 1) / 2 < m + 1 := by omega
        have hih := ih ((m + 1) / 2) hhalf_lt hhalf_pos
        refine ⟨?_, hih.2⟩
        calc 2 ^ ((splitTwoPow ((m + 1) / 2)).1 + 1) * (splitTwoPow ((m + 1) / 2)).2
            = 2 * (2 ^ (splitTwoPow ((m + 1) / 2)).1 * (splitTwoPow ((m + 1) / 2)).2) := by
                rw [pow_succ]; ring
          _ = 2 * ((m + 1) / 2) := by rw [hih.1]
          _ = m + 1 := by omega
      · have hbeq : ((m + 1) % 2 == 0) = false := beq_false_of_ne hev
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp, by omega⟩

private theorem exists_nat_pow_eq_of_gen {G : Type*} [Group G] [Finite G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (x : G) :
    ∃ m : ℕ, g ^ m = x := by
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  exact ⟨z.natMod (orderOf g), by rw [← zpow_eq_natMod_orderOf g (orderOf_pos g) z, hz]⟩

private theorem exists_mod_char_neg_of_even_sFold {p a : ℕ} [Fact p.Prime]
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p) (hs_even : 2 ∣ sFoldIndex p a) :
    ∃ ψ : (ZMod p)ˣ →* ℂˣ,
      (ψ ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit : ℂ) = 1 ∧
      (ψ ((ZMod.isUnit_iff_coprime a p).mpr ha).unit : ℂ) = -1 := by
  let u2 : (ZMod p)ˣ := ZMod.unitOfCoprime 2 h2
  let ua : (ZMod p)ˣ := ZMod.unitOfCoprime a ha
  let H : Subgroup (ZMod p)ˣ := Subgroup.zpowers u2
  have hspec := sFoldIndex_spec ha h2
  have hs_ord : sFoldIndex p a = orderOf (QuotientGroup.mk ua : (ZMod p)ˣ ⧸ H) := hspec.2.1
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let N : ℕ := orderOf g
  have hN_pos : 0 < N := orderOf_pos g
  let qg : (ZMod p)ˣ ⧸ H := QuotientGroup.mk g
  let C : ℕ := orderOf qg
  have hC_pos : 0 < C := orderOf_pos qg
  have hCN : C ∣ N := by
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [← QuotientGroup.mk_pow, show g ^ N = 1 from pow_orderOf_eq_one g, QuotientGroup.mk_one]
  obtain ⟨k2, hk2⟩ := exists_nat_pow_eq_of_gen g hg u2
  obtain ⟨ka, hka⟩ := exists_nat_pow_eq_of_gen g hg ua
  have hCk2 : C ∣ k2 := by
    refine orderOf_dvd_of_pow_eq_one ?_
    change qg ^ k2 = 1
    rw [← QuotientGroup.mk_pow, hk2, QuotientGroup.eq_one_iff]
    exact Subgroup.mem_zpowers u2
  have hs_pow : sFoldIndex p a = C / Nat.gcd C ka := by
    rw [hs_ord, ← hka]
    change orderOf (QuotientGroup.mk (g ^ ka) : (ZMod p)ˣ ⧸ H) = C / Nat.gcd C ka
    rw [QuotientGroup.mk_pow]
    exact orderOf_pow qg
  have hka_pos : 0 < ka := by
    by_contra h0
    have hka0 : ka = 0 := by omega
    rw [hka0, Nat.gcd_zero_right, Nat.div_self hC_pos] at hs_pow
    omega
  let r : ℕ := (splitTwoPow ka).1
  let b : ℕ := (splitTwoPow ka).2
  have hka_spec := splitTwoPow_spec ka hka_pos
  have hka_eq : 2 ^ r * b = ka := hka_spec.1
  have hb_odd : b % 2 = 1 := hka_spec.2
  have h2r_dvd_ka : 2 ^ r ∣ ka := ⟨b, hka_eq.symm⟩
  let M : ℕ := 2 ^ (r + 1)
  have hM_dvd_C : M ∣ C := by
    by_contra hnot
    let c : ℕ := (splitTwoPow C).1
    let d : ℕ := (splitTwoPow C).2
    have hC_spec := splitTwoPow_spec C hC_pos
    have hC_eq : 2 ^ c * d = C := hC_spec.1
    have hd_odd : d % 2 = 1 := hC_spec.2
    have h2c_dvd_C : 2 ^ c ∣ C := ⟨d, hC_eq.symm⟩
    have hc_le : c ≤ r := by
      by_contra hr
      have hr1 : r + 1 ≤ c := by omega
      exact hnot (dvd_trans (Nat.pow_dvd_pow 2 hr1) h2c_dvd_C)
    have h2c_dvd_ka : 2 ^ c ∣ ka := dvd_trans (Nat.pow_dvd_pow 2 hc_le) h2r_dvd_ka
    have h2c_dvd_gcd : 2 ^ c ∣ Nat.gcd C ka := Nat.dvd_gcd h2c_dvd_C h2c_dvd_ka
    have hdvd_s : sFoldIndex p a ∣ d := by
      rw [hs_pow]
      obtain ⟨g', hg'⟩ := h2c_dvd_gcd
      have hd_eq : d = (C / Nat.gcd C ka) * g' := by
        have h1 : 2 ^ c * d = 2 ^ c * ((C / Nat.gcd C ka) * g') := by
          calc 2 ^ c * d = C := hC_eq
            _ = Nat.gcd C ka * (C / Nat.gcd C ka) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left C ka)).symm
            _ = (2 ^ c * g') * (C / Nat.gcd C ka) := by rw [hg']
            _ = 2 ^ c * ((C / Nat.gcd C ka) * g') := by ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
      exact ⟨g', hd_eq⟩
    obtain ⟨s', hs'⟩ := dvd_trans hs_even hdvd_s
    omega
  have hM_dvd_N : M ∣ N := dvd_trans hM_dvd_C hCN
  have hM_dvd_k2 : M ∣ k2 := dvd_trans hM_dvd_C hCk2
  let ζC : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  let ζ : ℂˣ := Units.mk0 ζC (Complex.exp_ne_zero _)
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hζM : ζ ^ M = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, ζ, Units.val_mk0, ζC]
    rw [← Complex.exp_nat_mul]
    have hmul : (M : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hM_ne]
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hζr : ζ ^ (2 ^ r) = -1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ζ, Units.val_mk0, ζC]
    rw [← Complex.exp_nat_mul]
    have hM2 : (M : ℂ) = 2 * ((2 ^ r : ℕ) : ℂ) := by
      dsimp only [M]; push_cast; rw [pow_succ']
    have hr_ne : ((2 ^ r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hmul : ((2 ^ r : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) = Real.pi * Complex.I := by
      rw [hM2]; field_simp [hr_ne]
    rw [hmul, Complex.exp_pi_mul_I]
  have hζ_congr : ∀ m₁ m₂ : ℕ, g ^ m₁ = g ^ m₂ → ζ ^ m₁ = ζ ^ m₂ := by
    have hsym : ∀ m₁ m₂ : ℕ, m₂ ≤ m₁ → g ^ m₁ = g ^ m₂ → ζ ^ m₁ = ζ ^ m₂ := by
      intro m₁ m₂ hle hm
      have hgm : g ^ (m₁ - m₂) * g ^ m₂ = 1 * g ^ m₂ := by
        rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hm]
      have hg1 : g ^ (m₁ - m₂) = 1 := mul_right_cancel hgm
      have hNdvd : N ∣ m₁ - m₂ := orderOf_dvd_of_pow_eq_one hg1
      have hMdvd : M ∣ m₁ - m₂ := dvd_trans hM_dvd_N hNdvd
      obtain ⟨t, ht⟩ := hMdvd
      have hζ1 : ζ ^ (m₁ - m₂) = 1 := by rw [ht, pow_mul, hζM, one_pow]
      calc ζ ^ m₁ = ζ ^ (m₁ - m₂ + m₂) := by rw [Nat.sub_add_cancel hle]
        _ = ζ ^ (m₁ - m₂) * ζ ^ m₂ := pow_add ζ _ _
        _ = ζ ^ m₂ := by rw [hζ1, one_mul]
    intro m₁ m₂ hm
    rcases le_total m₂ m₁ with hle | hle
    · exact hsym m₁ m₂ hle hm
    · exact (hsym m₂ m₁ hle hm.symm).symm
  let ψ : (ZMod p)ˣ →* ℂˣ :=
    { toFun := fun x => ζ ^ (Classical.choose (exists_nat_pow_eq_of_gen g hg x))
      map_one' := by
        refine hζ_congr _ 0 ?_
        rw [Classical.choose_spec (exists_nat_pow_eq_of_gen g hg 1), pow_zero]
      map_mul' := fun x y => by
        rw [← pow_add]
        refine hζ_congr _ _ ?_
        rw [pow_add,
          Classical.choose_spec (exists_nat_pow_eq_of_gen g hg (x * y)),
          Classical.choose_spec (exists_nat_pow_eq_of_gen g hg x),
          Classical.choose_spec (exists_nat_pow_eq_of_gen g hg y)] }
  refine ⟨ψ, ?_, ?_⟩
  · have hu_eq : ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit = u2 := Units.ext (by simp [u2])
    rw [hu_eq]
    have hψ2 : ψ u2 = ζ ^ k2 :=
      hζ_congr _ k2 ((Classical.choose_spec (exists_nat_pow_eq_of_gen g hg u2)).trans hk2.symm)
    obtain ⟨t, ht⟩ := hM_dvd_k2
    have h1 : ψ u2 = 1 := by rw [hψ2, ht, pow_mul, hζM, one_pow]
    exact congrArg Units.val h1
  · have hu_eq : ((ZMod.isUnit_iff_coprime a p).mpr ha).unit = ua := Units.ext (by simp [ua])
    rw [hu_eq]
    have hψa : ψ ua = ζ ^ ka :=
      hζ_congr _ ka ((Classical.choose_spec (exists_nat_pow_eq_of_gen g hg ua)).trans hka.symm)
    have hneg : ψ ua = -1 := by
      rw [hψa, ← hka_eq, pow_mul, hζr]
      have hb_pow : (-1 : ℂˣ) ^ b = -1 := by
        have hb1 : b = 2 * (b / 2) + 1 := by omega
        rw [hb1, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      exact hb_pow
    exact congrArg Units.val hneg

theorem syrCenteredC_det_eq_of_even_sFold {p a L : ℕ} [Fact p.Prime]
    (hL : 0 < L) (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p)
    (hs_even : 2 ∣ sFoldIndex p a) :
    Matrix.det (1 - syrCenteredC p a L) = Matrix.det (1 + syrCenteredC p a L) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨ψ, hψ2, hψa⟩ := exists_mod_char_neg_of_even_sFold ha h2 hs_even
  have hconj_dft := syrCenteredDFT_char_conj (p := p) (a := a) (L := L) hL ha h2 ψ hψ2
  rw [hψa, neg_one_smul] at hconj_dft
  obtain ⟨hinv1, _⟩ := charDiagZMod_mul_inv p ψ
  have h_dft_neg :
      charDiagZMod p ψ * syrCenteredDFT p a L * charDiagZModInv p ψ = -syrCenteredDFT p a L := by
    calc charDiagZMod p ψ * syrCenteredDFT p a L * charDiagZModInv p ψ
        = -(syrCenteredDFT p a L * charDiagZMod p ψ) * charDiagZModInv p ψ := by rw [hconj_dft]
      _ = -(syrCenteredDFT p a L * (charDiagZMod p ψ * charDiagZModInv p ψ)) := by
          simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -syrCenteredDFT p a L := by rw [hinv1, Matrix.mul_one]
  let P : Matrix (ZMod p) (ZMod p) ℂ := dftF p * charDiagZMod p ψ * dftFinv p
  let Pinv : Matrix (ZMod p) (ZMod p) ℂ := dftF p * charDiagZModInv p ψ * dftFinv p
  have hP_inv : P * Pinv = 1 := by
    calc P * Pinv = dftF p * charDiagZMod p ψ * (dftFinv p * dftF p) * charDiagZModInv p ψ * dftFinv p := by
            simp only [P, Pinv, Matrix.mul_assoc]
      _ = dftF p * (charDiagZMod p ψ * charDiagZModInv p ψ) * dftFinv p := by
            rw [dftFinv_mul_dftF hp2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = dftF p * dftFinv p := by rw [hinv1, Matrix.mul_one]
      _ = 1 := dftF_mul_dftFinv hp2
  have hC_conj : P * syrCenteredC p a L * Pinv = -syrCenteredC p a L := by
    rw [syrCenteredC_eq_dft_conj hp2]
    calc P * (dftF p * syrCenteredDFT p a L * dftFinv p) * Pinv
        = dftF p * (charDiagZMod p ψ * ((dftFinv p * dftF p) * syrCenteredDFT p a L) *
            ((dftFinv p * dftF p) * charDiagZModInv p ψ)) * dftFinv p := by
            simp only [P, Pinv, Matrix.mul_assoc]
      _ = dftF p * (charDiagZMod p ψ * (syrCenteredDFT p a L * charDiagZModInv p ψ)) * dftFinv p := by
            rw [dftFinv_mul_dftF hp2, Matrix.one_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = dftF p * (charDiagZMod p ψ * syrCenteredDFT p a L * charDiagZModInv p ψ) * dftFinv p := by
            simp only [Matrix.mul_assoc]
      _ = dftF p * (-syrCenteredDFT p a L) * dftFinv p := by rw [h_dft_neg]
      _ = -(dftF p * syrCenteredDFT p a L * dftFinv p) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul]
  have h1_sub : P * (1 - syrCenteredC p a L) * Pinv = 1 + syrCenteredC p a L := by
    calc P * (1 - syrCenteredC p a L) * Pinv
        = P * Pinv - P * syrCenteredC p a L * Pinv := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = 1 - (-syrCenteredC p a L) := by rw [hP_inv, hC_conj]
      _ = 1 + syrCenteredC p a L := sub_neg_eq_add _ _
  have hdetP : Matrix.det P * Matrix.det Pinv = 1 := by
    rw [← Matrix.det_mul, hP_inv, Matrix.det_one]
  calc Matrix.det (1 - syrCenteredC p a L)
      = (Matrix.det P * Matrix.det Pinv) * Matrix.det (1 - syrCenteredC p a L) := by
          rw [hdetP, one_mul]
    _ = (Matrix.det P * Matrix.det (1 - syrCenteredC p a L)) * Matrix.det Pinv := by ring
    _ = Matrix.det (P * (1 - syrCenteredC p a L) * Pinv) := by
          rw [← Matrix.det_mul, ← Matrix.det_mul]
    _ = Matrix.det (1 + syrCenteredC p a L) := by rw [h1_sub]

def syrModEntryLoop (p inv2 j : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, cur =>
      let nxt := (cur * inv2) % p
      (if nxt == j then 2 ^ r else 0) + syrModEntryLoop p inv2 j r nxt

def syrCentEntryInt (p a L i j : ℕ) : ℤ :=
  (p : ℤ) * (syrModEntryLoop p ((p + 1) / 2) j L ((a * i + 1) % p) : ℤ) - ((2 ^ L - 1 : ℕ) : ℤ)

private theorem syrModEntryLoop_eq (p inv2 : ℕ) [NeZero p] (hp : 0 < p) :
    ∀ (r cur j : ℕ), j < p →
      syrModEntryLoop p inv2 j r cur =
        ∑ k ∈ Finset.Ico 1 (r + 1),
          if ((cur : ZMod p) * (inv2 : ZMod p) ^ k = (j : ZMod p)) then 2 ^ (r - k) else 0 := by
  intro r
  induction r with
  | zero =>
      intro cur j _
      simp [syrModEntryLoop]
  | succ r ih =>
      intro cur j hj
      let nxt := (cur * inv2) % p
      have hnxt : nxt < p := Nat.mod_lt _ hp
      have hih := ih nxt j hj
      have hnxt_eq : (nxt = j) ↔ ((cur : ZMod p) * (inv2 : ZMod p) ^ 1 = (j : ZMod p)) := by
        have hmod : (nxt : ZMod p) = (cur : ZMod p) * (inv2 : ZMod p) := by
          dsimp only [nxt]
          rw [ZMod.natCast_mod]; push_cast; rfl
        have hcast : ((nxt : ℕ) = j) ↔ ((nxt : ZMod p) = (j : ZMod p)) := by
          constructor
          · intro h; subst h; rfl
          · intro hz
            have hv := congrArg ZMod.val hz
            rw [ZMod.val_natCast_of_lt hnxt, ZMod.val_natCast_of_lt hj] at hv
            exact hv
        rw [hcast, hmod, pow_one]
      have hite : (if (nxt == j) = true then 2 ^ r else 0) =
          if ((cur : ZMod p) * (inv2 : ZMod p) ^ 1 = (j : ZMod p)) then 2 ^ r else 0 := by
        by_cases hA : nxt = j
        · have hB : (cur : ZMod p) * (inv2 : ZMod p) ^ 1 = (j : ZMod p) := hnxt_eq.mp hA
          simp only [beq_iff_eq, hA, hB, ↓reduceIte]
        · have hB : (cur : ZMod p) * (inv2 : ZMod p) ^ 1 ≠ (j : ZMod p) := fun h => hA (hnxt_eq.mpr h)
          simp only [beq_iff_eq, hA, hB, ↓reduceIte]
      have hsum_split :
          (∑ k ∈ Finset.Ico 1 (r + 2),
            if ((cur : ZMod p) * (inv2 : ZMod p) ^ k = (j : ZMod p)) then 2 ^ (r + 1 - k) else 0) =
            (if ((cur : ZMod p) * (inv2 : ZMod p) ^ 1 = (j : ZMod p)) then 2 ^ r else 0) +
              ∑ k ∈ Finset.Ico 1 (r + 1),
                if ((nxt : ZMod p) * (inv2 : ZMod p) ^ k = (j : ZMod p)) then 2 ^ (r - k) else 0 := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < r + 2)]
        congr 1
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk
          have hk' := Finset.mem_Ico.mp hk
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro k₁ hk₁ k₂ hk₂ h
          have hk1 := (Finset.mem_Ico.mp hk₁).1
          have hk2 := (Finset.mem_Ico.mp hk₂).1
          omega
        · intro k hk
          have hk' := Finset.mem_Ico.mp hk
          exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          have hk' := Finset.mem_Ico.mp hk
          have hpow : (nxt : ZMod p) * (inv2 : ZMod p) ^ (k - 1) =
              (cur : ZMod p) * (inv2 : ZMod p) ^ k := by
            have hk_eq : k = 1 + (k - 1) := by omega
            have hmod : (nxt : ZMod p) = (cur : ZMod p) * (inv2 : ZMod p) := by
              dsimp only [nxt]; rw [ZMod.natCast_mod]; push_cast; rfl
            conv_rhs => rw [hk_eq, pow_add, pow_one, ← mul_assoc, ← hmod]
          rw [hpow, show r - (k - 1) = r + 1 - k by omega]
      change (if (nxt == j) = true then 2 ^ r else 0) + syrModEntryLoop p inv2 j r nxt = _
      rw [hih, hite, hsum_split]

private theorem syrModMatC_entry_eq_loop {p a L : ℕ} [NeZero p]
    (hL : 0 < L) (hp : 1 < p) (hp_odd : p % 2 = 1) (i j : Fin p) :
    ((2 ^ L - 1 : ℕ) : ℂ) * syrModMatC p a L (i.val : ZMod p) (j.val : ZMod p) =
      ((syrModEntryLoop p ((p + 1) / 2) j.val L ((a * i.val + 1) % p) : ℕ) : ℂ) := by
  have hp_pos : 0 < p := by omega
  have h2L_gt : 0 < 2 ^ L - 1 := by
    have hlt : 1 < 2 ^ L := Nat.one_lt_pow hL.ne' (by omega)
    omega
  have hd_ne : ((2 ^ L - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrow_nat :
      syrModEntryLoop p ((p + 1) / 2) j.val L ((a * i.val + 1) % p) =
        ∑ k ∈ Finset.Icc 1 L,
          if ((((a : ZMod p) * (i.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ k = (j.val : ZMod p))) then
            2 ^ (L - k)
          else 0 := by
    have hinv2 : (((p + 1) / 2 : ℕ) : ZMod p) = (2 : ZMod p)⁻¹ := by
      have hmod : (2 * ((p + 1) / 2)) % p = 1 % p := by
        rw [show 2 * ((p + 1) / 2) = p + 1 by omega, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
      have hmul : (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff' (2 * ((p + 1) / 2)) 1 p).mpr hmod
      have h2u : IsUnit (2 : ZMod p) := IsUnit.of_mul_eq_one _ hmul
      calc (((p + 1) / 2 : ℕ) : ZMod p)
          = (2 : ZMod p)⁻¹ * (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) := by
              rw [ZMod.inv_mul_of_unit _ h2u, one_mul]
        _ = (2 : ZMod p)⁻¹ * ((2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p)) := by ring
        _ = (2 : ZMod p)⁻¹ := by rw [hmul, mul_one]
    have hloop := syrModEntryLoop_eq p ((p + 1) / 2) hp_pos L ((a * i.val + 1) % p) j.val j.isLt
    rw [hloop]
    have hIco : Finset.Ico 1 (L + 1) = Finset.Icc 1 L := by ext x; simp
    rw [hIco]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcur : (((a * i.val + 1) % p : ℕ) : ZMod p) = (a : ZMod p) * (i.val : ZMod p) + 1 := by
      rw [ZMod.natCast_mod]; push_cast; rfl
    rw [hcur, hinv2]
  rw [hrow_nat]
  dsimp only [syrModMatC, Matrix.of_apply]
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hcond : ((a : ZMod p) * (i.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ k = (j.val : ZMod p)
  · simp only [hcond, ↓reduceIte, syrGeomWt]
    rw [mul_div_cancel₀ _ hd_ne]
    push_cast
    rfl
  · simp only [hcond, ↓reduceIte, mul_zero]

private theorem syrCenteredC_entry_eq_centEntryInt {p a L : ℕ} [NeZero p]
    (hL : 0 < L) (hp : 1 < p) (hp_odd : p % 2 = 1) (i j : Fin p) :
    syrCenteredC p a L (i.val : ZMod p) (j.val : ZMod p) =
      (((syrCentEntryInt p a L i.val j.val : ℤ) : ℚ) /
        ((p : ℚ) * ((2 ^ L - 1 : ℕ) : ℚ)) : ℂ) := by
  have h2L_gt : 0 < 2 ^ L - 1 := by
    have hlt : 1 < 2 ^ L := Nat.one_lt_pow hL.ne' (by omega)
    omega
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : ((2 ^ L - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmod := syrModMatC_entry_eq_loop (p := p) (a := a) (L := L) hL hp hp_odd i j
  have hcent : syrCenteredC p a L (i.val : ZMod p) (j.val : ZMod p) =
      syrModMatC p a L (i.val : ZMod p) (j.val : ZMod p) - 1 / (p : ℂ) := by
    simp [syrCenteredC]
  have hmod' : syrModMatC p a L (i.val : ZMod p) (j.val : ZMod p) =
      ((syrModEntryLoop p ((p + 1) / 2) j.val L ((a * i.val + 1) % p) : ℕ) : ℂ) /
        ((2 ^ L - 1 : ℕ) : ℂ) :=
    eq_div_of_mul_eq hd_ne (by rw [mul_comm, hmod])
  rw [hcent, hmod', syrCentEntryInt]
  push_cast
  field_simp [hp_ne, hd_ne]

private def matCZFromRows (p : ℕ) (CZ : Fin p → Array ℤ) : Matrix (Fin p) (Fin p) ℚ :=
  Matrix.of fun i j => ((CZ i).getD j.val 0 : ℚ)

private theorem syrCenteredC_eq_ratCast {p a L : ℕ} [NeZero p]
    (hL : 0 < L) (hp : 1 < p) (hp_odd : p % 2 = 1) (CZ : Fin p → Array ℤ)
    (hCZ : ∀ i j : Fin p, (CZ i).getD j.val 0 = syrCentEntryInt p a L i.val j.val) :
    let D : ℚ := (p : ℚ) * ((2 ^ L - 1 : ℕ) : ℚ)
    let CQ : Matrix (Fin p) (Fin p) ℚ := (D⁻¹) • matCZFromRows p CZ
    syrCenteredC p a L = Matrix.of fun x y : ZMod p => (CQ ⟨x.val, x.val_lt⟩ ⟨y.val, y.val_lt⟩ : ℂ) := by
  intro D CQ
  ext x y
  simp only [Matrix.of_apply, CQ, Matrix.smul_apply, smul_eq_mul, matCZFromRows,
    hCZ ⟨x.val, x.val_lt⟩ ⟨y.val, y.val_lt⟩]
  have hx : ((x.val : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
  have hy : ((y.val : ℕ) : ZMod p) = y := ZMod.natCast_zmod_val y
  have hent := syrCenteredC_entry_eq_centEntryInt (p := p) (a := a) (L := L) hL hp hp_odd
    ⟨x.val, x.val_lt⟩ ⟨y.val, y.val_lt⟩
  rw [hx, hy] at hent
  rw [hent, Rat.cast_mul, Rat.cast_inv, Rat.cast_intCast]
  dsimp only [D]
  push_cast
  rw [div_eq_mul_inv, mul_inv]
  ring

private def zmodFinEquiv6 (p : ℕ) [NeZero p] : ZMod p ≃ Fin p where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun i := (i.val : ZMod p)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := by ext; exact ZMod.val_natCast_of_lt i.isLt

private theorem matrix_reindex_mul_self {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [NonUnitalNonAssocSemiring R]
    (e : α ≃ β) (A B : Matrix α α R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm (fun k => A (e.symm i) (e.symm k) * B (e.symm k) (e.symm j))
    (fun k => A (e.symm i) k * B k (e.symm j)) (fun _ => rfl)

private theorem syr_traces_1to4_of_scaled {p a L : ℕ} [NeZero p]
    (hL : 0 < L) (hp : 1 < p) (hp_odd : p % 2 = 1) (CZ C2 : Fin p → Array ℤ)
    (hCZ : ∀ i j : Fin p, (CZ i).getD j.val 0 = syrCentEntryInt p a L i.val j.val)
    (hC2 : ∀ i j : Fin p, (C2 i).getD j.val 0 = ∑ k : Fin p, (CZ i).getD k.val 0 * (CZ k).getD j.val 0)
    (t1 t2 t3 t4 : ℤ)
    (ht1 : (∑ i : Fin p, (CZ i).getD i.val 0) = t1)
    (ht2 : (∑ i : Fin p, (C2 i).getD i.val 0) = t2)
    (ht3 : (∑ i : Fin p, ∑ j : Fin p, (C2 i).getD j.val 0 * (CZ j).getD i.val 0) = t3)
    (ht4 : (∑ i : Fin p, ∑ j : Fin p, (C2 i).getD j.val 0 * (C2 j).getD i.val 0) = t4)
    (q1 q2 q3 q4 : ℚ)
    (hq1 : (t1 : ℚ) / ((p : ℚ) * ((2 ^ L - 1 : ℕ) : ℚ)) = q1)
    (hq2 : (t2 : ℚ) / ((p : ℚ) * ((2 ^ L - 1 : ℕ) : ℚ)) ^ 2 = q2)
    (hq3 : (t3 : ℚ) / ((p : ℚ) * ((2 ^ L - 1 : ℕ) : ℚ)) ^ 3 = q3)
    (hq4 : (t4 : ℚ) / ((p : ℚ) * ((2 ^ L - 1 : ℕ) : ℚ)) ^ 4 = q4) :
    Matrix.trace (syrCenteredC p a L ^ 1) = (q1 : ℂ) ∧
      Matrix.trace (syrCenteredC p a L ^ 2) = (q2 : ℂ) ∧
      Matrix.trace (syrCenteredC p a L ^ 3) = (q3 : ℂ) ∧
      Matrix.trace (syrCenteredC p a L ^ 4) = (q4 : ℂ) := by
  let D : ℚ := (p : ℚ) * ((2 ^ L - 1 : ℕ) : ℚ)
  let MZ : Matrix (Fin p) (Fin p) ℚ := matCZFromRows p CZ
  let CQ : Matrix (Fin p) (Fin p) ℚ := D⁻¹ • MZ
  let e := zmodFinEquiv6 p
  have hC_reidx : syrCenteredC p a L = Matrix.reindex e.symm e.symm (CQ.map (Rat.cast : ℚ → ℂ)) := by
    rw [syrCenteredC_eq_ratCast hL hp hp_odd CZ hCZ]
    ext x y
    simp [CQ, D, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, e, zmodFinEquiv6]
    left; rfl
  have hpow_reidx : ∀ K : ℕ,
      Matrix.trace (syrCenteredC p a L ^ K) = ((Matrix.trace (CQ ^ K) : ℚ) : ℂ) := by
    intro K
    rw [hC_reidx]
    have hre_pow : (Matrix.reindex e.symm e.symm (CQ.map (Rat.cast : ℚ → ℂ))) ^ K =
        Matrix.reindex e.symm e.symm ((CQ ^ K).map (Rat.cast : ℚ → ℂ)) := by
      induction K with
      | zero =>
          ext x y
          by_cases hxy : x = y <;> simp [Matrix.reindex_apply, Matrix.submatrix_apply, hxy]
      | succ K ih =>
          rw [pow_succ, pow_succ, ih, matrix_reindex_mul_self]
          congr 1
          ext i j
          simp [Matrix.mul_apply, Matrix.map_apply]
    rw [hre_pow]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
    rw [Rat.cast_sum]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hM2 : MZ ^ 2 = Matrix.of fun i j : Fin p => ((C2 i).getD j.val 0 : ℚ) := by
    ext i j
    rw [sq, Matrix.mul_apply, Matrix.of_apply, hC2 i j]
    simp [MZ, matCZFromRows]
  have hCQ_pow : ∀ K : ℕ, CQ ^ K = (D⁻¹ ^ K) • (MZ ^ K) := by
    intro K
    induction K with
    | zero => simp [CQ]
    | succ K ih =>
        rw [pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
  have htr1 : Matrix.trace (CQ ^ 1) = q1 := by
    rw [hCQ_pow 1, Matrix.trace_smul, smul_eq_mul, pow_one, pow_one]
    have htm : Matrix.trace MZ = (t1 : ℚ) := by
      rw [← ht1]; simp [Matrix.trace, MZ, matCZFromRows]
    rw [htm, inv_mul_eq_div, hq1]
  have htr2 : Matrix.trace (CQ ^ 2) = q2 := by
    rw [hCQ_pow 2, Matrix.trace_smul, smul_eq_mul]
    have htm : Matrix.trace (MZ ^ 2) = (t2 : ℚ) := by
      rw [hM2, ← ht2]; simp [Matrix.trace]
    rw [htm, inv_pow, inv_mul_eq_div, hq2]
  have htr3 : Matrix.trace (CQ ^ 3) = q3 := by
    rw [hCQ_pow 3, Matrix.trace_smul, smul_eq_mul]
    have htm : Matrix.trace (MZ ^ 3) = (t3 : ℚ) := by
      rw [show (3 : ℕ) = 2 + 1 by omega, pow_add, pow_one, hM2]
      have hz := congrArg (Int.cast : ℤ → ℚ) ht3
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, MZ, matCZFromRows]
      simpa using hz
    rw [htm, inv_pow, inv_mul_eq_div, hq3]
  have htr4 : Matrix.trace (CQ ^ 4) = q4 := by
    rw [hCQ_pow 4, Matrix.trace_smul, smul_eq_mul]
    have htm : Matrix.trace (MZ ^ 4) = (t4 : ℚ) := by
      rw [show (4 : ℕ) = 2 + 2 by omega, pow_add, hM2]
      have hz := congrArg (Int.cast : ℤ → ℚ) ht4
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
      simpa using hz
    rw [htm, inv_pow, inv_mul_eq_div, hq4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpow_reidx 1, htr1]
  · rw [hpow_reidx 2, htr2]
  · rw [hpow_reidx 3, htr3]
  · rw [hpow_reidx 4, htr4]

private theorem syr_cent_lu_det_eq {p a L : ℕ} [NeZero p]
    (hL : 0 < L) (hp : 1 < p) (hp_odd : p % 2 = 1) (sgn : ℤ) (CZ : Fin p → Array ℤ)
    (hCZ : ∀ i j : Fin p, (CZ i).getD j.val 0 = syrCentEntryInt p a L i.val j.val)
    (L_den U_den : Array ℕ) (U_diag : Array ℤ)
    (L_int U_intT : Fin p → Array ℤ)
    (hLpos : ∀ i : Fin p, 0 < L_den.getD i.val 0)
    (hUpos : ∀ i : Fin p, 0 < U_den.getD i.val 0)
    (hLdiag : ∀ i : Fin p, (L_int i).getD i.val 0 = (L_den.getD i.val 0 : ℤ))
    (hLlo : ∀ i j : Fin p, i < j → (L_int i).getD j.val 0 = 0)
    (hUdiag : ∀ j : Fin p, (U_intT j).getD j.val 0 = U_diag.getD j.val 0)
    (hUhi : ∀ i j : Fin p, i < j → (U_intT i).getD j.val 0 = 0)
    (hLU : ∀ i j : Fin p,
      ((p * (2 ^ L - 1) : ℕ) : ℤ) *
          (∑ k : Fin p, (L_int i).getD k.val 0 * (U_intT j).getD k.val 0) =
        (L_den.getD i.val 0 : ℤ) *
          ((if i = j then ((p * (2 ^ L - 1) : ℕ) : ℤ) else 0) + sgn * (CZ i).getD j.val 0) *
          (U_den.getD j.val 0 : ℤ))
    (q_det : ℚ)
    (hq : (∏ j : Fin p, (U_diag.getD j.val 0 : ℚ)) / (∏ j : Fin p, (U_den.getD j.val 0 : ℚ)) = q_det) :
    Matrix.det (1 + (sgn : ℂ) • syrCenteredC p a L) = (q_det : ℂ) := by
  let D : ℚ := (p : ℚ) * ((2 ^ L - 1 : ℕ) : ℚ)
  have hD_pos : 0 < D := by
    have hlt : 1 < 2 ^ L := Nat.one_lt_pow hL.ne' (by omega)
    dsimp only [D]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : 0 < 2 ^ L - 1))
  have hD_ne : D ≠ 0 := hD_pos.ne'
  let CQ : Matrix (Fin p) (Fin p) ℚ := D⁻¹ • matCZFromRows p CZ
  let AQ : Matrix (Fin p) (Fin p) ℚ := 1 + (sgn : ℚ) • CQ
  let LQ : Matrix (Fin p) (Fin p) ℚ :=
    Matrix.of fun i j => ((L_int i).getD j.val 0 : ℚ) / (L_den.getD i.val 0 : ℚ)
  let UQ : Matrix (Fin p) (Fin p) ℚ :=
    Matrix.of fun k j => ((U_intT j).getD k.val 0 : ℚ) / (U_den.getD j.val 0 : ℚ)
  have hLQ_lower : LQ.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp only [LQ, Matrix.of_apply]
    rw [hLlo i j hij, Int.cast_zero, zero_div]
  have hUQ_upper : UQ.IsUpperTriangular := by
    intro k j hkj
    change j < k at hkj
    simp only [UQ, Matrix.of_apply]
    rw [hUhi j k hkj, Int.cast_zero, zero_div]
  have hLQ_det : Matrix.det LQ = 1 := by
    rw [Matrix.det_of_isLowerTriangular LQ hLQ_lower]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [LQ, Matrix.of_apply, hLdiag i, Int.cast_natCast]
    have hne : (L_den.getD i.val 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hLpos i).ne'
    exact div_self hne
  have hUQ_det : Matrix.det UQ = q_det := by
    rw [Matrix.det_of_isUpperTriangular hUQ_upper]
    simp only [UQ, Matrix.of_apply, hUdiag]
    rw [Finset.prod_div_distrib]
    exact hq
  have hLU_eq : LQ * UQ = AQ := by
    ext i j
    simp only [Matrix.mul_apply, LQ, UQ, AQ, CQ, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, matCZFromRows]
    have hLne : (L_den.getD i.val 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hLpos i).ne'
    have hUne : (U_den.getD j.val 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hUpos j).ne'
    have hmul_eq : D * ∑ k : Fin p, ((L_int i).getD k.val 0 : ℚ) * ((U_intT j).getD k.val 0 : ℚ) =
        (L_den.getD i.val 0 : ℚ) *
          ((if i = j then D else 0) + (sgn : ℚ) * ((CZ i).getD j.val 0 : ℚ)) *
          (U_den.getD j.val 0 : ℚ) := by
      have hz := congrArg (Int.cast : ℤ → ℚ) (hLU i j)
      push_cast at hz
      simpa [D] using hz
    calc ∑ k : Fin p, (((L_int i).getD k.val 0 : ℚ) / (L_den.getD i.val 0 : ℚ)) *
            (((U_intT j).getD k.val 0 : ℚ) / (U_den.getD j.val 0 : ℚ))
        = (∑ k : Fin p, ((L_int i).getD k.val 0 : ℚ) * ((U_intT j).getD k.val 0 : ℚ)) /
            ((L_den.getD i.val 0 : ℚ) * (U_den.getD j.val 0 : ℚ)) := by
          simp_rw [div_mul_div_comm, ← Finset.sum_div]
      _ = (D * ∑ k : Fin p, ((L_int i).getD k.val 0 : ℚ) * ((U_intT j).getD k.val 0 : ℚ)) /
            (D * ((L_den.getD i.val 0 : ℚ) * (U_den.getD j.val 0 : ℚ))) := by
          field_simp [hD_ne, hLne, hUne]
      _ = ((L_den.getD i.val 0 : ℚ) *
            ((if i = j then D else 0) + (sgn : ℚ) * ((CZ i).getD j.val 0 : ℚ)) *
            (U_den.getD j.val 0 : ℚ)) /
            (D * ((L_den.getD i.val 0 : ℚ) * (U_den.getD j.val 0 : ℚ))) := by
          rw [hmul_eq]
      _ = (if i = j then 1 else 0) + (sgn : ℚ) * (D⁻¹ * ((CZ i).getD j.val 0 : ℚ)) := by
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]; field_simp [hD_ne, hLne, hUne]
          · simp only [hij, ↓reduceIte]; field_simp [hD_ne, hLne, hUne]; ring
  have hAQ_det : Matrix.det AQ = q_det := by
    rw [← hLU_eq, Matrix.det_mul, hLQ_det, one_mul, hUQ_det]
  let e := zmodFinEquiv6 p
  have hC_reidx : 1 + (sgn : ℂ) • syrCenteredC p a L =
      Matrix.reindex e.symm e.symm (AQ.map (Rat.cast : ℚ → ℂ)) := by
    rw [syrCenteredC_eq_ratCast hL hp hp_odd CZ hCZ]
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [AQ, CQ, D, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
        e, zmodFinEquiv6]
    · have hfin : (⟨x.val, x.val_lt⟩ : Fin p) ≠ ⟨y.val, y.val_lt⟩ := by
        intro h
        apply hxy
        have hval := congrArg Fin.val h
        simpa using (ZMod.val_injective p) hval
      simp [AQ, CQ, D, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
        hxy, hfin, e, zmodFinEquiv6]
  rw [hC_reidx, Matrix.det_reindex_self]
  have hmap_det : Matrix.det (AQ.map (Rat.cast : ℚ → ℂ)) = ((Matrix.det AQ : ℚ) : ℂ) :=
    (RingHom.map_det (Rat.castHom ℂ) AQ).symm
  rw [hmap_det, hAQ_det]


private def natAllBool : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && natAllBool n f

private theorem natAllBool_true {n : ℕ} {f : ℕ → Bool} (h : natAllBool n f = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
      simp only [natAllBool, Bool.and_eq_true] at h
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih h.2 i hlt
      · exact h.1

private def natSumZ : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => natSumZ n f + f n

private theorem natSumZ_eq_fin {p : ℕ} (f : ℕ → ℤ) :
    natSumZ p f = ∑ i : Fin p, f i.val := by
  induction p with
  | zero => simp [natSumZ]
  | succ p ih =>
      rw [natSumZ, Fin.sum_univ_castSucc, ih]
      simp

private def natProdZ : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 1
  | n + 1, f => natProdZ n f * f n

private def natProdQ : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 1
  | n + 1, f => natProdQ n f * f n

private theorem natProdQ_eq_fin {p : ℕ} (f : ℕ → ℚ) :
    natProdQ p f = ∏ i : Fin p, f i.val := by
  induction p with
  | zero => simp [natProdQ]
  | succ p ih =>
      rw [natProdQ, Fin.prod_univ_castSucc, ih]
      simp

private theorem natProdZ_cast_rat (f : ℕ → ℤ) :
    ∀ n : ℕ, ((natProdZ n f : ℤ) : ℚ) = natProdQ n (fun i => (f i : ℚ))
  | 0 => by simp [natProdZ, natProdQ]
  | n + 1 => by
      simp only [natProdZ, natProdQ, Int.cast_mul, natProdZ_cast_rat f n]

private theorem natProdQ_pos_of_nat_pos (f : ℕ → ℕ) :
    ∀ n : ℕ, (∀ i < n, 0 < f i) → 0 < natProdQ n (fun i => ((f i : ℤ) : ℚ))
  | 0, _ => by simp [natProdQ]
  | n + 1, hf => by
      rw [natProdQ]
      refine mul_pos (natProdQ_pos_of_nat_pos f n fun i hi => hf i (by omega)) ?_
      exact_mod_cast hf n (by omega)

private def arrGetZ (A : Array (Array ℤ)) (i j : ℕ) : ℤ := (A.getD i #[]).getD j 0

private def checkCZArr (p a L : ℕ) (CZ : Array (Array ℤ)) : Bool :=
  natAllBool p fun i => natAllBool p fun j => arrGetZ CZ i j == syrCentEntryInt p a L i j

private def checkC2Arr (p : ℕ) (CZ C2 : Array (Array ℤ)) : Bool :=
  natAllBool p fun i => natAllBool p fun j =>
    arrGetZ C2 i j == natSumZ p fun k => arrGetZ CZ i k * arrGetZ CZ k j

private def checkTracesArr (p : ℕ) (CZ C2 : Array (Array ℤ)) (t1 t2 t3 t4 : ℤ) : Bool :=
  (natSumZ p fun i => arrGetZ CZ i i) == t1 &&
  (natSumZ p fun i => arrGetZ C2 i i) == t2 &&
  (natSumZ p fun i => natSumZ p fun j => arrGetZ C2 i j * arrGetZ CZ j i) == t3 &&
  (natSumZ p fun i => natSumZ p fun j => arrGetZ C2 i j * arrGetZ C2 j i) == t4

private theorem syr_traces_1to4_of_arr {p a L : ℕ} [NeZero p]
    (hL : 0 < L) (hp : 1 < p) (hp_odd : p % 2 = 1) (CZ C2 : Array (Array ℤ))
    (t1 t2 t3 t4 : ℤ) (q1 q2 q3 q4 : ℚ)
    (hcz : checkCZArr p a L CZ = true)
    (hc2 : checkC2Arr p CZ C2 = true)
    (htr : checkTracesArr p CZ C2 t1 t2 t3 t4 = true)
    (hq1 : (t1 : ℚ) / ((p : ℚ) * ((2 ^ L - 1 : ℕ) : ℚ)) = q1)
    (hq2 : (t2 : ℚ) / ((p : ℚ) * ((2 ^ L - 1 : ℕ) : ℚ)) ^ 2 = q2)
    (hq3 : (t3 : ℚ) / ((p : ℚ) * ((2 ^ L - 1 : ℕ) : ℚ)) ^ 3 = q3)
    (hq4 : (t4 : ℚ) / ((p : ℚ) * ((2 ^ L - 1 : ℕ) : ℚ)) ^ 4 = q4) :
    Matrix.trace (syrCenteredC p a L ^ 1) = (q1 : ℂ) ∧
      Matrix.trace (syrCenteredC p a L ^ 2) = (q2 : ℂ) ∧
      Matrix.trace (syrCenteredC p a L ^ 3) = (q3 : ℂ) ∧
      Matrix.trace (syrCenteredC p a L ^ 4) = (q4 : ℂ) := by
  simp only [checkTracesArr, Bool.and_eq_true, beq_iff_eq] at htr
  refine syr_traces_1to4_of_scaled hL hp hp_odd (fun i => CZ.getD i.val #[]) (fun i => C2.getD i.val #[])
    (fun i j => beq_iff_eq.mp (natAllBool_true (natAllBool_true hcz i.val i.isLt) j.val j.isLt))
    (fun i j => by
      have h := beq_iff_eq.mp (natAllBool_true (natAllBool_true hc2 i.val i.isLt) j.val j.isLt)
      simpa [arrGetZ, natSumZ_eq_fin] using h)
    t1 t2 t3 t4
    (by simpa [arrGetZ, natSumZ_eq_fin] using htr.1.1.1)
    (by simpa [arrGetZ, natSumZ_eq_fin] using htr.1.1.2)
    (by simpa [arrGetZ, natSumZ_eq_fin] using htr.1.2)
    (by simpa [arrGetZ, natSumZ_eq_fin] using htr.2)
    q1 q2 q3 q4 hq1 hq2 hq3 hq4

private def checkLUArr (p L : ℕ) (sgn : ℤ) (CZ : Array (Array ℤ))
    (L_den U_den : Array ℕ) (U_diag : Array ℤ) (L_int U_intT : Array (Array ℤ)) : Bool :=
  let D : ℤ := ((p * (2 ^ L - 1) : ℕ) : ℤ)
  natAllBool p (fun i => 0 < L_den.getD i 0 && 0 < U_den.getD i 0 &&
    arrGetZ L_int i i == (L_den.getD i 0 : ℤ) && arrGetZ U_intT i i == U_diag.getD i 0) &&
  natAllBool p (fun i => natAllBool p fun j =>
    (!(i < j) || (arrGetZ L_int i j == 0 && arrGetZ U_intT i j == 0)) &&
    (D * (natSumZ p fun k => arrGetZ L_int i k * arrGetZ U_intT j k) ==
      (L_den.getD i 0 : ℤ) * ((if i == j then D else 0) + sgn * arrGetZ CZ i j) * (U_den.getD j 0 : ℤ)))

private theorem syr_cent_lu_det_of_arr_int {p a L : ℕ} [NeZero p]
    (hL : 0 < L) (hp : 1 < p) (hp_odd : p % 2 = 1) (sgn : ℤ) (CZ : Array (Array ℤ))
    (L_den U_den : Array ℕ) (U_diag : Array ℤ) (L_int U_intT : Array (Array ℤ))
    (hcz : checkCZArr p a L CZ = true)
    (hlu : checkLUArr p L sgn CZ L_den U_den U_diag L_int U_intT = true)
    (q_num q_den : ℤ) (q_det : ℚ) (hq_ne : q_den ≠ 0)
    (hq_int : (natProdZ p (fun j => U_diag.getD j 0) * q_den ==
      q_num * natProdZ p (fun j => (U_den.getD j 0 : ℤ))) = true)
    (hq_rat : ((q_num : ℚ) / (q_den : ℚ)) = q_det) :
    Matrix.det (1 + (sgn : ℂ) • syrCenteredC p a L) = (q_det : ℂ) := by
  simp only [checkLUArr, Bool.and_eq_true] at hlu
  have hU_nat_pos : ∀ i < p, 0 < U_den.getD i 0 := fun i hi => by
    have h := natAllBool_true hlu.1 i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  have hq_prod : (natProdQ p fun j => (U_diag.getD j 0 : ℚ)) /
      (natProdQ p fun j => (U_den.getD j 0 : ℚ)) = q_det := by
    have hprod_z : natProdZ p (fun j => U_diag.getD j 0) * q_den =
        q_num * natProdZ p (fun j => (U_den.getD j 0 : ℤ)) := beq_iff_eq.mp hq_int
    have hprod_q : ((natProdZ p (fun j => U_diag.getD j 0) * q_den : ℤ) : ℚ) =
        ((q_num * natProdZ p (fun j => (U_den.getD j 0 : ℤ)) : ℤ) : ℚ) := by
      exact_mod_cast hprod_z
    rw [Int.cast_mul, Int.cast_mul, natProdZ_cast_rat, natProdZ_cast_rat] at hprod_q
    have hden_pos : 0 < natProdQ p (fun j => ((U_den.getD j 0 : ℤ) : ℚ)) :=
      natProdQ_pos_of_nat_pos (fun j => U_den.getD j 0) p hU_nat_pos
    have hden_ne : natProdQ p (fun j => ((U_den.getD j 0 : ℤ) : ℚ)) ≠ 0 := hden_pos.ne'
    have hqden_ne : (q_den : ℚ) ≠ 0 := by exact_mod_cast hq_ne
    calc (natProdQ p fun j => (U_diag.getD j 0 : ℚ)) /
          (natProdQ p fun j => (U_den.getD j 0 : ℚ))
        = (natProdQ p fun j => (U_diag.getD j 0 : ℚ)) /
            (natProdQ p fun j => ((U_den.getD j 0 : ℤ) : ℚ)) := by rfl
      _ = (q_num : ℚ) / (q_den : ℚ) :=
          (div_eq_div_iff hden_ne hqden_ne).mpr (by linear_combination hprod_q)
      _ = q_det := hq_rat
  refine syr_cent_lu_det_eq hL hp hp_odd sgn (fun i => CZ.getD i.val #[])
    (fun i j => beq_iff_eq.mp (natAllBool_true (natAllBool_true hcz i.val i.isLt) j.val j.isLt))
    L_den U_den U_diag (fun i => L_int.getD i.val #[]) (fun i => U_intT.getD i.val #[])
    (fun i => by
      have h := natAllBool_true hlu.1 i.val i.isLt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1)
    (fun i => hU_nat_pos i.val i.isLt)
    (fun i => by
      have h := natAllBool_true hlu.1 i.val i.isLt
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.2)
    (fun i j hij => by
      have h := natAllBool_true (natAllBool_true hlu.2 i.val i.isLt) j.val j.isLt
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h
      have hlt : i.val < j.val := hij
      rcases h.1 with hnot | hpair
      · exact False.elim (hnot hlt)
      · exact hpair.1)
    (fun j => by
      have h := natAllBool_true hlu.1 j.val j.isLt
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.2)
    (fun i j hij => by
      have h := natAllBool_true (natAllBool_true hlu.2 i.val i.isLt) j.val j.isLt
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h
      have hlt : i.val < j.val := hij
      rcases h.1 with hnot | hpair
      · exact False.elim (hnot hlt)
      · exact hpair.2)
    (fun i j => by
      have h := natAllBool_true (natAllBool_true hlu.2 i.val i.isLt) j.val j.isLt
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have heq := h.2
      dsimp only [arrGetZ] at heq
      rw [natSumZ_eq_fin] at heq
      have hite : (if i.val = j.val then ((p * (2 ^ L - 1) : ℕ) : ℤ) else 0) =
          if i = j then ((p * (2 ^ L - 1) : ℕ) : ℤ) else 0 := by
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
        · have hij' : i.val ≠ j.val := Fin.val_injective.ne hij
          simp only [hij, hij', ↓reduceIte]
      rw [← hite]
      exact heq)
    q_det (by simpa [natProdQ_eq_fin] using hq_prod)
private def cz5_r0 : Array ℤ := #[-15, -10, -5, 25, 5]
private def cz5_r1 : Array ℤ := #[-15, 5, 25, -5, -10]
private def cz5_r2 : Array ℤ := #[-15, 25, -10, 5, -5]
private def cz5_r3 : Array ℤ := #[60, -15, -15, -15, -15]
private def cz5_r4 : Array ℤ := #[-15, -5, 5, -10, 25]
private def cz5Arr : Array (Array ℤ) := #[cz5_r0, cz5_r1, cz5_r2, cz5_r3, cz5_r4]
private def c25_r0 : Array ℤ := #[1875, -425, -475, -775, -200]
private def c25_r1 : Array ℤ := #[-375, 925, -25, -100, -425]
private def c25_r2 : Array ℤ := #[375, -25, 700, -575, -475]
private def c25_r3 : Array ℤ := #[-1125, -750, -375, 1875, 375]
private def c25_r4 : Array ℤ := #[-750, 275, 175, -425, 725]
private def c25Arr : Array (Array ℤ) := #[c25_r0, c25_r1, c25_r2, c25_r3, c25_r4]
private def l5m_r0 : Array ℤ := #[1, 0, 0, 0, 0]
private def l5m_r1 : Array ℤ := #[1, 6, 0, 0, 0]
private def l5m_r2 : Array ℤ := #[41, -96, 246, 0, 0]
private def l5m_r3 : Array ℤ := #[-2214, 1053, 1189, 3321, 0]
private def l5m_r4 : Array ℤ := #[5535, 1620, -2050, 6642, 33210]
private def l5mArr : Array (Array ℤ) := #[l5m_r0, l5m_r1, l5m_r2, l5m_r3, l5m_r4]
private def u5m_r0 : Array ℤ := #[6, 0, 0, 0, 0]
private def u5m_r1 : Array ℤ := #[6, 41, 0, 0, 0]
private def u5m_r2 : Array ℤ := #[246, -1271, 3645, 0, 0]
private def u5m_r3 : Array ℤ := #[-3690, 1353, 405, 10250, 0]
private def u5m_r4 : Array ℤ := #[-2214, 4797, 4455, 2050, 22140]
private def u5mArr : Array (Array ℤ) := #[u5m_r0, u5m_r1, u5m_r2, u5m_r3, u5m_r4]
private def lden5m : Array ℕ := #[1, 6, 246, 3321, 33210]
private def uden5m : Array ℕ := #[5, 45, 3690, 11070, 33210]
private def udiag5m : Array ℤ := #[6, 41, 3645, 10250, 22140]
private def l5p_r0 : Array ℤ := #[1, 0, 0, 0, 0]
private def l5p_r1 : Array ℤ := #[-1, 4, 0, 0, 0]
private def l5p_r2 : Array ℤ := #[-31, 36, 124, 0, 0]
private def l5p_r3 : Array ℤ := #[1457, -94, -217, 1457, 0]
private def l5p_r4 : Array ℤ := #[-33511, -12972, 14260, -17484, 134044]
private def l5pArr : Array (Array ℤ) := #[l5p_r0, l5p_r1, l5p_r2, l5p_r3, l5p_r4]
private def u5p_r0 : Array ℤ := #[4, 0, 0, 0, 0]
private def u5p_r1 : Array ℤ := #[-4, 31, 0, 0, 0]
private def u5p_r2 : Array ℤ := #[-124, 589, 1410, 0, 0]
private def u5p_r3 : Array ℤ := #[29140, 1457, 12690, 42780, 0]
private def u5p_r4 : Array ℤ := #[134044, -234577, -32430, -556140, 2622600]
private def u5pArr : Array (Array ℤ) := #[u5p_r0, u5p_r1, u5p_r2, u5p_r3, u5p_r4]
private def lden5p : Array ℕ := #[1, 4, 124, 1457, 134044]
private def uden5p : Array ℕ := #[5, 30, 1860, 87420, 2010660]
private def udiag5p : Array ℤ := #[4, 31, 1410, 42780, 2622600]
private def cz7_r0 : Array ℤ := #[-7, 0, 7, -7, 21, -7, -7]
private def cz7_r1 : Array ℤ := #[-7, 7, 21, -7, 0, -7, -7]
private def cz7_r2 : Array ℤ := #[42, -7, -7, -7, -7, -7, -7]
private def cz7_r3 : Array ℤ := #[-7, -7, -7, 0, -7, 21, 7]
private def cz7_r4 : Array ℤ := #[-7, -7, -7, 21, -7, 7, 0]
private def cz7_r5 : Array ℤ := #[-7, 21, 0, -7, 7, -7, -7]
private def cz7_r6 : Array ℤ := #[-7, -7, -7, 7, -7, 0, 21]
private def cz7Arr : Array (Array ℤ) := #[cz7_r0, cz7_r1, cz7_r2, cz7_r3, cz7_r4, cz7_r5, cz7_r6]
private def c27_r0 : Array ℤ := #[343, -245, -147, 441, -294, 49, -147]
private def c27_r1 : Array ℤ := #[1029, -147, 49, -147, -245, -245, -294]
private def c27_r2 : Array ℤ := #[-343, 0, 343, -343, 1029, -343, -343]
private def c27_r3 : Array ℤ := #[-343, 441, -147, -98, 49, -49, 147]
private def c27_r4 : Array ℤ := #[-343, 49, -245, -49, -147, 490, 245]
private def c27_r5 : Array ℤ := #[0, 49, 441, 49, -147, -147, -245]
private def c27_r6 : Array ℤ := #[-343, -147, -294, 147, -245, 245, 637]
private def c27Arr : Array (Array ℤ) := #[c27_r0, c27_r1, c27_r2, c27_r3, c27_r4, c27_r5, c27_r6]
private def l7m_r0 : Array ℤ := #[1, 0, 0, 0, 0, 0, 0]
private def l7m_r1 : Array ℤ := #[1, 8, 0, 0, 0, 0, 0]
private def l7m_r2 : Array ℤ := #[-9, 2, 12, 0, 0, 0, 0]
private def l7m_r3 : Array ℤ := #[159, 212, 264, 1272, 0, 0, 0]
private def l7m_r4 : Array ℤ := #[17967, 23956, 29832, -80984, 143736, 0, 0]
private def l7m_r5 : Array ℤ := #[53901, -215604, -73224, 106848, -47912, 431208, 0]
private def l7m_r6 : Array ℤ := #[4581585, 6108780, 7607160, -9190200, 7665920, -3018456, 36652680]
private def l7mArr : Array (Array ℤ) := #[l7m_r0, l7m_r1, l7m_r2, l7m_r3, l7m_r4, l7m_r5, l7m_r6]
private def u7m_r0 : Array ℤ := #[8, 0, 0, 0, 0, 0, 0]
private def u7m_r1 : Array ℤ := #[0, 6, 0, 0, 0, 0, 0]
private def u7m_r2 : Array ℤ := #[-48, -138, 371, 0, 0, 0, 0]
private def u7m_r3 : Array ℤ := #[2544, 2226, 4081, 16272, 0, 0, 0]
private def u7m_r4 : Array ℤ := #[-287472, 35934, -125769, 151872, 908208, 0, 0]
private def u7m_r5 : Array ℤ := #[2587248, 2263842, 4150377, -9323856, -9402624, 23476880, 0]
private def u7m_r6 : Array ℤ := #[219916080, 192426570, 352782045, -352695600, -331495920, 399106960, 760650912]
private def u7mArr : Array (Array ℤ) := #[u7m_r0, u7m_r1, u7m_r2, u7m_r3, u7m_r4, u7m_r5, u7m_r6]
private def lden7m : Array ℕ := #[1, 8, 12, 1272, 143736, 431208, 36652680]
private def uden7m : Array ℕ := #[7, 7, 336, 17808, 670768, 18110736, 1539412560]
private def udiag7m : Array ℤ := #[8, 6, 371, 16272, 908208, 23476880, 760650912]
private def cz11_r0 : Array ℤ := #[-1023, -1012, -1001, 1793, -979, -847, 4609, 385, -935, -319, -671]
private def cz11_r1 : Array ℤ := #[-1023, 1793, 4609, -319, -1012, -979, 385, -671, -1001, -847, -935]
private def cz11_r2 : Array ℤ := #[-1023, -935, -847, -1001, -671, 385, -979, -1012, -319, 4609, 1793]
private def cz11_r3 : Array ℤ := #[-1023, -671, -319, -935, 385, 4609, -847, -979, 1793, -1001, -1012]
private def cz11_r4 : Array ℤ := #[-1023, 4609, -1012, 385, -1001, -935, 1793, -319, -979, -671, -847]
private def cz11_r5 : Array ℤ := #[-1023, -319, 385, -847, 1793, -1012, -671, -935, 4609, -979, -1001]
private def cz11_r6 : Array ℤ := #[-1023, 385, 1793, -671, 4609, -1001, -319, -847, -1012, -935, -979]
private def cz11_r7 : Array ℤ := #[10230, -1023, -1023, -1023, -1023, -1023, -1023, -1023, -1023, -1023, -1023]
private def cz11_r8 : Array ℤ := #[-1023, -979, -935, -1012, -847, -319, -1001, 4609, -671, 1793, 385]
private def cz11_r9 : Array ℤ := #[-1023, -1001, -979, 4609, -935, -671, -1012, 1793, -847, 385, -319]
private def cz11_r10 : Array ℤ := #[-1023, -847, -671, -979, -319, 1793, -935, -1001, 385, -1012, 4609]
private def cz11Arr : Array (Array ℤ) := #[cz11_r0, cz11_r1, cz11_r2, cz11_r3, cz11_r4, cz11_r5, cz11_r6, cz11_r7, cz11_r8, cz11_r9, cz11_r10]
private def c211_r0 : Array ℤ := #[4332405, -2104795, 6807097, -5199007, 25002230, 5810057, -6808307, -7860281, -1860617, -9562267, -8556515]
private def c211_r1 : Array ℤ := #[-7550763, -742819, 9902398, -7829305, -371833, 864545, -6127319, -9546779, -5076071, 21159149, 5318797]
private def c211_r2 : Array ℤ := #[-11388036, -7554635, -7558507, 21165925, -4595459, -680867, -9533227, 8788109, 1825769, -371591, 9902519]
private def c211_r3 : Array ℤ := #[-11016687, 1841257, -649891, -8049767, 6250981, -7798571, -4835281, 6063431, 22033253, 1236862, -5075587]
private def c211_r4 : Array ℤ := #[-3589707, 9035917, 29336087, -4394357, 6807097, -2603315, -1237951, -7705522, -6562435, -9546779, -9539035]
private def c211_r5 : Array ℤ := #[-10521555, 7272221, -5632187, -6568243, -7674667, -4209106, -2119799, 22648417, -7798571, 13490411, 1113079]
private def c211_r6 : Array ℤ := #[-9531291, 25561129, -742819, -1748450, -5818043, -4828505, 7024655, -6568243, -8046379, 6804193, -2106247]
private def c211_r7 : Array ℤ := #[-11511819, -11388036, -11264253, 20176629, -11016687, -9531291, 51865077, 4332405, -10521555, -3589707, -7550763]
private def c211_r8 : Array ℤ := #[51865077, -9533227, -9535163, 4827053, -8053639, -6096343, -10522523, -1361855, -4843025, -5941705, -804650]
private def c211_r9 : Array ℤ := #[20176629, -8541995, -6562435, -2847251, -1860617, 22884367, -10026907, -6189271, 7666802, -8602979, -6096343]
private def c211_r10 : Array ℤ := #[-11264253, -3845017, -4100327, -9533227, 1330637, 6189029, -7678418, -2600411, 13182829, -5075587, 23394745]
private def c211Arr : Array (Array ℤ) := #[c211_r0, c211_r1, c211_r2, c211_r3, c211_r4, c211_r5, c211_r6, c211_r7, c211_r8, c211_r9, c211_r10]
private def l11m_r0 : Array ℤ := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l11m_r1 : Array ℤ := #[1, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l11m_r2 : Array ℤ := #[2557, 2784, 30684, 0, 0, 0, 0, 0, 0, 0, 0]
private def l11m_r3 : Array ℤ := #[28917113, 21713280, 14759004, 347005356, 0, 0, 0, 0, 0, 0, 0]
private def l11m_r4 : Array ℤ := #[178158333193, -1070204144640, -244055964084, 21861337428, 2137899998316, 0, 0, 0, 0, 0, 0]
private def l11m_r5 : Array ℤ := #[3385008330667, 1016693937408, -1145796435564, 3365778450522, -5879224995369, 40620099968004, 0, 0, 0, 0, 0]
private def l11m_r6 : Array ℤ := #[97055402792403, -58301563820544, -197629482315276, 98016347374506, -413762506641297, 159594818999972, 1164664833508836, 0, 0, 0, 0]
private def l11m_r7 : Array ℤ := #[-224256801906688750, 53569047557530500, 60370272148264500, -17842993717685250, 31868071849897875, 25387562480002500, -69392355894177624, 269108162288026500, 0, 0, 0]
private def l11m_r8 : Array ℤ := #[142627326012654045, 163321396388365680, 178735030882600860, 139733572441548420, 90080416429044660, 71762176610140400, 175133088685305432, -731161799424072000, 1711527912151848540, 0, 0]
private def l11m_r9 : Array ℤ := #[13871696015780711326625, 16274965994267553375000, 18119435276780676250500, -62804266947603824337750, 6570803375896126417875, -16465203504151376051500, 26292993303957932464308, -24059417226373665213000, -7583019499672773392500, 166460352189368535919500, 0]
private def l11m_r10 : Array ℤ := #[4286354068876239799927125, 4184098457534256762072000, 4007015228239420564579500, 4211911626842518381554750, 676792747717301021041125, -6166075950424596533228500, 5492912897938519021748472, 3552378879438905750883000, -5365012444361589495102000, 4494429509112950469826500, 51436248826514877599125500]
private def l11mArr : Array (Array ℤ) := #[l11m_r0, l11m_r1, l11m_r2, l11m_r3, l11m_r4, l11m_r5, l11m_r6, l11m_r7, l11m_r8, l11m_r9, l11m_r10]
private def u11m_r0 : Array ℤ := #[12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u11m_r1 : Array ℤ := #[276, 2557, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u11m_r2 : Array ℤ := #[2792244, -13089283, 34707321, 0, 0, 0, 0, 0, 0, 0, 0]
private def u11m_r3 : Array ℤ := #[-56561873028, 14776644743, 34950272247, 386784277704, 0, 0, 0, 0, 0, 0, 0]
private def u11m_r4 : Array ℤ := #[3119231145084, 2964437839195, 1608996694239, -1740529249668, 40468458627432, 0, 0, 0, 0, 0, 0]
private def u11m_r5 : Array ℤ := #[3127747697536308, 3354543255690997, -1986711297291171, -17405872673096556, 4822491319768980, 47031004921560759, 0, 0, 0, 0, 0]
private def u11m_r6 : Array ℤ := #[-902050559989464828, -179405441525351, 266792169241757313, 229605397028453556, -247727669487824988, 159145319684069235, 2256108052389555500, 0, 0, 0, 0]
private def u11m_r7 : Array ℤ := #[-9418785680080927500, 17200496706243027125, 23982225867070799625, 22639208994535815000, 19705610072895169500, 24881301846128734875, 28122649211181436000, 287743664709956824776, 0, 0, 0]
private def u11m_r8 : Array ℤ := #[242466454221511876500, 239376195491237705525, 40799391660276002325, -501884485849833223500, 363289231325742192900, -1126095654961521839925, 586745496508660445500, 591774706667647054728, 3306688377417858420900, 0, 0]
private def u11m_r9 : Array ℤ := #[87770003881667046212100, 225730326074977029769625, -1295920207239144765569775, 309096075671184510848700, 139204191941253785223900, 214380538995220832735325, 35404946263261918446000, 593311149254683239282936, -178561172380564354728600, 3306269717218015694873100, 0]
private def u11m_r10 : Array ℤ := #[95079126618709319198383500, 124564047031888302064548875, -273289017401182830794806125, 139304043598770684508446000, 141827462273143116483354000, 132074440472569694335632000, 111224638686037316798109000, 269363261761626190634452944, 33491242115947209373015500, 137761238217417320619712500, 908207681545194731976792000]
private def u11mArr : Array (Array ℤ) := #[u11m_r0, u11m_r1, u11m_r2, u11m_r3, u11m_r4, u11m_r5, u11m_r6, u11m_r7, u11m_r8, u11m_r9, u11m_r10]
private def lden11m : Array ℕ := #[1, 12, 30684, 347005356, 2137899998316, 40620099968004, 1164664833508836, 269108162288026500, 1711527912151848540, 166460352189368535919500, 51436248826514877599125500]
private def uden11m : Array ℕ := #[11, 3069, 31389732, 354986479188, 35853634397988, 41554362267268092, 2202381200165208876, 275297650020651109500, 2918155090218901760700, 3096162550722254768102700, 1594523713621961205572890500]
private def udiag11m : Array ℤ := #[12, 2557, 34707321, 386784277704, 40468458627432, 47031004921560759, 2256108052389555500, 287743664709956824776, 3306688377417858420900, 3306269717218015694873100, 908207681545194731976792000]
private def l11p_r0 : Array ℤ := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l11p_r1 : Array ℤ := #[-1, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l11p_r2 : Array ℤ := #[-2942, -2355, 29420, 0, 0, 0, 0, 0, 0, 0, 0]
private def l11p_r3 : Array ℤ := #[-6563602, -3915405, -923788, 65636020, 0, 0, 0, 0, 0, 0, 0]
private def l11p_r4 : Array ℤ := #[-34084785186, 118694297835, -85708491660, 13127204000, 340847851860, 0, 0, 0, 0, 0, 0]
private def l11p_r5 : Array ℤ := #[-261316686426, -84825776865, 105651121092, -159265802530, 432234594750, 2613166864260, 0, 0, 0, 0, 0]
private def l11p_r6 : Array ℤ := #[-464882385151854, 101920169416365, 694718902777356, -161585346658790, 2104713256027770, -261839319798852, 4648823851518540, 0, 0, 0, 0]
private def l11p_r7 : Array ℤ := #[17045687455567980, -14484778599225, -29033443447404, -4583921149951990, 16111235780310, 1661451492296508, -9162899185601760, 17045687455567980, 0, 0, 0]
private def l11p_r8 : Array ℤ := #[-131251793407873446, -109525204900179915, -81069014485006548, -112219904242433680, -136462167059225700, -22133523340282200, -42445782992125800, 615917506727856344, 1312517934078734460, 0, 0]
private def l11p_r9 : Array ℤ := #[-393755380223620338, -335267582413381695, -256620494327720292, 1774666796482540730, -487542105947960910, -1100921450945636628, -97625300881889340, 784101622956127080, -198866353648293100, 3937553802236203380, 0]
private def l11p_r10 : Array ℤ := #[-6168834290170051962, -4518639665301312705, -2549379298761446844, -4971417582199435290, -3090247801313920170, 11505448102745493204, -1595961440503930080, -6569407945375899492, -3738687448587910280, -3937553802236203380, 61688342901700519620]
private def l11pArr : Array (Array ℤ) := #[l11p_r0, l11p_r1, l11p_r2, l11p_r3, l11p_r4, l11p_r5, l11p_r6, l11p_r7, l11p_r8, l11p_r9, l11p_r10]
private def u11p_r0 : Array ℤ := #[10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u11p_r1 : Array ℤ := #[-460, 5884, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u11p_r2 : Array ℤ := #[-5354440, 24118516, 57057825, 0, 0, 0, 0, 0, 0, 0, 0]
private def u11p_r3 : Array ℤ := #[21397342520, -1667154908, -9939473115, 125033564304, 0, 0, 0, 0, 0, 0, 0]
private def u11p_r4 : Array ℤ := #[-293096220440, -332285490364, -256794447195, 62516782152, 3088699829160, 0, 0, 0, 0, 0, 0]
private def u11p_r5 : Array ℤ := #[-134142565698680, -168462157182628, 34074647800875, 706960611502200, -121488859946960, 1664827697298700, 0, 0, 0, 0, 0]
private def u11p_r6 : Array ℤ := #[432857154174726280, 79443234262616828, -42298450465456845, -32117100756712488, 174612437875292560, -46282209984903860, 991961277473333112, 0, 0, 0, 0]
private def u11p_r7 : Array ℤ := #[36157518845144200, -59401638102736900, -96181826854573845, -93224858833643328, -26252918981250280, -83574350404394740, -56316881725040112, 877212848503933200, 0, 0, 0]
private def u11p_r8 : Array ℤ := #[-1844033461102354200, -2158603875055108740, -986335204802786685, 3209152076495935416, -1735134784760774320, 9357996486515992700, -561386637448975800, -526327709102359920, 20925285920455252248, 0, 0]
private def u11p_r9 : Array ℤ := #[-1887422483716527240, -5200174360308638844, 26664997056800384205, -6046257384049068648, 4589987090721851280, -8355770212742175300, -12350506023877467600, -11579209600251918240, 16486588907025350256, 73754106940325139160, 0]
private def u11p_r10 : Array ℤ := #[-26656355964607308360, -39809738170093865436, 65376969989797601685, -44323304377046775696, -4304257646925918000, -48356585295738040200, -52770343920203725200, -49474804655621832480, 29802679947315056232, 1505185855925002840, 627758577613657567440]
private def u11pArr : Array (Array ℤ) := #[u11p_r0, u11p_r1, u11p_r2, u11p_r3, u11p_r4, u11p_r5, u11p_r6, u11p_r7, u11p_r8, u11p_r9, u11p_r10]
private def lden11p : Array ℕ := #[1, 10, 29420, 65636020, 340847851860, 2613166864260, 4648823851518540, 17045687455567980, 1312517934078734460, 3937553802236203380, 61688342901700519620]
private def uden11p : Array ℕ := #[11, 5115, 60193320, 134291296920, 3368959927080, 1782179801425320, 1056832622245214760, 1056832622245214760, 22193485067149509960, 66580455201448529880, 447040199209725843480]
private def udiag11p : Array ℤ := #[10, 5884, 57057825, 125033564304, 3088699829160, 1664827697298700, 991961277473333112, 877212848503933200, 20925285920455252248, 73754106940325139160, 627758577613657567440]
private def cz13_r0 : Array ℤ := #[-4095, -4082, -4069, -3887, -4043, 2561, -3679, 22529, -3991, -767, 9217, -2431, -3263]
private def cz13_r1 : Array ℤ := #[-4095, 9217, 22529, -4043, -4082, -2431, -3991, 2561, -4069, -3263, -767, -3679, -3887]
private def cz13_r2 : Array ℤ := #[-4095, -4069, -4043, -3679, -3991, 9217, -3263, -4082, -3887, 2561, 22529, -767, -2431]
private def cz13_r3 : Array ℤ := #[-4095, -4043, -3991, -3263, -3887, 22529, -2431, -4069, -3679, 9217, -4082, 2561, -767]
private def cz13_r4 : Array ℤ := #[49140, -4095, -4095, -4095, -4095, -4095, -4095, -4095, -4095, -4095, -4095, -4095, -4095]
private def cz13_r5 : Array ℤ := #[-4095, -767, 2561, -4082, 9217, -3679, -4069, -2431, 22529, -3887, -3263, -3991, -4043]
private def cz13_r6 : Array ℤ := #[-4095, -2431, -767, 22529, 2561, -3887, -4082, -3263, 9217, -3991, -3679, -4043, -4069]
private def cz13_r7 : Array ℤ := #[-4095, -3887, -3679, -767, -3263, -4069, 2561, -3991, -2431, -4082, -4043, 22529, 9217]
private def cz13_r8 : Array ℤ := #[-4095, -3263, -2431, 9217, -767, -3991, 22529, -3679, 2561, -4043, -3887, -4069, -4082]
private def cz13_r9 : Array ℤ := #[-4095, 22529, -4082, -3991, -4069, -767, -3887, 9217, -4043, -2431, 2561, -3263, -3679]
private def cz13_r10 : Array ℤ := #[-4095, -3991, -3887, -2431, -3679, -4082, -767, -4043, -3263, 22529, -4069, 9217, 2561]
private def cz13_r11 : Array ℤ := #[-4095, 2561, 9217, -4069, 22529, -3263, -4043, -767, -4082, -3679, -2431, -3887, -3991]
private def cz13_r12 : Array ℤ := #[-4095, -3679, -3263, 2561, -2431, -4043, 9217, -3887, -767, -4069, -3991, -4082, 22529]
private def cz13Arr : Array (Array ℤ) := #[cz13_r0, cz13_r1, cz13_r2, cz13_r3, cz13_r4, cz13_r5, cz13_r6, cz13_r7, cz13_r8, cz13_r9, cz13_r10, cz13_r11, cz13_r12]
private def c213_r0 : Array ℤ := #[-215229105, -87934249, -135037253, -88583209, -52769236, -195856973, 18685147, -152965787, 23875813, 147405011, -184789501, 673368163, 249831179]
private def c213_r1 : Array ℤ := #[-217305270, -7623421, 158458963, -173878861, -173749069, 164015683, -135296837, -112810373, -151646573, 61592219, 543260471, 98963527, -53980459]
private def c213_r2 : Array ℤ := #[-212460885, 31055947, -74222941, -136335173, 68167333, -175100731, -98964541, -93470689, 177165911, 512115292, -154349897, 147405011, 8995363]
private def c213_r3 : Array ℤ := #[-206924445, 274572779, 58478563, -143256061, 332186231, -132896192, -157097837, 28287727, 528037627, -175100731, -92086579, -195856973, -118344109]
private def c213_r4 : Array ℤ := #[-217997325, -217305270, -216613215, -206924445, -215229105, 136334835, -195851565, 1199331315, -212460885, -40831245, 490666995, -129414285, -173705805]
private def c213_r5 : Array ℤ := #[490666995, -143258089, -79591733, 147364451, -118352221, -119725853, 511342117, -180627707, -24243557, -146715829, -22146436, -138065057, -176647081]
private def c213_r6 : Array ℤ := #[136334835, -179243597, -146026309, -13170677, -162638333, 539802731, 190963916, -198620461, -110047561, 171975583, -119725853, -865111, -108739163]
private def c213_r7 : Array ℤ := #[-173705805, -19377709, 178549852, 74047181, 564024149, -99050393, 11759527, -118687517, -71283017, -157139749, -157269541, -184800317, 152933339]
private def c213_r8 : Array ℤ := #[-40831245, -154328941, -93428777, 593080319, -13151749, 166439143, -13170677, -186163133, 190309717, -20242651, -157788709, -108047108, -162676189]
private def c213_r9 : Array ℤ := #[-216613215, 201366373, 532147031, -151906157, -135037253, -162635629, -96887869, -8315476, -96368701, -13150397, -112810373, 238758299, 21453367]
private def c213_r10 : Array ℤ := #[-195851565, 589976803, -19377709, -69206852, 173705467, -69940819, -97582459, 185989739, -143256061, -143277017, -10467353, -179253061, -21459113]
private def c213_r11 : Array ℤ := #[1199331315, -112810373, -29769181, -195938093, -195873197, -26990821, -176647081, -165403849, -184821949, -78202553, 162631573, -59516899, -135988892]
private def c213_r12 : Array ℤ := #[-129414285, -175090253, -133567291, 364707577, -71283017, -24394981, 238748159, -196543789, 74739236, -118427933, -185124797, -162676189, 518327563]
private def c213Arr : Array (Array ℤ) := #[c213_r0, c213_r1, c213_r2, c213_r3, c213_r4, c213_r5, c213_r6, c213_r7, c213_r8, c213_r9, c213_r10, c213_r11, c213_r12]
private def l13m_r0 : Array ℤ := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l13m_r1 : Array ℤ := #[1, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l13m_r2 : Array ℤ := #[23545, 28476, 329630, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l13m_r3 : Array ℤ := #[245588477, 294977368, 329959630, 3438238678, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l13m_r4 : Array ℤ := #[-401330865574320, 81314457176568, 91690298770840, 51960382021275, 468219343170040, 0, 0, 0, 0, 0, 0, 0, 0]
private def l13m_r5 : Array ℤ := #[506036416190720195, 77028435575601664, -312841564834644230, 496820890326768175, -1150414926168788280, 7084509826670082730, 0, 0, 0, 0, 0, 0, 0]
private def l13m_r6 : Array ℤ := #[4121344586699476439060, 2823064153505591675904, 1558829661136154626520, -23944079919092071314975, -1856147427329351300760, -4513476805936721797440, 57698824213792670146840, 0, 0, 0, 0, 0, 0]
private def l13m_r7 : Array ℤ := #[331986670492402925595600180, 382168898578300653868895616, 415026306114004677448697880, -7935207904631895453177255, 185918679009128839616960040, 361775595145982977067015600, -318105157655481749053558288, 4647813386893640958338402520, 0, 0, 0, 0, 0]
private def l13m_r8 : Array ℤ := #[1938470169005140682552709451020, 1844201817189006213173951654400, 1698990881161677767328520871400, -4853079211850254358981553801465, 246172227400715616973714535640, 297271905782455531142907802880, -10773902315259378655256222425792, 3942673698767777144373347737680, 27138582366071969555737932314280, 0, 0, 0, 0]
private def l13m_r9 : Array ℤ := #[11468958754918914848323105466959830, -83798169994742440398671500517818368, -22108417530477981810467568213052740, 17621164930912649094688231435247505, 16018604852218259338738145024751720, 7752142858617931519867871558504080, 13690707340161024994961253413898136, -18428116293654608512924708938348540, 25989715712574922844545026512975480, 160565422568864807876523476537437620, 0, 0, 0]
private def l13m_r10 : Array ℤ := #[24260670752905144542486142431109027060, 28735680015163247865825166282385582784, 31839891671684189276839424478739256920, 9446483086156522906192742711187811425, 15337339265199290195208512163955745640, 30223745829689661250366046618422291960, -4647394364628613514160803031866686216, 33056670065099046066110592427111392240, 26407288033247550216109314164851201600, -139959526672527157532369630381799792100, 339649390540672023594805994035526378840, 0, 0]
private def l13m_r11 : Array ℤ := #[38110959997997886797872836481121638455780, -34807308719343663525226480173711603879936, -99512478871922156507980885592893649102280, 44244031582343045331984917634622745128995, -200125516593752794719018516157678773428040, 52473115913363106717340296297741141176960, 56451892023799355137769525041379576219792, -37099280121359819927917315046873675797680, 115836963347248541922783270250994747629560, 51118892452404351154033026178270940204160, -34644237835148546406670211391623690641680, 533553439971970415170219710735702938380920, 0]
private def l13m_r12 : Array ℤ := #[27274743705233820985010993308322719254853220, 29581136345587209712178412619296197022379776, 30699710562856130221887817176100325306279480, -23195949788674217780724395579405167649440635, 11337475044797390551375618684645225303002120, 21208953715691933128318589965519867774368160, -67953331142052439861713583328101372150887072, 45011034482554050181806119458639788104087280, -7809248007549411433889735935823322305031920, 18171701289903655077943031784996605264657960, 52581122149601435972711915936639838708220400, 52618532103902415705596429568268608827946920, 381846411873273493790153906316518069567945080]
private def l13mArr : Array (Array ℤ) := #[l13m_r0, l13m_r1, l13m_r2, l13m_r3, l13m_r4, l13m_r5, l13m_r6, l13m_r7, l13m_r8, l13m_r9, l13m_r10, l13m_r11, l13m_r12]
private def u13m_r0 : Array ℤ := #[14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u13m_r1 : Array ℤ := #[2198, 23545, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u13m_r2 : Array ℤ := #[20634838, -115723675, 298993149, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u13m_r3 : Array ℤ := #[1028033364722, 995861274235, 813560358429, 14705640789840, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u13m_r4 : Array ℤ := #[29123243145176488, 27323943097851620, 24307981557399540, 21242298120923880, 426069433693846215, 0, 0, 0, 0, 0, 0, 0, 0]
private def u13m_r5 : Array ℤ := #[-101501704425745912568, 103599455387409261740, -367002692499998505132, -859323479858926041960, 224538591556656955305, 2342349372854759191560, 0, 0, 0, 0, 0, 0, 0]
private def u13m_r6 : Array ℤ := #[35923287955507316433422584, 36403836734316475386216980, 26150495385290630573815596, 15538545716378131263496680, 57609141691584761790192135, 46189568066447281418102160, 566528130830898772883146800, 0, 0, 0, 0, 0, 0]
private def u13m_r7 : Array ℤ := #[-134244343324777996346674192786, -5671438954245216645591503075, 34402381343992196082851680377, 31020030384503366567093733000, -99859983939718747048617780285, 7264305857715422560572708180, 38608892116125751371986454420, 354102354919865723207805466698, 0, 0, 0, 0, 0]
private def u13m_r8 : Array ℤ := #[555436319092272976907436348032264, 526617729246396552093486067527100, 455795055431330757150383768244852, 383418791422271223359072602790520, 822735180128081048411033915614605, -3053972297030425367845251100537440, -1413821144880899505361170286206480, 323346036092540243249184649019088, 6434716369432157054822143091241720, 0, 0, 0, 0]
private def u13m_r9 : Array ℤ := #[1263114657541736488628651348761175944, 5283366999765980106794177251779495020, -4764159191529706385058162513204063852, -15265078765975730655923599619931992040, 9535856408455832294040007210538213625, 8662144142245908281173756634219335200, 1002062441621004928595300507054376960, 5609936164223739824953248669066233064, 3178749886499485585082138687073409680, 94032908257520624465189253482665800480, 0, 0, 0]
private def u13m_r10 : Array ℤ := #[-12040570894666823236435872488559410129878, 1862006480285469843635811431587617826855, -28731433496185103447607042646178566089255, 8790076471256332680961647226845596223360, -643445792470518960251916759959283836430, 3112743308164926305954396715268556360670, 10221737565382102458711981417231061919640, 9052108474426425686104604370084309934116, 11896512203427997872497917909945146924960, -8278813964505878312289370525369701517260, 72684675205762436797140709097228993102790, 0, 0]
private def u13m_r11 : Array ℤ := #[126381024814694059006652708816263502671160584, 182233907057093228705161946440563301216054700, 15104230518912612225024377094364523748887892, -159250524823058428872879352067912862448696680, 304281230727404584831642139291399248159344105, 257717974695680402873254323954648805789997280, 155695072257427748573237100766998921201103200, -1218428843188035558132607559473652579518643520, 393941173162164855577343836838790356973050640, 15592223404234544880069464714984034149592000, -440759870447743416737861259965596614175318560, 2860451425319449212854194440030533240207998680, 0]
private def u13m_r12 : Array ℤ := #[19168689876038329388265726097089207092310843016, 21465223296019017115203651733649980053569484140, 11057530937668534735708993884899662726593433620, 233861067275980838401459281760510491439988760, 34567496041692509533421081522141790059762468985, 28233379090188669713775579089419219562904471360, 24603034172132864529700750940725466035449883920, -60163476623453290277787090839290458500286210912, 38386648991108226553585999540131293909508223080, 12914882723493431178712736928774125645765557680, -14816916410045084265970727830888324701989947080, 18388616305625030654062678543053427972765705800, 185029930340999676336050153046612950595242484960]
private def u13mArr : Array (Array ℤ) := #[u13m_r0, u13m_r1, u13m_r2, u13m_r3, u13m_r4, u13m_r5, u13m_r6, u13m_r7, u13m_r8, u13m_r9, u13m_r10, u13m_r11, u13m_r12]
private def lden13m : Array ℕ := #[1, 14, 329630, 3438238678, 468219343170040, 7084509826670082730, 57698824213792670146840, 4647813386893640958338402520, 27138582366071969555737932314280, 160565422568864807876523476537437620, 339649390540672023594805994035526378840, 533553439971970415170219710735702938380920, 381846411873273493790153906316518069567945080]
private def uden13m : Array ℕ := #[13, 28665, 269966970, 14079587386410, 383471642056262760, 2109895835651926456680, 519808707342058165352881560, 317213263655490995406595971990, 7408832985937647688716455521798440, 87668720722600185100581818189440940520, 69543212713202596831036527278774026067490, 2767541693134610543487929639586091141381832040, 312732211324210991414136049273228298976147020520]
private def udiag13m : Array ℤ := #[14, 23545, 298993149, 14705640789840, 426069433693846215, 2342349372854759191560, 566528130830898772883146800, 354102354919865723207805466698, 6434716369432157054822143091241720, 94032908257520624465189253482665800480, 72684675205762436797140709097228993102790, 2860451425319449212854194440030533240207998680, 185029930340999676336050153046612950595242484960]
private def l13p_r0 : Array ℤ := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l13p_r1 : Array ℤ := #[-1, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l13p_r2 : Array ℤ := #[-28667, -24420, 344004, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l13p_r3 : Array ℤ := #[-1556933437, -1318453836, -1024099908, 18683201244, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l13p_r4 : Array ℤ := #[77996137459952, -16324583136, -33030346736, -334740688955, 77996137459952, 0, 0, 0, 0, 0, 0, 0, 0]
private def l13p_r5 : Array ℤ := #[-162573199018087450, -34775137139530200, 101259895350552600, -169245398339015025, 316586321949945168, 1950878388217049400, 0, 0, 0, 0, 0, 0, 0]
private def l13p_r6 : Array ℤ := #[-5328174024618798086300, -2852646420268926397200, -147157316877394950000, 28646805968357295523875, 5006406633746766321808, -16603275669319235093600, 63938088295425577035600, 0, 0, 0, 0, 0, 0]
private def l13p_r7 : Array ℤ := #[-4819866222670164748866980, -3936327763810440475127280, -2876424739172274122006160, -1887691138789297196837475, -4665225837115229927838864, -3670710347160777205459200, 1588222113258371333564304, 57838394672041976986403760, 0, 0, 0, 0, 0]
private def l13p_r8 : Array ℤ := #[-100903899371599899017530226300, -70242376804676024166945728400, -35604616515205767980187241200, 209921039454410361617833762875, -15176430562157274167074411248, -178667696598910274601370418400, 537934013877407482871966137680, -55524858885160297906947609600, 1210846792459198788210362715600, 0, 0, 0, 0]
private def l13p_r9 : Array ℤ := #[-102553678126325557366466845500005, 439635351180814190388943509163380, -301344780704167536024004546770540, -95511506041636961124438620721180, -100370376433081445050718975625792, 88616591338791108336435621668400, -89788318677923768996508668622600, 166064948100426863851121378669700, -102921977359031896997880830826000, 1230644137515906688397602146000060, 0, 0, 0]
private def l13p_r10 : Array ℤ := #[-3447854658607065238660615345710168100, -2885099157591177344856135658174748400, -2197800229805685746210353395601002000, -2770892457591832611555341221221082875, -3807010493209792214345981993716078864, -2045947318013980739655569879885621200, -1738029763790428641199691131598316000, -3557375716547055608075915522681616000, -2320394142261261005799046486412904000, 16954174067844141143824298898060826600, 41374255903284782863927384148522017200, 0, 0]
private def l13p_r11 : Array ℤ := #[-714691015662693094470936123803636273300, 306648742200129942512035243408264770000, 1374929131860964174526362798687174465200, -619220074333749821790492484780681667325, 3670018727985912101550663772657137439888, 2442344350833637230144164455544250400, -634452214479072587424210197721945691920, 2212179499161333294564922895747582064000, -323609785416413009372287897057542591600, -258496215064198335180445665242481174400, 200960671530240373910504437292821226400, 8576292187952317133651233485643635279600, 0]
private def l13p_r12 : Array ℤ := #[-55031208206027368274262081532879993044100, -42731876187468839354835662431433656998000, -28367249819298893450797098830706639267600, 23793835231207138231006800662771092489125, -38269378732059571964518326683974596662032, -60421156895273351436536484465709210645600, 109882345246578458624478379557759405965040, -45423419049446043648399750126017018380800, -29628648723705589530846864775709088595200, -49695047029595208233390743466336602879800, -36864462009826741531759299276333117325200, -36020427189399731961335180639703268174320, 660374498472328419291144978394559916529200]
private def l13pArr : Array (Array ℤ) := #[l13p_r0, l13p_r1, l13p_r2, l13p_r3, l13p_r4, l13p_r5, l13p_r6, l13p_r7, l13p_r8, l13p_r9, l13p_r10, l13p_r11, l13p_r12]
private def u13p_r0 : Array ℤ := #[12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u13p_r1 : Array ℤ := #[-1884, 28667, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u13p_r2 : Array ℤ := #[-107673252, 587186161, 1334421270, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u13p_r3 : Array ℤ := #[-5586277171956, -6275998684547, -6198386799150, 70570053852480, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u13p_r4 : Array ℤ := #[-72770396250135216, -79536561174786052, -83544747635414520, -86218963294267440, 956824536859088625, 0, 0, 0, 0, 0, 0, 0, 0]
private def u13p_r5 : Array ℤ := #[153729216991503492720, -133114935356010004060, 556630376296727514600, 1386276991114742017200, -393382461253999970025, 3140347485094665522768, 0, 0, 0, 0, 0, 0, 0]
private def u13p_r6 : Array ℤ := #[-516985113931583951459280, -603910467304650628810060, -544479648506067589169400, -457156566094245113350800, -60776665333357364916525, -627172254880334628689952, 6882581900926457260236000, 0, 0, 0, 0, 0, 0]
private def u13p_r7 : Array ℤ := #[7159566997617767579816979720, 1410499422448547498293429790, -600474089521044864765139500, -629847562240782652850319600, -8463593107766776548341702475, 1199205839996307820893211632, 877529192368123300680090000, 15660963378037393126311346200, 0, 0, 0, 0, 0]
private def u13p_r8 : Array ℤ := #[-10620856150999257942302324391120, -11713501232766011134520723127340, -12060675231053508675041150251800, -12163335151419740790681736611600, -336526267394790496811180135925, 58485751745536885252815353601216, 43756295244481509831406587628800, -6665306013692714514558108942720, 137554682674335880145707619853840, 0, 0, 0, 0]
private def u13p_r9 : Array ℤ := #[-8298057612964399384623831613028976, -35993410917250947048276535146344612, 24460484986750914709668598973362200, 97826590099564065213657781019058000, -35582457829493177137423962080709975, -30394511639853134065947134501269248, -94355942505295999576693041965337120, -45102468238294667642326234422504432, -27841067773285582141491222258417216, 571549715041194816165238818758546880, 0, 0, 0]
private def u13p_r10 : Array ℤ := #[419062106220413015007493076590030145640, 49255066551529503409437362081573830, 1059233702686976863293506762945688546300, -92606998036696213645257951414018927600, -605195122814314388853060787485959499075, -78236422789470712496187485054220209016, -61345596856173208594913263724698813200, -151334825295768912390944474436506422320, -93416686316525680268073541625619236160, 367935129057769162906372489575814554000, 2089227632936629307691957235199921860200, 0, 0]
private def u13p_r11 : Array ℤ := #[-320753327829416660798556132363071959457040, -512147581823885871497872826317685753446780, -164285792163325128357158807363505182112600, 266029600855739601290179907979867364138800, -218588110182718490795786122452351326280225, -495364579494641471266769632641484465231488, -814113969496428798835644770459931618583200, 2884755998600628721604767887128232199274880, -226136362335935360481408301479636997188960, -743622377417213731502666168330057532182400, 1624026280002739848512548090828739259328800, 5768605629315480850803075534907682248110000, 0]
private def u13p_r12 : Array ℤ := #[-4735828546187269521202211130772415401395120, -6036137380083973337282632314420751237037140, -4351429568865880114927609007266473201683400, -2172337970624141022300025237889077353154800, -1219971229441843225409964753981981327751275, -6134770183469352370347987185196071217373632, -7103851625721733920341919618685117598448000, 11991863598834008929926796740097011758613600, -3635293005800978680735992502272799502288400, -6910297538842676674066132915550413814397600, 5469597943028095527537544041753395430003600, -8999024781732150127252797834455984307051600, 109574139510153984626381619505977341786281440]
private def u13pArr : Array (Array ℤ) := #[u13p_r0, u13p_r1, u13p_r2, u13p_r3, u13p_r4, u13p_r5, u13p_r6, u13p_r7, u13p_r8, u13p_r9, u13p_r10, u13p_r11, u13p_r12]
private def lden13p : Array ℕ := #[1, 12, 344004, 18683201244, 77996137459952, 1950878388217049400, 63938088295425577035600, 57838394672041976986403760, 1210846792459198788210362715600, 1230644137515906688397602146000060, 41374255903284782863927384148522017200, 8576292187952317133651233485643635279600, 660374498472328419291144978394559916529200]
private def uden13p : Array ℕ := #[13, 24570, 1408696380, 76507709094180, 958182548695510320, 3195538799899526917200, 7480756330564792513165200, 16917730441572278268523099800, 141669074717726258220612437725200, 575941456357444330170077804328028080, 2420393970342159797539751972688538006200, 7023983301932947732460360224742137293992400, 77263816321262425057063962472163510233916400]
private def udiag13p : Array ℤ := #[12, 28667, 1334421270, 70570053852480, 956824536859088625, 3140347485094665522768, 6882581900926457260236000, 15660963378037393126311346200, 137554682674335880145707619853840, 571549715041194816165238818758546880, 2089227632936629307691957235199921860200, 5768605629315480850803075534907682248110000, 109574139510153984626381619505977341786281440]
private def cz17_r0 : Array ℤ := #[-255, -238, -221, -255, -187, -255, -255, -255, -119, 1921, -255, -255, -255, 833, -255, 289, 17]
private def cz17_r1 : Array ℤ := #[-255, 833, 1921, -255, -238, -255, -255, -255, -221, 289, -255, -255, -255, 17, -255, -119, -187]
private def cz17_r2 : Array ℤ := #[-255, -255, -255, 289, -255, -119, 833, -238, -255, -255, 17, -187, 1921, -255, -221, -255, -255]
private def cz17_r3 : Array ℤ := #[-255, -255, -255, -221, -255, 1921, -187, 17, -255, -255, -238, 833, -119, -255, 289, -255, -255]
private def cz17_r4 : Array ℤ := #[-255, -187, -119, -255, 17, -255, -255, -255, 289, -221, -255, -255, -255, -238, -255, 1921, 833]
private def cz17_r5 : Array ℤ := #[-255, 17, 289, -255, 833, -255, -255, -255, 1921, -119, -255, -255, -255, -187, -255, -221, -238]
private def cz17_r6 : Array ℤ := #[-255, 1921, -238, -255, -221, -255, -255, -255, -187, 833, -255, -255, -255, 289, -255, 17, -119]
private def cz17_r7 : Array ℤ := #[-255, -255, -255, -187, -255, -238, -119, 289, -255, -255, -221, 1921, 17, -255, 833, -255, -255]
private def cz17_r8 : Array ℤ := #[-255, 289, 833, -255, 1921, -255, -255, -255, -238, 17, -255, -255, -255, -119, -255, -187, -221]
private def cz17_r9 : Array ℤ := #[-255, -255, -255, -119, -255, -221, 17, 833, -255, -255, -187, -238, 289, -255, 1921, -255, -255]
private def cz17_r10 : Array ℤ := #[-255, -255, -255, 17, -255, -187, 289, 1921, -255, -255, -119, -221, 833, -255, -238, -255, -255]
private def cz17_r11 : Array ℤ := #[4080, -255, -255, -255, -255, -255, -255, -255, -255, -255, -255, -255, -255, -255, -255, -255, -255]
private def cz17_r12 : Array ℤ := #[-255, -255, -255, -238, -255, 833, -221, -119, -255, -255, 1921, 289, -187, -255, 17, -255, -255]
private def cz17_r13 : Array ℤ := #[-255, -255, -255, 1921, -255, 289, -238, -187, -255, -255, 833, 17, -221, -255, -119, -255, -255]
private def cz17_r14 : Array ℤ := #[-255, -221, -187, -255, -119, -255, -255, -255, 17, -238, -255, -255, -255, 1921, -255, 833, 289]
private def cz17_r15 : Array ℤ := #[-255, -255, -255, 833, -255, 17, 1921, -221, -255, -255, 289, -119, -238, -255, -187, -255, -255]
private def cz17_r16 : Array ℤ := #[-255, -119, 17, -255, 289, -255, -255, -255, 833, -187, -255, -255, -255, -221, -255, -238, 1921]
private def cz17Arr : Array (Array ℤ) := #[cz17_r0, cz17_r1, cz17_r2, cz17_r3, cz17_r4, cz17_r5, cz17_r6, cz17_r7, cz17_r8, cz17_r9, cz17_r10, cz17_r11, cz17_r12, cz17_r13, cz17_r14, cz17_r15, cz17_r16]
private def c217_r0 : Array ℤ := #[-1105425, -971329, -837233, 2168367, -642736, -286977, 725679, 1355121, -769607, -1038377, 531471, -696201, 198543, -1071901, 3815667, -941273, -433789]
private def c217_r1 : Array ℤ := #[-1105425, 107219, 1319863, 892143, -971329, -606033, 1710591, -453441, -984623, -499103, -106641, -855729, 3937047, -802264, 198543, -916997, -863821]
private def c217_r2 : Array ℤ := #[-810645, 1300211, -1010633, -974797, -915841, 2464592, -844169, -60401, -726257, 97393, 3676369, 716431, -582913, -430321, -194497, -767873, -936649]
private def c217_r3 : Array ℤ := #[3611055, -347089, 116467, -1078837, 1338359, -877693, -1052249, -892721, 3782143, -726257, -797351, -401999, -999073, 263279, -753712, -421073, -763249]
private def c217_r4 : Array ℤ := #[-1105425, -569041, -32657, 1377663, 745331, -484653, 3787056, -990981, 237847, -837233, 136119, -795039, -753423, -971329, -876537, -448817, 1581119]
private def c217_r5 : Array ℤ := #[-1105425, 450551, 2006527, -606033, 3939359, -980577, -401421, -942429, -448817, -327437, -855729, -1043001, 155193, -716431, -779433, 1447312, 207791]
private def c217_r6 : Array ℤ := #[-1105425, 1319863, 3745151, 531471, -837233, -696201, -189873, 124848, -863821, 107219, -286977, -900813, -453441, -499103, 1355121, -728569, -622217]
private def c217_r7 : Array ℤ := #[8327535, -767873, -1019881, -1052249, -934337, -649961, -999073, -680017, -763249, -936649, -489277, 301427, -892721, 1337203, -401999, 115889, -494768]
private def c217_r8 : Array ℤ := #[-1105425, -351713, 401999, -106641, -448817, -855729, 302583, -779433, 134096, -728569, -606033, -980577, 1415811, -916997, -453441, 3705269, 1373617]
private def c217_r9 : Array ℤ := #[-1031730, -430321, -934337, -999073, -763249, -194497, -892721, -254609, -421073, -767873, 126871, 1708279, -680017, 3779831, 301427, 1337203, 115889]
private def c217_r10 : Array ℤ := #[-958035, 97393, -1058029, -892721, -1010633, 716431, -680017, 596207, -915841, -504016, 1359167, 4521983, -254609, -767873, 1708279, -936649, -1021037]
private def c217_r11 : Array ℤ := #[-1105425, -1031730, -958035, -1105425, -810645, -1105425, -1105425, -1105425, -515865, 8327535, -1105425, -1105425, -1105425, 3611055, -1105425, 1252815, 73695]
private def c217_r12 : Array ℤ := #[1252815, -726257, -494479, -502571, 116467, -844169, 100283, 3717407, 1338359, -915841, -656608, -680017, 1305991, -421073, -892721, -763249, -934337]
private def c217_r13 : Array ℤ := #[73695, -915841, -799952, -730303, -494479, 3741683, -355181, 1895551, 116467, -1010633, -844169, 1465519, 395063, -763249, 180047, -934337, -1019881]
private def c217_r14 : Array ℤ := #[-1105425, -837233, -569041, 4852599, -180047, 384081, 1377663, -900813, -433789, -971329, 1873587, -360672, -855729, -1038377, -696201, -777121, 237847]
private def c217_r15 : Array ℤ := #[-515865, 3705847, -915841, -917864, -726257, 1318129, -730303, 395063, -347089, 1300211, -974797, 180047, -355181, 244783, -462689, -430321, -767873]
private def c217_r16 : Array ℤ := #[-1105425, -32657, 1040111, -855729, 2596087, -1043001, -753423, -1023927, 1581119, -569041, -980577, -1074213, -475116, -837233, -942429, 207791, 4267663]
private def c217Arr : Array (Array ℤ) := #[c217_r0, c217_r1, c217_r2, c217_r3, c217_r4, c217_r5, c217_r6, c217_r7, c217_r8, c217_r9, c217_r10, c217_r11, c217_r12, c217_r13, c217_r14, c217_r15, c217_r16]
private def l17m_r0 : Array ℤ := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l17m_r1 : Array ℤ := #[1, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l17m_r2 : Array ℤ := #[1847, 2304, 33246, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l17m_r3 : Array ℤ := #[7415705, 9250560, 10671966, 133482690, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l17m_r4 : Array ℤ := #[3985096047130, 3572993532240, 3090806747388, 3824345809845, 71731728848340, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l17m_r5 : Array ℤ := #[4223974659483113590, -658638171050967360, -5131892500363294668, 3697897686907450455, -14871493756566697140, 76031543870696044620, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l17m_r6 : Array ℤ := #[1224790028225712841226785, -12222701570252484618024960, -3958985052630959216299182, 1535316804482705899783920, 1873114341124104146478960, 2317327409863009395950670, 22046220508062831142082130, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l17m_r7 : Array ℤ := #[368125340463576702984804953170, 459209953669778410220352253440, 529770415242477257745006978684, 264594755222647951859538334785, 313294984609529603442357753300, 367017643891602593755289164620, 182608844468284430349866282790, 6626256128344380653726489157060, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l17m_r8 : Array ℤ := #[202335675881719371875162224850452460, -315499050643937082295867464845318400, -782834966163543891085621419882173976, 154418071420332183035682743536103310, -1594259123362581914387281754575378920, 389973202150698445505583408138016380, 124624846672038513112354005019105665, 332349815501304928258632653406079890, 3642042165870948693752920047308144280, 0, 0, 0, 0, 0, 0, 0, 0]
private def l17m_r9 : Array ℤ := #[26492012378869399078986865261894591040260, 33046884959889060897664178431729906744320, 38124744090935837578676490033182303120952, 11915948290676830173430554876845186298330, 22897077918723974015820338579597444200200, 21736430219401569413805986684059687585020, -721482979642255062719329075535956557915, -108614802243201762606532183596103789400550, 39873482303306909737950719002379264482360, 476856222819649183421763574714102638724680, 0, 0, 0, 0, 0, 0, 0]
private def l17m_r10 : Array ℤ := #[33812311731410970301891594857926566331095683460, 42178433258890566093967641880163946305817246720, 48659411502887319154253956435641270301636577592, -2980330283598276528025849526477071727594334870, 30119776831094619285511602934219750179167401800, 15806847454864928491601341224865883260923187140, -36307775579076423182567496345592858336204546185, -301859767014923929501565693996348524671669495330, 62089910789523791842144306174177882571624253800, 53057884488251086042605945904139344200340244880, 608621611165397465434048707442678193959722302280, 0, 0, 0, 0, 0, 0]
private def l17m_r11 : Array ℤ := #[-2153615563109713628576816343844701390151246534688416, 324004290524695005165556492444962858033718262494068, 365082090321680906214220578836687393193447614613276, 264954665604763350042263031224771719144018551503415, 188873352538501215011215676111816210930831439666204, 319077298872538125324468063648785488707703808428584, 272710253225658306736813229698652372294177820896934, 199745200623133332822687091832444533752174674343804, 245534642814308683127604814541566015698976809514640, -794985422961052578999569723490670809034128909263136, 191077676979332845481300552381488580627282028501264, 2422817508498427832148918386825289063920152351524468, 0, 0, 0, 0, 0]
private def l17m_r12 : Array ℤ := #[10796990777488179520133234408894729518388197580434814074930, 13468471440894837907085529008171876995325613007754094005760, 15537985731588219493730965981218866041655543118244671413436, 9938513217707100492141710923312198520443161970618371637290, 9081572459803792816575593031800773395195603604024795805400, -32207715623862161777591172738521534508593763460892698122660, 11800275142858610132844758499784532290259105979447210593115, 4540433620541270505177144838608520501532301646441006727430, -6325588046830492966756384240840571842394252392481488097240, 17067068909366634287160551318013276863815928184914455386960, -84901301643381922171554585436339677761624434548912777084060, -21791717113913004340645267070909775197851500705981129245160, 194345833994787231362398219360105131330987556447826653348740, 0, 0, 0, 0]
private def l17m_r13 : Array ℤ := #[32281728379777913160014995160934991681897540958185602775979858260, 40269140328645539751312695642010947934538134470849826094129720320, 46456743855132448876355328029858625638357158569463614654946854552, -245963082753424406889666492040193141032028405625115827642352874670, 40729245043894625511013000867659839940561332542213296798361444200, -144445903807356371969861776094694363959435008025971173072562389180, 52922145367020580471815228349279165459596714456062377353845793645, 20363041131376762410840078246522780741243601666896495114332794890, -28369142760950471958647267440159335931922118197606004892728188520, 76542783187312396883646245243706258384209542490052602551912108080, -98492626589609942976775576193418836164362256065904823393868817200, -48740695035509039465970882850467089098734970370544289949844660480, 56340079891752839223033794199617037152327968663999155499186331040, 581071110836002436880269912896829850274155737247340849967637448680, 0, 0, 0]
private def l17m_r14 : Array ℤ := #[52785242188095196258206399232436725103712990814990481079924033374831180, 56586236888158358739170909843110295454981982573730997584325709844161200, 58451603180142277101864421167475387250587286964744129235701681789414552, 51396818599969108866443778968510063245493790602908494481715806491821130, 15465612870203129393534397705565445243620160847855548705255592291932040, 64430120464307981452947587100827916456476418361245108310506647159492940, 52475006262311929696930783538356636885988498037211917306633711228463245, 41429804933824996416189320988860860965883860101765977909889760580240170, 6681859941690583458336932131263079651640475592240586518232205735497720, 64721673732041798451898077366125812950154702790308686827415796607234040, 34250961025361600681497755040198682603818288930825560087157066820261280, 68520767434648105181698963878548077086101429459569028079171626824599960, 64971416947266782828516531838267449944940272280282569372151580727238640, -389858621464309950978516372929782948274289582947095643809636961080321080, 950134359385713532647715186183861051866833834669828659438632600746961240, 0, 0]
private def l17m_r15 : Array ℤ := #[1034432391160101561072070805758062501857463481001368457723271282046566634460, 1290380199909514887227964881681957771672764407269709218513490543495013278720, 1488655132284699083405834399917829423594626150243065242521808584723552182792, -3429937238579816903104260529726465510354225326361024258705730637011065822170, 1085890362663001882137115885894640941957958014162830116199599655259531217400, -1707355791843835357318612156515752938477041473358440441676201212808401307540, -7606408914148673884167133834948148130041147094995052356457287599710521785755, 1530012828716186517654732304389216629076856711105042778627329887532992365370, 1183872085951963847525838204547606247972851905004399706074201743892201418360, 126191705145984288481441129979472508514086240053962184174289491918295182000, -719747290852426159997438935941516229075116806217750402952164566556398560800, 737462655634983909865883574030637301103226210066800226167822410249286229920, 1411684360544387556834987059367320928661720985111231709213031970366668892280, 806558957097733888885085862883664735205516881684283699645662482322616226800, 1151879555028613372746580044050234215213224885564722278126102256305566009960, 18619783040881828099297274503645125033434342658024632239018883076838199420280, 0]
private def l17m_r16 : Array ℤ := #[8279803745323684915133069143448683877367509194631153409308607995757128655544732, 4518701773300635838903158471356942798260124130042340355486235441106218562419648, 927997929114734299329982842976813884138326061664761901416905005751110310085960, 7713406657416958686379051073044324500651504301493193301528364858548441033413750, -11107047898404319067176176035194301900619231193193385514793972586600573379864776, 11276748244116462668672336042266330936253704637865231295236828271851346960092204, 7604870348346345989176967704979867196158831254562014349464830172213076078621589, 7918913016650049687015939437224587072470297906882164907373140794154703911984634, -24966962115093018775871925124874742281228023196434195702538982538931742402453320, 10965904858589845741661100474490967595631890560776332207984578161659907763610960, 7761809030650073563792049508003386543509350624605917796683527059990541674952192, 16072158471666970602466811752927566304375336045138698898961323747118183270465280, 6903801132316240739074900405640613544707517026496519076474041361305403269518000, 9568307038820834820180930955725099792133871376516797617604810651554422662746896, 16455071913729519232167563883095845458959975804530244559829420915362941891204544, -2305129140461170318693002583551266479139171621063449471190537724912569088230664, 149036467415826328472395244582076309792615165503360761367554943923628315799805176]
private def l17mArr : Array (Array ℤ) := #[l17m_r0, l17m_r1, l17m_r2, l17m_r3, l17m_r4, l17m_r5, l17m_r6, l17m_r7, l17m_r8, l17m_r9, l17m_r10, l17m_r11, l17m_r12, l17m_r13, l17m_r14, l17m_r15, l17m_r16]
private def u17m_r0 : Array ℤ := #[18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u17m_r1 : Array ℤ := #[126, 1847, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u17m_r2 : Array ℤ := #[432198, -3780809, 9214425, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u17m_r3 : Array ℤ := #[667413450, 630334925, -837163635, 11910623304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u17m_r4 : Array ℤ := #[157809803466348, 192081629471666, 193116416728950, 177676723137420, 3607843093610085, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u17m_r5 : Array ℤ := #[380157719353480223100, 359037846056064655150, 131405175938949769230, -2920362447251632457892, 491189797979545022325, 7071809496115699229400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u17m_r6 : Array ℤ := #[220462205080628311420821300, 208214304798371183008553450, -746854015121635462283230230, 194705923221810531443122692, 219643142446984200067433475, 193099294196187225308381700, 3884872791106904575722994800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u17m_r7 : Array ℤ := #[16565640320860951634316222892650, 15645326969702009876854210509725, 13456705224368747410435075051815, -4184801192886318275873590952076, 14509308058979042725877349753975, 19730644841875640326460057621700, 23720547653399870976292640874450, 257495611636726065644524427589975, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u17m_r8 : Array ℤ := #[2549429516109664085627044033115700996, 4593019842515029741566182504105270842, 5003124789039558512844935782367400690, 4603124027574627433735788986317603524, -7022877568585853684575163207288901885, -42516756709124281103027896080481881180, 12054634354502063181032689759478692140, 6774091552694334644549890831266026310, 99555073645844617362058973721691873185, 0, 0, 0, 0, 0, 0, 0, 0]
private def u17m_r9 : Array ℤ := #[-489861392532912342969629854024487256144444, -46481439901107218384040590868596873370638, 95461607139992033335244765430719789208690, 87829433816969009001343502739994745040324, 77089643561794409473014432410198799484395, 74407374567674497614602081695853640275100, -214317885204694294730242113944230981837740, 82462378351192867092081956852633892871770, 61234415146630467525533909968030133675295, 1197318989184420861089547747741006458562060, 0, 0, 0, 0, 0, 0, 0]
private def u17m_r10 : Array ℤ := #[760777013956746831792560884303347742449652877850, 718511624292483118915196390730939534535783273525, -142777840969792642191135907523380494021547379115, 629414288043318682289682667020317220677399822196, 655317321853342683302047104721428445373990333925, 812664078747916909067580407888270055865966638300, 906292312917340270616208559890589913627107205700, 452590463057705478422091420335053654275832049550, 850906801272775793944021290138273259967276471550, 426329372478896736008155266538140169700192704200, 13311704327003336286830891435314736309079039179850, 0, 0, 0, 0, 0, 0]
private def u17m_r11 : Array ℤ := #[666274814837067653840952556376954492578041896669228700, 629259547346119450849788525467123687434817346854271550, 407977588749447183309324657738922378247254710559290030, -2289739555029352086062528709769940195655789280124980212, 702413168209621887558111478710244308599334740515488825, 911001914324140569331667635450924914448325094330660300, 1055414885905474729887002939893753702754458866945020100, -5153835046289442976550670788607233938791048080317759950, 1512663530005523315324166335887016990512280941559199675, -808212425162929509219402106252181087910147283310258300, -2182498296759953662013547420457968733661205403667007000, 12574967963531955567179845095095153940998971812669717300, 0, 0, 0, 0, 0]
private def u17m_r12 : Array ℤ := #[88339015452176014255635554254593241514085252930830296976700, 83431292371499569019211356796004728096636072212450836033550, -676176892378362324457678049437608152745793829088508597109490, 84595700094202528354757481453302715115680179199332099917596, 103900747740117956318727759040888746987900420261805639613925, 54722378934300902384488603824524178223710850778869048167900, -12209920599060855359522674305514561887632501985040604449500, 26496531770580179334579224424930082032114171575140177742850, -20646451108719296844989012981857468190918656705178545451325, -58600907131638697980484019952400721102558139363067789026200, -231724036059150384756732852726272171776626464822534119114200, 233366255467226031415723565274775866837058918899524613653400, 1539336922313162985773727885900568394864989002529644379464900, 0, 0, 0, 0]
private def u17m_r13 : Array ℤ := #[-2847248443096411940713322573194466266343363112511970164841423498532, 100073357977311530796046484998898474213882376970375368605537560606, 1022851894480537586847307825828813238063805544518363258504212915550, 941074694448594233079440873875874495991954590647779296865395394780, 872449262940778068682381084448773439464309301661839451266688206385, 992142371236420737937602460303905122641748862995383721105314821360, -834427706110803112452367465667526664542467087370397907472542297640, 830288562898333131165637704572482258659085109333025206700950960940, 982010473325694456333184021093641513826163968899669548166545614110, 936183190443000395017690672230552978559183246827417184560874603920, 1056965664970882442202898797182968791278358650386263298013247755760, -1978603721313742569585468933430503165843915642965089300223161576020, 1237503122851229062258021012542030583772504012918030697681670622040, 16206944731822657270431901491556159622757194286651199489267557260820, 0, 0, 0]
private def u17m_r14 : Array ℤ := #[2375335898464283831619287965459652629667084586674571648596581501867403100, 2243372792994045840973771967378560816907802109637095445896771418430325150, 1771192082960635536383579153021051573722341343938517899387564661841824470, -3121086851858433747572089905698940498853389864629620228615911730797396588, 2221710782032007187438300439019564951591372978348027832916979710253642175, 2968713268631519240979808584087576718593102298031565779657119703664532500, 3521735098491829806682522276740012842845388666054074031566566845148597300, -8430371068120723459900911989069382119504987797516405395300727221776274150, 4254191338235167484782932671734317061233366745153419061569176353633681575, -20757850613775855499001189469866772801581002633641697785122992823917475000, -1009928264639485577072717560451045400849199472978242171924206471615572700, -3167016890443190789427429097181898522225999411121625387926370159343897000, 1108575645432307856541960891681423330552131539571555000509921111374720300, 2313001128976623570111806207869923247494497577943237020443301547073361000, 45008107834657534883782322081712337510938945007159837962014414250743196900, 0, 0]
private def u17m_r15 : Array ℤ := #[-4521947309928443966972195236599530365262626074091696400904585890089277002068, 2113197599084207474761516074620041968080246825474224135063254190466557553254, 4094724892179384155257713336877484859719405581439286535199198647089505027590, 3767350872157072246456287189645187813649684736696568981575551631967280590764, -30288979794111601514229080194699928983724673281235645730828644191490530129295, -2103778474133480697748052278328309551900557372223287278368812206930254477500, 4424338254199176009711390026301347811522978649872481340376682002552246103980, 5043601674342937275064458814292703542027323653516179167550285301748320731790, -9564355668305208934342127763852438390370571466327611090693538327407608030725, 7178719284844892359295740463008172624936838846469665000934519259464833793320, 8454729619780401842940841765401720481872873463579083715067493631159047115800, 3041301835952385485687034488333689634802944123265254383009492294863774249480, 7347752397875501429344597028940565734548253182099506062036868480071029539800, 5945612323426375663976402384482087845580673626072626575642820703666220188800, -12201469882276956678014713965410786664324939545176018818867277215562306405320, 75963038432667928567999261767859794555099393617459657787405939579876533932020, 0]
private def u17m_r16 : Array ℤ := #[-74518233707913164236197622291038154896307582751680380683777471961814157899902588, 823840472659706649055740379773144045798067164865799764226206495577834301226700834, 1064819969212830637305817946029358150027502911626272034215807757851748869720183570, 979687413766424999802662887330622417484830823299489139325826614571447154357747972, -3786402473757875853973699856160293238138668199924326845082221279552864120809124845, 338148886940767396430662484371006957734339652787800675901100080303047762765101960, 1391666303321017475453026144084590525402120267570848419087286038381567179009608160, 1062509984969068287837956881631452891425972129243912476732750212656667935749594220, -606654234291205472703566407660602006913557857399694758026899929151065162190164925, 1416446505047270455978659939148655406871961983966309503154689300688799749835128680, 1711490376560716900782612788132913619877979985532286399487669937300090357804193840, 1071444130190084362571527100714678191161133930394801168397489367829476641074456160, 1776920284696514560338044645614129812021381788941909455988449040234821267968311080, 1571342772154561942839858895860310925542407439673604166873381618174104625871311140, -1222666862221854137666197971620779286749129194000889436392310922443162150671651380, 1818732387167746435084560991666688487836374715120424946632002140734597267578400180, 9637581082177393342368169985812213072180582325450891622283934861688375181737507720]
private def u17mArr : Array (Array ℤ) := #[u17m_r0, u17m_r1, u17m_r2, u17m_r3, u17m_r4, u17m_r5, u17m_r6, u17m_r7, u17m_r8, u17m_r9, u17m_r10, u17m_r11, u17m_r12, u17m_r13, u17m_r14, u17m_r15, u17m_r16]
private def lden17m : Array ℕ := #[1, 18, 33246, 133482690, 71731728848340, 76031543870696044620, 22046220508062831142082130, 6626256128344380653726489157060, 3642042165870948693752920047308144280, 476856222819649183421763574714102638724680, 608621611165397465434048707442678193959722302280, 2422817508498427832148918386825289063920152351524468, 194345833994787231362398219360105131330987556447826653348740, 581071110836002436880269912896829850274155737247340849967637448680, 950134359385713532647715186183861051866833834669828659438632600746961240, 18619783040881828099297274503645125033434342658024632239018883076838199420280, 149036467415826328472395244582076309792615165503360761367554943923628315799805176]
private def uden17m : Array ℕ := #[17, 2295, 8477730, 11346028650, 3658318171265340, 6462681229009163792700, 3747857486370681294153962100, 281615885454636177783375789175050, 92872075229709191690699461206357679140, 1105439425627368561568633741382692480679940, 12933209237264696140473535033156911621644098923450, 11326671852230150115296193458408226373826712243376887900, 1501763262686992242345804422328085105739449299824115048603900, 14817313326318062140446882778869161181990971299807191674174754941340, 40380710273892825137527895412814094704340437973467718026141885531745852700, 67829209648926659504582928548992955478939391111375446013568788351339155031020, 19002149595517856880230393684214729498558433601678497074363255350262610264475159940]
private def udiag17m : Array ℤ := #[18, 1847, 9214425, 11910623304, 3607843093610085, 7071809496115699229400, 3884872791106904575722994800, 257495611636726065644524427589975, 99555073645844617362058973721691873185, 1197318989184420861089547747741006458562060, 13311704327003336286830891435314736309079039179850, 12574967963531955567179845095095153940998971812669717300, 1539336922313162985773727885900568394864989002529644379464900, 16206944731822657270431901491556159622757194286651199489267557260820, 45008107834657534883782322081712337510938945007159837962014414250743196900, 75963038432667928567999261767859794555099393617459657787405939579876533932020, 9637581082177393342368169985812213072180582325450891622283934861688375181737507720]
private def cz19_r0 : Array ℤ := #[-262143, -262124, -262105, -106495, -262067, 983041, 49153, -260927, -261991, -257279, 2228225, -184319, 360449, -261535, -259711, -223231, -261839, -242687, -252415]
private def cz19_r1 : Array ℤ := #[-262143, 983041, 2228225, -223231, -262124, 49153, -184319, -261839, -262105, -260927, 360449, -242687, -106495, -261991, -261535, -252415, -262067, -257279, -259711]
private def cz19_r2 : Array ℤ := #[-262143, -184319, -106495, -259711, 49153, -242687, -257279, -262124, 360449, -262067, -223231, -260927, -252415, 2228225, -262105, -261535, 983041, -261839, -261991]
private def cz19_r3 : Array ℤ := #[-262143, -262105, -262067, 49153, -261991, 2228225, 360449, -259711, -261839, -252415, -262124, -106495, 983041, -260927, -257279, -184319, -261535, -223231, -242687]
private def cz19_r4 : Array ℤ := #[-262143, -106495, 49153, -257279, 360449, -223231, -252415, -262105, 983041, -261991, -184319, -259711, -242687, -262124, -262067, -260927, 2228225, -261535, -261839]
private def cz19_r5 : Array ℤ := #[-262143, 49153, 360449, -252415, 983041, -184319, -242687, -262067, 2228225, -261839, -106495, -257279, -223231, -262105, -261991, -259711, -262124, -260927, -261535]
private def cz19_r6 : Array ℤ := #[4718574, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143]
private def cz19_r7 : Array ℤ := #[-262143, -261535, -260927, -262124, -259711, -261991, -262105, -223231, -257279, -106495, -261839, 2228225, -262067, -242687, -184319, 983041, -252415, 360449, 49153]
private def cz19_r8 : Array ℤ := #[-262143, -261839, -261535, 2228225, -260927, -262067, -262124, -242687, -259711, -184319, -261991, 983041, -262105, -252415, -223231, 360449, -257279, 49153, -106495]
private def cz19_r9 : Array ℤ := #[-262143, -242687, -223231, -261535, -184319, -257279, -260927, 983041, -106495, -262124, -252415, -261839, -259711, 360449, 2228225, -261991, 49153, -262067, -262105]
private def cz19_r10 : Array ℤ := #[-262143, -261991, -261839, 983041, -261535, -262105, 2228225, -252415, -260927, -223231, -262067, 360449, -262124, -257279, -242687, 49153, -259711, -106495, -184319]
private def cz19_r11 : Array ℤ := #[-262143, -259711, -257279, -262067, -252415, -261535, -261991, -106495, -242687, 360449, -260927, -262105, -261839, -184319, 49153, -262124, -223231, 2228225, 983041]
private def cz19_r12 : Array ℤ := #[-262143, -252415, -242687, -261839, -223231, -259711, -261535, 360449, -184319, 2228225, -257279, -261991, -260927, 49153, 983041, -262067, -106495, -262105, -262124]
private def cz19_r13 : Array ℤ := #[-262143, 2228225, -262124, -184319, -262105, 360449, -106495, -261535, -262067, -259711, 983041, -223231, 49153, -261839, -260927, -242687, -261991, -252415, -257279]
private def cz19_r14 : Array ℤ := #[-262143, -262067, -261991, 360449, -261839, -262124, 983041, -257279, -261535, -242687, -262105, 49153, 2228225, -259711, -252415, -106495, -260927, -184319, -223231]
private def cz19_r15 : Array ℤ := #[-262143, 360449, 983041, -242687, 2228225, -106495, -223231, -261991, -262124, -261535, 49153, -252415, -184319, -262067, -261839, -257279, -262105, -259711, -260927]
private def cz19_r16 : Array ℤ := #[-262143, -260927, -259711, -262105, -257279, -261839, -262067, -184319, -252415, 49153, -261535, -262124, -261991, -223231, -106495, 2228225, -242687, 983041, 360449]
private def cz19_r17 : Array ℤ := #[-262143, -223231, -184319, -260927, -106495, -252415, -259711, 2228225, 49153, -262105, -242687, -261535, -257279, 983041, -262124, -261839, 360449, -261991, -262067]
private def cz19_r18 : Array ℤ := #[-262143, -257279, -252415, -261991, -242687, -260927, -261839, 49153, -223231, 983041, -259711, -262067, -261535, -106495, 360449, -262105, -184319, -262124, 2228225]
private def cz19Arr : Array (Array ℤ) := #[cz19_r0, cz19_r1, cz19_r2, cz19_r3, cz19_r4, cz19_r5, cz19_r6, cz19_r7, cz19_r8, cz19_r9, cz19_r10, cz19_r11, cz19_r12, cz19_r13, cz19_r14, cz19_r15, cz19_r16, cz19_r17, cz19_r18]
private def c219_r0 : Array ℤ := #[244817182701, -884729752979, -466827685363, 1858793622605, 371910092182, -812808190835, 5022490272757, -823597160297, 1855670620991, 404555781013, -1095194924755, 279595038973, -1053177591811, -1064533994791, -438439054015, -512275459795, -1184907778415, -715158118259, -986182899907]
private def c219_r1 : Array ℤ := #[-918040776723, 543859428493, 2392621884533, -460037699899, -111005251331, -746375385323, 385395429487, -1184718511169, 1035197178893, -876402721931, -380900334019, -882091829231, -1024503602959, 4956719813078, -1088003133295, -1093686695635, 1825577175085, -1151220981107, -1222383986947]
private def c219_r2 : Array ℤ := #[-1281433889043, 5061999810901, -974158515523, 493039697174, -1030276254323, 292311432199, -809215067585, -1187557346579, -757920688051, -836655907151, 1878169857185, -406262882867, -506579698543, -858989401747, -1070968734595, 2244993068765, -307086109523, 472694762053, -416104132747]
private def c219_r3 : Array ℤ := #[1795294461933, -464556478411, 370490587837, -1178661775187, 2046452004959, -320145552385, -1053177591811, -389986639039, 5010944786641, 1920961998653, -885108287471, -1236104383987, -800789720714, -847634100539, 331877158549, -1269368102291, -1076268564043, -899894779603, -1054325023091]
private def c219_r4 : Array ℤ := #[-1257207681555, -974158515523, -642751568138, 1904120171071, -755081679361, -1210671597535, -1088008678255, -1072482872563, -210559814063, -379764821515, -1139909306027, 299324670893, -1257976579787, -413832844931, -842333924531, 5698741404109, 690730808501, 2202597205661, 449225623549]
private def c219_r5 : Array ℤ := #[-1208755266579, -648713486387, 8043856511, 5113711171427, -228729469679, -1117197236507, -870735794471, -1226924968403, 836088053429, -1004346825731, -977186791459, 1904214804694, -1211050132027, 284184746765, -1154246392147, 299324670893, 2590216883581, -491054609075, -896843214835]
private def c219_r6 : Array ℤ := #[-1305660096531, -1305565462908, -1305470829285, -530421456915, -1305281562039, 4896249020397, 244817182701, -1299603544659, -1304903027547, -1281433889043, 11098158137325, -918040776723, 1795294461933, -1302631820595, -1293546992787, -1111850436627, -1304145958563, -1208755266579, -1257207681555]
private def c219_r7 : Array ℤ := #[-1305470829285, -445819367617, 317116531345, -1217840105939, 1936864883285, -1090652597491, -1154246322835, 926155609805, -1022519253827, 644454972269, -875739732074, -1164845271283, -1004346687107, -186723967427, 57016757677, -1211026476419, -740135480107, 4943565830453, 2594191506577]
private def c219_r8 : Array ℤ := #[-1305565462908, -875645098451, -494082515347, -486511461619, 315980927869, 5003752769917, 320524069549, -183695691491, -1163332606195, -306376354643, -1090652597491, -847633364099, 1945951166645, -743163756043, -612208565683, -1064533626571, -1021383650351, 1915857696913, 692718119999]
private def c219_r9 : Array ℤ := #[-1299603544659, 287201216557, -1220892028819, 694515789533, -1233028791059, -905930630291, 1919453035981, -1215568890323, -1161154554571, -946146974306, -509229439987, 2795382404965, 5096113753517, -1163709663475, -1125856218607, 1520099793833, -1040875220099, 107976917635, -598746955825]
private def c219_r10 : Array ℤ := #[11098158137325, -1090652597491, -899871305939, -896085779075, -494839584331, 1849046336693, -492568013491, -744677894011, -1234496351363, -806018225587, -1198156347011, -1076646730315, 320145535057, -1024411926287, -958934331107, -1185096861551, -1163521873441, 305098800191, -306470988266]
private def c219_r11 : Array ℤ := #[-1304903027547, -991477946827, -1064915116931, -1052042033099, -836283241075, -1226925291859, -895328799619, 6070368380597, -367001019242, 289862785805, -1148569021679, -791231745007, -491054054579, 2394467245777, 1042578623869, -951541090817, 568629782111, -1128505960051, 1883871530173]
private def c219_r12 : Array ℤ := #[-1302631820595, -460777025011, -1166371232723, -304058015531, -1075534783891, -1093682259667, 309924745661, 1840340065037, -845788005743, -1125856218607, -883218560771, 745618223201, 1901283380365, 315792399229, 4986150959359, 107598383143, -398029018699, -598652322202, -952108892555]
private def c219_r13 : Array ℤ := #[-530421456915, 2005759633709, 5315665225981, 373471592989, -466827685363, -283995504067, 2052224748017, -1063871559430, 275099895853, -447523881823, 350049768589, -464580113803, -791799524363, -1184718511169, -870535437305, -884741570675, -1245094670227, -998296003651, -1139864946347]
private def c219_r14 : Array ℤ := #[4896249020397, -1173930139523, -1054313286259, -1100115868819, -803345010479, 277749671953, -897599917043, 525308283961, -1076268564043, 5146069955869, -1239795118027, -1190774878931, -489729004801, -389797371793, 1968657344645, -1245189211795, -846971665178, -500186014547, -806018225587]
private def c219_r15 : Array ℤ := #[-1111850436627, 6718985789, 1318719533617, -870735794471, 842144605301, -929112910975, -435906126034, -1245094670227, 2965723099645, -1090652874739, -649470555371, -1087819411009, -1116629434769, 1825577175085, -1196642347667, -1196645120147, 6461867656205, -1226926400851, -1263264972755]
private def c219_r16 : Array ℤ := #[-1305281562039, 401908257553, 1915666951733, -1130398649839, 5130937448125, -878673374387, -1003589618123, 2382732676525, -836283241075, -506384517395, -451875919489, -1024219713281, -704547415651, 544592841869, -130783667347, -1116487489930, -368420523587, -1211026476419, 292133992757]
private def c219_r17 : Array ℤ := #[-1293546992787, 1879683995153, -1136881030091, -406262882867, -1161911623555, -506295797674, -1057342948435, -1149703891603, -1019677288547, -683538682033, 287011949311, 5345947627229, -905930630291, -1033872334163, -994504755659, 3570621044581, -782146895539, 1133994611993, -85643475023]
private def c219_r18 : Array ℤ := #[-1304145958563, -871105457027, -1211789457139, -804480521539, -1142145025235, -1196642902163, -497110606451, 1042578623869, -978819221185, 1885196400895, -1088382776779, -279831669419, 299325779885, -107314528843, 3390722710646, -598936223071, -658034897711, -952108892555, 5073024622385]
private def c219Arr : Array (Array ℤ) := #[c219_r0, c219_r1, c219_r2, c219_r3, c219_r4, c219_r5, c219_r6, c219_r7, c219_r8, c219_r9, c219_r10, c219_r11, c219_r12, c219_r13, c219_r14, c219_r15, c219_r16, c219_r17, c219_r18]
private def l19m_r0 : Array ℤ := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19m_r1 : Array ℤ := #[1, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19m_r2 : Array ℤ := #[1048571, 901120, 20971420, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19m_r3 : Array ℤ := #[4565508542559, 5706042085080, 6870216220580, 91310170851180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19m_r4 : Array ℤ := #[9766503915682414887, 4578070540417597440, -367463944651515460, 9870218573243727690, 195330078313648297740, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19m_r5 : Array ℤ := #[38499665867163151991117757, -12031202952734742468034560, -60846220993262817328593580, 42456134986704748211875470, -169663510693156597768666260, 769993317343263039822355140, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19m_r6 : Array ℤ := #[-2926941626923533590495549960367, 406506101283436407056715225510, 489479288135491405025127121870, 195276786654223503078428614635, 328479352107054372837433224810, -342441694666460515910328742596, 3252157363248370656106166622630, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19m_r7 : Array ℤ := #[12361918123151628304396953009993626457, 15414745576964475501005753544230067840, 18532475810036514584894722368264473540, 11358531832397504353272694403133832440, 12153029886132184900260286360167259800, 16874067449445238920659630135964689688, 10270937367352098219149246578257084960, 247238362463032566087939060199872529140, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19m_r8 : Array ℤ := #[28287913222307225716862895939251525351444127, 35316896001879543998889492778260086220277440, 42493308250932736047725398909992239730401500, -261893748123894354602739513540853154455717830, 42940243549405447036577830070755670770450020, -78860563163298405326731270119317285502705606, 8999256837164322581315414658833420854709730, 34831434980516953975601030679078441650301480, 565758264446144514337257918785030507028882540, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19m_r9 : Array ℤ := #[43810085253564868919445621061933561593813899811567, 50484518657856742569405917998452714356049529712640, 57493461466093690950055020765967487798854117574620, 40742980135966954442358731497925846541934826218170, 28744536913145409353406812722492708005500782912740, 60689937441318557972064900590562930885995760951474, 37474830066152933044807583569742302954907777796630, -186234182373963675005944948028278272373201384837560, 65880098275607595401678223191535400744649579958660, 876201705071297378388912421238671231876277996231340, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19m_r10 : Array ℤ := #[209412514182636848389032504795389857953361597796588940969, 261607121099209934703288054582452769273866456525793470880, 314889105034572439598794392698281321372029350854148098660, -873216429576666118927336128951576186922452184019569550970, 262982497628750682583593575053239034748883329083604745180, -149042403068633697606026829581864970106269861926754829974, -1897177070667722861776792659647573206890385985405851201530, 361513281860079901902363116570919022486297326487410622440, 338674772348534529891890057017553434103159154670087359780, 316973852624887468308594568594880466172330451638653327060, 4188250283652736967780650095907797159067231955931778819380, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19m_r11 : Array ℤ := #[902950532790576494078736858054391465049469278142472703571540363, 1117671150088592039255972311656488468894340169131778555214261760, 1337340881924598805911900730808414933618014614782363191566627020, 830635321339678918827204418142493609658828870690128361105018170, 859119988583569054800038656419346341829701247093893616831011780, 1234304238447748488346242286447003759323882641348389797053188914, 752363540752676291207907933406617855625648646884724425648066230, 1657288820322246965176802805138132077854701991205909229558600, 1556009429886069580391692382297496937778243203143692483700106500, -1718501249051941380554935582364740815369755492579120203194162060, 1526516710384614959068820224356090277348188434370191016972344880, 18059010655811529881574737161087829300989385562849454071430807260, 0, 0, 0, 0, 0, 0, 0]
private def l19m_r12 : Array ℤ := #[4058389726323598832791867658632113171722298974438541961327498885515081, 4874846842130002834217247237812526936228133339835673856258862200350720, 5717295345421255588468083700674589703111027281497583022885558666236420, 3750892468239962681394866880434882347195355690371175343767584935786870, 3347698896092995763986786456347798725191126959103312216949325642680700, 5579566391243681209721626354278995522439674125596972821150020089891774, 3420115030860840306059098433848566267126502842181610463458995336230330, -7389450980448811813081339222266497942038644713492909771753162335222920, 6611868481113862862939748469287331367587635904089797502711387808381020, -37251802860814024035563041948748878707897651332514418456756376580916500, 10341854538257513676474160126414834652380457285382479106336811044227040, -1531801401847245587614932355477791856968521662212016393246903933407720, 81167794526471976655837353172642263434445979488770839226549977710301620, 0, 0, 0, 0, 0, 0]
private def l19m_r13 : Array ℤ := #[569445997209564929768048981604978733210491428085816406374591444694387707519, -6406298016217012012262588275399090311235860920801520852159501345648936222720, -2228559280724063141601908244941322237274060234052416566898700220833794629140, 813326577842306095717453327697214707743530896799063953266802816043921434880, 887824792688296927216699557901842306962532655798126294822170465554689434000, -265624882059672221393861435456107245463877299272794490735830491842104914596, 612530214322757444623433766069623813944428228746810874949310462673313000980, 862498873434825717605811311182771918058153223167547818242341828459534622260, 592266792851566590327099840610119582807802988708053456047134100478905148680, 825628773535490046742960289404264222163548759000366621930621342597986225480, -2480694507368962890645031068670589805703066532444987487919777000182001308780, 1333363445440732701062526912548046969778357176787656387262047728731716520440, 159545736001076930799761211034807708499988001453970497893398823329589158604, 11388919944191298595360979632099574664209828561716328127491828893887754150380, 0, 0, 0, 0, 0]
private def l19m_r14 : Array ℤ := #[19531674828407659267728901585278200526178125634703778080746072159668356650071536727, 24407259175734522594741352111799517355965138823851751092451720743999825558518913840, 29384074128930199318326849272274302269150164932301908350503459281130654687699505420, -31752314525623399222238205995458443469038725637905319362257906531140790243854238350, 21967870380552220401041405251950833641234373934163588299627743335653196523150790900, 6373503913283029694963032306331598063109454309744357992965056032269933028017187740, -80367564052278870093705759586431086022758487531134690205220453744537709422061312400, 22810032295189171675999773018832432779529715561469737523870576700237737052197526800, 32929097134968489905161014279024299858962416831202619916661054025728627653142680480, 19880110407611373054913114207745370133559200036320364681619137787244090279043534080, -7489556320624464718381086690421247594113333611116407657057102640898083546772233400, 14361684734750468721760618332931194647017749094103601088041254726862503390342298480, -170820926304915579225625827534206221641494921799657972421437698540974929706489567656, 34534006945094288400588949045515406877251595816950089099274588196175566971473153480, 390633496568153185354578031705564010523562512694075561614921443193367133001430734540, 0, 0, 0, 0]
private def l19m_r15 : Array ℤ := #[1634586334714608596456964044770347323835321156242724483799558032970485099687836837145903, -3064863992000253363217281299160557049971960142771157845399725013816528727949048990269440, -7627070195937796530712860550198596306929448920801644774138976321919994366866194386994980, 2103810884655891455500773139938684436746041465098476873994449844140592976144522971330170, -16031067445327118587722586141191313688865383963218417377502418217298213071938530534462620, 3325797685293047379129916454231665967816967790680580499661409574396112779098337956972914, 2681806543348135369549049198543035763528782223548803487298410333073446734076056937318230, 2319911380480768842559080154525128975286335303878109732691710442697213738848513795867560, -892039094436049419846116163827443517043506696708591075615111087346264818875811678164740, 2354990906823442042877394352736105932085503117521301924472650419653607270097770189381720, 2253878687123955236079530164438279595406650548635588546331113078410622905577624669320160, 3335226208414862704045449751396491209855090859220386143605405081438122068216103963745200, 2267720953463154941042489439706359050178907137164830281633812663684874614620381620591672, -1853244560195146553358349171697795844357481510402050879373799588361271586959665049227060, 5555283208979279972163511058656370130991185614348715911356734395336700018775366392326280, 32691726694292171929139280895406946476706423124854489675991160659409701993756736742918060, 0, 0, 0]
private def l19m_r16 : Array ℤ := #[579824362509687203863405837182890516616021958615945653851763670555215250333430276944852521621, 721244925244580685278457540361489835817135664692186065828572782175530655830553943247247960320, 865754306203800633510833810326751809230734337331347340149056165954184520257599779573645127860, 532970161520570252227232792846570229772434024365867136596996371212338673129602591474902853010, 563910713967284463669838203573888890825732679432143838931440981632977516052926200448632562020, 791842105875746212698872269234179046317131552702446406866706439297030075858836984086174250922, 482207830803244701822575671473103316087845354025846276669991148486332497059448374187660913390, 177197405942756231738499255590144432325814312870629523107486425618140684925770343835726116520, 1008272452989491805100632353317181223843522246448123830134824863885225890832692820663335481780, -400415443775966701766132434622789869876583060433188546471081494489308161482953199773435326940, 897359922586213282984944733741724257457772098314144769597072251693363439654474445959291050680, 586603964222363272126103514847484047750188858042109568789192123086824545481298759932117610620, 572026607888761929222035222951931020026267160881327278296523563647139303710257152591324694648, 416798841492302353760509628007945497312428467392099424464534224132358384563994110650857156160, -117134835189377078548562511448801343875398334870774588310536443939508248781845418341091899360, -5032315447246818875616240532669049549262556473079380094993008262301430943342190368286533165020, 11596487250193744077268116743657810332320439172318913077035273411104305006668605538897050432420, 0, 0]
private def l19m_r17 : Array ℤ := #[6490102230755043513715155348278110971287305923641133827552292004295716999552408777934939086911131241, 6845062336300181602092623773466678446539201796610055706830182003308044323317162038330077634224824320, 7265556958688166385010580569834988509012425909741766297441986450907525315572846209783434192507089540, 6110491292696269335991788928024023528471074952857408568585557617798802977238855936502888129670909590, 2067640041470211256928079347238896199021483201661272464402007360333296672956490503922331165917145660, 9126658713352046896805644365378953886402601267086154137159123060628816631274739828244304709304298078, 5715989377284631007637341683801073804947458051146897790792038556606348222361319301279463201237533210, -59133018829129521395847312676637767718093194554570360245687215118208635981065507081282535021963771400, 8131620030527197346797784285426784939993451364769624386903808033555141601681739796686569306035059100, 3880993984809143852453171249416828644415836526184447870055194567547451616112824563368562260943349940, 14843784450343406152847869454742767660252209113567679764332402760195000884197339733223912946817374080, -20607123310594378568257668742754529569831442650574917450335672951704872801281276292184495061920534720, 10519987535957594481552408828408512853778792373816345754885457560303378652846646360373379633599591168, -22993037448267996301621785818640085370906336810591961401945247610764769346870857016887965737344151040, 12946663221403803059212422549831778673083000774150938958928534339864441994960592863838131108794838180, -5712719775600019999152178630021783786474412218850300885652041940732522384214049367314338591400243040, -8168864808407528326624854951644547969593091220312088199421034100835878937766537791621985868497804436, 129802044615100870274303106965562219425746118472822676551045840085914339991048175558698781738222624820, 0]
private def l19m_r18 : Array ℤ := #[9923366310824461532470472527517231675098290757247293622327454474568151292315633021462521863887119667489, 12161996196124756458655116014616983275622075584727826708849909347442397881288597823649439186968374318080, 14458070643529736853735456647810812141426027956347938094109771191307632850645386422151023786920280281700, 9142914561855556023894374106548632016856345438675497425864004041080023069255320536132811517066631439350, 9022988216557627680210738503591469983803141973178604631558153483431072973438840242746399139323852345660, 13590904146328783841571445595173248946187857021321793778639415526670627370841818419888005532264454125630, 8299846780470537684567640845028728428096241339727297481490419574892486400436178662336311432032984765050, -6010626458315821871443773919733805322333037301824375643123135360504075021796058312470601157020222925960, 16789293953624774615887247144311984985513023531543054053907299568003708660600279062050345869932059642460, -42952875251633890614491992338647866915609985856692665906885151575318514037131741889089464746628266265620, 19613335439654851423881607446891643025285953592999713485708940924889537931235177190742755293589786119680, 4131590698938975117167082236964941601585403388532028749545578293923084117925871806625001677424253836040, 12805861073643124818197843037710491806865232333816180401535705545343159124942751162115450438345079460008, 541460219416285868260537681328407073801481007514131646434454983504939761149828730764369746832317088160, -41013973976345458794283883451574158130558751734429461667143433521661071543152594287058140840853124098520, 5638301011195404629634861688978108569964796647883204648170716822300582311068837232018361224630034621480, 15375958270971572709597495529601958059343928941076377548201143024598657171814415193420779925424334352040, 11658497510867271596535034534388635839662817429256080547157803374139970464159472994524003717436710937300, 198467326216489230649409450550344633501965815144945872446549089491363025846312660429250437277742393349780]
private def l19mArr : Array (Array ℤ) := #[l19m_r0, l19m_r1, l19m_r2, l19m_r3, l19m_r4, l19m_r5, l19m_r6, l19m_r7, l19m_r8, l19m_r9, l19m_r10, l19m_r11, l19m_r12, l19m_r13, l19m_r14, l19m_r15, l19m_r16, l19m_r17, l19m_r18]
private def u19m_r0 : Array ℤ := #[20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19m_r1 : Array ℤ := #[68980, 1048571, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19m_r2 : Array ℤ := #[57860147780, -494777663489, 1141378224147, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19m_r3 : Array ℤ := #[11373189058241420, 23271411598877125, 26167363986596805, 522677197698190248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19m_r4 : Array ℤ := #[42764885240954777313140, 40635942411207688366423, -11905263359100312510645, 38970625189949315537220, 748867024495993935259890, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19m_r5 : Array ℤ := #[-632360067397191847894743374420, -611105807415288126843139, 187731119190746970310261479165, -1415855599254592982874865773660, 247113387344261566738864281870, 3501479657019221840339591772600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19m_r6 : Array ℤ := #[-4540527894549209304282320695131580, 17253567216150684068168423365050919, 23251908438456176864308583860624935, -35897265183929917341280575371333460, 24997246085377444466786279526140490, 32239640510027350480137435273429660, 477593934299737706265149720405873412, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19m_r7 : Array ℤ := #[53894038598489305239455033551188086391740, 51387708754250960027834997348066680189593, 49238498891566137234264381233403411866445, 44032191180765426527746643224289172661080, 48105885791735631045409971094932154851180, 64300639869321491011546597017003120454320, 88083604490769224641894093233896045121984, 1052842076095222927779046023516676203068820, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19m_r8 : Array ℤ := #[123829217594410900130102372097250566054305735620, 117691638454161416505915087579891373990355104319, -181613627501200567421961992594272247641688865945, 123875961152341429802065717552037555113044885180, -480182324115928779142938413140679359491702711150, -1184503116991195294695782323943732636113496350260, 164308469916671693833280944269269668493160573408, 213615340187264160708801763895392501545445165080, 2389890597127096180202077810735152037356718170510, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19m_r9 : Array ℤ := #[188327734736038695250226398349092811918042545189977380, 181581677005168333450424144858270312219287169918993071, 174613779931083432788852770466863627435047183472606815, 150865716785331882820230897399665184593164441300414140, 170809782407648776289160655949668199722651117699190370, 228203225298982894072203767920124873573887312858069260, 310123115703400111277447803926947329941234039866422872, 342417312915776647065907306683221760037518655636200, 184782357818871864826257652863024063608359187746882350, 3750903580067905177441102485873255841191699940064980860, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19m_r10 : Array ℤ := #[-1559292228620237231417383301579640989935268659148886860453300, -174274423906055036891882304665357061311695162077418437874027, 241668088854574396395066472444210917249171697096369886772885, 254104009101260192900931794068750477309157416539036512006184, 198648515186766259679820376486170268685892059706593046339840, 198623027201998330993606178847477155767212363799163526320640, -1248914902953891222657128371252782367746056936956936786947072, 270836544274922800575088192343721924752045875054416251810460, 387458183634612713165931723460047582401100131857278524579928, 298544918467628763207034181937612877516802734989604008593808, 3144076706951758683082785499154560138569539054106681366417396, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19m_r11 : Array ℤ := #[163576528825422643679884710737360440755273603496921152144678115060, 207197217542557692444721093836217733015025695916914985207318569627, 214481518135237275394150108145051590225916880910825683065522080155, 57246089370306215335749977908417509452036179856797919932018974780, 214959993540545921866771333620823122563607075913523441533836709890, 284541994281279762517752804031344649826595884961350048400624583020, 326493496065969688665325309962234912679981061167090144124577121944, -2060824101514072154885789638462682604066775957585161994932600547800, -738106356328502883326315052794339338337954981403818909912065985250, -227729787461933655716165541428155646247721207045359229896173044860, 54128054695504189045755225413974418573832176174435437382904663960, 4607562259429974877510831413109112900411571416079752163221468017980, 0, 0, 0, 0, 0, 0, 0]
private def u19m_r12 : Array ℤ := #[-24441813173995236018061752810130101263728169474309072872490152811779873540, 8443447616173974962108934696580471516362118236168795768462803276561066377, 17975382162506311132149193636455623738746719647749107872180427163956314505, -67317395584307555487139505426859438588773415869003489201284569443561304300, 20916074156146315805427428130099288719428119869137271307871903684983631830, 26232117927708010343013443567094057569676916736372254436754787581593278500, -3291085219476566781666619947732354698524783296775024174441549205207570040, 17529768689467563205832490818599760562756421271260802806778189240712936840, -13001560707062073976657862037338006416403564225825649064843158896062240110, 22638272412329839226067494512614339856029008175936122734183887048042561780, -963120543572217094431867274906009327821611311911882623355456284229231060, 20923281179678713736917621248453051755123576256702944474848764658280510520, 369027311312985992024494412661457338843857818879811970899055352796896149900, 0, 0, 0, 0, 0, 0]
private def u19m_r13 : Array ℤ := #[17418720336865913907238209403983405028094254461336139630547224969373881764442300, 16578154773207128341463928212803166975794101281100576190693175264622221687287865, -149987236052044282871545722022578073072125435001909984954655620575793501421073255, 26756412516943496897013358441838426042091939570537510622958495790455833592688660, 14564270054641019359743406532874212001550770144781405715764707244885320991644810, 6726376053317510544258151210201732498055066874081720108918832826536611629247120, 51268932930008197009943207129716869122659993653030060774242509335927857343498564, 20967529625768012374628029363431008645555439540102052844512018519134371561597400, 36282354916488312971349545758630513244636641513138062723816765028386290996687610, -18643066051542945307238120233978275900975301678706081482331653295892634784962320, 51299610971702270723642398993286251574345976196301570560013456959398956818380720, 7728457972437156954074742218118623509331759401340302330334199695700809889245280, -15028563447759091927999130056755317832948340902316566552469849431583036325447520, 330978937789229897639343630004867036883493084418245377818756216981306248449938716, 0, 0, 0, 0, 0]
private def u19m_r14 : Array ℤ := #[84755067691906125247805192307672293013437714063735219868481923920795799063437408102020, 81112565349700385744050480169173347331182685522748954968947231828669711408172479768599, 77813259138766036922356667727936999347042179562406322669074020341134758683570795237935, 68800157472622630574617272578471379333529851451473640177262742857337688845437408873700, 76054942530685561563048554626035739775920348890283665738851727282477374553121162853310, 101642443668383257321506637681355687424290531887016178739836728330940526514632780037700, 138867638770718493321189326556426883165637524530522115015340443522411252251601045149960, 25418373701136692198663539343372376117256746657388419761912932965116070135600892416120, 94174169961158484550197003291990022949559306751110176226577152962809625399285777234970, -761536432382665921909718659340019134436428161516898013012989314346781568201988663983860, 187959496358475066430513304820538474411800302634221138059599095233915084975610862757320, -147048899880753414889953849448284038874716140177069980915944100546247498569842003372040, -736140796787175018600260636683442259228879597728033099634959608215057024017985126063960, 242679714807943567087324257704908599049641032370977039433512795902599404875967165468088, 1415848713728213894404086258996363719230531516490067715125854160996129174746992932118140, 0, 0, 0, 0]
private def u19m_r15 : Array ℤ := #[6096747570337122666594562083176765304044821671331990463543176929958802995629331745913401380, 6588965623604913772680039303705944019607994332523748021990183524299804151600410359206971631, 6554924479372370672554621991638067419438068344943748453715719310645937127210736873894844015, 3824224823451502362994818820491897823042859865133995032732655998240503328380000724660138700, 6486100137718983149087274173913482394241449335232342737423761899827754035147470897208421690, 8627476977577956047103393212161042396116652207979435034154631193125412271948349642744355900, 10860091759015296625877191872111035140249291967565526179463851394965812843378790034360885560, -29589698266294358867130296552002994995247227954661815059932035484845283865121935161714246520, -6923315028650883785659032817622793389942738235265410156770594206775545007082375945259193370, -1180576051625889547533140979593871716052267199342738313391064826621855371313831714243338860, 6268026833492456655007316150042478425867607728464920009574765328291526676991013084651386520, 4391411380338004563842864384151385153485061125962347569145011141975541544717875724514202260, 1112796602429845406694398796980284144487382107868152988412255386916719381605858083379226240, 13672705057399611856317707208157821621002370305224148615070682918267914048517206629015166288, 5346688930869493536295525113580934929687186780859904341010166756364049216134762015343074880, 146970092779248801028191499624234809200499214329300654237378174569025322447494066949449900540, 0, 0, 0]
private def u19m_r16 : Array ℤ := #[2536685568173333129029078045148385463328697971963919700232112744102038528522223062405400825542540, 2412060144478989090497103784175472439749371728446165412949466206594289803049763072244920698633493, -9754139153981599569626812378617243056265290163266597828203641541499372865474149674003896834016635, 2990080268000694231828229934713806441123256334347544669587795024678051195405701797483075073012900, -21939761855620532145018998761834591186337394572675942649640137351181999490508916150793643014696850, -3319654005315037667088401136692447492486905958178594639497059764375176109750837947896694174693160, 7676141089057336942843721086988327294242306647028747204184414666867313654158810444806094859297648, 3748077751263053278624163162173748826494737684295242037747552819972261970277595505207302644084800, 5181472098339455600635042787156307198479927393105473887893124189171118365032165941798248022521240, 787432813922287862388807257185920184347597154806269254073283447729778764913103240033146604566800, 7529816566309080577114081779835138322312433772074834694203311761384506291706401712613788112793240, 2413820294230710891550763296795442547673788464131727373232306766586170296879078682716848521261760, 1485233402343281520356161713262354121655470480414519101386823680434658832243518407943838915753440, 3592283851851932107435107353085654766331073367468292185306856096194938149917885796432528694434808, 5786130588632859191305837629305010834839872149182939162982713104033030978938751308938980759110780, -12709453575528832817160516517582079007257385673362601514595009198573142564887549623089990883666520, 45047838113808803628581019686960164767114371193939192111355899453656388704101802429591087242334700, 0, 0]
private def u19m_r17 : Array ℤ := #[26316849458233070095455136274144860773413574146878794406135055800275934360407275339861262526068533124220, 26583355719676931961645312573922566695361514788536883504736290394166617215611117903488527405716772751529, 25935580686367746412741590832345795155958412672777372860745889612748822341003866929864136111217647556585, 19278590379115325214329867422144581752872958945384163912292271413781958351862312451253992043117084521940, 25496449043125510493652938442296119506545452307072808072916491836700376198451613252945883288314223283190, 33998788815547400051789374312343283592070317986447783462663362587542970845745193295123321590621340028260, 44732605630896309563426838083971797934693352049111320730119532473125368335252172400888384424770706312712, -50321935272804196900527134687482329479428859743488646310091152513303019181217522594661731718176421103560, 3861306063683114018006072183298232648666177357131399212366792811512347141272607825302849414822150949290, 6881987032912745190049213701237641445253294554743676172615578046898479445678420902289360293589630364540, 34023709739283896999071767139503470435340971187463118699138331537646801352039924350464843644904432098040, -255345501551552599935003417274898840296919270284220787841662464752064795461743117859045473976696587183480, 6627515070717445617194586861767825340731811052303710384507673073729075595398230902901194488077430905920, 81430926934469426967995907856659585388964218764901553933100148131724015846122672305639453849724145890504, 31843430677628868914223228361661732626922941947799719528558363115334675231039628072030275560520916251040, 65154592075571199154448918998486589003902876372141353707602931955907301555674561079063271112211711300040, -81516928109441068405828132876406508812572643149440902658116782296596487906393792370979594358153252136920, 499320241769644693605328967928665381534713578709262598758441761743468646048233117130097806185364961432844, 0]
private def u19m_r18 : Array ℤ := #[41851403631524752844085786516846483429739934193660411356387375458615203148702598314326858083092185645267100, 40968539057363306702982659556263402738645871976289441820623163040679417624997374138369755939487625236754785, 39586196752935763071373089679082886886400092007853324050757411283537647318380910990569751852967777952052225, 32607255110920828752351529235842671871645498629637215875610808614976744777148668621313104882262487465080340, 38787960253486757777915050214794440895084629767477265248222340992322470937374777345299387556345730428619030, 51788062927838242241439500462477205069330158552002248415909845722620771536647247056453921402305217415263460, 69629111214688627806830116408992578030944141869734976447275235150214364921417846285483636703390608775053832, -25595706005989723306523942500326870903799747718552794680950921880649652958193938788522187196576770593697480, 29871189157729427378488627652903861106103600424711064613644250040764454604754424769573140359928915877649770, 19367400993899732325216725232601585172849732422683574612120934980444592071392897766773227815578320299082580, 59007180345143681048238638905141582873718325279165469949733755411356449105588376751931317072473086525627360, -186053486361760166260958856189772956224419896606552101814554751037702033075653167123855796737403351818141280, 19614857989402381538193661447172341764722614656055912724978610766781144369569963303596656873218118699171700, 96808246381467910104160728104046781110202786540202885586152823501888634278980065196482954401651370679177340, 49313544407040923100215465234307825153112018816220140324579968855578758637378649796776623143185408114612720, 72085110854940513784990238918950902600839806735421578722471096688297982992858758112835403478826684329719420, -46535658605317777515613822429599560635291280485209888772739577883707288477004567884155169658833754540674900, -11389604054964523120559511129759703045956057908514201614015551134659412546720645919938362367366901492537500, 448982094542191289488165541792268311915670758450914383830526303866318956359719362063518473801023373130601560]
private def u19mArr : Array (Array ℤ) := #[u19m_r0, u19m_r1, u19m_r2, u19m_r3, u19m_r4, u19m_r5, u19m_r6, u19m_r7, u19m_r8, u19m_r9, u19m_r10, u19m_r11, u19m_r12, u19m_r13, u19m_r14, u19m_r15, u19m_r16, u19m_r17, u19m_r18]
private def lden19m : Array ℕ := #[1, 20, 20971420, 91310170851180, 195330078313648297740, 769993317343263039822355140, 3252157363248370656106166622630, 247238362463032566087939060199872529140, 565758264446144514337257918785030507028882540, 876201705071297378388912421238671231876277996231340, 4188250283652736967780650095907797159067231955931778819380, 18059010655811529881574737161087829300989385562849454071430807260, 81167794526471976655837353172642263434445979488770839226549977710301620, 11388919944191298595360979632099574664209828561716328127491828893887754150380, 390633496568153185354578031705564010523562512694075561614921443193367133001430734540, 32691726694292171929139280895406946476706423124854489675991160659409701993756736742918060, 11596487250193744077268116743657810332320439172318913077035273411104305006668605538897050432420, 129802044615100870274303106965562219425746118472822676551045840085914339991048175558698781738222624820, 198467326216489230649409450550344633501965815144945872446549089491363025846312660429250437277742393349780]
private def uden19m : Array ℕ := #[19, 1310715, 1099502190612, 531918269276463972, 812768455863090566896140, 3203942193465317508700819737540, 460095710808199990201963816769956620, 1028758826208678507491914429491669593751540, 2354120138360407324157330200064511939747180248940, 3645875294801668391476264584774110995837192742318605740, 3485461886055807704587057009814468795775750433726426333488036, 4420208431695986813954851842781556336553931372177445787719034647580, 337739193024649894864939226551364458150729720652775462021674457252565040820, 331725071214459954187079253744164311244439676517111489369454500192268615138118260, 1625425979220085404260399189926851847788543615320048411879688125127600640418953286420940, 136030274774949727397148547805788304289575426622519531541799219503803769996021781587282047660, 48252983448056169105512633770360148792785347396018997313543772663605013132748067647350626849299620, 540106307643434721211375228083704395030529598965415157128901740597489568702751458499745630812744341876020, 825822544386811688732192723739984020001679756818119775250090761373561550546506980046111069512686098728434580]
private def udiag19m : Array ℤ := #[20, 1048571, 1141378224147, 522677197698190248, 748867024495993935259890, 3501479657019221840339591772600, 477593934299737706265149720405873412, 1052842076095222927779046023516676203068820, 2389890597127096180202077810735152037356718170510, 3750903580067905177441102485873255841191699940064980860, 3144076706951758683082785499154560138569539054106681366417396, 4607562259429974877510831413109112900411571416079752163221468017980, 369027311312985992024494412661457338843857818879811970899055352796896149900, 330978937789229897639343630004867036883493084418245377818756216981306248449938716, 1415848713728213894404086258996363719230531516490067715125854160996129174746992932118140, 146970092779248801028191499624234809200499214329300654237378174569025322447494066949449900540, 45047838113808803628581019686960164767114371193939192111355899453656388704101802429591087242334700, 499320241769644693605328967928665381534713578709262598758441761743468646048233117130097806185364961432844, 448982094542191289488165541792268311915670758450914383830526303866318956359719362063518473801023373130601560]
private def l19p_r0 : Array ℤ := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19p_r1 : Array ℤ := #[-1, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19p_r2 : Array ℤ := #[-1409020, -847863, 25362360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19p_r3 : Array ℤ := #[-174807248260, -146329455051, -110768698280, 3146530468680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19p_r4 : Array ℤ := #[-8912897167032620, -3264560020611747, 2589606016966040, -8446861043171460, 160432149006587160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19p_r5 : Array ℤ := #[-1183267314998083598580, 123838209965928374235, 1437645514447668790440, -1015430056367977271772, 3832406740628220891128, 21298811669965504774440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19p_r6 : Array ℤ := #[6360485427813468656295791640, -20313540208911590292069, -39875258712369504556440, -197856995835717916698544884, -10852150298360636108976584, -1499990110668990639244711440, 6360485427813468656295791640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19p_r7 : Array ℤ := #[-491663050047870310782742800964140, -410718455429799155225543331994179, -309883692442091284922545727401320, -509813636474073700924537749933240, -505176849260162349469733727987680, -142351806397490584303733673998220, -520233643869005321601417241923060, 8849934900861665594089370417354520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19p_r8 : Array ℤ := #[-64267735587007367673966225228027560100, -53746175607728082388500080718421086465, -40622484457589642022658515834144468600, 509104049226432023805181260028967608020, -34990840918593819961851833163492536680, -282115863547790298998156546602022946450, -118607201571283746219963442971486615150, -53766451999949920067050856565074783082, 1156819240566132618131392054104496081800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19p_r9 : Array ℤ := #[-363362257683875976966587183390916145580868300, -282818960121657864728230494307320536456409675, -188342804402757700320106360600148744248674600, -372835926768258950943888012417367965944347620, -279304953541538442946207053802776869800000120, -98924413718219617994612039240589788099503950, -375114659774024934632350084110231036371251050, 1274872388520053718725718834377948889148115466, -9153910650599807407273705324128877495283400, 6540520638309767585398569301036490620455629400, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19p_r10 : Array ℤ := #[-1931950250373927349530315364342843717870696819089300, -1616550480219306312011253241062535420204177877840565, -1222895248074482438427376942052372723248557758583000, 6650106223571323263915316256848225181714751527858340, -1526519956642672287776426798492961641712988584474760, -4520556307708885405168505782746416209623443404879350, 15853587284137402432233360534109748946951377912302350, -1826361406066109774058643972426065155312153077779918, -922174405412817956431665606105249122833508582701800, -1710234958067152957532774096542924676908599342400200, 34775104506730692291545676558171186921672542743607400, 0, 0, 0, 0, 0, 0, 0, 0]
private def l19p_r11 : Array ℤ := #[-352747344407666809602392094016097369191670173795498799700, -292726320522701578494697453664459118374553502281044042685, -218506995782217053577165088907547639686126023521792015000, -365399422707558562061014452870610054452988680801990244140, -353607697303660320497693011920287761768778036933026067240, -101541354852605609555790365949793511713479642050119917450, -372365940212960563579648204259133439422160625137483254750, -249837088088322805592566582118643608376816602463676070274, -199535720569700201283796633498246493743438070163519677400, 367055487399473578500731114498594237543748523014665233800, -299371919677543183799458420353984113971294585971167385120, 6349452199338002572843057692289752645450063128318978394600, 0, 0, 0, 0, 0, 0, 0]
private def l19p_r12 : Array ℤ := #[-130950749411802557395505619453689842462392910288276814911430700, -105778357727912365575485404307070025213193816641408324649258595, -75442104926200204632214025493765488503075621820722512505578600, -135097879983503431280397794843738355687362952335608617467976900, -118150503288248133308841239459485810452250676640757865332828600, -36819168638676854154432483868850837546256255743075256428320350, -136927654403793058361974243071773125891544814428388524217265050, 143907174743384882721993120711820249084053574695952390590817338, -43741744288419702042099069219616086024054809363124997555096200, 1088055710115502000491274728566423148937090055336568108978927000, -63506364065036590665746713626531358064958663111235679740275840, -40300895679175983919952308813824332910714051966664328713540800, 2357113489412446033119101150166417164323072385188982668405752600, 0, 0, 0, 0, 0, 0]
private def l19p_r13 : Array ℤ := #[-4762338284158788325825311064920119976766827925617878238609964839180, 31896712267317233308938371921396929641810670630541483576004804694437, -19118986158950138770548103631707313835296155321093268281369229726760, -2842572273816597790068693810466398308899214495445497898807869502024, -2870022759800458043085371443241339743483899059276544021965480147344, 7049091830364471767871583823455639075817091596817370756216897502280, -1425320187518727076047841470213437585157471794859578160091611541800, -4393490693684676150400490277548729588174949672020698119360549821532, -3863032023403158182733275186656312597881413812246773683763493681200, -4669089312771497008011375827628179109587378931114851843990466339120, 11721825977919803613319687051864450492180553820643449791447575803048, -2648616308527161644415669593597674949750675363489952248580631273440, 683005776013930044178529364185494369960305538231942123388772348840, 85722089114858189864855599168562159581802902661121808294979367105240, 0, 0, 0, 0, 0]
private def l19p_r14 : Array ℤ := #[-485325132200337959496531625314944506712330667071792353418502906795994620, -406205169749784645146025034214059261709168245048168797654924525931582515, -307422525967417835172407843652017354122463730544190241133508535449489640, 583580676574355247957840971130296845887140561073532940969485480354934172, -443096848377026666813336998836415367634476687547894898697704358467344568, -638198055257746569111744861271277137847082573366769162646831159491367940, 1734324049675064771160457253570046242943187049133034205851386973793487900, -547448531289777233782542925890774759447752896513288965570118181527361196, -271830617850439818060622506541052824613846097742547505363041629101123600, -550225822027136708402012211219144950731943079323543378079872847734280720, 498472130464264592198641405082795139781886359964900215566911492599200624, 211816432117814728798278546348885153208979384968189664162972330208458880, 4068730188993573146698765499492167613729723396673172842350550956664000240, -227392128392013824981506952727805888650662499792402450137148601141166640, 8735852379606083270937569255669001120821952007292262361533052322327903160, 0, 0, 0, 0]
private def l19p_r15 : Array ℤ := #[-434995460015766312082862806174908816532741839904446270991943899852529589922140, 455231877815778707925873958665263174891675492275524430718030776327975972578033, 1332759358604845384085641821132364929529839684402916841175433415062871463895800, -295383243767535379779464373296634111424489326303325838207456159221505629427988, 3268339874757407505037224013362108450959447575873986468033454299393490825551592, 122162624601639700541127389768871919732858254890973285379434362397012275528010, -90397069537441103788059572851422600967807780514758143918823149737428102342050, -163813403335547600469991684698488879992598274415455914873686527500215700789598, -1092589796718201907530073674874054141670358618298511047862027785372419491485800, -209164178176462768248384634789789649313667945318882032253086442704624710451840, 119304125377656347277548884390622349388378008945001046297911217718122749440096, 122172175689988182309170184145517441190996995984180735572063375947697311189120, -212254946109851559127443193317234818846594329876547748659540376811234772023920, -771877099274727463799779207064510112798637541110045804765103290995927908642280, -135168595890733554153606875154501358770889374558546419482520699575905027322800, 7829918280283793617491530511148358697589353118280032877854990197345532618598520, 0, 0, 0]
private def l19p_r16 : Array ℤ := #[-1928102151678783626486366488172067207472799559412061440552306618059842568794238275100, -1607123541574928548952495744465036118829020742465893045637293487043102584869793979775, -1208275068992517606577376405450662462717976145555484945206706514655300293830367224200, -1998606863946527164748140154244922305910758168476529006566458435668369696519999518940, -1965000112092428785620220032563407560648896054268472556151755169147473810595386534440, -557170780435882916452346627264218375753610466357487869995486496932338585873375447650, -2038541776740444751755716839360475749320834904484404600722307082840694781739451313350, -1946344005566869551673802432294183227175829901875626420726969339205499970812582263738, -1165088189570174521801008746375086237058544710944951453155413749187420642331535783800, -329370773992461990174251020812831100471247068704641836922302443209976080145294562200, -1753236776265498309055637375200369957443490840999500714318489295330448575225813719600, -1112597350854649993146605640304503432766686415455254134791144761625558497167093077000, -2214870917816176595011278472614563803951416802191519963662278412342372699584853610000, -1683325347776022084935312104543638311510492646242981294482579782982394589914323560000, -1506814063085818950859234026987113157434044231784333550042336063934008494842336080000, 15437506030998928915214389013432659749960656554766504222143287948037438838491935024600, 34705838730218105276754596787097209734510392069417105929941519125077166238296288951800, 0, 0]
private def l19p_r17 : Array ℤ := #[-617950955306595115938001000359683023793409840392887455512692614168325363770846984454724700, -444598656437109555135671922411058058120958552120005429953760521714208461092149083290486735, -248897811891301660796707398563418268935594735936037224248722422720643692540315999235893000, -627144796074313718514830843880226297789707879059025900934217374044133589691980991121457940, -309903155817434109213032494992785906074440716497939690138434750338508882481989674587894040, -157210393103815759384376434465364875743538422029491362589260834683998871598877689769216950, -621501504225698902326437875489409482050506444277642473514864697184388170699346722643161250, 5146140400299668749701009551721203869806025816890259239426011120808754497490812866449211586, 366128106902392369192177553560780372707827368815285992723764429568532173928824995894608600, -555945504957470118440868623123355527011051801309358011436721056539607443664142203829871800, -224741964033474000868234313665793898704516211079628685419622622925610076411940466048556800, -3163894119769458255955163201910030936278290671279040646268191722495289534615111833919598000, -426583008692720505520115178717324319729640201947943958211732939536428127582550255646238000, 2167919730061889464006412342030859464438903545936050797089180607156708625188554303982191200, -274456003808854861320430925967664584100361457301523499115704433482925073515972450250646600, -1842549815878446679821210405738947953570150772037980296751696776056916833344858993266425600, 330133506614744690094248642837797691397907686161651983974247043757442364314087065939172200, 11123117195518712086884018006474294428281377127071974199228467055029856547875245720185044600, 0]
private def l19p_r18 : Array ℤ := #[-9763625093844202831820415805682991775935875478207621797100543303859540747579382354384650260, -8030471116188079796174060934872064426415106882316253512033335890528688983117336126274598189, -5906984131399032557255400639537605867327043047833017715570094059478566610768829391159355160, -10100157391496115157892158781502391950696432929384157815252815385571797344030715916989774748, -9461374049390110041137934430573236809412014489194916940467668599544187810570202218950894088, -2788768786369050403498638511022783940742556327382001936296578695651018068842994753971036850, -10274183014137364743472268102911586398109071976954682656630769400996628828001487748785438230, -1033578106843661069390008826157200005351433859386435884308447905497887733577857960668611850, -4769061411496283660361710935610877380733437624088096399582855785148666979057154397957363000, 33814742297642537371077452512622203288183403166265535111187734113866194915780529878534875560, -7102506086326129522085594293652455143969688358617206632722831396985007901458825912889704768, -4507223190302745271908336922264499599779608158630215067298311086507171697865341529926760160, -8972623884678265738165607618298630173204217797968971252754507248211036867969423898894308800, -6819289151185210921965680825923819741761614491166720847853581831010267678690864909237804800, -6104227448858950653950243569253730503013275369308880069319290869940796116023560119025446400, -8536945050034397476561364181824084175956620139320196523696616581873056849970321855898707120, -6871950421280074066186959989587255271807570887940175709921628459272379347313599671674530080, -6673870317311227252130410803884576656968826276243184519537080233017913928725147432111026760, 175745251689195650972767484502293851966845758607737192347809779469471733456428882378923704680]
private def l19pArr : Array (Array ℤ) := #[l19p_r0, l19p_r1, l19p_r2, l19p_r3, l19p_r4, l19p_r5, l19p_r6, l19p_r7, l19p_r8, l19p_r9, l19p_r10, l19p_r11, l19p_r12, l19p_r13, l19p_r14, l19p_r15, l19p_r16, l19p_r17, l19p_r18]
private def u19p_r0 : Array ℤ := #[18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19p_r1 : Array ℤ := #[-124164, 2818040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19p_r2 : Array ℤ := #[-139949502480, 1181973335240, 2634302007729, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19p_r3 : Array ℤ := #[-35272606553902800, -75896762206037240, -90516665887130007, 1657286354360720160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19p_r4 : Array ℤ := #[-4425681262495713395760, -4672515036639514774040, 428002708038669329013, -4872497213018442757680, 89595047379987957470040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19p_r5 : Array ℤ := #[16325618029516225948514832, 1723275457790912713457880, -3065778413096292810583821, 37883906951316712340647824, -721111085044363980328824, 82694811927231171181833536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19p_r6 : Array ℤ := #[1218857466796551363987941701680, -4502883410008966363832186549880, -6462619422960790575433102175559, 8568932233345710207880147769520, -5727625548181950964226601922920, -4048717318254256333269774464176, 115090553830601526637239532911312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19p_r7 : Array ℤ := #[-9002678221743203970639209180854046160, -9534293447043112335564816341274309240, -9862857876787448289919090469221041207, -10251470781024066476513700217231184640, -10118026237797974604567718027773718560, -7489146756318277600218651229577394848, -2144367198971767644305046977203565184, 161443359376633080509068041211944468000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19p_r8 : Array ℤ := #[-107416703758696314285614579353851154693200, -113431038583293225993123728390847107573400, 138025040570227561363151866166999557202805, -113738134327804642178056036641420949102800, 386556224140007157655009462848926846059800, 823973395407623884190411849893693673879120, 191376877086981930570222625106661325920960, -71866511426508215788611638545497079930200, 2208201565423371925967831101798961913462102, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19p_r9 : Array ℤ := #[-6560384441729819472139409400395194036414050200400, -7017870982015215026250600686031890460594644163000, -7281547197304630701907604861462913899372183321775, -7383524321305197569367389306027683564360190758800, -7459018341939050268724484167725073615671606376200, -5518698323892015572231700507299938016817505410800, -1667974926574701690946896538177480658847624890400, -4698590289399193342199170156562361751581411952200, -4357640678989262501613732250147951651445064003678, 119433490100820371224030272187551123297924176180400, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19p_r10 : Array ℤ := #[43156088688114729507841473210153713716816375134990030000, 9378708711214712099249531897760556445548526749710832200, -1612430207115000902017102527271501816787454138302018415, -2299842861362086138936422045681455879048509086918936000, -1076533893032552711419174400405529850045883686072261200, 473340317597648863709853908431428796385827843183422880, -48194984963361272941930870056828941736113530081062768960, -5314330714429985579074025253480120650641624151096366400, -6390904830619899605362762237524537194217801742412764536, -4039172387501115914584575788084586103579625396034739200, 115945697014978672568383259880559841370374912073001134000, 0, 0, 0, 0, 0, 0, 0, 0]
private def u19p_r11 : Array ℤ := #[-4562669317465034293270407605400214104704523141320178474519600, -6261004068906895006139050489456827490286077681037662584453000, -6921825864252516792661671016750725669918661007497801333052025, -3424520306103971407076274318299618737047692294177035206529200, -6878396921838647154131493183514151348086064238162624599515800, -5044197981959065474481831019906396121145503501614530878360400, -3234368014131295633201042477513804172220843176088609436399200, 53510330280942864576798826423141581886476279137763680053300200, 25771290092023635816401119047729002463169633849258135095702198, -18350005031521105651498268923834534513708448273130308975833200, 11897698131773827498401107182687719786316199377423767564729600, 119711797859284370605040318518259016999156989255508489831012720, 0, 0, 0, 0, 0, 0, 0]
private def u19p_r12 : Array ℤ := #[94638730174906907289529032634512381003964034326815217359419116560, -22703395642466568675729999661432419480797385858000737356041251880, -61774817364746594393541906200215071295278698682103667448201800109, 260132373546699524361785395497068146395268544838847618132480840080, -44230381459792304205903193658868143931800787348103647191482959480, -28691091620546843952166945210209807932274962827108358544266536336, -162216580808590206247963767931748018436608783088798432777063134688, -64303458611196706815450273152121807102287381757779846964763327800, -209220993501621629571077897288133393259719432441804985481912152002, -50248594255175985429920936448092217995363701758042345265190770320, -59653405580424743750014220083273325675826752435881205109188590800, -73140838958744307250689761785976304027074685640519392197265925440, 1264681268726623918990064605651684576405080035701752637962236579280, 0, 0, 0, 0, 0, 0]
private def u19p_r13 : Array ℤ := #[-20810662375062133747614414859881095707998535363850823477608306670258000, -22003094766952827184329440277670706701123026652386926076436272645951800, 175410899480931727762927538519704310004962787979486561129714312139185185, -16766618115229501404496273314849561813169951855212542434809337564155600, -26175566999154897765512320544948357516446506496728676279839094081119000, -29813717452888641109499279283303137164649162293164742009442089459243840, -7644527146621486310027912656676106181220761830187529719232169339466320, -18735086139149825373688730575808954955281601949134063246068970615221400, -18441932509135150245032389147446381018454755424798505112858628134715386, 32288066659851320371473827925600246065970344995767427603466921220141600, -14700861431424136971123706091263734490547187533131345162279968357672000, -18024676513413440089111285851943965239320125914743568949334463192889600, -10607993187379681841710602510435948204512913754007428187513548034688000, 424038065828164097403583028672984005565725607593616936987643803853709200, 0, 0, 0, 0, 0]
private def u19p_r14 : Array ℤ := #[-6318008792425161493674372177552358535476997988766028265597634507613762343600, -6713381864408685491683266221730887666156879220559911168538623357134287696200, -6951676468571843031547901592562829491179063388468204653418039152739557712785, -7166774707703811425561824345251373679305675993390590971423684100139954606800, -7128056845453871706831708174350306394073558412659314433559791229415511924200, -5275301468552201318098847546211429210575930684189782829493860486007755718640, -1538400363091825963574796758777390455416407132922839132989353291656407689120, -6384947806416196991672526386495094975999493801485148418010394143154019560200, -5140146451840223806612828925057492916549068089571728241825838697079906346798, 53721123654466865032212149950314430680066709914635695768855925237679773838000, -3567848763568676175324747137517303573972459038944043287322712079127990112000, -4374527309987546298317871192560301225852233417805711997917821003028697881600, -2574523646392268847886918762943578166337382019860941708985335749519144448000, -3078718280800960949101157351512851015647913494752322589643145274932144844000, 118407344403706811932004182587327621413400765770926410398654915482530206600400, 0, 0, 0, 0]
private def u19p_r15 : Array ℤ := #[-4867392056881179429201481056903813033755413216226037369413665599397495382852593200, -5774138942502404053388176611129891480577658203882940530168671621751469364554315400, -6166023316603923658936163860902025098232361732950268161739289123501507216336576345, -4774946107773376362082084981387945730986371209481794950044252533190934632277479600, -6229107942578886147537405930738547304292425059455666970371850946353782938487797400, -4590262332310580795230559225646319693214602561302415174801787806014909172335148880, -2090187942071048094662155734075512490214242761732797386596475479103342761049491040, 19852870142163501489259368509765873305772629877271021268529589939413627719979610600, 8606095911003462472678414458481915886433243913186737312791717098818087009357047094, -10995335892136361759302785847188633863827028711049765876141452436774931973790601200, 2042082689528574396151676848711624270724864159989661690915670332152380857293334400, -5498385798884080634386562260345134127673032854270004481917310870968661905122869520, -3235943738171521655614096470784943318279599683511296587052340680323129921581185600, -4429809344073080891786839567072481825251297676946130296624831770344593766055121600, -767279591736020141319387103165882986758836962195603139383283852326795738770592000, 107413052411895860454422196534639365973033299900103483387379154513474952102967995600, 0, 0, 0]
private def u19p_r16 : Array ℤ := #[-5061176333768631839354022204476049178320504900620498802333588095901464845819694794124400, -5346759887388186700940579577332603937082375540124103288930526040165841739316128160649000, 18541620019634151168383123799835870933102559801572222728561123282920155934597136359015475, -4932399020977101687652971448499870745831677094066195204640360107991557159930093372918000, 42121171671089105531240857229398599075593509016015068137686876942877512883241686078957000, -14382549374616821576176424913648283698373095578408413933903801753474741305900384299765600, -3479173199410808855795428398431855582976032238666703910717596959389976681232711636502400, -3074708287727581778235222905639121498160148730866275980289711465841472464090211508198800, -5413888638521656909634290744336251497799267326260022163322395416305858251573602707018812, 2663885436253869068480646355291227129210867323127713282617302389949315070857920875336800, -2563083479748863975172404398760578213236681912512020695879034476705765961216578196260000, -3142587991516893398148321169776338500890263028484786064321672301441793460723286417168000, -1849495161810216677746027892856744582768412354440674139272290977527669975215889855040000, 3162818990428085941213643163718992018944279817407131139148837367025349015626401656952800, -1842070831159478387404340088109671942497914852752380388287202064647508260568197562462800, -26207281005768823408832654043700520346296502709426648497753090393124699663794749374461600, 104418851926757145275877866886573360683228881053198354962734395908324675086456176059348400, 0, 0]
private def u19p_r17 : Array ℤ := #[-1503445248024978936357349862398901192935852169778733613193071002051813308846672101417180684400, -1677367380916931426289656874108599493293876736180105334402288837597156691917711437348845370600, -1761690913037929031935578138760180744028014319805395125660894678428904888634329985457842723205, -1606463702514713124924614992623825366762591332691079228713797085629505891751440104640839919600, -1794010435778602894401881271866466141168214550300082422632472612269407711929564091054450713400, -1325084999860824919243823465553824567779271821449481681623680891845202773591911494177004911120, -486073922971746026496325302915606144523243634733169613680384858730524078601915490186185844960, 1765087399311562581096343865575050876435694233770606661533412826632091756791647812622598294600, 442957334598322792530178238624091438829003503086199860228671310986346531945709565450367961054, -2389824762006402743727252216011031577958781176512438661782045283841728604191302948693637814000, -618471885840471809804661707011342644032395615563897683602842490216989005936748464545630132800, 13532674683955574813783074700391569110485097623958227705062293869508755738597119035451837471040, -851532169634899307688937326515323689943428042995792764983912014485573157007385035713140303200, -938723394860156471166992796127724378521613617123052957736085957680973001015108813922207679200, -1296147377805485789143406475406759453197194737918004959635452028011081704128536170892790835200, -896569476342241469947005668923415173031331353123960624799790948444811322771709468646551605600, 6359913599197230845278804579794014088676766621793618775968808661871122645972990926801061104800, 31523228527335110138585279824989788039501377745690818577402222698470436227144946777329418045200, 0]
private def u19p_r18 : Array ℤ := #[-123533104163543080591175451408093853088864862598084052928076874087403808411040090074285789242000, -133966751572028337977116030139701227951223427520484017871782676897353604415212618402936941691800, -139561099274939778417443235908109328900140963197816096212190000860051569223815884102965454879115, -136778281835423793574325260136170194650170370471168540526238741776094286863508423325975623744400, -142682984483359077999342471855271373812449441627349328128649872286768675319294632602600318494600, -105507551506678477532782801040973284268317728815063335968196032134614795955291620025035272251760, -34142260521106054563956621181403875759636522097098513508222682846004772800380766277466090050080, -13639446793935177273994072807409181906799058968957196727237465646216608929355778974284477982600, -44092970759369138969401240095860801098408727077347571040418230636687971422530580917756195090574, -159797156282487734644091059715735525730011637220131956544437095262618685304846692333268229463600, -96206548222143641337511299450049492079440614205852495887779573724466724094925782991708345221600, 446535224820439854618362738281879534332351108769056814691293012969868979987665341990310064509280, -85429013373516450294371349495141067806335191869467909059731398976181933909668686016014893880400, -99016302835962784953539055193437693629865133312426931694156619111753960680606212296876673540400, -106701107480446346385481446501137243138234971259775565470205723464143577458753248155401203012800, -77494775593302185969102101672447542549392379896245872819604486160752496731029507387727900945200, 164102275999149778554289765253511434517072574554073839973303039693121540119745165084363157507600, -38156800302133417532952494352667185042356502859606109803906423240126297506989462973213626514000, 3517530089442055435507854318295404972821989577156732832867213507614421715273876205568437764125600]
private def u19pArr : Array (Array ℤ) := #[u19p_r0, u19p_r1, u19p_r2, u19p_r3, u19p_r4, u19p_r5, u19p_r6, u19p_r7, u19p_r8, u19p_r9, u19p_r10, u19p_r11, u19p_r12, u19p_r13, u19p_r14, u19p_r15, u19p_r16, u19p_r17, u19p_r18]
private def lden19p : Array ℕ := #[1, 18, 25362360, 3146530468680, 160432149006587160, 21298811669965504774440, 6360485427813468656295791640, 8849934900861665594089370417354520, 1156819240566132618131392054104496081800, 6540520638309767585398569301036490620455629400, 34775104506730692291545676558171186921672542743607400, 6349452199338002572843057692289752645450063128318978394600, 2357113489412446033119101150166417164323072385188982668405752600, 85722089114858189864855599168562159581802902661121808294979367105240, 8735852379606083270937569255669001120821952007292262361533052322327903160, 7829918280283793617491530511148358697589353118280032877854990197345532618598520, 34705838730218105276754596787097209734510392069417105929941519125077166238296288951800, 11123117195518712086884018006474294428281377127071974199228467055029856547875245720185044600, 175745251689195650972767484502293851966845758607737192347809779469471733456428882378923704680]
private def uden19p : Array ℕ := #[19, 2359287, 2659426054992, 1649681873302362480, 84112329674067555767760, 82716065001478034342015184, 123507906037281934367951682065520, 171848035904931822506027394764190069360, 2042101455755742107170488264236464083308400, 127003829754699066973269418687526574868007411689200, 96466139901670940416747706772366872520719633570766927600, 123293662806745333959466494268882416869349325825697922466342800, 1307726563926025059174477318112328242766440559302847584431511542480, 396321792007694364475182386822652384466535419969919827017121273916559600, 121166272505136374967904085576129045545800474341143678954463435710688016829200, 108600966547536217474607528189627735135564327750544056015848714037182537419961472400, 96273996637625024037717251487407659803531827600563051849657774052964059145033905552293200, 30855527100368907329016265949959692744052540150497656428659767610652822063805931627793313720400, 2437586640929143678992285010046815726780150671889314857864121641241572943040668598595671783911600]
private def udiag19p : Array ℤ := #[18, 2818040, 2634302007729, 1657286354360720160, 89595047379987957470040, 82694811927231171181833536, 115090553830601526637239532911312, 161443359376633080509068041211944468000, 2208201565423371925967831101798961913462102, 119433490100820371224030272187551123297924176180400, 115945697014978672568383259880559841370374912073001134000, 119711797859284370605040318518259016999156989255508489831012720, 1264681268726623918990064605651684576405080035701752637962236579280, 424038065828164097403583028672984005565725607593616936987643803853709200, 118407344403706811932004182587327621413400765770926410398654915482530206600400, 107413052411895860454422196534639365973033299900103483387379154513474952102967995600, 104418851926757145275877866886573360683228881053198354962734395908324675086456176059348400, 31523228527335110138585279824989788039501377745690818577402222698470436227144946777329418045200, 3517530089442055435507854318295404972821989577156732832867213507614421715273876205568437764125600]
private def cz23_r0 : Array ℤ := #[-2047, -2024, -2001, 3841, -1955, -2047, 9729, -2047, -1863, -1311, -2047, -2047, 21505, 897, -2047, -2047, -1679, -2047, -575, -2047, -2047, -2047, -2047]
private def cz23_r1 : Array ℤ := #[-2047, 9729, 21505, -575, -2024, -2047, 897, -2047, -2001, -1863, -2047, -2047, 3841, -1311, -2047, -2047, -1955, -2047, -1679, -2047, -2047, -2047, -2047]
private def cz23_r2 : Array ℤ := #[-2047, -2047, -2047, -2047, -2047, -1955, -2047, -2024, -2047, -2047, -1863, -575, -2047, -2047, -2001, 21505, -2047, -1311, -2047, 9729, -1679, 3841, 897]
private def cz23_r3 : Array ℤ := #[-2047, -2047, -2047, -2047, -2047, 21505, -2047, 3841, -2047, -2047, -2024, -1863, -2047, -2047, 9729, 897, -2047, -1955, -2047, -575, -2001, -1311, -1679]
private def cz23_r4 : Array ℤ := #[-2047, -1679, -1311, -2001, -575, -2047, -1955, -2047, 897, 9729, -2047, -2047, -1863, -2024, -2047, -2047, 3841, -2047, 21505, -2047, -2047, -2047, -2047]
private def cz23_r5 : Array ℤ := #[-2047, 897, 3841, -1679, 9729, -2047, -1311, -2047, 21505, -2001, -2047, -2047, -575, -1863, -2047, -2047, -2024, -2047, -1955, -2047, -2047, -2047, -2047]
private def cz23_r6 : Array ℤ := #[-2047, -2047, -2047, -2047, -2047, -1679, -2047, -1955, -2047, -2047, -1311, 3841, -2047, -2047, -1863, -2001, -2047, 897, -2047, -2024, -575, 21505, 9729]
private def cz23_r7 : Array ℤ := #[-2047, -2047, -2047, -2047, -2047, -575, -2047, -1679, -2047, -2047, 897, 21505, -2047, -2047, -1311, -1863, -2047, 9729, -2047, -1955, 3841, -2001, -2024]
private def cz23_r8 : Array ℤ := #[-2047, 21505, -2024, 897, -2001, -2047, 3841, -2047, -1955, -1679, -2047, -2047, 9729, -575, -2047, -2047, -1863, -2047, -1311, -2047, -2047, -2047, -2047]
private def cz23_r9 : Array ℤ := #[-2047, -2047, -2047, -2047, -2047, -2024, -2047, 9729, -2047, -2047, -2001, -1679, -2047, -2047, 21505, 3841, -2047, -1863, -2047, 897, -1955, -575, -1311]
private def cz23_r10 : Array ℤ := #[-2047, 3841, 9729, -1311, 21505, -2047, -575, -2047, -2024, -1955, -2047, -2047, 897, -1679, -2047, -2047, -2001, -2047, -1863, -2047, -2047, -2047, -2047]
private def cz23_r11 : Array ℤ := #[-2047, -2047, -2047, -2047, -2047, 897, -2047, -1311, -2047, -2047, 3841, -2024, -2047, -2047, -575, -1679, -2047, 21505, -2047, -1863, 9729, -1955, -2001]
private def cz23_r12 : Array ℤ := #[-2047, -2047, -2047, -2047, -2047, -2001, -2047, 21505, -2047, -2047, -1955, -1311, -2047, -2047, -2024, 9729, -2047, -1679, -2047, 3841, -1863, 897, -575]
private def cz23_r13 : Array ℤ := #[-2047, -2047, -2047, -2047, -2047, 3841, -2047, -575, -2047, -2047, 9729, -2001, -2047, -2047, 897, -1311, -2047, -2024, -2047, -1679, 21505, -1863, -1955]
private def cz23_r14 : Array ℤ := #[-2047, -2047, -2047, -2047, -2047, 9729, -2047, 897, -2047, -2047, 21505, -1955, -2047, -2047, 3841, -575, -2047, -2001, -2047, -1311, -2024, -1679, -1863]
private def cz23_r15 : Array ℤ := #[45034, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047]
private def cz23_r16 : Array ℤ := #[-2047, -1863, -1679, -2024, -1311, -2047, -2001, -2047, -575, 3841, -2047, -2047, -1955, 21505, -2047, -2047, 897, -2047, 9729, -2047, -2047, -2047, -2047]
private def cz23_r17 : Array ℤ := #[-2047, -1955, -1863, 21505, -1679, -2047, -2024, -2047, -1311, 897, -2047, -2047, -2001, 9729, -2047, -2047, -575, -2047, 3841, -2047, -2047, -2047, -2047]
private def cz23_r18 : Array ℤ := #[-2047, -575, 897, -1863, 3841, -2047, -1679, -2047, 9729, -2024, -2047, -2047, -1311, -1955, -2047, -2047, 21505, -2047, -2001, -2047, -2047, -2047, -2047]
private def cz23_r19 : Array ℤ := #[-2047, -2001, -1955, 9729, -1863, -2047, 21505, -2047, -1679, -575, -2047, -2047, -2024, 3841, -2047, -2047, -1311, -2047, 897, -2047, -2047, -2047, -2047]
private def cz23_r20 : Array ℤ := #[-2047, -2047, -2047, -2047, -2047, -1863, -2047, -2001, -2047, -2047, -1679, 897, -2047, -2047, -1955, -2024, -2047, -575, -2047, 21505, -1311, 9729, 3841]
private def cz23_r21 : Array ℤ := #[-2047, -1311, -575, -1955, 897, -2047, -1863, -2047, 3841, 21505, -2047, -2047, -1679, -2001, -2047, -2047, 9729, -2047, -2024, -2047, -2047, -2047, -2047]
private def cz23_r22 : Array ℤ := #[-2047, -2047, -2047, -2047, -2047, -1311, -2047, -1863, -2047, -2047, -575, 9729, -2047, -2047, -1679, -1955, -2047, 3841, -2047, -2001, 897, -2024, 21505]
private def cz23Arr : Array (Array ℤ) := #[cz23_r0, cz23_r1, cz23_r2, cz23_r3, cz23_r4, cz23_r5, cz23_r6, cz23_r7, cz23_r8, cz23_r9, cz23_r10, cz23_r11, cz23_r12, cz23_r13, cz23_r14, cz23_r15, cz23_r16, cz23_r17, cz23_r18, cz23_r19, cz23_r20, cz23_r21, cz23_r22]
private def c223_r0 : Array ℤ := #[-96374807, -89502039, -91292175, -95515711, -87292406, 65071761, -94656615, 507075595, -78210005, -93018831, -50694599, -8146071, -92938423, -87282355, 1674285, 206433257, -60045203, -52260439, -89662855, 55029225, -5014391, 256540137, 80082665]
private def c223_r1 : Array ℤ := #[-96374807, 43949849, 182108779, -78834225, -93833491, -53847439, -61293643, 55029225, -91292175, -93370087, -80623303, -39666007, -26212479, -85438790, -70779671, 533753065, -86209543, -68020407, -90365367, 218689129, -64871799, 130460393, 17042793]
private def c223_r2 : Array ℤ := #[1012476905, -90077591, -83780375, 60344617, -71185943, -89231191, 182412425, -94588903, -54659983, 61821585, -82087575, -60043087, -93226199, -18015095, -92802999, -95481855, -17276611, -43557331, -57194951, -87265427, -69966069, -91820117, -24794230]
private def c223_r3 : Array ℤ := #[42231657, -26284423, 43805961, -68121975, 183986729, 51787513, -44200595, -59334227, 463265402, -75517395, 199949833, 47855985, -61329615, -82248391, -22293647, -77854517, -85946101, -19927959, -89311599, -86031799, -58151383, -91203303, -85126151]
private def c223_r4 : Array ℤ := #[-96374807, 13589481, -15052695, -82629271, 48943609, -94775111, -68883735, 46963033, 194262025, -42679191, -95341141, -90271205, -41392663, 49104425, 181637969, -7380079, 484898857, -93323006, 11016425, -51877443, -94307475, -71960399, -84167603]
private def c223_r5 : Array ℤ := #[-96374807, 497463665, -17549575, -22144998, -77330807, -85742965, 52084811, -58523799, -58286807, 51645741, -92436931, -82197607, 200544429, -58718471, -89976023, 61157161, -20198807, -89286207, 199666289, -17608823, -88499055, -39666007, -68020407]
private def c223_r6 : Array ℤ := #[-94209081, -73351669, -50328531, -23922967, -4282255, -67800343, -90077591, -89231191, 53158681, 467107529, -39225879, 48952073, -84863238, -60148887, -82087575, -92802999, 185366361, 114895097, -78261847, -59937287, 9260145, -78156047, 189947501]
private def c223_r7 : Array ℤ := #[-87711903, -73585487, -50796167, 184769649, -5217527, -16728567, -88511751, -76463247, -52666711, -60148887, 62917673, -69493143, -84980147, 44197421, -56551687, -86419027, -78261847, 471491881, -26088693, 47209547, 187558537, -24582630, -59937287]
private def c223_r8 : Array ℤ := #[-96374807, 184274505, 460592365, -61293643, -91292175, -15651523, -26212479, 205350394, -86209543, -90365367, -73534703, -52260439, 43949849, -74502773, -47350261, 55029225, -76044279, -74317623, -84355927, -20672791, -50694599, 80082665, -8146071]
private def c223_r9 : Array ℤ := #[180838121, -94800503, -93226199, -57194951, -90077591, 199949833, -26677999, -22293647, -85946101, -56825709, 496274473, 192086777, -95587655, -76784879, 51787513, -59334227, -76600258, 56518889, -86579843, -75688791, -19927959, -86031799, -73877495]
private def c223_r10 : Array ℤ := #[-96374807, -17549575, 60192794, -86521653, -60452533, -75111123, -76668499, -20672791, -24530259, 182340481, -88499055, -68020407, -56962191, -90365367, -83577239, 218689129, 47314289, -82197607, 461055769, 61157161, -80623303, 17042793, -39666007]
private def c223_r11 : Array ℤ := #[-79048999, -50796167, -5217527, 465914105, 85939753, -75688791, -80648695, -91203303, -8958615, -23922967, -55002775, -43694342, -73585487, 184769649, -86031799, -93789055, -60148887, -69493143, 44197421, 182130997, -82933975, 42878095, -25665493]
private def c223_r12 : Array ℤ := #[458051049, -93226199, -90077591, -18015095, -83780375, -58151383, 43018809, -86818951, -75517395, -17276611, -19927959, 476216909, -94800503, -57194951, -77263095, -91596879, -56825709, 207246859, -76784879, -89654391, 55436026, -93014599, -60043087]
private def c223_r13 : Array ℤ := #[-61723191, -9548979, 77276849, -80648695, 250928505, -55002775, -66005446, -86031799, 43805961, -90077591, -13630743, 8986123, -52961893, -88511751, -75688791, -91203303, -93226199, -42611479, -92443279, 460636801, -69493143, 182130997, 45043821]
private def c223_r14 : Array ℤ := #[-27071575, 77276849, 250928505, -64922583, 598231817, -22293647, -35636085, -77854517, 183986729, -83780375, 51787513, -24259411, -9548979, -80648695, -59334227, -87114662, -90077591, -58151383, -88511751, -91203303, -77263095, -93789055, -90750479]
private def c223_r15 : Array ℤ := #[-96374807, -95291944, -94209081, 180838121, -92043355, -96374807, 458051049, -96374807, -87711903, -61723191, -96374807, -96374807, 1012476905, 42231657, -96374807, -96374807, -79048999, -96374807, -27071575, -96374807, -96374807, -96374807, -96374807]
private def c223_r16 : Array ℤ := #[-96374807, -41392663, -55713751, -89502039, -23715599, 43031505, -82629271, 9945729, 48943609, -69526999, 181354954, -92240143, -68883735, -23635191, 111934813, -34551635, 194262025, -94307475, -42679191, -65463221, 459084715, -79836151, -88105479]
private def c223_r17 : Array ℤ := #[-96374807, -68883735, -76044279, -92938423, -60045203, 527754205, -89502039, 95391925, -23715599, -82950903, 43031505, -89976023, -82629271, -60004999, 284992931, 3840011, 48943609, -93175415, -69526999, -46267398, 182437817, -70779671, -83577239]
private def c223_r18 : Array ℤ := #[-96374807, 204875881, -48299287, -58718471, -69526999, -91058886, -21062135, -77449303, -42679191, 116241931, -94405869, -89286207, 54250537, 476879217, -93175415, -17608823, 11016425, -92830507, 328858669, -56991815, -92436931, -68020407, -82197607]
private def c223_r19 : Array ℤ := #[-96374807, -82629271, -86209543, -94656615, -78210005, 224352603, -92938423, 1674285, -60045203, -89662855, -9345843, 45431049, -89502039, -78189903, 98640514, -45184535, -23715599, -25471879, -82950903, -70779671, 77683121, 470848617, 187236905]
private def c223_r20 : Array ℤ := #[-95291944, -83780375, -71185943, 217064041, -45997079, -82087575, 461199657, -92802999, -12945159, 220017977, -67800343, -23711367, -90077591, 60344617, -89231191, -94588903, 61821585, 9260145, -18015095, -78156047, -43557331, -87265427, 46786347]
private def c223_r21 : Array ℤ := #[-96374807, 54250537, -72337047, -77546639, -82950903, -93175415, -58718471, 190300873, -69526999, 9933562, -94307475, -84167603, -21062135, 190252205, 459650745, 81614649, -42679191, -90271205, 116241931, -7380079, -92240143, -47545991, -71960399]
private def c223_r22 : Array ℤ := #[-92043355, -84980147, -73585487, 44197421, -50796167, -39225879, -92443279, -82087575, -74520759, -78261847, 17923049, 194278953, -90677477, -26088693, -67800343, -89231191, -87318327, 326165001, -61231750, -23499767, 114895097, -59937287, 476269809]
private def c223Arr : Array (Array ℤ) := #[c223_r0, c223_r1, c223_r2, c223_r3, c223_r4, c223_r5, c223_r6, c223_r7, c223_r8, c223_r9, c223_r10, c223_r11, c223_r12, c223_r13, c223_r14, c223_r15, c223_r16, c223_r17, c223_r18, c223_r19, c223_r20, c223_r21, c223_r22]
private def l23m_r0 : Array ℤ := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23m_r1 : Array ℤ := #[1, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23m_r2 : Array ℤ := #[4861, 6144, 116664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23m_r3 : Array ℤ := #[201483589, 254662656, 298776504, 4835606136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23m_r4 : Array ℤ := #[1089018798545, 1118366970240, 1120520970840, 1083780225231, 26136451165080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23m_r5 : Array ℤ := #[47347270304340965, -29921994316999680, -101737973953191240, 47487428736324213, -232013276992415160, 1136334487304183160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23m_r6 : Array ℤ := #[63043553272014255671010, 79683108682011023831040, 93486186839515650813360, 62670307443206770716066, 53558816929758689593680, 65291838402415886394035, 1513045278528342136104240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23m_r7 : Array ℤ := #[700839189676969146011762957130, 885816906269347548466626539520, 1039262224765500532955366797680, 696689910478141576599667413258, 595399781721566170092013629840, 359688575960884657917694006015, 719950821836862510280344414960, 16820140552247259504282310971120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23m_r8 : Array ℤ := #[12021660368997410364742801785590251245, -167140895778300963194975831285194721280, -60747248931597133973670060758722935240, 854082808824237850150089895590500736, 20917141559765303477058294488495786880, 18991856815622759223370858917024275525, -20628960798579680560453513675752976560, 19597860613396752556968252510668184600, 288519848855937848753827242854166029880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23m_r9 : Array ℤ := #[1947566211100875620606053220381813639894645, 2461601892821184902901376462873043201710080, 2888012005093107653862106568012444053233720, 1936035754346901888902187595395279313071957, 1654560010424406972024407888033274342828360, 2334983739068504143948598110245931462763120, 1938897296873925352475977547388704982130560, -9781062444046597879025040716791362274661120, 2811791147869262608207469613453772996428480, 46741589066421014894545277289163527357471480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23m_r10 : Array ℤ := #[1279773023241340782558926055857975088165729754530, -3235106132398600192570270186048713820897035018240, -7397606171064182990539173721323167442490856796240, 1294926672360202172028633968452778123437257359394, -13629640097004956764032123870000918210169841058480, 2854765385486022144388432017512702097982711184035, 1364625357491433020592402827195285661464105670960, 2112527932999995470962340401495134152147147005920, 2209798016835042471633728672171969040457115181600, -1544990287221714513040556672385320957447030370000, 30714552557792178781414225340591402115977514108720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23m_r11 : Array ℤ := #[450244422460764853383566702398486482200075360968695509730, 569080792347035436985935778550977359933606874674277969920, 667659610174635116609991647475706847980540712359282511280, 447578775556279289034209785751538921158372787138723584418, 382506336408004476495053010092474105999539607901643106640, -82555439800024788641392582463175067053583263465052751005, 477031235522225510199186820928876197648081923275080918320, 236426588270836103420107322353624548305094050207317985760, 289643222325413140800460156057963481214489819760740198120, 400547374509878740548530247998438921121922525461815308680, -945494311662188572815667169504452221429446360490370070880, 10805866139058356481205600857563675572801808663248692233520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23m_r12 : Array ℤ := #[60157601676227760835488636687797046192910000453408683157493403510, 76035446348229451259667184490809514875383468995215583073367511040, 89206659495468240295121078080985250481339001372006834943959433360, 59801441962325949855519046239321652024885371403545764034266800566, 51107049141227512804922333295776426574541108557331534399916653680, 71469626889598902428102529880362065836718744327066845821983473375, 59920120648020323825732986766873483392759525786354767286572664560, -653143451955315565791587040016273037391209787902190787889766663840, 100563326968199938009345661623907293358153434288469700219111553800, 76244263644233111622815331915512360122168025873021793145791302760, 13283411581298248959957757314104326791619610097090484128055146720, -259012278200907042453549289109857420446154660132797190111888758480, 1443782440229466260051727280507129108629840010881808395779841684240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23m_r13 : Array ℤ := #[588680974160037590832835757153182184623782909993563382235831641586216290, 744055936070617354058206725354690669065731783377999057901038799816028160, 872944760929637638614910298865188298769962912973639405673071871901739440, 585195721399053094457877247582617553743494093505164857123612101802542114, 500115473964973398693599409485703640344643042609247581163895335778192720, -928068456207564223290364457918903644916271820743152909408050222967061085, 661643583499754150651078961618898953595387784178609677010384206451132720, 139755253748251227061075835245175558849773377033276985144063100324314080, 41664865819584009776956669662671621814225978748686398727475275758413800, 555667965454432944199054424511025642301505250708420313885248949979252360, -2843735048683633187931966623609357801640219200842130368075390551166666080, 893786491248768389894683150597270813405702349793926072192478032308415280, 758220636397413779705458569903871941699003126354719515283463738473303040, 14128343379840902179988058171676372430970789839845521173659959398069190960, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23m_r14 : Array ℤ := #[54079697496512036595051162224850647650332839826868224425561187993657280109834070, 68353355568518813585680794221247146505584235321184606227247055962359664471265280, 80193841273025062541393631571044421027770456877575539725751956834716182891525520, 53759521674146007886255299654786777025946040405136534660229465881576422947296662, 45943549617755792342498556200682740796575057429105153009235412740845166366971760, -235941708884704601029036785577419394448150087720326769291144775063654768570650575, 67753192922149797939405218831099563779816464925408207555391373344872799286933520, -18279057756569576485228234915575861159952207817987646317224173625055654986961760, -58096436439226024006518506630497875962627183339566428567554991243387805153101960, 56919800185697852436433141807884260530872408147499323740562391635060049322957400, -556596522677466961666930742110977625662721909373014486467827736736090246950562080, 104147290690139529668948012551889506025517306178394608933102269701414821801605840, 73986782108060370206708036933086804651612807695003492762069011012475923923130784, 78465303999803466291191294056617459400150941237989871032839407898978046977129152, 1297912739916288878281227893396415543607988155844837386213468511847774722636017680, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23m_r15 : Array ℤ := #[-9775525670704533104127279404023635824576857766712085570322570342241028622512648059116970, 1116659699587875450244233745390517619205091493315580757111897283581908002960618921379560, 1305207277135338624787202369175137144348127256949646600047279991740704038092990429085480, -394358730488349552607001591969568421919898971549221045167247245242033590969583489526399, 782210481961248210294560610381615557933258740810790429642222788343428570019914429000680, 525063426615119105057858556132415477003893742545931803831467807768581203077399412579425, -1586312919406266568369308552305999473147371889753459416113422295188020185543796134960880, 727389632290316194489755071386292662808628784867275344672040560614631653570122509816880, 983919515437893422822670557147008668109995523614044061981325510459021856416756042507320, 746445877273116413260956020273859403417117849954972198078533039933614879894209442087400, 676487531532831225973953430789712096990510869445781999290542600519416594083491842019920, 843183413788535957076050648472673792613641069019390366053247368913187652807765233726480, -3581125555353162104699020099101579745468880154768308525891246888408114001889910898083808, 219707449538810858003427566124030636920554616075450878325088049452857483206599672955656, 1205276669717716934806230894824600577412328149643484269131989488921828847604570230567840, 10664209822586763386320668440753057263174753927322275167624622191535667588195616064491240, 0, 0, 0, 0, 0, 0, 0]
private def l23m_r16 : Array ℤ := #[25823828427469788655116595323801892873496965583091194413201673662728266384298525784168224795, 29579731883182839586852335478899185253987061173966626309958222372777409427643322683861072960, 32432271288097838747153115543820872286973341706516326482511672758980497355811818336284617480, 25685273196314076560574804155552076982038794999944174128653505570920843678443825090784158464, 12658588022316078290080844573932560685419125756304242135707479106195570374730781367440099520, 32065714098204377321818681658162090165452973857310710996635595839084084201685520641696740640, 25753384470795623170938229098013139839248353858182064934047385675122939057129699246426929920, 21666051403578298140763589328336134981636329812978477726005137098779655330827711345560649760, 14282334597306293660029727280604186702740056110097338894530706113266928529599659520376074600, -52801143847482696401018050975161560889705862035758460939807626899301432439823707477805044600, 19417857973506000619708968607840439860243314703878978346006163295833173304376196862953756440, 25522278266897861687246214444316422979715636161479814274253515972271196192925852870495065440, 32562648546040286848019578020989739788192598947254305371390189967105565011309291490113259104, -279739736518681626787729118213693259974711080897089021341539938651550567635305439204686290608, -3351918224337855710362058988229844228204696897366777671562684859467349399432973499441880720, 45947276808516478517314067373995222856821058571982341641151560437276983181416028870192591040, 619771882259274927722798287771245428963927173994188665916840167905478393223164618820037395080, 0, 0, 0, 0, 0, 0]
private def l23m_r17 : Array ℤ := #[208773377909647383970410274437961056715810431181651810816324456367610350214432244399077356171389110, 251507282665890779784143708518555842034105304464051224879735860211628514884944501789960295770346560, 285892951100185420979046229754606132335868177130221640617013103896971301555433766606953864659896400, -2193916575742842139155473298390703063904036388656177835810622164148732707091496216396520768395694738, 228533307299858276742180136188132635904474780706975480837466097648119966589352056844788958182688560, -781229292125921464759388614016002957737370020429101730872047719111629535822201764904864167968512415, 365661515758184482711617896539437237843711772392434317428712135030604181629194484112217150923674640, 17013998499548917001276838005348058544360317365795999661485645747034851353338228163206857930362560, -166546959291649112026090781456190854461295709563585137200539791092699474078343825815896371117195680, 6301451438199967359894306056317928408809798445356963033969042064542933050457306077007852556296800, 289138797334451735215811442168386633824732787573205789712234486991996918915134520048922843081273600, 316190656239105591149598659084585967415872286103195494166569937042109868015507222079122112056680000, 340380601634244597085494624606085389065215173947866114016020921027711125942498106048281734799619680, -944682589312233626618523345409590943212871729365201198751730429506774963695268785431918743843874880, -294196146766383492621744655410506312854433891629711998681997195983196357017818822687962452812272800, 369104642822992716820249258971648904472813725290085994485061942418829858932010081889713375853061600, 140594393344833389127093790783277803836026775521417706909697768772202212071053507859084039945197120, 5010561069831537215289846586511065361179450348359643459591786952822648405146373865577856548113338640, 0, 0, 0, 0, 0]
private def l23m_r18 : Array ℤ := #[36848746927318562925748346611193139990504295612439045413262597362768371490229493523188811078298391639982470, 11643627912026602068288307013946238022097222394714333214312147613497679203660255513601730881766371026334720, -12268395078216511094967965047032867665539802635809279517069744592299054900363507216579545776267649512214000, 36794206691348433692925777365515148293941107015787886789154160585913210163324435993459761959218579034409878, -74631489280124281274919990091202776985621046862684467256486217387950680128427634880003540913831294115286160, 53984382573041742448780919299004210063804587082127325138742505496257906842215060227804576847761200758902065, 37322609577627002815419136396423231910599607336357832643648627577387300001840135761038157674392742451615760, 37669886074797377964980638903547157554825776792969223741732821721596243536867778805825182488871991045834400, -150573179415189965919713071056778908297767587725400980419842544628901722207913508808736927497995410771558920, 27416466653941866549331000690288752231165606530188255270689631292029280244901258839205489639394624168158920, 43270610375672250468839925114556550691727600916181411774995804301118451314356008942827251671347647236342400, 63698489110511539398373068173936069382722339156325280688573348956822100751013555983498673147122012107206800, -1788746471786471426011577699741162723909103240471229519795234637351813940818291935363615263437491641964320, 31410969864195673653537072477916438437048918737790192405824804422791633766766529614459740353376472344885440, 63231217592346907445718311458096727514815457193394576144353554956663334746800871342204115284643181675924800, 19780412122767569971283322165830285661900935296850280566461513488087349909696648997218166674966630128798240, -423708136351034706804895298432483522323099010420243425864174591382095851224869369902440879636568778850087760, 102679874730126044376398086244929444016388510359326181927942016570239158745659044251388685104956733614541600, 884369926255645510217960318668635359772103094698537089918302336706440915765507844556531465879161399359579280, 0, 0, 0, 0]
private def l23m_r19 : Array ℤ := #[860982431917092618833180026306323796944669913820573764624004112048862820832745577541792282564687271467990446098170, 1062722606768680459370310668141934330727837787065098248867316328387816688952164876620192078870216751451952823820000, 1227879888911268761235902861710039139303561676898399391407612513484821806679660705436812116262486284132689600466960, -4095918829210768271611019059466143162042238204267976542049401985774728901400996676287160954964996079788425224888482, 836961186432918610814120584028577614694425310801406021300202631083863612017277160089847713280905831619549375851440, -1090084980205601206769733923965091490929966167595783380335384683538544870447856920221030493589898727005349608905545, -8717609614681216940625429111274815959043864267840176493582748300011638340063706733301904432865234152666509256939920, 719416620850448938363145404556413011025671028764983942042279373769400485613569726250442713783748758549867378407200, 672577675783118820998639360292778212810580451622095310880122208414965487864618195637986200644228339650336871344200, 735114561172110767334856212691500260813178412650761133278790198186225132309871015134392763332241618074132406510120, 992345626409395273160515941965530140220840183749140081318739830746519358632653448492622860259100282231807511190880, 398560071180022906804553864402285214850564487465228867014123240114778428738761933849957746202900408577411527754800, 1811148476174055248948609773556041119116591573434292159776750706963403826582190208621298495167951600180850058498736, -1436535794962380536675113523809193094886952006151724428313441527415329783091025758441487349579775483835991750179232, 353223357610094599196629445205081482702011989901960625867505869659288764887170880298333745635252095794094877653520, 2105334099795940402842463196867275643922240962214641890504428934225318947970144360307740183392069235802920336454880, 710820391829420572547198088173986295507221764406072136098502938761936847531090290071981063365491822587204442944640, 1026684761856420131409054056635865469901143687924792185066707987739847804942988538669777292148739479912036810979520, 368278673744882034474642482909076204947245332927080199518730023961712737089896583427444716354039683913252090758560, 20663578366010222851996320631351771126672077931693770350976098689172707699985893861003014781552494515231770706356080, 0, 0, 0]
private def l23m_r20 : Array ℤ := #[2310033945464629755274417507360419180002285216848789642535260136713451974413493872201757071758989807781319194680758171570, 2919738440842354498334914866328412968922863684904127456024817584852386120303745392060809596561866566346106795334000865280, 3425509093682308458061395876194861262748448902709209066293209222006697680410890187001104891760827753274409587248380425520, 2296357518775477460701099956900561009093853555990480434660860816755111463186623973235900230631091995783353937653971074162, 1962495429990145700964093314899014256562421665927430462927119359883342045838875949666354605940843377882807134225647671760, 2593556475075506169829113376311377780963021235033020261924267567975068653609175893874886967834272453964725237950632412355, 2307893421703564850962120215451058079653960558064297029264234788319251386934486594288916600097345402113645685442242085680, 1836081726539645742357648806427354437350816937116917318891147612569551659392817276336455182645562546312005573556200467840, 2725943737220919469223527564074548087548770143574778321573258690096579465231331110304480470033970515919783330636580176280, 1937465681148463496202588459170619506084638289954589891317679963219204035692726523255827483551342721771085460383443401720, 1062853868043256432823913444697797525984268254674289799221837336382486313086867884298931154796669270686802718902551926880, -679946838486630062235082620058547315377286093757906910758220809968482303653524026640612164822623895767475638205040329200, 2976229162582932800117844980903931255583657188383793626603101701984846852321091843757629812321660412721204390877963569376, 1372102345997347759464427630507017409964478665306147318172236170211992984918636290531767684412829992259876248937659513408, 2575315232116302338380188684595019751369158733119824957087901207737491069130778910712396301687774343290707847270990310720, 3606622601951172952065558273156831068757316368792038346291175503295576894526772230329933144848423711095484751085469092880, 1129322198081065704224352478504828549609439023637513082230694989824176908248245645731729179584252218243004276869444658720, -206334258940362758051423407016366666344322604670637479228155994210284397169218821321457979047798057897519655751354428400, 2542283182480638858792757069179566350079434677181188672143150181270322897817004077378708875957338070987769895410504660640, -24113415863716969921863510720533571404666568330651808278143075488537492663455244958701695599386045309420238575100811578544, 55440814691151114126586020176650060320054845204370951420846243281122847385923852932842169722215755386751660672338196117680, 0, 0]
private def l23m_r21 : Array ℤ := #[34523062299164217240888017722107706013454372175033080064660589213699161757322041212603112936978831890034684758921640464466311530, 27271869826947252459372554629272493538709069975751291390309949101132438006195564339929223138860052346787325545002900510913523200, 19849782159127641807639345662217926842930941583039117086081477529997790610159446215319003776064067205561210334980832723326525040, 34395317387788956492540606000656798683154818531462189851655369642140607967285696934295608356268456933919847812542651970610747010, -20296006448619670002003305954345354226462123715846206648405470945606885813583075497254538415005150840887976227385448174247508400, 46171735786511605109418220749722702444333348059016353041715602774235638803723379549128105264136580650681031462639633141048566835, 34659514889596595540307165387948273797198755985205964748182148531111615155493038413148563436989153815561176549306314285877443120, 31676538903463780458543866382216082813641674680059173903537493126608881757035350368381149797373101289042126836584503617888710880, -49547877478606117938132902069537206675752848685553495292243071728057727343556288700121981878955519942995390334289290739296258520, -368866542944667850674436019704649414142112096860444997113841554847560157682264906408801796381081625949911297536940578605819620920, 38507752257441983382155612296996190844376607533062701892527798164415199751520073620185250142201137395258034230967860572133686240, 21438987331367739567990055423283243210736363197128683394294566562149340497249931954652469533206670983255956792848404340005010160, 49027520882412688258766572884125347109071283673448690439294219552353008199082927228561950861960995040387478813642993441395287072, 37649603190561447874889485368849760294749597934425416957496925680991224910626679138336547338785941405462189458478220783711234336, -141539783473930651958541000089878987572904852047067942213817963540387719212730308229248684820288138285007725931198358384729884160, 25439378138566370219221683210827407709372367485562494415010249365989849130353759536255936664288170414565670393457636792910183520, -167763200174773193957823038083530914752652299798451559625033370703989759623428745667276764998145576133485088614525865398317926880, 70131426596555355751983758292965181922922944137846843316280210839699892063776194390754957113636741586690901306729231184074379360, 12189242406871779222140396654806640394182220398673105661628411593319520932763025706427632134477089194419014065862025516099023120, 36472288286951403088642911444302652277577062148568644605670218868911462843892091725466544228843963546661343921820539686744804832, 47144253854928641492365780917604879301662877774931584258412295371792109789354608459025648742767047204431203782428023360224854760, 828553495179941213781312425330584944322904932200793921551854141128779882175728989102474710487491965360832434214119371147191476720, 0]
private def l23m_r22 : Array ℤ := #[74657261482998492202589287628642743808393523822790811731470657974068489372546905749614247628943644263652376935765091918543726071905490, 94362109555964356324358893888167253231592225954994187878657832255230775294163379741952260323437512930648056756498811920907766506024960, 110707952418418280893144538464303061724989735536297967436201416722192227334657603681495093157021692948469919563315534987125662362990640, 74215257344708769399539730329083711837650028399603151051469351580882514967381040627692387143443885407697358237903022919210997258898834, 63425273366056358718284102579560420114240246473275557699786098924263259274199979547065157449287265554713163155218148333678291192858320, 64318484237601984437455829434299135181498199070235962424296082223927100260694438137093372729984975584531108235574750634806000255709675, 75490249225129250364203796204519999386226782294554074807316647838951939090492602221653329856029575334452990020417434875616678778181040, 55312411990032737090407150738005918439680352349922825390100147973135660657875829142130911549040268365240353367121260333177555370275680, 80084571461463494753967156778223649869541155133855832920660685962073393489042239309710044718403842616443303613395594483813027846411880, 63376425300355028449506082415781350801450348260256666831351270987814337514474148561247839700039928732550332585238586804610634047310600, -3875388290131910279604958104567433728722357076290579447802842459759774988344457572818080684050368468315332143799637793907072478136160, -336679328681845927134066648521683484923298556538760206879791245129875576023821268942701863276464278861815774146917583454172396473601040, 114217533197444772293137367624343218277818448556030119393889410799916915082641705127667301525009024229265374429481412914290705870949152, 58223294168364192060012146166327956859786754555571742196645429607697997130920157387710882955775565716382419912420388858475399183165376, 85054613744626988967045545631401375418129780511502412023487504661241057757069076570216845639058387787602739618395687414779495217856640, 129662094750678849518761976713625376809252664427245684403971288147069021945704866500857911096067685981774087290553971900208132478540320, 46192925144645889887184761312141175982907999216808435571642813819286812114795819114740189302587009085721226851728962710759757836427680, -281345342757870489637107575527267282602324326178991358349433480510692362474000955638968477583826723843133829662322078191535015428175040, 67781747187663247210530852583654811721289466590835899159855485834884236316709471238293492325630072498964949815931530333250695322957600, 89539230908468280362501828089666447289857745863361714423998263567292517779538585502288376340606289721006832999063481296797773481681248, -102236888605654591957965044194507898845042931366159801794286981739119369427229693883567172915975246329821063596296745758480920758269760, 101851595501984633586495392508612815450781734600646994394604774006537524576215837443399908736095924825911048640639051937010806658759440, 1791774275591963812862142903087425851401444571746979481555295791377643744941125737990741943094647462327657046458362206045049425725731760]
private def l23mArr : Array (Array ℤ) := #[l23m_r0, l23m_r1, l23m_r2, l23m_r3, l23m_r4, l23m_r5, l23m_r6, l23m_r7, l23m_r8, l23m_r9, l23m_r10, l23m_r11, l23m_r12, l23m_r13, l23m_r14, l23m_r15, l23m_r16, l23m_r17, l23m_r18, l23m_r19, l23m_r20, l23m_r21, l23m_r22]
private def u23m_r0 : Array ℤ := #[24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23m_r1 : Array ℤ := #[264, 4861, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23m_r2 : Array ℤ := #[3383256, -36501249, 84846103, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23m_r3 : Array ℤ := #[-807546224712, 154537912763, 455878111419, 10326196633920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23m_r4 : Array ℤ := #[96591232566600, 95975700202205, 92057597524485, 86369655541320, 2338893833720451, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23m_r5 : Array ℤ := #[101133769370072301240, 96919862312985955355, 87270330833194360635, -1077182998434588223080, 133697977979314165641, 2505675645836663840640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23m_r6 : Array ℤ := #[-27826876209456031459656240, -1406145340371448398227310, 7088333881354889821587090, 6650368597025958536560080, 6231654038109017638220814, 6501219070477680676858320, 140534807477616278901416515, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23m_r7 : Array ℤ := #[2245488763725009143821688514644520, 2151926731903133762829118159867665, 2013367320628928221590745660511145, -4544735912441656287488253741962160, 2161982834203929785703192030405822, 3020203113041720325473080249338000, 1794660549681612434768726109599815, 53127067300006885383857461962039720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23m_r8 : Array ℤ := #[225798142582907881633430016146738632080, 233115674981428044464143025929271828490, 226414119658960073120624664446239104810, 212424721592743837571831695601470392720, -146616066065506622196164477059189448394, -2628246800363276790002835511474859262000, 322231697074133917691154822598151669555, 251227036305940128010143177718857528240, 6305517742945958243272502635122205789280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23m_r9 : Array ℤ := #[27106057172518412898410648194907092517128460880, 37389714827881758142763810777624037704547811170, 39224979510827096175058745976635348840518425570, 36801394562403052330712068169060663603707701840, -207092452162838021113014932757564208863295626498, 917980856309971854174524409177010935681273840, 42568132337838071912727892631219775961092900785, 40766075549223004636795534638850448438307810960, 78623106641934219212974630825924088848670490000, 1018037422820564685927625134391264800900648282960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23m_r10 : Array ℤ := #[17768368654682775425048129359532126124092991911894520, 17028019960737659782337790636218287535589117248898915, 14534098547636017009407506544331052089226088610345635, 15033595625190237503799422272803079117535008059866880, 15052906712416129023676452535128247517852784876388824, 21222867096797789917493374819360815543055385088494640, 6773256936063137640158363154263027931943899111441805, -12220555237394026895054854259205007664575070408541360, 28734117985247578745051221236659507348671010502429360, 8051477992571104343709047497269018722071134337637520, 433945227425008275118916677200282144737796270426596040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23m_r11 : Array ℤ := #[106858009597354858536366497369240791775484552336570400975920, 102405592530798406097351226645522425451506029322546634268590, 20170783403353882511045608794079572045914958122508494106030, 86160996186438224870771223297134303610727371498201847397040, 93586170167250059510347996402314970905260203264301117960802, 122415531772899423539640418642337018940272411361120112475760, -223764749672169806543269072677509576058507680450254697629015, -1133622780187528015452337222390259542918639172882185893907440, 211881551057738255701875909400909524378434422877574831814800, -177124895672897693434748946580674769498397336998340749653120, 208326317048236194107467512223593622103875364210229583416720, 2600149204125554253243836999205123822948410950953267081576120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23m_r12 : Array ℤ := #[-19564298284268854393454565322813995892302904495282476087741332967600, -2679192897841274044166037399153627868852354078164128744101119260670, 2818546377157487915664137521967180635153558015483291709072676433410, 2644397488839305895542642282184364412648111271830785977524626435920, 2394205766767508291693703441965233302071313400098816292332632471646, 1898421539715820257436126256709019815207607481244970791463917231120, 2368194608262365208393462828139134204071410420926615051441279092015, 2308154232261743475319811451730787295409898250780765200307244014960, -9288290521166163697298917956812129621630330457256218082198186194960, 3298792420597953447142848651877413465428190324785116009364631730560, 1740499642221557999000499598250347719419343150436001716322664176880, 2588551747325396503931770672846973560442984488595639133311004807720, 47055357835424129230440352082692014929745272211268500862722329355600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23m_r13 : Array ℤ := #[-11978378082908590978685527580334315756692626168564680995059530794015183640, 18005959361808106310908693702489724647079620746977036495778589558952311305, 26886105207520474297385987011614185023538028335553590469423596104582734345, 25224899498421100737695632292881672107779363697869864801923925916548369640, 24558125638310178730318974241727150557307586719651001252841567491641522367, 32218615192807831440464981840720970192079258676112060222271323561445546080, 21920458415486855858412857847359845580034176657714425826742032738523669850, 21683540536390266592453951657627699581176733050861903829498814993594265760, 20387843784916177024276547174513305890553537302052985783370417771268143600, 24103008783729821050763068875479667373917714471199564728264111514382293440, 35412193342556904700165194693712860424657991163897809648296714126645357440, 23773389243867380095748426725158218414453817603345987864293143058115791160, 31861615699657763803920082446429924075467877470754245604357226252106831520, 655803168728341278514111119700492955498677909700357632524802670174411987160, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23m_r14 : Array ℤ := #[38504744617516570055676427504093661127036981956730175790999565851483983438201857840, 36900380258453379636689909691423091913410441041866418466374583941005484128276780430, 34091781225609770226031749626785302260769963803213403417965955994843769963565546030, -188659805745683395670569660609171220127734151120528605936927054509417499457374448240, 41682859857794015711169908728074213424485413454248573978208072617578584267479816118, 57319110807204041171094544288627528324674501305177956567714204626282199704543026640, 33254860555995688749242707356067811664198208600561018735572470974472975713303923155, 22695888134181126290290706729849951326330620294579669357998540839685742471763199280, 60054473094683185283811750822812951436104589095747549817931028911020087289965346320, -406937629837280934392495547754032327508255243294358940367253239565678204385689658240, 42292467010609839495174191459067875095701698645402847488689785319727494145503755120, 27148903090760755029340778895774712244176640514650729007158794160184268703774805240, 66594749185829109771715281105506973090501428485390136063089198500404835929179575600, 4844087482599217940379367729223212413819162385290052851213924824032613445509391360, 855450276623437851748230296481202162763595236342781467253293214999790962559311968976, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23m_r15 : Array ℤ := #[210914372046715986973897664717116021427234022118151664426353638899260981188757739942160080, 202126273211436154183318595353902853867765937863228678408588903945125106972559500777903410, -2235218707888753264282276813698661644360726813665224311945738820745861264965566243213313230, 26250912394685939512842356448122519790812629142260327704663381017931604351486139984625360, 288217068586307798775044234438040090864212942596228428625935653942520846533550929304371118, 65075954851624170902781274002152999327227646758499966917886047353928266752552567347841040, 310750962997374685368723408190115549520461594379684894550631385967176116328260927433682895, 284647560236629671795244844150597069663468558045772955809018751901537417320280232294917520, -173774539154671971509727581505023541822401992055135164335455215690865872282778913450758640, -234499000021328911724973657093666851085523789501781586509292476929164140547443351068471680, -226872945420557488534813313075847213809263594555746769881527084330584043926499685345360240, 254431796607863648893533953353041216083946576013617373897604602679279160367679649345377880, -710180181224121879897369689198705511234121056301471351176978689928601814760242515914485280, 215458463224644776154225285826359624090701500518484893733553880327938532944553442220732160, 78502137218246599987226210662757015211147687149587891452894708582856743179364179950056480, 5286051337564021096382304218933810279257718819048540204706256773294293150722959956087208560, 0, 0, 0, 0, 0, 0, 0]
private def u23m_r16 : Array ℤ := #[7367423449752006142935071650757354879395323840022109202398523409395851279155026408380187240, 8271530779487554841982469142145957219047147256463178539450853622306871841380100996166568665, 8239612814442633656466949053120085547581525122274108729659698796727327949402800553640180345, 7730513718739779913452356263787639913492493159183467400395820570029007437968976523678721640, -18188957414130894617951688880243072371767427932438145630168135362443387627201570334935880073, 5492990898572592531281327450250015072201392407765654620449641834370149907353146869654938080, 7817132339215694516243195256526871726450253575876001601713163955438963208472251836607753130, 7602108931875294574850198372077911399006872749039351857782934137862912004232134423467712800, 15371152078254159080608885387066397277911827436554323733062538322576210772471264372998675520, 8121637397010650416278642265712714671896845234238212572509837349678088002834133440608239400, 853722267235163333655493219906444612887423375381453324452541170178533626079395123664239080, 6946350376669186167132807639678395526907407804567278630785159434527816117605518432523181940, 10635672653884474332035004041394623776778795092938184000317991403669073434394632156502856320, 6770574250579292601963627952105135970092768888274423244979348806313088542590181867885647360, 7876697670305332168466587250115596131553408546072965045829089063172794698182659331239247760, 15806701829503353939816118048382663159894740236796375495247051001016294154223676485912397920, 202090853893932815466885800988369730181656617442319899876337319454134050809361143709848046760, 0, 0, 0, 0, 0, 0]
private def u23m_r17 : Array ℤ := #[1670187023277179071763282195503688453726483449453214486530595650940882801715457955192618849371112880, 1600595897307296610439812104024368101487879972392663882925154165485012684977313873726259730647316510, 915785334980080439209536854207363348735841133525318250252878550115800887832494559382789115037998110, 1384654010567100067567186994330144965403580590834713437569821749231871199876926532924457976012900080, 1435429216297057182968840065519677434142980802084495234586736394603120871320297322936560213966609594, 1959951481578245360578814159190942474580506710437889051410365342519933753477275771426569458400300080, -1135088842453683877042936969800219859011210533371304215660008605295705116867042543280901773890239475, -8250039315525093124655020517115260358340635332843264249042018028349808827892038743879057724240947120, 2962696589670405765997874854421624115122195172369441002379619609531519615862902753911456760280675280, -754012032970923147594632210516626396604083462950355394512723571806443800616946738993191955181487360, 2752961067905762242485046536734228876583193225336422169955144815832400257602536341721843238944071760, -17429973772173041341780984738130140311802755444730381511683672066156014798374256139152060160220264520, -6049577291641550292729014775828362055049484971339399462692051731618993371457391757935115516887956640, 3598645410807554230953356402803680512645741675065571116456675166353577628861006594880026654294820560, 4485553707567525425754096045796222254692314482496982835675912776377560981797998483932708728206086528, 1535127143462229576196017960940709388921213885728646178628607176669335013803997398712491175573743920, 3975328958947614686560805961935163437063158911633742251439852063319654093422270349919233152602779040, 43008217673096601879013128770595197850667860603451898905483550365683331734957601955373297137770636080, 0, 0, 0, 0, 0]
private def u23m_r18 : Array ℤ := #[10800805157005929533682954551400041032878640628951356740575260585081105468557741140162817121142664867606000, 31088317510248733841117437517113118106302353943664988484955791717391781906998698248435308613688970377259270, 36363595764317454506236333818945380072916911345992614862666257878872634856743649543455405624891459513885190, 34116806487075132592789175843835748516866338112450500778773081048845545714228257459670771645655602730487280, -408704075771659672310025463643740527158324147580038544584584541961258298328911731215845704964460736433914726, -44526663950447547481820620962017682971252240823771136229067410701069511801888278209955778430192614559378960, 49092448055756721238896018551608847364019633017191000639254251665940058519490036599733794447659774793109425, 46021883382762913340679935585933023477172700045961001711499643318850747417085628947873714881957407041524880, 82685952883325386530878568427204316635612427943542221270566648311814352897378928557617571849344634874008080, 52015324394399659038686581270312293236232971611066314827413824751718637621990094698284181123033409739749440, -140764795303620165236310335168066970537072107890796441079904286518623335086264062090660173545664593918789680, 27195589264959741268978549528258287411138183962946250874034504060726072597792433819970999524819681139419320, 65825031933950808909025781735744728873818093955005506722019702110658982675822827804769463346630014358734560, 5616214460374135890299276730744458367473170792676281818762255109818002907046983766609005368876998918702080, -28057452854068430484639786106114038169279749181660043529757284425176898830069979060619791280390700356904800, 98910608053695092982222127093134459859351418386898527058707753176283677249548044356953079716344812968477760, -183589399876178176765710444492064399445217825544048585735499942285572152222385538595890157802571867333618880, -51441927207160032706052693173904254223906964062182504419758361887026898575146814854430210257961767414040320, 819513223767746092503248544452836129736996289389369864977346246389104554809293181240491690720382344003419280, 0, 0, 0, 0]
private def u23m_r19 : Array ℤ := #[2295953151778913650221813403483530125185786436854863372330677632130300855553988206778112753505832723914641189595120, 2200288437121458914795904511671716369969712001985910731816899397458204986572572031495691388776423027084864473361990, -11123767616447748276177345513205602613038318313743294445825425338982969047863892139462755116509423950753019286958010, 1120691538666940326571372348111565063481196921150637818512281290638946050892267193565111619934582160619855679220720, 2536565982691793737291476327707126189503522622487932254309255333039531469620107308358586827611987775690708536643546, 1733371044869317077186474775419337524088512079926488700809506890392896769450614324636476758415823815975346437209520, 2534908882457958618043054955377143087052489029689818437977500545690288265581268987488480814312361315165653561018885, 2386748119871816454306383536845335361133635288635238755626788958645186466882091919151111383343251341177440773591680, 850649823139771494202734488335770776064868142929046295988820592183491019766146378435015635839190261479083197139840, -410006373092390435384187992585048319180282705726032017204132326205413224647449937107355758685511192754365508810240, 311519977743340769595749336981633868484496416817585809222741248052586944202124506397086104340247317055018795969600, 2297899059265565440666512334166456190839721602192136428321405810493027718866891310819453581363122440683776632001280, -2708092566001701933537836233984703733691182360467535065447296844605940481190362105223077362925041400913727188060800, 2270574826039658150141678075196720262323308238213087747042140619580477069893900353909304360648826483740057263414400, 2048749790913347227475700641938482711420460614006535808071402737523893406236925304396912684348549680222950363446400, 4076990121141441171812546443045974406937377511111973888898745465677797457923774406739402248503074932438569247371200, 3017707581104338090925600599011476751038855318109618679930361776162750678113967936053951955516921221775773615175200, 3389866968252643186720914640077382111753474509334205136119837577529929137682638473026902075262472184199426466262640, 2575205001480372614717427617687513252945272922975790874112212814243983396460047797052078221924570635568884034884160, 56306519213475566148307946947161712124739780742468884188680820846508181894060991917489124874941069489243665877941200, 0, 0, 0]
private def u23m_r20 : Array ℤ := #[6160090521239012680731780019627784480006093911596772380094027031235871931769316992538018858023972820750184519148688457520, 5903420082854053819034622518809960126672506665280240197590109238267710601278928784515601405606307286552260164184159771790, 4485090004316479563796347317020120108451212318553378241280924936554018977035455712118604400951033101688385928425391197070, 5176973764706966435832832401261631360146646300921121274671172930497006769094513938899650724981818753373808858512926641360, 5243861173271951463138637928655326813286980289130893891747198713085768518653763582078542833908973229536779622751252423758, 7314756561952182830455816339954215977925148601308460879948388356676299915739182798718326553649815423008372002523620789200, 169971487882497563871149926702698913699926465682560279843104930077692927991166666525454941582836532281713897048268462195, -12967258727182131460267887993931413548128582082186454109797202531679276376871339908407441313783444575493561910542271544400, 10283596036017920222224058361544797195929396874560257375125967406242122415485601834965507722170931734893974100081901871280, 933905198820676822972146365647205262430301672903392943812181838778929325574369514206905587442368016153801180260559723200, 9225731169304535347218821864437495629208530399182992806602107773969202240057527805887073226026317107717307673934466332400, -29693403323187220999646235145504924890267495057131825517351646868169903735146104100543437272351863963010941806275662714520, -8051115764630449036162765849286774573913933596667512335156886530364284688007216091165252378491180634866547602910044685920, -61259068031402168381820212022895339997320200615841096382606118566755974837969327398319622934809232182294128456705467028480, 16905096149620329043006247696018082441061970453369499579456731541229724637482334358787583324511883504513179601271052869168, 8392345866414048370110140204601475045810924680013245386453267158832115725887915738200525985272901945817236353646849444160, -21848161592150845933938600712645937128723379427435169492041736774671092049008500306752949545724465788267838216350070597440, 217640140007828157179690278448878930311996853161657814888836611500348023132993567385758506353054911529740864888459862560, -106799482024086506039417115633751036800839507846075134648454883500009633316984354260435922819070618559779735289227546080, 2863405664303094220460467131656675090976364914824201909112877220778389765774835245634400842176805077229283158315881083440, 145696694149473034539989299911562214188939189878323134358850849106187408512723429370078276124714068845790036865540903801792, 0, 0]
private def u23m_r21 : Array ℤ := #[2488148634173997638982920196187942775744459255858240004660222646032372018545732700007431563025501397479977279922280393835409840, 2384475774416747737358631854680111826755106786864146671132713369114356517772993837507121914566105505918311559925518710758934430, -4898022316993168441077276711404100431511457318570302502164368809119006841436736428393245887026983480010246667454309032829722210, 1666917356257542041512207934000253312619847809102146468839665593061537375979251061388143250319068966904836752071644105037183920, 2423312175738819366359037238202223381120663634181286661961688260692442204705087692552451975728117497418473262208790439627849026, 2433859458704999237228447409899091190605538275023584696244936744495586042651522557024372347161368396772528572885580816636582000, -26326006580207089482614435744327838213339109506851788955500266235537769081158610496084971378151897199815233877237605787564300535, 3425577840077167129729743118455266061179328276481706940802884506371391271695504416674450869608368885754349626193389763016427440, 278741694557244025754479645367351174436813662992318944310903849264112828920664270386712780274730075994773774629874135565570160, 2287990874340648028862930164079821384298348524582334695004826520012594584666041962950816018512691562337847760531486190655884160, 3263866722715560076150971970463265800461625773701432720396302512655073847803166209275725624643560517652258622643571364185618960, 3594003786766147014327456609069837613069334135946831699019757821248739087602108732018749123193019832251115243212248817124115720, 1824517925835646347107938819242887554974490456383851618183046296038920056246068918125311844543669316825685187154363616254927200, 3782776159680219760508303316888760062351883210392255656654999191105242064545994489480128139389605223669685928082015804191357760, 4515075275296086412282248279871494585614749735376159059807221634520665672592906051384391553312824373553820880762970721258584736, 80510728745504732777692342636230580107226458647584133534911769011273355575350517767609157045335837000493300125982578786930240, 4824876983350419534550745101973788429577015517807845605819697884279689412588611639991495281045973648619036952857003489258862240, 5756960681456935758281450829799685652345821955811339909406393935301852450787420247167857720369703208756161508508305382188143360, 3982725526624941589243155825703146888723223205915031165676439522860462163401086836726025782288079289807142413601013279385279680, -9134054627369641413145962632389752175796031668921346438521264607217102807187149291353556909044182074818338881186920260144159520, -15789482828434427137582772118739219000666058940582699834009142096599906626418916590633856926012376727840049942680172085979134656, 63486667473901921740774742661146414823807555610148085303772546839189643507774506189576685892499581373432115260880921605766900240, 0]
private def u23m_r22 : Array ℤ := #[199086030621329312540238100343047316822382730194108831283921754597515971660125081998971327010516384703073005162040245116116602858414640, 190790779345440591184394846162087011954783449769354296647091681489286139507619870249014188385078202007111629946955234902945077739314030, -105583014499730646357660171215859855651870056833672860548366144859994914460664082385158487752501572922122609488159297190921445037802130, 151475848912742057514094497789961610976706545079817501533342797397401410928583310118261145222728042550913255961679870495870647938080560, 180872345815608622414059871512564280418406294785875069744818296525399215252123954766949418453475584177247712791675987297522053305313938, 216961441292219280811523432591813290511420117955603503278984200725251798662529281504363590516652700741701526567375138259980130622647280, -980076411856694074946673536427403110345252365396129337346523963780999683095303898614071215029480378809232703604085523127996603484714415, 209663547850044532347582984216801544316766353826940175411594275328496014197759186935067265723715144620074103464504461122602891783884000, 166927406340010470548981968898700928418185812493503540787600229685782784003188512316394002968772417858605386175302605280978984170958720, 166656978408218508958951675392716959128640613094930981297876725887977407397367168385009999868114884721452616644872346186257407128229120, 264664305185224105963951107903680237621695006688666725339884310303180316574452333708281594603083656928499947414957918167153390652108240, 222958099897356829482716056681320287817656758635186568085882296547207550896732876039029537620359410553793718478845382965245778585957200, 173346083747810065078130727107730080193332737256753384793886340198831918063583393353053367857948536593669563954279448753367500282601120, 246534788902856446460343505843038945301678298662896161262011684021566748374796938410600805180451322117068493589268740854962278009556640, 321234770786585177293400285611312881604248304579756706546755644692654219844192420342325159342319156327117077572790088823921958922714208, 151431642658215214249557758108918724481417046505615981861887984309559531119059597074277827150728072055867320269451874000723757190063040, 284965676906808663049683684143726125390681882697870150150328206310361575765247754136717855887845043308993496501237612220133770258648240, 360365746608579519740121984076609741143806460389000705271229040290806027246300650808809765456906818733067560851446967600474605095510400, 269137005178044491709715849447672724196237743308564688177489430735800702742902092364068456548705354972331466478003030105937431031735920, -279231478362783139883432724881742209854636014597707707928385322826564991317867886873924893773010801176791660005867143530905496285218880, -569161797261081253364320683827234348256702904001215567818126181730527896008667011312503991343052690695652521190148578290942397488976704, 368862172550095760154188331417474933814604036046519916425145672531611089624145948500392384133492720249080850210132198836782911378117520, 2473402681009132662151431255235319641394636335945418285870363948366004670554749860258422320045588276059845734092275717216073735633076160]
private def u23mArr : Array (Array ℤ) := #[u23m_r0, u23m_r1, u23m_r2, u23m_r3, u23m_r4, u23m_r5, u23m_r6, u23m_r7, u23m_r8, u23m_r9, u23m_r10, u23m_r11, u23m_r12, u23m_r13, u23m_r14, u23m_r15, u23m_r16, u23m_r17, u23m_r18, u23m_r19, u23m_r20, u23m_r21, u23m_r22]
private def lden23m : Array ℕ := #[1, 24, 116664, 4835606136, 26136451165080, 1136334487304183160, 1513045278528342136104240, 16820140552247259504282310971120, 288519848855937848753827242854166029880, 46741589066421014894545277289163527357471480, 30714552557792178781414225340591402115977514108720, 10805866139058356481205600857563675572801808663248692233520, 1443782440229466260051727280507129108629840010881808395779841684240, 14128343379840902179988058171676372430970789839845521173659959398069190960, 1297912739916288878281227893396415543607988155844837386213468511847774722636017680, 10664209822586763386320668440753057263174753927322275167624622191535667588195616064491240, 619771882259274927722798287771245428963927173994188665916840167905478393223164618820037395080, 5010561069831537215289846586511065361179450348359643459591786952822648405146373865577856548113338640, 884369926255645510217960318668635359772103094698537089918302336706440915765507844556531465879161399359579280, 20663578366010222851996320631351771126672077931693770350976098689172707699985893861003014781552494515231770706356080, 55440814691151114126586020176650060320054845204370951420846243281122847385923852932842169722215755386751660672338196117680, 828553495179941213781312425330584944322904932200793921551854141128779882175728989102474710487491965360832434214119371147191476720, 1791774275591963812862142903087425851401444571746979481555295791377643744941125737990741943094647462327657046458362206045049425725731760]
private def uden23m : Array ℕ := #[23, 6141, 79603736, 9898485760392, 2326144153692120, 2326076695511662928520, 134661029789022450113277360, 51646241565675210307898835836823960, 5706281455150770786464583247560172590960, 973440333897284056193799944824119620746701042480, 408672479057703834776106975269238900854138813973573960, 2457734220739161746336429439492538210836144703741119222446160, 42832212393474165714867909321711496889351920322826982408135303299120, 628711280402920147009468588639598573178200147873125692227868193214078997720, 885609126202881111280557832594154205921850585004794043192990014584131619078642730320, 4851030557074467700399646288493668492826382508717488281806133694683002567341428018669681840, 206590627419758309240932762590415142987975724664729555305613389301826131074388206273345798360, 38414301535375118650555490496584834435709119337423933190203699971640304439455532969430233535535596240, 884369926255645510217960318668635359772103094698537089918302336706440915765507844556531465879161399359579280, 52806922490915013955101708280121192879273088047661857563605585538996919677741728755896593330634152650036747360687760, 141682081988497291656830940451439043040140159966725764742162621718425054430694290828374433734551374877254243940419834522960, 57227418586001945696607164512322683842122562884739520107185120858744556426551852100170925949586532142039477438212449058214426320, 4578978704290574188425476307890088286914802794464503119530200355742867348182876885976340521241876848170679118726925637670681865743536720]
private def udiag23m : Array ℤ := #[24, 4861, 84846103, 10326196633920, 2338893833720451, 2505675645836663840640, 140534807477616278901416515, 53127067300006885383857461962039720, 6305517742945958243272502635122205789280, 1018037422820564685927625134391264800900648282960, 433945227425008275118916677200282144737796270426596040, 2600149204125554253243836999205123822948410950953267081576120, 47055357835424129230440352082692014929745272211268500862722329355600, 655803168728341278514111119700492955498677909700357632524802670174411987160, 855450276623437851748230296481202162763595236342781467253293214999790962559311968976, 5286051337564021096382304218933810279257718819048540204706256773294293150722959956087208560, 202090853893932815466885800988369730181656617442319899876337319454134050809361143709848046760, 43008217673096601879013128770595197850667860603451898905483550365683331734957601955373297137770636080, 819513223767746092503248544452836129736996289389369864977346246389104554809293181240491690720382344003419280, 56306519213475566148307946947161712124739780742468884188680820846508181894060991917489124874941069489243665877941200, 145696694149473034539989299911562214188939189878323134358850849106187408512723429370078276124714068845790036865540903801792, 63486667473901921740774742661146414823807555610148085303772546839189643507774506189576685892499581373432115260880921605766900240, 2473402681009132662151431255235319641394636335945418285870363948366004670554749860258422320045588276059845734092275717216073735633076160]
private def l23p_r0 : Array ℤ := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23p_r1 : Array ℤ := #[-1, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23p_r2 : Array ℤ := #[-411, -341, 9042, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23p_r3 : Array ℤ := #[-7222503, -5992393, -4620462, 158895066, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23p_r4 : Array ℤ := #[-4680181944, -3215015496, -1650345840, -4263684271, 102964002768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23p_r5 : Array ℤ := #[-21112300749384, 6592243137480, 34985732242032, -13958746170523, 98162136093456, 464470616486448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23p_r6 : Array ℤ := #[-38849722812209553192, -32232981700641016152, -24853387802586911568, -36779028896886418175, -43973993500142314032, -19844223246228971304, 854693901868610170224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23p_r7 : Array ℤ := #[-1238701150976130207452940984, -1027730152026424332704264904, -792436029094272793045351536, -1172678261993665527592260725, -1402085585653762101364379664, 20483840030015719856368584, -1051245294399628845239902608, 27251425321474864563964701648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23p_r8 : Array ℤ := #[-1720799303482011667737899529679356, 14292543119999417266264257164190012, -8439845078702741495102671328952984, 672604286158408960664568358427219, -1429739700609749441516658709208208, -1837825859106835736694584293794672, 2820729860824423600801351972470816, -1569140786113975629983709879714792, 37857584676604256690233789652945832, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23p_r9 : Array ℤ := #[-320469043085597651580609663810932279496, -265887940856907053987805098198364737976, -205014111555698446427429228962755402384, -303388012655228071148547254141997261275, -362738845931071072704631554737002930416, -216504207241660099550801666000377622592, -274363056447348059826097061032912269792, 1470278395084885115372229000708691068672, -189384670543861494329377323504953354904, 7050318947883148334773412603840510148912, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23p_r10 : Array ℤ := #[-4661762222017617074282880887413531426160270760, 6779026491547110636000977640821136940069233960, 18432525942820847875230306359782063881771438000, -1751112249668140190177563638185211056843124815, 48626592683399901089183479777511928114951314640, -1353631969516125438907523115884991864875598120, 1731002901867719580578188105167501687045207120, -1207658519482089130438295211485475013539523200, -3574867367444848078439472366085837005195407880, -13811882682830478485298400396607260417328443824, 102558768884387575634223379523097691375525956720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23p_r11 : Array ℤ := #[-1897415763955177284134126867999115238419543318548328, -1574254928245049766155078496320433810951494578162968, -1213836454696642749003349129348776731936067033922512, -1796283323544935759849200115419390316523724829703575, -2147684524663075861846342670805471604382661978387888, 1365464930432527667356801340699167534802425659603480, -1595891154299121421643782788186075441993740597180976, -1423497012730962861165524940394368894051102748447872, -2869255625447466502081209393180147914703567356299164, -1789584509800534361924056172532394912066794102515064, 2850777261170328874392300507565678385407697149442640, 41743146807013900250950791095980535245229953008063216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23p_r12 : Array ℤ := #[-188417475600283023552722854714420866095375472143937213459480, -156326907979796863823548645882281059217817605842050096811880, -120536576606065085687117187315741158404609973131630464559920, -178374806257390445492992018797187370264793374922590132637625, -213269703040355823156772976318295930455106885561282068704080, -125222129764614996407029867603819482054091804323905468335080, -161287473619219535692765094088741294536186192662107676456560, 1946158321036111087165326543196642192904191450077974188632960, -55791015311458384997451359211099467928482455540920482527980, -105851625697595275661122466619189481886819433087936082081944, -250974977126040618755832992897759362989157916220382095503280, -1085814522859475434903561920255431801110867260511881374569680, 4145184463206226518159902803717259054098260387166618696108560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23p_r13 : Array ℤ := #[-445167779898297754850411558335261956883671528854845053759314038622520, -369348449988612005849124918229499579798861292796842246549698508930120, -284787809800071892108821870984181125549777233675875951423331726068080, -421440294953576044032767352531305093322326738202444124374469308881125, -503885321250434124643360987998192762546669657799343570049890818267920, 946364635761524513310380877637874017770641343538107591612545734303560, -367675319104209632309998387005065890094746445538410751174423013073040, -154597815164474405780631143400709531357844979008175911568769043683200, -952019799821033295691489690013656236214089763113801469592435931290580, -365185613938309312813385889952942737652305079180363069185267418745448, 1931675259184670688712049247326902534050353786177803286582942132697840, -392821519241380214109234213000715436285525312238111184976021058595440, -158358142142741488762688277698380542828473405513574586384702236778080, 9793691157762550606709054283375763051440773634806591182704908849695440, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23p_r14 : Array ℤ := #[-34355775780698680112720743020487099649467963686519079555454308684090848390360, -28504427107586982769921589707995379514522081793437971115352601608941555477160, -21978468749024899665805872249263983056923624182771723232368823662809384715440, -32524609668930671165592108925496749727505580531812637637078360844684771594625, -38887295751772879772900047409134810642913638347010955488838328561509171332560, 169658874299397652630785999105548521560362654560186508549432910386860378352040, -27333538407937798823252408418397429448928336102220358076224816598806740675920, 15756213767593351612947295812556810380584628078349998588201601079716576164480, -116511067541808171241759975362171371345308998554272354957265503237066137083460, -19742848380753566382551687597381382165774267890207866976379852688938058229832, 343994644538617861666406817643001520613709282213834966690913396454503530099760, -32255523667391883438392917177652887649881106464612084752862083191613860955120, -14239680508080071716044716972327658494443491204406713599736719062278784474560, -36002000443581446532286751907860640007618341512494421451270553127834425257600, 755827067175370962479856346450716192288295201103419750219994791049998664587920, 0, 0, 0, 0, 0, 0, 0, 0]
private def l23p_r15 : Array ℤ := #[37542888059494786901383926706198026328375251908826657026250670004853694018390019294640, -15224204403688072547195428510218177748732867765136519475365235200670597736573406040, -30621676939211211076832050083774637836835596883088568677872850589136911602852308080, -4898610057620451875882933614818296605643296659122978060464608433879592277051325127575, -318525541062197563239004315578270673389209831595816743073527983556224283705330366640, 2250605567011070368277467163819590478045952639083842316941880524247485922290589175120, -9915167200544107779605896833175764927397667080931380935916723058753784827939163797280, -34800692955358377467452544218794824133063147280298660332648191737176037029023914400, -1818525381916672291264048702984778874100152195256659643449729338647311403020182294760, -1065684160661932798608930462960913969986040162617173217995880189041983275253405733136, -700975373520866404232222306816505653592570112428294441898749403159443683011281285120, 385414611179074774188414228223985653616055667555374325509162357177495457449252543840, -18934629988383403361330533483162994133979934817463401482839209811172567191605022465920, -4119037234519563217518303511902977863070107374276832531341544611804095418041143221840, 829945283367549059950941011438904903822946920432103739133968008247860053634206446208, 37542888059494786901383926706198026328375251908826657026250670004853694018390019294640, 0, 0, 0, 0, 0, 0, 0]
private def l23p_r16 : Array ℤ := #[-5251336211498054348486079932890232563198841153526795832752579768506868195302452433168668740, -3982156818938102851447270670926494279473573786332160667983505339459790561725703994333094300, -2605596703662173137724518273953274974642069972760369608549896272398995774819733886204708680, -4877725001135855008561342210535981291094080295896169886753484389281822729365692007605307455, -4046474101344987123772470371697284058895848337321911397616485762653485667672650112545841840, -3540399108253483556898677048579779267894990049809637114731243808190828362727733282644208200, -4294997696479240422442589019742723982905709918492860928141944858354339285360449105017091600, -5909000442878082837272535948064670604346405795728251980665691737789068859632245247285655360, -974929484538864042362698437394411460764126712699379843200933823664525363107018459215633640, 9165032907354138428187188550086259647776423674722777563565189007553892746579155177782233008, -5843804584907676545713791148017870854990065249820078509993083549443552216429622793454309640, -2064742754298698110860394220388389812425509408522947546999493667733772050864039225959106800, -1850273387815497640110139135368156821881287703218307338640745080268341938557190949446454560, 54632748551873847810826491520150733356353898344524832128059643965561498557872521192018309200, -9794135641496929554994360867215013114979548214981027340984650550492481699349271798693859920, -5424697038676600075337301516200906817608034732479393095913046811234659761030568521280182400, 115529396652957195666693758523585116390374505377589508320556754907151100296653953529710712280, 0, 0, 0, 0, 0, 0]
private def l23p_r17 : Array ℤ := #[-9422834156298664926373711836517466158447032373406844036363866270553076504326924083987797648515240, -7481715035698615541703052626075100867088114106703406578751196333229085075211726421917318651984120, -5351742261952894122147265308693373768778259134743597642914449892313970611972092811372799886034320, 99274956801412671334743298711299380817399280016676134017966967943419966154620337606132124996257725, -3630433554344287218363447389019586828503866607178252036178319569545831736759076492567233942167920, -56178552455032447218594606595807565519322761861978368488554843425706347720610014213384986320363880, -4424859409343221907080471890666203966273368285714609210085562322706003582780402563870874623429200, -20489167481532041546158272321355271111820165911799422562533118916243680265540767605669369635245120, 22734133440399836116410192949288297938406717703404421285941849680496894343331443810834518528946040, 3592838789825146296927948218545482079408989831492933683468140119134046965231071600024858410722928, -6322093776641128858719639271594622473997011460732047952453686712757675537443042583972647337515040, 2807290316389352159592006100346537227240010923253104724655315283474097969769287932121711758955040, -5752736821304128289126547850273248412078327115865116109817792546456775866930275737453071771450080, 46816137387364489298750226371572188619354406994941756688917637424084388512968274509701286110180160, -31729492045546313960168175840905189282340993841235583433752811132503762445497533203520710875265632, -13259226537182305329030011826344199693102676097087581867060326531804498046914448485246078186222240, -1882218133629596112624136621724365697388140341555159994073747286005009400444548685643593177118592, 207302351438570628380221660403384255485834712214950568800005057952167683095192329847731548267335280, 0, 0, 0, 0, 0]
private def l23p_r18 : Array ℤ := #[-678076578144242383065443603841345218745473055069762277107624217059136208880946288334769990572602834155240, -175431004402281687102900656630485908175025064531430791887536192410271249499612218960901562848872914919320, 344935557819235801685332926797116714587076697032585685378559271858189928674087474355770435842410948735280, -545128277863112238712433432227153007646873063463610327002041833570373154314426469614495168505206227506015, 1192609082464291524549153081994509635452578855890821083256903244989400727391138960684563313057643734468560, -398384153174975737028156623260147848912295403042989292728129301412645507341672775102154178665076219349160, -372505593774051903383324306074849183961051810007319864151732650644654994123565214455450720374471178213040, -630372657803612264358015628740325117132028200180907070700596209290809676576511974596808580431102400999040, 3197470989186465365593204426116416114671084002929759967053746426463160442098188979855083141974046315054340, -942285614088565346893411671797215181413134926167746829852478670542937576922968558065905887666119064818136, -607301435113095854233638238729155396752274110267428856024015414100606323270999984836746383773100900105520, -446282634172041424726816216609128443891162175252483701758657173459462186297793857281706338513245260145200, -676343677365883017851391391414340386863060696789511103274303720593520727875868033265380641889511290970880, -728642007019711970470253583278274659448054960073577600012252804506502132891045168035688091016157997306240, 49735079073751629206113264494281406672413997315741223420105789331858713380250446030000766952645054913216, -783376947326375765896775722188324022660734148017323423076816645390055652941961676928386222236536379400960, 6381589108338583287229251835552368157867381295709923463414360443111515090441233915179647895652996659339664, -274385806968794960865318150153240207329561796757133002764824294715605049680162758171117172749741511278560, 14917684719173332427439759284509594812400407211534770096367732775300996595380818343364939792597262351415280, 0, 0, 0, 0]
private def l23p_r19 : Array ℤ := #[-1144368820560115398385674141451319243974953765376530632443947054779975346505897741487652935219674052515939735560, -929045571273864974682935779069562500583072764916388615633731550555357114235526065879270550003968959098504197320, -691019120880720681200507418937409602092199741402463554946425587394786228507155839498434028334814844511322778160, 5486603677713136366152271579176523274621132992317479189619770690583084554423357860373198318134370313908429806075, -868106872967571468250005965871517280621212987168806877460249794160291650574857475364830047510912127623486095120, -3804185577261173031537944465275368510066987987584956083960770055665461739625983328593363654721535136258808930600, 12318281121233717289424242899858473558920289043615095700836508492044395183271335767462671033442797968062349057360, -1272987484645839698572614163912196777007646687964477908845774942606930597771195053146619420426764207167641282880, 1425288858239332395631141418547877144133450906591200663377693849019907026769506268306836101667996777567972607940, 209382911511799722193957725668340692135707722040766729543473755623098697936626555646582353292205156380207634120, -586790956653922434455020991365206416071496187989124618437917897942431219976765144324645436521473081626911858800, -1462114511701232025506923876979939665740112426082719304012605297469006739664952350164732355906598128047445074960, -370565126035143187298951521821055139939685363498848078300105064091674974872076450507316317007924656363175541680, 2742577936603150461018170152963616239941234236861207588947055459953361859566548023767771978301365803741470216480, -1957130437656013607741451102894896789782020190434090836893815481731687267869539826201649481793378536230065962416, -851872726437403098210510846467210611603993705790792199564599646504882295802249732371893359504811335837960499840, -217246968979674000419961328131927636658370801090534626045759480514556971780733597320211883028482354875235901664, -289609448367737116510239029551658822969782318643240093289209193298316649941623550662865826006645145363751197440, 1045455213415217813846862234273287619804720378035895143985604901265534322998840358812364364568884301206945086848, 25176114052322538764484831111929023367448982838283673913766835205159457623129750312728364574832829155350674182320, 0, 0, 0]
private def l23p_r20 : Array ℤ := #[-626047027887398282710201401234224305547242818205250684315550086855745988873793429554554621726720208713898945148128152, -519421013405359645752259556741777343531897326053504825672998977172285601474363891674216851602947910392796935025575912, -400501945456673959723899399799416698512610468460901849034053040256774392927740609745194506199953826117433104271055408, -592678661847341085542955386377366908444831609115250974289709394904389157320572483463624538018826408415639136699468425, -708622505961661634120658025870527444939973803980494345846862944687528046816579306429961405128936684924222570145498192, -374803689655314434198813305258692525156118865360204510781993904284474453643223920849759033399152985465696110198636120, -535458355178911743752609756466142877223116943686846110076772452812868188776832735558051042579524221284208035665186384, -706177599052200630649862605428704212930541345003775242614398236249137612311265934569058027121073892265012135029700768, -579072768612513124289411643844246786045245986554317711231075013795085958124745116263460575568644036401928388620590796, -662563713958183816336892830995568402966102525162198871294497442332029515550340095205240160471181730517138090628024024, -724339462149991317681792465788376684673742511906051174566132846922182451386214008913114566204186605875683097992473200, 376044729080755668235974234078024454872738780923316143733594044673250305983291645752964223213587228069519082208853424, -174301292843628035735949372884265337816542287781279843166422100987198956355007987506351053177531200078127212764968960, -822624744927814296880536477477355536147708356276648620877936587898342734352702043789951449917582527452189351035691520, -249585311361370074493604263868827299428166147833515485422866814868043125055994123088682298600723891737070112140014656, -383470180447633428998993155184871357222470062046719754223207636673685311470027228512377723548236934136104222176687280, -844831254501960767401688789188928513499010749479377924464860930665101123572893635514759378571989318976272977488956320, -497423374960412860316345848044254427095533272371930804077689277954798491073576352223221007528293818557345192466405200, -502961257943001758991516507014962867078369424035027717423310934054149099423181654338521611414555142143884271008438880, 6317752804555939963483607317166730291548838467732194460493115082331526334682633512893452172592558091511727330884472880, 13773034613522762219624430827152934722039342000515515054942101910826411755223455450200201677987844591705776793258819344, 0, 0]
private def l23p_r21 : Array ℤ := #[-8715916157538057091646096793897332813872364121170386491424561959218103620813648382462731522911073991459003099915832721880, -4743211469349583380774153243069838051993800750450388755673869484700200753905886508217755759832384953989449375542192827560, -571042212639398493798167991162984645746602660796345054750288074643664142079522402037714575013464776769274772038720124080, -7629185712286299498429222347966243240569427299952917045615809397747058808009604141676878918103666815648330467443737560965, 2732056184162893533049785162174867789584465277618028485673759833813876860968853649479561599068113195283314206003322427120, -5552441059702930558079709721290834093875154866419628924013522178598786967996321012343096949202857044974606685453540599480, -6125564838769017297974101555032674311733535950693585751597002861952340084976351875160632170892555179309998061633424018320, -9076872818757258789583024663855329686727498665806162704819421639872896753722376853860157760747376093673933555645319320960, 16689596731394704652812794979951769305212532135607162023955910861065825601548550400504272585674979082102035478143994366860, 88720393695552323438748070856584634845938161753179810877438387357099623076947142832966614871961217646887047742584071411288, -3908072979593029893591133369520271220016240589504810872980044289500744905304000548340553288527393934261185525279633276240, 7889071830605223945781785441809293556028349266058545858458227009007121567806244602229966347591469196123328978278742204880, -4518708359108411031006740049218890749394455269672068437435623357000173755470910978484217587302738518484855087708623635200, -5494171961826546522843872072750754262200033865844068676656848103174916783522378829760109574535601481774251940417879528480, -44615190829504748956633866041827013077922792181300432813714936153816541277249888150528227929358745298990516944900661791232, -13337942332983212557758789567048228800471616963383449172071868757453719743128925749327408998478533101292833606569919074240, 39346310186436146740784426556707455950116898403980108436017190750955551526896429204887551815929194661970167463353198214848, -3653883928263524056072523737467073774317452926612199481244663681803073731328299991883917340782430461825228453292637671520, -15318850642138494341504785648476505803486247168866476535473091481104693948266491271041795862554381982084458583863263292464, -10340643131466025627126099726868634195981307942837515118134250986160854619011304825485043997834567408946525868752280414560, 8507659697240820520050662450221458197945424163277619427050205501753845261249508935488461312010144615907236716121659479480, 191750155465837256016214129465741321905192010665748502811340363102798279657900264414180093504043627812098068198148319881360, 0]
private def l23p_r22 : Array ℤ := #[-20337137700922133213840892519093776565702182949397568479990644571508908448565179559079706886792505980071007233136943017720, -16873391620473108092262151700756637004633684636848104261987371773441697763894711021036934424321762869110008434305833501320, -13010305698160053581630872002484051451182151067952396565871213012741316154257653707572643533905500041424814392245234928880, -19253166330110875163862905726468764020830354822108927899801209693469081775558797125315843117541575877382037355682231786125, -23019602106164578184409575970404084048875049022306358824835342758174348600836578769377296245613508209763370191176508767120, -6813296188896281598965080925473967219155411852674035178307940102770100500787294003133238928870598091237311113934946886520, -17336550922072317566518957810008094076668463635113200181074776878663082255370122569511764766303120248977913438376979373840, -21403647001239783587872305484325664396888233721291995913489101012337316268366515207886981643288915414882528125569997667840, -21199671681886039492823459328950716497493472969623882316690469987740344414347050169652079947379115582409667412536864483220, -21054979038468995211381254011444471454455288525021424475801128064621758358385012539966219788262979041264400713683157278184, -12713016830706722106745766292687017718253203381022967495513630117381845153234981431781860473942400550087126646883657380880, 99256056303408064447016425479232316422322340415984441255307478147607626125580573349778744534761731195383093734246232060880, -4529741998420205392705852302516287599176300974859900564208977560455326477753947579315051169977680827630370005336013332480, -21378371871184037947331381976681515673406644762917544359375816046302130980358020714013258280458134723427496854715551221760, -6486223071659285495939787609423083857539181849897400435169462784790704733955175270828675576035612498462978074294700880128, -9965623049473097552825834116944436831497551972470152972752720061875733874483067614579672279571581444329076525927749032640, -21955474641996956423235088253441874208812291357470073500992805866124647999412359799757566730328858421555382138982996844160, -12927038668471209413901195898974084051358718682401737736370988955489303186020102241577067543645299756668286861816938337600, -13070957171422729712671530984304854989632664591822300320397004554199226795809644832949499637441459034035264434967309613440, -19848033535879976230156959571227289626603862862454925526313677001737693412828618590735755031826012332950907193022300850400, -14755839012016279323724774141176204849704863618980872164934041897177524994042614878396630354867120073642496151577787952904, -14128958823798534653826304276423044771961516575370942312414553070732504816897914219992217416087425207207226077758297254416, 447417029420286930704499635420063084445448024886746506559794180573195985868433950299753551509435131561562159129012746389840]
private def l23pArr : Array (Array ℤ) := #[l23p_r0, l23p_r1, l23p_r2, l23p_r3, l23p_r4, l23p_r5, l23p_r6, l23p_r7, l23p_r8, l23p_r9, l23p_r10, l23p_r11, l23p_r12, l23p_r13, l23p_r14, l23p_r15, l23p_r16, l23p_r17, l23p_r18, l23p_r19, l23p_r20, l23p_r21, l23p_r22]
private def u23p_r0 : Array ℤ := #[22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23p_r1 : Array ℤ := #[-88, 2466, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23p_r2 : Array ℤ := #[-1573308, 16837026, 35971931, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23p_r3 : Array ℤ := #[53070952044, -5532437298, -26079649975, 623678387904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23p_r4 : Array ℤ := #[-8751940235280, -9458647708824, -9918324703044, -10206736694352, 206918424964889, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23p_r5 : Array ℤ := #[-41337884867293872, -43216879633989048, -42988830828205860, 429521138660980080, -27469112418795619, 930119721507122976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23p_r6 : Array ℤ := #[361535520490422102004752, 49766494922440437638952, -57757485900445248618324, -59436998521803441416592, -58048620321278499840499, -18158090018729936609520, 1684155542492757301923384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23p_r7 : Array ℤ := #[-1819032640208447209644643835004, -1901715942036103900992127645686, -1952996587404023568786618787353, 3202047902917331478545256863856, -1859804641518894557167427443411, -1238331545179363665387050569776, -1935119980657315531269497066760, 40102927088658267932523653707908, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23p_r8 : Array ℤ := #[-2044309572536629861272624641259074928, -2288663073631075518091406374473543480, -2425451964249228323922707872123553796, -2495980954958347749946978271182060368, 677678029403884531154035826200031897, 23501915223776360857861538358923063568, -2022855190141046209162186297959577944, -2664219732531789912702694150605909840, 50999274882416984509271987106694887744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23p_r9 : Array ℤ := #[-44652020003259939453564946490989897609776, -65482507803823786806304574638700495777016, -74218992945557555388141414001643538905028, -76377184796418530224728238252189253830224, 322938336190730968053359639198907564791561, -134208652669173870550418219586813625757328, -66164706240432773700407462731334457336264, -65500135581941411496722395525151328579696, -41786927470297754341418626793725359250992, 1546348051005340557030658139991625254213560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23p_r10 : Array ℤ := #[-1521288405118415705240980129592615755403635024680, -1590437878078343691842842862755916471558345707620, -1513672870198951808086175350332702774320793722670, -1677340406943459351001762385013139019506233289200, -1733818240741232242505624617457224320067372841885, -1137829612687320098100604945517777728487717853120, -1335255415697589846606267444426683284982512915680, 281449663067904503767779395355863820430496207040, -1307207677921276896911938197415669022266616250720, -2002341349677999401850086734944915675677071427040, 34265398531103030042920081426014763817833180815912, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23p_r11 : Array ℤ := #[-390089706911544897845135142791938101866673910860350753520, -407821057225706029565368558373389833769704543172184878680, -142687223546315791310276596599611202428889235646975409300, -392286085778680234019324901511057004860118227223512734480, -439086530706732845477270635206414236216766527114695510075, -310277055858477603611988463718992795641017303669097491760, 648029686242195488416330806461980195556370988109663310600, 4046632516879443822267464748258227824806138923601079914480, -190897548837199838576833282996338229037619618961838611920, -1230019087136447591254201635392572251799892141468289651720, -293418788000456040827189893500898396373291302974713997264, 8636728666455034005876519706148152515756456625091568772680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23p_r12 : Array ℤ := #[337190030159510496119717293568380437755622991194068597834950813200, 75552204618628287633241468451952622149521942946692375664622668840, -13920051357607021840735977398264775777520959803402429845565448660, -14324828358900892446814397955398634562151541403558273563262139280, -12341503120220084577036427591751078086302682900169119651011581075, 8465014592387381566864380230224591951652296377285342486379895760, -15379681813243396853253390559822856615218325642926949833739020920, -16175868148514466733789658598605539946722817748360549944384939280, 136921712875257077971580653061032216344373187502356531163756990000, -8863476300059296539872498751206785053146367774421277619319466760, 36266061571577278545224664851763097245076186923341267334944432688, -10437996160402229443108120779542705056290107462364041264341368120, 730965486920956679878517893131673613531087538722669523967562159760, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23p_r13 : Array ℤ := #[76390791030547894732330623410330951801238034351491411225098289027624432, -108175770515286354428650008675468655522732181511727348063513311385272360, -174935015440749983648921472231335738956095100690381925537896397917414956, -180021898323025249206572349845301058628693097415630042760332240365249648, -182532941696984031546924785951564973921551937376002536560003079707448669, -107306691692308666774501120528797115298947712062378405822228280347246848, -199651324602207325191703752136032274521168643151165170461655187113314048, -204780934877961565320128330502556372268481433023573315055068599181924864, -46172031071083587119848426903817865816635047281108274327224197055877344, -166759642014566401826947616586023544433751527978574735527482023565792240, -41978808880935457505286764870237988585954502361430067875902107506338880, -215721995892732576815709109273116445502849243194736609137804808738152752, -175954503377275471388293410348769440215858443101135138995756518799060352, 3798094218029993563489607929902602232593201220583975422456728861988428208, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23p_r14 : Array ℤ := #[-201805826935824046982121644502341223340974818694613073308738609210349643444974640, -210978819069270594572218082888811278947382764998913667550044909629001899965200760, -214400478796567989760524784919052419320865725805634175440514955722725093986093220, 935780446719185066657269596601426198659150282540614370646796750087425482020421840, -182252883971943906350129249650911314560998218997549528582175518655154191880438225, -125194198624854808928942356037259006204221751279006472339511935003771263659306640, -179045408224708765111999935076720857631872006239438989481525825386030082649502440, -128531823904514340662402652829353646437073783721228187888752200196547291250472880, -200698131860034414525929134713348883014608204162880779219057201921725902570091920, 2138223167054479264386095215842792354159135199474860387698106295107849187695362520, 224711120123089931829074532342161718287521898195427038317448237015256618016964304, 6234342529631187531011023951449155355546346091177438323283446260280771210864200, -75275119834998264741837345420481995035392098745488280544067097425057765420561360, 114237938461640737404571380433231499171268528352358637564026753692229347111761600, 4978969770504626989708485761527868907714853628457130930698868704614563680421582800, 0, 0, 0, 0, 0, 0, 0, 0]
private def u23p_r15 : Array ℤ := #[-196548061017355060836657028050095549601493965875621910313900566495998751037453630424880, -205482063790871199965595983870554438219743691597241088055441501336725966993701522716920, 2048175516925075477188133855477869070896389063035727160977527318660485681360793500781500, 129002757646819185065484564524676155574644184975256203502752414370215000360431502325680, -173727306152214627930930478436277495501470779965114033901656661134327744250706235647575, -316249398579796561425851821836253138521367948346228248496050067996210873262191941190640, -159985997121750070783016775236391060419040871166654206280801933399128230881628289628280, -145326783634304488260735644529092806078465445051552056726176726731216942598637074148080, 310399248227007301865648906633615606204881508859726902545435709523907380142443204638160, 430998649438309898085180378864512511671706877398482711750667056066308698808150593229320, -409760354522782713297011410295605875458908720009502591011645571545884793803511394598576, -54656125171078594478457434797558842370694421546242224110040177591099362448702726887240, 1002152805696585553297388205878749980743010262244410479643901930257585239324805654490880, 76943633539543874986230147279293197260015632881314115263744935342330720412215031521760, 318320181457097581766739107927892917708174459683818666078786614135140275394294204824000, 5041139246055306252198192931799830838786937781463290761093251937795806745282422735527920, 0, 0, 0, 0, 0, 0, 0]
private def u23p_r16 : Array ℤ := #[-16867291911331750567337288744443426992994677785128068214801286216444060643311477215337763992880, -20406692517881439198216906619211443740590696722605128606076524980417689806945330155293446723640, -22100523151025199701682724455277928511079035342755721785522210497038582774787302945105459488100, -22743177639739356478986535540274629214952101242724319852579733376682736635705547513759012654800, 35886913122344648642627585643438645220716821342509304754111627984571398755472705580359444069425, -27413451125619528809475054019661499640481000285072625738237792543489351582420864106302334633920, -22511960063195608675078216552420314270454416455606762077473108676740645851028208686660536136720, -22723287515364119320789181618692636743391645053026408746527241424285037950978797472077927400160, -15541170095888089593065069726802557191930910644844253883249158769277946039611704587346807368480, -19272087634770545809311246899714732778876633552801475311117037987486039617475209510869365671840, -36337999803845484568858515414167304130150361091919373741590660401260461554313804653729617651088, -22027121468723696814162753721555237703462829191231365073967385890557563695462177903123760312200, -21582338574569529282251190853629612902946577761527055472933686779969882419122553361038730116320, -16724975480529905062397920645979967601354316300493870869198478764946894710050807954423396975200, -4566549785122567147366655368636380191809896089534081593489312448474538165202752403341468027840, -25080673960518661243813948595013345669200437335561051609274842603620922600806411480829413372832, 482642196301825620459371654909757188057205610913203382474153988939951494431338432947207715671280, 0, 0, 0, 0, 0, 0]
private def u23p_r17 : Array ℤ := #[-97618567608639078972696972359265601789625869773177781075134656919274729076572049505016443363983280, -102055775227213582562365016557414038234608863853776771124004414051969034943688960846153554425982520, -70805783175411181471462366399451586308844996291225877963048485278147717982857427080804380452050340, -103576182794758106111459978945398376782685184637496458926576573369846420000761035881111678533291280, -110666367726741352870967096707847216635570713321980335614905698375479286731703753687451927718111195, -74998257240114165831709498434552162006450774216914599824954334943779513918225592930776616211726000, 20539550227439663453397835107105320997462736176244890551678226343484877344100999437867988765850440, 444315287111071649640974034935163591790154772416481519987842836091237182916797190445487817983125360, -68405678343916246378535000680167571297538785730350370953139702073283952976206853979990119283406160, -205338789599902438087387251443306987802331872769780057436055968439358072120129604415456590289545800, -58024692018224026197643917388999580722215833763716372052116314728486755050844102700775761205357520, 1013895449250336776032953227363193437155714115029526178989861896027619028869338914861471324259022280, -54728367427734874465061184086149965346435601261568277076567633890131139523304643144939145556906240, -65065171959085716690455442397045500010387143201759546817615852843120512326620015519328233743679920, -57967057184291494896253011567013883483596570437231135049153163340121609068431012035848360243191520, -58313835040030494275200704220459659327468418220368054130743847805295380295808436880691998087939536, -41091346717343185364552308742044769575500775209403932422618108092379634489612319282167485017219680, 2205113284673161353150853679706897197442293046165138386656936221574438933238790517551200401516021872, 0, 0, 0, 0, 0]
private def u23p_r18 : Array ℤ := #[-372942117979333310685993982112739870310010180288369252409193319382524914884520458584123494814931558785382000, -1105942898953259326779738517865234051773866552818782273962535098023451156684823396274009854623915222507196440, -1386334163301335612930419306385541164398781417518888778585730973326961732207546082571369944217078928521231540, -1426646958922287214717674997819161578386590972196641704429770609551287541412465905492554149617120317724802320, 13815253238384773763247633843166928056057153147010940135596371778611462272139824415344359016931729018173228005, -4127452281480247709426378729205545633434578712650134018165387063600349170435976647859936095277812208453252720, -873074409927340914003276577239124189136051672029721000445058996991326994894655296858494378583667535091568600, -807820601780977775716949565911598908962908264064210565882074130239643000389888448139025943826819888455626320, -380497242623346053230625398514726736083170325418382752792834970235060204859692868596957599887855947822526480, -779724153124792515459413545079897013058184020690837329649387786366545291606036236903302798287179359572420840, -7645184651328297855383996343027303155126225717654682842223515817213065325641070486177667966877259261622565328, -240623166449262154557166547043645082446025761716480496240089727837135249887129143629580980722906730663049080, -1107579380848704965160952607398558208378191571291772453844250179665707202963607914478184974723727163505860480, 990352822064876039727399975201755871854140278563851754621918626019521904600407522171865050827945272419118880, 3551023061548223126373611830255570178037533779311799911254914079635960249480576937029457896226114315458440000, -1718433856749833425083577454253079975095210072064608069911104591719390894080843416787648669159798806884894240, 5849147466049371349957288298566224359905959009869004542014688407766478148837058793314151221601825476069423040, 2164400780864069680568417986613107727658477006496605962275641365896968586186479506669890590176523105830250816, 25065558652785392601494186066341057139559278440954897466640644816400613179479409425605734416672414615731916400, 0, 0, 0, 0]
private def u23p_r19 : Array ℤ := #[-746891383552235316679716656320561026567653157535748992775082777753063909486182592610941482386707264942070000742160, -780840991895518740165158322516950164138910119241919401537586540378203178099190892275075186131557595166709546230440, 3486434698400665246753245666573406739856681961926743061439124645156694258047465426717028802559524705436292137171220, -171817343776303974932333768304930054255664318147870183167594763519010333653009038027382918972009694859844705173360, -756455457743408256431554129456445586113363586458625789681109942258727623197438415967911594134914077869655634941565, -877663151724055517697398638207689126314082973500381674384249680117631857026393092283881230412646803207231484133200, -767206498955233260434383238988140427427390237936428012394111878857042176745912030418262059948664284901257867478200, -750588755598109036478708490086837617703269670472684791723912132301532535076016450193990360531465377985506264685280, 249137917443467153443220671221859560294932213745878887095038702825925297873296952212152043034461900528026577010720, 425372972681333871774734388446169134629399340933911515519572649890117879131056228735327782203799467856527164392400, -941608237721076732214601316113986430191862932256110417318576831446637270915165680360967903860153970965609611200800, -614636105107864401631357317482733195088934049113747940104469516661668759974410104407140231359847286106061834928400, 1485379330841622836475829643735941195426126774113316223108002269927731849848363586940037709519524367920158409084800, -351626827420755252087289596136769808324568032058641437935114371071484627478456987343316968689777886259275566054080, 161302516041154195313347636594203594673897547614691109561935756284038624440078459909425613972535083592908844130560, 542859735280458117875200872902261956938529393145676241598949781390700275858823620970735772423546565159478922617088, -717704161940447391242079183144211664187838989005496377613573716636267945771655296526296090725863196054625374880160, -859952607836973055569238348517752798534434975027558366122239730424887987144430947249397446905665296469793938973296, -604661484492872582804364549315558589589016385686843182567265603034995271851217689455772252480271992258224165700480, 16705528070896066861198025147811601312825283319806940411577437644148031908474003674037866924640505857026303792865072, 0, 0, 0]
private def u23p_r20 : Array ℤ := #[-18387001209052887563198615154249167853922521570688212598347706050953259693223313026017269240113772529927212019000523824240, -19222773991282564270616734024896857301828090732992222261908965416905680588369827254472599660118944008560267110773274907160, -16642192148428536243489740157732710847318053534526356179281471576219843103173940823418043458695884742396827493571172281780, -20018462734735281655335747272907621496368470100901214694066500821085738051012992670701030453843126513037831199408632466480, -20918699643317131413329811167982584423488742441114762423936889868628122301547470182362904305498536633213561306480525551265, -13877006161268805706979341397705504844625648341041967649747839143938741443204962837391375627435640419407437549795423903440, -9469433572024859481903792287933592469734437211987651309400415751337964932333115507056100894061041638339132825341193837320, 30164241388467609116044952014413554621958109234056062912645085303629136570151957998632600949096340477829075817630503527440, -14827878034135938748714694379138659528568819895611218781884145767913231665418305717358214411559889918678209909035892180400, -29026389414964211122784541545450020069823839529472381207205517346626991572349983078514219026495146232343291695567374508280, -9478717646644187610762398433522676334554477264810066946845337329524351008743572774529744463542830476526186806901553113456, 82911823935536413788578822187817236853989565186883342783691685599866088819046813924135656376808669733938569299358644224280, -15462589485499633357453881448255462532933267207610791969188590269461078697387865653951666683123934958065910737025667370880, 193067432312368053529362451161127079295281173056447174476162045436627907976919014376021883252580339695163402552780711226720, -6305691847483333732397450728762181810692919168931143783455783023335797521497689044260381621479126509529965151483591183440, 6501141815784077993674383962440343311839970784158768810253162768712305088384553646894149162302599915162075492099440169568, -109669869547286014527605221517994683130921311808914449848323360614322705211797991553660682069666187270697407940400767143360, -56965549719213306106321410139888187257095438648460694451819122080666010412835564393181360240686623439999808774245410566496, 40942832073495154786960069504500940043754831396428723232749235127099568193970917579366277630459970758596058934803373736960, -31842523994631489316597584120419727943585462312867247767090634935574072656965657721109296410125740697618836843706663794704, 421880985548545605793578275955010712996697100558478639254831431445940391760864458766564355354116041502570987421808467428800, 0, 0]
private def u23p_r21 : Array ℤ := #[-1342251088260860792113498906260189253336344074660239519679382541719587957605301850899260654528305394684686477387038239169520, -1403262501363627191755021583817470583033450623508432225119354475434114682950997389576499775188682912624899499086449068222680, 2404673469598498765542549389861303353097721169715053355351236957101132462741026412203095828490405972505309734237722147033260, -903651681315438905309406235982995755246791901537328997185857373189130941103447721181061481779299675110565490095844593380240, -1445955609359065909782253221638148978702631466681906601217009964191709564990103675539154460878048322295124509051573505630995, -1286041668892845937290690221435111931164161294768963717238565415936348622121090059383546990924828160917226678826769638694320, 13914030037802157210876547206930923886013410487309601874802082012233641881502245400784963609744581819660898512305941249450440, -931664656487054192346077417566664876828614940344351377302165691192788316931507540972131784459556671450011199862117202318000, -1513714144871478768885295780140114220680465384704719264022463758706211577054844709998446979682877174372257287043630237438320, 121276048592259943696915310158265372026969550167545368048414428023627449954334926242939676276041236073822445861230898700840, -1371762674226646568696762102733219341593513215875766184314734815909317122844584246747160910371213932943613220391370117678992, -902131135335773815882393065165913526386140836754330845114269154682984606391026672991671465591699859036119685273048890567240, 1034202917082083601524331900716255447010561700617506892274698827521168738529804479896382299623256322483965982066474717281600, -638484354497861399817746406120307485037292091672167714681467965792543301036285722095053457038107301201990465678589115471840, -102233219822760083789605537061481809676409191741589666369925126565584069788515949337361720475586132934474517949970640584960, 3989750024322682099085629429617226178645187836280150392499736963038915143570693174373508024592789029264622519991995466634272, -666717513022377479548153476469083973349795933535171305165335784024628196790554560838560868257208322895525114625882546195680, -587342715120126740998538758197450789007979712179609726953025091216463487617018604092626755838253507824019112884195361375040, -369813494602590173252357047478551330774408569084741981262328410908273232038410121319258701842813082568825085577019390977120, -8076323228882662958045000776691234380265787415765836449601831358470173926347913576685454509601203588699877176845520618193792, 10288245385352285962209556102639835624951395707657208431167621573169729200231145777522260339645765082233475256788331738862880, 29337429460407762101425271197487743428126326648309508042258702002180366127364859868983299301076725359136211789896861471364480, 0]
private def u23p_r22 : Array ℤ := #[-447417029420286930704499635420063084445448024886746506559794180573195985868433950299753551509435131561562159129012746389840, -467754167121209063918340527939156861011150207836144075039784825144704894316999129858833258396227637541633166362149689407560, 158081646055716137613329721709182674152228998307599588416850651093234197042968965434345187101209891510609352964855342592740, -400363200139855040530709334650200472013482885548613608036351957596399724655904928176818492388877413541956707802790078090800, -496404663493570358085786272745974936760796574497430388091071409613795341756321073672755940901277414441390919252125365807905, -380143628454020090975794820584573296609122393212250113958282132702548119059540638060475384508804691807878450685953667343760, 2041512467967835167526755905608072204439310268430364994642771806374536036667403963319421829912898320463027467025385145447960, -439500236767646529805839217567410912562504055709049507839027299568458344143861153028588413135459065307681935587566352380000, -456334869202712836208107627240952873769055476296251116604504587645999639777188622857413804386748876104064242152659436846880, -215529553003683216228706845778827847072145517243707671250792572822361181668452529106953358432221379636486222572599450982640, -326303073599762349669771246073392405222848156934615931945530847100303028947889050740441725283862433607791452074947225357648, -456337245932221327500379038700644013037374558784447745372858548442540789790396634912597229837342014143441418090393663640480, -78470409917757896433529871152323817699157162376101698787720659784396042447102407292485542922356668905741554945115040025120, -404628493793428278116686287071140053020088954272497005680926863832407045760688339436264476092383937117435322857086592778400, -282720380824101745833147145325503099575687003390453492653608312339864485281223288295251666831704040628510822912007567298720, 397687433020697758484772963855576770111330221147958507014413493881015060540834887719519571782719325182644575080220936159104, -299454333016719188701570036156387542269340890141687176831339388475571257533205506203002958628057868236561622571759595998320, -281744655645116938278553177450617405699264864378186729722074910906942883839345355365950563287333711516515960873202874140544, -250913768328083873984978711350554620858120922910508232183029296255005873974837029758075961176754108845379000334697847874160, -1456570161120916443256565780444527731399228498011221519187330500506647788512821274734697643542573279253441607583749549165376, 1386837493139762141458716454704685118440934873955245707943865107192768750401007812876103046321676317584743074947172199522560, -458350195468259523380744362176664961674800207322393822558169649090028189866508950411888663984295006292216220992994866316720, 14948438435578849663748229924455581368735284536742456966534597148834990096277993244751766026220495869225245190268278495172128]
private def u23pArr : Array (Array ℤ) := #[u23p_r0, u23p_r1, u23p_r2, u23p_r3, u23p_r4, u23p_r5, u23p_r6, u23p_r7, u23p_r8, u23p_r9, u23p_r10, u23p_r11, u23p_r12, u23p_r13, u23p_r14, u23p_r15, u23p_r16, u23p_r17, u23p_r18, u23p_r19, u23p_r20, u23p_r21, u23p_r22]
private def lden23p : Array ℕ := #[1, 22, 9042, 158895066, 102964002768, 464470616486448, 854693901868610170224, 27251425321474864563964701648, 37857584676604256690233789652945832, 7050318947883148334773412603840510148912, 102558768884387575634223379523097691375525956720, 41743146807013900250950791095980535245229953008063216, 4145184463206226518159902803717259054098260387166618696108560, 9793691157762550606709054283375763051440773634806591182704908849695440, 755827067175370962479856346450716192288295201103419750219994791049998664587920, 37542888059494786901383926706198026328375251908826657026250670004853694018390019294640, 115529396652957195666693758523585116390374505377589508320556754907151100296653953529710712280, 207302351438570628380221660403384255485834712214950568800005057952167683095192329847731548267335280, 14917684719173332427439759284509594812400407211534770096367732775300996595380818343364939792597262351415280, 25176114052322538764484831111929023367448982838283673913766835205159457623129750312728364574832829155350674182320, 13773034613522762219624430827152934722039342000515515054942101910826411755223455450200201677987844591705776793258819344, 191750155465837256016214129465741321905192010665748502811340363102798279657900264414180093504043627812098068198148319881360, 447417029420286930704499635420063084445448024886746506559794180573195985868433950299753551509435131561562159129012746389840]
private def uden23p : Array ℕ := #[23, 2047, 37017948, 650516400204, 210767313666096, 950771351947759056, 1749558417125045018448528, 41837750724794285821826808205092, 51662983888672608963272378279720078736, 1603555876257422737920130622229058252758096, 34989633317723561220542542980630162374283605567640, 8972063258965532650438108284214576342933499949788067330960, 738211755867933674392578930411202947685305094090115956971277341840, 4009537159987988218386686823614037393259852726089818430199389683065313136, 4641534019523953080588797823553848136842420829976100686100988011838041799234416720, 4520605403399166399243111645152197640834361215139303937219713029407971273861433499772240, 472977349897206759059444247395557466502193225015851447064359354589876604614501285750635656074320, 2245227054998698816372030364263108841161395004783088964728097109143318768761157138615378197371615440, 30536500620147811478969187255391140580983633562011674387264748991041140030744535148868031755446596033347078160, 17178501821701412283633483095372903611056022623322226833826903888320469918182199630051654094894267093667610017069680, 422901027808216413953568148547730860640217996125828889761997239171924972944136199598397192522616768188325876437012047957520, 30871775029999798218610474843984352826735913717185508952625798459550523024921942570682995054151024077747788979901879500898960, 10290591676666599406203491614661450942245304572395169650875266153183507674973980856894331684717008025915929659967293166966320]
private def udiag23p : Array ℤ := #[22, 2466, 35971931, 623678387904, 206918424964889, 930119721507122976, 1684155542492757301923384, 40102927088658267932523653707908, 50999274882416984509271987106694887744, 1546348051005340557030658139991625254213560, 34265398531103030042920081426014763817833180815912, 8636728666455034005876519706148152515756456625091568772680, 730965486920956679878517893131673613531087538722669523967562159760, 3798094218029993563489607929902602232593201220583975422456728861988428208, 4978969770504626989708485761527868907714853628457130930698868704614563680421582800, 5041139246055306252198192931799830838786937781463290761093251937795806745282422735527920, 482642196301825620459371654909757188057205610913203382474153988939951494431338432947207715671280, 2205113284673161353150853679706897197442293046165138386656936221574438933238790517551200401516021872, 25065558652785392601494186066341057139559278440954897466640644816400613179479409425605734416672414615731916400, 16705528070896066861198025147811601312825283319806940411577437644148031908474003674037866924640505857026303792865072, 421880985548545605793578275955010712996697100558478639254831431445940391760864458766564355354116041502570987421808467428800, 29337429460407762101425271197487743428126326648309508042258702002180366127364859868983299301076725359136211789896861471364480, 14948438435578849663748229924455581368735284536742456966534597148834990096277993244751766026220495869225245190268278495172128]
private def cz31_r0 : Array ℤ := #[-31, 0, 31, -31, 93, -31, -31, -31, 217, -31, -31, -31, -31, -31, -31, -31, 465, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31]
private def cz31_r1 : Array ℤ := #[-31, 217, 465, -31, 0, -31, -31, -31, 31, -31, -31, -31, -31, -31, -31, -31, 93, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31]
private def cz31_r2 : Array ℤ := #[-31, -31, -31, -31, -31, -31, -31, 0, -31, -31, -31, -31, -31, -31, 31, -31, -31, -31, -31, 465, -31, -31, -31, -31, -31, 217, -31, -31, 93, -31, -31]
private def cz31_r3 : Array ℤ := #[-31, -31, -31, -31, -31, 465, -31, -31, -31, 93, 0, -31, -31, -31, -31, -31, -31, -31, 217, -31, 31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31]
private def cz31_r4 : Array ℤ := #[-31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, 217, -31, 0, -31, -31, -31, -31, -31, -31, -31, 93, 465, -31, -31, -31, 31, -31, -31, -31, -31]
private def cz31_r5 : Array ℤ := #[-31, 31, 93, -31, 217, -31, -31, -31, 465, -31, -31, -31, -31, -31, -31, -31, 0, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31]
private def cz31_r6 : Array ℤ := #[-31, -31, -31, -31, -31, -31, -31, 31, -31, -31, -31, -31, -31, -31, 93, -31, -31, -31, -31, 0, -31, -31, -31, -31, -31, 465, -31, -31, 217, -31, -31]
private def cz31_r7 : Array ℤ := #[-31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, 465, -31, 31, -31, -31, -31, -31, -31, -31, -31, 217, 0, -31, -31, -31, 93, -31, -31, -31, -31]
private def cz31_r8 : Array ℤ := #[-31, -31, -31, -31, -31, -31, -31, 93, -31, -31, -31, -31, -31, -31, 217, -31, -31, -31, -31, 31, -31, -31, -31, -31, -31, 0, -31, -31, 465, -31, -31]
private def cz31_r9 : Array ℤ := #[-31, -31, -31, -31, -31, -31, -31, 217, -31, -31, -31, -31, -31, -31, 465, -31, -31, -31, -31, 93, -31, -31, -31, -31, -31, 31, -31, -31, 0, -31, -31]
private def cz31_r10 : Array ℤ := #[930, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31]
private def cz31_r11 : Array ℤ := #[-31, -31, -31, 0, -31, -31, 31, -31, -31, -31, -31, -31, 93, -31, -31, -31, -31, 465, -31, -31, -31, -31, -31, -31, 217, -31, -31, -31, -31, -31, -31]
private def cz31_r12 : Array ℤ := #[-31, -31, -31, 465, -31, -31, 0, -31, -31, -31, -31, -31, 31, -31, -31, -31, -31, 217, -31, -31, -31, -31, -31, -31, 93, -31, -31, -31, -31, -31, -31]
private def cz31_r13 : Array ℤ := #[-31, -31, -31, -31, -31, 93, -31, -31, -31, 0, 217, -31, -31, -31, -31, -31, -31, -31, 31, -31, 465, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31]
private def cz31_r14 : Array ℤ := #[-31, -31, -31, 217, -31, -31, 465, -31, -31, -31, -31, -31, 0, -31, -31, -31, -31, 93, -31, -31, -31, -31, -31, -31, 31, -31, -31, -31, -31, -31, -31]
private def cz31_r15 : Array ℤ := #[-31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, 0, -31, -31, -31, -31, -31, -31, -31, 465, -31, -31, -31, 217, -31, 93, 31]
private def cz31_r16 : Array ℤ := #[-31, -31, -31, -31, -31, 31, -31, -31, -31, 465, 93, -31, -31, -31, -31, -31, -31, -31, 0, -31, 217, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31]
private def cz31_r17 : Array ℤ := #[-31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, 31, -31, 217, -31, -31, -31, -31, -31, -31, -31, 0, 93, -31, -31, -31, 465, -31, -31, -31, -31]
private def cz31_r18 : Array ℤ := #[-31, -31, -31, 93, -31, -31, 217, -31, -31, -31, -31, -31, 465, -31, -31, -31, -31, 31, -31, -31, -31, -31, -31, -31, 0, -31, -31, -31, -31, -31, -31]
private def cz31_r19 : Array ℤ := #[-31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, 93, -31, -31, -31, -31, -31, -31, -31, 31, -31, -31, -31, 0, -31, 465, 217]
private def cz31_r20 : Array ℤ := #[-31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, 465, -31, -31, -31, -31, -31, -31, -31, 217, -31, -31, -31, 93, -31, 31, 0]
private def cz31_r21 : Array ℤ := #[-31, 465, 0, -31, 31, -31, -31, -31, 93, -31, -31, -31, -31, -31, -31, -31, 217, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31]
private def cz31_r22 : Array ℤ := #[-31, -31, -31, -31, -31, 0, -31, -31, -31, 217, 31, -31, -31, -31, -31, -31, -31, -31, 465, -31, 93, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31]
private def cz31_r23 : Array ℤ := #[-31, 93, 217, -31, 465, -31, -31, -31, 0, -31, -31, -31, -31, -31, -31, -31, 31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31]
private def cz31_r24 : Array ℤ := #[-31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, 0, -31, 93, -31, -31, -31, -31, -31, -31, -31, 465, 31, -31, -31, -31, 217, -31, -31, -31, -31]
private def cz31_r25 : Array ℤ := #[-31, -31, -31, -31, -31, -31, -31, 465, -31, -31, -31, -31, -31, -31, 0, -31, -31, -31, -31, 217, -31, -31, -31, -31, -31, 93, -31, -31, 31, -31, -31]
private def cz31_r26 : Array ℤ := #[-31, -31, -31, 31, -31, -31, 93, -31, -31, -31, -31, -31, 217, -31, -31, -31, -31, 0, -31, -31, -31, -31, -31, -31, 465, -31, -31, -31, -31, -31, -31]
private def cz31_r27 : Array ℤ := #[-31, -31, -31, -31, -31, 217, -31, -31, -31, 31, 465, -31, -31, -31, -31, -31, -31, -31, 93, -31, 0, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31]
private def cz31_r28 : Array ℤ := #[-31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, 31, -31, -31, -31, -31, -31, -31, -31, 0, -31, -31, -31, 465, -31, 217, 93]
private def cz31_r29 : Array ℤ := #[-31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, 93, -31, 465, -31, -31, -31, -31, -31, -31, -31, 31, 217, -31, -31, -31, 0, -31, -31, -31, -31]
private def cz31_r30 : Array ℤ := #[-31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, -31, 217, -31, -31, -31, -31, -31, -31, -31, 93, -31, -31, -31, 31, -31, 0, 465]
private def cz31Arr : Array (Array ℤ) := #[cz31_r0, cz31_r1, cz31_r2, cz31_r3, cz31_r4, cz31_r5, cz31_r6, cz31_r7, cz31_r8, cz31_r9, cz31_r10, cz31_r11, cz31_r12, cz31_r13, cz31_r14, cz31_r15, cz31_r16, cz31_r17, cz31_r18, cz31_r19, cz31_r20, cz31_r21, cz31_r22, cz31_r23, cz31_r24, cz31_r25, cz31_r26, cz31_r27, cz31_r28, cz31_r29, cz31_r30]
private def c231_r0 : Array ℤ := #[-29791, -22103, -14415, -29791, -28830, 961, -29791, 2883, -27869, 216225, 31713, 961, -29791, -25947, 35557, -29791, -25947, -29791, -14415, 16337, 93217, -14415, 31713, -29791, -29791, -6727, -22103, -29791, 100905, -29791, -29791]
private def c231_r1 : Array ℤ := #[-29791, 31713, 93217, -29791, -22103, -22103, -29791, -6727, -14415, 31713, -14415, -22103, -29791, -28830, 16337, -29791, 961, -29791, -25947, 220069, 961, -25947, -14415, -29791, -29791, 95139, -27869, -29791, 62465, -29791, -29791]
private def c231_r2 : Array ℤ := #[-29791, -29791, -29791, -14415, -29791, -29791, 961, 93217, -29791, -29791, -29791, -14415, -27869, -27869, -22103, 39401, -29791, -22103, -29791, 31713, -29791, -22103, -28830, 4805, -25947, 961, -25947, 47089, -14415, 246977, 108593]
private def c231_r3 : Array ℤ := #[0, 961, 31713, 961, 93217, -29791, 31713, 961, 216225, -29791, -29791, -29791, 93217, -29791, 31713, 961, -14415, -14415, -29791, -14415, -29791, -29791, -29791, -14415, -22103, -22103, -29791, -22103, -25947, -25947, -27869]
private def c231_r4 : Array ℤ := #[-29791, 31713, -25947, -18259, -22103, -10571, -6727, -29791, -14415, 94178, 8649, -29791, 16337, -29791, -29791, -29791, 961, 95139, 218147, -29791, 47089, -29791, -29791, -29791, 62465, -29791, -29791, -29791, -29791, -29791, -29791]
private def c231_r5 : Array ℤ := #[-29791, -14415, 961, -29791, -27869, -27869, -29791, 35557, -25947, -14415, -25947, 31713, -29791, -22103, 100905, -29791, -22103, -29791, -28830, 62465, -22103, 961, 93217, -29791, -29791, 16337, -14415, -29791, 231601, -29791, -29791]
private def c231_r6 : Array ℤ := #[-29791, -29791, -29791, 961, -29791, -29791, 31713, 216225, -29791, -29791, -29791, 961, -25947, -25947, -14415, -10571, -29791, -14415, -29791, 93217, -29791, -14415, -27869, -20181, -22103, 31713, -22103, 94178, 961, 47089, 8649]
private def c231_r7 : Array ℤ := #[-29791, 93217, -22103, -6727, -14415, -21142, 16337, -29791, 961, -20181, -12493, -29791, 62465, -29791, -29791, -29791, 31713, 220069, -10571, -29791, 4805, -29791, -29791, -29791, 154721, -29791, -29791, -29791, -29791, -29791, -29791]
private def c231_r8 : Array ℤ := #[-29791, -29791, -29791, 31713, -29791, -29791, 93217, -14415, -29791, -29791, -29791, 31713, -22103, -22103, -28830, 8649, -29791, 961, -29791, -22103, -29791, 961, -25947, -10571, -14415, -25947, -14415, 218147, -27869, 123969, 47089]
private def c231_r9 : Array ℤ := #[-29791, -29791, -29791, 93217, -29791, -29791, 216225, 961, -29791, -29791, -29791, 93217, -14415, -14415, -27869, -12493, -29791, 31713, -29791, -14415, -29791, 31713, -22103, -21142, 961, -22103, 961, -10571, -25947, 39401, 4805]
private def c231_r10 : Array ℤ := #[-29791, 0, 29791, -29791, 89373, -29791, -29791, -29791, 208537, -29791, -29791, -29791, -29791, -29791, -29791, -29791, 446865, -29791, -29791, -29791, -29791, -29791, -29791, -29791, -29791, -29791, -29791, -29791, -29791, -29791, -29791]
private def c231_r11 : Array ℤ := #[-29791, -29791, -29791, 31713, -29791, -14415, -25947, -25947, -29791, -25947, -28830, 8649, -22103, 123969, -22103, -29791, -29791, 961, -22103, -27869, -27869, 108593, 47089, -29791, -14415, 961, 277729, -29791, -14415, -29791, -29791]
private def c231_r12 : Array ℤ := #[-29791, -29791, -29791, 961, -29791, 216225, -27869, -27869, -29791, 31713, -14415, -10571, -25947, 47089, -25947, -29791, -29791, -14415, 93217, -28830, 961, 39401, 8649, -29791, -22103, -14415, 123969, -29791, -22103, -29791, -29791]
private def c231_r13 : Array ℤ := #[208537, -22103, -14415, -22103, 961, -29791, -14415, -22103, 31713, -29791, -29791, -29791, 961, -29791, -14415, 216225, -25947, -25947, -29791, -25947, -29791, -29791, -29791, 93217, -27869, -27869, -29791, 31713, -28830, 961, -14415]
private def c231_r14 : Array ℤ := #[-29791, -29791, -29791, -14415, -29791, 93217, -28830, 961, -29791, 961, -22103, -20181, -27869, 8649, 31713, -29791, -29791, -22103, 31713, -14415, -14415, 4805, -10571, -29791, -25947, 216225, 47089, -29791, 93217, -29791, -29791]
private def c231_r15 : Array ℤ := #[-29791, 31713, 93217, -29791, 216225, 31713, -29791, -29791, -14415, -14415, 93217, -14415, -29791, 31713, -29791, -13454, 961, -29791, 961, -29791, -22103, -22103, 961, -6727, -29791, -29791, -25947, -18259, -29791, -24025, 2883]
private def c231_r16 : Array ℤ := #[89373, -25947, -22103, -25947, -14415, -29791, -22103, 93217, 961, -29791, -29791, -29791, -14415, -29791, 216225, 93217, -27869, -27869, -29791, 31713, -29791, -29791, -29791, 31713, -28830, 961, -29791, 961, -14415, -14415, -22103]
private def c231_r17 : Array ℤ := #[-29791, -14415, -28830, 2883, -27869, 4805, 35557, -29791, -25947, 8649, 39401, -29791, 100905, -29791, -29791, -29791, -22103, 16337, 47089, -29791, 108593, -29791, -29791, -29791, 231601, -29791, -29791, -29791, -29791, -29791, -29791]
private def c231_r18 : Array ℤ := #[-29791, -29791, -29791, 216225, -29791, 31713, -14415, -14415, -29791, -14415, -25947, -24986, 961, -10571, 961, -29791, -29791, 93217, 961, -22103, -22103, -12493, -20181, -29791, 31713, 93217, 8649, -29791, 31713, -29791, -29791]
private def c231_r19 : Array ℤ := #[-29791, -22103, -14415, -29791, 961, -22103, -29791, -29791, -27869, -27869, -14415, 31713, -29791, 216225, -29791, 35557, -25947, -29791, -25947, -29791, -28830, 961, 93217, 62465, -29791, -29791, -14415, 16337, -29791, -6727, 100905]
private def c231_r20 : Array ℤ := #[-29791, 961, 31713, -29791, 93217, 961, -29791, -29791, -22103, -22103, 31713, -22103, -29791, 961, -29791, -6727, -14415, -29791, -14415, -29791, -25947, -25947, -14415, 220069, -29791, -29791, -27869, 95139, -29791, 32674, 16337]
private def c231_r21 : Array ℤ := #[-29791, 93217, 216225, -29791, -14415, -14415, -29791, -13454, 961, 93217, 961, -14415, -29791, -27869, 2883, -29791, 31713, -29791, -22103, -6727, 31713, -22103, 961, -29791, -29791, -18259, -25947, -29791, 35557, -29791, -29791]
private def c231_r22 : Array ℤ := #[29791, -27869, -25947, 31713, -22103, -29791, 93217, 31713, -14415, -29791, -29791, -29791, 216225, -29791, 93217, 31713, -28830, 961, -29791, 961, -29791, -29791, -29791, 961, -14415, -14415, -29791, -14415, -22103, -22103, -25947]
private def c231_r23 : Array ℤ := #[-29791, 961, 31713, -29791, -25947, -25947, -29791, -18259, -22103, 961, -22103, 93217, -29791, -14415, -6727, -29791, -14415, -29791, -27869, 95139, -14415, 31713, 216225, -29791, -29791, 32674, 961, -29791, 16337, -29791, -29791]
private def c231_r24 : Array ℤ := #[-29791, 216225, -14415, -13454, 961, -12493, 2883, -29791, 31713, -10571, 4805, -29791, 35557, -29791, -29791, -29791, 93217, -6727, 8649, -29791, 39401, -29791, -29791, -29791, 100905, -29791, -29791, -29791, -29791, -29791, -29791]
private def c231_r25 : Array ℤ := #[-29791, -29791, -29791, -22103, -29791, -29791, -14415, 31713, -29791, -29791, -29791, 216225, -28830, 961, -25947, 4805, -29791, -25947, -29791, 961, -29791, 93217, -14415, -12493, -27869, -14415, 31713, 8649, -22103, 108593, 39401]
private def c231_r26 : Array ℤ := #[-29791, -29791, -29791, 93217, -29791, 961, -22103, -22103, -29791, -22103, -27869, -12493, -14415, 39401, -14415, -29791, -29791, 31713, -14415, -25947, -25947, 217186, 4805, -29791, 961, 31713, 108593, -29791, 961, -29791, -29791]
private def c231_r27 : Array ℤ := #[446865, -14415, 961, -14415, 31713, -29791, 961, -14415, 93217, -29791, -29791, -29791, 31713, -29791, 961, -14415, -22103, -22103, -29791, -22103, -29791, -29791, -29791, -22103, -25947, -25947, -29791, -25947, -27869, -27869, -28830]
private def c231_r28 : Array ℤ := #[-29791, -25947, -22103, -29791, -14415, 93217, -29791, -29791, -28830, 961, 216225, 961, -29791, 93217, -29791, 2883, -27869, -29791, 31713, -29791, -14415, -14415, 31713, 16337, -29791, -29791, -22103, -6727, -29791, -18259, 35557]
private def c231_r29 : Array ℤ := #[-29791, 961, -27869, -24025, -25947, 39401, -18259, -29791, -22103, 47089, 108593, -29791, -6727, -29791, -29791, -29791, -14415, 32674, 123969, -29791, 246977, -29791, -29791, -29791, 16337, -29791, -29791, -29791, -29791, -29791, -29791]
private def c231_r30 : Array ℤ := #[-29791, -14415, 961, -29791, 31713, -14415, -29791, -29791, -25947, -25947, 961, -25947, -29791, -14415, -29791, 100905, -22103, -29791, -22103, -29791, -27869, -27869, -22103, 154721, -29791, -29791, -28830, 62465, -29791, 16337, 231601]
private def c231Arr : Array (Array ℤ) := #[c231_r0, c231_r1, c231_r2, c231_r3, c231_r4, c231_r5, c231_r6, c231_r7, c231_r8, c231_r9, c231_r10, c231_r11, c231_r12, c231_r13, c231_r14, c231_r15, c231_r16, c231_r17, c231_r18, c231_r19, c231_r20, c231_r21, c231_r22, c231_r23, c231_r24, c231_r25, c231_r26, c231_r27, c231_r28, c231_r29, c231_r30]
private def l31m_r0 : Array ℤ := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r1 : Array ℤ := #[1, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r2 : Array ℤ := #[3, 4, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r3 : Array ℤ := #[2427, 3236, 3936, 77664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r4 : Array ℤ := #[63102, 84136, 102336, 55821, 2019264, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r5 : Array ℤ := #[54204618, -72272824, -190821696, 60458997, -369525312, 1734547776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r6 : Array ℤ := #[766290684666, 1021720912888, 1242735943488, 677872528743, 770751049536, 937523072928, 24521301909312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r7 : Array ℤ := #[22212468076413342, 29616624101884456, 36023186793886656, 19649490990673341, 22341760672900032, 27175981314963936, 17483688261339456, 710798978445226944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r8 : Array ℤ := #[315616958897757176478, 420822611863676235304, 511853461154335495104, 279199617486477502269, 317454077401236554688, 386143518504322566624, 248425726505372330304, -994681155067351428096, 10099742684728229647296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r9 : Array ℤ := #[370607144428789484533590, 494142859238385979378120, 601034083424687025597120, 327844781610083005548945, 372764345502298154408640, 453421600766806459962720, 291709131931116047853120, -2656832513805554647713024, 721973793478619541193425, 11859428621721263505074880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r10 : Array ℤ := #[-29148878235398377612795715267100, 1295505699351039005013142900760, 653357633294467137262499757120, 1831147478890410901316653907805, -1845982509901829734733512119360, 2687599289139652821604686637440, 1729069048073032636214457258240, 1817014125178030719595819549056, -4262056745588547581510647656480, 1968475400347782201626348881920, 31092136784424936120315429618240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r11 : Array ℤ := #[2295017009463963739118768564483019315, 3060022679285284985491691419310692420, 3721955891738838597928089439557133920, -273351901871638360986850846390037040, 2382839396059171184015761510789985280, 1746832799341183069206108410365551360, -2711081536677771420257945782450846080, 1925507546617674480167756127880604544, 3399762050482943061697013741207313705, 1768855131510755288130385124684418240, 1720698813056731641560773626259093920, 73440544302846839651800594063456618080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r12 : Array ℤ := #[329643515075069264344122763911882271581479010, 439524686766759019125497018549176362108638680, 534601102321991192607526657913954932404079680, -5002319891914605672695987004226094371852443885, 502691196070765431915811228244910258904979520, -2035079924103037324350811373831015166428552160, 166657987365486716591077366312400067559264320, 520900016844063475133300542970544098440111488, -386890441036564973786553812670434906385037530, -128689500614753580500857238180469331527446400, 329910223134081152158863888759587010547215360, 699161952510176915795471864241916024613215616, 10548592482402216459011928445180232690607328320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r13 : Array ℤ := #[74038927420481912151312444901879832164808426576070, 98718569893975882868416593202506442886411235434760, 120073019500212940349223643648042447219071267821760, 65495974256580153056930239720893697684253608124985, 74469887417108698601552913149271449348538394134720, -197339377888077983296417409910365146492889687584800, 69719755851570506574748145583941487520978742602560, 75018780720243764511653390255080325014465419054336, -13544297728247346196039305757517158946624797328115, 599151735005164255797521260269785373667841941440, -511392440908048122978966807728507666077369606986240, 144600173930335005270119150517217155445020022424832, 113389776334308979545174969827704822673363434000640, 2369245677455421188841998236860154629273869650434240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r14 : Array ℤ := #[14407852638908906874872379201939141649242159841167950943140910, 19210470185211875833163172269252188865656213121557267924187880, 23366010707352887292747294824405628978746246862314402518418880, -102946430952203963638201032039661931461520593703829068835668115, 18231514608910380639742374463499993128276083142738941566715840, -35660312251293960666682421674975444617380563640588029975364640, -215542964689985479191700373292037345841900068584075226153149120, 9387295479717916255732765003985507381267190247360210809835776, 14574929108074112175794501663971497005264721155007134254744485, 8965933498040021023708767422298464198920799005648073426850240, 17389229631029971682626151575169301536747497199327569977653760, 29891201323620899300777584927491493205659824943009309886548800, 8938982076554698134008647068491449314102786480120383677619200, 19891772419247310769112915096024162663884780126924934458359360, 461051284445085019995916134462052532775749114917374430180509120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r15 : Array ℤ := #[12270373801585816136236897079322014878366690928620532333493699246510, 16360498402114421514982529439096019837822254571494043111324932328680, 19899543173894426169026957933338051323136092086959380001908199519680, 10854561439864375812824947416323320853939765052241240141167503179605, 12341796233492602027600324885371619155889197860684679785958738240960, 15012264644000019515622364849964884299089643227093494181234138938080, 9658151883843860384461346250450584450436899997495638242004769103680, 10623372204755213603071945402945210510110125146662013331072827965696, 19000390483785439169361261363411341414175739064871787293348006284925, 9717440487719473135704525223421699898615571607181213263418863862720, 8398381920164300751797976982194960572589192740080596465128952637440, 18081882880671010068209172316292427243326926370722569779166055217472, 10153217959456747497265110482629557602150940457722832503891602635840, 8194728517516532229844261450928351525111690249651507761095862157760, 18578067526585542329618190200801468140681957427173908036908033629920, 392651961650746116359580706538304476107734109715857034671798375888320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r16 : Array ℤ := #[9647176000616817343336935197774330478066244385526302853441654734239082056110, 12862901334155756457782580263699107304088325847368403804588872978985442741480, 15645358359467570277451247193423883296938087310025351475544438827344469292480, 8534040308237953803721134982646523115212446956427114062659925341826880280405, 9703329527977799982122365553989547768392590394755210320574609651202056922560, -6955083666851991395861218330318736382008287669044640212370187808683930417760, 8338898191308344270005528282175927983524608249344431789969093076934296063680, 9063562511135650547184697363351678348807978743974619879670593516304468315392, 6586812438023503358069387952754861408951551399158066917130405926472769913515, -145689956550414183997039583471800610419934219102195694821971942711637014296000, -25861941249801382816568856267695520395586463987915814041919712125319621423360, 5907057196901965497006459694957049642087976454271445420145411515434473602240, 14316143685164961559541100604109286285574919375920309126850124480978283057600, 11326780714651204491217730387430210464143363754616140543686928031737918614080, -55771483114455280570940199115990187248899717481021531876551065194836423060960, 14838416113372542325527739506545782329175802748310453282529096330528541998400, 308709632019738154986781926328778575298119820336841691310132951495650625795520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r17 : Array ℤ := #[8289638793737483663541851571746516401737796509608493011940008510495384287259176736790, 11052851724983311551389135428995355202317062012811324015920011347327179049678902315720, 13443765262526055088463423068147626105166859110761857641119024926786086755110061654720, 7333142009844697086979330236544995278460358450807513049023853682361301484883117882545, 8337890474725478329802281441197893097906235371713315439250485859217708992074422235840, 10142009802396796876608889070165363774807733495804519709592868868750666098354298708320, 6524869724977211414336457220856539766862716568228080745176225003465784244596038790720, 7176954815954342845657607243939282750469063371348716954298112079698432956621246409984, 12836314247426778257253227417435852043634272191016754246297540200906298466432282352825, 6564924014981831750086012357883779162865989438950526530452879388847374264454173554880, 5673792314380829580458908577719794720002836805078053112132712516384109101181255157760, -4070010567145965516345047065135967025801981288779222040321745678378647398326040762688, 5124732200144671186331260963317948231340971139127336135673291380790064021829366565440, -59791437724672734435071933059613091711504984435076347688910536977516101100255654697920, 16117765533704434843633682261640228948104536892267351621901812933538231616555646765280, 7055823190520134452685449783769863747145876354782405055318377134057595714726372830400, 7210188674222681816278269373627432638635985888739448730731100642660019609885444669440, 265268441399599477233339250295888524855609488307471776382080272335852297192293655577280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r18 : Array ℤ := #[1041316406652160759112548076292479072460462006660700196373094373381045071391571959535173500639830, 1388421875536214345483397435056638763280616008880933595164125831174726761855429279380231334186440, 1688760352938980118610213938313637259663938384102396362968479379327479769673352794697339471989440, -3259604583105957314194737960900650992329709234249313393857713528586075328934163838594593972846515, 1182523119049207306153571438172089344369085248466693226870042955088167147053255325259816240164800, -651658248482693552154768852294870564993522986121381305648411444838166369877185603858733872887840, -7379284497039185648957020049271456120415788005148803549627934605424512249979330720458525318266560, 790002163492136120884052451135221048987172415849756137039708676327163778223662984810303999644928, 1332923069413332136595715536538009318722265360247673006349260669091288069284987504578551995343165, 736334737526491872460505530188077023597342862362607236813822395630151352892642742213066264597440, 984757868183045250777850133213312025203228084158001412557725302226373046900680828608587807571200, 1847434691877836764085997940150131749599773178925283265730451517105807455843406239322286830343488, -16094362549746975012540906157516834467784941508952641740988572143044180277351638711638258070242240, 1836701014237205549836159700872193842391971413141989963518423084926339258784747037510129961336000, 1328813594776770723835114290002329689596791683927465275219949801730898725532598192873965455471840, 1671588031148056208213838075466151837795270157792840011636590145527188134572765946775181429506240, 3343174968195624353765043952765674572209427173731678100092625222558661196701402771880182895360000, -3233463932218380769791303430774383468989878565336247533757397101266491730922408295867139696912640, 33322125012869144291601538441359330318734784213142406283939019948193442284530302705125552020474560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r19 : Array ℤ := #[395868341524561793339237121414934476478996362136035358079377745121152642901987585825797410047558192235710, 527824455366082391118982828553245968638661816181380477439170326828203523869316781101063213396744256314280, 642001562521909855205289373666741697330584953179824956489670706550002802827450819040106553748326759225280, 350191225194804663338555915097826652269881397274185124454834159145635030259450556692051555042070708516205, 398172580997929440564727442261354351196569099983160127334787394394267617540532333123968524192188915124160, 484327568438057634405846024757212046769521191165372253896931278178924532194438514850604230330520371571680, 311592509753489560038225209997693621807871839048393511917034623544493003775890873777948518565049426089280, 342732569039670417928774752813573462479608433555945634550149379908503918650384864877278021874097447926016, 612992985442962947268668028656764735523896266622373781631267045548722279501849430721080005240691566915925, 313505286142136515105276609603869743827389495710689584072938491051214755235815964156521046424699703965120, 270949652878189426925731509670739864511248929620777884566143829509530588929324632788872648892582991882240, 583359977728428857433386298759077315310104414419605807480445679901393950960331417319272295098856807931712, 327564393696635485774218405661844596179400937110416114705444262710653707173625705375712873425846648408640, 264379361210173033512886384377085659736253030586511638480807730583679114192830789853166166323236458496960, 599367949127209889063464427168773468627476854095672323730569010360035138595622947218301837693692723556320, -1458835000326675470679722275789486114639198597242752744308388361151253537386409664462969364009110680328000, 541313712028461660426432244634098902340113839555550701207569781566410718348529108959830739466331568097280, 642135335068688043919582511425705505728938017990044242071420099217719252130923231521847464642282831482240, 374905119551749605351870195383784730351372626290238561958626007361087697997000040623951216223228172266880, 12667786928785977386855587885277903247327883588353131458540087843876884572863602746425517121521862151542720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r20 : Array ℤ := #[1617920209680329363631032349146201795562244436403101730656928529130697983957819190990536917475366778270627047910390, 2157226946240439151508043132194935727416325915204135640875904705507597311943758921320715889967155704360836063880520, 2623870599629903739287904131124618981183763535921964735008516971841131959150381679331995594224575047084131874979520, 1431237108563368283212067078090870819151216232202743838658052160384848216578070822799321119305132150008631619305345, 1627337673066128719647511000771034169226751097848987072511741850022029171291683097806547027588727469645892630261440, 1979454477373627832875598465787133497633485164605506651583945380196969111589052891516752247623537086862047493857120, 1273483544487749500141637081385439685636601547623871704097301594530168875771263071778386528758338855798207014355520, 1400753462197573850191581243626617252294374256033719249945560574012540479912964751726250608015486264689926446988544, 2505312083610794977584574330359865374556341491351347340871480386985055590946803218279647323080509808147523540450825, 1281301092018509172485084313296597830986295418909075591466692629304768838424320892103875282831075260653035821094080, 1107375541851187826961057641486901178057978884819340551177195393987635184076289050833705554198957919925532734556160, 2384201509649974421904942710770975945833406010184057936681372700167318628851240330496384002371970501729864329606208, 1338760888260088550133173805980574538870892248059779150411119550611217165008435683081885335907538583840441213053760, 1080522655277234680609956809458638146397826880056536667284717786065682395457127131874925895783607442245893748136640, 2449626343427609481384504224494348994297610297218284595137833774963849429239330903046666906618058030132218897494880, -26339597818957030780550837334570411547861528730238391429870088445831356497617016705198103881954230057125554586840640, 2993189900874344220003872887199604014594123505652706571594305517368249268007459030974924794433001155276323826554880, 3550682270212105517348280125835632440567669846329735146004355551392886581032782597412474116969380782702709494823040, 2073034901375976145571999748414042984251688642565428414411429053700945892525430106293288403783373294941753913956480, 2719598278083516371311312900521075875462288641952882749746541494462850984173635620123493068323439510926801601900800, 51773446709770539636193035172678457457991821964899255381021712932182335486650214111697181359211736904660065533132480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r21 : Array ℤ := #[107250065237707272095344867844603151457150900421326440948952344757479881661788330805235480170376214633664520972993512420330, -2145001304754145441906897356892063029143018008426528818979046895149597633235766616104709603407524292673290419459870248406600, -979965985459990303249430485917560563128874481970883870821576925151163516988800174675278948602498119372123781251382007183040, 198000120438844194637559756020805818074740123854756506367296636475347473837147687640434732622233011631380654103988022929840, -63925533645758001528308000391661016933715088493270241869457043673841326438691065625472137191190479502254056738268542909440, 285251641291489950540069818982604406506958609028922273444196658617899381090984030436220842781788616412660818319626233784000, 183516860516448086933077084385839042062810386066091402044641953288405220630789706004059744590701357361222625323782323664000, 159708113192879342038195148690139362470439032221898419070730609971594699660717769809712048670954139055624071742985454993344, -201133392898294460000621369421642759144421054818966438798960579727792683411257480519284553460690801469061976688789503885555, 202393010536495989928933601880427473305317378694739112666612887120223846975106761926768341017405071926164439774771677548480, 174919908447645177817437809814930673126496911505061417189283923336038801636431815021340463033886443988269049828597265704960, 244214721279291979430093053072494920311887212727490495307346627668691898320076238960485000476111095767384343053461177589056, 197368345564372238887118065986189528991138363320707157443580491534271234900652458161606051224446362391159377752560942329920, 158049314429863958704878309134387301993527938458030728190004730319418734747019986653281635275104918678372628071001945557440, 153532027983935178463825659171061240603113591188422599462878365845236756602304891536403828334652747337937038383390237865760, 145075888176768842292471559969078452608258619221247936768360650021179379695221429981630624136582909162904890515562771414080, -810369235616652995848287202107438424652887199717641860646892650572165983006732848804652864631115466646300401152453178657280, 339447928091287289443856433861260224494052210347646818117433625214129856520951678105052651046859036680079531845184540507520, 239997022356763027735317668029987000728962195338668727546699265772570267398009297375403157353655564319777652068682761527680, -372122163991601044048160770943066786343505253607778878356582190081146843711495103094306915415778218395483178336474248321920, 105625418885675858921842628288464898367930160348333521443542134579150302376271757248471911932016987147133515099655930276992, 3432002087606632707051035771027300846628828813482446110366475032239356213177226585767535365452038868277264671135792397450560, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r22 : Array ℤ := #[248504844409687030166414556053006012315548485111077137213367285247792854409408012990065906701685771138787532939878268888150785210, 331339792546249373555219408070674683087397980148102849617823046997057139212544017320087875602247694851716710586504358517534380280, 403014036916575257822417673104504188081581721218458843045658687571204233603390992636546933983450842687378545385809998493515241280, 219831208516261603608751338046889933971446736829029775227209521565355217362168626875827532851491259084312048369892314785671848455, 249951321967368561191830240314082880838921875594843593192490494125835886158007593973710062153965665033658240349307129591807076160, 62438226451383485262156362955384972465503870631289947752838692593913858588258984377216814076847128746196032892583123087692692160, 205202744533420800843940346144297509600336997261487644679999977220518500125697388447587454473093132023942401367817512819773594880, 224310207084304453100314345141349420195249394794892739182473323504405097720691351355154429797532622022495135651608327500307320064, 277237962679133319602622986543248764476501192364339577251467072896817052773810577217217320087108331640586418995488170269584531420, -1778037368842775818320169410422662194537870062131481912021089021448751741762220824491065446592505979293436527465028233224131613440, -248049405677400449541476928892924504038257288344538723957768471832633122191793512632057708840008657508935800459283529658119807360, 259181937087236609457398457252332091110543120449638486354699058128829218696983893961304299449308508524281425716214471086859397376, 287200825592688496911118540152174535483783184868779228416067619076026273036548968407314733215568919772320128965201674265478565120, 228866741759111336710990527413047491778219574329914759150835371161301571306868430059019152267743552195027702448120609670713233920, -530192701653936469758825804542924660861064858445934769393207488724304747149472310845027996956162709590967658266563005944094229120, 254867937217435709631963706148208067397119942828803028338776250338317099549972003425882104667845523442747466075927300574479343360, 310536688239119683980374307138325299611767932103167131423181288558256053074271055452066228725863790302273994104457937618114373440, 350420066148363883516396427880539160196413950680295434853844121566946122218235772269472525904566158706152425410966247567600158080, -3910308749295526209721295366183581926568122089089198955173969438386623138992363464056831062299390693573227427617296779807223168320, 553967203274825704548029997097931972745408245030611392633250016125940833917800400826364032273764593819981845819486178100473118720, -297868365390199860554170627766017689527139829941854064105387465273851936845122227690918115252228239937808814876219699293258977024, 445228532649921929786202719367878964707193229591610533279983494347493693780658566360963117859162967666714030501789683446869418880, 7952155021109984965325265793696192394097551523554468390827753127929371341101056415682109014453944676441201054076104604420825126720, 0, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r23 : Array ℤ := #[15768796003633794230718691715664461278480598363831915360734747226588111922550789027712635863420598107092350583055638226819636149102068511610, -63075184014535176922874766862657845113922393455327661442938988906352447690203156110850543453682392428369402332222552907278544596408274046440, -136597926320723893657449433304544554560682365060239879911037217013509874355050592714722066910817739844874156843082710375218801153161058256320, 21227225389507030695198238848009851721031574720542962985604467420407073741895292921920855969989266682624318092574897613026433277637399919475, -230859579210359250576854792801159796319175791645576446538533388965741671173456021900482082209985380436313621574514209942355930397098502447040, 39423663150062447711008095069565305186858475530259264094914685292249432538065720265648680905194710299007713023096730387544261162471776860320, 25363243691082968993446313262881286185113306589688454195980848473192953057474315645912786231625279130129842811756514185229196392028662582720, 22389458823308317482847018485849973680980437610392785209215305708796252051252675930619533844589545665766144816769265140861098935654529429760, 29430265191190749926837571371063249382503258918150754577617618636455637646477037628531476957016235838261452218228308750873988463014604120260, 26272074106941279913926545792222277816688968915944898181726054158176463675873403282134990405706923474287477108293678536881345092245761760000, 22705867091626887147257451536397558244967249311063717566874035471288553741728651155517044899391912138853151657528205838249443505971819520000, -19937454516089928131231523840543663420057049114611497347516687277002586542549831615456355798241752146702923676757855612690589024895173971712, 20119858948084927750213089641401558105949342394853477926570451855863969900975187341835679974644208467900753783098071248928888753689449288960, 15590114225265096195895144408920866084568331921485241026787880414858906673788716368783118223248403115705785114185423111576887014216860761600, 36914695512007544722205279720149065762530056801336959108850409031324419640762571689288696562919344059997330841055770383286596677908293883520, 19813304718737193433366990351082870143626809788349667034019364695377733468218950777637671233925293847949765832763957021936798636910850653440, 2723789469446227054500897540274720912053175021950376869598889194819799001977164902812505578977435492195149683225406339970787889426775751040, 14859231095386369279533285129583080731828543459968721773103119321803327436278877646153888632454037321940886105034817269491034752313245771520, 30108949876553063026363630867985991381120403682185212529237874992376061452851832960955067507999926278446658349010886180234853088306409262720, -44444298186000063772877921647141023486955314046137106676462118547283937767475241639827070644323898228918961460700624009339181078738546212480, 28670451001218255361913382376363168510901856684848201471715548384555636006899839742034727989609710843243882767518376578606259721739277377280, -4630032641714412674974179568772187402613255273851041250734322736771931446136474784376032658424420161483850287302839608107796555975537056000, -90511851176231897720652952001212633660944411808139216015201851317678047825886888600651413909187194659680823776487322554470463130829676266240, 504601472116281415382998134901262760911379147642621291543511911250819581521625248886804347629459139426955218657780423258228356771266192371520, 0, 0, 0, 0, 0, 0, 0]
private def l31m_r24 : Array ℤ := #[2250597934160225284687443030487837411808213163075550132942889376615764786899605521863833456714047931071512335705455109877111740105965830074535222644390, 3000797245546967046249924040650449882410950884100733510590519168821019715866140695818444608952063908095349780940606813169482320141287773432713630192520, 3649919023013863502484456435105120746962145451118815543165724180617902843525689053999195914967652516150586136521084183138158965412888960516427950691520, 1990913557141737751838891911585394633522650105797602040680248294698561157641958730879544980939350092870953220047133366429752693170662080450550389262345, 2263698038549982125692608589454588502680205090683673241982137859599558528383305204761760310361976033115001930208979295615628106462810799981837523125440, 2753507948591303425334513309423331391004799806787487805006735138851684781369143177913055348894827262913834431517404794541594727090102921197507336129120, 1771471434291223655274043543092092951592651586184556933564182703172639092624328132847318596211671355963970933572141435366066908002129105425901115667520, 1948509468778144622574678504162110255017606583699192922257573944760895181105707616484320396415987863003057009184269117774213073162266573386184873714944, 3484998930148203417412344227524157014190411964768969293641503284622020317742510679532025111895074220157410601718813963951538077743515709687967659695825, 1782345985593357005558562714943018523807157899257316435345561573642502023817553327488417120154677782959837448915261225008520165198784231014197229542080, 1540407921180653649591991928434594499612474962028020450166724490368811078501958602916640189391629282438349988184918897579407031433883889376510172252160, 1105770045534264079415398338976479246742762667137127693372905452409252329420332765916943348521046843384080872835631678625829338673918041128839576700800, 1626807882075478516416386797019719697390087098206481745327307975665244962199269010078828077489634315568015583634222839868178165565490434372263387294400, -7365019838252957846061618645483402297900863128170638527807657840217115534115328142421093491942974060169310453032149555673690029779332104234851787111040, 3891717570713115849554887322409834463169702084990125598099176469567525666367959904088886338950597314405221883227880561279642318751020273424937344475680, 1535203650587671656867425901805505623156100519877876337299939054729222953562595199794725416879940529159967225071068078115891161399786210133364807672640, 2336480835206545435988611202241492821158417599562720539770085212571735673208801931972877226639901155370253394249509515149014782456424884780154734750720, 2833780483817110077712090472580733273001929152909583369331110331368834983095922245813495613931108020929522108392597865709409273983913927073416861249920, 1826095065636230298820092669871246724760856176996012533970801006630428200740550321975370547085345010501719196346111824983263124427947935234341325926400, 3073248020588581175013512088960379435530021356787608983867977702240004999462469225686211909526490042142551552291109972915888620140361545096635469041280, -1675468571554251847982654378681433967777233297462041423541595205161049384641943946566185860096614990440358576396899481849190679365821147062696943769600, -33103484180610554989358408162010129937073040126796607082341022047537665346159790255440539360240544483326705085313875527284051306844260510293190366278400, 89297551441721466053537860204554997902270435204386262145208535177133981064315406573732468954579688575038520632948749932754048805346222112862217252480, 3536238109454622883380786342871341440926662798561704590346877422358127800174019583188032238729644463258463401203072164813109164876865109038078328368000, 72019133893127209109998176975610797177862821218417604254172460051704473180787376699642670614849533794288394742574563516067575683390906562385127124620480, 0, 0, 0, 0, 0, 0]
private def l31m_r25 : Array ℤ := #[113817009167612226688394556103329246861036789057122300780149791512438931371694351478834160983794080593973600478109546195989542565118524890120693507053916574864390, 151756012223482968917859408137772329148049052076163067706866388683251908495592468638445547978392107458631467304146061594652723420158033186827591342738555433152520, 184583332543766676656580540924064242128158550362106870980910415901507883757309010062089516947759992261178447252508930295597379289784307361975710607237006855651520, 100684277340580046685887491937560487607840236473608189151670969414849823905729618615891757793356302063899723499866137019529210730681772018183690410086156970072345, 114479506310613462000899763065513933978970646967815678549533666899589332602030174246464161920835955335498475917446621552194371101586036676442699872054230408245440, 139250123121102148461658926389133667235516184730281340757831986560029975030404293922184031150576672416592444922500014925785890090280116467392481778171078805889120, 89586672686660936423997315764085972897554606517656274005585181051775163286182713745509373753967148819543301083539083244478469768025123810432046885049924468627520, -1730417324344935546411837690611789038223371308470241299164723519410098789967354366519797360982095733160083519215106570469983648006211246683634603634118330071338752, 267207144844042133897500157507570382206512016235481195821068991374191300558997466172467687144233237031544638528283711876762216290693425204697042486671780887763025, 136658745520586970953853610053426408119753917268461119348387180685314262328582478613637156940064926793377052298899484576769549389292759449764146598033745928288960, 118108501828528445209635700656350045735719120545865410340624633401497108854228166265644034576966049057736181940054253545084757903600616482413673421752686150993920, -668980385509594115160408903212542620312639158508587193541864583786050780845578990719123895282547068332696455480217749563593145214581981924213940669047944616536512, 44449967285548199972235283961618331339062537429964875763229888511916605238204120180030869304295297653249284059165413571891638548697076855861934944880062741693760, 27172794530418852419709024181525488478909169318207416550110843520022978877208983133849831600057700011482341495969482265905379622357843826956098729487399085734080, 192935548635427857466069580086346932334508087802963860206957945947764422016829317642157708546628844740056798058326921657324837568593509458412533782914672636201600, 121440514507605847984215683032644520747002238784771766928434529068932412886873969849244684387460762024493800446078520413657253567638542710556799395664099163972480, 263327409809082287505115728435505308610438761602000427540813538409957253593281354347537349356543398198833618585701172759077208699467882889087319667032070760381440, -209964783459264755931730944454856799813139103204748277903793325137722733853912613116905235870103258275946137338547535395069629691242501102533100332691262357265920, 164635500955517008084095410884304628000244298675755764187155330367882678595905288320322583374798350334602390611463311041466415437092629566836636245350046492714240, -631290549362282860040092080657818666261534370012850073665052859391864348367132764516811413591311641066435455007646554471828266935675442106421920141241977516343360, 174457576320242820098454055117123379803644566786869027731226846533176553644687665445959760141764959536816046573973623406968998414129417569522551295441382737018752, -277405333492630600266408057700000266935684898325563212513485329189544621072836751690684541090890272957314435048783726215738871963880174696012040389695759478512640, 147218218756168752981989799246298386757056538734814076417751962501450981568815679149031945685338139954237646739406564013346330629545651536366210533293243156212480, 170439741885275045298896922913829655207740783329368949307209199516244745774345908926220848107409880178510515139679899570206145669941745152758298458628909084433920, -18677640524538352082920816151834294972242371888994057009359201780764020468824538161720761013169951389826821762778408352604888327834029766445631677139176488001920, 3642144293363591254028625795306535899553177249827913624964793328398045803894219247322693151481410579007155215299505478271665362083792796483862192225725330395660480, 0, 0, 0, 0, 0]
private def l31m_r26 : Array ℤ := #[5526900856910785019279732345905450297008739401376680192990184549369667096767271430139148967086349744503618004601306872103792130085709716144243372595620168940347864352117710, 7369201142547713359039643127873933729344985868502240257320246065826222795689695240185531956115132992671490672801742496138389506780946288192324496794160225253797152469490280, 8963280499711928238930789663569778479203295543394566641783834522587148616759777646900572861331632712965076417845382714709734579323178179952098028239126899443431888788601280, -6205763369111985660605654805266045308676065953158679373022477688808373104930993355181054361306633397984831630476653497833662379314599619243846466748183936589348408484697925, 5917721177372049362338192521178271766431829126593259441305949974525064713771769237152255636695557621964292934289401086688321800030183462642407414452150747561951192624866880, 1651586744965821571225527494814060953974047767592910021230024549136563634189491009615634445254909588748340122995906755712446673579110739893827252839431684242967906946432800, -17408036753870781321557387324401906079616361019093123454608563450377829285707380948087467327556584350123100848205699824663170788406932754551725183180974504291180943033702720, 4489035386601527613673140917260327094334054998960419288652033985802750228722738695707101425156508311812281540791512752156338974359571493229032869636183620920710062868382976, 7816456750600468280148373726881772233862739605724332021297293057498761198068012396990902863075181155784759761491950003462025978845843883341070161556982151903269037008535015, 4142584714935006046664518495442396144048601696646936338814457719236794396060222092788564595681991156590619835807530645669720072377740250061483547623039898749329171629883200, 4504781768590687128015626901328032515151110038948888114676817819469216826758217972550171900852508636662805309155493660608956664712594616059298419318126953021653206995592320, 8975010081891575709897240774365497923405289755831358424723343790186520514477998122966352179365975051995305331273090817279053992420213817980383151339478754231510235294094784, -40424656879049061581720870255676993550402317831855944943737614784415490270907183958599736996767761552444627377597906241855047106539784178003919340102468259072016520606349120, 6719807099004253499067458107747461984300464846840988078026628377046128271442588379062022699860151936261464215263902111188772576923940950567554071693087829821231253751180480, 7710438293040150996231758317444704408052750030529811315555872808038260619377960527782972285130082117924317266944510643742509020941702156011967156548426201170716225833335200, 5853997989339285949275400822680844576117611319700154140604603747238354292885844226876613729780589870125123984912012187069157330602959083306179964880458982999009546297793600, 12206338421603184062173978733363652859772173812221064207478321354283477556277999710181457248376024338619769241569114880146861496970874222853345117200275338999600546449868800, -4625769525641451938695852606006636154047763598200995630720643892778187276025560167573409599968674192596478168043245889763358982444130622821378917325323215377765981415749440, -477954338439759809315363806768290155458243233434968781808059063015494717481903279853545160248331381189702394321091881883462658587543933089214553672512276102951274386046720, 10441911691638547563937914938950570211440526735254700880985169730285676946972773001254052343175548259705787656088268640239300019341577347119440866514520125324613696826101760, 8358509865866398757073339083698761044780796352702826991275105301834412619248219326955030703529272099848395362863085674786817899163729120520768493891542451251010690734267648, 6788628187848708732253698196387885160305660737058393553240889084090758322111788180907643250573302532923661148304924174559028914758085811788688385437231868546633432288415040, 6054506951926418694986479974312475169446573505859768750067421466997103922638470047987059089326502358484252823939686630278824647425907955660641474967301269995734448581476800, 11548637896956188777360881337359959771956319532066726422710903724356579775980765013246544889465403352806690177788550928407646182714634960430061120158851165686981839835838080, -84625148924448139048784102736556642421518000289401258823536916470370406651046385992302655124539294657881513618062685193446057391208886626717227454298718903399025838211412160, 5094232462502519224894910450690661357126403683810630429630619764442820434957692094801754463193611238274741955350043493978293717172385256723528406285359417301857017192378880, 176860827421145120616951435068974409504279660844053766175685905579829347096552685764452766946763191824115776147241819907321348162742710916615787923059845406091131659267766720, 0, 0, 0, 0]
private def l31m_r27 : Array ℤ := #[249875611135241509842408244680091397549950366013723469935935221048314707414842900977840050938319040871076736269155268293153154878064536933709752042644567643843516496428649378635903690, 333167481513655346456544326240121863399933821351631293247913628064419609886457201303786734584425387828102315025540357724204206504086049244946336056859423525124688661904865838181204920, 405237085054928134626995818319258236817719258603220262739118677398502961839646336320057041818386380250744966607084934487783608405464366448735716538874749998421129348967105049159833920, 221043809850405951014438062601619313217263785319832300327942695542739933482361027788089275830051459232106343622714275797789329315210936518281703730031732915707726131456112911870222495, 251330067544643381261747058677065154229519343697156086175376054698188483360214512741389760198728348443085331940104949715115629586318696054394907758841567455507332075569677605519698240, -1637721908845365872247165474929514644647959334609009112993139551634197321230083032680395257815723919569249916938165844165692772043711376821801710777624323378932224976522100645602906720, 273917529217698768991353516505833106169911437211580259450245888985795292469522476333247506075689993539149769610124462872433665070734423210596511570948141630757635498344663561442525120, 290029239471168217923701270913947257884814924849051857459056347779352594887001835075542082868255777014345470401245632627489816345312216626446785287455920694034928765810956364490208000, -478348512702233542179480833944577193901305245387227913540967376160129481652816683512933566232887531729776608295145091889726044443120925682629101150748829215343410469497949981473153985, -193843138631167910764686469862850578238292242623456071644099515857841431567440743449385981569973557458425917637324173599214685177162014737890045110936412864239431890719386218091990720, -3622845109562526567214289401925690805434186345998343493534549413268204109072966148697326843399108553023998606865114067042347453737913290689489291723819774080620296588244135011237995520, 607806644141429830723709033350255570261098582876067802321464199733242196052550905953443852230132782697405721075364417376406928198323984592914793122556633856764788176214716866281017920, 558601767260301334319186329945365945353631279388198621922680846452261531907080550524757546934486356780915999203689307923141038676064112531303248675303444040439964522606908846610452800, 446349101424646273750109502773913596324648511698071355327435350511598128695303062667868907448321347607600495395142577852145072941255918643897796477709024640736055012473798974017307840, 273172405294254486919604888805161637954122339525788457685919016803127068915869227869687671886288382926136542465751573760367737789854935466742431413907080596199699506435236487073557600, 428236030490538062064609615538399568333902158987096455065172492815374077651223257457727026013059792741234533722280696712938720883643395273941468680586047079388268369795017996909343680, -1166955305923214094048534400056095475357738961109844318303431031154967053902072266447042819174767870680475680613248225891751729124118660034504334163337681777447572913337470944856112640, 869647412731393457754204756875627881293502960930831663811550913541304954709375231116735209021658862162093594833940087959023210606176557747492559736059397903879529668928238372299154560, -398678614369174251126874326115504363368548491044332990103898360728037871005988925888243797779527182141392122691724933653586035954477238672943016565104963284307812043593541654236862080, 480352940681911138229185643005864997621419443659338600764624872807307485005202331208283544634450706199005133815545827057960344758864811005754691530543190315928833566208342774859703040, 271277738310078830975459056486073156873085452455680115904850097489276893796044989120460568740218116216472241516038061391760833400240776327505377214244523140918551512503944381853566016, 471893889754385511630618767359504946311718447119551708386084299809186566928367755178886895716931423670057854849791560034709685402244180666090652953226830435767114129843108559623879680, 363488480345752682842080576505073222508966413220564079493331962973448147296316563163437071024374574937840788544388982680655401675875948984387494878392294872770292800534956368893044480, 781860840175665537886726371073141515175487052974583849722405114066901443273521486415224473417596544319968799693305596607075382873447359396569611479872006513460969688678563992581536000, 513953189598095410978828665267302253232923869075011943817857060582140582752998061934878447105545613387891838517139523727785246359089700748176874481568996524812514327453297627399285760, 623220043166087622763155524826189877019898579957125876893327775252756667636797204346272791466344295162646847996779342317140110547513735224512441864975845454980311951906315702117880320, 951534839808035561886225644717880342387968980127935355164092555600080880379134410837561662768019195714162841641457301037393532378402946052233309906928842622471789513272244814182979840, 7996019556327728314957063829762924721598411712439151037949927073546070637274972831290881630026209307874455560612968585380900956098065181878712065364626164602992527885716780116348918080, 0, 0, 0]
private def l31m_r28 : Array ℤ := #[33528381216427101604967663042340886909483436947476461134639659573671308307244648513119158674998268201645806471618563147137290456494149570287274503780884325441836826580030648647737225628559030, 44704508288569468806623550723121182545977915929968614846186212764895077742992864684158878233331024268861075295491417529516387275325532760383032671707845767255782435440040864863649634171412040, 54374828375713667868624936849877927843315536804807313978550350260391540789993793385923777727562086378936091583144072742947002569740821058364529232336860611841396682908529309055415624257935040, 29659721845300897573625240383609246112235348068921484849873545007478465041024112146220794212498468024532828801816421245544526173052516927561819753344628441737009500436180958419152161132956065, 33723540594869634210351642454694442712216169409336044726808691352330629077368307701204834802326546829129193005213548962894783416077933910044476334419888308709833548504245029606105893996594880, 41020505165121535641191249910188015843985677685757435932993389827135810177697067318590151265669523011647865086872368125690498389723619648276770164631405198616538852127623265120694847172070240, 26390573216752363135852009520614402170861906971870939981644822604370392601445265135244306907536498681779788196655367466970863457942198799312604101088924578924378136242107816591809174455487040, 29028005083186250617926690939398594203038711020851722306702713913349347232150518756223075497184791033123332652229896533033052340239421279898254399557437161465917913264743133711687662108204288, 51917924074896535485582910918004108373594152692169986902721582258280743538322658318300302206372195520236013787938669268945804334450079296931899841671841024738383097824138516699042821539146025, 26552577320675780114803791322591486778403531899754355166263713225154791677368869611036227669329370167357999133217686020080184723572519678931136284085726740012032683165898195361888460807892160, 22948294418221060206826092996185129244664989052074375439485256369884502584850054620750143362916460593087449182783508348917855347425579584448429969640168081701613604589007021453082685268920320, 49408133129210167164444565836028849821191592178382685162896182044064166679014438403712856180530779539987456345238170854590419784192614507909074063741498981677253441925896826132289689698122816, 27743324516661758612965001039463656565139283967946298231087495298406756722666839460478978528752936512006054481969638314927687463883508353891889853601945078711658505864029816010408098695795520, 22391818386568753184158721254903700849454902021007386169213191940169490010505170468292583186371467188802945584550671740977516106253374780351606634694321864682241195252129737079699561966105280, 50763940884619401238252442306486733126445741611677226508701932729337345220578947272444271778249315904437596353598314263500258115659743023017383531939091508730637444884374573419374507953233760, -53176863813162597431839081555513809859529137773712993710241110688261748532099746585612564695991275471939003500015042138185262792399381964157782586632029806654749818137450876272048937272269120, 43150109660310577105988551811613928870759394793881920571684147528665599671513994771669877173072829960328778481051117878032941936870814690287975076888565302741526796129226890346958329792593920, 51186972561887179813701017555682234997407129400265856540646231750672552542966889623850076519527822514779410980868116411032725585435858882355223311693423710389716900403138525189362555512207360, 29885067866190065788352341835855259807106553159766850103473839777708324995385515058976429128269001667487980616307361201160470092092334948753850590892025076341299277933643194818947637281208320, 39205986862716603119696154635271183477953571879045667547654798867306802381855428414529211298636423184573511767027797638909050882923211848555553255856715796469040475321163406256098514893107200, 38413371764743485923331823240333923063531433243381311169581598683684899380775773437032643013837874645876245466032348604198487852252896063257271396526504886372904193168490052109631626047944704, 24013017719633712398736981647030491703861868033018527784463397882341276546214749325590064453276873426572254976866279349876748693836915381360729672410806072959190511860615872907189456388894720, 30317578575592115420563503957611384760718761017191226038266575670857403516993645343099674703115918841325973872699599496794528290977122359968200498579374363218252607117691359594548070356838400, -29025115502166735013204148955523293678528515544420329744732453305606292755143267858888999476436602736365161843304290832803365572949821898896930150874514520052081728944649135065385617374676800, 27595424045279152184063199572017769227535476690727687734853765540828662713272704155247221505752651478326951465593088112794277913449479117600587122149894627705647252450673198820287714123676800, 49435304399167252002075774563076659496987267844790078878255217958107785522155325139965840746448110776423047380133799482945563810710757205174562751140880148543309260951513566606443975655359680, 50868789413144481671010859518305127750178688614663122863654333006823645134281112903486991520433769457660139027278019095749506213467620239487179258381866344003276216038067913135487787792650880, -520904203308846905853228387581272428705078404286247700749947654759446755620161911481050028568518677452519410514539940456910294367481012018448814972926788285756895460129758189673458978867352640, 1072908198925667251358965217354908381103469982319246756308469106357481865831828752419813077599944582452665807091794020708393294607812786249192784120988298414138778450560980756727591220113888960, 0, 0]
private def l31m_r29 : Array ℤ := #[18146472314321322075054302507472997654866845210354171880828498742645267919781334964777711640950452597220708440875651484640599224724715790360758013022604719291935709891946541499211140891273571014710, 24195296419095096100072403343297330206489126947138895841104664990193690559708446619703615521267270129627611254500868646187465632966287720481010684030139625722580946522595388665614854521698094686280, 29429136806414801684142453510265232290711125977731364039118653090668221892154649534967067580873910763354226791630228365696497135771108920832279991453222981101383994287062870762626720456552441497280, 16052648585745784912548036833533805617766824609159459740732902733878506236729642468841821836225400374464472851543845544105145468025710122242209011519996482450558512596721940556994470788434312820705, 18252097880760910678517948040112537804196687149878934231706429468737498815705556937797372360630024498252260876503565637636178964100296208232473717405739787506673403197487557456715280244540588308160, 22201413676770289779312387081364714397579186161016181428224497011586089972450871440248659584203086094753439427982264135130777689102262453850157076695124228964654455562786120235577271900365543203680, 14283296385398809275345464035964532876580603039964148950666955094083362640415735969792260972157364558532710656053364069188253765871567098108498803778374763699755240517978828124538634235184661961280, 15710746283328939158135549141460210476343820330259328056064748616098181058531561187325145678513874850695100072715803025755482591940620886464275490984677203745557219531454847932169985041892849884416, 28099393339650851657326962038676251691248938988519275324800762465068949915088850653778785385716758812106419637811871075544851894820207631487220277289342879283532940882468809347370019182278351448425, 14370977415021926758190680673341865719186663338983222671732084390841325872357039782093498230283375821051682128363185831948665814020031676890070380847351602003032841103889830644574627656068966653120, 12420241425706363416615228988534160474453201149897494607555529292975047741023105373938486937656370816661875558307642805821114929707348294854309651525241301454711077778044415754672998049549442058240, -44559977263294096901528055625047303699761790146093606960485535877257852391896212304921447352432973326129029938108669270703219459702342560053273437725369682831032515629471253732957631466192424236736, 7421195462496729871962033046531362805755926717814670019425741925430326317994640573218183635049186432784556213109643060753075247081256393606369494399327172677693747486740840690650981857077488732480, -273892510527423069664058771483085235012576752255125714629052726952640323445456993322609622157384490638778824337184478224094232534183123666154438983701757016846850579774282582484745075307342749549120, 43090512812390035448653926857185498378758603642835983497931162488656246254834057345151337020781395411528542917691401727614187918653404892156283931241742952616347926657690496818417618136160575041120, 21580188366825051670913758384546504577089025571974689993518893156216926692028895519842251950197330378135444997560360121651816327926130466099667521129625861616481999749830128728022263096023381970880, 9672606297224716014221044562965963364374070748962035104528230427750405337068944830704686830174893897829704089202707032195085890236963394381607914107341944033921178730992194940993160949056119531520, 13477702161400631470287339935103970537811743550188803438567445098618186533230395876267898882388650468583729519098815638095680096609059247113616086984400357262244647961208675779736802367669405397120, 13403801098631381781124283836280539090430015584488491441077735977077950749695770782874308817647481949101425358149717632965754927248502904259728305820456291912216007823509997792146283586432548649600, 39438441928047912998608529498672257012691946211359764429258259728344980917185337068044865852445490700288424043185061935696668979574688545111011941420893972678912072367943876098227132054383278759680, -112509811574961828859785305477933845991456236005499004218544785639444379523695258633269009451981593643246588387084684142357204078630328347361685878237719352992586617990836932145622804946833827352960, -4008587991107277684826684908739716891491579680378209328990464863981165452284432383806296883640967726598804043212586997074565934336174507140176356097553265375176507106389664661906239262042699952000, -106011627049527305396682770845422532677939355542537673220766323930042668156310645412494480692872579945016756748825227071423218468879206846217970921472369761708131762334131515681608878623750633712640, -13830800676297906695653348589452744290678123647172367353305756307451920435202665962494606346934520739782941117788230293154161232760429737633603936798289546732835622576643471741731968057486765609600, 22115481009376230070123991449473265280536582412798783669876562328414190525077356385607152825475604314250811044326583446642184326942984815403272887182066582544999015711484808043741667289671984538880, 60301762901345358732413820144251610738447832239676209974292409935004582967811633788696129861595130563548524790716617311517462532414673583157803766657775564840718038199939680909838355490815828982400, 33204902368937056634657673760405261386354000001528890355119182675731517770662359080865738120766884823798954444817739461341867450504462837082478181788465987382106097017050464183148123624740608317120, 1057016675607849694721361224233110157406992989029053741509895278997812320980383879125937672730204818038954771105220788781524845544106548186918393103331575753453636287166241835881478615739304024320, 50923197694151185718910288893882279967749882848189930137434001165470436660640036663229078323873782144722246167545874061272481325133044132560798388470926310514241403932927139504302219150943402363200, 580687114058282306401737680239135924955739046731333500186511959764648573433002718872886772510414483111062670108020847508499175191190905291544256416723351017341942716542289327974756508520754272470720, 0]
private def l31m_r30 : Array ℤ := #[23647368363305196770143460018076129134509484960036034155754669764136026049801349874099461775992470698354484513664503281901608615103458497926169578782236765048043618651175978336605033752556725527647629673610, 31529824484406929026857946690768172179345979946714712207672893018848034733068466498799282367989960931139312684886004375868811486804611330568226105042982353397391491534901304448806711670075634036863506231480, 38350243872257624428217823910650038843604999094644347110445150470391181925017763949095789678741806620817161535139466385481966011144298577600907895379845038001277166465195158934024479954702625330375389532480, 20918825859846904835126906939067345003604544387724184060859900175966484582516578734780293109531801002390505531318599057066807621053059440473150011999670984465577047268347980836227529858030949505226749326655, 23785013115128859149480732777203463995595104779361040175287584023531462755562708138791542461533753996947933201171281531505226825901499583478708400544647922004085781739948830364175493786040757690206696202560, 28931518936954564853674845050056216277178754464793325794576838667362007961898857425367778940197055471368689548584653658044155238510958349022496218053163124302961196023961216758146754175866246355393181214880, 18613114726503997292151419042067994698760423943429197754086264371564065627773401825903105525961438281079653591740066473932007526208317835191067896280936765837656991173465040250042448342302903013033715756480, 20473279775215760564057485695213718362706124856731295427586985516351383582277707174681177398368309846885148079362869098416536295386528657652226935157605453878805357570097750714447257879983324371352379097856, 36617403844587395260679072137391058134095509383743973623101932954455638110198454480774715213234328603495193428872891996459172855519685571223703466653463579025426206083666700814379396352837183076303363669175, 18727375259904495869773801321989650154612110129553952165080203982574058701875198670568268314072471898168757186935083121316747153211932125197893577988251152715824994282849878525399602078079345803172782553920, 16185295911374821602461915493260761036046836041917000917320010397106729911394582435438727988609427908198275838470359990509014307547897899302697629566303950512698444207772210681962772344035608108611013539840, 34847263180043311125282148912041848926006890472345054973731893701292165651077380568256666190221627158595140771416262168922250980191625598061581825378112212283939508927549420874194725452969445301903040838592, 19567202193071709990017749550235767265148947623854227926532203895655160043955959283076521768316640341048630938046441271897704438806840651035687036068992165539888349920152808999040567211219445272875017602240, 15792816667569722835108291166435951356691801607618919863549707728654798882524909308516934986168300837609569654582680558778594172027290697113444552121472535658018680961089875022187120960750263813056271447360, 35803506346542499235436842697842176723304075581195200691791280114996902112509347302670157271800650756245422380574742524476763419471558406713786618846851312464586991835196235540482364974795221289833918633120, -186421785485588599238386951240216094582604055199683497043252683403687672291729475463544698869308935695308181786629838003243376048183463997833566313313757008388604719107176192386112457481253983977868160413120, 36139800669705522319064401973102276581800272173299817809373591194316267961935284613601243004820746929383829668504881038865694440722070620147756111429406661691680421071429926424587643950783263367429877647360, 42870968343652032221564593332182383997244902846357613340111415571156910446378053363608551835828221841700763929526896377604326434485921610234363922558709054237492834445545102967937303864523756114895675626880, 25029841272411659237939999379023132089705712564377054783653347256285332187027584687764350038128972828475932161867260135983559128359915267851532497130500010250849401250199955371520205658387161109427871282560, 32836453057289244274744052735217212625538495927874706682954820628948511556476335823442375101628680077409801208756737289291304571376272405706673280237913527213113143983994153429595314101108746445469252217600, 32172608819718391384886099410420121702199812112529695556292560153693052139837093214826261918456584474470233087388635033361545624055751402384133280935683626092346417572281151602016241180265782258407939432832, 20111783740468546335131992470817331429901696509937288113620619269274345799588301144237107483332412266914437079022155722092664617602569826923651300387016427974851828664877392842678604885705307384609291093760, 25392084866885771155634695320188603416244280348158935773594387362234258369793634214519482623703531844484464996046403358238065827730482915431523383826586318368664689932758680425167512811869782651133690627200, -155323921469250390264883148490975465362693551646532409190284086572368805912184193288641040250628186535920960493505790875780152603450789270838490437389178863323469208485026545602527488438939671762823943884160, 27951740762064025072968163839696685813323219597267753280467968607573481195501036285724890608343063091348275719985381570292271461518878298521190236729325518056611284077678538150112518280226652343704155241600, 43253498824950319189916537336536813137644412332119709536379321391930579285279325473634272456306195074518765344946250037617240488142368077381867621275329080657358372225682868020107830504021435018300379735680, 49148912278296379412004417149085737651076775054274088432802431744288932647505263388101026478747722915958491484521388510998659597618352396614786295075457089373333409588972590991625593445680402540454700371840, -72009705385581171476055889233917786805459944192167001238371945889588084572846758820982710839042182563166380376774671575247318772360781522151195674467647659605308090943335325769463684276425792836893822106240, 44886557572398694377675861244841766354409131628946219311179234435588336868488177378006760718605242875476163245965549661715730310934553333933292595559787173508836182476786712891654655012865861784319309718400, -5528814508110645122789749873201594089583066556648612746254738649038524436678387143250403999464706166864523229938062266734845215078234063260707161321609403112738970356503271642019184125269958662624268670400, 756715787625766296644590720578436132304303518721153092984149432452352833593643195971182776831759062347343504437264105020851475683310671933637426521031576481537395796837631306771361080081815216884724149555520]
private def l31mArr : Array (Array ℤ) := #[l31m_r0, l31m_r1, l31m_r2, l31m_r3, l31m_r4, l31m_r5, l31m_r6, l31m_r7, l31m_r8, l31m_r9, l31m_r10, l31m_r11, l31m_r12, l31m_r13, l31m_r14, l31m_r15, l31m_r16, l31m_r17, l31m_r18, l31m_r19, l31m_r20, l31m_r21, l31m_r22, l31m_r23, l31m_r24, l31m_r25, l31m_r26, l31m_r27, l31m_r28, l31m_r29, l31m_r30]
private def u31m_r0 : Array ℤ := #[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r1 : Array ℤ := #[0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r2 : Array ℤ := #[-768, -11496, 25079, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r3 : Array ℤ := #[621312, 601896, 576817, 19808256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r4 : Array ℤ := #[-8077056, 252408, 2934243, 2785536, 86171444, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r5 : Array ℤ := #[6938191104, 6721372632, 6441315439, -104896187136, 9014644932, 228370681344, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r6 : Array ℤ := #[98085207637248, 95020044898584, 91060876361143, 86445924654336, 84056193564132, 123891094629120, 3117318855740544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r7 : Array ℤ := #[218707377983146752, 211872772421173416, -15662637746188895, 203838520394675712, 198203561297226744, 254097745316857344, -255156029219497728, 6968463576588284160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r8 : Array ℤ := #[-282792795172390430124288, -31561695889775717647800, 50551316250124107765893, 47989383040908918126336, 46662753461653022553132, -584632834988855053529856, 67548325022356519286400, 65886823116642226732800, 1324743831965373315170304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r9 : Array ℤ := #[17619722523700162921825536, 17069106194834532830518488, 16357893436716427295913551, -54950012271069852968808192, 17047928643724316288545140, 25127078104228986704582400, 15551396179491319435317120, 15168874860418034488362240, 16662793511439461229876480, 563764119786844918189239108, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r10 : Array ℤ := #[124368547137699744481261718472960, 120482030039646627466222289770680, 115461945454661351321796361030235, -14758195952063257688752935690240, 110018330160272850887269981726080, 162156894987454847286394790092800, 100360499805254204218874845040640, 97891909183211693865680041697280, 107532871367856242742093427138560, 113275997060531175721927435492224, 4078593829513834929663494768760576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r11 : Array ℤ := #[587524354422774717214404752507652944640, 569164218347063007301454603991788790120, 545449042582602048663893995492130923865, 517805766011666716160532247883753460480, -4196703411459795846640874331914641165860, -259222037632400020750010944354366083840, 645312613234748137620900459401752924800, -8770949962391701894063196239207376144640, -234374243325470858596544135071657847040, -1321221973010983936445560305824722495572, 1374103898038710789051760700991127406592, 19139580388817963158398793032819989318400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r12 : Array ℤ := #[1361108707406737607614442380023255831046106880, 1318574060300277057376491055647529086325916040, 1263633474454432179985803928328882041062336205, 1199592717405443651704693964099606189784764160, 1166430899496398935371511318457429576365233420, 1719211813197101634763294507945555968201427200, 1064037128096877744256278557178115004371935360, 1037864758678411748062994443221237921606654720, 1140079691196142474096667548084790059579165440, 1200969174411064662118181683078638758711586876, 2366069938959794625735462141822160160886595584, -4444187598787064463824409663669162135745297920, 41725670260780421383400940417550841598292152576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r13 : Array ℤ := #[4994369888076027866078932283301205958509317223115377920, 4838295829073651995263965649448043272305901059893022360, 4636700169528916495461300414054374802626488515730813095, 4401712892704830492601086177989814398537877849296989440, -714338962357028024114654978020244602238712439363858140, 5244379090855153824450753107727226745722239971187509760, 4101975579716400902103875132023081444737333400126805760, -5987661446524929120018458436860782746407554839676600320, 3411378751162873129507186053173845156564477303336819200, 2452003727743778821796011339488983201309496736334656584, 9056780662040186916800894077679127741942325370539543296, 4195767913552340834282645881424987862063756764799010560, 7359441672758632107164053201338176031876725142789361152, 160999107805805111699106461336545235673890226985981648640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r14 : Array ℤ := #[178471464946484523869386890759504206235773850935757843940842240, 172894231666906882498468550423269699790905918094015411317690920, -191252624545516618677741420696708283505262863698084252035564015, 175382959990673914062005659028190165583980483923272541326291200, 170534632971700957303080021819478177833461792660970535977126900, 189275325455468453137382371923059757719196715020343883387784960, -555948018503275958116865332236094396414224443699754972946512000, 171612624364486257074254693695092998254725378519073321977544960, -1239257690017619993979830555717173202916674889460506637638240000, -2570041889871296499708565114927596625227916687428115165752651372, 339762957347094363928106002871149240570300993504987757857078272, 252286989667582915399853702920336454410972327169608320547683840, 183096869300234043379949789208846018763709662702740836592649728, 234607048157403719992508301477044066023391209151158726108195840, 5537965207562181198340162053043872729589536011791791545955786240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r15 : Array ℤ := #[4711823539808953396314968478459653713292809316590284416061580510659840, 4564579054189923602680125713507789534752409025446838028059656119701720, 4374388260265343452568453808778298304137725316053219776890503781380815, 4152694912093675861029137855552204076115912290146937934056745246106880, 4037896855629547802370880438872275357665592599433741332514311182813060, 5951488405928654755531712222501425237395457635041278919006769329529600, 3683434805842728192641640669144575441214931184996642019106214685828480, 3592832500789916063019620805167617415562526799068377426025774106568960, 3946675454358727558542246993810835397794338097046646465335966901745920, 4157459867666531464779765991336754130129716271555854079471171232248468, 8190752123293563562513441106581216383612206921090005308324316595085312, 3462609872564514552423887869624360909427626620376883086419654941452800, 6551923239422021856307650784123952281265006965832084104325690646704640, 5449088973444308494536794831973416090888997792786856065502545587215360, 5928292466890522250860230379163800470450232088227472868540095248323840, 143658180719144115942267067952513911724202780055644693968773660420690560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r16 : Array ℤ := #[-55567733763552867897620746739180143553661567660631504435823931269217112643193600, -9377055072599546457723501012236649224680389542731566373545288401680387758538920, 5831717892372866084047177327054582773991044731050650074905480286847525102918495, 5536167294613549014274699860541309728584823675459702419687773622124720987690240, 5383124208344184077582009840358076406760964367123676992220443341705407787309380, 2941186994702604261247757025698165145797220732988023750503059458719912364971520, 5101471980895745123816371684319440874785708421009521720103842370843030105103360, 4975989884701635134052647497238343784927419874275475803436576368482969372190720, 5466054188379651485328847106747809346491323696624363322268726074765781343037440, 5757985723802413207910845507590348612485622416403236025481519743423904248358176, -48572510749808078953487220477370168992675205905080360209459699076945407055256576, 6116336950778191625236319119771795738814506165312902736725862767780102200386560, 9530539173366351196780894740136309117000063069706601678205441507444414290450432, -6132589397845063058818028812895619103423568993250672063995979647827333215247360, 10301061685668717503006082506118033565092726106211510220935413241689099040624640, 4585769528376295463217878319458292052805875171458942766165186006192318831073280, 119674471460665731533179061862475287518816941944383931819738800894054261074494720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r17 : Array ℤ := #[353691255199465969644452333727851366474145984409962368509440363114469729589724874103040, 342638403474482658093063198298856011271828922397151044493520351767142550540045971787320, 328361803329712547339185565036403677468836050630603084306290337110178277600877389629515, 311720475843287065953639695856561216682405546210510715385946821879625361183527608449280, 303103203073580812928478983110526471509694815966710539359652618870933794708502205811860, 446746230374179950016566684627146370924852611274515913658606279370430333649419660537600, 276495643123498490735351557345501123052205159984911870664361616535301847390595207338880, 269694615299058071792573565128736977030325618153427337467283966809919082109969603349760, 296255703025257958332797249450277404203437370972318669197470305502113346534708891147520, 312078155434488675846505350641869934668711000494516183892280393763148801273077574107108, 614835715947217713419235582218104197076761087927152914514165817247181665274197580931072, -5399140580318250972678608598226715582674845346172491829348103157381850703501808964451840, -1962629228089684643522310254742029979856368882264649464160988665147416020888671335771648, 871885871604979746907985632479607156550365014600325295107903730319599380051956661038080, -575249831519302135229794713182324274764677537871343459897785376023034679083198139411200, 535593008704545292340592752652353347529160593302419111320021978961165662675585728397440, 513387757535298693321622409211174907637863875092498895692808963002159042570822300152320, 11349968941242029535415879911297458772796673748411477139172007894063428837647251961601280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r18 : Array ℤ := #[2976666254251337951607085319823662261723206530206269543974701533833657375293029522045955019198720, 2883645433805983640619363903579172816044356326137323620725492110901355582315122349482018924848760, 2763493540730734322260223740930040615375841479214935136528596606280465766385325584920268136313395, -21189889936011687593702353963985749029992517190924482452101738112914750091857301628507608103294720, 3209218305364723729076388860434885875920332040378634352097725091164411857737797453455795255073620, 4730092476196829224614285752688357377476340993866772907480171820352668588213021301039264960659200, 2927500832282908482009557242991319817207936761174426583055263689301567186629881584478031803736960, 2855492411493668003599483267959311985087701520869553151733691846390192521984795664247140829297920, 3136717842557905774467794249681166517332787062902278406779731583228330767841687031711878703811840, 3304243963669660193245568537140851707293800109966000400387811677551985664465441374121502392662436, 6509802649399386597270971295466633475460728227375625547238537437345500922308307481480324631322624, 1983822823235166659558497133821017187290264038268062450907835176181845430526549353477934400944640, -7032533561542614045640061596608351347656463532683842164202623189154941896486552858563137438930432, -989864627511229059397480677843999772270201533465786098617116055489098726912818849435326518556160, -917050067566749549372716261755342949326832572819784034782447135444119461663475211167886357111040, 2559978437902523329555278386055604753871940250411039569450480489135057477994964191046559755591040, 2148903853847788310173587749021312724976442342305003487355659214896126743053666505701171945841920, 2277842195733076036920512302006862390168380187453621016179024767739056140341670225421109763878400, 89457123166307417887740468356906896786784206599652472105396750568653119974903561225657598159991040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r19 : Array ℤ := #[1634553152101416437013624243261664935139081753335887930134204883080888331982400354377486080196369309876480, 1583473366098247173356948485659737905915985448544141432317510980484610571607950343303189640190232768942840, -24635355124445176117750912260096056802389155331852738009509663439663128180594119924374220544626269221120125, 2766011452690777629507603941934758091724849098043053864466905420194976670561070562599231698132051403239680, 2689547193782258536384196621424542423323801586919267519655921255934778998177771736950454860323112482236660, -584176737712613324986242890199454173559601977036225372003726308621458344491963805347949041467154107255040, 992791302293188953555739164233308761800362557474612839506072733152298766539356344547095156511715716152960, 2602924535170986398473415498980869127747611471831668915548173229482657929565239602513704676643474914406400, -409830685245131746746910101411460503397258683954364317286636124206262889758023841945456510869138456220160, -3327213116121931089775573054538885904504109614284529082317993101804381531891582526134936633416424242636200, 3613068334781745611872472567504425498888287676473425140427854539223777343451038721355057221067667195366400, 2685797781262247175668020863296958530962085640903550060187181517354759356648464314300567051362079022154240, 3345971600901954721844627839308003410391918348015683380481312806526993586532259299865601117498006958579968, 2899029872460686858385990650166971899121911915978393233054438309942433834918669321004958120906562021283840, 3220532531159032543353284545819646511669635237511720894186518262046373855925952612496423956355627012904960, 2134312285935519452847177751070094451297299284416262608889343420624480769744445768634749113693989970740480, 1396126597956719646620499876630324082340132152174056329061384163483538613032845371176689091750319835468800, 2897005774929587247074653038349421939081658537751354465309987311000623860505981234933605880382794435512320, 4283935127886984490739982723442485451846726376459006014810874116466768193495074028025460998175150429660160, 52717956793270847401932395883371863199324556321598088270322714469987724294070445838103432367775465980558080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r20 : Array ℤ := #[20041334210233757278526336195875531919222640760606163373298727586651226639993631269044070203565833640513573754760960, 19415042516163952363572388189754421546746933236837220767883142349568375807493830291886443009704401339247524574924680, 18606082411323787681756872015181320648965811018635669902554678085003026815514920696391174550966717950112211050969485, -22419539505885723531602390923692653135842385523298612920686462875054833262292010257706901772839405988460796351123200, 18282899838422381940386405255612414334963923482331824519631892113303222379513420833178424620801042948497358749836020, 26947312005611163744700719797713899146335448286961721415785832785311020685905290006689058306307960250050265060243200, 16677956873190566421675255158546912022614045216676183702707284479957441876367339256183699788487674178667463990796160, 16267725277972542001809299491246261790712716543840425639436497788191834671142586336265840818977489899873870247896320, 17869865082413262044344175958191653901328662771667561329343917071543046829944569535588849400639375358486263517328640, 18824260514935118045008393802978075080421093047612793054376314991469816320917945315104179480191941829121060430473156, 37086311519508605462739584845978192735432784061699095813214103502999469087126454724512022932879863156510935111983104, 14385110395805114854470737648929331486618066747720596137004074121309585331978483347580729925522399393779064420065280, 9063847890641582839443259081340560323550016180518581812801621651426739656549119878395010875276681743327306729944576, -294923901602844886302170745122004726845944555465122823411274536384358472671943632850839295513990332229607862222494720, 30770428283764984482339796154613790432813167580311321117850420630528696175987207985754482514905327653803638135463680, 17506195987277437594562036717834240593171616579890075166219020509775722296314198301481678471832393040667780962866560, -116491155390962302667896224407069642109437596429423953500139688140266550614725378735701248531423147255372525741314560, -51895340059443148408703701155930489927574734203804600979885825078087428689038957285602017749023740296468072574978560, 40811892024204039995446361603934406529838142211940538905720489097679439635156830946005134567367082687685001349091840, 25922832301929248912782225647928411267785352640088311474479499894286188646380967894684810543429517740679618853660160, 654991731849696969579329303609347575057478562537278336316319566630465456864028257174733103064265639308590820434195200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r21 : Array ℤ := #[13728008350426530828204143084109203386515315253929784441465900128957424852708906343070141461808155473109058684543169589802240, 13299008089475701739822763612730790780686711652244478677670090749927505326061753019849199541126650614574400600651195540120920, 12744882752414214167330148462200341164824765333400958732767170302013859270809179977355482893579706838967133908957395725949215, 12098973984986546947477817081544946865989394037147016448411850175459386798493758000752794638157249508438515255969443655783680, -43147526245631464081434896832867267855453785323349022012540058698586137007011766931644735483928277118005034206827389996794300, 5641428344238143634873181034564084744400356559531098844979584104216497058214486541447916107122559816073920507152198911758080, 12905027019381295992177899095725348971146302756391021456805622109625783234071939651003087285612186613841892578923141562119040, -97236467743627282231841516735089844126993651705630163596386456576298050798069290497123960206784595069249408422201329929603840, 3011188544282506480542382484226425253828510792961519926237833418282930010541567686256126515740733312602303690086107950378240, -9379311535546749177860082335213789105021088040082310747976358720701859659515946336177005438658791598076946669193138375481052, 27985529775892595838350332313785536758517018408436592883473647840974060084918345934160444555199995659410498751116102544714752, 15866389618284429158866813336753166611467074604031815105879694685804129069035514082329049870227500428819405277851747015482880, 23647948150669619894973109371209106606137551075617013914206858062016253780180060575301150565857701329525718464695220250067456, 20249725759077934643317776546967864120702579913027943152931659101900631507813369768586719049589387838971713651440718551751680, 21626859666532586427315916805369625915363145535773177844517577233102070291908163794891322797804509512930608026516387418850560, 11918181621804380757684166605800141066437131769080075920077488934552986338610076517595361067803355987755646413170749128533120, 14798881782335804746764987270136661934313868258221406972909178422205379584106771282425377711367540454054502420756049043284480, 3295756481338869199730453705619208897632258587526813850671521522967932381720463447352988942313770809335217347903640259508480, 26147675594339040840664462781226062008199007079944070261180960663067814152544031691029860737044981170886979420748658378252800, 11717404935807711101025049257720276482901367183449175809164444443993654295794979040510373567410503170206378314077462603146240, 15237458115615296212685173720703047481076602241381231721894553953233175593253365697561869221055679479377822597546271381212160, 449234395690313812490207520795066797245945625595309769529884414997743282488458972071823210883832871981270238526010212888981248, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r22 : Array ℤ := #[1240536183293157654590741463816606013479218037674497068969129487956981929211764800846409006254815369524827364435872318289648719768320, 1201769427565246477884780793072337075557992473997169035563844191458326243923897150819958724809352389227176509297251308343097197275560, 1151695701416694541306248260027656364076409454247286992415350683480895983760401436202460444608962706342710821409865837162134814055745, 1093327934101386165294435925465068093461906626528944882787378646369997670615560325097020545685640739766627825516411573474066177002240, -18785475208305881358399941950270936494981572183486765110507286561021653036224789333971042151207234183465504765057157858330870457164740, -2661592765784970381153360323415605218675435207723047844132835443893734220648757308451608612954161497129519013568466452395602550096640, 1755327547747377742350279187342114903489533707053957849552520457830337979839254240201679462164405407391234645574943192962225943685760, 471615163345313325062613272544899377946699650711455400698237380801253695101723120893070246970299284926470402459147650586536340147200, 1758598739415410514236198008253842368984054514155875089943260990206377415384642969814571063577619754639057147794107838749939338622720, 1710746582239248329012646677703160519110381888232405926163501309769451419566295758692615081284693159211090053990639861304970093390380, 1387201317190737167551985513391306080317707437103631816232895494875965422813701163271254075382917887266993857636404391245007172026880, 1667532460697821550450893665686776570109975887217093238908783598570330495192987494210606325679151018028063903013278932487777891302400, 1873974679112291043488639330564596546588376159124377973631625476331308974788502780004370582520982552925098513768401073519065455477760, 1482873346549584903533639529698344113195778166696220666110350696341994474087035289408423265050810787109565733595758875427403737553920, 2335846433328383129269140771186236538483150486326953317707812176018333043057746454947542036322718428722502351579785299555107197856000, 1275569322937240946768633416721523344243112119960411496179432463451216140309551459399158470070893656526901438507310427164526205622400, 2605849590864126906181595558295636367690502261115370721274324705447168480485592413567072545393669291463629049667756931408655582691840, -3342923395009804623176103855567774932963119843548952877847171904019013254286825906318623688564069804757446666647193048486079325975040, 2031242485234641541623892586824811810008540863517259843330844161391501664404391620704907457457023798771709135702138964319035503654400, 1420452489708291202832071405770602602800637609568744387535145620657582461158998378200934186571528168388246801227218459850480933624320, 1847173963494978582709027236327431962696871519855680026518828484051512814177417050224015668359816485399040659948337405333107871546880, 2353558464853679902863184773814948077407630855819842916420190503376669310164303587711131245126816395902466656797838205224862378168064, 41269942055282142388644227879304402224839783148934745407810076078409329926769314922926325562759751572974563054290028447011219041002240, 0, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r23 : Array ℤ := #[585988806328584869477030092143401915897085461778527951469884800162242094670274482578224403698726742560335092634841781848265188508567191141120, 567676656130816592305872901763920606025301541097948952986450900157172029211828404997654891083141531855324620990002976165506901367674466417960, 544023462125365900959794864190423914107580643552201079945348779317289861328002221456085937288010634694686095115419518825277447144021363650545, 516452433760545132184329364274716398065045654200358998019811943777105826328684432729634115991584879413496812173846959774799850935239069571840, 502175503500337754732118336175775920714689824817416381488014257831344487379694358267156249804317508948941010875771863531025335825250489523580, 740160482964510574368542083789977972931708644970550439283847506607721388495049841207652477314456944910318481383938688364805273028865427692800, 458092614638208649998259748413581825955764305075008959161733880525784714525609283738646600939129843347636929776752773013800858088875313920640, 446824803749291453756883986843951169388804635239617873920683883740505641097632624570548659569909172760585315917753058412122864097866651457280, 490830698332936219137142617552901399597833224510118847639210501285221496286100024464372299055694388365324284540975412817149684280461594658560, 517045030364546904102502711410066829077810676492324485283139213254847121398405255740903686745788292705568677886308966859949243574547130287724, 1018647879979123015853528643617428441280133297177043421340012347190809116860744490412599472571628992637790472419216749158458589871504699170816, 430629587220900800893707794368485722995458300179902229947940930958817987830931619209387903235862431728267115706119415451502933679831509030400, 814833926989782137395443273223621797386315505958804939040191927364406003162785562587088477146678465383308814876839478809446156535108026027520, 677679271337133426370611111309582715323368225531562781258611987029516314786261802642355568857047450640056971189908618286503660725827216532480, 737275705868385065315612625012623347409951606239506309409721913158080712523786552948251396059207693658109915813128952988824562327400123493120, -9089347888030967784388613516729570772456760221875388282084564966334905036896661731956522462426719696154332838683927028456728974956409417485440, 1295640507563428310989619229781333431056236290122530272643709475887119637901542485702187393387543590758914633709748779461589799413151553318400, 681767206645122560801485143216394077732437078788621112852036762688220750620594358841722479532695298711466755980082064097569741123333269670400, 1288374705866063980612216828487968406742790837381425231561822061387836143933985625352761798133947466584857310679235023768844581266468217479680, -2060296374211824449660510262595337828040704782967198108900428027321031696317002158933170222811696816966703598861343906111654366676127594106880, -9090641794287759945336558039054987171055713783796604583598645666134624698465570189461045880516841594276968903448081235768717994232848004410880, 1344238253420228843297401194621568097442459584413462758669373328974941732935382993497356067102600561032622636311740359306607430372058426942976, 1144571717230402945496621297894826577339719460877152786755480367615827789128933958476217187160235612129151905076923612263304970862863842001920, 19672805927233399139580371774357302958893268621550874741310056478172441182219438999847761563147459560874302994181547510799476685785109593611520, 0, 0, 0, 0, 0, 0, 0]
private def u31m_r24 : Array ℤ := #[27878374410242790623225100764752566649495285632935846808066758729692054134498339367603614431554658242950346351964347167510029296796479959632952435336960, 27007175209922703416249316365854048941698557956906601595314672519389177442795266262366001480568575172858148028465461318525340881271589960894422671732680, 25881876242842590773905594850610130235794451375368826528843227831081295049345463501434084752211551207322391860612733763586785011218607045857155060410485, 24570186593946983577700243319244227467354930353873002193018045703671736214953418997653123720270051084330774967800469135271509133023350075671563765630720, 23890962685700853022066702939024735602271801269571224488162979536382733891703504770554539771272201114451438640565600397157032318047944965406604671148140, 35213080599666388621885022502626932263914301410634917097499922260437577108184747629627382605630738292900030025473011265131992767199279110828583693062400, 21793722486722656898392318108627218669229479321807350286436286630911207205730239620928863612529271102211625713286693267435600818670601844371760192341120, 21257657211494683863288522517105115419111819034214683202770192438071669111491937594167823154540056271567651202865697224392802896025549265110813388010240, 23351234413330526199624348681622600326859791402055399091534060088766514764443541012982014803534965801780672801757692892935242792107105333209017219572480, 24598379333846073170509162796767230229997111074605367525742387774210771606675662265234569379959723872638929650427090824901216963168002032184448451780892, 48462098053002979053001019508910297452287046085644897064402051830915632667476530723063942765149797904875679604791599618616756988659613973215837217660928, -202539824306971853741201797058970353793993967739762865191637907632547042056411255131995554412092197783235734566596335731450077280119884291123813419092480, -57965577904747814119037845440522090782927694721919666367837764080056464770826707954078551994135876164063410568720891606808010122479007477486836063684096, 50481822570739413535959913099293963530616625765201875893949797922234242975766919139269475721410524021176443531879017377016655814224020505595279459066880, -5133026505472598373396116975988939303914599465800866113454858421308455930537396304174480195813463796758348662352198290162635230769384428396298666417920, 27922512079749645461849717674264514979942746868500740759452878272218209215815659920158071980668930902707885449721778341859915000637588101962203773827200, 40332924003675929050461312970406170013733769818059509962043595349929343512760373375702096568424889218917854516726224846370588481984494391869270108131840, 25771005279322174640751122326844498455308374678786937856785831663125691296687606670022225974706675672674786629836228714165211439829251267079565800404480, -21943646028643660901373130271709187264648417279745736292805438283564172535448470937143544698891066775764264303695674738373578833462756904386975127333120, 28757692312630377591651331469263662713968728907719011281934897353052341586730130661216043294935759614628789582048066194541581477457846925315925226127360, 37396858307453510020438472492650322734086083076877595287103287464456352060894751280699707531339604915870876483431488373183763346816658666854916007690240, 67617558906997908236074263057609566148805170747395165546329690965827663994484296418765570711080609187540954091114584385807096440575519761049761751401472, 16014530074458364495399548651548732369556858112243985689712478179842694403334662564215060233477254174311514128642813750415672970438634320447833657288960, 33934964039064949676681528467532769811137706799435034964416831525749760810525702229994023542178812758870350035898864657471828535636405508941507345318400, 918671550444685056605792185000796347832756977973554688023537256247780439357144912648189497473772734708299808686413252842510371533683216456357534543934720, 0, 0, 0, 0, 0, 0]
private def u31m_r25 : Array ℤ := #[469954102369495645681113005846004632200409967719730790318037848825554297276673451267444277610504590839632931006387803647956820914037780191466089319448429728472320, 455268036670448906753578224413316987444147156228489203120599166049755725486777405915336643935176322375894401912438184783958170260474099560482774028215666299457560, -3323334283813451629810058248371941611302638717038877502887061923140085141288559262804023270446159417773497979551682502099027987479347896119599389445214090957465065, 604724623691773754207711543987256887664557201973102290137302102135231178572332586859591462289907637903656219008219658340572374006814992805088008629846496103015680, 588007476642602123983219518131839930433445644707018933558987260369473585895453200444001794462181825798146491800059739900869051167684289878985816083588720369398660, 212819727382693604388769452007096393394597761866094618665560795335437277812137337069890365530251787935526437906268749265489177340582882997066715652229847688446720, -6957877089863203039645081497637057122472286064129192417211696465269026626182747285902722699520963297262074754744747545351473326943638718545993781704922816729365120, 732533073700656216883766134582399948139204594179480329076479253578673881872975352696620374487716180629493728970283924939649947885568324503777980257378769807898880, 334723071098709513084285428526468887166935024892558138652112862069464237546670127506131211201721693126379634440383965737532502080125091426939829984375629794749440, -63645069784129575303775691509860363655801508771149424137527587314128969419507565294682502335910007988873806333517398383817015089148491874357696677118390558993936, 1336340849285705964467369981052636150932049036482520710771478672161486177329975713163975704402205929834980000035354452379407712563842420250718644158956870188043776, 261504192147231294712423910735998336544469507247215522804175965155696058350391026688861091059607463233701980166533986951188192264748262988019656932214157028252160, 930659928292256786385497486740376819284507093579299891821781398734502732039663857425556535528661647770331391264805754947948535942692036762627780165312390894866432, 998679144510188666453810311317833989796891281614775511582097978546282915744454874617726932779502127674332547389809206341987151790673890517422692699188506727979520, -2672615683420502747529851969549143098628944624517737573151382590537543538023314393272305194806551997916756524990693347108473490590719987699151371297663192371176960, 739012029493885027810844481028410653842518544755489190396855285835564796598081640252997114819925722247156979783384971624222196872149067024854289855887162698184960, 212372522241249666555237040245023625293311090108151890832983654459527080936325517891846676144464903013745138765175163151529638068392493499433409751214933339653120, 1017603357547816508935143036554502649776867287796716869710512348560864565323589727904834099028148008831138966768970367574459441359231318429722782150021469837173760, -435609627442862239845787238038779742046331780434946709581062944218527753936623795352514484880772614979804697276519222542496763746326937542904106505777491483366400, 776351595204008027983709028682189723610401024707347671861469373011548516280794542910663870015532107064062334259063846583371193404001001312025097239267889972085760, 1009577204143687527825285033551074555760254885489409520928232324569645271705254539677725303317903590359070293347051580632941404841553936950248520792358701808675840, 45742089789766586952571043835454770507472669901764687521220377603275045887786822116657283561164016184610449886549554286398149324542263853487083595096849013164032, 183603006587661167189915762915171624045109778812019265808621226934556087329664354886242073093642047548747562653012049462926222010502936573860248809586549303377920, 228493928542792085388824210289767316241401602183423515882907135205573048170453398902675180290036123331509695808362271216462850768534044639692083810990671561483520, 839320431111320266541056971172837205872938065987691621388394358265332693495538232197220965232554991085651297103770937108838697671038505950260705884048197565406720, 13988862147720689073605365794305214176909346554469949262103504065780048127132398608624075552363660381979324647989046307522338717511620879820479168340071050052826880, 0, 0, 0, 0, 0]
private def u31m_r26 : Array ℤ := #[21013167614393479677261556641858345683676791387412328654536939276811407575828041873004289142189686157320686274919820187008477009434777534647420347294239058149441385259536640, 20356506126443683437347132996800272381061891656555693384082659924411051089083415564472905106496258464904414828828575806164462102889940736689688461441294087582271341970176120, 19508318371175196627457669121933594365184312837532539493079215760893923960371606582619867393725581028866730877627385147574276181936193205994284775547906833933010036054752115, 18519639689817739196399863888312732351621201803739172225815621389822662053850919475218860517158524388343200635374328545534047104730527048459345744895911555575465646094004480, -24018656732317547083023726401931835030260370924794620853923833235874577649774600746667162228632682134149005585875900237794545235543838263761654747928871808053027352622379020, 17588437153374751906811477561695169437210259612979585916894131944152970951129641567741657617269364781273077336050466489475081454928527412586141128876086010255469564611882240, 18090171638323254184912766153337836609124169879076306563630318983407599625211514721326922331825675559006253965403669207468817248590645821986731932994591246884613169647109760, -66407466990435143091554814892562785836567420865445930626010466634383089446954822225835854536467056950138893558718734876713200862569140153049513083609319950318966329025783040, 11105011500562899422438627185486824966271889963824683764500514166335815307441965924093644341189034972371184425209363116743886687116039932192199564103554749251505376265588480, 2092089516816666585907508833405293675907089817269320106494477227970045017890257685945697052073129097879249090958305509058460462328746833506541347568241023654010108110914828, 39682441420954875395818420149999241372939680143221115820463521306325345631002311178105379088107298352365386900482140589363765945112608321386610705167820875243484057517747712, 19864215790505743589900635908470647758094924943094690293666355236655047786354849988930855675048735592517884294156065316787430649479612210134155257522787065208767282879882240, 32708403709105978900983390381064417099021698004369979902254751659484148084289529572864628592476882206288064166738079562830045296837235586633526769275148763423169192901616128, 27648473464966342094859086631624148576354984935446761404586916567723791217267956066806626928510047236759559018264968247049339715232112317830756301705974528205818627447147520, 29770992305463081068008650905209385661161070354544837443384726855160482226227148700774567634504992514463978675766432255783755463024516926205716858428518592789619046149382400, 14257817908329484805567902359228970119798979799294686364887939171223583769199585744444919086786494918331208316612154640302431315609774113210820150006110628653373867017421440, 26476427507847377850347115237302242581134458189079178166952408700804437349963845619332905373196013480674876112592125094118223251412233319901529728937352455801793211865008640, -315209644505622330048591719029930246239525332533313261369444669981503602913319233703874323446111218470352888720240489055214812205539277671665098131836085918435344061722017280, 3471943255334377211537566226084504101896662388411593218160206703030030151774498387403179720539289599717713703056763821089526493525418700909908243944902697559060190645624320, 30643738597919491832531348780429588537503120323174892495947973395504925699627244270106476442532460035436011453867278408279693888595352734950090407241641096657328360762370560, 39849496193883580144108089918030873230417026544633422934571171513322708697656803092658422103040005809699032796307557806657652870293204711918705755221506049437445860523159040, 69078977735821448239445571382509824692283459776876987921927685072216270117548735677369910855597762964711409690416438912118356505795721981764020085419533776077313364562376192, 30306517073010338142860781367567728357452206444905528307964513976208786987984428224861491461272684388417084464666535330331227383532119007272387557023722897354215840151608320, 25860733210902021509243399895690770618287970411373654416175816945928225195781891743328858109688699627457534578579657451426691578454127854180520024716573473104586474171765760, -108710558759946069891961441912406807566259223343144565455548740360025716674636668416547174040937780959001895053300966136162032270137593925819029139357930419223526586206960640, -29666172840634043282815065341998079786028146473228705800568117029192501611256086879721198668573320222161146797487976797617859481764333723478284593916821240439402146454223360, 606486179649003157360959176659795866956372451636410456462239711997548815954865799652702338808362472295226288082765565327233971889738702225746019690006093135583773722697027840, 0, 0, 0, 0]
private def u31m_r27 : Array ℤ := #[3095233376642991605789831159908228924489707759653864917916100802662995085396763676628728372913371344983660217011471710470026176554089747824017573689532708878577752729954882625683452160, 2998507333622898118108898936161096770599404392164681639231222652579776488978114811734080611259828490452920835229863219517837858536774443204517024511734811726122197957143792543630844280, 2873569528055277363187694813821051071824429209157819904263255042055619135270693361245160585790668970017382467095285585371261281097742174737662148490412527904200439708929467854312892435, 2727937450613662564806118191612567642968061350597287622341384267365532133359570459130140086387186364614770994720864437039714046827028418045147750359254414623517846349144414477271077120, 2652525718204871412173256751219431758607165423837987603935312346512879201788332333457071309960617510785276123472571309573471951782531238219380444760380794988492713577473354942442669940, 3909578828472230375182732023865457954681412013066872451616960850860709741158892420421618491980218753559105163512743662235132015787179716401698565137535493752336276731083873863639750400, 2419676852371084510956095286392147694630968756158639608145277500221411203668553000796660650297242938324037694581755648883037015646001474717205221449378986501492681212074441913966235520, 2360159496461863713484411568201317277331079815490715709825079381835311704299329614810942257788120427714970220326510477680304570337566691832692601209498791332086937889060363979559159040, 2592601673195105508639748733966884950632438131202897589095194444955370987010793120349905436887399253275101330339015437212779116500513325103156845438255224210020888603276089340604110080, 2731067586834324532271672214799594428432939336158640758011877114323152467376824060592518164340060623453140179012014626437357266044287158276711591896423514892508351083992710096978148932, 5380568507634653309688737206917581392958558347425174938863880396645098420069234312588462724594437226228301126717868556511676903411306505873227921007709648105815227733526025436265996288, 2274615243398902573296635156984202774475404401958391492265199663094869499760834831297371912680724922070810398498450664844161249042644148684077887315602631439470121242852110659561587200, 4304009120996109919805761605834824348704444631274511095333905382941578569832672992785509673296312217612550016938506366969196988982429078845420504072195767333640555386491146441636047360, 3579548750160957944129730722162589778162600837453921578844743499425421313022641267634237495985201281964810229411801846840510457202739441811220748858801557504291754442484391636386032640, 3894341236464208158488885039990630986023533126942278112800783184546888508307603499266751436037702387895342477027432108187726072229476328770159486215730384908214258249310371772180988160, -23248696757211420958728280387232022301995358248858383968555148708189735122963654694113062979262584716562959803486413327421298614030350628219916046822036176858738295471993743003671264640, 5653460500682629098674198002792505465124038467328988553680440324828224115682497824996568511961208205265662998117022923148613081092554878722500990393208643905223698049903578625227993600, 2974856027523701018327966823137842973637659532460272561113056971512472841023625257324900734615051188266598970858452279849146314336582298673462175779336008513753765201484765235975001600, 5621756549886052822665254979844094138160172866557561604958017512217463877445704132988880031124478325348671380724424274391081377579318726391225534521435521290463982655139362138525662720, -4818160628880495742520675444155766006003764281040131463872679648206010578054017174631431255104039873484620206326353232540173599607061533665081507080549982187868878813575653275814496000, -23198342892992680228685078839092044142682051330236762937368225853489886288789789712944393302607755419948426051455471733044914075851056847015857318541241503818104117189903957320215984640, 5811018909885169701306475453043433072782742743830808665277275666693305500026882633429870542136169157496645351139846712984002009949753247215055108807875460070180041233066869316433686528, 5323568891392560599195606069342375633460069304677074260285536882874745638300716786289037106543132506000322418951652803723936529916500096029677183714368751271501483506642101669668853760, 6066706143656435189920989524901818630695880052867805215774118498447261991528376191455370977651569570692075257277052255644935106029825038768235638819685306293398330857853104174905131520, 4096679989231180128068206102598427534525745355106329255073585651817038695599480833657125424358380711712103851578627762351750101362357782820929865227946761561698800984532215082984094720, 3671001254710599647800271558449377963406366555065296596750372575473084565274437147824829132837186928522189435563314433019824819159095402969779887973830418707497403378211497237338899200, 6029789102410421351772079334031523164220500089364654076918072638808275290027545822988094659226608747414858369284156640479226658908419911821133501323880662060939323070200969745024916480, 101664617519116077703589776107290589953633985905441440586780886264271631327812632274544951280831662059182471434223410523879708089762820694655827184787450227893001221532815775482770773760, 0, 0, 0]
private def u31m_r28 : Array ℤ := #[2066265188109132886584429884169298759948907043465087638533402226976373357403618203986159032450543249788475314572545056732582175460400166103404495177637551110522442851345172376942881502385920, 2001694400980722483878666450289008173700503698356803649829233407383361689984755135111591562686463773232585460992153023709688982477262660912673104703336377638318616512240635740163416455436360, -6346770284830005832620664188483562206665978796268413723047260225829771810045749144796027548894311883139340191506033579208543426967557281038972922036519509205367763914483413590114918573083835, 2239943844217193500042700875669313983282066102742746426444738878934832428236060772429989457922282361019150619134885061501204657452127250522479285872420435505473649419814235073645126177493760, 2178022319677535506652097365885186313071143602306348388213694414733508935628573515499833499349911574596746215000146652349128086392753540471978055613928043658567526899795331940599647929798620, 1772802611916683279875116210282623033856047137408346437251591899047249318284594431126657982440105209655537027753161474751936045767537744375097919611081344782834738511573215415374742336738560, -14488338131788919932235374472172879219641743937472024460711699501476513660088403472974039282040657526360422881090428490217323832197450453791407348887747662881601678666185699202308024562938240, 2398156405407788239671576037296295518023979013464516625493471249945359259776104020309323087202319196627235485154177160232320078966924579577632643297383659295936335075992880749214798440154880, -30425902271942410750802245253408466559098451360301314385082783873228523727163589761172155078598811011820292608981306271247249968163190719838689607089840066326536482320610338275771620061640960, 2721399590616012058249322251953680388659901965532127385963379988216874997255068175338251915900001697856695864048519343436556193766254217703973880017077727698450403392517919019553322201631084, 220045342126444680586680701421261339546442903496739710693427279818745259964427346734879780970659278067035551150198271811189119238402756407066943993093137623607104643849487522277009968961536, 2875523638160527750126020380631520426140837028244699251918205450866103065231114781216009191650588820768831188870456263791042379444680324490831078290394381412962362855553615282459198061112320, 2370663506428103220706712335081188841596099876075786069355272330277969148731499995963988536344513969398285968854505101023940719910720132831312241167980573285630576288534402560357018632351744, 2191551776326821061627258008732325943698063913605064280131465313398594755286055206309603297554563303981109312289259047463113892658599826343597206280632831120765820530367173756139608558380800, -3457418541118873136961341478317391467266233234474531212897089710305872714739570525479000679725392151309090113983272989641414476058898902881128708743011322957587971414717790124134988936367360, 3657650153437892370632517542573575067721936157502554470832191961216439644496735397944694440705307135326810399720213212056033730385453094801802513834744740114704820024635309282968185709104000, 3376595205583212458948083350677396563961826271698996914116847993527846407333494537013304975314497803363253525361854578333070888602883981142213965919499670102637700024490940097883333229012480, 4246824775569663290590580834679783943031230221816969916007584093226840194862547339710709856981546312033533657744560222138925994946605130532930543374545389407533262170649997252448187263518720, 1194034707282197794754654353774194856356396511096553754958158361169133857298659951121958227399628758716888986440697305415610492327029983664241628500256742971265522274837058674922990447275520, 3683970836362784958012673782077327297696713050684541595221648965624150847933283332942080522470881418047483821454678434022004685574317877050773925489173604113527051059832141371700383922844160, 4790681181178851328501676497611582053428831677724227316078708117790914949394366239476303070857307558552017678443807145548237518440459370836563391515033686917579810020093600822730870372861440, 16742250065811281524813882321626100834835194523486158191842805146692351436183177726614441508966927725307682269281702852124373464183908551621284256774308861788656341494637319761915574600192, 3677816755472640131091816971555718384900177525993662781416899638904908071825910212492908352219722692572478066207057788209764845848084127718249139489662445691087607474099697248129472488099840, 4100628213965485323968784612569698898562477512024646592379422714870196672610617710426126291034027998211774302241413894810390689006175102841838669410542427466375445605831106982441520195655680, 3417914833542657506740532831642985799868966861701215134780243962744717992893531887355046438567011269711166289367920815735938878775186090668836277235811023503418453516246817788431557728938240, 2106089405324562522606935356188011526679106570257011590507848745117966696377785603738482983697940715964910118769115457152598758290990769863227837900300207446273199404867941734575175910929920, 2977651131210030521136540401794908392907773675835376065433976498529019691589321626451808944936333098407601109640034590695230314657625898241640742590937113668721445104746146172189810397863680, -957539360868939737045514665122952520836167266880777315834812430239775163426152110557611854387481259608442761995361111175708849844351972157938624608419118069145229665404035754675881768757760, 66430962682695722443488140575992460195730230225568643004872684306358255670434893788576540949742311074024931607056399102427817265803187847047509689383779401952604150410020469846299483760559360, 0, 0]
private def u31m_r29 : Array ℤ := #[10564759107382942606792904892092666505646349108273293358232024042169735336006888175622843215995928015310946643255605096606243058317150664013901955452644192702608248133221005837992344219538884183015680, 10234610385277225650330626614214770677344900698639752940787273290851931106756672920134629365496055264832479560653867437337297962744739705763467519344749061680651740379057849405555083462678294052296440, 9808168285890674581566850505289155232455529836196429901587803570399767310641811548462353141933719628797792912293289627448243880963708884689989706038717850777291251196597105680323621651733365133450755, 9311091772019824571870631876467331543295237223978811080864565070540199375244636921160800016075521229810512925390910301458901484029824998074056976808078256362125687168092184378848629701521909051285760, 9053693802360622690677092774113066368420489079565935293773357141907477517515518352426787515631125811197962688270728886875302043966500508944605882497278016102115001104551174474144881524676952430877620, 13344311561711865807183122011548944305734911271800376360514256211588082467482507183411856681438395688722208507488162432849561953753327672241075228947751977977101221448829792007242949334341896785299200, 8258925887758547797904207994267673755899457251898019491299512888310025469751724175772501365323548027248279467209402258268649300346041632832258432530586213174851457469356436727634745146935982071768960, 8055779161364928431294841716283996542391460114539780008176162673063016529194475086962835188296753611012448810014097335022175123951563843333193325331003366726661955652140059062239789708644149346161920, 8849158950466910263081389573290327660259254862200838156092925891112045025213281643923092759313468594969195989492848390521795677852541281457012210297853268183980092570906236265530587276705856524739840, 9321775662738415121478668007254180420076307033313973469520855171920067090913291971509454266830946896468940685984346276778193398298164985200286318716653690080376120036700347802825751911126607360373636, 18365145120521735211818693258597537357134423971046266532207425550182040015683343698474207447737638395832823932924012844739804565033181748021345892312274655451170177423417650705561644914774862706663424, 7763796516873230012750288569722751080122233728406078613146680034926852826131207173514120371878517600616471364275919232341104481524629708956437502424605365311802250250639836852173037008800529003225600, 14690594868364774467616082428641605730160573267057712163163547413049534653219809297914093145661227324032618712555733851555103158338541768531871298969522728816544900845972725347915103898787196200225280, 12217841324649841354319750126027607175004815010569675415165019388419888672379858599227281760503162748130513965589329277133502736975540424935824042455530536039802607927108792728176498499248749715614720, 13292302078305501623280082956460206107895048574347480905583231140115683023289389155824774540667308580734788659761468587001812451262373251662415785004952764251024610768721795918052643271388672019943680, -37094230646866593990296086961783919302485574848165109063403633909080148894047584585089218484472041039356377563466299224484596146816367463697770614623953116920094412712397310804858874794701227247088000, 17265369678965786630736917124905092029975549347115268789758683469912578027765089104641312856301943521201286321593320619723809147317724817167385810674556929119117427552201582046681120483464380401190400, 9085053137046698306917956306696011260080736146584143459241503605074827197818557851191108676870621025978884180999138009474168640762671458340878831485098890610782307432226302997768047192610681697702400, 17168547488252587592897769621679856350777591936099402956276650913020457497540324356068782343107170172376717377596366635329236289738499742661845502441045178684047883925612862951487207860658540708334080, -169849554894627567069780365207298205502520621824812999298378200814572931882658201406101677549257815178187117629984130902265954633556999522193570073132403787329416428010867321350195056722605342308026880, -28222969615165813420232115175859667417799900858162555956969770563689216037306397413545696923068321199768025348953012994299518335579085940704651715621793193043519313722424526195899380252509488004331520, -386123795646584303452764695576330976086533393092731546312133360081533272007260140983683669468211578909558611630797208263781001204507127295067790600363327563041733853013189844370574032788249135704576, 29676797781879771017606647797514998236832805382374047022653126265567746036226123417550638435689027412305625101850324825363439384710691859117904941665629896355446165550253624816409080207995125901962240, 4682227678932392670020102415003234399384253176780390520655650346645145034993609508558079567617459810194957412611541417241696353876163250523344587707265166344316218526405116622793946682290033166924800, 12451202326441179799097261821465127613651747164312374032033849970585490634070818057031174513916199076828107869740653059388158951207895160928707616063217241345754504258764175532100052016183993835691520, -18995971267664596193282796889542623928163123592766291231182962337163338986459173056480334192642342311319600664018446583868139412999323820252695520838121620943324000135076458833732497037100967267100160, 27541605617231588149835824842916603241903607325102858512414875931121467903236852427073757737445092038196186725979345848720860376105645391884899994716966861794755985607296201648007747307196012659256320, 28404849316153569129893308811111557279319416381097327996136143350040481606944461972350719795524004714728699662507233984300216482417755240911836038316277399935283579892398327915319753868314019660899840, -63244060278136283511739762371895568655876354922883365109840762300972053730135281404492877841432262623008694607381204623939980428793856177589298144023537323903380382516986297163333421373790449259934720, 356973977520087251660620791973246992685600059056246331114163095989545036837823071501696099002629475282242615501483813057402670589550566433503981171095795248397023547708561605846835828102940626093154560, 0]
private def u31m_r30 : Array ℤ := #[292922240371264372894680278933588180246827168537220552122896554497684967842700591988844945870358346715100711395069976137103797038700905264633842524270287670272540308453276634879236547128444600084409348215040, 283768420359662361241721520216913549614113819520432409869056037169632312597616198489193541311909648380253814163974039382819303381241501975114034945386841180576523423814111740039260405030680706331771556083320, 271944736178009762856649790207875485046859077040414392791178702287564299572715523552143810423913413031076571907141787741868499073689772726150950155995722798052501614488523750870957888154402343567947741246515, 258162617286417179077759009739985627337438530490776580548362476337267468568412264632937511008115576276720404480451042009585917538434790424825623881093590987520792632790094240629042840670681087589844085633280, 251025910318162858021522883268808140043254532652690208730318802111597814990198944817363517314381612028686066375823188684801691452636713285677800143996051813586924567220175770034730358296371394062720991919860, 369989092902004475658589176534276106598146074345616180504473529254933865086531015492312882734969506619190072018219934934525750625134437965224352897361189897841334382621426250109396570005078452958770829817600, 228989894564831875012064731034487499044904184274534408416650723069333339613327126856102420547942651815939415150499811931753739334597372464603587087569716643419182232359863247532565799008983907323537519402880, 223357376718047967505817028504815936385125087321150373049035172458768787533280821910837266311537259372955843100880797687184090314499814022292814755371241190051883894081580483000509380107634836156404589077760, 245354904813755068773517475039566996194012171826346795611701564059812122920957347147831974696469267918529952130863005451089161158013841516749474868028514855872700991593623836599502795131255255172290037003520, 258458842611894244318655431138935967052723975742045988248569971358531467946345025594137071839511024975752302995664137344187892863484521631902914173808447189921106676907926798403921194978320943366117643629508, 509198496507813174655414861286595605694596107472890565204068950025566455734961923604221437091202813549214605351099502309790014521121453858796887745350113329992518602314308249893101230167702758931485546012672, 215261762846997631583709001735998108578600335502293062973855291426434250636361474408984751915195052111405302660305726035378479264633861504813447814662964244328984256643578592425758441188067573730171124236800, 407316619100270269654510569893614470961254801084805398808266112306448204280905019186648310231483607199373769938725808942266389119509302579558955385797523420690796161205438411368341984729450073727704792803840, 338756181465229102783867466866035924279516277682753551656286880815173945551105309612261141322172147971116720281359596571038325011849986187540659747009026444518789157707616656585254643694141069423783338716160, 368547059605731979849136597920099305000254203724505000248960337471439888339828824888769705059954653269381749760943373841623463663495856393349976887819427089949688969861181872417886659925597120626181511799040, -442643252435912783093267323753942095810574488573706111929635426250556177843521745025852316453880135057480394335806563627478561751668619946931388325550111034631729863285062045867758183483799556017161413633920, 450546573547766658867286978199401104113495211827799975675041922543116251800337563851048450482132668851661033982652169359662206986503756647193787363721349209743650677425192462103287741138883834286763906457600, 237078014401425067992573739856969291189621928376519252473949215251837412047734743466396376128261434254600200798586346490727665049709193484220236058337285723278057281901581226165717730431042590419892735385600, 448019960617933738130921273829056141337365965656701637134089401291461177221929096311398354376617898381541378816443437975115930907952867346307282853781440294721870210470181627796288188356699776135661876715520, -2295681273434374435928596589619915129521429265252527151607659318524873555616570618933762950708348126679664386023219842571181111531345881009183979872762459954277778613191060016570222608282854729283779350307840, -314570681570013947233698489126220429191711862977429814744692999208950437419997531259790158664516582253003855603495743979746858990975180132081621319630447911772650059050768674639752089148952246143401761992960, 208605145798466716165534955459575112617097418187126289653756186121412086773797476329173209922903542523797631293380051534582043322386275145351976828419982390552470652940046161880918966659424406636937026703872, 629146480495928219015011669485247610651233597060474530022306474198604180100694940762551769267909451062320090780042365627541634389536305726847327324591364263957064449383797590287571675331398928514472261396480, 262347319018699324033587760442882874702933143413051434725541526321691680747271248845605379832022253957026609108746868668519563318445518637499634972955623706841712050130404781349300448689345456072142708321280, 337374229400376430422742345929126627064287350280880988864357575324156373410252362714345916490113385636833731648648013911370573170476464344080162512153883594281824956591502137390634464809705766649354015528960, -129546896222016729954737677017091602139903994371554121805662560879064924470764309459813762472385401041891686629178298083642322318591757368046250933837109811000629254659027212827374938697450308749391229841920, 555463063235817559195291992176442892968032845654656188146254515213657947204275682681989986247537267526659106266979271804267236427863238181798406972387654288297045601957758256888832105138067327980951339363840, 568646838231531228240140474419435880426509878613095067791937139867862696850804142283621629457413393149797235242149350409110907733276264581646461092665773299056439886055884513794816523785716134075529326511360, -765497415649821402974031213214086606027466781384499732724478555908760443591768833215387630744950557060375624955277172975527558584642426996030682438932645344729827675652704194921919437484692602618563481964800, 577450744333886180642015029857307613037029166730978583861210306476279769304857221684074155541326510212388275385818756064607109817762914128129744549856177980278732010409157384781199500106675536165191331429120, 4581009081963408235509999362333561446161901773855666666368800427784146278793293588262144962190385254084232475559430949254612894002991260455412124619870618904491349827065239820788773529439915345223297634250240]
private def u31mArr : Array (Array ℤ) := #[u31m_r0, u31m_r1, u31m_r2, u31m_r3, u31m_r4, u31m_r5, u31m_r6, u31m_r7, u31m_r8, u31m_r9, u31m_r10, u31m_r11, u31m_r12, u31m_r13, u31m_r14, u31m_r15, u31m_r16, u31m_r17, u31m_r18, u31m_r19, u31m_r20, u31m_r21, u31m_r22, u31m_r23, u31m_r24, u31m_r25, u31m_r26, u31m_r27, u31m_r28, u31m_r29, u31m_r30]
private def lden31m : Array ℕ := #[1, 32, 96, 77664, 2019264, 1734547776, 24521301909312, 710798978445226944, 10099742684728229647296, 11859428621721263505074880, 31092136784424936120315429618240, 73440544302846839651800594063456618080, 10548592482402216459011928445180232690607328320, 2369245677455421188841998236860154629273869650434240, 461051284445085019995916134462052532775749114917374430180509120, 392651961650746116359580706538304476107734109715857034671798375888320, 308709632019738154986781926328778575298119820336841691310132951495650625795520, 265268441399599477233339250295888524855609488307471776382080272335852297192293655577280, 33322125012869144291601538441359330318734784213142406283939019948193442284530302705125552020474560, 12667786928785977386855587885277903247327883588353131458540087843876884572863602746425517121521862151542720, 51773446709770539636193035172678457457991821964899255381021712932182335486650214111697181359211736904660065533132480, 3432002087606632707051035771027300846628828813482446110366475032239356213177226585767535365452038868277264671135792397450560, 7952155021109984965325265793696192394097551523554468390827753127929371341101056415682109014453944676441201054076104604420825126720, 504601472116281415382998134901262760911379147642621291543511911250819581521625248886804347629459139426955218657780423258228356771266192371520, 72019133893127209109998176975610797177862821218417604254172460051704473180787376699642670614849533794288394742574563516067575683390906562385127124620480, 3642144293363591254028625795306535899553177249827913624964793328398045803894219247322693151481410579007155215299505478271665362083792796483862192225725330395660480, 176860827421145120616951435068974409504279660844053766175685905579829347096552685764452766946763191824115776147241819907321348162742710916615787923059845406091131659267766720, 7996019556327728314957063829762924721598411712439151037949927073546070637274972831290881630026209307874455560612968585380900956098065181878712065364626164602992527885716780116348918080, 1072908198925667251358965217354908381103469982319246756308469106357481865831828752419813077599944582452665807091794020708393294607812786249192784120988298414138778450560980756727591220113888960, 580687114058282306401737680239135924955739046731333500186511959764648573433002718872886772510414483111062670108020847508499175191190905291544256416723351017341942716542289327974756508520754272470720, 756715787625766296644590720578436132304303518721153092984149432452352833593643195971182776831759062347343504437264105020851475683310671933637426521031576481537395796837631306771361080081815216884724149555520]
private def uden31m : Array ℕ := #[31, 31, 23808, 19260672, 83462912, 215083924224, 3040641436754688, 6779928717477549312, 1252368092906300476264704, 546211398234705050576591616, 3855424961268692078919113272661760, 18213254987106016233646547327737241283840, 42194369929608865836047713780720930762429313280, 154825466530356863848446900782337384713788833916576715520, 5532615413341020239950993613544630393308989379008493162166109440, 146066529734077555285764022832249265112077088814298816897908995830455040, 114839983111342593655082876594305630010900573165305109167369457956382032795933440, 10964428911183445058978022345563392360698525516708833423792651256548561617281471097194240, 92276653881791476499819644914533530113419402436394355863215747548843378634083915183424605595160320, 50671147715143909547422351541111612989311534353412525834160351375507538291454410985702068486087448606170880, 621281360517246475634316422072141489495901863578791064572260555186188025839802569340366176310540842855920786397589760, 425568258863222455674328435607385304981974772871823317685442903997680170433976096635174385316052819666380819220838257283869440, 38456621682087887292312985378314786417855759167909409138043014126666439805564708826238679193899276455269648297512041866979110312817920, 18165652996186130953787932856445459392809649315134366495566428805029504934778508959924956514660529019370387871680095237296220843765582925374720, 864229606717526509319978123707329566134353854621011251050069520620453678169448520395712047378194405531460736910894762192810908200690878748621525495445760, 14568577173454365016114503181226143598212708999311654499859173313592183215576876989290772605925642316028620861198021913086661448335171185935448768902901321582641920, 651408196046197869995108255897608716193980533009782188290645117581153634850669298063132963407880270876941274522514425797262787292478103574070030766121410802632682943045635840, 95952234675932739779484765957155096659180940549269812455399124882552847647299673975490579560314511694493466727355623024570811473176782182544544784375513975235910334628601361396187016960, 64054220831383119484117326409248261558416118347417716794535469036267574079512164323570930005966840743442734751748896758710047439272405149205539350506764084426195728391700343685229326573963520, 327507532328871220810580051654872661675036822356472094105192745307261795416213533444308139695873768474639345940923757994793534807831670584430960619031969973780855692129851180977762670805705409673486080, 9080589451509195559735088646941233587651642224653837115809793189428234003123718351654193321981108748168122053247169260250217708199728063203649118252378917778448749562051575681256332960981782602616689794666240]
private def udiag31m : Array ℤ := #[32, 24, 25079, 19808256, 86171444, 228370681344, 3117318855740544, 6968463576588284160, 1324743831965373315170304, 563764119786844918189239108, 4078593829513834929663494768760576, 19139580388817963158398793032819989318400, 41725670260780421383400940417550841598292152576, 160999107805805111699106461336545235673890226985981648640, 5537965207562181198340162053043872729589536011791791545955786240, 143658180719144115942267067952513911724202780055644693968773660420690560, 119674471460665731533179061862475287518816941944383931819738800894054261074494720, 11349968941242029535415879911297458772796673748411477139172007894063428837647251961601280, 89457123166307417887740468356906896786784206599652472105396750568653119974903561225657598159991040, 52717956793270847401932395883371863199324556321598088270322714469987724294070445838103432367775465980558080, 654991731849696969579329303609347575057478562537278336316319566630465456864028257174733103064265639308590820434195200, 449234395690313812490207520795066797245945625595309769529884414997743282488458972071823210883832871981270238526010212888981248, 41269942055282142388644227879304402224839783148934745407810076078409329926769314922926325562759751572974563054290028447011219041002240, 19672805927233399139580371774357302958893268621550874741310056478172441182219438999847761563147459560874302994181547510799476685785109593611520, 918671550444685056605792185000796347832756977973554688023537256247780439357144912648189497473772734708299808686413252842510371533683216456357534543934720, 13988862147720689073605365794305214176909346554469949262103504065780048127132398608624075552363660381979324647989046307522338717511620879820479168340071050052826880, 606486179649003157360959176659795866956372451636410456462239711997548815954865799652702338808362472295226288082765565327233971889738702225746019690006093135583773722697027840, 101664617519116077703589776107290589953633985905441440586780886264271631327812632274544951280831662059182471434223410523879708089762820694655827184787450227893001221532815775482770773760, 66430962682695722443488140575992460195730230225568643004872684306358255670434893788576540949742311074024931607056399102427817265803187847047509689383779401952604150410020469846299483760559360, 356973977520087251660620791973246992685600059056246331114163095989545036837823071501696099002629475282242615501483813057402670589550566433503981171095795248397023547708561605846835828102940626093154560, 4581009081963408235509999362333561446161901773855666666368800427784146278793293588262144962190385254084232475559430949254612894002991260455412124619870618904491349827065239820788773529439915345223297634250240]
private theorem zeta_and_trace_p5 : (sFoldIndex 5 3 = 1 ∧
      Matrix.trace (syrCenteredC 5 3 4 ^ 1) = ((-2 / 15 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 5 3 4 ^ 2) = ((244 / 225 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 5 3 4 ^ 3) = ((-728 / 3375 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 5 3 4 ^ 4) = ((17236 / 50625 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 5 3 4) = ((2 / 3 : ℚ) : ℂ) ∧
      Matrix.det (1 + syrCenteredC 5 3 4) = ((2 / 5 : ℚ) : ℂ)) := by
  have hsf : sFoldIndex 5 3 = 1 := rfl
  have hcz : checkCZArr 5 3 4 cz5Arr = true := rfl
  have hc2 : checkC2Arr 5 cz5Arr c25Arr = true := rfl
  have htr_chk : checkTracesArr 5 cz5Arr c25Arr (-10) (6100) (-91000) (10772500) = true := rfl
  have hlum : checkLUArr 5 4 (-1) cz5Arr lden5m uden5m udiag5m l5mArr u5mArr = true := rfl
  have hlup : checkLUArr 5 4 1 cz5Arr lden5p uden5p udiag5p l5pArr u5pArr = true := rfl
  have htr := syr_traces_1to4_of_arr (p := 5) (a := 3) (L := 4) (by omega) (by omega) (by omega)
    cz5Arr c25Arr (-10) (6100) (-91000) (10772500) (-2 / 15 : ℚ) (244 / 225 : ℚ) (-728 / 3375 : ℚ) (17236 / 50625 : ℚ)
    hcz hc2 htr_chk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsub : (1 - syrCenteredC 5 3 4) = 1 + ((-1 : ℤ) : ℂ) • syrCenteredC 5 3 4 := by
    simp [sub_eq_add_neg]
  have hadd : (1 + syrCenteredC 5 3 4) = 1 + ((1 : ℤ) : ℂ) • syrCenteredC 5 3 4 := by
    simp
  have hdm : Matrix.det (1 - syrCenteredC 5 3 4) = ((2 / 3 : ℚ) : ℂ) := by
    rw [hsub]
    exact syr_cent_lu_det_of_arr_int (p := 5) (a := 3) (L := 4) (by omega) (by omega) (by omega) (-1)
      cz5Arr lden5m uden5m udiag5m l5mArr u5mArr hcz hlum
      (2) (3) (2 / 3 : ℚ) (by omega) rfl (by norm_num)
  have hdp : Matrix.det (1 + syrCenteredC 5 3 4) = ((2 / 5 : ℚ) : ℂ) := by
    rw [hadd]
    exact syr_cent_lu_det_of_arr_int (p := 5) (a := 3) (L := 4) (by omega) (by omega) (by omega) 1
      cz5Arr lden5p uden5p udiag5p l5pArr u5pArr hcz hlup
      (2) (5) (2 / 5 : ℚ) (by omega) rfl (by norm_num)
  exact ⟨hsf, htr.1, htr.2.1, htr.2.2.1, htr.2.2.2, hdm, hdp⟩


private theorem zeta_and_trace_p7 : (sFoldIndex 7 3 = 2 ∧
      Matrix.trace (syrCenteredC 7 3 3 ^ 1) = 0 ∧
      Matrix.trace (syrCenteredC 7 3 3 ^ 2) = ((16 / 49 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 7 3 3 ^ 3) = 0 ∧
      Matrix.trace (syrCenteredC 7 3 3 ^ 4) = ((-264 / 2401 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 7 3 3) = ((6 / 7 : ℚ) : ℂ) ∧
      Matrix.det (1 + syrCenteredC 7 3 3) = ((6 / 7 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 7 3 3) = Matrix.det (1 + syrCenteredC 7 3 3)) := by
  have hsf : sFoldIndex 7 3 = 2 := rfl
  have hcz : checkCZArr 7 3 3 cz7Arr = true := rfl
  have hc2 : checkC2Arr 7 cz7Arr c27Arr = true := rfl
  have htr_chk : checkTracesArr 7 cz7Arr c27Arr (0) (784) (0) (-633864) = true := rfl
  have hlum : checkLUArr 7 3 (-1) cz7Arr lden7m uden7m udiag7m l7mArr u7mArr = true := rfl
  have htr := syr_traces_1to4_of_arr (p := 7) (a := 3) (L := 3) (by omega) (by omega) (by omega)
    cz7Arr c27Arr (0) (784) (0) (-633864) (0 : ℚ) (16 / 49 : ℚ) (0 : ℚ) (-264 / 2401 : ℚ)
    hcz hc2 htr_chk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsub : (1 - syrCenteredC 7 3 3) = 1 + ((-1 : ℤ) : ℂ) • syrCenteredC 7 3 3 := by
    simp [sub_eq_add_neg]
  have hdm : Matrix.det (1 - syrCenteredC 7 3 3) = ((6 / 7 : ℚ) : ℂ) := by
    rw [hsub]
    exact syr_cent_lu_det_of_arr_int (p := 7) (a := 3) (L := 3) (by omega) (by omega) (by omega) (-1)
      cz7Arr lden7m uden7m udiag7m l7mArr u7mArr hcz hlum
      (6) (7) (6 / 7 : ℚ) (by omega) rfl (by norm_num)
  have hsym : Matrix.det (1 - syrCenteredC 7 3 3) = Matrix.det (1 + syrCenteredC 7 3 3) :=
    @syrCenteredC_det_eq_of_even_sFold 7 3 3 ⟨by norm_num⟩ (by omega) (by norm_num) (by norm_num)
      (by rw [hsf])
  have hdp : Matrix.det (1 + syrCenteredC 7 3 3) = ((6 / 7 : ℚ) : ℂ) := hsym.symm.trans hdm
  exact ⟨hsf, by simpa using htr.1, htr.2.1, by simpa using htr.2.2.1, htr.2.2.2, hdm, hdp, hsym⟩


private theorem zeta_and_trace_p11 : (sFoldIndex 11 3 = 1 ∧
      Matrix.trace (syrCenteredC 11 3 10 ^ 1) = ((-4 / 1023 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 11 3 10 ^ 2) = ((98224 / 1046529 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 11 3 10 ^ 3) = ((-201522880 / 1070599167 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 11 3 10 ^ 4) = ((5897194240 / 1095222947841 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 11 3 10) = ((32 / 31 : ℚ) : ℂ) ∧
      Matrix.det (1 + syrCenteredC 11 3 10) = ((28 / 31 : ℚ) : ℂ)) := by
  have hsf : sFoldIndex 11 3 = 1 := rfl
  have hcz : checkCZArr 11 3 10 cz11Arr = true := rfl
  have hc2 : checkC2Arr 11 cz11Arr c211Arr = true := rfl
  have htr_chk : checkTracesArr 11 cz11Arr c211Arr (-44) (11885104) (-268226953280) (86340820867840) = true := rfl
  have hlum : checkLUArr 11 10 (-1) cz11Arr lden11m uden11m udiag11m l11mArr u11mArr = true := rfl
  have hlup : checkLUArr 11 10 1 cz11Arr lden11p uden11p udiag11p l11pArr u11pArr = true := rfl
  have htr := syr_traces_1to4_of_arr (p := 11) (a := 3) (L := 10) (by omega) (by omega) (by omega)
    cz11Arr c211Arr (-44) (11885104) (-268226953280) (86340820867840) (-4 / 1023 : ℚ) (98224 / 1046529 : ℚ) (-201522880 / 1070599167 : ℚ) (5897194240 / 1095222947841 : ℚ)
    hcz hc2 htr_chk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsub : (1 - syrCenteredC 11 3 10) = 1 + ((-1 : ℤ) : ℂ) • syrCenteredC 11 3 10 := by
    simp [sub_eq_add_neg]
  have hadd : (1 + syrCenteredC 11 3 10) = 1 + ((1 : ℤ) : ℂ) • syrCenteredC 11 3 10 := by
    simp
  have hdm : Matrix.det (1 - syrCenteredC 11 3 10) = ((32 / 31 : ℚ) : ℂ) := by
    rw [hsub]
    exact syr_cent_lu_det_of_arr_int (p := 11) (a := 3) (L := 10) (by omega) (by omega) (by omega) (-1)
      cz11Arr lden11m uden11m udiag11m l11mArr u11mArr hcz hlum
      (32) (31) (32 / 31 : ℚ) (by omega) rfl (by norm_num)
  have hdp : Matrix.det (1 + syrCenteredC 11 3 10) = ((28 / 31 : ℚ) : ℂ) := by
    rw [hadd]
    exact syr_cent_lu_det_of_arr_int (p := 11) (a := 3) (L := 10) (by omega) (by omega) (by omega) 1
      cz11Arr lden11p uden11p udiag11p l11pArr u11pArr hcz hlup
      (28) (31) (28 / 31 : ℚ) (by omega) rfl (by norm_num)
  exact ⟨hsf, htr.1, htr.2.1, htr.2.2.1, htr.2.2.2, hdm, hdp⟩


private theorem zeta_and_trace_p13 : (sFoldIndex 13 3 = 1 ∧
      Matrix.trace (syrCenteredC 13 3 12 ^ 1) = ((-256 / 4095 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 13 3 12 ^ 2) = ((-458624 / 16769025 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 13 3 12 ^ 3) = ((385728524 / 68669157375 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 13 3 12 ^ 4) = ((210955929650176 / 281200199450625 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 13 3 12) = ((32 / 35 : ℚ) : ℂ) ∧
      Matrix.det (1 + syrCenteredC 13 3 12) = ((16 / 21 : ℚ) : ℂ)) := by
  have hsf : sFoldIndex 13 3 = 1 := rfl
  have hcz : checkCZArr 13 3 12 cz13Arr = true := rfl
  have hc2 : checkC2Arr 13 cz13Arr c213Arr = true := rfl
  have htr_chk : checkTracesArr 13 cz13Arr c213Arr (-3328) (-77507456) (847445567228) (6025112306738676736) = true := rfl
  have hlum : checkLUArr 13 12 (-1) cz13Arr lden13m uden13m udiag13m l13mArr u13mArr = true := rfl
  have hlup : checkLUArr 13 12 1 cz13Arr lden13p uden13p udiag13p l13pArr u13pArr = true := rfl
  have htr := syr_traces_1to4_of_arr (p := 13) (a := 3) (L := 12) (by omega) (by omega) (by omega)
    cz13Arr c213Arr (-3328) (-77507456) (847445567228) (6025112306738676736) (-256 / 4095 : ℚ) (-458624 / 16769025 : ℚ) (385728524 / 68669157375 : ℚ) (210955929650176 / 281200199450625 : ℚ)
    hcz hc2 htr_chk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsub : (1 - syrCenteredC 13 3 12) = 1 + ((-1 : ℤ) : ℂ) • syrCenteredC 13 3 12 := by
    simp [sub_eq_add_neg]
  have hadd : (1 + syrCenteredC 13 3 12) = 1 + ((1 : ℤ) : ℂ) • syrCenteredC 13 3 12 := by
    simp
  have hdm : Matrix.det (1 - syrCenteredC 13 3 12) = ((32 / 35 : ℚ) : ℂ) := by
    rw [hsub]
    exact syr_cent_lu_det_of_arr_int (p := 13) (a := 3) (L := 12) (by omega) (by omega) (by omega) (-1)
      cz13Arr lden13m uden13m udiag13m l13mArr u13mArr hcz hlum
      (32) (35) (32 / 35 : ℚ) (by omega) rfl (by norm_num)
  have hdp : Matrix.det (1 + syrCenteredC 13 3 12) = ((16 / 21 : ℚ) : ℂ) := by
    rw [hadd]
    exact syr_cent_lu_det_of_arr_int (p := 13) (a := 3) (L := 12) (by omega) (by omega) (by omega) 1
      cz13Arr lden13p uden13p udiag13p l13pArr u13pArr hcz hlup
      (16) (21) (16 / 21 : ℚ) (by omega) rfl (by norm_num)
  exact ⟨hsf, htr.1, htr.2.1, htr.2.2.1, htr.2.2.2, hdm, hdp⟩


private theorem zeta_and_trace_p17 : (sFoldIndex 17 3 = 2 ∧
      Matrix.trace (syrCenteredC 17 3 8 ^ 1) = 0 ∧
      Matrix.trace (syrCenteredC 17 3 8 ^ 2) = ((-3076 / 65025 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 17 3 8 ^ 3) = 0 ∧
      Matrix.trace (syrCenteredC 17 3 8 ^ 4) = ((1599664088 / 4228250625 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 17 3 8) = ((398 / 425 : ℚ) : ℂ) ∧
      Matrix.det (1 + syrCenteredC 17 3 8) = ((398 / 425 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 17 3 8) = Matrix.det (1 + syrCenteredC 17 3 8)) := by
  have hsf : sFoldIndex 17 3 = 2 := rfl
  have hcz : checkCZArr 17 3 8 cz17Arr = true := rfl
  have hc2 : checkC2Arr 17 cz17Arr c217Arr = true := rfl
  have htr_chk : checkTracesArr 17 cz17Arr c217Arr (0) (-888964) (0) (133605544293848) = true := rfl
  have hlum : checkLUArr 17 8 (-1) cz17Arr lden17m uden17m udiag17m l17mArr u17mArr = true := rfl
  have htr := syr_traces_1to4_of_arr (p := 17) (a := 3) (L := 8) (by omega) (by omega) (by omega)
    cz17Arr c217Arr (0) (-888964) (0) (133605544293848) (0 : ℚ) (-3076 / 65025 : ℚ) (0 : ℚ) (1599664088 / 4228250625 : ℚ)
    hcz hc2 htr_chk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsub : (1 - syrCenteredC 17 3 8) = 1 + ((-1 : ℤ) : ℂ) • syrCenteredC 17 3 8 := by
    simp [sub_eq_add_neg]
  have hdm : Matrix.det (1 - syrCenteredC 17 3 8) = ((398 / 425 : ℚ) : ℂ) := by
    rw [hsub]
    exact syr_cent_lu_det_of_arr_int (p := 17) (a := 3) (L := 8) (by omega) (by omega) (by omega) (-1)
      cz17Arr lden17m uden17m udiag17m l17mArr u17mArr hcz hlum
      (398) (425) (398 / 425 : ℚ) (by omega) rfl (by norm_num)
  have hsym : Matrix.det (1 - syrCenteredC 17 3 8) = Matrix.det (1 + syrCenteredC 17 3 8) :=
    @syrCenteredC_det_eq_of_even_sFold 17 3 8 ⟨by norm_num⟩ (by omega) (by norm_num) (by norm_num)
      (by rw [hsf])
  have hdp : Matrix.det (1 + syrCenteredC 17 3 8) = ((398 / 425 : ℚ) : ℂ) := hsym.symm.trans hdm
  exact ⟨hsf, by simpa using htr.1, htr.2.1, by simpa using htr.2.2.1, htr.2.2.2, hdm, hdp, hsym⟩


private theorem zeta_and_trace_p19 : (sFoldIndex 19 3 = 1 ∧
      Matrix.trace (syrCenteredC 19 3 18 ^ 1) = ((-32 / 262143 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 19 3 18 ^ 2) = ((3221214208 / 68718952449 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 19 3 18 ^ 3) = ((40531932791013376 / 18014192351838207 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 19 3 18 ^ 4) = ((1441155179231576176 / 4722294425687923097601 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 19 3 18) = ((222 / 511 : ℚ) : ℂ) ∧
      Matrix.det (1 + syrCenteredC 19 3 18) = ((1018 / 511 : ℚ) : ℂ)) := by
  have hsf : sFoldIndex 19 3 = 1 := rfl
  have hcz : checkCZArr 19 3 18 cz19Arr = true := rfl
  have hc2 : checkC2Arr 19 cz19Arr c219Arr = true := rfl
  have htr_chk : checkTracesArr 19 cz19Arr c219Arr (-608) (1162858329088) (278008527013560745984) (187812784112638238832496) = true := rfl
  have hlum : checkLUArr 19 18 (-1) cz19Arr lden19m uden19m udiag19m l19mArr u19mArr = true := rfl
  have hlup : checkLUArr 19 18 1 cz19Arr lden19p uden19p udiag19p l19pArr u19pArr = true := rfl
  have htr := syr_traces_1to4_of_arr (p := 19) (a := 3) (L := 18) (by omega) (by omega) (by omega)
    cz19Arr c219Arr (-608) (1162858329088) (278008527013560745984) (187812784112638238832496) (-32 / 262143 : ℚ) (3221214208 / 68718952449 : ℚ) (40531932791013376 / 18014192351838207 : ℚ) (1441155179231576176 / 4722294425687923097601 : ℚ)
    hcz hc2 htr_chk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsub : (1 - syrCenteredC 19 3 18) = 1 + ((-1 : ℤ) : ℂ) • syrCenteredC 19 3 18 := by
    simp [sub_eq_add_neg]
  have hadd : (1 + syrCenteredC 19 3 18) = 1 + ((1 : ℤ) : ℂ) • syrCenteredC 19 3 18 := by
    simp
  have hdm : Matrix.det (1 - syrCenteredC 19 3 18) = ((222 / 511 : ℚ) : ℂ) := by
    rw [hsub]
    exact syr_cent_lu_det_of_arr_int (p := 19) (a := 3) (L := 18) (by omega) (by omega) (by omega) (-1)
      cz19Arr lden19m uden19m udiag19m l19mArr u19mArr hcz hlum
      (222) (511) (222 / 511 : ℚ) (by omega) rfl (by norm_num)
  have hdp : Matrix.det (1 + syrCenteredC 19 3 18) = ((1018 / 511 : ℚ) : ℂ) := by
    rw [hadd]
    exact syr_cent_lu_det_of_arr_int (p := 19) (a := 3) (L := 18) (by omega) (by omega) (by omega) 1
      cz19Arr lden19p uden19p udiag19p l19pArr u19pArr hcz hlup
      (1018) (511) (1018 / 511 : ℚ) (by omega) rfl (by norm_num)
  exact ⟨hsf, htr.1, htr.2.1, htr.2.2.1, htr.2.2.2, hdm, hdp⟩


private theorem zeta_and_trace_p23 : (sFoldIndex 23 3 = 1 ∧
      Matrix.trace (syrCenteredC 23 3 11 ^ 1) = ((-8 / 2047 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 23 3 11 ^ 2) = ((-524736 / 4190209 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 23 3 11 ^ 3) = ((75469312 / 8577357823 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 23 3 11 ^ 4) = ((-1442135846920 / 17557851463681 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 23 3 11) = ((203152 / 182183 : ℚ) : ℂ) ∧
      Matrix.det (1 + syrCenteredC 23 3 11) = ((4421952 / 4190209 : ℚ) : ℂ)) := by
  have hsf : sFoldIndex 23 3 = 1 := rfl
  have hcz : checkCZArr 23 3 11 cz23Arr = true := rfl
  have hc2 : checkC2Arr 23 cz23Arr c223Arr = true := rfl
  have htr_chk : checkTracesArr 23 cz23Arr c223Arr (-184) (-277585344) (918235119104) (-403568737537939720) = true := rfl
  have hlum : checkLUArr 23 11 (-1) cz23Arr lden23m uden23m udiag23m l23mArr u23mArr = true := rfl
  have hlup : checkLUArr 23 11 1 cz23Arr lden23p uden23p udiag23p l23pArr u23pArr = true := rfl
  have htr := syr_traces_1to4_of_arr (p := 23) (a := 3) (L := 11) (by omega) (by omega) (by omega)
    cz23Arr c223Arr (-184) (-277585344) (918235119104) (-403568737537939720) (-8 / 2047 : ℚ) (-524736 / 4190209 : ℚ) (75469312 / 8577357823 : ℚ) (-1442135846920 / 17557851463681 : ℚ)
    hcz hc2 htr_chk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsub : (1 - syrCenteredC 23 3 11) = 1 + ((-1 : ℤ) : ℂ) • syrCenteredC 23 3 11 := by
    simp [sub_eq_add_neg]
  have hadd : (1 + syrCenteredC 23 3 11) = 1 + ((1 : ℤ) : ℂ) • syrCenteredC 23 3 11 := by
    simp
  have hdm : Matrix.det (1 - syrCenteredC 23 3 11) = ((203152 / 182183 : ℚ) : ℂ) := by
    rw [hsub]
    exact syr_cent_lu_det_of_arr_int (p := 23) (a := 3) (L := 11) (by omega) (by omega) (by omega) (-1)
      cz23Arr lden23m uden23m udiag23m l23mArr u23mArr hcz hlum
      (203152) (182183) (203152 / 182183 : ℚ) (by omega) rfl (by norm_num)
  have hdp : Matrix.det (1 + syrCenteredC 23 3 11) = ((4421952 / 4190209 : ℚ) : ℂ) := by
    rw [hadd]
    exact syr_cent_lu_det_of_arr_int (p := 23) (a := 3) (L := 11) (by omega) (by omega) (by omega) 1
      cz23Arr lden23p uden23p udiag23p l23pArr u23pArr hcz hlup
      (4421952) (4190209) (4421952 / 4190209 : ℚ) (by omega) rfl (by norm_num)
  exact ⟨hsf, htr.1, htr.2.1, htr.2.2.1, htr.2.2.2, hdm, hdp⟩


private theorem zeta_and_trace_p31 : (sFoldIndex 31 3 = 6 ∧
      Matrix.trace (syrCenteredC 31 3 5 ^ 1) = 0 ∧
      Matrix.trace (syrCenteredC 31 3 5 ^ 2) = 0 ∧
      Matrix.trace (syrCenteredC 31 3 5 ^ 3) = 0 ∧
      Matrix.trace (syrCenteredC 31 3 5 ^ 4) = 0 ∧
      Matrix.trace (syrCenteredC 31 3 5 ^ 5) = 0 ∧
      Matrix.det (1 - syrCenteredC 31 3 5) = ((916974 / 923521 : ℚ) : ℂ) ∧
      Matrix.det (1 + syrCenteredC 31 3 5) = ((916974 / 923521 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 31 3 5) = Matrix.det (1 + syrCenteredC 31 3 5)) := by
  have hsf : sFoldIndex 31 3 = 6 := rfl
  have hcz : checkCZArr 31 3 5 cz31Arr = true := rfl
  have hc2 : checkC2Arr 31 cz31Arr c231Arr = true := rfl
  have htr_chk : checkTracesArr 31 cz31Arr c231Arr (0) (0) (0) (0) = true := rfl
  have hlum : checkLUArr 31 5 (-1) cz31Arr lden31m uden31m udiag31m l31mArr u31mArr = true := rfl
  have htr := syr_traces_1to4_of_arr (p := 31) (a := 3) (L := 5) (by omega) (by omega) (by omega)
    cz31Arr c231Arr (0) (0) (0) (0) (0 : ℚ) (0 : ℚ) (0 : ℚ) (0 : ℚ)
    hcz hc2 htr_chk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsub : (1 - syrCenteredC 31 3 5) = 1 + ((-1 : ℤ) : ℂ) • syrCenteredC 31 3 5 := by
    simp [sub_eq_add_neg]
  have hdm : Matrix.det (1 - syrCenteredC 31 3 5) = ((916974 / 923521 : ℚ) : ℂ) := by
    rw [hsub]
    exact syr_cent_lu_det_of_arr_int (p := 31) (a := 3) (L := 5) (by omega) (by omega) (by omega) (-1)
      cz31Arr lden31m uden31m udiag31m l31mArr u31mArr hcz hlum
      (916974) (923521) (916974 / 923521 : ℚ) (by omega) rfl (by norm_num)
  have hsym : Matrix.det (1 - syrCenteredC 31 3 5) = Matrix.det (1 + syrCenteredC 31 3 5) :=
    @syrCenteredC_det_eq_of_even_sFold 31 3 5 ⟨by norm_num⟩ (by omega) (by norm_num) (by norm_num)
      (by rw [hsf]; norm_num)
  have hdp : Matrix.det (1 + syrCenteredC 31 3 5) = ((916974 / 923521 : ℚ) : ℂ) := hsym.symm.trans hdm
  have ht5 : Matrix.trace (syrCenteredC 31 3 5 ^ 5) = 0 :=
    @universal_sfold_trace_vanishing 31 3 5 5 ⟨by norm_num⟩ (by omega) (by norm_num) (by norm_num) (by omega)
      (by rw [hsf]; norm_num)
  exact ⟨hsf, by simpa using htr.1, by simpa using htr.2.1, by simpa using htr.2.2.1, by simpa using htr.2.2.2, ht5, hdm, hdp, hsym⟩

/-- **Exact Rational Trace & Ruelle Zeta Table across `p ∈ {5, 7, 11, 13, 17, 19, 23, 31}` (`[HN1] + [HO1]`)**:
Certifies `Tr(C_p^{1..4})`, `Tr(C_{31}^5) = 0`, `det(1 - C_p)`, `det(1 + C_p)`, and the even-`s`-fold
zeta symmetry `det(1 - C_p) = det(1 + C_p)` for `p ∈ {7, 17, 31}`. -/
theorem zeta_and_trace_table_5_to_31 :
    (sFoldIndex 5 3 = 1 ∧
      Matrix.trace (syrCenteredC 5 3 4 ^ 1) = ((-2 / 15 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 5 3 4 ^ 2) = ((244 / 225 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 5 3 4 ^ 3) = ((-728 / 3375 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 5 3 4 ^ 4) = ((17236 / 50625 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 5 3 4) = ((2 / 3 : ℚ) : ℂ) ∧
      Matrix.det (1 + syrCenteredC 5 3 4) = ((2 / 5 : ℚ) : ℂ)) ∧
    (sFoldIndex 7 3 = 2 ∧
      Matrix.trace (syrCenteredC 7 3 3 ^ 1) = 0 ∧
      Matrix.trace (syrCenteredC 7 3 3 ^ 2) = ((16 / 49 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 7 3 3 ^ 3) = 0 ∧
      Matrix.trace (syrCenteredC 7 3 3 ^ 4) = ((-264 / 2401 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 7 3 3) = ((6 / 7 : ℚ) : ℂ) ∧
      Matrix.det (1 + syrCenteredC 7 3 3) = ((6 / 7 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 7 3 3) = Matrix.det (1 + syrCenteredC 7 3 3)) ∧
    (sFoldIndex 11 3 = 1 ∧
      Matrix.trace (syrCenteredC 11 3 10 ^ 1) = ((-4 / 1023 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 11 3 10 ^ 2) = ((98224 / 1046529 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 11 3 10 ^ 3) = ((-201522880 / 1070599167 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 11 3 10 ^ 4) = ((5897194240 / 1095222947841 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 11 3 10) = ((32 / 31 : ℚ) : ℂ) ∧
      Matrix.det (1 + syrCenteredC 11 3 10) = ((28 / 31 : ℚ) : ℂ)) ∧
    (sFoldIndex 13 3 = 1 ∧
      Matrix.trace (syrCenteredC 13 3 12 ^ 1) = ((-256 / 4095 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 13 3 12 ^ 2) = ((-458624 / 16769025 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 13 3 12 ^ 3) = ((385728524 / 68669157375 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 13 3 12 ^ 4) = ((210955929650176 / 281200199450625 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 13 3 12) = ((32 / 35 : ℚ) : ℂ) ∧
      Matrix.det (1 + syrCenteredC 13 3 12) = ((16 / 21 : ℚ) : ℂ)) ∧
    (sFoldIndex 17 3 = 2 ∧
      Matrix.trace (syrCenteredC 17 3 8 ^ 1) = 0 ∧
      Matrix.trace (syrCenteredC 17 3 8 ^ 2) = ((-3076 / 65025 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 17 3 8 ^ 3) = 0 ∧
      Matrix.trace (syrCenteredC 17 3 8 ^ 4) = ((1599664088 / 4228250625 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 17 3 8) = ((398 / 425 : ℚ) : ℂ) ∧
      Matrix.det (1 + syrCenteredC 17 3 8) = ((398 / 425 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 17 3 8) = Matrix.det (1 + syrCenteredC 17 3 8)) ∧
    (sFoldIndex 19 3 = 1 ∧
      Matrix.trace (syrCenteredC 19 3 18 ^ 1) = ((-32 / 262143 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 19 3 18 ^ 2) = ((3221214208 / 68718952449 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 19 3 18 ^ 3) = ((40531932791013376 / 18014192351838207 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 19 3 18 ^ 4) = ((1441155179231576176 / 4722294425687923097601 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 19 3 18) = ((222 / 511 : ℚ) : ℂ) ∧
      Matrix.det (1 + syrCenteredC 19 3 18) = ((1018 / 511 : ℚ) : ℂ)) ∧
    (sFoldIndex 23 3 = 1 ∧
      Matrix.trace (syrCenteredC 23 3 11 ^ 1) = ((-8 / 2047 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 23 3 11 ^ 2) = ((-524736 / 4190209 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 23 3 11 ^ 3) = ((75469312 / 8577357823 : ℚ) : ℂ) ∧
      Matrix.trace (syrCenteredC 23 3 11 ^ 4) = ((-1442135846920 / 17557851463681 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 23 3 11) = ((203152 / 182183 : ℚ) : ℂ) ∧
      Matrix.det (1 + syrCenteredC 23 3 11) = ((4421952 / 4190209 : ℚ) : ℂ)) ∧
    (sFoldIndex 31 3 = 6 ∧
      Matrix.trace (syrCenteredC 31 3 5 ^ 1) = 0 ∧
      Matrix.trace (syrCenteredC 31 3 5 ^ 2) = 0 ∧
      Matrix.trace (syrCenteredC 31 3 5 ^ 3) = 0 ∧
      Matrix.trace (syrCenteredC 31 3 5 ^ 4) = 0 ∧
      Matrix.trace (syrCenteredC 31 3 5 ^ 5) = 0 ∧
      Matrix.det (1 - syrCenteredC 31 3 5) = ((916974 / 923521 : ℚ) : ℂ) ∧
      Matrix.det (1 + syrCenteredC 31 3 5) = ((916974 / 923521 : ℚ) : ℂ) ∧
      Matrix.det (1 - syrCenteredC 31 3 5) = Matrix.det (1 + syrCenteredC 31 3 5)) :=
  ⟨zeta_and_trace_p5, zeta_and_trace_p7, zeta_and_trace_p11, zeta_and_trace_p13, zeta_and_trace_p17, zeta_and_trace_p19, zeta_and_trace_p23, zeta_and_trace_p31⟩

end SFoldSymmetryAndZetaTable

/-!
## §3. Universal `q`-Base `k = 2` Frobenius Defect Law `F_{2,q}(L)`
-/

section UniversalQBaseFrobeniusDefectLaw

/-- Universal `q`-base `k = 2` cyclic-block Frobenius variance defect `F_{2,q}(L)` (`q ≥ 2`, `L ≥ 2`):
`F_{2,q}(L) := 2 * (q^(2L) + (q^2 - 1)(L - 1)q^L - q^2) / ((q^2 - 1)(q^L - 1)^2)`. -/
def f2DefectQ (q L : ℕ) : ℚ :=
  2 * ((q : ℚ) ^ (2 * L) + ((q : ℚ) ^ 2 - 1) * ((L : ℚ) - 1) * (q : ℚ) ^ L - (q : ℚ) ^ 2) /
    (((q : ℚ) ^ 2 - 1) * ((q : ℚ) ^ L - 1) ^ 2)

/-- Exact specialization to the binary base `q = 2` (`[HK1]`). -/
theorem f2DefectQ_at_two (L : ℕ) :
    f2DefectQ 2 L = UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.f2DefectQ L := by
  unfold f2DefectQ UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.f2DefectQ
  push_cast
  have h4 : (2 : ℚ) ^ (2 * L) = (4 : ℚ) ^ L := by
    rw [pow_mul]
    norm_num
  rw [h4]
  ring

/-- Exact algebraic excess identity above the `L → ∞` asymptotic limit `2 / (q^2 - 1)`:
`F_{2,q}(L) - 2/(q^2 - 1) = 2 * (q^L * ((q^2 - 1)(L - 1) + 2) - (q^2 + 1)) / ((q^2 - 1)(q^L - 1)^2)`. -/
theorem f2DefectQ_sub_asymp {q L : ℕ} (hq : 1 < q) (hL : 2 ≤ L) :
    f2DefectQ q L - 2 / ((q : ℚ) ^ 2 - 1) =
      2 * ((q : ℚ) ^ L * (((q : ℚ) ^ 2 - 1) * ((L : ℚ) - 1) + 2) - ((q : ℚ) ^ 2 + 1)) /
        (((q : ℚ) ^ 2 - 1) * ((q : ℚ) ^ L - 1) ^ 2) := by
  unfold f2DefectQ
  have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hq2_ne : (q : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hqL_ge : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ L := pow_le_pow_right₀ (by linarith) hL
  have hqL_ne : (q : ℚ) ^ L - 1 ≠ 0 := by nlinarith
  have h2L : (q : ℚ) ^ (2 * L) = ((q : ℚ) ^ L) ^ 2 := by rw [mul_comm, pow_mul]
  rw [h2L]
  field_simp [hq2_ne, hqL_ne]
  ring

/-- Universal strict lower bound `2 / (q^2 - 1) < F_{2,q}(L)` for ALL bases `q ≥ 2` and `L ≥ 2` (`[HK1]`). -/
theorem qbase_f2Defect_strict_gt {q L : ℕ} (hq : 1 < q) (hL : 2 ≤ L) :
    2 / ((q : ℚ) ^ 2 - 1) < f2DefectQ q L := by
  have hsub := f2DefectQ_sub_asymp hq hL
  have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hL2 : (2 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  have hq2_pos : 0 < (q : ℚ) ^ 2 - 1 := by nlinarith
  have hqL_ge : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ L := pow_le_pow_right₀ (by linarith) hL
  have hqL_pos : 0 < (q : ℚ) ^ L - 1 := by nlinarith
  have hden_pos : 0 < ((q : ℚ) ^ 2 - 1) * ((q : ℚ) ^ L - 1) ^ 2 := by positivity
  have hfac_ge : (q : ℚ) ^ 2 + 1 ≤ ((q : ℚ) ^ 2 - 1) * ((L : ℚ) - 1) + 2 := by nlinarith
  have hnum_pos : 0 < 2 * ((q : ℚ) ^ L * (((q : ℚ) ^ 2 - 1) * ((L : ℚ) - 1) + 2) - ((q : ℚ) ^ 2 + 1)) := by
    have hmul : ((q : ℚ) ^ 2) * ((q : ℚ) ^ 2 + 1) ≤ (q : ℚ) ^ L * (((q : ℚ) ^ 2 - 1) * ((L : ℚ) - 1) + 2) :=
      mul_le_mul hqL_ge hfac_ge (by positivity) (by positivity)
    nlinarith
  have hpos : 0 < f2DefectQ q L - 2 / ((q : ℚ) ^ 2 - 1) := by
    rw [hsub]
    exact div_pos hnum_pos hden_pos
  linarith

/-- **Universal `q`-Base `k = 2` Frobenius Defect Law & Specializations `q ∈ {2, 3, 4, 5}` (`[HK1]`)**:
Combines `f2DefectQ_at_two`, the exact excess formula `f2DefectQ_sub_asymp`, `qbase_f2Defect_strict_gt`,
and certified specializations for `q = 2, 3, 4, 5` (`L = 2, 3` and universal lower bounds). -/
theorem qbase_f2Defect_universal_and_specializations :
    (∀ L : ℕ, f2DefectQ 2 L = UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.f2DefectQ L) ∧
    (∀ (q L : ℕ), 1 < q → 2 ≤ L →
      f2DefectQ q L - 2 / ((q : ℚ) ^ 2 - 1) =
        2 * ((q : ℚ) ^ L * (((q : ℚ) ^ 2 - 1) * ((L : ℚ) - 1) + 2) - ((q : ℚ) ^ 2 + 1)) /
          (((q : ℚ) ^ 2 - 1) * ((q : ℚ) ^ L - 1) ^ 2)) ∧
    (∀ (q L : ℕ), 1 < q → 2 ≤ L → 2 / ((q : ℚ) ^ 2 - 1) < f2DefectQ q L) ∧
    (f2DefectQ 2 2 = 16/9 ∧ f2DefectQ 2 3 = 72/49 ∧ ∀ L : ℕ, 2 ≤ L → 2 / 3 < f2DefectQ 2 L) ∧
    (f2DefectQ 3 2 = 9/16 ∧ f2DefectQ 3 3 = 72/169 ∧ ∀ L : ℕ, 2 ≤ L → 1 / 4 < f2DefectQ 3 L) ∧
    (f2DefectQ 4 2 = 64/225 ∧ f2DefectQ 4 3 = 800/3969 ∧ ∀ L : ℕ, 2 ≤ L → 2 / 15 < f2DefectQ 4 L) ∧
    (f2DefectQ 5 2 = 25/144 ∧ f2DefectQ 5 3 = 225/1922 ∧ ∀ L : ℕ, 2 ≤ L → 1 / 12 < f2DefectQ 5 L) := by
  refine ⟨f2DefectQ_at_two, fun _ _ hq hL => f2DefectQ_sub_asymp hq hL,
    fun _ _ hq hL => qbase_f2Defect_strict_gt hq hL, ?_, ?_, ?_, ?_⟩
  · exact ⟨by norm_num [f2DefectQ], by norm_num [f2DefectQ], fun L hL => by
      have hgt := qbase_f2Defect_strict_gt (q := 2) (L := L) (by omega) hL
      norm_num at hgt; exact hgt⟩
  · exact ⟨by norm_num [f2DefectQ], by norm_num [f2DefectQ], fun L hL => by
      have hgt := qbase_f2Defect_strict_gt (q := 3) (L := L) (by omega) hL
      norm_num at hgt; exact hgt⟩
  · exact ⟨by norm_num [f2DefectQ], by norm_num [f2DefectQ], fun L hL => by
      have hgt := qbase_f2Defect_strict_gt (q := 4) (L := L) (by omega) hL
      norm_num at hgt; exact hgt⟩
  · exact ⟨by norm_num [f2DefectQ], by norm_num [f2DefectQ], fun L hL => by
      have hgt := qbase_f2Defect_strict_gt (q := 5) (L := L) (by omega) hL
      norm_num at hgt; exact hgt⟩

end UniversalQBaseFrobeniusDefectLaw

/-!
## §4. Complete `25`-Point `{4..100}` `4ℤ` Century Witness Ladder
-/

section CenturyWitnessLadder

open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder

private def fastPowAux6 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | d + 1, e, cur, acc =>
      let acc' := if e % 2 == 1 then acc * cur else acc
      fastPowAux6 d (e / 2) (cur * cur) acc'

private def fastPow6 (b e : ℕ) : ℕ := fastPowAux6 11 e b 1

private theorem fastPow6_eq (b e : ℕ) (he : e < 2048) : fastPow6 b e = b ^ e := by
  have haux : ∀ d e cur acc : ℕ, e < 2 ^ d → fastPowAux6 d e cur acc = acc * cur ^ e := by
    intro d
    induction d with
    | zero =>
        intro e cur acc he0
        have heq : e = 0 := by omega
        subst heq; simp [fastPowAux6]
    | succ d ih =>
        intro e cur acc hed
        unfold fastPowAux6
        have hed2 : e / 2 < 2 ^ d := by rw [pow_succ'] at hed; omega
        rw [ih (e / 2) (cur * cur) (if e % 2 == 1 then acc * cur else acc) hed2]
        by_cases hodd : e % 2 = 1
        · have hbeq : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
          simp only [hbeq, ↓reduceIte]
          have he_split : e = 2 * (e / 2) + 1 := by omega
          conv_rhs => rw [he_split, pow_add, pow_one, mul_comm 2 (e / 2), pow_mul]
          ring
        · have hbeq : (e % 2 == 1) = false := beq_false_of_ne hodd
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          have he_split : e = 2 * (e / 2) := by omega
          conv_rhs => rw [he_split, mul_comm 2 (e / 2), pow_mul]
          ring
  exact (haux 11 e b 1 he).trans (one_mul _)

private theorem lt_pow2_of_fastPow6_chk {a K : ℕ} (hK : K < 2048)
    (hchk : Nat.ble (a + 1) (fastPow6 2 K) = true) : a < 2 ^ K := by
  rw [← fastPow6_eq 2 K hK]
  exact Nat.succ_le_iff.mp (Nat.ble_eq.mp hchk)

private def chunksLen6 : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (k, _, _) :: rest => k + chunksLen6 rest

private def chunksLast6 (cur o : ℕ) : List (ℕ × ℕ × ℕ) → ℕ × ℕ
  | [] => (cur, o)
  | (_, mid, oNext) :: rest => chunksLast6 mid oNext rest

private def trajCheckLoop6 (r0 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool × Bool × ℕ × ℕ
  | 0, _, _, cur, o, okS, okN => (okS, okN, cur, o)
  | k + 1, p2, p3, cur, o, okS, okN =>
      let isOdd := cur % 2 == 1
      let cur' := if isOdd then (3 * cur + 1) / 2 else cur / 2
      let o' := if isOdd then o + 1 else o
      let p2' := 2 * p2
      let p3' := if isOdd then 3 * p3 else p3
      trajCheckLoop6 r0 k p2' p3' cur' o' (okS && Nat.ble p2' p3') (okN && Nat.ble r0 cur')

private def trajCheckChunks6 (r0 t cur o : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k, mid, oNext) :: rest =>
      let res := trajCheckLoop6 r0 k (fastPow6 2 t) (fastPow6 3 o) cur o true true
      res.1 && res.2.1 && (res.2.2.1 == mid) && (res.2.2.2 == oNext) &&
        trajCheckChunks6 r0 (t + k) mid oNext rest

private theorem trajCheckLoop6_sound (r0 : ℕ) :
    ∀ (k t cur o : ℕ) (okS okN : Bool),
      cur = compIter t r0 →
      o = compOddCount t r0 →
      let res := trajCheckLoop6 r0 k (2 ^ t) (3 ^ o) cur o okS okN
      res.2.2.1 = compIter (t + k) r0 ∧
        res.2.2.2 = compOddCount (t + k) r0 ∧
        (res.1 = true → ∀ j, 1 ≤ j → j ≤ k → 2 ^ (t + j) ≤ 3 ^ compOddCount (t + j) r0) ∧
        (res.2.1 = true → r0 ≤ cur → ∀ j ≤ k, r0 ≤ compIter (t + j) r0) := by
  intro k
  induction k with
  | zero =>
      intro t cur o okS okN hcur ho
      refine ⟨hcur, ho, ?_, ?_⟩
      · intro _ j hj1 hj0; omega
      · intro _ hr j hj0
        have hj : j = 0 := by omega
        subst hj; simpa [← hcur] using hr
  | succ k ih =>
      intro t cur o okS okN hcur ho
      unfold trajCheckLoop6
      have hcomp : (if cur % 2 == 1 then (3 * cur + 1) / 2 else cur / 2) = compIter (t + 1) r0 := by
        rw [compIter_succ', ← hcur]
        by_cases hodd : cur % 2 = 1
        · simp [hodd, compStep_odd hodd]
        · have hev : cur % 2 = 0 := by omega
          simp [hev, compStep_even hev]
      have ho' : (if cur % 2 == 1 then o + 1 else o) = compOddCount (t + 1) r0 := by
        rw [compOddCount_succ_forward, ho, ← hcur]
        by_cases hodd : cur % 2 = 1
        · simp [hodd]
        · have hev : cur % 2 = 0 := by omega
          simp [hev]
      have hp2 : 2 * 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ']
      have hp3 : (if cur % 2 == 1 then 3 * 3 ^ o else 3 ^ o) = 3 ^ compOddCount (t + 1) r0 := by
        rw [← ho']
        by_cases hodd : cur % 2 = 1
        · simp [hodd, pow_succ']
        · have hev : cur % 2 = 0 := by omega
          simp [hev]
      dsimp only
      rw [hcomp, ho', hp2, hp3]
      have hsub := ih (t + 1) (compIter (t + 1) r0) (compOddCount (t + 1) r0)
        (okS && Nat.ble (2 ^ (t + 1)) (3 ^ compOddCount (t + 1) r0))
        (okN && Nat.ble r0 (compIter (t + 1) r0)) rfl rfl
      dsimp only at hsub
      have hfalse_S : ∀ k p2 p3 c o' okN',
          (trajCheckLoop6 r0 k p2 p3 c o' false okN').1 = false := by
        intro k'
        induction k' with
        | zero => intro _ _ _ _ _; rfl
        | succ k' ihk =>
            intro p2 p3 c o' okN'
            exact ihk _ _ _ _ _
      have hfalse_N : ∀ k p2 p3 c o' okS',
          (trajCheckLoop6 r0 k p2 p3 c o' okS' false).2.1 = false := by
        intro k'
        induction k' with
        | zero => intro _ _ _ _ _; rfl
        | succ k' ihk =>
            intro p2 p3 c o' okS'
            exact ihk _ _ _ _ _
      refine ⟨by rw [show t + (k + 1) = t + 1 + k by omega]; exact hsub.1,
              by rw [show t + (k + 1) = t + 1 + k by omega]; exact hsub.2.1, ?_, ?_⟩
      · intro hok j hj1 hjle
        have hstep_ok : Nat.ble (2 ^ (t + 1)) (3 ^ compOddCount (t + 1) r0) = true := by
          by_contra hnf
          have hbf : Nat.ble (2 ^ (t + 1)) (3 ^ compOddCount (t + 1) r0) = false :=
            Bool.eq_false_iff.mpr hnf
          rw [hbf, Bool.and_false] at hok
          rw [hfalse_S] at hok
          exact Bool.false_ne_true hok
        rcases eq_or_lt_of_le hj1 with rfl | hj2
        · exact Nat.ble_eq.mp hstep_ok
        · have hle' : j - 1 ≤ k := by omega
          have hj1' : 1 ≤ j - 1 := by omega
          have hrec := hsub.2.2.1 hok (j - 1) hj1' hle'
          simpa [show t + 1 + (j - 1) = t + j by omega] using hrec
      · intro hok hr0 j hjle
        have hstep_ok : Nat.ble r0 (compIter (t + 1) r0) = true := by
          by_contra hnf
          have hbf : Nat.ble r0 (compIter (t + 1) r0) = false :=
            Bool.eq_false_iff.mpr hnf
          rw [hbf, Bool.and_false] at hok
          rw [hfalse_N] at hok
          exact Bool.false_ne_true hok
        rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1
        · simpa [← hcur] using hr0
        · have hcur' : r0 ≤ compIter (t + 1) r0 := Nat.ble_eq.mp hstep_ok
          have hrec := hsub.2.2.2 hok hcur' (j - 1) (by omega)
          simpa [show t + 1 + (j - 1) = t + j by omega] using hrec

private theorem trajCheckChunks6_sound (r0 : ℕ) :
    ∀ (chunks : List (ℕ × ℕ × ℕ)) (t cur o : ℕ),
      t + chunksLen6 chunks < 2048 →
      cur = compIter t r0 →
      o = compOddCount t r0 →
      r0 ≤ cur →
      trajCheckChunks6 r0 t cur o chunks = true →
      (∀ j, 1 ≤ j → j ≤ chunksLen6 chunks → 2 ^ (t + j) ≤ 3 ^ compOddCount (t + j) r0) ∧
        (∀ j ≤ chunksLen6 chunks, r0 ≤ compIter (t + j) r0) ∧
        compIter (t + chunksLen6 chunks) r0 = (chunksLast6 cur o chunks).1 ∧
        compOddCount (t + chunksLen6 chunks) r0 = (chunksLast6 cur o chunks).2 := by
  intro chunks
  induction chunks with
  | nil =>
      intro t cur o _ hcur ho hr _
      dsimp only [chunksLen6, chunksLast6]
      refine ⟨fun j hj1 hj0 => by omega, fun j hj0 => ?_, hcur.symm, ho.symm⟩
      have : j = 0 := by omega
      subst this; simpa [← hcur] using hr
  | cons hd rest ih =>
      rcases hd with ⟨k, mid, oNext⟩
      intro t cur o ht_lt hcur ho hr hchk
      dsimp only [chunksLen6, chunksLast6, trajCheckChunks6] at ht_lt hchk ⊢
      have ho_lt : o < 2048 := by
        have := compOddCount_le t r0
        omega
      have ht_2048 : t < 2048 := by omega
      rw [fastPow6_eq 2 t ht_2048, fastPow6_eq 3 o ho_lt] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      have hs := trajCheckLoop6_sound r0 k t cur o true true hcur ho
      dsimp only at hs
      have hres1 : (trajCheckLoop6 r0 k (2 ^ t) (3 ^ o) cur o true true).1 = true := hchk.1.1.1.1
      have hres2 : (trajCheckLoop6 r0 k (2 ^ t) (3 ^ o) cur o true true).2.1 = true := hchk.1.1.1.2
      have hmid : compIter (t + k) r0 = mid := hs.1.symm.trans hchk.1.1.2
      have hoNext : compOddCount (t + k) r0 = oNext := hs.2.1.symm.trans hchk.1.2
      have hsurv_k := hs.2.2.1 hres1
      have hnd_k := hs.2.2.2 hres2 hr
      have hmid_ge : r0 ≤ mid := by
        rw [← hmid]
        exact hnd_k k (le_refl k)
      have hih := ih (t + k) mid oNext (by omega) hmid.symm hoNext.symm hmid_ge hchk.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj1 hjle
        by_cases hjk : j ≤ k
        · exact hsurv_k j hj1 hjk
        · have hj1' : 1 ≤ j - k := by omega
          have hle' : j - k ≤ chunksLen6 rest := by omega
          have hrec := hih.1 (j - k) hj1' hle'
          simpa [show t + k + (j - k) = t + j by omega] using hrec
      · intro j hjle
        by_cases hjk : j ≤ k
        · exact hnd_k j hjk
        · have hrec := hih.2.1 (j - k) (by omega)
          simpa [show t + k + (j - k) = t + j by omega] using hrec
      · simpa [Nat.add_assoc] using hih.2.2.1
      · simpa [Nat.add_assoc] using hih.2.2.2

private theorem witness_chunks6_of_checks {a b K target oEnd : ℕ}
    (ca cb : List (ℕ × ℕ × ℕ))
    (hKa : chunksLen6 ca = K) (hKb : chunksLen6 cb = K) (hK2048 : K < 2048)
    (hla : chunksLast6 a 0 ca = (target, oEnd))
    (hlb : chunksLast6 b 0 cb = (target, oEnd))
    (ha : trajCheckChunks6 a 0 a 0 ca = true)
    (hb : trajCheckChunks6 b 0 b 0 cb = true) :
    IsCoeffSurv K a ∧ IsCoeffSurv K b ∧
      (∀ t ≤ K, a ≤ compIter t a ∧ b ≤ compIter t b) ∧
      compOddCount K a = oEnd ∧ compOddCount K b = oEnd ∧
      compIter K a = target ∧ compIter K b = target ∧
      ∀ q : ℕ, compIter K (2 ^ K * q + a) = compIter K (2 ^ K * q + b) := by
  have hsa := trajCheckChunks6_sound a ca 0 a 0 (by omega) rfl (by simp [compOddCount]) (le_refl a) ha
  have hsb := trajCheckChunks6_sound b cb 0 b 0 (by omega) rfl (by simp [compOddCount]) (le_refl b) hb
  rw [zero_add, hKa, hla] at hsa
  rw [zero_add, hKb, hlb] at hsb
  have hoa : compOddCount K a = oEnd := hsa.2.2.2
  have hob : compOddCount K b = oEnd := hsb.2.2.2
  have henda : compIter K a = target := hsa.2.2.1
  have hendb : compIter K b = target := hsb.2.2.1
  refine ⟨fun t ht1 htK => ?_, fun t ht1 htK => ?_, fun t htK => ⟨?_, ?_⟩, hoa, hob, henda, hendb, fun q => ?_⟩
  · simpa using hsa.1 t ht1 htK
  · simpa using hsb.1 t ht1 htK
  · simpa using hsa.2.1 t htK
  · simpa using hsb.2.1 t htK
  · unfold compIter at henda hendb ⊢
    rw [add_comm (2 ^ K * q) a, add_comm (2 ^ K * q) b,
      compIter_add_pow_two, compIter_add_pow_two, henda, hendb, hoa, hob]

def w92R1 : ℕ := 10802066533210113585175818341976243992832784391850824920589832477698229277982876293616448017302074870697746452964687382169701513708217811274619701959540295642509897318798016579779981768234687
def w92End : ℕ := 21380678370263645351463376293413654022228686549423828918767691258684972127742418375747116499774500817065683595677474404474501786289838530751153622230806279781115307018002443434137303564327705
private def w92AChunks : List (ℕ × ℕ × ℕ) := [(100, 29259546024850152180366022073256283292361144417638917225014986159010693043613819734714806869859006524784761289758227750533421207677781479587557607183701254309083299881290999716571439895562909, 64), (100, 26418433637929273276867519685637571514968577429030262986787579145172871401645059138610043784284326644082999246337359944623636275387329576727189432198678648355662087886668822913606273946826966, 127), (100, 23853194280216016636409306167030141090430041099351408551418005898109117880791255810325582832825445696277890717852875166577353538155304961191795918882468819603555341329347400986617197545606902, 190), (100, 21537040581877867058211270588332760692210134684026739230939866966817620712781656351212533004745536199166081312887617936867272727234411168148812863037243425757025193720075300051811074082038433, 253), (100, 19445786236276507665350481765997098939711435647301633362922846703191202567460795736912479596723423954446134738930562946202296892072616167420306461001910661445771987862867906907228782443260577, 316), (100, 17557593435801105746329094949195348738613920351157846624618660991399227278143223752438582915952703778700958980862520217730560171029903160469197231514028740081218896494908304445273834943642425, 379), (33, 21380678370263645351463376293413654022228686549423828918767691258684972127742418375747116499774500817065683595677474404474501786289838530751153622230806279781115307018002443434137303564327705, 400)]
private def w92BChunks : List (ℕ × ℕ × ℕ) := [(100, 63990627156347282818460490274211491560393822841376311971107774729756385686383423759821282624381647269704272940701244090416592181191308095857988486910754643173965176840383416380141739051596553159, 71), (100, 19259038122050440218836421850829789634412092945763061717368145196831023251799248112046721918743274123536506450579935399630630844757363261434121096072836734651277662069381571904018973707236973359, 133), (100, 156500807672497285151481457761884755694311499652844591505853536697493922415871429371546148966167749213279240999832713967914016563836955850379373023787877925418926594461848297873195433096727602806, 198), (100, 15700502584188965085436016258894582544621188184655492899355163018810045499617827480033936560459495889192073277095073475976241818153885741580484577154150457376871366221934893737770273005806068137, 259), (100, 382751410488630500377093532600120898430340187845838049482410391658912440135330842489648335902307153695363270066370270470099809726665304023333892071900607549237130037104829011654984124830698643887, 325), (100, 38398456844097018267221730653890227691348643807982210568041011588190110057299230346583180837188563164018997291146331716176735094042398211946134345321180854557625726634364461821813877021746001042, 386), (33, 21380678370263645351463376293413654022228686549423828918767691258684972127742418375747116499774500817065683595677474404474501786289838530751153622230806279781115307018002443434137303564327705, 400)]
private theorem w92_lt_chk : Nat.ble (w92R1 + 92 + 1) (fastPow6 2 633) = true := rfl
private theorem w92_a_chk : trajCheckChunks6 w92R1 0 w92R1 0 w92AChunks = true := rfl
private theorem w92_b_chk : trajCheckChunks6 (w92R1 + 92) 0 (w92R1 + 92) 0 w92BChunks = true := rfl
def w96R1 : ℕ := 1175891806117070397913566867121507728774438271438252397344061598487448407948682035698146353417192802764304347644975247432869911049330038791418606195231341635309631906842180530483856752858614010380191
def w96End : ℕ := 13436454764684852431339791663193220601700499050763166306762683184861574243197991132421954693237506326065890944485858693936094457012326913387458214682290742438060762447964128006735906055983358911336141
private def w96AChunks : List (ℕ × ℕ × ℕ) := [(100, 3185136873166614525142014069202249579765048053984244328890913329200250728767196017720116438750534369586183131502607420714352798955252180710246701537731814265535961296163942930494760649009269799886834, 64), (100, 2875858943266181302553103610409670739284399360655352821358207629915487575987125631214218827228068839508572020318046715276110743039185177298776671393685049222264175771160123894013611882623947991564502, 127), (100, 2596612011006487045460297221523157235590137958247996867783845448031038338487525065423325117426964122480714781774262938394387154547384493324104704154563014334888379272181875186773864101343478671167222, 190), (100, 2344480055772713205099958847128082377211404092652486909198873682168784401873059850474734721878453927391016763491020008708253051758235096221563502309817430064164410801035949886050826142374174432649889, 253), (100, 2116830203594976918952020689841423968086999271731766567236704276343529042226913974221283543676148087064702080664673912873774285087587909893076958499328117939095883754574616213174729984102759082329875, 316), (100, 1911285233507809088595977038716410740871912922488779252402399232049987872196989931975841112068062258802925267847580825758580429409370354159834541483957849169490162662451693231066020604448271104441145, 379), (59, 13436454764684852431339791663193220601700499050763166306762683184861574243197991132421954693237506326065890944485858693936094457012326913387458214682290742438060762447964128006735906055983358911336141, 418)]
private def w96BChunks : List (ℕ × ℕ × ℕ) := [(100, 773988260179487329609509418816146647882906677118171371920491938995660927090428632305988294616379851809442500955133603233587730146126279912589948473668830866525238594967838132110226837709252561372555222, 69), (100, 509449784222774219203374645273241942452013493542013786245142407016638877623391344192705222586970710712425007683281021471017189797162536602946391007377125414576431945333702467452829304171184514861706261338, 138), (100, 1892930156023729056140556674490381624745210571562789716614423331614626948757405772693604010604256845288441075913437682089508235665043295633272329328676437450133628489420587011158146929879395951280990063, 196), (100, 46146400937774314015982489988022045430652066755678899833761430686128183382067437036894203530733608652837382955793746831404544817757341398929034415964136475952948097796790601607138410960350875357849252843, 262), (100, 514389739473579391305341027631466024245140823030819275838519139151477557261140095735771901113303985156722605601515760828327151276283862104017700915336732659200299752361631739801459386136970457006169689, 321), (100, 112859481753402618872503848159165337837745586160039926075109272253319733865360058493241441826507008320053934141131800180218415776193910042784069840086227035609224615055110033601217450672065960446145929447, 389), (59, 13436454764684852431339791663193220601700499050763166306762683184861574243197991132421954693237506326065890944485858693936094457012326913387458214682290742438060762447964128006735906055983358911336141, 418)]
private theorem w96_lt_chk : Nat.ble (w96R1 + 96 + 1) (fastPow6 2 659) = true := rfl
private theorem w96_a_chk : trajCheckChunks6 w96R1 0 w96R1 0 w96AChunks = true := rfl
private theorem w96_b_chk : trajCheckChunks6 (w96R1 + 96) 0 (w96R1 + 96) 0 w96BChunks = true := rfl
def w100R1 : ℕ := 2093140585239256215146988907130690591754268423860133024544973628760035885839923199915193656633021977743232518196761276807968601319089057745439859943965469086588674224598390469581637614828915859934563150394613147
def w100End : ℕ := 6143643624635976047522314104298871311639719966653067273822383736899973050838426149198140547620547519435132579473632256314023259704475831460697278454193359428331522699204058312576303400262497923776954349596138147
private def w100AChunks : List (ℕ × ℕ × ℕ) := [(100, 5669687656708911136512895175578615547624535318303660842931551104324438543452976423533793230498753133069729445452085800787667232927388922596453852038962459982011103932026480267763725813714028936673243885093169138, 64), (100, 5119158956852550507816892598384505681102358671764314443119090906204498998167813698290160952617154875260186708996970859152186683595316510150940512306232951635029072296583863291377915675167393820312197208544264406, 127), (100, 4622086790709629926028155414411477292165112730664471924815083118115949403881334036022108443510739794154632771905711740219271297925635408537220551629758537806022096636266243696194724177632220153389380702096543478, 190), (100, 4173280509731941579591789503868172883196434977875782388882350154133068339046435978013012727144015242531399327937417968951951524055918912927950524938079411737955897927901326646174491147936168074004190223013470881, 253), (100, 3768053479202317320721153965007990491630953813140878937863250785169083432146884686457649370729064582691169324892046194109488661839346685401316604142639785208837812425061322674146856085764183810362979266600266401, 316), (100, 3402174138311318506342372603082849818200316698432359463835165286703535405237860071952818535319832892196841493531437857570822815037412612594508996470076130877959844054736644204898746097822033069781183426438069049, 379), (99, 6143643624635976047522314104298871311639719966653067273822383736899973050838426149198140547620547519435132579473632256314023259704475831460697278454193359428331522699204058312576303400262497923776954349596138147, 442)]
private def w100BChunks : List (ℕ × ℕ × ℕ) := [(100, 51027188910380200228616056580207539928620817864732947586383959938919946891076787811804139074488778197627565009068772207089005096346500303368084668350662139838099935388238322409873532323426260430059194965838524370, 66), (100, 1243955626515169773399504901407434880507873157238728409677939090207693256554778728684509111485968634688225370286263918773981364113661911966678544490414607247312064568069878779804833509065676698335863921676256294231, 132), (100, 1123167090142440072024841765701988981996122393551466677730065197702175705143164170753372351773109769979575763573087952873282925395929404274544594046031324686863369482612697218175317975164629497273619510609460096539, 195), (100, 1014107163864861803840804849439966010616733699623815120498411087454335606388283942657162092695995703935130036688792566455324220345588295841491977559953297052323283196480022375020401348948488841983018224192273445327, 258), (100, 2746910986338489326805721240490825068398965329779700745702309822388261822035078936427626391261488080781862437846301675505817234480883733657559804419984403417242765257869704229453058086522089997754611885351594244722, 322), (100, 275576105203216799013732180849710835274225652573021116570648388222986367824266665828178301360906464267944160976046466463236648018030421620155228714076166601114747368433668180596798433923584678652275857541483594863, 383), (99, 6143643624635976047522314104298871311639719966653067273822383736899973050838426149198140547620547519435132579473632256314023259704475831460697278454193359428331522699204058312576303400262497923776954349596138147, 442)]
private theorem w100_lt_chk : Nat.ble (w100R1 + 100 + 1) (fastPow6 2 699) = true := rfl
private theorem w100_a_chk : trajCheckChunks6 w100R1 0 w100R1 0 w100AChunks = true := rfl
private theorem w100_b_chk : trajCheckChunks6 (w100R1 + 100) 0 (w100R1 + 100) 0 w100BChunks = true := rfl
theorem witness_d92_s633 :
    0 < w92R1 ∧ w92R1 + 92 < 2 ^ 633 ∧
    IsCoeffSurv 633 w92R1 ∧ IsCoeffSurv 633 (w92R1 + 92) ∧
    (∀ t ≤ 633, w92R1 ≤ compIter t w92R1 ∧ w92R1 + 92 ≤ compIter t (w92R1 + 92)) ∧
    compOddCount 633 w92R1 = 400 ∧ compOddCount 633 (w92R1 + 92) = 400 ∧
    compIter 633 w92R1 = w92End ∧ compIter 633 (w92R1 + 92) = w92End ∧
    ∀ q : ℕ, compIter 633 (2 ^ 633 * q + w92R1) = compIter 633 (2 ^ 633 * q + (w92R1 + 92)) := by
  have h := witness_chunks6_of_checks (a := w92R1) (b := w92R1 + 92) (K := 633)
    (target := w92End) (oEnd := 400) w92AChunks w92BChunks rfl rfl (by omega) rfl rfl
    w92_a_chk w92_b_chk
  have hlt : w92R1 + 92 < 2 ^ 633 := lt_pow2_of_fastPow6_chk (by omega) w92_lt_chk
  exact ⟨by norm_num [w92R1], hlt, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩


theorem witness_d96_s659 :
    0 < w96R1 ∧ w96R1 + 96 < 2 ^ 659 ∧
    IsCoeffSurv 659 w96R1 ∧ IsCoeffSurv 659 (w96R1 + 96) ∧
    (∀ t ≤ 659, w96R1 ≤ compIter t w96R1 ∧ w96R1 + 96 ≤ compIter t (w96R1 + 96)) ∧
    compOddCount 659 w96R1 = 418 ∧ compOddCount 659 (w96R1 + 96) = 418 ∧
    compIter 659 w96R1 = w96End ∧ compIter 659 (w96R1 + 96) = w96End ∧
    ∀ q : ℕ, compIter 659 (2 ^ 659 * q + w96R1) = compIter 659 (2 ^ 659 * q + (w96R1 + 96)) := by
  have h := witness_chunks6_of_checks (a := w96R1) (b := w96R1 + 96) (K := 659)
    (target := w96End) (oEnd := 418) w96AChunks w96BChunks rfl rfl (by omega) rfl rfl
    w96_a_chk w96_b_chk
  have hlt : w96R1 + 96 < 2 ^ 659 := lt_pow2_of_fastPow6_chk (by omega) w96_lt_chk
  exact ⟨by norm_num [w96R1], hlt, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩


theorem witness_d100_s699 :
    0 < w100R1 ∧ w100R1 + 100 < 2 ^ 699 ∧
    IsCoeffSurv 699 w100R1 ∧ IsCoeffSurv 699 (w100R1 + 100) ∧
    (∀ t ≤ 699, w100R1 ≤ compIter t w100R1 ∧ w100R1 + 100 ≤ compIter t (w100R1 + 100)) ∧
    compOddCount 699 w100R1 = 442 ∧ compOddCount 699 (w100R1 + 100) = 442 ∧
    compIter 699 w100R1 = w100End ∧ compIter 699 (w100R1 + 100) = w100End ∧
    ∀ q : ℕ, compIter 699 (2 ^ 699 * q + w100R1) = compIter 699 (2 ^ 699 * q + (w100R1 + 100)) := by
  have h := witness_chunks6_of_checks (a := w100R1) (b := w100R1 + 100) (K := 699)
    (target := w100End) (oEnd := 442) w100AChunks w100BChunks rfl rfl (by omega) rfl rfl
    w100_a_chk w100_b_chk
  have hlt : w100R1 + 100 < 2 ^ 699 := lt_pow2_of_fastPow6_chk (by omega) w100_lt_chk
  exact ⟨by norm_num [w100R1], hlt, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- **Complete `25`-Point `4ℤ` Century Witness Ladder (`d = 4, 8, ..., 100`)**:
Certifies coefficient survival and exact trajectory confluence for every multiple `4k` across `k = 1..25`. -/
theorem four_z_witness_century_ladder :
    (IsCoeffSurv 43 9534459 ∧ IsCoeffSurv 43 9534463 ∧ compIter 43 9534459 = compIter 43 9534463) ∧
    (IsCoeffSurv 67 143295685806159055079 ∧ IsCoeffSurv 67 143295685806159055087 ∧
      compIter 67 143295685806159055079 = compIter 67 143295685806159055087) ∧
    (IsCoeffSurv 94 2395435434099759426724095835 ∧ IsCoeffSurv 94 2395435434099759426724095847 ∧
      compIter 94 2395435434099759426724095835 = compIter 94 2395435434099759426724095847) ∧
    (IsCoeffSurv 119 28902872408205883882443300800295215 ∧
      IsCoeffSurv 119 28902872408205883882443300800295231 ∧
      compIter 119 28902872408205883882443300800295215 =
        compIter 119 28902872408205883882443300800295231) ∧
    (IsCoeffSurv 151 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w20R1 ∧
      IsCoeffSurv 151 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w20R1 + 20) ∧
      compIter 151 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w20R1 =
        compIter 151 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w20R1 + 20)) ∧
    (IsCoeffSurv 171 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w24R1 ∧
      IsCoeffSurv 171 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w24R1 + 24) ∧
      compIter 171 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w24R1 =
        compIter 171 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w24R1 + 24)) ∧
    (IsCoeffSurv 206 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w28R1 ∧
      IsCoeffSurv 206 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w28R1 + 28) ∧
      compIter 206 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w28R1 =
        compIter 206 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w28R1 + 28)) ∧
    (IsCoeffSurv 228 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w32R1 ∧
      IsCoeffSurv 228 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w32R1 + 32) ∧
      compIter 228 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w32R1 =
        compIter 228 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w32R1 + 32)) ∧
    (IsCoeffSurv 249 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w36R1 ∧
      IsCoeffSurv 249 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w36R1 + 36) ∧
      compIter 249 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w36R1 =
        compIter 249 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w36R1 + 36)) ∧
    (IsCoeffSurv 279 UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w40R1 ∧
      IsCoeffSurv 279 (UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w40R1 + 40) ∧
      compIter 279 UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w40R1 =
        compIter 279 (UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w40R1 + 40)) ∧
    (IsCoeffSurv 308 UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w44R1 ∧
      IsCoeffSurv 308 (UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w44R1 + 44) ∧
      compIter 308 UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w44R1 =
        compIter 308 (UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w44R1 + 44)) ∧
    (IsCoeffSurv 330 UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w48R1 ∧
      IsCoeffSurv 330 (UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w48R1 + 48) ∧
      compIter 330 UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w48R1 =
        compIter 330 (UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w48R1 + 48)) ∧
    (IsCoeffSurv 363 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w52R1 ∧
      IsCoeffSurv 363 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w52R1 + 52) ∧
      compIter 363 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w52R1 =
        compIter 363 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w52R1 + 52)) ∧
    (IsCoeffSurv 387 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w56R1 ∧
      IsCoeffSurv 387 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w56R1 + 56) ∧
      compIter 387 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w56R1 =
        compIter 387 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w56R1 + 56)) ∧
    (IsCoeffSurv 421 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w60R1 ∧
      IsCoeffSurv 421 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w60R1 + 60) ∧
      compIter 421 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w60R1 =
        compIter 421 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w60R1 + 60)) ∧
    (IsCoeffSurv 443 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w64R1 ∧
      IsCoeffSurv 443 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w64R1 + 64) ∧
      compIter 443 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w64R1 =
        compIter 443 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w64R1 + 64)) ∧
    (IsCoeffSurv 468 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w68R1 ∧
      IsCoeffSurv 468 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w68R1 + 68) ∧
      compIter 468 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w68R1 =
        compIter 468 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w68R1 + 68)) ∧
    (IsCoeffSurv 497 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w72R1 ∧
      IsCoeffSurv 497 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w72R1 + 72) ∧
      compIter 497 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w72R1 =
        compIter 497 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w72R1 + 72)) ∧
    (IsCoeffSurv 523 w76R1 ∧ IsCoeffSurv 523 (w76R1 + 76) ∧ compIter 523 w76R1 = compIter 523 (w76R1 + 76)) ∧
    (IsCoeffSurv 550 w80R1 ∧ IsCoeffSurv 550 (w80R1 + 80) ∧ compIter 550 w80R1 = compIter 550 (w80R1 + 80)) ∧
    (IsCoeffSurv 574 w84R1 ∧ IsCoeffSurv 574 (w84R1 + 84) ∧ compIter 574 w84R1 = compIter 574 (w84R1 + 84)) ∧
    (IsCoeffSurv 600 w88R1 ∧ IsCoeffSurv 600 (w88R1 + 88) ∧ compIter 600 w88R1 = compIter 600 (w88R1 + 88)) ∧
    (IsCoeffSurv 633 w92R1 ∧ IsCoeffSurv 633 (w92R1 + 92) ∧ compIter 633 w92R1 = compIter 633 (w92R1 + 92)) ∧
    (IsCoeffSurv 659 w96R1 ∧ IsCoeffSurv 659 (w96R1 + 96) ∧ compIter 659 w96R1 = compIter 659 (w96R1 + 96)) ∧
    (IsCoeffSurv 699 w100R1 ∧ IsCoeffSurv 699 (w100R1 + 100) ∧ compIter 699 w100R1 = compIter 699 (w100R1 + 100)) := by
  have hd := four_z_witness_duovigesimal
  have h92 := witness_d92_s633
  have h96 := witness_d96_s659
  have h100 := witness_d100_s699
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    ⟨h92.2.2.1, h92.2.2.2.1, h92.2.2.2.2.2.2.2.1.trans h92.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨h96.2.2.1, h96.2.2.2.1, h96.2.2.2.2.2.2.2.1.trans h96.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨h100.2.2.1, h100.2.2.2.1, h100.2.2.2.2.2.2.2.1.trans h100.2.2.2.2.2.2.2.2.1.symm⟩⟩

end CenturyWitnessLadder

/-!
## §5. Master Capstone
-/

section MasterCapstone

open SyracusePrimeModulusSpectralGapAndSingularity
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open AnalyticSurvivorInjectivityAndFourZCrossingLadder

/-- **Master Capstone (`[HM1] + [HN1] + [HO1] + [HK1] + [HK3] + [HL3] + [HM3]`)**:
Unifies the five Wave 6 pillars:
1. Universal Collatz cycle-resonance trace law (`universal_cycle_resonance_trace_law`) plus level-`s`
   sign-flip & `p ∈ {7, 37, 211, 431}` exact/resonance specializations;
2. Universal `s`-fold rotational trace-vanishing (`s ∤ K → Tr(C_p^K) = 0`), parity vanishing,
   even-`s` zeta determinant symmetry `det(1 - C_p) = det(1 + C_p)`, and exact `ℚ` values across
   `p ∈ {5, 7, 11, 13, 17, 19, 23, 31}`;
3. Universal `q`-base `k = 2` Frobenius defect `F_{2,q}(L)` (`q = 2` recovery + `2 / (q^2 - 1) < F_{2,q}(L)`
   across all `q ≥ 2, L ≥ 2` and `q ∈ {2, 3, 4, 5}` specializations);
4. Certified `d ∈ {92, 96, 100}` trajectories (`o = 400, 418, 442`) and the full `25`-point
   `4ℤ` Century Witness Ladder (`d = 4, 8, ..., 100`). -/
theorem cycle_resonance_trace_ruelle_zeta_and_century_witness_master :
    (∀ {p a L K : ℕ} [Fact p.Prime], 0 < L → Nat.Coprime a p → Nat.Coprime 2 p → 1 ≤ K →
      Matrix.trace (syrCenteredC p a L ^ K) =
        (1 - (2 : ℂ)⁻¹ ^ L)⁻¹ ^ K *
          ∑ v : Fin K → Fin L,
            if (2 : ZMod p) ^ syrVecSum v = (a : ZMod p) ^ K then
              (if p ∣ syrCycleNum a v then (p : ℂ) - 1 else -1) * (2 : ℂ)⁻¹ ^ syrVecSum v
            else 0) ∧
    (levelN0Count 7 3 2 4 = 1 ∧ levelN0Count 37 3 3 6 = 1 ∧ levelN0Count 97 3 3 9 = 1 ∧
      levelN0Count 47 3 4 7 = 0 ∧ levelN0Count 431 3 4 9 = 0 ∧ levelN0Count 211 3 5 5 = 1) ∧
    (Matrix.trace (syrCenteredC 7 3 3 ^ 2) = ((16 / 49 : ℚ) : ℂ) ∧
      (0 < (Matrix.trace (syrCenteredC 37 3 36 ^ 3)).re ∧
        ‖Matrix.trace (syrCenteredC 37 3 36 ^ 3) - ((27 / 64 : ℚ) : ℂ)‖ < 1 / 1000) ∧
      ((6 : ℝ) < (Matrix.trace (syrCenteredC 211 3 210 ^ 5)).re ∧
        ‖Matrix.trace (syrCenteredC 211 3 210 ^ 5) - ((105 / 16 : ℚ) : ℂ)‖ < (2⁻¹ : ℝ) ^ 100) ∧
      ((Matrix.trace (syrCenteredC 431 3 43 ^ 4)).re < -1 / 10 ∧
        ‖Matrix.trace (syrCenteredC 431 3 43 ^ 4) - ((-7 / 64 : ℚ) : ℂ)‖ < 1 / 10000)) ∧
    (∀ {p a L K : ℕ} [Fact p.Prime], 0 < L → Nat.Coprime a p → Nat.Coprime 2 p → 1 ≤ K →
      ¬ sFoldIndex p a ∣ K → Matrix.trace (syrCenteredC p a L ^ K) = 0) ∧
    (∀ {p a L : ℕ} [Fact p.Prime], 0 < L → Nat.Coprime a p → Nat.Coprime 2 p →
      2 ∣ sFoldIndex p a →
      Matrix.det (1 - syrCenteredC p a L) = Matrix.det (1 + syrCenteredC p a L)) ∧
    ((Matrix.det (1 - syrCenteredC 5 3 4) = ((2 / 3 : ℚ) : ℂ) ∧
        Matrix.det (1 + syrCenteredC 5 3 4) = ((2 / 5 : ℚ) : ℂ)) ∧
      (Matrix.det (1 - syrCenteredC 7 3 3) = ((6 / 7 : ℚ) : ℂ) ∧
        Matrix.det (1 - syrCenteredC 7 3 3) = Matrix.det (1 + syrCenteredC 7 3 3)) ∧
      (Matrix.det (1 - syrCenteredC 11 3 10) = ((32 / 31 : ℚ) : ℂ) ∧
        Matrix.det (1 + syrCenteredC 11 3 10) = ((28 / 31 : ℚ) : ℂ)) ∧
      (Matrix.det (1 - syrCenteredC 13 3 12) = ((32 / 35 : ℚ) : ℂ) ∧
        Matrix.det (1 + syrCenteredC 13 3 12) = ((16 / 21 : ℚ) : ℂ)) ∧
      (Matrix.det (1 - syrCenteredC 17 3 8) = ((398 / 425 : ℚ) : ℂ) ∧
        Matrix.det (1 - syrCenteredC 17 3 8) = Matrix.det (1 + syrCenteredC 17 3 8)) ∧
      (Matrix.det (1 - syrCenteredC 19 3 18) = ((222 / 511 : ℚ) : ℂ) ∧
        Matrix.det (1 + syrCenteredC 19 3 18) = ((1018 / 511 : ℚ) : ℂ)) ∧
      (Matrix.det (1 - syrCenteredC 23 3 11) = ((203152 / 182183 : ℚ) : ℂ) ∧
        Matrix.det (1 + syrCenteredC 23 3 11) = ((4421952 / 4190209 : ℚ) : ℂ)) ∧
      (Matrix.trace (syrCenteredC 31 3 5 ^ 1) = 0 ∧ Matrix.trace (syrCenteredC 31 3 5 ^ 2) = 0 ∧
        Matrix.trace (syrCenteredC 31 3 5 ^ 3) = 0 ∧ Matrix.trace (syrCenteredC 31 3 5 ^ 4) = 0 ∧
        Matrix.trace (syrCenteredC 31 3 5 ^ 5) = 0 ∧
        Matrix.det (1 - syrCenteredC 31 3 5) = ((916974 / 923521 : ℚ) : ℂ) ∧
        Matrix.det (1 - syrCenteredC 31 3 5) = Matrix.det (1 + syrCenteredC 31 3 5))) ∧
    ((∀ L : ℕ, f2DefectQ 2 L = UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.f2DefectQ L) ∧
      (∀ (q L : ℕ), 1 < q → 2 ≤ L → 2 / ((q : ℚ) ^ 2 - 1) < f2DefectQ q L)) ∧
    ((w92R1 + 92 < 2 ^ 633 ∧ compOddCount 633 w92R1 = 400 ∧ compIter 633 w92R1 = w92End) ∧
      (w96R1 + 96 < 2 ^ 659 ∧ compOddCount 659 w96R1 = 418 ∧ compIter 659 w96R1 = w96End) ∧
      (w100R1 + 100 < 2 ^ 699 ∧ compOddCount 699 w100R1 = 442 ∧ compIter 699 w100R1 = w100End) ∧
      (IsCoeffSurv 699 w100R1 ∧ IsCoeffSurv 699 (w100R1 + 100) ∧
        compIter 699 w100R1 = compIter 699 (w100R1 + 100)) ∧
      (IsCoeffSurv 43 9534459 ∧ IsCoeffSurv 43 9534463 ∧ compIter 43 9534459 = compIter 43 9534463)) := by
  have hflip := level_s_sign_flip_and_resonances
  have hspec := trace_resonance_specializations
  have htab := zeta_and_trace_table_5_to_31
  have hfq := qbase_f2Defect_universal_and_specializations
  have h92 := witness_d92_s633
  have h96 := witness_d96_s659
  have h100 := witness_d100_s699
  have hlad := four_z_witness_century_ladder
  exact ⟨
    fun {p a L K} [Fact p.Prime] hL ha h2 hK => (universal_cycle_resonance_trace_law hL ha h2 hK).1,
    ⟨hflip.1.1, hflip.2.1.1, hflip.2.2.1.1, hflip.2.2.2.1.1, hflip.2.2.2.2.1.1, hflip.2.2.2.2.2.1⟩,
    hspec,
    fun {p a L K} [Fact p.Prime] hL ha h2 hK hnd => universal_sfold_trace_vanishing hL ha h2 hK hnd,
    fun {p a L} [Fact p.Prime] hL ha h2 hs => syrCenteredC_det_eq_of_even_sFold hL ha h2 hs,
    ⟨⟨htab.1.2.2.2.2.2.1, htab.1.2.2.2.2.2.2⟩,
      ⟨htab.2.1.2.2.2.2.2.1, htab.2.1.2.2.2.2.2.2.2⟩,
      ⟨htab.2.2.1.2.2.2.2.2.1, htab.2.2.1.2.2.2.2.2.2⟩,
      ⟨htab.2.2.2.1.2.2.2.2.2.1, htab.2.2.2.1.2.2.2.2.2.2⟩,
      ⟨htab.2.2.2.2.1.2.2.2.2.2.1, htab.2.2.2.2.1.2.2.2.2.2.2.2⟩,
      ⟨htab.2.2.2.2.2.1.2.2.2.2.2.1, htab.2.2.2.2.2.1.2.2.2.2.2.2⟩,
      ⟨htab.2.2.2.2.2.2.1.2.2.2.2.2.1, htab.2.2.2.2.2.2.1.2.2.2.2.2.2⟩,
      ⟨htab.2.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.2.2.2.2.1,
        htab.2.2.2.2.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.2.2.2.2.2.2.1,
        htab.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩,
    ⟨hfq.1, hfq.2.2.1⟩,
    ⟨⟨h92.2.1, h92.2.2.2.2.2.1, h92.2.2.2.2.2.2.2.1⟩,
      ⟨h96.2.1, h96.2.2.2.2.2.1, h96.2.2.2.2.2.2.2.1⟩,
      ⟨h100.2.1, h100.2.2.2.2.2.1, h100.2.2.2.2.2.2.2.1⟩,
      hlad.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hlad.1⟩⟩

end MasterCapstone

end CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder

end
