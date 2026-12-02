module

public import Collatz.Core
public import Collatz.Terras
public import Collatz.StoppingTimeEquality
public import Collatz.TerrasCramerBallotSurvivalLaw
public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute Block Absorption (`0.9660^{Km}`) and Fourier–Sieve `ZMod p` Contraction

This module bridges `2`-adic block renewal directly to **global absolute drop** `compIter (K*m) n < n`
and **unconditional exponential `χ²`, `TV`, and `D_KL` contraction** on `ZMod p` (`[FJ1] + [EY1]`):

1. **Part 1 — Exact `m`-Block i.i.d. MGF Factorization & Absolute `T^{K m}(n) < n` Density**:
   - `compOddCount_add`: `compOddCount (K + M) n = compOddCount K n + compOddCount M (compIter K n)`.
   - `mgf_half_pow_oddCount_eq`: via inductive `K`-block shift bijection `Fin (2^(K + M)) ≃ Fin (2^K) × Fin (2^M)`,
     `∑_{n : Fin (2^{K m})} √(3^{compOddCount (K * m) n}) = (∑_{r : Fin (2^K)} √(3^{compOddCount K r}))^m = (1 + √3)^{K m}`.
   - `terras_mgf_chernoff_card` & `compIter_lt_of_two_pow_lt_carry`:
     `|{n : Fin (2^{K m}) | 2^{K m} ≤ 3^{o}}| ≤ 2^{K m} * ((1 + √3)/(2√2))^{K m} ≤ 2^{K m} * (966/1000)^{K m}`,
     and combining `3^o / 2^t < 1 - η` with carry floor `2^t / η ≤ n` yields `compIter t n < n`.
   - `interval_absorption_rate_exp`: on every `[B, B + 2^{K m})` (`10000 * 2^{K m} ≤ B`, `1 ≤ K * m`),
     the fraction with `compIter (K * m) n < n ∧ stoppingTime n ≤ K * m` is `≥ 1 - (966 / 1000)^{K m} → 1`.

2. **Part 2 — Unconditional Exponential `χ²`, `TV`, & `D_KL` Mixing on `ZMod p` (`[FJ1] + [EY1]`)**:
   - `chiSqDist p μ := p * ∑ x, (μ x - 1/p)^2`, `tvDist p μ := (1/2) * ∑ x, |μ x - 1/p|`, and
     `klUnifDist p μ := ∑ x, if μ x = 0 then 0 else μ x * log(p * μ x)`.
   - `four_mul_tvDist_sq_le_chiSqDist` (`4 * (tvDist p μ)^2 ≤ chiSqDist p μ`) and
     `klUnifDist_nonneg_and_le_chiSqDist` (`0 ≤ klUnifDist p μ ≤ chiSqDist p μ`).
   - `matrix_vecMul_sq_le_trace_gram` & `chiSqDist_vecMul_pow_le_trace_gram`:
     for every doubly stochastic `P`, centered `C = P - J/p`, and probability vector `μ`,
     `chiSqDist p (μ ᵥ* P^k) ≤ Tr(gramMat (C^k)) * chiSqDist p μ`.
   - Exact certified Gram contractions:
     `p = 5`: `Tr(G_2(5)) = 892 / 2025 < 45 / 100`,
     `p = 7`: `Tr(G_2(7)) = 46 / 49 < 94 / 100`,
     `p = 11`: `Tr(G_4(11)) = 78083320586765726 / 937785744311804091 < 9 / 100`,
     yielding exponential decay for `syrAdjIter` (`(K_p^*)^t`).

3. **Part 3 — Joint `(2^L · 3^M · p)` Total Equilibration & Absorption Synthesis**.

4. **Part 4 — Master Capstone**: `absolute_block_absorption_and_fourier_sieve_contraction_master`.
-/

@[expose] public section

namespace Collatz

namespace AbsoluteBlockAbsorptionAndFourierSieveContraction

open scoped BigOperators
open TerrasCramerBallotSurvivalLaw
open FourierCosetRotationalSymmetryAndBinaryStepCancellation
open SyracusePrimeModulusSpectralGapAndSingularity

/-! ## Part 1: Exact `m`-Block i.i.d. MGF Factorization & Absolute `T^{Km}(n) < n` Density -/

private theorem sqrt_pow_nat {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Real.sqrt (a ^ n) = (Real.sqrt a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg ha n), ih, pow_succ]

/-- Exact additive block odd-count decomposition along `compStep` trajectories. -/
theorem compOddCount_add (K M n : ℕ) :
    compOddCount (K + M) n = compOddCount K n + compOddCount M (compIter K n) := by
  induction K generalizing n with
  | zero =>
      simp [compOddCount, compIter_zero]
  | succ K ih =>
      rw [Nat.succ_add]
      simp only [compOddCount, compIter_succ]
      rw [ih (compStep n), add_assoc]

private def blockShiftFn (K r M : ℕ) (q : Fin (2 ^ M)) : Fin (2 ^ M) :=
  ⟨compIter K (r + 2 ^ K * q.val) % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩

private def finZModEquivLoc (m : ℕ) [NeZero m] : Fin m ≃ ZMod m where
  toFun q := (q.val : ZMod m)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv q := Fin.ext (ZMod.val_natCast_of_lt q.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private theorem blockShiftFn_bijective (K r M : ℕ) : Function.Bijective (blockShiftFn K r M) := by
  have : NeZero (2 ^ M) := ⟨Nat.ne_of_gt (Nat.two_pow_pos M)⟩
  have hcop : Nat.Coprime (3 ^ compOddCount K r) (2 ^ M) := (by decide : Nat.Coprime 3 2).pow _ _
  have hu : IsUnit ((3 : ZMod (2 ^ M)) ^ compOddCount K r) := by
    simpa [Nat.cast_pow] using (ZMod.isUnit_iff_coprime (3 ^ compOddCount K r) (2 ^ M)).mpr hcop
  rcases hu with ⟨u, hu_eq⟩
  have hbij_z : Function.Bijective
      (fun q : ZMod (2 ^ M) => ((compIter K (r + 2 ^ K * q.val) : ℕ) : ZMod (2 ^ M))) := by
    have hfun :
        (fun q : ZMod (2 ^ M) => ((compIter K (r + 2 ^ K * q.val) : ℕ) : ZMod (2 ^ M))) =
          fun q => (compIter K r : ZMod (2 ^ M)) + (u : ZMod (2 ^ M)) * q := by
      funext q
      change ((compStep^[K] (r + 2 ^ K * q.val) : ℕ) : ZMod (2 ^ M)) = _
      rw [compIter_add_pow_two]
      push_cast
      rw [hu_eq, ZMod.natCast_zmod_val]
      rfl
    rw [hfun]
    exact (Equiv.addLeft (compIter K r : ZMod (2 ^ M))).bijective.comp u.mulLeft_bijective
  let e : Fin (2 ^ M) ≃ ZMod (2 ^ M) := finZModEquivLoc (2 ^ M)
  have hcomp :
      blockShiftFn K r M =
        fun q => e.symm (((compIter K (r + 2 ^ K * (e q).val) : ℕ) : ZMod (2 ^ M))) := by
    funext q
    apply Fin.ext
    have heq : (e q).val = q.val := ZMod.val_natCast_of_lt q.isLt
    change compIter K (r + 2 ^ K * q.val) % 2 ^ M =
      ((compIter K (r + 2 ^ K * (e q).val) : ℕ) : ZMod (2 ^ M)).val
    rw [heq, ZMod.val_natCast]
  rw [hcomp]
  exact e.symm.bijective.comp (hbij_z.comp e.bijective)

private noncomputable def blockShiftFnEquiv (K r M : ℕ) : Fin (2 ^ M) ≃ Fin (2 ^ M) :=
  Equiv.ofBijective (blockShiftFn K r M) (blockShiftFn_bijective K r M)

private def divModFnEquiv (K M : ℕ) : Fin (2 ^ (K + M)) ≃ Fin (2 ^ K) × Fin (2 ^ M) where
  toFun n :=
    (⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩,
      ⟨n.val / 2 ^ K, Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact n.isLt)⟩)
  invFun rq :=
    ⟨rq.1.val + 2 ^ K * rq.2.val, by
      have hr : rq.1.val < 2 ^ K := rq.1.isLt
      have hq : rq.2.val + 1 ≤ 2 ^ M := rq.2.isLt
      calc rq.1.val + 2 ^ K * rq.2.val
          < 2 ^ K + 2 ^ K * rq.2.val := by omega
        _ = 2 ^ K * (rq.2.val + 1) := by ring
        _ ≤ 2 ^ K * 2 ^ M := Nat.mul_le_mul_left (2 ^ K) hq
        _ = 2 ^ (K + M) := (pow_add 2 K M).symm⟩
  left_inv n := Fin.ext (Nat.mod_add_div n.val (2 ^ K))
  right_inv rq := by
    rcases rq with ⟨r, q⟩
    have h2K : 0 < 2 ^ K := Nat.two_pow_pos K
    ext
    · change (r.val + 2 ^ K * q.val) % 2 ^ K = r.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
    · change (r.val + 2 ^ K * q.val) / 2 ^ K = q.val
      rw [Nat.add_mul_div_left _ _ h2K, Nat.div_eq_of_lt r.isLt, zero_add]

private noncomputable def absBlockStateEquiv (K M : ℕ) :
    Fin (2 ^ (K + M)) ≃ Fin (2 ^ K) × Fin (2 ^ M) :=
  Equiv.ofBijective
    (fun n : Fin (2 ^ (K + M)) =>
      (⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩,
        ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩))
    (by
      have hcomp :
          (fun n : Fin (2 ^ (K + M)) =>
            (⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩,
              ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩)) =
            fun n =>
              let rq := divModFnEquiv K M n
              (rq.1, blockShiftFnEquiv K rq.1.val M rq.2) := by
        funext n
        apply Prod.ext
        · rfl
        · apply Fin.ext
          dsimp [divModFnEquiv, blockShiftFnEquiv, blockShiftFn]
          rw [Nat.mod_add_div]
      rw [hcomp]
      have hfiber : Function.Bijective
          (fun rq : Fin (2 ^ K) × Fin (2 ^ M) => (rq.1, blockShiftFnEquiv K rq.1.val M rq.2)) := by
        constructor
        · intro ⟨r₁, q₁⟩ ⟨r₂, q₂⟩ heq
          have hr : r₁ = r₂ := (Prod.ext_iff.mp heq).1
          subst hr
          have hq : blockShiftFnEquiv K r₁.val M q₁ = blockShiftFnEquiv K r₁.val M q₂ :=
            (Prod.ext_iff.mp heq).2
          exact Prod.ext rfl ((blockShiftFnEquiv K r₁.val M).injective hq)
        · intro ⟨r, y⟩
          exact ⟨(r, (blockShiftFnEquiv K r.val M).symm y),
            Prod.ext rfl ((blockShiftFnEquiv K r.val M).apply_symm_apply y)⟩
      exact hfiber.comp (divModFnEquiv K M).bijective)

/-- **Two-Block Exponential-Sum (MGF) Factorization (`mgf_block_add`)**:
Via `absBlockStateEquiv K M : Fin (2^(K + M)) ≃ Fin (2^K) × Fin (2^M)`, the square-root
`3^(compOddCount)` partition sum over `Fin (2^(K + M))` factors as the exact product of the
`K`-block and `M`-block partition sums. -/
theorem mgf_block_add (K M : ℕ) :
    (∑ n : Fin (2 ^ (K + M)), Real.sqrt ((3 : ℝ) ^ compOddCount (K + M) n.val)) =
      (∑ r : Fin (2 ^ K), Real.sqrt ((3 : ℝ) ^ compOddCount K r.val)) *
        (∑ y : Fin (2 ^ M), Real.sqrt ((3 : ℝ) ^ compOddCount M y.val)) := by
  have hterm : ∀ n : Fin (2 ^ (K + M)),
      Real.sqrt ((3 : ℝ) ^ compOddCount (K + M) n.val) =
        Real.sqrt ((3 : ℝ) ^ compOddCount K (n.val % 2 ^ K)) *
          Real.sqrt ((3 : ℝ) ^ compOddCount M (compIter K n.val % 2 ^ M)) := by
    intro n
    rw [compOddCount_add, pow_add, Real.sqrt_mul (by positivity)]
    rw [compOddCount_mod K n.val, compOddCount_mod M (compIter K n.val)]
  simp_rw [hterm]
  have hsum := Fintype.sum_equiv (absBlockStateEquiv K M)
    (fun n : Fin (2 ^ (K + M)) =>
      Real.sqrt ((3 : ℝ) ^ compOddCount K (n.val % 2 ^ K)) *
        Real.sqrt ((3 : ℝ) ^ compOddCount M (compIter K n.val % 2 ^ M)))
    (fun ry : Fin (2 ^ K) × Fin (2 ^ M) =>
      Real.sqrt ((3 : ℝ) ^ compOddCount K ry.1.val) *
        Real.sqrt ((3 : ℝ) ^ compOddCount M ry.2.val))
    (fun n => rfl)
  rw [hsum, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Closed-form MGF evaluation on `Fin (2^t)`:
`∑_{r : Fin (2^t)} √(3^{compOddCount t r}) = (1 + √3)^t`. -/
theorem mgf_half_pow_single (t : ℕ) :
    (∑ r : Fin (2 ^ t), Real.sqrt ((3 : ℝ) ^ compOddCount t r.val)) = (1 + Real.sqrt 3) ^ t := by
  have hsq : ∀ r : Fin (2 ^ t),
      Real.sqrt ((3 : ℝ) ^ compOddCount t r.val) = (Real.sqrt 3) ^ compOddCount t r.val :=
    fun r => sqrt_pow_nat (by norm_num) _
  simp_rw [hsq]
  let hbij := Equiv.ofBijective (fun r : Fin (2 ^ t) => compParityVec t r.val)
    (compParityVec_bijective t)
  have hsum1 : ∑ r : Fin (2 ^ t), (Real.sqrt 3) ^ compOddCount t r.val =
      ∑ w : Fin t → Bool, (Real.sqrt 3) ^ ((Finset.univ.filter fun i : Fin t => w i = true).card) := by
    refine Fintype.sum_equiv hbij _ _ fun r => ?_
    rw [compOddCount_eq_card_true]; simp [hbij]
  rw [hsum1]
  have hprod : ∀ w : Fin t → Bool,
      (Real.sqrt 3) ^ ((Finset.univ.filter fun i : Fin t => w i = true).card) =
        ∏ i : Fin t, (if w i = true then Real.sqrt 3 else 1) := fun w => by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun _ (b : Bool) => if b = true then Real.sqrt 3 else 1)]
  simp [add_comm]

/-- **Exact `m`-Block i.i.d. MGF Factorization (`mgf_half_pow_oddCount_eq`)**:
For every block length `K : ℕ` and block count `m : ℕ`:
`∑_{n : Fin (2^(K * m))} √(3^{compOddCount (K * m) n}) = (∑_{r : Fin (2^K)} √(3^{compOddCount K r}))^m = (1 + √3)^(K * m)`. -/
theorem mgf_half_pow_oddCount_eq (K m : ℕ) :
    (∑ n : Fin (2 ^ (K * m)), Real.sqrt ((3 : ℝ) ^ compOddCount (K * m) n.val)) =
      (∑ r : Fin (2 ^ K), Real.sqrt ((3 : ℝ) ^ compOddCount K r.val)) ^ m ∧
    (∑ n : Fin (2 ^ (K * m)), Real.sqrt ((3 : ℝ) ^ compOddCount (K * m) n.val)) =
      (1 + Real.sqrt 3) ^ (K * m) := by
  refine ⟨?_, mgf_half_pow_single (K * m)⟩
  induction m with
  | zero =>
      rw [mgf_half_pow_single (K * 0), Nat.mul_zero, pow_zero, pow_zero]
  | succ m ih =>
      have hcast_eq : 2 ^ (K * (m + 1)) = 2 ^ (K * m + K) := by rw [Nat.mul_succ]
      let e : Fin (2 ^ (K * (m + 1))) ≃ Fin (2 ^ (K * m + K)) :=
        { toFun := Fin.cast hcast_eq
          invFun := Fin.cast hcast_eq.symm
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsum_cast :
          (∑ n : Fin (2 ^ (K * (m + 1))), Real.sqrt ((3 : ℝ) ^ compOddCount (K * (m + 1)) n.val)) =
            ∑ n : Fin (2 ^ (K * m + K)),
              Real.sqrt ((3 : ℝ) ^ compOddCount (K * m + K) n.val) := by
        refine Fintype.sum_equiv e _ _ fun n => ?_
        have hmul : K * (m + 1) = K * m + K := Nat.mul_succ K m
        simp only [e, hmul]
        rfl
      rw [hsum_cast, mgf_block_add (K * m) K, ih, pow_succ]

/-- Tight rational Chernoff base bounds `(1 + √3)/(2√2) < 966 / 1000` and with slack `η = 1 / 10000`:
`(1 + √3)/(2√2 * √(9999 / 10000)) < 966 / 1000`. -/
theorem mgf_ratio_lt_bound :
    (1 + Real.sqrt 3) / (2 * Real.sqrt 2) < (966 : ℝ) / 1000 ∧
    (1 + Real.sqrt 3) / (2 * Real.sqrt 2 * Real.sqrt (9999 / 10000)) < (966 : ℝ) / 1000 := by
  have hs3_hi : Real.sqrt 3 < (173206 / 100000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2_lo : (141421 / 100000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs9_lo : (999949 / 1000000 : ℝ) < Real.sqrt (9999 / 10000) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpos2 : 0 < Real.sqrt 2 := by positivity
  have hpos9 : 0 < Real.sqrt (9999 / 10000) := by positivity
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    have h1 : (966 / 1000 : ℝ) * (2 * (141421 / 100000)) < (966 / 1000 : ℝ) * (2 * Real.sqrt 2) := by
      nlinarith
    linarith [show (1 : ℝ) + Real.sqrt 3 < 1 + 173206 / 100000 by linarith,
      show (1 + 173206 / 100000 : ℝ) < (966 / 1000) * (2 * (141421 / 100000)) by norm_num]
  · rw [div_lt_iff₀ (by positivity)]
    have h1 : (966 / 1000 : ℝ) * (2 * (141421 / 100000) * (999949 / 1000000)) <
        (966 / 1000 : ℝ) * (2 * Real.sqrt 2 * Real.sqrt (9999 / 10000)) := by
      nlinarith
    linarith [show (1 : ℝ) + Real.sqrt 3 < 1 + 173206 / 100000 by linarith,
      show (1 + 173206 / 100000 : ℝ) <
        (966 / 1000) * (2 * (141421 / 100000) * (999949 / 1000000)) by norm_num]

section
open scoped Classical

/-- **Chernoff–Markov Sieve Bound on `Fin (2^t)` (`terras_mgf_chernoff_card`)**:
For ALL `t : ℕ`:
- `|{n : Fin (2^t) | 2^t ≤ 3^(compOddCount t n)}| ≤ 2^t * ((1 + √3) / (2√2))^t ≤ 2^t * (966/1000)^t`.
- For every `0 ≤ η < 1`, `|{n : Fin (2^t) | (1 - η) * 2^t ≤ 3^(compOddCount t n)}| ≤ 2^t * ((1 + √3) / (2√2 * √(1 - η)))^t`.
- At `η = 1 / 10000`, `|{n : Fin (2^t) | (9999/10000) * 2^t ≤ 3^(compOddCount t n)}| ≤ 2^t * (966/1000)^t`. -/
theorem terras_mgf_chernoff_card (t : ℕ) :
    (((Finset.univ : Finset (Fin (2 ^ t))).filter
        (fun n => 2 ^ t ≤ 3 ^ compOddCount t n.val)).card : ℝ) ≤
      (2 : ℝ) ^ t * ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ t ∧
    (((Finset.univ : Finset (Fin (2 ^ t))).filter
        (fun n => 2 ^ t ≤ 3 ^ compOddCount t n.val)).card : ℝ) ≤
      (2 : ℝ) ^ t * ((966 : ℝ) / 1000) ^ t ∧
    (∀ η : ℝ, 0 ≤ η → η < 1 →
      (((Finset.univ : Finset (Fin (2 ^ t))).filter
          (fun n => (1 - η) * (2 : ℝ) ^ t ≤ (3 : ℝ) ^ compOddCount t n.val)).card : ℝ) ≤
        (2 : ℝ) ^ t * ((1 + Real.sqrt 3) / (2 * Real.sqrt 2 * Real.sqrt (1 - η))) ^ t) ∧
    (((Finset.univ : Finset (Fin (2 ^ t))).filter
        (fun n => (9999 / 10000 : ℝ) * (2 : ℝ) ^ t ≤ (3 : ℝ) ^ compOddCount t n.val)).card : ℝ) ≤
      (2 : ℝ) ^ t * ((966 : ℝ) / 1000) ^ t := by
  have hgen : ∀ η : ℝ, 0 ≤ η → η < 1 →
      (((Finset.univ : Finset (Fin (2 ^ t))).filter
          (fun n => (1 - η) * (2 : ℝ) ^ t ≤ (3 : ℝ) ^ compOddCount t n.val)).card : ℝ) ≤
        (2 : ℝ) ^ t * ((1 + Real.sqrt 3) / (2 * Real.sqrt 2 * Real.sqrt (1 - η))) ^ t := by
    intro η _hη0 hη1
    let E := (Finset.univ : Finset (Fin (2 ^ t))).filter
      (fun n => (1 - η) * (2 : ℝ) ^ t ≤ (3 : ℝ) ^ compOddCount t n.val)
    have h1mη : 0 < 1 - η := sub_pos.mpr hη1
    have hs_1mη : 0 < Real.sqrt (1 - η) := Real.sqrt_pos.mpr h1mη
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hlow : (E.card : ℝ) * (Real.sqrt (1 - η) * (Real.sqrt 2) ^ t) ≤
        ∑ n ∈ E, Real.sqrt ((3 : ℝ) ^ compOddCount t n.val) := by
      have hconst : (E.card : ℝ) * (Real.sqrt (1 - η) * (Real.sqrt 2) ^ t) =
          ∑ _n ∈ E, Real.sqrt ((1 - η) * (2 : ℝ) ^ t) := by
        rw [Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul h1mη.le, sqrt_pow_nat (by norm_num)]
      rw [hconst]
      refine Finset.sum_le_sum fun n hn => Real.sqrt_le_sqrt (Finset.mem_filter.mp hn).2
    have hupp : ∑ n ∈ E, Real.sqrt ((3 : ℝ) ^ compOddCount t n.val) ≤ (1 + Real.sqrt 3) ^ t := by
      calc ∑ n ∈ E, Real.sqrt ((3 : ℝ) ^ compOddCount t n.val)
          ≤ ∑ n : Fin (2 ^ t), Real.sqrt ((3 : ℝ) ^ compOddCount t n.val) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Real.sqrt_nonneg _
        _ = (1 + Real.sqrt 3) ^ t := mgf_half_pow_single t
    have hcomb : (E.card : ℝ) * (Real.sqrt (1 - η) * (Real.sqrt 2) ^ t) ≤ (1 + Real.sqrt 3) ^ t :=
      hlow.trans hupp
    have hbase : (E.card : ℝ) * (Real.sqrt 2) ^ t ≤ (1 + Real.sqrt 3) ^ t / Real.sqrt (1 - η) := by
      rw [le_div_iff₀ hs_1mη]
      linarith
    have hpow_le : (1 / Real.sqrt (1 - η)) ≤ (1 / Real.sqrt (1 - η)) ^ t ∨ t = 0 := by
      by_cases ht0 : t = 0
      · exact Or.inr ht0
      · left
        have hge1 : 1 ≤ 1 / Real.sqrt (1 - η) := by
          rw [one_le_div hs_1mη, Real.sqrt_le_one]
          linarith
        exact le_self_pow₀ hge1 ht0
    have hEC : (E.card : ℝ) ≤ (2 : ℝ) ^ t * ((1 + Real.sqrt 3) / (2 * Real.sqrt 2 * Real.sqrt (1 - η))) ^ t := by
      by_cases ht0 : t = 0
      · subst ht0
        have hE1 : E.card ≤ 1 := by
          calc E.card ≤ (Finset.univ : Finset (Fin (2 ^ 0))).card := Finset.card_filter_le _ _
            _ = 1 := by simp
        simpa using (show (E.card : ℝ) ≤ 1 by exact_mod_cast hE1)
      · have h2t_pos : (0 : ℝ) < (Real.sqrt 2) ^ t := pow_pos hs2 t
        have hdiv : (E.card : ℝ) ≤ ((1 + Real.sqrt 3) ^ t / Real.sqrt (1 - η)) / (Real.sqrt 2) ^ t :=
          (le_div_iff₀ h2t_pos).mpr hbase
        have hs1m_ge : 1 / Real.sqrt (1 - η) ≤ (1 / Real.sqrt (1 - η)) ^ t :=
          hpow_le.resolve_right ht0
        have hstep1 : ((1 + Real.sqrt 3) ^ t / Real.sqrt (1 - η)) / (Real.sqrt 2) ^ t =
            (1 / Real.sqrt (1 - η)) * ((1 + Real.sqrt 3) ^ t / (Real.sqrt 2) ^ t) := by ring
        have hstep2 : (1 / Real.sqrt (1 - η)) * ((1 + Real.sqrt 3) ^ t / (Real.sqrt 2) ^ t) ≤
            (1 / Real.sqrt (1 - η)) ^ t * ((1 + Real.sqrt 3) ^ t / (Real.sqrt 2) ^ t) := by
          exact mul_le_mul_of_nonneg_right hs1m_ge (by positivity)
        have hstep3 : (1 / Real.sqrt (1 - η)) ^ t * ((1 + Real.sqrt 3) ^ t / (Real.sqrt 2) ^ t) =
            (2 : ℝ) ^ t * ((1 + Real.sqrt 3) / (2 * Real.sqrt 2 * Real.sqrt (1 - η))) ^ t := by
          rw [div_pow, div_pow, one_pow, mul_pow, mul_pow]
          field_simp [hs2.ne', hs_1mη.ne']
        exact hdiv.trans (by rw [hstep1]; exact hstep2.trans_eq hstep3)
    exact hEC
  have hzero :
      (((Finset.univ : Finset (Fin (2 ^ t))).filter
          (fun n => 2 ^ t ≤ 3 ^ compOddCount t n.val)).card : ℝ) ≤
        (2 : ℝ) ^ t * ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ t := by
    have h0 := hgen 0 le_rfl (by norm_num)
    have hflt :
        ((Finset.univ : Finset (Fin (2 ^ t))).filter
          (fun n => 2 ^ t ≤ 3 ^ compOddCount t n.val)) =
          (Finset.univ : Finset (Fin (2 ^ t))).filter
            (fun n => (1 - (0 : ℝ)) * (2 : ℝ) ^ t ≤ (3 : ℝ) ^ compOddCount t n.val) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_zero, one_mul]
      constructor <;> intro h <;> exact_mod_cast h
    rw [hflt]
    simpa using h0
  have hzero966 :
      (((Finset.univ : Finset (Fin (2 ^ t))).filter
          (fun n => 2 ^ t ≤ 3 ^ compOddCount t n.val)).card : ℝ) ≤
        (2 : ℝ) ^ t * ((966 : ℝ) / 1000) ^ t := by
    refine hzero.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_left₀ (by positivity) mgf_ratio_lt_bound.1.le t
  have h9999 :
      (((Finset.univ : Finset (Fin (2 ^ t))).filter
          (fun n => (9999 / 10000 : ℝ) * (2 : ℝ) ^ t ≤ (3 : ℝ) ^ compOddCount t n.val)).card : ℝ) ≤
        (2 : ℝ) ^ t * ((966 : ℝ) / 1000) ^ t := by
    have h1 := hgen (1 / 10000) (by norm_num) (by norm_num)
    have hflt :
        ((Finset.univ : Finset (Fin (2 ^ t))).filter
          (fun n => (9999 / 10000 : ℝ) * (2 : ℝ) ^ t ≤ (3 : ℝ) ^ compOddCount t n.val)) =
          (Finset.univ : Finset (Fin (2 ^ t))).filter
            (fun n => (1 - (1 / 10000 : ℝ)) * (2 : ℝ) ^ t ≤ (3 : ℝ) ^ compOddCount t n.val) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      norm_num
    rw [hflt]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [show (1 - (1 / 10000 : ℝ)) = (9999 / 10000 : ℝ) by norm_num]
    exact pow_le_pow_left₀ (by positivity) mgf_ratio_lt_bound.2.le t
  exact ⟨hzero, hzero966, hgen, h9999⟩

end

/-- **Exact Carry Floor Theorem (`compIter_lt_of_two_pow_lt_carry`)**:
Whenever `(3 : ℝ) ^ compOddCount t n / (2 : ℝ) ^ t < 1 - η` (`0 < η < 1`) and `(2 : ℝ) ^ t / η ≤ n`
(and explicitly for `η = 1 / 10000`: `(3 : ℝ) ^ compOddCount t n < (9999 / 10000) * (2 : ℝ) ^ t`
and `10000 * 2 ^ t ≤ n`), we have `compIter t n < n` (and when `1 ≤ t`, `HasFiniteDrop n`,
`HasFiniteStoppingTime n`, and `stoppingTime n ≤ t`). -/
theorem compIter_lt_of_two_pow_lt_carry {t n : ℕ} {η : ℝ} (hη0 : 0 < η) (_hη1 : η < 1)
    (hratio : (3 : ℝ) ^ compOddCount t n / (2 : ℝ) ^ t < 1 - η)
    (hcarry : (2 : ℝ) ^ t / η ≤ (n : ℝ)) :
    compIter t n < n ∧ (1 ≤ t → HasFiniteDrop n ∧ HasFiniteStoppingTime n ∧ stoppingTime n ≤ t) := by
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have h3_lt_eta : (3 : ℝ) ^ compOddCount t n < (1 - η) * (2 : ℝ) ^ t :=
    (div_lt_iff₀ h2t_pos).mp hratio
  have h3_lt_2tR : (3 : ℝ) ^ compOddCount t n < (2 : ℝ) ^ t := by
    have hmul : (1 - η) * (2 : ℝ) ^ t < 1 * (2 : ℝ) ^ t :=
      mul_lt_mul_of_pos_right (by linarith) h2t_pos
    linarith
  have h3_lt_2t : 3 ^ compOddCount t n < 2 ^ t := by exact_mod_cast h3_lt_2tR
  have hconst_lt : compConst t n < 3 ^ compOddCount t n * 2 ^ t :=
    compConst_lt_three_pow_mul_two_pow t n
  have hconst_lt_sq : (compConst t n : ℝ) < (2 : ℝ) ^ t * (2 : ℝ) ^ t := by
    have hcR : (compConst t n : ℝ) < (3 : ℝ) ^ compOddCount t n * (2 : ℝ) ^ t := by
      exact_mod_cast hconst_lt
    have hm : (3 : ℝ) ^ compOddCount t n * (2 : ℝ) ^ t < (2 : ℝ) ^ t * (2 : ℝ) ^ t :=
      mul_lt_mul_of_pos_right h3_lt_2tR h2t_pos
    exact hcR.trans hm
  have hgap : η * (2 : ℝ) ^ t < (2 : ℝ) ^ t - (3 : ℝ) ^ compOddCount t n := by linarith
  have hn_eta : (2 : ℝ) ^ t ≤ η * (n : ℝ) := by
    have := (div_le_iff₀ hη0).mp hcarry
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < η * (n : ℝ) := h2t_pos.trans_le hn_eta
    exact pos_of_mul_pos_right this hη0.le
  have hprod_lt : (compConst t n : ℝ) < (n : ℝ) * ((2 : ℝ) ^ t - (3 : ℝ) ^ compOddCount t n) := by
    calc (compConst t n : ℝ)
        < (2 : ℝ) ^ t * (2 : ℝ) ^ t := hconst_lt_sq
      _ ≤ (η * (n : ℝ)) * (2 : ℝ) ^ t := mul_le_mul_of_nonneg_right hn_eta h2t_pos.le
      _ = (n : ℝ) * (η * (2 : ℝ) ^ t) := by ring
      _ < (n : ℝ) * ((2 : ℝ) ^ t - (3 : ℝ) ^ compOddCount t n) :=
          mul_lt_mul_of_pos_left hgap hn_pos
  have hprod_nat : compConst t n < n * (2 ^ t - 3 ^ compOddCount t n) := by
    have hsub : ((2 ^ t - 3 ^ compOddCount t n : ℕ) : ℝ) = (2 : ℝ) ^ t - (3 : ℝ) ^ compOddCount t n := by
      rw [Nat.cast_sub h3_lt_2t.le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    rw [← hsub] at hprod_lt
    exact_mod_cast hprod_lt
  have hdrop : compIter t n < n := (compIter_lt_iff_compConst_lt h3_lt_2t).mpr hprod_nat
  refine ⟨hdrop, fun ht1 => ?_⟩
  have hfin : HasFiniteStoppingTime n := ⟨t, ht1, hdrop⟩
  refine ⟨⟨t + compOddCount t n, Nat.add_pos_left ht1 _, by rw [collatzIter_compIter]; exact hdrop⟩,
    hfin, stoppingTime_le ht1 hdrop⟩

section
open scoped Classical

/-- **Global `K * m`-Block Interval Absorption Rate (`interval_absorption_rate_exp`)**:
On **EVERY** full-period interval `I := Finset.Ico B (B + 2 ^ (K * m))` past the carry floor
`10000 * 2^(K * m) ≤ B` (with `1 ≤ K * m`), the fraction of integers `n ∈ I` achieving
`compIter (K * m) n < n ∧ HasFiniteStoppingTime n ∧ stoppingTime n ≤ K * m` is **at least
`1 - (966 / 1000)^(K * m)`**, tending exponentially to `1`! -/
theorem interval_absorption_rate_exp :
    (∀ K m B : ℕ, 1 ≤ K * m → 10000 * 2 ^ (K * m) ≤ B →
      let I := Finset.Ico B (B + 2 ^ (K * m))
      (((I.filter (fun n => ¬ (compIter (K * m) n < n ∧
          HasFiniteStoppingTime n ∧ stoppingTime n ≤ K * m))).card : ℝ) /
          (2 : ℝ) ^ (K * m) ≤
        ((966 : ℝ) / 1000) ^ (K * m)) ∧
      1 - ((966 : ℝ) / 1000) ^ (K * m) ≤
        ((I.filter (fun n => compIter (K * m) n < n ∧
          HasFiniteStoppingTime n ∧ stoppingTime n ≤ K * m)).card : ℝ) /
          (2 : ℝ) ^ (K * m)) ∧
    Filter.Tendsto (fun t : ℕ => 1 - ((966 : ℝ) / 1000) ^ t) Filter.atTop (nhds 1) := by
  refine ⟨?_, ?_⟩
  · intro K m B ht1 hB I
    let t := K * m
    let Good := I.filter (fun n => compIter t n < n ∧ HasFiniteStoppingTime n ∧ stoppingTime n ≤ t)
    let Bad := I.filter (fun n => ¬ (compIter t n < n ∧ HasFiniteStoppingTime n ∧ stoppingTime n ≤ t))
    let ResBad := (Finset.univ : Finset (Fin (2 ^ t))).filter
      (fun r => (9999 / 10000 : ℝ) * (2 : ℝ) ^ t ≤ (3 : ℝ) ^ compOddCount t r.val)
    have hbad_sub : Bad.card ≤ ResBad.card := by
      refine Finset.card_le_card_of_injOn (fun n => ⟨n % 2 ^ t, Nat.mod_lt n (Nat.two_pow_pos t)⟩) ?_ ?_
      · intro n hn
        have hn' := Finset.mem_filter.mp hn
        have hnI := Finset.mem_Ico.mp hn'.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hlt
        have hlt' : (3 : ℝ) ^ compOddCount t (n % 2 ^ t) < (9999 / 10000 : ℝ) * (2 : ℝ) ^ t :=
          lt_of_not_ge hlt
        rw [compOddCount_mod] at hlt'
        have hratio : (3 : ℝ) ^ compOddCount t n / (2 : ℝ) ^ t < 1 - (1 / 10000 : ℝ) := by
          rw [div_lt_iff₀ (by positivity)]
          linarith
        have hcarry : (2 : ℝ) ^ t / (1 / 10000 : ℝ) ≤ (n : ℝ) := by
          have hBn : 10000 * 2 ^ t ≤ n := hB.trans hnI.1
          have hBnR : (10000 : ℝ) * (2 : ℝ) ^ t ≤ (n : ℝ) := by exact_mod_cast hBn
          rw [div_le_iff₀ (by norm_num)]
          linarith
        have hsucc := compIter_lt_of_two_pow_lt_carry (by norm_num) (by norm_num) hratio hcarry
        exact hn'.2 ⟨hsucc.1, (hsucc.2 ht1).2.1, (hsucc.2 ht1).2.2⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hn₁).1
        have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hn₂).1
        have hmod : n₁ % 2 ^ t = n₂ % 2 ^ t := congrArg Fin.val heq
        have hm1 := Nat.div_add_mod n₁ (2 ^ t)
        have hm2 := Nat.div_add_mod n₂ (2 ^ t)
        have h2km : (2 ^ (K * m) : ℕ) = 2 ^ t := rfl
        rw [h2km] at h1 h2
        rcases lt_trichotomy (n₁ / 2 ^ t) (n₂ / 2 ^ t) with hlt | hqe | hgt
        · have hle_mul : 2 ^ t * (n₁ / 2 ^ t) + 2 ^ t ≤ 2 ^ t * (n₂ / 2 ^ t) := by
            calc 2 ^ t * (n₁ / 2 ^ t) + 2 ^ t = 2 ^ t * (n₁ / 2 ^ t + 1) := by rw [Nat.mul_succ]
              _ ≤ 2 ^ t * (n₂ / 2 ^ t) := Nat.mul_le_mul_left _ hlt
          omega
        · rw [← hm1, ← hm2, hqe, hmod]
        · have hle_mul : 2 ^ t * (n₂ / 2 ^ t) + 2 ^ t ≤ 2 ^ t * (n₁ / 2 ^ t) := by
            calc 2 ^ t * (n₂ / 2 ^ t) + 2 ^ t = 2 ^ t * (n₂ / 2 ^ t + 1) := by rw [Nat.mul_succ]
              _ ≤ 2 ^ t * (n₁ / 2 ^ t) := Nat.mul_le_mul_left _ hgt
          omega
    have hbadR : (Bad.card : ℝ) ≤ (2 : ℝ) ^ t * ((966 : ℝ) / 1000) ^ t := by
      calc (Bad.card : ℝ) ≤ (ResBad.card : ℝ) := by exact_mod_cast hbad_sub
        _ ≤ (2 : ℝ) ^ t * ((966 : ℝ) / 1000) ^ t := (terras_mgf_chernoff_card t).2.2.2
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have hbad_div : (Bad.card : ℝ) / (2 : ℝ) ^ t ≤ ((966 : ℝ) / 1000) ^ t := by
      rw [div_le_iff₀ h2t_pos]
      linarith
    have hpart : Good ∪ Bad = I := by
      ext n
      simp only [Good, Bad, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hn
        by_cases h : compIter t n < n ∧ HasFiniteStoppingTime n ∧ stoppingTime n ≤ t
        · left; exact ⟨hn, h⟩
        · right; exact ⟨hn, h⟩
    have hdisj : Disjoint Good Bad := by
      refine Finset.disjoint_left.mpr fun n hg hb => ?_
      exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hg).2
    have hsum : Good.card + Bad.card = 2 ^ t := by
      rw [← Finset.card_union_of_disjoint hdisj, hpart]
      dsimp only [I]
      rw [Nat.card_Ico, Nat.add_sub_cancel_left]
    have hsumR : (Good.card : ℝ) + (Bad.card : ℝ) = (2 : ℝ) ^ t := by exact_mod_cast hsum
    have hgood_div : (Good.card : ℝ) / (2 : ℝ) ^ t = 1 - (Bad.card : ℝ) / (2 : ℝ) ^ t := by
      field_simp [h2t_pos.ne']
      linarith
    refine ⟨hbad_div, by linarith⟩
  · have htend : Filter.Tendsto (fun t : ℕ => ((966 : ℝ) / 1000) ^ t) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend

end

/-! ## Part 2: Unconditional Exponential `χ²`, `TV`, & `D_KL` Mixing on `ZMod p` (`[FJ1] + [EY1]`) -/

/-- Discrete chi-squared divergence `χ²(μ ‖ unif) = p · ∑_{x : ZMod p} (μ(x) - 1/p)^2`. -/
noncomputable def chiSqDist (p : ℕ) [NeZero p] (μ : ZMod p → ℝ) : ℝ :=
  (p : ℝ) * ∑ x : ZMod p, (μ x - 1 / (p : ℝ)) ^ 2

/-- Discrete total variation distance `TV(μ, unif) = (1/2) · ∑_{x : ZMod p} |μ(x) - 1/p|`. -/
noncomputable def tvDist (p : ℕ) [NeZero p] (μ : ZMod p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : ZMod p, |μ x - 1 / (p : ℝ)|

/-- Discrete Kullback–Leibler divergence `D_KL(μ ‖ unif) = ∑_{x : ZMod p} μ(x) log(p · μ(x))`. -/
noncomputable def klUnifDist (p : ℕ) [NeZero p] (μ : ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, if μ x = 0 then 0 else μ x * Real.log ((p : ℝ) * μ x)

/-- Gram matrix `G(A) := Aᵀ * A` on `ZMod p`. -/
def gramMat {p : ℕ} [NeZero p] (A : Matrix (ZMod p) (ZMod p) ℝ) : Matrix (ZMod p) (ZMod p) ℝ :=
  Matrix.transpose A * A

/-- Discrete Cauchy–Schwarz bridge: `4 · TV(μ, unif)^2 ≤ χ²(μ ‖ unif)` and
`TV(μ, unif) ≤ (1/2) √(χ²(μ ‖ unif))`. -/
theorem four_mul_tvDist_sq_le_chiSqDist {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) :
    4 * (tvDist p μ) ^ 2 ≤ chiSqDist p μ ∧
    tvDist p μ ≤ (1 / 2 : ℝ) * Real.sqrt (chiSqDist p μ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p))
    (fun _ => (1 : ℝ)) (fun x => |μ x - 1 / (p : ℝ)|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_one, sq_abs] at hcs
  have h4tv : 4 * (tvDist p μ) ^ 2 = (∑ x : ZMod p, |μ x - 1 / (p : ℝ)|) ^ 2 := by
    unfold tvDist
    ring
  have h4le : 4 * (tvDist p μ) ^ 2 ≤ chiSqDist p μ := by
    rw [h4tv]
    exact hcs
  refine ⟨h4le, ?_⟩
  have hsq_le : (2 * tvDist p μ) ^ 2 ≤ (Real.sqrt (chiSqDist p μ)) ^ 2 := by
    have hnn : 0 ≤ chiSqDist p μ := by
      unfold chiSqDist
      positivity
    rw [Real.sq_sqrt hnn]
    linarith
  have htv_nn : 0 ≤ 2 * tvDist p μ := by
    unfold tvDist
    have hsum_nn : 0 ≤ ∑ x : ZMod p, |μ x - 1 / (p : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hrt : 2 * tvDist p μ ≤ Real.sqrt (chiSqDist p μ) :=
    le_of_sq_le_sq hsq_le (Real.sqrt_nonneg _)
  linarith

/-- Elementary logarithmic upper & lower bounds: for every nonnegative probability distribution `μ`
on `ZMod p`, `0 ≤ D_KL(μ ‖ unif) ≤ χ²(μ ‖ unif)`. -/
theorem klUnifDist_nonneg_and_le_chiSqDist {p : ℕ} [NeZero p] (μ : ZMod p → ℝ)
    (hnn : ∀ x : ZMod p, 0 ≤ μ x) (hsum : ∑ x : ZMod p, μ x = 1) :
    0 ≤ klUnifDist p μ ∧ klUnifDist p μ ≤ chiSqDist p μ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero p)
  have hchi_eq : chiSqDist p μ = (p : ℝ) * (∑ x : ZMod p, (μ x) ^ 2) - 1 := by
    unfold chiSqDist
    have hterm : ∀ x : ZMod p, (μ x - 1 / (p : ℝ)) ^ 2 =
        (μ x) ^ 2 - (2 / (p : ℝ)) * μ x + 1 / (p : ℝ) ^ 2 := fun x => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hp_pos.ne']
    ring
  have hupp : klUnifDist p μ ≤ (p : ℝ) * (∑ x : ZMod p, (μ x) ^ 2) - 1 := by
    unfold klUnifDist
    have hpt : ∀ x : ZMod p,
        (if μ x = 0 then 0 else μ x * Real.log ((p : ℝ) * μ x)) ≤ (p : ℝ) * (μ x) ^ 2 - μ x := by
      intro x
      by_cases hx : μ x = 0
      · simp [hx]
      · have hx_pos : 0 < μ x := lt_of_le_of_ne (hnn x) (Ne.symm hx)
        have hlog : Real.log ((p : ℝ) * μ x) ≤ (p : ℝ) * μ x - 1 :=
          Real.log_le_sub_one_of_pos (mul_pos hp_pos hx_pos)
        simp only [hx, ↓reduceIte]
        nlinarith [mul_le_mul_of_nonneg_left hlog hx_pos.le]
    calc ∑ x : ZMod p, (if μ x = 0 then 0 else μ x * Real.log ((p : ℝ) * μ x))
        ≤ ∑ x : ZMod p, ((p : ℝ) * (μ x) ^ 2 - μ x) := Finset.sum_le_sum fun x _ => hpt x
      _ = (p : ℝ) * (∑ x : ZMod p, (μ x) ^ 2) - 1 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  have hlow : 0 ≤ klUnifDist p μ := by
    unfold klUnifDist
    have hpt : ∀ x : ZMod p,
        μ x - 1 / (p : ℝ) ≤ (if μ x = 0 then 0 else μ x * Real.log ((p : ℝ) * μ x)) := by
      intro x
      by_cases hx : μ x = 0
      · simp only [hx, ↓reduceIte, zero_sub, neg_nonpos]
        positivity
      · have hx_pos : 0 < μ x := lt_of_le_of_ne (hnn x) (Ne.symm hx)
        have hinv_pos : 0 < 1 / ((p : ℝ) * μ x) := by positivity
        have hlog : Real.log (1 / ((p : ℝ) * μ x)) ≤ 1 / ((p : ℝ) * μ x) - 1 :=
          Real.log_le_sub_one_of_pos hinv_pos
        rw [one_div, Real.log_inv] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
        have hsimp : μ x * (((p : ℝ) * μ x)⁻¹ - 1) = 1 / (p : ℝ) - μ x := by
          field_simp [hp_pos.ne', hx_pos.ne']
        simp only [hx, ↓reduceIte]
        linarith
    have hsum_ge : ∑ x : ZMod p, (μ x - 1 / (p : ℝ)) ≤
        ∑ x : ZMod p, (if μ x = 0 then 0 else μ x * Real.log ((p : ℝ) * μ x)) :=
      Finset.sum_le_sum fun x _ => hpt x
    have hzero : ∑ x : ZMod p, (μ x - 1 / (p : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one_div_cancel hp_pos.ne', sub_self]
    exact le_trans (le_of_eq hzero.symm) hsum_ge
  exact ⟨hlow, hupp.trans_eq hchi_eq.symm⟩

/-- Fundamental `L^2` row-action Gram trace inequality:
`∑ y, (v ᵥ* A) y ^ 2 ≤ Tr(Aᵀ * A) * ∑ x, v x ^ 2`. -/
theorem matrix_vecMul_sq_le_trace_gram {p : ℕ} [NeZero p]
    (A : Matrix (ZMod p) (ZMod p) ℝ) (v : ZMod p → ℝ) :
    ∑ y : ZMod p, (Matrix.vecMul v A y) ^ 2 ≤
      Matrix.trace (gramMat A) * ∑ x : ZMod p, (v x) ^ 2 := by
  have hcol : ∀ y : ZMod p,
      (Matrix.vecMul v A y) ^ 2 ≤ (∑ x : ZMod p, (v x) ^ 2) * ∑ x : ZMod p, (A x y) ^ 2 := by
    intro y
    change (∑ x : ZMod p, v x * A x y) ^ 2 ≤ _
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun x => A x y)
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset (ZMod p))) => hcol y
  have htr : Matrix.trace (gramMat A) = ∑ y : ZMod p, ∑ x : ZMod p, (A x y) ^ 2 := by
    unfold gramMat Matrix.trace
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply, sq]
  calc ∑ y : ZMod p, (Matrix.vecMul v A y) ^ 2
      ≤ ∑ y : ZMod p, (∑ x : ZMod p, (v x) ^ 2) * ∑ x : ZMod p, (A x y) ^ 2 := hsum
    _ = (∑ x : ZMod p, (v x) ^ 2) * ∑ y : ZMod p, ∑ x : ZMod p, (A x y) ^ 2 := by
        rw [← Finset.mul_sum]
    _ = Matrix.trace (gramMat A) * ∑ x : ZMod p, (v x) ^ 2 := by rw [htr, mul_comm]

/-- A real matrix on `ZMod p` is doubly stochastic iff every row sum and every column sum is `1`. -/
def IsDoublyStochastic {p : ℕ} [NeZero p] (P : Matrix (ZMod p) (ZMod p) ℝ) : Prop :=
  (∀ x : ZMod p, ∑ y : ZMod p, P x y = 1) ∧ (∀ y : ZMod p, ∑ x : ZMod p, P x y = 1)

private theorem isDoublyStochastic_pow {p : ℕ} [NeZero p] {P : Matrix (ZMod p) (ZMod p) ℝ}
    (hP : IsDoublyStochastic P) (k : ℕ) : IsDoublyStochastic (P ^ k) := by
  induction k with
  | zero =>
      constructor
      · intro x; simp [Matrix.one_apply]
      · intro y; simp [Matrix.one_apply]
  | succ k ih =>
      constructor
      · intro x
        rw [pow_succ]
        simp_rw [Matrix.mul_apply]
        calc ∑ y : ZMod p, ∑ z : ZMod p, (P ^ k) x z * P z y
            = ∑ z : ZMod p, ∑ y : ZMod p, (P ^ k) x z * P z y := Finset.sum_comm
          _ = ∑ z : ZMod p, (P ^ k) x z * ∑ y : ZMod p, P z y := by
              refine Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum]
          _ = ∑ z : ZMod p, (P ^ k) x z := by
              refine Finset.sum_congr rfl fun z _ => by rw [hP.1 z, mul_one]
          _ = 1 := ih.1 x
      · intro y
        rw [pow_succ]
        simp_rw [Matrix.mul_apply]
        calc ∑ x : ZMod p, ∑ z : ZMod p, (P ^ k) x z * P z y
            = ∑ z : ZMod p, ∑ x : ZMod p, (P ^ k) x z * P z y := Finset.sum_comm
          _ = ∑ z : ZMod p, (∑ x : ZMod p, (P ^ k) x z) * P z y := by
              refine Finset.sum_congr rfl fun z _ => by rw [← Finset.sum_mul]
          _ = ∑ z : ZMod p, P z y := by
              refine Finset.sum_congr rfl fun z _ => by rw [ih.2 z, one_mul]
          _ = 1 := hP.2 y

private theorem vecMul_pow_sub_unif {p : ℕ} [NeZero p] {P : Matrix (ZMod p) (ZMod p) ℝ}
    (hP : IsDoublyStochastic P) (μ : ZMod p → ℝ) (k : ℕ) :
    let unif : ZMod p → ℝ := fun _ => 1 / (p : ℝ)
    let C : Matrix (ZMod p) (ZMod p) ℝ := P - (1 / (p : ℝ)) • Matrix.of (fun _ _ => 1)
    (∀ v : ZMod p → ℝ, ∑ x : ZMod p, v x = 0 →
      Matrix.vecMul v (C ^ k) = Matrix.vecMul v (P ^ k) ∧
      ∑ y : ZMod p, Matrix.vecMul v (P ^ k) y = 0) ∧
    (Matrix.vecMul μ (P ^ k) - unif = Matrix.vecMul (μ - unif) (P ^ k)) := by
  intro unif C
  have hperp : ∀ (m : ℕ) (v : ZMod p → ℝ), ∑ x : ZMod p, v x = 0 →
      Matrix.vecMul v (C ^ m) = Matrix.vecMul v (P ^ m) ∧
      ∑ y : ZMod p, Matrix.vecMul v (P ^ m) y = 0 := by
    intro m v hv0
    induction m generalizing v with
    | zero =>
        simp [hv0]
    | succ m ih =>
        have hstep_eq : Matrix.vecMul v C = Matrix.vecMul v P := by
          funext y
          change ∑ x : ZMod p, v x * C x y = ∑ x : ZMod p, v x * P x y
          have hCxy : ∀ x : ZMod p, v x * C x y = v x * P x y - (1 / (p : ℝ)) * v x := fun x => by
            dsimp only [C]
            simp [Matrix.of_apply]
            ring
          simp_rw [hCxy, Finset.sum_sub_distrib, ← Finset.mul_sum, hv0, mul_zero, sub_zero]
        have hstep_sum : ∑ y : ZMod p, Matrix.vecMul v P y = 0 := by
          change ∑ y : ZMod p, ∑ x : ZMod p, v x * P x y = 0
          rw [Finset.sum_comm]
          have hrow : ∀ x : ZMod p, ∑ y : ZMod p, v x * P x y = v x := fun x => by
            rw [← Finset.mul_sum, hP.1 x, mul_one]
          simp_rw [hrow, hv0]
        have hih := ih (Matrix.vecMul v P) hstep_sum
        constructor
        · simp_rw [pow_succ', ← Matrix.vecMul_vecMul]
          rw [hstep_eq]
          exact hih.1
        · rw [pow_succ', ← Matrix.vecMul_vecMul]
          exact hih.2
  have hsum_unif : Matrix.vecMul unif (P ^ k) = unif := by
    funext y
    change (∑ x : ZMod p, (1 / (p : ℝ)) * (P ^ k) x y) = 1 / (p : ℝ)
    rw [← Finset.mul_sum, (isDoublyStochastic_pow hP k).2 y, mul_one]
  have hlin : Matrix.vecMul μ (P ^ k) - unif = Matrix.vecMul (μ - unif) (P ^ k) := by
    rw [Matrix.sub_vecMul, hsum_unif]
  exact ⟨hperp k, hlin⟩

/-- **Exact `χ²` Gram Contraction Theorem (`chiSqDist_vecMul_pow_le_trace_gram`)**:
For ANY `p ≥ 1`, doubly stochastic `P` on `ZMod p`, centered matrix `C = P - (1/p) J`, probability
distribution `μ` (`∑ x, μ x = 1`), and ALL `k, t : ℕ`:
- `∑ y, (μ ᵥ* P^(k * t)) y = 1`,
- `chiSqDist p (μ ᵥ* P^k) ≤ Tr(gramMat (C^k)) * chiSqDist p μ`, and
- `chiSqDist p (μ ᵥ* P^(k * t)) ≤ (Tr(gramMat (C^k)))^t * chiSqDist p μ`! -/
theorem chiSqDist_vecMul_pow_le_trace_gram {p : ℕ} [NeZero p]
    {P : Matrix (ZMod p) (ZMod p) ℝ} (hP : IsDoublyStochastic P) (μ : ZMod p → ℝ)
    (hsum : ∑ x : ZMod p, μ x = 1) (k : ℕ) :
    let C : Matrix (ZMod p) (ZMod p) ℝ := P - (1 / (p : ℝ)) • Matrix.of (fun _ _ => 1)
    (∀ m : ℕ, ∑ y : ZMod p, Matrix.vecMul μ (P ^ m) y = 1) ∧
    (chiSqDist p (Matrix.vecMul μ (P ^ k)) ≤ Matrix.trace (gramMat (C ^ k)) * chiSqDist p μ) ∧
    (∀ t : ℕ, chiSqDist p (Matrix.vecMul μ (P ^ (k * t))) ≤
      (Matrix.trace (gramMat (C ^ k))) ^ t * chiSqDist p μ) := by
  intro C
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero p)
  have hsum_m : ∀ m : ℕ, ∀ ν : ZMod p → ℝ, ∑ x : ZMod p, ν x = 1 →
      ∑ y : ZMod p, Matrix.vecMul ν (P ^ m) y = 1 := by
    intro m ν hν
    change ∑ y : ZMod p, ∑ x : ZMod p, ν x * (P ^ m) x y = 1
    rw [Finset.sum_comm]
    have hrow : ∀ x : ZMod p, ∑ y : ZMod p, ν x * (P ^ m) x y = ν x := fun x => by
      rw [← Finset.mul_sum, (isDoublyStochastic_pow hP m).1 x, mul_one]
    simp_rw [hrow, hν]
  have hstep : ∀ ν : ZMod p → ℝ, ∑ x : ZMod p, ν x = 1 →
      chiSqDist p (Matrix.vecMul ν (P ^ k)) ≤ Matrix.trace (gramMat (C ^ k)) * chiSqDist p ν := by
    intro ν hν
    let unif : ZMod p → ℝ := fun _ => 1 / (p : ℝ)
    have hv0 : ∑ x : ZMod p, (ν x - unif x) = 0 := by
      rw [Finset.sum_sub_distrib, hν, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one_div_cancel hp_pos.ne', sub_self]
    have hvp := vecMul_pow_sub_unif hP ν k
    have hlin : Matrix.vecMul ν (P ^ k) - unif = Matrix.vecMul (ν - unif) (C ^ k) :=
      hvp.2.trans (hvp.1 (ν - unif) hv0).1.symm
    have hchi_lhs : chiSqDist p (Matrix.vecMul ν (P ^ k)) =
        (p : ℝ) * ∑ y : ZMod p, (Matrix.vecMul (ν - unif) (C ^ k) y) ^ 2 := by
      unfold chiSqDist
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy := congrFun hlin y
      dsimp only [Pi.sub_apply, unif] at hy
      rw [hy]
    rw [hchi_lhs]
    have hgram := matrix_vecMul_sq_le_trace_gram (C ^ k) (ν - unif)
    have hchi_rhs : (p : ℝ) * (Matrix.trace (gramMat (C ^ k)) * ∑ x : ZMod p, ((ν - unif) x) ^ 2) =
        Matrix.trace (gramMat (C ^ k)) * chiSqDist p ν := by
      unfold chiSqDist
      dsimp only [Pi.sub_apply, unif]
      ring
    exact (mul_le_mul_of_nonneg_left hgram hp_pos.le).trans_eq hchi_rhs
  refine ⟨fun m => hsum_m m μ hsum, hstep μ hsum, ?_⟩
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Nat.mul_succ, pow_add, ← Matrix.vecMul_vecMul]
      have hsub := hstep (Matrix.vecMul μ (P ^ (k * t))) (hsum_m (k * t) μ hsum)
      have htr_nn : 0 ≤ Matrix.trace (gramMat (C ^ k)) := by
        unfold gramMat Matrix.trace
        refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => ?_
        dsimp only [Matrix.transpose_apply]
        exact mul_self_nonneg _
      calc chiSqDist p (Matrix.vecMul (Matrix.vecMul μ (P ^ (k * t))) (P ^ k))
          ≤ Matrix.trace (gramMat (C ^ k)) * chiSqDist p (Matrix.vecMul μ (P ^ (k * t))) := hsub
        _ ≤ Matrix.trace (gramMat (C ^ k)) *
              ((Matrix.trace (gramMat (C ^ k))) ^ t * chiSqDist p μ) :=
            mul_le_mul_of_nonneg_left ih htr_nn
        _ = (Matrix.trace (gramMat (C ^ k))) ^ (t + 1) * chiSqDist p μ := by
            rw [pow_succ']; ring

private theorem sum_Icc_one_two_pow_sub_real (L : ℕ) :
    (∑ v ∈ Finset.Icc 1 L, ((2 ^ (L - v) : ℕ) : ℝ)) = (2 : ℝ) ^ L - 1 := by
  have hbij : Finset.Icc 1 L = (Finset.range L).image (fun k => L - k) := by
    ext v
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, hL⟩
      exact ⟨L - v, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  have hinj : Set.InjOn (fun k => L - k) (Finset.range L : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    dsimp only at hab
    omega
  rw [hbij, Finset.sum_image hinj]
  have hsimp : (∑ k ∈ Finset.range L, ((2 ^ (L - (L - k)) : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range L, (2 : ℝ) ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkL : k < L := Finset.mem_range.mp hk
    rw [Nat.sub_sub_self hkL.le]
    push_cast
    rfl
  rw [hsimp]
  have hgeom : ∀ n : ℕ, (∑ k ∈ Finset.range n, (2 : ℝ) ^ k) = (2 : ℝ) ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  exact hgeom L

/-- Double stochasticity and nonnegativity of `syrModMatR p 3 L` for every prime `p ≥ 5` coprime to `6`. -/
theorem syrModMatR_doublyStochastic {p L : ℕ} [Fact p.Prime] (_hp5 : 5 ≤ p) (hL : 0 < L)
    (hc3 : Nat.Coprime 3 p) (hc2 : Nat.Coprime 2 p) :
    IsDoublyStochastic (syrModMatR p 3 L) ∧
      ∀ x y : ZMod p, 0 ≤ syrModMatR p 3 L x y := by
  have h2L_gt : 1 < 2 ^ L := Nat.one_lt_pow hL.ne' (by decide)
  have hden_ne : ((2 ^ L - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ L - 1 ≠ 0)
  have hnum : ((2 ^ L - 1 : ℕ) : ℝ) = (2 : ℝ) ^ L - 1 := by
    rw [Nat.cast_sub h2L_gt.le]
    push_cast
    rfl
  have hsum_w :
      (∑ v ∈ Finset.Icc 1 L, ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) = 1 := by
    rw [← Finset.sum_div, sum_Icc_one_two_pow_sub_real L, ← hnum, div_self hden_ne]
  have hrow : ∀ x : ZMod p, ∑ y : ZMod p, syrModMatR p 3 L x y = 1 := by
    intro x
    unfold syrModMatR
    simp only [Matrix.of_apply]
    rw [Finset.sum_comm]
    have heq :
        (∑ v ∈ Finset.Icc 1 L, ∑ y : ZMod p,
          if (((3 : ℕ) : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v = y then
            ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)
          else 0) =
          ∑ v ∈ Finset.Icc 1 L, ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp
    rw [heq, hsum_w]
  have hcol : ∀ y : ZMod p, ∑ x : ZMod p, syrModMatR p 3 L x y = 1 := by
    intro y
    have hu3 : IsUnit ((3 : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime 3 p).mpr hc3
    have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hc2
    have h3m : ((3 : ℕ) : ZMod p) * ((3 : ℕ) : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu3
    have h3i : ((3 : ℕ) : ZMod p)⁻¹ * ((3 : ℕ) : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hu3
    have h2m : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
    have h2i : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hu2
    unfold syrModMatR
    simp only [Matrix.of_apply]
    rw [Finset.sum_comm]
    have heq :
        (∑ v ∈ Finset.Icc 1 L, ∑ x : ZMod p,
          if (((3 : ℕ) : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v = y then
            ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)
          else 0) =
          ∑ v ∈ Finset.Icc 1 L, ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      let ev : ZMod p ≃ ZMod p :=
        { toFun := fun x => (((3 : ℕ) : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v
          invFun := fun z => (z * (2 : ZMod p) ^ v - 1) * ((3 : ℕ) : ZMod p)⁻¹
          left_inv := fun x => by
            have h2p : (2 : ZMod p)⁻¹ ^ v * (2 : ZMod p) ^ v = 1 := by
              rw [← mul_pow, h2i, one_pow]
            calc ((((3 : ℕ) : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v * (2 : ZMod p) ^ v - 1) *
                    ((3 : ℕ) : ZMod p)⁻¹
                = ((((3 : ℕ) : ZMod p) * x + 1) * ((2 : ZMod p)⁻¹ ^ v * (2 : ZMod p) ^ v) - 1) *
                    ((3 : ℕ) : ZMod p)⁻¹ := by ring
              _ = (((3 : ℕ) : ZMod p) * x) * ((3 : ℕ) : ZMod p)⁻¹ := by rw [h2p]; ring
              _ = x * (((3 : ℕ) : ZMod p)⁻¹ * ((3 : ℕ) : ZMod p)) := by ring
              _ = x := by rw [h3i, mul_one]
          right_inv := fun z => by
            have h2p : (2 : ZMod p) ^ v * (2 : ZMod p)⁻¹ ^ v = 1 := by
              rw [← mul_pow, h2m, one_pow]
            calc (((3 : ℕ) : ZMod p) * ((z * (2 : ZMod p) ^ v - 1) * ((3 : ℕ) : ZMod p)⁻¹) + 1) *
                    (2 : ZMod p)⁻¹ ^ v
                = (((3 : ℕ) : ZMod p) * ((3 : ℕ) : ZMod p)⁻¹ * (z * (2 : ZMod p) ^ v - 1) + 1) *
                    (2 : ZMod p)⁻¹ ^ v := by ring
              _ = (z * (2 : ZMod p) ^ v) * (2 : ZMod p)⁻¹ ^ v := by rw [h3m]; ring
              _ = z * ((2 : ZMod p) ^ v * (2 : ZMod p)⁻¹ ^ v) := by ring
              _ = z := by rw [h2p, mul_one] }
      have hsw := Fintype.sum_equiv ev
        (fun x => if (((3 : ℕ) : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v = y then
            ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)
          else 0)
        (fun z => if z = y then ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0)
        (fun _ => rfl)
      rw [hsw]
      simp
    rw [heq, hsum_w]
  refine ⟨⟨hrow, hcol⟩, ?_⟩
  intro x y
  unfold syrModMatR
  simp only [Matrix.of_apply]
  refine Finset.sum_nonneg fun v _ => ?_
  split_ifs <;> positivity

/-- Exact equivalence between `syrAdj p` (`(K_p^*)`) and right-multiplication by `syrModMatR p 3 (syrOrder p)`. -/
theorem syrAdj_eq_vecMul_syrModMatR {p : ℕ} (hm : Nat.Coprime p 6) [NeZero p] (μ : ZMod p → ℝ) :
    syrAdj p μ = Matrix.vecMul μ (syrModMatR p 3 (syrOrder p)) ∧
    ∀ t : ℕ, syrAdjIter p t μ = Matrix.vecMul μ (syrModMatR p 3 (syrOrder p) ^ t) := by
  have h1 : ∀ ν : ZMod p → ℝ, syrAdj p ν = Matrix.vecMul ν (syrModMatR p 3 (syrOrder p)) := by
    intro ν
    funext x
    rw [syrAdj_eq_modSyrPush hm ν x]
    unfold modSyrPush modSyrBranch Matrix.vecMul syrModMatR
    simp only [dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    have hd : 0 < syrOrder p := syrOrder_pos hm
    have hbij :
        (∑ r : Fin (modSyrPeriod p),
            if (2 : ZMod p)⁻¹ ^ (r.val + 1) * (3 * y + 1) = x then
              geomWeight (modSyrPeriod p) r
            else 0) =
          ∑ v ∈ Finset.Icc 1 (syrOrder p),
            if ((3 : ZMod p) * y + 1) * (2 : ZMod p)⁻¹ ^ v = x then
              ((2 ^ (syrOrder p - v) : ℕ) : ℝ) / ((2 ^ syrOrder p - 1 : ℕ) : ℝ)
            else 0 := by
      refine Finset.sum_bij (fun (r : Fin (modSyrPeriod p)) _ => r.val + 1) ?_ ?_ ?_ ?_
      · intro r _
        have hr : r.val < syrOrder p := r.isLt
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro r₁ _ r₂ _ heq
        exact Fin.ext (by omega)
      · intro v hv
        have hv' := Finset.mem_Icc.mp hv
        refine ⟨⟨v - 1, by change v - 1 < syrOrder p; omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only; omega
      · intro r _
        dsimp only [geomWeight]
        have hmul : (2 : ZMod p)⁻¹ ^ (r.val + 1) * (3 * y + 1) =
            ((3 : ZMod p) * y + 1) * (2 : ZMod p)⁻¹ ^ (r.val + 1) := by ring
        rw [hmul]
        congr 1
        · change ((2 ^ (syrOrder p - 1 - r.val) : ℕ) : ℝ) / ((2 ^ syrOrder p - 1 : ℕ) : ℝ) =
            ((2 ^ (syrOrder p - (r.val + 1)) : ℕ) : ℝ) / ((2 ^ syrOrder p - 1 : ℕ) : ℝ)
          rw [show syrOrder p - 1 - r.val = syrOrder p - (r.val + 1) by omega]
    exact hbij
  refine ⟨h1 μ, ?_⟩
  intro t
  induction t with
  | zero => simp [syrAdjIter]
  | succ t ih =>
      simp only [syrAdjIter]
      rw [h1, ih, pow_succ, Matrix.vecMul_vecMul]

/-! ### Exact Scaled Integer Gram Trace Verification (`p = 5, 7, 11`) -/

private def syrEntryNat (p a inv2 L x y : ℕ) : ℕ :=
  (List.range L).foldl (fun acc v0 =>
    let v := v0 + 1
    if ((a * x + 1) * inv2 ^ v) % p = y then acc + 2 ^ (L - v) else acc) 0

private def centMatList (p a inv2 L : ℕ) : List (List ℤ) :=
  let den : ℤ := (2 ^ L - 1 : ℕ)
  (List.range p).map fun x =>
    (List.range p).map fun y =>
      (p : ℤ) * (syrEntryNat p a inv2 L x y : ℕ) - den

private def dotList : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => x * y + dotList xs ys
  | _, _ => 0

private def transposeList : List (List ℤ) → List (List ℤ)
  | [] => []
  | r :: rs =>
      match rs with
      | [] => r.map (fun x => [x])
      | _ => List.zipWith List.cons r (transposeList rs)

private def matMulList (A B : List (List ℤ)) : List (List ℤ) :=
  let BT := transposeList B
  A.map fun row => BT.map fun col => dotList row col

private def rowSumSqList (row : List ℤ) : ℤ :=
  row.foldl (fun s x => s + x * x) 0

private def gramTraceList (A : List (List ℤ)) : ℤ :=
  A.foldl (fun acc row => row.foldl (fun s x => s + x * x) acc) 0

private theorem gramTraceList_eq_sum_rows (A : List (List ℤ)) :
    gramTraceList A = (A.map rowSumSqList).sum := by
  have hfold : ∀ (init : ℤ) (xs : List (List ℤ)),
      xs.foldl (fun acc row => row.foldl (fun s x => s + x * x) acc) init =
        init + (xs.map rowSumSqList).sum := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons r rs ih =>
        have hrow : ∀ (s0 : ℤ) (l : List ℤ),
            l.foldl (fun s x => s + x * x) s0 = s0 + l.foldl (fun s x => s + x * x) 0 := by
          intro s0 l
          induction l generalizing s0 with
          | nil => simp
          | cons y ys ihy =>
              simp only [List.foldl_cons, zero_add]
              rw [ihy (s0 + y * y), ihy (y * y)]
              ring
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih, hrow]
        dsimp only [rowSumSqList]
        ring
  simpa [gramTraceList] using hfold 0 A

private theorem syrEntryNat_eq_sum_Icc (p a inv2 L x y : ℕ) :
    syrEntryNat p a inv2 L x y =
      ∑ v ∈ Finset.Icc 1 L,
        if ((a * x + 1) * inv2 ^ v) % p = y then 2 ^ (L - v) else 0 := by
  have hfold : ∀ (init : ℕ) (xs : List ℕ),
      xs.foldl (fun acc v0 =>
        let v := v0 + 1
        if ((a * x + 1) * inv2 ^ v) % p = y then acc + 2 ^ (L - v) else acc) init =
        init + (xs.map (fun v0 =>
          if ((a * x + 1) * inv2 ^ (v0 + 1)) % p = y then 2 ^ (L - (v0 + 1)) else 0)).sum := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons v0 vs ih =>
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        split_ifs with h
        · rw [ih (init + 2 ^ (L - (v0 + 1)))]; ring
        · rw [ih init]; ring
  unfold syrEntryNat
  rw [hfold, zero_add]
  have hrange : ∀ n : ℕ, ∀ f : ℕ → ℕ, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp
  rw [hrange]
  refine Finset.sum_bij (fun v0 _ => v0 + 1) ?_ ?_ ?_ ?_
  · intro v0 hv0
    have := Finset.mem_range.mp hv0
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro _ _ _ _ heq; omega
  · intro v hv
    have := Finset.mem_Icc.mp hv
    exact ⟨v - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

private def MatMatchesList (p : ℕ) [NeZero p] (M : Matrix (ZMod p) (ZMod p) ℝ) (c : ℝ)
    (L : List (List ℤ)) : Prop :=
  L.length = p ∧ (∀ r ∈ L, r.length = p) ∧
    ∀ x y : Fin p, M (x.val : ZMod p) (y.val : ZMod p) = c * (((L.getD x.val []).getD y.val 0 : ℤ) : ℝ)

private theorem list_getD_cons_zero_dp {α : Type*} (a : α) (xs : List α) (d : α) :
    (a :: xs).getD 0 d = a := rfl

private theorem list_getD_cons_succ_dp {α : Type*} (a : α) (xs : List α) (r : ℕ) (d : α) :
    (a :: xs).getD (r + 1) d = xs.getD r d := rfl

private theorem list_getD_map_lt {α β : Type*} (l : List α) (f : α → β) (dα : α) (dβ : β)
    (i : ℕ) (hi : i < l.length) :
    (l.map f).getD i dβ = f (l.getD i dα) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
      cases i with
      | zero => rfl
      | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

private theorem centMatList_matches_syrCenteredR {p inv2 L : ℕ} [Fact p.Prime]
    (hL : 0 < L) (hinv2 : (2 * inv2) % p = 1) :
    MatMatchesList p (syrCenteredR p 3 L)
      (1 / ((p : ℝ) * ((2 ^ L - 1 : ℕ) : ℝ))) (centMatList p 3 inv2 L) := by
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have h2L_gt : 1 < 2 ^ L := Nat.one_lt_pow hL.ne' (by decide)
  have hden_ne : ((2 ^ L - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ L - 1 ≠ 0)
  have hinv_zmod : (2 : ZMod p)⁻¹ = (inv2 : ZMod p) := by
    have hmul : (2 : ZMod p) * (inv2 : ZMod p) = 1 := by
      have hcast : ((2 * inv2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [← ZMod.natCast_mod (2 * inv2) p, hinv2]
      simpa [Nat.cast_mul] using hcast
    have hcop2 : Nat.Coprime 2 p := by
      refine Nat.coprime_of_dvd fun q hqp hq2 hqd => ?_
      have hrem : 2 * inv2 = p * (2 * inv2 / p) + 1 := by
        have hdm := Nat.div_add_mod (2 * inv2) p
        rw [hinv2] at hdm
        exact hdm.symm
      have hq_prod : q ∣ p * (2 * inv2 / p) := dvd_mul_of_dvd_left hqd (2 * inv2 / p)
      have hq_lhs : q ∣ p * (2 * inv2 / p) + 1 := by
        rw [← hrem]
        exact dvd_mul_of_dvd_left hq2 inv2
      have hq1 : q ∣ 1 := (Nat.dvd_add_right hq_prod).mp hq_lhs
      exact Nat.Prime.not_dvd_one hqp hq1
    have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hcop2
    have hi : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := ZMod.inv_mul_of_unit 2 hu2
    calc (2 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ * ((2 : ZMod p) * (inv2 : ZMod p)) := by rw [hmul, mul_one]
      _ = ((2 : ZMod p)⁻¹ * (2 : ZMod p)) * (inv2 : ZMod p) := by ring
      _ = (inv2 : ZMod p) := by rw [hi, one_mul]
  have hlen : (centMatList p 3 inv2 L).length = p := by
    simp [centMatList]
  have hrows : ∀ r ∈ centMatList p 3 inv2 L, r.length = p := by
    intro r hr
    simp only [centMatList, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨x, _, rfl⟩
    simp
  refine ⟨hlen, hrows, ?_⟩
  intro x y
  unfold syrCenteredR syrModMatR
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  have hrow_x := list_getD_map_lt (List.range p)
    (fun x' => (List.range p).map fun y' =>
      (p : ℤ) * (syrEntryNat p 3 inv2 L x' y' : ℕ) - (2 ^ L - 1 : ℕ))
    0 [] x.val (by simp [x.isLt])
  have hrange_x : (List.range p).getD x.val 0 = x.val := by
    simp [List.getD_eq_getElem?_getD, x.isLt]
  have hcol_y : ((centMatList p 3 inv2 L).getD x.val []).getD y.val 0 =
      (p : ℤ) * (syrEntryNat p 3 inv2 L x.val y.val : ℕ) - (2 ^ L - 1 : ℕ) := by
    dsimp only [centMatList]
    rw [hrow_x, hrange_x]
    have hy' := list_getD_map_lt (List.range p)
      (fun y' => (p : ℤ) * (syrEntryNat p 3 inv2 L x.val y' : ℕ) - (2 ^ L - 1 : ℕ))
      0 0 y.val (by simp [y.isLt])
    have hy_val : (List.range p).getD y.val 0 = y.val := by
      simp [List.getD_eq_getElem?_getD, y.isLt]
    rw [hy', hy_val]
  rw [hcol_y]
  have hentry :
      (∑ v ∈ Finset.Icc 1 L,
          if (((3 : ZMod p) * (x.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y.val : ZMod p)) then
            ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)
          else 0) =
        ((syrEntryNat p 3 inv2 L x.val y.val : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by
    rw [syrEntryNat_eq_sum_Icc, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hcond :
        ((((3 : ZMod p) * (x.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y.val : ZMod p))) ↔
          (((3 * x.val + 1) * inv2 ^ v) % p = y.val) := by
      rw [hinv_zmod]
      have hcast :
          ((3 : ZMod p) * (x.val : ZMod p) + 1) * (inv2 : ZMod p) ^ v =
            (((3 * x.val + 1) * inv2 ^ v % p : ℕ) : ZMod p) := by
        rw [ZMod.natCast_mod]
        push_cast
        rfl
      rw [hcast]
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos), ZMod.val_natCast_of_lt y.isLt] at hv
      · intro h
        rw [h]
    by_cases hc : ((3 * x.val + 1) * inv2 ^ v) % p = y.val
    · have hc' : ((3 : ZMod p) * (x.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y.val : ZMod p) :=
        hcond.mpr hc
      simp only [hc, hc', ↓reduceIte]
    · have hc' : ¬ (((3 : ZMod p) * (x.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y.val : ZMod p)) :=
        fun h => hc (hcond.mp h)
      simp only [hc, hc', ↓reduceIte, Nat.cast_zero, zero_div]
  have hentry' :
      (∑ v ∈ Finset.Icc 1 L,
          if (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y.val : ZMod p) then
            ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)
          else 0) =
        ((syrEntryNat p 3 inv2 L x.val y.val : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_ofNat] using hentry
  rw [hentry']
  rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
  field_simp [hp_ne, hden_ne]

private theorem list_mem_zipWith {α β γ : Type*} {f : α → β → γ} {l₁ : List α} {l₂ : List β}
    {z : γ} (hz : z ∈ List.zipWith f l₁ l₂) : ∃ a b, a ∈ l₁ ∧ b ∈ l₂ ∧ f a b = z := by
  induction l₁ generalizing l₂ with
  | nil => simp at hz
  | cons a l₁ ih =>
      cases l₂ with
      | nil => simp at hz
      | cons b l₂ =>
          simp only [List.zipWith_cons_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact ⟨a, b, by simp, by simp, rfl⟩
          · rcases ih hz with ⟨a', b', ha', hb', hfab⟩
            exact ⟨a', b', by simp [ha'], by simp [hb'], hfab⟩

private theorem dotList_eq_sum (a b : List ℤ) (p : ℕ) (ha : a.length = p) (hb : b.length = p) :
    dotList a b = ∑ k ∈ Finset.range p, a.getD k 0 * b.getD k 0 := by
  induction p generalizing a b with
  | zero =>
      cases a <;> cases b <;> simp_all [dotList]
  | succ p ih =>
      cases a with
      | nil => simp at ha
      | cons a0 as =>
          cases b with
          | nil => simp at hb
          | cons b0 bs =>
              simp only [dotList, List.length_cons, Nat.add_right_cancel_iff] at ha hb ⊢
              rw [Finset.sum_range_succ', list_getD_cons_zero_dp a0 as 0,
                list_getD_cons_zero_dp b0 bs 0]
              have hrest :
                  (∑ k ∈ Finset.range p, (a0 :: as).getD (k + 1) 0 * (b0 :: bs).getD (k + 1) 0) =
                    ∑ k ∈ Finset.range p, as.getD k 0 * bs.getD k 0 := by
                refine Finset.sum_congr rfl fun k _ => rfl
              rw [hrest, ← ih as bs ha hb]
              ring

private theorem transposeList_spec (B : List (List ℤ)) (p : ℕ) (hBp : B.length = p)
    (hBrows : ∀ r ∈ B, r.length = p) (hp : 0 < p) :
    (transposeList B).length = p ∧ (∀ c ∈ transposeList B, c.length = p) ∧
      ∀ k j : Fin p, ((transposeList B).getD j.val []).getD k.val 0 = (B.getD k.val []).getD j.val 0 := by
  have hgen : ∀ (m : ℕ) (L : List (List ℤ)), 0 < L.length → (∀ r ∈ L, r.length = m) →
      (transposeList L).length = m ∧ (∀ c ∈ transposeList L, c.length = L.length) ∧
        ∀ (k : Fin L.length) (j : Fin m),
          ((transposeList L).getD j.val []).getD k.val 0 = (L.getD k.val []).getD j.val 0 := by
    intro m L hLpos hLrows
    induction L with
    | nil => simp at hLpos
    | cons r rs ih =>
        cases rs with
        | nil =>
            have hrlen : r.length = m := hLrows r (by simp)
            refine ⟨by simp [transposeList, hrlen], ?_, ?_⟩
            · intro c hc
              simp only [transposeList, List.mem_map] at hc
              rcases hc with ⟨x, _, rfl⟩
              simp
            · intro k j
              have hk0 : k.val = 0 := by
                have := k.isLt; simp only [List.length_singleton] at this; omega
              have hget := list_getD_map_lt r (fun x => [x]) 0 [] j.val
                (by rw [hrlen]; exact j.isLt)
              simp only [transposeList, hk0, list_getD_cons_zero_dp]
              rw [hget]
              rfl
        | cons r2 rs' =>
            have hrlen : r.length = m := hLrows r (by simp)
            have hrest_pos : 0 < (r2 :: rs').length := by simp
            have hrest_rows : ∀ row ∈ r2 :: rs', row.length = m := fun row h => hLrows row (by simp [h])
            rcases ih hrest_pos hrest_rows with ⟨ht_len, ht_cols, ht_get⟩
            have hdef : transposeList (r :: r2 :: rs') =
                List.zipWith List.cons r (transposeList (r2 :: rs')) := rfl
            rw [hdef]
            refine ⟨?_, ?_, ?_⟩
            · rw [List.length_zipWith, hrlen, ht_len, min_self]
            · intro c hc
              rcases list_mem_zipWith hc with ⟨x, cx, _, hcx, rfl⟩
              simp [ht_cols cx hcx]
            · intro k j
              have hget_zw :
                  ((List.zipWith List.cons r (transposeList (r2 :: rs'))).getD j.val []) =
                    r.getD j.val 0 :: (transposeList (r2 :: rs')).getD j.val [] := by
                have hj1 : j.val < r.length := by rw [hrlen]; exact j.isLt
                have hj2 : j.val < (transposeList (r2 :: rs')).length := by rw [ht_len]; exact j.isLt
                simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
                rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2]
                simp
              rw [hget_zw]
              cases hk : k.val with
              | zero => rfl
              | succ k' =>
                  have hk'_lt : k' < (r2 :: rs').length := by
                    have hlen_succ : (r :: r2 :: rs').length = (r2 :: rs').length + 1 := rfl
                    have hklt : k.val < (r2 :: rs').length + 1 := hlen_succ ▸ k.isLt
                    rw [hk] at hklt
                    exact Nat.lt_of_succ_lt_succ hklt
                  exact ht_get ⟨k', hk'_lt⟩ j
  have h1 := hgen p B (by rw [hBp]; exact hp) hBrows
  refine ⟨h1.1, ?_, ?_⟩
  · intro c hc; rw [← hBp]; exact h1.2.1 c hc
  · intro k j
    exact h1.2.2 ⟨k.val, by rw [hBp]; exact k.isLt⟩ j

private theorem matMulList_matches {p : ℕ} [NeZero p] {A B : Matrix (ZMod p) (ZMod p) ℝ}
    {c₁ c₂ : ℝ} {LA LB : List (List ℤ)} (hA : MatMatchesList p A c₁ LA)
    (hB : MatMatchesList p B c₂ LB) :
    MatMatchesList p (A * B) (c₁ * c₂) (matMulList LA LB) := by
  have hp : 0 < p := Nat.pos_of_neZero p
  rcases hA with ⟨hLA_len, hLA_rows, hLA_get⟩
  rcases hB with ⟨hLB_len, hLB_rows, hLB_get⟩
  rcases transposeList_spec LB p hLB_len hLB_rows hp with ⟨hBT_len, hBT_cols, hBT_get⟩
  have hlen : (matMulList LA LB).length = p := by
    simp [matMulList, hLA_len]
  have hrows : ∀ r ∈ matMulList LA LB, r.length = p := by
    intro r hr
    simp only [matMulList, List.mem_map] at hr
    rcases hr with ⟨row, _, rfl⟩
    simp [hBT_len]
  refine ⟨hlen, hrows, ?_⟩
  intro x y
  have hrow_x :
      ((matMulList LA LB).getD x.val []).getD y.val 0 =
        dotList (LA.getD x.val []) ((transposeList LB).getD y.val []) := by
    unfold matMulList
    have hx := list_getD_map_lt LA (fun row => (transposeList LB).map (dotList row)) [] [] x.val
      (hLA_len ▸ x.isLt)
    have hy := list_getD_map_lt (transposeList LB) (dotList (LA.getD x.val [])) [] 0 y.val
      (hBT_len ▸ y.isLt)
    rw [hx, hy]
  rw [hrow_x]
  have hxrow_len : (LA.getD x.val []).length = p := by
    have hmem : LA.getD x.val [] ∈ LA := by
      simp [List.getD_eq_getElem?_getD, hLA_len, x.isLt, List.getElem_mem]
    exact hLA_rows _ hmem
  have hycol_len : ((transposeList LB).getD y.val []).length = p := by
    have hmem : (transposeList LB).getD y.val [] ∈ transposeList LB := by
      simp [List.getD_eq_getElem?_getD, hBT_len, y.isLt, List.getElem_mem]
    exact hBT_cols _ hmem
  rw [dotList_eq_sum _ _ p hxrow_len hycol_len, Matrix.mul_apply]
  let e : Fin p ≃ ZMod p := finZModEquivLoc p
  rw [← Fintype.sum_equiv e
    (fun k : Fin p => A (x.val : ZMod p) (k.val : ZMod p) * B (k.val : ZMod p) (y.val : ZMod p))
    (fun z : ZMod p => A (x.val : ZMod p) z * B z (y.val : ZMod p))
    (fun k => rfl)]
  rw [Fin.sum_univ_eq_sum_range (n := p)
    (fun k => A (x.val : ZMod p) (k : ZMod p) * B (k : ZMod p) (y.val : ZMod p))]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_lt : k < p := Finset.mem_range.mp hk
  have hAk := hLA_get x ⟨k, hk_lt⟩
  have hBk := hLB_get ⟨k, hk_lt⟩ y
  have hBTk := hBT_get ⟨k, hk_lt⟩ y
  dsimp only at hAk hBk hBTk
  rw [hAk, hBk, ← hBTk]
  ring

private theorem trace_gramMat_of_matMatchesList {p : ℕ} [NeZero p]
    {M : Matrix (ZMod p) (ZMod p) ℝ} {c : ℝ} {L : List (List ℤ)}
    (hM : MatMatchesList p M c L) :
    Matrix.trace (gramMat M) = c ^ 2 * ((gramTraceList L : ℤ) : ℝ) := by
  rcases hM with ⟨hL_len, hL_rows, hL_get⟩
  unfold gramMat Matrix.trace
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  rw [Finset.sum_comm]
  let e : Fin p ≃ ZMod p := finZModEquivLoc p
  have he : ∀ (f : ZMod p → ℝ), ∑ z : ZMod p, f z = ∑ i : Fin p, f (i.val : ZMod p) := fun f =>
    (Fintype.sum_equiv e.symm f (fun i => f (i.val : ZMod p)) fun z => by
      have hz : ((e.symm z).val : ZMod p) = z := ZMod.natCast_zmod_val z
      rw [hz])
  rw [he]
  have hsum :
      (∑ i : Fin p, ∑ y : ZMod p, (M (i.val : ZMod p) y) ^ 2) =
        c ^ 2 * ∑ i : Fin p, ∑ j : Fin p, (((L.getD i.val []).getD j.val 0 : ℤ) : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hL_get i j, mul_pow]
  rw [hsum]
  congr 1
  have hgram_eq :
      gramTraceList L =
        ∑ i : Fin p, ∑ j : Fin p, ((L.getD i.val []).getD j.val 0) ^ 2 := by
    rw [gramTraceList_eq_sum_rows]
    have hmap : ∀ (m : ℕ) (xs : List (List ℤ)), xs.length = m → (∀ r ∈ xs, r.length = p) →
        (xs.map rowSumSqList).sum =
          ∑ i : Fin m, ∑ j : Fin p, ((xs.getD i.val []).getD j.val 0) ^ 2 := by
      intro m xs hm hxs
      induction xs generalizing m with
      | nil =>
          subst hm
          simp
      | cons r rs ih =>
          cases m with
          | zero => simp at hm
          | succ m' =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hm
              rw [List.map_cons, List.sum_cons, Fin.sum_univ_succ]
              have hr_sq : rowSumSqList r = ∑ j : Fin p, (r.getD j.val 0) ^ 2 := by
                have hrp : r.length = p := hxs r (by simp)
                have hs : ∀ (k : ℕ) (l : List ℤ) (init : ℤ), l.length = k →
                    l.foldl (fun s x => s + x * x) init =
                      init + ∑ j : Fin k, (l.getD j.val 0) ^ 2 := by
                  intro k l init hl
                  induction l generalizing k init with
                  | nil => subst hl; simp
                  | cons y ys ihl =>
                      cases k with
                      | zero => simp at hl
                      | succ k' =>
                          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
                          simp only [List.foldl_cons, Fin.sum_univ_succ, Fin.val_zero,
                            list_getD_cons_zero_dp]
                          rw [ihl k' (init + y * y) hl]
                          have : (∑ x : Fin k', ((y :: ys).getD x.succ.val 0) ^ 2) =
                              ∑ x : Fin k', (ys.getD x.val 0) ^ 2 := rfl
                          rw [this]; ring
                simpa [rowSumSqList] using hs p r 0 hrp
              rw [hr_sq, ih m' hm (fun row hrow => hxs row (by simp [hrow]))]
              rfl
    exact hmap p L hL_len hL_rows
  rw [hgram_eq]
  push_cast
  rfl

private def c11Lit : List (List ℤ) :=
  [[-1023, -1012, -1001, 1793, -979, -847, 4609, 385, -935, -319, -671],
   [-1023, 1793, 4609, -319, -1012, -979, 385, -671, -1001, -847, -935],
   [-1023, -935, -847, -1001, -671, 385, -979, -1012, -319, 4609, 1793],
   [-1023, -671, -319, -935, 385, 4609, -847, -979, 1793, -1001, -1012],
   [-1023, 4609, -1012, 385, -1001, -935, 1793, -319, -979, -671, -847],
   [-1023, -319, 385, -847, 1793, -1012, -671, -935, 4609, -979, -1001],
   [-1023, 385, 1793, -671, 4609, -1001, -319, -847, -1012, -935, -979],
   [10230, -1023, -1023, -1023, -1023, -1023, -1023, -1023, -1023, -1023, -1023],
   [-1023, -979, -935, -1012, -847, -319, -1001, 4609, -671, 1793, 385],
   [-1023, -1001, -979, 4609, -935, -671, -1012, 1793, -847, 385, -319],
   [-1023, -847, -671, -979, -319, 1793, -935, -1001, 385, -1012, 4609]]

private def c11SqLit : List (List ℤ) :=
  [[4332405, -2104795, 6807097, -5199007, 25002230, 5810057, -6808307, -7860281, -1860617, -9562267, -8556515],
   [-7550763, -742819, 9902398, -7829305, -371833, 864545, -6127319, -9546779, -5076071, 21159149, 5318797],
   [-11388036, -7554635, -7558507, 21165925, -4595459, -680867, -9533227, 8788109, 1825769, -371591, 9902519],
   [-11016687, 1841257, -649891, -8049767, 6250981, -7798571, -4835281, 6063431, 22033253, 1236862, -5075587],
   [-3589707, 9035917, 29336087, -4394357, 6807097, -2603315, -1237951, -7705522, -6562435, -9546779, -9539035],
   [-10521555, 7272221, -5632187, -6568243, -7674667, -4209106, -2119799, 22648417, -7798571, 13490411, 1113079],
   [-9531291, 25561129, -742819, -1748450, -5818043, -4828505, 7024655, -6568243, -8046379, 6804193, -2106247],
   [-11511819, -11388036, -11264253, 20176629, -11016687, -9531291, 51865077, 4332405, -10521555, -3589707, -7550763],
   [51865077, -9533227, -9535163, 4827053, -8053639, -6096343, -10522523, -1361855, -4843025, -5941705, -804650],
   [20176629, -8541995, -6562435, -2847251, -1860617, 22884367, -10026907, -6189271, 7666802, -8602979, -6096343],
   [-11264253, -3845017, -4100327, -9533227, 1330637, 6189029, -7678418, -2600411, 13182829, -5075587, 23394745]]

private def c11SqTLit : List (List ℤ) :=
  [[4332405, -7550763, -11388036, -11016687, -3589707, -10521555, -9531291, -11511819, 51865077, 20176629, -11264253],
   [-2104795, -742819, -7554635, 1841257, 9035917, 7272221, 25561129, -11388036, -9533227, -8541995, -3845017],
   [6807097, 9902398, -7558507, -649891, 29336087, -5632187, -742819, -11264253, -9535163, -6562435, -4100327],
   [-5199007, -7829305, 21165925, -8049767, -4394357, -6568243, -1748450, 20176629, 4827053, -2847251, -9533227],
   [25002230, -371833, -4595459, 6250981, 6807097, -7674667, -5818043, -11016687, -8053639, -1860617, 1330637],
   [5810057, 864545, -680867, -7798571, -2603315, -4209106, -4828505, -9531291, -6096343, 22884367, 6189029],
   [-6808307, -6127319, -9533227, -4835281, -1237951, -2119799, 7024655, 51865077, -10522523, -10026907, -7678418],
   [-7860281, -9546779, 8788109, 6063431, -7705522, 22648417, -6568243, 4332405, -1361855, -6189271, -2600411],
   [-1860617, -5076071, 1825769, 22033253, -6562435, -7798571, -8046379, -10521555, -4843025, 7666802, 13182829],
   [-9562267, 21159149, -371591, 1236862, -9546779, 13490411, 6804193, -3589707, -5941705, -8602979, -5075587],
   [-8556515, 5318797, 9902519, -5075587, -9539035, 1113079, -2106247, -7550763, -804650, -6096343, 23394745]]

private def c11Q0 : List ℤ := [-174137126370999, 247420525939235, 870495232911931, -15020324957605, 318520258570481, -182929316148271, -373963463916647, 47903644830118, -348500828556551, -136594275291595, -253194327010097]
private def c11Q1 : List ℤ := [210657701615988, -270555867879979, -144465379202903, -3716532273355, -142710767034451, 675787957007801, -739732289285495, -10553392635797, 265765054940209, -127954079621005, 287477594368987]
private def c11Q2 : List ℤ := [-150387458494647, -316886767207703, -387415049339791, -77892428343983, -183118095635684, -213862773979943, 397975777277639, 318291611156915, 650653360836743, -141604690200875, 104246513931329]
private def c11Q3 : List ℤ := [1295235119221989, -382064804844173, -81416989011259, 399671733324919, -446226310617989, -154520387411093, 192873758628353, -176730915740863, -336627200553622, -200754015419375, -109439987576887]
private def c11Q4 : List ℤ := [-691522918531005, 50600267283940, 312570233152859, 524538997344505, -39063048993287, -163593581637827, -462575026462879, 129280673223053, -182945540777395, 297852474723595, 224857470674441]
private def c11Q5 : List ℤ := [-277499010101775, -410032864199299, -426483638326427, 366808370936249, -498870531163807, 195428121908162, 1228968192173227, -75962821379951, -154520387411093, 93843419461979, -41678851897265]
private def c11Q6 : List ℤ := [-382546309296855, 196823823709513, 160979448510617, -277880583111725, -177040232809715, 236745228545419, -317456423247337, -351038155583401, -106297979095, 691849470765442, 219670030497137]
private def c11Q7 : List ℤ := [-995347453772529, 1422470207253381, -321092195413308, -112664305286445, -375654181033461, -514072340964831, 985541345697513, -174137126370999, 110827614617841, 343922814001437, -369794378728599]
private def c11Q8 : List ℤ := [199112512823499, -291708488500429, 237283852517041, -368121365772523, 1491457257142193, 260932398110285, -232080099703562, -338527921307807, 207521706690595, -676237323235639, -489632528763653]
private def c11Q9 : List ℤ := [483462417462189, -4158077952479, 6253368709577, -283861076508911, 404372318232553, -128900807792933, -393952760192959, 478353598957091, -272805929058025, -34883807607077, -253879244249026]
private def c11Q10 : List ℤ := [482972525444145, -241907953602007, -226708884508337, -151862485351126, -351666666656833, -11014497636769, -285599010967853, 153120804851641, 60738447250393, -109439987576887, 681367708753633]

private def c11QLit : List (List ℤ) :=
  [c11Q0, c11Q1, c11Q2, c11Q3, c11Q4, c11Q5, c11Q6, c11Q7, c11Q8, c11Q9, c11Q10]

private theorem c11_eq_cent : centMatList 11 3 6 10 = c11Lit := by decide
private theorem c11sq_eq_mul : matMulList c11Lit c11Lit = c11SqLit := by decide
private theorem c11sqT_eq : transposeList c11SqLit = c11SqTLit := by decide

private theorem list_eq_of_get_11 {α : Type*}
    (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ : α)
    (h0 : a₀ = b₀) (h1 : a₁ = b₁) (h2 : a₂ = b₂) (h3 : a₃ = b₃) (h4 : a₄ = b₄)
    (h5 : a₅ = b₅) (h6 : a₆ = b₆) (h7 : a₇ = b₇) (h8 : a₈ = b₈) (h9 : a₉ = b₉)
    (h10 : a₁₀ = b₁₀) :
    [a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀] =
      [b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀] := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; rfl

private theorem c11q_eq_mul : matMulList c11SqLit c11SqLit = c11QLit := by
  have r0 : c11SqTLit.map (dotList c11SqLit[0]!) = c11Q0 := by decide
  have r1 : c11SqTLit.map (dotList c11SqLit[1]!) = c11Q1 := by decide
  have r2 : c11SqTLit.map (dotList c11SqLit[2]!) = c11Q2 := by decide
  have r3 : c11SqTLit.map (dotList c11SqLit[3]!) = c11Q3 := by decide
  have r4 : c11SqTLit.map (dotList c11SqLit[4]!) = c11Q4 := by decide
  have r5 : c11SqTLit.map (dotList c11SqLit[5]!) = c11Q5 := by decide
  have r6 : c11SqTLit.map (dotList c11SqLit[6]!) = c11Q6 := by decide
  have r7 : c11SqTLit.map (dotList c11SqLit[7]!) = c11Q7 := by decide
  have r8 : c11SqTLit.map (dotList c11SqLit[8]!) = c11Q8 := by decide
  have r9 : c11SqTLit.map (dotList c11SqLit[9]!) = c11Q9 := by decide
  have r10 : c11SqTLit.map (dotList c11SqLit[10]!) = c11Q10 := by decide
  unfold matMulList
  rw [c11sqT_eq]
  change (c11SqLit.map fun row => c11SqTLit.map (dotList row)) = c11QLit
  simp only [c11SqLit, List.map, c11QLit]
  exact list_eq_of_get_11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10

private theorem c11_gram_eq : gramTraceList c11QLit = 21409237420369305757905163721146 := by
  have s0 : rowSumSqList c11Q0 = 1330808128256988104604317214382 := by decide
  have s1 : rowSumSqList c11Q1 = 1332478841250030748925261367130 := by decide
  have s2 : rowSumSqList c11Q2 = 1072424073750214189894557901354 := by decide
  have s3 : rowSumSqList c11Q3 = 2446999481185069441649100948118 := by decide
  have s4 : rowSumSqList c11Q4 = 1285329623324550123486069130810 := by decide
  have s5 : rowSumSqList c11Q5 = 2399186714579205099776308857094 := by decide
  have s6 : rowSumSqList c11Q6 = 1126521836054598018266406040822 := by decide
  have s7 : rowSumSqList c11Q7 = 4804246950920762779353932437194 := by decide
  have s8 : rowSumSqList c11Q8 = 3517651583386916353532110332574 := by decide
  have s9 : rowSumSqList c11Q9 = 1018617372611787163195366173502 := by decide
  have s10 : rowSumSqList c11Q10 = 1074972815049183735221733318166 := by decide
  rw [gramTraceList_eq_sum_rows]
  simp only [c11QLit, List.map, List.sum_cons, List.sum_nil, add_zero,
    s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
  norm_num

/-- Exact certified Gram traces for `p = 5` (`C_5^2`), `p = 7` (`C_7^2`), and `p = 11` (`C_{11}^4`):
- `Tr(gramMat (syrCenteredR 5 3 4 ^ 2)) = 892 / 2025 < 45 / 100`
- `Tr(gramMat (syrCenteredR 7 3 3 ^ 2)) = 46 / 49 < 94 / 100`
- `Tr(gramMat (syrCenteredR 11 3 10 ^ 4)) = 78083320586765726 / 937785744311804091 < 9 / 100`
plus `syrOrder` equalities `syrOrder 5 = 4`, `syrOrder 7 = 3`, `syrOrder 11 = 10`. -/
theorem syrCent_exact_gram_traces_5_7_11 :
    (syrOrder 5 = 4 ∧ syrOrder 7 = 3 ∧ syrOrder 11 = 10) ∧
    (Matrix.trace (gramMat (syrCenteredR 5 3 4 ^ 2)) = (892 / 2025 : ℝ) ∧
      Matrix.trace (gramMat (syrCenteredR 5 3 4 ^ 2)) < (45 / 100 : ℝ)) ∧
    (Matrix.trace (gramMat (syrCenteredR 7 3 3 ^ 2)) = (46 / 49 : ℝ) ∧
      Matrix.trace (gramMat (syrCenteredR 7 3 3 ^ 2)) < (94 / 100 : ℝ)) ∧
    (Matrix.trace (gramMat (syrCenteredR 11 3 10 ^ 4)) =
        (78083320586765726 / 937785744311804091 : ℝ) ∧
      Matrix.trace (gramMat (syrCenteredR 11 3 10 ^ 4)) < (9 / 100 : ℝ)) := by
  have hord5 : syrOrder 5 = 4 := by
    unfold syrOrder
    refine (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm hn0 => ?_⟩
    have hm' : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm' with rfl | rfl | rfl <;> decide
  have hord7 : syrOrder 7 = 3 := by
    unfold syrOrder
    refine (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm hn0 => ?_⟩
    have hm' : m = 1 ∨ m = 2 := by omega
    rcases hm' with rfl | rfl <;> decide
  have hord11 : syrOrder 11 = 10 := by
    unfold syrOrder
    refine (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm hn0 => ?_⟩
    have hm' : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨
        m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hfact5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hfact7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hfact11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hg5 : Matrix.trace (gramMat (syrCenteredR 5 3 4 ^ 2)) = (892 / 2025 : ℝ) := by
    have hm1 := @centMatList_matches_syrCenteredR 5 3 4 ⟨by decide⟩ (by decide) (by decide)
    have hm2 := matMulList_matches hm1 hm1
    rw [← sq] at hm2
    have htr := trace_gramMat_of_matMatchesList hm2
    have hchk : gramTraceList (matMulList (centMatList 5 3 3 4) (centMatList 5 3 3 4)) = 13937500 := by
      decide
    rw [htr, hchk]
    norm_num
  have hg7 : Matrix.trace (gramMat (syrCenteredR 7 3 3 ^ 2)) = (46 / 49 : ℝ) := by
    have hm1 := @centMatList_matches_syrCenteredR 7 4 3 ⟨by decide⟩ (by decide) (by decide)
    have hm2 := matMulList_matches hm1 hm1
    rw [← sq] at hm2
    have htr := trace_gramMat_of_matMatchesList hm2
    have hchk : gramTraceList (matMulList (centMatList 7 3 4 3) (centMatList 7 3 4 3)) = 5411854 := by
      decide
    rw [htr, hchk]
    norm_num
  have hg11 : Matrix.trace (gramMat (syrCenteredR 11 3 10 ^ 4)) =
      (78083320586765726 / 937785744311804091 : ℝ) := by
    have hm1 := @centMatList_matches_syrCenteredR 11 6 10 ⟨by decide⟩ (by decide) (by decide)
    rw [c11_eq_cent] at hm1
    have hm2 := matMulList_matches hm1 hm1
    rw [← sq, c11sq_eq_mul] at hm2
    have hm4 := matMulList_matches hm2 hm2
    have hpow4 : syrCenteredR 11 3 10 ^ 2 * syrCenteredR 11 3 10 ^ 2 = syrCenteredR 11 3 10 ^ 4 := by
      rw [← pow_add]
    rw [hpow4, c11q_eq_mul] at hm4
    have htr := trace_gramMat_of_matMatchesList hm4
    rw [htr, c11_gram_eq]
    norm_num
  refine ⟨⟨hord5, hord7, hord11⟩,
    ⟨hg5, by rw [hg5]; norm_num⟩,
    ⟨hg7, by rw [hg7]; norm_num⟩,
    ⟨hg11, by rw [hg11]; norm_num⟩⟩

/-- **Unconditional Exponential `χ²`, `TV`, and `D_KL` Mixing on `ZMod 5`, `ZMod 7`, and `ZMod 11`**:
For every probability distribution `μ` on `ZMod p` (`∀ x, 0 ≤ μ x`, `∑ x, μ x = 1`), iterated
pushforward under the Syracuse adjoint `syrAdjIter p · μ` (`(K_p^*)^t μ`) satisfies:
- **`p = 5`**: `χ² ≤ (892/2025)^t χ²_0`, `TV ≤ (1/2) √((892/2025)^t χ²_0)`, `D_KL ≤ (892/2025)^t χ²_0`
- **`p = 7`**: `χ² ≤ (46/49)^t χ²_0`, `TV ≤ (1/2) √((46/49)^t χ²_0)`, `D_KL ≤ (46/49)^t χ²_0`
- **`p = 11`**: `χ² ≤ (9/100)^t χ²_0`, `TV ≤ (1/2) √((9/100)^t χ²_0)`, `D_KL ≤ (9/100)^t χ²_0`
with all three metrics tending geometrically to `0` as `t → ∞`! -/
theorem syr_prime_chiSq_tv_kl_contraction :
    (∀ (μ : ZMod 5 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 5 (syrAdjIter 5 (2 * t) μ) ≤ (892 / 2025 : ℝ) ^ t * chiSqDist 5 μ ∧
        tvDist 5 (syrAdjIter 5 (2 * t) μ) ≤ (1 / 2 : ℝ) * Real.sqrt ((892 / 2025 : ℝ) ^ t * chiSqDist 5 μ) ∧
        klUnifDist 5 (syrAdjIter 5 (2 * t) μ) ≤ (892 / 2025 : ℝ) ^ t * chiSqDist 5 μ) ∧
      Filter.Tendsto (fun t : ℕ => chiSqDist 5 (syrAdjIter 5 (2 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t : ℕ => tvDist 5 (syrAdjIter 5 (2 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t : ℕ => klUnifDist 5 (syrAdjIter 5 (2 * t) μ)) Filter.atTop (nhds 0)) ∧
    (∀ (μ : ZMod 7 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 7 (syrAdjIter 7 (2 * t) μ) ≤ (46 / 49 : ℝ) ^ t * chiSqDist 7 μ ∧
        tvDist 7 (syrAdjIter 7 (2 * t) μ) ≤ (1 / 2 : ℝ) * Real.sqrt ((46 / 49 : ℝ) ^ t * chiSqDist 7 μ) ∧
        klUnifDist 7 (syrAdjIter 7 (2 * t) μ) ≤ (46 / 49 : ℝ) ^ t * chiSqDist 7 μ) ∧
      Filter.Tendsto (fun t : ℕ => chiSqDist 7 (syrAdjIter 7 (2 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t : ℕ => tvDist 7 (syrAdjIter 7 (2 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t : ℕ => klUnifDist 7 (syrAdjIter 7 (2 * t) μ)) Filter.atTop (nhds 0)) ∧
    (∀ (μ : ZMod 11 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 11 (syrAdjIter 11 (4 * t) μ) ≤ (9 / 100 : ℝ) ^ t * chiSqDist 11 μ ∧
        tvDist 11 (syrAdjIter 11 (4 * t) μ) ≤ (1 / 2 : ℝ) * Real.sqrt ((9 / 100 : ℝ) ^ t * chiSqDist 11 μ) ∧
        klUnifDist 11 (syrAdjIter 11 (4 * t) μ) ≤ (9 / 100 : ℝ) ^ t * chiSqDist 11 μ) ∧
      Filter.Tendsto (fun t : ℕ => chiSqDist 11 (syrAdjIter 11 (4 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t : ℕ => tvDist 11 (syrAdjIter 11 (4 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t : ℕ => klUnifDist 11 (syrAdjIter 11 (4 * t) μ)) Filter.atTop (nhds 0)) := by
  have hhelper : ∀ (p L k : ℕ) (ρ : ℝ), [Fact p.Prime] → 5 ≤ p → 0 < L →
      Nat.Coprime p 6 → syrOrder p = L →
      Matrix.trace (gramMat (syrCenteredR p 3 L ^ k)) ≤ ρ → ρ < 1 →
      ∀ (μ : ZMod p → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
        (∀ t : ℕ,
          chiSqDist p (syrAdjIter p (k * t) μ) ≤ ρ ^ t * chiSqDist p μ ∧
          tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2 : ℝ) * Real.sqrt (ρ ^ t * chiSqDist p μ) ∧
          klUnifDist p (syrAdjIter p (k * t) μ) ≤ ρ ^ t * chiSqDist p μ) ∧
        Filter.Tendsto (fun t : ℕ => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun t : ℕ => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun t : ℕ => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) := by
    intro p L k ρ _ hp5 hL hcop6 hord htr hρ1 μ hμ0 hμ1
    have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
    have hc3 : Nat.Coprime 3 p := (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hcop6).symm
    have hc2 : Nat.Coprime 2 p := (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hcop6).symm
    have hPds := syrModMatR_doublyStochastic hp5 hL hc3 hc2
    have hCeq : syrModMatR p 3 L - (1 / (p : ℝ)) • Matrix.of (fun _ _ => 1) = syrCenteredR p 3 L := rfl
    have hgram := chiSqDist_vecMul_pow_le_trace_gram hPds.1 μ hμ1 k
    rw [hCeq] at hgram
    have hadj_eq : ∀ m : ℕ, syrAdjIter p m μ = Matrix.vecMul μ (syrModMatR p 3 L ^ m) := fun m => by
      have := (syrAdj_eq_vecMul_syrModMatR hcop6 μ).2 m
      rwa [hord] at this
    have hP_nonneg_pow : ∀ m : ℕ, ∀ x y : ZMod p, 0 ≤ (syrModMatR p 3 L ^ m) x y := by
      intro m
      induction m with
      | zero =>
          intro x y
          simp only [pow_zero, Matrix.one_apply]
          split_ifs <;> norm_num
      | succ m ih =>
          intro x y
          rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hPds.2 z y)
    have hadj_nonneg : ∀ m : ℕ, ∀ x : ZMod p, 0 ≤ syrAdjIter p m μ x := by
      intro m x
      rw [hadj_eq m]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (hμ0 y) (hP_nonneg_pow m y x)
    have htr_nn : 0 ≤ Matrix.trace (gramMat (syrCenteredR p 3 L ^ k)) := by
      unfold gramMat Matrix.trace
      refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => ?_
      dsimp only [Matrix.transpose_apply]
      exact mul_self_nonneg _
    have hρ0 : 0 ≤ ρ := htr_nn.trans htr
    have hchi0_nn : 0 ≤ chiSqDist p μ := by
      unfold chiSqDist; positivity
    have hbounds : ∀ t : ℕ,
        chiSqDist p (syrAdjIter p (k * t) μ) ≤ ρ ^ t * chiSqDist p μ ∧
        tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2 : ℝ) * Real.sqrt (ρ ^ t * chiSqDist p μ) ∧
        klUnifDist p (syrAdjIter p (k * t) μ) ≤ ρ ^ t * chiSqDist p μ := by
      intro t
      have hchi_t : chiSqDist p (syrAdjIter p (k * t) μ) ≤ ρ ^ t * chiSqDist p μ := by
        rw [hadj_eq (k * t)]
        calc chiSqDist p (Matrix.vecMul μ (syrModMatR p 3 L ^ (k * t)))
            ≤ (Matrix.trace (gramMat (syrCenteredR p 3 L ^ k))) ^ t * chiSqDist p μ := hgram.2.2 t
          _ ≤ ρ ^ t * chiSqDist p μ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ htr_nn htr t) hchi0_nn
      have htv_t : tvDist p (syrAdjIter p (k * t) μ) ≤
          (1 / 2 : ℝ) * Real.sqrt (ρ ^ t * chiSqDist p μ) := by
        have hcs := (four_mul_tvDist_sq_le_chiSqDist (syrAdjIter p (k * t) μ)).2
        exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hchi_t) (by norm_num))
      have hkl_t : klUnifDist p (syrAdjIter p (k * t) μ) ≤ ρ ^ t * chiSqDist p μ := by
        have hsum_kt : ∑ y : ZMod p, syrAdjIter p (k * t) μ y = 1 := by
          rw [hadj_eq (k * t)]; exact hgram.1 (k * t)
        exact (klUnifDist_nonneg_and_le_chiSqDist _ (hadj_nonneg (k * t)) hsum_kt).2.trans hchi_t
      exact ⟨hchi_t, htv_t, hkl_t⟩
    have htend_rho : Filter.Tendsto (fun t : ℕ => ρ ^ t * chiSqDist p μ) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (chiSqDist p μ)
    have htend_chi : Filter.Tendsto (fun t : ℕ => chiSqDist p (syrAdjIter p (k * t) μ))
        Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rho
        (fun t => by unfold chiSqDist; positivity) (fun t => (hbounds t).1)
    have htend_rt : Filter.Tendsto (fun t : ℕ => (1 / 2 : ℝ) * Real.sqrt (ρ ^ t * chiSqDist p μ))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        ((Real.continuous_sqrt.tendsto 0).comp htend_rho)
    have htend_tv : Filter.Tendsto (fun t : ℕ => tvDist p (syrAdjIter p (k * t) μ))
        Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rt
        (fun t => by unfold tvDist; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (fun t => (hbounds t).2.1)
    have htend_kl : Filter.Tendsto (fun t : ℕ => klUnifDist p (syrAdjIter p (k * t) μ))
        Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rho
        (fun t => ?_) (fun t => (hbounds t).2.2)
      have hsum_kt : ∑ y : ZMod p, syrAdjIter p (k * t) μ y = 1 := by
        rw [hadj_eq (k * t)]; exact hgram.1 (k * t)
      exact (klUnifDist_nonneg_and_le_chiSqDist _ (hadj_nonneg (k * t)) hsum_kt).1
    exact ⟨hbounds, htend_chi, htend_tv, htend_kl⟩
  refine ⟨?_, ?_, ?_⟩
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact hhelper 5 4 2 (892 / 2025) (by decide) (by decide) (by decide)
      syrCent_exact_gram_traces_5_7_11.1.1 syrCent_exact_gram_traces_5_7_11.2.1.1.le (by norm_num)
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact hhelper 7 3 2 (46 / 49) (by decide) (by decide) (by decide)
      syrCent_exact_gram_traces_5_7_11.1.2.1 syrCent_exact_gram_traces_5_7_11.2.2.1.1.le (by norm_num)
  · have : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact hhelper 11 10 4 (9 / 100) (by decide) (by decide) (by decide)
      syrCent_exact_gram_traces_5_7_11.1.2.2 syrCent_exact_gram_traces_5_7_11.2.2.2.2.le (by norm_num)

/-! ## Part 3: Joint `(2^L · 3^M · p)` Total Equilibration & Absorption Synthesis -/

section
open scoped Classical

/-- **Simultaneous `(2^L · p)` CRT Uniformity, `3^M` Decoupling, `ZMod p` Contraction, & `K m`-Block
Absorption (`joint_adic_and_prime_equilibration_absorption`)**:
1. For EVERY `K L M r p : ℕ` with `M ≤ compOddCount K r` and `Nat.Coprime p 3` (including every
   `p ≥ 5` with `Nat.Coprime p 6`), shifting `r` by `2^K * q` yields **simultaneous**:
   - an exact **bijection** `q ↦ ((compIter K (r + 2^K * q.val) : ℕ) : ZMod (2^L * p))` onto
     `ZMod (2^L * p)`, AND
   - **total `3^M` invariance** `compIter K (r + 2^K * q.val) % 3^M = compIter K r % 3^M`.
2. Simultaneously, `syrAdjIter p` contracts `χ²`, `TV`, and `D_KL` exponentially on `ZMod 5, 7, 11`,
   while on every interval `[B, B + 2^{K m})` (`10000 * 2^{K m} ≤ B`, `1 ≤ K * m`) the `K m`-step
   absorption density is `≥ 1 - (966 / 1000)^{K m}`! -/
theorem joint_adic_and_prime_equilibration_absorption :
    (∀ (K L M r p : ℕ), 1 ≤ p → Nat.Coprime p 3 → M ≤ compOddCount K r →
      Function.Bijective
        (fun q : ZMod (2 ^ L * p) =>
          ((compIter K (r + 2 ^ K * q.val) : ℕ) : ZMod (2 ^ L * p))) ∧
      (∀ q : ℕ, compIter K (r + 2 ^ K * q) % 3 ^ M = compIter K r % 3 ^ M)) ∧
    (∀ (K m B : ℕ), 1 ≤ K * m → 10000 * 2 ^ (K * m) ≤ B →
      1 - ((966 : ℝ) / 1000) ^ (K * m) ≤
        (((Finset.Ico B (B + 2 ^ (K * m))).filter (fun n => compIter (K * m) n < n ∧
          HasFiniteStoppingTime n ∧ stoppingTime n ≤ K * m)).card : ℝ) /
          (2 : ℝ) ^ (K * m)) ∧
    (∀ (μ : ZMod 5 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) → ∀ t : ℕ,
      chiSqDist 5 (syrAdjIter 5 (2 * t) μ) ≤ (892 / 2025 : ℝ) ^ t * chiSqDist 5 μ ∧
      tvDist 5 (syrAdjIter 5 (2 * t) μ) ≤ (1 / 2 : ℝ) * Real.sqrt ((892 / 2025 : ℝ) ^ t * chiSqDist 5 μ) ∧
      klUnifDist 5 (syrAdjIter 5 (2 * t) μ) ≤ (892 / 2025 : ℝ) ^ t * chiSqDist 5 μ) ∧
    (∀ (μ : ZMod 7 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) → ∀ t : ℕ,
      chiSqDist 7 (syrAdjIter 7 (2 * t) μ) ≤ (46 / 49 : ℝ) ^ t * chiSqDist 7 μ ∧
      tvDist 7 (syrAdjIter 7 (2 * t) μ) ≤ (1 / 2 : ℝ) * Real.sqrt ((46 / 49 : ℝ) ^ t * chiSqDist 7 μ) ∧
      klUnifDist 7 (syrAdjIter 7 (2 * t) μ) ≤ (46 / 49 : ℝ) ^ t * chiSqDist 7 μ) ∧
    (∀ (μ : ZMod 11 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) → ∀ t : ℕ,
      chiSqDist 11 (syrAdjIter 11 (4 * t) μ) ≤ (9 / 100 : ℝ) ^ t * chiSqDist 11 μ ∧
      tvDist 11 (syrAdjIter 11 (4 * t) μ) ≤ (1 / 2 : ℝ) * Real.sqrt ((9 / 100 : ℝ) ^ t * chiSqDist 11 μ) ∧
      klUnifDist 11 (syrAdjIter 11 (4 * t) μ) ≤ (9 / 100 : ℝ) ^ t * chiSqDist 11 μ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K L M r p hp1 hp3 hM
    have : NeZero (2 ^ L * p) := ⟨Nat.ne_of_gt (mul_pos (Nat.two_pow_pos L) hp1)⟩
    have hcop3_2L : Nat.Coprime 3 (2 ^ L) := (by decide : Nat.Coprime 3 2).pow_right L
    have hcop_pow : Nat.Coprime (3 ^ compOddCount K r) (2 ^ L * p) :=
      (hcop3_2L.mul_right hp3.symm).pow_left (compOddCount K r)
    have hu : IsUnit ((3 : ZMod (2 ^ L * p)) ^ compOddCount K r) := by
      simpa [Nat.cast_pow] using
        (ZMod.isUnit_iff_coprime (3 ^ compOddCount K r) (2 ^ L * p)).mpr hcop_pow
    rcases hu with ⟨u, hu_eq⟩
    constructor
    · have hfun :
          (fun q : ZMod (2 ^ L * p) => ((compIter K (r + 2 ^ K * q.val) : ℕ) : ZMod (2 ^ L * p))) =
            fun q => (compIter K r : ZMod (2 ^ L * p)) + (u : ZMod (2 ^ L * p)) * q := by
        funext q
        change ((compStep^[K] (r + 2 ^ K * q.val) : ℕ) : ZMod (2 ^ L * p)) = _
        rw [compIter_add_pow_two]
        push_cast
        rw [hu_eq, ZMod.natCast_zmod_val]
        rfl
      rw [hfun]
      exact (Equiv.addLeft (compIter K r : ZMod (2 ^ L * p))).bijective.comp u.mulLeft_bijective
    · intro q
      change (compStep^[K] (r + 2 ^ K * q)) % 3 ^ M = (compStep^[K] r) % 3 ^ M
      rw [compIter_add_pow_two]
      rcases Nat.pow_dvd_pow 3 hM with ⟨t, ht⟩
      rw [ht, mul_assoc, Nat.add_mul_mod_self_left]
  · exact fun K m B hKm hB => (interval_absorption_rate_exp.1 K m B hKm hB).2
  · exact fun μ h0 h1 t => (syr_prime_chiSq_tv_kl_contraction.1 μ h0 h1).1 t
  · exact fun μ h0 h1 t => (syr_prime_chiSq_tv_kl_contraction.2.1 μ h0 h1).1 t
  · exact fun μ h0 h1 t => (syr_prime_chiSq_tv_kl_contraction.2.2 μ h0 h1).1 t

/-! ## Part 4: Master Capstone -/

/-- **Master Capstone (`absolute_block_absorption_and_fourier_sieve_contraction_master`)**:
Unifies:
1. Exact `m`-block MGF factorization `(∑_{n : Fin (2^{Km})} √(3^o)) = (∑_{r : Fin (2^K)} √(3^o))^m = (1 + √3)^{Km}`,
   Markov bound `|{2^{Km} ≤ 3^o}| ≤ 2^{Km} ((1 + √3)/(2√2))^{Km} ≤ 2^{Km} (966/1000)^{Km}`,
   carry floor `compIter t n < n`, and `P(τ(n) ≤ Km) ≥ 1 - (966/1000)^{Km} → 1` on `[B, B + 2^{Km})`.
2. Discrete Cauchy–Schwarz `4 TV^2 ≤ χ²`, KL bound `0 ≤ D_KL ≤ χ²`, Gram contraction
   `chiSqDist p (μ ᵥ* P^k) ≤ Tr(gramMat (C^k)) * chiSqDist p μ`, and certified Syracuse prime
   contractions at `p = 5` (`892/2025`), `p = 7` (`46/49`), and `p = 11` (`78083320586765726/937785744311804091 < 9/100`).
3. Joint `(2^L · 3^M · p)` CRT bijection + `3^M` invariance + prime `χ² / TV / D_KL` decay. -/
theorem absolute_block_absorption_and_fourier_sieve_contraction_master :
    (∀ K m : ℕ,
      (∑ n : Fin (2 ^ (K * m)), Real.sqrt ((3 : ℝ) ^ compOddCount (K * m) n.val)) =
        (∑ r : Fin (2 ^ K), Real.sqrt ((3 : ℝ) ^ compOddCount K r.val)) ^ m ∧
      (∑ n : Fin (2 ^ (K * m)), Real.sqrt ((3 : ℝ) ^ compOddCount (K * m) n.val)) =
        (1 + Real.sqrt 3) ^ (K * m)) ∧
    (∀ K m B : ℕ, 1 ≤ K * m → 10000 * 2 ^ (K * m) ≤ B →
      1 - ((966 : ℝ) / 1000) ^ (K * m) ≤
        (((Finset.Ico B (B + 2 ^ (K * m))).filter (fun n => compIter (K * m) n < n ∧
          HasFiniteStoppingTime n ∧ stoppingTime n ≤ K * m)).card : ℝ) /
          (2 : ℝ) ^ (K * m)) ∧
    (∀ (p : ℕ) [NeZero p] (μ : ZMod p → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      4 * (tvDist p μ) ^ 2 ≤ chiSqDist p μ ∧ 0 ≤ klUnifDist p μ ∧ klUnifDist p μ ≤ chiSqDist p μ) ∧
    (Matrix.trace (gramMat (syrCenteredR 5 3 4 ^ 2)) = (892 / 2025 : ℝ) ∧
      Matrix.trace (gramMat (syrCenteredR 7 3 3 ^ 2)) = (46 / 49 : ℝ) ∧
      Matrix.trace (gramMat (syrCenteredR 11 3 10 ^ 4)) =
        (78083320586765726 / 937785744311804091 : ℝ) ∧
      Matrix.trace (gramMat (syrCenteredR 11 3 10 ^ 4)) < (9 / 100 : ℝ)) ∧
    (∀ K L M r p : ℕ, 1 ≤ p → Nat.Coprime p 3 → M ≤ compOddCount K r →
      Function.Bijective
        (fun q : ZMod (2 ^ L * p) =>
          ((compIter K (r + 2 ^ K * q.val) : ℕ) : ZMod (2 ^ L * p))) ∧
      (∀ q : ℕ, compIter K (r + 2 ^ K * q) % 3 ^ M = compIter K r % 3 ^ M)) :=
  ⟨mgf_half_pow_oddCount_eq,
    joint_adic_and_prime_equilibration_absorption.2.1,
    fun _p _ μ h0 h1 =>
      ⟨(four_mul_tvDist_sq_le_chiSqDist μ).1,
        (klUnifDist_nonneg_and_le_chiSqDist μ h0 h1).1,
        (klUnifDist_nonneg_and_le_chiSqDist μ h0 h1).2⟩,
    ⟨syrCent_exact_gram_traces_5_7_11.2.1.1, syrCent_exact_gram_traces_5_7_11.2.2.1.1,
      syrCent_exact_gram_traces_5_7_11.2.2.2.1, syrCent_exact_gram_traces_5_7_11.2.2.2.2⟩,
    joint_adic_and_prime_equilibration_absorption.1⟩

end

end AbsoluteBlockAbsorptionAndFourierSieveContraction

end Collatz

end
