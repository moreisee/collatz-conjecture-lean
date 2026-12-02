module

public import Collatz.Core
public import Collatz.Terras
public import Collatz.StoppingTimeEquality
public import Collatz.TerrasCramerBallotSurvivalLaw
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Renewal Independence and `2`-Adic / `3`-Adic Decoupling Theorem

This module proves the exact finite-resolution renewal, zero-covariance, exponential multi-block
decay, and `3`-adic decoupling theorems underlying `[FG1]` and `[FH1]`:

1. **Part 1 — Exact `2^K`-Block Shift Bijection & Joint Product Counting (`mod 2^{K + M}`)**:
   - `compIter_add_two_pow`: `compIter K (r + 2^K * q) = compIter K r + 3^(compOddCount K r) * q`
     with exact parity-word coincidence on `[0..K)`.
   - `block_shift_bijection_zmod`: for every `K, r, M`, because `Nat.Coprime (3^o) (2^M)`,
     `q ↦ ((compIter K (r + 2^K * q.val) : ℕ) : ZMod (2^M))` is a bijection on `ZMod (2^M)`.
   - `blockStateEquiv`, `block_product_card_eq`, `block_covariance_zero`, and
     `block_conditional_drop_fraction_eq`: exact equivalence
     `Fin (2^(K + M)) ≃ Fin (2^K) × Fin (2^M)`, product count `|A| * |B|`, identically zero
     inter-block covariance `Cov = 0`, and conditional relative drop fraction `1 - σ_M` after `K`
     steps for every individual survivor `r ∈ S_K` (in particular `S_{25}`) and every nonempty pool.

2. **Part 2 — Exact `m`-Block Relative Non-Drop Exponential Bound `σ_K^m` (`(24 / 100000)^m`)**:
   - `multiBlockRelativeSurvives`: `∀ b < m, coeffSurvives K (compIter (K * b) n)`.
   - `card_multiBlockRelativeSurvives_eq`: exact count `|S_K|^m` modulo `2^(K * m)`.
   - Self-contained `ℕ` DP (`blockDPNum 25 = 573162`, `blockDPNum 40 = 6402835000`,
     `blockDPNum 100 = 302560669500543257546172187`) yielding the unconditional exponential decay
     `resProb (100 * m) (multiBlockRelativeSurvives 100 m) ≤ (24 / 100000)^m` plus finite-`[1, X]`
     lifting and the trajectory relative-drop theorem for `4^K ≤ n`.

3. **Part 3 — Exact `3^m` Decoupling on `S_{25}` (`[FH1]` `D_KL → 0` Mechanism)**:
   - `compIter_mod_three_pow_indep_of_le_oddCount`: whenever `m ≤ compOddCount K r`,
     `(compIter K (r + 2^K * q)) % 3^m = compIter K r % 3^m` (and equals in `ZMod (3^m)`) for all `q`.
   - `coeffSurvives_25_oddCount_ge_16` & `s25_mod_three_pow_decoupling`: via `3^15 < 2^25 < 3^16`,
     every `S_{25}` survivor satisfies `16 ≤ compOddCount 25 r`, annihilating ALL `mod 3^m`
     dependence on `q` (`m ≤ 16`, covering `mod 3`, `mod 9`, `mod 27`), plus `100`-step `m ≤ 64`.

4. **Part 4 — Master Capstone**: `block_renewal_independence_and_adic_decoupling_master`.
-/

@[expose] public section

namespace Collatz

namespace BlockRenewalIndependenceAndAdicDecouplingTheorem

open scoped BigOperators
open TerrasCramerBallotSurvivalLaw

/-! ## Part 1: Exact `2^K`-Block Shift Bijection & Joint Product Counting (`mod 2^{K + M}`) -/

/-- **Exact `2^K`-Block Affine Shift Law (`compIter_add_two_pow`)**:
Shifting an input `r` by `2^K * q` shifts `compIter K` by `3^(compOddCount K r) * q`, while
preserving the odd count, affine constant, and full length-`K` parity word on `[0..K)`. -/
theorem compIter_add_two_pow (K r q : ℕ) :
    compIter K (r + 2 ^ K * q) = compIter K r + 3 ^ compOddCount K r * q ∧
      compOddCount K (r + 2 ^ K * q) = compOddCount K r ∧
      compConst K (r + 2 ^ K * q) = compConst K r ∧
      compParityVec K (r + 2 ^ K * q) = compParityVec K r ∧
      (∀ i : ℕ, i < K → compIter i (r + 2 ^ K * q) % 2 = compIter i r % 2) := by
  refine ⟨compIter_add_pow_two K r q, compOddCount_add_pow_two K r q,
    compConst_add_pow_two K r q, compParityVec_add_pow_two K r q, ?_⟩
  intro i hi
  have hv := congrFun (compParityVec_add_pow_two K r q) ⟨i, hi⟩
  unfold compParityVec at hv
  dsimp only at hv
  have h1 : compIter i (r + 2 ^ K * q) % 2 = 0 ∨ compIter i (r + 2 ^ K * q) % 2 = 1 := by omega
  have h2 : compIter i r % 2 = 0 ∨ compIter i r % 2 = 1 := by omega
  rcases h1 with ha | ha <;> rcases h2 with hb | hb <;> simp [ha, hb] at hv ⊢

/-- `3^o` is always coprime to `2^M` for every `o, M : ℕ`. -/
theorem coprime_three_pow_two_pow (o M : ℕ) : Nat.Coprime (3 ^ o) (2 ^ M) :=
  (by decide : Nat.Coprime 3 2).pow o M

/-- **Exact `ZMod (2^M)` Block-Shift Bijection (`block_shift_bijection_zmod`)**:
For every fixed `K, r, M : ℕ`, because `3^(compOddCount K r)` is a unit modulo `2^M`, the shifted
block transition map `q ↦ ((compIter K (r + 2^K * q.val) : ℕ) : ZMod (2^M))` (and its affine
form `q ↦ (compIter K r : ZMod (2^M)) + 3^(compOddCount K r) * q`) is a bijection on `ZMod (2^M)`. -/
theorem block_shift_bijection_zmod (K r M : ℕ) :
    Function.Bijective
        (fun q : ZMod (2 ^ M) => ((compIter K (r + 2 ^ K * q.val) : ℕ) : ZMod (2 ^ M))) ∧
      Function.Bijective
        (fun q : ZMod (2 ^ M) =>
          (compIter K r : ZMod (2 ^ M)) + (3 : ZMod (2 ^ M)) ^ compOddCount K r * q) := by
  have : NeZero (2 ^ M) := ⟨Nat.ne_of_gt (Nat.two_pow_pos M)⟩
  have hcop : Nat.Coprime (3 ^ compOddCount K r) (2 ^ M) :=
    coprime_three_pow_two_pow (compOddCount K r) M
  have hu : IsUnit ((3 : ZMod (2 ^ M)) ^ compOddCount K r) := by
    simpa [Nat.cast_pow] using (ZMod.isUnit_iff_coprime (3 ^ compOddCount K r) (2 ^ M)).mpr hcop
  rcases hu with ⟨u, hu_eq⟩
  have hbij_aff :
      Function.Bijective
        (fun q : ZMod (2 ^ M) =>
          (compIter K r : ZMod (2 ^ M)) + (3 : ZMod (2 ^ M)) ^ compOddCount K r * q) := by
    have hfun :
        (fun q : ZMod (2 ^ M) =>
          (compIter K r : ZMod (2 ^ M)) + (3 : ZMod (2 ^ M)) ^ compOddCount K r * q) =
          fun q : ZMod (2 ^ M) => (compIter K r : ZMod (2 ^ M)) + (u : ZMod (2 ^ M)) * q := by
      funext q
      rw [hu_eq]
    rw [hfun]
    exact (Equiv.addLeft (compIter K r : ZMod (2 ^ M))).bijective.comp u.mulLeft_bijective
  refine ⟨?_, hbij_aff⟩
  have hfun2 :
      (fun q : ZMod (2 ^ M) => ((compIter K (r + 2 ^ K * q.val) : ℕ) : ZMod (2 ^ M))) =
        fun q : ZMod (2 ^ M) =>
          (compIter K r : ZMod (2 ^ M)) + (3 : ZMod (2 ^ M)) ^ compOddCount K r * q := by
    funext q
    change ((compStep^[K] (r + 2 ^ K * q.val) : ℕ) : ZMod (2 ^ M)) = _
    rw [compIter_add_pow_two]
    push_cast
    rw [ZMod.natCast_zmod_val]
    rfl
  rw [hfun2]
  exact hbij_aff

/-- The `Fin (2^M) → Fin (2^M)` block-shift transition map at base residue `r`. -/
def blockShiftFin (K r M : ℕ) (q : Fin (2 ^ M)) : Fin (2 ^ M) :=
  ⟨compIter K (r + 2 ^ K * q.val) % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩

private def finZModEquiv (m : ℕ) [NeZero m] : Fin m ≃ ZMod m where
  toFun q := (q.val : ZMod m)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv q := Fin.ext (ZMod.val_natCast_of_lt q.isLt)
  right_inv z := ZMod.natCast_zmod_val z

/-- `blockShiftFin K r M` is a bijection on `Fin (2^M)` for every `K, r, M : ℕ`. -/
theorem blockShiftFin_bijective (K r M : ℕ) :
    Function.Bijective (blockShiftFin K r M) := by
  have : NeZero (2 ^ M) := ⟨Nat.ne_of_gt (Nat.two_pow_pos M)⟩
  let e : Fin (2 ^ M) ≃ ZMod (2 ^ M) := finZModEquiv (2 ^ M)
  have hcomp :
      blockShiftFin K r M =
        fun q => e.symm (((compIter K (r + 2 ^ K * (e q).val) : ℕ) : ZMod (2 ^ M))) := by
    funext q
    apply Fin.ext
    have heq : (e q).val = q.val := ZMod.val_natCast_of_lt q.isLt
    change compIter K (r + 2 ^ K * q.val) % 2 ^ M =
      ((compIter K (r + 2 ^ K * (e q).val) : ℕ) : ZMod (2 ^ M)).val
    rw [heq, ZMod.val_natCast]
  rw [hcomp]
  exact e.symm.bijective.comp ((block_shift_bijection_zmod K r M).1.comp e.bijective)

/-- Equivalence `Fin (2^M) ≃ Fin (2^M)` induced by `q ↦ compIter K (r + 2^K * q) % 2^M`. -/
noncomputable def blockShiftFinEquiv (K r M : ℕ) : Fin (2 ^ M) ≃ Fin (2 ^ M) :=
  Equiv.ofBijective (blockShiftFin K r M) (blockShiftFin_bijective K r M)

@[simp]
theorem blockShiftFinEquiv_apply (K r M : ℕ) (q : Fin (2 ^ M)) :
    blockShiftFinEquiv K r M q = blockShiftFin K r M q :=
  rfl

private def divModFinEquiv (K M : ℕ) : Fin (2 ^ (K + M)) ≃ Fin (2 ^ K) × Fin (2 ^ M) where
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

/-- **Exact Joint Two-Block State Equivalence (`blockStateEquiv`)**:
The map `n ↦ (n % 2^K, compIter K n % 2^M)` is a bijection from `Fin (2^(K + M))` onto
`Fin (2^K) × Fin (2^M)`. -/
noncomputable def blockStateEquiv (K M : ℕ) : Fin (2 ^ (K + M)) ≃ Fin (2 ^ K) × Fin (2 ^ M) :=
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
              let rq := divModFinEquiv K M n
              (rq.1, blockShiftFinEquiv K rq.1.val M rq.2) := by
        funext n
        apply Prod.ext
        · rfl
        · apply Fin.ext
          dsimp [divModFinEquiv, blockShiftFin]
          rw [Nat.mod_add_div]
      rw [hcomp]
      have hfiber :
          Function.Bijective
            (fun rq : Fin (2 ^ K) × Fin (2 ^ M) => (rq.1, blockShiftFinEquiv K rq.1.val M rq.2)) := by
        constructor
        · intro ⟨r₁, q₁⟩ ⟨r₂, q₂⟩ heq
          have hr : r₁ = r₂ := (Prod.ext_iff.mp heq).1
          subst hr
          have hq : blockShiftFinEquiv K r₁.val M q₁ = blockShiftFinEquiv K r₁.val M q₂ :=
            (Prod.ext_iff.mp heq).2
          exact Prod.ext rfl ((blockShiftFinEquiv K r₁.val M).injective hq)
        · intro ⟨r, y⟩
          exact ⟨(r, (blockShiftFinEquiv K r.val M).symm y),
            Prod.ext rfl ((blockShiftFinEquiv K r.val M).apply_symm_apply y)⟩
      exact hfiber.comp (divModFinEquiv K M).bijective)

@[simp]
theorem blockStateEquiv_apply (K M : ℕ) (n : Fin (2 ^ (K + M))) :
    blockStateEquiv K M n =
      (⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩,
        ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩) :=
  rfl

section
open scoped Classical

/-- **Exact Conditional Block Independence (`block_product_card_eq`)**:
For any predicates `A` on `Fin (2^K)` and `B` on `Fin (2^M)`, the number of residues
`n : Fin (2^(K + M))` satisfying both `A (n % 2^K)` and `B (compIter K n % 2^M)` equals
`|A| * |B|`. -/
theorem block_product_card_eq (K M : ℕ) (A : Fin (2 ^ K) → Prop) (B : Fin (2 ^ M) → Prop) :
    ((Finset.univ : Finset (Fin (2 ^ (K + M)))).filter
        (fun n => A ⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ ∧
          B ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩)).card =
      ((Finset.univ : Finset (Fin (2 ^ K))).filter A).card *
        ((Finset.univ : Finset (Fin (2 ^ M))).filter B).card := by
  have hbij :
      ((Finset.univ : Finset (Fin (2 ^ (K + M)))).filter
          (fun n => A ⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ ∧
            B ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩)).card =
        (((Finset.univ : Finset (Fin (2 ^ K))).filter A) ×ˢ
          ((Finset.univ : Finset (Fin (2 ^ M))).filter B)).card := by
    refine Finset.card_bij (fun n _ => blockStateEquiv K M n) ?_ ?_ ?_
    · intro n hn
      have hAB := (Finset.mem_filter.mp hn).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB.2⟩⟩
    · intro _ _ _ _ heq
      exact (blockStateEquiv K M).injective heq
    · intro ry hry
      have hmem := Finset.mem_product.mp hry
      refine ⟨(blockStateEquiv K M).symm ry, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (blockStateEquiv K M).apply_symm_apply ry⟩
      have heq := (blockStateEquiv K M).apply_symm_apply ry
      have h1 : (⟨((blockStateEquiv K M).symm ry).val % 2 ^ K,
          Nat.mod_lt _ (Nat.two_pow_pos K)⟩ : Fin (2 ^ K)) = ry.1 :=
        congrArg Prod.fst heq
      have h2 : (⟨compIter K ((blockStateEquiv K M).symm ry).val % 2 ^ M,
          Nat.mod_lt _ (Nat.two_pow_pos M)⟩ : Fin (2 ^ M)) = ry.2 :=
        congrArg Prod.snd heq
      rw [h1, h2]
      exact ⟨(Finset.mem_filter.mp hmem.1).2, (Finset.mem_filter.mp hmem.2).2⟩
  rw [hbij, Finset.card_product]

/-- Specialization of `block_product_card_eq` to periodic `ℕ`-predicates `P` (`mod 2^K`) and
`Q` (`mod 2^M`). -/
theorem block_product_card_nat_eq (K M : ℕ) (P Q : ℕ → Prop)
    (hP : ∀ n q, P (n + 2 ^ K * q) ↔ P n) (hQ : ∀ m q, Q (m + 2 ^ M * q) ↔ Q m) :
    ((Finset.univ : Finset (Fin (2 ^ (K + M)))).filter
        (fun n => P n.val ∧ Q (compIter K n.val))).card =
      ((Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => P r.val)).card *
        ((Finset.univ : Finset (Fin (2 ^ M))).filter (fun y => Q y.val)).card := by
  have hPmod : ∀ n : ℕ, P (n % 2 ^ K) ↔ P n := fun n => by
    conv_rhs => rw [← Nat.mod_add_div n (2 ^ K)]
    exact (hP (n % 2 ^ K) (n / 2 ^ K)).symm
  have hQmod : ∀ m : ℕ, Q (m % 2 ^ M) ↔ Q m := fun m => by
    conv_rhs => rw [← Nat.mod_add_div m (2 ^ M)]
    exact (hQ (m % 2 ^ M) (m / 2 ^ M)).symm
  have heq :
      (Finset.univ : Finset (Fin (2 ^ (K + M)))).filter (fun n => P n.val ∧ Q (compIter K n.val)) =
        (Finset.univ : Finset (Fin (2 ^ (K + M)))).filter
          (fun n => P (⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ : Fin (2 ^ K)).val ∧
            Q (⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩ : Fin (2 ^ M)).val) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hPmod n.val, hQmod (compIter K n.val)]
  rw [heq]
  exact block_product_card_eq K M (fun r => P r.val) (fun y => Q y.val)

/-- **Exact Inter-Block Product Expectation (`block_expectation_product_eq`)**:
For any `f : Fin (2^K) → ℝ` and `g : Fin (2^M) → ℝ`,
`𝔼_{Fin (2^(K+M))}[f(n % 2^K) * g(compIter K n % 2^M)] = 𝔼_{Fin (2^K)}[f] * 𝔼_{Fin (2^M)}[g]`. -/
theorem block_expectation_product_eq (K M : ℕ) (f : Fin (2 ^ K) → ℝ) (g : Fin (2 ^ M) → ℝ) :
    (∑ n : Fin (2 ^ (K + M)),
        f ⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ *
          g ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩) /
        (2 : ℝ) ^ (K + M) =
      ((∑ r : Fin (2 ^ K), f r) / (2 : ℝ) ^ K) * ((∑ y : Fin (2 ^ M), g y) / (2 : ℝ) ^ M) := by
  have hsum :
      (∑ n : Fin (2 ^ (K + M)),
          f ⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ *
            g ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩) =
        (∑ r : Fin (2 ^ K), f r) * (∑ y : Fin (2 ^ M), g y) := by
    have h1 := Fintype.sum_equiv (blockStateEquiv K M)
      (fun n : Fin (2 ^ (K + M)) =>
        f ⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ *
          g ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩)
      (fun ry : Fin (2 ^ K) × Fin (2 ^ M) => f ry.1 * g ry.2)
      (fun n => by simp)
    rw [h1, Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [hsum, pow_add]
  ring

/-- **Exact Conditional Post-Block Invariance (`block_conditional_expectation_eq`)**:
Conditioning on ANY nonempty subset `S : Finset (Fin (2^K))` (for instance `S_{25}`), the
conditional expectation of `g (compIter K n % 2^M)` over `Fin (2^(K + M))` equals the
unconditional Haar average `(∑ y, g y) / 2^M` identically! -/
theorem block_conditional_expectation_eq (K M : ℕ) (S : Finset (Fin (2 ^ K)))
    (hS : S.Nonempty) (g : Fin (2 ^ M) → ℝ) :
    let Ω := (Finset.univ : Finset (Fin (2 ^ (K + M)))).filter
      (fun n => ⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ ∈ S)
    (∑ n ∈ Ω, g ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩) / (Ω.card : ℝ) =
      (∑ y : Fin (2 ^ M), g y) / (2 : ℝ) ^ M := by
  intro Ω
  have hsum :
      (∑ n ∈ Ω, g ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩) =
        (S.card : ℝ) * ∑ y : Fin (2 ^ M), g y := by
    have hbij :
        (∑ n ∈ Ω, g ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩) =
          ∑ ry ∈ S ×ˢ (Finset.univ : Finset (Fin (2 ^ M))), g ry.2 := by
      refine Finset.sum_bij (fun n _ => blockStateEquiv K M n) ?_ ?_ ?_ ?_
      · intro n hn
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hn).2, Finset.mem_univ _⟩
      · intro _ _ _ _ heq
        exact (blockStateEquiv K M).injective heq
      · intro ry hry
        refine ⟨(blockStateEquiv K M).symm ry, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (blockStateEquiv K M).apply_symm_apply ry⟩
        have h1 : (⟨((blockStateEquiv K M).symm ry).val % 2 ^ K,
            Nat.mod_lt _ (Nat.two_pow_pos K)⟩ : Fin (2 ^ K)) = ry.1 :=
          congrArg Prod.fst ((blockStateEquiv K M).apply_symm_apply ry)
        rw [h1]
        exact (Finset.mem_product.mp hry).1
      · intro n _; rfl
    rw [hbij, Finset.sum_product]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : Ω.card = S.card * 2 ^ M := by
    have hbij : Ω.card = (S ×ˢ (Finset.univ : Finset (Fin (2 ^ M)))).card := by
      refine Finset.card_bij (fun n _ => blockStateEquiv K M n) ?_ ?_ ?_
      · intro n hn
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hn).2, Finset.mem_univ _⟩
      · intro _ _ _ _ heq
        exact (blockStateEquiv K M).injective heq
      · intro ry hry
        refine ⟨(blockStateEquiv K M).symm ry, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (blockStateEquiv K M).apply_symm_apply ry⟩
        have h1 : (⟨((blockStateEquiv K M).symm ry).val % 2 ^ K,
            Nat.mod_lt _ (Nat.two_pow_pos K)⟩ : Fin (2 ^ K)) = ry.1 :=
          congrArg Prod.fst ((blockStateEquiv K M).apply_symm_apply ry)
        rw [h1]
        exact (Finset.mem_product.mp hry).1
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hSpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
  rw [hsum, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [hSpos]

/-- **Zero Inter-Block Covariance Theorem (`block_covariance_zero`)**:
Both unconditionally on `Fin (2^(K + M))` and conditionally on ANY nonempty subset
`S : Finset (Fin (2^K))` (in particular `S_{25}`), the covariance between ANY block-1 observable
`f(n % 2^K)` (e.g. `compOddCount K`) and ANY block-2 observable `g(compIter K n % 2^M)`
(e.g. `compOddCount M`) is **IDENTICALLY ZERO** (`Cov = 0`)! -/
theorem block_covariance_zero (K M : ℕ) (f : Fin (2 ^ K) → ℝ) (g : Fin (2 ^ M) → ℝ) :
    let μ₁ := (∑ r : Fin (2 ^ K), f r) / (2 : ℝ) ^ K
    let μ₂ := (∑ y : Fin (2 ^ M), g y) / (2 : ℝ) ^ M
    ((∑ n : Fin (2 ^ (K + M)),
        (f ⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ - μ₁) *
          (g ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩ - μ₂)) /
        (2 : ℝ) ^ (K + M) = 0) ∧
    (∀ (S : Finset (Fin (2 ^ K))) (_hS : S.Nonempty),
      let Ω := (Finset.univ : Finset (Fin (2 ^ (K + M)))).filter
        (fun n => ⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ ∈ S)
      let μ₁S := (∑ r ∈ S, f r) / (S.card : ℝ)
      (∑ n ∈ Ω,
          (f ⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ - μ₁S) *
            (g ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩ - μ₂)) /
          (Ω.card : ℝ) = 0) := by
  intro μ₁ μ₂
  constructor
  · have hsum_prod :
        (∑ n : Fin (2 ^ (K + M)),
            (f ⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ - μ₁) *
              (g ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩ - μ₂)) =
          (∑ r : Fin (2 ^ K), (f r - μ₁)) * (∑ y : Fin (2 ^ M), (g y - μ₂)) := by
      have h1 := Fintype.sum_equiv (blockStateEquiv K M)
        (fun n : Fin (2 ^ (K + M)) =>
          (f ⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ - μ₁) *
            (g ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩ - μ₂))
        (fun ry : Fin (2 ^ K) × Fin (2 ^ M) => (f ry.1 - μ₁) * (g ry.2 - μ₂))
        (fun n => by simp)
      rw [h1, Fintype.sum_prod_type, Finset.sum_mul_sum]
    have hmean2 : (∑ y : Fin (2 ^ M), (g y - μ₂)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      dsimp only [μ₂]
      have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
      field_simp [h2M]
      ring
    rw [hsum_prod, hmean2, mul_zero, zero_div]
  · intro S _hS Ω μ₁S
    have hsum_prod :
        (∑ n ∈ Ω,
            (f ⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ - μ₁S) *
              (g ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩ - μ₂)) =
          (∑ r ∈ S, (f r - μ₁S)) * (∑ y : Fin (2 ^ M), (g y - μ₂)) := by
      have hbij :
          (∑ n ∈ Ω,
              (f ⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ - μ₁S) *
                (g ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩ - μ₂)) =
            ∑ ry ∈ S ×ˢ (Finset.univ : Finset (Fin (2 ^ M))), (f ry.1 - μ₁S) * (g ry.2 - μ₂) := by
        refine Finset.sum_bij (fun n _ => blockStateEquiv K M n) ?_ ?_ ?_ ?_
        · intro n hn
          exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hn).2, Finset.mem_univ _⟩
        · intro _ _ _ _ heq
          exact (blockStateEquiv K M).injective heq
        · intro ry hry
          refine ⟨(blockStateEquiv K M).symm ry, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            (blockStateEquiv K M).apply_symm_apply ry⟩
          have h1 : (⟨((blockStateEquiv K M).symm ry).val % 2 ^ K,
              Nat.mod_lt _ (Nat.two_pow_pos K)⟩ : Fin (2 ^ K)) = ry.1 :=
            congrArg Prod.fst ((blockStateEquiv K M).apply_symm_apply ry)
          rw [h1]
          exact (Finset.mem_product.mp hry).1
        · intro n _; rfl
      rw [hbij, Finset.sum_product, Finset.sum_mul_sum]
    have hmean2 : (∑ y : Fin (2 ^ M), (g y - μ₂)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      dsimp only [μ₂]
      have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
      field_simp [h2M]
      ring
    rw [hsum_prod, hmean2, mul_zero, zero_div]

private theorem coeffSurvives_mod_two_pow (M m q : ℕ) :
    coeffSurvives M (m + 2 ^ M * q) ↔ coeffSurvives M m := by
  rw [mul_comm (2 ^ M) q]
  simpa [compIter_zero] using coeffSurvives_compIter_periodic 0 M m q

/-- **Exact Conditional Relative Drop Fraction Theorem (`block_conditional_drop_fraction_eq`)**:
For **EVERY** individual `r : ℕ` (including every survivor `r ∈ S_{25}`) AND for **EVERY**
nonempty survivor pool `A : Finset (Fin (2^K))`:
- On the individual fiber `{r + 2^K * q | q : Fin (2^M)}`, the exact count of `q` whose
  `K`-step iterate fails `coeffSurvives M` is `2^M - (survSet M).card` (fraction `1 - survProb M`),
- Pooled over `A` in `Fin (2^(K + M))`, the conditional relative drop fraction after `K` steps is
  **identically `1 - survProb M`**! -/
theorem block_conditional_drop_fraction_eq (K M : ℕ) :
    (∀ r : ℕ,
      ((Finset.univ : Finset (Fin (2 ^ M))).filter
          (fun q => ¬ coeffSurvives M (compIter K (r + 2 ^ K * q.val)))).card =
        2 ^ M - (survSet M).card ∧
      (((Finset.univ : Finset (Fin (2 ^ M))).filter
          (fun q => ¬ coeffSurvives M (compIter K (r + 2 ^ K * q.val)))).card : ℝ) /
          (2 : ℝ) ^ M =
        1 - survProb M) ∧
    (∀ (A : Finset (Fin (2 ^ K))), A.Nonempty →
      let Ω := (Finset.univ : Finset (Fin (2 ^ (K + M)))).filter
        (fun n => ⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ ∈ A)
      ((Ω.filter (fun n => ¬ coeffSurvives M (compIter K n.val))).card : ℝ) / (Ω.card : ℝ) =
        1 - survProb M) := by
  have hsurv_card :
      ((Finset.univ : Finset (Fin (2 ^ M))).filter (fun y => coeffSurvives M y.val)).card =
        (survSet M).card := by
    have hprob := resProb_coeffSurvives_eq_survProb M
    unfold resProb survProb at hprob
    have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
    rw [div_eq_div_iff h2M h2M] at hprob
    exact Nat.cast_injective (mul_right_cancel₀ h2M hprob)
  have hsurv_le : (survSet M).card ≤ 2 ^ M := by
    rw [← hsurv_card]
    calc ((Finset.univ : Finset (Fin (2 ^ M))).filter (fun y => coeffSurvives M y.val)).card
        ≤ (Finset.univ : Finset (Fin (2 ^ M))).card := Finset.card_filter_le _ _
      _ = 2 ^ M := Fintype.card_fin _
  constructor
  · intro r
    have hfib_surv :
        ((Finset.univ : Finset (Fin (2 ^ M))).filter
            (fun q => coeffSurvives M (compIter K (r + 2 ^ K * q.val)))).card =
          (survSet M).card := by
      rw [← hsurv_card]
      refine Finset.card_bij (fun q _ => blockShiftFinEquiv K r M q) ?_ ?_ ?_
      · intro q hq
        have hc := (Finset.mem_filter.mp hq).2
        simp only [blockShiftFinEquiv_apply, blockShiftFin, Finset.mem_filter, Finset.mem_univ,
          true_and]
        have hm := (coeffSurvives_mod_two_pow M
          (compIter K (r + 2 ^ K * q.val) % 2 ^ M)
          (compIter K (r + 2 ^ K * q.val) / 2 ^ M)).symm
        rw [Nat.mod_add_div] at hm
        exact hm.mpr hc
      · intro _ _ _ _ heq
        exact (blockShiftFinEquiv K r M).injective heq
      · intro y hy
        refine ⟨(blockShiftFinEquiv K r M).symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (blockShiftFinEquiv K r M).apply_symm_apply y⟩
        have heq := congrArg Fin.val ((blockShiftFinEquiv K r M).apply_symm_apply y)
        dsimp only [blockShiftFinEquiv_apply, blockShiftFin] at heq
        have hc := (Finset.mem_filter.mp hy).2
        have hm := (coeffSurvives_mod_two_pow M
          (compIter K (r + 2 ^ K * ((blockShiftFinEquiv K r M).symm y).val) % 2 ^ M)
          (compIter K (r + 2 ^ K * ((blockShiftFinEquiv K r M).symm y).val) / 2 ^ M)).mpr
            (heq.symm ▸ hc)
        rwa [Nat.mod_add_div] at hm
    let S := (Finset.univ : Finset (Fin (2 ^ M))).filter
      (fun q => coeffSurvives M (compIter K (r + 2 ^ K * q.val)))
    let D := (Finset.univ : Finset (Fin (2 ^ M))).filter
      (fun q => ¬ coeffSurvives M (compIter K (r + 2 ^ K * q.val)))
    have hpart : S ∪ D = Finset.univ := by
      ext q
      simp only [S, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Classical.em _
    have hdisj : Disjoint S D := by
      refine Finset.disjoint_left.mpr fun q hs hd => ?_
      exact (Finset.mem_filter.mp hd).2 (Finset.mem_filter.mp hs).2
    have hsum : S.card + D.card = 2 ^ M := by
      rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, Fintype.card_fin]
    have hD : D.card = 2 ^ M - (survSet M).card := by
      have hD' : D.card = 2 ^ M - S.card := Nat.eq_sub_of_add_eq' hsum
      rw [hD', hfib_surv]
    refine ⟨hD, ?_⟩
    rw [hD, Nat.cast_sub hsurv_le]
    unfold survProb
    have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
    rw [Nat.cast_pow, Nat.cast_ofNat]
    field_simp [h2M]
  · intro A hA Ω
    let g : Fin (2 ^ M) → ℝ := fun y => if ¬ coeffSurvives M y.val then 1 else 0
    have hcond := block_conditional_expectation_eq K M A hA g
    have hL :
        (∑ n ∈ Ω, g ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩) =
          ((Ω.filter (fun n => ¬ coeffSurvives M (compIter K n.val))).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hmod :
          coeffSurvives M (compIter K n.val % 2 ^ M) ↔ coeffSurvives M (compIter K n.val) := by
        have hm := (coeffSurvives_mod_two_pow M (compIter K n.val % 2 ^ M)
          (compIter K n.val / 2 ^ M)).symm
        rwa [Nat.mod_add_div] at hm
      simp only [g, hmod]
      split_ifs <;> simp
    have hR :
        (∑ y : Fin (2 ^ M), g y) / (2 : ℝ) ^ M = 1 - survProb M := by
      have hsum_drop :
          (∑ y : Fin (2 ^ M), g y) =
            (((Finset.univ : Finset (Fin (2 ^ M))).filter (fun y => ¬ coeffSurvives M y.val)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun y _ => by
          simp only [g]
          split_ifs <;> simp
      let YS := (Finset.univ : Finset (Fin (2 ^ M))).filter (fun y => coeffSurvives M y.val)
      let YD := (Finset.univ : Finset (Fin (2 ^ M))).filter (fun y => ¬ coeffSurvives M y.val)
      have hpart : YS ∪ YD = Finset.univ := by
        ext y
        simp only [YS, YD, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Classical.em _
      have hdisj : Disjoint YS YD := by
        refine Finset.disjoint_left.mpr fun y hs hd => ?_
        exact (Finset.mem_filter.mp hd).2 (Finset.mem_filter.mp hs).2
      have hsum : YS.card + YD.card = 2 ^ M := by
        rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, Fintype.card_fin]
      have hYD : YD.card = 2 ^ M - (survSet M).card := by
        have hYD' : YD.card = 2 ^ M - YS.card := Nat.eq_sub_of_add_eq' hsum
        rw [hYD', hsurv_card]
      rw [hsum_drop, show ((Finset.univ : Finset (Fin (2 ^ M))).filter
          (fun y => ¬ coeffSurvives M y.val)) = YD from rfl, hYD, Nat.cast_sub hsurv_le]
      unfold survProb
      have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
      rw [Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h2M]
    rw [← hL, hcond, hR]

end

/-! ## Part 2: Exact `m`-Block Relative Non-Drop Exponential Bound `σ_K^m` (`(24 / 100000)^m`) -/

/-- Symbolic `m`-block relative survival predicate: for every block `0 ≤ b < m`, starting from
`compIter (K * b) n`, the next `K` compressed steps satisfy `coeffSurvives K (compIter (K * b) n)`. -/
def multiBlockRelativeSurvives (K m n : ℕ) : Prop :=
  ∀ b < m, coeffSurvives K (compIter (K * b) n)

theorem multiBlockRelativeSurvives_zero (K n : ℕ) :
    multiBlockRelativeSurvives K 0 n := by
  intro b hb
  omega

theorem multiBlockRelativeSurvives_succ (K m n : ℕ) :
    multiBlockRelativeSurvives K (m + 1) n ↔
      coeffSurvives K n ∧ multiBlockRelativeSurvives K m (compIter K n) := by
  constructor
  · intro h
    refine ⟨by simpa [compIter_zero] using h 0 (Nat.zero_lt_succ m), ?_⟩
    intro b hb
    have hstep := h (b + 1) (Nat.succ_lt_succ hb)
    rwa [Nat.mul_succ, compIter_add] at hstep
  · rintro ⟨h0, hrest⟩ b hb
    cases b with
    | zero => simpa [compIter_zero] using h0
    | succ b' =>
        rw [Nat.mul_succ, compIter_add]
        exact hrest b' (Nat.lt_of_succ_lt_succ hb)

/-- `multiBlockRelativeSurvives K m` is strictly periodic modulo `2^(K * m)`. -/
theorem multiBlockRelativeSurvives_add_pow_two (K m n q : ℕ) :
    multiBlockRelativeSurvives K m (n + 2 ^ (K * m) * q) ↔ multiBlockRelativeSurvives K m n := by
  induction m generalizing n q with
  | zero =>
      simp [multiBlockRelativeSurvives_zero]
  | succ m ih =>
      rw [multiBlockRelativeSurvives_succ, multiBlockRelativeSurvives_succ]
      have hsplit : n + 2 ^ (K * (m + 1)) * q = n + 2 ^ K * (2 ^ (K * m) * q) := by
        rw [Nat.mul_succ, add_comm (K * m) K, pow_add]
        ring
      have h0 : coeffSurvives K (n + 2 ^ (K * (m + 1)) * q) ↔ coeffSurvives K n := by
        rw [hsplit, mul_comm (2 ^ K) (2 ^ (K * m) * q)]
        simpa [compIter_zero] using coeffSurvives_compIter_periodic 0 K n (2 ^ (K * m) * q)
      have hrest :
          multiBlockRelativeSurvives K m (compIter K (n + 2 ^ (K * (m + 1)) * q)) ↔
            multiBlockRelativeSurvives K m (compIter K n) := by
        rw [hsplit]
        unfold compIter
        rw [compIter_add_pow_two]
        have hm := ih ((compStep^[K]) n) (3 ^ compOddCount K n * q)
        rwa [mul_left_comm] at hm
      exact and_congr h0 hrest

section
open scoped Classical

/-- **Exact `m`-Block Survival Cardinality (`card_multiBlockRelativeSurvives_eq`)**:
For EVERY block length `K : ℕ` and block count `m : ℕ`, the exact number of residue classes in
`Fin (2^(K * m))` surviving `m` consecutive `K`-step blocks equals `(survSet K).card ^ m`, and
the exact residue probability equals `(survProb K) ^ m`! -/
theorem card_multiBlockRelativeSurvives_eq (K m : ℕ) :
    ((Finset.univ : Finset (Fin (2 ^ (K * m)))).filter
        (fun n => multiBlockRelativeSurvives K m n.val)).card =
      (survSet K).card ^ m ∧
    resProb (K * m) (multiBlockRelativeSurvives K m) = (survProb K) ^ m := by
  have hcard :
      ((Finset.univ : Finset (Fin (2 ^ (K * m)))).filter
          (fun n => multiBlockRelativeSurvives K m n.val)).card =
        (survSet K).card ^ m := by
    induction m with
    | zero =>
        rw [Nat.mul_zero, pow_zero]
        simp [multiBlockRelativeSurvives_zero]
    | succ m ih =>
        have hm_eq : 2 ^ (K * (m + 1)) = 2 ^ (K + K * m) := by rw [Nat.mul_succ, Nat.add_comm]
        let e : Fin (2 ^ (K * (m + 1))) ≃ Fin (2 ^ (K + K * m)) :=
          { toFun := Fin.cast hm_eq
            invFun := Fin.cast hm_eq.symm
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have he_val : ∀ n : Fin (2 ^ (K * (m + 1))), (e n).val = n.val := fun _ => rfl
        have he_symm_val : ∀ x : Fin (2 ^ (K + K * m)), (e.symm x).val = x.val := fun _ => rfl
        have hcast :
            ((Finset.univ : Finset (Fin (2 ^ (K * (m + 1))))).filter
                (fun n => multiBlockRelativeSurvives K (m + 1) n.val)).card =
              ((Finset.univ : Finset (Fin (2 ^ (K + K * m)))).filter
                (fun n => coeffSurvives K n.val ∧
                  multiBlockRelativeSurvives K m (compIter K n.val))).card := by
          refine Finset.card_bij (fun n _ => e n) ?_ ?_ ?_
          · intro n hn
            have hm := (multiBlockRelativeSurvives_succ K m n.val).mp (Finset.mem_filter.mp hn).2
            rw [← he_val n] at hm
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
          · intro _ _ _ _ heq
            exact e.injective heq
          · intro x hx
            refine ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply x⟩
            rw [he_symm_val x]
            exact (multiBlockRelativeSurvives_succ K m x.val).mpr (Finset.mem_filter.mp hx).2
        have hP : ∀ n q, coeffSurvives K (n + 2 ^ K * q) ↔ coeffSurvives K n := fun n q => by
          rw [mul_comm (2 ^ K) q]
          simpa [compIter_zero] using coeffSurvives_compIter_periodic 0 K n q
        have hQ : ∀ n q,
            multiBlockRelativeSurvives K m (n + 2 ^ (K * m) * q) ↔
              multiBlockRelativeSurvives K m n :=
          fun n q => multiBlockRelativeSurvives_add_pow_two K m n q
        have hprod := block_product_card_nat_eq K (K * m) (coeffSurvives K)
          (multiBlockRelativeSurvives K m) hP hQ
        have hsurvK :
            ((Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => coeffSurvives K r.val)).card =
              (survSet K).card := by
          have hprob := resProb_coeffSurvives_eq_survProb K
          unfold resProb survProb at hprob
          have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
          rw [div_eq_div_iff h2K h2K] at hprob
          exact Nat.cast_injective (mul_right_cancel₀ h2K hprob)
        rw [hcast, hprod, hsurvK, ih, pow_succ']
  refine ⟨hcard, ?_⟩
  unfold resProb survProb
  rw [hcard, Nat.cast_pow, pow_mul, div_pow]

end

/-- **Constructive Trajectory Relative-Drop Bridge**:
For every `K ≥ 1`, `m ≥ 1`, and `n ≥ 4^K`, if `n` fails `multiBlockRelativeSurvives K m n` OR if
all blocks stay `≥ 4^K` up to a non-surviving block, then there exists a block `b < m` and offset
`j ∈ Finset.Icc 1 K` such that `compIter (K * b + j) n < compIter (K * b) n`. -/
theorem multiBlockRelativeSurvives_of_no_block_drop {K m n : ℕ} (hK : 1 ≤ K) (hn : 4 ^ K ≤ n)
    (hnodrop : ∀ b < m, ∀ j ∈ Finset.Icc 1 K, compIter (K * b) n ≤ compIter (K * b + j) n) :
    multiBlockRelativeSurvives K m n := by
  have hge : ∀ b < m, 4 ^ K ≤ compIter (K * b) n := by
    intro b hb
    induction b with
    | zero => simpa using hn
    | succ b' ih =>
        have hstep := hnodrop b' (Nat.lt_of_succ_lt hb) K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩)
        rw [Nat.mul_succ]
        exact (ih (Nat.lt_of_succ_lt hb)).trans hstep
  intro b hb
  by_contra hnot
  unfold coeffSurvives at hnot
  have hex : ∃ j ∈ Finset.Icc 1 K, ¬ (2 ^ j ≤ 3 ^ compOddCount j (compIter (K * b) n)) := by
    by_contra hnone
    exact hnot (fun j hj => by by_contra hbad; exact hnone ⟨j, hj, hbad⟩)
  rcases hex with ⟨j, hj, hpow⟩
  have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
  have hlt_pow : 3 ^ compOddCount j (compIter (K * b) n) < 2 ^ j := Nat.lt_of_not_ge hpow
  let x := compIter (K * b) n
  have hmod_eq : compOddCount j (x % 2 ^ j) = compOddCount j x := compOddCount_mod j x
  have hlt_pow' : 3 ^ compOddCount j (x % 2 ^ j) < 2 ^ j := by rwa [hmod_eq]
  have hconst_lt : compConst j (x % 2 ^ j) < 3 ^ compOddCount j (x % 2 ^ j) * 2 ^ j :=
    compConst_lt_three_pow_mul_two_pow j (x % 2 ^ j)
  have h4_lt : compConst j (x % 2 ^ j) < 4 ^ j := by
    have hmul : 3 ^ compOddCount j (x % 2 ^ j) * 2 ^ j < 2 ^ j * 2 ^ j :=
      Nat.mul_lt_mul_of_pos_right hlt_pow' (Nat.two_pow_pos j)
    have h4j : 2 ^ j * 2 ^ j = 4 ^ j := by rw [← mul_pow]; norm_num
    omega
  have h4_le : 4 ^ j ≤ 4 ^ K := Nat.pow_le_pow_right (by decide) hjK
  have hthresh : compConst j (x % 2 ^ j) / (2 ^ j - 3 ^ compOddCount j (x % 2 ^ j)) < x := by
    have hdiv_le : compConst j (x % 2 ^ j) / (2 ^ j - 3 ^ compOddCount j (x % 2 ^ j)) ≤
        compConst j (x % 2 ^ j) := Nat.div_le_self _ _
    have hx4 : 4 ^ K ≤ x := hge b hb
    omega
  have hcomp_lt : compIter j x < x := compIter_lt_of_coeff_stopping hlt_pow' rfl hthresh
  have hge_step := hnodrop b hb j hj
  rw [add_comm (K * b) j, compIter_add] at hge_step
  dsimp only [x] at hcomp_lt
  omega

/-- Single-step DP zip on surviving word-counts at threshold `pow2 = 2^(k+1)`. -/
def blockDPZipAux (pow2 pow3 prevHead : ℕ) : List ℕ → List ℕ
  | [] => [if pow2 ≤ pow3 then prevHead else 0]
  | x :: xs => (if pow2 ≤ pow3 then prevHead + x else 0) :: blockDPZipAux pow2 (3 * pow3) x xs

/-- `s`-step Terras DP transition starting at modulus `pow2 = 2^k` and row `xs`. -/
def blockDPRowAux : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, xs => xs
  | s + 1, pow2, xs =>
      let pow2' := 2 * pow2
      blockDPRowAux s pow2' (blockDPZipAux pow2' 1 0 xs)

/-- Exact surviving-word histogram row at horizon `k`. -/
def blockDPRow (k : ℕ) : List ℕ :=
  blockDPRowAux k 1 [1]

/-- Exact constructive `ℕ` count of surviving length-`k` parity words (`= (survSet k).card`). -/
def blockDPNum (k : ℕ) : ℕ :=
  (blockDPRow k).sum

private theorem blockDPRowAux_add (k₁ k₂ pow2 : ℕ) (xs : List ℕ) :
    blockDPRowAux (k₁ + k₂) pow2 xs =
      blockDPRowAux k₂ (2 ^ k₁ * pow2) (blockDPRowAux k₁ pow2 xs) := by
  induction k₁ generalizing pow2 xs with
  | zero => simp [blockDPRowAux]
  | succ k₁ ih =>
      rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega]
      dsimp only [blockDPRowAux]
      rw [ih (2 * pow2) (blockDPZipAux (2 * pow2) 1 0 xs), pow_succ', mul_assoc,
        show 2 ^ k₁ * (2 * pow2) = 2 * (2 ^ k₁ * pow2) by ring]

private theorem list_getD_nil_dp (r : ℕ) : ([] : List ℕ).getD r 0 = 0 := by
  cases r <;> rfl

private theorem list_getD_cons_zero_dp (a : ℕ) (xs : List ℕ) : (a :: xs).getD 0 0 = a := rfl

private theorem list_getD_cons_succ_dp (a : ℕ) (xs : List ℕ) (r : ℕ) :
    (a :: xs).getD (r + 1) 0 = xs.getD r 0 := rfl

private theorem blockDPZipAux_length (pow2 pow3 prevHead : ℕ) (xs : List ℕ) :
    (blockDPZipAux pow2 pow3 prevHead xs).length = xs.length + 1 := by
  induction xs generalizing pow3 prevHead with
  | nil => simp [blockDPZipAux]
  | cons _ _ ih => simp [blockDPZipAux, ih]

private theorem blockDPRowAux_length (s pow2 : ℕ) (xs : List ℕ) :
    (blockDPRowAux s pow2 xs).length = xs.length + s := by
  induction s generalizing pow2 xs with
  | zero => simp [blockDPRowAux]
  | succ s ih =>
      dsimp only [blockDPRowAux]
      rw [ih, blockDPZipAux_length]
      omega

private theorem blockDPRow_length (k : ℕ) : (blockDPRow k).length = k + 1 := by
  unfold blockDPRow
  rw [blockDPRowAux_length, List.length_singleton, Nat.add_comm]

private theorem blockDPZipAux_getD (pow2 pow3 prevHead : ℕ) (xs : List ℕ) (r : ℕ) :
    (blockDPZipAux pow2 pow3 prevHead xs).getD r 0 =
      if r ≤ xs.length then
        if pow2 ≤ pow3 * 3 ^ r then
          (if r = 0 then prevHead else xs.getD (r - 1) 0) + xs.getD r 0
        else 0
      else 0 := by
  induction xs generalizing pow3 prevHead r with
  | nil =>
      simp only [List.length_nil, Nat.le_zero]
      cases r with
      | zero => simp [blockDPZipAux]
      | succ r' => simp [blockDPZipAux]
  | cons b bs ih =>
      cases r with
      | zero =>
          simp only [blockDPZipAux, list_getD_cons_zero_dp, List.length_cons, Nat.zero_le,
            ↓reduceIte, pow_zero, mul_one]
      | succ r' =>
          simp only [blockDPZipAux, list_getD_cons_succ_dp, List.length_cons,
            Nat.succ_le_succ_iff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [ih (3 * pow3) b r']
          have hpow : (3 * pow3) * 3 ^ r' = pow3 * 3 ^ (r' + 1) := by rw [pow_succ]; ring
          rw [hpow]
          cases r' with
          | zero => rfl
          | succ r'' => rfl

private theorem prefixOddCount_split_dp {k j : ℕ} (hjk : j ≤ k) (w : Fin (k + 1) → Bool) :
    prefixOddCount j w = prefixOddCount j (fun i : Fin k => w i.castSucc) := by
  unfold prefixOddCount
  refine Finset.card_bij (fun (i : Fin (k + 1)) hi =>
      (⟨i.val, lt_of_lt_of_le (Finset.mem_filter.mp hi).2.1 hjk⟩ : Fin k)) ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, hj, htrue⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, htrue⟩
  · intro _ _ _ _ heq
    exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq)
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨_, hj, htrue⟩
    exact ⟨m.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, htrue⟩, Fin.ext rfl⟩

private theorem wordOddCount_split_dp {k : ℕ} (w : Fin (k + 1) → Bool) :
    TerrasCramerBallotSurvivalLaw.wordOddCount w =
      TerrasCramerBallotSurvivalLaw.wordOddCount (fun i : Fin k => w i.castSucc) +
        (if w (Fin.last k) = true then 1 else 0) := by
  unfold TerrasCramerBallotSurvivalLaw.wordOddCount
  have hpart : (Finset.univ : Finset (Fin (k + 1))).filter (fun i => w i = true) =
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.val < k ∧ w i = true)) ∪
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i = Fin.last k ∧ w i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.ext_iff,
      Fin.val_last]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
    · simp [hlt, Nat.ne_of_lt hlt]
    · simp [heq]
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.val < k ∧ w i = true))
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i = Fin.last k ∧ w i = true)) := by
    refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
    have hlt := (Finset.mem_filter.mp h1).2.1
    have heq := congrArg Fin.val (Finset.mem_filter.mp h2).2.1
    rw [Fin.val_last] at heq
    omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij
        (fun (i : Fin (k + 1)) hi => (⟨i.val, (Finset.mem_filter.mp hi).2.1⟩ : Fin k)) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
    · intro _ _ _ _ heq
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq)
    · intro m hm
      exact ⟨m.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt, (Finset.mem_filter.mp hm).2⟩,
        Fin.ext rfl⟩
  · by_cases h : w (Fin.last k) = true
    · simp only [h, ↓reduceIte, Finset.card_eq_one]
      refine ⟨Fin.last k, ?_⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hi => hi.1, fun hi => ⟨hi, by rwa [hi]⟩⟩
    · have hf : w (Fin.last k) = false := Bool.eq_false_iff.mpr h
      rw [hf]
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      exact h (by rw [← hi.1]; exact hi.2)

private theorem wordOddCount_le_dp {k : ℕ} (w : Fin k → Bool) :
    TerrasCramerBallotSurvivalLaw.wordOddCount w ≤ k := by
  calc TerrasCramerBallotSurvivalLaw.wordOddCount w
      ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := Finset.card_fin k

private theorem prefixOddCount_self_dp {k : ℕ} (w : Fin k → Bool) :
    prefixOddCount k w = TerrasCramerBallotSurvivalLaw.wordOddCount w := by
  unfold prefixOddCount TerrasCramerBallotSurvivalLaw.wordOddCount
  congr 1; ext i; simp

private theorem blockDPRow_succ (k : ℕ) :
    blockDPRow (k + 1) = blockDPZipAux (2 ^ (k + 1)) 1 0 (blockDPRow k) := by
  unfold blockDPRow
  rw [blockDPRowAux_add k 1 1 [1]]
  simp [blockDPRowAux, ← pow_succ']

private theorem blockDPRow_getD_eq_card_filter_survSet (k r : ℕ) :
    (blockDPRow k).getD r 0 =
      ((survSet k).filter (fun w => TerrasCramerBallotSurvivalLaw.wordOddCount w = r)).card := by
  induction k generalizing r with
  | zero =>
      have hlen : Fintype.card (Fin 0 → Bool) = 1 := by simp
      have hcard :
          ((survSet 0).filter (fun w => TerrasCramerBallotSurvivalLaw.wordOddCount w = r)).card =
            if r = 0 then 1 else 0 := by
        cases r with
        | zero =>
            simp only [↓reduceIte]
            have hflt : (survSet 0).filter
                (fun w => TerrasCramerBallotSurvivalLaw.wordOddCount w = 0) = Finset.univ := by
              rw [Finset.eq_univ_iff_forall]
              intro w
              refine Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by simp at hj⟩, ?_⟩
              exact Finset.card_eq_zero.mpr
                (Finset.filter_eq_empty_iff.mpr fun i _ => Fin.elim0 i)
            rw [hflt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
        | succ r' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.card_eq_zero,
              Finset.filter_eq_empty_iff]
            intro w _ hw
            have hle := wordOddCount_le_dp w
            omega
      rw [hcard]
      cases r with
      | zero => simp [blockDPRow, blockDPRowAux]
      | succ r' => simp [blockDPRow, blockDPRowAux]
  | succ k ih =>
      rw [blockDPRow_succ, blockDPZipAux_getD, blockDPRow_length, one_mul]
      by_cases hle : r ≤ k + 1
      · simp only [hle, ↓reduceIte]
        by_cases hpow : 2 ^ (k + 1) ≤ 3 ^ r
        · simp only [hpow, ↓reduceIte]
          have hmem_iff : ∀ w : Fin (k + 1) → Bool,
              (w ∈ survSet (k + 1) ∧ TerrasCramerBallotSurvivalLaw.wordOddCount w = r) ↔
                ((fun i : Fin k => w i.castSucc) ∈ survSet k ∧
                  TerrasCramerBallotSurvivalLaw.wordOddCount (fun i : Fin k => w i.castSucc) +
                    (if w (Fin.last k) = true then 1 else 0) = r) := by
            intro w
            rw [← wordOddCount_split_dp w]
            constructor
            · rintro ⟨hw, hr⟩
              refine ⟨?_, hr⟩
              simp only [survSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
              intro j hj
              have hj' : j ∈ Finset.Icc 1 (k + 1) :=
                Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩
              rw [← prefixOddCount_split_dp (Finset.mem_Icc.mp hj).2 w]
              exact hw j hj'
            · rintro ⟨hw', hr⟩
              refine ⟨?_, hr⟩
              simp only [survSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
              intro j hj
              rcases Nat.lt_or_eq_of_le (Finset.mem_Icc.mp hj).2 with hlt | rfl
              · rw [prefixOddCount_split_dp (Nat.le_of_lt_succ hlt) w]
                exact hw' j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, Nat.le_of_lt_succ hlt⟩)
              · rw [prefixOddCount_self_dp w, hr]; exact hpow
          let S := (survSet (k + 1)).filter
            (fun w => TerrasCramerBallotSurvivalLaw.wordOddCount w = r)
          let S0 := S.filter (fun w => w (Fin.last k) = false)
          let S1 := S.filter (fun w => w (Fin.last k) = true)
          have hS_split : S = S0 ∪ S1 := by
            ext w
            simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hw
              rcases Bool.eq_false_or_eq_true (w (Fin.last k)) with h | h
              · right; exact ⟨hw, h⟩
              · left; exact ⟨hw, h⟩
            · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
          have hS_disj : Disjoint S0 S1 := by
            refine Finset.disjoint_left.mpr fun w h0 h1 => ?_
            have hf := (Finset.mem_filter.mp h0).2
            have ht := (Finset.mem_filter.mp h1).2
            rw [hf] at ht; contradiction
          have hS0_card : S0.card =
              ((survSet k).filter (fun w' => TerrasCramerBallotSurvivalLaw.wordOddCount w' = r)).card := by
            refine Finset.card_bij (fun w _ => fun i : Fin k => w i.castSucc) ?_ ?_ ?_
            · intro w hw
              have hwf := Finset.mem_filter.mp hw
              have hS := Finset.mem_filter.mp hwf.1
              have h1 := (hmem_iff w).mp hS
              have hft : (if w (Fin.last k) = true then 1 else 0) = 0 := by simp [hwf.2]
              rw [hft, add_zero] at h1
              exact Finset.mem_filter.mpr h1
            · intro w₁ hw₁ w₂ hw₂ heq
              funext i
              by_cases hi : i.val < k
              · exact congrFun heq ⟨i.val, hi⟩
              · have hlast : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
                rw [hlast, (Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2]
            · intro w' hw'
              have hw'' := Finset.mem_filter.mp hw'
              let w : Fin (k + 1) → Bool := fun i => if h : i.val < k then w' ⟨i.val, h⟩ else false
              have hw_init : (fun i : Fin k => w i.castSucc) = w' := by
                funext i; dsimp only [w]; simp [i.isLt]
              have hw_last : w (Fin.last k) = false := by dsimp only [w]; simp
              have h1 : w ∈ survSet (k + 1) ∧ TerrasCramerBallotSurvivalLaw.wordOddCount w = r :=
                (hmem_iff w).mpr (by rw [hw_init, hw_last]; simpa using hw'')
              exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr h1, hw_last⟩, hw_init⟩
          have hS1_card : S1.card = if r = 0 then 0 else
              ((survSet k).filter (fun w' => TerrasCramerBallotSurvivalLaw.wordOddCount w' = r - 1)).card := by
            cases r with
            | zero =>
                simp only [↓reduceIte, Finset.card_eq_zero, S1, Finset.filter_eq_empty_iff]
                intro w hw1 hw_last
                have hS := Finset.mem_filter.mp hw1
                have h1 := (hmem_iff w).mp hS
                simp [hw_last] at h1
            | succ r' =>
                simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
                refine Finset.card_bij (fun w _ => fun i : Fin k => w i.castSucc) ?_ ?_ ?_
                · intro w hw
                  have hwf := Finset.mem_filter.mp hw
                  have hS := Finset.mem_filter.mp hwf.1
                  have h1 := (hmem_iff w).mp hS
                  have htt : (if w (Fin.last k) = true then 1 else 0) = 1 := by simp [hwf.2]
                  rw [htt] at h1
                  exact Finset.mem_filter.mpr ⟨h1.1, by omega⟩
                · intro w₁ hw₁ w₂ hw₂ heq
                  funext i
                  by_cases hi : i.val < k
                  · exact congrFun heq ⟨i.val, hi⟩
                  · have hlast : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
                    rw [hlast, (Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2]
                · intro w' hw'
                  have hw'' := Finset.mem_filter.mp hw'
                  let w : Fin (k + 1) → Bool := fun i => if h : i.val < k then w' ⟨i.val, h⟩ else true
                  have hw_init : (fun i : Fin k => w i.castSucc) = w' := by
                    funext i; dsimp only [w]; simp [i.isLt]
                  have hw_last : w (Fin.last k) = true := by dsimp only [w]; simp
                  have h1 : w ∈ survSet (k + 1) ∧ TerrasCramerBallotSurvivalLaw.wordOddCount w = r' + 1 :=
                    (hmem_iff w).mpr (by rw [hw_init, hw_last]; exact ⟨hw''.1, by simp [hw''.2]⟩)
                  exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr h1, hw_last⟩, hw_init⟩
          calc (if r = 0 then 0 else (blockDPRow k).getD (r - 1) 0) + (blockDPRow k).getD r 0
              = (blockDPRow k).getD r 0 + (if r = 0 then 0 else (blockDPRow k).getD (r - 1) 0) := by
                  rw [add_comm]
            _ = ((survSet k).filter (fun w' => TerrasCramerBallotSurvivalLaw.wordOddCount w' = r)).card +
                  (if r = 0 then 0 else ((survSet k).filter
                    (fun w' => TerrasCramerBallotSurvivalLaw.wordOddCount w' = r - 1)).card) := by
                  by_cases hr0 : r = 0
                  · simp only [hr0, ↓reduceIte, ih 0]
                  · simp only [hr0, ↓reduceIte, ih (r - 1), ih r]
            _ = S0.card + S1.card := by rw [← hS0_card, ← hS1_card]
            _ = S.card := by rw [← Finset.card_union_of_disjoint hS_disj, ← hS_split]
        · simp only [hpow, ↓reduceIte]
          symm
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w hw_mem hw_cnt
          simp only [survSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
          have hle_pow := hw_mem (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          rw [prefixOddCount_self_dp, hw_cnt] at hle_pow
          exact hpow hle_pow
      · simp only [hle, ↓reduceIte]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ heq
        have hlt := wordOddCount_le_dp w
        omega

private theorem list_sum_eq_sum_getD_dp (xs : List ℕ) :
    xs.sum = ∑ r ∈ Finset.range xs.length, xs.getD r 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', list_getD_cons_zero_dp, ih,
        add_comm]
      rfl

/-- Exact constructive equivalence `blockDPNum k = (survSet k).card` for every `k : ℕ`. -/
theorem blockDPNum_eq_survSet_card (k : ℕ) :
    blockDPNum k = (survSet k).card := by
  unfold blockDPNum
  rw [list_sum_eq_sum_getD_dp, blockDPRow_length]
  have hcon :
      (∑ r ∈ Finset.range (k + 1), (blockDPRow k).getD r 0) =
        ∑ r ∈ Finset.range (k + 1),
          ((survSet k).filter (fun w => TerrasCramerBallotSurvivalLaw.wordOddCount w = r)).card :=
    Finset.sum_congr rfl fun r _ => blockDPRow_getD_eq_card_filter_survSet k r
  rw [hcon, ← Finset.card_biUnion]
  · congr 1
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hw, _⟩; exact hw
    · intro hw; exact ⟨TerrasCramerBallotSurvivalLaw.wordOddCount w,
        Nat.lt_succ_of_le (wordOddCount_le_dp w), hw, rfl⟩
  · intro _ _ _ _ hne
    exact Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private def bRow25 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108950, 203505, 147575, 74745, 28333, 8080, 1700, 250, 23, 1]

private def bRow40 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1899474678, 1924081230, 1338809812, 729745534, 329945187, 125874920, 40696860, 11112915, 2536964, 476181, 71660, 8320, 700, 38, 1]

private def bRow50 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 794919136728, 1062193192307, 860128042418, 534471612230, 279964048958, 127093793635, 50528796907, 17659197730, 5422441820, 1457249625, 340427955, 68441600, 11678660, 1659413, 191130, 17150, 1125, 48, 1]

private def bRow75 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6687324379116300569, 8422463637165668214, 6698770120405328714, 4402349516522945455, 2537523188463599594, 1315990052891499259, 622085471536320234, 269739987531101383, 107632279659934487, 39576160893973503, 13410257148231592, 4183446195083398, 1199339107889720, 315168125171958, 75662355499635, 16524756739007, 3266419822335, 580708642070, 92139668925, 12924082530, 1583531250, 166906575, 14830493, 1080430, 61975, 2625, 73, 1]

private def bRow100 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74131102876631444255429073, 77596207712389340352530685, 60403144441743021167935171, 40323880415148560375028075, 24185998374468988399236459, 13334106506292475441000187, 6830997877217370582587740, 3272155246848686900547959, 1471163521455687727424100, 622228060872274349882704, 247881448714709011634462, 93063514162779115363870, 32927631460176261637070, 10975131702405154625334, 3443472018106121227214, 1015904730902856537064, 281436754128640407993, 73089029719242106577, 17758439811547062528, 4027466269131532377, 850289991448523553, 166595315402099635, 30182965299735083, 5035698037977885, 769934005718857, 107269322521015, 13526986341845, 1531513819975, 154155701605, 13627191525, 1041602240, 67447823, 3597855, 151800, 4750, 98, 1]

private theorem blockDPRow_25 : blockDPRow 25 = bRow25 := by decide

private theorem blockDPRow_40 : blockDPRow 40 = bRow40 := by
  have hs : blockDPRowAux 15 (2 ^ 25) bRow25 = bRow40 := by decide
  have h : 40 = 25 + 15 := rfl
  unfold blockDPRow
  rw [h, blockDPRowAux_add 25 15 1 [1], show blockDPRowAux 25 1 [1] = bRow25 from blockDPRow_25]
  simpa using hs

private theorem blockDPRow_50 : blockDPRow 50 = bRow50 := by
  have hs : blockDPRowAux 25 (2 ^ 25) bRow25 = bRow50 := by decide
  have h : 50 = 25 + 25 := rfl
  unfold blockDPRow
  rw [h, blockDPRowAux_add 25 25 1 [1], show blockDPRowAux 25 1 [1] = bRow25 from blockDPRow_25]
  simpa using hs

private theorem blockDPRow_75 : blockDPRow 75 = bRow75 := by
  have hs : blockDPRowAux 25 (2 ^ 50) bRow50 = bRow75 := by decide
  have h : 75 = 50 + 25 := rfl
  unfold blockDPRow
  rw [h, blockDPRowAux_add 50 25 1 [1], show blockDPRowAux 50 1 [1] = bRow50 from blockDPRow_50]
  simpa using hs

private theorem blockDPRow_100 : blockDPRow 100 = bRow100 := by
  have hs : blockDPRowAux 25 (2 ^ 75) bRow75 = bRow100 := by decide
  have h : 100 = 75 + 25 := rfl
  unfold blockDPRow
  rw [h, blockDPRowAux_add 75 25 1 [1], show blockDPRowAux 75 1 [1] = bRow75 from blockDPRow_75]
  simpa using hs

/-- Exact block survival counts `(survSet K).card` and rational upper bounds at horizons
`K = 25, 40, 100`: `|S_{25}| = 573162` (`< 1709 / 100000 * 2^{25}`), `|S_{40}| = 6402835000`
(`< 583 / 100000 * 2^{40}`), and `|S_{100}| = 302560669500543257546172187`
(`< 24 / 100000 * 2^{100}`). -/
theorem blockDPNum_exact_bounds :
    ((survSet 25).card = 573162 ∧ (survSet 25).card * 100000 < 1709 * 2 ^ 25) ∧
    ((survSet 40).card = 6402835000 ∧ (survSet 40).card * 100000 < 583 * 2 ^ 40) ∧
    ((survSet 100).card = 302560669500543257546172187 ∧
      (survSet 100).card * 100000 < 24 * 2 ^ 100) := by
  have h25 : blockDPNum 25 = 573162 := by unfold blockDPNum; rw [blockDPRow_25]; decide
  have h40 : blockDPNum 40 = 6402835000 := by unfold blockDPNum; rw [blockDPRow_40]; decide
  have h100 : blockDPNum 100 = 302560669500543257546172187 := by
    unfold blockDPNum; rw [blockDPRow_100]; decide
  rw [blockDPNum_eq_survSet_card] at h25 h40 h100
  refine ⟨⟨h25, by rw [h25]; norm_num⟩, ⟨h40, by rw [h40]; norm_num⟩, ⟨h100, by rw [h100]; norm_num⟩⟩

section
open scoped Classical

/-- **Exponential `m`-Block Relative Non-Drop Bound (`multiBlockRelativeSurvives_bound_100`)**:
Without any analytic PNT or measure-theoretic framework:
- Modulo `2^(100 * m)`, the exact `m`-block non-drop count satisfies
  `|{n : Fin (2^(100 * m)) | multiBlockRelativeSurvives 100 m n}| * 100000^m ≤ 24^m * 2^(100 * m)`
  (strict `<` for `1 ≤ m`), and the exact density `resProb (100 * m) (multiBlockRelativeSurvives 100 m)`
  equals `(survProb 100)^m ≤ (24 / 100000)^m → 0` as `m → ∞`.
- Likewise at `K = 40` (`≤ (583 / 100000)^m`) and `K = 25` (`≤ (1709 / 100000)^m`).
- Lifting to `[1, X]`, `|probIcc X (multiBlockRelativeSurvives K m) - (survProb K)^m| ≤ 2^(K * m) / X`
  for all `X ≥ 1`. -/
theorem multiBlockRelativeSurvives_bound_100 :
    (∀ m : ℕ,
      ((Finset.univ : Finset (Fin (2 ^ (100 * m)))).filter
          (fun n => multiBlockRelativeSurvives 100 m n.val)).card * 100000 ^ m ≤
        24 ^ m * 2 ^ (100 * m) ∧
      resProb (100 * m) (multiBlockRelativeSurvives 100 m) ≤ ((24 : ℝ) / 100000) ^ m) ∧
    (∀ m : ℕ, 1 ≤ m →
      ((Finset.univ : Finset (Fin (2 ^ (100 * m)))).filter
          (fun n => multiBlockRelativeSurvives 100 m n.val)).card * 100000 ^ m <
        24 ^ m * 2 ^ (100 * m)) ∧
    (∀ m : ℕ,
      resProb (40 * m) (multiBlockRelativeSurvives 40 m) ≤ ((583 : ℝ) / 100000) ^ m ∧
      resProb (25 * m) (multiBlockRelativeSurvives 25 m) ≤ ((1709 : ℝ) / 100000) ^ m) ∧
    Filter.Tendsto (fun m : ℕ => resProb (100 * m) (multiBlockRelativeSurvives 100 m))
      Filter.atTop (nhds 0) ∧
    (∀ K m X : ℕ, 1 ≤ X →
      |probIcc X (multiBlockRelativeSurvives K m) - (survProb K) ^ m| ≤
        (2 : ℝ) ^ (K * m) / (X : ℝ)) := by
  have h100_lt : (survSet 100).card * 100000 < 24 * 2 ^ 100 := blockDPNum_exact_bounds.2.2.2
  have h40_lt : (survSet 40).card * 100000 < 583 * 2 ^ 40 := blockDPNum_exact_bounds.2.1.2
  have h25_lt : (survSet 25).card * 100000 < 1709 * 2 ^ 25 := blockDPNum_exact_bounds.1.2
  have hsurv_le : ∀ (K A B : ℕ), (survSet K).card * B < A * 2 ^ K → 0 < B →
      survProb K ≤ (A : ℝ) / (B : ℝ) := by
    intro K A B hlt hB
    unfold survProb
    have hltR : ((survSet K).card : ℝ) * (B : ℝ) ≤ (A : ℝ) * (2 : ℝ) ^ K := by
      exact_mod_cast hlt.le
    have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    have h2Kpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    rw [div_le_div_iff₀ h2Kpos hBpos]
    exact hltR
  have hs100 : survProb 100 ≤ (24 : ℝ) / 100000 := hsurv_le 100 24 100000 h100_lt (by decide)
  have hs40 : survProb 40 ≤ (583 : ℝ) / 100000 := hsurv_le 40 583 100000 h40_lt (by decide)
  have hs25 : survProb 25 ≤ (1709 : ℝ) / 100000 := hsurv_le 25 1709 100000 h25_lt (by decide)
  have hs100_nn : 0 ≤ survProb 100 := by unfold survProb; positivity
  have hs40_nn : 0 ≤ survProb 40 := by unfold survProb; positivity
  have hs25_nn : 0 ≤ survProb 25 := by unfold survProb; positivity
  have hpow_nat : ∀ m : ℕ,
      ((Finset.univ : Finset (Fin (2 ^ (100 * m)))).filter
          (fun n => multiBlockRelativeSurvives 100 m n.val)).card * 100000 ^ m ≤
        24 ^ m * 2 ^ (100 * m) := by
    intro m
    rw [(card_multiBlockRelativeSurvives_eq 100 m).1, pow_mul 2 100 m, ← mul_pow, ← mul_pow]
    have hbase : (survSet 100).card * 100000 ≤ 24 * 2 ^ 100 := h100_lt.le
    exact Nat.pow_le_pow_left hbase m
  have hpow_nat_strict : ∀ m : ℕ, 1 ≤ m →
      ((Finset.univ : Finset (Fin (2 ^ (100 * m)))).filter
          (fun n => multiBlockRelativeSurvives 100 m n.val)).card * 100000 ^ m <
        24 ^ m * 2 ^ (100 * m) := by
    intro m hm
    rw [(card_multiBlockRelativeSurvives_eq 100 m).1, pow_mul 2 100 m, ← mul_pow, ← mul_pow]
    exact Nat.pow_lt_pow_left h100_lt (by omega)
  refine ⟨fun m => ⟨hpow_nat m, ?_⟩, hpow_nat_strict, ?_, ?_, ?_⟩
  · rw [(card_multiBlockRelativeSurvives_eq 100 m).2]
    exact pow_le_pow_left₀ hs100_nn hs100 m
  · intro m
    rw [(card_multiBlockRelativeSurvives_eq 40 m).2, (card_multiBlockRelativeSurvives_eq 25 m).2]
    exact ⟨pow_le_pow_left₀ hs40_nn hs40 m, pow_le_pow_left₀ hs25_nn hs25 m⟩
  · have heq : (fun m : ℕ => resProb (100 * m) (multiBlockRelativeSurvives 100 m)) =
        fun m : ℕ => (survProb 100) ^ m := by
      funext m; exact (card_multiBlockRelativeSurvives_eq 100 m).2
    rw [heq]
    have hs_lt_one : survProb 100 < 1 := lt_of_le_of_lt hs100 (by norm_num)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hs100_nn hs_lt_one
  · intro K m X hX
    rw [← (card_multiBlockRelativeSurvives_eq K m).2]
    exact probIcc_periodic_sub_resProb_le (K * m) (multiBlockRelativeSurvives K m)
      (fun n q => by rw [mul_comm q]; exact multiBlockRelativeSurvives_add_pow_two K m n q) hX

end

/-! ## Part 3: Exact `3^m` Decoupling on `S_{25}` (`[FH1]` `D_KL → 0` Mechanism) -/

/-- **Exact `3^m` Decoupling Theorem (`compIter_mod_three_pow_indep_of_le_oddCount`)**:
Whenever `m ≤ compOddCount K r`, adding **ANY** multiple `2^K * q` to `r` leaves
`(compIter K (r + 2^K * q))` completely invariant modulo `3^m` (both in `ℕ` and in `ZMod (3^m)`),
because `3^m ∣ 3^(compOddCount K r)` annihilates the `q`-term identically! Consequently:
- any `n` with `n % 2^K = r % 2^K` has `(compIter K n) % 3^m = compIter K (r % 2^K) % 3^m`,
- for any observable `φ : ZMod (3^m) → ℝ`, the fiber average over `q : Fin (2^M)` equals the
  point mass at `(compIter K r : ZMod (3^m))`, completely decoupled from `q mod 3^m`. -/
theorem compIter_mod_three_pow_indep_of_le_oddCount {K r m : ℕ} (hm : m ≤ compOddCount K r) :
    (∀ q : ℕ,
      compIter K (r + 2 ^ K * q) % 3 ^ m = compIter K r % 3 ^ m ∧
      ((compIter K (r + 2 ^ K * q) : ℕ) : ZMod (3 ^ m)) = ((compIter K r : ℕ) : ZMod (3 ^ m))) ∧
    (∀ n : ℕ, n % 2 ^ K = r % 2 ^ K →
      compIter K n % 3 ^ m = compIter K (r % 2 ^ K) % 3 ^ m ∧
      ((compIter K n : ℕ) : ZMod (3 ^ m)) = ((compIter K (r % 2 ^ K) : ℕ) : ZMod (3 ^ m))) ∧
    (∀ (M : ℕ) (φ : ZMod (3 ^ m) → ℝ),
      (∑ q : Fin (2 ^ M), φ ((compIter K (r + 2 ^ K * q.val) : ℕ) : ZMod (3 ^ m))) =
        (2 : ℝ) ^ M * φ ((compIter K r : ℕ) : ZMod (3 ^ m))) := by
  have hdvd : 3 ^ m ∣ 3 ^ compOddCount K r := Nat.pow_dvd_pow 3 hm
  have hmod_nat : ∀ q : ℕ, compIter K (r + 2 ^ K * q) % 3 ^ m = compIter K r % 3 ^ m := by
    intro q
    change (compStep^[K]) (r + 2 ^ K * q) % 3 ^ m = (compStep^[K]) r % 3 ^ m
    rw [compIter_add_pow_two]
    rcases hdvd with ⟨t, ht⟩
    rw [ht, mul_assoc, Nat.add_mul_mod_self_left]
  have hmod_zmod : ∀ q : ℕ,
      ((compIter K (r + 2 ^ K * q) : ℕ) : ZMod (3 ^ m)) = ((compIter K r : ℕ) : ZMod (3 ^ m)) := by
    intro q
    change ((compStep^[K] (r + 2 ^ K * q) : ℕ) : ZMod (3 ^ m)) = _
    rw [compIter_add_pow_two]
    push_cast
    rcases hdvd with ⟨t, ht⟩
    have hzero : ((3 ^ compOddCount K r : ℕ) : ZMod (3 ^ m)) = 0 := by
      rw [ht, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hzero' : ((3 : ZMod (3 ^ m)) ^ compOddCount K r) = 0 := by
      simpa [Nat.cast_pow] using hzero
    rw [hzero', zero_mul, add_zero]
    rfl
  refine ⟨fun q => ⟨hmod_nat q, hmod_zmod q⟩, ?_, ?_⟩
  · intro n hn
    have hm_sub : m ≤ compOddCount K (r % 2 ^ K) := by
      rwa [compOddCount_mod]
    have hdvd_sub : 3 ^ m ∣ 3 ^ compOddCount K (r % 2 ^ K) := Nat.pow_dvd_pow 3 hm_sub
    have hdecomp : n = r % 2 ^ K + 2 ^ K * (n / 2 ^ K) := by
      rw [← hn, Nat.mod_add_div]
    have hn_nat : compIter K n % 3 ^ m = compIter K (r % 2 ^ K) % 3 ^ m := by
      conv_lhs => rw [hdecomp]
      change (compStep^[K]) (r % 2 ^ K + 2 ^ K * (n / 2 ^ K)) % 3 ^ m =
        (compStep^[K]) (r % 2 ^ K) % 3 ^ m
      rw [compIter_add_pow_two]
      rcases hdvd_sub with ⟨t, ht⟩
      rw [ht, mul_assoc, Nat.add_mul_mod_self_left]
    have hn_zmod : ((compIter K n : ℕ) : ZMod (3 ^ m)) =
        ((compIter K (r % 2 ^ K) : ℕ) : ZMod (3 ^ m)) := by
      conv_lhs => rw [hdecomp]
      change ((compStep^[K] (r % 2 ^ K + 2 ^ K * (n / 2 ^ K)) : ℕ) : ZMod (3 ^ m)) = _
      rw [compIter_add_pow_two]
      push_cast
      rcases hdvd_sub with ⟨t, ht⟩
      have hzero : ((3 : ZMod (3 ^ m)) ^ compOddCount K (r % 2 ^ K)) = 0 := by
        rw [show (3 : ZMod (3 ^ m)) = ((3 : ℕ) : ZMod (3 ^ m)) from rfl, ← Nat.cast_pow, ht,
          Nat.cast_mul, ZMod.natCast_self, zero_mul]
      rw [hzero, zero_mul, add_zero]
      rfl
    exact ⟨hn_nat, hn_zmod⟩
  · intro M φ
    have hcon :
        (∑ q : Fin (2 ^ M), φ ((compIter K (r + 2 ^ K * q.val) : ℕ) : ZMod (3 ^ m))) =
          ∑ _q : Fin (2 ^ M), φ ((compIter K r : ℕ) : ZMod (3 ^ m)) :=
      Finset.sum_congr rfl fun q _ => congrArg φ (hmod_zmod q.val)
    rw [hcon, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]

/-- General minimal-odd-count lower bound for `coeffSurvives K r`: whenever `1 ≤ K` and
`3^m₀ < 2^K`, every surviving residue `r` satisfies `m₀ + 1 ≤ compOddCount K r`. -/
theorem coeffSurvives_oddCount_ge_of_pow_lt {K m₀ r : ℕ} (hK : 1 ≤ K) (hlt : 3 ^ m₀ < 2 ^ K)
    (hr : coeffSurvives K r) : m₀ + 1 ≤ compOddCount K r := by
  have hpow : 2 ^ K ≤ 3 ^ compOddCount K r := hr K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩)
  by_contra hlt_odd
  have hle : compOddCount K r ≤ m₀ := by omega
  have hmono : 3 ^ compOddCount K r ≤ 3 ^ m₀ := Nat.pow_le_pow_right (by decide) hle
  omega

/-- **Exact `S_{25}` Minimal Odd-Count Certificate (`coeffSurvives_25_oddCount_ge_16`)**:
Because `3^15 < 2^25 < 3^16`, EVERY `25`-step survivor (`coeffSurvives 25 r`) has at least
`16` odd steps (`16 ≤ compOddCount 25 r`), and likewise `26 ≤ compOddCount 40 r` (`3^25 < 2^40`)
and `64 ≤ compOddCount 100 r` (`3^63 < 2^100`). -/
theorem coeffSurvives_25_oddCount_ge_16 :
    (3 ^ 15 < 2 ^ 25 ∧ 2 ^ 25 < 3 ^ 16) ∧
    (∀ r : ℕ, 2 ^ 25 ≤ 3 ^ compOddCount 25 r → 16 ≤ compOddCount 25 r) ∧
    (∀ r : ℕ, coeffSurvives 25 r → 16 ≤ compOddCount 25 r) ∧
    (∀ r : ℕ, coeffSurvives 40 r → 26 ≤ compOddCount 40 r) ∧
    (∀ r : ℕ, coeffSurvives 100 r → 64 ≤ compOddCount 100 r) := by
  have h25_lo : 3 ^ 15 < 2 ^ 25 := by norm_num
  have h25_hi : 2 ^ 25 < 3 ^ 16 := by norm_num
  have h40_lo : 3 ^ 25 < 2 ^ 40 := by norm_num
  have h100_lo : 3 ^ 63 < 2 ^ 100 := by norm_num
  refine ⟨⟨h25_lo, h25_hi⟩, ?_, ?_, ?_, ?_⟩
  · intro r hpow
    by_contra hbad
    have hle : compOddCount 25 r ≤ 15 := by omega
    have hmono : 3 ^ compOddCount 25 r ≤ 3 ^ 15 := Nat.pow_le_pow_right (by decide) hle
    omega
  · exact fun r hr => coeffSurvives_oddCount_ge_of_pow_lt (by decide) h25_lo hr
  · exact fun r hr => coeffSurvives_oddCount_ge_of_pow_lt (by decide) h40_lo hr
  · exact fun r hr => coeffSurvives_oddCount_ge_of_pow_lt (by decide) h100_lo hr

/-- **Complete `S_{25}` `3^m` Decoupling Theorem (`s25_mod_three_pow_decoupling`)**:
For EVERY `S_{25}` survivor `r` (`coeffSurvives 25 r`), EVERY `m ≤ 16` (in particular `mod 3`,
`mod 9`, `mod 27`, up to `mod 3^{16}`), and EVERY `q : ℕ`, shifting `r` by `2^{25} * q` leaves
`compIter 25 (r + 2^{25} * q) % 3^m` (and its `ZMod (3^m)` class) **100% INVARIANT**, explaining
rigorously why `T^{25}(S_{25}) mod 9` forgets `q` completely and equilibrates solely via the `2`-adic
Haar marginal on `S_{25}`! Likewise `coeffSurvives 100 r` annihilates all `m ≤ 64`. -/
theorem s25_mod_three_pow_decoupling :
    (∀ r m q : ℕ, coeffSurvives 25 r → m ≤ 16 →
      compIter 25 (r + 2 ^ 25 * q) % 3 ^ m = compIter 25 r % 3 ^ m ∧
      ((compIter 25 (r + 2 ^ 25 * q) : ℕ) : ZMod (3 ^ m)) = ((compIter 25 r : ℕ) : ZMod (3 ^ m))) ∧
    (∀ r q : ℕ, coeffSurvives 25 r →
      compIter 25 (r + 2 ^ 25 * q) % 3 = compIter 25 r % 3 ∧
      compIter 25 (r + 2 ^ 25 * q) % 9 = compIter 25 r % 9 ∧
      compIter 25 (r + 2 ^ 25 * q) % 27 = compIter 25 r % 27) ∧
    (∀ r m q : ℕ, coeffSurvives 100 r → m ≤ 64 →
      compIter 100 (r + 2 ^ 100 * q) % 3 ^ m = compIter 100 r % 3 ^ m ∧
      ((compIter 100 (r + 2 ^ 100 * q) : ℕ) : ZMod (3 ^ m)) = ((compIter 100 r : ℕ) : ZMod (3 ^ m))) := by
  have h16 : ∀ r m q : ℕ, coeffSurvives 25 r → m ≤ 16 →
      compIter 25 (r + 2 ^ 25 * q) % 3 ^ m = compIter 25 r % 3 ^ m ∧
      ((compIter 25 (r + 2 ^ 25 * q) : ℕ) : ZMod (3 ^ m)) = ((compIter 25 r : ℕ) : ZMod (3 ^ m)) := by
    intro r m q hr hm
    have ho : 16 ≤ compOddCount 25 r := coeffSurvives_25_oddCount_ge_16.2.2.1 r hr
    exact (compIter_mod_three_pow_indep_of_le_oddCount (hm.trans ho)).1 q
  refine ⟨h16, ?_, ?_⟩
  · intro r q hr
    refine ⟨?_, ?_, ?_⟩
    · simpa only [pow_one] using (h16 r 1 q hr (by decide)).1
    · simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using (h16 r 2 q hr (by decide)).1
    · simpa only [show (3 : ℕ) ^ 3 = 27 by decide] using (h16 r 3 q hr (by decide)).1
  · intro r m q hr hm
    have ho : 64 ≤ compOddCount 100 r := coeffSurvives_25_oddCount_ge_16.2.2.2.2 r hr
    exact (compIter_mod_three_pow_indep_of_le_oddCount (hm.trans ho)).1 q

/-! ## Part 4: Master Capstone -/

section
open scoped Classical

/-- **Master Capstone (`block_renewal_independence_and_adic_decoupling_master`)**:
Unifies all three mechanisms explaining `[FG1] + [FH1]`:
1. Exact `2^K`-block shift law (`compIter_add_two_pow`), `ZMod (2^M)` shift bijection
   (`block_shift_bijection_zmod`), product cardinality `|A| * |B|` (`block_product_card_eq`),
   zero inter-block covariance (`block_covariance_zero`), and identical conditional relative drop
   fraction `1 - survProb M` for every individual survivor `r ∈ S_{25}` and nonempty pool
   (`block_conditional_drop_fraction_eq`).
2. Exact `m`-block relative survival count `|S_K|^m` modulo `2^(K * m)` and pure constructive
   exponential decay `≤ (24 / 100000)^m → 0` at `K = 100` (`|S_{25}| = 573162`, `|S_{40}|`, `|S_{100}|`)
   without measure-theoretic machinery (`card_multiBlockRelativeSurvives_eq`,
   `multiBlockRelativeSurvives_bound_100`).
3. Exact `3^m` decoupling whenever `m ≤ compOddCount K r` and minimal odd-count threshold
   `16 ≤ compOddCount 25 r` (`3^15 < 2^25 < 3^16`), proving `T^{25}(r + 2^{25} q) mod 3^m`
   is completely invariant for all `m ≤ 16` (`mod 3`, `mod 9`, `mod 27`, up to `3^{16}`) on every
   `r ∈ S_{25}` (`compIter_mod_three_pow_indep_of_le_oddCount`, `s25_mod_three_pow_decoupling`). -/
theorem block_renewal_independence_and_adic_decoupling_master :
    (∀ K r q : ℕ, compIter K (r + 2 ^ K * q) = compIter K r + 3 ^ compOddCount K r * q) ∧
    (∀ K r M : ℕ, Function.Bijective
      (fun q : ZMod (2 ^ M) => ((compIter K (r + 2 ^ K * q.val) : ℕ) : ZMod (2 ^ M)))) ∧
    (∀ K M : ℕ,
      (∀ f : Fin (2 ^ K) → ℝ, ∀ g : Fin (2 ^ M) → ℝ,
        let μ₁ := (∑ r : Fin (2 ^ K), f r) / (2 : ℝ) ^ K
        let μ₂ := (∑ y : Fin (2 ^ M), g y) / (2 : ℝ) ^ M
        (∑ n : Fin (2 ^ (K + M)),
            (f ⟨n.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ - μ₁) *
              (g ⟨compIter K n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩ - μ₂)) /
            (2 : ℝ) ^ (K + M) = 0) ∧
      (∀ r : ℕ,
        (((Finset.univ : Finset (Fin (2 ^ M))).filter
            (fun q : Fin (2 ^ M) => ¬ coeffSurvives M (compIter K (r + 2 ^ K * q.val)))).card : ℝ) /
            (2 : ℝ) ^ M =
          1 - survProb M)) ∧
    (∀ m : ℕ,
      resProb (100 * m) (multiBlockRelativeSurvives 100 m) = (survProb 100) ^ m ∧
      resProb (100 * m) (multiBlockRelativeSurvives 100 m) ≤ ((24 : ℝ) / 100000) ^ m) ∧
    ((survSet 25).card = 573162 ∧
      ∀ r m q : ℕ, coeffSurvives 25 r → m ≤ 16 →
        compIter 25 (r + 2 ^ 25 * q) % 3 ^ m = compIter 25 r % 3 ^ m ∧
        ((compIter 25 (r + 2 ^ 25 * q) : ℕ) : ZMod (3 ^ m)) = ((compIter 25 r : ℕ) : ZMod (3 ^ m))) := by
  refine ⟨fun K r q => (compIter_add_two_pow K r q).1,
    fun K r M => (block_shift_bijection_zmod K r M).1,
    fun K M => ⟨fun f g => (block_covariance_zero K M f g).1,
      fun r => ((block_conditional_drop_fraction_eq K M).1 r).2⟩,
    fun m => ⟨?_, (multiBlockRelativeSurvives_bound_100.1 m).2⟩,
    ⟨blockDPNum_exact_bounds.1.1, s25_mod_three_pow_decoupling.1⟩⟩
  exact (card_multiBlockRelativeSurvives_eq 100 m).2

end

end BlockRenewalIndependenceAndAdicDecouplingTheorem

end Collatz

end
