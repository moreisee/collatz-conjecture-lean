module

public import Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity
public import Collatz.TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
public import Collatz.UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Zero-Data Binary-Tree + Kronecker-Packed Prime Certification Engine (`k = 5` and `k = 6`)

This module provides the shared public zero-data spectral-contraction certification engine for
closing the complete `k_min = 5` prime tier (`131 ≤ p ≤ 251`) and opening the `k_min = 6` prime
tier (`p = 257`, `L = 16`):

1. **`certK5Fast` & `trace_gramMat_syrCenteredR_pow5_lt_of_cert`**:
   Computes exact fixed-point ceiling envelopes `U₁, U₂, U₃` (`O(L log p)` binary-tree row
   accumulation + `O(p^2)` Kronecker Horner column packing, zero stored matrices!) and certifies
   `(gramMat (syrCenteredR p 3 L ^ 5)).trace < num / den` via `P^5 = P^3 · P^2`.
2. **`certK6Fast` & `trace_gramMat_syrCenteredR_pow6_lt_of_cert`**:
   Reuses the same `U₃` upper envelope with zero extra matrix multiplications (`P^6 = P^3 · P^3`),
   certifying `(gramMat (syrCenteredR p 3 L ^ 6)).trace < num / den`.
3. **`checkSyrOrder` / `syrOrder_eq_of_check` & `syr_prime_contraction_of_trace_lt`**:
   Certifies `syrOrder p = L` and lifts any strict trace bound `< r < 1` at stride `k` to
   unconditional exponential `χ²`, total-variation, and KL-divergence contraction to uniform
   on `ZMod p`.
-/

@[expose] public section

namespace ZeroDataKMinFiveAndSixPrimeEngine

open scoped BigOperators
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open SyracusePrimeModulusSpectralGapAndSingularity
open UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder

/-- Complete binary tree of depth `d` for `O(log p)` zero-data row accumulation. -/
inductive BTree
  | leaf (v : ℕ)
  | node (l r : BTree)

/-- Zero-initialized binary tree of depth `d`. -/
def btZero : ℕ → BTree
  | 0 => BTree.leaf 0
  | d + 1 =>
      let sub := btZero d
      BTree.node sub sub

/-- Point addition at leaf `idx` in a depth-`d` binary tree. -/
def btAdd : ℕ → ℕ → ℕ → BTree → BTree
  | 0, _, val, BTree.leaf v => BTree.leaf (Nat.add v val)
  | d + 1, idx, val, BTree.node l r =>
      let half := Nat.pow 2 d
      if Nat.blt idx half then
        BTree.node (btAdd d idx val l) r
      else
        BTree.node l (btAdd d (Nat.sub idx half) val r)
  | _, _, _, t => t

/-- Linear-time flattening of a `BTree` into a `List ℕ`. -/
def btToListAux : BTree → List ℕ → List ℕ
  | BTree.leaf v, acc => v :: acc
  | BTree.node l r, acc => btToListAux l (btToListAux r acc)

/-- `O(L log p)` Syracuse transition row accumulator using `BTree`. -/
def syrRowLoopBT (p d inv2 : ℕ) : ℕ → ℕ → ℕ → BTree → BTree
  | 0, _, _, acc => acc
  | r + 1, cur, pw, acc =>
      let nxt := Nat.mod (Nat.mul cur inv2) p
      let pw' := Nat.div pw 2
      syrRowLoopBT p d inv2 r nxt pw' (btAdd d nxt pw' acc)

/-- Scaled ceiling upper-envelope row `⌈S · P(x, ·)⌉`. -/
def syrRowUpper (p d L inv2 S D x : ℕ) : List ℕ :=
  let t := syrRowLoopBT p d inv2 L (Nat.mod (Nat.add (Nat.mul 3 x) 1) p) (Nat.pow 2 L) (btZero d)
  let raw := (btToListAux t []).take p
  let Dm1 := Nat.sub D 1
  raw.map (fun v => Nat.div (Nat.add (Nat.mul S v) Dm1) D)

/-- Scaled ceiling upper-envelope matrix `U₁ ≈ S · P`. -/
def syrMatUpper (p d L inv2 S D : ℕ) : List (List ℕ) :=
  (List.range p).map (fun x => syrRowUpper p d L inv2 S D x)

/-- Forward base-`B` polynomial packing of a row `∑ a_k B^k`. -/
def packFwdAux (B : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | a :: as, pw, acc => packFwdAux B as (Nat.mul pw B) (Nat.add acc (Nat.mul a pw))

/-- Single Horner step for reverse column packing. -/
def packColsStep (B : ℕ) : List ℕ → List ℕ → List ℕ
  | [], [] => []
  | acc :: accs, x :: xs => Nat.add (Nat.mul acc B) x :: packColsStep B accs xs
  | _, _ => []

/-- Reverse base-`B` column packing `∑ b_k B^(p-1-k)` for every column of `M`. -/
def packCols (B : ℕ) : List (List ℕ) → List ℕ → List ℕ
  | [], accs => accs
  | row :: rows, accs => packCols B rows (packColsStep B accs row)

/-- Exact dot product extracted from Kronecker polynomial multiplication in `O(1)` big-int ops. -/
def dotPack (B Bpow pA pB : ℕ) : ℕ :=
  Nat.mod (Nat.div (Nat.mul pA pB) Bpow) B

/-- Single row of ceiling matrix multiplication `⌈(rA · Bmat) / S⌉`. -/
def mulRowCeilPack (B Bpow S Sm1 pA : ℕ) : List ℕ → List ℕ
  | [] => []
  | pB :: bs =>
      let v := dotPack B Bpow pA pB
      Nat.div (Nat.add v Sm1) S :: mulRowCeilPack B Bpow S Sm1 pA bs

/-- Ceiling matrix multiplication `⌈(LA · LB) / S⌉` using pre-packed columns `pBT`. -/
def matMulCeilPack (B Bpow S : ℕ) (pBT : List ℕ) (LA : List (List ℕ)) : List (List ℕ) :=
  let Sm1 := Nat.sub S 1
  LA.map (fun rA => mulRowCeilPack B Bpow S Sm1 (packFwdAux B rA 1 0) pBT)

/-- Row sum of squares of Kronecker dot products. -/
def sumSqRowPack (B Bpow pA : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | pB :: rest, acc =>
      let v := dotPack B Bpow pA pB
      sumSqRowPack B Bpow pA rest (Nat.add acc (Nat.mul v v))

/-- Total Frobenius norm squared `∑_{x,y} ((LA · LB)_{x,y})^2` using pre-packed columns `pBT`. -/
def sumSqMatPack (B Bpow : ℕ) (pBT : List ℕ) : List (List ℕ) → ℕ → ℕ
  | [], acc => acc
  | rA :: rsA, acc =>
      sumSqMatPack B Bpow pBT rsA (sumSqRowPack B Bpow (packFwdAux B rA 1 0) pBT acc)

/-- Zero-data `k = 5` Frobenius contraction kernel (`P^5 = P^3 · P^2`). -/
def certK5Fast (p d L inv2 S B Bpow num den : ℕ) : Bool :=
  let D := Nat.sub (Nat.pow 2 L) 1
  let U1 := syrMatUpper p d L inv2 S D
  let pU1T := packCols B U1 (List.replicate p 0)
  let U2 := matMulCeilPack B Bpow S pU1T U1
  let U3 := matMulCeilPack B Bpow S pU1T U2
  let pU2T := packCols B U2 (List.replicate p 0)
  let tot5 := sumSqMatPack B Bpow pU2T U3 0
  let S4 := Nat.pow S 4
  Nat.blt (Nat.mul den tot5) (Nat.mul (Nat.add num den) S4)

/-- Zero-data `k = 6` Frobenius contraction kernel (`P^6 = P^3 · P^3`). -/
def certK6Fast (p d L inv2 S B Bpow num den : ℕ) : Bool :=
  let D := Nat.sub (Nat.pow 2 L) 1
  let U1 := syrMatUpper p d L inv2 S D
  let pU1T := packCols B U1 (List.replicate p 0)
  let U2 := matMulCeilPack B Bpow S pU1T U1
  let U3 := matMulCeilPack B Bpow S pU1T U2
  let pU3T := packCols B U3 (List.replicate p 0)
  let tot6 := sumSqMatPack B Bpow pU3T U3 0
  let S4 := Nat.pow S 4
  Nat.blt (Nat.mul den tot6) (Nat.mul (Nat.add num den) S4)

/-- Boolean kernel checker for `syrOrder p = L`. -/
def checkSyrOrder (p L : ℕ) : Bool :=
  (2 ^ L % p == 1) && ((List.range L).all fun m => m == 0 || ((2 ^ m) % p != 1))

private def btShape : ℕ → BTree → Prop
  | 0, BTree.leaf _ => True
  | d + 1, BTree.node l r => btShape d l ∧ btShape d r
  | _, _ => False

private def btGet : ℕ → ℕ → BTree → ℕ
  | 0, _, BTree.leaf v => v
  | d + 1, idx, BTree.node l r =>
      if idx < 2 ^ d then btGet d idx l else btGet d (idx - 2 ^ d) r
  | _, _, _ => 0

private theorem btZero_spec (d : ℕ) :
    btShape d (btZero d) ∧ ∀ j : ℕ, btGet d j (btZero d) = 0 := by
  induction d with
  | zero => exact ⟨trivial, fun _ => rfl⟩
  | succ d ih =>
      refine ⟨⟨ih.1, ih.1⟩, fun j => ?_⟩
      dsimp only [btZero, btGet]
      split_ifs <;> exact ih.2 _

private theorem btAdd_node (d idx val : ℕ) (l r : BTree) :
    btAdd (d + 1) idx val (BTree.node l r) =
      if idx < 2 ^ d then BTree.node (btAdd d idx val l) r
      else BTree.node l (btAdd d (idx - 2 ^ d) val r) := by
  dsimp only [btAdd]
  by_cases h : idx < 2 ^ d
  · have hb : Nat.blt idx (Nat.pow 2 d) = true := Nat.blt_eq.mpr h
    simp only [hb, h, ↓reduceIte]
  · have hb : Nat.blt idx (Nat.pow 2 d) = false := Bool.eq_false_iff.mpr fun ht => h (Nat.blt_eq.mp ht)
    simp only [hb, h, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem btAdd_spec (d idx val : ℕ) (t : BTree)
    (ht : btShape d t) (hidx : idx < 2 ^ d) :
    btShape d (btAdd d idx val t) ∧
    ∀ j : ℕ, j < 2 ^ d → btGet d j (btAdd d idx val t) = btGet d j t + (if idx = j then val else 0) := by
  induction d generalizing idx t with
  | zero =>
      cases t with
      | leaf v =>
          refine ⟨trivial, fun j hj => ?_⟩
          have h1 : idx = 0 := by simpa using hidx
          have h2 : j = 0 := by simpa using hj
          subst h1; subst h2; rfl
      | node _ _ => exact False.elim ht
  | succ d ih =>
      cases t with
      | leaf _ => exact False.elim ht
      | node l r =>
          rcases ht with ⟨hl, hr⟩
          have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; ring
          rw [btAdd_node]
          by_cases hlt : idx < 2 ^ d
          · simp only [hlt, ↓reduceIte]
            have ⟨hsl, hgl⟩ := ih idx l hl hlt
            refine ⟨⟨hsl, hr⟩, fun j hj => ?_⟩
            dsimp only [btGet]
            by_cases hjlt : j < 2 ^ d
            · simp only [hjlt, ↓reduceIte]; exact hgl j hjlt
            · simp only [hjlt, ↓reduceIte, show idx ≠ j by omega, add_zero]
          · simp only [hlt, ↓reduceIte]
            have ⟨hsr, hgr⟩ := ih (idx - 2 ^ d) r hr (by omega)
            refine ⟨⟨hl, hsr⟩, fun j hj => ?_⟩
            dsimp only [btGet]
            by_cases hjlt : j < 2 ^ d
            · simp only [hjlt, ↓reduceIte, show idx ≠ j by omega, add_zero]
            · simp only [hjlt, ↓reduceIte]
              have h := hgr (j - 2 ^ d) (by omega)
              have hiff : idx - 2 ^ d = j - 2 ^ d ↔ idx = j := by omega
              simpa [hiff] using h

private theorem btToListAux_append (t : BTree) (acc : List ℕ) :
    btToListAux t acc = btToListAux t [] ++ acc := by
  induction t generalizing acc with
  | leaf v => rfl
  | node l r ihl ihr =>
      dsimp only [btToListAux]
      rw [ihl (btToListAux r acc), ihl (btToListAux r []), ihr acc, List.append_assoc]

private theorem btToListAux_spec (d : ℕ) (t : BTree) (ht : btShape d t) :
    (btToListAux t []).length = 2 ^ d ∧
    ∀ j : ℕ, j < 2 ^ d → (btToListAux t []).getD j 0 = btGet d j t := by
  induction d generalizing t with
  | zero =>
      cases t with
      | leaf v =>
          refine ⟨rfl, fun j hj => ?_⟩
          have : j = 0 := by simpa using hj
          subst this; rfl
      | node _ _ => exact False.elim ht
  | succ d ih =>
      cases t with
      | leaf _ => exact False.elim ht
      | node l r =>
          rcases ht with ⟨hl, hr⟩
          have ⟨hll, hgl⟩ := ih l hl
          have ⟨hlr, hgr⟩ := ih r hr
          have hcat : btToListAux (BTree.node l r) [] = btToListAux l [] ++ btToListAux r [] := by
            dsimp only [btToListAux]; exact btToListAux_append l _
          rw [hcat]
          have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; ring
          refine ⟨by rw [List.length_append, hll, hlr, hpow], fun j hj => ?_⟩
          dsimp only [btGet]
          by_cases hjlt : j < 2 ^ d
          · simp only [hjlt, ↓reduceIte]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hll ▸ hjlt),
              ← List.getD_eq_getElem?_getD]
            exact hgl j hjlt
          · simp only [hjlt, ↓reduceIte]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              hll, ← List.getD_eq_getElem?_getD]
            exact hgr (j - 2 ^ d) (by omega)

private theorem syrRowLoopBT_spec {p d : ℕ} [NeZero p] (hpd : p ≤ 2 ^ d) (inv2 : ℕ)
    (hinv2 : (2 : ZMod p)⁻¹ = (inv2 : ZMod p))
    (z₀ : ZMod p) (cur₀ : ℕ) (hcur : (cur₀ : ZMod p) = z₀)
    (k : ℕ) (acc : BTree) (hacc : btShape d acc) :
    btShape d (syrRowLoopBT p d inv2 k (cur₀ % p) (2 ^ k) acc) ∧
    ∀ j : ℕ, j < p →
      (btGet d j (syrRowLoopBT p d inv2 k (cur₀ % p) (2 ^ k) acc) : ℝ) =
        (btGet d j acc : ℝ) +
        ∑ v ∈ Finset.Icc 1 k,
          if z₀ * (2 : ZMod p)⁻¹ ^ v = (j : ZMod p) then ((2 ^ (k - v) : ℕ) : ℝ) else 0 := by
  induction k generalizing z₀ cur₀ acc with
  | zero =>
      refine ⟨hacc, fun j _ => ?_⟩
      have hemp : Finset.Icc 1 0 = ∅ := by decide
      rw [hemp, Finset.sum_empty, add_zero]; rfl
  | succ k ih =>
      dsimp only [syrRowLoopBT]
      let nxt := Nat.mod (Nat.mul (cur₀ % p) inv2) p
      have hpw : Nat.div (2 ^ (k + 1)) 2 = 2 ^ k := by
        change 2 ^ (k + 1) / 2 = 2 ^ k
        rw [pow_succ', Nat.mul_div_right _ (by decide : 0 < 2)]
      have hnxt_lt : nxt < p := Nat.mod_lt _ (NeZero.pos p)
      have ⟨hacc', hget'⟩ := btAdd_spec d nxt (2 ^ k) acc hacc (lt_of_lt_of_le hnxt_lt hpd)
      have hcast_nxt : (nxt : ZMod p) = z₀ * (2 : ZMod p)⁻¹ := by
        dsimp only [nxt]
        change ((cur₀ % p * inv2) % p : ZMod p) = _
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, hcur, ← hinv2]
      have hrec := ih (z₀ * (2 : ZMod p)⁻¹) nxt hcast_nxt (btAdd d nxt (2 ^ k) acc) hacc'
      rw [Nat.mod_eq_of_lt hnxt_lt] at hrec
      rw [hpw]
      refine ⟨hrec.1, fun j hj => ?_⟩
      rw [hrec.2 j hj, hget' j (lt_of_lt_of_le hj hpd), Nat.cast_add]
      have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hcond1 : nxt = j ↔ z₀ * (2 : ZMod p)⁻¹ ^ 1 = (j : ZMod p) := by
        rw [pow_one]
        constructor
        · intro h; have hz := congrArg (fun n : ℕ => (n : ZMod p)) h; rwa [hcast_nxt] at hz
        · intro hz; rw [← hcast_nxt] at hz
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt hnxt_lt, ZMod.val_natCast_of_lt hj] at hv
          exact hv
      have hterm1 : ((if nxt = j then 2 ^ k else 0 : ℕ) : ℝ) =
          if z₀ * (2 : ZMod p)⁻¹ ^ 1 = (j : ZMod p) then ((2 ^ (k + 1 - 1) : ℕ) : ℝ) else 0 := by
        by_cases hc : z₀ * (2 : ZMod p)⁻¹ ^ 1 = (j : ZMod p)
        · simp only [hcond1.mpr hc, hc, ↓reduceIte, Nat.add_sub_cancel]
        · have hne : nxt ≠ j := fun h => hc (hcond1.mp h)
          simp only [hne, hc, ↓reduceIte, Nat.cast_zero]
      have htail :
          ∑ v ∈ Finset.Icc 2 (k + 1),
            (if z₀ * (2 : ZMod p)⁻¹ ^ v = (j : ZMod p) then ((2 ^ (k + 1 - v) : ℕ) : ℝ) else 0) =
          ∑ v ∈ Finset.Icc 1 k,
            (if (z₀ * (2 : ZMod p)⁻¹) * (2 : ZMod p)⁻¹ ^ v = (j : ZMod p) then
              ((2 ^ (k - v) : ℕ) : ℝ) else 0) := by
        refine Finset.sum_bij (fun v _ => v - 1) ?_ ?_ ?_ ?_
        · intro v hv; simp only [Finset.mem_Icc] at hv ⊢; omega
        · intro v₁ hv₁ v₂ hv₂ h; simp only [Finset.mem_Icc] at hv₁ hv₂; omega
        · intro v hv; simp only [Finset.mem_Icc] at hv
          exact ⟨v + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro v hv; simp only [Finset.mem_Icc] at hv
          have hpowv : z₀ * (2 : ZMod p)⁻¹ ^ v = (z₀ * (2 : ZMod p)⁻¹) * (2 : ZMod p)⁻¹ ^ (v - 1) := by
            conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ']
            ring
          rw [hpowv, show k + 1 - v = k - (v - 1) by omega]
      rw [hterm1, ← htail]; ring

private def finEquivZMod (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun i := (i.val : ZMod p)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv i := by simp only [Fin.ext_iff, ZMod.val_natCast]; exact Nat.mod_eq_of_lt i.isLt
  right_inv z := ZMod.natCast_zmod_val z

private theorem getD_map_range {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

private theorem packFwdAux_eq {p : ℕ} {l : List ℕ} (hl : l.length = p) (B pw acc : ℕ) :
    packFwdAux B l pw acc = acc + pw * ∑ i : Fin p, l.getD i.val 0 * B ^ i.val := by
  induction p generalizing l pw acc with
  | zero =>
      have h0 : l = [] := List.length_eq_zero_iff.mp hl
      subst h0; simp [packFwdAux]
  | succ p ih =>
      cases l with
      | nil => simp at hl
      | cons a as =>
          simp only [List.length_cons, Nat.succ.injEq] at hl
          rw [Fin.sum_univ_succ]
          dsimp only [packFwdAux]
          rw [ih hl]
          simp only [List.getD_cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, List.getD_cons_succ]
          have hpow : ∀ i : Fin p, as.getD i.val 0 * B ^ (i.val + 1) = B * (as.getD i.val 0 * B ^ i.val) := by
            intro i; rw [pow_succ']; ring
          simp_rw [hpow, ← Finset.mul_sum]
          change acc + a * pw + pw * B * _ = acc + pw * (a + B * _)
          ring

private theorem packColsStep_spec (B : ℕ) :
    ∀ (accs row : List ℕ), accs.length = row.length →
      (packColsStep B accs row).length = accs.length ∧
      ∀ j : ℕ, j < accs.length →
        (packColsStep B accs row).getD j 0 = accs.getD j 0 * B + row.getD j 0 := by
  intro accs
  induction accs with
  | nil =>
      intro row h
      cases row with
      | nil => exact ⟨rfl, fun j hj => by simp at hj⟩
      | cons _ _ => simp at h
  | cons a as ih =>
      intro row h
      cases row with
      | nil => simp at h
      | cons x xs =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          have ⟨hlen, hget⟩ := ih xs h
          refine ⟨by simp [packColsStep, hlen], fun j hj => ?_⟩
          cases j with
          | zero => rfl
          | succ j =>
              simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
              simpa [packColsStep] using hget j hj

private theorem packCols_spec (B p : ℕ) :
    ∀ (M : List (List ℕ)) (accs : List ℕ),
      accs.length = p →
      (∀ r ∈ M, r.length = p) →
      (packCols B M accs).length = p ∧
      ∀ j : Fin p,
        (packCols B M accs).getD j.val 0 =
          accs.getD j.val 0 * B ^ M.length +
          ∑ i : Fin M.length, (M.getD i.val []).getD j.val 0 * B ^ (M.length - 1 - i.val) := by
  intro M
  induction M with
  | nil =>
      intro accs ha _
      refine ⟨ha, fun j => by simp [packCols]⟩
  | cons row rows ih =>
      intro accs ha hrows
      have hrow_len : row.length = p := hrows row List.mem_cons_self
      have ⟨hstep_len, hstep_get⟩ := packColsStep_spec B accs row (ha.trans hrow_len.symm)
      have ⟨hlen, hget⟩ := ih (packColsStep B accs row) (hstep_len.trans ha)
        (fun r hr => hrows r (List.mem_cons_of_mem _ hr))
      refine ⟨hlen, fun j => ?_⟩
      dsimp only [packCols]
      rw [hget j, hstep_get j.val (ha ▸ j.isLt)]
      conv_rhs => dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]
      simp only [List.getD_cons_zero, Fin.val_zero, Nat.sub_zero, Fin.val_succ, List.getD_cons_succ]
      have hmul : (accs.getD j.val 0 * B + row.getD j.val 0) * B ^ rows.length =
          accs.getD j.val 0 * B ^ (rows.length + 1) + row.getD j.val 0 * B ^ rows.length := by
        rw [pow_succ']; ring
      rw [hmul, Nat.add_assoc]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2; omega

private theorem dotPack_eq_sum {p B : ℕ} (hp : 1 ≤ p) (hB : 0 < B)
    (a b : Fin p → ℕ) (hbound : (∑ i : Fin p, a i) * (∑ j : Fin p, b j) < B) :
    dotPack B (B ^ (p - 1))
      (∑ i : Fin p, a i * B ^ i.val)
      (∑ j : Fin p, b j * B ^ (p - 1 - j.val)) =
      ∑ k : Fin p, a k * b k := by
  have hprod :
      (∑ i : Fin p, a i * B ^ i.val) * (∑ j : Fin p, b j * B ^ (p - 1 - j.val)) =
      ∑ ij : Fin p × Fin p, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [pow_add]; ring
  let sLt := (Finset.univ : Finset (Fin p × Fin p)).filter (fun ij => ij.1.val < ij.2.val)
  let sGe := (Finset.univ : Finset (Fin p × Fin p)).filter (fun ij => ¬ ij.1.val < ij.2.val)
  let sEq := sGe.filter (fun ij => ij.1.val = ij.2.val)
  let sGt := sGe.filter (fun ij => ij.1.val ≠ ij.2.val)
  let L := ∑ ij ∈ sLt, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val))
  let M := ∑ k : Fin p, a k * b k
  let H := ∑ ij ∈ sGt, a ij.1 * b ij.2 * B ^ (ij.1.val - ij.2.val - 1)
  have hpart1 :
      (∑ ij : Fin p × Fin p, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val))) =
      L + ∑ ij ∈ sGe, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hpart2 :
      (∑ ij ∈ sGe, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val))) =
      (∑ ij ∈ sEq, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val))) +
      (∑ ij ∈ sGt, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val))) :=
    (Finset.sum_filter_add_sum_filter_not sGe (fun ij => ij.1.val = ij.2.val) _).symm
  have hEq :
      (∑ ij ∈ sEq, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val))) = M * B ^ (p - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun ij _ => ij.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro ij₁ h1 ij₂ h2 heq
      have h1e := (Finset.mem_filter.mp h1).2
      have h2e := (Finset.mem_filter.mp h2).2
      exact Prod.ext heq (Fin.ext (by omega))
    · intro k _; exact ⟨(k, k), by simp [sEq, sGe], rfl⟩
    · intro ij hij
      have heq := (Finset.mem_filter.mp hij).2
      have hsub : ij.1.val + (p - 1 - ij.2.val) = p - 1 := by have := ij.2.isLt; omega
      rw [hsub, Fin.ext heq.symm]
  have hGt :
      (∑ ij ∈ sGt, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val))) = (H * B) * B ^ (p - 1) := by
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hge : ¬ ij.1.val < ij.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hij).1).2
    have hne : ij.1.val ≠ ij.2.val := (Finset.mem_filter.mp hij).2
    have hexp : ij.1.val + (p - 1 - ij.2.val) = (ij.1.val - ij.2.val - 1) + 1 + (p - 1) := by
      have := ij.2.isLt; omega
    rw [hexp, pow_add, pow_add, pow_one]; ring
  have hsum_all : (∑ ij : Fin p × Fin p, a ij.1 * b ij.2) = (∑ i : Fin p, a i) * (∑ j : Fin p, b j) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  have hM_lt : M < B := by
    have hle : M ≤ ∑ ij : Fin p × Fin p, a ij.1 * b ij.2 := by
      have heq_m : M = ∑ ij ∈ sEq, a ij.1 * b ij.2 := by
        symm
        refine Finset.sum_bij (fun ij _ => ij.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro ij₁ h1 ij₂ h2 heq
          have h1e := (Finset.mem_filter.mp h1).2
          have h2e := (Finset.mem_filter.mp h2).2
          exact Prod.ext heq (Fin.ext (by omega))
        · intro k _; exact ⟨(k, k), by simp [sEq, sGe], rfl⟩
        · intro ij hij; rw [Fin.ext (Finset.mem_filter.mp hij).2.symm]
      rw [heq_m]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact lt_of_le_of_lt (le_trans hle (le_of_eq hsum_all)) hbound
  have hL_lt : L < B ^ (p - 1) := by
    by_cases hp1 : p = 1
    · subst hp1
      have hemp : sLt = ∅ := by
        ext ⟨i, j⟩; simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := i.isLt; have := j.isLt; omega
      simp [L, hemp]
    · have hterm : ∀ ij ∈ sLt, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val)) ≤
          a ij.1 * b ij.2 * B ^ (p - 2) := by
        intro ij hij
        have hlt : ij.1.val < ij.2.val := (Finset.mem_filter.mp hij).2
        have hle_exp : ij.1.val + (p - 1 - ij.2.val) ≤ p - 2 := by have := ij.2.isLt; omega
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hle_exp)
      have hL_le : L ≤ (∑ ij ∈ sLt, a ij.1 * b ij.2) * B ^ (p - 2) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      have hsub_le : (∑ ij ∈ sLt, a ij.1 * b ij.2) ≤ (∑ i : Fin p, a i) * (∑ j : Fin p, b j) := by
        rw [← hsum_all]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      calc L ≤ (∑ ij ∈ sLt, a ij.1 * b ij.2) * B ^ (p - 2) := hL_le
        _ ≤ ((∑ i : Fin p, a i) * (∑ j : Fin p, b j)) * B ^ (p - 2) := Nat.mul_le_mul_right _ hsub_le
        _ < B * B ^ (p - 2) := Nat.mul_lt_mul_of_pos_right hbound (pow_pos hB _)
        _ = B ^ (p - 1) := by rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
  have hdecomp :
      (∑ i : Fin p, a i * B ^ i.val) * (∑ j : Fin p, b j * B ^ (p - 1 - j.val)) =
      L + B ^ (p - 1) * (M + B * H) := by
    rw [hprod, hpart1, hpart2, hEq, hGt]; ring
  dsimp only [dotPack]
  change ((∑ i : Fin p, a i * B ^ i.val) * (∑ j : Fin p, b j * B ^ (p - 1 - j.val)) / B ^ (p - 1)) % B = M
  rw [hdecomp, Nat.add_mul_div_left _ _ (pow_pos hB _), Nat.div_eq_of_lt hL_lt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hM_lt]

private theorem nat_ceil_div_bounds {a d : ℕ} (hd : 0 < d) :
    a ≤ ((a + (d - 1)) / d) * d ∧ ((a + (d - 1)) / d) * d ≤ a + d := by
  have hdm := Nat.div_add_mod (a + (d - 1)) d
  have hlt := Nat.mod_lt (a + (d - 1)) hd
  rw [Nat.mul_comm]
  constructor <;> omega

private theorem mulRowCeilPack_spec (B Bpow S Sm1 pA : ℕ) :
    ∀ (pBT : List ℕ),
      (mulRowCeilPack B Bpow S Sm1 pA pBT).length = pBT.length ∧
      ∀ j : ℕ, j < pBT.length →
        (mulRowCeilPack B Bpow S Sm1 pA pBT).getD j 0 =
          (dotPack B Bpow pA (pBT.getD j 0) + Sm1) / S := by
  intro pBT
  induction pBT with
  | nil => exact ⟨rfl, fun j hj => by simp at hj⟩
  | cons pB bs ih =>
      refine ⟨by simp [mulRowCeilPack, ih.1], fun j hj => ?_⟩
      cases j with
      | zero => rfl
      | succ j =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
          simpa [mulRowCeilPack] using ih.2 j hj

private theorem sumSqRowPack_eq (B Bpow pA : ℕ) :
    ∀ (pBT : List ℕ) (acc : ℕ),
      sumSqRowPack B Bpow pA pBT acc =
        acc + ∑ y : Fin pBT.length, (dotPack B Bpow pA (pBT.getD y.val 0)) ^ 2 := by
  intro pBT
  induction pBT with
  | nil => intro acc; simp [sumSqRowPack]
  | cons pB rest ih =>
      intro acc
      conv_rhs => dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]
      dsimp only [sumSqRowPack]
      rw [ih]
      simp only [List.getD_cons_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_succ]
      change acc + dotPack B Bpow pA pB * dotPack B Bpow pA pB + _ = _
      ring

private theorem sumSqMatPack_eq (B Bpow : ℕ) (pBT : List ℕ) :
    ∀ (LA : List (List ℕ)) (acc : ℕ),
      sumSqMatPack B Bpow pBT LA acc =
        acc + ∑ x : Fin LA.length, ∑ y : Fin pBT.length,
          (dotPack B Bpow (packFwdAux B (LA.getD x.val []) 1 0) (pBT.getD y.val 0)) ^ 2 := by
  intro LA
  induction LA with
  | nil => intro acc; simp [sumSqMatPack]
  | cons rA rsA ih =>
      intro acc
      conv_rhs => dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]
      dsimp only [sumSqMatPack]
      rw [ih, sumSqRowPack_eq]
      simp only [List.getD_cons_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_succ]
      ring

private def MatUpperEnv {p : ℕ} [NeZero p] (A : Matrix (ZMod p) (ZMod p) ℝ)
    (U : List (List ℕ)) (S : ℕ) : Prop :=
  U.length = p ∧ (∀ r ∈ U, r.length = p) ∧
  ∀ x y : Fin p, 0 ≤ A (x.val : ZMod p) (y.val : ZMod p) ∧
    A (x.val : ZMod p) (y.val : ZMod p) ≤ ((U.getD x.val []).getD y.val 0 : ℝ) / (S : ℝ)

private theorem syrRowUpper_eq (p d L inv2 S D x : ℕ) :
    syrRowUpper p d L inv2 S D x =
      ((btToListAux (syrRowLoopBT p d inv2 L ((3 * x + 1) % p) (2 ^ L) (btZero d)) []).take p).map
        (fun v => (S * v + (D - 1)) / D) := rfl

private theorem syrMatUpper_spec {p d L inv2 S : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hpd : p ≤ 2 ^ d) (hL : 0 < L) (hinv2 : (2 * inv2) % p = 1)
    (hc3 : Nat.Coprime 3 p) (hc2 : Nat.Coprime 2 p) (hS : 0 < S) :
    let D := 2 ^ L - 1
    let U1 := syrMatUpper p d L inv2 S D
    MatUpperEnv (syrModMatR p 3 L) U1 S ∧
    (∀ x : Fin p, (∑ y : Fin p, (U1.getD x.val []).getD y.val 0) ≤ S + p) ∧
    (∀ y : Fin p, (∑ x : Fin p, (U1.getD x.val []).getD y.val 0) ≤ S + p) := by
  have hDpos : 0 < 2 ^ L - 1 := by
    have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
    omega
  have hDRpos : (0 : ℝ) < ((2 ^ L - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hDpos
  have hSRpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hinv_z : (2 : ZMod p)⁻¹ = (inv2 : ZMod p) := by
    apply inv_eq_of_mul_eq_one_right
    have hmul : ((2 * inv2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [← ZMod.natCast_mod (2 * inv2) p, hinv2]
    simpa using hmul
  have hDS := syrModMatR_doublyStochastic (p := p) (L := L) hp5 hL hc3 hc2
  let rawT : Fin p → BTree := fun x =>
    syrRowLoopBT p d inv2 L ((3 * x.val + 1) % p) (2 ^ L) (btZero d)
  have hraw : ∀ x y : Fin p,
      syrModMatR p 3 L (x.val : ZMod p) (y.val : ZMod p) =
        ((btGet d y.val (rawT x) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by
    intro x y
    have hloop := syrRowLoopBT_spec (p := p) hpd inv2 hinv_z
      (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1)
      (3 * x.val + 1) (by push_cast; rfl) L (btZero d) (btZero_spec d).1
    have hget := hloop.2 y.val y.isLt
    rw [(btZero_spec d).2 y.val, Nat.cast_zero, zero_add] at hget
    dsimp only [syrModMatR, Matrix.of_apply, rawT]
    have hterm :
        (∑ v ∈ Finset.Icc 1 L,
          if (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y.val : ZMod p) then
            ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0) =
        (∑ v ∈ Finset.Icc 1 L,
          if (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y.val : ZMod p) then
            ((2 ^ (L - v) : ℕ) : ℝ) else 0) / ((2 ^ L - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    rw [hterm, ← hget]
  have hshape : ∀ x : Fin p, btShape d (rawT x) := fun x =>
    (syrRowLoopBT_spec (p := p) hpd inv2 hinv_z
      (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1)
      (3 * x.val + 1) (by push_cast; rfl) L (btZero d) (btZero_spec d).1).1
  have hrow_len : ∀ x : ℕ, (syrRowUpper p d L inv2 S (2 ^ L - 1) x).length = p := by
    intro x
    rw [syrRowUpper_eq, List.length_map, List.length_take]
    have hsh : btShape d (syrRowLoopBT p d inv2 L ((3 * x + 1) % p) (2 ^ L) (btZero d)) :=
      (syrRowLoopBT_spec (p := p) hpd inv2 hinv_z
        (((3 : ℕ) : ZMod p) * (x : ZMod p) + 1)
        (3 * x + 1) (by push_cast; rfl) L (btZero d) (btZero_spec d).1).1
    have hlen := (btToListAux_spec d _ hsh).1
    rw [hlen]; exact Nat.min_eq_left hpd
  have hU1_len : (syrMatUpper p d L inv2 S (2 ^ L - 1)).length = p := by
    simp [syrMatUpper]
  have hU1_rows : ∀ r ∈ syrMatUpper p d L inv2 S (2 ^ L - 1), r.length = p := by
    intro r hr
    simp only [syrMatUpper, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨x, _, rfl⟩
    exact hrow_len x
  have hU1_entry : ∀ x y : Fin p,
      ((syrMatUpper p d L inv2 S (2 ^ L - 1)).getD x.val []).getD y.val 0 =
        (S * btGet d y.val (rawT x) + (2 ^ L - 1 - 1)) / (2 ^ L - 1) := by
    intro x y
    dsimp only [syrMatUpper]
    rw [getD_map_range _ p x.val [] x.isLt, syrRowUpper_eq]
    have hlist := btToListAux_spec d (rawT x) (hshape x)
    have hlt_take : y.val < ((btToListAux (rawT x) []).take p).length := by
      rw [List.length_take, hlist.1, Nat.min_eq_left hpd]; exact y.isLt
    change ((((btToListAux (rawT x) []).take p).map
        (fun v => (S * v + (2 ^ L - 1 - 1)) / (2 ^ L - 1))).getD y.val 0) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt_take,
      Option.map_some, Option.getD_some]
    have hget_take : ((btToListAux (rawT x) []).take p)[y.val]'hlt_take =
        (btToListAux (rawT x) []).getD y.val 0 := by
      rw [List.getElem_take, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hlist.1 ▸ lt_of_lt_of_le y.isLt hpd), Option.getD_some]
    rw [hget_take, hlist.2 y.val (lt_of_lt_of_le y.isLt hpd)]
  have hEnv : MatUpperEnv (syrModMatR p 3 L) (syrMatUpper p d L inv2 S (2 ^ L - 1)) S := by
    refine ⟨hU1_len, hU1_rows, fun x y => ⟨hDS.2 _ _, ?_⟩⟩
    rw [hraw x y, hU1_entry x y, div_le_div_iff₀ hDRpos hSRpos]
    have hceil := (nat_ceil_div_bounds (a := S * btGet d y.val (rawT x)) hDpos).1
    have hceilR : ((S : ℝ) * (btGet d y.val (rawT x) : ℝ)) ≤
        (((S * btGet d y.val (rawT x) + (2 ^ L - 1 - 1)) / (2 ^ L - 1) : ℕ) : ℝ) * ((2 ^ L - 1 : ℕ) : ℝ) := by
      exact_mod_cast hceil
    linarith
  have hRowSum : ∀ x : Fin p,
      (∑ y : Fin p, ((syrMatUpper p d L inv2 S (2 ^ L - 1)).getD x.val []).getD y.val 0) ≤ S + p := by
    intro x
    have hsum1 : ∑ y : Fin p, syrModMatR p 3 L (x.val : ZMod p) (y.val : ZMod p) = 1 :=
      (Fintype.sum_equiv (finEquivZMod p) _ _ (fun _ => rfl)).trans (hDS.1.1 (x.val : ZMod p))
    have hsum_raw : ∑ y : Fin p, btGet d y.val (rawT x) = 2 ^ L - 1 := by
      simp_rw [hraw x _, ← Finset.sum_div] at hsum1
      rw [div_eq_one_iff_eq hDRpos.ne'] at hsum1
      exact_mod_cast hsum1
    have hmul_le :
        (∑ y : Fin p, ((syrMatUpper p d L inv2 S (2 ^ L - 1)).getD x.val []).getD y.val 0) * (2 ^ L - 1) ≤
        (S + p) * (2 ^ L - 1) := by
      rw [Finset.sum_mul]
      calc ∑ y : Fin p, ((syrMatUpper p d L inv2 S (2 ^ L - 1)).getD x.val []).getD y.val 0 * (2 ^ L - 1)
          ≤ ∑ y : Fin p, (S * btGet d y.val (rawT x) + (2 ^ L - 1)) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [hU1_entry x y]
            exact (nat_ceil_div_bounds hDpos).2
        _ = S * (∑ y : Fin p, btGet d y.val (rawT x)) + p * (2 ^ L - 1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
        _ = (S + p) * (2 ^ L - 1) := by rw [hsum_raw]; ring
    exact Nat.le_of_mul_le_mul_right hmul_le hDpos
  have hColSum : ∀ y : Fin p,
      (∑ x : Fin p, ((syrMatUpper p d L inv2 S (2 ^ L - 1)).getD x.val []).getD y.val 0) ≤ S + p := by
    intro y
    have hsum1 : ∑ x : Fin p, syrModMatR p 3 L (x.val : ZMod p) (y.val : ZMod p) = 1 :=
      (Fintype.sum_equiv (finEquivZMod p) _ _ (fun _ => rfl)).trans (hDS.1.2 (y.val : ZMod p))
    have hsum_raw : ∑ x : Fin p, btGet d y.val (rawT x) = 2 ^ L - 1 := by
      simp_rw [hraw _ y, ← Finset.sum_div] at hsum1
      rw [div_eq_one_iff_eq hDRpos.ne'] at hsum1
      exact_mod_cast hsum1
    have hmul_le :
        (∑ x : Fin p, ((syrMatUpper p d L inv2 S (2 ^ L - 1)).getD x.val []).getD y.val 0) * (2 ^ L - 1) ≤
        (S + p) * (2 ^ L - 1) := by
      rw [Finset.sum_mul]
      calc ∑ x : Fin p, ((syrMatUpper p d L inv2 S (2 ^ L - 1)).getD x.val []).getD y.val 0 * (2 ^ L - 1)
          ≤ ∑ x : Fin p, (S * btGet d y.val (rawT x) + (2 ^ L - 1)) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [hU1_entry x y]
            exact (nat_ceil_div_bounds hDpos).2
        _ = S * (∑ x : Fin p, btGet d y.val (rawT x)) + p * (2 ^ L - 1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
        _ = (S + p) * (2 ^ L - 1) := by rw [hsum_raw]; ring
    exact Nat.le_of_mul_le_mul_right hmul_le hDpos
  exact ⟨hEnv, hRowSum, hColSum⟩

private theorem matMulCeilPack_spec {p B S RA CB CA RB : ℕ} [NeZero p]
    {A Bmat : Matrix (ZMod p) (ZMod p) ℝ} {LA LB : List (List ℕ)}
    (hp : 1 ≤ p) (hBpos : 0 < B) (hSpos : 0 < S) (hProdLt : RA * CB < B)
    (hA : MatUpperEnv A LA S) (hB : MatUpperEnv Bmat LB S)
    (hRA : ∀ x : Fin p, (∑ k : Fin p, (LA.getD x.val []).getD k.val 0) ≤ RA)
    (hCB : ∀ y : Fin p, (∑ k : Fin p, (LB.getD k.val []).getD y.val 0) ≤ CB)
    (hCA : ∀ k : Fin p, (∑ x : Fin p, (LA.getD x.val []).getD k.val 0) ≤ CA)
    (hRB : ∀ k : Fin p, (∑ y : Fin p, (LB.getD k.val []).getD y.val 0) ≤ RB) :
    let pBT := packCols B LB (List.replicate p 0)
    let LC := matMulCeilPack B (B ^ (p - 1)) S pBT LA
    MatUpperEnv (A * Bmat) LC S ∧
    (∀ x : Fin p, (∑ y : Fin p, (LC.getD x.val []).getD y.val 0) * S ≤ RA * RB + p * S) ∧
    (∀ y : Fin p, (∑ x : Fin p, (LC.getD x.val []).getD y.val 0) * S ≤ CA * CB + p * S) := by
  have ⟨hLA_len, hLA_rows, hA_ent⟩ := hA
  have ⟨hLB_len, hLB_rows, hB_ent⟩ := hB
  have hSRpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hSpos
  have hLA_row_len : ∀ x : Fin p, (LA.getD x.val []).length = p := fun x => by
    have hx : x.val < LA.length := hLA_len ▸ x.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
    exact hLA_rows (LA[x.val]) (List.getElem_mem hx)
  have ⟨hpBT_len, hpBT_get⟩ := packCols_spec B p LB (List.replicate p 0) (List.length_replicate) hLB_rows
  have hpBT_eq : ∀ y : Fin p,
      (packCols B LB (List.replicate p 0)).getD y.val 0 =
        ∑ k : Fin p, (LB.getD k.val []).getD y.val 0 * B ^ (p - 1 - k.val) := by
    intro y
    have h := hpBT_get y
    have hrep0 : (List.replicate p 0).getD y.val 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, y.isLt]
    rw [hrep0, zero_mul, zero_add] at h
    rw [h]
    exact Fintype.sum_equiv (finCongr hLB_len) _ _ fun k => by
      simp [finCongr, hLB_len]
  let pBT := packCols B LB (List.replicate p 0)
  let LC := matMulCeilPack B (B ^ (p - 1)) S pBT LA
  have hLC_len : LC.length = p := by simp [LC, matMulCeilPack, hLA_len]
  have hLC_rows : ∀ r ∈ LC, r.length = p := by
    intro r hr
    simp only [LC, matMulCeilPack, List.mem_map] at hr
    rcases hr with ⟨rA, _, rfl⟩
    exact (mulRowCeilPack_spec _ _ _ _ _ pBT).1.trans hpBT_len
  have hdot_exact : ∀ x y : Fin p,
      dotPack B (B ^ (p - 1)) (packFwdAux B (LA.getD x.val []) 1 0) (pBT.getD y.val 0) =
        ∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0 := by
    intro x y
    rw [packFwdAux_eq (hLA_row_len x) B 1 0, zero_add, one_mul, hpBT_eq y]
    have hbd : (∑ k : Fin p, (LA.getD x.val []).getD k.val 0) *
        (∑ k : Fin p, (LB.getD k.val []).getD y.val 0) < B :=
      lt_of_le_of_lt (Nat.mul_le_mul (hRA x) (hCB y)) hProdLt
    exact dotPack_eq_sum hp hBpos _ _ hbd
  have hLC_entry : ∀ x y : Fin p,
      (LC.getD x.val []).getD y.val 0 =
        ((∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0) + (S - 1)) / S := by
    intro x y
    have hx : x.val < LA.length := hLA_len ▸ x.isLt
    have hrow_eq : LC.getD x.val [] =
        mulRowCeilPack B (B ^ (p - 1)) S (S - 1) (packFwdAux B (LA.getD x.val []) 1 0) pBT := by
      dsimp only [LC, matMulCeilPack]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hx,
        Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx,
        Option.getD_some]
      rfl
    have hy : y.val < pBT.length := by rw [show pBT.length = p from hpBT_len]; exact y.isLt
    rw [hrow_eq, (mulRowCeilPack_spec _ _ _ _ _ pBT).2 y.val hy, hdot_exact x y]
  have hEnv : MatUpperEnv (A * Bmat) LC S := by
    refine ⟨hLC_len, hLC_rows, fun x y => ?_⟩
    rw [Matrix.mul_apply]
    have hsum_z :
        ∑ k : ZMod p, A (x.val : ZMod p) k * Bmat k (y.val : ZMod p) =
          ∑ k : Fin p, A (x.val : ZMod p) (k.val : ZMod p) * Bmat (k.val : ZMod p) (y.val : ZMod p) :=
      (Fintype.sum_equiv (finEquivZMod p) _ _ fun _ => rfl).symm
    rw [hsum_z]
    refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (hA_ent x k).1 (hB_ent k y).1, ?_⟩
    have hstep :
        ∑ k : Fin p, A (x.val : ZMod p) (k.val : ZMod p) * Bmat (k.val : ZMod p) (y.val : ZMod p) ≤
        ((∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0 : ℕ) : ℝ) / ((S : ℝ) * (S : ℝ)) := by
      calc ∑ k : Fin p, A (x.val : ZMod p) (k.val : ZMod p) * Bmat (k.val : ZMod p) (y.val : ZMod p)
          ≤ ∑ k : Fin p, (((LA.getD x.val []).getD k.val 0 : ℝ) / (S : ℝ)) *
              (((LB.getD k.val []).getD y.val 0 : ℝ) / (S : ℝ)) :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul (hA_ent x k).2 (hB_ent k y).2 (hB_ent k y).1 (by positivity)
        _ = ((∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0 : ℕ) : ℝ) / ((S : ℝ) * (S : ℝ)) := by
            simp_rw [div_mul_div_comm, ← Finset.sum_div]; push_cast; rfl
    have hceil := (nat_ceil_div_bounds
      (a := ∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0) hSpos).1
    have hceilR :
        ((∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0 : ℕ) : ℝ) ≤
        ((LC.getD x.val []).getD y.val 0 : ℝ) * (S : ℝ) := by
      rw [hLC_entry x y]; exact_mod_cast hceil
    have hstep2 :
        ((∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0 : ℕ) : ℝ) / ((S : ℝ) * (S : ℝ)) ≤
        ((LC.getD x.val []).getD y.val 0 : ℝ) / (S : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hSRpos hSRpos) hSRpos]
      nlinarith
    exact hstep.trans hstep2
  have hRowLe : ∀ x : Fin p, (∑ y : Fin p, (LC.getD x.val []).getD y.val 0) * S ≤ RA * RB + p * S := by
    intro x
    rw [Finset.sum_mul]
    calc ∑ y : Fin p, (LC.getD x.val []).getD y.val 0 * S
        ≤ ∑ y : Fin p, ((∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0) + S) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [hLC_entry x y]; exact (nat_ceil_div_bounds hSpos).2
      _ = (∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * ∑ y : Fin p, (LB.getD k.val []).getD y.val 0) + p * S := by
          rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ ≤ (∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * RB) + p * S := by
          refine Nat.add_le_add_right (Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hRB k)) _
      _ = (∑ k : Fin p, (LA.getD x.val []).getD k.val 0) * RB + p * S := by rw [Finset.sum_mul]
      _ ≤ RA * RB + p * S := Nat.add_le_add_right (Nat.mul_le_mul_right _ (hRA x)) _
  have hColLe : ∀ y : Fin p, (∑ x : Fin p, (LC.getD x.val []).getD y.val 0) * S ≤ CA * CB + p * S := by
    intro y
    rw [Finset.sum_mul]
    calc ∑ x : Fin p, (LC.getD x.val []).getD y.val 0 * S
        ≤ ∑ x : Fin p, ((∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0) + S) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [hLC_entry x y]; exact (nat_ceil_div_bounds hSpos).2
      _ = (∑ k : Fin p, (∑ x : Fin p, (LA.getD x.val []).getD k.val 0) * (LB.getD k.val []).getD y.val 0) + p * S := by
          rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ k : Fin p, CA * (LB.getD k.val []).getD y.val 0) + p * S := by
          refine Nat.add_le_add_right (Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (hCA k)) _
      _ = CA * (∑ k : Fin p, (LB.getD k.val []).getD y.val 0) + p * S := by rw [← Finset.mul_sum]
      _ ≤ CA * CB + p * S := Nat.add_le_add_right (Nat.mul_le_mul_left _ (hCB y)) _
  exact ⟨hEnv, hRowLe, hColLe⟩

private theorem trace_gramMat_mul_le_sumSqMatPack {p B S RA CB : ℕ} [NeZero p]
    {A Bmat : Matrix (ZMod p) (ZMod p) ℝ} {LA LB : List (List ℕ)}
    (hp1 : 1 ≤ p) (hBpos : 0 < B) (hS : 0 < S) (hProdLt : RA * CB < B)
    (hA : MatUpperEnv A LA S) (hB : MatUpperEnv Bmat LB S)
    (hRA : ∀ x : Fin p, (∑ k : Fin p, (LA.getD x.val []).getD k.val 0) ≤ RA)
    (hCB : ∀ y : Fin p, (∑ k : Fin p, (LB.getD k.val []).getD y.val 0) ≤ CB) :
    let pBT := packCols B LB (List.replicate p 0)
    let tot := sumSqMatPack B (B ^ (p - 1)) pBT LA 0
    (gramMat (A * Bmat)).trace ≤ (tot : ℝ) / ((S : ℝ) ^ 4) := by
  have ⟨hLA_len, hLA_rows, hA_ent⟩ := hA
  have ⟨hLB_len, hLB_rows, hB_ent⟩ := hB
  have hLA_row_len : ∀ x : Fin p, (LA.getD x.val []).length = p := fun x => by
    have hx : x.val < LA.length := hLA_len ▸ x.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
    exact hLA_rows (LA[x.val]) (List.getElem_mem hx)
  have ⟨hpBT_len, hpBT_get⟩ := packCols_spec B p LB (List.replicate p 0) (List.length_replicate) hLB_rows
  have hpBT_eq : ∀ y : Fin p,
      (packCols B LB (List.replicate p 0)).getD y.val 0 =
        ∑ k : Fin p, (LB.getD k.val []).getD y.val 0 * B ^ (p - 1 - k.val) := by
    intro y
    have h := hpBT_get y
    have hrep0 : (List.replicate p 0).getD y.val 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, y.isLt]
    rw [hrep0, zero_mul, zero_add] at h
    rw [h]
    exact Fintype.sum_equiv (finCongr hLB_len) _ _ fun k => by simp [finCongr, hLB_len]
  set pBT := packCols B LB (List.replicate p 0)
  set tot := sumSqMatPack B (B ^ (p - 1)) pBT LA 0
  have hdot : ∀ x y : Fin p,
      dotPack B (B ^ (p - 1)) (packFwdAux B (LA.getD x.val []) 1 0) (pBT.getD y.val 0) =
        ∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0 := by
    intro x y
    rw [packFwdAux_eq (hLA_row_len x) B 1 0, zero_add, one_mul, hpBT_eq y]
    have hbd : (∑ k : Fin p, (LA.getD x.val []).getD k.val 0) *
        (∑ k : Fin p, (LB.getD k.val []).getD y.val 0) < B :=
      lt_of_le_of_lt (Nat.mul_le_mul (hRA x) (hCB y)) hProdLt
    exact dotPack_eq_sum hp1 hBpos _ _ hbd
  have htot_eq :
      tot = ∑ x : Fin p, ∑ y : Fin p,
        (∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0) ^ 2 := by
    dsimp only [tot]
    rw [sumSqMatPack_eq, zero_add]
    refine Fintype.sum_equiv (finCongr hLA_len) _ _ fun x => ?_
    refine Fintype.sum_equiv (finCongr hpBT_len) _ _ fun y => ?_
    exact congrArg (· ^ 2) (hdot (finCongr hLA_len x) (finCongr hpBT_len y))
  have htr : (gramMat (A * Bmat)).trace =
      ∑ x : Fin p, ∑ y : Fin p, ((A * Bmat) (x.val : ZMod p) (y.val : ZMod p)) ^ 2 := by
    unfold gramMat Matrix.trace Matrix.diag
    have hstep : ∀ y : ZMod p,
        ((A * Bmat).transpose * (A * Bmat)) y y = ∑ x : ZMod p, ((A * Bmat) x y) ^ 2 := by
      intro y; rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => by rw [Matrix.transpose_apply, sq]
    simp_rw [hstep]
    have hx : (∑ y : ZMod p, ∑ x : ZMod p, ((A * Bmat) x y) ^ 2) =
        ∑ y : Fin p, ∑ x : Fin p, ((A * Bmat) (x.val : ZMod p) (y.val : ZMod p)) ^ 2 := by
      refine (Fintype.sum_equiv (finEquivZMod p) _ _ fun y => ?_).symm
      exact Fintype.sum_equiv (finEquivZMod p) _ _ fun _ => rfl
    rw [hx, Finset.sum_comm]
  dsimp only
  change (gramMat (A * Bmat)).trace ≤ (tot : ℝ) / ((S : ℝ) ^ 4)
  rw [htr, htot_eq]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Matrix.mul_apply]
  have hsum_z :
      ∑ k : ZMod p, A (x.val : ZMod p) k * Bmat k (y.val : ZMod p) =
        ∑ k : Fin p, A (x.val : ZMod p) (k.val : ZMod p) * Bmat (k.val : ZMod p) (y.val : ZMod p) :=
    (Fintype.sum_equiv (finEquivZMod p) _ _ fun _ => rfl).symm
  rw [hsum_z]
  have hnn : 0 ≤ ∑ k : Fin p,
      A (x.val : ZMod p) (k.val : ZMod p) * Bmat (k.val : ZMod p) (y.val : ZMod p) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hA_ent x k).1 (hB_ent k y).1
  have hle :
      ∑ k : Fin p, A (x.val : ZMod p) (k.val : ZMod p) * Bmat (k.val : ZMod p) (y.val : ZMod p) ≤
      ((∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0 : ℕ) : ℝ) / ((S : ℝ) ^ 2) := by
    calc _ ≤ ∑ k : Fin p, (((LA.getD x.val []).getD k.val 0 : ℝ) / (S : ℝ)) *
              (((LB.getD k.val []).getD y.val 0 : ℝ) / (S : ℝ)) :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul (hA_ent x k).2 (hB_ent k y).2 (hB_ent k y).1 (by positivity)
      _ = _ := by
            simp_rw [div_mul_div_comm, ← sq, ← Finset.sum_div]; push_cast; rfl
  have hsq := pow_le_pow_left₀ hnn hle 2
  rw [div_pow, ← pow_mul] at hsq
  simpa [Nat.cast_sum, Nat.cast_mul] using hsq

/-- **Soundness of Zero-Data `k = 5` Kernel `certK5Fast`**:
proves `(gramMat (syrCenteredR p 3 L ^ 5)).trace < num / den` with zero stored matrices. -/
theorem trace_gramMat_syrCenteredR_pow5_lt_of_cert
    {p d L inv2 S B num den : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hpd : p ≤ 2 ^ d) (hL : 0 < L) (hinv2 : (2 * inv2) % p = 1)
    (hc3 : Nat.Coprime 3 p) (hc2 : Nat.Coprime 2 p)
    (hS : 0 < S) (hQuad : (3 * p + 1) * p ≤ S)
    (hB : (S + 5 * p + 2) * (S + 3 * p + 1) < B) (hden : 0 < den)
    (hcert : certK5Fast p d L inv2 S B (B ^ (p - 1)) num den = true) :
    (gramMat (syrCenteredR p 3 L ^ 5)).trace < (num : ℝ) / (den : ℝ) := by
  have hp1 : 1 ≤ p := by omega
  have hBpos : 0 < B := by omega
  have hSRpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hU1 := syrMatUpper_spec (p := p) (d := d) (L := L) (inv2 := inv2) (S := S)
    hp5 hpd hL hinv2 hc3 hc2 hS
  set D := 2 ^ L - 1
  set U1 := syrMatUpper p d L inv2 S D
  set pU1T := packCols B U1 (List.replicate p 0)
  set U2 := matMulCeilPack B (B ^ (p - 1)) S pU1T U1
  set U3 := matMulCeilPack B (B ^ (p - 1)) S pU1T U2
  set pU2T := packCols B U2 (List.replicate p 0)
  set tot5 := sumSqMatPack B (B ^ (p - 1)) pU2T U3 0
  have hB1 : (S + p) * (S + p) < B := by nlinarith
  have hU2_spec := matMulCeilPack_spec hp1 hBpos hS hB1 hU1.1 hU1.1 hU1.2.1 hU1.2.2 hU1.2.2 hU1.2.1
  have hU2_R : ∀ x : Fin p, (∑ y : Fin p, (U2.getD x.val []).getD y.val 0) ≤ S + 3 * p + 1 := fun x => by
    have h := hU2_spec.2.1 x
    have hle : (S + p) * (S + p) + p * S ≤ (S + 3 * p + 1) * S := by nlinarith
    exact Nat.le_of_mul_le_mul_right (le_trans h hle) hS
  have hU2_C : ∀ y : Fin p, (∑ x : Fin p, (U2.getD x.val []).getD y.val 0) ≤ S + 3 * p + 1 := fun y => by
    have h := hU2_spec.2.2 y
    have hle : (S + p) * (S + p) + p * S ≤ (S + 3 * p + 1) * S := by nlinarith
    exact Nat.le_of_mul_le_mul_right (le_trans h hle) hS
  have hB2 : (S + 3 * p + 1) * (S + p) < B := by nlinarith
  have hU3_spec := matMulCeilPack_spec hp1 hBpos hS hB2 hU2_spec.1 hU1.1 hU2_R hU1.2.2 hU2_C hU1.2.1
  have hU3_R : ∀ x : Fin p, (∑ y : Fin p, (U3.getD x.val []).getD y.val 0) ≤ S + 5 * p + 2 := fun x => by
    have h := hU3_spec.2.1 x
    have hle : (S + 3 * p + 1) * (S + p) + p * S ≤ (S + 5 * p + 2) * S := by nlinarith
    exact Nat.le_of_mul_le_mul_right (le_trans h hle) hS
  have hP5_eq : syrModMatR p 3 L ^ 5 =
      (syrModMatR p 3 L * syrModMatR p 3 L * syrModMatR p 3 L) *
      (syrModMatR p 3 L * syrModMatR p 3 L) := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, sq]
  have htrace_le : (gramMat (syrModMatR p 3 L ^ 5)).trace ≤ (tot5 : ℝ) / ((S : ℝ) ^ 4) := by
    rw [hP5_eq]
    exact trace_gramMat_mul_le_sumSqMatPack hp1 hBpos hS hB hU3_spec.1 hU2_spec.1 hU3_R hU2_C
  have hblt : den * tot5 < (num + den) * S ^ 4 := by
    dsimp only [certK5Fast] at hcert
    exact Nat.blt_eq.mp hcert
  have hbltR : (den : ℝ) * (tot5 : ℝ) < ((num : ℝ) + (den : ℝ)) * ((S : ℝ) ^ 4) := by
    exact_mod_cast hblt
  rw [trace_gramMat_syrCenteredR_pow (p := p) (L := L) (k := 5) hp5 hL (by decide)]
  have hdiv_lt : (tot5 : ℝ) / ((S : ℝ) ^ 4) - 1 < (num : ℝ) / (den : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (pow_pos hSRpos 4)]
    have h1 : ((num : ℝ) / (den : ℝ) + 1) * (S : ℝ) ^ 4 =
        (((num : ℝ) + (den : ℝ)) * (S : ℝ) ^ 4) / (den : ℝ) := by
      field_simp [hdenR.ne']
    rw [h1, lt_div_iff₀ hdenR]
    linarith
  linarith

/-- **Soundness of Zero-Data `k = 6` Kernel `certK6Fast`**:
proves `(gramMat (syrCenteredR p 3 L ^ 6)).trace < num / den` via `P^6 = P^3 · P^3` with
zero stored matrices. -/
theorem trace_gramMat_syrCenteredR_pow6_lt_of_cert
    {p d L inv2 S B num den : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hpd : p ≤ 2 ^ d) (hL : 0 < L) (hinv2 : (2 * inv2) % p = 1)
    (hc3 : Nat.Coprime 3 p) (hc2 : Nat.Coprime 2 p)
    (hS : 0 < S) (hQuad : (3 * p + 1) * p ≤ S)
    (hB : (S + 5 * p + 2) * (S + 5 * p + 2) < B) (hden : 0 < den)
    (hcert : certK6Fast p d L inv2 S B (B ^ (p - 1)) num den = true) :
    (gramMat (syrCenteredR p 3 L ^ 6)).trace < (num : ℝ) / (den : ℝ) := by
  have hp1 : 1 ≤ p := by omega
  have hBpos : 0 < B := by omega
  have hSRpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hU1 := syrMatUpper_spec (p := p) (d := d) (L := L) (inv2 := inv2) (S := S)
    hp5 hpd hL hinv2 hc3 hc2 hS
  set D := 2 ^ L - 1
  set U1 := syrMatUpper p d L inv2 S D
  set pU1T := packCols B U1 (List.replicate p 0)
  set U2 := matMulCeilPack B (B ^ (p - 1)) S pU1T U1
  set U3 := matMulCeilPack B (B ^ (p - 1)) S pU1T U2
  set pU3T := packCols B U3 (List.replicate p 0)
  set tot6 := sumSqMatPack B (B ^ (p - 1)) pU3T U3 0
  have hB1 : (S + p) * (S + p) < B := by nlinarith
  have hU2_spec := matMulCeilPack_spec hp1 hBpos hS hB1 hU1.1 hU1.1 hU1.2.1 hU1.2.2 hU1.2.2 hU1.2.1
  have hU2_R : ∀ x : Fin p, (∑ y : Fin p, (U2.getD x.val []).getD y.val 0) ≤ S + 3 * p + 1 := fun x => by
    have h := hU2_spec.2.1 x
    have hle : (S + p) * (S + p) + p * S ≤ (S + 3 * p + 1) * S := by nlinarith
    exact Nat.le_of_mul_le_mul_right (le_trans h hle) hS
  have hU2_C : ∀ y : Fin p, (∑ x : Fin p, (U2.getD x.val []).getD y.val 0) ≤ S + 3 * p + 1 := fun y => by
    have h := hU2_spec.2.2 y
    have hle : (S + p) * (S + p) + p * S ≤ (S + 3 * p + 1) * S := by nlinarith
    exact Nat.le_of_mul_le_mul_right (le_trans h hle) hS
  have hB2 : (S + 3 * p + 1) * (S + p) < B := by nlinarith
  have hU3_spec := matMulCeilPack_spec hp1 hBpos hS hB2 hU2_spec.1 hU1.1 hU2_R hU1.2.2 hU2_C hU1.2.1
  have hU3_R : ∀ x : Fin p, (∑ y : Fin p, (U3.getD x.val []).getD y.val 0) ≤ S + 5 * p + 2 := fun x => by
    have h := hU3_spec.2.1 x
    have hle : (S + 3 * p + 1) * (S + p) + p * S ≤ (S + 5 * p + 2) * S := by nlinarith
    exact Nat.le_of_mul_le_mul_right (le_trans h hle) hS
  have hU3_C : ∀ y : Fin p, (∑ x : Fin p, (U3.getD x.val []).getD y.val 0) ≤ S + 5 * p + 2 := fun y => by
    have h := hU3_spec.2.2 y
    have hle : (S + 3 * p + 1) * (S + p) + p * S ≤ (S + 5 * p + 2) * S := by nlinarith
    exact Nat.le_of_mul_le_mul_right (le_trans h hle) hS
  have hP6_eq : syrModMatR p 3 L ^ 6 =
      (syrModMatR p 3 L * syrModMatR p 3 L * syrModMatR p 3 L) *
      (syrModMatR p 3 L * syrModMatR p 3 L * syrModMatR p 3 L) := by
    rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, sq]
  have htrace_le : (gramMat (syrModMatR p 3 L ^ 6)).trace ≤ (tot6 : ℝ) / ((S : ℝ) ^ 4) := by
    rw [hP6_eq]
    exact trace_gramMat_mul_le_sumSqMatPack hp1 hBpos hS hB hU3_spec.1 hU3_spec.1 hU3_R hU3_C
  have hblt : den * tot6 < (num + den) * S ^ 4 := by
    dsimp only [certK6Fast] at hcert
    exact Nat.blt_eq.mp hcert
  have hbltR : (den : ℝ) * (tot6 : ℝ) < ((num : ℝ) + (den : ℝ)) * ((S : ℝ) ^ 4) := by
    exact_mod_cast hblt
  rw [trace_gramMat_syrCenteredR_pow (p := p) (L := L) (k := 6) hp5 hL (by decide)]
  have hdiv_lt : (tot6 : ℝ) / ((S : ℝ) ^ 4) - 1 < (num : ℝ) / (den : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (pow_pos hSRpos 4)]
    have h1 : ((num : ℝ) / (den : ℝ) + 1) * (S : ℝ) ^ 4 =
        (((num : ℝ) + (den : ℝ)) * (S : ℝ) ^ 4) / (den : ℝ) := by
      field_simp [hdenR.ne']
    rw [h1, lt_div_iff₀ hdenR]
    linarith
  linarith

/-- Soundness of `checkSyrOrder`: certifies `syrOrder p = L`. -/
theorem syrOrder_eq_of_check {p L : ℕ} (hL : 0 < L) (hp1 : 1 < p)
    (hchk : checkSyrOrder p L = true) : syrOrder p = L := by
  have : NeZero p := ⟨by omega⟩
  dsimp only [checkSyrOrder] at hchk
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  have hpow : (2 : ZMod p) ^ L = 1 := by
    have : ((2 ^ L : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [← ZMod.natCast_mod (2 ^ L) p, hchk.1]
    simpa using this
  have hmin : ∀ m : ℕ, m < L → 0 < m → (2 : ZMod p) ^ m ≠ 1 := by
    intro m hm hpos hbad
    have hm_chk := hchk.2 m (List.mem_range.mpr hm)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hm_chk
    rcases hm_chk with rfl | hne
    · omega
    · have hmeq : ((2 ^ m : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hbad
      have hval := congrArg ZMod.val hmeq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp1] at hval
      exact hne hval
  change orderOf (2 : ZMod p) = L
  rw [orderOf_eq_iff hL]
  exact ⟨hpow, hmin⟩

/-- Universal lifting theorem: any strict Frobenius trace bound
`(gramMat (syrCenteredR p 3 L ^ k)).trace < r < 1` yields exponential `χ²`, total-variation,
and KL-divergence contraction to uniform on `ZMod p` at stride `k`. -/
theorem syr_prime_contraction_of_trace_lt {p L k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hc3 : Nat.Coprime 3 p) (hc2 : Nat.Coprime 2 p) (hc6 : Nat.Coprime p 6)
    (hL : syrOrder p = L) (hL_pos : 0 < L)
    (r : ℝ) (hr_nonneg : 0 ≤ r) (hr_lt1 : r < 1)
    (htrace : (gramMat (syrCenteredR p 3 L ^ k)).trace < r) :
    ∀ (μ : ZMod p → ℝ), (∀ x : ZMod p, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ ∧
        tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) ∧
        klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ) ∧
      Filter.Tendsto (fun t => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) := by
  intro μ hnn hsum1
  have htr_le : (gramMat (syrCenteredR p 3 L ^ k)).trace ≤ r := by linarith
  subst hL
  have hDS := (syrModMatR_doublyStochastic (p := p) (L := syrOrder p) hp5 hL_pos hc3 hc2).1
  have hPnonneg := (syrModMatR_doublyStochastic (p := p) (L := syrOrder p) hp5 hL_pos hc3 hc2).2
  have hadj := syrAdj_eq_vecMul_syrModMatR hc6 μ
  have hchi_nonneg : 0 ≤ chiSqDist p μ := by unfold chiSqDist; positivity
  have hvec_nonneg : ∀ m : ℕ, ∀ y : ZMod p, 0 ≤ Matrix.vecMul μ (syrModMatR p 3 (syrOrder p) ^ m) y := by
    intro m; induction m with
    | zero => simpa using hnn
    | succ m ih =>
        intro y; rw [pow_succ, ← Matrix.vecMul_vecMul]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) (hPnonneg x y)
  have hchi : ∀ t : ℕ, chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ := by
    intro t
    have h1 := (chiSqDist_vecMul_pow_le_trace_gram hDS μ hsum1 k).2.2 t
    change chiSqDist p (Matrix.vecMul μ (syrModMatR p 3 (syrOrder p) ^ (k * t))) ≤
      (gramMat (syrCenteredR p 3 (syrOrder p) ^ k)).trace ^ t * chiSqDist p μ at h1
    rw [← hadj.2 (k * t)] at h1
    have hpow_le : (gramMat (syrCenteredR p 3 (syrOrder p) ^ k)).trace ^ t ≤ r ^ t := by
      have htnn : 0 ≤ (gramMat (syrCenteredR p 3 (syrOrder p) ^ k)).trace := by
        unfold gramMat Matrix.trace Matrix.diag
        simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact pow_le_pow_left₀ htnn htr_le t
    exact h1.trans (mul_le_mul_of_nonneg_right hpow_le hchi_nonneg)
  have htv : ∀ t : ℕ, tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) := by
    intro t
    exact (four_mul_tvDist_sq_le_chiSqDist (syrAdjIter p (k * t) μ)).2.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hchi t)) (by norm_num))
  have hkl : ∀ t : ℕ, klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ := by
    intro t
    have hstep_nn : ∀ y : ZMod p, 0 ≤ syrAdjIter p (k * t) μ y := by
      rw [hadj.2 (k * t)]; exact hvec_nonneg (k * t)
    have hstep_sum : ∑ x : ZMod p, syrAdjIter p (k * t) μ x = 1 := by
      rw [hadj.2 (k * t)]; exact (chiSqDist_vecMul_pow_le_trace_gram hDS μ hsum1 k).1 (k * t)
    exact (klUnifDist_nonneg_and_le_chiSqDist (p := p) (syrAdjIter p (k * t) μ) hstep_nn hstep_sum).2.trans (hchi t)
  have hr_tend : Filter.Tendsto (fun t : ℕ => r ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1
  have hr_chi_tend : Filter.Tendsto (fun t : ℕ => r ^ t * chiSqDist p μ) Filter.atTop (nhds 0) := by
    simpa using hr_tend.mul_const (chiSqDist p μ)
  refine ⟨fun t => ⟨hchi t, htv t, hkl t⟩, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_chi_tend (fun _ => ?_) hchi
    unfold chiSqDist; positivity
  · have hsqrt_tend : Filter.Tendsto (fun t : ℕ => (1 / 2 : ℝ) * Real.sqrt (r ^ t * chiSqDist p μ))
        Filter.atTop (nhds 0) := by
      have hs := (Real.continuous_sqrt.tendsto 0).comp hr_chi_tend
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt_tend (fun _ => ?_) htv
    unfold tvDist; positivity
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_chi_tend (fun t_idx => ?_) hkl
    have hstep_nn : ∀ y : ZMod p, 0 ≤ syrAdjIter p (k * t_idx) μ y := by
      rw [hadj.2 (k * t_idx)]; exact hvec_nonneg (k * t_idx)
    have hstep_sum : ∑ x : ZMod p, syrAdjIter p (k * t_idx) μ x = 1 := by
      rw [hadj.2 (k * t_idx)]; exact (chiSqDist_vecMul_pow_le_trace_gram hDS μ hsum1 k).1 (k * t_idx)
    exact (klUnifDist_nonneg_and_le_chiSqDist (p := p) (syrAdjIter p (k * t_idx) μ) hstep_nn hstep_sum).1

end ZeroDataKMinFiveAndSixPrimeEngine
end
