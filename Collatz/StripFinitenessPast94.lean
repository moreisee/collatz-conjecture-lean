module

public import Collatz.CycleAmplitudeStrip
public import Collatz.CycleAmplitudeComplexity
public import Collatz.DeepCycleBound
public import Collatz.PNTRhinLog23

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative-Strip Cycle Finiteness Past `9 / 4` (`C ≤ 2.219`, `2.2499`, `2.253`)

This module provides a pure-kernel `ℕ`-arithmetic binary-tree superharmonic certificate verifier
(`CTree`, `StripCert`, `checkStripCert`) for the 1D multiplicative-strip engine of
`Collatz.CycleAmplitudeStrip`, together with minimal-period reduction, universal strip-finiteness
and explicit-bound theorems, and three kernel-verified (`rfl`) certificates:

1. **Pure-Kernel `CTree` / `StripCert` Verifier (`checkStripCert`, `validStripWords_card_le_of_cert`)**:
   - Stores an `M`-cell rational partition `p_i = pNum[i] / pDen[i]` of `[1, C')`, integer-scaled
     superharmonic weights `v_i / vScale ≥ 1`, and contiguous transition ranges `uRange`, `dRange`
     in depth-`d` balanced binary trees (`CTree`), checked via balanced bit-recursion `checkAllBits`
     and primitive `Nat.ble` / `Nat.beq` cross-multiplications (`O(log M)` recursion depth).
   - A single `rfl` check `checkStripCert cert = true` unconditionally discharges
     `validStripWords_card_le` in the pure Lean kernel under default elaborator settings.
2. **Minimal-Period Reduction (`syracuse_exists_primitive_period`)**:
   - Reduces any nontrivial odd Syracuse cycle `(n₀, k)` to its minimal primitive period `k' ≤ k`
     while preserving `syrCycleMin n₀ k' = syrCycleMin n₀ k` and
     `syrCycleMax n₀ k' = syrCycleMax n₀ k`.
3. **Universal Strip-Finiteness & Explicit Computable Bounds**:
   - `syracuse_cycles_strip_finite_of_cert` & `syracuse_primitive_cycles_strip_finite_of_cert`:
     given any verified `StripCert` with `ρ < 3 ^ α` and any polynomial period lower bound
     `∃ c > 0, c * (syrCycleMin n₀ k) ^ α ≤ k`, proves `Set.Finite` for both cycle elements `n₀`
     and primitive cycle pairs `(n₀, k)`.
   - `syracuse_cycle_explicit_r_lt_of_cert`: turns an explicit polynomial period bound into
     explicit computable integer upper bounds on `r`, primitive period `k`, `syrCycleMin n₀ k`,
     and `n₀`.
4. **Verified Certificates (`cert2219`, `cert22499`, `cert2253`)**:
   - `cert2219` (`14` cells, `C = 2219 / 1000`, `C' = 131072 / 59049`, `ρ = 449 / 400`, Plateau IV).
   - `cert22499` (`20` cells, `C = 22499 / 10000`, `C' = 9 / 4`, `ρ = 5651 / 5000`, full `11`-free).
   - `cert2253` (`110` cells, `C = 2253 / 1000 > 9 / 4`, `C' = 1127 / 500`, `ρ = 11363 / 10000`,
     strictly past `9 / 4`, allowing consecutive odd-doublings `11`!).
-/

@[expose] public section

/-!
## 1. Pure-Kernel `CTree` / `StripCert` Verifier and Soundness
-/

section StripCertEngine

/-- Balanced binary lookup tree for `O(log M)` pure-kernel certificate access. -/
inductive CTree (α : Type) where
  | leaf : α → CTree α
  | node : CTree α → CTree α → CTree α

/-- LSB-first tree lookup at depth `d` and index `i`. -/
def CTree.get {α : Type} : CTree α → ℕ → ℕ → α
  | .leaf x, _, _ => x
  | .node l _, 0, _ => l.get 0 0
  | .node l r, d + 1, i => if Nat.beq (i % 2) 0 then l.get d (i / 2) else r.get d (i / 2)

/-- Pure-`ℕ` multiplicative-strip superharmonic certificate for `[1, cNum / cDen)` at factor
`rhoNum / rhoDen`. Breakpoints are `pNum[i] / pDen[i]` (`0 ≤ i ≤ M`) and weights are
`v[i] / vScale ≥ 1` (`0 ≤ i < M`), stored in balanced `CTree`s of depth `depth` (`M + 1 ≤ 2^depth`). -/
structure StripCert where
  M : ℕ
  depth : ℕ
  cNum : ℕ
  cDen : ℕ
  rhoNum : ℕ
  rhoDen : ℕ
  vScale : ℕ
  i1 : ℕ
  pNum : CTree ℕ
  pDen : CTree ℕ
  v : CTree ℕ
  uRange : CTree (Option (ℕ × ℕ))
  dRange : CTree (Option (ℕ × ℕ))

/-- Prefactor `v(0) * (v(i1) / ρ)` appearing in `validStripWords_card_le`. -/
noncomputable def certPrefactor (c : StripCert) : ℝ :=
  ((c.v.get c.depth 0 : ℝ) / (c.vScale : ℝ)) *
    (((c.v.get c.depth c.i1 : ℝ) / (c.vScale : ℝ)) / ((c.rhoNum : ℝ) / (c.rhoDen : ℝ)))

def leB (a b : ℕ) : Bool := Nat.ble a b
def ltB (a b : ℕ) : Bool := Nat.ble (a + 1) b
def eqB (a b : ℕ) : Bool := Nat.beq a b

private theorem leB_eq_true {a b : ℕ} : leB a b = true ↔ a ≤ b := iff_of_eq Nat.ble_eq
private theorem ltB_eq_true {a b : ℕ} : ltB a b = true ↔ a < b := iff_of_eq Nat.ble_eq
private theorem eqB_eq_true {a b : ℕ} : eqB a b = true ↔ a = b := iff_of_eq Nat.beq_eq

/-- Balanced depth-`d` binary range check verifying `f i = true` for all `i ∈ [base, base + 2^d)`
with `i < bound`. -/
def checkAllBits : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, base, bound, f => if ltB base bound then f base else true
  | d + 1, base, bound, f =>
    checkAllBits d base bound f && checkAllBits d (base + 2 ^ d) bound f

private theorem checkAllBits_eq_true (d : ℕ) :
    ∀ (base bound : ℕ) (f : ℕ → Bool),
      checkAllBits d base bound f = true ↔
        ∀ i, base ≤ i → i < base + 2 ^ d → i < bound → f i = true := by
  induction d with
  | zero =>
    intro base bound f
    simp only [checkAllBits, pow_zero]
    by_cases h : base < bound
    · simp only [ltB_eq_true.mpr h, ↓reduceIte]
      constructor
      · intro hf i h1 h2 _
        have hi : i = base := by omega
        rw [hi]; exact hf
      · intro hall; exact hall base le_rfl (by omega) h
    · have hfalse : ltB base bound = false := by
        cases hb : ltB base bound
        · rfl
        · exact absurd (ltB_eq_true.mp hb) h
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, true_iff]
      intro i h1 h2 hlt; omega
  | succ d ih =>
    intro base bound f
    simp only [checkAllBits, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hl, hr⟩ i hlo hhi hlt
      by_cases hmid : i < base + 2 ^ d
      · exact hl i hlo hmid hlt
      · exact hr i (by omega) (by rw [pow_succ'] at hhi; omega) hlt
    · intro hall
      refine ⟨fun i hlo hmid hlt => hall i hlo (by rw [pow_succ']; omega) hlt,
        fun i hlo hhi hlt => hall i (by omega) (by rw [pow_succ']; omega) hlt⟩

/-- Maximum of `t.get d j` for `j ∈ [lo, lo + span]`. -/
def rangeMaxTree (t : CTree ℕ) (d lo : ℕ) : ℕ → ℕ
  | 0 => t.get d lo
  | k + 1 => max (t.get d (lo + k + 1)) (rangeMaxTree t d lo k)

private theorem get_le_rangeMaxTree (t : CTree ℕ) (d lo : ℕ) :
    ∀ (span j : ℕ), lo ≤ j → j ≤ lo + span → t.get d j ≤ rangeMaxTree t d lo span
  | 0, j, h1, h2 => by
    have hj : j = lo := by omega
    rw [hj]; exact le_rfl
  | span + 1, j, h1, h2 => by
    unfold rangeMaxTree
    by_cases hlast : j = lo + span + 1
    · subst hlast; exact le_max_left _ _
    · exact le_trans (get_le_rangeMaxTree t d lo span j h1 (by omega)) (le_max_right _ _)

/-- Header checks for `StripCert`: positivity, `M + 1 ≤ 2^depth`, endpoints, and cell `i1`. -/
def checkStripHeader (c : StripCert) : Bool :=
  ltB 0 c.M &&
  leB (c.M + 1) (2 ^ c.depth) &&
  ltB 0 c.cNum && ltB 0 c.cDen &&
  ltB 0 c.rhoNum && ltB 0 c.rhoDen &&
  ltB 0 c.vScale &&
  ltB c.i1 c.M &&
  eqB (c.pNum.get c.depth 0) (c.pDen.get c.depth 0) &&
  eqB (c.pNum.get c.depth c.M * c.cDen) (c.cNum * c.pDen.get c.depth c.M) &&
  leB (4 * c.pNum.get c.depth c.i1 * c.cDen) (3 * c.cNum * c.pDen.get c.depth c.i1) &&
  ltB (3 * c.cNum * c.pDen.get c.depth (c.i1 + 1)) (4 * c.pNum.get c.depth (c.i1 + 1) * c.cDen) &&
  leB (c.rhoNum * c.vScale) (c.rhoDen * c.v.get c.depth c.i1)

/-- Positivity of all breakpoint denominators, strict monotonicity of breakpoints, and `v ≥ vScale`. -/
def checkStripMono (c : StripCert) : Bool :=
  checkAllBits c.depth 0 (c.M + 1) (fun i => ltB 0 (c.pDen.get c.depth i)) &&
  checkAllBits c.depth 0 c.M (fun i =>
    ltB (c.pNum.get c.depth i * c.pDen.get c.depth (i + 1))
      (c.pNum.get c.depth (i + 1) * c.pDen.get c.depth i) &&
    leB c.vScale (c.v.get c.depth i))

/-- Per-cell containment and superharmonic weight inequality check for cell `i`. -/
def checkStripCell (c : StripCert) (i : ℕ) : Bool :=
  let piN := c.pNum.get c.depth i
  let piD := c.pDen.get c.depth i
  let pi1N := c.pNum.get c.depth (i + 1)
  let pi1D := c.pDen.get c.depth (i + 1)
  let vi := c.v.get c.depth i
  let uOk :=
    match c.uRange.get c.depth i with
    | none => leB (2 * c.cNum * piD) (3 * piN * c.cDen)
    | some (lo, hi) =>
      leB lo hi && ltB hi c.M &&
      leB (2 * c.pNum.get c.depth lo * piD) (3 * piN * c.pDen.get c.depth lo) &&
      (eqB (hi + 1) c.M ||
        leB (3 * pi1N * c.pDen.get c.depth (hi + 1)) (2 * c.pNum.get c.depth (hi + 1) * pi1D))
  let dOk :=
    match c.dRange.get c.depth i with
    | none => leB (3 * pi1N) (4 * pi1D)
    | some (lo, hi) =>
      leB lo hi && ltB hi c.M &&
      (eqB lo 0 || leB (4 * c.pNum.get c.depth lo * piD) (3 * piN * c.pDen.get c.depth lo)) &&
      leB (3 * pi1N * c.pDen.get c.depth (hi + 1)) (4 * c.pNum.get c.depth (hi + 1) * pi1D)
  let uMax :=
    match c.uRange.get c.depth i with
    | none => 0
    | some (lo, hi) => rangeMaxTree c.v c.depth lo (hi - lo)
  let dMax :=
    match c.dRange.get c.depth i with
    | none => 0
    | some (lo, hi) => rangeMaxTree c.v c.depth lo (hi - lo)
  uOk && dOk && leB (c.rhoDen * (uMax + dMax)) (c.rhoNum * vi)

/-- Complete pure-kernel verifier for `StripCert`. -/
def checkStripCert (c : StripCert) : Bool :=
  checkStripHeader c && checkStripMono c && checkAllBits c.depth 0 c.M (checkStripCell c)

private theorem strictMono_of_step_real {M : ℕ} {p : Fin (M + 1) → ℝ}
    (hstep : ∀ i : Fin M, p i.castSucc < p i.succ) : StrictMono p := by
  intro a b hab
  have hind : ∀ d : ℕ, ∀ (a b : Fin (M + 1)), b.val = a.val + d → 0 < d → p a < p b := by
    intro d
    induction d with
    | zero => intro _ _ _ h0; omega
    | succ d ih =>
      intro a b hEq _
      cases d with
      | zero =>
        have hstep_a := hstep ⟨a.val, by omega⟩
        have hb : (⟨a.val, by omega⟩ : Fin M).succ = b := Fin.ext (by dsimp only [Fin.val_succ]; omega)
        have ha : (⟨a.val, by omega⟩ : Fin M).castSucc = a := Fin.ext rfl
        rwa [ha, hb] at hstep_a
      | succ d' =>
        have ha_lt := a.isLt
        have hb_lt := b.isLt
        let c : Fin (M + 1) := ⟨a.val + (d' + 1), by omega⟩
        have hc_val : c.val = a.val + (d' + 1) := rfl
        have h1 : p a < p c := ih a c hc_val (by omega)
        have hstep_c := hstep ⟨c.val, by omega⟩
        have hb : (⟨c.val, by omega⟩ : Fin M).succ = b := Fin.ext (by dsimp only [Fin.val_succ]; omega)
        have hc : (⟨c.val, by omega⟩ : Fin M).castSucc = c := Fin.ext rfl
        rw [hc, hb] at hstep_c
        exact lt_trans h1 hstep_c
  exact hind (b.val - a.val) a b (by omega) (by omega)

private theorem div_le_mul_div_of_cross {a b c d m n : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hm : 0 < m)
    (h : m * a * d ≤ n * c * b) :
    a / b ≤ (n / m) * (c / d) := by
  have h1 : (n / m) * (c / d) = (n * c) / (m * d) := by ring
  rw [h1, div_le_div_iff₀ hb (mul_pos hm hd)]
  linarith

private theorem mul_div_le_div_of_cross {a b c d m n : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hm : 0 < m)
    (h : n * a * d ≤ m * c * b) :
    (n / m) * (a / b) ≤ c / d := by
  have h1 : (n / m) * (a / b) = (n * a) / (m * b) := by ring
  rw [h1, div_le_div_iff₀ (mul_pos hm hb) hd]
  linarith

private theorem mul_div_lt_div_of_cross {a b c d m n : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hm : 0 < m)
    (h : n * a * d < m * c * b) :
    (n / m) * (a / b) < c / d := by
  have h1 : (n / m) * (a / b) = (n * a) / (m * b) := by ring
  rw [h1, div_lt_div_iff₀ (mul_pos hm hb) hd]
  linarith

/-- **Soundness of `checkStripCert`**: any `StripCert` passing `checkStripCert c = true` satisfies
the full `validStripWords_card_le` multiplicative-strip word complexity bound. -/
theorem validStripWords_card_le_of_cert (c : StripCert) (hcert : checkStripCert c = true) (r : ℕ) :
    ((validStripWords ((c.cNum : ℝ) / (c.cDen : ℝ)) r).card : ℝ) ≤
      ((r + 1 : ℕ) : ℝ) * certPrefactor c * ((c.rhoNum : ℝ) / (c.rhoDen : ℝ)) ^ r := by
  unfold checkStripCert at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨hhdr, hmono⟩, hcells⟩
  unfold checkStripHeader at hhdr
  simp only [Bool.and_eq_true, ltB_eq_true, eqB_eq_true, leB_eq_true] at hhdr
  rcases hhdr with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, hpow_d⟩, hcNum⟩, hcDen⟩, hrhoNum⟩, hrhoDen⟩, hvScale⟩, hi1_lt⟩,
      hp0_eq⟩, hpM_eq⟩, hi1_lo_nat⟩, hi1_hi_nat⟩, hvi1_nat⟩
  unfold checkStripMono at hmono
  simp only [Bool.and_eq_true, checkAllBits_eq_true, ltB_eq_true, leB_eq_true] at hmono
  rcases hmono with ⟨hpDen_pos_raw, hstep_v_raw⟩
  rw [checkAllBits_eq_true] at hcells
  have hpDen_pos : ∀ k < c.M + 1, 0 < c.pDen.get c.depth k := fun k hk =>
    hpDen_pos_raw k (Nat.zero_le k) (by omega) hk
  have hstep_v : ∀ k < c.M,
      c.pNum.get c.depth k * c.pDen.get c.depth (k + 1) <
        c.pNum.get c.depth (k + 1) * c.pDen.get c.depth k ∧
      c.vScale ≤ c.v.get c.depth k := fun k hk =>
    hstep_v_raw k (Nat.zero_le k) (by omega) hk
  have hcells_all : ∀ k < c.M, checkStripCell c k = true := fun k hk =>
    hcells k (Nat.zero_le k) (by omega) hk
  let p : Fin (c.M + 1) → ℝ := fun idx => (c.pNum.get c.depth idx.val : ℝ) / (c.pDen.get c.depth idx.val : ℝ)
  let v : Fin c.M → ℝ := fun idx => (c.v.get c.depth idx.val : ℝ) / (c.vScale : ℝ)
  let C' : ℝ := (c.cNum : ℝ) / (c.cDen : ℝ)
  let ρ : ℝ := (c.rhoNum : ℝ) / (c.rhoDen : ℝ)
  have hcDenR : (0 : ℝ) < (c.cDen : ℝ) := Nat.cast_pos.mpr hcDen
  have hrhoDenR : (0 : ℝ) < (c.rhoDen : ℝ) := Nat.cast_pos.mpr hrhoDen
  have hvScaleR : (0 : ℝ) < (c.vScale : ℝ) := Nat.cast_pos.mpr hvScale
  have hpDenR : ∀ k, k < c.M + 1 → (0 : ℝ) < (c.pDen.get c.depth k : ℝ) := fun k hk =>
    Nat.cast_pos.mpr (hpDen_pos k hk)
  have hp0 : p ⟨0, Nat.zero_lt_succ c.M⟩ = 1 := by
    dsimp only [p]
    have hpos := hpDenR 0 (Nat.zero_lt_succ c.M)
    rw [hp0_eq, div_self (ne_of_gt hpos)]
  have hpM : p ⟨c.M, Nat.lt_succ_self c.M⟩ = C' := by
    dsimp only [p, C']
    have hpos := hpDenR c.M (Nat.lt_succ_self c.M)
    rw [div_eq_div_iff (ne_of_gt hpos) (ne_of_gt hcDenR)]
    exact_mod_cast hpM_eq
  have hp_step : ∀ i : Fin c.M, p i.castSucc < p i.succ := fun i => by
    dsimp only [p]
    simp only [Fin.val_castSucc, Fin.val_succ]
    have h1 := hpDenR i.val (by omega)
    have h2 := hpDenR (i.val + 1) (by omega)
    rw [div_lt_div_iff₀ h1 h2]
    exact_mod_cast (hstep_v i.val i.isLt).1
  have hp_mono : StrictMono p := strictMono_of_step_real hp_step
  have hρ_pos : 0 < ρ := div_pos (Nat.cast_pos.mpr hrhoNum) hrhoDenR
  have hv1 : ∀ i : Fin c.M, 1 ≤ v i := fun i => by
    dsimp only [v]
    rw [one_le_div hvScaleR]
    exact_mod_cast (hstep_v i.val i.isLt).2
  have hi1_lo : p (⟨c.i1, hi1_lt⟩ : Fin c.M).castSucc ≤ (3 / 4 : ℝ) * C' := by
    dsimp only [p, C']
    exact div_le_mul_div_of_cross (hpDenR c.i1 (by omega)) hcDenR (by norm_num) (by exact_mod_cast hi1_lo_nat)
  have hi1_hi : (3 / 4 : ℝ) * C' < p (⟨c.i1, hi1_lt⟩ : Fin c.M).succ := by
    dsimp only [p, C']
    exact mul_div_lt_div_of_cross hcDenR (hpDenR (c.i1 + 1) (by omega)) (by norm_num) (by exact_mod_cast hi1_hi_nat)
  have hvi1_ge : ρ ≤ v ⟨c.i1, hi1_lt⟩ := by
    dsimp only [ρ, v]
    rw [div_le_div_iff₀ hrhoDenR hvScaleR]
    have hR : (c.rhoNum : ℝ) * (c.vScale : ℝ) ≤ (c.rhoDen : ℝ) * (c.v.get c.depth c.i1 : ℝ) := by
      exact_mod_cast hvi1_nat
    linarith
  have hp_le_C' : ∀ j : Fin c.M, p j.succ ≤ C' := fun j => by
    have h1 : p j.succ ≤ p ⟨c.M, Nat.lt_succ_self c.M⟩ := hp_mono.monotone (by
      show j.succ.val ≤ c.M; have := j.isLt; simp only [Fin.val_succ]; omega)
    rwa [hpM] at h1
  have hp_ge_1 : ∀ j : Fin c.M, (1 : ℝ) ≤ p j.castSucc := fun j => by
    have h1 : p ⟨0, Nat.zero_lt_succ c.M⟩ ≤ p j.castSucc := hp_mono.monotone (Fin.zero_le _)
    rwa [hp0] at h1
  have hsuper : ∀ (i : Fin c.M) (x : ℝ), p i.castSucc ≤ x → x < p i.succ →
      (∀ (ju : Fin c.M), p ju.castSucc ≤ (3 / 2 : ℝ) * x → (3 / 2 : ℝ) * x < p ju.succ →
        ∀ (jd : Fin c.M), p jd.castSucc ≤ (3 / 4 : ℝ) * x → (3 / 4 : ℝ) * x < p jd.succ →
          v ju + v jd ≤ ρ * v i) ∧
      (∀ (ju : Fin c.M), p ju.castSucc ≤ (3 / 2 : ℝ) * x → (3 / 2 : ℝ) * x < p ju.succ →
        (3 / 4 : ℝ) * x < 1 → v ju ≤ ρ * v i) ∧
      (∀ (jd : Fin c.M), p jd.castSucc ≤ (3 / 4 : ℝ) * x → (3 / 4 : ℝ) * x < p jd.succ →
        C' ≤ (3 / 2 : ℝ) * x → v jd ≤ ρ * v i) := by
    intro i x hxi_lo hxi_hi
    have hcell := hcells_all i.val i.isLt
    unfold checkStripCell at hcell
    dsimp only at hcell
    simp only [Bool.and_eq_true, leB_eq_true] at hcell
    rcases hcell with ⟨⟨huOk, hdOk⟩, hvOk⟩
    let uMaxN : ℕ :=
      match c.uRange.get c.depth i.val with
      | none => 0
      | some (lo, hi) => rangeMaxTree c.v c.depth lo (hi - lo)
    let dMaxN : ℕ :=
      match c.dRange.get c.depth i.val with
      | none => 0
      | some (lo, hi) => rangeMaxTree c.v c.depth lo (hi - lo)
    have hv_sum_R : ((uMaxN : ℝ) / (c.vScale : ℝ)) + ((dMaxN : ℝ) / (c.vScale : ℝ)) ≤ ρ * v i := by
      dsimp only [ρ, v]
      have hR : (c.rhoDen : ℝ) * ((uMaxN : ℝ) + (dMaxN : ℝ)) ≤
          (c.rhoNum : ℝ) * (c.v.get c.depth i.val : ℝ) := by exact_mod_cast hvOk
      rw [← add_div, div_mul_div_comm, div_le_div_iff₀ hvScaleR (mul_pos hrhoDenR hvScaleR)]
      nlinarith
    have hju_le : ∀ (ju : Fin c.M), p ju.castSucc ≤ (3 / 2 : ℝ) * x → (3 / 2 : ℝ) * x < p ju.succ →
        v ju ≤ (uMaxN : ℝ) / (c.vScale : ℝ) := by
      intro ju hlo hhi
      dsimp only [uMaxN]
      cases huR : c.uRange.get c.depth i.val with
      | none =>
        exfalso
        rw [huR] at huOk
        rw [leB_eq_true] at huOk
        have hC_le : C' ≤ (3 / 2 : ℝ) * p i.castSucc := by
          dsimp only [C', p]
          exact div_le_mul_div_of_cross hcDenR (hpDenR i.val (by omega)) (by norm_num) (by exact_mod_cast huOk)
        have hjuC := hp_le_C' ju
        linarith
      | some lh =>
        rcases lh with ⟨lo, hi⟩
        rw [huR] at huOk
        simp only [Bool.and_eq_true, Bool.or_eq_true, leB_eq_true, ltB_eq_true, eqB_eq_true] at huOk
        rcases huOk with ⟨⟨⟨hlo_hi, hhi_lt⟩, hlo_ineq⟩, hhi_ineq⟩
        have hlo_lt_M : lo < c.M := lt_of_le_of_lt hlo_hi hhi_lt
        have hloR : p (⟨lo, hlo_lt_M⟩ : Fin c.M).castSucc ≤ (3 / 2 : ℝ) * p i.castSucc := by
          dsimp only [p]
          exact div_le_mul_div_of_cross (hpDenR lo (by omega)) (hpDenR i.val (by omega))
            (by norm_num) (by exact_mod_cast hlo_ineq)
        have hlo_le : lo ≤ ju.val := by
          have hlt := hp_mono.lt_iff_lt.mp (show p (⟨lo, hlo_lt_M⟩ : Fin c.M).castSucc < p ju.succ by linarith)
          change lo < ju.val + 1 at hlt; omega
        have hhi_le : ju.val ≤ hi := by
          have hlt_p : p ju.castSucc < p (⟨hi, hhi_lt⟩ : Fin c.M).succ := by
            rcases hhi_ineq with hhiM | hhi_le_ineq
            · have heq_idx : (⟨hi, hhi_lt⟩ : Fin c.M).succ = ⟨c.M, Nat.lt_succ_self c.M⟩ :=
                Fin.ext (by simp only [Fin.val_succ]; exact hhiM)
              rw [heq_idx, hpM]
              exact lt_of_le_of_lt hlo (lt_of_lt_of_le hhi (hp_le_C' ju))
            · have hstep_R : (3 / 2 : ℝ) * p i.succ ≤ p (⟨hi, hhi_lt⟩ : Fin c.M).succ := by
                dsimp only [p]
                exact mul_div_le_div_of_cross (hpDenR (i.val + 1) (by omega))
                  (hpDenR (hi + 1) (by omega)) (by norm_num) (by exact_mod_cast hhi_le_ineq)
              linarith
          have hlt := hp_mono.lt_iff_lt.mp hlt_p
          change ju.val < hi + 1 at hlt; omega
        have hnat := get_le_rangeMaxTree c.v c.depth lo (hi - lo) ju.val hlo_le (by omega)
        dsimp only [v]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) (le_of_lt hvScaleR)
    have hjd_le : ∀ (jd : Fin c.M), p jd.castSucc ≤ (3 / 4 : ℝ) * x → (3 / 4 : ℝ) * x < p jd.succ →
        v jd ≤ (dMaxN : ℝ) / (c.vScale : ℝ) := by
      intro jd hlo hhi
      dsimp only [dMaxN]
      cases hdR : c.dRange.get c.depth i.val with
      | none =>
        exfalso
        rw [hdR] at hdOk
        rw [leB_eq_true] at hdOk
        have h1_ge : (3 / 4 : ℝ) * p i.succ ≤ 1 := by
          dsimp only [p]
          have hd_i1 := hpDenR (i.val + 1) (by omega)
          have heq : (3 / 4 : ℝ) * ((c.pNum.get c.depth (i.val + 1) : ℝ) / (c.pDen.get c.depth (i.val + 1) : ℝ)) =
              (3 * (c.pNum.get c.depth (i.val + 1) : ℝ)) / (4 * (c.pDen.get c.depth (i.val + 1) : ℝ)) := by ring
          simp only [Fin.val_succ]
          rw [heq, div_le_one (by positivity)]
          exact_mod_cast hdOk
        have hjd1 := hp_ge_1 jd
        linarith
      | some lh =>
        rcases lh with ⟨lo, hi⟩
        rw [hdR] at hdOk
        simp only [Bool.and_eq_true, Bool.or_eq_true, leB_eq_true, ltB_eq_true, eqB_eq_true] at hdOk
        rcases hdOk with ⟨⟨⟨hlo_hi, hhi_lt⟩, hlo_ineq⟩, hhi_ineq⟩
        have hlo_lt_M : lo < c.M := lt_of_le_of_lt hlo_hi hhi_lt
        have hlo_le : lo ≤ jd.val := by
          rcases hlo_ineq with hlo0 | hlo_le_ineq
          · omega
          · have hloR : p (⟨lo, hlo_lt_M⟩ : Fin c.M).castSucc ≤ (3 / 4 : ℝ) * p i.castSucc := by
              dsimp only [p]
              exact div_le_mul_div_of_cross (hpDenR lo (by omega)) (hpDenR i.val (by omega))
                (by norm_num) (by exact_mod_cast hlo_le_ineq)
            have hlt := hp_mono.lt_iff_lt.mp (show p (⟨lo, hlo_lt_M⟩ : Fin c.M).castSucc < p jd.succ by linarith)
            change lo < jd.val + 1 at hlt; omega
        have hhi_le : jd.val ≤ hi := by
          have hhiR : (3 / 4 : ℝ) * p i.succ ≤ p (⟨hi, hhi_lt⟩ : Fin c.M).succ := by
            dsimp only [p]
            exact mul_div_le_div_of_cross (hpDenR (i.val + 1) (by omega))
              (hpDenR (hi + 1) (by omega)) (by norm_num) (by exact_mod_cast hhi_ineq)
          have hlt := hp_mono.lt_iff_lt.mp (show p jd.castSucc < p (⟨hi, hhi_lt⟩ : Fin c.M).succ by linarith)
          change jd.val < hi + 1 at hlt; omega
        have hnat := get_le_rangeMaxTree c.v c.depth lo (hi - lo) jd.val hlo_le (by omega)
        dsimp only [v]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) (le_of_lt hvScaleR)
    have hu_nn : 0 ≤ (uMaxN : ℝ) / (c.vScale : ℝ) := by positivity
    have hd_nn : 0 ≤ (dMaxN : ℝ) / (c.vScale : ℝ) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · intro ju hulo huhi jd hdlo hdhi
      linarith [hju_le ju hulo huhi, hjd_le jd hdlo hdhi, hv_sum_R]
    · intro ju hulo huhi _
      linarith [hju_le ju hulo huhi, hv_sum_R]
    · intro jd hdlo hdhi _
      linarith [hjd_le jd hdlo hdhi, hv_sum_R]
  have hmain := validStripWords_card_le hM hp0 hpM hp_step hρ_pos hv1 hsuper hi1_lo hi1_hi hvi1_ge r
  exact hmain

/-- Period upper bound on a primitive nontrivial odd Syracuse cycle directly from a verified `StripCert`. -/
theorem syracuse_cycle_period_le_of_cert (c : StripCert) (hcert : checkStripCert c = true)
    {n₀ k : ℕ} {C : ℝ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hC_le : C ≤ 7 / 3)
    (hamp : (syrCycleMax n₀ k : ℝ) ≤ C * (syrCycleMin n₀ k : ℝ))
    (hCC' : C * (1 + 1 / 100000 : ℝ) < (c.cNum : ℝ) / (c.cDen : ℝ)) :
    ∃ r : ℕ, 1 ≤ r ∧ 3 ^ (r - 1) ≤ syrCycleMin n₀ k ∧ 3 ^ r ≤ 2 * syrCycleMin n₀ k ∧
      (k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * certPrefactor c * ((c.rhoNum : ℝ) / (c.rhoDen : ℝ)) ^ r := by
  obtain ⟨r, hr1, h3prev, h3le, hk_le⟩ :=
    syracuse_cycle_period_le_validStripWords hn hodd hk hcyc hprim hC_le hamp hCC'
  refine ⟨r, hr1, h3prev, h3le, ?_⟩
  have hkR : (k : ℝ) ≤ ((validStripWords ((c.cNum : ℝ) / (c.cDen : ℝ)) r).card : ℝ) := by
    exact_mod_cast hk_le
  exact le_trans hkR (validStripWords_card_le_of_cert c hcert r)

end StripCertEngine

/-!
## 2. Minimal-Period Reduction
-/

section MinimalPeriodReduction

private theorem syracuseIter_mod_period_sp {n₀ k : ℕ} (hcyc : syracuseIter k n₀ = n₀) (j : ℕ) :
    syracuseIter (j % k) n₀ = syracuseIter j n₀ := by
  have hmul : ∀ q r : ℕ, syracuseIter (r + q * k) n₀ = syracuseIter r n₀ := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + (q + 1) * k = (r + q * k) + k by ring, syracuseIter_add_period hcyc, ih]
  conv_rhs => rw [← Nat.mod_add_div j k, mul_comm]
  exact (hmul (j / k) (j % k)).symm

/-- **Minimal-Period Reduction**: any periodic Syracuse orbit `(n₀, k)` admits a minimal primitive
period `k' ≤ k` with the exact same `syrCycleMin` and `syrCycleMax`. -/
theorem syracuse_exists_primitive_period {n₀ k : ℕ} (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    ∃ k' : ℕ, 0 < k' ∧ k' ≤ k ∧ syracuseIter k' n₀ = n₀ ∧
      (∀ i < k', ∀ j < k', syracuseIter i n₀ = syracuseIter j n₀ → i = j) ∧
      syrCycleMin n₀ k' = syrCycleMin n₀ k ∧
      syrCycleMax n₀ k' = syrCycleMax n₀ k := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ syracuseIter m n₀ = n₀ := ⟨k, hk, hcyc⟩
  set k' := Nat.find hex
  have hk'_spec : 0 < k' ∧ syracuseIter k' n₀ = n₀ := Nat.find_spec hex
  have hk'_le : k' ≤ k := Nat.find_min' hex ⟨hk, hcyc⟩
  have hprim : ∀ i < k', ∀ j < k', syracuseIter i n₀ = syracuseIter j n₀ → i = j := by
    intro i hi j hj hij
    by_contra hne
    have hlt_case : ∀ a b : ℕ, a < b → b < k' → syracuseIter a n₀ = syracuseIter b n₀ → False := by
      intro a b hab hbk hEq
      have hshift : syracuseIter (b - a) n₀ = n₀ := by
        have h1 : syracuseIter (k' - a) (syracuseIter a n₀) = n₀ := by
          rw [← syracuseIter_add, Nat.sub_add_cancel (by omega), hk'_spec.2]
        have h2 : syracuseIter (k' - a) (syracuseIter b n₀) = syracuseIter (b - a) n₀ := by
          rw [← syracuseIter_add,
            show k' - a + b = (b - a) + k' by omega,
            syracuseIter_add_period hk'_spec.2]
        rw [← h2, ← hEq, h1]
      exact Nat.find_min hex (show b - a < k' by omega) ⟨by omega, hshift⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_case i j hlt hj hij
    · exact hlt_case j i hgt hi hij.symm
  have hmin_eq : syrCycleMin n₀ k' = syrCycleMin n₀ k := by
    apply le_antisymm
    · rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, _, hj_eq⟩
      rw [← hj_eq, ← syracuseIter_mod_period_sp hk'_spec.2 j]
      exact syrCycleMin_le (Nat.mod_lt j hk'_spec.1)
    · rcases exists_syrCycleMin hk'_spec.1 (n₀ := n₀) with ⟨j, hj, hj_eq⟩
      rw [← hj_eq]
      exact syrCycleMin_le (lt_of_lt_of_le hj hk'_le)
  have hmax_eq : syrCycleMax n₀ k' = syrCycleMax n₀ k := by
    apply le_antisymm
    · rcases exists_syrCycleMax hk'_spec.1 (n₀ := n₀) with ⟨j, hj, hj_eq⟩
      rw [← hj_eq]
      exact le_syrCycleMax (lt_of_lt_of_le hj hk'_le)
    · rcases exists_syrCycleMax hk (n₀ := n₀) with ⟨j, _, hj_eq⟩
      rw [← hj_eq, ← syracuseIter_mod_period_sp hk'_spec.2 j]
      exact le_syrCycleMax (Nat.mod_lt j hk'_spec.1)
  exact ⟨k', hk'_spec.1, hk'_le, hk'_spec.2, hprim, hmin_eq, hmax_eq⟩

end MinimalPeriodReduction

/-!
## 3. Universal Strip-Finiteness and Explicit Computable-Bound Master Theorems
-/

section StripFinitenessEngine

/-- Pure-rational power witness for `(a / b : ℝ) < (3 : ℝ) ^ ((p : ℝ) / q)`. -/
theorem rat_lt_three_rpow_of_pow_lt {a b p q : ℕ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hpow : a ^ q < 3 ^ p * b ^ q) :
    ((a : ℝ) / (b : ℝ)) < (3 : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpowR : ((a : ℝ) / (b : ℝ)) ^ q < (3 : ℝ) ^ p := by
    rw [div_pow, div_lt_iff₀ (pow_pos hbR q)]
    exact_mod_cast hpow
  have h3_rpow : ((3 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (3 : ℝ) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast]
  by_contra hge
  push Not at hge
  have hge_pow : ((3 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q ≤ ((a : ℝ) / (b : ℝ)) ^ q :=
    pow_le_pow_left₀ (by positivity) hge q
  rw [h3_rpow] at hge_pow
  linarith

/-- Elementary quadratic binomial lower bound `(1 + δ) ^ r ≥ 1 + r * δ + (r * (r - 1) / 2) * δ ^ 2`. -/
private theorem one_add_pow_ge_quad {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ r : ℕ, 1 + (r : ℝ) * δ + ((r : ℝ) * ((r : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ r
  | 0 => by simp
  | 1 => by simp
  | r + 2 => by
    have ih := one_add_pow_ge_quad hδ (r + 1)
    have hmul : (1 + ((r + 1 : ℕ) : ℝ) * δ + (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) / 2) * δ ^ 2) *
        (1 + δ) ≤ (1 + δ) ^ (r + 1) * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    rw [← pow_succ] at hmul
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hrem : (0 : ℝ) ≤ (((r : ℝ) + 1) * (r : ℝ) / 2) * δ ^ 3 := by positivity
    push_cast at hmul ⊢
    nlinarith

private theorem exists_r_bound_of_exp_gt_linear {q B : ℝ} (hq : 1 < q) (hB : 0 < B) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → B * ((r + 1 : ℕ) : ℝ) < q ^ r := by
  set δ := q - 1
  have hδ : 0 < δ := by linarith
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (4 * B / δ ^ 2 + 2)
  refine ⟨max R₀ 3, fun r hr => ?_⟩
  have hr3 : 3 ≤ r := le_trans (le_max_right _ _) hr
  have hrR0 : (R₀ : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hr)
  have hq_eq : q = 1 + δ := by ring
  rw [hq_eq]
  have hquad := one_add_pow_ge_quad hδ.le r
  have hr_ge3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
  have h1 : (r : ℝ) * ((r : ℝ) - 1) / 2 ≥ (r : ℝ) * ((r : ℝ) - 2) / 2 := by nlinarith
  have h2 : 4 * B / δ ^ 2 < (r : ℝ) - 2 := by linarith
  have h3 : 4 * B < ((r : ℝ) - 2) * δ ^ 2 := (div_lt_iff₀ (pow_pos hδ 2)).mp h2
  have h4 : (r : ℝ) * ((r : ℝ) - 1) / 2 * δ ^ 2 > 2 * B * (r : ℝ) := by nlinarith
  have h5 : B * ((r + 1 : ℕ) : ℝ) ≤ 2 * B * (r : ℝ) := by push_cast; nlinarith
  nlinarith

/-- **Universal Strip-Finiteness on Primitive Pairs**. -/
theorem syracuse_primitive_cycles_strip_finite_of_poly_period
    {C C' ρ A α : ℝ} (hC_pos : 0 < C) (hC_le : C ≤ 7 / 3)
    (hCC' : C * (1 + 1 / 100000 : ℝ) < C')
    (hρ1 : 1 ≤ ρ) (hA_pos : 0 < A) (hα_pos : 0 < α)
    (hcontr : ρ < (3 : ℝ) ^ α)
    (hstrip : ∀ r : ℕ, ((validStripWords C' r).card : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * A * ρ ^ r)
    (hper : ∃ c > 0, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c * (syrCycleMin n₀ k : ℝ) ^ α ≤ (k : ℝ)) :
    Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
      (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
      (syrCycleMax p.1 p.2 : ℝ) ≤ C * (syrCycleMin p.1 p.2 : ℝ)} := by
  rcases hper with ⟨c, hc_pos, hper_c⟩
  have hρ_pos : 0 < ρ := by linarith
  have h3α_pos : (0 : ℝ) < (3 : ℝ) ^ α := by positivity
  set q := (3 : ℝ) ^ α / ρ
  have hq_gt1 : 1 < q := (one_lt_div hρ_pos).mpr hcontr
  set B := (3 : ℝ) ^ α * A / c
  have hB_pos : 0 < B := by positivity
  obtain ⟨R, hR⟩ := exists_r_bound_of_exp_gt_linear hq_gt1 hB_pos
  set Kmax : ℝ := ((R + 1 : ℕ) : ℝ) * A * ρ ^ R
  have hKmax_pos : 0 < Kmax := by positivity
  set NminMax : ℝ := (Kmax / c) ^ (1 / α)
  set N0Max : ℝ := C * NminMax
  refine ((Finset.Icc 0 ⌊N0Max⌋₊ ×ˢ Finset.Icc 0 ⌊Kmax⌋₊ : Finset (ℕ × ℕ)).finite_toSet).subset ?_
  rintro ⟨n₀, k⟩ ⟨hn, hodd, hk, hcyc, hprim, hamp⟩
  obtain ⟨r, hr1, h3prev, _, hk_le_card⟩ :=
    syracuse_cycle_period_le_validStripWords hn hodd hk hcyc hprim hC_le hamp hCC'
  have hk_le_r : (k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * A * ρ ^ r :=
    le_trans (by exact_mod_cast hk_le_card) (hstrip r)
  have hper_k := hper_c hn hodd hk hcyc
  have hr_lt : r < R := by
    by_contra hge
    push Not at hge
    have hbig := hR r hge
    have h3prev_R : ((3 : ℝ) ^ (r - 1)) ≤ (syrCycleMin n₀ k : ℝ) := by exact_mod_cast h3prev
    have hrpow_le : ((3 : ℝ) ^ (r - 1)) ^ α ≤ (syrCycleMin n₀ k : ℝ) ^ α :=
      Real.rpow_le_rpow (by positivity) h3prev_R hα_pos.le
    have h3_split : ((3 : ℝ) ^ (r - 1)) ^ α * (3 : ℝ) ^ α = ((3 : ℝ) ^ α) ^ r := by
      rw [← Real.rpow_natCast (3 : ℝ) (r - 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_natCast ((3 : ℝ) ^ α) r,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      have hr_sub : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr1
      nlinarith
    have hineq : c * ((3 : ℝ) ^ (r - 1)) ^ α ≤ ((r + 1 : ℕ) : ℝ) * A * ρ ^ r :=
      le_trans (mul_le_mul_of_nonneg_left hrpow_le hc_pos.le) (le_trans hper_k hk_le_r)
    have hq_le : q ^ r ≤ B * ((r + 1 : ℕ) : ℝ) := by
      dsimp only [q, B]
      rw [div_pow, div_le_iff₀ (pow_pos hρ_pos r)]
      have hmul := mul_le_mul_of_nonneg_right hineq h3α_pos.le
      have hlhs : c * ((3 : ℝ) ^ (r - 1)) ^ α * (3 : ℝ) ^ α = c * ((3 : ℝ) ^ α) ^ r := by
        rw [mul_assoc, h3_split]
      rw [hlhs] at hmul
      have hdiv : ((3 : ℝ) ^ α) ^ r ≤ ((3 : ℝ) ^ α * A * ((r + 1 : ℕ) : ℝ) * ρ ^ r) / c :=
        (le_div_iff₀ hc_pos).mpr (by linarith)
      have hEq : (3 : ℝ) ^ α * A * ((r + 1 : ℕ) : ℝ) * ρ ^ r / c =
          (3 : ℝ) ^ α * A / c * ((r + 1 : ℕ) : ℝ) * ρ ^ r := by ring
      linarith
    linarith
  have hk_le_Kmax : (k : ℝ) ≤ Kmax := by
    dsimp only [Kmax]
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by exact_mod_cast (show r + 1 ≤ R + 1 by omega)
    have hρ_le : ρ ^ r ≤ ρ ^ R := pow_le_pow_right₀ hρ1 (le_of_lt hr_lt)
    have h1 : ((r + 1 : ℕ) : ℝ) * A ≤ ((R + 1 : ℕ) : ℝ) * A :=
      mul_le_mul_of_nonneg_right hr1_le hA_pos.le
    calc
      (k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * A * ρ ^ r := hk_le_r
      _ ≤ ((R + 1 : ℕ) : ℝ) * A * ρ ^ R :=
        mul_le_mul h1 hρ_le (by positivity) (by positivity)
  have hnmin_le : (syrCycleMin n₀ k : ℝ) ≤ NminMax := by
    have h1 : (syrCycleMin n₀ k : ℝ) ^ α ≤ Kmax / c :=
      (le_div_iff₀ hc_pos).mpr (by linarith)
    have h2 : ((syrCycleMin n₀ k : ℝ) ^ α) ^ (1 / α) ≤ (Kmax / c) ^ (1 / α) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel (ne_of_gt hα_pos),
      Real.rpow_one] at h2
    exact h2
  have hn0_le : (n₀ : ℝ) ≤ N0Max := by
    have hn0_max : n₀ ≤ syrCycleMax n₀ k := by
      have := le_syrCycleMax (n₀ := n₀) (k := k) (j := 0) hk
      simpa using this
    have hn0_max_R : (n₀ : ℝ) ≤ (syrCycleMax n₀ k : ℝ) := by exact_mod_cast hn0_max
    dsimp only [N0Max]
    nlinarith
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Nat.zero_le, true_and]
  exact ⟨Nat.le_floor hn0_le, Nat.le_floor hk_le_Kmax⟩

/-- **Universal Strip-Finiteness on Cycle Elements `n₀`** (no primitivity hypothesis on `k`!). -/
theorem syracuse_cycles_strip_finite_of_poly_period
    {C C' ρ A α : ℝ} (hC_pos : 0 < C) (hC_le : C ≤ 7 / 3)
    (hCC' : C * (1 + 1 / 100000 : ℝ) < C')
    (hρ1 : 1 ≤ ρ) (hA_pos : 0 < A) (hα_pos : 0 < α)
    (hcontr : ρ < (3 : ℝ) ^ α)
    (hstrip : ∀ r : ℕ, ((validStripWords C' r).card : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * A * ρ ^ r)
    (hper : ∃ c > 0, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c * (syrCycleMin n₀ k : ℝ) ^ α ≤ (k : ℝ)) :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧ ∃ k : ℕ, 0 < k ∧ syracuseIter k n₀ = n₀ ∧
      (syrCycleMax n₀ k : ℝ) ≤ C * (syrCycleMin n₀ k : ℝ)} := by
  have hfin := syracuse_primitive_cycles_strip_finite_of_poly_period hC_pos hC_le hCC' hρ1 hA_pos
    hα_pos hcontr hstrip hper
  refine (hfin.image Prod.fst).subset ?_
  rintro n₀ ⟨hn, hodd, k, hk, hcyc, hamp⟩
  obtain ⟨k', hk', _, hcyc', hprim', hmin_eq, hmax_eq⟩ := syracuse_exists_primitive_period hk hcyc
  refine ⟨(n₀, k'), ⟨hn, hodd, hk', hcyc', hprim', ?_⟩, rfl⟩
  rwa [hmin_eq, hmax_eq]

private theorem cert_pos_fields (cert : StripCert) (hcert : checkStripCert cert = true) :
    0 < cert.rhoNum ∧ 0 < cert.rhoDen ∧ 0 < certPrefactor cert := by
  unfold checkStripCert at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨hhdr, hmono⟩, _⟩
  unfold checkStripHeader at hhdr
  simp only [Bool.and_eq_true, ltB_eq_true, eqB_eq_true, leB_eq_true] at hhdr
  rcases hhdr with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, hpow_d⟩, _⟩, _⟩, hrhoNum⟩, hrhoDen⟩, hvScale⟩, hi1_lt⟩,
      _⟩, _⟩, _⟩, _⟩, _⟩
  unfold checkStripMono at hmono
  simp only [Bool.and_eq_true, checkAllBits_eq_true, ltB_eq_true, leB_eq_true] at hmono
  have hv0_ge : cert.vScale ≤ cert.v.get cert.depth 0 := (hmono.2 0 (Nat.zero_le 0) (by omega) hM).2
  have hvi1_ge : cert.vScale ≤ cert.v.get cert.depth cert.i1 :=
    (hmono.2 cert.i1 (Nat.zero_le _) (by omega) hi1_lt).2
  refine ⟨hrhoNum, hrhoDen, ?_⟩
  unfold certPrefactor
  have h0 : (0 : ℝ) < (cert.v.get cert.depth 0 : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hvScale hv0_ge)
  have h1 : (0 : ℝ) < (cert.v.get cert.depth cert.i1 : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hvScale hvi1_ge)
  have hs : (0 : ℝ) < (cert.vScale : ℝ) := Nat.cast_pos.mpr hvScale
  have hrn : (0 : ℝ) < (cert.rhoNum : ℝ) := Nat.cast_pos.mpr hrhoNum
  have hrd : (0 : ℝ) < (cert.rhoDen : ℝ) := Nat.cast_pos.mpr hrhoDen
  positivity

/-- Direct strip-finiteness on cycle elements `n₀` from a kernel-verified `StripCert`. -/
theorem syracuse_cycles_strip_finite_of_cert (cert : StripCert) (hcert : checkStripCert cert = true)
    {C : ℝ} {p q : ℕ} (hC_pos : 0 < C) (hC_le : C ≤ 7 / 3)
    (hCC' : C * (1 + 1 / 100000 : ℝ) < (cert.cNum : ℝ) / (cert.cDen : ℝ))
    (hρ1 : cert.rhoDen ≤ cert.rhoNum) (hp : 0 < p) (hq : 0 < q)
    (hcontr : cert.rhoNum ^ q < 3 ^ p * cert.rhoDen ^ q)
    (hper : ∃ c > 0, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c * (syrCycleMin n₀ k : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (k : ℝ)) :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧ ∃ k : ℕ, 0 < k ∧ syracuseIter k n₀ = n₀ ∧
      (syrCycleMax n₀ k : ℝ) ≤ C * (syrCycleMin n₀ k : ℝ)} := by
  rcases cert_pos_fields cert hcert with ⟨hrhoNum, hrhoDen, hA_pos⟩
  have hρ_ge1 : (1 : ℝ) ≤ (cert.rhoNum : ℝ) / (cert.rhoDen : ℝ) := by
    rw [one_le_div (Nat.cast_pos.mpr hrhoDen)]
    exact_mod_cast hρ1
  exact syracuse_cycles_strip_finite_of_poly_period hC_pos hC_le hCC' hρ_ge1 hA_pos
    (div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq))
    (rat_lt_three_rpow_of_pow_lt hrhoNum hrhoDen hq hcontr)
    (validStripWords_card_le_of_cert cert hcert) hper

/-- Direct strip-finiteness on primitive pairs `(n₀, k)` from a kernel-verified `StripCert`. -/
theorem syracuse_primitive_cycles_strip_finite_of_cert (cert : StripCert)
    (hcert : checkStripCert cert = true)
    {C : ℝ} {p q : ℕ} (hC_pos : 0 < C) (hC_le : C ≤ 7 / 3)
    (hCC' : C * (1 + 1 / 100000 : ℝ) < (cert.cNum : ℝ) / (cert.cDen : ℝ))
    (hρ1 : cert.rhoDen ≤ cert.rhoNum) (hp : 0 < p) (hq : 0 < q)
    (hcontr : cert.rhoNum ^ q < 3 ^ p * cert.rhoDen ^ q)
    (hper : ∃ c > 0, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c * (syrCycleMin n₀ k : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (k : ℝ)) :
    Set.Finite {p_pair : ℕ × ℕ | 1 < p_pair.1 ∧ Odd p_pair.1 ∧ 0 < p_pair.2 ∧
      syracuseIter p_pair.2 p_pair.1 = p_pair.1 ∧
      (∀ i < p_pair.2, ∀ j < p_pair.2, syracuseIter i p_pair.1 = syracuseIter j p_pair.1 → i = j) ∧
      (syrCycleMax p_pair.1 p_pair.2 : ℝ) ≤ C * (syrCycleMin p_pair.1 p_pair.2 : ℝ)} := by
  rcases cert_pos_fields cert hcert with ⟨hrhoNum, hrhoDen, hA_pos⟩
  have hρ_ge1 : (1 : ℝ) ≤ (cert.rhoNum : ℝ) / (cert.rhoDen : ℝ) := by
    rw [one_le_div (Nat.cast_pos.mpr hrhoDen)]
    exact_mod_cast hρ1
  exact syracuse_primitive_cycles_strip_finite_of_poly_period hC_pos hC_le hCC' hρ_ge1 hA_pos
    (div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq))
    (rat_lt_three_rpow_of_pow_lt hrhoNum hrhoDen hq hcontr)
    (validStripWords_card_le_of_cert cert hcert) hper

/-- **Explicit Computable `r`-Cutoff Lemma**. -/
theorem syracuse_cycle_explicit_r_lt_of_cert (cert : StripCert) (hcert : checkStripCert cert = true)
    {n₀ k R p q : ℕ} {C c : ℝ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hC_le : C ≤ 7 / 3)
    (hamp : (syrCycleMax n₀ k : ℝ) ≤ C * (syrCycleMin n₀ k : ℝ))
    (hCC' : C * (1 + 1 / 100000 : ℝ) < (cert.cNum : ℝ) / (cert.cDen : ℝ))
    (hc : 0 < c) (hp : 0 < p) (hq : 0 < q) (hR1 : 1 ≤ R)
    (hper : c * (syrCycleMin n₀ k : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (k : ℝ))
    (hbase : (((R + 1 : ℕ) : ℝ) * certPrefactor cert * ((cert.rhoNum : ℝ) / (cert.rhoDen : ℝ)) ^ R) <
      c * ((3 : ℝ) ^ (R - 1)) ^ ((p : ℝ) / (q : ℝ)))
    (hstep : ((((R + 2 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ)) * ((cert.rhoNum : ℝ) / (cert.rhoDen : ℝ))) ^ q ≤
      (3 : ℝ) ^ p) :
    ∃ r : ℕ, 1 ≤ r ∧ r < R ∧ 3 ^ (r - 1) ≤ syrCycleMin n₀ k ∧ 3 ^ r ≤ 2 * syrCycleMin n₀ k ∧
      (k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * certPrefactor cert * ((cert.rhoNum : ℝ) / (cert.rhoDen : ℝ)) ^ r := by
  obtain ⟨r, hr1, h3prev, h3le, hk_le⟩ :=
    syracuse_cycle_period_le_of_cert cert hcert hn hodd hk hcyc hprim hC_le hamp hCC'
  rcases cert_pos_fields cert hcert with ⟨hrhoNum, hrhoDen, _⟩
  let ρ : ℝ := (cert.rhoNum : ℝ) / (cert.rhoDen : ℝ)
  have hρ_pos : 0 < ρ := div_pos (Nat.cast_pos.mpr hrhoNum) (Nat.cast_pos.mpr hrhoDen)
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hα_pos : (0 : ℝ) < (p : ℝ) / (q : ℝ) := div_pos (Nat.cast_pos.mpr hp) hqR
  have hstep_rpow : (((R + 2 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ)) * ρ ≤ (3 : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
    have h3_rpow : ((3 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (3 : ℝ) ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast]
    by_contra hgt
    push Not at hgt
    have hpow := pow_lt_pow_left₀ hgt (by positivity) (by omega : q ≠ 0)
    rw [h3_rpow] at hpow
    linarith
  have hall : ∀ m : ℕ, R ≤ m →
      (((m + 1 : ℕ) : ℝ) * certPrefactor cert * ρ ^ m) <
        c * ((3 : ℝ) ^ (m - 1)) ^ ((p : ℝ) / (q : ℝ)) := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simpa using hbase
    | succ d ih =>
      have hprev := ih (Nat.le_add_right R d)
      set t := R + d
      have ht_ge : R ≤ t := Nat.le_add_right R d
      have ht1 : 1 ≤ t := le_trans hR1 ht_ge
      have hrat : ((t + 2 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) ≤ ((R + 2 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have htR : (R : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
        push_cast; nlinarith
      have hmul_step : (((t + 2 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) * ρ ≤ (3 : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
        le_trans (mul_le_mul_of_nonneg_right hrat hρ_pos.le) hstep_rpow
      have hlhs_eq : (((t + 1 + 1 : ℕ) : ℝ) * certPrefactor cert * ρ ^ (t + 1)) =
          (((t + 1 : ℕ) : ℝ) * certPrefactor cert * ρ ^ t) * ((((t + 2 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) * ρ) := by
        have ht1_ne : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [pow_succ]
        field_simp [ht1_ne]
      have hrhs_eq : c * ((3 : ℝ) ^ (t + 1 - 1)) ^ ((p : ℝ) / (q : ℝ)) =
          (c * ((3 : ℝ) ^ (t - 1)) ^ ((p : ℝ) / (q : ℝ))) * (3 : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
        have hsub : t + 1 - 1 = (t - 1) + 1 := by omega
        rw [hsub, pow_succ, Real.mul_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 3), mul_assoc]
      have hfac_pos : 0 < (((t + 2 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) * ρ := by positivity
      have h1 : (((t + 1 : ℕ) : ℝ) * certPrefactor cert * ρ ^ t) *
          ((((t + 2 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) * ρ) <
          (c * ((3 : ℝ) ^ (t - 1)) ^ ((p : ℝ) / (q : ℝ))) *
          ((((t + 2 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) * ρ) :=
        mul_lt_mul_of_pos_right hprev hfac_pos
      have h2 : (c * ((3 : ℝ) ^ (t - 1)) ^ ((p : ℝ) / (q : ℝ))) *
          ((((t + 2 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) * ρ) ≤
          (c * ((3 : ℝ) ^ (t - 1)) ^ ((p : ℝ) / (q : ℝ))) * (3 : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul_step (by positivity)
      rw [show R + (d + 1) = t + 1 by omega, hlhs_eq, hrhs_eq]
      exact lt_of_lt_of_le h1 h2
  have hr_lt : r < R := by
    by_contra hge
    push Not at hge
    have hlt := hall r hge
    have h3prev_R : ((3 : ℝ) ^ (r - 1)) ≤ (syrCycleMin n₀ k : ℝ) := by exact_mod_cast h3prev
    have hrpow_le : ((3 : ℝ) ^ (r - 1)) ^ ((p : ℝ) / (q : ℝ)) ≤
        (syrCycleMin n₀ k : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h3prev_R hα_pos.le
    have hlo : c * ((3 : ℝ) ^ (r - 1)) ^ ((p : ℝ) / (q : ℝ)) ≤ (k : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hrpow_le hc.le) hper
    linarith
  exact ⟨r, hr1, hr_lt, h3prev, h3le, hk_le⟩

end StripFinitenessEngine

/-!
## 4. Verified Certificates (`14`, `20`, and `110` Cells) & Parameterized Track A / B Theorems
-/

section VerifiedStripCertificates

def cert2219 : StripCert where
  M := 14
  depth := 4
  cNum := 131072
  cDen := 59049
  rhoNum := 449
  rhoDen := 400
  vScale := 1000000
  i1 := 9
  pNum := (.node (.node (.node (.node (.leaf 1) (.leaf 128)) (.node (.leaf 8192) (.leaf 1048576))) (.node (.node (.leaf 65536) (.leaf 16)) (.node (.leaf 1024) (.leaf 131072)))) (.node (.node (.node (.leaf 256) (.leaf 32768)) (.node (.leaf 4) (.leaf 512))) (.node (.node (.leaf 32) (.leaf 4096)) (.node (.leaf 262144) (.leaf 1)))))
  pDen := (.node (.node (.node (.node (.leaf 1) (.leaf 81)) (.node (.leaf 6561) (.leaf 531441))) (.node (.node (.leaf 59049) (.leaf 9)) (.node (.leaf 729) (.leaf 59049)))) (.node (.node (.node (.leaf 243) (.leaf 19683)) (.node (.leaf 3) (.leaf 243))) (.node (.node (.leaf 27) (.leaf 2187)) (.node (.leaf 177147) (.leaf 1)))))
  v := (.node (.node (.node (.node (.leaf 1000000) (.leaf 1259885)) (.node (.leaf 1587311) (.leaf 1000000))) (.node (.node (.leaf 1259832) (.leaf 1587379)) (.node (.leaf 1999915) (.leaf 1000000)))) (.node (.node (.node (.leaf 1122422) (.leaf 1414123)) (.node (.leaf 1781785) (.leaf 1122422))) (.node (.node (.leaf 1414184) (.leaf 1781709)) (.node (.leaf 1122375) (.leaf 1000000)))))
  uRange := (.node (.node (.node (.node (.leaf (some (7, 7))) (.leaf none)) (.node (.leaf (some (11, 12))) (.leaf none))) (.node (.node (.leaf (some (9, 9))) (.leaf none)) (.node (.leaf (some (13, 13))) (.leaf none)))) (.node (.node (.node (.leaf (some (8, 8))) (.leaf none)) (.node (.leaf (some (12, 12))) (.leaf none))) (.node (.node (.leaf (some (10, 10))) (.leaf none)) (.node (.leaf none) (.leaf none)))))
  dRange := (.node (.node (.node (.node (.leaf none) (.leaf (some (3, 3)))) (.node (.leaf none) (.leaf (some (7, 7))))) (.node (.node (.leaf none) (.leaf (some (5, 5)))) (.node (.leaf (some (1, 1))) (.leaf none)))) (.node (.node (.node (.leaf none) (.leaf (some (4, 4)))) (.node (.leaf (some (0, 0))) (.leaf (some (8, 8))))) (.node (.node (.leaf none) (.leaf (some (6, 6)))) (.node (.leaf (some (2, 2))) (.leaf none)))))

def cert22499 : StripCert where
  M := 20
  depth := 5
  cNum := 9
  cDen := 4
  rhoNum := 5651
  rhoDen := 5000
  vScale := 1000000
  i1 := 12
  pNum := (.node (.node (.node (.node (.node (.leaf 1) (.leaf 1048576)) (.node (.leaf 1024) (.leaf 1))) (.node (.node (.leaf 32) (.leaf 9)) (.node (.leaf 32768) (.leaf 1)))) (.node (.node (.node (.leaf 65536) (.leaf 512)) (.node (.leaf 3) (.leaf 1))) (.node (.node (.leaf 2097152) (.leaf 1)) (.node (.leaf 16) (.leaf 1))))) (.node (.node (.node (.node (.leaf 256) (.leaf 2)) (.node (.leaf 262144) (.leaf 1))) (.node (.node (.leaf 8192) (.leaf 1)) (.node (.leaf 8388608) (.leaf 1)))) (.node (.node (.node (.leaf 16777216) (.leaf 131072)) (.node (.leaf 128) (.leaf 1))) (.node (.node (.leaf 4) (.leaf 1)) (.node (.leaf 4096) (.leaf 1))))))
  pDen := (.node (.node (.node (.node (.node (.leaf 1) (.leaf 531441)) (.node (.leaf 729) (.leaf 1))) (.node (.node (.leaf 27) (.leaf 4)) (.node (.leaf 19683) (.leaf 1)))) (.node (.node (.node (.leaf 59049) (.leaf 243)) (.node (.leaf 2) (.leaf 1))) (.node (.node (.leaf 1594323) (.leaf 1)) (.node (.leaf 9) (.leaf 1))))) (.node (.node (.node (.node (.leaf 243) (.leaf 1)) (.node (.leaf 177147) (.leaf 1))) (.node (.node (.leaf 6561) (.leaf 1)) (.node (.leaf 4782969) (.leaf 1)))) (.node (.node (.node (.leaf 14348907) (.leaf 59049)) (.node (.leaf 81) (.leaf 1))) (.node (.node (.leaf 3) (.leaf 1)) (.node (.leaf 2187) (.leaf 1))))))
  v := (.node (.node (.node (.node (.node (.leaf 1000000) (.leaf 1842318)) (.node (.leaf 1919541) (.leaf 1000000))) (.node (.node (.leaf 1385475) (.leaf 1000000)) (.node (.leaf 1329738) (.leaf 1000000)))) (.node (.node (.node (.leaf 1176582) (.leaf 1084704)) (.node (.leaf 1129249) (.leaf 1000000))) (.node (.node (.leaf 1630125) (.leaf 1000000)) (.node (.leaf 1565822) (.leaf 1000000))))) (.node (.node (.node (.node (.leaf 1084704) (.leaf 1000000)) (.node (.leaf 2082133) (.leaf 1000000))) (.node (.node (.leaf 1502830) (.leaf 1000000)) (.node (.leaf 1442372) (.leaf 1000000)))) (.node (.node (.node (.leaf 1276243) (.leaf 1176582)) (.node (.leaf 1225900) (.leaf 1000000))) (.node (.node (.leaf 1769645) (.leaf 1000000)) (.node (.leaf 1698453) (.leaf 1000000))))))
  uRange := (.node (.node (.node (.node (.node (.leaf (some (10, 10))) (.leaf none)) (.node (.leaf (some (18, 18))) (.leaf none))) (.node (.node (.leaf (some (14, 14))) (.leaf none)) (.node (.leaf none) (.leaf none)))) (.node (.node (.node (.leaf (some (12, 12))) (.leaf none)) (.node (.leaf none) (.leaf none))) (.node (.node (.leaf (some (16, 16))) (.leaf none)) (.node (.leaf none) (.leaf none))))) (.node (.node (.node (.node (.leaf (some (11, 11))) (.leaf none)) (.node (.leaf (some (19, 19))) (.leaf none))) (.node (.node (.leaf (some (15, 15))) (.leaf none)) (.node (.leaf none) (.leaf none)))) (.node (.node (.node (.leaf (some (13, 13))) (.leaf none)) (.node (.leaf none) (.leaf none))) (.node (.node (.leaf (some (17, 17))) (.leaf none)) (.node (.leaf none) (.leaf none))))))
  dRange := (.node (.node (.node (.node (.node (.leaf none) (.leaf (some (9, 9)))) (.node (.leaf (some (1, 1))) (.leaf none))) (.node (.node (.leaf none) (.leaf none)) (.node (.leaf (some (5, 5))) (.leaf none)))) (.node (.node (.node (.leaf none) (.leaf (some (11, 11)))) (.node (.leaf (some (2, 3))) (.leaf none))) (.node (.node (.leaf none) (.leaf none)) (.node (.leaf (some (7, 7))) (.leaf none))))) (.node (.node (.node (.node (.leaf none) (.leaf (some (10, 10)))) (.node (.leaf (some (2, 2))) (.leaf none))) (.node (.node (.leaf none) (.leaf none)) (.node (.leaf (some (6, 6))) (.leaf none)))) (.node (.node (.node (.leaf none) (.leaf (some (12, 12)))) (.node (.leaf (some (4, 4))) (.leaf none))) (.node (.node (.leaf (some (0, 0))) (.leaf none)) (.node (.leaf (some (8, 8))) (.leaf none))))))

def cert2253 : StripCert where
  M := 110
  depth := 7
  cNum := 1127
  cDen := 500
  rhoNum := 11363
  rhoDen := 10000
  vScale := 1000000
  i1 := 71
  pNum := (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 5322107026194090155835392)) (.node (.leaf 340614849676421769973465088) (.leaf 140737488355328))) (.node (.node (.leaf 2724918797411374159787720704) (.leaf 665263378274261269479424)) (.node (.leaf 42576856209552721246683136) (.leaf 1)))) (.node (.node (.node (.leaf 288512) (.leaf 2305843009213693952)) (.node (.leaf 4508) (.leaf 40604454240372391936))) (.node (.node (.leaf 36064) (.leaf 288230376151711744)) (.node (.leaf 1127) (.leaf 1))))) (.node (.node (.node (.node (.leaf 79305574688227328) (.leaf 19361712570368)) (.node (.leaf 1239149604503552) (.leaf 512))) (.node (.node (.leaf 9913196836028416) (.leaf 2420214071296)) (.node (.leaf 154893700562944) (.leaf 1)))) (.node (.node (.node (.leaf 34359738368) (.leaf 8388608)) (.node (.leaf 536870912) (.leaf 147718144))) (.node (.node (.leaf 4294967296) (.leaf 1048576)) (.node (.leaf 67108864) (.leaf 1)))))) (.node (.node (.node (.node (.node (.leaf 41578961142141329342464) (.leaf 10151113560093097984)) (.node (.leaf 649671267845958270976) (.leaf 268435456))) (.node (.node (.leaf 5197370142767666167808) (.leaf 1268889195011637248)) (.node (.leaf 81208908480744783872) (.leaf 1)))) (.node (.node (.node (.leaf 18014398509481984) (.leaf 4398046511104)) (.node (.leaf 281474976710656) (.leaf 77446850281472))) (.node (.node (.leaf 2251799813685248) (.leaf 549755813888)) (.node (.leaf 35184372088832) (.leaf 1))))) (.node (.node (.node (.node (.leaf 151263379456) (.leaf 36929536)) (.node (.leaf 2363490304) (.leaf 21288428104776360623341568))) (.node (.node (.leaf 18907922432) (.leaf 4616192)) (.node (.leaf 295436288) (.leaf 1)))) (.node (.node (.node (.leaf 65536) (.leaf 16)) (.node (.leaf 1024) (.leaf 1127))) (.node (.node (.leaf 8192) (.leaf 2254)) (.node (.leaf 128) (.leaf 1))))))) (.node (.node (.node (.node (.node (.node (.leaf 1127) (.leaf 9007199254740992)) (.node (.leaf 576460752303423488) (.leaf 158611149376454656))) (.node (.node (.leaf 4611686018427387904) (.leaf 1125899906842624)) (.node (.leaf 72057594037927936) (.leaf 1)))) (.node (.node (.node (.leaf 10644214052388180311670784) (.leaf 2598685071383833083904)) (.node (.leaf 166315844568565317369856) (.leaf 68719476736))) (.node (.node (.leaf 1330526756548522538958848) (.leaf 324835633922979135488)) (.node (.leaf 20789480571070664671232) (.leaf 1))))) (.node (.node (.node (.node (.leaf 134217728) (.leaf 32768)) (.node (.leaf 2097152) (.leaf 577024))) (.node (.node (.leaf 16777216) (.leaf 4096)) (.node (.leaf 262144) (.leaf 1)))) (.node (.node (.node (.leaf 38723425140736) (.leaf 9453961216)) (.node (.leaf 605053517824) (.leaf 5449837594822748319575441408))) (.node (.node (.leaf 4840428142592) (.leaf 1181745152)) (.node (.leaf 75631689728) (.leaf 1)))))) (.node (.node (.node (.node (.node (.leaf 70368744177664) (.leaf 17179869184)) (.node (.leaf 1099511627776) (.leaf 302526758912))) (.node (.node (.leaf 8796093022208) (.leaf 2147483648)) (.node (.leaf 137438953472) (.leaf 1)))) (.node (.node (.node (.leaf 20302227120186195968) (.leaf 4956598418014208)) (.node (.leaf 317222298752909312) (.leaf 131072))) (.node (.node (.leaf 2537778390023274496) (.leaf 619574802251776)) (.node (.leaf 39652787344113664) (.leaf 1))))) (.node (.node (.node (.node (.leaf 256) (.leaf 1362459398705687079893860352)) (.node (.leaf 4) (.leaf 36028797018963968))) (.node (.node (.leaf 32) (.leaf 170307424838210884986732544)) (.node (.leaf 10899675189645496639150882816) (.leaf 1)))) (.node (.node (.node (.leaf 73859072) (.leaf 18032)) (.node (.leaf 1154048) (.leaf 1))) (.node (.node (.leaf 9232384) (.leaf 83157922284282658684928)) (.node (.leaf 144256) (.leaf 1))))))))
  pDen := (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 3323601794869687910973375)) (.node (.leaf 269211745384444720788843375) (.leaf 68630377364883))) (.node (.node (.leaf 2422905708460002487099590375) (.leaf 369289088318854212330375)) (.node (.leaf 29912416153827191198760375) (.leaf 1)))) (.node (.node (.node (.leaf 273375) (.leaf 1350851717672992089)) (.node (.leaf 3375) (.leaf 18761829412124890125))) (.node (.node (.leaf 30375) (.leaf 150094635296999121)) (.node (.leaf 750) (.leaf 1))))) (.node (.node (.node (.node (.leaf 77209174535493375) (.leaf 11767897353375)) (.node (.leaf 953199685623375) (.leaf 243))) (.node (.node (.leaf 8578797170610375) (.leaf 1307544150375)) (.node (.leaf 105911076180375) (.leaf 1)))) (.node (.node (.node (.leaf 31381059609) (.leaf 4782969)) (.node (.leaf 387420489) (.leaf 66430125))) (.node (.node (.leaf 3486784401) (.leaf 531441)) (.node (.leaf 43046721) (.leaf 1)))))) (.node (.node (.node (.node (.node (.leaf 41032120924317134703375) (.leaf 6253943137374963375)) (.node (.leaf 506569394127372033375) (.leaf 129140163))) (.node (.node (.leaf 4559124547146348300375) (.leaf 694882570819440375)) (.node (.leaf 56285488236374670375) (.leaf 1)))) (.node (.node (.node (.leaf 16677181699666569) (.leaf 2541865828329)) (.node (.leaf 205891132094649) (.leaf 35303692060125))) (.node (.node (.leaf 1853020188851841) (.leaf 282429536481)) (.node (.leaf 22876792454961) (.leaf 1))))) (.node (.node (.node (.node (.leaf 145282683375) (.leaf 22143375)) (.node (.leaf 1793613375) (.leaf 9970805384609063732920125))) (.node (.node (.leaf 16142520375) (.leaf 2460375)) (.node (.leaf 199290375) (.leaf 1)))) (.node (.node (.node (.leaf 59049) (.leaf 9)) (.node (.leaf 729) (.leaf 500))) (.node (.node (.leaf 6561) (.leaf 1125)) (.node (.leaf 81) (.leaf 1))))))) (.node (.node (.node (.node (.node (.node (.leaf 1125) (.leaf 5559060566555523)) (.node (.leaf 450283905890997363) (.leaf 77209174535493375))) (.node (.node (.leaf 4052555153018976267) (.leaf 617673396283947)) (.node (.leaf 50031545098999707) (.leaf 1)))) (.node (.node (.node (.leaf 9970805384609063732920125) (.leaf 1519708182382116100125)) (.node (.leaf 123096362772951404110125) (.leaf 31381059609))) (.node (.node (.leaf 1107867264956562636991125) (.leaf 168856464709124011125)) (.node (.leaf 13677373641439044901125) (.leaf 1))))) (.node (.node (.node (.node (.leaf 129140163) (.leaf 19683)) (.node (.leaf 1594323) (.leaf 273375))) (.node (.node (.leaf 14348907) (.leaf 2187)) (.node (.leaf 177147) (.leaf 1)))) (.node (.node (.node (.leaf 35303692060125) (.leaf 5380840125)) (.node (.leaf 435848050125) (.leaf 2422905708460002487099590375))) (.node (.node (.leaf 3922632451125) (.leaf 597871125)) (.node (.leaf 48427561125) (.leaf 1)))))) (.node (.node (.node (.node (.node (.leaf 68630377364883) (.leaf 10460353203)) (.node (.leaf 847288609443) (.leaf 145282683375))) (.node (.node (.leaf 7625597484987) (.leaf 1162261467)) (.node (.leaf 94143178827) (.leaf 1)))) (.node (.node (.node (.leaf 18761829412124890125) (.leaf 2859599056870125)) (.node (.leaf 231627523606480125) (.leaf 59049))) (.node (.node (.leaf 2084647712458321125) (.leaf 317733228541125)) (.node (.leaf 25736391511831125) (.leaf 1))))) (.node (.node (.node (.node (.leaf 243) (.leaf 807635236153334162366530125)) (.node (.leaf 3) (.leaf 16677181699666569))) (.node (.node (.leaf 27) (.leaf 89737248461481573596281125)) (.node (.leaf 7268717125380007461298771125) (.leaf 1)))) (.node (.node (.node (.leaf 66430125) (.leaf 10125)) (.node (.leaf 820125) (.leaf 1))) (.node (.node (.leaf 7381125) (.leaf 41032120924317134703375)) (.node (.leaf 91125) (.leaf 1))))))))
  v := (.node (.node (.node (.node (.node (.node (.node (.leaf 1727076) (.leaf 1199786)) (.node (.leaf 1439487) (.leaf 1646924))) (.node (.node (.leaf 1114922) (.leaf 1549055)) (.node (.leaf 1858535) (.leaf 1000000)))) (.node (.node (.node (.leaf 1501679) (.leaf 2086410)) (.node (.leaf 2503245) (.leaf 1182395))) (.node (.node (.leaf 1938833) (.leaf 2693783)) (.node (.leaf 1615982) (.leaf 1000000))))) (.node (.node (.node (.node (.leaf 1119799) (.leaf 1555832)) (.node (.leaf 1866665) (.leaf 2208566))) (.node (.node (.leaf 1445784) (.leaf 2008749)) (.node (.leaf 2410069) (.leaf 1000000)))) (.node (.node (.node (.leaf 2013790) (.leaf 2797928)) (.node (.leaf 3356915) (.leaf 1585622))) (.node (.node (.leaf 2600024) (.leaf 3612432)) (.node (.leaf 2167073) (.leaf 1000000)))))) (.node (.node (.node (.node (.node (.leaf 1000000) (.leaf 1343520)) (.node (.leaf 1611936) (.leaf 1907181))) (.node (.node (.leaf 1248489) (.leaf 1734631)) (.node (.leaf 2081187) (.leaf 1000000)))) (.node (.node (.node (.leaf 1738985) (.leaf 2416118)) (.node (.leaf 2898824) (.leaf 1369245))) (.node (.node (.leaf 2245220) (.leaf 3119472)) (.node (.leaf 1871350) (.leaf 1000000))))) (.node (.node (.node (.node (.leaf 1296757) (.leaf 1801694)) (.node (.leaf 2161648) (.leaf 1055899))) (.node (.node (.leaf 1674256) (.leaf 2326185)) (.node (.leaf 2790924) (.leaf 1000000)))) (.node (.node (.node (.leaf 2332022) (.leaf 3240075)) (.node (.leaf 3887397) (.leaf 1000000))) (.node (.node (.leaf 3010896) (.leaf 1422181)) (.node (.leaf 2509528) (.leaf 1000000))))))) (.node (.node (.node (.node (.node (.node (.leaf 1422181) (.leaf 1975956)) (.node (.leaf 2370725) (.leaf 1119799))) (.node (.node (.leaf 1836192) (.leaf 2551176)) (.node (.leaf 3060865) (.leaf 1000000)))) (.node (.node (.node (.leaf 1055899) (.leaf 1418621)) (.node (.leaf 1760145) (.leaf 2013790))) (.node (.node (.leaf 1363281) (.leaf 1831595)) (.node (.leaf 1098761) (.leaf 1000000))))) (.node (.node (.node (.node (.leaf 1907181) (.leaf 2649807)) (.node (.leaf 3179202) (.leaf 1501679))) (.node (.node (.leaf 2462380) (.leaf 3421191)) (.node (.leaf 4104698) (.leaf 1000000)))) (.node (.node (.node (.leaf 1369245) (.leaf 1902407)) (.node (.leaf 2282481) (.leaf 1114922))) (.node (.node (.leaf 1767845) (.leaf 2456215)) (.node (.leaf 1473467) (.leaf 1000000)))))) (.node (.node (.node (.node (.node (.leaf 1646924) (.leaf 2288209)) (.node (.leaf 2745362) (.leaf 1296757))) (.node (.node (.leaf 2126359) (.leaf 2954329)) (.node (.leaf 3544563) (.leaf 1000000)))) (.node (.node (.node (.leaf 1182395) (.leaf 1642801)) (.node (.leaf 1971009) (.leaf 2332022))) (.node (.node (.leaf 1526601) (.leaf 2121036)) (.node (.leaf 1272395) (.leaf 1000000))))) (.node (.node (.node (.node (.leaf 2208566) (.leaf 1266853)) (.node (.leaf 3681600) (.leaf 1738985))) (.node (.node (.leaf 2851501) (.leaf 1635646)) (.node (.leaf 1962425) (.leaf 1000000)))) (.node (.node (.node (.leaf 1585622) (.leaf 2203037)) (.node (.leaf 2643174) (.leaf 1000000))) (.node (.node (.leaf 2047211) (.leaf 1000000)) (.node (.leaf 1706313) (.leaf 1000000))))))))
  uRange := (.node (.node (.node (.node (.node (.node (.node (.leaf (some (55, 55))) (.leaf none)) (.node (.leaf (some (87, 87))) (.leaf none))) (.node (.node (.leaf (some (71, 71))) (.leaf none)) (.node (.leaf (some (102, 102))) (.leaf none)))) (.node (.node (.node (.leaf (some (63, 63))) (.leaf none)) (.node (.leaf (some (94, 94))) (.leaf none))) (.node (.node (.leaf (some (79, 79))) (.leaf none)) (.node (.leaf none) (.leaf none))))) (.node (.node (.node (.node (.leaf (some (59, 59))) (.leaf none)) (.node (.leaf (some (91, 91))) (.leaf none))) (.node (.node (.leaf (some (75, 75))) (.leaf none)) (.node (.leaf (some (106, 106))) (.leaf none)))) (.node (.node (.node (.leaf (some (67, 67))) (.leaf none)) (.node (.leaf (some (98, 98))) (.leaf none))) (.node (.node (.leaf (some (83, 83))) (.leaf none)) (.node (.leaf none) (.leaf none)))))) (.node (.node (.node (.node (.node (.leaf (some (57, 57))) (.leaf none)) (.node (.leaf (some (89, 89))) (.leaf none))) (.node (.node (.leaf (some (73, 73))) (.leaf none)) (.node (.leaf (some (104, 104))) (.leaf none)))) (.node (.node (.node (.leaf (some (65, 65))) (.leaf none)) (.node (.leaf (some (96, 96))) (.leaf none))) (.node (.node (.leaf (some (81, 81))) (.leaf none)) (.node (.leaf none) (.leaf none))))) (.node (.node (.node (.node (.leaf (some (61, 61))) (.leaf none)) (.node (.leaf (some (93, 93))) (.leaf none))) (.node (.node (.leaf (some (77, 77))) (.leaf none)) (.node (.leaf (some (108, 108))) (.leaf none)))) (.node (.node (.node (.leaf (some (69, 69))) (.leaf none)) (.node (.leaf (some (100, 100))) (.leaf none))) (.node (.node (.leaf (some (85, 85))) (.leaf none)) (.node (.leaf none) (.leaf none))))))) (.node (.node (.node (.node (.node (.node (.leaf (some (56, 56))) (.leaf none)) (.node (.leaf (some (88, 88))) (.leaf none))) (.node (.node (.leaf (some (72, 72))) (.leaf none)) (.node (.leaf (some (103, 103))) (.leaf none)))) (.node (.node (.node (.leaf (some (64, 64))) (.leaf none)) (.node (.leaf (some (95, 95))) (.leaf none))) (.node (.node (.leaf (some (80, 80))) (.leaf none)) (.node (.leaf none) (.leaf none))))) (.node (.node (.node (.node (.leaf (some (60, 60))) (.leaf none)) (.node (.leaf (some (92, 92))) (.leaf none))) (.node (.node (.leaf (some (76, 76))) (.leaf none)) (.node (.leaf (some (107, 107))) (.leaf none)))) (.node (.node (.node (.leaf (some (68, 68))) (.leaf none)) (.node (.leaf (some (99, 99))) (.leaf none))) (.node (.node (.leaf (some (84, 84))) (.leaf none)) (.node (.leaf none) (.leaf none)))))) (.node (.node (.node (.node (.node (.leaf (some (58, 58))) (.leaf none)) (.node (.leaf (some (90, 90))) (.leaf none))) (.node (.node (.leaf (some (74, 74))) (.leaf none)) (.node (.leaf (some (105, 105))) (.leaf none)))) (.node (.node (.node (.leaf (some (66, 66))) (.leaf none)) (.node (.leaf (some (97, 97))) (.leaf none))) (.node (.node (.leaf (some (82, 82))) (.leaf none)) (.node (.leaf none) (.leaf none))))) (.node (.node (.node (.node (.leaf (some (62, 62))) (.leaf none)) (.node (.leaf (some (93, 93))) (.leaf none))) (.node (.node (.leaf (some (78, 78))) (.leaf none)) (.node (.leaf (some (109, 109))) (.leaf none)))) (.node (.node (.node (.leaf (some (70, 70))) (.leaf none)) (.node (.leaf (some (101, 101))) (.leaf none))) (.node (.node (.leaf (some (86, 86))) (.leaf none)) (.node (.leaf none) (.leaf none))))))))
  dRange := (.node (.node (.node (.node (.node (.node (.node (.leaf none) (.leaf (some (25, 25)))) (.node (.leaf none) (.leaf (some (58, 58))))) (.node (.node (.leaf none) (.leaf (some (41, 41)))) (.node (.leaf (some (9, 9))) (.leaf none)))) (.node (.node (.node (.leaf none) (.leaf (some (33, 33)))) (.node (.leaf (some (1, 1))) (.leaf (some (66, 66))))) (.node (.node (.leaf none) (.leaf (some (49, 49)))) (.node (.leaf (some (16, 17))) (.leaf none))))) (.node (.node (.node (.node (.leaf none) (.leaf (some (29, 29)))) (.node (.leaf none) (.leaf (some (62, 62))))) (.node (.node (.leaf none) (.leaf (some (45, 45)))) (.node (.leaf (some (13, 13))) (.leaf none)))) (.node (.node (.node (.leaf none) (.leaf (some (37, 37)))) (.node (.leaf (some (5, 5))) (.leaf (some (70, 70))))) (.node (.node (.leaf none) (.leaf (some (53, 53)))) (.node (.leaf (some (21, 21))) (.leaf none)))))) (.node (.node (.node (.node (.node (.leaf none) (.leaf (some (27, 27)))) (.node (.leaf none) (.leaf (some (60, 60))))) (.node (.node (.leaf none) (.leaf (some (43, 43)))) (.node (.leaf (some (11, 11))) (.leaf none)))) (.node (.node (.node (.leaf none) (.leaf (some (35, 35)))) (.node (.leaf (some (3, 3))) (.leaf (some (68, 68))))) (.node (.node (.leaf none) (.leaf (some (51, 51)))) (.node (.leaf (some (19, 19))) (.leaf none))))) (.node (.node (.node (.node (.leaf none) (.leaf (some (31, 31)))) (.node (.leaf none) (.leaf (some (64, 64))))) (.node (.node (.leaf none) (.leaf (some (47, 47)))) (.node (.leaf (some (15, 15))) (.leaf none)))) (.node (.node (.node (.leaf none) (.leaf (some (39, 39)))) (.node (.leaf (some (7, 7))) (.leaf none))) (.node (.node (.leaf none) (.leaf (some (56, 56)))) (.node (.leaf (some (23, 23))) (.leaf none))))))) (.node (.node (.node (.node (.node (.node (.leaf none) (.leaf (some (26, 26)))) (.node (.leaf none) (.leaf (some (59, 59))))) (.node (.node (.leaf none) (.leaf (some (42, 42)))) (.node (.leaf (some (10, 10))) (.leaf none)))) (.node (.node (.node (.leaf none) (.leaf (some (34, 34)))) (.node (.leaf (some (2, 2))) (.leaf (some (67, 67))))) (.node (.node (.leaf none) (.leaf (some (50, 50)))) (.node (.leaf (some (18, 18))) (.leaf none))))) (.node (.node (.node (.node (.leaf none) (.leaf (some (30, 30)))) (.node (.leaf none) (.leaf (some (63, 63))))) (.node (.node (.leaf none) (.leaf (some (46, 46)))) (.node (.leaf (some (14, 14))) (.leaf none)))) (.node (.node (.node (.leaf none) (.leaf (some (38, 38)))) (.node (.leaf (some (6, 6))) (.leaf (some (71, 71))))) (.node (.node (.leaf none) (.leaf (some (54, 55)))) (.node (.leaf (some (22, 22))) (.leaf none)))))) (.node (.node (.node (.node (.node (.leaf none) (.leaf (some (28, 28)))) (.node (.leaf none) (.leaf (some (61, 61))))) (.node (.node (.leaf none) (.leaf (some (44, 44)))) (.node (.leaf (some (12, 12))) (.leaf none)))) (.node (.node (.node (.leaf none) (.leaf (some (36, 36)))) (.node (.leaf (some (4, 4))) (.leaf (some (69, 69))))) (.node (.node (.leaf none) (.leaf (some (52, 52)))) (.node (.leaf (some (20, 20))) (.leaf none))))) (.node (.node (.node (.node (.leaf none) (.leaf (some (32, 32)))) (.node (.leaf (some (0, 0))) (.leaf (some (65, 65))))) (.node (.node (.leaf none) (.leaf (some (48, 48)))) (.node (.leaf (some (16, 16))) (.leaf none)))) (.node (.node (.node (.leaf none) (.leaf (some (40, 40)))) (.node (.leaf (some (8, 8))) (.leaf none))) (.node (.node (.leaf none) (.leaf (some (57, 57)))) (.node (.leaf (some (24, 24))) (.leaf none))))))))


/-- Pure-kernel `rfl` verification of the `14`-cell Plateau IV certificate
(`C = 2219 / 1000`, `C' = 131072 / 59049`, `ρ = 449 / 400`). -/
theorem cert2219_valid : checkStripCert cert2219 = true := rfl

/-- Pure-kernel `rfl` verification of the `20`-cell full `11`-free certificate
(`C = 22499 / 10000`, `C' = 9 / 4`, `ρ = 5651 / 5000`). -/
theorem cert22499_valid : checkStripCert cert22499 = true := rfl

/-- Pure-kernel `rfl` verification of the `110`-cell past-`9/4` certificate
(`C = 2253 / 1000 > 9/4`, `C' = 1127 / 500`, `ρ = 11363 / 10000`, allowing `11`!). -/
theorem cert2253_valid : checkStripCert cert2253 = true := rfl

theorem cert2219_prefactor_le_two : certPrefactor cert2219 ≤ 2 := by
  unfold certPrefactor
  have hv0 : cert2219.v.get cert2219.depth 0 = 1000000 := rfl
  have hvi : cert2219.v.get cert2219.depth cert2219.i1 = 1414123 := rfl
  rw [hv0, hvi]
  change ((1000000 : ℝ) / 1000000) * (((1414123 : ℝ) / 1000000) / ((449 : ℝ) / 400)) ≤ 2
  norm_num

theorem cert22499_prefactor_le_two : certPrefactor cert22499 ≤ 2 := by
  unfold certPrefactor
  have hv0 : cert22499.v.get cert22499.depth 0 = 1000000 := rfl
  have hvi : cert22499.v.get cert22499.depth cert22499.i1 = 1329738 := rfl
  rw [hv0, hvi]
  change ((1000000 : ℝ) / 1000000) * (((1329738 : ℝ) / 1000000) / ((5651 : ℝ) / 5000)) ≤ 2
  norm_num

theorem cert2253_prefactor_le_two : certPrefactor cert2253 ≤ 2 := by
  unfold certPrefactor
  have hv0 : cert2253.v.get cert2253.depth 0 = 1727076 := rfl
  have hvi : cert2253.v.get cert2253.depth cert2253.i1 = 1266853 := rfl
  rw [hv0, hvi]
  change ((1727076 : ℝ) / 1000000) * (((1266853 : ℝ) / 1000000) / ((11363 : ℝ) / 10000)) ≤ 2
  norm_num

/-! ### Small-Exponent Contraction Bounds (Pure `Nat` `decide` with All Exponents `≤ 251`) -/

private theorem rat_pow_le_of_nat (a b M e : ℕ) (hb : 0 < b) (h : a ^ e ≤ M * b ^ e) :
    ((a : ℝ) / (b : ℝ)) ^ e ≤ (M : ℝ) := by
  rw [div_pow, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hb) e)]
  exact_mod_cast h

private theorem rho2219_pow_931_lt :
    ((449 : ℝ) / 400) ^ 931 < (103 / 1000 : ℝ) * (3 : ℝ) ^ 100 := by
  have h100 : ((449 : ℝ) / 400) ^ 100 ≤ (104385 : ℕ) :=
    rat_pow_le_of_nat 449 400 104385 100 (by omega) (by decide)
  have h31 : ((449 : ℝ) / 400) ^ 31 ≤ (36 : ℕ) :=
    rat_pow_le_of_nat 449 400 36 31 (by omega) (by decide)
  have hsplit : ((449 : ℝ) / 400) ^ 931 = (((449 : ℝ) / 400) ^ 100) ^ 9 * ((449 : ℝ) / 400) ^ 31 := by
    rw [← pow_mul, ← pow_add]
  rw [hsplit]
  have h9 := pow_le_pow_left₀ (by positivity) h100 9
  have hprod := mul_le_mul h9 h31 (by positivity) (by positivity)
  have hcmpN : 104385 ^ 9 * 36 * 1000 < 103 * 3 ^ 100 := by decide
  have hcmp : ((104385 : ℕ) : ℝ) ^ 9 * (36 : ℕ) < (103 / 1000 : ℝ) * (3 : ℝ) ^ 100 := by
    have hR : ((104385 : ℕ) : ℝ) ^ 9 * (36 : ℕ) * 1000 < 103 * (3 : ℝ) ^ 100 := by exact_mod_cast hcmpN
    linarith
  linarith

private theorem cert2219_contraction_nat : 449 ^ 931 < 3 ^ 100 * 400 ^ 931 := by
  have hR : ((449 : ℝ) / 400) ^ 931 < (3 : ℝ) ^ 100 := by
    have h1 := rho2219_pow_931_lt
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ 100 := by positivity
    have hlt : (103 / 1000 : ℝ) * (3 : ℝ) ^ 100 < 1 * (3 : ℝ) ^ 100 :=
      mul_lt_mul_of_pos_right (by norm_num) h3pos
    rw [one_mul] at hlt
    exact lt_trans h1 hlt
  rw [div_pow, div_lt_iff₀ (by positivity)] at hR
  exact_mod_cast hR

private theorem cert2219_step_58500 :
    ((((58502 : ℝ) / 58501) * ((449 : ℝ) / 400))) ^ 931 ≤ (3 : ℝ) ^ 100 := by
  have hrew : ((58502 : ℝ) / 58501) * ((449 : ℝ) / 400) = ((58502 * 449 : ℕ) : ℝ) / ((58501 * 400 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hrew]
  have h100 : (((58502 * 449 : ℕ) : ℝ) / ((58501 * 400 : ℕ) : ℝ)) ^ 100 ≤ (104563 : ℕ) :=
    rat_pow_le_of_nat (58502 * 449) (58501 * 400) 104563 100 (by omega) (by decide)
  have h31 : (((58502 * 449 : ℕ) : ℝ) / ((58501 * 400 : ℕ) : ℝ)) ^ 31 ≤ (36 : ℕ) :=
    rat_pow_le_of_nat (58502 * 449) (58501 * 400) 36 31 (by omega) (by decide)
  have hsplit : (((58502 * 449 : ℕ) : ℝ) / ((58501 * 400 : ℕ) : ℝ)) ^ 931 =
      ((((58502 * 449 : ℕ) : ℝ) / ((58501 * 400 : ℕ) : ℝ)) ^ 100) ^ 9 *
      (((58502 * 449 : ℕ) : ℝ) / ((58501 * 400 : ℕ) : ℝ)) ^ 31 := by
    rw [← pow_mul, ← pow_add]
  rw [hsplit]
  have h9 := pow_le_pow_left₀ (by positivity) h100 9
  have hprod := mul_le_mul h9 h31 (by positivity) (by positivity)
  have hcmpN : 104563 ^ 9 * 36 ≤ 3 ^ 100 := by decide
  have hcmp : ((104563 : ℕ) : ℝ) ^ 9 * (36 : ℕ) ≤ (3 : ℝ) ^ 100 := by exact_mod_cast hcmpN
  linarith

private theorem cert22499_contraction_nat : 5651 ^ 849 < 3 ^ 100 * 5000 ^ 849 := by
  have h100 : ((5651 : ℝ) / 5000) ^ 100 ≤ (206791 : ℕ) :=
    rat_pow_le_of_nat 5651 5000 206791 100 (by omega) (by decide)
  have h49 : ((5651 : ℝ) / 5000) ^ 49 ≤ (403 : ℕ) :=
    rat_pow_le_of_nat 5651 5000 403 49 (by omega) (by decide)
  have hsplit : ((5651 : ℝ) / 5000) ^ 849 = (((5651 : ℝ) / 5000) ^ 100) ^ 8 * ((5651 : ℝ) / 5000) ^ 49 := by
    rw [← pow_mul, ← pow_add]
  have hprod : ((5651 : ℝ) / 5000) ^ 849 ≤ ((206791 : ℕ) : ℝ) ^ 8 * (403 : ℕ) := by
    rw [hsplit]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h100 8) h49 (by positivity) (by positivity)
  have hcmpN : 206791 ^ 8 * 403 < 3 ^ 100 := by decide
  have hcmp : ((206791 : ℕ) : ℝ) ^ 8 * (403 : ℕ) < (3 : ℝ) ^ 100 := by exact_mod_cast hcmpN
  have hR : ((5651 : ℝ) / 5000) ^ 849 < (3 : ℝ) ^ 100 := lt_of_le_of_lt hprod hcmp
  rw [div_pow, div_lt_iff₀ (by positivity)] at hR
  exact_mod_cast hR

private theorem cert2253_contraction_nat : 11363 ^ 849 < 3 ^ 100 * 10000 ^ 849 := by
  have h100 : ((11363 : ℝ) / 10000) ^ 100 ≤ (354243 : ℕ) :=
    rat_pow_le_of_nat 11363 10000 354243 100 (by omega) (by decide)
  have h49 : ((11363 : ℝ) / 10000) ^ 49 ≤ (524 : ℕ) :=
    rat_pow_le_of_nat 11363 10000 524 49 (by omega) (by decide)
  have hsplit : ((11363 : ℝ) / 10000) ^ 849 = (((11363 : ℝ) / 10000) ^ 100) ^ 8 * ((11363 : ℝ) / 10000) ^ 49 := by
    rw [← pow_mul, ← pow_add]
  have hprod : ((11363 : ℝ) / 10000) ^ 849 ≤ ((354243 : ℕ) : ℝ) ^ 8 * (524 : ℕ) := by
    rw [hsplit]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h100 8) h49 (by positivity) (by positivity)
  have hcmpN : 354243 ^ 8 * 524 < 3 ^ 100 := by decide
  have hcmp : ((354243 : ℕ) : ℝ) ^ 8 * (524 : ℕ) < (3 : ℝ) ^ 100 := by exact_mod_cast hcmpN
  have hR : ((11363 : ℝ) / 10000) ^ 849 < (3 : ℝ) ^ 100 := lt_of_le_of_lt hprod hcmp
  rw [div_pow, div_lt_iff₀ (by positivity)] at hR
  exact_mod_cast hR

/-! ### Generic Bridge from 2-Term Linear Form `|S log 2 - k log 3|` to Cycle Period Lower Bound -/

/-- Converts any 2-term linear form bound `c * k ^ (-κNum / κDen) ≤ |S log 2 - k log 3|` into
an exact cycle-minimum / period inequality `3 * c * syrCycleMin n₀ k ≤ k ^ ((κNum + κDen) / κDen)`
and polynomial period lower bound `(3 * c) ^ (κDen / (κNum + κDen)) * (syrCycleMin n₀ k) ^ ... ≤ k`. -/
theorem syracuse_cycle_period_lower_of_linear_form {κNum κDen : ℕ} {c : ℝ}
    (hc : 0 < c) (hκD : 0 < κDen)
    (hlin : ∀ k S : ℕ, 1 ≤ k → 1 ≤ S →
      c * (k : ℝ) ^ (-((κNum : ℝ) / (κDen : ℝ))) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|)
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    3 * c * (syrCycleMin n₀ k : ℝ) ≤ (k : ℝ) ^ (((κNum + κDen : ℕ) : ℝ) / (κDen : ℝ)) ∧
    (3 * c) ^ ((κDen : ℝ) / ((κNum + κDen : ℕ) : ℝ)) *
      (syrCycleMin n₀ k : ℝ) ^ ((κDen : ℝ) / ((κNum + κDen : ℕ) : ℝ)) ≤ (k : ℝ) := by
  set S := syracuseExpSum k n₀
  have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  have h3lt2 : 3 ^ k < 2 ^ S := syracuse_cycle_pow_lt hk hcyc
  have hS1 : 1 ≤ S := by
    by_contra h0
    have hS0 : S = 0 := by omega
    rw [hS0, pow_zero] at h3lt2
    have h3ge : 3 ≤ 3 ^ k := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
    omega
  have hlog_pos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have h32R : ((3 : ℝ) ^ k) < (2 : ℝ) ^ S := by exact_mod_cast h3lt2
    have hlog := Real.log_lt_log (by positivity) h32R
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  have hlb := hlin k S hk hS1
  rw [abs_of_pos hlog_pos] at hlb
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) := by
    rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, _, hj⟩
    have hgt1 := syracuseIter_gt_one_of_cycle hn hodd hk hcyc j
    rw [hj] at hgt1
    exact_mod_cast (show 0 < syrCycleMin n₀ k by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcomb : c * (k : ℝ) ^ (-((κNum : ℝ) / (κDen : ℝ))) < (k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) :=
    lt_of_le_of_lt hlb hgap
  have hmul : 3 * c * (syrCycleMin n₀ k : ℝ) * (k : ℝ) ^ (-((κNum : ℝ) / (κDen : ℝ))) ≤ (k : ℝ) := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * (syrCycleMin n₀ k : ℝ))).mp hcomb
    linarith
  have hfirst : 3 * c * (syrCycleMin n₀ k : ℝ) ≤ (k : ℝ) ^ (((κNum + κDen : ℕ) : ℝ) / (κDen : ℝ)) := by
    have hinv : (k : ℝ) * (k : ℝ) ^ ((κNum : ℝ) / (κDen : ℝ)) =
        (k : ℝ) ^ (((κNum + κDen : ℕ) : ℝ) / (κDen : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (k : ℝ)]
      rw [← Real.rpow_add hk_pos]
      congr 1
      have hκD_ne : (κDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hκD_ne]
      ring
    have hpos_pow : 0 < (k : ℝ) ^ ((κNum : ℝ) / (κDen : ℝ)) := Real.rpow_pos_of_pos hk_pos _
    have hstep := mul_le_mul_of_nonneg_right hmul hpos_pow.le
    have hcancel : (k : ℝ) ^ (-((κNum : ℝ) / (κDen : ℝ))) * (k : ℝ) ^ ((κNum : ℝ) / (κDen : ℝ)) = 1 := by
      rw [← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero]
    rw [mul_assoc, hcancel, mul_one, hinv] at hstep
    exact hstep
  refine ⟨hfirst, ?_⟩
  have htot_pos : (0 : ℝ) < ((κNum + κDen : ℕ) : ℝ) := by positivity
  have hexp_pos : (0 : ℝ) < (κDen : ℝ) / ((κNum + κDen : ℕ) : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (by positivity) hfirst hexp_pos.le
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hk_pos.le] at hrpow
  have hcancel_exp : (((κNum + κDen : ℕ) : ℝ) / (κDen : ℝ)) * ((κDen : ℝ) / ((κNum + κDen : ℕ) : ℝ)) = 1 := by
    have h1 : (κDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((κNum + κDen : ℕ) : ℝ) ≠ 0 := ne_of_gt htot_pos
    field_simp [h1, h2]
  rw [hcancel_exp, Real.rpow_one] at hrpow
  exact hrpow

/-! ### Track A Parameterized: Explicit Computable Plateau IV Bounds (`C = 2219/1000`, `κ = 831/100`) -/

private theorem cert2219_base_58500 :
    (((58500 + 1 : ℕ) : ℝ) * certPrefactor cert2219 * ((449 : ℝ) / 400) ^ 58500) <
      (3 * (10 : ℝ) ^ (-526 : ℤ)) ^ ((100 : ℝ) / 931) *
        ((3 : ℝ) ^ (58500 - 1)) ^ ((100 : ℝ) / 931) := by
  have hpref : certPrefactor cert2219 ≤ 2 := cert2219_prefactor_le_two
  have hlhs_le : (((58500 + 1 : ℕ) : ℝ) * certPrefactor cert2219 * ((449 : ℝ) / 400) ^ 58500) ≤
      (117002 : ℝ) * ((449 : ℝ) / 400) ^ 58500 := by
    have h1 : ((58500 + 1 : ℕ) : ℝ) * certPrefactor cert2219 ≤ (117002 : ℝ) := by
      push_cast; linarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hrhs_eq : (3 * (10 : ℝ) ^ (-526 : ℤ)) ^ ((100 : ℝ) / 931) *
      ((3 : ℝ) ^ (58500 - 1)) ^ ((100 : ℝ) / 931) =
      ((10 : ℝ) ^ (-526 : ℤ) * (3 : ℝ) ^ 58500) ^ ((100 : ℝ) / 931) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    have h3eq : ∀ m : ℕ, 1 ≤ m → (3 : ℝ) * (3 : ℝ) ^ (m - 1) = (3 : ℝ) ^ m := fun m hm => by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    rw [mul_assoc, mul_left_comm (3 : ℝ), h3eq 58500 (by omega)]
  rw [hrhs_eq]
  have hpow_goal : ((117002 : ℝ) * ((449 : ℝ) / 400) ^ 58500) ^ 931 <
      ((10 : ℝ) ^ (-526 : ℤ)) ^ 100 * ((3 : ℝ) ^ 100) ^ 58500 := by
    have h117 : (117002 : ℝ) ^ 931 < (10 : ℝ) ^ 4725 := by
      have haN : 117002 ^ 40 < 10 ^ 203 := by decide
      have hbN : 117002 ^ 11 < 10 ^ 56 := by decide
      have ha : (117002 : ℝ) ^ 40 < (10 : ℝ) ^ 203 := by exact_mod_cast haN
      have hb : (117002 : ℝ) ^ 11 < (10 : ℝ) ^ 56 := by exact_mod_cast hbN
      calc
        (117002 : ℝ) ^ 931 = ((117002 : ℝ) ^ 40) ^ 23 * (117002 : ℝ) ^ 11 := by
          rw [← pow_mul, ← pow_add]
        _ < ((10 : ℝ) ^ 203) ^ 23 * (10 : ℝ) ^ 56 :=
          mul_lt_mul'' (pow_lt_pow_left₀ ha (by positivity) (by norm_num : 23 ≠ 0)) hb
            (by positivity) (by positivity)
        _ = (10 : ℝ) ^ 4725 := by rw [← pow_mul, ← pow_add]
    have hratio : ((449 : ℝ) / 400) ^ 931 / (3 : ℝ) ^ 100 < (103 / 1000 : ℝ) :=
      (div_lt_iff₀ (by positivity)).mpr rho2219_pow_931_lt
    have h103 : (103 / 1000 : ℝ) ^ 100 < 2 / (10 : ℝ) ^ 99 := by
      have hN : 103 ^ 100 < 2 * 10 ^ 201 := by decide
      have hR : (103 : ℝ) ^ 100 < 2 * (10 : ℝ) ^ 201 := by exact_mod_cast hN
      rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      have h10 : (1000 : ℝ) ^ 100 = (10 : ℝ) ^ 201 * (10 : ℝ) ^ 99 := by
        rw [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, ← pow_mul, ← pow_add]
      rw [h10]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 10) 99]
    have h2_585 : (2 : ℝ) ^ 585 < (10 : ℝ) ^ 186 := by
      have h2N : 2 ^ 100 < 10 ^ 31 := by decide
      have h2_100 : (2 : ℝ) ^ 100 < (10 : ℝ) ^ 31 := by exact_mod_cast h2N
      calc
        (2 : ℝ) ^ 585 ≤ (2 : ℝ) ^ 600 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = ((2 : ℝ) ^ 100) ^ 6 := by rw [← pow_mul]
        _ < ((10 : ℝ) ^ 31) ^ 6 := pow_lt_pow_left₀ h2_100 (by positivity) (by norm_num : 6 ≠ 0)
        _ = (10 : ℝ) ^ 186 := by rw [← pow_mul]
    have hratio_58500 : (((449 : ℝ) / 400) ^ 931 / (3 : ℝ) ^ 100) ^ 58500 <
        (10 : ℝ) ^ 186 / (10 : ℝ) ^ 57915 := by
      have hlt2 : (((449 : ℝ) / 400) ^ 931 / (3 : ℝ) ^ 100) ^ 100 < 2 / (10 : ℝ) ^ 99 :=
        lt_trans (pow_lt_pow_left₀ hratio (by positivity) (by norm_num : 100 ≠ 0)) h103
      calc
        (((449 : ℝ) / 400) ^ 931 / (3 : ℝ) ^ 100) ^ 58500
            = ((((449 : ℝ) / 400) ^ 931 / (3 : ℝ) ^ 100) ^ 100) ^ 585 := by rw [← pow_mul]
        _ < (2 / (10 : ℝ) ^ 99) ^ 585 :=
          pow_lt_pow_left₀ hlt2 (by positivity) (by norm_num : 585 ≠ 0)
        _ = (2 : ℝ) ^ 585 / (10 : ℝ) ^ 57915 := by rw [div_pow, ← pow_mul]
        _ < (10 : ℝ) ^ 186 / (10 : ℝ) ^ 57915 := div_lt_div_of_pos_right h2_585 (by positivity)
    have hprod_lt : (117002 : ℝ) ^ 931 * (((449 : ℝ) / 400) ^ 931 / (3 : ℝ) ^ 100) ^ 58500 <
        ((10 : ℝ) ^ (-526 : ℤ)) ^ 100 := by
      have h1 := mul_lt_mul'' h117 hratio_58500 (by positivity) (by positivity)
      have hcmp : (10 : ℝ) ^ 4725 * ((10 : ℝ) ^ 186 / (10 : ℝ) ^ 57915) < ((10 : ℝ) ^ (-526 : ℤ)) ^ 100 := by
        have hneg : ((10 : ℝ) ^ (-526 : ℤ)) ^ 100 = 1 / (10 : ℝ) ^ 52600 := by
          rw [show (-526 : ℤ) = -((526 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow,
            ← pow_mul, inv_eq_one_div]
        rw [hneg, mul_div_assoc', ← pow_add, div_lt_div_iff₀ (by positivity) (by positivity), one_mul,
          ← pow_add]
        exact pow_lt_pow_right₀ (by norm_num) (by omega)
      exact lt_trans h1 hcmp
    have hmul_3 := mul_lt_mul_of_pos_right hprod_lt (by positivity : (0 : ℝ) < ((3 : ℝ) ^ 100) ^ 58500)
    have hlhs_rew : (117002 : ℝ) ^ 931 * (((449 : ℝ) / 400) ^ 931 / (3 : ℝ) ^ 100) ^ 58500 *
        ((3 : ℝ) ^ 100) ^ 58500 = ((117002 : ℝ) * ((449 : ℝ) / 400) ^ 58500) ^ 931 := by
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ (by positivity), mul_pow, ← pow_mul, ← pow_mul,
        mul_comm 58500 931]
    rwa [hlhs_rew] at hmul_3
  have hbase_lt : (117002 : ℝ) * ((449 : ℝ) / 400) ^ 58500 <
      ((10 : ℝ) ^ (-526 : ℤ) * (3 : ℝ) ^ 58500) ^ ((100 : ℝ) / 931) := by
    have hrhs_pow : (((10 : ℝ) ^ (-526 : ℤ) * (3 : ℝ) ^ 58500) ^ ((100 : ℝ) / 931)) ^ 931 =
        ((10 : ℝ) ^ (-526 : ℤ)) ^ 100 * ((3 : ℝ) ^ 100) ^ 58500 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((100 : ℝ) / 931) * (931 : ℕ) = (100 : ℕ) by norm_num, Real.rpow_natCast, mul_pow,
        ← pow_mul, ← pow_mul, mul_comm 58500 100]
    by_contra hge
    push Not at hge
    have hp := pow_le_pow_left₀ (by positivity) hge 931
    rw [hrhs_pow] at hp
    exact not_lt_of_ge hp hpow_goal
  exact lt_of_le_of_lt hlhs_le hbase_lt

/-- **Track A Explicit Computable Bounds for Plateau IV (`C = 2219 / 1000`, `14` cells)**:
under `h831 : 10^{-526} · k^{-831/100} ≤ |S log 2 - k log 3|`, EVERY primitive nontrivial odd
Syracuse cycle with `1000 * n_max ≤ 2219 * n_min` obeys the explicit computable ceilings
`k ≤ 10 ^ 2960`, `syrCycleMin n₀ k ≤ 3 ^ 59000`, and `n₀ ≤ 3 ^ 59001`. -/
theorem syracuse_cycle_amplitude_le_2219_explicit_bounds_of_rhin831
    (h831 : ∀ k S : ℕ, 1 ≤ k → 1 ≤ S →
      (10 : ℝ) ^ (-526 : ℤ) * (k : ℝ) ^ (-(831 / 100 : ℝ)) ≤
        |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|)
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hamp : 1000 * syrCycleMax n₀ k ≤ 2219 * syrCycleMin n₀ k) :
    k ≤ 10 ^ 2960 ∧ syrCycleMin n₀ k ≤ 3 ^ 59000 ∧ n₀ ≤ 3 ^ 59001 := by
  have hampR : (syrCycleMax n₀ k : ℝ) ≤ (2219 / 1000 : ℝ) * (syrCycleMin n₀ k : ℝ) := by
    have hR : (1000 : ℝ) * (syrCycleMax n₀ k : ℝ) ≤ 2219 * (syrCycleMin n₀ k : ℝ) := by
      exact_mod_cast hamp
    linarith
  have hCC' : (2219 / 1000 : ℝ) * (1 + 1 / 100000 : ℝ) <
      (cert2219.cNum : ℝ) / (cert2219.cDen : ℝ) := by
    change (2219 / 1000 : ℝ) * (1 + 1 / 100000 : ℝ) < (131072 : ℝ) / 59049
    norm_num
  have hlin_form := syracuse_cycle_period_lower_of_linear_form
    (κNum := 831) (κDen := 100) (c := (10 : ℝ) ^ (-526 : ℤ))
    (by positivity) (by omega)
    (fun k S hk1 hS1 => by simpa [show ((831 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) = (831 / 100 : ℝ) by norm_num] using h831 k S hk1 hS1)
    hn hodd hk hcyc
  have hper_R : (3 * (10 : ℝ) ^ (-526 : ℤ)) ^ ((100 : ℝ) / 931) *
      (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 931) ≤ (k : ℝ) := by
    simpa [show ((831 + 100 : ℕ) : ℝ) = (931 : ℝ) by norm_num] using hlin_form.2
  have hbase_cert : (((58500 + 1 : ℕ) : ℝ) * certPrefactor cert2219 *
      ((cert2219.rhoNum : ℝ) / (cert2219.rhoDen : ℝ)) ^ 58500) <
      (3 * (10 : ℝ) ^ (-526 : ℤ)) ^ ((100 : ℝ) / 931) *
      ((3 : ℝ) ^ (58500 - 1)) ^ ((100 : ℝ) / 931) := by
    change (((58500 + 1 : ℕ) : ℝ) * certPrefactor cert2219 * ((449 : ℝ) / 400) ^ 58500) < _
    exact cert2219_base_58500
  have hstep_cert : ((((58500 + 2 : ℕ) : ℝ) / ((58500 + 1 : ℕ) : ℝ)) *
      ((cert2219.rhoNum : ℝ) / (cert2219.rhoDen : ℝ))) ^ 931 ≤ (3 : ℝ) ^ 100 := by
    change ((((58502 : ℝ) / 58501) * ((449 : ℝ) / 400))) ^ 931 ≤ (3 : ℝ) ^ 100
    exact cert2219_step_58500
  obtain ⟨r, _, hr_lt, _, _, hk_le_r⟩ :=
    syracuse_cycle_explicit_r_lt_of_cert cert2219 cert2219_valid (R := 58500) (p := 100) (q := 931)
      hn hodd hk hcyc hprim (by norm_num) hampR hCC' (by positivity) (by omega) (by omega)
      (by omega) hper_R hbase_cert hstep_cert
  have hk_lt_2943 : (k : ℝ) < (10 : ℝ) ^ 2943 := by
    have hpref : certPrefactor cert2219 ≤ 2 := cert2219_prefactor_le_two
    have hpref_pos : 0 < certPrefactor cert2219 := (cert_pos_fields cert2219 cert2219_valid).2.2
    have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (58501 : ℝ) := by exact_mod_cast (show r + 1 ≤ 58501 by omega)
    have hρ_le : ((cert2219.rhoNum : ℝ) / (cert2219.rhoDen : ℝ)) ^ r ≤ ((449 : ℝ) / 400) ^ 58500 := by
      have hrn : cert2219.rhoNum = 449 := rfl
      have hrd : cert2219.rhoDen = 400 := rfl
      rw [hrn, hrd]
      exact pow_le_pow_right₀ (by norm_num) (le_of_lt hr_lt)
    have h100 : ((449 : ℝ) / 400) ^ 100 ≤ (104385 : ℕ) :=
      rat_pow_le_of_nat 449 400 104385 100 (by omega) (by decide)
    have h50N : 104385 ^ 50 < 10 ^ 251 := by decide
    have h50 : ((104385 : ℕ) : ℝ) ^ 50 < (10 : ℝ) ^ 251 := by exact_mod_cast h50N
    have h100_b : ((104385 : ℕ) : ℝ) ^ 100 < (10 : ℝ) ^ 502 := by
      calc
        ((104385 : ℕ) : ℝ) ^ 100 = (((104385 : ℕ) : ℝ) ^ 50) ^ 2 := by rw [← pow_mul]
        _ < ((10 : ℝ) ^ 251) ^ 2 := pow_lt_pow_left₀ h50 (by positivity) (by norm_num : 2 ≠ 0)
        _ = (10 : ℝ) ^ 502 := by rw [← pow_mul]
    have h45N : 104385 ^ 45 < 10 ^ 226 := by decide
    have h40N : 104385 ^ 40 < 10 ^ 201 := by decide
    have h85 : ((104385 : ℕ) : ℝ) ^ 85 < (10 : ℝ) ^ 427 := by
      have h45 : ((104385 : ℕ) : ℝ) ^ 45 < (10 : ℝ) ^ 226 := by exact_mod_cast h45N
      have h40 : ((104385 : ℕ) : ℝ) ^ 40 < (10 : ℝ) ^ 201 := by exact_mod_cast h40N
      calc
        ((104385 : ℕ) : ℝ) ^ 85 = ((104385 : ℕ) : ℝ) ^ 45 * ((104385 : ℕ) : ℝ) ^ 40 := by
          rw [← pow_add]
        _ < (10 : ℝ) ^ 226 * (10 : ℝ) ^ 201 := mul_lt_mul'' h45 h40 (by positivity) (by positivity)
        _ = (10 : ℝ) ^ 427 := by rw [← pow_add]
    have h58500 : ((449 : ℝ) / 400) ^ 58500 < (10 : ℝ) ^ 2937 := by
      have hA : (((449 : ℝ) / 400) ^ 100) ^ 100 < (10 : ℝ) ^ 502 :=
        lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) h100 100) h100_b
      have hB : (((449 : ℝ) / 400) ^ 100) ^ 85 < (10 : ℝ) ^ 427 :=
        lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) h100 85) h85
      calc
        ((449 : ℝ) / 400) ^ 58500
            = (((449 : ℝ) / 400) ^ 100) ^ 585 := by rw [← pow_mul]
        _ = ((((449 : ℝ) / 400) ^ 100) ^ 100) ^ 5 * (((449 : ℝ) / 400) ^ 100) ^ 85 := by
          conv_rhs => rw [← pow_mul, ← pow_add]
        _ < ((10 : ℝ) ^ 502) ^ 5 * (10 : ℝ) ^ 427 :=
          mul_lt_mul'' (pow_lt_pow_left₀ hA (by positivity) (by norm_num : 5 ≠ 0)) hB
            (by positivity) (by positivity)
        _ = (10 : ℝ) ^ 2937 := by rw [← pow_mul, ← pow_add]
    have hfac : ((r + 1 : ℕ) : ℝ) * certPrefactor cert2219 ≤ (10 : ℝ) ^ 6 := by
      have : ((r + 1 : ℕ) : ℝ) * certPrefactor cert2219 ≤ 58501 * 2 :=
        mul_le_mul hr1 hpref hpref_pos.le (by positivity)
      linarith [show (58501 : ℝ) * 2 ≤ (10 : ℝ) ^ 6 by norm_num]
    have hprod : ((r + 1 : ℕ) : ℝ) * certPrefactor cert2219 *
        ((cert2219.rhoNum : ℝ) / (cert2219.rhoDen : ℝ)) ^ r < (10 : ℝ) ^ 6 * (10 : ℝ) ^ 2937 :=
      mul_lt_mul_of_pos_of_nonneg hfac (lt_of_le_of_lt hρ_le h58500)
        (mul_pos (by positivity) hpref_pos) (by positivity)
    rw [← pow_add] at hprod
    exact lt_of_le_of_lt hk_le_r hprod
  have hk_le_2960 : k ≤ 10 ^ 2960 := by
    have hk_lt_R : (k : ℝ) < (10 : ℝ) ^ 2960 :=
      lt_of_lt_of_le hk_lt_2943 (pow_le_pow_right₀ (by norm_num) (by omega))
    have hk_lt_N : k < 10 ^ 2960 := by exact_mod_cast hk_lt_R
    omega
  have hnmin_le_59000 : syrCycleMin n₀ k ≤ 3 ^ 59000 := by
    have h1 := hlin_form.1
    rw [show ((831 + 100 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) = (931 / 100 : ℝ) by norm_num] at h1
    have h1_pow : (3 * (10 : ℝ) ^ (-526 : ℤ) * (syrCycleMin n₀ k : ℝ)) ^ 100 ≤ (k : ℝ) ^ 931 := by
      have hrp := pow_le_pow_left₀ (by positivity) h1 100
      have hrhs : ((k : ℝ) ^ (931 / 100 : ℝ)) ^ 100 = (k : ℝ) ^ 931 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          show (931 / 100 : ℝ) * (100 : ℕ) = (931 : ℕ) by norm_num, Real.rpow_natCast]
      rwa [hrhs] at hrp
    have hk_931 : (k : ℝ) ^ 931 < (10 : ℝ) ^ (2943 * 931) := by
      have hp := pow_lt_pow_left₀ hk_lt_2943 (Nat.cast_nonneg _) (by norm_num : 931 ≠ 0)
      rwa [← pow_mul] at hp
    have h3n_100 : ((3 : ℝ) * (syrCycleMin n₀ k : ℝ)) ^ 100 < (10 : ℝ) ^ 2792533 := by
      have h10_neg : ((10 : ℝ) ^ (-526 : ℤ)) ^ 100 = 1 / (10 : ℝ) ^ 52600 := by
        rw [show (-526 : ℤ) = -((526 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow,
          ← pow_mul, inv_eq_one_div]
      have hsplit : (3 * (10 : ℝ) ^ (-526 : ℤ) * (syrCycleMin n₀ k : ℝ)) ^ 100 =
          ((3 : ℝ) * (syrCycleMin n₀ k : ℝ)) ^ 100 / (10 : ℝ) ^ 52600 := by
        rw [show 3 * (10 : ℝ) ^ (-526 : ℤ) * (syrCycleMin n₀ k : ℝ) =
          (3 * (syrCycleMin n₀ k : ℝ)) * (10 : ℝ) ^ (-526 : ℤ) by ring, mul_pow, h10_neg,
          mul_one_div]
      rw [hsplit] at h1_pow
      have hlt : ((3 : ℝ) * (syrCycleMin n₀ k : ℝ)) ^ 100 / (10 : ℝ) ^ 52600 < (10 : ℝ) ^ (2943 * 931) :=
        lt_of_le_of_lt h1_pow hk_931
      have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 52600)).mp hlt
      rw [← pow_add] at hmul
      exact hmul
    have h10_lt_3 : (10 : ℝ) ^ 2792533 < ((3 : ℝ) ^ 59000) ^ 100 := by
      have hbaseN : 10 ^ 95 < 3 ^ 200 := by decide
      have hbase : (10 : ℝ) ^ 95 < (3 : ℝ) ^ 200 := by exact_mod_cast hbaseN
      have hle1 : (10 : ℝ) ^ 2792533 ≤ (10 : ℝ) ^ (95 * 29400) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow := pow_lt_pow_left₀ hbase (by positivity) (by norm_num : 29400 ≠ 0)
      rw [← pow_mul, ← pow_mul] at hpow
      have hle2 : (3 : ℝ) ^ (200 * 29400) ≤ ((3 : ℝ) ^ 59000) ^ 100 := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hpow hle2)
    have hlt_100 : (syrCycleMin n₀ k : ℝ) ^ 100 < ((3 : ℝ) ^ 59000) ^ 100 := by
      have hle_3 : (syrCycleMin n₀ k : ℝ) ^ 100 ≤ ((3 : ℝ) * (syrCycleMin n₀ k : ℝ)) ^ 100 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) (syrCycleMin n₀ k)]) 100
      exact lt_of_le_of_lt hle_3 (lt_trans h3n_100 h10_lt_3)
    have hlt_R : (syrCycleMin n₀ k : ℝ) < (3 : ℝ) ^ 59000 := by
      by_contra hge
      push Not at hge
      have hp := pow_le_pow_left₀ (by positivity) hge 100
      exact not_lt_of_ge hp hlt_100
    have hlt_N : syrCycleMin n₀ k < 3 ^ 59000 := by exact_mod_cast hlt_R
    omega
  have hn0_le_59001 : n₀ ≤ 3 ^ 59001 := by
    have hn0_max : n₀ ≤ syrCycleMax n₀ k := by
      simpa using le_syrCycleMax (n₀ := n₀) (k := k) (j := 0) hk
    have h3 : n₀ ≤ 3 * syrCycleMin n₀ k := by omega
    rw [pow_succ']
    omega
  exact ⟨hk_le_2960, hnmin_le_59000, hn0_le_59001⟩

/-- Parameterized Track A Plateau IV finiteness on cycle elements `n₀` (`1000 * n_max ≤ 2219 * n_min`). -/
theorem syracuse_cycles_amplitude_le_2219_finite_of_poly
    (h831 : ∃ c > 0, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 931) ≤ (k : ℝ)) :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧ ∃ k : ℕ, 0 < k ∧ syracuseIter k n₀ = n₀ ∧
      1000 * syrCycleMax n₀ k ≤ 2219 * syrCycleMin n₀ k} := by
  have hfin := syracuse_cycles_strip_finite_of_cert cert2219 cert2219_valid (C := 2219 / 1000)
    (p := 100) (q := 931) (by norm_num) (by norm_num)
    (by change (2219 / 1000 : ℝ) * (1 + 1 / 100000 : ℝ) < (131072 : ℝ) / 59049; norm_num)
    (by change 400 ≤ 449; omega) (by omega) (by omega)
    (by have hrn : cert2219.rhoNum = 449 := rfl; have hrd : cert2219.rhoDen = 400 := rfl; rw [hrn, hrd]; exact cert2219_contraction_nat)
    (by simpa [show ((100 : ℕ) : ℝ) / ((931 : ℕ) : ℝ) = (100 : ℝ) / 931 by norm_num] using h831)
  refine hfin.subset ?_
  rintro n₀ ⟨hn, hodd, k, hk, hcyc, hamp⟩
  refine ⟨hn, hodd, k, hk, hcyc, ?_⟩
  have hR : (1000 : ℝ) * (syrCycleMax n₀ k : ℝ) ≤ 2219 * (syrCycleMin n₀ k : ℝ) := by
    exact_mod_cast hamp
  linarith

/-- Parameterized Track A Plateau IV finiteness on primitive pairs `(n₀, k)`. -/
theorem syracuse_primitive_cycles_amplitude_le_2219_finite_of_poly
    (h831 : ∃ c > 0, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 931) ≤ (k : ℝ)) :
    Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
      (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
      1000 * syrCycleMax p.1 p.2 ≤ 2219 * syrCycleMin p.1 p.2} := by
  have hfin := syracuse_primitive_cycles_strip_finite_of_cert cert2219 cert2219_valid
    (C := 2219 / 1000) (p := 100) (q := 931) (by norm_num) (by norm_num)
    (by change (2219 / 1000 : ℝ) * (1 + 1 / 100000 : ℝ) < (131072 : ℝ) / 59049; norm_num)
    (by change 400 ≤ 449; omega) (by omega) (by omega)
    (by have hrn : cert2219.rhoNum = 449 := rfl; have hrd : cert2219.rhoDen = 400 := rfl; rw [hrn, hrd]; exact cert2219_contraction_nat)
    (by simpa [show ((100 : ℕ) : ℝ) / ((931 : ℕ) : ℝ) = (100 : ℝ) / 931 by norm_num] using h831)
  refine hfin.subset ?_
  rintro ⟨n₀, k⟩ ⟨hn, hodd, hk, hcyc, hprim, hamp⟩
  refine ⟨hn, hodd, hk, hcyc, hprim, ?_⟩
  have hR : (1000 : ℝ) * (syrCycleMax n₀ k : ℝ) ≤ 2219 * (syrCycleMin n₀ k : ℝ) := by
    exact_mod_cast hamp
  linarith

/-! ### Track B Parameterized: Full `11`-Free (`C = 22499/10000`) & Past `9/4` (`C = 2253/1000`) -/

/-- Parameterized Track B full `11`-free finiteness (`10000 * n_max ≤ 22499 * n_min`, `20` cells). -/
theorem syracuse_cycles_amplitude_le_22499_finite_of_poly
    (h749 : ∃ c > 0, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 849) ≤ (k : ℝ)) :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧ ∃ k : ℕ, 0 < k ∧ syracuseIter k n₀ = n₀ ∧
      10000 * syrCycleMax n₀ k ≤ 22499 * syrCycleMin n₀ k} := by
  have hfin := syracuse_cycles_strip_finite_of_cert cert22499 cert22499_valid (C := 22499 / 10000)
    (p := 100) (q := 849) (by norm_num) (by norm_num)
    (by change (22499 / 10000 : ℝ) * (1 + 1 / 100000 : ℝ) < (9 : ℝ) / 4; norm_num)
    (by change 5000 ≤ 5651; omega) (by omega) (by omega)
    (by have hrn : cert22499.rhoNum = 5651 := rfl; have hrd : cert22499.rhoDen = 5000 := rfl; rw [hrn, hrd]; exact cert22499_contraction_nat)
    (by simpa [show ((100 : ℕ) : ℝ) / ((849 : ℕ) : ℝ) = (100 : ℝ) / 849 by norm_num] using h749)
  refine hfin.subset ?_
  rintro n₀ ⟨hn, hodd, k, hk, hcyc, hamp⟩
  refine ⟨hn, hodd, k, hk, hcyc, ?_⟩
  have hR : (10000 : ℝ) * (syrCycleMax n₀ k : ℝ) ≤ 22499 * (syrCycleMin n₀ k : ℝ) := by
    exact_mod_cast hamp
  linarith

/-- Parameterized Track B full `11`-free finiteness on primitive pairs `(n₀, k)`. -/
theorem syracuse_primitive_cycles_amplitude_le_22499_finite_of_poly
    (h749 : ∃ c > 0, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 849) ≤ (k : ℝ)) :
    Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
      (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
      10000 * syrCycleMax p.1 p.2 ≤ 22499 * syrCycleMin p.1 p.2} := by
  have hfin := syracuse_primitive_cycles_strip_finite_of_cert cert22499 cert22499_valid
    (C := 22499 / 10000) (p := 100) (q := 849) (by norm_num) (by norm_num)
    (by change (22499 / 10000 : ℝ) * (1 + 1 / 100000 : ℝ) < (9 : ℝ) / 4; norm_num)
    (by change 5000 ≤ 5651; omega) (by omega) (by omega)
    (by have hrn : cert22499.rhoNum = 5651 := rfl; have hrd : cert22499.rhoDen = 5000 := rfl; rw [hrn, hrd]; exact cert22499_contraction_nat)
    (by simpa [show ((100 : ℕ) : ℝ) / ((849 : ℕ) : ℝ) = (100 : ℝ) / 849 by norm_num] using h749)
  refine hfin.subset ?_
  rintro ⟨n₀, k⟩ ⟨hn, hodd, hk, hcyc, hprim, hamp⟩
  refine ⟨hn, hodd, hk, hcyc, hprim, ?_⟩
  have hR : (10000 : ℝ) * (syrCycleMax n₀ k : ℝ) ≤ 22499 * (syrCycleMin n₀ k : ℝ) := by
    exact_mod_cast hamp
  linarith

/-- Parameterized Track B finiteness **strictly past `9 / 4`** (`1000 * n_max ≤ 2253 * n_min`,
allowing consecutive odd-doublings `11`!, `110` cells). -/
theorem syracuse_cycles_amplitude_le_2253_finite_of_poly
    (h749 : ∃ c > 0, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 849) ≤ (k : ℝ)) :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧ ∃ k : ℕ, 0 < k ∧ syracuseIter k n₀ = n₀ ∧
      1000 * syrCycleMax n₀ k ≤ 2253 * syrCycleMin n₀ k} := by
  have hfin := syracuse_cycles_strip_finite_of_cert cert2253 cert2253_valid (C := 2253 / 1000)
    (p := 100) (q := 849) (by norm_num) (by norm_num)
    (by change (2253 / 1000 : ℝ) * (1 + 1 / 100000 : ℝ) < (1127 : ℝ) / 500; norm_num)
    (by change 10000 ≤ 11363; omega) (by omega) (by omega)
    (by have hrn : cert2253.rhoNum = 11363 := rfl; have hrd : cert2253.rhoDen = 10000 := rfl; rw [hrn, hrd]; exact cert2253_contraction_nat)
    (by simpa [show ((100 : ℕ) : ℝ) / ((849 : ℕ) : ℝ) = (100 : ℝ) / 849 by norm_num] using h749)
  refine hfin.subset ?_
  rintro n₀ ⟨hn, hodd, k, hk, hcyc, hamp⟩
  refine ⟨hn, hodd, k, hk, hcyc, ?_⟩
  have hR : (1000 : ℝ) * (syrCycleMax n₀ k : ℝ) ≤ 2253 * (syrCycleMin n₀ k : ℝ) := by
    exact_mod_cast hamp
  linarith

/-- Parameterized Track B finiteness strictly past `9 / 4` on primitive pairs `(n₀, k)`. -/
theorem syracuse_primitive_cycles_amplitude_le_2253_finite_of_poly
    (h749 : ∃ c > 0, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 849) ≤ (k : ℝ)) :
    Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
      (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
      1000 * syrCycleMax p.1 p.2 ≤ 2253 * syrCycleMin p.1 p.2} := by
  have hfin := syracuse_primitive_cycles_strip_finite_of_cert cert2253 cert2253_valid
    (C := 2253 / 1000) (p := 100) (q := 849) (by norm_num) (by norm_num)
    (by change (2253 / 1000 : ℝ) * (1 + 1 / 100000 : ℝ) < (1127 : ℝ) / 500; norm_num)
    (by change 10000 ≤ 11363; omega) (by omega) (by omega)
    (by have hrn : cert2253.rhoNum = 11363 := rfl; have hrd : cert2253.rhoDen = 10000 := rfl; rw [hrn, hrd]; exact cert2253_contraction_nat)
    (by simpa [show ((100 : ℕ) : ℝ) / ((849 : ℕ) : ℝ) = (100 : ℝ) / 849 by norm_num] using h749)
  refine hfin.subset ?_
  rintro ⟨n₀, k⟩ ⟨hn, hodd, hk, hcyc, hprim, hamp⟩
  refine ⟨hn, hodd, hk, hcyc, hprim, ?_⟩
  have hR : (1000 : ℝ) * (syrCycleMax n₀ k : ℝ) ≤ 2253 * (syrCycleMin n₀ k : ℝ) := by
    exact_mod_cast hamp
  linarith

end VerifiedStripCertificates

/-!
## 5. Unconditional Track A & Track B Strip-Finiteness Capstones (Linked to `PNTRhinLog23`)
-/

section UnconditionalCapstones

/-- **Track A Unconditional Explicit Computable Plateau IV Ceilings (Zero PNT!)**:
every primitive nontrivial odd Syracuse cycle with `1000 * syrCycleMax n₀ k ≤ 2219 * syrCycleMin n₀ k`
satisfies the explicit computable bounds `k ≤ 10 ^ 2960`, `syrCycleMin n₀ k ≤ 3 ^ 59000`, and
`n₀ ≤ 3 ^ 59001` (proved via zero-PNT `explicit_rhin_log2_log3_831` and `14`-cell `cert2219`). -/
theorem syracuse_cycle_amplitude_le_2219_explicit_bounds
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hamp : 1000 * syrCycleMax n₀ k ≤ 2219 * syrCycleMin n₀ k) :
    k ≤ 10 ^ 2960 ∧ syrCycleMin n₀ k ≤ 3 ^ 59000 ∧ n₀ ≤ 3 ^ 59001 :=
  syracuse_cycle_amplitude_le_2219_explicit_bounds_of_rhin831
    (fun k S hk1 hS1 => explicit_rhin_log2_log3_831 k S hk1 hS1)
    hn hodd hk hcyc hprim hamp

/-- **Track A Unconditional Zero-PNT Plateau IV Finiteness (`C = 2219 / 1000`, `14` cells)**:
only finitely many nontrivial odd Syracuse cycle elements `n₀` lie in `1000 * n_max ≤ 2219 * n_min`. -/
theorem syracuse_cycles_amplitude_le_2219_finite :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧ ∃ k : ℕ, 0 < k ∧ syracuseIter k n₀ = n₀ ∧
      1000 * syrCycleMax n₀ k ≤ 2219 * syrCycleMin n₀ k} :=
  syracuse_cycles_amplitude_le_2219_finite_of_poly
    ⟨(10 : ℝ) ^ (-57 : ℤ), by positivity, fun hn hodd hk hcyc =>
      le_of_lt (explicit_syracuse_cycle_period_poly_lower_831 hn hodd hk hcyc)⟩

/-- **Track A Unconditional Zero-PNT Plateau IV Finiteness on Primitive Pairs `(n₀, k)`**. -/
theorem syracuse_primitive_cycles_amplitude_le_2219_finite :
    Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
      (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
      1000 * syrCycleMax p.1 p.2 ≤ 2219 * syrCycleMin p.1 p.2} :=
  syracuse_primitive_cycles_amplitude_le_2219_finite_of_poly
    ⟨(10 : ℝ) ^ (-57 : ℤ), by positivity, fun hn hodd hk hcyc =>
      le_of_lt (explicit_syracuse_cycle_period_poly_lower_831 hn hodd hk hcyc)⟩

/-- **Track B Unconditional Full `11`-Free Ceiling Finiteness (`C = 22499 / 10000`, `20` cells)**:
via Mathlib `WeakPNT` (`pnt_syracuse_cycle_period_poly_lower_749`, `κ = 7.49 < 7.616`), only
finitely many nontrivial odd Syracuse cycle elements `n₀` lie in `10000 * n_max ≤ 22499 * n_min`. -/
theorem syracuse_cycles_amplitude_le_22499_finite :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧ ∃ k : ℕ, 0 < k ∧ syracuseIter k n₀ = n₀ ∧
      10000 * syrCycleMax n₀ k ≤ 22499 * syrCycleMin n₀ k} :=
  syracuse_cycles_amplitude_le_22499_finite_of_poly pnt_syracuse_cycle_period_poly_lower_749

/-- **Track B Unconditional Full `11`-Free Ceiling Finiteness on Primitive Pairs `(n₀, k)`**. -/
theorem syracuse_primitive_cycles_amplitude_le_22499_finite :
    Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
      (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
      10000 * syrCycleMax p.1 p.2 ≤ 22499 * syrCycleMin p.1 p.2} :=
  syracuse_primitive_cycles_amplitude_le_22499_finite_of_poly pnt_syracuse_cycle_period_poly_lower_749

/-- **Track B Unconditional Finiteness Strictly Past `9 / 4` (`C = 2253 / 1000`, `110` cells,
Allowing Consecutive Odd-Doublings `11`!)**:
via Mathlib `WeakPNT` (`pnt_syracuse_cycle_period_poly_lower_749`, `κ = 7.49 < 7.616`), only
finitely many nontrivial odd Syracuse cycle elements `n₀` satisfy `1000 * n_max ≤ 2253 * n_min`. -/
theorem syracuse_cycles_amplitude_le_2253_finite :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧ ∃ k : ℕ, 0 < k ∧ syracuseIter k n₀ = n₀ ∧
      1000 * syrCycleMax n₀ k ≤ 2253 * syrCycleMin n₀ k} :=
  syracuse_cycles_amplitude_le_2253_finite_of_poly pnt_syracuse_cycle_period_poly_lower_749

/-- **Track B Unconditional Finiteness Strictly Past `9 / 4` on Primitive Pairs `(n₀, k)`**. -/
theorem syracuse_primitive_cycles_amplitude_le_2253_finite :
    Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
      (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
      1000 * syrCycleMax p.1 p.2 ≤ 2253 * syrCycleMin p.1 p.2} :=
  syracuse_primitive_cycles_amplitude_le_2253_finite_of_poly pnt_syracuse_cycle_period_poly_lower_749

/-- Witness confirming `C = 2253 / 1000 > 9 / 4` genuinely allows consecutive `11` valuation runs:
every `n ≥ 417` with `n % 8 = 7` executes two consecutive `v₂ = 1` Syracuse steps while staying
inside `1000 * syracuseIter 2 n ≤ 2253 * n`. -/
theorem strip_2253_allows_consecutive_ones {n : ℕ} (hn : 417 ≤ n) (hmod : n % 8 = 7) :
    syracuseVal n = 1 ∧ syracuseVal (syracuseStep n) = 1 ∧ 1000 * syracuseIter 2 n ≤ 2253 * n := by
  have h1 : syracuseVal n = 1 := by
    have hspec := syracuseVal_mul_syracuseStep n
    by_contra hne
    have hpos : 1 ≤ syracuseVal n := syracuseVal_pos (by omega)
    have hge2 : 2 ≤ syracuseVal n := by omega
    have h4dvd : 4 ∣ 3 * n + 1 := by
      have : 4 ∣ 2 ^ syracuseVal n := dvd_trans (by decide : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 hge2)
      rw [← hspec]
      exact dvd_mul_of_dvd_left this _
    omega
  have hstep1 : syracuseStep n = (3 * n + 1) / 2 := by
    have hspec := syracuseVal_mul_syracuseStep n
    rw [h1, pow_one] at hspec
    omega
  have h2 : syracuseVal (syracuseStep n) = 1 := by
    rw [hstep1]
    have hspec := syracuseVal_mul_syracuseStep ((3 * n + 1) / 2)
    by_contra hne
    have hpos : 1 ≤ syracuseVal ((3 * n + 1) / 2) := syracuseVal_pos (by omega)
    have hge2 : 2 ≤ syracuseVal ((3 * n + 1) / 2) := by omega
    have h4dvd : 4 ∣ 3 * ((3 * n + 1) / 2) + 1 := by
      have : 4 ∣ 2 ^ syracuseVal ((3 * n + 1) / 2) :=
        dvd_trans (by decide : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 hge2)
      rw [← hspec]
      exact dvd_mul_of_dvd_left this _
    omega
  have hstep2 : syracuseIter 2 n = (9 * n + 5) / 4 := by
    rw [syracuseIter_succ', syracuseIter_succ', syracuseIter_zero]
    have hspec := syracuseVal_mul_syracuseStep (syracuseStep n)
    rw [h2, pow_one] at hspec
    have h3 : 2 * syracuseStep (syracuseStep n) = 3 * ((3 * n + 1) / 2) + 1 := by
      simpa [hstep1] using hspec
    omega
  refine ⟨h1, h2, ?_⟩
  rw [hstep2]
  omega

end UnconditionalCapstones

end
