module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.ModEq

/-!
# Phase 25 Pillar 2 Wave 17: Universal Backward `t`-NAF Strict-DAG Global All-Orbit Escape (`∀ w ≥ 2`, `v ≤ 20 = 1,048,576`, ALL `K ≥ 1`, ZERO Sieves, ZERO PNT)

This standalone pure-theory module builds the exact `3`-adic backward dual to Wave 16 (`w`-NAF),
breaking beyond aligned radix `3^b` digits into **arbitrary non-aligned `3^g` ternary shifts**
via canonical width-`w` Ternary Non-Adjacent Form (`tNAF_w`, `∀ w ≥ 2`), proving:

1. **Universal `∀ w ≥ 2` `t`-NAF Primitives & Exact Negation Symmetry (`§0B`)**:
   - Canonical `3`-coprime centered digit `tdig w x ∈ [-H, H]` (`M = 3^w, H = (3^w - 1)/2`) and
     quotient `tquot w x` satisfying `tdig w x + 3^w * tquot w x = x`, strict `natAbs` decrease
     `tquot_natAbs_lt`, exact negation symmetry (`tnafWeight w (-x) = tnafWeight w x`,
     `tnafTop w (-x) = tnafTop w x`), exact addition isolation `tnaf_isolation` (`tnafTop w A + w ≤ g`),
     and sharp magnitude bounds `tnaf_two_mul_natAbs_le_pred_pow` (`2 * |x| ≤ 3^(tnafTop w x + w) - 1`)
     and converse `tnafTop_le_of_two_mul_natAbs_lt` (`2 * |x| < 3^(m + 1) → tnafTop w x ≤ m`).
2. **Universal Backward `t`-NAF Multi-Chunk Carry-Isolation (`∀ w ≥ 2`, `2^Vmax < 3^(C + 1 - 2*w)`) (`§1`–`§2`)**:
   - Because arbitrary `3^g` shifts stay `3`-aligned upon dividing by `3` (`3^(t + gr) / 3 = 3^(t + gr - 1)`),
     every backward step `2^v * y = 3 * x + 1` splits cleanly into `x = (2^v * A - 1)/3 + 3^(t + gr - 1) * (2^v * z)`
     with pure `2^v` upper multiplier (ALWAYS `3`-coprime, ZERO trailing-zero stripping needed!).
   - Under the single inequality `2^Vmax < 3^(C + 1 - 2*w)`, BOTH upper chunks `2^v * A`
     (`tnaf_bwd_mul_carry_isolation`) AND bottom chunks `(2^v * A - 1)/3` (`tnaf_bwd_syr_carry_isolation`)
     isolate with ZERO carry/borrow for ALL `1 ≤ v ≤ Vmax` and ALL gaps `g ∈ ℕ`!
3. **Pure-`ℕ` GMP Engine & Three One-Million (`v ≤ 20 = 1,048,576`) World-Record Backward Strict-DAGs (`§3`–`§4`)**:
   - **`tNAF_2` (`w = 2, W ≤ 3, C = 16, v ≤ 20 = 1,048,576`, `2,885` BST nodes, `max = 20`)**:
     Every odd `3x + 1` orbit escapes `{x > 1 : tnafWeight 2 x ≤ 3 ∧ v₂(3x+1) ≤ 20}` in `≤ 22` odd steps,
     and EVERY nontrivial `3x + 1` cycle (`∀ K ≥ 1`) satisfies `max_j tnafWeight 2 x_j ≥ 4 ∨ max_j v_j ≥ 21`!
   - **`tNAF_3` (`w = 3, W ≤ 2, C = 18, v ≤ 20 = 1,048,576`, `363` BST nodes, `max = 18`)**:
     Escape `≤ 20` odd steps & `max_j tnafWeight 3 x_j ≥ 3 ∨ max_j v_j ≥ 21`!
   - **`tNAF_4` (`w = 4, W ≤ 2, C = 20, v ≤ 20 = 1,048,576`, `3,787` BST nodes, `max = 59`)**:
     Escape `≤ 61` odd steps & `max_j tnafWeight 4 x_j ≥ 3 ∨ max_j v_j ≥ 21`!
4. **Mandatory Double Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone (`§5`)**:
   - Both `3x - 1` integral cycles `{5, 7}` and `{17, 25, 37, 55, 41, 61, 91}` satisfy `v_j ∈ {1, 2} ≤ 20`
     AND tightly attain `tnafWeight 2 = 3`, `tnafWeight 3 = 2`, `tnafWeight 4 = 2`!
   - Explicit primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` (`v ∈ {1, 3} ≤ 20`) and
     `283/13` (`v ∈ {1, 2} ≤ 20`) verify integrality separation.
-/

@[expose] public section

namespace UniversalBackwardTNAFStrictDAG

/-! ## §0A. Standalone Syracuse Primitives -/

section SyracusePrimitives

def stripTwosAux : ℕ → ℕ → ℕ
  | 0, n => n
  | _ + 1, 0 => 0
  | fuel + 1, n => if n % 2 = 0 then stripTwosAux fuel (n / 2) else n

def stripTwos (n : ℕ) : ℕ := stripTwosAux n n

def twoValAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n => if n % 2 = 0 then twoValAux fuel (n / 2) + 1 else 0

def twoVal (n : ℕ) : ℕ := twoValAux n n

def syracuseStep (n : ℕ) : ℕ := stripTwos (3 * n + 1)

def syracuseVal (n : ℕ) : ℕ := twoVal (3 * n + 1)

def syracuseIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => syracuseStep (syracuseIter k n)

private theorem stripTwosAux_spec :
    ∀ (f n : ℕ), 0 < n → n ≤ f →
      2 ^ twoValAux f n * stripTwosAux f n = n ∧ stripTwosAux f n % 2 = 1 := by
  intro f; induction f with
  | zero => intro n hn hle; omega
  | succ f ih =>
    intro n hn hle
    cases n with
    | zero => omega
    | succ m =>
      simp only [twoValAux, stripTwosAux]
      split_ifs with hev
      · obtain ⟨h1, h2⟩ := ih ((m + 1) / 2) (by omega) (by omega)
        refine ⟨?_, h2⟩
        rw [pow_succ, mul_assoc, mul_comm 2, ← mul_assoc, h1]; omega
      · exact ⟨by simp, by omega⟩

theorem twoVal_mul_stripTwos {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * stripTwos n = n ∧ stripTwos n % 2 = 1 :=
  stripTwosAux_spec n n hn le_rfl

theorem syracuseVal_mul_syracuseStep (n : ℕ) :
    2 ^ syracuseVal n * syracuseStep n = 3 * n + 1 :=
  (twoVal_mul_stripTwos (by omega : 0 < 3 * n + 1)).1

theorem syracuseStep_mod_two (n : ℕ) : syracuseStep n % 2 = 1 :=
  (twoVal_mul_stripTwos (by omega : 0 < 3 * n + 1)).2

theorem syracuseIter_succ' (k n : ℕ) : syracuseIter (k + 1) n = syracuseStep (syracuseIter k n) := rfl

theorem syracuseIter_add (a b n : ℕ) : syracuseIter (a + b) n = syracuseIter a (syracuseIter b n) := by
  induction a with
  | zero => simp [syracuseIter]
  | succ a ih => rw [Nat.succ_add, syracuseIter, ih, syracuseIter]

end SyracusePrimitives

/-! ## §0B. Universal `t`-NAF Primitives (`∀ w ≥ 2`), Exact Negation Symmetry, Isolation, & Sharp Magnitude Bounds -/

section TNAFPrimitives

private theorem three_pow_odd (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem three_pow_ge_nine {w : ℕ} (hw : 2 ≤ w) : 9 ≤ 3 ^ w :=
  le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) hw)

private theorem three_pow_mod_three {w : ℕ} (hw : 1 ≤ w) : 3 ^ w % 3 = 0 := by
  have h1 : w = (w - 1) + 1 := by omega
  rw [h1, pow_succ]; omega

private theorem three_pow_half_eq (w : ℕ) : 2 * (3 ^ w / 2) + 1 = 3 ^ w := by
  have := three_pow_odd w; omega

/-- Centered residue mod `3^w` in `[-(3^w - 1)/2, (3^w - 1)/2]`. -/
def tdig (w : ℕ) (x : ℤ) : ℤ :=
  let m : ℤ := ((3 ^ w : ℕ) : ℤ)
  let h : ℤ := ((3 ^ w / 2 : ℕ) : ℤ)
  let r := x % m
  if h < r then r - m else r

/-- Exact `3^w`-step quotient satisfying `tdig w x + 3^w * tquot w x = x`. -/
def tquot (w : ℕ) (x : ℤ) : ℤ :=
  let m : ℤ := ((3 ^ w : ℕ) : ℤ)
  let h : ℤ := ((3 ^ w / 2 : ℕ) : ℤ)
  if h < x % m then x / m + 1 else x / m

theorem tdig_add_mul_tquot (w : ℕ) (x : ℤ) :
    tdig w x + ((3 ^ w : ℕ) : ℤ) * tquot w x = x := by
  unfold tdig tquot; dsimp only
  have hdiv := Int.emod_add_mul_ediv x ((3 ^ w : ℕ) : ℤ)
  split_ifs <;> linarith

theorem tdig_bounds (w : ℕ) (x : ℤ) :
    -((3 ^ w / 2 : ℕ) : ℤ) ≤ tdig w x ∧ tdig w x ≤ ((3 ^ w / 2 : ℕ) : ℤ) := by
  unfold tdig; dsimp only
  have h2 := three_pow_half_eq w
  have hpos : (0 : ℤ) < ((3 ^ w : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 3) (n := w)
  have h0 : 0 ≤ x % ((3 ^ w : ℕ) : ℤ) := Int.emod_nonneg x (ne_of_gt hpos)
  have h1 : x % ((3 ^ w : ℕ) : ℤ) < ((3 ^ w : ℕ) : ℤ) := Int.emod_lt_of_pos x hpos
  have h2z : ((3 ^ w : ℕ) : ℤ) = 2 * ((3 ^ w / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast h2.symm
  split_ifs <;> omega

theorem tdig_natAbs_le (w : ℕ) (x : ℤ) : (tdig w x).natAbs ≤ 3 ^ w / 2 := by
  obtain ⟨hlo, hhi⟩ := tdig_bounds w x; omega

theorem tdig_mod_three {w : ℕ} (hw : 1 ≤ w) (x : ℤ) : tdig w x % 3 = x % 3 := by
  have hEq := tdig_add_mul_tquot w x
  have h3d : (3 : ℤ) ∣ ((3 ^ w : ℕ) : ℤ) := Int.dvd_of_emod_eq_zero (by exact_mod_cast three_pow_mod_three hw)
  rcases h3d with ⟨k, hk⟩
  have hx' : x % 3 = tdig w x % 3 := by
    conv_lhs => rw [← hEq, hk, mul_assoc]
    exact Int.add_mul_emod_self_left _ _ _
  exact hx'.symm

theorem tdig_add_mul (w : ℕ) (u z : ℤ) :
    tdig w (u + ((3 ^ w : ℕ) : ℤ) * z) = tdig w u := by
  unfold tdig; dsimp only; rw [Int.add_mul_emod_self_left]

theorem tquot_add_mul (w : ℕ) (u z : ℤ) :
    tquot w (u + ((3 ^ w : ℕ) : ℤ) * z) = tquot w u + z := by
  unfold tquot; dsimp only
  have hpos : (0 : ℤ) < ((3 ^ w : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 3) (n := w)
  rw [Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (ne_of_gt hpos)]
  split_ifs <;> omega

theorem tdig_idempotent (w : ℕ) (x : ℤ) : tdig w (tdig w x) = tdig w x := by
  unfold tdig; dsimp only
  set m : ℤ := ((3 ^ w : ℕ) : ℤ)
  have h1 : (x % m - m) % m = x % m := by
    rw [sub_eq_add_neg, show -m = m * (-1) by ring, Int.add_mul_emod_self_left, Int.emod_emod]
  by_cases h : ((3 ^ w / 2 : ℕ) : ℤ) < x % m
  · simp only [h, ↓reduceIte, h1]
  · simp only [h, ↓reduceIte, Int.emod_emod]

theorem tquot_of_tdig_eq (w : ℕ) {x : ℤ} (h : tdig w x = x) : tquot w x = 0 := by
  have hEq := tdig_add_mul_tquot w x
  rw [h] at hEq
  have hpos : (0 : ℤ) < ((3 ^ w : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 3) (n := w)
  have hmul : ((3 ^ w : ℕ) : ℤ) * tquot w x = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h0 | h0
  · omega
  · exact h0

theorem tdig_eq_self_of_bounds (w : ℕ) {x : ℤ}
    (hlo : -((3 ^ w / 2 : ℕ) : ℤ) ≤ x) (hhi : x ≤ ((3 ^ w / 2 : ℕ) : ℤ)) :
    tdig w x = x := by
  unfold tdig; dsimp only
  have h2z : ((3 ^ w : ℕ) : ℤ) = 2 * ((3 ^ w / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast (three_pow_half_eq w).symm
  by_cases h0 : 0 ≤ x
  · have hmod : x % ((3 ^ w : ℕ) : ℤ) = x := Int.emod_eq_of_lt h0 (by omega)
    rw [hmod]; split_ifs <;> omega
  · have hmod : x % ((3 ^ w : ℕ) : ℤ) = x + ((3 ^ w : ℕ) : ℤ) := by
      have h1 : (x + ((3 ^ w : ℕ) : ℤ) * 1) % ((3 ^ w : ℕ) : ℤ) = x % ((3 ^ w : ℕ) : ℤ) :=
        Int.add_mul_emod_self_left x ((3 ^ w : ℕ) : ℤ) 1
      rw [mul_one] at h1; rw [← h1]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]; split_ifs <;> omega

/-- Exact universal negation symmetry (`∀ w : ℕ`, `∀ x : ℤ`): `tdig w (-x) = -tdig w x` & `tquot w (-x) = -tquot w x`! -/
theorem tdig_neg (w : ℕ) (x : ℤ) :
    tdig w (-x) = -tdig w x ∧ tquot w (-x) = -tquot w x := by
  have hEq := tdig_add_mul_tquot w x
  obtain ⟨hlo, hhi⟩ := tdig_bounds w x
  have hneg : -x = (-tdig w x) + ((3 ^ w : ℕ) : ℤ) * (-tquot w x) := by linarith
  have htd : tdig w (-tdig w x) = -tdig w x := tdig_eq_self_of_bounds w (by omega) (by omega)
  exact ⟨by rw [hneg, tdig_add_mul, htd],
         by rw [hneg, tquot_add_mul, tquot_of_tdig_eq w htd, zero_add]⟩

/-- Strict `natAbs` decrease under `tquot w` for ALL `w ≥ 2` and ALL `x ≠ 0`! -/
theorem tquot_natAbs_lt {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hx : x ≠ 0) :
    (tquot w x).natAbs < x.natAbs := by
  have hEq := tdig_add_mul_tquot w x
  have hdabs := tdig_natAbs_le w x
  have h9 := three_pow_ge_nine hw
  have h2 := three_pow_half_eq w
  by_cases hsmall : x.natAbs ≤ 3 ^ w / 2
  · have hd : tdig w x = x := tdig_eq_self_of_bounds w (by omega) (by omega)
    rw [tquot_of_tdig_eq w hd]; omega
  · have hmul : 3 ^ w * (tquot w x).natAbs ≤ x.natAbs + (tdig w x).natAbs := by
      have h1 : (((3 ^ w : ℕ) : ℤ) * tquot w x).natAbs = 3 ^ w * (tquot w x).natAbs := by
        rw [Int.natAbs_mul]; rfl
      rw [← h1, show ((3 ^ w : ℕ) : ℤ) * tquot w x = x - tdig w x by linarith]; omega
    have hlt : 3 ^ w * (tquot w x).natAbs < 3 ^ w * x.natAbs := by
      have hge : 9 * x.natAbs ≤ 3 ^ w * x.natAbs := Nat.mul_le_mul_right x.natAbs h9
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt

-- === Canonical `t`-NAF Weight, Top, & Capped Encoding ===

def tnafWeightAux (w : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | f + 1, x =>
    if x = 0 then 0
    else if x % 3 = 0 then tnafWeightAux w f (x / 3)
    else 1 + tnafWeightAux w f (tquot w x)

def tnafWeight (w : ℕ) (x : ℤ) : ℕ := tnafWeightAux w x.natAbs x

def tnafTopAux (w : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | f + 1, x =>
    if x = 0 then 0
    else if x % 3 = 0 then 1 + tnafTopAux w f (x / 3)
    else if tquot w x = 0 then 0
    else w + tnafTopAux w f (tquot w x)

def tnafTop (w : ℕ) (x : ℤ) : ℕ := tnafTopAux w x.natAbs x

def tnafEncodeAux (w C : ℕ) : ℕ → ℕ → ℤ → List (ℕ × ℤ)
  | 0, _, _ => []
  | f + 1, gap, x =>
    if x = 0 then []
    else if x % 3 = 0 then tnafEncodeAux w C f (gap + 1) (x / 3)
    else (min gap C, tdig w x) :: tnafEncodeAux w C f w (tquot w x)

/-- Canonical `C`-capped `t`-NAF encoding for any `3`-coprime integer `x`. -/
def tnafEncode (w C : ℕ) (x : ℤ) : ℤ × List (ℕ × ℤ) :=
  (tdig w x, tnafEncodeAux w C x.natAbs w (tquot w x))

private theorem tnafWeightAux_zero (w f : ℕ) : tnafWeightAux w f 0 = 0 := by
  cases f <;> simp [tnafWeightAux]

private theorem tnafWeightAux_eq {w f₁ f₂ : ℕ} (hw : 2 ≤ w) {x : ℤ}
    (h₁ : x.natAbs ≤ f₁) (h₂ : x.natAbs ≤ f₂) :
    tnafWeightAux w f₁ x = tnafWeightAux w f₂ x := by
  induction f₁ generalizing f₂ x with
  | zero => have hx : x = 0 := by omega
            subst hx; exact (tnafWeightAux_zero w f₂).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero => have hx : x = 0 := by omega
              subst hx; exact tnafWeightAux_zero w (f₁ + 1)
    | succ f₂ =>
      simp only [tnafWeightAux]
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte]
      · simp only [hx, ↓reduceIte]
        by_cases hd3 : x % 3 = 0
        · simp only [hd3, ↓reduceIte]
          exact ih (f₂ := f₂) (x := x / 3) (by omega) (by omega)
        · simp only [hd3, ↓reduceIte]
          have hlt := tquot_natAbs_lt hw hx
          rw [ih (f₂ := f₂) (x := tquot w x) (by omega) (by omega)]

theorem tnafWeight_zero (w : ℕ) : tnafWeight w 0 = 0 := rfl

theorem tnafWeight_div3 {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hd3 : x % 3 = 0) :
    tnafWeight w x = tnafWeight w (x / 3) := by
  by_cases hx : x = 0
  · subst hx; simp [tnafWeight_zero]
  · unfold tnafWeight
    obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
    rw [hf, tnafWeightAux]; simp only [hx, hd3, ↓reduceIte]
    exact tnafWeightAux_eq hw (by omega) le_rfl

theorem tnafWeight_cop3 {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hcop : x % 3 ≠ 0) :
    tnafWeight w x = 1 + tnafWeight w (tquot w x) := by
  have hx : x ≠ 0 := by intro h0; rw [h0] at hcop; simp at hcop
  unfold tnafWeight
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, tnafWeightAux]; simp only [hx, hcop, ↓reduceIte]
  have hlt := tquot_natAbs_lt hw hx
  rw [tnafWeightAux_eq hw (by omega) le_rfl]

theorem tnafWeight_pos {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hx : x ≠ 0) : 1 ≤ tnafWeight w x := by
  have hall : ∀ n (x : ℤ), x.natAbs ≤ n → x ≠ 0 → 1 ≤ tnafWeight w x := by
    intro n; induction n with
    | zero => intro x hx1 hx0; omega
    | succ n ih =>
      intro x hx1 hx0
      by_cases hd3 : x % 3 = 0
      · rw [tnafWeight_div3 hw hd3]; exact ih (x / 3) (by omega) (by omega)
      · rw [tnafWeight_cop3 hw hd3]; omega
  exact hall x.natAbs x le_rfl hx

theorem tnafWeight_three_pow_mul {w : ℕ} (hw : 2 ≤ w) (k : ℕ) (x : ℤ) :
    tnafWeight w ((3 : ℤ) ^ k * x) = tnafWeight w x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, tnafWeight_div3 hw (by omega), Int.mul_ediv_cancel_left _ (by decide), ih]

theorem tnafWeight_neg {w : ℕ} (hw : 2 ≤ w) (x : ℤ) : tnafWeight w (-x) = tnafWeight w x := by
  have hall : ∀ n (x : ℤ), x.natAbs ≤ n → tnafWeight w (-x) = tnafWeight w x := by
    intro n; induction n with
    | zero =>
      intro x hx
      have hx0 : x = 0 := by omega
      subst hx0; rfl
    | succ n ih =>
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; rfl
      · by_cases hd3 : x % 3 = 0
        · have hd3' : (-x) % 3 = 0 := by omega
          rw [tnafWeight_div3 hw hd3', tnafWeight_div3 hw hd3]
          have hdiv : (-x) / 3 = -(x / 3) := by omega
          rw [hdiv]; exact ih (x / 3) (by omega)
        · have hcop' : (-x) % 3 ≠ 0 := by omega
          rw [tnafWeight_cop3 hw hcop', tnafWeight_cop3 hw hd3, (tdig_neg w x).2]
          have hlt := tquot_natAbs_lt hw hx0
          rw [ih (tquot w x) (by omega)]
  exact hall x.natAbs x le_rfl

private theorem tnafTopAux_zero (w f : ℕ) : tnafTopAux w f 0 = 0 := by
  cases f <;> simp [tnafTopAux]

private theorem tnafTopAux_eq {w f₁ f₂ : ℕ} (hw : 2 ≤ w) {x : ℤ}
    (h₁ : x.natAbs ≤ f₁) (h₂ : x.natAbs ≤ f₂) :
    tnafTopAux w f₁ x = tnafTopAux w f₂ x := by
  induction f₁ generalizing f₂ x with
  | zero => have hx : x = 0 := by omega
            subst hx; exact (tnafTopAux_zero w f₂).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero => have hx : x = 0 := by omega
              subst hx; exact tnafTopAux_zero w (f₁ + 1)
    | succ f₂ =>
      simp only [tnafTopAux]
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte]
      · simp only [hx, ↓reduceIte]
        by_cases hd3 : x % 3 = 0
        · simp only [hd3, ↓reduceIte]
          rw [ih (f₂ := f₂) (x := x / 3) (by omega) (by omega)]
        · simp only [hd3, ↓reduceIte]
          by_cases hq : tquot w x = 0
          · simp only [hq, ↓reduceIte]
          · simp only [hq, ↓reduceIte]
            have hlt := tquot_natAbs_lt hw hx
            rw [ih (f₂ := f₂) (x := tquot w x) (by omega) (by omega)]

theorem tnafTop_zero (w : ℕ) : tnafTop w 0 = 0 := rfl

theorem tnafTop_div3 {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hx : x ≠ 0) (hd3 : x % 3 = 0) :
    tnafTop w x = 1 + tnafTop w (x / 3) := by
  unfold tnafTop
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, tnafTopAux]; simp only [hx, hd3, ↓reduceIte]
  rw [tnafTopAux_eq hw (by omega) le_rfl]

theorem tnafTop_cop3_zero {w : ℕ} {x : ℤ} (hcop : x % 3 ≠ 0) (hq : tquot w x = 0) :
    tnafTop w x = 0 := by
  have hx : x ≠ 0 := by intro h0; rw [h0] at hcop; simp at hcop
  unfold tnafTop
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, tnafTopAux]; simp only [hx, hcop, hq, ↓reduceIte]

theorem tnafTop_cop3_ne {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hcop : x % 3 ≠ 0) (hq : tquot w x ≠ 0) :
    tnafTop w x = w + tnafTop w (tquot w x) := by
  have hx : x ≠ 0 := by intro h0; rw [h0] at hcop; simp at hcop
  unfold tnafTop
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, tnafTopAux]; simp only [hx, hcop, hq, ↓reduceIte]
  have hlt := tquot_natAbs_lt hw hx
  rw [tnafTopAux_eq hw (by omega) le_rfl]

theorem tnafTop_three_pow_mul {w : ℕ} (hw : 2 ≤ w) (k : ℕ) {x : ℤ} (hx : x ≠ 0) :
    tnafTop w ((3 : ℤ) ^ k * x) = k + tnafTop w x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : (3 : ℤ) ^ (k + 1) * x ≠ 0 := mul_ne_zero (by positivity) hx
    rw [tnafTop_div3 hw hne (by rw [pow_succ', mul_assoc]; omega),
      pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ (by decide), ih]; omega

theorem tnafTop_neg {w : ℕ} (hw : 2 ≤ w) (x : ℤ) : tnafTop w (-x) = tnafTop w x := by
  have hall : ∀ n (x : ℤ), x.natAbs ≤ n → tnafTop w (-x) = tnafTop w x := by
    intro n; induction n with
    | zero =>
      intro x hx
      have hx0 : x = 0 := by omega
      subst hx0; rfl
    | succ n ih =>
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; rfl
      · by_cases hd3 : x % 3 = 0
        · have hd3' : (-x) % 3 = 0 := by omega
          rw [tnafTop_div3 hw (by omega) hd3', tnafTop_div3 hw hx0 hd3]
          have hdiv : (-x) / 3 = -(x / 3) := by omega
          rw [hdiv, ih (x / 3) (by omega)]
        · have hcop' : (-x) % 3 ≠ 0 := by omega
          have hqneg := (tdig_neg w x).2
          by_cases hq : tquot w x = 0
          · have hq' : tquot w (-x) = 0 := by rw [hqneg, hq]; simp
            rw [tnafTop_cop3_zero hcop' hq', tnafTop_cop3_zero hd3 hq]
          · have hq' : tquot w (-x) ≠ 0 := by rw [hqneg]; omega
            rw [tnafTop_cop3_ne hw hcop' hq', tnafTop_cop3_ne hw hd3 hq, hqneg]
            have hlt := tquot_natAbs_lt hw hx0
            rw [ih (tquot w x) (by omega)]
  exact hall x.natAbs x le_rfl

/-- **Universal `t`-NAF Addition Isolation (`∀ w ≥ 2`)**:
if `A ≠ 0`, `Z ≠ 0`, and `tnafTop w A + w ≤ g`, then `A + 3^g * Z` splits with ZERO carry/borrow! -/
theorem tnaf_isolation {w : ℕ} (hw : 2 ≤ w) :
    ∀ {A Z : ℤ} {g : ℕ}, A ≠ 0 → Z ≠ 0 → tnafTop w A + w ≤ g →
      A + (3 : ℤ) ^ g * Z ≠ 0 ∧
      tnafWeight w (A + (3 : ℤ) ^ g * Z) = tnafWeight w A + tnafWeight w Z ∧
      tnafTop w (A + (3 : ℤ) ^ g * Z) = g + tnafTop w Z := by
  have hall : ∀ (n : ℕ) (A Z : ℤ) (g : ℕ), A.natAbs ≤ n → A ≠ 0 → Z ≠ 0 → tnafTop w A + w ≤ g →
      A + (3 : ℤ) ^ g * Z ≠ 0 ∧
      tnafWeight w (A + (3 : ℤ) ^ g * Z) = tnafWeight w A + tnafWeight w Z ∧
      tnafTop w (A + (3 : ℤ) ^ g * Z) = g + tnafTop w Z := by
    intro n; induction n with
    | zero => intro A _ _ hA hAne; omega
    | succ n ih =>
      intro A Z g hA hAne hZne hgap
      by_cases hd3 : A % 3 = 0
      · rw [tnafTop_div3 hw hAne hd3] at hgap
        obtain ⟨g', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
        have hsum_d3 : (A + (3 : ℤ) ^ (g' + 1) * Z) % 3 = 0 := by
          rw [pow_succ', mul_assoc]; omega
        have hdiv : (A + (3 : ℤ) ^ (g' + 1) * Z) / 3 = A / 3 + (3 : ℤ) ^ g' * Z := by
          rw [pow_succ', mul_assoc, Int.add_mul_ediv_left _ _ (by decide)]
        obtain ⟨hne', hwt', htop'⟩ := ih (A / 3) Z g' (by omega) (by omega) hZne (by omega)
        have hne : A + (3 : ℤ) ^ (g' + 1) * Z ≠ 0 := by intro h0; rw [h0] at hdiv; simp at hdiv; exact hne' hdiv.symm
        refine ⟨hne, ?_, ?_⟩
        · rw [tnafWeight_div3 hw hsum_d3, tnafWeight_div3 hw hd3, hdiv, hwt']
        · rw [tnafTop_div3 hw hne hsum_d3, hdiv, htop']; omega
      · have hg_ge : w ≤ g := by omega
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hg_ge
        have hEq := tdig_add_mul_tquot w A
        have hsum : A + (3 : ℤ) ^ g * Z = tdig w A + ((3 ^ w : ℕ) : ℤ) * (tquot w A + (3 : ℤ) ^ e * Z) := by
          calc A + (3 : ℤ) ^ g * Z = (tdig w A + ((3 ^ w : ℕ) : ℤ) * tquot w A) + (3 : ℤ) ^ (w + e) * Z := by
                rw [he]; exact congrArg (· + (3 : ℤ) ^ (w + e) * Z) hEq.symm
            _ = tdig w A + ((3 ^ w : ℕ) : ℤ) * (tquot w A + (3 : ℤ) ^ e * Z) := by rw [pow_add]; push_cast; ring
        have hsum_cop : (A + (3 : ℤ) ^ g * Z) % 3 ≠ 0 := by
          rw [hsum]
          have h3d : (3 : ℤ) ∣ ((3 ^ w : ℕ) : ℤ) := Int.dvd_of_emod_eq_zero (by exact_mod_cast three_pow_mod_three (by omega : 1 ≤ w))
          rcases h3d with ⟨k, hk⟩
          rw [hk, mul_assoc, Int.add_mul_emod_self_left, tdig_mod_three (by omega)]; exact hd3
        have hsum_ne : A + (3 : ℤ) ^ g * Z ≠ 0 := by intro h0; rw [h0] at hsum_cop; simp at hsum_cop
        have hq_sum : tquot w (A + (3 : ℤ) ^ g * Z) = tquot w A + (3 : ℤ) ^ e * Z := by
          rw [hsum, tquot_add_mul, tquot_of_tdig_eq w (tdig_idempotent w A), zero_add]
        by_cases hq : tquot w A = 0
        · rw [hq, zero_add] at hq_sum
          have hqne : (3 : ℤ) ^ e * Z ≠ 0 := mul_ne_zero (by positivity) hZne
          refine ⟨hsum_ne, ?_, ?_⟩
          · rw [tnafWeight_cop3 hw hsum_cop, tnafWeight_cop3 hw hd3, hq, tnafWeight_zero, hq_sum,
              tnafWeight_three_pow_mul hw e Z]
          · rw [tnafTop_cop3_ne hw hsum_cop (by rw [hq_sum]; exact hqne), hq_sum,
              tnafTop_three_pow_mul hw e hZne, he]; omega
        · rw [tnafTop_cop3_ne hw hd3 hq] at hgap
          have hlt := tquot_natAbs_lt hw hAne
          obtain ⟨hqne, hqwt, hqtop⟩ := ih (tquot w A) Z e (by omega) hq hZne (by omega)
          refine ⟨hsum_ne, ?_, ?_⟩
          · rw [tnafWeight_cop3 hw hsum_cop, tnafWeight_cop3 hw hd3, hq_sum, hqwt]; omega
          · rw [tnafTop_cop3_ne hw hsum_cop (by rw [hq_sum]; exact hqne), hq_sum, hqtop, he]; omega
  intro A Z g; exact hall A.natAbs A Z g le_rfl

/-- **Sharp `t`-NAF Upper Magnitude Bound (`∀ w ≥ 2`)**: `2 * |x| ≤ 3 ^ (tnafTop w x + w) - 1`! -/
theorem tnaf_two_mul_natAbs_le_pred_pow {w : ℕ} (hw : 2 ≤ w) (x : ℤ) :
    2 * x.natAbs ≤ 3 ^ (tnafTop w x + w) - 1 := by
  have hall : ∀ (n : ℕ) (x : ℤ), x.natAbs ≤ n → 2 * x.natAbs ≤ 3 ^ (tnafTop w x + w) - 1 := by
    intro n; induction n with
    | zero => intro x hx; have hx0 : x = 0 := by omega
              subst hx0; exact Nat.zero_le _
    | succ n ih =>
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; exact Nat.zero_le _
      · by_cases hd3 : x % 3 = 0
        · rw [tnafTop_div3 hw hx0 hd3]
          have h1 := ih (x / 3) (by omega)
          have h2 : 1 + tnafTop w (x / 3) + w = (tnafTop w (x / 3) + w) + 1 := by omega
          have hpow1 : 1 ≤ 3 ^ (tnafTop w (x / 3) + w) := Nat.one_le_pow _ _ (by decide)
          have hx3 : x.natAbs = 3 * (x / 3).natAbs := by omega
          rw [h2, pow_succ']; omega
        · have hd_le := tdig_natAbs_le w x
          have hhalf := three_pow_half_eq w
          by_cases hq : tquot w x = 0
          · rw [tnafTop_cop3_zero hd3 hq, zero_add]
            have hEq := tdig_add_mul_tquot w x
            rw [hq, mul_zero, add_zero] at hEq
            rw [← hEq]; omega
          · rw [tnafTop_cop3_ne hw hd3 hq]
            have hlt := tquot_natAbs_lt hw hx0
            have h1 := ih (tquot w x) (by omega)
            have hEq := tdig_add_mul_tquot w x
            have hmul : (((3 ^ w : ℕ) : ℤ) * tquot w x).natAbs = 3 ^ w * (tquot w x).natAbs := by
              rw [Int.natAbs_mul]; rfl
            have htri : x.natAbs ≤ (tdig w x).natAbs + 3 ^ w * (tquot w x).natAbs := by
              calc x.natAbs = (tdig w x + ((3 ^ w : ℕ) : ℤ) * tquot w x).natAbs := congrArg Int.natAbs hEq.symm
                _ ≤ (tdig w x).natAbs + (((3 ^ w : ℕ) : ℤ) * tquot w x).natAbs := Int.natAbs_add_le _ _
                _ = (tdig w x).natAbs + 3 ^ w * (tquot w x).natAbs := by rw [hmul]
            have hpow : 3 ^ (w + tnafTop w (tquot w x) + w) = 3 ^ w * 3 ^ (tnafTop w (tquot w x) + w) := by
              rw [← pow_add]; congr 1; omega
            have hpow_ge1 : 1 ≤ 3 ^ (tnafTop w (tquot w x) + w) := Nat.one_le_pow _ _ (by decide)
            have hq_mul : 3 ^ w * (2 * (tquot w x).natAbs) ≤ 3 ^ w * (3 ^ (tnafTop w (tquot w x) + w) - 1) :=
              Nat.mul_le_mul_left _ h1
            have hsub : 3 ^ w * (3 ^ (tnafTop w (tquot w x) + w) - 1) + 3 ^ w =
                3 ^ w * 3 ^ (tnafTop w (tquot w x) + w) := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel hpow_ge1]
            have h2mul : 2 * (3 ^ w * (tquot w x).natAbs) = 3 ^ w * (2 * (tquot w x).natAbs) := by ring
            omega
  exact hall x.natAbs x le_rfl

theorem tnaf_two_mul_natAbs_lt {w : ℕ} (hw : 2 ≤ w) (x : ℤ) :
    2 * x.natAbs < 3 ^ (tnafTop w x + w) := by
  have h1 := tnaf_two_mul_natAbs_le_pred_pow hw x
  have hpow : 1 ≤ 3 ^ (tnafTop w x + w) := Nat.one_le_pow _ _ (by decide)
  omega

/-- **Sharp `t`-NAF Converse Magnitude Bound (`∀ w ≥ 2`)**: `2 * |x| < 3 ^ (m + 1) → tnafTop w x ≤ m`! -/
theorem tnafTop_le_of_two_mul_natAbs_lt {w : ℕ} (hw : 2 ≤ w) :
    ∀ {m : ℕ} {x : ℤ}, 2 * x.natAbs < 3 ^ (m + 1) → tnafTop w x ≤ m := by
  have hall : ∀ (m : ℕ), ∀ {k : ℕ} {x : ℤ}, k ≤ m → 2 * x.natAbs < 3 ^ (k + 1) → tnafTop w x ≤ k := by
    intro m; induction m with
    | zero =>
      intro k x hk hx
      have hk0 : k = 0 := by omega
      subst hk0; rw [pow_one] at hx
      by_cases hx0 : x = 0
      · subst hx0; exact Nat.zero_le _
      · have hcop : x % 3 ≠ 0 := by omega
        have h9 := three_pow_ge_nine hw
        have hd : tdig w x = x := tdig_eq_self_of_bounds w (by omega) (by omega)
        rw [tnafTop_cop3_zero hcop (tquot_of_tdig_eq w hd)]
    | succ m ih =>
      intro k x hk hx
      by_cases hx0 : x = 0
      · subst hx0; exact Nat.zero_le _
      · cases k with
        | zero =>
          rw [pow_one] at hx
          have hcop : x % 3 ≠ 0 := by omega
          have h9 := three_pow_ge_nine hw
          have hd : tdig w x = x := tdig_eq_self_of_bounds w (by omega) (by omega)
          rw [tnafTop_cop3_zero hcop (tquot_of_tdig_eq w hd)]
        | succ k' =>
          by_cases hd3 : x % 3 = 0
          · rw [tnafTop_div3 hw hx0 hd3]
            rw [pow_succ'] at hx
            have hx3 : x.natAbs = 3 * (x / 3).natAbs := by omega
            have h1 := ih (k := k') (x := x / 3) (by omega) (by omega)
            omega
          · by_cases hkw : k' + 1 < w
            · have hle : 3 ^ (k' + 1 + 1) ≤ 3 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
              have hhalf := three_pow_half_eq w
              have hd : tdig w x = x := tdig_eq_self_of_bounds w (by omega) (by omega)
              rw [tnafTop_cop3_zero hd3 (tquot_of_tdig_eq w hd)]; exact Nat.zero_le _
            · by_cases hq : tquot w x = 0
              · rw [tnafTop_cop3_zero hd3 hq]; exact Nat.zero_le _
              · rw [tnafTop_cop3_ne hw hd3 hq]
                have hEq := tdig_add_mul_tquot w x
                have hd_le := tdig_natAbs_le w x
                have hhalf := three_pow_half_eq w
                have hmul : 3 ^ w * (tquot w x).natAbs ≤ x.natAbs + (tdig w x).natAbs := by
                  have h1 : (((3 ^ w : ℕ) : ℤ) * tquot w x).natAbs = 3 ^ w * (tquot w x).natAbs := by
                    rw [Int.natAbs_mul]; rfl
                  rw [← h1, show ((3 ^ w : ℕ) : ℤ) * tquot w x = x - tdig w x by linarith]; omega
                have hpow : 3 ^ (k' + 1 + 1) = 3 ^ w * 3 ^ (k' + 2 - w) := by
                  rw [← pow_add]; congr 1; omega
                have hq_le : 2 * (tquot w x).natAbs ≤ 3 ^ (k' + 2 - w) := by
                  have h2mul : 3 ^ w * (2 * (tquot w x).natAbs) = 2 * (3 ^ w * (tquot w x).natAbs) := by ring
                  have hlt : 3 ^ w * (2 * (tquot w x).natAbs) < 3 ^ w * (3 ^ (k' + 2 - w) + 1) := by
                    rw [Nat.mul_add_one]; omega
                  have := Nat.lt_of_mul_lt_mul_left hlt; omega
                have hpow_odd := three_pow_odd (k' + 2 - w)
                have hq_lt : 2 * (tquot w x).natAbs < 3 ^ ((k' + 1 - w) + 1) := by
                  have : (k' + 1 - w) + 1 = k' + 2 - w := by omega
                  rw [this]; omega
                have h1 := ih (k := k' + 1 - w) (x := tquot w x) (by omega) hq_lt
                omega
  intro m x hx; exact hall m le_rfl hx

end TNAFPrimitives

/-! ## §1. Canonical Realization `TRealizes`, `tnafEncode` Soundness, & Chunk Decomposition -/

section TNAFRealization

inductive TRealizes (w C : ℕ) : ℤ → List (ℕ × ℤ) → ℤ → Prop
  | single (d₀ : ℤ) : tdig w d₀ = d₀ → d₀ % 3 ≠ 0 → TRealizes w C d₀ [] d₀
  | step (d₀ d₁ : ℤ) (g g_real : ℕ) (rest : List (ℕ × ℤ)) (y : ℤ) :
      tdig w d₀ = d₀ → d₀ % 3 ≠ 0 → w ≤ g_real → min g_real C = g →
      TRealizes w C d₁ rest y →
      TRealizes w C d₀ ((g, d₁) :: rest) (d₀ + (3 : ℤ) ^ g_real * y)

theorem tRealizes_props {w C : ℕ} (hw : 2 ≤ w) (hCw : w ≤ C) {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}
    (h : TRealizes w C d₀ rest x) :
    x ≠ 0 ∧ x % 3 ≠ 0 ∧ tdig w x = d₀ ∧ tnafWeight w x = rest.length + 1 ∧
    tdig w d₀ = d₀ ∧ d₀ % 3 ≠ 0 ∧
    (∀ p ∈ rest, w ≤ p.1 ∧ p.1 ≤ C ∧ tdig w p.2 = p.2 ∧ p.2 % 3 ≠ 0) := by
  induction h with
  | single d₀ hd hcop =>
    have hq := tquot_of_tdig_eq w hd
    have hne : d₀ ≠ 0 := by intro h0; rw [h0] at hcop; simp at hcop
    refine ⟨hne, hcop, hd, ?_, hd, hcop, by simp⟩
    rw [tnafWeight_cop3 hw hcop, hq, tnafWeight_zero]; rfl
  | step d₀ d₁ g gr rest y hd hcop hgr hcap hrest ih =>
    obtain ⟨hyne, _, _, hywt, hd₁, hd₁cop, hrest_p⟩ := ih
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hcop; simp at hcop
    have htop0 : tnafTop w d₀ + w ≤ gr := by
      rw [tnafTop_cop3_zero hcop (tquot_of_tdig_eq w hd), zero_add]; exact hgr
    obtain ⟨hxne, hxwt, _⟩ := tnaf_isolation hw hdne hyne htop0
    have hxcop : (d₀ + (3 : ℤ) ^ gr * y) % 3 ≠ 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ gr by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
    have hdig : tdig w (d₀ + (3 : ℤ) ^ gr * y) = d₀ := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hgr
      rw [he, pow_add, mul_assoc]
      have h3w : (3 : ℤ) ^ w = ((3 ^ w : ℕ) : ℤ) := by push_cast; rfl
      rw [h3w, tdig_add_mul, hd]
    have hwd0 : tnafWeight w d₀ = 1 := by
      rw [tnafWeight_cop3 hw hcop, tquot_of_tdig_eq w hd, tnafWeight_zero]
    refine ⟨hxne, hxcop, hdig, ?_, hd, hcop, ?_⟩
    · rw [hxwt, hwd0, hywt]; simp; omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · refine ⟨?_, ?_, hd₁, hd₁cop⟩
        · subst hcap; exact Nat.le_min.mpr ⟨hgr, hCw⟩
        · subst hcap; exact Nat.min_le_right _ _
      · exact hrest_p p hp'

theorem tRealizes_last_pos {w C : ℕ} (hw : 2 ≤ w) (hCw : w ≤ C) {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}
    (h : TRealizes w C d₀ rest x) (hx : 0 < x) :
    0 < (match rest.getLast? with | none => d₀ | some p => p.2) := by
  induction h with
  | single d₀ _ _ => exact hx
  | step d₀ d₁ g gr rest y hd _ hgr _ hrest ih =>
    have hlast : (((g, d₁) :: rest).getLast?) =
        match rest.getLast? with | none => some (g, d₁) | some p => some p := by
      cases rest <;> rfl
    have hypos : 0 < y := by
      have hpow : ((3 ^ w : ℕ) : ℤ) ≤ (3 : ℤ) ^ gr := by
        have : 3 ^ w ≤ 3 ^ gr := Nat.pow_le_pow_right (by decide) hgr
        exact_mod_cast this
      by_contra hyle
      have hyne := (tRealizes_props hw hCw hrest).1
      have hyle1 : y ≤ -1 := by omega
      have hle3 : (3 : ℤ) ^ gr * y ≤ -((3 ^ w : ℕ) : ℤ) := by
        have h1 : (3 : ℤ) ^ gr * y ≤ (3 : ℤ) ^ gr * (-1) :=
          Int.mul_le_mul_of_nonneg_left hyle1 (by positivity)
        linarith
      have hd_hi : d₀ ≤ ((3 ^ w / 2 : ℕ) : ℤ) := by have := (tdig_bounds w d₀).2; rwa [hd] at this
      have hhalf := three_pow_half_eq w
      omega
    have ih' := ih hypos
    rw [hlast]
    cases hgl : rest.getLast? with
    | none => rw [hgl] at ih'; exact ih'
    | some p => rw [hgl] at ih'; exact ih'

theorem tRealizes_concat {w C : ℕ} (hw : 2 ≤ w) (hCw : w ≤ C) {du dz : ℤ} {ru rz : List (ℕ × ℤ)} {A Z : ℤ}
    (h1 : TRealizes w C du ru A) (h2 : TRealizes w C dz rz Z) {g_real : ℕ} (hg : w ≤ g_real) :
    TRealizes w C du (ru ++ (min g_real C, dz) :: rz) (A + (3 : ℤ) ^ (tnafTop w A + g_real) * Z) := by
  induction h1 with
  | single d₀ hd hcop =>
    rw [tnafTop_cop3_zero hcop (tquot_of_tdig_eq w hd), zero_add, List.nil_append]
    exact TRealizes.step d₀ dz (min g_real C) g_real rz Z hd hcop hg rfl h2
  | step d₀ d₁ g gr rest y hd hcop hgr hcap hrest ih =>
    have hyne := (tRealizes_props hw hCw hrest).1
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hcop; simp at hcop
    have htop0 : tnafTop w d₀ + w ≤ gr := by
      rw [tnafTop_cop3_zero hcop (tquot_of_tdig_eq w hd), zero_add]; exact hgr
    have htopA := (tnaf_isolation hw hdne hyne htop0).2.2
    rw [List.cons_append, htopA]
    have heq : (d₀ + (3 : ℤ) ^ gr * y) + (3 : ℤ) ^ (gr + tnafTop w y + g_real) * Z =
        d₀ + (3 : ℤ) ^ gr * (y + (3 : ℤ) ^ (tnafTop w y + g_real) * Z) := by
      rw [show gr + tnafTop w y + g_real = gr + (tnafTop w y + g_real) by omega, pow_add]; ring
    rw [heq]
    exact TRealizes.step d₀ d₁ g gr _ _ hd hcop hgr hcap ih

private theorem tnafEncodeAux_zero (w C f gap : ℕ) : tnafEncodeAux w C f gap 0 = [] := by
  cases f <;> simp [tnafEncodeAux]

private theorem tnafEncodeAux_eq {w C f₁ f₂ gap : ℕ} (hw : 2 ≤ w) {x : ℤ}
    (h₁ : x.natAbs ≤ f₁) (h₂ : x.natAbs ≤ f₂) :
    tnafEncodeAux w C f₁ gap x = tnafEncodeAux w C f₂ gap x := by
  induction f₁ generalizing f₂ gap x with
  | zero => have hx : x = 0 := by omega
            subst hx; exact (tnafEncodeAux_zero w C f₂ gap).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero => have hx : x = 0 := by omega
              subst hx; exact tnafEncodeAux_zero w C (f₁ + 1) gap
    | succ f₂ =>
      simp only [tnafEncodeAux]
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte]
      · simp only [hx, ↓reduceIte]
        by_cases hd3 : x % 3 = 0
        · simp only [hd3, ↓reduceIte]
          exact ih (f₂ := f₂) (x := x / 3) (by omega) (by omega)
        · simp only [hd3, ↓reduceIte]
          have hlt := tquot_natAbs_lt hw hx
          rw [ih (f₂ := f₂) (x := tquot w x) (by omega) (by omega)]

theorem tnafEncode_sound {w C : ℕ} (hw : 2 ≤ w) {x : ℤ} (hcop : x % 3 ≠ 0) :
    TRealizes w C (tnafEncode w C x).1 (tnafEncode w C x).2 x := by
  have hxne : x ≠ 0 := by intro h0; rw [h0] at hcop; simp at hcop
  have haux : ∀ (n : ℕ) (d₀ : ℤ) (gap : ℕ) (q : ℤ), q.natAbs ≤ n →
      tdig w d₀ = d₀ → d₀ % 3 ≠ 0 → w ≤ gap →
      TRealizes w C d₀ (tnafEncodeAux w C q.natAbs gap q) (d₀ + (3 : ℤ) ^ gap * q) := by
    intro n; induction n with
    | zero =>
      intro d₀ gap q hq hd hcop0 _
      have hq0 : q = 0 := by omega
      subst hq0; simp [tnafEncodeAux_zero]; exact TRealizes.single d₀ hd hcop0
    | succ n ih =>
      intro d₀ gap q hq hd hcop0 hgap
      by_cases hq0 : q = 0
      · subst hq0; simp [tnafEncodeAux_zero]; exact TRealizes.single d₀ hd hcop0
      · obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hq0)
        rw [hf, tnafEncodeAux]; simp only [hq0, ↓reduceIte]
        by_cases hd3 : q % 3 = 0
        · simp only [hd3, ↓reduceIte]
          rw [tnafEncodeAux_eq hw (by omega) le_rfl]
          have hq' : q = 3 * (q / 3) := by omega
          have hrew : d₀ + (3 : ℤ) ^ gap * q = d₀ + (3 : ℤ) ^ (gap + 1) * (q / 3) := by
            calc d₀ + (3 : ℤ) ^ gap * q = d₀ + (3 : ℤ) ^ gap * (3 * (q / 3)) :=
                  congrArg (fun t => d₀ + (3 : ℤ) ^ gap * t) hq'
              _ = d₀ + (3 : ℤ) ^ (gap + 1) * (q / 3) := by rw [pow_succ]; ring
          rw [hrew]
          exact ih d₀ (gap + 1) (q / 3) (by omega) hd hcop0 (by omega)
        · simp only [hd3, ↓reduceIte]
          have hlt := tquot_natAbs_lt hw hq0
          rw [tnafEncodeAux_eq hw (by omega) le_rfl]
          have hqeq := tdig_add_mul_tquot w q
          have hrew : d₀ + (3 : ℤ) ^ gap * q = d₀ + (3 : ℤ) ^ gap * (tdig w q + (3 : ℤ) ^ w * tquot w q) := by
            have h3w : (3 : ℤ) ^ w = ((3 ^ w : ℕ) : ℤ) := by push_cast; rfl
            rw [h3w, hqeq]
          rw [hrew]
          have hdig_cop : tdig w q % 3 ≠ 0 := by rw [tdig_mod_three (by omega)]; exact hd3
          exact TRealizes.step d₀ (tdig w q) (min gap C) gap _ _ hd hcop0 hgap rfl
            (ih (tdig w q) w (tquot w q) (by omega) (tdig_idempotent w q) hdig_cop le_rfl)
  unfold tnafEncode; dsimp only
  have hdig_cop : tdig w x % 3 ≠ 0 := by rw [tdig_mod_three (by omega)]; exact hcop
  have h1 := haux (tquot w x).natAbs (tdig w x) w (tquot w x)
    le_rfl (tdig_idempotent w x) hdig_cop le_rfl
  have h3w : (3 : ℤ) ^ w = ((3 ^ w : ℕ) : ℤ) := by push_cast; rfl
  rw [h3w, tdig_add_mul_tquot] at h1
  rw [tnafEncodeAux_eq hw le_rfl (le_of_lt (tquot_natAbs_lt hw hxne))] at h1
  exact h1

-- === Chunk Value, Top, & First-Cap Splitter ===

def tChunkVal : ℤ → List (ℕ × ℤ) → ℤ
  | d₀, [] => d₀
  | d₀, (g, d₁) :: rest => d₀ + (3 : ℤ) ^ g * tChunkVal d₁ rest

def tChunkTop : List (ℕ × ℤ) → ℕ
  | [] => 0
  | (g, _) :: rest => g + tChunkTop rest

theorem tChunkVal_props {w : ℕ} (hw : 2 ≤ w) :
    ∀ {d₀ : ℤ} {c : List (ℕ × ℤ)}, tdig w d₀ = d₀ → d₀ % 3 ≠ 0 →
      (∀ p ∈ c, w ≤ p.1 ∧ tdig w p.2 = p.2 ∧ p.2 % 3 ≠ 0) →
      tChunkVal d₀ c ≠ 0 ∧ tChunkVal d₀ c % 3 = d₀ % 3 ∧ tnafTop w (tChunkVal d₀ c) = tChunkTop c := by
  intro d₀ c; induction c generalizing d₀ with
  | nil =>
    intro hd hcop _
    have hne : d₀ ≠ 0 := by intro h0; rw [h0] at hcop; simp at hcop
    exact ⟨hne, rfl, tnafTop_cop3_zero hcop (tquot_of_tdig_eq w hd)⟩
  | cons p tl ih =>
    intro hd hcop hrest
    rcases p with ⟨g, d₁⟩
    have hp := hrest (g, d₁) (List.mem_cons_self ..)
    obtain ⟨hyne, _, hytop⟩ := ih hp.2.1 hp.2.2 (fun q hq => hrest q (List.mem_cons_of_mem _ hq))
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hcop; simp at hcop
    have htop0 : tnafTop w d₀ + w ≤ g := by
      rw [tnafTop_cop3_zero hcop (tquot_of_tdig_eq w hd), zero_add]; exact hp.1
    obtain ⟨hne', _, htop'⟩ := tnaf_isolation hw hdne hyne htop0
    have hm3 : (d₀ + (3 : ℤ) ^ g * tChunkVal d₁ tl) % 3 = d₀ % 3 := by
      have hg1 : 1 ≤ g := by have : w ≤ g := hp.1; omega
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hg1
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc, Int.add_mul_emod_self_left]
    exact ⟨hne', hm3, by simp [tChunkVal, tChunkTop, htop', hytop]⟩

theorem tRealizes_no_cap {w C : ℕ} {d₀ : ℤ} {c : List (ℕ × ℤ)} {x : ℤ}
    (hc : ∀ p ∈ c, w ≤ p.1 ∧ p.1 < C) (h : TRealizes w C d₀ c x) :
    x = tChunkVal d₀ c := by
  induction c generalizing d₀ x with
  | nil => cases h; rfl
  | cons p tl ih =>
    rcases p with ⟨g, d₁⟩
    cases h with
    | step _ _ _ gr _ y _ _ _ hcap hrest =>
      have hp := hc (g, d₁) (List.mem_cons_self ..)
      have hgr : gr = g := by omega
      subst gr
      rw [tChunkVal, ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) hrest]

theorem tRealizes_split {w C : ℕ} {d₀ d₁ : ℤ} {c rest : List (ℕ × ℤ)} {x : ℤ}
    (hc : ∀ p ∈ c, w ≤ p.1 ∧ p.1 < C)
    (h : TRealizes w C d₀ (c ++ (C, d₁) :: rest) x) :
    ∃ gr ≥ C, ∃ y, TRealizes w C d₁ rest y ∧
      x = tChunkVal d₀ c + (3 : ℤ) ^ (tChunkTop c + gr) * y := by
  induction c generalizing d₀ x with
  | nil =>
    cases h with
    | step _ _ _ gr _ y _ _ _ hcap hrest =>
      exact ⟨gr, by omega, y, hrest, by simp [tChunkVal, tChunkTop]⟩
  | cons p tl ih =>
    rcases p with ⟨g, d'⟩
    cases h with
    | step _ _ _ gr0 _ y0 _ _ _ hcap hrest =>
      have hp := hc (g, d') (List.mem_cons_self ..)
      have hgr0 : gr0 = g := by omega
      subst gr0
      obtain ⟨gr, hgrC, y, hy, hy0⟩ := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) hrest
      refine ⟨gr, hgrC, y, hy, ?_⟩
      simp only [tChunkVal, tChunkTop, hy0]
      rw [show g + tChunkTop tl + gr = g + (tChunkTop tl + gr) by omega, pow_add]; ring

def tSplitFirst (C : ℕ) : List (ℕ × ℤ) → List (ℕ × ℤ) × Option (ℤ × List (ℕ × ℤ))
  | [] => ([], none)
  | (g, d) :: tl =>
    if g = C then ([], some (d, tl))
    else
      let r := tSplitFirst C tl
      ((g, d) :: r.1, r.2)

theorem tSplitFirst_spec {w C : ℕ} {rest : List (ℕ × ℤ)}
    (h : ∀ p ∈ rest, w ≤ p.1 ∧ p.1 ≤ C ∧ tdig w p.2 = p.2 ∧ p.2 % 3 ≠ 0) :
    (∀ p ∈ (tSplitFirst C rest).1, w ≤ p.1 ∧ p.1 < C ∧ tdig w p.2 = p.2 ∧ p.2 % 3 ≠ 0) ∧
    (match (tSplitFirst C rest).2 with
     | none => rest = (tSplitFirst C rest).1
     | some (d₁, rest1) =>
         rest = (tSplitFirst C rest).1 ++ (C, d₁) :: rest1 ∧
         tdig w d₁ = d₁ ∧ d₁ % 3 ≠ 0 ∧
         ∀ p ∈ rest1, w ≤ p.1 ∧ p.1 ≤ C ∧ tdig w p.2 = p.2 ∧ p.2 % 3 ≠ 0) := by
  induction rest with
  | nil => simp [tSplitFirst]
  | cons p tl ih =>
    rcases p with ⟨g, d⟩
    have hp := h (g, d) (List.mem_cons_self ..)
    have htl := fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [tSplitFirst]
    split_ifs with hg
    · subst hg; exact ⟨by simp, ⟨rfl, hp.2.2.1, hp.2.2.2, htl⟩⟩
    · obtain ⟨h1, h2⟩ := ih htl
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hp.1, by omega, hp.2.2.1, hp.2.2.2⟩
        · exact h1 q hq'
      · cases hsp : (tSplitFirst C tl).2 with
        | none => rw [hsp] at h2; exact congrArg ((g, d) :: ·) h2
        | some dr => rcases dr with ⟨d₁, rest1⟩; rw [hsp] at h2; exact ⟨congrArg ((g, d) :: ·) h2.1, h2.2⟩

end TNAFRealization

/-! ## §2. Universal Backward `t`-NAF Carry-Isolation Theorems (`∀ w ≥ 2`, `2^v < 3^(C + 1 - 2*w)`) -/

section BackwardTNAFIsolation

private theorem two_pow_mul_cop3 {x : ℤ} (hcop : x % 3 ≠ 0) (v : ℕ) :
    ((2 : ℤ) ^ v * x) % 3 ≠ 0 := by
  induction v with
  | zero => simpa using hcop
  | succ v ih => rw [pow_succ', mul_assoc]; omega

/-- **Universal Backward `t`-NAF Upper-Chunk Carry Isolation (`∀ w ≥ 2`, `2^v < 3^(C + 1 - 2*w)`)**:
multiplying an uncapped chunk + tail by `2^v` isolates cleanly with ZERO carry/borrow! -/
theorem tnaf_bwd_mul_carry_isolation {w C v : ℕ} (hw : 2 ≤ w) (hC : 2 * w ≤ C)
    (hv : 2 ^ v < 3 ^ (C + 1 - 2 * w))
    {d₀ d₁ : ℤ} {c rest : List (ℕ × ℤ)} {y : ℤ}
    (hc : ∀ p ∈ c, w ≤ p.1 ∧ p.1 < C)
    (hy : TRealizes w C d₀ (c ++ (C, d₁) :: rest) y) :
    let A := tChunkVal d₀ c
    let t := tChunkTop c
    (2 : ℤ) ^ v * A ≠ 0 ∧ ((2 : ℤ) ^ v * A) % 3 ≠ 0 ∧
    tnafTop w ((2 : ℤ) ^ v * A) + w ≤ t + C ∧
    ∃ gr ≥ C, ∃ z, TRealizes w C d₁ rest z ∧ z ≠ 0 ∧ ((2 : ℤ) ^ v * z) % 3 ≠ 0 ∧
      (2 : ℤ) ^ v * y = (2 : ℤ) ^ v * A + (3 : ℤ) ^ (t + gr) * ((2 : ℤ) ^ v * z) ∧
      tnafWeight w ((2 : ℤ) ^ v * y) = tnafWeight w ((2 : ℤ) ^ v * A) + tnafWeight w ((2 : ℤ) ^ v * z) := by
  have hCw : w ≤ C := by omega
  obtain ⟨_, _, _, _, hd₀, hd₀cop, hrest_p⟩ := tRealizes_props hw hCw hy
  have hc_full : ∀ p ∈ c, w ≤ p.1 ∧ tdig w p.2 = p.2 ∧ p.2 % 3 ≠ 0 := by
    intro p hp; have h1 := hrest_p p (List.mem_append_left _ hp); exact ⟨h1.1, h1.2.2⟩
  obtain ⟨hAne, hAm3, hAtop⟩ := tChunkVal_props hw hd₀ hd₀cop hc_full
  obtain ⟨gr, hgrC, z, hz, hy_sp⟩ := tRealizes_split hc hy
  obtain ⟨hzne, hzcop, _, _, _, _, _⟩ := tRealizes_props hw hCw hz
  set A := tChunkVal d₀ c
  set t := tChunkTop c
  have hAcop : A % 3 ≠ 0 := by rw [hAm3]; exact hd₀cop
  have h2Ane : (2 : ℤ) ^ v * A ≠ 0 := mul_ne_zero (by positivity) hAne
  have h2Acop : ((2 : ℤ) ^ v * A) % 3 ≠ 0 := two_pow_mul_cop3 hAcop v
  have h2zne : (2 : ℤ) ^ v * z ≠ 0 := mul_ne_zero (by positivity) hzne
  have h2zcop : ((2 : ℤ) ^ v * z) % 3 ≠ 0 := two_pow_mul_cop3 hzcop v
  have h2A_top : tnafTop w ((2 : ℤ) ^ v * A) + w ≤ t + C := by
    have hA_lt := tnaf_two_mul_natAbs_lt hw A
    rw [hAtop] at hA_lt
    have h2A_abs : ((2 : ℤ) ^ v * A).natAbs = 2 ^ v * A.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    have hlt : 2 * ((2 : ℤ) ^ v * A).natAbs < 3 ^ ((t + C - w) + 1) := by
      rw [h2A_abs, show 2 * (2 ^ v * A.natAbs) = 2 ^ v * (2 * A.natAbs) by ring]
      calc 2 ^ v * (2 * A.natAbs) < 2 ^ v * 3 ^ (t + w) := Nat.mul_lt_mul_of_pos_left hA_lt (Nat.pow_pos (by decide))
        _ ≤ 3 ^ (C + 1 - 2 * w) * 3 ^ (t + w) := Nat.mul_le_mul_right _ (le_of_lt hv)
        _ = 3 ^ ((t + C - w) + 1) := by rw [← pow_add]; congr 1; omega
    have htop := tnafTop_le_of_two_mul_natAbs_lt hw hlt
    omega
  have hgap : tnafTop w ((2 : ℤ) ^ v * A) + w ≤ t + gr := by omega
  have h2y : (2 : ℤ) ^ v * y = (2 : ℤ) ^ v * A + (3 : ℤ) ^ (t + gr) * ((2 : ℤ) ^ v * z) := by rw [hy_sp]; ring
  obtain ⟨_, h2y_wt, _⟩ := tnaf_isolation hw h2Ane h2zne hgap
  exact ⟨h2Ane, h2Acop, h2A_top, gr, hgrC, z, hz, hzne, h2zcop, h2y, by rw [h2y, h2y_wt]⟩

/-- **Universal Backward `t`-NAF Syracuse Bottom-Chunk Carry Isolation (`∀ w ≥ 2`, `2^v < 3^(C + 1 - 2*w)`)**:
if `2^v * y = 3 * x + 1` with `3 ∤ x`, then `3 ∣ (2^v * A - 1)`, `bOut = (2^v * A - 1)/3` is `3`-coprime,
and `x = bOut + 3^(t + gr - 1) * (2^v * z)` isolates in `t`-NAF with ZERO carry/borrow! -/
theorem tnaf_bwd_syr_carry_isolation {w C v : ℕ} (hw : 2 ≤ w) (hC : 2 * w ≤ C)
    (hv1 : 1 ≤ v) (hv : 2 ^ v < 3 ^ (C + 1 - 2 * w))
    {x y : ℕ} {d₀ d₁ : ℤ} {c rest : List (ℕ × ℤ)}
    (hstep : 2 ^ v * y = 3 * x + 1) (hx3 : x % 3 ≠ 0)
    (hc : ∀ p ∈ c, w ≤ p.1 ∧ p.1 < C)
    (hy : TRealizes w C d₀ (c ++ (C, d₁) :: rest) (y : ℤ)) :
    let A := tChunkVal d₀ c
    let t := tChunkTop c
    let bOut : ℤ := ((2 : ℤ) ^ v * A - 1) / 3
    ((2 : ℤ) ^ v * A - 1) % 3 = 0 ∧
    bOut % 3 ≠ 0 ∧ bOut ≠ 0 ∧
    tnafTop w bOut + w + 1 ≤ t + C ∧
    ∃ gr ≥ C, ∃ z, TRealizes w C d₁ rest z ∧ z ≠ 0 ∧ ((2 : ℤ) ^ v * z) % 3 ≠ 0 ∧
      (x : ℤ) = bOut + (3 : ℤ) ^ (t + gr - 1) * ((2 : ℤ) ^ v * z) ∧
      tnafWeight w (x : ℤ) = tnafWeight w bOut + tnafWeight w ((2 : ℤ) ^ v * z) := by
  have hCw : w ≤ C := by omega
  obtain ⟨_, _, _, _, hd₀, hd₀cop, hrest_p⟩ := tRealizes_props hw hCw hy
  have hc_full : ∀ p ∈ c, w ≤ p.1 ∧ tdig w p.2 = p.2 ∧ p.2 % 3 ≠ 0 := by
    intro p hp; have h1 := hrest_p p (List.mem_append_left _ hp); exact ⟨h1.1, h1.2.2⟩
  obtain ⟨hAne, hAm3, hAtop⟩ := tChunkVal_props hw hd₀ hd₀cop hc_full
  obtain ⟨gr, hgrC, z, hz, hy_sp⟩ := tRealizes_split hc hy
  obtain ⟨hzne, hzcop, _, _, _, _, _⟩ := tRealizes_props hw hCw hz
  set A := tChunkVal d₀ c
  set t := tChunkTop c
  set bOut : ℤ := ((2 : ℤ) ^ v * A - 1) / 3
  have hstep_z : (2 : ℤ) ^ v * (y : ℤ) - 1 = 3 * (x : ℤ) := by
    have : ((2 ^ v * y : ℕ) : ℤ) = (3 * x + 1 : ℤ) := by exact_mod_cast hstep
    push_cast at this; linarith
  have h3x_eq : 3 * (x : ℤ) = ((2 : ℤ) ^ v * A - 1) + 3 * ((3 : ℤ) ^ (t + gr - 1) * ((2 : ℤ) ^ v * z)) := by
    have hpow : (3 : ℤ) ^ (t + gr) = 3 * (3 : ℤ) ^ (t + gr - 1) := by
      have : t + gr = (t + gr - 1) + 1 := by omega
      conv_lhs => rw [this]; rw [pow_succ']
    calc 3 * (x : ℤ) = (2 : ℤ) ^ v * (A + (3 : ℤ) ^ (t + gr) * z) - 1 := by rw [← hy_sp, hstep_z]
      _ = ((2 : ℤ) ^ v * A - 1) + (3 : ℤ) ^ (t + gr) * ((2 : ℤ) ^ v * z) := by ring
      _ = ((2 : ℤ) ^ v * A - 1) + 3 * ((3 : ℤ) ^ (t + gr - 1) * ((2 : ℤ) ^ v * z)) := by rw [hpow]; ring
  have hdiv3 : ((2 : ℤ) ^ v * A - 1) % 3 = 0 := by omega
  have h3bOut : 3 * bOut = (2 : ℤ) ^ v * A - 1 := by
    have := Int.mul_ediv_add_emod ((2 : ℤ) ^ v * A - 1) 3
    rw [hdiv3, add_zero] at this; exact this
  have hx_eq : (x : ℤ) = bOut + (3 : ℤ) ^ (t + gr - 1) * ((2 : ℤ) ^ v * z) := by linarith
  have hbOut_cop : bOut % 3 ≠ 0 := by
    have hpow_m3 : ((3 : ℤ) ^ (t + gr - 1) * ((2 : ℤ) ^ v * z)) % 3 = 0 := by
      have : t + gr - 1 = (t + gr - 2) + 1 := by omega
      rw [this, pow_succ', mul_assoc]; omega
    have hx_m3 : (x : ℤ) % 3 = bOut % 3 := by
      rw [hx_eq, Int.add_emod, hpow_m3, add_zero, Int.emod_emod]
    omega
  have hbOut_ne : bOut ≠ 0 := by intro h0; rw [h0] at hbOut_cop; simp at hbOut_cop
  have hbOut_top : tnafTop w bOut + w + 1 ≤ t + C := by
    have hA_le := tnaf_two_mul_natAbs_le_pred_pow hw A
    rw [hAtop] at hA_le
    have h3abs : 3 * bOut.natAbs ≤ 2 ^ v * A.natAbs + 1 := by
      have h1 : (3 * bOut).natAbs = 3 * bOut.natAbs := by rw [Int.natAbs_mul]; rfl
      have h2 : ((2 : ℤ) ^ v * A).natAbs = 2 ^ v * A.natAbs := by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
      rw [← h1, h3bOut]; omega
    have h2v_ge2 : 2 ≤ 2 ^ v := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv1)
    have hpow_ge1 : 1 ≤ 3 ^ (t + w) := Nat.one_le_pow _ _ (by decide)
    have h6_le : 6 * bOut.natAbs ≤ 2 ^ v * 3 ^ (t + w) := by
      have h1 : 2 ^ v * (2 * A.natAbs) ≤ 2 ^ v * (3 ^ (t + w) - 1) := Nat.mul_le_mul_left _ hA_le
      have h2 : 2 ^ v * (3 ^ (t + w) - 1) + 2 ^ v = 2 ^ v * 3 ^ (t + w) := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hpow_ge1]
      have h3 : 2 * (2 ^ v * A.natAbs) = 2 ^ v * (2 * A.natAbs) := by ring
      omega
    have h6_lt : 3 * (2 * bOut.natAbs) < 3 * 3 ^ ((t + C - w - 1) + 1) := by
      have hpow_rhs : 3 * 3 ^ ((t + C - w - 1) + 1) = 3 ^ (C + 1 - 2 * w) * 3 ^ (t + w) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow_rhs]
      calc 3 * (2 * bOut.natAbs) = 6 * bOut.natAbs := by ring
        _ ≤ 2 ^ v * 3 ^ (t + w) := h6_le
        _ < 3 ^ (C + 1 - 2 * w) * 3 ^ (t + w) := Nat.mul_lt_mul_of_pos_right hv (Nat.pow_pos (by decide))
    have h2_lt := Nat.lt_of_mul_lt_mul_left h6_lt
    have htop := tnafTop_le_of_two_mul_natAbs_lt hw h2_lt
    omega
  have h2zne : (2 : ℤ) ^ v * z ≠ 0 := mul_ne_zero (by positivity) hzne
  have h2zcop : ((2 : ℤ) ^ v * z) % 3 ≠ 0 := two_pow_mul_cop3 hzcop v
  have hgap : tnafTop w bOut + w ≤ t + gr - 1 := by omega
  obtain ⟨_, hx_wt, _⟩ := tnaf_isolation hw hbOut_ne h2zne hgap
  exact ⟨hdiv3, hbOut_cop, hbOut_ne, hbOut_top, gr, hgrC, z, hz, hzne, h2zcop, hx_eq, by rw [hx_eq]; exact hx_wt⟩

end BackwardTNAFIsolation

/-! ## §3. Pure-`ℕ` Encoded Keys, Sign-Magnitude `t`-NAF GMP Evaluators, & Sound Checkers -/

section PureNatTNAFEngine

/-- Injective `ℕ` digit code for `3`-coprime `d ∈ [-H, H]` (`M = 3^w, H = M / 2`):
`encTDig w d = (d + H + 1).toNat ∈ [1 .. M]`, with `d > 0 ↔ H + 1 < encTDig w d`
and exact mirror `encTDig w (-d) = M + 1 - encTDig w d`! -/
def encTDig (w : ℕ) (d : ℤ) : ℕ :=
  (d + ((3 ^ w / 2 : ℕ) : ℤ) + 1).toNat

theorem encTDig_bounds (w : ℕ) {d : ℤ} (hd : tdig w d = d) :
    1 ≤ encTDig w d ∧ encTDig w d ≤ 3 ^ w := by
  obtain ⟨hlo, hhi⟩ := tdig_bounds w d
  rw [hd] at hlo hhi
  have hhalf := three_pow_half_eq w
  unfold encTDig; omega

theorem encTDig_neg (w : ℕ) {d : ℤ} (hd : tdig w d = d) :
    encTDig w (-d) = 3 ^ w + 1 - encTDig w d := by
  obtain ⟨hlo, hhi⟩ := tdig_bounds w d
  rw [hd] at hlo hhi
  have hhalf := three_pow_half_eq w
  unfold encTDig; omega

theorem encTDig_pos_iff (w : ℕ) {d : ℤ} (hd : tdig w d = d) :
    3 ^ w / 2 + 1 < encTDig w d ↔ 0 < d := by
  obtain ⟨hlo, hhi⟩ := tdig_bounds w d
  rw [hd] at hlo hhi
  unfold encTDig; omega

def keyTStep (w C acc g e : ℕ) : ℕ :=
  let M := 3 ^ w
  acc * ((C - w + 1) * (M + 1)) + (g - w) * (M + 1) + e

def keyTNat (w C : ℕ) (e₀ : ℕ) (rest : List (ℕ × ℕ)) : ℕ :=
  rest.foldl (fun acc p => keyTStep w C acc p.1 p.2) e₀

def keyT (w C : ℕ) (d₀ : ℤ) (rest : List (ℕ × ℤ)) : ℕ :=
  keyTNat w C (encTDig w d₀) (rest.map fun p => (p.1, encTDig w p.2))

def keyTAppend (w C : ℕ) (acc : ℕ) (rest : List (ℕ × ℕ)) : ℕ :=
  rest.foldl (fun a p => keyTStep w C a p.1 p.2) acc

theorem keyTNat_eq_keyT (w C : ℕ) (d₀ : ℤ) (rest : List (ℕ × ℤ)) :
    keyTNat w C (encTDig w d₀) (rest.map fun p => (p.1, encTDig w p.2)) = keyT w C d₀ rest := rfl

theorem keyTAppend_eq_keyTNat (w C e₀ : ℕ) (rest : List (ℕ × ℕ)) :
    keyTAppend w C e₀ rest = keyTNat w C e₀ rest := rfl

theorem keyTAppend_step_keyT (w C : ℕ) (d₀ d₁ : ℤ) (r₁ r₂ : List (ℕ × ℤ)) (g : ℕ) :
    keyTAppend w C (keyTStep w C (keyT w C d₀ r₁) g (encTDig w d₁))
      (r₂.map fun p => (p.1, encTDig w p.2)) =
    keyT w C d₀ (r₁ ++ (g, d₁) :: r₂) := by
  simp [keyT, keyTNat, keyTAppend, List.foldl_append]

theorem keyT_lt_stride_pow {w C : ℕ} (hCw : w ≤ C) {d₀ : ℤ} {rest : List (ℕ × ℤ)}
    (hd₀ : tdig w d₀ = d₀)
    (hrest : ∀ p ∈ rest, w ≤ p.1 ∧ p.1 ≤ C ∧ tdig w p.2 = p.2) :
    keyT w C d₀ rest < ((C - w + 1) * (3 ^ w + 1)) ^ (rest.length + 1) := by
  set M := 3 ^ w
  set S := (C - w + 1) * (M + 1)
  have haux : ∀ (l : List (ℕ × ℤ)) (acc k : ℕ), acc < S ^ k →
      (∀ p ∈ l, w ≤ p.1 ∧ p.1 ≤ C ∧ tdig w p.2 = p.2) →
      (l.map fun p => (p.1, encTDig w p.2)).foldl (fun a p => keyTStep w C a p.1 p.2) acc < S ^ (k + l.length) := by
    intro l; induction l with
    | nil => intro acc k hacc _; simpa using hacc
    | cons p tl ih =>
      intro acc k hacc hl
      rcases p with ⟨g, d⟩
      have hp := hl (g, d) (List.mem_cons_self ..)
      have he := encTDig_bounds w hp.2.2
      dsimp only at he
      have hstep_lt : keyTStep w C acc g (encTDig w d) < S ^ (k + 1) := by
        unfold keyTStep; dsimp only
        change acc * S + (g - w) * (M + 1) + encTDig w d < S ^ (k + 1)
        have hstep1 : (g - w) * (M + 1) + encTDig w d < S := by
          have h1 : (g - w) * (M + 1) ≤ (C - w) * (M + 1) := Nat.mul_le_mul_right _ (by omega)
          have h2 : (C - w) * (M + 1) + (M + 1) = S := by dsimp only [S]; rw [Nat.add_one_mul]
          omega
        have h2 : acc * S + S ≤ S ^ k * S := by
          rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right S hacc
        rw [pow_succ]; omega
      have hres := ih (keyTStep w C acc g (encTDig w d)) (k + 1) hstep_lt
        (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      simpa [Nat.add_assoc, Nat.add_comm 1] using hres
  have he0 := encTDig_bounds w hd₀
  have hlt0 : encTDig w d₀ < S ^ 1 := by
    rw [pow_one]
    have h1 : 1 * (M + 1) ≤ S := Nat.mul_le_mul_right _ (by omega)
    omega
  have := haux rest (encTDig w d₀) 1 hlt0 hrest
  simpa [keyT, keyTNat, Nat.add_comm 1] using this

-- === Pure-`ℕ` BSTs & Range / Valid-`v` Checkers ===

inductive RankBst
  | leaf
  | node (k v : ℕ) (l r : RankBst)

def RankBst.get : RankBst → ℕ → ℕ
  | .leaf, _ => 0
  | .node k v l r, x => if x == k then v else if x < k then l.get x else r.get x

def RankBst.maxLe (M : ℕ) : RankBst → Bool
  | .leaf => true
  | .node _ v l r => decide (v ≤ M) && l.maxLe M && r.maxLe M

theorem RankBst.get_le_of_maxLe {M : ℕ} : ∀ {t : RankBst}, t.maxLe M = true → ∀ x, t.get x ≤ M := by
  intro t; induction t with
  | leaf => intro _ _; exact Nat.zero_le M
  | node k v l r ihl ihr =>
    intro hm x
    simp only [RankBst.maxLe, Bool.and_eq_true, decide_eq_true_eq] at hm
    unfold RankBst.get
    split_ifs
    · exact hm.1.1
    · exact ihl hm.1.2 x
    · exact ihr hm.2 x

structure TUpEntry where
  e0      : ℕ
  rest    : List (ℕ × ℕ)
  top     : ℕ
  w       : ℕ
  outW    : ℕ
  outTop  : ℕ
  outE0   : ℕ
  outRest : List (ℕ × ℕ)
  deriving DecidableEq

inductive TUpBst
  | leaf
  | node (k : ℕ) (e : TUpEntry) (l r : TUpBst)

def TUpBst.has (x : ℕ) (e : TUpEntry) : TUpBst → Bool
  | .leaf => false
  | .node k v l r => if x == k then decide (v = e) else if x < k then l.has x e else r.has x e

def TUpBst.allLt (bound : ℕ) (p : TUpEntry → Bool) : TUpBst → Bool
  | .leaf => true
  | .node k v l r =>
    if k < bound then p v && l.allLt bound p && r.allLt bound p
    else l.allLt bound p

theorem TUpBst.allLt_of_has {bound : ℕ} {p : TUpEntry → Bool} {x : ℕ} {e : TUpEntry} :
    ∀ {t : TUpBst}, t.allLt bound p = true → t.has x e = true → x < bound → p e = true := by
  intro t; induction t with
  | leaf => intro _ hh; simp [TUpBst.has] at hh
  | node k v l r ihl ihr =>
    intro ha hh hxb
    unfold TUpBst.has at hh
    unfold TUpBst.allLt at ha
    by_cases hkb : k < bound
    · simp only [hkb, ↓reduceIte, Bool.and_eq_true] at ha
      by_cases hxk : x == k
      · simp only [hxk, ↓reduceIte, decide_eq_true_eq] at hh; subst hh; exact ha.1.1
      · simp only [hxk, Bool.false_eq_true, ↓reduceIte] at hh
        split_ifs at hh
        · exact ihl ha.1.2 hh hxb
        · exact ihr ha.2 hh hxb
    · simp only [hkb, ↓reduceIte] at ha
      have hxk : (x == k) = false := by simp [show x ≠ k by omega]
      have hxlt : x < k := by omega
      simp only [hxk, Bool.false_eq_true, hxlt, ↓reduceIte] at hh
      exact ihl ha hh hxb

def checkRangeAux (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, cur => p cur && checkRangeAux p k (cur + 1)

def checkRange (lo hi : ℕ) (p : ℕ → Bool) : Bool :=
  if hi < lo then true else checkRangeAux p (hi - lo + 1) lo

private theorem checkRangeAux_sound {p : ℕ → Bool} :
    ∀ {cnt cur g : ℕ}, checkRangeAux p cnt cur = true → cur ≤ g → g < cur + cnt → p g = true := by
  intro cnt; induction cnt with
  | zero => intro _ _ _ _ hlt; omega
  | succ cnt ih =>
    intro cur g h hlo hhi
    simp only [checkRangeAux, Bool.and_eq_true] at h
    by_cases heq : g = cur
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

theorem checkRange_sound {lo hi g : ℕ} {p : ℕ → Bool}
    (h : checkRange lo hi p = true) (hlo : lo ≤ g) (hhi : g ≤ hi) : p g = true := by
  unfold checkRange at h
  simp only [show ¬ hi < lo by omega, ↓reduceIte] at h
  exact checkRangeAux_sound h hlo (by omega)

/-- Fast mod-`3` `v`-parity loop (`2×` kernel speedup): checks ONLY `v ∈ [1..Vmax]` with `2^v * y ≡ 1 (mod 3)`! -/
def checkValidV (Vmax : ℕ) (isMod1 : Bool) (p : ℕ → Bool) : Bool :=
  if isMod1 then checkRange 1 (Vmax / 2) fun j => p (2 * j)
  else checkRange 0 ((Vmax - 1) / 2) fun j => p (2 * j + 1)

private theorem two_pow_mod_three_int (v : ℕ) :
    ((2 : ℤ) ^ v) % 3 = if v % 2 = 0 then 1 else 2 := by
  induction v with
  | zero => decide
  | succ v ih =>
    rw [pow_succ', Int.mul_emod, ih]
    split_ifs <;> omega

theorem checkValidV_sound {Vmax v : ℕ} {y : ℤ} {p : ℕ → Bool}
    (h : checkValidV Vmax (decide (y % 3 = 1)) p = true)
    (hv1 : 1 ≤ v) (hvle : v ≤ Vmax)
    (hdiv : ((2 : ℤ) ^ v * y - 1) % 3 = 0) : p v = true := by
  have h2m := two_pow_mod_three_int v
  have hprod : (((2 : ℤ) ^ v) % 3 * (y % 3)) % 3 = 1 := by
    rw [← Int.mul_emod]; omega
  unfold checkValidV at h
  by_cases hy1 : y % 3 = 1
  · simp only [hy1, decide_true, ↓reduceIte] at h
    have hv_ev : v % 2 = 0 := by rw [h2m, hy1] at hprod; split_ifs at hprod <;> omega
    have h1 := checkRange_sound h (g := v / 2) (by omega) (by omega)
    rwa [show 2 * (v / 2) = v by omega] at h1
  · simp only [hy1, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    have hy2 : y % 3 = 2 := by
      have : 0 ≤ y % 3 := Int.emod_nonneg y (by decide)
      have : y % 3 < 3 := Int.emod_lt_of_pos y (by decide)
      rw [h2m] at hprod; split_ifs at hprod <;> omega
    have hv_odd : v % 2 = 1 := by rw [h2m, hy2] at hprod; split_ifs at hprod <;> omega
    have h1 := checkRange_sound h (g := v / 2) (Nat.zero_le _) (by omega)
    rwa [show 2 * (v / 2) + 1 = v by omega] at h1

-- === Sign-Magnitude `ℕ` Representation & Exact `t`-NAF GMP Evaluators ===

def snVal (neg : Bool) (mag : ℕ) : ℤ := if neg then -(mag : ℤ) else (mag : ℤ)

theorem snVal_natAbs (neg : Bool) (mag : ℕ) : (snVal neg mag).natAbs = mag := by
  cases neg <;> simp [snVal]

def snAdd (n1 : Bool) (m1 : ℕ) (n2 : Bool) (m2 : ℕ) : Bool × ℕ :=
  if n1 == n2 then (n1, m1 + m2)
  else if m2 ≤ m1 then (if m1 == m2 then false else n1, m1 - m2)
  else (n2, m2 - m1)

theorem snAdd_val (n1 : Bool) (m1 : ℕ) (n2 : Bool) (m2 : ℕ) :
    snVal (snAdd n1 m1 n2 m2).1 (snAdd n1 m1 n2 m2).2 = snVal n1 m1 + snVal n2 m2 := by
  unfold snAdd
  by_cases h12 : n1 = n2
  · subst h12; cases n1
    · simp [snVal]
    · simp [snVal]; omega
  · simp only [show (n1 == n2) = false by simp [h12], Bool.false_eq_true, ↓reduceIte]
    by_cases hle : m2 ≤ m1
    · simp only [hle, ↓reduceIte]
      by_cases heq : m1 = m2
      · subst heq; cases n1 <;> cases n2 <;> simp_all [snVal]
      · simp only [show (m1 == m2) = false by simp [heq], Bool.false_eq_true, ↓reduceIte]
        cases n1 <;> cases n2 <;> simp_all [snVal] <;> omega
    · simp only [hle, ↓reduceIte]
      cases n1 <;> cases n2 <;> simp_all [snVal] <;> omega

/-- Pure-`ℕ` `t`-NAF step on positive `n`: returns `(enc_pos, next_mag)` where
`enc_pos = encTDig w (tdig w n)` and `next_mag = (tquot w n).toNat`! -/
def tStepPos (H M n : ℕ) : ℕ × ℕ :=
  let r := n % M
  if H < r then (r - H, n / M + 1)
  else (r + H + 1, n / M)

private theorem tStepPos_spec (w n : ℕ) :
    (tStepPos (3 ^ w / 2) (3 ^ w) n).1 = encTDig w (tdig w (n : ℤ)) ∧
    ((tStepPos (3 ^ w / 2) (3 ^ w) n).2 : ℤ) = tquot w (n : ℤ) := by
  unfold tStepPos encTDig tdig tquot; dsimp only
  have hhalf := three_pow_half_eq w
  have h2z : ((3 ^ w : ℕ) : ℤ) = 2 * ((3 ^ w / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hhalf.symm
  have hmod : ((n : ℤ) % ((3 ^ w : ℕ) : ℤ)) = ((n % 3 ^ w : ℕ) : ℤ) := by
    exact_mod_cast (Int.natCast_emod n (3 ^ w)).symm
  have hdiv : ((n : ℤ) / ((3 ^ w : ℕ) : ℤ)) = ((n / 3 ^ w : ℕ) : ℤ) := by
    exact_mod_cast (Int.natCast_ediv n (3 ^ w)).symm
  have hrlt : n % 3 ^ w < 3 ^ w := Nat.mod_lt n (Nat.pow_pos (by decide))
  rw [hmod, hdiv]
  by_cases hgt : 3 ^ w / 2 < n % 3 ^ w
  · have hgtz : ((3 ^ w / 2 : ℕ) : ℤ) < ((n % 3 ^ w : ℕ) : ℤ) := by exact_mod_cast hgt
    simp only [hgt, hgtz, ↓reduceIte]
    exact ⟨by omega, by push_cast; rfl⟩
  · have hlez : ¬ ((3 ^ w / 2 : ℕ) : ℤ) < ((n % 3 ^ w : ℕ) : ℤ) := by omega
    simp only [hgt, hlez, ↓reduceIte]
    exact ⟨by omega, trivial⟩

/-- Fast early-exit `t`-NAF weight check `tnafWeight w n ≤ maxW` (returns `false` as soon as `weight > maxW`)! -/
def tWeightLeAux (H M : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | _ + 1, _, 0 => true
  | f + 1, rem, n =>
    if n % 3 == 0 then tWeightLeAux H M f rem (n / 3)
    else if rem == 0 then false
    else tWeightLeAux H M f (rem - 1) (tStepPos H M n).2

theorem tWeightLeAux_eq {w : ℕ} (_hw : 2 ≤ w) :
    ∀ (f rem n : ℕ), tWeightLeAux (3 ^ w / 2) (3 ^ w) f rem n = decide (tnafWeightAux w f (n : ℤ) ≤ rem) := by
  intro f; induction f with
  | zero => intro _ _; simp [tWeightLeAux, tnafWeightAux]
  | succ f ih =>
    intro rem n
    cases n with
    | zero => simp [tWeightLeAux, tnafWeightAux]
    | succ m =>
      simp only [tWeightLeAux, tnafWeightAux, show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte]
      by_cases hd3 : (m + 1) % 3 = 0
      · have hd3z : ((m + 1 : ℕ) : ℤ) % 3 = 0 := by exact_mod_cast hd3
        simp only [show ((m + 1) % 3 == 0) = true by simp [hd3], hd3z, ↓reduceIte]
        exact ih rem ((m + 1) / 3)
      · have hcopz : ((m + 1 : ℕ) : ℤ) % 3 ≠ 0 := by omega
        simp only [show ((m + 1) % 3 == 0) = false by simp [hd3], Bool.false_eq_true, hcopz, ↓reduceIte]
        by_cases hrem : rem = 0
        · subst hrem; simp
        · simp only [show (rem == 0) = false by simp [hrem], Bool.false_eq_true, ↓reduceIte]
          rw [ih (rem - 1), (tStepPos_spec w (m + 1)).2]
          congr 1; apply propext; omega

def tnafWeightNatAux (H M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | f + 1, n =>
    if n % 3 == 0 then tnafWeightNatAux H M f (n / 3)
    else 1 + tnafWeightNatAux H M f (tStepPos H M n).2

def tnafTopNatAux (w H M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | f + 1, n =>
    if n % 3 == 0 then 1 + tnafTopNatAux w H M f (n / 3)
    else
      let q := (tStepPos H M n).2
      if q == 0 then 0 else w + tnafTopNatAux w H M f q

def tnafEncodeNatAux (w H M C : ℕ) (neg : Bool) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | _ + 1, _, 0 => []
  | f + 1, gap, n =>
    if n % 3 == 0 then tnafEncodeNatAux w H M C neg f (gap + 1) (n / 3)
    else
      let s := tStepPos H M n
      let e := if neg then M + 1 - s.1 else s.1
      (min gap C, e) :: tnafEncodeNatAux w H M C neg f w s.2

def tnafEncodeNat (w H M C : ℕ) (neg : Bool) (n : ℕ) : ℕ × List (ℕ × ℕ) :=
  let s := tStepPos H M n
  let e := if neg then M + 1 - s.1 else s.1
  (e, tnafEncodeNatAux w H M C neg n w s.2)

theorem tnafWeightNatAux_eq (w : ℕ) :
    ∀ (f n : ℕ), tnafWeightNatAux (3 ^ w / 2) (3 ^ w) f n = tnafWeightAux w f (n : ℤ) := by
  intro f; induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro n
    cases n with
    | zero => rfl
    | succ m =>
      simp only [tnafWeightNatAux, tnafWeightAux, show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte]
      by_cases hd3 : (m + 1) % 3 = 0
      · have hd3z : ((m + 1 : ℕ) : ℤ) % 3 = 0 := by exact_mod_cast hd3
        simp only [show ((m + 1) % 3 == 0) = true by simp [hd3], hd3z, ↓reduceIte]
        exact ih ((m + 1) / 3)
      · have hcopz : ((m + 1 : ℕ) : ℤ) % 3 ≠ 0 := by omega
        simp only [show ((m + 1) % 3 == 0) = false by simp [hd3], Bool.false_eq_true, hcopz, ↓reduceIte]
        rw [ih, (tStepPos_spec w (m + 1)).2]

theorem tnafTopNatAux_eq (w : ℕ) :
    ∀ (f n : ℕ), tnafTopNatAux w (3 ^ w / 2) (3 ^ w) f n = tnafTopAux w f (n : ℤ) := by
  intro f; induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro n
    cases n with
    | zero => rfl
    | succ m =>
      simp only [tnafTopNatAux, tnafTopAux, show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte]
      by_cases hd3 : (m + 1) % 3 = 0
      · have hd3z : ((m + 1 : ℕ) : ℤ) % 3 = 0 := by exact_mod_cast hd3
        simp only [show ((m + 1) % 3 == 0) = true by simp [hd3], hd3z, ↓reduceIte]
        rw [ih ((m + 1) / 3)]; rfl
      · have hcopz : ((m + 1 : ℕ) : ℤ) % 3 ≠ 0 := by omega
        simp only [show ((m + 1) % 3 == 0) = false by simp [hd3], Bool.false_eq_true, hcopz, ↓reduceIte]
        have hq := (tStepPos_spec w (m + 1)).2
        by_cases hq0 : (tStepPos (3 ^ w / 2) (3 ^ w) (m + 1)).2 = 0
        · have hq0z : tquot w ((m + 1 : ℕ) : ℤ) = 0 := by rw [← hq, hq0]; rfl
          simp only [hq0, beq_self_eq_true, hq0z, ↓reduceIte]
        · have hqnz : tquot w ((m + 1 : ℕ) : ℤ) ≠ 0 := by rw [← hq]; omega
          simp only [show ((tStepPos (3 ^ w / 2) (3 ^ w) (m + 1)).2 == 0) = false by simp [hq0],
            Bool.false_eq_true, hqnz, ↓reduceIte]
          rw [ih, hq]

theorem tnafEncodeNatAux_eq (w C : ℕ) (neg : Bool) :
    ∀ (f gap n : ℕ),
      tnafEncodeNatAux w (3 ^ w / 2) (3 ^ w) C neg f gap n =
        (tnafEncodeAux w C f gap (snVal neg n)).map (fun p => (p.1, encTDig w p.2)) := by
  intro f; induction f with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro gap n
    cases n with
    | zero => cases neg <;> simp [tnafEncodeNatAux, snVal, tnafEncodeAux]
    | succ m =>
      have hne : snVal neg (m + 1) ≠ 0 := by cases neg <;> simp [snVal] <;> omega
      simp only [tnafEncodeNatAux, tnafEncodeAux, hne, ↓reduceIte]
      by_cases hd3 : (m + 1) % 3 = 0
      · have hd3z : snVal neg (m + 1) % 3 = 0 := by cases neg <;> simp [snVal] <;> omega
        have hdiv : snVal neg (m + 1) / 3 = snVal neg ((m + 1) / 3) := by
          cases neg
          · simp [snVal]
          · simp [snVal]; omega
        simp only [show ((m + 1) % 3 == 0) = true by simp [hd3], hd3z, ↓reduceIte]
        rw [ih (gap + 1) ((m + 1) / 3), hdiv]
      · have hcopz : snVal neg (m + 1) % 3 ≠ 0 := by cases neg <;> simp [snVal] <;> omega
        simp only [show ((m + 1) % 3 == 0) = false by simp [hd3], Bool.false_eq_true, hcopz, ↓reduceIte]
        obtain ⟨he1, hq1⟩ := tStepPos_spec w (m + 1)
        cases neg
        · simp only [Bool.false_eq_true, ↓reduceIte, snVal, List.map_cons]
          rw [he1, ih w, snVal]; simp only [Bool.false_eq_true, ↓reduceIte, hq1]
        · simp only [↓reduceIte, snVal, List.map_cons]
          obtain ⟨hd_neg, hq_neg⟩ := tdig_neg w ((m + 1 : ℕ) : ℤ)
          have he_neg : 3 ^ w + 1 - (tStepPos (3 ^ w / 2) (3 ^ w) (m + 1)).1 =
              encTDig w (tdig w (-((m + 1 : ℕ) : ℤ))) := by
            rw [hd_neg, encTDig_neg w (tdig_idempotent w ((m + 1 : ℕ) : ℤ)), he1]
          rw [he_neg, ih w, snVal]; simp only [↓reduceIte, hq1, hq_neg]

theorem tnafEncodeNat_eq (w C : ℕ) (neg : Bool) (n : ℕ) :
    tnafEncodeNat w (3 ^ w / 2) (3 ^ w) C neg n =
      (encTDig w (tnafEncode w C (snVal neg n)).1,
       (tnafEncode w C (snVal neg n)).2.map (fun p => (p.1, encTDig w p.2))) := by
  unfold tnafEncodeNat tnafEncode; dsimp only
  obtain ⟨he1, hq1⟩ := tStepPos_spec w n
  rw [snVal_natAbs]
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, snVal]
    rw [he1, tnafEncodeNatAux_eq w C false, snVal]; simp only [Bool.false_eq_true, ↓reduceIte, hq1]
  · simp only [↓reduceIte, snVal]
    obtain ⟨hd_neg, hq_neg⟩ := tdig_neg w (n : ℤ)
    have he_neg : 3 ^ w + 1 - (tStepPos (3 ^ w / 2) (3 ^ w) n).1 = encTDig w (tdig w (-(n : ℤ))) := by
      rw [hd_neg, encTDig_neg w (tdig_idempotent w (n : ℤ)), he1]
    rw [he_neg, tnafEncodeNatAux_eq w C true, snVal]; simp only [↓reduceIte, hq1, hq_neg]

/-- Single-pass early-exit positive `3`-coprime `t`-NAF key evaluator (`none` iff `tnafWeight w n > W`),
with O(1) `maxExtra == 0` early abort and O(1) `maxExtra == 1` (`n ≤ H`) final-digit check! -/
def tKeyPosRest (w H M C : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, acc, _, _ => some acc
  | _ + 1, _, acc, _, 0 => some acc
  | f + 1, maxExtra, acc, gap, n =>
    if maxExtra == 0 then none
    else if n % 3 == 0 then tKeyPosRest w H M C f maxExtra acc (gap + 1) (n / 3)
    else if maxExtra == 1 then
      if n ≤ H then some (keyTStep w C acc (min gap C) (H + 1 + n)) else none
    else
      let s := tStepPos H M n
      tKeyPosRest w H M C f (maxExtra - 1) (keyTStep w C acc (min gap C) s.1) w s.2

def tKeyPosCop3 (w H M C W n : ℕ) : Option ℕ :=
  let s := tStepPos H M n
  tKeyPosRest w H M C n (W - 1) s.1 w s.2

private theorem tKeyPosRest_eq {w : ℕ} (hw : 2 ≤ w) (C : ℕ) :
    ∀ (f maxExtra acc gap n : ℕ),
      n ≤ f →
      tnafWeightAux w f (n : ℤ) ≤ maxExtra →
      tKeyPosRest w (3 ^ w / 2) (3 ^ w) C f maxExtra acc gap n =
        some ((tnafEncodeAux w C f gap (n : ℤ)).foldl (fun a p => keyTStep w C a p.1 (encTDig w p.2)) acc) := by
  intro f; induction f with
  | zero =>
    intro _ _ _ n hnf _
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | succ f ih =>
    intro maxExtra acc gap n hnf hwt
    cases n with
    | zero => simp [tKeyPosRest, tnafEncodeAux]
    | succ m =>
      have hwt_pos : 1 ≤ tnafWeight w ((m + 1 : ℕ) : ℤ) := tnafWeight_pos hw (by omega)
      have hwt_eq : tnafWeightAux w (f + 1) ((m + 1 : ℕ) : ℤ) = tnafWeight w ((m + 1 : ℕ) : ℤ) :=
        tnafWeightAux_eq hw (by omega) (by omega)
      have hwt_full : tnafWeight w ((m + 1 : ℕ) : ℤ) ≤ maxExtra := by rwa [← hwt_eq]
      have hmax_ne : maxExtra ≠ 0 := by omega
      simp only [tKeyPosRest, show (maxExtra == 0) = false by simp [hmax_ne], Bool.false_eq_true, ↓reduceIte]
      simp only [tnafEncodeAux, show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte]
      simp only [tnafWeightAux, show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte] at hwt
      by_cases hd3 : (m + 1) % 3 = 0
      · have hd3z : ((m + 1 : ℕ) : ℤ) % 3 = 0 := by exact_mod_cast hd3
        have hdiv : ((m + 1 : ℕ) : ℤ) / 3 = (((m + 1) / 3 : ℕ) : ℤ) := by exact_mod_cast (Int.natCast_ediv (m + 1) 3).symm
        simp only [show ((m + 1) % 3 == 0) = true by simp [hd3], hd3z, hdiv, ↓reduceIte] at hwt ⊢
        exact ih maxExtra acc (gap + 1) ((m + 1) / 3) (by omega) hwt
      · have hcopz : ((m + 1 : ℕ) : ℤ) % 3 ≠ 0 := by omega
        simp only [show ((m + 1) % 3 == 0) = false by simp [hd3], Bool.false_eq_true, hcopz, ↓reduceIte] at hwt ⊢
        obtain ⟨he1, hq1⟩ := tStepPos_spec w (m + 1)
        have hqlt : (tStepPos (3 ^ w / 2) (3 ^ w) (m + 1)).2 < m + 1 := by
          have := tquot_natAbs_lt hw (by omega : ((m + 1 : ℕ) : ℤ) ≠ 0)
          rw [← hq1] at this; exact_mod_cast this
        by_cases hmax1 : maxExtra = 1
        · subst hmax1
          have hwt_q0 : tnafWeight w (tquot w ((m + 1 : ℕ) : ℤ)) = 0 := by
            have := tnafWeight_cop3 hw hcopz; omega
          have hq0 : tquot w ((m + 1 : ℕ) : ℤ) = 0 := by
            by_contra hqne; have := tnafWeight_pos hw hqne; omega
          have hm_le : m + 1 ≤ 3 ^ w / 2 := by
            have hEq := tdig_add_mul_tquot w ((m + 1 : ℕ) : ℤ)
            rw [hq0, mul_zero, add_zero] at hEq
            have hhi := (tdig_bounds w ((m + 1 : ℕ) : ℤ)).2
            rw [hEq] at hhi; omega
          have he_val : encTDig w (tdig w ((m + 1 : ℕ) : ℤ)) = 3 ^ w / 2 + 1 + (m + 1) := by
            have hEq := tdig_add_mul_tquot w ((m + 1 : ℕ) : ℤ)
            rw [hq0, mul_zero, add_zero] at hEq
            rw [hEq]; unfold encTDig; omega
          have henc0 : tnafEncodeAux w C f w (tquot w ((m + 1 : ℕ) : ℤ)) = [] := by
            rw [hq0]; cases f <;> simp [tnafEncodeAux]
          simp only [beq_self_eq_true, hm_le, ↓reduceIte, List.foldl_cons, he_val, henc0, List.foldl_nil]
        · simp only [show (maxExtra == 1) = false by simp [hmax1], Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
          rw [← hq1] at hwt ⊢; rw [he1]
          exact ih (maxExtra - 1) _ w (tStepPos (3 ^ w / 2) (3 ^ w) (m + 1)).2 (by omega) (by omega)

theorem tKeyPosCop3_eq {w C W n : ℕ} (hw : 2 ≤ w) (hW : 1 ≤ W) (hcop : n % 3 ≠ 0)
    (hwt : tnafWeight w (n : ℤ) ≤ W) :
    tKeyPosCop3 w (3 ^ w / 2) (3 ^ w) C W n = some (keyT w C (tnafEncode w C (n : ℤ)).1 (tnafEncode w C (n : ℤ)).2) := by
  unfold tKeyPosCop3 keyT keyTNat tnafEncode; dsimp only
  obtain ⟨he1, hq1⟩ := tStepPos_spec w n
  have hne : (n : ℤ) ≠ 0 := by omega
  have hwt1 : tnafWeight w (tquot w (n : ℤ)) ≤ W - 1 := by
    have := tnafWeight_cop3 hw (by omega : (n : ℤ) % 3 ≠ 0); omega
  have hlt := tquot_natAbs_lt hw hne
  have hqle : (tStepPos (3 ^ w / 2) (3 ^ w) n).2 ≤ n := by
    rw [← hq1] at hlt; omega
  have hwt_aux : tnafWeightAux w n (((tStepPos (3 ^ w / 2) (3 ^ w) n).2 : ℕ) : ℤ) ≤ W - 1 := by
    rw [hq1, tnafWeightAux_eq hw (by omega) le_rfl]; exact hwt1
  have hres := tKeyPosRest_eq hw C n (W - 1) (tStepPos (3 ^ w / 2) (3 ^ w) n).1 w
    (tStepPos (3 ^ w / 2) (3 ^ w) n).2 hqle hwt_aux
  rw [hres, he1, hq1, List.foldl_map]; rfl

-- === Universal `t`-NAF Prefix-Weight Cutoff (`tnafPrefixCutAux`: `8.2×` Speedup on `tNAF_2`, `2.75×` on `tNAF_4`!) ===

/-- Pure-`ℕ` `rem`-th nonzero `t`-NAF digit cutoff position: returns `some (pos + w)` where `pos` is the
position of the `rem`-th nonzero `t`-NAF digit of `n`, or `none` if `tnafWeight w n < rem`. -/
def tnafPrefixCutAux (w H M : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | _ + 1, _, _, 0 => none
  | f + 1, pos, rem, n =>
    if n % 3 == 0 then tnafPrefixCutAux w H M f (pos + 1) rem (n / 3)
    else if rem ≤ 1 then some (pos + w)
    else tnafPrefixCutAux w H M f (pos + w) (rem - 1) (tStepPos H M n).2

private theorem tnafPrefixCutAux_ge (w H M : ℕ) :
    ∀ (f pos rem n cut : ℕ), tnafPrefixCutAux w H M f pos rem n = some cut → pos + w ≤ cut := by
  intro f; induction f with
  | zero => intro _ _ _ _ h; simp [tnafPrefixCutAux] at h
  | succ f ih =>
    intro pos rem n cut h
    cases n with
    | zero => simp [tnafPrefixCutAux] at h
    | succ m =>
      simp only [tnafPrefixCutAux] at h
      by_cases hd3 : (m + 1) % 3 = 0
      · simp only [show ((m + 1) % 3 == 0) = true by simp [hd3], ↓reduceIte] at h
        have := ih (pos + 1) rem ((m + 1) / 3) cut h; omega
      · simp only [show ((m + 1) % 3 == 0) = false by simp [hd3], Bool.false_eq_true, ↓reduceIte] at h
        by_cases hr1 : rem ≤ 1
        · simp only [hr1, ↓reduceIte, Option.some.injEq] at h; omega
        · simp only [hr1, ↓reduceIte] at h
          have := ih (pos + w) (rem - 1) (tStepPos H M (m + 1)).2 cut h; omega

private theorem tdig_tquot_of_dvd {w s' : ℕ} {x b : ℤ} (hdvd : (3 : ℤ) ^ (w + s') ∣ (x - b)) :
    tdig w x = tdig w b ∧ (3 : ℤ) ^ s' ∣ (tquot w x - tquot w b) := by
  obtain ⟨k, hk⟩ := hdvd
  have hxw : x = b + (3 : ℤ) ^ w * ((3 : ℤ) ^ s' * k) := by rw [pow_add] at hk; linarith
  have hmod : x % ((3 ^ w : ℕ) : ℤ) = b % ((3 ^ w : ℕ) : ℤ) := by
    rw [hxw]; push_cast; exact Int.add_mul_emod_self_left b ((3 : ℤ) ^ w) _
  have hdig : tdig w x = tdig w b := by dsimp only [tdig]; rw [hmod]
  refine ⟨hdig, ⟨k, ?_⟩⟩
  have hx1 := tdig_add_mul_tquot w x
  have hb1 := tdig_add_mul_tquot w b
  push_cast at hx1 hb1
  have h3pos : (0 : ℤ) < (3 : ℤ) ^ w := by positivity
  have hmul : (3 : ℤ) ^ w * (tquot w x - tquot w b) = (3 : ℤ) ^ w * ((3 : ℤ) ^ s' * k) := by
    rw [hdig] at hx1; linarith
  exact mul_left_cancel₀ (ne_of_gt h3pos) hmul

private theorem tquot_size_of_two_mul_gt {w s' : ℕ} {x : ℤ}
    (hsz : 3 ^ (w + s') < 2 * x.natAbs) :
    3 ^ s' < 2 * (tquot w x).natAbs := by
  have h3w_odd : 3 ^ w % 2 = 1 := by
    have : 3 ^ w % 2 = (3 % 2) ^ w % 2 := Nat.pow_mod 3 w 2
    simpa using this
  have h3s_odd : 3 ^ s' % 2 = 1 := by
    have : 3 ^ s' % 2 = (3 % 2) ^ s' % 2 := Nat.pow_mod 3 s' 2
    simpa using this
  have htd := tdig_bounds w x
  have htd_abs : 2 * (tdig w x).natAbs ≤ 3 ^ w - 1 := by omega
  have hdecomp := tdig_add_mul_tquot w x
  push_cast at hdecomp
  have htri : x.natAbs ≤ (tdig w x).natAbs + 3 ^ w * (tquot w x).natAbs := by
    have h1 : x.natAbs ≤ (tdig w x).natAbs + ((3 : ℤ) ^ w * tquot w x).natAbs := by
      simpa [hdecomp] using Int.natAbs_add_le (tdig w x) ((3 : ℤ) ^ w * tquot w x)
    have h2 : ((3 : ℤ) ^ w * tquot w x).natAbs = 3 ^ w * (tquot w x).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    omega
  rw [pow_add] at hsz
  by_contra hle
  have hle1 : 2 * (tquot w x).natAbs + 1 ≤ 3 ^ s' := by omega
  have hmul : 3 ^ w * (2 * (tquot w x).natAbs + 1) ≤ 3 ^ w * 3 ^ s' := Nat.mul_le_mul_left _ hle1
  rw [Nat.mul_add, mul_one] at hmul
  have h2x : 2 * x.natAbs ≤ 2 * (tdig w x).natAbs + 3 ^ w * (2 * (tquot w x).natAbs) := by
    have := Nat.mul_le_mul_left 2 htri
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (3 ^ w), Nat.mul_assoc] at this
    exact this
  omega

private theorem tquot_natAbs_eq_tStepPos (w : ℕ) (b : ℤ) :
    (tquot w b).natAbs = (tStepPos (3 ^ w / 2) (3 ^ w) b.natAbs).2 := by
  by_cases hb : 0 ≤ b
  · have hbn : ((b.natAbs : ℕ) : ℤ) = b := Int.natAbs_of_nonneg hb
    have hq := (tStepPos_spec w b.natAbs).2
    rw [hbn] at hq; omega
  · have hbn : ((b.natAbs : ℕ) : ℤ) = -b := by omega
    have hq := (tStepPos_spec w b.natAbs).2
    rw [hbn, (tdig_neg w b).2] at hq
    have : (tquot w b).natAbs = (-tquot w b).natAbs := (Int.natAbs_neg _).symm
    omega

/-- **Universal `t`-NAF Prefix-Weight Cutoff Theorem (`∀ w ≥ 2, ∀ rem ≥ 1`)**:
Whenever `3^s ∣ (x - b)` and `3^s < 2 * |x|` and `b` already has `rem` nonzero `t`-NAF digits strictly
below position `s` (`tnafPrefixCutAux w H M f pos rem |b| = some cut` with `cut ≤ pos + s`),
`x` MUST have **`rem + 1 ≤ tnafWeight w x`**! -/
theorem tnafPrefixCutAux_sound {w : ℕ} (hw : 2 ≤ w) :
    ∀ (f pos rem n cut : ℕ) (b x : ℤ) (s : ℕ),
      tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w) f pos rem n = some cut →
      1 ≤ rem →
      b.natAbs = n →
      cut ≤ pos + s →
      (3 : ℤ) ^ s ∣ (x - b) →
      3 ^ s < 2 * x.natAbs →
      rem + 1 ≤ tnafWeight w x := by
  intro f; induction f with
  | zero => intro _ _ _ _ _ _ _ h; simp [tnafPrefixCutAux] at h
  | succ f ih =>
    intro pos rem n cut b x s hcut hrem hbn hle hdvd hsz
    cases n with
    | zero => simp [tnafPrefixCutAux] at hcut
    | succ m =>
      have hge := tnafPrefixCutAux_ge w (3 ^ w / 2) (3 ^ w) (f + 1) pos rem (m + 1) cut hcut
      have hxne : x ≠ 0 := by
        have : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by decide)
        omega
      simp only [tnafPrefixCutAux] at hcut
      by_cases hd3 : (m + 1) % 3 = 0
      · simp only [show ((m + 1) % 3 == 0) = true by simp [hd3], ↓reduceIte] at hcut
        have hge1 := tnafPrefixCutAux_ge w (3 ^ w / 2) (3 ^ w) f (pos + 1) rem ((m + 1) / 3) cut hcut
        have hs1 : 1 ≤ s := by omega
        obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hs1
        rw [show 1 + s' = s' + 1 by omega] at hle hdvd hsz
        have hb3 : b % 3 = 0 := by omega
        obtain ⟨k, hk⟩ := hdvd
        rw [pow_succ', mul_assoc] at hk
        have hx3 : x % 3 = 0 := by omega
        have hdvd' : (3 : ℤ) ^ s' ∣ (x / 3 - b / 3) := by
          refine ⟨k, ?_⟩
          have : 3 * (x / 3 - b / 3) = 3 * ((3 : ℤ) ^ s' * k) := by omega
          omega
        have hbn' : (b / 3).natAbs = (m + 1) / 3 := by omega
        have hsz' : 3 ^ s' < 2 * (x / 3).natAbs := by
          have : 3 * (x / 3).natAbs = x.natAbs := by omega
          rw [pow_succ'] at hsz; omega
        rw [tnafWeight_div3 hw hx3]
        exact ih (pos + 1) rem ((m + 1) / 3) cut (b / 3) (x / 3) s' hcut hrem hbn' (by omega) hdvd' hsz'
      · simp only [show ((m + 1) % 3 == 0) = false by simp [hd3], Bool.false_eq_true, ↓reduceIte] at hcut
        have hws : w ≤ s := by omega
        obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hws
        obtain ⟨_, hdvd_q⟩ := tdig_tquot_of_dvd hdvd
        have hsz_q := tquot_size_of_two_mul_gt hsz
        have hxcop : x % 3 ≠ 0 := by
          obtain ⟨k, hk⟩ := hdvd
          have h3dvd : (3 : ℤ) ∣ (3 : ℤ) ^ (w + s') := by
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ w + s' by omega)
            rw [he, show 1 + e = e + 1 by omega, pow_succ']; exact dvd_mul_right 3 _
          obtain ⟨t, ht⟩ := h3dvd
          have : x - b = 3 * (t * k) := by rw [ht] at hk; linarith
          omega
        rw [tnafWeight_cop3 hw hxcop]
        by_cases hr1 : rem ≤ 1
        · have hqne : tquot w x ≠ 0 := by
            have : 1 ≤ 3 ^ s' := Nat.one_le_pow s' 3 (by decide)
            omega
          have := tnafWeight_pos hw hqne
          omega
        · simp only [hr1, ↓reduceIte] at hcut
          have hqn : (tquot w b).natAbs = (tStepPos (3 ^ w / 2) (3 ^ w) (m + 1)).2 := by
            rw [tquot_natAbs_eq_tStepPos, hbn]
          have hih := ih (pos + w) (rem - 1) (tStepPos (3 ^ w / 2) (3 ^ w) (m + 1)).2 cut
            (tquot w b) (tquot w x) s' hcut (by omega) hqn (by omega) hdvd_q hsz_q
          omega

-- === Pure-`ℕ` `3`-Coprime Digit Enumerators & Upper-Chunk Table Completeness ===

def tCheckCop3Dig (w : ℕ) (p : ℕ → Bool → ℕ → Bool) : Bool :=
  let H := 3 ^ w / 2
  checkRange 1 H fun k =>
    if k % 3 == 0 then true else p (H + 1 - k) true k && p (H + 1 + k) false k

theorem tCheckCop3Dig_sound (w : ℕ) {p : ℕ → Bool → ℕ → Bool}
    (h : tCheckCop3Dig w p = true) {d : ℤ} (hd : tdig w d = d) (hcop : d % 3 ≠ 0) :
    p (encTDig w d) (decide (d < 0)) d.natAbs = true := by
  unfold tCheckCop3Dig at h; dsimp only at h
  obtain ⟨hlo, hhi⟩ := tdig_bounds w d
  rw [hd] at hlo hhi
  have h1 := checkRange_sound h (g := d.natAbs) (by omega) (by omega)
  have hk3 : d.natAbs % 3 ≠ 0 := by omega
  simp only [show (d.natAbs % 3 == 0) = false by simp [hk3], Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
  by_cases hneg : d < 0
  · have he : 3 ^ w / 2 + 1 - d.natAbs = encTDig w d := by unfold encTDig; omega
    simpa [hneg, he] using h1.1
  · have he : 3 ^ w / 2 + 1 + d.natAbs = encTDig w d := by unfold encTDig; omega
    simpa [hneg, he] using h1.2

def tAllFromNat (w C : ℕ) (f : ℕ → List (ℕ × ℕ) → Bool → ℕ → ℕ → ℕ → Bool)
    (e₀ : ℕ) : ℕ → List (ℕ × ℕ) → Bool → ℕ → ℕ → ℕ → Bool
  | 0, revC, neg, mag, top, wt => f e₀ revC.reverse neg mag top wt
  | rem + 1, revC, neg, mag, top, wt =>
    f e₀ revC.reverse neg mag top wt &&
    checkRange w (C - 1) fun g =>
      let nt := top + g
      let pw := 3 ^ nt
      tCheckCop3Dig w fun e dneg dmag =>
        let nxt := snAdd neg mag dneg (dmag * pw)
        tAllFromNat w C f e₀ rem ((g, e) :: revC) nxt.1 nxt.2 nt (wt + 1)

private theorem tChunkVal_eq_add_zero (d₀ : ℤ) (c : List (ℕ × ℤ)) :
    tChunkVal d₀ c = d₀ + tChunkVal 0 c := by
  cases c with
  | nil => simp [tChunkVal]
  | cons p tl => rcases p with ⟨g, d₁⟩; simp [tChunkVal]

theorem tAllFromNat_sound (w C : ℕ)
    {f : ℕ → List (ℕ × ℕ) → Bool → ℕ → ℕ → ℕ → Bool} {e₀ : ℕ} :
    ∀ {rem : ℕ} (pref : List (ℕ × ℕ)) (suf : List (ℕ × ℤ)) (neg : Bool) (mag top wt : ℕ),
      tAllFromNat w C f e₀ rem pref neg mag top wt = true →
      suf.length ≤ rem →
      (∀ p ∈ suf, w ≤ p.1 ∧ p.1 < C ∧ tdig w p.2 = p.2 ∧ p.2 % 3 ≠ 0) →
      ∃ neg' mag',
        snVal neg' mag' = snVal neg mag + (3 : ℤ) ^ top * tChunkVal 0 suf ∧
        f e₀ (pref.reverse ++ suf.map fun p => (p.1, encTDig w p.2))
          neg' mag' (top + tChunkTop suf) (wt + suf.length) = true := by
  intro rem; induction rem with
  | zero =>
    intro pref suf neg mag top wt h hlen _
    cases suf with
    | nil => exact ⟨neg, mag, by simp [tChunkVal], by simpa [tAllFromNat, tChunkTop] using h⟩
    | cons _ _ => simp at hlen
  | succ rem ih =>
    intro pref suf neg mag top wt h hlen hsuf
    simp only [tAllFromNat, Bool.and_eq_true] at h
    cases suf with
    | nil => exact ⟨neg, mag, by simp [tChunkVal], by simpa [tChunkTop] using h.1⟩
    | cons p tl =>
      rcases p with ⟨g, d⟩
      have hp := hsuf (g, d) (List.mem_cons_self ..)
      have htl := fun q hq => hsuf q (List.mem_cons_of_mem _ hq)
      have h1 := checkRange_sound h.2 hp.1 (by omega)
      have h2 := tCheckCop3Dig_sound w h1 hp.2.2.1 hp.2.2.2
      set nxt := snAdd neg mag (decide (d < 0)) (d.natAbs * 3 ^ (top + g))
      obtain ⟨neg', mag', hval', hf'⟩ :=
        ih ((g, encTDig w d) :: pref) tl nxt.1 nxt.2 (top + g) (wt + 1) h2 (by simp at hlen; omega) htl
      have hd_sn : snVal (decide (d < 0)) (d.natAbs * 3 ^ (top + g)) = d * (3 : ℤ) ^ (top + g) := by
        by_cases hneg : d < 0
        · simp only [hneg, decide_true, snVal, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
          rw [← neg_mul, show -(d.natAbs : ℤ) = d by omega]; norm_num
        · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
          rw [show (d.natAbs : ℤ) = d by omega]; norm_num
      have hlist : ((g, encTDig w d) :: pref).reverse ++ tl.map (fun q => (q.1, encTDig w q.2)) =
          pref.reverse ++ ((g, d) :: tl).map (fun q => (q.1, encTDig w q.2)) := by
        simp [List.reverse_cons, List.append_assoc]
      have htop_eq : top + g + tChunkTop tl = top + tChunkTop ((g, d) :: tl) := by simp [tChunkTop]; omega
      have hlen_eq : wt + 1 + tl.length = wt + ((g, d) :: tl).length := by simp; omega
      have hval_eq : snVal neg' mag' = snVal neg mag + (3 : ℤ) ^ top * tChunkVal 0 ((g, d) :: tl) := by
        rw [hval', snAdd_val, hd_sn, tChunkVal, tChunkVal_eq_add_zero d tl, zero_add, pow_add]; ring
      exact ⟨neg', mag', hval_eq, by rwa [hlist, htop_eq, hlen_eq] at hf'⟩

/-- Fast early-exit upper-table completeness checker for backward multiplier `2^v`! -/
def tCheckUpInNat (w W C v : ℕ) (upReg upTop : TUpBst)
    (e₀ : ℕ) (c : List (ℕ × ℕ)) (neg : Bool) (mag top wt : ℕ) : Bool :=
  let M := 3 ^ w
  let H := M / 2
  let umag := 2 ^ v * mag
  if !tWeightLeAux H M umag (W - 1) umag then true
  else
    let outW := tnafWeightNatAux H M umag umag
    let enc := tnafEncodeNat w H M C neg umag
    let e : TUpEntry := ⟨e₀, c, top, wt, outW, tnafTopNatAux w H M umag umag, enc.1, enc.2⟩
    let k := keyTNat w C e₀ c
    let lastPos := match c.getLast? with | none => decide (H + 1 < e₀) | some p => decide (H + 1 < p.2)
    upReg.has k e && (if lastPos then upTop.has k e else true)

def tAllUpOkNat (w W C v : ℕ) (upReg upTop : TUpBst) : Bool :=
  tCheckCop3Dig w fun e₀ neg mag =>
    tAllFromNat w C (tCheckUpInNat w W C v upReg upTop) e₀ (W - 2) [] neg mag 0 1

theorem t_has_upEntry {w W C v : ℕ} (hw : 2 ≤ w) (hW : 2 ≤ W)
    {upReg upTop : TUpBst} (hok : tAllUpOkNat w W C v upReg upTop = true)
    {d₀ : ℤ} {c : List (ℕ × ℤ)}
    (hd₀ : tdig w d₀ = d₀) (hd₀cop : d₀ % 3 ≠ 0)
    (hc : ∀ p ∈ c, w ≤ p.1 ∧ p.1 < C ∧ tdig w p.2 = p.2 ∧ p.2 % 3 ≠ 0)
    (hwt : c.length + 1 ≤ W - 1)
    (hout : tnafWeight w ((2 : ℤ) ^ v * tChunkVal d₀ c) ≤ W - 1) :
    let U := (2 : ℤ) ^ v * tChunkVal d₀ c
    let enc := tnafEncode w C U
    let e : TUpEntry := ⟨encTDig w d₀, c.map (fun p => (p.1, encTDig w p.2)),
      tChunkTop c, c.length + 1, tnafWeight w U, tnafTop w U,
      encTDig w enc.1, enc.2.map (fun p => (p.1, encTDig w p.2))⟩
    upReg.has (keyT w C d₀ c) e = true ∧
    (0 < (match c.getLast? with | none => d₀ | some p => p.2) → upTop.has (keyT w C d₀ c) e = true) := by
  have h1 := tCheckCop3Dig_sound w hok hd₀ hd₀cop
  obtain ⟨neg', mag', hval', h2⟩ := tAllFromNat_sound w C [] c (decide (d₀ < 0)) d₀.natAbs 0 1 h1 (by omega) hc
  have hd0_sn : snVal (decide (d₀ < 0)) d₀.natAbs = d₀ := by
    by_cases hneg : d₀ < 0
    · simp only [hneg, decide_true, snVal, ↓reduceIte]; omega
    · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte]; omega
  have hval_eq : snVal neg' mag' = tChunkVal d₀ c := by
    rw [hval', hd0_sn, pow_zero, one_mul, ← tChunkVal_eq_add_zero]
  have hU_eq : snVal neg' (2 ^ v * mag') = (2 : ℤ) ^ v * tChunkVal d₀ c := by
    rw [← hval_eq]; cases neg' <;> simp [snVal]
  have hUnat : ((2 : ℤ) ^ v * tChunkVal d₀ c).natAbs = 2 ^ v * mag' := by rw [← hU_eq, snVal_natAbs]
  simp only [List.reverse_nil, List.nil_append, zero_add] at h2
  rw [show 1 + c.length = c.length + 1 by omega] at h2
  unfold tCheckUpInNat at h2; dsimp only at h2
  have hw_eq : tnafWeightNatAux (3 ^ w / 2) (3 ^ w) (2 ^ v * mag') (2 ^ v * mag') =
      tnafWeight w ((2 : ℤ) ^ v * tChunkVal d₀ c) := by
    rw [tnafWeightNatAux_eq w, ← hUnat]
    have : tnafWeight w ((2 : ℤ) ^ v * tChunkVal d₀ c) =
        tnafWeight w (((((2 : ℤ) ^ v * tChunkVal d₀ c).natAbs : ℕ) : ℤ)) := by
      rw [← hU_eq, snVal_natAbs]; cases neg' <;> simp [snVal, tnafWeight_neg hw]
    rw [this]; rfl
  have hle_eq : tWeightLeAux (3 ^ w / 2) (3 ^ w) (2 ^ v * mag') (W - 1) (2 ^ v * mag') = true := by
    rw [tWeightLeAux_eq hw, decide_eq_true_eq]
    have : tnafWeightAux w (2 ^ v * mag') ((2 ^ v * mag' : ℕ) : ℤ) = tnafWeight w ((2 : ℤ) ^ v * tChunkVal d₀ c) := by
      rw [← tnafWeightNatAux_eq w, hw_eq]
    rw [this]; exact hout
  have ht_eq : tnafTopNatAux w (3 ^ w / 2) (3 ^ w) (2 ^ v * mag') (2 ^ v * mag') =
      tnafTop w ((2 : ℤ) ^ v * tChunkVal d₀ c) := by
    rw [tnafTopNatAux_eq w, ← hUnat]
    have : tnafTop w ((2 : ℤ) ^ v * tChunkVal d₀ c) =
        tnafTop w (((((2 : ℤ) ^ v * tChunkVal d₀ c).natAbs : ℕ) : ℤ)) := by
      rw [← hU_eq, snVal_natAbs]; cases neg' <;> simp [snVal, tnafTop_neg hw]
    rw [this]; rfl
  have he_eq : tnafEncodeNat w (3 ^ w / 2) (3 ^ w) C neg' (2 ^ v * mag') =
      (encTDig w (tnafEncode w C ((2 : ℤ) ^ v * tChunkVal d₀ c)).1,
       (tnafEncode w C ((2 : ℤ) ^ v * tChunkVal d₀ c)).2.map (fun p => (p.1, encTDig w p.2))) := by
    rw [tnafEncodeNat_eq w C neg', hU_eq]
  rw [hle_eq, hw_eq, ht_eq, he_eq, keyTNat_eq_keyT] at h2
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h2
  refine ⟨h2.1, fun hpos => ?_⟩
  have hlp : (match (c.map fun p => (p.1, encTDig w p.2)).getLast? with
      | none => decide (3 ^ w / 2 + 1 < encTDig w d₀)
      | some p => decide (3 ^ w / 2 + 1 < p.2)) = true := by
    rw [List.getLast?_map]
    cases hgl : c.getLast? with
    | none =>
      rw [hgl] at hpos; dsimp only at hpos
      simp only [Option.map_none, decide_eq_true_eq]
      exact (encTDig_pos_iff w hd₀).mpr hpos
    | some p =>
      rw [hgl] at hpos; dsimp only at hpos
      have hp := hc p (List.mem_of_getLast? hgl)
      simp only [Option.map_some, decide_eq_true_eq]
      exact (encTDig_pos_iff w hp.2.2.1).mpr hpos
  have h2r := h2.2
  rw [hlp] at h2r
  simpa using h2r

private theorem tnaf_exp_add_helper {basePos prevOutTop prevTop gr prevShift w C : ℕ}
    (hgr : C ≤ gr) (h2 : prevShift + prevOutTop + w ≤ prevTop + C) :
    basePos + prevOutTop + (prevTop + gr - prevShift - prevOutTop) =
      basePos + (prevTop + gr - prevShift) := by omega

private theorem tnaf_top_gap_helper {basePos prevOutTop prevTop gr prevShift w C : ℕ}
    (hgr : C ≤ gr) (h2 : prevShift + prevOutTop + w ≤ prevTop + C) :
    (basePos + prevOutTop) + w ≤ basePos + (prevTop + gr - prevShift) := by omega

/-- **100% Pure-`ℕ` Key-Accumulating Weight-Pruned Recursive Backward `t`-NAF Multi-Chunk Checker**! -/
def checkTnafChunksNat (w W C : ℕ) (tree : RankBst) (upReg upTop : TUpBst)
    (srcKey srcW outKey outW prevTop prevShift prevOutTop : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    let stride := (C - w + 1) * (3 ^ w + 1)
    let okFinish := upTop.allLt (stride ^ (W - srcW)) fun u =>
      if W < srcW + u.w || W < outW + u.outW then true
      else
        let glo := min C (C + prevTop - (prevShift + prevOutTop))
        let rSrc := tree.get (keyTAppend w C (keyTStep w C srcKey C u.e0) u.rest)
        checkRange glo C fun ng =>
          decide (tree.get (keyTAppend w C (keyTStep w C outKey ng u.outE0) u.outRest) < rSrc)
    let okCont :=
      if fuel == 0 || W < srcW + 2 || W < outW + 2 then true
      else upReg.allLt (stride ^ (W - srcW - 1)) fun u =>
        if W < srcW + u.w + 1 || W < outW + u.outW + 1 then true
        else
          let glo := min C (C + prevTop - (prevShift + prevOutTop))
          let nSrcKey := keyTAppend w C (keyTStep w C srcKey C u.e0) u.rest
          checkRange glo C fun ng =>
            let nOutKey := keyTAppend w C (keyTStep w C outKey ng u.outE0) u.outRest
            checkTnafChunksNat w W C tree upReg upTop
              nSrcKey (srcW + u.w) nOutKey (outW + u.outW) u.top 0 u.outTop fuel
    okFinish && okCont

private theorem checkTnafChunksNat_leaf (w W C : ℕ) (tree : RankBst)
    (srcKey srcW outKey outW prevTop prevShift prevOutTop fuel : ℕ) :
    checkTnafChunksNat w W C tree .leaf .leaf srcKey srcW outKey outW prevTop prevShift prevOutTop fuel = true := by
  cases fuel <;> simp [checkTnafChunksNat, TUpBst.allLt]

theorem checkTnafChunksNat_sound {w W C v : ℕ} (hw : 2 ≤ w) (hW : 2 ≤ W) (hC : 2 * w ≤ C)
    (hv : 2 ^ v < 3 ^ (C + 1 - 2 * w))
    {tree : RankBst} {upReg upTop : TUpBst}
    (hup : tAllUpOkNat w W C v upReg upTop = true) :
    ∀ {fuel : ℕ} {srcD0 outD0 d₁ : ℤ} {srcRest outRest rest : List (ℕ × ℤ)}
      {basePos prevTop prevShift prevOutTop gr : ℕ} {srcW outW : ℕ} {U_prev y : ℤ},
      checkTnafChunksNat w W C tree upReg upTop
        (keyT w C srcD0 srcRest) srcW (keyT w C outD0 outRest) outW
        prevTop prevShift prevOutTop fuel = true →
      TRealizes w C d₁ rest y →
      0 < y →
      srcW = srcRest.length + 1 →
      outW = outRest.length + 1 →
      1 ≤ srcW → 1 ≤ outW →
      srcW + (rest.length + 1) ≤ W →
      outW + tnafWeight w ((2 : ℤ) ^ v * y) ≤ W →
      rest.length + 1 ≤ fuel →
      gr ≥ C →
      prevShift ≤ prevTop + 1 →
      prevShift + prevOutTop + w ≤ prevTop + C →
      U_prev ≠ 0 →
      tnafTop w U_prev = basePos + prevOutTop →
      TRealizes w C outD0 outRest U_prev →
      ∃ outD0' outRest',
        TRealizes w C outD0' outRest'
          (U_prev + (3 : ℤ) ^ (basePos + (prevTop + gr - prevShift)) * ((2 : ℤ) ^ v * y)) ∧
        tree.get (keyT w C outD0' outRest') < tree.get (keyT w C srcD0 (srcRest ++ (C, d₁) :: rest)) := by
  have hCw : w ≤ C := by omega
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrf; omega
  | succ fuel ih =>
    intro srcD0 outD0 d₁ srcRest outRest rest basePos prevTop prevShift prevOutTop gr srcW outW U_prev y
      hck hy hy_pos hsrcW houtW hsrcW1 houtW1 htotW houtTotW hrf hgrC hsh_le hslack hUp_ne hUp_top hUp_r
    obtain ⟨hyne, hycop, _, hywt, hd₁, hd₁cop, hrest_p⟩ := tRealizes_props hw hCw hy
    have hsp := tSplitFirst_spec hrest_p
    simp only [checkTnafChunksNat, Bool.and_eq_true] at hck
    cases hsplit : (tSplitFirst C rest).2 with
    | none =>
      rw [hsplit] at hsp
      set c := (tSplitFirst C rest).1
      have hr_eq : rest = c := hsp.2
      rw [hr_eq] at hy htotW
      have hy_eq : y = tChunkVal d₁ c := tRealizes_no_cap (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.1⟩) hy
      have hlast_pos : 0 < (match c.getLast? with | none => d₁ | some p => p.2) := tRealizes_last_pos hw hCw hy hy_pos
      have hu_has := (t_has_upEntry hw hW hup hd₁ hd₁cop hsp.1 (by omega) (by rw [← hy_eq]; omega)).2 hlast_pos
      have hk_lt : keyT w C d₁ c < ((C - w + 1) * (3 ^ w + 1)) ^ (W - srcW) :=
        lt_of_lt_of_le (keyT_lt_stride_pow hCw hd₁ (fun p hp => ⟨(hsp.1 p hp).1, le_of_lt (hsp.1 p hp).2.1, (hsp.1 p hp).2.2.1⟩))
          (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.succ_pos _)) (by omega))
      have hfin := TUpBst.allLt_of_has hck.1 hu_has hk_lt
      simp only [show ¬ W < srcW + (c.length + 1) by omega,
        show ¬ W < outW + tnafWeight w ((2 : ℤ) ^ v * tChunkVal d₁ c) by rw [← hy_eq]; omega,
        decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hfin
      set U := (2 : ℤ) ^ v * y
      have hUcop : U % 3 ≠ 0 := two_pow_mul_cop3 hycop v
      have hgap_ge : w ≤ prevTop + gr - prevShift - prevOutTop := by omega
      have hgap_lo : min C (C + prevTop - (prevShift + prevOutTop)) ≤
          min (prevTop + gr - prevShift - prevOutTop) C :=
        Nat.le_min.mpr ⟨by omega, Nat.min_le_left _ _⟩
      have hrank := checkRange_sound hfin hgap_lo (Nat.min_le_right _ _)
      rw [decide_eq_true_eq, ← hy_eq, keyTAppend_step_keyT, keyTAppend_step_keyT] at hrank
      have henc_r := tnafEncode_sound (C := C) hw hUcop
      have hcat := tRealizes_concat hw hCw hUp_r henc_r hgap_ge
      have hexp : tnafTop w U_prev + (prevTop + gr - prevShift - prevOutTop) =
          basePos + (prevTop + gr - prevShift) :=
        hUp_top ▸ tnaf_exp_add_helper hgrC hslack
      rw [hexp] at hcat
      refine ⟨outD0, _, hcat, ?_⟩
      rw [hr_eq]; exact hrank
    | some dr =>
      rcases dr with ⟨d₂, rest2⟩
      rw [hsplit] at hsp
      set c := (tSplitFirst C rest).1
      obtain ⟨hr_eq, hd₂, hd₂cop, hrest2_p⟩ := hsp.2
      rw [hr_eq] at hy htotW hrf
      obtain ⟨hUne, hUcop, hUtop, gr2, hgr2C, z, hz, hzne, h2zcop, h2y_eq, h2y_wt⟩ :=
        tnaf_bwd_mul_carry_isolation hw hC hv (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.1⟩) hy
      set A := tChunkVal d₁ c
      set t := tChunkTop c
      set U := (2 : ℤ) ^ v * A
      have hz_pos : 0 < z := by
        have hA_lt : A.natAbs < 3 ^ (t + gr2) := by
          have h2 := tnaf_two_mul_natAbs_lt hw A
          have hAt := (tChunkVal_props hw hd₁ hd₁cop (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.2⟩)).2.2
          change tnafTop w A = t at hAt
          rw [hAt] at h2
          have hpow : 3 ^ (t + w) ≤ 3 ^ (t + gr2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hA_lt_z : (A.natAbs : ℤ) < (3 : ℤ) ^ (t + gr2) := by exact_mod_cast hA_lt
        have hy_sp : y = A + (3 : ℤ) ^ (t + gr2) * z := by
          apply mul_left_cancel₀ (show (2 : ℤ) ^ v ≠ 0 by positivity)
          calc (2 : ℤ) ^ v * y = U + (3 : ℤ) ^ (t + gr2) * ((2 : ℤ) ^ v * z) := h2y_eq
            _ = (2 : ℤ) ^ v * (A + (3 : ℤ) ^ (t + gr2) * z) := by dsimp only [U]; ring
        by_contra hzle
        have hzle1 : z ≤ -1 := by omega
        have hpow_pos : (0 : ℤ) < (3 : ℤ) ^ (t + gr2) := by positivity
        have : (3 : ℤ) ^ (t + gr2) * z ≤ -((3 : ℤ) ^ (t + gr2)) := by
          have h1 := Int.mul_le_mul_of_nonneg_left hzle1 (le_of_lt hpow_pos); linarith
        omega
      have h2zne : (2 : ℤ) ^ v * z ≠ 0 := mul_ne_zero (by positivity) hzne
      have hwt_2z : 1 ≤ tnafWeight w ((2 : ℤ) ^ v * z) := tnafWeight_pos hw h2zne
      have hwt_U : 1 ≤ tnafWeight w U := tnafWeight_pos hw hUne
      have hlen_c : c.length + 1 + (rest2.length + 1) = (c ++ (C, d₂) :: rest2).length + 1 := by simp; omega
      have hnot_skip : ((fuel == 0) || decide (W < srcW + 2) || decide (W < outW + 2)) = false := by
        simp [show fuel ≠ 0 by simp at hrf; omega,
              show ¬ W < srcW + 2 by omega,
              show ¬ W < outW + 2 by rw [h2y_wt] at houtTotW; omega]
      have hcont := hck.2
      simp only [hnot_skip, Bool.false_eq_true, ↓reduceIte] at hcont
      have hU_wt_le : tnafWeight w U ≤ W - 1 := by rw [h2y_wt] at houtTotW; omega
      have hu_has := (t_has_upEntry hw hW hup hd₁ hd₁cop hsp.1 (by omega) hU_wt_le).1
      have hk_lt : keyT w C d₁ c < ((C - w + 1) * (3 ^ w + 1)) ^ (W - srcW - 1) :=
        lt_of_lt_of_le (keyT_lt_stride_pow hCw hd₁ (fun p hp => ⟨(hsp.1 p hp).1, le_of_lt (hsp.1 p hp).2.1, (hsp.1 p hp).2.2.1⟩))
          (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.succ_pos _)) (by omega))
      have hcu := TUpBst.allLt_of_has hcont hu_has hk_lt
      have hnot_w1 : ¬ W < srcW + (c.length + 1) + 1 := by omega
      have hnot_w2 : ¬ W < outW + tnafWeight w ((2 : ℤ) ^ v * tChunkVal d₁ c) + 1 := by
        change ¬ W < outW + tnafWeight w U + 1; rw [h2y_wt] at houtTotW; omega
      simp only [hnot_w1, hnot_w2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcu
      have hgap_ge : w ≤ prevTop + gr - prevShift - prevOutTop := by omega
      have hgap_lo : min C (C + prevTop - (prevShift + prevOutTop)) ≤
          min (prevTop + gr - prevShift - prevOutTop) C :=
        Nat.le_min.mpr ⟨by omega, Nat.min_le_left _ _⟩
      have hnext := checkRange_sound hcu hgap_lo (Nat.min_le_right _ _)
      rw [keyTAppend_step_keyT, keyTAppend_step_keyT] at hnext
      set K := basePos + (prevTop + gr - prevShift)
      set U_new : ℤ := U_prev + (3 : ℤ) ^ K * U
      have htop_gap : tnafTop w U_prev + w ≤ K := hUp_top ▸ tnaf_top_gap_helper hgrC hslack
      obtain ⟨hUnew_ne, _, hUnew_top⟩ := tnaf_isolation hw hUp_ne hUne htop_gap
      have henc_U := tnafEncode_sound (C := C) hw hUcop
      have hUnew_r := tRealizes_concat hw hCw hUp_r henc_U hgap_ge
      have henc_U_len : (tnafEncode w C U).2.length + 1 = tnafWeight w U :=
        (tRealizes_props hw hCw henc_U).2.2.2.1.symm
      have hexp : tnafTop w U_prev + (prevTop + gr - prevShift - prevOutTop) = K :=
        hUp_top ▸ tnaf_exp_add_helper hgrC hslack
      rw [hexp] at hUnew_r
      have htot_eq : U_prev + (3 : ℤ) ^ K * ((2 : ℤ) ^ v * y) =
          U_new + (3 : ℤ) ^ (K + (t + gr2 - 0)) * ((2 : ℤ) ^ v * z) := by
        rw [h2y_eq, Nat.sub_zero, pow_add]; dsimp only [U_new]; ring
      have hsrcW_new : srcW + (c.length + 1) = (srcRest ++ (C, d₁) :: c).length + 1 := by simp [hsrcW]; omega
      have houtW_new : outW + tnafWeight w U =
          (outRest ++ (min (prevTop + gr - prevShift - prevOutTop) C, (tnafEncode w C U).1) :: (tnafEncode w C U).2).length + 1 := by
        simp [houtW, ← henc_U_len]; omega
      have hrem_tot : srcW + (c.length + 1) + (rest2.length + 1) ≤ W := by omega
      have hrem_out : outW + tnafWeight w U + tnafWeight w ((2 : ℤ) ^ v * z) ≤ W := by rw [h2y_wt] at houtTotW; omega
      have hrem_fuel : rest2.length + 1 ≤ fuel := by simp at hrf; omega
      obtain ⟨outD0', outRest', hreal', hrank'⟩ :=
        ih (basePos := K) (prevTop := t) (prevShift := 0) (prevOutTop := tnafTop w U) (gr := gr2)
          hnext hz hz_pos
          hsrcW_new houtW_new (by omega) (by omega)
          hrem_tot hrem_out hrem_fuel
          hgr2C (Nat.zero_le _) (by omega) hUnew_ne hUnew_top hUnew_r
      refine ⟨outD0', outRest', ?_, ?_⟩
      · rwa [htot_eq]
      · rw [hr_eq]; simpa [List.append_assoc] using hrank'

/-- Pure-`ℕ` key-accumulating prefix-chunk enumerator (enumerates all bottom prefixes up to `rem` extra digits). -/
def tAllPrefNat (w C : ℕ) (f : ℕ → Bool → Bool → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → Bool → Bool → ℕ → ℕ → ℕ → Bool
  | 0, curKey, lastPos, neg, mag, top, wt => f curKey lastPos neg mag top wt
  | rem + 1, curKey, lastPos, neg, mag, top, wt =>
    f curKey lastPos neg mag top wt &&
    checkRange w (C - 1) fun g =>
      let nt := top + g
      let pw := 3 ^ nt
      tCheckCop3Dig w fun e dneg dmag =>
        let nxt := snAdd neg mag dneg (dmag * pw)
        tAllPrefNat w C f rem (keyTStep w C curKey g e) (!dneg) nxt.1 nxt.2 nt (wt + 1)

theorem tAllPrefNat_sound (w C : ℕ)
    {f : ℕ → Bool → Bool → ℕ → ℕ → ℕ → Bool} :
    ∀ {rem : ℕ} (curKey : ℕ) (lastPos : Bool) (suf : List (ℕ × ℤ)) (neg : Bool) (mag top wt : ℕ),
      tAllPrefNat w C f rem curKey lastPos neg mag top wt = true →
      suf.length ≤ rem →
      (∀ p ∈ suf, w ≤ p.1 ∧ p.1 < C ∧ tdig w p.2 = p.2 ∧ p.2 % 3 ≠ 0) →
      ∃ neg' mag',
        snVal neg' mag' = snVal neg mag + (3 : ℤ) ^ top * tChunkVal 0 suf ∧
        f (keyTAppend w C curKey (suf.map fun p => (p.1, encTDig w p.2)))
          (match suf.getLast? with | none => lastPos | some p => decide (0 < p.2))
          neg' mag' (top + tChunkTop suf) (wt + suf.length) = true := by
  intro rem; induction rem with
  | zero =>
    intro curKey lastPos suf neg mag top wt h hlen _
    cases suf with
    | nil => exact ⟨neg, mag, by simp [tChunkVal], by simpa [tAllPrefNat, tChunkTop, keyTAppend] using h⟩
    | cons _ _ => simp at hlen
  | succ rem ih =>
    intro curKey lastPos suf neg mag top wt h hlen hsuf
    simp only [tAllPrefNat, Bool.and_eq_true] at h
    cases suf with
    | nil => exact ⟨neg, mag, by simp [tChunkVal], by simpa [tChunkTop, keyTAppend] using h.1⟩
    | cons p tl =>
      rcases p with ⟨g, d⟩
      have hp := hsuf (g, d) (List.mem_cons_self ..)
      have htl := fun q hq => hsuf q (List.mem_cons_of_mem _ hq)
      have h1 := checkRange_sound h.2 hp.1 (by omega)
      have h2 := tCheckCop3Dig_sound w h1 hp.2.2.1 hp.2.2.2
      set nxt := snAdd neg mag (decide (d < 0)) (d.natAbs * 3 ^ (top + g))
      obtain ⟨neg', mag', hval', hf'⟩ :=
        ih (keyTStep w C curKey g (encTDig w d)) (!decide (d < 0)) tl nxt.1 nxt.2 (top + g) (wt + 1)
          h2 (by simp at hlen; omega) htl
      have hd_sn : snVal (decide (d < 0)) (d.natAbs * 3 ^ (top + g)) = d * (3 : ℤ) ^ (top + g) := by
        by_cases hneg : d < 0
        · simp only [hneg, decide_true, snVal, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
          rw [← neg_mul, show -(d.natAbs : ℤ) = d by omega]; norm_num
        · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
          rw [show (d.natAbs : ℤ) = d by omega]; norm_num
      have hval_eq : snVal neg' mag' = snVal neg mag + (3 : ℤ) ^ top * tChunkVal 0 ((g, d) :: tl) := by
        rw [hval', snAdd_val, hd_sn, tChunkVal, tChunkVal_eq_add_zero d tl, zero_add, pow_add]; ring
      have hlast_eq : (match tl.getLast? with | none => !decide (d < 0) | some q => decide (0 < q.2)) =
          (match ((g, d) :: tl).getLast? with | none => lastPos | some q => decide (0 < q.2)) := by
        cases tl with
        | nil =>
          have hdne : d ≠ 0 := by intro h0; rw [h0] at hp; exact hp.2.2.2 (by simp)
          simp only [List.getLast?_nil, List.getLast?_singleton]
          by_cases hneg : d < 0
          · simp [hneg, show ¬ 0 < d by omega]
          · simp [hneg, show 0 < d by omega]
        | cons _ _ => rfl
      have htop_eq : top + g + tChunkTop tl = top + tChunkTop ((g, d) :: tl) := by simp [tChunkTop]; omega
      have hlen_eq : wt + 1 + tl.length = wt + ((g, d) :: tl).length := by simp; omega
      exact ⟨neg', mag', hval_eq, by simpa [keyTAppend, hlast_eq, htop_eq, hlen_eq] using hf'⟩

private theorem tChunkVal_append_singleton (d₀ : ℤ) (pref : List (ℕ × ℤ)) (g : ℕ) (d : ℤ) :
    tChunkVal d₀ (pref ++ [(g, d)]) = tChunkVal d₀ pref + (3 : ℤ) ^ (tChunkTop pref + g) * d := by
  induction pref generalizing d₀ with
  | nil => simp [tChunkVal, tChunkTop]
  | cons p tl ih =>
    rcases p with ⟨g₁, d₁⟩
    simp only [List.cons_append, tChunkVal, tChunkTop, ih, pow_add]; ring

private theorem keyT_append_singleton (w C : ℕ) (d₀ : ℤ) (pref : List (ℕ × ℤ)) (g : ℕ) (d : ℤ) :
    keyT w C d₀ (pref ++ [(g, d)]) = keyTStep w C (keyT w C d₀ pref) g (encTDig w d) := by
  simp [keyT, keyTNat, List.foldl_append]

def bwdNumNat (neg : Bool) (mag v : ℕ) : ℕ :=
  if neg then 2 ^ v * mag + 1 else 2 ^ v * mag - 1

private theorem bwdNumNat_spec (neg : Bool) {mag v : ℕ} (hm : 1 ≤ mag) :
    snVal neg (bwdNumNat neg mag v) = (2 : ℤ) ^ v * snVal neg mag - 1 := by
  have h2m : 1 ≤ 2 ^ v * mag := Nat.mul_pos (Nat.pow_pos (by decide)) hm
  cases neg
  · simp only [bwdNumNat, snVal, Bool.false_eq_true, ↓reduceIte]
    have : ((2 ^ v * mag - 1 : ℕ) : ℤ) = ((2 ^ v * mag : ℕ) : ℤ) - 1 := by omega
    rw [this]; push_cast; ring
  · simp only [bwdNumNat, snVal, ↓reduceIte]
    push_cast; ring

private theorem bwdDiv3_spec (neg : Bool) {mag v : ℕ} (hm : 1 ≤ mag)
    (hdiv : ((2 : ℤ) ^ v * snVal neg mag - 1) % 3 = 0) :
    bwdNumNat neg mag v % 3 = 0 ∧
    snVal neg (bwdNumNat neg mag v / 3) = ((2 : ℤ) ^ v * snVal neg mag - 1) / 3 := by
  have hval := bwdNumNat_spec neg (v := v) hm
  rw [← hval] at hdiv ⊢
  cases neg
  · simp only [snVal, Bool.false_eq_true, ↓reduceIte] at hdiv ⊢
    exact ⟨by omega, by exact_mod_cast (Int.natCast_ediv (bwdNumNat false mag v) 3).symm⟩
  · simp only [snVal, ↓reduceIte] at hdiv ⊢
    have hmod : bwdNumNat true mag v % 3 = 0 := by omega
    refine ⟨hmod, ?_⟩
    have hmul : (bwdNumNat true mag v : ℤ) = 3 * ((bwdNumNat true mag v / 3 : ℕ) : ℤ) := by
      have := (Nat.div_add_mod (bwdNumNat true mag v) 3).symm
      rw [hmod, add_zero] at this; exact_mod_cast this
    rw [show -(bwdNumNat true mag v : ℤ) = 3 * (-((bwdNumNat true mag v / 3 : ℕ) : ℤ)) by linarith,
      Int.mul_ediv_cancel_left _ (by decide)]

/-- Pure-`ℕ` `snVal neg mag % 3 == 1` test (exact `mod 3` parity for `checkValidV`)! -/
def snIsMod1 (neg : Bool) (mag : ℕ) : Bool :=
  if neg then mag % 3 == 2 else mag % 3 == 1

private theorem snIsMod1_eq (neg : Bool) (mag : ℕ) :
    snIsMod1 neg mag = decide (snVal neg mag % 3 = 1) := by
  cases neg
  · simp only [snIsMod1, snVal, Bool.false_eq_true, ↓reduceIte]
    by_cases h : mag % 3 = 1
    · have hz : (mag : ℤ) % 3 = 1 := by omega
      simp [h, hz]
    · have hz : ¬ ((mag : ℤ) % 3 = 1) := by omega
      simp [h, hz]
  · simp only [snIsMod1, snVal, ↓reduceIte]
    by_cases h : mag % 3 = 2
    · have hz : (-(mag : ℤ)) % 3 = 1 := by omega
      simp [h, hz]
    · have hz : ¬ (-(mag : ℤ)) % 3 = 1 := by omega
      simp [h, hz]

/-- **100% Pure-`ℕ` Multi-Chunk Backward `t`-NAF Bottom Checker** with **Prefix-Weight Cutoff (`8.2×` speedup!)**
and O(1) `.leaf` skip (`tNAF_2 W ≤ 3, v ≤ 20`)! -/
def checkTnafBotNat (w W C Vmax : ℕ) (tree : RankBst) (ups : ℕ → TUpBst × TUpBst)
    (srcKey : ℕ) (lastPos neg : Bool) (mag top wt : ℕ) : Bool :=
  let M := 3 ^ w
  let H := M / 2
  let isMod1 := snIsMod1 neg mag
  let okR1 :=
    if !lastPos || neg || mag ≤ 1 || mag % 2 == 0 then true
    else checkValidV Vmax isMod1 fun v =>
      let num := 2 ^ v * mag - 1
      let x := num / 3
      if x ≤ 1 || x % 3 == 0 then true
      else match tKeyPosCop3 w H M C W x with
        | none => true
        | some kx => decide (tree.get kx < tree.get srcKey)
  let okFinal :=
    if wt + 1 != W then true
    else checkValidV Vmax isMod1 fun v =>
      let bmag := bwdNumNat neg mag v / 3
      let tCut := match tnafPrefixCutAux w H M bmag 0 W bmag with
        | some cut => cut + 1
        | none => top + C
      if tCut ≤ top + w then true
      else
        let p2 := 2 ^ v
        let gHi := min (C - 1) (tCut - 1 - top)
        checkRange w gHi fun g =>
          let pw := 3 ^ (top + g)
          checkRange 1 H fun k =>
            if k % 3 == 0 then true
            else
              let y := if neg then k * pw - mag else k * pw + mag
              if y ≤ 1 || y % 2 == 0 then true
              else
                let x := (p2 * y - 1) / 3
                if x ≤ 1 || x % 3 == 0 then true
                else match tKeyPosCop3 w H M C W x with
                  | none => true
                  | some kx => decide (tree.get kx < tree.get (keyTStep w C srcKey g (H + 1 + k)))
  let okGe2 :=
    if W ≤ wt then true
    else checkValidV Vmax isMod1 fun v =>
      match ups v with
      | (.leaf, .leaf) => true
      | (upReg, upTop) =>
        let bmag := bwdNumNat neg mag v / 3
        if bmag % 3 == 0 || !tWeightLeAux H M bmag (W - 1) bmag then true
        else
          let wb := tnafWeightNatAux H M bmag bmag
          let encB := tnafEncodeNat w H M C neg bmag
          let topB := tnafTopNatAux w H M bmag bmag
          checkTnafChunksNat w W C tree upReg upTop srcKey wt (keyTNat w C encB.1 encB.2) wb
            top 1 topB (W - wt)
  okR1 && okFinal && okGe2

def checkTnafBotRowNat (w W C Vmax : ℕ) (tree : RankBst) (ups : ℕ → TUpBst × TUpBst)
    (e₀ : ℕ) (neg : Bool) (mag : ℕ) : Bool :=
  tAllPrefNat w C (checkTnafBotNat w W C Vmax tree ups) (W - 2) e₀ (!neg) neg mag 0 1

/-- **Unified Soundness of `checkTnafBotNat` (`∀ w ≥ 2`, `2^Vmax < 3^(C + 1 - 2*w)`)**! -/
theorem checkTnafBotNat_sound {w W C Vmax : ℕ} (hw : 2 ≤ w) (hW : 2 ≤ W) (hC : 2 * w ≤ C)
    (hV : 2 ^ Vmax < 3 ^ (C + 1 - 2 * w))
    {tree : RankBst} {ups : ℕ → TUpBst × TUpBst}
    (hups : ∀ v, 1 ≤ v → v ≤ Vmax → tAllUpOkNat w W C v (ups v).1 (ups v).2 = true)
    (hbots : tCheckCop3Dig w (checkTnafBotRowNat w W C Vmax tree ups) = true) :
    ∀ {x y v : ℕ} {d₀ : ℤ} {rest : List (ℕ × ℤ)},
      1 ≤ v → v ≤ Vmax → 2 ^ v * y = 3 * x + 1 →
      x % 2 = 1 → 1 < x → x % 3 ≠ 0 →
      y % 2 = 1 → 1 < y → y % 3 ≠ 0 →
      TRealizes w C d₀ rest (y : ℤ) → rest.length + 1 ≤ W →
      tnafWeight w (x : ℤ) ≤ W →
      ∃ d₀' rest', TRealizes w C d₀' rest' (x : ℤ) ∧
        rest'.length + 1 ≤ W ∧
        tree.get (keyT w C d₀' rest') < tree.get (keyT w C d₀ rest) := by
  have hCw : w ≤ C := by omega
  intro x y v d₀ rest hv1 hvle hstep hx_odd hx_gt hx3 hy_odd hy_gt hy3 hy hlen hwx
  have hv_lt : 2 ^ v < 3 ^ (C + 1 - 2 * w) := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hvle) hV
  obtain ⟨_, _, _, _, hd₀, hd₀cop, hrest_p⟩ := tRealizes_props hw hCw hy
  have hrow := tCheckCop3Dig_sound w hbots hd₀ hd₀cop
  have hd0_sn : snVal (decide (d₀ < 0)) d₀.natAbs = d₀ := by
    by_cases hneg : d₀ < 0
    · simp only [hneg, decide_true, snVal, ↓reduceIte]; omega
    · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte]; omega
  have hsp := tSplitFirst_spec hrest_p
  cases hsplit : (tSplitFirst C rest).2 with
  | none =>
    rw [hsplit] at hsp
    set c := (tSplitFirst C rest).1
    have hr_eq : rest = c := hsp.2
    rw [hr_eq] at hy hlen
    have hy_eq : (y : ℤ) = tChunkVal d₀ c := tRealizes_no_cap (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.1⟩) hy
    have hlast_pos : 0 < (match c.getLast? with | none => d₀ | some p => p.2) := tRealizes_last_pos hw hCw hy (by omega)
    have hdiv_y : ((2 : ℤ) ^ v * (y : ℤ) - 1) % 3 = 0 := by
      have : ((2 ^ v * y : ℕ) : ℤ) = (3 * x + 1 : ℤ) := by exact_mod_cast hstep
      push_cast at this; omega
    have hnum : 2 ^ v * y - 1 = 3 * x := by omega
    have hx_div : (2 ^ v * y - 1) / 3 = x := by rw [hnum]; exact Nat.mul_div_cancel_left x (by decide)
    have hk_x := tKeyPosCop3_eq (C := C) hw (by omega) hx3 hwx
    by_cases hclen : c.length ≤ W - 2
    · obtain ⟨neg', mag', hval', hbot⟩ := tAllPrefNat_sound w C (encTDig w d₀) (!decide (d₀ < 0)) c
        (decide (d₀ < 0)) d₀.natAbs 0 1 hrow hclen hsp.1
      have hval_y : snVal neg' mag' = (y : ℤ) := by
        rw [hval', hd0_sn, pow_zero, one_mul, ← tChunkVal_eq_add_zero, ← hy_eq]
      have hneg_f : neg' = false := by
        cases neg'
        · rfl
        · simp [snVal] at hval_y; omega
      have hmag_y : mag' = y := by rw [hneg_f] at hval_y; simp [snVal] at hval_y; exact hval_y
      have hlp : (match c.getLast? with | none => !decide (d₀ < 0) | some p => decide (0 < p.2)) = true := by
        cases hgl : c.getLast? with
        | none => rw [hgl] at hlast_pos; dsimp only at hlast_pos; simp [show ¬ d₀ < 0 by omega]
        | some p => rw [hgl] at hlast_pos; dsimp only at hlast_pos; simp [hlast_pos]
      rw [keyTAppend_eq_keyTNat, keyTNat_eq_keyT, hlp, zero_add,
        show 1 + c.length = c.length + 1 by omega, hneg_f, hmag_y] at hbot
      unfold checkTnafBotNat at hbot; dsimp only at hbot
      simp only [Bool.and_eq_true] at hbot
      have hR1 := hbot.1.1
      rw [snIsMod1_eq] at hR1
      simp only [snVal, Bool.not_true, Bool.false_or, show ¬ y ≤ 1 by omega, decide_false,
        show (y % 2 == 0) = false by simp [hy_odd], Bool.false_eq_true, ↓reduceIte] at hR1
      have hRv := checkValidV_sound hR1 hv1 hvle hdiv_y
      rw [hx_div, hk_x] at hRv
      simp only [show ¬ x ≤ 1 by omega, decide_false, show (x % 3 == 0) = false by simp [hx3],
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hRv
      have henc := tnafEncode_sound (C := C) hw (by omega : (x : ℤ) % 3 ≠ 0)
      have henc_len : (tnafEncode w C (x : ℤ)).2.length + 1 ≤ W := by
        have := (tRealizes_props hw hCw henc).2.2.2.1; omega
      refine ⟨_, _, henc, henc_len, ?_⟩
      rw [hr_eq]; exact hRv
    · have hc_eq_len : c.length = W - 1 := by omega
      have hcne : c ≠ [] := by intro h0; rw [h0] at hc_eq_len; simp at hc_eq_len; omega
      set pref := c.dropLast
      set lastP := c.getLast hcne
      rcases hlp_eq : lastP with ⟨g, d_last⟩
      have hc_decomp : c = pref ++ [(g, d_last)] := by
        rw [← hlp_eq]; exact (List.dropLast_append_getLast hcne).symm
      have hpref_len : pref.length = W - 2 := by rw [List.length_dropLast, hc_eq_len]; omega
      have hpref_p : ∀ p ∈ pref, w ≤ p.1 ∧ p.1 < C ∧ tdig w p.2 = p.2 ∧ p.2 % 3 ≠ 0 :=
        fun p hp => hsp.1 p (by rw [hc_decomp]; exact List.mem_append_left _ hp)
      have hlast_p : w ≤ g ∧ g < C ∧ tdig w d_last = d_last ∧ d_last % 3 ≠ 0 :=
        hsp.1 (g, d_last) (by rw [hc_decomp]; exact List.mem_append_right _ (List.mem_singleton_self _))
      have hd_last_pos : 0 < d_last := by
        have hgl : c.getLast? = some (g, d_last) := by
          rw [List.getLast?_eq_some_getLast hcne]; exact congrArg some hlp_eq
        rw [hgl] at hlast_pos; exact hlast_pos
      have hd_last_hi : d_last ≤ ((3 ^ w / 2 : ℕ) : ℤ) := by
        have := (tdig_bounds w d_last).2; rwa [hlast_p.2.2.1] at this
      have hd_last_nat : (d_last.toNat : ℤ) = d_last := Int.toNat_of_nonneg (le_of_lt hd_last_pos)
      have hd_last_m3 : d_last.toNat % 3 ≠ 0 := by have := hlast_p.2.2.2; omega
      have he_last : 3 ^ w / 2 + 1 + d_last.toNat = encTDig w d_last := by unfold encTDig; omega
      obtain ⟨neg', mag', hval', hbot⟩ := tAllPrefNat_sound w C (encTDig w d₀) (!decide (d₀ < 0)) pref
        (decide (d₀ < 0)) d₀.natAbs 0 1 hrow (by omega) hpref_p
      set A := tChunkVal d₀ pref
      set top := tChunkTop pref
      have hval_A : snVal neg' mag' = A := by
        rw [hval', hd0_sn, pow_zero, one_mul, ← tChunkVal_eq_add_zero]
      obtain ⟨hAne, hAm3, hAtop⟩ := tChunkVal_props hw hd₀ hd₀cop (fun p hp => ⟨(hpref_p p hp).1, (hpref_p p hp).2.2⟩)
      have hmag_pos : 1 ≤ mag' := by
        by_contra h0; have hm0 : mag' = 0 := by omega
        rw [hm0] at hval_A; cases neg' <;> simp [snVal] at hval_A <;> exact hAne hval_A.symm
      have hy_decomp : (y : ℤ) = A + (3 : ℤ) ^ (top + g) * d_last := by
        rw [hy_eq, hc_decomp, tChunkVal_append_singleton]
      have hdiv_A : ((2 : ℤ) ^ v * A - 1) % 3 = 0 := by
        have h3dvd : (3 : ℤ) ∣ (3 : ℤ) ^ (top + g) := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ top + g by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ']; exact dvd_mul_right 3 _
        obtain ⟨t, ht⟩ := h3dvd
        have hymA : (y : ℤ) % 3 = A % 3 := by rw [hy_decomp, ht, mul_assoc, Int.add_mul_emod_self_left]
        rw [Int.sub_emod, Int.mul_emod, ← hymA, ← Int.mul_emod, ← Int.sub_emod]; exact hdiv_y
      rw [keyTAppend_eq_keyTNat, keyTNat_eq_keyT, zero_add,
        show 1 + pref.length = W - 1 by omega] at hbot
      unfold checkTnafBotNat at hbot; dsimp only at hbot
      simp only [Bool.and_eq_true] at hbot
      have hFin := hbot.1.2
      rw [snIsMod1_eq, hval_A] at hFin
      simp only [show (W - 1 + 1 != W) = false by simp [show W - 1 + 1 = W by omega],
        Bool.false_eq_true, ↓reduceIte] at hFin
      have hFv := checkValidV_sound hFin hv1 hvle hdiv_A
      have hdiv_sn : ((2 : ℤ) ^ v * snVal neg' mag' - 1) % 3 = 0 := by rw [hval_A]; exact hdiv_A
      obtain ⟨_, hbmag_val⟩ := bwdDiv3_spec neg' hmag_pos hdiv_sn
      rw [hval_A] at hbmag_val
      set B : ℤ := ((2 : ℤ) ^ v * A - 1) / 3
      have hbmag_abs : B.natAbs = bwdNumNat neg' mag' v / 3 := by rw [← hbmag_val, snVal_natAbs]
      have hx_sub_B : (x : ℤ) - B = (3 : ℤ) ^ (top + g - 1) * ((2 : ℤ) ^ v * d_last) := by
        have h3B : 3 * B = (2 : ℤ) ^ v * A - 1 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv_A)
        have h3x : 3 * (x : ℤ) + 1 = (2 : ℤ) ^ v * (y : ℤ) := by exact_mod_cast hstep.symm
        have h3pow : 3 * (3 : ℤ) ^ (top + g - 1) = (3 : ℤ) ^ (top + g) := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ top + g by omega)
          rw [he, show 1 + e - 1 = e by omega, show 1 + e = e + 1 by omega, pow_succ']
        have h3mul : 3 * ((x : ℤ) - B) = 3 * ((3 : ℤ) ^ (top + g - 1) * ((2 : ℤ) ^ v * d_last)) := by
          calc 3 * ((x : ℤ) - B) = (2 : ℤ) ^ v * (y : ℤ) - (2 : ℤ) ^ v * A := by linarith
            _ = (2 : ℤ) ^ v * ((3 : ℤ) ^ (top + g) * d_last) := by rw [hy_decomp]; ring
            _ = (3 : ℤ) ^ (top + g) * ((2 : ℤ) ^ v * d_last) := by ring
            _ = 3 * ((3 : ℤ) ^ (top + g - 1) * ((2 : ℤ) ^ v * d_last)) := by rw [← h3pow]; ring
        linarith
      have hsz_x : 3 ^ (top + g - 1) < 2 * (x : ℤ).natAbs := by
        have hA_lt := tnaf_two_mul_natAbs_lt hw A
        rw [hAtop] at hA_lt
        have hpow_le : 3 ^ (top + w) ≤ 3 ^ (top + g) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2A : 2 * A.natAbs < 3 ^ (top + g) := lt_of_lt_of_le hA_lt hpow_le
        have h2y : (3 : ℤ) ^ (top + g) < 2 * (y : ℤ) := by
          have h2Az : -(3 : ℤ) ^ (top + g) < 2 * A := by
            have : (2 * A.natAbs : ℤ) < (3 : ℤ) ^ (top + g) := by exact_mod_cast h2A
            omega
          have hd1 : (3 : ℤ) ^ (top + g) ≤ (3 : ℤ) ^ (top + g) * d_last :=
            le_mul_of_one_le_right (by positivity) (by omega)
          rw [hy_decomp]; linarith
        have h2v : (2 : ℤ) ≤ (2 : ℤ) ^ v := by
          have : 2 ^ 1 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv1
          exact_mod_cast this
        have h3x : (3 : ℤ) ^ (top + g) ≤ 3 * (x : ℤ) := by
          have hst : 3 * (x : ℤ) + 1 = (2 : ℤ) ^ v * (y : ℤ) := by exact_mod_cast hstep.symm
          have : 2 * (y : ℤ) ≤ (2 : ℤ) ^ v * (y : ℤ) := Int.mul_le_mul_of_nonneg_right h2v (by omega)
          linarith
        have h3pow : 3 * (3 : ℤ) ^ (top + g - 1) = (3 : ℤ) ^ (top + g) := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ top + g by omega)
          rw [he, show 1 + e - 1 = e by omega, show 1 + e = e + 1 by omega, pow_succ']
        have hxge : (3 : ℤ) ^ (top + g - 1) ≤ (x : ℤ) := by linarith
        have hxge_n : 3 ^ (top + g - 1) ≤ x := by exact_mod_cast hxge
        have hpos_p : 1 ≤ 3 ^ (top + g - 1) := Nat.one_le_pow _ 3 (by decide)
        simp only [Int.natAbs_natCast]; omega
      have htCut_gt : top + g < (match tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
          (bwdNumNat neg' mag' v / 3) 0 W (bwdNumNat neg' mag' v / 3) with
          | some cut => cut + 1 | none => top + C) := by
        cases hcut : tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
            (bwdNumNat neg' mag' v / 3) 0 W (bwdNumNat neg' mag' v / 3) with
        | none => exact Nat.add_lt_add_left hlast_p.2.1 top
        | some cut =>
          dsimp only; by_contra hle_cut
          have hle1 : cut + 1 ≤ tChunkTop pref + g := Nat.le_of_not_lt hle_cut
          have hcut_le : cut ≤ 0 + (tChunkTop pref + g - 1) := by omega
          have hge_w := tnafPrefixCutAux_sound hw _ 0 W _ cut B (x : ℤ) (top + g - 1)
            hcut (by omega) hbmag_abs hcut_le ⟨(2 : ℤ) ^ v * d_last, hx_sub_B⟩ hsz_x
          omega
      simp only [show ¬ (match tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
          (bwdNumNat neg' mag' v / 3) 0 W (bwdNumNat neg' mag' v / 3) with
          | some cut => cut + 1 | none => top + C) ≤ top + w by omega, ↓reduceIte] at hFv
      have hFg := checkRange_sound hFv hlast_p.1 (by omega)
      have hFk := checkRange_sound hFg (g := d_last.toNat) (by omega) (by omega)
      simp only [show (d_last.toNat % 3 == 0) = false by simp [hd_last_m3], Bool.false_eq_true, ↓reduceIte] at hFk
      have hy_nat : (if neg' then d_last.toNat * 3 ^ (top + g) - mag' else d_last.toNat * 3 ^ (top + g) + mag') = y := by
        have hterm : ((d_last.toNat * 3 ^ (top + g) : ℕ) : ℤ) = (3 : ℤ) ^ (top + g) * d_last := by
          rw [Nat.cast_mul, Nat.cast_pow, hd_last_nat, mul_comm]; norm_num
        cases neg'
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [snVal, Bool.false_eq_true, ↓reduceIte] at hval_A
          have : ((d_last.toNat * 3 ^ (top + g) + mag' : ℕ) : ℤ) = (y : ℤ) := by
            rw [Nat.cast_add, hterm, hval_A]; linarith [hy_decomp]
          exact_mod_cast this
        · simp only [↓reduceIte]
          simp only [snVal, ↓reduceIte] at hval_A
          have : ((d_last.toNat * 3 ^ (top + g) : ℕ) : ℤ) - (mag' : ℤ) = (y : ℤ) := by
            rw [hterm]; linarith [hy_decomp, hval_A]
          omega
      rw [hy_nat, hx_div, hk_x, he_last] at hFk
      simp only [show ¬ y ≤ 1 by omega, show (y % 2 == 0) = false by simp [hy_odd],
        show ¬ x ≤ 1 by omega, show (x % 3 == 0) = false by simp [hx3],
        decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hFk
      have henc := tnafEncode_sound (C := C) hw (by omega : (x : ℤ) % 3 ≠ 0)
      have henc_len : (tnafEncode w C (x : ℤ)).2.length + 1 ≤ W := by
        have := (tRealizes_props hw hCw henc).2.2.2.1; omega
      refine ⟨_, _, henc, henc_len, ?_⟩
      rw [hr_eq, hc_decomp, keyT_append_singleton]; exact hFk
  | some dr =>
    rcases dr with ⟨d₁, rest1⟩
    rw [hsplit] at hsp
    set c := (tSplitFirst C rest).1
    obtain ⟨hr_eq, hd₁, hd₁cop, hrest1_p⟩ := hsp.2
    rw [hr_eq] at hy hlen
    have hc_len : c.length + 1 + (rest1.length + 1) = (c ++ (C, d₁) :: rest1).length + 1 := by simp; omega
    obtain ⟨hdiv3, hbOut_cop, hbOut_ne, hbOut_top, gr, hgrC, z, hz, hzne, h2zcop, hx_eq, hx_wt⟩ :=
      tnaf_bwd_syr_carry_isolation hw hC hv1 hv_lt hstep hx3
        (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.1⟩) hy
    set A := tChunkVal d₀ c
    set t := tChunkTop c
    set bOut : ℤ := ((2 : ℤ) ^ v * A - 1) / 3
    have h2zne : (2 : ℤ) ^ v * z ≠ 0 := mul_ne_zero (by positivity) hzne
    have hwt_2z : 1 ≤ tnafWeight w ((2 : ℤ) ^ v * z) := tnafWeight_pos hw h2zne
    have hwt_bOut : 1 ≤ tnafWeight w bOut := tnafWeight_pos hw hbOut_ne
    have hz_pos : 0 < z := by
      have hbOut_lt : bOut.natAbs < 3 ^ (t + gr - 1) := by
        have h2 := tnaf_two_mul_natAbs_lt hw bOut
        have hpow : 3 ^ (tnafTop w bOut + w) ≤ 3 ^ (t + gr - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      by_contra hzle
      have hzle1 : z ≤ -1 := by omega
      have h2z_le : (2 : ℤ) ^ v * z ≤ -1 := by
        have h1 : (2 : ℤ) ^ v * z ≤ (2 : ℤ) ^ v * (-1) := Int.mul_le_mul_of_nonneg_left hzle1 (by positivity)
        have h2p : (1 : ℤ) ≤ (2 : ℤ) ^ v := by exact_mod_cast Nat.one_le_pow v 2 (by decide)
        linarith
      have hpow_pos : (0 : ℤ) < (3 : ℤ) ^ (t + gr - 1) := by positivity
      have : (3 : ℤ) ^ (t + gr - 1) * ((2 : ℤ) ^ v * z) ≤ -((3 : ℤ) ^ (t + gr - 1)) := by
        have h1 := Int.mul_le_mul_of_nonneg_left h2z_le (le_of_lt hpow_pos); linarith
      have hbOut_lt_z : (bOut.natAbs : ℤ) < (3 : ℤ) ^ (t + gr - 1) := by exact_mod_cast hbOut_lt
      have hx_pos : (0 : ℤ) < bOut + (3 : ℤ) ^ (t + gr - 1) * ((2 : ℤ) ^ v * z) := by rw [← hx_eq]; omega
      omega
    obtain ⟨neg', mag', hval', hbot⟩ := tAllPrefNat_sound w C (encTDig w d₀) (!decide (d₀ < 0)) c
      (decide (d₀ < 0)) d₀.natAbs 0 1 hrow (by omega) hsp.1
    have hval_A : snVal neg' mag' = A := by
      rw [hval', hd0_sn, pow_zero, one_mul, ← tChunkVal_eq_add_zero]
    have hAne := (tChunkVal_props hw hd₀ hd₀cop (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.2⟩)).1
    have hmag_pos : 1 ≤ mag' := by
      by_contra h0; have hm0 : mag' = 0 := by omega
      rw [hm0] at hval_A; cases neg' <;> simp [snVal] at hval_A <;> exact hAne hval_A.symm
    rw [keyTAppend_eq_keyTNat, keyTNat_eq_keyT, zero_add, show 1 + c.length = c.length + 1 by omega] at hbot
    unfold checkTnafBotNat at hbot; dsimp only at hbot
    simp only [Bool.and_eq_true] at hbot
    have hGe2 := hbot.2
    rw [snIsMod1_eq, hval_A] at hGe2
    simp only [show ¬ W ≤ c.length + 1 by omega, ↓reduceIte] at hGe2
    have hGv := checkValidV_sound hGe2 hv1 hvle hdiv3
    have hdiv_sn : ((2 : ℤ) ^ v * snVal neg' mag' - 1) % 3 = 0 := by rw [hval_A]; exact hdiv3
    obtain ⟨_, hbmag_val⟩ := bwdDiv3_spec neg' hmag_pos hdiv_sn
    rw [hval_A] at hbmag_val
    change snVal neg' (bwdNumNat neg' mag' v / 3) = bOut at hbmag_val
    have hbmag_nat : bwdNumNat neg' mag' v / 3 = bOut.natAbs := by rw [← hbmag_val, snVal_natAbs]
    have hbmag_m3 : bwdNumNat neg' mag' v / 3 % 3 ≠ 0 := by rw [hbmag_nat]; omega
    have hwb_eq : tnafWeightNatAux (3 ^ w / 2) (3 ^ w) (bwdNumNat neg' mag' v / 3) (bwdNumNat neg' mag' v / 3) =
        tnafWeight w bOut := by
      rw [tnafWeightNatAux_eq w]
      have : tnafWeight w bOut = tnafWeight w ((bwdNumNat neg' mag' v / 3 : ℕ) : ℤ) := by
        rw [← hbmag_val]; cases neg' <;> simp [snVal, tnafWeight_neg hw]
      rw [this]; rfl
    have hle_eq : tWeightLeAux (3 ^ w / 2) (3 ^ w) (bwdNumNat neg' mag' v / 3) (W - 1) (bwdNumNat neg' mag' v / 3) = true := by
      rw [tWeightLeAux_eq hw, decide_eq_true_eq]
      have : tnafWeightAux w (bwdNumNat neg' mag' v / 3) ((bwdNumNat neg' mag' v / 3 : ℕ) : ℤ) = tnafWeight w bOut := by
        rw [← tnafWeightNatAux_eq w, hwb_eq]
      rw [this]; omega
    have htopb_eq : tnafTopNatAux w (3 ^ w / 2) (3 ^ w) (bwdNumNat neg' mag' v / 3) (bwdNumNat neg' mag' v / 3) =
        tnafTop w bOut := by
      rw [tnafTopNatAux_eq w]
      have : tnafTop w bOut = tnafTop w ((bwdNumNat neg' mag' v / 3 : ℕ) : ℤ) := by
        rw [← hbmag_val]; cases neg' <;> simp [snVal, tnafTop_neg hw]
      rw [this]; rfl
    have hencb_eq : tnafEncodeNat w (3 ^ w / 2) (3 ^ w) C neg' (bwdNumNat neg' mag' v / 3) =
        (encTDig w (tnafEncode w C bOut).1, (tnafEncode w C bOut).2.map (fun p => (p.1, encTDig w p.2))) := by
      rw [tnafEncodeNat_eq w C neg', hbmag_val]
    have hck_chunks : checkTnafChunksNat w W C tree (ups v).1 (ups v).2 (keyT w C d₀ c) (c.length + 1)
        (keyT w C (tnafEncode w C bOut).1 (tnafEncode w C bOut).2) (tnafWeight w bOut)
        t 1 (tnafTop w bOut) (W - (c.length + 1)) = true := by
      cases hu : ups v with
      | mk uR uT =>
        rw [hu] at hGv
        dsimp only at hGv ⊢
        cases uR with
        | leaf =>
          cases uT with
          | leaf => exact checkTnafChunksNat_leaf ..
          | node _ _ _ _ =>
            simp only [show (bwdNumNat neg' mag' v / 3 % 3 == 0) = false by simp [hbmag_m3],
              hle_eq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              hwb_eq, htopb_eq, hencb_eq, keyTNat_eq_keyT] at hGv
            exact hGv
        | node _ _ _ _ =>
          simp only [show (bwdNumNat neg' mag' v / 3 % 3 == 0) = false by simp [hbmag_m3],
            hle_eq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            hwb_eq, htopb_eq, hencb_eq, keyTNat_eq_keyT] at hGv
          exact hGv
    have hencB := tnafEncode_sound (C := C) hw hbOut_cop
    have hencB_len : (tnafEncode w C bOut).2.length + 1 = tnafWeight w bOut :=
      (tRealizes_props hw hCw hencB).2.2.2.1.symm
    have hup_v := hups v hv1 hvle
    obtain ⟨outD0', outRest', hreal', hrank'⟩ :=
      checkTnafChunksNat_sound hw hW hC hv_lt hup_v
        (basePos := 0) (prevTop := t) (prevShift := 1) (prevOutTop := tnafTop w bOut) (gr := gr)
        hck_chunks hz hz_pos rfl hencB_len.symm (by omega) (by omega)
        (by omega) (by omega) (by omega) hgrC (by omega) (by omega) hbOut_ne (by simp) hencB
    rw [zero_add, ← hx_eq] at hreal'
    have hlen' : outRest'.length + 1 ≤ W := by
      have := (tRealizes_props hw hCw hreal').2.2.2.1; omega
    refine ⟨outD0', outRest', hreal', hlen', ?_⟩
    rw [hr_eq]; exact hrank'

-- === Fast Direct `W = 2` Backward `t`-NAF Row Checker (NO `TUpBst` Needed for `tNAF_3` & `tNAF_4`!) ===

/-- 100% pure-`ℕ` direct `W = 2` backward `t`-NAF row checker with **Prefix-Weight Cutoff + Isolation Skip**
(`2.75×` fewer calls, tiny `g` only, AND O(1) `okIso` skip for `2^v > H`!)! -/
def checkTnafTwoRowNat (w C Vmax : ℕ) (tree : RankBst) (e₀ : ℕ) (neg : Bool) (mag : ℕ) : Bool :=
  let M := 3 ^ w
  let H := M / 2
  let isMod1 := snIsMod1 neg mag
  let ok1 :=
    if neg || mag ≤ 1 || mag % 2 == 0 then true
    else checkValidV Vmax isMod1 fun v =>
      let x := (2 ^ v * mag - 1) / 3
      if x ≤ 1 || x % 3 == 0 then true
      else match tKeyPosCop3 w H M C 2 x with
        | none => true
        | some kx => decide (tree.get kx < tree.get e₀)
  let okExact := checkValidV Vmax isMod1 fun v =>
    let bmag := bwdNumNat neg mag v / 3
    let p2 := 2 ^ v
    let gCut1 := match tnafPrefixCutAux w H M bmag 0 2 bmag with
      | some cut => min C (cut + 1)
      | none => C
    let gIso := min C (tnafTopNatAux w H M bmag bmag + w + 1)
    let gHi := (if H < p2 then min gCut1 gIso else gCut1) - 1
    let d1LimIso := H / p2
    checkRange w gHi fun g =>
      let pw := 3 ^ g
      let d1Hi := if gIso ≤ g then min H d1LimIso else H
      checkRange 1 d1Hi fun d₁ =>
        if d₁ % 3 == 0 then true
        else
          let y := if neg then d₁ * pw - mag else d₁ * pw + mag
          if y ≤ 1 || y % 2 == 0 then true
          else
            let x := (p2 * y - 1) / 3
            if x ≤ 1 || x % 3 == 0 then true
            else match tKeyPosCop3 w H M C 2 x with
              | none => true
              | some kx => decide (tree.get kx < tree.get (keyTStep w C e₀ g (H + 1 + d₁)))
  let okIso := checkValidV Vmax isMod1 fun v =>
    let p2 := 2 ^ v
    if H < p2 then true
    else
      let bmag := bwdNumNat neg mag v / 3
      if bmag % 3 == 0 || !tWeightLeAux H M bmag 1 bmag then true
      else
        let encB := tnafEncodeNat w H M C neg bmag
        let topB := tnafTopNatAux w H M bmag bmag
        let glo := min C (C - (1 + topB))
        checkRange 1 (H / p2) fun d₁ =>
          if d₁ % 3 == 0 then true
          else
            let U := p2 * d₁
            let rSrc := tree.get (keyTStep w C e₀ C (H + 1 + d₁))
            checkRange glo C fun ng =>
              decide (tree.get (keyTStep w C encB.1 ng (H + 1 + U)) < rSrc)
  ok1 && okExact && okIso

theorem checkTnafTwoNat_sound {w C Vmax : ℕ} (hw : 2 ≤ w) (hC : 2 * w ≤ C)
    (hV : 2 ^ Vmax < 3 ^ (C + 1 - 2 * w))
    {tree : RankBst}
    (hrows : tCheckCop3Dig w (checkTnafTwoRowNat w C Vmax tree) = true) :
    ∀ {x y v : ℕ} {d₀ : ℤ} {rest : List (ℕ × ℤ)},
      1 ≤ v → v ≤ Vmax → 2 ^ v * y = 3 * x + 1 →
      x % 2 = 1 → 1 < x → x % 3 ≠ 0 →
      y % 2 = 1 → 1 < y → y % 3 ≠ 0 →
      TRealizes w C d₀ rest (y : ℤ) → rest.length + 1 ≤ 2 →
      tnafWeight w (x : ℤ) ≤ 2 →
      ∃ d₀' rest', TRealizes w C d₀' rest' (x : ℤ) ∧
        rest'.length + 1 ≤ 2 ∧
        tree.get (keyT w C d₀' rest') < tree.get (keyT w C d₀ rest) := by
  have hCw : w ≤ C := by omega
  intro x y v d₀ rest hv1 hvle hstep hx_odd hx_gt hx3 hy_odd hy_gt hy3 hy hlen hwx
  have hv_lt : 2 ^ v < 3 ^ (C + 1 - 2 * w) := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hvle) hV
  obtain ⟨_, _, _, _, hd₀, hd₀cop, hrest_p⟩ := tRealizes_props hw hCw hy
  have hrow := tCheckCop3Dig_sound w hrows hd₀ hd₀cop
  unfold checkTnafTwoRowNat at hrow; dsimp only at hrow
  simp only [Bool.and_eq_true] at hrow
  have hd0_sn : snVal (decide (d₀ < 0)) d₀.natAbs = d₀ := by
    by_cases hneg : d₀ < 0
    · simp only [hneg, decide_true, snVal, ↓reduceIte]; omega
    · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte]; omega
  have hnum : 2 ^ v * y - 1 = 3 * x := by omega
  have hx_div : (2 ^ v * y - 1) / 3 = x := by rw [hnum]; exact Nat.mul_div_cancel_left x (by decide)
  have hk_x := tKeyPosCop3_eq (C := C) hw (by decide) hx3 hwx
  have hx_cop_z : (x : ℤ) % 3 ≠ 0 := by omega
  have hdiv_y : ((2 : ℤ) ^ v * (y : ℤ) - 1) % 3 = 0 := by
    have : ((2 ^ v * y : ℕ) : ℤ) = (3 * x + 1 : ℤ) := by exact_mod_cast hstep
    push_cast at this; omega
  have hdiv_d0 : ((2 : ℤ) ^ v * d₀ - 1) % 3 = 0 := by
    have hydig := (tRealizes_props hw hCw hy).2.2.1
    have hdm3 : d₀ % 3 = (y : ℤ) % 3 := by rw [← hydig, tdig_mod_three (by omega)]
    rw [Int.sub_emod, Int.mul_emod, hdm3, ← Int.mul_emod, ← Int.sub_emod]; exact hdiv_y
  cases rest with
  | nil =>
    have hy_eq : (y : ℤ) = d₀ := tRealizes_no_cap (by simp) hy
    have h1 := hrow.1.1
    rw [snIsMod1_eq, hd0_sn] at h1
    have hnot_neg : decide (d₀ < 0) = false := by simp [show ¬ d₀ < 0 by omega]
    have hmag_y : d₀.natAbs = y := by omega
    rw [hnot_neg, hmag_y] at h1
    simp only [Bool.false_or, show ¬ y ≤ 1 by omega, decide_false,
      show (y % 2 == 0) = false by simp [hy_odd], Bool.false_eq_true, ↓reduceIte] at h1
    have h1v := checkValidV_sound h1 hv1 hvle hdiv_d0
    rw [hx_div, hk_x] at h1v
    have hk_src : encTDig w d₀ = keyT w C d₀ [] := rfl
    rw [hk_src] at h1v
    simp only [show ¬ x ≤ 1 by omega, decide_false, show (x % 3 == 0) = false by simp [hx3],
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1v
    have henc := tnafEncode_sound (C := C) hw hx_cop_z
    exact ⟨_, _, henc, by have := (tRealizes_props hw hCw henc).2.2.2.1; omega, h1v⟩
  | cons p tl =>
    cases tl with
    | cons _ _ => simp at hlen
    | nil =>
      rcases p with ⟨g, d₁⟩
      have hd1_pos : 0 < d₁ := by simpa using tRealizes_last_pos hw hCw hy (by omega)
      have hp := hrest_p (g, d₁) (List.mem_cons_self ..)
      have hd1_hi : d₁ ≤ ((3 ^ w / 2 : ℕ) : ℤ) := by have := (tdig_bounds w d₁).2; rwa [hp.2.2.1] at this
      have hd1_nat : (d₁.toNat : ℤ) = d₁ := Int.toNat_of_nonneg (le_of_lt hd1_pos)
      have hd1_m3 : d₁.toNat % 3 ≠ 0 := by have : d₁ % 3 ≠ 0 := hp.2.2.2; omega
      have he_d1 : 3 ^ w / 2 + 1 + d₁.toNat = encTDig w d₁ := by unfold encTDig; omega
      by_cases hgC : g < C
      · have hy_eq : (y : ℤ) = d₀ + (3 : ℤ) ^ g * d₁ := by
          have := tRealizes_no_cap (by simp [hp.1, hgC]) hy
          simpa [tChunkVal] using this
        have hEx := hrow.1.2
        rw [snIsMod1_eq, hd0_sn] at hEx
        have hExv := checkValidV_sound hEx hv1 hvle hdiv_d0
        have hd0_pos : 1 ≤ d₀.natAbs := by
          have : d₀ ≠ 0 := by intro h0; rw [h0] at hd₀cop; simp at hd₀cop
          omega
        have hdiv_sn : ((2 : ℤ) ^ v * snVal (decide (d₀ < 0)) d₀.natAbs - 1) % 3 = 0 := by
          rw [hd0_sn]; exact hdiv_d0
        obtain ⟨_, hbmag_val⟩ := bwdDiv3_spec (decide (d₀ < 0)) hd0_pos hdiv_sn
        rw [hd0_sn] at hbmag_val
        set bOut : ℤ := ((2 : ℤ) ^ v * d₀ - 1) / 3
        have hbmag_abs : bOut.natAbs = bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 := by
          rw [← hbmag_val, snVal_natAbs]
        have hbOut_ne : bOut ≠ 0 := by
          have h3b : 3 * bOut = (2 : ℤ) ^ v * d₀ - 1 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv_d0)
          have h2ev : ((2 : ℤ) ^ v * d₀) % 2 = 0 := by
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hv1
            rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
          omega
        have hx_sub_B : (x : ℤ) - bOut = (3 : ℤ) ^ (g - 1) * ((2 : ℤ) ^ v * d₁) := by
          have h3b : 3 * bOut = (2 : ℤ) ^ v * d₀ - 1 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv_d0)
          have h3x : 3 * (x : ℤ) + 1 = (2 : ℤ) ^ v * (y : ℤ) := by exact_mod_cast hstep.symm
          have h3pow : 3 * (3 : ℤ) ^ (g - 1) = (3 : ℤ) ^ g := by
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
            rw [he, show 1 + e - 1 = e by omega, show 1 + e = e + 1 by omega, pow_succ']
          have h3mul : 3 * ((x : ℤ) - bOut) = 3 * ((3 : ℤ) ^ (g - 1) * ((2 : ℤ) ^ v * d₁)) := by
            calc 3 * ((x : ℤ) - bOut) = (2 : ℤ) ^ v * (y : ℤ) - (2 : ℤ) ^ v * d₀ := by linarith
              _ = (2 : ℤ) ^ v * ((3 : ℤ) ^ g * d₁) := by rw [hy_eq]; ring
              _ = (3 : ℤ) ^ g * ((2 : ℤ) ^ v * d₁) := by ring
              _ = 3 * ((3 : ℤ) ^ (g - 1) * ((2 : ℤ) ^ v * d₁)) := by rw [← h3pow]; ring
          linarith
        have hsz_x : 3 ^ (g - 1) < 2 * (x : ℤ).natAbs := by
          have hd0_bd := tdig_bounds w d₀; rw [hd₀] at hd0_bd
          have hpow_le : 3 ^ w ≤ 3 ^ g := Nat.pow_le_pow_right (by decide) hp.1
          have h2d0 : -(3 : ℤ) ^ g < 2 * d₀ := by
            have h3w_odd : 3 ^ w % 2 = 1 := by
              have : 3 ^ w % 2 = (3 % 2) ^ w % 2 := Nat.pow_mod 3 w 2
              simpa using this
            have h2lo : -((3 ^ w : ℕ) : ℤ) < 2 * d₀ := by omega
            have hpowz : ((3 ^ w : ℕ) : ℤ) ≤ (3 : ℤ) ^ g := by exact_mod_cast hpow_le
            linarith
          have h2y : (3 : ℤ) ^ g < 2 * (y : ℤ) := by
            have hd1 : (3 : ℤ) ^ g ≤ (3 : ℤ) ^ g * d₁ := le_mul_of_one_le_right (by positivity) (by omega)
            rw [hy_eq]; linarith
          have h2v : (2 : ℤ) ≤ (2 : ℤ) ^ v := by
            have : 2 ^ 1 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv1
            exact_mod_cast this
          have h3x : (3 : ℤ) ^ g ≤ 3 * (x : ℤ) := by
            have hst : 3 * (x : ℤ) + 1 = (2 : ℤ) ^ v * (y : ℤ) := by exact_mod_cast hstep.symm
            have : 2 * (y : ℤ) ≤ (2 : ℤ) ^ v * (y : ℤ) := Int.mul_le_mul_of_nonneg_right h2v (by omega)
            linarith
          have h3pow : 3 * (3 : ℤ) ^ (g - 1) = (3 : ℤ) ^ g := by
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
            rw [he, show 1 + e - 1 = e by omega, show 1 + e = e + 1 by omega, pow_succ']
          have hxge_n : 3 ^ (g - 1) ≤ x := by exact_mod_cast (show (3 : ℤ) ^ (g - 1) ≤ (x : ℤ) by linarith)
          have hpos_p : 1 ≤ 3 ^ (g - 1) := Nat.one_le_pow _ 3 (by decide)
          simp only [Int.natAbs_natCast]; omega
        have hg_lt_cut : g < (match tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
            (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) 0 2
            (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) with
            | some cut => min C (cut + 1) | none => C) := by
          cases hcut : tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
              (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) 0 2
              (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) with
          | none => exact hgC
          | some cut =>
            dsimp only; rw [lt_min_iff]; refine ⟨hgC, ?_⟩
            by_contra hle_cut
            have h3 := tnafPrefixCutAux_sound hw _ 0 2 _ cut bOut (x : ℤ) (g - 1)
              hcut (by decide) hbmag_abs (by omega) ⟨(2 : ℤ) ^ v * d₁, hx_sub_B⟩ hsz_x
            omega
        have htop_b_eq : tnafTopNatAux w (3 ^ w / 2) (3 ^ w)
            (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3)
            (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) = tnafTop w bOut := by
          rw [tnafTopNatAux_eq w]
          have : tnafTop w bOut = tnafTop w ((bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 : ℕ) : ℤ) := by
            rw [← hbmag_val]; cases decide (d₀ < 0) <;> simp [snVal, tnafTop_neg hw]
          rw [this]; rfl
        have hiso_d1 : tnafTop w bOut + w + 1 ≤ g → 2 ^ v * d₁.toNat ≤ 3 ^ w / 2 := by
          intro hgiso
          set U : ℤ := (2 : ℤ) ^ v * d₁
          have hUne : U ≠ 0 := mul_ne_zero (by positivity) (by omega)
          have hUcop : U % 3 ≠ 0 := two_pow_mul_cop3 hp.2.2.2 v
          have hx_iso_eq : (x : ℤ) = bOut + (3 : ℤ) ^ (g - 1) * U := by linarith [hx_sub_B]
          have hwt_iso := (tnaf_isolation hw hbOut_ne hUne (by omega : tnafTop w bOut + w ≤ g - 1)).2.1
          rw [← hx_iso_eq] at hwt_iso
          have hwb1 : 1 ≤ tnafWeight w bOut := tnafWeight_pos hw hbOut_ne
          have hwU1 : 1 ≤ tnafWeight w U := tnafWeight_pos hw hUne
          have hqU : tquot w U = 0 := by
            by_contra hqne
            have h1 := tnafWeight_cop3 hw hUcop
            have h2 := tnafWeight_pos hw hqne
            omega
          have hEq := tdig_add_mul_tquot w U
          rw [hqU, mul_zero, add_zero] at hEq
          have hU_hi : U ≤ ((3 ^ w / 2 : ℕ) : ℤ) := by have := (tdig_bounds w U).2; rwa [hEq] at this
          have hU_nat : ((2 ^ v * d₁.toNat : ℕ) : ℤ) = U := by
            dsimp only [U]; rw [Nat.cast_mul, Nat.cast_pow, hd1_nat]; norm_num
          omega
        have hg_le_hi : g ≤ (if 3 ^ w / 2 < 2 ^ v then
            min (match tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
              (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) 0 2
              (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) with
              | some cut => min C (cut + 1) | none => C)
              (min C (tnafTopNatAux w (3 ^ w / 2) (3 ^ w)
                (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3)
                (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) + w + 1))
            else (match tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
              (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) 0 2
              (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) with
              | some cut => min C (cut + 1) | none => C)) - 1 := by
          split_ifs with hgt2
          · have hg_lt_iso : g < min C (tnafTopNatAux w (3 ^ w / 2) (3 ^ w)
                (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3)
                (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) + w + 1) := by
              rw [htop_b_eq, lt_min_iff]; refine ⟨hgC, ?_⟩
              by_contra hle_i
              have := hiso_d1 (by omega)
              have hd1_1 : 1 ≤ d₁.toNat := by omega
              have : 2 ^ v ≤ 2 ^ v * d₁.toNat := Nat.le_mul_of_pos_right _ hd1_1
              omega
            omega
          · omega
        have hExg := checkRange_sound hExv hp.1 hg_le_hi
        have hd1_le_hi : d₁.toNat ≤ (if min C (tnafTopNatAux w (3 ^ w / 2) (3 ^ w)
            (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3)
            (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) + w + 1) ≤ g
            then min (3 ^ w / 2) (3 ^ w / 2 / 2 ^ v) else 3 ^ w / 2) := by
          split_ifs with hgi
          · rw [htop_b_eq] at hgi
            have hle_prod := hiso_d1 (by omega)
            have hle_div : d₁.toNat ≤ 3 ^ w / 2 / 2 ^ v :=
              (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by rw [mul_comm]; exact hle_prod)
            exact Nat.le_min.mpr ⟨by omega, hle_div⟩
          · omega
        have hExd := checkRange_sound hExg (g := d₁.toNat) (by omega) hd1_le_hi
        simp only [show (d₁.toNat % 3 == 0) = false by simp [hd1_m3], Bool.false_eq_true, ↓reduceIte] at hExd
        have hy_nat : (if decide (d₀ < 0) then d₁.toNat * 3 ^ g - d₀.natAbs else d₁.toNat * 3 ^ g + d₀.natAbs) = y := by
          by_cases hneg : d₀ < 0
          · simp only [hneg, decide_true, ↓reduceIte]
            have h1 : ((d₁.toNat * 3 ^ g : ℕ) : ℤ) = (3 : ℤ) ^ g * d₁ := by
              rw [Nat.cast_mul, Nat.cast_pow, hd1_nat, mul_comm]; norm_num
            have h2 : -(d₀.natAbs : ℤ) = d₀ := by omega
            omega
          · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
            have h1 : ((d₁.toNat * 3 ^ g : ℕ) : ℤ) = (3 : ℤ) ^ g * d₁ := by
              rw [Nat.cast_mul, Nat.cast_pow, hd1_nat, mul_comm]; norm_num
            have h2 : (d₀.natAbs : ℤ) = d₀ := by omega
            have h3 : ((d₁.toNat * 3 ^ g + d₀.natAbs : ℕ) : ℤ) = (y : ℤ) := by
              rw [Nat.cast_add, h1, h2]; linarith [hy_eq]
            exact_mod_cast h3
        rw [hy_nat, hx_div, hk_x, he_d1] at hExd
        have hk_src : keyTStep w C (encTDig w d₀) g (encTDig w d₁) = keyT w C d₀ [(g, d₁)] := rfl
        rw [hk_src] at hExd
        simp only [show ¬ y ≤ 1 by omega, show (y % 2 == 0) = false by simp [hy_odd],
          show ¬ x ≤ 1 by omega, show (x % 3 == 0) = false by simp [hx3],
          decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hExd
        have henc := tnafEncode_sound (C := C) hw hx_cop_z
        exact ⟨_, _, henc, by have := (tRealizes_props hw hCw henc).2.2.2.1; omega, hExd⟩
      · have hg_eq : g = C := by omega
        subst g
        have hy' : TRealizes w C d₀ ([] ++ (C, d₁) :: []) (y : ℤ) := hy
        obtain ⟨hdiv3, hbOut_cop, hbOut_ne, hbOut_top, gr, hgrC, z, hz, hzne, h2zcop, hx_eq, hx_wt⟩ :=
          tnaf_bwd_syr_carry_isolation hw hC hv1 hv_lt hstep hx3 (by simp) hy'
        have hz_eq : z = d₁ := by simpa [tChunkVal] using tRealizes_no_cap (by simp) hz
        rw [hz_eq] at hx_eq hx_wt
        simp only [tChunkVal, tChunkTop, zero_add] at hx_eq hx_wt hdiv3 hbOut_cop hbOut_ne hbOut_top
        set bOut : ℤ := ((2 : ℤ) ^ v * d₀ - 1) / 3
        set U : ℤ := (2 : ℤ) ^ v * d₁
        have hUne : U ≠ 0 := mul_ne_zero (by positivity) (by omega)
        have hUcop : U % 3 ≠ 0 := two_pow_mul_cop3 hp.2.2.2 v
        have hw_bOut : 1 ≤ tnafWeight w bOut := tnafWeight_pos hw hbOut_ne
        have hw_U : 1 ≤ tnafWeight w U := tnafWeight_pos hw hUne
        have hw_bOut1 : tnafWeight w bOut = 1 := by omega
        have hw_U1 : tnafWeight w U = 1 := by omega
        have hU_le_H : 2 ^ v * d₁.toNat ≤ 3 ^ w / 2 := by
          have hqU : tquot w U = 0 := by
            by_contra hqne
            have h1 := tnafWeight_cop3 hw hUcop
            have h2 := tnafWeight_pos hw hqne
            omega
          have hEq := tdig_add_mul_tquot w U
          rw [hqU, mul_zero, add_zero] at hEq
          have hU_hi : U ≤ ((3 ^ w / 2 : ℕ) : ℤ) := by have := (tdig_bounds w U).2; rwa [hEq] at this
          have hU_nat : ((2 ^ v * d₁.toNat : ℕ) : ℤ) = U := by
            dsimp only [U]; rw [Nat.cast_mul, Nat.cast_pow, hd1_nat]; norm_num
          omega
        have h2v_le_H : 2 ^ v ≤ 3 ^ w / 2 := by
          have hd1_1 : 1 ≤ d₁.toNat := by omega
          calc 2 ^ v = 2 ^ v * 1 := (mul_one _).symm
            _ ≤ 2 ^ v * d₁.toNat := Nat.mul_le_mul_left _ hd1_1
            _ ≤ 3 ^ w / 2 := hU_le_H
        have hd1_le_div : d₁.toNat ≤ (3 ^ w / 2) / 2 ^ v :=
          (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by rw [mul_comm]; exact hU_le_H)
        have hdiv_sn : ((2 : ℤ) ^ v * snVal (decide (d₀ < 0)) d₀.natAbs - 1) % 3 = 0 := by rw [hd0_sn]; exact hdiv3
        obtain ⟨_, hbmag_val⟩ := bwdDiv3_spec (decide (d₀ < 0)) (by omega) hdiv_sn
        rw [hd0_sn] at hbmag_val
        change snVal (decide (d₀ < 0)) (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) = bOut at hbmag_val
        have hbmag_nat : bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 = bOut.natAbs := by rw [← hbmag_val, snVal_natAbs]
        have hbmag_m3 : bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 % 3 ≠ 0 := by rw [hbmag_nat]; omega
        have hwb_eq : tnafWeightNatAux (3 ^ w / 2) (3 ^ w)
            (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) =
            tnafWeight w bOut := by
          rw [tnafWeightNatAux_eq w]
          have : tnafWeight w bOut = tnafWeight w ((bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 : ℕ) : ℤ) := by
            rw [← hbmag_val]; cases decide (d₀ < 0) <;> simp [snVal, tnafWeight_neg hw]
          rw [this]; rfl
        have hle_eq : tWeightLeAux (3 ^ w / 2) (3 ^ w)
            (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) 1 (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) = true := by
          rw [tWeightLeAux_eq hw, decide_eq_true_eq]
          have : tnafWeightAux w (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3)
              ((bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 : ℕ) : ℤ) = tnafWeight w bOut := by
            rw [← tnafWeightNatAux_eq w, hwb_eq]
          rw [this]; omega
        have htopb_eq : tnafTopNatAux w (3 ^ w / 2) (3 ^ w)
            (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) =
            tnafTop w bOut := by
          rw [tnafTopNatAux_eq w]
          have : tnafTop w bOut = tnafTop w ((bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 : ℕ) : ℤ) := by
            rw [← hbmag_val]; cases decide (d₀ < 0) <;> simp [snVal, tnafTop_neg hw]
          rw [this]; rfl
        have hencb_eq : tnafEncodeNat w (3 ^ w / 2) (3 ^ w) C (decide (d₀ < 0))
            (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) =
            (encTDig w (tnafEncode w C bOut).1, (tnafEncode w C bOut).2.map (fun p => (p.1, encTDig w p.2))) := by
          rw [tnafEncodeNat_eq w C, hbmag_val]
        have hIso := hrow.2
        rw [snIsMod1_eq, hd0_sn] at hIso
        have hIsoV := checkValidV_sound hIso hv1 hvle hdiv3
        simp only [show ¬ 3 ^ w / 2 < 2 ^ v by omega,
          show (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 % 3 == 0) = false by simp [hbmag_m3],
          hle_eq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          htopb_eq, hencb_eq] at hIsoV
        have hId := checkRange_sound hIsoV (g := d₁.toNat) (by omega) hd1_le_div
        simp only [show (d₁.toNat % 3 == 0) = false by simp [hd1_m3], Bool.false_eq_true, ↓reduceIte] at hId
        have hgap_ge : w ≤ gr - 1 - tnafTop w bOut := by omega
        have hgap_lo : min C (C - (1 + tnafTop w bOut)) ≤ min (gr - 1 - tnafTop w bOut) C :=
          Nat.le_min.mpr ⟨by omega, Nat.min_le_left _ _⟩
        have hrank := checkRange_sound hId hgap_lo (Nat.min_le_right _ _)
        rw [decide_eq_true_eq, he_d1] at hrank
        have hU_nat : ((2 ^ v * d₁.toNat : ℕ) : ℤ) = U := by
          dsimp only [U]; rw [Nat.cast_mul, Nat.cast_pow, hd1_nat]; norm_num
        have hwdU : tdig w U = U := tdig_eq_self_of_bounds w (by omega) (by omega)
        have heU_eq : 3 ^ w / 2 + 1 + 2 ^ v * d₁.toNat = encTDig w U := by unfold encTDig; omega
        rw [heU_eq] at hrank
        have hk_src : keyTStep w C (encTDig w d₀) C (encTDig w d₁) = keyT w C d₀ [(C, d₁)] := rfl
        have hk_dst : keyTStep w C (encTDig w (tnafEncode w C bOut).1) (min (gr - 1 - tnafTop w bOut) C) (encTDig w U) =
            keyT w C (tnafEncode w C bOut).1 [(min (gr - 1 - tnafTop w bOut) C, U)] := rfl
        rw [hk_src, hk_dst] at hrank
        have hencB := tnafEncode_sound (C := C) hw hbOut_cop
        have hencB_nil : (tnafEncode w C bOut).2 = [] := by
          have hlenB := (tRealizes_props hw hCw hencB).2.2.2.1
          rw [hw_bOut1] at hlenB
          exact List.eq_nil_of_length_eq_zero (Nat.succ_injective hlenB.symm)
        rw [hencB_nil] at hencB
        have hU_r : TRealizes w C U [] U := TRealizes.single U hwdU hUcop
        have hcat := tRealizes_concat hw hCw hencB hU_r hgap_ge
        rw [List.nil_append, show tnafTop w bOut + (gr - 1 - tnafTop w bOut) = gr - 1 by omega, ← hx_eq] at hcat
        exact ⟨_, _, hcat, by simp, hrank⟩

-- === Universal Backward `t`-NAF Strict-DAG Global All-Orbit Escape & ALL-K Cycle Theorem ===

private theorem syracuseIter_odd {x : ℕ} (hodd : x % 2 = 1) (i : ℕ) : syracuseIter i x % 2 = 1 := by
  induction i with
  | zero => exact hodd
  | succ i ih => rw [syracuseIter_succ']; exact syracuseStep_mod_two _

private theorem syracuseStep_mod_three_ne_zero (x : ℕ) : syracuseStep x % 3 ≠ 0 := by
  have h := syracuseVal_mul_syracuseStep x
  intro h0
  have h1 : (2 ^ syracuseVal x * syracuseStep x) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
  rw [h] at h1; omega

private theorem syracuseVal_pos_of_odd {x : ℕ} (hodd : x % 2 = 1) : 1 ≤ syracuseVal x := by
  have h := syracuseVal_mul_syracuseStep x
  by_contra h0
  have hv0 : syracuseVal x = 0 := by omega
  rw [hv0, pow_zero, one_mul] at h
  have hmo := syracuseStep_mod_two x
  omega

/-- **Universal Backward `t`-NAF Strict-DAG Global All-Orbit Escape (`∀ w ≥ 2`)**:
for ANY odd `x > 1`, within `M + 2` odd steps the orbit MUST reach `1`, exceed `tnafWeight w > W`,
OR take a `2`-adic jump `syracuseVal > Vmax`! -/
theorem tnaf_bwd_escape_of_step {w C W Vmax M : ℕ} (hw : 2 ≤ w) (hCw : w ≤ C)
    {tree : RankBst} (hmax : tree.maxLe M = true)
    (hstep : ∀ {x y v : ℕ} {d₀ : ℤ} {rest : List (ℕ × ℤ)},
      1 ≤ v → v ≤ Vmax → 2 ^ v * y = 3 * x + 1 →
      x % 2 = 1 → 1 < x → x % 3 ≠ 0 →
      y % 2 = 1 → 1 < y → y % 3 ≠ 0 →
      TRealizes w C d₀ rest (y : ℤ) → rest.length + 1 ≤ W →
      tnafWeight w (x : ℤ) ≤ W →
      ∃ d₀' rest', TRealizes w C d₀' rest' (x : ℤ) ∧
        rest'.length + 1 ≤ W ∧
        tree.get (keyT w C d₀' rest') < tree.get (keyT w C d₀ rest)) :
    ∀ {x : ℕ}, x % 2 = 1 → 1 < x →
      ∃ i ≤ M + 2,
        syracuseIter i x = 1 ∨
        (1 ≤ i ∧ W + 1 ≤ tnafWeight w (syracuseIter i x : ℤ)) ∨
        (1 ≤ i ∧ Vmax + 1 ≤ syracuseVal (syracuseIter i x)) := by
  intro x hodd _
  by_contra hno
  push Not at hno
  have hgt_all : ∀ i ≤ M + 2, 1 < syracuseIter i x := by
    intro i hi; have hne1 := (hno i hi).1; have ho := syracuseIter_odd hodd i; omega
  have hwt_all : ∀ i, 1 ≤ i → i ≤ M + 2 → tnafWeight w (syracuseIter i x : ℤ) ≤ W := by
    intro i hi1 hi2; have := (hno i hi2).2.1 hi1; omega
  have hv_all : ∀ i, 1 ≤ i → i ≤ M + 2 → syracuseVal (syracuseIter i x) ≤ Vmax := by
    intro i hi1 hi2; have := (hno i hi2).2.2 hi1; omega
  have h3_all : ∀ i, 1 ≤ i → syracuseIter i x % 3 ≠ 0 := by
    intro i hi1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [syracuseIter_succ']; exact syracuseStep_mod_three_ne_zero _
  have hclimb : ∀ m, m ≤ M + 1 → ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)},
      TRealizes w C d₀ rest (syracuseIter (m + 1) x : ℤ) → rest.length + 1 ≤ W →
      m ≤ tree.get (keyT w C d₀ rest) := by
    intro m; induction m with
    | zero => intro _ _ _ _ _; exact Nat.zero_le _
    | succ m ih =>
      intro hm d₀ rest hr hlen
      set x' := syracuseIter (m + 1) x
      set y' := syracuseIter (m + 2) x
      have hy'_eq : y' = syracuseStep x' := syracuseIter_succ' (m + 1) x
      have hx'_odd : x' % 2 = 1 := syracuseIter_odd hodd (m + 1)
      have hy'_odd : y' % 2 = 1 := syracuseIter_odd hodd (m + 2)
      have hmul : 2 ^ syracuseVal x' * y' = 3 * x' + 1 := by rw [hy'_eq]; exact syracuseVal_mul_syracuseStep x'
      obtain ⟨d₀', rest', hr', hlen', hlt'⟩ :=
        hstep (syracuseVal_pos_of_odd hx'_odd) (hv_all (m + 1) (by omega) (by omega)) hmul
          hx'_odd (hgt_all (m + 1) (by omega)) (h3_all (m + 1) (by omega))
          hy'_odd (hgt_all (m + 2) (by omega)) (h3_all (m + 2) (by omega))
          hr hlen (hwt_all (m + 1) (by omega) (by omega))
      have hm_le := ih (by omega) hr' hlen'
      omega
  set yM := syracuseIter (M + 2) x
  have hyM_cop : (yM : ℤ) % 3 ≠ 0 := by have h3y := h3_all (M + 2) (by omega); change yM % 3 ≠ 0 at h3y; omega
  have henc := tnafEncode_sound (C := C) hw hyM_cop
  have henc_len : (tnafEncode w C (yM : ℤ)).2.length + 1 ≤ W := by
    have hlen1 := (tRealizes_props hw hCw henc).2.2.2.1
    have hwt1 := hwt_all (M + 2) (by omega) le_rfl
    change tnafWeight w (yM : ℤ) ≤ W at hwt1
    omega
  have hge := hclimb (M + 1) le_rfl henc henc_len
  have hle := RankBst.get_le_of_maxLe hmax (keyT w C (tnafEncode w C (yM : ℤ)).1 (tnafEncode w C (yM : ℤ)).2)
  omega

/-- Immediate ALL-`K` cycle corollary of backward `t`-NAF all-orbit escape! -/
theorem all_K_cycle_of_tnaf_bwd_escape {w W Vmax M : ℕ}
    (hesc : ∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ M + 2,
      syracuseIter i x = 1 ∨
      (1 ≤ i ∧ W + 1 ≤ tnafWeight w (syracuseIter i x : ℤ)) ∨
      (1 ≤ i ∧ Vmax + 1 ≤ syracuseVal (syracuseIter i x)))
    {K n₀ : ℕ} (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    (∃ j < K, W + 1 ≤ tnafWeight w (syracuseIter j n₀ : ℤ)) ∨
    (∃ j < K, Vmax + 1 ≤ syracuseVal (syracuseIter j n₀)) := by
  have hper : ∀ m, syracuseIter m n₀ = syracuseIter (m % K) n₀ := by
    intro m
    have hmul : ∀ q r, syracuseIter (q * K + r) n₀ = syracuseIter r n₀ := by
      intro q; induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        rw [show (q + 1) * K + r = (q * K + r) + K by ring, syracuseIter_add, hcyc, ih]
    have hdiv := (Nat.div_add_mod m K).symm
    conv_lhs => rw [hdiv, mul_comm]
    exact hmul (m / K) (m % K)
  have hne1 : ∀ m, syracuseIter m n₀ ≠ 1 := by
    intro m h1
    have hfix : ∀ t, syracuseIter t 1 = 1 := by
      intro t; induction t with | zero => rfl | succ t ih => rw [syracuseIter, ih]; decide
    have hm1 : syracuseIter (m % K) n₀ = 1 := by rw [← hper m]; exact h1
    have hstep1 : syracuseIter K n₀ = syracuseIter (K - m % K) (syracuseIter (m % K) n₀) := by
      rw [← syracuseIter_add, Nat.sub_add_cancel (le_of_lt (Nat.mod_lt m hK))]
    rw [hcyc, hm1, hfix] at hstep1; omega
  obtain ⟨i, _, hi⟩ := hesc n₀ hodd hgt
  rcases hi with h1 | ⟨_, hw⟩ | ⟨_, hv⟩
  · exact absurd h1 (hne1 i)
  · exact Or.inl ⟨i % K, Nat.mod_lt i hK, by rwa [hper i] at hw⟩
  · exact Or.inr ⟨i % K, Nat.mod_lt i hK, by rwa [hper i] at hv⟩

end PureNatTNAFEngine

/-! ## §4. Three One-Million (`v ≤ 20 = 1,048,576`) Backward `t`-NAF World-Record Strict-DAGs (`tNAF_2`, `tNAF_3`, `tNAF_4`) -/

section BackwardTNAFWorldRecords

-- tnaf2: w=2 C=16 W=3 Vmax=20 | nz=2885 ed=3282 max=20
private def tnaf2Tree_L_L_L : RankBst := (.node 90916 2 (.node 1416 1 (.node 949 1 (.node 689 3 (.node 637 13 (.node 607 12 (.node 176 6 (.node 166 6 (.node 156 14 .leaf .leaf) .leaf) (.node 466 2 (.node 456 10 .leaf .leaf) .leaf)) (.node 619 9 (.node 617 8 (.node 609 7 .leaf .leaf) .leaf) (.node 629 12 (.node 627 10 .leaf .leaf) .leaf))) (.node 667 4 (.node 649 3 (.node 647 8 (.node 639 7 .leaf .leaf) .leaf) (.node 659 3 (.node 657 4 .leaf .leaf) .leaf)) (.node 679 3 (.node 677 4 (.node 669 3 .leaf .leaf) .leaf) (.node 687 4 .leaf .leaf)))) (.node 747 4 (.node 719 3 (.node 707 4 (.node 699 3 (.node 697 4 .leaf .leaf) .leaf) (.node 717 4 (.node 709 3 .leaf .leaf) .leaf)) (.node 737 4 (.node 729 3 (.node 727 4 .leaf .leaf) .leaf) (.node 746 5 (.node 739 3 .leaf .leaf) .leaf))) (.node 927 4 (.node 909 9 (.node 907 9 (.node 749 3 .leaf .leaf) .leaf) (.node 919 3 (.node 917 4 .leaf .leaf) .leaf)) (.node 939 1 (.node 937 3 (.node 929 1 .leaf .leaf) .leaf) (.node 947 2 .leaf .leaf))))) (.node 1066 10 (.node 1009 1 (.node 979 1 (.node 967 2 (.node 959 1 (.node 957 2 .leaf .leaf) .leaf) (.node 977 2 (.node 969 1 .leaf .leaf) .leaf)) (.node 997 2 (.node 989 1 (.node 987 2 .leaf .leaf) .leaf) (.node 1007 2 (.node 999 1 .leaf .leaf) .leaf))) (.node 1039 1 (.node 1027 2 (.node 1019 1 (.node 1017 2 .leaf .leaf) .leaf) (.node 1037 2 (.node 1029 1 .leaf .leaf) .leaf)) (.node 1049 1 (.node 1047 2 (.node 1046 2 .leaf .leaf) .leaf) (.node 1056 11 .leaf .leaf)))) (.node 1176 3 (.node 1126 3 (.node 1096 4 (.node 1086 5 (.node 1076 5 .leaf .leaf) .leaf) (.node 1116 3 (.node 1106 3 .leaf .leaf) .leaf)) (.node 1156 3 (.node 1146 3 (.node 1136 3 .leaf .leaf) .leaf) (.node 1166 3 .leaf .leaf))) (.node 1366 5 (.node 1197 2 (.node 1196 3 (.node 1186 3 .leaf .leaf) .leaf) (.node 1356 13 (.node 1199 2 .leaf .leaf) .leaf)) (.node 1396 1 (.node 1386 1 (.node 1376 3 .leaf .leaf) .leaf) (.node 1406 1 .leaf .leaf)))))) (.node 90207 1 (.node 25056 1 (.node 23407 1 (.node 1476 1 (.node 1446 1 (.node 1436 1 (.node 1426 1 .leaf .leaf) .leaf) (.node 1466 1 (.node 1456 1 .leaf .leaf) .leaf)) (.node 22656 4 (.node 1496 1 (.node 1486 1 .leaf .leaf) .leaf) (.node 22956 5 (.node 22666 3 .leaf .leaf) .leaf))) (.node 24166 2 (.node 23866 2 (.node 23856 2 (.node 23556 9 .leaf .leaf) .leaf) (.node 24156 2 (.node 23876 1 .leaf .leaf) .leaf)) (.node 24607 1 (.node 24456 1 (.node 24176 1 .leaf .leaf) .leaf) (.node 24609 1 .leaf .leaf)))) (.node 69456 1 (.node 68556 2 (.node 67656 6 (.node 25366 1 (.node 25066 1 .leaf .leaf) .leaf) (.node 67956 2 (.node 67666 5 .leaf .leaf) .leaf)) (.node 69156 1 (.node 68866 1 (.node 68566 1 .leaf .leaf) .leaf) (.node 69166 2 .leaf .leaf))) (.node 90167 6 (.node 70656 1 (.node 70366 1 (.node 70356 1 .leaf .leaf) .leaf) (.node 90159 4 (.node 90157 6 .leaf .leaf) .leaf)) (.node 90187 1 (.node 90177 1 (.node 90169 1 .leaf .leaf) .leaf) (.node 90197 1 .leaf .leaf))))) (.node 90567 1 (.node 90459 4 (.node 90267 1 (.node 90237 1 (.node 90227 1 (.node 90217 1 .leaf .leaf) .leaf) (.node 90257 1 (.node 90247 1 .leaf .leaf) .leaf)) (.node 90296 2 (.node 90287 1 (.node 90277 1 .leaf .leaf) .leaf) (.node 90457 10 (.node 90297 1 .leaf .leaf) .leaf))) (.node 90517 1 (.node 90487 1 (.node 90477 1 (.node 90467 3 .leaf .leaf) .leaf) (.node 90507 1 (.node 90497 1 .leaf .leaf) .leaf)) (.node 90547 1 (.node 90537 1 (.node 90527 1 .leaf .leaf) .leaf) (.node 90557 1 .leaf .leaf)))) (.node 90666 2 (.node 90616 18 (.node 90596 1 (.node 90587 1 (.node 90577 1 .leaf .leaf) .leaf) (.node 90606 8 (.node 90597 1 .leaf .leaf) .leaf)) (.node 90646 2 (.node 90636 2 (.node 90626 4 .leaf .leaf) .leaf) (.node 90656 2 .leaf .leaf))) (.node 90726 2 (.node 90696 2 (.node 90686 2 (.node 90676 2 .leaf .leaf) .leaf) (.node 90716 2 (.node 90706 2 .leaf .leaf) .leaf)) (.node 90747 1 (.node 90746 2 (.node 90736 2 .leaf .leaf) .leaf) (.node 90906 6 .leaf .leaf))))))) (.node 92456 2 (.node 91457 1 (.node 91117 1 (.node 91036 1 (.node 90976 1 (.node 90946 1 (.node 90936 1 (.node 90926 1 .leaf .leaf) .leaf) (.node 90966 1 (.node 90956 1 .leaf .leaf) .leaf)) (.node 91006 1 (.node 90996 1 (.node 90986 1 .leaf .leaf) .leaf) (.node 91026 1 (.node 91016 1 .leaf .leaf) .leaf))) (.node 91077 1 (.node 91057 6 (.node 91047 1 (.node 91046 1 .leaf .leaf) .leaf) (.node 91067 3 (.node 91059 2 .leaf .leaf) .leaf)) (.node 91097 1 (.node 91089 1 (.node 91087 1 .leaf .leaf) .leaf) (.node 91107 1 .leaf .leaf)))) (.node 91359 1 (.node 91177 1 (.node 91147 1 (.node 91137 1 (.node 91127 1 .leaf .leaf) .leaf) (.node 91167 1 (.node 91157 1 .leaf .leaf) .leaf)) (.node 91197 1 (.node 91196 2 (.node 91187 1 .leaf .leaf) .leaf) (.node 91357 3 .leaf .leaf))) (.node 91407 1 (.node 91377 1 (.node 91369 1 (.node 91367 1 .leaf .leaf) .leaf) (.node 91397 1 (.node 91387 1 .leaf .leaf) .leaf)) (.node 91437 1 (.node 91427 1 (.node 91417 1 .leaf .leaf) .leaf) (.node 91447 1 .leaf .leaf))))) (.node 92097 1 (.node 91997 1 (.node 91657 3 (.node 91487 1 (.node 91477 1 (.node 91467 1 .leaf .leaf) .leaf) (.node 91497 1 (.node 91496 1 .leaf .leaf) .leaf)) (.node 91967 2 (.node 91959 2 (.node 91957 5 .leaf .leaf) .leaf) (.node 91987 1 (.node 91977 1 .leaf .leaf) .leaf))) (.node 92057 1 (.node 92027 1 (.node 92017 1 (.node 92007 1 .leaf .leaf) .leaf) (.node 92047 1 (.node 92037 1 .leaf .leaf) .leaf)) (.node 92087 1 (.node 92077 1 (.node 92067 1 .leaf .leaf) .leaf) (.node 92096 2 .leaf .leaf)))) (.node 92206 2 (.node 92156 2 (.node 92126 2 (.node 92116 4 (.node 92106 11 .leaf .leaf) .leaf) (.node 92146 2 (.node 92136 2 .leaf .leaf) .leaf)) (.node 92186 2 (.node 92176 2 (.node 92166 2 .leaf .leaf) .leaf) (.node 92196 2 .leaf .leaf))) (.node 92406 7 (.node 92236 2 (.node 92226 2 (.node 92216 2 .leaf .leaf) .leaf) (.node 92247 1 (.node 92246 2 .leaf .leaf) .leaf)) (.node 92436 2 (.node 92426 2 (.node 92416 4 .leaf .leaf) .leaf) (.node 92446 2 .leaf .leaf)))))) (.node 93597 1 (.node 92667 1 (.node 92559 1 (.node 92516 2 (.node 92486 2 (.node 92476 2 (.node 92466 2 .leaf .leaf) .leaf) (.node 92506 2 (.node 92496 2 .leaf .leaf) .leaf)) (.node 92546 2 (.node 92536 2 (.node 92526 2 .leaf .leaf) .leaf) (.node 92557 2 (.node 92547 1 .leaf .leaf) .leaf))) (.node 92617 1 (.node 92587 1 (.node 92577 1 (.node 92567 2 .leaf .leaf) .leaf) (.node 92607 1 (.node 92597 1 .leaf .leaf) .leaf)) (.node 92647 1 (.node 92637 1 (.node 92627 1 .leaf .leaf) .leaf) (.node 92657 1 .leaf .leaf)))) (.node 93497 1 (.node 93157 5 (.node 92696 2 (.node 92687 1 (.node 92677 1 .leaf .leaf) .leaf) (.node 92859 5 (.node 92697 1 .leaf .leaf) .leaf)) (.node 93477 1 (.node 93467 1 (.node 93457 1 .leaf .leaf) .leaf) (.node 93487 1 .leaf .leaf))) (.node 93557 1 (.node 93527 1 (.node 93517 1 (.node 93507 1 .leaf .leaf) .leaf) (.node 93547 1 (.node 93537 1 .leaf .leaf) .leaf)) (.node 93587 1 (.node 93577 1 (.node 93567 1 .leaf .leaf) .leaf) (.node 93596 1 .leaf .leaf))))) (.node 93966 2 (.node 93716 2 (.node 93656 2 (.node 93626 2 (.node 93616 3 (.node 93606 6 .leaf .leaf) .leaf) (.node 93646 2 (.node 93636 2 .leaf .leaf) .leaf)) (.node 93686 2 (.node 93676 2 (.node 93666 2 .leaf .leaf) .leaf) (.node 93706 2 (.node 93696 2 .leaf .leaf) .leaf))) (.node 93916 3 (.node 93746 2 (.node 93736 2 (.node 93726 2 .leaf .leaf) .leaf) (.node 93906 3 (.node 93747 1 .leaf .leaf) .leaf)) (.node 93946 2 (.node 93936 2 (.node 93926 2 .leaf .leaf) .leaf) (.node 93956 2 .leaf .leaf)))) (.node 94067 1 (.node 94026 2 (.node 93996 2 (.node 93986 2 (.node 93976 2 .leaf .leaf) .leaf) (.node 94016 2 (.node 94006 2 .leaf .leaf) .leaf)) (.node 94047 1 (.node 94046 2 (.node 94036 2 .leaf .leaf) .leaf) (.node 94057 6 .leaf .leaf))) (.node 94127 1 (.node 94097 1 (.node 94087 1 (.node 94077 1 .leaf .leaf) .leaf) (.node 94117 1 (.node 94107 1 .leaf .leaf) .leaf)) (.node 94157 1 (.node 94147 1 (.node 94137 1 .leaf .leaf) .leaf) (.node 94167 1 .leaf .leaf))))))))
private def tnaf2Tree_L_L_R : RankBst := (.node 98516 2 (.node 96636 2 (.node 95486 2 (.node 95116 2 (.node 95017 1 (.node 94957 1 (.node 94197 1 (.node 94196 1 (.node 94187 1 .leaf .leaf) .leaf) (.node 94657 4 (.node 94359 3 .leaf .leaf) .leaf)) (.node 94987 1 (.node 94977 1 (.node 94967 1 .leaf .leaf) .leaf) (.node 95007 1 (.node 94997 1 .leaf .leaf) .leaf))) (.node 95077 1 (.node 95047 1 (.node 95037 1 (.node 95027 1 .leaf .leaf) .leaf) (.node 95067 1 (.node 95057 1 .leaf .leaf) .leaf)) (.node 95097 1 (.node 95096 1 (.node 95087 1 .leaf .leaf) .leaf) (.node 95106 2 .leaf .leaf)))) (.node 95236 2 (.node 95176 2 (.node 95146 2 (.node 95136 2 (.node 95126 2 .leaf .leaf) .leaf) (.node 95166 2 (.node 95156 2 .leaf .leaf) .leaf)) (.node 95206 2 (.node 95196 2 (.node 95186 2 .leaf .leaf) .leaf) (.node 95226 2 (.node 95216 2 .leaf .leaf) .leaf))) (.node 95436 2 (.node 95406 7 (.node 95247 1 (.node 95246 2 .leaf .leaf) .leaf) (.node 95426 2 (.node 95416 2 .leaf .leaf) .leaf)) (.node 95466 2 (.node 95456 2 (.node 95446 2 .leaf .leaf) .leaf) (.node 95476 2 .leaf .leaf))))) (.node 95697 1 (.node 95597 1 (.node 95546 2 (.node 95516 2 (.node 95506 2 (.node 95496 2 .leaf .leaf) .leaf) (.node 95536 2 (.node 95526 2 .leaf .leaf) .leaf)) (.node 95567 1 (.node 95557 4 (.node 95547 1 .leaf .leaf) .leaf) (.node 95587 1 (.node 95577 1 .leaf .leaf) .leaf))) (.node 95657 1 (.node 95627 1 (.node 95617 1 (.node 95607 1 .leaf .leaf) .leaf) (.node 95647 1 (.node 95637 1 .leaf .leaf) .leaf)) (.node 95687 1 (.node 95677 1 (.node 95667 1 .leaf .leaf) .leaf) (.node 95696 1 .leaf .leaf)))) (.node 96537 1 (.node 96487 1 (.node 96457 1 (.node 96157 3 (.node 95859 3 .leaf .leaf) .leaf) (.node 96477 1 (.node 96467 1 .leaf .leaf) .leaf)) (.node 96517 1 (.node 96507 1 (.node 96497 1 .leaf .leaf) .leaf) (.node 96527 1 .leaf .leaf))) (.node 96596 1 (.node 96567 1 (.node 96557 1 (.node 96547 1 .leaf .leaf) .leaf) (.node 96587 1 (.node 96577 1 .leaf .leaf) .leaf)) (.node 96616 2 (.node 96606 2 (.node 96597 1 .leaf .leaf) .leaf) (.node 96626 2 .leaf .leaf)))))) (.node 97359 3 (.node 97006 2 (.node 96747 1 (.node 96696 2 (.node 96666 2 (.node 96656 2 (.node 96646 2 .leaf .leaf) .leaf) (.node 96686 2 (.node 96676 2 .leaf .leaf) .leaf)) (.node 96726 2 (.node 96716 2 (.node 96706 2 .leaf .leaf) .leaf) (.node 96746 2 (.node 96736 2 .leaf .leaf) .leaf))) (.node 96956 2 (.node 96926 2 (.node 96916 2 (.node 96906 5 .leaf .leaf) .leaf) (.node 96946 2 (.node 96936 2 .leaf .leaf) .leaf)) (.node 96986 2 (.node 96976 2 (.node 96966 2 .leaf .leaf) .leaf) (.node 96996 2 .leaf .leaf)))) (.node 97107 1 (.node 97057 4 (.node 97036 2 (.node 97026 2 (.node 97016 2 .leaf .leaf) .leaf) (.node 97047 1 (.node 97046 2 .leaf .leaf) .leaf)) (.node 97087 1 (.node 97077 1 (.node 97067 1 .leaf .leaf) .leaf) (.node 97097 1 .leaf .leaf))) (.node 97167 1 (.node 97137 1 (.node 97127 1 (.node 97117 1 .leaf .leaf) .leaf) (.node 97157 1 (.node 97147 1 .leaf .leaf) .leaf)) (.node 97196 1 (.node 97187 1 (.node 97177 1 .leaf .leaf) .leaf) (.node 97197 1 .leaf .leaf))))) (.node 98156 2 (.node 98057 1 (.node 97997 1 (.node 97967 1 (.node 97957 1 (.node 97657 3 .leaf .leaf) .leaf) (.node 97987 1 (.node 97977 1 .leaf .leaf) .leaf)) (.node 98027 1 (.node 98017 1 (.node 98007 1 .leaf .leaf) .leaf) (.node 98047 1 (.node 98037 1 .leaf .leaf) .leaf))) (.node 98106 2 (.node 98087 1 (.node 98077 1 (.node 98067 1 .leaf .leaf) .leaf) (.node 98097 1 (.node 98096 1 .leaf .leaf) .leaf)) (.node 98136 2 (.node 98126 2 (.node 98116 2 .leaf .leaf) .leaf) (.node 98146 2 .leaf .leaf)))) (.node 98406 5 (.node 98216 2 (.node 98186 2 (.node 98176 2 (.node 98166 2 .leaf .leaf) .leaf) (.node 98206 2 (.node 98196 2 .leaf .leaf) .leaf)) (.node 98246 2 (.node 98236 2 (.node 98226 2 .leaf .leaf) .leaf) (.node 98247 1 .leaf .leaf))) (.node 98466 2 (.node 98436 2 (.node 98426 2 (.node 98416 2 .leaf .leaf) .leaf) (.node 98456 2 (.node 98446 2 .leaf .leaf) .leaf)) (.node 98496 2 (.node 98486 2 (.node 98476 2 .leaf .leaf) .leaf) (.node 98506 2 .leaf .leaf))))))) (.node 100967 1 (.node 99666 2 (.node 99457 1 (.node 98627 1 (.node 98567 1 (.node 98546 2 (.node 98536 2 (.node 98526 2 .leaf .leaf) .leaf) (.node 98557 4 (.node 98547 1 .leaf .leaf) .leaf)) (.node 98597 1 (.node 98587 1 (.node 98577 1 .leaf .leaf) .leaf) (.node 98617 1 (.node 98607 1 .leaf .leaf) .leaf))) (.node 98687 1 (.node 98657 1 (.node 98647 1 (.node 98637 1 .leaf .leaf) .leaf) (.node 98677 1 (.node 98667 1 .leaf .leaf) .leaf)) (.node 98859 3 (.node 98697 1 (.node 98696 1 .leaf .leaf) .leaf) (.node 99157 3 .leaf .leaf)))) (.node 99567 1 (.node 99517 1 (.node 99487 1 (.node 99477 1 (.node 99467 1 .leaf .leaf) .leaf) (.node 99507 1 (.node 99497 1 .leaf .leaf) .leaf)) (.node 99547 1 (.node 99537 1 (.node 99527 1 .leaf .leaf) .leaf) (.node 99557 1 .leaf .leaf))) (.node 99616 2 (.node 99596 1 (.node 99587 1 (.node 99577 1 .leaf .leaf) .leaf) (.node 99606 2 (.node 99597 1 .leaf .leaf) .leaf)) (.node 99646 2 (.node 99636 2 (.node 99626 2 .leaf .leaf) .leaf) (.node 99656 2 .leaf .leaf))))) (.node 100036 2 (.node 99926 2 (.node 99726 2 (.node 99696 2 (.node 99686 2 (.node 99676 2 .leaf .leaf) .leaf) (.node 99716 2 (.node 99706 2 .leaf .leaf) .leaf)) (.node 99747 1 (.node 99746 2 (.node 99736 2 .leaf .leaf) .leaf) (.node 99916 2 (.node 99906 5 .leaf .leaf) .leaf))) (.node 99986 2 (.node 99956 2 (.node 99946 2 (.node 99936 2 .leaf .leaf) .leaf) (.node 99976 2 (.node 99966 2 .leaf .leaf) .leaf)) (.node 100016 2 (.node 100006 2 (.node 99996 2 .leaf .leaf) .leaf) (.node 100026 2 .leaf .leaf)))) (.node 100137 1 (.node 100087 1 (.node 100057 4 (.node 100047 1 (.node 100046 2 .leaf .leaf) .leaf) (.node 100077 1 (.node 100067 1 .leaf .leaf) .leaf)) (.node 100117 1 (.node 100107 1 (.node 100097 1 .leaf .leaf) .leaf) (.node 100127 1 .leaf .leaf))) (.node 100196 1 (.node 100167 1 (.node 100157 1 (.node 100147 1 .leaf .leaf) .leaf) (.node 100187 1 (.node 100177 1 .leaf .leaf) .leaf)) (.node 100657 3 (.node 100359 3 (.node 100197 1 .leaf .leaf) .leaf) (.node 100957 1 .leaf .leaf)))))) (.node 101546 2 (.node 101186 2 (.node 101087 1 (.node 101027 1 (.node 100997 1 (.node 100987 1 (.node 100977 1 .leaf .leaf) .leaf) (.node 101017 1 (.node 101007 1 .leaf .leaf) .leaf)) (.node 101057 1 (.node 101047 1 (.node 101037 1 .leaf .leaf) .leaf) (.node 101077 1 (.node 101067 1 .leaf .leaf) .leaf))) (.node 101136 2 (.node 101106 2 (.node 101097 1 (.node 101096 1 .leaf .leaf) .leaf) (.node 101126 2 (.node 101116 2 .leaf .leaf) .leaf)) (.node 101166 2 (.node 101156 2 (.node 101146 2 .leaf .leaf) .leaf) (.node 101176 2 .leaf .leaf)))) (.node 101436 2 (.node 101246 2 (.node 101216 2 (.node 101206 2 (.node 101196 2 .leaf .leaf) .leaf) (.node 101236 2 (.node 101226 2 .leaf .leaf) .leaf)) (.node 101416 2 (.node 101406 5 (.node 101247 1 .leaf .leaf) .leaf) (.node 101426 2 .leaf .leaf))) (.node 101496 2 (.node 101466 2 (.node 101456 2 (.node 101446 2 .leaf .leaf) .leaf) (.node 101486 2 (.node 101476 2 .leaf .leaf) .leaf)) (.node 101526 2 (.node 101516 2 (.node 101506 2 .leaf .leaf) .leaf) (.node 101536 2 .leaf .leaf))))) (.node 102487 1 (.node 101657 1 (.node 101597 1 (.node 101567 1 (.node 101557 4 (.node 101547 1 .leaf .leaf) .leaf) (.node 101587 1 (.node 101577 1 .leaf .leaf) .leaf)) (.node 101627 1 (.node 101617 1 (.node 101607 1 .leaf .leaf) .leaf) (.node 101647 1 (.node 101637 1 .leaf .leaf) .leaf))) (.node 101859 3 (.node 101687 1 (.node 101677 1 (.node 101667 1 .leaf .leaf) .leaf) (.node 101697 1 (.node 101696 1 .leaf .leaf) .leaf)) (.node 102467 1 (.node 102457 1 (.node 102157 3 .leaf .leaf) .leaf) (.node 102477 1 .leaf .leaf)))) (.node 102596 1 (.node 102547 1 (.node 102517 1 (.node 102507 1 (.node 102497 1 .leaf .leaf) .leaf) (.node 102537 1 (.node 102527 1 .leaf .leaf) .leaf)) (.node 102577 1 (.node 102567 1 (.node 102557 1 .leaf .leaf) .leaf) (.node 102587 1 .leaf .leaf))) (.node 102646 2 (.node 102616 2 (.node 102606 2 (.node 102597 1 .leaf .leaf) .leaf) (.node 102636 2 (.node 102626 2 .leaf .leaf) .leaf)) (.node 102676 2 (.node 102666 2 (.node 102656 2 .leaf .leaf) .leaf) (.node 102686 2 .leaf .leaf))))))))
private def tnaf2Tree_L_R_L : RankBst := (.node 107037 1 (.node 104577 1 (.node 104007 1 (.node 103057 4 (.node 102956 2 (.node 102747 1 (.node 102726 2 (.node 102716 2 (.node 102706 2 .leaf .leaf) .leaf) (.node 102746 2 (.node 102736 2 .leaf .leaf) .leaf)) (.node 102926 2 (.node 102916 2 (.node 102906 5 .leaf .leaf) .leaf) (.node 102946 2 (.node 102936 2 .leaf .leaf) .leaf))) (.node 103016 2 (.node 102986 2 (.node 102976 2 (.node 102966 2 .leaf .leaf) .leaf) (.node 103006 2 (.node 102996 2 .leaf .leaf) .leaf)) (.node 103046 2 (.node 103036 2 (.node 103026 2 .leaf .leaf) .leaf) (.node 103047 1 .leaf .leaf)))) (.node 103177 1 (.node 103117 1 (.node 103087 1 (.node 103077 1 (.node 103067 1 .leaf .leaf) .leaf) (.node 103107 1 (.node 103097 1 .leaf .leaf) .leaf)) (.node 103147 1 (.node 103137 1 (.node 103127 1 .leaf .leaf) .leaf) (.node 103167 1 (.node 103157 1 .leaf .leaf) .leaf))) (.node 103957 1 (.node 103197 1 (.node 103196 1 (.node 103187 1 .leaf .leaf) .leaf) (.node 103657 3 (.node 103359 3 .leaf .leaf) .leaf)) (.node 103987 1 (.node 103977 1 (.node 103967 1 .leaf .leaf) .leaf) (.node 103997 1 .leaf .leaf))))) (.node 104226 2 (.node 104116 2 (.node 104067 1 (.node 104037 1 (.node 104027 1 (.node 104017 1 .leaf .leaf) .leaf) (.node 104057 1 (.node 104047 1 .leaf .leaf) .leaf)) (.node 104096 1 (.node 104087 1 (.node 104077 1 .leaf .leaf) .leaf) (.node 104106 2 (.node 104097 1 .leaf .leaf) .leaf))) (.node 104176 2 (.node 104146 2 (.node 104136 2 (.node 104126 2 .leaf .leaf) .leaf) (.node 104166 2 (.node 104156 2 .leaf .leaf) .leaf)) (.node 104206 2 (.node 104196 2 (.node 104186 2 .leaf .leaf) .leaf) (.node 104216 2 .leaf .leaf)))) (.node 104476 2 (.node 104426 2 (.node 104247 1 (.node 104246 2 (.node 104236 2 .leaf .leaf) .leaf) (.node 104416 2 (.node 104406 5 .leaf .leaf) .leaf)) (.node 104456 2 (.node 104446 2 (.node 104436 2 .leaf .leaf) .leaf) (.node 104466 2 .leaf .leaf))) (.node 104536 2 (.node 104506 2 (.node 104496 2 (.node 104486 2 .leaf .leaf) .leaf) (.node 104526 2 (.node 104516 2 .leaf .leaf) .leaf)) (.node 104557 4 (.node 104547 1 (.node 104546 2 .leaf .leaf) .leaf) (.node 104567 1 .leaf .leaf)))))) (.node 105736 2 (.node 105527 1 (.node 104696 1 (.node 104637 1 (.node 104607 1 (.node 104597 1 (.node 104587 1 .leaf .leaf) .leaf) (.node 104627 1 (.node 104617 1 .leaf .leaf) .leaf)) (.node 104667 1 (.node 104657 1 (.node 104647 1 .leaf .leaf) .leaf) (.node 104687 1 (.node 104677 1 .leaf .leaf) .leaf))) (.node 105477 1 (.node 105157 3 (.node 104859 3 (.node 104697 1 .leaf .leaf) .leaf) (.node 105467 1 (.node 105457 1 .leaf .leaf) .leaf)) (.node 105507 1 (.node 105497 1 (.node 105487 1 .leaf .leaf) .leaf) (.node 105517 1 .leaf .leaf)))) (.node 105626 2 (.node 105587 1 (.node 105557 1 (.node 105547 1 (.node 105537 1 .leaf .leaf) .leaf) (.node 105577 1 (.node 105567 1 .leaf .leaf) .leaf)) (.node 105606 2 (.node 105597 1 (.node 105596 1 .leaf .leaf) .leaf) (.node 105616 2 .leaf .leaf))) (.node 105686 2 (.node 105656 2 (.node 105646 2 (.node 105636 2 .leaf .leaf) .leaf) (.node 105676 2 (.node 105666 2 .leaf .leaf) .leaf)) (.node 105716 2 (.node 105706 2 (.node 105696 2 .leaf .leaf) .leaf) (.node 105726 2 .leaf .leaf))))) (.node 106097 1 (.node 105996 2 (.node 105936 2 (.node 105906 5 (.node 105747 1 (.node 105746 2 .leaf .leaf) .leaf) (.node 105926 2 (.node 105916 2 .leaf .leaf) .leaf)) (.node 105966 2 (.node 105956 2 (.node 105946 2 .leaf .leaf) .leaf) (.node 105986 2 (.node 105976 2 .leaf .leaf) .leaf))) (.node 106047 1 (.node 106026 2 (.node 106016 2 (.node 106006 2 .leaf .leaf) .leaf) (.node 106046 2 (.node 106036 2 .leaf .leaf) .leaf)) (.node 106077 1 (.node 106067 1 (.node 106057 4 .leaf .leaf) .leaf) (.node 106087 1 .leaf .leaf)))) (.node 106197 1 (.node 106157 1 (.node 106127 1 (.node 106117 1 (.node 106107 1 .leaf .leaf) .leaf) (.node 106147 1 (.node 106137 1 .leaf .leaf) .leaf)) (.node 106187 1 (.node 106177 1 (.node 106167 1 .leaf .leaf) .leaf) (.node 106196 1 .leaf .leaf))) (.node 106987 1 (.node 106957 1 (.node 106657 3 (.node 106359 3 .leaf .leaf) .leaf) (.node 106977 1 (.node 106967 1 .leaf .leaf) .leaf)) (.node 107017 1 (.node 107007 1 (.node 106997 1 .leaf .leaf) .leaf) (.node 107027 1 .leaf .leaf))))))) (.node 108906 5 (.node 107607 1 (.node 107247 1 (.node 107146 2 (.node 107096 1 (.node 107067 1 (.node 107057 1 (.node 107047 1 .leaf .leaf) .leaf) (.node 107087 1 (.node 107077 1 .leaf .leaf) .leaf)) (.node 107116 2 (.node 107106 2 (.node 107097 1 .leaf .leaf) .leaf) (.node 107136 2 (.node 107126 2 .leaf .leaf) .leaf))) (.node 107206 2 (.node 107176 2 (.node 107166 2 (.node 107156 2 .leaf .leaf) .leaf) (.node 107196 2 (.node 107186 2 .leaf .leaf) .leaf)) (.node 107236 2 (.node 107226 2 (.node 107216 2 .leaf .leaf) .leaf) (.node 107246 2 .leaf .leaf)))) (.node 107506 2 (.node 107456 2 (.node 107426 2 (.node 107416 2 (.node 107406 5 .leaf .leaf) .leaf) (.node 107446 2 (.node 107436 2 .leaf .leaf) .leaf)) (.node 107486 2 (.node 107476 2 (.node 107466 2 .leaf .leaf) .leaf) (.node 107496 2 .leaf .leaf))) (.node 107557 4 (.node 107536 2 (.node 107526 2 (.node 107516 2 .leaf .leaf) .leaf) (.node 107547 1 (.node 107546 2 .leaf .leaf) .leaf)) (.node 107587 1 (.node 107577 1 (.node 107567 1 .leaf .leaf) .leaf) (.node 107597 1 .leaf .leaf))))) (.node 108557 1 (.node 108157 3 (.node 107667 1 (.node 107637 1 (.node 107627 1 (.node 107617 1 .leaf .leaf) .leaf) (.node 107657 1 (.node 107647 1 .leaf .leaf) .leaf)) (.node 107696 1 (.node 107687 1 (.node 107677 1 .leaf .leaf) .leaf) (.node 107859 3 (.node 107697 1 .leaf .leaf) .leaf))) (.node 108507 1 (.node 108477 1 (.node 108467 1 (.node 108457 1 .leaf .leaf) .leaf) (.node 108497 1 (.node 108487 1 .leaf .leaf) .leaf)) (.node 108537 1 (.node 108527 1 (.node 108517 1 .leaf .leaf) .leaf) (.node 108547 1 .leaf .leaf)))) (.node 108656 2 (.node 108606 2 (.node 108587 1 (.node 108577 1 (.node 108567 1 .leaf .leaf) .leaf) (.node 108597 1 (.node 108596 1 .leaf .leaf) .leaf)) (.node 108636 2 (.node 108626 2 (.node 108616 2 .leaf .leaf) .leaf) (.node 108646 2 .leaf .leaf))) (.node 108716 2 (.node 108686 2 (.node 108676 2 (.node 108666 2 .leaf .leaf) .leaf) (.node 108706 2 (.node 108696 2 .leaf .leaf) .leaf)) (.node 108746 2 (.node 108736 2 (.node 108726 2 .leaf .leaf) .leaf) (.node 108747 1 .leaf .leaf)))))) (.node 110067 1 (.node 109127 1 (.node 109026 2 (.node 108966 2 (.node 108936 2 (.node 108926 2 (.node 108916 2 .leaf .leaf) .leaf) (.node 108956 2 (.node 108946 2 .leaf .leaf) .leaf)) (.node 108996 2 (.node 108986 2 (.node 108976 2 .leaf .leaf) .leaf) (.node 109016 2 (.node 109006 2 .leaf .leaf) .leaf))) (.node 109077 1 (.node 109047 1 (.node 109046 2 (.node 109036 2 .leaf .leaf) .leaf) (.node 109067 1 (.node 109057 4 .leaf .leaf) .leaf)) (.node 109107 1 (.node 109097 1 (.node 109087 1 .leaf .leaf) .leaf) (.node 109117 1 .leaf .leaf)))) (.node 109957 1 (.node 109187 1 (.node 109157 1 (.node 109147 1 (.node 109137 1 .leaf .leaf) .leaf) (.node 109177 1 (.node 109167 1 .leaf .leaf) .leaf)) (.node 109359 3 (.node 109197 1 (.node 109196 1 .leaf .leaf) .leaf) (.node 109657 3 .leaf .leaf))) (.node 110017 1 (.node 109987 1 (.node 109977 1 (.node 109967 1 .leaf .leaf) .leaf) (.node 110007 1 (.node 109997 1 .leaf .leaf) .leaf)) (.node 110047 1 (.node 110037 1 (.node 110027 1 .leaf .leaf) .leaf) (.node 110057 1 .leaf .leaf))))) (.node 110426 2 (.node 110176 2 (.node 110116 2 (.node 110096 1 (.node 110087 1 (.node 110077 1 .leaf .leaf) .leaf) (.node 110106 2 (.node 110097 1 .leaf .leaf) .leaf)) (.node 110146 2 (.node 110136 2 (.node 110126 2 .leaf .leaf) .leaf) (.node 110166 2 (.node 110156 2 .leaf .leaf) .leaf))) (.node 110236 2 (.node 110206 2 (.node 110196 2 (.node 110186 2 .leaf .leaf) .leaf) (.node 110226 2 (.node 110216 2 .leaf .leaf) .leaf)) (.node 110406 5 (.node 110247 1 (.node 110246 2 .leaf .leaf) .leaf) (.node 110416 2 .leaf .leaf)))) (.node 110536 2 (.node 110486 2 (.node 110456 2 (.node 110446 2 (.node 110436 2 .leaf .leaf) .leaf) (.node 110476 2 (.node 110466 2 .leaf .leaf) .leaf)) (.node 110516 2 (.node 110506 2 (.node 110496 2 .leaf .leaf) .leaf) (.node 110526 2 .leaf .leaf))) (.node 110587 1 (.node 110557 4 (.node 110547 1 (.node 110546 2 .leaf .leaf) .leaf) (.node 110577 1 (.node 110567 1 .leaf .leaf) .leaf)) (.node 110617 1 (.node 110607 1 (.node 110597 1 .leaf .leaf) .leaf) (.node 110627 1 .leaf .leaf))))))))
private def tnaf2Tree_L_R_R : RankBst := (.node 137126 1 (.node 111997 1 (.node 111626 2 (.node 111516 1 (.node 111457 1 (.node 110696 1 (.node 110667 1 (.node 110657 1 (.node 110647 1 .leaf .leaf) .leaf) (.node 110687 1 (.node 110677 1 .leaf .leaf) .leaf)) (.node 111156 6 (.node 110859 3 (.node 110697 1 .leaf .leaf) .leaf) (.node 111456 4 (.node 111157 3 .leaf .leaf) .leaf))) (.node 111487 1 (.node 111476 1 (.node 111467 1 (.node 111466 1 .leaf .leaf) .leaf) (.node 111486 1 (.node 111477 1 .leaf .leaf) .leaf)) (.node 111506 1 (.node 111497 1 (.node 111496 1 .leaf .leaf) .leaf) (.node 111507 1 .leaf .leaf)))) (.node 111567 1 (.node 111546 1 (.node 111527 1 (.node 111526 1 (.node 111517 1 .leaf .leaf) .leaf) (.node 111537 1 (.node 111536 1 .leaf .leaf) .leaf)) (.node 111557 1 (.node 111556 1 (.node 111547 1 .leaf .leaf) .leaf) (.node 111566 1 .leaf .leaf))) (.node 111597 1 (.node 111586 1 (.node 111577 1 (.node 111576 1 .leaf .leaf) .leaf) (.node 111596 1 (.node 111587 1 .leaf .leaf) .leaf)) (.node 111616 2 (.node 111607 1 (.node 111606 2 .leaf .leaf) .leaf) (.node 111617 1 .leaf .leaf))))) (.node 111737 1 (.node 111686 2 (.node 111656 2 (.node 111637 1 (.node 111636 2 (.node 111627 1 .leaf .leaf) .leaf) (.node 111647 1 (.node 111646 2 .leaf .leaf) .leaf)) (.node 111667 1 (.node 111666 2 (.node 111657 1 .leaf .leaf) .leaf) (.node 111677 1 (.node 111676 2 .leaf .leaf) .leaf))) (.node 111716 2 (.node 111697 1 (.node 111696 2 (.node 111687 1 .leaf .leaf) .leaf) (.node 111707 1 (.node 111706 2 .leaf .leaf) .leaf)) (.node 111727 1 (.node 111726 2 (.node 111717 1 .leaf .leaf) .leaf) (.node 111736 2 .leaf .leaf)))) (.node 111946 2 (.node 111917 1 (.node 111906 5 (.node 111747 1 (.node 111746 2 .leaf .leaf) .leaf) (.node 111916 2 (.node 111907 1 .leaf .leaf) .leaf)) (.node 111936 2 (.node 111927 1 (.node 111926 2 .leaf .leaf) .leaf) (.node 111937 1 .leaf .leaf))) (.node 111976 2 (.node 111957 1 (.node 111956 2 (.node 111947 1 .leaf .leaf) .leaf) (.node 111967 1 (.node 111966 2 .leaf .leaf) .leaf)) (.node 111987 1 (.node 111986 2 (.node 111977 1 .leaf .leaf) .leaf) (.node 111996 2 .leaf .leaf)))))) (.node 135457 2 (.node 112116 1 (.node 112057 4 (.node 112027 1 (.node 112016 2 (.node 112007 1 (.node 112006 2 .leaf .leaf) .leaf) (.node 112026 2 (.node 112017 1 .leaf .leaf) .leaf)) (.node 112046 2 (.node 112037 1 (.node 112036 2 .leaf .leaf) .leaf) (.node 112056 1 (.node 112047 1 .leaf .leaf) .leaf))) (.node 112087 1 (.node 112076 1 (.node 112067 1 (.node 112066 1 .leaf .leaf) .leaf) (.node 112086 1 (.node 112077 1 .leaf .leaf) .leaf)) (.node 112106 1 (.node 112097 1 (.node 112096 1 .leaf .leaf) .leaf) (.node 112107 1 .leaf .leaf)))) (.node 112167 1 (.node 112146 1 (.node 112127 1 (.node 112126 1 (.node 112117 1 .leaf .leaf) .leaf) (.node 112137 1 (.node 112136 1 .leaf .leaf) .leaf)) (.node 112157 1 (.node 112156 1 (.node 112147 1 .leaf .leaf) .leaf) (.node 112166 1 .leaf .leaf))) (.node 112197 1 (.node 112186 1 (.node 112177 1 (.node 112176 1 .leaf .leaf) .leaf) (.node 112196 1 (.node 112187 1 .leaf .leaf) .leaf)) (.node 135157 2 (.node 112359 3 (.node 112356 3 .leaf .leaf) .leaf) (.node 135159 2 .leaf .leaf))))) (.node 135946 1 (.node 135686 1 (.node 135626 1 (.node 135596 1 (.node 135467 3 (.node 135459 2 .leaf .leaf) .leaf) (.node 135616 1 (.node 135606 3 .leaf .leaf) .leaf)) (.node 135656 1 (.node 135646 1 (.node 135636 1 .leaf .leaf) .leaf) (.node 135676 1 (.node 135666 1 .leaf .leaf) .leaf))) (.node 135746 1 (.node 135716 1 (.node 135706 1 (.node 135696 1 .leaf .leaf) .leaf) (.node 135736 1 (.node 135726 1 .leaf .leaf) .leaf)) (.node 135926 1 (.node 135916 8 (.node 135906 14 .leaf .leaf) .leaf) (.node 135936 1 .leaf .leaf)))) (.node 136057 1 (.node 136006 1 (.node 135976 1 (.node 135966 1 (.node 135956 1 .leaf .leaf) .leaf) (.node 135996 1 (.node 135986 1 .leaf .leaf) .leaf)) (.node 136036 1 (.node 136026 1 (.node 136016 1 .leaf .leaf) .leaf) (.node 136046 1 .leaf .leaf))) (.node 136367 1 (.node 136196 1 (.node 136067 1 (.node 136059 1 .leaf .leaf) .leaf) (.node 136359 1 (.node 136357 4 .leaf .leaf) .leaf)) (.node 137106 3 (.node 136659 1 (.node 136657 2 .leaf .leaf) .leaf) (.node 137116 1 .leaf .leaf))))))) (.node 140516 1 (.node 138746 1 (.node 137506 1 (.node 137246 1 (.node 137186 1 (.node 137156 1 (.node 137146 1 (.node 137136 1 .leaf .leaf) .leaf) (.node 137176 1 (.node 137166 1 .leaf .leaf) .leaf)) (.node 137216 1 (.node 137206 1 (.node 137196 1 .leaf .leaf) .leaf) (.node 137236 1 (.node 137226 1 .leaf .leaf) .leaf))) (.node 137456 1 (.node 137426 1 (.node 137416 1 (.node 137406 2 .leaf .leaf) .leaf) (.node 137446 1 (.node 137436 1 .leaf .leaf) .leaf)) (.node 137486 1 (.node 137476 1 (.node 137466 1 .leaf .leaf) .leaf) (.node 137496 1 .leaf .leaf)))) (.node 138636 1 (.node 137859 1 (.node 137536 1 (.node 137526 1 (.node 137516 1 .leaf .leaf) .leaf) (.node 137557 2 (.node 137546 1 .leaf .leaf) .leaf)) (.node 138616 1 (.node 138606 2 (.node 138157 1 .leaf .leaf) .leaf) (.node 138626 1 .leaf .leaf))) (.node 138696 1 (.node 138666 1 (.node 138656 1 (.node 138646 1 .leaf .leaf) .leaf) (.node 138686 1 (.node 138676 1 .leaf .leaf) .leaf)) (.node 138726 1 (.node 138716 1 (.node 138706 1 .leaf .leaf) .leaf) (.node 138736 1 .leaf .leaf))))) (.node 140146 1 (.node 139016 1 (.node 138956 1 (.node 138926 1 (.node 138916 1 (.node 138906 2 .leaf .leaf) .leaf) (.node 138946 1 (.node 138936 1 .leaf .leaf) .leaf)) (.node 138986 1 (.node 138976 1 (.node 138966 1 .leaf .leaf) .leaf) (.node 139006 1 (.node 138996 1 .leaf .leaf) .leaf))) (.node 139657 1 (.node 139046 1 (.node 139036 1 (.node 139026 1 .leaf .leaf) .leaf) (.node 139359 1 (.node 139057 2 .leaf .leaf) .leaf)) (.node 140126 1 (.node 140116 1 (.node 140106 1 .leaf .leaf) .leaf) (.node 140136 1 .leaf .leaf)))) (.node 140406 2 (.node 140206 1 (.node 140176 1 (.node 140166 1 (.node 140156 1 .leaf .leaf) .leaf) (.node 140196 1 (.node 140186 1 .leaf .leaf) .leaf)) (.node 140236 1 (.node 140226 1 (.node 140216 1 .leaf .leaf) .leaf) (.node 140246 1 .leaf .leaf))) (.node 140466 1 (.node 140436 1 (.node 140426 1 (.node 140416 1 .leaf .leaf) .leaf) (.node 140456 1 (.node 140446 1 .leaf .leaf) .leaf)) (.node 140496 1 (.node 140486 1 (.node 140476 1 .leaf .leaf) .leaf) (.node 140506 1 .leaf .leaf)))))) (.node 143156 1 (.node 141916 1 (.node 141656 1 (.node 141157 1 (.node 140546 1 (.node 140536 1 (.node 140526 1 .leaf .leaf) .leaf) (.node 140859 1 (.node 140557 2 .leaf .leaf) .leaf)) (.node 141626 1 (.node 141616 1 (.node 141606 1 .leaf .leaf) .leaf) (.node 141646 1 (.node 141636 1 .leaf .leaf) .leaf))) (.node 141716 1 (.node 141686 1 (.node 141676 1 (.node 141666 1 .leaf .leaf) .leaf) (.node 141706 1 (.node 141696 1 .leaf .leaf) .leaf)) (.node 141746 1 (.node 141736 1 (.node 141726 1 .leaf .leaf) .leaf) (.node 141906 2 .leaf .leaf)))) (.node 142026 1 (.node 141976 1 (.node 141946 1 (.node 141936 1 (.node 141926 1 .leaf .leaf) .leaf) (.node 141966 1 (.node 141956 1 .leaf .leaf) .leaf)) (.node 142006 1 (.node 141996 1 (.node 141986 1 .leaf .leaf) .leaf) (.node 142016 1 .leaf .leaf))) (.node 143106 1 (.node 142057 2 (.node 142046 1 (.node 142036 1 .leaf .leaf) .leaf) (.node 142657 1 (.node 142359 1 .leaf .leaf) .leaf)) (.node 143136 1 (.node 143126 1 (.node 143116 1 .leaf .leaf) .leaf) (.node 143146 1 .leaf .leaf))))) (.node 143536 1 (.node 143426 1 (.node 143216 1 (.node 143186 1 (.node 143176 1 (.node 143166 1 .leaf .leaf) .leaf) (.node 143206 1 (.node 143196 1 .leaf .leaf) .leaf)) (.node 143246 1 (.node 143236 1 (.node 143226 1 .leaf .leaf) .leaf) (.node 143416 1 (.node 143406 2 .leaf .leaf) .leaf))) (.node 143486 1 (.node 143456 1 (.node 143446 1 (.node 143436 1 .leaf .leaf) .leaf) (.node 143476 1 (.node 143466 1 .leaf .leaf) .leaf)) (.node 143516 1 (.node 143506 1 (.node 143496 1 .leaf .leaf) .leaf) (.node 143526 1 .leaf .leaf)))) (.node 144666 1 (.node 144616 1 (.node 143859 1 (.node 143557 2 (.node 143546 1 .leaf .leaf) .leaf) (.node 144606 1 (.node 144157 1 .leaf .leaf) .leaf)) (.node 144646 1 (.node 144636 1 (.node 144626 1 .leaf .leaf) .leaf) (.node 144656 1 .leaf .leaf))) (.node 144726 1 (.node 144696 1 (.node 144686 1 (.node 144676 1 .leaf .leaf) .leaf) (.node 144716 1 (.node 144706 1 .leaf .leaf) .leaf)) (.node 144906 2 (.node 144746 1 (.node 144736 1 .leaf .leaf) .leaf) (.node 144916 1 .leaf .leaf))))))))
private def tnaf2Tree_L_L : RankBst := (.node 94177 1 tnaf2Tree_L_L_L tnaf2Tree_L_L_R)
private def tnaf2Tree_L_R : RankBst := (.node 110637 1 tnaf2Tree_L_R_L tnaf2Tree_L_R_R)
private def tnaf2Tree_R_L_L : RankBst := (.node 153606 1 (.node 149196 1 (.node 146557 2 (.node 146176 1 (.node 145046 1 (.node 144986 1 (.node 144956 1 (.node 144946 1 (.node 144936 1 .leaf .leaf) .leaf) (.node 144976 1 (.node 144966 1 .leaf .leaf) .leaf)) (.node 145016 1 (.node 145006 1 (.node 144996 1 .leaf .leaf) .leaf) (.node 145036 1 (.node 145026 1 .leaf .leaf) .leaf))) (.node 146126 1 (.node 145657 1 (.node 145359 1 (.node 145057 2 .leaf .leaf) .leaf) (.node 146116 1 (.node 146106 1 .leaf .leaf) .leaf)) (.node 146156 1 (.node 146146 1 (.node 146136 1 .leaf .leaf) .leaf) (.node 146166 1 .leaf .leaf)))) (.node 146446 1 (.node 146236 1 (.node 146206 1 (.node 146196 1 (.node 146186 1 .leaf .leaf) .leaf) (.node 146226 1 (.node 146216 1 .leaf .leaf) .leaf)) (.node 146416 1 (.node 146406 2 (.node 146246 1 .leaf .leaf) .leaf) (.node 146436 1 (.node 146426 1 .leaf .leaf) .leaf))) (.node 146506 1 (.node 146476 1 (.node 146466 1 (.node 146456 1 .leaf .leaf) .leaf) (.node 146496 1 (.node 146486 1 .leaf .leaf) .leaf)) (.node 146536 1 (.node 146526 1 (.node 146516 1 .leaf .leaf) .leaf) (.node 146546 1 .leaf .leaf))))) (.node 147956 1 (.node 147696 1 (.node 147636 1 (.node 147606 1 (.node 147157 1 (.node 146859 1 .leaf .leaf) .leaf) (.node 147626 1 (.node 147616 1 .leaf .leaf) .leaf)) (.node 147666 1 (.node 147656 1 (.node 147646 1 .leaf .leaf) .leaf) (.node 147686 1 (.node 147676 1 .leaf .leaf) .leaf))) (.node 147906 2 (.node 147726 1 (.node 147716 1 (.node 147706 1 .leaf .leaf) .leaf) (.node 147746 1 (.node 147736 1 .leaf .leaf) .leaf)) (.node 147936 1 (.node 147926 1 (.node 147916 1 .leaf .leaf) .leaf) (.node 147946 1 .leaf .leaf)))) (.node 148359 1 (.node 148016 1 (.node 147986 1 (.node 147976 1 (.node 147966 1 .leaf .leaf) .leaf) (.node 148006 1 (.node 147996 1 .leaf .leaf) .leaf)) (.node 148046 1 (.node 148036 1 (.node 148026 1 .leaf .leaf) .leaf) (.node 148057 2 .leaf .leaf))) (.node 149146 1 (.node 149116 1 (.node 149106 1 (.node 148657 1 .leaf .leaf) .leaf) (.node 149136 1 (.node 149126 1 .leaf .leaf) .leaf)) (.node 149176 1 (.node 149166 1 (.node 149156 1 .leaf .leaf) .leaf) (.node 149186 1 .leaf .leaf)))))) (.node 150966 1 (.node 150157 1 (.node 149466 1 (.node 149406 2 (.node 149226 1 (.node 149216 1 (.node 149206 1 .leaf .leaf) .leaf) (.node 149246 1 (.node 149236 1 .leaf .leaf) .leaf)) (.node 149436 1 (.node 149426 1 (.node 149416 1 .leaf .leaf) .leaf) (.node 149456 1 (.node 149446 1 .leaf .leaf) .leaf))) (.node 149526 1 (.node 149496 1 (.node 149486 1 (.node 149476 1 .leaf .leaf) .leaf) (.node 149516 1 (.node 149506 1 .leaf .leaf) .leaf)) (.node 149557 2 (.node 149546 1 (.node 149536 1 .leaf .leaf) .leaf) (.node 149859 1 .leaf .leaf)))) (.node 150706 1 (.node 150656 1 (.node 150626 1 (.node 150616 1 (.node 150606 1 .leaf .leaf) .leaf) (.node 150646 1 (.node 150636 1 .leaf .leaf) .leaf)) (.node 150686 1 (.node 150676 1 (.node 150666 1 .leaf .leaf) .leaf) (.node 150696 1 .leaf .leaf))) (.node 150916 1 (.node 150736 1 (.node 150726 1 (.node 150716 1 .leaf .leaf) .leaf) (.node 150906 2 (.node 150746 1 .leaf .leaf) .leaf)) (.node 150946 1 (.node 150936 1 (.node 150926 1 .leaf .leaf) .leaf) (.node 150956 1 .leaf .leaf))))) (.node 152216 1 (.node 152106 1 (.node 151026 1 (.node 150996 1 (.node 150986 1 (.node 150976 1 .leaf .leaf) .leaf) (.node 151016 1 (.node 151006 1 .leaf .leaf) .leaf)) (.node 151057 2 (.node 151046 1 (.node 151036 1 .leaf .leaf) .leaf) (.node 151657 1 (.node 151359 1 .leaf .leaf) .leaf))) (.node 152166 1 (.node 152136 1 (.node 152126 1 (.node 152116 1 .leaf .leaf) .leaf) (.node 152156 1 (.node 152146 1 .leaf .leaf) .leaf)) (.node 152196 1 (.node 152186 1 (.node 152176 1 .leaf .leaf) .leaf) (.node 152206 1 .leaf .leaf)))) (.node 152476 1 (.node 152426 1 (.node 152246 1 (.node 152236 1 (.node 152226 1 .leaf .leaf) .leaf) (.node 152416 1 (.node 152406 2 .leaf .leaf) .leaf)) (.node 152456 1 (.node 152446 1 (.node 152436 1 .leaf .leaf) .leaf) (.node 152466 1 .leaf .leaf))) (.node 152536 1 (.node 152506 1 (.node 152496 1 (.node 152486 1 .leaf .leaf) .leaf) (.node 152526 1 (.node 152516 1 .leaf .leaf) .leaf)) (.node 152859 1 (.node 152557 2 (.node 152546 1 .leaf .leaf) .leaf) (.node 153157 1 .leaf .leaf))))))) (.node 156976 1 (.node 155226 1 (.node 153986 1 (.node 153726 1 (.node 153666 1 (.node 153636 1 (.node 153626 1 (.node 153616 1 .leaf .leaf) .leaf) (.node 153656 1 (.node 153646 1 .leaf .leaf) .leaf)) (.node 153696 1 (.node 153686 1 (.node 153676 1 .leaf .leaf) .leaf) (.node 153716 1 (.node 153706 1 .leaf .leaf) .leaf))) (.node 153936 1 (.node 153906 2 (.node 153746 1 (.node 153736 1 .leaf .leaf) .leaf) (.node 153926 1 (.node 153916 1 .leaf .leaf) .leaf)) (.node 153966 1 (.node 153956 1 (.node 153946 1 .leaf .leaf) .leaf) (.node 153976 1 .leaf .leaf)))) (.node 155116 1 (.node 154046 1 (.node 154016 1 (.node 154006 1 (.node 153996 1 .leaf .leaf) .leaf) (.node 154036 1 (.node 154026 1 .leaf .leaf) .leaf)) (.node 154657 1 (.node 154359 1 (.node 154057 2 .leaf .leaf) .leaf) (.node 155106 1 .leaf .leaf))) (.node 155176 1 (.node 155146 1 (.node 155136 1 (.node 155126 1 .leaf .leaf) .leaf) (.node 155166 1 (.node 155156 1 .leaf .leaf) .leaf)) (.node 155206 1 (.node 155196 1 (.node 155186 1 .leaf .leaf) .leaf) (.node 155216 1 .leaf .leaf))))) (.node 156606 1 (.node 155496 1 (.node 155436 1 (.node 155406 2 (.node 155246 1 (.node 155236 1 .leaf .leaf) .leaf) (.node 155426 1 (.node 155416 1 .leaf .leaf) .leaf)) (.node 155466 1 (.node 155456 1 (.node 155446 1 .leaf .leaf) .leaf) (.node 155486 1 (.node 155476 1 .leaf .leaf) .leaf))) (.node 155557 2 (.node 155526 1 (.node 155516 1 (.node 155506 1 .leaf .leaf) .leaf) (.node 155546 1 (.node 155536 1 .leaf .leaf) .leaf)) (.node 156157 1 (.node 156156 3 (.node 155859 1 .leaf .leaf) .leaf) (.node 156456 2 .leaf .leaf)))) (.node 156716 1 (.node 156666 1 (.node 156636 1 (.node 156626 1 (.node 156616 1 .leaf .leaf) .leaf) (.node 156656 1 (.node 156646 1 .leaf .leaf) .leaf)) (.node 156696 1 (.node 156686 1 (.node 156676 1 .leaf .leaf) .leaf) (.node 156706 1 .leaf .leaf))) (.node 156926 1 (.node 156746 1 (.node 156736 1 (.node 156726 1 .leaf .leaf) .leaf) (.node 156916 1 (.node 156906 2 .leaf .leaf) .leaf)) (.node 156956 1 (.node 156946 1 (.node 156936 1 .leaf .leaf) .leaf) (.node 156966 1 .leaf .leaf)))))) (.node 158117 3 (.node 157776 1 (.node 157666 3 (.node 157036 1 (.node 157006 1 (.node 156996 1 (.node 156986 1 .leaf .leaf) .leaf) (.node 157026 1 (.node 157016 1 .leaf .leaf) .leaf)) (.node 157356 1 (.node 157057 2 (.node 157046 1 .leaf .leaf) .leaf) (.node 157656 7 (.node 157359 1 .leaf .leaf) .leaf))) (.node 157726 1 (.node 157696 1 (.node 157686 1 (.node 157676 4 .leaf .leaf) .leaf) (.node 157716 1 (.node 157706 1 .leaf .leaf) .leaf)) (.node 157756 1 (.node 157746 1 (.node 157736 1 .leaf .leaf) .leaf) (.node 157766 1 .leaf .leaf)))) (.node 158026 1 (.node 157976 1 (.node 157797 1 (.node 157796 1 (.node 157786 1 .leaf .leaf) .leaf) (.node 157966 1 (.node 157956 7 .leaf .leaf) .leaf)) (.node 158006 1 (.node 157996 1 (.node 157986 1 .leaf .leaf) .leaf) (.node 158016 1 .leaf .leaf))) (.node 158086 1 (.node 158056 1 (.node 158046 1 (.node 158036 1 .leaf .leaf) .leaf) (.node 158076 1 (.node 158066 1 .leaf .leaf) .leaf)) (.node 158107 17 (.node 158097 1 (.node 158096 1 .leaf .leaf) .leaf) (.node 158109 4 .leaf .leaf))))) (.node 158477 1 (.node 158237 1 (.node 158177 1 (.node 158147 1 (.node 158137 1 (.node 158127 1 .leaf .leaf) .leaf) (.node 158167 1 (.node 158157 1 .leaf .leaf) .leaf)) (.node 158207 1 (.node 158197 1 (.node 158187 1 .leaf .leaf) .leaf) (.node 158227 1 (.node 158217 1 .leaf .leaf) .leaf))) (.node 158427 1 (.node 158407 4 (.node 158247 1 (.node 158246 1 .leaf .leaf) .leaf) (.node 158417 1 (.node 158409 2 .leaf .leaf) .leaf)) (.node 158457 1 (.node 158447 1 (.node 158437 1 .leaf .leaf) .leaf) (.node 158467 1 .leaf .leaf)))) (.node 158576 1 (.node 158537 1 (.node 158507 1 (.node 158497 1 (.node 158487 1 .leaf .leaf) .leaf) (.node 158527 1 (.node 158517 1 .leaf .leaf) .leaf)) (.node 158556 8 (.node 158547 1 (.node 158546 1 .leaf .leaf) .leaf) (.node 158566 20 .leaf .leaf))) (.node 158636 1 (.node 158606 1 (.node 158596 1 (.node 158586 1 .leaf .leaf) .leaf) (.node 158626 1 (.node 158616 1 .leaf .leaf) .leaf)) (.node 158666 1 (.node 158656 1 (.node 158646 1 .leaf .leaf) .leaf) (.node 158676 1 .leaf .leaf))))))))
private def tnaf2Tree_R_L_R : RankBst := (.node 162717 1 (.node 160986 1 (.node 159707 1 (.node 159486 1 (.node 158946 1 (.node 158886 1 (.node 158856 5 (.node 158697 1 (.node 158696 1 .leaf .leaf) .leaf) (.node 158876 1 (.node 158866 2 .leaf .leaf) .leaf)) (.node 158916 1 (.node 158906 1 (.node 158896 1 .leaf .leaf) .leaf) (.node 158936 1 (.node 158926 1 .leaf .leaf) .leaf))) (.node 158997 1 (.node 158976 1 (.node 158966 1 (.node 158956 1 .leaf .leaf) .leaf) (.node 158996 1 (.node 158986 1 .leaf .leaf) .leaf)) (.node 159466 1 (.node 159456 3 (.node 159156 15 .leaf .leaf) .leaf) (.node 159476 1 .leaf .leaf)))) (.node 159597 1 (.node 159546 1 (.node 159516 1 (.node 159506 1 (.node 159496 1 .leaf .leaf) .leaf) (.node 159536 1 (.node 159526 1 .leaf .leaf) .leaf)) (.node 159576 1 (.node 159566 1 (.node 159556 1 .leaf .leaf) .leaf) (.node 159596 1 (.node 159586 1 .leaf .leaf) .leaf))) (.node 159657 1 (.node 159627 1 (.node 159617 1 (.node 159607 3 .leaf .leaf) .leaf) (.node 159647 1 (.node 159637 1 .leaf .leaf) .leaf)) (.node 159687 1 (.node 159677 1 (.node 159667 1 .leaf .leaf) .leaf) (.node 159697 1 .leaf .leaf))))) (.node 160056 5 (.node 159957 1 (.node 159907 2 (.node 159737 1 (.node 159727 1 (.node 159717 1 .leaf .leaf) .leaf) (.node 159747 1 (.node 159746 1 .leaf .leaf) .leaf)) (.node 159927 1 (.node 159917 1 (.node 159909 1 .leaf .leaf) .leaf) (.node 159947 1 (.node 159937 1 .leaf .leaf) .leaf))) (.node 160017 1 (.node 159987 1 (.node 159977 1 (.node 159967 1 .leaf .leaf) .leaf) (.node 160007 1 (.node 159997 1 .leaf .leaf) .leaf)) (.node 160046 1 (.node 160037 1 (.node 160027 1 .leaf .leaf) .leaf) (.node 160047 1 .leaf .leaf)))) (.node 160166 1 (.node 160116 1 (.node 160086 1 (.node 160076 1 (.node 160066 2 .leaf .leaf) .leaf) (.node 160106 1 (.node 160096 1 .leaf .leaf) .leaf)) (.node 160146 1 (.node 160136 1 (.node 160126 1 .leaf .leaf) .leaf) (.node 160156 1 .leaf .leaf))) (.node 160366 1 (.node 160196 1 (.node 160186 1 (.node 160176 1 .leaf .leaf) .leaf) (.node 160356 2 (.node 160197 1 .leaf .leaf) .leaf)) (.node 160966 1 (.node 160956 3 (.node 160656 3 .leaf .leaf) .leaf) (.node 160976 1 .leaf .leaf)))))) (.node 161556 1 (.node 161207 1 (.node 161097 1 (.node 161046 1 (.node 161016 1 (.node 161006 1 (.node 160996 1 .leaf .leaf) .leaf) (.node 161036 1 (.node 161026 1 .leaf .leaf) .leaf)) (.node 161076 1 (.node 161066 1 (.node 161056 1 .leaf .leaf) .leaf) (.node 161096 1 (.node 161086 1 .leaf .leaf) .leaf))) (.node 161157 1 (.node 161127 1 (.node 161117 1 (.node 161107 1 .leaf .leaf) .leaf) (.node 161147 1 (.node 161137 1 .leaf .leaf) .leaf)) (.node 161187 1 (.node 161177 1 (.node 161167 1 .leaf .leaf) .leaf) (.node 161197 1 .leaf .leaf)))) (.node 161457 1 (.node 161407 1 (.node 161237 1 (.node 161227 1 (.node 161217 1 .leaf .leaf) .leaf) (.node 161247 1 (.node 161246 1 .leaf .leaf) .leaf)) (.node 161437 1 (.node 161427 1 (.node 161417 1 .leaf .leaf) .leaf) (.node 161447 1 .leaf .leaf))) (.node 161517 1 (.node 161487 1 (.node 161477 1 (.node 161467 1 .leaf .leaf) .leaf) (.node 161507 1 (.node 161497 1 .leaf .leaf) .leaf)) (.node 161546 1 (.node 161537 1 (.node 161527 1 .leaf .leaf) .leaf) (.node 161547 1 .leaf .leaf))))) (.node 162506 1 (.node 161676 1 (.node 161616 1 (.node 161586 1 (.node 161576 1 (.node 161566 1 .leaf .leaf) .leaf) (.node 161606 1 (.node 161596 1 .leaf .leaf) .leaf)) (.node 161646 1 (.node 161636 1 (.node 161626 1 .leaf .leaf) .leaf) (.node 161666 1 (.node 161656 1 .leaf .leaf) .leaf))) (.node 162456 2 (.node 161697 1 (.node 161696 1 (.node 161686 1 .leaf .leaf) .leaf) (.node 162156 3 (.node 161856 2 .leaf .leaf) .leaf)) (.node 162486 1 (.node 162476 1 (.node 162466 1 .leaf .leaf) .leaf) (.node 162496 1 .leaf .leaf)))) (.node 162607 1 (.node 162566 1 (.node 162536 1 (.node 162526 1 (.node 162516 1 .leaf .leaf) .leaf) (.node 162556 1 (.node 162546 1 .leaf .leaf) .leaf)) (.node 162596 1 (.node 162586 1 (.node 162576 1 .leaf .leaf) .leaf) (.node 162597 1 .leaf .leaf))) (.node 162667 1 (.node 162637 1 (.node 162627 1 (.node 162617 1 .leaf .leaf) .leaf) (.node 162657 1 (.node 162647 1 .leaf .leaf) .leaf)) (.node 162697 1 (.node 162687 1 (.node 162677 1 .leaf .leaf) .leaf) (.node 162707 1 .leaf .leaf))))))) (.node 164586 1 (.node 164016 1 (.node 163076 1 (.node 162977 1 (.node 162917 1 (.node 162746 1 (.node 162737 1 (.node 162727 1 .leaf .leaf) .leaf) (.node 162907 1 (.node 162747 1 .leaf .leaf) .leaf)) (.node 162947 1 (.node 162937 1 (.node 162927 1 .leaf .leaf) .leaf) (.node 162967 1 (.node 162957 1 .leaf .leaf) .leaf))) (.node 163037 1 (.node 163007 1 (.node 162997 1 (.node 162987 1 .leaf .leaf) .leaf) (.node 163027 1 (.node 163017 1 .leaf .leaf) .leaf)) (.node 163056 1 (.node 163047 1 (.node 163046 1 .leaf .leaf) .leaf) (.node 163066 1 .leaf .leaf)))) (.node 163186 1 (.node 163136 1 (.node 163106 1 (.node 163096 1 (.node 163086 1 .leaf .leaf) .leaf) (.node 163126 1 (.node 163116 1 .leaf .leaf) .leaf)) (.node 163166 1 (.node 163156 1 (.node 163146 1 .leaf .leaf) .leaf) (.node 163176 1 .leaf .leaf))) (.node 163966 1 (.node 163356 2 (.node 163197 1 (.node 163196 1 .leaf .leaf) .leaf) (.node 163956 2 (.node 163656 3 .leaf .leaf) .leaf)) (.node 163996 1 (.node 163986 1 (.node 163976 1 .leaf .leaf) .leaf) (.node 164006 1 .leaf .leaf))))) (.node 164237 1 (.node 164127 1 (.node 164076 1 (.node 164046 1 (.node 164036 1 (.node 164026 1 .leaf .leaf) .leaf) (.node 164066 1 (.node 164056 1 .leaf .leaf) .leaf)) (.node 164097 1 (.node 164096 1 (.node 164086 1 .leaf .leaf) .leaf) (.node 164117 1 (.node 164107 1 .leaf .leaf) .leaf))) (.node 164187 1 (.node 164157 1 (.node 164147 1 (.node 164137 1 .leaf .leaf) .leaf) (.node 164177 1 (.node 164167 1 .leaf .leaf) .leaf)) (.node 164217 1 (.node 164207 1 (.node 164197 1 .leaf .leaf) .leaf) (.node 164227 1 .leaf .leaf)))) (.node 164487 1 (.node 164437 1 (.node 164407 1 (.node 164247 1 (.node 164246 1 .leaf .leaf) .leaf) (.node 164427 1 (.node 164417 1 .leaf .leaf) .leaf)) (.node 164467 1 (.node 164457 1 (.node 164447 1 .leaf .leaf) .leaf) (.node 164477 1 .leaf .leaf))) (.node 164546 1 (.node 164517 1 (.node 164507 1 (.node 164497 1 .leaf .leaf) .leaf) (.node 164537 1 (.node 164527 1 .leaf .leaf) .leaf)) (.node 164566 1 (.node 164556 1 (.node 164547 1 .leaf .leaf) .leaf) (.node 164576 1 .leaf .leaf)))))) (.node 165746 1 (.node 165536 1 (.node 164697 1 (.node 164646 1 (.node 164616 1 (.node 164606 1 (.node 164596 1 .leaf .leaf) .leaf) (.node 164636 1 (.node 164626 1 .leaf .leaf) .leaf)) (.node 164676 1 (.node 164666 1 (.node 164656 1 .leaf .leaf) .leaf) (.node 164696 1 (.node 164686 1 .leaf .leaf) .leaf))) (.node 165486 1 (.node 165456 2 (.node 165156 3 (.node 164856 2 .leaf .leaf) .leaf) (.node 165476 1 (.node 165466 1 .leaf .leaf) .leaf)) (.node 165516 1 (.node 165506 1 (.node 165496 1 .leaf .leaf) .leaf) (.node 165526 1 .leaf .leaf)))) (.node 165637 1 (.node 165596 1 (.node 165566 1 (.node 165556 1 (.node 165546 1 .leaf .leaf) .leaf) (.node 165586 1 (.node 165576 1 .leaf .leaf) .leaf)) (.node 165617 1 (.node 165607 1 (.node 165597 1 .leaf .leaf) .leaf) (.node 165627 1 .leaf .leaf))) (.node 165697 1 (.node 165667 1 (.node 165657 1 (.node 165647 1 .leaf .leaf) .leaf) (.node 165687 1 (.node 165677 1 .leaf .leaf) .leaf)) (.node 165727 1 (.node 165717 1 (.node 165707 1 .leaf .leaf) .leaf) (.node 165737 1 .leaf .leaf))))) (.node 166106 1 (.node 166007 1 (.node 165947 1 (.node 165917 1 (.node 165907 1 (.node 165747 1 .leaf .leaf) .leaf) (.node 165937 1 (.node 165927 1 .leaf .leaf) .leaf)) (.node 165977 1 (.node 165967 1 (.node 165957 1 .leaf .leaf) .leaf) (.node 165997 1 (.node 165987 1 .leaf .leaf) .leaf))) (.node 166056 1 (.node 166037 1 (.node 166027 1 (.node 166017 1 .leaf .leaf) .leaf) (.node 166047 1 (.node 166046 1 .leaf .leaf) .leaf)) (.node 166086 1 (.node 166076 1 (.node 166066 1 .leaf .leaf) .leaf) (.node 166096 1 .leaf .leaf)))) (.node 166356 2 (.node 166166 1 (.node 166136 1 (.node 166126 1 (.node 166116 1 .leaf .leaf) .leaf) (.node 166156 1 (.node 166146 1 .leaf .leaf) .leaf)) (.node 166196 1 (.node 166186 1 (.node 166176 1 .leaf .leaf) .leaf) (.node 166197 1 .leaf .leaf))) (.node 166996 1 (.node 166966 1 (.node 166956 2 (.node 166656 3 .leaf .leaf) .leaf) (.node 166986 1 (.node 166976 1 .leaf .leaf) .leaf)) (.node 167026 1 (.node 167016 1 (.node 167006 1 .leaf .leaf) .leaf) (.node 167036 1 .leaf .leaf))))))))
private def tnaf2Tree_R_R_L : RankBst := (.node 170656 1 (.node 168927 1 (.node 167626 1 (.node 167407 1 (.node 167157 1 (.node 167097 1 (.node 167076 1 (.node 167066 1 (.node 167056 1 .leaf .leaf) .leaf) (.node 167096 1 (.node 167086 1 .leaf .leaf) .leaf)) (.node 167127 1 (.node 167117 1 (.node 167107 1 .leaf .leaf) .leaf) (.node 167147 1 (.node 167137 1 .leaf .leaf) .leaf))) (.node 167217 1 (.node 167187 1 (.node 167177 1 (.node 167167 1 .leaf .leaf) .leaf) (.node 167207 1 (.node 167197 1 .leaf .leaf) .leaf)) (.node 167246 1 (.node 167237 1 (.node 167227 1 .leaf .leaf) .leaf) (.node 167247 1 .leaf .leaf)))) (.node 167527 1 (.node 167467 1 (.node 167437 1 (.node 167427 1 (.node 167417 1 .leaf .leaf) .leaf) (.node 167457 1 (.node 167447 1 .leaf .leaf) .leaf)) (.node 167497 1 (.node 167487 1 (.node 167477 1 .leaf .leaf) .leaf) (.node 167517 1 (.node 167507 1 .leaf .leaf) .leaf))) (.node 167576 1 (.node 167547 1 (.node 167546 1 (.node 167537 1 .leaf .leaf) .leaf) (.node 167566 1 (.node 167556 1 .leaf .leaf) .leaf)) (.node 167606 1 (.node 167596 1 (.node 167586 1 .leaf .leaf) .leaf) (.node 167616 1 .leaf .leaf))))) (.node 168576 1 (.node 168466 1 (.node 167686 1 (.node 167656 1 (.node 167646 1 (.node 167636 1 .leaf .leaf) .leaf) (.node 167676 1 (.node 167666 1 .leaf .leaf) .leaf)) (.node 167856 2 (.node 167697 1 (.node 167696 1 .leaf .leaf) .leaf) (.node 168456 2 (.node 168156 3 .leaf .leaf) .leaf))) (.node 168526 1 (.node 168496 1 (.node 168486 1 (.node 168476 1 .leaf .leaf) .leaf) (.node 168516 1 (.node 168506 1 .leaf .leaf) .leaf)) (.node 168556 1 (.node 168546 1 (.node 168536 1 .leaf .leaf) .leaf) (.node 168566 1 .leaf .leaf)))) (.node 168677 1 (.node 168627 1 (.node 168597 1 (.node 168596 1 (.node 168586 1 .leaf .leaf) .leaf) (.node 168617 1 (.node 168607 1 .leaf .leaf) .leaf)) (.node 168657 1 (.node 168647 1 (.node 168637 1 .leaf .leaf) .leaf) (.node 168667 1 .leaf .leaf))) (.node 168737 1 (.node 168707 1 (.node 168697 1 (.node 168687 1 .leaf .leaf) .leaf) (.node 168727 1 (.node 168717 1 .leaf .leaf) .leaf)) (.node 168907 1 (.node 168747 1 (.node 168746 1 .leaf .leaf) .leaf) (.node 168917 1 .leaf .leaf)))))) (.node 170086 1 (.node 169146 1 (.node 169046 1 (.node 168987 1 (.node 168957 1 (.node 168947 1 (.node 168937 1 .leaf .leaf) .leaf) (.node 168977 1 (.node 168967 1 .leaf .leaf) .leaf)) (.node 169017 1 (.node 169007 1 (.node 168997 1 .leaf .leaf) .leaf) (.node 169037 1 (.node 169027 1 .leaf .leaf) .leaf))) (.node 169096 1 (.node 169066 1 (.node 169056 1 (.node 169047 1 .leaf .leaf) .leaf) (.node 169086 1 (.node 169076 1 .leaf .leaf) .leaf)) (.node 169126 1 (.node 169116 1 (.node 169106 1 .leaf .leaf) .leaf) (.node 169136 1 .leaf .leaf)))) (.node 169976 1 (.node 169197 1 (.node 169176 1 (.node 169166 1 (.node 169156 1 .leaf .leaf) .leaf) (.node 169196 1 (.node 169186 1 .leaf .leaf) .leaf)) (.node 169956 2 (.node 169656 3 (.node 169356 2 .leaf .leaf) .leaf) (.node 169966 1 .leaf .leaf))) (.node 170036 1 (.node 170006 1 (.node 169996 1 (.node 169986 1 .leaf .leaf) .leaf) (.node 170026 1 (.node 170016 1 .leaf .leaf) .leaf)) (.node 170066 1 (.node 170056 1 (.node 170046 1 .leaf .leaf) .leaf) (.node 170076 1 .leaf .leaf))))) (.node 170447 1 (.node 170197 1 (.node 170137 1 (.node 170107 1 (.node 170097 1 (.node 170096 1 .leaf .leaf) .leaf) (.node 170127 1 (.node 170117 1 .leaf .leaf) .leaf)) (.node 170167 1 (.node 170157 1 (.node 170147 1 .leaf .leaf) .leaf) (.node 170187 1 (.node 170177 1 .leaf .leaf) .leaf))) (.node 170247 1 (.node 170227 1 (.node 170217 1 (.node 170207 1 .leaf .leaf) .leaf) (.node 170246 1 (.node 170237 1 .leaf .leaf) .leaf)) (.node 170427 1 (.node 170417 1 (.node 170407 1 .leaf .leaf) .leaf) (.node 170437 1 .leaf .leaf)))) (.node 170547 1 (.node 170507 1 (.node 170477 1 (.node 170467 1 (.node 170457 1 .leaf .leaf) .leaf) (.node 170497 1 (.node 170487 1 .leaf .leaf) .leaf)) (.node 170537 1 (.node 170527 1 (.node 170517 1 .leaf .leaf) .leaf) (.node 170546 1 .leaf .leaf))) (.node 170606 1 (.node 170576 1 (.node 170566 1 (.node 170556 1 .leaf .leaf) .leaf) (.node 170596 1 (.node 170586 1 .leaf .leaf) .leaf)) (.node 170636 1 (.node 170626 1 (.node 170616 1 .leaf .leaf) .leaf) (.node 170646 1 .leaf .leaf))))))) (.node 173107 1 (.node 171957 1 (.node 171597 1 (.node 171496 1 (.node 170856 2 (.node 170686 1 (.node 170676 1 (.node 170666 1 .leaf .leaf) .leaf) (.node 170697 1 (.node 170696 1 .leaf .leaf) .leaf)) (.node 171466 1 (.node 171456 2 (.node 171156 3 .leaf .leaf) .leaf) (.node 171486 1 (.node 171476 1 .leaf .leaf) .leaf))) (.node 171556 1 (.node 171526 1 (.node 171516 1 (.node 171506 1 .leaf .leaf) .leaf) (.node 171546 1 (.node 171536 1 .leaf .leaf) .leaf)) (.node 171586 1 (.node 171576 1 (.node 171566 1 .leaf .leaf) .leaf) (.node 171596 1 .leaf .leaf)))) (.node 171707 1 (.node 171657 1 (.node 171627 1 (.node 171617 1 (.node 171607 1 .leaf .leaf) .leaf) (.node 171647 1 (.node 171637 1 .leaf .leaf) .leaf)) (.node 171687 1 (.node 171677 1 (.node 171667 1 .leaf .leaf) .leaf) (.node 171697 1 .leaf .leaf))) (.node 171907 1 (.node 171737 1 (.node 171727 1 (.node 171717 1 .leaf .leaf) .leaf) (.node 171747 1 (.node 171746 1 .leaf .leaf) .leaf)) (.node 171937 1 (.node 171927 1 (.node 171917 1 .leaf .leaf) .leaf) (.node 171947 1 .leaf .leaf))))) (.node 172176 1 (.node 172066 1 (.node 172017 1 (.node 171987 1 (.node 171977 1 (.node 171967 1 .leaf .leaf) .leaf) (.node 172007 1 (.node 171997 1 .leaf .leaf) .leaf)) (.node 172046 1 (.node 172037 1 (.node 172027 1 .leaf .leaf) .leaf) (.node 172056 1 (.node 172047 1 .leaf .leaf) .leaf))) (.node 172126 1 (.node 172096 1 (.node 172086 1 (.node 172076 1 .leaf .leaf) .leaf) (.node 172116 1 (.node 172106 1 .leaf .leaf) .leaf)) (.node 172156 1 (.node 172146 1 (.node 172136 1 .leaf .leaf) .leaf) (.node 172166 1 .leaf .leaf)))) (.node 173006 1 (.node 172956 2 (.node 172197 1 (.node 172196 1 (.node 172186 1 .leaf .leaf) .leaf) (.node 172656 3 (.node 172356 2 .leaf .leaf) .leaf)) (.node 172986 1 (.node 172976 1 (.node 172966 1 .leaf .leaf) .leaf) (.node 172996 1 .leaf .leaf))) (.node 173066 1 (.node 173036 1 (.node 173026 1 (.node 173016 1 .leaf .leaf) .leaf) (.node 173056 1 (.node 173046 1 .leaf .leaf) .leaf)) (.node 173096 1 (.node 173086 1 (.node 173076 1 .leaf .leaf) .leaf) (.node 173097 1 .leaf .leaf)))))) (.node 173686 1 (.node 173477 1 (.node 173227 1 (.node 173167 1 (.node 173137 1 (.node 173127 1 (.node 173117 1 .leaf .leaf) .leaf) (.node 173157 1 (.node 173147 1 .leaf .leaf) .leaf)) (.node 173197 1 (.node 173187 1 (.node 173177 1 .leaf .leaf) .leaf) (.node 173217 1 (.node 173207 1 .leaf .leaf) .leaf))) (.node 173427 1 (.node 173247 1 (.node 173246 1 (.node 173237 1 .leaf .leaf) .leaf) (.node 173417 1 (.node 173407 1 .leaf .leaf) .leaf)) (.node 173457 1 (.node 173447 1 (.node 173437 1 .leaf .leaf) .leaf) (.node 173467 1 .leaf .leaf)))) (.node 173576 1 (.node 173537 1 (.node 173507 1 (.node 173497 1 (.node 173487 1 .leaf .leaf) .leaf) (.node 173527 1 (.node 173517 1 .leaf .leaf) .leaf)) (.node 173556 1 (.node 173547 1 (.node 173546 1 .leaf .leaf) .leaf) (.node 173566 1 .leaf .leaf))) (.node 173636 1 (.node 173606 1 (.node 173596 1 (.node 173586 1 .leaf .leaf) .leaf) (.node 173626 1 (.node 173616 1 .leaf .leaf) .leaf)) (.node 173666 1 (.node 173656 1 (.node 173646 1 .leaf .leaf) .leaf) (.node 173676 1 .leaf .leaf))))) (.node 174627 1 (.node 174526 1 (.node 174466 1 (.node 173856 2 (.node 173697 1 (.node 173696 1 .leaf .leaf) .leaf) (.node 174456 2 (.node 174156 3 .leaf .leaf) .leaf)) (.node 174496 1 (.node 174486 1 (.node 174476 1 .leaf .leaf) .leaf) (.node 174516 1 (.node 174506 1 .leaf .leaf) .leaf))) (.node 174586 1 (.node 174556 1 (.node 174546 1 (.node 174536 1 .leaf .leaf) .leaf) (.node 174576 1 (.node 174566 1 .leaf .leaf) .leaf)) (.node 174607 1 (.node 174597 1 (.node 174596 1 .leaf .leaf) .leaf) (.node 174617 1 .leaf .leaf)))) (.node 174737 1 (.node 174687 1 (.node 174657 1 (.node 174647 1 (.node 174637 1 .leaf .leaf) .leaf) (.node 174677 1 (.node 174667 1 .leaf .leaf) .leaf)) (.node 174717 1 (.node 174707 1 (.node 174697 1 .leaf .leaf) .leaf) (.node 174727 1 .leaf .leaf))) (.node 174937 1 (.node 174907 1 (.node 174747 1 (.node 174746 1 .leaf .leaf) .leaf) (.node 174927 1 (.node 174917 1 .leaf .leaf) .leaf)) (.node 174967 1 (.node 174957 1 (.node 174947 1 .leaf .leaf) .leaf) (.node 174977 1 .leaf .leaf))))))))
private def tnaf2Tree_R_R_R : RankBst := (.node 179057 1 (.node 176856 2 (.node 176137 1 (.node 175197 1 (.node 175096 1 (.node 175046 1 (.node 175017 1 (.node 175007 1 (.node 174997 1 .leaf .leaf) .leaf) (.node 175037 1 (.node 175027 1 .leaf .leaf) .leaf)) (.node 175066 1 (.node 175056 1 (.node 175047 1 .leaf .leaf) .leaf) (.node 175086 1 (.node 175076 1 .leaf .leaf) .leaf))) (.node 175156 1 (.node 175126 1 (.node 175116 1 (.node 175106 1 .leaf .leaf) .leaf) (.node 175146 1 (.node 175136 1 .leaf .leaf) .leaf)) (.node 175186 1 (.node 175176 1 (.node 175166 1 .leaf .leaf) .leaf) (.node 175196 1 .leaf .leaf)))) (.node 176036 1 (.node 175986 1 (.node 175956 2 (.node 175656 3 (.node 175356 2 .leaf .leaf) .leaf) (.node 175976 1 (.node 175966 1 .leaf .leaf) .leaf)) (.node 176016 1 (.node 176006 1 (.node 175996 1 .leaf .leaf) .leaf) (.node 176026 1 .leaf .leaf))) (.node 176096 1 (.node 176066 1 (.node 176056 1 (.node 176046 1 .leaf .leaf) .leaf) (.node 176086 1 (.node 176076 1 .leaf .leaf) .leaf)) (.node 176117 1 (.node 176107 1 (.node 176097 1 .leaf .leaf) .leaf) (.node 176127 1 .leaf .leaf))))) (.node 176507 1 (.node 176247 1 (.node 176197 1 (.node 176167 1 (.node 176157 1 (.node 176147 1 .leaf .leaf) .leaf) (.node 176187 1 (.node 176177 1 .leaf .leaf) .leaf)) (.node 176227 1 (.node 176217 1 (.node 176207 1 .leaf .leaf) .leaf) (.node 176246 1 (.node 176237 1 .leaf .leaf) .leaf))) (.node 176457 1 (.node 176427 1 (.node 176417 1 (.node 176407 1 .leaf .leaf) .leaf) (.node 176447 1 (.node 176437 1 .leaf .leaf) .leaf)) (.node 176487 1 (.node 176477 1 (.node 176467 1 .leaf .leaf) .leaf) (.node 176497 1 .leaf .leaf)))) (.node 176606 1 (.node 176556 1 (.node 176537 1 (.node 176527 1 (.node 176517 1 .leaf .leaf) .leaf) (.node 176547 1 (.node 176546 1 .leaf .leaf) .leaf)) (.node 176586 1 (.node 176576 1 (.node 176566 1 .leaf .leaf) .leaf) (.node 176596 1 .leaf .leaf))) (.node 176666 1 (.node 176636 1 (.node 176626 1 (.node 176616 1 .leaf .leaf) .leaf) (.node 176656 1 (.node 176646 1 .leaf .leaf) .leaf)) (.node 176696 1 (.node 176686 1 (.node 176676 1 .leaf .leaf) .leaf) (.node 176697 1 .leaf .leaf)))))) (.node 178017 1 (.node 177657 1 (.node 177556 1 (.node 177496 1 (.node 177466 1 (.node 177456 2 (.node 177156 3 .leaf .leaf) .leaf) (.node 177486 1 (.node 177476 1 .leaf .leaf) .leaf)) (.node 177526 1 (.node 177516 1 (.node 177506 1 .leaf .leaf) .leaf) (.node 177546 1 (.node 177536 1 .leaf .leaf) .leaf))) (.node 177607 1 (.node 177586 1 (.node 177576 1 (.node 177566 1 .leaf .leaf) .leaf) (.node 177597 1 (.node 177596 1 .leaf .leaf) .leaf)) (.node 177637 1 (.node 177627 1 (.node 177617 1 .leaf .leaf) .leaf) (.node 177647 1 .leaf .leaf)))) (.node 177907 1 (.node 177717 1 (.node 177687 1 (.node 177677 1 (.node 177667 1 .leaf .leaf) .leaf) (.node 177707 1 (.node 177697 1 .leaf .leaf) .leaf)) (.node 177746 1 (.node 177737 1 (.node 177727 1 .leaf .leaf) .leaf) (.node 177747 1 .leaf .leaf))) (.node 177967 1 (.node 177937 1 (.node 177927 1 (.node 177917 1 .leaf .leaf) .leaf) (.node 177957 1 (.node 177947 1 .leaf .leaf) .leaf)) (.node 177997 1 (.node 177987 1 (.node 177977 1 .leaf .leaf) .leaf) (.node 178007 1 .leaf .leaf))))) (.node 178657 2 (.node 178126 1 (.node 178066 1 (.node 178046 1 (.node 178037 1 (.node 178027 1 .leaf .leaf) .leaf) (.node 178056 1 (.node 178047 1 .leaf .leaf) .leaf)) (.node 178096 1 (.node 178086 1 (.node 178076 1 .leaf .leaf) .leaf) (.node 178116 1 (.node 178106 1 .leaf .leaf) .leaf))) (.node 178186 1 (.node 178156 1 (.node 178146 1 (.node 178136 1 .leaf .leaf) .leaf) (.node 178176 1 (.node 178166 1 .leaf .leaf) .leaf)) (.node 178356 2 (.node 178197 1 (.node 178196 1 .leaf .leaf) .leaf) (.node 178656 3 .leaf .leaf)))) (.node 179006 1 (.node 178977 1 (.node 178966 1 (.node 178957 1 (.node 178956 2 .leaf .leaf) .leaf) (.node 178976 1 (.node 178967 1 .leaf .leaf) .leaf)) (.node 178996 1 (.node 178987 1 (.node 178986 1 .leaf .leaf) .leaf) (.node 178997 1 .leaf .leaf))) (.node 179036 1 (.node 179017 1 (.node 179016 1 (.node 179007 1 .leaf .leaf) .leaf) (.node 179027 1 (.node 179026 1 .leaf .leaf) .leaf)) (.node 179047 1 (.node 179046 1 (.node 179037 1 .leaf .leaf) .leaf) (.node 179056 1 .leaf .leaf))))))) (.node 179657 1 (.node 179436 1 (.node 179176 1 (.node 179117 1 (.node 179087 1 (.node 179076 1 (.node 179067 1 (.node 179066 1 .leaf .leaf) .leaf) (.node 179086 1 (.node 179077 1 .leaf .leaf) .leaf)) (.node 179106 1 (.node 179097 1 (.node 179096 1 .leaf .leaf) .leaf) (.node 179116 1 (.node 179107 1 .leaf .leaf) .leaf))) (.node 179147 1 (.node 179136 1 (.node 179127 1 (.node 179126 1 .leaf .leaf) .leaf) (.node 179146 1 (.node 179137 1 .leaf .leaf) .leaf)) (.node 179166 1 (.node 179157 1 (.node 179156 1 .leaf .leaf) .leaf) (.node 179167 1 .leaf .leaf)))) (.node 179227 1 (.node 179206 1 (.node 179187 1 (.node 179186 1 (.node 179177 1 .leaf .leaf) .leaf) (.node 179197 1 (.node 179196 1 .leaf .leaf) .leaf)) (.node 179217 1 (.node 179216 1 (.node 179207 1 .leaf .leaf) .leaf) (.node 179226 1 .leaf .leaf))) (.node 179407 1 (.node 179246 1 (.node 179237 1 (.node 179236 1 .leaf .leaf) .leaf) (.node 179406 3 (.node 179247 1 .leaf .leaf) .leaf)) (.node 179426 1 (.node 179417 1 (.node 179416 1 .leaf .leaf) .leaf) (.node 179427 1 .leaf .leaf))))) (.node 179547 1 (.node 179496 1 (.node 179466 1 (.node 179447 1 (.node 179446 1 (.node 179437 1 .leaf .leaf) .leaf) (.node 179457 1 (.node 179456 1 .leaf .leaf) .leaf)) (.node 179477 1 (.node 179476 1 (.node 179467 1 .leaf .leaf) .leaf) (.node 179487 1 (.node 179486 1 .leaf .leaf) .leaf))) (.node 179526 1 (.node 179507 1 (.node 179506 1 (.node 179497 1 .leaf .leaf) .leaf) (.node 179517 1 (.node 179516 1 .leaf .leaf) .leaf)) (.node 179537 1 (.node 179536 1 (.node 179527 1 .leaf .leaf) .leaf) (.node 179546 1 .leaf .leaf)))) (.node 179606 1 (.node 179577 1 (.node 179566 1 (.node 179557 2 (.node 179556 1 .leaf .leaf) .leaf) (.node 179576 1 (.node 179567 1 .leaf .leaf) .leaf)) (.node 179596 1 (.node 179587 1 (.node 179586 1 .leaf .leaf) .leaf) (.node 179597 1 .leaf .leaf))) (.node 179636 1 (.node 179617 1 (.node 179616 1 (.node 179607 1 .leaf .leaf) .leaf) (.node 179627 1 (.node 179626 1 .leaf .leaf) .leaf)) (.node 179647 1 (.node 179646 1 (.node 179637 1 .leaf .leaf) .leaf) (.node 179656 1 .leaf .leaf)))))) (.node 203666 1 (.node 203056 1 (.node 202666 3 (.node 179687 1 (.node 179676 1 (.node 179667 1 (.node 179666 1 .leaf .leaf) .leaf) (.node 179686 1 (.node 179677 1 .leaf .leaf) .leaf)) (.node 179856 2 (.node 179697 1 (.node 179696 1 .leaf .leaf) .leaf) (.node 202656 8 (.node 179859 2 .leaf .leaf) .leaf))) (.node 203006 1 (.node 202976 1 (.node 202966 5 (.node 202956 7 .leaf .leaf) .leaf) (.node 202996 1 (.node 202986 1 .leaf .leaf) .leaf)) (.node 203036 1 (.node 203026 1 (.node 203016 1 .leaf .leaf) .leaf) (.node 203046 1 .leaf .leaf)))) (.node 203556 16 (.node 203109 2 (.node 203086 1 (.node 203076 1 (.node 203066 1 .leaf .leaf) .leaf) (.node 203107 4 (.node 203096 1 .leaf .leaf) .leaf)) (.node 203409 7 (.node 203407 19 (.node 203246 1 .leaf .leaf) .leaf) (.node 203546 1 .leaf .leaf))) (.node 203616 1 (.node 203586 1 (.node 203576 2 (.node 203566 3 .leaf .leaf) .leaf) (.node 203606 1 (.node 203596 1 .leaf .leaf) .leaf)) (.node 203646 1 (.node 203636 1 (.node 203626 1 .leaf .leaf) .leaf) (.node 203656 1 .leaf .leaf))))) (.node 204746 1 (.node 203936 1 (.node 203876 2 (.node 203696 1 (.node 203686 1 (.node 203676 1 .leaf .leaf) .leaf) (.node 203866 4 (.node 203856 11 .leaf .leaf) .leaf)) (.node 203906 1 (.node 203896 1 (.node 203886 1 .leaf .leaf) .leaf) (.node 203926 1 (.node 203916 1 .leaf .leaf) .leaf))) (.node 203996 1 (.node 203966 1 (.node 203956 1 (.node 203946 1 .leaf .leaf) .leaf) (.node 203986 1 (.node 203976 1 .leaf .leaf) .leaf)) (.node 204456 1 (.node 204166 2 (.node 204156 2 .leaf .leaf) .leaf) (.node 204607 3 .leaf .leaf)))) (.node 205146 1 (.node 205096 1 (.node 205066 1 (.node 205056 1 (.node 204907 1 .leaf .leaf) .leaf) (.node 205086 1 (.node 205076 1 .leaf .leaf) .leaf)) (.node 205126 1 (.node 205116 1 (.node 205106 1 .leaf .leaf) .leaf) (.node 205136 1 .leaf .leaf))) (.node 205356 1 (.node 205176 1 (.node 205166 1 (.node 205156 1 .leaf .leaf) .leaf) (.node 205196 1 (.node 205186 1 .leaf .leaf) .leaf)) (.node 207156 1 (.node 205956 2 (.node 205656 1 .leaf .leaf) .leaf) (.node 207609 1 .leaf .leaf))))))))
private def tnaf2Tree_R_L : RankBst := (.node 158686 1 tnaf2Tree_R_L_L tnaf2Tree_R_L_R)
private def tnaf2Tree_R_R : RankBst := (.node 174987 1 tnaf2Tree_R_R_L tnaf2Tree_R_R_R)
private def tnaf2Tree_L : RankBst := (.node 102696 2 tnaf2Tree_L_L tnaf2Tree_L_R)
private def tnaf2Tree_R : RankBst := (.node 167046 1 tnaf2Tree_R_L tnaf2Tree_R_R)
private def tnaf2Tree : RankBst := (.node 144926 1 tnaf2Tree_L tnaf2Tree_R)
private def tnaf2UpReg1 : TUpBst := (.node 734 ⟨4,[(15,4)],15,2,2,15,3,[(15,3)]⟩ (.node 574 ⟨3,[(14,4)],14,2,2,14,1,[(14,3)]⟩ (.node 497 ⟨3,[(6,7)],6,2,2,6,1,[(6,9)]⟩ (.node 463 ⟨3,[(3,3)],3,2,2,3,1,[(3,1)]⟩ (.node 154 ⟨1,[(2,4)],2,2,2,3,6,[(3,4)]⟩ (.node 6 ⟨6,[],0,1,1,0,7,[]⟩ (.node 3 ⟨3,[],0,1,1,0,1,[]⟩ (.node 1 ⟨1,[],0,1,2,2,6,[(2,4)]⟩ .leaf .leaf) (.node 4 ⟨4,[],0,1,1,0,3,[]⟩ .leaf .leaf)) (.node 9 ⟨9,[],0,1,2,2,4,[(2,6)]⟩ (.node 7 ⟨7,[],0,1,1,0,9,[]⟩ .leaf .leaf) (.node 151 ⟨1,[(2,1)],2,2,2,4,6,[(4,4)]⟩ .leaf .leaf))) (.node 454 ⟨3,[(2,4)],2,2,2,2,1,[(2,3)]⟩ (.node 157 ⟨1,[(2,7)],2,2,2,3,6,[(3,6)]⟩ (.node 156 ⟨1,[(2,6)],2,2,2,2,6,[(2,6)]⟩ .leaf .leaf) (.node 453 ⟨3,[(2,3)],2,2,2,2,1,[(2,1)]⟩ .leaf .leaf)) (.node 457 ⟨3,[(2,7)],2,2,2,2,1,[(2,9)]⟩ (.node 456 ⟨3,[(2,6)],2,2,2,2,1,[(2,7)]⟩ .leaf .leaf) .leaf))) (.node 483 ⟨3,[(5,3)],5,2,2,5,1,[(5,1)]⟩ (.node 473 ⟨3,[(4,3)],4,2,2,4,1,[(4,1)]⟩ (.node 466 ⟨3,[(3,6)],3,2,2,3,1,[(3,7)]⟩ (.node 464 ⟨3,[(3,4)],3,2,2,3,1,[(3,3)]⟩ .leaf .leaf) (.node 467 ⟨3,[(3,7)],3,2,2,3,1,[(3,9)]⟩ .leaf .leaf)) (.node 476 ⟨3,[(4,6)],4,2,2,4,1,[(4,7)]⟩ (.node 474 ⟨3,[(4,4)],4,2,2,4,1,[(4,3)]⟩ .leaf .leaf) (.node 477 ⟨3,[(4,7)],4,2,2,4,1,[(4,9)]⟩ .leaf .leaf))) (.node 493 ⟨3,[(6,3)],6,2,2,6,1,[(6,1)]⟩ (.node 486 ⟨3,[(5,6)],5,2,2,5,1,[(5,7)]⟩ (.node 484 ⟨3,[(5,4)],5,2,2,5,1,[(5,3)]⟩ .leaf .leaf) (.node 487 ⟨3,[(5,7)],5,2,2,5,1,[(5,9)]⟩ .leaf .leaf)) (.node 496 ⟨3,[(6,6)],6,2,2,6,1,[(6,7)]⟩ (.node 494 ⟨3,[(6,4)],6,2,2,6,1,[(6,3)]⟩ .leaf .leaf) .leaf)))) (.node 536 ⟨3,[(10,6)],10,2,2,10,1,[(10,7)]⟩ (.node 517 ⟨3,[(8,7)],8,2,2,8,1,[(8,9)]⟩ (.node 507 ⟨3,[(7,7)],7,2,2,7,1,[(7,9)]⟩ (.node 504 ⟨3,[(7,4)],7,2,2,7,1,[(7,3)]⟩ (.node 503 ⟨3,[(7,3)],7,2,2,7,1,[(7,1)]⟩ .leaf .leaf) (.node 506 ⟨3,[(7,6)],7,2,2,7,1,[(7,7)]⟩ .leaf .leaf)) (.node 514 ⟨3,[(8,4)],8,2,2,8,1,[(8,3)]⟩ (.node 513 ⟨3,[(8,3)],8,2,2,8,1,[(8,1)]⟩ .leaf .leaf) (.node 516 ⟨3,[(8,6)],8,2,2,8,1,[(8,7)]⟩ .leaf .leaf))) (.node 527 ⟨3,[(9,7)],9,2,2,9,1,[(9,9)]⟩ (.node 524 ⟨3,[(9,4)],9,2,2,9,1,[(9,3)]⟩ (.node 523 ⟨3,[(9,3)],9,2,2,9,1,[(9,1)]⟩ .leaf .leaf) (.node 526 ⟨3,[(9,6)],9,2,2,9,1,[(9,7)]⟩ .leaf .leaf)) (.node 534 ⟨3,[(10,4)],10,2,2,10,1,[(10,3)]⟩ (.node 533 ⟨3,[(10,3)],10,2,2,10,1,[(10,1)]⟩ .leaf .leaf) .leaf))) (.node 556 ⟨3,[(12,6)],12,2,2,12,1,[(12,7)]⟩ (.node 546 ⟨3,[(11,6)],11,2,2,11,1,[(11,7)]⟩ (.node 543 ⟨3,[(11,3)],11,2,2,11,1,[(11,1)]⟩ (.node 537 ⟨3,[(10,7)],10,2,2,10,1,[(10,9)]⟩ .leaf .leaf) (.node 544 ⟨3,[(11,4)],11,2,2,11,1,[(11,3)]⟩ .leaf .leaf)) (.node 553 ⟨3,[(12,3)],12,2,2,12,1,[(12,1)]⟩ (.node 547 ⟨3,[(11,7)],11,2,2,11,1,[(11,9)]⟩ .leaf .leaf) (.node 554 ⟨3,[(12,4)],12,2,2,12,1,[(12,3)]⟩ .leaf .leaf))) (.node 566 ⟨3,[(13,6)],13,2,2,13,1,[(13,7)]⟩ (.node 563 ⟨3,[(13,3)],13,2,2,13,1,[(13,1)]⟩ (.node 557 ⟨3,[(12,7)],12,2,2,12,1,[(12,9)]⟩ .leaf .leaf) (.node 564 ⟨3,[(13,4)],13,2,2,13,1,[(13,3)]⟩ .leaf .leaf)) (.node 573 ⟨3,[(14,3)],14,2,2,14,1,[(14,1)]⟩ (.node 567 ⟨3,[(13,7)],13,2,2,13,1,[(13,9)]⟩ .leaf .leaf) .leaf))))) (.node 657 ⟨4,[(7,7)],7,2,2,7,3,[(7,9)]⟩ (.node 623 ⟨4,[(4,3)],4,2,2,4,3,[(4,1)]⟩ (.node 604 ⟨4,[(2,4)],2,2,2,2,3,[(2,3)]⟩ (.node 584 ⟨3,[(15,4)],15,2,2,15,1,[(15,3)]⟩ (.node 577 ⟨3,[(14,7)],14,2,2,14,1,[(14,9)]⟩ (.node 576 ⟨3,[(14,6)],14,2,2,14,1,[(14,7)]⟩ .leaf .leaf) (.node 583 ⟨3,[(15,3)],15,2,2,15,1,[(15,1)]⟩ .leaf .leaf)) (.node 587 ⟨3,[(15,7)],15,2,2,15,1,[(15,9)]⟩ (.node 586 ⟨3,[(15,6)],15,2,2,15,1,[(15,7)]⟩ .leaf .leaf) (.node 603 ⟨4,[(2,3)],2,2,2,2,3,[(2,1)]⟩ .leaf .leaf))) (.node 614 ⟨4,[(3,4)],3,2,2,3,3,[(3,3)]⟩ (.node 607 ⟨4,[(2,7)],2,2,2,2,3,[(2,9)]⟩ (.node 606 ⟨4,[(2,6)],2,2,2,2,3,[(2,7)]⟩ .leaf .leaf) (.node 613 ⟨4,[(3,3)],3,2,2,3,3,[(3,1)]⟩ .leaf .leaf)) (.node 617 ⟨4,[(3,7)],3,2,2,3,3,[(3,9)]⟩ (.node 616 ⟨4,[(3,6)],3,2,2,3,3,[(3,7)]⟩ .leaf .leaf) .leaf))) (.node 643 ⟨4,[(6,3)],6,2,2,6,3,[(6,1)]⟩ (.node 633 ⟨4,[(5,3)],5,2,2,5,3,[(5,1)]⟩ (.node 626 ⟨4,[(4,6)],4,2,2,4,3,[(4,7)]⟩ (.node 624 ⟨4,[(4,4)],4,2,2,4,3,[(4,3)]⟩ .leaf .leaf) (.node 627 ⟨4,[(4,7)],4,2,2,4,3,[(4,9)]⟩ .leaf .leaf)) (.node 636 ⟨4,[(5,6)],5,2,2,5,3,[(5,7)]⟩ (.node 634 ⟨4,[(5,4)],5,2,2,5,3,[(5,3)]⟩ .leaf .leaf) (.node 637 ⟨4,[(5,7)],5,2,2,5,3,[(5,9)]⟩ .leaf .leaf))) (.node 653 ⟨4,[(7,3)],7,2,2,7,3,[(7,1)]⟩ (.node 646 ⟨4,[(6,6)],6,2,2,6,3,[(6,7)]⟩ (.node 644 ⟨4,[(6,4)],6,2,2,6,3,[(6,3)]⟩ .leaf .leaf) (.node 647 ⟨4,[(6,7)],6,2,2,6,3,[(6,9)]⟩ .leaf .leaf)) (.node 656 ⟨4,[(7,6)],7,2,2,7,3,[(7,7)]⟩ (.node 654 ⟨4,[(7,4)],7,2,2,7,3,[(7,3)]⟩ .leaf .leaf) .leaf)))) (.node 696 ⟨4,[(11,6)],11,2,2,11,3,[(11,7)]⟩ (.node 677 ⟨4,[(9,7)],9,2,2,9,3,[(9,9)]⟩ (.node 667 ⟨4,[(8,7)],8,2,2,8,3,[(8,9)]⟩ (.node 664 ⟨4,[(8,4)],8,2,2,8,3,[(8,3)]⟩ (.node 663 ⟨4,[(8,3)],8,2,2,8,3,[(8,1)]⟩ .leaf .leaf) (.node 666 ⟨4,[(8,6)],8,2,2,8,3,[(8,7)]⟩ .leaf .leaf)) (.node 674 ⟨4,[(9,4)],9,2,2,9,3,[(9,3)]⟩ (.node 673 ⟨4,[(9,3)],9,2,2,9,3,[(9,1)]⟩ .leaf .leaf) (.node 676 ⟨4,[(9,6)],9,2,2,9,3,[(9,7)]⟩ .leaf .leaf))) (.node 687 ⟨4,[(10,7)],10,2,2,10,3,[(10,9)]⟩ (.node 684 ⟨4,[(10,4)],10,2,2,10,3,[(10,3)]⟩ (.node 683 ⟨4,[(10,3)],10,2,2,10,3,[(10,1)]⟩ .leaf .leaf) (.node 686 ⟨4,[(10,6)],10,2,2,10,3,[(10,7)]⟩ .leaf .leaf)) (.node 694 ⟨4,[(11,4)],11,2,2,11,3,[(11,3)]⟩ (.node 693 ⟨4,[(11,3)],11,2,2,11,3,[(11,1)]⟩ .leaf .leaf) .leaf))) (.node 716 ⟨4,[(13,6)],13,2,2,13,3,[(13,7)]⟩ (.node 706 ⟨4,[(12,6)],12,2,2,12,3,[(12,7)]⟩ (.node 703 ⟨4,[(12,3)],12,2,2,12,3,[(12,1)]⟩ (.node 697 ⟨4,[(11,7)],11,2,2,11,3,[(11,9)]⟩ .leaf .leaf) (.node 704 ⟨4,[(12,4)],12,2,2,12,3,[(12,3)]⟩ .leaf .leaf)) (.node 713 ⟨4,[(13,3)],13,2,2,13,3,[(13,1)]⟩ (.node 707 ⟨4,[(12,7)],12,2,2,12,3,[(12,9)]⟩ .leaf .leaf) (.node 714 ⟨4,[(13,4)],13,2,2,13,3,[(13,3)]⟩ .leaf .leaf))) (.node 726 ⟨4,[(14,6)],14,2,2,14,3,[(14,7)]⟩ (.node 723 ⟨4,[(14,3)],14,2,2,14,3,[(14,1)]⟩ (.node 717 ⟨4,[(13,7)],13,2,2,13,3,[(13,9)]⟩ .leaf .leaf) (.node 724 ⟨4,[(14,4)],14,2,2,14,3,[(14,3)]⟩ .leaf .leaf)) (.node 733 ⟨4,[(15,3)],15,2,2,15,3,[(15,1)]⟩ (.node 727 ⟨4,[(14,7)],14,2,2,14,3,[(14,9)]⟩ .leaf .leaf) .leaf)))))) (.node 1054 ⟨7,[(2,4)],2,2,2,2,9,[(2,3)]⟩ (.node 967 ⟨6,[(8,7)],8,2,2,8,7,[(8,9)]⟩ (.node 933 ⟨6,[(5,3)],5,2,2,5,7,[(5,1)]⟩ (.node 914 ⟨6,[(3,4)],3,2,2,3,7,[(3,3)]⟩ (.node 904 ⟨6,[(2,4)],2,2,2,2,7,[(2,3)]⟩ (.node 737 ⟨4,[(15,7)],15,2,2,15,3,[(15,9)]⟩ (.node 736 ⟨4,[(15,6)],15,2,2,15,3,[(15,7)]⟩ .leaf .leaf) (.node 903 ⟨6,[(2,3)],2,2,2,2,7,[(2,1)]⟩ .leaf .leaf)) (.node 907 ⟨6,[(2,7)],2,2,2,2,7,[(2,9)]⟩ (.node 906 ⟨6,[(2,6)],2,2,2,2,7,[(2,7)]⟩ .leaf .leaf) (.node 913 ⟨6,[(3,3)],3,2,2,3,7,[(3,1)]⟩ .leaf .leaf))) (.node 924 ⟨6,[(4,4)],4,2,2,4,7,[(4,3)]⟩ (.node 917 ⟨6,[(3,7)],3,2,2,3,7,[(3,9)]⟩ (.node 916 ⟨6,[(3,6)],3,2,2,3,7,[(3,7)]⟩ .leaf .leaf) (.node 923 ⟨6,[(4,3)],4,2,2,4,7,[(4,1)]⟩ .leaf .leaf)) (.node 927 ⟨6,[(4,7)],4,2,2,4,7,[(4,9)]⟩ (.node 926 ⟨6,[(4,6)],4,2,2,4,7,[(4,7)]⟩ .leaf .leaf) .leaf))) (.node 953 ⟨6,[(7,3)],7,2,2,7,7,[(7,1)]⟩ (.node 943 ⟨6,[(6,3)],6,2,2,6,7,[(6,1)]⟩ (.node 936 ⟨6,[(5,6)],5,2,2,5,7,[(5,7)]⟩ (.node 934 ⟨6,[(5,4)],5,2,2,5,7,[(5,3)]⟩ .leaf .leaf) (.node 937 ⟨6,[(5,7)],5,2,2,5,7,[(5,9)]⟩ .leaf .leaf)) (.node 946 ⟨6,[(6,6)],6,2,2,6,7,[(6,7)]⟩ (.node 944 ⟨6,[(6,4)],6,2,2,6,7,[(6,3)]⟩ .leaf .leaf) (.node 947 ⟨6,[(6,7)],6,2,2,6,7,[(6,9)]⟩ .leaf .leaf))) (.node 963 ⟨6,[(8,3)],8,2,2,8,7,[(8,1)]⟩ (.node 956 ⟨6,[(7,6)],7,2,2,7,7,[(7,7)]⟩ (.node 954 ⟨6,[(7,4)],7,2,2,7,7,[(7,3)]⟩ .leaf .leaf) (.node 957 ⟨6,[(7,7)],7,2,2,7,7,[(7,9)]⟩ .leaf .leaf)) (.node 966 ⟨6,[(8,6)],8,2,2,8,7,[(8,7)]⟩ (.node 964 ⟨6,[(8,4)],8,2,2,8,7,[(8,3)]⟩ .leaf .leaf) .leaf)))) (.node 1006 ⟨6,[(12,6)],12,2,2,12,7,[(12,7)]⟩ (.node 987 ⟨6,[(10,7)],10,2,2,10,7,[(10,9)]⟩ (.node 977 ⟨6,[(9,7)],9,2,2,9,7,[(9,9)]⟩ (.node 974 ⟨6,[(9,4)],9,2,2,9,7,[(9,3)]⟩ (.node 973 ⟨6,[(9,3)],9,2,2,9,7,[(9,1)]⟩ .leaf .leaf) (.node 976 ⟨6,[(9,6)],9,2,2,9,7,[(9,7)]⟩ .leaf .leaf)) (.node 984 ⟨6,[(10,4)],10,2,2,10,7,[(10,3)]⟩ (.node 983 ⟨6,[(10,3)],10,2,2,10,7,[(10,1)]⟩ .leaf .leaf) (.node 986 ⟨6,[(10,6)],10,2,2,10,7,[(10,7)]⟩ .leaf .leaf))) (.node 997 ⟨6,[(11,7)],11,2,2,11,7,[(11,9)]⟩ (.node 994 ⟨6,[(11,4)],11,2,2,11,7,[(11,3)]⟩ (.node 993 ⟨6,[(11,3)],11,2,2,11,7,[(11,1)]⟩ .leaf .leaf) (.node 996 ⟨6,[(11,6)],11,2,2,11,7,[(11,7)]⟩ .leaf .leaf)) (.node 1004 ⟨6,[(12,4)],12,2,2,12,7,[(12,3)]⟩ (.node 1003 ⟨6,[(12,3)],12,2,2,12,7,[(12,1)]⟩ .leaf .leaf) .leaf))) (.node 1026 ⟨6,[(14,6)],14,2,2,14,7,[(14,7)]⟩ (.node 1016 ⟨6,[(13,6)],13,2,2,13,7,[(13,7)]⟩ (.node 1013 ⟨6,[(13,3)],13,2,2,13,7,[(13,1)]⟩ (.node 1007 ⟨6,[(12,7)],12,2,2,12,7,[(12,9)]⟩ .leaf .leaf) (.node 1014 ⟨6,[(13,4)],13,2,2,13,7,[(13,3)]⟩ .leaf .leaf)) (.node 1023 ⟨6,[(14,3)],14,2,2,14,7,[(14,1)]⟩ (.node 1017 ⟨6,[(13,7)],13,2,2,13,7,[(13,9)]⟩ .leaf .leaf) (.node 1024 ⟨6,[(14,4)],14,2,2,14,7,[(14,3)]⟩ .leaf .leaf))) (.node 1036 ⟨6,[(15,6)],15,2,2,15,7,[(15,7)]⟩ (.node 1033 ⟨6,[(15,3)],15,2,2,15,7,[(15,1)]⟩ (.node 1027 ⟨6,[(14,7)],14,2,2,14,7,[(14,9)]⟩ .leaf .leaf) (.node 1034 ⟨6,[(15,4)],15,2,2,15,7,[(15,3)]⟩ .leaf .leaf)) (.node 1053 ⟨7,[(2,3)],2,2,2,2,9,[(2,1)]⟩ (.node 1037 ⟨6,[(15,7)],15,2,2,15,7,[(15,9)]⟩ .leaf .leaf) .leaf))))) (.node 1127 ⟨7,[(9,7)],9,2,2,9,9,[(9,9)]⟩ (.node 1093 ⟨7,[(6,3)],6,2,2,6,9,[(6,1)]⟩ (.node 1074 ⟨7,[(4,4)],4,2,2,4,9,[(4,3)]⟩ (.node 1064 ⟨7,[(3,4)],3,2,2,3,9,[(3,3)]⟩ (.node 1057 ⟨7,[(2,7)],2,2,2,2,9,[(2,9)]⟩ (.node 1056 ⟨7,[(2,6)],2,2,2,2,9,[(2,7)]⟩ .leaf .leaf) (.node 1063 ⟨7,[(3,3)],3,2,2,3,9,[(3,1)]⟩ .leaf .leaf)) (.node 1067 ⟨7,[(3,7)],3,2,2,3,9,[(3,9)]⟩ (.node 1066 ⟨7,[(3,6)],3,2,2,3,9,[(3,7)]⟩ .leaf .leaf) (.node 1073 ⟨7,[(4,3)],4,2,2,4,9,[(4,1)]⟩ .leaf .leaf))) (.node 1084 ⟨7,[(5,4)],5,2,2,5,9,[(5,3)]⟩ (.node 1077 ⟨7,[(4,7)],4,2,2,4,9,[(4,9)]⟩ (.node 1076 ⟨7,[(4,6)],4,2,2,4,9,[(4,7)]⟩ .leaf .leaf) (.node 1083 ⟨7,[(5,3)],5,2,2,5,9,[(5,1)]⟩ .leaf .leaf)) (.node 1087 ⟨7,[(5,7)],5,2,2,5,9,[(5,9)]⟩ (.node 1086 ⟨7,[(5,6)],5,2,2,5,9,[(5,7)]⟩ .leaf .leaf) .leaf))) (.node 1113 ⟨7,[(8,3)],8,2,2,8,9,[(8,1)]⟩ (.node 1103 ⟨7,[(7,3)],7,2,2,7,9,[(7,1)]⟩ (.node 1096 ⟨7,[(6,6)],6,2,2,6,9,[(6,7)]⟩ (.node 1094 ⟨7,[(6,4)],6,2,2,6,9,[(6,3)]⟩ .leaf .leaf) (.node 1097 ⟨7,[(6,7)],6,2,2,6,9,[(6,9)]⟩ .leaf .leaf)) (.node 1106 ⟨7,[(7,6)],7,2,2,7,9,[(7,7)]⟩ (.node 1104 ⟨7,[(7,4)],7,2,2,7,9,[(7,3)]⟩ .leaf .leaf) (.node 1107 ⟨7,[(7,7)],7,2,2,7,9,[(7,9)]⟩ .leaf .leaf))) (.node 1123 ⟨7,[(9,3)],9,2,2,9,9,[(9,1)]⟩ (.node 1116 ⟨7,[(8,6)],8,2,2,8,9,[(8,7)]⟩ (.node 1114 ⟨7,[(8,4)],8,2,2,8,9,[(8,3)]⟩ .leaf .leaf) (.node 1117 ⟨7,[(8,7)],8,2,2,8,9,[(8,9)]⟩ .leaf .leaf)) (.node 1126 ⟨7,[(9,6)],9,2,2,9,9,[(9,7)]⟩ (.node 1124 ⟨7,[(9,4)],9,2,2,9,9,[(9,3)]⟩ .leaf .leaf) .leaf)))) (.node 1166 ⟨7,[(13,6)],13,2,2,13,9,[(13,7)]⟩ (.node 1147 ⟨7,[(11,7)],11,2,2,11,9,[(11,9)]⟩ (.node 1137 ⟨7,[(10,7)],10,2,2,10,9,[(10,9)]⟩ (.node 1134 ⟨7,[(10,4)],10,2,2,10,9,[(10,3)]⟩ (.node 1133 ⟨7,[(10,3)],10,2,2,10,9,[(10,1)]⟩ .leaf .leaf) (.node 1136 ⟨7,[(10,6)],10,2,2,10,9,[(10,7)]⟩ .leaf .leaf)) (.node 1144 ⟨7,[(11,4)],11,2,2,11,9,[(11,3)]⟩ (.node 1143 ⟨7,[(11,3)],11,2,2,11,9,[(11,1)]⟩ .leaf .leaf) (.node 1146 ⟨7,[(11,6)],11,2,2,11,9,[(11,7)]⟩ .leaf .leaf))) (.node 1157 ⟨7,[(12,7)],12,2,2,12,9,[(12,9)]⟩ (.node 1154 ⟨7,[(12,4)],12,2,2,12,9,[(12,3)]⟩ (.node 1153 ⟨7,[(12,3)],12,2,2,12,9,[(12,1)]⟩ .leaf .leaf) (.node 1156 ⟨7,[(12,6)],12,2,2,12,9,[(12,7)]⟩ .leaf .leaf)) (.node 1164 ⟨7,[(13,4)],13,2,2,13,9,[(13,3)]⟩ (.node 1163 ⟨7,[(13,3)],13,2,2,13,9,[(13,1)]⟩ .leaf .leaf) .leaf))) (.node 1184 ⟨7,[(15,4)],15,2,2,15,9,[(15,3)]⟩ (.node 1176 ⟨7,[(14,6)],14,2,2,14,9,[(14,7)]⟩ (.node 1173 ⟨7,[(14,3)],14,2,2,14,9,[(14,1)]⟩ (.node 1167 ⟨7,[(13,7)],13,2,2,13,9,[(13,9)]⟩ .leaf .leaf) (.node 1174 ⟨7,[(14,4)],14,2,2,14,9,[(14,3)]⟩ .leaf .leaf)) (.node 1183 ⟨7,[(15,3)],15,2,2,15,9,[(15,1)]⟩ (.node 1177 ⟨7,[(14,7)],14,2,2,14,9,[(14,9)]⟩ .leaf .leaf) .leaf)) (.node 1354 ⟨9,[(2,4)],2,2,2,2,4,[(2,4)]⟩ (.node 1187 ⟨7,[(15,7)],15,2,2,15,9,[(15,9)]⟩ (.node 1186 ⟨7,[(15,6)],15,2,2,15,9,[(15,7)]⟩ .leaf .leaf) (.node 1353 ⟨9,[(2,3)],2,2,2,3,4,[(3,4)]⟩ .leaf .leaf)) (.node 1359 ⟨9,[(2,9)],2,2,2,4,4,[(4,6)]⟩ (.node 1356 ⟨9,[(2,6)],2,2,2,3,4,[(3,6)]⟩ .leaf .leaf) .leaf)))))))
private def tnaf2UpTop1 : TUpBst := (.node 736 ⟨4,[(15,6)],15,2,2,15,3,[(15,7)]⟩ (.node 576 ⟨3,[(14,6)],14,2,2,14,1,[(14,7)]⟩ (.node 497 ⟨3,[(6,7)],6,2,2,6,1,[(6,9)]⟩ (.node 466 ⟨3,[(3,6)],3,2,2,3,1,[(3,7)]⟩ (.node 156 ⟨1,[(2,6)],2,2,2,2,6,[(2,6)]⟩ (.node 7 ⟨7,[],0,1,1,0,9,[]⟩ (.node 6 ⟨6,[],0,1,1,0,7,[]⟩ .leaf .leaf) (.node 9 ⟨9,[],0,1,2,2,4,[(2,6)]⟩ .leaf .leaf)) (.node 456 ⟨3,[(2,6)],2,2,2,2,1,[(2,7)]⟩ (.node 157 ⟨1,[(2,7)],2,2,2,3,6,[(3,6)]⟩ .leaf .leaf) (.node 457 ⟨3,[(2,7)],2,2,2,2,1,[(2,9)]⟩ .leaf .leaf))) (.node 486 ⟨3,[(5,6)],5,2,2,5,1,[(5,7)]⟩ (.node 476 ⟨3,[(4,6)],4,2,2,4,1,[(4,7)]⟩ (.node 467 ⟨3,[(3,7)],3,2,2,3,1,[(3,9)]⟩ .leaf .leaf) (.node 477 ⟨3,[(4,7)],4,2,2,4,1,[(4,9)]⟩ .leaf .leaf)) (.node 496 ⟨3,[(6,6)],6,2,2,6,1,[(6,7)]⟩ (.node 487 ⟨3,[(5,7)],5,2,2,5,1,[(5,9)]⟩ .leaf .leaf) .leaf))) (.node 537 ⟨3,[(10,7)],10,2,2,10,1,[(10,9)]⟩ (.node 517 ⟨3,[(8,7)],8,2,2,8,1,[(8,9)]⟩ (.node 507 ⟨3,[(7,7)],7,2,2,7,1,[(7,9)]⟩ (.node 506 ⟨3,[(7,6)],7,2,2,7,1,[(7,7)]⟩ .leaf .leaf) (.node 516 ⟨3,[(8,6)],8,2,2,8,1,[(8,7)]⟩ .leaf .leaf)) (.node 527 ⟨3,[(9,7)],9,2,2,9,1,[(9,9)]⟩ (.node 526 ⟨3,[(9,6)],9,2,2,9,1,[(9,7)]⟩ .leaf .leaf) (.node 536 ⟨3,[(10,6)],10,2,2,10,1,[(10,7)]⟩ .leaf .leaf))) (.node 557 ⟨3,[(12,7)],12,2,2,12,1,[(12,9)]⟩ (.node 547 ⟨3,[(11,7)],11,2,2,11,1,[(11,9)]⟩ (.node 546 ⟨3,[(11,6)],11,2,2,11,1,[(11,7)]⟩ .leaf .leaf) (.node 556 ⟨3,[(12,6)],12,2,2,12,1,[(12,7)]⟩ .leaf .leaf)) (.node 567 ⟨3,[(13,7)],13,2,2,13,1,[(13,9)]⟩ (.node 566 ⟨3,[(13,6)],13,2,2,13,1,[(13,7)]⟩ .leaf .leaf) .leaf)))) (.node 657 ⟨4,[(7,7)],7,2,2,7,3,[(7,9)]⟩ (.node 626 ⟨4,[(4,6)],4,2,2,4,3,[(4,7)]⟩ (.node 606 ⟨4,[(2,6)],2,2,2,2,3,[(2,7)]⟩ (.node 586 ⟨3,[(15,6)],15,2,2,15,1,[(15,7)]⟩ (.node 577 ⟨3,[(14,7)],14,2,2,14,1,[(14,9)]⟩ .leaf .leaf) (.node 587 ⟨3,[(15,7)],15,2,2,15,1,[(15,9)]⟩ .leaf .leaf)) (.node 616 ⟨4,[(3,6)],3,2,2,3,3,[(3,7)]⟩ (.node 607 ⟨4,[(2,7)],2,2,2,2,3,[(2,9)]⟩ .leaf .leaf) (.node 617 ⟨4,[(3,7)],3,2,2,3,3,[(3,9)]⟩ .leaf .leaf))) (.node 646 ⟨4,[(6,6)],6,2,2,6,3,[(6,7)]⟩ (.node 636 ⟨4,[(5,6)],5,2,2,5,3,[(5,7)]⟩ (.node 627 ⟨4,[(4,7)],4,2,2,4,3,[(4,9)]⟩ .leaf .leaf) (.node 637 ⟨4,[(5,7)],5,2,2,5,3,[(5,9)]⟩ .leaf .leaf)) (.node 656 ⟨4,[(7,6)],7,2,2,7,3,[(7,7)]⟩ (.node 647 ⟨4,[(6,7)],6,2,2,6,3,[(6,9)]⟩ .leaf .leaf) .leaf))) (.node 697 ⟨4,[(11,7)],11,2,2,11,3,[(11,9)]⟩ (.node 677 ⟨4,[(9,7)],9,2,2,9,3,[(9,9)]⟩ (.node 667 ⟨4,[(8,7)],8,2,2,8,3,[(8,9)]⟩ (.node 666 ⟨4,[(8,6)],8,2,2,8,3,[(8,7)]⟩ .leaf .leaf) (.node 676 ⟨4,[(9,6)],9,2,2,9,3,[(9,7)]⟩ .leaf .leaf)) (.node 687 ⟨4,[(10,7)],10,2,2,10,3,[(10,9)]⟩ (.node 686 ⟨4,[(10,6)],10,2,2,10,3,[(10,7)]⟩ .leaf .leaf) (.node 696 ⟨4,[(11,6)],11,2,2,11,3,[(11,7)]⟩ .leaf .leaf))) (.node 717 ⟨4,[(13,7)],13,2,2,13,3,[(13,9)]⟩ (.node 707 ⟨4,[(12,7)],12,2,2,12,3,[(12,9)]⟩ (.node 706 ⟨4,[(12,6)],12,2,2,12,3,[(12,7)]⟩ .leaf .leaf) (.node 716 ⟨4,[(13,6)],13,2,2,13,3,[(13,7)]⟩ .leaf .leaf)) (.node 727 ⟨4,[(14,7)],14,2,2,14,3,[(14,9)]⟩ (.node 726 ⟨4,[(14,6)],14,2,2,14,3,[(14,7)]⟩ .leaf .leaf) .leaf))))) (.node 1056 ⟨7,[(2,6)],2,2,2,2,9,[(2,7)]⟩ (.node 967 ⟨6,[(8,7)],8,2,2,8,7,[(8,9)]⟩ (.node 936 ⟨6,[(5,6)],5,2,2,5,7,[(5,7)]⟩ (.node 916 ⟨6,[(3,6)],3,2,2,3,7,[(3,7)]⟩ (.node 906 ⟨6,[(2,6)],2,2,2,2,7,[(2,7)]⟩ (.node 737 ⟨4,[(15,7)],15,2,2,15,3,[(15,9)]⟩ .leaf .leaf) (.node 907 ⟨6,[(2,7)],2,2,2,2,7,[(2,9)]⟩ .leaf .leaf)) (.node 926 ⟨6,[(4,6)],4,2,2,4,7,[(4,7)]⟩ (.node 917 ⟨6,[(3,7)],3,2,2,3,7,[(3,9)]⟩ .leaf .leaf) (.node 927 ⟨6,[(4,7)],4,2,2,4,7,[(4,9)]⟩ .leaf .leaf))) (.node 956 ⟨6,[(7,6)],7,2,2,7,7,[(7,7)]⟩ (.node 946 ⟨6,[(6,6)],6,2,2,6,7,[(6,7)]⟩ (.node 937 ⟨6,[(5,7)],5,2,2,5,7,[(5,9)]⟩ .leaf .leaf) (.node 947 ⟨6,[(6,7)],6,2,2,6,7,[(6,9)]⟩ .leaf .leaf)) (.node 966 ⟨6,[(8,6)],8,2,2,8,7,[(8,7)]⟩ (.node 957 ⟨6,[(7,7)],7,2,2,7,7,[(7,9)]⟩ .leaf .leaf) .leaf))) (.node 1007 ⟨6,[(12,7)],12,2,2,12,7,[(12,9)]⟩ (.node 987 ⟨6,[(10,7)],10,2,2,10,7,[(10,9)]⟩ (.node 977 ⟨6,[(9,7)],9,2,2,9,7,[(9,9)]⟩ (.node 976 ⟨6,[(9,6)],9,2,2,9,7,[(9,7)]⟩ .leaf .leaf) (.node 986 ⟨6,[(10,6)],10,2,2,10,7,[(10,7)]⟩ .leaf .leaf)) (.node 997 ⟨6,[(11,7)],11,2,2,11,7,[(11,9)]⟩ (.node 996 ⟨6,[(11,6)],11,2,2,11,7,[(11,7)]⟩ .leaf .leaf) (.node 1006 ⟨6,[(12,6)],12,2,2,12,7,[(12,7)]⟩ .leaf .leaf))) (.node 1027 ⟨6,[(14,7)],14,2,2,14,7,[(14,9)]⟩ (.node 1017 ⟨6,[(13,7)],13,2,2,13,7,[(13,9)]⟩ (.node 1016 ⟨6,[(13,6)],13,2,2,13,7,[(13,7)]⟩ .leaf .leaf) (.node 1026 ⟨6,[(14,6)],14,2,2,14,7,[(14,7)]⟩ .leaf .leaf)) (.node 1037 ⟨6,[(15,7)],15,2,2,15,7,[(15,9)]⟩ (.node 1036 ⟨6,[(15,6)],15,2,2,15,7,[(15,7)]⟩ .leaf .leaf) .leaf)))) (.node 1127 ⟨7,[(9,7)],9,2,2,9,9,[(9,9)]⟩ (.node 1096 ⟨7,[(6,6)],6,2,2,6,9,[(6,7)]⟩ (.node 1076 ⟨7,[(4,6)],4,2,2,4,9,[(4,7)]⟩ (.node 1066 ⟨7,[(3,6)],3,2,2,3,9,[(3,7)]⟩ (.node 1057 ⟨7,[(2,7)],2,2,2,2,9,[(2,9)]⟩ .leaf .leaf) (.node 1067 ⟨7,[(3,7)],3,2,2,3,9,[(3,9)]⟩ .leaf .leaf)) (.node 1086 ⟨7,[(5,6)],5,2,2,5,9,[(5,7)]⟩ (.node 1077 ⟨7,[(4,7)],4,2,2,4,9,[(4,9)]⟩ .leaf .leaf) (.node 1087 ⟨7,[(5,7)],5,2,2,5,9,[(5,9)]⟩ .leaf .leaf))) (.node 1116 ⟨7,[(8,6)],8,2,2,8,9,[(8,7)]⟩ (.node 1106 ⟨7,[(7,6)],7,2,2,7,9,[(7,7)]⟩ (.node 1097 ⟨7,[(6,7)],6,2,2,6,9,[(6,9)]⟩ .leaf .leaf) (.node 1107 ⟨7,[(7,7)],7,2,2,7,9,[(7,9)]⟩ .leaf .leaf)) (.node 1126 ⟨7,[(9,6)],9,2,2,9,9,[(9,7)]⟩ (.node 1117 ⟨7,[(8,7)],8,2,2,8,9,[(8,9)]⟩ .leaf .leaf) .leaf))) (.node 1167 ⟨7,[(13,7)],13,2,2,13,9,[(13,9)]⟩ (.node 1147 ⟨7,[(11,7)],11,2,2,11,9,[(11,9)]⟩ (.node 1137 ⟨7,[(10,7)],10,2,2,10,9,[(10,9)]⟩ (.node 1136 ⟨7,[(10,6)],10,2,2,10,9,[(10,7)]⟩ .leaf .leaf) (.node 1146 ⟨7,[(11,6)],11,2,2,11,9,[(11,7)]⟩ .leaf .leaf)) (.node 1157 ⟨7,[(12,7)],12,2,2,12,9,[(12,9)]⟩ (.node 1156 ⟨7,[(12,6)],12,2,2,12,9,[(12,7)]⟩ .leaf .leaf) (.node 1166 ⟨7,[(13,6)],13,2,2,13,9,[(13,7)]⟩ .leaf .leaf))) (.node 1187 ⟨7,[(15,7)],15,2,2,15,9,[(15,9)]⟩ (.node 1177 ⟨7,[(14,7)],14,2,2,14,9,[(14,9)]⟩ (.node 1176 ⟨7,[(14,6)],14,2,2,14,9,[(14,7)]⟩ .leaf .leaf) (.node 1186 ⟨7,[(15,6)],15,2,2,15,9,[(15,7)]⟩ .leaf .leaf)) (.node 1359 ⟨9,[(2,9)],2,2,2,4,4,[(4,6)]⟩ (.node 1356 ⟨9,[(2,6)],2,2,2,3,4,[(3,6)]⟩ .leaf .leaf) .leaf))))))
private def tnaf2UpReg2 : TUpBst := (.node 726 ⟨4,[(14,6)],14,2,2,14,1,[(14,9)]⟩ (.node 634 ⟨4,[(5,4)],5,2,2,5,1,[(5,1)]⟩ (.node 157 ⟨1,[(2,7)],2,2,2,3,7,[(3,7)]⟩ (.node 7 ⟨7,[],0,1,2,2,4,[(2,6)]⟩ (.node 4 ⟨4,[],0,1,1,0,1,[]⟩ (.node 3 ⟨3,[],0,1,2,2,6,[(2,4)]⟩ (.node 1 ⟨1,[],0,1,2,2,7,[(2,3)]⟩ .leaf .leaf) .leaf) (.node 6 ⟨6,[],0,1,1,0,9,[]⟩ .leaf .leaf)) (.node 154 ⟨1,[(2,4)],2,2,2,3,7,[(3,3)]⟩ (.node 151 ⟨1,[(2,1)],2,2,2,4,7,[(4,3)]⟩ (.node 9 ⟨9,[],0,1,2,2,3,[(2,7)]⟩ .leaf .leaf) .leaf) (.node 156 ⟨1,[(2,6)],2,2,2,2,7,[(2,7)]⟩ .leaf .leaf))) (.node 614 ⟨4,[(3,4)],3,2,2,3,1,[(3,1)]⟩ (.node 604 ⟨4,[(2,4)],2,2,2,2,1,[(2,1)]⟩ (.node 456 ⟨3,[(2,6)],2,2,2,3,6,[(3,6)]⟩ (.node 453 ⟨3,[(2,3)],2,2,2,4,6,[(4,4)]⟩ .leaf .leaf) .leaf) (.node 606 ⟨4,[(2,6)],2,2,2,2,1,[(2,9)]⟩ .leaf .leaf)) (.node 624 ⟨4,[(4,4)],4,2,2,4,1,[(4,1)]⟩ (.node 616 ⟨4,[(3,6)],3,2,2,3,1,[(3,9)]⟩ .leaf .leaf) (.node 626 ⟨4,[(4,6)],4,2,2,4,1,[(4,9)]⟩ .leaf .leaf)))) (.node 684 ⟨4,[(10,4)],10,2,2,10,1,[(10,1)]⟩ (.node 656 ⟨4,[(7,6)],7,2,2,7,1,[(7,9)]⟩ (.node 646 ⟨4,[(6,6)],6,2,2,6,1,[(6,9)]⟩ (.node 644 ⟨4,[(6,4)],6,2,2,6,1,[(6,1)]⟩ (.node 636 ⟨4,[(5,6)],5,2,2,5,1,[(5,9)]⟩ .leaf .leaf) .leaf) (.node 654 ⟨4,[(7,4)],7,2,2,7,1,[(7,1)]⟩ .leaf .leaf)) (.node 674 ⟨4,[(9,4)],9,2,2,9,1,[(9,1)]⟩ (.node 666 ⟨4,[(8,6)],8,2,2,8,1,[(8,9)]⟩ (.node 664 ⟨4,[(8,4)],8,2,2,8,1,[(8,1)]⟩ .leaf .leaf) .leaf) (.node 676 ⟨4,[(9,6)],9,2,2,9,1,[(9,9)]⟩ .leaf .leaf))) (.node 706 ⟨4,[(12,6)],12,2,2,12,1,[(12,9)]⟩ (.node 696 ⟨4,[(11,6)],11,2,2,11,1,[(11,9)]⟩ (.node 694 ⟨4,[(11,4)],11,2,2,11,1,[(11,1)]⟩ (.node 686 ⟨4,[(10,6)],10,2,2,10,1,[(10,9)]⟩ .leaf .leaf) .leaf) (.node 704 ⟨4,[(12,4)],12,2,2,12,1,[(12,1)]⟩ .leaf .leaf)) (.node 716 ⟨4,[(13,6)],13,2,2,13,1,[(13,9)]⟩ (.node 714 ⟨4,[(13,4)],13,2,2,13,1,[(13,1)]⟩ .leaf .leaf) (.node 724 ⟨4,[(14,4)],14,2,2,14,1,[(14,1)]⟩ .leaf .leaf))))) (.node 984 ⟨6,[(10,4)],10,2,2,10,9,[(10,1)]⟩ (.node 936 ⟨6,[(5,6)],5,2,2,5,9,[(5,9)]⟩ (.node 914 ⟨6,[(3,4)],3,2,2,3,9,[(3,1)]⟩ (.node 904 ⟨6,[(2,4)],2,2,2,2,9,[(2,1)]⟩ (.node 736 ⟨4,[(15,6)],15,2,2,15,1,[(15,9)]⟩ (.node 734 ⟨4,[(15,4)],15,2,2,15,1,[(15,1)]⟩ .leaf .leaf) .leaf) (.node 906 ⟨6,[(2,6)],2,2,2,2,9,[(2,9)]⟩ .leaf .leaf)) (.node 926 ⟨6,[(4,6)],4,2,2,4,9,[(4,9)]⟩ (.node 924 ⟨6,[(4,4)],4,2,2,4,9,[(4,1)]⟩ (.node 916 ⟨6,[(3,6)],3,2,2,3,9,[(3,9)]⟩ .leaf .leaf) .leaf) (.node 934 ⟨6,[(5,4)],5,2,2,5,9,[(5,1)]⟩ .leaf .leaf))) (.node 964 ⟨6,[(8,4)],8,2,2,8,9,[(8,1)]⟩ (.node 954 ⟨6,[(7,4)],7,2,2,7,9,[(7,1)]⟩ (.node 946 ⟨6,[(6,6)],6,2,2,6,9,[(6,9)]⟩ (.node 944 ⟨6,[(6,4)],6,2,2,6,9,[(6,1)]⟩ .leaf .leaf) .leaf) (.node 956 ⟨6,[(7,6)],7,2,2,7,9,[(7,9)]⟩ .leaf .leaf)) (.node 974 ⟨6,[(9,4)],9,2,2,9,9,[(9,1)]⟩ (.node 966 ⟨6,[(8,6)],8,2,2,8,9,[(8,9)]⟩ .leaf .leaf) (.node 976 ⟨6,[(9,6)],9,2,2,9,9,[(9,9)]⟩ .leaf .leaf)))) (.node 1026 ⟨6,[(14,6)],14,2,2,14,9,[(14,9)]⟩ (.node 1006 ⟨6,[(12,6)],12,2,2,12,9,[(12,9)]⟩ (.node 996 ⟨6,[(11,6)],11,2,2,11,9,[(11,9)]⟩ (.node 994 ⟨6,[(11,4)],11,2,2,11,9,[(11,1)]⟩ (.node 986 ⟨6,[(10,6)],10,2,2,10,9,[(10,9)]⟩ .leaf .leaf) .leaf) (.node 1004 ⟨6,[(12,4)],12,2,2,12,9,[(12,1)]⟩ .leaf .leaf)) (.node 1016 ⟨6,[(13,6)],13,2,2,13,9,[(13,9)]⟩ (.node 1014 ⟨6,[(13,4)],13,2,2,13,9,[(13,1)]⟩ .leaf .leaf) (.node 1024 ⟨6,[(14,4)],14,2,2,14,9,[(14,1)]⟩ .leaf .leaf))) (.node 1353 ⟨9,[(2,3)],2,2,2,3,3,[(3,3)]⟩ (.node 1054 ⟨7,[(2,4)],2,2,2,3,4,[(3,4)]⟩ (.node 1036 ⟨6,[(15,6)],15,2,2,15,9,[(15,9)]⟩ (.node 1034 ⟨6,[(15,4)],15,2,2,15,9,[(15,1)]⟩ .leaf .leaf) .leaf) (.node 1057 ⟨7,[(2,7)],2,2,2,4,4,[(4,6)]⟩ .leaf .leaf)) (.node 1356 ⟨9,[(2,6)],2,2,2,3,3,[(3,7)]⟩ (.node 1354 ⟨9,[(2,4)],2,2,2,2,3,[(2,3)]⟩ .leaf .leaf) (.node 1359 ⟨9,[(2,9)],2,2,2,4,3,[(4,7)]⟩ .leaf .leaf))))))
private def tnaf2UpTop2 : TUpBst := (.node 726 ⟨4,[(14,6)],14,2,2,14,1,[(14,9)]⟩ (.node 636 ⟨4,[(5,6)],5,2,2,5,1,[(5,9)]⟩ (.node 157 ⟨1,[(2,7)],2,2,2,3,7,[(3,7)]⟩ (.node 9 ⟨9,[],0,1,2,2,3,[(2,7)]⟩ (.node 7 ⟨7,[],0,1,2,2,4,[(2,6)]⟩ (.node 6 ⟨6,[],0,1,1,0,9,[]⟩ .leaf .leaf) .leaf) (.node 156 ⟨1,[(2,6)],2,2,2,2,7,[(2,7)]⟩ .leaf .leaf)) (.node 616 ⟨4,[(3,6)],3,2,2,3,1,[(3,9)]⟩ (.node 606 ⟨4,[(2,6)],2,2,2,2,1,[(2,9)]⟩ (.node 456 ⟨3,[(2,6)],2,2,2,3,6,[(3,6)]⟩ .leaf .leaf) .leaf) (.node 626 ⟨4,[(4,6)],4,2,2,4,1,[(4,9)]⟩ .leaf .leaf))) (.node 686 ⟨4,[(10,6)],10,2,2,10,1,[(10,9)]⟩ (.node 666 ⟨4,[(8,6)],8,2,2,8,1,[(8,9)]⟩ (.node 656 ⟨4,[(7,6)],7,2,2,7,1,[(7,9)]⟩ (.node 646 ⟨4,[(6,6)],6,2,2,6,1,[(6,9)]⟩ .leaf .leaf) .leaf) (.node 676 ⟨4,[(9,6)],9,2,2,9,1,[(9,9)]⟩ .leaf .leaf)) (.node 706 ⟨4,[(12,6)],12,2,2,12,1,[(12,9)]⟩ (.node 696 ⟨4,[(11,6)],11,2,2,11,1,[(11,9)]⟩ .leaf .leaf) (.node 716 ⟨4,[(13,6)],13,2,2,13,1,[(13,9)]⟩ .leaf .leaf)))) (.node 986 ⟨6,[(10,6)],10,2,2,10,9,[(10,9)]⟩ (.node 936 ⟨6,[(5,6)],5,2,2,5,9,[(5,9)]⟩ (.node 916 ⟨6,[(3,6)],3,2,2,3,9,[(3,9)]⟩ (.node 906 ⟨6,[(2,6)],2,2,2,2,9,[(2,9)]⟩ (.node 736 ⟨4,[(15,6)],15,2,2,15,1,[(15,9)]⟩ .leaf .leaf) .leaf) (.node 926 ⟨6,[(4,6)],4,2,2,4,9,[(4,9)]⟩ .leaf .leaf)) (.node 966 ⟨6,[(8,6)],8,2,2,8,9,[(8,9)]⟩ (.node 956 ⟨6,[(7,6)],7,2,2,7,9,[(7,9)]⟩ (.node 946 ⟨6,[(6,6)],6,2,2,6,9,[(6,9)]⟩ .leaf .leaf) .leaf) (.node 976 ⟨6,[(9,6)],9,2,2,9,9,[(9,9)]⟩ .leaf .leaf))) (.node 1036 ⟨6,[(15,6)],15,2,2,15,9,[(15,9)]⟩ (.node 1016 ⟨6,[(13,6)],13,2,2,13,9,[(13,9)]⟩ (.node 1006 ⟨6,[(12,6)],12,2,2,12,9,[(12,9)]⟩ (.node 996 ⟨6,[(11,6)],11,2,2,11,9,[(11,9)]⟩ .leaf .leaf) .leaf) (.node 1026 ⟨6,[(14,6)],14,2,2,14,9,[(14,9)]⟩ .leaf .leaf)) (.node 1356 ⟨9,[(2,6)],2,2,2,3,3,[(3,7)]⟩ (.node 1057 ⟨7,[(2,7)],2,2,2,4,4,[(4,6)]⟩ .leaf .leaf) (.node 1359 ⟨9,[(2,9)],2,2,2,4,3,[(4,7)]⟩ .leaf .leaf)))))
private def tnaf2UpReg3 : TUpBst := (.node 453 ⟨3,[(2,3)],2,2,2,4,7,[(4,3)]⟩ (.node 9 ⟨9,[],0,1,2,2,1,[(2,9)]⟩ (.node 4 ⟨4,[],0,1,2,2,6,[(2,4)]⟩ (.node 3 ⟨3,[],0,1,2,2,7,[(2,3)]⟩ (.node 1 ⟨1,[],0,1,2,2,9,[(2,1)]⟩ .leaf .leaf) .leaf) (.node 7 ⟨7,[],0,1,2,2,3,[(2,7)]⟩ (.node 6 ⟨6,[],0,1,2,2,4,[(2,6)]⟩ .leaf .leaf) .leaf)) (.node 156 ⟨1,[(2,6)],2,2,2,2,9,[(2,9)]⟩ (.node 154 ⟨1,[(2,4)],2,2,2,3,9,[(3,1)]⟩ (.node 151 ⟨1,[(2,1)],2,2,2,4,9,[(4,1)]⟩ .leaf .leaf) .leaf) (.node 157 ⟨1,[(2,7)],2,2,2,3,9,[(3,9)]⟩ .leaf .leaf))) (.node 1057 ⟨7,[(2,7)],2,2,2,4,3,[(4,7)]⟩ (.node 906 ⟨6,[(2,6)],2,2,2,4,4,[(4,6)]⟩ (.node 604 ⟨4,[(2,4)],2,2,2,4,6,[(4,4)]⟩ (.node 456 ⟨3,[(2,6)],2,2,2,3,7,[(3,7)]⟩ .leaf .leaf) .leaf) (.node 1054 ⟨7,[(2,4)],2,2,2,3,3,[(3,3)]⟩ .leaf .leaf)) (.node 1356 ⟨9,[(2,6)],2,2,2,3,1,[(3,9)]⟩ (.node 1354 ⟨9,[(2,4)],2,2,2,2,1,[(2,1)]⟩ (.node 1353 ⟨9,[(2,3)],2,2,2,3,1,[(3,1)]⟩ .leaf .leaf) .leaf) (.node 1359 ⟨9,[(2,9)],2,2,2,4,1,[(4,9)]⟩ .leaf .leaf))))
private def tnaf2UpTop3 : TUpBst := (.node 456 ⟨3,[(2,6)],2,2,2,3,7,[(3,7)]⟩ (.node 9 ⟨9,[],0,1,2,2,1,[(2,9)]⟩ (.node 7 ⟨7,[],0,1,2,2,3,[(2,7)]⟩ (.node 6 ⟨6,[],0,1,2,2,4,[(2,6)]⟩ .leaf .leaf) .leaf) (.node 157 ⟨1,[(2,7)],2,2,2,3,9,[(3,9)]⟩ (.node 156 ⟨1,[(2,6)],2,2,2,2,9,[(2,9)]⟩ .leaf .leaf) .leaf)) (.node 1356 ⟨9,[(2,6)],2,2,2,3,1,[(3,9)]⟩ (.node 1057 ⟨7,[(2,7)],2,2,2,4,3,[(4,7)]⟩ (.node 906 ⟨6,[(2,6)],2,2,2,4,4,[(4,6)]⟩ .leaf .leaf) .leaf) (.node 1359 ⟨9,[(2,9)],2,2,2,4,1,[(4,9)]⟩ .leaf .leaf)))
private def tnaf2UpReg4 : TUpBst := (.node 456 ⟨3,[(2,6)],2,2,2,3,9,[(3,9)]⟩ (.node 7 ⟨7,[],0,1,2,2,1,[(2,9)]⟩ (.node 4 ⟨4,[],0,1,2,2,7,[(2,3)]⟩ (.node 3 ⟨3,[],0,1,2,2,9,[(2,1)]⟩ .leaf .leaf) (.node 6 ⟨6,[],0,1,2,2,3,[(2,7)]⟩ .leaf .leaf)) (.node 453 ⟨3,[(2,3)],2,2,2,4,9,[(4,1)]⟩ (.node 156 ⟨1,[(2,6)],2,2,2,4,4,[(4,6)]⟩ .leaf .leaf) .leaf)) (.node 1054 ⟨7,[(2,4)],2,2,2,3,1,[(3,1)]⟩ (.node 906 ⟨6,[(2,6)],2,2,2,4,3,[(4,7)]⟩ (.node 604 ⟨4,[(2,4)],2,2,2,4,7,[(4,3)]⟩ .leaf .leaf) .leaf) (.node 1354 ⟨9,[(2,4)],2,2,2,4,6,[(4,4)]⟩ (.node 1057 ⟨7,[(2,7)],2,2,2,4,1,[(4,9)]⟩ .leaf .leaf) .leaf)))
private def tnaf2UpTop4 : TUpBst := (.node 456 ⟨3,[(2,6)],2,2,2,3,9,[(3,9)]⟩ (.node 7 ⟨7,[],0,1,2,2,1,[(2,9)]⟩ (.node 6 ⟨6,[],0,1,2,2,3,[(2,7)]⟩ .leaf .leaf) (.node 156 ⟨1,[(2,6)],2,2,2,4,4,[(4,6)]⟩ .leaf .leaf)) (.node 1057 ⟨7,[(2,7)],2,2,2,4,1,[(4,9)]⟩ (.node 906 ⟨6,[(2,6)],2,2,2,4,3,[(4,7)]⟩ .leaf .leaf) .leaf))
private def tnaf2UpReg5 : TUpBst := (.node 604 ⟨4,[(2,4)],2,2,2,4,9,[(4,1)]⟩ (.node 6 ⟨6,[],0,1,2,2,1,[(2,9)]⟩ (.node 4 ⟨4,[],0,1,2,2,9,[(2,1)]⟩ .leaf .leaf) (.node 156 ⟨1,[(2,6)],2,2,2,4,3,[(4,7)]⟩ .leaf .leaf)) (.node 1354 ⟨9,[(2,4)],2,2,2,4,7,[(4,3)]⟩ (.node 906 ⟨6,[(2,6)],2,2,2,4,1,[(4,9)]⟩ .leaf .leaf) .leaf))
private def tnaf2UpTop5 : TUpBst := (.node 156 ⟨1,[(2,6)],2,2,2,4,3,[(4,7)]⟩ (.node 6 ⟨6,[],0,1,2,2,1,[(2,9)]⟩ .leaf .leaf) (.node 906 ⟨6,[(2,6)],2,2,2,4,1,[(4,9)]⟩ .leaf .leaf))
private def tnaf2UpReg6 : TUpBst := (.node 1354 ⟨9,[(2,4)],2,2,2,4,9,[(4,1)]⟩ (.node 156 ⟨1,[(2,6)],2,2,2,4,1,[(4,9)]⟩ .leaf .leaf) .leaf)
private def tnaf2UpTop6 : TUpBst := (.node 156 ⟨1,[(2,6)],2,2,2,4,1,[(4,9)]⟩ .leaf .leaf)

-- tnaf3: w=3 C=18 W=2 Vmax=20 | nz=363 ed=451 max=18
private def tnaf3Tree : RankBst := (.node 6742 1 (.node 3432 1 (.node 2228 2 (.node 1919 2 (.node 1807 12 (.node 466 2 (.node 25 11 (.node 21 7 (.node 19 14 .leaf .leaf) .leaf) (.node 464 4 (.node 27 13 .leaf .leaf) .leaf)) (.node 1360 3 (.node 498 1 (.node 492 1 .leaf .leaf) .leaf) (.node 1388 1 (.node 1366 3 .leaf .leaf) .leaf))) (.node 1839 18 (.node 1817 4 (.node 1813 5 (.node 1811 4 .leaf .leaf) .leaf) (.node 1835 7 (.node 1819 3 .leaf .leaf) .leaf)) (.node 1891 2 (.node 1867 1 (.node 1863 15 .leaf .leaf) .leaf) (.node 1895 1 .leaf .leaf)))) (.node 2087 2 (.node 2003 2 (.node 1951 1 (.node 1947 2 (.node 1923 1 .leaf .leaf) .leaf) (.node 1979 1 (.node 1975 2 .leaf .leaf) .leaf)) (.node 2035 1 (.node 2031 2 (.node 2007 1 .leaf .leaf) .leaf) (.node 2063 1 (.node 2059 2 .leaf .leaf) .leaf))) (.node 2171 2 (.node 2119 1 (.node 2115 2 (.node 2091 1 .leaf .leaf) .leaf) (.node 2147 1 (.node 2143 2 .leaf .leaf) .leaf)) (.node 2203 1 (.node 2199 2 (.node 2175 1 .leaf .leaf) .leaf) (.node 2227 2 .leaf .leaf))))) (.node 3154 8 (.node 2899 1 (.node 2731 1 (.node 2703 9 (.node 2231 1 (.node 2230 1 .leaf .leaf) .leaf) (.node 2709 2 (.node 2707 2 .leaf .leaf) .leaf)) (.node 2815 1 (.node 2787 1 (.node 2759 1 .leaf .leaf) .leaf) (.node 2871 1 (.node 2843 1 .leaf .leaf) .leaf))) (.node 3067 1 (.node 2983 1 (.node 2955 1 (.node 2927 1 .leaf .leaf) .leaf) (.node 3039 1 (.node 3011 1 .leaf .leaf) .leaf)) (.node 3124 1 (.node 3123 1 (.node 3095 1 .leaf .leaf) .leaf) (.node 3152 6 .leaf .leaf)))) (.node 3266 1 (.node 3208 1 (.node 3180 14 (.node 3160 17 (.node 3158 3 .leaf .leaf) .leaf) (.node 3186 1 (.node 3182 3 .leaf .leaf) .leaf)) (.node 3238 1 (.node 3236 1 (.node 3210 1 .leaf .leaf) .leaf) (.node 3264 1 .leaf .leaf))) (.node 3350 1 (.node 3320 1 (.node 3294 1 (.node 3292 1 .leaf .leaf) .leaf) (.node 3348 1 (.node 3322 1 .leaf .leaf) .leaf)) (.node 3404 1 (.node 3378 1 (.node 3376 1 .leaf .leaf) .leaf) (.node 3406 1 .leaf .leaf)))))) (.node 4775 1 (.node 4216 1 (.node 3574 1 (.node 3516 1 (.node 3462 1 (.node 3460 1 (.node 3434 1 .leaf .leaf) .leaf) (.node 3490 1 (.node 3488 1 .leaf .leaf) .leaf)) (.node 3546 1 (.node 3544 1 (.node 3518 1 .leaf .leaf) .leaf) (.node 3572 1 (.node 3571 2 .leaf .leaf) .leaf))) (.node 4076 4 (.node 4050 13 (.node 4048 5 (.node 3575 1 .leaf .leaf) .leaf) (.node 4056 3 (.node 4054 2 .leaf .leaf) .leaf)) (.node 4160 1 (.node 4132 1 (.node 4104 2 .leaf .leaf) .leaf) (.node 4188 1 .leaf .leaf)))) (.node 4499 1 (.node 4384 1 (.node 4300 1 (.node 4272 1 (.node 4244 1 .leaf .leaf) .leaf) (.node 4356 1 (.node 4328 1 .leaf .leaf) .leaf)) (.node 4467 2 (.node 4440 1 (.node 4412 1 .leaf .leaf) .leaf) (.node 4495 4 (.node 4468 1 .leaf .leaf) .leaf))) (.node 4635 1 (.node 4551 1 (.node 4523 4 (.node 4501 1 .leaf .leaf) .leaf) (.node 4607 1 (.node 4579 1 .leaf .leaf) .leaf)) (.node 4719 1 (.node 4691 1 (.node 4663 1 .leaf .leaf) .leaf) (.node 4747 1 .leaf .leaf))))) (.node 6036 2 (.node 5870 5 (.node 5391 1 (.node 4859 1 (.node 4831 1 (.node 4803 1 .leaf .leaf) .leaf) (.node 4915 1 (.node 4887 1 .leaf .leaf) .leaf)) (.node 5846 4 (.node 5842 8 (.node 5840 6 .leaf .leaf) .leaf) (.node 5868 9 (.node 5848 6 .leaf .leaf) .leaf))) (.node 5954 1 (.node 5924 2 (.node 5898 1 (.node 5896 6 .leaf .leaf) .leaf) (.node 5952 2 (.node 5926 1 .leaf .leaf) .leaf)) (.node 6008 2 (.node 5982 1 (.node 5980 2 .leaf .leaf) .leaf) (.node 6010 1 .leaf .leaf)))) (.node 6178 1 (.node 6120 2 (.node 6066 1 (.node 6064 2 (.node 6038 1 .leaf .leaf) .leaf) (.node 6094 1 (.node 6092 2 .leaf .leaf) .leaf)) (.node 6150 1 (.node 6148 2 (.node 6122 1 .leaf .leaf) .leaf) (.node 6176 2 .leaf .leaf))) (.node 6260 2 (.node 6232 2 (.node 6206 1 (.node 6204 2 .leaf .leaf) .leaf) (.node 6259 3 (.node 6234 1 .leaf .leaf) .leaf)) (.node 6736 2 (.node 6263 1 (.node 6262 1 .leaf .leaf) .leaf) (.node 6738 3 .leaf .leaf))))))) (.node 9955 1 (.node 7523 1 (.node 7211 3 (.node 7044 1 (.node 6876 1 (.node 6792 1 (.node 6764 2 (.node 6744 4 .leaf .leaf) .leaf) (.node 6848 1 (.node 6820 1 .leaf .leaf) .leaf)) (.node 6960 1 (.node 6932 1 (.node 6904 1 .leaf .leaf) .leaf) (.node 7016 1 (.node 6988 1 .leaf .leaf) .leaf))) (.node 7183 10 (.node 7128 1 (.node 7100 1 (.node 7072 1 .leaf .leaf) .leaf) (.node 7156 1 (.node 7155 1 .leaf .leaf) .leaf)) (.node 7193 5 (.node 7189 3 (.node 7187 12 .leaf .leaf) .leaf) (.node 7195 2 .leaf .leaf)))) (.node 7379 2 (.node 7295 2 (.node 7243 1 (.node 7239 3 (.node 7215 5 .leaf .leaf) .leaf) (.node 7271 1 (.node 7267 2 .leaf .leaf) .leaf)) (.node 7327 1 (.node 7323 2 (.node 7299 1 .leaf .leaf) .leaf) (.node 7355 1 (.node 7351 2 .leaf .leaf) .leaf))) (.node 7463 2 (.node 7411 1 (.node 7407 2 (.node 7383 1 .leaf .leaf) .leaf) (.node 7439 1 (.node 7435 2 .leaf .leaf) .leaf)) (.node 7495 1 (.node 7491 2 (.node 7467 1 .leaf .leaf) .leaf) (.node 7519 2 .leaf .leaf))))) (.node 8359 1 (.node 8089 1 (.node 7604 1 (.node 7575 2 (.node 7551 1 (.node 7547 2 .leaf .leaf) .leaf) (.node 7603 2 (.node 7579 1 .leaf .leaf) .leaf)) (.node 8079 5 (.node 7607 1 (.node 7606 1 .leaf .leaf) .leaf) (.node 8085 1 (.node 8083 2 .leaf .leaf) .leaf))) (.node 8219 1 (.node 8135 1 (.node 8107 3 (.node 8091 1 .leaf .leaf) .leaf) (.node 8191 1 (.node 8163 1 .leaf .leaf) .leaf)) (.node 8303 1 (.node 8275 1 (.node 8247 1 .leaf .leaf) .leaf) (.node 8331 1 .leaf .leaf)))) (.node 9424 1 (.node 8500 1 (.node 8443 1 (.node 8415 1 (.node 8387 1 .leaf .leaf) .leaf) (.node 8499 1 (.node 8471 1 .leaf .leaf) .leaf)) (.node 8536 2 (.node 8530 2 (.node 8528 5 .leaf .leaf) .leaf) (.node 8947 1 .leaf .leaf))) (.node 9883 2 (.node 9875 3 (.node 9871 5 (.node 9452 1 .leaf .leaf) .leaf) (.node 9881 1 (.node 9877 2 .leaf .leaf) .leaf)) (.node 9927 1 (.node 9903 3 (.node 9899 6 .leaf .leaf) .leaf) (.node 9931 1 .leaf .leaf)))))) (.node 11159 1 (.node 10267 1 (.node 10123 1 (.node 10039 1 (.node 9987 1 (.node 9983 1 (.node 9959 1 .leaf .leaf) .leaf) (.node 10015 1 (.node 10011 1 .leaf .leaf) .leaf)) (.node 10071 1 (.node 10067 1 (.node 10043 1 .leaf .leaf) .leaf) (.node 10099 1 (.node 10095 1 .leaf .leaf) .leaf))) (.node 10207 1 (.node 10155 1 (.node 10151 1 (.node 10127 1 .leaf .leaf) .leaf) (.node 10183 1 (.node 10179 1 .leaf .leaf) .leaf)) (.node 10239 1 (.node 10235 1 (.node 10211 1 .leaf .leaf) .leaf) (.node 10263 1 .leaf .leaf)))) (.node 10851 1 (.node 10771 2 (.node 10294 1 (.node 10292 1 (.node 10291 1 .leaf .leaf) .leaf) (.node 10767 6 (.node 10295 1 .leaf .leaf) .leaf)) (.node 10779 3 (.node 10777 1 (.node 10773 4 .leaf .leaf) .leaf) (.node 10823 1 (.node 10795 11 .leaf .leaf) .leaf))) (.node 11019 1 (.node 10935 1 (.node 10907 1 (.node 10879 1 .leaf .leaf) .leaf) (.node 10991 1 (.node 10963 1 .leaf .leaf) .leaf)) (.node 11103 1 (.node 11075 1 (.node 11047 1 .leaf .leaf) .leaf) (.node 11131 1 .leaf .leaf))))) (.node 11442 1 (.node 11300 1 (.node 11224 1 (.node 11216 4 (.node 11188 1 (.node 11187 1 .leaf .leaf) .leaf) (.node 11222 2 (.node 11218 4 .leaf .leaf) .leaf)) (.node 11252 3 (.node 11246 1 (.node 11244 1 .leaf .leaf) .leaf) (.node 11274 1 (.node 11272 1 .leaf .leaf) .leaf))) (.node 11384 1 (.node 11330 1 (.node 11328 1 (.node 11302 1 .leaf .leaf) .leaf) (.node 11358 1 (.node 11356 1 .leaf .leaf) .leaf)) (.node 11414 1 (.node 11412 1 (.node 11386 1 .leaf .leaf) .leaf) (.node 11440 1 .leaf .leaf)))) (.node 11608 1 (.node 11526 1 (.node 11496 1 (.node 11470 1 (.node 11468 1 .leaf .leaf) .leaf) (.node 11524 1 (.node 11498 1 .leaf .leaf) .leaf)) (.node 11580 1 (.node 11554 1 (.node 11552 1 .leaf .leaf) .leaf) (.node 11582 1 .leaf .leaf))) (.node 12112 7 (.node 11636 1 (.node 11635 1 (.node 11610 1 .leaf .leaf) .leaf) (.node 11639 1 (.node 11638 1 .leaf .leaf) .leaf)) (.node 12140 16 (.node 12118 2 (.node 12114 10 .leaf .leaf) .leaf) (.node 12146 1 .leaf .leaf))))))))

-- tnaf4: w=4 C=20 W=2 Vmax=20 | nz=3787 ed=4628 max=59
private def tnaf4Tree_L_L_L : RankBst := (.node 10220 1 (.node 6451 1 (.node 5785 5 (.node 4234 1 (.node 1442 3 (.node 66 11 (.node 54 30 (.node 48 27 (.node 46 59 .leaf .leaf) (.node 52 28 .leaf .leaf)) (.node 60 22 (.node 58 29 .leaf .leaf) (.node 64 56 .leaf .leaf))) (.node 78 26 (.node 72 18 (.node 70 23 .leaf .leaf) (.node 76 57 .leaf .leaf)) (.node 1440 9 (.node 1436 13 .leaf .leaf) .leaf))) (.node 1528 1 (.node 1460 1 (.node 1448 1 (.node 1446 2 .leaf .leaf) (.node 1458 1 .leaf .leaf)) (.node 1518 6 (.node 1466 2 .leaf .leaf) (.node 1522 1 .leaf .leaf))) (.node 4224 23 (.node 1552 1 (.node 1534 2 .leaf .leaf) (.node 1600 3 .leaf .leaf)) (.node 4230 1 (.node 4228 10 .leaf .leaf) .leaf)))) (.node 5643 16 (.node 5621 9 (.node 4388 1 (.node 4246 1 (.node 4242 1 .leaf .leaf) (.node 4306 15 .leaf .leaf)) (.node 4400 1 (.node 4394 1 .leaf .leaf) (.node 5619 21 .leaf .leaf))) (.node 5633 4 (.node 5627 6 (.node 5625 21 .leaf .leaf) (.node 5631 8 .leaf .leaf)) (.node 5639 7 (.node 5637 4 .leaf .leaf) .leaf))) (.node 5707 6 (.node 5655 4 (.node 5649 5 (.node 5645 4 .leaf .leaf) (.node 5651 3 .leaf .leaf)) (.node 5701 9 (.node 5657 3 .leaf .leaf) (.node 5703 14 .leaf .leaf))) (.node 5719 3 (.node 5713 6 (.node 5709 9 .leaf .leaf) (.node 5715 8 .leaf .leaf)) (.node 5783 9 (.node 5727 1 .leaf .leaf) .leaf))))) (.node 6119 2 (.node 5953 2 (.node 5871 2 (.node 5797 1 (.node 5791 2 (.node 5789 4 .leaf .leaf) (.node 5795 1 .leaf .leaf)) (.node 5865 4 (.node 5801 1 .leaf .leaf) (.node 5867 2 .leaf .leaf))) (.node 5883 1 (.node 5877 1 (.node 5873 2 .leaf .leaf) (.node 5879 1 .leaf .leaf)) (.node 5949 2 (.node 5947 3 .leaf .leaf) .leaf))) (.node 6037 2 (.node 5965 1 (.node 5959 1 (.node 5955 2 .leaf .leaf) (.node 5961 1 .leaf .leaf)) (.node 6031 2 (.node 6029 3 .leaf .leaf) (.node 6035 2 .leaf .leaf))) (.node 6111 3 (.node 6043 1 (.node 6041 1 .leaf .leaf) (.node 6047 1 .leaf .leaf)) (.node 6117 2 (.node 6113 2 .leaf .leaf) .leaf)))) (.node 6287 1 (.node 6205 1 (.node 6193 3 (.node 6125 1 (.node 6123 1 .leaf .leaf) (.node 6129 1 .leaf .leaf)) (.node 6199 2 (.node 6195 2 .leaf .leaf) (.node 6201 2 .leaf .leaf))) (.node 6277 2 (.node 6211 1 (.node 6207 1 .leaf .leaf) (.node 6275 3 .leaf .leaf)) (.node 6283 2 (.node 6281 2 .leaf .leaf) .leaf))) (.node 6369 1 (.node 6359 2 (.node 6293 1 (.node 6289 1 .leaf .leaf) (.node 6357 3 .leaf .leaf)) (.node 6365 2 (.node 6363 2 .leaf .leaf) .leaf)) (.node 6441 2 (.node 6375 1 (.node 6371 1 .leaf .leaf) (.node 6439 3 .leaf .leaf)) (.node 6447 2 (.node 6445 2 .leaf .leaf) .leaf)))))) (.node 8427 2 (.node 6785 1 (.node 6617 1 (.node 6535 1 (.node 6523 2 (.node 6457 1 (.node 6453 1 .leaf .leaf) (.node 6521 3 .leaf .leaf)) (.node 6529 2 (.node 6527 2 .leaf .leaf) (.node 6533 1 .leaf .leaf))) (.node 6609 2 (.node 6603 3 (.node 6539 1 .leaf .leaf) (.node 6605 2 .leaf .leaf)) (.node 6615 1 (.node 6611 2 .leaf .leaf) .leaf))) (.node 6703 1 (.node 6691 2 (.node 6685 3 (.node 6621 1 .leaf .leaf) (.node 6687 2 .leaf .leaf)) (.node 6697 1 (.node 6693 2 .leaf .leaf) (.node 6699 1 .leaf .leaf))) (.node 6775 2 (.node 6769 2 (.node 6767 3 .leaf .leaf) (.node 6773 2 .leaf .leaf)) (.node 6781 1 (.node 6779 1 .leaf .leaf) .leaf)))) (.node 6940 1 (.node 6930 3 (.node 6857 2 (.node 6851 2 (.node 6849 3 .leaf .leaf) (.node 6855 2 .leaf .leaf)) (.node 6863 1 (.node 6861 1 .leaf .leaf) (.node 6867 1 .leaf .leaf))) (.node 6936 2 (.node 6933 2 (.node 6931 3 .leaf .leaf) (.node 6934 2 .leaf .leaf)) (.node 6939 2 (.node 6937 2 .leaf .leaf) .leaf))) (.node 8407 7 (.node 6946 1 (.node 6943 1 (.node 6942 1 .leaf .leaf) (.node 6945 1 .leaf .leaf)) (.node 6949 1 (.node 6948 1 .leaf .leaf) .leaf)) (.node 8419 2 (.node 8413 4 (.node 8409 5 .leaf .leaf) (.node 8415 5 .leaf .leaf)) (.node 8425 1 (.node 8421 2 .leaf .leaf) .leaf))))) (.node 9892 2 (.node 9804 12 (.node 8497 1 (.node 8439 1 (.node 8433 1 (.node 8431 1 .leaf .leaf) (.node 8437 1 .leaf .leaf)) (.node 8491 1 (.node 8489 4 .leaf .leaf) (.node 8495 2 .leaf .leaf))) (.node 8521 1 (.node 8509 1 (.node 8503 1 .leaf .leaf) (.node 8515 2 .leaf .leaf)) (.node 9800 22 (.node 8571 1 .leaf .leaf) .leaf))) (.node 9828 2 (.node 9816 3 (.node 9810 4 (.node 9806 10 .leaf .leaf) (.node 9812 4 .leaf .leaf)) (.node 9822 3 (.node 9818 2 .leaf .leaf) (.node 9824 2 .leaf .leaf))) (.node 9882 14 (.node 9834 2 (.node 9830 3 .leaf .leaf) (.node 9836 3 .leaf .leaf)) (.node 9888 2 (.node 9886 10 .leaf .leaf) .leaf)))) (.node 10056 1 (.node 9974 1 (.node 9916 1 (.node 9898 3 (.node 9894 2 .leaf .leaf) (.node 9900 1 .leaf .leaf)) (.node 9968 2 (.node 9964 12 .leaf .leaf) (.node 9970 1 .leaf .leaf))) (.node 10046 3 (.node 9980 1 (.node 9976 1 .leaf .leaf) (.node 9982 1 .leaf .leaf)) (.node 10052 1 (.node 10050 2 .leaf .leaf) .leaf))) (.node 10138 1 (.node 10128 2 (.node 10062 1 (.node 10058 1 .leaf .leaf) (.node 10064 3 .leaf .leaf)) (.node 10134 1 (.node 10132 2 .leaf .leaf) .leaf)) (.node 10210 2 (.node 10144 1 (.node 10140 1 .leaf .leaf) (.node 10146 1 .leaf .leaf)) (.node 10216 1 (.node 10214 2 .leaf .leaf) .leaf))))))) (.node 14089 1 (.node 10948 2 (.node 10554 1 (.node 10386 1 (.node 10304 1 (.node 10292 2 (.node 10226 1 (.node 10222 1 .leaf .leaf) (.node 10228 1 .leaf .leaf)) (.node 10298 1 (.node 10296 2 .leaf .leaf) (.node 10302 1 .leaf .leaf))) (.node 10378 2 (.node 10310 1 (.node 10308 1 .leaf .leaf) (.node 10374 2 .leaf .leaf)) (.node 10384 1 (.node 10380 1 .leaf .leaf) .leaf))) (.node 10472 1 (.node 10460 2 (.node 10392 1 (.node 10390 1 .leaf .leaf) (.node 10456 2 .leaf .leaf)) (.node 10466 1 (.node 10462 1 .leaf .leaf) (.node 10468 1 .leaf .leaf))) (.node 10544 1 (.node 10538 2 (.node 10474 1 .leaf .leaf) (.node 10542 2 .leaf .leaf)) (.node 10550 1 (.node 10548 1 .leaf .leaf) .leaf)))) (.node 10720 1 (.node 10638 1 (.node 10626 1 (.node 10620 2 (.node 10556 1 .leaf .leaf) (.node 10624 2 .leaf .leaf)) (.node 10632 1 (.node 10630 1 .leaf .leaf) (.node 10636 1 .leaf .leaf))) (.node 10712 1 (.node 10706 2 (.node 10702 2 .leaf .leaf) (.node 10708 1 .leaf .leaf)) (.node 10718 1 (.node 10714 1 .leaf .leaf) .leaf))) (.node 10866 2 (.node 10794 1 (.node 10788 2 (.node 10784 2 .leaf .leaf) (.node 10790 1 .leaf .leaf)) (.node 10800 1 (.node 10796 1 .leaf .leaf) (.node 10802 1 .leaf .leaf))) (.node 10878 1 (.node 10872 1 (.node 10870 2 .leaf .leaf) (.node 10876 1 .leaf .leaf)) (.node 10884 1 (.node 10882 1 .leaf .leaf) .leaf))))) (.node 12594 6 (.node 11113 2 (.node 11034 2 (.node 10960 1 (.node 10954 1 (.node 10952 2 .leaf .leaf) (.node 10958 1 .leaf .leaf)) (.node 10966 1 (.node 10964 1 .leaf .leaf) (.node 11030 2 .leaf .leaf))) (.node 11046 1 (.node 11040 1 (.node 11036 1 .leaf .leaf) (.node 11042 1 .leaf .leaf)) (.node 11112 2 (.node 11048 1 .leaf .leaf) .leaf))) (.node 11125 1 (.node 11119 1 (.node 11116 2 (.node 11115 2 .leaf .leaf) (.node 11118 1 .leaf .leaf)) (.node 11122 1 (.node 11121 1 .leaf .leaf) (.node 11124 1 .leaf .leaf))) (.node 11131 1 (.node 11128 1 (.node 11127 1 .leaf .leaf) (.node 11130 1 .leaf .leaf)) (.node 12592 5 (.node 12588 25 .leaf .leaf) .leaf)))) (.node 12752 5 (.node 12670 16 (.node 12606 2 (.node 12600 3 (.node 12598 7 .leaf .leaf) (.node 12604 3 .leaf .leaf)) (.node 12612 3 (.node 12610 2 .leaf .leaf) (.node 12616 2 .leaf .leaf))) (.node 12686 1 (.node 12676 2 (.node 12674 3 .leaf .leaf) (.node 12682 2 .leaf .leaf)) (.node 12694 2 (.node 12688 1 .leaf .leaf) .leaf))) (.node 13997 1 (.node 13989 6 (.node 13983 16 (.node 12834 3 .leaf .leaf) (.node 13985 3 .leaf .leaf)) (.node 13995 2 (.node 13991 1 .leaf .leaf) .leaf)) (.node 14067 1 (.node 14015 1 (.node 14013 1 .leaf .leaf) (.node 14065 2 .leaf .leaf)) (.node 14077 1 (.node 14071 1 .leaf .leaf) .leaf)))))) (.node 18666 1 (.node 18334 3 (.node 18186 5 (.node 18164 58 (.node 16789 1 (.node 16773 2 (.node 16771 3 .leaf .leaf) (.node 16779 1 .leaf .leaf)) (.node 16853 1 (.node 16801 1 .leaf .leaf) (.node 16859 1 .leaf .leaf))) (.node 18176 4 (.node 18170 4 (.node 18168 39 .leaf .leaf) (.node 18174 6 .leaf .leaf)) (.node 18182 3 (.node 18180 4 .leaf .leaf) .leaf))) (.node 18252 4 (.node 18198 2 (.node 18192 8 (.node 18188 4 .leaf .leaf) (.node 18194 4 .leaf .leaf)) (.node 18246 14 (.node 18200 2 .leaf .leaf) (.node 18250 5 .leaf .leaf))) (.node 18264 2 (.node 18258 2 (.node 18256 3 .leaf .leaf) (.node 18262 3 .leaf .leaf)) (.node 18332 2 (.node 18328 4 .leaf .leaf) .leaf)))) (.node 18502 1 (.node 18420 1 (.node 18346 1 (.node 18340 1 (.node 18338 1 .leaf .leaf) (.node 18344 1 .leaf .leaf)) (.node 18414 2 (.node 18410 4 .leaf .leaf) (.node 18416 2 .leaf .leaf))) (.node 18492 3 (.node 18426 1 (.node 18422 1 .leaf .leaf) (.node 18428 2 .leaf .leaf)) (.node 18498 2 (.node 18496 2 .leaf .leaf) .leaf))) (.node 18584 1 (.node 18574 3 (.node 18508 1 (.node 18504 1 .leaf .leaf) (.node 18510 1 .leaf .leaf)) (.node 18580 2 (.node 18578 2 .leaf .leaf) .leaf)) (.node 18656 3 (.node 18590 1 (.node 18586 1 .leaf .leaf) (.node 18592 1 .leaf .leaf)) (.node 18662 2 (.node 18660 2 .leaf .leaf) .leaf))))) (.node 19000 1 (.node 18832 1 (.node 18750 1 (.node 18738 3 (.node 18672 1 (.node 18668 1 .leaf .leaf) (.node 18674 1 .leaf .leaf)) (.node 18744 2 (.node 18742 2 .leaf .leaf) (.node 18748 1 .leaf .leaf))) (.node 18824 2 (.node 18756 1 (.node 18754 1 .leaf .leaf) (.node 18820 3 .leaf .leaf)) (.node 18830 1 (.node 18826 2 .leaf .leaf) .leaf))) (.node 18918 1 (.node 18906 2 (.node 18838 1 (.node 18836 1 .leaf .leaf) (.node 18902 3 .leaf .leaf)) (.node 18912 1 (.node 18908 2 .leaf .leaf) (.node 18914 1 .leaf .leaf))) (.node 18990 2 (.node 18984 3 (.node 18920 1 .leaf .leaf) (.node 18988 2 .leaf .leaf)) (.node 18996 1 (.node 18994 1 .leaf .leaf) .leaf)))) (.node 19166 1 (.node 19084 1 (.node 19072 2 (.node 19066 3 (.node 19002 1 .leaf .leaf) (.node 19070 2 .leaf .leaf)) (.node 19078 1 (.node 19076 1 .leaf .leaf) (.node 19082 1 .leaf .leaf))) (.node 19158 1 (.node 19152 2 (.node 19148 3 .leaf .leaf) (.node 19154 2 .leaf .leaf)) (.node 19164 1 (.node 19160 1 .leaf .leaf) .leaf))) (.node 19248 1 (.node 19240 1 (.node 19234 2 (.node 19230 3 .leaf .leaf) (.node 19236 2 .leaf .leaf)) (.node 19246 1 (.node 19242 1 .leaf .leaf) .leaf)) (.node 19322 1 (.node 19316 2 (.node 19312 3 .leaf .leaf) (.node 19318 2 .leaf .leaf)) (.node 19328 1 (.node 19324 1 .leaf .leaf) .leaf))))))))
private def tnaf4Tree_L_L_R : RankBst := (.node 25305 1 (.node 22607 1 (.node 21772 1 (.node 20976 1 (.node 19486 1 (.node 19476 3 (.node 19404 1 (.node 19398 2 (.node 19394 3 .leaf .leaf) (.node 19400 2 .leaf .leaf)) (.node 19410 1 (.node 19406 1 .leaf .leaf) (.node 19412 1 .leaf .leaf))) (.node 19482 2 (.node 19479 2 (.node 19477 2 .leaf .leaf) (.node 19480 2 .leaf .leaf)) (.node 19485 2 (.node 19483 2 .leaf .leaf) .leaf))) (.node 20956 13 (.node 19492 1 (.node 19489 1 (.node 19488 1 .leaf .leaf) (.node 19491 1 .leaf .leaf)) (.node 19495 1 (.node 19494 1 .leaf .leaf) (.node 20952 19 .leaf .leaf))) (.node 20968 2 (.node 20962 4 (.node 20958 5 .leaf .leaf) (.node 20964 3 .leaf .leaf)) (.node 20974 2 (.node 20970 2 .leaf .leaf) .leaf)))) (.node 21362 1 (.node 21122 3 (.node 21040 2 (.node 21034 6 (.node 20980 2 .leaf .leaf) (.node 21038 2 .leaf .leaf)) (.node 21116 2 (.node 21050 1 .leaf .leaf) (.node 21120 1 .leaf .leaf))) (.node 21280 1 (.node 21202 1 (.node 21198 1 .leaf .leaf) (.node 21204 1 .leaf .leaf)) (.node 21286 1 (.node 21284 1 .leaf .leaf) .leaf))) (.node 21532 1 (.node 21448 1 (.node 21368 1 (.node 21366 1 .leaf .leaf) (.node 21444 1 .leaf .leaf)) (.node 21526 1 (.node 21450 1 .leaf .leaf) (.node 21530 1 .leaf .leaf))) (.node 21690 1 (.node 21612 1 (.node 21608 1 .leaf .leaf) (.node 21614 1 .leaf .leaf)) (.node 21696 1 (.node 21694 1 .leaf .leaf) .leaf))))) (.node 22361 5 (.node 22182 1 (.node 21942 1 (.node 21858 1 (.node 21778 1 (.node 21776 1 .leaf .leaf) (.node 21854 1 .leaf .leaf)) (.node 21936 1 (.node 21860 1 .leaf .leaf) (.node 21940 1 .leaf .leaf))) (.node 22100 1 (.node 22022 1 (.node 22018 1 .leaf .leaf) (.node 22024 1 .leaf .leaf)) (.node 22106 1 (.node 22104 1 .leaf .leaf) .leaf))) (.node 22271 1 (.node 22265 1 (.node 22188 1 (.node 22186 1 .leaf .leaf) (.node 22264 1 .leaf .leaf)) (.node 22268 1 (.node 22267 1 .leaf .leaf) (.node 22270 1 .leaf .leaf))) (.node 22353 13 (.node 22347 28 (.node 22273 1 .leaf .leaf) (.node 22349 8 .leaf .leaf)) (.node 22359 7 (.node 22355 7 .leaf .leaf) .leaf)))) (.node 22447 1 (.node 22385 2 (.node 22373 5 (.node 22367 9 (.node 22365 8 .leaf .leaf) (.node 22371 6 .leaf .leaf)) (.node 22379 7 (.node 22377 7 .leaf .leaf) (.node 22383 5 .leaf .leaf))) (.node 22437 3 (.node 22431 8 (.node 22429 14 .leaf .leaf) (.node 22435 4 .leaf .leaf)) (.node 22443 3 (.node 22441 2 .leaf .leaf) .leaf))) (.node 22525 1 (.node 22517 1 (.node 22511 8 (.node 22453 1 .leaf .leaf) (.node 22513 3 .leaf .leaf)) (.node 22523 1 (.node 22519 1 .leaf .leaf) .leaf)) (.node 22599 1 (.node 22593 2 (.node 22529 1 .leaf .leaf) (.node 22595 2 .leaf .leaf)) (.node 22605 1 (.node 22601 1 .leaf .leaf) .leaf)))))) (.node 23333 2 (.node 23003 2 (.node 22775 1 (.node 22693 1 (.node 22681 1 (.node 22675 2 (.node 22611 1 .leaf .leaf) (.node 22677 2 .leaf .leaf)) (.node 22687 1 (.node 22683 1 .leaf .leaf) (.node 22689 1 .leaf .leaf))) (.node 22765 1 (.node 22759 2 (.node 22757 2 .leaf .leaf) (.node 22763 1 .leaf .leaf)) (.node 22771 1 (.node 22769 1 .leaf .leaf) .leaf))) (.node 22921 2 (.node 22847 1 (.node 22841 2 (.node 22839 2 .leaf .leaf) (.node 22845 1 .leaf .leaf)) (.node 22853 1 (.node 22851 1 .leaf .leaf) (.node 22857 1 .leaf .leaf))) (.node 22933 1 (.node 22927 1 (.node 22923 2 .leaf .leaf) (.node 22929 1 .leaf .leaf)) (.node 22939 1 (.node 22935 1 .leaf .leaf) .leaf)))) (.node 23169 2 (.node 23087 2 (.node 23015 1 (.node 23009 1 (.node 23005 2 .leaf .leaf) (.node 23011 1 .leaf .leaf)) (.node 23021 1 (.node 23017 1 .leaf .leaf) (.node 23085 2 .leaf .leaf))) (.node 23099 1 (.node 23093 1 (.node 23091 1 .leaf .leaf) (.node 23097 1 .leaf .leaf)) (.node 23167 2 (.node 23103 1 .leaf .leaf) .leaf))) (.node 23251 2 (.node 23181 1 (.node 23175 1 (.node 23173 1 .leaf .leaf) (.node 23179 1 .leaf .leaf)) (.node 23249 2 (.node 23185 1 .leaf .leaf) .leaf)) (.node 23263 1 (.node 23257 1 (.node 23255 1 .leaf .leaf) (.node 23261 1 .leaf .leaf)) (.node 23331 2 (.node 23267 1 .leaf .leaf) .leaf))))) (.node 23662 2 (.node 23501 1 (.node 23419 1 (.node 23345 1 (.node 23339 1 (.node 23337 1 .leaf .leaf) (.node 23343 1 .leaf .leaf)) (.node 23413 2 (.node 23349 1 .leaf .leaf) (.node 23415 2 .leaf .leaf))) (.node 23431 1 (.node 23425 1 (.node 23421 1 .leaf .leaf) (.node 23427 1 .leaf .leaf)) (.node 23497 2 (.node 23495 2 .leaf .leaf) .leaf))) (.node 23585 1 (.node 23513 1 (.node 23507 1 (.node 23503 1 .leaf .leaf) (.node 23509 1 .leaf .leaf)) (.node 23579 2 (.node 23577 2 .leaf .leaf) (.node 23583 1 .leaf .leaf))) (.node 23658 3 (.node 23591 1 (.node 23589 1 .leaf .leaf) (.node 23595 1 .leaf .leaf)) (.node 23661 2 (.node 23659 2 .leaf .leaf) .leaf)))) (.node 25147 1 (.node 23674 1 (.node 23668 1 (.node 23665 1 (.node 23664 1 .leaf .leaf) (.node 23667 1 .leaf .leaf)) (.node 23671 1 (.node 23670 1 .leaf .leaf) (.node 23673 1 .leaf .leaf))) (.node 25137 2 (.node 23677 1 (.node 23676 1 .leaf .leaf) (.node 25135 4 .leaf .leaf)) (.node 25143 2 (.node 25141 2 .leaf .leaf) .leaf))) (.node 25167 2 (.node 25159 1 (.node 25153 1 (.node 25149 1 .leaf .leaf) (.node 25155 1 .leaf .leaf)) (.node 25165 1 (.node 25161 2 .leaf .leaf) .leaf)) (.node 25225 1 (.node 25219 2 (.node 25217 7 .leaf .leaf) (.node 25223 2 .leaf .leaf)) (.node 25301 1 (.node 25299 2 .leaf .leaf) .leaf))))))) (.node 30963 1 (.node 26452 1 (.node 25881 1 (.node 25627 1 (.node 25465 1 (.node 25383 1 (.node 25335 2 (.node 25307 1 .leaf .leaf) (.node 25381 1 .leaf .leaf)) (.node 25389 1 (.node 25387 1 .leaf .leaf) (.node 25463 1 .leaf .leaf))) (.node 25547 1 (.node 25471 1 (.node 25469 1 .leaf .leaf) (.node 25545 1 .leaf .leaf)) (.node 25553 1 (.node 25551 1 .leaf .leaf) .leaf))) (.node 25791 1 (.node 25709 1 (.node 25633 1 (.node 25629 1 .leaf .leaf) (.node 25635 1 .leaf .leaf)) (.node 25715 1 (.node 25711 1 .leaf .leaf) (.node 25717 1 .leaf .leaf))) (.node 25873 1 (.node 25797 1 (.node 25793 1 .leaf .leaf) (.node 25799 1 .leaf .leaf)) (.node 25879 1 (.node 25875 1 .leaf .leaf) .leaf)))) (.node 26207 1 (.node 26045 1 (.node 25963 1 (.node 25957 1 (.node 25955 1 .leaf .leaf) (.node 25961 1 .leaf .leaf)) (.node 26039 1 (.node 26037 1 .leaf .leaf) (.node 26043 1 .leaf .leaf))) (.node 26127 1 (.node 26121 1 (.node 26119 1 .leaf .leaf) (.node 26125 1 .leaf .leaf)) (.node 26203 1 (.node 26201 1 .leaf .leaf) .leaf))) (.node 26367 1 (.node 26289 1 (.node 26283 1 (.node 26209 1 .leaf .leaf) (.node 26285 1 .leaf .leaf)) (.node 26365 1 (.node 26291 1 .leaf .leaf) .leaf)) (.node 26447 1 (.node 26373 1 (.node 26371 1 .leaf .leaf) (.node 26446 1 .leaf .leaf)) (.node 26450 1 (.node 26449 1 .leaf .leaf) .leaf))))) (.node 30717 5 (.node 26626 3 (.node 26544 1 (.node 26532 4 (.node 26455 1 (.node 26453 1 .leaf .leaf) (.node 26528 16 .leaf .leaf)) (.node 26538 3 (.node 26534 11 .leaf .leaf) (.node 26540 6 .leaf .leaf))) (.node 26610 9 (.node 26556 1 (.node 26552 1 .leaf .leaf) (.node 26562 1 .leaf .leaf)) (.node 26620 1 (.node 26614 1 .leaf .leaf) .leaf))) (.node 29344 1 (.node 29316 55 (.node 26692 5 (.node 26644 1 .leaf .leaf) (.node 26702 2 .leaf .leaf)) (.node 29322 2 (.node 29320 4 .leaf .leaf) (.node 29326 2 .leaf .leaf))) (.node 29410 1 (.node 29402 1 (.node 29398 3 .leaf .leaf) (.node 29404 1 .leaf .leaf)) (.node 30713 7 (.node 30711 13 .leaf .leaf) .leaf)))) (.node 30801 1 (.node 30741 1 (.node 30729 3 (.node 30723 3 (.node 30719 4 .leaf .leaf) (.node 30725 3 .leaf .leaf)) (.node 30735 1 (.node 30731 2 .leaf .leaf) (.node 30737 1 .leaf .leaf))) (.node 30793 3 (.node 30747 1 (.node 30743 2 .leaf .leaf) (.node 30749 1 .leaf .leaf)) (.node 30799 3 (.node 30795 5 .leaf .leaf) .leaf))) (.node 30883 1 (.node 30875 3 (.node 30807 1 (.node 30805 2 .leaf .leaf) (.node 30811 1 .leaf .leaf)) (.node 30881 1 (.node 30877 1 .leaf .leaf) .leaf)) (.node 30911 1 (.node 30889 1 (.node 30887 1 .leaf .leaf) (.node 30893 1 .leaf .leaf)) (.node 30959 1 (.node 30957 2 .leaf .leaf) .leaf)))))) (.node 31627 1 (.node 31297 1 (.node 31129 1 (.node 31047 1 (.node 30975 1 (.node 30969 1 (.node 30965 1 .leaf .leaf) (.node 30971 1 .leaf .leaf)) (.node 31041 1 (.node 31039 2 .leaf .leaf) (.node 31045 1 .leaf .leaf))) (.node 31121 2 (.node 31053 1 (.node 31051 1 .leaf .leaf) (.node 31057 1 .leaf .leaf)) (.node 31127 1 (.node 31123 1 .leaf .leaf) .leaf))) (.node 31215 1 (.node 31203 2 (.node 31135 1 (.node 31133 1 .leaf .leaf) (.node 31139 1 .leaf .leaf)) (.node 31209 1 (.node 31205 1 .leaf .leaf) (.node 31211 1 .leaf .leaf))) (.node 31287 1 (.node 31221 1 (.node 31217 1 .leaf .leaf) (.node 31285 2 .leaf .leaf)) (.node 31293 1 (.node 31291 1 .leaf .leaf) .leaf)))) (.node 31463 1 (.node 31381 1 (.node 31369 1 (.node 31303 1 (.node 31299 1 .leaf .leaf) (.node 31367 2 .leaf .leaf)) (.node 31375 1 (.node 31373 1 .leaf .leaf) (.node 31379 1 .leaf .leaf))) (.node 31455 1 (.node 31449 2 (.node 31385 1 .leaf .leaf) (.node 31451 1 .leaf .leaf)) (.node 31461 1 (.node 31457 1 .leaf .leaf) .leaf))) (.node 31545 1 (.node 31537 1 (.node 31531 2 (.node 31467 1 .leaf .leaf) (.node 31533 1 .leaf .leaf)) (.node 31543 1 (.node 31539 1 .leaf .leaf) .leaf)) (.node 31619 1 (.node 31613 2 (.node 31549 1 .leaf .leaf) (.node 31615 1 .leaf .leaf)) (.node 31625 1 (.node 31621 1 .leaf .leaf) .leaf))))) (.node 32022 2 (.node 31795 1 (.node 31713 1 (.node 31701 1 (.node 31695 2 (.node 31631 1 .leaf .leaf) (.node 31697 1 .leaf .leaf)) (.node 31707 1 (.node 31703 1 .leaf .leaf) (.node 31709 1 .leaf .leaf))) (.node 31785 1 (.node 31779 1 (.node 31777 2 .leaf .leaf) (.node 31783 1 .leaf .leaf)) (.node 31791 1 (.node 31789 1 .leaf .leaf) .leaf))) (.node 31941 2 (.node 31867 1 (.node 31861 1 (.node 31859 2 .leaf .leaf) (.node 31865 1 .leaf .leaf)) (.node 31873 1 (.node 31871 1 .leaf .leaf) (.node 31877 1 .leaf .leaf))) (.node 31953 1 (.node 31947 1 (.node 31943 1 .leaf .leaf) (.node 31949 1 .leaf .leaf)) (.node 31959 1 (.node 31955 1 .leaf .leaf) .leaf)))) (.node 33501 13 (.node 32034 1 (.node 32028 1 (.node 32025 1 (.node 32023 2 .leaf .leaf) (.node 32026 1 .leaf .leaf)) (.node 32031 1 (.node 32029 1 .leaf .leaf) (.node 32032 1 .leaf .leaf))) (.node 32040 1 (.node 32037 1 (.node 32035 1 .leaf .leaf) (.node 32038 1 .leaf .leaf)) (.node 33499 11 (.node 32041 1 .leaf .leaf) .leaf))) (.node 33523 1 (.node 33513 3 (.node 33507 2 (.node 33505 7 .leaf .leaf) (.node 33511 3 .leaf .leaf)) (.node 33519 2 (.node 33517 2 .leaf .leaf) .leaf)) (.node 33581 4 (.node 33529 2 (.node 33525 1 .leaf .leaf) (.node 33531 2 .leaf .leaf)) (.node 33587 2 (.node 33583 7 .leaf .leaf) .leaf))))))))
private def tnaf4Tree_L_R_L : RankBst := (.node 38506 1 (.node 35400 1 (.node 34813 1 (.node 34237 2 (.node 33911 1 (.node 33751 1 (.node 33669 1 (.node 33663 3 (.node 33601 2 .leaf .leaf) (.node 33665 1 .leaf .leaf)) (.node 33745 2 (.node 33671 1 .leaf .leaf) (.node 33747 1 .leaf .leaf))) (.node 33833 1 (.node 33827 2 (.node 33753 1 .leaf .leaf) (.node 33829 1 .leaf .leaf)) (.node 33909 2 (.node 33835 1 .leaf .leaf) .leaf))) (.node 34075 1 (.node 33993 1 (.node 33917 1 (.node 33915 1 .leaf .leaf) (.node 33991 2 .leaf .leaf)) (.node 33999 1 (.node 33997 1 .leaf .leaf) (.node 34073 2 .leaf .leaf))) (.node 34157 1 (.node 34081 1 (.node 34079 1 .leaf .leaf) (.node 34155 2 .leaf .leaf)) (.node 34163 1 (.node 34161 1 .leaf .leaf) .leaf)))) (.node 34491 1 (.node 34401 2 (.node 34319 2 (.node 34243 1 (.node 34239 1 .leaf .leaf) (.node 34245 1 .leaf .leaf)) (.node 34325 1 (.node 34321 1 .leaf .leaf) (.node 34327 1 .leaf .leaf))) (.node 34483 2 (.node 34407 1 (.node 34403 1 .leaf .leaf) (.node 34409 1 .leaf .leaf)) (.node 34489 1 (.node 34485 1 .leaf .leaf) .leaf))) (.node 34655 1 (.node 34573 1 (.node 34567 1 (.node 34565 2 .leaf .leaf) (.node 34571 1 .leaf .leaf)) (.node 34649 1 (.node 34647 2 .leaf .leaf) (.node 34653 1 .leaf .leaf))) (.node 34737 1 (.node 34731 1 (.node 34729 2 .leaf .leaf) (.node 34735 1 .leaf .leaf)) (.node 34811 2 (.node 34810 2 .leaf .leaf) .leaf))))) (.node 35068 1 (.node 34922 1 (.node 34902 3 (.node 34819 1 (.node 34816 1 (.node 34814 1 .leaf .leaf) (.node 34817 1 .leaf .leaf)) (.node 34896 3 (.node 34892 24 .leaf .leaf) (.node 34898 11 .leaf .leaf))) (.node 34914 4 (.node 34908 2 (.node 34904 2 .leaf .leaf) (.node 34910 1 .leaf .leaf)) (.node 34920 2 (.node 34916 1 .leaf .leaf) .leaf))) (.node 34990 2 (.node 34978 2 (.node 34928 1 (.node 34926 1 .leaf .leaf) (.node 34974 12 .leaf .leaf)) (.node 34984 2 (.node 34980 1 .leaf .leaf) (.node 34986 1 .leaf .leaf))) (.node 35060 1 (.node 35008 1 (.node 34992 1 .leaf .leaf) (.node 35056 5 .leaf .leaf)) (.node 35066 2 (.node 35062 1 .leaf .leaf) .leaf)))) (.node 35236 1 (.node 35154 1 (.node 35142 1 (.node 35074 1 (.node 35072 1 .leaf .leaf) (.node 35138 1 .leaf .leaf)) (.node 35148 1 (.node 35144 1 .leaf .leaf) (.node 35150 1 .leaf .leaf))) (.node 35226 1 (.node 35220 1 (.node 35156 1 .leaf .leaf) (.node 35224 1 .leaf .leaf)) (.node 35232 1 (.node 35230 1 .leaf .leaf) .leaf))) (.node 35318 1 (.node 35308 1 (.node 35302 1 (.node 35238 1 .leaf .leaf) (.node 35306 1 .leaf .leaf)) (.node 35314 1 (.node 35312 1 .leaf .leaf) .leaf)) (.node 35390 1 (.node 35384 1 (.node 35320 1 .leaf .leaf) (.node 35388 1 .leaf .leaf)) (.node 35396 1 (.node 35394 1 .leaf .leaf) .leaf)))))) (.node 36126 1 (.node 35794 1 (.node 35566 1 (.node 35484 1 (.node 35472 1 (.node 35466 1 (.node 35402 1 .leaf .leaf) (.node 35470 1 .leaf .leaf)) (.node 35478 1 (.node 35476 1 .leaf .leaf) (.node 35482 1 .leaf .leaf))) (.node 35558 1 (.node 35552 1 (.node 35548 1 .leaf .leaf) (.node 35554 1 .leaf .leaf)) (.node 35564 1 (.node 35560 1 .leaf .leaf) .leaf))) (.node 35712 1 (.node 35640 1 (.node 35634 1 (.node 35630 1 .leaf .leaf) (.node 35636 1 .leaf .leaf)) (.node 35646 1 (.node 35642 1 .leaf .leaf) (.node 35648 1 .leaf .leaf))) (.node 35724 1 (.node 35718 1 (.node 35716 1 .leaf .leaf) (.node 35722 1 .leaf .leaf)) (.node 35730 1 (.node 35728 1 .leaf .leaf) .leaf)))) (.node 35962 1 (.node 35880 1 (.node 35806 1 (.node 35800 1 (.node 35798 1 .leaf .leaf) (.node 35804 1 .leaf .leaf)) (.node 35812 1 (.node 35810 1 .leaf .leaf) (.node 35876 1 .leaf .leaf))) (.node 35892 1 (.node 35886 1 (.node 35882 1 .leaf .leaf) (.node 35888 1 .leaf .leaf)) (.node 35958 1 (.node 35894 1 .leaf .leaf) .leaf))) (.node 36044 1 (.node 35974 1 (.node 35968 1 (.node 35964 1 .leaf .leaf) (.node 35970 1 .leaf .leaf)) (.node 36040 1 (.node 35976 1 .leaf .leaf) .leaf)) (.node 36056 1 (.node 36050 1 (.node 36046 1 .leaf .leaf) (.node 36052 1 .leaf .leaf)) (.node 36122 1 (.node 36058 1 .leaf .leaf) .leaf))))) (.node 37762 8 (.node 36217 1 (.node 36207 1 (.node 36138 1 (.node 36132 1 (.node 36128 1 .leaf .leaf) (.node 36134 1 .leaf .leaf)) (.node 36204 1 (.node 36140 1 .leaf .leaf) (.node 36205 1 .leaf .leaf))) (.node 36213 1 (.node 36210 1 (.node 36208 1 .leaf .leaf) (.node 36211 1 .leaf .leaf)) (.node 36216 1 (.node 36214 1 .leaf .leaf) .leaf))) (.node 37690 3 (.node 36223 1 (.node 36220 1 (.node 36219 1 .leaf .leaf) (.node 36222 1 .leaf .leaf)) (.node 37684 3 (.node 37680 18 .leaf .leaf) (.node 37686 11 .leaf .leaf))) (.node 37702 4 (.node 37696 3 (.node 37692 5 .leaf .leaf) (.node 37698 3 .leaf .leaf)) (.node 37708 2 (.node 37704 2 .leaf .leaf) .leaf)))) (.node 38172 2 (.node 37932 1 (.node 37848 2 (.node 37768 2 (.node 37766 4 .leaf .leaf) (.node 37844 6 .leaf .leaf)) (.node 37926 2 (.node 37850 1 .leaf .leaf) (.node 37930 2 .leaf .leaf))) (.node 38090 2 (.node 38012 2 (.node 38008 2 .leaf .leaf) (.node 38014 1 .leaf .leaf)) (.node 38096 1 (.node 38094 2 .leaf .leaf) .leaf))) (.node 38340 2 (.node 38258 2 (.node 38178 1 (.node 38176 2 .leaf .leaf) (.node 38254 2 .leaf .leaf)) (.node 38336 2 (.node 38260 1 .leaf .leaf) .leaf)) (.node 38424 1 (.node 38418 2 (.node 38342 1 .leaf .leaf) (.node 38422 2 .leaf .leaf)) (.node 38504 2 (.node 38500 2 .leaf .leaf) .leaf))))))) (.node 43676 1 (.node 40225 1 (.node 39101 1 (.node 38916 1 (.node 38750 2 (.node 38664 2 (.node 38586 2 (.node 38582 2 .leaf .leaf) (.node 38588 1 .leaf .leaf)) (.node 38670 1 (.node 38668 2 .leaf .leaf) (.node 38746 2 .leaf .leaf))) (.node 38834 1 (.node 38828 2 (.node 38752 1 .leaf .leaf) (.node 38832 2 .leaf .leaf)) (.node 38914 2 (.node 38910 2 .leaf .leaf) .leaf))) (.node 39075 4 (.node 38996 2 (.node 38993 2 (.node 38992 2 .leaf .leaf) (.node 38995 2 .leaf .leaf)) (.node 38999 1 (.node 38998 1 .leaf .leaf) (.node 39001 1 .leaf .leaf))) (.node 39087 1 (.node 39081 4 (.node 39077 2 .leaf .leaf) (.node 39083 2 .leaf .leaf)) (.node 39099 1 (.node 39089 2 .leaf .leaf) .leaf)))) (.node 39649 1 (.node 39323 1 (.node 39177 1 (.node 39157 3 (.node 39107 2 .leaf .leaf) (.node 39159 2 .leaf .leaf)) (.node 39241 1 (.node 39239 2 .leaf .leaf) (.node 39321 1 .leaf .leaf))) (.node 39487 1 (.node 39405 1 (.node 39403 1 .leaf .leaf) (.node 39485 1 .leaf .leaf)) (.node 39569 1 (.node 39567 1 .leaf .leaf) .leaf))) (.node 39977 1 (.node 39813 1 (.node 39731 1 (.node 39651 1 .leaf .leaf) (.node 39733 1 .leaf .leaf)) (.node 39895 1 (.node 39815 1 .leaf .leaf) (.node 39897 1 .leaf .leaf))) (.node 40141 1 (.node 40059 1 (.node 39979 1 .leaf .leaf) (.node 40061 1 .leaf .leaf)) (.node 40223 1 (.node 40143 1 .leaf .leaf) .leaf))))) (.node 43344 6 (.node 43256 23 (.node 41865 3 (.node 40387 1 (.node 40307 1 (.node 40305 1 .leaf .leaf) (.node 40386 1 .leaf .leaf)) (.node 40390 1 (.node 40389 1 .leaf .leaf) (.node 41863 10 .leaf .leaf))) (.node 41945 4 (.node 41883 1 (.node 41869 1 .leaf .leaf) (.node 41889 1 .leaf .leaf)) (.node 41965 1 (.node 41947 3 .leaf .leaf) .leaf))) (.node 43280 4 (.node 43268 13 (.node 43262 13 (.node 43260 34 .leaf .leaf) (.node 43266 16 .leaf .leaf)) (.node 43274 5 (.node 43272 49 .leaf .leaf) (.node 43278 11 .leaf .leaf))) (.node 43292 3 (.node 43286 3 (.node 43284 8 .leaf .leaf) (.node 43290 7 .leaf .leaf)) (.node 43342 8 (.node 43338 31 .leaf .leaf) .leaf)))) (.node 43512 1 (.node 43430 1 (.node 43356 10 (.node 43350 9 (.node 43348 5 .leaf .leaf) (.node 43354 4 .leaf .leaf)) (.node 43424 6 (.node 43420 44 .leaf .leaf) (.node 43426 6 .leaf .leaf))) (.node 43502 11 (.node 43436 1 (.node 43432 1 .leaf .leaf) (.node 43438 2 .leaf .leaf)) (.node 43508 2 (.node 43506 2 .leaf .leaf) .leaf))) (.node 43594 1 (.node 43584 4 (.node 43518 1 (.node 43514 1 .leaf .leaf) (.node 43520 1 .leaf .leaf)) (.node 43590 2 (.node 43588 2 .leaf .leaf) .leaf)) (.node 43666 4 (.node 43600 1 (.node 43596 1 .leaf .leaf) (.node 43602 1 .leaf .leaf)) (.node 43672 2 (.node 43670 2 .leaf .leaf) .leaf)))))) (.node 44340 1 (.node 44010 1 (.node 43842 1 (.node 43760 1 (.node 43748 4 (.node 43682 1 (.node 43678 1 .leaf .leaf) (.node 43684 1 .leaf .leaf)) (.node 43754 2 (.node 43752 2 .leaf .leaf) (.node 43758 1 .leaf .leaf))) (.node 43834 2 (.node 43766 1 (.node 43764 1 .leaf .leaf) (.node 43830 4 .leaf .leaf)) (.node 43840 1 (.node 43836 2 .leaf .leaf) .leaf))) (.node 43928 1 (.node 43916 2 (.node 43848 1 (.node 43846 1 .leaf .leaf) (.node 43912 4 .leaf .leaf)) (.node 43922 1 (.node 43918 2 .leaf .leaf) (.node 43924 1 .leaf .leaf))) (.node 44000 2 (.node 43994 4 (.node 43930 1 .leaf .leaf) (.node 43998 2 .leaf .leaf)) (.node 44006 1 (.node 44004 1 .leaf .leaf) .leaf)))) (.node 44176 1 (.node 44094 1 (.node 44082 2 (.node 44076 4 (.node 44012 1 .leaf .leaf) (.node 44080 2 .leaf .leaf)) (.node 44088 1 (.node 44086 1 .leaf .leaf) (.node 44092 1 .leaf .leaf))) (.node 44168 1 (.node 44162 2 (.node 44158 4 .leaf .leaf) (.node 44164 2 .leaf .leaf)) (.node 44174 1 (.node 44170 1 .leaf .leaf) .leaf))) (.node 44258 1 (.node 44250 1 (.node 44244 2 (.node 44240 4 .leaf .leaf) (.node 44246 2 .leaf .leaf)) (.node 44256 1 (.node 44252 1 .leaf .leaf) .leaf)) (.node 44332 1 (.node 44326 2 (.node 44322 4 .leaf .leaf) (.node 44328 2 .leaf .leaf)) (.node 44338 1 (.node 44334 1 .leaf .leaf) .leaf))))) (.node 46048 3 (.node 44568 4 (.node 44486 4 (.node 44414 1 (.node 44408 2 (.node 44404 4 .leaf .leaf) (.node 44410 2 .leaf .leaf)) (.node 44420 1 (.node 44416 1 .leaf .leaf) (.node 44422 1 .leaf .leaf))) (.node 44498 1 (.node 44492 2 (.node 44490 2 .leaf .leaf) (.node 44496 1 .leaf .leaf)) (.node 44504 1 (.node 44502 1 .leaf .leaf) .leaf))) (.node 44580 1 (.node 44574 2 (.node 44571 2 (.node 44569 3 .leaf .leaf) (.node 44572 2 .leaf .leaf)) (.node 44577 2 (.node 44575 2 .leaf .leaf) (.node 44578 1 .leaf .leaf))) (.node 44586 1 (.node 44583 1 (.node 44581 1 .leaf .leaf) (.node 44584 1 .leaf .leaf)) (.node 46044 18 (.node 44587 1 .leaf .leaf) .leaf)))) (.node 46214 1 (.node 46072 1 (.node 46060 2 (.node 46054 1 (.node 46050 2 .leaf .leaf) (.node 46056 1 .leaf .leaf)) (.node 46066 1 (.node 46062 1 .leaf .leaf) (.node 46068 1 .leaf .leaf))) (.node 46138 1 (.node 46130 1 (.node 46126 4 .leaf .leaf) (.node 46132 3 .leaf .leaf)) (.node 46212 1 (.node 46208 4 .leaf .leaf) .leaf))) (.node 46454 1 (.node 46372 1 (.node 46294 1 (.node 46290 1 .leaf .leaf) (.node 46296 1 .leaf .leaf)) (.node 46378 1 (.node 46376 1 .leaf .leaf) .leaf)) (.node 46540 1 (.node 46460 1 (.node 46458 1 .leaf .leaf) (.node 46536 1 .leaf .leaf)) (.node 46618 1 (.node 46542 1 .leaf .leaf) .leaf))))))))
private def tnaf4Tree_L_R_R : RankBst := (.node 51463 1 (.node 48343 2 (.node 47617 1 (.node 47362 1 (.node 47032 1 (.node 46864 1 (.node 46706 1 (.node 46700 1 (.node 46624 1 .leaf .leaf) (.node 46704 1 .leaf .leaf)) (.node 46786 1 (.node 46782 1 .leaf .leaf) (.node 46788 1 .leaf .leaf))) (.node 46950 1 (.node 46870 1 (.node 46868 1 .leaf .leaf) (.node 46946 1 .leaf .leaf)) (.node 47028 1 (.node 46952 1 .leaf .leaf) .leaf))) (.node 47274 1 (.node 47116 1 (.node 47110 1 (.node 47034 1 .leaf .leaf) (.node 47114 1 .leaf .leaf)) (.node 47196 1 (.node 47192 1 .leaf .leaf) (.node 47198 1 .leaf .leaf))) (.node 47357 1 (.node 47280 1 (.node 47278 1 .leaf .leaf) (.node 47356 1 .leaf .leaf)) (.node 47360 1 (.node 47359 1 .leaf .leaf) .leaf)))) (.node 47475 9 (.node 47453 8 (.node 47441 17 (.node 47365 1 (.node 47363 1 .leaf .leaf) (.node 47439 30 .leaf .leaf)) (.node 47447 7 (.node 47445 16 .leaf .leaf) (.node 47451 5 .leaf .leaf))) (.node 47465 3 (.node 47459 4 (.node 47457 10 .leaf .leaf) (.node 47463 8 .leaf .leaf)) (.node 47471 3 (.node 47469 4 .leaf .leaf) .leaf))) (.node 47539 1 (.node 47527 9 (.node 47521 43 (.node 47477 4 .leaf .leaf) (.node 47523 6 .leaf .leaf)) (.node 47533 5 (.node 47529 5 .leaf .leaf) (.node 47535 1 .leaf .leaf))) (.node 47609 1 (.node 47603 10 (.node 47557 1 .leaf .leaf) (.node 47605 6 .leaf .leaf)) (.node 47615 1 (.node 47611 1 .leaf .leaf) .leaf))))) (.node 48013 3 (.node 47785 1 (.node 47703 1 (.node 47691 1 (.node 47685 3 (.node 47621 1 .leaf .leaf) (.node 47687 2 .leaf .leaf)) (.node 47697 1 (.node 47693 1 .leaf .leaf) (.node 47699 1 .leaf .leaf))) (.node 47775 1 (.node 47769 2 (.node 47767 3 .leaf .leaf) (.node 47773 1 .leaf .leaf)) (.node 47781 1 (.node 47779 1 .leaf .leaf) .leaf))) (.node 47931 3 (.node 47857 1 (.node 47851 2 (.node 47849 3 .leaf .leaf) (.node 47855 1 .leaf .leaf)) (.node 47863 1 (.node 47861 1 .leaf .leaf) (.node 47867 1 .leaf .leaf))) (.node 47943 1 (.node 47937 1 (.node 47933 2 .leaf .leaf) (.node 47939 1 .leaf .leaf)) (.node 47949 1 (.node 47945 1 .leaf .leaf) .leaf)))) (.node 48179 2 (.node 48097 2 (.node 48025 1 (.node 48019 1 (.node 48015 2 .leaf .leaf) (.node 48021 1 .leaf .leaf)) (.node 48031 1 (.node 48027 1 .leaf .leaf) (.node 48095 3 .leaf .leaf))) (.node 48109 1 (.node 48103 1 (.node 48101 1 .leaf .leaf) (.node 48107 1 .leaf .leaf)) (.node 48177 3 (.node 48113 1 .leaf .leaf) .leaf))) (.node 48261 2 (.node 48191 1 (.node 48185 1 (.node 48183 1 .leaf .leaf) (.node 48189 1 .leaf .leaf)) (.node 48259 3 (.node 48195 1 .leaf .leaf) .leaf)) (.node 48273 1 (.node 48267 1 (.node 48265 1 .leaf .leaf) (.node 48271 1 .leaf .leaf)) (.node 48341 3 (.node 48277 1 .leaf .leaf) .leaf)))))) (.node 50263 4 (.node 48677 1 (.node 48511 1 (.node 48429 1 (.node 48355 1 (.node 48349 1 (.node 48347 1 .leaf .leaf) (.node 48353 1 .leaf .leaf)) (.node 48423 3 (.node 48359 1 .leaf .leaf) (.node 48425 2 .leaf .leaf))) (.node 48441 1 (.node 48435 1 (.node 48431 1 .leaf .leaf) (.node 48437 1 .leaf .leaf)) (.node 48507 2 (.node 48505 3 .leaf .leaf) .leaf))) (.node 48595 1 (.node 48523 1 (.node 48517 1 (.node 48513 1 .leaf .leaf) (.node 48519 1 .leaf .leaf)) (.node 48589 2 (.node 48587 3 .leaf .leaf) (.node 48593 1 .leaf .leaf))) (.node 48669 3 (.node 48601 1 (.node 48599 1 .leaf .leaf) (.node 48605 1 .leaf .leaf)) (.node 48675 1 (.node 48671 2 .leaf .leaf) .leaf)))) (.node 48766 1 (.node 48756 1 (.node 48750 3 (.node 48683 1 (.node 48681 1 .leaf .leaf) (.node 48687 1 .leaf .leaf)) (.node 48753 2 (.node 48751 3 .leaf .leaf) (.node 48754 2 .leaf .leaf))) (.node 48762 1 (.node 48759 1 (.node 48757 1 .leaf .leaf) (.node 48760 1 .leaf .leaf)) (.node 48765 1 (.node 48763 1 .leaf .leaf) .leaf))) (.node 50239 3 (.node 50229 42 (.node 48769 1 (.node 48768 1 .leaf .leaf) (.node 50227 15 .leaf .leaf)) (.node 50235 9 (.node 50233 5 .leaf .leaf) .leaf)) (.node 50251 3 (.node 50245 4 (.node 50241 8 .leaf .leaf) (.node 50247 19 .leaf .leaf)) (.node 50259 5 (.node 50253 4 .leaf .leaf) .leaf))))) (.node 50885 2 (.node 50561 1 (.node 50399 1 (.node 50317 5 (.node 50311 9 (.node 50309 17 .leaf .leaf) (.node 50315 5 .leaf .leaf)) (.node 50393 2 (.node 50391 10 .leaf .leaf) (.node 50397 1 .leaf .leaf))) (.node 50481 1 (.node 50475 2 (.node 50473 2 .leaf .leaf) (.node 50479 1 .leaf .leaf)) (.node 50557 2 (.node 50555 2 .leaf .leaf) .leaf))) (.node 50725 1 (.node 50643 1 (.node 50637 2 (.node 50563 1 .leaf .leaf) (.node 50639 2 .leaf .leaf)) (.node 50719 2 (.node 50645 1 .leaf .leaf) (.node 50721 2 .leaf .leaf))) (.node 50807 1 (.node 50801 2 (.node 50727 1 .leaf .leaf) (.node 50803 2 .leaf .leaf)) (.node 50883 2 (.node 50809 1 .leaf .leaf) .leaf)))) (.node 51211 2 (.node 51049 2 (.node 50967 2 (.node 50891 1 (.node 50889 1 .leaf .leaf) (.node 50965 2 .leaf .leaf)) (.node 50973 1 (.node 50971 1 .leaf .leaf) (.node 51047 2 .leaf .leaf))) (.node 51131 2 (.node 51055 1 (.node 51053 1 .leaf .leaf) (.node 51129 2 .leaf .leaf)) (.node 51137 1 (.node 51135 1 .leaf .leaf) .leaf))) (.node 51301 1 (.node 51293 2 (.node 51217 1 (.node 51213 2 .leaf .leaf) (.node 51219 1 .leaf .leaf)) (.node 51299 1 (.node 51295 2 .leaf .leaf) .leaf)) (.node 51383 1 (.node 51377 2 (.node 51375 2 .leaf .leaf) (.node 51381 1 .leaf .leaf)) (.node 51459 2 (.node 51457 2 .leaf .leaf) .leaf))))))) (.node 56145 1 (.node 54426 2 (.node 52112 1 (.node 51638 1 (.node 51547 1 (.node 51541 2 (.node 51538 3 (.node 51465 1 .leaf .leaf) (.node 51539 2 .leaf .leaf)) (.node 51544 1 (.node 51542 2 .leaf .leaf) (.node 51545 1 .leaf .leaf))) (.node 51630 2 (.node 51624 1 (.node 51620 16 .leaf .leaf) (.node 51626 2 .leaf .leaf)) (.node 51636 1 (.node 51632 1 .leaf .leaf) .leaf))) (.node 51788 1 (.node 51706 1 (.node 51656 1 (.node 51654 1 .leaf .leaf) (.node 51702 2 .leaf .leaf)) (.node 51720 1 (.node 51712 2 .leaf .leaf) (.node 51784 1 .leaf .leaf))) (.node 51952 1 (.node 51870 1 (.node 51866 1 .leaf .leaf) (.node 51948 1 .leaf .leaf)) (.node 52034 1 (.node 52030 1 .leaf .leaf) .leaf)))) (.node 52690 1 (.node 52440 1 (.node 52276 1 (.node 52194 1 (.node 52116 1 .leaf .leaf) (.node 52198 1 .leaf .leaf)) (.node 52358 1 (.node 52280 1 .leaf .leaf) (.node 52362 1 .leaf .leaf))) (.node 52604 1 (.node 52522 1 (.node 52444 1 .leaf .leaf) (.node 52526 1 .leaf .leaf)) (.node 52686 1 (.node 52608 1 .leaf .leaf) .leaf))) (.node 52935 1 (.node 52854 1 (.node 52772 1 (.node 52768 1 .leaf .leaf) (.node 52850 1 .leaf .leaf)) (.node 52933 1 (.node 52932 1 .leaf .leaf) .leaf)) (.node 54414 2 (.node 54408 4 (.node 52936 1 .leaf .leaf) (.node 54412 1 .leaf .leaf)) (.node 54420 1 (.node 54418 1 .leaf .leaf) .leaf))))) (.node 55835 6 (.node 55556 1 (.node 54982 1 (.node 54654 1 (.node 54508 2 (.node 54490 2 .leaf .leaf) (.node 54572 1 .leaf .leaf)) (.node 54818 1 (.node 54736 1 .leaf .leaf) (.node 54900 1 .leaf .leaf))) (.node 55310 1 (.node 55146 1 (.node 55064 1 .leaf .leaf) (.node 55228 1 .leaf .leaf)) (.node 55474 1 (.node 55392 1 .leaf .leaf) .leaf))) (.node 55815 8 (.node 55803 25 (.node 55720 1 (.node 55638 1 .leaf .leaf) (.node 55721 1 .leaf .leaf)) (.node 55809 11 (.node 55805 15 .leaf .leaf) (.node 55811 5 .leaf .leaf))) (.node 55827 16 (.node 55821 46 (.node 55817 7 .leaf .leaf) (.node 55823 6 .leaf .leaf)) (.node 55833 8 (.node 55829 4 .leaf .leaf) .leaf)))) (.node 55981 1 (.node 55899 9 (.node 55887 12 (.node 55841 5 (.node 55839 51 .leaf .leaf) (.node 55885 16 .leaf .leaf)) (.node 55893 47 (.node 55891 8 .leaf .leaf) (.node 55897 5 .leaf .leaf))) (.node 55973 10 (.node 55967 13 (.node 55903 6 .leaf .leaf) (.node 55969 9 .leaf .leaf)) (.node 55979 1 (.node 55975 7 .leaf .leaf) .leaf))) (.node 56063 1 (.node 56055 2 (.node 56049 10 (.node 55985 1 .leaf .leaf) (.node 56051 11 .leaf .leaf)) (.node 56061 1 (.node 56057 2 .leaf .leaf) .leaf)) (.node 56137 2 (.node 56131 12 (.node 56067 1 .leaf .leaf) (.node 56133 3 .leaf .leaf)) (.node 56143 1 (.node 56139 2 .leaf .leaf) .leaf)))))) (.node 56871 3 (.node 56541 4 (.node 56313 1 (.node 56231 1 (.node 56219 2 (.node 56213 4 (.node 56149 1 .leaf .leaf) (.node 56215 3 .leaf .leaf)) (.node 56225 1 (.node 56221 2 .leaf .leaf) (.node 56227 1 .leaf .leaf))) (.node 56303 2 (.node 56297 3 (.node 56295 4 .leaf .leaf) (.node 56301 2 .leaf .leaf)) (.node 56309 1 (.node 56307 1 .leaf .leaf) .leaf))) (.node 56459 4 (.node 56385 2 (.node 56379 3 (.node 56377 4 .leaf .leaf) (.node 56383 2 .leaf .leaf)) (.node 56391 1 (.node 56389 1 .leaf .leaf) (.node 56395 1 .leaf .leaf))) (.node 56471 1 (.node 56465 2 (.node 56461 3 .leaf .leaf) (.node 56467 2 .leaf .leaf)) (.node 56477 1 (.node 56473 1 .leaf .leaf) .leaf)))) (.node 56707 3 (.node 56625 3 (.node 56553 1 (.node 56547 2 (.node 56543 3 .leaf .leaf) (.node 56549 2 .leaf .leaf)) (.node 56559 1 (.node 56555 1 .leaf .leaf) (.node 56623 4 .leaf .leaf))) (.node 56637 1 (.node 56631 2 (.node 56629 2 .leaf .leaf) (.node 56635 1 .leaf .leaf)) (.node 56705 4 (.node 56641 1 .leaf .leaf) .leaf))) (.node 56789 3 (.node 56719 1 (.node 56713 2 (.node 56711 2 .leaf .leaf) (.node 56717 1 .leaf .leaf)) (.node 56787 4 (.node 56723 1 .leaf .leaf) .leaf)) (.node 56801 1 (.node 56795 2 (.node 56793 2 .leaf .leaf) (.node 56799 1 .leaf .leaf)) (.node 56869 4 (.node 56805 1 .leaf .leaf) .leaf))))) (.node 57129 1 (.node 57039 2 (.node 56957 2 (.node 56883 1 (.node 56877 2 (.node 56875 2 .leaf .leaf) (.node 56881 1 .leaf .leaf)) (.node 56951 4 (.node 56887 1 .leaf .leaf) (.node 56953 3 .leaf .leaf))) (.node 56969 1 (.node 56963 1 (.node 56959 2 .leaf .leaf) (.node 56965 1 .leaf .leaf)) (.node 57035 3 (.node 57033 4 .leaf .leaf) .leaf))) (.node 57118 3 (.node 57051 1 (.node 57045 1 (.node 57041 2 .leaf .leaf) (.node 57047 1 .leaf .leaf)) (.node 57115 4 (.node 57114 5 .leaf .leaf) (.node 57117 3 .leaf .leaf))) (.node 57124 1 (.node 57121 2 (.node 57120 2 .leaf .leaf) (.node 57123 2 .leaf .leaf)) (.node 57127 1 (.node 57126 1 .leaf .leaf) .leaf)))) (.node 58623 3 (.node 58603 3 (.node 58591 7 (.node 57132 1 (.node 57130 1 .leaf .leaf) (.node 57133 1 .leaf .leaf)) (.node 58597 5 (.node 58593 54 .leaf .leaf) (.node 58599 5 .leaf .leaf))) (.node 58615 1 (.node 58609 2 (.node 58605 7 .leaf .leaf) (.node 58611 2 .leaf .leaf)) (.node 58621 1 (.node 58617 1 .leaf .leaf) .leaf))) (.node 58757 1 (.node 58679 2 (.node 58673 6 (.node 58627 2 .leaf .leaf) (.node 58675 8 .leaf .leaf)) (.node 58755 3 (.node 58681 1 .leaf .leaf) .leaf)) (.node 58839 1 (.node 58763 1 (.node 58761 1 .leaf .leaf) (.node 58837 2 .leaf .leaf)) (.node 58845 1 (.node 58843 1 .leaf .leaf) .leaf))))))))
private def tnaf4Tree_L_L : RankBst := (.node 19330 1 tnaf4Tree_L_L_L tnaf4Tree_L_L_R)
private def tnaf4Tree_L_R : RankBst := (.node 46622 1 tnaf4Tree_L_R_L tnaf4Tree_L_R_R)
private def tnaf4Tree_R_L_L : RankBst := (.node 63924 1 (.node 60646 1 (.node 60000 15 (.node 59499 1 (.node 59173 1 (.node 59083 2 (.node 59001 2 (.node 58925 1 (.node 58921 1 .leaf .leaf) (.node 58927 1 .leaf .leaf)) (.node 59007 1 (.node 59003 1 .leaf .leaf) (.node 59009 1 .leaf .leaf))) (.node 59165 2 (.node 59089 1 (.node 59085 1 .leaf .leaf) (.node 59091 1 .leaf .leaf)) (.node 59171 1 (.node 59167 1 .leaf .leaf) .leaf))) (.node 59337 1 (.node 59255 1 (.node 59249 1 (.node 59247 2 .leaf .leaf) (.node 59253 1 .leaf .leaf)) (.node 59331 1 (.node 59329 2 .leaf .leaf) (.node 59335 1 .leaf .leaf))) (.node 59419 1 (.node 59413 1 (.node 59411 2 .leaf .leaf) (.node 59417 1 .leaf .leaf)) (.node 59495 1 (.node 59493 2 .leaf .leaf) .leaf)))) (.node 59823 1 (.node 59663 1 (.node 59581 1 (.node 59575 2 (.node 59501 1 .leaf .leaf) (.node 59577 1 .leaf .leaf)) (.node 59657 2 (.node 59583 1 .leaf .leaf) (.node 59659 1 .leaf .leaf))) (.node 59745 1 (.node 59739 2 (.node 59665 1 .leaf .leaf) (.node 59741 1 .leaf .leaf)) (.node 59821 2 (.node 59747 1 .leaf .leaf) .leaf))) (.node 59909 1 (.node 59903 2 (.node 59829 1 (.node 59827 1 .leaf .leaf) (.node 59902 2 .leaf .leaf)) (.node 59906 1 (.node 59905 1 .leaf .leaf) (.node 59908 1 .leaf .leaf))) (.node 59990 14 (.node 59984 20 (.node 59911 1 .leaf .leaf) (.node 59988 20 .leaf .leaf)) (.node 59996 3 (.node 59994 4 .leaf .leaf) .leaf))))) (.node 60316 2 (.node 60148 7 (.node 60066 11 (.node 60012 3 (.node 60006 6 (.node 60002 4 .leaf .leaf) (.node 60008 3 .leaf .leaf)) (.node 60018 2 (.node 60014 3 .leaf .leaf) (.node 60020 3 .leaf .leaf))) (.node 60078 2 (.node 60072 4 (.node 60070 6 .leaf .leaf) (.node 60076 3 .leaf .leaf)) (.node 60084 3 (.node 60082 4 .leaf .leaf) .leaf))) (.node 60234 2 (.node 60160 1 (.node 60154 1 (.node 60152 2 .leaf .leaf) (.node 60158 1 .leaf .leaf)) (.node 60166 1 (.node 60164 1 .leaf .leaf) (.node 60230 4 .leaf .leaf))) (.node 60246 1 (.node 60240 1 (.node 60236 1 .leaf .leaf) (.node 60242 1 .leaf .leaf)) (.node 60312 3 (.node 60248 1 .leaf .leaf) .leaf)))) (.node 60482 1 (.node 60400 1 (.node 60328 1 (.node 60322 1 (.node 60318 1 .leaf .leaf) (.node 60324 1 .leaf .leaf)) (.node 60394 3 (.node 60330 1 .leaf .leaf) (.node 60398 2 .leaf .leaf))) (.node 60412 1 (.node 60406 1 (.node 60404 1 .leaf .leaf) (.node 60410 1 .leaf .leaf)) (.node 60480 2 (.node 60476 3 .leaf .leaf) .leaf))) (.node 60564 1 (.node 60494 1 (.node 60488 1 (.node 60486 1 .leaf .leaf) (.node 60492 1 .leaf .leaf)) (.node 60562 2 (.node 60558 3 .leaf .leaf) .leaf)) (.node 60576 1 (.node 60570 1 (.node 60568 1 .leaf .leaf) (.node 60574 1 .leaf .leaf)) (.node 60644 2 (.node 60640 3 .leaf .leaf) .leaf)))))) (.node 61303 1 (.node 60980 1 (.node 60814 1 (.node 60732 1 (.node 60658 1 (.node 60652 1 (.node 60650 1 .leaf .leaf) (.node 60656 1 .leaf .leaf)) (.node 60726 2 (.node 60722 3 .leaf .leaf) (.node 60728 1 .leaf .leaf))) (.node 60804 3 (.node 60738 1 (.node 60734 1 .leaf .leaf) (.node 60740 1 .leaf .leaf)) (.node 60810 1 (.node 60808 2 .leaf .leaf) .leaf))) (.node 60898 1 (.node 60886 3 (.node 60820 1 (.node 60816 1 .leaf .leaf) (.node 60822 1 .leaf .leaf)) (.node 60892 1 (.node 60890 2 .leaf .leaf) (.node 60896 1 .leaf .leaf))) (.node 60972 2 (.node 60904 1 (.node 60902 1 .leaf .leaf) (.node 60968 3 .leaf .leaf)) (.node 60978 1 (.node 60974 1 .leaf .leaf) .leaf)))) (.node 61148 1 (.node 61066 1 (.node 61054 2 (.node 60986 1 (.node 60984 1 .leaf .leaf) (.node 61050 3 .leaf .leaf)) (.node 61060 1 (.node 61056 1 .leaf .leaf) (.node 61062 1 .leaf .leaf))) (.node 61138 1 (.node 61132 3 (.node 61068 1 .leaf .leaf) (.node 61136 2 .leaf .leaf)) (.node 61144 1 (.node 61142 1 .leaf .leaf) .leaf))) (.node 61230 1 (.node 61220 1 (.node 61214 3 (.node 61150 1 .leaf .leaf) (.node 61218 2 .leaf .leaf)) (.node 61226 1 (.node 61224 1 .leaf .leaf) .leaf)) (.node 61299 2 (.node 61296 3 (.node 61232 1 .leaf .leaf) (.node 61297 2 .leaf .leaf)) (.node 61302 1 (.node 61300 2 .leaf .leaf) .leaf))))) (.node 63106 1 (.node 62790 1 (.node 61315 1 (.node 61309 1 (.node 61306 1 (.node 61305 1 .leaf .leaf) (.node 61308 1 .leaf .leaf)) (.node 61312 1 (.node 61311 1 .leaf .leaf) (.node 61314 1 .leaf .leaf))) (.node 62782 2 (.node 62776 12 (.node 62772 10 .leaf .leaf) (.node 62778 3 .leaf .leaf)) (.node 62788 1 (.node 62784 1 .leaf .leaf) .leaf))) (.node 62940 1 (.node 62854 5 (.node 62796 1 (.node 62794 1 .leaf .leaf) (.node 62800 1 .leaf .leaf)) (.node 62860 2 (.node 62858 1 .leaf .leaf) (.node 62936 2 .leaf .leaf))) (.node 63024 1 (.node 63018 2 (.node 62942 1 .leaf .leaf) (.node 63022 1 .leaf .leaf)) (.node 63104 1 (.node 63100 2 .leaf .leaf) .leaf)))) (.node 63516 1 (.node 63350 1 (.node 63264 2 (.node 63186 1 (.node 63182 2 .leaf .leaf) (.node 63188 1 .leaf .leaf)) (.node 63270 1 (.node 63268 1 .leaf .leaf) (.node 63346 2 .leaf .leaf))) (.node 63434 1 (.node 63428 2 (.node 63352 1 .leaf .leaf) (.node 63432 1 .leaf .leaf)) (.node 63514 1 (.node 63510 2 .leaf .leaf) .leaf))) (.node 63756 2 (.node 63674 2 (.node 63596 1 (.node 63592 2 .leaf .leaf) (.node 63598 1 .leaf .leaf)) (.node 63680 1 (.node 63678 1 .leaf .leaf) .leaf)) (.node 63842 1 (.node 63762 1 (.node 63760 1 .leaf .leaf) (.node 63838 2 .leaf .leaf)) (.node 63920 2 (.node 63844 1 .leaf .leaf) .leaf))))))) (.node 68694 1 (.node 66985 1 (.node 64577 1 (.node 64175 3 (.node 64088 1 (.node 64008 1 (.node 64002 2 (.node 63926 1 .leaf .leaf) (.node 64006 1 .leaf .leaf)) (.node 64085 1 (.node 64084 2 .leaf .leaf) (.node 64087 1 .leaf .leaf))) (.node 64167 37 (.node 64091 1 (.node 64090 1 .leaf .leaf) (.node 64093 1 .leaf .leaf)) (.node 64173 10 (.node 64169 4 .leaf .leaf) .leaf))) (.node 64263 3 (.node 64193 1 (.node 64181 2 (.node 64179 1 .leaf .leaf) (.node 64191 2 .leaf .leaf)) (.node 64249 9 (.node 64197 1 .leaf .leaf) (.node 64251 1 .leaf .leaf))) (.node 64415 1 (.node 64333 1 (.node 64331 1 .leaf .leaf) (.node 64413 1 .leaf .leaf)) (.node 64497 1 (.node 64495 1 .leaf .leaf) .leaf)))) (.node 65153 1 (.node 64905 1 (.node 64741 1 (.node 64659 1 (.node 64579 1 .leaf .leaf) (.node 64661 1 .leaf .leaf)) (.node 64823 1 (.node 64743 1 .leaf .leaf) (.node 64825 1 .leaf .leaf))) (.node 65069 1 (.node 64987 1 (.node 64907 1 .leaf .leaf) (.node 64989 1 .leaf .leaf)) (.node 65151 1 (.node 65071 1 .leaf .leaf) .leaf))) (.node 65479 1 (.node 65317 1 (.node 65235 1 (.node 65233 1 .leaf .leaf) (.node 65315 1 .leaf .leaf)) (.node 65399 1 (.node 65397 1 .leaf .leaf) (.node 65478 2 .leaf .leaf))) (.node 66957 3 (.node 65482 1 (.node 65481 1 .leaf .leaf) (.node 66955 6 .leaf .leaf)) (.node 66967 1 (.node 66963 3 .leaf .leaf) .leaf))))) (.node 68382 1 (.node 68103 1 (.node 67529 1 (.node 67201 1 (.node 67051 1 (.node 67037 1 .leaf .leaf) (.node 67119 1 .leaf .leaf)) (.node 67365 1 (.node 67283 1 .leaf .leaf) (.node 67447 1 .leaf .leaf))) (.node 67857 1 (.node 67693 1 (.node 67611 1 .leaf .leaf) (.node 67775 1 .leaf .leaf)) (.node 68021 1 (.node 67939 1 .leaf .leaf) .leaf))) (.node 68360 6 (.node 68348 17 (.node 68266 1 (.node 68185 1 .leaf .leaf) (.node 68267 1 .leaf .leaf)) (.node 68354 5 (.node 68352 4 .leaf .leaf) (.node 68358 3 .leaf .leaf))) (.node 68372 2 (.node 68366 7 (.node 68364 4 .leaf .leaf) (.node 68370 1 .leaf .leaf)) (.node 68378 1 (.node 68376 2 .leaf .leaf) .leaf)))) (.node 68530 1 (.node 68448 1 (.node 68436 2 (.node 68430 38 (.node 68384 2 .leaf .leaf) (.node 68434 4 .leaf .leaf)) (.node 68442 3 (.node 68440 1 .leaf .leaf) (.node 68446 1 .leaf .leaf))) (.node 68522 1 (.node 68516 1 (.node 68512 10 .leaf .leaf) (.node 68518 1 .leaf .leaf)) (.node 68528 1 (.node 68524 1 .leaf .leaf) .leaf))) (.node 68612 1 (.node 68604 1 (.node 68598 1 (.node 68594 2 .leaf .leaf) (.node 68600 1 .leaf .leaf)) (.node 68610 1 (.node 68606 1 .leaf .leaf) .leaf)) (.node 68686 1 (.node 68680 1 (.node 68676 2 .leaf .leaf) (.node 68682 1 .leaf .leaf)) (.node 68692 1 (.node 68688 1 .leaf .leaf) .leaf)))))) (.node 69420 1 (.node 69090 1 (.node 68922 2 (.node 68840 2 (.node 68768 1 (.node 68762 1 (.node 68758 2 .leaf .leaf) (.node 68764 1 .leaf .leaf)) (.node 68774 1 (.node 68770 1 .leaf .leaf) (.node 68776 1 .leaf .leaf))) (.node 68852 1 (.node 68846 1 (.node 68844 1 .leaf .leaf) (.node 68850 1 .leaf .leaf)) (.node 68858 1 (.node 68856 1 .leaf .leaf) .leaf))) (.node 69008 1 (.node 68934 1 (.node 68928 1 (.node 68926 1 .leaf .leaf) (.node 68932 1 .leaf .leaf)) (.node 68940 1 (.node 68938 1 .leaf .leaf) (.node 69004 2 .leaf .leaf))) (.node 69020 1 (.node 69014 1 (.node 69010 1 .leaf .leaf) (.node 69016 1 .leaf .leaf)) (.node 69086 2 (.node 69022 1 .leaf .leaf) .leaf)))) (.node 69256 1 (.node 69174 1 (.node 69102 1 (.node 69096 1 (.node 69092 1 .leaf .leaf) (.node 69098 1 .leaf .leaf)) (.node 69168 2 (.node 69104 1 .leaf .leaf) (.node 69172 1 .leaf .leaf))) (.node 69186 1 (.node 69180 1 (.node 69178 1 .leaf .leaf) (.node 69184 1 .leaf .leaf)) (.node 69254 1 (.node 69250 2 .leaf .leaf) .leaf))) (.node 69338 1 (.node 69268 1 (.node 69262 1 (.node 69260 1 .leaf .leaf) (.node 69266 1 .leaf .leaf)) (.node 69336 1 (.node 69332 2 .leaf .leaf) .leaf)) (.node 69350 1 (.node 69344 1 (.node 69342 1 .leaf .leaf) (.node 69348 1 .leaf .leaf)) (.node 69418 1 (.node 69414 2 .leaf .leaf) .leaf))))) (.node 69676 1 (.node 69588 1 (.node 69506 1 (.node 69432 1 (.node 69426 1 (.node 69424 1 .leaf .leaf) (.node 69430 1 .leaf .leaf)) (.node 69500 1 (.node 69496 2 .leaf .leaf) (.node 69502 1 .leaf .leaf))) (.node 69578 2 (.node 69512 1 (.node 69508 1 .leaf .leaf) (.node 69514 1 .leaf .leaf)) (.node 69584 1 (.node 69582 1 .leaf .leaf) .leaf))) (.node 69666 1 (.node 69660 2 (.node 69594 1 (.node 69590 1 .leaf .leaf) (.node 69596 1 .leaf .leaf)) (.node 69663 1 (.node 69661 2 .leaf .leaf) (.node 69664 1 .leaf .leaf))) (.node 69672 1 (.node 69669 1 (.node 69667 1 .leaf .leaf) (.node 69670 1 .leaf .leaf)) (.node 69675 1 (.node 69673 1 .leaf .leaf) .leaf)))) (.node 71218 11 (.node 71152 5 (.node 71140 12 (.node 69679 1 (.node 69678 1 .leaf .leaf) (.node 71136 27 .leaf .leaf)) (.node 71146 5 (.node 71142 52 .leaf .leaf) (.node 71148 7 .leaf .leaf))) (.node 71164 1 (.node 71158 1 (.node 71154 8 .leaf .leaf) (.node 71160 4 .leaf .leaf)) (.node 71172 1 (.node 71170 1 .leaf .leaf) .leaf))) (.node 71386 1 (.node 71304 1 (.node 71224 6 (.node 71222 13 .leaf .leaf) (.node 71300 6 .leaf .leaf)) (.node 71382 5 (.node 71306 1 .leaf .leaf) .leaf)) (.node 71470 1 (.node 71464 3 (.node 71388 1 .leaf .leaf) (.node 71468 1 .leaf .leaf)) (.node 71550 1 (.node 71546 3 .leaf .leaf) .leaf))))))))
private def tnaf4Tree_R_L_R : RankBst := (.node 76469 2 (.node 73363 1 (.node 72697 1 (.node 72372 1 (.node 71962 1 (.node 71796 1 (.node 71710 3 (.node 71632 1 (.node 71628 3 .leaf .leaf) (.node 71634 1 .leaf .leaf)) (.node 71716 1 (.node 71714 1 .leaf .leaf) (.node 71792 3 .leaf .leaf))) (.node 71880 1 (.node 71874 3 (.node 71798 1 .leaf .leaf) (.node 71878 1 .leaf .leaf)) (.node 71960 1 (.node 71956 3 .leaf .leaf) .leaf))) (.node 72206 1 (.node 72120 3 (.node 72042 1 (.node 72038 3 .leaf .leaf) (.node 72044 1 .leaf .leaf)) (.node 72126 1 (.node 72124 1 .leaf .leaf) (.node 72202 3 .leaf .leaf))) (.node 72290 1 (.node 72284 3 (.node 72208 1 .leaf .leaf) (.node 72288 1 .leaf .leaf)) (.node 72370 1 (.node 72366 3 .leaf .leaf) .leaf)))) (.node 72551 2 (.node 72531 15 (.node 72452 1 (.node 72449 2 (.node 72448 3 .leaf .leaf) (.node 72451 1 .leaf .leaf)) (.node 72455 1 (.node 72454 1 .leaf .leaf) (.node 72457 1 .leaf .leaf))) (.node 72543 6 (.node 72537 10 (.node 72533 5 .leaf .leaf) (.node 72539 5 .leaf .leaf)) (.node 72549 3 (.node 72545 3 .leaf .leaf) .leaf))) (.node 72615 4 (.node 72563 1 (.node 72557 1 (.node 72555 2 .leaf .leaf) (.node 72561 2 .leaf .leaf)) (.node 72569 1 (.node 72567 1 .leaf .leaf) (.node 72613 4 .leaf .leaf))) (.node 72627 2 (.node 72621 1 (.node 72619 1 .leaf .leaf) (.node 72625 1 .leaf .leaf)) (.node 72695 2 (.node 72631 1 .leaf .leaf) .leaf))))) (.node 73031 1 (.node 72865 1 (.node 72783 1 (.node 72709 1 (.node 72703 1 (.node 72701 2 .leaf .leaf) (.node 72707 1 .leaf .leaf)) (.node 72777 4 (.node 72713 1 .leaf .leaf) (.node 72779 1 .leaf .leaf))) (.node 72795 1 (.node 72789 1 (.node 72785 1 .leaf .leaf) (.node 72791 1 .leaf .leaf)) (.node 72861 1 (.node 72859 2 .leaf .leaf) .leaf))) (.node 72949 1 (.node 72877 1 (.node 72871 1 (.node 72867 1 .leaf .leaf) (.node 72873 1 .leaf .leaf)) (.node 72943 1 (.node 72941 2 .leaf .leaf) (.node 72947 1 .leaf .leaf))) (.node 73023 2 (.node 72955 1 (.node 72953 1 .leaf .leaf) (.node 72959 1 .leaf .leaf)) (.node 73029 1 (.node 73025 1 .leaf .leaf) .leaf)))) (.node 73199 1 (.node 73117 1 (.node 73105 2 (.node 73037 1 (.node 73035 1 .leaf .leaf) (.node 73041 1 .leaf .leaf)) (.node 73111 1 (.node 73107 1 .leaf .leaf) (.node 73113 1 .leaf .leaf))) (.node 73189 1 (.node 73123 1 (.node 73119 1 .leaf .leaf) (.node 73187 2 .leaf .leaf)) (.node 73195 1 (.node 73193 1 .leaf .leaf) .leaf))) (.node 73281 1 (.node 73271 1 (.node 73205 1 (.node 73201 1 .leaf .leaf) (.node 73269 2 .leaf .leaf)) (.node 73277 1 (.node 73275 1 .leaf .leaf) .leaf)) (.node 73353 1 (.node 73287 1 (.node 73283 1 .leaf .leaf) (.node 73351 2 .leaf .leaf)) (.node 73359 1 (.node 73357 1 .leaf .leaf) .leaf)))))) (.node 75339 10 (.node 73697 1 (.node 73529 1 (.node 73447 1 (.node 73435 1 (.node 73369 1 (.node 73365 1 .leaf .leaf) (.node 73433 2 .leaf .leaf)) (.node 73441 1 (.node 73439 1 .leaf .leaf) (.node 73445 1 .leaf .leaf))) (.node 73521 1 (.node 73515 2 (.node 73451 1 .leaf .leaf) (.node 73517 1 .leaf .leaf)) (.node 73527 1 (.node 73523 1 .leaf .leaf) .leaf))) (.node 73615 1 (.node 73603 1 (.node 73597 2 (.node 73533 1 .leaf .leaf) (.node 73599 1 .leaf .leaf)) (.node 73609 1 (.node 73605 1 .leaf .leaf) (.node 73611 1 .leaf .leaf))) (.node 73687 1 (.node 73681 1 (.node 73679 2 .leaf .leaf) (.node 73685 1 .leaf .leaf)) (.node 73693 1 (.node 73691 1 .leaf .leaf) .leaf)))) (.node 73852 1 (.node 73842 2 (.node 73769 1 (.node 73763 1 (.node 73761 2 .leaf .leaf) (.node 73767 1 .leaf .leaf)) (.node 73775 1 (.node 73773 1 .leaf .leaf) (.node 73779 1 .leaf .leaf))) (.node 73848 1 (.node 73845 1 (.node 73843 2 .leaf .leaf) (.node 73846 1 .leaf .leaf)) (.node 73851 1 (.node 73849 1 .leaf .leaf) .leaf))) (.node 75319 32 (.node 73858 1 (.node 73855 1 (.node 73854 1 .leaf .leaf) (.node 73857 1 .leaf .leaf)) (.node 73861 1 (.node 73860 1 .leaf .leaf) .leaf)) (.node 75331 6 (.node 75325 17 (.node 75321 10 .leaf .leaf) (.node 75327 9 .leaf .leaf)) (.node 75337 12 (.node 75333 8 .leaf .leaf) .leaf))))) (.node 75893 3 (.node 75567 2 (.node 75407 9 (.node 75355 5 (.node 75345 5 (.node 75343 8 .leaf .leaf) (.node 75351 1 .leaf .leaf)) (.node 75401 13 (.node 75357 5 .leaf .leaf) (.node 75403 5 .leaf .leaf))) (.node 75489 2 (.node 75483 5 (.node 75409 3 .leaf .leaf) (.node 75485 4 .leaf .leaf)) (.node 75565 4 (.node 75491 1 .leaf .leaf) .leaf))) (.node 75731 2 (.node 75649 2 (.node 75573 1 (.node 75571 1 .leaf .leaf) (.node 75647 3 .leaf .leaf)) (.node 75655 1 (.node 75653 1 .leaf .leaf) (.node 75729 3 .leaf .leaf))) (.node 75813 2 (.node 75737 1 (.node 75735 1 .leaf .leaf) (.node 75811 3 .leaf .leaf)) (.node 75819 1 (.node 75817 1 .leaf .leaf) .leaf)))) (.node 76147 1 (.node 76057 3 (.node 75975 3 (.node 75899 1 (.node 75895 2 .leaf .leaf) (.node 75901 1 .leaf .leaf)) (.node 75981 1 (.node 75977 2 .leaf .leaf) (.node 75983 1 .leaf .leaf))) (.node 76139 3 (.node 76063 1 (.node 76059 2 .leaf .leaf) (.node 76065 1 .leaf .leaf)) (.node 76145 1 (.node 76141 2 .leaf .leaf) .leaf))) (.node 76309 1 (.node 76229 1 (.node 76223 2 (.node 76221 3 .leaf .leaf) (.node 76227 1 .leaf .leaf)) (.node 76305 2 (.node 76303 3 .leaf .leaf) .leaf)) (.node 76391 1 (.node 76385 3 (.node 76311 1 .leaf .leaf) (.node 76387 2 .leaf .leaf)) (.node 76467 3 (.node 76393 1 .leaf .leaf) .leaf))))))) (.node 81395 2 (.node 79506 2 (.node 77044 1 (.node 76716 4 (.node 76631 3 (.node 76551 2 (.node 76475 1 (.node 76473 1 .leaf .leaf) (.node 76549 3 .leaf .leaf)) (.node 76557 1 (.node 76555 1 .leaf .leaf) (.node 76630 3 .leaf .leaf))) (.node 76637 1 (.node 76634 2 (.node 76633 2 .leaf .leaf) (.node 76636 1 .leaf .leaf)) (.node 76712 12 (.node 76639 1 .leaf .leaf) .leaf))) (.node 76794 9 (.node 76730 1 (.node 76722 2 (.node 76718 9 .leaf .leaf) (.node 76724 2 .leaf .leaf)) (.node 76742 1 (.node 76740 1 .leaf .leaf) (.node 76748 1 .leaf .leaf))) (.node 76958 1 (.node 76876 2 (.node 76798 4 .leaf .leaf) (.node 76880 1 .leaf .leaf)) (.node 77040 1 (.node 76962 1 .leaf .leaf) .leaf)))) (.node 77696 1 (.node 77372 1 (.node 77208 1 (.node 77126 1 (.node 77122 1 .leaf .leaf) (.node 77204 1 .leaf .leaf)) (.node 77290 1 (.node 77286 1 .leaf .leaf) (.node 77368 1 .leaf .leaf))) (.node 77536 1 (.node 77454 1 (.node 77450 1 .leaf .leaf) (.node 77532 1 .leaf .leaf)) (.node 77618 1 (.node 77614 1 .leaf .leaf) .leaf))) (.node 77946 1 (.node 77860 1 (.node 77778 1 (.node 77700 1 .leaf .leaf) (.node 77782 1 .leaf .leaf)) (.node 77942 1 (.node 77864 1 .leaf .leaf) .leaf)) (.node 78028 1 (.node 78025 1 (.node 78024 1 .leaf .leaf) (.node 78027 1 .leaf .leaf)) (.node 79504 3 (.node 79500 17 .leaf .leaf) .leaf))))) (.node 81065 3 (.node 80921 2 (.node 80901 12 (.node 79582 2 (.node 79518 1 (.node 79510 1 .leaf .leaf) (.node 79536 1 .leaf .leaf)) (.node 80895 19 (.node 79586 3 .leaf .leaf) (.node 80897 13 .leaf .leaf))) (.node 80913 8 (.node 80907 6 (.node 80903 12 .leaf .leaf) (.node 80909 4 .leaf .leaf)) (.node 80919 2 (.node 80915 3 .leaf .leaf) .leaf))) (.node 80985 4 (.node 80933 2 (.node 80927 5 (.node 80925 8 .leaf .leaf) (.node 80931 2 .leaf .leaf)) (.node 80979 11 (.node 80977 6 .leaf .leaf) (.node 80983 4 .leaf .leaf))) (.node 81007 1 (.node 80991 3 (.node 80989 2 .leaf .leaf) (.node 80995 2 .leaf .leaf)) (.node 81061 2 (.node 81059 5 .leaf .leaf) .leaf)))) (.node 81231 2 (.node 81149 2 (.node 81077 1 (.node 81071 1 (.node 81067 2 .leaf .leaf) (.node 81073 1 .leaf .leaf)) (.node 81143 3 (.node 81141 2 .leaf .leaf) (.node 81147 2 .leaf .leaf))) (.node 81223 2 (.node 81155 1 (.node 81153 1 .leaf .leaf) (.node 81159 1 .leaf .leaf)) (.node 81229 2 (.node 81225 2 .leaf .leaf) .leaf))) (.node 81313 2 (.node 81305 2 (.node 81237 1 (.node 81235 1 .leaf .leaf) (.node 81241 1 .leaf .leaf)) (.node 81311 2 (.node 81307 2 .leaf .leaf) .leaf)) (.node 81387 2 (.node 81319 1 (.node 81317 1 .leaf .leaf) (.node 81323 1 .leaf .leaf)) (.node 81393 2 (.node 81389 2 .leaf .leaf) .leaf)))))) (.node 82061 1 (.node 81729 1 (.node 81563 1 (.node 81481 1 (.node 81469 2 (.node 81401 1 (.node 81399 1 .leaf .leaf) (.node 81405 1 .leaf .leaf)) (.node 81475 2 (.node 81471 2 .leaf .leaf) (.node 81477 2 .leaf .leaf))) (.node 81553 2 (.node 81487 1 (.node 81483 1 .leaf .leaf) (.node 81551 2 .leaf .leaf)) (.node 81559 2 (.node 81557 2 .leaf .leaf) .leaf))) (.node 81647 1 (.node 81635 2 (.node 81569 1 (.node 81565 1 .leaf .leaf) (.node 81633 2 .leaf .leaf)) (.node 81641 2 (.node 81639 2 .leaf .leaf) (.node 81645 1 .leaf .leaf))) (.node 81721 2 (.node 81715 2 (.node 81651 1 .leaf .leaf) (.node 81717 2 .leaf .leaf)) (.node 81727 1 (.node 81723 2 .leaf .leaf) .leaf)))) (.node 81897 1 (.node 81815 1 (.node 81803 2 (.node 81797 2 (.node 81733 1 .leaf .leaf) (.node 81799 2 .leaf .leaf)) (.node 81809 1 (.node 81805 2 .leaf .leaf) (.node 81811 1 .leaf .leaf))) (.node 81887 2 (.node 81881 2 (.node 81879 2 .leaf .leaf) (.node 81885 2 .leaf .leaf)) (.node 81893 1 (.node 81891 1 .leaf .leaf) .leaf))) (.node 81979 1 (.node 81969 2 (.node 81963 2 (.node 81961 2 .leaf .leaf) (.node 81967 2 .leaf .leaf)) (.node 81975 1 (.node 81973 1 .leaf .leaf) .leaf)) (.node 82051 2 (.node 82045 2 (.node 82043 2 .leaf .leaf) (.node 82049 2 .leaf .leaf)) (.node 82057 1 (.node 82055 1 .leaf .leaf) .leaf))))) (.node 83707 1 (.node 82216 1 (.node 82206 3 (.node 82133 2 (.node 82127 2 (.node 82125 2 .leaf .leaf) (.node 82131 2 .leaf .leaf)) (.node 82139 1 (.node 82137 1 .leaf .leaf) (.node 82143 1 .leaf .leaf))) (.node 82212 2 (.node 82209 2 (.node 82207 2 .leaf .leaf) (.node 82210 2 .leaf .leaf)) (.node 82215 2 (.node 82213 2 .leaf .leaf) .leaf))) (.node 83685 4 (.node 82222 1 (.node 82219 1 (.node 82218 1 .leaf .leaf) (.node 82221 1 .leaf .leaf)) (.node 82225 1 (.node 82224 1 .leaf .leaf) (.node 83683 7 .leaf .leaf))) (.node 83697 1 (.node 83691 1 (.node 83689 2 .leaf .leaf) (.node 83695 3 .leaf .leaf)) (.node 83703 1 (.node 83701 3 .leaf .leaf) .leaf)))) (.node 83931 1 (.node 83777 1 (.node 83765 12 (.node 83719 1 (.node 83709 1 .leaf .leaf) (.node 83721 1 .leaf .leaf)) (.node 83771 1 (.node 83767 2 .leaf .leaf) (.node 83773 1 .leaf .leaf))) (.node 83853 1 (.node 83847 1 (.node 83795 2 .leaf .leaf) (.node 83849 1 .leaf .leaf)) (.node 83929 1 (.node 83855 1 .leaf .leaf) .leaf))) (.node 84093 1 (.node 84013 1 (.node 83937 1 (.node 83935 1 .leaf .leaf) (.node 84011 1 .leaf .leaf)) (.node 84019 1 (.node 84017 1 .leaf .leaf) .leaf)) (.node 84175 1 (.node 84099 1 (.node 84095 1 .leaf .leaf) (.node 84101 1 .leaf .leaf)) (.node 84181 1 (.node 84177 1 .leaf .leaf) .leaf))))))))
private def tnaf4Tree_R_R_L : RankBst := (.node 89182 1 (.node 85830 1 (.node 85168 11 (.node 84833 1 (.node 84509 1 (.node 84347 1 (.node 84265 1 (.node 84259 1 (.node 84257 1 .leaf .leaf) (.node 84263 1 .leaf .leaf)) (.node 84341 1 (.node 84339 1 .leaf .leaf) (.node 84345 1 .leaf .leaf))) (.node 84429 1 (.node 84423 1 (.node 84421 1 .leaf .leaf) (.node 84427 1 .leaf .leaf)) (.node 84505 1 (.node 84503 1 .leaf .leaf) .leaf))) (.node 84673 1 (.node 84591 1 (.node 84585 1 (.node 84511 1 .leaf .leaf) (.node 84587 1 .leaf .leaf)) (.node 84667 1 (.node 84593 1 .leaf .leaf) (.node 84669 1 .leaf .leaf))) (.node 84755 1 (.node 84749 1 (.node 84675 1 .leaf .leaf) (.node 84751 1 .leaf .leaf)) (.node 84831 1 (.node 84757 1 .leaf .leaf) .leaf)))) (.node 85080 41 (.node 84995 1 (.node 84915 1 (.node 84839 1 (.node 84837 1 .leaf .leaf) (.node 84913 1 .leaf .leaf)) (.node 84921 1 (.node 84919 1 .leaf .leaf) (.node 84994 1 .leaf .leaf))) (.node 85001 1 (.node 84998 1 (.node 84997 1 .leaf .leaf) (.node 85000 1 .leaf .leaf)) (.node 85076 21 (.node 85003 1 .leaf .leaf) .leaf))) (.node 85104 18 (.node 85092 15 (.node 85086 48 (.node 85082 15 .leaf .leaf) (.node 85088 8 .leaf .leaf)) (.node 85098 6 (.node 85094 7 .leaf .leaf) (.node 85100 4 .leaf .leaf))) (.node 85158 33 (.node 85110 9 (.node 85106 3 .leaf .leaf) (.node 85112 3 .leaf .leaf)) (.node 85164 7 (.node 85162 10 .leaf .leaf) .leaf))))) (.node 85498 1 (.node 85332 1 (.node 85250 1 (.node 85194 2 (.node 85174 2 (.node 85170 9 .leaf .leaf) (.node 85176 6 .leaf .leaf)) (.node 85244 4 (.node 85240 14 .leaf .leaf) (.node 85246 1 .leaf .leaf))) (.node 85322 6 (.node 85256 1 (.node 85252 1 .leaf .leaf) (.node 85258 1 .leaf .leaf)) (.node 85328 1 (.node 85326 2 .leaf .leaf) .leaf))) (.node 85416 1 (.node 85404 5 (.node 85338 1 (.node 85334 1 .leaf .leaf) (.node 85340 1 .leaf .leaf)) (.node 85410 1 (.node 85408 2 .leaf .leaf) (.node 85414 1 .leaf .leaf))) (.node 85490 2 (.node 85422 1 (.node 85420 1 .leaf .leaf) (.node 85486 4 .leaf .leaf)) (.node 85496 1 (.node 85492 1 .leaf .leaf) .leaf)))) (.node 85666 1 (.node 85584 1 (.node 85572 2 (.node 85504 1 (.node 85502 1 .leaf .leaf) (.node 85568 4 .leaf .leaf)) (.node 85578 1 (.node 85574 1 .leaf .leaf) (.node 85580 1 .leaf .leaf))) (.node 85656 1 (.node 85650 4 (.node 85586 1 .leaf .leaf) (.node 85654 2 .leaf .leaf)) (.node 85662 1 (.node 85660 1 .leaf .leaf) .leaf))) (.node 85748 1 (.node 85738 1 (.node 85732 4 (.node 85668 1 .leaf .leaf) (.node 85736 2 .leaf .leaf)) (.node 85744 1 (.node 85742 1 .leaf .leaf) .leaf)) (.node 85820 1 (.node 85814 4 (.node 85750 1 .leaf .leaf) (.node 85818 2 .leaf .leaf)) (.node 85826 1 (.node 85824 1 .leaf .leaf) .leaf)))))) (.node 87868 15 (.node 86224 4 (.node 85996 1 (.node 85914 1 (.node 85902 1 (.node 85896 4 (.node 85832 1 .leaf .leaf) (.node 85900 2 .leaf .leaf)) (.node 85908 1 (.node 85906 1 .leaf .leaf) (.node 85912 1 .leaf .leaf))) (.node 85988 1 (.node 85982 2 (.node 85978 4 .leaf .leaf) (.node 85984 1 .leaf .leaf)) (.node 85994 1 (.node 85990 1 .leaf .leaf) .leaf))) (.node 86142 4 (.node 86070 1 (.node 86064 2 (.node 86060 4 .leaf .leaf) (.node 86066 1 .leaf .leaf)) (.node 86076 1 (.node 86072 1 .leaf .leaf) (.node 86078 1 .leaf .leaf))) (.node 86154 1 (.node 86148 1 (.node 86146 2 .leaf .leaf) (.node 86152 1 .leaf .leaf)) (.node 86160 1 (.node 86158 1 .leaf .leaf) .leaf)))) (.node 86389 3 (.node 86310 2 (.node 86236 1 (.node 86230 1 (.node 86228 2 .leaf .leaf) (.node 86234 1 .leaf .leaf)) (.node 86242 1 (.node 86240 1 .leaf .leaf) (.node 86306 4 .leaf .leaf))) (.node 86322 1 (.node 86316 1 (.node 86312 1 .leaf .leaf) (.node 86318 1 .leaf .leaf)) (.node 86388 4 (.node 86324 1 .leaf .leaf) .leaf))) (.node 86400 1 (.node 86395 1 (.node 86392 2 (.node 86391 2 .leaf .leaf) (.node 86394 1 .leaf .leaf)) (.node 86398 1 (.node 86397 1 .leaf .leaf) .leaf)) (.node 86406 1 (.node 86403 1 (.node 86401 1 .leaf .leaf) (.node 86404 1 .leaf .leaf)) (.node 87864 29 (.node 86407 1 .leaf .leaf) .leaf))))) (.node 88444 1 (.node 88034 2 (.node 87892 3 (.node 87880 7 (.node 87874 7 (.node 87870 8 .leaf .leaf) (.node 87876 9 .leaf .leaf)) (.node 87886 4 (.node 87882 7 .leaf .leaf) (.node 87888 8 .leaf .leaf))) (.node 87952 3 (.node 87946 6 (.node 87894 3 .leaf .leaf) (.node 87950 4 .leaf .leaf)) (.node 88032 3 (.node 88028 4 .leaf .leaf) .leaf))) (.node 88278 2 (.node 88192 3 (.node 88114 2 (.node 88110 3 .leaf .leaf) (.node 88116 1 .leaf .leaf)) (.node 88198 1 (.node 88196 2 .leaf .leaf) (.node 88274 3 .leaf .leaf))) (.node 88362 1 (.node 88356 3 (.node 88280 1 .leaf .leaf) (.node 88360 2 .leaf .leaf)) (.node 88442 2 (.node 88438 3 .leaf .leaf) .leaf)))) (.node 88854 1 (.node 88688 2 (.node 88602 3 (.node 88524 2 (.node 88520 3 .leaf .leaf) (.node 88526 1 .leaf .leaf)) (.node 88608 1 (.node 88606 2 .leaf .leaf) (.node 88684 3 .leaf .leaf))) (.node 88772 1 (.node 88766 3 (.node 88690 1 .leaf .leaf) (.node 88770 2 .leaf .leaf)) (.node 88852 2 (.node 88848 3 .leaf .leaf) .leaf))) (.node 89094 3 (.node 89012 3 (.node 88934 2 (.node 88930 3 .leaf .leaf) (.node 88936 1 .leaf .leaf)) (.node 89018 1 (.node 89016 2 .leaf .leaf) .leaf)) (.node 89177 2 (.node 89100 1 (.node 89098 2 .leaf .leaf) (.node 89176 3 .leaf .leaf)) (.node 89180 2 (.node 89179 2 .leaf .leaf) .leaf))))))) (.node 94440 1 (.node 93774 2 (.node 93458 14 (.node 89437 2 (.node 89277 2 (.node 89261 1 (.node 89185 1 (.node 89183 1 .leaf .leaf) (.node 89259 3 .leaf .leaf)) (.node 89267 1 (.node 89265 1 .leaf .leaf) (.node 89271 1 .leaf .leaf))) (.node 89343 1 (.node 89295 1 (.node 89285 1 .leaf .leaf) (.node 89341 1 .leaf .leaf)) (.node 89367 1 (.node 89349 1 .leaf .leaf) .leaf))) (.node 92213 1 (.node 92065 1 (.node 92049 1 (.node 92047 2 .leaf .leaf) (.node 92061 1 .leaf .leaf)) (.node 92131 1 (.node 92129 3 .leaf .leaf) (.node 92137 1 .leaf .leaf))) (.node 93450 22 (.node 93444 10 (.node 93440 24 .leaf .leaf) (.node 93446 35 .leaf .leaf)) (.node 93456 15 (.node 93452 45 .leaf .leaf) .leaf)))) (.node 93608 5 (.node 93526 13 (.node 93470 7 (.node 93464 50 (.node 93462 5 .leaf .leaf) (.node 93468 5 .leaf .leaf)) (.node 93476 5 (.node 93474 7 .leaf .leaf) (.node 93522 20 .leaf .leaf))) (.node 93538 6 (.node 93532 4 (.node 93528 7 .leaf .leaf) (.node 93534 3 .leaf .leaf)) (.node 93604 7 (.node 93540 3 .leaf .leaf) .leaf))) (.node 93692 2 (.node 93620 1 (.node 93614 1 (.node 93610 3 .leaf .leaf) (.node 93616 1 .leaf .leaf)) (.node 93686 6 (.node 93622 1 .leaf .leaf) (.node 93690 3 .leaf .leaf))) (.node 93704 1 (.node 93698 1 (.node 93696 1 .leaf .leaf) (.node 93702 1 .leaf .leaf)) (.node 93772 3 (.node 93768 3 .leaf .leaf) .leaf))))) (.node 94108 1 (.node 93942 1 (.node 93860 1 (.node 93786 1 (.node 93780 1 (.node 93778 1 .leaf .leaf) (.node 93784 1 .leaf .leaf)) (.node 93854 3 (.node 93850 3 .leaf .leaf) (.node 93856 2 .leaf .leaf))) (.node 93932 3 (.node 93866 1 (.node 93862 1 .leaf .leaf) (.node 93868 1 .leaf .leaf)) (.node 93938 2 (.node 93936 3 .leaf .leaf) .leaf))) (.node 94026 1 (.node 94014 3 (.node 93948 1 (.node 93944 1 .leaf .leaf) (.node 93950 1 .leaf .leaf)) (.node 94020 2 (.node 94018 3 .leaf .leaf) (.node 94024 1 .leaf .leaf))) (.node 94100 3 (.node 94032 1 (.node 94030 1 .leaf .leaf) (.node 94096 3 .leaf .leaf)) (.node 94106 1 (.node 94102 2 .leaf .leaf) .leaf)))) (.node 94276 1 (.node 94194 1 (.node 94182 3 (.node 94114 1 (.node 94112 1 .leaf .leaf) (.node 94178 3 .leaf .leaf)) (.node 94188 1 (.node 94184 2 .leaf .leaf) (.node 94190 1 .leaf .leaf))) (.node 94266 2 (.node 94260 3 (.node 94196 1 .leaf .leaf) (.node 94264 3 .leaf .leaf)) (.node 94272 1 (.node 94270 1 .leaf .leaf) .leaf))) (.node 94358 1 (.node 94348 2 (.node 94342 3 (.node 94278 1 .leaf .leaf) (.node 94346 3 .leaf .leaf)) (.node 94354 1 (.node 94352 1 .leaf .leaf) .leaf)) (.node 94430 2 (.node 94424 3 (.node 94360 1 .leaf .leaf) (.node 94428 3 .leaf .leaf)) (.node 94436 1 (.node 94434 1 .leaf .leaf) .leaf)))))) (.node 96480 1 (.node 94762 1 (.node 94606 1 (.node 94524 1 (.node 94512 2 (.node 94506 3 (.node 94442 1 .leaf .leaf) (.node 94510 3 .leaf .leaf)) (.node 94518 1 (.node 94516 1 .leaf .leaf) (.node 94522 1 .leaf .leaf))) (.node 94598 1 (.node 94592 3 (.node 94588 3 .leaf .leaf) (.node 94594 2 .leaf .leaf)) (.node 94604 1 (.node 94600 1 .leaf .leaf) .leaf))) (.node 94752 3 (.node 94680 1 (.node 94674 3 (.node 94670 3 .leaf .leaf) (.node 94676 2 .leaf .leaf)) (.node 94686 1 (.node 94682 1 .leaf .leaf) (.node 94688 1 .leaf .leaf))) (.node 94758 2 (.node 94755 3 (.node 94753 3 .leaf .leaf) (.node 94756 3 .leaf .leaf)) (.node 94761 2 (.node 94759 2 .leaf .leaf) .leaf)))) (.node 96252 3 (.node 96232 53 (.node 94768 1 (.node 94765 1 (.node 94764 1 .leaf .leaf) (.node 94767 1 .leaf .leaf)) (.node 94771 1 (.node 94770 1 .leaf .leaf) (.node 96228 12 .leaf .leaf))) (.node 96244 2 (.node 96238 14 (.node 96234 3 .leaf .leaf) (.node 96240 4 .leaf .leaf)) (.node 96250 1 (.node 96246 2 .leaf .leaf) .leaf))) (.node 96328 1 (.node 96310 19 (.node 96258 1 (.node 96256 1 .leaf .leaf) (.node 96262 1 .leaf .leaf)) (.node 96316 6 (.node 96314 5 .leaf .leaf) .leaf)) (.node 96398 1 (.node 96392 5 (.node 96346 1 .leaf .leaf) (.node 96396 2 .leaf .leaf)) (.node 96478 1 (.node 96474 1 .leaf .leaf) .leaf))))) (.node 97300 1 (.node 96890 1 (.node 96724 1 (.node 96638 1 (.node 96560 1 (.node 96556 1 .leaf .leaf) (.node 96562 1 .leaf .leaf)) (.node 96644 1 (.node 96642 1 .leaf .leaf) (.node 96720 1 .leaf .leaf))) (.node 96808 1 (.node 96802 1 (.node 96726 1 .leaf .leaf) (.node 96806 1 .leaf .leaf)) (.node 96888 1 (.node 96884 1 .leaf .leaf) .leaf))) (.node 97134 1 (.node 97048 1 (.node 96970 1 (.node 96966 1 .leaf .leaf) (.node 96972 1 .leaf .leaf)) (.node 97054 1 (.node 97052 1 .leaf .leaf) (.node 97130 1 .leaf .leaf))) (.node 97218 1 (.node 97212 1 (.node 97136 1 .leaf .leaf) (.node 97216 1 .leaf .leaf)) (.node 97298 1 (.node 97294 1 .leaf .leaf) .leaf)))) (.node 97625 5 (.node 97541 1 (.node 97458 1 (.node 97380 1 (.node 97376 1 .leaf .leaf) (.node 97382 1 .leaf .leaf)) (.node 97464 1 (.node 97462 1 .leaf .leaf) (.node 97540 1 .leaf .leaf))) (.node 97547 1 (.node 97544 1 (.node 97543 1 .leaf .leaf) (.node 97546 1 .leaf .leaf)) (.node 97623 8 (.node 97549 1 .leaf .leaf) .leaf))) (.node 97647 2 (.node 97637 2 (.node 97631 3 (.node 97629 5 .leaf .leaf) (.node 97635 6 .leaf .leaf)) (.node 97643 2 (.node 97641 3 .leaf .leaf) .leaf)) (.node 97659 2 (.node 97653 3 (.node 97649 2 .leaf .leaf) (.node 97655 2 .leaf .leaf)) (.node 97705 5 (.node 97661 2 .leaf .leaf) .leaf))))))))
private def tnaf4Tree_R_R_R : RankBst := (.node 106727 1 (.node 100411 10 (.node 98373 1 (.node 98039 1 (.node 97871 2 (.node 97789 2 (.node 97719 1 (.node 97713 4 (.node 97711 2 .leaf .leaf) (.node 97717 2 .leaf .leaf)) (.node 97731 1 (.node 97723 2 .leaf .leaf) (.node 97787 3 .leaf .leaf))) (.node 97801 3 (.node 97795 1 (.node 97793 1 .leaf .leaf) (.node 97799 1 .leaf .leaf)) (.node 97869 2 (.node 97805 1 .leaf .leaf) .leaf))) (.node 97957 1 (.node 97883 1 (.node 97877 1 (.node 97875 1 .leaf .leaf) (.node 97881 1 .leaf .leaf)) (.node 97951 2 (.node 97887 1 .leaf .leaf) (.node 97953 2 .leaf .leaf))) (.node 97969 1 (.node 97963 1 (.node 97959 1 .leaf .leaf) (.node 97965 1 .leaf .leaf)) (.node 98035 2 (.node 98033 2 .leaf .leaf) .leaf)))) (.node 98205 1 (.node 98123 1 (.node 98051 1 (.node 98045 1 (.node 98041 1 .leaf .leaf) (.node 98047 1 .leaf .leaf)) (.node 98117 2 (.node 98115 2 .leaf .leaf) (.node 98121 1 .leaf .leaf))) (.node 98197 2 (.node 98129 1 (.node 98127 1 .leaf .leaf) (.node 98133 1 .leaf .leaf)) (.node 98203 1 (.node 98199 2 .leaf .leaf) .leaf))) (.node 98291 1 (.node 98279 2 (.node 98211 1 (.node 98209 1 .leaf .leaf) (.node 98215 1 .leaf .leaf)) (.node 98285 1 (.node 98281 2 .leaf .leaf) (.node 98287 1 .leaf .leaf))) (.node 98363 2 (.node 98297 1 (.node 98293 1 .leaf .leaf) (.node 98361 2 .leaf .leaf)) (.node 98369 1 (.node 98367 1 .leaf .leaf) .leaf))))) (.node 98707 1 (.node 98539 1 (.node 98457 1 (.node 98445 2 (.node 98379 1 (.node 98375 1 .leaf .leaf) (.node 98443 2 .leaf .leaf)) (.node 98451 1 (.node 98449 1 .leaf .leaf) (.node 98455 1 .leaf .leaf))) (.node 98531 1 (.node 98525 2 (.node 98461 1 .leaf .leaf) (.node 98527 2 .leaf .leaf)) (.node 98537 1 (.node 98533 1 .leaf .leaf) .leaf))) (.node 98625 1 (.node 98613 1 (.node 98607 2 (.node 98543 1 .leaf .leaf) (.node 98609 2 .leaf .leaf)) (.node 98619 1 (.node 98615 1 .leaf .leaf) (.node 98621 1 .leaf .leaf))) (.node 98697 1 (.node 98691 2 (.node 98689 2 .leaf .leaf) (.node 98695 1 .leaf .leaf)) (.node 98703 1 (.node 98701 1 .leaf .leaf) .leaf)))) (.node 98934 2 (.node 98853 2 (.node 98779 1 (.node 98773 2 (.node 98771 2 .leaf .leaf) (.node 98777 1 .leaf .leaf)) (.node 98785 1 (.node 98783 1 .leaf .leaf) (.node 98789 1 .leaf .leaf))) (.node 98865 1 (.node 98859 1 (.node 98855 2 .leaf .leaf) (.node 98861 1 .leaf .leaf)) (.node 98871 1 (.node 98867 1 .leaf .leaf) .leaf))) (.node 98944 1 (.node 98940 1 (.node 98937 2 (.node 98935 2 .leaf .leaf) (.node 98938 2 .leaf .leaf)) (.node 98943 1 (.node 98941 1 .leaf .leaf) .leaf)) (.node 98950 1 (.node 98947 1 (.node 98946 1 .leaf .leaf) (.node 98949 1 .leaf .leaf)) (.node 98953 1 (.node 98952 1 .leaf .leaf) .leaf)))))) (.node 106025 2 (.node 101886 3 (.node 100501 2 (.node 100435 1 (.node 100423 2 (.node 100417 3 (.node 100413 4 .leaf .leaf) (.node 100419 2 .leaf .leaf)) (.node 100429 2 (.node 100425 1 .leaf .leaf) (.node 100431 1 .leaf .leaf))) (.node 100493 4 (.node 100447 1 (.node 100437 1 .leaf .leaf) (.node 100449 2 .leaf .leaf)) (.node 100499 2 (.node 100495 1 .leaf .leaf) .leaf))) (.node 101810 2 (.node 100529 1 (.node 100511 1 (.node 100505 1 .leaf .leaf) (.node 100517 2 .leaf .leaf)) (.node 101804 9 (.node 100575 2 .leaf .leaf) (.node 101808 3 .leaf .leaf))) (.node 101832 3 (.node 101816 2 (.node 101814 3 .leaf .leaf) (.node 101822 1 .leaf .leaf)) (.node 101838 2 (.node 101834 1 .leaf .leaf) .leaf)))) (.node 104710 1 (.node 104598 1 (.node 101922 1 (.node 101898 1 (.node 101892 1 .leaf .leaf) (.node 101904 1 .leaf .leaf)) (.node 104592 5 (.node 101968 2 .leaf .leaf) (.node 104596 2 .leaf .leaf))) (.node 104674 2 (.node 104608 1 (.node 104604 1 .leaf .leaf) (.node 104626 2 .leaf .leaf)) (.node 104692 1 (.node 104680 1 .leaf .leaf) .leaf))) (.node 106005 3 (.node 105995 3 (.node 105989 3 (.node 105987 17 .leaf .leaf) (.node 105993 3 .leaf .leaf)) (.node 106001 3 (.node 105999 2 .leaf .leaf) .leaf)) (.node 106017 1 (.node 106011 1 (.node 106007 2 .leaf .leaf) (.node 106013 2 .leaf .leaf)) (.node 106023 1 (.node 106019 1 .leaf .leaf) .leaf))))) (.node 106397 1 (.node 106169 1 (.node 106093 1 (.node 106077 3 (.node 106071 2 (.node 106069 2 .leaf .leaf) (.node 106075 1 .leaf .leaf)) (.node 106083 1 (.node 106081 2 .leaf .leaf) (.node 106087 1 .leaf .leaf))) (.node 106159 1 (.node 106153 1 (.node 106151 2 .leaf .leaf) (.node 106157 1 .leaf .leaf)) (.node 106165 1 (.node 106163 2 .leaf .leaf) .leaf))) (.node 106315 1 (.node 106241 1 (.node 106235 1 (.node 106233 1 .leaf .leaf) (.node 106239 3 .leaf .leaf)) (.node 106247 1 (.node 106245 1 .leaf .leaf) (.node 106251 1 .leaf .leaf))) (.node 106327 1 (.node 106321 1 (.node 106317 1 .leaf .leaf) (.node 106323 1 .leaf .leaf)) (.node 106333 1 (.node 106329 1 .leaf .leaf) .leaf)))) (.node 106563 1 (.node 106481 1 (.node 106409 1 (.node 106403 1 (.node 106399 1 .leaf .leaf) (.node 106405 1 .leaf .leaf)) (.node 106415 1 (.node 106411 1 .leaf .leaf) (.node 106479 1 .leaf .leaf))) (.node 106493 1 (.node 106487 1 (.node 106485 1 .leaf .leaf) (.node 106491 1 .leaf .leaf)) (.node 106561 1 (.node 106497 1 .leaf .leaf) .leaf))) (.node 106645 1 (.node 106575 1 (.node 106569 1 (.node 106567 1 .leaf .leaf) (.node 106573 1 .leaf .leaf)) (.node 106643 1 (.node 106579 1 .leaf .leaf) .leaf)) (.node 106657 1 (.node 106651 1 (.node 106649 1 .leaf .leaf) (.node 106655 1 .leaf .leaf)) (.node 106725 1 (.node 106661 1 .leaf .leaf) .leaf))))))) (.node 110496 1 (.node 107314 1 (.node 107061 1 (.node 106895 1 (.node 106813 1 (.node 106739 1 (.node 106733 1 (.node 106731 1 .leaf .leaf) (.node 106737 1 .leaf .leaf)) (.node 106807 1 (.node 106743 1 .leaf .leaf) (.node 106809 1 .leaf .leaf))) (.node 106825 1 (.node 106819 1 (.node 106815 1 .leaf .leaf) (.node 106821 1 .leaf .leaf)) (.node 106891 1 (.node 106889 1 .leaf .leaf) .leaf))) (.node 106979 1 (.node 106907 1 (.node 106901 1 (.node 106897 1 .leaf .leaf) (.node 106903 1 .leaf .leaf)) (.node 106973 1 (.node 106971 1 .leaf .leaf) (.node 106977 1 .leaf .leaf))) (.node 107053 1 (.node 106985 1 (.node 106983 1 .leaf .leaf) (.node 106989 1 .leaf .leaf)) (.node 107059 1 (.node 107055 1 .leaf .leaf) .leaf)))) (.node 107229 1 (.node 107147 1 (.node 107135 1 (.node 107067 1 (.node 107065 1 .leaf .leaf) (.node 107071 1 .leaf .leaf)) (.node 107141 1 (.node 107137 1 .leaf .leaf) (.node 107143 1 .leaf .leaf))) (.node 107219 1 (.node 107153 1 (.node 107149 1 .leaf .leaf) (.node 107217 1 .leaf .leaf)) (.node 107225 1 (.node 107223 1 .leaf .leaf) .leaf))) (.node 107304 1 (.node 107299 1 (.node 107235 1 (.node 107231 1 .leaf .leaf) (.node 107298 1 .leaf .leaf)) (.node 107302 1 (.node 107301 1 .leaf .leaf) .leaf)) (.node 107310 1 (.node 107307 1 (.node 107305 1 .leaf .leaf) (.node 107308 1 .leaf .leaf)) (.node 107313 1 (.node 107311 1 .leaf .leaf) .leaf))))) (.node 110186 2 (.node 108857 6 (.node 108789 20 (.node 108777 18 (.node 107317 1 (.node 107316 1 .leaf .leaf) (.node 108775 7 .leaf .leaf)) (.node 108783 4 (.node 108781 8 .leaf .leaf) (.node 108787 8 .leaf .leaf))) (.node 108801 5 (.node 108795 6 (.node 108793 4 .leaf .leaf) (.node 108799 1 .leaf .leaf)) (.node 108813 3 (.node 108811 1 .leaf .leaf) .leaf))) (.node 108939 4 (.node 108869 2 (.node 108863 1 (.node 108859 4 .leaf .leaf) (.node 108865 2 .leaf .leaf)) (.node 108881 1 (.node 108875 1 .leaf .leaf) (.node 108893 1 .leaf .leaf))) (.node 110178 4 (.node 110172 11 (.node 110168 18 .leaf .leaf) (.node 110174 11 .leaf .leaf)) (.node 110184 1 (.node 110180 7 .leaf .leaf) .leaf)))) (.node 110332 5 (.node 110254 1 (.node 110198 1 (.node 110192 1 (.node 110190 2 .leaf .leaf) (.node 110196 2 .leaf .leaf)) (.node 110204 1 (.node 110202 2 .leaf .leaf) (.node 110250 15 .leaf .leaf))) (.node 110266 1 (.node 110260 1 (.node 110256 7 .leaf .leaf) (.node 110262 1 .leaf .leaf)) (.node 110286 2 (.node 110268 2 .leaf .leaf) .leaf))) (.node 110414 1 (.node 110344 1 (.node 110338 1 (.node 110336 2 .leaf .leaf) (.node 110342 1 .leaf .leaf)) (.node 110350 1 (.node 110348 1 .leaf .leaf) .leaf)) (.node 110426 1 (.node 110420 1 (.node 110418 1 .leaf .leaf) (.node 110424 1 .leaf .leaf)) (.node 110432 1 (.node 110430 1 .leaf .leaf) .leaf)))))) (.node 111162 1 (.node 110830 1 (.node 110664 1 (.node 110582 1 (.node 110508 1 (.node 110502 1 (.node 110500 1 .leaf .leaf) (.node 110506 1 .leaf .leaf)) (.node 110514 1 (.node 110512 1 .leaf .leaf) (.node 110578 1 .leaf .leaf))) (.node 110594 1 (.node 110588 1 (.node 110584 1 .leaf .leaf) (.node 110590 1 .leaf .leaf)) (.node 110660 1 (.node 110596 1 .leaf .leaf) .leaf))) (.node 110748 1 (.node 110676 1 (.node 110670 1 (.node 110666 1 .leaf .leaf) (.node 110672 1 .leaf .leaf)) (.node 110742 1 (.node 110678 1 .leaf .leaf) (.node 110746 1 .leaf .leaf))) (.node 110760 1 (.node 110754 1 (.node 110752 1 .leaf .leaf) (.node 110758 1 .leaf .leaf)) (.node 110828 1 (.node 110824 1 .leaf .leaf) .leaf)))) (.node 110998 1 (.node 110916 1 (.node 110842 1 (.node 110836 1 (.node 110834 1 .leaf .leaf) (.node 110840 1 .leaf .leaf)) (.node 110910 1 (.node 110906 1 .leaf .leaf) (.node 110912 1 .leaf .leaf))) (.node 110988 1 (.node 110922 1 (.node 110918 1 .leaf .leaf) (.node 110924 1 .leaf .leaf)) (.node 110994 1 (.node 110992 1 .leaf .leaf) .leaf))) (.node 111080 1 (.node 111070 1 (.node 111004 1 (.node 111000 1 .leaf .leaf) (.node 111006 1 .leaf .leaf)) (.node 111076 1 (.node 111074 1 .leaf .leaf) .leaf)) (.node 111152 1 (.node 111086 1 (.node 111082 1 .leaf .leaf) (.node 111088 1 .leaf .leaf)) (.node 111158 1 (.node 111156 1 .leaf .leaf) .leaf))))) (.node 111487 1 (.node 111328 1 (.node 111246 1 (.node 111234 1 (.node 111168 1 (.node 111164 1 .leaf .leaf) (.node 111170 1 .leaf .leaf)) (.node 111240 1 (.node 111238 1 .leaf .leaf) (.node 111244 1 .leaf .leaf))) (.node 111320 1 (.node 111252 1 (.node 111250 1 .leaf .leaf) (.node 111316 1 .leaf .leaf)) (.node 111326 1 (.node 111322 1 .leaf .leaf) .leaf))) (.node 111414 1 (.node 111402 1 (.node 111334 1 (.node 111332 1 .leaf .leaf) (.node 111398 1 .leaf .leaf)) (.node 111408 1 (.node 111404 1 .leaf .leaf) (.node 111410 1 .leaf .leaf))) (.node 111483 1 (.node 111480 1 (.node 111416 1 .leaf .leaf) (.node 111481 1 .leaf .leaf)) (.node 111486 1 (.node 111484 1 .leaf .leaf) .leaf)))) (.node 112974 17 (.node 111499 1 (.node 111493 1 (.node 111490 1 (.node 111489 1 .leaf .leaf) (.node 111492 1 .leaf .leaf)) (.node 111496 1 (.node 111495 1 .leaf .leaf) (.node 111498 1 .leaf .leaf))) (.node 112966 14 (.node 112960 36 (.node 112956 26 .leaf .leaf) (.node 112962 6 .leaf .leaf)) (.node 112972 6 (.node 112968 14 .leaf .leaf) .leaf))) (.node 113044 9 (.node 112986 6 (.node 112980 7 (.node 112978 8 .leaf .leaf) (.node 112984 4 .leaf .leaf)) (.node 113042 5 (.node 113038 40 .leaf .leaf) .leaf)) (.node 113066 2 (.node 113054 1 (.node 113048 3 .leaf .leaf) (.node 113060 1 .leaf .leaf)) (.node 113202 3 (.node 113120 5 .leaf .leaf) .leaf))))))))
private def tnaf4Tree_R_L : RankBst := (.node 71552 1 tnaf4Tree_R_L_L tnaf4Tree_R_L_R)
private def tnaf4Tree_R_R : RankBst := (.node 97707 3 tnaf4Tree_R_R_L tnaf4Tree_R_R_R)
private def tnaf4Tree_L : RankBst := (.node 33589 1 tnaf4Tree_L_L tnaf4Tree_L_R)
private def tnaf4Tree_R : RankBst := (.node 84183 1 tnaf4Tree_R_L tnaf4Tree_R_R)
private def tnaf4Tree : RankBst := (.node 58919 2 tnaf4Tree_L tnaf4Tree_R)

-- === 1. `tNAF_2` (`w = 2, W ≤ 3, C = 16, v ≤ 20 = 1,048,576`, `2,885` BST nodes, `max = 20`) ===

private def tnaf2Ups (v : ℕ) : TUpBst × TUpBst :=
  match v with
  | 1 => (tnaf2UpReg1, tnaf2UpTop1)
  | 2 => (tnaf2UpReg2, tnaf2UpTop2)
  | 3 => (tnaf2UpReg3, tnaf2UpTop3)
  | 4 => (tnaf2UpReg4, tnaf2UpTop4)
  | 5 => (tnaf2UpReg5, tnaf2UpTop5)
  | 6 => (tnaf2UpReg6, tnaf2UpTop6)
  | _ => (.leaf, .leaf)

private theorem tnaf2_max_ok : tnaf2Tree.maxLe 20 = true := rfl

private theorem tnaf2_up_1 : tAllUpOkNat 2 3 16 1 tnaf2UpReg1 tnaf2UpTop1 = true := rfl
private theorem tnaf2_up_2 : tAllUpOkNat 2 3 16 2 tnaf2UpReg2 tnaf2UpTop2 = true := rfl
private theorem tnaf2_up_3 : tAllUpOkNat 2 3 16 3 tnaf2UpReg3 tnaf2UpTop3 = true := rfl
private theorem tnaf2_up_4 : tAllUpOkNat 2 3 16 4 tnaf2UpReg4 tnaf2UpTop4 = true := rfl
private theorem tnaf2_up_5 : tAllUpOkNat 2 3 16 5 tnaf2UpReg5 tnaf2UpTop5 = true := rfl
private theorem tnaf2_up_6 : tAllUpOkNat 2 3 16 6 tnaf2UpReg6 tnaf2UpTop6 = true := rfl

private theorem tnaf2_ups_7_13 :
    checkRange 7 13 (fun v => tAllUpOkNat 2 3 16 v .leaf .leaf) = true := rfl

private theorem tnaf2_ups_14_20 :
    checkRange 14 20 (fun v => tAllUpOkNat 2 3 16 v .leaf .leaf) = true := rfl

private theorem checkRange_of_forall {lo hi : ℕ} {p : ℕ → Bool}
    (hp : ∀ x, lo ≤ x → x ≤ hi → p x = true) : checkRange lo hi p = true := by
  unfold checkRange; split_ifs with hlt
  · rfl
  · have haux : ∀ cnt cur, (∀ x, cur ≤ x → x < cur + cnt → p x = true) → checkRangeAux p cnt cur = true := by
      intro cnt; induction cnt with
      | zero => intro _ _; rfl
      | succ cnt ih =>
        intro cur hcur; simp only [checkRangeAux, Bool.and_eq_true]
        exact ⟨hcur cur le_rfl (by omega), ih (cur + 1) (fun x hx1 hx2 => hcur x (by omega) (by omega))⟩
    exact haux _ _ (fun x hx1 hx2 => hp x hx1 (by omega))

private def tnaf2BotStep (e₀ : ℕ) (neg : Bool) (mag g : ℕ) : Bool :=
  let nt := 0 + g
  let pw := 3 ^ nt
  tCheckCop3Dig 2 fun e dneg dmag =>
    let nxt := snAdd neg mag dneg (dmag * pw)
    checkTnafBotNat 2 3 16 20 tnaf2Tree tnaf2Ups (keyTStep 2 16 e₀ g e) (!dneg) nxt.1 nxt.2 nt (1 + 1)

private theorem tnaf2_bot_row_of_slices {e₀ : ℕ} {neg : Bool} {mag : ℕ}
    (h0 : checkTnafBotNat 2 3 16 20 tnaf2Tree tnaf2Ups e₀ (!neg) neg mag 0 1 = true)
    (h1 : checkRange 2 8 (tnaf2BotStep e₀ neg mag) = true)
    (h2 : checkRange 9 15 (tnaf2BotStep e₀ neg mag) = true) :
    checkTnafBotRowNat 2 3 16 20 tnaf2Tree tnaf2Ups e₀ neg mag = true := by
  change (checkTnafBotNat 2 3 16 20 tnaf2Tree tnaf2Ups e₀ (!neg) neg mag 0 1 &&
      checkRange 2 15 (tnaf2BotStep e₀ neg mag)) = true
  rw [h0, Bool.true_and]
  refine checkRange_of_forall fun g hlo hhi => ?_
  by_cases hg1 : g ≤ 8
  · exact checkRange_sound h1 hlo hg1
  · exact checkRange_sound h2 (by omega) hhi

private theorem tnaf2_bot_m4_0 : checkTnafBotNat 2 3 16 20 tnaf2Tree tnaf2Ups 1 false true 4 0 1 = true := rfl
private theorem tnaf2_bot_m4_1 : checkRange 2 8 (tnaf2BotStep 1 true 4) = true := rfl
private theorem tnaf2_bot_m4_2 : checkRange 9 15 (tnaf2BotStep 1 true 4) = true := rfl
private theorem tnaf2_bot_m4 : checkTnafBotRowNat 2 3 16 20 tnaf2Tree tnaf2Ups 1 true 4 = true :=
  tnaf2_bot_row_of_slices tnaf2_bot_m4_0 tnaf2_bot_m4_1 tnaf2_bot_m4_2

private theorem tnaf2_bot_m2_0 : checkTnafBotNat 2 3 16 20 tnaf2Tree tnaf2Ups 3 false true 2 0 1 = true := rfl
private theorem tnaf2_bot_m2_1 : checkRange 2 8 (tnaf2BotStep 3 true 2) = true := rfl
private theorem tnaf2_bot_m2_2 : checkRange 9 15 (tnaf2BotStep 3 true 2) = true := rfl
private theorem tnaf2_bot_m2 : checkTnafBotRowNat 2 3 16 20 tnaf2Tree tnaf2Ups 3 true 2 = true :=
  tnaf2_bot_row_of_slices tnaf2_bot_m2_0 tnaf2_bot_m2_1 tnaf2_bot_m2_2

private theorem tnaf2_bot_m1_0 : checkTnafBotNat 2 3 16 20 tnaf2Tree tnaf2Ups 4 false true 1 0 1 = true := rfl
private theorem tnaf2_bot_m1_1 : checkRange 2 8 (tnaf2BotStep 4 true 1) = true := rfl
private theorem tnaf2_bot_m1_2 : checkRange 9 15 (tnaf2BotStep 4 true 1) = true := rfl
private theorem tnaf2_bot_m1 : checkTnafBotRowNat 2 3 16 20 tnaf2Tree tnaf2Ups 4 true 1 = true :=
  tnaf2_bot_row_of_slices tnaf2_bot_m1_0 tnaf2_bot_m1_1 tnaf2_bot_m1_2

private theorem tnaf2_bot_p1_0 : checkTnafBotNat 2 3 16 20 tnaf2Tree tnaf2Ups 6 true false 1 0 1 = true := rfl
private theorem tnaf2_bot_p1_1 : checkRange 2 8 (tnaf2BotStep 6 false 1) = true := rfl
private theorem tnaf2_bot_p1_2 : checkRange 9 15 (tnaf2BotStep 6 false 1) = true := rfl
private theorem tnaf2_bot_p1 : checkTnafBotRowNat 2 3 16 20 tnaf2Tree tnaf2Ups 6 false 1 = true :=
  tnaf2_bot_row_of_slices tnaf2_bot_p1_0 tnaf2_bot_p1_1 tnaf2_bot_p1_2

private theorem tnaf2_bot_p2_0 : checkTnafBotNat 2 3 16 20 tnaf2Tree tnaf2Ups 7 true false 2 0 1 = true := rfl
private theorem tnaf2_bot_p2_1 : checkRange 2 8 (tnaf2BotStep 7 false 2) = true := rfl
private theorem tnaf2_bot_p2_2 : checkRange 9 15 (tnaf2BotStep 7 false 2) = true := rfl
private theorem tnaf2_bot_p2 : checkTnafBotRowNat 2 3 16 20 tnaf2Tree tnaf2Ups 7 false 2 = true :=
  tnaf2_bot_row_of_slices tnaf2_bot_p2_0 tnaf2_bot_p2_1 tnaf2_bot_p2_2

private theorem tnaf2_bot_p4_0 : checkTnafBotNat 2 3 16 20 tnaf2Tree tnaf2Ups 9 true false 4 0 1 = true := rfl
private theorem tnaf2_bot_p4_1 : checkRange 2 8 (tnaf2BotStep 9 false 4) = true := rfl
private theorem tnaf2_bot_p4_2 : checkRange 9 15 (tnaf2BotStep 9 false 4) = true := rfl
private theorem tnaf2_bot_p4 : checkTnafBotRowNat 2 3 16 20 tnaf2Tree tnaf2Ups 9 false 4 = true :=
  tnaf2_bot_row_of_slices tnaf2_bot_p4_0 tnaf2_bot_p4_1 tnaf2_bot_p4_2

private theorem tnaf2_bots_ok :
    tCheckCop3Dig 2 (checkTnafBotRowNat 2 3 16 20 tnaf2Tree tnaf2Ups) = true := by
  unfold tCheckCop3Dig; dsimp only
  refine checkRange_of_forall fun k hlo hhi => ?_
  match k with
  | 0 => omega
  | 1 => simp [tnaf2_bot_m1, tnaf2_bot_p1]
  | 2 => simp [tnaf2_bot_m2, tnaf2_bot_p2]
  | 3 => rfl
  | 4 => simp [tnaf2_bot_m4, tnaf2_bot_p4]
  | _ + 5 => omega

/-- **`tNAF_2` (`w = 2, W ≤ 3, v ≤ 20 = 1,048,576`, `2,885` BST nodes, `max = 20`) Global All-Orbit Escape**:
NO odd `3x + 1` orbit stays in `{x > 1 : tnafWeight 2 x ≤ 3 ∧ v₂(3x+1) ≤ 20}` for `22` consecutive odd steps! -/
theorem tnaf2_weight_le_three_v_le_twenty_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 22,
      syracuseIter i x = 1 ∨
      (1 ≤ i ∧ 4 ≤ tnafWeight 2 (syracuseIter i x : ℤ)) ∨
      (1 ≤ i ∧ 21 ≤ syracuseVal (syracuseIter i x)) := by
  refine tnaf_bwd_escape_of_step (w := 2) (C := 16) (W := 3) (Vmax := 20) (M := 20)
    (by decide) (by decide) tnaf2_max_ok ?_ hodd hgt
  refine checkTnafBotNat_sound (by decide) (by decide) (by decide) (by decide) ?_ tnaf2_bots_ok
  intro v hv1 hv20
  match v with
  | 1 => exact tnaf2_up_1
  | 2 => exact tnaf2_up_2
  | 3 => exact tnaf2_up_3
  | 4 => exact tnaf2_up_4
  | 5 => exact tnaf2_up_5
  | 6 => exact tnaf2_up_6
  | v + 7 =>
    dsimp only [tnaf2Ups]
    by_cases h13 : v + 7 ≤ 13
    · exact checkRange_sound tnaf2_ups_7_13 (by omega) h13
    · exact checkRange_sound tnaf2_ups_14_20 (by omega) hv20

theorem tnaf2_all_K_cycle_max_weight_ge_four_or_v_ge_twenty_one {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    (∃ j < K, 4 ≤ tnafWeight 2 (syracuseIter j n₀ : ℤ)) ∨
    (∃ j < K, 21 ≤ syracuseVal (syracuseIter j n₀)) :=
  all_K_cycle_of_tnaf_bwd_escape (w := 2) (W := 3) (Vmax := 20) (M := 20)
    (fun _ h1 h2 => tnaf2_weight_le_three_v_le_twenty_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

-- === 2. `tNAF_3` (`w = 3, W ≤ 2, C = 18, v ≤ 20 = 1,048,576`, `363` BST nodes, `max = 18`) ===

private theorem tnaf3_cert_ok :
    tnaf3Tree.maxLe 18 = true ∧
    tCheckCop3Dig 3 (checkTnafTwoRowNat 3 18 20 tnaf3Tree) = true := ⟨rfl, rfl⟩

/-- **`tNAF_3` (`w = 3, W ≤ 2, v ≤ 20 = 1,048,576`, `363` BST nodes, `max = 18`) Global All-Orbit Escape**! -/
theorem tnaf3_weight_le_two_v_le_twenty_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 20,
      syracuseIter i x = 1 ∨
      (1 ≤ i ∧ 3 ≤ tnafWeight 3 (syracuseIter i x : ℤ)) ∨
      (1 ≤ i ∧ 21 ≤ syracuseVal (syracuseIter i x)) :=
  tnaf_bwd_escape_of_step (w := 3) (C := 18) (W := 2) (Vmax := 20) (M := 18)
    (by decide) (by decide) tnaf3_cert_ok.1
    (checkTnafTwoNat_sound (by decide) (by decide) (by decide) tnaf3_cert_ok.2) hodd hgt

theorem tnaf3_all_K_cycle_max_weight_ge_three_or_v_ge_twenty_one {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    (∃ j < K, 3 ≤ tnafWeight 3 (syracuseIter j n₀ : ℤ)) ∨
    (∃ j < K, 21 ≤ syracuseVal (syracuseIter j n₀)) :=
  all_K_cycle_of_tnaf_bwd_escape (w := 3) (W := 2) (Vmax := 20) (M := 18)
    (fun _ h1 h2 => tnaf3_weight_le_two_v_le_twenty_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

-- === 3. `tNAF_4` (`w = 4, W ≤ 2, C = 20, v ≤ 20 = 1,048,576`, `3,787` BST nodes, `max = 59`, 14 Parallel Row Slices) ===

private theorem tnaf4_max_ok : tnaf4Tree.maxLe 59 = true := rfl

private def tnaf4RowCheck (k : ℕ) : Bool :=
  if k % 3 == 0 then true else
    checkTnafTwoRowNat 4 20 20 tnaf4Tree (41 - k) true k &&
    checkTnafTwoRowNat 4 20 20 tnaf4Tree (41 + k) false k

private theorem tnaf4_rows_0 : checkRange 1 3 tnaf4RowCheck = true := rfl
private theorem tnaf4_rows_1 : checkRange 4 6 tnaf4RowCheck = true := rfl
private theorem tnaf4_rows_2 : checkRange 7 9 tnaf4RowCheck = true := rfl
private theorem tnaf4_rows_3 : checkRange 10 12 tnaf4RowCheck = true := rfl
private theorem tnaf4_rows_4 : checkRange 13 15 tnaf4RowCheck = true := rfl
private theorem tnaf4_rows_5 : checkRange 16 18 tnaf4RowCheck = true := rfl
private theorem tnaf4_rows_6 : checkRange 19 21 tnaf4RowCheck = true := rfl
private theorem tnaf4_rows_7 : checkRange 22 24 tnaf4RowCheck = true := rfl
private theorem tnaf4_rows_8 : checkRange 25 27 tnaf4RowCheck = true := rfl
private theorem tnaf4_rows_9 : checkRange 28 30 tnaf4RowCheck = true := rfl
private theorem tnaf4_rows_10 : checkRange 31 33 tnaf4RowCheck = true := rfl
private theorem tnaf4_rows_11 : checkRange 34 36 tnaf4RowCheck = true := rfl
private theorem tnaf4_rows_12 : checkRange 37 38 tnaf4RowCheck = true := rfl
private theorem tnaf4_rows_13 : checkRange 39 40 tnaf4RowCheck = true := rfl

private theorem tnaf4_rows_ok :
    tCheckCop3Dig 4 (checkTnafTwoRowNat 4 20 20 tnaf4Tree) = true := by
  change checkRange 1 40 tnaf4RowCheck = true
  refine checkRange_of_forall fun k hlo hhi => ?_
  by_cases h0 : k ≤ 3
  · exact checkRange_sound tnaf4_rows_0 (by omega) h0
  · by_cases h1 : k ≤ 6
    · exact checkRange_sound tnaf4_rows_1 (by omega) h1
    · by_cases h2 : k ≤ 9
      · exact checkRange_sound tnaf4_rows_2 (by omega) h2
      · by_cases h3 : k ≤ 12
        · exact checkRange_sound tnaf4_rows_3 (by omega) h3
        · by_cases h4 : k ≤ 15
          · exact checkRange_sound tnaf4_rows_4 (by omega) h4
          · by_cases h5 : k ≤ 18
            · exact checkRange_sound tnaf4_rows_5 (by omega) h5
            · by_cases h6 : k ≤ 21
              · exact checkRange_sound tnaf4_rows_6 (by omega) h6
              · by_cases h7 : k ≤ 24
                · exact checkRange_sound tnaf4_rows_7 (by omega) h7
                · by_cases h8 : k ≤ 27
                  · exact checkRange_sound tnaf4_rows_8 (by omega) h8
                  · by_cases h9 : k ≤ 30
                    · exact checkRange_sound tnaf4_rows_9 (by omega) h9
                    · by_cases h10 : k ≤ 33
                      · exact checkRange_sound tnaf4_rows_10 (by omega) h10
                      · by_cases h11 : k ≤ 36
                        · exact checkRange_sound tnaf4_rows_11 (by omega) h11
                        · by_cases h12 : k ≤ 38
                          · exact checkRange_sound tnaf4_rows_12 (by omega) h12
                          · exact checkRange_sound tnaf4_rows_13 (by omega) (by omega)

/-- **`tNAF_4` (`w = 4, W ≤ 2, v ≤ 20 = 1,048,576`, `3,787` BST nodes, `max = 59`) Global All-Orbit Escape**! -/
theorem tnaf4_weight_le_two_v_le_twenty_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 61,
      syracuseIter i x = 1 ∨
      (1 ≤ i ∧ 3 ≤ tnafWeight 4 (syracuseIter i x : ℤ)) ∨
      (1 ≤ i ∧ 21 ≤ syracuseVal (syracuseIter i x)) :=
  tnaf_bwd_escape_of_step (w := 4) (C := 20) (W := 2) (Vmax := 20) (M := 59)
    (by decide) (by decide) tnaf4_max_ok
    (checkTnafTwoNat_sound (by decide) (by decide) (by decide) tnaf4_rows_ok) hodd hgt

theorem tnaf4_all_K_cycle_max_weight_ge_three_or_v_ge_twenty_one {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    (∃ j < K, 3 ≤ tnafWeight 4 (syracuseIter j n₀ : ℤ)) ∨
    (∃ j < K, 21 ≤ syracuseVal (syracuseIter j n₀)) :=
  all_K_cycle_of_tnaf_bwd_escape (w := 4) (W := 2) (Vmax := 20) (M := 59)
    (fun _ h1 h2 => tnaf4_weight_le_two_v_le_twenty_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

end BackwardTNAFWorldRecords

/-! ## §5. Mandatory Double Brutal Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone -/

section DoubleFalsificationAndCapstone

/-- `3x - 1` Syracuse odd step `stripTwos (3 * n - 1)`. -/
def syracuseMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)

/-- `3x - 1` `2`-adic valuation `twoVal (3 * n - 1)`. -/
def syracuseMinusVal (n : ℕ) : ℕ := twoVal (3 * n - 1)

/-- **Mandatory Falsification 1 (`3x - 1` Sign-Specificity Across ALL THREE `t`-NAF Theorems `w = 2, 3, 4`)**:
BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` satisfy `v_j ∈ {1, 2} ≤ 20`
AND simultaneously satisfy `tnafWeight 2 ≤ 3`, `tnafWeight 3 ≤ 2`, `tnafWeight 4 ≤ 2` (with `{17..91}`
tightly attaining `tNAF_2 = 3`, `tNAF_3 = 2`, `tNAF_4 = 2`!), confirming every one of our three
`3x + 1` backward `t`-NAF strict-DAGs strictly relies on the `+1` sign! -/
theorem falsification_three_x_minus_one_all_three_tnaf_dags_break :
    (syracuseMinusStep 5 = 7 ∧ syracuseMinusStep 7 = 5 ∧
      ([5, 7].all fun n =>
        syracuseMinusVal n ≤ 20 && tnafWeight 2 (n : ℤ) ≤ 3 &&
        tnafWeight 3 (n : ℤ) ≤ 2 && tnafWeight 4 (n : ℤ) ≤ 2) = true) ∧
    (syracuseMinusStep 17 = 25 ∧ syracuseMinusStep 25 = 37 ∧ syracuseMinusStep 37 = 55 ∧
      syracuseMinusStep 55 = 41 ∧ syracuseMinusStep 41 = 61 ∧ syracuseMinusStep 61 = 91 ∧
      syracuseMinusStep 91 = 17 ∧
      ([17, 25, 37, 55, 41, 61, 91].all fun n =>
        syracuseMinusVal n ≤ 20 && tnafWeight 2 (n : ℤ) ≤ 3 &&
        tnafWeight 3 (n : ℤ) ≤ 2 && tnafWeight 4 (n : ℤ) ≤ 2) = true) := by
  decide

/-- **Mandatory Falsification 2 (`ℤ_{(2)}` Rational `3x + 1` Integrality Separation)**:
Explicit primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` (`K = 2, D = 7, v ∈ {1, 3} ≤ 20`)
and `283/13 → ... → 283/13` (`K = 5, D = 13, v ∈ {1, 2} ≤ 20`) confirm that `ℕ`-integrality (finite `t`-NAF
expansions) is strictly load-bearing! -/
theorem falsification_z2_integrality_separation_wave17 :
    (2 ^ 4 - 3 ^ 2 = 7 ∧ Nat.gcd 5 7 = 1 ∧ ¬ (7 ∣ 5) ∧
      3 * 5 + 7 = 2 ^ 1 * 11 ∧ 3 * 11 + 7 = 2 ^ 3 * 5) ∧
    (2 ^ 8 - 3 ^ 5 = 13 ∧ Nat.gcd 283 13 = 1 ∧ ¬ (13 ∣ 283) ∧
      3 * 283 + 13 = 2 ^ 1 * 431 ∧ 3 * 431 + 13 = 2 ^ 1 * 653 ∧
      3 * 653 + 13 = 2 ^ 2 * 493 ∧ 3 * 493 + 13 = 2 ^ 2 * 373 ∧
      3 * 373 + 13 = 2 ^ 2 * 283) := by
  decide

/-- **Phase 25 Pillar 2 Wave 17 Master Capstone**:
Unconditional ALL-`K` (`∀ K ≥ 1`, ZERO `2^{71}`, ZERO Baker, ZERO Sieves, ZERO PNT) TRIPLE one-million
(`v ≤ 20 = 1,048,576`) backward `t`-NAF global all-orbit escape & nontrivial cycle rigidity across
`tNAF_2 ≥ 4`, `tNAF_3 ≥ 3`, and `tNAF_4 ≥ 3` (or `v_j ≥ 21`, i.e., `2^{v_j} ≥ 2,097,152`!)! -/
theorem universal_backward_tnaf_v_le_twenty_strict_dag_escape_master :
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 22, syracuseIter i x = 1 ∨
      (1 ≤ i ∧ 4 ≤ tnafWeight 2 (syracuseIter i x : ℤ)) ∨ (1 ≤ i ∧ 21 ≤ syracuseVal (syracuseIter i x))) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 20, syracuseIter i x = 1 ∨
      (1 ≤ i ∧ 3 ≤ tnafWeight 3 (syracuseIter i x : ℤ)) ∨ (1 ≤ i ∧ 21 ≤ syracuseVal (syracuseIter i x))) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 61, syracuseIter i x = 1 ∨
      (1 ≤ i ∧ 3 ≤ tnafWeight 4 (syracuseIter i x : ℤ)) ∨ (1 ≤ i ∧ 21 ≤ syracuseVal (syracuseIter i x))) ∧
    (∀ K n₀, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      ((∃ j < K, 4 ≤ tnafWeight 2 (syracuseIter j n₀ : ℤ)) ∨ (∃ j < K, 21 ≤ syracuseVal (syracuseIter j n₀))) ∧
      ((∃ j < K, 3 ≤ tnafWeight 3 (syracuseIter j n₀ : ℤ)) ∨ (∃ j < K, 21 ≤ syracuseVal (syracuseIter j n₀))) ∧
      ((∃ j < K, 3 ≤ tnafWeight 4 (syracuseIter j n₀ : ℤ)) ∨ (∃ j < K, 21 ≤ syracuseVal (syracuseIter j n₀)))) :=
  ⟨fun _ h1 h2 => tnaf2_weight_le_three_v_le_twenty_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => tnaf3_weight_le_two_v_le_twenty_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => tnaf4_weight_le_two_v_le_twenty_global_all_orbit_escape h1 h2,
   fun _ _ h1 h2 hK hcyc =>
     ⟨tnaf2_all_K_cycle_max_weight_ge_four_or_v_ge_twenty_one h1 h2 hK hcyc,
      tnaf3_all_K_cycle_max_weight_ge_three_or_v_ge_twenty_one h1 h2 hK hcyc,
      tnaf4_all_K_cycle_max_weight_ge_three_or_v_ge_twenty_one h1 h2 hK hcyc⟩⟩

end DoubleFalsificationAndCapstone

end UniversalBackwardTNAFStrictDAG

end
