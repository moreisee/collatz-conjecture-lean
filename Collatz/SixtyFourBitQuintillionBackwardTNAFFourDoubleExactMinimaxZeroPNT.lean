module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.ModEq

/-!
# Phase 25 Pillar 2 Wave 20: 64-Bit Quintillion-Drop (`v ≤ 64`, `2^64 ≈ 1.845 × 10^{19}`) Backward `tNAF_4` (`W ≤ 2`) & Quad-Witness Double Exact Minimax (`= 60` & `= 61`)

100% standalone pure-Mathlib (ZERO valley sieves, ZERO Baker/Rhin/PNT):
1. **Universal `∀ w ≥ 2` Backward `t`-NAF Carry-Isolation & Single-Pass `W = 2` Prefix-Cutoff + `O(1)` Isolated-Key Engine** (`w = 4, C = 48, Vmax = 64`: `2^64 < 3^41`).
2. **64-Bit Quintillion-Drop `tNAF_4 W ≤ 2` Global Escape (`≤ 60` on `3 ∤ x`, `≤ 61` on all odd `x > 1`) & ALL-`K` Nontrivial Cycle Rigidity**:
   EVERY nontrivial `3x + 1` cycle (`∀ K ≥ 1`) MUST attain either `tnafWeight 4 ≥ 3` OR a `65`-bit drop `2^{v_j} ≥ 2^{65} > 3.689 × 10^{19}`!
3. **Quad-Witness Double Exact Attained Minimax Equalities (ZERO Slack, ALL FOUR HITTING `1`!)**:
   - Exact minimax `= 60` over ALL `3`-coprime odd `x > 1`, tightly attained in BOTH `mod 3` residue classes at **`x = 1,607 ≡ 2 (mod 3)`** AND **`x = 6,529 ≡ 1 (mod 3)`** (both hitting `1` at step `60` with `v_j ≤ 6`!);
   - Exact minimax `= 61` over ALL odd `x > 1`, tightly attained at BOTH **`x = 1,071 = 3 · 357`** (`v = 1 → 1,607`) AND **`x = 34,821 = 3 · 11,607`** (`v = 4 → 6,529`) (both hitting `1` at step `61` with `v_j ≤ 6`!).
4. **Mandatory Double Falsification**: `3x - 1` integral cycles `{5, 7}` & `{17..91}` (both with `tNAF_4 ≤ 2, v_j ≤ 2 ≤ 64`) AND primitive positive `ℤ_{(2)}` rational `3x + 1` cycles (`5/7 ↔ 11/7` & `283/13`).
-/

@[expose] public section

namespace QuintillionBackwardTNAFFourStrictDAG

/-! ## §0–§3. Universal `∀ w ≥ 2` Backward `t`-NAF Carry-Isolation & Single-Pass `W = 2` Prefix-Cutoff Engine -/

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

/-- `O(log cnt)`-depth structural-recursion range checker: `checkPow2 p d lo hi` checks all `g ∈ [lo, min (lo + 2^d - 1) hi]`
with maximum recursion depth `d` (`d = 8` covers `256` values in depth `8`, completely eliminating `maxRecDepth`!). -/
def checkPow2 (p : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => if hi < lo then true else p lo
  | d + 1, lo, hi =>
    if hi < lo then true
    else
      let mid := lo + 2 ^ d
      checkPow2 p d lo (min hi (mid - 1)) && checkPow2 p d mid hi

private theorem checkPow2_sound {p : ℕ → Bool} :
    ∀ {d lo hi g : ℕ}, checkPow2 p d lo hi = true → lo ≤ g → g ≤ hi → g < lo + 2 ^ d → p g = true := by
  intro d; induction d with
  | zero =>
    intro lo hi g h hlo hhi hlt
    simp only [checkPow2, show ¬ hi < lo by omega, ↓reduceIte] at h
    have : g = lo := by omega
    rwa [this]
  | succ d ih =>
    intro lo hi g h hlo hhi hlt
    simp only [checkPow2, show ¬ hi < lo by omega, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hmid : g < lo + 2 ^ d
    · exact ih h.1 hlo (Nat.le_min.mpr ⟨hhi, by omega⟩) hmid
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
      exact ih h.2 (by omega) hhi (by omega)

def checkRangeFast (lo hi : ℕ) (p : ℕ → Bool) : Bool :=
  if hi < lo then true
  else if hi - lo < 256 then checkPow2 p 8 lo hi
  else checkRangeAux p (hi - lo + 1) lo

theorem checkRangeFast_sound {lo hi g : ℕ} {p : ℕ → Bool}
    (h : checkRangeFast lo hi p = true) (hlo : lo ≤ g) (hhi : g ≤ hi) : p g = true := by
  unfold checkRangeFast at h
  simp only [show ¬ hi < lo by omega, ↓reduceIte] at h
  split_ifs at h with hlt
  · exact checkPow2_sound h hlo hhi (by omega)
  · exact checkRangeAux_sound h hlo (by omega)

/-- Fast mod-`3` `v`-parity loop (`2×` kernel speedup + `O(log Vmax)` stack depth via `checkRangeFast`!):
checks ONLY `v ∈ [1..Vmax]` with `2^v * y ≡ 1 (mod 3)`! -/
def checkValidV (Vmax : ℕ) (isMod1 : Bool) (p : ℕ → Bool) : Bool :=
  if isMod1 then checkRangeFast 1 (Vmax / 2) fun j => p (2 * j)
  else checkRangeFast 0 ((Vmax - 1) / 2) fun j => p (2 * j + 1)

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
    have h1 := checkRangeFast_sound h (g := v / 2) (by omega) (by omega)
    rwa [show 2 * (v / 2) = v by omega] at h1
  · simp only [hy1, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    have hy2 : y % 3 = 2 := by
      have : 0 ≤ y % 3 := Int.emod_nonneg y (by decide)
      have : y % 3 < 3 := Int.emod_lt_of_pos y (by decide)
      rw [h2m] at hprod; split_ifs at hprod <;> omega
    have hv_odd : v % 2 = 1 := by rw [h2m, hy2] at hprod; split_ifs at hprod <;> omega
    have h1 := checkRangeFast_sound h (g := v / 2) (Nat.zero_le _) (by omega)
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

/-- Pure-`ℕ` sharp `rem`-th nonzero `t`-NAF digit cutoff position: returns `some (pos + 1)` where `pos` is the
position of the `rem`-th nonzero `t`-NAF digit of `n`, or `none` if `tnafWeight w n < rem`.
Together with `tnafPrefixCutAux_sound`, whenever `3^(w - 1) < 2^v` this cuts `gHi` by `w - 1` (`2.12×` on `tNAF_4`!)! -/
def tnafPrefixCutAux (w H M : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | _ + 1, _, _, 0 => none
  | f + 1, pos, rem, n =>
    if n % 3 == 0 then tnafPrefixCutAux w H M f (pos + 1) rem (n / 3)
    else if rem ≤ 1 then some (pos + 1)
    else tnafPrefixCutAux w H M f (pos + w) (rem - 1) (tStepPos H M n).2

private theorem tnafPrefixCutAux_ge (w H M : ℕ) :
    ∀ (f pos rem n cut : ℕ), tnafPrefixCutAux w H M f pos rem n = some cut → pos + 1 ≤ cut := by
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

/-- **Sharp Universal `t`-NAF Prefix-Weight Cutoff Theorem (`∀ w ≥ 2, ∀ rem ≥ 1`)**:
Whenever `tnafPrefixCutAux w H M f pos rem |b| = some cut` (`cut = pos_rem + 1`), `(3 : ℤ)^s ∣ (x - b)`
with `cut ≤ pos + s` (ONLY needing congruence mod `3^(pos_rem + 1)`!), AND `3^(cut - pos + (w - 1)) < 2 * |x|`,
`x` MUST have **`rem + 1 ≤ tnafWeight w x`**! -/
theorem tnafPrefixCutAux_sound {w : ℕ} (hw : 2 ≤ w) :
    ∀ (f pos rem n cut : ℕ) (b x : ℤ) (s : ℕ),
      tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w) f pos rem n = some cut →
      1 ≤ rem →
      b.natAbs = n →
      cut ≤ pos + s →
      (3 : ℤ) ^ s ∣ (x - b) →
      3 ^ (cut - pos + (w - 1)) < 2 * x.natAbs →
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
        have : 1 ≤ 3 ^ (cut - pos + (w - 1)) := Nat.one_le_pow _ 3 (by decide)
        omega
      simp only [tnafPrefixCutAux] at hcut
      by_cases hd3 : (m + 1) % 3 = 0
      · simp only [show ((m + 1) % 3 == 0) = true by simp [hd3], ↓reduceIte] at hcut
        have hge1 := tnafPrefixCutAux_ge w (3 ^ w / 2) (3 ^ w) f (pos + 1) rem ((m + 1) / 3) cut hcut
        have hs1 : 1 ≤ s := by omega
        obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hs1
        rw [show 1 + s' = s' + 1 by omega] at hle hdvd
        have hb3 : b % 3 = 0 := by omega
        obtain ⟨k, hk⟩ := hdvd
        rw [pow_succ', mul_assoc] at hk
        have hx3 : x % 3 = 0 := by omega
        have hdvd' : (3 : ℤ) ^ s' ∣ (x / 3 - b / 3) := by
          refine ⟨k, ?_⟩
          have : 3 * (x / 3 - b / 3) = 3 * ((3 : ℤ) ^ s' * k) := by omega
          omega
        have hbn' : (b / 3).natAbs = (m + 1) / 3 := by omega
        have hsz' : 3 ^ (cut - (pos + 1) + (w - 1)) < 2 * (x / 3).natAbs := by
          have : 3 * (x / 3).natAbs = x.natAbs := by omega
          have hpow : cut - pos + (w - 1) = (cut - (pos + 1) + (w - 1)) + 1 := by omega
          rw [hpow, pow_succ'] at hsz; omega
        rw [tnafWeight_div3 hw hx3]
        exact ih (pos + 1) rem ((m + 1) / 3) cut (b / 3) (x / 3) s' hcut hrem hbn' (by omega) hdvd' hsz'
      · simp only [show ((m + 1) % 3 == 0) = false by simp [hd3], Bool.false_eq_true, ↓reduceIte] at hcut
        have hs1 : 1 ≤ s := by omega
        have hxcop : x % 3 ≠ 0 := by
          obtain ⟨k, hk⟩ := hdvd
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hs1
          have h3dvd : (3 : ℤ) ^ s = 3 * (3 : ℤ) ^ e := by
            rw [he, show 1 + e = e + 1 by omega, pow_succ']
          rw [h3dvd, mul_assoc] at hk
          omega
        rw [tnafWeight_cop3 hw hxcop]
        by_cases hr1 : rem ≤ 1
        · simp only [hr1, ↓reduceIte, Option.some.injEq] at hcut
          have hszw : 3 ^ w < 2 * x.natAbs := by
            rwa [show cut - pos + (w - 1) = w by omega] at hsz
          have hqne : tquot w x ≠ 0 := by
            intro hq0
            have hdecomp := tdig_add_mul_tquot w x
            rw [hq0, mul_zero, add_zero] at hdecomp
            have htd := tdig_bounds w x
            rw [hdecomp] at htd
            have h3w_odd : 3 ^ w % 2 = 1 := by
              have : 3 ^ w % 2 = (3 % 2) ^ w % 2 := Nat.pow_mod 3 w 2
              simpa using this
            omega
          have := tnafWeight_pos hw hqne
          omega
        · simp only [hr1, ↓reduceIte] at hcut
          have hge1 := tnafPrefixCutAux_ge w (3 ^ w / 2) (3 ^ w) f (pos + w) (rem - 1) (tStepPos (3 ^ w / 2) (3 ^ w) (m + 1)).2 cut hcut
          have hws : w ≤ s := by omega
          obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hws
          obtain ⟨_, hdvd_q⟩ := tdig_tquot_of_dvd hdvd
          have hsz_q : 3 ^ (cut - (pos + w) + (w - 1)) < 2 * (tquot w x).natAbs := by
            have hpow : cut - pos + (w - 1) = w + (cut - (pos + w) + (w - 1)) := by omega
            rw [hpow] at hsz
            exact tquot_size_of_two_mul_gt hsz
          have hqn : (tquot w b).natAbs = (tStepPos (3 ^ w / 2) (3 ^ w) (m + 1)).2 := by
            rw [tquot_natAbs_eq_tStepPos, hbn]
          have hih := ih (pos + w) (rem - 1) (tStepPos (3 ^ w / 2) (3 ^ w) (m + 1)).2 cut
            (tquot w b) (tquot w x) s' hcut (by omega) hqn (by omega) hdvd_q hsz_q
          omega

/-- Fast mod-`6` `d₁` enumerator (`3×` fewer loop iterations & ZERO `% 3 / % 2` checks inside inner loop!):
checks ONLY `d₁ ∈ [1..H]` with `3 ∤ d₁` and `d₁ % 2 ≠ mag % 2` (`6j + 1, 6j + 5` if `magEven`, else `6j + 2, 6j + 4`)! -/
def checkCop6 (H : ℕ) (magEven : Bool) (p : ℕ → Bool) : Bool :=
  let r1 := if magEven then 1 else 2
  let r2 := if magEven then 5 else 4
  checkRange 0 (H / 6) fun j =>
    let a := 6 * j + r1
    let b := 6 * j + r2
    (if a ≤ H then p a else true) && (if b ≤ H then p b else true)

theorem checkCop6_sound {H d mag : ℕ} {p : ℕ → Bool}
    (h : checkCop6 H (mag % 2 == 0) p = true)
    (hhi : d ≤ H) (h3 : d % 3 ≠ 0) (h2 : d % 2 ≠ mag % 2) : p d = true := by
  unfold checkCop6 at h; dsimp only at h
  have hj := checkRange_sound h (g := d / 6) (Nat.zero_le _) (Nat.div_le_div_right hhi)
  simp only [Bool.and_eq_true] at hj
  by_cases hev : mag % 2 = 0
  · simp only [show (mag % 2 == 0) = true by simp [hev], ↓reduceIte] at hj
    have hr : d % 6 = 1 ∨ d % 6 = 5 := by omega
    rcases hr with h1' | h5'
    · have ha : 6 * (d / 6) + 1 = d := by omega
      have h1 := hj.1; rw [ha] at h1; simpa [hhi] using h1
    · have hb : 6 * (d / 6) + 5 = d := by omega
      have h2 := hj.2; rw [hb] at h2; simpa [hhi] using h2
  · simp only [show (mag % 2 == 0) = false by simp [hev], Bool.false_eq_true, ↓reduceIte] at hj
    have hr : d % 6 = 2 ∨ d % 6 = 4 := by omega
    rcases hr with h2' | h4'
    · have ha : 6 * (d / 6) + 2 = d := by omega
      have h1 := hj.1; rw [ha] at h1; simpa [hhi] using h1
    · have hb : 6 * (d / 6) + 4 = d := by omega
      have h2 := hj.2; rw [hb] at h2; simpa [hhi] using h2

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


-- === Ultra-Fast Single-Pass Direct `W = 2` Backward `t`-NAF Row Checker (99%+ `tnafTopNatAux` Skip + Parity Skip!) ===

/-- **100% Pure-`ℕ` Single-Pass Direct `W = 2` Backward `t`-NAF Row Checker**:
1. Single `tnafPrefixCutAux` call per `v` — skips `tnafTopNatAux` completely whenever `some cut` (`99%+` of 256-bit `v`'s!);
2. Skips even `y` BEFORE multiplying `d₁ * 3^g` via `d₁ % 2 == mag % 2`;
3. Caps `okIso` to `min Vmax (2 * w)` since `2^(2*w) = 4^w > 3^w / 2`! -/
def checkTnafTwoRowNat (w C Vmax : ℕ) (tree : RankBst) (e₀ : ℕ) (neg : Bool) (mag : ℕ) : Bool :=
  let M := 3 ^ w
  let H := M / 2
  let M3 := 3 ^ (w - 1)
  let isMod1 := snIsMod1 neg mag
  let magEven := mag % 2 == 0
  let ok1 :=
    if neg || mag ≤ 1 || magEven then true
    else checkValidV Vmax isMod1 fun v =>
      let x := (2 ^ v * mag - 1) / 3
      if x ≤ 1 || x % 3 == 0 then true
      else match tKeyPosCop3 w H M C 2 x with
        | none => true
        | some kx => decide (tree.get kx < tree.get e₀)
  let okExact := checkValidV Vmax isMod1 fun v =>
    let p2 := 2 ^ v
    let bmag := (if neg then p2 * mag + 1 else p2 * mag - 1) / 3
    if bmag % 3 == 0 then true
    else
      let cutOpt := tnafPrefixCutAux w H M bmag 0 2 bmag
      let gHi := match cutOpt with
        | some cut => min C (if M3 < p2 then cut + 1 else cut + w) - 1
        | none => min C (tnafTopNatAux w H M bmag bmag + w + 1) - 1
      checkRange w gHi fun g =>
        let pw := 3 ^ g
        checkCop6 H magEven fun d₁ =>
          let y := if neg then d₁ * pw - mag else d₁ * pw + mag
          let x := (p2 * y - 1) / 3
          match tKeyPosCop3 w H M C 2 x with
          | none => true
          | some kx => decide (tree.get kx < tree.get (keyTStep w C e₀ g (H + 1 + d₁)))
  let okIso := checkValidV (min Vmax (2 * w)) isMod1 fun v =>
    let p2 := 2 ^ v
    if H < p2 then true
    else
      let bmag := (if neg then p2 * mag + 1 else p2 * mag - 1) / 3
      if bmag % 3 == 0 || !tWeightLeAux H M bmag 1 bmag then true
      else
        let encB := tnafEncodeNat w H M C neg bmag
        let topB := tnafTopNatAux w H M bmag bmag
        let glo := min C (C - (1 + topB))
        let okMid := checkRangeFast (topB + w + 1) (C - 1) fun g =>
          checkCop6 (H / p2) magEven fun d₁ =>
            decide (tree.get (keyTStep w C encB.1 (g - 1 - topB) (H + 1 + p2 * d₁)) <
                    tree.get (keyTStep w C e₀ g (H + 1 + d₁)))
        let okCap := checkRange 1 (H / p2) fun d₁ =>
          if d₁ % 3 == 0 then true
          else
            let U := p2 * d₁
            let rSrc := tree.get (keyTStep w C e₀ C (H + 1 + d₁))
            checkRange glo C fun ng =>
              decide (tree.get (keyTStep w C encB.1 ng (H + 1 + U)) < rSrc)
        okMid && okCap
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
      have hd0_pos : 1 ≤ d₀.natAbs := by
        have : d₀ ≠ 0 := by intro h0; rw [h0] at hd₀cop; simp at hd₀cop
        omega
      have hdiv_sn : ((2 : ℤ) ^ v * snVal (decide (d₀ < 0)) d₀.natAbs - 1) % 3 = 0 := by
        rw [hd0_sn]; exact hdiv_d0
      obtain ⟨_, hbmag_val⟩ := bwdDiv3_spec (decide (d₀ < 0)) hd0_pos hdiv_sn
      rw [hd0_sn] at hbmag_val
      set bOut : ℤ := ((2 : ℤ) ^ v * d₀ - 1) / 3
      have hbmag_eq : (if decide (d₀ < 0) = true then 2 ^ v * d₀.natAbs + 1 else 2 ^ v * d₀.natAbs - 1) / 3 =
          bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 := rfl
      have hbmag_abs : bOut.natAbs = bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 := by
        rw [← hbmag_val, snVal_natAbs]
      have hbOut_ne : bOut ≠ 0 := by
        have h3b : 3 * bOut = (2 : ℤ) ^ v * d₀ - 1 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv_d0)
        have h2ev : ((2 : ℤ) ^ v * d₀) % 2 = 0 := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hv1
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        omega
      have htop_b_eq : tnafTopNatAux w (3 ^ w / 2) (3 ^ w)
          (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3)
          (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) = tnafTop w bOut := by
        rw [tnafTopNatAux_eq w]
        have : tnafTop w bOut = tnafTop w ((bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 : ℕ) : ℤ) := by
          rw [← hbmag_val]; cases decide (d₀ < 0) <;> simp [snVal, tnafTop_neg hw]
        rw [this]; rfl
      by_cases hgC : g < C
      · have hy_eq : (y : ℤ) = d₀ + (3 : ℤ) ^ g * d₁ := by
          have := tRealizes_no_cap (by simp [hp.1, hgC]) hy
          simpa [tChunkVal] using this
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
        have hbOut_cop : bOut % 3 ≠ 0 := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g - 1 by omega)
          have h3d : (3 : ℤ) ^ (g - 1) = 3 * (3 : ℤ) ^ e := by
            rw [he, show 1 + e = e + 1 by omega, pow_succ']
          rw [h3d, mul_assoc] at hx_sub_B
          omega
        have hbmag_m3 : bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 % 3 ≠ 0 := by
          rw [← hbmag_abs]; omega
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
        have hd1_par : d₁.toNat % 2 ≠ d₀.natAbs % 2 := by
          have h3g_odd : 3 ^ g % 2 = 1 := by
            have : 3 ^ g % 2 = (3 % 2) ^ g % 2 := Nat.pow_mod 3 g 2
            simpa using this
          have hmul_mod : (d₁.toNat * 3 ^ g) % 2 = d₁.toNat % 2 := by
            rw [Nat.mul_mod, h3g_odd, mul_one, Nat.mod_mod]
          by_cases hneg : d₀ < 0
          · simp only [hneg, decide_true, ↓reduceIte] at hy_nat
            have hge : d₀.natAbs ≤ d₁.toNat * 3 ^ g := by
              have h1 : ((d₁.toNat * 3 ^ g : ℕ) : ℤ) = (3 : ℤ) ^ g * d₁ := by
                rw [Nat.cast_mul, Nat.cast_pow, hd1_nat, mul_comm]; norm_num
              omega
            omega
          · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte] at hy_nat
            omega
        by_cases hgiso : tnafTop w bOut + w + 1 ≤ g
        · set U : ℤ := (2 : ℤ) ^ v * d₁
          have hUne : U ≠ 0 := mul_ne_zero (by positivity) (by omega)
          have hUcop : U % 3 ≠ 0 := two_pow_mul_cop3 hp.2.2.2 v
          have hx_eq : (x : ℤ) = bOut + (3 : ℤ) ^ (g - 1) * U := by linarith [hx_sub_B]
          have hx_wt := (tnaf_isolation hw hbOut_ne hUne (by omega : tnafTop w bOut + w ≤ g - 1)).2.1
          rw [← hx_eq] at hx_wt
          have hw_bOut : 1 ≤ tnafWeight w bOut := tnafWeight_pos hw hbOut_ne
          have hw_U : 1 ≤ tnafWeight w U := tnafWeight_pos hw hUne
          have hw_bOut1 : tnafWeight w bOut = 1 := by omega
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
          have hv_le_2w : v ≤ 2 * w := by
            by_contra hgt
            have h1 : 3 ^ w ≤ 4 ^ w := Nat.pow_le_pow_left (by decide) w
            have h2 : 4 ^ w = 2 ^ (2 * w) := by rw [show 4 = 2 ^ 2 by rfl, ← pow_mul]
            have h3 : 2 ^ (2 * w) ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hd1_le_div : d₁.toNat ≤ (3 ^ w / 2) / 2 ^ v :=
            (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by rw [mul_comm]; exact hU_le_H)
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
          have hencb_eq : tnafEncodeNat w (3 ^ w / 2) (3 ^ w) C (decide (d₀ < 0))
              (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) =
              (encTDig w (tnafEncode w C bOut).1, (tnafEncode w C bOut).2.map (fun p => (p.1, encTDig w p.2))) := by
            rw [tnafEncodeNat_eq w C, hbmag_val]
          have hIso := hrow.2
          rw [snIsMod1_eq, hd0_sn] at hIso
          have hIsoV := checkValidV_sound hIso hv1 (Nat.le_min.mpr ⟨hvle, hv_le_2w⟩) hdiv_d0
          change (if 3 ^ w / 2 < 2 ^ v then true else _) = true at hIsoV
          simp only [show ¬ 3 ^ w / 2 < 2 ^ v by omega, ↓reduceIte] at hIsoV
          rw [hbmag_eq] at hIsoV
          simp only [show (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 % 3 == 0) = false by simp [hbmag_m3],
            hle_eq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            htop_b_eq, hencb_eq, Bool.and_eq_true] at hIsoV
          have hMidG := checkRangeFast_sound hIsoV.1 hgiso (by omega)
          have hMidD := checkCop6_sound hMidG (d := d₁.toNat) hd1_le_div hd1_m3 hd1_par
          rw [decide_eq_true_eq] at hMidD
          have hU_nat : ((2 ^ v * d₁.toNat : ℕ) : ℤ) = U := by
            dsimp only [U]; rw [Nat.cast_mul, Nat.cast_pow, hd1_nat]; norm_num
          have hwdU : tdig w U = U := tdig_eq_self_of_bounds w (by omega) (by omega)
          have heU_eq : 3 ^ w / 2 + 1 + 2 ^ v * d₁.toNat = encTDig w U := by unfold encTDig; omega
          rw [he_d1, heU_eq] at hMidD
          have hk_src : keyTStep w C (encTDig w d₀) g (encTDig w d₁) = keyT w C d₀ [(g, d₁)] := rfl
          have hk_dst : keyTStep w C (encTDig w (tnafEncode w C bOut).1) (g - 1 - tnafTop w bOut) (encTDig w U) =
              keyT w C (tnafEncode w C bOut).1 [(g - 1 - tnafTop w bOut, U)] := rfl
          rw [hk_src, hk_dst] at hMidD
          have hencB := tnafEncode_sound (C := C) hw hbOut_cop
          have hencB_nil : (tnafEncode w C bOut).2 = [] := by
            have hlenB := (tRealizes_props hw hCw hencB).2.2.2.1
            rw [hw_bOut1] at hlenB
            exact List.eq_nil_of_length_eq_zero (Nat.succ_injective hlenB.symm)
          rw [hencB_nil] at hencB
          have hU_r : TRealizes w C U [] U := TRealizes.single U hwdU hUcop
          have hcat := tRealizes_concat hw hCw hencB hU_r (by omega : w ≤ g - 1 - tnafTop w bOut)
          have hmin_eq : min (g - 1 - tnafTop w bOut) C = g - 1 - tnafTop w bOut := Nat.min_eq_left (by omega)
          rw [List.nil_append, hmin_eq, show tnafTop w bOut + (g - 1 - tnafTop w bOut) = g - 1 by omega, ← hx_eq] at hcat
          exact ⟨_, _, hcat, by simp, hMidD⟩
        · have hEx := hrow.1.2
          rw [snIsMod1_eq, hd0_sn] at hEx
          have hExv := checkValidV_sound hEx hv1 hvle hdiv_d0
          rw [hbmag_eq] at hExv
          simp only [show (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 % 3 == 0) = false by simp [hbmag_m3],
            Bool.false_eq_true, ↓reduceIte] at hExv
          have h2x_ge : 2 ^ v * 3 ^ (g - 1) ≤ 2 * (x : ℤ).natAbs := by
            have hd0_bd := tdig_bounds w d₀; rw [hd₀] at hd0_bd
            have hpow_le : 3 ^ w ≤ 3 ^ g := Nat.pow_le_pow_right (by decide) hp.1
            have h2d0 : -(3 : ℤ) ^ g < 2 * d₀ := by
              have h3w_odd : 3 ^ w % 2 = 1 := by
                have : 3 ^ w % 2 = (3 % 2) ^ w % 2 := Nat.pow_mod 3 w 2
                simpa using this
              have h2lo : -((3 ^ w : ℕ) : ℤ) < 2 * d₀ := by omega
              have hpowz : ((3 ^ w : ℕ) : ℤ) ≤ (3 : ℤ) ^ g := by exact_mod_cast hpow_le
              linarith
            have h2y : (3 : ℤ) ^ g + 1 ≤ 2 * (y : ℤ) := by
              have hd1 : (3 : ℤ) ^ g ≤ (3 : ℤ) ^ g * d₁ := le_mul_of_one_le_right (by positivity) (by omega)
              rw [hy_eq]; linarith
            have h2v : (2 : ℤ) ≤ (2 : ℤ) ^ v := by
              have : 2 ^ 1 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv1
              exact_mod_cast this
            have h3pow : 3 * (3 : ℤ) ^ (g - 1) = (3 : ℤ) ^ g := by
              obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
              rw [he, show 1 + e - 1 = e by omega, show 1 + e = e + 1 by omega, pow_succ']
            have hst : 3 * (2 * (x : ℤ)) + 2 = (2 : ℤ) ^ v * (2 * (y : ℤ)) := by
              have : 3 * (x : ℤ) + 1 = (2 : ℤ) ^ v * (y : ℤ) := by exact_mod_cast hstep.symm
              linarith
            have hmul : (2 : ℤ) ^ v * ((3 : ℤ) ^ g + 1) ≤ (2 : ℤ) ^ v * (2 * (y : ℤ)) :=
              Int.mul_le_mul_of_nonneg_left h2y (by positivity)
            have hexp : (2 : ℤ) ^ v * ((3 : ℤ) ^ g + 1) = 3 * ((2 : ℤ) ^ v * (3 : ℤ) ^ (g - 1)) + (2 : ℤ) ^ v := by
              rw [← h3pow]; ring
            have hle_z : (2 : ℤ) ^ v * (3 : ℤ) ^ (g - 1) ≤ 2 * (x : ℤ) := by linarith
            have hle_n : 2 ^ v * 3 ^ (g - 1) ≤ 2 * x := by exact_mod_cast hle_z
            simpa only [Int.natAbs_natCast] using hle_n
          have hExd : (let y' := if decide (d₀ < 0) then d₁.toNat * 3 ^ g - d₀.natAbs else d₁.toNat * 3 ^ g + d₀.natAbs
              let x' := (2 ^ v * y' - 1) / 3
              match tKeyPosCop3 w (3 ^ w / 2) (3 ^ w) C 2 x' with
              | none => true
              | some kx => decide (tree.get kx < tree.get (keyTStep w C (encTDig w d₀) g (3 ^ w / 2 + 1 + d₁.toNat)))) = true := by
            cases hcut : tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
                (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) 0 2
                (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) with
            | some cut =>
              rw [hcut] at hExv; dsimp only at hExv
              have hg_lt_cut : g < min C (if 3 ^ (w - 1) < 2 ^ v then cut + 1 else cut + w) := by
                rw [lt_min_iff]; refine ⟨hgC, ?_⟩
                by_cases hbig : 3 ^ (w - 1) < 2 ^ v
                · simp only [hbig, ↓reduceIte]
                  by_contra hle_cut
                  have hsz_sharp : 3 ^ (cut - 0 + (w - 1)) < 2 * (x : ℤ).natAbs := by
                    have h1 : 3 ^ cut ≤ 3 ^ (g - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                    have hpos : 0 < 3 ^ (g - 1) := Nat.pow_pos (by decide)
                    calc 3 ^ (cut - 0 + (w - 1)) = 3 ^ (w - 1) * 3 ^ cut := by rw [Nat.sub_zero, pow_add, mul_comm]
                      _ ≤ 3 ^ (w - 1) * 3 ^ (g - 1) := Nat.mul_le_mul_left _ h1
                      _ < 2 ^ v * 3 ^ (g - 1) := Nat.mul_lt_mul_of_pos_right hbig hpos
                      _ ≤ 2 * (x : ℤ).natAbs := h2x_ge
                  have h3 := tnafPrefixCutAux_sound hw _ 0 2 _ cut bOut (x : ℤ) (g - 1)
                    hcut (by decide) hbmag_abs (by omega) ⟨(2 : ℤ) ^ v * d₁, hx_sub_B⟩ hsz_sharp
                  omega
                · simp only [hbig, ↓reduceIte]
                  by_contra hle_cut
                  have hsz_wide : 3 ^ (cut - 0 + (w - 1)) < 2 * (x : ℤ).natAbs := by
                    have h1 : 3 ^ (cut + (w - 1)) ≤ 3 ^ (g - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                    have h2v : 2 ≤ 2 ^ v := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv1)
                    have hpos : 0 < 3 ^ (g - 1) := Nat.pow_pos (by decide)
                    calc 3 ^ (cut - 0 + (w - 1)) = 3 ^ (cut + (w - 1)) := by rw [Nat.sub_zero]
                      _ ≤ 3 ^ (g - 1) := h1
                      _ < 2 * 3 ^ (g - 1) := by omega
                      _ ≤ 2 ^ v * 3 ^ (g - 1) := Nat.mul_le_mul_right _ h2v
                      _ ≤ 2 * (x : ℤ).natAbs := h2x_ge
                  have h3 := tnafPrefixCutAux_sound hw _ 0 2 _ cut bOut (x : ℤ) (g - 1)
                    hcut (by decide) hbmag_abs (by omega) ⟨(2 : ℤ) ^ v * d₁, hx_sub_B⟩ hsz_wide
                  omega
              have hExg := checkRange_sound hExv hp.1 (by omega)
              exact checkCop6_sound hExg (d := d₁.toNat) (by omega) hd1_m3 hd1_par
            | none =>
              rw [hcut] at hExv; dsimp only at hExv
              rw [htop_b_eq] at hExv
              have hExg := checkRange_sound hExv hp.1 (by omega)
              exact checkCop6_sound hExg (d := d₁.toNat) (by omega) hd1_m3 hd1_par
          dsimp only at hExd
          rw [hy_nat, hx_div, hk_x, he_d1] at hExd
          have hk_src : keyTStep w C (encTDig w d₀) g (encTDig w d₁) = keyT w C d₀ [(g, d₁)] := rfl
          rw [hk_src, decide_eq_true_eq] at hExd
          have henc := tnafEncode_sound (C := C) hw hx_cop_z
          exact ⟨_, _, henc, by have := (tRealizes_props hw hCw henc).2.2.2.1; omega, hExd⟩
      · have hg_eq : g = C := by omega
        subst g
        have hy' : TRealizes w C d₀ ([] ++ (C, d₁) :: []) (y : ℤ) := hy
        obtain ⟨hdiv3, hbOut_cop, _, hbOut_top, gr, hgrC, z, hz, hzne, h2zcop, hx_eq, hx_wt⟩ :=
          tnaf_bwd_syr_carry_isolation hw hC hv1 hv_lt hstep hx3 (by simp) hy'
        have hz_eq : z = d₁ := by simpa [tChunkVal] using tRealizes_no_cap (by simp) hz
        rw [hz_eq] at hx_eq hx_wt
        simp only [tChunkVal, tChunkTop, zero_add] at hx_eq hx_wt hdiv3 hbOut_cop hbOut_top
        change (x : ℤ) = bOut + (3 : ℤ) ^ (gr - 1) * ((2 : ℤ) ^ v * d₁) at hx_eq
        change tnafWeight w (x : ℤ) = tnafWeight w bOut + tnafWeight w ((2 : ℤ) ^ v * d₁) at hx_wt
        change tnafTop w bOut + w + 1 ≤ C at hbOut_top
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
        have hv_le_2w : v ≤ 2 * w := by
          by_contra hgt
          have h1 : 3 ^ w ≤ 4 ^ w := Nat.pow_le_pow_left (by decide) w
          have h2 : 4 ^ w = 2 ^ (2 * w) := by rw [show 4 = 2 ^ 2 by rfl, ← pow_mul]
          have h3 : 2 ^ (2 * w) ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hd1_le_div : d₁.toNat ≤ (3 ^ w / 2) / 2 ^ v :=
          (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by rw [mul_comm]; exact hU_le_H)
        have hbmag_m3 : bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 % 3 ≠ 0 := by rw [← hbmag_abs]; omega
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
        have hencb_eq : tnafEncodeNat w (3 ^ w / 2) (3 ^ w) C (decide (d₀ < 0))
            (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) =
            (encTDig w (tnafEncode w C bOut).1, (tnafEncode w C bOut).2.map (fun p => (p.1, encTDig w p.2))) := by
          rw [tnafEncodeNat_eq w C, hbmag_val]
        have hIso := hrow.2
        rw [snIsMod1_eq, hd0_sn] at hIso
        have hIsoV := checkValidV_sound hIso hv1 (Nat.le_min.mpr ⟨hvle, hv_le_2w⟩) hdiv3
        change (if 3 ^ w / 2 < 2 ^ v then true else _) = true at hIsoV
        simp only [show ¬ 3 ^ w / 2 < 2 ^ v by omega, ↓reduceIte] at hIsoV
        rw [hbmag_eq] at hIsoV
        simp only [show (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 % 3 == 0) = false by simp [hbmag_m3],
          hle_eq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          htop_b_eq, hencb_eq, Bool.and_eq_true] at hIsoV
        have hId := checkRange_sound hIsoV.2 (g := d₁.toNat) (by omega) hd1_le_div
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

-- === Tight Backward `t`-NAF Global All-Orbit Escape (`M + 1` on `3 ∤ x`, `M + 2` on All Odd `x > 1`) & ALL-K Cycle Theorem ===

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

/-- **Tight `3`-Coprime Backward `t`-NAF Escape (`≤ M + 1` steps!)**:
for EVERY odd `x > 1` with `x % 3 ≠ 0`, within `M + 1` odd steps the orbit reaches `1`, exceeds `tnafWeight w > W`,
OR takes a jump `syracuseVal > Vmax`! -/
theorem tnaf_bwd_escape_of_step_cop3 {w C W Vmax M : ℕ} (hw : 2 ≤ w) (hCw : w ≤ C)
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
    ∀ {x : ℕ}, x % 2 = 1 → 1 < x → x % 3 ≠ 0 →
      ∃ i ≤ M + 1,
        syracuseIter i x = 1 ∨
        W + 1 ≤ tnafWeight w (syracuseIter i x : ℤ) ∨
        Vmax + 1 ≤ syracuseVal (syracuseIter i x) := by
  intro x hodd _ h3x
  by_contra hno
  push Not at hno
  have hgt_all : ∀ i ≤ M + 1, 1 < syracuseIter i x := by
    intro i hi; have hne1 := (hno i hi).1; have ho := syracuseIter_odd hodd i; omega
  have hwt_all : ∀ i ≤ M + 1, tnafWeight w (syracuseIter i x : ℤ) ≤ W := by
    intro i hi; have := (hno i hi).2.1; omega
  have hv_all : ∀ i ≤ M + 1, syracuseVal (syracuseIter i x) ≤ Vmax := by
    intro i hi; have := (hno i hi).2.2; omega
  have h3_all : ∀ i, syracuseIter i x % 3 ≠ 0 := by
    intro i; cases i with
    | zero => exact h3x
    | succ j => rw [syracuseIter_succ']; exact syracuseStep_mod_three_ne_zero _
  have hclimb : ∀ m ≤ M + 1, ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)},
      TRealizes w C d₀ rest (syracuseIter m x : ℤ) → rest.length + 1 ≤ W →
      m ≤ tree.get (keyT w C d₀ rest) := by
    intro m; induction m with
    | zero => intro _ _ _ _ _; exact Nat.zero_le _
    | succ m ih =>
      intro hm d₀ rest hr hlen
      set x' := syracuseIter m x
      set y' := syracuseIter (m + 1) x
      have hy'_eq : y' = syracuseStep x' := syracuseIter_succ' m x
      have hx'_odd : x' % 2 = 1 := syracuseIter_odd hodd m
      have hy'_odd : y' % 2 = 1 := syracuseIter_odd hodd (m + 1)
      have hmul : 2 ^ syracuseVal x' * y' = 3 * x' + 1 := by rw [hy'_eq]; exact syracuseVal_mul_syracuseStep x'
      obtain ⟨d₀', rest', hr', hlen', hlt'⟩ :=
        hstep (syracuseVal_pos_of_odd hx'_odd) (hv_all m (by omega)) hmul
          hx'_odd (hgt_all m (by omega)) (h3_all m)
          hy'_odd (hgt_all (m + 1) hm) (h3_all (m + 1))
          hr hlen (hwt_all m (by omega))
      have hm_le := ih (by omega) hr' hlen'
      omega
  set yM := syracuseIter (M + 1) x
  have hyM_cop : (yM : ℤ) % 3 ≠ 0 := by have h3y := h3_all (M + 1); change yM % 3 ≠ 0 at h3y; omega
  have henc := tnafEncode_sound (C := C) hw hyM_cop
  have henc_len : (tnafEncode w C (yM : ℤ)).2.length + 1 ≤ W := by
    have hlen1 := (tRealizes_props hw hCw henc).2.2.2.1
    have hwt1 := hwt_all (M + 1) le_rfl
    change tnafWeight w (yM : ℤ) ≤ W at hwt1; omega
  have hge := hclimb (M + 1) le_rfl henc henc_len
  have hle := RankBst.get_le_of_maxLe hmax (keyT w C (tnafEncode w C (yM : ℤ)).1 (tnafEncode w C (yM : ℤ)).2)
  omega

/-- **Tight All-Odd Backward `t`-NAF Escape (`≤ M + 2` steps, including `3 ∣ x`!)**. -/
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
        W + 1 ≤ tnafWeight w (syracuseIter i x : ℤ) ∨
        Vmax + 1 ≤ syracuseVal (syracuseIter i x) := by
  intro x hodd _
  set y := syracuseStep x
  have hy_odd : y % 2 = 1 := syracuseStep_mod_two x
  by_cases hy1 : y = 1
  · exact ⟨1, by omega, Or.inl hy1⟩
  · have hy_gt : 1 < y := by omega
    obtain ⟨j, hj, hres⟩ := tnaf_bwd_escape_of_step_cop3 hw hCw hmax hstep hy_odd hy_gt
      (syracuseStep_mod_three_ne_zero x)
    have hit : syracuseIter (j + 1) x = syracuseIter j y := by rw [syracuseIter_add j 1 x]; rfl
    exact ⟨j + 1, by omega, by rwa [hit]⟩

/-- Immediate ALL-`K` nontrivial cycle corollary! -/
theorem all_K_cycle_of_tnaf_bwd_escape {w W Vmax M : ℕ}
    (hesc : ∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ M + 2,
      syracuseIter i x = 1 ∨
      W + 1 ≤ tnafWeight w (syracuseIter i x : ℤ) ∨
      Vmax + 1 ≤ syracuseVal (syracuseIter i x))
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
  rcases hi with h1 | hw | hv
  · exact absurd h1 (hne1 i)
  · exact Or.inl ⟨i % K, Nat.mod_lt i hK, by rwa [hper i] at hw⟩
  · exact Or.inr ⟨i % K, Nat.mod_lt i hK, by rwa [hper i] at hv⟩

end PureNatTNAFEngine

/-! ## §4. 64-Bit Quintillion-Drop (`v ≤ 64`, `2^64 = 18,446,744,073,709,551,616`) Backward `tNAF_4` (`W ≤ 2`, `max = 59`) & Quad-Witness Double Exact Minimax (`= 60` & `= 61`) -/

section QuintillionTNAFFourAndDoubleExactMinimax

-- tNAF_4: w=4 C=48 W=2 Vmax=64 | nz=8855 ed=9892 max=59
private def tnaf4QuintTree_L_L_L_L : RankBst := (.node 17511 2 (.node 15877 2 (.node 15061 1 (.node 11282 1 (.node 3754 1 (.node 70 23 (.node 58 29 (.node 52 28 (.node 48 27 (.node 46 59 .leaf .leaf) .leaf) (.node 54 30 .leaf .leaf)) (.node 64 56 (.node 60 22 .leaf .leaf) (.node 66 11 .leaf .leaf))) (.node 3736 9 (.node 78 26 (.node 76 57 (.node 72 18 .leaf .leaf) .leaf) (.node 3732 13 .leaf .leaf)) (.node 3742 2 (.node 3738 3 .leaf .leaf) (.node 3744 1 .leaf .leaf)))) (.node 11112 23 (.node 3824 1 (.node 3814 6 (.node 3762 2 (.node 3756 1 .leaf .leaf) .leaf) (.node 3818 1 .leaf .leaf)) (.node 3848 1 (.node 3830 2 .leaf .leaf) (.node 3896 3 .leaf .leaf))) (.node 11130 1 (.node 11118 1 (.node 11116 10 .leaf .leaf) (.node 11122 1 .leaf .leaf)) (.node 11194 15 (.node 11134 1 .leaf .leaf) (.node 11276 1 .leaf .leaf))))) (.node 14891 6 (.node 14823 7 (.node 14811 6 (.node 14805 9 (.node 14803 21 (.node 11288 1 .leaf .leaf) .leaf) (.node 14809 21 .leaf .leaf)) (.node 14817 4 (.node 14815 8 .leaf .leaf) (.node 14821 4 .leaf .leaf))) (.node 14839 4 (.node 14833 5 (.node 14829 4 (.node 14827 16 .leaf .leaf) .leaf) (.node 14835 3 .leaf .leaf)) (.node 14885 9 (.node 14841 3 .leaf .leaf) (.node 14887 14 .leaf .leaf)))) (.node 14975 2 (.node 14911 1 (.node 14899 8 (.node 14897 6 (.node 14893 9 .leaf .leaf) .leaf) (.node 14903 3 .leaf .leaf)) (.node 14969 5 (.node 14967 9 .leaf .leaf) (.node 14973 4 .leaf .leaf))) (.node 15049 4 (.node 14981 1 (.node 14979 1 .leaf .leaf) (.node 14985 1 .leaf .leaf)) (.node 15055 2 (.node 15051 2 .leaf .leaf) (.node 15057 2 .leaf .leaf)))))) (.node 15471 1 (.node 15297 2 (.node 15149 1 (.node 15137 2 (.node 15131 3 (.node 15067 1 (.node 15063 1 .leaf .leaf) .leaf) (.node 15133 2 .leaf .leaf)) (.node 15143 1 (.node 15139 2 .leaf .leaf) (.node 15145 1 .leaf .leaf))) (.node 15225 1 (.node 15219 2 (.node 15215 2 (.node 15213 3 .leaf .leaf) .leaf) (.node 15221 2 .leaf .leaf)) (.node 15231 1 (.node 15227 1 .leaf .leaf) (.node 15295 3 .leaf .leaf)))) (.node 15385 2 (.node 15313 1 (.node 15307 1 (.node 15303 2 (.node 15301 2 .leaf .leaf) .leaf) (.node 15309 1 .leaf .leaf)) (.node 15379 2 (.node 15377 3 .leaf .leaf) (.node 15383 2 .leaf .leaf))) (.node 15459 3 (.node 15391 1 (.node 15389 1 .leaf .leaf) (.node 15395 1 .leaf .leaf)) (.node 15465 2 (.node 15461 2 .leaf .leaf) (.node 15467 2 .leaf .leaf))))) (.node 15705 3 (.node 15559 1 (.node 15547 2 (.node 15541 3 (.node 15477 1 (.node 15473 1 .leaf .leaf) .leaf) (.node 15543 2 .leaf .leaf)) (.node 15553 1 (.node 15549 2 .leaf .leaf) (.node 15555 1 .leaf .leaf))) (.node 15631 2 (.node 15625 2 (.node 15623 3 .leaf .leaf) (.node 15629 2 .leaf .leaf)) (.node 15637 1 (.node 15635 1 .leaf .leaf) (.node 15641 1 .leaf .leaf)))) (.node 15793 2 (.node 15719 1 (.node 15713 2 (.node 15711 2 (.node 15707 2 .leaf .leaf) .leaf) (.node 15717 1 .leaf .leaf)) (.node 15787 3 (.node 15723 1 .leaf .leaf) (.node 15789 2 .leaf .leaf))) (.node 15805 1 (.node 15799 1 (.node 15795 2 .leaf .leaf) (.node 15801 1 .leaf .leaf)) (.node 15871 2 (.node 15869 3 .leaf .leaf) (.node 15875 2 .leaf .leaf))))))) (.node 16695 2 (.node 16287 2 (.node 16115 3 (.node 15965 1 (.node 15953 2 (.node 15887 1 (.node 15883 1 (.node 15881 1 .leaf .leaf) .leaf) (.node 15951 3 .leaf .leaf)) (.node 15959 2 (.node 15957 2 .leaf .leaf) (.node 15963 1 .leaf .leaf))) (.node 16041 2 (.node 16035 2 (.node 16033 3 (.node 15969 1 .leaf .leaf) .leaf) (.node 16039 2 .leaf .leaf)) (.node 16047 1 (.node 16045 1 .leaf .leaf) (.node 16051 1 .leaf .leaf)))) (.node 16203 2 (.node 16129 1 (.node 16123 2 (.node 16121 2 (.node 16117 2 .leaf .leaf) .leaf) (.node 16127 1 .leaf .leaf)) (.node 16197 3 (.node 16133 1 .leaf .leaf) (.node 16199 2 .leaf .leaf))) (.node 16215 1 (.node 16209 1 (.node 16205 2 .leaf .leaf) (.node 16211 1 .leaf .leaf)) (.node 16281 2 (.node 16279 3 .leaf .leaf) (.node 16285 2 .leaf .leaf))))) (.node 16461 1 (.node 16375 1 (.node 16363 2 (.node 16297 1 (.node 16293 1 (.node 16291 1 .leaf .leaf) .leaf) (.node 16361 3 .leaf .leaf)) (.node 16369 2 (.node 16367 2 .leaf .leaf) (.node 16373 1 .leaf .leaf))) (.node 16449 2 (.node 16443 3 (.node 16379 1 .leaf .leaf) (.node 16445 2 .leaf .leaf)) (.node 16455 1 (.node 16451 2 .leaf .leaf) (.node 16457 1 .leaf .leaf)))) (.node 16609 2 (.node 16537 1 (.node 16531 2 (.node 16527 2 (.node 16525 3 .leaf .leaf) .leaf) (.node 16533 2 .leaf .leaf)) (.node 16543 1 (.node 16539 1 .leaf .leaf) (.node 16607 3 .leaf .leaf))) (.node 16621 1 (.node 16615 2 (.node 16613 2 .leaf .leaf) (.node 16619 1 .leaf .leaf)) (.node 16689 3 (.node 16625 1 .leaf .leaf) (.node 16691 2 .leaf .leaf)))))) (.node 17105 2 (.node 16871 1 (.node 16783 1 (.node 16771 3 (.node 16703 1 (.node 16701 1 (.node 16697 2 .leaf .leaf) .leaf) (.node 16707 1 .leaf .leaf)) (.node 16777 2 (.node 16773 2 .leaf .leaf) (.node 16779 2 .leaf .leaf))) (.node 16859 2 (.node 16853 3 (.node 16789 1 (.node 16785 1 .leaf .leaf) .leaf) (.node 16855 2 .leaf .leaf)) (.node 16865 1 (.node 16861 2 .leaf .leaf) (.node 16867 1 .leaf .leaf)))) (.node 17019 2 (.node 16947 1 (.node 16941 2 (.node 16937 2 (.node 16935 3 .leaf .leaf) .leaf) (.node 16943 2 .leaf .leaf)) (.node 16953 1 (.node 16949 1 .leaf .leaf) (.node 17017 3 .leaf .leaf))) (.node 17031 1 (.node 17025 2 (.node 17023 2 .leaf .leaf) (.node 17029 1 .leaf .leaf)) (.node 17099 3 (.node 17035 1 .leaf .leaf) (.node 17101 2 .leaf .leaf))))) (.node 17277 1 (.node 17193 1 (.node 17181 3 (.node 17113 1 (.node 17111 1 (.node 17107 2 .leaf .leaf) .leaf) (.node 17117 1 .leaf .leaf)) (.node 17187 2 (.node 17183 2 .leaf .leaf) (.node 17189 2 .leaf .leaf))) (.node 17265 2 (.node 17199 1 (.node 17195 1 .leaf .leaf) (.node 17263 3 .leaf .leaf)) (.node 17271 2 (.node 17269 2 .leaf .leaf) (.node 17275 1 .leaf .leaf)))) (.node 17427 3 (.node 17353 2 (.node 17347 2 (.node 17345 3 (.node 17281 1 .leaf .leaf) .leaf) (.node 17351 2 .leaf .leaf)) (.node 17359 1 (.node 17357 1 .leaf .leaf) (.node 17363 1 .leaf .leaf))) (.node 17439 1 (.node 17433 2 (.node 17429 2 .leaf .leaf) (.node 17435 2 .leaf .leaf)) (.node 17445 1 (.node 17441 1 .leaf .leaf) (.node 17509 3 .leaf .leaf)))))))) (.node 26118 3 (.node 18331 2 (.node 17921 2 (.node 17687 1 (.node 17599 2 (.node 17527 1 (.node 17521 1 (.node 17517 2 (.node 17515 2 .leaf .leaf) .leaf) (.node 17523 1 .leaf .leaf)) (.node 17593 2 (.node 17591 3 .leaf .leaf) (.node 17597 2 .leaf .leaf))) (.node 17675 2 (.node 17609 1 (.node 17605 1 (.node 17603 1 .leaf .leaf) .leaf) (.node 17673 3 .leaf .leaf)) (.node 17681 2 (.node 17679 2 .leaf .leaf) (.node 17685 1 .leaf .leaf)))) (.node 17837 3 (.node 17763 2 (.node 17757 2 (.node 17755 3 (.node 17691 1 .leaf .leaf) .leaf) (.node 17761 2 .leaf .leaf)) (.node 17769 1 (.node 17767 1 .leaf .leaf) (.node 17773 1 .leaf .leaf))) (.node 17849 1 (.node 17843 2 (.node 17839 2 .leaf .leaf) (.node 17845 2 .leaf .leaf)) (.node 17855 1 (.node 17851 1 .leaf .leaf) (.node 17919 3 .leaf .leaf))))) (.node 18097 1 (.node 18009 2 (.node 17937 1 (.node 17931 1 (.node 17927 2 (.node 17925 2 .leaf .leaf) .leaf) (.node 17933 1 .leaf .leaf)) (.node 18003 2 (.node 18001 3 .leaf .leaf) (.node 18007 2 .leaf .leaf))) (.node 18085 2 (.node 18019 1 (.node 18015 1 (.node 18013 1 .leaf .leaf) .leaf) (.node 18083 3 .leaf .leaf)) (.node 18091 2 (.node 18089 2 .leaf .leaf) (.node 18095 1 .leaf .leaf)))) (.node 18247 3 (.node 18173 2 (.node 18167 2 (.node 18165 3 (.node 18101 1 .leaf .leaf) .leaf) (.node 18171 2 .leaf .leaf)) (.node 18179 1 (.node 18177 1 .leaf .leaf) (.node 18183 1 .leaf .leaf))) (.node 18259 1 (.node 18253 2 (.node 18249 2 .leaf .leaf) (.node 18255 2 .leaf .leaf)) (.node 18265 1 (.node 18261 1 .leaf .leaf) (.node 18329 3 .leaf .leaf)))))) (.node 22273 1 (.node 18428 1 (.node 18414 2 (.node 18347 1 (.node 18341 1 (.node 18337 2 (.node 18335 2 .leaf .leaf) .leaf) (.node 18343 1 .leaf .leaf)) (.node 18411 3 (.node 18410 3 .leaf .leaf) (.node 18413 2 .leaf .leaf))) (.node 18422 1 (.node 18419 2 (.node 18417 2 (.node 18416 2 .leaf .leaf) .leaf) (.node 18420 1 .leaf .leaf)) (.node 18425 1 (.node 18423 1 .leaf .leaf) (.node 18426 1 .leaf .leaf)))) (.node 22203 2 (.node 22191 5 (.node 22185 5 (.node 22183 7 (.node 18429 1 .leaf .leaf) .leaf) (.node 22189 4 .leaf .leaf)) (.node 22197 2 (.node 22195 2 .leaf .leaf) (.node 22201 1 .leaf .leaf))) (.node 22215 1 (.node 22209 1 (.node 22207 1 .leaf .leaf) (.node 22213 1 .leaf .leaf)) (.node 22267 1 (.node 22265 4 .leaf .leaf) (.node 22271 2 .leaf .leaf))))) (.node 25906 2 (.node 25882 4 (.node 22347 1 (.node 22291 2 (.node 22285 1 (.node 22279 1 .leaf .leaf) .leaf) (.node 22297 1 .leaf .leaf)) (.node 25876 12 (.node 25872 22 .leaf .leaf) (.node 25878 10 .leaf .leaf))) (.node 25894 3 (.node 25888 3 (.node 25884 4 .leaf .leaf) (.node 25890 2 .leaf .leaf)) (.node 25900 2 (.node 25896 2 .leaf .leaf) (.node 25902 3 .leaf .leaf)))) (.node 25988 1 (.node 25964 2 (.node 25958 10 (.node 25954 14 (.node 25908 3 .leaf .leaf) .leaf) (.node 25960 2 .leaf .leaf)) (.node 25970 3 (.node 25966 2 .leaf .leaf) (.node 25972 1 .leaf .leaf))) (.node 26046 1 (.node 26040 2 (.node 26036 12 .leaf .leaf) (.node 26042 1 .leaf .leaf)) (.node 26052 1 (.node 26048 1 .leaf .leaf) (.node 26054 1 .leaf .leaf))))))) (.node 26874 1 (.node 26528 2 (.node 26294 1 (.node 26206 1 (.node 26134 1 (.node 26128 1 (.node 26124 1 (.node 26122 2 .leaf .leaf) .leaf) (.node 26130 1 .leaf .leaf)) (.node 26200 2 (.node 26136 3 .leaf .leaf) (.node 26204 2 .leaf .leaf))) (.node 26282 2 (.node 26216 1 (.node 26212 1 (.node 26210 1 .leaf .leaf) .leaf) (.node 26218 1 .leaf .leaf)) (.node 26288 1 (.node 26286 2 .leaf .leaf) (.node 26292 1 .leaf .leaf)))) (.node 26382 1 (.node 26370 1 (.node 26364 2 (.node 26300 1 (.node 26298 1 .leaf .leaf) .leaf) (.node 26368 2 .leaf .leaf)) (.node 26376 1 (.node 26374 1 .leaf .leaf) (.node 26380 1 .leaf .leaf))) (.node 26456 1 (.node 26450 2 (.node 26446 2 .leaf .leaf) (.node 26452 1 .leaf .leaf)) (.node 26462 1 (.node 26458 1 .leaf .leaf) (.node 26464 1 .leaf .leaf))))) (.node 26702 1 (.node 26616 1 (.node 26544 1 (.node 26538 1 (.node 26534 1 (.node 26532 2 .leaf .leaf) .leaf) (.node 26540 1 .leaf .leaf)) (.node 26610 2 (.node 26546 1 .leaf .leaf) (.node 26614 2 .leaf .leaf))) (.node 26628 1 (.node 26622 1 (.node 26620 1 .leaf .leaf) (.node 26626 1 .leaf .leaf)) (.node 26696 2 (.node 26692 2 .leaf .leaf) (.node 26698 1 .leaf .leaf)))) (.node 26790 1 (.node 26778 2 (.node 26710 1 (.node 26708 1 (.node 26704 1 .leaf .leaf) .leaf) (.node 26774 2 .leaf .leaf)) (.node 26784 1 (.node 26780 1 .leaf .leaf) (.node 26786 1 .leaf .leaf))) (.node 26862 1 (.node 26856 2 (.node 26792 1 .leaf .leaf) (.node 26860 2 .leaf .leaf)) (.node 26868 1 (.node 26866 1 .leaf .leaf) (.node 26872 1 .leaf .leaf)))))) (.node 27284 1 (.node 27112 1 (.node 27024 2 (.node 26950 1 (.node 26944 1 (.node 26942 2 (.node 26938 2 .leaf .leaf) .leaf) (.node 26948 1 .leaf .leaf)) (.node 26956 1 (.node 26954 1 .leaf .leaf) (.node 27020 2 .leaf .leaf))) (.node 27038 1 (.node 27032 1 (.node 27030 1 (.node 27026 1 .leaf .leaf) .leaf) (.node 27036 1 .leaf .leaf)) (.node 27106 2 (.node 27102 2 .leaf .leaf) (.node 27108 1 .leaf .leaf)))) (.node 27200 1 (.node 27188 2 (.node 27120 1 (.node 27118 1 (.node 27114 1 .leaf .leaf) .leaf) (.node 27184 2 .leaf .leaf)) (.node 27194 1 (.node 27190 1 .leaf .leaf) (.node 27196 1 .leaf .leaf))) (.node 27272 1 (.node 27266 2 (.node 27202 1 .leaf .leaf) (.node 27270 2 .leaf .leaf)) (.node 27278 1 (.node 27276 1 .leaf .leaf) (.node 27282 1 .leaf .leaf))))) (.node 27518 1 (.node 27434 2 (.node 27360 1 (.node 27354 1 (.node 27352 2 (.node 27348 2 .leaf .leaf) .leaf) (.node 27358 1 .leaf .leaf)) (.node 27366 1 (.node 27364 1 .leaf .leaf) (.node 27430 2 .leaf .leaf))) (.node 27446 1 (.node 27440 1 (.node 27436 1 .leaf .leaf) (.node 27442 1 .leaf .leaf)) (.node 27512 2 (.node 27448 1 .leaf .leaf) (.node 27516 2 .leaf .leaf)))) (.node 27606 1 (.node 27594 2 (.node 27528 1 (.node 27524 1 (.node 27522 1 .leaf .leaf) .leaf) (.node 27530 1 .leaf .leaf)) (.node 27600 1 (.node 27598 2 .leaf .leaf) (.node 27604 1 .leaf .leaf))) (.node 27680 2 (.node 27612 1 (.node 27610 1 .leaf .leaf) (.node 27676 2 .leaf .leaf)) (.node 27686 1 (.node 27682 1 .leaf .leaf) (.node 27688 1 .leaf .leaf)))))))))
private def tnaf4QuintTree_L_L_L_R : RankBst := (.node 48768 1 (.node 29328 1 (.node 28512 1 (.node 28102 1 (.node 27928 1 (.node 27840 2 (.node 27768 1 (.node 27762 2 (.node 27758 2 (.node 27694 1 .leaf .leaf) .leaf) (.node 27764 1 .leaf .leaf)) (.node 27774 1 (.node 27770 1 .leaf .leaf) (.node 27776 1 .leaf .leaf))) (.node 27856 1 (.node 27850 1 (.node 27846 1 (.node 27844 2 .leaf .leaf) .leaf) (.node 27852 1 .leaf .leaf)) (.node 27922 2 (.node 27858 1 .leaf .leaf) (.node 27926 2 .leaf .leaf)))) (.node 28016 1 (.node 28004 2 (.node 27938 1 (.node 27934 1 (.node 27932 1 .leaf .leaf) .leaf) (.node 27940 1 .leaf .leaf)) (.node 28010 1 (.node 28008 2 .leaf .leaf) (.node 28014 1 .leaf .leaf))) (.node 28090 2 (.node 28022 1 (.node 28020 1 .leaf .leaf) (.node 28086 2 .leaf .leaf)) (.node 28096 1 (.node 28092 1 .leaf .leaf) (.node 28098 1 .leaf .leaf))))) (.node 28338 1 (.node 28250 2 (.node 28178 1 (.node 28172 2 (.node 28168 2 (.node 28104 1 .leaf .leaf) .leaf) (.node 28174 1 .leaf .leaf)) (.node 28184 1 (.node 28180 1 .leaf .leaf) (.node 28186 1 .leaf .leaf))) (.node 28266 1 (.node 28260 1 (.node 28256 1 (.node 28254 2 .leaf .leaf) .leaf) (.node 28262 1 .leaf .leaf)) (.node 28332 2 (.node 28268 1 .leaf .leaf) (.node 28336 2 .leaf .leaf)))) (.node 28426 1 (.node 28414 2 (.node 28348 1 (.node 28344 1 (.node 28342 1 .leaf .leaf) .leaf) (.node 28350 1 .leaf .leaf)) (.node 28420 1 (.node 28418 2 .leaf .leaf) (.node 28424 1 .leaf .leaf))) (.node 28500 2 (.node 28432 1 (.node 28430 1 .leaf .leaf) (.node 28496 2 .leaf .leaf)) (.node 28506 1 (.node 28502 1 .leaf .leaf) (.node 28508 1 .leaf .leaf)))))) (.node 28922 1 (.node 28748 1 (.node 28660 2 (.node 28588 1 (.node 28582 2 (.node 28578 2 (.node 28514 1 .leaf .leaf) .leaf) (.node 28584 1 .leaf .leaf)) (.node 28594 1 (.node 28590 1 .leaf .leaf) (.node 28596 1 .leaf .leaf))) (.node 28676 1 (.node 28670 1 (.node 28666 1 (.node 28664 2 .leaf .leaf) .leaf) (.node 28672 1 .leaf .leaf)) (.node 28742 2 (.node 28678 1 .leaf .leaf) (.node 28746 2 .leaf .leaf)))) (.node 28836 1 (.node 28824 2 (.node 28758 1 (.node 28754 1 (.node 28752 1 .leaf .leaf) .leaf) (.node 28760 1 .leaf .leaf)) (.node 28830 1 (.node 28828 2 .leaf .leaf) (.node 28834 1 .leaf .leaf))) (.node 28910 2 (.node 28842 1 (.node 28840 1 .leaf .leaf) (.node 28906 2 .leaf .leaf)) (.node 28916 1 (.node 28912 1 .leaf .leaf) (.node 28918 1 .leaf .leaf))))) (.node 29156 2 (.node 29070 2 (.node 28998 1 (.node 28992 2 (.node 28988 2 (.node 28924 1 .leaf .leaf) .leaf) (.node 28994 1 .leaf .leaf)) (.node 29004 1 (.node 29000 1 .leaf .leaf) (.node 29006 1 .leaf .leaf))) (.node 29082 1 (.node 29076 1 (.node 29074 2 .leaf .leaf) (.node 29080 1 .leaf .leaf)) (.node 29088 1 (.node 29086 1 .leaf .leaf) (.node 29152 2 .leaf .leaf)))) (.node 29244 1 (.node 29170 1 (.node 29164 1 (.node 29162 1 (.node 29158 1 .leaf .leaf) .leaf) (.node 29168 1 .leaf .leaf)) (.node 29238 2 (.node 29234 2 .leaf .leaf) (.node 29240 1 .leaf .leaf))) (.node 29316 2 (.node 29250 1 (.node 29246 1 .leaf .leaf) (.node 29252 1 .leaf .leaf)) (.node 29322 1 (.node 29320 2 .leaf .leaf) (.node 29326 1 .leaf .leaf))))))) (.node 48030 3 (.node 33338 3 (.node 29492 1 (.node 29416 1 (.node 29404 1 (.node 29398 2 (.node 29334 1 (.node 29332 1 .leaf .leaf) .leaf) (.node 29402 2 .leaf .leaf)) (.node 29410 1 (.node 29408 1 .leaf .leaf) (.node 29414 1 .leaf .leaf))) (.node 29486 1 (.node 29483 2 (.node 29481 2 (.node 29480 2 .leaf .leaf) .leaf) (.node 29484 2 .leaf .leaf)) (.node 29489 1 (.node 29487 1 .leaf .leaf) (.node 29490 1 .leaf .leaf)))) (.node 33262 7 (.node 29499 1 (.node 29496 1 (.node 29495 1 (.node 29493 1 .leaf .leaf) .leaf) (.node 29498 1 .leaf .leaf)) (.node 33256 5 (.node 33252 25 .leaf .leaf) (.node 33258 6 .leaf .leaf))) (.node 33274 2 (.node 33268 3 (.node 33264 3 .leaf .leaf) (.node 33270 2 .leaf .leaf)) (.node 33280 2 (.node 33276 3 .leaf .leaf) (.node 33334 16 .leaf .leaf))))) (.node 37027 1 (.node 36945 3 (.node 33358 2 (.node 33350 1 (.node 33346 2 (.node 33340 2 .leaf .leaf) .leaf) (.node 33352 1 .leaf .leaf)) (.node 33498 3 (.node 33416 5 .leaf .leaf) (.node 36943 16 .leaf .leaf))) (.node 36957 1 (.node 36951 1 (.node 36949 6 .leaf .leaf) (.node 36955 2 .leaf .leaf)) (.node 36975 1 (.node 36973 1 .leaf .leaf) (.node 37025 2 .leaf .leaf)))) (.node 44405 1 (.node 44325 2 (.node 37049 1 (.node 37037 1 (.node 37031 1 .leaf .leaf) .leaf) (.node 44323 3 .leaf .leaf)) (.node 44341 1 (.node 44331 1 .leaf .leaf) (.node 44353 1 .leaf .leaf))) (.node 48018 4 (.node 48012 58 (.node 44411 1 .leaf .leaf) (.node 48016 39 .leaf .leaf)) (.node 48024 4 (.node 48022 6 .leaf .leaf) (.node 48028 4 .leaf .leaf)))))) (.node 48422 3 (.node 48188 1 (.node 48100 4 (.node 48046 2 (.node 48040 8 (.node 48036 4 (.node 48034 5 .leaf .leaf) .leaf) (.node 48042 4 .leaf .leaf)) (.node 48094 14 (.node 48048 2 .leaf .leaf) (.node 48098 5 .leaf .leaf))) (.node 48176 4 (.node 48110 3 (.node 48106 2 (.node 48104 3 .leaf .leaf) .leaf) (.node 48112 2 .leaf .leaf)) (.node 48182 3 (.node 48180 2 .leaf .leaf) (.node 48186 1 .leaf .leaf)))) (.node 48276 2 (.node 48264 2 (.node 48258 4 (.node 48194 1 (.node 48192 1 .leaf .leaf) .leaf) (.node 48262 2 .leaf .leaf)) (.node 48270 1 (.node 48268 1 .leaf .leaf) (.node 48274 1 .leaf .leaf))) (.node 48350 1 (.node 48344 2 (.node 48340 3 .leaf .leaf) (.node 48346 2 .leaf .leaf)) (.node 48356 1 (.node 48352 1 .leaf .leaf) (.node 48358 1 .leaf .leaf))))) (.node 48596 1 (.node 48510 2 (.node 48438 1 (.node 48432 1 (.node 48428 2 (.node 48426 2 .leaf .leaf) .leaf) (.node 48434 1 .leaf .leaf)) (.node 48504 3 (.node 48440 1 .leaf .leaf) (.node 48508 2 .leaf .leaf))) (.node 48522 1 (.node 48516 1 (.node 48514 1 .leaf .leaf) (.node 48520 1 .leaf .leaf)) (.node 48590 2 (.node 48586 3 .leaf .leaf) (.node 48592 2 .leaf .leaf)))) (.node 48684 1 (.node 48672 2 (.node 48604 1 (.node 48602 1 (.node 48598 1 .leaf .leaf) .leaf) (.node 48668 3 .leaf .leaf)) (.node 48678 1 (.node 48674 2 .leaf .leaf) (.node 48680 1 .leaf .leaf))) (.node 48756 2 (.node 48750 3 (.node 48686 1 .leaf .leaf) (.node 48754 2 .leaf .leaf)) (.node 48762 1 (.node 48760 1 .leaf .leaf) (.node 48766 1 .leaf .leaf)))))))) (.node 50402 1 (.node 49586 1 (.node 49178 1 (.node 49006 1 (.node 48918 2 (.node 48844 1 (.node 48838 2 (.node 48836 2 (.node 48832 3 .leaf .leaf) .leaf) (.node 48842 1 .leaf .leaf)) (.node 48850 1 (.node 48848 1 .leaf .leaf) (.node 48914 3 .leaf .leaf))) (.node 48932 1 (.node 48926 1 (.node 48924 1 (.node 48920 2 .leaf .leaf) .leaf) (.node 48930 1 .leaf .leaf)) (.node 49000 2 (.node 48996 3 .leaf .leaf) (.node 49002 2 .leaf .leaf)))) (.node 49094 1 (.node 49082 2 (.node 49014 1 (.node 49012 1 (.node 49008 1 .leaf .leaf) .leaf) (.node 49078 3 .leaf .leaf)) (.node 49088 1 (.node 49084 2 .leaf .leaf) (.node 49090 1 .leaf .leaf))) (.node 49166 2 (.node 49160 3 (.node 49096 1 .leaf .leaf) (.node 49164 2 .leaf .leaf)) (.node 49172 1 (.node 49170 1 .leaf .leaf) (.node 49176 1 .leaf .leaf))))) (.node 49412 2 (.node 49328 2 (.node 49254 1 (.node 49248 2 (.node 49246 2 (.node 49242 3 .leaf .leaf) .leaf) (.node 49252 1 .leaf .leaf)) (.node 49260 1 (.node 49258 1 .leaf .leaf) (.node 49324 3 .leaf .leaf))) (.node 49340 1 (.node 49334 1 (.node 49330 2 .leaf .leaf) (.node 49336 1 .leaf .leaf)) (.node 49406 3 (.node 49342 1 .leaf .leaf) (.node 49410 2 .leaf .leaf)))) (.node 49500 1 (.node 49488 3 (.node 49422 1 (.node 49418 1 (.node 49416 1 .leaf .leaf) .leaf) (.node 49424 1 .leaf .leaf)) (.node 49494 2 (.node 49492 2 .leaf .leaf) (.node 49498 1 .leaf .leaf))) (.node 49574 2 (.node 49506 1 (.node 49504 1 .leaf .leaf) (.node 49570 3 .leaf .leaf)) (.node 49580 1 (.node 49576 2 .leaf .leaf) (.node 49582 1 .leaf .leaf)))))) (.node 49996 1 (.node 49822 2 (.node 49734 3 (.node 49662 1 (.node 49656 2 (.node 49652 3 (.node 49588 1 .leaf .leaf) .leaf) (.node 49658 2 .leaf .leaf)) (.node 49668 1 (.node 49664 1 .leaf .leaf) (.node 49670 1 .leaf .leaf))) (.node 49750 1 (.node 49744 1 (.node 49740 2 (.node 49738 2 .leaf .leaf) .leaf) (.node 49746 1 .leaf .leaf)) (.node 49816 3 (.node 49752 1 .leaf .leaf) (.node 49820 2 .leaf .leaf)))) (.node 49910 1 (.node 49898 3 (.node 49832 1 (.node 49828 1 (.node 49826 1 .leaf .leaf) .leaf) (.node 49834 1 .leaf .leaf)) (.node 49904 2 (.node 49902 2 .leaf .leaf) (.node 49908 1 .leaf .leaf))) (.node 49984 2 (.node 49916 1 (.node 49914 1 .leaf .leaf) (.node 49980 3 .leaf .leaf)) (.node 49990 1 (.node 49986 2 .leaf .leaf) (.node 49992 1 .leaf .leaf))))) (.node 50230 2 (.node 50144 3 (.node 50072 1 (.node 50066 2 (.node 50062 3 (.node 49998 1 .leaf .leaf) .leaf) (.node 50068 2 .leaf .leaf)) (.node 50078 1 (.node 50074 1 .leaf .leaf) (.node 50080 1 .leaf .leaf))) (.node 50156 1 (.node 50150 2 (.node 50148 2 .leaf .leaf) (.node 50154 1 .leaf .leaf)) (.node 50162 1 (.node 50160 1 .leaf .leaf) (.node 50226 3 .leaf .leaf)))) (.node 50318 1 (.node 50244 1 (.node 50238 1 (.node 50236 1 (.node 50232 2 .leaf .leaf) .leaf) (.node 50242 1 .leaf .leaf)) (.node 50312 2 (.node 50308 3 .leaf .leaf) (.node 50314 2 .leaf .leaf))) (.node 50390 3 (.node 50324 1 (.node 50320 1 .leaf .leaf) (.node 50326 1 .leaf .leaf)) (.node 50396 2 (.node 50394 2 .leaf .leaf) (.node 50400 1 .leaf .leaf))))))) (.node 51220 1 (.node 50812 1 (.node 50640 2 (.node 50490 1 (.node 50478 2 (.node 50472 3 (.node 50408 1 (.node 50406 1 .leaf .leaf) .leaf) (.node 50476 2 .leaf .leaf)) (.node 50484 1 (.node 50482 1 .leaf .leaf) (.node 50488 1 .leaf .leaf))) (.node 50566 1 (.node 50560 2 (.node 50558 2 (.node 50554 3 .leaf .leaf) .leaf) (.node 50564 1 .leaf .leaf)) (.node 50572 1 (.node 50570 1 .leaf .leaf) (.node 50636 3 .leaf .leaf)))) (.node 50728 1 (.node 50654 1 (.node 50648 1 (.node 50646 1 (.node 50642 2 .leaf .leaf) .leaf) (.node 50652 1 .leaf .leaf)) (.node 50722 2 (.node 50718 3 .leaf .leaf) (.node 50724 2 .leaf .leaf))) (.node 50800 3 (.node 50734 1 (.node 50730 1 .leaf .leaf) (.node 50736 1 .leaf .leaf)) (.node 50806 2 (.node 50804 2 .leaf .leaf) (.node 50810 1 .leaf .leaf))))) (.node 51046 3 (.node 50900 1 (.node 50888 2 (.node 50882 3 (.node 50818 1 (.node 50816 1 .leaf .leaf) .leaf) (.node 50886 2 .leaf .leaf)) (.node 50894 1 (.node 50892 1 .leaf .leaf) (.node 50898 1 .leaf .leaf))) (.node 50974 1 (.node 50968 2 (.node 50964 3 .leaf .leaf) (.node 50970 2 .leaf .leaf)) (.node 50980 1 (.node 50976 1 .leaf .leaf) (.node 50982 1 .leaf .leaf)))) (.node 51134 2 (.node 51062 1 (.node 51056 1 (.node 51052 2 (.node 51050 2 .leaf .leaf) .leaf) (.node 51058 1 .leaf .leaf)) (.node 51128 3 (.node 51064 1 .leaf .leaf) (.node 51132 2 .leaf .leaf))) (.node 51146 1 (.node 51140 1 (.node 51138 1 .leaf .leaf) (.node 51144 1 .leaf .leaf)) (.node 51214 2 (.node 51210 3 .leaf .leaf) (.node 51216 2 .leaf .leaf)))))) (.node 51624 2 (.node 51456 3 (.node 51308 1 (.node 51296 2 (.node 51228 1 (.node 51226 1 (.node 51222 1 .leaf .leaf) .leaf) (.node 51292 3 .leaf .leaf)) (.node 51302 1 (.node 51298 2 .leaf .leaf) (.node 51304 1 .leaf .leaf))) (.node 51384 1 (.node 51378 2 (.node 51374 3 (.node 51310 1 .leaf .leaf) .leaf) (.node 51380 2 .leaf .leaf)) (.node 51390 1 (.node 51386 1 .leaf .leaf) (.node 51392 1 .leaf .leaf)))) (.node 51544 2 (.node 51472 1 (.node 51466 1 (.node 51462 2 (.node 51460 2 .leaf .leaf) .leaf) (.node 51468 1 .leaf .leaf)) (.node 51538 3 (.node 51474 1 .leaf .leaf) (.node 51542 2 .leaf .leaf))) (.node 51556 1 (.node 51550 1 (.node 51548 1 .leaf .leaf) (.node 51554 1 .leaf .leaf)) (.node 51621 2 (.node 51620 3 .leaf .leaf) (.node 51623 2 .leaf .leaf))))) (.node 55410 2 (.node 51638 1 (.node 51632 1 (.node 51629 2 (.node 51627 2 (.node 51626 2 .leaf .leaf) .leaf) (.node 51630 1 .leaf .leaf)) (.node 51635 1 (.node 51633 1 .leaf .leaf) (.node 51636 1 .leaf .leaf))) (.node 55398 5 (.node 55392 19 (.node 51639 1 .leaf .leaf) (.node 55396 13 .leaf .leaf)) (.node 55404 3 (.node 55402 4 .leaf .leaf) (.node 55408 2 .leaf .leaf)))) (.node 55560 1 (.node 55478 2 (.node 55420 2 (.node 55416 1 (.node 55414 2 .leaf .leaf) .leaf) (.node 55474 6 .leaf .leaf)) (.node 55490 1 (.node 55480 2 .leaf .leaf) (.node 55556 2 .leaf .leaf))) (.node 55644 1 (.node 55638 1 (.node 55562 3 .leaf .leaf) (.node 55642 1 .leaf .leaf)) (.node 55724 1 (.node 55720 1 .leaf .leaf) (.node 55726 1 .leaf .leaf)))))))))
private def tnaf4QuintTree_L_L_L : RankBst := (.node 27692 1 tnaf4QuintTree_L_L_L_L tnaf4QuintTree_L_L_L_R)
private def tnaf4QuintTree_L_L_R_L : RankBst := (.node 60737 1 (.node 59167 8 (.node 57692 1 (.node 56710 1 (.node 56294 1 (.node 56048 1 (.node 55890 1 (.node 55884 1 (.node 55808 1 (.node 55806 1 .leaf .leaf) .leaf) (.node 55888 1 .leaf .leaf)) (.node 55970 1 (.node 55966 1 .leaf .leaf) (.node 55972 1 .leaf .leaf))) (.node 56136 1 (.node 56130 1 (.node 56054 1 (.node 56052 1 .leaf .leaf) .leaf) (.node 56134 1 .leaf .leaf)) (.node 56216 1 (.node 56212 1 .leaf .leaf) (.node 56218 1 .leaf .leaf)))) (.node 56540 1 (.node 56382 1 (.node 56376 1 (.node 56300 1 (.node 56298 1 .leaf .leaf) .leaf) (.node 56380 1 .leaf .leaf)) (.node 56462 1 (.node 56458 1 .leaf .leaf) (.node 56464 1 .leaf .leaf))) (.node 56626 1 (.node 56546 1 (.node 56544 1 .leaf .leaf) (.node 56622 1 .leaf .leaf)) (.node 56704 1 (.node 56628 1 .leaf .leaf) (.node 56708 1 .leaf .leaf))))) (.node 57202 1 (.node 56956 1 (.node 56872 1 (.node 56792 1 (.node 56790 1 (.node 56786 1 .leaf .leaf) .leaf) (.node 56868 1 .leaf .leaf)) (.node 56950 1 (.node 56874 1 .leaf .leaf) (.node 56954 1 .leaf .leaf))) (.node 57118 1 (.node 57038 1 (.node 57036 1 (.node 57032 1 .leaf .leaf) .leaf) (.node 57114 1 .leaf .leaf)) (.node 57196 1 (.node 57120 1 .leaf .leaf) (.node 57200 1 .leaf .leaf)))) (.node 57448 1 (.node 57364 1 (.node 57284 1 (.node 57282 1 (.node 57278 1 .leaf .leaf) .leaf) (.node 57360 1 .leaf .leaf)) (.node 57442 1 (.node 57366 1 .leaf .leaf) (.node 57446 1 .leaf .leaf))) (.node 57606 1 (.node 57528 1 (.node 57524 1 .leaf .leaf) (.node 57530 1 .leaf .leaf)) (.node 57612 1 (.node 57610 1 .leaf .leaf) (.node 57688 1 .leaf .leaf)))))) (.node 58672 1 (.node 58184 1 (.node 57938 1 (.node 57852 1 (.node 57774 1 (.node 57770 1 (.node 57694 1 .leaf .leaf) .leaf) (.node 57776 1 .leaf .leaf)) (.node 57858 1 (.node 57856 1 .leaf .leaf) (.node 57934 1 .leaf .leaf))) (.node 58098 1 (.node 58020 1 (.node 58016 1 (.node 57940 1 .leaf .leaf) .leaf) (.node 58022 1 .leaf .leaf)) (.node 58104 1 (.node 58102 1 .leaf .leaf) (.node 58180 1 .leaf .leaf)))) (.node 58430 1 (.node 58344 1 (.node 58266 1 (.node 58262 1 (.node 58186 1 .leaf .leaf) .leaf) (.node 58268 1 .leaf .leaf)) (.node 58350 1 (.node 58348 1 .leaf .leaf) (.node 58426 1 .leaf .leaf))) (.node 58514 1 (.node 58508 1 (.node 58432 1 .leaf .leaf) (.node 58512 1 .leaf .leaf)) (.node 58594 1 (.node 58590 1 .leaf .leaf) (.node 58596 1 .leaf .leaf))))) (.node 59007 1 (.node 58918 1 (.node 58760 1 (.node 58754 1 (.node 58678 1 (.node 58676 1 .leaf .leaf) .leaf) (.node 58758 1 .leaf .leaf)) (.node 58840 1 (.node 58836 1 .leaf .leaf) (.node 58842 1 .leaf .leaf))) (.node 59001 1 (.node 58924 1 (.node 58922 1 .leaf .leaf) (.node 59000 1 .leaf .leaf)) (.node 59004 1 (.node 59003 1 .leaf .leaf) (.node 59006 1 .leaf .leaf)))) (.node 59103 9 (.node 59091 7 (.node 59085 8 (.node 59083 28 (.node 59009 1 .leaf .leaf) .leaf) (.node 59089 13 .leaf .leaf)) (.node 59097 5 (.node 59095 7 .leaf .leaf) (.node 59101 8 .leaf .leaf))) (.node 59115 7 (.node 59109 5 (.node 59107 6 .leaf .leaf) (.node 59113 7 .leaf .leaf)) (.node 59121 2 (.node 59119 5 .leaf .leaf) (.node 59165 14 .leaf .leaf))))))) (.node 59921 1 (.node 59575 2 (.node 59341 1 (.node 59253 1 (.node 59183 1 (.node 59177 2 (.node 59173 3 (.node 59171 4 .leaf .leaf) .leaf) (.node 59179 3 .leaf .leaf)) (.node 59247 8 (.node 59189 1 .leaf .leaf) (.node 59249 3 .leaf .leaf))) (.node 59329 2 (.node 59261 1 (.node 59259 1 (.node 59255 1 .leaf .leaf) .leaf) (.node 59265 1 .leaf .leaf)) (.node 59335 1 (.node 59331 2 .leaf .leaf) (.node 59337 1 .leaf .leaf)))) (.node 59429 1 (.node 59417 1 (.node 59411 2 (.node 59347 1 (.node 59343 1 .leaf .leaf) .leaf) (.node 59413 2 .leaf .leaf)) (.node 59423 1 (.node 59419 1 .leaf .leaf) (.node 59425 1 .leaf .leaf))) (.node 59501 1 (.node 59495 2 (.node 59493 2 .leaf .leaf) (.node 59499 1 .leaf .leaf)) (.node 59507 1 (.node 59505 1 .leaf .leaf) (.node 59511 1 .leaf .leaf))))) (.node 59747 1 (.node 59663 1 (.node 59589 1 (.node 59583 1 (.node 59581 1 (.node 59577 2 .leaf .leaf) .leaf) (.node 59587 1 .leaf .leaf)) (.node 59657 2 (.node 59593 1 .leaf .leaf) (.node 59659 2 .leaf .leaf))) (.node 59675 1 (.node 59669 1 (.node 59665 1 .leaf .leaf) (.node 59671 1 .leaf .leaf)) (.node 59741 2 (.node 59739 2 .leaf .leaf) (.node 59745 1 .leaf .leaf)))) (.node 59835 1 (.node 59823 2 (.node 59757 1 (.node 59753 1 (.node 59751 1 .leaf .leaf) .leaf) (.node 59821 2 .leaf .leaf)) (.node 59829 1 (.node 59827 1 .leaf .leaf) (.node 59833 1 .leaf .leaf))) (.node 59909 1 (.node 59903 2 (.node 59839 1 .leaf .leaf) (.node 59905 2 .leaf .leaf)) (.node 59915 1 (.node 59911 1 .leaf .leaf) (.node 59917 1 .leaf .leaf)))))) (.node 60331 1 (.node 60157 1 (.node 60069 2 (.node 59997 1 (.node 59991 1 (.node 59987 2 (.node 59985 2 .leaf .leaf) .leaf) (.node 59993 1 .leaf .leaf)) (.node 60003 1 (.node 59999 1 .leaf .leaf) (.node 60067 2 .leaf .leaf))) (.node 60085 1 (.node 60079 1 (.node 60075 1 (.node 60073 1 .leaf .leaf) .leaf) (.node 60081 1 .leaf .leaf)) (.node 60151 2 (.node 60149 2 .leaf .leaf) (.node 60155 1 .leaf .leaf)))) (.node 60245 1 (.node 60233 2 (.node 60167 1 (.node 60163 1 (.node 60161 1 .leaf .leaf) .leaf) (.node 60231 2 .leaf .leaf)) (.node 60239 1 (.node 60237 1 .leaf .leaf) (.node 60243 1 .leaf .leaf))) (.node 60319 1 (.node 60313 2 (.node 60249 1 .leaf .leaf) (.node 60315 2 .leaf .leaf)) (.node 60325 1 (.node 60321 1 .leaf .leaf) (.node 60327 1 .leaf .leaf))))) (.node 60565 1 (.node 60479 2 (.node 60407 1 (.node 60401 1 (.node 60397 2 (.node 60395 2 .leaf .leaf) .leaf) (.node 60403 1 .leaf .leaf)) (.node 60413 1 (.node 60409 1 .leaf .leaf) (.node 60477 2 .leaf .leaf))) (.node 60491 1 (.node 60485 1 (.node 60483 1 .leaf .leaf) (.node 60489 1 .leaf .leaf)) (.node 60559 2 (.node 60495 1 .leaf .leaf) (.node 60561 2 .leaf .leaf)))) (.node 60653 1 (.node 60641 2 (.node 60573 1 (.node 60571 1 (.node 60567 1 .leaf .leaf) .leaf) (.node 60577 1 .leaf .leaf)) (.node 60647 1 (.node 60643 2 .leaf .leaf) (.node 60649 1 .leaf .leaf))) (.node 60725 2 (.node 60659 1 (.node 60655 1 .leaf .leaf) (.node 60723 2 .leaf .leaf)) (.node 60731 1 (.node 60729 1 .leaf .leaf) (.node 60735 1 .leaf .leaf)))))))) (.node 62375 1 (.node 61557 1 (.node 61147 1 (.node 60975 1 (.node 60887 2 (.node 60813 1 (.node 60807 2 (.node 60805 2 (.node 60741 1 .leaf .leaf) .leaf) (.node 60811 1 .leaf .leaf)) (.node 60819 1 (.node 60817 1 .leaf .leaf) (.node 60823 1 .leaf .leaf))) (.node 60901 1 (.node 60895 1 (.node 60893 1 (.node 60889 2 .leaf .leaf) .leaf) (.node 60899 1 .leaf .leaf)) (.node 60969 2 (.node 60905 1 .leaf .leaf) (.node 60971 2 .leaf .leaf)))) (.node 61063 1 (.node 61051 2 (.node 60983 1 (.node 60981 1 (.node 60977 1 .leaf .leaf) .leaf) (.node 60987 1 .leaf .leaf)) (.node 61057 1 (.node 61053 2 .leaf .leaf) (.node 61059 1 .leaf .leaf))) (.node 61135 2 (.node 61069 1 (.node 61065 1 .leaf .leaf) (.node 61133 2 .leaf .leaf)) (.node 61141 1 (.node 61139 1 .leaf .leaf) (.node 61145 1 .leaf .leaf))))) (.node 61385 1 (.node 61297 2 (.node 61223 1 (.node 61217 2 (.node 61215 2 (.node 61151 1 .leaf .leaf) .leaf) (.node 61221 1 .leaf .leaf)) (.node 61229 1 (.node 61227 1 .leaf .leaf) (.node 61233 1 .leaf .leaf))) (.node 61311 1 (.node 61305 1 (.node 61303 1 (.node 61299 2 .leaf .leaf) .leaf) (.node 61309 1 .leaf .leaf)) (.node 61379 2 (.node 61315 1 .leaf .leaf) (.node 61381 2 .leaf .leaf)))) (.node 61473 1 (.node 61461 2 (.node 61393 1 (.node 61391 1 (.node 61387 1 .leaf .leaf) .leaf) (.node 61397 1 .leaf .leaf)) (.node 61467 1 (.node 61463 2 .leaf .leaf) (.node 61469 1 .leaf .leaf))) (.node 61545 2 (.node 61479 1 (.node 61475 1 .leaf .leaf) (.node 61543 2 .leaf .leaf)) (.node 61551 1 (.node 61549 1 .leaf .leaf) (.node 61555 1 .leaf .leaf)))))) (.node 61967 1 (.node 61795 1 (.node 61707 2 (.node 61633 1 (.node 61627 2 (.node 61625 2 (.node 61561 1 .leaf .leaf) .leaf) (.node 61631 1 .leaf .leaf)) (.node 61639 1 (.node 61637 1 .leaf .leaf) (.node 61643 1 .leaf .leaf))) (.node 61721 1 (.node 61715 1 (.node 61713 1 (.node 61709 2 .leaf .leaf) .leaf) (.node 61719 1 .leaf .leaf)) (.node 61789 2 (.node 61725 1 .leaf .leaf) (.node 61791 2 .leaf .leaf)))) (.node 61883 1 (.node 61871 2 (.node 61803 1 (.node 61801 1 (.node 61797 1 .leaf .leaf) .leaf) (.node 61807 1 .leaf .leaf)) (.node 61877 1 (.node 61873 2 .leaf .leaf) (.node 61879 1 .leaf .leaf))) (.node 61955 2 (.node 61889 1 (.node 61885 1 .leaf .leaf) (.node 61953 2 .leaf .leaf)) (.node 61961 1 (.node 61959 1 .leaf .leaf) (.node 61965 1 .leaf .leaf))))) (.node 62201 2 (.node 62117 2 (.node 62043 1 (.node 62037 2 (.node 62035 2 (.node 61971 1 .leaf .leaf) .leaf) (.node 62041 1 .leaf .leaf)) (.node 62049 1 (.node 62047 1 .leaf .leaf) (.node 62053 1 .leaf .leaf))) (.node 62129 1 (.node 62123 1 (.node 62119 2 .leaf .leaf) (.node 62125 1 .leaf .leaf)) (.node 62135 1 (.node 62131 1 .leaf .leaf) (.node 62199 2 .leaf .leaf)))) (.node 62289 1 (.node 62217 1 (.node 62211 1 (.node 62207 1 (.node 62205 1 .leaf .leaf) .leaf) (.node 62213 1 .leaf .leaf)) (.node 62283 2 (.node 62281 2 .leaf .leaf) (.node 62287 1 .leaf .leaf))) (.node 62363 2 (.node 62295 1 (.node 62293 1 .leaf .leaf) (.node 62299 1 .leaf .leaf)) (.node 62369 1 (.node 62365 2 .leaf .leaf) (.node 62371 1 .leaf .leaf))))))) (.node 66879 1 (.node 62706 1 (.node 62611 2 (.node 62463 1 (.node 62451 1 (.node 62445 2 (.node 62381 1 (.node 62377 1 .leaf .leaf) .leaf) (.node 62447 2 .leaf .leaf)) (.node 62457 1 (.node 62453 1 .leaf .leaf) (.node 62459 1 .leaf .leaf))) (.node 62539 1 (.node 62533 1 (.node 62529 2 (.node 62527 2 .leaf .leaf) .leaf) (.node 62535 1 .leaf .leaf)) (.node 62545 1 (.node 62541 1 .leaf .leaf) (.node 62609 2 .leaf .leaf)))) (.node 62694 2 (.node 62627 1 (.node 62621 1 (.node 62617 1 (.node 62615 1 .leaf .leaf) .leaf) (.node 62623 1 .leaf .leaf)) (.node 62691 2 (.node 62690 3 .leaf .leaf) (.node 62693 2 .leaf .leaf))) (.node 62700 1 (.node 62697 1 (.node 62696 1 .leaf .leaf) (.node 62699 1 .leaf .leaf)) (.node 62703 1 (.node 62702 1 .leaf .leaf) (.node 62705 1 .leaf .leaf))))) (.node 66551 2 (.node 66481 1 (.node 66469 2 (.node 66463 4 (.node 62709 1 (.node 62708 1 .leaf .leaf) .leaf) (.node 66465 2 .leaf .leaf)) (.node 66475 1 (.node 66471 2 .leaf .leaf) (.node 66477 1 .leaf .leaf))) (.node 66493 1 (.node 66487 1 (.node 66483 1 .leaf .leaf) (.node 66489 2 .leaf .leaf)) (.node 66545 7 (.node 66495 2 .leaf .leaf) (.node 66547 2 .leaf .leaf)))) (.node 66715 1 (.node 66635 1 (.node 66629 1 (.node 66627 2 (.node 66553 1 .leaf .leaf) .leaf) (.node 66633 1 .leaf .leaf)) (.node 66709 1 (.node 66663 2 .leaf .leaf) (.node 66711 1 .leaf .leaf))) (.node 66797 1 (.node 66791 1 (.node 66717 1 .leaf .leaf) (.node 66793 1 .leaf .leaf)) (.node 66873 1 (.node 66799 1 .leaf .leaf) (.node 66875 1 .leaf .leaf)))))) (.node 67613 1 (.node 67283 1 (.node 67045 1 (.node 66963 1 (.node 66957 1 (.node 66955 1 (.node 66881 1 .leaf .leaf) .leaf) (.node 66961 1 .leaf .leaf)) (.node 67039 1 (.node 67037 1 .leaf .leaf) (.node 67043 1 .leaf .leaf))) (.node 67201 1 (.node 67125 1 (.node 67121 1 (.node 67119 1 .leaf .leaf) .leaf) (.node 67127 1 .leaf .leaf)) (.node 67207 1 (.node 67203 1 .leaf .leaf) (.node 67209 1 .leaf .leaf)))) (.node 67449 1 (.node 67367 1 (.node 67291 1 (.node 67289 1 (.node 67285 1 .leaf .leaf) .leaf) (.node 67365 1 .leaf .leaf)) (.node 67373 1 (.node 67371 1 .leaf .leaf) (.node 67447 1 .leaf .leaf))) (.node 67531 1 (.node 67455 1 (.node 67453 1 .leaf .leaf) (.node 67529 1 .leaf .leaf)) (.node 67537 1 (.node 67535 1 .leaf .leaf) (.node 67611 1 .leaf .leaf))))) (.node 67945 1 (.node 67781 1 (.node 67699 1 (.node 67693 1 (.node 67619 1 (.node 67617 1 .leaf .leaf) .leaf) (.node 67695 1 .leaf .leaf)) (.node 67775 1 (.node 67701 1 .leaf .leaf) (.node 67777 1 .leaf .leaf))) (.node 67863 1 (.node 67857 1 (.node 67783 1 .leaf .leaf) (.node 67859 1 .leaf .leaf)) (.node 67939 1 (.node 67865 1 .leaf .leaf) (.node 67941 1 .leaf .leaf)))) (.node 68111 1 (.node 68029 1 (.node 68023 1 (.node 68021 1 (.node 67947 1 .leaf .leaf) .leaf) (.node 68027 1 .leaf .leaf)) (.node 68105 1 (.node 68103 1 .leaf .leaf) (.node 68109 1 .leaf .leaf))) (.node 68193 1 (.node 68187 1 (.node 68185 1 .leaf .leaf) (.node 68191 1 .leaf .leaf)) (.node 68269 1 (.node 68267 1 .leaf .leaf) (.node 68273 1 .leaf .leaf)))))))))
private def tnaf4QuintTree_L_L_R_R : RankBst := (.node 82959 1 (.node 81389 1 (.node 69745 1 (.node 69011 1 (.node 68679 1 (.node 68513 1 (.node 68431 1 (.node 68355 1 (.node 68351 1 (.node 68349 1 .leaf .leaf) .leaf) (.node 68357 1 .leaf .leaf)) (.node 68437 1 (.node 68433 1 .leaf .leaf) (.node 68439 1 .leaf .leaf))) (.node 68597 1 (.node 68521 1 (.node 68519 1 (.node 68515 1 .leaf .leaf) .leaf) (.node 68595 1 .leaf .leaf)) (.node 68603 1 (.node 68601 1 .leaf .leaf) (.node 68677 1 .leaf .leaf)))) (.node 68847 1 (.node 68765 1 (.node 68759 1 (.node 68685 1 (.node 68683 1 .leaf .leaf) .leaf) (.node 68761 1 .leaf .leaf)) (.node 68841 1 (.node 68767 1 .leaf .leaf) (.node 68843 1 .leaf .leaf))) (.node 68929 1 (.node 68923 1 (.node 68849 1 .leaf .leaf) (.node 68925 1 .leaf .leaf)) (.node 69005 1 (.node 68931 1 .leaf .leaf) (.node 69007 1 .leaf .leaf))))) (.node 69415 1 (.node 69177 1 (.node 69095 1 (.node 69089 1 (.node 69087 1 (.node 69013 1 .leaf .leaf) .leaf) (.node 69093 1 .leaf .leaf)) (.node 69171 1 (.node 69169 1 .leaf .leaf) (.node 69175 1 .leaf .leaf))) (.node 69333 1 (.node 69257 1 (.node 69253 1 (.node 69251 1 .leaf .leaf) .leaf) (.node 69259 1 .leaf .leaf)) (.node 69339 1 (.node 69335 1 .leaf .leaf) (.node 69341 1 .leaf .leaf)))) (.node 69581 1 (.node 69499 1 (.node 69423 1 (.node 69421 1 (.node 69417 1 .leaf .leaf) .leaf) (.node 69497 1 .leaf .leaf)) (.node 69505 1 (.node 69503 1 .leaf .leaf) (.node 69579 1 .leaf .leaf))) (.node 69663 1 (.node 69587 1 (.node 69585 1 .leaf .leaf) (.node 69661 1 .leaf .leaf)) (.node 69669 1 (.node 69667 1 .leaf .leaf) (.node 69743 1 .leaf .leaf)))))) (.node 70268 1 (.node 70074 1 (.node 69913 1 (.node 69831 1 (.node 69825 1 (.node 69751 1 (.node 69749 1 .leaf .leaf) .leaf) (.node 69827 1 .leaf .leaf)) (.node 69907 1 (.node 69833 1 .leaf .leaf) (.node 69909 1 .leaf .leaf))) (.node 69997 1 (.node 69991 1 (.node 69989 1 (.node 69915 1 .leaf .leaf) .leaf) (.node 69995 1 .leaf .leaf)) (.node 70071 1 (.node 70070 1 .leaf .leaf) (.node 70073 1 .leaf .leaf)))) (.node 70168 1 (.node 70156 4 (.node 70079 1 (.node 70077 1 (.node 70076 1 .leaf .leaf) .leaf) (.node 70152 16 .leaf .leaf)) (.node 70162 3 (.node 70158 11 .leaf .leaf) (.node 70164 6 .leaf .leaf))) (.node 70234 9 (.node 70180 1 (.node 70176 1 .leaf .leaf) (.node 70186 1 .leaf .leaf)) (.node 70244 1 (.node 70238 1 .leaf .leaf) (.node 70250 3 .leaf .leaf))))) (.node 81237 3 (.node 77618 1 (.node 77538 2 (.node 77532 55 (.node 70326 2 (.node 70316 5 .leaf .leaf) .leaf) (.node 77536 4 .leaf .leaf)) (.node 77560 1 (.node 77542 2 .leaf .leaf) (.node 77614 3 .leaf .leaf))) (.node 81225 7 (.node 77626 1 (.node 77620 1 .leaf .leaf) (.node 81223 13 .leaf .leaf)) (.node 81231 4 (.node 81229 5 .leaf .leaf) (.node 81235 3 .leaf .leaf)))) (.node 81305 3 (.node 81253 1 (.node 81247 1 (.node 81243 2 (.node 81241 3 .leaf .leaf) .leaf) (.node 81249 1 .leaf .leaf)) (.node 81259 1 (.node 81255 2 .leaf .leaf) (.node 81261 1 .leaf .leaf))) (.node 81317 2 (.node 81311 3 (.node 81307 5 .leaf .leaf) (.node 81313 1 .leaf .leaf)) (.node 81323 1 (.node 81319 1 .leaf .leaf) (.node 81387 3 .leaf .leaf))))))) (.node 82143 1 (.node 81797 2 (.node 81563 1 (.node 81475 1 (.node 81405 1 (.node 81399 1 (.node 81395 1 (.node 81393 1 .leaf .leaf) .leaf) (.node 81401 1 .leaf .leaf)) (.node 81469 2 (.node 81423 1 .leaf .leaf) (.node 81471 1 .leaf .leaf))) (.node 81551 2 (.node 81483 1 (.node 81481 1 (.node 81477 1 .leaf .leaf) .leaf) (.node 81487 1 .leaf .leaf)) (.node 81557 1 (.node 81553 1 .leaf .leaf) (.node 81559 1 .leaf .leaf)))) (.node 81651 1 (.node 81639 1 (.node 81633 2 (.node 81569 1 (.node 81565 1 .leaf .leaf) .leaf) (.node 81635 1 .leaf .leaf)) (.node 81645 1 (.node 81641 1 .leaf .leaf) (.node 81647 1 .leaf .leaf))) (.node 81723 1 (.node 81717 1 (.node 81715 2 .leaf .leaf) (.node 81721 1 .leaf .leaf)) (.node 81729 1 (.node 81727 1 .leaf .leaf) (.node 81733 1 .leaf .leaf))))) (.node 81969 1 (.node 81885 1 (.node 81811 1 (.node 81805 1 (.node 81803 1 (.node 81799 1 .leaf .leaf) .leaf) (.node 81809 1 .leaf .leaf)) (.node 81879 2 (.node 81815 1 .leaf .leaf) (.node 81881 1 .leaf .leaf))) (.node 81897 1 (.node 81891 1 (.node 81887 1 .leaf .leaf) (.node 81893 1 .leaf .leaf)) (.node 81963 1 (.node 81961 2 .leaf .leaf) (.node 81967 1 .leaf .leaf)))) (.node 82057 1 (.node 82045 1 (.node 81979 1 (.node 81975 1 (.node 81973 1 .leaf .leaf) .leaf) (.node 82043 2 .leaf .leaf)) (.node 82051 1 (.node 82049 1 .leaf .leaf) (.node 82055 1 .leaf .leaf))) (.node 82131 1 (.node 82125 2 (.node 82061 1 .leaf .leaf) (.node 82127 1 .leaf .leaf)) (.node 82137 1 (.node 82133 1 .leaf .leaf) (.node 82139 1 .leaf .leaf)))))) (.node 82553 1 (.node 82379 1 (.node 82291 1 (.node 82219 1 (.node 82213 1 (.node 82209 1 (.node 82207 2 .leaf .leaf) .leaf) (.node 82215 1 .leaf .leaf)) (.node 82225 1 (.node 82221 1 .leaf .leaf) (.node 82289 2 .leaf .leaf))) (.node 82307 1 (.node 82301 1 (.node 82297 1 (.node 82295 1 .leaf .leaf) .leaf) (.node 82303 1 .leaf .leaf)) (.node 82373 1 (.node 82371 2 .leaf .leaf) (.node 82377 1 .leaf .leaf)))) (.node 82467 1 (.node 82455 1 (.node 82389 1 (.node 82385 1 (.node 82383 1 .leaf .leaf) .leaf) (.node 82453 2 .leaf .leaf)) (.node 82461 1 (.node 82459 1 .leaf .leaf) (.node 82465 1 .leaf .leaf))) (.node 82541 1 (.node 82535 2 (.node 82471 1 .leaf .leaf) (.node 82537 1 .leaf .leaf)) (.node 82547 1 (.node 82543 1 .leaf .leaf) (.node 82549 1 .leaf .leaf))))) (.node 82787 1 (.node 82701 1 (.node 82629 1 (.node 82623 1 (.node 82619 1 (.node 82617 2 .leaf .leaf) .leaf) (.node 82625 1 .leaf .leaf)) (.node 82635 1 (.node 82631 1 .leaf .leaf) (.node 82699 2 .leaf .leaf))) (.node 82713 1 (.node 82707 1 (.node 82705 1 .leaf .leaf) (.node 82711 1 .leaf .leaf)) (.node 82781 2 (.node 82717 1 .leaf .leaf) (.node 82783 1 .leaf .leaf)))) (.node 82875 1 (.node 82863 2 (.node 82795 1 (.node 82793 1 (.node 82789 1 .leaf .leaf) .leaf) (.node 82799 1 .leaf .leaf)) (.node 82869 1 (.node 82865 1 .leaf .leaf) (.node 82871 1 .leaf .leaf))) (.node 82947 1 (.node 82881 1 (.node 82877 1 .leaf .leaf) (.node 82945 2 .leaf .leaf)) (.node 82953 1 (.node 82951 1 .leaf .leaf) (.node 82957 1 .leaf .leaf)))))))) (.node 84593 1 (.node 83777 1 (.node 83369 1 (.node 83197 1 (.node 83109 2 (.node 83035 1 (.node 83029 1 (.node 83027 2 (.node 82963 1 .leaf .leaf) .leaf) (.node 83033 1 .leaf .leaf)) (.node 83041 1 (.node 83039 1 .leaf .leaf) (.node 83045 1 .leaf .leaf))) (.node 83123 1 (.node 83117 1 (.node 83115 1 (.node 83111 1 .leaf .leaf) .leaf) (.node 83121 1 .leaf .leaf)) (.node 83191 2 (.node 83127 1 .leaf .leaf) (.node 83193 1 .leaf .leaf)))) (.node 83285 1 (.node 83273 2 (.node 83205 1 (.node 83203 1 (.node 83199 1 .leaf .leaf) .leaf) (.node 83209 1 .leaf .leaf)) (.node 83279 1 (.node 83275 1 .leaf .leaf) (.node 83281 1 .leaf .leaf))) (.node 83357 1 (.node 83291 1 (.node 83287 1 .leaf .leaf) (.node 83355 2 .leaf .leaf)) (.node 83363 1 (.node 83361 1 .leaf .leaf) (.node 83367 1 .leaf .leaf))))) (.node 83603 1 (.node 83519 2 (.node 83445 1 (.node 83439 1 (.node 83437 2 (.node 83373 1 .leaf .leaf) .leaf) (.node 83443 1 .leaf .leaf)) (.node 83451 1 (.node 83449 1 .leaf .leaf) (.node 83455 1 .leaf .leaf))) (.node 83531 1 (.node 83525 1 (.node 83521 1 .leaf .leaf) (.node 83527 1 .leaf .leaf)) (.node 83537 1 (.node 83533 1 .leaf .leaf) (.node 83601 2 .leaf .leaf)))) (.node 83691 1 (.node 83619 1 (.node 83613 1 (.node 83609 1 (.node 83607 1 .leaf .leaf) .leaf) (.node 83615 1 .leaf .leaf)) (.node 83685 1 (.node 83683 2 .leaf .leaf) (.node 83689 1 .leaf .leaf))) (.node 83765 2 (.node 83697 1 (.node 83695 1 .leaf .leaf) (.node 83701 1 .leaf .leaf)) (.node 83771 1 (.node 83767 1 .leaf .leaf) (.node 83773 1 .leaf .leaf)))))) (.node 84187 1 (.node 84013 1 (.node 83865 1 (.node 83853 1 (.node 83847 2 (.node 83783 1 (.node 83779 1 .leaf .leaf) .leaf) (.node 83849 1 .leaf .leaf)) (.node 83859 1 (.node 83855 1 .leaf .leaf) (.node 83861 1 .leaf .leaf))) (.node 83941 1 (.node 83935 1 (.node 83931 1 (.node 83929 2 .leaf .leaf) .leaf) (.node 83937 1 .leaf .leaf)) (.node 83947 1 (.node 83943 1 .leaf .leaf) (.node 84011 2 .leaf .leaf)))) (.node 84101 1 (.node 84029 1 (.node 84023 1 (.node 84019 1 (.node 84017 1 .leaf .leaf) .leaf) (.node 84025 1 .leaf .leaf)) (.node 84095 1 (.node 84093 2 .leaf .leaf) (.node 84099 1 .leaf .leaf))) (.node 84175 2 (.node 84107 1 (.node 84105 1 .leaf .leaf) (.node 84111 1 .leaf .leaf)) (.node 84181 1 (.node 84177 1 .leaf .leaf) (.node 84183 1 .leaf .leaf))))) (.node 84421 2 (.node 84275 1 (.node 84263 1 (.node 84257 2 (.node 84193 1 (.node 84189 1 .leaf .leaf) .leaf) (.node 84259 1 .leaf .leaf)) (.node 84269 1 (.node 84265 1 .leaf .leaf) (.node 84271 1 .leaf .leaf))) (.node 84347 1 (.node 84341 1 (.node 84339 2 .leaf .leaf) (.node 84345 1 .leaf .leaf)) (.node 84353 1 (.node 84351 1 .leaf .leaf) (.node 84357 1 .leaf .leaf)))) (.node 84509 1 (.node 84435 1 (.node 84429 1 (.node 84427 1 (.node 84423 1 .leaf .leaf) .leaf) (.node 84433 1 .leaf .leaf)) (.node 84503 2 (.node 84439 1 .leaf .leaf) (.node 84505 1 .leaf .leaf))) (.node 84521 1 (.node 84515 1 (.node 84511 1 .leaf .leaf) (.node 84517 1 .leaf .leaf)) (.node 84587 1 (.node 84585 2 .leaf .leaf) (.node 84591 1 .leaf .leaf))))))) (.node 89177 2 (.node 88611 2 (.node 84830 2 (.node 84681 1 (.node 84669 1 (.node 84603 1 (.node 84599 1 (.node 84597 1 .leaf .leaf) .leaf) (.node 84667 2 .leaf .leaf)) (.node 84675 1 (.node 84673 1 .leaf .leaf) (.node 84679 1 .leaf .leaf))) (.node 84757 1 (.node 84751 1 (.node 84749 2 (.node 84685 1 .leaf .leaf) .leaf) (.node 84755 1 .leaf .leaf)) (.node 84763 1 (.node 84761 1 .leaf .leaf) (.node 84767 1 .leaf .leaf)))) (.node 84843 1 (.node 84837 1 (.node 84834 1 (.node 84833 1 (.node 84831 2 .leaf .leaf) .leaf) (.node 84836 1 .leaf .leaf)) (.node 84840 1 (.node 84839 1 .leaf .leaf) (.node 84842 1 .leaf .leaf))) (.node 84849 1 (.node 84846 1 (.node 84845 1 .leaf .leaf) (.node 84848 1 .leaf .leaf)) (.node 88605 13 (.node 88603 11 .leaf .leaf) (.node 88609 7 .leaf .leaf))))) (.node 88775 1 (.node 88685 4 (.node 88627 1 (.node 88621 2 (.node 88617 3 (.node 88615 3 .leaf .leaf) .leaf) (.node 88623 2 .leaf .leaf)) (.node 88633 2 (.node 88629 1 .leaf .leaf) (.node 88635 2 .leaf .leaf))) (.node 88705 2 (.node 88691 2 (.node 88687 7 .leaf .leaf) (.node 88693 1 .leaf .leaf)) (.node 88769 1 (.node 88767 3 .leaf .leaf) (.node 88773 1 .leaf .leaf)))) (.node 89013 2 (.node 88931 2 (.node 88855 1 (.node 88851 1 (.node 88849 2 .leaf .leaf) .leaf) (.node 88857 1 .leaf .leaf)) (.node 88937 1 (.node 88933 1 .leaf .leaf) (.node 88939 1 .leaf .leaf))) (.node 89095 2 (.node 89019 1 (.node 89015 1 .leaf .leaf) (.node 89021 1 .leaf .leaf)) (.node 89101 1 (.node 89097 1 .leaf .leaf) (.node 89103 1 .leaf .leaf)))))) (.node 89841 1 (.node 89511 1 (.node 89343 1 (.node 89261 1 (.node 89185 1 (.node 89183 1 (.node 89179 1 .leaf .leaf) .leaf) (.node 89259 2 .leaf .leaf)) (.node 89267 1 (.node 89265 1 .leaf .leaf) (.node 89341 2 .leaf .leaf))) (.node 89429 1 (.node 89423 2 (.node 89349 1 (.node 89347 1 .leaf .leaf) .leaf) (.node 89425 1 .leaf .leaf)) (.node 89505 2 (.node 89431 1 .leaf .leaf) (.node 89507 1 .leaf .leaf)))) (.node 89677 1 (.node 89595 1 (.node 89589 1 (.node 89587 2 (.node 89513 1 .leaf .leaf) .leaf) (.node 89593 1 .leaf .leaf)) (.node 89671 1 (.node 89669 2 .leaf .leaf) (.node 89675 1 .leaf .leaf))) (.node 89759 1 (.node 89753 1 (.node 89751 2 .leaf .leaf) (.node 89757 1 .leaf .leaf)) (.node 89835 1 (.node 89833 2 .leaf .leaf) (.node 89839 1 .leaf .leaf))))) (.node 90243 2 (.node 90079 2 (.node 89997 2 (.node 89921 1 (.node 89917 1 (.node 89915 2 .leaf .leaf) .leaf) (.node 89923 1 .leaf .leaf)) (.node 90003 1 (.node 89999 1 .leaf .leaf) (.node 90005 1 .leaf .leaf))) (.node 90161 2 (.node 90085 1 (.node 90081 1 .leaf .leaf) (.node 90087 1 .leaf .leaf)) (.node 90167 1 (.node 90163 1 .leaf .leaf) (.node 90169 1 .leaf .leaf)))) (.node 90409 1 (.node 90327 1 (.node 90251 1 (.node 90249 1 (.node 90245 1 .leaf .leaf) .leaf) (.node 90325 2 .leaf .leaf)) (.node 90333 1 (.node 90331 1 .leaf .leaf) (.node 90407 2 .leaf .leaf))) (.node 90491 1 (.node 90415 1 (.node 90413 1 .leaf .leaf) (.node 90489 2 .leaf .leaf)) (.node 90497 1 (.node 90495 1 .leaf .leaf) (.node 90571 2 .leaf .leaf)))))))))
private def tnaf4QuintTree_L_L_R : RankBst := (.node 68275 1 tnaf4QuintTree_L_L_R_L tnaf4QuintTree_L_L_R_R)
private def tnaf4QuintTree_L_L : RankBst := (.node 55802 1 tnaf4QuintTree_L_L_L tnaf4QuintTree_L_L_R)
private def tnaf4QuintTree_L_R_L_L : RankBst := (.node 94430 1 (.node 92796 1 (.node 91973 1 (.node 91309 2 (.node 90907 1 (.node 90741 1 (.node 90659 1 (.node 90653 2 (.node 90579 1 (.node 90577 1 .leaf .leaf) .leaf) (.node 90655 1 .leaf .leaf)) (.node 90735 2 (.node 90661 1 .leaf .leaf) (.node 90737 1 .leaf .leaf))) (.node 90825 1 (.node 90819 1 (.node 90817 2 (.node 90743 1 .leaf .leaf) .leaf) (.node 90823 1 .leaf .leaf)) (.node 90901 1 (.node 90899 2 .leaf .leaf) (.node 90905 1 .leaf .leaf)))) (.node 91145 2 (.node 91063 2 (.node 90987 1 (.node 90983 1 (.node 90981 2 .leaf .leaf) .leaf) (.node 90989 1 .leaf .leaf)) (.node 91069 1 (.node 91065 1 .leaf .leaf) (.node 91071 1 .leaf .leaf))) (.node 91227 2 (.node 91151 1 (.node 91147 1 .leaf .leaf) (.node 91153 1 .leaf .leaf)) (.node 91233 1 (.node 91229 1 .leaf .leaf) (.node 91235 1 .leaf .leaf))))) (.node 91643 1 (.node 91475 1 (.node 91393 1 (.node 91317 1 (.node 91315 1 (.node 91311 1 .leaf .leaf) .leaf) (.node 91391 2 .leaf .leaf)) (.node 91399 1 (.node 91397 1 .leaf .leaf) (.node 91473 2 .leaf .leaf))) (.node 91561 1 (.node 91555 2 (.node 91481 1 (.node 91479 1 .leaf .leaf) .leaf) (.node 91557 1 .leaf .leaf)) (.node 91637 2 (.node 91563 1 .leaf .leaf) (.node 91639 1 .leaf .leaf)))) (.node 91809 1 (.node 91727 1 (.node 91721 1 (.node 91719 2 (.node 91645 1 .leaf .leaf) .leaf) (.node 91725 1 .leaf .leaf)) (.node 91803 1 (.node 91801 2 .leaf .leaf) (.node 91807 1 .leaf .leaf))) (.node 91891 1 (.node 91885 1 (.node 91883 2 .leaf .leaf) (.node 91889 1 .leaf .leaf)) (.node 91967 1 (.node 91965 2 .leaf .leaf) (.node 91971 1 .leaf .leaf)))))) (.node 92392 1 (.node 92298 11 (.node 92210 2 (.node 92129 2 (.node 92053 1 (.node 92049 1 (.node 92047 2 .leaf .leaf) .leaf) (.node 92055 1 .leaf .leaf)) (.node 92135 1 (.node 92131 1 .leaf .leaf) (.node 92137 1 .leaf .leaf))) (.node 92217 1 (.node 92214 1 (.node 92213 1 (.node 92211 2 .leaf .leaf) .leaf) (.node 92216 1 .leaf .leaf)) (.node 92292 24 (.node 92219 1 .leaf .leaf) (.node 92296 3 .leaf .leaf)))) (.node 92326 1 (.node 92314 4 (.node 92308 2 (.node 92304 2 (.node 92302 3 .leaf .leaf) .leaf) (.node 92310 1 .leaf .leaf)) (.node 92320 2 (.node 92316 1 .leaf .leaf) (.node 92322 1 .leaf .leaf))) (.node 92380 1 (.node 92374 12 (.node 92328 1 .leaf .leaf) (.node 92378 2 .leaf .leaf)) (.node 92386 1 (.node 92384 2 .leaf .leaf) (.node 92390 2 .leaf .leaf))))) (.node 92624 1 (.node 92538 1 (.node 92466 2 (.node 92460 1 (.node 92456 5 (.node 92408 1 .leaf .leaf) .leaf) (.node 92462 1 .leaf .leaf)) (.node 92472 1 (.node 92468 1 .leaf .leaf) (.node 92474 1 .leaf .leaf))) (.node 92550 1 (.node 92544 1 (.node 92542 1 .leaf .leaf) (.node 92548 1 .leaf .leaf)) (.node 92556 1 (.node 92554 1 .leaf .leaf) (.node 92620 1 .leaf .leaf)))) (.node 92712 1 (.node 92638 1 (.node 92632 1 (.node 92630 1 (.node 92626 1 .leaf .leaf) .leaf) (.node 92636 1 .leaf .leaf)) (.node 92706 1 (.node 92702 1 .leaf .leaf) (.node 92708 1 .leaf .leaf))) (.node 92784 1 (.node 92718 1 (.node 92714 1 .leaf .leaf) (.node 92720 1 .leaf .leaf)) (.node 92790 1 (.node 92788 1 .leaf .leaf) (.node 92794 1 .leaf .leaf))))))) (.node 93614 1 (.node 93206 1 (.node 93034 1 (.node 92884 1 (.node 92872 1 (.node 92866 1 (.node 92802 1 (.node 92800 1 .leaf .leaf) .leaf) (.node 92870 1 .leaf .leaf)) (.node 92878 1 (.node 92876 1 .leaf .leaf) (.node 92882 1 .leaf .leaf))) (.node 92960 1 (.node 92954 1 (.node 92952 1 (.node 92948 1 .leaf .leaf) .leaf) (.node 92958 1 .leaf .leaf)) (.node 92966 1 (.node 92964 1 .leaf .leaf) (.node 93030 1 .leaf .leaf)))) (.node 93122 1 (.node 93048 1 (.node 93042 1 (.node 93040 1 (.node 93036 1 .leaf .leaf) .leaf) (.node 93046 1 .leaf .leaf)) (.node 93116 1 (.node 93112 1 .leaf .leaf) (.node 93118 1 .leaf .leaf))) (.node 93194 1 (.node 93128 1 (.node 93124 1 .leaf .leaf) (.node 93130 1 .leaf .leaf)) (.node 93200 1 (.node 93198 1 .leaf .leaf) (.node 93204 1 .leaf .leaf))))) (.node 93440 1 (.node 93294 1 (.node 93282 1 (.node 93276 1 (.node 93212 1 (.node 93210 1 .leaf .leaf) .leaf) (.node 93280 1 .leaf .leaf)) (.node 93288 1 (.node 93286 1 .leaf .leaf) (.node 93292 1 .leaf .leaf))) (.node 93368 1 (.node 93362 1 (.node 93358 1 .leaf .leaf) (.node 93364 1 .leaf .leaf)) (.node 93374 1 (.node 93370 1 .leaf .leaf) (.node 93376 1 .leaf .leaf)))) (.node 93528 1 (.node 93456 1 (.node 93450 1 (.node 93446 1 (.node 93444 1 .leaf .leaf) .leaf) (.node 93452 1 .leaf .leaf)) (.node 93522 1 (.node 93458 1 .leaf .leaf) (.node 93526 1 .leaf .leaf))) (.node 93540 1 (.node 93534 1 (.node 93532 1 .leaf .leaf) (.node 93538 1 .leaf .leaf)) (.node 93608 1 (.node 93604 1 .leaf .leaf) (.node 93610 1 .leaf .leaf)))))) (.node 94024 1 (.node 93850 1 (.node 93702 1 (.node 93690 1 (.node 93622 1 (.node 93620 1 (.node 93616 1 .leaf .leaf) .leaf) (.node 93686 1 .leaf .leaf)) (.node 93696 1 (.node 93692 1 .leaf .leaf) (.node 93698 1 .leaf .leaf))) (.node 93778 1 (.node 93772 1 (.node 93768 1 (.node 93704 1 .leaf .leaf) .leaf) (.node 93774 1 .leaf .leaf)) (.node 93784 1 (.node 93780 1 .leaf .leaf) (.node 93786 1 .leaf .leaf)))) (.node 93938 1 (.node 93866 1 (.node 93860 1 (.node 93856 1 (.node 93854 1 .leaf .leaf) .leaf) (.node 93862 1 .leaf .leaf)) (.node 93932 1 (.node 93868 1 .leaf .leaf) (.node 93936 1 .leaf .leaf))) (.node 93950 1 (.node 93944 1 (.node 93942 1 .leaf .leaf) (.node 93948 1 .leaf .leaf)) (.node 94018 1 (.node 94014 1 .leaf .leaf) (.node 94020 1 .leaf .leaf))))) (.node 94196 1 (.node 94112 1 (.node 94100 1 (.node 94032 1 (.node 94030 1 (.node 94026 1 .leaf .leaf) .leaf) (.node 94096 1 .leaf .leaf)) (.node 94106 1 (.node 94102 1 .leaf .leaf) (.node 94108 1 .leaf .leaf))) (.node 94184 1 (.node 94178 1 (.node 94114 1 .leaf .leaf) (.node 94182 1 .leaf .leaf)) (.node 94190 1 (.node 94188 1 .leaf .leaf) (.node 94194 1 .leaf .leaf)))) (.node 94346 1 (.node 94272 1 (.node 94266 1 (.node 94264 1 (.node 94260 1 .leaf .leaf) .leaf) (.node 94270 1 .leaf .leaf)) (.node 94278 1 (.node 94276 1 .leaf .leaf) (.node 94342 1 .leaf .leaf))) (.node 94358 1 (.node 94352 1 (.node 94348 1 .leaf .leaf) (.node 94354 1 .leaf .leaf)) (.node 94424 1 (.node 94360 1 .leaf .leaf) (.node 94428 1 .leaf .leaf)))))))) (.node 99676 3 (.node 95250 1 (.node 94840 1 (.node 94606 1 (.node 94518 1 (.node 94506 1 (.node 94440 1 (.node 94436 1 (.node 94434 1 .leaf .leaf) .leaf) (.node 94442 1 .leaf .leaf)) (.node 94512 1 (.node 94510 1 .leaf .leaf) (.node 94516 1 .leaf .leaf))) (.node 94594 1 (.node 94588 1 (.node 94524 1 (.node 94522 1 .leaf .leaf) .leaf) (.node 94592 1 .leaf .leaf)) (.node 94600 1 (.node 94598 1 .leaf .leaf) (.node 94604 1 .leaf .leaf)))) (.node 94756 1 (.node 94682 1 (.node 94676 1 (.node 94674 1 (.node 94670 1 .leaf .leaf) .leaf) (.node 94680 1 .leaf .leaf)) (.node 94688 1 (.node 94686 1 .leaf .leaf) (.node 94752 1 .leaf .leaf))) (.node 94768 1 (.node 94762 1 (.node 94758 1 .leaf .leaf) (.node 94764 1 .leaf .leaf)) (.node 94834 1 (.node 94770 1 .leaf .leaf) (.node 94838 1 .leaf .leaf))))) (.node 95016 1 (.node 94928 1 (.node 94916 1 (.node 94850 1 (.node 94846 1 (.node 94844 1 .leaf .leaf) .leaf) (.node 94852 1 .leaf .leaf)) (.node 94922 1 (.node 94920 1 .leaf .leaf) (.node 94926 1 .leaf .leaf))) (.node 95004 1 (.node 94998 1 (.node 94934 1 (.node 94932 1 .leaf .leaf) .leaf) (.node 95002 1 .leaf .leaf)) (.node 95010 1 (.node 95008 1 .leaf .leaf) (.node 95014 1 .leaf .leaf)))) (.node 95166 1 (.node 95092 1 (.node 95086 1 (.node 95084 1 (.node 95080 1 .leaf .leaf) .leaf) (.node 95090 1 .leaf .leaf)) (.node 95098 1 (.node 95096 1 .leaf .leaf) (.node 95162 1 .leaf .leaf))) (.node 95178 1 (.node 95172 1 (.node 95168 1 .leaf .leaf) (.node 95174 1 .leaf .leaf)) (.node 95244 1 (.node 95180 1 .leaf .leaf) (.node 95248 1 .leaf .leaf)))))) (.node 95660 1 (.node 95426 1 (.node 95338 1 (.node 95326 1 (.node 95260 1 (.node 95256 1 (.node 95254 1 .leaf .leaf) .leaf) (.node 95262 1 .leaf .leaf)) (.node 95332 1 (.node 95330 1 .leaf .leaf) (.node 95336 1 .leaf .leaf))) (.node 95414 1 (.node 95408 1 (.node 95344 1 (.node 95342 1 .leaf .leaf) .leaf) (.node 95412 1 .leaf .leaf)) (.node 95420 1 (.node 95418 1 .leaf .leaf) (.node 95424 1 .leaf .leaf)))) (.node 95576 1 (.node 95502 1 (.node 95496 1 (.node 95494 1 (.node 95490 1 .leaf .leaf) .leaf) (.node 95500 1 .leaf .leaf)) (.node 95508 1 (.node 95506 1 .leaf .leaf) (.node 95572 1 .leaf .leaf))) (.node 95588 1 (.node 95582 1 (.node 95578 1 .leaf .leaf) (.node 95584 1 .leaf .leaf)) (.node 95654 1 (.node 95590 1 .leaf .leaf) (.node 95658 1 .leaf .leaf))))) (.node 95834 1 (.node 95748 1 (.node 95736 1 (.node 95670 1 (.node 95666 1 (.node 95664 1 .leaf .leaf) .leaf) (.node 95672 1 .leaf .leaf)) (.node 95742 1 (.node 95740 1 .leaf .leaf) (.node 95746 1 .leaf .leaf))) (.node 95822 1 (.node 95754 1 (.node 95752 1 .leaf .leaf) (.node 95818 1 .leaf .leaf)) (.node 95828 1 (.node 95824 1 .leaf .leaf) (.node 95830 1 .leaf .leaf)))) (.node 95910 1 (.node 95904 1 (.node 95901 1 (.node 95900 1 (.node 95836 1 .leaf .leaf) .leaf) (.node 95903 1 .leaf .leaf)) (.node 95907 1 (.node 95906 1 .leaf .leaf) (.node 95909 1 .leaf .leaf))) (.node 95916 1 (.node 95913 1 (.node 95912 1 .leaf .leaf) (.node 95915 1 .leaf .leaf)) (.node 95919 1 (.node 95918 1 .leaf .leaf) (.node 99672 18 .leaf .leaf))))))) (.node 101394 2 (.node 100416 1 (.node 100000 2 (.node 99754 8 (.node 99690 3 (.node 99684 5 (.node 99682 3 (.node 99678 11 .leaf .leaf) .leaf) (.node 99688 3 .leaf .leaf)) (.node 99696 2 (.node 99694 4 .leaf .leaf) (.node 99700 2 .leaf .leaf))) (.node 99842 1 (.node 99836 6 (.node 99760 2 (.node 99758 4 .leaf .leaf) .leaf) (.node 99840 2 .leaf .leaf)) (.node 99922 2 (.node 99918 2 .leaf .leaf) (.node 99924 1 .leaf .leaf)))) (.node 100246 2 (.node 100088 1 (.node 100082 2 (.node 100006 1 (.node 100004 2 .leaf .leaf) .leaf) (.node 100086 2 .leaf .leaf)) (.node 100168 2 (.node 100164 2 .leaf .leaf) (.node 100170 1 .leaf .leaf))) (.node 100332 2 (.node 100252 1 (.node 100250 2 .leaf .leaf) (.node 100328 2 .leaf .leaf)) (.node 100410 2 (.node 100334 1 .leaf .leaf) (.node 100414 2 .leaf .leaf))))) (.node 100906 2 (.node 100662 1 (.node 100578 2 (.node 100498 1 (.node 100496 2 (.node 100492 2 .leaf .leaf) .leaf) (.node 100574 2 .leaf .leaf)) (.node 100656 2 (.node 100580 1 .leaf .leaf) (.node 100660 2 .leaf .leaf))) (.node 100820 2 (.node 100742 2 (.node 100738 2 .leaf .leaf) (.node 100744 1 .leaf .leaf)) (.node 100826 1 (.node 100824 2 .leaf .leaf) (.node 100902 2 .leaf .leaf)))) (.node 101152 2 (.node 101066 2 (.node 100988 2 (.node 100984 2 (.node 100908 1 .leaf .leaf) .leaf) (.node 100990 1 .leaf .leaf)) (.node 101072 1 (.node 101070 2 .leaf .leaf) (.node 101148 2 .leaf .leaf))) (.node 101236 1 (.node 101230 2 (.node 101154 1 .leaf .leaf) (.node 101234 2 .leaf .leaf)) (.node 101316 2 (.node 101312 2 .leaf .leaf) (.node 101318 1 .leaf .leaf)))))) (.node 102302 1 (.node 101886 2 (.node 101640 2 (.node 101482 1 (.node 101476 2 (.node 101400 1 (.node 101398 2 .leaf .leaf) .leaf) (.node 101480 2 .leaf .leaf)) (.node 101562 2 (.node 101558 2 .leaf .leaf) (.node 101564 1 .leaf .leaf))) (.node 101728 1 (.node 101722 2 (.node 101646 1 (.node 101644 2 .leaf .leaf) .leaf) (.node 101726 2 .leaf .leaf)) (.node 101808 2 (.node 101804 2 .leaf .leaf) (.node 101810 1 .leaf .leaf)))) (.node 102132 2 (.node 101974 1 (.node 101968 2 (.node 101892 1 (.node 101890 2 .leaf .leaf) .leaf) (.node 101972 2 .leaf .leaf)) (.node 102054 2 (.node 102050 2 .leaf .leaf) (.node 102056 1 .leaf .leaf))) (.node 102218 2 (.node 102138 1 (.node 102136 2 .leaf .leaf) (.node 102214 2 .leaf .leaf)) (.node 102296 2 (.node 102220 1 .leaf .leaf) (.node 102300 2 .leaf .leaf))))) (.node 102792 2 (.node 102548 1 (.node 102464 2 (.node 102384 1 (.node 102382 2 (.node 102378 2 .leaf .leaf) .leaf) (.node 102460 2 .leaf .leaf)) (.node 102542 2 (.node 102466 1 .leaf .leaf) (.node 102546 2 .leaf .leaf))) (.node 102706 2 (.node 102628 2 (.node 102624 2 .leaf .leaf) (.node 102630 1 .leaf .leaf)) (.node 102712 1 (.node 102710 2 .leaf .leaf) (.node 102788 2 .leaf .leaf)))) (.node 103038 2 (.node 102952 2 (.node 102874 2 (.node 102870 2 (.node 102794 1 .leaf .leaf) .leaf) (.node 102876 1 .leaf .leaf)) (.node 102958 1 (.node 102956 2 .leaf .leaf) (.node 103034 2 .leaf .leaf))) (.node 103122 1 (.node 103116 2 (.node 103040 1 .leaf .leaf) (.node 103120 2 .leaf .leaf)) (.node 103202 2 (.node 103198 2 .leaf .leaf) (.node 103204 1 .leaf .leaf)))))))))
private def tnaf4QuintTree_L_R_L_R : RankBst := (.node 116242 2 (.node 114608 1 (.node 105579 1 (.node 104183 1 (.node 103465 1 (.node 103369 4 (.node 103287 1 (.node 103284 2 (.node 103283 2 (.node 103281 2 .leaf .leaf) .leaf) (.node 103286 1 .leaf .leaf)) (.node 103363 4 (.node 103289 1 .leaf .leaf) (.node 103365 2 .leaf .leaf))) (.node 103389 1 (.node 103377 2 (.node 103375 1 (.node 103371 2 .leaf .leaf) .leaf) (.node 103387 1 .leaf .leaf)) (.node 103445 3 (.node 103395 2 .leaf .leaf) (.node 103447 2 .leaf .leaf)))) (.node 103855 1 (.node 103691 1 (.node 103609 1 (.node 103529 1 (.node 103527 2 .leaf .leaf) .leaf) (.node 103611 1 .leaf .leaf)) (.node 103773 1 (.node 103693 1 .leaf .leaf) (.node 103775 1 .leaf .leaf))) (.node 104019 1 (.node 103937 1 (.node 103857 1 .leaf .leaf) (.node 103939 1 .leaf .leaf)) (.node 104101 1 (.node 104021 1 .leaf .leaf) (.node 104103 1 .leaf .leaf))))) (.node 104921 1 (.node 104513 1 (.node 104349 1 (.node 104267 1 (.node 104265 1 (.node 104185 1 .leaf .leaf) .leaf) (.node 104347 1 .leaf .leaf)) (.node 104431 1 (.node 104429 1 .leaf .leaf) (.node 104511 1 .leaf .leaf))) (.node 104757 1 (.node 104675 1 (.node 104595 1 (.node 104593 1 .leaf .leaf) .leaf) (.node 104677 1 .leaf .leaf)) (.node 104839 1 (.node 104759 1 .leaf .leaf) (.node 104841 1 .leaf .leaf)))) (.node 105251 1 (.node 105087 1 (.node 105005 1 (.node 105003 1 (.node 104923 1 .leaf .leaf) .leaf) (.node 105085 1 .leaf .leaf)) (.node 105169 1 (.node 105167 1 .leaf .leaf) (.node 105249 1 .leaf .leaf))) (.node 105415 1 (.node 105333 1 (.node 105331 1 .leaf .leaf) (.node 105413 1 .leaf .leaf)) (.node 105497 1 (.node 105495 1 .leaf .leaf) (.node 105577 1 .leaf .leaf)))))) (.node 106973 1 (.node 106317 1 (.node 105987 1 (.node 105823 1 (.node 105741 1 (.node 105661 1 (.node 105659 1 .leaf .leaf) .leaf) (.node 105743 1 .leaf .leaf)) (.node 105905 1 (.node 105825 1 .leaf .leaf) (.node 105907 1 .leaf .leaf))) (.node 106153 1 (.node 106071 1 (.node 106069 1 (.node 105989 1 .leaf .leaf) .leaf) (.node 106151 1 .leaf .leaf)) (.node 106235 1 (.node 106233 1 .leaf .leaf) (.node 106315 1 .leaf .leaf)))) (.node 106725 1 (.node 106561 1 (.node 106479 1 (.node 106399 1 (.node 106397 1 .leaf .leaf) .leaf) (.node 106481 1 .leaf .leaf)) (.node 106643 1 (.node 106563 1 .leaf .leaf) (.node 106645 1 .leaf .leaf))) (.node 106889 1 (.node 106807 1 (.node 106727 1 .leaf .leaf) (.node 106809 1 .leaf .leaf)) (.node 106970 1 (.node 106891 1 .leaf .leaf) (.node 106971 1 .leaf .leaf))))) (.node 114454 11 (.node 110845 1 (.node 110763 1 (.node 110745 3 (.node 110743 10 (.node 106974 1 .leaf .leaf) .leaf) (.node 110749 1 .leaf .leaf)) (.node 110825 4 (.node 110769 1 .leaf .leaf) (.node 110827 3 .leaf .leaf))) (.node 114442 16 (.node 114436 34 (.node 114432 23 .leaf .leaf) (.node 114438 13 .leaf .leaf)) (.node 114448 49 (.node 114444 13 .leaf .leaf) (.node 114450 5 .leaf .leaf)))) (.node 114524 5 (.node 114468 3 (.node 114462 3 (.node 114460 8 (.node 114456 4 .leaf .leaf) .leaf) (.node 114466 7 .leaf .leaf)) (.node 114518 8 (.node 114514 31 .leaf .leaf) (.node 114520 6 .leaf .leaf))) (.node 114596 44 (.node 114530 4 (.node 114526 9 .leaf .leaf) (.node 114532 10 .leaf .leaf)) (.node 114602 6 (.node 114600 6 .leaf .leaf) (.node 114606 1 .leaf .leaf))))))) (.node 115426 1 (.node 115018 1 (.node 114846 2 (.node 114696 1 (.node 114684 2 (.node 114678 11 (.node 114614 2 (.node 114612 1 .leaf .leaf) .leaf) (.node 114682 2 .leaf .leaf)) (.node 114690 1 (.node 114688 1 .leaf .leaf) (.node 114694 1 .leaf .leaf))) (.node 114772 1 (.node 114766 2 (.node 114764 2 (.node 114760 4 .leaf .leaf) .leaf) (.node 114770 1 .leaf .leaf)) (.node 114778 1 (.node 114776 1 .leaf .leaf) (.node 114842 4 .leaf .leaf)))) (.node 114934 1 (.node 114860 1 (.node 114854 1 (.node 114852 1 (.node 114848 2 .leaf .leaf) .leaf) (.node 114858 1 .leaf .leaf)) (.node 114928 2 (.node 114924 4 .leaf .leaf) (.node 114930 2 .leaf .leaf))) (.node 115006 4 (.node 114940 1 (.node 114936 1 .leaf .leaf) (.node 114942 1 .leaf .leaf)) (.node 115012 2 (.node 115010 2 .leaf .leaf) (.node 115016 1 .leaf .leaf))))) (.node 115252 4 (.node 115106 1 (.node 115094 2 (.node 115088 4 (.node 115024 1 (.node 115022 1 .leaf .leaf) .leaf) (.node 115092 2 .leaf .leaf)) (.node 115100 1 (.node 115098 1 .leaf .leaf) (.node 115104 1 .leaf .leaf))) (.node 115180 1 (.node 115174 2 (.node 115170 4 .leaf .leaf) (.node 115176 2 .leaf .leaf)) (.node 115186 1 (.node 115182 1 .leaf .leaf) (.node 115188 1 .leaf .leaf)))) (.node 115340 2 (.node 115268 1 (.node 115262 1 (.node 115258 2 (.node 115256 2 .leaf .leaf) .leaf) (.node 115264 1 .leaf .leaf)) (.node 115334 4 (.node 115270 1 .leaf .leaf) (.node 115338 2 .leaf .leaf))) (.node 115352 1 (.node 115346 1 (.node 115344 1 .leaf .leaf) (.node 115350 1 .leaf .leaf)) (.node 115420 2 (.node 115416 4 .leaf .leaf) (.node 115422 2 .leaf .leaf)))))) (.node 115836 1 (.node 115662 4 (.node 115514 1 (.node 115502 2 (.node 115434 1 (.node 115432 1 (.node 115428 1 .leaf .leaf) .leaf) (.node 115498 4 .leaf .leaf)) (.node 115508 1 (.node 115504 2 .leaf .leaf) (.node 115510 1 .leaf .leaf))) (.node 115590 1 (.node 115584 2 (.node 115580 4 (.node 115516 1 .leaf .leaf) .leaf) (.node 115586 2 .leaf .leaf)) (.node 115596 1 (.node 115592 1 .leaf .leaf) (.node 115598 1 .leaf .leaf)))) (.node 115750 2 (.node 115678 1 (.node 115672 1 (.node 115668 2 (.node 115666 2 .leaf .leaf) .leaf) (.node 115674 1 .leaf .leaf)) (.node 115744 4 (.node 115680 1 .leaf .leaf) (.node 115748 2 .leaf .leaf))) (.node 115762 1 (.node 115756 1 (.node 115754 1 .leaf .leaf) (.node 115760 1 .leaf .leaf)) (.node 115830 2 (.node 115826 4 .leaf .leaf) (.node 115832 2 .leaf .leaf))))) (.node 116008 1 (.node 115924 1 (.node 115912 2 (.node 115844 1 (.node 115842 1 (.node 115838 1 .leaf .leaf) .leaf) (.node 115908 4 .leaf .leaf)) (.node 115918 1 (.node 115914 2 .leaf .leaf) (.node 115920 1 .leaf .leaf))) (.node 115996 2 (.node 115990 4 (.node 115926 1 .leaf .leaf) (.node 115994 2 .leaf .leaf)) (.node 116002 1 (.node 116000 1 .leaf .leaf) (.node 116006 1 .leaf .leaf)))) (.node 116158 2 (.node 116084 1 (.node 116078 2 (.node 116076 2 (.node 116072 4 .leaf .leaf) .leaf) (.node 116082 1 .leaf .leaf)) (.node 116090 1 (.node 116088 1 .leaf .leaf) (.node 116154 4 .leaf .leaf))) (.node 116170 1 (.node 116164 1 (.node 116160 2 .leaf .leaf) (.node 116166 1 .leaf .leaf)) (.node 116236 4 (.node 116172 1 .leaf .leaf) (.node 116240 2 .leaf .leaf)))))))) (.node 117876 4 (.node 117060 2 (.node 116652 2 (.node 116418 1 (.node 116330 1 (.node 116318 4 (.node 116252 1 (.node 116248 1 (.node 116246 1 .leaf .leaf) .leaf) (.node 116254 1 .leaf .leaf)) (.node 116324 2 (.node 116322 2 .leaf .leaf) (.node 116328 1 .leaf .leaf))) (.node 116406 2 (.node 116400 4 (.node 116336 1 (.node 116334 1 .leaf .leaf) .leaf) (.node 116404 2 .leaf .leaf)) (.node 116412 1 (.node 116410 1 .leaf .leaf) (.node 116416 1 .leaf .leaf)))) (.node 116568 2 (.node 116494 1 (.node 116488 2 (.node 116486 2 (.node 116482 4 .leaf .leaf) .leaf) (.node 116492 1 .leaf .leaf)) (.node 116500 1 (.node 116498 1 .leaf .leaf) (.node 116564 4 .leaf .leaf))) (.node 116580 1 (.node 116574 1 (.node 116570 2 .leaf .leaf) (.node 116576 1 .leaf .leaf)) (.node 116646 4 (.node 116582 1 .leaf .leaf) (.node 116650 2 .leaf .leaf))))) (.node 116826 1 (.node 116740 1 (.node 116728 4 (.node 116662 1 (.node 116658 1 (.node 116656 1 .leaf .leaf) .leaf) (.node 116664 1 .leaf .leaf)) (.node 116734 2 (.node 116732 2 .leaf .leaf) (.node 116738 1 .leaf .leaf))) (.node 116814 2 (.node 116746 1 (.node 116744 1 .leaf .leaf) (.node 116810 4 .leaf .leaf)) (.node 116820 1 (.node 116816 2 .leaf .leaf) (.node 116822 1 .leaf .leaf)))) (.node 116974 4 (.node 116902 1 (.node 116896 2 (.node 116892 4 (.node 116828 1 .leaf .leaf) .leaf) (.node 116898 2 .leaf .leaf)) (.node 116908 1 (.node 116904 1 .leaf .leaf) (.node 116910 1 .leaf .leaf))) (.node 116986 1 (.node 116980 2 (.node 116978 2 .leaf .leaf) (.node 116984 1 .leaf .leaf)) (.node 116992 1 (.node 116990 1 .leaf .leaf) (.node 117056 4 .leaf .leaf)))))) (.node 117470 2 (.node 117236 1 (.node 117148 1 (.node 117074 1 (.node 117068 1 (.node 117066 1 (.node 117062 2 .leaf .leaf) .leaf) (.node 117072 1 .leaf .leaf)) (.node 117142 2 (.node 117138 4 .leaf .leaf) (.node 117144 2 .leaf .leaf))) (.node 117224 2 (.node 117156 1 (.node 117154 1 (.node 117150 1 .leaf .leaf) .leaf) (.node 117220 4 .leaf .leaf)) (.node 117230 1 (.node 117226 2 .leaf .leaf) (.node 117232 1 .leaf .leaf)))) (.node 117384 4 (.node 117312 1 (.node 117306 2 (.node 117302 4 (.node 117238 1 .leaf .leaf) .leaf) (.node 117308 2 .leaf .leaf)) (.node 117318 1 (.node 117314 1 .leaf .leaf) (.node 117320 1 .leaf .leaf))) (.node 117396 1 (.node 117390 2 (.node 117388 2 .leaf .leaf) (.node 117394 1 .leaf .leaf)) (.node 117402 1 (.node 117400 1 .leaf .leaf) (.node 117466 4 .leaf .leaf))))) (.node 117642 1 (.node 117558 1 (.node 117484 1 (.node 117478 1 (.node 117476 1 (.node 117472 2 .leaf .leaf) .leaf) (.node 117482 1 .leaf .leaf)) (.node 117552 2 (.node 117548 4 .leaf .leaf) (.node 117554 2 .leaf .leaf))) (.node 117630 4 (.node 117564 1 (.node 117560 1 .leaf .leaf) (.node 117566 1 .leaf .leaf)) (.node 117636 2 (.node 117634 2 .leaf .leaf) (.node 117640 1 .leaf .leaf)))) (.node 117730 1 (.node 117718 2 (.node 117712 4 (.node 117648 1 (.node 117646 1 .leaf .leaf) .leaf) (.node 117716 2 .leaf .leaf)) (.node 117724 1 (.node 117722 1 .leaf .leaf) (.node 117728 1 .leaf .leaf))) (.node 117804 1 (.node 117798 2 (.node 117794 4 .leaf .leaf) (.node 117800 2 .leaf .leaf)) (.node 117810 1 (.node 117806 1 .leaf .leaf) (.node 117812 1 .leaf .leaf))))))) (.node 122714 1 (.node 121834 1 (.node 118046 2 (.node 117964 2 (.node 117892 1 (.node 117886 1 (.node 117882 2 (.node 117880 2 .leaf .leaf) .leaf) (.node 117888 1 .leaf .leaf)) (.node 117958 4 (.node 117894 1 .leaf .leaf) (.node 117962 2 .leaf .leaf))) (.node 118040 4 (.node 117974 1 (.node 117970 1 (.node 117968 1 .leaf .leaf) .leaf) (.node 117976 1 .leaf .leaf)) (.node 118043 2 (.node 118041 3 .leaf .leaf) (.node 118044 2 .leaf .leaf)))) (.node 118059 1 (.node 118053 1 (.node 118050 1 (.node 118049 2 (.node 118047 2 .leaf .leaf) .leaf) (.node 118052 1 .leaf .leaf)) (.node 118056 1 (.node 118055 1 .leaf .leaf) (.node 118058 1 .leaf .leaf))) (.node 121822 1 (.node 121816 3 (.node 121812 18 .leaf .leaf) (.node 121818 2 .leaf .leaf)) (.node 121828 2 (.node 121824 1 .leaf .leaf) (.node 121830 1 .leaf .leaf))))) (.node 122226 1 (.node 121982 1 (.node 121900 3 (.node 121894 4 (.node 121840 1 (.node 121836 1 .leaf .leaf) .leaf) (.node 121898 1 .leaf .leaf)) (.node 121976 4 (.node 121906 1 .leaf .leaf) (.node 121980 1 .leaf .leaf))) (.node 122140 1 (.node 122062 1 (.node 122058 1 .leaf .leaf) (.node 122064 1 .leaf .leaf)) (.node 122146 1 (.node 122144 1 .leaf .leaf) (.node 122222 1 .leaf .leaf)))) (.node 122472 1 (.node 122386 1 (.node 122308 1 (.node 122304 1 (.node 122228 1 .leaf .leaf) .leaf) (.node 122310 1 .leaf .leaf)) (.node 122392 1 (.node 122390 1 .leaf .leaf) (.node 122468 1 .leaf .leaf))) (.node 122556 1 (.node 122550 1 (.node 122474 1 .leaf .leaf) (.node 122554 1 .leaf .leaf)) (.node 122636 1 (.node 122632 1 .leaf .leaf) (.node 122638 1 .leaf .leaf)))))) (.node 123622 1 (.node 123206 1 (.node 122960 1 (.node 122802 1 (.node 122796 1 (.node 122720 1 (.node 122718 1 .leaf .leaf) .leaf) (.node 122800 1 .leaf .leaf)) (.node 122882 1 (.node 122878 1 .leaf .leaf) (.node 122884 1 .leaf .leaf))) (.node 123048 1 (.node 123042 1 (.node 122966 1 (.node 122964 1 .leaf .leaf) .leaf) (.node 123046 1 .leaf .leaf)) (.node 123128 1 (.node 123124 1 .leaf .leaf) (.node 123130 1 .leaf .leaf)))) (.node 123452 1 (.node 123294 1 (.node 123288 1 (.node 123212 1 (.node 123210 1 .leaf .leaf) .leaf) (.node 123292 1 .leaf .leaf)) (.node 123374 1 (.node 123370 1 .leaf .leaf) (.node 123376 1 .leaf .leaf))) (.node 123538 1 (.node 123458 1 (.node 123456 1 .leaf .leaf) (.node 123534 1 .leaf .leaf)) (.node 123616 1 (.node 123540 1 .leaf .leaf) (.node 123620 1 .leaf .leaf))))) (.node 124112 1 (.node 123868 1 (.node 123784 1 (.node 123704 1 (.node 123702 1 (.node 123698 1 .leaf .leaf) .leaf) (.node 123780 1 .leaf .leaf)) (.node 123862 1 (.node 123786 1 .leaf .leaf) (.node 123866 1 .leaf .leaf))) (.node 124026 1 (.node 123948 1 (.node 123944 1 .leaf .leaf) (.node 123950 1 .leaf .leaf)) (.node 124032 1 (.node 124030 1 .leaf .leaf) (.node 124108 1 .leaf .leaf)))) (.node 124358 1 (.node 124272 1 (.node 124194 1 (.node 124190 1 (.node 124114 1 .leaf .leaf) .leaf) (.node 124196 1 .leaf .leaf)) (.node 124278 1 (.node 124276 1 .leaf .leaf) (.node 124354 1 .leaf .leaf))) (.node 124442 1 (.node 124436 1 (.node 124360 1 .leaf .leaf) (.node 124440 1 .leaf .leaf)) (.node 124522 1 (.node 124518 1 .leaf .leaf) (.node 124524 1 .leaf .leaf)))))))))
private def tnaf4QuintTree_L_R_L : RankBst := (.node 103280 2 tnaf4QuintTree_L_R_L_L tnaf4QuintTree_L_R_L_R)
private def tnaf4QuintTree_L_R_R_L : RankBst := (.node 128211 2 (.node 126577 1 (.node 125761 1 (.node 125427 1 (.node 125092 1 (.node 124846 1 (.node 124688 1 (.node 124682 1 (.node 124606 1 (.node 124604 1 .leaf .leaf) .leaf) (.node 124686 1 .leaf .leaf)) (.node 124768 1 (.node 124764 1 .leaf .leaf) (.node 124770 1 .leaf .leaf))) (.node 124934 1 (.node 124928 1 (.node 124852 1 (.node 124850 1 .leaf .leaf) .leaf) (.node 124932 1 .leaf .leaf)) (.node 125014 1 (.node 125010 1 .leaf .leaf) (.node 125016 1 .leaf .leaf)))) (.node 125338 1 (.node 125180 1 (.node 125174 1 (.node 125098 1 (.node 125096 1 .leaf .leaf) .leaf) (.node 125178 1 .leaf .leaf)) (.node 125260 1 (.node 125256 1 .leaf .leaf) (.node 125262 1 .leaf .leaf))) (.node 125421 1 (.node 125344 1 (.node 125342 1 .leaf .leaf) (.node 125420 1 .leaf .leaf)) (.node 125424 1 (.node 125423 1 .leaf .leaf) (.node 125426 1 .leaf .leaf))))) (.node 125591 9 (.node 125523 4 (.node 125511 7 (.node 125505 17 (.node 125503 30 (.node 125429 1 .leaf .leaf) .leaf) (.node 125509 16 .leaf .leaf)) (.node 125517 8 (.node 125515 5 .leaf .leaf) (.node 125521 10 .leaf .leaf))) (.node 125539 9 (.node 125533 4 (.node 125529 3 (.node 125527 8 .leaf .leaf) .leaf) (.node 125535 3 .leaf .leaf)) (.node 125585 43 (.node 125541 4 .leaf .leaf) (.node 125587 6 .leaf .leaf)))) (.node 125675 1 (.node 125621 1 (.node 125599 1 (.node 125597 5 (.node 125593 5 .leaf .leaf) .leaf) (.node 125603 1 .leaf .leaf)) (.node 125669 6 (.node 125667 10 .leaf .leaf) (.node 125673 1 .leaf .leaf))) (.node 125749 3 (.node 125681 1 (.node 125679 1 .leaf .leaf) (.node 125685 1 .leaf .leaf)) (.node 125755 1 (.node 125751 2 .leaf .leaf) (.node 125757 1 .leaf .leaf)))))) (.node 126171 1 (.node 125997 2 (.node 125849 1 (.node 125837 1 (.node 125831 3 (.node 125767 1 (.node 125763 1 .leaf .leaf) .leaf) (.node 125833 2 .leaf .leaf)) (.node 125843 1 (.node 125839 1 .leaf .leaf) (.node 125845 1 .leaf .leaf))) (.node 125925 1 (.node 125919 1 (.node 125915 2 (.node 125913 3 .leaf .leaf) .leaf) (.node 125921 1 .leaf .leaf)) (.node 125931 1 (.node 125927 1 .leaf .leaf) (.node 125995 3 .leaf .leaf)))) (.node 126085 1 (.node 126013 1 (.node 126007 1 (.node 126003 1 (.node 126001 1 .leaf .leaf) .leaf) (.node 126009 1 .leaf .leaf)) (.node 126079 2 (.node 126077 3 .leaf .leaf) (.node 126083 1 .leaf .leaf))) (.node 126159 3 (.node 126091 1 (.node 126089 1 .leaf .leaf) (.node 126095 1 .leaf .leaf)) (.node 126165 1 (.node 126161 2 .leaf .leaf) (.node 126167 1 .leaf .leaf))))) (.node 126405 3 (.node 126259 1 (.node 126247 1 (.node 126241 3 (.node 126177 1 (.node 126173 1 .leaf .leaf) .leaf) (.node 126243 2 .leaf .leaf)) (.node 126253 1 (.node 126249 1 .leaf .leaf) (.node 126255 1 .leaf .leaf))) (.node 126331 1 (.node 126325 2 (.node 126323 3 .leaf .leaf) (.node 126329 1 .leaf .leaf)) (.node 126337 1 (.node 126335 1 .leaf .leaf) (.node 126341 1 .leaf .leaf)))) (.node 126493 1 (.node 126419 1 (.node 126413 1 (.node 126411 1 (.node 126407 2 .leaf .leaf) .leaf) (.node 126417 1 .leaf .leaf)) (.node 126487 3 (.node 126423 1 .leaf .leaf) (.node 126489 2 .leaf .leaf))) (.node 126505 1 (.node 126499 1 (.node 126495 1 .leaf .leaf) (.node 126501 1 .leaf .leaf)) (.node 126571 2 (.node 126569 3 .leaf .leaf) (.node 126575 1 .leaf .leaf))))))) (.node 127395 1 (.node 126987 1 (.node 126815 3 (.node 126665 1 (.node 126653 2 (.node 126587 1 (.node 126583 1 (.node 126581 1 .leaf .leaf) .leaf) (.node 126651 3 .leaf .leaf)) (.node 126659 1 (.node 126657 1 .leaf .leaf) (.node 126663 1 .leaf .leaf))) (.node 126741 1 (.node 126735 2 (.node 126733 3 (.node 126669 1 .leaf .leaf) .leaf) (.node 126739 1 .leaf .leaf)) (.node 126747 1 (.node 126745 1 .leaf .leaf) (.node 126751 1 .leaf .leaf)))) (.node 126903 1 (.node 126829 1 (.node 126823 1 (.node 126821 1 (.node 126817 2 .leaf .leaf) .leaf) (.node 126827 1 .leaf .leaf)) (.node 126897 3 (.node 126833 1 .leaf .leaf) (.node 126899 2 .leaf .leaf))) (.node 126915 1 (.node 126909 1 (.node 126905 1 .leaf .leaf) (.node 126911 1 .leaf .leaf)) (.node 126981 2 (.node 126979 3 .leaf .leaf) (.node 126985 1 .leaf .leaf))))) (.node 127161 1 (.node 127075 1 (.node 127063 2 (.node 126997 1 (.node 126993 1 (.node 126991 1 .leaf .leaf) .leaf) (.node 127061 3 .leaf .leaf)) (.node 127069 1 (.node 127067 1 .leaf .leaf) (.node 127073 1 .leaf .leaf))) (.node 127149 1 (.node 127143 3 (.node 127079 1 .leaf .leaf) (.node 127145 2 .leaf .leaf)) (.node 127155 1 (.node 127151 1 .leaf .leaf) (.node 127157 1 .leaf .leaf)))) (.node 127309 2 (.node 127237 1 (.node 127231 1 (.node 127227 2 (.node 127225 3 .leaf .leaf) .leaf) (.node 127233 1 .leaf .leaf)) (.node 127243 1 (.node 127239 1 .leaf .leaf) (.node 127307 3 .leaf .leaf))) (.node 127321 1 (.node 127315 1 (.node 127313 1 .leaf .leaf) (.node 127319 1 .leaf .leaf)) (.node 127389 3 (.node 127325 1 .leaf .leaf) (.node 127391 2 .leaf .leaf)))))) (.node 127805 1 (.node 127571 1 (.node 127483 1 (.node 127471 3 (.node 127403 1 (.node 127401 1 (.node 127397 1 .leaf .leaf) .leaf) (.node 127407 1 .leaf .leaf)) (.node 127477 1 (.node 127473 2 .leaf .leaf) (.node 127479 1 .leaf .leaf))) (.node 127559 1 (.node 127553 3 (.node 127489 1 (.node 127485 1 .leaf .leaf) .leaf) (.node 127555 2 .leaf .leaf)) (.node 127565 1 (.node 127561 1 .leaf .leaf) (.node 127567 1 .leaf .leaf)))) (.node 127719 2 (.node 127647 1 (.node 127641 1 (.node 127637 2 (.node 127635 3 .leaf .leaf) .leaf) (.node 127643 1 .leaf .leaf)) (.node 127653 1 (.node 127649 1 .leaf .leaf) (.node 127717 3 .leaf .leaf))) (.node 127731 1 (.node 127725 1 (.node 127723 1 .leaf .leaf) (.node 127729 1 .leaf .leaf)) (.node 127799 3 (.node 127735 1 .leaf .leaf) (.node 127801 2 .leaf .leaf))))) (.node 127977 1 (.node 127893 1 (.node 127881 3 (.node 127813 1 (.node 127811 1 (.node 127807 1 .leaf .leaf) .leaf) (.node 127817 1 .leaf .leaf)) (.node 127887 1 (.node 127883 2 .leaf .leaf) (.node 127889 1 .leaf .leaf))) (.node 127965 2 (.node 127899 1 (.node 127895 1 .leaf .leaf) (.node 127963 3 .leaf .leaf)) (.node 127971 1 (.node 127969 1 .leaf .leaf) (.node 127975 1 .leaf .leaf)))) (.node 128127 3 (.node 128053 1 (.node 128047 2 (.node 128045 3 (.node 127981 1 .leaf .leaf) .leaf) (.node 128051 1 .leaf .leaf)) (.node 128059 1 (.node 128057 1 .leaf .leaf) (.node 128063 1 .leaf .leaf))) (.node 128139 1 (.node 128133 1 (.node 128129 2 .leaf .leaf) (.node 128135 1 .leaf .leaf)) (.node 128145 1 (.node 128141 1 .leaf .leaf) (.node 128209 3 .leaf .leaf)))))))) (.node 133705 2 (.node 129031 2 (.node 128621 2 (.node 128387 1 (.node 128299 1 (.node 128227 1 (.node 128221 1 (.node 128217 1 (.node 128215 1 .leaf .leaf) .leaf) (.node 128223 1 .leaf .leaf)) (.node 128293 2 (.node 128291 3 .leaf .leaf) (.node 128297 1 .leaf .leaf))) (.node 128375 2 (.node 128309 1 (.node 128305 1 (.node 128303 1 .leaf .leaf) .leaf) (.node 128373 3 .leaf .leaf)) (.node 128381 1 (.node 128379 1 .leaf .leaf) (.node 128385 1 .leaf .leaf)))) (.node 128537 3 (.node 128463 1 (.node 128457 2 (.node 128455 3 (.node 128391 1 .leaf .leaf) .leaf) (.node 128461 1 .leaf .leaf)) (.node 128469 1 (.node 128467 1 .leaf .leaf) (.node 128473 1 .leaf .leaf))) (.node 128549 1 (.node 128543 1 (.node 128539 2 .leaf .leaf) (.node 128545 1 .leaf .leaf)) (.node 128555 1 (.node 128551 1 .leaf .leaf) (.node 128619 3 .leaf .leaf))))) (.node 128797 1 (.node 128709 1 (.node 128637 1 (.node 128631 1 (.node 128627 1 (.node 128625 1 .leaf .leaf) .leaf) (.node 128633 1 .leaf .leaf)) (.node 128703 2 (.node 128701 3 .leaf .leaf) (.node 128707 1 .leaf .leaf))) (.node 128785 2 (.node 128719 1 (.node 128715 1 (.node 128713 1 .leaf .leaf) .leaf) (.node 128783 3 .leaf .leaf)) (.node 128791 1 (.node 128789 1 .leaf .leaf) (.node 128795 1 .leaf .leaf)))) (.node 128947 3 (.node 128873 1 (.node 128867 2 (.node 128865 3 (.node 128801 1 .leaf .leaf) .leaf) (.node 128871 1 .leaf .leaf)) (.node 128879 1 (.node 128877 1 .leaf .leaf) (.node 128883 1 .leaf .leaf))) (.node 128959 1 (.node 128953 1 (.node 128949 2 .leaf .leaf) (.node 128955 1 .leaf .leaf)) (.node 128965 1 (.node 128961 1 .leaf .leaf) (.node 129029 3 .leaf .leaf)))))) (.node 132973 5 (.node 129128 1 (.node 129114 2 (.node 129047 1 (.node 129041 1 (.node 129037 1 (.node 129035 1 .leaf .leaf) .leaf) (.node 129043 1 .leaf .leaf)) (.node 129111 3 (.node 129110 3 .leaf .leaf) (.node 129113 2 .leaf .leaf))) (.node 129122 1 (.node 129119 1 (.node 129117 1 (.node 129116 1 .leaf .leaf) .leaf) (.node 129120 1 .leaf .leaf)) (.node 129125 1 (.node 129123 1 .leaf .leaf) (.node 129126 1 .leaf .leaf)))) (.node 132903 19 (.node 132891 9 (.node 132885 42 (.node 132883 15 (.node 129129 1 .leaf .leaf) .leaf) (.node 132889 5 .leaf .leaf)) (.node 132897 8 (.node 132895 3 .leaf .leaf) (.node 132901 4 .leaf .leaf))) (.node 132919 4 (.node 132909 4 (.node 132907 3 .leaf .leaf) (.node 132915 5 .leaf .leaf)) (.node 132967 9 (.node 132965 17 .leaf .leaf) (.node 132971 5 .leaf .leaf))))) (.node 133375 2 (.node 133211 2 (.node 133129 2 (.node 133053 1 (.node 133049 2 (.node 133047 10 .leaf .leaf) .leaf) (.node 133055 1 .leaf .leaf)) (.node 133135 1 (.node 133131 2 .leaf .leaf) (.node 133137 1 .leaf .leaf))) (.node 133293 2 (.node 133217 1 (.node 133213 2 .leaf .leaf) (.node 133219 1 .leaf .leaf)) (.node 133299 1 (.node 133295 2 .leaf .leaf) (.node 133301 1 .leaf .leaf)))) (.node 133541 2 (.node 133459 2 (.node 133383 1 (.node 133381 1 (.node 133377 2 .leaf .leaf) .leaf) (.node 133457 2 .leaf .leaf)) (.node 133465 1 (.node 133463 1 .leaf .leaf) (.node 133539 2 .leaf .leaf))) (.node 133623 2 (.node 133547 1 (.node 133545 1 .leaf .leaf) (.node 133621 2 .leaf .leaf)) (.node 133629 1 (.node 133627 1 .leaf .leaf) (.node 133703 2 .leaf .leaf))))))) (.node 135103 1 (.node 134441 2 (.node 134039 1 (.node 133873 1 (.node 133791 1 (.node 133785 2 (.node 133711 1 (.node 133709 1 .leaf .leaf) .leaf) (.node 133787 2 .leaf .leaf)) (.node 133867 2 (.node 133793 1 .leaf .leaf) (.node 133869 2 .leaf .leaf))) (.node 133957 1 (.node 133951 2 (.node 133949 2 (.node 133875 1 .leaf .leaf) .leaf) (.node 133955 1 .leaf .leaf)) (.node 134033 2 (.node 134031 2 .leaf .leaf) (.node 134037 1 .leaf .leaf)))) (.node 134277 2 (.node 134195 2 (.node 134119 1 (.node 134115 2 (.node 134113 2 .leaf .leaf) .leaf) (.node 134121 1 .leaf .leaf)) (.node 134201 1 (.node 134197 2 .leaf .leaf) (.node 134203 1 .leaf .leaf))) (.node 134359 2 (.node 134283 1 (.node 134279 2 .leaf .leaf) (.node 134285 1 .leaf .leaf)) (.node 134365 1 (.node 134361 2 .leaf .leaf) (.node 134367 1 .leaf .leaf))))) (.node 134771 2 (.node 134607 2 (.node 134525 2 (.node 134449 1 (.node 134447 1 (.node 134443 2 .leaf .leaf) .leaf) (.node 134523 2 .leaf .leaf)) (.node 134531 1 (.node 134529 1 .leaf .leaf) (.node 134605 2 .leaf .leaf))) (.node 134689 2 (.node 134613 1 (.node 134611 1 .leaf .leaf) (.node 134687 2 .leaf .leaf)) (.node 134695 1 (.node 134693 1 .leaf .leaf) (.node 134769 2 .leaf .leaf)))) (.node 134939 1 (.node 134857 1 (.node 134851 2 (.node 134777 1 (.node 134775 1 .leaf .leaf) .leaf) (.node 134853 2 .leaf .leaf)) (.node 134933 2 (.node 134859 1 .leaf .leaf) (.node 134935 2 .leaf .leaf))) (.node 135021 1 (.node 135015 2 (.node 134941 1 .leaf .leaf) (.node 135017 2 .leaf .leaf)) (.node 135097 2 (.node 135023 1 .leaf .leaf) (.node 135099 2 .leaf .leaf)))))) (.node 135837 2 (.node 135507 2 (.node 135269 1 (.node 135187 1 (.node 135181 2 (.node 135179 2 (.node 135105 1 .leaf .leaf) .leaf) (.node 135185 1 .leaf .leaf)) (.node 135263 2 (.node 135261 2 .leaf .leaf) (.node 135267 1 .leaf .leaf))) (.node 135425 2 (.node 135349 1 (.node 135345 2 (.node 135343 2 .leaf .leaf) .leaf) (.node 135351 1 .leaf .leaf)) (.node 135431 1 (.node 135427 2 .leaf .leaf) (.node 135433 1 .leaf .leaf)))) (.node 135673 2 (.node 135591 2 (.node 135515 1 (.node 135513 1 (.node 135509 2 .leaf .leaf) .leaf) (.node 135589 2 .leaf .leaf)) (.node 135597 1 (.node 135595 1 .leaf .leaf) (.node 135671 2 .leaf .leaf))) (.node 135755 2 (.node 135679 1 (.node 135677 1 .leaf .leaf) (.node 135753 2 .leaf .leaf)) (.node 135761 1 (.node 135759 1 .leaf .leaf) (.node 135835 2 .leaf .leaf))))) (.node 136169 1 (.node 136005 1 (.node 135923 1 (.node 135917 2 (.node 135843 1 (.node 135841 1 .leaf .leaf) .leaf) (.node 135919 2 .leaf .leaf)) (.node 135999 2 (.node 135925 1 .leaf .leaf) (.node 136001 2 .leaf .leaf))) (.node 136087 1 (.node 136081 2 (.node 136007 1 .leaf .leaf) (.node 136083 2 .leaf .leaf)) (.node 136163 2 (.node 136089 1 .leaf .leaf) (.node 136165 2 .leaf .leaf)))) (.node 136335 1 (.node 136253 1 (.node 136247 2 (.node 136245 2 (.node 136171 1 .leaf .leaf) .leaf) (.node 136251 1 .leaf .leaf)) (.node 136329 2 (.node 136327 2 .leaf .leaf) (.node 136333 1 .leaf .leaf))) (.node 136417 1 (.node 136411 2 (.node 136409 2 .leaf .leaf) (.node 136415 1 .leaf .leaf)) (.node 136491 2 (.node 136490 3 .leaf .leaf) (.node 136493 2 .leaf .leaf)))))))))
private def tnaf4QuintTree_L_R_R_R : RankBst := (.node 148957 3 (.node 146248 1 (.node 138872 1 (.node 137474 1 (.node 136740 1 (.node 136588 1 (.node 136576 1 (.node 136499 1 (.node 136497 1 (.node 136496 1 .leaf .leaf) .leaf) (.node 136572 16 .leaf .leaf)) (.node 136582 2 (.node 136578 2 .leaf .leaf) (.node 136584 1 .leaf .leaf))) (.node 136658 1 (.node 136608 1 (.node 136606 1 (.node 136590 1 .leaf .leaf) .leaf) (.node 136654 2 .leaf .leaf)) (.node 136672 1 (.node 136664 2 .leaf .leaf) (.node 136736 1 .leaf .leaf)))) (.node 137146 1 (.node 136982 1 (.node 136900 1 (.node 136822 1 (.node 136818 1 .leaf .leaf) .leaf) (.node 136904 1 .leaf .leaf)) (.node 137064 1 (.node 136986 1 .leaf .leaf) (.node 137068 1 .leaf .leaf))) (.node 137310 1 (.node 137228 1 (.node 137150 1 .leaf .leaf) (.node 137232 1 .leaf .leaf)) (.node 137392 1 (.node 137314 1 .leaf .leaf) (.node 137396 1 .leaf .leaf))))) (.node 138212 1 (.node 137806 1 (.node 137642 1 (.node 137560 1 (.node 137556 1 (.node 137478 1 .leaf .leaf) .leaf) (.node 137638 1 .leaf .leaf)) (.node 137724 1 (.node 137720 1 .leaf .leaf) (.node 137802 1 .leaf .leaf))) (.node 138048 1 (.node 137966 1 (.node 137888 1 (.node 137884 1 .leaf .leaf) .leaf) (.node 137970 1 .leaf .leaf)) (.node 138130 1 (.node 138052 1 .leaf .leaf) (.node 138134 1 .leaf .leaf)))) (.node 138544 1 (.node 138380 1 (.node 138298 1 (.node 138294 1 (.node 138216 1 .leaf .leaf) .leaf) (.node 138376 1 .leaf .leaf)) (.node 138462 1 (.node 138458 1 .leaf .leaf) (.node 138540 1 .leaf .leaf))) (.node 138708 1 (.node 138626 1 (.node 138622 1 .leaf .leaf) (.node 138704 1 .leaf .leaf)) (.node 138790 1 (.node 138786 1 .leaf .leaf) (.node 138868 1 .leaf .leaf)))))) (.node 143952 4 (.node 139610 1 (.node 139278 1 (.node 139114 1 (.node 139032 1 (.node 138954 1 (.node 138950 1 .leaf .leaf) .leaf) (.node 139036 1 .leaf .leaf)) (.node 139196 1 (.node 139118 1 .leaf .leaf) (.node 139200 1 .leaf .leaf))) (.node 139446 1 (.node 139364 1 (.node 139360 1 (.node 139282 1 .leaf .leaf) .leaf) (.node 139442 1 .leaf .leaf)) (.node 139528 1 (.node 139524 1 .leaf .leaf) (.node 139606 1 .leaf .leaf)))) (.node 140016 1 (.node 139852 1 (.node 139770 1 (.node 139692 1 (.node 139688 1 .leaf .leaf) .leaf) (.node 139774 1 .leaf .leaf)) (.node 139934 1 (.node 139856 1 .leaf .leaf) (.node 139938 1 .leaf .leaf))) (.node 140180 1 (.node 140098 1 (.node 140020 1 .leaf .leaf) (.node 140102 1 .leaf .leaf)) (.node 140183 1 (.node 140181 1 .leaf .leaf) (.node 140184 1 .leaf .leaf))))) (.node 144854 1 (.node 144198 1 (.node 143970 2 (.node 143962 1 (.node 143958 2 (.node 143956 1 .leaf .leaf) .leaf) (.node 143964 1 .leaf .leaf)) (.node 144052 2 (.node 144034 2 .leaf .leaf) (.node 144116 1 .leaf .leaf))) (.node 144526 1 (.node 144362 1 (.node 144280 1 .leaf .leaf) (.node 144444 1 .leaf .leaf)) (.node 144690 1 (.node 144608 1 .leaf .leaf) (.node 144772 1 .leaf .leaf)))) (.node 145592 1 (.node 145264 1 (.node 145100 1 (.node 145018 1 (.node 144936 1 .leaf .leaf) .leaf) (.node 145182 1 .leaf .leaf)) (.node 145428 1 (.node 145346 1 .leaf .leaf) (.node 145510 1 .leaf .leaf))) (.node 145920 1 (.node 145756 1 (.node 145674 1 .leaf .leaf) (.node 145838 1 .leaf .leaf)) (.node 146084 1 (.node 146002 1 .leaf .leaf) (.node 146166 1 .leaf .leaf))))))) (.node 148141 2 (.node 147733 47 (.node 147643 25 (.node 146986 1 (.node 146658 1 (.node 146494 1 (.node 146412 1 (.node 146330 1 .leaf .leaf) .leaf) (.node 146576 1 .leaf .leaf)) (.node 146822 1 (.node 146740 1 .leaf .leaf) (.node 146904 1 .leaf .leaf))) (.node 147396 1 (.node 147232 1 (.node 147150 1 (.node 147068 1 .leaf .leaf) .leaf) (.node 147314 1 .leaf .leaf)) (.node 147560 1 (.node 147478 1 .leaf .leaf) (.node 147561 1 .leaf .leaf)))) (.node 147669 4 (.node 147657 7 (.node 147651 5 (.node 147649 11 (.node 147645 15 .leaf .leaf) .leaf) (.node 147655 8 .leaf .leaf)) (.node 147663 6 (.node 147661 46 .leaf .leaf) (.node 147667 16 .leaf .leaf))) (.node 147681 5 (.node 147675 6 (.node 147673 8 .leaf .leaf) (.node 147679 51 .leaf .leaf)) (.node 147727 12 (.node 147725 16 .leaf .leaf) (.node 147731 8 .leaf .leaf))))) (.node 147907 1 (.node 147821 1 (.node 147809 9 (.node 147743 6 (.node 147739 9 (.node 147737 5 .leaf .leaf) .leaf) (.node 147807 13 .leaf .leaf)) (.node 147815 7 (.node 147813 10 .leaf .leaf) (.node 147819 1 .leaf .leaf))) (.node 147895 2 (.node 147889 10 (.node 147825 1 .leaf .leaf) (.node 147891 11 .leaf .leaf)) (.node 147901 1 (.node 147897 2 .leaf .leaf) (.node 147903 1 .leaf .leaf)))) (.node 148055 3 (.node 147983 1 (.node 147977 2 (.node 147973 3 (.node 147971 12 .leaf .leaf) .leaf) (.node 147979 2 .leaf .leaf)) (.node 147989 1 (.node 147985 1 .leaf .leaf) (.node 148053 4 .leaf .leaf))) (.node 148067 1 (.node 148061 2 (.node 148059 2 .leaf .leaf) (.node 148065 1 .leaf .leaf)) (.node 148135 4 (.node 148071 1 .leaf .leaf) (.node 148137 3 .leaf .leaf)))))) (.node 148551 2 (.node 148317 1 (.node 148229 1 (.node 148217 4 (.node 148149 1 (.node 148147 1 (.node 148143 2 .leaf .leaf) .leaf) (.node 148153 1 .leaf .leaf)) (.node 148223 2 (.node 148219 3 .leaf .leaf) (.node 148225 2 .leaf .leaf))) (.node 148305 2 (.node 148299 4 (.node 148235 1 (.node 148231 1 .leaf .leaf) .leaf) (.node 148301 3 .leaf .leaf)) (.node 148311 1 (.node 148307 2 .leaf .leaf) (.node 148313 1 .leaf .leaf)))) (.node 148465 3 (.node 148393 1 (.node 148387 2 (.node 148383 3 (.node 148381 4 .leaf .leaf) .leaf) (.node 148389 2 .leaf .leaf)) (.node 148399 1 (.node 148395 1 .leaf .leaf) (.node 148463 4 .leaf .leaf))) (.node 148477 1 (.node 148471 2 (.node 148469 2 .leaf .leaf) (.node 148475 1 .leaf .leaf)) (.node 148545 4 (.node 148481 1 .leaf .leaf) (.node 148547 3 .leaf .leaf))))) (.node 148723 1 (.node 148639 1 (.node 148627 4 (.node 148559 1 (.node 148557 1 (.node 148553 2 .leaf .leaf) .leaf) (.node 148563 1 .leaf .leaf)) (.node 148633 2 (.node 148629 3 .leaf .leaf) (.node 148635 2 .leaf .leaf))) (.node 148711 3 (.node 148645 1 (.node 148641 1 .leaf .leaf) (.node 148709 4 .leaf .leaf)) (.node 148717 2 (.node 148715 2 .leaf .leaf) (.node 148721 1 .leaf .leaf)))) (.node 148873 4 (.node 148799 2 (.node 148793 3 (.node 148791 4 (.node 148727 1 .leaf .leaf) .leaf) (.node 148797 2 .leaf .leaf)) (.node 148805 1 (.node 148803 1 .leaf .leaf) (.node 148809 1 .leaf .leaf))) (.node 148885 1 (.node 148879 2 (.node 148875 3 .leaf .leaf) (.node 148881 2 .leaf .leaf)) (.node 148891 1 (.node 148887 1 .leaf .leaf) (.node 148955 4 .leaf .leaf)))))))) (.node 150531 1 (.node 149775 4 (.node 149367 3 (.node 149133 1 (.node 149045 2 (.node 148973 1 (.node 148967 1 (.node 148963 2 (.node 148961 2 .leaf .leaf) .leaf) (.node 148969 1 .leaf .leaf)) (.node 149039 3 (.node 149037 4 .leaf .leaf) (.node 149043 2 .leaf .leaf))) (.node 149121 3 (.node 149055 1 (.node 149051 1 (.node 149049 1 .leaf .leaf) .leaf) (.node 149119 4 .leaf .leaf)) (.node 149127 2 (.node 149125 2 .leaf .leaf) (.node 149131 1 .leaf .leaf)))) (.node 149283 4 (.node 149209 2 (.node 149203 3 (.node 149201 4 (.node 149137 1 .leaf .leaf) .leaf) (.node 149207 2 .leaf .leaf)) (.node 149215 1 (.node 149213 1 .leaf .leaf) (.node 149219 1 .leaf .leaf))) (.node 149295 1 (.node 149289 2 (.node 149285 3 .leaf .leaf) (.node 149291 2 .leaf .leaf)) (.node 149301 1 (.node 149297 1 .leaf .leaf) (.node 149365 4 .leaf .leaf))))) (.node 149541 1 (.node 149455 2 (.node 149383 1 (.node 149377 1 (.node 149373 2 (.node 149371 2 .leaf .leaf) .leaf) (.node 149379 1 .leaf .leaf)) (.node 149449 3 (.node 149447 4 .leaf .leaf) (.node 149453 2 .leaf .leaf))) (.node 149529 4 (.node 149461 1 (.node 149459 1 .leaf .leaf) (.node 149465 1 .leaf .leaf)) (.node 149535 2 (.node 149531 3 .leaf .leaf) (.node 149537 2 .leaf .leaf)))) (.node 149629 1 (.node 149617 2 (.node 149611 4 (.node 149547 1 (.node 149543 1 .leaf .leaf) .leaf) (.node 149613 3 .leaf .leaf)) (.node 149623 1 (.node 149619 2 .leaf .leaf) (.node 149625 1 .leaf .leaf))) (.node 149701 2 (.node 149695 3 (.node 149693 4 .leaf .leaf) (.node 149699 2 .leaf .leaf)) (.node 149707 1 (.node 149705 1 .leaf .leaf) (.node 149711 1 .leaf .leaf)))))) (.node 150185 4 (.node 149951 1 (.node 149863 2 (.node 149789 1 (.node 149783 2 (.node 149781 2 (.node 149777 3 .leaf .leaf) .leaf) (.node 149787 1 .leaf .leaf)) (.node 149857 4 (.node 149793 1 .leaf .leaf) (.node 149859 3 .leaf .leaf))) (.node 149939 4 (.node 149871 1 (.node 149869 1 (.node 149865 2 .leaf .leaf) .leaf) (.node 149875 1 .leaf .leaf)) (.node 149945 2 (.node 149941 3 .leaf .leaf) (.node 149947 2 .leaf .leaf)))) (.node 150039 1 (.node 150027 2 (.node 150021 4 (.node 149957 1 (.node 149953 1 .leaf .leaf) .leaf) (.node 150023 3 .leaf .leaf)) (.node 150033 1 (.node 150029 2 .leaf .leaf) (.node 150035 1 .leaf .leaf))) (.node 150111 2 (.node 150105 3 (.node 150103 4 .leaf .leaf) (.node 150109 2 .leaf .leaf)) (.node 150117 1 (.node 150115 1 .leaf .leaf) (.node 150121 1 .leaf .leaf))))) (.node 150357 2 (.node 150273 2 (.node 150199 1 (.node 150193 2 (.node 150191 2 (.node 150187 3 .leaf .leaf) .leaf) (.node 150197 1 .leaf .leaf)) (.node 150267 4 (.node 150203 1 .leaf .leaf) (.node 150269 3 .leaf .leaf))) (.node 150285 1 (.node 150279 1 (.node 150275 2 .leaf .leaf) (.node 150281 1 .leaf .leaf)) (.node 150351 3 (.node 150349 4 .leaf .leaf) (.node 150355 2 .leaf .leaf)))) (.node 150445 1 (.node 150433 3 (.node 150367 1 (.node 150363 1 (.node 150361 1 .leaf .leaf) .leaf) (.node 150431 4 .leaf .leaf)) (.node 150439 2 (.node 150437 2 .leaf .leaf) (.node 150443 1 .leaf .leaf))) (.node 150519 2 (.node 150513 4 (.node 150449 1 .leaf .leaf) (.node 150515 3 .leaf .leaf)) (.node 150525 1 (.node 150521 2 .leaf .leaf) (.node 150527 1 .leaf .leaf))))))) (.node 151268 1 (.node 150941 1 (.node 150767 2 (.node 150679 3 (.node 150607 1 (.node 150601 2 (.node 150597 3 (.node 150595 4 .leaf .leaf) .leaf) (.node 150603 2 .leaf .leaf)) (.node 150613 1 (.node 150609 1 .leaf .leaf) (.node 150677 4 .leaf .leaf))) (.node 150695 1 (.node 150689 1 (.node 150685 2 (.node 150683 2 .leaf .leaf) .leaf) (.node 150691 1 .leaf .leaf)) (.node 150761 3 (.node 150759 4 .leaf .leaf) (.node 150765 2 .leaf .leaf)))) (.node 150855 1 (.node 150843 3 (.node 150777 1 (.node 150773 1 (.node 150771 1 .leaf .leaf) .leaf) (.node 150841 4 .leaf .leaf)) (.node 150849 2 (.node 150847 2 .leaf .leaf) (.node 150853 1 .leaf .leaf))) (.node 150929 2 (.node 150923 4 (.node 150859 1 .leaf .leaf) (.node 150925 3 .leaf .leaf)) (.node 150935 1 (.node 150931 2 .leaf .leaf) (.node 150937 1 .leaf .leaf))))) (.node 151175 2 (.node 151089 3 (.node 151017 1 (.node 151011 2 (.node 151007 3 (.node 151005 4 .leaf .leaf) .leaf) (.node 151013 2 .leaf .leaf)) (.node 151023 1 (.node 151019 1 .leaf .leaf) (.node 151087 4 .leaf .leaf))) (.node 151101 1 (.node 151095 2 (.node 151093 2 .leaf .leaf) (.node 151099 1 .leaf .leaf)) (.node 151169 4 (.node 151105 1 .leaf .leaf) (.node 151171 3 .leaf .leaf)))) (.node 151256 2 (.node 151250 5 (.node 151183 1 (.node 151181 1 (.node 151177 2 .leaf .leaf) .leaf) (.node 151187 1 .leaf .leaf)) (.node 151253 3 (.node 151251 4 .leaf .leaf) (.node 151254 3 .leaf .leaf))) (.node 151262 1 (.node 151259 2 (.node 151257 2 .leaf .leaf) (.node 151260 1 .leaf .leaf)) (.node 151265 1 (.node 151263 1 .leaf .leaf) (.node 151266 1 .leaf .leaf)))))) (.node 155515 2 (.node 155113 1 (.node 155043 2 (.node 155031 5 (.node 155025 54 (.node 155023 7 (.node 151269 1 .leaf .leaf) .leaf) (.node 155029 5 .leaf .leaf)) (.node 155037 7 (.node 155035 3 .leaf .leaf) (.node 155041 2 .leaf .leaf))) (.node 155059 2 (.node 155053 1 (.node 155049 1 (.node 155047 1 .leaf .leaf) .leaf) (.node 155055 3 .leaf .leaf)) (.node 155107 8 (.node 155105 6 .leaf .leaf) (.node 155111 2 .leaf .leaf)))) (.node 155351 2 (.node 155269 2 (.node 155193 1 (.node 155189 1 (.node 155187 3 .leaf .leaf) .leaf) (.node 155195 1 .leaf .leaf)) (.node 155275 1 (.node 155271 1 .leaf .leaf) (.node 155277 1 .leaf .leaf))) (.node 155433 2 (.node 155357 1 (.node 155353 1 .leaf .leaf) (.node 155359 1 .leaf .leaf)) (.node 155439 1 (.node 155435 1 .leaf .leaf) (.node 155441 1 .leaf .leaf))))) (.node 155845 1 (.node 155681 1 (.node 155599 1 (.node 155523 1 (.node 155521 1 (.node 155517 1 .leaf .leaf) .leaf) (.node 155597 2 .leaf .leaf)) (.node 155605 1 (.node 155603 1 .leaf .leaf) (.node 155679 2 .leaf .leaf))) (.node 155763 1 (.node 155687 1 (.node 155685 1 .leaf .leaf) (.node 155761 2 .leaf .leaf)) (.node 155769 1 (.node 155767 1 .leaf .leaf) (.node 155843 2 .leaf .leaf)))) (.node 156013 1 (.node 155931 1 (.node 155925 2 (.node 155851 1 (.node 155849 1 .leaf .leaf) .leaf) (.node 155927 1 .leaf .leaf)) (.node 156007 2 (.node 155933 1 .leaf .leaf) (.node 156009 1 .leaf .leaf))) (.node 156095 1 (.node 156089 2 (.node 156015 1 .leaf .leaf) (.node 156091 1 .leaf .leaf)) (.node 156171 2 (.node 156097 1 .leaf .leaf) (.node 156173 1 .leaf .leaf)))))))))
private def tnaf4QuintTree_L_R_R : RankBst := (.node 136494 2 tnaf4QuintTree_L_R_R_L tnaf4QuintTree_L_R_R_R)
private def tnaf4QuintTree_L_R : RankBst := (.node 124600 1 tnaf4QuintTree_L_R_L tnaf4QuintTree_L_R_R)
private def tnaf4QuintTree_L : RankBst := (.node 90573 1 tnaf4QuintTree_L_L tnaf4QuintTree_L_R)
private def tnaf4QuintTree_R_L_L_L : RankBst := (.node 160370 1 (.node 158798 6 (.node 157647 2 (.node 156911 1 (.node 156581 2 (.node 156343 1 (.node 156261 1 (.node 156255 1 (.node 156253 2 (.node 156179 1 .leaf .leaf) .leaf) (.node 156259 1 .leaf .leaf)) (.node 156337 1 (.node 156335 2 .leaf .leaf) (.node 156341 1 .leaf .leaf))) (.node 156499 2 (.node 156423 1 (.node 156419 1 (.node 156417 2 .leaf .leaf) .leaf) (.node 156425 1 .leaf .leaf)) (.node 156505 1 (.node 156501 1 .leaf .leaf) (.node 156507 1 .leaf .leaf)))) (.node 156747 1 (.node 156665 1 (.node 156589 1 (.node 156587 1 (.node 156583 1 .leaf .leaf) .leaf) (.node 156663 2 .leaf .leaf)) (.node 156671 1 (.node 156669 1 .leaf .leaf) (.node 156745 2 .leaf .leaf))) (.node 156829 1 (.node 156753 1 (.node 156751 1 .leaf .leaf) (.node 156827 2 .leaf .leaf)) (.node 156835 1 (.node 156833 1 .leaf .leaf) (.node 156909 2 .leaf .leaf))))) (.node 157245 1 (.node 157079 1 (.node 156997 1 (.node 156991 2 (.node 156917 1 (.node 156915 1 .leaf .leaf) .leaf) (.node 156993 1 .leaf .leaf)) (.node 157073 2 (.node 156999 1 .leaf .leaf) (.node 157075 1 .leaf .leaf))) (.node 157163 1 (.node 157157 1 (.node 157155 2 (.node 157081 1 .leaf .leaf) .leaf) (.node 157161 1 .leaf .leaf)) (.node 157239 1 (.node 157237 2 .leaf .leaf) (.node 157243 1 .leaf .leaf)))) (.node 157483 2 (.node 157401 2 (.node 157325 1 (.node 157321 1 (.node 157319 2 .leaf .leaf) .leaf) (.node 157327 1 .leaf .leaf)) (.node 157407 1 (.node 157403 1 .leaf .leaf) (.node 157409 1 .leaf .leaf))) (.node 157565 2 (.node 157489 1 (.node 157485 1 .leaf .leaf) (.node 157491 1 .leaf .leaf)) (.node 157571 1 (.node 157567 1 .leaf .leaf) (.node 157573 1 .leaf .leaf)))))) (.node 158311 1 (.node 157981 1 (.node 157813 1 (.node 157731 1 (.node 157655 1 (.node 157653 1 (.node 157649 1 .leaf .leaf) .leaf) (.node 157729 2 .leaf .leaf)) (.node 157737 1 (.node 157735 1 .leaf .leaf) (.node 157811 2 .leaf .leaf))) (.node 157899 1 (.node 157893 2 (.node 157819 1 (.node 157817 1 .leaf .leaf) .leaf) (.node 157895 1 .leaf .leaf)) (.node 157975 2 (.node 157901 1 .leaf .leaf) (.node 157977 1 .leaf .leaf)))) (.node 158147 1 (.node 158065 1 (.node 158059 1 (.node 158057 2 (.node 157983 1 .leaf .leaf) .leaf) (.node 158063 1 .leaf .leaf)) (.node 158141 1 (.node 158139 2 .leaf .leaf) (.node 158145 1 .leaf .leaf))) (.node 158229 1 (.node 158223 1 (.node 158221 2 .leaf .leaf) (.node 158227 1 .leaf .leaf)) (.node 158305 1 (.node 158303 2 .leaf .leaf) (.node 158309 1 .leaf .leaf))))) (.node 158636 1 (.node 158549 2 (.node 158467 2 (.node 158391 1 (.node 158387 1 (.node 158385 2 .leaf .leaf) .leaf) (.node 158393 1 .leaf .leaf)) (.node 158473 1 (.node 158469 1 .leaf .leaf) (.node 158475 1 .leaf .leaf))) (.node 158630 2 (.node 158555 1 (.node 158551 1 .leaf .leaf) (.node 158557 1 .leaf .leaf)) (.node 158633 1 (.node 158631 2 .leaf .leaf) (.node 158634 1 .leaf .leaf)))) (.node 158730 4 (.node 158718 14 (.node 158712 20 (.node 158639 1 (.node 158637 1 .leaf .leaf) .leaf) (.node 158716 20 .leaf .leaf)) (.node 158724 3 (.node 158722 4 .leaf .leaf) (.node 158728 15 .leaf .leaf))) (.node 158742 3 (.node 158736 3 (.node 158734 6 .leaf .leaf) (.node 158740 3 .leaf .leaf)) (.node 158748 3 (.node 158746 2 .leaf .leaf) (.node 158794 11 .leaf .leaf))))))) (.node 159614 3 (.node 159208 2 (.node 158974 1 (.node 158886 1 (.node 158812 3 (.node 158806 2 (.node 158804 3 (.node 158800 4 .leaf .leaf) .leaf) (.node 158810 4 .leaf .leaf)) (.node 158880 2 (.node 158876 7 .leaf .leaf) (.node 158882 1 .leaf .leaf))) (.node 158962 2 (.node 158894 1 (.node 158892 1 (.node 158888 1 .leaf .leaf) .leaf) (.node 158958 4 .leaf .leaf)) (.node 158968 1 (.node 158964 1 .leaf .leaf) (.node 158970 1 .leaf .leaf)))) (.node 159122 3 (.node 159050 1 (.node 159044 2 (.node 159040 3 (.node 158976 1 .leaf .leaf) .leaf) (.node 159046 1 .leaf .leaf)) (.node 159056 1 (.node 159052 1 .leaf .leaf) (.node 159058 1 .leaf .leaf))) (.node 159134 1 (.node 159128 1 (.node 159126 2 .leaf .leaf) (.node 159132 1 .leaf .leaf)) (.node 159140 1 (.node 159138 1 .leaf .leaf) (.node 159204 3 .leaf .leaf))))) (.node 159380 1 (.node 159296 1 (.node 159222 1 (.node 159216 1 (.node 159214 1 (.node 159210 1 .leaf .leaf) .leaf) (.node 159220 1 .leaf .leaf)) (.node 159290 2 (.node 159286 3 .leaf .leaf) (.node 159292 1 .leaf .leaf))) (.node 159368 3 (.node 159302 1 (.node 159298 1 .leaf .leaf) (.node 159304 1 .leaf .leaf)) (.node 159374 1 (.node 159372 2 .leaf .leaf) (.node 159378 1 .leaf .leaf)))) (.node 159468 1 (.node 159456 1 (.node 159450 3 (.node 159386 1 (.node 159384 1 .leaf .leaf) .leaf) (.node 159454 2 .leaf .leaf)) (.node 159462 1 (.node 159460 1 .leaf .leaf) (.node 159466 1 .leaf .leaf))) (.node 159542 1 (.node 159536 2 (.node 159532 3 .leaf .leaf) (.node 159538 1 .leaf .leaf)) (.node 159548 1 (.node 159544 1 .leaf .leaf) (.node 159550 1 .leaf .leaf)))))) (.node 160024 3 (.node 159790 1 (.node 159702 1 (.node 159630 1 (.node 159624 1 (.node 159620 1 (.node 159618 2 .leaf .leaf) .leaf) (.node 159626 1 .leaf .leaf)) (.node 159696 3 (.node 159632 1 .leaf .leaf) (.node 159700 2 .leaf .leaf))) (.node 159778 3 (.node 159712 1 (.node 159708 1 (.node 159706 1 .leaf .leaf) .leaf) (.node 159714 1 .leaf .leaf)) (.node 159784 1 (.node 159782 2 .leaf .leaf) (.node 159788 1 .leaf .leaf)))) (.node 159878 1 (.node 159866 1 (.node 159860 3 (.node 159796 1 (.node 159794 1 .leaf .leaf) .leaf) (.node 159864 2 .leaf .leaf)) (.node 159872 1 (.node 159870 1 .leaf .leaf) (.node 159876 1 .leaf .leaf))) (.node 159952 1 (.node 159946 2 (.node 159942 3 .leaf .leaf) (.node 159948 1 .leaf .leaf)) (.node 159958 1 (.node 159954 1 .leaf .leaf) (.node 159960 1 .leaf .leaf))))) (.node 160198 1 (.node 160112 1 (.node 160040 1 (.node 160034 1 (.node 160030 1 (.node 160028 2 .leaf .leaf) .leaf) (.node 160036 1 .leaf .leaf)) (.node 160106 3 (.node 160042 1 .leaf .leaf) (.node 160110 2 .leaf .leaf))) (.node 160124 1 (.node 160118 1 (.node 160116 1 .leaf .leaf) (.node 160122 1 .leaf .leaf)) (.node 160192 2 (.node 160188 3 .leaf .leaf) (.node 160194 1 .leaf .leaf)))) (.node 160286 1 (.node 160274 2 (.node 160206 1 (.node 160204 1 (.node 160200 1 .leaf .leaf) .leaf) (.node 160270 3 .leaf .leaf)) (.node 160280 1 (.node 160276 1 .leaf .leaf) (.node 160282 1 .leaf .leaf))) (.node 160358 1 (.node 160352 3 (.node 160288 1 .leaf .leaf) (.node 160356 2 .leaf .leaf)) (.node 160364 1 (.node 160362 1 .leaf .leaf) (.node 160368 1 .leaf .leaf)))))))) (.node 162008 1 (.node 161190 1 (.node 160780 1 (.node 160608 1 (.node 160520 2 (.node 160446 1 (.node 160440 1 (.node 160438 2 (.node 160434 3 .leaf .leaf) .leaf) (.node 160444 1 .leaf .leaf)) (.node 160452 1 (.node 160450 1 .leaf .leaf) (.node 160516 3 .leaf .leaf))) (.node 160534 1 (.node 160528 1 (.node 160526 1 (.node 160522 1 .leaf .leaf) .leaf) (.node 160532 1 .leaf .leaf)) (.node 160602 2 (.node 160598 3 .leaf .leaf) (.node 160604 1 .leaf .leaf)))) (.node 160696 1 (.node 160684 2 (.node 160616 1 (.node 160614 1 (.node 160610 1 .leaf .leaf) .leaf) (.node 160680 3 .leaf .leaf)) (.node 160690 1 (.node 160686 1 .leaf .leaf) (.node 160692 1 .leaf .leaf))) (.node 160768 1 (.node 160762 3 (.node 160698 1 .leaf .leaf) (.node 160766 2 .leaf .leaf)) (.node 160774 1 (.node 160772 1 .leaf .leaf) (.node 160778 1 .leaf .leaf))))) (.node 161018 1 (.node 160930 2 (.node 160856 1 (.node 160850 1 (.node 160848 2 (.node 160844 3 .leaf .leaf) .leaf) (.node 160854 1 .leaf .leaf)) (.node 160862 1 (.node 160860 1 .leaf .leaf) (.node 160926 3 .leaf .leaf))) (.node 160944 1 (.node 160938 1 (.node 160936 1 (.node 160932 1 .leaf .leaf) .leaf) (.node 160942 1 .leaf .leaf)) (.node 161012 2 (.node 161008 3 .leaf .leaf) (.node 161014 1 .leaf .leaf)))) (.node 161106 1 (.node 161094 2 (.node 161026 1 (.node 161024 1 (.node 161020 1 .leaf .leaf) .leaf) (.node 161090 3 .leaf .leaf)) (.node 161100 1 (.node 161096 1 .leaf .leaf) (.node 161102 1 .leaf .leaf))) (.node 161178 1 (.node 161172 3 (.node 161108 1 .leaf .leaf) (.node 161176 2 .leaf .leaf)) (.node 161184 1 (.node 161182 1 .leaf .leaf) (.node 161188 1 .leaf .leaf)))))) (.node 161600 1 (.node 161428 1 (.node 161340 2 (.node 161266 1 (.node 161260 1 (.node 161258 2 (.node 161254 3 .leaf .leaf) .leaf) (.node 161264 1 .leaf .leaf)) (.node 161272 1 (.node 161270 1 .leaf .leaf) (.node 161336 3 .leaf .leaf))) (.node 161354 1 (.node 161348 1 (.node 161346 1 (.node 161342 1 .leaf .leaf) .leaf) (.node 161352 1 .leaf .leaf)) (.node 161422 2 (.node 161418 3 .leaf .leaf) (.node 161424 1 .leaf .leaf)))) (.node 161516 1 (.node 161504 2 (.node 161436 1 (.node 161434 1 (.node 161430 1 .leaf .leaf) .leaf) (.node 161500 3 .leaf .leaf)) (.node 161510 1 (.node 161506 1 .leaf .leaf) (.node 161512 1 .leaf .leaf))) (.node 161588 1 (.node 161582 3 (.node 161518 1 .leaf .leaf) (.node 161586 2 .leaf .leaf)) (.node 161594 1 (.node 161592 1 .leaf .leaf) (.node 161598 1 .leaf .leaf))))) (.node 161834 1 (.node 161750 2 (.node 161676 1 (.node 161670 1 (.node 161668 2 (.node 161664 3 .leaf .leaf) .leaf) (.node 161674 1 .leaf .leaf)) (.node 161682 1 (.node 161680 1 .leaf .leaf) (.node 161746 3 .leaf .leaf))) (.node 161762 1 (.node 161756 1 (.node 161752 1 .leaf .leaf) (.node 161758 1 .leaf .leaf)) (.node 161828 3 (.node 161764 1 .leaf .leaf) (.node 161832 2 .leaf .leaf)))) (.node 161922 1 (.node 161910 3 (.node 161844 1 (.node 161840 1 (.node 161838 1 .leaf .leaf) .leaf) (.node 161846 1 .leaf .leaf)) (.node 161916 1 (.node 161914 2 .leaf .leaf) (.node 161920 1 .leaf .leaf))) (.node 161996 2 (.node 161928 1 (.node 161926 1 .leaf .leaf) (.node 161992 3 .leaf .leaf)) (.node 162002 1 (.node 161998 1 .leaf .leaf) (.node 162004 1 .leaf .leaf))))))) (.node 166752 1 (.node 162338 1 (.node 162244 1 (.node 162156 3 (.node 162084 1 (.node 162078 2 (.node 162074 3 (.node 162010 1 .leaf .leaf) .leaf) (.node 162080 1 .leaf .leaf)) (.node 162090 1 (.node 162086 1 .leaf .leaf) (.node 162092 1 .leaf .leaf))) (.node 162172 1 (.node 162166 1 (.node 162162 1 (.node 162160 2 .leaf .leaf) .leaf) (.node 162168 1 .leaf .leaf)) (.node 162238 3 (.node 162174 1 .leaf .leaf) (.node 162242 2 .leaf .leaf)))) (.node 162326 1 (.node 162320 3 (.node 162254 1 (.node 162250 1 (.node 162248 1 .leaf .leaf) .leaf) (.node 162256 1 .leaf .leaf)) (.node 162323 2 (.node 162321 2 .leaf .leaf) (.node 162324 2 .leaf .leaf))) (.node 162332 1 (.node 162329 1 (.node 162327 1 .leaf .leaf) (.node 162330 1 .leaf .leaf)) (.node 162335 1 (.node 162333 1 .leaf .leaf) (.node 162336 1 .leaf .leaf))))) (.node 166262 1 (.node 166114 1 (.node 166102 2 (.node 166096 12 (.node 166092 10 (.node 162339 1 .leaf .leaf) .leaf) (.node 166098 3 .leaf .leaf)) (.node 166108 1 (.node 166104 1 .leaf .leaf) (.node 166110 1 .leaf .leaf))) (.node 166178 1 (.node 166120 1 (.node 166116 1 .leaf .leaf) (.node 166174 5 .leaf .leaf)) (.node 166256 2 (.node 166180 2 .leaf .leaf) (.node 166260 1 .leaf .leaf)))) (.node 166508 1 (.node 166424 1 (.node 166344 1 (.node 166342 1 (.node 166338 2 .leaf .leaf) .leaf) (.node 166420 2 .leaf .leaf)) (.node 166502 2 (.node 166426 1 .leaf .leaf) (.node 166506 1 .leaf .leaf))) (.node 166666 2 (.node 166588 1 (.node 166584 2 .leaf .leaf) (.node 166590 1 .leaf .leaf)) (.node 166672 1 (.node 166670 1 .leaf .leaf) (.node 166748 2 .leaf .leaf)))))) (.node 167732 2 (.node 167244 1 (.node 166998 1 (.node 166912 2 (.node 166834 1 (.node 166830 2 (.node 166754 1 .leaf .leaf) .leaf) (.node 166836 1 .leaf .leaf)) (.node 166918 1 (.node 166916 1 .leaf .leaf) (.node 166994 2 .leaf .leaf))) (.node 167158 2 (.node 167080 1 (.node 167076 2 (.node 167000 1 .leaf .leaf) .leaf) (.node 167082 1 .leaf .leaf)) (.node 167164 1 (.node 167162 1 .leaf .leaf) (.node 167240 2 .leaf .leaf)))) (.node 167490 1 (.node 167404 2 (.node 167326 1 (.node 167322 2 (.node 167246 1 .leaf .leaf) .leaf) (.node 167328 1 .leaf .leaf)) (.node 167410 1 (.node 167408 1 .leaf .leaf) (.node 167486 2 .leaf .leaf))) (.node 167574 1 (.node 167568 2 (.node 167492 1 .leaf .leaf) (.node 167572 1 .leaf .leaf)) (.node 167654 1 (.node 167650 2 .leaf .leaf) (.node 167656 1 .leaf .leaf))))) (.node 168148 1 (.node 167978 2 (.node 167820 1 (.node 167814 2 (.node 167738 1 (.node 167736 1 .leaf .leaf) .leaf) (.node 167818 1 .leaf .leaf)) (.node 167900 1 (.node 167896 2 .leaf .leaf) (.node 167902 1 .leaf .leaf))) (.node 168064 1 (.node 167984 1 (.node 167982 1 .leaf .leaf) (.node 168060 2 .leaf .leaf)) (.node 168142 2 (.node 168066 1 .leaf .leaf) (.node 168146 1 .leaf .leaf)))) (.node 168394 1 (.node 168310 1 (.node 168230 1 (.node 168228 1 (.node 168224 2 .leaf .leaf) .leaf) (.node 168306 2 .leaf .leaf)) (.node 168388 2 (.node 168312 1 .leaf .leaf) (.node 168392 1 .leaf .leaf))) (.node 168552 2 (.node 168474 1 (.node 168470 2 .leaf .leaf) (.node 168476 1 .leaf .leaf)) (.node 168558 1 (.node 168556 1 .leaf .leaf) (.node 168634 2 .leaf .leaf)))))))))
private def tnaf4QuintTree_R_L_L_R : RankBst := (.node 181688 1 (.node 173309 1 (.node 170441 1 (.node 169618 2 (.node 169130 1 (.node 168884 1 (.node 168798 2 (.node 168720 1 (.node 168716 2 (.node 168640 1 .leaf .leaf) .leaf) (.node 168722 1 .leaf .leaf)) (.node 168804 1 (.node 168802 1 .leaf .leaf) (.node 168880 2 .leaf .leaf))) (.node 169044 2 (.node 168966 1 (.node 168962 2 (.node 168886 1 .leaf .leaf) .leaf) (.node 168968 1 .leaf .leaf)) (.node 169050 1 (.node 169048 1 .leaf .leaf) (.node 169126 2 .leaf .leaf)))) (.node 169376 1 (.node 169290 2 (.node 169212 1 (.node 169208 2 (.node 169132 1 .leaf .leaf) .leaf) (.node 169214 1 .leaf .leaf)) (.node 169296 1 (.node 169294 1 .leaf .leaf) (.node 169372 2 .leaf .leaf))) (.node 169460 1 (.node 169454 2 (.node 169378 1 .leaf .leaf) (.node 169458 1 .leaf .leaf)) (.node 169540 1 (.node 169536 2 .leaf .leaf) (.node 169542 1 .leaf .leaf))))) (.node 169813 1 (.node 169709 1 (.node 169703 1 (.node 169700 2 (.node 169624 1 (.node 169622 1 .leaf .leaf) .leaf) (.node 169701 1 .leaf .leaf)) (.node 169706 1 (.node 169704 1 .leaf .leaf) (.node 169707 1 .leaf .leaf))) (.node 169795 1 (.node 169789 10 (.node 169785 4 (.node 169783 37 .leaf .leaf) .leaf) (.node 169791 3 .leaf .leaf)) (.node 169807 2 (.node 169797 2 .leaf .leaf) (.node 169809 1 .leaf .leaf)))) (.node 170113 1 (.node 169949 1 (.node 169879 3 (.node 169867 1 (.node 169865 9 .leaf .leaf) .leaf) (.node 169947 1 .leaf .leaf)) (.node 170031 1 (.node 170029 1 .leaf .leaf) (.node 170111 1 .leaf .leaf))) (.node 170277 1 (.node 170195 1 (.node 170193 1 .leaf .leaf) (.node 170275 1 .leaf .leaf)) (.node 170359 1 (.node 170357 1 .leaf .leaf) (.node 170439 1 .leaf .leaf)))))) (.node 171915 1 (.node 171179 1 (.node 170849 1 (.node 170685 1 (.node 170603 1 (.node 170523 1 (.node 170521 1 .leaf .leaf) .leaf) (.node 170605 1 .leaf .leaf)) (.node 170767 1 (.node 170687 1 .leaf .leaf) (.node 170769 1 .leaf .leaf))) (.node 171015 1 (.node 170933 1 (.node 170931 1 (.node 170851 1 .leaf .leaf) .leaf) (.node 171013 1 .leaf .leaf)) (.node 171097 1 (.node 171095 1 .leaf .leaf) (.node 171177 1 .leaf .leaf)))) (.node 171587 1 (.node 171423 1 (.node 171341 1 (.node 171261 1 (.node 171259 1 .leaf .leaf) .leaf) (.node 171343 1 .leaf .leaf)) (.node 171505 1 (.node 171425 1 .leaf .leaf) (.node 171507 1 .leaf .leaf))) (.node 171751 1 (.node 171669 1 (.node 171589 1 .leaf .leaf) (.node 171671 1 .leaf .leaf)) (.node 171833 1 (.node 171753 1 .leaf .leaf) (.node 171835 1 .leaf .leaf))))) (.node 172573 1 (.node 172245 1 (.node 172081 1 (.node 171999 1 (.node 171997 1 (.node 171917 1 .leaf .leaf) .leaf) (.node 172079 1 .leaf .leaf)) (.node 172163 1 (.node 172161 1 .leaf .leaf) (.node 172243 1 .leaf .leaf))) (.node 172409 1 (.node 172327 1 (.node 172325 1 .leaf .leaf) (.node 172407 1 .leaf .leaf)) (.node 172491 1 (.node 172489 1 .leaf .leaf) (.node 172571 1 .leaf .leaf)))) (.node 172981 1 (.node 172817 1 (.node 172735 1 (.node 172655 1 (.node 172653 1 .leaf .leaf) .leaf) (.node 172737 1 .leaf .leaf)) (.node 172899 1 (.node 172819 1 .leaf .leaf) (.node 172901 1 .leaf .leaf))) (.node 173145 1 (.node 173063 1 (.node 172983 1 .leaf .leaf) (.node 173065 1 .leaf .leaf)) (.node 173227 1 (.node 173147 1 .leaf .leaf) (.node 173229 1 .leaf .leaf))))))) (.node 180888 2 (.node 179131 1 (.node 177737 1 (.node 177175 1 (.node 173394 1 (.node 173391 1 (.node 173390 2 (.node 173311 1 .leaf .leaf) .leaf) (.node 173393 1 .leaf .leaf)) (.node 177165 3 (.node 177163 6 .leaf .leaf) (.node 177171 3 .leaf .leaf))) (.node 177409 1 (.node 177259 1 (.node 177245 1 (.node 177193 1 .leaf .leaf) .leaf) (.node 177327 1 .leaf .leaf)) (.node 177573 1 (.node 177491 1 .leaf .leaf) (.node 177655 1 .leaf .leaf)))) (.node 178475 1 (.node 178147 1 (.node 177983 1 (.node 177901 1 (.node 177819 1 .leaf .leaf) .leaf) (.node 178065 1 .leaf .leaf)) (.node 178311 1 (.node 178229 1 .leaf .leaf) (.node 178393 1 .leaf .leaf))) (.node 178803 1 (.node 178639 1 (.node 178557 1 .leaf .leaf) (.node 178721 1 .leaf .leaf)) (.node 178967 1 (.node 178885 1 .leaf .leaf) (.node 179049 1 .leaf .leaf))))) (.node 180525 1 (.node 179869 1 (.node 179541 1 (.node 179377 1 (.node 179295 1 (.node 179213 1 .leaf .leaf) .leaf) (.node 179459 1 .leaf .leaf)) (.node 179705 1 (.node 179623 1 .leaf .leaf) (.node 179787 1 .leaf .leaf))) (.node 180197 1 (.node 180033 1 (.node 179951 1 .leaf .leaf) (.node 180115 1 .leaf .leaf)) (.node 180361 1 (.node 180279 1 .leaf .leaf) (.node 180443 1 .leaf .leaf)))) (.node 180864 6 (.node 180852 17 (.node 180770 1 (.node 180689 1 (.node 180607 1 .leaf .leaf) .leaf) (.node 180771 1 .leaf .leaf)) (.node 180858 5 (.node 180856 4 .leaf .leaf) (.node 180862 3 .leaf .leaf))) (.node 180876 2 (.node 180870 7 (.node 180868 4 .leaf .leaf) (.node 180874 1 .leaf .leaf)) (.node 180882 1 (.node 180880 2 .leaf .leaf) (.node 180886 1 .leaf .leaf)))))) (.node 181280 1 (.node 181108 1 (.node 181020 1 (.node 180946 3 (.node 180940 2 (.node 180938 4 (.node 180934 38 .leaf .leaf) .leaf) (.node 180944 1 .leaf .leaf)) (.node 180952 1 (.node 180950 1 .leaf .leaf) (.node 181016 10 .leaf .leaf))) (.node 181034 1 (.node 181028 1 (.node 181026 1 (.node 181022 1 .leaf .leaf) .leaf) (.node 181032 1 .leaf .leaf)) (.node 181102 1 (.node 181098 2 .leaf .leaf) (.node 181104 1 .leaf .leaf)))) (.node 181196 1 (.node 181184 1 (.node 181116 1 (.node 181114 1 (.node 181110 1 .leaf .leaf) .leaf) (.node 181180 2 .leaf .leaf)) (.node 181190 1 (.node 181186 1 .leaf .leaf) (.node 181192 1 .leaf .leaf))) (.node 181268 1 (.node 181262 2 (.node 181198 1 .leaf .leaf) (.node 181266 1 .leaf .leaf)) (.node 181274 1 (.node 181272 1 .leaf .leaf) (.node 181278 1 .leaf .leaf))))) (.node 181514 1 (.node 181430 1 (.node 181356 1 (.node 181350 1 (.node 181348 1 (.node 181344 2 .leaf .leaf) .leaf) (.node 181354 1 .leaf .leaf)) (.node 181362 1 (.node 181360 1 .leaf .leaf) (.node 181426 2 .leaf .leaf))) (.node 181442 1 (.node 181436 1 (.node 181432 1 .leaf .leaf) (.node 181438 1 .leaf .leaf)) (.node 181508 2 (.node 181444 1 .leaf .leaf) (.node 181512 1 .leaf .leaf)))) (.node 181602 1 (.node 181590 2 (.node 181524 1 (.node 181520 1 (.node 181518 1 .leaf .leaf) .leaf) (.node 181526 1 .leaf .leaf)) (.node 181596 1 (.node 181594 1 .leaf .leaf) (.node 181600 1 .leaf .leaf))) (.node 181676 1 (.node 181608 1 (.node 181606 1 .leaf .leaf) (.node 181672 2 .leaf .leaf)) (.node 181682 1 (.node 181678 1 .leaf .leaf) (.node 181684 1 .leaf .leaf)))))))) (.node 183322 1 (.node 182504 1 (.node 182098 1 (.node 181924 1 (.node 181836 2 (.node 181764 1 (.node 181758 1 (.node 181754 2 (.node 181690 1 .leaf .leaf) .leaf) (.node 181760 1 .leaf .leaf)) (.node 181770 1 (.node 181766 1 .leaf .leaf) (.node 181772 1 .leaf .leaf))) (.node 181852 1 (.node 181846 1 (.node 181842 1 (.node 181840 1 .leaf .leaf) .leaf) (.node 181848 1 .leaf .leaf)) (.node 181918 2 (.node 181854 1 .leaf .leaf) (.node 181922 1 .leaf .leaf)))) (.node 182012 1 (.node 182000 2 (.node 181934 1 (.node 181930 1 (.node 181928 1 .leaf .leaf) .leaf) (.node 181936 1 .leaf .leaf)) (.node 182006 1 (.node 182004 1 .leaf .leaf) (.node 182010 1 .leaf .leaf))) (.node 182086 1 (.node 182018 1 (.node 182016 1 .leaf .leaf) (.node 182082 2 .leaf .leaf)) (.node 182092 1 (.node 182088 1 .leaf .leaf) (.node 182094 1 .leaf .leaf))))) (.node 182332 1 (.node 182246 2 (.node 182174 1 (.node 182168 1 (.node 182164 2 (.node 182100 1 .leaf .leaf) .leaf) (.node 182170 1 .leaf .leaf)) (.node 182180 1 (.node 182176 1 .leaf .leaf) (.node 182182 1 .leaf .leaf))) (.node 182258 1 (.node 182252 1 (.node 182250 1 .leaf .leaf) (.node 182256 1 .leaf .leaf)) (.node 182264 1 (.node 182262 1 .leaf .leaf) (.node 182328 2 .leaf .leaf)))) (.node 182420 1 (.node 182346 1 (.node 182340 1 (.node 182338 1 (.node 182334 1 .leaf .leaf) .leaf) (.node 182344 1 .leaf .leaf)) (.node 182414 1 (.node 182410 2 .leaf .leaf) (.node 182416 1 .leaf .leaf))) (.node 182492 2 (.node 182426 1 (.node 182422 1 .leaf .leaf) (.node 182428 1 .leaf .leaf)) (.node 182498 1 (.node 182496 1 .leaf .leaf) (.node 182502 1 .leaf .leaf)))))) (.node 182914 1 (.node 182742 1 (.node 182592 1 (.node 182580 1 (.node 182574 2 (.node 182510 1 (.node 182508 1 .leaf .leaf) .leaf) (.node 182578 1 .leaf .leaf)) (.node 182586 1 (.node 182584 1 .leaf .leaf) (.node 182590 1 .leaf .leaf))) (.node 182668 1 (.node 182662 1 (.node 182660 1 (.node 182656 2 .leaf .leaf) .leaf) (.node 182666 1 .leaf .leaf)) (.node 182674 1 (.node 182672 1 .leaf .leaf) (.node 182738 2 .leaf .leaf)))) (.node 182830 1 (.node 182756 1 (.node 182750 1 (.node 182748 1 (.node 182744 1 .leaf .leaf) .leaf) (.node 182754 1 .leaf .leaf)) (.node 182824 1 (.node 182820 2 .leaf .leaf) (.node 182826 1 .leaf .leaf))) (.node 182902 2 (.node 182836 1 (.node 182832 1 .leaf .leaf) (.node 182838 1 .leaf .leaf)) (.node 182908 1 (.node 182906 1 .leaf .leaf) (.node 182912 1 .leaf .leaf))))) (.node 183148 2 (.node 183002 1 (.node 182990 1 (.node 182984 2 (.node 182920 1 (.node 182918 1 .leaf .leaf) .leaf) (.node 182988 1 .leaf .leaf)) (.node 182996 1 (.node 182994 1 .leaf .leaf) (.node 183000 1 .leaf .leaf))) (.node 183076 1 (.node 183070 1 (.node 183066 2 .leaf .leaf) (.node 183072 1 .leaf .leaf)) (.node 183082 1 (.node 183078 1 .leaf .leaf) (.node 183084 1 .leaf .leaf)))) (.node 183236 1 (.node 183164 1 (.node 183158 1 (.node 183154 1 (.node 183152 1 .leaf .leaf) .leaf) (.node 183160 1 .leaf .leaf)) (.node 183230 2 (.node 183166 1 .leaf .leaf) (.node 183234 1 .leaf .leaf))) (.node 183248 1 (.node 183242 1 (.node 183240 1 .leaf .leaf) (.node 183246 1 .leaf .leaf)) (.node 183316 1 (.node 183312 2 .leaf .leaf) (.node 183318 1 .leaf .leaf))))))) (.node 184138 1 (.node 183732 1 (.node 183558 2 (.node 183410 1 (.node 183398 1 (.node 183330 1 (.node 183328 1 (.node 183324 1 .leaf .leaf) .leaf) (.node 183394 2 .leaf .leaf)) (.node 183404 1 (.node 183400 1 .leaf .leaf) (.node 183406 1 .leaf .leaf))) (.node 183486 1 (.node 183480 1 (.node 183476 2 (.node 183412 1 .leaf .leaf) .leaf) (.node 183482 1 .leaf .leaf)) (.node 183492 1 (.node 183488 1 .leaf .leaf) (.node 183494 1 .leaf .leaf)))) (.node 183646 1 (.node 183574 1 (.node 183568 1 (.node 183564 1 (.node 183562 1 .leaf .leaf) .leaf) (.node 183570 1 .leaf .leaf)) (.node 183640 2 (.node 183576 1 .leaf .leaf) (.node 183644 1 .leaf .leaf))) (.node 183658 1 (.node 183652 1 (.node 183650 1 .leaf .leaf) (.node 183656 1 .leaf .leaf)) (.node 183726 1 (.node 183722 2 .leaf .leaf) (.node 183728 1 .leaf .leaf))))) (.node 183904 1 (.node 183820 1 (.node 183808 1 (.node 183740 1 (.node 183738 1 (.node 183734 1 .leaf .leaf) .leaf) (.node 183804 2 .leaf .leaf)) (.node 183814 1 (.node 183810 1 .leaf .leaf) (.node 183816 1 .leaf .leaf))) (.node 183892 1 (.node 183886 2 (.node 183822 1 .leaf .leaf) (.node 183890 1 .leaf .leaf)) (.node 183898 1 (.node 183896 1 .leaf .leaf) (.node 183902 1 .leaf .leaf)))) (.node 184054 1 (.node 183980 1 (.node 183974 1 (.node 183972 1 (.node 183968 2 .leaf .leaf) .leaf) (.node 183978 1 .leaf .leaf)) (.node 183986 1 (.node 183984 1 .leaf .leaf) (.node 184050 2 .leaf .leaf))) (.node 184066 1 (.node 184060 1 (.node 184056 1 .leaf .leaf) (.node 184062 1 .leaf .leaf)) (.node 184132 2 (.node 184068 1 .leaf .leaf) (.node 184136 1 .leaf .leaf)))))) (.node 184473 1 (.node 184314 1 (.node 184226 1 (.node 184214 2 (.node 184148 1 (.node 184144 1 (.node 184142 1 .leaf .leaf) .leaf) (.node 184150 1 .leaf .leaf)) (.node 184220 1 (.node 184218 1 .leaf .leaf) (.node 184224 1 .leaf .leaf))) (.node 184302 1 (.node 184296 2 (.node 184232 1 (.node 184230 1 .leaf .leaf) .leaf) (.node 184300 1 .leaf .leaf)) (.node 184308 1 (.node 184306 1 .leaf .leaf) (.node 184312 1 .leaf .leaf)))) (.node 184461 2 (.node 184390 1 (.node 184384 1 (.node 184382 1 (.node 184378 2 .leaf .leaf) .leaf) (.node 184388 1 .leaf .leaf)) (.node 184396 1 (.node 184394 1 .leaf .leaf) (.node 184460 2 .leaf .leaf))) (.node 184467 1 (.node 184464 1 (.node 184463 1 .leaf .leaf) (.node 184466 1 .leaf .leaf)) (.node 184470 1 (.node 184469 1 .leaf .leaf) (.node 184472 1 .leaf .leaf))))) (.node 188314 11 (.node 188244 7 (.node 188232 27 (.node 184478 1 (.node 184476 1 (.node 184475 1 .leaf .leaf) .leaf) (.node 184479 1 .leaf .leaf)) (.node 188238 52 (.node 188236 12 .leaf .leaf) (.node 188242 5 .leaf .leaf))) (.node 188256 4 (.node 188250 8 (.node 188248 5 .leaf .leaf) (.node 188254 1 .leaf .leaf)) (.node 188266 1 (.node 188260 1 .leaf .leaf) (.node 188268 1 .leaf .leaf)))) (.node 188560 3 (.node 188402 1 (.node 188396 6 (.node 188320 6 (.node 188318 13 .leaf .leaf) .leaf) (.node 188400 1 .leaf .leaf)) (.node 188482 1 (.node 188478 5 .leaf .leaf) (.node 188484 1 .leaf .leaf))) (.node 188646 1 (.node 188566 1 (.node 188564 1 .leaf .leaf) (.node 188642 3 .leaf .leaf)) (.node 188724 3 (.node 188648 1 .leaf .leaf) (.node 188728 1 .leaf .leaf)))))))))
private def tnaf4QuintTree_R_L_L : RankBst := (.node 168638 1 tnaf4QuintTree_R_L_L_L tnaf4QuintTree_R_L_L_R)
private def tnaf4QuintTree_R_L_R_L : RankBst := (.node 193657 1 (.node 192023 1 (.node 190692 3 (.node 189712 1 (.node 189222 1 (.node 188976 1 (.node 188892 1 (.node 188812 1 (.node 188810 1 (.node 188806 3 .leaf .leaf) .leaf) (.node 188888 3 .leaf .leaf)) (.node 188970 3 (.node 188894 1 .leaf .leaf) (.node 188974 1 .leaf .leaf))) (.node 189138 1 (.node 189058 1 (.node 189056 1 (.node 189052 3 .leaf .leaf) .leaf) (.node 189134 3 .leaf .leaf)) (.node 189216 3 (.node 189140 1 .leaf .leaf) (.node 189220 1 .leaf .leaf)))) (.node 189468 1 (.node 189384 1 (.node 189304 1 (.node 189302 1 (.node 189298 3 .leaf .leaf) .leaf) (.node 189380 3 .leaf .leaf)) (.node 189462 3 (.node 189386 1 .leaf .leaf) (.node 189466 1 .leaf .leaf))) (.node 189626 3 (.node 189548 1 (.node 189544 3 .leaf .leaf) (.node 189550 1 .leaf .leaf)) (.node 189632 1 (.node 189630 1 .leaf .leaf) (.node 189708 3 .leaf .leaf))))) (.node 190204 1 (.node 189958 1 (.node 189872 3 (.node 189794 1 (.node 189790 3 (.node 189714 1 .leaf .leaf) .leaf) (.node 189796 1 .leaf .leaf)) (.node 189878 1 (.node 189876 1 .leaf .leaf) (.node 189954 3 .leaf .leaf))) (.node 190118 3 (.node 190040 1 (.node 190036 3 (.node 189960 1 .leaf .leaf) .leaf) (.node 190042 1 .leaf .leaf)) (.node 190124 1 (.node 190122 1 .leaf .leaf) (.node 190200 3 .leaf .leaf)))) (.node 190450 1 (.node 190364 3 (.node 190286 1 (.node 190282 3 (.node 190206 1 .leaf .leaf) .leaf) (.node 190288 1 .leaf .leaf)) (.node 190370 1 (.node 190368 1 .leaf .leaf) (.node 190446 3 .leaf .leaf))) (.node 190534 1 (.node 190528 3 (.node 190452 1 .leaf .leaf) (.node 190532 1 .leaf .leaf)) (.node 190614 1 (.node 190610 3 .leaf .leaf) (.node 190616 1 .leaf .leaf)))))) (.node 191600 1 (.node 191184 3 (.node 190938 3 (.node 190780 1 (.node 190774 3 (.node 190698 1 (.node 190696 1 .leaf .leaf) .leaf) (.node 190778 1 .leaf .leaf)) (.node 190860 1 (.node 190856 3 .leaf .leaf) (.node 190862 1 .leaf .leaf))) (.node 191026 1 (.node 191020 3 (.node 190944 1 (.node 190942 1 .leaf .leaf) .leaf) (.node 191024 1 .leaf .leaf)) (.node 191106 1 (.node 191102 3 .leaf .leaf) (.node 191108 1 .leaf .leaf)))) (.node 191430 3 (.node 191272 1 (.node 191266 3 (.node 191190 1 (.node 191188 1 .leaf .leaf) .leaf) (.node 191270 1 .leaf .leaf)) (.node 191352 1 (.node 191348 3 .leaf .leaf) (.node 191354 1 .leaf .leaf))) (.node 191516 1 (.node 191436 1 (.node 191434 1 .leaf .leaf) (.node 191512 3 .leaf .leaf)) (.node 191594 3 (.node 191518 1 .leaf .leaf) (.node 191598 1 .leaf .leaf))))) (.node 191931 5 (.node 191843 1 (.node 191762 1 (.node 191682 1 (.node 191680 1 (.node 191676 3 .leaf .leaf) .leaf) (.node 191758 3 .leaf .leaf)) (.node 191840 3 (.node 191764 1 .leaf .leaf) (.node 191841 2 .leaf .leaf))) (.node 191849 1 (.node 191846 1 (.node 191844 1 .leaf .leaf) (.node 191847 1 .leaf .leaf)) (.node 191925 5 (.node 191923 15 .leaf .leaf) (.node 191929 10 .leaf .leaf)))) (.node 191959 1 (.node 191947 2 (.node 191941 3 (.node 191937 3 (.node 191935 6 .leaf .leaf) .leaf) (.node 191943 2 .leaf .leaf)) (.node 191953 2 (.node 191949 1 .leaf .leaf) (.node 191955 1 .leaf .leaf))) (.node 192011 1 (.node 192005 4 (.node 191961 1 .leaf .leaf) (.node 192007 4 .leaf .leaf)) (.node 192017 1 (.node 192013 1 .leaf .leaf) (.node 192019 2 .leaf .leaf))))))) (.node 192839 1 (.node 192433 1 (.node 192259 1 (.node 192171 1 (.node 192099 1 (.node 192093 2 (.node 192089 1 (.node 192087 2 .leaf .leaf) .leaf) (.node 192095 1 .leaf .leaf)) (.node 192105 1 (.node 192101 1 .leaf .leaf) (.node 192169 4 .leaf .leaf))) (.node 192187 1 (.node 192181 1 (.node 192177 1 (.node 192175 1 .leaf .leaf) .leaf) (.node 192183 1 .leaf .leaf)) (.node 192253 1 (.node 192251 2 .leaf .leaf) (.node 192257 1 .leaf .leaf)))) (.node 192347 1 (.node 192335 1 (.node 192269 1 (.node 192265 1 (.node 192263 1 .leaf .leaf) .leaf) (.node 192333 2 .leaf .leaf)) (.node 192341 1 (.node 192339 1 .leaf .leaf) (.node 192345 1 .leaf .leaf))) (.node 192421 1 (.node 192415 2 (.node 192351 1 .leaf .leaf) (.node 192417 1 .leaf .leaf)) (.node 192427 1 (.node 192423 1 .leaf .leaf) (.node 192429 1 .leaf .leaf))))) (.node 192667 1 (.node 192581 1 (.node 192509 1 (.node 192503 1 (.node 192499 1 (.node 192497 2 .leaf .leaf) .leaf) (.node 192505 1 .leaf .leaf)) (.node 192515 1 (.node 192511 1 .leaf .leaf) (.node 192579 2 .leaf .leaf))) (.node 192593 1 (.node 192587 1 (.node 192585 1 .leaf .leaf) (.node 192591 1 .leaf .leaf)) (.node 192661 2 (.node 192597 1 .leaf .leaf) (.node 192663 1 .leaf .leaf)))) (.node 192755 1 (.node 192743 2 (.node 192675 1 (.node 192673 1 (.node 192669 1 .leaf .leaf) .leaf) (.node 192679 1 .leaf .leaf)) (.node 192749 1 (.node 192745 1 .leaf .leaf) (.node 192751 1 .leaf .leaf))) (.node 192827 1 (.node 192761 1 (.node 192757 1 .leaf .leaf) (.node 192825 2 .leaf .leaf)) (.node 192833 1 (.node 192831 1 .leaf .leaf) (.node 192837 1 .leaf .leaf)))))) (.node 193249 1 (.node 193077 1 (.node 192989 2 (.node 192915 1 (.node 192909 1 (.node 192907 2 (.node 192843 1 .leaf .leaf) .leaf) (.node 192913 1 .leaf .leaf)) (.node 192921 1 (.node 192919 1 .leaf .leaf) (.node 192925 1 .leaf .leaf))) (.node 193003 1 (.node 192997 1 (.node 192995 1 (.node 192991 1 .leaf .leaf) .leaf) (.node 193001 1 .leaf .leaf)) (.node 193071 2 (.node 193007 1 .leaf .leaf) (.node 193073 1 .leaf .leaf)))) (.node 193165 1 (.node 193153 2 (.node 193085 1 (.node 193083 1 (.node 193079 1 .leaf .leaf) .leaf) (.node 193089 1 .leaf .leaf)) (.node 193159 1 (.node 193155 1 .leaf .leaf) (.node 193161 1 .leaf .leaf))) (.node 193237 1 (.node 193171 1 (.node 193167 1 .leaf .leaf) (.node 193235 2 .leaf .leaf)) (.node 193243 1 (.node 193241 1 .leaf .leaf) (.node 193247 1 .leaf .leaf))))) (.node 193483 1 (.node 193399 2 (.node 193325 1 (.node 193319 1 (.node 193317 2 (.node 193253 1 .leaf .leaf) .leaf) (.node 193323 1 .leaf .leaf)) (.node 193331 1 (.node 193329 1 .leaf .leaf) (.node 193335 1 .leaf .leaf))) (.node 193411 1 (.node 193405 1 (.node 193401 1 .leaf .leaf) (.node 193407 1 .leaf .leaf)) (.node 193417 1 (.node 193413 1 .leaf .leaf) (.node 193481 2 .leaf .leaf)))) (.node 193571 1 (.node 193499 1 (.node 193493 1 (.node 193489 1 (.node 193487 1 .leaf .leaf) .leaf) (.node 193495 1 .leaf .leaf)) (.node 193565 1 (.node 193563 2 .leaf .leaf) (.node 193569 1 .leaf .leaf))) (.node 193645 2 (.node 193577 1 (.node 193575 1 .leaf .leaf) (.node 193581 1 .leaf .leaf)) (.node 193651 1 (.node 193647 1 .leaf .leaf) (.node 193653 1 .leaf .leaf)))))))) (.node 195293 1 (.node 194477 1 (.node 194067 1 (.node 193893 1 (.node 193745 1 (.node 193733 1 (.node 193727 2 (.node 193663 1 (.node 193659 1 .leaf .leaf) .leaf) (.node 193729 1 .leaf .leaf)) (.node 193739 1 (.node 193735 1 .leaf .leaf) (.node 193741 1 .leaf .leaf))) (.node 193821 1 (.node 193815 1 (.node 193811 1 (.node 193809 2 .leaf .leaf) .leaf) (.node 193817 1 .leaf .leaf)) (.node 193827 1 (.node 193823 1 .leaf .leaf) (.node 193891 2 .leaf .leaf)))) (.node 193981 1 (.node 193909 1 (.node 193903 1 (.node 193899 1 (.node 193897 1 .leaf .leaf) .leaf) (.node 193905 1 .leaf .leaf)) (.node 193975 1 (.node 193973 2 .leaf .leaf) (.node 193979 1 .leaf .leaf))) (.node 194055 2 (.node 193987 1 (.node 193985 1 .leaf .leaf) (.node 193991 1 .leaf .leaf)) (.node 194061 1 (.node 194057 1 .leaf .leaf) (.node 194063 1 .leaf .leaf))))) (.node 194303 1 (.node 194155 1 (.node 194143 1 (.node 194137 2 (.node 194073 1 (.node 194069 1 .leaf .leaf) .leaf) (.node 194139 1 .leaf .leaf)) (.node 194149 1 (.node 194145 1 .leaf .leaf) (.node 194151 1 .leaf .leaf))) (.node 194231 1 (.node 194225 1 (.node 194221 1 (.node 194219 2 .leaf .leaf) .leaf) (.node 194227 1 .leaf .leaf)) (.node 194237 1 (.node 194233 1 .leaf .leaf) (.node 194301 2 .leaf .leaf)))) (.node 194391 1 (.node 194319 1 (.node 194313 1 (.node 194309 1 (.node 194307 1 .leaf .leaf) .leaf) (.node 194315 1 .leaf .leaf)) (.node 194385 1 (.node 194383 2 .leaf .leaf) (.node 194389 1 .leaf .leaf))) (.node 194465 2 (.node 194397 1 (.node 194395 1 .leaf .leaf) (.node 194401 1 .leaf .leaf)) (.node 194471 1 (.node 194467 1 .leaf .leaf) (.node 194473 1 .leaf .leaf)))))) (.node 194887 1 (.node 194713 1 (.node 194565 1 (.node 194553 1 (.node 194547 2 (.node 194483 1 (.node 194479 1 .leaf .leaf) .leaf) (.node 194549 1 .leaf .leaf)) (.node 194559 1 (.node 194555 1 .leaf .leaf) (.node 194561 1 .leaf .leaf))) (.node 194641 1 (.node 194635 1 (.node 194631 1 (.node 194629 2 .leaf .leaf) .leaf) (.node 194637 1 .leaf .leaf)) (.node 194647 1 (.node 194643 1 .leaf .leaf) (.node 194711 2 .leaf .leaf)))) (.node 194801 1 (.node 194729 1 (.node 194723 1 (.node 194719 1 (.node 194717 1 .leaf .leaf) .leaf) (.node 194725 1 .leaf .leaf)) (.node 194795 1 (.node 194793 2 .leaf .leaf) (.node 194799 1 .leaf .leaf))) (.node 194875 2 (.node 194807 1 (.node 194805 1 .leaf .leaf) (.node 194811 1 .leaf .leaf)) (.node 194881 1 (.node 194877 1 .leaf .leaf) (.node 194883 1 .leaf .leaf))))) (.node 195121 2 (.node 194975 1 (.node 194963 1 (.node 194957 2 (.node 194893 1 (.node 194889 1 .leaf .leaf) .leaf) (.node 194959 1 .leaf .leaf)) (.node 194969 1 (.node 194965 1 .leaf .leaf) (.node 194971 1 .leaf .leaf))) (.node 195047 1 (.node 195041 1 (.node 195039 2 .leaf .leaf) (.node 195045 1 .leaf .leaf)) (.node 195053 1 (.node 195051 1 .leaf .leaf) (.node 195057 1 .leaf .leaf)))) (.node 195209 1 (.node 195135 1 (.node 195129 1 (.node 195127 1 (.node 195123 1 .leaf .leaf) .leaf) (.node 195133 1 .leaf .leaf)) (.node 195203 2 (.node 195139 1 .leaf .leaf) (.node 195205 1 .leaf .leaf))) (.node 195221 1 (.node 195215 1 (.node 195211 1 .leaf .leaf) (.node 195217 1 .leaf .leaf)) (.node 195287 1 (.node 195285 2 .leaf .leaf) (.node 195291 1 .leaf .leaf))))))) (.node 199877 3 (.node 199311 9 (.node 195530 2 (.node 195381 1 (.node 195369 1 (.node 195303 1 (.node 195299 1 (.node 195297 1 .leaf .leaf) .leaf) (.node 195367 2 .leaf .leaf)) (.node 195375 1 (.node 195373 1 .leaf .leaf) (.node 195379 1 .leaf .leaf))) (.node 195457 1 (.node 195451 1 (.node 195449 2 (.node 195385 1 .leaf .leaf) .leaf) (.node 195455 1 .leaf .leaf)) (.node 195463 1 (.node 195461 1 .leaf .leaf) (.node 195467 1 .leaf .leaf)))) (.node 195543 1 (.node 195537 1 (.node 195534 1 (.node 195533 1 (.node 195531 2 .leaf .leaf) .leaf) (.node 195536 1 .leaf .leaf)) (.node 195540 1 (.node 195539 1 .leaf .leaf) (.node 195542 1 .leaf .leaf))) (.node 195549 1 (.node 195546 1 (.node 195545 1 .leaf .leaf) (.node 195548 1 .leaf .leaf)) (.node 199305 10 (.node 199303 32 .leaf .leaf) (.node 199309 17 .leaf .leaf))))) (.node 199475 1 (.node 199341 5 (.node 199327 8 (.node 199321 12 (.node 199317 8 (.node 199315 6 .leaf .leaf) .leaf) (.node 199323 10 .leaf .leaf)) (.node 199335 1 (.node 199329 5 .leaf .leaf) (.node 199339 5 .leaf .leaf))) (.node 199393 3 (.node 199387 5 (.node 199385 13 .leaf .leaf) (.node 199391 9 .leaf .leaf)) (.node 199469 4 (.node 199467 5 .leaf .leaf) (.node 199473 2 .leaf .leaf)))) (.node 199713 3 (.node 199631 3 (.node 199555 1 (.node 199551 2 (.node 199549 4 .leaf .leaf) .leaf) (.node 199557 1 .leaf .leaf)) (.node 199637 1 (.node 199633 2 .leaf .leaf) (.node 199639 1 .leaf .leaf))) (.node 199795 3 (.node 199719 1 (.node 199715 2 .leaf .leaf) (.node 199721 1 .leaf .leaf)) (.node 199801 1 (.node 199797 2 .leaf .leaf) (.node 199803 1 .leaf .leaf)))))) (.node 200541 1 (.node 200211 1 (.node 200043 2 (.node 199961 2 (.node 199885 1 (.node 199883 1 (.node 199879 2 .leaf .leaf) .leaf) (.node 199959 3 .leaf .leaf)) (.node 199967 1 (.node 199965 1 .leaf .leaf) (.node 200041 3 .leaf .leaf))) (.node 200129 1 (.node 200123 3 (.node 200049 1 (.node 200047 1 .leaf .leaf) .leaf) (.node 200125 2 .leaf .leaf)) (.node 200205 3 (.node 200131 1 .leaf .leaf) (.node 200207 2 .leaf .leaf)))) (.node 200377 1 (.node 200295 1 (.node 200289 2 (.node 200287 3 (.node 200213 1 .leaf .leaf) .leaf) (.node 200293 1 .leaf .leaf)) (.node 200371 2 (.node 200369 3 .leaf .leaf) (.node 200375 1 .leaf .leaf))) (.node 200459 1 (.node 200453 2 (.node 200451 3 .leaf .leaf) (.node 200457 1 .leaf .leaf)) (.node 200535 2 (.node 200533 3 .leaf .leaf) (.node 200539 1 .leaf .leaf))))) (.node 200943 3 (.node 200779 3 (.node 200697 3 (.node 200621 1 (.node 200617 2 (.node 200615 3 .leaf .leaf) .leaf) (.node 200623 1 .leaf .leaf)) (.node 200703 1 (.node 200699 2 .leaf .leaf) (.node 200705 1 .leaf .leaf))) (.node 200861 3 (.node 200785 1 (.node 200781 2 .leaf .leaf) (.node 200787 1 .leaf .leaf)) (.node 200867 1 (.node 200863 2 .leaf .leaf) (.node 200869 1 .leaf .leaf)))) (.node 201109 2 (.node 201027 2 (.node 200951 1 (.node 200949 1 (.node 200945 2 .leaf .leaf) .leaf) (.node 201025 3 .leaf .leaf)) (.node 201033 1 (.node 201031 1 .leaf .leaf) (.node 201107 3 .leaf .leaf))) (.node 201191 2 (.node 201115 1 (.node 201113 1 .leaf .leaf) (.node 201189 3 .leaf .leaf)) (.node 201197 1 (.node 201195 1 .leaf .leaf) (.node 201271 3 .leaf .leaf)))))))))
private def tnaf4QuintTree_R_L_R_R : RankBst := (.node 214901 1 (.node 204878 1 (.node 202673 1 (.node 202009 3 (.node 201607 1 (.node 201441 1 (.node 201359 1 (.node 201353 3 (.node 201279 1 (.node 201277 1 .leaf .leaf) .leaf) (.node 201355 2 .leaf .leaf)) (.node 201435 3 (.node 201361 1 .leaf .leaf) (.node 201437 2 .leaf .leaf))) (.node 201525 1 (.node 201519 2 (.node 201517 3 (.node 201443 1 .leaf .leaf) .leaf) (.node 201523 1 .leaf .leaf)) (.node 201601 2 (.node 201599 3 .leaf .leaf) (.node 201605 1 .leaf .leaf)))) (.node 201845 3 (.node 201763 3 (.node 201687 1 (.node 201683 2 (.node 201681 3 .leaf .leaf) .leaf) (.node 201689 1 .leaf .leaf)) (.node 201769 1 (.node 201765 2 .leaf .leaf) (.node 201771 1 .leaf .leaf))) (.node 201927 3 (.node 201851 1 (.node 201847 2 .leaf .leaf) (.node 201853 1 .leaf .leaf)) (.node 201933 1 (.node 201929 2 .leaf .leaf) (.node 201935 1 .leaf .leaf))))) (.node 202343 1 (.node 202175 2 (.node 202093 2 (.node 202017 1 (.node 202015 1 (.node 202011 2 .leaf .leaf) .leaf) (.node 202091 3 .leaf .leaf)) (.node 202099 1 (.node 202097 1 .leaf .leaf) (.node 202173 3 .leaf .leaf))) (.node 202261 1 (.node 202255 3 (.node 202181 1 (.node 202179 1 .leaf .leaf) .leaf) (.node 202257 2 .leaf .leaf)) (.node 202337 3 (.node 202263 1 .leaf .leaf) (.node 202339 2 .leaf .leaf)))) (.node 202509 1 (.node 202427 1 (.node 202421 2 (.node 202419 3 (.node 202345 1 .leaf .leaf) .leaf) (.node 202425 1 .leaf .leaf)) (.node 202503 2 (.node 202501 3 .leaf .leaf) (.node 202507 1 .leaf .leaf))) (.node 202591 1 (.node 202585 2 (.node 202583 3 .leaf .leaf) (.node 202589 1 .leaf .leaf)) (.node 202667 2 (.node 202665 3 .leaf .leaf) (.node 202671 1 .leaf .leaf)))))) (.node 203484 1 (.node 202998 9 (.node 202910 3 (.node 202829 3 (.node 202753 1 (.node 202749 2 (.node 202747 3 .leaf .leaf) .leaf) (.node 202755 1 .leaf .leaf)) (.node 202835 1 (.node 202831 2 .leaf .leaf) (.node 202837 1 .leaf .leaf))) (.node 202917 1 (.node 202914 2 (.node 202913 2 (.node 202911 3 .leaf .leaf) .leaf) (.node 202916 1 .leaf .leaf)) (.node 202992 12 (.node 202919 1 .leaf .leaf) (.node 202996 4 .leaf .leaf)))) (.node 203156 2 (.node 203022 1 (.node 203010 1 (.node 203004 2 (.node 203002 2 .leaf .leaf) .leaf) (.node 203020 1 .leaf .leaf)) (.node 203074 9 (.node 203028 1 .leaf .leaf) (.node 203078 4 .leaf .leaf))) (.node 203320 1 (.node 203238 1 (.node 203160 1 .leaf .leaf) (.node 203242 1 .leaf .leaf)) (.node 203402 1 (.node 203324 1 .leaf .leaf) (.node 203406 1 .leaf .leaf))))) (.node 204144 1 (.node 203816 1 (.node 203652 1 (.node 203570 1 (.node 203566 1 (.node 203488 1 .leaf .leaf) .leaf) (.node 203648 1 .leaf .leaf)) (.node 203734 1 (.node 203730 1 .leaf .leaf) (.node 203812 1 .leaf .leaf))) (.node 203980 1 (.node 203898 1 (.node 203894 1 .leaf .leaf) (.node 203976 1 .leaf .leaf)) (.node 204062 1 (.node 204058 1 .leaf .leaf) (.node 204140 1 .leaf .leaf)))) (.node 204550 1 (.node 204386 1 (.node 204304 1 (.node 204226 1 (.node 204222 1 .leaf .leaf) .leaf) (.node 204308 1 .leaf .leaf)) (.node 204468 1 (.node 204390 1 .leaf .leaf) (.node 204472 1 .leaf .leaf))) (.node 204714 1 (.node 204632 1 (.node 204554 1 .leaf .leaf) (.node 204636 1 .leaf .leaf)) (.node 204796 1 (.node 204718 1 .leaf .leaf) (.node 204800 1 .leaf .leaf))))))) (.node 214147 11 (.node 206276 1 (.node 205616 1 (.node 205210 1 (.node 205046 1 (.node 204964 1 (.node 204960 1 (.node 204882 1 .leaf .leaf) .leaf) (.node 205042 1 .leaf .leaf)) (.node 205128 1 (.node 205124 1 .leaf .leaf) (.node 205206 1 .leaf .leaf))) (.node 205452 1 (.node 205370 1 (.node 205292 1 (.node 205288 1 .leaf .leaf) .leaf) (.node 205374 1 .leaf .leaf)) (.node 205534 1 (.node 205456 1 .leaf .leaf) (.node 205538 1 .leaf .leaf)))) (.node 205948 1 (.node 205784 1 (.node 205702 1 (.node 205698 1 (.node 205620 1 .leaf .leaf) .leaf) (.node 205780 1 .leaf .leaf)) (.node 205866 1 (.node 205862 1 .leaf .leaf) (.node 205944 1 .leaf .leaf))) (.node 206112 1 (.node 206030 1 (.node 206026 1 .leaf .leaf) (.node 206108 1 .leaf .leaf)) (.node 206194 1 (.node 206190 1 .leaf .leaf) (.node 206272 1 .leaf .leaf))))) (.node 210454 2 (.node 206603 1 (.node 206518 1 (.node 206436 1 (.node 206358 1 (.node 206354 1 .leaf .leaf) .leaf) (.node 206440 1 .leaf .leaf)) (.node 206600 1 (.node 206522 1 .leaf .leaf) (.node 206601 1 .leaf .leaf))) (.node 210378 2 (.node 210372 17 (.node 206604 1 .leaf .leaf) (.node 210376 3 .leaf .leaf)) (.node 210390 1 (.node 210382 1 .leaf .leaf) (.node 210408 1 .leaf .leaf)))) (.node 214083 3 (.node 214071 12 (.node 214065 13 (.node 214063 19 (.node 210458 3 .leaf .leaf) .leaf) (.node 214069 12 .leaf .leaf)) (.node 214077 4 (.node 214075 6 .leaf .leaf) (.node 214081 8 .leaf .leaf))) (.node 214095 5 (.node 214089 2 (.node 214087 2 .leaf .leaf) (.node 214093 8 .leaf .leaf)) (.node 214101 2 (.node 214099 2 .leaf .leaf) (.node 214145 6 .leaf .leaf)))))) (.node 214555 2 (.node 214321 1 (.node 214233 3 (.node 214163 2 (.node 214157 2 (.node 214153 4 (.node 214151 4 .leaf .leaf) .leaf) (.node 214159 3 .leaf .leaf)) (.node 214227 5 (.node 214175 1 .leaf .leaf) (.node 214229 2 .leaf .leaf))) (.node 214309 2 (.node 214241 1 (.node 214239 1 (.node 214235 2 .leaf .leaf) .leaf) (.node 214245 1 .leaf .leaf)) (.node 214315 2 (.node 214311 3 .leaf .leaf) (.node 214317 2 .leaf .leaf)))) (.node 214409 1 (.node 214397 2 (.node 214391 2 (.node 214327 1 (.node 214323 1 .leaf .leaf) .leaf) (.node 214393 2 .leaf .leaf)) (.node 214403 1 (.node 214399 2 .leaf .leaf) (.node 214405 1 .leaf .leaf))) (.node 214481 2 (.node 214475 2 (.node 214473 2 .leaf .leaf) (.node 214479 2 .leaf .leaf)) (.node 214487 1 (.node 214485 1 .leaf .leaf) (.node 214491 1 .leaf .leaf))))) (.node 214727 2 (.node 214643 2 (.node 214569 1 (.node 214563 2 (.node 214561 2 (.node 214557 2 .leaf .leaf) .leaf) (.node 214567 1 .leaf .leaf)) (.node 214637 2 (.node 214573 1 .leaf .leaf) (.node 214639 2 .leaf .leaf))) (.node 214655 1 (.node 214649 1 (.node 214645 2 .leaf .leaf) (.node 214651 1 .leaf .leaf)) (.node 214721 2 (.node 214719 2 .leaf .leaf) (.node 214725 2 .leaf .leaf)))) (.node 214815 1 (.node 214803 2 (.node 214737 1 (.node 214733 1 (.node 214731 1 .leaf .leaf) .leaf) (.node 214801 2 .leaf .leaf)) (.node 214809 2 (.node 214807 2 .leaf .leaf) (.node 214813 1 .leaf .leaf))) (.node 214889 2 (.node 214883 2 (.node 214819 1 .leaf .leaf) (.node 214885 2 .leaf .leaf)) (.node 214895 1 (.node 214891 2 .leaf .leaf) (.node 214897 1 .leaf .leaf)))))))) (.node 216535 1 (.node 215717 1 (.node 215311 1 (.node 215137 2 (.node 215049 2 (.node 214977 1 (.node 214971 2 (.node 214967 2 (.node 214965 2 .leaf .leaf) .leaf) (.node 214973 2 .leaf .leaf)) (.node 214983 1 (.node 214979 1 .leaf .leaf) (.node 215047 2 .leaf .leaf))) (.node 215065 1 (.node 215059 1 (.node 215055 2 (.node 215053 2 .leaf .leaf) .leaf) (.node 215061 1 .leaf .leaf)) (.node 215131 2 (.node 215129 2 .leaf .leaf) (.node 215135 2 .leaf .leaf)))) (.node 215225 1 (.node 215213 2 (.node 215147 1 (.node 215143 1 (.node 215141 1 .leaf .leaf) .leaf) (.node 215211 2 .leaf .leaf)) (.node 215219 2 (.node 215217 2 .leaf .leaf) (.node 215223 1 .leaf .leaf))) (.node 215299 2 (.node 215293 2 (.node 215229 1 .leaf .leaf) (.node 215295 2 .leaf .leaf)) (.node 215305 1 (.node 215301 2 .leaf .leaf) (.node 215307 1 .leaf .leaf))))) (.node 215545 2 (.node 215459 2 (.node 215387 1 (.node 215381 2 (.node 215377 2 (.node 215375 2 .leaf .leaf) .leaf) (.node 215383 2 .leaf .leaf)) (.node 215393 1 (.node 215389 1 .leaf .leaf) (.node 215457 2 .leaf .leaf))) (.node 215471 1 (.node 215465 2 (.node 215463 2 .leaf .leaf) (.node 215469 1 .leaf .leaf)) (.node 215539 2 (.node 215475 1 .leaf .leaf) (.node 215541 2 .leaf .leaf)))) (.node 215633 1 (.node 215621 2 (.node 215553 1 (.node 215551 1 (.node 215547 2 .leaf .leaf) .leaf) (.node 215557 1 .leaf .leaf)) (.node 215627 2 (.node 215623 2 .leaf .leaf) (.node 215629 2 .leaf .leaf))) (.node 215705 2 (.node 215639 1 (.node 215635 1 .leaf .leaf) (.node 215703 2 .leaf .leaf)) (.node 215711 2 (.node 215709 2 .leaf .leaf) (.node 215715 1 .leaf .leaf)))))) (.node 216127 1 (.node 215955 2 (.node 215867 2 (.node 215793 2 (.node 215787 2 (.node 215785 2 (.node 215721 1 .leaf .leaf) .leaf) (.node 215791 2 .leaf .leaf)) (.node 215799 1 (.node 215797 1 .leaf .leaf) (.node 215803 1 .leaf .leaf))) (.node 215881 1 (.node 215875 2 (.node 215873 2 (.node 215869 2 .leaf .leaf) .leaf) (.node 215879 1 .leaf .leaf)) (.node 215949 2 (.node 215885 1 .leaf .leaf) (.node 215951 2 .leaf .leaf)))) (.node 216043 1 (.node 216031 2 (.node 215963 1 (.node 215961 1 (.node 215957 2 .leaf .leaf) .leaf) (.node 215967 1 .leaf .leaf)) (.node 216037 2 (.node 216033 2 .leaf .leaf) (.node 216039 2 .leaf .leaf))) (.node 216115 2 (.node 216049 1 (.node 216045 1 .leaf .leaf) (.node 216113 2 .leaf .leaf)) (.node 216121 2 (.node 216119 2 .leaf .leaf) (.node 216125 1 .leaf .leaf))))) (.node 216361 2 (.node 216277 2 (.node 216203 2 (.node 216197 2 (.node 216195 2 (.node 216131 1 .leaf .leaf) .leaf) (.node 216201 2 .leaf .leaf)) (.node 216209 1 (.node 216207 1 .leaf .leaf) (.node 216213 1 .leaf .leaf))) (.node 216289 1 (.node 216283 2 (.node 216279 2 .leaf .leaf) (.node 216285 2 .leaf .leaf)) (.node 216295 1 (.node 216291 1 .leaf .leaf) (.node 216359 2 .leaf .leaf)))) (.node 216449 2 (.node 216377 1 (.node 216371 1 (.node 216367 2 (.node 216365 2 .leaf .leaf) .leaf) (.node 216373 1 .leaf .leaf)) (.node 216443 2 (.node 216441 2 .leaf .leaf) (.node 216447 2 .leaf .leaf))) (.node 216523 2 (.node 216455 1 (.node 216453 1 .leaf .leaf) (.node 216459 1 .leaf .leaf)) (.node 216529 2 (.node 216525 2 .leaf .leaf) (.node 216531 2 .leaf .leaf))))))) (.node 217351 2 (.node 216945 1 (.node 216771 2 (.node 216623 1 (.node 216611 2 (.node 216605 2 (.node 216541 1 (.node 216537 1 .leaf .leaf) .leaf) (.node 216607 2 .leaf .leaf)) (.node 216617 1 (.node 216613 2 .leaf .leaf) (.node 216619 1 .leaf .leaf))) (.node 216699 1 (.node 216693 2 (.node 216689 2 (.node 216687 2 .leaf .leaf) .leaf) (.node 216695 2 .leaf .leaf)) (.node 216705 1 (.node 216701 1 .leaf .leaf) (.node 216769 2 .leaf .leaf)))) (.node 216859 2 (.node 216787 1 (.node 216781 1 (.node 216777 2 (.node 216775 2 .leaf .leaf) .leaf) (.node 216783 1 .leaf .leaf)) (.node 216853 2 (.node 216851 2 .leaf .leaf) (.node 216857 2 .leaf .leaf))) (.node 216933 2 (.node 216865 1 (.node 216863 1 .leaf .leaf) (.node 216869 1 .leaf .leaf)) (.node 216939 2 (.node 216935 2 .leaf .leaf) (.node 216941 2 .leaf .leaf))))) (.node 217179 2 (.node 217033 1 (.node 217021 2 (.node 217015 2 (.node 216951 1 (.node 216947 1 .leaf .leaf) .leaf) (.node 217017 2 .leaf .leaf)) (.node 217027 1 (.node 217023 2 .leaf .leaf) (.node 217029 1 .leaf .leaf))) (.node 217105 2 (.node 217099 2 (.node 217097 2 .leaf .leaf) (.node 217103 2 .leaf .leaf)) (.node 217111 1 (.node 217109 1 .leaf .leaf) (.node 217115 1 .leaf .leaf)))) (.node 217267 2 (.node 217193 1 (.node 217187 2 (.node 217185 2 (.node 217181 2 .leaf .leaf) .leaf) (.node 217191 1 .leaf .leaf)) (.node 217261 2 (.node 217197 1 .leaf .leaf) (.node 217263 2 .leaf .leaf))) (.node 217279 1 (.node 217273 1 (.node 217269 2 .leaf .leaf) (.node 217275 1 .leaf .leaf)) (.node 217345 2 (.node 217343 2 .leaf .leaf) (.node 217349 2 .leaf .leaf)))))) (.node 217685 1 (.node 217589 2 (.node 217439 1 (.node 217427 2 (.node 217361 1 (.node 217357 1 (.node 217355 1 .leaf .leaf) .leaf) (.node 217425 2 .leaf .leaf)) (.node 217433 2 (.node 217431 2 .leaf .leaf) (.node 217437 1 .leaf .leaf))) (.node 217515 2 (.node 217509 2 (.node 217507 2 (.node 217443 1 .leaf .leaf) .leaf) (.node 217513 2 .leaf .leaf)) (.node 217521 1 (.node 217519 1 .leaf .leaf) (.node 217525 1 .leaf .leaf)))) (.node 217673 2 (.node 217603 1 (.node 217597 2 (.node 217595 2 (.node 217591 2 .leaf .leaf) .leaf) (.node 217601 1 .leaf .leaf)) (.node 217670 3 (.node 217607 1 .leaf .leaf) (.node 217671 2 .leaf .leaf))) (.node 217679 2 (.node 217676 2 (.node 217674 2 .leaf .leaf) (.node 217677 2 .leaf .leaf)) (.node 217682 1 (.node 217680 1 .leaf .leaf) (.node 217683 1 .leaf .leaf))))) (.node 221527 2 (.node 221457 1 (.node 221445 4 (.node 217689 1 (.node 217688 1 (.node 217686 1 .leaf .leaf) .leaf) (.node 221443 7 .leaf .leaf)) (.node 221451 1 (.node 221449 2 .leaf .leaf) (.node 221455 3 .leaf .leaf))) (.node 221469 1 (.node 221463 1 (.node 221461 3 .leaf .leaf) (.node 221467 1 .leaf .leaf)) (.node 221481 1 (.node 221479 1 .leaf .leaf) (.node 221525 12 .leaf .leaf)))) (.node 221689 1 (.node 221607 1 (.node 221537 1 (.node 221533 1 (.node 221531 1 .leaf .leaf) .leaf) (.node 221555 2 .leaf .leaf)) (.node 221613 1 (.node 221609 1 .leaf .leaf) (.node 221615 1 .leaf .leaf))) (.node 221771 1 (.node 221695 1 (.node 221691 1 .leaf .leaf) (.node 221697 1 .leaf .leaf)) (.node 221777 1 (.node 221773 1 .leaf .leaf) (.node 221779 1 .leaf .leaf)))))))))
private def tnaf4QuintTree_R_L_R : RankBst := (.node 201273 2 tnaf4QuintTree_R_L_R_L tnaf4QuintTree_R_L_R_R)
private def tnaf4QuintTree_R_L : RankBst := (.node 188730 1 tnaf4QuintTree_R_L_L tnaf4QuintTree_R_L_R)
private def tnaf4QuintTree_R_R_L_L : RankBst := (.node 226368 1 (.node 224649 1 (.node 223253 1 (.node 222517 1 (.node 222187 1 (.node 222019 1 (.node 221937 1 (.node 221861 1 (.node 221859 1 (.node 221855 1 .leaf .leaf) .leaf) (.node 221935 1 .leaf .leaf)) (.node 221943 1 (.node 221941 1 .leaf .leaf) (.node 222017 1 .leaf .leaf))) (.node 222105 1 (.node 222099 1 (.node 222025 1 (.node 222023 1 .leaf .leaf) .leaf) (.node 222101 1 .leaf .leaf)) (.node 222181 1 (.node 222107 1 .leaf .leaf) (.node 222183 1 .leaf .leaf)))) (.node 222353 1 (.node 222271 1 (.node 222265 1 (.node 222263 1 (.node 222189 1 .leaf .leaf) .leaf) (.node 222269 1 .leaf .leaf)) (.node 222347 1 (.node 222345 1 .leaf .leaf) (.node 222351 1 .leaf .leaf))) (.node 222435 1 (.node 222429 1 (.node 222427 1 .leaf .leaf) (.node 222433 1 .leaf .leaf)) (.node 222511 1 (.node 222509 1 .leaf .leaf) (.node 222515 1 .leaf .leaf))))) (.node 222921 1 (.node 222755 1 (.node 222673 1 (.node 222597 1 (.node 222593 1 (.node 222591 1 .leaf .leaf) .leaf) (.node 222599 1 .leaf .leaf)) (.node 222679 1 (.node 222675 1 .leaf .leaf) (.node 222681 1 .leaf .leaf))) (.node 222839 1 (.node 222763 1 (.node 222761 1 (.node 222757 1 .leaf .leaf) .leaf) (.node 222837 1 .leaf .leaf)) (.node 222845 1 (.node 222843 1 .leaf .leaf) (.node 222919 1 .leaf .leaf)))) (.node 223089 1 (.node 223007 1 (.node 223001 1 (.node 222927 1 (.node 222925 1 .leaf .leaf) .leaf) (.node 223003 1 .leaf .leaf)) (.node 223083 1 (.node 223009 1 .leaf .leaf) (.node 223085 1 .leaf .leaf))) (.node 223171 1 (.node 223165 1 (.node 223091 1 .leaf .leaf) (.node 223167 1 .leaf .leaf)) (.node 223247 1 (.node 223173 1 .leaf .leaf) (.node 223249 1 .leaf .leaf)))))) (.node 223987 1 (.node 223657 1 (.node 223419 1 (.node 223337 1 (.node 223331 1 (.node 223329 1 (.node 223255 1 .leaf .leaf) .leaf) (.node 223335 1 .leaf .leaf)) (.node 223413 1 (.node 223411 1 .leaf .leaf) (.node 223417 1 .leaf .leaf))) (.node 223575 1 (.node 223499 1 (.node 223495 1 (.node 223493 1 .leaf .leaf) .leaf) (.node 223501 1 .leaf .leaf)) (.node 223581 1 (.node 223577 1 .leaf .leaf) (.node 223583 1 .leaf .leaf)))) (.node 223823 1 (.node 223741 1 (.node 223665 1 (.node 223663 1 (.node 223659 1 .leaf .leaf) .leaf) (.node 223739 1 .leaf .leaf)) (.node 223747 1 (.node 223745 1 .leaf .leaf) (.node 223821 1 .leaf .leaf))) (.node 223905 1 (.node 223829 1 (.node 223827 1 .leaf .leaf) (.node 223903 1 .leaf .leaf)) (.node 223911 1 (.node 223909 1 .leaf .leaf) (.node 223985 1 .leaf .leaf))))) (.node 224319 1 (.node 224155 1 (.node 224073 1 (.node 224067 1 (.node 223993 1 (.node 223991 1 .leaf .leaf) .leaf) (.node 224069 1 .leaf .leaf)) (.node 224149 1 (.node 224075 1 .leaf .leaf) (.node 224151 1 .leaf .leaf))) (.node 224237 1 (.node 224231 1 (.node 224157 1 .leaf .leaf) (.node 224233 1 .leaf .leaf)) (.node 224313 1 (.node 224239 1 .leaf .leaf) (.node 224315 1 .leaf .leaf)))) (.node 224485 1 (.node 224403 1 (.node 224397 1 (.node 224395 1 (.node 224321 1 .leaf .leaf) .leaf) (.node 224401 1 .leaf .leaf)) (.node 224479 1 (.node 224477 1 .leaf .leaf) (.node 224483 1 .leaf .leaf))) (.node 224567 1 (.node 224561 1 (.node 224559 1 .leaf .leaf) (.node 224565 1 .leaf .leaf)) (.node 224643 1 (.node 224641 1 .leaf .leaf) (.node 224647 1 .leaf .leaf))))))) (.node 225552 1 (.node 225166 9 (.node 225051 1 (.node 224887 1 (.node 224805 1 (.node 224729 1 (.node 224725 1 (.node 224723 1 .leaf .leaf) .leaf) (.node 224731 1 .leaf .leaf)) (.node 224811 1 (.node 224807 1 .leaf .leaf) (.node 224813 1 .leaf .leaf))) (.node 224971 1 (.node 224895 1 (.node 224893 1 (.node 224889 1 .leaf .leaf) .leaf) (.node 224969 1 .leaf .leaf)) (.node 224977 1 (.node 224975 1 .leaf .leaf) (.node 225050 1 .leaf .leaf)))) (.node 225142 48 (.node 225059 1 (.node 225056 1 (.node 225054 1 (.node 225053 1 .leaf .leaf) .leaf) (.node 225057 1 .leaf .leaf)) (.node 225136 41 (.node 225132 21 .leaf .leaf) (.node 225138 15 .leaf .leaf))) (.node 225154 6 (.node 225148 15 (.node 225144 8 .leaf .leaf) (.node 225150 7 .leaf .leaf)) (.node 225160 18 (.node 225156 4 .leaf .leaf) (.node 225162 3 .leaf .leaf))))) (.node 225378 6 (.node 225250 2 (.node 225224 11 (.node 225218 10 (.node 225214 33 (.node 225168 3 .leaf .leaf) .leaf) (.node 225220 7 .leaf .leaf)) (.node 225230 2 (.node 225226 9 .leaf .leaf) (.node 225232 6 .leaf .leaf))) (.node 225306 1 (.node 225300 4 (.node 225296 14 .leaf .leaf) (.node 225302 1 .leaf .leaf)) (.node 225312 1 (.node 225308 1 .leaf .leaf) (.node 225314 1 .leaf .leaf)))) (.node 225466 1 (.node 225394 1 (.node 225388 1 (.node 225384 1 (.node 225382 2 .leaf .leaf) .leaf) (.node 225390 1 .leaf .leaf)) (.node 225460 5 (.node 225396 1 .leaf .leaf) (.node 225464 2 .leaf .leaf))) (.node 225478 1 (.node 225472 1 (.node 225470 1 .leaf .leaf) (.node 225476 1 .leaf .leaf)) (.node 225546 2 (.node 225542 4 .leaf .leaf) (.node 225548 1 .leaf .leaf)))))) (.node 225962 1 (.node 225788 4 (.node 225640 1 (.node 225628 2 (.node 225560 1 (.node 225558 1 (.node 225554 1 .leaf .leaf) .leaf) (.node 225624 4 .leaf .leaf)) (.node 225634 1 (.node 225630 1 .leaf .leaf) (.node 225636 1 .leaf .leaf))) (.node 225716 1 (.node 225710 2 (.node 225706 4 (.node 225642 1 .leaf .leaf) .leaf) (.node 225712 1 .leaf .leaf)) (.node 225722 1 (.node 225718 1 .leaf .leaf) (.node 225724 1 .leaf .leaf)))) (.node 225876 1 (.node 225804 1 (.node 225798 1 (.node 225794 1 (.node 225792 2 .leaf .leaf) .leaf) (.node 225800 1 .leaf .leaf)) (.node 225870 4 (.node 225806 1 .leaf .leaf) (.node 225874 2 .leaf .leaf))) (.node 225888 1 (.node 225882 1 (.node 225880 1 .leaf .leaf) (.node 225886 1 .leaf .leaf)) (.node 225956 2 (.node 225952 4 .leaf .leaf) (.node 225958 1 .leaf .leaf))))) (.node 226134 1 (.node 226050 1 (.node 226038 2 (.node 225970 1 (.node 225968 1 (.node 225964 1 .leaf .leaf) .leaf) (.node 226034 4 .leaf .leaf)) (.node 226044 1 (.node 226040 1 .leaf .leaf) (.node 226046 1 .leaf .leaf))) (.node 226122 1 (.node 226116 4 (.node 226052 1 .leaf .leaf) (.node 226120 2 .leaf .leaf)) (.node 226128 1 (.node 226126 1 .leaf .leaf) (.node 226132 1 .leaf .leaf)))) (.node 226284 2 (.node 226210 1 (.node 226204 1 (.node 226202 2 (.node 226198 4 .leaf .leaf) .leaf) (.node 226208 1 .leaf .leaf)) (.node 226216 1 (.node 226214 1 .leaf .leaf) (.node 226280 4 .leaf .leaf))) (.node 226296 1 (.node 226290 1 (.node 226286 1 .leaf .leaf) (.node 226292 1 .leaf .leaf)) (.node 226362 4 (.node 226298 1 .leaf .leaf) (.node 226366 2 .leaf .leaf)))))))) (.node 228006 2 (.node 227188 1 (.node 226778 1 (.node 226544 1 (.node 226456 1 (.node 226444 4 (.node 226378 1 (.node 226374 1 (.node 226372 1 .leaf .leaf) .leaf) (.node 226380 1 .leaf .leaf)) (.node 226450 1 (.node 226448 2 .leaf .leaf) (.node 226454 1 .leaf .leaf))) (.node 226532 1 (.node 226526 4 (.node 226462 1 (.node 226460 1 .leaf .leaf) .leaf) (.node 226530 2 .leaf .leaf)) (.node 226538 1 (.node 226536 1 .leaf .leaf) (.node 226542 1 .leaf .leaf)))) (.node 226694 2 (.node 226620 1 (.node 226614 1 (.node 226612 2 (.node 226608 4 .leaf .leaf) .leaf) (.node 226618 1 .leaf .leaf)) (.node 226626 1 (.node 226624 1 .leaf .leaf) (.node 226690 4 .leaf .leaf))) (.node 226706 1 (.node 226700 1 (.node 226696 1 .leaf .leaf) (.node 226702 1 .leaf .leaf)) (.node 226772 4 (.node 226708 1 .leaf .leaf) (.node 226776 2 .leaf .leaf))))) (.node 226954 1 (.node 226866 1 (.node 226854 4 (.node 226788 1 (.node 226784 1 (.node 226782 1 .leaf .leaf) .leaf) (.node 226790 1 .leaf .leaf)) (.node 226860 1 (.node 226858 2 .leaf .leaf) (.node 226864 1 .leaf .leaf))) (.node 226942 1 (.node 226936 4 (.node 226872 1 (.node 226870 1 .leaf .leaf) .leaf) (.node 226940 2 .leaf .leaf)) (.node 226948 1 (.node 226946 1 .leaf .leaf) (.node 226952 1 .leaf .leaf)))) (.node 227104 2 (.node 227030 1 (.node 227024 1 (.node 227022 2 (.node 227018 4 .leaf .leaf) .leaf) (.node 227028 1 .leaf .leaf)) (.node 227036 1 (.node 227034 1 .leaf .leaf) (.node 227100 4 .leaf .leaf))) (.node 227116 1 (.node 227110 1 (.node 227106 1 .leaf .leaf) (.node 227112 1 .leaf .leaf)) (.node 227182 4 (.node 227118 1 .leaf .leaf) (.node 227186 2 .leaf .leaf)))))) (.node 227598 1 (.node 227364 1 (.node 227276 1 (.node 227264 4 (.node 227198 1 (.node 227194 1 (.node 227192 1 .leaf .leaf) .leaf) (.node 227200 1 .leaf .leaf)) (.node 227270 1 (.node 227268 2 .leaf .leaf) (.node 227274 1 .leaf .leaf))) (.node 227352 1 (.node 227346 4 (.node 227282 1 (.node 227280 1 .leaf .leaf) .leaf) (.node 227350 2 .leaf .leaf)) (.node 227358 1 (.node 227356 1 .leaf .leaf) (.node 227362 1 .leaf .leaf)))) (.node 227514 2 (.node 227440 1 (.node 227434 1 (.node 227432 2 (.node 227428 4 .leaf .leaf) .leaf) (.node 227438 1 .leaf .leaf)) (.node 227446 1 (.node 227444 1 .leaf .leaf) (.node 227510 4 .leaf .leaf))) (.node 227526 1 (.node 227520 1 (.node 227516 1 .leaf .leaf) (.node 227522 1 .leaf .leaf)) (.node 227592 4 (.node 227528 1 .leaf .leaf) (.node 227596 2 .leaf .leaf))))) (.node 227772 1 (.node 227686 1 (.node 227674 4 (.node 227608 1 (.node 227604 1 (.node 227602 1 .leaf .leaf) .leaf) (.node 227610 1 .leaf .leaf)) (.node 227680 1 (.node 227678 2 .leaf .leaf) (.node 227684 1 .leaf .leaf))) (.node 227760 2 (.node 227692 1 (.node 227690 1 .leaf .leaf) (.node 227756 4 .leaf .leaf)) (.node 227766 1 (.node 227762 1 .leaf .leaf) (.node 227768 1 .leaf .leaf)))) (.node 227920 4 (.node 227848 1 (.node 227842 2 (.node 227838 4 (.node 227774 1 .leaf .leaf) .leaf) (.node 227844 1 .leaf .leaf)) (.node 227854 1 (.node 227850 1 .leaf .leaf) (.node 227856 1 .leaf .leaf))) (.node 227932 1 (.node 227926 1 (.node 227924 2 .leaf .leaf) (.node 227930 1 .leaf .leaf)) (.node 227938 1 (.node 227936 1 .leaf .leaf) (.node 228002 4 .leaf .leaf))))))) (.node 228750 1 (.node 228416 2 (.node 228182 1 (.node 228094 1 (.node 228020 1 (.node 228014 1 (.node 228012 1 (.node 228008 1 .leaf .leaf) .leaf) (.node 228018 1 .leaf .leaf)) (.node 228088 2 (.node 228084 4 .leaf .leaf) (.node 228090 1 .leaf .leaf))) (.node 228170 2 (.node 228102 1 (.node 228100 1 (.node 228096 1 .leaf .leaf) .leaf) (.node 228166 4 .leaf .leaf)) (.node 228176 1 (.node 228172 1 .leaf .leaf) (.node 228178 1 .leaf .leaf)))) (.node 228330 4 (.node 228258 1 (.node 228252 2 (.node 228248 4 (.node 228184 1 .leaf .leaf) .leaf) (.node 228254 1 .leaf .leaf)) (.node 228264 1 (.node 228260 1 .leaf .leaf) (.node 228266 1 .leaf .leaf))) (.node 228342 1 (.node 228336 1 (.node 228334 2 .leaf .leaf) (.node 228340 1 .leaf .leaf)) (.node 228348 1 (.node 228346 1 .leaf .leaf) (.node 228412 4 .leaf .leaf))))) (.node 228588 1 (.node 228504 1 (.node 228430 1 (.node 228424 1 (.node 228422 1 (.node 228418 1 .leaf .leaf) .leaf) (.node 228428 1 .leaf .leaf)) (.node 228498 2 (.node 228494 4 .leaf .leaf) (.node 228500 1 .leaf .leaf))) (.node 228576 4 (.node 228510 1 (.node 228506 1 .leaf .leaf) (.node 228512 1 .leaf .leaf)) (.node 228582 1 (.node 228580 2 .leaf .leaf) (.node 228586 1 .leaf .leaf)))) (.node 228676 1 (.node 228664 1 (.node 228658 4 (.node 228594 1 (.node 228592 1 .leaf .leaf) .leaf) (.node 228662 2 .leaf .leaf)) (.node 228670 1 (.node 228668 1 .leaf .leaf) (.node 228674 1 .leaf .leaf))) (.node 228744 2 (.node 228741 3 (.node 228740 4 .leaf .leaf) (.node 228743 2 .leaf .leaf)) (.node 228747 1 (.node 228746 1 .leaf .leaf) (.node 228749 1 .leaf .leaf)))))) (.node 233010 1 (.node 232594 6 (.node 232518 8 (.node 228758 1 (.node 228755 1 (.node 228753 1 (.node 228752 1 .leaf .leaf) .leaf) (.node 228756 1 .leaf .leaf)) (.node 232512 29 (.node 228759 1 .leaf .leaf) (.node 232516 15 .leaf .leaf))) (.node 232534 4 (.node 232528 7 (.node 232524 9 (.node 232522 7 .leaf .leaf) .leaf) (.node 232530 7 .leaf .leaf)) (.node 232540 3 (.node 232536 8 .leaf .leaf) (.node 232542 3 .leaf .leaf)))) (.node 232840 3 (.node 232682 2 (.node 232676 4 (.node 232600 3 (.node 232598 4 .leaf .leaf) .leaf) (.node 232680 3 .leaf .leaf)) (.node 232762 2 (.node 232758 3 .leaf .leaf) (.node 232764 1 .leaf .leaf))) (.node 232926 2 (.node 232846 1 (.node 232844 2 .leaf .leaf) (.node 232922 3 .leaf .leaf)) (.node 233004 3 (.node 232928 1 .leaf .leaf) (.node 233008 2 .leaf .leaf))))) (.node 233500 2 (.node 233256 1 (.node 233172 2 (.node 233092 1 (.node 233090 2 (.node 233086 3 .leaf .leaf) .leaf) (.node 233168 3 .leaf .leaf)) (.node 233250 3 (.node 233174 1 .leaf .leaf) (.node 233254 2 .leaf .leaf))) (.node 233414 3 (.node 233336 2 (.node 233332 3 .leaf .leaf) (.node 233338 1 .leaf .leaf)) (.node 233420 1 (.node 233418 2 .leaf .leaf) (.node 233496 3 .leaf .leaf)))) (.node 233746 2 (.node 233660 3 (.node 233582 2 (.node 233578 3 (.node 233502 1 .leaf .leaf) .leaf) (.node 233584 1 .leaf .leaf)) (.node 233666 1 (.node 233664 2 .leaf .leaf) (.node 233742 3 .leaf .leaf))) (.node 233830 1 (.node 233824 3 (.node 233748 1 .leaf .leaf) (.node 233828 2 .leaf .leaf)) (.node 233910 2 (.node 233906 3 .leaf .leaf) (.node 233912 1 .leaf .leaf)))))))))
private def tnaf4QuintTree_R_R_L_R : RankBst := (.node 249170 1 (.node 247536 1 (.node 235878 2 (.node 234896 1 (.node 234480 3 (.node 234234 3 (.node 234076 1 (.node 234070 3 (.node 233994 1 (.node 233992 2 .leaf .leaf) .leaf) (.node 234074 2 .leaf .leaf)) (.node 234156 2 (.node 234152 3 .leaf .leaf) (.node 234158 1 .leaf .leaf))) (.node 234322 1 (.node 234316 3 (.node 234240 1 (.node 234238 2 .leaf .leaf) .leaf) (.node 234320 2 .leaf .leaf)) (.node 234402 2 (.node 234398 3 .leaf .leaf) (.node 234404 1 .leaf .leaf)))) (.node 234726 3 (.node 234568 1 (.node 234562 3 (.node 234486 1 (.node 234484 2 .leaf .leaf) .leaf) (.node 234566 2 .leaf .leaf)) (.node 234648 2 (.node 234644 3 .leaf .leaf) (.node 234650 1 .leaf .leaf))) (.node 234812 2 (.node 234732 1 (.node 234730 2 .leaf .leaf) (.node 234808 3 .leaf .leaf)) (.node 234890 3 (.node 234814 1 .leaf .leaf) (.node 234894 2 .leaf .leaf))))) (.node 235388 1 (.node 235142 1 (.node 235058 2 (.node 234978 1 (.node 234976 2 (.node 234972 3 .leaf .leaf) .leaf) (.node 235054 3 .leaf .leaf)) (.node 235136 3 (.node 235060 1 .leaf .leaf) (.node 235140 2 .leaf .leaf))) (.node 235304 2 (.node 235224 1 (.node 235222 2 (.node 235218 3 .leaf .leaf) .leaf) (.node 235300 3 .leaf .leaf)) (.node 235382 3 (.node 235306 1 .leaf .leaf) (.node 235386 2 .leaf .leaf)))) (.node 235634 1 (.node 235550 2 (.node 235470 1 (.node 235468 2 (.node 235464 3 .leaf .leaf) .leaf) (.node 235546 3 .leaf .leaf)) (.node 235628 3 (.node 235552 1 .leaf .leaf) (.node 235632 2 .leaf .leaf))) (.node 235792 3 (.node 235714 2 (.node 235710 3 .leaf .leaf) (.node 235716 1 .leaf .leaf)) (.node 235798 1 (.node 235796 2 .leaf .leaf) (.node 235874 3 .leaf .leaf)))))) (.node 243749 1 (.node 236211 1 (.node 236121 2 (.node 236038 3 (.node 235960 2 (.node 235956 3 (.node 235880 1 .leaf .leaf) .leaf) (.node 235962 1 .leaf .leaf)) (.node 236044 1 (.node 236042 2 .leaf .leaf) (.node 236120 3 .leaf .leaf))) (.node 236129 1 (.node 236126 1 (.node 236124 2 (.node 236123 2 .leaf .leaf) .leaf) (.node 236127 1 .leaf .leaf)) (.node 236205 1 (.node 236203 3 .leaf .leaf) (.node 236209 1 .leaf .leaf)))) (.node 236381 2 (.node 236285 1 (.node 236229 1 (.node 236221 2 (.node 236215 1 .leaf .leaf) .leaf) (.node 236239 1 .leaf .leaf)) (.node 236293 1 (.node 236287 1 .leaf .leaf) (.node 236311 1 .leaf .leaf))) (.node 243601 1 (.node 243585 1 (.node 243583 2 .leaf .leaf) (.node 243597 1 .leaf .leaf)) (.node 243667 1 (.node 243665 3 .leaf .leaf) (.node 243673 1 .leaf .leaf))))) (.node 247364 4 (.node 247296 50 (.node 247284 45 (.node 247278 35 (.node 247276 10 (.node 247272 24 .leaf .leaf) .leaf) (.node 247282 22 .leaf .leaf)) (.node 247290 14 (.node 247288 15 .leaf .leaf) (.node 247294 5 .leaf .leaf))) (.node 247308 5 (.node 247302 7 (.node 247300 5 .leaf .leaf) (.node 247306 7 .leaf .leaf)) (.node 247358 13 (.node 247354 20 .leaf .leaf) (.node 247360 7 .leaf .leaf)))) (.node 247452 1 (.node 247440 5 (.node 247372 3 (.node 247370 6 (.node 247366 3 .leaf .leaf) .leaf) (.node 247436 7 .leaf .leaf)) (.node 247446 1 (.node 247442 3 .leaf .leaf) (.node 247448 1 .leaf .leaf))) (.node 247524 2 (.node 247518 6 (.node 247454 1 .leaf .leaf) (.node 247522 3 .leaf .leaf)) (.node 247530 1 (.node 247528 1 .leaf .leaf) (.node 247534 1 .leaf .leaf))))))) (.node 248354 1 (.node 247946 1 (.node 247774 1 (.node 247686 3 (.node 247612 1 (.node 247606 2 (.node 247604 3 (.node 247600 3 .leaf .leaf) .leaf) (.node 247610 1 .leaf .leaf)) (.node 247618 1 (.node 247616 1 .leaf .leaf) (.node 247682 3 .leaf .leaf))) (.node 247700 1 (.node 247694 1 (.node 247692 1 (.node 247688 2 .leaf .leaf) .leaf) (.node 247698 1 .leaf .leaf)) (.node 247768 3 (.node 247764 3 .leaf .leaf) (.node 247770 2 .leaf .leaf)))) (.node 247862 1 (.node 247850 3 (.node 247782 1 (.node 247780 1 (.node 247776 1 .leaf .leaf) .leaf) (.node 247846 3 .leaf .leaf)) (.node 247856 1 (.node 247852 2 .leaf .leaf) (.node 247858 1 .leaf .leaf))) (.node 247934 2 (.node 247928 3 (.node 247864 1 .leaf .leaf) (.node 247932 3 .leaf .leaf)) (.node 247940 1 (.node 247938 1 .leaf .leaf) (.node 247944 1 .leaf .leaf))))) (.node 248180 2 (.node 248096 3 (.node 248022 1 (.node 248016 2 (.node 248014 3 (.node 248010 3 .leaf .leaf) .leaf) (.node 248020 1 .leaf .leaf)) (.node 248028 1 (.node 248026 1 .leaf .leaf) (.node 248092 3 .leaf .leaf))) (.node 248108 1 (.node 248102 1 (.node 248098 2 .leaf .leaf) (.node 248104 1 .leaf .leaf)) (.node 248174 3 (.node 248110 1 .leaf .leaf) (.node 248178 3 .leaf .leaf)))) (.node 248268 1 (.node 248256 3 (.node 248190 1 (.node 248186 1 (.node 248184 1 .leaf .leaf) .leaf) (.node 248192 1 .leaf .leaf)) (.node 248262 2 (.node 248260 3 .leaf .leaf) (.node 248266 1 .leaf .leaf))) (.node 248342 3 (.node 248274 1 (.node 248272 1 .leaf .leaf) (.node 248338 3 .leaf .leaf)) (.node 248348 1 (.node 248344 2 .leaf .leaf) (.node 248350 1 .leaf .leaf)))))) (.node 248764 1 (.node 248590 2 (.node 248502 3 (.node 248430 1 (.node 248424 3 (.node 248420 3 (.node 248356 1 .leaf .leaf) .leaf) (.node 248426 2 .leaf .leaf)) (.node 248436 1 (.node 248432 1 .leaf .leaf) (.node 248438 1 .leaf .leaf))) (.node 248518 1 (.node 248512 1 (.node 248508 2 (.node 248506 3 .leaf .leaf) .leaf) (.node 248514 1 .leaf .leaf)) (.node 248584 3 (.node 248520 1 .leaf .leaf) (.node 248588 3 .leaf .leaf)))) (.node 248678 1 (.node 248666 3 (.node 248600 1 (.node 248596 1 (.node 248594 1 .leaf .leaf) .leaf) (.node 248602 1 .leaf .leaf)) (.node 248672 2 (.node 248670 3 .leaf .leaf) (.node 248676 1 .leaf .leaf))) (.node 248752 3 (.node 248684 1 (.node 248682 1 .leaf .leaf) (.node 248748 3 .leaf .leaf)) (.node 248758 1 (.node 248754 2 .leaf .leaf) (.node 248760 1 .leaf .leaf))))) (.node 248998 3 (.node 248912 3 (.node 248840 1 (.node 248834 3 (.node 248830 3 (.node 248766 1 .leaf .leaf) .leaf) (.node 248836 2 .leaf .leaf)) (.node 248846 1 (.node 248842 1 .leaf .leaf) (.node 248848 1 .leaf .leaf))) (.node 248924 1 (.node 248918 2 (.node 248916 3 .leaf .leaf) (.node 248922 1 .leaf .leaf)) (.node 248930 1 (.node 248928 1 .leaf .leaf) (.node 248994 3 .leaf .leaf)))) (.node 249086 1 (.node 249012 1 (.node 249006 1 (.node 249004 1 (.node 249000 2 .leaf .leaf) .leaf) (.node 249010 1 .leaf .leaf)) (.node 249080 3 (.node 249076 3 .leaf .leaf) (.node 249082 2 .leaf .leaf))) (.node 249158 3 (.node 249092 1 (.node 249088 1 .leaf .leaf) (.node 249094 1 .leaf .leaf)) (.node 249164 2 (.node 249162 3 .leaf .leaf) (.node 249168 1 .leaf .leaf)))))))) (.node 250804 2 (.node 249988 1 (.node 249580 1 (.node 249408 3 (.node 249258 1 (.node 249246 2 (.node 249240 3 (.node 249176 1 (.node 249174 1 .leaf .leaf) .leaf) (.node 249244 3 .leaf .leaf)) (.node 249252 1 (.node 249250 1 .leaf .leaf) (.node 249256 1 .leaf .leaf))) (.node 249334 1 (.node 249328 2 (.node 249326 3 (.node 249322 3 .leaf .leaf) .leaf) (.node 249332 1 .leaf .leaf)) (.node 249340 1 (.node 249338 1 .leaf .leaf) (.node 249404 3 .leaf .leaf)))) (.node 249496 1 (.node 249422 1 (.node 249416 1 (.node 249414 1 (.node 249410 2 .leaf .leaf) .leaf) (.node 249420 1 .leaf .leaf)) (.node 249490 3 (.node 249486 3 .leaf .leaf) (.node 249492 2 .leaf .leaf))) (.node 249568 3 (.node 249502 1 (.node 249498 1 .leaf .leaf) (.node 249504 1 .leaf .leaf)) (.node 249574 2 (.node 249572 3 .leaf .leaf) (.node 249578 1 .leaf .leaf))))) (.node 249814 3 (.node 249668 1 (.node 249656 2 (.node 249650 3 (.node 249586 1 (.node 249584 1 .leaf .leaf) .leaf) (.node 249654 3 .leaf .leaf)) (.node 249662 1 (.node 249660 1 .leaf .leaf) (.node 249666 1 .leaf .leaf))) (.node 249742 1 (.node 249736 3 (.node 249732 3 .leaf .leaf) (.node 249738 2 .leaf .leaf)) (.node 249748 1 (.node 249744 1 .leaf .leaf) (.node 249750 1 .leaf .leaf)))) (.node 249902 2 (.node 249830 1 (.node 249824 1 (.node 249820 2 (.node 249818 3 .leaf .leaf) .leaf) (.node 249826 1 .leaf .leaf)) (.node 249896 3 (.node 249832 1 .leaf .leaf) (.node 249900 3 .leaf .leaf))) (.node 249914 1 (.node 249908 1 (.node 249906 1 .leaf .leaf) (.node 249912 1 .leaf .leaf)) (.node 249982 3 (.node 249978 3 .leaf .leaf) (.node 249984 2 .leaf .leaf)))))) (.node 250398 1 (.node 250224 3 (.node 250076 1 (.node 250064 3 (.node 249996 1 (.node 249994 1 (.node 249990 1 .leaf .leaf) .leaf) (.node 250060 3 .leaf .leaf)) (.node 250070 1 (.node 250066 2 .leaf .leaf) (.node 250072 1 .leaf .leaf))) (.node 250152 1 (.node 250146 3 (.node 250142 3 (.node 250078 1 .leaf .leaf) .leaf) (.node 250148 2 .leaf .leaf)) (.node 250158 1 (.node 250154 1 .leaf .leaf) (.node 250160 1 .leaf .leaf)))) (.node 250312 2 (.node 250240 1 (.node 250234 1 (.node 250230 2 (.node 250228 3 .leaf .leaf) .leaf) (.node 250236 1 .leaf .leaf)) (.node 250306 3 (.node 250242 1 .leaf .leaf) (.node 250310 3 .leaf .leaf))) (.node 250324 1 (.node 250318 1 (.node 250316 1 .leaf .leaf) (.node 250322 1 .leaf .leaf)) (.node 250392 3 (.node 250388 3 .leaf .leaf) (.node 250394 2 .leaf .leaf))))) (.node 250570 1 (.node 250486 1 (.node 250474 3 (.node 250406 1 (.node 250404 1 (.node 250400 1 .leaf .leaf) .leaf) (.node 250470 3 .leaf .leaf)) (.node 250480 1 (.node 250476 2 .leaf .leaf) (.node 250482 1 .leaf .leaf))) (.node 250558 2 (.node 250552 3 (.node 250488 1 .leaf .leaf) (.node 250556 3 .leaf .leaf)) (.node 250564 1 (.node 250562 1 .leaf .leaf) (.node 250568 1 .leaf .leaf)))) (.node 250720 3 (.node 250646 1 (.node 250640 2 (.node 250638 3 (.node 250634 3 .leaf .leaf) .leaf) (.node 250644 1 .leaf .leaf)) (.node 250652 1 (.node 250650 1 .leaf .leaf) (.node 250716 3 .leaf .leaf))) (.node 250732 1 (.node 250726 1 (.node 250722 2 .leaf .leaf) (.node 250728 1 .leaf .leaf)) (.node 250798 3 (.node 250734 1 .leaf .leaf) (.node 250802 3 .leaf .leaf))))))) (.node 255718 1 (.node 254770 1 (.node 250899 1 (.node 250886 2 (.node 250880 3 (.node 250814 1 (.node 250810 1 (.node 250808 1 .leaf .leaf) .leaf) (.node 250816 1 .leaf .leaf)) (.node 250883 3 (.node 250881 3 .leaf .leaf) (.node 250884 3 .leaf .leaf))) (.node 250893 1 (.node 250890 1 (.node 250889 2 (.node 250887 2 .leaf .leaf) .leaf) (.node 250892 1 .leaf .leaf)) (.node 250896 1 (.node 250895 1 .leaf .leaf) (.node 250898 1 .leaf .leaf)))) (.node 254676 3 (.node 254664 4 (.node 254658 3 (.node 254656 53 (.node 254652 12 .leaf .leaf) .leaf) (.node 254662 14 .leaf .leaf)) (.node 254670 2 (.node 254668 2 .leaf .leaf) (.node 254674 1 .leaf .leaf))) (.node 254734 19 (.node 254682 1 (.node 254680 1 .leaf .leaf) (.node 254686 1 .leaf .leaf)) (.node 254740 6 (.node 254738 5 .leaf .leaf) (.node 254752 1 .leaf .leaf))))) (.node 255230 1 (.node 254986 1 (.node 254902 1 (.node 254822 1 (.node 254820 2 (.node 254816 5 .leaf .leaf) .leaf) (.node 254898 1 .leaf .leaf)) (.node 254980 1 (.node 254904 1 .leaf .leaf) (.node 254984 1 .leaf .leaf))) (.node 255144 1 (.node 255066 1 (.node 255062 1 .leaf .leaf) (.node 255068 1 .leaf .leaf)) (.node 255150 1 (.node 255148 1 .leaf .leaf) (.node 255226 1 .leaf .leaf)))) (.node 255476 1 (.node 255390 1 (.node 255312 1 (.node 255308 1 (.node 255232 1 .leaf .leaf) .leaf) (.node 255314 1 .leaf .leaf)) (.node 255396 1 (.node 255394 1 .leaf .leaf) (.node 255472 1 .leaf .leaf))) (.node 255560 1 (.node 255554 1 (.node 255478 1 .leaf .leaf) (.node 255558 1 .leaf .leaf)) (.node 255640 1 (.node 255636 1 .leaf .leaf) (.node 255642 1 .leaf .leaf)))))) (.node 256626 1 (.node 256210 1 (.node 255964 1 (.node 255806 1 (.node 255800 1 (.node 255724 1 (.node 255722 1 .leaf .leaf) .leaf) (.node 255804 1 .leaf .leaf)) (.node 255886 1 (.node 255882 1 .leaf .leaf) (.node 255888 1 .leaf .leaf))) (.node 256052 1 (.node 256046 1 (.node 255970 1 (.node 255968 1 .leaf .leaf) .leaf) (.node 256050 1 .leaf .leaf)) (.node 256132 1 (.node 256128 1 .leaf .leaf) (.node 256134 1 .leaf .leaf)))) (.node 256456 1 (.node 256298 1 (.node 256292 1 (.node 256216 1 (.node 256214 1 .leaf .leaf) .leaf) (.node 256296 1 .leaf .leaf)) (.node 256378 1 (.node 256374 1 .leaf .leaf) (.node 256380 1 .leaf .leaf))) (.node 256542 1 (.node 256462 1 (.node 256460 1 .leaf .leaf) (.node 256538 1 .leaf .leaf)) (.node 256620 1 (.node 256544 1 .leaf .leaf) (.node 256624 1 .leaf .leaf))))) (.node 257116 1 (.node 256872 1 (.node 256788 1 (.node 256708 1 (.node 256706 1 (.node 256702 1 .leaf .leaf) .leaf) (.node 256784 1 .leaf .leaf)) (.node 256866 1 (.node 256790 1 .leaf .leaf) (.node 256870 1 .leaf .leaf))) (.node 257030 1 (.node 256952 1 (.node 256948 1 .leaf .leaf) (.node 256954 1 .leaf .leaf)) (.node 257036 1 (.node 257034 1 .leaf .leaf) (.node 257112 1 .leaf .leaf)))) (.node 257362 1 (.node 257276 1 (.node 257198 1 (.node 257194 1 (.node 257118 1 .leaf .leaf) .leaf) (.node 257200 1 .leaf .leaf)) (.node 257282 1 (.node 257280 1 .leaf .leaf) (.node 257358 1 .leaf .leaf))) (.node 257446 1 (.node 257440 1 (.node 257364 1 .leaf .leaf) (.node 257444 1 .leaf .leaf)) (.node 257526 1 (.node 257522 1 .leaf .leaf) (.node 257528 1 .leaf .leaf)))))))))
private def tnaf4QuintTree_R_R_L : RankBst := (.node 233988 3 tnaf4QuintTree_R_R_L_L tnaf4QuintTree_R_R_L_R)
private def tnaf4QuintTree_R_R_R_L : RankBst := (.node 261131 2 (.node 259497 1 (.node 258679 1 (.node 258355 6 (.node 258096 1 (.node 257850 1 (.node 257692 1 (.node 257686 1 (.node 257610 1 (.node 257608 1 .leaf .leaf) .leaf) (.node 257690 1 .leaf .leaf)) (.node 257772 1 (.node 257768 1 .leaf .leaf) (.node 257774 1 .leaf .leaf))) (.node 257938 1 (.node 257932 1 (.node 257856 1 (.node 257854 1 .leaf .leaf) .leaf) (.node 257936 1 .leaf .leaf)) (.node 258018 1 (.node 258014 1 .leaf .leaf) (.node 258020 1 .leaf .leaf)))) (.node 258264 1 (.node 258184 1 (.node 258178 1 (.node 258102 1 (.node 258100 1 .leaf .leaf) .leaf) (.node 258182 1 .leaf .leaf)) (.node 258261 1 (.node 258260 1 .leaf .leaf) (.node 258263 1 .leaf .leaf))) (.node 258343 8 (.node 258267 1 (.node 258266 1 .leaf .leaf) (.node 258269 1 .leaf .leaf)) (.node 258349 5 (.node 258345 5 .leaf .leaf) (.node 258351 3 .leaf .leaf))))) (.node 258507 3 (.node 258381 2 (.node 258369 2 (.node 258363 2 (.node 258361 3 (.node 258357 2 .leaf .leaf) .leaf) (.node 258367 2 .leaf .leaf)) (.node 258375 2 (.node 258373 3 .leaf .leaf) (.node 258379 2 .leaf .leaf))) (.node 258437 2 (.node 258431 2 (.node 258427 3 (.node 258425 5 .leaf .leaf) .leaf) (.node 258433 4 .leaf .leaf)) (.node 258443 2 (.node 258439 1 .leaf .leaf) (.node 258451 1 .leaf .leaf)))) (.node 258595 1 (.node 258521 3 (.node 258515 1 (.node 258513 1 (.node 258509 2 .leaf .leaf) .leaf) (.node 258519 1 .leaf .leaf)) (.node 258589 2 (.node 258525 1 .leaf .leaf) (.node 258591 2 .leaf .leaf))) (.node 258607 1 (.node 258601 1 (.node 258597 1 .leaf .leaf) (.node 258603 1 .leaf .leaf)) (.node 258673 2 (.node 258671 2 .leaf .leaf) (.node 258677 1 .leaf .leaf)))))) (.node 259089 1 (.node 258917 2 (.node 258767 1 (.node 258755 2 (.node 258689 1 (.node 258685 1 (.node 258683 1 .leaf .leaf) .leaf) (.node 258753 2 .leaf .leaf)) (.node 258761 1 (.node 258759 1 .leaf .leaf) (.node 258765 1 .leaf .leaf))) (.node 258843 1 (.node 258837 2 (.node 258835 2 (.node 258771 1 .leaf .leaf) .leaf) (.node 258841 1 .leaf .leaf)) (.node 258849 1 (.node 258847 1 .leaf .leaf) (.node 258853 1 .leaf .leaf)))) (.node 259005 1 (.node 258931 1 (.node 258925 1 (.node 258923 1 (.node 258919 2 .leaf .leaf) .leaf) (.node 258929 1 .leaf .leaf)) (.node 258999 2 (.node 258935 1 .leaf .leaf) (.node 259001 2 .leaf .leaf))) (.node 259017 1 (.node 259011 1 (.node 259007 1 .leaf .leaf) (.node 259013 1 .leaf .leaf)) (.node 259083 2 (.node 259081 2 .leaf .leaf) (.node 259087 1 .leaf .leaf))))) (.node 259263 1 (.node 259177 1 (.node 259165 2 (.node 259099 1 (.node 259095 1 (.node 259093 1 .leaf .leaf) .leaf) (.node 259163 2 .leaf .leaf)) (.node 259171 1 (.node 259169 1 .leaf .leaf) (.node 259175 1 .leaf .leaf))) (.node 259251 1 (.node 259245 2 (.node 259181 1 .leaf .leaf) (.node 259247 2 .leaf .leaf)) (.node 259257 1 (.node 259253 1 .leaf .leaf) (.node 259259 1 .leaf .leaf)))) (.node 259411 2 (.node 259339 1 (.node 259333 1 (.node 259329 2 (.node 259327 2 .leaf .leaf) .leaf) (.node 259335 1 .leaf .leaf)) (.node 259345 1 (.node 259341 1 .leaf .leaf) (.node 259409 2 .leaf .leaf))) (.node 259423 1 (.node 259417 1 (.node 259415 1 .leaf .leaf) (.node 259421 1 .leaf .leaf)) (.node 259491 2 (.node 259427 1 .leaf .leaf) (.node 259493 2 .leaf .leaf))))))) (.node 260313 2 (.node 259907 1 (.node 259673 1 (.node 259585 1 (.node 259573 2 (.node 259505 1 (.node 259503 1 (.node 259499 1 .leaf .leaf) .leaf) (.node 259509 1 .leaf .leaf)) (.node 259579 1 (.node 259575 2 .leaf .leaf) (.node 259581 1 .leaf .leaf))) (.node 259661 1 (.node 259655 2 (.node 259591 1 (.node 259587 1 .leaf .leaf) .leaf) (.node 259657 2 .leaf .leaf)) (.node 259667 1 (.node 259663 1 .leaf .leaf) (.node 259669 1 .leaf .leaf)))) (.node 259821 2 (.node 259749 1 (.node 259743 1 (.node 259739 2 (.node 259737 2 .leaf .leaf) .leaf) (.node 259745 1 .leaf .leaf)) (.node 259755 1 (.node 259751 1 .leaf .leaf) (.node 259819 2 .leaf .leaf))) (.node 259833 1 (.node 259827 1 (.node 259825 1 .leaf .leaf) (.node 259831 1 .leaf .leaf)) (.node 259901 2 (.node 259837 1 .leaf .leaf) (.node 259903 2 .leaf .leaf))))) (.node 260079 1 (.node 259995 1 (.node 259983 2 (.node 259915 1 (.node 259913 1 (.node 259909 1 .leaf .leaf) .leaf) (.node 259919 1 .leaf .leaf)) (.node 259989 1 (.node 259985 2 .leaf .leaf) (.node 259991 1 .leaf .leaf))) (.node 260067 2 (.node 260001 1 (.node 259997 1 .leaf .leaf) (.node 260065 2 .leaf .leaf)) (.node 260073 1 (.node 260071 1 .leaf .leaf) (.node 260077 1 .leaf .leaf)))) (.node 260229 2 (.node 260155 1 (.node 260149 2 (.node 260147 2 (.node 260083 1 .leaf .leaf) .leaf) (.node 260153 1 .leaf .leaf)) (.node 260161 1 (.node 260159 1 .leaf .leaf) (.node 260165 1 .leaf .leaf))) (.node 260241 1 (.node 260235 1 (.node 260231 2 .leaf .leaf) (.node 260237 1 .leaf .leaf)) (.node 260247 1 (.node 260243 1 .leaf .leaf) (.node 260311 2 .leaf .leaf)))))) (.node 260723 2 (.node 260489 1 (.node 260401 1 (.node 260329 1 (.node 260323 1 (.node 260319 1 (.node 260317 1 .leaf .leaf) .leaf) (.node 260325 1 .leaf .leaf)) (.node 260395 2 (.node 260393 2 .leaf .leaf) (.node 260399 1 .leaf .leaf))) (.node 260477 2 (.node 260411 1 (.node 260407 1 (.node 260405 1 .leaf .leaf) .leaf) (.node 260475 2 .leaf .leaf)) (.node 260483 1 (.node 260481 1 .leaf .leaf) (.node 260487 1 .leaf .leaf)))) (.node 260639 2 (.node 260565 1 (.node 260559 2 (.node 260557 2 (.node 260493 1 .leaf .leaf) .leaf) (.node 260563 1 .leaf .leaf)) (.node 260571 1 (.node 260569 1 .leaf .leaf) (.node 260575 1 .leaf .leaf))) (.node 260651 1 (.node 260645 1 (.node 260641 2 .leaf .leaf) (.node 260647 1 .leaf .leaf)) (.node 260657 1 (.node 260653 1 .leaf .leaf) (.node 260721 2 .leaf .leaf))))) (.node 260897 1 (.node 260811 1 (.node 260739 1 (.node 260733 1 (.node 260729 1 (.node 260727 1 .leaf .leaf) .leaf) (.node 260735 1 .leaf .leaf)) (.node 260805 2 (.node 260803 2 .leaf .leaf) (.node 260809 1 .leaf .leaf))) (.node 260885 2 (.node 260817 1 (.node 260815 1 .leaf .leaf) (.node 260821 1 .leaf .leaf)) (.node 260891 1 (.node 260887 2 .leaf .leaf) (.node 260893 1 .leaf .leaf)))) (.node 260985 1 (.node 260973 1 (.node 260967 2 (.node 260903 1 (.node 260899 1 .leaf .leaf) .leaf) (.node 260969 2 .leaf .leaf)) (.node 260979 1 (.node 260975 1 .leaf .leaf) (.node 260981 1 .leaf .leaf))) (.node 261057 1 (.node 261051 2 (.node 261049 2 .leaf .leaf) (.node 261055 1 .leaf .leaf)) (.node 261063 1 (.node 261061 1 .leaf .leaf) (.node 261067 1 .leaf .leaf)))))))) (.node 280509 2 (.node 261950 2 (.node 261541 2 (.node 261307 1 (.node 261219 1 (.node 261145 1 (.node 261139 1 (.node 261137 1 (.node 261133 2 .leaf .leaf) .leaf) (.node 261143 1 .leaf .leaf)) (.node 261213 2 (.node 261149 1 .leaf .leaf) (.node 261215 2 .leaf .leaf))) (.node 261295 2 (.node 261227 1 (.node 261225 1 (.node 261221 1 .leaf .leaf) .leaf) (.node 261231 1 .leaf .leaf)) (.node 261301 1 (.node 261297 2 .leaf .leaf) (.node 261303 1 .leaf .leaf)))) (.node 261395 1 (.node 261383 1 (.node 261377 2 (.node 261313 1 (.node 261309 1 .leaf .leaf) .leaf) (.node 261379 2 .leaf .leaf)) (.node 261389 1 (.node 261385 1 .leaf .leaf) (.node 261391 1 .leaf .leaf))) (.node 261467 1 (.node 261461 2 (.node 261459 2 .leaf .leaf) (.node 261465 1 .leaf .leaf)) (.node 261473 1 (.node 261471 1 .leaf .leaf) (.node 261477 1 .leaf .leaf))))) (.node 261717 1 (.node 261629 1 (.node 261555 1 (.node 261549 1 (.node 261547 1 (.node 261543 2 .leaf .leaf) .leaf) (.node 261553 1 .leaf .leaf)) (.node 261623 2 (.node 261559 1 .leaf .leaf) (.node 261625 2 .leaf .leaf))) (.node 261705 2 (.node 261637 1 (.node 261635 1 (.node 261631 1 .leaf .leaf) .leaf) (.node 261641 1 .leaf .leaf)) (.node 261711 1 (.node 261707 2 .leaf .leaf) (.node 261713 1 .leaf .leaf)))) (.node 261805 1 (.node 261793 1 (.node 261787 2 (.node 261723 1 (.node 261719 1 .leaf .leaf) .leaf) (.node 261789 2 .leaf .leaf)) (.node 261799 1 (.node 261795 1 .leaf .leaf) (.node 261801 1 .leaf .leaf))) (.node 261877 1 (.node 261871 2 (.node 261869 2 .leaf .leaf) (.node 261875 1 .leaf .leaf)) (.node 261883 1 (.node 261881 1 .leaf .leaf) (.node 261887 1 .leaf .leaf)))))) (.node 269412 9 (.node 265735 2 (.node 261963 1 (.node 261957 1 (.node 261954 2 (.node 261953 2 (.node 261951 2 .leaf .leaf) .leaf) (.node 261956 1 .leaf .leaf)) (.node 261960 1 (.node 261959 1 .leaf .leaf) (.node 261962 1 .leaf .leaf))) (.node 265723 10 (.node 261968 1 (.node 261966 1 (.node 261965 1 .leaf .leaf) .leaf) (.node 261969 1 .leaf .leaf)) (.node 265729 3 (.node 265725 4 .leaf .leaf) (.node 265731 2 .leaf .leaf)))) (.node 265807 1 (.node 265749 1 (.node 265743 1 (.node 265741 2 (.node 265737 1 .leaf .leaf) .leaf) (.node 265747 1 .leaf .leaf)) (.node 265761 2 (.node 265759 1 .leaf .leaf) (.node 265805 4 .leaf .leaf))) (.node 265823 1 (.node 265813 2 (.node 265811 2 .leaf .leaf) (.node 265817 1 .leaf .leaf)) (.node 265841 1 (.node 265829 2 .leaf .leaf) (.node 265887 2 .leaf .leaf))))) (.node 276798 1 (.node 269494 3 (.node 269430 1 (.node 269422 3 (.node 269418 2 (.node 269416 3 .leaf .leaf) .leaf) (.node 269424 2 .leaf .leaf)) (.node 269442 1 (.node 269440 3 .leaf .leaf) (.node 269446 2 .leaf .leaf))) (.node 269530 1 (.node 269506 1 (.node 269500 1 .leaf .leaf) (.node 269512 1 .leaf .leaf)) (.node 276792 5 (.node 269576 2 .leaf .leaf) (.node 276796 2 .leaf .leaf)))) (.node 280485 3 (.node 276880 1 (.node 276826 2 (.node 276808 1 (.node 276804 1 .leaf .leaf) .leaf) (.node 276874 2 .leaf .leaf)) (.node 276910 1 (.node 276892 1 .leaf .leaf) (.node 280483 17 .leaf .leaf))) (.node 280497 3 (.node 280491 3 (.node 280489 3 .leaf .leaf) (.node 280495 2 .leaf .leaf)) (.node 280503 2 (.node 280501 3 .leaf .leaf) (.node 280507 1 .leaf .leaf))))))) (.node 281303 1 (.node 280895 1 (.node 280661 1 (.node 280577 2 (.node 280565 2 (.node 280519 1 (.node 280515 1 (.node 280513 1 .leaf .leaf) .leaf) (.node 280521 2 .leaf .leaf)) (.node 280571 1 (.node 280567 2 .leaf .leaf) (.node 280573 3 .leaf .leaf))) (.node 280649 1 (.node 280589 1 (.node 280583 1 (.node 280579 1 .leaf .leaf) .leaf) (.node 280647 2 .leaf .leaf)) (.node 280655 1 (.node 280653 1 .leaf .leaf) (.node 280659 2 .leaf .leaf)))) (.node 280811 1 (.node 280737 1 (.node 280731 1 (.node 280729 1 (.node 280665 1 .leaf .leaf) .leaf) (.node 280735 3 .leaf .leaf)) (.node 280743 1 (.node 280741 1 .leaf .leaf) (.node 280747 1 .leaf .leaf))) (.node 280823 1 (.node 280817 1 (.node 280813 1 .leaf .leaf) (.node 280819 1 .leaf .leaf)) (.node 280829 1 (.node 280825 1 .leaf .leaf) (.node 280893 1 .leaf .leaf))))) (.node 281069 1 (.node 280983 1 (.node 280911 1 (.node 280905 1 (.node 280901 1 (.node 280899 1 .leaf .leaf) .leaf) (.node 280907 1 .leaf .leaf)) (.node 280977 1 (.node 280975 1 .leaf .leaf) (.node 280981 1 .leaf .leaf))) (.node 281057 1 (.node 280989 1 (.node 280987 1 .leaf .leaf) (.node 280993 1 .leaf .leaf)) (.node 281063 1 (.node 281059 1 .leaf .leaf) (.node 281065 1 .leaf .leaf)))) (.node 281157 1 (.node 281145 1 (.node 281139 1 (.node 281075 1 (.node 281071 1 .leaf .leaf) .leaf) (.node 281141 1 .leaf .leaf)) (.node 281151 1 (.node 281147 1 .leaf .leaf) (.node 281153 1 .leaf .leaf))) (.node 281229 1 (.node 281223 1 (.node 281221 1 .leaf .leaf) (.node 281227 1 .leaf .leaf)) (.node 281235 1 (.node 281233 1 .leaf .leaf) (.node 281239 1 .leaf .leaf)))))) (.node 281713 1 (.node 281479 1 (.node 281391 1 (.node 281317 1 (.node 281311 1 (.node 281309 1 (.node 281305 1 .leaf .leaf) .leaf) (.node 281315 1 .leaf .leaf)) (.node 281385 1 (.node 281321 1 .leaf .leaf) (.node 281387 1 .leaf .leaf))) (.node 281467 1 (.node 281399 1 (.node 281397 1 (.node 281393 1 .leaf .leaf) .leaf) (.node 281403 1 .leaf .leaf)) (.node 281473 1 (.node 281469 1 .leaf .leaf) (.node 281475 1 .leaf .leaf)))) (.node 281567 1 (.node 281555 1 (.node 281549 1 (.node 281485 1 (.node 281481 1 .leaf .leaf) .leaf) (.node 281551 1 .leaf .leaf)) (.node 281561 1 (.node 281557 1 .leaf .leaf) (.node 281563 1 .leaf .leaf))) (.node 281639 1 (.node 281633 1 (.node 281631 1 .leaf .leaf) (.node 281637 1 .leaf .leaf)) (.node 281645 1 (.node 281643 1 .leaf .leaf) (.node 281649 1 .leaf .leaf))))) (.node 281885 1 (.node 281801 1 (.node 281727 1 (.node 281721 1 (.node 281719 1 (.node 281715 1 .leaf .leaf) .leaf) (.node 281725 1 .leaf .leaf)) (.node 281795 1 (.node 281731 1 .leaf .leaf) (.node 281797 1 .leaf .leaf))) (.node 281813 1 (.node 281807 1 (.node 281803 1 .leaf .leaf) (.node 281809 1 .leaf .leaf)) (.node 281879 1 (.node 281877 1 .leaf .leaf) (.node 281883 1 .leaf .leaf)))) (.node 281973 1 (.node 281961 1 (.node 281895 1 (.node 281891 1 (.node 281889 1 .leaf .leaf) .leaf) (.node 281959 1 .leaf .leaf)) (.node 281967 1 (.node 281965 1 .leaf .leaf) (.node 281971 1 .leaf .leaf))) (.node 282047 1 (.node 282041 1 (.node 281977 1 .leaf .leaf) (.node 282043 1 .leaf .leaf)) (.node 282053 1 (.node 282049 1 .leaf .leaf) (.node 282055 1 .leaf .leaf)))))))))
private def tnaf4QuintTree_R_R_R_R : RankBst := (.node 292300 1 (.node 283695 1 (.node 282879 1 (.node 282469 1 (.node 282295 1 (.node 282207 1 (.node 282135 1 (.node 282129 1 (.node 282125 1 (.node 282123 1 .leaf .leaf) .leaf) (.node 282131 1 .leaf .leaf)) (.node 282141 1 (.node 282137 1 .leaf .leaf) (.node 282205 1 .leaf .leaf))) (.node 282223 1 (.node 282217 1 (.node 282213 1 (.node 282211 1 .leaf .leaf) .leaf) (.node 282219 1 .leaf .leaf)) (.node 282289 1 (.node 282287 1 .leaf .leaf) (.node 282293 1 .leaf .leaf)))) (.node 282383 1 (.node 282371 1 (.node 282305 1 (.node 282301 1 (.node 282299 1 .leaf .leaf) .leaf) (.node 282369 1 .leaf .leaf)) (.node 282377 1 (.node 282375 1 .leaf .leaf) (.node 282381 1 .leaf .leaf))) (.node 282457 1 (.node 282451 1 (.node 282387 1 .leaf .leaf) (.node 282453 1 .leaf .leaf)) (.node 282463 1 (.node 282459 1 .leaf .leaf) (.node 282465 1 .leaf .leaf))))) (.node 282705 1 (.node 282617 1 (.node 282545 1 (.node 282539 1 (.node 282535 1 (.node 282533 1 .leaf .leaf) .leaf) (.node 282541 1 .leaf .leaf)) (.node 282551 1 (.node 282547 1 .leaf .leaf) (.node 282615 1 .leaf .leaf))) (.node 282633 1 (.node 282627 1 (.node 282623 1 (.node 282621 1 .leaf .leaf) .leaf) (.node 282629 1 .leaf .leaf)) (.node 282699 1 (.node 282697 1 .leaf .leaf) (.node 282703 1 .leaf .leaf)))) (.node 282793 1 (.node 282781 1 (.node 282715 1 (.node 282711 1 (.node 282709 1 .leaf .leaf) .leaf) (.node 282779 1 .leaf .leaf)) (.node 282787 1 (.node 282785 1 .leaf .leaf) (.node 282791 1 .leaf .leaf))) (.node 282867 1 (.node 282861 1 (.node 282797 1 .leaf .leaf) (.node 282863 1 .leaf .leaf)) (.node 282873 1 (.node 282869 1 .leaf .leaf) (.node 282875 1 .leaf .leaf)))))) (.node 283289 1 (.node 283115 1 (.node 283027 1 (.node 282955 1 (.node 282949 1 (.node 282945 1 (.node 282943 1 .leaf .leaf) .leaf) (.node 282951 1 .leaf .leaf)) (.node 282961 1 (.node 282957 1 .leaf .leaf) (.node 283025 1 .leaf .leaf))) (.node 283043 1 (.node 283037 1 (.node 283033 1 (.node 283031 1 .leaf .leaf) .leaf) (.node 283039 1 .leaf .leaf)) (.node 283109 1 (.node 283107 1 .leaf .leaf) (.node 283113 1 .leaf .leaf)))) (.node 283203 1 (.node 283191 1 (.node 283125 1 (.node 283121 1 (.node 283119 1 .leaf .leaf) .leaf) (.node 283189 1 .leaf .leaf)) (.node 283197 1 (.node 283195 1 .leaf .leaf) (.node 283201 1 .leaf .leaf))) (.node 283277 1 (.node 283271 1 (.node 283207 1 .leaf .leaf) (.node 283273 1 .leaf .leaf)) (.node 283283 1 (.node 283279 1 .leaf .leaf) (.node 283285 1 .leaf .leaf))))) (.node 283523 1 (.node 283437 1 (.node 283365 1 (.node 283359 1 (.node 283355 1 (.node 283353 1 .leaf .leaf) .leaf) (.node 283361 1 .leaf .leaf)) (.node 283371 1 (.node 283367 1 .leaf .leaf) (.node 283435 1 .leaf .leaf))) (.node 283449 1 (.node 283443 1 (.node 283441 1 .leaf .leaf) (.node 283447 1 .leaf .leaf)) (.node 283517 1 (.node 283453 1 .leaf .leaf) (.node 283519 1 .leaf .leaf)))) (.node 283611 1 (.node 283599 1 (.node 283531 1 (.node 283529 1 (.node 283525 1 .leaf .leaf) .leaf) (.node 283535 1 .leaf .leaf)) (.node 283605 1 (.node 283601 1 .leaf .leaf) (.node 283607 1 .leaf .leaf))) (.node 283683 1 (.node 283617 1 (.node 283613 1 .leaf .leaf) (.node 283681 1 .leaf .leaf)) (.node 283689 1 (.node 283687 1 .leaf .leaf) (.node 283693 1 .leaf .leaf))))))) (.node 291564 7 (.node 284097 1 (.node 283933 1 (.node 283845 1 (.node 283771 1 (.node 283765 1 (.node 283763 1 (.node 283699 1 .leaf .leaf) .leaf) (.node 283769 1 .leaf .leaf)) (.node 283777 1 (.node 283775 1 .leaf .leaf) (.node 283781 1 .leaf .leaf))) (.node 283859 1 (.node 283853 1 (.node 283851 1 (.node 283847 1 .leaf .leaf) .leaf) (.node 283857 1 .leaf .leaf)) (.node 283927 1 (.node 283863 1 .leaf .leaf) (.node 283929 1 .leaf .leaf)))) (.node 284021 1 (.node 284009 1 (.node 283941 1 (.node 283939 1 (.node 283935 1 .leaf .leaf) .leaf) (.node 283945 1 .leaf .leaf)) (.node 284015 1 (.node 284011 1 .leaf .leaf) (.node 284017 1 .leaf .leaf))) (.node 284091 1 (.node 284027 1 (.node 284023 1 .leaf .leaf) (.node 284090 1 .leaf .leaf)) (.node 284094 1 (.node 284093 1 .leaf .leaf) (.node 284096 1 .leaf .leaf))))) (.node 287887 1 (.node 287863 7 (.node 284105 1 (.node 284102 1 (.node 284100 1 (.node 284099 1 .leaf .leaf) .leaf) (.node 284103 1 .leaf .leaf)) (.node 284108 1 (.node 284106 1 .leaf .leaf) (.node 284109 1 .leaf .leaf))) (.node 287875 8 (.node 287869 8 (.node 287865 18 .leaf .leaf) (.node 287871 4 .leaf .leaf)) (.node 287881 4 (.node 287877 20 .leaf .leaf) (.node 287883 6 .leaf .leaf)))) (.node 287963 1 (.node 287947 4 (.node 287901 3 (.node 287899 1 (.node 287889 5 .leaf .leaf) .leaf) (.node 287945 6 .leaf .leaf)) (.node 287953 2 (.node 287951 1 .leaf .leaf) (.node 287957 2 .leaf .leaf))) (.node 291552 18 (.node 287981 1 (.node 287969 1 .leaf .leaf) (.node 288027 4 .leaf .leaf)) (.node 291558 11 (.node 291556 11 .leaf .leaf) (.node 291562 4 .leaf .leaf)))))) (.node 291892 1 (.node 291720 2 (.node 291634 15 (.node 291580 2 (.node 291574 2 (.node 291570 2 (.node 291568 1 .leaf .leaf) .leaf) (.node 291576 1 .leaf .leaf)) (.node 291586 2 (.node 291582 1 .leaf .leaf) (.node 291588 1 .leaf .leaf))) (.node 291650 1 (.node 291644 1 (.node 291640 7 (.node 291638 1 .leaf .leaf) .leaf) (.node 291646 1 .leaf .leaf)) (.node 291670 2 (.node 291652 2 .leaf .leaf) (.node 291716 5 .leaf .leaf)))) (.node 291808 1 (.node 291734 1 (.node 291728 1 (.node 291726 1 (.node 291722 1 .leaf .leaf) .leaf) (.node 291732 1 .leaf .leaf)) (.node 291802 1 (.node 291798 1 .leaf .leaf) (.node 291804 1 .leaf .leaf))) (.node 291880 1 (.node 291814 1 (.node 291810 1 .leaf .leaf) (.node 291816 1 .leaf .leaf)) (.node 291886 1 (.node 291884 1 .leaf .leaf) (.node 291890 1 .leaf .leaf))))) (.node 292126 1 (.node 291980 1 (.node 291968 1 (.node 291962 1 (.node 291898 1 (.node 291896 1 .leaf .leaf) .leaf) (.node 291966 1 .leaf .leaf)) (.node 291974 1 (.node 291972 1 .leaf .leaf) (.node 291978 1 .leaf .leaf))) (.node 292054 1 (.node 292048 1 (.node 292044 1 .leaf .leaf) (.node 292050 1 .leaf .leaf)) (.node 292060 1 (.node 292056 1 .leaf .leaf) (.node 292062 1 .leaf .leaf)))) (.node 292214 1 (.node 292142 1 (.node 292136 1 (.node 292132 1 (.node 292130 1 .leaf .leaf) .leaf) (.node 292138 1 .leaf .leaf)) (.node 292208 1 (.node 292144 1 .leaf .leaf) (.node 292212 1 .leaf .leaf))) (.node 292226 1 (.node 292220 1 (.node 292218 1 .leaf .leaf) (.node 292224 1 .leaf .leaf)) (.node 292294 1 (.node 292290 1 .leaf .leaf) (.node 292296 1 .leaf .leaf)))))))) (.node 293934 1 (.node 293116 1 (.node 292710 1 (.node 292536 1 (.node 292388 1 (.node 292376 1 (.node 292308 1 (.node 292306 1 (.node 292302 1 .leaf .leaf) .leaf) (.node 292372 1 .leaf .leaf)) (.node 292382 1 (.node 292378 1 .leaf .leaf) (.node 292384 1 .leaf .leaf))) (.node 292464 1 (.node 292458 1 (.node 292454 1 (.node 292390 1 .leaf .leaf) .leaf) (.node 292460 1 .leaf .leaf)) (.node 292470 1 (.node 292466 1 .leaf .leaf) (.node 292472 1 .leaf .leaf)))) (.node 292624 1 (.node 292552 1 (.node 292546 1 (.node 292542 1 (.node 292540 1 .leaf .leaf) .leaf) (.node 292548 1 .leaf .leaf)) (.node 292618 1 (.node 292554 1 .leaf .leaf) (.node 292622 1 .leaf .leaf))) (.node 292636 1 (.node 292630 1 (.node 292628 1 .leaf .leaf) (.node 292634 1 .leaf .leaf)) (.node 292704 1 (.node 292700 1 .leaf .leaf) (.node 292706 1 .leaf .leaf))))) (.node 292882 1 (.node 292798 1 (.node 292786 1 (.node 292718 1 (.node 292716 1 (.node 292712 1 .leaf .leaf) .leaf) (.node 292782 1 .leaf .leaf)) (.node 292792 1 (.node 292788 1 .leaf .leaf) (.node 292794 1 .leaf .leaf))) (.node 292870 1 (.node 292864 1 (.node 292800 1 .leaf .leaf) (.node 292868 1 .leaf .leaf)) (.node 292876 1 (.node 292874 1 .leaf .leaf) (.node 292880 1 .leaf .leaf)))) (.node 293032 1 (.node 292958 1 (.node 292952 1 (.node 292950 1 (.node 292946 1 .leaf .leaf) .leaf) (.node 292956 1 .leaf .leaf)) (.node 292964 1 (.node 292962 1 .leaf .leaf) (.node 293028 1 .leaf .leaf))) (.node 293044 1 (.node 293038 1 (.node 293034 1 .leaf .leaf) (.node 293040 1 .leaf .leaf)) (.node 293110 1 (.node 293046 1 .leaf .leaf) (.node 293114 1 .leaf .leaf)))))) (.node 293526 1 (.node 293292 1 (.node 293204 1 (.node 293192 1 (.node 293126 1 (.node 293122 1 (.node 293120 1 .leaf .leaf) .leaf) (.node 293128 1 .leaf .leaf)) (.node 293198 1 (.node 293196 1 .leaf .leaf) (.node 293202 1 .leaf .leaf))) (.node 293280 1 (.node 293274 1 (.node 293210 1 (.node 293208 1 .leaf .leaf) .leaf) (.node 293278 1 .leaf .leaf)) (.node 293286 1 (.node 293284 1 .leaf .leaf) (.node 293290 1 .leaf .leaf)))) (.node 293442 1 (.node 293368 1 (.node 293362 1 (.node 293360 1 (.node 293356 1 .leaf .leaf) .leaf) (.node 293366 1 .leaf .leaf)) (.node 293374 1 (.node 293372 1 .leaf .leaf) (.node 293438 1 .leaf .leaf))) (.node 293454 1 (.node 293448 1 (.node 293444 1 .leaf .leaf) (.node 293450 1 .leaf .leaf)) (.node 293520 1 (.node 293456 1 .leaf .leaf) (.node 293524 1 .leaf .leaf))))) (.node 293700 1 (.node 293614 1 (.node 293602 1 (.node 293536 1 (.node 293532 1 (.node 293530 1 .leaf .leaf) .leaf) (.node 293538 1 .leaf .leaf)) (.node 293608 1 (.node 293606 1 .leaf .leaf) (.node 293612 1 .leaf .leaf))) (.node 293688 1 (.node 293620 1 (.node 293618 1 .leaf .leaf) (.node 293684 1 .leaf .leaf)) (.node 293694 1 (.node 293690 1 .leaf .leaf) (.node 293696 1 .leaf .leaf)))) (.node 293848 1 (.node 293776 1 (.node 293770 1 (.node 293766 1 (.node 293702 1 .leaf .leaf) .leaf) (.node 293772 1 .leaf .leaf)) (.node 293782 1 (.node 293778 1 .leaf .leaf) (.node 293784 1 .leaf .leaf))) (.node 293860 1 (.node 293854 1 (.node 293852 1 .leaf .leaf) (.node 293858 1 .leaf .leaf)) (.node 293866 1 (.node 293864 1 .leaf .leaf) (.node 293930 1 .leaf .leaf))))))) (.node 294750 1 (.node 294344 1 (.node 294110 1 (.node 294022 1 (.node 293948 1 (.node 293942 1 (.node 293940 1 (.node 293936 1 .leaf .leaf) .leaf) (.node 293946 1 .leaf .leaf)) (.node 294016 1 (.node 294012 1 .leaf .leaf) (.node 294018 1 .leaf .leaf))) (.node 294098 1 (.node 294030 1 (.node 294028 1 (.node 294024 1 .leaf .leaf) .leaf) (.node 294094 1 .leaf .leaf)) (.node 294104 1 (.node 294100 1 .leaf .leaf) (.node 294106 1 .leaf .leaf)))) (.node 294258 1 (.node 294186 1 (.node 294180 1 (.node 294176 1 (.node 294112 1 .leaf .leaf) .leaf) (.node 294182 1 .leaf .leaf)) (.node 294192 1 (.node 294188 1 .leaf .leaf) (.node 294194 1 .leaf .leaf))) (.node 294270 1 (.node 294264 1 (.node 294262 1 .leaf .leaf) (.node 294268 1 .leaf .leaf)) (.node 294276 1 (.node 294274 1 .leaf .leaf) (.node 294340 1 .leaf .leaf))))) (.node 294516 1 (.node 294432 1 (.node 294358 1 (.node 294352 1 (.node 294350 1 (.node 294346 1 .leaf .leaf) .leaf) (.node 294356 1 .leaf .leaf)) (.node 294426 1 (.node 294422 1 .leaf .leaf) (.node 294428 1 .leaf .leaf))) (.node 294504 1 (.node 294438 1 (.node 294434 1 .leaf .leaf) (.node 294440 1 .leaf .leaf)) (.node 294510 1 (.node 294508 1 .leaf .leaf) (.node 294514 1 .leaf .leaf)))) (.node 294604 1 (.node 294592 1 (.node 294586 1 (.node 294522 1 (.node 294520 1 .leaf .leaf) .leaf) (.node 294590 1 .leaf .leaf)) (.node 294598 1 (.node 294596 1 .leaf .leaf) (.node 294602 1 .leaf .leaf))) (.node 294678 1 (.node 294672 1 (.node 294668 1 .leaf .leaf) (.node 294674 1 .leaf .leaf)) (.node 294684 1 (.node 294680 1 .leaf .leaf) (.node 294686 1 .leaf .leaf)))))) (.node 295160 1 (.node 294926 1 (.node 294838 1 (.node 294766 1 (.node 294760 1 (.node 294756 1 (.node 294754 1 .leaf .leaf) .leaf) (.node 294762 1 .leaf .leaf)) (.node 294832 1 (.node 294768 1 .leaf .leaf) (.node 294836 1 .leaf .leaf))) (.node 294914 1 (.node 294848 1 (.node 294844 1 (.node 294842 1 .leaf .leaf) .leaf) (.node 294850 1 .leaf .leaf)) (.node 294920 1 (.node 294918 1 .leaf .leaf) (.node 294924 1 .leaf .leaf)))) (.node 295014 1 (.node 295002 1 (.node 294996 1 (.node 294932 1 (.node 294930 1 .leaf .leaf) .leaf) (.node 295000 1 .leaf .leaf)) (.node 295008 1 (.node 295006 1 .leaf .leaf) (.node 295012 1 .leaf .leaf))) (.node 295088 1 (.node 295082 1 (.node 295078 1 .leaf .leaf) (.node 295084 1 .leaf .leaf)) (.node 295094 1 (.node 295090 1 .leaf .leaf) (.node 295096 1 .leaf .leaf))))) (.node 298942 14 (.node 295173 1 (.node 295167 1 (.node 295164 1 (.node 295163 1 (.node 295161 1 .leaf .leaf) .leaf) (.node 295166 1 .leaf .leaf)) (.node 295170 1 (.node 295169 1 .leaf .leaf) (.node 295172 1 .leaf .leaf))) (.node 295179 1 (.node 295176 1 (.node 295175 1 .leaf .leaf) (.node 295178 1 .leaf .leaf)) (.node 298936 36 (.node 298932 26 .leaf .leaf) (.node 298938 6 .leaf .leaf)))) (.node 299018 5 (.node 298956 7 (.node 298950 17 (.node 298948 6 (.node 298944 14 .leaf .leaf) .leaf) (.node 298954 8 .leaf .leaf)) (.node 298962 6 (.node 298960 4 .leaf .leaf) (.node 299014 40 .leaf .leaf))) (.node 299036 1 (.node 299024 3 (.node 299020 9 .leaf .leaf) (.node 299030 1 .leaf .leaf)) (.node 299096 5 (.node 299042 2 .leaf .leaf) (.node 299178 3 .leaf .leaf)))))))))
private def tnaf4QuintTree_R_R_R : RankBst := (.node 282059 1 tnaf4QuintTree_R_R_R_L tnaf4QuintTree_R_R_R_R)
private def tnaf4QuintTree_R_R : RankBst := (.node 257604 1 tnaf4QuintTree_R_R_L tnaf4QuintTree_R_R_R)
private def tnaf4QuintTree_R : RankBst := (.node 221853 1 tnaf4QuintTree_R_L tnaf4QuintTree_R_R)
private def tnaf4QuintTree : RankBst := (.node 156177 1 tnaf4QuintTree_L tnaf4QuintTree_R)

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

private theorem tnaf4_quint_max_ok : tnaf4QuintTree.maxLe 59 = true := by exact rfl

-- 54 individual parallel `d₀` slices (one per 3-coprime digit in `[-40..40]`, dispatched in parallel!)
private theorem tnaf4_row_m1 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 40 true 1 = true := by exact rfl
private theorem tnaf4_row_p1 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 42 false 1 = true := by exact rfl
private theorem tnaf4_row_m2 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 39 true 2 = true := by exact rfl
private theorem tnaf4_row_p2 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 43 false 2 = true := by exact rfl
private theorem tnaf4_row_m4 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 37 true 4 = true := by exact rfl
private theorem tnaf4_row_p4 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 45 false 4 = true := by exact rfl
private theorem tnaf4_row_m5 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 36 true 5 = true := by exact rfl
private theorem tnaf4_row_p5 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 46 false 5 = true := by exact rfl
private theorem tnaf4_row_m7 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 34 true 7 = true := by exact rfl
private theorem tnaf4_row_p7 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 48 false 7 = true := by exact rfl
private theorem tnaf4_row_m8 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 33 true 8 = true := by exact rfl
private theorem tnaf4_row_p8 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 49 false 8 = true := by exact rfl
private theorem tnaf4_row_m10 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 31 true 10 = true := by exact rfl
private theorem tnaf4_row_p10 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 51 false 10 = true := by exact rfl
private theorem tnaf4_row_m11 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 30 true 11 = true := by exact rfl
private theorem tnaf4_row_p11 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 52 false 11 = true := by exact rfl
private theorem tnaf4_row_m13 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 28 true 13 = true := by exact rfl
private theorem tnaf4_row_p13 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 54 false 13 = true := by exact rfl
private theorem tnaf4_row_m14 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 27 true 14 = true := by exact rfl
private theorem tnaf4_row_p14 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 55 false 14 = true := by exact rfl
private theorem tnaf4_row_m16 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 25 true 16 = true := by exact rfl
private theorem tnaf4_row_p16 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 57 false 16 = true := by exact rfl
private theorem tnaf4_row_m17 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 24 true 17 = true := by exact rfl
private theorem tnaf4_row_p17 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 58 false 17 = true := by exact rfl
private theorem tnaf4_row_m19 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 22 true 19 = true := by exact rfl
private theorem tnaf4_row_p19 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 60 false 19 = true := by exact rfl
private theorem tnaf4_row_m20 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 21 true 20 = true := by exact rfl
private theorem tnaf4_row_p20 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 61 false 20 = true := by exact rfl
private theorem tnaf4_row_m22 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 19 true 22 = true := by exact rfl
private theorem tnaf4_row_p22 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 63 false 22 = true := by exact rfl
private theorem tnaf4_row_m23 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 18 true 23 = true := by exact rfl
private theorem tnaf4_row_p23 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 64 false 23 = true := by exact rfl
private theorem tnaf4_row_m25 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 16 true 25 = true := by exact rfl
private theorem tnaf4_row_p25 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 66 false 25 = true := by exact rfl
private theorem tnaf4_row_m26 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 15 true 26 = true := by exact rfl
private theorem tnaf4_row_p26 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 67 false 26 = true := by exact rfl
private theorem tnaf4_row_m28 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 13 true 28 = true := by exact rfl
private theorem tnaf4_row_p28 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 69 false 28 = true := by exact rfl
private theorem tnaf4_row_m29 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 12 true 29 = true := by exact rfl
private theorem tnaf4_row_p29 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 70 false 29 = true := by exact rfl
private theorem tnaf4_row_m31 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 10 true 31 = true := by exact rfl
private theorem tnaf4_row_p31 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 72 false 31 = true := by exact rfl
private theorem tnaf4_row_m32 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 9 true 32 = true := by exact rfl
private theorem tnaf4_row_p32 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 73 false 32 = true := by exact rfl
private theorem tnaf4_row_m34 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 7 true 34 = true := by exact rfl
private theorem tnaf4_row_p34 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 75 false 34 = true := by exact rfl
private theorem tnaf4_row_m35 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 6 true 35 = true := by exact rfl
private theorem tnaf4_row_p35 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 76 false 35 = true := by exact rfl
private theorem tnaf4_row_m37 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 4 true 37 = true := by exact rfl
private theorem tnaf4_row_p37 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 78 false 37 = true := by exact rfl
private theorem tnaf4_row_m38 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 3 true 38 = true := by exact rfl
private theorem tnaf4_row_p38 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 79 false 38 = true := by exact rfl
private theorem tnaf4_row_m40 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 1 true 40 = true := by exact rfl
private theorem tnaf4_row_p40 : checkTnafTwoRowNat 4 48 64 tnaf4QuintTree 81 false 40 = true := by exact rfl

private theorem tnaf4_quint_rows_ok :
    tCheckCop3Dig 4 (checkTnafTwoRowNat 4 48 64 tnaf4QuintTree) = true := by
  unfold tCheckCop3Dig; dsimp only
  refine checkRange_of_forall fun k hlo hhi => ?_
  match k with
  | 0 => omega
  | 1 => simp [tnaf4_row_m1, tnaf4_row_p1]
  | 2 => simp [tnaf4_row_m2, tnaf4_row_p2]
  | 3 => rfl
  | 4 => simp [tnaf4_row_m4, tnaf4_row_p4]
  | 5 => simp [tnaf4_row_m5, tnaf4_row_p5]
  | 6 => rfl
  | 7 => simp [tnaf4_row_m7, tnaf4_row_p7]
  | 8 => simp [tnaf4_row_m8, tnaf4_row_p8]
  | 9 => rfl
  | 10 => simp [tnaf4_row_m10, tnaf4_row_p10]
  | 11 => simp [tnaf4_row_m11, tnaf4_row_p11]
  | 12 => rfl
  | 13 => simp [tnaf4_row_m13, tnaf4_row_p13]
  | 14 => simp [tnaf4_row_m14, tnaf4_row_p14]
  | 15 => rfl
  | 16 => simp [tnaf4_row_m16, tnaf4_row_p16]
  | 17 => simp [tnaf4_row_m17, tnaf4_row_p17]
  | 18 => rfl
  | 19 => simp [tnaf4_row_m19, tnaf4_row_p19]
  | 20 => simp [tnaf4_row_m20, tnaf4_row_p20]
  | 21 => rfl
  | 22 => simp [tnaf4_row_m22, tnaf4_row_p22]
  | 23 => simp [tnaf4_row_m23, tnaf4_row_p23]
  | 24 => rfl
  | 25 => simp [tnaf4_row_m25, tnaf4_row_p25]
  | 26 => simp [tnaf4_row_m26, tnaf4_row_p26]
  | 27 => rfl
  | 28 => simp [tnaf4_row_m28, tnaf4_row_p28]
  | 29 => simp [tnaf4_row_m29, tnaf4_row_p29]
  | 30 => rfl
  | 31 => simp [tnaf4_row_m31, tnaf4_row_p31]
  | 32 => simp [tnaf4_row_m32, tnaf4_row_p32]
  | 33 => rfl
  | 34 => simp [tnaf4_row_m34, tnaf4_row_p34]
  | 35 => simp [tnaf4_row_m35, tnaf4_row_p35]
  | 36 => rfl
  | 37 => simp [tnaf4_row_m37, tnaf4_row_p37]
  | 38 => simp [tnaf4_row_m38, tnaf4_row_p38]
  | 39 => rfl
  | 40 => simp [tnaf4_row_m40, tnaf4_row_p40]
  | _ + 41 => omega

/-- **64-Bit Quintillion-Drop (`v ≤ 64`, `2^64 > 1.844 × 10^{19}`) `3`-Coprime `tNAF_4 W ≤ 2` Global Escape (`≤ 60` steps!)**. -/
theorem tnaf4_quint64_cop3_global_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) (h3 : x % 3 ≠ 0) :
    ∃ i ≤ 60,
      syracuseIter i x = 1 ∨
      3 ≤ tnafWeight 4 (syracuseIter i x : ℤ) ∨
      65 ≤ syracuseVal (syracuseIter i x) :=
  tnaf_bwd_escape_of_step_cop3 (w := 4) (C := 48) (W := 2) (Vmax := 64) (M := 59)
    (by decide) (by decide) tnaf4_quint_max_ok
    (checkTnafTwoNat_sound (by decide) (by decide) (by decide) tnaf4_quint_rows_ok) hodd hgt h3

/-- **64-Bit Quintillion-Drop (`v ≤ 64`, `2^64 > 1.844 × 10^{19}`) All-Odd `tNAF_4 W ≤ 2` Global Escape (`≤ 61` steps!)**. -/
theorem tnaf4_quint64_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 61,
      syracuseIter i x = 1 ∨
      3 ≤ tnafWeight 4 (syracuseIter i x : ℤ) ∨
      65 ≤ syracuseVal (syracuseIter i x) :=
  tnaf_bwd_escape_of_step (w := 4) (C := 48) (W := 2) (Vmax := 64) (M := 59)
    (by decide) (by decide) tnaf4_quint_max_ok
    (checkTnafTwoNat_sound (by decide) (by decide) (by decide) tnaf4_quint_rows_ok) hodd hgt

/-- **64-Bit Quintillion-Drop ALL-`K` Nontrivial Cycle Rigidity (`∀ K ≥ 1`, ZERO Baker/Sieves/PNT!)**:
EVERY nontrivial `3x + 1` cycle MUST either attain `tnafWeight 4 ≥ 3` OR take a `65`-bit drop
`syracuseVal ≥ 65` (`2^{v_j} ≥ 2^{65} > 3.689 × 10^{19}`!)! -/
theorem tnaf4_quint64_all_K_cycle_rigidity {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    (∃ j < K, 3 ≤ tnafWeight 4 (syracuseIter j n₀ : ℤ)) ∨
    (∃ j < K, 65 ≤ syracuseVal (syracuseIter j n₀)) :=
  all_K_cycle_of_tnaf_bwd_escape (w := 4) (W := 2) (Vmax := 64) (M := 59)
    (fun _ h1 h2 => tnaf4_quint64_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

-- === Quad-Witness Exact Attained Minimax Orbits (ALL FOUR HITTING `1` WITH `v_j ≤ 6`!) ===

private def checkT4StayHitOne : ℕ → ℕ → Bool
  | 0, x => decide (x = 1)
  | k + 1, x =>
    decide (1 < x) && decide (tnafWeightNatAux 40 81 x x ≤ 2) &&
    decide (syracuseVal x ≤ 6) && checkT4StayHitOne k (syracuseStep x)

private theorem checkT4StayHitOne_sound :
    ∀ (k x : ℕ), checkT4StayHitOne k x = true →
      syracuseIter k x = 1 ∧
      ∀ i < k, 1 < syracuseIter i x ∧ tnafWeight 4 (syracuseIter i x : ℤ) ≤ 2 ∧
        syracuseVal (syracuseIter i x) ≤ 6 := by
  intro k; induction k with
  | zero =>
    intro x h
    simp only [checkT4StayHitOne, decide_eq_true_eq] at h
    exact ⟨h, fun i hi => by omega⟩
  | succ k ih =>
    intro x h
    simp only [checkT4StayHitOne, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := ih (syracuseStep x) h.2
    have hstep_eq : ∀ j, syracuseIter (j + 1) x = syracuseIter j (syracuseStep x) := fun j => by
      rw [syracuseIter_add j 1 x]; rfl
    refine ⟨by rw [hstep_eq k]; exact h1, ?_⟩
    intro i hi
    cases i with
    | zero =>
      have hweq := tnafWeightNatAux_eq 4 x x
      exact ⟨h.1.1.1, by change tnafWeightAux 4 x (x : ℤ) ≤ 2; rw [← hweq]; exact h.1.1.2, h.1.2⟩
    | succ j =>
      rw [hstep_eq j]; exact h2 j (by omega)

private theorem tnaf4_stay_1607_ok : checkT4StayHitOne 60 1607 = true := by exact rfl
private theorem tnaf4_stay_6529_ok : checkT4StayHitOne 60 6529 = true := by exact rfl
private theorem tnaf4_stay_1071_ok : checkT4StayHitOne 61 1071 = true := by exact rfl
private theorem tnaf4_stay_34821_ok : checkT4StayHitOne 61 34821 = true := by exact rfl

/-- **Exact Sharp Minimax Witness 1 (`x = 1,607 ≡ 2 mod 3`, `60` Steps, HITS `1`!)**:
`1,607` stays strictly in `{x > 1 : tNAF_4 ≤ 2 ∧ v_j ≤ 6}` for ALL `60` indices `i = 0..59` and hits `1` at `i = 60`! -/
theorem tnaf4_minimax_witness_1607 :
    1607 % 2 = 1 ∧ 1 < 1607 ∧ 1607 % 3 = 2 ∧
    syracuseIter 60 1607 = 1 ∧
    ∀ i < 60, 1 < syracuseIter i 1607 ∧ tnafWeight 4 (syracuseIter i 1607 : ℤ) ≤ 2 ∧
      syracuseVal (syracuseIter i 1607) ≤ 6 :=
  ⟨by decide, by decide, by decide, checkT4StayHitOne_sound 60 1607 tnaf4_stay_1607_ok⟩

/-- **Exact Sharp Minimax Witness 2 (`x = 6,529 ≡ 1 mod 3`, `60` Steps, HITS `1`!)**:
`6,529` stays strictly in `{x > 1 : tNAF_4 ≤ 2 ∧ v_j ≤ 6}` for ALL `60` indices `i = 0..59` and hits `1` at `i = 60`! -/
theorem tnaf4_minimax_witness_6529 :
    6529 % 2 = 1 ∧ 1 < 6529 ∧ 6529 % 3 = 1 ∧
    syracuseIter 60 6529 = 1 ∧
    ∀ i < 60, 1 < syracuseIter i 6529 ∧ tnafWeight 4 (syracuseIter i 6529 : ℤ) ≤ 2 ∧
      syracuseVal (syracuseIter i 6529) ≤ 6 :=
  ⟨by decide, by decide, by decide, checkT4StayHitOne_sound 60 6529 tnaf4_stay_6529_ok⟩

/-- **Exact Sharp Minimax Witness 3 (`x = 1,071 = 3 · 357`, `syracuseStep 1071 = 1607`, `61` Steps, HITS `1`!)**:
`1,071` stays strictly in `{x > 1 : tNAF_4 ≤ 2 ∧ v_j ≤ 6}` for ALL `61` indices `i = 0..60` and hits `1` at `i = 61`! -/
theorem tnaf4_minimax_witness_1071 :
    1071 % 2 = 1 ∧ 1 < 1071 ∧ 1071 % 3 = 0 ∧ syracuseStep 1071 = 1607 ∧
    syracuseIter 61 1071 = 1 ∧
    ∀ i < 61, 1 < syracuseIter i 1071 ∧ tnafWeight 4 (syracuseIter i 1071 : ℤ) ≤ 2 ∧
      syracuseVal (syracuseIter i 1071) ≤ 6 :=
  ⟨by decide, by decide, by decide, by decide, checkT4StayHitOne_sound 61 1071 tnaf4_stay_1071_ok⟩

/-- **Exact Sharp Minimax Witness 4 (`x = 34,821 = 3 · 11,607`, `syracuseStep 34821 = 6529`, `61` Steps, HITS `1`!)**:
`34,821` stays strictly in `{x > 1 : tNAF_4 ≤ 2 ∧ v_j ≤ 6}` for ALL `61` indices `i = 0..60` and hits `1` at `i = 61`! -/
theorem tnaf4_minimax_witness_34821 :
    34821 % 2 = 1 ∧ 1 < 34821 ∧ 34821 % 3 = 0 ∧ syracuseStep 34821 = 6529 ∧
    syracuseIter 61 34821 = 1 ∧
    ∀ i < 61, 1 < syracuseIter i 34821 ∧ tnafWeight 4 (syracuseIter i 34821 : ℤ) ≤ 2 ∧
      syracuseVal (syracuseIter i 34821) ≤ 6 :=
  ⟨by decide, by decide, by decide, by decide, checkT4StayHitOne_sound 61 34821 tnaf4_stay_34821_ok⟩

/-- **DOUBLE EXACT SHARP MINIMAX ESCAPE TIME THEOREM (`tNAF_4 W ≤ 2`, `∀ V ∈ [6..64]`!)**:
Because all four sharp witnesses obey `v_j ≤ 6` AND hit `1` directly:
1. Over ALL `3`-coprime odd `x > 1`, **`60`** is the EXACT tight minimax escape time for EVERY `6 ≤ V ≤ 64` (attained in BOTH `mod 3` classes at `1,607` and `6,529`)!
2. Over ALL odd `x > 1`, **`61`** is the EXACT tight minimax escape time for EVERY `6 ≤ V ≤ 64` (attained at `1,071` and `34,821`)! -/
theorem tnaf4_quint64_uniform_double_exact_minimax_escape_times {V : ℕ}
    (hVlo : 6 ≤ V) (hVhi : V ≤ 64) :
    ((∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 → ∃ i ≤ 60,
        syracuseIter i x = 1 ∨ 3 ≤ tnafWeight 4 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)) ∧
     (∀ B < 60, ¬ (∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 → ∃ i ≤ B,
        syracuseIter i x = 1 ∨ 3 ≤ tnafWeight 4 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)))) ∧
    ((∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 61,
        syracuseIter i x = 1 ∨ 3 ≤ tnafWeight 4 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)) ∧
     (∀ B < 61, ¬ (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ B,
        syracuseIter i x = 1 ∨ 3 ≤ tnafWeight 4 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)))) := by
  refine ⟨⟨fun x h1 h2 h3 => ?_, ?_⟩, ⟨fun x h1 h2 => ?_, ?_⟩⟩
  · obtain ⟨i, hi, hres⟩ := tnaf4_quint64_cop3_global_escape h1 h2 h3
    exact ⟨i, hi, by rcases hres with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega))⟩
  · intro B hB hall
    obtain ⟨hodd, hgt, h3, _, hstay⟩ := tnaf4_minimax_witness_1607
    obtain ⟨i, hiB, hres⟩ := hall 1607 hodd hgt (by omega)
    obtain ⟨hgt_i, hwt_i, hv_i⟩ := hstay i (by omega)
    rcases hres with h1 | h3w | hv <;> omega
  · obtain ⟨i, hi, hres⟩ := tnaf4_quint64_global_all_orbit_escape h1 h2
    exact ⟨i, hi, by rcases hres with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega))⟩
  · intro B hB hall
    obtain ⟨hodd, hgt, _, _, _, hstay⟩ := tnaf4_minimax_witness_1071
    obtain ⟨i, hiB, hres⟩ := hall 1071 hodd hgt
    obtain ⟨hgt_i, hwt_i, hv_i⟩ := hstay i (by omega)
    rcases hres with h1 | h3w | hv <;> omega

end QuintillionTNAFFourAndDoubleExactMinimax

/-! ## §5. Mandatory Double Brutal Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone -/

section DoubleFalsificationAndCapstone

/-- `3x - 1` Syracuse odd step `stripTwos (3 * n - 1)`. -/
def syracuseMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)

/-- `3x - 1` `2`-adic valuation `twoVal (3 * n - 1)`. -/
def syracuseMinusVal (n : ℕ) : ℕ := twoVal (3 * n - 1)

/-- **Mandatory Falsification 1 (`3x - 1` Sign-Specificity for 64-Bit Quintillion `tNAF_4 W ≤ 2`)**:
BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` satisfy `v_j ≤ 2 ≤ 64` AND
`tnafWeight 4 ≤ 2` (with `{17..91}` tightly attaining `tnafWeight 4 41 = 2` and `tnafWeight 4 91 = 2`!),
confirming our 64-bit quintillion-drop `3x + 1` strict-DAG strictly relies on the `+1` sign! -/
theorem falsification_three_x_minus_one_quint_tnaf4_breaks :
    (syracuseMinusStep 5 = 7 ∧ syracuseMinusStep 7 = 5 ∧
      ([5, 7].all fun n => syracuseMinusVal n ≤ 64 && tnafWeight 4 (n : ℤ) ≤ 2) = true) ∧
    (syracuseMinusStep 17 = 25 ∧ syracuseMinusStep 25 = 37 ∧ syracuseMinusStep 37 = 55 ∧
      syracuseMinusStep 55 = 41 ∧ syracuseMinusStep 41 = 61 ∧ syracuseMinusStep 61 = 91 ∧
      syracuseMinusStep 91 = 17 ∧ tnafWeight 4 (41 : ℤ) = 2 ∧ tnafWeight 4 (91 : ℤ) = 2 ∧
      ([17, 25, 37, 55, 41, 61, 91].all fun n => syracuseMinusVal n ≤ 64 && tnafWeight 4 (n : ℤ) ≤ 2) = true) := by
  decide

/-- **Mandatory Falsification 2 (`ℤ_{(2)}` Rational `3x + 1` Integrality Separation)**:
Explicit primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` (`K = 2, D = 7, v ≤ 3 ≤ 64`)
and `283/13 → ... → 283/13` (`K = 5, D = 13, v ≤ 2 ≤ 64`) confirm `ℕ`-integrality is load-bearing! -/
theorem falsification_z2_integrality_separation_wave20 :
    (2 ^ 4 - 3 ^ 2 = 7 ∧ Nat.gcd 5 7 = 1 ∧ ¬ (7 ∣ 5) ∧
      3 * 5 + 7 = 2 ^ 1 * 11 ∧ 3 * 11 + 7 = 2 ^ 3 * 5) ∧
    (2 ^ 8 - 3 ^ 5 = 13 ∧ Nat.gcd 283 13 = 1 ∧ ¬ (13 ∣ 283) ∧
      3 * 283 + 13 = 2 ^ 1 * 431 ∧ 3 * 431 + 13 = 2 ^ 1 * 653 ∧
      3 * 653 + 13 = 2 ^ 2 * 493 ∧ 3 * 493 + 13 = 2 ^ 2 * 373 ∧
      3 * 373 + 13 = 2 ^ 2 * 283) := by
  decide

/-- **Phase 25 Pillar 2 Wave 20 Master Capstone**:
Unconditional 64-Bit Quintillion-Drop (`v ≤ 64`, `2^64 = 18,446,744,073,709,551,616`, ZERO Baker/Sieves/PNT)
`tNAF_4 W ≤ 2` Uniform (`∀ V ∈ [6..64]`!) Double Exact Attained Minimax Escape Times (`= 60` on `3 ∤ x`
at BOTH `1,607` & `6,529`, `= 61` on ALL odd `x > 1` at BOTH `1,071` & `34,821`, ALL FOUR HITTING `1`!)
AND ALL-`K` Nontrivial Cycle Rigidity (`tNAF_4 ≥ 3 ∨ v_j ≥ 65`)! -/
theorem quintillion_two_pow_64_tnaf4_double_exact_minimax_and_all_K_master :
    (∀ V, 6 ≤ V → V ≤ 64 →
      ((∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 → ∃ i ≤ 60,
          syracuseIter i x = 1 ∨ 3 ≤ tnafWeight 4 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)) ∧
       (∀ B < 60, ¬ (∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 → ∃ i ≤ B,
          syracuseIter i x = 1 ∨ 3 ≤ tnafWeight 4 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)))) ∧
      ((∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 61,
          syracuseIter i x = 1 ∨ 3 ≤ tnafWeight 4 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)) ∧
       (∀ B < 61, ¬ (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ B,
          syracuseIter i x = 1 ∨ 3 ≤ tnafWeight 4 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x))))) ∧
    (∀ K n₀, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∃ j < K, 3 ≤ tnafWeight 4 (syracuseIter j n₀ : ℤ)) ∨ (∃ j < K, 65 ≤ syracuseVal (syracuseIter j n₀))) :=
  ⟨fun _ h1 h2 => tnaf4_quint64_uniform_double_exact_minimax_escape_times h1 h2,
   fun _ _ h1 h2 hK hcyc => tnaf4_quint64_all_K_cycle_rigidity h1 h2 hK hcyc⟩

end DoubleFalsificationAndCapstone

end QuintillionBackwardTNAFFourStrictDAG

end
