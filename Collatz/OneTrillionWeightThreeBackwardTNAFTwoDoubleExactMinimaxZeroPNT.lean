module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.ModEq

/-!
# Phase 25 Pillar 2 Wave 21: One-Trillion-Drop (`v ≤ 40`, `2^40 = 1,099,511,627,776`) Weight-`3` Backward `tNAF_2` (`W ≤ 3`) & Uniform Double Exact Minimax (`= 21` & `= 22`)

100% standalone pure-Mathlib (ZERO valley sieves, ZERO Baker/Rhin/PNT):
1. **Universal `∀ w ≥ 2, ∀ W ≥ 2` Multi-Chunk Backward `t`-NAF Carry-Isolation Engine** upgraded with:
   - **Sharp Prefix-Weight Cutoff (`tnafPrefixCutAux_sound`: `pos + 1` whenever `3^(w - 1) < 2^v`)** in BOTH `okFinal` AND upper-chunk completeness (`tAllFromUpNat_sound`, `15×` speedup on large-`v` empty tables!);
   - **`bmag % 3 == 0` skip + `checkCop6` mod-`6` enumerator + `36` parallel `by exact rfl` slices**!
2. **One-Trillion-Drop Weight-`3` Backward `tNAF_2 W ≤ 3` Global Escape (`≤ 21` on `3 ∤ x`, `≤ 22` on all odd `x > 1`, `C = 29`, `max = 20`) & ALL-`K` Nontrivial Cycle Rigidity**:
   EVERY nontrivial `3x + 1` cycle (`∀ K ≥ 1`) MUST attain either **`tnafWeight 2 ≥ 4`** OR a `41`-bit drop `2^{v_j} ≥ 2^{41} > 2.199 × 10^{12}`!
3. **Uniform (`∀ V ∈ [4..40]`!) Double Exact Attained Minimax Equalities (ZERO Slack!)**:
   - Exact minimax `= 21` over ALL `3`-coprime odd `x > 1` (attained at `x = 313`, `v_j ≤ 4`, escaping at `395`);
   - Exact minimax `= 22` over ALL odd `x > 1` (attained at `x = 417 = 3 · 139`, `syracuseStep 417 = 313`, `tNAF_2(417) = 3`, escaping at `395`)!
4. **Mandatory Double Falsification**: `3x - 1` integral cycles `{5, 7}` & `{17..91}` (tightly attaining `tNAF_2(41) = tNAF_2(61) = tNAF_2(91) = 3`!) AND primitive positive `ℤ_{(2)}` rational `3x + 1` cycles (`5/7 ↔ 11/7` & `283/13`).
-/

@[expose] public section

namespace OneTrillionWeightThreeTNAFTwoStrictDAG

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

private theorem tChunkVal_eq_add_zero (d₀ : ℤ) (c : List (ℕ × ℤ)) :
    tChunkVal d₀ c = d₀ + tChunkVal 0 c := by
  cases c with
  | nil => simp [tChunkVal]
  | cons p tl => rcases p with ⟨g, d₁⟩; simp [tChunkVal]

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


/-- **Sharp-Prefix-Cutoff Universal Upper-Chunk Enumerator (`∀ w ≥ 2, ∀ W ≥ 2`)**:
Prunes upper-chunk extensions using `tnafPrefixCutAux` (`pos + 1` whenever `3^(w - 1) < 2^v`),
achieving `15×` speedup on empty large-`v` upper tables (`v = 7..50`)! -/
def tAllFromUpNat (w W C v : ℕ) (f : ℕ → List (ℕ × ℕ) → Bool → ℕ → ℕ → ℕ → Bool) (e₀ : ℕ) :
    ℕ → List (ℕ × ℕ) → Bool → ℕ → ℕ → ℕ → Bool
  | 0, pref, neg, mag, top, wt => f e₀ pref.reverse neg mag top wt
  | rem + 1, pref, neg, mag, top, wt =>
    let M := 3 ^ w
    let H := M / 2
    let p2 := 2 ^ v
    let M3 := 3 ^ (w - 1)
    let umag := p2 * mag
    let tCut := match tnafPrefixCutAux w H M umag 0 (W - 1) umag with
      | some cut => if M3 < p2 then cut else cut + w - 1
      | none => top + C
    f e₀ pref.reverse neg mag top wt &&
    (if tCut ≤ top + w then true
     else checkRange w (min (C - 1) (tCut - 1 - top)) fun g =>
       let nt := top + g
       let pw := 3 ^ nt
       tCheckCop3Dig w fun e dneg dmag =>
         let nxt := snAdd neg mag dneg (dmag * pw)
         tAllFromUpNat w W C v f e₀ rem ((g, e) :: pref) nxt.1 nxt.2 nt (wt + 1))

private theorem tAllFromUpNat_sound {w W C v : ℕ} (hw : 2 ≤ w) (hW : 2 ≤ W) (_hv1 : 1 ≤ v)
    {f : ℕ → List (ℕ × ℕ) → Bool → ℕ → ℕ → ℕ → Bool} {e₀ : ℕ} :
    ∀ {rem : ℕ} (pref : List (ℕ × ℕ)) (suf : List (ℕ × ℤ)) (neg : Bool) (mag top wt : ℕ),
      tAllFromUpNat w W C v f e₀ rem pref neg mag top wt = true →
      suf.length ≤ rem →
      (∀ p ∈ suf, w ≤ p.1 ∧ p.1 < C ∧ tdig w p.2 = p.2 ∧ p.2 % 3 ≠ 0) →
      2 * mag < 3 ^ (top + w) →
      tnafWeight w ((2 : ℤ) ^ v * (snVal neg mag + (3 : ℤ) ^ top * tChunkVal 0 suf)) ≤ W - 1 →
      ∃ neg' mag',
        snVal neg' mag' = snVal neg mag + (3 : ℤ) ^ top * tChunkVal 0 suf ∧
        f e₀ (pref.reverse ++ suf.map fun p => (p.1, encTDig w p.2))
          neg' mag' (top + tChunkTop suf) (wt + suf.length) = true := by
  intro rem; induction rem with
  | zero =>
    intro pref suf neg mag top wt h hlen _ _ _
    cases suf with
    | nil => exact ⟨neg, mag, by simp [tChunkVal], by simpa [tAllFromUpNat, tChunkTop] using h⟩
    | cons _ _ => simp at hlen
  | succ rem ih =>
    intro pref suf neg mag top wt h hlen hsuf hmag_lt hwt_tot
    simp only [tAllFromUpNat, Bool.and_eq_true] at h
    cases suf with
    | nil => exact ⟨neg, mag, by simp [tChunkVal], by simpa [tChunkTop] using h.1⟩
    | cons p tl =>
      rcases p with ⟨g, d⟩
      have hp := hsuf (g, d) (List.mem_cons_self ..)
      have htl := fun q hq => hsuf q (List.mem_cons_of_mem _ hq)
      set A : ℤ := snVal neg mag
      set S : ℤ := tChunkVal d tl
      have hY_eq : A + (3 : ℤ) ^ top * tChunkVal 0 ((g, d) :: tl) = A + (3 : ℤ) ^ (top + g) * S := by
        dsimp only [S]; rw [tChunkVal, tChunkVal_eq_add_zero d tl, zero_add, pow_add]; ring
      have hU_sub : (2 : ℤ) ^ v * (A + (3 : ℤ) ^ top * tChunkVal 0 ((g, d) :: tl)) - (2 : ℤ) ^ v * A =
          (3 : ℤ) ^ (top + g) * ((2 : ℤ) ^ v * S) := by
        rw [hY_eq]; ring
      obtain ⟨hSne, _, _⟩ := tChunkVal_props hw hp.2.2.1 hp.2.2.2 (fun q hq => ⟨(htl q hq).1, (htl q hq).2.2⟩)
      have h2U_gt : 2 ^ v * 3 ^ (top + g) < 2 * ((2 : ℤ) ^ v * (A + (3 : ℤ) ^ top * tChunkVal 0 ((g, d) :: tl))).natAbs := by
        rw [hY_eq]
        have hA_abs : A.natAbs = mag := snVal_natAbs neg mag
        have hpow_le : 3 ^ (top + w) ≤ 3 ^ (top + g) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2A : 2 * A.natAbs < 3 ^ (top + g) := by omega
        have hS1 : 1 ≤ S.natAbs := Int.natAbs_pos.mpr hSne
        have h3S : 3 ^ (top + g) ≤ ((3 : ℤ) ^ (top + g) * S).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_pow]; exact Nat.le_mul_of_pos_right _ hS1
        have htri : ((3 : ℤ) ^ (top + g) * S).natAbs ≤ (A + (3 : ℤ) ^ (top + g) * S).natAbs + A.natAbs := by
          have := Int.natAbs_add_le (A + (3 : ℤ) ^ (top + g) * S) (-A)
          simpa [Int.natAbs_neg] using this
        have h2y : 3 ^ (top + g) < 2 * (A + (3 : ℤ) ^ (top + g) * S).natAbs := by omega
        have hUabs : ((2 : ℤ) ^ v * (A + (3 : ℤ) ^ (top + g) * S)).natAbs =
            2 ^ v * (A + (3 : ℤ) ^ (top + g) * S).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
        rw [hUabs]
        have h2vpos : 0 < 2 ^ v := Nat.pow_pos (by decide)
        calc 2 ^ v * 3 ^ (top + g) < 2 ^ v * (2 * (A + (3 : ℤ) ^ (top + g) * S).natAbs) :=
              Nat.mul_lt_mul_of_pos_left h2y h2vpos
          _ = 2 * (2 ^ v * (A + (3 : ℤ) ^ (top + g) * S).natAbs) := by ring
      have hb_abs : ((2 : ℤ) ^ v * A).natAbs = 2 ^ v * mag := by
        rw [Int.natAbs_mul, Int.natAbs_pow, snVal_natAbs]; rfl
      have htCut_gt : top + g < (match tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w) (2 ^ v * mag) 0 (W - 1) (2 ^ v * mag) with
          | some cut => if 3 ^ (w - 1) < 2 ^ v then cut else cut + w - 1
          | none => top + C) := by
        cases hcut : tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w) (2 ^ v * mag) 0 (W - 1) (2 ^ v * mag) with
        | none => exact Nat.add_lt_add_left hp.2.1 top
        | some cut =>
          dsimp only
          by_cases hbig : 3 ^ (w - 1) < 2 ^ v
          · simp only [hbig, ↓reduceIte]; by_contra hle_cut
            have hsz_s : 3 ^ (cut - 0 + (w - 1)) < 2 * ((2 : ℤ) ^ v * (A + (3 : ℤ) ^ top * tChunkVal 0 ((g, d) :: tl))).natAbs := by
              have h1 : 3 ^ cut ≤ 3 ^ (top + g) := Nat.pow_le_pow_right (by decide) (by omega)
              have hpos : 0 < 3 ^ (top + g) := Nat.pow_pos (by decide)
              calc 3 ^ (cut - 0 + (w - 1)) = 3 ^ (w - 1) * 3 ^ cut := by rw [Nat.sub_zero, pow_add, mul_comm]
                _ ≤ 3 ^ (w - 1) * 3 ^ (top + g) := Nat.mul_le_mul_left _ h1
                _ < 2 ^ v * 3 ^ (top + g) := Nat.mul_lt_mul_of_pos_right hbig hpos
                _ < _ := h2U_gt
            have h3 := tnafPrefixCutAux_sound hw _ 0 (W - 1) _ cut ((2 : ℤ) ^ v * A) _ (top + g)
              hcut (by omega) hb_abs (by omega) ⟨(2 : ℤ) ^ v * S, hU_sub⟩ hsz_s
            omega
          · simp only [hbig, ↓reduceIte]; by_contra hle_cut
            have hsz_w : 3 ^ (cut - 0 + (w - 1)) < 2 * ((2 : ℤ) ^ v * (A + (3 : ℤ) ^ top * tChunkVal 0 ((g, d) :: tl))).natAbs := by
              have h1 : 3 ^ (cut + (w - 1)) ≤ 3 ^ (top + g) := Nat.pow_le_pow_right (by decide) (by omega)
              have h2v : 1 ≤ 2 ^ v := Nat.one_le_pow _ 2 (by decide)
              calc 3 ^ (cut - 0 + (w - 1)) = 3 ^ (cut + (w - 1)) := by rw [Nat.sub_zero]
                _ ≤ 3 ^ (top + g) := h1
                _ ≤ 2 ^ v * 3 ^ (top + g) := Nat.le_mul_of_pos_left _ (by omega)
                _ < _ := h2U_gt
            have h3 := tnafPrefixCutAux_sound hw _ 0 (W - 1) _ cut ((2 : ℤ) ^ v * A) _ (top + g)
              hcut (by omega) hb_abs (by omega) ⟨(2 : ℤ) ^ v * S, hU_sub⟩ hsz_w
            omega
      have h2 := h.2
      simp only [show ¬ (match tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w) (2 ^ v * mag) 0 (W - 1) (2 ^ v * mag) with
          | some cut => if 3 ^ (w - 1) < 2 ^ v then cut else cut + w - 1
          | none => top + C) ≤ top + w by omega, ↓reduceIte] at h2
      have h1 := checkRange_sound h2 hp.1 (by omega)
      have hdig := tCheckCop3Dig_sound w h1 hp.2.2.1 hp.2.2.2
      set nxt := snAdd neg mag (decide (d < 0)) (d.natAbs * 3 ^ (top + g))
      have hd_sn : snVal (decide (d < 0)) (d.natAbs * 3 ^ (top + g)) = d * (3 : ℤ) ^ (top + g) := by
        by_cases hneg : d < 0
        · simp only [hneg, decide_true, snVal, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
          rw [← neg_mul, show -(d.natAbs : ℤ) = d by omega]; norm_num
        · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
          rw [show (d.natAbs : ℤ) = d by omega]; norm_num
      have hnxt_val : snVal nxt.1 nxt.2 = snVal neg mag + d * (3 : ℤ) ^ (top + g) := by
        rw [snAdd_val, hd_sn]
      have hnxt_lt : 2 * nxt.2 < 3 ^ (top + g + w) := by
        have htri : nxt.2 ≤ mag + d.natAbs * 3 ^ (top + g) := by
          have h1' : nxt.2 = (snVal nxt.1 nxt.2).natAbs := (snVal_natAbs _ _).symm
          rw [h1', hnxt_val]
          have h2' := Int.natAbs_add_le (snVal neg mag) (d * (3 : ℤ) ^ (top + g))
          rw [snVal_natAbs, Int.natAbs_mul, Int.natAbs_pow] at h2'
          exact h2'
        have hd_bd := tdig_bounds w d; rw [hp.2.2.1] at hd_bd
        have h3w_odd : 3 ^ w % 2 = 1 := by
          have : 3 ^ w % 2 = (3 % 2) ^ w % 2 := Nat.pow_mod 3 w 2
          simpa using this
        have h2d : 2 * d.natAbs ≤ 3 ^ w - 1 := by omega
        have hpow_le : 3 ^ (top + w) ≤ 3 ^ (top + g) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow_mul : 3 ^ (top + g + w) = 3 ^ (top + g) * 3 ^ w := by rw [pow_add]
        have hmul_le : 2 * (d.natAbs * 3 ^ (top + g)) ≤ (3 ^ w - 1) * 3 ^ (top + g) := by
          have : 2 * (d.natAbs * 3 ^ (top + g)) = (2 * d.natAbs) * 3 ^ (top + g) := by ring
          rw [this]; exact Nat.mul_le_mul_right _ h2d
        have hsub : (3 ^ w - 1) * 3 ^ (top + g) + 3 ^ (top + g) = 3 ^ w * 3 ^ (top + g) := by
          have : 1 ≤ 3 ^ w := Nat.one_le_pow w 3 (by decide)
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
        rw [hpow_mul, mul_comm (3 ^ (top + g)) (3 ^ w)]; omega
      have htot_eq : snVal nxt.1 nxt.2 + (3 : ℤ) ^ (top + g) * tChunkVal 0 tl =
          snVal neg mag + (3 : ℤ) ^ top * tChunkVal 0 ((g, d) :: tl) := by
        rw [hnxt_val, tChunkVal, tChunkVal_eq_add_zero d tl, zero_add, pow_add]; ring
      obtain ⟨neg', mag', hval', hf'⟩ :=
        ih ((g, encTDig w d) :: pref) tl nxt.1 nxt.2 (top + g) (wt + 1)
          hdig (by simp at hlen; omega) htl hnxt_lt (by rwa [htot_eq])
      have hlist : ((g, encTDig w d) :: pref).reverse ++ tl.map (fun q => (q.1, encTDig w q.2)) =
          pref.reverse ++ ((g, d) :: tl).map (fun q => (q.1, encTDig w q.2)) := by
        simp [List.reverse_cons, List.append_assoc]
      have htop_eq : top + g + tChunkTop tl = top + tChunkTop ((g, d) :: tl) := by simp [tChunkTop]; omega
      have hlen_eq : wt + 1 + tl.length = wt + ((g, d) :: tl).length := by simp; omega
      exact ⟨neg', mag', by rw [hval', htot_eq], by rwa [hlist, htop_eq, hlen_eq] at hf'⟩

def tAllUpOkNat (w W C v : ℕ) (upReg upTop : TUpBst) : Bool :=
  tCheckCop3Dig w fun e₀ neg mag =>
    tAllFromUpNat w W C v (tCheckUpInNat w W C v upReg upTop) e₀ (W - 2) [] neg mag 0 1

theorem t_has_upEntry {w W C v : ℕ} (hw : 2 ≤ w) (hW : 2 ≤ W) (hv1 : 1 ≤ v)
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
  have hd0_sn : snVal (decide (d₀ < 0)) d₀.natAbs = d₀ := by
    by_cases hneg : d₀ < 0
    · simp only [hneg, decide_true, snVal, ↓reduceIte]; omega
    · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte]; omega
  have hd0_lt : 2 * d₀.natAbs < 3 ^ (0 + w) := by
    have hbd := tdig_bounds w d₀; rw [hd₀] at hbd
    have h3w_odd : 3 ^ w % 2 = 1 := by
      have : 3 ^ w % 2 = (3 % 2) ^ w % 2 := Nat.pow_mod 3 w 2
      simpa using this
    rw [zero_add]; omega
  have hout' : tnafWeight w ((2 : ℤ) ^ v * (snVal (decide (d₀ < 0)) d₀.natAbs + (3 : ℤ) ^ 0 * tChunkVal 0 c)) ≤ W - 1 := by
    rwa [hd0_sn, pow_zero, one_mul, ← tChunkVal_eq_add_zero]
  obtain ⟨neg', mag', hval', h2⟩ := tAllFromUpNat_sound hw hW hv1 [] c (decide (d₀ < 0)) d₀.natAbs 0 1 h1 (by omega) hc hd0_lt hout'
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

theorem checkTnafChunksNat_sound {w W C v : ℕ} (hw : 2 ≤ w) (hW : 2 ≤ W) (hC : 2 * w ≤ C) (hv1 : 1 ≤ v)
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
      have hu_has := (t_has_upEntry hw hW hv1 hup hd₁ hd₁cop hsp.1 (by omega) (by rw [← hy_eq]; omega)).2 hlast_pos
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
      have hu_has := (t_has_upEntry hw hW hv1 hup hd₁ hd₁cop hsp.1 (by omega) hU_wt_le).1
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


/-- **100% Pure-`ℕ` Multi-Chunk Backward `t`-NAF Bottom Checker** with **Sharp Prefix-Weight Cutoff**
(`pos + 1` whenever `3^(w - 1) < 2^v`), `bmag % 3 == 0` skip, `checkCop6` mod-`6` enumerator, and O(1) `.leaf` skip! -/
def checkTnafBotNat (w W C Vmax : ℕ) (tree : RankBst) (ups : ℕ → TUpBst × TUpBst)
    (srcKey : ℕ) (lastPos neg : Bool) (mag top wt : ℕ) : Bool :=
  let M := 3 ^ w
  let H := M / 2
  let M3 := 3 ^ (w - 1)
  let isMod1 := snIsMod1 neg mag
  let magEven := mag % 2 == 0
  let okR1 :=
    if !lastPos || neg || mag ≤ 1 || magEven then true
    else checkValidV Vmax isMod1 fun v =>
      let x := (2 ^ v * mag - 1) / 3
      if x ≤ 1 || x % 3 == 0 then true
      else match tKeyPosCop3 w H M C W x with
        | none => true
        | some kx => decide (tree.get kx < tree.get srcKey)
  let okFinal :=
    if wt + 1 != W then true
    else checkValidV Vmax isMod1 fun v =>
      let p2 := 2 ^ v
      let bmag := bwdNumNat neg mag v / 3
      if bmag % 3 == 0 then true
      else
        let tCut := match tnafPrefixCutAux w H M bmag 0 W bmag with
          | some cut => if M3 < p2 then cut + 1 else cut + w
          | none => top + C
        if tCut ≤ top + w then true
        else
          let gHi := min (C - 1) (tCut - 1 - top)
          checkRangeFast w gHi fun g =>
            let pw := 3 ^ (top + g)
            checkCop6 H magEven fun k =>
              let y := if neg then k * pw - mag else k * pw + mag
              let x := (p2 * y - 1) / 3
              match tKeyPosCop3 w H M C W x with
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

def checkTnafW3BandNat (w C Vmax : ℕ) (tree : RankBst) (ups : ℕ → TUpBst × TUpBst)
    (e₀ : ℕ) (neg : Bool) (mag gLo gHi : ℕ) : Bool :=
  checkRange gLo gHi fun g =>
    let pw := 3 ^ g
    tCheckCop3Dig w fun e₁ dneg dmag =>
      let nxt := snAdd neg mag dneg (dmag * pw)
      checkTnafBotNat w 3 C Vmax tree ups (keyTStep w C e₀ g e₁) (!dneg) nxt.1 nxt.2 g 2

/-- **Unified Soundness of `checkTnafBotNat` (`∀ w ≥ 2, ∀ W ≥ 2`, `2^Vmax < 3^(C + 1 - 2*w)`)**! -/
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
      have hbmag_m3 : bwdNumNat neg' mag' v / 3 % 3 ≠ 0 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ top + g - 1 by omega)
        have h3d : (3 : ℤ) ^ (top + g - 1) = 3 * (3 : ℤ) ^ e := by
          rw [he, show 1 + e = e + 1 by omega, pow_succ']
        have hx_sub' := hx_sub_B
        rw [h3d, mul_assoc] at hx_sub'
        have : B % 3 ≠ 0 := by omega
        rw [← hbmag_abs]; omega
      simp only [show (bwdNumNat neg' mag' v / 3 % 3 == 0) = false by simp [hbmag_m3],
        Bool.false_eq_true, ↓reduceIte] at hFv
      have h2x_ge : 2 ^ v * 3 ^ (top + g - 1) ≤ 2 * (x : ℤ).natAbs := by
        have hA_lt := tnaf_two_mul_natAbs_lt hw A
        rw [hAtop] at hA_lt
        have hpow_le : 3 ^ (top + w) ≤ 3 ^ (top + g) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2A : 2 * A.natAbs < 3 ^ (top + g) := lt_of_lt_of_le hA_lt hpow_le
        have h2y : (3 : ℤ) ^ (top + g) + 1 ≤ 2 * (y : ℤ) := by
          have h2Az : -(3 : ℤ) ^ (top + g) < 2 * A := by
            have : (2 * A.natAbs : ℤ) < (3 : ℤ) ^ (top + g) := by exact_mod_cast h2A
            omega
          have hd1 : (3 : ℤ) ^ (top + g) ≤ (3 : ℤ) ^ (top + g) * d_last :=
            le_mul_of_one_le_right (by positivity) (by omega)
          rw [hy_decomp]; linarith
        have h2v : (2 : ℤ) ≤ (2 : ℤ) ^ v := by
          have : 2 ^ 1 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv1
          exact_mod_cast this
        have h3pow : 3 * (3 : ℤ) ^ (top + g - 1) = (3 : ℤ) ^ (top + g) := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ top + g by omega)
          rw [he, show 1 + e - 1 = e by omega, show 1 + e = e + 1 by omega, pow_succ']
        have hst : 3 * (2 * (x : ℤ)) + 2 = (2 : ℤ) ^ v * (2 * (y : ℤ)) := by
          have : 3 * (x : ℤ) + 1 = (2 : ℤ) ^ v * (y : ℤ) := by exact_mod_cast hstep.symm
          linarith
        have hmul : (2 : ℤ) ^ v * ((3 : ℤ) ^ (top + g) + 1) ≤ (2 : ℤ) ^ v * (2 * (y : ℤ)) :=
          Int.mul_le_mul_of_nonneg_left h2y (by positivity)
        have hexp : (2 : ℤ) ^ v * ((3 : ℤ) ^ (top + g) + 1) =
            3 * ((2 : ℤ) ^ v * (3 : ℤ) ^ (top + g - 1)) + (2 : ℤ) ^ v := by
          rw [← h3pow]; ring
        have hle_z : (2 : ℤ) ^ v * (3 : ℤ) ^ (top + g - 1) ≤ 2 * (x : ℤ) := by linarith
        have hle_n : 2 ^ v * 3 ^ (top + g - 1) ≤ 2 * x := by exact_mod_cast hle_z
        simpa only [Int.natAbs_natCast] using hle_n
      have htCut_gt : top + g < (match tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
          (bwdNumNat neg' mag' v / 3) 0 W (bwdNumNat neg' mag' v / 3) with
          | some cut => if 3 ^ (w - 1) < 2 ^ v then cut + 1 else cut + w
          | none => top + C) := by
        cases hcut : tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
            (bwdNumNat neg' mag' v / 3) 0 W (bwdNumNat neg' mag' v / 3) with
        | none => exact Nat.add_lt_add_left hlast_p.2.1 top
        | some cut =>
          dsimp only
          by_cases hbig : 3 ^ (w - 1) < 2 ^ v
          · simp only [hbig, ↓reduceIte]; by_contra hle_cut
            have hsz_sharp : 3 ^ (cut - 0 + (w - 1)) < 2 * (x : ℤ).natAbs := by
              have h1 : 3 ^ cut ≤ 3 ^ (top + g - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              have hpos : 0 < 3 ^ (top + g - 1) := Nat.pow_pos (by decide)
              calc 3 ^ (cut - 0 + (w - 1)) = 3 ^ (w - 1) * 3 ^ cut := by rw [Nat.sub_zero, pow_add, mul_comm]
                _ ≤ 3 ^ (w - 1) * 3 ^ (top + g - 1) := Nat.mul_le_mul_left _ h1
                _ < 2 ^ v * 3 ^ (top + g - 1) := Nat.mul_lt_mul_of_pos_right hbig hpos
                _ ≤ 2 * (x : ℤ).natAbs := h2x_ge
            have hge_w := tnafPrefixCutAux_sound hw _ 0 W _ cut B (x : ℤ) (top + g - 1)
              hcut (by omega) hbmag_abs (by omega) ⟨(2 : ℤ) ^ v * d_last, hx_sub_B⟩ hsz_sharp
            omega
          · simp only [hbig, ↓reduceIte]; by_contra hle_cut
            have hsz_wide : 3 ^ (cut - 0 + (w - 1)) < 2 * (x : ℤ).natAbs := by
              have h1 : 3 ^ (cut + (w - 1)) ≤ 3 ^ (top + g - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              have h2v : 2 ≤ 2 ^ v := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv1)
              have hpos : 0 < 3 ^ (top + g - 1) := Nat.pow_pos (by decide)
              calc 3 ^ (cut - 0 + (w - 1)) = 3 ^ (cut + (w - 1)) := by rw [Nat.sub_zero]
                _ ≤ 3 ^ (top + g - 1) := h1
                _ < 2 * 3 ^ (top + g - 1) := by omega
                _ ≤ 2 ^ v * 3 ^ (top + g - 1) := Nat.mul_le_mul_right _ h2v
                _ ≤ 2 * (x : ℤ).natAbs := h2x_ge
            have hge_w := tnafPrefixCutAux_sound hw _ 0 W _ cut B (x : ℤ) (top + g - 1)
              hcut (by omega) hbmag_abs (by omega) ⟨(2 : ℤ) ^ v * d_last, hx_sub_B⟩ hsz_wide
            omega
      simp only [show ¬ (match tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
          (bwdNumNat neg' mag' v / 3) 0 W (bwdNumNat neg' mag' v / 3) with
          | some cut => if 3 ^ (w - 1) < 2 ^ v then cut + 1 else cut + w
          | none => top + C) ≤ top + w by omega, ↓reduceIte] at hFv
      have hFg := checkRangeFast_sound hFv hlast_p.1 (by omega)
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
      have hd_last_par : d_last.toNat % 2 ≠ mag' % 2 := by
        have h3odd : 3 ^ (top + g) % 2 = 1 := by
          have : 3 ^ (top + g) % 2 = (3 % 2) ^ (top + g) % 2 := Nat.pow_mod 3 _ 2
          simpa using this
        have hmul_mod : (d_last.toNat * 3 ^ (top + g)) % 2 = d_last.toNat % 2 := by
          rw [Nat.mul_mod, h3odd, mul_one, Nat.mod_mod]
        cases neg'
        · simp only [Bool.false_eq_true, ↓reduceIte] at hy_nat; omega
        · simp only [↓reduceIte] at hy_nat
          have hge : mag' ≤ d_last.toNat * 3 ^ (top + g) := by
            have hterm : ((d_last.toNat * 3 ^ (top + g) : ℕ) : ℤ) = (3 : ℤ) ^ (top + g) * d_last := by
              rw [Nat.cast_mul, Nat.cast_pow, hd_last_nat, mul_comm]; norm_num
            simp only [snVal, ↓reduceIte] at hval_A; omega
          omega
      have hFk := checkCop6_sound hFg (d := d_last.toNat) (by omega) hd_last_m3 hd_last_par
      rw [hy_nat, hx_div, hk_x, he_last, decide_eq_true_eq] at hFk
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
      checkTnafChunksNat_sound hw hW hC hv1 hv_lt hup_v
        (basePos := 0) (prevTop := t) (prevShift := 1) (prevOutTop := tnafTop w bOut) (gr := gr)
        hck_chunks hz hz_pos rfl hencB_len.symm (by omega) (by omega)
        (by omega) (by omega) (by omega) hgrC (by omega) (by omega) hbOut_ne (by simp) hencB
    rw [zero_add, ← hx_eq] at hreal'
    have hlen' : outRest'.length + 1 ≤ W := by
      have := (tRealizes_props hw hCw hreal').2.2.2.1; omega
    refine ⟨outD0', outRest', hreal', hlen', ?_⟩
    rw [hr_eq]; exact hrank'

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


/-! ## §4. One-Trillion-Drop (`v ≤ 40`, `2^40 = 1,099,511,627,776`) Weight-`3` Backward `tNAF_2` (`W ≤ 3`, `max = 20`) & Uniform Double Exact Minimax (`= 21` & `= 22`) -/

section OneTrillionWeightThreeTNAFTwo

-- tNAF_2 W<=3: w=2 C=29 W=3 Vmax=40 | nz=8956 ed=9587 max=20 nonempty_vs=[1, 2, 3, 4, 5, 6]
private def tnaf2W3Tree_L_L_L_L : RankBst := (.node 314846 2 (.node 2166 3 (.node 1719 1 (.node 1269 3 (.node 1187 4 (.node 1139 9 (.node 856 2 (.node 306 6 (.node 296 6 (.node 286 14 .leaf .leaf) .leaf) (.node 846 10 .leaf .leaf)) (.node 1129 7 (.node 1127 12 .leaf .leaf) (.node 1137 8 .leaf .leaf))) (.node 1167 8 (.node 1157 13 (.node 1149 12 (.node 1147 10 .leaf .leaf) .leaf) (.node 1159 7 .leaf .leaf)) (.node 1177 4 (.node 1169 3 .leaf .leaf) (.node 1179 3 .leaf .leaf)))) (.node 1229 3 (.node 1209 3 (.node 1199 3 (.node 1197 4 (.node 1189 3 .leaf .leaf) .leaf) (.node 1207 4 .leaf .leaf)) (.node 1219 3 (.node 1217 4 .leaf .leaf) (.node 1227 4 .leaf .leaf))) (.node 1249 3 (.node 1239 3 (.node 1237 4 .leaf .leaf) (.node 1247 4 .leaf .leaf)) (.node 1259 3 (.node 1257 4 .leaf .leaf) (.node 1267 4 .leaf .leaf))))) (.node 1359 3 (.node 1317 4 (.node 1297 4 (.node 1287 4 (.node 1279 3 (.node 1277 4 .leaf .leaf) .leaf) (.node 1289 3 .leaf .leaf)) (.node 1307 4 (.node 1299 3 .leaf .leaf) (.node 1309 3 .leaf .leaf))) (.node 1339 3 (.node 1329 3 (.node 1327 4 (.node 1319 3 .leaf .leaf) .leaf) (.node 1337 4 .leaf .leaf)) (.node 1349 3 (.node 1347 4 .leaf .leaf) (.node 1357 4 .leaf .leaf)))) (.node 1399 3 (.node 1387 4 (.node 1377 4 (.node 1369 3 (.node 1367 4 .leaf .leaf) .leaf) (.node 1379 3 .leaf .leaf)) (.node 1396 5 (.node 1389 3 .leaf .leaf) (.node 1397 4 .leaf .leaf))) (.node 1699 3 (.node 1689 9 (.node 1687 9 .leaf .leaf) (.node 1697 4 .leaf .leaf)) (.node 1709 1 (.node 1707 4 .leaf .leaf) (.node 1717 3 .leaf .leaf)))))) (.node 1897 2 (.node 1809 1 (.node 1767 2 (.node 1747 2 (.node 1737 2 (.node 1729 1 (.node 1727 2 .leaf .leaf) .leaf) (.node 1739 1 .leaf .leaf)) (.node 1757 2 (.node 1749 1 .leaf .leaf) (.node 1759 1 .leaf .leaf))) (.node 1789 1 (.node 1779 1 (.node 1777 2 (.node 1769 1 .leaf .leaf) .leaf) (.node 1787 2 .leaf .leaf)) (.node 1799 1 (.node 1797 2 .leaf .leaf) (.node 1807 2 .leaf .leaf)))) (.node 1857 2 (.node 1837 2 (.node 1827 2 (.node 1819 1 (.node 1817 2 .leaf .leaf) .leaf) (.node 1829 1 .leaf .leaf)) (.node 1847 2 (.node 1839 1 .leaf .leaf) (.node 1849 1 .leaf .leaf))) (.node 1877 2 (.node 1867 2 (.node 1859 1 .leaf .leaf) (.node 1869 1 .leaf .leaf)) (.node 1887 2 (.node 1879 1 .leaf .leaf) (.node 1889 1 .leaf .leaf))))) (.node 1996 5 (.node 1939 1 (.node 1919 1 (.node 1909 1 (.node 1907 2 (.node 1899 1 .leaf .leaf) .leaf) (.node 1917 2 .leaf .leaf)) (.node 1929 1 (.node 1927 2 .leaf .leaf) (.node 1937 2 .leaf .leaf))) (.node 1959 1 (.node 1956 2 (.node 1949 1 (.node 1947 2 .leaf .leaf) .leaf) (.node 1957 2 .leaf .leaf)) (.node 1976 10 (.node 1966 11 .leaf .leaf) (.node 1986 5 .leaf .leaf)))) (.node 2086 3 (.node 2046 3 (.node 2026 3 (.node 2016 3 (.node 2006 4 .leaf .leaf) .leaf) (.node 2036 3 .leaf .leaf)) (.node 2066 3 (.node 2056 3 .leaf .leaf) (.node 2076 3 .leaf .leaf))) (.node 2126 3 (.node 2106 3 (.node 2096 3 .leaf .leaf) (.node 2116 3 .leaf .leaf)) (.node 2146 3 (.node 2136 3 .leaf .leaf) (.node 2156 3 .leaf .leaf))))))) (.node 313899 1 (.node 2776 1 (.node 2606 1 (.node 2239 2 (.node 2216 3 (.node 2196 3 (.node 2186 3 (.node 2176 3 .leaf .leaf) .leaf) (.node 2206 3 .leaf .leaf)) (.node 2236 3 (.node 2226 3 .leaf .leaf) (.node 2237 2 .leaf .leaf))) (.node 2566 1 (.node 2546 3 (.node 2536 5 (.node 2526 13 .leaf .leaf) .leaf) (.node 2556 1 .leaf .leaf)) (.node 2586 1 (.node 2576 1 .leaf .leaf) (.node 2596 1 .leaf .leaf)))) (.node 2696 1 (.node 2656 1 (.node 2636 1 (.node 2626 1 (.node 2616 1 .leaf .leaf) .leaf) (.node 2646 1 .leaf .leaf)) (.node 2676 1 (.node 2666 1 .leaf .leaf) (.node 2686 1 .leaf .leaf))) (.node 2736 1 (.node 2716 1 (.node 2706 1 .leaf .leaf) (.node 2726 1 .leaf .leaf)) (.node 2756 1 (.node 2746 1 .leaf .leaf) (.node 2766 1 .leaf .leaf))))) (.node 83176 1 (.node 80936 2 (.node 79246 5 (.node 78686 4 (.node 2796 1 (.node 2786 1 .leaf .leaf) .leaf) (.node 78696 3 .leaf .leaf)) (.node 80366 9 (.node 80087 1 .leaf .leaf) (.node 80926 2 .leaf .leaf))) (.node 82046 1 (.node 81496 2 (.node 81486 2 (.node 80946 1 .leaf .leaf) .leaf) (.node 81506 1 .leaf .leaf)) (.node 82329 1 (.node 82327 1 .leaf .leaf) (.node 83166 1 .leaf .leaf)))) (.node 238296 2 (.node 237166 2 (.node 235496 5 (.node 235486 6 (.node 83736 1 .leaf .leaf) .leaf) (.node 236046 2 .leaf .leaf)) (.node 237736 1 (.node 237176 1 .leaf .leaf) (.node 238286 1 .leaf .leaf))) (.node 241086 1 (.node 240526 1 (.node 238846 1 .leaf .leaf) (.node 240536 1 .leaf .leaf)) (.node 313889 4 (.node 313887 6 .leaf .leaf) (.node 313897 6 .leaf .leaf)))))) (.node 314507 1 (.node 314077 1 (.node 313987 1 (.node 313947 1 (.node 313927 1 (.node 313917 1 (.node 313907 1 .leaf .leaf) .leaf) (.node 313937 1 .leaf .leaf)) (.node 313967 1 (.node 313957 1 .leaf .leaf) (.node 313977 1 .leaf .leaf))) (.node 314037 1 (.node 314017 1 (.node 314007 1 (.node 313997 1 .leaf .leaf) .leaf) (.node 314027 1 .leaf .leaf)) (.node 314057 1 (.node 314047 1 .leaf .leaf) (.node 314067 1 .leaf .leaf)))) (.node 314157 1 (.node 314127 1 (.node 314107 1 (.node 314097 1 (.node 314087 1 .leaf .leaf) .leaf) (.node 314117 1 .leaf .leaf)) (.node 314147 1 (.node 314137 1 .leaf .leaf) (.node 314156 2 .leaf .leaf))) (.node 314467 1 (.node 314449 4 (.node 314447 10 .leaf .leaf) (.node 314457 3 .leaf .leaf)) (.node 314487 1 (.node 314477 1 .leaf .leaf) (.node 314497 1 .leaf .leaf))))) (.node 314687 1 (.node 314597 1 (.node 314557 1 (.node 314537 1 (.node 314527 1 (.node 314517 1 .leaf .leaf) .leaf) (.node 314547 1 .leaf .leaf)) (.node 314577 1 (.node 314567 1 .leaf .leaf) (.node 314587 1 .leaf .leaf))) (.node 314647 1 (.node 314627 1 (.node 314617 1 (.node 314607 1 .leaf .leaf) .leaf) (.node 314637 1 .leaf .leaf)) (.node 314667 1 (.node 314657 1 .leaf .leaf) (.node 314677 1 .leaf .leaf)))) (.node 314766 2 (.node 314726 8 (.node 314716 1 (.node 314707 1 (.node 314697 1 .leaf .leaf) .leaf) (.node 314717 1 .leaf .leaf)) (.node 314746 4 (.node 314736 18 .leaf .leaf) (.node 314756 2 .leaf .leaf))) (.node 314806 2 (.node 314786 2 (.node 314776 2 .leaf .leaf) (.node 314796 2 .leaf .leaf)) (.node 314826 2 (.node 314816 2 .leaf .leaf) (.node 314836 2 .leaf .leaf)))))))) (.node 317536 4 (.node 315787 1 (.node 315466 1 (.node 315296 2 (.node 314936 2 (.node 314896 2 (.node 314876 2 (.node 314866 2 (.node 314856 2 .leaf .leaf) .leaf) (.node 314886 2 .leaf .leaf)) (.node 314916 2 (.node 314906 2 .leaf .leaf) (.node 314926 2 .leaf .leaf))) (.node 314986 2 (.node 314966 2 (.node 314956 2 (.node 314946 2 .leaf .leaf) .leaf) (.node 314976 2 .leaf .leaf)) (.node 314997 1 (.node 314996 2 .leaf .leaf) (.node 315286 6 .leaf .leaf)))) (.node 315386 1 (.node 315346 1 (.node 315326 1 (.node 315316 1 (.node 315306 1 .leaf .leaf) .leaf) (.node 315336 1 .leaf .leaf)) (.node 315366 1 (.node 315356 1 .leaf .leaf) (.node 315376 1 .leaf .leaf))) (.node 315426 1 (.node 315406 1 (.node 315396 1 .leaf .leaf) (.node 315416 1 .leaf .leaf)) (.node 315446 1 (.node 315436 1 .leaf .leaf) (.node 315456 1 .leaf .leaf))))) (.node 315617 1 (.node 315556 1 (.node 315516 1 (.node 315496 1 (.node 315486 1 (.node 315476 1 .leaf .leaf) .leaf) (.node 315506 1 .leaf .leaf)) (.node 315536 1 (.node 315526 1 .leaf .leaf) (.node 315546 1 .leaf .leaf))) (.node 315587 1 (.node 315569 2 (.node 315567 6 (.node 315557 1 .leaf .leaf) .leaf) (.node 315577 3 .leaf .leaf)) (.node 315599 1 (.node 315597 1 .leaf .leaf) (.node 315607 1 .leaf .leaf)))) (.node 315707 1 (.node 315667 1 (.node 315647 1 (.node 315637 1 (.node 315627 1 .leaf .leaf) .leaf) (.node 315657 1 .leaf .leaf)) (.node 315687 1 (.node 315677 1 .leaf .leaf) (.node 315697 1 .leaf .leaf))) (.node 315747 1 (.node 315727 1 (.node 315717 1 .leaf .leaf) (.node 315737 1 .leaf .leaf)) (.node 315767 1 (.node 315757 1 .leaf .leaf) (.node 315777 1 .leaf .leaf)))))) (.node 316387 1 (.node 316217 1 (.node 316137 1 (.node 315836 2 (.node 315817 1 (.node 315807 1 (.node 315797 1 .leaf .leaf) .leaf) (.node 315827 1 .leaf .leaf)) (.node 316127 3 (.node 315837 1 .leaf .leaf) (.node 316129 1 .leaf .leaf))) (.node 316177 1 (.node 316157 1 (.node 316147 1 (.node 316139 1 .leaf .leaf) .leaf) (.node 316167 1 .leaf .leaf)) (.node 316197 1 (.node 316187 1 .leaf .leaf) (.node 316207 1 .leaf .leaf)))) (.node 316307 1 (.node 316267 1 (.node 316247 1 (.node 316237 1 (.node 316227 1 .leaf .leaf) .leaf) (.node 316257 1 .leaf .leaf)) (.node 316287 1 (.node 316277 1 .leaf .leaf) (.node 316297 1 .leaf .leaf))) (.node 316347 1 (.node 316327 1 (.node 316317 1 .leaf .leaf) (.node 316337 1 .leaf .leaf)) (.node 316367 1 (.node 316357 1 .leaf .leaf) (.node 316377 1 .leaf .leaf))))) (.node 317377 1 (.node 317287 1 (.node 317249 2 (.node 316687 3 (.node 316397 1 (.node 316396 1 .leaf .leaf) .leaf) (.node 317247 5 .leaf .leaf)) (.node 317267 1 (.node 317257 2 .leaf .leaf) (.node 317277 1 .leaf .leaf))) (.node 317337 1 (.node 317317 1 (.node 317307 1 (.node 317297 1 .leaf .leaf) .leaf) (.node 317327 1 .leaf .leaf)) (.node 317357 1 (.node 317347 1 .leaf .leaf) (.node 317367 1 .leaf .leaf)))) (.node 317467 1 (.node 317427 1 (.node 317407 1 (.node 317397 1 (.node 317387 1 .leaf .leaf) .leaf) (.node 317417 1 .leaf .leaf)) (.node 317447 1 (.node 317437 1 .leaf .leaf) (.node 317457 1 .leaf .leaf))) (.node 317507 1 (.node 317487 1 (.node 317477 1 .leaf .leaf) (.node 317497 1 .leaf .leaf)) (.node 317517 1 (.node 317516 2 .leaf .leaf) (.node 317526 11 .leaf .leaf))))))) (.node 318487 1 (.node 318156 2 (.node 317716 2 (.node 317626 2 (.node 317586 2 (.node 317566 2 (.node 317556 2 (.node 317546 2 .leaf .leaf) .leaf) (.node 317576 2 .leaf .leaf)) (.node 317606 2 (.node 317596 2 .leaf .leaf) (.node 317616 2 .leaf .leaf))) (.node 317676 2 (.node 317656 2 (.node 317646 2 (.node 317636 2 .leaf .leaf) .leaf) (.node 317666 2 .leaf .leaf)) (.node 317696 2 (.node 317686 2 .leaf .leaf) (.node 317706 2 .leaf .leaf)))) (.node 317797 1 (.node 317766 2 (.node 317746 2 (.node 317736 2 (.node 317726 2 .leaf .leaf) .leaf) (.node 317756 2 .leaf .leaf)) (.node 317786 2 (.node 317776 2 .leaf .leaf) (.node 317796 2 .leaf .leaf))) (.node 318116 2 (.node 318096 4 (.node 318086 7 .leaf .leaf) (.node 318106 2 .leaf .leaf)) (.node 318136 2 (.node 318126 2 .leaf .leaf) (.node 318146 2 .leaf .leaf))))) (.node 318336 2 (.node 318246 2 (.node 318206 2 (.node 318186 2 (.node 318176 2 (.node 318166 2 .leaf .leaf) .leaf) (.node 318196 2 .leaf .leaf)) (.node 318226 2 (.node 318216 2 .leaf .leaf) (.node 318236 2 .leaf .leaf))) (.node 318296 2 (.node 318276 2 (.node 318266 2 (.node 318256 2 .leaf .leaf) .leaf) (.node 318286 2 .leaf .leaf)) (.node 318316 2 (.node 318306 2 .leaf .leaf) (.node 318326 2 .leaf .leaf)))) (.node 318407 1 (.node 318369 1 (.node 318357 1 (.node 318356 2 (.node 318346 2 .leaf .leaf) .leaf) (.node 318367 2 .leaf .leaf)) (.node 318387 1 (.node 318377 2 .leaf .leaf) (.node 318397 1 .leaf .leaf))) (.node 318447 1 (.node 318427 1 (.node 318417 1 .leaf .leaf) (.node 318437 1 .leaf .leaf)) (.node 318467 1 (.node 318457 1 .leaf .leaf) (.node 318477 1 .leaf .leaf)))))) (.node 320207 1 (.node 319487 5 (.node 318577 1 (.node 318537 1 (.node 318517 1 (.node 318507 1 (.node 318497 1 .leaf .leaf) .leaf) (.node 318527 1 .leaf .leaf)) (.node 318557 1 (.node 318547 1 .leaf .leaf) (.node 318567 1 .leaf .leaf))) (.node 318627 1 (.node 318607 1 (.node 318597 1 (.node 318587 1 .leaf .leaf) .leaf) (.node 318617 1 .leaf .leaf)) (.node 318637 1 (.node 318636 2 .leaf .leaf) (.node 318929 5 .leaf .leaf)))) (.node 320127 1 (.node 320087 1 (.node 320067 1 (.node 320057 1 (.node 320047 1 .leaf .leaf) .leaf) (.node 320077 1 .leaf .leaf)) (.node 320107 1 (.node 320097 1 .leaf .leaf) (.node 320117 1 .leaf .leaf))) (.node 320167 1 (.node 320147 1 (.node 320137 1 .leaf .leaf) (.node 320157 1 .leaf .leaf)) (.node 320187 1 (.node 320177 1 .leaf .leaf) (.node 320197 1 .leaf .leaf))))) (.node 320376 2 (.node 320297 1 (.node 320257 1 (.node 320237 1 (.node 320227 1 (.node 320217 1 .leaf .leaf) .leaf) (.node 320247 1 .leaf .leaf)) (.node 320277 1 (.node 320267 1 .leaf .leaf) (.node 320287 1 .leaf .leaf))) (.node 320336 3 (.node 320317 1 (.node 320316 1 (.node 320307 1 .leaf .leaf) .leaf) (.node 320326 6 .leaf .leaf)) (.node 320356 2 (.node 320346 2 .leaf .leaf) (.node 320366 2 .leaf .leaf)))) (.node 320466 2 (.node 320426 2 (.node 320406 2 (.node 320396 2 (.node 320386 2 .leaf .leaf) .leaf) (.node 320416 2 .leaf .leaf)) (.node 320446 2 (.node 320436 2 .leaf .leaf) (.node 320456 2 .leaf .leaf))) (.node 320506 2 (.node 320486 2 (.node 320476 2 .leaf .leaf) (.node 320496 2 .leaf .leaf)) (.node 320526 2 (.node 320516 2 .leaf .leaf) (.node 320536 2 .leaf .leaf)))))))))
private def tnaf2W3Tree_L_L_L_R : RankBst := (.node 326847 1 (.node 323836 2 (.node 322877 1 (.node 321157 1 (.node 320996 2 (.node 320906 2 (.node 320596 2 (.node 320576 2 (.node 320566 2 (.node 320556 2 .leaf .leaf) .leaf) (.node 320586 2 .leaf .leaf)) (.node 320886 3 (.node 320597 1 .leaf .leaf) (.node 320896 3 .leaf .leaf))) (.node 320956 2 (.node 320936 2 (.node 320926 2 (.node 320916 2 .leaf .leaf) .leaf) (.node 320946 2 .leaf .leaf)) (.node 320976 2 (.node 320966 2 .leaf .leaf) (.node 320986 2 .leaf .leaf)))) (.node 321086 2 (.node 321046 2 (.node 321026 2 (.node 321016 2 (.node 321006 2 .leaf .leaf) .leaf) (.node 321036 2 .leaf .leaf)) (.node 321066 2 (.node 321056 2 .leaf .leaf) (.node 321076 2 .leaf .leaf))) (.node 321126 2 (.node 321106 2 (.node 321096 2 .leaf .leaf) (.node 321116 2 .leaf .leaf)) (.node 321146 2 (.node 321136 2 .leaf .leaf) (.node 321156 2 .leaf .leaf))))) (.node 321337 1 (.node 321247 1 (.node 321207 1 (.node 321187 1 (.node 321177 1 (.node 321167 6 .leaf .leaf) .leaf) (.node 321197 1 .leaf .leaf)) (.node 321227 1 (.node 321217 1 .leaf .leaf) (.node 321237 1 .leaf .leaf))) (.node 321297 1 (.node 321277 1 (.node 321267 1 (.node 321257 1 .leaf .leaf) .leaf) (.node 321287 1 .leaf .leaf)) (.node 321317 1 (.node 321307 1 .leaf .leaf) (.node 321327 1 .leaf .leaf)))) (.node 321427 1 (.node 321387 1 (.node 321367 1 (.node 321357 1 (.node 321347 1 .leaf .leaf) .leaf) (.node 321377 1 .leaf .leaf)) (.node 321407 1 (.node 321397 1 .leaf .leaf) (.node 321417 1 .leaf .leaf))) (.node 322287 4 (.node 321437 1 (.node 321436 1 .leaf .leaf) (.node 321729 3 .leaf .leaf)) (.node 322857 1 (.node 322847 1 .leaf .leaf) (.node 322867 1 .leaf .leaf)))))) (.node 323216 2 (.node 323057 1 (.node 322967 1 (.node 322927 1 (.node 322907 1 (.node 322897 1 (.node 322887 1 .leaf .leaf) .leaf) (.node 322917 1 .leaf .leaf)) (.node 322947 1 (.node 322937 1 .leaf .leaf) (.node 322957 1 .leaf .leaf))) (.node 323017 1 (.node 322997 1 (.node 322987 1 (.node 322977 1 .leaf .leaf) .leaf) (.node 323007 1 .leaf .leaf)) (.node 323037 1 (.node 323027 1 .leaf .leaf) (.node 323047 1 .leaf .leaf)))) (.node 323136 2 (.node 323107 1 (.node 323087 1 (.node 323077 1 (.node 323067 1 .leaf .leaf) .leaf) (.node 323097 1 .leaf .leaf)) (.node 323117 1 (.node 323116 1 .leaf .leaf) (.node 323126 2 .leaf .leaf))) (.node 323176 2 (.node 323156 2 (.node 323146 2 .leaf .leaf) (.node 323166 2 .leaf .leaf)) (.node 323196 2 (.node 323186 2 .leaf .leaf) (.node 323206 2 .leaf .leaf))))) (.node 323396 2 (.node 323306 2 (.node 323266 2 (.node 323246 2 (.node 323236 2 (.node 323226 2 .leaf .leaf) .leaf) (.node 323256 2 .leaf .leaf)) (.node 323286 2 (.node 323276 2 .leaf .leaf) (.node 323296 2 .leaf .leaf))) (.node 323356 2 (.node 323336 2 (.node 323326 2 (.node 323316 2 .leaf .leaf) .leaf) (.node 323346 2 .leaf .leaf)) (.node 323376 2 (.node 323366 2 .leaf .leaf) (.node 323386 2 .leaf .leaf)))) (.node 323756 2 (.node 323716 2 (.node 323696 2 (.node 323686 7 (.node 323397 1 .leaf .leaf) .leaf) (.node 323706 2 .leaf .leaf)) (.node 323736 2 (.node 323726 2 .leaf .leaf) (.node 323746 2 .leaf .leaf))) (.node 323796 2 (.node 323776 2 (.node 323766 2 .leaf .leaf) (.node 323786 2 .leaf .leaf)) (.node 323816 2 (.node 323806 2 .leaf .leaf) (.node 323826 2 .leaf .leaf))))))) (.node 325897 1 (.node 324177 1 (.node 324007 1 (.node 323926 2 (.node 323886 2 (.node 323866 2 (.node 323856 2 (.node 323846 2 .leaf .leaf) .leaf) (.node 323876 2 .leaf .leaf)) (.node 323906 2 (.node 323896 2 .leaf .leaf) (.node 323916 2 .leaf .leaf))) (.node 323967 4 (.node 323956 2 (.node 323946 2 (.node 323936 2 .leaf .leaf) .leaf) (.node 323957 1 .leaf .leaf)) (.node 323987 1 (.node 323977 1 .leaf .leaf) (.node 323997 1 .leaf .leaf)))) (.node 324097 1 (.node 324057 1 (.node 324037 1 (.node 324027 1 (.node 324017 1 .leaf .leaf) .leaf) (.node 324047 1 .leaf .leaf)) (.node 324077 1 (.node 324067 1 .leaf .leaf) (.node 324087 1 .leaf .leaf))) (.node 324137 1 (.node 324117 1 (.node 324107 1 .leaf .leaf) (.node 324127 1 .leaf .leaf)) (.node 324157 1 (.node 324147 1 .leaf .leaf) (.node 324167 1 .leaf .leaf))))) (.node 325727 1 (.node 325087 3 (.node 324227 1 (.node 324207 1 (.node 324197 1 (.node 324187 1 .leaf .leaf) .leaf) (.node 324217 1 .leaf .leaf)) (.node 324237 1 (.node 324236 1 .leaf .leaf) (.node 324529 3 .leaf .leaf))) (.node 325687 1 (.node 325667 1 (.node 325657 1 (.node 325647 1 .leaf .leaf) .leaf) (.node 325677 1 .leaf .leaf)) (.node 325707 1 (.node 325697 1 .leaf .leaf) (.node 325717 1 .leaf .leaf)))) (.node 325817 1 (.node 325777 1 (.node 325757 1 (.node 325747 1 (.node 325737 1 .leaf .leaf) .leaf) (.node 325767 1 .leaf .leaf)) (.node 325797 1 (.node 325787 1 .leaf .leaf) (.node 325807 1 .leaf .leaf))) (.node 325857 1 (.node 325837 1 (.node 325827 1 .leaf .leaf) (.node 325847 1 .leaf .leaf)) (.node 325877 1 (.node 325867 1 .leaf .leaf) (.node 325887 1 .leaf .leaf)))))) (.node 326506 2 (.node 326066 2 (.node 325976 2 (.node 325936 2 (.node 325917 1 (.node 325916 1 (.node 325907 1 .leaf .leaf) .leaf) (.node 325926 2 .leaf .leaf)) (.node 325956 2 (.node 325946 2 .leaf .leaf) (.node 325966 2 .leaf .leaf))) (.node 326026 2 (.node 326006 2 (.node 325996 2 (.node 325986 2 .leaf .leaf) .leaf) (.node 326016 2 .leaf .leaf)) (.node 326046 2 (.node 326036 2 .leaf .leaf) (.node 326056 2 .leaf .leaf)))) (.node 326156 2 (.node 326116 2 (.node 326096 2 (.node 326086 2 (.node 326076 2 .leaf .leaf) .leaf) (.node 326106 2 .leaf .leaf)) (.node 326136 2 (.node 326126 2 .leaf .leaf) (.node 326146 2 .leaf .leaf))) (.node 326196 2 (.node 326176 2 (.node 326166 2 .leaf .leaf) (.node 326186 2 .leaf .leaf)) (.node 326486 5 (.node 326197 1 .leaf .leaf) (.node 326496 2 .leaf .leaf))))) (.node 326686 2 (.node 326596 2 (.node 326556 2 (.node 326536 2 (.node 326526 2 (.node 326516 2 .leaf .leaf) .leaf) (.node 326546 2 .leaf .leaf)) (.node 326576 2 (.node 326566 2 .leaf .leaf) (.node 326586 2 .leaf .leaf))) (.node 326646 2 (.node 326626 2 (.node 326616 2 (.node 326606 2 .leaf .leaf) .leaf) (.node 326636 2 .leaf .leaf)) (.node 326666 2 (.node 326656 2 .leaf .leaf) (.node 326676 2 .leaf .leaf)))) (.node 326767 4 (.node 326736 2 (.node 326716 2 (.node 326706 2 (.node 326696 2 .leaf .leaf) .leaf) (.node 326726 2 .leaf .leaf)) (.node 326756 2 (.node 326746 2 .leaf .leaf) (.node 326757 1 .leaf .leaf))) (.node 326807 1 (.node 326787 1 (.node 326777 1 .leaf .leaf) (.node 326797 1 .leaf .leaf)) (.node 326827 1 (.node 326817 1 .leaf .leaf) (.node 326837 1 .leaf .leaf)))))))) (.node 330687 3 (.node 328906 2 (.node 328567 1 (.node 327027 1 (.node 326937 1 (.node 326897 1 (.node 326877 1 (.node 326867 1 (.node 326857 1 .leaf .leaf) .leaf) (.node 326887 1 .leaf .leaf)) (.node 326917 1 (.node 326907 1 .leaf .leaf) (.node 326927 1 .leaf .leaf))) (.node 326987 1 (.node 326967 1 (.node 326957 1 (.node 326947 1 .leaf .leaf) .leaf) (.node 326977 1 .leaf .leaf)) (.node 327007 1 (.node 326997 1 .leaf .leaf) (.node 327017 1 .leaf .leaf)))) (.node 328487 1 (.node 328447 1 (.node 327329 3 (.node 327037 1 (.node 327036 1 .leaf .leaf) .leaf) (.node 327887 3 .leaf .leaf)) (.node 328467 1 (.node 328457 1 .leaf .leaf) (.node 328477 1 .leaf .leaf))) (.node 328527 1 (.node 328507 1 (.node 328497 1 .leaf .leaf) (.node 328517 1 .leaf .leaf)) (.node 328547 1 (.node 328537 1 .leaf .leaf) (.node 328557 1 .leaf .leaf))))) (.node 328736 2 (.node 328657 1 (.node 328617 1 (.node 328597 1 (.node 328587 1 (.node 328577 1 .leaf .leaf) .leaf) (.node 328607 1 .leaf .leaf)) (.node 328637 1 (.node 328627 1 .leaf .leaf) (.node 328647 1 .leaf .leaf))) (.node 328707 1 (.node 328687 1 (.node 328677 1 (.node 328667 1 .leaf .leaf) .leaf) (.node 328697 1 .leaf .leaf)) (.node 328717 1 (.node 328716 1 .leaf .leaf) (.node 328726 2 .leaf .leaf)))) (.node 328826 2 (.node 328786 2 (.node 328766 2 (.node 328756 2 (.node 328746 2 .leaf .leaf) .leaf) (.node 328776 2 .leaf .leaf)) (.node 328806 2 (.node 328796 2 .leaf .leaf) (.node 328816 2 .leaf .leaf))) (.node 328866 2 (.node 328846 2 (.node 328836 2 .leaf .leaf) (.node 328856 2 .leaf .leaf)) (.node 328886 2 (.node 328876 2 .leaf .leaf) (.node 328896 2 .leaf .leaf)))))) (.node 329526 2 (.node 329356 2 (.node 328996 2 (.node 328956 2 (.node 328936 2 (.node 328926 2 (.node 328916 2 .leaf .leaf) .leaf) (.node 328946 2 .leaf .leaf)) (.node 328976 2 (.node 328966 2 .leaf .leaf) (.node 328986 2 .leaf .leaf))) (.node 329316 2 (.node 329296 2 (.node 329286 5 (.node 328997 1 .leaf .leaf) .leaf) (.node 329306 2 .leaf .leaf)) (.node 329336 2 (.node 329326 2 .leaf .leaf) (.node 329346 2 .leaf .leaf)))) (.node 329446 2 (.node 329406 2 (.node 329386 2 (.node 329376 2 (.node 329366 2 .leaf .leaf) .leaf) (.node 329396 2 .leaf .leaf)) (.node 329426 2 (.node 329416 2 .leaf .leaf) (.node 329436 2 .leaf .leaf))) (.node 329486 2 (.node 329466 2 (.node 329456 2 .leaf .leaf) (.node 329476 2 .leaf .leaf)) (.node 329506 2 (.node 329496 2 .leaf .leaf) (.node 329516 2 .leaf .leaf))))) (.node 329697 1 (.node 329607 1 (.node 329567 4 (.node 329556 2 (.node 329546 2 (.node 329536 2 .leaf .leaf) .leaf) (.node 329557 1 .leaf .leaf)) (.node 329587 1 (.node 329577 1 .leaf .leaf) (.node 329597 1 .leaf .leaf))) (.node 329657 1 (.node 329637 1 (.node 329627 1 (.node 329617 1 .leaf .leaf) .leaf) (.node 329647 1 .leaf .leaf)) (.node 329677 1 (.node 329667 1 .leaf .leaf) (.node 329687 1 .leaf .leaf)))) (.node 329787 1 (.node 329747 1 (.node 329727 1 (.node 329717 1 (.node 329707 1 .leaf .leaf) .leaf) (.node 329737 1 .leaf .leaf)) (.node 329767 1 (.node 329757 1 .leaf .leaf) (.node 329777 1 .leaf .leaf))) (.node 329827 1 (.node 329807 1 (.node 329797 1 .leaf .leaf) (.node 329817 1 .leaf .leaf)) (.node 329837 1 (.node 329836 1 .leaf .leaf) (.node 330129 3 .leaf .leaf))))))) (.node 332196 2 (.node 331576 2 (.node 331417 1 (.node 331327 1 (.node 331287 1 (.node 331267 1 (.node 331257 1 (.node 331247 1 .leaf .leaf) .leaf) (.node 331277 1 .leaf .leaf)) (.node 331307 1 (.node 331297 1 .leaf .leaf) (.node 331317 1 .leaf .leaf))) (.node 331377 1 (.node 331357 1 (.node 331347 1 (.node 331337 1 .leaf .leaf) .leaf) (.node 331367 1 .leaf .leaf)) (.node 331397 1 (.node 331387 1 .leaf .leaf) (.node 331407 1 .leaf .leaf)))) (.node 331507 1 (.node 331467 1 (.node 331447 1 (.node 331437 1 (.node 331427 1 .leaf .leaf) .leaf) (.node 331457 1 .leaf .leaf)) (.node 331487 1 (.node 331477 1 .leaf .leaf) (.node 331497 1 .leaf .leaf))) (.node 331536 2 (.node 331517 1 (.node 331516 1 .leaf .leaf) (.node 331526 2 .leaf .leaf)) (.node 331556 2 (.node 331546 2 .leaf .leaf) (.node 331566 2 .leaf .leaf))))) (.node 331756 2 (.node 331666 2 (.node 331626 2 (.node 331606 2 (.node 331596 2 (.node 331586 2 .leaf .leaf) .leaf) (.node 331616 2 .leaf .leaf)) (.node 331646 2 (.node 331636 2 .leaf .leaf) (.node 331656 2 .leaf .leaf))) (.node 331716 2 (.node 331696 2 (.node 331686 2 (.node 331676 2 .leaf .leaf) .leaf) (.node 331706 2 .leaf .leaf)) (.node 331736 2 (.node 331726 2 .leaf .leaf) (.node 331746 2 .leaf .leaf)))) (.node 332116 2 (.node 331797 1 (.node 331786 2 (.node 331776 2 (.node 331766 2 .leaf .leaf) .leaf) (.node 331796 2 .leaf .leaf)) (.node 332096 2 (.node 332086 5 .leaf .leaf) (.node 332106 2 .leaf .leaf))) (.node 332156 2 (.node 332136 2 (.node 332126 2 .leaf .leaf) (.node 332146 2 .leaf .leaf)) (.node 332176 2 (.node 332166 2 .leaf .leaf) (.node 332186 2 .leaf .leaf)))))) (.node 332537 1 (.node 332367 4 (.node 332286 2 (.node 332246 2 (.node 332226 2 (.node 332216 2 (.node 332206 2 .leaf .leaf) .leaf) (.node 332236 2 .leaf .leaf)) (.node 332266 2 (.node 332256 2 .leaf .leaf) (.node 332276 2 .leaf .leaf))) (.node 332336 2 (.node 332316 2 (.node 332306 2 (.node 332296 2 .leaf .leaf) .leaf) (.node 332326 2 .leaf .leaf)) (.node 332356 2 (.node 332346 2 .leaf .leaf) (.node 332357 1 .leaf .leaf)))) (.node 332457 1 (.node 332417 1 (.node 332397 1 (.node 332387 1 (.node 332377 1 .leaf .leaf) .leaf) (.node 332407 1 .leaf .leaf)) (.node 332437 1 (.node 332427 1 .leaf .leaf) (.node 332447 1 .leaf .leaf))) (.node 332497 1 (.node 332477 1 (.node 332467 1 .leaf .leaf) (.node 332487 1 .leaf .leaf)) (.node 332517 1 (.node 332507 1 .leaf .leaf) (.node 332527 1 .leaf .leaf))))) (.node 334087 1 (.node 332627 1 (.node 332587 1 (.node 332567 1 (.node 332557 1 (.node 332547 1 .leaf .leaf) .leaf) (.node 332577 1 .leaf .leaf)) (.node 332607 1 (.node 332597 1 .leaf .leaf) (.node 332617 1 .leaf .leaf))) (.node 334047 1 (.node 332929 3 (.node 332637 1 (.node 332636 1 .leaf .leaf) .leaf) (.node 333487 3 .leaf .leaf)) (.node 334067 1 (.node 334057 1 .leaf .leaf) (.node 334077 1 .leaf .leaf)))) (.node 334177 1 (.node 334137 1 (.node 334117 1 (.node 334107 1 (.node 334097 1 .leaf .leaf) .leaf) (.node 334127 1 .leaf .leaf)) (.node 334157 1 (.node 334147 1 .leaf .leaf) (.node 334167 1 .leaf .leaf))) (.node 334217 1 (.node 334197 1 (.node 334187 1 .leaf .leaf) (.node 334207 1 .leaf .leaf)) (.node 334237 1 (.node 334227 1 .leaf .leaf) (.node 334247 1 .leaf .leaf)))))))))
private def tnaf2W3Tree_L_L_R_L : RankBst := (.node 340556 2 (.node 337266 2 (.node 335207 1 (.node 334596 2 (.node 334426 2 (.node 334336 2 (.node 334307 1 (.node 334287 1 (.node 334277 1 (.node 334267 1 .leaf .leaf) .leaf) (.node 334297 1 .leaf .leaf)) (.node 334317 1 (.node 334316 1 .leaf .leaf) (.node 334326 2 .leaf .leaf))) (.node 334386 2 (.node 334366 2 (.node 334356 2 (.node 334346 2 .leaf .leaf) .leaf) (.node 334376 2 .leaf .leaf)) (.node 334406 2 (.node 334396 2 .leaf .leaf) (.node 334416 2 .leaf .leaf)))) (.node 334516 2 (.node 334476 2 (.node 334456 2 (.node 334446 2 (.node 334436 2 .leaf .leaf) .leaf) (.node 334466 2 .leaf .leaf)) (.node 334496 2 (.node 334486 2 .leaf .leaf) (.node 334506 2 .leaf .leaf))) (.node 334556 2 (.node 334536 2 (.node 334526 2 .leaf .leaf) (.node 334546 2 .leaf .leaf)) (.node 334576 2 (.node 334566 2 .leaf .leaf) (.node 334586 2 .leaf .leaf))))) (.node 335046 2 (.node 334956 2 (.node 334916 2 (.node 334896 2 (.node 334886 5 (.node 334597 1 .leaf .leaf) .leaf) (.node 334906 2 .leaf .leaf)) (.node 334936 2 (.node 334926 2 .leaf .leaf) (.node 334946 2 .leaf .leaf))) (.node 335006 2 (.node 334986 2 (.node 334976 2 (.node 334966 2 .leaf .leaf) .leaf) (.node 334996 2 .leaf .leaf)) (.node 335026 2 (.node 335016 2 .leaf .leaf) (.node 335036 2 .leaf .leaf)))) (.node 335136 2 (.node 335096 2 (.node 335076 2 (.node 335066 2 (.node 335056 2 .leaf .leaf) .leaf) (.node 335086 2 .leaf .leaf)) (.node 335116 2 (.node 335106 2 .leaf .leaf) (.node 335126 2 .leaf .leaf))) (.node 335167 4 (.node 335156 2 (.node 335146 2 .leaf .leaf) (.node 335157 1 .leaf .leaf)) (.node 335187 1 (.node 335177 1 .leaf .leaf) (.node 335197 1 .leaf .leaf)))))) (.node 336927 1 (.node 335387 1 (.node 335297 1 (.node 335257 1 (.node 335237 1 (.node 335227 1 (.node 335217 1 .leaf .leaf) .leaf) (.node 335247 1 .leaf .leaf)) (.node 335277 1 (.node 335267 1 .leaf .leaf) (.node 335287 1 .leaf .leaf))) (.node 335347 1 (.node 335327 1 (.node 335317 1 (.node 335307 1 .leaf .leaf) .leaf) (.node 335337 1 .leaf .leaf)) (.node 335367 1 (.node 335357 1 .leaf .leaf) (.node 335377 1 .leaf .leaf)))) (.node 336847 1 (.node 335436 1 (.node 335417 1 (.node 335407 1 (.node 335397 1 .leaf .leaf) .leaf) (.node 335427 1 .leaf .leaf)) (.node 335729 3 (.node 335437 1 .leaf .leaf) (.node 336287 3 .leaf .leaf))) (.node 336887 1 (.node 336867 1 (.node 336857 1 .leaf .leaf) (.node 336877 1 .leaf .leaf)) (.node 336907 1 (.node 336897 1 .leaf .leaf) (.node 336917 1 .leaf .leaf))))) (.node 337107 1 (.node 337017 1 (.node 336977 1 (.node 336957 1 (.node 336947 1 (.node 336937 1 .leaf .leaf) .leaf) (.node 336967 1 .leaf .leaf)) (.node 336997 1 (.node 336987 1 .leaf .leaf) (.node 337007 1 .leaf .leaf))) (.node 337067 1 (.node 337047 1 (.node 337037 1 (.node 337027 1 .leaf .leaf) .leaf) (.node 337057 1 .leaf .leaf)) (.node 337087 1 (.node 337077 1 .leaf .leaf) (.node 337097 1 .leaf .leaf)))) (.node 337186 2 (.node 337146 2 (.node 337126 2 (.node 337117 1 (.node 337116 1 .leaf .leaf) .leaf) (.node 337136 2 .leaf .leaf)) (.node 337166 2 (.node 337156 2 .leaf .leaf) (.node 337176 2 .leaf .leaf))) (.node 337226 2 (.node 337206 2 (.node 337196 2 .leaf .leaf) (.node 337216 2 .leaf .leaf)) (.node 337246 2 (.node 337236 2 .leaf .leaf) (.node 337256 2 .leaf .leaf))))))) (.node 338227 1 (.node 337886 2 (.node 337716 2 (.node 337356 2 (.node 337316 2 (.node 337296 2 (.node 337286 2 (.node 337276 2 .leaf .leaf) .leaf) (.node 337306 2 .leaf .leaf)) (.node 337336 2 (.node 337326 2 .leaf .leaf) (.node 337346 2 .leaf .leaf))) (.node 337397 1 (.node 337386 2 (.node 337376 2 (.node 337366 2 .leaf .leaf) .leaf) (.node 337396 2 .leaf .leaf)) (.node 337696 2 (.node 337686 5 .leaf .leaf) (.node 337706 2 .leaf .leaf)))) (.node 337806 2 (.node 337766 2 (.node 337746 2 (.node 337736 2 (.node 337726 2 .leaf .leaf) .leaf) (.node 337756 2 .leaf .leaf)) (.node 337786 2 (.node 337776 2 .leaf .leaf) (.node 337796 2 .leaf .leaf))) (.node 337846 2 (.node 337826 2 (.node 337816 2 .leaf .leaf) (.node 337836 2 .leaf .leaf)) (.node 337866 2 (.node 337856 2 .leaf .leaf) (.node 337876 2 .leaf .leaf))))) (.node 338057 1 (.node 337967 4 (.node 337936 2 (.node 337916 2 (.node 337906 2 (.node 337896 2 .leaf .leaf) .leaf) (.node 337926 2 .leaf .leaf)) (.node 337956 2 (.node 337946 2 .leaf .leaf) (.node 337957 1 .leaf .leaf))) (.node 338017 1 (.node 337997 1 (.node 337987 1 (.node 337977 1 .leaf .leaf) .leaf) (.node 338007 1 .leaf .leaf)) (.node 338037 1 (.node 338027 1 .leaf .leaf) (.node 338047 1 .leaf .leaf)))) (.node 338147 1 (.node 338107 1 (.node 338087 1 (.node 338077 1 (.node 338067 1 .leaf .leaf) .leaf) (.node 338097 1 .leaf .leaf)) (.node 338127 1 (.node 338117 1 .leaf .leaf) (.node 338137 1 .leaf .leaf))) (.node 338187 1 (.node 338167 1 (.node 338157 1 .leaf .leaf) (.node 338177 1 .leaf .leaf)) (.node 338207 1 (.node 338197 1 .leaf .leaf) (.node 338217 1 .leaf .leaf)))))) (.node 339936 2 (.node 339777 1 (.node 339687 1 (.node 339647 1 (.node 338529 3 (.node 338237 1 (.node 338236 1 .leaf .leaf) .leaf) (.node 339087 3 .leaf .leaf)) (.node 339667 1 (.node 339657 1 .leaf .leaf) (.node 339677 1 .leaf .leaf))) (.node 339737 1 (.node 339717 1 (.node 339707 1 (.node 339697 1 .leaf .leaf) .leaf) (.node 339727 1 .leaf .leaf)) (.node 339757 1 (.node 339747 1 .leaf .leaf) (.node 339767 1 .leaf .leaf)))) (.node 339867 1 (.node 339827 1 (.node 339807 1 (.node 339797 1 (.node 339787 1 .leaf .leaf) .leaf) (.node 339817 1 .leaf .leaf)) (.node 339847 1 (.node 339837 1 .leaf .leaf) (.node 339857 1 .leaf .leaf))) (.node 339907 1 (.node 339887 1 (.node 339877 1 .leaf .leaf) (.node 339897 1 .leaf .leaf)) (.node 339917 1 (.node 339916 1 .leaf .leaf) (.node 339926 2 .leaf .leaf))))) (.node 340116 2 (.node 340026 2 (.node 339986 2 (.node 339966 2 (.node 339956 2 (.node 339946 2 .leaf .leaf) .leaf) (.node 339976 2 .leaf .leaf)) (.node 340006 2 (.node 339996 2 .leaf .leaf) (.node 340016 2 .leaf .leaf))) (.node 340076 2 (.node 340056 2 (.node 340046 2 (.node 340036 2 .leaf .leaf) .leaf) (.node 340066 2 .leaf .leaf)) (.node 340096 2 (.node 340086 2 .leaf .leaf) (.node 340106 2 .leaf .leaf)))) (.node 340197 1 (.node 340166 2 (.node 340146 2 (.node 340136 2 (.node 340126 2 .leaf .leaf) .leaf) (.node 340156 2 .leaf .leaf)) (.node 340186 2 (.node 340176 2 .leaf .leaf) (.node 340196 2 .leaf .leaf))) (.node 340516 2 (.node 340496 2 (.node 340486 5 .leaf .leaf) (.node 340506 2 .leaf .leaf)) (.node 340536 2 (.node 340526 2 .leaf .leaf) (.node 340546 2 .leaf .leaf)))))))) (.node 343567 4 (.node 342617 1 (.node 340897 1 (.node 340736 2 (.node 340646 2 (.node 340606 2 (.node 340586 2 (.node 340576 2 (.node 340566 2 .leaf .leaf) .leaf) (.node 340596 2 .leaf .leaf)) (.node 340626 2 (.node 340616 2 .leaf .leaf) (.node 340636 2 .leaf .leaf))) (.node 340696 2 (.node 340676 2 (.node 340666 2 (.node 340656 2 .leaf .leaf) .leaf) (.node 340686 2 .leaf .leaf)) (.node 340716 2 (.node 340706 2 .leaf .leaf) (.node 340726 2 .leaf .leaf)))) (.node 340817 1 (.node 340777 1 (.node 340757 1 (.node 340756 2 (.node 340746 2 .leaf .leaf) .leaf) (.node 340767 4 .leaf .leaf)) (.node 340797 1 (.node 340787 1 .leaf .leaf) (.node 340807 1 .leaf .leaf))) (.node 340857 1 (.node 340837 1 (.node 340827 1 .leaf .leaf) (.node 340847 1 .leaf .leaf)) (.node 340877 1 (.node 340867 1 .leaf .leaf) (.node 340887 1 .leaf .leaf))))) (.node 342447 1 (.node 340987 1 (.node 340947 1 (.node 340927 1 (.node 340917 1 (.node 340907 1 .leaf .leaf) .leaf) (.node 340937 1 .leaf .leaf)) (.node 340967 1 (.node 340957 1 .leaf .leaf) (.node 340977 1 .leaf .leaf))) (.node 341036 1 (.node 341017 1 (.node 341007 1 (.node 340997 1 .leaf .leaf) .leaf) (.node 341027 1 .leaf .leaf)) (.node 341329 3 (.node 341037 1 .leaf .leaf) (.node 341887 3 .leaf .leaf)))) (.node 342537 1 (.node 342497 1 (.node 342477 1 (.node 342467 1 (.node 342457 1 .leaf .leaf) .leaf) (.node 342487 1 .leaf .leaf)) (.node 342517 1 (.node 342507 1 .leaf .leaf) (.node 342527 1 .leaf .leaf))) (.node 342577 1 (.node 342557 1 (.node 342547 1 .leaf .leaf) (.node 342567 1 .leaf .leaf)) (.node 342597 1 (.node 342587 1 .leaf .leaf) (.node 342607 1 .leaf .leaf)))))) (.node 342956 2 (.node 342786 2 (.node 342707 1 (.node 342667 1 (.node 342647 1 (.node 342637 1 (.node 342627 1 .leaf .leaf) .leaf) (.node 342657 1 .leaf .leaf)) (.node 342687 1 (.node 342677 1 .leaf .leaf) (.node 342697 1 .leaf .leaf))) (.node 342746 2 (.node 342726 2 (.node 342717 1 (.node 342716 1 .leaf .leaf) .leaf) (.node 342736 2 .leaf .leaf)) (.node 342766 2 (.node 342756 2 .leaf .leaf) (.node 342776 2 .leaf .leaf)))) (.node 342876 2 (.node 342836 2 (.node 342816 2 (.node 342806 2 (.node 342796 2 .leaf .leaf) .leaf) (.node 342826 2 .leaf .leaf)) (.node 342856 2 (.node 342846 2 .leaf .leaf) (.node 342866 2 .leaf .leaf))) (.node 342916 2 (.node 342896 2 (.node 342886 2 .leaf .leaf) (.node 342906 2 .leaf .leaf)) (.node 342936 2 (.node 342926 2 .leaf .leaf) (.node 342946 2 .leaf .leaf))))) (.node 343406 2 (.node 343316 2 (.node 342997 1 (.node 342986 2 (.node 342976 2 (.node 342966 2 .leaf .leaf) .leaf) (.node 342996 2 .leaf .leaf)) (.node 343296 2 (.node 343286 5 .leaf .leaf) (.node 343306 2 .leaf .leaf))) (.node 343366 2 (.node 343346 2 (.node 343336 2 (.node 343326 2 .leaf .leaf) .leaf) (.node 343356 2 .leaf .leaf)) (.node 343386 2 (.node 343376 2 .leaf .leaf) (.node 343396 2 .leaf .leaf)))) (.node 343496 2 (.node 343456 2 (.node 343436 2 (.node 343426 2 (.node 343416 2 .leaf .leaf) .leaf) (.node 343446 2 .leaf .leaf)) (.node 343476 2 (.node 343466 2 .leaf .leaf) (.node 343486 2 .leaf .leaf))) (.node 343536 2 (.node 343516 2 (.node 343506 2 .leaf .leaf) (.node 343526 2 .leaf .leaf)) (.node 343556 2 (.node 343546 2 .leaf .leaf) (.node 343557 1 .leaf .leaf))))))) (.node 345626 2 (.node 345287 1 (.node 343747 1 (.node 343657 1 (.node 343617 1 (.node 343597 1 (.node 343587 1 (.node 343577 1 .leaf .leaf) .leaf) (.node 343607 1 .leaf .leaf)) (.node 343637 1 (.node 343627 1 .leaf .leaf) (.node 343647 1 .leaf .leaf))) (.node 343707 1 (.node 343687 1 (.node 343677 1 (.node 343667 1 .leaf .leaf) .leaf) (.node 343697 1 .leaf .leaf)) (.node 343727 1 (.node 343717 1 .leaf .leaf) (.node 343737 1 .leaf .leaf)))) (.node 343836 1 (.node 343797 1 (.node 343777 1 (.node 343767 1 (.node 343757 1 .leaf .leaf) .leaf) (.node 343787 1 .leaf .leaf)) (.node 343817 1 (.node 343807 1 .leaf .leaf) (.node 343827 1 .leaf .leaf))) (.node 345247 1 (.node 344129 3 (.node 343837 1 .leaf .leaf) (.node 344687 3 .leaf .leaf)) (.node 345267 1 (.node 345257 1 .leaf .leaf) (.node 345277 1 .leaf .leaf))))) (.node 345467 1 (.node 345377 1 (.node 345337 1 (.node 345317 1 (.node 345307 1 (.node 345297 1 .leaf .leaf) .leaf) (.node 345327 1 .leaf .leaf)) (.node 345357 1 (.node 345347 1 .leaf .leaf) (.node 345367 1 .leaf .leaf))) (.node 345427 1 (.node 345407 1 (.node 345397 1 (.node 345387 1 .leaf .leaf) .leaf) (.node 345417 1 .leaf .leaf)) (.node 345447 1 (.node 345437 1 .leaf .leaf) (.node 345457 1 .leaf .leaf)))) (.node 345546 2 (.node 345516 1 (.node 345497 1 (.node 345487 1 (.node 345477 1 .leaf .leaf) .leaf) (.node 345507 1 .leaf .leaf)) (.node 345526 2 (.node 345517 1 .leaf .leaf) (.node 345536 2 .leaf .leaf))) (.node 345586 2 (.node 345566 2 (.node 345556 2 .leaf .leaf) (.node 345576 2 .leaf .leaf)) (.node 345606 2 (.node 345596 2 .leaf .leaf) (.node 345616 2 .leaf .leaf)))))) (.node 346246 2 (.node 345797 1 (.node 345716 2 (.node 345676 2 (.node 345656 2 (.node 345646 2 (.node 345636 2 .leaf .leaf) .leaf) (.node 345666 2 .leaf .leaf)) (.node 345696 2 (.node 345686 2 .leaf .leaf) (.node 345706 2 .leaf .leaf))) (.node 345766 2 (.node 345746 2 (.node 345736 2 (.node 345726 2 .leaf .leaf) .leaf) (.node 345756 2 .leaf .leaf)) (.node 345786 2 (.node 345776 2 .leaf .leaf) (.node 345796 2 .leaf .leaf)))) (.node 346166 2 (.node 346126 2 (.node 346106 2 (.node 346096 2 (.node 346086 5 .leaf .leaf) .leaf) (.node 346116 2 .leaf .leaf)) (.node 346146 2 (.node 346136 2 .leaf .leaf) (.node 346156 2 .leaf .leaf))) (.node 346206 2 (.node 346186 2 (.node 346176 2 .leaf .leaf) (.node 346196 2 .leaf .leaf)) (.node 346226 2 (.node 346216 2 .leaf .leaf) (.node 346236 2 .leaf .leaf))))) (.node 346417 1 (.node 346336 2 (.node 346296 2 (.node 346276 2 (.node 346266 2 (.node 346256 2 .leaf .leaf) .leaf) (.node 346286 2 .leaf .leaf)) (.node 346316 2 (.node 346306 2 .leaf .leaf) (.node 346326 2 .leaf .leaf))) (.node 346377 1 (.node 346357 1 (.node 346356 2 (.node 346346 2 .leaf .leaf) .leaf) (.node 346367 4 .leaf .leaf)) (.node 346397 1 (.node 346387 1 .leaf .leaf) (.node 346407 1 .leaf .leaf)))) (.node 346507 1 (.node 346467 1 (.node 346447 1 (.node 346437 1 (.node 346427 1 .leaf .leaf) .leaf) (.node 346457 1 .leaf .leaf)) (.node 346487 1 (.node 346477 1 .leaf .leaf) (.node 346497 1 .leaf .leaf))) (.node 346547 1 (.node 346527 1 (.node 346517 1 .leaf .leaf) (.node 346537 1 .leaf .leaf)) (.node 346567 1 (.node 346557 1 .leaf .leaf) (.node 346577 1 .leaf .leaf)))))))))
private def tnaf2W3Tree_L_L_R_R : RankBst := (.node 353986 2 (.node 350977 1 (.node 348916 2 (.node 348307 1 (.node 348137 1 (.node 348047 1 (.node 346636 1 (.node 346617 1 (.node 346607 1 (.node 346597 1 .leaf .leaf) .leaf) (.node 346627 1 .leaf .leaf)) (.node 346929 3 (.node 346637 1 .leaf .leaf) (.node 347487 3 .leaf .leaf))) (.node 348097 1 (.node 348077 1 (.node 348067 1 (.node 348057 1 .leaf .leaf) .leaf) (.node 348087 1 .leaf .leaf)) (.node 348117 1 (.node 348107 1 .leaf .leaf) (.node 348127 1 .leaf .leaf)))) (.node 348227 1 (.node 348187 1 (.node 348167 1 (.node 348157 1 (.node 348147 1 .leaf .leaf) .leaf) (.node 348177 1 .leaf .leaf)) (.node 348207 1 (.node 348197 1 .leaf .leaf) (.node 348217 1 .leaf .leaf))) (.node 348267 1 (.node 348247 1 (.node 348237 1 .leaf .leaf) (.node 348257 1 .leaf .leaf)) (.node 348287 1 (.node 348277 1 .leaf .leaf) (.node 348297 1 .leaf .leaf))))) (.node 348476 2 (.node 348386 2 (.node 348346 2 (.node 348326 2 (.node 348317 1 (.node 348316 1 .leaf .leaf) .leaf) (.node 348336 2 .leaf .leaf)) (.node 348366 2 (.node 348356 2 .leaf .leaf) (.node 348376 2 .leaf .leaf))) (.node 348436 2 (.node 348416 2 (.node 348406 2 (.node 348396 2 .leaf .leaf) .leaf) (.node 348426 2 .leaf .leaf)) (.node 348456 2 (.node 348446 2 .leaf .leaf) (.node 348466 2 .leaf .leaf)))) (.node 348566 2 (.node 348526 2 (.node 348506 2 (.node 348496 2 (.node 348486 2 .leaf .leaf) .leaf) (.node 348516 2 .leaf .leaf)) (.node 348546 2 (.node 348536 2 .leaf .leaf) (.node 348556 2 .leaf .leaf))) (.node 348597 1 (.node 348586 2 (.node 348576 2 .leaf .leaf) (.node 348596 2 .leaf .leaf)) (.node 348896 2 (.node 348886 5 .leaf .leaf) (.node 348906 2 .leaf .leaf)))))) (.node 349257 1 (.node 349096 2 (.node 349006 2 (.node 348966 2 (.node 348946 2 (.node 348936 2 (.node 348926 2 .leaf .leaf) .leaf) (.node 348956 2 .leaf .leaf)) (.node 348986 2 (.node 348976 2 .leaf .leaf) (.node 348996 2 .leaf .leaf))) (.node 349056 2 (.node 349036 2 (.node 349026 2 (.node 349016 2 .leaf .leaf) .leaf) (.node 349046 2 .leaf .leaf)) (.node 349076 2 (.node 349066 2 .leaf .leaf) (.node 349086 2 .leaf .leaf)))) (.node 349177 1 (.node 349146 2 (.node 349126 2 (.node 349116 2 (.node 349106 2 .leaf .leaf) .leaf) (.node 349136 2 .leaf .leaf)) (.node 349157 1 (.node 349156 2 .leaf .leaf) (.node 349167 4 .leaf .leaf))) (.node 349217 1 (.node 349197 1 (.node 349187 1 .leaf .leaf) (.node 349207 1 .leaf .leaf)) (.node 349237 1 (.node 349227 1 .leaf .leaf) (.node 349247 1 .leaf .leaf))))) (.node 349436 1 (.node 349347 1 (.node 349307 1 (.node 349287 1 (.node 349277 1 (.node 349267 1 .leaf .leaf) .leaf) (.node 349297 1 .leaf .leaf)) (.node 349327 1 (.node 349317 1 .leaf .leaf) (.node 349337 1 .leaf .leaf))) (.node 349397 1 (.node 349377 1 (.node 349367 1 (.node 349357 1 .leaf .leaf) .leaf) (.node 349387 1 .leaf .leaf)) (.node 349417 1 (.node 349407 1 .leaf .leaf) (.node 349427 1 .leaf .leaf)))) (.node 350897 1 (.node 350857 1 (.node 350287 3 (.node 349729 3 (.node 349437 1 .leaf .leaf) .leaf) (.node 350847 1 .leaf .leaf)) (.node 350877 1 (.node 350867 1 .leaf .leaf) (.node 350887 1 .leaf .leaf))) (.node 350937 1 (.node 350917 1 (.node 350907 1 .leaf .leaf) (.node 350927 1 .leaf .leaf)) (.node 350957 1 (.node 350947 1 .leaf .leaf) (.node 350967 1 .leaf .leaf))))))) (.node 351936 2 (.node 351316 2 (.node 351146 2 (.node 351067 1 (.node 351027 1 (.node 351007 1 (.node 350997 1 (.node 350987 1 .leaf .leaf) .leaf) (.node 351017 1 .leaf .leaf)) (.node 351047 1 (.node 351037 1 .leaf .leaf) (.node 351057 1 .leaf .leaf))) (.node 351116 1 (.node 351097 1 (.node 351087 1 (.node 351077 1 .leaf .leaf) .leaf) (.node 351107 1 .leaf .leaf)) (.node 351126 2 (.node 351117 1 .leaf .leaf) (.node 351136 2 .leaf .leaf)))) (.node 351236 2 (.node 351196 2 (.node 351176 2 (.node 351166 2 (.node 351156 2 .leaf .leaf) .leaf) (.node 351186 2 .leaf .leaf)) (.node 351216 2 (.node 351206 2 .leaf .leaf) (.node 351226 2 .leaf .leaf))) (.node 351276 2 (.node 351256 2 (.node 351246 2 .leaf .leaf) (.node 351266 2 .leaf .leaf)) (.node 351296 2 (.node 351286 2 .leaf .leaf) (.node 351306 2 .leaf .leaf))))) (.node 351766 2 (.node 351397 1 (.node 351366 2 (.node 351346 2 (.node 351336 2 (.node 351326 2 .leaf .leaf) .leaf) (.node 351356 2 .leaf .leaf)) (.node 351386 2 (.node 351376 2 .leaf .leaf) (.node 351396 2 .leaf .leaf))) (.node 351726 2 (.node 351706 2 (.node 351696 2 (.node 351686 5 .leaf .leaf) .leaf) (.node 351716 2 .leaf .leaf)) (.node 351746 2 (.node 351736 2 .leaf .leaf) (.node 351756 2 .leaf .leaf)))) (.node 351856 2 (.node 351816 2 (.node 351796 2 (.node 351786 2 (.node 351776 2 .leaf .leaf) .leaf) (.node 351806 2 .leaf .leaf)) (.node 351836 2 (.node 351826 2 .leaf .leaf) (.node 351846 2 .leaf .leaf))) (.node 351896 2 (.node 351876 2 (.node 351866 2 .leaf .leaf) (.node 351886 2 .leaf .leaf)) (.node 351916 2 (.node 351906 2 .leaf .leaf) (.node 351926 2 .leaf .leaf)))))) (.node 353647 1 (.node 352107 1 (.node 352017 1 (.node 351977 1 (.node 351957 1 (.node 351956 2 (.node 351946 2 .leaf .leaf) .leaf) (.node 351967 4 .leaf .leaf)) (.node 351997 1 (.node 351987 1 .leaf .leaf) (.node 352007 1 .leaf .leaf))) (.node 352067 1 (.node 352047 1 (.node 352037 1 (.node 352027 1 .leaf .leaf) .leaf) (.node 352057 1 .leaf .leaf)) (.node 352087 1 (.node 352077 1 .leaf .leaf) (.node 352097 1 .leaf .leaf)))) (.node 352197 1 (.node 352157 1 (.node 352137 1 (.node 352127 1 (.node 352117 1 .leaf .leaf) .leaf) (.node 352147 1 .leaf .leaf)) (.node 352177 1 (.node 352167 1 .leaf .leaf) (.node 352187 1 .leaf .leaf))) (.node 352236 1 (.node 352217 1 (.node 352207 1 .leaf .leaf) (.node 352227 1 .leaf .leaf)) (.node 352529 3 (.node 352237 1 .leaf .leaf) (.node 353087 3 .leaf .leaf))))) (.node 353827 1 (.node 353737 1 (.node 353697 1 (.node 353677 1 (.node 353667 1 (.node 353657 1 .leaf .leaf) .leaf) (.node 353687 1 .leaf .leaf)) (.node 353717 1 (.node 353707 1 .leaf .leaf) (.node 353727 1 .leaf .leaf))) (.node 353787 1 (.node 353767 1 (.node 353757 1 (.node 353747 1 .leaf .leaf) .leaf) (.node 353777 1 .leaf .leaf)) (.node 353807 1 (.node 353797 1 .leaf .leaf) (.node 353817 1 .leaf .leaf)))) (.node 353916 1 (.node 353877 1 (.node 353857 1 (.node 353847 1 (.node 353837 1 .leaf .leaf) .leaf) (.node 353867 1 .leaf .leaf)) (.node 353897 1 (.node 353887 1 .leaf .leaf) (.node 353907 1 .leaf .leaf))) (.node 353946 2 (.node 353926 2 (.node 353917 1 .leaf .leaf) (.node 353936 2 .leaf .leaf)) (.node 353966 2 (.node 353956 2 .leaf .leaf) (.node 353976 2 .leaf .leaf)))))))) (.node 356997 1 (.node 354947 1 (.node 354606 2 (.node 354166 2 (.node 354076 2 (.node 354036 2 (.node 354016 2 (.node 354006 2 (.node 353996 2 .leaf .leaf) .leaf) (.node 354026 2 .leaf .leaf)) (.node 354056 2 (.node 354046 2 .leaf .leaf) (.node 354066 2 .leaf .leaf))) (.node 354126 2 (.node 354106 2 (.node 354096 2 (.node 354086 2 .leaf .leaf) .leaf) (.node 354116 2 .leaf .leaf)) (.node 354146 2 (.node 354136 2 .leaf .leaf) (.node 354156 2 .leaf .leaf)))) (.node 354526 2 (.node 354486 5 (.node 354196 2 (.node 354186 2 (.node 354176 2 .leaf .leaf) .leaf) (.node 354197 1 .leaf .leaf)) (.node 354506 2 (.node 354496 2 .leaf .leaf) (.node 354516 2 .leaf .leaf))) (.node 354566 2 (.node 354546 2 (.node 354536 2 .leaf .leaf) (.node 354556 2 .leaf .leaf)) (.node 354586 2 (.node 354576 2 .leaf .leaf) (.node 354596 2 .leaf .leaf))))) (.node 354777 1 (.node 354696 2 (.node 354656 2 (.node 354636 2 (.node 354626 2 (.node 354616 2 .leaf .leaf) .leaf) (.node 354646 2 .leaf .leaf)) (.node 354676 2 (.node 354666 2 .leaf .leaf) (.node 354686 2 .leaf .leaf))) (.node 354746 2 (.node 354726 2 (.node 354716 2 (.node 354706 2 .leaf .leaf) .leaf) (.node 354736 2 .leaf .leaf)) (.node 354757 1 (.node 354756 2 .leaf .leaf) (.node 354767 4 .leaf .leaf)))) (.node 354867 1 (.node 354827 1 (.node 354807 1 (.node 354797 1 (.node 354787 1 .leaf .leaf) .leaf) (.node 354817 1 .leaf .leaf)) (.node 354847 1 (.node 354837 1 .leaf .leaf) (.node 354857 1 .leaf .leaf))) (.node 354907 1 (.node 354887 1 (.node 354877 1 .leaf .leaf) (.node 354897 1 .leaf .leaf)) (.node 354927 1 (.node 354917 1 .leaf .leaf) (.node 354937 1 .leaf .leaf)))))) (.node 356667 1 (.node 356497 1 (.node 355036 1 (.node 354997 1 (.node 354977 1 (.node 354967 1 (.node 354957 1 .leaf .leaf) .leaf) (.node 354987 1 .leaf .leaf)) (.node 355017 1 (.node 355007 1 .leaf .leaf) (.node 355027 1 .leaf .leaf))) (.node 356457 1 (.node 355887 3 (.node 355329 3 (.node 355037 1 .leaf .leaf) .leaf) (.node 356447 1 .leaf .leaf)) (.node 356477 1 (.node 356467 1 .leaf .leaf) (.node 356487 1 .leaf .leaf)))) (.node 356587 1 (.node 356547 1 (.node 356527 1 (.node 356517 1 (.node 356507 1 .leaf .leaf) .leaf) (.node 356537 1 .leaf .leaf)) (.node 356567 1 (.node 356557 1 .leaf .leaf) (.node 356577 1 .leaf .leaf))) (.node 356627 1 (.node 356607 1 (.node 356597 1 .leaf .leaf) (.node 356617 1 .leaf .leaf)) (.node 356647 1 (.node 356637 1 .leaf .leaf) (.node 356657 1 .leaf .leaf))))) (.node 356836 2 (.node 356746 2 (.node 356716 1 (.node 356697 1 (.node 356687 1 (.node 356677 1 .leaf .leaf) .leaf) (.node 356707 1 .leaf .leaf)) (.node 356726 2 (.node 356717 1 .leaf .leaf) (.node 356736 2 .leaf .leaf))) (.node 356796 2 (.node 356776 2 (.node 356766 2 (.node 356756 2 .leaf .leaf) .leaf) (.node 356786 2 .leaf .leaf)) (.node 356816 2 (.node 356806 2 .leaf .leaf) (.node 356826 2 .leaf .leaf)))) (.node 356926 2 (.node 356886 2 (.node 356866 2 (.node 356856 2 (.node 356846 2 .leaf .leaf) .leaf) (.node 356876 2 .leaf .leaf)) (.node 356906 2 (.node 356896 2 .leaf .leaf) (.node 356916 2 .leaf .leaf))) (.node 356966 2 (.node 356946 2 (.node 356936 2 .leaf .leaf) (.node 356956 2 .leaf .leaf)) (.node 356986 2 (.node 356976 2 .leaf .leaf) (.node 356996 2 .leaf .leaf))))))) (.node 359337 1 (.node 357617 1 (.node 357456 2 (.node 357366 2 (.node 357326 2 (.node 357306 2 (.node 357296 2 (.node 357286 5 .leaf .leaf) .leaf) (.node 357316 2 .leaf .leaf)) (.node 357346 2 (.node 357336 2 .leaf .leaf) (.node 357356 2 .leaf .leaf))) (.node 357416 2 (.node 357396 2 (.node 357386 2 (.node 357376 2 .leaf .leaf) .leaf) (.node 357406 2 .leaf .leaf)) (.node 357436 2 (.node 357426 2 .leaf .leaf) (.node 357446 2 .leaf .leaf)))) (.node 357546 2 (.node 357506 2 (.node 357486 2 (.node 357476 2 (.node 357466 2 .leaf .leaf) .leaf) (.node 357496 2 .leaf .leaf)) (.node 357526 2 (.node 357516 2 .leaf .leaf) (.node 357536 2 .leaf .leaf))) (.node 357577 1 (.node 357557 1 (.node 357556 2 .leaf .leaf) (.node 357567 4 .leaf .leaf)) (.node 357597 1 (.node 357587 1 .leaf .leaf) (.node 357607 1 .leaf .leaf))))) (.node 357797 1 (.node 357707 1 (.node 357667 1 (.node 357647 1 (.node 357637 1 (.node 357627 1 .leaf .leaf) .leaf) (.node 357657 1 .leaf .leaf)) (.node 357687 1 (.node 357677 1 .leaf .leaf) (.node 357697 1 .leaf .leaf))) (.node 357757 1 (.node 357737 1 (.node 357727 1 (.node 357717 1 .leaf .leaf) .leaf) (.node 357747 1 .leaf .leaf)) (.node 357777 1 (.node 357767 1 .leaf .leaf) (.node 357787 1 .leaf .leaf)))) (.node 359257 1 (.node 357837 1 (.node 357827 1 (.node 357817 1 (.node 357807 1 .leaf .leaf) .leaf) (.node 357836 1 .leaf .leaf)) (.node 358687 3 (.node 358129 3 .leaf .leaf) (.node 359247 1 .leaf .leaf))) (.node 359297 1 (.node 359277 1 (.node 359267 1 .leaf .leaf) (.node 359287 1 .leaf .leaf)) (.node 359317 1 (.node 359307 1 .leaf .leaf) (.node 359327 1 .leaf .leaf)))))) (.node 359676 2 (.node 359516 1 (.node 359427 1 (.node 359387 1 (.node 359367 1 (.node 359357 1 (.node 359347 1 .leaf .leaf) .leaf) (.node 359377 1 .leaf .leaf)) (.node 359407 1 (.node 359397 1 .leaf .leaf) (.node 359417 1 .leaf .leaf))) (.node 359477 1 (.node 359457 1 (.node 359447 1 (.node 359437 1 .leaf .leaf) .leaf) (.node 359467 1 .leaf .leaf)) (.node 359497 1 (.node 359487 1 .leaf .leaf) (.node 359507 1 .leaf .leaf)))) (.node 359596 2 (.node 359556 2 (.node 359536 2 (.node 359526 2 (.node 359517 1 .leaf .leaf) .leaf) (.node 359546 2 .leaf .leaf)) (.node 359576 2 (.node 359566 2 .leaf .leaf) (.node 359586 2 .leaf .leaf))) (.node 359636 2 (.node 359616 2 (.node 359606 2 .leaf .leaf) (.node 359626 2 .leaf .leaf)) (.node 359656 2 (.node 359646 2 .leaf .leaf) (.node 359666 2 .leaf .leaf))))) (.node 360126 2 (.node 359766 2 (.node 359726 2 (.node 359706 2 (.node 359696 2 (.node 359686 2 .leaf .leaf) .leaf) (.node 359716 2 .leaf .leaf)) (.node 359746 2 (.node 359736 2 .leaf .leaf) (.node 359756 2 .leaf .leaf))) (.node 360086 5 (.node 359796 2 (.node 359786 2 (.node 359776 2 .leaf .leaf) .leaf) (.node 359797 1 .leaf .leaf)) (.node 360106 2 (.node 360096 2 .leaf .leaf) (.node 360116 2 .leaf .leaf)))) (.node 360216 2 (.node 360176 2 (.node 360156 2 (.node 360146 2 (.node 360136 2 .leaf .leaf) .leaf) (.node 360166 2 .leaf .leaf)) (.node 360196 2 (.node 360186 2 .leaf .leaf) (.node 360206 2 .leaf .leaf))) (.node 360256 2 (.node 360236 2 (.node 360226 2 .leaf .leaf) (.node 360246 2 .leaf .leaf)) (.node 360276 2 (.node 360266 2 .leaf .leaf) (.node 360286 2 .leaf .leaf)))))))))
private def tnaf2W3Tree_L_L_L : RankBst := (.node 320546 2 tnaf2W3Tree_L_L_L_L tnaf2W3Tree_L_L_L_R)
private def tnaf2W3Tree_L_L_R : RankBst := (.node 346587 1 tnaf2W3Tree_L_L_R_L tnaf2W3Tree_L_L_R_R)
private def tnaf2W3Tree_L_R_L_L : RankBst := (.node 367697 1 (.node 363307 1 (.node 362346 2 (.node 360636 1 (.node 360467 1 (.node 360377 1 (.node 360346 2 (.node 360326 2 (.node 360316 2 (.node 360306 2 .leaf .leaf) .leaf) (.node 360336 2 .leaf .leaf)) (.node 360357 1 (.node 360356 2 .leaf .leaf) (.node 360367 4 .leaf .leaf))) (.node 360427 1 (.node 360407 1 (.node 360397 1 (.node 360387 1 .leaf .leaf) .leaf) (.node 360417 1 .leaf .leaf)) (.node 360447 1 (.node 360437 1 .leaf .leaf) (.node 360457 1 .leaf .leaf)))) (.node 360557 1 (.node 360517 1 (.node 360497 1 (.node 360487 1 (.node 360477 1 .leaf .leaf) .leaf) (.node 360507 1 .leaf .leaf)) (.node 360537 1 (.node 360527 1 .leaf .leaf) (.node 360547 1 .leaf .leaf))) (.node 360597 1 (.node 360577 1 (.node 360567 1 .leaf .leaf) (.node 360587 1 .leaf .leaf)) (.node 360617 1 (.node 360607 1 .leaf .leaf) (.node 360627 1 .leaf .leaf))))) (.node 362187 1 (.node 362097 1 (.node 362057 1 (.node 361487 3 (.node 360929 3 (.node 360637 1 .leaf .leaf) .leaf) (.node 362047 1 .leaf .leaf)) (.node 362077 1 (.node 362067 1 .leaf .leaf) (.node 362087 1 .leaf .leaf))) (.node 362147 1 (.node 362127 1 (.node 362117 1 (.node 362107 1 .leaf .leaf) .leaf) (.node 362137 1 .leaf .leaf)) (.node 362167 1 (.node 362157 1 .leaf .leaf) (.node 362177 1 .leaf .leaf)))) (.node 362277 1 (.node 362237 1 (.node 362217 1 (.node 362207 1 (.node 362197 1 .leaf .leaf) .leaf) (.node 362227 1 .leaf .leaf)) (.node 362257 1 (.node 362247 1 .leaf .leaf) (.node 362267 1 .leaf .leaf))) (.node 362316 1 (.node 362297 1 (.node 362287 1 .leaf .leaf) (.node 362307 1 .leaf .leaf)) (.node 362326 2 (.node 362317 1 .leaf .leaf) (.node 362336 2 .leaf .leaf)))))) (.node 362966 2 (.node 362526 2 (.node 362436 2 (.node 362396 2 (.node 362376 2 (.node 362366 2 (.node 362356 2 .leaf .leaf) .leaf) (.node 362386 2 .leaf .leaf)) (.node 362416 2 (.node 362406 2 .leaf .leaf) (.node 362426 2 .leaf .leaf))) (.node 362486 2 (.node 362466 2 (.node 362456 2 (.node 362446 2 .leaf .leaf) .leaf) (.node 362476 2 .leaf .leaf)) (.node 362506 2 (.node 362496 2 .leaf .leaf) (.node 362516 2 .leaf .leaf)))) (.node 362886 5 (.node 362576 2 (.node 362556 2 (.node 362546 2 (.node 362536 2 .leaf .leaf) .leaf) (.node 362566 2 .leaf .leaf)) (.node 362596 2 (.node 362586 2 .leaf .leaf) (.node 362597 1 .leaf .leaf))) (.node 362926 2 (.node 362906 2 (.node 362896 2 .leaf .leaf) (.node 362916 2 .leaf .leaf)) (.node 362946 2 (.node 362936 2 .leaf .leaf) (.node 362956 2 .leaf .leaf))))) (.node 363146 2 (.node 363056 2 (.node 363016 2 (.node 362996 2 (.node 362986 2 (.node 362976 2 .leaf .leaf) .leaf) (.node 363006 2 .leaf .leaf)) (.node 363036 2 (.node 363026 2 .leaf .leaf) (.node 363046 2 .leaf .leaf))) (.node 363106 2 (.node 363086 2 (.node 363076 2 (.node 363066 2 .leaf .leaf) .leaf) (.node 363096 2 .leaf .leaf)) (.node 363126 2 (.node 363116 2 .leaf .leaf) (.node 363136 2 .leaf .leaf)))) (.node 363227 1 (.node 363187 1 (.node 363167 4 (.node 363157 1 (.node 363156 2 .leaf .leaf) .leaf) (.node 363177 1 .leaf .leaf)) (.node 363207 1 (.node 363197 1 .leaf .leaf) (.node 363217 1 .leaf .leaf))) (.node 363267 1 (.node 363247 1 (.node 363237 1 .leaf .leaf) (.node 363257 1 .leaf .leaf)) (.node 363287 1 (.node 363277 1 .leaf .leaf) (.node 363297 1 .leaf .leaf))))))) (.node 365366 2 (.node 365027 1 (.node 364857 1 (.node 363397 1 (.node 363357 1 (.node 363337 1 (.node 363327 1 (.node 363317 1 .leaf .leaf) .leaf) (.node 363347 1 .leaf .leaf)) (.node 363377 1 (.node 363367 1 .leaf .leaf) (.node 363387 1 .leaf .leaf))) (.node 363437 1 (.node 363427 1 (.node 363417 1 (.node 363407 1 .leaf .leaf) .leaf) (.node 363436 1 .leaf .leaf)) (.node 364287 3 (.node 363729 3 .leaf .leaf) (.node 364847 1 .leaf .leaf)))) (.node 364947 1 (.node 364907 1 (.node 364887 1 (.node 364877 1 (.node 364867 1 .leaf .leaf) .leaf) (.node 364897 1 .leaf .leaf)) (.node 364927 1 (.node 364917 1 .leaf .leaf) (.node 364937 1 .leaf .leaf))) (.node 364987 1 (.node 364967 1 (.node 364957 1 .leaf .leaf) (.node 364977 1 .leaf .leaf)) (.node 365007 1 (.node 364997 1 .leaf .leaf) (.node 365017 1 .leaf .leaf))))) (.node 365196 2 (.node 365116 1 (.node 365077 1 (.node 365057 1 (.node 365047 1 (.node 365037 1 .leaf .leaf) .leaf) (.node 365067 1 .leaf .leaf)) (.node 365097 1 (.node 365087 1 .leaf .leaf) (.node 365107 1 .leaf .leaf))) (.node 365156 2 (.node 365136 2 (.node 365126 2 (.node 365117 1 .leaf .leaf) .leaf) (.node 365146 2 .leaf .leaf)) (.node 365176 2 (.node 365166 2 .leaf .leaf) (.node 365186 2 .leaf .leaf)))) (.node 365286 2 (.node 365246 2 (.node 365226 2 (.node 365216 2 (.node 365206 2 .leaf .leaf) .leaf) (.node 365236 2 .leaf .leaf)) (.node 365266 2 (.node 365256 2 .leaf .leaf) (.node 365276 2 .leaf .leaf))) (.node 365326 2 (.node 365306 2 (.node 365296 2 .leaf .leaf) (.node 365316 2 .leaf .leaf)) (.node 365346 2 (.node 365336 2 .leaf .leaf) (.node 365356 2 .leaf .leaf)))))) (.node 365977 1 (.node 365816 2 (.node 365726 2 (.node 365686 5 (.node 365396 2 (.node 365386 2 (.node 365376 2 .leaf .leaf) .leaf) (.node 365397 1 .leaf .leaf)) (.node 365706 2 (.node 365696 2 .leaf .leaf) (.node 365716 2 .leaf .leaf))) (.node 365776 2 (.node 365756 2 (.node 365746 2 (.node 365736 2 .leaf .leaf) .leaf) (.node 365766 2 .leaf .leaf)) (.node 365796 2 (.node 365786 2 .leaf .leaf) (.node 365806 2 .leaf .leaf)))) (.node 365906 2 (.node 365866 2 (.node 365846 2 (.node 365836 2 (.node 365826 2 .leaf .leaf) .leaf) (.node 365856 2 .leaf .leaf)) (.node 365886 2 (.node 365876 2 .leaf .leaf) (.node 365896 2 .leaf .leaf))) (.node 365946 2 (.node 365926 2 (.node 365916 2 .leaf .leaf) (.node 365936 2 .leaf .leaf)) (.node 365957 1 (.node 365956 2 .leaf .leaf) (.node 365967 4 .leaf .leaf))))) (.node 366157 1 (.node 366067 1 (.node 366027 1 (.node 366007 1 (.node 365997 1 (.node 365987 1 .leaf .leaf) .leaf) (.node 366017 1 .leaf .leaf)) (.node 366047 1 (.node 366037 1 .leaf .leaf) (.node 366057 1 .leaf .leaf))) (.node 366117 1 (.node 366097 1 (.node 366087 1 (.node 366077 1 .leaf .leaf) .leaf) (.node 366107 1 .leaf .leaf)) (.node 366137 1 (.node 366127 1 .leaf .leaf) (.node 366147 1 .leaf .leaf)))) (.node 366237 1 (.node 366207 1 (.node 366187 1 (.node 366177 1 (.node 366167 1 .leaf .leaf) .leaf) (.node 366197 1 .leaf .leaf)) (.node 366227 1 (.node 366217 1 .leaf .leaf) (.node 366236 1 .leaf .leaf))) (.node 367657 1 (.node 367087 3 (.node 366529 3 .leaf .leaf) (.node 367647 1 .leaf .leaf)) (.node 367677 1 (.node 367667 1 .leaf .leaf) (.node 367687 1 .leaf .leaf)))))))) (.node 370716 1 (.node 368656 2 (.node 368036 2 (.node 367877 1 (.node 367787 1 (.node 367747 1 (.node 367727 1 (.node 367717 1 (.node 367707 1 .leaf .leaf) .leaf) (.node 367737 1 .leaf .leaf)) (.node 367767 1 (.node 367757 1 .leaf .leaf) (.node 367777 1 .leaf .leaf))) (.node 367837 1 (.node 367817 1 (.node 367807 1 (.node 367797 1 .leaf .leaf) .leaf) (.node 367827 1 .leaf .leaf)) (.node 367857 1 (.node 367847 1 .leaf .leaf) (.node 367867 1 .leaf .leaf)))) (.node 367956 2 (.node 367917 1 (.node 367907 1 (.node 367897 1 (.node 367887 1 .leaf .leaf) .leaf) (.node 367916 1 .leaf .leaf)) (.node 367936 2 (.node 367926 2 .leaf .leaf) (.node 367946 2 .leaf .leaf))) (.node 367996 2 (.node 367976 2 (.node 367966 2 .leaf .leaf) (.node 367986 2 .leaf .leaf)) (.node 368016 2 (.node 368006 2 .leaf .leaf) (.node 368026 2 .leaf .leaf))))) (.node 368486 5 (.node 368126 2 (.node 368086 2 (.node 368066 2 (.node 368056 2 (.node 368046 2 .leaf .leaf) .leaf) (.node 368076 2 .leaf .leaf)) (.node 368106 2 (.node 368096 2 .leaf .leaf) (.node 368116 2 .leaf .leaf))) (.node 368176 2 (.node 368156 2 (.node 368146 2 (.node 368136 2 .leaf .leaf) .leaf) (.node 368166 2 .leaf .leaf)) (.node 368196 2 (.node 368186 2 .leaf .leaf) (.node 368197 1 .leaf .leaf)))) (.node 368576 2 (.node 368536 2 (.node 368516 2 (.node 368506 2 (.node 368496 2 .leaf .leaf) .leaf) (.node 368526 2 .leaf .leaf)) (.node 368556 2 (.node 368546 2 .leaf .leaf) (.node 368566 2 .leaf .leaf))) (.node 368616 2 (.node 368596 2 (.node 368586 2 .leaf .leaf) (.node 368606 2 .leaf .leaf)) (.node 368636 2 (.node 368626 2 .leaf .leaf) (.node 368646 2 .leaf .leaf)))))) (.node 368997 1 (.node 368827 1 (.node 368746 2 (.node 368706 2 (.node 368686 2 (.node 368676 2 (.node 368666 2 .leaf .leaf) .leaf) (.node 368696 2 .leaf .leaf)) (.node 368726 2 (.node 368716 2 .leaf .leaf) (.node 368736 2 .leaf .leaf))) (.node 368787 1 (.node 368767 4 (.node 368757 1 (.node 368756 2 .leaf .leaf) .leaf) (.node 368777 1 .leaf .leaf)) (.node 368807 1 (.node 368797 1 .leaf .leaf) (.node 368817 1 .leaf .leaf)))) (.node 368917 1 (.node 368877 1 (.node 368857 1 (.node 368847 1 (.node 368837 1 .leaf .leaf) .leaf) (.node 368867 1 .leaf .leaf)) (.node 368897 1 (.node 368887 1 .leaf .leaf) (.node 368907 1 .leaf .leaf))) (.node 368957 1 (.node 368937 1 (.node 368927 1 .leaf .leaf) (.node 368947 1 .leaf .leaf)) (.node 368977 1 (.node 368967 1 .leaf .leaf) (.node 368987 1 .leaf .leaf))))) (.node 370547 1 (.node 370457 1 (.node 369037 1 (.node 369027 1 (.node 369017 1 (.node 369007 1 .leaf .leaf) .leaf) (.node 369036 1 .leaf .leaf)) (.node 369887 3 (.node 369329 3 .leaf .leaf) (.node 370447 1 .leaf .leaf))) (.node 370507 1 (.node 370487 1 (.node 370477 1 (.node 370467 1 .leaf .leaf) .leaf) (.node 370497 1 .leaf .leaf)) (.node 370527 1 (.node 370517 1 .leaf .leaf) (.node 370537 1 .leaf .leaf)))) (.node 370637 1 (.node 370597 1 (.node 370577 1 (.node 370567 1 (.node 370557 1 .leaf .leaf) .leaf) (.node 370587 1 .leaf .leaf)) (.node 370617 1 (.node 370607 1 .leaf .leaf) (.node 370627 1 .leaf .leaf))) (.node 370677 1 (.node 370657 1 (.node 370647 1 .leaf .leaf) (.node 370667 1 .leaf .leaf)) (.node 370697 1 (.node 370687 1 .leaf .leaf) (.node 370707 1 .leaf .leaf))))))) (.node 371667 1 (.node 371326 2 (.node 370886 2 (.node 370796 2 (.node 370756 2 (.node 370736 2 (.node 370726 2 (.node 370717 1 .leaf .leaf) .leaf) (.node 370746 2 .leaf .leaf)) (.node 370776 2 (.node 370766 2 .leaf .leaf) (.node 370786 2 .leaf .leaf))) (.node 370846 2 (.node 370826 2 (.node 370816 2 (.node 370806 2 .leaf .leaf) .leaf) (.node 370836 2 .leaf .leaf)) (.node 370866 2 (.node 370856 2 .leaf .leaf) (.node 370876 2 .leaf .leaf)))) (.node 370976 2 (.node 370936 2 (.node 370916 2 (.node 370906 2 (.node 370896 2 .leaf .leaf) .leaf) (.node 370926 2 .leaf .leaf)) (.node 370956 2 (.node 370946 2 .leaf .leaf) (.node 370966 2 .leaf .leaf))) (.node 371286 5 (.node 370996 2 (.node 370986 2 .leaf .leaf) (.node 370997 1 .leaf .leaf)) (.node 371306 2 (.node 371296 2 .leaf .leaf) (.node 371316 2 .leaf .leaf))))) (.node 371506 2 (.node 371416 2 (.node 371376 2 (.node 371356 2 (.node 371346 2 (.node 371336 2 .leaf .leaf) .leaf) (.node 371366 2 .leaf .leaf)) (.node 371396 2 (.node 371386 2 .leaf .leaf) (.node 371406 2 .leaf .leaf))) (.node 371466 2 (.node 371446 2 (.node 371436 2 (.node 371426 2 .leaf .leaf) .leaf) (.node 371456 2 .leaf .leaf)) (.node 371486 2 (.node 371476 2 .leaf .leaf) (.node 371496 2 .leaf .leaf)))) (.node 371587 1 (.node 371556 2 (.node 371536 2 (.node 371526 2 (.node 371516 2 .leaf .leaf) .leaf) (.node 371546 2 .leaf .leaf)) (.node 371567 4 (.node 371557 1 .leaf .leaf) (.node 371577 1 .leaf .leaf))) (.node 371627 1 (.node 371607 1 (.node 371597 1 .leaf .leaf) (.node 371617 1 .leaf .leaf)) (.node 371647 1 (.node 371637 1 .leaf .leaf) (.node 371657 1 .leaf .leaf)))))) (.node 373387 1 (.node 371837 1 (.node 371757 1 (.node 371717 1 (.node 371697 1 (.node 371687 1 (.node 371677 1 .leaf .leaf) .leaf) (.node 371707 1 .leaf .leaf)) (.node 371737 1 (.node 371727 1 .leaf .leaf) (.node 371747 1 .leaf .leaf))) (.node 371807 1 (.node 371787 1 (.node 371777 1 (.node 371767 1 .leaf .leaf) .leaf) (.node 371797 1 .leaf .leaf)) (.node 371827 1 (.node 371817 1 .leaf .leaf) (.node 371836 1 .leaf .leaf)))) (.node 373307 1 (.node 373267 1 (.node 373247 1 (.node 372687 3 (.node 372129 3 .leaf .leaf) .leaf) (.node 373257 1 .leaf .leaf)) (.node 373287 1 (.node 373277 1 .leaf .leaf) (.node 373297 1 .leaf .leaf))) (.node 373347 1 (.node 373327 1 (.node 373317 1 .leaf .leaf) (.node 373337 1 .leaf .leaf)) (.node 373367 1 (.node 373357 1 .leaf .leaf) (.node 373377 1 .leaf .leaf))))) (.node 373556 2 (.node 373477 1 (.node 373437 1 (.node 373417 1 (.node 373407 1 (.node 373397 1 .leaf .leaf) .leaf) (.node 373427 1 .leaf .leaf)) (.node 373457 1 (.node 373447 1 .leaf .leaf) (.node 373467 1 .leaf .leaf))) (.node 373517 1 (.node 373507 1 (.node 373497 1 (.node 373487 1 .leaf .leaf) .leaf) (.node 373516 1 .leaf .leaf)) (.node 373536 2 (.node 373526 2 .leaf .leaf) (.node 373546 2 .leaf .leaf)))) (.node 373646 2 (.node 373606 2 (.node 373586 2 (.node 373576 2 (.node 373566 2 .leaf .leaf) .leaf) (.node 373596 2 .leaf .leaf)) (.node 373626 2 (.node 373616 2 .leaf .leaf) (.node 373636 2 .leaf .leaf))) (.node 373686 2 (.node 373666 2 (.node 373656 2 .leaf .leaf) (.node 373676 2 .leaf .leaf)) (.node 373706 2 (.node 373696 2 .leaf .leaf) (.node 373716 2 .leaf .leaf)))))))))
private def tnaf2W3Tree_L_R_L_R : RankBst := (.node 380027 1 (.node 377016 2 (.node 376057 1 (.node 374346 2 (.node 374176 2 (.node 374086 5 (.node 373776 2 (.node 373756 2 (.node 373746 2 (.node 373736 2 .leaf .leaf) .leaf) (.node 373766 2 .leaf .leaf)) (.node 373796 2 (.node 373786 2 .leaf .leaf) (.node 373797 1 .leaf .leaf))) (.node 374136 2 (.node 374116 2 (.node 374106 2 (.node 374096 2 .leaf .leaf) .leaf) (.node 374126 2 .leaf .leaf)) (.node 374156 2 (.node 374146 2 .leaf .leaf) (.node 374166 2 .leaf .leaf)))) (.node 374266 2 (.node 374226 2 (.node 374206 2 (.node 374196 2 (.node 374186 2 .leaf .leaf) .leaf) (.node 374216 2 .leaf .leaf)) (.node 374246 2 (.node 374236 2 .leaf .leaf) (.node 374256 2 .leaf .leaf))) (.node 374306 2 (.node 374286 2 (.node 374276 2 .leaf .leaf) (.node 374296 2 .leaf .leaf)) (.node 374326 2 (.node 374316 2 .leaf .leaf) (.node 374336 2 .leaf .leaf))))) (.node 374517 1 (.node 374427 1 (.node 374387 1 (.node 374367 4 (.node 374357 1 (.node 374356 2 .leaf .leaf) .leaf) (.node 374377 1 .leaf .leaf)) (.node 374407 1 (.node 374397 1 .leaf .leaf) (.node 374417 1 .leaf .leaf))) (.node 374477 1 (.node 374457 1 (.node 374447 1 (.node 374437 1 .leaf .leaf) .leaf) (.node 374467 1 .leaf .leaf)) (.node 374497 1 (.node 374487 1 .leaf .leaf) (.node 374507 1 .leaf .leaf)))) (.node 374607 1 (.node 374567 1 (.node 374547 1 (.node 374537 1 (.node 374527 1 .leaf .leaf) .leaf) (.node 374557 1 .leaf .leaf)) (.node 374587 1 (.node 374577 1 .leaf .leaf) (.node 374597 1 .leaf .leaf))) (.node 374637 1 (.node 374627 1 (.node 374617 1 .leaf .leaf) (.node 374636 1 .leaf .leaf)) (.node 375487 3 (.node 374929 3 .leaf .leaf) (.node 376047 1 .leaf .leaf)))))) (.node 376396 2 (.node 376237 1 (.node 376147 1 (.node 376107 1 (.node 376087 1 (.node 376077 1 (.node 376067 1 .leaf .leaf) .leaf) (.node 376097 1 .leaf .leaf)) (.node 376127 1 (.node 376117 1 .leaf .leaf) (.node 376137 1 .leaf .leaf))) (.node 376197 1 (.node 376177 1 (.node 376167 1 (.node 376157 1 .leaf .leaf) .leaf) (.node 376187 1 .leaf .leaf)) (.node 376217 1 (.node 376207 1 .leaf .leaf) (.node 376227 1 .leaf .leaf)))) (.node 376317 1 (.node 376287 1 (.node 376267 1 (.node 376257 1 (.node 376247 1 .leaf .leaf) .leaf) (.node 376277 1 .leaf .leaf)) (.node 376307 1 (.node 376297 1 .leaf .leaf) (.node 376316 1 .leaf .leaf))) (.node 376356 2 (.node 376336 2 (.node 376326 2 .leaf .leaf) (.node 376346 2 .leaf .leaf)) (.node 376376 2 (.node 376366 2 .leaf .leaf) (.node 376386 2 .leaf .leaf))))) (.node 376576 2 (.node 376486 2 (.node 376446 2 (.node 376426 2 (.node 376416 2 (.node 376406 2 .leaf .leaf) .leaf) (.node 376436 2 .leaf .leaf)) (.node 376466 2 (.node 376456 2 .leaf .leaf) (.node 376476 2 .leaf .leaf))) (.node 376536 2 (.node 376516 2 (.node 376506 2 (.node 376496 2 .leaf .leaf) .leaf) (.node 376526 2 .leaf .leaf)) (.node 376556 2 (.node 376546 2 .leaf .leaf) (.node 376566 2 .leaf .leaf)))) (.node 376936 2 (.node 376896 2 (.node 376597 1 (.node 376596 2 (.node 376586 2 .leaf .leaf) .leaf) (.node 376886 5 .leaf .leaf)) (.node 376916 2 (.node 376906 2 .leaf .leaf) (.node 376926 2 .leaf .leaf))) (.node 376976 2 (.node 376956 2 (.node 376946 2 .leaf .leaf) (.node 376966 2 .leaf .leaf)) (.node 376996 2 (.node 376986 2 .leaf .leaf) (.node 377006 2 .leaf .leaf))))))) (.node 379077 1 (.node 377357 1 (.node 377187 1 (.node 377106 2 (.node 377066 2 (.node 377046 2 (.node 377036 2 (.node 377026 2 .leaf .leaf) .leaf) (.node 377056 2 .leaf .leaf)) (.node 377086 2 (.node 377076 2 .leaf .leaf) (.node 377096 2 .leaf .leaf))) (.node 377156 2 (.node 377136 2 (.node 377126 2 (.node 377116 2 .leaf .leaf) .leaf) (.node 377146 2 .leaf .leaf)) (.node 377167 4 (.node 377157 1 .leaf .leaf) (.node 377177 1 .leaf .leaf)))) (.node 377277 1 (.node 377237 1 (.node 377217 1 (.node 377207 1 (.node 377197 1 .leaf .leaf) .leaf) (.node 377227 1 .leaf .leaf)) (.node 377257 1 (.node 377247 1 .leaf .leaf) (.node 377267 1 .leaf .leaf))) (.node 377317 1 (.node 377297 1 (.node 377287 1 .leaf .leaf) (.node 377307 1 .leaf .leaf)) (.node 377337 1 (.node 377327 1 .leaf .leaf) (.node 377347 1 .leaf .leaf))))) (.node 378907 1 (.node 377437 1 (.node 377407 1 (.node 377387 1 (.node 377377 1 (.node 377367 1 .leaf .leaf) .leaf) (.node 377397 1 .leaf .leaf)) (.node 377427 1 (.node 377417 1 .leaf .leaf) (.node 377436 1 .leaf .leaf))) (.node 378867 1 (.node 378847 1 (.node 378287 3 (.node 377729 3 .leaf .leaf) .leaf) (.node 378857 1 .leaf .leaf)) (.node 378887 1 (.node 378877 1 .leaf .leaf) (.node 378897 1 .leaf .leaf)))) (.node 378997 1 (.node 378957 1 (.node 378937 1 (.node 378927 1 (.node 378917 1 .leaf .leaf) .leaf) (.node 378947 1 .leaf .leaf)) (.node 378977 1 (.node 378967 1 .leaf .leaf) (.node 378987 1 .leaf .leaf))) (.node 379037 1 (.node 379017 1 (.node 379007 1 .leaf .leaf) (.node 379027 1 .leaf .leaf)) (.node 379057 1 (.node 379047 1 .leaf .leaf) (.node 379067 1 .leaf .leaf)))))) (.node 379686 5 (.node 379246 2 (.node 379156 2 (.node 379117 1 (.node 379107 1 (.node 379097 1 (.node 379087 1 .leaf .leaf) .leaf) (.node 379116 1 .leaf .leaf)) (.node 379136 2 (.node 379126 2 .leaf .leaf) (.node 379146 2 .leaf .leaf))) (.node 379206 2 (.node 379186 2 (.node 379176 2 (.node 379166 2 .leaf .leaf) .leaf) (.node 379196 2 .leaf .leaf)) (.node 379226 2 (.node 379216 2 .leaf .leaf) (.node 379236 2 .leaf .leaf)))) (.node 379336 2 (.node 379296 2 (.node 379276 2 (.node 379266 2 (.node 379256 2 .leaf .leaf) .leaf) (.node 379286 2 .leaf .leaf)) (.node 379316 2 (.node 379306 2 .leaf .leaf) (.node 379326 2 .leaf .leaf))) (.node 379376 2 (.node 379356 2 (.node 379346 2 .leaf .leaf) (.node 379366 2 .leaf .leaf)) (.node 379396 2 (.node 379386 2 .leaf .leaf) (.node 379397 1 .leaf .leaf))))) (.node 379866 2 (.node 379776 2 (.node 379736 2 (.node 379716 2 (.node 379706 2 (.node 379696 2 .leaf .leaf) .leaf) (.node 379726 2 .leaf .leaf)) (.node 379756 2 (.node 379746 2 .leaf .leaf) (.node 379766 2 .leaf .leaf))) (.node 379826 2 (.node 379806 2 (.node 379796 2 (.node 379786 2 .leaf .leaf) .leaf) (.node 379816 2 .leaf .leaf)) (.node 379846 2 (.node 379836 2 .leaf .leaf) (.node 379856 2 .leaf .leaf)))) (.node 379956 2 (.node 379916 2 (.node 379896 2 (.node 379886 2 (.node 379876 2 .leaf .leaf) .leaf) (.node 379906 2 .leaf .leaf)) (.node 379936 2 (.node 379926 2 .leaf .leaf) (.node 379946 2 .leaf .leaf))) (.node 379987 1 (.node 379967 4 (.node 379957 1 .leaf .leaf) (.node 379977 1 .leaf .leaf)) (.node 380007 1 (.node 379997 1 .leaf .leaf) (.node 380017 1 .leaf .leaf)))))))) (.node 383037 1 (.node 382086 2 (.node 381747 1 (.node 380207 1 (.node 380117 1 (.node 380077 1 (.node 380057 1 (.node 380047 1 (.node 380037 1 .leaf .leaf) .leaf) (.node 380067 1 .leaf .leaf)) (.node 380097 1 (.node 380087 1 .leaf .leaf) (.node 380107 1 .leaf .leaf))) (.node 380167 1 (.node 380147 1 (.node 380137 1 (.node 380127 1 .leaf .leaf) .leaf) (.node 380157 1 .leaf .leaf)) (.node 380187 1 (.node 380177 1 .leaf .leaf) (.node 380197 1 .leaf .leaf)))) (.node 381667 1 (.node 380529 3 (.node 380236 1 (.node 380227 1 (.node 380217 1 .leaf .leaf) .leaf) (.node 380237 1 .leaf .leaf)) (.node 381647 1 (.node 381087 3 .leaf .leaf) (.node 381657 1 .leaf .leaf))) (.node 381707 1 (.node 381687 1 (.node 381677 1 .leaf .leaf) (.node 381697 1 .leaf .leaf)) (.node 381727 1 (.node 381717 1 .leaf .leaf) (.node 381737 1 .leaf .leaf))))) (.node 381917 1 (.node 381837 1 (.node 381797 1 (.node 381777 1 (.node 381767 1 (.node 381757 1 .leaf .leaf) .leaf) (.node 381787 1 .leaf .leaf)) (.node 381817 1 (.node 381807 1 .leaf .leaf) (.node 381827 1 .leaf .leaf))) (.node 381887 1 (.node 381867 1 (.node 381857 1 (.node 381847 1 .leaf .leaf) .leaf) (.node 381877 1 .leaf .leaf)) (.node 381907 1 (.node 381897 1 .leaf .leaf) (.node 381916 1 .leaf .leaf)))) (.node 382006 2 (.node 381966 2 (.node 381946 2 (.node 381936 2 (.node 381926 2 .leaf .leaf) .leaf) (.node 381956 2 .leaf .leaf)) (.node 381986 2 (.node 381976 2 .leaf .leaf) (.node 381996 2 .leaf .leaf))) (.node 382046 2 (.node 382026 2 (.node 382016 2 .leaf .leaf) (.node 382036 2 .leaf .leaf)) (.node 382066 2 (.node 382056 2 .leaf .leaf) (.node 382076 2 .leaf .leaf)))))) (.node 382706 2 (.node 382536 2 (.node 382176 2 (.node 382136 2 (.node 382116 2 (.node 382106 2 (.node 382096 2 .leaf .leaf) .leaf) (.node 382126 2 .leaf .leaf)) (.node 382156 2 (.node 382146 2 .leaf .leaf) (.node 382166 2 .leaf .leaf))) (.node 382496 2 (.node 382197 1 (.node 382196 2 (.node 382186 2 .leaf .leaf) .leaf) (.node 382486 5 .leaf .leaf)) (.node 382516 2 (.node 382506 2 .leaf .leaf) (.node 382526 2 .leaf .leaf)))) (.node 382626 2 (.node 382586 2 (.node 382566 2 (.node 382556 2 (.node 382546 2 .leaf .leaf) .leaf) (.node 382576 2 .leaf .leaf)) (.node 382606 2 (.node 382596 2 .leaf .leaf) (.node 382616 2 .leaf .leaf))) (.node 382666 2 (.node 382646 2 (.node 382636 2 .leaf .leaf) (.node 382656 2 .leaf .leaf)) (.node 382686 2 (.node 382676 2 .leaf .leaf) (.node 382696 2 .leaf .leaf))))) (.node 382877 1 (.node 382787 1 (.node 382756 2 (.node 382736 2 (.node 382726 2 (.node 382716 2 .leaf .leaf) .leaf) (.node 382746 2 .leaf .leaf)) (.node 382767 4 (.node 382757 1 .leaf .leaf) (.node 382777 1 .leaf .leaf))) (.node 382837 1 (.node 382817 1 (.node 382807 1 (.node 382797 1 .leaf .leaf) .leaf) (.node 382827 1 .leaf .leaf)) (.node 382857 1 (.node 382847 1 .leaf .leaf) (.node 382867 1 .leaf .leaf)))) (.node 382967 1 (.node 382927 1 (.node 382907 1 (.node 382897 1 (.node 382887 1 .leaf .leaf) .leaf) (.node 382917 1 .leaf .leaf)) (.node 382947 1 (.node 382937 1 .leaf .leaf) (.node 382957 1 .leaf .leaf))) (.node 383007 1 (.node 382987 1 (.node 382977 1 .leaf .leaf) (.node 382997 1 .leaf .leaf)) (.node 383027 1 (.node 383017 1 .leaf .leaf) (.node 383036 1 .leaf .leaf))))))) (.node 385376 2 (.node 384756 2 (.node 384597 1 (.node 384507 1 (.node 384467 1 (.node 384447 1 (.node 383887 3 (.node 383329 3 .leaf .leaf) .leaf) (.node 384457 1 .leaf .leaf)) (.node 384487 1 (.node 384477 1 .leaf .leaf) (.node 384497 1 .leaf .leaf))) (.node 384557 1 (.node 384537 1 (.node 384527 1 (.node 384517 1 .leaf .leaf) .leaf) (.node 384547 1 .leaf .leaf)) (.node 384577 1 (.node 384567 1 .leaf .leaf) (.node 384587 1 .leaf .leaf)))) (.node 384687 1 (.node 384647 1 (.node 384627 1 (.node 384617 1 (.node 384607 1 .leaf .leaf) .leaf) (.node 384637 1 .leaf .leaf)) (.node 384667 1 (.node 384657 1 .leaf .leaf) (.node 384677 1 .leaf .leaf))) (.node 384717 1 (.node 384707 1 (.node 384697 1 .leaf .leaf) (.node 384716 1 .leaf .leaf)) (.node 384736 2 (.node 384726 2 .leaf .leaf) (.node 384746 2 .leaf .leaf))))) (.node 384936 2 (.node 384846 2 (.node 384806 2 (.node 384786 2 (.node 384776 2 (.node 384766 2 .leaf .leaf) .leaf) (.node 384796 2 .leaf .leaf)) (.node 384826 2 (.node 384816 2 .leaf .leaf) (.node 384836 2 .leaf .leaf))) (.node 384896 2 (.node 384876 2 (.node 384866 2 (.node 384856 2 .leaf .leaf) .leaf) (.node 384886 2 .leaf .leaf)) (.node 384916 2 (.node 384906 2 .leaf .leaf) (.node 384926 2 .leaf .leaf)))) (.node 385296 2 (.node 384986 2 (.node 384966 2 (.node 384956 2 (.node 384946 2 .leaf .leaf) .leaf) (.node 384976 2 .leaf .leaf)) (.node 384997 1 (.node 384996 2 .leaf .leaf) (.node 385286 5 .leaf .leaf))) (.node 385336 2 (.node 385316 2 (.node 385306 2 .leaf .leaf) (.node 385326 2 .leaf .leaf)) (.node 385356 2 (.node 385346 2 .leaf .leaf) (.node 385366 2 .leaf .leaf)))))) (.node 385717 1 (.node 385556 2 (.node 385466 2 (.node 385426 2 (.node 385406 2 (.node 385396 2 (.node 385386 2 .leaf .leaf) .leaf) (.node 385416 2 .leaf .leaf)) (.node 385446 2 (.node 385436 2 .leaf .leaf) (.node 385456 2 .leaf .leaf))) (.node 385516 2 (.node 385496 2 (.node 385486 2 (.node 385476 2 .leaf .leaf) .leaf) (.node 385506 2 .leaf .leaf)) (.node 385536 2 (.node 385526 2 .leaf .leaf) (.node 385546 2 .leaf .leaf)))) (.node 385637 1 (.node 385597 1 (.node 385577 1 (.node 385567 4 (.node 385557 1 .leaf .leaf) .leaf) (.node 385587 1 .leaf .leaf)) (.node 385617 1 (.node 385607 1 .leaf .leaf) (.node 385627 1 .leaf .leaf))) (.node 385677 1 (.node 385657 1 (.node 385647 1 .leaf .leaf) (.node 385667 1 .leaf .leaf)) (.node 385697 1 (.node 385687 1 .leaf .leaf) (.node 385707 1 .leaf .leaf))))) (.node 387267 1 (.node 385807 1 (.node 385767 1 (.node 385747 1 (.node 385737 1 (.node 385727 1 .leaf .leaf) .leaf) (.node 385757 1 .leaf .leaf)) (.node 385787 1 (.node 385777 1 .leaf .leaf) (.node 385797 1 .leaf .leaf))) (.node 386129 3 (.node 385836 1 (.node 385827 1 (.node 385817 1 .leaf .leaf) .leaf) (.node 385837 1 .leaf .leaf)) (.node 387247 1 (.node 386687 3 .leaf .leaf) (.node 387257 1 .leaf .leaf)))) (.node 387357 1 (.node 387317 1 (.node 387297 1 (.node 387287 1 (.node 387277 1 .leaf .leaf) .leaf) (.node 387307 1 .leaf .leaf)) (.node 387337 1 (.node 387327 1 .leaf .leaf) (.node 387347 1 .leaf .leaf))) (.node 387397 1 (.node 387377 1 (.node 387367 1 .leaf .leaf) (.node 387387 1 .leaf .leaf)) (.node 387417 1 (.node 387407 1 .leaf .leaf) (.node 387427 1 .leaf .leaf)))))))))
private def tnaf2W3Tree_L_R_R_L : RankBst := (.node 391226 1 (.node 390246 1 (.node 388387 1 (.node 387776 2 (.node 387606 2 (.node 387517 1 (.node 387487 1 (.node 387467 1 (.node 387457 1 (.node 387447 1 .leaf .leaf) .leaf) (.node 387477 1 .leaf .leaf)) (.node 387507 1 (.node 387497 1 .leaf .leaf) (.node 387516 1 .leaf .leaf))) (.node 387566 2 (.node 387546 2 (.node 387536 2 (.node 387526 2 .leaf .leaf) .leaf) (.node 387556 2 .leaf .leaf)) (.node 387586 2 (.node 387576 2 .leaf .leaf) (.node 387596 2 .leaf .leaf)))) (.node 387696 2 (.node 387656 2 (.node 387636 2 (.node 387626 2 (.node 387616 2 .leaf .leaf) .leaf) (.node 387646 2 .leaf .leaf)) (.node 387676 2 (.node 387666 2 .leaf .leaf) (.node 387686 2 .leaf .leaf))) (.node 387736 2 (.node 387716 2 (.node 387706 2 .leaf .leaf) (.node 387726 2 .leaf .leaf)) (.node 387756 2 (.node 387746 2 .leaf .leaf) (.node 387766 2 .leaf .leaf))))) (.node 388226 2 (.node 388136 2 (.node 388096 2 (.node 387797 1 (.node 387796 2 (.node 387786 2 .leaf .leaf) .leaf) (.node 388086 5 .leaf .leaf)) (.node 388116 2 (.node 388106 2 .leaf .leaf) (.node 388126 2 .leaf .leaf))) (.node 388186 2 (.node 388166 2 (.node 388156 2 (.node 388146 2 .leaf .leaf) .leaf) (.node 388176 2 .leaf .leaf)) (.node 388206 2 (.node 388196 2 .leaf .leaf) (.node 388216 2 .leaf .leaf)))) (.node 388316 2 (.node 388276 2 (.node 388256 2 (.node 388246 2 (.node 388236 2 .leaf .leaf) .leaf) (.node 388266 2 .leaf .leaf)) (.node 388296 2 (.node 388286 2 .leaf .leaf) (.node 388306 2 .leaf .leaf))) (.node 388356 2 (.node 388336 2 (.node 388326 2 .leaf .leaf) (.node 388346 2 .leaf .leaf)) (.node 388367 4 (.node 388357 1 .leaf .leaf) (.node 388377 1 .leaf .leaf)))))) (.node 390067 1 (.node 388567 1 (.node 388477 1 (.node 388437 1 (.node 388417 1 (.node 388407 1 (.node 388397 1 .leaf .leaf) .leaf) (.node 388427 1 .leaf .leaf)) (.node 388457 1 (.node 388447 1 .leaf .leaf) (.node 388467 1 .leaf .leaf))) (.node 388527 1 (.node 388507 1 (.node 388497 1 (.node 388487 1 .leaf .leaf) .leaf) (.node 388517 1 .leaf .leaf)) (.node 388547 1 (.node 388537 1 .leaf .leaf) (.node 388557 1 .leaf .leaf)))) (.node 388929 3 (.node 388617 1 (.node 388597 1 (.node 388587 1 (.node 388577 1 .leaf .leaf) .leaf) (.node 388607 1 .leaf .leaf)) (.node 388636 1 (.node 388627 1 .leaf .leaf) (.node 388637 1 .leaf .leaf))) (.node 390047 1 (.node 389487 3 (.node 389486 6 .leaf .leaf) (.node 390046 4 .leaf .leaf)) (.node 390057 1 (.node 390056 1 .leaf .leaf) (.node 390066 1 .leaf .leaf))))) (.node 390157 1 (.node 390116 1 (.node 390096 1 (.node 390086 1 (.node 390077 1 (.node 390076 1 .leaf .leaf) .leaf) (.node 390087 1 .leaf .leaf)) (.node 390106 1 (.node 390097 1 .leaf .leaf) (.node 390107 1 .leaf .leaf))) (.node 390137 1 (.node 390127 1 (.node 390126 1 (.node 390117 1 .leaf .leaf) .leaf) (.node 390136 1 .leaf .leaf)) (.node 390147 1 (.node 390146 1 .leaf .leaf) (.node 390156 1 .leaf .leaf)))) (.node 390206 1 (.node 390186 1 (.node 390176 1 (.node 390167 1 (.node 390166 1 .leaf .leaf) .leaf) (.node 390177 1 .leaf .leaf)) (.node 390196 1 (.node 390187 1 .leaf .leaf) (.node 390197 1 .leaf .leaf))) (.node 390226 1 (.node 390216 1 (.node 390207 1 .leaf .leaf) (.node 390217 1 .leaf .leaf)) (.node 390236 1 (.node 390227 1 .leaf .leaf) (.node 390237 1 .leaf .leaf))))))) (.node 390596 2 (.node 390417 1 (.node 390336 2 (.node 390287 1 (.node 390267 1 (.node 390257 1 (.node 390256 1 (.node 390247 1 .leaf .leaf) .leaf) (.node 390266 1 .leaf .leaf)) (.node 390277 1 (.node 390276 1 .leaf .leaf) (.node 390286 1 .leaf .leaf))) (.node 390316 1 (.node 390306 1 (.node 390297 1 (.node 390296 1 .leaf .leaf) .leaf) (.node 390307 1 .leaf .leaf)) (.node 390326 2 (.node 390317 1 .leaf .leaf) (.node 390327 1 .leaf .leaf)))) (.node 390377 1 (.node 390357 1 (.node 390347 1 (.node 390346 2 (.node 390337 1 .leaf .leaf) .leaf) (.node 390356 2 .leaf .leaf)) (.node 390367 1 (.node 390366 2 .leaf .leaf) (.node 390376 2 .leaf .leaf))) (.node 390397 1 (.node 390387 1 (.node 390386 2 .leaf .leaf) (.node 390396 2 .leaf .leaf)) (.node 390407 1 (.node 390406 2 .leaf .leaf) (.node 390416 2 .leaf .leaf))))) (.node 390507 1 (.node 390466 2 (.node 390446 2 (.node 390436 2 (.node 390427 1 (.node 390426 2 .leaf .leaf) .leaf) (.node 390437 1 .leaf .leaf)) (.node 390456 2 (.node 390447 1 .leaf .leaf) (.node 390457 1 .leaf .leaf))) (.node 390487 1 (.node 390477 1 (.node 390476 2 (.node 390467 1 .leaf .leaf) .leaf) (.node 390486 2 .leaf .leaf)) (.node 390497 1 (.node 390496 2 .leaf .leaf) (.node 390506 2 .leaf .leaf)))) (.node 390556 2 (.node 390536 2 (.node 390526 2 (.node 390517 1 (.node 390516 2 .leaf .leaf) .leaf) (.node 390527 1 .leaf .leaf)) (.node 390546 2 (.node 390537 1 .leaf .leaf) (.node 390547 1 .leaf .leaf))) (.node 390576 2 (.node 390566 2 (.node 390557 1 .leaf .leaf) (.node 390567 1 .leaf .leaf)) (.node 390586 2 (.node 390577 1 .leaf .leaf) (.node 390587 1 .leaf .leaf)))))) (.node 391047 1 (.node 390966 2 (.node 390917 1 (.node 390897 1 (.node 390887 1 (.node 390886 5 (.node 390597 1 .leaf .leaf) .leaf) (.node 390896 2 .leaf .leaf)) (.node 390907 1 (.node 390906 2 .leaf .leaf) (.node 390916 2 .leaf .leaf))) (.node 390946 2 (.node 390936 2 (.node 390927 1 (.node 390926 2 .leaf .leaf) .leaf) (.node 390937 1 .leaf .leaf)) (.node 390956 2 (.node 390947 1 .leaf .leaf) (.node 390957 1 .leaf .leaf)))) (.node 391007 1 (.node 390987 1 (.node 390977 1 (.node 390976 2 (.node 390967 1 .leaf .leaf) .leaf) (.node 390986 2 .leaf .leaf)) (.node 390997 1 (.node 390996 2 .leaf .leaf) (.node 391006 2 .leaf .leaf))) (.node 391027 1 (.node 391017 1 (.node 391016 2 .leaf .leaf) (.node 391026 2 .leaf .leaf)) (.node 391037 1 (.node 391036 2 .leaf .leaf) (.node 391046 2 .leaf .leaf))))) (.node 391137 1 (.node 391096 2 (.node 391076 2 (.node 391066 2 (.node 391057 1 (.node 391056 2 .leaf .leaf) .leaf) (.node 391067 1 .leaf .leaf)) (.node 391086 2 (.node 391077 1 .leaf .leaf) (.node 391087 1 .leaf .leaf))) (.node 391117 1 (.node 391107 1 (.node 391106 2 (.node 391097 1 .leaf .leaf) .leaf) (.node 391116 2 .leaf .leaf)) (.node 391127 1 (.node 391126 2 .leaf .leaf) (.node 391136 2 .leaf .leaf)))) (.node 391186 1 (.node 391166 1 (.node 391156 2 (.node 391147 1 (.node 391146 2 .leaf .leaf) .leaf) (.node 391157 1 .leaf .leaf)) (.node 391176 1 (.node 391167 4 .leaf .leaf) (.node 391177 1 .leaf .leaf))) (.node 391206 1 (.node 391196 1 (.node 391187 1 .leaf .leaf) (.node 391197 1 .leaf .leaf)) (.node 391216 1 (.node 391207 1 .leaf .leaf) (.node 391217 1 .leaf .leaf)))))))) (.node 474556 1 (.node 471706 1 (.node 391397 1 (.node 391316 1 (.node 391267 1 (.node 391247 1 (.node 391237 1 (.node 391236 1 (.node 391227 1 .leaf .leaf) .leaf) (.node 391246 1 .leaf .leaf)) (.node 391257 1 (.node 391256 1 .leaf .leaf) (.node 391266 1 .leaf .leaf))) (.node 391296 1 (.node 391286 1 (.node 391277 1 (.node 391276 1 .leaf .leaf) .leaf) (.node 391287 1 .leaf .leaf)) (.node 391306 1 (.node 391297 1 .leaf .leaf) (.node 391307 1 .leaf .leaf)))) (.node 391357 1 (.node 391337 1 (.node 391327 1 (.node 391326 1 (.node 391317 1 .leaf .leaf) .leaf) (.node 391336 1 .leaf .leaf)) (.node 391347 1 (.node 391346 1 .leaf .leaf) (.node 391356 1 .leaf .leaf))) (.node 391377 1 (.node 391367 1 (.node 391366 1 .leaf .leaf) (.node 391376 1 .leaf .leaf)) (.node 391387 1 (.node 391386 1 .leaf .leaf) (.node 391396 1 .leaf .leaf))))) (.node 471536 1 (.node 391726 3 (.node 391426 1 (.node 391416 1 (.node 391407 1 (.node 391406 1 .leaf .leaf) .leaf) (.node 391417 1 .leaf .leaf)) (.node 391436 1 (.node 391427 1 .leaf .leaf) (.node 391437 1 .leaf .leaf))) (.node 471249 2 (.node 470689 2 (.node 470687 2 (.node 391729 3 .leaf .leaf) .leaf) (.node 471247 2 .leaf .leaf)) (.node 471516 1 (.node 471257 3 .leaf .leaf) (.node 471526 3 .leaf .leaf)))) (.node 471626 1 (.node 471586 1 (.node 471566 1 (.node 471556 1 (.node 471546 1 .leaf .leaf) .leaf) (.node 471576 1 .leaf .leaf)) (.node 471606 1 (.node 471596 1 .leaf .leaf) (.node 471616 1 .leaf .leaf))) (.node 471666 1 (.node 471646 1 (.node 471636 1 .leaf .leaf) (.node 471656 1 .leaf .leaf)) (.node 471686 1 (.node 471676 1 .leaf .leaf) (.node 471696 1 .leaf .leaf)))))) (.node 472336 1 (.node 472166 1 (.node 471796 1 (.node 471756 1 (.node 471736 1 (.node 471726 1 (.node 471716 1 .leaf .leaf) .leaf) (.node 471746 1 .leaf .leaf)) (.node 471776 1 (.node 471766 1 .leaf .leaf) (.node 471786 1 .leaf .leaf))) (.node 472126 1 (.node 472106 1 (.node 472096 8 (.node 472086 14 .leaf .leaf) .leaf) (.node 472116 1 .leaf .leaf)) (.node 472146 1 (.node 472136 1 .leaf .leaf) (.node 472156 1 .leaf .leaf)))) (.node 472256 1 (.node 472216 1 (.node 472196 1 (.node 472186 1 (.node 472176 1 .leaf .leaf) .leaf) (.node 472206 1 .leaf .leaf)) (.node 472236 1 (.node 472226 1 .leaf .leaf) (.node 472246 1 .leaf .leaf))) (.node 472296 1 (.node 472276 1 (.node 472266 1 .leaf .leaf) (.node 472286 1 .leaf .leaf)) (.node 472316 1 (.node 472306 1 .leaf .leaf) (.node 472326 1 .leaf .leaf))))) (.node 474386 1 (.node 472937 1 (.node 472377 1 (.node 472367 1 (.node 472356 1 (.node 472346 1 .leaf .leaf) .leaf) (.node 472369 1 .leaf .leaf)) (.node 472927 4 (.node 472636 1 .leaf .leaf) (.node 472929 1 .leaf .leaf))) (.node 474346 1 (.node 474326 3 (.node 473489 1 (.node 473487 2 .leaf .leaf) .leaf) (.node 474336 1 .leaf .leaf)) (.node 474366 1 (.node 474356 1 .leaf .leaf) (.node 474376 1 .leaf .leaf)))) (.node 474476 1 (.node 474436 1 (.node 474416 1 (.node 474406 1 (.node 474396 1 .leaf .leaf) .leaf) (.node 474426 1 .leaf .leaf)) (.node 474456 1 (.node 474446 1 .leaf .leaf) (.node 474466 1 .leaf .leaf))) (.node 474516 1 (.node 474496 1 (.node 474486 1 .leaf .leaf) (.node 474506 1 .leaf .leaf)) (.node 474536 1 (.node 474526 1 .leaf .leaf) (.node 474546 1 .leaf .leaf))))))) (.node 477746 1 (.node 476287 1 (.node 475016 1 (.node 474926 1 (.node 474886 2 (.node 474586 1 (.node 474576 1 (.node 474566 1 .leaf .leaf) .leaf) (.node 474596 1 .leaf .leaf)) (.node 474906 1 (.node 474896 1 .leaf .leaf) (.node 474916 1 .leaf .leaf))) (.node 474976 1 (.node 474956 1 (.node 474946 1 (.node 474936 1 .leaf .leaf) .leaf) (.node 474966 1 .leaf .leaf)) (.node 474996 1 (.node 474986 1 .leaf .leaf) (.node 475006 1 .leaf .leaf)))) (.node 475106 1 (.node 475066 1 (.node 475046 1 (.node 475036 1 (.node 475026 1 .leaf .leaf) .leaf) (.node 475056 1 .leaf .leaf)) (.node 475086 1 (.node 475076 1 .leaf .leaf) (.node 475096 1 .leaf .leaf))) (.node 475146 1 (.node 475126 1 (.node 475116 1 .leaf .leaf) (.node 475136 1 .leaf .leaf)) (.node 475167 2 (.node 475156 1 .leaf .leaf) (.node 475729 1 .leaf .leaf))))) (.node 477296 1 (.node 477206 1 (.node 477166 1 (.node 477146 1 (.node 477136 1 (.node 477126 2 .leaf .leaf) .leaf) (.node 477156 1 .leaf .leaf)) (.node 477186 1 (.node 477176 1 .leaf .leaf) (.node 477196 1 .leaf .leaf))) (.node 477256 1 (.node 477236 1 (.node 477226 1 (.node 477216 1 .leaf .leaf) .leaf) (.node 477246 1 .leaf .leaf)) (.node 477276 1 (.node 477266 1 .leaf .leaf) (.node 477286 1 .leaf .leaf)))) (.node 477386 1 (.node 477346 1 (.node 477326 1 (.node 477316 1 (.node 477306 1 .leaf .leaf) .leaf) (.node 477336 1 .leaf .leaf)) (.node 477366 1 (.node 477356 1 .leaf .leaf) (.node 477376 1 .leaf .leaf))) (.node 477706 1 (.node 477686 2 (.node 477396 1 .leaf .leaf) (.node 477696 1 .leaf .leaf)) (.node 477726 1 (.node 477716 1 .leaf .leaf) (.node 477736 1 .leaf .leaf)))))) (.node 480026 1 (.node 477926 1 (.node 477836 1 (.node 477796 1 (.node 477776 1 (.node 477766 1 (.node 477756 1 .leaf .leaf) .leaf) (.node 477786 1 .leaf .leaf)) (.node 477816 1 (.node 477806 1 .leaf .leaf) (.node 477826 1 .leaf .leaf))) (.node 477886 1 (.node 477866 1 (.node 477856 1 (.node 477846 1 .leaf .leaf) .leaf) (.node 477876 1 .leaf .leaf)) (.node 477906 1 (.node 477896 1 .leaf .leaf) (.node 477916 1 .leaf .leaf)))) (.node 479946 1 (.node 478529 1 (.node 477956 1 (.node 477946 1 (.node 477936 1 .leaf .leaf) .leaf) (.node 477967 2 .leaf .leaf)) (.node 479926 1 (.node 479087 1 .leaf .leaf) (.node 479936 1 .leaf .leaf))) (.node 479986 1 (.node 479966 1 (.node 479956 1 .leaf .leaf) (.node 479976 1 .leaf .leaf)) (.node 480006 1 (.node 479996 1 .leaf .leaf) (.node 480016 1 .leaf .leaf))))) (.node 480486 2 (.node 480116 1 (.node 480076 1 (.node 480056 1 (.node 480046 1 (.node 480036 1 .leaf .leaf) .leaf) (.node 480066 1 .leaf .leaf)) (.node 480096 1 (.node 480086 1 .leaf .leaf) (.node 480106 1 .leaf .leaf))) (.node 480166 1 (.node 480146 1 (.node 480136 1 (.node 480126 1 .leaf .leaf) .leaf) (.node 480156 1 .leaf .leaf)) (.node 480186 1 (.node 480176 1 .leaf .leaf) (.node 480196 1 .leaf .leaf)))) (.node 480576 1 (.node 480536 1 (.node 480516 1 (.node 480506 1 (.node 480496 1 .leaf .leaf) .leaf) (.node 480526 1 .leaf .leaf)) (.node 480556 1 (.node 480546 1 .leaf .leaf) (.node 480566 1 .leaf .leaf))) (.node 480616 1 (.node 480596 1 (.node 480586 1 .leaf .leaf) (.node 480606 1 .leaf .leaf)) (.node 480636 1 (.node 480626 1 .leaf .leaf) (.node 480646 1 .leaf .leaf)))))))))
private def tnaf2W3Tree_L_R_R_R : RankBst := (.node 494506 1 (.node 488406 1 (.node 483567 2 (.node 482936 1 (.node 482766 1 (.node 480746 1 (.node 480706 1 (.node 480686 1 (.node 480676 1 (.node 480666 1 .leaf .leaf) .leaf) (.node 480696 1 .leaf .leaf)) (.node 480726 1 (.node 480716 1 .leaf .leaf) (.node 480736 1 .leaf .leaf))) (.node 482726 1 (.node 481329 1 (.node 480767 2 (.node 480756 1 .leaf .leaf) .leaf) (.node 481887 1 .leaf .leaf)) (.node 482746 1 (.node 482736 1 .leaf .leaf) (.node 482756 1 .leaf .leaf)))) (.node 482856 1 (.node 482816 1 (.node 482796 1 (.node 482786 1 (.node 482776 1 .leaf .leaf) .leaf) (.node 482806 1 .leaf .leaf)) (.node 482836 1 (.node 482826 1 .leaf .leaf) (.node 482846 1 .leaf .leaf))) (.node 482896 1 (.node 482876 1 (.node 482866 1 .leaf .leaf) (.node 482886 1 .leaf .leaf)) (.node 482916 1 (.node 482906 1 .leaf .leaf) (.node 482926 1 .leaf .leaf))))) (.node 483396 1 (.node 483306 1 (.node 482986 1 (.node 482966 1 (.node 482956 1 (.node 482946 1 .leaf .leaf) .leaf) (.node 482976 1 .leaf .leaf)) (.node 483286 2 (.node 482996 1 .leaf .leaf) (.node 483296 1 .leaf .leaf))) (.node 483356 1 (.node 483336 1 (.node 483326 1 (.node 483316 1 .leaf .leaf) .leaf) (.node 483346 1 .leaf .leaf)) (.node 483376 1 (.node 483366 1 .leaf .leaf) (.node 483386 1 .leaf .leaf)))) (.node 483486 1 (.node 483446 1 (.node 483426 1 (.node 483416 1 (.node 483406 1 .leaf .leaf) .leaf) (.node 483436 1 .leaf .leaf)) (.node 483466 1 (.node 483456 1 .leaf .leaf) (.node 483476 1 .leaf .leaf))) (.node 483526 1 (.node 483506 1 (.node 483496 1 .leaf .leaf) (.node 483516 1 .leaf .leaf)) (.node 483546 1 (.node 483536 1 .leaf .leaf) (.node 483556 1 .leaf .leaf)))))) (.node 486126 1 (.node 485676 1 (.node 485586 1 (.node 485546 1 (.node 485526 1 (.node 484687 1 (.node 484129 1 .leaf .leaf) .leaf) (.node 485536 1 .leaf .leaf)) (.node 485566 1 (.node 485556 1 .leaf .leaf) (.node 485576 1 .leaf .leaf))) (.node 485636 1 (.node 485616 1 (.node 485606 1 (.node 485596 1 .leaf .leaf) .leaf) (.node 485626 1 .leaf .leaf)) (.node 485656 1 (.node 485646 1 .leaf .leaf) (.node 485666 1 .leaf .leaf)))) (.node 485766 1 (.node 485726 1 (.node 485706 1 (.node 485696 1 (.node 485686 1 .leaf .leaf) .leaf) (.node 485716 1 .leaf .leaf)) (.node 485746 1 (.node 485736 1 .leaf .leaf) (.node 485756 1 .leaf .leaf))) (.node 486086 2 (.node 485786 1 (.node 485776 1 .leaf .leaf) (.node 485796 1 .leaf .leaf)) (.node 486106 1 (.node 486096 1 .leaf .leaf) (.node 486116 1 .leaf .leaf))))) (.node 486306 1 (.node 486216 1 (.node 486176 1 (.node 486156 1 (.node 486146 1 (.node 486136 1 .leaf .leaf) .leaf) (.node 486166 1 .leaf .leaf)) (.node 486196 1 (.node 486186 1 .leaf .leaf) (.node 486206 1 .leaf .leaf))) (.node 486266 1 (.node 486246 1 (.node 486236 1 (.node 486226 1 .leaf .leaf) .leaf) (.node 486256 1 .leaf .leaf)) (.node 486286 1 (.node 486276 1 .leaf .leaf) (.node 486296 1 .leaf .leaf)))) (.node 488326 1 (.node 486356 1 (.node 486336 1 (.node 486326 1 (.node 486316 1 .leaf .leaf) .leaf) (.node 486346 1 .leaf .leaf)) (.node 486929 1 (.node 486367 2 .leaf .leaf) (.node 487487 1 .leaf .leaf))) (.node 488366 1 (.node 488346 1 (.node 488336 1 .leaf .leaf) (.node 488356 1 .leaf .leaf)) (.node 488386 1 (.node 488376 1 .leaf .leaf) (.node 488396 1 .leaf .leaf))))))) (.node 491316 1 (.node 489036 1 (.node 488586 1 (.node 488496 1 (.node 488456 1 (.node 488436 1 (.node 488426 1 (.node 488416 1 .leaf .leaf) .leaf) (.node 488446 1 .leaf .leaf)) (.node 488476 1 (.node 488466 1 .leaf .leaf) (.node 488486 1 .leaf .leaf))) (.node 488546 1 (.node 488526 1 (.node 488516 1 (.node 488506 1 .leaf .leaf) .leaf) (.node 488536 1 .leaf .leaf)) (.node 488566 1 (.node 488556 1 .leaf .leaf) (.node 488576 1 .leaf .leaf)))) (.node 488956 1 (.node 488916 1 (.node 488896 1 (.node 488886 2 (.node 488596 1 .leaf .leaf) .leaf) (.node 488906 1 .leaf .leaf)) (.node 488936 1 (.node 488926 1 .leaf .leaf) (.node 488946 1 .leaf .leaf))) (.node 488996 1 (.node 488976 1 (.node 488966 1 .leaf .leaf) (.node 488986 1 .leaf .leaf)) (.node 489016 1 (.node 489006 1 .leaf .leaf) (.node 489026 1 .leaf .leaf))))) (.node 491146 1 (.node 489126 1 (.node 489086 1 (.node 489066 1 (.node 489056 1 (.node 489046 1 .leaf .leaf) .leaf) (.node 489076 1 .leaf .leaf)) (.node 489106 1 (.node 489096 1 .leaf .leaf) (.node 489116 1 .leaf .leaf))) (.node 489729 1 (.node 489156 1 (.node 489146 1 (.node 489136 1 .leaf .leaf) .leaf) (.node 489167 2 .leaf .leaf)) (.node 491126 1 (.node 490287 1 .leaf .leaf) (.node 491136 1 .leaf .leaf)))) (.node 491236 1 (.node 491196 1 (.node 491176 1 (.node 491166 1 (.node 491156 1 .leaf .leaf) .leaf) (.node 491186 1 .leaf .leaf)) (.node 491216 1 (.node 491206 1 .leaf .leaf) (.node 491226 1 .leaf .leaf))) (.node 491276 1 (.node 491256 1 (.node 491246 1 .leaf .leaf) (.node 491266 1 .leaf .leaf)) (.node 491296 1 (.node 491286 1 .leaf .leaf) (.node 491306 1 .leaf .leaf)))))) (.node 491946 1 (.node 491776 1 (.node 491686 2 (.node 491366 1 (.node 491346 1 (.node 491336 1 (.node 491326 1 .leaf .leaf) .leaf) (.node 491356 1 .leaf .leaf)) (.node 491386 1 (.node 491376 1 .leaf .leaf) (.node 491396 1 .leaf .leaf))) (.node 491736 1 (.node 491716 1 (.node 491706 1 (.node 491696 1 .leaf .leaf) .leaf) (.node 491726 1 .leaf .leaf)) (.node 491756 1 (.node 491746 1 .leaf .leaf) (.node 491766 1 .leaf .leaf)))) (.node 491866 1 (.node 491826 1 (.node 491806 1 (.node 491796 1 (.node 491786 1 .leaf .leaf) .leaf) (.node 491816 1 .leaf .leaf)) (.node 491846 1 (.node 491836 1 .leaf .leaf) (.node 491856 1 .leaf .leaf))) (.node 491906 1 (.node 491886 1 (.node 491876 1 .leaf .leaf) (.node 491896 1 .leaf .leaf)) (.node 491926 1 (.node 491916 1 .leaf .leaf) (.node 491936 1 .leaf .leaf))))) (.node 494056 1 (.node 493966 1 (.node 493926 1 (.node 492529 1 (.node 491967 2 (.node 491956 1 .leaf .leaf) .leaf) (.node 493087 1 .leaf .leaf)) (.node 493946 1 (.node 493936 1 .leaf .leaf) (.node 493956 1 .leaf .leaf))) (.node 494016 1 (.node 493996 1 (.node 493986 1 (.node 493976 1 .leaf .leaf) .leaf) (.node 494006 1 .leaf .leaf)) (.node 494036 1 (.node 494026 1 .leaf .leaf) (.node 494046 1 .leaf .leaf)))) (.node 494146 1 (.node 494106 1 (.node 494086 1 (.node 494076 1 (.node 494066 1 .leaf .leaf) .leaf) (.node 494096 1 .leaf .leaf)) (.node 494126 1 (.node 494116 1 .leaf .leaf) (.node 494136 1 .leaf .leaf))) (.node 494186 1 (.node 494166 1 (.node 494156 1 .leaf .leaf) (.node 494176 1 .leaf .leaf)) (.node 494486 2 (.node 494196 1 .leaf .leaf) (.node 494496 1 .leaf .leaf)))))))) (.node 500326 1 (.node 497416 1 (.node 496786 1 (.node 494686 1 (.node 494596 1 (.node 494556 1 (.node 494536 1 (.node 494526 1 (.node 494516 1 .leaf .leaf) .leaf) (.node 494546 1 .leaf .leaf)) (.node 494576 1 (.node 494566 1 .leaf .leaf) (.node 494586 1 .leaf .leaf))) (.node 494646 1 (.node 494626 1 (.node 494616 1 (.node 494606 1 .leaf .leaf) .leaf) (.node 494636 1 .leaf .leaf)) (.node 494666 1 (.node 494656 1 .leaf .leaf) (.node 494676 1 .leaf .leaf)))) (.node 495329 1 (.node 494736 1 (.node 494716 1 (.node 494706 1 (.node 494696 1 .leaf .leaf) .leaf) (.node 494726 1 .leaf .leaf)) (.node 494756 1 (.node 494746 1 .leaf .leaf) (.node 494767 2 .leaf .leaf))) (.node 496746 1 (.node 496726 1 (.node 495887 1 .leaf .leaf) (.node 496736 1 .leaf .leaf)) (.node 496766 1 (.node 496756 1 .leaf .leaf) (.node 496776 1 .leaf .leaf))))) (.node 496966 1 (.node 496876 1 (.node 496836 1 (.node 496816 1 (.node 496806 1 (.node 496796 1 .leaf .leaf) .leaf) (.node 496826 1 .leaf .leaf)) (.node 496856 1 (.node 496846 1 .leaf .leaf) (.node 496866 1 .leaf .leaf))) (.node 496926 1 (.node 496906 1 (.node 496896 1 (.node 496886 1 .leaf .leaf) .leaf) (.node 496916 1 .leaf .leaf)) (.node 496946 1 (.node 496936 1 .leaf .leaf) (.node 496956 1 .leaf .leaf)))) (.node 497336 1 (.node 497296 1 (.node 496996 1 (.node 496986 1 (.node 496976 1 .leaf .leaf) .leaf) (.node 497286 2 .leaf .leaf)) (.node 497316 1 (.node 497306 1 .leaf .leaf) (.node 497326 1 .leaf .leaf))) (.node 497376 1 (.node 497356 1 (.node 497346 1 .leaf .leaf) (.node 497366 1 .leaf .leaf)) (.node 497396 1 (.node 497386 1 .leaf .leaf) (.node 497406 1 .leaf .leaf)))))) (.node 499696 1 (.node 499526 1 (.node 497506 1 (.node 497466 1 (.node 497446 1 (.node 497436 1 (.node 497426 1 .leaf .leaf) .leaf) (.node 497456 1 .leaf .leaf)) (.node 497486 1 (.node 497476 1 .leaf .leaf) (.node 497496 1 .leaf .leaf))) (.node 497556 1 (.node 497536 1 (.node 497526 1 (.node 497516 1 .leaf .leaf) .leaf) (.node 497546 1 .leaf .leaf)) (.node 498129 1 (.node 497567 2 .leaf .leaf) (.node 498687 1 .leaf .leaf)))) (.node 499616 1 (.node 499576 1 (.node 499556 1 (.node 499546 1 (.node 499536 1 .leaf .leaf) .leaf) (.node 499566 1 .leaf .leaf)) (.node 499596 1 (.node 499586 1 .leaf .leaf) (.node 499606 1 .leaf .leaf))) (.node 499656 1 (.node 499636 1 (.node 499626 1 .leaf .leaf) (.node 499646 1 .leaf .leaf)) (.node 499676 1 (.node 499666 1 .leaf .leaf) (.node 499686 1 .leaf .leaf))))) (.node 500156 1 (.node 499786 1 (.node 499746 1 (.node 499726 1 (.node 499716 1 (.node 499706 1 .leaf .leaf) .leaf) (.node 499736 1 .leaf .leaf)) (.node 499766 1 (.node 499756 1 .leaf .leaf) (.node 499776 1 .leaf .leaf))) (.node 500116 1 (.node 500096 1 (.node 500086 2 (.node 499796 1 .leaf .leaf) .leaf) (.node 500106 1 .leaf .leaf)) (.node 500136 1 (.node 500126 1 .leaf .leaf) (.node 500146 1 .leaf .leaf)))) (.node 500246 1 (.node 500206 1 (.node 500186 1 (.node 500176 1 (.node 500166 1 .leaf .leaf) .leaf) (.node 500196 1 .leaf .leaf)) (.node 500226 1 (.node 500216 1 .leaf .leaf) (.node 500236 1 .leaf .leaf))) (.node 500286 1 (.node 500266 1 (.node 500256 1 .leaf .leaf) (.node 500276 1 .leaf .leaf)) (.node 500306 1 (.node 500296 1 .leaf .leaf) (.node 500316 1 .leaf .leaf))))))) (.node 505166 1 (.node 502886 2 (.node 502436 1 (.node 502346 1 (.node 500929 1 (.node 500356 1 (.node 500346 1 (.node 500336 1 .leaf .leaf) .leaf) (.node 500367 2 .leaf .leaf)) (.node 502326 1 (.node 501487 1 .leaf .leaf) (.node 502336 1 .leaf .leaf))) (.node 502396 1 (.node 502376 1 (.node 502366 1 (.node 502356 1 .leaf .leaf) .leaf) (.node 502386 1 .leaf .leaf)) (.node 502416 1 (.node 502406 1 .leaf .leaf) (.node 502426 1 .leaf .leaf)))) (.node 502526 1 (.node 502486 1 (.node 502466 1 (.node 502456 1 (.node 502446 1 .leaf .leaf) .leaf) (.node 502476 1 .leaf .leaf)) (.node 502506 1 (.node 502496 1 .leaf .leaf) (.node 502516 1 .leaf .leaf))) (.node 502566 1 (.node 502546 1 (.node 502536 1 .leaf .leaf) (.node 502556 1 .leaf .leaf)) (.node 502586 1 (.node 502576 1 .leaf .leaf) (.node 502596 1 .leaf .leaf))))) (.node 503066 1 (.node 502976 1 (.node 502936 1 (.node 502916 1 (.node 502906 1 (.node 502896 1 .leaf .leaf) .leaf) (.node 502926 1 .leaf .leaf)) (.node 502956 1 (.node 502946 1 .leaf .leaf) (.node 502966 1 .leaf .leaf))) (.node 503026 1 (.node 503006 1 (.node 502996 1 (.node 502986 1 .leaf .leaf) .leaf) (.node 503016 1 .leaf .leaf)) (.node 503046 1 (.node 503036 1 .leaf .leaf) (.node 503056 1 .leaf .leaf)))) (.node 503156 1 (.node 503116 1 (.node 503096 1 (.node 503086 1 (.node 503076 1 .leaf .leaf) .leaf) (.node 503106 1 .leaf .leaf)) (.node 503136 1 (.node 503126 1 .leaf .leaf) (.node 503146 1 .leaf .leaf))) (.node 505126 1 (.node 503729 1 (.node 503167 2 .leaf .leaf) (.node 504287 1 .leaf .leaf)) (.node 505146 1 (.node 505136 1 .leaf .leaf) (.node 505156 1 .leaf .leaf)))))) (.node 505796 1 (.node 505346 1 (.node 505256 1 (.node 505216 1 (.node 505196 1 (.node 505186 1 (.node 505176 1 .leaf .leaf) .leaf) (.node 505206 1 .leaf .leaf)) (.node 505236 1 (.node 505226 1 .leaf .leaf) (.node 505246 1 .leaf .leaf))) (.node 505306 1 (.node 505286 1 (.node 505276 1 (.node 505266 1 .leaf .leaf) .leaf) (.node 505296 1 .leaf .leaf)) (.node 505326 1 (.node 505316 1 .leaf .leaf) (.node 505336 1 .leaf .leaf)))) (.node 505716 1 (.node 505396 1 (.node 505376 1 (.node 505366 1 (.node 505356 1 .leaf .leaf) .leaf) (.node 505386 1 .leaf .leaf)) (.node 505696 1 (.node 505686 2 .leaf .leaf) (.node 505706 1 .leaf .leaf))) (.node 505756 1 (.node 505736 1 (.node 505726 1 .leaf .leaf) (.node 505746 1 .leaf .leaf)) (.node 505776 1 (.node 505766 1 .leaf .leaf) (.node 505786 1 .leaf .leaf))))) (.node 505967 2 (.node 505886 1 (.node 505846 1 (.node 505826 1 (.node 505816 1 (.node 505806 1 .leaf .leaf) .leaf) (.node 505836 1 .leaf .leaf)) (.node 505866 1 (.node 505856 1 .leaf .leaf) (.node 505876 1 .leaf .leaf))) (.node 505926 1 (.node 505906 1 (.node 505896 1 .leaf .leaf) (.node 505916 1 .leaf .leaf)) (.node 505946 1 (.node 505936 1 .leaf .leaf) (.node 505956 1 .leaf .leaf)))) (.node 507986 1 (.node 507946 1 (.node 507926 1 (.node 507087 1 (.node 506529 1 .leaf .leaf) .leaf) (.node 507936 1 .leaf .leaf)) (.node 507966 1 (.node 507956 1 .leaf .leaf) (.node 507976 1 .leaf .leaf))) (.node 508026 1 (.node 508006 1 (.node 507996 1 .leaf .leaf) (.node 508016 1 .leaf .leaf)) (.node 508046 1 (.node 508036 1 .leaf .leaf) (.node 508056 1 .leaf .leaf)))))))))
private def tnaf2W3Tree_L_R_L : RankBst := (.node 373726 2 tnaf2W3Tree_L_R_L_L tnaf2W3Tree_L_R_L_R)
private def tnaf2W3Tree_L_R_R : RankBst := (.node 480656 1 tnaf2W3Tree_L_R_R_L tnaf2W3Tree_L_R_R_R)
private def tnaf2W3Tree_L_L : RankBst := (.node 334257 1 tnaf2W3Tree_L_L_L tnaf2W3Tree_L_L_R)
private def tnaf2W3Tree_L_R : RankBst := (.node 387437 1 tnaf2W3Tree_L_R_L tnaf2W3Tree_L_R_R)
private def tnaf2W3Tree_R_L_L_L : RankBst := (.node 521087 1 (.node 514166 1 (.node 510976 1 (.node 508696 1 (.node 508526 1 (.node 508156 1 (.node 508116 1 (.node 508096 1 (.node 508086 1 (.node 508076 1 .leaf .leaf) .leaf) (.node 508106 1 .leaf .leaf)) (.node 508136 1 (.node 508126 1 .leaf .leaf) (.node 508146 1 .leaf .leaf))) (.node 508486 2 (.node 508186 1 (.node 508176 1 (.node 508166 1 .leaf .leaf) .leaf) (.node 508196 1 .leaf .leaf)) (.node 508506 1 (.node 508496 1 .leaf .leaf) (.node 508516 1 .leaf .leaf)))) (.node 508616 1 (.node 508576 1 (.node 508556 1 (.node 508546 1 (.node 508536 1 .leaf .leaf) .leaf) (.node 508566 1 .leaf .leaf)) (.node 508596 1 (.node 508586 1 .leaf .leaf) (.node 508606 1 .leaf .leaf))) (.node 508656 1 (.node 508636 1 (.node 508626 1 .leaf .leaf) (.node 508646 1 .leaf .leaf)) (.node 508676 1 (.node 508666 1 .leaf .leaf) (.node 508686 1 .leaf .leaf))))) (.node 510806 1 (.node 509887 1 (.node 508746 1 (.node 508726 1 (.node 508716 1 (.node 508706 1 .leaf .leaf) .leaf) (.node 508736 1 .leaf .leaf)) (.node 508767 2 (.node 508756 1 .leaf .leaf) (.node 509329 1 .leaf .leaf))) (.node 510766 1 (.node 510746 1 (.node 510736 1 (.node 510726 1 .leaf .leaf) .leaf) (.node 510756 1 .leaf .leaf)) (.node 510786 1 (.node 510776 1 .leaf .leaf) (.node 510796 1 .leaf .leaf)))) (.node 510896 1 (.node 510856 1 (.node 510836 1 (.node 510826 1 (.node 510816 1 .leaf .leaf) .leaf) (.node 510846 1 .leaf .leaf)) (.node 510876 1 (.node 510866 1 .leaf .leaf) (.node 510886 1 .leaf .leaf))) (.node 510936 1 (.node 510916 1 (.node 510906 1 .leaf .leaf) (.node 510926 1 .leaf .leaf)) (.node 510956 1 (.node 510946 1 .leaf .leaf) (.node 510966 1 .leaf .leaf)))))) (.node 513536 1 (.node 511436 1 (.node 511346 1 (.node 511306 1 (.node 511286 2 (.node 510996 1 (.node 510986 1 .leaf .leaf) .leaf) (.node 511296 1 .leaf .leaf)) (.node 511326 1 (.node 511316 1 .leaf .leaf) (.node 511336 1 .leaf .leaf))) (.node 511396 1 (.node 511376 1 (.node 511366 1 (.node 511356 1 .leaf .leaf) .leaf) (.node 511386 1 .leaf .leaf)) (.node 511416 1 (.node 511406 1 .leaf .leaf) (.node 511426 1 .leaf .leaf)))) (.node 511526 1 (.node 511486 1 (.node 511466 1 (.node 511456 1 (.node 511446 1 .leaf .leaf) .leaf) (.node 511476 1 .leaf .leaf)) (.node 511506 1 (.node 511496 1 .leaf .leaf) (.node 511516 1 .leaf .leaf))) (.node 511567 2 (.node 511546 1 (.node 511536 1 .leaf .leaf) (.node 511556 1 .leaf .leaf)) (.node 512687 1 (.node 512129 1 .leaf .leaf) (.node 513526 1 .leaf .leaf))))) (.node 513716 1 (.node 513626 1 (.node 513586 1 (.node 513566 1 (.node 513556 1 (.node 513546 1 .leaf .leaf) .leaf) (.node 513576 1 .leaf .leaf)) (.node 513606 1 (.node 513596 1 .leaf .leaf) (.node 513616 1 .leaf .leaf))) (.node 513676 1 (.node 513656 1 (.node 513646 1 (.node 513636 1 .leaf .leaf) .leaf) (.node 513666 1 .leaf .leaf)) (.node 513696 1 (.node 513686 1 .leaf .leaf) (.node 513706 1 .leaf .leaf)))) (.node 514086 2 (.node 513766 1 (.node 513746 1 (.node 513736 1 (.node 513726 1 .leaf .leaf) .leaf) (.node 513756 1 .leaf .leaf)) (.node 513786 1 (.node 513776 1 .leaf .leaf) (.node 513796 1 .leaf .leaf))) (.node 514126 1 (.node 514106 1 (.node 514096 1 .leaf .leaf) (.node 514116 1 .leaf .leaf)) (.node 514146 1 (.node 514136 1 .leaf .leaf) (.node 514156 1 .leaf .leaf))))))) (.node 517076 1 (.node 516446 1 (.node 514346 1 (.node 514256 1 (.node 514216 1 (.node 514196 1 (.node 514186 1 (.node 514176 1 .leaf .leaf) .leaf) (.node 514206 1 .leaf .leaf)) (.node 514236 1 (.node 514226 1 .leaf .leaf) (.node 514246 1 .leaf .leaf))) (.node 514306 1 (.node 514286 1 (.node 514276 1 (.node 514266 1 .leaf .leaf) .leaf) (.node 514296 1 .leaf .leaf)) (.node 514326 1 (.node 514316 1 .leaf .leaf) (.node 514336 1 .leaf .leaf)))) (.node 516366 1 (.node 516326 1 (.node 514929 1 (.node 514367 2 (.node 514356 1 .leaf .leaf) .leaf) (.node 515487 1 .leaf .leaf)) (.node 516346 1 (.node 516336 1 .leaf .leaf) (.node 516356 1 .leaf .leaf))) (.node 516406 1 (.node 516386 1 (.node 516376 1 .leaf .leaf) (.node 516396 1 .leaf .leaf)) (.node 516426 1 (.node 516416 1 .leaf .leaf) (.node 516436 1 .leaf .leaf))))) (.node 516906 1 (.node 516536 1 (.node 516496 1 (.node 516476 1 (.node 516466 1 (.node 516456 1 .leaf .leaf) .leaf) (.node 516486 1 .leaf .leaf)) (.node 516516 1 (.node 516506 1 .leaf .leaf) (.node 516526 1 .leaf .leaf))) (.node 516586 1 (.node 516566 1 (.node 516556 1 (.node 516546 1 .leaf .leaf) .leaf) (.node 516576 1 .leaf .leaf)) (.node 516886 2 (.node 516596 1 .leaf .leaf) (.node 516896 1 .leaf .leaf)))) (.node 516996 1 (.node 516956 1 (.node 516936 1 (.node 516926 1 (.node 516916 1 .leaf .leaf) .leaf) (.node 516946 1 .leaf .leaf)) (.node 516976 1 (.node 516966 1 .leaf .leaf) (.node 516986 1 .leaf .leaf))) (.node 517036 1 (.node 517016 1 (.node 517006 1 .leaf .leaf) (.node 517026 1 .leaf .leaf)) (.node 517056 1 (.node 517046 1 .leaf .leaf) (.node 517066 1 .leaf .leaf)))))) (.node 519356 1 (.node 519186 1 (.node 517167 2 (.node 517126 1 (.node 517106 1 (.node 517096 1 (.node 517086 1 .leaf .leaf) .leaf) (.node 517116 1 .leaf .leaf)) (.node 517146 1 (.node 517136 1 .leaf .leaf) (.node 517156 1 .leaf .leaf))) (.node 519146 1 (.node 519126 1 (.node 518287 1 (.node 517729 1 .leaf .leaf) .leaf) (.node 519136 1 .leaf .leaf)) (.node 519166 1 (.node 519156 1 .leaf .leaf) (.node 519176 1 .leaf .leaf)))) (.node 519276 1 (.node 519236 1 (.node 519216 1 (.node 519206 1 (.node 519196 1 .leaf .leaf) .leaf) (.node 519226 1 .leaf .leaf)) (.node 519256 1 (.node 519246 1 .leaf .leaf) (.node 519266 1 .leaf .leaf))) (.node 519316 1 (.node 519296 1 (.node 519286 1 .leaf .leaf) (.node 519306 1 .leaf .leaf)) (.node 519336 1 (.node 519326 1 .leaf .leaf) (.node 519346 1 .leaf .leaf))))) (.node 519816 1 (.node 519726 1 (.node 519686 2 (.node 519386 1 (.node 519376 1 (.node 519366 1 .leaf .leaf) .leaf) (.node 519396 1 .leaf .leaf)) (.node 519706 1 (.node 519696 1 .leaf .leaf) (.node 519716 1 .leaf .leaf))) (.node 519776 1 (.node 519756 1 (.node 519746 1 (.node 519736 1 .leaf .leaf) .leaf) (.node 519766 1 .leaf .leaf)) (.node 519796 1 (.node 519786 1 .leaf .leaf) (.node 519806 1 .leaf .leaf)))) (.node 519906 1 (.node 519866 1 (.node 519846 1 (.node 519836 1 (.node 519826 1 .leaf .leaf) .leaf) (.node 519856 1 .leaf .leaf)) (.node 519886 1 (.node 519876 1 .leaf .leaf) (.node 519896 1 .leaf .leaf))) (.node 519946 1 (.node 519926 1 (.node 519916 1 .leaf .leaf) (.node 519936 1 .leaf .leaf)) (.node 519967 2 (.node 519956 1 .leaf .leaf) (.node 520529 1 .leaf .leaf)))))))) (.node 527736 1 (.node 524826 1 (.node 522546 1 (.node 522096 1 (.node 522006 1 (.node 521966 1 (.node 521946 1 (.node 521936 1 (.node 521926 1 .leaf .leaf) .leaf) (.node 521956 1 .leaf .leaf)) (.node 521986 1 (.node 521976 1 .leaf .leaf) (.node 521996 1 .leaf .leaf))) (.node 522056 1 (.node 522036 1 (.node 522026 1 (.node 522016 1 .leaf .leaf) .leaf) (.node 522046 1 .leaf .leaf)) (.node 522076 1 (.node 522066 1 .leaf .leaf) (.node 522086 1 .leaf .leaf)))) (.node 522186 1 (.node 522146 1 (.node 522126 1 (.node 522116 1 (.node 522106 1 .leaf .leaf) .leaf) (.node 522136 1 .leaf .leaf)) (.node 522166 1 (.node 522156 1 .leaf .leaf) (.node 522176 1 .leaf .leaf))) (.node 522506 1 (.node 522486 2 (.node 522196 1 .leaf .leaf) (.node 522496 1 .leaf .leaf)) (.node 522526 1 (.node 522516 1 .leaf .leaf) (.node 522536 1 .leaf .leaf))))) (.node 522726 1 (.node 522636 1 (.node 522596 1 (.node 522576 1 (.node 522566 1 (.node 522556 1 .leaf .leaf) .leaf) (.node 522586 1 .leaf .leaf)) (.node 522616 1 (.node 522606 1 .leaf .leaf) (.node 522626 1 .leaf .leaf))) (.node 522686 1 (.node 522666 1 (.node 522656 1 (.node 522646 1 .leaf .leaf) .leaf) (.node 522676 1 .leaf .leaf)) (.node 522706 1 (.node 522696 1 .leaf .leaf) (.node 522716 1 .leaf .leaf)))) (.node 524746 1 (.node 523329 1 (.node 522756 1 (.node 522746 1 (.node 522736 1 .leaf .leaf) .leaf) (.node 522767 2 .leaf .leaf)) (.node 524726 1 (.node 523887 1 .leaf .leaf) (.node 524736 1 .leaf .leaf))) (.node 524786 1 (.node 524766 1 (.node 524756 1 .leaf .leaf) (.node 524776 1 .leaf .leaf)) (.node 524806 1 (.node 524796 1 .leaf .leaf) (.node 524816 1 .leaf .leaf)))))) (.node 525456 1 (.node 525286 2 (.node 524916 1 (.node 524876 1 (.node 524856 1 (.node 524846 1 (.node 524836 1 .leaf .leaf) .leaf) (.node 524866 1 .leaf .leaf)) (.node 524896 1 (.node 524886 1 .leaf .leaf) (.node 524906 1 .leaf .leaf))) (.node 524966 1 (.node 524946 1 (.node 524936 1 (.node 524926 1 .leaf .leaf) .leaf) (.node 524956 1 .leaf .leaf)) (.node 524986 1 (.node 524976 1 .leaf .leaf) (.node 524996 1 .leaf .leaf)))) (.node 525376 1 (.node 525336 1 (.node 525316 1 (.node 525306 1 (.node 525296 1 .leaf .leaf) .leaf) (.node 525326 1 .leaf .leaf)) (.node 525356 1 (.node 525346 1 .leaf .leaf) (.node 525366 1 .leaf .leaf))) (.node 525416 1 (.node 525396 1 (.node 525386 1 .leaf .leaf) (.node 525406 1 .leaf .leaf)) (.node 525436 1 (.node 525426 1 .leaf .leaf) (.node 525446 1 .leaf .leaf))))) (.node 527566 1 (.node 525546 1 (.node 525506 1 (.node 525486 1 (.node 525476 1 (.node 525466 1 .leaf .leaf) .leaf) (.node 525496 1 .leaf .leaf)) (.node 525526 1 (.node 525516 1 .leaf .leaf) (.node 525536 1 .leaf .leaf))) (.node 527526 1 (.node 526129 1 (.node 525567 2 (.node 525556 1 .leaf .leaf) .leaf) (.node 526687 1 .leaf .leaf)) (.node 527546 1 (.node 527536 1 .leaf .leaf) (.node 527556 1 .leaf .leaf)))) (.node 527656 1 (.node 527616 1 (.node 527596 1 (.node 527586 1 (.node 527576 1 .leaf .leaf) .leaf) (.node 527606 1 .leaf .leaf)) (.node 527636 1 (.node 527626 1 .leaf .leaf) (.node 527646 1 .leaf .leaf))) (.node 527696 1 (.node 527676 1 (.node 527666 1 .leaf .leaf) (.node 527686 1 .leaf .leaf)) (.node 527716 1 (.node 527706 1 .leaf .leaf) (.node 527726 1 .leaf .leaf))))))) (.node 530926 1 (.node 528367 2 (.node 528196 1 (.node 528106 1 (.node 527786 1 (.node 527766 1 (.node 527756 1 (.node 527746 1 .leaf .leaf) .leaf) (.node 527776 1 .leaf .leaf)) (.node 528086 2 (.node 527796 1 .leaf .leaf) (.node 528096 1 .leaf .leaf))) (.node 528156 1 (.node 528136 1 (.node 528126 1 (.node 528116 1 .leaf .leaf) .leaf) (.node 528146 1 .leaf .leaf)) (.node 528176 1 (.node 528166 1 .leaf .leaf) (.node 528186 1 .leaf .leaf)))) (.node 528286 1 (.node 528246 1 (.node 528226 1 (.node 528216 1 (.node 528206 1 .leaf .leaf) .leaf) (.node 528236 1 .leaf .leaf)) (.node 528266 1 (.node 528256 1 .leaf .leaf) (.node 528276 1 .leaf .leaf))) (.node 528326 1 (.node 528306 1 (.node 528296 1 .leaf .leaf) (.node 528316 1 .leaf .leaf)) (.node 528346 1 (.node 528336 1 .leaf .leaf) (.node 528356 1 .leaf .leaf))))) (.node 530476 1 (.node 530386 1 (.node 530346 1 (.node 530326 1 (.node 529487 1 (.node 528929 1 .leaf .leaf) .leaf) (.node 530336 1 .leaf .leaf)) (.node 530366 1 (.node 530356 1 .leaf .leaf) (.node 530376 1 .leaf .leaf))) (.node 530436 1 (.node 530416 1 (.node 530406 1 (.node 530396 1 .leaf .leaf) .leaf) (.node 530426 1 .leaf .leaf)) (.node 530456 1 (.node 530446 1 .leaf .leaf) (.node 530466 1 .leaf .leaf)))) (.node 530566 1 (.node 530526 1 (.node 530506 1 (.node 530496 1 (.node 530486 1 .leaf .leaf) .leaf) (.node 530516 1 .leaf .leaf)) (.node 530546 1 (.node 530536 1 .leaf .leaf) (.node 530556 1 .leaf .leaf))) (.node 530886 2 (.node 530586 1 (.node 530576 1 .leaf .leaf) (.node 530596 1 .leaf .leaf)) (.node 530906 1 (.node 530896 1 .leaf .leaf) (.node 530916 1 .leaf .leaf)))))) (.node 533206 1 (.node 531106 1 (.node 531016 1 (.node 530976 1 (.node 530956 1 (.node 530946 1 (.node 530936 1 .leaf .leaf) .leaf) (.node 530966 1 .leaf .leaf)) (.node 530996 1 (.node 530986 1 .leaf .leaf) (.node 531006 1 .leaf .leaf))) (.node 531066 1 (.node 531046 1 (.node 531036 1 (.node 531026 1 .leaf .leaf) .leaf) (.node 531056 1 .leaf .leaf)) (.node 531086 1 (.node 531076 1 .leaf .leaf) (.node 531096 1 .leaf .leaf)))) (.node 533126 1 (.node 531156 1 (.node 531136 1 (.node 531126 1 (.node 531116 1 .leaf .leaf) .leaf) (.node 531146 1 .leaf .leaf)) (.node 531729 1 (.node 531167 2 .leaf .leaf) (.node 532287 1 .leaf .leaf))) (.node 533166 1 (.node 533146 1 (.node 533136 1 .leaf .leaf) (.node 533156 1 .leaf .leaf)) (.node 533186 1 (.node 533176 1 .leaf .leaf) (.node 533196 1 .leaf .leaf))))) (.node 533386 1 (.node 533296 1 (.node 533256 1 (.node 533236 1 (.node 533226 1 (.node 533216 1 .leaf .leaf) .leaf) (.node 533246 1 .leaf .leaf)) (.node 533276 1 (.node 533266 1 .leaf .leaf) (.node 533286 1 .leaf .leaf))) (.node 533346 1 (.node 533326 1 (.node 533316 1 (.node 533306 1 .leaf .leaf) .leaf) (.node 533336 1 .leaf .leaf)) (.node 533366 1 (.node 533356 1 .leaf .leaf) (.node 533376 1 .leaf .leaf)))) (.node 533756 1 (.node 533716 1 (.node 533696 1 (.node 533686 2 (.node 533396 1 .leaf .leaf) .leaf) (.node 533706 1 .leaf .leaf)) (.node 533736 1 (.node 533726 1 .leaf .leaf) (.node 533746 1 .leaf .leaf))) (.node 533796 1 (.node 533776 1 (.node 533766 1 .leaf .leaf) (.node 533786 1 .leaf .leaf)) (.node 533816 1 (.node 533806 1 .leaf .leaf) (.node 533826 1 .leaf .leaf)))))))))
private def tnaf2W3Tree_R_L_L_R : RankBst := (.node 547386 1 (.node 541586 1 (.node 536746 1 (.node 536116 1 (.node 535946 1 (.node 533926 1 (.node 533886 1 (.node 533866 1 (.node 533856 1 (.node 533846 1 .leaf .leaf) .leaf) (.node 533876 1 .leaf .leaf)) (.node 533906 1 (.node 533896 1 .leaf .leaf) (.node 533916 1 .leaf .leaf))) (.node 534529 1 (.node 533956 1 (.node 533946 1 (.node 533936 1 .leaf .leaf) .leaf) (.node 533967 2 .leaf .leaf)) (.node 535926 1 (.node 535087 1 .leaf .leaf) (.node 535936 1 .leaf .leaf)))) (.node 536036 1 (.node 535996 1 (.node 535976 1 (.node 535966 1 (.node 535956 1 .leaf .leaf) .leaf) (.node 535986 1 .leaf .leaf)) (.node 536016 1 (.node 536006 1 .leaf .leaf) (.node 536026 1 .leaf .leaf))) (.node 536076 1 (.node 536056 1 (.node 536046 1 .leaf .leaf) (.node 536066 1 .leaf .leaf)) (.node 536096 1 (.node 536086 1 .leaf .leaf) (.node 536106 1 .leaf .leaf))))) (.node 536576 1 (.node 536486 2 (.node 536166 1 (.node 536146 1 (.node 536136 1 (.node 536126 1 .leaf .leaf) .leaf) (.node 536156 1 .leaf .leaf)) (.node 536186 1 (.node 536176 1 .leaf .leaf) (.node 536196 1 .leaf .leaf))) (.node 536536 1 (.node 536516 1 (.node 536506 1 (.node 536496 1 .leaf .leaf) .leaf) (.node 536526 1 .leaf .leaf)) (.node 536556 1 (.node 536546 1 .leaf .leaf) (.node 536566 1 .leaf .leaf)))) (.node 536666 1 (.node 536626 1 (.node 536606 1 (.node 536596 1 (.node 536586 1 .leaf .leaf) .leaf) (.node 536616 1 .leaf .leaf)) (.node 536646 1 (.node 536636 1 .leaf .leaf) (.node 536656 1 .leaf .leaf))) (.node 536706 1 (.node 536686 1 (.node 536676 1 .leaf .leaf) (.node 536696 1 .leaf .leaf)) (.node 536726 1 (.node 536716 1 .leaf .leaf) (.node 536736 1 .leaf .leaf)))))) (.node 539306 1 (.node 538856 1 (.node 538766 1 (.node 538726 1 (.node 537329 1 (.node 536767 2 (.node 536756 1 .leaf .leaf) .leaf) (.node 537887 1 .leaf .leaf)) (.node 538746 1 (.node 538736 1 .leaf .leaf) (.node 538756 1 .leaf .leaf))) (.node 538816 1 (.node 538796 1 (.node 538786 1 (.node 538776 1 .leaf .leaf) .leaf) (.node 538806 1 .leaf .leaf)) (.node 538836 1 (.node 538826 1 .leaf .leaf) (.node 538846 1 .leaf .leaf)))) (.node 538946 1 (.node 538906 1 (.node 538886 1 (.node 538876 1 (.node 538866 1 .leaf .leaf) .leaf) (.node 538896 1 .leaf .leaf)) (.node 538926 1 (.node 538916 1 .leaf .leaf) (.node 538936 1 .leaf .leaf))) (.node 538986 1 (.node 538966 1 (.node 538956 1 .leaf .leaf) (.node 538976 1 .leaf .leaf)) (.node 539286 2 (.node 538996 1 .leaf .leaf) (.node 539296 1 .leaf .leaf))))) (.node 539486 1 (.node 539396 1 (.node 539356 1 (.node 539336 1 (.node 539326 1 (.node 539316 1 .leaf .leaf) .leaf) (.node 539346 1 .leaf .leaf)) (.node 539376 1 (.node 539366 1 .leaf .leaf) (.node 539386 1 .leaf .leaf))) (.node 539446 1 (.node 539426 1 (.node 539416 1 (.node 539406 1 .leaf .leaf) .leaf) (.node 539436 1 .leaf .leaf)) (.node 539466 1 (.node 539456 1 .leaf .leaf) (.node 539476 1 .leaf .leaf)))) (.node 540129 1 (.node 539536 1 (.node 539516 1 (.node 539506 1 (.node 539496 1 .leaf .leaf) .leaf) (.node 539526 1 .leaf .leaf)) (.node 539556 1 (.node 539546 1 .leaf .leaf) (.node 539567 2 .leaf .leaf))) (.node 541546 1 (.node 541526 1 (.node 540687 1 .leaf .leaf) (.node 541536 1 .leaf .leaf)) (.node 541566 1 (.node 541556 1 .leaf .leaf) (.node 541576 1 .leaf .leaf))))))) (.node 544496 1 (.node 542216 1 (.node 541766 1 (.node 541676 1 (.node 541636 1 (.node 541616 1 (.node 541606 1 (.node 541596 1 .leaf .leaf) .leaf) (.node 541626 1 .leaf .leaf)) (.node 541656 1 (.node 541646 1 .leaf .leaf) (.node 541666 1 .leaf .leaf))) (.node 541726 1 (.node 541706 1 (.node 541696 1 (.node 541686 1 .leaf .leaf) .leaf) (.node 541716 1 .leaf .leaf)) (.node 541746 1 (.node 541736 1 .leaf .leaf) (.node 541756 1 .leaf .leaf)))) (.node 542136 1 (.node 542096 1 (.node 541796 1 (.node 541786 1 (.node 541776 1 .leaf .leaf) .leaf) (.node 542086 2 .leaf .leaf)) (.node 542116 1 (.node 542106 1 .leaf .leaf) (.node 542126 1 .leaf .leaf))) (.node 542176 1 (.node 542156 1 (.node 542146 1 .leaf .leaf) (.node 542166 1 .leaf .leaf)) (.node 542196 1 (.node 542186 1 .leaf .leaf) (.node 542206 1 .leaf .leaf))))) (.node 544326 1 (.node 542306 1 (.node 542266 1 (.node 542246 1 (.node 542236 1 (.node 542226 1 .leaf .leaf) .leaf) (.node 542256 1 .leaf .leaf)) (.node 542286 1 (.node 542276 1 .leaf .leaf) (.node 542296 1 .leaf .leaf))) (.node 542356 1 (.node 542336 1 (.node 542326 1 (.node 542316 1 .leaf .leaf) .leaf) (.node 542346 1 .leaf .leaf)) (.node 542929 1 (.node 542367 2 .leaf .leaf) (.node 543487 1 .leaf .leaf)))) (.node 544416 1 (.node 544376 1 (.node 544356 1 (.node 544346 1 (.node 544336 1 .leaf .leaf) .leaf) (.node 544366 1 .leaf .leaf)) (.node 544396 1 (.node 544386 1 .leaf .leaf) (.node 544406 1 .leaf .leaf))) (.node 544456 1 (.node 544436 1 (.node 544426 1 .leaf .leaf) (.node 544446 1 .leaf .leaf)) (.node 544476 1 (.node 544466 1 .leaf .leaf) (.node 544486 1 .leaf .leaf)))))) (.node 545126 1 (.node 544956 1 (.node 544586 1 (.node 544546 1 (.node 544526 1 (.node 544516 1 (.node 544506 1 .leaf .leaf) .leaf) (.node 544536 1 .leaf .leaf)) (.node 544566 1 (.node 544556 1 .leaf .leaf) (.node 544576 1 .leaf .leaf))) (.node 544916 1 (.node 544896 1 (.node 544886 2 (.node 544596 1 .leaf .leaf) .leaf) (.node 544906 1 .leaf .leaf)) (.node 544936 1 (.node 544926 1 .leaf .leaf) (.node 544946 1 .leaf .leaf)))) (.node 545046 1 (.node 545006 1 (.node 544986 1 (.node 544976 1 (.node 544966 1 .leaf .leaf) .leaf) (.node 544996 1 .leaf .leaf)) (.node 545026 1 (.node 545016 1 .leaf .leaf) (.node 545036 1 .leaf .leaf))) (.node 545086 1 (.node 545066 1 (.node 545056 1 .leaf .leaf) (.node 545076 1 .leaf .leaf)) (.node 545106 1 (.node 545096 1 .leaf .leaf) (.node 545116 1 .leaf .leaf))))) (.node 547216 1 (.node 547126 1 (.node 545729 1 (.node 545156 1 (.node 545146 1 (.node 545136 1 .leaf .leaf) .leaf) (.node 545167 2 .leaf .leaf)) (.node 546287 1 (.node 546286 3 .leaf .leaf) (.node 546846 2 .leaf .leaf))) (.node 547176 1 (.node 547156 1 (.node 547146 1 (.node 547136 1 .leaf .leaf) .leaf) (.node 547166 1 .leaf .leaf)) (.node 547196 1 (.node 547186 1 .leaf .leaf) (.node 547206 1 .leaf .leaf)))) (.node 547306 1 (.node 547266 1 (.node 547246 1 (.node 547236 1 (.node 547226 1 .leaf .leaf) .leaf) (.node 547256 1 .leaf .leaf)) (.node 547286 1 (.node 547276 1 .leaf .leaf) (.node 547296 1 .leaf .leaf))) (.node 547346 1 (.node 547326 1 (.node 547316 1 .leaf .leaf) (.node 547336 1 .leaf .leaf)) (.node 547366 1 (.node 547356 1 .leaf .leaf) (.node 547376 1 .leaf .leaf)))))))) (.node 550667 1 (.node 549726 1 (.node 549106 4 (.node 547846 1 (.node 547756 1 (.node 547716 1 (.node 547696 1 (.node 547686 2 (.node 547396 1 .leaf .leaf) .leaf) (.node 547706 1 .leaf .leaf)) (.node 547736 1 (.node 547726 1 .leaf .leaf) (.node 547746 1 .leaf .leaf))) (.node 547806 1 (.node 547786 1 (.node 547776 1 (.node 547766 1 .leaf .leaf) .leaf) (.node 547796 1 .leaf .leaf)) (.node 547826 1 (.node 547816 1 .leaf .leaf) (.node 547836 1 .leaf .leaf)))) (.node 547936 1 (.node 547896 1 (.node 547876 1 (.node 547866 1 (.node 547856 1 .leaf .leaf) .leaf) (.node 547886 1 .leaf .leaf)) (.node 547916 1 (.node 547906 1 .leaf .leaf) (.node 547926 1 .leaf .leaf))) (.node 548526 1 (.node 547956 1 (.node 547946 1 .leaf .leaf) (.node 547967 2 .leaf .leaf)) (.node 549086 7 (.node 548529 1 .leaf .leaf) (.node 549096 3 .leaf .leaf))))) (.node 549286 1 (.node 549196 1 (.node 549156 1 (.node 549136 1 (.node 549126 1 (.node 549116 1 .leaf .leaf) .leaf) (.node 549146 1 .leaf .leaf)) (.node 549176 1 (.node 549166 1 .leaf .leaf) (.node 549186 1 .leaf .leaf))) (.node 549246 1 (.node 549226 1 (.node 549216 1 (.node 549206 1 .leaf .leaf) .leaf) (.node 549236 1 .leaf .leaf)) (.node 549266 1 (.node 549256 1 .leaf .leaf) (.node 549276 1 .leaf .leaf)))) (.node 549646 7 (.node 549336 1 (.node 549316 1 (.node 549306 1 (.node 549296 1 .leaf .leaf) .leaf) (.node 549326 1 .leaf .leaf)) (.node 549356 1 (.node 549346 1 .leaf .leaf) (.node 549357 1 .leaf .leaf))) (.node 549686 1 (.node 549666 1 (.node 549656 1 .leaf .leaf) (.node 549676 1 .leaf .leaf)) (.node 549706 1 (.node 549696 1 .leaf .leaf) (.node 549716 1 .leaf .leaf)))))) (.node 550057 1 (.node 549906 1 (.node 549816 1 (.node 549776 1 (.node 549756 1 (.node 549746 1 (.node 549736 1 .leaf .leaf) .leaf) (.node 549766 1 .leaf .leaf)) (.node 549796 1 (.node 549786 1 .leaf .leaf) (.node 549806 1 .leaf .leaf))) (.node 549866 1 (.node 549846 1 (.node 549836 1 (.node 549826 1 .leaf .leaf) .leaf) (.node 549856 1 .leaf .leaf)) (.node 549886 1 (.node 549876 1 .leaf .leaf) (.node 549896 1 .leaf .leaf)))) (.node 549977 1 (.node 549937 3 (.node 549927 17 (.node 549917 1 (.node 549916 1 .leaf .leaf) .leaf) (.node 549929 4 .leaf .leaf)) (.node 549957 1 (.node 549947 1 .leaf .leaf) (.node 549967 1 .leaf .leaf))) (.node 550017 1 (.node 549997 1 (.node 549987 1 .leaf .leaf) (.node 550007 1 .leaf .leaf)) (.node 550037 1 (.node 550027 1 .leaf .leaf) (.node 550047 1 .leaf .leaf))))) (.node 550497 1 (.node 550147 1 (.node 550107 1 (.node 550087 1 (.node 550077 1 (.node 550067 1 .leaf .leaf) .leaf) (.node 550097 1 .leaf .leaf)) (.node 550127 1 (.node 550117 1 .leaf .leaf) (.node 550137 1 .leaf .leaf))) (.node 550196 1 (.node 550177 1 (.node 550167 1 (.node 550157 1 .leaf .leaf) .leaf) (.node 550187 1 .leaf .leaf)) (.node 550487 4 (.node 550197 1 .leaf .leaf) (.node 550489 2 .leaf .leaf)))) (.node 550587 1 (.node 550547 1 (.node 550527 1 (.node 550517 1 (.node 550507 1 .leaf .leaf) .leaf) (.node 550537 1 .leaf .leaf)) (.node 550567 1 (.node 550557 1 .leaf .leaf) (.node 550577 1 .leaf .leaf))) (.node 550627 1 (.node 550607 1 (.node 550597 1 .leaf .leaf) (.node 550617 1 .leaf .leaf)) (.node 550647 1 (.node 550637 1 .leaf .leaf) (.node 550657 1 .leaf .leaf))))))) (.node 552446 3 (.node 551006 1 (.node 550836 1 (.node 550756 1 (.node 550717 1 (.node 550697 1 (.node 550687 1 (.node 550677 1 .leaf .leaf) .leaf) (.node 550707 1 .leaf .leaf)) (.node 550737 1 (.node 550727 1 .leaf .leaf) (.node 550747 1 .leaf .leaf))) (.node 550796 1 (.node 550776 20 (.node 550766 8 (.node 550757 1 .leaf .leaf) .leaf) (.node 550786 1 .leaf .leaf)) (.node 550816 1 (.node 550806 1 .leaf .leaf) (.node 550826 1 .leaf .leaf)))) (.node 550926 1 (.node 550886 1 (.node 550866 1 (.node 550856 1 (.node 550846 1 .leaf .leaf) .leaf) (.node 550876 1 .leaf .leaf)) (.node 550906 1 (.node 550896 1 .leaf .leaf) (.node 550916 1 .leaf .leaf))) (.node 550966 1 (.node 550946 1 (.node 550936 1 .leaf .leaf) (.node 550956 1 .leaf .leaf)) (.node 550986 1 (.node 550976 1 .leaf .leaf) (.node 550996 1 .leaf .leaf))))) (.node 551456 1 (.node 551366 1 (.node 551326 5 (.node 551036 1 (.node 551026 1 (.node 551016 1 .leaf .leaf) .leaf) (.node 551037 1 .leaf .leaf)) (.node 551346 1 (.node 551336 2 .leaf .leaf) (.node 551356 1 .leaf .leaf))) (.node 551416 1 (.node 551396 1 (.node 551386 1 (.node 551376 1 .leaf .leaf) .leaf) (.node 551406 1 .leaf .leaf)) (.node 551436 1 (.node 551426 1 .leaf .leaf) (.node 551446 1 .leaf .leaf)))) (.node 551546 1 (.node 551506 1 (.node 551486 1 (.node 551476 1 (.node 551466 1 .leaf .leaf) .leaf) (.node 551496 1 .leaf .leaf)) (.node 551526 1 (.node 551516 1 .leaf .leaf) (.node 551536 1 .leaf .leaf))) (.node 551586 1 (.node 551566 1 (.node 551556 1 .leaf .leaf) (.node 551576 1 .leaf .leaf)) (.node 551597 1 (.node 551596 1 .leaf .leaf) (.node 551886 15 .leaf .leaf)))))) (.node 552787 1 (.node 552626 1 (.node 552536 1 (.node 552496 1 (.node 552476 1 (.node 552466 1 (.node 552456 1 .leaf .leaf) .leaf) (.node 552486 1 .leaf .leaf)) (.node 552516 1 (.node 552506 1 .leaf .leaf) (.node 552526 1 .leaf .leaf))) (.node 552586 1 (.node 552566 1 (.node 552556 1 (.node 552546 1 .leaf .leaf) .leaf) (.node 552576 1 .leaf .leaf)) (.node 552606 1 (.node 552596 1 .leaf .leaf) (.node 552616 1 .leaf .leaf)))) (.node 552716 1 (.node 552676 1 (.node 552656 1 (.node 552646 1 (.node 552636 1 .leaf .leaf) .leaf) (.node 552666 1 .leaf .leaf)) (.node 552696 1 (.node 552686 1 .leaf .leaf) (.node 552706 1 .leaf .leaf))) (.node 552747 1 (.node 552727 3 (.node 552717 1 .leaf .leaf) (.node 552737 1 .leaf .leaf)) (.node 552767 1 (.node 552757 1 .leaf .leaf) (.node 552777 1 .leaf .leaf))))) (.node 552967 1 (.node 552877 1 (.node 552837 1 (.node 552817 1 (.node 552807 1 (.node 552797 1 .leaf .leaf) .leaf) (.node 552827 1 .leaf .leaf)) (.node 552857 1 (.node 552847 1 .leaf .leaf) (.node 552867 1 .leaf .leaf))) (.node 552927 1 (.node 552907 1 (.node 552897 1 (.node 552887 1 .leaf .leaf) .leaf) (.node 552917 1 .leaf .leaf)) (.node 552947 1 (.node 552937 1 .leaf .leaf) (.node 552957 1 .leaf .leaf)))) (.node 553317 1 (.node 553287 2 (.node 552996 1 (.node 552987 1 (.node 552977 1 .leaf .leaf) .leaf) (.node 552997 1 .leaf .leaf)) (.node 553297 1 (.node 553289 1 .leaf .leaf) (.node 553307 1 .leaf .leaf))) (.node 553357 1 (.node 553337 1 (.node 553327 1 .leaf .leaf) (.node 553347 1 .leaf .leaf)) (.node 553377 1 (.node 553367 1 .leaf .leaf) (.node 553387 1 .leaf .leaf)))))))))
private def tnaf2W3Tree_R_L_R_L : RankBst := (.node 559416 1 (.node 556396 1 (.node 555446 1 (.node 553736 1 (.node 553566 5 (.node 553487 1 (.node 553447 1 (.node 553427 1 (.node 553417 1 (.node 553407 1 .leaf .leaf) .leaf) (.node 553437 1 .leaf .leaf)) (.node 553467 1 (.node 553457 1 .leaf .leaf) (.node 553477 1 .leaf .leaf))) (.node 553537 1 (.node 553517 1 (.node 553507 1 (.node 553497 1 .leaf .leaf) .leaf) (.node 553527 1 .leaf .leaf)) (.node 553556 1 (.node 553547 1 .leaf .leaf) (.node 553557 1 .leaf .leaf)))) (.node 553656 1 (.node 553616 1 (.node 553596 1 (.node 553586 1 (.node 553576 2 .leaf .leaf) .leaf) (.node 553606 1 .leaf .leaf)) (.node 553636 1 (.node 553626 1 .leaf .leaf) (.node 553646 1 .leaf .leaf))) (.node 553696 1 (.node 553676 1 (.node 553666 1 .leaf .leaf) (.node 553686 1 .leaf .leaf)) (.node 553716 1 (.node 553706 1 .leaf .leaf) (.node 553726 1 .leaf .leaf))))) (.node 555276 1 (.node 553826 1 (.node 553786 1 (.node 553766 1 (.node 553756 1 (.node 553746 1 .leaf .leaf) .leaf) (.node 553776 1 .leaf .leaf)) (.node 553806 1 (.node 553796 1 .leaf .leaf) (.node 553816 1 .leaf .leaf))) (.node 554686 3 (.node 554126 2 (.node 553837 1 (.node 553836 1 .leaf .leaf) .leaf) (.node 554136 1 .leaf .leaf)) (.node 555256 1 (.node 555246 3 .leaf .leaf) (.node 555266 1 .leaf .leaf)))) (.node 555366 1 (.node 555326 1 (.node 555306 1 (.node 555296 1 (.node 555286 1 .leaf .leaf) .leaf) (.node 555316 1 .leaf .leaf)) (.node 555346 1 (.node 555336 1 .leaf .leaf) (.node 555356 1 .leaf .leaf))) (.node 555406 1 (.node 555386 1 (.node 555376 1 .leaf .leaf) (.node 555396 1 .leaf .leaf)) (.node 555426 1 (.node 555416 1 .leaf .leaf) (.node 555436 1 .leaf .leaf)))))) (.node 555787 1 (.node 555617 1 (.node 555527 1 (.node 555496 1 (.node 555476 1 (.node 555466 1 (.node 555456 1 .leaf .leaf) .leaf) (.node 555486 1 .leaf .leaf)) (.node 555516 1 (.node 555506 1 .leaf .leaf) (.node 555517 1 .leaf .leaf))) (.node 555577 1 (.node 555557 1 (.node 555547 1 (.node 555537 1 .leaf .leaf) .leaf) (.node 555567 1 .leaf .leaf)) (.node 555597 1 (.node 555587 1 .leaf .leaf) (.node 555607 1 .leaf .leaf)))) (.node 555707 1 (.node 555667 1 (.node 555647 1 (.node 555637 1 (.node 555627 1 .leaf .leaf) .leaf) (.node 555657 1 .leaf .leaf)) (.node 555687 1 (.node 555677 1 .leaf .leaf) (.node 555697 1 .leaf .leaf))) (.node 555747 1 (.node 555727 1 (.node 555717 1 .leaf .leaf) (.node 555737 1 .leaf .leaf)) (.node 555767 1 (.node 555757 1 .leaf .leaf) (.node 555777 1 .leaf .leaf))))) (.node 556237 1 (.node 556147 1 (.node 556107 1 (.node 556087 1 (.node 555797 1 (.node 555796 1 .leaf .leaf) .leaf) (.node 556097 1 .leaf .leaf)) (.node 556127 1 (.node 556117 1 .leaf .leaf) (.node 556137 1 .leaf .leaf))) (.node 556197 1 (.node 556177 1 (.node 556167 1 (.node 556157 1 .leaf .leaf) .leaf) (.node 556187 1 .leaf .leaf)) (.node 556217 1 (.node 556207 1 .leaf .leaf) (.node 556227 1 .leaf .leaf)))) (.node 556327 1 (.node 556287 1 (.node 556267 1 (.node 556257 1 (.node 556247 1 .leaf .leaf) .leaf) (.node 556277 1 .leaf .leaf)) (.node 556307 1 (.node 556297 1 .leaf .leaf) (.node 556317 1 .leaf .leaf))) (.node 556357 1 (.node 556347 1 (.node 556337 1 .leaf .leaf) (.node 556356 1 .leaf .leaf)) (.node 556376 1 (.node 556366 1 .leaf .leaf) (.node 556386 1 .leaf .leaf))))))) (.node 558457 1 (.node 558116 1 (.node 556576 1 (.node 556486 1 (.node 556446 1 (.node 556426 1 (.node 556416 1 (.node 556406 1 .leaf .leaf) .leaf) (.node 556436 1 .leaf .leaf)) (.node 556466 1 (.node 556456 1 .leaf .leaf) (.node 556476 1 .leaf .leaf))) (.node 556536 1 (.node 556516 1 (.node 556506 1 (.node 556496 1 .leaf .leaf) .leaf) (.node 556526 1 .leaf .leaf)) (.node 556556 1 (.node 556546 1 .leaf .leaf) (.node 556566 1 .leaf .leaf)))) (.node 557486 3 (.node 556626 1 (.node 556606 1 (.node 556596 1 (.node 556586 1 .leaf .leaf) .leaf) (.node 556616 1 .leaf .leaf)) (.node 556637 1 (.node 556636 1 .leaf .leaf) (.node 556926 2 .leaf .leaf))) (.node 558076 1 (.node 558056 1 (.node 558046 2 .leaf .leaf) (.node 558066 1 .leaf .leaf)) (.node 558096 1 (.node 558086 1 .leaf .leaf) (.node 558106 1 .leaf .leaf))))) (.node 558296 1 (.node 558206 1 (.node 558166 1 (.node 558146 1 (.node 558136 1 (.node 558126 1 .leaf .leaf) .leaf) (.node 558156 1 .leaf .leaf)) (.node 558186 1 (.node 558176 1 .leaf .leaf) (.node 558196 1 .leaf .leaf))) (.node 558256 1 (.node 558236 1 (.node 558226 1 (.node 558216 1 .leaf .leaf) .leaf) (.node 558246 1 .leaf .leaf)) (.node 558276 1 (.node 558266 1 .leaf .leaf) (.node 558286 1 .leaf .leaf)))) (.node 558377 1 (.node 558337 1 (.node 558317 1 (.node 558316 1 (.node 558306 1 .leaf .leaf) .leaf) (.node 558327 1 .leaf .leaf)) (.node 558357 1 (.node 558347 1 .leaf .leaf) (.node 558367 1 .leaf .leaf))) (.node 558417 1 (.node 558397 1 (.node 558387 1 .leaf .leaf) (.node 558407 1 .leaf .leaf)) (.node 558437 1 (.node 558427 1 .leaf .leaf) (.node 558447 1 .leaf .leaf)))))) (.node 559077 1 (.node 558907 1 (.node 558547 1 (.node 558507 1 (.node 558487 1 (.node 558477 1 (.node 558467 1 .leaf .leaf) .leaf) (.node 558497 1 .leaf .leaf)) (.node 558527 1 (.node 558517 1 .leaf .leaf) (.node 558537 1 .leaf .leaf))) (.node 558596 1 (.node 558577 1 (.node 558567 1 (.node 558557 1 .leaf .leaf) .leaf) (.node 558587 1 .leaf .leaf)) (.node 558887 1 (.node 558597 1 .leaf .leaf) (.node 558897 1 .leaf .leaf)))) (.node 558997 1 (.node 558957 1 (.node 558937 1 (.node 558927 1 (.node 558917 1 .leaf .leaf) .leaf) (.node 558947 1 .leaf .leaf)) (.node 558977 1 (.node 558967 1 .leaf .leaf) (.node 558987 1 .leaf .leaf))) (.node 559037 1 (.node 559017 1 (.node 559007 1 .leaf .leaf) (.node 559027 1 .leaf .leaf)) (.node 559057 1 (.node 559047 1 .leaf .leaf) (.node 559067 1 .leaf .leaf))))) (.node 559246 1 (.node 559157 1 (.node 559127 1 (.node 559107 1 (.node 559097 1 (.node 559087 1 .leaf .leaf) .leaf) (.node 559117 1 .leaf .leaf)) (.node 559147 1 (.node 559137 1 .leaf .leaf) (.node 559156 1 .leaf .leaf))) (.node 559206 1 (.node 559186 1 (.node 559176 1 (.node 559166 1 .leaf .leaf) .leaf) (.node 559196 1 .leaf .leaf)) (.node 559226 1 (.node 559216 1 .leaf .leaf) (.node 559236 1 .leaf .leaf)))) (.node 559336 1 (.node 559296 1 (.node 559276 1 (.node 559266 1 (.node 559256 1 .leaf .leaf) .leaf) (.node 559286 1 .leaf .leaf)) (.node 559316 1 (.node 559306 1 .leaf .leaf) (.node 559326 1 .leaf .leaf))) (.node 559376 1 (.node 559356 1 (.node 559346 1 .leaf .leaf) (.node 559366 1 .leaf .leaf)) (.node 559396 1 (.node 559386 1 .leaf .leaf) (.node 559406 1 .leaf .leaf)))))))) (.node 563806 1 (.node 561747 1 (.node 561127 1 (.node 560966 1 (.node 560876 1 (.node 560286 3 (.node 559437 1 (.node 559436 1 (.node 559426 1 .leaf .leaf) .leaf) (.node 559726 2 .leaf .leaf)) (.node 560856 1 (.node 560846 2 .leaf .leaf) (.node 560866 1 .leaf .leaf))) (.node 560926 1 (.node 560906 1 (.node 560896 1 (.node 560886 1 .leaf .leaf) .leaf) (.node 560916 1 .leaf .leaf)) (.node 560946 1 (.node 560936 1 .leaf .leaf) (.node 560956 1 .leaf .leaf)))) (.node 561056 1 (.node 561016 1 (.node 560996 1 (.node 560986 1 (.node 560976 1 .leaf .leaf) .leaf) (.node 561006 1 .leaf .leaf)) (.node 561036 1 (.node 561026 1 .leaf .leaf) (.node 561046 1 .leaf .leaf))) (.node 561096 1 (.node 561076 1 (.node 561066 1 .leaf .leaf) (.node 561086 1 .leaf .leaf)) (.node 561116 1 (.node 561106 1 .leaf .leaf) (.node 561117 1 .leaf .leaf))))) (.node 561307 1 (.node 561217 1 (.node 561177 1 (.node 561157 1 (.node 561147 1 (.node 561137 1 .leaf .leaf) .leaf) (.node 561167 1 .leaf .leaf)) (.node 561197 1 (.node 561187 1 .leaf .leaf) (.node 561207 1 .leaf .leaf))) (.node 561267 1 (.node 561247 1 (.node 561237 1 (.node 561227 1 .leaf .leaf) .leaf) (.node 561257 1 .leaf .leaf)) (.node 561287 1 (.node 561277 1 .leaf .leaf) (.node 561297 1 .leaf .leaf)))) (.node 561396 1 (.node 561357 1 (.node 561337 1 (.node 561327 1 (.node 561317 1 .leaf .leaf) .leaf) (.node 561347 1 .leaf .leaf)) (.node 561377 1 (.node 561367 1 .leaf .leaf) (.node 561387 1 .leaf .leaf))) (.node 561707 1 (.node 561687 1 (.node 561397 1 .leaf .leaf) (.node 561697 1 .leaf .leaf)) (.node 561727 1 (.node 561717 1 .leaf .leaf) (.node 561737 1 .leaf .leaf)))))) (.node 562086 1 (.node 561927 1 (.node 561837 1 (.node 561797 1 (.node 561777 1 (.node 561767 1 (.node 561757 1 .leaf .leaf) .leaf) (.node 561787 1 .leaf .leaf)) (.node 561817 1 (.node 561807 1 .leaf .leaf) (.node 561827 1 .leaf .leaf))) (.node 561887 1 (.node 561867 1 (.node 561857 1 (.node 561847 1 .leaf .leaf) .leaf) (.node 561877 1 .leaf .leaf)) (.node 561907 1 (.node 561897 1 .leaf .leaf) (.node 561917 1 .leaf .leaf)))) (.node 562006 1 (.node 561966 1 (.node 561956 1 (.node 561947 1 (.node 561937 1 .leaf .leaf) .leaf) (.node 561957 1 .leaf .leaf)) (.node 561986 1 (.node 561976 1 .leaf .leaf) (.node 561996 1 .leaf .leaf))) (.node 562046 1 (.node 562026 1 (.node 562016 1 .leaf .leaf) (.node 562036 1 .leaf .leaf)) (.node 562066 1 (.node 562056 1 .leaf .leaf) (.node 562076 1 .leaf .leaf))))) (.node 563086 3 (.node 562176 1 (.node 562136 1 (.node 562116 1 (.node 562106 1 (.node 562096 1 .leaf .leaf) .leaf) (.node 562126 1 .leaf .leaf)) (.node 562156 1 (.node 562146 1 .leaf .leaf) (.node 562166 1 .leaf .leaf))) (.node 562226 1 (.node 562206 1 (.node 562196 1 (.node 562186 1 .leaf .leaf) .leaf) (.node 562216 1 .leaf .leaf)) (.node 562237 1 (.node 562236 1 .leaf .leaf) (.node 562526 2 .leaf .leaf)))) (.node 563726 1 (.node 563686 1 (.node 563666 1 (.node 563656 1 (.node 563646 2 .leaf .leaf) .leaf) (.node 563676 1 .leaf .leaf)) (.node 563706 1 (.node 563696 1 .leaf .leaf) (.node 563716 1 .leaf .leaf))) (.node 563766 1 (.node 563746 1 (.node 563736 1 .leaf .leaf) (.node 563756 1 .leaf .leaf)) (.node 563786 1 (.node 563776 1 .leaf .leaf) (.node 563796 1 .leaf .leaf))))))) (.node 564757 1 (.node 564147 1 (.node 563977 1 (.node 563896 1 (.node 563856 1 (.node 563836 1 (.node 563826 1 (.node 563816 1 .leaf .leaf) .leaf) (.node 563846 1 .leaf .leaf)) (.node 563876 1 (.node 563866 1 .leaf .leaf) (.node 563886 1 .leaf .leaf))) (.node 563937 1 (.node 563917 1 (.node 563916 1 (.node 563906 1 .leaf .leaf) .leaf) (.node 563927 1 .leaf .leaf)) (.node 563957 1 (.node 563947 1 .leaf .leaf) (.node 563967 1 .leaf .leaf)))) (.node 564067 1 (.node 564027 1 (.node 564007 1 (.node 563997 1 (.node 563987 1 .leaf .leaf) .leaf) (.node 564017 1 .leaf .leaf)) (.node 564047 1 (.node 564037 1 .leaf .leaf) (.node 564057 1 .leaf .leaf))) (.node 564107 1 (.node 564087 1 (.node 564077 1 .leaf .leaf) (.node 564097 1 .leaf .leaf)) (.node 564127 1 (.node 564117 1 .leaf .leaf) (.node 564137 1 .leaf .leaf))))) (.node 564597 1 (.node 564507 1 (.node 564196 1 (.node 564177 1 (.node 564167 1 (.node 564157 1 .leaf .leaf) .leaf) (.node 564187 1 .leaf .leaf)) (.node 564487 1 (.node 564197 1 .leaf .leaf) (.node 564497 1 .leaf .leaf))) (.node 564557 1 (.node 564537 1 (.node 564527 1 (.node 564517 1 .leaf .leaf) .leaf) (.node 564547 1 .leaf .leaf)) (.node 564577 1 (.node 564567 1 .leaf .leaf) (.node 564587 1 .leaf .leaf)))) (.node 564687 1 (.node 564647 1 (.node 564627 1 (.node 564617 1 (.node 564607 1 .leaf .leaf) .leaf) (.node 564637 1 .leaf .leaf)) (.node 564667 1 (.node 564657 1 .leaf .leaf) (.node 564677 1 .leaf .leaf))) (.node 564727 1 (.node 564707 1 (.node 564697 1 .leaf .leaf) (.node 564717 1 .leaf .leaf)) (.node 564747 1 (.node 564737 1 .leaf .leaf) (.node 564756 1 .leaf .leaf)))))) (.node 566476 1 (.node 564936 1 (.node 564846 1 (.node 564806 1 (.node 564786 1 (.node 564776 1 (.node 564766 1 .leaf .leaf) .leaf) (.node 564796 1 .leaf .leaf)) (.node 564826 1 (.node 564816 1 .leaf .leaf) (.node 564836 1 .leaf .leaf))) (.node 564896 1 (.node 564876 1 (.node 564866 1 (.node 564856 1 .leaf .leaf) .leaf) (.node 564886 1 .leaf .leaf)) (.node 564916 1 (.node 564906 1 .leaf .leaf) (.node 564926 1 .leaf .leaf)))) (.node 565026 1 (.node 564986 1 (.node 564966 1 (.node 564956 1 (.node 564946 1 .leaf .leaf) .leaf) (.node 564976 1 .leaf .leaf)) (.node 565006 1 (.node 564996 1 .leaf .leaf) (.node 565016 1 .leaf .leaf))) (.node 565886 3 (.node 565037 1 (.node 565036 1 .leaf .leaf) (.node 565326 2 .leaf .leaf)) (.node 566456 1 (.node 566446 2 .leaf .leaf) (.node 566466 1 .leaf .leaf))))) (.node 566656 1 (.node 566566 1 (.node 566526 1 (.node 566506 1 (.node 566496 1 (.node 566486 1 .leaf .leaf) .leaf) (.node 566516 1 .leaf .leaf)) (.node 566546 1 (.node 566536 1 .leaf .leaf) (.node 566556 1 .leaf .leaf))) (.node 566616 1 (.node 566596 1 (.node 566586 1 (.node 566576 1 .leaf .leaf) .leaf) (.node 566606 1 .leaf .leaf)) (.node 566636 1 (.node 566626 1 .leaf .leaf) (.node 566646 1 .leaf .leaf)))) (.node 566737 1 (.node 566706 1 (.node 566686 1 (.node 566676 1 (.node 566666 1 .leaf .leaf) .leaf) (.node 566696 1 .leaf .leaf)) (.node 566717 1 (.node 566716 1 .leaf .leaf) (.node 566727 1 .leaf .leaf))) (.node 566777 1 (.node 566757 1 (.node 566747 1 .leaf .leaf) (.node 566767 1 .leaf .leaf)) (.node 566797 1 (.node 566787 1 .leaf .leaf) (.node 566807 1 .leaf .leaf)))))))))
private def tnaf2W3Tree_R_L_R_R : RankBst := (.node 573127 1 (.node 570107 1 (.node 567776 1 (.node 567437 1 (.node 566996 1 (.node 566907 1 (.node 566867 1 (.node 566847 1 (.node 566837 1 (.node 566827 1 .leaf .leaf) .leaf) (.node 566857 1 .leaf .leaf)) (.node 566887 1 (.node 566877 1 .leaf .leaf) (.node 566897 1 .leaf .leaf))) (.node 566957 1 (.node 566937 1 (.node 566927 1 (.node 566917 1 .leaf .leaf) .leaf) (.node 566947 1 .leaf .leaf)) (.node 566977 1 (.node 566967 1 .leaf .leaf) (.node 566987 1 .leaf .leaf)))) (.node 567357 1 (.node 567317 1 (.node 567297 1 (.node 567287 1 (.node 566997 1 .leaf .leaf) .leaf) (.node 567307 1 .leaf .leaf)) (.node 567337 1 (.node 567327 1 .leaf .leaf) (.node 567347 1 .leaf .leaf))) (.node 567397 1 (.node 567377 1 (.node 567367 1 .leaf .leaf) (.node 567387 1 .leaf .leaf)) (.node 567417 1 (.node 567407 1 .leaf .leaf) (.node 567427 1 .leaf .leaf))))) (.node 567606 1 (.node 567527 1 (.node 567487 1 (.node 567467 1 (.node 567457 1 (.node 567447 1 .leaf .leaf) .leaf) (.node 567477 1 .leaf .leaf)) (.node 567507 1 (.node 567497 1 .leaf .leaf) (.node 567517 1 .leaf .leaf))) (.node 567566 1 (.node 567556 1 (.node 567547 1 (.node 567537 1 .leaf .leaf) .leaf) (.node 567557 1 .leaf .leaf)) (.node 567586 1 (.node 567576 1 .leaf .leaf) (.node 567596 1 .leaf .leaf)))) (.node 567696 1 (.node 567656 1 (.node 567636 1 (.node 567626 1 (.node 567616 1 .leaf .leaf) .leaf) (.node 567646 1 .leaf .leaf)) (.node 567676 1 (.node 567666 1 .leaf .leaf) (.node 567686 1 .leaf .leaf))) (.node 567736 1 (.node 567716 1 (.node 567706 1 .leaf .leaf) (.node 567726 1 .leaf .leaf)) (.node 567756 1 (.node 567746 1 .leaf .leaf) (.node 567766 1 .leaf .leaf)))))) (.node 569496 1 (.node 569326 1 (.node 568686 3 (.node 567826 1 (.node 567806 1 (.node 567796 1 (.node 567786 1 .leaf .leaf) .leaf) (.node 567816 1 .leaf .leaf)) (.node 567837 1 (.node 567836 1 .leaf .leaf) (.node 568126 2 .leaf .leaf))) (.node 569286 1 (.node 569266 1 (.node 569256 1 (.node 569246 2 .leaf .leaf) .leaf) (.node 569276 1 .leaf .leaf)) (.node 569306 1 (.node 569296 1 .leaf .leaf) (.node 569316 1 .leaf .leaf)))) (.node 569416 1 (.node 569376 1 (.node 569356 1 (.node 569346 1 (.node 569336 1 .leaf .leaf) .leaf) (.node 569366 1 .leaf .leaf)) (.node 569396 1 (.node 569386 1 .leaf .leaf) (.node 569406 1 .leaf .leaf))) (.node 569456 1 (.node 569436 1 (.node 569426 1 .leaf .leaf) (.node 569446 1 .leaf .leaf)) (.node 569476 1 (.node 569466 1 .leaf .leaf) (.node 569486 1 .leaf .leaf))))) (.node 569667 1 (.node 569577 1 (.node 569537 1 (.node 569517 1 (.node 569516 1 (.node 569506 1 .leaf .leaf) .leaf) (.node 569527 1 .leaf .leaf)) (.node 569557 1 (.node 569547 1 .leaf .leaf) (.node 569567 1 .leaf .leaf))) (.node 569627 1 (.node 569607 1 (.node 569597 1 (.node 569587 1 .leaf .leaf) .leaf) (.node 569617 1 .leaf .leaf)) (.node 569647 1 (.node 569637 1 .leaf .leaf) (.node 569657 1 .leaf .leaf)))) (.node 569757 1 (.node 569717 1 (.node 569697 1 (.node 569687 1 (.node 569677 1 .leaf .leaf) .leaf) (.node 569707 1 .leaf .leaf)) (.node 569737 1 (.node 569727 1 .leaf .leaf) (.node 569747 1 .leaf .leaf))) (.node 569796 1 (.node 569777 1 (.node 569767 1 .leaf .leaf) (.node 569787 1 .leaf .leaf)) (.node 570087 1 (.node 569797 1 .leaf .leaf) (.node 570097 1 .leaf .leaf))))))) (.node 572166 1 (.node 570446 1 (.node 570287 1 (.node 570197 1 (.node 570157 1 (.node 570137 1 (.node 570127 1 (.node 570117 1 .leaf .leaf) .leaf) (.node 570147 1 .leaf .leaf)) (.node 570177 1 (.node 570167 1 .leaf .leaf) (.node 570187 1 .leaf .leaf))) (.node 570247 1 (.node 570227 1 (.node 570217 1 (.node 570207 1 .leaf .leaf) .leaf) (.node 570237 1 .leaf .leaf)) (.node 570267 1 (.node 570257 1 .leaf .leaf) (.node 570277 1 .leaf .leaf)))) (.node 570366 1 (.node 570337 1 (.node 570317 1 (.node 570307 1 (.node 570297 1 .leaf .leaf) .leaf) (.node 570327 1 .leaf .leaf)) (.node 570356 1 (.node 570347 1 .leaf .leaf) (.node 570357 1 .leaf .leaf))) (.node 570406 1 (.node 570386 1 (.node 570376 1 .leaf .leaf) (.node 570396 1 .leaf .leaf)) (.node 570426 1 (.node 570416 1 .leaf .leaf) (.node 570436 1 .leaf .leaf))))) (.node 570626 1 (.node 570536 1 (.node 570496 1 (.node 570476 1 (.node 570466 1 (.node 570456 1 .leaf .leaf) .leaf) (.node 570486 1 .leaf .leaf)) (.node 570516 1 (.node 570506 1 .leaf .leaf) (.node 570526 1 .leaf .leaf))) (.node 570586 1 (.node 570566 1 (.node 570556 1 (.node 570546 1 .leaf .leaf) .leaf) (.node 570576 1 .leaf .leaf)) (.node 570606 1 (.node 570596 1 .leaf .leaf) (.node 570616 1 .leaf .leaf)))) (.node 572086 1 (.node 572046 2 (.node 570926 2 (.node 570637 1 (.node 570636 1 .leaf .leaf) .leaf) (.node 571486 3 .leaf .leaf)) (.node 572066 1 (.node 572056 1 .leaf .leaf) (.node 572076 1 .leaf .leaf))) (.node 572126 1 (.node 572106 1 (.node 572096 1 .leaf .leaf) (.node 572116 1 .leaf .leaf)) (.node 572146 1 (.node 572136 1 .leaf .leaf) (.node 572156 1 .leaf .leaf)))))) (.node 572507 1 (.node 572337 1 (.node 572256 1 (.node 572216 1 (.node 572196 1 (.node 572186 1 (.node 572176 1 .leaf .leaf) .leaf) (.node 572206 1 .leaf .leaf)) (.node 572236 1 (.node 572226 1 .leaf .leaf) (.node 572246 1 .leaf .leaf))) (.node 572306 1 (.node 572286 1 (.node 572276 1 (.node 572266 1 .leaf .leaf) .leaf) (.node 572296 1 .leaf .leaf)) (.node 572317 1 (.node 572316 1 .leaf .leaf) (.node 572327 1 .leaf .leaf)))) (.node 572427 1 (.node 572387 1 (.node 572367 1 (.node 572357 1 (.node 572347 1 .leaf .leaf) .leaf) (.node 572377 1 .leaf .leaf)) (.node 572407 1 (.node 572397 1 .leaf .leaf) (.node 572417 1 .leaf .leaf))) (.node 572467 1 (.node 572447 1 (.node 572437 1 .leaf .leaf) (.node 572457 1 .leaf .leaf)) (.node 572487 1 (.node 572477 1 .leaf .leaf) (.node 572497 1 .leaf .leaf))))) (.node 572957 1 (.node 572596 1 (.node 572557 1 (.node 572537 1 (.node 572527 1 (.node 572517 1 .leaf .leaf) .leaf) (.node 572547 1 .leaf .leaf)) (.node 572577 1 (.node 572567 1 .leaf .leaf) (.node 572587 1 .leaf .leaf))) (.node 572917 1 (.node 572897 1 (.node 572887 1 (.node 572597 1 .leaf .leaf) .leaf) (.node 572907 1 .leaf .leaf)) (.node 572937 1 (.node 572927 1 .leaf .leaf) (.node 572947 1 .leaf .leaf)))) (.node 573047 1 (.node 573007 1 (.node 572987 1 (.node 572977 1 (.node 572967 1 .leaf .leaf) .leaf) (.node 572997 1 .leaf .leaf)) (.node 573027 1 (.node 573017 1 .leaf .leaf) (.node 573037 1 .leaf .leaf))) (.node 573087 1 (.node 573067 1 (.node 573057 1 .leaf .leaf) (.node 573077 1 .leaf .leaf)) (.node 573107 1 (.node 573097 1 .leaf .leaf) (.node 573117 1 .leaf .leaf)))))))) (.node 576136 1 (.node 575177 1 (.node 574286 3 (.node 573296 1 (.node 573206 1 (.node 573166 1 (.node 573156 1 (.node 573147 1 (.node 573137 1 .leaf .leaf) .leaf) (.node 573157 1 .leaf .leaf)) (.node 573186 1 (.node 573176 1 .leaf .leaf) (.node 573196 1 .leaf .leaf))) (.node 573256 1 (.node 573236 1 (.node 573226 1 (.node 573216 1 .leaf .leaf) .leaf) (.node 573246 1 .leaf .leaf)) (.node 573276 1 (.node 573266 1 .leaf .leaf) (.node 573286 1 .leaf .leaf)))) (.node 573386 1 (.node 573346 1 (.node 573326 1 (.node 573316 1 (.node 573306 1 .leaf .leaf) .leaf) (.node 573336 1 .leaf .leaf)) (.node 573366 1 (.node 573356 1 .leaf .leaf) (.node 573376 1 .leaf .leaf))) (.node 573426 1 (.node 573406 1 (.node 573396 1 .leaf .leaf) (.node 573416 1 .leaf .leaf)) (.node 573437 1 (.node 573436 1 .leaf .leaf) (.node 573726 2 .leaf .leaf))))) (.node 575016 1 (.node 574926 1 (.node 574886 1 (.node 574866 1 (.node 574856 1 (.node 574846 2 .leaf .leaf) .leaf) (.node 574876 1 .leaf .leaf)) (.node 574906 1 (.node 574896 1 .leaf .leaf) (.node 574916 1 .leaf .leaf))) (.node 574976 1 (.node 574956 1 (.node 574946 1 (.node 574936 1 .leaf .leaf) .leaf) (.node 574966 1 .leaf .leaf)) (.node 574996 1 (.node 574986 1 .leaf .leaf) (.node 575006 1 .leaf .leaf)))) (.node 575106 1 (.node 575066 1 (.node 575046 1 (.node 575036 1 (.node 575026 1 .leaf .leaf) .leaf) (.node 575056 1 .leaf .leaf)) (.node 575086 1 (.node 575076 1 .leaf .leaf) (.node 575096 1 .leaf .leaf))) (.node 575137 1 (.node 575117 1 (.node 575116 1 .leaf .leaf) (.node 575127 1 .leaf .leaf)) (.node 575157 1 (.node 575147 1 .leaf .leaf) (.node 575167 1 .leaf .leaf)))))) (.node 575797 1 (.node 575357 1 (.node 575267 1 (.node 575227 1 (.node 575207 1 (.node 575197 1 (.node 575187 1 .leaf .leaf) .leaf) (.node 575217 1 .leaf .leaf)) (.node 575247 1 (.node 575237 1 .leaf .leaf) (.node 575257 1 .leaf .leaf))) (.node 575317 1 (.node 575297 1 (.node 575287 1 (.node 575277 1 .leaf .leaf) .leaf) (.node 575307 1 .leaf .leaf)) (.node 575337 1 (.node 575327 1 .leaf .leaf) (.node 575347 1 .leaf .leaf)))) (.node 575717 1 (.node 575397 1 (.node 575387 1 (.node 575377 1 (.node 575367 1 .leaf .leaf) .leaf) (.node 575396 1 .leaf .leaf)) (.node 575697 1 (.node 575687 1 .leaf .leaf) (.node 575707 1 .leaf .leaf))) (.node 575757 1 (.node 575737 1 (.node 575727 1 .leaf .leaf) (.node 575747 1 .leaf .leaf)) (.node 575777 1 (.node 575767 1 .leaf .leaf) (.node 575787 1 .leaf .leaf))))) (.node 575966 1 (.node 575887 1 (.node 575847 1 (.node 575827 1 (.node 575817 1 (.node 575807 1 .leaf .leaf) .leaf) (.node 575837 1 .leaf .leaf)) (.node 575867 1 (.node 575857 1 .leaf .leaf) (.node 575877 1 .leaf .leaf))) (.node 575937 1 (.node 575917 1 (.node 575907 1 (.node 575897 1 .leaf .leaf) .leaf) (.node 575927 1 .leaf .leaf)) (.node 575956 1 (.node 575947 1 .leaf .leaf) (.node 575957 1 .leaf .leaf)))) (.node 576056 1 (.node 576016 1 (.node 575996 1 (.node 575986 1 (.node 575976 1 .leaf .leaf) .leaf) (.node 576006 1 .leaf .leaf)) (.node 576036 1 (.node 576026 1 .leaf .leaf) (.node 576046 1 .leaf .leaf))) (.node 576096 1 (.node 576076 1 (.node 576066 1 .leaf .leaf) (.node 576086 1 .leaf .leaf)) (.node 576116 1 (.node 576106 1 .leaf .leaf) (.node 576126 1 .leaf .leaf))))))) (.node 578196 1 (.node 577856 1 (.node 577686 1 (.node 576226 1 (.node 576186 1 (.node 576166 1 (.node 576156 1 (.node 576146 1 .leaf .leaf) .leaf) (.node 576176 1 .leaf .leaf)) (.node 576206 1 (.node 576196 1 .leaf .leaf) (.node 576216 1 .leaf .leaf))) (.node 577646 2 (.node 576526 2 (.node 576237 1 (.node 576236 1 .leaf .leaf) .leaf) (.node 577086 3 .leaf .leaf)) (.node 577666 1 (.node 577656 1 .leaf .leaf) (.node 577676 1 .leaf .leaf)))) (.node 577776 1 (.node 577736 1 (.node 577716 1 (.node 577706 1 (.node 577696 1 .leaf .leaf) .leaf) (.node 577726 1 .leaf .leaf)) (.node 577756 1 (.node 577746 1 .leaf .leaf) (.node 577766 1 .leaf .leaf))) (.node 577816 1 (.node 577796 1 (.node 577786 1 .leaf .leaf) (.node 577806 1 .leaf .leaf)) (.node 577836 1 (.node 577826 1 .leaf .leaf) (.node 577846 1 .leaf .leaf))))) (.node 578027 1 (.node 577937 1 (.node 577906 1 (.node 577886 1 (.node 577876 1 (.node 577866 1 .leaf .leaf) .leaf) (.node 577896 1 .leaf .leaf)) (.node 577917 1 (.node 577916 1 .leaf .leaf) (.node 577927 1 .leaf .leaf))) (.node 577987 1 (.node 577967 1 (.node 577957 1 (.node 577947 1 .leaf .leaf) .leaf) (.node 577977 1 .leaf .leaf)) (.node 578007 1 (.node 577997 1 .leaf .leaf) (.node 578017 1 .leaf .leaf)))) (.node 578117 1 (.node 578077 1 (.node 578057 1 (.node 578047 1 (.node 578037 1 .leaf .leaf) .leaf) (.node 578067 1 .leaf .leaf)) (.node 578097 1 (.node 578087 1 .leaf .leaf) (.node 578107 1 .leaf .leaf))) (.node 578157 1 (.node 578137 1 (.node 578127 1 .leaf .leaf) (.node 578147 1 .leaf .leaf)) (.node 578177 1 (.node 578167 1 .leaf .leaf) (.node 578187 1 .leaf .leaf)))))) (.node 578806 1 (.node 578647 1 (.node 578557 1 (.node 578517 1 (.node 578497 1 (.node 578487 1 (.node 578197 1 .leaf .leaf) .leaf) (.node 578507 1 .leaf .leaf)) (.node 578537 1 (.node 578527 1 .leaf .leaf) (.node 578547 1 .leaf .leaf))) (.node 578607 1 (.node 578587 1 (.node 578577 1 (.node 578567 1 .leaf .leaf) .leaf) (.node 578597 1 .leaf .leaf)) (.node 578627 1 (.node 578617 1 .leaf .leaf) (.node 578637 1 .leaf .leaf)))) (.node 578737 1 (.node 578697 1 (.node 578677 1 (.node 578667 1 (.node 578657 1 .leaf .leaf) .leaf) (.node 578687 1 .leaf .leaf)) (.node 578717 1 (.node 578707 1 .leaf .leaf) (.node 578727 1 .leaf .leaf))) (.node 578766 1 (.node 578756 1 (.node 578747 1 .leaf .leaf) (.node 578757 1 .leaf .leaf)) (.node 578786 1 (.node 578776 1 .leaf .leaf) (.node 578796 1 .leaf .leaf))))) (.node 578976 1 (.node 578896 1 (.node 578856 1 (.node 578836 1 (.node 578826 1 (.node 578816 1 .leaf .leaf) .leaf) (.node 578846 1 .leaf .leaf)) (.node 578876 1 (.node 578866 1 .leaf .leaf) (.node 578886 1 .leaf .leaf))) (.node 578936 1 (.node 578916 1 (.node 578906 1 .leaf .leaf) (.node 578926 1 .leaf .leaf)) (.node 578956 1 (.node 578946 1 .leaf .leaf) (.node 578966 1 .leaf .leaf)))) (.node 579886 3 (.node 579026 1 (.node 579006 1 (.node 578996 1 (.node 578986 1 .leaf .leaf) .leaf) (.node 579016 1 .leaf .leaf)) (.node 579037 1 (.node 579036 1 .leaf .leaf) (.node 579326 2 .leaf .leaf))) (.node 580476 1 (.node 580456 1 (.node 580446 2 .leaf .leaf) (.node 580466 1 .leaf .leaf)) (.node 580496 1 (.node 580486 1 .leaf .leaf) (.node 580506 1 .leaf .leaf)))))))))
private def tnaf2W3Tree_R_L_L : RankBst := (.node 533836 1 tnaf2W3Tree_R_L_L_L tnaf2W3Tree_R_L_L_R)
private def tnaf2W3Tree_R_L_R : RankBst := (.node 566817 1 tnaf2W3Tree_R_L_R_L tnaf2W3Tree_R_L_R_R)
private def tnaf2W3Tree_R_R_L_L : RankBst := (.node 586547 1 (.node 583527 1 (.node 581477 1 (.node 580857 1 (.node 580696 1 (.node 580606 1 (.node 580566 1 (.node 580546 1 (.node 580536 1 (.node 580526 1 .leaf .leaf) .leaf) (.node 580556 1 .leaf .leaf)) (.node 580586 1 (.node 580576 1 .leaf .leaf) (.node 580596 1 .leaf .leaf))) (.node 580656 1 (.node 580636 1 (.node 580626 1 (.node 580616 1 .leaf .leaf) .leaf) (.node 580646 1 .leaf .leaf)) (.node 580676 1 (.node 580666 1 .leaf .leaf) (.node 580686 1 .leaf .leaf)))) (.node 580777 1 (.node 580737 1 (.node 580717 1 (.node 580716 1 (.node 580706 1 .leaf .leaf) .leaf) (.node 580727 1 .leaf .leaf)) (.node 580757 1 (.node 580747 1 .leaf .leaf) (.node 580767 1 .leaf .leaf))) (.node 580817 1 (.node 580797 1 (.node 580787 1 .leaf .leaf) (.node 580807 1 .leaf .leaf)) (.node 580837 1 (.node 580827 1 .leaf .leaf) (.node 580847 1 .leaf .leaf))))) (.node 581307 1 (.node 580947 1 (.node 580907 1 (.node 580887 1 (.node 580877 1 (.node 580867 1 .leaf .leaf) .leaf) (.node 580897 1 .leaf .leaf)) (.node 580927 1 (.node 580917 1 .leaf .leaf) (.node 580937 1 .leaf .leaf))) (.node 580996 1 (.node 580977 1 (.node 580967 1 (.node 580957 1 .leaf .leaf) .leaf) (.node 580987 1 .leaf .leaf)) (.node 581287 1 (.node 580997 1 .leaf .leaf) (.node 581297 1 .leaf .leaf)))) (.node 581397 1 (.node 581357 1 (.node 581337 1 (.node 581327 1 (.node 581317 1 .leaf .leaf) .leaf) (.node 581347 1 .leaf .leaf)) (.node 581377 1 (.node 581367 1 .leaf .leaf) (.node 581387 1 .leaf .leaf))) (.node 581437 1 (.node 581417 1 (.node 581407 1 .leaf .leaf) (.node 581427 1 .leaf .leaf)) (.node 581457 1 (.node 581447 1 .leaf .leaf) (.node 581467 1 .leaf .leaf)))))) (.node 581816 1 (.node 581646 1 (.node 581557 1 (.node 581527 1 (.node 581507 1 (.node 581497 1 (.node 581487 1 .leaf .leaf) .leaf) (.node 581517 1 .leaf .leaf)) (.node 581547 1 (.node 581537 1 .leaf .leaf) (.node 581556 1 .leaf .leaf))) (.node 581606 1 (.node 581586 1 (.node 581576 1 (.node 581566 1 .leaf .leaf) .leaf) (.node 581596 1 .leaf .leaf)) (.node 581626 1 (.node 581616 1 .leaf .leaf) (.node 581636 1 .leaf .leaf)))) (.node 581736 1 (.node 581696 1 (.node 581676 1 (.node 581666 1 (.node 581656 1 .leaf .leaf) .leaf) (.node 581686 1 .leaf .leaf)) (.node 581716 1 (.node 581706 1 .leaf .leaf) (.node 581726 1 .leaf .leaf))) (.node 581776 1 (.node 581756 1 (.node 581746 1 .leaf .leaf) (.node 581766 1 .leaf .leaf)) (.node 581796 1 (.node 581786 1 .leaf .leaf) (.node 581806 1 .leaf .leaf))))) (.node 583366 1 (.node 583276 1 (.node 582686 3 (.node 581837 1 (.node 581836 1 (.node 581826 1 .leaf .leaf) .leaf) (.node 582126 2 .leaf .leaf)) (.node 583256 1 (.node 583246 2 .leaf .leaf) (.node 583266 1 .leaf .leaf))) (.node 583326 1 (.node 583306 1 (.node 583296 1 (.node 583286 1 .leaf .leaf) .leaf) (.node 583316 1 .leaf .leaf)) (.node 583346 1 (.node 583336 1 .leaf .leaf) (.node 583356 1 .leaf .leaf)))) (.node 583456 1 (.node 583416 1 (.node 583396 1 (.node 583386 1 (.node 583376 1 .leaf .leaf) .leaf) (.node 583406 1 .leaf .leaf)) (.node 583436 1 (.node 583426 1 .leaf .leaf) (.node 583446 1 .leaf .leaf))) (.node 583496 1 (.node 583476 1 (.node 583466 1 .leaf .leaf) (.node 583486 1 .leaf .leaf)) (.node 583516 1 (.node 583506 1 .leaf .leaf) (.node 583517 1 .leaf .leaf))))))) (.node 584486 1 (.node 584147 1 (.node 583707 1 (.node 583617 1 (.node 583577 1 (.node 583557 1 (.node 583547 1 (.node 583537 1 .leaf .leaf) .leaf) (.node 583567 1 .leaf .leaf)) (.node 583597 1 (.node 583587 1 .leaf .leaf) (.node 583607 1 .leaf .leaf))) (.node 583667 1 (.node 583647 1 (.node 583637 1 (.node 583627 1 .leaf .leaf) .leaf) (.node 583657 1 .leaf .leaf)) (.node 583687 1 (.node 583677 1 .leaf .leaf) (.node 583697 1 .leaf .leaf)))) (.node 583796 1 (.node 583757 1 (.node 583737 1 (.node 583727 1 (.node 583717 1 .leaf .leaf) .leaf) (.node 583747 1 .leaf .leaf)) (.node 583777 1 (.node 583767 1 .leaf .leaf) (.node 583787 1 .leaf .leaf))) (.node 584107 1 (.node 584087 1 (.node 583797 1 .leaf .leaf) (.node 584097 1 .leaf .leaf)) (.node 584127 1 (.node 584117 1 .leaf .leaf) (.node 584137 1 .leaf .leaf))))) (.node 584327 1 (.node 584237 1 (.node 584197 1 (.node 584177 1 (.node 584167 1 (.node 584157 1 .leaf .leaf) .leaf) (.node 584187 1 .leaf .leaf)) (.node 584217 1 (.node 584207 1 .leaf .leaf) (.node 584227 1 .leaf .leaf))) (.node 584287 1 (.node 584267 1 (.node 584257 1 (.node 584247 1 .leaf .leaf) .leaf) (.node 584277 1 .leaf .leaf)) (.node 584307 1 (.node 584297 1 .leaf .leaf) (.node 584317 1 .leaf .leaf)))) (.node 584406 1 (.node 584366 1 (.node 584356 1 (.node 584347 1 (.node 584337 1 .leaf .leaf) .leaf) (.node 584357 1 .leaf .leaf)) (.node 584386 1 (.node 584376 1 .leaf .leaf) (.node 584396 1 .leaf .leaf))) (.node 584446 1 (.node 584426 1 (.node 584416 1 .leaf .leaf) (.node 584436 1 .leaf .leaf)) (.node 584466 1 (.node 584456 1 .leaf .leaf) (.node 584476 1 .leaf .leaf)))))) (.node 586206 1 (.node 585486 3 (.node 584576 1 (.node 584536 1 (.node 584516 1 (.node 584506 1 (.node 584496 1 .leaf .leaf) .leaf) (.node 584526 1 .leaf .leaf)) (.node 584556 1 (.node 584546 1 .leaf .leaf) (.node 584566 1 .leaf .leaf))) (.node 584626 1 (.node 584606 1 (.node 584596 1 (.node 584586 1 .leaf .leaf) .leaf) (.node 584616 1 .leaf .leaf)) (.node 584637 1 (.node 584636 1 .leaf .leaf) (.node 584926 2 .leaf .leaf)))) (.node 586126 1 (.node 586086 1 (.node 586066 1 (.node 586056 1 (.node 586046 2 .leaf .leaf) .leaf) (.node 586076 1 .leaf .leaf)) (.node 586106 1 (.node 586096 1 .leaf .leaf) (.node 586116 1 .leaf .leaf))) (.node 586166 1 (.node 586146 1 (.node 586136 1 .leaf .leaf) (.node 586156 1 .leaf .leaf)) (.node 586186 1 (.node 586176 1 .leaf .leaf) (.node 586196 1 .leaf .leaf))))) (.node 586377 1 (.node 586296 1 (.node 586256 1 (.node 586236 1 (.node 586226 1 (.node 586216 1 .leaf .leaf) .leaf) (.node 586246 1 .leaf .leaf)) (.node 586276 1 (.node 586266 1 .leaf .leaf) (.node 586286 1 .leaf .leaf))) (.node 586337 1 (.node 586317 1 (.node 586316 1 (.node 586306 1 .leaf .leaf) .leaf) (.node 586327 1 .leaf .leaf)) (.node 586357 1 (.node 586347 1 .leaf .leaf) (.node 586367 1 .leaf .leaf)))) (.node 586467 1 (.node 586427 1 (.node 586407 1 (.node 586397 1 (.node 586387 1 .leaf .leaf) .leaf) (.node 586417 1 .leaf .leaf)) (.node 586447 1 (.node 586437 1 .leaf .leaf) (.node 586457 1 .leaf .leaf))) (.node 586507 1 (.node 586487 1 (.node 586477 1 .leaf .leaf) (.node 586497 1 .leaf .leaf)) (.node 586527 1 (.node 586517 1 .leaf .leaf) (.node 586537 1 .leaf .leaf)))))))) (.node 589837 1 (.node 588876 1 (.node 587157 1 (.node 586997 1 (.node 586907 1 (.node 586596 1 (.node 586577 1 (.node 586567 1 (.node 586557 1 .leaf .leaf) .leaf) (.node 586587 1 .leaf .leaf)) (.node 586887 1 (.node 586597 1 .leaf .leaf) (.node 586897 1 .leaf .leaf))) (.node 586957 1 (.node 586937 1 (.node 586927 1 (.node 586917 1 .leaf .leaf) .leaf) (.node 586947 1 .leaf .leaf)) (.node 586977 1 (.node 586967 1 .leaf .leaf) (.node 586987 1 .leaf .leaf)))) (.node 587087 1 (.node 587047 1 (.node 587027 1 (.node 587017 1 (.node 587007 1 .leaf .leaf) .leaf) (.node 587037 1 .leaf .leaf)) (.node 587067 1 (.node 587057 1 .leaf .leaf) (.node 587077 1 .leaf .leaf))) (.node 587127 1 (.node 587107 1 (.node 587097 1 .leaf .leaf) (.node 587117 1 .leaf .leaf)) (.node 587147 1 (.node 587137 1 .leaf .leaf) (.node 587156 1 .leaf .leaf))))) (.node 587336 1 (.node 587246 1 (.node 587206 1 (.node 587186 1 (.node 587176 1 (.node 587166 1 .leaf .leaf) .leaf) (.node 587196 1 .leaf .leaf)) (.node 587226 1 (.node 587216 1 .leaf .leaf) (.node 587236 1 .leaf .leaf))) (.node 587296 1 (.node 587276 1 (.node 587266 1 (.node 587256 1 .leaf .leaf) .leaf) (.node 587286 1 .leaf .leaf)) (.node 587316 1 (.node 587306 1 .leaf .leaf) (.node 587326 1 .leaf .leaf)))) (.node 587426 1 (.node 587386 1 (.node 587366 1 (.node 587356 1 (.node 587346 1 .leaf .leaf) .leaf) (.node 587376 1 .leaf .leaf)) (.node 587406 1 (.node 587396 1 .leaf .leaf) (.node 587416 1 .leaf .leaf))) (.node 588286 3 (.node 587437 1 (.node 587436 1 .leaf .leaf) (.node 587726 2 .leaf .leaf)) (.node 588856 1 (.node 588846 2 .leaf .leaf) (.node 588866 1 .leaf .leaf)))))) (.node 589217 1 (.node 589056 1 (.node 588966 1 (.node 588926 1 (.node 588906 1 (.node 588896 1 (.node 588886 1 .leaf .leaf) .leaf) (.node 588916 1 .leaf .leaf)) (.node 588946 1 (.node 588936 1 .leaf .leaf) (.node 588956 1 .leaf .leaf))) (.node 589016 1 (.node 588996 1 (.node 588986 1 (.node 588976 1 .leaf .leaf) .leaf) (.node 589006 1 .leaf .leaf)) (.node 589036 1 (.node 589026 1 .leaf .leaf) (.node 589046 1 .leaf .leaf)))) (.node 589137 1 (.node 589106 1 (.node 589086 1 (.node 589076 1 (.node 589066 1 .leaf .leaf) .leaf) (.node 589096 1 .leaf .leaf)) (.node 589117 1 (.node 589116 1 .leaf .leaf) (.node 589127 1 .leaf .leaf))) (.node 589177 1 (.node 589157 1 (.node 589147 1 .leaf .leaf) (.node 589167 1 .leaf .leaf)) (.node 589197 1 (.node 589187 1 .leaf .leaf) (.node 589207 1 .leaf .leaf))))) (.node 589396 1 (.node 589307 1 (.node 589267 1 (.node 589247 1 (.node 589237 1 (.node 589227 1 .leaf .leaf) .leaf) (.node 589257 1 .leaf .leaf)) (.node 589287 1 (.node 589277 1 .leaf .leaf) (.node 589297 1 .leaf .leaf))) (.node 589357 1 (.node 589337 1 (.node 589327 1 (.node 589317 1 .leaf .leaf) .leaf) (.node 589347 1 .leaf .leaf)) (.node 589377 1 (.node 589367 1 .leaf .leaf) (.node 589387 1 .leaf .leaf)))) (.node 589757 1 (.node 589717 1 (.node 589697 1 (.node 589687 1 (.node 589397 1 .leaf .leaf) .leaf) (.node 589707 1 .leaf .leaf)) (.node 589737 1 (.node 589727 1 .leaf .leaf) (.node 589747 1 .leaf .leaf))) (.node 589797 1 (.node 589777 1 (.node 589767 1 .leaf .leaf) (.node 589787 1 .leaf .leaf)) (.node 589817 1 (.node 589807 1 .leaf .leaf) (.node 589827 1 .leaf .leaf))))))) (.node 591896 1 (.node 590176 1 (.node 590006 1 (.node 589927 1 (.node 589887 1 (.node 589867 1 (.node 589857 1 (.node 589847 1 .leaf .leaf) .leaf) (.node 589877 1 .leaf .leaf)) (.node 589907 1 (.node 589897 1 .leaf .leaf) (.node 589917 1 .leaf .leaf))) (.node 589966 1 (.node 589956 1 (.node 589947 1 (.node 589937 1 .leaf .leaf) .leaf) (.node 589957 1 .leaf .leaf)) (.node 589986 1 (.node 589976 1 .leaf .leaf) (.node 589996 1 .leaf .leaf)))) (.node 590096 1 (.node 590056 1 (.node 590036 1 (.node 590026 1 (.node 590016 1 .leaf .leaf) .leaf) (.node 590046 1 .leaf .leaf)) (.node 590076 1 (.node 590066 1 .leaf .leaf) (.node 590086 1 .leaf .leaf))) (.node 590136 1 (.node 590116 1 (.node 590106 1 .leaf .leaf) (.node 590126 1 .leaf .leaf)) (.node 590156 1 (.node 590146 1 .leaf .leaf) (.node 590166 1 .leaf .leaf))))) (.node 591726 1 (.node 591086 3 (.node 590226 1 (.node 590206 1 (.node 590196 1 (.node 590186 1 .leaf .leaf) .leaf) (.node 590216 1 .leaf .leaf)) (.node 590237 1 (.node 590236 1 .leaf .leaf) (.node 590526 2 .leaf .leaf))) (.node 591686 1 (.node 591666 1 (.node 591656 1 (.node 591646 2 .leaf .leaf) .leaf) (.node 591676 1 .leaf .leaf)) (.node 591706 1 (.node 591696 1 .leaf .leaf) (.node 591716 1 .leaf .leaf)))) (.node 591816 1 (.node 591776 1 (.node 591756 1 (.node 591746 1 (.node 591736 1 .leaf .leaf) .leaf) (.node 591766 1 .leaf .leaf)) (.node 591796 1 (.node 591786 1 .leaf .leaf) (.node 591806 1 .leaf .leaf))) (.node 591856 1 (.node 591836 1 (.node 591826 1 .leaf .leaf) (.node 591846 1 .leaf .leaf)) (.node 591876 1 (.node 591866 1 .leaf .leaf) (.node 591886 1 .leaf .leaf)))))) (.node 592507 1 (.node 592067 1 (.node 591977 1 (.node 591937 1 (.node 591917 1 (.node 591916 1 (.node 591906 1 .leaf .leaf) .leaf) (.node 591927 1 .leaf .leaf)) (.node 591957 1 (.node 591947 1 .leaf .leaf) (.node 591967 1 .leaf .leaf))) (.node 592027 1 (.node 592007 1 (.node 591997 1 (.node 591987 1 .leaf .leaf) .leaf) (.node 592017 1 .leaf .leaf)) (.node 592047 1 (.node 592037 1 .leaf .leaf) (.node 592057 1 .leaf .leaf)))) (.node 592157 1 (.node 592117 1 (.node 592097 1 (.node 592087 1 (.node 592077 1 .leaf .leaf) .leaf) (.node 592107 1 .leaf .leaf)) (.node 592137 1 (.node 592127 1 .leaf .leaf) (.node 592147 1 .leaf .leaf))) (.node 592196 1 (.node 592177 1 (.node 592167 1 .leaf .leaf) (.node 592187 1 .leaf .leaf)) (.node 592487 1 (.node 592197 1 .leaf .leaf) (.node 592497 1 .leaf .leaf))))) (.node 592687 1 (.node 592597 1 (.node 592557 1 (.node 592537 1 (.node 592527 1 (.node 592517 1 .leaf .leaf) .leaf) (.node 592547 1 .leaf .leaf)) (.node 592577 1 (.node 592567 1 .leaf .leaf) (.node 592587 1 .leaf .leaf))) (.node 592647 1 (.node 592627 1 (.node 592617 1 (.node 592607 1 .leaf .leaf) .leaf) (.node 592637 1 .leaf .leaf)) (.node 592667 1 (.node 592657 1 .leaf .leaf) (.node 592677 1 .leaf .leaf)))) (.node 592766 1 (.node 592737 1 (.node 592717 1 (.node 592707 1 (.node 592697 1 .leaf .leaf) .leaf) (.node 592727 1 .leaf .leaf)) (.node 592756 1 (.node 592747 1 .leaf .leaf) (.node 592757 1 .leaf .leaf))) (.node 592806 1 (.node 592786 1 (.node 592776 1 .leaf .leaf) (.node 592796 1 .leaf .leaf)) (.node 592826 1 (.node 592816 1 .leaf .leaf) (.node 592836 1 .leaf .leaf)))))))))
private def tnaf2W3Tree_R_R_L_R : RankBst := (.node 600256 1 (.node 596686 3 (.node 594907 1 (.node 594566 1 (.node 593026 1 (.node 592936 1 (.node 592896 1 (.node 592876 1 (.node 592866 1 (.node 592856 1 .leaf .leaf) .leaf) (.node 592886 1 .leaf .leaf)) (.node 592916 1 (.node 592906 1 .leaf .leaf) (.node 592926 1 .leaf .leaf))) (.node 592986 1 (.node 592966 1 (.node 592956 1 (.node 592946 1 .leaf .leaf) .leaf) (.node 592976 1 .leaf .leaf)) (.node 593006 1 (.node 592996 1 .leaf .leaf) (.node 593016 1 .leaf .leaf)))) (.node 594486 1 (.node 594446 2 (.node 593326 2 (.node 593037 1 (.node 593036 1 .leaf .leaf) .leaf) (.node 593886 3 .leaf .leaf)) (.node 594466 1 (.node 594456 1 .leaf .leaf) (.node 594476 1 .leaf .leaf))) (.node 594526 1 (.node 594506 1 (.node 594496 1 .leaf .leaf) (.node 594516 1 .leaf .leaf)) (.node 594546 1 (.node 594536 1 .leaf .leaf) (.node 594556 1 .leaf .leaf))))) (.node 594737 1 (.node 594656 1 (.node 594616 1 (.node 594596 1 (.node 594586 1 (.node 594576 1 .leaf .leaf) .leaf) (.node 594606 1 .leaf .leaf)) (.node 594636 1 (.node 594626 1 .leaf .leaf) (.node 594646 1 .leaf .leaf))) (.node 594706 1 (.node 594686 1 (.node 594676 1 (.node 594666 1 .leaf .leaf) .leaf) (.node 594696 1 .leaf .leaf)) (.node 594717 1 (.node 594716 1 .leaf .leaf) (.node 594727 1 .leaf .leaf)))) (.node 594827 1 (.node 594787 1 (.node 594767 1 (.node 594757 1 (.node 594747 1 .leaf .leaf) .leaf) (.node 594777 1 .leaf .leaf)) (.node 594807 1 (.node 594797 1 .leaf .leaf) (.node 594817 1 .leaf .leaf))) (.node 594867 1 (.node 594847 1 (.node 594837 1 .leaf .leaf) (.node 594857 1 .leaf .leaf)) (.node 594887 1 (.node 594877 1 .leaf .leaf) (.node 594897 1 .leaf .leaf)))))) (.node 595527 1 (.node 595357 1 (.node 594996 1 (.node 594957 1 (.node 594937 1 (.node 594927 1 (.node 594917 1 .leaf .leaf) .leaf) (.node 594947 1 .leaf .leaf)) (.node 594977 1 (.node 594967 1 .leaf .leaf) (.node 594987 1 .leaf .leaf))) (.node 595317 1 (.node 595297 1 (.node 595287 1 (.node 594997 1 .leaf .leaf) .leaf) (.node 595307 1 .leaf .leaf)) (.node 595337 1 (.node 595327 1 .leaf .leaf) (.node 595347 1 .leaf .leaf)))) (.node 595447 1 (.node 595407 1 (.node 595387 1 (.node 595377 1 (.node 595367 1 .leaf .leaf) .leaf) (.node 595397 1 .leaf .leaf)) (.node 595427 1 (.node 595417 1 .leaf .leaf) (.node 595437 1 .leaf .leaf))) (.node 595487 1 (.node 595467 1 (.node 595457 1 .leaf .leaf) (.node 595477 1 .leaf .leaf)) (.node 595507 1 (.node 595497 1 .leaf .leaf) (.node 595517 1 .leaf .leaf))))) (.node 595696 1 (.node 595606 1 (.node 595566 1 (.node 595556 1 (.node 595547 1 (.node 595537 1 .leaf .leaf) .leaf) (.node 595557 1 .leaf .leaf)) (.node 595586 1 (.node 595576 1 .leaf .leaf) (.node 595596 1 .leaf .leaf))) (.node 595656 1 (.node 595636 1 (.node 595626 1 (.node 595616 1 .leaf .leaf) .leaf) (.node 595646 1 .leaf .leaf)) (.node 595676 1 (.node 595666 1 .leaf .leaf) (.node 595686 1 .leaf .leaf)))) (.node 595786 1 (.node 595746 1 (.node 595726 1 (.node 595716 1 (.node 595706 1 .leaf .leaf) .leaf) (.node 595736 1 .leaf .leaf)) (.node 595766 1 (.node 595756 1 .leaf .leaf) (.node 595776 1 .leaf .leaf))) (.node 595826 1 (.node 595806 1 (.node 595796 1 .leaf .leaf) (.node 595816 1 .leaf .leaf)) (.node 595837 1 (.node 595836 1 .leaf .leaf) (.node 596126 2 .leaf .leaf))))))) (.node 598197 1 (.node 597577 1 (.node 597416 1 (.node 597326 1 (.node 597286 1 (.node 597266 1 (.node 597256 1 (.node 597246 2 .leaf .leaf) .leaf) (.node 597276 1 .leaf .leaf)) (.node 597306 1 (.node 597296 1 .leaf .leaf) (.node 597316 1 .leaf .leaf))) (.node 597376 1 (.node 597356 1 (.node 597346 1 (.node 597336 1 .leaf .leaf) .leaf) (.node 597366 1 .leaf .leaf)) (.node 597396 1 (.node 597386 1 .leaf .leaf) (.node 597406 1 .leaf .leaf)))) (.node 597506 1 (.node 597466 1 (.node 597446 1 (.node 597436 1 (.node 597426 1 .leaf .leaf) .leaf) (.node 597456 1 .leaf .leaf)) (.node 597486 1 (.node 597476 1 .leaf .leaf) (.node 597496 1 .leaf .leaf))) (.node 597537 1 (.node 597517 1 (.node 597516 1 .leaf .leaf) (.node 597527 1 .leaf .leaf)) (.node 597557 1 (.node 597547 1 .leaf .leaf) (.node 597567 1 .leaf .leaf))))) (.node 597757 1 (.node 597667 1 (.node 597627 1 (.node 597607 1 (.node 597597 1 (.node 597587 1 .leaf .leaf) .leaf) (.node 597617 1 .leaf .leaf)) (.node 597647 1 (.node 597637 1 .leaf .leaf) (.node 597657 1 .leaf .leaf))) (.node 597717 1 (.node 597697 1 (.node 597687 1 (.node 597677 1 .leaf .leaf) .leaf) (.node 597707 1 .leaf .leaf)) (.node 597737 1 (.node 597727 1 .leaf .leaf) (.node 597747 1 .leaf .leaf)))) (.node 598117 1 (.node 597797 1 (.node 597787 1 (.node 597777 1 (.node 597767 1 .leaf .leaf) .leaf) (.node 597796 1 .leaf .leaf)) (.node 598097 1 (.node 598087 1 .leaf .leaf) (.node 598107 1 .leaf .leaf))) (.node 598157 1 (.node 598137 1 (.node 598127 1 .leaf .leaf) (.node 598147 1 .leaf .leaf)) (.node 598177 1 (.node 598167 1 .leaf .leaf) (.node 598187 1 .leaf .leaf)))))) (.node 598536 1 (.node 598366 1 (.node 598287 1 (.node 598247 1 (.node 598227 1 (.node 598217 1 (.node 598207 1 .leaf .leaf) .leaf) (.node 598237 1 .leaf .leaf)) (.node 598267 1 (.node 598257 1 .leaf .leaf) (.node 598277 1 .leaf .leaf))) (.node 598337 1 (.node 598317 1 (.node 598307 1 (.node 598297 1 .leaf .leaf) .leaf) (.node 598327 1 .leaf .leaf)) (.node 598356 1 (.node 598347 1 .leaf .leaf) (.node 598357 1 .leaf .leaf)))) (.node 598456 1 (.node 598416 1 (.node 598396 1 (.node 598386 1 (.node 598376 1 .leaf .leaf) .leaf) (.node 598406 1 .leaf .leaf)) (.node 598436 1 (.node 598426 1 .leaf .leaf) (.node 598446 1 .leaf .leaf))) (.node 598496 1 (.node 598476 1 (.node 598466 1 .leaf .leaf) (.node 598486 1 .leaf .leaf)) (.node 598516 1 (.node 598506 1 .leaf .leaf) (.node 598526 1 .leaf .leaf))))) (.node 600086 1 (.node 598626 1 (.node 598586 1 (.node 598566 1 (.node 598556 1 (.node 598546 1 .leaf .leaf) .leaf) (.node 598576 1 .leaf .leaf)) (.node 598606 1 (.node 598596 1 .leaf .leaf) (.node 598616 1 .leaf .leaf))) (.node 600046 2 (.node 598926 2 (.node 598637 1 (.node 598636 1 .leaf .leaf) .leaf) (.node 599486 3 .leaf .leaf)) (.node 600066 1 (.node 600056 1 .leaf .leaf) (.node 600076 1 .leaf .leaf)))) (.node 600176 1 (.node 600136 1 (.node 600116 1 (.node 600106 1 (.node 600096 1 .leaf .leaf) .leaf) (.node 600126 1 .leaf .leaf)) (.node 600156 1 (.node 600146 1 .leaf .leaf) (.node 600166 1 .leaf .leaf))) (.node 600216 1 (.node 600196 1 (.node 600186 1 .leaf .leaf) (.node 600206 1 .leaf .leaf)) (.node 600236 1 (.node 600226 1 .leaf .leaf) (.node 600246 1 .leaf .leaf)))))))) (.node 603267 1 (.node 601206 1 (.node 600596 1 (.node 600427 1 (.node 600337 1 (.node 600306 1 (.node 600286 1 (.node 600276 1 (.node 600266 1 .leaf .leaf) .leaf) (.node 600296 1 .leaf .leaf)) (.node 600317 1 (.node 600316 1 .leaf .leaf) (.node 600327 1 .leaf .leaf))) (.node 600387 1 (.node 600367 1 (.node 600357 1 (.node 600347 1 .leaf .leaf) .leaf) (.node 600377 1 .leaf .leaf)) (.node 600407 1 (.node 600397 1 .leaf .leaf) (.node 600417 1 .leaf .leaf)))) (.node 600517 1 (.node 600477 1 (.node 600457 1 (.node 600447 1 (.node 600437 1 .leaf .leaf) .leaf) (.node 600467 1 .leaf .leaf)) (.node 600497 1 (.node 600487 1 .leaf .leaf) (.node 600507 1 .leaf .leaf))) (.node 600557 1 (.node 600537 1 (.node 600527 1 .leaf .leaf) (.node 600547 1 .leaf .leaf)) (.node 600577 1 (.node 600567 1 .leaf .leaf) (.node 600587 1 .leaf .leaf))))) (.node 601047 1 (.node 600957 1 (.node 600917 1 (.node 600897 1 (.node 600887 1 (.node 600597 1 .leaf .leaf) .leaf) (.node 600907 1 .leaf .leaf)) (.node 600937 1 (.node 600927 1 .leaf .leaf) (.node 600947 1 .leaf .leaf))) (.node 601007 1 (.node 600987 1 (.node 600977 1 (.node 600967 1 .leaf .leaf) .leaf) (.node 600997 1 .leaf .leaf)) (.node 601027 1 (.node 601017 1 .leaf .leaf) (.node 601037 1 .leaf .leaf)))) (.node 601137 1 (.node 601097 1 (.node 601077 1 (.node 601067 1 (.node 601057 1 .leaf .leaf) .leaf) (.node 601087 1 .leaf .leaf)) (.node 601117 1 (.node 601107 1 .leaf .leaf) (.node 601127 1 .leaf .leaf))) (.node 601166 1 (.node 601156 1 (.node 601147 1 .leaf .leaf) (.node 601157 1 .leaf .leaf)) (.node 601186 1 (.node 601176 1 .leaf .leaf) (.node 601196 1 .leaf .leaf)))))) (.node 602926 1 (.node 601386 1 (.node 601296 1 (.node 601256 1 (.node 601236 1 (.node 601226 1 (.node 601216 1 .leaf .leaf) .leaf) (.node 601246 1 .leaf .leaf)) (.node 601276 1 (.node 601266 1 .leaf .leaf) (.node 601286 1 .leaf .leaf))) (.node 601346 1 (.node 601326 1 (.node 601316 1 (.node 601306 1 .leaf .leaf) .leaf) (.node 601336 1 .leaf .leaf)) (.node 601366 1 (.node 601356 1 .leaf .leaf) (.node 601376 1 .leaf .leaf)))) (.node 602846 2 (.node 601436 1 (.node 601416 1 (.node 601406 1 (.node 601396 1 .leaf .leaf) .leaf) (.node 601426 1 .leaf .leaf)) (.node 601726 2 (.node 601437 1 .leaf .leaf) (.node 602286 3 .leaf .leaf))) (.node 602886 1 (.node 602866 1 (.node 602856 1 .leaf .leaf) (.node 602876 1 .leaf .leaf)) (.node 602906 1 (.node 602896 1 .leaf .leaf) (.node 602916 1 .leaf .leaf))))) (.node 603106 1 (.node 603016 1 (.node 602976 1 (.node 602956 1 (.node 602946 1 (.node 602936 1 .leaf .leaf) .leaf) (.node 602966 1 .leaf .leaf)) (.node 602996 1 (.node 602986 1 .leaf .leaf) (.node 603006 1 .leaf .leaf))) (.node 603066 1 (.node 603046 1 (.node 603036 1 (.node 603026 1 .leaf .leaf) .leaf) (.node 603056 1 .leaf .leaf)) (.node 603086 1 (.node 603076 1 .leaf .leaf) (.node 603096 1 .leaf .leaf)))) (.node 603187 1 (.node 603147 1 (.node 603127 1 (.node 603117 1 (.node 603116 1 .leaf .leaf) .leaf) (.node 603137 1 .leaf .leaf)) (.node 603167 1 (.node 603157 1 .leaf .leaf) (.node 603177 1 .leaf .leaf))) (.node 603227 1 (.node 603207 1 (.node 603197 1 .leaf .leaf) (.node 603217 1 .leaf .leaf)) (.node 603247 1 (.node 603237 1 .leaf .leaf) (.node 603257 1 .leaf .leaf))))))) (.node 604226 1 (.node 603887 1 (.node 603717 1 (.node 603357 1 (.node 603317 1 (.node 603297 1 (.node 603287 1 (.node 603277 1 .leaf .leaf) .leaf) (.node 603307 1 .leaf .leaf)) (.node 603337 1 (.node 603327 1 .leaf .leaf) (.node 603347 1 .leaf .leaf))) (.node 603397 1 (.node 603387 1 (.node 603377 1 (.node 603367 1 .leaf .leaf) .leaf) (.node 603396 1 .leaf .leaf)) (.node 603697 1 (.node 603687 1 .leaf .leaf) (.node 603707 1 .leaf .leaf)))) (.node 603807 1 (.node 603767 1 (.node 603747 1 (.node 603737 1 (.node 603727 1 .leaf .leaf) .leaf) (.node 603757 1 .leaf .leaf)) (.node 603787 1 (.node 603777 1 .leaf .leaf) (.node 603797 1 .leaf .leaf))) (.node 603847 1 (.node 603827 1 (.node 603817 1 .leaf .leaf) (.node 603837 1 .leaf .leaf)) (.node 603867 1 (.node 603857 1 .leaf .leaf) (.node 603877 1 .leaf .leaf))))) (.node 604056 1 (.node 603966 1 (.node 603937 1 (.node 603917 1 (.node 603907 1 (.node 603897 1 .leaf .leaf) .leaf) (.node 603927 1 .leaf .leaf)) (.node 603956 1 (.node 603947 1 .leaf .leaf) (.node 603957 1 .leaf .leaf))) (.node 604016 1 (.node 603996 1 (.node 603986 1 (.node 603976 1 .leaf .leaf) .leaf) (.node 604006 1 .leaf .leaf)) (.node 604036 1 (.node 604026 1 .leaf .leaf) (.node 604046 1 .leaf .leaf)))) (.node 604146 1 (.node 604106 1 (.node 604086 1 (.node 604076 1 (.node 604066 1 .leaf .leaf) .leaf) (.node 604096 1 .leaf .leaf)) (.node 604126 1 (.node 604116 1 .leaf .leaf) (.node 604136 1 .leaf .leaf))) (.node 604186 1 (.node 604166 1 (.node 604156 1 .leaf .leaf) (.node 604176 1 .leaf .leaf)) (.node 604206 1 (.node 604196 1 .leaf .leaf) (.node 604216 1 .leaf .leaf)))))) (.node 605937 1 (.node 605776 1 (.node 605686 1 (.node 605646 2 (.node 604526 2 (.node 604237 1 (.node 604236 1 .leaf .leaf) .leaf) (.node 605086 3 .leaf .leaf)) (.node 605666 1 (.node 605656 1 .leaf .leaf) (.node 605676 1 .leaf .leaf))) (.node 605736 1 (.node 605716 1 (.node 605706 1 (.node 605696 1 .leaf .leaf) .leaf) (.node 605726 1 .leaf .leaf)) (.node 605756 1 (.node 605746 1 .leaf .leaf) (.node 605766 1 .leaf .leaf)))) (.node 605866 1 (.node 605826 1 (.node 605806 1 (.node 605796 1 (.node 605786 1 .leaf .leaf) .leaf) (.node 605816 1 .leaf .leaf)) (.node 605846 1 (.node 605836 1 .leaf .leaf) (.node 605856 1 .leaf .leaf))) (.node 605906 1 (.node 605886 1 (.node 605876 1 .leaf .leaf) (.node 605896 1 .leaf .leaf)) (.node 605917 1 (.node 605916 1 .leaf .leaf) (.node 605927 1 .leaf .leaf))))) (.node 606117 1 (.node 606027 1 (.node 605987 1 (.node 605967 1 (.node 605957 1 (.node 605947 1 .leaf .leaf) .leaf) (.node 605977 1 .leaf .leaf)) (.node 606007 1 (.node 605997 1 .leaf .leaf) (.node 606017 1 .leaf .leaf))) (.node 606077 1 (.node 606057 1 (.node 606047 1 (.node 606037 1 .leaf .leaf) .leaf) (.node 606067 1 .leaf .leaf)) (.node 606097 1 (.node 606087 1 .leaf .leaf) (.node 606107 1 .leaf .leaf)))) (.node 606197 1 (.node 606167 1 (.node 606147 1 (.node 606137 1 (.node 606127 1 .leaf .leaf) .leaf) (.node 606157 1 .leaf .leaf)) (.node 606187 1 (.node 606177 1 .leaf .leaf) (.node 606196 1 .leaf .leaf))) (.node 606517 1 (.node 606497 1 (.node 606487 1 .leaf .leaf) (.node 606507 1 .leaf .leaf)) (.node 606537 1 (.node 606527 1 .leaf .leaf) (.node 606547 1 .leaf .leaf)))))))))
private def tnaf2W3Tree_R_R_R_L : RankBst := (.node 612586 1 (.node 609566 1 (.node 608616 1 (.node 606896 1 (.node 606737 1 (.node 606647 1 (.node 606607 1 (.node 606587 1 (.node 606577 1 (.node 606567 1 .leaf .leaf) .leaf) (.node 606597 1 .leaf .leaf)) (.node 606627 1 (.node 606617 1 .leaf .leaf) (.node 606637 1 .leaf .leaf))) (.node 606697 1 (.node 606677 1 (.node 606667 1 (.node 606657 1 .leaf .leaf) .leaf) (.node 606687 1 .leaf .leaf)) (.node 606717 1 (.node 606707 1 .leaf .leaf) (.node 606727 1 .leaf .leaf)))) (.node 606816 1 (.node 606776 1 (.node 606757 1 (.node 606756 1 (.node 606747 1 .leaf .leaf) .leaf) (.node 606766 1 .leaf .leaf)) (.node 606796 1 (.node 606786 1 .leaf .leaf) (.node 606806 1 .leaf .leaf))) (.node 606856 1 (.node 606836 1 (.node 606826 1 .leaf .leaf) (.node 606846 1 .leaf .leaf)) (.node 606876 1 (.node 606866 1 .leaf .leaf) (.node 606886 1 .leaf .leaf))))) (.node 608446 2 (.node 606986 1 (.node 606946 1 (.node 606926 1 (.node 606916 1 (.node 606906 1 .leaf .leaf) .leaf) (.node 606936 1 .leaf .leaf)) (.node 606966 1 (.node 606956 1 .leaf .leaf) (.node 606976 1 .leaf .leaf))) (.node 607036 1 (.node 607016 1 (.node 607006 1 (.node 606996 1 .leaf .leaf) .leaf) (.node 607026 1 .leaf .leaf)) (.node 607326 2 (.node 607037 1 .leaf .leaf) (.node 607886 3 .leaf .leaf)))) (.node 608536 1 (.node 608496 1 (.node 608476 1 (.node 608466 1 (.node 608456 1 .leaf .leaf) .leaf) (.node 608486 1 .leaf .leaf)) (.node 608516 1 (.node 608506 1 .leaf .leaf) (.node 608526 1 .leaf .leaf))) (.node 608576 1 (.node 608556 1 (.node 608546 1 .leaf .leaf) (.node 608566 1 .leaf .leaf)) (.node 608596 1 (.node 608586 1 .leaf .leaf) (.node 608606 1 .leaf .leaf)))))) (.node 608957 1 (.node 608787 1 (.node 608706 1 (.node 608666 1 (.node 608646 1 (.node 608636 1 (.node 608626 1 .leaf .leaf) .leaf) (.node 608656 1 .leaf .leaf)) (.node 608686 1 (.node 608676 1 .leaf .leaf) (.node 608696 1 .leaf .leaf))) (.node 608747 1 (.node 608727 1 (.node 608717 1 (.node 608716 1 .leaf .leaf) .leaf) (.node 608737 1 .leaf .leaf)) (.node 608767 1 (.node 608757 1 .leaf .leaf) (.node 608777 1 .leaf .leaf)))) (.node 608877 1 (.node 608837 1 (.node 608817 1 (.node 608807 1 (.node 608797 1 .leaf .leaf) .leaf) (.node 608827 1 .leaf .leaf)) (.node 608857 1 (.node 608847 1 .leaf .leaf) (.node 608867 1 .leaf .leaf))) (.node 608917 1 (.node 608897 1 (.node 608887 1 .leaf .leaf) (.node 608907 1 .leaf .leaf)) (.node 608937 1 (.node 608927 1 .leaf .leaf) (.node 608947 1 .leaf .leaf))))) (.node 609407 1 (.node 609317 1 (.node 608997 1 (.node 608987 1 (.node 608977 1 (.node 608967 1 .leaf .leaf) .leaf) (.node 608996 1 .leaf .leaf)) (.node 609297 1 (.node 609287 1 .leaf .leaf) (.node 609307 1 .leaf .leaf))) (.node 609367 1 (.node 609347 1 (.node 609337 1 (.node 609327 1 .leaf .leaf) .leaf) (.node 609357 1 .leaf .leaf)) (.node 609387 1 (.node 609377 1 .leaf .leaf) (.node 609397 1 .leaf .leaf)))) (.node 609497 1 (.node 609457 1 (.node 609437 1 (.node 609427 1 (.node 609417 1 .leaf .leaf) .leaf) (.node 609447 1 .leaf .leaf)) (.node 609477 1 (.node 609467 1 .leaf .leaf) (.node 609487 1 .leaf .leaf))) (.node 609537 1 (.node 609517 1 (.node 609507 1 .leaf .leaf) (.node 609527 1 .leaf .leaf)) (.node 609556 1 (.node 609547 1 .leaf .leaf) (.node 609557 1 .leaf .leaf))))))) (.node 611627 1 (.node 611286 1 (.node 609746 1 (.node 609656 1 (.node 609616 1 (.node 609596 1 (.node 609586 1 (.node 609576 1 .leaf .leaf) .leaf) (.node 609606 1 .leaf .leaf)) (.node 609636 1 (.node 609626 1 .leaf .leaf) (.node 609646 1 .leaf .leaf))) (.node 609706 1 (.node 609686 1 (.node 609676 1 (.node 609666 1 .leaf .leaf) .leaf) (.node 609696 1 .leaf .leaf)) (.node 609726 1 (.node 609716 1 .leaf .leaf) (.node 609736 1 .leaf .leaf)))) (.node 609836 1 (.node 609796 1 (.node 609776 1 (.node 609766 1 (.node 609756 1 .leaf .leaf) .leaf) (.node 609786 1 .leaf .leaf)) (.node 609816 1 (.node 609806 1 .leaf .leaf) (.node 609826 1 .leaf .leaf))) (.node 611246 2 (.node 610126 2 (.node 609837 1 .leaf .leaf) (.node 610686 3 .leaf .leaf)) (.node 611266 1 (.node 611256 1 .leaf .leaf) (.node 611276 1 .leaf .leaf))))) (.node 611466 1 (.node 611376 1 (.node 611336 1 (.node 611316 1 (.node 611306 1 (.node 611296 1 .leaf .leaf) .leaf) (.node 611326 1 .leaf .leaf)) (.node 611356 1 (.node 611346 1 .leaf .leaf) (.node 611366 1 .leaf .leaf))) (.node 611426 1 (.node 611406 1 (.node 611396 1 (.node 611386 1 .leaf .leaf) .leaf) (.node 611416 1 .leaf .leaf)) (.node 611446 1 (.node 611436 1 .leaf .leaf) (.node 611456 1 .leaf .leaf)))) (.node 611547 1 (.node 611516 1 (.node 611496 1 (.node 611486 1 (.node 611476 1 .leaf .leaf) .leaf) (.node 611506 1 .leaf .leaf)) (.node 611527 1 (.node 611517 1 .leaf .leaf) (.node 611537 1 .leaf .leaf))) (.node 611587 1 (.node 611567 1 (.node 611557 1 .leaf .leaf) (.node 611577 1 .leaf .leaf)) (.node 611607 1 (.node 611597 1 .leaf .leaf) (.node 611617 1 .leaf .leaf)))))) (.node 612247 1 (.node 611797 1 (.node 611717 1 (.node 611677 1 (.node 611657 1 (.node 611647 1 (.node 611637 1 .leaf .leaf) .leaf) (.node 611667 1 .leaf .leaf)) (.node 611697 1 (.node 611687 1 .leaf .leaf) (.node 611707 1 .leaf .leaf))) (.node 611767 1 (.node 611747 1 (.node 611737 1 (.node 611727 1 .leaf .leaf) .leaf) (.node 611757 1 .leaf .leaf)) (.node 611787 1 (.node 611777 1 .leaf .leaf) (.node 611796 1 .leaf .leaf)))) (.node 612167 1 (.node 612127 1 (.node 612107 1 (.node 612097 1 (.node 612087 1 .leaf .leaf) .leaf) (.node 612117 1 .leaf .leaf)) (.node 612147 1 (.node 612137 1 .leaf .leaf) (.node 612157 1 .leaf .leaf))) (.node 612207 1 (.node 612187 1 (.node 612177 1 .leaf .leaf) (.node 612197 1 .leaf .leaf)) (.node 612227 1 (.node 612217 1 .leaf .leaf) (.node 612237 1 .leaf .leaf))))) (.node 612416 1 (.node 612337 1 (.node 612297 1 (.node 612277 1 (.node 612267 1 (.node 612257 1 .leaf .leaf) .leaf) (.node 612287 1 .leaf .leaf)) (.node 612317 1 (.node 612307 1 .leaf .leaf) (.node 612327 1 .leaf .leaf))) (.node 612376 1 (.node 612357 1 (.node 612356 1 (.node 612347 1 .leaf .leaf) .leaf) (.node 612366 1 .leaf .leaf)) (.node 612396 1 (.node 612386 1 .leaf .leaf) (.node 612406 1 .leaf .leaf)))) (.node 612506 1 (.node 612466 1 (.node 612446 1 (.node 612436 1 (.node 612426 1 .leaf .leaf) .leaf) (.node 612456 1 .leaf .leaf)) (.node 612486 1 (.node 612476 1 .leaf .leaf) (.node 612496 1 .leaf .leaf))) (.node 612546 1 (.node 612526 1 (.node 612516 1 .leaf .leaf) (.node 612536 1 .leaf .leaf)) (.node 612566 1 (.node 612556 1 .leaf .leaf) (.node 612576 1 .leaf .leaf)))))))) (.node 616976 1 (.node 614917 1 (.node 614306 1 (.node 614136 1 (.node 614046 2 (.node 612636 1 (.node 612616 1 (.node 612606 1 (.node 612596 1 .leaf .leaf) .leaf) (.node 612626 1 .leaf .leaf)) (.node 612926 2 (.node 612637 1 .leaf .leaf) (.node 613486 3 .leaf .leaf))) (.node 614096 1 (.node 614076 1 (.node 614066 1 (.node 614056 1 .leaf .leaf) .leaf) (.node 614086 1 .leaf .leaf)) (.node 614116 1 (.node 614106 1 .leaf .leaf) (.node 614126 1 .leaf .leaf)))) (.node 614226 1 (.node 614186 1 (.node 614166 1 (.node 614156 1 (.node 614146 1 .leaf .leaf) .leaf) (.node 614176 1 .leaf .leaf)) (.node 614206 1 (.node 614196 1 .leaf .leaf) (.node 614216 1 .leaf .leaf))) (.node 614266 1 (.node 614246 1 (.node 614236 1 .leaf .leaf) (.node 614256 1 .leaf .leaf)) (.node 614286 1 (.node 614276 1 .leaf .leaf) (.node 614296 1 .leaf .leaf))))) (.node 614477 1 (.node 614387 1 (.node 614347 1 (.node 614327 1 (.node 614317 1 (.node 614316 1 .leaf .leaf) .leaf) (.node 614337 1 .leaf .leaf)) (.node 614367 1 (.node 614357 1 .leaf .leaf) (.node 614377 1 .leaf .leaf))) (.node 614437 1 (.node 614417 1 (.node 614407 1 (.node 614397 1 .leaf .leaf) .leaf) (.node 614427 1 .leaf .leaf)) (.node 614457 1 (.node 614447 1 .leaf .leaf) (.node 614467 1 .leaf .leaf)))) (.node 614567 1 (.node 614527 1 (.node 614507 1 (.node 614497 1 (.node 614487 1 .leaf .leaf) .leaf) (.node 614517 1 .leaf .leaf)) (.node 614547 1 (.node 614537 1 .leaf .leaf) (.node 614557 1 .leaf .leaf))) (.node 614597 1 (.node 614587 1 (.node 614577 1 .leaf .leaf) (.node 614596 1 .leaf .leaf)) (.node 614897 1 (.node 614887 1 .leaf .leaf) (.node 614907 1 .leaf .leaf)))))) (.node 615256 1 (.node 615097 1 (.node 615007 1 (.node 614967 1 (.node 614947 1 (.node 614937 1 (.node 614927 1 .leaf .leaf) .leaf) (.node 614957 1 .leaf .leaf)) (.node 614987 1 (.node 614977 1 .leaf .leaf) (.node 614997 1 .leaf .leaf))) (.node 615057 1 (.node 615037 1 (.node 615027 1 (.node 615017 1 .leaf .leaf) .leaf) (.node 615047 1 .leaf .leaf)) (.node 615077 1 (.node 615067 1 .leaf .leaf) (.node 615087 1 .leaf .leaf)))) (.node 615176 1 (.node 615147 1 (.node 615127 1 (.node 615117 1 (.node 615107 1 .leaf .leaf) .leaf) (.node 615137 1 .leaf .leaf)) (.node 615157 1 (.node 615156 1 .leaf .leaf) (.node 615166 1 .leaf .leaf))) (.node 615216 1 (.node 615196 1 (.node 615186 1 .leaf .leaf) (.node 615206 1 .leaf .leaf)) (.node 615236 1 (.node 615226 1 .leaf .leaf) (.node 615246 1 .leaf .leaf))))) (.node 615436 1 (.node 615346 1 (.node 615306 1 (.node 615286 1 (.node 615276 1 (.node 615266 1 .leaf .leaf) .leaf) (.node 615296 1 .leaf .leaf)) (.node 615326 1 (.node 615316 1 .leaf .leaf) (.node 615336 1 .leaf .leaf))) (.node 615396 1 (.node 615376 1 (.node 615366 1 (.node 615356 1 .leaf .leaf) .leaf) (.node 615386 1 .leaf .leaf)) (.node 615416 1 (.node 615406 1 .leaf .leaf) (.node 615426 1 .leaf .leaf)))) (.node 616896 1 (.node 616856 1 (.node 616286 3 (.node 615726 2 (.node 615437 1 .leaf .leaf) .leaf) (.node 616846 2 .leaf .leaf)) (.node 616876 1 (.node 616866 1 .leaf .leaf) (.node 616886 1 .leaf .leaf))) (.node 616936 1 (.node 616916 1 (.node 616906 1 .leaf .leaf) (.node 616926 1 .leaf .leaf)) (.node 616956 1 (.node 616946 1 .leaf .leaf) (.node 616966 1 .leaf .leaf))))))) (.node 617937 1 (.node 617317 1 (.node 617147 1 (.node 617066 1 (.node 617026 1 (.node 617006 1 (.node 616996 1 (.node 616986 1 .leaf .leaf) .leaf) (.node 617016 1 .leaf .leaf)) (.node 617046 1 (.node 617036 1 .leaf .leaf) (.node 617056 1 .leaf .leaf))) (.node 617116 1 (.node 617096 1 (.node 617086 1 (.node 617076 1 .leaf .leaf) .leaf) (.node 617106 1 .leaf .leaf)) (.node 617127 1 (.node 617117 1 .leaf .leaf) (.node 617137 1 .leaf .leaf)))) (.node 617237 1 (.node 617197 1 (.node 617177 1 (.node 617167 1 (.node 617157 1 .leaf .leaf) .leaf) (.node 617187 1 .leaf .leaf)) (.node 617217 1 (.node 617207 1 .leaf .leaf) (.node 617227 1 .leaf .leaf))) (.node 617277 1 (.node 617257 1 (.node 617247 1 .leaf .leaf) (.node 617267 1 .leaf .leaf)) (.node 617297 1 (.node 617287 1 .leaf .leaf) (.node 617307 1 .leaf .leaf))))) (.node 617767 1 (.node 617397 1 (.node 617367 1 (.node 617347 1 (.node 617337 1 (.node 617327 1 .leaf .leaf) .leaf) (.node 617357 1 .leaf .leaf)) (.node 617387 1 (.node 617377 1 .leaf .leaf) (.node 617396 1 .leaf .leaf))) (.node 617727 1 (.node 617707 1 (.node 617697 1 (.node 617687 1 .leaf .leaf) .leaf) (.node 617717 1 .leaf .leaf)) (.node 617747 1 (.node 617737 1 .leaf .leaf) (.node 617757 1 .leaf .leaf)))) (.node 617857 1 (.node 617817 1 (.node 617797 1 (.node 617787 1 (.node 617777 1 .leaf .leaf) .leaf) (.node 617807 1 .leaf .leaf)) (.node 617837 1 (.node 617827 1 .leaf .leaf) (.node 617847 1 .leaf .leaf))) (.node 617897 1 (.node 617877 1 (.node 617867 1 .leaf .leaf) (.node 617887 1 .leaf .leaf)) (.node 617917 1 (.node 617907 1 .leaf .leaf) (.node 617927 1 .leaf .leaf)))))) (.node 619646 2 (.node 618106 1 (.node 618016 1 (.node 617976 1 (.node 617957 1 (.node 617956 1 (.node 617947 1 .leaf .leaf) .leaf) (.node 617966 1 .leaf .leaf)) (.node 617996 1 (.node 617986 1 .leaf .leaf) (.node 618006 1 .leaf .leaf))) (.node 618066 1 (.node 618046 1 (.node 618036 1 (.node 618026 1 .leaf .leaf) .leaf) (.node 618056 1 .leaf .leaf)) (.node 618086 1 (.node 618076 1 .leaf .leaf) (.node 618096 1 .leaf .leaf)))) (.node 618196 1 (.node 618156 1 (.node 618136 1 (.node 618126 1 (.node 618116 1 .leaf .leaf) .leaf) (.node 618146 1 .leaf .leaf)) (.node 618176 1 (.node 618166 1 .leaf .leaf) (.node 618186 1 .leaf .leaf))) (.node 618236 1 (.node 618216 1 (.node 618206 1 .leaf .leaf) (.node 618226 1 .leaf .leaf)) (.node 618526 2 (.node 618237 1 .leaf .leaf) (.node 619086 3 .leaf .leaf))))) (.node 619826 1 (.node 619736 1 (.node 619696 1 (.node 619676 1 (.node 619666 1 (.node 619656 1 .leaf .leaf) .leaf) (.node 619686 1 .leaf .leaf)) (.node 619716 1 (.node 619706 1 .leaf .leaf) (.node 619726 1 .leaf .leaf))) (.node 619786 1 (.node 619766 1 (.node 619756 1 (.node 619746 1 .leaf .leaf) .leaf) (.node 619776 1 .leaf .leaf)) (.node 619806 1 (.node 619796 1 .leaf .leaf) (.node 619816 1 .leaf .leaf)))) (.node 619916 1 (.node 619876 1 (.node 619856 1 (.node 619846 1 (.node 619836 1 .leaf .leaf) .leaf) (.node 619866 1 .leaf .leaf)) (.node 619896 1 (.node 619886 1 .leaf .leaf) (.node 619906 1 .leaf .leaf))) (.node 619947 1 (.node 619927 1 (.node 619917 1 .leaf .leaf) (.node 619937 1 .leaf .leaf)) (.node 619967 1 (.node 619957 1 .leaf .leaf) (.node 619977 1 .leaf .leaf)))))))))
private def tnaf2W3Tree_R_R_R_R : RankBst := (.node 625636 1 (.node 622997 1 (.node 620946 1 (.node 620607 1 (.node 620167 1 (.node 620077 1 (.node 620037 1 (.node 620017 1 (.node 620007 1 (.node 619997 1 .leaf .leaf) .leaf) (.node 620027 1 .leaf .leaf)) (.node 620057 1 (.node 620047 1 .leaf .leaf) (.node 620067 1 .leaf .leaf))) (.node 620127 1 (.node 620107 1 (.node 620097 1 (.node 620087 1 .leaf .leaf) .leaf) (.node 620117 1 .leaf .leaf)) (.node 620147 1 (.node 620137 1 .leaf .leaf) (.node 620157 1 .leaf .leaf)))) (.node 620527 1 (.node 620487 1 (.node 620196 1 (.node 620187 1 (.node 620177 1 .leaf .leaf) .leaf) (.node 620197 1 .leaf .leaf)) (.node 620507 1 (.node 620497 1 .leaf .leaf) (.node 620517 1 .leaf .leaf))) (.node 620567 1 (.node 620547 1 (.node 620537 1 .leaf .leaf) (.node 620557 1 .leaf .leaf)) (.node 620587 1 (.node 620577 1 .leaf .leaf) (.node 620597 1 .leaf .leaf))))) (.node 620776 1 (.node 620697 1 (.node 620657 1 (.node 620637 1 (.node 620627 1 (.node 620617 1 .leaf .leaf) .leaf) (.node 620647 1 .leaf .leaf)) (.node 620677 1 (.node 620667 1 .leaf .leaf) (.node 620687 1 .leaf .leaf))) (.node 620747 1 (.node 620727 1 (.node 620717 1 (.node 620707 1 .leaf .leaf) .leaf) (.node 620737 1 .leaf .leaf)) (.node 620757 1 (.node 620756 1 .leaf .leaf) (.node 620766 1 .leaf .leaf)))) (.node 620866 1 (.node 620826 1 (.node 620806 1 (.node 620796 1 (.node 620786 1 .leaf .leaf) .leaf) (.node 620816 1 .leaf .leaf)) (.node 620846 1 (.node 620836 1 .leaf .leaf) (.node 620856 1 .leaf .leaf))) (.node 620906 1 (.node 620886 1 (.node 620876 1 .leaf .leaf) (.node 620896 1 .leaf .leaf)) (.node 620926 1 (.node 620916 1 .leaf .leaf) (.node 620936 1 .leaf .leaf)))))) (.node 622666 1 (.node 622496 1 (.node 621036 1 (.node 620996 1 (.node 620976 1 (.node 620966 1 (.node 620956 1 .leaf .leaf) .leaf) (.node 620986 1 .leaf .leaf)) (.node 621016 1 (.node 621006 1 .leaf .leaf) (.node 621026 1 .leaf .leaf))) (.node 622456 1 (.node 621886 3 (.node 621326 2 (.node 621037 1 .leaf .leaf) .leaf) (.node 622446 2 .leaf .leaf)) (.node 622476 1 (.node 622466 1 .leaf .leaf) (.node 622486 1 .leaf .leaf)))) (.node 622586 1 (.node 622546 1 (.node 622526 1 (.node 622516 1 (.node 622506 1 .leaf .leaf) .leaf) (.node 622536 1 .leaf .leaf)) (.node 622566 1 (.node 622556 1 .leaf .leaf) (.node 622576 1 .leaf .leaf))) (.node 622626 1 (.node 622606 1 (.node 622596 1 .leaf .leaf) (.node 622616 1 .leaf .leaf)) (.node 622646 1 (.node 622636 1 .leaf .leaf) (.node 622656 1 .leaf .leaf))))) (.node 622837 1 (.node 622747 1 (.node 622716 1 (.node 622696 1 (.node 622686 1 (.node 622676 1 .leaf .leaf) .leaf) (.node 622706 1 .leaf .leaf)) (.node 622727 1 (.node 622717 1 .leaf .leaf) (.node 622737 1 .leaf .leaf))) (.node 622797 1 (.node 622777 1 (.node 622767 1 (.node 622757 1 .leaf .leaf) .leaf) (.node 622787 1 .leaf .leaf)) (.node 622817 1 (.node 622807 1 .leaf .leaf) (.node 622827 1 .leaf .leaf)))) (.node 622927 1 (.node 622887 1 (.node 622867 1 (.node 622857 1 (.node 622847 1 .leaf .leaf) .leaf) (.node 622877 1 .leaf .leaf)) (.node 622907 1 (.node 622897 1 .leaf .leaf) (.node 622917 1 .leaf .leaf))) (.node 622967 1 (.node 622947 1 (.node 622937 1 .leaf .leaf) (.node 622957 1 .leaf .leaf)) (.node 622987 1 (.node 622977 1 .leaf .leaf) (.node 622996 1 .leaf .leaf))))))) (.node 625286 1 (.node 623616 1 (.node 623457 1 (.node 623367 1 (.node 623327 1 (.node 623307 1 (.node 623297 1 (.node 623287 1 .leaf .leaf) .leaf) (.node 623317 1 .leaf .leaf)) (.node 623347 1 (.node 623337 1 .leaf .leaf) (.node 623357 1 .leaf .leaf))) (.node 623417 1 (.node 623397 1 (.node 623387 1 (.node 623377 1 .leaf .leaf) .leaf) (.node 623407 1 .leaf .leaf)) (.node 623437 1 (.node 623427 1 .leaf .leaf) (.node 623447 1 .leaf .leaf)))) (.node 623547 1 (.node 623507 1 (.node 623487 1 (.node 623477 1 (.node 623467 1 .leaf .leaf) .leaf) (.node 623497 1 .leaf .leaf)) (.node 623527 1 (.node 623517 1 .leaf .leaf) (.node 623537 1 .leaf .leaf))) (.node 623576 1 (.node 623557 1 (.node 623556 1 .leaf .leaf) (.node 623566 1 .leaf .leaf)) (.node 623596 1 (.node 623586 1 .leaf .leaf) (.node 623606 1 .leaf .leaf))))) (.node 623796 1 (.node 623706 1 (.node 623666 1 (.node 623646 1 (.node 623636 1 (.node 623626 1 .leaf .leaf) .leaf) (.node 623656 1 .leaf .leaf)) (.node 623686 1 (.node 623676 1 .leaf .leaf) (.node 623696 1 .leaf .leaf))) (.node 623756 1 (.node 623736 1 (.node 623726 1 (.node 623716 1 .leaf .leaf) .leaf) (.node 623746 1 .leaf .leaf)) (.node 623776 1 (.node 623766 1 .leaf .leaf) (.node 623786 1 .leaf .leaf)))) (.node 625246 2 (.node 623837 1 (.node 623826 1 (.node 623816 1 (.node 623806 1 .leaf .leaf) .leaf) (.node 623836 1 .leaf .leaf)) (.node 624686 3 (.node 624126 2 .leaf .leaf) (.node 624687 2 .leaf .leaf))) (.node 625266 1 (.node 625256 1 (.node 625247 1 .leaf .leaf) (.node 625257 1 .leaf .leaf)) (.node 625276 1 (.node 625267 1 .leaf .leaf) (.node 625277 1 .leaf .leaf)))))) (.node 625457 1 (.node 625376 1 (.node 625327 1 (.node 625307 1 (.node 625297 1 (.node 625296 1 (.node 625287 1 .leaf .leaf) .leaf) (.node 625306 1 .leaf .leaf)) (.node 625317 1 (.node 625316 1 .leaf .leaf) (.node 625326 1 .leaf .leaf))) (.node 625356 1 (.node 625346 1 (.node 625337 1 (.node 625336 1 .leaf .leaf) .leaf) (.node 625347 1 .leaf .leaf)) (.node 625366 1 (.node 625357 1 .leaf .leaf) (.node 625367 1 .leaf .leaf)))) (.node 625417 1 (.node 625397 1 (.node 625387 1 (.node 625386 1 (.node 625377 1 .leaf .leaf) .leaf) (.node 625396 1 .leaf .leaf)) (.node 625407 1 (.node 625406 1 .leaf .leaf) (.node 625416 1 .leaf .leaf))) (.node 625437 1 (.node 625427 1 (.node 625426 1 .leaf .leaf) (.node 625436 1 .leaf .leaf)) (.node 625447 1 (.node 625446 1 .leaf .leaf) (.node 625456 1 .leaf .leaf))))) (.node 625547 1 (.node 625506 1 (.node 625486 1 (.node 625476 1 (.node 625467 1 (.node 625466 1 .leaf .leaf) .leaf) (.node 625477 1 .leaf .leaf)) (.node 625496 1 (.node 625487 1 .leaf .leaf) (.node 625497 1 .leaf .leaf))) (.node 625527 1 (.node 625517 1 (.node 625516 1 (.node 625507 1 .leaf .leaf) .leaf) (.node 625526 1 .leaf .leaf)) (.node 625537 1 (.node 625536 1 .leaf .leaf) (.node 625546 1 .leaf .leaf)))) (.node 625596 1 (.node 625576 1 (.node 625566 1 (.node 625557 1 (.node 625556 1 .leaf .leaf) .leaf) (.node 625567 1 .leaf .leaf)) (.node 625586 1 (.node 625577 1 .leaf .leaf) (.node 625587 1 .leaf .leaf))) (.node 625616 1 (.node 625606 1 (.node 625597 1 .leaf .leaf) (.node 625607 1 .leaf .leaf)) (.node 625626 1 (.node 625617 1 .leaf .leaf) (.node 625627 1 .leaf .leaf)))))))) (.node 626616 1 (.node 626266 1 (.node 626087 1 (.node 625726 1 (.node 625677 1 (.node 625657 1 (.node 625647 1 (.node 625646 1 (.node 625637 1 .leaf .leaf) .leaf) (.node 625656 1 .leaf .leaf)) (.node 625667 1 (.node 625666 1 .leaf .leaf) (.node 625676 1 .leaf .leaf))) (.node 625706 1 (.node 625696 1 (.node 625687 1 (.node 625686 1 .leaf .leaf) .leaf) (.node 625697 1 .leaf .leaf)) (.node 625716 1 (.node 625707 1 .leaf .leaf) (.node 625717 1 .leaf .leaf)))) (.node 625767 1 (.node 625747 1 (.node 625737 1 (.node 625736 1 (.node 625727 1 .leaf .leaf) .leaf) (.node 625746 1 .leaf .leaf)) (.node 625757 1 (.node 625756 1 .leaf .leaf) (.node 625766 1 .leaf .leaf))) (.node 625787 1 (.node 625777 1 (.node 625776 1 .leaf .leaf) (.node 625786 1 .leaf .leaf)) (.node 625797 1 (.node 625796 1 .leaf .leaf) (.node 626086 3 .leaf .leaf))))) (.node 626177 1 (.node 626136 1 (.node 626116 1 (.node 626106 1 (.node 626097 1 (.node 626096 1 .leaf .leaf) .leaf) (.node 626107 1 .leaf .leaf)) (.node 626126 1 (.node 626117 1 .leaf .leaf) (.node 626127 1 .leaf .leaf))) (.node 626157 1 (.node 626147 1 (.node 626146 1 (.node 626137 1 .leaf .leaf) .leaf) (.node 626156 1 .leaf .leaf)) (.node 626167 1 (.node 626166 1 .leaf .leaf) (.node 626176 1 .leaf .leaf)))) (.node 626226 1 (.node 626206 1 (.node 626196 1 (.node 626187 1 (.node 626186 1 .leaf .leaf) .leaf) (.node 626197 1 .leaf .leaf)) (.node 626216 1 (.node 626207 1 .leaf .leaf) (.node 626217 1 .leaf .leaf))) (.node 626246 1 (.node 626236 1 (.node 626227 1 .leaf .leaf) (.node 626237 1 .leaf .leaf)) (.node 626256 1 (.node 626247 1 .leaf .leaf) (.node 626257 1 .leaf .leaf)))))) (.node 626437 1 (.node 626356 1 (.node 626307 1 (.node 626287 1 (.node 626277 1 (.node 626276 1 (.node 626267 1 .leaf .leaf) .leaf) (.node 626286 1 .leaf .leaf)) (.node 626297 1 (.node 626296 1 .leaf .leaf) (.node 626306 1 .leaf .leaf))) (.node 626336 1 (.node 626326 1 (.node 626317 1 (.node 626316 1 .leaf .leaf) .leaf) (.node 626327 1 .leaf .leaf)) (.node 626346 1 (.node 626337 1 .leaf .leaf) (.node 626347 1 .leaf .leaf)))) (.node 626397 1 (.node 626377 1 (.node 626367 2 (.node 626366 1 (.node 626357 1 .leaf .leaf) .leaf) (.node 626376 1 .leaf .leaf)) (.node 626387 1 (.node 626386 1 .leaf .leaf) (.node 626396 1 .leaf .leaf))) (.node 626417 1 (.node 626407 1 (.node 626406 1 .leaf .leaf) (.node 626416 1 .leaf .leaf)) (.node 626427 1 (.node 626426 1 .leaf .leaf) (.node 626436 1 .leaf .leaf))))) (.node 626527 1 (.node 626486 1 (.node 626466 1 (.node 626456 1 (.node 626447 1 (.node 626446 1 .leaf .leaf) .leaf) (.node 626457 1 .leaf .leaf)) (.node 626476 1 (.node 626467 1 .leaf .leaf) (.node 626477 1 .leaf .leaf))) (.node 626507 1 (.node 626497 1 (.node 626496 1 (.node 626487 1 .leaf .leaf) .leaf) (.node 626506 1 .leaf .leaf)) (.node 626517 1 (.node 626516 1 .leaf .leaf) (.node 626526 1 .leaf .leaf)))) (.node 626576 1 (.node 626556 1 (.node 626546 1 (.node 626537 1 (.node 626536 1 .leaf .leaf) .leaf) (.node 626547 1 .leaf .leaf)) (.node 626566 1 (.node 626557 1 .leaf .leaf) (.node 626567 1 .leaf .leaf))) (.node 626596 1 (.node 626586 1 (.node 626577 1 .leaf .leaf) (.node 626587 1 .leaf .leaf)) (.node 626606 1 (.node 626597 1 .leaf .leaf) (.node 626607 1 .leaf .leaf))))))) (.node 707826 1 (.node 706696 1 (.node 706526 1 (.node 705896 3 (.node 626637 1 (.node 626627 1 (.node 626626 1 (.node 626617 1 .leaf .leaf) .leaf) (.node 626636 1 .leaf .leaf)) (.node 626929 2 (.node 626926 2 .leaf .leaf) (.node 705886 8 .leaf .leaf))) (.node 706486 1 (.node 706466 1 (.node 706456 5 (.node 706446 7 .leaf .leaf) .leaf) (.node 706476 1 .leaf .leaf)) (.node 706506 1 (.node 706496 1 .leaf .leaf) (.node 706516 1 .leaf .leaf)))) (.node 706616 1 (.node 706576 1 (.node 706556 1 (.node 706546 1 (.node 706536 1 .leaf .leaf) .leaf) (.node 706566 1 .leaf .leaf)) (.node 706596 1 (.node 706586 1 .leaf .leaf) (.node 706606 1 .leaf .leaf))) (.node 706656 1 (.node 706636 1 (.node 706626 1 .leaf .leaf) (.node 706646 1 .leaf .leaf)) (.node 706676 1 (.node 706666 1 .leaf .leaf) (.node 706686 1 .leaf .leaf))))) (.node 707656 1 (.node 707566 16 (.node 706996 1 (.node 706727 4 (.node 706716 1 (.node 706706 1 .leaf .leaf) .leaf) (.node 706729 2 .leaf .leaf)) (.node 707289 7 (.node 707287 19 .leaf .leaf) (.node 707556 1 .leaf .leaf))) (.node 707616 1 (.node 707596 1 (.node 707586 2 (.node 707576 3 .leaf .leaf) .leaf) (.node 707606 1 .leaf .leaf)) (.node 707636 1 (.node 707626 1 .leaf .leaf) (.node 707646 1 .leaf .leaf)))) (.node 707746 1 (.node 707706 1 (.node 707686 1 (.node 707676 1 (.node 707666 1 .leaf .leaf) .leaf) (.node 707696 1 .leaf .leaf)) (.node 707726 1 (.node 707716 1 .leaf .leaf) (.node 707736 1 .leaf .leaf))) (.node 707786 1 (.node 707766 1 (.node 707756 1 .leaf .leaf) (.node 707776 1 .leaf .leaf)) (.node 707806 1 (.node 707796 1 .leaf .leaf) (.node 707816 1 .leaf .leaf)))))) (.node 710087 1 (.node 708286 1 (.node 708196 1 (.node 708156 1 (.node 708136 4 (.node 708126 11 (.node 707836 1 .leaf .leaf) .leaf) (.node 708146 2 .leaf .leaf)) (.node 708176 1 (.node 708166 1 .leaf .leaf) (.node 708186 1 .leaf .leaf))) (.node 708246 1 (.node 708226 1 (.node 708216 1 (.node 708206 1 .leaf .leaf) .leaf) (.node 708236 1 .leaf .leaf)) (.node 708266 1 (.node 708256 1 .leaf .leaf) (.node 708276 1 .leaf .leaf)))) (.node 708376 1 (.node 708336 1 (.node 708316 1 (.node 708306 1 (.node 708296 1 .leaf .leaf) .leaf) (.node 708326 1 .leaf .leaf)) (.node 708356 1 (.node 708346 1 .leaf .leaf) (.node 708366 1 .leaf .leaf))) (.node 708696 2 (.node 708396 1 (.node 708386 1 .leaf .leaf) (.node 708686 2 .leaf .leaf)) (.node 709527 3 (.node 709246 1 .leaf .leaf) (.node 709796 1 .leaf .leaf))))) (.node 710526 1 (.node 710446 1 (.node 710406 1 (.node 710386 1 (.node 710376 1 (.node 710366 1 .leaf .leaf) .leaf) (.node 710396 1 .leaf .leaf)) (.node 710426 1 (.node 710416 1 .leaf .leaf) (.node 710436 1 .leaf .leaf))) (.node 710486 1 (.node 710466 1 (.node 710456 1 .leaf .leaf) (.node 710476 1 .leaf .leaf)) (.node 710506 1 (.node 710496 1 .leaf .leaf) (.node 710516 1 .leaf .leaf)))) (.node 710616 1 (.node 710576 1 (.node 710556 1 (.node 710546 1 (.node 710536 1 .leaf .leaf) .leaf) (.node 710566 1 .leaf .leaf)) (.node 710596 1 (.node 710586 1 .leaf .leaf) (.node 710606 1 .leaf .leaf))) (.node 711486 1 (.node 710636 1 (.node 710626 1 .leaf .leaf) (.node 710926 1 .leaf .leaf)) (.node 714286 1 (.node 712046 2 .leaf .leaf) (.node 715129 1 .leaf .leaf)))))))))
private def tnaf2W3Tree_R_R_L : RankBst := (.node 592846 1 tnaf2W3Tree_R_R_L_L tnaf2W3Tree_R_R_L_R)
private def tnaf2W3Tree_R_R_R : RankBst := (.node 619987 1 tnaf2W3Tree_R_R_R_L tnaf2W3Tree_R_R_R_R)
private def tnaf2W3Tree_R_L : RankBst := (.node 553397 1 tnaf2W3Tree_R_L_L tnaf2W3Tree_R_L_R)
private def tnaf2W3Tree_R_R : RankBst := (.node 606557 1 tnaf2W3Tree_R_R_L tnaf2W3Tree_R_R_R)
private def tnaf2W3Tree_L : RankBst := (.node 360296 2 tnaf2W3Tree_L_L tnaf2W3Tree_L_R)
private def tnaf2W3Tree_R : RankBst := (.node 580516 1 tnaf2W3Tree_R_L tnaf2W3Tree_R_R)
private def tnaf2W3Tree : RankBst := (.node 508066 1 tnaf2W3Tree_L tnaf2W3Tree_R)
private def tnaf2W3UpReg1_L_L : TUpBst := (.node 954 ⟨3,[(13,4)],13,2,2,13,1,[(13,3)]⟩ (.node 884 ⟨3,[(6,4)],6,2,2,6,1,[(6,3)]⟩ (.node 847 ⟨3,[(2,7)],2,2,2,2,1,[(2,9)]⟩ (.node 281 ⟨1,[(2,1)],2,2,2,4,6,[(4,4)]⟩ (.node 6 ⟨6,[],0,1,1,0,7,[]⟩ (.node 3 ⟨3,[],0,1,1,0,1,[]⟩ (.node 1 ⟨1,[],0,1,2,2,6,[(2,4)]⟩ .leaf .leaf) (.node 4 ⟨4,[],0,1,1,0,3,[]⟩ .leaf .leaf)) (.node 9 ⟨9,[],0,1,2,2,4,[(2,6)]⟩ (.node 7 ⟨7,[],0,1,1,0,9,[]⟩ .leaf .leaf) .leaf)) (.node 843 ⟨3,[(2,3)],2,2,2,2,1,[(2,1)]⟩ (.node 286 ⟨1,[(2,6)],2,2,2,2,6,[(2,6)]⟩ (.node 284 ⟨1,[(2,4)],2,2,2,3,6,[(3,4)]⟩ .leaf .leaf) (.node 287 ⟨1,[(2,7)],2,2,2,3,6,[(3,6)]⟩ .leaf .leaf)) (.node 846 ⟨3,[(2,6)],2,2,2,2,1,[(2,7)]⟩ (.node 844 ⟨3,[(2,4)],2,2,2,2,1,[(2,3)]⟩ .leaf .leaf) .leaf))) (.node 866 ⟨3,[(4,6)],4,2,2,4,1,[(4,7)]⟩ (.node 857 ⟨3,[(3,7)],3,2,2,3,1,[(3,9)]⟩ (.node 854 ⟨3,[(3,4)],3,2,2,3,1,[(3,3)]⟩ (.node 853 ⟨3,[(3,3)],3,2,2,3,1,[(3,1)]⟩ .leaf .leaf) (.node 856 ⟨3,[(3,6)],3,2,2,3,1,[(3,7)]⟩ .leaf .leaf)) (.node 864 ⟨3,[(4,4)],4,2,2,4,1,[(4,3)]⟩ (.node 863 ⟨3,[(4,3)],4,2,2,4,1,[(4,1)]⟩ .leaf .leaf) .leaf)) (.node 876 ⟨3,[(5,6)],5,2,2,5,1,[(5,7)]⟩ (.node 873 ⟨3,[(5,3)],5,2,2,5,1,[(5,1)]⟩ (.node 867 ⟨3,[(4,7)],4,2,2,4,1,[(4,9)]⟩ .leaf .leaf) (.node 874 ⟨3,[(5,4)],5,2,2,5,1,[(5,3)]⟩ .leaf .leaf)) (.node 883 ⟨3,[(6,3)],6,2,2,6,1,[(6,1)]⟩ (.node 877 ⟨3,[(5,7)],5,2,2,5,1,[(5,9)]⟩ .leaf .leaf) .leaf)))) (.node 917 ⟨3,[(9,7)],9,2,2,9,1,[(9,9)]⟩ (.node 903 ⟨3,[(8,3)],8,2,2,8,1,[(8,1)]⟩ (.node 894 ⟨3,[(7,4)],7,2,2,7,1,[(7,3)]⟩ (.node 887 ⟨3,[(6,7)],6,2,2,6,1,[(6,9)]⟩ (.node 886 ⟨3,[(6,6)],6,2,2,6,1,[(6,7)]⟩ .leaf .leaf) (.node 893 ⟨3,[(7,3)],7,2,2,7,1,[(7,1)]⟩ .leaf .leaf)) (.node 897 ⟨3,[(7,7)],7,2,2,7,1,[(7,9)]⟩ (.node 896 ⟨3,[(7,6)],7,2,2,7,1,[(7,7)]⟩ .leaf .leaf) .leaf)) (.node 913 ⟨3,[(9,3)],9,2,2,9,1,[(9,1)]⟩ (.node 906 ⟨3,[(8,6)],8,2,2,8,1,[(8,7)]⟩ (.node 904 ⟨3,[(8,4)],8,2,2,8,1,[(8,3)]⟩ .leaf .leaf) (.node 907 ⟨3,[(8,7)],8,2,2,8,1,[(8,9)]⟩ .leaf .leaf)) (.node 916 ⟨3,[(9,6)],9,2,2,9,1,[(9,7)]⟩ (.node 914 ⟨3,[(9,4)],9,2,2,9,1,[(9,3)]⟩ .leaf .leaf) .leaf))) (.node 936 ⟨3,[(11,6)],11,2,2,11,1,[(11,7)]⟩ (.node 927 ⟨3,[(10,7)],10,2,2,10,1,[(10,9)]⟩ (.node 924 ⟨3,[(10,4)],10,2,2,10,1,[(10,3)]⟩ (.node 923 ⟨3,[(10,3)],10,2,2,10,1,[(10,1)]⟩ .leaf .leaf) (.node 926 ⟨3,[(10,6)],10,2,2,10,1,[(10,7)]⟩ .leaf .leaf)) (.node 934 ⟨3,[(11,4)],11,2,2,11,1,[(11,3)]⟩ (.node 933 ⟨3,[(11,3)],11,2,2,11,1,[(11,1)]⟩ .leaf .leaf) .leaf)) (.node 946 ⟨3,[(12,6)],12,2,2,12,1,[(12,7)]⟩ (.node 943 ⟨3,[(12,3)],12,2,2,12,1,[(12,1)]⟩ (.node 937 ⟨3,[(11,7)],11,2,2,11,1,[(11,9)]⟩ .leaf .leaf) (.node 944 ⟨3,[(12,4)],12,2,2,12,1,[(12,3)]⟩ .leaf .leaf)) (.node 953 ⟨3,[(13,3)],13,2,2,13,1,[(13,1)]⟩ (.node 947 ⟨3,[(12,7)],12,2,2,12,1,[(12,9)]⟩ .leaf .leaf) .leaf))))) (.node 1024 ⟨3,[(20,4)],20,2,2,20,1,[(20,3)]⟩ (.node 987 ⟨3,[(16,7)],16,2,2,16,1,[(16,9)]⟩ (.node 973 ⟨3,[(15,3)],15,2,2,15,1,[(15,1)]⟩ (.node 964 ⟨3,[(14,4)],14,2,2,14,1,[(14,3)]⟩ (.node 957 ⟨3,[(13,7)],13,2,2,13,1,[(13,9)]⟩ (.node 956 ⟨3,[(13,6)],13,2,2,13,1,[(13,7)]⟩ .leaf .leaf) (.node 963 ⟨3,[(14,3)],14,2,2,14,1,[(14,1)]⟩ .leaf .leaf)) (.node 967 ⟨3,[(14,7)],14,2,2,14,1,[(14,9)]⟩ (.node 966 ⟨3,[(14,6)],14,2,2,14,1,[(14,7)]⟩ .leaf .leaf) .leaf)) (.node 983 ⟨3,[(16,3)],16,2,2,16,1,[(16,1)]⟩ (.node 976 ⟨3,[(15,6)],15,2,2,15,1,[(15,7)]⟩ (.node 974 ⟨3,[(15,4)],15,2,2,15,1,[(15,3)]⟩ .leaf .leaf) (.node 977 ⟨3,[(15,7)],15,2,2,15,1,[(15,9)]⟩ .leaf .leaf)) (.node 986 ⟨3,[(16,6)],16,2,2,16,1,[(16,7)]⟩ (.node 984 ⟨3,[(16,4)],16,2,2,16,1,[(16,3)]⟩ .leaf .leaf) .leaf))) (.node 1006 ⟨3,[(18,6)],18,2,2,18,1,[(18,7)]⟩ (.node 997 ⟨3,[(17,7)],17,2,2,17,1,[(17,9)]⟩ (.node 994 ⟨3,[(17,4)],17,2,2,17,1,[(17,3)]⟩ (.node 993 ⟨3,[(17,3)],17,2,2,17,1,[(17,1)]⟩ .leaf .leaf) (.node 996 ⟨3,[(17,6)],17,2,2,17,1,[(17,7)]⟩ .leaf .leaf)) (.node 1004 ⟨3,[(18,4)],18,2,2,18,1,[(18,3)]⟩ (.node 1003 ⟨3,[(18,3)],18,2,2,18,1,[(18,1)]⟩ .leaf .leaf) .leaf)) (.node 1016 ⟨3,[(19,6)],19,2,2,19,1,[(19,7)]⟩ (.node 1013 ⟨3,[(19,3)],19,2,2,19,1,[(19,1)]⟩ (.node 1007 ⟨3,[(18,7)],18,2,2,18,1,[(18,9)]⟩ .leaf .leaf) (.node 1014 ⟨3,[(19,4)],19,2,2,19,1,[(19,3)]⟩ .leaf .leaf)) (.node 1023 ⟨3,[(20,3)],20,2,2,20,1,[(20,1)]⟩ (.node 1017 ⟨3,[(19,7)],19,2,2,19,1,[(19,9)]⟩ .leaf .leaf) .leaf)))) (.node 1057 ⟨3,[(23,7)],23,2,2,23,1,[(23,9)]⟩ (.node 1043 ⟨3,[(22,3)],22,2,2,22,1,[(22,1)]⟩ (.node 1034 ⟨3,[(21,4)],21,2,2,21,1,[(21,3)]⟩ (.node 1027 ⟨3,[(20,7)],20,2,2,20,1,[(20,9)]⟩ (.node 1026 ⟨3,[(20,6)],20,2,2,20,1,[(20,7)]⟩ .leaf .leaf) (.node 1033 ⟨3,[(21,3)],21,2,2,21,1,[(21,1)]⟩ .leaf .leaf)) (.node 1037 ⟨3,[(21,7)],21,2,2,21,1,[(21,9)]⟩ (.node 1036 ⟨3,[(21,6)],21,2,2,21,1,[(21,7)]⟩ .leaf .leaf) .leaf)) (.node 1053 ⟨3,[(23,3)],23,2,2,23,1,[(23,1)]⟩ (.node 1046 ⟨3,[(22,6)],22,2,2,22,1,[(22,7)]⟩ (.node 1044 ⟨3,[(22,4)],22,2,2,22,1,[(22,3)]⟩ .leaf .leaf) (.node 1047 ⟨3,[(22,7)],22,2,2,22,1,[(22,9)]⟩ .leaf .leaf)) (.node 1056 ⟨3,[(23,6)],23,2,2,23,1,[(23,7)]⟩ (.node 1054 ⟨3,[(23,4)],23,2,2,23,1,[(23,3)]⟩ .leaf .leaf) .leaf))) (.node 1076 ⟨3,[(25,6)],25,2,2,25,1,[(25,7)]⟩ (.node 1067 ⟨3,[(24,7)],24,2,2,24,1,[(24,9)]⟩ (.node 1064 ⟨3,[(24,4)],24,2,2,24,1,[(24,3)]⟩ (.node 1063 ⟨3,[(24,3)],24,2,2,24,1,[(24,1)]⟩ .leaf .leaf) (.node 1066 ⟨3,[(24,6)],24,2,2,24,1,[(24,7)]⟩ .leaf .leaf)) (.node 1074 ⟨3,[(25,4)],25,2,2,25,1,[(25,3)]⟩ (.node 1073 ⟨3,[(25,3)],25,2,2,25,1,[(25,1)]⟩ .leaf .leaf) .leaf)) (.node 1086 ⟨3,[(26,6)],26,2,2,26,1,[(26,7)]⟩ (.node 1083 ⟨3,[(26,3)],26,2,2,26,1,[(26,1)]⟩ (.node 1077 ⟨3,[(25,7)],25,2,2,25,1,[(25,9)]⟩ .leaf .leaf) (.node 1084 ⟨3,[(26,4)],26,2,2,26,1,[(26,3)]⟩ .leaf .leaf)) (.node 1093 ⟨3,[(27,3)],27,2,2,27,1,[(27,1)]⟩ (.node 1087 ⟨3,[(26,7)],26,2,2,26,1,[(26,9)]⟩ .leaf .leaf) .leaf))))))
private def tnaf2W3UpReg1_L_R : TUpBst := (.node 1244 ⟨4,[(14,4)],14,2,2,14,3,[(14,3)]⟩ (.node 1174 ⟨4,[(7,4)],7,2,2,7,3,[(7,3)]⟩ (.node 1137 ⟨4,[(3,7)],3,2,2,3,3,[(3,9)]⟩ (.node 1123 ⟨4,[(2,3)],2,2,2,2,3,[(2,1)]⟩ (.node 1104 ⟨3,[(28,4)],28,2,2,28,1,[(28,3)]⟩ (.node 1097 ⟨3,[(27,7)],27,2,2,27,1,[(27,9)]⟩ (.node 1096 ⟨3,[(27,6)],27,2,2,27,1,[(27,7)]⟩ .leaf .leaf) (.node 1103 ⟨3,[(28,3)],28,2,2,28,1,[(28,1)]⟩ .leaf .leaf)) (.node 1107 ⟨3,[(28,7)],28,2,2,28,1,[(28,9)]⟩ (.node 1106 ⟨3,[(28,6)],28,2,2,28,1,[(28,7)]⟩ .leaf .leaf) .leaf)) (.node 1133 ⟨4,[(3,3)],3,2,2,3,3,[(3,1)]⟩ (.node 1126 ⟨4,[(2,6)],2,2,2,2,3,[(2,7)]⟩ (.node 1124 ⟨4,[(2,4)],2,2,2,2,3,[(2,3)]⟩ .leaf .leaf) (.node 1127 ⟨4,[(2,7)],2,2,2,2,3,[(2,9)]⟩ .leaf .leaf)) (.node 1136 ⟨4,[(3,6)],3,2,2,3,3,[(3,7)]⟩ (.node 1134 ⟨4,[(3,4)],3,2,2,3,3,[(3,3)]⟩ .leaf .leaf) .leaf))) (.node 1156 ⟨4,[(5,6)],5,2,2,5,3,[(5,7)]⟩ (.node 1147 ⟨4,[(4,7)],4,2,2,4,3,[(4,9)]⟩ (.node 1144 ⟨4,[(4,4)],4,2,2,4,3,[(4,3)]⟩ (.node 1143 ⟨4,[(4,3)],4,2,2,4,3,[(4,1)]⟩ .leaf .leaf) (.node 1146 ⟨4,[(4,6)],4,2,2,4,3,[(4,7)]⟩ .leaf .leaf)) (.node 1154 ⟨4,[(5,4)],5,2,2,5,3,[(5,3)]⟩ (.node 1153 ⟨4,[(5,3)],5,2,2,5,3,[(5,1)]⟩ .leaf .leaf) .leaf)) (.node 1166 ⟨4,[(6,6)],6,2,2,6,3,[(6,7)]⟩ (.node 1163 ⟨4,[(6,3)],6,2,2,6,3,[(6,1)]⟩ (.node 1157 ⟨4,[(5,7)],5,2,2,5,3,[(5,9)]⟩ .leaf .leaf) (.node 1164 ⟨4,[(6,4)],6,2,2,6,3,[(6,3)]⟩ .leaf .leaf)) (.node 1173 ⟨4,[(7,3)],7,2,2,7,3,[(7,1)]⟩ (.node 1167 ⟨4,[(6,7)],6,2,2,6,3,[(6,9)]⟩ .leaf .leaf) .leaf)))) (.node 1207 ⟨4,[(10,7)],10,2,2,10,3,[(10,9)]⟩ (.node 1193 ⟨4,[(9,3)],9,2,2,9,3,[(9,1)]⟩ (.node 1184 ⟨4,[(8,4)],8,2,2,8,3,[(8,3)]⟩ (.node 1177 ⟨4,[(7,7)],7,2,2,7,3,[(7,9)]⟩ (.node 1176 ⟨4,[(7,6)],7,2,2,7,3,[(7,7)]⟩ .leaf .leaf) (.node 1183 ⟨4,[(8,3)],8,2,2,8,3,[(8,1)]⟩ .leaf .leaf)) (.node 1187 ⟨4,[(8,7)],8,2,2,8,3,[(8,9)]⟩ (.node 1186 ⟨4,[(8,6)],8,2,2,8,3,[(8,7)]⟩ .leaf .leaf) .leaf)) (.node 1203 ⟨4,[(10,3)],10,2,2,10,3,[(10,1)]⟩ (.node 1196 ⟨4,[(9,6)],9,2,2,9,3,[(9,7)]⟩ (.node 1194 ⟨4,[(9,4)],9,2,2,9,3,[(9,3)]⟩ .leaf .leaf) (.node 1197 ⟨4,[(9,7)],9,2,2,9,3,[(9,9)]⟩ .leaf .leaf)) (.node 1206 ⟨4,[(10,6)],10,2,2,10,3,[(10,7)]⟩ (.node 1204 ⟨4,[(10,4)],10,2,2,10,3,[(10,3)]⟩ .leaf .leaf) .leaf))) (.node 1226 ⟨4,[(12,6)],12,2,2,12,3,[(12,7)]⟩ (.node 1217 ⟨4,[(11,7)],11,2,2,11,3,[(11,9)]⟩ (.node 1214 ⟨4,[(11,4)],11,2,2,11,3,[(11,3)]⟩ (.node 1213 ⟨4,[(11,3)],11,2,2,11,3,[(11,1)]⟩ .leaf .leaf) (.node 1216 ⟨4,[(11,6)],11,2,2,11,3,[(11,7)]⟩ .leaf .leaf)) (.node 1224 ⟨4,[(12,4)],12,2,2,12,3,[(12,3)]⟩ (.node 1223 ⟨4,[(12,3)],12,2,2,12,3,[(12,1)]⟩ .leaf .leaf) .leaf)) (.node 1236 ⟨4,[(13,6)],13,2,2,13,3,[(13,7)]⟩ (.node 1233 ⟨4,[(13,3)],13,2,2,13,3,[(13,1)]⟩ (.node 1227 ⟨4,[(12,7)],12,2,2,12,3,[(12,9)]⟩ .leaf .leaf) (.node 1234 ⟨4,[(13,4)],13,2,2,13,3,[(13,3)]⟩ .leaf .leaf)) (.node 1243 ⟨4,[(14,3)],14,2,2,14,3,[(14,1)]⟩ (.node 1237 ⟨4,[(13,7)],13,2,2,13,3,[(13,9)]⟩ .leaf .leaf) .leaf))))) (.node 1314 ⟨4,[(21,4)],21,2,2,21,3,[(21,3)]⟩ (.node 1277 ⟨4,[(17,7)],17,2,2,17,3,[(17,9)]⟩ (.node 1263 ⟨4,[(16,3)],16,2,2,16,3,[(16,1)]⟩ (.node 1254 ⟨4,[(15,4)],15,2,2,15,3,[(15,3)]⟩ (.node 1247 ⟨4,[(14,7)],14,2,2,14,3,[(14,9)]⟩ (.node 1246 ⟨4,[(14,6)],14,2,2,14,3,[(14,7)]⟩ .leaf .leaf) (.node 1253 ⟨4,[(15,3)],15,2,2,15,3,[(15,1)]⟩ .leaf .leaf)) (.node 1257 ⟨4,[(15,7)],15,2,2,15,3,[(15,9)]⟩ (.node 1256 ⟨4,[(15,6)],15,2,2,15,3,[(15,7)]⟩ .leaf .leaf) .leaf)) (.node 1273 ⟨4,[(17,3)],17,2,2,17,3,[(17,1)]⟩ (.node 1266 ⟨4,[(16,6)],16,2,2,16,3,[(16,7)]⟩ (.node 1264 ⟨4,[(16,4)],16,2,2,16,3,[(16,3)]⟩ .leaf .leaf) (.node 1267 ⟨4,[(16,7)],16,2,2,16,3,[(16,9)]⟩ .leaf .leaf)) (.node 1276 ⟨4,[(17,6)],17,2,2,17,3,[(17,7)]⟩ (.node 1274 ⟨4,[(17,4)],17,2,2,17,3,[(17,3)]⟩ .leaf .leaf) .leaf))) (.node 1296 ⟨4,[(19,6)],19,2,2,19,3,[(19,7)]⟩ (.node 1287 ⟨4,[(18,7)],18,2,2,18,3,[(18,9)]⟩ (.node 1284 ⟨4,[(18,4)],18,2,2,18,3,[(18,3)]⟩ (.node 1283 ⟨4,[(18,3)],18,2,2,18,3,[(18,1)]⟩ .leaf .leaf) (.node 1286 ⟨4,[(18,6)],18,2,2,18,3,[(18,7)]⟩ .leaf .leaf)) (.node 1294 ⟨4,[(19,4)],19,2,2,19,3,[(19,3)]⟩ (.node 1293 ⟨4,[(19,3)],19,2,2,19,3,[(19,1)]⟩ .leaf .leaf) .leaf)) (.node 1306 ⟨4,[(20,6)],20,2,2,20,3,[(20,7)]⟩ (.node 1303 ⟨4,[(20,3)],20,2,2,20,3,[(20,1)]⟩ (.node 1297 ⟨4,[(19,7)],19,2,2,19,3,[(19,9)]⟩ .leaf .leaf) (.node 1304 ⟨4,[(20,4)],20,2,2,20,3,[(20,3)]⟩ .leaf .leaf)) (.node 1313 ⟨4,[(21,3)],21,2,2,21,3,[(21,1)]⟩ (.node 1307 ⟨4,[(20,7)],20,2,2,20,3,[(20,9)]⟩ .leaf .leaf) .leaf)))) (.node 1347 ⟨4,[(24,7)],24,2,2,24,3,[(24,9)]⟩ (.node 1333 ⟨4,[(23,3)],23,2,2,23,3,[(23,1)]⟩ (.node 1324 ⟨4,[(22,4)],22,2,2,22,3,[(22,3)]⟩ (.node 1317 ⟨4,[(21,7)],21,2,2,21,3,[(21,9)]⟩ (.node 1316 ⟨4,[(21,6)],21,2,2,21,3,[(21,7)]⟩ .leaf .leaf) (.node 1323 ⟨4,[(22,3)],22,2,2,22,3,[(22,1)]⟩ .leaf .leaf)) (.node 1327 ⟨4,[(22,7)],22,2,2,22,3,[(22,9)]⟩ (.node 1326 ⟨4,[(22,6)],22,2,2,22,3,[(22,7)]⟩ .leaf .leaf) .leaf)) (.node 1343 ⟨4,[(24,3)],24,2,2,24,3,[(24,1)]⟩ (.node 1336 ⟨4,[(23,6)],23,2,2,23,3,[(23,7)]⟩ (.node 1334 ⟨4,[(23,4)],23,2,2,23,3,[(23,3)]⟩ .leaf .leaf) (.node 1337 ⟨4,[(23,7)],23,2,2,23,3,[(23,9)]⟩ .leaf .leaf)) (.node 1346 ⟨4,[(24,6)],24,2,2,24,3,[(24,7)]⟩ (.node 1344 ⟨4,[(24,4)],24,2,2,24,3,[(24,3)]⟩ .leaf .leaf) .leaf))) (.node 1366 ⟨4,[(26,6)],26,2,2,26,3,[(26,7)]⟩ (.node 1357 ⟨4,[(25,7)],25,2,2,25,3,[(25,9)]⟩ (.node 1354 ⟨4,[(25,4)],25,2,2,25,3,[(25,3)]⟩ (.node 1353 ⟨4,[(25,3)],25,2,2,25,3,[(25,1)]⟩ .leaf .leaf) (.node 1356 ⟨4,[(25,6)],25,2,2,25,3,[(25,7)]⟩ .leaf .leaf)) (.node 1364 ⟨4,[(26,4)],26,2,2,26,3,[(26,3)]⟩ (.node 1363 ⟨4,[(26,3)],26,2,2,26,3,[(26,1)]⟩ .leaf .leaf) .leaf)) (.node 1376 ⟨4,[(27,6)],27,2,2,27,3,[(27,7)]⟩ (.node 1373 ⟨4,[(27,3)],27,2,2,27,3,[(27,1)]⟩ (.node 1367 ⟨4,[(26,7)],26,2,2,26,3,[(26,9)]⟩ .leaf .leaf) (.node 1374 ⟨4,[(27,4)],27,2,2,27,3,[(27,3)]⟩ .leaf .leaf)) (.node 1383 ⟨4,[(28,3)],28,2,2,28,3,[(28,1)]⟩ (.node 1377 ⟨4,[(27,7)],27,2,2,27,3,[(27,9)]⟩ .leaf .leaf) .leaf))))))
private def tnaf2W3UpReg1_R_L : TUpBst := (.node 1814 ⟨6,[(15,4)],15,2,2,15,7,[(15,3)]⟩ (.node 1744 ⟨6,[(8,4)],8,2,2,8,7,[(8,3)]⟩ (.node 1707 ⟨6,[(4,7)],4,2,2,4,7,[(4,9)]⟩ (.node 1693 ⟨6,[(3,3)],3,2,2,3,7,[(3,1)]⟩ (.node 1684 ⟨6,[(2,4)],2,2,2,2,7,[(2,3)]⟩ (.node 1387 ⟨4,[(28,7)],28,2,2,28,3,[(28,9)]⟩ (.node 1386 ⟨4,[(28,6)],28,2,2,28,3,[(28,7)]⟩ .leaf .leaf) (.node 1683 ⟨6,[(2,3)],2,2,2,2,7,[(2,1)]⟩ .leaf .leaf)) (.node 1687 ⟨6,[(2,7)],2,2,2,2,7,[(2,9)]⟩ (.node 1686 ⟨6,[(2,6)],2,2,2,2,7,[(2,7)]⟩ .leaf .leaf) .leaf)) (.node 1703 ⟨6,[(4,3)],4,2,2,4,7,[(4,1)]⟩ (.node 1696 ⟨6,[(3,6)],3,2,2,3,7,[(3,7)]⟩ (.node 1694 ⟨6,[(3,4)],3,2,2,3,7,[(3,3)]⟩ .leaf .leaf) (.node 1697 ⟨6,[(3,7)],3,2,2,3,7,[(3,9)]⟩ .leaf .leaf)) (.node 1706 ⟨6,[(4,6)],4,2,2,4,7,[(4,7)]⟩ (.node 1704 ⟨6,[(4,4)],4,2,2,4,7,[(4,3)]⟩ .leaf .leaf) .leaf))) (.node 1726 ⟨6,[(6,6)],6,2,2,6,7,[(6,7)]⟩ (.node 1717 ⟨6,[(5,7)],5,2,2,5,7,[(5,9)]⟩ (.node 1714 ⟨6,[(5,4)],5,2,2,5,7,[(5,3)]⟩ (.node 1713 ⟨6,[(5,3)],5,2,2,5,7,[(5,1)]⟩ .leaf .leaf) (.node 1716 ⟨6,[(5,6)],5,2,2,5,7,[(5,7)]⟩ .leaf .leaf)) (.node 1724 ⟨6,[(6,4)],6,2,2,6,7,[(6,3)]⟩ (.node 1723 ⟨6,[(6,3)],6,2,2,6,7,[(6,1)]⟩ .leaf .leaf) .leaf)) (.node 1736 ⟨6,[(7,6)],7,2,2,7,7,[(7,7)]⟩ (.node 1733 ⟨6,[(7,3)],7,2,2,7,7,[(7,1)]⟩ (.node 1727 ⟨6,[(6,7)],6,2,2,6,7,[(6,9)]⟩ .leaf .leaf) (.node 1734 ⟨6,[(7,4)],7,2,2,7,7,[(7,3)]⟩ .leaf .leaf)) (.node 1743 ⟨6,[(8,3)],8,2,2,8,7,[(8,1)]⟩ (.node 1737 ⟨6,[(7,7)],7,2,2,7,7,[(7,9)]⟩ .leaf .leaf) .leaf)))) (.node 1777 ⟨6,[(11,7)],11,2,2,11,7,[(11,9)]⟩ (.node 1763 ⟨6,[(10,3)],10,2,2,10,7,[(10,1)]⟩ (.node 1754 ⟨6,[(9,4)],9,2,2,9,7,[(9,3)]⟩ (.node 1747 ⟨6,[(8,7)],8,2,2,8,7,[(8,9)]⟩ (.node 1746 ⟨6,[(8,6)],8,2,2,8,7,[(8,7)]⟩ .leaf .leaf) (.node 1753 ⟨6,[(9,3)],9,2,2,9,7,[(9,1)]⟩ .leaf .leaf)) (.node 1757 ⟨6,[(9,7)],9,2,2,9,7,[(9,9)]⟩ (.node 1756 ⟨6,[(9,6)],9,2,2,9,7,[(9,7)]⟩ .leaf .leaf) .leaf)) (.node 1773 ⟨6,[(11,3)],11,2,2,11,7,[(11,1)]⟩ (.node 1766 ⟨6,[(10,6)],10,2,2,10,7,[(10,7)]⟩ (.node 1764 ⟨6,[(10,4)],10,2,2,10,7,[(10,3)]⟩ .leaf .leaf) (.node 1767 ⟨6,[(10,7)],10,2,2,10,7,[(10,9)]⟩ .leaf .leaf)) (.node 1776 ⟨6,[(11,6)],11,2,2,11,7,[(11,7)]⟩ (.node 1774 ⟨6,[(11,4)],11,2,2,11,7,[(11,3)]⟩ .leaf .leaf) .leaf))) (.node 1796 ⟨6,[(13,6)],13,2,2,13,7,[(13,7)]⟩ (.node 1787 ⟨6,[(12,7)],12,2,2,12,7,[(12,9)]⟩ (.node 1784 ⟨6,[(12,4)],12,2,2,12,7,[(12,3)]⟩ (.node 1783 ⟨6,[(12,3)],12,2,2,12,7,[(12,1)]⟩ .leaf .leaf) (.node 1786 ⟨6,[(12,6)],12,2,2,12,7,[(12,7)]⟩ .leaf .leaf)) (.node 1794 ⟨6,[(13,4)],13,2,2,13,7,[(13,3)]⟩ (.node 1793 ⟨6,[(13,3)],13,2,2,13,7,[(13,1)]⟩ .leaf .leaf) .leaf)) (.node 1806 ⟨6,[(14,6)],14,2,2,14,7,[(14,7)]⟩ (.node 1803 ⟨6,[(14,3)],14,2,2,14,7,[(14,1)]⟩ (.node 1797 ⟨6,[(13,7)],13,2,2,13,7,[(13,9)]⟩ .leaf .leaf) (.node 1804 ⟨6,[(14,4)],14,2,2,14,7,[(14,3)]⟩ .leaf .leaf)) (.node 1813 ⟨6,[(15,3)],15,2,2,15,7,[(15,1)]⟩ (.node 1807 ⟨6,[(14,7)],14,2,2,14,7,[(14,9)]⟩ .leaf .leaf) .leaf))))) (.node 1884 ⟨6,[(22,4)],22,2,2,22,7,[(22,3)]⟩ (.node 1847 ⟨6,[(18,7)],18,2,2,18,7,[(18,9)]⟩ (.node 1833 ⟨6,[(17,3)],17,2,2,17,7,[(17,1)]⟩ (.node 1824 ⟨6,[(16,4)],16,2,2,16,7,[(16,3)]⟩ (.node 1817 ⟨6,[(15,7)],15,2,2,15,7,[(15,9)]⟩ (.node 1816 ⟨6,[(15,6)],15,2,2,15,7,[(15,7)]⟩ .leaf .leaf) (.node 1823 ⟨6,[(16,3)],16,2,2,16,7,[(16,1)]⟩ .leaf .leaf)) (.node 1827 ⟨6,[(16,7)],16,2,2,16,7,[(16,9)]⟩ (.node 1826 ⟨6,[(16,6)],16,2,2,16,7,[(16,7)]⟩ .leaf .leaf) .leaf)) (.node 1843 ⟨6,[(18,3)],18,2,2,18,7,[(18,1)]⟩ (.node 1836 ⟨6,[(17,6)],17,2,2,17,7,[(17,7)]⟩ (.node 1834 ⟨6,[(17,4)],17,2,2,17,7,[(17,3)]⟩ .leaf .leaf) (.node 1837 ⟨6,[(17,7)],17,2,2,17,7,[(17,9)]⟩ .leaf .leaf)) (.node 1846 ⟨6,[(18,6)],18,2,2,18,7,[(18,7)]⟩ (.node 1844 ⟨6,[(18,4)],18,2,2,18,7,[(18,3)]⟩ .leaf .leaf) .leaf))) (.node 1866 ⟨6,[(20,6)],20,2,2,20,7,[(20,7)]⟩ (.node 1857 ⟨6,[(19,7)],19,2,2,19,7,[(19,9)]⟩ (.node 1854 ⟨6,[(19,4)],19,2,2,19,7,[(19,3)]⟩ (.node 1853 ⟨6,[(19,3)],19,2,2,19,7,[(19,1)]⟩ .leaf .leaf) (.node 1856 ⟨6,[(19,6)],19,2,2,19,7,[(19,7)]⟩ .leaf .leaf)) (.node 1864 ⟨6,[(20,4)],20,2,2,20,7,[(20,3)]⟩ (.node 1863 ⟨6,[(20,3)],20,2,2,20,7,[(20,1)]⟩ .leaf .leaf) .leaf)) (.node 1876 ⟨6,[(21,6)],21,2,2,21,7,[(21,7)]⟩ (.node 1873 ⟨6,[(21,3)],21,2,2,21,7,[(21,1)]⟩ (.node 1867 ⟨6,[(20,7)],20,2,2,20,7,[(20,9)]⟩ .leaf .leaf) (.node 1874 ⟨6,[(21,4)],21,2,2,21,7,[(21,3)]⟩ .leaf .leaf)) (.node 1883 ⟨6,[(22,3)],22,2,2,22,7,[(22,1)]⟩ (.node 1877 ⟨6,[(21,7)],21,2,2,21,7,[(21,9)]⟩ .leaf .leaf) .leaf)))) (.node 1917 ⟨6,[(25,7)],25,2,2,25,7,[(25,9)]⟩ (.node 1903 ⟨6,[(24,3)],24,2,2,24,7,[(24,1)]⟩ (.node 1894 ⟨6,[(23,4)],23,2,2,23,7,[(23,3)]⟩ (.node 1887 ⟨6,[(22,7)],22,2,2,22,7,[(22,9)]⟩ (.node 1886 ⟨6,[(22,6)],22,2,2,22,7,[(22,7)]⟩ .leaf .leaf) (.node 1893 ⟨6,[(23,3)],23,2,2,23,7,[(23,1)]⟩ .leaf .leaf)) (.node 1897 ⟨6,[(23,7)],23,2,2,23,7,[(23,9)]⟩ (.node 1896 ⟨6,[(23,6)],23,2,2,23,7,[(23,7)]⟩ .leaf .leaf) .leaf)) (.node 1913 ⟨6,[(25,3)],25,2,2,25,7,[(25,1)]⟩ (.node 1906 ⟨6,[(24,6)],24,2,2,24,7,[(24,7)]⟩ (.node 1904 ⟨6,[(24,4)],24,2,2,24,7,[(24,3)]⟩ .leaf .leaf) (.node 1907 ⟨6,[(24,7)],24,2,2,24,7,[(24,9)]⟩ .leaf .leaf)) (.node 1916 ⟨6,[(25,6)],25,2,2,25,7,[(25,7)]⟩ (.node 1914 ⟨6,[(25,4)],25,2,2,25,7,[(25,3)]⟩ .leaf .leaf) .leaf))) (.node 1936 ⟨6,[(27,6)],27,2,2,27,7,[(27,7)]⟩ (.node 1927 ⟨6,[(26,7)],26,2,2,26,7,[(26,9)]⟩ (.node 1924 ⟨6,[(26,4)],26,2,2,26,7,[(26,3)]⟩ (.node 1923 ⟨6,[(26,3)],26,2,2,26,7,[(26,1)]⟩ .leaf .leaf) (.node 1926 ⟨6,[(26,6)],26,2,2,26,7,[(26,7)]⟩ .leaf .leaf)) (.node 1934 ⟨6,[(27,4)],27,2,2,27,7,[(27,3)]⟩ (.node 1933 ⟨6,[(27,3)],27,2,2,27,7,[(27,1)]⟩ .leaf .leaf) .leaf)) (.node 1946 ⟨6,[(28,6)],28,2,2,28,7,[(28,7)]⟩ (.node 1943 ⟨6,[(28,3)],28,2,2,28,7,[(28,1)]⟩ (.node 1937 ⟨6,[(27,7)],27,2,2,27,7,[(27,9)]⟩ .leaf .leaf) (.node 1944 ⟨6,[(28,4)],28,2,2,28,7,[(28,3)]⟩ .leaf .leaf)) (.node 1963 ⟨7,[(2,3)],2,2,2,2,9,[(2,1)]⟩ (.node 1947 ⟨6,[(28,7)],28,2,2,28,7,[(28,9)]⟩ .leaf .leaf) .leaf))))))
private def tnaf2W3UpReg1_R_R : TUpBst := (.node 2104 ⟨7,[(16,4)],16,2,2,16,9,[(16,3)]⟩ (.node 2034 ⟨7,[(9,4)],9,2,2,9,9,[(9,3)]⟩ (.node 1997 ⟨7,[(5,7)],5,2,2,5,9,[(5,9)]⟩ (.node 1983 ⟨7,[(4,3)],4,2,2,4,9,[(4,1)]⟩ (.node 1974 ⟨7,[(3,4)],3,2,2,3,9,[(3,3)]⟩ (.node 1967 ⟨7,[(2,7)],2,2,2,2,9,[(2,9)]⟩ (.node 1966 ⟨7,[(2,6)],2,2,2,2,9,[(2,7)]⟩ .leaf .leaf) (.node 1973 ⟨7,[(3,3)],3,2,2,3,9,[(3,1)]⟩ .leaf .leaf)) (.node 1977 ⟨7,[(3,7)],3,2,2,3,9,[(3,9)]⟩ (.node 1976 ⟨7,[(3,6)],3,2,2,3,9,[(3,7)]⟩ .leaf .leaf) .leaf)) (.node 1993 ⟨7,[(5,3)],5,2,2,5,9,[(5,1)]⟩ (.node 1986 ⟨7,[(4,6)],4,2,2,4,9,[(4,7)]⟩ (.node 1984 ⟨7,[(4,4)],4,2,2,4,9,[(4,3)]⟩ .leaf .leaf) (.node 1987 ⟨7,[(4,7)],4,2,2,4,9,[(4,9)]⟩ .leaf .leaf)) (.node 1996 ⟨7,[(5,6)],5,2,2,5,9,[(5,7)]⟩ (.node 1994 ⟨7,[(5,4)],5,2,2,5,9,[(5,3)]⟩ .leaf .leaf) .leaf))) (.node 2016 ⟨7,[(7,6)],7,2,2,7,9,[(7,7)]⟩ (.node 2007 ⟨7,[(6,7)],6,2,2,6,9,[(6,9)]⟩ (.node 2004 ⟨7,[(6,4)],6,2,2,6,9,[(6,3)]⟩ (.node 2003 ⟨7,[(6,3)],6,2,2,6,9,[(6,1)]⟩ .leaf .leaf) (.node 2006 ⟨7,[(6,6)],6,2,2,6,9,[(6,7)]⟩ .leaf .leaf)) (.node 2014 ⟨7,[(7,4)],7,2,2,7,9,[(7,3)]⟩ (.node 2013 ⟨7,[(7,3)],7,2,2,7,9,[(7,1)]⟩ .leaf .leaf) .leaf)) (.node 2026 ⟨7,[(8,6)],8,2,2,8,9,[(8,7)]⟩ (.node 2023 ⟨7,[(8,3)],8,2,2,8,9,[(8,1)]⟩ (.node 2017 ⟨7,[(7,7)],7,2,2,7,9,[(7,9)]⟩ .leaf .leaf) (.node 2024 ⟨7,[(8,4)],8,2,2,8,9,[(8,3)]⟩ .leaf .leaf)) (.node 2033 ⟨7,[(9,3)],9,2,2,9,9,[(9,1)]⟩ (.node 2027 ⟨7,[(8,7)],8,2,2,8,9,[(8,9)]⟩ .leaf .leaf) .leaf)))) (.node 2067 ⟨7,[(12,7)],12,2,2,12,9,[(12,9)]⟩ (.node 2053 ⟨7,[(11,3)],11,2,2,11,9,[(11,1)]⟩ (.node 2044 ⟨7,[(10,4)],10,2,2,10,9,[(10,3)]⟩ (.node 2037 ⟨7,[(9,7)],9,2,2,9,9,[(9,9)]⟩ (.node 2036 ⟨7,[(9,6)],9,2,2,9,9,[(9,7)]⟩ .leaf .leaf) (.node 2043 ⟨7,[(10,3)],10,2,2,10,9,[(10,1)]⟩ .leaf .leaf)) (.node 2047 ⟨7,[(10,7)],10,2,2,10,9,[(10,9)]⟩ (.node 2046 ⟨7,[(10,6)],10,2,2,10,9,[(10,7)]⟩ .leaf .leaf) .leaf)) (.node 2063 ⟨7,[(12,3)],12,2,2,12,9,[(12,1)]⟩ (.node 2056 ⟨7,[(11,6)],11,2,2,11,9,[(11,7)]⟩ (.node 2054 ⟨7,[(11,4)],11,2,2,11,9,[(11,3)]⟩ .leaf .leaf) (.node 2057 ⟨7,[(11,7)],11,2,2,11,9,[(11,9)]⟩ .leaf .leaf)) (.node 2066 ⟨7,[(12,6)],12,2,2,12,9,[(12,7)]⟩ (.node 2064 ⟨7,[(12,4)],12,2,2,12,9,[(12,3)]⟩ .leaf .leaf) .leaf))) (.node 2086 ⟨7,[(14,6)],14,2,2,14,9,[(14,7)]⟩ (.node 2077 ⟨7,[(13,7)],13,2,2,13,9,[(13,9)]⟩ (.node 2074 ⟨7,[(13,4)],13,2,2,13,9,[(13,3)]⟩ (.node 2073 ⟨7,[(13,3)],13,2,2,13,9,[(13,1)]⟩ .leaf .leaf) (.node 2076 ⟨7,[(13,6)],13,2,2,13,9,[(13,7)]⟩ .leaf .leaf)) (.node 2084 ⟨7,[(14,4)],14,2,2,14,9,[(14,3)]⟩ (.node 2083 ⟨7,[(14,3)],14,2,2,14,9,[(14,1)]⟩ .leaf .leaf) .leaf)) (.node 2096 ⟨7,[(15,6)],15,2,2,15,9,[(15,7)]⟩ (.node 2093 ⟨7,[(15,3)],15,2,2,15,9,[(15,1)]⟩ (.node 2087 ⟨7,[(14,7)],14,2,2,14,9,[(14,9)]⟩ .leaf .leaf) (.node 2094 ⟨7,[(15,4)],15,2,2,15,9,[(15,3)]⟩ .leaf .leaf)) (.node 2103 ⟨7,[(16,3)],16,2,2,16,9,[(16,1)]⟩ (.node 2097 ⟨7,[(15,7)],15,2,2,15,9,[(15,9)]⟩ .leaf .leaf) .leaf))))) (.node 2174 ⟨7,[(23,4)],23,2,2,23,9,[(23,3)]⟩ (.node 2137 ⟨7,[(19,7)],19,2,2,19,9,[(19,9)]⟩ (.node 2123 ⟨7,[(18,3)],18,2,2,18,9,[(18,1)]⟩ (.node 2114 ⟨7,[(17,4)],17,2,2,17,9,[(17,3)]⟩ (.node 2107 ⟨7,[(16,7)],16,2,2,16,9,[(16,9)]⟩ (.node 2106 ⟨7,[(16,6)],16,2,2,16,9,[(16,7)]⟩ .leaf .leaf) (.node 2113 ⟨7,[(17,3)],17,2,2,17,9,[(17,1)]⟩ .leaf .leaf)) (.node 2117 ⟨7,[(17,7)],17,2,2,17,9,[(17,9)]⟩ (.node 2116 ⟨7,[(17,6)],17,2,2,17,9,[(17,7)]⟩ .leaf .leaf) .leaf)) (.node 2133 ⟨7,[(19,3)],19,2,2,19,9,[(19,1)]⟩ (.node 2126 ⟨7,[(18,6)],18,2,2,18,9,[(18,7)]⟩ (.node 2124 ⟨7,[(18,4)],18,2,2,18,9,[(18,3)]⟩ .leaf .leaf) (.node 2127 ⟨7,[(18,7)],18,2,2,18,9,[(18,9)]⟩ .leaf .leaf)) (.node 2136 ⟨7,[(19,6)],19,2,2,19,9,[(19,7)]⟩ (.node 2134 ⟨7,[(19,4)],19,2,2,19,9,[(19,3)]⟩ .leaf .leaf) .leaf))) (.node 2156 ⟨7,[(21,6)],21,2,2,21,9,[(21,7)]⟩ (.node 2147 ⟨7,[(20,7)],20,2,2,20,9,[(20,9)]⟩ (.node 2144 ⟨7,[(20,4)],20,2,2,20,9,[(20,3)]⟩ (.node 2143 ⟨7,[(20,3)],20,2,2,20,9,[(20,1)]⟩ .leaf .leaf) (.node 2146 ⟨7,[(20,6)],20,2,2,20,9,[(20,7)]⟩ .leaf .leaf)) (.node 2154 ⟨7,[(21,4)],21,2,2,21,9,[(21,3)]⟩ (.node 2153 ⟨7,[(21,3)],21,2,2,21,9,[(21,1)]⟩ .leaf .leaf) .leaf)) (.node 2166 ⟨7,[(22,6)],22,2,2,22,9,[(22,7)]⟩ (.node 2163 ⟨7,[(22,3)],22,2,2,22,9,[(22,1)]⟩ (.node 2157 ⟨7,[(21,7)],21,2,2,21,9,[(21,9)]⟩ .leaf .leaf) (.node 2164 ⟨7,[(22,4)],22,2,2,22,9,[(22,3)]⟩ .leaf .leaf)) (.node 2173 ⟨7,[(23,3)],23,2,2,23,9,[(23,1)]⟩ (.node 2167 ⟨7,[(22,7)],22,2,2,22,9,[(22,9)]⟩ .leaf .leaf) .leaf)))) (.node 2207 ⟨7,[(26,7)],26,2,2,26,9,[(26,9)]⟩ (.node 2193 ⟨7,[(25,3)],25,2,2,25,9,[(25,1)]⟩ (.node 2184 ⟨7,[(24,4)],24,2,2,24,9,[(24,3)]⟩ (.node 2177 ⟨7,[(23,7)],23,2,2,23,9,[(23,9)]⟩ (.node 2176 ⟨7,[(23,6)],23,2,2,23,9,[(23,7)]⟩ .leaf .leaf) (.node 2183 ⟨7,[(24,3)],24,2,2,24,9,[(24,1)]⟩ .leaf .leaf)) (.node 2187 ⟨7,[(24,7)],24,2,2,24,9,[(24,9)]⟩ (.node 2186 ⟨7,[(24,6)],24,2,2,24,9,[(24,7)]⟩ .leaf .leaf) .leaf)) (.node 2203 ⟨7,[(26,3)],26,2,2,26,9,[(26,1)]⟩ (.node 2196 ⟨7,[(25,6)],25,2,2,25,9,[(25,7)]⟩ (.node 2194 ⟨7,[(25,4)],25,2,2,25,9,[(25,3)]⟩ .leaf .leaf) (.node 2197 ⟨7,[(25,7)],25,2,2,25,9,[(25,9)]⟩ .leaf .leaf)) (.node 2206 ⟨7,[(26,6)],26,2,2,26,9,[(26,7)]⟩ (.node 2204 ⟨7,[(26,4)],26,2,2,26,9,[(26,3)]⟩ .leaf .leaf) .leaf))) (.node 2226 ⟨7,[(28,6)],28,2,2,28,9,[(28,7)]⟩ (.node 2217 ⟨7,[(27,7)],27,2,2,27,9,[(27,9)]⟩ (.node 2214 ⟨7,[(27,4)],27,2,2,27,9,[(27,3)]⟩ (.node 2213 ⟨7,[(27,3)],27,2,2,27,9,[(27,1)]⟩ .leaf .leaf) (.node 2216 ⟨7,[(27,6)],27,2,2,27,9,[(27,7)]⟩ .leaf .leaf)) (.node 2224 ⟨7,[(28,4)],28,2,2,28,9,[(28,3)]⟩ (.node 2223 ⟨7,[(28,3)],28,2,2,28,9,[(28,1)]⟩ .leaf .leaf) .leaf)) (.node 2524 ⟨9,[(2,4)],2,2,2,2,4,[(2,4)]⟩ (.node 2523 ⟨9,[(2,3)],2,2,2,3,4,[(3,4)]⟩ (.node 2227 ⟨7,[(28,7)],28,2,2,28,9,[(28,9)]⟩ .leaf .leaf) .leaf) (.node 2529 ⟨9,[(2,9)],2,2,2,4,4,[(4,6)]⟩ (.node 2526 ⟨9,[(2,6)],2,2,2,3,4,[(3,6)]⟩ .leaf .leaf) .leaf))))))
private def tnaf2W3UpReg1_L : TUpBst := (.node 1094 ⟨3,[(27,4)],27,2,2,27,1,[(27,3)]⟩ tnaf2W3UpReg1_L_L tnaf2W3UpReg1_L_R)
private def tnaf2W3UpReg1_R : TUpBst := (.node 1964 ⟨7,[(2,4)],2,2,2,2,9,[(2,3)]⟩ tnaf2W3UpReg1_R_L tnaf2W3UpReg1_R_R)
private def tnaf2W3UpReg1 : TUpBst := (.node 1384 ⟨4,[(28,4)],28,2,2,28,3,[(28,3)]⟩ tnaf2W3UpReg1_L tnaf2W3UpReg1_R)
private def tnaf2W3UpTop1_L : TUpBst := (.node 1096 ⟨3,[(27,6)],27,2,2,27,1,[(27,7)]⟩ (.node 956 ⟨3,[(13,6)],13,2,2,13,1,[(13,7)]⟩ (.node 886 ⟨3,[(6,6)],6,2,2,6,1,[(6,7)]⟩ (.node 847 ⟨3,[(2,7)],2,2,2,2,1,[(2,9)]⟩ (.node 286 ⟨1,[(2,6)],2,2,2,2,6,[(2,6)]⟩ (.node 7 ⟨7,[],0,1,1,0,9,[]⟩ (.node 6 ⟨6,[],0,1,1,0,7,[]⟩ .leaf .leaf) (.node 9 ⟨9,[],0,1,2,2,4,[(2,6)]⟩ .leaf .leaf)) (.node 846 ⟨3,[(2,6)],2,2,2,2,1,[(2,7)]⟩ (.node 287 ⟨1,[(2,7)],2,2,2,3,6,[(3,6)]⟩ .leaf .leaf) .leaf)) (.node 867 ⟨3,[(4,7)],4,2,2,4,1,[(4,9)]⟩ (.node 857 ⟨3,[(3,7)],3,2,2,3,1,[(3,9)]⟩ (.node 856 ⟨3,[(3,6)],3,2,2,3,1,[(3,7)]⟩ .leaf .leaf) (.node 866 ⟨3,[(4,6)],4,2,2,4,1,[(4,7)]⟩ .leaf .leaf)) (.node 877 ⟨3,[(5,7)],5,2,2,5,1,[(5,9)]⟩ (.node 876 ⟨3,[(5,6)],5,2,2,5,1,[(5,7)]⟩ .leaf .leaf) .leaf))) (.node 917 ⟨3,[(9,7)],9,2,2,9,1,[(9,9)]⟩ (.node 906 ⟨3,[(8,6)],8,2,2,8,1,[(8,7)]⟩ (.node 896 ⟨3,[(7,6)],7,2,2,7,1,[(7,7)]⟩ (.node 887 ⟨3,[(6,7)],6,2,2,6,1,[(6,9)]⟩ .leaf .leaf) (.node 897 ⟨3,[(7,7)],7,2,2,7,1,[(7,9)]⟩ .leaf .leaf)) (.node 916 ⟨3,[(9,6)],9,2,2,9,1,[(9,7)]⟩ (.node 907 ⟨3,[(8,7)],8,2,2,8,1,[(8,9)]⟩ .leaf .leaf) .leaf)) (.node 937 ⟨3,[(11,7)],11,2,2,11,1,[(11,9)]⟩ (.node 927 ⟨3,[(10,7)],10,2,2,10,1,[(10,9)]⟩ (.node 926 ⟨3,[(10,6)],10,2,2,10,1,[(10,7)]⟩ .leaf .leaf) (.node 936 ⟨3,[(11,6)],11,2,2,11,1,[(11,7)]⟩ .leaf .leaf)) (.node 947 ⟨3,[(12,7)],12,2,2,12,1,[(12,9)]⟩ (.node 946 ⟨3,[(12,6)],12,2,2,12,1,[(12,7)]⟩ .leaf .leaf) .leaf)))) (.node 1026 ⟨3,[(20,6)],20,2,2,20,1,[(20,7)]⟩ (.node 987 ⟨3,[(16,7)],16,2,2,16,1,[(16,9)]⟩ (.node 976 ⟨3,[(15,6)],15,2,2,15,1,[(15,7)]⟩ (.node 966 ⟨3,[(14,6)],14,2,2,14,1,[(14,7)]⟩ (.node 957 ⟨3,[(13,7)],13,2,2,13,1,[(13,9)]⟩ .leaf .leaf) (.node 967 ⟨3,[(14,7)],14,2,2,14,1,[(14,9)]⟩ .leaf .leaf)) (.node 986 ⟨3,[(16,6)],16,2,2,16,1,[(16,7)]⟩ (.node 977 ⟨3,[(15,7)],15,2,2,15,1,[(15,9)]⟩ .leaf .leaf) .leaf)) (.node 1007 ⟨3,[(18,7)],18,2,2,18,1,[(18,9)]⟩ (.node 997 ⟨3,[(17,7)],17,2,2,17,1,[(17,9)]⟩ (.node 996 ⟨3,[(17,6)],17,2,2,17,1,[(17,7)]⟩ .leaf .leaf) (.node 1006 ⟨3,[(18,6)],18,2,2,18,1,[(18,7)]⟩ .leaf .leaf)) (.node 1017 ⟨3,[(19,7)],19,2,2,19,1,[(19,9)]⟩ (.node 1016 ⟨3,[(19,6)],19,2,2,19,1,[(19,7)]⟩ .leaf .leaf) .leaf))) (.node 1057 ⟨3,[(23,7)],23,2,2,23,1,[(23,9)]⟩ (.node 1046 ⟨3,[(22,6)],22,2,2,22,1,[(22,7)]⟩ (.node 1036 ⟨3,[(21,6)],21,2,2,21,1,[(21,7)]⟩ (.node 1027 ⟨3,[(20,7)],20,2,2,20,1,[(20,9)]⟩ .leaf .leaf) (.node 1037 ⟨3,[(21,7)],21,2,2,21,1,[(21,9)]⟩ .leaf .leaf)) (.node 1056 ⟨3,[(23,6)],23,2,2,23,1,[(23,7)]⟩ (.node 1047 ⟨3,[(22,7)],22,2,2,22,1,[(22,9)]⟩ .leaf .leaf) .leaf)) (.node 1077 ⟨3,[(25,7)],25,2,2,25,1,[(25,9)]⟩ (.node 1067 ⟨3,[(24,7)],24,2,2,24,1,[(24,9)]⟩ (.node 1066 ⟨3,[(24,6)],24,2,2,24,1,[(24,7)]⟩ .leaf .leaf) (.node 1076 ⟨3,[(25,6)],25,2,2,25,1,[(25,7)]⟩ .leaf .leaf)) (.node 1087 ⟨3,[(26,7)],26,2,2,26,1,[(26,9)]⟩ (.node 1086 ⟨3,[(26,6)],26,2,2,26,1,[(26,7)]⟩ .leaf .leaf) .leaf))))) (.node 1246 ⟨4,[(14,6)],14,2,2,14,3,[(14,7)]⟩ (.node 1176 ⟨4,[(7,6)],7,2,2,7,3,[(7,7)]⟩ (.node 1137 ⟨4,[(3,7)],3,2,2,3,3,[(3,9)]⟩ (.node 1126 ⟨4,[(2,6)],2,2,2,2,3,[(2,7)]⟩ (.node 1106 ⟨3,[(28,6)],28,2,2,28,1,[(28,7)]⟩ (.node 1097 ⟨3,[(27,7)],27,2,2,27,1,[(27,9)]⟩ .leaf .leaf) (.node 1107 ⟨3,[(28,7)],28,2,2,28,1,[(28,9)]⟩ .leaf .leaf)) (.node 1136 ⟨4,[(3,6)],3,2,2,3,3,[(3,7)]⟩ (.node 1127 ⟨4,[(2,7)],2,2,2,2,3,[(2,9)]⟩ .leaf .leaf) .leaf)) (.node 1157 ⟨4,[(5,7)],5,2,2,5,3,[(5,9)]⟩ (.node 1147 ⟨4,[(4,7)],4,2,2,4,3,[(4,9)]⟩ (.node 1146 ⟨4,[(4,6)],4,2,2,4,3,[(4,7)]⟩ .leaf .leaf) (.node 1156 ⟨4,[(5,6)],5,2,2,5,3,[(5,7)]⟩ .leaf .leaf)) (.node 1167 ⟨4,[(6,7)],6,2,2,6,3,[(6,9)]⟩ (.node 1166 ⟨4,[(6,6)],6,2,2,6,3,[(6,7)]⟩ .leaf .leaf) .leaf))) (.node 1207 ⟨4,[(10,7)],10,2,2,10,3,[(10,9)]⟩ (.node 1196 ⟨4,[(9,6)],9,2,2,9,3,[(9,7)]⟩ (.node 1186 ⟨4,[(8,6)],8,2,2,8,3,[(8,7)]⟩ (.node 1177 ⟨4,[(7,7)],7,2,2,7,3,[(7,9)]⟩ .leaf .leaf) (.node 1187 ⟨4,[(8,7)],8,2,2,8,3,[(8,9)]⟩ .leaf .leaf)) (.node 1206 ⟨4,[(10,6)],10,2,2,10,3,[(10,7)]⟩ (.node 1197 ⟨4,[(9,7)],9,2,2,9,3,[(9,9)]⟩ .leaf .leaf) .leaf)) (.node 1227 ⟨4,[(12,7)],12,2,2,12,3,[(12,9)]⟩ (.node 1217 ⟨4,[(11,7)],11,2,2,11,3,[(11,9)]⟩ (.node 1216 ⟨4,[(11,6)],11,2,2,11,3,[(11,7)]⟩ .leaf .leaf) (.node 1226 ⟨4,[(12,6)],12,2,2,12,3,[(12,7)]⟩ .leaf .leaf)) (.node 1237 ⟨4,[(13,7)],13,2,2,13,3,[(13,9)]⟩ (.node 1236 ⟨4,[(13,6)],13,2,2,13,3,[(13,7)]⟩ .leaf .leaf) .leaf)))) (.node 1316 ⟨4,[(21,6)],21,2,2,21,3,[(21,7)]⟩ (.node 1277 ⟨4,[(17,7)],17,2,2,17,3,[(17,9)]⟩ (.node 1266 ⟨4,[(16,6)],16,2,2,16,3,[(16,7)]⟩ (.node 1256 ⟨4,[(15,6)],15,2,2,15,3,[(15,7)]⟩ (.node 1247 ⟨4,[(14,7)],14,2,2,14,3,[(14,9)]⟩ .leaf .leaf) (.node 1257 ⟨4,[(15,7)],15,2,2,15,3,[(15,9)]⟩ .leaf .leaf)) (.node 1276 ⟨4,[(17,6)],17,2,2,17,3,[(17,7)]⟩ (.node 1267 ⟨4,[(16,7)],16,2,2,16,3,[(16,9)]⟩ .leaf .leaf) .leaf)) (.node 1297 ⟨4,[(19,7)],19,2,2,19,3,[(19,9)]⟩ (.node 1287 ⟨4,[(18,7)],18,2,2,18,3,[(18,9)]⟩ (.node 1286 ⟨4,[(18,6)],18,2,2,18,3,[(18,7)]⟩ .leaf .leaf) (.node 1296 ⟨4,[(19,6)],19,2,2,19,3,[(19,7)]⟩ .leaf .leaf)) (.node 1307 ⟨4,[(20,7)],20,2,2,20,3,[(20,9)]⟩ (.node 1306 ⟨4,[(20,6)],20,2,2,20,3,[(20,7)]⟩ .leaf .leaf) .leaf))) (.node 1347 ⟨4,[(24,7)],24,2,2,24,3,[(24,9)]⟩ (.node 1336 ⟨4,[(23,6)],23,2,2,23,3,[(23,7)]⟩ (.node 1326 ⟨4,[(22,6)],22,2,2,22,3,[(22,7)]⟩ (.node 1317 ⟨4,[(21,7)],21,2,2,21,3,[(21,9)]⟩ .leaf .leaf) (.node 1327 ⟨4,[(22,7)],22,2,2,22,3,[(22,9)]⟩ .leaf .leaf)) (.node 1346 ⟨4,[(24,6)],24,2,2,24,3,[(24,7)]⟩ (.node 1337 ⟨4,[(23,7)],23,2,2,23,3,[(23,9)]⟩ .leaf .leaf) .leaf)) (.node 1367 ⟨4,[(26,7)],26,2,2,26,3,[(26,9)]⟩ (.node 1357 ⟨4,[(25,7)],25,2,2,25,3,[(25,9)]⟩ (.node 1356 ⟨4,[(25,6)],25,2,2,25,3,[(25,7)]⟩ .leaf .leaf) (.node 1366 ⟨4,[(26,6)],26,2,2,26,3,[(26,7)]⟩ .leaf .leaf)) (.node 1377 ⟨4,[(27,7)],27,2,2,27,3,[(27,9)]⟩ (.node 1376 ⟨4,[(27,6)],27,2,2,27,3,[(27,7)]⟩ .leaf .leaf) .leaf))))))
private def tnaf2W3UpTop1_R : TUpBst := (.node 1966 ⟨7,[(2,6)],2,2,2,2,9,[(2,7)]⟩ (.node 1816 ⟨6,[(15,6)],15,2,2,15,7,[(15,7)]⟩ (.node 1746 ⟨6,[(8,6)],8,2,2,8,7,[(8,7)]⟩ (.node 1707 ⟨6,[(4,7)],4,2,2,4,7,[(4,9)]⟩ (.node 1696 ⟨6,[(3,6)],3,2,2,3,7,[(3,7)]⟩ (.node 1686 ⟨6,[(2,6)],2,2,2,2,7,[(2,7)]⟩ (.node 1387 ⟨4,[(28,7)],28,2,2,28,3,[(28,9)]⟩ .leaf .leaf) (.node 1687 ⟨6,[(2,7)],2,2,2,2,7,[(2,9)]⟩ .leaf .leaf)) (.node 1706 ⟨6,[(4,6)],4,2,2,4,7,[(4,7)]⟩ (.node 1697 ⟨6,[(3,7)],3,2,2,3,7,[(3,9)]⟩ .leaf .leaf) .leaf)) (.node 1727 ⟨6,[(6,7)],6,2,2,6,7,[(6,9)]⟩ (.node 1717 ⟨6,[(5,7)],5,2,2,5,7,[(5,9)]⟩ (.node 1716 ⟨6,[(5,6)],5,2,2,5,7,[(5,7)]⟩ .leaf .leaf) (.node 1726 ⟨6,[(6,6)],6,2,2,6,7,[(6,7)]⟩ .leaf .leaf)) (.node 1737 ⟨6,[(7,7)],7,2,2,7,7,[(7,9)]⟩ (.node 1736 ⟨6,[(7,6)],7,2,2,7,7,[(7,7)]⟩ .leaf .leaf) .leaf))) (.node 1777 ⟨6,[(11,7)],11,2,2,11,7,[(11,9)]⟩ (.node 1766 ⟨6,[(10,6)],10,2,2,10,7,[(10,7)]⟩ (.node 1756 ⟨6,[(9,6)],9,2,2,9,7,[(9,7)]⟩ (.node 1747 ⟨6,[(8,7)],8,2,2,8,7,[(8,9)]⟩ .leaf .leaf) (.node 1757 ⟨6,[(9,7)],9,2,2,9,7,[(9,9)]⟩ .leaf .leaf)) (.node 1776 ⟨6,[(11,6)],11,2,2,11,7,[(11,7)]⟩ (.node 1767 ⟨6,[(10,7)],10,2,2,10,7,[(10,9)]⟩ .leaf .leaf) .leaf)) (.node 1797 ⟨6,[(13,7)],13,2,2,13,7,[(13,9)]⟩ (.node 1787 ⟨6,[(12,7)],12,2,2,12,7,[(12,9)]⟩ (.node 1786 ⟨6,[(12,6)],12,2,2,12,7,[(12,7)]⟩ .leaf .leaf) (.node 1796 ⟨6,[(13,6)],13,2,2,13,7,[(13,7)]⟩ .leaf .leaf)) (.node 1807 ⟨6,[(14,7)],14,2,2,14,7,[(14,9)]⟩ (.node 1806 ⟨6,[(14,6)],14,2,2,14,7,[(14,7)]⟩ .leaf .leaf) .leaf)))) (.node 1886 ⟨6,[(22,6)],22,2,2,22,7,[(22,7)]⟩ (.node 1847 ⟨6,[(18,7)],18,2,2,18,7,[(18,9)]⟩ (.node 1836 ⟨6,[(17,6)],17,2,2,17,7,[(17,7)]⟩ (.node 1826 ⟨6,[(16,6)],16,2,2,16,7,[(16,7)]⟩ (.node 1817 ⟨6,[(15,7)],15,2,2,15,7,[(15,9)]⟩ .leaf .leaf) (.node 1827 ⟨6,[(16,7)],16,2,2,16,7,[(16,9)]⟩ .leaf .leaf)) (.node 1846 ⟨6,[(18,6)],18,2,2,18,7,[(18,7)]⟩ (.node 1837 ⟨6,[(17,7)],17,2,2,17,7,[(17,9)]⟩ .leaf .leaf) .leaf)) (.node 1867 ⟨6,[(20,7)],20,2,2,20,7,[(20,9)]⟩ (.node 1857 ⟨6,[(19,7)],19,2,2,19,7,[(19,9)]⟩ (.node 1856 ⟨6,[(19,6)],19,2,2,19,7,[(19,7)]⟩ .leaf .leaf) (.node 1866 ⟨6,[(20,6)],20,2,2,20,7,[(20,7)]⟩ .leaf .leaf)) (.node 1877 ⟨6,[(21,7)],21,2,2,21,7,[(21,9)]⟩ (.node 1876 ⟨6,[(21,6)],21,2,2,21,7,[(21,7)]⟩ .leaf .leaf) .leaf))) (.node 1917 ⟨6,[(25,7)],25,2,2,25,7,[(25,9)]⟩ (.node 1906 ⟨6,[(24,6)],24,2,2,24,7,[(24,7)]⟩ (.node 1896 ⟨6,[(23,6)],23,2,2,23,7,[(23,7)]⟩ (.node 1887 ⟨6,[(22,7)],22,2,2,22,7,[(22,9)]⟩ .leaf .leaf) (.node 1897 ⟨6,[(23,7)],23,2,2,23,7,[(23,9)]⟩ .leaf .leaf)) (.node 1916 ⟨6,[(25,6)],25,2,2,25,7,[(25,7)]⟩ (.node 1907 ⟨6,[(24,7)],24,2,2,24,7,[(24,9)]⟩ .leaf .leaf) .leaf)) (.node 1937 ⟨6,[(27,7)],27,2,2,27,7,[(27,9)]⟩ (.node 1927 ⟨6,[(26,7)],26,2,2,26,7,[(26,9)]⟩ (.node 1926 ⟨6,[(26,6)],26,2,2,26,7,[(26,7)]⟩ .leaf .leaf) (.node 1936 ⟨6,[(27,6)],27,2,2,27,7,[(27,7)]⟩ .leaf .leaf)) (.node 1947 ⟨6,[(28,7)],28,2,2,28,7,[(28,9)]⟩ (.node 1946 ⟨6,[(28,6)],28,2,2,28,7,[(28,7)]⟩ .leaf .leaf) .leaf))))) (.node 2106 ⟨7,[(16,6)],16,2,2,16,9,[(16,7)]⟩ (.node 2036 ⟨7,[(9,6)],9,2,2,9,9,[(9,7)]⟩ (.node 1997 ⟨7,[(5,7)],5,2,2,5,9,[(5,9)]⟩ (.node 1986 ⟨7,[(4,6)],4,2,2,4,9,[(4,7)]⟩ (.node 1976 ⟨7,[(3,6)],3,2,2,3,9,[(3,7)]⟩ (.node 1967 ⟨7,[(2,7)],2,2,2,2,9,[(2,9)]⟩ .leaf .leaf) (.node 1977 ⟨7,[(3,7)],3,2,2,3,9,[(3,9)]⟩ .leaf .leaf)) (.node 1996 ⟨7,[(5,6)],5,2,2,5,9,[(5,7)]⟩ (.node 1987 ⟨7,[(4,7)],4,2,2,4,9,[(4,9)]⟩ .leaf .leaf) .leaf)) (.node 2017 ⟨7,[(7,7)],7,2,2,7,9,[(7,9)]⟩ (.node 2007 ⟨7,[(6,7)],6,2,2,6,9,[(6,9)]⟩ (.node 2006 ⟨7,[(6,6)],6,2,2,6,9,[(6,7)]⟩ .leaf .leaf) (.node 2016 ⟨7,[(7,6)],7,2,2,7,9,[(7,7)]⟩ .leaf .leaf)) (.node 2027 ⟨7,[(8,7)],8,2,2,8,9,[(8,9)]⟩ (.node 2026 ⟨7,[(8,6)],8,2,2,8,9,[(8,7)]⟩ .leaf .leaf) .leaf))) (.node 2067 ⟨7,[(12,7)],12,2,2,12,9,[(12,9)]⟩ (.node 2056 ⟨7,[(11,6)],11,2,2,11,9,[(11,7)]⟩ (.node 2046 ⟨7,[(10,6)],10,2,2,10,9,[(10,7)]⟩ (.node 2037 ⟨7,[(9,7)],9,2,2,9,9,[(9,9)]⟩ .leaf .leaf) (.node 2047 ⟨7,[(10,7)],10,2,2,10,9,[(10,9)]⟩ .leaf .leaf)) (.node 2066 ⟨7,[(12,6)],12,2,2,12,9,[(12,7)]⟩ (.node 2057 ⟨7,[(11,7)],11,2,2,11,9,[(11,9)]⟩ .leaf .leaf) .leaf)) (.node 2087 ⟨7,[(14,7)],14,2,2,14,9,[(14,9)]⟩ (.node 2077 ⟨7,[(13,7)],13,2,2,13,9,[(13,9)]⟩ (.node 2076 ⟨7,[(13,6)],13,2,2,13,9,[(13,7)]⟩ .leaf .leaf) (.node 2086 ⟨7,[(14,6)],14,2,2,14,9,[(14,7)]⟩ .leaf .leaf)) (.node 2097 ⟨7,[(15,7)],15,2,2,15,9,[(15,9)]⟩ (.node 2096 ⟨7,[(15,6)],15,2,2,15,9,[(15,7)]⟩ .leaf .leaf) .leaf)))) (.node 2176 ⟨7,[(23,6)],23,2,2,23,9,[(23,7)]⟩ (.node 2137 ⟨7,[(19,7)],19,2,2,19,9,[(19,9)]⟩ (.node 2126 ⟨7,[(18,6)],18,2,2,18,9,[(18,7)]⟩ (.node 2116 ⟨7,[(17,6)],17,2,2,17,9,[(17,7)]⟩ (.node 2107 ⟨7,[(16,7)],16,2,2,16,9,[(16,9)]⟩ .leaf .leaf) (.node 2117 ⟨7,[(17,7)],17,2,2,17,9,[(17,9)]⟩ .leaf .leaf)) (.node 2136 ⟨7,[(19,6)],19,2,2,19,9,[(19,7)]⟩ (.node 2127 ⟨7,[(18,7)],18,2,2,18,9,[(18,9)]⟩ .leaf .leaf) .leaf)) (.node 2157 ⟨7,[(21,7)],21,2,2,21,9,[(21,9)]⟩ (.node 2147 ⟨7,[(20,7)],20,2,2,20,9,[(20,9)]⟩ (.node 2146 ⟨7,[(20,6)],20,2,2,20,9,[(20,7)]⟩ .leaf .leaf) (.node 2156 ⟨7,[(21,6)],21,2,2,21,9,[(21,7)]⟩ .leaf .leaf)) (.node 2167 ⟨7,[(22,7)],22,2,2,22,9,[(22,9)]⟩ (.node 2166 ⟨7,[(22,6)],22,2,2,22,9,[(22,7)]⟩ .leaf .leaf) .leaf))) (.node 2207 ⟨7,[(26,7)],26,2,2,26,9,[(26,9)]⟩ (.node 2196 ⟨7,[(25,6)],25,2,2,25,9,[(25,7)]⟩ (.node 2186 ⟨7,[(24,6)],24,2,2,24,9,[(24,7)]⟩ (.node 2177 ⟨7,[(23,7)],23,2,2,23,9,[(23,9)]⟩ .leaf .leaf) (.node 2187 ⟨7,[(24,7)],24,2,2,24,9,[(24,9)]⟩ .leaf .leaf)) (.node 2206 ⟨7,[(26,6)],26,2,2,26,9,[(26,7)]⟩ (.node 2197 ⟨7,[(25,7)],25,2,2,25,9,[(25,9)]⟩ .leaf .leaf) .leaf)) (.node 2227 ⟨7,[(28,7)],28,2,2,28,9,[(28,9)]⟩ (.node 2217 ⟨7,[(27,7)],27,2,2,27,9,[(27,9)]⟩ (.node 2216 ⟨7,[(27,6)],27,2,2,27,9,[(27,7)]⟩ .leaf .leaf) (.node 2226 ⟨7,[(28,6)],28,2,2,28,9,[(28,7)]⟩ .leaf .leaf)) (.node 2529 ⟨9,[(2,9)],2,2,2,4,4,[(4,6)]⟩ (.node 2526 ⟨9,[(2,6)],2,2,2,3,4,[(3,6)]⟩ .leaf .leaf) .leaf))))))
private def tnaf2W3UpTop1 : TUpBst := (.node 1386 ⟨4,[(28,6)],28,2,2,28,3,[(28,7)]⟩ tnaf2W3UpTop1_L tnaf2W3UpTop1_R)
private def tnaf2W3UpReg2 : TUpBst := (.node 1376 ⟨4,[(27,6)],27,2,2,27,1,[(27,9)]⟩ (.node 1216 ⟨4,[(11,6)],11,2,2,11,1,[(11,9)]⟩ (.node 1136 ⟨4,[(3,6)],3,2,2,3,1,[(3,9)]⟩ (.node 284 ⟨1,[(2,4)],2,2,2,3,7,[(3,3)]⟩ (.node 6 ⟨6,[],0,1,1,0,9,[]⟩ (.node 3 ⟨3,[],0,1,2,2,6,[(2,4)]⟩ (.node 1 ⟨1,[],0,1,2,2,7,[(2,3)]⟩ .leaf .leaf) (.node 4 ⟨4,[],0,1,1,0,1,[]⟩ .leaf .leaf)) (.node 9 ⟨9,[],0,1,2,2,3,[(2,7)]⟩ (.node 7 ⟨7,[],0,1,2,2,4,[(2,6)]⟩ .leaf .leaf) (.node 281 ⟨1,[(2,1)],2,2,2,4,7,[(4,3)]⟩ .leaf .leaf))) (.node 846 ⟨3,[(2,6)],2,2,2,3,6,[(3,6)]⟩ (.node 287 ⟨1,[(2,7)],2,2,2,3,7,[(3,7)]⟩ (.node 286 ⟨1,[(2,6)],2,2,2,2,7,[(2,7)]⟩ .leaf .leaf) (.node 843 ⟨3,[(2,3)],2,2,2,4,6,[(4,4)]⟩ .leaf .leaf)) (.node 1126 ⟨4,[(2,6)],2,2,2,2,1,[(2,9)]⟩ (.node 1124 ⟨4,[(2,4)],2,2,2,2,1,[(2,1)]⟩ .leaf .leaf) (.node 1134 ⟨4,[(3,4)],3,2,2,3,1,[(3,1)]⟩ .leaf .leaf)))) (.node 1176 ⟨4,[(7,6)],7,2,2,7,1,[(7,9)]⟩ (.node 1156 ⟨4,[(5,6)],5,2,2,5,1,[(5,9)]⟩ (.node 1146 ⟨4,[(4,6)],4,2,2,4,1,[(4,9)]⟩ (.node 1144 ⟨4,[(4,4)],4,2,2,4,1,[(4,1)]⟩ .leaf .leaf) (.node 1154 ⟨4,[(5,4)],5,2,2,5,1,[(5,1)]⟩ .leaf .leaf)) (.node 1166 ⟨4,[(6,6)],6,2,2,6,1,[(6,9)]⟩ (.node 1164 ⟨4,[(6,4)],6,2,2,6,1,[(6,1)]⟩ .leaf .leaf) (.node 1174 ⟨4,[(7,4)],7,2,2,7,1,[(7,1)]⟩ .leaf .leaf))) (.node 1196 ⟨4,[(9,6)],9,2,2,9,1,[(9,9)]⟩ (.node 1186 ⟨4,[(8,6)],8,2,2,8,1,[(8,9)]⟩ (.node 1184 ⟨4,[(8,4)],8,2,2,8,1,[(8,1)]⟩ .leaf .leaf) (.node 1194 ⟨4,[(9,4)],9,2,2,9,1,[(9,1)]⟩ .leaf .leaf)) (.node 1206 ⟨4,[(10,6)],10,2,2,10,1,[(10,9)]⟩ (.node 1204 ⟨4,[(10,4)],10,2,2,10,1,[(10,1)]⟩ .leaf .leaf) (.node 1214 ⟨4,[(11,4)],11,2,2,11,1,[(11,1)]⟩ .leaf .leaf))))) (.node 1296 ⟨4,[(19,6)],19,2,2,19,1,[(19,9)]⟩ (.node 1256 ⟨4,[(15,6)],15,2,2,15,1,[(15,9)]⟩ (.node 1236 ⟨4,[(13,6)],13,2,2,13,1,[(13,9)]⟩ (.node 1226 ⟨4,[(12,6)],12,2,2,12,1,[(12,9)]⟩ (.node 1224 ⟨4,[(12,4)],12,2,2,12,1,[(12,1)]⟩ .leaf .leaf) (.node 1234 ⟨4,[(13,4)],13,2,2,13,1,[(13,1)]⟩ .leaf .leaf)) (.node 1246 ⟨4,[(14,6)],14,2,2,14,1,[(14,9)]⟩ (.node 1244 ⟨4,[(14,4)],14,2,2,14,1,[(14,1)]⟩ .leaf .leaf) (.node 1254 ⟨4,[(15,4)],15,2,2,15,1,[(15,1)]⟩ .leaf .leaf))) (.node 1276 ⟨4,[(17,6)],17,2,2,17,1,[(17,9)]⟩ (.node 1266 ⟨4,[(16,6)],16,2,2,16,1,[(16,9)]⟩ (.node 1264 ⟨4,[(16,4)],16,2,2,16,1,[(16,1)]⟩ .leaf .leaf) (.node 1274 ⟨4,[(17,4)],17,2,2,17,1,[(17,1)]⟩ .leaf .leaf)) (.node 1286 ⟨4,[(18,6)],18,2,2,18,1,[(18,9)]⟩ (.node 1284 ⟨4,[(18,4)],18,2,2,18,1,[(18,1)]⟩ .leaf .leaf) (.node 1294 ⟨4,[(19,4)],19,2,2,19,1,[(19,1)]⟩ .leaf .leaf)))) (.node 1336 ⟨4,[(23,6)],23,2,2,23,1,[(23,9)]⟩ (.node 1316 ⟨4,[(21,6)],21,2,2,21,1,[(21,9)]⟩ (.node 1306 ⟨4,[(20,6)],20,2,2,20,1,[(20,9)]⟩ (.node 1304 ⟨4,[(20,4)],20,2,2,20,1,[(20,1)]⟩ .leaf .leaf) (.node 1314 ⟨4,[(21,4)],21,2,2,21,1,[(21,1)]⟩ .leaf .leaf)) (.node 1326 ⟨4,[(22,6)],22,2,2,22,1,[(22,9)]⟩ (.node 1324 ⟨4,[(22,4)],22,2,2,22,1,[(22,1)]⟩ .leaf .leaf) (.node 1334 ⟨4,[(23,4)],23,2,2,23,1,[(23,1)]⟩ .leaf .leaf))) (.node 1356 ⟨4,[(25,6)],25,2,2,25,1,[(25,9)]⟩ (.node 1346 ⟨4,[(24,6)],24,2,2,24,1,[(24,9)]⟩ (.node 1344 ⟨4,[(24,4)],24,2,2,24,1,[(24,1)]⟩ .leaf .leaf) (.node 1354 ⟨4,[(25,4)],25,2,2,25,1,[(25,1)]⟩ .leaf .leaf)) (.node 1366 ⟨4,[(26,6)],26,2,2,26,1,[(26,9)]⟩ (.node 1364 ⟨4,[(26,4)],26,2,2,26,1,[(26,1)]⟩ .leaf .leaf) (.node 1374 ⟨4,[(27,4)],27,2,2,27,1,[(27,1)]⟩ .leaf .leaf)))))) (.node 1826 ⟨6,[(16,6)],16,2,2,16,9,[(16,9)]⟩ (.node 1746 ⟨6,[(8,6)],8,2,2,8,9,[(8,9)]⟩ (.node 1706 ⟨6,[(4,6)],4,2,2,4,9,[(4,9)]⟩ (.node 1686 ⟨6,[(2,6)],2,2,2,2,9,[(2,9)]⟩ (.node 1386 ⟨4,[(28,6)],28,2,2,28,1,[(28,9)]⟩ (.node 1384 ⟨4,[(28,4)],28,2,2,28,1,[(28,1)]⟩ .leaf .leaf) (.node 1684 ⟨6,[(2,4)],2,2,2,2,9,[(2,1)]⟩ .leaf .leaf)) (.node 1696 ⟨6,[(3,6)],3,2,2,3,9,[(3,9)]⟩ (.node 1694 ⟨6,[(3,4)],3,2,2,3,9,[(3,1)]⟩ .leaf .leaf) (.node 1704 ⟨6,[(4,4)],4,2,2,4,9,[(4,1)]⟩ .leaf .leaf))) (.node 1726 ⟨6,[(6,6)],6,2,2,6,9,[(6,9)]⟩ (.node 1716 ⟨6,[(5,6)],5,2,2,5,9,[(5,9)]⟩ (.node 1714 ⟨6,[(5,4)],5,2,2,5,9,[(5,1)]⟩ .leaf .leaf) (.node 1724 ⟨6,[(6,4)],6,2,2,6,9,[(6,1)]⟩ .leaf .leaf)) (.node 1736 ⟨6,[(7,6)],7,2,2,7,9,[(7,9)]⟩ (.node 1734 ⟨6,[(7,4)],7,2,2,7,9,[(7,1)]⟩ .leaf .leaf) (.node 1744 ⟨6,[(8,4)],8,2,2,8,9,[(8,1)]⟩ .leaf .leaf)))) (.node 1786 ⟨6,[(12,6)],12,2,2,12,9,[(12,9)]⟩ (.node 1766 ⟨6,[(10,6)],10,2,2,10,9,[(10,9)]⟩ (.node 1756 ⟨6,[(9,6)],9,2,2,9,9,[(9,9)]⟩ (.node 1754 ⟨6,[(9,4)],9,2,2,9,9,[(9,1)]⟩ .leaf .leaf) (.node 1764 ⟨6,[(10,4)],10,2,2,10,9,[(10,1)]⟩ .leaf .leaf)) (.node 1776 ⟨6,[(11,6)],11,2,2,11,9,[(11,9)]⟩ (.node 1774 ⟨6,[(11,4)],11,2,2,11,9,[(11,1)]⟩ .leaf .leaf) (.node 1784 ⟨6,[(12,4)],12,2,2,12,9,[(12,1)]⟩ .leaf .leaf))) (.node 1806 ⟨6,[(14,6)],14,2,2,14,9,[(14,9)]⟩ (.node 1796 ⟨6,[(13,6)],13,2,2,13,9,[(13,9)]⟩ (.node 1794 ⟨6,[(13,4)],13,2,2,13,9,[(13,1)]⟩ .leaf .leaf) (.node 1804 ⟨6,[(14,4)],14,2,2,14,9,[(14,1)]⟩ .leaf .leaf)) (.node 1816 ⟨6,[(15,6)],15,2,2,15,9,[(15,9)]⟩ (.node 1814 ⟨6,[(15,4)],15,2,2,15,9,[(15,1)]⟩ .leaf .leaf) (.node 1824 ⟨6,[(16,4)],16,2,2,16,9,[(16,1)]⟩ .leaf .leaf))))) (.node 1906 ⟨6,[(24,6)],24,2,2,24,9,[(24,9)]⟩ (.node 1866 ⟨6,[(20,6)],20,2,2,20,9,[(20,9)]⟩ (.node 1846 ⟨6,[(18,6)],18,2,2,18,9,[(18,9)]⟩ (.node 1836 ⟨6,[(17,6)],17,2,2,17,9,[(17,9)]⟩ (.node 1834 ⟨6,[(17,4)],17,2,2,17,9,[(17,1)]⟩ .leaf .leaf) (.node 1844 ⟨6,[(18,4)],18,2,2,18,9,[(18,1)]⟩ .leaf .leaf)) (.node 1856 ⟨6,[(19,6)],19,2,2,19,9,[(19,9)]⟩ (.node 1854 ⟨6,[(19,4)],19,2,2,19,9,[(19,1)]⟩ .leaf .leaf) (.node 1864 ⟨6,[(20,4)],20,2,2,20,9,[(20,1)]⟩ .leaf .leaf))) (.node 1886 ⟨6,[(22,6)],22,2,2,22,9,[(22,9)]⟩ (.node 1876 ⟨6,[(21,6)],21,2,2,21,9,[(21,9)]⟩ (.node 1874 ⟨6,[(21,4)],21,2,2,21,9,[(21,1)]⟩ .leaf .leaf) (.node 1884 ⟨6,[(22,4)],22,2,2,22,9,[(22,1)]⟩ .leaf .leaf)) (.node 1896 ⟨6,[(23,6)],23,2,2,23,9,[(23,9)]⟩ (.node 1894 ⟨6,[(23,4)],23,2,2,23,9,[(23,1)]⟩ .leaf .leaf) (.node 1904 ⟨6,[(24,4)],24,2,2,24,9,[(24,1)]⟩ .leaf .leaf)))) (.node 1946 ⟨6,[(28,6)],28,2,2,28,9,[(28,9)]⟩ (.node 1926 ⟨6,[(26,6)],26,2,2,26,9,[(26,9)]⟩ (.node 1916 ⟨6,[(25,6)],25,2,2,25,9,[(25,9)]⟩ (.node 1914 ⟨6,[(25,4)],25,2,2,25,9,[(25,1)]⟩ .leaf .leaf) (.node 1924 ⟨6,[(26,4)],26,2,2,26,9,[(26,1)]⟩ .leaf .leaf)) (.node 1936 ⟨6,[(27,6)],27,2,2,27,9,[(27,9)]⟩ (.node 1934 ⟨6,[(27,4)],27,2,2,27,9,[(27,1)]⟩ .leaf .leaf) (.node 1944 ⟨6,[(28,4)],28,2,2,28,9,[(28,1)]⟩ .leaf .leaf))) (.node 2524 ⟨9,[(2,4)],2,2,2,2,3,[(2,3)]⟩ (.node 1967 ⟨7,[(2,7)],2,2,2,4,4,[(4,6)]⟩ (.node 1964 ⟨7,[(2,4)],2,2,2,3,4,[(3,4)]⟩ .leaf .leaf) (.node 2523 ⟨9,[(2,3)],2,2,2,3,3,[(3,3)]⟩ .leaf .leaf)) (.node 2529 ⟨9,[(2,9)],2,2,2,4,3,[(4,7)]⟩ (.node 2526 ⟨9,[(2,6)],2,2,2,3,3,[(3,7)]⟩ .leaf .leaf) .leaf))))))
private def tnaf2W3UpTop2 : TUpBst := (.node 1376 ⟨4,[(27,6)],27,2,2,27,1,[(27,9)]⟩ (.node 1216 ⟨4,[(11,6)],11,2,2,11,1,[(11,9)]⟩ (.node 1136 ⟨4,[(3,6)],3,2,2,3,1,[(3,9)]⟩ (.node 286 ⟨1,[(2,6)],2,2,2,2,7,[(2,7)]⟩ (.node 7 ⟨7,[],0,1,2,2,4,[(2,6)]⟩ (.node 6 ⟨6,[],0,1,1,0,9,[]⟩ .leaf .leaf) (.node 9 ⟨9,[],0,1,2,2,3,[(2,7)]⟩ .leaf .leaf)) (.node 846 ⟨3,[(2,6)],2,2,2,3,6,[(3,6)]⟩ (.node 287 ⟨1,[(2,7)],2,2,2,3,7,[(3,7)]⟩ .leaf .leaf) (.node 1126 ⟨4,[(2,6)],2,2,2,2,1,[(2,9)]⟩ .leaf .leaf))) (.node 1176 ⟨4,[(7,6)],7,2,2,7,1,[(7,9)]⟩ (.node 1156 ⟨4,[(5,6)],5,2,2,5,1,[(5,9)]⟩ (.node 1146 ⟨4,[(4,6)],4,2,2,4,1,[(4,9)]⟩ .leaf .leaf) (.node 1166 ⟨4,[(6,6)],6,2,2,6,1,[(6,9)]⟩ .leaf .leaf)) (.node 1196 ⟨4,[(9,6)],9,2,2,9,1,[(9,9)]⟩ (.node 1186 ⟨4,[(8,6)],8,2,2,8,1,[(8,9)]⟩ .leaf .leaf) (.node 1206 ⟨4,[(10,6)],10,2,2,10,1,[(10,9)]⟩ .leaf .leaf)))) (.node 1296 ⟨4,[(19,6)],19,2,2,19,1,[(19,9)]⟩ (.node 1256 ⟨4,[(15,6)],15,2,2,15,1,[(15,9)]⟩ (.node 1236 ⟨4,[(13,6)],13,2,2,13,1,[(13,9)]⟩ (.node 1226 ⟨4,[(12,6)],12,2,2,12,1,[(12,9)]⟩ .leaf .leaf) (.node 1246 ⟨4,[(14,6)],14,2,2,14,1,[(14,9)]⟩ .leaf .leaf)) (.node 1276 ⟨4,[(17,6)],17,2,2,17,1,[(17,9)]⟩ (.node 1266 ⟨4,[(16,6)],16,2,2,16,1,[(16,9)]⟩ .leaf .leaf) (.node 1286 ⟨4,[(18,6)],18,2,2,18,1,[(18,9)]⟩ .leaf .leaf))) (.node 1336 ⟨4,[(23,6)],23,2,2,23,1,[(23,9)]⟩ (.node 1316 ⟨4,[(21,6)],21,2,2,21,1,[(21,9)]⟩ (.node 1306 ⟨4,[(20,6)],20,2,2,20,1,[(20,9)]⟩ .leaf .leaf) (.node 1326 ⟨4,[(22,6)],22,2,2,22,1,[(22,9)]⟩ .leaf .leaf)) (.node 1356 ⟨4,[(25,6)],25,2,2,25,1,[(25,9)]⟩ (.node 1346 ⟨4,[(24,6)],24,2,2,24,1,[(24,9)]⟩ .leaf .leaf) (.node 1366 ⟨4,[(26,6)],26,2,2,26,1,[(26,9)]⟩ .leaf .leaf))))) (.node 1826 ⟨6,[(16,6)],16,2,2,16,9,[(16,9)]⟩ (.node 1746 ⟨6,[(8,6)],8,2,2,8,9,[(8,9)]⟩ (.node 1706 ⟨6,[(4,6)],4,2,2,4,9,[(4,9)]⟩ (.node 1686 ⟨6,[(2,6)],2,2,2,2,9,[(2,9)]⟩ (.node 1386 ⟨4,[(28,6)],28,2,2,28,1,[(28,9)]⟩ .leaf .leaf) (.node 1696 ⟨6,[(3,6)],3,2,2,3,9,[(3,9)]⟩ .leaf .leaf)) (.node 1726 ⟨6,[(6,6)],6,2,2,6,9,[(6,9)]⟩ (.node 1716 ⟨6,[(5,6)],5,2,2,5,9,[(5,9)]⟩ .leaf .leaf) (.node 1736 ⟨6,[(7,6)],7,2,2,7,9,[(7,9)]⟩ .leaf .leaf))) (.node 1786 ⟨6,[(12,6)],12,2,2,12,9,[(12,9)]⟩ (.node 1766 ⟨6,[(10,6)],10,2,2,10,9,[(10,9)]⟩ (.node 1756 ⟨6,[(9,6)],9,2,2,9,9,[(9,9)]⟩ .leaf .leaf) (.node 1776 ⟨6,[(11,6)],11,2,2,11,9,[(11,9)]⟩ .leaf .leaf)) (.node 1806 ⟨6,[(14,6)],14,2,2,14,9,[(14,9)]⟩ (.node 1796 ⟨6,[(13,6)],13,2,2,13,9,[(13,9)]⟩ .leaf .leaf) (.node 1816 ⟨6,[(15,6)],15,2,2,15,9,[(15,9)]⟩ .leaf .leaf)))) (.node 1906 ⟨6,[(24,6)],24,2,2,24,9,[(24,9)]⟩ (.node 1866 ⟨6,[(20,6)],20,2,2,20,9,[(20,9)]⟩ (.node 1846 ⟨6,[(18,6)],18,2,2,18,9,[(18,9)]⟩ (.node 1836 ⟨6,[(17,6)],17,2,2,17,9,[(17,9)]⟩ .leaf .leaf) (.node 1856 ⟨6,[(19,6)],19,2,2,19,9,[(19,9)]⟩ .leaf .leaf)) (.node 1886 ⟨6,[(22,6)],22,2,2,22,9,[(22,9)]⟩ (.node 1876 ⟨6,[(21,6)],21,2,2,21,9,[(21,9)]⟩ .leaf .leaf) (.node 1896 ⟨6,[(23,6)],23,2,2,23,9,[(23,9)]⟩ .leaf .leaf))) (.node 1946 ⟨6,[(28,6)],28,2,2,28,9,[(28,9)]⟩ (.node 1926 ⟨6,[(26,6)],26,2,2,26,9,[(26,9)]⟩ (.node 1916 ⟨6,[(25,6)],25,2,2,25,9,[(25,9)]⟩ .leaf .leaf) (.node 1936 ⟨6,[(27,6)],27,2,2,27,9,[(27,9)]⟩ .leaf .leaf)) (.node 2526 ⟨9,[(2,6)],2,2,2,3,3,[(3,7)]⟩ (.node 1967 ⟨7,[(2,7)],2,2,2,4,4,[(4,6)]⟩ .leaf .leaf) (.node 2529 ⟨9,[(2,9)],2,2,2,4,3,[(4,7)]⟩ .leaf .leaf))))))
private def tnaf2W3UpReg3 : TUpBst := (.node 843 ⟨3,[(2,3)],2,2,2,4,7,[(4,3)]⟩ (.node 9 ⟨9,[],0,1,2,2,1,[(2,9)]⟩ (.node 4 ⟨4,[],0,1,2,2,6,[(2,4)]⟩ (.node 3 ⟨3,[],0,1,2,2,7,[(2,3)]⟩ (.node 1 ⟨1,[],0,1,2,2,9,[(2,1)]⟩ .leaf .leaf) .leaf) (.node 7 ⟨7,[],0,1,2,2,3,[(2,7)]⟩ (.node 6 ⟨6,[],0,1,2,2,4,[(2,6)]⟩ .leaf .leaf) .leaf)) (.node 286 ⟨1,[(2,6)],2,2,2,2,9,[(2,9)]⟩ (.node 284 ⟨1,[(2,4)],2,2,2,3,9,[(3,1)]⟩ (.node 281 ⟨1,[(2,1)],2,2,2,4,9,[(4,1)]⟩ .leaf .leaf) .leaf) (.node 287 ⟨1,[(2,7)],2,2,2,3,9,[(3,9)]⟩ .leaf .leaf))) (.node 1967 ⟨7,[(2,7)],2,2,2,4,3,[(4,7)]⟩ (.node 1686 ⟨6,[(2,6)],2,2,2,4,4,[(4,6)]⟩ (.node 1124 ⟨4,[(2,4)],2,2,2,4,6,[(4,4)]⟩ (.node 846 ⟨3,[(2,6)],2,2,2,3,7,[(3,7)]⟩ .leaf .leaf) .leaf) (.node 1964 ⟨7,[(2,4)],2,2,2,3,3,[(3,3)]⟩ .leaf .leaf)) (.node 2526 ⟨9,[(2,6)],2,2,2,3,1,[(3,9)]⟩ (.node 2524 ⟨9,[(2,4)],2,2,2,2,1,[(2,1)]⟩ (.node 2523 ⟨9,[(2,3)],2,2,2,3,1,[(3,1)]⟩ .leaf .leaf) .leaf) (.node 2529 ⟨9,[(2,9)],2,2,2,4,1,[(4,9)]⟩ .leaf .leaf))))
private def tnaf2W3UpTop3 : TUpBst := (.node 846 ⟨3,[(2,6)],2,2,2,3,7,[(3,7)]⟩ (.node 9 ⟨9,[],0,1,2,2,1,[(2,9)]⟩ (.node 7 ⟨7,[],0,1,2,2,3,[(2,7)]⟩ (.node 6 ⟨6,[],0,1,2,2,4,[(2,6)]⟩ .leaf .leaf) .leaf) (.node 287 ⟨1,[(2,7)],2,2,2,3,9,[(3,9)]⟩ (.node 286 ⟨1,[(2,6)],2,2,2,2,9,[(2,9)]⟩ .leaf .leaf) .leaf)) (.node 2526 ⟨9,[(2,6)],2,2,2,3,1,[(3,9)]⟩ (.node 1967 ⟨7,[(2,7)],2,2,2,4,3,[(4,7)]⟩ (.node 1686 ⟨6,[(2,6)],2,2,2,4,4,[(4,6)]⟩ .leaf .leaf) .leaf) (.node 2529 ⟨9,[(2,9)],2,2,2,4,1,[(4,9)]⟩ .leaf .leaf)))
private def tnaf2W3UpReg4 : TUpBst := (.node 846 ⟨3,[(2,6)],2,2,2,3,9,[(3,9)]⟩ (.node 7 ⟨7,[],0,1,2,2,1,[(2,9)]⟩ (.node 4 ⟨4,[],0,1,2,2,7,[(2,3)]⟩ (.node 3 ⟨3,[],0,1,2,2,9,[(2,1)]⟩ .leaf .leaf) (.node 6 ⟨6,[],0,1,2,2,3,[(2,7)]⟩ .leaf .leaf)) (.node 843 ⟨3,[(2,3)],2,2,2,4,9,[(4,1)]⟩ (.node 286 ⟨1,[(2,6)],2,2,2,4,4,[(4,6)]⟩ .leaf .leaf) .leaf)) (.node 1964 ⟨7,[(2,4)],2,2,2,3,1,[(3,1)]⟩ (.node 1686 ⟨6,[(2,6)],2,2,2,4,3,[(4,7)]⟩ (.node 1124 ⟨4,[(2,4)],2,2,2,4,7,[(4,3)]⟩ .leaf .leaf) .leaf) (.node 2524 ⟨9,[(2,4)],2,2,2,4,6,[(4,4)]⟩ (.node 1967 ⟨7,[(2,7)],2,2,2,4,1,[(4,9)]⟩ .leaf .leaf) .leaf)))
private def tnaf2W3UpTop4 : TUpBst := (.node 846 ⟨3,[(2,6)],2,2,2,3,9,[(3,9)]⟩ (.node 7 ⟨7,[],0,1,2,2,1,[(2,9)]⟩ (.node 6 ⟨6,[],0,1,2,2,3,[(2,7)]⟩ .leaf .leaf) (.node 286 ⟨1,[(2,6)],2,2,2,4,4,[(4,6)]⟩ .leaf .leaf)) (.node 1967 ⟨7,[(2,7)],2,2,2,4,1,[(4,9)]⟩ (.node 1686 ⟨6,[(2,6)],2,2,2,4,3,[(4,7)]⟩ .leaf .leaf) .leaf))
private def tnaf2W3UpReg5 : TUpBst := (.node 1124 ⟨4,[(2,4)],2,2,2,4,9,[(4,1)]⟩ (.node 6 ⟨6,[],0,1,2,2,1,[(2,9)]⟩ (.node 4 ⟨4,[],0,1,2,2,9,[(2,1)]⟩ .leaf .leaf) (.node 286 ⟨1,[(2,6)],2,2,2,4,3,[(4,7)]⟩ .leaf .leaf)) (.node 2524 ⟨9,[(2,4)],2,2,2,4,7,[(4,3)]⟩ (.node 1686 ⟨6,[(2,6)],2,2,2,4,1,[(4,9)]⟩ .leaf .leaf) .leaf))
private def tnaf2W3UpTop5 : TUpBst := (.node 286 ⟨1,[(2,6)],2,2,2,4,3,[(4,7)]⟩ (.node 6 ⟨6,[],0,1,2,2,1,[(2,9)]⟩ .leaf .leaf) (.node 1686 ⟨6,[(2,6)],2,2,2,4,1,[(4,9)]⟩ .leaf .leaf))
private def tnaf2W3UpReg6 : TUpBst := (.node 2524 ⟨9,[(2,4)],2,2,2,4,9,[(4,1)]⟩ (.node 286 ⟨1,[(2,6)],2,2,2,4,1,[(4,9)]⟩ .leaf .leaf) .leaf)
private def tnaf2W3UpTop6 : TUpBst := (.node 286 ⟨1,[(2,6)],2,2,2,4,1,[(4,9)]⟩ .leaf .leaf)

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

private def tnaf2W3Ups : ℕ → TUpBst × TUpBst
  | 1 => (tnaf2W3UpReg1, tnaf2W3UpTop1)
  | 2 => (tnaf2W3UpReg2, tnaf2W3UpTop2)
  | 3 => (tnaf2W3UpReg3, tnaf2W3UpTop3)
  | 4 => (tnaf2W3UpReg4, tnaf2W3UpTop4)
  | 5 => (tnaf2W3UpReg5, tnaf2W3UpTop5)
  | 6 => (tnaf2W3UpReg6, tnaf2W3UpTop6)
  | _ => (.leaf, .leaf)

private theorem tnaf2_w3_up_1 : tAllUpOkNat 2 3 29 1 tnaf2W3UpReg1 tnaf2W3UpTop1 = true := by exact rfl
private theorem tnaf2_w3_up_2 : tAllUpOkNat 2 3 29 2 tnaf2W3UpReg2 tnaf2W3UpTop2 = true := by exact rfl
private theorem tnaf2_w3_up_3 : tAllUpOkNat 2 3 29 3 tnaf2W3UpReg3 tnaf2W3UpTop3 = true := by exact rfl
private theorem tnaf2_w3_up_4 : tAllUpOkNat 2 3 29 4 tnaf2W3UpReg4 tnaf2W3UpTop4 = true := by exact rfl
private theorem tnaf2_w3_up_5 : tAllUpOkNat 2 3 29 5 tnaf2W3UpReg5 tnaf2W3UpTop5 = true := by exact rfl
private theorem tnaf2_w3_up_6 : tAllUpOkNat 2 3 29 6 tnaf2W3UpReg6 tnaf2W3UpTop6 = true := by exact rfl
private theorem tnaf2_w3_up_empty_b0 : checkRange 7 15 (fun v => tAllUpOkNat 2 3 29 v .leaf .leaf) = true := by exact rfl
private theorem tnaf2_w3_up_empty_b1 : checkRange 16 24 (fun v => tAllUpOkNat 2 3 29 v .leaf .leaf) = true := by exact rfl
private theorem tnaf2_w3_up_empty_b2 : checkRange 25 33 (fun v => tAllUpOkNat 2 3 29 v .leaf .leaf) = true := by exact rfl
private theorem tnaf2_w3_up_empty_b3 : checkRange 34 40 (fun v => tAllUpOkNat 2 3 29 v .leaf .leaf) = true := by exact rfl

private theorem tnaf2_w3_ups_ok :
    ∀ v, 1 ≤ v → v ≤ 40 → tAllUpOkNat 2 3 29 v (tnaf2W3Ups v).1 (tnaf2W3Ups v).2 = true := by
  intro v hv1 hvle
  match v with
  | 0 => omega
  | 1 => exact tnaf2_w3_up_1
  | 2 => exact tnaf2_w3_up_2
  | 3 => exact tnaf2_w3_up_3
  | 4 => exact tnaf2_w3_up_4
  | 5 => exact tnaf2_w3_up_5
  | 6 => exact tnaf2_w3_up_6
  | v' + 7 =>
    change tAllUpOkNat 2 3 29 (v' + 7) .leaf .leaf = true
    if h0 : v' + 7 ≤ 15 then exact checkRange_sound tnaf2_w3_up_empty_b0 (g := v' + 7) (by omega) h0
    else if h1 : v' + 7 ≤ 24 then exact checkRange_sound tnaf2_w3_up_empty_b1 (g := v' + 7) (by omega) h1
    else if h2 : v' + 7 ≤ 33 then exact checkRange_sound tnaf2_w3_up_empty_b2 (g := v' + 7) (by omega) h2
    else exact checkRange_sound tnaf2_w3_up_empty_b3 (g := v' + 7) (by omega) (by omega)


private theorem tnaf2_w3_max_ok : tnaf2W3Tree.maxLe 20 = true := by exact rfl

-- 60 parallel `by exact rfl` root + g-band slices across all 6 3-coprime digits in `[-4..4]`!
private theorem tnaf2_w3_root_m1 : checkTnafBotNat 2 3 29 40 tnaf2W3Tree tnaf2W3Ups 4 false true 1 0 1 = true := by exact rfl
private theorem tnaf2_w3_m1_b0 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 4 true 1 2 4 = true := by exact rfl
private theorem tnaf2_w3_m1_b1 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 4 true 1 5 7 = true := by exact rfl
private theorem tnaf2_w3_m1_b2 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 4 true 1 8 10 = true := by exact rfl
private theorem tnaf2_w3_m1_b3 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 4 true 1 11 13 = true := by exact rfl
private theorem tnaf2_w3_m1_b4 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 4 true 1 14 16 = true := by exact rfl
private theorem tnaf2_w3_m1_b5 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 4 true 1 17 19 = true := by exact rfl
private theorem tnaf2_w3_m1_b6 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 4 true 1 20 22 = true := by exact rfl
private theorem tnaf2_w3_m1_b7 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 4 true 1 23 25 = true := by exact rfl
private theorem tnaf2_w3_m1_b8 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 4 true 1 26 28 = true := by exact rfl
private theorem tnaf2_w3_root_p1 : checkTnafBotNat 2 3 29 40 tnaf2W3Tree tnaf2W3Ups 6 true false 1 0 1 = true := by exact rfl
private theorem tnaf2_w3_p1_b0 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 6 false 1 2 4 = true := by exact rfl
private theorem tnaf2_w3_p1_b1 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 6 false 1 5 7 = true := by exact rfl
private theorem tnaf2_w3_p1_b2 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 6 false 1 8 10 = true := by exact rfl
private theorem tnaf2_w3_p1_b3 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 6 false 1 11 13 = true := by exact rfl
private theorem tnaf2_w3_p1_b4 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 6 false 1 14 16 = true := by exact rfl
private theorem tnaf2_w3_p1_b5 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 6 false 1 17 19 = true := by exact rfl
private theorem tnaf2_w3_p1_b6 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 6 false 1 20 22 = true := by exact rfl
private theorem tnaf2_w3_p1_b7 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 6 false 1 23 25 = true := by exact rfl
private theorem tnaf2_w3_p1_b8 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 6 false 1 26 28 = true := by exact rfl
private theorem tnaf2_w3_root_m2 : checkTnafBotNat 2 3 29 40 tnaf2W3Tree tnaf2W3Ups 3 false true 2 0 1 = true := by exact rfl
private theorem tnaf2_w3_m2_b0 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 3 true 2 2 4 = true := by exact rfl
private theorem tnaf2_w3_m2_b1 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 3 true 2 5 7 = true := by exact rfl
private theorem tnaf2_w3_m2_b2 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 3 true 2 8 10 = true := by exact rfl
private theorem tnaf2_w3_m2_b3 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 3 true 2 11 13 = true := by exact rfl
private theorem tnaf2_w3_m2_b4 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 3 true 2 14 16 = true := by exact rfl
private theorem tnaf2_w3_m2_b5 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 3 true 2 17 19 = true := by exact rfl
private theorem tnaf2_w3_m2_b6 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 3 true 2 20 22 = true := by exact rfl
private theorem tnaf2_w3_m2_b7 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 3 true 2 23 25 = true := by exact rfl
private theorem tnaf2_w3_m2_b8 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 3 true 2 26 28 = true := by exact rfl
private theorem tnaf2_w3_root_p2 : checkTnafBotNat 2 3 29 40 tnaf2W3Tree tnaf2W3Ups 7 true false 2 0 1 = true := by exact rfl
private theorem tnaf2_w3_p2_b0 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 7 false 2 2 4 = true := by exact rfl
private theorem tnaf2_w3_p2_b1 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 7 false 2 5 7 = true := by exact rfl
private theorem tnaf2_w3_p2_b2 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 7 false 2 8 10 = true := by exact rfl
private theorem tnaf2_w3_p2_b3 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 7 false 2 11 13 = true := by exact rfl
private theorem tnaf2_w3_p2_b4 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 7 false 2 14 16 = true := by exact rfl
private theorem tnaf2_w3_p2_b5 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 7 false 2 17 19 = true := by exact rfl
private theorem tnaf2_w3_p2_b6 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 7 false 2 20 22 = true := by exact rfl
private theorem tnaf2_w3_p2_b7 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 7 false 2 23 25 = true := by exact rfl
private theorem tnaf2_w3_p2_b8 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 7 false 2 26 28 = true := by exact rfl
private theorem tnaf2_w3_root_m4 : checkTnafBotNat 2 3 29 40 tnaf2W3Tree tnaf2W3Ups 1 false true 4 0 1 = true := by exact rfl
private theorem tnaf2_w3_m4_b0 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 1 true 4 2 4 = true := by exact rfl
private theorem tnaf2_w3_m4_b1 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 1 true 4 5 7 = true := by exact rfl
private theorem tnaf2_w3_m4_b2 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 1 true 4 8 10 = true := by exact rfl
private theorem tnaf2_w3_m4_b3 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 1 true 4 11 13 = true := by exact rfl
private theorem tnaf2_w3_m4_b4 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 1 true 4 14 16 = true := by exact rfl
private theorem tnaf2_w3_m4_b5 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 1 true 4 17 19 = true := by exact rfl
private theorem tnaf2_w3_m4_b6 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 1 true 4 20 22 = true := by exact rfl
private theorem tnaf2_w3_m4_b7 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 1 true 4 23 25 = true := by exact rfl
private theorem tnaf2_w3_m4_b8 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 1 true 4 26 28 = true := by exact rfl
private theorem tnaf2_w3_root_p4 : checkTnafBotNat 2 3 29 40 tnaf2W3Tree tnaf2W3Ups 9 true false 4 0 1 = true := by exact rfl
private theorem tnaf2_w3_p4_b0 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 9 false 4 2 4 = true := by exact rfl
private theorem tnaf2_w3_p4_b1 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 9 false 4 5 7 = true := by exact rfl
private theorem tnaf2_w3_p4_b2 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 9 false 4 8 10 = true := by exact rfl
private theorem tnaf2_w3_p4_b3 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 9 false 4 11 13 = true := by exact rfl
private theorem tnaf2_w3_p4_b4 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 9 false 4 14 16 = true := by exact rfl
private theorem tnaf2_w3_p4_b5 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 9 false 4 17 19 = true := by exact rfl
private theorem tnaf2_w3_p4_b6 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 9 false 4 20 22 = true := by exact rfl
private theorem tnaf2_w3_p4_b7 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 9 false 4 23 25 = true := by exact rfl
private theorem tnaf2_w3_p4_b8 : checkTnafW3BandNat 2 29 40 tnaf2W3Tree tnaf2W3Ups 9 false 4 26 28 = true := by exact rfl

private theorem checkTnafBotRowNat_w3_of_forall {w C Vmax : ℕ} {tree : RankBst} {ups : ℕ → TUpBst × TUpBst}
    {e₀ : ℕ} {neg : Bool} {mag : ℕ}
    (hroot : checkTnafBotNat w 3 C Vmax tree ups e₀ (!neg) neg mag 0 1 = true)
    (hb : ∀ g, w ≤ g → g ≤ C - 1 →
      tCheckCop3Dig w (fun e₁ dneg dmag =>
        let nxt := snAdd neg mag dneg (dmag * 3 ^ g)
        checkTnafBotNat w 3 C Vmax tree ups (keyTStep w C e₀ g e₁) (!dneg) nxt.1 nxt.2 g 2) = true) :
    checkTnafBotRowNat w 3 C Vmax tree ups e₀ neg mag = true := by
  unfold checkTnafBotRowNat; simp only [tAllPrefNat, zero_add, Bool.and_eq_true]
  exact ⟨hroot, checkRange_of_forall hb⟩

private theorem checkTnafW3BandNat_sound {w C Vmax : ℕ} {tree : RankBst} {ups : ℕ → TUpBst × TUpBst}
    {e₀ : ℕ} {neg : Bool} {mag gLo gHi g : ℕ}
    (h : checkTnafW3BandNat w C Vmax tree ups e₀ neg mag gLo gHi = true)
    (hlo : gLo ≤ g) (hhi : g ≤ gHi) :
    tCheckCop3Dig w (fun e₁ dneg dmag =>
      let nxt := snAdd neg mag dneg (dmag * 3 ^ g)
      checkTnafBotNat w 3 C Vmax tree ups (keyTStep w C e₀ g e₁) (!dneg) nxt.1 nxt.2 g 2) = true :=
  checkRange_sound h hlo hhi

private theorem tnaf2_w3_row_m1 :
    checkTnafBotRowNat 2 3 29 40 tnaf2W3Tree tnaf2W3Ups 4 true 1 = true :=
  checkTnafBotRowNat_w3_of_forall tnaf2_w3_root_m1 fun g hg1 hg2 => by
    if h0 : g ≤ 4 then exact checkTnafW3BandNat_sound tnaf2_w3_m1_b0 (by omega) h0
    else if h1 : g ≤ 7 then exact checkTnafW3BandNat_sound tnaf2_w3_m1_b1 (by omega) h1
    else if h2 : g ≤ 10 then exact checkTnafW3BandNat_sound tnaf2_w3_m1_b2 (by omega) h2
    else if h3 : g ≤ 13 then exact checkTnafW3BandNat_sound tnaf2_w3_m1_b3 (by omega) h3
    else if h4 : g ≤ 16 then exact checkTnafW3BandNat_sound tnaf2_w3_m1_b4 (by omega) h4
    else if h5 : g ≤ 19 then exact checkTnafW3BandNat_sound tnaf2_w3_m1_b5 (by omega) h5
    else if h6 : g ≤ 22 then exact checkTnafW3BandNat_sound tnaf2_w3_m1_b6 (by omega) h6
    else if h7 : g ≤ 25 then exact checkTnafW3BandNat_sound tnaf2_w3_m1_b7 (by omega) h7
    else exact checkTnafW3BandNat_sound tnaf2_w3_m1_b8 (by omega) (by omega)

private theorem tnaf2_w3_row_p1 :
    checkTnafBotRowNat 2 3 29 40 tnaf2W3Tree tnaf2W3Ups 6 false 1 = true :=
  checkTnafBotRowNat_w3_of_forall tnaf2_w3_root_p1 fun g hg1 hg2 => by
    if h0 : g ≤ 4 then exact checkTnafW3BandNat_sound tnaf2_w3_p1_b0 (by omega) h0
    else if h1 : g ≤ 7 then exact checkTnafW3BandNat_sound tnaf2_w3_p1_b1 (by omega) h1
    else if h2 : g ≤ 10 then exact checkTnafW3BandNat_sound tnaf2_w3_p1_b2 (by omega) h2
    else if h3 : g ≤ 13 then exact checkTnafW3BandNat_sound tnaf2_w3_p1_b3 (by omega) h3
    else if h4 : g ≤ 16 then exact checkTnafW3BandNat_sound tnaf2_w3_p1_b4 (by omega) h4
    else if h5 : g ≤ 19 then exact checkTnafW3BandNat_sound tnaf2_w3_p1_b5 (by omega) h5
    else if h6 : g ≤ 22 then exact checkTnafW3BandNat_sound tnaf2_w3_p1_b6 (by omega) h6
    else if h7 : g ≤ 25 then exact checkTnafW3BandNat_sound tnaf2_w3_p1_b7 (by omega) h7
    else exact checkTnafW3BandNat_sound tnaf2_w3_p1_b8 (by omega) (by omega)

private theorem tnaf2_w3_row_m2 :
    checkTnafBotRowNat 2 3 29 40 tnaf2W3Tree tnaf2W3Ups 3 true 2 = true :=
  checkTnafBotRowNat_w3_of_forall tnaf2_w3_root_m2 fun g hg1 hg2 => by
    if h0 : g ≤ 4 then exact checkTnafW3BandNat_sound tnaf2_w3_m2_b0 (by omega) h0
    else if h1 : g ≤ 7 then exact checkTnafW3BandNat_sound tnaf2_w3_m2_b1 (by omega) h1
    else if h2 : g ≤ 10 then exact checkTnafW3BandNat_sound tnaf2_w3_m2_b2 (by omega) h2
    else if h3 : g ≤ 13 then exact checkTnafW3BandNat_sound tnaf2_w3_m2_b3 (by omega) h3
    else if h4 : g ≤ 16 then exact checkTnafW3BandNat_sound tnaf2_w3_m2_b4 (by omega) h4
    else if h5 : g ≤ 19 then exact checkTnafW3BandNat_sound tnaf2_w3_m2_b5 (by omega) h5
    else if h6 : g ≤ 22 then exact checkTnafW3BandNat_sound tnaf2_w3_m2_b6 (by omega) h6
    else if h7 : g ≤ 25 then exact checkTnafW3BandNat_sound tnaf2_w3_m2_b7 (by omega) h7
    else exact checkTnafW3BandNat_sound tnaf2_w3_m2_b8 (by omega) (by omega)

private theorem tnaf2_w3_row_p2 :
    checkTnafBotRowNat 2 3 29 40 tnaf2W3Tree tnaf2W3Ups 7 false 2 = true :=
  checkTnafBotRowNat_w3_of_forall tnaf2_w3_root_p2 fun g hg1 hg2 => by
    if h0 : g ≤ 4 then exact checkTnafW3BandNat_sound tnaf2_w3_p2_b0 (by omega) h0
    else if h1 : g ≤ 7 then exact checkTnafW3BandNat_sound tnaf2_w3_p2_b1 (by omega) h1
    else if h2 : g ≤ 10 then exact checkTnafW3BandNat_sound tnaf2_w3_p2_b2 (by omega) h2
    else if h3 : g ≤ 13 then exact checkTnafW3BandNat_sound tnaf2_w3_p2_b3 (by omega) h3
    else if h4 : g ≤ 16 then exact checkTnafW3BandNat_sound tnaf2_w3_p2_b4 (by omega) h4
    else if h5 : g ≤ 19 then exact checkTnafW3BandNat_sound tnaf2_w3_p2_b5 (by omega) h5
    else if h6 : g ≤ 22 then exact checkTnafW3BandNat_sound tnaf2_w3_p2_b6 (by omega) h6
    else if h7 : g ≤ 25 then exact checkTnafW3BandNat_sound tnaf2_w3_p2_b7 (by omega) h7
    else exact checkTnafW3BandNat_sound tnaf2_w3_p2_b8 (by omega) (by omega)

private theorem tnaf2_w3_row_m4 :
    checkTnafBotRowNat 2 3 29 40 tnaf2W3Tree tnaf2W3Ups 1 true 4 = true :=
  checkTnafBotRowNat_w3_of_forall tnaf2_w3_root_m4 fun g hg1 hg2 => by
    if h0 : g ≤ 4 then exact checkTnafW3BandNat_sound tnaf2_w3_m4_b0 (by omega) h0
    else if h1 : g ≤ 7 then exact checkTnafW3BandNat_sound tnaf2_w3_m4_b1 (by omega) h1
    else if h2 : g ≤ 10 then exact checkTnafW3BandNat_sound tnaf2_w3_m4_b2 (by omega) h2
    else if h3 : g ≤ 13 then exact checkTnafW3BandNat_sound tnaf2_w3_m4_b3 (by omega) h3
    else if h4 : g ≤ 16 then exact checkTnafW3BandNat_sound tnaf2_w3_m4_b4 (by omega) h4
    else if h5 : g ≤ 19 then exact checkTnafW3BandNat_sound tnaf2_w3_m4_b5 (by omega) h5
    else if h6 : g ≤ 22 then exact checkTnafW3BandNat_sound tnaf2_w3_m4_b6 (by omega) h6
    else if h7 : g ≤ 25 then exact checkTnafW3BandNat_sound tnaf2_w3_m4_b7 (by omega) h7
    else exact checkTnafW3BandNat_sound tnaf2_w3_m4_b8 (by omega) (by omega)

private theorem tnaf2_w3_row_p4 :
    checkTnafBotRowNat 2 3 29 40 tnaf2W3Tree tnaf2W3Ups 9 false 4 = true :=
  checkTnafBotRowNat_w3_of_forall tnaf2_w3_root_p4 fun g hg1 hg2 => by
    if h0 : g ≤ 4 then exact checkTnafW3BandNat_sound tnaf2_w3_p4_b0 (by omega) h0
    else if h1 : g ≤ 7 then exact checkTnafW3BandNat_sound tnaf2_w3_p4_b1 (by omega) h1
    else if h2 : g ≤ 10 then exact checkTnafW3BandNat_sound tnaf2_w3_p4_b2 (by omega) h2
    else if h3 : g ≤ 13 then exact checkTnafW3BandNat_sound tnaf2_w3_p4_b3 (by omega) h3
    else if h4 : g ≤ 16 then exact checkTnafW3BandNat_sound tnaf2_w3_p4_b4 (by omega) h4
    else if h5 : g ≤ 19 then exact checkTnafW3BandNat_sound tnaf2_w3_p4_b5 (by omega) h5
    else if h6 : g ≤ 22 then exact checkTnafW3BandNat_sound tnaf2_w3_p4_b6 (by omega) h6
    else if h7 : g ≤ 25 then exact checkTnafW3BandNat_sound tnaf2_w3_p4_b7 (by omega) h7
    else exact checkTnafW3BandNat_sound tnaf2_w3_p4_b8 (by omega) (by omega)

private theorem tnaf2_w3_rows_ok :
    tCheckCop3Dig 2 (checkTnafBotRowNat 2 3 29 40 tnaf2W3Tree tnaf2W3Ups) = true := by
  unfold tCheckCop3Dig; dsimp only
  refine checkRange_of_forall fun k hlo hhi => ?_
  match k with
  | 0 => omega
  | 1 => simp [tnaf2_w3_row_m1, tnaf2_w3_row_p1]
  | 2 => simp [tnaf2_w3_row_m2, tnaf2_w3_row_p2]
  | 3 => rfl
  | 4 => simp [tnaf2_w3_row_m4, tnaf2_w3_row_p4]
  | _ + 5 => omega

/-- **One-Trillion-Drop (`v ≤ 40`) `3`-Coprime Weight-`3` `tNAF_2 W ≤ 3` Global Escape (`≤ 21` steps!)**. -/
theorem tnaf2_w3_tril_cop3_global_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) (h3 : x % 3 ≠ 0) :
    ∃ i ≤ 21,
      syracuseIter i x = 1 ∨
      4 ≤ tnafWeight 2 (syracuseIter i x : ℤ) ∨
      41 ≤ syracuseVal (syracuseIter i x) :=
  tnaf_bwd_escape_of_step_cop3 (w := 2) (C := 29) (W := 3) (Vmax := 40) (M := 20)
    (by decide) (by decide) tnaf2_w3_max_ok
    (checkTnafBotNat_sound (by decide) (by decide) (by decide) (by decide) tnaf2_w3_ups_ok tnaf2_w3_rows_ok)
    hodd hgt h3

/-- **One-Trillion-Drop (`v ≤ 40`) All-Odd Weight-`3` `tNAF_2 W ≤ 3` Global Escape (`≤ 22` steps!)**. -/
theorem tnaf2_w3_tril_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 22,
      syracuseIter i x = 1 ∨
      4 ≤ tnafWeight 2 (syracuseIter i x : ℤ) ∨
      41 ≤ syracuseVal (syracuseIter i x) :=
  tnaf_bwd_escape_of_step (w := 2) (C := 29) (W := 3) (Vmax := 40) (M := 20)
    (by decide) (by decide) tnaf2_w3_max_ok
    (checkTnafBotNat_sound (by decide) (by decide) (by decide) (by decide) tnaf2_w3_ups_ok tnaf2_w3_rows_ok)
    hodd hgt

/-- **One-Trillion-Drop Weight-`3` ALL-`K` Nontrivial Cycle Rigidity (`∀ K ≥ 1`, ZERO Baker/Sieves/PNT!)**:
EVERY nontrivial `3x + 1` cycle MUST either attain **`tnafWeight 2 ≥ 4`** OR take a `41`-bit drop
`syracuseVal ≥ 41` (`2^{v_j} ≥ 2^{41} > 2.199 × 10^{12}`!)! -/
theorem tnaf2_w3_tril_all_K_cycle_rigidity {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    (∃ j < K, 4 ≤ tnafWeight 2 (syracuseIter j n₀ : ℤ)) ∨
    (∃ j < K, 41 ≤ syracuseVal (syracuseIter j n₀)) :=
  all_K_cycle_of_tnaf_bwd_escape (w := 2) (W := 3) (Vmax := 40) (M := 20)
    (fun _ h1 h2 => tnaf2_w3_tril_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

-- === Double Exact Attained Minimax Witnesses (`x = 313` → `21` on `3 ∤ x`, `x = 417` → `22` on All Odd `x > 1`!) ===

private def checkT2W3Stay : ℕ → ℕ → Bool
  | 0, x => decide (4 ≤ tnafWeightNatAux 4 9 x x)
  | k + 1, x =>
    decide (1 < x) && decide (tnafWeightNatAux 4 9 x x ≤ 3) &&
    decide (syracuseVal x ≤ 4) && checkT2W3Stay k (syracuseStep x)

private theorem checkT2W3Stay_sound :
    ∀ (k x : ℕ), checkT2W3Stay k x = true →
      4 ≤ tnafWeight 2 (syracuseIter k x : ℤ) ∧
      ∀ i < k, 1 < syracuseIter i x ∧ tnafWeight 2 (syracuseIter i x : ℤ) ≤ 3 ∧
        syracuseVal (syracuseIter i x) ≤ 4 := by
  intro k; induction k with
  | zero =>
    intro x h
    simp only [checkT2W3Stay, decide_eq_true_eq] at h
    have hweq := tnafWeightNatAux_eq 2 x x
    exact ⟨by change 4 ≤ tnafWeightAux 2 x (x : ℤ); rw [← hweq]; exact h, fun i hi => by omega⟩
  | succ k ih =>
    intro x h
    simp only [checkT2W3Stay, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := ih (syracuseStep x) h.2
    have hstep_eq : ∀ j, syracuseIter (j + 1) x = syracuseIter j (syracuseStep x) := fun j => by
      rw [syracuseIter_add j 1 x]; rfl
    refine ⟨by rw [hstep_eq k]; exact h1, ?_⟩
    intro i hi
    cases i with
    | zero =>
      have hweq := tnafWeightNatAux_eq 2 x x
      exact ⟨h.1.1.1, by change tnafWeightAux 2 x (x : ℤ) ≤ 3; rw [← hweq]; exact h.1.1.2, h.1.2⟩
    | succ j =>
      rw [hstep_eq j]; exact h2 j (by omega)

private theorem tnaf2_w3_stay_313_ok : checkT2W3Stay 21 313 = true := by exact rfl
private theorem tnaf2_w3_stay_417_ok : checkT2W3Stay 22 417 = true := by exact rfl

/-- **Exact Sharp Minimax Witness 1 (`x = 313`, `3 ∤ 313`, `21` Steps, `v_j ≤ 4`)**:
`313` stays strictly in `{x > 1 : tNAF_2 ≤ 3 ∧ v_j ≤ 4}` for ALL `21` indices `i = 0..20`, escaping to `395` (`tNAF_2 = 4`) at `i = 21`! -/
theorem tnaf2_w3_minimax_witness_313 :
    313 % 2 = 1 ∧ 1 < 313 ∧ 313 % 3 = 1 ∧
    syracuseIter 21 313 = 395 ∧ 4 ≤ tnafWeight 2 (syracuseIter 21 313 : ℤ) ∧
    ∀ i < 21, 1 < syracuseIter i 313 ∧ tnafWeight 2 (syracuseIter i 313 : ℤ) ≤ 3 ∧
      syracuseVal (syracuseIter i 313) ≤ 4 :=
  ⟨by decide, by decide, by decide, by decide, checkT2W3Stay_sound 21 313 tnaf2_w3_stay_313_ok⟩

/-- **Exact Sharp Minimax Witness 2 (`x = 417 = 3 · 139`, `syracuseStep 417 = 313`, `22` Steps, `v_j ≤ 4`)**:
`417` stays strictly in `{x > 1 : tNAF_2 ≤ 3 ∧ v_j ≤ 4}` for ALL `22` indices `i = 0..21`, escaping to `395` (`tNAF_2 = 4`) at `i = 22`! -/
theorem tnaf2_w3_minimax_witness_417 :
    417 % 2 = 1 ∧ 1 < 417 ∧ 417 % 3 = 0 ∧ syracuseStep 417 = 313 ∧
    syracuseIter 22 417 = 395 ∧ 4 ≤ tnafWeight 2 (syracuseIter 22 417 : ℤ) ∧
    ∀ i < 22, 1 < syracuseIter i 417 ∧ tnafWeight 2 (syracuseIter i 417 : ℤ) ≤ 3 ∧
      syracuseVal (syracuseIter i 417) ≤ 4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, checkT2W3Stay_sound 22 417 tnaf2_w3_stay_417_ok⟩

/-- **UNIFORM (`∀ V ∈ [4..40]`!) DOUBLE EXACT SHARP MINIMAX ESCAPE TIME THEOREM (`tNAF_2 W ≤ 3`)**:
1. Over ALL `3`-coprime odd `x > 1`, **`21`** is the EXACT tight minimax escape time for EVERY `4 ≤ V ≤ 40` (attained at `x = 313`)!
2. Over ALL odd `x > 1`, **`22`** is the EXACT tight minimax escape time for EVERY `4 ≤ V ≤ 40` (attained at `x = 417`)! -/
theorem tnaf2_w3_tril_uniform_double_exact_minimax_escape_times {V : ℕ}
    (hVlo : 4 ≤ V) (hVhi : V ≤ 40) :
    ((∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 → ∃ i ≤ 21,
        syracuseIter i x = 1 ∨ 4 ≤ tnafWeight 2 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)) ∧
     (∀ B < 21, ¬ (∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 → ∃ i ≤ B,
        syracuseIter i x = 1 ∨ 4 ≤ tnafWeight 2 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)))) ∧
    ((∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 22,
        syracuseIter i x = 1 ∨ 4 ≤ tnafWeight 2 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)) ∧
     (∀ B < 22, ¬ (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ B,
        syracuseIter i x = 1 ∨ 4 ≤ tnafWeight 2 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)))) := by
  refine ⟨⟨fun x h1 h2 h3 => ?_, ?_⟩, ⟨fun x h1 h2 => ?_, ?_⟩⟩
  · obtain ⟨i, hi, hres⟩ := tnaf2_w3_tril_cop3_global_escape h1 h2 h3
    exact ⟨i, hi, by rcases hres with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega))⟩
  · intro B hB hall
    obtain ⟨hodd, hgt, h3, _, _, hstay⟩ := tnaf2_w3_minimax_witness_313
    obtain ⟨i, hiB, hres⟩ := hall 313 hodd hgt (by omega)
    obtain ⟨hgt_i, hwt_i, hv_i⟩ := hstay i (by omega)
    rcases hres with h1 | h4w | hv <;> omega
  · obtain ⟨i, hi, hres⟩ := tnaf2_w3_tril_global_all_orbit_escape h1 h2
    exact ⟨i, hi, by rcases hres with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega))⟩
  · intro B hB hall
    obtain ⟨hodd, hgt, _, _, _, _, hstay⟩ := tnaf2_w3_minimax_witness_417
    obtain ⟨i, hiB, hres⟩ := hall 417 hodd hgt
    obtain ⟨hgt_i, hwt_i, hv_i⟩ := hstay i (by omega)
    rcases hres with h1 | h4w | hv <;> omega

end OneTrillionWeightThreeTNAFTwo

/-! ## §5. Mandatory Double Brutal Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone -/

section DoubleFalsificationAndCapstone

/-- `3x - 1` Syracuse odd step `stripTwos (3 * n - 1)`. -/
def syracuseMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)

/-- `3x - 1` `2`-adic valuation `twoVal (3 * n - 1)`. -/
def syracuseMinusVal (n : ℕ) : ℕ := twoVal (3 * n - 1)

/-- **Mandatory Falsification 1 (`3x - 1` Sign-Specificity for Weight-`3` One-Trillion `tNAF_2 W ≤ 3`)**:
BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` satisfy `v_j ≤ 2 ≤ 40` AND
`tnafWeight 2 ≤ 3` (with `{17..91}` tightly attaining `tnafWeight 2 41 = tnafWeight 2 61 = tnafWeight 2 91 = 3`!),
confirming our Weight-`3` `3x + 1` strict-DAG strictly relies on the `+1` sign! -/
theorem falsification_three_x_minus_one_tril_tnaf2_w3_breaks :
    (syracuseMinusStep 5 = 7 ∧ syracuseMinusStep 7 = 5 ∧
      ([5, 7].all fun n => syracuseMinusVal n ≤ 40 && tnafWeight 2 (n : ℤ) ≤ 3) = true) ∧
    (syracuseMinusStep 17 = 25 ∧ syracuseMinusStep 25 = 37 ∧ syracuseMinusStep 37 = 55 ∧
      syracuseMinusStep 55 = 41 ∧ syracuseMinusStep 41 = 61 ∧ syracuseMinusStep 61 = 91 ∧
      syracuseMinusStep 91 = 17 ∧ tnafWeight 2 (41 : ℤ) = 3 ∧ tnafWeight 2 (61 : ℤ) = 3 ∧ tnafWeight 2 (91 : ℤ) = 3 ∧
      ([17, 25, 37, 55, 41, 61, 91].all fun n => syracuseMinusVal n ≤ 40 && tnafWeight 2 (n : ℤ) ≤ 3) = true) := by
  decide

/-- **Mandatory Falsification 2 (`ℤ_{(2)}` Rational `3x + 1` Integrality Separation)**:
Explicit primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` (`K = 2, D = 7, v ≤ 3 ≤ 40`)
and `283/13 → ... → 283/13` (`K = 5, D = 13, v ≤ 2 ≤ 40`) confirm `ℕ`-integrality is load-bearing! -/
theorem falsification_z2_integrality_separation_wave21 :
    (2 ^ 4 - 3 ^ 2 = 7 ∧ Nat.gcd 5 7 = 1 ∧ ¬ (7 ∣ 5) ∧
      3 * 5 + 7 = 2 ^ 1 * 11 ∧ 3 * 11 + 7 = 2 ^ 3 * 5) ∧
    (2 ^ 8 - 3 ^ 5 = 13 ∧ Nat.gcd 283 13 = 1 ∧ ¬ (13 ∣ 283) ∧
      3 * 283 + 13 = 2 ^ 1 * 431 ∧ 3 * 431 + 13 = 2 ^ 1 * 653 ∧
      3 * 653 + 13 = 2 ^ 2 * 493 ∧ 3 * 493 + 13 = 2 ^ 2 * 373 ∧
      3 * 373 + 13 = 2 ^ 2 * 283) := by
  decide

/-- **Phase 25 Pillar 2 Wave 21 Master Capstone**:
Unconditional One-Trillion-Drop (`v ≤ 40`, `2^40 = 1,099,511,627,776`, ZERO Baker/Sieves/PNT)
Weight-`3` Backward `tNAF_2 W ≤ 3` Uniform (`∀ V ∈ [4..40]`!) Double Exact Attained Minimax Escape Times
(`= 21` on `3 ∤ x` at `313`, `= 22` on ALL odd `x > 1` at `417 = 3 · 139`)
AND ALL-`K` Nontrivial Cycle Rigidity (`tNAF_2 ≥ 4 ∨ v_j ≥ 41`)! -/
theorem one_trillion_weight3_tnaf2_double_exact_minimax_and_all_K_master :
    (∀ V, 4 ≤ V → V ≤ 40 →
      ((∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 → ∃ i ≤ 21,
          syracuseIter i x = 1 ∨ 4 ≤ tnafWeight 2 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)) ∧
       (∀ B < 21, ¬ (∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 → ∃ i ≤ B,
          syracuseIter i x = 1 ∨ 4 ≤ tnafWeight 2 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)))) ∧
      ((∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 22,
          syracuseIter i x = 1 ∨ 4 ≤ tnafWeight 2 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)) ∧
       (∀ B < 22, ¬ (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ B,
          syracuseIter i x = 1 ∨ 4 ≤ tnafWeight 2 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x))))) ∧
    (∀ K n₀, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∃ j < K, 4 ≤ tnafWeight 2 (syracuseIter j n₀ : ℤ)) ∨ (∃ j < K, 41 ≤ syracuseVal (syracuseIter j n₀))) :=
  ⟨fun _ h1 h2 => tnaf2_w3_tril_uniform_double_exact_minimax_escape_times h1 h2,
   fun _ _ h1 h2 hK hcyc => tnaf2_w3_tril_all_K_cycle_rigidity h1 h2 hK hcyc⟩

end DoubleFalsificationAndCapstone

end OneTrillionWeightThreeTNAFTwoStrictDAG

end
