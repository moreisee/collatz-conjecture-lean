module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.ModEq

/-!
# Phase 25 Pillar 2 Wave 22: One-Million-Drop (`v ≤ 20`, `2^20 = 1,048,576`) Weight-`5` Balanced Ternary (`BT W ≤ 5`) & Uniform Double Exact Minimax (`= 26` & `= 27`)

100% standalone pure-Mathlib (ZERO valley sieves, ZERO Baker/Rhin/PNT):
1. **Universal `∀ w ≥ 1, ∀ W ≥ 2` `v`-Outside Recursive Prefix-Pruned Backward `t`-NAF Engine (`checkTnafRec_sound`)**:
   Fixes `v` outside the digit tree and applies our Sharp Prefix-Weight Cutoff at EVERY intermediate
   depth `wt = 1 .. W - 1` (`31×` fewer prefix visits: `351,520 → 11,122`!), unifying Balanced Ternary
   (`w = 1`) with all higher `tNAF_w` (`w ≥ 2`) in one engine!
2. **Balanced Ternary Odd-Weight Parity Theorem (`tnafWeight_one_mod_two`)**:
   Every odd integer has ODD balanced-ternary weight (`tnafWeight 1 x % 2 = 1`), so escaping `BT ≤ 5`
   AUTOMATICALLY forces **`tnafWeight 1 ≥ 7`** (Weight-`7` lower bound!!)!
3. **One-Million-Drop (`v ≤ 20`, `2^20 = 1,048,576`) Weight-`5` Balanced Ternary Global Escape (`C = 14`, `7,108` BST nodes, `max = 25`) & ALL-`K` Cycle Rigidity**:
   EVERY nontrivial `3x + 1` cycle (`∀ K ≥ 1`) MUST attain either **balanced-ternary weight `≥ 7`** OR a
   `21`-bit drop `2^{v_j} ≥ 2^{21} = 2,097,152`!
4. **Uniform (`∀ V ∈ [6..20]`!) Double Exact Attained Minimax Equalities (ZERO Slack!)**:
   - Exact minimax **`= 26`** over ALL `3`-coprime odd `x > 1`, tightly attained at BOTH **`x = 2,903`** (`max_v = 6`, escaping to `445` [`BT = 7`]) AND **`x = 185,813`** (`max_v = 7`, escaping to `445`)!
   - Exact minimax **`= 27`** over ALL odd `x > 1`, tightly attained at **`x = 1,935 = 3^7 - 3^5 - 3^2`** (`syracuseStep 1,935 = 2,903`, **ONLY BT weight `3`**!, `max_v = 6`, escaping to `445`)!
5. **Mandatory Double Falsification**: `3x - 1` integral cycles `{5, 7}` & `{17..91}` (tightly attaining `BT(41) = BT(61) = 5`!) AND primitive positive `ℤ_{(2)}` rational `3x + 1` cycles (`5/7 ↔ 11/7` & `283/13`).
-/

@[expose] public section

namespace OneMillionWeightFiveBTStrictDAG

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

/-! ## §0B. Universal `t`-NAF Primitives (`∀ w ≥ 1`), Exact Negation Symmetry, Isolation, & Sharp Magnitude Bounds -/

section TNAFPrimitives

private theorem three_pow_odd (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem three_pow_ge_three {w : ℕ} (hw : 1 ≤ w) : 3 ≤ 3 ^ w :=
  le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hw)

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

/-- Strict `natAbs` decrease under `tquot w` for ALL `w ≥ 1` and ALL `x ≠ 0`! -/
theorem tquot_natAbs_lt {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hx : x ≠ 0) :
    (tquot w x).natAbs < x.natAbs := by
  have hEq := tdig_add_mul_tquot w x
  have hdabs := tdig_natAbs_le w x
  have h3 := three_pow_ge_three hw
  have h2 := three_pow_half_eq w
  by_cases hsmall : x.natAbs ≤ 3 ^ w / 2
  · have hd : tdig w x = x := tdig_eq_self_of_bounds w (by omega) (by omega)
    rw [tquot_of_tdig_eq w hd]; omega
  · have hmul : 3 ^ w * (tquot w x).natAbs ≤ x.natAbs + (tdig w x).natAbs := by
      have h1 : (((3 ^ w : ℕ) : ℤ) * tquot w x).natAbs = 3 ^ w * (tquot w x).natAbs := by
        rw [Int.natAbs_mul]; rfl
      rw [← h1, show ((3 ^ w : ℕ) : ℤ) * tquot w x = x - tdig w x by linarith]; omega
    have hlt : 3 ^ w * (tquot w x).natAbs < 3 ^ w * x.natAbs := by
      have hge : 3 * x.natAbs ≤ 3 ^ w * x.natAbs := Nat.mul_le_mul_right x.natAbs h3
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

private theorem tnafWeightAux_eq {w f₁ f₂ : ℕ} (hw : 1 ≤ w) {x : ℤ}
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

theorem tnafWeight_div3 {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hd3 : x % 3 = 0) :
    tnafWeight w x = tnafWeight w (x / 3) := by
  by_cases hx : x = 0
  · subst hx; simp [tnafWeight_zero]
  · unfold tnafWeight
    obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
    rw [hf, tnafWeightAux]; simp only [hx, hd3, ↓reduceIte]
    exact tnafWeightAux_eq hw (by omega) le_rfl

theorem tnafWeight_cop3 {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hcop : x % 3 ≠ 0) :
    tnafWeight w x = 1 + tnafWeight w (tquot w x) := by
  have hx : x ≠ 0 := by intro h0; rw [h0] at hcop; simp at hcop
  unfold tnafWeight
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, tnafWeightAux]; simp only [hx, hcop, ↓reduceIte]
  have hlt := tquot_natAbs_lt hw hx
  rw [tnafWeightAux_eq hw (by omega) le_rfl]

theorem tnafWeight_pos {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hx : x ≠ 0) : 1 ≤ tnafWeight w x := by
  have hall : ∀ n (x : ℤ), x.natAbs ≤ n → x ≠ 0 → 1 ≤ tnafWeight w x := by
    intro n; induction n with
    | zero => intro x hx1 hx0; omega
    | succ n ih =>
      intro x hx1 hx0
      by_cases hd3 : x % 3 = 0
      · rw [tnafWeight_div3 hw hd3]; exact ih (x / 3) (by omega) (by omega)
      · rw [tnafWeight_cop3 hw hd3]; omega
  exact hall x.natAbs x le_rfl hx

theorem tnafWeight_three_pow_mul {w : ℕ} (hw : 1 ≤ w) (k : ℕ) (x : ℤ) :
    tnafWeight w ((3 : ℤ) ^ k * x) = tnafWeight w x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, tnafWeight_div3 hw (by omega), Int.mul_ediv_cancel_left _ (by decide), ih]

theorem tnafWeight_neg {w : ℕ} (hw : 1 ≤ w) (x : ℤ) : tnafWeight w (-x) = tnafWeight w x := by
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

private theorem tnafTopAux_eq {w f₁ f₂ : ℕ} (hw : 1 ≤ w) {x : ℤ}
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

theorem tnafTop_div3 {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hx : x ≠ 0) (hd3 : x % 3 = 0) :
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

theorem tnafTop_cop3_ne {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hcop : x % 3 ≠ 0) (hq : tquot w x ≠ 0) :
    tnafTop w x = w + tnafTop w (tquot w x) := by
  have hx : x ≠ 0 := by intro h0; rw [h0] at hcop; simp at hcop
  unfold tnafTop
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, tnafTopAux]; simp only [hx, hcop, hq, ↓reduceIte]
  have hlt := tquot_natAbs_lt hw hx
  rw [tnafTopAux_eq hw (by omega) le_rfl]

theorem tnafTop_three_pow_mul {w : ℕ} (hw : 1 ≤ w) (k : ℕ) {x : ℤ} (hx : x ≠ 0) :
    tnafTop w ((3 : ℤ) ^ k * x) = k + tnafTop w x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : (3 : ℤ) ^ (k + 1) * x ≠ 0 := mul_ne_zero (by positivity) hx
    rw [tnafTop_div3 hw hne (by rw [pow_succ', mul_assoc]; omega),
      pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ (by decide), ih]; omega

theorem tnafTop_neg {w : ℕ} (hw : 1 ≤ w) (x : ℤ) : tnafTop w (-x) = tnafTop w x := by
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

/-- **Universal `t`-NAF Addition Isolation (`∀ w ≥ 1`)**:
if `A ≠ 0`, `Z ≠ 0`, and `tnafTop w A + w ≤ g`, then `A + 3^g * Z` splits with ZERO carry/borrow! -/
theorem tnaf_isolation {w : ℕ} (hw : 1 ≤ w) :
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

/-- **Sharp `t`-NAF Upper Magnitude Bound (`∀ w ≥ 1`)**: `2 * |x| ≤ 3 ^ (tnafTop w x + w) - 1`! -/
theorem tnaf_two_mul_natAbs_le_pred_pow {w : ℕ} (hw : 1 ≤ w) (x : ℤ) :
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

theorem tnaf_two_mul_natAbs_lt {w : ℕ} (hw : 1 ≤ w) (x : ℤ) :
    2 * x.natAbs < 3 ^ (tnafTop w x + w) := by
  have h1 := tnaf_two_mul_natAbs_le_pred_pow hw x
  have hpow : 1 ≤ 3 ^ (tnafTop w x + w) := Nat.one_le_pow _ _ (by decide)
  omega

/-- **Sharp `t`-NAF Converse Magnitude Bound (`∀ w ≥ 1`)**: `2 * |x| < 3 ^ (m + 1) → tnafTop w x ≤ m`! -/
theorem tnafTop_le_of_two_mul_natAbs_lt {w : ℕ} (hw : 1 ≤ w) :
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
        have h3 := three_pow_ge_three hw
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
          have h3 := three_pow_ge_three hw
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

theorem tRealizes_props {w C : ℕ} (hw : 1 ≤ w) (hCw : w ≤ C) {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}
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

theorem tRealizes_last_pos {w C : ℕ} (hw : 1 ≤ w) (hCw : w ≤ C) {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}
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

theorem tRealizes_concat {w C : ℕ} (hw : 1 ≤ w) (hCw : w ≤ C) {du dz : ℤ} {ru rz : List (ℕ × ℤ)} {A Z : ℤ}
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

private theorem tnafEncodeAux_eq {w C f₁ f₂ gap : ℕ} (hw : 1 ≤ w) {x : ℤ}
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

theorem tnafEncode_sound {w C : ℕ} (hw : 1 ≤ w) {x : ℤ} (hcop : x % 3 ≠ 0) :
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

theorem tChunkVal_props {w : ℕ} (hw : 1 ≤ w) :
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

/-! ## §2. Universal Backward `t`-NAF Carry-Isolation Theorems (`∀ w ≥ 1`, `2^v < 3^(C + 1 - 2*w)`) -/

section BackwardTNAFIsolation

private theorem two_pow_mul_cop3 {x : ℤ} (hcop : x % 3 ≠ 0) (v : ℕ) :
    ((2 : ℤ) ^ v * x) % 3 ≠ 0 := by
  induction v with
  | zero => simpa using hcop
  | succ v ih => rw [pow_succ', mul_assoc]; omega

/-- **Universal Backward `t`-NAF Upper-Chunk Carry Isolation (`∀ w ≥ 1`, `2^v < 3^(C + 1 - 2*w)`)**:
multiplying an uncapped chunk + tail by `2^v` isolates cleanly with ZERO carry/borrow! -/
theorem tnaf_bwd_mul_carry_isolation {w C v : ℕ} (hw : 1 ≤ w) (hC : 2 * w ≤ C)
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

/-- **Universal Backward `t`-NAF Syracuse Bottom-Chunk Carry Isolation (`∀ w ≥ 1`, `2^v < 3^(C + 1 - 2*w)`)**:
if `2^v * y = 3 * x + 1` with `3 ∤ x`, then `3 ∣ (2^v * A - 1)`, `bOut = (2^v * A - 1)/3` is `3`-coprime,
and `x = bOut + 3^(t + gr - 1) * (2^v * z)` isolates in `t`-NAF with ZERO carry/borrow! -/
theorem tnaf_bwd_syr_carry_isolation {w C v : ℕ} (hw : 1 ≤ w) (hC : 2 * w ≤ C)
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

theorem tWeightLeAux_eq {w : ℕ} (_hw : 1 ≤ w) :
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

private theorem tKeyPosRest_eq {w : ℕ} (hw : 1 ≤ w) (C : ℕ) :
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

theorem tKeyPosCop3_eq {w C W n : ℕ} (hw : 1 ≤ w) (hW : 1 ≤ W) (hcop : n % 3 ≠ 0)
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

/-- **Sharp Universal `t`-NAF Prefix-Weight Cutoff Theorem (`∀ w ≥ 1, ∀ rem ≥ 1`)**:
Whenever `tnafPrefixCutAux w H M f pos rem |b| = some cut` (`cut = pos_rem + 1`), `(3 : ℤ)^s ∣ (x - b)`
with `cut ≤ pos + s` (ONLY needing congruence mod `3^(pos_rem + 1)`!), AND `3^(cut - pos + (w - 1)) < 2 * |x|`,
`x` MUST have **`rem + 1 ≤ tnafWeight w x`**! -/
theorem tnafPrefixCutAux_sound {w : ℕ} (hw : 1 ≤ w) :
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


/-- **Sharp-Prefix-Cutoff Universal Upper-Chunk Enumerator (`∀ w ≥ 1, ∀ W ≥ 2`)**:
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

private theorem tAllFromUpNat_sound {w W C v : ℕ} (hw : 1 ≤ w) (hW : 2 ≤ W) (_hv1 : 1 ≤ v)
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

theorem t_has_upEntry {w W C v : ℕ} (hw : 1 ≤ w) (hW : 2 ≤ W) (hv1 : 1 ≤ v)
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

theorem checkTnafChunksNat_sound {w W C v : ℕ} (hw : 1 ≤ w) (hW : 2 ≤ W) (hC : 2 * w ≤ C) (hv1 : 1 ≤ v)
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



/-- **Balanced Ternary (`w = 1`) Weight Parity Theorem (`∀ x : ℤ`)**:
Every integer satisfies `(tnafWeight 1 x : ℤ) % 2 = x % 2`; in particular every odd integer has ODD
balanced-ternary weight, so `6 ≤ tnafWeight 1 (x : ℤ)` automatically upgrades to **`7 ≤ tnafWeight 1 (x : ℤ)`**! -/
theorem tnafWeight_one_mod_two (x : ℤ) : (tnafWeight 1 x : ℤ) % 2 = x % 2 := by
  suffices h : ∀ (f : ℕ) (z : ℤ), z.natAbs ≤ f → (tnafWeightAux 1 f z : ℤ) % 2 = z % 2 from h x.natAbs x le_rfl
  intro f; induction f with
  | zero => intro z hz; have hz0 : z = 0 := (by omega); rw [hz0]; rfl
  | succ f ih =>
    intro z hz
    simp only [tnafWeightAux]
    split_ifs with h0 h3
    · subst h0; simp
    · have hlt : (z / 3).natAbs < z.natAbs := by omega
      rw [ih (z / 3) (by omega)]; omega
    · have hlt := tquot_natAbs_lt (by decide : 1 ≤ 1) h0
      have hdecomp := tdig_add_mul_tquot 1 z
      have hbd := tdig_bounds 1 z
      have hmod := tdig_mod_three (by decide : 1 ≤ 1) z
      have hd_odd : tdig 1 z = 1 ∨ tdig 1 z = -1 := by omega
      push_cast; rw [Int.add_emod, ih (tquot 1 z) (by omega)]
      rcases hd_odd with hd | hd <;> rw [hd] at hdecomp <;> omega

/-- Exact decomposition of `TRealizes` at an uncapped gap `g < C` after an uncapped prefix `pref`. -/
private theorem tRealizes_append_uncapped {w C : ℕ} (_hw : 1 ≤ w) (_hCw : w ≤ C) :
    ∀ {d₀ d₁ : ℤ} {pref rest : List (ℕ × ℤ)} {g : ℕ} {y : ℤ},
      (∀ p ∈ pref, w ≤ p.1 ∧ p.1 < C) →
      w ≤ g → g < C →
      TRealizes w C d₀ (pref ++ (g, d₁) :: rest) y →
      ∃ z, TRealizes w C d₁ rest z ∧ y = tChunkVal d₀ pref + (3 : ℤ) ^ (tChunkTop pref + g) * z := by
  intro d₀ d₁ pref
  induction pref generalizing d₀ with
  | nil =>
    intro rest g y _ hgw hgC hy
    generalize hl : [] ++ (g, d₁) :: rest = l at hy
    cases hy with
    | single => simp at hl
    | step d₀ d₁' g' gr rest' z _ _ _ hmin hz =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨⟨rfl, rfl⟩, rfl⟩
      have hgr : gr = g := by omega
      subst hgr
      exact ⟨z, hz, by simp [tChunkVal, tChunkTop]⟩
  | cons p tl ih =>
    rcases p with ⟨g₀, d'⟩
    intro rest g y hpref hgw hgC hy
    have hp0 := hpref (g₀, d') (List.mem_cons_self ..)
    have htl := fun q hq => hpref q (List.mem_cons_of_mem _ hq)
    generalize hl : ((g₀, d') :: tl) ++ (g, d₁) :: rest = l at hy
    cases hy with
    | single => simp at hl
    | step d₀ d₁' g' gr₀ rest' z₀ _ _ _ hmin hz₀ =>
      simp only [List.cons_append, List.cons.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨⟨rfl, rfl⟩, rfl⟩
      have hgr0 : gr₀ = g₀ := by omega
      subst hgr0
      obtain ⟨z, hz, hz0_eq⟩ := ih htl hgw hgC hz₀
      refine ⟨z, hz, ?_⟩
      rw [hz0_eq, tChunkVal, tChunkTop, pow_add]; ring

/-- **100% Pure-`ℕ` `v`-Outside Recursive Prefix-Pruned Backward `t`-NAF Checker (`∀ w ≥ 1, ∀ W ≥ 2`)**:
Fixes the `2`-adic drop `v` OUTSIDE the digit tree and applies our Sharp Prefix-Weight Cutoff
(`tnafPrefixCutAux`) at EVERY intermediate depth `wt = 1 .. W - 1` (`31×–50×` speedup on Weight-`5` `BT W ≤ 5`!)! -/
def checkTnafRec (w W C v : ℕ) (tree : RankBst) (upReg upTop : TUpBst) :
    ℕ → ℕ → Bool → Bool → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | rem + 1, curKey, lastPos, neg, mag, top, wt =>
    let M := 3 ^ w
    let H := M / 2
    let M3 := 3 ^ (w - 1)
    let p2 := 2 ^ v
    let magEven := mag % 2 == 0
    let okR1 :=
      if !lastPos || neg || mag ≤ 1 || magEven then true
      else
        let x := (p2 * mag - 1) / 3
        if x ≤ 1 || x % 3 == 0 then true
        else match tKeyPosCop3 w H M C W x with
          | none => true
          | some kx => decide (tree.get kx < tree.get curKey)
    let bmag := bwdNumNat neg mag v / 3
    let okGe2 :=
      if W ≤ wt then true
      else match upReg, upTop with
        | .leaf, .leaf => true
        | _, _ =>
          if bmag % 3 == 0 || !tWeightLeAux H M bmag (W - 1) bmag then true
          else
            let wb := tnafWeightNatAux H M bmag bmag
            let encB := tnafEncodeNat w H M C neg bmag
            let topB := tnafTopNatAux w H M bmag bmag
            checkTnafChunksNat w W C tree upReg upTop curKey wt (keyTNat w C encB.1 encB.2) wb
              top 1 topB (W - wt)
    let okNext :=
      if W ≤ wt then true
      else if wt + 1 == W then
        if bmag % 3 == 0 && 1 ≤ top + w - 1 then true
        else
          let gHi :=
            if bmag % 3 == 0 then 1
            else
              let tCut := match tnafPrefixCutAux w H M bmag 0 W bmag with
                | some cut => if M3 < p2 then cut + 1 else cut + w
                | none => top + C
              if tCut ≤ top + w then 0 else min (C - 1) (tCut - 1 - top)
          if gHi < w then true
          else checkRange w gHi fun g =>
            let pw := 3 ^ (top + g)
            checkCop6 H magEven fun k =>
              let y := if neg then k * pw - mag else k * pw + mag
              let x := (p2 * y - 1) / 3
              if x ≤ 1 || x % 3 == 0 then true
              else match tKeyPosCop3 w H M C W x with
                | none => true
                | some kx => decide (tree.get kx < tree.get (keyTStep w C curKey g (H + 1 + k)))
      else
        if bmag % 3 == 0 && 1 ≤ top + w - 1 then true
        else
          let gHi :=
            if bmag % 3 == 0 then 1
            else
              let tCut := match tnafPrefixCutAux w H M bmag 0 W bmag with
                | some cut => if M3 < p2 then cut + 1 else cut + w
                | none => top + C
              if tCut ≤ top + w then 0 else min (C - 1) (tCut - 1 - top)
          if gHi < w then true
          else checkRange w gHi fun g =>
            let nt := top + g
            let pw := 3 ^ nt
            tCheckCop3Dig w fun e dneg dmag =>
              let nxt := snAdd neg mag dneg (dmag * pw)
              checkTnafRec w W C v tree upReg upTop rem (keyTStep w C curKey g e) (!dneg) nxt.1 nxt.2 nt (wt + 1)
    okR1 && okGe2 && okNext

/-- `ge2` chunk-composition check helper for sharding heavy low-`v` nodes without unfolding BSTs. -/
def checkTnafNodeGe2 (w W C v : ℕ) (tree : RankBst) (upReg upTop : TUpBst)
    (curKey : ℕ) (neg : Bool) (mag top wt : ℕ) : Bool :=
  let M := 3 ^ w
  let H := M / 2
  let bmag := bwdNumNat neg mag v / 3
  let wb := tnafWeightNatAux H M bmag bmag
  let encB := tnafEncodeNat w H M C neg bmag
  let topB := tnafTopNatAux w H M bmag bmag
  checkTnafChunksNat w W C tree upReg upTop curKey wt (keyTNat w C encB.1 encB.2) wb
    top 1 topB (W - wt)

/-- Band slice helper for sharding heavy low-`v` (`v = 1, 2`) nodes at arbitrary depth. -/
def checkTnafRecBand (w W C v : ℕ) (tree : RankBst) (upReg upTop : TUpBst)
    (rem curKey : ℕ) (neg : Bool) (mag top wt gLo gHi : ℕ) : Bool :=
  checkRange gLo gHi fun g =>
    let nt := top + g
    let pw := 3 ^ nt
    tCheckCop3Dig w fun e dneg dmag =>
      let nxt := snAdd neg mag dneg (dmag * pw)
      checkTnafRec w W C v tree upReg upTop rem (keyTStep w C curKey g e) (!dneg) nxt.1 nxt.2 nt (wt + 1)

/-- Carry-isolated `g = C` branch of `checkTnafRec_sound` (factored out for crisp heartbeat budget). -/
private theorem checkTnafRec_sound_cap {w W C v : ℕ} (hw : 1 ≤ w) (hW : 2 ≤ W) (hC : 2 * w ≤ C)
    (hv1 : 1 ≤ v) (hv_lt : 2 ^ v < 3 ^ (C + 1 - 2 * w))
    {tree : RankBst} {upReg upTop : TUpBst}
    {x y : ℕ} (hstep : 2 ^ v * y = 3 * x + 1) (hx3 : x % 3 ≠ 0) (hy_gt : 1 < y)
    (hwx : tnafWeight w (x : ℤ) ≤ W)
    {d₀ d₁ : ℤ} {pref tl : List (ℕ × ℤ)} {neg : Bool} {mag : ℕ}
    (hGe2 : (if W ≤ pref.length + 1 then true
      else match upReg, upTop with
        | .leaf, .leaf => true
        | _, _ =>
          if bwdNumNat neg mag v / 3 % 3 == 0 ||
              !tWeightLeAux (3 ^ w / 2) (3 ^ w) (bwdNumNat neg mag v / 3) (W - 1) (bwdNumNat neg mag v / 3) then true
          else checkTnafChunksNat w W C tree upReg upTop (keyT w C d₀ pref) (pref.length + 1)
            (keyTNat w C (tnafEncodeNat w (3 ^ w / 2) (3 ^ w) C neg (bwdNumNat neg mag v / 3)).1
              (tnafEncodeNat w (3 ^ w / 2) (3 ^ w) C neg (bwdNumNat neg mag v / 3)).2)
            (tnafWeightNatAux (3 ^ w / 2) (3 ^ w) (bwdNumNat neg mag v / 3) (bwdNumNat neg mag v / 3))
            (tChunkTop pref) 1
            (tnafTopNatAux w (3 ^ w / 2) (3 ^ w) (bwdNumNat neg mag v / 3) (bwdNumNat neg mag v / 3))
            (W - (pref.length + 1))) = true)
    (hup : tAllUpOkNat w W C v upReg upTop = true)
    (hy : TRealizes w C d₀ (pref ++ (C, d₁) :: tl) (y : ℤ))
    (hlen : (pref ++ (C, d₁) :: tl).length + 1 ≤ W)
    (hpref : ∀ p ∈ pref, w ≤ p.1 ∧ p.1 < C ∧ tdig w p.2 = p.2 ∧ p.2 % 3 ≠ 0)
    (hval_A : snVal neg mag = tChunkVal d₀ pref) :
    ∃ d₀' rest', TRealizes w C d₀' rest' (x : ℤ) ∧
      rest'.length + 1 ≤ W ∧
      tree.get (keyT w C d₀' rest') < tree.get (keyT w C d₀ (pref ++ (C, d₁) :: tl)) := by
  have hCw : w ≤ C := by omega
  obtain ⟨_, _, _, _, hd₀, hd₀cop, _⟩ := tRealizes_props hw hCw hy
  set A : ℤ := tChunkVal d₀ pref
  set top : ℕ := tChunkTop pref
  set wt : ℕ := pref.length + 1
  obtain ⟨hAne, _, hAtop⟩ := tChunkVal_props hw hd₀ hd₀cop (fun p hp => ⟨(hpref p hp).1, (hpref p hp).2.2⟩)
  have hmag_pos : 1 ≤ mag := by
    by_contra h0; have hm0 : mag = 0 := by omega
    rw [hm0] at hval_A; cases neg <;> simp [snVal] at hval_A <;> exact hAne hval_A.symm
  obtain ⟨hdiv3, hbOut_cop, hbOut_ne, hbOut_top, gr, hgrC, z, hz, hzne, _, hx_eq, hx_wt⟩ :=
    tnaf_bwd_syr_carry_isolation hw hC hv1 hv_lt hstep hx3
      (fun q hq => ⟨(hpref q hq).1, (hpref q hq).2.1⟩) hy
  set bOut : ℤ := ((2 : ℤ) ^ v * A - 1) / 3
  have hz_pos : 0 < z := by
    have hA_lt := tnaf_two_mul_natAbs_lt hw A
    rw [hAtop] at hA_lt
    have hpow : 3 ^ (top + w) ≤ 3 ^ (top + gr) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2A : 2 * A.natAbs < 3 ^ (top + gr) := lt_of_lt_of_le hA_lt hpow
    have hA_lt_z : (A.natAbs : ℤ) < (3 : ℤ) ^ (top + gr) := by
      exact_mod_cast (by omega : A.natAbs < 3 ^ (top + gr))
    have hy_sp : (y : ℤ) = A + (3 : ℤ) ^ (top + gr) * z := by
      have h3b : 3 * bOut = (2 : ℤ) ^ v * A - 1 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv3)
      have h3x : 3 * (x : ℤ) + 1 = (2 : ℤ) ^ v * (y : ℤ) := by exact_mod_cast hstep.symm
      have h3pow : 3 * (3 : ℤ) ^ (top + gr - 1) = (3 : ℤ) ^ (top + gr) := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ top + gr by omega)
        rw [he, show 1 + e - 1 = e by omega, show 1 + e = e + 1 by omega, pow_succ']
      apply mul_left_cancel₀ (show (2 : ℤ) ^ v ≠ 0 by positivity)
      have hmul : 3 * (x : ℤ) + 1 = 3 * bOut + 1 + 3 * ((3 : ℤ) ^ (top + gr - 1) * ((2 : ℤ) ^ v * z)) := by
        rw [hx_eq]; ring
      have : (2 : ℤ) ^ v * (y : ℤ) = (2 : ℤ) ^ v * A + (3 : ℤ) ^ (top + gr) * ((2 : ℤ) ^ v * z) := by
        calc (2 : ℤ) ^ v * (y : ℤ) = 3 * (x : ℤ) + 1 := h3x.symm
          _ = (2 : ℤ) ^ v * A + (3 * (3 : ℤ) ^ (top + gr - 1)) * ((2 : ℤ) ^ v * z) := by linarith only [hmul, h3b]
          _ = (2 : ℤ) ^ v * A + (3 : ℤ) ^ (top + gr) * ((2 : ℤ) ^ v * z) := by rw [h3pow]
      rw [this]; ring
    by_contra hzle
    have hzle1 : z ≤ -1 := by omega
    have hpow_pos : (0 : ℤ) < (3 : ℤ) ^ (top + gr) := by positivity
    have : (3 : ℤ) ^ (top + gr) * z ≤ -((3 : ℤ) ^ (top + gr)) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hzle1 (le_of_lt hpow_pos); linarith only [h1]
    omega
  have h2zne : (2 : ℤ) ^ v * z ≠ 0 := mul_ne_zero (by positivity) hzne
  have hwt_2z : 1 ≤ tnafWeight w ((2 : ℤ) ^ v * z) := tnafWeight_pos hw h2zne
  have hwt_bOut : 1 ≤ tnafWeight w bOut := tnafWeight_pos hw hbOut_ne
  have hdiv_sn : ((2 : ℤ) ^ v * snVal neg mag - 1) % 3 = 0 := by rw [hval_A]; exact hdiv3
  obtain ⟨_, hbmag_val⟩ := bwdDiv3_spec neg hmag_pos hdiv_sn
  rw [hval_A] at hbmag_val
  change snVal neg (bwdNumNat neg mag v / 3) = bOut at hbmag_val
  have hbmag_abs : bOut.natAbs = bwdNumNat neg mag v / 3 := by rw [← hbmag_val, snVal_natAbs]
  have hbmag_m3 : bwdNumNat neg mag v / 3 % 3 ≠ 0 := by
    rw [← hbmag_abs]
    intro h0
    exact hbOut_cop (Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr (Nat.dvd_of_mod_eq_zero h0)))
  have hwb_eq : tnafWeightNatAux (3 ^ w / 2) (3 ^ w) (bwdNumNat neg mag v / 3) (bwdNumNat neg mag v / 3) =
      tnafWeight w bOut := by
    rw [tnafWeightNatAux_eq w]
    have : tnafWeight w bOut = tnafWeight w ((bwdNumNat neg mag v / 3 : ℕ) : ℤ) := by
      rw [← hbmag_val]; cases neg <;> simp [snVal, tnafWeight_neg hw]
    rw [this]; rfl
  have hle_eq : tWeightLeAux (3 ^ w / 2) (3 ^ w) (bwdNumNat neg mag v / 3) (W - 1) (bwdNumNat neg mag v / 3) = true := by
    rw [tWeightLeAux_eq hw, decide_eq_true_eq]
    have : tnafWeightAux w (bwdNumNat neg mag v / 3) ((bwdNumNat neg mag v / 3 : ℕ) : ℤ) = tnafWeight w bOut := by
      rw [← tnafWeightNatAux_eq w, hwb_eq]
    rw [this]
    exact Nat.le_sub_of_add_le (by linarith only [hx_wt, hwt_2z, hwx])
  have htopb_eq : tnafTopNatAux w (3 ^ w / 2) (3 ^ w) (bwdNumNat neg mag v / 3) (bwdNumNat neg mag v / 3) =
      tnafTop w bOut := by
    rw [tnafTopNatAux_eq w]
    have : tnafTop w bOut = tnafTop w ((bwdNumNat neg mag v / 3 : ℕ) : ℤ) := by
      rw [← hbmag_val]; cases neg <;> simp [snVal, tnafTop_neg hw]
    rw [this]; rfl
  have hencb_eq : tnafEncodeNat w (3 ^ w / 2) (3 ^ w) C neg (bwdNumNat neg mag v / 3) =
      (encTDig w (tnafEncode w C bOut).1, (tnafEncode w C bOut).2.map (fun p => (p.1, encTDig w p.2))) := by
    rw [tnafEncodeNat_eq w C neg, hbmag_val]
  have hnot_geW : ¬ W ≤ wt := by
    intro hle; simp only [wt, List.length_append, List.length_cons] at hlen hle; omega
  simp only [hnot_geW, ↓reduceIte] at hGe2
  have hck_chunks : checkTnafChunksNat w W C tree upReg upTop
      (keyT w C d₀ pref) wt (keyT w C (tnafEncode w C bOut).1 (tnafEncode w C bOut).2) (tnafWeight w bOut)
      top 1 (tnafTop w bOut) (W - wt) = true := by
    cases upReg with
    | leaf =>
      cases upTop with
      | leaf => exact checkTnafChunksNat_leaf ..
      | node _ _ _ _ =>
        simp only [show (bwdNumNat neg mag v / 3 % 3 == 0) = false by simp [hbmag_m3],
          hle_eq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          hwb_eq, htopb_eq, hencb_eq, keyTNat_eq_keyT] at hGe2
        exact hGe2
    | node _ _ _ _ =>
      simp only [show (bwdNumNat neg mag v / 3 % 3 == 0) = false by simp [hbmag_m3],
        hle_eq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hwb_eq, htopb_eq, hencb_eq, keyTNat_eq_keyT] at hGe2
      exact hGe2
  clear hGe2 hwb_eq hle_eq htopb_eq hencb_eq hbmag_val hbmag_abs hbmag_m3 hdiv_sn
  have hencB := tnafEncode_sound (C := C) hw hbOut_cop
  have hencB_len : (tnafEncode w C bOut).2.length + 1 = tnafWeight w bOut :=
    (tRealizes_props hw hCw hencB).2.2.2.1.symm
  obtain ⟨outD0', outRest', hreal', hrank'⟩ :=
    checkTnafChunksNat_sound hw hW hC hv1 hv_lt hup
      (basePos := 0) (prevTop := top) (prevShift := 1) (prevOutTop := tnafTop w bOut) (gr := gr)
      hck_chunks hz hz_pos rfl hencB_len.symm (by omega) (by omega)
      (by simp only [wt, List.length_append, List.length_cons] at hlen ⊢; omega) (by omega)
      (by simp only [wt, List.length_append, List.length_cons] at hlen ⊢; omega)
      hgrC (by omega) (by omega) hbOut_ne (by simp) hencB
  rw [zero_add, ← hx_eq] at hreal'
  have hlen' : outRest'.length + 1 ≤ W := by
    have := (tRealizes_props hw hCw hreal').2.2.2.1; omega
  exact ⟨outD0', outRest', hreal', hlen', hrank'⟩

/-- **Unified Soundness of `checkTnafRec` (`∀ w ≥ 1, ∀ W ≥ 2`, `2^v < 3^(C + 1 - 2*w)`)**! -/
theorem checkTnafRec_sound {w W C v : ℕ} (hw : 1 ≤ w) (hW : 2 ≤ W) (hC : 2 * w ≤ C)
    (hv1 : 1 ≤ v) (hv_lt : 2 ^ v < 3 ^ (C + 1 - 2 * w))
    {tree : RankBst} {upReg upTop : TUpBst}
    (hup : tAllUpOkNat w W C v upReg upTop = true)
    {x y : ℕ} (hstep : 2 ^ v * y = 3 * x + 1)
    (hx_odd : x % 2 = 1) (hx_gt : 1 < x) (hx3 : x % 3 ≠ 0)
    (hy_odd : y % 2 = 1) (hy_gt : 1 < y) (hy3 : y % 3 ≠ 0)
    (hwx : tnafWeight w (x : ℤ) ≤ W) :
    ∀ {rem : ℕ} {d₀ : ℤ} {pref rest : List (ℕ × ℤ)} {lastPos neg : Bool} {mag : ℕ},
      checkTnafRec w W C v tree upReg upTop rem
        (keyT w C d₀ pref) lastPos neg mag (tChunkTop pref) (pref.length + 1) = true →
      rest.length + 1 ≤ rem →
      TRealizes w C d₀ (pref ++ rest) (y : ℤ) →
      (pref ++ rest).length + 1 ≤ W →
      (∀ p ∈ pref, w ≤ p.1 ∧ p.1 < C ∧ tdig w p.2 = p.2 ∧ p.2 % 3 ≠ 0) →
      snVal neg mag = tChunkVal d₀ pref →
      lastPos = decide (0 < (match pref.getLast? with | none => d₀ | some p => p.2)) →
      ∃ d₀' rest', TRealizes w C d₀' rest' (x : ℤ) ∧
        rest'.length + 1 ≤ W ∧
        tree.get (keyT w C d₀' rest') < tree.get (keyT w C d₀ (pref ++ rest)) := by
  have hCw : w ≤ C := by omega
  have hnum : 2 ^ v * y - 1 = 3 * x := by omega
  have hx_div : (2 ^ v * y - 1) / 3 = x := by rw [hnum]; exact Nat.mul_div_cancel_left x (by decide)
  have hk_x := tKeyPosCop3_eq (C := C) hw (by omega) hx3 hwx
  have hdiv_y : ((2 : ℤ) ^ v * (y : ℤ) - 1) % 3 = 0 := by
    have : ((2 ^ v * y : ℕ) : ℤ) = (3 * x + 1 : ℤ) := by exact_mod_cast hstep
    push_cast at this; omega
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ hrem; omega
  | succ rem ih =>
    intro d₀ pref rest lastPos neg mag hrec hrem hy hlen hpref hval_A hlastP
    obtain ⟨_, _, _, _, hd₀, hd₀cop, hrest_all⟩ := tRealizes_props hw hCw hy
    set A : ℤ := tChunkVal d₀ pref
    set top : ℕ := tChunkTop pref
    set wt : ℕ := pref.length + 1
    obtain ⟨hAne, hAm3, hAtop⟩ := tChunkVal_props hw hd₀ hd₀cop (fun p hp => ⟨(hpref p hp).1, (hpref p hp).2.2⟩)
    have hmag_pos : 1 ≤ mag := by
      by_contra h0; have hm0 : mag = 0 := by omega
      rw [hm0] at hval_A; cases neg <;> simp [snVal] at hval_A <;> exact hAne hval_A.symm
    simp only [checkTnafRec, Bool.and_eq_true] at hrec
    have hR1 := hrec.1.1
    have hGe2 := hrec.1.2
    have hNext := hrec.2
    clear hrec
    cases rest with
    | nil =>
      clear hGe2 hNext
      rw [List.append_nil] at hy hlen ⊢
      have hy_eq : (y : ℤ) = A := tRealizes_no_cap (fun p hp => ⟨(hpref p hp).1, (hpref p hp).2.1⟩) hy
      have hlast_pos : 0 < (match pref.getLast? with | none => d₀ | some p => p.2) :=
        tRealizes_last_pos hw hCw hy (by omega)
      have hlp_t : lastPos = true := by rw [hlastP]; simp [hlast_pos]
      have hval_y : snVal neg mag = (y : ℤ) := by rw [hval_A, ← hy_eq]
      have hneg_f : neg = false := by
        cases neg with
        | false => rfl
        | true => simp [snVal] at hval_y; omega
      have hmag_y : mag = y := by rw [hneg_f] at hval_y; simp [snVal] at hval_y; exact hval_y
      rw [hlp_t, hneg_f, hmag_y] at hR1
      simp only [Bool.not_true, show ¬ y ≤ 1 by omega, decide_false,
        show (y % 2 == 0) = false by simp [hy_odd], Bool.false_eq_true, ↓reduceIte,
        hx_div, hk_x, show ¬ x ≤ 1 by omega, show (x % 3 == 0) = false by simp [hx3],
        Bool.or_self, decide_eq_true_eq] at hR1
      have henc := tnafEncode_sound (C := C) hw (by omega : (x : ℤ) % 3 ≠ 0)
      have henc_len : (tnafEncode w C (x : ℤ)).2.length + 1 ≤ W := by
        have := (tRealizes_props hw hCw henc).2.2.2.1; omega
      exact ⟨_, _, henc, henc_len, hR1⟩
    | cons p tl =>
      rcases p with ⟨g, d₁⟩
      have hp1 := hrest_all (g, d₁) (by simp)
      by_cases hgC : g < C
      · clear hR1 hGe2
        obtain ⟨z, hz, hy_decomp⟩ := tRealizes_append_uncapped hw hCw
          (fun q hq => ⟨(hpref q hq).1, (hpref q hq).2.1⟩) hp1.1 hgC hy
        obtain ⟨hzne, hzm3, _, _, _, _, _⟩ := tRealizes_props hw hCw hz
        have hdiv_A : ((2 : ℤ) ^ v * A - 1) % 3 = 0 := by
          have h3dvd : (3 : ℤ) ∣ (3 : ℤ) ^ (top + g) := by
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ top + g by omega)
            rw [he, show 1 + e = e + 1 by omega, pow_succ']; exact dvd_mul_right 3 _
          obtain ⟨t, ht⟩ := h3dvd
          have hymA : (y : ℤ) % 3 = A % 3 := by rw [hy_decomp, ht, mul_assoc, Int.add_mul_emod_self_left]
          rw [Int.sub_emod, Int.mul_emod, ← hymA, ← Int.mul_emod, ← Int.sub_emod]; exact hdiv_y
        have hdiv_sn : ((2 : ℤ) ^ v * snVal neg mag - 1) % 3 = 0 := by rw [hval_A]; exact hdiv_A
        obtain ⟨_, hbmag_val⟩ := bwdDiv3_spec neg hmag_pos hdiv_sn
        rw [hval_A] at hbmag_val
        set B : ℤ := ((2 : ℤ) ^ v * A - 1) / 3
        have hbmag_abs : B.natAbs = bwdNumNat neg mag v / 3 := by rw [← hbmag_val, snVal_natAbs]
        have hx_sub_B : (x : ℤ) - B = (3 : ℤ) ^ (top + g - 1) * ((2 : ℤ) ^ v * z) := by
          have h3B : 3 * B = (2 : ℤ) ^ v * A - 1 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv_A)
          have h3x : 3 * (x : ℤ) + 1 = (2 : ℤ) ^ v * (y : ℤ) := by exact_mod_cast hstep.symm
          have h3pow : 3 * (3 : ℤ) ^ (top + g - 1) = (3 : ℤ) ^ (top + g) := by
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ top + g by omega)
            rw [he, show 1 + e - 1 = e by omega, show 1 + e = e + 1 by omega, pow_succ']
          have h3mul : 3 * ((x : ℤ) - B) = 3 * ((3 : ℤ) ^ (top + g - 1) * ((2 : ℤ) ^ v * z)) := by
            calc 3 * ((x : ℤ) - B) = (2 : ℤ) ^ v * (y : ℤ) - (2 : ℤ) ^ v * A := by linarith
              _ = (2 : ℤ) ^ v * ((3 : ℤ) ^ (top + g) * z) := by rw [hy_decomp]; ring
              _ = (3 : ℤ) ^ (top + g) * ((2 : ℤ) ^ v * z) := by ring
              _ = 3 * ((3 : ℤ) ^ (top + g - 1) * ((2 : ℤ) ^ v * z)) := by rw [← h3pow]; ring
          linarith
        have hA_lt := tnaf_two_mul_natAbs_lt hw A
        rw [hAtop] at hA_lt
        have hpow_le : 3 ^ (top + w) ≤ 3 ^ (top + g) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2A : 2 * A.natAbs < 3 ^ (top + g) := lt_of_lt_of_le hA_lt hpow_le
        have hz_pos : 1 ≤ z := by
          by_contra hzle
          have hzle1 : z ≤ -1 := by omega
          have hpow_pos : (0 : ℤ) < (3 : ℤ) ^ (top + g) := by positivity
          have hmul : (3 : ℤ) ^ (top + g) * z ≤ -((3 : ℤ) ^ (top + g)) := by
            have := Int.mul_le_mul_of_nonneg_left hzle1 (le_of_lt hpow_pos); linarith
          have h2Az : 2 * A < (3 : ℤ) ^ (top + g) := by
            have : (2 * A.natAbs : ℤ) < (3 : ℤ) ^ (top + g) := by exact_mod_cast h2A
            omega
          linarith
        have h2x_ge : 2 ^ v * 3 ^ (top + g - 1) ≤ 2 * (x : ℤ).natAbs := by
          have h2y : (3 : ℤ) ^ (top + g) + 1 ≤ 2 * (y : ℤ) := by
            have h2Az : -(3 : ℤ) ^ (top + g) < 2 * A := by
              have : (2 * A.natAbs : ℤ) < (3 : ℤ) ^ (top + g) := by exact_mod_cast h2A
              omega
            have hz1 : (3 : ℤ) ^ (top + g) ≤ (3 : ℤ) ^ (top + g) * z :=
              le_mul_of_one_le_right (by positivity) hz_pos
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
        have hbmag_cop_of_pos : 1 ≤ top + g - 1 → bwdNumNat neg mag v / 3 % 3 ≠ 0 := by
          intro h1
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h1
          have h3d : (3 : ℤ) ^ (top + g - 1) = 3 * (3 : ℤ) ^ e := by
            rw [he, show 1 + e = e + 1 by omega, pow_succ']
          have hx_sub' := hx_sub_B
          rw [h3d, mul_assoc] at hx_sub'
          have : B % 3 ≠ 0 := by omega
          rw [← hbmag_abs]; omega
        have hnot_skip_b : ¬ ((bwdNumNat neg mag v / 3 % 3 == 0) = true ∧ decide (1 ≤ top + w - 1) = true) := by
          rintro ⟨hm3, h1⟩
          rw [beq_iff_eq] at hm3
          rw [decide_eq_true_eq] at h1
          exact hbmag_cop_of_pos (by omega) hm3
        have hg_le_gHi : g ≤ (if (bwdNumNat neg mag v / 3 % 3 == 0) = true then 1
            else
              let tCut := match tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
                  (bwdNumNat neg mag v / 3) 0 W (bwdNumNat neg mag v / 3) with
                | some cut => if 3 ^ (w - 1) < 2 ^ v then cut + 1 else cut + w
                | none => top + C
              if tCut ≤ top + w then 0 else min (C - 1) (tCut - 1 - top)) := by
          by_cases hb0 : bwdNumNat neg mag v / 3 % 3 = 0
          · simp only [show (bwdNumNat neg mag v / 3 % 3 == 0) = true by simp [hb0], ↓reduceIte]
            by_contra hgt1
            exact hbmag_cop_of_pos (by omega) hb0
          · simp only [show (bwdNumNat neg mag v / 3 % 3 == 0) = false by simp [hb0], Bool.false_eq_true, ↓reduceIte]
            set tCut := match tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
                (bwdNumNat neg mag v / 3) 0 W (bwdNumNat neg mag v / 3) with
              | some cut => if 3 ^ (w - 1) < 2 ^ v then cut + 1 else cut + w
              | none => top + C
            have htCut_gt : top + g < tCut := by
              dsimp only [tCut]
              cases hcut : tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
                  (bwdNumNat neg mag v / 3) 0 W (bwdNumNat neg mag v / 3) with
              | none => exact Nat.add_lt_add_left hgC top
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
                    hcut (by omega) hbmag_abs (by omega) ⟨(2 : ℤ) ^ v * z, hx_sub_B⟩ hsz_sharp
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
                    hcut (by omega) hbmag_abs (by omega) ⟨(2 : ℤ) ^ v * z, hx_sub_B⟩ hsz_wide
                  omega
            split_ifs with hle_tw <;> omega
        have hnot_geW : ¬ W ≤ wt := by simp [wt] at hlen ⊢; omega
        simp only [hnot_geW, ↓reduceIte] at hNext
        by_cases hfin : wt + 1 = W
        · have htl_nil : tl = [] := by
            cases tl with
            | nil => rfl
            | cons _ _ => simp [wt] at hlen hfin; omega
          subst htl_nil
          simp only [show (wt + 1 == W) = true by simp [hfin], hnot_skip_b, ↓reduceIte] at hNext
          simp only [show ¬ (if (bwdNumNat neg mag v / 3 % 3 == 0) = true then 1
              else
                let tCut := match tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
                    (bwdNumNat neg mag v / 3) 0 W (bwdNumNat neg mag v / 3) with
                  | some cut => if 3 ^ (w - 1) < 2 ^ v then cut + 1 else cut + w
                  | none => top + C
                if tCut ≤ top + w then 0 else min (C - 1) (tCut - 1 - top)) < w by omega, ↓reduceIte] at hNext
          have hFg := checkRange_sound hNext hp1.1 hg_le_gHi
          have hz_eq : z = d₁ := by simpa [tChunkVal] using tRealizes_no_cap (by simp) hz
          have hd1_pos : 0 < d₁ := by omega
          have hd1_hi : d₁ ≤ ((3 ^ w / 2 : ℕ) : ℤ) := by have := (tdig_bounds w d₁).2; rwa [hp1.2.2.1] at this
          have hd1_nat : (d₁.toNat : ℤ) = d₁ := Int.toNat_of_nonneg (le_of_lt hd1_pos)
          have hd1_m3 : d₁.toNat % 3 ≠ 0 := by have := hp1.2.2.2; omega
          have he_d1 : 3 ^ w / 2 + 1 + d₁.toNat = encTDig w d₁ := by unfold encTDig; omega
          have hy_nat : (if neg then d₁.toNat * 3 ^ (top + g) - mag else d₁.toNat * 3 ^ (top + g) + mag) = y := by
            have hterm : ((d₁.toNat * 3 ^ (top + g) : ℕ) : ℤ) = (3 : ℤ) ^ (top + g) * d₁ := by
              rw [Nat.cast_mul, Nat.cast_pow, hd1_nat, mul_comm]; norm_num
            rw [hz_eq] at hy_decomp
            cases neg
            · simp only [Bool.false_eq_true, ↓reduceIte]
              simp only [snVal, Bool.false_eq_true, ↓reduceIte] at hval_A
              have : ((d₁.toNat * 3 ^ (top + g) + mag : ℕ) : ℤ) = (y : ℤ) := by
                rw [Nat.cast_add, hterm, hval_A]; linarith [hy_decomp]
              exact_mod_cast this
            · simp only [↓reduceIte]
              simp only [snVal, ↓reduceIte] at hval_A
              have : ((d₁.toNat * 3 ^ (top + g) : ℕ) : ℤ) - (mag : ℤ) = (y : ℤ) := by
                rw [hterm]; linarith [hy_decomp, hval_A]
              omega
          have hd1_par : d₁.toNat % 2 ≠ mag % 2 := by
            have h3odd : 3 ^ (top + g) % 2 = 1 := by
              have : 3 ^ (top + g) % 2 = (3 % 2) ^ (top + g) % 2 := Nat.pow_mod 3 _ 2
              simpa using this
            have hmul_mod : (d₁.toNat * 3 ^ (top + g)) % 2 = d₁.toNat % 2 := by
              rw [Nat.mul_mod, h3odd, mul_one, Nat.mod_mod]
            cases neg
            · simp only [Bool.false_eq_true, ↓reduceIte] at hy_nat; omega
            · simp only [↓reduceIte] at hy_nat
              have hge : mag ≤ d₁.toNat * 3 ^ (top + g) := by
                have hterm : ((d₁.toNat * 3 ^ (top + g) : ℕ) : ℤ) = (3 : ℤ) ^ (top + g) * d₁ := by
                  rw [Nat.cast_mul, Nat.cast_pow, hd1_nat, mul_comm]; norm_num
                rw [hz_eq] at hy_decomp; simp only [snVal, ↓reduceIte] at hval_A; omega
              omega
          have hFk := checkCop6_sound hFg (d := d₁.toNat) (by omega) hd1_m3 hd1_par
          rw [hy_nat, hx_div, hk_x, he_d1] at hFk
          simp only [show ¬ x ≤ 1 by omega, decide_false, show (x % 3 == 0) = false by simp [hx3],
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hFk
          have henc := tnafEncode_sound (C := C) hw (by omega : (x : ℤ) % 3 ≠ 0)
          have henc_len : (tnafEncode w C (x : ℤ)).2.length + 1 ≤ W := by
            have := (tRealizes_props hw hCw henc).2.2.2.1; omega
          refine ⟨_, _, henc, henc_len, ?_⟩
          rw [keyT_append_singleton]; exact hFk
        · simp only [show (wt + 1 == W) = false by simp [hfin], hnot_skip_b, Bool.false_eq_true, ↓reduceIte] at hNext
          simp only [show ¬ (if (bwdNumNat neg mag v / 3 % 3 == 0) = true then 1
              else
                let tCut := match tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
                    (bwdNumNat neg mag v / 3) 0 W (bwdNumNat neg mag v / 3) with
                  | some cut => if 3 ^ (w - 1) < 2 ^ v then cut + 1 else cut + w
                  | none => top + C
                if tCut ≤ top + w then 0 else min (C - 1) (tCut - 1 - top)) < w by omega, ↓reduceIte] at hNext
          have hNg := checkRange_sound hNext hp1.1 hg_le_gHi
          have hNd := tCheckCop3Dig_sound w hNg hp1.2.2.1 hp1.2.2.2
          set nxt := snAdd neg mag (decide (d₁ < 0)) (d₁.natAbs * 3 ^ (top + g))
          have hpref' : ∀ q ∈ pref ++ [(g, d₁)], w ≤ q.1 ∧ q.1 < C ∧ tdig w q.2 = q.2 ∧ q.2 % 3 ≠ 0 := by
            intro q hq
            rcases List.mem_append.mp hq with h1 | h2
            · exact hpref q h1
            · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hp1.1, hgC, hp1.2.2⟩
          have hd1_sn : snVal (decide (d₁ < 0)) (d₁.natAbs * 3 ^ (top + g)) = d₁ * (3 : ℤ) ^ (top + g) := by
            by_cases hneg : d₁ < 0
            · simp only [hneg, decide_true, snVal, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
              rw [← neg_mul, show -(d₁.natAbs : ℤ) = d₁ by omega]; norm_num
            · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
              rw [show (d₁.natAbs : ℤ) = d₁ by omega]; norm_num
          have hval_nxt : snVal nxt.1 nxt.2 = tChunkVal d₀ (pref ++ [(g, d₁)]) := by
            rw [snAdd_val, hval_A, hd1_sn, tChunkVal_append_singleton]; ring
          have htop_nxt : top + g = tChunkTop (pref ++ [(g, d₁)]) := by
            have h1 : ∀ l : List (ℕ × ℤ), tChunkTop (l ++ [(g, d₁)]) = tChunkTop l + g := by
              intro l; induction l with
              | nil => simp [tChunkTop]
              | cons q l' ihl => simp [tChunkTop, ihl]; omega
            exact (h1 pref).symm
          have hlen_nxt : wt + 1 = (pref ++ [(g, d₁)]).length + 1 := by simp [wt]
          have hkey_nxt : keyTStep w C (keyT w C d₀ pref) g (encTDig w d₁) = keyT w C d₀ (pref ++ [(g, d₁)]) :=
            (keyT_append_singleton w C d₀ pref g d₁).symm
          have hlast_nxt : (!decide (d₁ < 0)) =
              decide (0 < (match (pref ++ [(g, d₁)]).getLast? with | none => d₀ | some q => q.2)) := by
            rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
            have hd1ne : d₁ ≠ 0 := by intro h0; rw [h0] at hp1; exact hp1.2.2.2 (by simp)
            by_cases hneg : d₁ < 0 <;> simp [hneg, show d₁ < 0 → ¬ 0 < d₁ by omega, show ¬ d₁ < 0 → 0 < d₁ by omega]
          rw [hkey_nxt, htop_nxt, hlen_nxt] at hNd
          have hy' : TRealizes w C d₀ ((pref ++ [(g, d₁)]) ++ tl) (y : ℤ) := by simpa [List.append_assoc] using hy
          have hlen' : ((pref ++ [(g, d₁)]) ++ tl).length + 1 ≤ W := by simpa [List.append_assoc] using hlen
          obtain ⟨d₀', rest', hr', hl', hlt'⟩ :=
            ih hNd (by simp at hrem; omega) hy' hlen' hpref' hval_nxt hlast_nxt
          exact ⟨d₀', rest', hr', hl', by simpa [List.append_assoc] using hlt'⟩
      · clear hR1 hNext
        have hg_eq : g = C := by omega
        subst g
        exact checkTnafRec_sound_cap hw hW hC hv1 hv_lt hstep hx3 hy_gt hwx hGe2 hup hy hlen hpref hval_A

/-- **Top-Level Soundness of `v`-Outside `checkTnafRec`** (`∀ w ≥ 1, ∀ W ≥ 2`, `2^Vmax < 3^(C + 1 - 2*w)`):
Requires ONLY ONE root check per `(v, d₀)` with `3 ∣ (2^v * d₀ - 1)`! -/
theorem checkTnafRec_allV_sound {w W C Vmax : ℕ} (hw : 1 ≤ w) (hW : 2 ≤ W) (hC : 2 * w ≤ C)
    (hV : 2 ^ Vmax < 3 ^ (C + 1 - 2 * w))
    {tree : RankBst} {ups : ℕ → TUpBst × TUpBst}
    (hups : ∀ v, 1 ≤ v → v ≤ Vmax → tAllUpOkNat w W C v (ups v).1 (ups v).2 = true)
    (hroots : ∀ v, 1 ≤ v → v ≤ Vmax → ∀ (d₀ : ℤ), tdig w d₀ = d₀ → d₀ % 3 ≠ 0 →
      ((2 : ℤ) ^ v * d₀ - 1) % 3 = 0 →
      checkTnafRec w W C v tree (ups v).1 (ups v).2 W
        (encTDig w d₀) (!decide (d₀ < 0)) (decide (d₀ < 0)) d₀.natAbs 0 1 = true) :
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
  obtain ⟨_, _, hydig, _, hd₀, hd₀cop, _⟩ := tRealizes_props hw hCw hy
  have hdiv_d0 : ((2 : ℤ) ^ v * d₀ - 1) % 3 = 0 := by
    have hdiv_y : ((2 : ℤ) ^ v * (y : ℤ) - 1) % 3 = 0 := by
      have : ((2 ^ v * y : ℕ) : ℤ) = (3 * x + 1 : ℤ) := by exact_mod_cast hstep
      push_cast at this; omega
    have hdm3 : d₀ % 3 = (y : ℤ) % 3 := by rw [← hydig, tdig_mod_three hw]
    rw [Int.sub_emod, Int.mul_emod, hdm3, ← Int.mul_emod, ← Int.sub_emod]; exact hdiv_y
  have hd0_sn : snVal (decide (d₀ < 0)) d₀.natAbs = d₀ := by
    by_cases hneg : d₀ < 0
    · simp only [hneg, decide_true, snVal, ↓reduceIte]; omega
    · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte]; omega
  have hlast_0 : (!decide (d₀ < 0)) = decide (0 < d₀) := by
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hd₀cop; simp at hd₀cop
    by_cases hneg : d₀ < 0 <;> simp [hneg, show d₀ < 0 → ¬ 0 < d₀ by omega, show ¬ d₀ < 0 → 0 < d₀ by omega]
  exact checkTnafRec_sound hw hW hC hv1 hv_lt (hups v hv1 hvle) hstep hx_odd hx_gt hx3 hy_odd hy_gt hy3 hwx
    (pref := []) (rest := rest) (hroots v hv1 hvle d₀ hd₀ hd₀cop hdiv_d0)
    hlen hy hlen (by simp) (by simpa [tChunkVal] using hd0_sn) hlast_0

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
theorem tnaf_bwd_escape_of_step_cop3 {w C W Vmax M : ℕ} (hw : 1 ≤ w) (hCw : w ≤ C)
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
theorem tnaf_bwd_escape_of_step {w C W Vmax M : ℕ} (hw : 1 ≤ w) (hCw : w ≤ C)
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


/-! ## §4. One-Million-Drop (`v ≤ 20`, `2^20 = 1,048,576`) Weight-`5` Balanced Ternary (`BT W ≤ 5`, `max = 25`) & Uniform Double Exact Minimax (`= 26` & `= 27`) -/

section OneMillionWeightFiveBT

-- BT W<=5: C=14 W=5 Vmax=20 | nz=7108 ed=8425 max=25 nonempty_vs=[1, 2, 3, 4, 5, 6, 7, 8, 9, 11]
private def btW5Tree_L_L_L_L : RankBst := (.node 4915 3 (.node 4023 3 (.node 3575 1 (.node 3351 3 (.node 3239 1 (.node 3211 1 (.node 3199 10 (.node 223 4 (.node 111 6 .leaf .leaf) (.node 3195 17 .leaf .leaf)) (.node 3207 1 (.node 3203 7 .leaf .leaf) .leaf)) (.node 3227 1 (.node 3219 1 (.node 3215 1 .leaf .leaf) (.node 3223 1 .leaf .leaf)) (.node 3235 1 (.node 3231 1 .leaf .leaf) .leaf))) (.node 3323 6 (.node 3311 11 (.node 3247 1 (.node 3243 1 .leaf .leaf) (.node 3307 14 .leaf .leaf)) (.node 3319 8 (.node 3315 10 .leaf .leaf) .leaf)) (.node 3339 3 (.node 3331 3 (.node 3327 3 .leaf .leaf) (.node 3335 3 .leaf .leaf)) (.node 3347 3 (.node 3343 3 .leaf .leaf) .leaf)))) (.node 3463 2 (.node 3435 3 (.node 3423 13 (.node 3359 3 (.node 3355 3 .leaf .leaf) (.node 3419 15 .leaf .leaf)) (.node 3431 4 (.node 3427 21 .leaf .leaf) .leaf)) (.node 3451 2 (.node 3443 2 (.node 3439 2 .leaf .leaf) (.node 3447 2 .leaf .leaf)) (.node 3459 2 (.node 3455 2 .leaf .leaf) .leaf))) (.node 3547 1 (.node 3535 6 (.node 3471 2 (.node 3467 2 .leaf .leaf) (.node 3531 11 .leaf .leaf)) (.node 3543 1 (.node 3539 4 .leaf .leaf) .leaf)) (.node 3563 1 (.node 3555 1 (.node 3551 1 .leaf .leaf) (.node 3559 1 .leaf .leaf)) (.node 3571 1 (.node 3567 1 .leaf .leaf) .leaf))))) (.node 3799 3 (.node 3687 2 (.node 3659 2 (.node 3647 13 (.node 3583 1 (.node 3579 1 .leaf .leaf) (.node 3643 12 .leaf .leaf)) (.node 3655 2 (.node 3651 5 .leaf .leaf) .leaf)) (.node 3675 2 (.node 3667 2 (.node 3663 2 .leaf .leaf) (.node 3671 2 .leaf .leaf)) (.node 3683 2 (.node 3679 2 .leaf .leaf) .leaf))) (.node 3771 5 (.node 3759 8 (.node 3695 2 (.node 3691 2 .leaf .leaf) (.node 3755 14 .leaf .leaf)) (.node 3767 3 (.node 3763 6 .leaf .leaf) .leaf)) (.node 3787 3 (.node 3779 3 (.node 3775 3 .leaf .leaf) (.node 3783 3 .leaf .leaf)) (.node 3795 3 (.node 3791 3 .leaf .leaf) .leaf)))) (.node 3911 3 (.node 3883 3 (.node 3871 7 (.node 3807 3 (.node 3803 3 .leaf .leaf) (.node 3867 15 .leaf .leaf)) (.node 3879 3 (.node 3875 8 .leaf .leaf) .leaf)) (.node 3899 3 (.node 3891 3 (.node 3887 3 .leaf .leaf) (.node 3895 3 .leaf .leaf)) (.node 3907 3 (.node 3903 3 .leaf .leaf) .leaf))) (.node 3995 3 (.node 3983 4 (.node 3919 3 (.node 3915 3 .leaf .leaf) (.node 3979 14 .leaf .leaf)) (.node 3991 3 (.node 3987 3 .leaf .leaf) .leaf)) (.node 4011 3 (.node 4003 3 (.node 3999 3 .leaf .leaf) (.node 4007 3 .leaf .leaf)) (.node 4019 3 (.node 4015 3 .leaf .leaf) .leaf)))))) (.node 4471 3 (.node 4247 3 (.node 4135 3 (.node 4107 3 (.node 4095 3 (.node 4031 3 (.node 4027 3 .leaf .leaf) (.node 4091 15 .leaf .leaf)) (.node 4103 3 (.node 4099 4 .leaf .leaf) .leaf)) (.node 4123 3 (.node 4115 3 (.node 4111 3 .leaf .leaf) (.node 4119 3 .leaf .leaf)) (.node 4131 3 (.node 4127 3 .leaf .leaf) .leaf))) (.node 4219 3 (.node 4207 7 (.node 4143 3 (.node 4139 3 .leaf .leaf) (.node 4203 8 .leaf .leaf)) (.node 4215 3 (.node 4211 3 .leaf .leaf) .leaf)) (.node 4235 3 (.node 4227 3 (.node 4223 3 .leaf .leaf) (.node 4231 3 .leaf .leaf)) (.node 4243 3 (.node 4239 3 .leaf .leaf) .leaf)))) (.node 4359 3 (.node 4331 3 (.node 4319 3 (.node 4255 3 (.node 4251 3 .leaf .leaf) (.node 4315 9 .leaf .leaf)) (.node 4327 3 (.node 4323 3 .leaf .leaf) .leaf)) (.node 4347 3 (.node 4339 3 (.node 4335 3 .leaf .leaf) (.node 4343 3 .leaf .leaf)) (.node 4355 3 (.node 4351 3 .leaf .leaf) .leaf))) (.node 4443 3 (.node 4431 5 (.node 4367 3 (.node 4363 3 .leaf .leaf) (.node 4427 4 .leaf .leaf)) (.node 4439 3 (.node 4435 3 .leaf .leaf) .leaf)) (.node 4459 3 (.node 4451 3 (.node 4447 3 .leaf .leaf) (.node 4455 3 .leaf .leaf)) (.node 4467 3 (.node 4463 3 .leaf .leaf) .leaf))))) (.node 4695 3 (.node 4583 3 (.node 4555 3 (.node 4543 3 (.node 4479 3 (.node 4475 3 .leaf .leaf) (.node 4539 5 .leaf .leaf)) (.node 4551 3 (.node 4547 3 .leaf .leaf) .leaf)) (.node 4571 3 (.node 4563 3 (.node 4559 3 .leaf .leaf) (.node 4567 3 .leaf .leaf)) (.node 4579 3 (.node 4575 3 .leaf .leaf) .leaf))) (.node 4667 3 (.node 4655 6 (.node 4591 3 (.node 4587 3 .leaf .leaf) (.node 4651 4 .leaf .leaf)) (.node 4663 3 (.node 4659 3 .leaf .leaf) .leaf)) (.node 4683 3 (.node 4675 3 (.node 4671 3 .leaf .leaf) (.node 4679 3 .leaf .leaf)) (.node 4691 3 (.node 4687 3 .leaf .leaf) .leaf)))) (.node 4807 3 (.node 4779 3 (.node 4767 3 (.node 4703 3 (.node 4699 3 .leaf .leaf) (.node 4763 5 .leaf .leaf)) (.node 4775 3 (.node 4771 3 .leaf .leaf) .leaf)) (.node 4795 3 (.node 4787 3 (.node 4783 3 .leaf .leaf) (.node 4791 3 .leaf .leaf)) (.node 4803 3 (.node 4799 3 .leaf .leaf) .leaf))) (.node 4891 3 (.node 4879 6 (.node 4815 3 (.node 4811 3 .leaf .leaf) (.node 4875 4 .leaf .leaf)) (.node 4887 3 (.node 4883 3 .leaf .leaf) .leaf)) (.node 4903 3 (.node 4899 3 (.node 4895 3 .leaf .leaf) .leaf) (.node 4911 3 (.node 4907 3 .leaf .leaf) .leaf))))))) (.node 5807 3 (.node 5363 3 (.node 5139 3 (.node 5027 3 (.node 4999 3 (.node 4987 5 (.node 4923 3 (.node 4919 3 .leaf .leaf) (.node 4927 3 .leaf .leaf)) (.node 4995 3 (.node 4991 3 .leaf .leaf) .leaf)) (.node 5015 3 (.node 5007 3 (.node 5003 3 .leaf .leaf) (.node 5011 3 .leaf .leaf)) (.node 5023 3 (.node 5019 3 .leaf .leaf) .leaf))) (.node 5111 3 (.node 5099 4 (.node 5035 3 (.node 5031 3 .leaf .leaf) (.node 5039 3 .leaf .leaf)) (.node 5107 3 (.node 5103 6 .leaf .leaf) .leaf)) (.node 5127 3 (.node 5119 3 (.node 5115 3 .leaf .leaf) (.node 5123 3 .leaf .leaf)) (.node 5135 3 (.node 5131 3 .leaf .leaf) .leaf)))) (.node 5251 3 (.node 5223 3 (.node 5211 5 (.node 5147 3 (.node 5143 3 .leaf .leaf) (.node 5151 3 .leaf .leaf)) (.node 5219 3 (.node 5215 3 .leaf .leaf) .leaf)) (.node 5239 3 (.node 5231 3 (.node 5227 3 .leaf .leaf) (.node 5235 3 .leaf .leaf)) (.node 5247 3 (.node 5243 3 .leaf .leaf) .leaf))) (.node 5335 3 (.node 5323 4 (.node 5259 3 (.node 5255 3 .leaf .leaf) (.node 5263 3 .leaf .leaf)) (.node 5331 3 (.node 5327 6 .leaf .leaf) .leaf)) (.node 5351 3 (.node 5343 3 (.node 5339 3 .leaf .leaf) (.node 5347 3 .leaf .leaf)) (.node 5359 3 (.node 5355 3 .leaf .leaf) .leaf))))) (.node 5587 3 (.node 5475 3 (.node 5447 3 (.node 5435 5 (.node 5371 3 (.node 5367 3 .leaf .leaf) (.node 5375 3 .leaf .leaf)) (.node 5443 3 (.node 5439 3 .leaf .leaf) .leaf)) (.node 5463 3 (.node 5455 3 (.node 5451 3 .leaf .leaf) (.node 5459 3 .leaf .leaf)) (.node 5471 3 (.node 5467 3 .leaf .leaf) .leaf))) (.node 5559 3 (.node 5547 4 (.node 5483 3 (.node 5479 3 .leaf .leaf) (.node 5487 3 .leaf .leaf)) (.node 5555 3 (.node 5551 6 .leaf .leaf) .leaf)) (.node 5575 3 (.node 5567 3 (.node 5563 3 .leaf .leaf) (.node 5571 3 .leaf .leaf)) (.node 5583 3 (.node 5579 3 .leaf .leaf) .leaf)))) (.node 5699 3 (.node 5671 3 (.node 5659 5 (.node 5595 3 (.node 5591 3 .leaf .leaf) (.node 5599 3 .leaf .leaf)) (.node 5667 3 (.node 5663 3 .leaf .leaf) .leaf)) (.node 5687 3 (.node 5679 3 (.node 5675 3 .leaf .leaf) (.node 5683 3 .leaf .leaf)) (.node 5695 3 (.node 5691 3 .leaf .leaf) .leaf))) (.node 5783 3 (.node 5771 4 (.node 5707 3 (.node 5703 3 .leaf .leaf) (.node 5711 3 .leaf .leaf)) (.node 5779 3 (.node 5775 6 .leaf .leaf) .leaf)) (.node 5795 3 (.node 5791 3 (.node 5787 3 .leaf .leaf) .leaf) (.node 5803 3 (.node 5799 3 .leaf .leaf) .leaf)))))) (.node 6255 3 (.node 6031 3 (.node 5919 3 (.node 5891 3 (.node 5823 3 (.node 5815 3 (.node 5811 3 .leaf .leaf) (.node 5819 3 .leaf .leaf)) (.node 5887 3 (.node 5883 5 .leaf .leaf) .leaf)) (.node 5907 3 (.node 5899 3 (.node 5895 3 .leaf .leaf) (.node 5903 3 .leaf .leaf)) (.node 5915 3 (.node 5911 3 .leaf .leaf) .leaf))) (.node 6003 3 (.node 5935 3 (.node 5927 3 (.node 5923 3 .leaf .leaf) (.node 5931 3 .leaf .leaf)) (.node 5999 6 (.node 5995 4 .leaf .leaf) .leaf)) (.node 6019 3 (.node 6011 3 (.node 6007 3 .leaf .leaf) (.node 6015 3 .leaf .leaf)) (.node 6027 3 (.node 6023 3 .leaf .leaf) .leaf)))) (.node 6143 3 (.node 6115 3 (.node 6047 3 (.node 6039 3 (.node 6035 3 .leaf .leaf) (.node 6043 3 .leaf .leaf)) (.node 6111 3 (.node 6107 5 .leaf .leaf) .leaf)) (.node 6131 3 (.node 6123 3 (.node 6119 3 .leaf .leaf) (.node 6127 3 .leaf .leaf)) (.node 6139 3 (.node 6135 3 .leaf .leaf) .leaf))) (.node 6227 3 (.node 6159 3 (.node 6151 3 (.node 6147 3 .leaf .leaf) (.node 6155 3 .leaf .leaf)) (.node 6223 6 (.node 6219 4 .leaf .leaf) .leaf)) (.node 6243 3 (.node 6235 3 (.node 6231 3 .leaf .leaf) (.node 6239 3 .leaf .leaf)) (.node 6251 3 (.node 6247 3 .leaf .leaf) .leaf))))) (.node 9715 1 (.node 9603 1 (.node 9475 1 (.node 6271 3 (.node 6263 3 (.node 6259 3 .leaf .leaf) (.node 6267 3 .leaf .leaf)) (.node 9471 6 (.node 9467 13 .leaf .leaf) .leaf)) (.node 9591 1 (.node 9583 10 (.node 9579 16 .leaf .leaf) (.node 9587 5 .leaf .leaf)) (.node 9599 1 (.node 9595 1 .leaf .leaf) .leaf))) (.node 9631 1 (.node 9619 1 (.node 9611 1 (.node 9607 1 .leaf .leaf) (.node 9615 1 .leaf .leaf)) (.node 9627 1 (.node 9623 1 .leaf .leaf) .leaf)) (.node 9703 2 (.node 9695 8 (.node 9691 10 .leaf .leaf) (.node 9699 3 .leaf .leaf)) (.node 9711 1 (.node 9707 2 .leaf .leaf) .leaf)))) (.node 9827 1 (.node 9743 1 (.node 9731 1 (.node 9723 1 (.node 9719 1 .leaf .leaf) (.node 9727 1 .leaf .leaf)) (.node 9739 1 (.node 9735 1 .leaf .leaf) .leaf)) (.node 9815 1 (.node 9807 17 (.node 9803 12 .leaf .leaf) (.node 9811 10 .leaf .leaf)) (.node 9823 1 (.node 9819 1 .leaf .leaf) .leaf))) (.node 9855 1 (.node 9843 1 (.node 9835 1 (.node 9831 1 .leaf .leaf) (.node 9839 1 .leaf .leaf)) (.node 9851 1 (.node 9847 1 .leaf .leaf) .leaf)) (.node 9923 1 (.node 9919 6 (.node 9915 9 .leaf .leaf) .leaf) (.node 9931 1 (.node 9927 1 .leaf .leaf) .leaf))))))))
private def btW5Tree_L_L_L_R : RankBst := (.node 11719 1 (.node 10827 1 (.node 10383 1 (.node 10159 1 (.node 10047 1 (.node 9963 1 (.node 9951 1 (.node 9943 1 (.node 9939 1 .leaf .leaf) (.node 9947 1 .leaf .leaf)) (.node 9959 1 (.node 9955 1 .leaf .leaf) .leaf)) (.node 10035 1 (.node 10027 8 (.node 9967 1 .leaf .leaf) (.node 10031 5 .leaf .leaf)) (.node 10043 1 (.node 10039 1 .leaf .leaf) .leaf))) (.node 10075 1 (.node 10063 1 (.node 10055 1 (.node 10051 1 .leaf .leaf) (.node 10059 1 .leaf .leaf)) (.node 10071 1 (.node 10067 1 .leaf .leaf) .leaf)) (.node 10147 1 (.node 10139 7 (.node 10079 1 .leaf .leaf) (.node 10143 4 .leaf .leaf)) (.node 10155 1 (.node 10151 1 .leaf .leaf) .leaf)))) (.node 10271 1 (.node 10187 1 (.node 10175 1 (.node 10167 1 (.node 10163 1 .leaf .leaf) (.node 10171 1 .leaf .leaf)) (.node 10183 1 (.node 10179 1 .leaf .leaf) .leaf)) (.node 10259 1 (.node 10251 8 (.node 10191 1 .leaf .leaf) (.node 10255 3 .leaf .leaf)) (.node 10267 1 (.node 10263 1 .leaf .leaf) .leaf))) (.node 10299 1 (.node 10287 1 (.node 10279 1 (.node 10275 1 .leaf .leaf) (.node 10283 1 .leaf .leaf)) (.node 10295 1 (.node 10291 1 .leaf .leaf) .leaf)) (.node 10371 1 (.node 10363 5 (.node 10303 1 .leaf .leaf) (.node 10367 1 .leaf .leaf)) (.node 10379 1 (.node 10375 1 .leaf .leaf) .leaf))))) (.node 10607 1 (.node 10495 1 (.node 10411 1 (.node 10399 1 (.node 10391 1 (.node 10387 1 .leaf .leaf) (.node 10395 1 .leaf .leaf)) (.node 10407 1 (.node 10403 1 .leaf .leaf) .leaf)) (.node 10483 1 (.node 10475 3 (.node 10415 1 .leaf .leaf) (.node 10479 3 .leaf .leaf)) (.node 10491 1 (.node 10487 1 .leaf .leaf) .leaf))) (.node 10523 1 (.node 10511 1 (.node 10503 1 (.node 10499 1 .leaf .leaf) (.node 10507 1 .leaf .leaf)) (.node 10519 1 (.node 10515 1 .leaf .leaf) .leaf)) (.node 10595 1 (.node 10587 2 (.node 10527 1 .leaf .leaf) (.node 10591 1 .leaf .leaf)) (.node 10603 1 (.node 10599 1 .leaf .leaf) .leaf)))) (.node 10719 1 (.node 10635 1 (.node 10623 1 (.node 10615 1 (.node 10611 1 .leaf .leaf) (.node 10619 1 .leaf .leaf)) (.node 10631 1 (.node 10627 1 .leaf .leaf) .leaf)) (.node 10707 1 (.node 10699 3 (.node 10639 1 .leaf .leaf) (.node 10703 3 .leaf .leaf)) (.node 10715 1 (.node 10711 1 .leaf .leaf) .leaf))) (.node 10747 1 (.node 10735 1 (.node 10727 1 (.node 10723 1 .leaf .leaf) (.node 10731 1 .leaf .leaf)) (.node 10743 1 (.node 10739 1 .leaf .leaf) .leaf)) (.node 10815 1 (.node 10811 2 (.node 10751 1 .leaf .leaf) .leaf) (.node 10823 1 (.node 10819 1 .leaf .leaf) .leaf)))))) (.node 11275 1 (.node 11051 1 (.node 10939 1 (.node 10855 1 (.node 10843 1 (.node 10835 1 (.node 10831 1 .leaf .leaf) (.node 10839 1 .leaf .leaf)) (.node 10851 1 (.node 10847 1 .leaf .leaf) .leaf)) (.node 10927 3 (.node 10863 1 (.node 10859 1 .leaf .leaf) (.node 10923 3 .leaf .leaf)) (.node 10935 1 (.node 10931 1 .leaf .leaf) .leaf))) (.node 10967 1 (.node 10955 1 (.node 10947 1 (.node 10943 1 .leaf .leaf) (.node 10951 1 .leaf .leaf)) (.node 10963 1 (.node 10959 1 .leaf .leaf) .leaf)) (.node 11039 1 (.node 10975 1 (.node 10971 1 .leaf .leaf) (.node 11035 2 .leaf .leaf)) (.node 11047 1 (.node 11043 1 .leaf .leaf) .leaf)))) (.node 11163 1 (.node 11079 1 (.node 11067 1 (.node 11059 1 (.node 11055 1 .leaf .leaf) (.node 11063 1 .leaf .leaf)) (.node 11075 1 (.node 11071 1 .leaf .leaf) .leaf)) (.node 11151 3 (.node 11087 1 (.node 11083 1 .leaf .leaf) (.node 11147 3 .leaf .leaf)) (.node 11159 1 (.node 11155 1 .leaf .leaf) .leaf))) (.node 11191 1 (.node 11179 1 (.node 11171 1 (.node 11167 1 .leaf .leaf) (.node 11175 1 .leaf .leaf)) (.node 11187 1 (.node 11183 1 .leaf .leaf) .leaf)) (.node 11263 1 (.node 11199 1 (.node 11195 1 .leaf .leaf) (.node 11259 2 .leaf .leaf)) (.node 11271 1 (.node 11267 1 .leaf .leaf) .leaf))))) (.node 11499 1 (.node 11387 1 (.node 11303 1 (.node 11291 1 (.node 11283 1 (.node 11279 1 .leaf .leaf) (.node 11287 1 .leaf .leaf)) (.node 11299 1 (.node 11295 1 .leaf .leaf) .leaf)) (.node 11375 3 (.node 11311 1 (.node 11307 1 .leaf .leaf) (.node 11371 3 .leaf .leaf)) (.node 11383 1 (.node 11379 1 .leaf .leaf) .leaf))) (.node 11415 1 (.node 11403 1 (.node 11395 1 (.node 11391 1 .leaf .leaf) (.node 11399 1 .leaf .leaf)) (.node 11411 1 (.node 11407 1 .leaf .leaf) .leaf)) (.node 11487 1 (.node 11423 1 (.node 11419 1 .leaf .leaf) (.node 11483 2 .leaf .leaf)) (.node 11495 1 (.node 11491 1 .leaf .leaf) .leaf)))) (.node 11611 1 (.node 11527 1 (.node 11515 1 (.node 11507 1 (.node 11503 1 .leaf .leaf) (.node 11511 1 .leaf .leaf)) (.node 11523 1 (.node 11519 1 .leaf .leaf) .leaf)) (.node 11599 3 (.node 11535 1 (.node 11531 1 .leaf .leaf) (.node 11595 3 .leaf .leaf)) (.node 11607 1 (.node 11603 1 .leaf .leaf) .leaf))) (.node 11639 1 (.node 11627 1 (.node 11619 1 (.node 11615 1 .leaf .leaf) (.node 11623 1 .leaf .leaf)) (.node 11635 1 (.node 11631 1 .leaf .leaf) .leaf)) (.node 11707 2 (.node 11647 1 (.node 11643 1 .leaf .leaf) .leaf) (.node 11715 1 (.node 11711 1 .leaf .leaf) .leaf))))))) (.node 179087 1 (.node 12167 1 (.node 11943 1 (.node 11831 1 (.node 11747 1 (.node 11735 1 (.node 11727 1 (.node 11723 1 .leaf .leaf) (.node 11731 1 .leaf .leaf)) (.node 11743 1 (.node 11739 1 .leaf .leaf) .leaf)) (.node 11819 3 (.node 11755 1 (.node 11751 1 .leaf .leaf) (.node 11759 1 .leaf .leaf)) (.node 11827 1 (.node 11823 3 .leaf .leaf) .leaf))) (.node 11859 1 (.node 11847 1 (.node 11839 1 (.node 11835 1 .leaf .leaf) (.node 11843 1 .leaf .leaf)) (.node 11855 1 (.node 11851 1 .leaf .leaf) .leaf)) (.node 11931 2 (.node 11867 1 (.node 11863 1 .leaf .leaf) (.node 11871 1 .leaf .leaf)) (.node 11939 1 (.node 11935 1 .leaf .leaf) .leaf)))) (.node 12055 1 (.node 11971 1 (.node 11959 1 (.node 11951 1 (.node 11947 1 .leaf .leaf) (.node 11955 1 .leaf .leaf)) (.node 11967 1 (.node 11963 1 .leaf .leaf) .leaf)) (.node 12043 3 (.node 11979 1 (.node 11975 1 .leaf .leaf) (.node 11983 1 .leaf .leaf)) (.node 12051 1 (.node 12047 3 .leaf .leaf) .leaf))) (.node 12083 1 (.node 12071 1 (.node 12063 1 (.node 12059 1 .leaf .leaf) (.node 12067 1 .leaf .leaf)) (.node 12079 1 (.node 12075 1 .leaf .leaf) .leaf)) (.node 12155 2 (.node 12091 1 (.node 12087 1 .leaf .leaf) (.node 12095 1 .leaf .leaf)) (.node 12163 1 (.node 12159 1 .leaf .leaf) .leaf))))) (.node 12391 1 (.node 12279 1 (.node 12195 1 (.node 12183 1 (.node 12175 1 (.node 12171 1 .leaf .leaf) (.node 12179 1 .leaf .leaf)) (.node 12191 1 (.node 12187 1 .leaf .leaf) .leaf)) (.node 12267 3 (.node 12203 1 (.node 12199 1 .leaf .leaf) (.node 12207 1 .leaf .leaf)) (.node 12275 1 (.node 12271 3 .leaf .leaf) .leaf))) (.node 12307 1 (.node 12295 1 (.node 12287 1 (.node 12283 1 .leaf .leaf) (.node 12291 1 .leaf .leaf)) (.node 12303 1 (.node 12299 1 .leaf .leaf) .leaf)) (.node 12379 2 (.node 12315 1 (.node 12311 1 .leaf .leaf) (.node 12319 1 .leaf .leaf)) (.node 12387 1 (.node 12383 1 .leaf .leaf) .leaf)))) (.node 12503 1 (.node 12419 1 (.node 12407 1 (.node 12399 1 (.node 12395 1 .leaf .leaf) (.node 12403 1 .leaf .leaf)) (.node 12415 1 (.node 12411 1 .leaf .leaf) .leaf)) (.node 12491 3 (.node 12427 1 (.node 12423 1 .leaf .leaf) (.node 12431 1 .leaf .leaf)) (.node 12499 1 (.node 12495 3 .leaf .leaf) .leaf))) (.node 12531 1 (.node 12519 1 (.node 12511 1 (.node 12507 1 .leaf .leaf) (.node 12515 1 .leaf .leaf)) (.node 12527 1 (.node 12523 1 .leaf .leaf) .leaf)) (.node 12543 1 (.node 12539 1 (.node 12535 1 .leaf .leaf) .leaf) (.node 178975 1 (.node 178863 1 .leaf .leaf) .leaf)))))) (.node 191407 2 (.node 187995 4 (.node 186479 2 (.node 185695 2 (.node 185359 2 (.node 185135 2 (.node 181839 1 .leaf .leaf) (.node 185247 1 .leaf .leaf)) (.node 185583 2 (.node 185471 2 .leaf .leaf) .leaf)) (.node 186143 2 (.node 185919 2 (.node 185807 2 .leaf .leaf) (.node 186031 2 .leaf .leaf)) (.node 186367 2 (.node 186255 2 .leaf .leaf) .leaf))) (.node 187263 2 (.node 186927 2 (.node 186703 2 (.node 186591 2 .leaf .leaf) (.node 186815 2 .leaf .leaf)) (.node 187151 2 (.node 187039 2 .leaf .leaf) .leaf)) (.node 187711 2 (.node 187487 2 (.node 187375 2 .leaf .leaf) (.node 187599 2 .leaf .leaf)) (.node 187935 2 (.node 187823 2 .leaf .leaf) .leaf)))) (.node 188107 2 (.node 188023 2 (.node 188011 2 (.node 188003 2 (.node 187999 3 .leaf .leaf) (.node 188007 2 .leaf .leaf)) (.node 188019 2 (.node 188015 2 .leaf .leaf) .leaf)) (.node 188039 2 (.node 188031 2 (.node 188027 2 .leaf .leaf) (.node 188035 2 .leaf .leaf)) (.node 188047 2 (.node 188043 2 .leaf .leaf) .leaf))) (.node 188135 2 (.node 188123 2 (.node 188115 2 (.node 188111 3 .leaf .leaf) (.node 188119 2 .leaf .leaf)) (.node 188131 2 (.node 188127 2 .leaf .leaf) .leaf)) (.node 188151 2 (.node 188143 2 (.node 188139 2 .leaf .leaf) (.node 188147 2 .leaf .leaf)) (.node 188159 2 (.node 188155 2 .leaf .leaf) .leaf))))) (.node 235311 2 (.node 213083 2 (.node 200651 1 (.node 197679 1 (.node 194267 2 (.node 191519 2 .leaf .leaf) (.node 194379 1 .leaf .leaf)) (.node 200539 1 (.node 197791 1 .leaf .leaf) .leaf)) (.node 206923 1 (.node 204063 2 (.node 203951 1 .leaf .leaf) (.node 206811 2 .leaf .leaf)) (.node 210335 1 (.node 210223 3 .leaf .leaf) .leaf))) (.node 222879 1 (.node 219355 2 (.node 216495 1 (.node 213195 1 .leaf .leaf) (.node 216607 2 .leaf .leaf)) (.node 222767 2 (.node 219467 1 .leaf .leaf) .leaf)) (.node 229151 2 (.node 225739 1 (.node 225627 2 .leaf .leaf) (.node 229039 1 .leaf .leaf)) (.node 232011 1 (.node 231899 2 .leaf .leaf) .leaf)))) (.node 256987 2 (.node 244555 1 (.node 241583 1 (.node 238171 2 (.node 235423 1 .leaf .leaf) (.node 238283 1 .leaf .leaf)) (.node 244443 2 (.node 241695 2 .leaf .leaf) .leaf)) (.node 250827 1 (.node 247967 1 (.node 247855 2 .leaf .leaf) (.node 250715 2 .leaf .leaf)) (.node 254239 2 (.node 254127 1 .leaf .leaf) .leaf))) (.node 266783 2 (.node 263259 2 (.node 260399 2 (.node 257099 1 .leaf .leaf) (.node 260511 1 .leaf .leaf)) (.node 266671 1 (.node 263371 1 .leaf .leaf) .leaf)) (.node 272943 2 (.node 269643 1 (.node 269531 2 .leaf .leaf) .leaf) (.node 275803 2 (.node 273055 1 .leaf .leaf) .leaf))))))))
private def btW5Tree_L_L_R_L : RankBst := (.node 694683 1 (.node 348279 1 (.node 341999 3 (.node 319819 1 (.node 298143 1 (.node 288347 2 (.node 282187 1 (.node 279327 2 (.node 279215 1 .leaf .leaf) (.node 282075 2 .leaf .leaf)) (.node 285599 1 (.node 285487 2 .leaf .leaf) .leaf)) (.node 294619 2 (.node 291759 1 (.node 288459 1 .leaf .leaf) (.node 291871 2 .leaf .leaf)) (.node 298031 2 (.node 294731 1 .leaf .leaf) .leaf))) (.node 310575 2 (.node 304415 2 (.node 301003 1 (.node 300891 2 .leaf .leaf) (.node 304303 1 .leaf .leaf)) (.node 307275 1 (.node 307163 2 .leaf .leaf) .leaf)) (.node 316847 1 (.node 313435 2 (.node 310687 1 .leaf .leaf) (.node 313547 1 .leaf .leaf)) (.node 319707 2 (.node 316959 2 .leaf .leaf) .leaf)))) (.node 341887 2 (.node 332251 2 (.node 326091 1 (.node 323231 1 (.node 323119 2 .leaf .leaf) (.node 325979 2 .leaf .leaf)) (.node 329503 2 (.node 329391 1 .leaf .leaf) .leaf)) (.node 338523 2 (.node 335663 2 (.node 332363 1 .leaf .leaf) (.node 335775 1 .leaf .leaf)) (.node 341883 7 (.node 338635 1 .leaf .leaf) .leaf))) (.node 341915 1 (.node 341903 1 (.node 341895 1 (.node 341891 1 .leaf .leaf) (.node 341899 1 .leaf .leaf)) (.node 341911 1 (.node 341907 1 .leaf .leaf) .leaf)) (.node 341931 1 (.node 341923 1 (.node 341919 1 .leaf .leaf) (.node 341927 1 .leaf .leaf)) (.node 341995 3 (.node 341935 1 .leaf .leaf) .leaf))))) (.node 343787 1 (.node 342219 1 (.node 342027 2 (.node 342015 2 (.node 342007 2 (.node 342003 2 .leaf .leaf) (.node 342011 2 .leaf .leaf)) (.node 342023 2 (.node 342019 2 .leaf .leaf) .leaf)) (.node 342043 2 (.node 342035 2 (.node 342031 2 .leaf .leaf) (.node 342039 2 .leaf .leaf)) (.node 342107 4 (.node 342047 2 .leaf .leaf) .leaf))) (.node 343003 2 (.node 342667 1 (.node 342443 1 (.node 342331 2 .leaf .leaf) (.node 342555 2 .leaf .leaf)) (.node 342891 1 (.node 342779 2 .leaf .leaf) .leaf)) (.node 343451 2 (.node 343227 2 (.node 343115 1 .leaf .leaf) (.node 343339 1 .leaf .leaf)) (.node 343675 2 (.node 343563 1 .leaf .leaf) .leaf)))) (.node 348167 2 (.node 344571 2 (.node 344235 1 (.node 344011 1 (.node 343899 2 .leaf .leaf) (.node 344123 2 .leaf .leaf)) (.node 344459 1 (.node 344347 2 .leaf .leaf) .leaf)) (.node 348155 5 (.node 344795 2 (.node 344683 1 .leaf .leaf) (.node 344907 1 .leaf .leaf)) (.node 348163 2 (.node 348159 2 .leaf .leaf) .leaf))) (.node 348195 2 (.node 348183 2 (.node 348175 2 (.node 348171 2 .leaf .leaf) (.node 348179 2 .leaf .leaf)) (.node 348191 2 (.node 348187 2 .leaf .leaf) .leaf)) (.node 348267 4 (.node 348203 2 (.node 348199 2 .leaf .leaf) (.node 348207 2 .leaf .leaf)) (.node 348275 1 (.node 348271 1 .leaf .leaf) .leaf)))))) (.node 589403 1 (.node 350283 1 (.node 348715 1 (.node 348307 1 (.node 348295 1 (.node 348287 1 (.node 348283 1 .leaf .leaf) (.node 348291 1 .leaf .leaf)) (.node 348303 1 (.node 348299 1 .leaf .leaf) .leaf)) (.node 348379 3 (.node 348315 1 (.node 348311 1 .leaf .leaf) (.node 348319 1 .leaf .leaf)) (.node 348603 2 (.node 348491 1 .leaf .leaf) .leaf))) (.node 349499 2 (.node 349163 1 (.node 348939 1 (.node 348827 2 .leaf .leaf) (.node 349051 2 .leaf .leaf)) (.node 349387 1 (.node 349275 2 .leaf .leaf) .leaf)) (.node 349947 2 (.node 349723 2 (.node 349611 1 .leaf .leaf) (.node 349835 1 .leaf .leaf)) (.node 350171 2 (.node 350059 1 .leaf .leaf) .leaf)))) (.node 545499 1 (.node 351067 2 (.node 350731 1 (.node 350507 1 (.node 350395 2 .leaf .leaf) (.node 350619 2 .leaf .leaf)) (.node 350955 1 (.node 350843 2 .leaf .leaf) .leaf)) (.node 536591 1 (.node 536367 2 (.node 351179 1 .leaf .leaf) (.node 536479 2 .leaf .leaf)) (.node 542751 1 (.node 539227 1 .leaf .leaf) .leaf))) (.node 567839 1 (.node 558043 1 (.node 551771 1 (.node 548911 1 .leaf .leaf) (.node 555295 1 .leaf .leaf)) (.node 564315 1 (.node 561455 1 .leaf .leaf) .leaf)) (.node 580383 1 (.node 573999 1 (.node 570587 1 .leaf .leaf) (.node 576859 1 .leaf .leaf)) (.node 586543 1 (.node 583131 1 .leaf .leaf) .leaf))))) (.node 677211 1 (.node 633307 1 (.node 611631 1 (.node 601947 1 (.node 595675 1 (.node 592927 1 .leaf .leaf) (.node 599087 1 .leaf .leaf)) (.node 608219 1 (.node 605471 1 .leaf .leaf) .leaf)) (.node 624175 1 (.node 618015 1 (.node 614491 1 .leaf .leaf) (.node 620763 1 .leaf .leaf)) (.node 630559 1 (.node 627035 1 .leaf .leaf) .leaf))) (.node 655647 1 (.node 645851 1 (.node 639579 1 (.node 636719 1 .leaf .leaf) (.node 643103 1 .leaf .leaf)) (.node 652123 1 (.node 649263 1 .leaf .leaf) .leaf)) (.node 668191 1 (.node 661807 1 (.node 658395 1 .leaf .leaf) (.node 664667 1 .leaf .leaf)) (.node 674351 1 (.node 670939 1 .leaf .leaf) .leaf)))) (.node 693255 1 (.node 693227 1 (.node 689755 1 (.node 683483 1 (.node 680735 1 .leaf .leaf) (.node 686895 1 .leaf .leaf)) (.node 693119 1 (.node 693115 3 .leaf .leaf) .leaf)) (.node 693243 1 (.node 693235 1 (.node 693231 1 .leaf .leaf) (.node 693239 1 .leaf .leaf)) (.node 693251 1 (.node 693247 1 .leaf .leaf) .leaf))) (.node 693339 2 (.node 693271 1 (.node 693263 1 (.node 693259 1 .leaf .leaf) (.node 693267 1 .leaf .leaf)) (.node 693279 1 (.node 693275 1 .leaf .leaf) .leaf)) (.node 694011 1 (.node 693787 1 (.node 693563 1 .leaf .leaf) .leaf) (.node 694459 1 (.node 694235 1 .leaf .leaf) .leaf))))))) (.node 10019811 1 (.node 10013447 1 (.node 700955 1 (.node 699415 1 (.node 699387 2 (.node 695579 1 (.node 695131 1 (.node 694907 1 .leaf .leaf) (.node 695355 1 .leaf .leaf)) (.node 696027 1 (.node 695803 1 .leaf .leaf) .leaf)) (.node 699403 1 (.node 699395 1 (.node 699391 1 .leaf .leaf) (.node 699399 1 .leaf .leaf)) (.node 699411 1 (.node 699407 1 .leaf .leaf) .leaf))) (.node 699499 2 (.node 699431 1 (.node 699423 1 (.node 699419 1 .leaf .leaf) (.node 699427 1 .leaf .leaf)) (.node 699439 1 (.node 699435 1 .leaf .leaf) .leaf)) (.node 700283 1 (.node 699835 1 (.node 699611 1 .leaf .leaf) (.node 700059 1 .leaf .leaf)) (.node 700731 1 (.node 700507 1 .leaf .leaf) .leaf)))) (.node 10013335 1 (.node 10013307 9 (.node 701851 1 (.node 701403 1 (.node 701179 1 .leaf .leaf) (.node 701627 1 .leaf .leaf)) (.node 702299 1 (.node 702075 1 .leaf .leaf) .leaf)) (.node 10013323 1 (.node 10013315 2 (.node 10013311 4 .leaf .leaf) (.node 10013319 1 .leaf .leaf)) (.node 10013331 1 (.node 10013327 1 .leaf .leaf) .leaf))) (.node 10013419 11 (.node 10013351 1 (.node 10013343 1 (.node 10013339 1 .leaf .leaf) (.node 10013347 1 .leaf .leaf)) (.node 10013359 1 (.node 10013355 1 .leaf .leaf) .leaf)) (.node 10013435 1 (.node 10013427 1 (.node 10013423 5 .leaf .leaf) (.node 10013431 1 .leaf .leaf)) (.node 10013443 1 (.node 10013439 1 .leaf .leaf) .leaf))))) (.node 10014767 1 (.node 10013559 1 (.node 10013531 2 (.node 10013463 1 (.node 10013455 1 (.node 10013451 1 .leaf .leaf) (.node 10013459 1 .leaf .leaf)) (.node 10013471 1 (.node 10013467 1 .leaf .leaf) .leaf)) (.node 10013547 1 (.node 10013539 1 (.node 10013535 2 .leaf .leaf) (.node 10013543 1 .leaf .leaf)) (.node 10013555 1 (.node 10013551 1 .leaf .leaf) .leaf))) (.node 10013643 1 (.node 10013575 1 (.node 10013567 1 (.node 10013563 1 .leaf .leaf) (.node 10013571 1 .leaf .leaf)) (.node 10013583 1 (.node 10013579 1 .leaf .leaf) .leaf)) (.node 10014095 1 (.node 10013651 1 (.node 10013647 2 .leaf .leaf) (.node 10013871 1 .leaf .leaf)) (.node 10014543 1 (.node 10014319 1 .leaf .leaf) .leaf)))) (.node 10019703 1 (.node 10016335 1 (.node 10015663 1 (.node 10015215 1 (.node 10014991 1 .leaf .leaf) (.node 10015439 1 .leaf .leaf)) (.node 10016111 1 (.node 10015887 1 .leaf .leaf) .leaf)) (.node 10019691 4 (.node 10019583 1 (.node 10019579 5 .leaf .leaf) (.node 10019587 1 .leaf .leaf)) (.node 10019699 1 (.node 10019695 2 .leaf .leaf) .leaf))) (.node 10019731 1 (.node 10019719 1 (.node 10019711 1 (.node 10019707 1 .leaf .leaf) (.node 10019715 1 .leaf .leaf)) (.node 10019727 1 (.node 10019723 1 .leaf .leaf) .leaf)) (.node 10019743 1 (.node 10019739 1 (.node 10019735 1 .leaf .leaf) .leaf) (.node 10019807 2 (.node 10019803 3 .leaf .leaf) .leaf)))))) (.node 10082639 1 (.node 10026111 1 (.node 10025851 2 (.node 10021263 1 (.node 10020591 1 (.node 10020143 2 (.node 10019919 3 .leaf .leaf) (.node 10020367 1 .leaf .leaf)) (.node 10021039 1 (.node 10020815 1 .leaf .leaf) .leaf)) (.node 10022159 1 (.node 10021711 1 (.node 10021487 1 .leaf .leaf) (.node 10021935 1 .leaf .leaf)) (.node 10022607 1 (.node 10022383 1 .leaf .leaf) .leaf))) (.node 10026083 1 (.node 10025967 1 (.node 10025859 2 (.node 10025855 3 .leaf .leaf) (.node 10025963 1 .leaf .leaf)) (.node 10026079 1 (.node 10026075 2 .leaf .leaf) .leaf)) (.node 10026099 1 (.node 10026091 1 (.node 10026087 1 .leaf .leaf) (.node 10026095 1 .leaf .leaf)) (.node 10026107 1 (.node 10026103 1 .leaf .leaf) .leaf)))) (.node 10027983 1 (.node 10026415 1 (.node 10026127 1 (.node 10026119 1 (.node 10026115 1 .leaf .leaf) (.node 10026123 1 .leaf .leaf)) (.node 10026191 1 (.node 10026187 1 .leaf .leaf) .leaf)) (.node 10027311 1 (.node 10026863 1 (.node 10026639 1 .leaf .leaf) (.node 10027087 1 .leaf .leaf)) (.node 10027759 1 (.node 10027535 1 .leaf .leaf) .leaf))) (.node 10032239 1 (.node 10028879 1 (.node 10028431 1 (.node 10028207 1 .leaf .leaf) (.node 10028655 1 .leaf .leaf)) (.node 10032235 1 (.node 10032123 1 .leaf .leaf) .leaf)) (.node 10045007 1 (.node 10032687 2 (.node 10032463 2 .leaf .leaf) (.node 10038511 1 .leaf .leaf)) (.node 10070095 1 (.node 10057551 1 .leaf .leaf) .leaf))))) (.node 10364671 2 (.node 10364559 2 (.node 10170447 1 (.node 10132815 1 (.node 10107727 1 (.node 10095183 1 .leaf .leaf) (.node 10120271 1 .leaf .leaf)) (.node 10157903 1 (.node 10145359 1 .leaf .leaf) .leaf)) (.node 10364547 5 (.node 10364539 12 (.node 10182991 1 .leaf .leaf) (.node 10364543 3 .leaf .leaf)) (.node 10364555 2 (.node 10364551 3 .leaf .leaf) .leaf))) (.node 10364587 2 (.node 10364575 2 (.node 10364567 2 (.node 10364563 2 .leaf .leaf) (.node 10364571 2 .leaf .leaf)) (.node 10364583 2 (.node 10364579 2 .leaf .leaf) .leaf)) (.node 10364659 2 (.node 10364651 9 (.node 10364591 2 .leaf .leaf) (.node 10364655 23 .leaf .leaf)) (.node 10364667 2 (.node 10364663 2 .leaf .leaf) .leaf)))) (.node 10364783 1 (.node 10364699 2 (.node 10364687 2 (.node 10364679 2 (.node 10364675 2 .leaf .leaf) (.node 10364683 2 .leaf .leaf)) (.node 10364695 2 (.node 10364691 2 .leaf .leaf) .leaf)) (.node 10364771 2 (.node 10364763 20 (.node 10364703 2 .leaf .leaf) (.node 10364767 2 .leaf .leaf)) (.node 10364779 1 (.node 10364775 1 .leaf .leaf) .leaf))) (.node 10364811 1 (.node 10364799 1 (.node 10364791 1 (.node 10364787 1 .leaf .leaf) (.node 10364795 1 .leaf .leaf)) (.node 10364807 1 (.node 10364803 1 .leaf .leaf) .leaf)) (.node 10364879 2 (.node 10364875 5 (.node 10364815 1 .leaf .leaf) .leaf) (.node 10365099 1 (.node 10364987 3 .leaf .leaf) .leaf))))))))
private def btW5Tree_L_L_R_R : RankBst := (.node 10384699 1 (.node 10373835 1 (.node 10370955 1 (.node 10367227 1 (.node 10366219 1 (.node 10365659 1 (.node 10365435 1 (.node 10365323 1 (.node 10365211 2 .leaf .leaf) (.node 10365327 1 .leaf .leaf)) (.node 10365551 1 (.node 10365547 1 .leaf .leaf) .leaf)) (.node 10365995 1 (.node 10365775 1 (.node 10365771 1 .leaf .leaf) (.node 10365883 1 .leaf .leaf)) (.node 10366107 1 (.node 10365999 1 .leaf .leaf) .leaf))) (.node 10366671 1 (.node 10366447 1 (.node 10366331 1 (.node 10366223 1 .leaf .leaf) (.node 10366443 1 .leaf .leaf)) (.node 10366667 1 (.node 10366555 1 .leaf .leaf) .leaf)) (.node 10367003 1 (.node 10366891 1 (.node 10366779 1 .leaf .leaf) (.node 10366895 1 .leaf .leaf)) (.node 10367119 1 (.node 10367115 1 .leaf .leaf) .leaf)))) (.node 10370843 1 (.node 10370815 3 (.node 10367563 1 (.node 10367343 1 (.node 10367339 1 .leaf .leaf) (.node 10367451 1 .leaf .leaf)) (.node 10370811 10 (.node 10367567 1 .leaf .leaf) .leaf)) (.node 10370831 1 (.node 10370823 1 (.node 10370819 1 .leaf .leaf) (.node 10370827 1 .leaf .leaf)) (.node 10370839 1 (.node 10370835 1 .leaf .leaf) .leaf))) (.node 10370927 3 (.node 10370859 1 (.node 10370851 1 (.node 10370847 1 .leaf .leaf) (.node 10370855 1 .leaf .leaf)) (.node 10370923 6 (.node 10370863 1 .leaf .leaf) .leaf)) (.node 10370943 1 (.node 10370935 1 (.node 10370931 1 .leaf .leaf) (.node 10370939 1 .leaf .leaf)) (.node 10370951 1 (.node 10370947 1 .leaf .leaf) .leaf))))) (.node 10371819 1 (.node 10371175 1 (.node 10371147 4 (.node 10370971 1 (.node 10370963 1 (.node 10370959 1 .leaf .leaf) (.node 10370967 1 .leaf .leaf)) (.node 10371035 7 (.node 10370975 1 .leaf .leaf) .leaf)) (.node 10371163 1 (.node 10371155 2 (.node 10371151 4 .leaf .leaf) (.node 10371159 1 .leaf .leaf)) (.node 10371171 1 (.node 10371167 1 .leaf .leaf) .leaf))) (.node 10371259 1 (.node 10371191 1 (.node 10371183 1 (.node 10371179 1 .leaf .leaf) (.node 10371187 1 .leaf .leaf)) (.node 10371199 1 (.node 10371195 1 .leaf .leaf) .leaf)) (.node 10371595 3 (.node 10371375 2 (.node 10371371 1 .leaf .leaf) (.node 10371483 1 .leaf .leaf)) (.node 10371707 1 (.node 10371599 1 .leaf .leaf) .leaf)))) (.node 10372827 1 (.node 10372271 1 (.node 10372047 1 (.node 10371931 1 (.node 10371823 1 .leaf .leaf) (.node 10372043 1 .leaf .leaf)) (.node 10372267 1 (.node 10372155 1 .leaf .leaf) .leaf)) (.node 10372603 1 (.node 10372491 1 (.node 10372379 1 .leaf .leaf) (.node 10372495 1 .leaf .leaf)) (.node 10372719 1 (.node 10372715 1 .leaf .leaf) .leaf))) (.node 10373387 1 (.node 10373163 1 (.node 10372943 1 (.node 10372939 1 .leaf .leaf) (.node 10373051 1 .leaf .leaf)) (.node 10373275 1 (.node 10373167 1 .leaf .leaf) .leaf)) (.node 10373611 1 (.node 10373499 1 (.node 10373391 1 .leaf .leaf) .leaf) (.node 10373723 1 (.node 10373615 1 .leaf .leaf) .leaf)))))) (.node 10383355 4 (.node 10377243 1 (.node 10377131 1 (.node 10377103 1 (.node 10377091 2 (.node 10377083 18 (.node 10373839 1 .leaf .leaf) (.node 10377087 5 .leaf .leaf)) (.node 10377099 1 (.node 10377095 1 .leaf .leaf) .leaf)) (.node 10377119 1 (.node 10377111 1 (.node 10377107 1 .leaf .leaf) (.node 10377115 1 .leaf .leaf)) (.node 10377127 1 (.node 10377123 1 .leaf .leaf) .leaf))) (.node 10377215 1 (.node 10377203 1 (.node 10377195 7 (.node 10377135 1 .leaf .leaf) (.node 10377199 2 .leaf .leaf)) (.node 10377211 1 (.node 10377207 1 .leaf .leaf) .leaf)) (.node 10377231 1 (.node 10377223 1 (.node 10377219 1 .leaf .leaf) (.node 10377227 1 .leaf .leaf)) (.node 10377239 1 (.node 10377235 1 .leaf .leaf) .leaf)))) (.node 10378651 1 (.node 10377867 1 (.node 10377531 2 (.node 10377307 3 (.node 10377247 1 .leaf .leaf) (.node 10377419 2 .leaf .leaf)) (.node 10377755 1 (.node 10377643 1 .leaf .leaf) .leaf)) (.node 10378315 1 (.node 10378091 1 (.node 10377979 1 .leaf .leaf) (.node 10378203 1 .leaf .leaf)) (.node 10378539 1 (.node 10378427 1 .leaf .leaf) .leaf))) (.node 10379435 1 (.node 10379099 1 (.node 10378875 1 (.node 10378763 1 .leaf .leaf) (.node 10378987 1 .leaf .leaf)) (.node 10379323 1 (.node 10379211 1 .leaf .leaf) .leaf)) (.node 10379883 1 (.node 10379659 1 (.node 10379547 1 .leaf .leaf) (.node 10379771 1 .leaf .leaf)) (.node 10380107 1 (.node 10379995 1 .leaf .leaf) .leaf))))) (.node 10383579 3 (.node 10383467 4 (.node 10383383 1 (.node 10383371 1 (.node 10383363 1 (.node 10383359 2 .leaf .leaf) (.node 10383367 1 .leaf .leaf)) (.node 10383379 1 (.node 10383375 1 .leaf .leaf) .leaf)) (.node 10383399 1 (.node 10383391 1 (.node 10383387 1 .leaf .leaf) (.node 10383395 1 .leaf .leaf)) (.node 10383407 1 (.node 10383403 1 .leaf .leaf) .leaf))) (.node 10383495 1 (.node 10383483 1 (.node 10383475 1 (.node 10383471 2 .leaf .leaf) (.node 10383479 1 .leaf .leaf)) (.node 10383491 1 (.node 10383487 1 .leaf .leaf) .leaf)) (.node 10383511 1 (.node 10383503 1 (.node 10383499 1 .leaf .leaf) (.node 10383507 1 .leaf .leaf)) (.node 10383519 1 (.node 10383515 1 .leaf .leaf) .leaf)))) (.node 10383743 1 (.node 10383715 1 (.node 10383703 1 (.node 10383695 2 (.node 10383691 3 .leaf .leaf) (.node 10383699 1 .leaf .leaf)) (.node 10383711 1 (.node 10383707 1 .leaf .leaf) .leaf)) (.node 10383731 1 (.node 10383723 1 (.node 10383719 1 .leaf .leaf) (.node 10383727 1 .leaf .leaf)) (.node 10383739 1 (.node 10383735 1 .leaf .leaf) .leaf))) (.node 10384251 1 (.node 10384027 1 (.node 10383915 1 (.node 10383803 2 .leaf .leaf) (.node 10383919 1 .leaf .leaf)) (.node 10384143 1 (.node 10384139 1 .leaf .leaf) .leaf)) (.node 10384475 1 (.node 10384367 1 (.node 10384363 1 .leaf .leaf) .leaf) (.node 10384591 1 (.node 10384587 1 .leaf .leaf) .leaf))))))) (.node 10396571 1 (.node 10390299 1 (.node 10389643 1 (.node 10385711 1 (.node 10385259 1 (.node 10385035 1 (.node 10384815 1 (.node 10384811 1 .leaf .leaf) (.node 10384923 1 .leaf .leaf)) (.node 10385147 1 (.node 10385039 1 .leaf .leaf) .leaf)) (.node 10385487 1 (.node 10385371 1 (.node 10385263 1 .leaf .leaf) (.node 10385483 1 .leaf .leaf)) (.node 10385707 1 (.node 10385595 1 .leaf .leaf) .leaf))) (.node 10386267 1 (.node 10386043 1 (.node 10385931 1 (.node 10385819 1 .leaf .leaf) (.node 10385935 1 .leaf .leaf)) (.node 10386159 1 (.node 10386155 1 .leaf .leaf) .leaf)) (.node 10389631 2 (.node 10386383 1 (.node 10386379 1 .leaf .leaf) (.node 10389627 6 .leaf .leaf)) (.node 10389639 1 (.node 10389635 2 .leaf .leaf) .leaf)))) (.node 10389755 1 (.node 10389671 1 (.node 10389659 1 (.node 10389651 1 (.node 10389647 1 .leaf .leaf) (.node 10389655 1 .leaf .leaf)) (.node 10389667 1 (.node 10389663 1 .leaf .leaf) .leaf)) (.node 10389743 2 (.node 10389679 1 (.node 10389675 1 .leaf .leaf) (.node 10389739 3 .leaf .leaf)) (.node 10389751 1 (.node 10389747 1 .leaf .leaf) .leaf))) (.node 10389783 1 (.node 10389771 1 (.node 10389763 1 (.node 10389759 1 .leaf .leaf) (.node 10389767 1 .leaf .leaf)) (.node 10389779 1 (.node 10389775 1 .leaf .leaf) .leaf)) (.node 10389963 4 (.node 10389791 1 (.node 10389787 1 .leaf .leaf) (.node 10389851 5 .leaf .leaf)) (.node 10390187 1 (.node 10390075 1 .leaf .leaf) .leaf))))) (.node 10395923 1 (.node 10391867 1 (.node 10391083 1 (.node 10390747 1 (.node 10390523 1 (.node 10390411 1 .leaf .leaf) (.node 10390635 1 .leaf .leaf)) (.node 10390971 1 (.node 10390859 1 .leaf .leaf) .leaf)) (.node 10391531 1 (.node 10391307 1 (.node 10391195 1 .leaf .leaf) (.node 10391419 1 .leaf .leaf)) (.node 10391755 1 (.node 10391643 1 .leaf .leaf) .leaf))) (.node 10392651 1 (.node 10392315 1 (.node 10392091 1 (.node 10391979 1 .leaf .leaf) (.node 10392203 1 .leaf .leaf)) (.node 10392539 1 (.node 10392427 1 .leaf .leaf) .leaf)) (.node 10395911 1 (.node 10395903 2 (.node 10395899 4 .leaf .leaf) (.node 10395907 1 .leaf .leaf)) (.node 10395919 1 (.node 10395915 1 .leaf .leaf) .leaf)))) (.node 10396035 1 (.node 10395951 1 (.node 10395939 1 (.node 10395931 1 (.node 10395927 1 .leaf .leaf) (.node 10395935 1 .leaf .leaf)) (.node 10395947 1 (.node 10395943 1 .leaf .leaf) .leaf)) (.node 10396023 1 (.node 10396015 2 (.node 10396011 2 .leaf .leaf) (.node 10396019 1 .leaf .leaf)) (.node 10396031 1 (.node 10396027 1 .leaf .leaf) .leaf))) (.node 10396063 1 (.node 10396051 1 (.node 10396043 1 (.node 10396039 1 .leaf .leaf) (.node 10396047 1 .leaf .leaf)) (.node 10396059 1 (.node 10396055 1 .leaf .leaf) .leaf)) (.node 10396239 1 (.node 10396235 2 (.node 10396123 4 .leaf .leaf) .leaf) (.node 10396459 1 (.node 10396347 1 .leaf .leaf) .leaf)))))) (.node 10403067 1 (.node 10402195 1 (.node 10398139 1 (.node 10397355 1 (.node 10397019 1 (.node 10396795 1 (.node 10396683 1 .leaf .leaf) (.node 10396907 1 .leaf .leaf)) (.node 10397243 1 (.node 10397131 1 .leaf .leaf) .leaf)) (.node 10397803 1 (.node 10397579 1 (.node 10397467 1 .leaf .leaf) (.node 10397691 1 .leaf .leaf)) (.node 10398027 1 (.node 10397915 1 .leaf .leaf) .leaf))) (.node 10398923 1 (.node 10398587 1 (.node 10398363 1 (.node 10398251 1 .leaf .leaf) (.node 10398475 1 .leaf .leaf)) (.node 10398811 1 (.node 10398699 1 .leaf .leaf) .leaf)) (.node 10402183 1 (.node 10402175 1 (.node 10402171 4 .leaf .leaf) (.node 10402179 1 .leaf .leaf)) (.node 10402191 1 (.node 10402187 1 .leaf .leaf) .leaf)))) (.node 10402307 1 (.node 10402223 1 (.node 10402211 1 (.node 10402203 1 (.node 10402199 1 .leaf .leaf) (.node 10402207 1 .leaf .leaf)) (.node 10402219 1 (.node 10402215 1 .leaf .leaf) .leaf)) (.node 10402295 1 (.node 10402287 2 (.node 10402283 3 .leaf .leaf) (.node 10402291 1 .leaf .leaf)) (.node 10402303 1 (.node 10402299 1 .leaf .leaf) .leaf))) (.node 10402335 1 (.node 10402323 1 (.node 10402315 1 (.node 10402311 1 .leaf .leaf) (.node 10402319 1 .leaf .leaf)) (.node 10402331 1 (.node 10402327 1 .leaf .leaf) .leaf)) (.node 10402731 1 (.node 10402507 2 (.node 10402395 4 .leaf .leaf) (.node 10402619 1 .leaf .leaf)) (.node 10402955 1 (.node 10402843 1 .leaf .leaf) .leaf))))) (.node 10408475 1 (.node 10404635 1 (.node 10403851 1 (.node 10403515 1 (.node 10403291 1 (.node 10403179 1 .leaf .leaf) (.node 10403403 1 .leaf .leaf)) (.node 10403739 1 (.node 10403627 1 .leaf .leaf) .leaf)) (.node 10404299 1 (.node 10404075 1 (.node 10403963 1 .leaf .leaf) (.node 10404187 1 .leaf .leaf)) (.node 10404523 1 (.node 10404411 1 .leaf .leaf) .leaf))) (.node 10408447 1 (.node 10405083 1 (.node 10404859 1 (.node 10404747 1 .leaf .leaf) (.node 10404971 1 .leaf .leaf)) (.node 10408443 3 (.node 10405195 1 .leaf .leaf) .leaf)) (.node 10408463 1 (.node 10408455 1 (.node 10408451 1 .leaf .leaf) (.node 10408459 1 .leaf .leaf)) (.node 10408471 1 (.node 10408467 1 .leaf .leaf) .leaf)))) (.node 10408587 1 (.node 10408559 2 (.node 10408491 1 (.node 10408483 1 (.node 10408479 1 .leaf .leaf) (.node 10408487 1 .leaf .leaf)) (.node 10408555 2 (.node 10408495 1 .leaf .leaf) .leaf)) (.node 10408575 1 (.node 10408567 1 (.node 10408563 1 .leaf .leaf) (.node 10408571 1 .leaf .leaf)) (.node 10408583 1 (.node 10408579 1 .leaf .leaf) .leaf))) (.node 10408779 2 (.node 10408603 1 (.node 10408595 1 (.node 10408591 1 .leaf .leaf) (.node 10408599 1 .leaf .leaf)) (.node 10408667 3 (.node 10408607 1 .leaf .leaf) .leaf)) (.node 10409003 1 (.node 10408891 1 (.node 10408783 1 .leaf .leaf) .leaf) (.node 10409227 1 (.node 10409115 1 .leaf .leaf) .leaf))))))))
private def btW5Tree_L_L_L : RankBst := (.node 9935 1 btW5Tree_L_L_L_L btW5Tree_L_L_L_R)
private def btW5Tree_L_L_R : RankBst := (.node 10365103 1 btW5Tree_L_L_R_L btW5Tree_L_L_R_R)
private def btW5Tree_L_R_L_L : RankBst := (.node 10434987 1 (.node 10422219 1 (.node 10415835 1 (.node 10414747 1 (.node 10410907 1 (.node 10410123 1 (.node 10409787 1 (.node 10409563 1 (.node 10409451 1 .leaf .leaf) (.node 10409675 1 .leaf .leaf)) (.node 10410011 1 (.node 10409899 1 .leaf .leaf) .leaf)) (.node 10410571 1 (.node 10410347 1 (.node 10410235 1 .leaf .leaf) (.node 10410459 1 .leaf .leaf)) (.node 10410795 1 (.node 10410683 1 .leaf .leaf) .leaf))) (.node 10414719 1 (.node 10411355 1 (.node 10411131 1 (.node 10411019 1 .leaf .leaf) (.node 10411243 1 .leaf .leaf)) (.node 10414715 4 (.node 10411467 1 .leaf .leaf) .leaf)) (.node 10414735 1 (.node 10414727 1 (.node 10414723 1 .leaf .leaf) (.node 10414731 1 .leaf .leaf)) (.node 10414743 1 (.node 10414739 1 .leaf .leaf) .leaf)))) (.node 10414859 1 (.node 10414831 2 (.node 10414763 1 (.node 10414755 1 (.node 10414751 1 .leaf .leaf) (.node 10414759 1 .leaf .leaf)) (.node 10414827 3 (.node 10414767 1 .leaf .leaf) .leaf)) (.node 10414847 1 (.node 10414839 1 (.node 10414835 1 .leaf .leaf) (.node 10414843 1 .leaf .leaf)) (.node 10414855 1 (.node 10414851 1 .leaf .leaf) .leaf))) (.node 10415051 2 (.node 10414875 1 (.node 10414867 1 (.node 10414863 1 .leaf .leaf) (.node 10414871 1 .leaf .leaf)) (.node 10414939 2 (.node 10414879 1 .leaf .leaf) .leaf)) (.node 10415499 1 (.node 10415275 1 (.node 10415163 1 .leaf .leaf) (.node 10415387 1 .leaf .leaf)) (.node 10415723 1 (.node 10415611 1 .leaf .leaf) .leaf))))) (.node 10421027 1 (.node 10417403 1 (.node 10416619 1 (.node 10416283 1 (.node 10416059 1 (.node 10415947 1 .leaf .leaf) (.node 10416171 1 .leaf .leaf)) (.node 10416507 1 (.node 10416395 1 .leaf .leaf) .leaf)) (.node 10417067 1 (.node 10416843 1 (.node 10416731 1 .leaf .leaf) (.node 10416955 1 .leaf .leaf)) (.node 10417291 1 (.node 10417179 1 .leaf .leaf) .leaf))) (.node 10420999 1 (.node 10420987 3 (.node 10417627 1 (.node 10417515 1 .leaf .leaf) (.node 10417739 1 .leaf .leaf)) (.node 10420995 1 (.node 10420991 1 .leaf .leaf) .leaf)) (.node 10421015 1 (.node 10421007 1 (.node 10421003 1 .leaf .leaf) (.node 10421011 1 .leaf .leaf)) (.node 10421023 1 (.node 10421019 1 .leaf .leaf) .leaf)))) (.node 10421139 1 (.node 10421111 1 (.node 10421099 2 (.node 10421035 1 (.node 10421031 1 .leaf .leaf) (.node 10421039 1 .leaf .leaf)) (.node 10421107 1 (.node 10421103 2 .leaf .leaf) .leaf)) (.node 10421127 1 (.node 10421119 1 (.node 10421115 1 .leaf .leaf) (.node 10421123 1 .leaf .leaf)) (.node 10421135 1 (.node 10421131 1 .leaf .leaf) .leaf))) (.node 10421435 1 (.node 10421211 2 (.node 10421147 1 (.node 10421143 1 .leaf .leaf) (.node 10421151 1 .leaf .leaf)) (.node 10421327 1 (.node 10421323 2 .leaf .leaf) .leaf)) (.node 10421883 1 (.node 10421659 1 (.node 10421547 1 .leaf .leaf) (.node 10421771 1 .leaf .leaf)) (.node 10422107 1 (.node 10421995 1 .leaf .leaf) .leaf)))))) (.node 10428715 1 (.node 10427303 1 (.node 10423787 1 (.node 10423003 1 (.node 10422667 1 (.node 10422443 1 (.node 10422331 1 .leaf .leaf) (.node 10422555 1 .leaf .leaf)) (.node 10422891 1 (.node 10422779 1 .leaf .leaf) .leaf)) (.node 10423451 1 (.node 10423227 1 (.node 10423115 1 .leaf .leaf) (.node 10423339 1 .leaf .leaf)) (.node 10423675 1 (.node 10423563 1 .leaf .leaf) .leaf))) (.node 10427275 1 (.node 10427263 1 (.node 10424011 1 (.node 10423899 1 .leaf .leaf) (.node 10427259 4 .leaf .leaf)) (.node 10427271 1 (.node 10427267 1 .leaf .leaf) .leaf)) (.node 10427291 1 (.node 10427283 1 (.node 10427279 1 .leaf .leaf) (.node 10427287 1 .leaf .leaf)) (.node 10427299 1 (.node 10427295 1 .leaf .leaf) .leaf)))) (.node 10427415 1 (.node 10427387 1 (.node 10427375 2 (.node 10427311 1 (.node 10427307 1 .leaf .leaf) (.node 10427371 3 .leaf .leaf)) (.node 10427383 1 (.node 10427379 1 .leaf .leaf) .leaf)) (.node 10427403 1 (.node 10427395 1 (.node 10427391 1 .leaf .leaf) (.node 10427399 1 .leaf .leaf)) (.node 10427411 1 (.node 10427407 1 .leaf .leaf) .leaf))) (.node 10427931 1 (.node 10427595 2 (.node 10427423 1 (.node 10427419 1 .leaf .leaf) (.node 10427483 2 .leaf .leaf)) (.node 10427819 1 (.node 10427707 1 .leaf .leaf) .leaf)) (.node 10428379 1 (.node 10428155 1 (.node 10428043 1 .leaf .leaf) (.node 10428267 1 .leaf .leaf)) (.node 10428603 1 (.node 10428491 1 .leaf .leaf) .leaf))))) (.node 10433583 1 (.node 10430283 1 (.node 10429499 1 (.node 10429163 1 (.node 10428939 1 (.node 10428827 1 .leaf .leaf) (.node 10429051 1 .leaf .leaf)) (.node 10429387 1 (.node 10429275 1 .leaf .leaf) .leaf)) (.node 10429947 1 (.node 10429723 1 (.node 10429611 1 .leaf .leaf) (.node 10429835 1 .leaf .leaf)) (.node 10430171 1 (.node 10430059 1 .leaf .leaf) .leaf))) (.node 10433555 1 (.node 10433543 1 (.node 10433535 1 (.node 10433531 3 .leaf .leaf) (.node 10433539 1 .leaf .leaf)) (.node 10433551 1 (.node 10433547 1 .leaf .leaf) .leaf)) (.node 10433571 1 (.node 10433563 1 (.node 10433559 1 .leaf .leaf) (.node 10433567 1 .leaf .leaf)) (.node 10433579 1 (.node 10433575 1 .leaf .leaf) .leaf)))) (.node 10433695 1 (.node 10433667 1 (.node 10433655 1 (.node 10433647 2 (.node 10433643 2 .leaf .leaf) (.node 10433651 1 .leaf .leaf)) (.node 10433663 1 (.node 10433659 1 .leaf .leaf) .leaf)) (.node 10433683 1 (.node 10433675 1 (.node 10433671 1 .leaf .leaf) (.node 10433679 1 .leaf .leaf)) (.node 10433691 1 (.node 10433687 1 .leaf .leaf) .leaf))) (.node 10434315 1 (.node 10433979 1 (.node 10433867 2 (.node 10433755 2 .leaf .leaf) (.node 10433871 1 .leaf .leaf)) (.node 10434203 1 (.node 10434091 1 .leaf .leaf) .leaf)) (.node 10434651 1 (.node 10434539 1 (.node 10434427 1 .leaf .leaf) .leaf) (.node 10434875 1 (.node 10434763 1 .leaf .leaf) .leaf))))))) (.node 10447755 1 (.node 10441483 1 (.node 10439855 1 (.node 10436555 1 (.node 10435771 1 (.node 10435435 1 (.node 10435211 1 (.node 10435099 1 .leaf .leaf) (.node 10435323 1 .leaf .leaf)) (.node 10435659 1 (.node 10435547 1 .leaf .leaf) .leaf)) (.node 10436219 1 (.node 10435995 1 (.node 10435883 1 .leaf .leaf) (.node 10436107 1 .leaf .leaf)) (.node 10436443 1 (.node 10436331 1 .leaf .leaf) .leaf))) (.node 10439827 1 (.node 10439815 1 (.node 10439807 1 (.node 10439803 4 .leaf .leaf) (.node 10439811 1 .leaf .leaf)) (.node 10439823 1 (.node 10439819 1 .leaf .leaf) .leaf)) (.node 10439843 1 (.node 10439835 1 (.node 10439831 1 .leaf .leaf) (.node 10439839 1 .leaf .leaf)) (.node 10439851 1 (.node 10439847 1 .leaf .leaf) .leaf)))) (.node 10439967 1 (.node 10439939 1 (.node 10439927 1 (.node 10439919 2 (.node 10439915 3 .leaf .leaf) (.node 10439923 1 .leaf .leaf)) (.node 10439935 1 (.node 10439931 1 .leaf .leaf) .leaf)) (.node 10439955 1 (.node 10439947 1 (.node 10439943 1 .leaf .leaf) (.node 10439951 1 .leaf .leaf)) (.node 10439963 1 (.node 10439959 1 .leaf .leaf) .leaf))) (.node 10440699 1 (.node 10440363 1 (.node 10440139 2 (.node 10440027 2 .leaf .leaf) (.node 10440251 1 .leaf .leaf)) (.node 10440587 1 (.node 10440475 1 .leaf .leaf) .leaf)) (.node 10441147 1 (.node 10440923 1 (.node 10440811 1 .leaf .leaf) (.node 10441035 1 .leaf .leaf)) (.node 10441371 1 (.node 10441259 1 .leaf .leaf) .leaf))))) (.node 10446191 2 (.node 10446079 1 (.node 10442267 1 (.node 10441931 1 (.node 10441707 1 (.node 10441595 1 .leaf .leaf) (.node 10441819 1 .leaf .leaf)) (.node 10442155 1 (.node 10442043 1 .leaf .leaf) .leaf)) (.node 10442715 1 (.node 10442491 1 (.node 10442379 1 .leaf .leaf) (.node 10442603 1 .leaf .leaf)) (.node 10446075 3 (.node 10442827 1 .leaf .leaf) .leaf))) (.node 10446107 1 (.node 10446095 1 (.node 10446087 1 (.node 10446083 1 .leaf .leaf) (.node 10446091 1 .leaf .leaf)) (.node 10446103 1 (.node 10446099 1 .leaf .leaf) .leaf)) (.node 10446123 1 (.node 10446115 1 (.node 10446111 1 .leaf .leaf) (.node 10446119 1 .leaf .leaf)) (.node 10446187 2 (.node 10446127 1 .leaf .leaf) .leaf)))) (.node 10446411 2 (.node 10446219 1 (.node 10446207 1 (.node 10446199 1 (.node 10446195 1 .leaf .leaf) (.node 10446203 1 .leaf .leaf)) (.node 10446215 1 (.node 10446211 1 .leaf .leaf) .leaf)) (.node 10446235 1 (.node 10446227 1 (.node 10446223 1 .leaf .leaf) (.node 10446231 1 .leaf .leaf)) (.node 10446299 2 (.node 10446239 1 .leaf .leaf) .leaf))) (.node 10447083 1 (.node 10446747 1 (.node 10446523 1 (.node 10446415 1 .leaf .leaf) (.node 10446635 1 .leaf .leaf)) (.node 10446971 1 (.node 10446859 1 .leaf .leaf) .leaf)) (.node 10447419 1 (.node 10447307 1 (.node 10447195 1 .leaf .leaf) .leaf) (.node 10447643 1 (.node 10447531 1 .leaf .leaf) .leaf)))))) (.node 10454251 1 (.node 10452463 2 (.node 10452351 1 (.node 10448539 1 (.node 10448203 1 (.node 10447979 1 (.node 10447867 1 .leaf .leaf) (.node 10448091 1 .leaf .leaf)) (.node 10448427 1 (.node 10448315 1 .leaf .leaf) .leaf)) (.node 10448987 1 (.node 10448763 1 (.node 10448651 1 .leaf .leaf) (.node 10448875 1 .leaf .leaf)) (.node 10452347 4 (.node 10449099 1 .leaf .leaf) .leaf))) (.node 10452379 1 (.node 10452367 1 (.node 10452359 1 (.node 10452355 1 .leaf .leaf) (.node 10452363 1 .leaf .leaf)) (.node 10452375 1 (.node 10452371 1 .leaf .leaf) .leaf)) (.node 10452395 1 (.node 10452387 1 (.node 10452383 1 .leaf .leaf) (.node 10452391 1 .leaf .leaf)) (.node 10452459 3 (.node 10452399 1 .leaf .leaf) .leaf)))) (.node 10452683 2 (.node 10452491 1 (.node 10452479 1 (.node 10452471 1 (.node 10452467 1 .leaf .leaf) (.node 10452475 1 .leaf .leaf)) (.node 10452487 1 (.node 10452483 1 .leaf .leaf) .leaf)) (.node 10452507 1 (.node 10452499 1 (.node 10452495 1 .leaf .leaf) (.node 10452503 1 .leaf .leaf)) (.node 10452571 2 (.node 10452511 1 .leaf .leaf) .leaf))) (.node 10453467 1 (.node 10453131 1 (.node 10452907 1 (.node 10452795 1 .leaf .leaf) (.node 10453019 1 .leaf .leaf)) (.node 10453355 1 (.node 10453243 1 .leaf .leaf) .leaf)) (.node 10453915 1 (.node 10453691 1 (.node 10453579 1 .leaf .leaf) (.node 10453803 1 .leaf .leaf)) (.node 10454139 1 (.node 10454027 1 .leaf .leaf) .leaf))))) (.node 10458743 1 (.node 10458631 1 (.node 10455035 1 (.node 10454699 1 (.node 10454475 1 (.node 10454363 1 .leaf .leaf) (.node 10454587 1 .leaf .leaf)) (.node 10454923 1 (.node 10454811 1 .leaf .leaf) .leaf)) (.node 10458619 3 (.node 10455259 1 (.node 10455147 1 .leaf .leaf) (.node 10455371 1 .leaf .leaf)) (.node 10458627 1 (.node 10458623 1 .leaf .leaf) .leaf))) (.node 10458659 1 (.node 10458647 1 (.node 10458639 1 (.node 10458635 1 .leaf .leaf) (.node 10458643 1 .leaf .leaf)) (.node 10458655 1 (.node 10458651 1 .leaf .leaf) .leaf)) (.node 10458731 2 (.node 10458667 1 (.node 10458663 1 .leaf .leaf) (.node 10458671 1 .leaf .leaf)) (.node 10458739 1 (.node 10458735 2 .leaf .leaf) .leaf)))) (.node 10459067 1 (.node 10458771 1 (.node 10458759 1 (.node 10458751 1 (.node 10458747 1 .leaf .leaf) (.node 10458755 1 .leaf .leaf)) (.node 10458767 1 (.node 10458763 1 .leaf .leaf) .leaf)) (.node 10458843 2 (.node 10458779 1 (.node 10458775 1 .leaf .leaf) (.node 10458783 1 .leaf .leaf)) (.node 10458959 1 (.node 10458955 2 .leaf .leaf) .leaf))) (.node 10459851 1 (.node 10459515 1 (.node 10459291 1 (.node 10459179 1 .leaf .leaf) (.node 10459403 1 .leaf .leaf)) (.node 10459739 1 (.node 10459627 1 .leaf .leaf) .leaf)) (.node 10460187 1 (.node 10460075 1 (.node 10459963 1 .leaf .leaf) .leaf) (.node 10460411 1 (.node 10460299 1 .leaf .leaf) .leaf))))))))
private def btW5Tree_L_R_L_R : RankBst := (.node 10486059 1 (.node 10473291 1 (.node 10467019 1 (.node 10465015 1 (.node 10464903 1 (.node 10461307 1 (.node 10460971 1 (.node 10460747 1 (.node 10460635 1 .leaf .leaf) (.node 10460859 1 .leaf .leaf)) (.node 10461195 1 (.node 10461083 1 .leaf .leaf) .leaf)) (.node 10464891 4 (.node 10461531 1 (.node 10461419 1 .leaf .leaf) (.node 10461643 1 .leaf .leaf)) (.node 10464899 1 (.node 10464895 1 .leaf .leaf) .leaf))) (.node 10464931 1 (.node 10464919 1 (.node 10464911 1 (.node 10464907 1 .leaf .leaf) (.node 10464915 1 .leaf .leaf)) (.node 10464927 1 (.node 10464923 1 .leaf .leaf) .leaf)) (.node 10465003 3 (.node 10464939 1 (.node 10464935 1 .leaf .leaf) (.node 10464943 1 .leaf .leaf)) (.node 10465011 1 (.node 10465007 2 .leaf .leaf) .leaf)))) (.node 10465451 1 (.node 10465043 1 (.node 10465031 1 (.node 10465023 1 (.node 10465019 1 .leaf .leaf) (.node 10465027 1 .leaf .leaf)) (.node 10465039 1 (.node 10465035 1 .leaf .leaf) .leaf)) (.node 10465115 2 (.node 10465051 1 (.node 10465047 1 .leaf .leaf) (.node 10465055 1 .leaf .leaf)) (.node 10465339 1 (.node 10465227 2 .leaf .leaf) .leaf))) (.node 10466235 1 (.node 10465899 1 (.node 10465675 1 (.node 10465563 1 .leaf .leaf) (.node 10465787 1 .leaf .leaf)) (.node 10466123 1 (.node 10466011 1 .leaf .leaf) .leaf)) (.node 10466683 1 (.node 10466459 1 (.node 10466347 1 .leaf .leaf) (.node 10466571 1 .leaf .leaf)) (.node 10466907 1 (.node 10466795 1 .leaf .leaf) .leaf))))) (.node 10471295 1 (.node 10471183 1 (.node 10467803 1 (.node 10467467 1 (.node 10467243 1 (.node 10467131 1 .leaf .leaf) (.node 10467355 1 .leaf .leaf)) (.node 10467691 1 (.node 10467579 1 .leaf .leaf) .leaf)) (.node 10471171 1 (.node 10471163 3 (.node 10467915 1 .leaf .leaf) (.node 10471167 1 .leaf .leaf)) (.node 10471179 1 (.node 10471175 1 .leaf .leaf) .leaf))) (.node 10471211 1 (.node 10471199 1 (.node 10471191 1 (.node 10471187 1 .leaf .leaf) (.node 10471195 1 .leaf .leaf)) (.node 10471207 1 (.node 10471203 1 .leaf .leaf) .leaf)) (.node 10471283 1 (.node 10471275 2 (.node 10471215 1 .leaf .leaf) (.node 10471279 2 .leaf .leaf)) (.node 10471291 1 (.node 10471287 1 .leaf .leaf) .leaf)))) (.node 10471835 1 (.node 10471323 1 (.node 10471311 1 (.node 10471303 1 (.node 10471299 1 .leaf .leaf) (.node 10471307 1 .leaf .leaf)) (.node 10471319 1 (.node 10471315 1 .leaf .leaf) .leaf)) (.node 10471503 1 (.node 10471387 2 (.node 10471327 1 .leaf .leaf) (.node 10471499 2 .leaf .leaf)) (.node 10471723 1 (.node 10471611 1 .leaf .leaf) .leaf))) (.node 10472619 1 (.node 10472283 1 (.node 10472059 1 (.node 10471947 1 .leaf .leaf) (.node 10472171 1 .leaf .leaf)) (.node 10472507 1 (.node 10472395 1 .leaf .leaf) .leaf)) (.node 10472955 1 (.node 10472843 1 (.node 10472731 1 .leaf .leaf) .leaf) (.node 10473179 1 (.node 10473067 1 .leaf .leaf) .leaf)))))) (.node 10479787 1 (.node 10477567 1 (.node 10477455 1 (.node 10474075 1 (.node 10473739 1 (.node 10473515 1 (.node 10473403 1 .leaf .leaf) (.node 10473627 1 .leaf .leaf)) (.node 10473963 1 (.node 10473851 1 .leaf .leaf) .leaf)) (.node 10477443 1 (.node 10477435 4 (.node 10474187 1 .leaf .leaf) (.node 10477439 1 .leaf .leaf)) (.node 10477451 1 (.node 10477447 1 .leaf .leaf) .leaf))) (.node 10477483 1 (.node 10477471 1 (.node 10477463 1 (.node 10477459 1 .leaf .leaf) (.node 10477467 1 .leaf .leaf)) (.node 10477479 1 (.node 10477475 1 .leaf .leaf) .leaf)) (.node 10477555 1 (.node 10477547 3 (.node 10477487 1 .leaf .leaf) (.node 10477551 2 .leaf .leaf)) (.node 10477563 1 (.node 10477559 1 .leaf .leaf) .leaf)))) (.node 10478219 1 (.node 10477595 1 (.node 10477583 1 (.node 10477575 1 (.node 10477571 1 .leaf .leaf) (.node 10477579 1 .leaf .leaf)) (.node 10477591 1 (.node 10477587 1 .leaf .leaf) .leaf)) (.node 10477883 1 (.node 10477659 2 (.node 10477599 1 .leaf .leaf) (.node 10477771 2 .leaf .leaf)) (.node 10478107 1 (.node 10477995 1 .leaf .leaf) .leaf))) (.node 10479003 1 (.node 10478667 1 (.node 10478443 1 (.node 10478331 1 .leaf .leaf) (.node 10478555 1 .leaf .leaf)) (.node 10478891 1 (.node 10478779 1 .leaf .leaf) .leaf)) (.node 10479451 1 (.node 10479227 1 (.node 10479115 1 .leaf .leaf) (.node 10479339 1 .leaf .leaf)) (.node 10479675 1 (.node 10479563 1 .leaf .leaf) .leaf))))) (.node 10483847 1 (.node 10483735 1 (.node 10483707 3 (.node 10480235 1 (.node 10480011 1 (.node 10479899 1 .leaf .leaf) (.node 10480123 1 .leaf .leaf)) (.node 10480459 1 (.node 10480347 1 .leaf .leaf) .leaf)) (.node 10483723 1 (.node 10483715 1 (.node 10483711 1 .leaf .leaf) (.node 10483719 1 .leaf .leaf)) (.node 10483731 1 (.node 10483727 1 .leaf .leaf) .leaf))) (.node 10483819 2 (.node 10483751 1 (.node 10483743 1 (.node 10483739 1 .leaf .leaf) (.node 10483747 1 .leaf .leaf)) (.node 10483759 1 (.node 10483755 1 .leaf .leaf) .leaf)) (.node 10483835 1 (.node 10483827 1 (.node 10483823 2 .leaf .leaf) (.node 10483831 1 .leaf .leaf)) (.node 10483843 1 (.node 10483839 1 .leaf .leaf) .leaf)))) (.node 10484603 1 (.node 10483931 2 (.node 10483863 1 (.node 10483855 1 (.node 10483851 1 .leaf .leaf) (.node 10483859 1 .leaf .leaf)) (.node 10483871 1 (.node 10483867 1 .leaf .leaf) .leaf)) (.node 10484267 1 (.node 10484047 1 (.node 10484043 2 .leaf .leaf) (.node 10484155 1 .leaf .leaf)) (.node 10484491 1 (.node 10484379 1 .leaf .leaf) .leaf))) (.node 10485387 1 (.node 10485051 1 (.node 10484827 1 (.node 10484715 1 .leaf .leaf) (.node 10484939 1 .leaf .leaf)) (.node 10485275 1 (.node 10485163 1 .leaf .leaf) .leaf)) (.node 10485723 1 (.node 10485611 1 (.node 10485499 1 .leaf .leaf) .leaf) (.node 10485947 1 (.node 10485835 1 .leaf .leaf) .leaf))))))) (.node 10498827 1 (.node 10492555 1 (.node 10490119 1 (.node 10490007 1 (.node 10489979 4 (.node 10486507 1 (.node 10486283 1 (.node 10486171 1 .leaf .leaf) (.node 10486395 1 .leaf .leaf)) (.node 10486731 1 (.node 10486619 1 .leaf .leaf) .leaf)) (.node 10489995 1 (.node 10489987 1 (.node 10489983 1 .leaf .leaf) (.node 10489991 1 .leaf .leaf)) (.node 10490003 1 (.node 10489999 1 .leaf .leaf) .leaf))) (.node 10490091 3 (.node 10490023 1 (.node 10490015 1 (.node 10490011 1 .leaf .leaf) (.node 10490019 1 .leaf .leaf)) (.node 10490031 1 (.node 10490027 1 .leaf .leaf) .leaf)) (.node 10490107 1 (.node 10490099 1 (.node 10490095 2 .leaf .leaf) (.node 10490103 1 .leaf .leaf)) (.node 10490115 1 (.node 10490111 1 .leaf .leaf) .leaf)))) (.node 10490987 1 (.node 10490203 2 (.node 10490135 1 (.node 10490127 1 (.node 10490123 1 .leaf .leaf) (.node 10490131 1 .leaf .leaf)) (.node 10490143 1 (.node 10490139 1 .leaf .leaf) .leaf)) (.node 10490651 1 (.node 10490427 1 (.node 10490315 2 .leaf .leaf) (.node 10490539 1 .leaf .leaf)) (.node 10490875 1 (.node 10490763 1 .leaf .leaf) .leaf))) (.node 10491771 1 (.node 10491435 1 (.node 10491211 1 (.node 10491099 1 .leaf .leaf) (.node 10491323 1 .leaf .leaf)) (.node 10491659 1 (.node 10491547 1 .leaf .leaf) .leaf)) (.node 10492219 1 (.node 10491995 1 (.node 10491883 1 .leaf .leaf) (.node 10492107 1 .leaf .leaf)) (.node 10492443 1 (.node 10492331 1 .leaf .leaf) .leaf))))) (.node 10496399 1 (.node 10496287 1 (.node 10496259 1 (.node 10493003 1 (.node 10492779 1 (.node 10492667 1 .leaf .leaf) (.node 10492891 1 .leaf .leaf)) (.node 10496255 1 (.node 10496251 3 .leaf .leaf) .leaf)) (.node 10496275 1 (.node 10496267 1 (.node 10496263 1 .leaf .leaf) (.node 10496271 1 .leaf .leaf)) (.node 10496283 1 (.node 10496279 1 .leaf .leaf) .leaf))) (.node 10496371 1 (.node 10496303 1 (.node 10496295 1 (.node 10496291 1 .leaf .leaf) (.node 10496299 1 .leaf .leaf)) (.node 10496367 2 (.node 10496363 2 .leaf .leaf) .leaf)) (.node 10496387 1 (.node 10496379 1 (.node 10496375 1 .leaf .leaf) (.node 10496383 1 .leaf .leaf)) (.node 10496395 1 (.node 10496391 1 .leaf .leaf) .leaf)))) (.node 10497371 1 (.node 10496591 1 (.node 10496415 1 (.node 10496407 1 (.node 10496403 1 .leaf .leaf) (.node 10496411 1 .leaf .leaf)) (.node 10496587 2 (.node 10496475 2 .leaf .leaf) .leaf)) (.node 10497035 1 (.node 10496811 1 (.node 10496699 1 .leaf .leaf) (.node 10496923 1 .leaf .leaf)) (.node 10497259 1 (.node 10497147 1 .leaf .leaf) .leaf))) (.node 10498155 1 (.node 10497819 1 (.node 10497595 1 (.node 10497483 1 .leaf .leaf) (.node 10497707 1 .leaf .leaf)) (.node 10498043 1 (.node 10497931 1 .leaf .leaf) .leaf)) (.node 10498491 1 (.node 10498379 1 (.node 10498267 1 .leaf .leaf) .leaf) (.node 10498715 1 (.node 10498603 1 .leaf .leaf) .leaf)))))) (.node 10505323 1 (.node 10502671 1 (.node 10502559 1 (.node 10502531 1 (.node 10499275 1 (.node 10499051 1 (.node 10498939 1 .leaf .leaf) (.node 10499163 1 .leaf .leaf)) (.node 10502527 1 (.node 10502523 4 .leaf .leaf) .leaf)) (.node 10502547 1 (.node 10502539 1 (.node 10502535 1 .leaf .leaf) (.node 10502543 1 .leaf .leaf)) (.node 10502555 1 (.node 10502551 1 .leaf .leaf) .leaf))) (.node 10502643 1 (.node 10502575 1 (.node 10502567 1 (.node 10502563 1 .leaf .leaf) (.node 10502571 1 .leaf .leaf)) (.node 10502639 2 (.node 10502635 3 .leaf .leaf) .leaf)) (.node 10502659 1 (.node 10502651 1 (.node 10502647 1 .leaf .leaf) (.node 10502655 1 .leaf .leaf)) (.node 10502667 1 (.node 10502663 1 .leaf .leaf) .leaf)))) (.node 10503755 1 (.node 10502971 1 (.node 10502687 1 (.node 10502679 1 (.node 10502675 1 .leaf .leaf) (.node 10502683 1 .leaf .leaf)) (.node 10502859 2 (.node 10502747 2 .leaf .leaf) .leaf)) (.node 10503419 1 (.node 10503195 1 (.node 10503083 1 .leaf .leaf) (.node 10503307 1 .leaf .leaf)) (.node 10503643 1 (.node 10503531 1 .leaf .leaf) .leaf))) (.node 10504539 1 (.node 10504203 1 (.node 10503979 1 (.node 10503867 1 .leaf .leaf) (.node 10504091 1 .leaf .leaf)) (.node 10504427 1 (.node 10504315 1 .leaf .leaf) .leaf)) (.node 10504987 1 (.node 10504763 1 (.node 10504651 1 .leaf .leaf) (.node 10504875 1 .leaf .leaf)) (.node 10505211 1 (.node 10505099 1 .leaf .leaf) .leaf))))) (.node 10508951 1 (.node 10508839 1 (.node 10508811 1 (.node 10508799 1 (.node 10505547 1 (.node 10505435 1 .leaf .leaf) (.node 10508795 3 .leaf .leaf)) (.node 10508807 1 (.node 10508803 1 .leaf .leaf) .leaf)) (.node 10508827 1 (.node 10508819 1 (.node 10508815 1 .leaf .leaf) (.node 10508823 1 .leaf .leaf)) (.node 10508835 1 (.node 10508831 1 .leaf .leaf) .leaf))) (.node 10508923 1 (.node 10508911 2 (.node 10508847 1 (.node 10508843 1 .leaf .leaf) (.node 10508907 2 .leaf .leaf)) (.node 10508919 1 (.node 10508915 1 .leaf .leaf) .leaf)) (.node 10508939 1 (.node 10508931 1 (.node 10508927 1 .leaf .leaf) (.node 10508935 1 .leaf .leaf)) (.node 10508947 1 (.node 10508943 1 .leaf .leaf) .leaf)))) (.node 10510139 1 (.node 10509355 1 (.node 10509131 2 (.node 10508959 1 (.node 10508955 1 .leaf .leaf) (.node 10509019 2 .leaf .leaf)) (.node 10509243 1 (.node 10509135 1 .leaf .leaf) .leaf)) (.node 10509803 1 (.node 10509579 1 (.node 10509467 1 .leaf .leaf) (.node 10509691 1 .leaf .leaf)) (.node 10510027 1 (.node 10509915 1 .leaf .leaf) .leaf))) (.node 10510923 1 (.node 10510587 1 (.node 10510363 1 (.node 10510251 1 .leaf .leaf) (.node 10510475 1 .leaf .leaf)) (.node 10510811 1 (.node 10510699 1 .leaf .leaf) .leaf)) (.node 10511259 1 (.node 10511147 1 (.node 10511035 1 .leaf .leaf) .leaf) (.node 10511483 1 (.node 10511371 1 .leaf .leaf) .leaf))))))))
private def btW5Tree_L_R_R_L : RankBst := (.node 10715775 7 (.node 10524363 1 (.node 10518091 1 (.node 10515223 1 (.node 10515111 1 (.node 10515083 1 (.node 10515071 1 (.node 10511819 1 (.node 10511707 1 .leaf .leaf) (.node 10515067 4 .leaf .leaf)) (.node 10515079 1 (.node 10515075 1 .leaf .leaf) .leaf)) (.node 10515099 1 (.node 10515091 1 (.node 10515087 1 .leaf .leaf) (.node 10515095 1 .leaf .leaf)) (.node 10515107 1 (.node 10515103 1 .leaf .leaf) .leaf))) (.node 10515195 1 (.node 10515183 2 (.node 10515119 1 (.node 10515115 1 .leaf .leaf) (.node 10515179 3 .leaf .leaf)) (.node 10515191 1 (.node 10515187 1 .leaf .leaf) .leaf)) (.node 10515211 1 (.node 10515203 1 (.node 10515199 1 .leaf .leaf) (.node 10515207 1 .leaf .leaf)) (.node 10515219 1 (.node 10515215 1 .leaf .leaf) .leaf)))) (.node 10516523 1 (.node 10515739 1 (.node 10515403 2 (.node 10515231 1 (.node 10515227 1 .leaf .leaf) (.node 10515291 2 .leaf .leaf)) (.node 10515627 1 (.node 10515515 1 .leaf .leaf) .leaf)) (.node 10516187 1 (.node 10515963 1 (.node 10515851 1 .leaf .leaf) (.node 10516075 1 .leaf .leaf)) (.node 10516411 1 (.node 10516299 1 .leaf .leaf) .leaf))) (.node 10517307 1 (.node 10516971 1 (.node 10516747 1 (.node 10516635 1 .leaf .leaf) (.node 10516859 1 .leaf .leaf)) (.node 10517195 1 (.node 10517083 1 .leaf .leaf) .leaf)) (.node 10517755 1 (.node 10517531 1 (.node 10517419 1 .leaf .leaf) (.node 10517643 1 .leaf .leaf)) (.node 10517979 1 (.node 10517867 1 .leaf .leaf) .leaf))))) (.node 10521503 1 (.node 10521391 1 (.node 10521363 1 (.node 10521351 1 (.node 10521343 1 (.node 10521339 3 .leaf .leaf) (.node 10521347 1 .leaf .leaf)) (.node 10521359 1 (.node 10521355 1 .leaf .leaf) .leaf)) (.node 10521379 1 (.node 10521371 1 (.node 10521367 1 .leaf .leaf) (.node 10521375 1 .leaf .leaf)) (.node 10521387 1 (.node 10521383 1 .leaf .leaf) .leaf))) (.node 10521475 1 (.node 10521463 1 (.node 10521455 2 (.node 10521451 2 .leaf .leaf) (.node 10521459 1 .leaf .leaf)) (.node 10521471 1 (.node 10521467 1 .leaf .leaf) .leaf)) (.node 10521491 1 (.node 10521483 1 (.node 10521479 1 .leaf .leaf) (.node 10521487 1 .leaf .leaf)) (.node 10521499 1 (.node 10521495 1 .leaf .leaf) .leaf)))) (.node 10522907 1 (.node 10522123 1 (.node 10521787 1 (.node 10521675 2 (.node 10521563 2 .leaf .leaf) (.node 10521679 1 .leaf .leaf)) (.node 10522011 1 (.node 10521899 1 .leaf .leaf) .leaf)) (.node 10522571 1 (.node 10522347 1 (.node 10522235 1 .leaf .leaf) (.node 10522459 1 .leaf .leaf)) (.node 10522795 1 (.node 10522683 1 .leaf .leaf) .leaf))) (.node 10523691 1 (.node 10523355 1 (.node 10523131 1 (.node 10523019 1 .leaf .leaf) (.node 10523243 1 .leaf .leaf)) (.node 10523579 1 (.node 10523467 1 .leaf .leaf) .leaf)) (.node 10524027 1 (.node 10523915 1 (.node 10523803 1 .leaf .leaf) .leaf) (.node 10524251 1 (.node 10524139 1 .leaf .leaf) .leaf)))))) (.node 10533887 1 (.node 10527775 1 (.node 10527663 1 (.node 10527635 1 (.node 10527623 1 (.node 10527615 1 (.node 10527611 4 .leaf .leaf) (.node 10527619 1 .leaf .leaf)) (.node 10527631 1 (.node 10527627 1 .leaf .leaf) .leaf)) (.node 10527651 1 (.node 10527643 1 (.node 10527639 1 .leaf .leaf) (.node 10527647 1 .leaf .leaf)) (.node 10527659 1 (.node 10527655 1 .leaf .leaf) .leaf))) (.node 10527747 1 (.node 10527735 1 (.node 10527727 2 (.node 10527723 3 .leaf .leaf) (.node 10527731 1 .leaf .leaf)) (.node 10527743 1 (.node 10527739 1 .leaf .leaf) .leaf)) (.node 10527763 1 (.node 10527755 1 (.node 10527751 1 .leaf .leaf) (.node 10527759 1 .leaf .leaf)) (.node 10527771 1 (.node 10527767 1 .leaf .leaf) .leaf)))) (.node 10529291 1 (.node 10528507 1 (.node 10528171 1 (.node 10527947 2 (.node 10527835 2 .leaf .leaf) (.node 10528059 1 .leaf .leaf)) (.node 10528395 1 (.node 10528283 1 .leaf .leaf) .leaf)) (.node 10528955 1 (.node 10528731 1 (.node 10528619 1 .leaf .leaf) (.node 10528843 1 .leaf .leaf)) (.node 10529179 1 (.node 10529067 1 .leaf .leaf) .leaf))) (.node 10530075 1 (.node 10529739 1 (.node 10529515 1 (.node 10529403 1 .leaf .leaf) (.node 10529627 1 .leaf .leaf)) (.node 10529963 1 (.node 10529851 1 .leaf .leaf) .leaf)) (.node 10530523 1 (.node 10530299 1 (.node 10530187 1 .leaf .leaf) (.node 10530411 1 .leaf .leaf)) (.node 10533883 3 (.node 10530635 1 .leaf .leaf) .leaf))))) (.node 10534219 2 (.node 10533999 2 (.node 10533915 1 (.node 10533903 1 (.node 10533895 1 (.node 10533891 1 .leaf .leaf) (.node 10533899 1 .leaf .leaf)) (.node 10533911 1 (.node 10533907 1 .leaf .leaf) .leaf)) (.node 10533931 1 (.node 10533923 1 (.node 10533919 1 .leaf .leaf) (.node 10533927 1 .leaf .leaf)) (.node 10533995 2 (.node 10533935 1 .leaf .leaf) .leaf))) (.node 10534027 1 (.node 10534015 1 (.node 10534007 1 (.node 10534003 1 .leaf .leaf) (.node 10534011 1 .leaf .leaf)) (.node 10534023 1 (.node 10534019 1 .leaf .leaf) .leaf)) (.node 10534043 1 (.node 10534035 1 (.node 10534031 1 .leaf .leaf) (.node 10534039 1 .leaf .leaf)) (.node 10534107 2 (.node 10534047 1 .leaf .leaf) .leaf)))) (.node 10535675 1 (.node 10534891 1 (.node 10534555 1 (.node 10534331 1 (.node 10534223 1 .leaf .leaf) (.node 10534443 1 .leaf .leaf)) (.node 10534779 1 (.node 10534667 1 .leaf .leaf) .leaf)) (.node 10535339 1 (.node 10535115 1 (.node 10535003 1 .leaf .leaf) (.node 10535227 1 .leaf .leaf)) (.node 10535563 1 (.node 10535451 1 .leaf .leaf) .leaf))) (.node 10536459 1 (.node 10536123 1 (.node 10535899 1 (.node 10535787 1 .leaf .leaf) (.node 10536011 1 .leaf .leaf)) (.node 10536347 1 (.node 10536235 1 .leaf .leaf) .leaf)) (.node 10536795 1 (.node 10536683 1 (.node 10536571 1 .leaf .leaf) .leaf) (.node 10715771 11 (.node 10536907 1 .leaf .leaf) .leaf))))))) (.node 10784875 1 (.node 10722043 7 (.node 10715999 1 (.node 10715887 4 (.node 10715803 2 (.node 10715791 2 (.node 10715783 2 (.node 10715779 6 .leaf .leaf) (.node 10715787 2 .leaf .leaf)) (.node 10715799 2 (.node 10715795 2 .leaf .leaf) .leaf)) (.node 10715819 2 (.node 10715811 2 (.node 10715807 2 .leaf .leaf) (.node 10715815 2 .leaf .leaf)) (.node 10715883 5 (.node 10715823 2 .leaf .leaf) .leaf))) (.node 10715915 2 (.node 10715903 2 (.node 10715895 2 (.node 10715891 3 .leaf .leaf) (.node 10715899 2 .leaf .leaf)) (.node 10715911 2 (.node 10715907 2 .leaf .leaf) .leaf)) (.node 10715931 2 (.node 10715923 2 (.node 10715919 2 .leaf .leaf) (.node 10715927 2 .leaf .leaf)) (.node 10715995 8 (.node 10715935 2 .leaf .leaf) .leaf)))) (.node 10717339 2 (.node 10716555 1 (.node 10716219 3 (.node 10716111 1 (.node 10716107 6 .leaf .leaf) (.node 10716115 1 .leaf .leaf)) (.node 10716443 2 (.node 10716331 1 .leaf .leaf) .leaf)) (.node 10717003 1 (.node 10716779 1 (.node 10716667 2 .leaf .leaf) (.node 10716891 2 .leaf .leaf)) (.node 10717227 1 (.node 10717115 2 .leaf .leaf) .leaf))) (.node 10718123 1 (.node 10717787 2 (.node 10717563 2 (.node 10717451 1 .leaf .leaf) (.node 10717675 1 .leaf .leaf)) (.node 10718011 2 (.node 10717899 1 .leaf .leaf) .leaf)) (.node 10718571 1 (.node 10718347 1 (.node 10718235 2 .leaf .leaf) (.node 10718459 2 .leaf .leaf)) (.node 10718795 1 (.node 10718683 2 .leaf .leaf) .leaf))))) (.node 10725067 1 (.node 10723499 1 (.node 10722715 4 (.node 10722379 1 (.node 10722159 1 (.node 10722155 4 .leaf .leaf) (.node 10722267 5 .leaf .leaf)) (.node 10722603 1 (.node 10722491 2 .leaf .leaf) .leaf)) (.node 10723163 2 (.node 10722939 2 (.node 10722827 1 .leaf .leaf) (.node 10723051 1 .leaf .leaf)) (.node 10723387 2 (.node 10723275 1 .leaf .leaf) .leaf))) (.node 10724283 2 (.node 10723947 1 (.node 10723723 1 (.node 10723611 2 .leaf .leaf) (.node 10723835 2 .leaf .leaf)) (.node 10724171 1 (.node 10724059 2 .leaf .leaf) .leaf)) (.node 10724731 2 (.node 10724507 2 (.node 10724395 1 .leaf .leaf) (.node 10724619 1 .leaf .leaf)) (.node 10724955 2 (.node 10724843 1 .leaf .leaf) .leaf)))) (.node 10734699 6 (.node 10728543 2 (.node 10728427 1 (.node 10728319 2 (.node 10728315 24 .leaf .leaf) (.node 10728323 1 .leaf .leaf)) (.node 10728539 3 (.node 10728431 1 .leaf .leaf) .leaf)) (.node 10728763 2 (.node 10728655 1 (.node 10728547 1 .leaf .leaf) (.node 10728659 1 .leaf .leaf)) (.node 10734587 1 (.node 10728767 1 .leaf .leaf) .leaf))) (.node 10747243 3 (.node 10740863 1 (.node 10735151 1 (.node 10734927 1 .leaf .leaf) (.node 10740859 3 .leaf .leaf)) (.node 10741087 1 (.node 10740971 1 .leaf .leaf) .leaf)) (.node 10765947 2 (.node 10759787 1 (.node 10753403 2 .leaf .leaf) .leaf) (.node 10778491 2 (.node 10772331 1 .leaf .leaf) .leaf)))))) (.node 11073319 1 (.node 11068235 1 (.node 10872683 1 (.node 10828667 2 (.node 10809963 1 (.node 10797419 1 (.node 10791035 2 .leaf .leaf) (.node 10803579 2 .leaf .leaf)) (.node 10822507 1 (.node 10816123 2 .leaf .leaf) .leaf)) (.node 10853755 2 (.node 10841211 2 (.node 10835051 1 .leaf .leaf) (.node 10847595 1 .leaf .leaf)) (.node 10866299 2 (.node 10860139 1 .leaf .leaf) .leaf))) (.node 11067451 1 (.node 11067115 5 (.node 10885227 1 (.node 10878843 2 .leaf .leaf) (.node 11067003 12 .leaf .leaf)) (.node 11067339 3 (.node 11067227 4 .leaf .leaf) .leaf)) (.node 11067899 1 (.node 11067675 1 (.node 11067563 1 .leaf .leaf) (.node 11067787 1 .leaf .leaf)) (.node 11068123 1 (.node 11068011 1 .leaf .leaf) .leaf)))) (.node 11069803 1 (.node 11069019 1 (.node 11068683 1 (.node 11068459 1 (.node 11068347 1 .leaf .leaf) (.node 11068571 1 .leaf .leaf)) (.node 11068907 1 (.node 11068795 1 .leaf .leaf) .leaf)) (.node 11069467 1 (.node 11069243 1 (.node 11069131 1 .leaf .leaf) (.node 11069355 1 .leaf .leaf)) (.node 11069691 1 (.node 11069579 1 .leaf .leaf) .leaf))) (.node 11073291 1 (.node 11073279 3 (.node 11070027 1 (.node 11069915 1 .leaf .leaf) (.node 11073275 3 .leaf .leaf)) (.node 11073287 1 (.node 11073283 1 .leaf .leaf) .leaf)) (.node 11073307 1 (.node 11073299 1 (.node 11073295 1 .leaf .leaf) (.node 11073303 1 .leaf .leaf)) (.node 11073315 1 (.node 11073311 1 .leaf .leaf) .leaf))))) (.node 11074731 1 (.node 11073431 1 (.node 11073403 1 (.node 11073391 1 (.node 11073327 1 (.node 11073323 1 .leaf .leaf) (.node 11073387 2 .leaf .leaf)) (.node 11073399 1 (.node 11073395 1 .leaf .leaf) .leaf)) (.node 11073419 1 (.node 11073411 1 (.node 11073407 1 .leaf .leaf) (.node 11073415 1 .leaf .leaf)) (.node 11073427 1 (.node 11073423 1 .leaf .leaf) .leaf))) (.node 11073947 1 (.node 11073611 1 (.node 11073439 1 (.node 11073435 1 .leaf .leaf) (.node 11073499 2 .leaf .leaf)) (.node 11073835 1 (.node 11073723 1 .leaf .leaf) .leaf)) (.node 11074395 1 (.node 11074171 1 (.node 11074059 1 .leaf .leaf) (.node 11074283 1 .leaf .leaf)) (.node 11074619 1 (.node 11074507 1 .leaf .leaf) .leaf)))) (.node 11076299 1 (.node 11075515 1 (.node 11075179 1 (.node 11074955 1 (.node 11074843 1 .leaf .leaf) (.node 11075067 1 .leaf .leaf)) (.node 11075403 1 (.node 11075291 1 .leaf .leaf) .leaf)) (.node 11075963 1 (.node 11075739 1 (.node 11075627 1 .leaf .leaf) (.node 11075851 1 .leaf .leaf)) (.node 11076187 1 (.node 11076075 1 .leaf .leaf) .leaf))) (.node 11092095 1 (.node 11085931 2 (.node 11079551 1 (.node 11079547 3 .leaf .leaf) (.node 11079771 3 .leaf .leaf)) (.node 11092091 4 (.node 11086159 1 .leaf .leaf) .leaf)) (.node 11098475 2 (.node 11098367 1 (.node 11098363 1 .leaf .leaf) .leaf) (.node 11104635 3 (.node 11098703 1 .leaf .leaf) .leaf))))))))
private def btW5Tree_L_R_R_R : RankBst := (.node 11813483 1 (.node 11449707 1 (.node 11419243 1 (.node 11418263 1 (.node 11198827 1 (.node 11154811 2 (.node 11136107 1 (.node 11123563 1 (.node 11117179 2 .leaf .leaf) (.node 11129723 2 .leaf .leaf)) (.node 11148651 1 (.node 11142267 2 .leaf .leaf) .leaf)) (.node 11179899 2 (.node 11167355 2 (.node 11161195 1 .leaf .leaf) (.node 11173739 1 .leaf .leaf)) (.node 11192443 2 (.node 11186283 1 .leaf .leaf) .leaf))) (.node 11418235 5 (.node 11223915 1 (.node 11211371 1 (.node 11204987 2 .leaf .leaf) (.node 11217531 2 .leaf .leaf)) (.node 11236459 1 (.node 11230075 2 .leaf .leaf) .leaf)) (.node 11418251 1 (.node 11418243 1 (.node 11418239 5 .leaf .leaf) (.node 11418247 1 .leaf .leaf)) (.node 11418259 1 (.node 11418255 1 .leaf .leaf) .leaf)))) (.node 11418375 1 (.node 11418347 1 (.node 11418279 1 (.node 11418271 1 (.node 11418267 1 .leaf .leaf) (.node 11418275 1 .leaf .leaf)) (.node 11418287 1 (.node 11418283 1 .leaf .leaf) .leaf)) (.node 11418363 1 (.node 11418355 1 (.node 11418351 1 .leaf .leaf) (.node 11418359 1 .leaf .leaf)) (.node 11418371 1 (.node 11418367 1 .leaf .leaf) .leaf))) (.node 11418459 1 (.node 11418391 1 (.node 11418383 1 (.node 11418379 1 .leaf .leaf) (.node 11418387 1 .leaf .leaf)) (.node 11418399 1 (.node 11418395 1 .leaf .leaf) .leaf)) (.node 11418907 1 (.node 11418683 1 (.node 11418571 2 .leaf .leaf) (.node 11418795 1 .leaf .leaf)) (.node 11419131 1 (.node 11419019 1 .leaf .leaf) .leaf))))) (.node 11425403 2 (.node 11420811 1 (.node 11420027 1 (.node 11419691 1 (.node 11419467 1 (.node 11419355 1 .leaf .leaf) (.node 11419579 1 .leaf .leaf)) (.node 11419915 1 (.node 11419803 1 .leaf .leaf) .leaf)) (.node 11420475 1 (.node 11420251 1 (.node 11420139 1 .leaf .leaf) (.node 11420363 1 .leaf .leaf)) (.node 11420699 1 (.node 11420587 1 .leaf .leaf) .leaf))) (.node 11424623 1 (.node 11421259 1 (.node 11421035 1 (.node 11420923 1 .leaf .leaf) (.node 11421147 1 .leaf .leaf)) (.node 11424619 4 (.node 11424507 3 .leaf .leaf) .leaf)) (.node 11425067 1 (.node 11424843 1 (.node 11424731 2 .leaf .leaf) (.node 11424955 2 .leaf .leaf)) (.node 11425291 1 (.node 11425179 2 .leaf .leaf) .leaf)))) (.node 11426971 2 (.node 11426187 1 (.node 11425851 2 (.node 11425627 2 (.node 11425515 1 .leaf .leaf) (.node 11425739 1 .leaf .leaf)) (.node 11426075 2 (.node 11425963 1 .leaf .leaf) .leaf)) (.node 11426635 1 (.node 11426411 1 (.node 11426299 2 .leaf .leaf) (.node 11426523 2 .leaf .leaf)) (.node 11426859 1 (.node 11426747 2 .leaf .leaf) .leaf))) (.node 11430783 1 (.node 11427419 2 (.node 11427195 2 (.node 11427083 1 .leaf .leaf) (.node 11427307 1 .leaf .leaf)) (.node 11430779 1 (.node 11427531 1 .leaf .leaf) .leaf)) (.node 11431007 1 (.node 11430895 1 (.node 11430787 1 .leaf .leaf) .leaf) (.node 11443323 1 (.node 11437163 1 .leaf .leaf) .leaf)))))) (.node 11775759 1 (.node 11770027 1 (.node 11537515 1 (.node 11493499 1 (.node 11474795 1 (.node 11462251 1 (.node 11455867 1 .leaf .leaf) (.node 11468411 1 .leaf .leaf)) (.node 11487339 1 (.node 11480955 1 .leaf .leaf) .leaf)) (.node 11518587 1 (.node 11506043 1 (.node 11499883 1 .leaf .leaf) (.node 11512427 1 .leaf .leaf)) (.node 11531131 1 (.node 11524971 1 .leaf .leaf) .leaf))) (.node 11581307 1 (.node 11562603 1 (.node 11550059 1 (.node 11543675 1 .leaf .leaf) (.node 11556219 1 .leaf .leaf)) (.node 11575147 1 (.node 11568763 1 .leaf .leaf) .leaf)) (.node 11769691 7 (.node 11769467 6 (.node 11587691 1 .leaf .leaf) (.node 11769579 8 .leaf .leaf)) (.node 11769915 2 (.node 11769803 2 .leaf .leaf) .leaf)))) (.node 11771595 1 (.node 11770811 2 (.node 11770475 1 (.node 11770251 1 (.node 11770139 2 .leaf .leaf) (.node 11770363 2 .leaf .leaf)) (.node 11770699 1 (.node 11770587 2 .leaf .leaf) .leaf)) (.node 11771259 2 (.node 11771035 2 (.node 11770923 1 .leaf .leaf) (.node 11771147 1 .leaf .leaf)) (.node 11771483 2 (.node 11771371 1 .leaf .leaf) .leaf))) (.node 11772379 2 (.node 11772043 1 (.node 11771819 1 (.node 11771707 2 .leaf .leaf) (.node 11771931 2 .leaf .leaf)) (.node 11772267 1 (.node 11772155 2 .leaf .leaf) .leaf)) (.node 11775747 3 (.node 11775739 25 (.node 11772491 1 .leaf .leaf) (.node 11775743 4 .leaf .leaf)) (.node 11775755 1 (.node 11775751 1 .leaf .leaf) .leaf))))) (.node 11776523 1 (.node 11775871 1 (.node 11775787 1 (.node 11775775 1 (.node 11775767 1 (.node 11775763 1 .leaf .leaf) (.node 11775771 1 .leaf .leaf)) (.node 11775783 1 (.node 11775779 1 .leaf .leaf) .leaf)) (.node 11775859 1 (.node 11775851 5 (.node 11775791 1 .leaf .leaf) (.node 11775855 1 .leaf .leaf)) (.node 11775867 1 (.node 11775863 1 .leaf .leaf) .leaf))) (.node 11775899 1 (.node 11775887 1 (.node 11775879 1 (.node 11775875 1 .leaf .leaf) (.node 11775883 1 .leaf .leaf)) (.node 11775895 1 (.node 11775891 1 .leaf .leaf) .leaf)) (.node 11776187 1 (.node 11775963 7 (.node 11775903 1 .leaf .leaf) (.node 11776075 1 .leaf .leaf)) (.node 11776411 1 (.node 11776299 1 .leaf .leaf) .leaf)))) (.node 11778091 1 (.node 11777307 1 (.node 11776971 1 (.node 11776747 1 (.node 11776635 1 .leaf .leaf) (.node 11776859 1 .leaf .leaf)) (.node 11777195 1 (.node 11777083 1 .leaf .leaf) .leaf)) (.node 11777755 1 (.node 11777531 1 (.node 11777419 1 .leaf .leaf) (.node 11777643 1 .leaf .leaf)) (.node 11777979 1 (.node 11777867 1 .leaf .leaf) .leaf))) (.node 11782011 2 (.node 11778539 1 (.node 11778315 1 (.node 11778203 1 .leaf .leaf) (.node 11778427 1 .leaf .leaf)) (.node 11778763 1 (.node 11778651 1 .leaf .leaf) .leaf)) (.node 11794555 1 (.node 11788395 1 (.node 11782235 1 .leaf .leaf) .leaf) (.node 11807099 1 (.node 11800939 1 .leaf .leaf) .leaf))))))) (.node 12183419 1 (.node 12121707 1 (.node 12120727 1 (.node 11901291 1 (.node 11857275 1 (.node 11838571 1 (.node 11826027 1 (.node 11819643 1 .leaf .leaf) (.node 11832187 1 .leaf .leaf)) (.node 11851115 1 (.node 11844731 1 .leaf .leaf) .leaf)) (.node 11882363 1 (.node 11869819 1 (.node 11863659 1 .leaf .leaf) (.node 11876203 1 .leaf .leaf)) (.node 11894907 1 (.node 11888747 1 .leaf .leaf) .leaf))) (.node 12120699 7 (.node 11926379 1 (.node 11913835 1 (.node 11907451 1 .leaf .leaf) (.node 11919995 1 .leaf .leaf)) (.node 11938923 1 (.node 11932539 1 .leaf .leaf) .leaf)) (.node 12120715 1 (.node 12120707 1 (.node 12120703 2 .leaf .leaf) (.node 12120711 1 .leaf .leaf)) (.node 12120723 1 (.node 12120719 1 .leaf .leaf) .leaf)))) (.node 12120839 1 (.node 12120811 1 (.node 12120743 1 (.node 12120735 1 (.node 12120731 1 .leaf .leaf) (.node 12120739 1 .leaf .leaf)) (.node 12120751 1 (.node 12120747 1 .leaf .leaf) .leaf)) (.node 12120827 1 (.node 12120819 1 (.node 12120815 1 .leaf .leaf) (.node 12120823 1 .leaf .leaf)) (.node 12120835 1 (.node 12120831 1 .leaf .leaf) .leaf))) (.node 12120923 1 (.node 12120855 1 (.node 12120847 1 (.node 12120843 1 .leaf .leaf) (.node 12120851 1 .leaf .leaf)) (.node 12120863 1 (.node 12120859 1 .leaf .leaf) .leaf)) (.node 12121371 1 (.node 12121147 1 (.node 12121035 1 .leaf .leaf) (.node 12121259 1 .leaf .leaf)) (.node 12121595 1 (.node 12121483 1 .leaf .leaf) .leaf))))) (.node 12127979 1 (.node 12123275 1 (.node 12122491 1 (.node 12122155 1 (.node 12121931 1 (.node 12121819 1 .leaf .leaf) (.node 12122043 1 .leaf .leaf)) (.node 12122379 1 (.node 12122267 1 .leaf .leaf) .leaf)) (.node 12122939 1 (.node 12122715 1 (.node 12122603 1 .leaf .leaf) (.node 12122827 1 .leaf .leaf)) (.node 12123163 1 (.node 12123051 1 .leaf .leaf) .leaf))) (.node 12127195 2 (.node 12123723 1 (.node 12123499 1 (.node 12123387 1 .leaf .leaf) (.node 12123611 1 .leaf .leaf)) (.node 12127083 5 (.node 12126971 6 .leaf .leaf) .leaf)) (.node 12127643 2 (.node 12127419 2 (.node 12127307 1 .leaf .leaf) (.node 12127531 1 .leaf .leaf)) (.node 12127867 2 (.node 12127755 1 .leaf .leaf) .leaf)))) (.node 12129547 1 (.node 12128763 2 (.node 12128427 1 (.node 12128203 1 (.node 12128091 2 .leaf .leaf) (.node 12128315 2 .leaf .leaf)) (.node 12128651 1 (.node 12128539 2 .leaf .leaf) .leaf)) (.node 12129211 2 (.node 12128987 2 (.node 12128875 1 .leaf .leaf) (.node 12129099 1 .leaf .leaf)) (.node 12129435 2 (.node 12129323 1 .leaf .leaf) .leaf))) (.node 12145787 1 (.node 12129995 1 (.node 12129771 1 (.node 12129659 2 .leaf .leaf) (.node 12129883 2 .leaf .leaf)) (.node 12139627 1 (.node 12133243 1 .leaf .leaf) .leaf)) (.node 12164715 1 (.node 12158331 1 (.node 12152171 1 .leaf .leaf) .leaf) (.node 12177259 1 (.node 12170875 1 .leaf .leaf) .leaf)))))) (.node 12478243 1 (.node 12473051 2 (.node 12271227 1 (.node 12227435 1 (.node 12208507 1 (.node 12195963 1 (.node 12189803 1 .leaf .leaf) (.node 12202347 1 .leaf .leaf)) (.node 12221051 1 (.node 12214891 1 .leaf .leaf) .leaf)) (.node 12252523 1 (.node 12239979 1 (.node 12233595 1 .leaf .leaf) (.node 12246139 1 .leaf .leaf)) (.node 12265067 1 (.node 12258683 1 .leaf .leaf) .leaf))) (.node 12472267 1 (.node 12471931 2 (.node 12283771 1 (.node 12277611 1 .leaf .leaf) (.node 12290155 1 .leaf .leaf)) (.node 12472155 3 (.node 12472043 6 .leaf .leaf) .leaf)) (.node 12472715 1 (.node 12472491 1 (.node 12472379 2 .leaf .leaf) (.node 12472603 2 .leaf .leaf)) (.node 12472939 1 (.node 12472827 2 .leaf .leaf) .leaf)))) (.node 12474619 2 (.node 12473835 1 (.node 12473499 2 (.node 12473275 2 (.node 12473163 1 .leaf .leaf) (.node 12473387 1 .leaf .leaf)) (.node 12473723 2 (.node 12473611 1 .leaf .leaf) .leaf)) (.node 12474283 1 (.node 12474059 1 (.node 12473947 2 .leaf .leaf) (.node 12474171 2 .leaf .leaf)) (.node 12474507 1 (.node 12474395 2 .leaf .leaf) .leaf))) (.node 12478215 1 (.node 12478203 2 (.node 12474843 2 (.node 12474731 1 .leaf .leaf) (.node 12474955 1 .leaf .leaf)) (.node 12478211 1 (.node 12478207 1 .leaf .leaf) .leaf)) (.node 12478231 1 (.node 12478223 1 (.node 12478219 1 .leaf .leaf) (.node 12478227 1 .leaf .leaf)) (.node 12478239 1 (.node 12478235 1 .leaf .leaf) .leaf))))) (.node 12479547 1 (.node 12478355 1 (.node 12478327 1 (.node 12478315 3 (.node 12478251 1 (.node 12478247 1 .leaf .leaf) (.node 12478255 1 .leaf .leaf)) (.node 12478323 1 (.node 12478319 1 .leaf .leaf) .leaf)) (.node 12478343 1 (.node 12478335 1 (.node 12478331 1 .leaf .leaf) (.node 12478339 1 .leaf .leaf)) (.node 12478351 1 (.node 12478347 1 .leaf .leaf) .leaf))) (.node 12478763 1 (.node 12478427 2 (.node 12478363 1 (.node 12478359 1 .leaf .leaf) (.node 12478367 1 .leaf .leaf)) (.node 12478651 1 (.node 12478539 1 .leaf .leaf) .leaf)) (.node 12479211 1 (.node 12478987 1 (.node 12478875 1 .leaf .leaf) (.node 12479099 1 .leaf .leaf)) (.node 12479435 1 (.node 12479323 1 .leaf .leaf) .leaf)))) (.node 12481115 1 (.node 12480331 1 (.node 12479995 1 (.node 12479771 1 (.node 12479659 1 .leaf .leaf) (.node 12479883 1 .leaf .leaf)) (.node 12480219 1 (.node 12480107 1 .leaf .leaf) .leaf)) (.node 12480779 1 (.node 12480555 1 (.node 12480443 1 .leaf .leaf) (.node 12480667 1 .leaf .leaf)) (.node 12481003 1 (.node 12480891 1 .leaf .leaf) .leaf))) (.node 12509563 1 (.node 12490859 1 (.node 12484475 2 (.node 12481227 1 .leaf .leaf) (.node 12484699 1 .leaf .leaf)) (.node 12503403 1 (.node 12497019 1 .leaf .leaf) .leaf)) (.node 12528491 1 (.node 12522107 1 (.node 12515947 1 .leaf .leaf) .leaf) (.node 12541035 1 (.node 12534651 1 .leaf .leaf) .leaf))))))))
private def btW5Tree_L_R_L : RankBst := (.node 10460523 1 btW5Tree_L_R_L_L btW5Tree_L_R_L_R)
private def btW5Tree_L_R_R : RankBst := (.node 11111019 1 btW5Tree_L_R_R_L btW5Tree_L_R_R_R)
private def btW5Tree_L_L : RankBst := (.node 275915 1 btW5Tree_L_L_L btW5Tree_L_L_R)
private def btW5Tree_L_R : RankBst := (.node 10511595 1 btW5Tree_L_R_L btW5Tree_L_R_R)
private def btW5Tree_R_L_L_L : RankBst := (.node 13293675 1 (.node 12923515 1 (.node 12824731 1 (.node 12823211 1 (.node 12635003 1 (.node 12591211 1 (.node 12572283 1 (.node 12559739 1 (.node 12553579 1 .leaf .leaf) (.node 12566123 1 .leaf .leaf)) (.node 12584827 1 (.node 12578667 1 .leaf .leaf) .leaf)) (.node 12616299 1 (.node 12603755 1 (.node 12597371 1 .leaf .leaf) (.node 12609915 1 .leaf .leaf)) (.node 12628843 1 (.node 12622459 1 .leaf .leaf) .leaf))) (.node 12823183 1 (.node 12823171 1 (.node 12823163 4 (.node 12641387 1 .leaf .leaf) (.node 12823167 2 .leaf .leaf)) (.node 12823179 1 (.node 12823175 1 .leaf .leaf) .leaf)) (.node 12823199 1 (.node 12823191 1 (.node 12823187 1 .leaf .leaf) (.node 12823195 1 .leaf .leaf)) (.node 12823207 1 (.node 12823203 1 .leaf .leaf) .leaf)))) (.node 12823323 1 (.node 12823295 1 (.node 12823283 1 (.node 12823275 1 (.node 12823215 1 .leaf .leaf) (.node 12823279 1 .leaf .leaf)) (.node 12823291 1 (.node 12823287 1 .leaf .leaf) .leaf)) (.node 12823311 1 (.node 12823303 1 (.node 12823299 1 .leaf .leaf) (.node 12823307 1 .leaf .leaf)) (.node 12823319 1 (.node 12823315 1 .leaf .leaf) .leaf))) (.node 12823947 1 (.node 12823611 1 (.node 12823387 1 (.node 12823327 1 .leaf .leaf) (.node 12823499 1 .leaf .leaf)) (.node 12823835 1 (.node 12823723 1 .leaf .leaf) .leaf)) (.node 12824395 1 (.node 12824171 1 (.node 12824059 1 .leaf .leaf) (.node 12824283 1 .leaf .leaf)) (.node 12824619 1 (.node 12824507 1 .leaf .leaf) .leaf))))) (.node 12831003 2 (.node 12829435 4 (.node 12825515 1 (.node 12825179 1 (.node 12824955 1 (.node 12824843 1 .leaf .leaf) (.node 12825067 1 .leaf .leaf)) (.node 12825403 1 (.node 12825291 1 .leaf .leaf) .leaf)) (.node 12825963 1 (.node 12825739 1 (.node 12825627 1 .leaf .leaf) (.node 12825851 1 .leaf .leaf)) (.node 12826187 1 (.node 12826075 1 .leaf .leaf) .leaf))) (.node 12830219 1 (.node 12829883 2 (.node 12829659 2 (.node 12829547 2 .leaf .leaf) (.node 12829771 1 .leaf .leaf)) (.node 12830107 2 (.node 12829995 1 .leaf .leaf) .leaf)) (.node 12830667 1 (.node 12830443 1 (.node 12830331 2 .leaf .leaf) (.node 12830555 2 .leaf .leaf)) (.node 12830891 1 (.node 12830779 2 .leaf .leaf) .leaf)))) (.node 12835707 1 (.node 12831787 1 (.node 12831451 2 (.node 12831227 2 (.node 12831115 1 .leaf .leaf) (.node 12831339 1 .leaf .leaf)) (.node 12831675 2 (.node 12831563 1 .leaf .leaf) .leaf)) (.node 12832235 1 (.node 12832011 1 (.node 12831899 2 .leaf .leaf) (.node 12832123 2 .leaf .leaf)) (.node 12832459 1 (.node 12832347 2 .leaf .leaf) .leaf))) (.node 12879723 1 (.node 12860795 1 (.node 12848251 1 (.node 12842091 1 .leaf .leaf) (.node 12854635 1 .leaf .leaf)) (.node 12873339 1 (.node 12867179 1 .leaf .leaf) .leaf)) (.node 12904811 1 (.node 12892267 1 (.node 12885883 1 .leaf .leaf) (.node 12898427 1 .leaf .leaf)) (.node 12917355 1 (.node 12910971 1 .leaf .leaf) .leaf)))))) (.node 13180787 1 (.node 13176187 2 (.node 13174619 2 (.node 12967531 1 (.node 12948603 1 (.node 12936059 1 (.node 12929899 1 .leaf .leaf) (.node 12942443 1 .leaf .leaf)) (.node 12961147 1 (.node 12954987 1 .leaf .leaf) .leaf)) (.node 12992619 1 (.node 12980075 1 (.node 12973691 1 .leaf .leaf) (.node 12986235 1 .leaf .leaf)) (.node 13174507 3 (.node 13174395 2 .leaf .leaf) .leaf))) (.node 13175403 1 (.node 13175067 2 (.node 13174843 2 (.node 13174731 1 .leaf .leaf) (.node 13174955 1 .leaf .leaf)) (.node 13175291 2 (.node 13175179 1 .leaf .leaf) .leaf)) (.node 13175851 1 (.node 13175627 1 (.node 13175515 2 .leaf .leaf) (.node 13175739 2 .leaf .leaf)) (.node 13176075 1 (.node 13175963 2 .leaf .leaf) .leaf)))) (.node 13180675 1 (.node 13176971 1 (.node 13176635 2 (.node 13176411 2 (.node 13176299 1 .leaf .leaf) (.node 13176523 1 .leaf .leaf)) (.node 13176859 2 (.node 13176747 1 .leaf .leaf) .leaf)) (.node 13177419 1 (.node 13177195 1 (.node 13177083 2 .leaf .leaf) (.node 13177307 2 .leaf .leaf)) (.node 13180671 1 (.node 13180667 2 .leaf .leaf) .leaf))) (.node 13180703 1 (.node 13180691 1 (.node 13180683 1 (.node 13180679 1 .leaf .leaf) (.node 13180687 1 .leaf .leaf)) (.node 13180699 1 (.node 13180695 1 .leaf .leaf) .leaf)) (.node 13180719 1 (.node 13180711 1 (.node 13180707 1 .leaf .leaf) (.node 13180715 1 .leaf .leaf)) (.node 13180783 1 (.node 13180779 4 .leaf .leaf) .leaf))))) (.node 13182683 1 (.node 13181115 1 (.node 13180815 1 (.node 13180803 1 (.node 13180795 1 (.node 13180791 1 .leaf .leaf) (.node 13180799 1 .leaf .leaf)) (.node 13180811 1 (.node 13180807 1 .leaf .leaf) .leaf)) (.node 13180831 1 (.node 13180823 1 (.node 13180819 1 .leaf .leaf) (.node 13180827 1 .leaf .leaf)) (.node 13181003 1 (.node 13180891 2 .leaf .leaf) .leaf))) (.node 13181899 1 (.node 13181563 1 (.node 13181339 1 (.node 13181227 1 .leaf .leaf) (.node 13181451 1 .leaf .leaf)) (.node 13181787 1 (.node 13181675 1 .leaf .leaf) .leaf)) (.node 13182347 1 (.node 13182123 1 (.node 13182011 1 .leaf .leaf) (.node 13182235 1 .leaf .leaf)) (.node 13182571 1 (.node 13182459 1 .leaf .leaf) .leaf)))) (.node 13212027 1 (.node 13183467 1 (.node 13183131 1 (.node 13182907 1 (.node 13182795 1 .leaf .leaf) (.node 13183019 1 .leaf .leaf)) (.node 13183355 1 (.node 13183243 1 .leaf .leaf) .leaf)) (.node 13193323 1 (.node 13183691 1 (.node 13183579 1 .leaf .leaf) (.node 13186939 1 .leaf .leaf)) (.node 13205867 1 (.node 13199483 1 .leaf .leaf) .leaf))) (.node 13256043 1 (.node 13237115 1 (.node 13224571 1 (.node 13218411 1 .leaf .leaf) (.node 13230955 1 .leaf .leaf)) (.node 13249659 1 (.node 13243499 1 .leaf .leaf) .leaf)) (.node 13274747 1 (.node 13268587 1 (.node 13262203 1 .leaf .leaf) .leaf) (.node 13287291 1 (.node 13281131 1 .leaf .leaf) .leaf))))))) (.node 13663611 1 (.node 13527979 1 (.node 13525759 1 (.node 13525647 1 (.node 13337467 1 (.node 13318763 1 (.node 13306219 1 (.node 13299835 1 .leaf .leaf) (.node 13312379 1 .leaf .leaf)) (.node 13331307 1 (.node 13324923 1 .leaf .leaf) .leaf)) (.node 13525635 1 (.node 13525627 4 (.node 13343851 1 .leaf .leaf) (.node 13525631 2 .leaf .leaf)) (.node 13525643 1 (.node 13525639 1 .leaf .leaf) .leaf))) (.node 13525675 1 (.node 13525663 1 (.node 13525655 1 (.node 13525651 1 .leaf .leaf) (.node 13525659 1 .leaf .leaf)) (.node 13525671 1 (.node 13525667 1 .leaf .leaf) .leaf)) (.node 13525747 1 (.node 13525739 1 (.node 13525679 1 .leaf .leaf) (.node 13525743 1 .leaf .leaf)) (.node 13525755 1 (.node 13525751 1 .leaf .leaf) .leaf)))) (.node 13526411 1 (.node 13525787 1 (.node 13525775 1 (.node 13525767 1 (.node 13525763 1 .leaf .leaf) (.node 13525771 1 .leaf .leaf)) (.node 13525783 1 (.node 13525779 1 .leaf .leaf) .leaf)) (.node 13526075 1 (.node 13525851 1 (.node 13525791 1 .leaf .leaf) (.node 13525963 1 .leaf .leaf)) (.node 13526299 1 (.node 13526187 1 .leaf .leaf) .leaf))) (.node 13527195 1 (.node 13526859 1 (.node 13526635 1 (.node 13526523 1 .leaf .leaf) (.node 13526747 1 .leaf .leaf)) (.node 13527083 1 (.node 13526971 1 .leaf .leaf) .leaf)) (.node 13527643 1 (.node 13527419 1 (.node 13527307 1 .leaf .leaf) (.node 13527531 1 .leaf .leaf)) (.node 13527867 1 (.node 13527755 1 .leaf .leaf) .leaf))))) (.node 13534251 1 (.node 13532683 1 (.node 13531899 5 (.node 13528427 1 (.node 13528203 1 (.node 13528091 1 .leaf .leaf) (.node 13528315 1 .leaf .leaf)) (.node 13528651 1 (.node 13528539 1 .leaf .leaf) .leaf)) (.node 13532347 2 (.node 13532123 2 (.node 13532011 2 .leaf .leaf) (.node 13532235 1 .leaf .leaf)) (.node 13532571 2 (.node 13532459 1 .leaf .leaf) .leaf))) (.node 13533467 2 (.node 13533131 1 (.node 13532907 1 (.node 13532795 2 .leaf .leaf) (.node 13533019 2 .leaf .leaf)) (.node 13533355 1 (.node 13533243 2 .leaf .leaf) .leaf)) (.node 13533915 2 (.node 13533691 2 (.node 13533579 1 .leaf .leaf) (.node 13533803 1 .leaf .leaf)) (.node 13534139 2 (.node 13534027 1 .leaf .leaf) .leaf)))) (.node 13582187 1 (.node 13538171 1 (.node 13534699 1 (.node 13534475 1 (.node 13534363 2 .leaf .leaf) (.node 13534587 2 .leaf .leaf)) (.node 13534923 1 (.node 13534811 2 .leaf .leaf) .leaf)) (.node 13563259 1 (.node 13550715 1 (.node 13544555 1 .leaf .leaf) (.node 13557099 1 .leaf .leaf)) (.node 13575803 1 (.node 13569643 1 .leaf .leaf) .leaf))) (.node 13625979 1 (.node 13607275 1 (.node 13594731 1 (.node 13588347 1 .leaf .leaf) (.node 13600891 1 .leaf .leaf)) (.node 13619819 1 (.node 13613435 1 .leaf .leaf) .leaf)) (.node 13644907 1 (.node 13638523 1 (.node 13632363 1 .leaf .leaf) .leaf) (.node 13657451 1 (.node 13651067 1 .leaf .leaf) .leaf)))))) (.node 13883275 1 (.node 13879323 2 (.node 13877755 2 (.node 13876971 3 (.node 13688699 1 (.node 13676155 1 (.node 13669995 1 .leaf .leaf) (.node 13682539 1 .leaf .leaf)) (.node 13876859 2 (.node 13695083 1 .leaf .leaf) .leaf)) (.node 13877419 1 (.node 13877195 1 (.node 13877083 2 .leaf .leaf) (.node 13877307 2 .leaf .leaf)) (.node 13877643 1 (.node 13877531 2 .leaf .leaf) .leaf))) (.node 13878539 1 (.node 13878203 2 (.node 13877979 2 (.node 13877867 1 .leaf .leaf) (.node 13878091 1 .leaf .leaf)) (.node 13878427 2 (.node 13878315 1 .leaf .leaf) .leaf)) (.node 13878987 1 (.node 13878763 1 (.node 13878651 2 .leaf .leaf) (.node 13878875 2 .leaf .leaf)) (.node 13879211 1 (.node 13879099 2 .leaf .leaf) .leaf)))) (.node 13883163 1 (.node 13883135 1 (.node 13879771 2 (.node 13879547 2 (.node 13879435 1 .leaf .leaf) (.node 13879659 1 .leaf .leaf)) (.node 13883131 2 (.node 13879883 1 .leaf .leaf) .leaf)) (.node 13883151 1 (.node 13883143 1 (.node 13883139 1 .leaf .leaf) (.node 13883147 1 .leaf .leaf)) (.node 13883159 1 (.node 13883155 1 .leaf .leaf) .leaf))) (.node 13883247 1 (.node 13883179 1 (.node 13883171 1 (.node 13883167 1 .leaf .leaf) (.node 13883175 1 .leaf .leaf)) (.node 13883243 4 (.node 13883183 1 .leaf .leaf) .leaf)) (.node 13883263 1 (.node 13883255 1 (.node 13883251 1 .leaf .leaf) (.node 13883259 1 .leaf .leaf)) (.node 13883271 1 (.node 13883267 1 .leaf .leaf) .leaf))))) (.node 13885819 1 (.node 13884251 1 (.node 13883467 1 (.node 13883291 1 (.node 13883283 1 (.node 13883279 1 .leaf .leaf) (.node 13883287 1 .leaf .leaf)) (.node 13883355 2 (.node 13883295 1 .leaf .leaf) .leaf)) (.node 13883915 1 (.node 13883691 1 (.node 13883579 1 .leaf .leaf) (.node 13883803 1 .leaf .leaf)) (.node 13884139 1 (.node 13884027 1 .leaf .leaf) .leaf))) (.node 13885035 1 (.node 13884699 1 (.node 13884475 1 (.node 13884363 1 .leaf .leaf) (.node 13884587 1 .leaf .leaf)) (.node 13884923 1 (.node 13884811 1 .leaf .leaf) .leaf)) (.node 13885483 1 (.node 13885259 1 (.node 13885147 1 .leaf .leaf) (.node 13885371 1 .leaf .leaf)) (.node 13885707 1 (.node 13885595 1 .leaf .leaf) .leaf)))) (.node 13952123 1 (.node 13908331 1 (.node 13889403 1 (.node 13886043 1 (.node 13885931 1 .leaf .leaf) (.node 13886155 1 .leaf .leaf)) (.node 13901947 1 (.node 13895787 1 .leaf .leaf) .leaf)) (.node 13933419 1 (.node 13920875 1 (.node 13914491 1 .leaf .leaf) (.node 13927035 1 .leaf .leaf)) (.node 13945963 1 (.node 13939579 1 .leaf .leaf) .leaf))) (.node 13996139 1 (.node 13977211 1 (.node 13964667 1 (.node 13958507 1 .leaf .leaf) (.node 13971051 1 .leaf .leaf)) (.node 13989755 1 (.node 13983595 1 .leaf .leaf) .leaf)) (.node 14014843 1 (.node 14008683 1 (.node 14002299 1 .leaf .leaf) .leaf) (.node 14027387 1 (.node 14021227 1 .leaf .leaf) .leaf))))))))
private def btW5Tree_R_L_L_R : RankBst := (.node 14930567 1 (.node 14579323 2 (.node 14231115 1 (.node 14228247 1 (.node 14228135 1 (.node 14228107 1 (.node 14228095 2 (.node 14046315 1 (.node 14039931 1 .leaf .leaf) (.node 14228091 4 .leaf .leaf)) (.node 14228103 1 (.node 14228099 1 .leaf .leaf) .leaf)) (.node 14228123 1 (.node 14228115 1 (.node 14228111 1 .leaf .leaf) (.node 14228119 1 .leaf .leaf)) (.node 14228131 1 (.node 14228127 1 .leaf .leaf) .leaf))) (.node 14228219 1 (.node 14228207 1 (.node 14228143 1 (.node 14228139 1 .leaf .leaf) (.node 14228203 1 .leaf .leaf)) (.node 14228215 1 (.node 14228211 1 .leaf .leaf) .leaf)) (.node 14228235 1 (.node 14228227 1 (.node 14228223 1 .leaf .leaf) (.node 14228231 1 .leaf .leaf)) (.node 14228243 1 (.node 14228239 1 .leaf .leaf) .leaf)))) (.node 14229547 1 (.node 14228763 1 (.node 14228427 1 (.node 14228255 1 (.node 14228251 1 .leaf .leaf) (.node 14228315 1 .leaf .leaf)) (.node 14228651 1 (.node 14228539 1 .leaf .leaf) .leaf)) (.node 14229211 1 (.node 14228987 1 (.node 14228875 1 .leaf .leaf) (.node 14229099 1 .leaf .leaf)) (.node 14229435 1 (.node 14229323 1 .leaf .leaf) .leaf))) (.node 14230331 1 (.node 14229995 1 (.node 14229771 1 (.node 14229659 1 .leaf .leaf) (.node 14229883 1 .leaf .leaf)) (.node 14230219 1 (.node 14230107 1 .leaf .leaf) .leaf)) (.node 14230779 1 (.node 14230555 1 (.node 14230443 1 .leaf .leaf) (.node 14230667 1 .leaf .leaf)) (.node 14231003 1 (.node 14230891 1 .leaf .leaf) .leaf))))) (.node 14237387 1 (.node 14235819 1 (.node 14235035 2 (.node 14234699 1 (.node 14234475 2 (.node 14234363 5 .leaf .leaf) (.node 14234587 2 .leaf .leaf)) (.node 14234923 1 (.node 14234811 2 .leaf .leaf) .leaf)) (.node 14235483 2 (.node 14235259 2 (.node 14235147 1 .leaf .leaf) (.node 14235371 1 .leaf .leaf)) (.node 14235707 2 (.node 14235595 1 .leaf .leaf) .leaf))) (.node 14236603 2 (.node 14236267 1 (.node 14236043 1 (.node 14235931 2 .leaf .leaf) (.node 14236155 2 .leaf .leaf)) (.node 14236491 1 (.node 14236379 2 .leaf .leaf) .leaf)) (.node 14237051 2 (.node 14236827 2 (.node 14236715 1 .leaf .leaf) (.node 14236939 1 .leaf .leaf)) (.node 14237275 2 (.node 14237163 1 .leaf .leaf) .leaf)))) (.node 14322283 1 (.node 14278267 1 (.node 14259563 1 (.node 14247019 1 (.node 14240635 1 .leaf .leaf) (.node 14253179 1 .leaf .leaf)) (.node 14272107 1 (.node 14265723 1 .leaf .leaf) .leaf)) (.node 14303355 1 (.node 14290811 1 (.node 14284651 1 .leaf .leaf) (.node 14297195 1 .leaf .leaf)) (.node 14315899 1 (.node 14309739 1 .leaf .leaf) .leaf))) (.node 14366075 1 (.node 14347371 1 (.node 14334827 1 (.node 14328443 1 .leaf .leaf) (.node 14340987 1 .leaf .leaf)) (.node 14359915 1 (.node 14353531 1 .leaf .leaf) .leaf)) (.node 14385003 1 (.node 14378619 1 (.node 14372459 1 .leaf .leaf) .leaf) (.node 14397547 1 (.node 14391163 1 .leaf .leaf) .leaf)))))) (.node 14585819 2 (.node 14585595 2 (.node 14580891 2 (.node 14580107 1 (.node 14579771 2 (.node 14579547 2 (.node 14579435 3 .leaf .leaf) (.node 14579659 1 .leaf .leaf)) (.node 14579995 2 (.node 14579883 1 .leaf .leaf) .leaf)) (.node 14580555 1 (.node 14580331 1 (.node 14580219 2 .leaf .leaf) (.node 14580443 2 .leaf .leaf)) (.node 14580779 1 (.node 14580667 2 .leaf .leaf) .leaf))) (.node 14581675 1 (.node 14581339 2 (.node 14581115 2 (.node 14581003 1 .leaf .leaf) (.node 14581227 1 .leaf .leaf)) (.node 14581563 2 (.node 14581451 1 .leaf .leaf) .leaf)) (.node 14582123 1 (.node 14581899 1 (.node 14581787 2 .leaf .leaf) (.node 14582011 2 .leaf .leaf)) (.node 14582347 1 (.node 14582235 2 .leaf .leaf) .leaf)))) (.node 14585707 4 (.node 14585623 1 (.node 14585611 1 (.node 14585603 1 (.node 14585599 1 .leaf .leaf) (.node 14585607 1 .leaf .leaf)) (.node 14585619 1 (.node 14585615 1 .leaf .leaf) .leaf)) (.node 14585639 1 (.node 14585631 1 (.node 14585627 1 .leaf .leaf) (.node 14585635 1 .leaf .leaf)) (.node 14585647 1 (.node 14585643 1 .leaf .leaf) .leaf))) (.node 14585735 1 (.node 14585723 1 (.node 14585715 1 (.node 14585711 1 .leaf .leaf) (.node 14585719 1 .leaf .leaf)) (.node 14585731 1 (.node 14585727 1 .leaf .leaf) .leaf)) (.node 14585751 1 (.node 14585743 1 (.node 14585739 1 .leaf .leaf) (.node 14585747 1 .leaf .leaf)) (.node 14585759 1 (.node 14585755 1 .leaf .leaf) .leaf))))) (.node 14604411 1 (.node 14587387 1 (.node 14586603 1 (.node 14586267 1 (.node 14586043 1 (.node 14585931 1 .leaf .leaf) (.node 14586155 1 .leaf .leaf)) (.node 14586491 1 (.node 14586379 1 .leaf .leaf) .leaf)) (.node 14587051 1 (.node 14586827 1 (.node 14586715 1 .leaf .leaf) (.node 14586939 1 .leaf .leaf)) (.node 14587275 1 (.node 14587163 1 .leaf .leaf) .leaf))) (.node 14588171 1 (.node 14587835 1 (.node 14587611 1 (.node 14587499 1 .leaf .leaf) (.node 14587723 1 .leaf .leaf)) (.node 14588059 1 (.node 14587947 1 .leaf .leaf) .leaf)) (.node 14588619 1 (.node 14588395 1 (.node 14588283 1 .leaf .leaf) (.node 14588507 1 .leaf .leaf)) (.node 14598251 1 (.node 14591867 1 .leaf .leaf) .leaf)))) (.node 14692219 1 (.node 14648427 1 (.node 14629499 1 (.node 14616955 1 (.node 14610795 1 .leaf .leaf) (.node 14623339 1 .leaf .leaf)) (.node 14642043 1 (.node 14635883 1 .leaf .leaf) .leaf)) (.node 14673515 1 (.node 14660971 1 (.node 14654587 1 .leaf .leaf) (.node 14667131 1 .leaf .leaf)) (.node 14686059 1 (.node 14679675 1 .leaf .leaf) .leaf))) (.node 14736235 1 (.node 14717307 1 (.node 14704763 1 (.node 14698603 1 .leaf .leaf) (.node 14711147 1 .leaf .leaf)) (.node 14729851 1 (.node 14723691 1 .leaf .leaf) .leaf)) (.node 14930555 4 (.node 14748779 1 (.node 14742395 1 .leaf .leaf) .leaf) (.node 14930563 1 (.node 14930559 2 .leaf .leaf) .leaf))))))) (.node 15282459 2 (.node 14937387 1 (.node 14931115 1 (.node 14930679 1 (.node 14930595 1 (.node 14930583 1 (.node 14930575 1 (.node 14930571 1 .leaf .leaf) (.node 14930579 1 .leaf .leaf)) (.node 14930591 1 (.node 14930587 1 .leaf .leaf) .leaf)) (.node 14930667 1 (.node 14930603 1 (.node 14930599 1 .leaf .leaf) (.node 14930607 1 .leaf .leaf)) (.node 14930675 1 (.node 14930671 1 .leaf .leaf) .leaf))) (.node 14930707 1 (.node 14930695 1 (.node 14930687 1 (.node 14930683 1 .leaf .leaf) (.node 14930691 1 .leaf .leaf)) (.node 14930703 1 (.node 14930699 1 .leaf .leaf) .leaf)) (.node 14930779 1 (.node 14930715 1 (.node 14930711 1 .leaf .leaf) (.node 14930719 1 .leaf .leaf)) (.node 14931003 1 (.node 14930891 1 .leaf .leaf) .leaf)))) (.node 14932683 1 (.node 14931899 1 (.node 14931563 1 (.node 14931339 1 (.node 14931227 1 .leaf .leaf) (.node 14931451 1 .leaf .leaf)) (.node 14931787 1 (.node 14931675 1 .leaf .leaf) .leaf)) (.node 14932347 1 (.node 14932123 1 (.node 14932011 1 .leaf .leaf) (.node 14932235 1 .leaf .leaf)) (.node 14932571 1 (.node 14932459 1 .leaf .leaf) .leaf))) (.node 14933467 1 (.node 14933131 1 (.node 14932907 1 (.node 14932795 1 .leaf .leaf) (.node 14933019 1 .leaf .leaf)) (.node 14933355 1 (.node 14933243 1 .leaf .leaf) .leaf)) (.node 14937051 2 (.node 14936827 5 (.node 14933579 1 .leaf .leaf) (.node 14936939 2 .leaf .leaf)) (.node 14937275 2 (.node 14937163 1 .leaf .leaf) .leaf))))) (.node 14974571 1 (.node 14938955 1 (.node 14938171 2 (.node 14937835 1 (.node 14937611 1 (.node 14937499 2 .leaf .leaf) (.node 14937723 2 .leaf .leaf)) (.node 14938059 1 (.node 14937947 2 .leaf .leaf) .leaf)) (.node 14938619 2 (.node 14938395 2 (.node 14938283 1 .leaf .leaf) (.node 14938507 1 .leaf .leaf)) (.node 14938843 2 (.node 14938731 1 .leaf .leaf) .leaf))) (.node 14939739 2 (.node 14939403 1 (.node 14939179 1 (.node 14939067 2 .leaf .leaf) (.node 14939291 2 .leaf .leaf)) (.node 14939627 1 (.node 14939515 2 .leaf .leaf) .leaf)) (.node 14955643 1 (.node 14943099 1 (.node 14939851 1 .leaf .leaf) (.node 14949483 1 .leaf .leaf)) (.node 14968187 1 (.node 14962027 1 .leaf .leaf) .leaf)))) (.node 15062379 1 (.node 15018363 1 (.node 14999659 1 (.node 14987115 1 (.node 14980731 1 .leaf .leaf) (.node 14993275 1 .leaf .leaf)) (.node 15012203 1 (.node 15005819 1 .leaf .leaf) .leaf)) (.node 15043451 1 (.node 15030907 1 (.node 15024747 1 .leaf .leaf) (.node 15037291 1 .leaf .leaf)) (.node 15055995 1 (.node 15049835 1 .leaf .leaf) .leaf))) (.node 15281787 2 (.node 15087467 1 (.node 15074923 1 (.node 15068539 1 .leaf .leaf) (.node 15081083 1 .leaf .leaf)) (.node 15100011 1 (.node 15093627 1 .leaf .leaf) .leaf)) (.node 15282123 1 (.node 15282011 2 (.node 15281899 3 .leaf .leaf) .leaf) (.node 15282347 1 (.node 15282235 2 .leaf .leaf) .leaf)))))) (.node 15288955 1 (.node 15288083 1 (.node 15284027 2 (.node 15283243 1 (.node 15282907 2 (.node 15282683 2 (.node 15282571 1 .leaf .leaf) (.node 15282795 1 .leaf .leaf)) (.node 15283131 2 (.node 15283019 1 .leaf .leaf) .leaf)) (.node 15283691 1 (.node 15283467 1 (.node 15283355 2 .leaf .leaf) (.node 15283579 2 .leaf .leaf)) (.node 15283915 1 (.node 15283803 2 .leaf .leaf) .leaf))) (.node 15284811 1 (.node 15284475 2 (.node 15284251 2 (.node 15284139 1 .leaf .leaf) (.node 15284363 1 .leaf .leaf)) (.node 15284699 2 (.node 15284587 1 .leaf .leaf) .leaf)) (.node 15288071 1 (.node 15288063 1 (.node 15288059 2 .leaf .leaf) (.node 15288067 1 .leaf .leaf)) (.node 15288079 1 (.node 15288075 1 .leaf .leaf) .leaf)))) (.node 15288195 1 (.node 15288111 1 (.node 15288099 1 (.node 15288091 1 (.node 15288087 1 .leaf .leaf) (.node 15288095 1 .leaf .leaf)) (.node 15288107 1 (.node 15288103 1 .leaf .leaf) .leaf)) (.node 15288183 1 (.node 15288175 1 (.node 15288171 4 .leaf .leaf) (.node 15288179 1 .leaf .leaf)) (.node 15288191 1 (.node 15288187 1 .leaf .leaf) .leaf))) (.node 15288223 1 (.node 15288211 1 (.node 15288203 1 (.node 15288199 1 .leaf .leaf) (.node 15288207 1 .leaf .leaf)) (.node 15288219 1 (.node 15288215 1 .leaf .leaf) .leaf)) (.node 15288619 1 (.node 15288395 1 (.node 15288283 2 .leaf .leaf) (.node 15288507 1 .leaf .leaf)) (.node 15288843 1 (.node 15288731 1 .leaf .leaf) .leaf))))) (.node 15344507 1 (.node 15290523 1 (.node 15289739 1 (.node 15289403 1 (.node 15289179 1 (.node 15289067 1 .leaf .leaf) (.node 15289291 1 .leaf .leaf)) (.node 15289627 1 (.node 15289515 1 .leaf .leaf) .leaf)) (.node 15290187 1 (.node 15289963 1 (.node 15289851 1 .leaf .leaf) (.node 15290075 1 .leaf .leaf)) (.node 15290411 1 (.node 15290299 1 .leaf .leaf) .leaf))) (.node 15300715 1 (.node 15290971 1 (.node 15290747 1 (.node 15290635 1 .leaf .leaf) (.node 15290859 1 .leaf .leaf)) (.node 15294331 1 (.node 15291083 1 .leaf .leaf) .leaf)) (.node 15325803 1 (.node 15313259 1 (.node 15306875 1 .leaf .leaf) (.node 15319419 1 .leaf .leaf)) (.node 15338347 1 (.node 15331963 1 .leaf .leaf) .leaf)))) (.node 15432315 1 (.node 15388523 1 (.node 15369595 1 (.node 15357051 1 (.node 15350891 1 .leaf .leaf) (.node 15363435 1 .leaf .leaf)) (.node 15382139 1 (.node 15375979 1 .leaf .leaf) .leaf)) (.node 15413611 1 (.node 15401067 1 (.node 15394683 1 .leaf .leaf) (.node 15407227 1 .leaf .leaf)) (.node 15426155 1 (.node 15419771 1 .leaf .leaf) .leaf))) (.node 15633031 1 (.node 15633019 4 (.node 15444859 1 (.node 15438699 1 .leaf .leaf) (.node 15451243 1 .leaf .leaf)) (.node 15633027 1 (.node 15633023 2 .leaf .leaf) .leaf)) (.node 15633043 1 (.node 15633039 1 (.node 15633035 1 .leaf .leaf) .leaf) (.node 15633051 1 (.node 15633047 1 .leaf .leaf) .leaf))))))))
private def btW5Tree_R_L_R_L : RankBst := (.node 16335599 1 (.node 15985595 2 (.node 15640523 1 (.node 15634251 1 (.node 15633167 1 (.node 15633139 1 (.node 15633071 1 (.node 15633063 1 (.node 15633059 1 .leaf .leaf) (.node 15633067 1 .leaf .leaf)) (.node 15633135 1 (.node 15633131 1 .leaf .leaf) .leaf)) (.node 15633155 1 (.node 15633147 1 (.node 15633143 1 .leaf .leaf) (.node 15633151 1 .leaf .leaf)) (.node 15633163 1 (.node 15633159 1 .leaf .leaf) .leaf))) (.node 15633467 1 (.node 15633183 1 (.node 15633175 1 (.node 15633171 1 .leaf .leaf) (.node 15633179 1 .leaf .leaf)) (.node 15633355 1 (.node 15633243 1 .leaf .leaf) .leaf)) (.node 15633915 1 (.node 15633691 1 (.node 15633579 1 .leaf .leaf) (.node 15633803 1 .leaf .leaf)) (.node 15634139 1 (.node 15634027 1 .leaf .leaf) .leaf)))) (.node 15635819 1 (.node 15635035 1 (.node 15634699 1 (.node 15634475 1 (.node 15634363 1 .leaf .leaf) (.node 15634587 1 .leaf .leaf)) (.node 15634923 1 (.node 15634811 1 .leaf .leaf) .leaf)) (.node 15635483 1 (.node 15635259 1 (.node 15635147 1 .leaf .leaf) (.node 15635371 1 .leaf .leaf)) (.node 15635707 1 (.node 15635595 1 .leaf .leaf) .leaf))) (.node 15639739 2 (.node 15639403 2 (.node 15636043 1 (.node 15635931 1 .leaf .leaf) (.node 15639291 5 .leaf .leaf)) (.node 15639627 1 (.node 15639515 2 .leaf .leaf) .leaf)) (.node 15640187 2 (.node 15639963 2 (.node 15639851 1 .leaf .leaf) (.node 15640075 1 .leaf .leaf)) (.node 15640411 2 (.node 15640299 1 .leaf .leaf) .leaf))))) (.node 15714667 1 (.node 15642091 1 (.node 15641307 2 (.node 15640971 1 (.node 15640747 1 (.node 15640635 2 .leaf .leaf) (.node 15640859 2 .leaf .leaf)) (.node 15641195 1 (.node 15641083 2 .leaf .leaf) .leaf)) (.node 15641755 2 (.node 15641531 2 (.node 15641419 1 .leaf .leaf) (.node 15641643 1 .leaf .leaf)) (.node 15641979 2 (.node 15641867 1 .leaf .leaf) .leaf))) (.node 15670651 1 (.node 15651947 1 (.node 15642315 1 (.node 15642203 2 .leaf .leaf) (.node 15645563 1 .leaf .leaf)) (.node 15664491 1 (.node 15658107 1 .leaf .leaf) .leaf)) (.node 15695739 1 (.node 15683195 1 (.node 15677035 1 .leaf .leaf) (.node 15689579 1 .leaf .leaf)) (.node 15708283 1 (.node 15702123 1 .leaf .leaf) .leaf)))) (.node 15802475 1 (.node 15758459 1 (.node 15739755 1 (.node 15727211 1 (.node 15720827 1 .leaf .leaf) (.node 15733371 1 .leaf .leaf)) (.node 15752299 1 (.node 15745915 1 .leaf .leaf) .leaf)) (.node 15783547 1 (.node 15771003 1 (.node 15764843 1 .leaf .leaf) (.node 15777387 1 .leaf .leaf)) (.node 15796091 1 (.node 15789931 1 .leaf .leaf) .leaf))) (.node 15984923 2 (.node 15984587 1 (.node 15984363 3 (.node 15984251 2 .leaf .leaf) (.node 15984475 2 .leaf .leaf)) (.node 15984811 1 (.node 15984699 2 .leaf .leaf) .leaf)) (.node 15985259 1 (.node 15985147 2 (.node 15985035 1 .leaf .leaf) .leaf) (.node 15985483 1 (.node 15985371 2 .leaf .leaf) .leaf)))))) (.node 15992091 1 (.node 15990571 1 (.node 15987163 2 (.node 15986379 1 (.node 15986043 2 (.node 15985819 2 (.node 15985707 1 .leaf .leaf) (.node 15985931 1 .leaf .leaf)) (.node 15986267 2 (.node 15986155 1 .leaf .leaf) .leaf)) (.node 15986827 1 (.node 15986603 1 (.node 15986491 2 .leaf .leaf) (.node 15986715 2 .leaf .leaf)) (.node 15987051 1 (.node 15986939 2 .leaf .leaf) .leaf))) (.node 15990543 1 (.node 15990531 1 (.node 15990523 2 (.node 15987275 1 .leaf .leaf) (.node 15990527 1 .leaf .leaf)) (.node 15990539 1 (.node 15990535 1 .leaf .leaf) .leaf)) (.node 15990559 1 (.node 15990551 1 (.node 15990547 1 .leaf .leaf) (.node 15990555 1 .leaf .leaf)) (.node 15990567 1 (.node 15990563 1 .leaf .leaf) .leaf)))) (.node 15990683 1 (.node 15990655 1 (.node 15990643 1 (.node 15990635 4 (.node 15990575 1 .leaf .leaf) (.node 15990639 1 .leaf .leaf)) (.node 15990651 1 (.node 15990647 1 .leaf .leaf) .leaf)) (.node 15990671 1 (.node 15990663 1 (.node 15990659 1 .leaf .leaf) (.node 15990667 1 .leaf .leaf)) (.node 15990679 1 (.node 15990675 1 .leaf .leaf) .leaf))) (.node 15991307 1 (.node 15990971 1 (.node 15990747 2 (.node 15990687 1 .leaf .leaf) (.node 15990859 1 .leaf .leaf)) (.node 15991195 1 (.node 15991083 1 .leaf .leaf) .leaf)) (.node 15991755 1 (.node 15991531 1 (.node 15991419 1 .leaf .leaf) (.node 15991643 1 .leaf .leaf)) (.node 15991979 1 (.node 15991867 1 .leaf .leaf) .leaf))))) (.node 16084603 1 (.node 15996795 1 (.node 15992875 1 (.node 15992539 1 (.node 15992315 1 (.node 15992203 1 .leaf .leaf) (.node 15992427 1 .leaf .leaf)) (.node 15992763 1 (.node 15992651 1 .leaf .leaf) .leaf)) (.node 15993323 1 (.node 15993099 1 (.node 15992987 1 .leaf .leaf) (.node 15993211 1 .leaf .leaf)) (.node 15993547 1 (.node 15993435 1 .leaf .leaf) .leaf))) (.node 16040811 1 (.node 16021883 1 (.node 16009339 1 (.node 16003179 1 .leaf .leaf) (.node 16015723 1 .leaf .leaf)) (.node 16034427 1 (.node 16028267 1 .leaf .leaf) .leaf)) (.node 16065899 1 (.node 16053355 1 (.node 16046971 1 .leaf .leaf) (.node 16059515 1 .leaf .leaf)) (.node 16078443 1 (.node 16072059 1 .leaf .leaf) .leaf)))) (.node 16335491 1 (.node 16128619 1 (.node 16109691 1 (.node 16097147 1 (.node 16090987 1 .leaf .leaf) (.node 16103531 1 .leaf .leaf)) (.node 16122235 1 (.node 16116075 1 .leaf .leaf) .leaf)) (.node 16153707 1 (.node 16141163 1 (.node 16134779 1 .leaf .leaf) (.node 16147323 1 .leaf .leaf)) (.node 16335487 2 (.node 16335483 4 .leaf .leaf) .leaf))) (.node 16335519 1 (.node 16335507 1 (.node 16335499 1 (.node 16335495 1 .leaf .leaf) (.node 16335503 1 .leaf .leaf)) (.node 16335515 1 (.node 16335511 1 .leaf .leaf) .leaf)) (.node 16335531 1 (.node 16335527 1 (.node 16335523 1 .leaf .leaf) .leaf) (.node 16335595 1 (.node 16335535 1 .leaf .leaf) .leaf))))))) (.node 16688731 2 (.node 16343659 1 (.node 16337387 1 (.node 16335819 1 (.node 16335627 1 (.node 16335615 1 (.node 16335607 1 (.node 16335603 1 .leaf .leaf) (.node 16335611 1 .leaf .leaf)) (.node 16335623 1 (.node 16335619 1 .leaf .leaf) .leaf)) (.node 16335643 1 (.node 16335635 1 (.node 16335631 1 .leaf .leaf) (.node 16335639 1 .leaf .leaf)) (.node 16335707 1 (.node 16335647 1 .leaf .leaf) .leaf))) (.node 16336603 1 (.node 16336267 1 (.node 16336043 1 (.node 16335931 1 .leaf .leaf) (.node 16336155 1 .leaf .leaf)) (.node 16336491 1 (.node 16336379 1 .leaf .leaf) .leaf)) (.node 16337051 1 (.node 16336827 1 (.node 16336715 1 .leaf .leaf) (.node 16336939 1 .leaf .leaf)) (.node 16337275 1 (.node 16337163 1 .leaf .leaf) .leaf)))) (.node 16342091 1 (.node 16338171 1 (.node 16337835 1 (.node 16337611 1 (.node 16337499 1 .leaf .leaf) (.node 16337723 1 .leaf .leaf)) (.node 16338059 1 (.node 16337947 1 .leaf .leaf) .leaf)) (.node 16341755 5 (.node 16338395 1 (.node 16338283 1 .leaf .leaf) (.node 16338507 1 .leaf .leaf)) (.node 16341979 2 (.node 16341867 2 .leaf .leaf) .leaf))) (.node 16342875 2 (.node 16342539 1 (.node 16342315 1 (.node 16342203 2 .leaf .leaf) (.node 16342427 2 .leaf .leaf)) (.node 16342763 1 (.node 16342651 2 .leaf .leaf) .leaf)) (.node 16343323 2 (.node 16343099 2 (.node 16342987 1 .leaf .leaf) (.node 16343211 1 .leaf .leaf)) (.node 16343547 2 (.node 16343435 1 .leaf .leaf) .leaf))))) (.node 16454763 1 (.node 16366955 1 (.node 16344443 2 (.node 16344107 1 (.node 16343883 1 (.node 16343771 2 .leaf .leaf) (.node 16343995 2 .leaf .leaf)) (.node 16344331 1 (.node 16344219 2 .leaf .leaf) .leaf)) (.node 16348027 1 (.node 16344667 2 (.node 16344555 1 .leaf .leaf) (.node 16344779 1 .leaf .leaf)) (.node 16360571 1 (.node 16354411 1 .leaf .leaf) .leaf))) (.node 16410747 1 (.node 16392043 1 (.node 16379499 1 (.node 16373115 1 .leaf .leaf) (.node 16385659 1 .leaf .leaf)) (.node 16404587 1 (.node 16398203 1 .leaf .leaf) .leaf)) (.node 16435835 1 (.node 16423291 1 (.node 16417131 1 .leaf .leaf) (.node 16429675 1 .leaf .leaf)) (.node 16448379 1 (.node 16442219 1 .leaf .leaf) .leaf)))) (.node 16687275 1 (.node 16498555 1 (.node 16479851 1 (.node 16467307 1 (.node 16460923 1 .leaf .leaf) (.node 16473467 1 .leaf .leaf)) (.node 16492395 1 (.node 16486011 1 .leaf .leaf) .leaf)) (.node 16686939 2 (.node 16686715 2 (.node 16504939 1 .leaf .leaf) (.node 16686827 3 .leaf .leaf)) (.node 16687163 2 (.node 16687051 1 .leaf .leaf) .leaf))) (.node 16688059 2 (.node 16687723 1 (.node 16687499 1 (.node 16687387 2 .leaf .leaf) (.node 16687611 2 .leaf .leaf)) (.node 16687947 1 (.node 16687835 2 .leaf .leaf) .leaf)) (.node 16688395 1 (.node 16688283 2 (.node 16688171 1 .leaf .leaf) .leaf) (.node 16688619 1 (.node 16688507 2 .leaf .leaf) .leaf)))))) (.node 16695227 1 (.node 16693115 1 (.node 16693003 1 (.node 16689515 1 (.node 16689179 2 (.node 16688955 2 (.node 16688843 1 .leaf .leaf) (.node 16689067 1 .leaf .leaf)) (.node 16689403 2 (.node 16689291 1 .leaf .leaf) .leaf)) (.node 16692991 1 (.node 16689739 1 (.node 16689627 2 .leaf .leaf) (.node 16692987 2 .leaf .leaf)) (.node 16692999 1 (.node 16692995 1 .leaf .leaf) .leaf))) (.node 16693031 1 (.node 16693019 1 (.node 16693011 1 (.node 16693007 1 .leaf .leaf) (.node 16693015 1 .leaf .leaf)) (.node 16693027 1 (.node 16693023 1 .leaf .leaf) .leaf)) (.node 16693103 1 (.node 16693039 1 (.node 16693035 1 .leaf .leaf) (.node 16693099 4 .leaf .leaf)) (.node 16693111 1 (.node 16693107 1 .leaf .leaf) .leaf)))) (.node 16693659 1 (.node 16693143 1 (.node 16693131 1 (.node 16693123 1 (.node 16693119 1 .leaf .leaf) (.node 16693127 1 .leaf .leaf)) (.node 16693139 1 (.node 16693135 1 .leaf .leaf) .leaf)) (.node 16693323 1 (.node 16693151 1 (.node 16693147 1 .leaf .leaf) (.node 16693211 2 .leaf .leaf)) (.node 16693547 1 (.node 16693435 1 .leaf .leaf) .leaf))) (.node 16694443 1 (.node 16694107 1 (.node 16693883 1 (.node 16693771 1 .leaf .leaf) (.node 16693995 1 .leaf .leaf)) (.node 16694331 1 (.node 16694219 1 .leaf .leaf) .leaf)) (.node 16694891 1 (.node 16694667 1 (.node 16694555 1 .leaf .leaf) (.node 16694779 1 .leaf .leaf)) (.node 16695115 1 (.node 16695003 1 .leaf .leaf) .leaf))))) (.node 16824699 1 (.node 16736891 1 (.node 16696011 1 (.node 16695675 1 (.node 16695451 1 (.node 16695339 1 .leaf .leaf) (.node 16695563 1 .leaf .leaf)) (.node 16695899 1 (.node 16695787 1 .leaf .leaf) .leaf)) (.node 16718187 1 (.node 16705643 1 (.node 16699259 1 .leaf .leaf) (.node 16711803 1 .leaf .leaf)) (.node 16730731 1 (.node 16724347 1 .leaf .leaf) .leaf))) (.node 16780907 1 (.node 16761979 1 (.node 16749435 1 (.node 16743275 1 .leaf .leaf) (.node 16755819 1 .leaf .leaf)) (.node 16774523 1 (.node 16768363 1 .leaf .leaf) .leaf)) (.node 16805995 1 (.node 16793451 1 (.node 16787067 1 .leaf .leaf) (.node 16799611 1 .leaf .leaf)) (.node 16818539 1 (.node 16812155 1 .leaf .leaf) .leaf)))) (.node 17037979 1 (.node 17037951 2 (.node 16849787 1 (.node 16837243 1 (.node 16831083 1 .leaf .leaf) (.node 16843627 1 .leaf .leaf)) (.node 17037947 4 (.node 16856171 1 .leaf .leaf) .leaf)) (.node 17037967 1 (.node 17037959 1 (.node 17037955 1 .leaf .leaf) (.node 17037963 1 .leaf .leaf)) (.node 17037975 1 (.node 17037971 1 .leaf .leaf) .leaf))) (.node 17038063 1 (.node 17037995 1 (.node 17037987 1 (.node 17037983 1 .leaf .leaf) (.node 17037991 1 .leaf .leaf)) (.node 17038059 1 (.node 17037999 1 .leaf .leaf) .leaf)) (.node 17038075 1 (.node 17038071 1 (.node 17038067 1 .leaf .leaf) .leaf) (.node 17038083 1 (.node 17038079 1 .leaf .leaf) .leaf))))))))
private def btW5Tree_R_L_R_R : RankBst := (.node 17740575 1 (.node 17391867 2 (.node 17046795 1 (.node 17040523 1 (.node 17038955 1 (.node 17038171 1 (.node 17038103 1 (.node 17038095 1 (.node 17038091 1 .leaf .leaf) (.node 17038099 1 .leaf .leaf)) (.node 17038111 1 (.node 17038107 1 .leaf .leaf) .leaf)) (.node 17038619 1 (.node 17038395 1 (.node 17038283 1 .leaf .leaf) (.node 17038507 1 .leaf .leaf)) (.node 17038843 1 (.node 17038731 1 .leaf .leaf) .leaf))) (.node 17039739 1 (.node 17039403 1 (.node 17039179 1 (.node 17039067 1 .leaf .leaf) (.node 17039291 1 .leaf .leaf)) (.node 17039627 1 (.node 17039515 1 .leaf .leaf) .leaf)) (.node 17040187 1 (.node 17039963 1 (.node 17039851 1 .leaf .leaf) (.node 17040075 1 .leaf .leaf)) (.node 17040411 1 (.node 17040299 1 .leaf .leaf) .leaf)))) (.node 17045227 1 (.node 17044443 2 (.node 17040971 1 (.node 17040747 1 (.node 17040635 1 .leaf .leaf) (.node 17040859 1 .leaf .leaf)) (.node 17044331 2 (.node 17044219 5 .leaf .leaf) .leaf)) (.node 17044891 2 (.node 17044667 2 (.node 17044555 1 .leaf .leaf) (.node 17044779 1 .leaf .leaf)) (.node 17045115 2 (.node 17045003 1 .leaf .leaf) .leaf))) (.node 17046011 2 (.node 17045675 1 (.node 17045451 1 (.node 17045339 2 .leaf .leaf) (.node 17045563 2 .leaf .leaf)) (.node 17045899 1 (.node 17045787 2 .leaf .leaf) .leaf)) (.node 17046459 2 (.node 17046235 2 (.node 17046123 1 .leaf .leaf) (.node 17046347 1 .leaf .leaf)) (.node 17046683 2 (.node 17046571 1 .leaf .leaf) .leaf))))) (.node 17194859 1 (.node 17107051 1 (.node 17063035 1 (.node 17047243 1 (.node 17047019 1 (.node 17046907 2 .leaf .leaf) (.node 17047131 2 .leaf .leaf)) (.node 17056875 1 (.node 17050491 1 .leaf .leaf) .leaf)) (.node 17088123 1 (.node 17075579 1 (.node 17069419 1 .leaf .leaf) (.node 17081963 1 .leaf .leaf)) (.node 17100667 1 (.node 17094507 1 .leaf .leaf) .leaf))) (.node 17150843 1 (.node 17132139 1 (.node 17119595 1 (.node 17113211 1 .leaf .leaf) (.node 17125755 1 .leaf .leaf)) (.node 17144683 1 (.node 17138299 1 .leaf .leaf) .leaf)) (.node 17175931 1 (.node 17163387 1 (.node 17157227 1 .leaf .leaf) (.node 17169771 1 .leaf .leaf)) (.node 17188475 1 (.node 17182315 1 .leaf .leaf) .leaf)))) (.node 17390411 1 (.node 17389627 2 (.node 17389291 3 (.node 17207403 1 (.node 17201019 1 .leaf .leaf) (.node 17389179 2 .leaf .leaf)) (.node 17389515 1 (.node 17389403 2 .leaf .leaf) .leaf)) (.node 17390075 2 (.node 17389851 2 (.node 17389739 1 .leaf .leaf) (.node 17389963 1 .leaf .leaf)) (.node 17390299 2 (.node 17390187 1 .leaf .leaf) .leaf))) (.node 17391195 2 (.node 17390859 1 (.node 17390635 1 (.node 17390523 2 .leaf .leaf) (.node 17390747 2 .leaf .leaf)) (.node 17391083 1 (.node 17390971 2 .leaf .leaf) .leaf)) (.node 17391531 1 (.node 17391419 2 (.node 17391307 1 .leaf .leaf) .leaf) (.node 17391755 1 (.node 17391643 2 .leaf .leaf) .leaf)))))) (.node 17398363 1 (.node 17395603 1 (.node 17395491 1 (.node 17395463 1 (.node 17395451 2 (.node 17392091 2 (.node 17391979 1 .leaf .leaf) (.node 17392203 1 .leaf .leaf)) (.node 17395459 1 (.node 17395455 1 .leaf .leaf) .leaf)) (.node 17395479 1 (.node 17395471 1 (.node 17395467 1 .leaf .leaf) (.node 17395475 1 .leaf .leaf)) (.node 17395487 1 (.node 17395483 1 .leaf .leaf) .leaf))) (.node 17395575 1 (.node 17395563 4 (.node 17395499 1 (.node 17395495 1 .leaf .leaf) (.node 17395503 1 .leaf .leaf)) (.node 17395571 1 (.node 17395567 1 .leaf .leaf) .leaf)) (.node 17395591 1 (.node 17395583 1 (.node 17395579 1 .leaf .leaf) (.node 17395587 1 .leaf .leaf)) (.node 17395599 1 (.node 17395595 1 .leaf .leaf) .leaf)))) (.node 17396795 1 (.node 17396011 1 (.node 17395675 2 (.node 17395611 1 (.node 17395607 1 .leaf .leaf) (.node 17395615 1 .leaf .leaf)) (.node 17395899 1 (.node 17395787 1 .leaf .leaf) .leaf)) (.node 17396459 1 (.node 17396235 1 (.node 17396123 1 .leaf .leaf) (.node 17396347 1 .leaf .leaf)) (.node 17396683 1 (.node 17396571 1 .leaf .leaf) .leaf))) (.node 17397579 1 (.node 17397243 1 (.node 17397019 1 (.node 17396907 1 .leaf .leaf) (.node 17397131 1 .leaf .leaf)) (.node 17397467 1 (.node 17397355 1 .leaf .leaf) .leaf)) (.node 17398027 1 (.node 17397803 1 (.node 17397691 1 .leaf .leaf) (.node 17397915 1 .leaf .leaf)) (.node 17398251 1 (.node 17398139 1 .leaf .leaf) .leaf))))) (.node 17740411 4 (.node 17476987 1 (.node 17433195 1 (.node 17414267 1 (.node 17401723 1 (.node 17398475 1 .leaf .leaf) (.node 17408107 1 .leaf .leaf)) (.node 17426811 1 (.node 17420651 1 .leaf .leaf) .leaf)) (.node 17458283 1 (.node 17445739 1 (.node 17439355 1 .leaf .leaf) (.node 17451899 1 .leaf .leaf)) (.node 17470827 1 (.node 17464443 1 .leaf .leaf) .leaf))) (.node 17521003 1 (.node 17502075 1 (.node 17489531 1 (.node 17483371 1 .leaf .leaf) (.node 17495915 1 .leaf .leaf)) (.node 17514619 1 (.node 17508459 1 .leaf .leaf) .leaf)) (.node 17546091 1 (.node 17533547 1 (.node 17527163 1 .leaf .leaf) (.node 17539707 1 .leaf .leaf)) (.node 17558635 1 (.node 17552251 1 .leaf .leaf) .leaf)))) (.node 17740523 1 (.node 17740439 1 (.node 17740427 1 (.node 17740419 1 (.node 17740415 2 .leaf .leaf) (.node 17740423 1 .leaf .leaf)) (.node 17740435 1 (.node 17740431 1 .leaf .leaf) .leaf)) (.node 17740455 1 (.node 17740447 1 (.node 17740443 1 .leaf .leaf) (.node 17740451 1 .leaf .leaf)) (.node 17740463 1 (.node 17740459 1 .leaf .leaf) .leaf))) (.node 17740551 1 (.node 17740539 1 (.node 17740531 1 (.node 17740527 1 .leaf .leaf) (.node 17740535 1 .leaf .leaf)) (.node 17740547 1 (.node 17740543 1 .leaf .leaf) .leaf)) (.node 17740563 1 (.node 17740559 1 (.node 17740555 1 .leaf .leaf) .leaf) (.node 17740571 1 (.node 17740567 1 .leaf .leaf) .leaf))))))) (.node 18097923 1 (.node 17759339 1 (.node 17746795 2 (.node 17742091 1 (.node 17741307 1 (.node 17740971 1 (.node 17740747 1 (.node 17740635 1 .leaf .leaf) (.node 17740859 1 .leaf .leaf)) (.node 17741195 1 (.node 17741083 1 .leaf .leaf) .leaf)) (.node 17741755 1 (.node 17741531 1 (.node 17741419 1 .leaf .leaf) (.node 17741643 1 .leaf .leaf)) (.node 17741979 1 (.node 17741867 1 .leaf .leaf) .leaf))) (.node 17742875 1 (.node 17742539 1 (.node 17742315 1 (.node 17742203 1 .leaf .leaf) (.node 17742427 1 .leaf .leaf)) (.node 17742763 1 (.node 17742651 1 .leaf .leaf) .leaf)) (.node 17743323 1 (.node 17743099 1 (.node 17742987 1 .leaf .leaf) (.node 17743211 1 .leaf .leaf)) (.node 17746683 5 (.node 17743435 1 .leaf .leaf) .leaf)))) (.node 17748363 1 (.node 17747579 2 (.node 17747243 1 (.node 17747019 1 (.node 17746907 2 .leaf .leaf) (.node 17747131 2 .leaf .leaf)) (.node 17747467 1 (.node 17747355 2 .leaf .leaf) .leaf)) (.node 17748027 2 (.node 17747803 2 (.node 17747691 1 .leaf .leaf) (.node 17747915 1 .leaf .leaf)) (.node 17748251 2 (.node 17748139 1 .leaf .leaf) .leaf))) (.node 17749147 2 (.node 17748811 1 (.node 17748587 1 (.node 17748475 2 .leaf .leaf) (.node 17748699 2 .leaf .leaf)) (.node 17749035 1 (.node 17748923 2 .leaf .leaf) .leaf)) (.node 17749595 2 (.node 17749371 2 (.node 17749259 1 .leaf .leaf) (.node 17749483 1 .leaf .leaf)) (.node 17752955 1 (.node 17749707 1 .leaf .leaf) .leaf))))) (.node 18091979 1 (.node 17847147 1 (.node 17803131 1 (.node 17784427 1 (.node 17771883 1 (.node 17765499 1 .leaf .leaf) (.node 17778043 1 .leaf .leaf)) (.node 17796971 1 (.node 17790587 1 .leaf .leaf) .leaf)) (.node 17828219 1 (.node 17815675 1 (.node 17809515 1 .leaf .leaf) (.node 17822059 1 .leaf .leaf)) (.node 17840763 1 (.node 17834603 1 .leaf .leaf) .leaf))) (.node 17890939 1 (.node 17872235 1 (.node 17859691 1 (.node 17853307 1 .leaf .leaf) (.node 17865851 1 .leaf .leaf)) (.node 17884779 1 (.node 17878395 1 .leaf .leaf) .leaf)) (.node 18091643 2 (.node 17903483 1 (.node 17897323 1 .leaf .leaf) (.node 17909867 1 .leaf .leaf)) (.node 18091867 2 (.node 18091755 3 .leaf .leaf) .leaf)))) (.node 18093547 1 (.node 18092763 2 (.node 18092427 1 (.node 18092203 1 (.node 18092091 2 .leaf .leaf) (.node 18092315 2 .leaf .leaf)) (.node 18092651 1 (.node 18092539 2 .leaf .leaf) .leaf)) (.node 18093211 2 (.node 18092987 2 (.node 18092875 1 .leaf .leaf) (.node 18093099 1 .leaf .leaf)) (.node 18093435 2 (.node 18093323 1 .leaf .leaf) .leaf))) (.node 18094331 2 (.node 18093995 1 (.node 18093771 1 (.node 18093659 2 .leaf .leaf) (.node 18093883 2 .leaf .leaf)) (.node 18094219 1 (.node 18094107 2 .leaf .leaf) .leaf)) (.node 18094667 1 (.node 18094555 2 (.node 18094443 1 .leaf .leaf) .leaf) (.node 18097919 1 (.node 18097915 2 .leaf .leaf) .leaf)))))) (.node 18129275 1 (.node 18098363 1 (.node 18098035 1 (.node 18097951 1 (.node 18097939 1 (.node 18097931 1 (.node 18097927 1 .leaf .leaf) (.node 18097935 1 .leaf .leaf)) (.node 18097947 1 (.node 18097943 1 .leaf .leaf) .leaf)) (.node 18097967 1 (.node 18097959 1 (.node 18097955 1 .leaf .leaf) (.node 18097963 1 .leaf .leaf)) (.node 18098031 1 (.node 18098027 4 .leaf .leaf) .leaf))) (.node 18098063 1 (.node 18098051 1 (.node 18098043 1 (.node 18098039 1 .leaf .leaf) (.node 18098047 1 .leaf .leaf)) (.node 18098059 1 (.node 18098055 1 .leaf .leaf) .leaf)) (.node 18098079 1 (.node 18098071 1 (.node 18098067 1 .leaf .leaf) (.node 18098075 1 .leaf .leaf)) (.node 18098251 1 (.node 18098139 2 .leaf .leaf) .leaf)))) (.node 18099931 1 (.node 18099147 1 (.node 18098811 1 (.node 18098587 1 (.node 18098475 1 .leaf .leaf) (.node 18098699 1 .leaf .leaf)) (.node 18099035 1 (.node 18098923 1 .leaf .leaf) .leaf)) (.node 18099595 1 (.node 18099371 1 (.node 18099259 1 .leaf .leaf) (.node 18099483 1 .leaf .leaf)) (.node 18099819 1 (.node 18099707 1 .leaf .leaf) .leaf))) (.node 18100715 1 (.node 18100379 1 (.node 18100155 1 (.node 18100043 1 .leaf .leaf) (.node 18100267 1 .leaf .leaf)) (.node 18100603 1 (.node 18100491 1 .leaf .leaf) .leaf)) (.node 18110571 1 (.node 18100939 1 (.node 18100827 1 .leaf .leaf) (.node 18104187 1 .leaf .leaf)) (.node 18123115 1 (.node 18116731 1 .leaf .leaf) .leaf))))) (.node 18442899 1 (.node 18217083 1 (.node 18173291 1 (.node 18154363 1 (.node 18141819 1 (.node 18135659 1 .leaf .leaf) (.node 18148203 1 .leaf .leaf)) (.node 18166907 1 (.node 18160747 1 .leaf .leaf) .leaf)) (.node 18198379 1 (.node 18185835 1 (.node 18179451 1 .leaf .leaf) (.node 18191995 1 .leaf .leaf)) (.node 18210923 1 (.node 18204539 1 .leaf .leaf) .leaf))) (.node 18261099 1 (.node 18242171 1 (.node 18229627 1 (.node 18223467 1 .leaf .leaf) (.node 18236011 1 .leaf .leaf)) (.node 18254715 1 (.node 18248555 1 .leaf .leaf) .leaf)) (.node 18442887 1 (.node 18442879 2 (.node 18442875 4 .leaf .leaf) (.node 18442883 1 .leaf .leaf)) (.node 18442895 1 (.node 18442891 1 .leaf .leaf) .leaf)))) (.node 18443011 1 (.node 18442927 1 (.node 18442915 1 (.node 18442907 1 (.node 18442903 1 .leaf .leaf) (.node 18442911 1 .leaf .leaf)) (.node 18442923 1 (.node 18442919 1 .leaf .leaf) .leaf)) (.node 18442999 1 (.node 18442991 1 (.node 18442987 1 .leaf .leaf) (.node 18442995 1 .leaf .leaf)) (.node 18443007 1 (.node 18443003 1 .leaf .leaf) .leaf))) (.node 18443039 1 (.node 18443027 1 (.node 18443019 1 (.node 18443015 1 .leaf .leaf) (.node 18443023 1 .leaf .leaf)) (.node 18443035 1 (.node 18443031 1 .leaf .leaf) .leaf)) (.node 18443323 1 (.node 18443211 1 (.node 18443099 1 .leaf .leaf) .leaf) (.node 18443547 1 (.node 18443435 1 .leaf .leaf) .leaf))))))))
private def btW5Tree_R_L_L : RankBst := (.node 14033771 1 btW5Tree_R_L_L_L btW5Tree_R_L_L_R)
private def btW5Tree_R_L_R : RankBst := (.node 17038087 1 btW5Tree_R_L_R_L btW5Tree_R_L_R_R)
private def btW5Tree_R_R_L_L : RankBst := (.node 19146907 1 (.node 18800415 1 (.node 18499435 1 (.node 18449931 1 (.node 18445227 1 (.node 18444443 1 (.node 18444107 1 (.node 18443883 1 (.node 18443771 1 .leaf .leaf) (.node 18443995 1 .leaf .leaf)) (.node 18444331 1 (.node 18444219 1 .leaf .leaf) .leaf)) (.node 18444891 1 (.node 18444667 1 (.node 18444555 1 .leaf .leaf) (.node 18444779 1 .leaf .leaf)) (.node 18445115 1 (.node 18445003 1 .leaf .leaf) .leaf))) (.node 18449147 5 (.node 18445675 1 (.node 18445451 1 (.node 18445339 1 .leaf .leaf) (.node 18445563 1 .leaf .leaf)) (.node 18445899 1 (.node 18445787 1 .leaf .leaf) .leaf)) (.node 18449595 2 (.node 18449371 2 (.node 18449259 2 .leaf .leaf) (.node 18449483 1 .leaf .leaf)) (.node 18449819 2 (.node 18449707 1 .leaf .leaf) .leaf)))) (.node 18451499 1 (.node 18450715 2 (.node 18450379 1 (.node 18450155 1 (.node 18450043 2 .leaf .leaf) (.node 18450267 2 .leaf .leaf)) (.node 18450603 1 (.node 18450491 2 .leaf .leaf) .leaf)) (.node 18451163 2 (.node 18450939 2 (.node 18450827 1 .leaf .leaf) (.node 18451051 1 .leaf .leaf)) (.node 18451387 2 (.node 18451275 1 .leaf .leaf) .leaf))) (.node 18455419 1 (.node 18451947 1 (.node 18451723 1 (.node 18451611 2 .leaf .leaf) (.node 18451835 2 .leaf .leaf)) (.node 18452171 1 (.node 18452059 2 .leaf .leaf) .leaf)) (.node 18480507 1 (.node 18467963 1 (.node 18461803 1 .leaf .leaf) (.node 18474347 1 .leaf .leaf)) (.node 18493051 1 (.node 18486891 1 .leaf .leaf) .leaf))))) (.node 18795115 1 (.node 18587243 1 (.node 18543227 1 (.node 18524523 1 (.node 18511979 1 (.node 18505595 1 .leaf .leaf) (.node 18518139 1 .leaf .leaf)) (.node 18537067 1 (.node 18530683 1 .leaf .leaf) .leaf)) (.node 18568315 1 (.node 18555771 1 (.node 18549611 1 .leaf .leaf) (.node 18562155 1 .leaf .leaf)) (.node 18580859 1 (.node 18574699 1 .leaf .leaf) .leaf))) (.node 18794331 2 (.node 18612331 1 (.node 18599787 1 (.node 18593403 1 .leaf .leaf) (.node 18605947 1 .leaf .leaf)) (.node 18794219 3 (.node 18794107 2 .leaf .leaf) .leaf)) (.node 18794779 2 (.node 18794555 2 (.node 18794443 1 .leaf .leaf) (.node 18794667 1 .leaf .leaf)) (.node 18795003 2 (.node 18794891 1 .leaf .leaf) .leaf)))) (.node 18796683 1 (.node 18795899 2 (.node 18795563 1 (.node 18795339 1 (.node 18795227 2 .leaf .leaf) (.node 18795451 2 .leaf .leaf)) (.node 18795787 1 (.node 18795675 2 .leaf .leaf) .leaf)) (.node 18796347 2 (.node 18796123 2 (.node 18796011 1 .leaf .leaf) (.node 18796235 1 .leaf .leaf)) (.node 18796571 2 (.node 18796459 1 .leaf .leaf) .leaf))) (.node 18800387 1 (.node 18797131 1 (.node 18796907 1 (.node 18796795 2 .leaf .leaf) (.node 18797019 2 .leaf .leaf)) (.node 18800383 1 (.node 18800379 2 .leaf .leaf) .leaf)) (.node 18800403 1 (.node 18800395 1 (.node 18800391 1 .leaf .leaf) (.node 18800399 1 .leaf .leaf)) (.node 18800411 1 (.node 18800407 1 .leaf .leaf) .leaf)))))) (.node 18875755 1 (.node 18801611 1 (.node 18800527 1 (.node 18800499 1 (.node 18800431 1 (.node 18800423 1 (.node 18800419 1 .leaf .leaf) (.node 18800427 1 .leaf .leaf)) (.node 18800495 1 (.node 18800491 4 .leaf .leaf) .leaf)) (.node 18800515 1 (.node 18800507 1 (.node 18800503 1 .leaf .leaf) (.node 18800511 1 .leaf .leaf)) (.node 18800523 1 (.node 18800519 1 .leaf .leaf) .leaf))) (.node 18800827 1 (.node 18800543 1 (.node 18800535 1 (.node 18800531 1 .leaf .leaf) (.node 18800539 1 .leaf .leaf)) (.node 18800715 1 (.node 18800603 2 .leaf .leaf) .leaf)) (.node 18801275 1 (.node 18801051 1 (.node 18800939 1 .leaf .leaf) (.node 18801163 1 .leaf .leaf)) (.node 18801499 1 (.node 18801387 1 .leaf .leaf) .leaf)))) (.node 18803179 1 (.node 18802395 1 (.node 18802059 1 (.node 18801835 1 (.node 18801723 1 .leaf .leaf) (.node 18801947 1 .leaf .leaf)) (.node 18802283 1 (.node 18802171 1 .leaf .leaf) .leaf)) (.node 18802843 1 (.node 18802619 1 (.node 18802507 1 .leaf .leaf) (.node 18802731 1 .leaf .leaf)) (.node 18803067 1 (.node 18802955 1 .leaf .leaf) .leaf))) (.node 18831739 1 (.node 18813035 1 (.node 18803403 1 (.node 18803291 1 .leaf .leaf) (.node 18806651 1 .leaf .leaf)) (.node 18825579 1 (.node 18819195 1 .leaf .leaf) .leaf)) (.node 18856827 1 (.node 18844283 1 (.node 18838123 1 .leaf .leaf) (.node 18850667 1 .leaf .leaf)) (.node 18869371 1 (.node 18863211 1 .leaf .leaf) .leaf))))) (.node 19145391 1 (.node 18963563 1 (.node 18919547 1 (.node 18900843 1 (.node 18888299 1 (.node 18881915 1 .leaf .leaf) (.node 18894459 1 .leaf .leaf)) (.node 18913387 1 (.node 18907003 1 .leaf .leaf) .leaf)) (.node 18944635 1 (.node 18932091 1 (.node 18925931 1 .leaf .leaf) (.node 18938475 1 .leaf .leaf)) (.node 18957179 1 (.node 18951019 1 .leaf .leaf) .leaf))) (.node 19145363 1 (.node 19145351 1 (.node 19145343 2 (.node 19145339 4 .leaf .leaf) (.node 19145347 1 .leaf .leaf)) (.node 19145359 1 (.node 19145355 1 .leaf .leaf) .leaf)) (.node 19145379 1 (.node 19145371 1 (.node 19145367 1 .leaf .leaf) (.node 19145375 1 .leaf .leaf)) (.node 19145387 1 (.node 19145383 1 .leaf .leaf) .leaf)))) (.node 19145503 1 (.node 19145475 1 (.node 19145463 1 (.node 19145455 1 (.node 19145451 1 .leaf .leaf) (.node 19145459 1 .leaf .leaf)) (.node 19145471 1 (.node 19145467 1 .leaf .leaf) .leaf)) (.node 19145491 1 (.node 19145483 1 (.node 19145479 1 .leaf .leaf) (.node 19145487 1 .leaf .leaf)) (.node 19145499 1 (.node 19145495 1 .leaf .leaf) .leaf))) (.node 19146235 1 (.node 19145899 1 (.node 19145675 1 (.node 19145563 1 .leaf .leaf) (.node 19145787 1 .leaf .leaf)) (.node 19146123 1 (.node 19146011 1 .leaf .leaf) .leaf)) (.node 19146571 1 (.node 19146459 1 (.node 19146347 1 .leaf .leaf) .leaf) (.node 19146795 1 (.node 19146683 1 .leaf .leaf) .leaf))))))) (.node 19502959 1 (.node 19245691 1 (.node 19153179 2 (.node 19151611 5 (.node 19147691 1 (.node 19147355 1 (.node 19147131 1 (.node 19147019 1 .leaf .leaf) (.node 19147243 1 .leaf .leaf)) (.node 19147579 1 (.node 19147467 1 .leaf .leaf) .leaf)) (.node 19148139 1 (.node 19147915 1 (.node 19147803 1 .leaf .leaf) (.node 19148027 1 .leaf .leaf)) (.node 19148363 1 (.node 19148251 1 .leaf .leaf) .leaf))) (.node 19152395 1 (.node 19152059 2 (.node 19151835 2 (.node 19151723 2 .leaf .leaf) (.node 19151947 1 .leaf .leaf)) (.node 19152283 2 (.node 19152171 1 .leaf .leaf) .leaf)) (.node 19152843 1 (.node 19152619 1 (.node 19152507 2 .leaf .leaf) (.node 19152731 2 .leaf .leaf)) (.node 19153067 1 (.node 19152955 2 .leaf .leaf) .leaf)))) (.node 19157883 1 (.node 19153963 1 (.node 19153627 2 (.node 19153403 2 (.node 19153291 1 .leaf .leaf) (.node 19153515 1 .leaf .leaf)) (.node 19153851 2 (.node 19153739 1 .leaf .leaf) .leaf)) (.node 19154411 1 (.node 19154187 1 (.node 19154075 2 .leaf .leaf) (.node 19154299 2 .leaf .leaf)) (.node 19154635 1 (.node 19154523 2 .leaf .leaf) .leaf))) (.node 19201899 1 (.node 19182971 1 (.node 19170427 1 (.node 19164267 1 .leaf .leaf) (.node 19176811 1 .leaf .leaf)) (.node 19195515 1 (.node 19189355 1 .leaf .leaf) .leaf)) (.node 19226987 1 (.node 19214443 1 (.node 19208059 1 .leaf .leaf) (.node 19220603 1 .leaf .leaf)) (.node 19239531 1 (.node 19233147 1 .leaf .leaf) .leaf))))) (.node 19498363 2 (.node 19496795 2 (.node 19289707 1 (.node 19270779 1 (.node 19258235 1 (.node 19252075 1 .leaf .leaf) (.node 19264619 1 .leaf .leaf)) (.node 19283323 1 (.node 19277163 1 .leaf .leaf) .leaf)) (.node 19314795 1 (.node 19302251 1 (.node 19295867 1 .leaf .leaf) (.node 19308411 1 .leaf .leaf)) (.node 19496683 3 (.node 19496571 2 .leaf .leaf) .leaf))) (.node 19497579 1 (.node 19497243 2 (.node 19497019 2 (.node 19496907 1 .leaf .leaf) (.node 19497131 1 .leaf .leaf)) (.node 19497467 2 (.node 19497355 1 .leaf .leaf) .leaf)) (.node 19498027 1 (.node 19497803 1 (.node 19497691 2 .leaf .leaf) (.node 19497915 2 .leaf .leaf)) (.node 19498251 1 (.node 19498139 2 .leaf .leaf) .leaf)))) (.node 19502851 1 (.node 19499147 1 (.node 19498811 2 (.node 19498587 2 (.node 19498475 1 .leaf .leaf) (.node 19498699 1 .leaf .leaf)) (.node 19499035 2 (.node 19498923 1 .leaf .leaf) .leaf)) (.node 19499595 1 (.node 19499371 1 (.node 19499259 2 .leaf .leaf) (.node 19499483 2 .leaf .leaf)) (.node 19502847 1 (.node 19502843 2 .leaf .leaf) .leaf))) (.node 19502879 1 (.node 19502867 1 (.node 19502859 1 (.node 19502855 1 .leaf .leaf) (.node 19502863 1 .leaf .leaf)) (.node 19502875 1 (.node 19502871 1 .leaf .leaf) .leaf)) (.node 19502891 1 (.node 19502887 1 (.node 19502883 1 .leaf .leaf) .leaf) (.node 19502955 4 (.node 19502895 1 .leaf .leaf) .leaf)))))) (.node 19615851 1 (.node 19504747 1 (.node 19503179 1 (.node 19502987 1 (.node 19502975 1 (.node 19502967 1 (.node 19502963 1 .leaf .leaf) (.node 19502971 1 .leaf .leaf)) (.node 19502983 1 (.node 19502979 1 .leaf .leaf) .leaf)) (.node 19503003 1 (.node 19502995 1 (.node 19502991 1 .leaf .leaf) (.node 19502999 1 .leaf .leaf)) (.node 19503067 2 (.node 19503007 1 .leaf .leaf) .leaf))) (.node 19503963 1 (.node 19503627 1 (.node 19503403 1 (.node 19503291 1 .leaf .leaf) (.node 19503515 1 .leaf .leaf)) (.node 19503851 1 (.node 19503739 1 .leaf .leaf) .leaf)) (.node 19504411 1 (.node 19504187 1 (.node 19504075 1 .leaf .leaf) (.node 19504299 1 .leaf .leaf)) (.node 19504635 1 (.node 19504523 1 .leaf .leaf) .leaf)))) (.node 19528043 1 (.node 19505531 1 (.node 19505195 1 (.node 19504971 1 (.node 19504859 1 .leaf .leaf) (.node 19505083 1 .leaf .leaf)) (.node 19505419 1 (.node 19505307 1 .leaf .leaf) .leaf)) (.node 19509115 1 (.node 19505755 1 (.node 19505643 1 .leaf .leaf) (.node 19505867 1 .leaf .leaf)) (.node 19521659 1 (.node 19515499 1 .leaf .leaf) .leaf))) (.node 19571835 1 (.node 19553131 1 (.node 19540587 1 (.node 19534203 1 .leaf .leaf) (.node 19546747 1 .leaf .leaf)) (.node 19565675 1 (.node 19559291 1 .leaf .leaf) .leaf)) (.node 19596923 1 (.node 19584379 1 (.node 19578219 1 .leaf .leaf) (.node 19590763 1 .leaf .leaf)) (.node 19609467 1 (.node 19603307 1 .leaf .leaf) .leaf))))) (.node 29694955 1 (.node 29682523 2 (.node 19659643 1 (.node 19640939 1 (.node 19628395 1 (.node 19622011 1 .leaf .leaf) (.node 19634555 1 .leaf .leaf)) (.node 19653483 1 (.node 19647099 1 .leaf .leaf) .leaf)) (.node 29682311 1 (.node 29682299 9 (.node 19666027 1 .leaf .leaf) (.node 29682303 6 .leaf .leaf)) (.node 29682415 2 (.node 29682411 7 .leaf .leaf) .leaf))) (.node 29688683 4 (.node 29683087 1 (.node 29682859 1 (.node 29682635 2 .leaf .leaf) (.node 29683083 1 .leaf .leaf)) (.node 29688575 2 (.node 29688571 9 .leaf .leaf) .leaf)) (.node 29689023 2 (.node 29688795 1 (.node 29688687 2 .leaf .leaf) (.node 29688911 2 .leaf .leaf)) (.node 29694847 2 (.node 29694843 5 .leaf .leaf) .leaf)))) (.node 29757563 1 (.node 29701675 1 (.node 29701227 1 (.node 29701115 1 (.node 29695067 1 .leaf .leaf) (.node 29701119 1 .leaf .leaf)) (.node 29701455 1 (.node 29701231 1 .leaf .leaf) .leaf)) (.node 29719931 1 (.node 29707499 1 (.node 29707387 2 .leaf .leaf) (.node 29713883 1 .leaf .leaf)) (.node 29745019 1 (.node 29732475 1 .leaf .leaf) .leaf))) (.node 29845371 1 (.node 29807739 1 (.node 29782651 1 (.node 29770107 1 .leaf .leaf) (.node 29795195 1 .leaf .leaf)) (.node 29832827 1 (.node 29820283 1 .leaf .leaf) .leaf)) (.node 30033643 19 (.node 30033535 4 (.node 30033531 11 .leaf .leaf) .leaf) (.node 30033651 4 (.node 30033647 5 .leaf .leaf) .leaf))))))))
private def btW5Tree_R_R_L_R : RankBst := (.node 30742723 1 (.node 30048763 1 (.node 30040027 22 (.node 30039803 7 (.node 30033979 3 (.node 30033683 2 (.node 30033671 2 (.node 30033663 2 (.node 30033659 2 .leaf .leaf) (.node 30033667 2 .leaf .leaf)) (.node 30033679 2 (.node 30033675 2 .leaf .leaf) .leaf)) (.node 30033755 4 (.node 30033691 2 (.node 30033687 2 .leaf .leaf) (.node 30033695 2 .leaf .leaf)) (.node 30033871 1 (.node 30033867 2 .leaf .leaf) .leaf))) (.node 30035099 1 (.node 30034427 1 (.node 30034095 1 (.node 30034091 1 .leaf .leaf) (.node 30034203 1 .leaf .leaf)) (.node 30034875 1 (.node 30034651 1 .leaf .leaf) .leaf)) (.node 30035995 1 (.node 30035547 1 (.node 30035323 1 .leaf .leaf) (.node 30035771 1 .leaf .leaf)) (.node 30036443 1 (.node 30036219 1 .leaf .leaf) .leaf)))) (.node 30039915 16 (.node 30039831 2 (.node 30039819 2 (.node 30039811 4 (.node 30039807 6 .leaf .leaf) (.node 30039815 2 .leaf .leaf)) (.node 30039827 2 (.node 30039823 2 .leaf .leaf) .leaf)) (.node 30039847 2 (.node 30039839 2 (.node 30039835 2 .leaf .leaf) (.node 30039843 2 .leaf .leaf)) (.node 30039855 2 (.node 30039851 2 .leaf .leaf) .leaf))) (.node 30039943 2 (.node 30039931 2 (.node 30039923 5 (.node 30039919 6 .leaf .leaf) (.node 30039927 2 .leaf .leaf)) (.node 30039939 2 (.node 30039935 2 .leaf .leaf) .leaf)) (.node 30039959 2 (.node 30039951 2 (.node 30039947 2 .leaf .leaf) (.node 30039955 2 .leaf .leaf)) (.node 30039967 2 (.node 30039963 2 .leaf .leaf) .leaf))))) (.node 30046075 2 (.node 30040139 9 (.node 30040055 1 (.node 30040043 1 (.node 30040035 1 (.node 30040031 2 .leaf .leaf) (.node 30040039 1 .leaf .leaf)) (.node 30040051 1 (.node 30040047 1 .leaf .leaf) .leaf)) (.node 30040071 1 (.node 30040063 1 (.node 30040059 1 .leaf .leaf) (.node 30040067 1 .leaf .leaf)) (.node 30040079 1 (.node 30040075 1 .leaf .leaf) .leaf))) (.node 30041371 1 (.node 30040699 1 (.node 30040251 1 (.node 30040147 1 .leaf .leaf) (.node 30040475 1 .leaf .leaf)) (.node 30041147 1 (.node 30040923 1 .leaf .leaf) .leaf)) (.node 30042267 1 (.node 30041819 1 (.node 30041595 1 .leaf .leaf) (.node 30042043 1 .leaf .leaf)) (.node 30042715 1 (.node 30042491 1 .leaf .leaf) .leaf)))) (.node 30046235 1 (.node 30046207 1 (.node 30046195 1 (.node 30046187 1 (.node 30046079 2 .leaf .leaf) (.node 30046191 1 .leaf .leaf)) (.node 30046203 1 (.node 30046199 1 .leaf .leaf) .leaf)) (.node 30046223 1 (.node 30046215 1 (.node 30046211 1 .leaf .leaf) (.node 30046219 1 .leaf .leaf)) (.node 30046231 1 (.node 30046227 1 .leaf .leaf) .leaf))) (.node 30047419 1 (.node 30046747 1 (.node 30046299 4 (.node 30046239 1 .leaf .leaf) (.node 30046523 2 .leaf .leaf)) (.node 30047195 1 (.node 30046971 1 .leaf .leaf) .leaf)) (.node 30048091 1 (.node 30047867 1 (.node 30047643 1 .leaf .leaf) .leaf) (.node 30048539 1 (.node 30048315 1 .leaf .leaf) .leaf)))))) (.node 30393723 1 (.node 30384987 1 (.node 30089979 1 (.node 30058619 1 (.node 30052467 1 (.node 30052347 6 (.node 30048987 1 .leaf .leaf) (.node 30052459 1 .leaf .leaf)) (.node 30052687 1 (.node 30052571 3 .leaf .leaf) .leaf)) (.node 30071275 1 (.node 30064891 2 (.node 30058843 1 .leaf .leaf) (.node 30071163 1 .leaf .leaf)) (.node 30077435 1 (.node 30071499 1 .leaf .leaf) .leaf))) (.node 30177787 1 (.node 30140155 1 (.node 30115067 1 (.node 30102523 1 .leaf .leaf) (.node 30127611 1 .leaf .leaf)) (.node 30165243 1 (.node 30152699 1 .leaf .leaf) .leaf)) (.node 30384767 3 (.node 30202875 1 (.node 30190331 1 .leaf .leaf) (.node 30384763 3 .leaf .leaf)) (.node 30384879 5 (.node 30384875 5 .leaf .leaf) .leaf)))) (.node 30391087 1 (.node 30391059 1 (.node 30391047 1 (.node 30391039 2 (.node 30391035 2 .leaf .leaf) (.node 30391043 1 .leaf .leaf)) (.node 30391055 1 (.node 30391051 1 .leaf .leaf) .leaf)) (.node 30391075 1 (.node 30391067 1 (.node 30391063 1 .leaf .leaf) (.node 30391071 1 .leaf .leaf)) (.node 30391083 1 (.node 30391079 1 .leaf .leaf) .leaf))) (.node 30392155 1 (.node 30391483 1 (.node 30391259 2 (.node 30391147 2 .leaf .leaf) (.node 30391371 1 .leaf .leaf)) (.node 30391931 1 (.node 30391707 1 .leaf .leaf) .leaf)) (.node 30393051 1 (.node 30392603 1 (.node 30392379 1 .leaf .leaf) (.node 30392827 1 .leaf .leaf)) (.node 30393499 1 (.node 30393275 1 .leaf .leaf) .leaf))))) (.node 30736139 1 (.node 30516475 1 (.node 30428667 1 (.node 30397531 2 (.node 30397307 1 (.node 30393947 1 .leaf .leaf) (.node 30397315 1 .leaf .leaf)) (.node 30416123 1 (.node 30403579 1 .leaf .leaf) .leaf)) (.node 30478843 1 (.node 30453755 1 (.node 30441211 1 .leaf .leaf) (.node 30466299 1 .leaf .leaf)) (.node 30503931 1 (.node 30491387 1 .leaf .leaf) .leaf))) (.node 30736111 1 (.node 30735995 7 (.node 30541563 1 (.node 30529019 1 .leaf .leaf) (.node 30554107 1 .leaf .leaf)) (.node 30736107 2 (.node 30735999 1 .leaf .leaf) .leaf)) (.node 30736127 1 (.node 30736119 1 (.node 30736115 1 .leaf .leaf) (.node 30736123 1 .leaf .leaf)) (.node 30736135 1 (.node 30736131 1 .leaf .leaf) .leaf)))) (.node 30737563 1 (.node 30736331 1 (.node 30736155 1 (.node 30736147 1 (.node 30736143 1 .leaf .leaf) (.node 30736151 1 .leaf .leaf)) (.node 30736219 3 (.node 30736159 1 .leaf .leaf) .leaf)) (.node 30736891 1 (.node 30736443 1 (.node 30736335 1 .leaf .leaf) (.node 30736667 1 .leaf .leaf)) (.node 30737339 1 (.node 30737115 1 .leaf .leaf) .leaf))) (.node 30742267 6 (.node 30738459 1 (.node 30738011 1 (.node 30737787 1 .leaf .leaf) (.node 30738235 1 .leaf .leaf)) (.node 30738907 1 (.node 30738683 1 .leaf .leaf) .leaf)) (.node 30742383 1 (.node 30742379 4 (.node 30742271 4 .leaf .leaf) .leaf) (.node 30742607 2 (.node 30742491 1 .leaf .leaf) .leaf))))))) (.node 31440027 1 (.node 31093539 1 (.node 30830075 1 (.node 30755375 2 (.node 30754923 1 (.node 30748763 1 (.node 30742731 1 (.node 30742727 1 .leaf .leaf) (.node 30748539 4 .leaf .leaf)) (.node 30754815 2 (.node 30754811 6 .leaf .leaf) .leaf)) (.node 30755151 6 (.node 30755035 4 (.node 30754927 2 .leaf .leaf) (.node 30755147 3 .leaf .leaf)) (.node 30755259 1 (.node 30755155 2 .leaf .leaf) .leaf))) (.node 30786171 1 (.node 30767695 2 (.node 30761307 1 (.node 30761083 3 .leaf .leaf) (.node 30767355 2 .leaf .leaf)) (.node 30779899 1 (.node 30773627 1 .leaf .leaf) .leaf)) (.node 30811259 1 (.node 30798715 1 (.node 30792443 1 .leaf .leaf) (.node 30804987 1 .leaf .leaf)) (.node 30823803 1 (.node 30817531 1 .leaf .leaf) .leaf)))) (.node 31087231 1 (.node 30873979 1 (.node 30855163 1 (.node 30842619 1 (.node 30836347 1 .leaf .leaf) (.node 30848891 1 .leaf .leaf)) (.node 30867707 1 (.node 30861435 1 .leaf .leaf) .leaf)) (.node 30899067 1 (.node 30886523 1 (.node 30880251 1 .leaf .leaf) (.node 30892795 1 .leaf .leaf)) (.node 31087227 3 (.node 30905339 1 .leaf .leaf) .leaf))) (.node 31093511 1 (.node 31093499 3 (.node 31087343 1 (.node 31087339 3 .leaf .leaf) (.node 31087451 1 .leaf .leaf)) (.node 31093507 1 (.node 31093503 1 .leaf .leaf) .leaf)) (.node 31093527 1 (.node 31093519 1 (.node 31093515 1 .leaf .leaf) (.node 31093523 1 .leaf .leaf)) (.node 31093535 1 (.node 31093531 1 .leaf .leaf) .leaf))))) (.node 31206395 1 (.node 31095739 1 (.node 31094171 1 (.node 31093611 3 (.node 31093547 1 (.node 31093543 1 .leaf .leaf) (.node 31093551 1 .leaf .leaf)) (.node 31093947 1 (.node 31093723 1 .leaf .leaf) .leaf)) (.node 31095067 1 (.node 31094619 1 (.node 31094395 1 .leaf .leaf) (.node 31094843 1 .leaf .leaf)) (.node 31095515 1 (.node 31095291 1 .leaf .leaf) .leaf))) (.node 31118587 1 (.node 31099771 1 (.node 31096187 1 (.node 31095963 1 .leaf .leaf) (.node 31096411 1 .leaf .leaf)) (.node 31106043 1 (.node 31099995 1 .leaf .leaf) .leaf)) (.node 31168763 1 (.node 31143675 1 (.node 31131131 1 .leaf .leaf) (.node 31156219 1 .leaf .leaf)) (.node 31193851 1 (.node 31181307 1 .leaf .leaf) .leaf)))) (.node 31438599 1 (.node 31438571 4 (.node 31256571 1 (.node 31231483 1 (.node 31218939 1 .leaf .leaf) (.node 31244027 1 .leaf .leaf)) (.node 31438463 3 (.node 31438459 7 .leaf .leaf) .leaf)) (.node 31438587 1 (.node 31438579 1 (.node 31438575 1 .leaf .leaf) (.node 31438583 1 .leaf .leaf)) (.node 31438595 1 (.node 31438591 1 .leaf .leaf) .leaf))) (.node 31438683 1 (.node 31438615 1 (.node 31438607 1 (.node 31438603 1 .leaf .leaf) (.node 31438611 1 .leaf .leaf)) (.node 31438623 1 (.node 31438619 1 .leaf .leaf) .leaf)) (.node 31439355 1 (.node 31439131 1 (.node 31438907 1 .leaf .leaf) .leaf) (.node 31439803 1 (.node 31439579 1 .leaf .leaf) .leaf)))))) (.node 31798427 1 (.node 31607803 1 (.node 31457499 1 (.node 31444731 2 (.node 31440923 1 (.node 31440475 1 (.node 31440251 1 .leaf .leaf) (.node 31440699 1 .leaf .leaf)) (.node 31441371 1 (.node 31441147 1 .leaf .leaf) .leaf)) (.node 31451011 1 (.node 31444955 1 (.node 31444843 2 .leaf .leaf) (.node 31451003 1 .leaf .leaf)) (.node 31457275 1 (.node 31451227 1 .leaf .leaf) .leaf))) (.node 31519995 1 (.node 31482363 1 (.node 31463547 2 (.node 31457615 1 .leaf .leaf) (.node 31469819 1 .leaf .leaf)) (.node 31507451 1 (.node 31494907 1 .leaf .leaf) .leaf)) (.node 31570171 1 (.node 31545083 1 (.node 31532539 1 .leaf .leaf) (.node 31557627 1 .leaf .leaf)) (.node 31595259 1 (.node 31582715 1 .leaf .leaf) .leaf)))) (.node 31796007 1 (.node 31795979 1 (.node 31795967 1 (.node 31789695 1 (.node 31789691 2 .leaf .leaf) (.node 31795963 2 .leaf .leaf)) (.node 31795975 1 (.node 31795971 1 .leaf .leaf) .leaf)) (.node 31795995 1 (.node 31795987 1 (.node 31795983 1 .leaf .leaf) (.node 31795991 1 .leaf .leaf)) (.node 31796003 1 (.node 31795999 1 .leaf .leaf) .leaf))) (.node 31796859 1 (.node 31796187 1 (.node 31796015 1 (.node 31796011 1 .leaf .leaf) (.node 31796075 2 .leaf .leaf)) (.node 31796635 1 (.node 31796411 1 .leaf .leaf) .leaf)) (.node 31797755 1 (.node 31797307 1 (.node 31797083 1 .leaf .leaf) (.node 31797531 1 .leaf .leaf)) (.node 31798203 1 (.node 31797979 1 .leaf .leaf) .leaf))))) (.node 32141071 1 (.node 31933947 1 (.node 31846139 1 (.node 31808507 1 (.node 31798875 1 (.node 31798651 1 .leaf .leaf) (.node 31802243 1 .leaf .leaf)) (.node 31833595 1 (.node 31821051 1 .leaf .leaf) .leaf)) (.node 31896315 1 (.node 31871227 1 (.node 31858683 1 .leaf .leaf) (.node 31883771 1 .leaf .leaf)) (.node 31921403 1 (.node 31908859 1 .leaf .leaf) .leaf))) (.node 32141043 1 (.node 32140927 1 (.node 31959035 1 (.node 31946491 1 .leaf .leaf) (.node 32140923 2 .leaf .leaf)) (.node 32141039 1 (.node 32141035 3 .leaf .leaf) .leaf)) (.node 32141059 1 (.node 32141051 1 (.node 32141047 1 .leaf .leaf) (.node 32141055 1 .leaf .leaf)) (.node 32141067 1 (.node 32141063 1 .leaf .leaf) .leaf)))) (.node 32143163 1 (.node 32141595 1 (.node 32141087 1 (.node 32141079 1 (.node 32141075 1 .leaf .leaf) (.node 32141083 1 .leaf .leaf)) (.node 32141371 1 (.node 32141147 1 .leaf .leaf) .leaf)) (.node 32142491 1 (.node 32142043 1 (.node 32141819 1 .leaf .leaf) (.node 32142267 1 .leaf .leaf)) (.node 32142939 1 (.node 32142715 1 .leaf .leaf) .leaf))) (.node 32159739 1 (.node 32147195 2 (.node 32143611 1 (.node 32143387 1 .leaf .leaf) (.node 32143835 1 .leaf .leaf)) (.node 32147419 1 (.node 32147307 2 .leaf .leaf) .leaf)) (.node 32197371 1 (.node 32184827 1 (.node 32172283 1 .leaf .leaf) .leaf) (.node 32222459 1 (.node 32209915 1 .leaf .leaf) .leaf))))))))
private def btW5Tree_R_R_R_L : RankBst := (.node 34016251 1 (.node 33200943 1 (.node 32843511 1 (.node 32499547 1 (.node 32498447 1 (.node 32492155 2 (.node 32285179 1 (.node 32260091 1 (.node 32247547 1 .leaf .leaf) (.node 32272635 1 .leaf .leaf)) (.node 32310267 1 (.node 32297723 1 .leaf .leaf) .leaf)) (.node 32498435 1 (.node 32498427 2 (.node 32492159 1 .leaf .leaf) (.node 32498431 1 .leaf .leaf)) (.node 32498443 1 (.node 32498439 1 .leaf .leaf) .leaf))) (.node 32498475 1 (.node 32498463 1 (.node 32498455 1 (.node 32498451 1 .leaf .leaf) (.node 32498459 1 .leaf .leaf)) (.node 32498471 1 (.node 32498467 1 .leaf .leaf) .leaf)) (.node 32498875 1 (.node 32498539 1 (.node 32498479 1 .leaf .leaf) (.node 32498651 1 .leaf .leaf)) (.node 32499323 1 (.node 32499099 1 .leaf .leaf) .leaf)))) (.node 32561147 1 (.node 32501115 1 (.node 32500443 1 (.node 32499995 1 (.node 32499771 1 .leaf .leaf) (.node 32500219 1 .leaf .leaf)) (.node 32500891 1 (.node 32500667 1 .leaf .leaf) .leaf)) (.node 32523515 1 (.node 32504707 1 (.node 32501339 1 .leaf .leaf) (.node 32510971 1 .leaf .leaf)) (.node 32548603 1 (.node 32536059 1 .leaf .leaf) .leaf))) (.node 32648955 1 (.node 32611323 1 (.node 32586235 1 (.node 32573691 1 .leaf .leaf) (.node 32598779 1 .leaf .leaf)) (.node 32636411 1 (.node 32623867 1 .leaf .leaf) .leaf)) (.node 32843499 1 (.node 32843387 2 (.node 32661499 1 .leaf .leaf) (.node 32843391 1 .leaf .leaf)) (.node 32843507 1 (.node 32843503 1 .leaf .leaf) .leaf))))) (.node 32874747 1 (.node 32844283 1 (.node 32843539 1 (.node 32843527 1 (.node 32843519 1 (.node 32843515 1 .leaf .leaf) (.node 32843523 1 .leaf .leaf)) (.node 32843535 1 (.node 32843531 1 .leaf .leaf) .leaf)) (.node 32843611 1 (.node 32843547 1 (.node 32843543 1 .leaf .leaf) (.node 32843551 1 .leaf .leaf)) (.node 32844059 1 (.node 32843835 1 .leaf .leaf) .leaf))) (.node 32845851 1 (.node 32845179 1 (.node 32844731 1 (.node 32844507 1 .leaf .leaf) (.node 32844955 1 .leaf .leaf)) (.node 32845627 1 (.node 32845403 1 .leaf .leaf) .leaf)) (.node 32849771 2 (.node 32846299 1 (.node 32846075 1 .leaf .leaf) (.node 32849659 2 .leaf .leaf)) (.node 32862203 1 (.node 32849883 1 .leaf .leaf) .leaf)))) (.node 33200891 2 (.node 32962555 1 (.node 32924923 1 (.node 32899835 1 (.node 32887291 1 .leaf .leaf) (.node 32912379 1 .leaf .leaf)) (.node 32950011 1 (.node 32937467 1 .leaf .leaf) .leaf)) (.node 33012731 1 (.node 32987643 1 (.node 32975099 1 .leaf .leaf) (.node 33000187 1 .leaf .leaf)) (.node 33194623 1 (.node 33194619 2 .leaf .leaf) .leaf))) (.node 33200919 1 (.node 33200907 1 (.node 33200899 1 (.node 33200895 1 .leaf .leaf) (.node 33200903 1 .leaf .leaf)) (.node 33200915 1 (.node 33200911 1 .leaf .leaf) .leaf)) (.node 33200931 1 (.node 33200927 1 (.node 33200923 1 .leaf .leaf) .leaf) (.node 33200939 1 (.node 33200935 1 .leaf .leaf) .leaf)))))) (.node 33548763 1 (.node 33545851 2 (.node 33203803 1 (.node 33202235 1 (.node 33201563 1 (.node 33201115 1 (.node 33201003 1 .leaf .leaf) (.node 33201339 1 .leaf .leaf)) (.node 33202011 1 (.node 33201787 1 .leaf .leaf) .leaf)) (.node 33203131 1 (.node 33202683 1 (.node 33202459 1 .leaf .leaf) (.node 33202907 1 .leaf .leaf)) (.node 33203579 1 (.node 33203355 1 .leaf .leaf) .leaf))) (.node 33288699 1 (.node 33251067 1 (.node 33225979 1 (.node 33213435 1 .leaf .leaf) (.node 33238523 1 .leaf .leaf)) (.node 33276155 1 (.node 33263611 1 .leaf .leaf) .leaf)) (.node 33338875 1 (.node 33313787 1 (.node 33301243 1 .leaf .leaf) (.node 33326331 1 .leaf .leaf)) (.node 33363963 1 (.node 33351419 1 .leaf .leaf) .leaf)))) (.node 33546011 1 (.node 33545983 1 (.node 33545971 1 (.node 33545963 1 (.node 33545855 1 .leaf .leaf) (.node 33545967 1 .leaf .leaf)) (.node 33545979 1 (.node 33545975 1 .leaf .leaf) .leaf)) (.node 33545999 1 (.node 33545991 1 (.node 33545987 1 .leaf .leaf) (.node 33545995 1 .leaf .leaf)) (.node 33546007 1 (.node 33546003 1 .leaf .leaf) .leaf))) (.node 33547195 1 (.node 33546523 1 (.node 33546075 1 (.node 33546015 1 .leaf .leaf) (.node 33546299 1 .leaf .leaf)) (.node 33546971 1 (.node 33546747 1 .leaf .leaf) .leaf)) (.node 33548091 1 (.node 33547643 1 (.node 33547419 1 .leaf .leaf) (.node 33547867 1 .leaf .leaf)) (.node 33548539 1 (.node 33548315 1 .leaf .leaf) .leaf))))) (.node 33903391 1 (.node 33690107 1 (.node 33602299 1 (.node 33564667 1 (.node 33552235 2 (.node 33552123 2 .leaf .leaf) (.node 33552347 1 .leaf .leaf)) (.node 33589755 1 (.node 33577211 1 .leaf .leaf) .leaf)) (.node 33652475 1 (.node 33627387 1 (.node 33614843 1 .leaf .leaf) (.node 33639931 1 .leaf .leaf)) (.node 33677563 1 (.node 33665019 1 .leaf .leaf) .leaf))) (.node 33903363 1 (.node 33897087 1 (.node 33715195 1 (.node 33702651 1 .leaf .leaf) (.node 33897083 2 .leaf .leaf)) (.node 33903359 1 (.node 33903355 2 .leaf .leaf) .leaf)) (.node 33903379 1 (.node 33903371 1 (.node 33903367 1 .leaf .leaf) (.node 33903375 1 .leaf .leaf)) (.node 33903387 1 (.node 33903383 1 .leaf .leaf) .leaf)))) (.node 33905371 1 (.node 33903803 1 (.node 33903407 1 (.node 33903399 1 (.node 33903395 1 .leaf .leaf) (.node 33903403 1 .leaf .leaf)) (.node 33903579 1 (.node 33903467 1 .leaf .leaf) .leaf)) (.node 33904699 1 (.node 33904251 1 (.node 33904027 1 .leaf .leaf) (.node 33904475 1 .leaf .leaf)) (.node 33905147 1 (.node 33904923 1 .leaf .leaf) .leaf))) (.node 33940987 1 (.node 33906267 1 (.node 33905819 1 (.node 33905595 1 .leaf .leaf) (.node 33906043 1 .leaf .leaf)) (.node 33928443 1 (.node 33915899 1 .leaf .leaf) .leaf)) (.node 33978619 1 (.node 33966075 1 (.node 33953531 1 .leaf .leaf) .leaf) (.node 34003707 1 (.node 33991163 1 .leaf .leaf) .leaf))))))) (.node 34951451 1 (.node 34605835 1 (.node 34250107 1 (.node 34248455 1 (.node 34248427 1 (.node 34066427 1 (.node 34041339 1 (.node 34028795 1 .leaf .leaf) (.node 34053883 1 .leaf .leaf)) (.node 34248319 1 (.node 34248315 2 .leaf .leaf) .leaf)) (.node 34248443 1 (.node 34248435 1 (.node 34248431 1 .leaf .leaf) (.node 34248439 1 .leaf .leaf)) (.node 34248451 1 (.node 34248447 1 .leaf .leaf) .leaf))) (.node 34248539 1 (.node 34248471 1 (.node 34248463 1 (.node 34248459 1 .leaf .leaf) (.node 34248467 1 .leaf .leaf)) (.node 34248479 1 (.node 34248475 1 .leaf .leaf) .leaf)) (.node 34249435 1 (.node 34248987 1 (.node 34248763 1 .leaf .leaf) (.node 34249211 1 .leaf .leaf)) (.node 34249883 1 (.node 34249659 1 .leaf .leaf) .leaf)))) (.node 34329851 1 (.node 34254699 2 (.node 34251003 1 (.node 34250555 1 (.node 34250331 1 .leaf .leaf) (.node 34250779 1 .leaf .leaf)) (.node 34254587 2 (.node 34251227 1 .leaf .leaf) .leaf)) (.node 34292219 1 (.node 34267131 1 (.node 34254811 1 .leaf .leaf) (.node 34279675 1 .leaf .leaf)) (.node 34317307 1 (.node 34304763 1 .leaf .leaf) .leaf))) (.node 34417659 1 (.node 34380027 1 (.node 34354939 1 (.node 34342395 1 .leaf .leaf) (.node 34367483 1 .leaf .leaf)) (.node 34405115 1 (.node 34392571 1 .leaf .leaf) .leaf)) (.node 34605823 1 (.node 34599551 1 (.node 34599547 2 .leaf .leaf) (.node 34605819 2 .leaf .leaf)) (.node 34605831 1 (.node 34605827 1 .leaf .leaf) .leaf))))) (.node 34668539 1 (.node 34606715 1 (.node 34605863 1 (.node 34605851 1 (.node 34605843 1 (.node 34605839 1 .leaf .leaf) (.node 34605847 1 .leaf .leaf)) (.node 34605859 1 (.node 34605855 1 .leaf .leaf) .leaf)) (.node 34606043 1 (.node 34605871 1 (.node 34605867 1 .leaf .leaf) (.node 34605931 1 .leaf .leaf)) (.node 34606491 1 (.node 34606267 1 .leaf .leaf) .leaf))) (.node 34608283 1 (.node 34607611 1 (.node 34607163 1 (.node 34606939 1 .leaf .leaf) (.node 34607387 1 .leaf .leaf)) (.node 34608059 1 (.node 34607835 1 .leaf .leaf) .leaf)) (.node 34630907 1 (.node 34608731 1 (.node 34608507 1 .leaf .leaf) (.node 34618363 1 .leaf .leaf)) (.node 34655995 1 (.node 34643451 1 .leaf .leaf) .leaf)))) (.node 34950903 1 (.node 34756347 1 (.node 34718715 1 (.node 34693627 1 (.node 34681083 1 .leaf .leaf) (.node 34706171 1 .leaf .leaf)) (.node 34743803 1 (.node 34731259 1 .leaf .leaf) .leaf)) (.node 34950891 1 (.node 34950779 2 (.node 34768891 1 .leaf .leaf) (.node 34950783 1 .leaf .leaf)) (.node 34950899 1 (.node 34950895 1 .leaf .leaf) .leaf))) (.node 34950931 1 (.node 34950919 1 (.node 34950911 1 (.node 34950907 1 .leaf .leaf) (.node 34950915 1 .leaf .leaf)) (.node 34950927 1 (.node 34950923 1 .leaf .leaf) .leaf)) (.node 34950943 1 (.node 34950939 1 (.node 34950935 1 .leaf .leaf) .leaf) (.node 34951227 1 (.node 34951003 1 .leaf .leaf) .leaf)))))) (.node 35311195 1 (.node 35302015 1 (.node 34969595 1 (.node 34953019 1 (.node 34952347 1 (.node 34951899 1 (.node 34951675 1 .leaf .leaf) (.node 34952123 1 .leaf .leaf)) (.node 34952795 1 (.node 34952571 1 .leaf .leaf) .leaf)) (.node 34957051 2 (.node 34953467 1 (.node 34953243 1 .leaf .leaf) (.node 34953691 1 .leaf .leaf)) (.node 34957275 1 (.node 34957163 2 .leaf .leaf) .leaf))) (.node 35057403 1 (.node 35019771 1 (.node 34994683 1 (.node 34982139 1 .leaf .leaf) (.node 35007227 1 .leaf .leaf)) (.node 35044859 1 (.node 35032315 1 .leaf .leaf) .leaf)) (.node 35107579 1 (.node 35082491 1 (.node 35069947 1 .leaf .leaf) (.node 35095035 1 .leaf .leaf)) (.node 35302011 2 (.node 35120123 1 .leaf .leaf) .leaf)))) (.node 35308335 1 (.node 35308307 1 (.node 35308295 1 (.node 35308287 1 (.node 35308283 2 .leaf .leaf) (.node 35308291 1 .leaf .leaf)) (.node 35308303 1 (.node 35308299 1 .leaf .leaf) .leaf)) (.node 35308323 1 (.node 35308315 1 (.node 35308311 1 .leaf .leaf) (.node 35308319 1 .leaf .leaf)) (.node 35308331 1 (.node 35308327 1 .leaf .leaf) .leaf))) (.node 35309627 1 (.node 35308955 1 (.node 35308507 1 (.node 35308395 1 .leaf .leaf) (.node 35308731 1 .leaf .leaf)) (.node 35309403 1 (.node 35309179 1 .leaf .leaf) .leaf)) (.node 35310523 1 (.node 35310075 1 (.node 35309851 1 .leaf .leaf) (.node 35310299 1 .leaf .leaf)) (.node 35310971 1 (.node 35310747 1 .leaf .leaf) .leaf))))) (.node 35653403 1 (.node 35653243 2 (.node 35396091 1 (.node 35358459 1 (.node 35333371 1 (.node 35320827 1 .leaf .leaf) (.node 35345915 1 .leaf .leaf)) (.node 35383547 1 (.node 35371003 1 .leaf .leaf) .leaf)) (.node 35446267 1 (.node 35421179 1 (.node 35408635 1 .leaf .leaf) (.node 35433723 1 .leaf .leaf)) (.node 35471355 1 (.node 35458811 1 .leaf .leaf) .leaf))) (.node 35653375 1 (.node 35653363 1 (.node 35653355 1 (.node 35653247 1 .leaf .leaf) (.node 35653359 1 .leaf .leaf)) (.node 35653371 1 (.node 35653367 1 .leaf .leaf) .leaf)) (.node 35653391 1 (.node 35653383 1 (.node 35653379 1 .leaf .leaf) (.node 35653387 1 .leaf .leaf)) (.node 35653399 1 (.node 35653395 1 .leaf .leaf) .leaf)))) (.node 35656155 1 (.node 35654587 1 (.node 35653915 1 (.node 35653467 1 (.node 35653407 1 .leaf .leaf) (.node 35653691 1 .leaf .leaf)) (.node 35654363 1 (.node 35654139 1 .leaf .leaf) .leaf)) (.node 35655483 1 (.node 35655035 1 (.node 35654811 1 .leaf .leaf) (.node 35655259 1 .leaf .leaf)) (.node 35655931 1 (.node 35655707 1 .leaf .leaf) .leaf))) (.node 35709691 1 (.node 35672059 1 (.node 35659627 2 (.node 35659515 2 .leaf .leaf) (.node 35659739 1 .leaf .leaf)) (.node 35697147 1 (.node 35684603 1 .leaf .leaf) .leaf)) (.node 35747323 1 (.node 35734779 1 (.node 35722235 1 .leaf .leaf) .leaf) (.node 35772411 1 (.node 35759867 1 .leaf .leaf) .leaf))))))))
private def btW5Tree_R_R_R_R : RankBst := (.node 37578747 1 (.node 36713883 1 (.node 36355847 1 (.node 36012539 1 (.node 36010779 1 (.node 36010751 1 (.node 36004475 2 (.node 35810043 1 (.node 35797499 1 .leaf .leaf) (.node 35822587 1 .leaf .leaf)) (.node 36010747 2 (.node 36004479 1 .leaf .leaf) .leaf)) (.node 36010767 1 (.node 36010759 1 (.node 36010755 1 .leaf .leaf) (.node 36010763 1 .leaf .leaf)) (.node 36010775 1 (.node 36010771 1 .leaf .leaf) .leaf))) (.node 36010971 1 (.node 36010795 1 (.node 36010787 1 (.node 36010783 1 .leaf .leaf) (.node 36010791 1 .leaf .leaf)) (.node 36010859 1 (.node 36010799 1 .leaf .leaf) .leaf)) (.node 36011867 1 (.node 36011419 1 (.node 36011195 1 .leaf .leaf) (.node 36011643 1 .leaf .leaf)) (.node 36012315 1 (.node 36012091 1 .leaf .leaf) .leaf)))) (.node 36123643 1 (.node 36035835 1 (.node 36013435 1 (.node 36012987 1 (.node 36012763 1 .leaf .leaf) (.node 36013211 1 .leaf .leaf)) (.node 36023291 1 (.node 36013659 1 .leaf .leaf) .leaf)) (.node 36086011 1 (.node 36060923 1 (.node 36048379 1 .leaf .leaf) (.node 36073467 1 .leaf .leaf)) (.node 36111099 1 (.node 36098555 1 .leaf .leaf) .leaf))) (.node 36355819 1 (.node 36173819 1 (.node 36148731 1 (.node 36136187 1 .leaf .leaf) (.node 36161275 1 .leaf .leaf)) (.node 36355711 1 (.node 36355707 2 .leaf .leaf) .leaf)) (.node 36355835 1 (.node 36355827 1 (.node 36355823 1 .leaf .leaf) (.node 36355831 1 .leaf .leaf)) (.node 36355843 1 (.node 36355839 1 .leaf .leaf) .leaf))))) (.node 36437243 1 (.node 36357499 1 (.node 36355931 1 (.node 36355863 1 (.node 36355855 1 (.node 36355851 1 .leaf .leaf) (.node 36355859 1 .leaf .leaf)) (.node 36355871 1 (.node 36355867 1 .leaf .leaf) .leaf)) (.node 36356827 1 (.node 36356379 1 (.node 36356155 1 .leaf .leaf) (.node 36356603 1 .leaf .leaf)) (.node 36357275 1 (.node 36357051 1 .leaf .leaf) .leaf))) (.node 36362091 2 (.node 36358395 1 (.node 36357947 1 (.node 36357723 1 .leaf .leaf) (.node 36358171 1 .leaf .leaf)) (.node 36361979 2 (.node 36358619 1 .leaf .leaf) .leaf)) (.node 36399611 1 (.node 36374523 1 (.node 36362203 1 .leaf .leaf) (.node 36387067 1 .leaf .leaf)) (.node 36424699 1 (.node 36412155 1 .leaf .leaf) .leaf)))) (.node 36713227 1 (.node 36525051 1 (.node 36487419 1 (.node 36462331 1 (.node 36449787 1 .leaf .leaf) (.node 36474875 1 .leaf .leaf)) (.node 36512507 1 (.node 36499963 1 .leaf .leaf) .leaf)) (.node 36713215 1 (.node 36706943 1 (.node 36706939 2 .leaf .leaf) (.node 36713211 2 .leaf .leaf)) (.node 36713223 1 (.node 36713219 1 .leaf .leaf) .leaf))) (.node 36713255 1 (.node 36713243 1 (.node 36713235 1 (.node 36713231 1 .leaf .leaf) (.node 36713239 1 .leaf .leaf)) (.node 36713251 1 (.node 36713247 1 .leaf .leaf) .leaf)) (.node 36713323 1 (.node 36713263 1 (.node 36713259 1 .leaf .leaf) .leaf) (.node 36713659 1 (.node 36713435 1 .leaf .leaf) .leaf)))))) (.node 37076987 1 (.node 37058291 1 (.node 36763387 1 (.node 36715451 1 (.node 36714779 1 (.node 36714331 1 (.node 36714107 1 .leaf .leaf) (.node 36714555 1 .leaf .leaf)) (.node 36715227 1 (.node 36715003 1 .leaf .leaf) .leaf)) (.node 36725755 1 (.node 36715899 1 (.node 36715675 1 .leaf .leaf) (.node 36716123 1 .leaf .leaf)) (.node 36750843 1 (.node 36738299 1 .leaf .leaf) .leaf))) (.node 36851195 1 (.node 36813563 1 (.node 36788475 1 (.node 36775931 1 .leaf .leaf) (.node 36801019 1 .leaf .leaf)) (.node 36838651 1 (.node 36826107 1 .leaf .leaf) .leaf)) (.node 37058175 1 (.node 36876283 1 (.node 36863739 1 .leaf .leaf) (.node 37058171 2 .leaf .leaf)) (.node 37058287 1 (.node 37058283 1 .leaf .leaf) .leaf)))) (.node 37058843 1 (.node 37058319 1 (.node 37058307 1 (.node 37058299 1 (.node 37058295 1 .leaf .leaf) (.node 37058303 1 .leaf .leaf)) (.node 37058315 1 (.node 37058311 1 .leaf .leaf) .leaf)) (.node 37058335 1 (.node 37058327 1 (.node 37058323 1 .leaf .leaf) (.node 37058331 1 .leaf .leaf)) (.node 37058619 1 (.node 37058395 1 .leaf .leaf) .leaf))) (.node 37060411 1 (.node 37059739 1 (.node 37059291 1 (.node 37059067 1 .leaf .leaf) (.node 37059515 1 .leaf .leaf)) (.node 37060187 1 (.node 37059963 1 .leaf .leaf) .leaf)) (.node 37064443 2 (.node 37060859 1 (.node 37060635 1 .leaf .leaf) (.node 37061083 1 .leaf .leaf)) (.node 37064667 1 (.node 37064555 2 .leaf .leaf) .leaf))))) (.node 37415727 1 (.node 37409407 1 (.node 37164795 1 (.node 37127163 1 (.node 37102075 1 (.node 37089531 1 .leaf .leaf) (.node 37114619 1 .leaf .leaf)) (.node 37152251 1 (.node 37139707 1 .leaf .leaf) .leaf)) (.node 37214971 1 (.node 37189883 1 (.node 37177339 1 .leaf .leaf) (.node 37202427 1 .leaf .leaf)) (.node 37409403 2 (.node 37227515 1 .leaf .leaf) .leaf))) (.node 37415699 1 (.node 37415687 1 (.node 37415679 1 (.node 37415675 2 .leaf .leaf) (.node 37415683 1 .leaf .leaf)) (.node 37415695 1 (.node 37415691 1 .leaf .leaf) .leaf)) (.node 37415715 1 (.node 37415707 1 (.node 37415703 1 .leaf .leaf) (.node 37415711 1 .leaf .leaf)) (.node 37415723 1 (.node 37415719 1 .leaf .leaf) .leaf)))) (.node 37418587 1 (.node 37417019 1 (.node 37416347 1 (.node 37415899 1 (.node 37415787 1 .leaf .leaf) (.node 37416123 1 .leaf .leaf)) (.node 37416795 1 (.node 37416571 1 .leaf .leaf) .leaf)) (.node 37417915 1 (.node 37417467 1 (.node 37417243 1 .leaf .leaf) (.node 37417691 1 .leaf .leaf)) (.node 37418363 1 (.node 37418139 1 .leaf .leaf) .leaf))) (.node 37503483 1 (.node 37465851 1 (.node 37440763 1 (.node 37428219 1 .leaf .leaf) (.node 37453307 1 .leaf .leaf)) (.node 37490939 1 (.node 37478395 1 .leaf .leaf) .leaf)) (.node 37541115 1 (.node 37528571 1 (.node 37516027 1 .leaf .leaf) .leaf) (.node 37566203 1 (.node 37553659 1 .leaf .leaf) .leaf))))))) (.node 38464667 1 (.node 38118171 1 (.node 37763323 1 (.node 37760791 1 (.node 37760763 1 (.node 37760751 1 (.node 37760639 1 (.node 37760635 2 .leaf .leaf) (.node 37760747 1 .leaf .leaf)) (.node 37760759 1 (.node 37760755 1 .leaf .leaf) .leaf)) (.node 37760779 1 (.node 37760771 1 (.node 37760767 1 .leaf .leaf) (.node 37760775 1 .leaf .leaf)) (.node 37760787 1 (.node 37760783 1 .leaf .leaf) .leaf))) (.node 37761755 1 (.node 37761083 1 (.node 37760799 1 (.node 37760795 1 .leaf .leaf) (.node 37760859 1 .leaf .leaf)) (.node 37761531 1 (.node 37761307 1 .leaf .leaf) .leaf)) (.node 37762651 1 (.node 37762203 1 (.node 37761979 1 .leaf .leaf) (.node 37762427 1 .leaf .leaf)) (.node 37763099 1 (.node 37762875 1 .leaf .leaf) .leaf)))) (.node 37892347 1 (.node 37804539 1 (.node 37767131 1 (.node 37766907 2 (.node 37763547 1 .leaf .leaf) (.node 37767019 2 .leaf .leaf)) (.node 37791995 1 (.node 37779451 1 .leaf .leaf) .leaf)) (.node 37854715 1 (.node 37829627 1 (.node 37817083 1 .leaf .leaf) (.node 37842171 1 .leaf .leaf)) (.node 37879803 1 (.node 37867259 1 .leaf .leaf) .leaf))) (.node 38118143 1 (.node 38111867 2 (.node 37917435 1 (.node 37904891 1 .leaf .leaf) (.node 37929979 1 .leaf .leaf)) (.node 38118139 2 (.node 38111871 1 .leaf .leaf) .leaf)) (.node 38118159 1 (.node 38118151 1 (.node 38118147 1 .leaf .leaf) (.node 38118155 1 .leaf .leaf)) (.node 38118167 1 (.node 38118163 1 .leaf .leaf) .leaf))))) (.node 38231035 1 (.node 38119931 1 (.node 38118363 1 (.node 38118187 1 (.node 38118179 1 (.node 38118175 1 .leaf .leaf) (.node 38118183 1 .leaf .leaf)) (.node 38118251 1 (.node 38118191 1 .leaf .leaf) .leaf)) (.node 38119259 1 (.node 38118811 1 (.node 38118587 1 .leaf .leaf) (.node 38119035 1 .leaf .leaf)) (.node 38119707 1 (.node 38119483 1 .leaf .leaf) .leaf))) (.node 38143227 1 (.node 38120827 1 (.node 38120379 1 (.node 38120155 1 .leaf .leaf) (.node 38120603 1 .leaf .leaf)) (.node 38130683 1 (.node 38121051 1 .leaf .leaf) .leaf)) (.node 38193403 1 (.node 38168315 1 (.node 38155771 1 .leaf .leaf) (.node 38180859 1 .leaf .leaf)) (.node 38218491 1 (.node 38205947 1 .leaf .leaf) .leaf)))) (.node 38463239 1 (.node 38463211 1 (.node 38281211 1 (.node 38256123 1 (.node 38243579 1 .leaf .leaf) (.node 38268667 1 .leaf .leaf)) (.node 38463103 1 (.node 38463099 2 .leaf .leaf) .leaf)) (.node 38463227 1 (.node 38463219 1 (.node 38463215 1 .leaf .leaf) (.node 38463223 1 .leaf .leaf)) (.node 38463235 1 (.node 38463231 1 .leaf .leaf) .leaf))) (.node 38463323 1 (.node 38463255 1 (.node 38463247 1 (.node 38463243 1 .leaf .leaf) (.node 38463251 1 .leaf .leaf)) (.node 38463263 1 (.node 38463259 1 .leaf .leaf) .leaf)) (.node 38463995 1 (.node 38463771 1 (.node 38463547 1 .leaf .leaf) .leaf) (.node 38464443 1 (.node 38464219 1 .leaf .leaf) .leaf)))))) (.node 38870779 1 (.node 38820615 1 (.node 38532091 1 (.node 38469371 2 (.node 38465563 1 (.node 38465115 1 (.node 38464891 1 .leaf .leaf) (.node 38465339 1 .leaf .leaf)) (.node 38466011 1 (.node 38465787 1 .leaf .leaf) .leaf)) (.node 38494459 1 (.node 38469595 1 (.node 38469483 2 .leaf .leaf) (.node 38481915 1 .leaf .leaf)) (.node 38519547 1 (.node 38507003 1 .leaf .leaf) .leaf))) (.node 38619899 1 (.node 38582267 1 (.node 38557179 1 (.node 38544635 1 .leaf .leaf) (.node 38569723 1 .leaf .leaf)) (.node 38607355 1 (.node 38594811 1 .leaf .leaf) .leaf)) (.node 38820603 2 (.node 38814331 2 (.node 38632443 1 .leaf .leaf) (.node 38814335 1 .leaf .leaf)) (.node 38820611 1 (.node 38820607 1 .leaf .leaf) .leaf)))) (.node 38821275 1 (.node 38820643 1 (.node 38820631 1 (.node 38820623 1 (.node 38820619 1 .leaf .leaf) (.node 38820627 1 .leaf .leaf)) (.node 38820639 1 (.node 38820635 1 .leaf .leaf) .leaf)) (.node 38820715 1 (.node 38820651 1 (.node 38820647 1 .leaf .leaf) (.node 38820655 1 .leaf .leaf)) (.node 38821051 1 (.node 38820827 1 .leaf .leaf) .leaf))) (.node 38822843 1 (.node 38822171 1 (.node 38821723 1 (.node 38821499 1 .leaf .leaf) (.node 38821947 1 .leaf .leaf)) (.node 38822619 1 (.node 38822395 1 .leaf .leaf) .leaf)) (.node 38833147 1 (.node 38823291 1 (.node 38823067 1 .leaf .leaf) (.node 38823515 1 .leaf .leaf)) (.node 38858235 1 (.node 38845691 1 .leaf .leaf) .leaf))))) (.node 39166235 1 (.node 39165683 1 (.node 38958587 1 (.node 38920955 1 (.node 38895867 1 (.node 38883323 1 .leaf .leaf) (.node 38908411 1 .leaf .leaf)) (.node 38946043 1 (.node 38933499 1 .leaf .leaf) .leaf)) (.node 39165567 1 (.node 38983675 1 (.node 38971131 1 .leaf .leaf) (.node 39165563 2 .leaf .leaf)) (.node 39165679 1 (.node 39165675 1 .leaf .leaf) .leaf))) (.node 39165711 1 (.node 39165699 1 (.node 39165691 1 (.node 39165687 1 .leaf .leaf) (.node 39165695 1 .leaf .leaf)) (.node 39165707 1 (.node 39165703 1 .leaf .leaf) .leaf)) (.node 39165727 1 (.node 39165719 1 (.node 39165715 1 .leaf .leaf) (.node 39165723 1 .leaf .leaf)) (.node 39166011 1 (.node 39165787 1 .leaf .leaf) .leaf)))) (.node 39184379 1 (.node 39167803 1 (.node 39167131 1 (.node 39166683 1 (.node 39166459 1 .leaf .leaf) (.node 39166907 1 .leaf .leaf)) (.node 39167579 1 (.node 39167355 1 .leaf .leaf) .leaf)) (.node 39171835 2 (.node 39168251 1 (.node 39168027 1 .leaf .leaf) (.node 39168475 1 .leaf .leaf)) (.node 39172059 1 (.node 39171947 2 .leaf .leaf) .leaf))) (.node 39272187 1 (.node 39234555 1 (.node 39209467 1 (.node 39196923 1 .leaf .leaf) (.node 39222011 1 .leaf .leaf)) (.node 39259643 1 (.node 39247099 1 .leaf .leaf) .leaf)) (.node 39309819 1 (.node 39297275 1 (.node 39284731 1 .leaf .leaf) .leaf) (.node 39334907 1 (.node 39322363 1 .leaf .leaf) .leaf))))))))
private def btW5Tree_R_R_L : RankBst := (.node 30033655 2 btW5Tree_R_R_L_L btW5Tree_R_R_L_R)
private def btW5Tree_R_R_R : RankBst := (.node 35784955 1 btW5Tree_R_R_R_L btW5Tree_R_R_R_R)
private def btW5Tree_R_L : RankBst := (.node 15633055 1 btW5Tree_R_L_L btW5Tree_R_L_R)
private def btW5Tree_R_R : RankBst := (.node 32235003 1 btW5Tree_R_R_L btW5Tree_R_R_R)
private def btW5Tree_L : RankBst := (.node 10409339 1 btW5Tree_L_L btW5Tree_L_R)
private def btW5Tree_R : RankBst := (.node 18443659 1 btW5Tree_R_L btW5Tree_R_R)
private def btW5Tree : RankBst := (.node 12547195 1 btW5Tree_L btW5Tree_R)
private def btW5UpReg1_L_L : TUpBst := (.node 3307 ⟨1,[(1,3),(1,3)],2,3,4,3,3,[(1,3),(1,1),(1,3)]⟩ (.node 193 ⟨3,[(7,1)],7,2,4,8,1,[(1,3),(6,3),(1,1)]⟩ (.node 93 ⟨1,[(10,1)],10,2,4,11,3,[(1,1),(9,3),(1,1)]⟩ (.node 73 ⟨1,[(5,1)],5,2,4,6,3,[(1,1),(4,3),(1,1)]⟩ (.node 63 ⟨1,[(2,3)],2,2,4,3,3,[(1,1),(1,1),(1,3)]⟩ (.node 57 ⟨1,[(1,1)],1,2,2,2,3,[(2,1)]⟩ (.node 3 ⟨3,[],0,1,2,1,1,[(1,3)]⟩ (.node 1 ⟨1,[],0,1,2,1,3,[(1,1)]⟩ .leaf .leaf) .leaf) (.node 61 ⟨1,[(2,1)],2,2,4,3,3,[(1,1),(1,3),(1,1)]⟩ (.node 59 ⟨1,[(1,3)],1,2,2,1,3,[(1,3)]⟩ .leaf .leaf) .leaf)) (.node 69 ⟨1,[(4,1)],4,2,4,5,3,[(1,1),(3,3),(1,1)]⟩ (.node 67 ⟨1,[(3,3)],3,2,4,4,3,[(1,1),(2,1),(1,3)]⟩ (.node 65 ⟨1,[(3,1)],3,2,4,4,3,[(1,1),(2,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 71 ⟨1,[(4,3)],4,2,4,5,3,[(1,1),(3,1),(1,3)]⟩ .leaf .leaf))) (.node 83 ⟨1,[(7,3)],7,2,4,8,3,[(1,1),(6,1),(1,3)]⟩ (.node 79 ⟨1,[(6,3)],6,2,4,7,3,[(1,1),(5,1),(1,3)]⟩ (.node 77 ⟨1,[(6,1)],6,2,4,7,3,[(1,1),(5,3),(1,1)]⟩ (.node 75 ⟨1,[(5,3)],5,2,4,6,3,[(1,1),(4,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 81 ⟨1,[(7,1)],7,2,4,8,3,[(1,1),(6,3),(1,1)]⟩ .leaf .leaf)) (.node 89 ⟨1,[(9,1)],9,2,4,10,3,[(1,1),(8,3),(1,1)]⟩ (.node 87 ⟨1,[(8,3)],8,2,4,9,3,[(1,1),(7,1),(1,3)]⟩ (.node 85 ⟨1,[(8,1)],8,2,4,9,3,[(1,1),(7,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 91 ⟨1,[(9,3)],9,2,4,10,3,[(1,1),(8,1),(1,3)]⟩ .leaf .leaf)))) (.node 173 ⟨3,[(2,1)],2,2,4,3,1,[(1,3),(1,3),(1,1)]⟩ (.node 103 ⟨1,[(12,3)],12,2,4,13,3,[(1,1),(11,1),(1,3)]⟩ (.node 99 ⟨1,[(11,3)],11,2,4,12,3,[(1,1),(10,1),(1,3)]⟩ (.node 97 ⟨1,[(11,1)],11,2,4,12,3,[(1,1),(10,3),(1,1)]⟩ (.node 95 ⟨1,[(10,3)],10,2,4,11,3,[(1,1),(9,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 101 ⟨1,[(12,1)],12,2,4,13,3,[(1,1),(11,3),(1,1)]⟩ .leaf .leaf)) (.node 169 ⟨3,[(1,1)],1,2,2,1,1,[(1,1)]⟩ (.node 107 ⟨1,[(13,3)],13,2,4,14,3,[(1,1),(12,1),(1,3)]⟩ (.node 105 ⟨1,[(13,1)],13,2,4,14,3,[(1,1),(12,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 171 ⟨3,[(1,3)],1,2,2,2,1,[(2,3)]⟩ .leaf .leaf))) (.node 183 ⟨3,[(4,3)],4,2,4,5,1,[(1,3),(3,1),(1,3)]⟩ (.node 179 ⟨3,[(3,3)],3,2,4,4,1,[(1,3),(2,1),(1,3)]⟩ (.node 177 ⟨3,[(3,1)],3,2,4,4,1,[(1,3),(2,3),(1,1)]⟩ (.node 175 ⟨3,[(2,3)],2,2,4,3,1,[(1,3),(1,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 181 ⟨3,[(4,1)],4,2,4,5,1,[(1,3),(3,3),(1,1)]⟩ .leaf .leaf)) (.node 189 ⟨3,[(6,1)],6,2,4,7,1,[(1,3),(5,3),(1,1)]⟩ (.node 187 ⟨3,[(5,3)],5,2,4,6,1,[(1,3),(4,1),(1,3)]⟩ (.node 185 ⟨3,[(5,1)],5,2,4,6,1,[(1,3),(4,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 191 ⟨3,[(6,3)],6,2,4,7,1,[(1,3),(5,1),(1,3)]⟩ .leaf .leaf))))) (.node 3207 ⟨1,[(1,1),(4,3)],5,3,4,6,3,[(2,1),(3,1),(1,3)]⟩ (.node 215 ⟨3,[(12,3)],12,2,4,13,1,[(1,3),(11,1),(1,3)]⟩ (.node 205 ⟨3,[(10,1)],10,2,4,11,1,[(1,3),(9,3),(1,1)]⟩ (.node 199 ⟨3,[(8,3)],8,2,4,9,1,[(1,3),(7,1),(1,3)]⟩ (.node 197 ⟨3,[(8,1)],8,2,4,9,1,[(1,3),(7,3),(1,1)]⟩ (.node 195 ⟨3,[(7,3)],7,2,4,8,1,[(1,3),(6,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 203 ⟨3,[(9,3)],9,2,4,10,1,[(1,3),(8,1),(1,3)]⟩ (.node 201 ⟨3,[(9,1)],9,2,4,10,1,[(1,3),(8,3),(1,1)]⟩ .leaf .leaf) .leaf)) (.node 211 ⟨3,[(11,3)],11,2,4,12,1,[(1,3),(10,1),(1,3)]⟩ (.node 209 ⟨3,[(11,1)],11,2,4,12,1,[(1,3),(10,3),(1,1)]⟩ (.node 207 ⟨3,[(10,3)],10,2,4,11,1,[(1,3),(9,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 213 ⟨3,[(12,1)],12,2,4,13,1,[(1,3),(11,3),(1,1)]⟩ .leaf .leaf))) (.node 3197 ⟨1,[(1,1),(2,1)],3,3,4,4,3,[(2,1),(1,3),(1,1)]⟩ (.node 3193 ⟨1,[(1,1),(1,1)],2,3,2,3,3,[(3,1)]⟩ (.node 219 ⟨3,[(13,3)],13,2,4,14,1,[(1,3),(12,1),(1,3)]⟩ (.node 217 ⟨3,[(13,1)],13,2,4,14,1,[(1,3),(12,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 3195 ⟨1,[(1,1),(1,3)],2,3,2,2,3,[(2,3)]⟩ .leaf .leaf)) (.node 3203 ⟨1,[(1,1),(3,3)],4,3,4,5,3,[(2,1),(2,1),(1,3)]⟩ (.node 3201 ⟨1,[(1,1),(3,1)],4,3,4,5,3,[(2,1),(2,3),(1,1)]⟩ (.node 3199 ⟨1,[(1,1),(2,3)],3,3,4,4,3,[(2,1),(1,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3205 ⟨1,[(1,1),(4,1)],5,3,4,6,3,[(2,1),(3,3),(1,1)]⟩ .leaf .leaf)))) (.node 3227 ⟨1,[(1,1),(9,3)],10,3,4,11,3,[(2,1),(8,1),(1,3)]⟩ (.node 3217 ⟨1,[(1,1),(7,1)],8,3,4,9,3,[(2,1),(6,3),(1,1)]⟩ (.node 3213 ⟨1,[(1,1),(6,1)],7,3,4,8,3,[(2,1),(5,3),(1,1)]⟩ (.node 3211 ⟨1,[(1,1),(5,3)],6,3,4,7,3,[(2,1),(4,1),(1,3)]⟩ (.node 3209 ⟨1,[(1,1),(5,1)],6,3,4,7,3,[(2,1),(4,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 3215 ⟨1,[(1,1),(6,3)],7,3,4,8,3,[(2,1),(5,1),(1,3)]⟩ .leaf .leaf)) (.node 3223 ⟨1,[(1,1),(8,3)],9,3,4,10,3,[(2,1),(7,1),(1,3)]⟩ (.node 3221 ⟨1,[(1,1),(8,1)],9,3,4,10,3,[(2,1),(7,3),(1,1)]⟩ (.node 3219 ⟨1,[(1,1),(7,3)],8,3,4,9,3,[(2,1),(6,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3225 ⟨1,[(1,1),(9,1)],10,3,4,11,3,[(2,1),(8,3),(1,1)]⟩ .leaf .leaf))) (.node 3237 ⟨1,[(1,1),(12,1)],13,3,4,14,3,[(2,1),(11,3),(1,1)]⟩ (.node 3233 ⟨1,[(1,1),(11,1)],12,3,4,13,3,[(2,1),(10,3),(1,1)]⟩ (.node 3231 ⟨1,[(1,1),(10,3)],11,3,4,12,3,[(2,1),(9,1),(1,3)]⟩ (.node 3229 ⟨1,[(1,1),(10,1)],11,3,4,12,3,[(2,1),(9,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 3235 ⟨1,[(1,1),(11,3)],12,3,4,13,3,[(2,1),(10,1),(1,3)]⟩ .leaf .leaf)) (.node 3243 ⟨1,[(1,1),(13,3)],14,3,4,15,3,[(2,1),(12,1),(1,3)]⟩ (.node 3241 ⟨1,[(1,1),(13,1)],14,3,4,15,3,[(2,1),(12,3),(1,1)]⟩ (.node 3239 ⟨1,[(1,1),(12,3)],13,3,4,14,3,[(2,1),(11,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3305 ⟨1,[(1,3),(1,1)],2,3,4,3,3,[(1,3),(1,3),(1,1)]⟩ .leaf .leaf)))))) (.node 4313 ⟨1,[(6,1),(1,1)],7,3,4,8,3,[(1,1),(5,3),(2,1)]⟩ (.node 3349 ⟨1,[(1,3),(12,1)],13,3,4,14,3,[(1,3),(12,3),(1,1)]⟩ (.node 3329 ⟨1,[(1,3),(7,1)],8,3,4,9,3,[(1,3),(7,3),(1,1)]⟩ (.node 3319 ⟨1,[(1,3),(4,3)],5,3,4,6,3,[(1,3),(4,1),(1,3)]⟩ (.node 3313 ⟨1,[(1,3),(3,1)],4,3,4,5,3,[(1,3),(3,3),(1,1)]⟩ (.node 3311 ⟨1,[(1,3),(2,3)],3,3,4,4,3,[(1,3),(2,1),(1,3)]⟩ (.node 3309 ⟨1,[(1,3),(2,1)],3,3,4,4,3,[(1,3),(2,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 3317 ⟨1,[(1,3),(4,1)],5,3,4,6,3,[(1,3),(4,3),(1,1)]⟩ (.node 3315 ⟨1,[(1,3),(3,3)],4,3,4,5,3,[(1,3),(3,1),(1,3)]⟩ .leaf .leaf) .leaf)) (.node 3325 ⟨1,[(1,3),(6,1)],7,3,4,8,3,[(1,3),(6,3),(1,1)]⟩ (.node 3323 ⟨1,[(1,3),(5,3)],6,3,4,7,3,[(1,3),(5,1),(1,3)]⟩ (.node 3321 ⟨1,[(1,3),(5,1)],6,3,4,7,3,[(1,3),(5,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 3327 ⟨1,[(1,3),(6,3)],7,3,4,8,3,[(1,3),(6,1),(1,3)]⟩ .leaf .leaf))) (.node 3339 ⟨1,[(1,3),(9,3)],10,3,4,11,3,[(1,3),(9,1),(1,3)]⟩ (.node 3335 ⟨1,[(1,3),(8,3)],9,3,4,10,3,[(1,3),(8,1),(1,3)]⟩ (.node 3333 ⟨1,[(1,3),(8,1)],9,3,4,10,3,[(1,3),(8,3),(1,1)]⟩ (.node 3331 ⟨1,[(1,3),(7,3)],8,3,4,9,3,[(1,3),(7,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3337 ⟨1,[(1,3),(9,1)],10,3,4,11,3,[(1,3),(9,3),(1,1)]⟩ .leaf .leaf)) (.node 3345 ⟨1,[(1,3),(11,1)],12,3,4,13,3,[(1,3),(11,3),(1,1)]⟩ (.node 3343 ⟨1,[(1,3),(10,3)],11,3,4,12,3,[(1,3),(10,1),(1,3)]⟩ (.node 3341 ⟨1,[(1,3),(10,1)],11,3,4,12,3,[(1,3),(10,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 3347 ⟨1,[(1,3),(11,3)],12,3,4,13,3,[(1,3),(11,1),(1,3)]⟩ .leaf .leaf)))) (.node 3753 ⟨1,[(3,3),(1,1)],4,3,4,4,3,[(1,1),(2,1),(1,1)]⟩ (.node 3419 ⟨1,[(2,1),(1,3)],3,3,4,3,3,[(1,1),(1,3),(1,3)]⟩ (.node 3355 ⟨1,[(1,3),(13,3)],14,3,4,15,3,[(1,3),(13,1),(1,3)]⟩ (.node 3353 ⟨1,[(1,3),(13,1)],14,3,4,15,3,[(1,3),(13,3),(1,1)]⟩ (.node 3351 ⟨1,[(1,3),(12,3)],13,3,4,14,3,[(1,3),(12,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3417 ⟨1,[(2,1),(1,1)],3,3,4,4,3,[(1,1),(1,3),(2,1)]⟩ .leaf .leaf)) (.node 3641 ⟨1,[(3,1),(1,1)],4,3,4,5,3,[(1,1),(2,3),(2,1)]⟩ (.node 3531 ⟨1,[(2,3),(1,3)],3,3,4,4,3,[(1,1),(1,1),(2,3)]⟩ (.node 3529 ⟨1,[(2,3),(1,1)],3,3,4,3,3,[(1,1),(1,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 3643 ⟨1,[(3,1),(1,3)],4,3,4,4,3,[(1,1),(2,3),(1,3)]⟩ .leaf .leaf))) (.node 3979 ⟨1,[(4,3),(1,3)],5,3,4,6,3,[(1,1),(3,1),(2,3)]⟩ (.node 3867 ⟨1,[(4,1),(1,3)],5,3,4,5,3,[(1,1),(3,3),(1,3)]⟩ (.node 3865 ⟨1,[(4,1),(1,1)],5,3,4,6,3,[(1,1),(3,3),(2,1)]⟩ (.node 3755 ⟨1,[(3,3),(1,3)],4,3,4,5,3,[(1,1),(2,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 3977 ⟨1,[(4,3),(1,1)],5,3,4,5,3,[(1,1),(3,1),(1,1)]⟩ .leaf .leaf)) (.node 4201 ⟨1,[(5,3),(1,1)],6,3,4,6,3,[(1,1),(4,1),(1,1)]⟩ (.node 4091 ⟨1,[(5,1),(1,3)],6,3,4,6,3,[(1,1),(4,3),(1,3)]⟩ (.node 4089 ⟨1,[(5,1),(1,1)],6,3,4,7,3,[(1,1),(4,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 4203 ⟨1,[(5,3),(1,3)],6,3,4,7,3,[(1,1),(4,1),(2,3)]⟩ .leaf .leaf))))) (.node 5435 ⟨1,[(11,1),(1,3)],12,3,4,12,3,[(1,1),(10,3),(1,3)]⟩ (.node 4875 ⟨1,[(8,3),(1,3)],9,3,4,10,3,[(1,1),(7,1),(2,3)]⟩ (.node 4649 ⟨1,[(7,3),(1,1)],8,3,4,8,3,[(1,1),(6,1),(1,1)]⟩ (.node 4427 ⟨1,[(6,3),(1,3)],7,3,4,8,3,[(1,1),(5,1),(2,3)]⟩ (.node 4425 ⟨1,[(6,3),(1,1)],7,3,4,7,3,[(1,1),(5,1),(1,1)]⟩ (.node 4315 ⟨1,[(6,1),(1,3)],7,3,4,7,3,[(1,1),(5,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 4539 ⟨1,[(7,1),(1,3)],8,3,4,8,3,[(1,1),(6,3),(1,3)]⟩ (.node 4537 ⟨1,[(7,1),(1,1)],8,3,4,9,3,[(1,1),(6,3),(2,1)]⟩ .leaf .leaf) .leaf)) (.node 4763 ⟨1,[(8,1),(1,3)],9,3,4,9,3,[(1,1),(7,3),(1,3)]⟩ (.node 4761 ⟨1,[(8,1),(1,1)],9,3,4,10,3,[(1,1),(7,3),(2,1)]⟩ (.node 4651 ⟨1,[(7,3),(1,3)],8,3,4,9,3,[(1,1),(6,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 4873 ⟨1,[(8,3),(1,1)],9,3,4,9,3,[(1,1),(7,1),(1,1)]⟩ .leaf .leaf))) (.node 5209 ⟨1,[(10,1),(1,1)],11,3,4,12,3,[(1,1),(9,3),(2,1)]⟩ (.node 5097 ⟨1,[(9,3),(1,1)],10,3,4,10,3,[(1,1),(8,1),(1,1)]⟩ (.node 4987 ⟨1,[(9,1),(1,3)],10,3,4,10,3,[(1,1),(8,3),(1,3)]⟩ (.node 4985 ⟨1,[(9,1),(1,1)],10,3,4,11,3,[(1,1),(8,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 5099 ⟨1,[(9,3),(1,3)],10,3,4,11,3,[(1,1),(8,1),(2,3)]⟩ .leaf .leaf)) (.node 5323 ⟨1,[(10,3),(1,3)],11,3,4,12,3,[(1,1),(9,1),(2,3)]⟩ (.node 5321 ⟨1,[(10,3),(1,1)],11,3,4,11,3,[(1,1),(9,1),(1,1)]⟩ (.node 5211 ⟨1,[(10,1),(1,3)],11,3,4,11,3,[(1,1),(9,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 5433 ⟨1,[(11,1),(1,1)],12,3,4,13,3,[(1,1),(10,3),(2,1)]⟩ .leaf .leaf)))) (.node 5995 ⟨1,[(13,3),(1,3)],14,3,4,15,3,[(1,1),(12,1),(2,3)]⟩ (.node 5769 ⟨1,[(12,3),(1,1)],13,3,4,13,3,[(1,1),(11,1),(1,1)]⟩ (.node 5657 ⟨1,[(12,1),(1,1)],13,3,4,14,3,[(1,1),(11,3),(2,1)]⟩ (.node 5547 ⟨1,[(11,3),(1,3)],12,3,4,13,3,[(1,1),(10,1),(2,3)]⟩ (.node 5545 ⟨1,[(11,3),(1,1)],12,3,4,12,3,[(1,1),(10,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 5659 ⟨1,[(12,1),(1,3)],13,3,4,13,3,[(1,1),(11,3),(1,3)]⟩ .leaf .leaf)) (.node 5883 ⟨1,[(13,1),(1,3)],14,3,4,14,3,[(1,1),(12,3),(1,3)]⟩ (.node 5881 ⟨1,[(13,1),(1,1)],14,3,4,15,3,[(1,1),(12,3),(2,1)]⟩ (.node 5771 ⟨1,[(12,3),(1,3)],13,3,4,14,3,[(1,1),(11,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 5993 ⟨1,[(13,3),(1,1)],14,3,4,14,3,[(1,1),(12,1),(1,1)]⟩ .leaf .leaf))) (.node 9473 ⟨3,[(1,1),(3,1)],4,3,4,5,1,[(1,1),(3,3),(1,1)]⟩ (.node 9469 ⟨3,[(1,1),(2,1)],3,3,4,4,1,[(1,1),(2,3),(1,1)]⟩ (.node 9467 ⟨3,[(1,1),(1,3)],2,3,4,3,1,[(1,1),(1,1),(1,3)]⟩ (.node 9465 ⟨3,[(1,1),(1,1)],2,3,4,3,1,[(1,1),(1,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 9471 ⟨3,[(1,1),(2,3)],3,3,4,4,1,[(1,1),(2,1),(1,3)]⟩ .leaf .leaf)) (.node 9479 ⟨3,[(1,1),(4,3)],5,3,4,6,1,[(1,1),(4,1),(1,3)]⟩ (.node 9477 ⟨3,[(1,1),(4,1)],5,3,4,6,1,[(1,1),(4,3),(1,1)]⟩ (.node 9475 ⟨3,[(1,1),(3,3)],4,3,4,5,1,[(1,1),(3,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 9481 ⟨3,[(1,1),(5,1)],6,3,4,7,1,[(1,1),(5,3),(1,1)]⟩ .leaf .leaf)))))))
private def btW5UpReg1_L_R : TUpBst := (.node 11819 ⟨3,[(11,3),(1,3)],12,3,4,13,1,[(1,3),(10,1),(2,3)]⟩ (.node 9625 ⟨3,[(1,3),(13,1)],14,3,4,15,1,[(2,3),(12,3),(1,1)]⟩ (.node 9585 ⟨3,[(1,3),(3,1)],4,3,4,5,1,[(2,3),(2,3),(1,1)]⟩ (.node 9505 ⟨3,[(1,1),(11,1)],12,3,4,13,1,[(1,1),(11,3),(1,1)]⟩ (.node 9495 ⟨3,[(1,1),(8,3)],9,3,4,10,1,[(1,1),(8,1),(1,3)]⟩ (.node 9489 ⟨3,[(1,1),(7,1)],8,3,4,9,1,[(1,1),(7,3),(1,1)]⟩ (.node 9487 ⟨3,[(1,1),(6,3)],7,3,4,8,1,[(1,1),(6,1),(1,3)]⟩ (.node 9485 ⟨3,[(1,1),(6,1)],7,3,4,8,1,[(1,1),(6,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 9493 ⟨3,[(1,1),(8,1)],9,3,4,10,1,[(1,1),(8,3),(1,1)]⟩ (.node 9491 ⟨3,[(1,1),(7,3)],8,3,4,9,1,[(1,1),(7,1),(1,3)]⟩ .leaf .leaf) .leaf)) (.node 9501 ⟨3,[(1,1),(10,1)],11,3,4,12,1,[(1,1),(10,3),(1,1)]⟩ (.node 9499 ⟨3,[(1,1),(9,3)],10,3,4,11,1,[(1,1),(9,1),(1,3)]⟩ (.node 9497 ⟨3,[(1,1),(9,1)],10,3,4,11,1,[(1,1),(9,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 9503 ⟨3,[(1,1),(10,3)],11,3,4,12,1,[(1,1),(10,1),(1,3)]⟩ .leaf .leaf))) (.node 9515 ⟨3,[(1,1),(13,3)],14,3,4,15,1,[(1,1),(13,1),(1,3)]⟩ (.node 9511 ⟨3,[(1,1),(12,3)],13,3,4,14,1,[(1,1),(12,1),(1,3)]⟩ (.node 9509 ⟨3,[(1,1),(12,1)],13,3,4,14,1,[(1,1),(12,3),(1,1)]⟩ (.node 9507 ⟨3,[(1,1),(11,3)],12,3,4,13,1,[(1,1),(11,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 9513 ⟨3,[(1,1),(13,1)],14,3,4,15,1,[(1,1),(13,3),(1,1)]⟩ .leaf .leaf)) (.node 9581 ⟨3,[(1,3),(2,1)],3,3,4,4,1,[(2,3),(1,3),(1,1)]⟩ (.node 9579 ⟨3,[(1,3),(1,3)],2,3,2,3,1,[(3,3)]⟩ (.node 9577 ⟨3,[(1,3),(1,1)],2,3,2,2,1,[(2,1)]⟩ .leaf .leaf) .leaf) (.node 9583 ⟨3,[(1,3),(2,3)],3,3,4,4,1,[(2,3),(1,1),(1,3)]⟩ .leaf .leaf)))) (.node 9605 ⟨3,[(1,3),(8,1)],9,3,4,10,1,[(2,3),(7,3),(1,1)]⟩ (.node 9595 ⟨3,[(1,3),(5,3)],6,3,4,7,1,[(2,3),(4,1),(1,3)]⟩ (.node 9591 ⟨3,[(1,3),(4,3)],5,3,4,6,1,[(2,3),(3,1),(1,3)]⟩ (.node 9589 ⟨3,[(1,3),(4,1)],5,3,4,6,1,[(2,3),(3,3),(1,1)]⟩ (.node 9587 ⟨3,[(1,3),(3,3)],4,3,4,5,1,[(2,3),(2,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 9593 ⟨3,[(1,3),(5,1)],6,3,4,7,1,[(2,3),(4,3),(1,1)]⟩ .leaf .leaf)) (.node 9601 ⟨3,[(1,3),(7,1)],8,3,4,9,1,[(2,3),(6,3),(1,1)]⟩ (.node 9599 ⟨3,[(1,3),(6,3)],7,3,4,8,1,[(2,3),(5,1),(1,3)]⟩ (.node 9597 ⟨3,[(1,3),(6,1)],7,3,4,8,1,[(2,3),(5,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 9603 ⟨3,[(1,3),(7,3)],8,3,4,9,1,[(2,3),(6,1),(1,3)]⟩ .leaf .leaf))) (.node 9615 ⟨3,[(1,3),(10,3)],11,3,4,12,1,[(2,3),(9,1),(1,3)]⟩ (.node 9611 ⟨3,[(1,3),(9,3)],10,3,4,11,1,[(2,3),(8,1),(1,3)]⟩ (.node 9609 ⟨3,[(1,3),(9,1)],10,3,4,11,1,[(2,3),(8,3),(1,1)]⟩ (.node 9607 ⟨3,[(1,3),(8,3)],9,3,4,10,1,[(2,3),(7,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 9613 ⟨3,[(1,3),(10,1)],11,3,4,12,1,[(2,3),(9,3),(1,1)]⟩ .leaf .leaf)) (.node 9621 ⟨3,[(1,3),(12,1)],13,3,4,14,1,[(2,3),(11,3),(1,1)]⟩ (.node 9619 ⟨3,[(1,3),(11,3)],12,3,4,13,1,[(2,3),(10,1),(1,3)]⟩ (.node 9617 ⟨3,[(1,3),(11,1)],12,3,4,13,1,[(2,3),(10,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 9623 ⟨3,[(1,3),(12,3)],13,3,4,14,1,[(2,3),(11,1),(1,3)]⟩ .leaf .leaf))))) (.node 10699 ⟨3,[(6,3),(1,3)],7,3,4,8,1,[(1,3),(5,1),(2,3)]⟩ (.node 10139 ⟨3,[(4,1),(1,3)],5,3,4,5,1,[(1,3),(3,3),(1,3)]⟩ (.node 9913 ⟨3,[(3,1),(1,1)],4,3,4,5,1,[(1,3),(2,3),(2,1)]⟩ (.node 9691 ⟨3,[(2,1),(1,3)],3,3,4,3,1,[(1,3),(1,3),(1,3)]⟩ (.node 9689 ⟨3,[(2,1),(1,1)],3,3,4,4,1,[(1,3),(1,3),(2,1)]⟩ (.node 9627 ⟨3,[(1,3),(13,3)],14,3,4,15,1,[(2,3),(12,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 9803 ⟨3,[(2,3),(1,3)],3,3,4,4,1,[(1,3),(1,1),(2,3)]⟩ (.node 9801 ⟨3,[(2,3),(1,1)],3,3,4,3,1,[(1,3),(1,1),(1,1)]⟩ .leaf .leaf) .leaf)) (.node 10027 ⟨3,[(3,3),(1,3)],4,3,4,5,1,[(1,3),(2,1),(2,3)]⟩ (.node 10025 ⟨3,[(3,3),(1,1)],4,3,4,4,1,[(1,3),(2,1),(1,1)]⟩ (.node 9915 ⟨3,[(3,1),(1,3)],4,3,4,4,1,[(1,3),(2,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 10137 ⟨3,[(4,1),(1,1)],5,3,4,6,1,[(1,3),(3,3),(2,1)]⟩ .leaf .leaf))) (.node 10473 ⟨3,[(5,3),(1,1)],6,3,4,6,1,[(1,3),(4,1),(1,1)]⟩ (.node 10361 ⟨3,[(5,1),(1,1)],6,3,4,7,1,[(1,3),(4,3),(2,1)]⟩ (.node 10251 ⟨3,[(4,3),(1,3)],5,3,4,6,1,[(1,3),(3,1),(2,3)]⟩ (.node 10249 ⟨3,[(4,3),(1,1)],5,3,4,5,1,[(1,3),(3,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 10363 ⟨3,[(5,1),(1,3)],6,3,4,6,1,[(1,3),(4,3),(1,3)]⟩ .leaf .leaf)) (.node 10587 ⟨3,[(6,1),(1,3)],7,3,4,7,1,[(1,3),(5,3),(1,3)]⟩ (.node 10585 ⟨3,[(6,1),(1,1)],7,3,4,8,1,[(1,3),(5,3),(2,1)]⟩ (.node 10475 ⟨3,[(5,3),(1,3)],6,3,4,7,1,[(1,3),(4,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 10697 ⟨3,[(6,3),(1,1)],7,3,4,7,1,[(1,3),(5,1),(1,1)]⟩ .leaf .leaf)))) (.node 11259 ⟨3,[(9,1),(1,3)],10,3,4,10,1,[(1,3),(8,3),(1,3)]⟩ (.node 11033 ⟨3,[(8,1),(1,1)],9,3,4,10,1,[(1,3),(7,3),(2,1)]⟩ (.node 10921 ⟨3,[(7,3),(1,1)],8,3,4,8,1,[(1,3),(6,1),(1,1)]⟩ (.node 10811 ⟨3,[(7,1),(1,3)],8,3,4,8,1,[(1,3),(6,3),(1,3)]⟩ (.node 10809 ⟨3,[(7,1),(1,1)],8,3,4,9,1,[(1,3),(6,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 10923 ⟨3,[(7,3),(1,3)],8,3,4,9,1,[(1,3),(6,1),(2,3)]⟩ .leaf .leaf)) (.node 11147 ⟨3,[(8,3),(1,3)],9,3,4,10,1,[(1,3),(7,1),(2,3)]⟩ (.node 11145 ⟨3,[(8,3),(1,1)],9,3,4,9,1,[(1,3),(7,1),(1,1)]⟩ (.node 11035 ⟨3,[(8,1),(1,3)],9,3,4,9,1,[(1,3),(7,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 11257 ⟨3,[(9,1),(1,1)],10,3,4,11,1,[(1,3),(8,3),(2,1)]⟩ .leaf .leaf))) (.node 11593 ⟨3,[(10,3),(1,1)],11,3,4,11,1,[(1,3),(9,1),(1,1)]⟩ (.node 11481 ⟨3,[(10,1),(1,1)],11,3,4,12,1,[(1,3),(9,3),(2,1)]⟩ (.node 11371 ⟨3,[(9,3),(1,3)],10,3,4,11,1,[(1,3),(8,1),(2,3)]⟩ (.node 11369 ⟨3,[(9,3),(1,1)],10,3,4,10,1,[(1,3),(8,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 11483 ⟨3,[(10,1),(1,3)],11,3,4,11,1,[(1,3),(9,3),(1,3)]⟩ .leaf .leaf)) (.node 11707 ⟨3,[(11,1),(1,3)],12,3,4,12,1,[(1,3),(10,3),(1,3)]⟩ (.node 11705 ⟨3,[(11,1),(1,1)],12,3,4,13,1,[(1,3),(10,3),(2,1)]⟩ (.node 11595 ⟨3,[(10,3),(1,3)],11,3,4,12,1,[(1,3),(9,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 11817 ⟨3,[(11,3),(1,1)],12,3,4,12,1,[(1,3),(10,1),(1,1)]⟩ .leaf .leaf)))))) (.node 178933 ⟨1,[(1,1),(1,3),(4,1)],6,4,4,7,3,[(2,3),(4,3),(1,1)]⟩ (.node 178833 ⟨1,[(1,1),(1,1),(7,1)],9,4,4,10,3,[(3,1),(6,3),(1,1)]⟩ (.node 178813 ⟨1,[(1,1),(1,1),(2,1)],4,4,4,5,3,[(3,1),(1,3),(1,1)]⟩ (.node 12155 ⟨3,[(13,1),(1,3)],14,3,4,14,1,[(1,3),(12,3),(1,3)]⟩ (.node 12041 ⟨3,[(12,3),(1,1)],13,3,4,13,1,[(1,3),(11,1),(1,1)]⟩ (.node 11931 ⟨3,[(12,1),(1,3)],13,3,4,13,1,[(1,3),(11,3),(1,3)]⟩ (.node 11929 ⟨3,[(12,1),(1,1)],13,3,4,14,1,[(1,3),(11,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 12153 ⟨3,[(13,1),(1,1)],14,3,4,15,1,[(1,3),(12,3),(2,1)]⟩ (.node 12043 ⟨3,[(12,3),(1,3)],13,3,4,14,1,[(1,3),(11,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 178809 ⟨1,[(1,1),(1,1),(1,1)],3,4,2,4,3,[(4,1)]⟩ (.node 12267 ⟨3,[(13,3),(1,3)],14,3,4,15,1,[(1,3),(12,1),(2,3)]⟩ (.node 12265 ⟨3,[(13,3),(1,1)],14,3,4,14,1,[(1,3),(12,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 178811 ⟨1,[(1,1),(1,1),(1,3)],3,4,2,3,3,[(3,3)]⟩ .leaf .leaf))) (.node 178823 ⟨1,[(1,1),(1,1),(4,3)],6,4,4,7,3,[(3,1),(3,1),(1,3)]⟩ (.node 178819 ⟨1,[(1,1),(1,1),(3,3)],5,4,4,6,3,[(3,1),(2,1),(1,3)]⟩ (.node 178817 ⟨1,[(1,1),(1,1),(3,1)],5,4,4,6,3,[(3,1),(2,3),(1,1)]⟩ (.node 178815 ⟨1,[(1,1),(1,1),(2,3)],4,4,4,5,3,[(3,1),(1,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 178821 ⟨1,[(1,1),(1,1),(4,1)],6,4,4,7,3,[(3,1),(3,3),(1,1)]⟩ .leaf .leaf)) (.node 178829 ⟨1,[(1,1),(1,1),(6,1)],8,4,4,9,3,[(3,1),(5,3),(1,1)]⟩ (.node 178827 ⟨1,[(1,1),(1,1),(5,3)],7,4,4,8,3,[(3,1),(4,1),(1,3)]⟩ (.node 178825 ⟨1,[(1,1),(1,1),(5,1)],7,4,4,8,3,[(3,1),(4,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 178831 ⟨1,[(1,1),(1,1),(6,3)],8,4,4,9,3,[(3,1),(5,1),(1,3)]⟩ .leaf .leaf)))) (.node 178853 ⟨1,[(1,1),(1,1),(12,1)],14,4,4,15,3,[(3,1),(11,3),(1,1)]⟩ (.node 178843 ⟨1,[(1,1),(1,1),(9,3)],11,4,4,12,3,[(3,1),(8,1),(1,3)]⟩ (.node 178839 ⟨1,[(1,1),(1,1),(8,3)],10,4,4,11,3,[(3,1),(7,1),(1,3)]⟩ (.node 178837 ⟨1,[(1,1),(1,1),(8,1)],10,4,4,11,3,[(3,1),(7,3),(1,1)]⟩ (.node 178835 ⟨1,[(1,1),(1,1),(7,3)],9,4,4,10,3,[(3,1),(6,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 178841 ⟨1,[(1,1),(1,1),(9,1)],11,4,4,12,3,[(3,1),(8,3),(1,1)]⟩ .leaf .leaf)) (.node 178849 ⟨1,[(1,1),(1,1),(11,1)],13,4,4,14,3,[(3,1),(10,3),(1,1)]⟩ (.node 178847 ⟨1,[(1,1),(1,1),(10,3)],12,4,4,13,3,[(3,1),(9,1),(1,3)]⟩ (.node 178845 ⟨1,[(1,1),(1,1),(10,1)],12,4,4,13,3,[(3,1),(9,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 178851 ⟨1,[(1,1),(1,1),(11,3)],13,4,4,14,3,[(3,1),(10,1),(1,3)]⟩ .leaf .leaf))) (.node 178923 ⟨1,[(1,1),(1,3),(1,3)],3,4,4,4,3,[(2,3),(1,1),(1,3)]⟩ (.node 178859 ⟨1,[(1,1),(1,1),(13,3)],15,4,4,16,3,[(3,1),(12,1),(1,3)]⟩ (.node 178857 ⟨1,[(1,1),(1,1),(13,1)],15,4,4,16,3,[(3,1),(12,3),(1,1)]⟩ (.node 178855 ⟨1,[(1,1),(1,1),(12,3)],14,4,4,15,3,[(3,1),(11,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 178921 ⟨1,[(1,1),(1,3),(1,1)],3,4,4,4,3,[(2,3),(1,3),(1,1)]⟩ .leaf .leaf)) (.node 178929 ⟨1,[(1,1),(1,3),(3,1)],5,4,4,6,3,[(2,3),(3,3),(1,1)]⟩ (.node 178927 ⟨1,[(1,1),(1,3),(2,3)],4,4,4,5,3,[(2,3),(2,1),(1,3)]⟩ (.node 178925 ⟨1,[(1,1),(1,3),(2,1)],4,4,4,5,3,[(2,3),(2,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 178931 ⟨1,[(1,1),(1,3),(3,3)],5,4,4,6,3,[(2,3),(3,1),(1,3)]⟩ .leaf .leaf))))) (.node 179035 ⟨1,[(1,1),(2,1),(1,3)],4,4,4,4,3,[(2,1),(1,3),(1,3)]⟩ (.node 178955 ⟨1,[(1,1),(1,3),(9,3)],11,4,4,12,3,[(2,3),(9,1),(1,3)]⟩ (.node 178945 ⟨1,[(1,1),(1,3),(7,1)],9,4,4,10,3,[(2,3),(7,3),(1,1)]⟩ (.node 178939 ⟨1,[(1,1),(1,3),(5,3)],7,4,4,8,3,[(2,3),(5,1),(1,3)]⟩ (.node 178937 ⟨1,[(1,1),(1,3),(5,1)],7,4,4,8,3,[(2,3),(5,3),(1,1)]⟩ (.node 178935 ⟨1,[(1,1),(1,3),(4,3)],6,4,4,7,3,[(2,3),(4,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 178943 ⟨1,[(1,1),(1,3),(6,3)],8,4,4,9,3,[(2,3),(6,1),(1,3)]⟩ (.node 178941 ⟨1,[(1,1),(1,3),(6,1)],8,4,4,9,3,[(2,3),(6,3),(1,1)]⟩ .leaf .leaf) .leaf)) (.node 178951 ⟨1,[(1,1),(1,3),(8,3)],10,4,4,11,3,[(2,3),(8,1),(1,3)]⟩ (.node 178949 ⟨1,[(1,1),(1,3),(8,1)],10,4,4,11,3,[(2,3),(8,3),(1,1)]⟩ (.node 178947 ⟨1,[(1,1),(1,3),(7,3)],9,4,4,10,3,[(2,3),(7,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 178953 ⟨1,[(1,1),(1,3),(9,1)],11,4,4,12,3,[(2,3),(9,3),(1,1)]⟩ .leaf .leaf))) (.node 178965 ⟨1,[(1,1),(1,3),(12,1)],14,4,4,15,3,[(2,3),(12,3),(1,1)]⟩ (.node 178961 ⟨1,[(1,1),(1,3),(11,1)],13,4,4,14,3,[(2,3),(11,3),(1,1)]⟩ (.node 178959 ⟨1,[(1,1),(1,3),(10,3)],12,4,4,13,3,[(2,3),(10,1),(1,3)]⟩ (.node 178957 ⟨1,[(1,1),(1,3),(10,1)],12,4,4,13,3,[(2,3),(10,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 178963 ⟨1,[(1,1),(1,3),(11,3)],13,4,4,14,3,[(2,3),(11,1),(1,3)]⟩ .leaf .leaf)) (.node 178971 ⟨1,[(1,1),(1,3),(13,3)],15,4,4,16,3,[(2,3),(13,1),(1,3)]⟩ (.node 178969 ⟨1,[(1,1),(1,3),(13,1)],15,4,4,16,3,[(2,3),(13,3),(1,1)]⟩ (.node 178967 ⟨1,[(1,1),(1,3),(12,3)],14,4,4,15,3,[(2,3),(12,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 179033 ⟨1,[(1,1),(2,1),(1,1)],4,4,4,5,3,[(2,1),(1,3),(2,1)]⟩ .leaf .leaf)))) (.node 179595 ⟨1,[(1,1),(4,3),(1,3)],6,4,4,7,3,[(2,1),(3,1),(2,3)]⟩ (.node 179369 ⟨1,[(1,1),(3,3),(1,1)],5,4,4,5,3,[(2,1),(2,1),(1,1)]⟩ (.node 179257 ⟨1,[(1,1),(3,1),(1,1)],5,4,4,6,3,[(2,1),(2,3),(2,1)]⟩ (.node 179147 ⟨1,[(1,1),(2,3),(1,3)],4,4,4,5,3,[(2,1),(1,1),(2,3)]⟩ (.node 179145 ⟨1,[(1,1),(2,3),(1,1)],4,4,4,4,3,[(2,1),(1,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 179259 ⟨1,[(1,1),(3,1),(1,3)],5,4,4,5,3,[(2,1),(2,3),(1,3)]⟩ .leaf .leaf)) (.node 179483 ⟨1,[(1,1),(4,1),(1,3)],6,4,4,6,3,[(2,1),(3,3),(1,3)]⟩ (.node 179481 ⟨1,[(1,1),(4,1),(1,1)],6,4,4,7,3,[(2,1),(3,3),(2,1)]⟩ (.node 179371 ⟨1,[(1,1),(3,3),(1,3)],5,4,4,6,3,[(2,1),(2,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 179593 ⟨1,[(1,1),(4,3),(1,1)],6,4,4,6,3,[(2,1),(3,1),(1,1)]⟩ .leaf .leaf))) (.node 179929 ⟨1,[(1,1),(6,1),(1,1)],8,4,4,9,3,[(2,1),(5,3),(2,1)]⟩ (.node 179817 ⟨1,[(1,1),(5,3),(1,1)],7,4,4,7,3,[(2,1),(4,1),(1,1)]⟩ (.node 179707 ⟨1,[(1,1),(5,1),(1,3)],7,4,4,7,3,[(2,1),(4,3),(1,3)]⟩ (.node 179705 ⟨1,[(1,1),(5,1),(1,1)],7,4,4,8,3,[(2,1),(4,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 179819 ⟨1,[(1,1),(5,3),(1,3)],7,4,4,8,3,[(2,1),(4,1),(2,3)]⟩ .leaf .leaf)) (.node 180043 ⟨1,[(1,1),(6,3),(1,3)],8,4,4,9,3,[(2,1),(5,1),(2,3)]⟩ (.node 180041 ⟨1,[(1,1),(6,3),(1,1)],8,4,4,8,3,[(2,1),(5,1),(1,1)]⟩ (.node 179931 ⟨1,[(1,1),(6,1),(1,3)],8,4,4,8,3,[(2,1),(5,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 180153 ⟨1,[(1,1),(7,1),(1,1)],9,4,4,10,3,[(2,1),(6,3),(2,1)]⟩ .leaf .leaf)))))))
private def btW5UpReg1_R_L : TUpBst := (.node 197739 ⟨1,[(2,3),(1,3),(1,3)],4,4,4,5,3,[(1,1),(1,1),(3,3)]⟩ (.node 185865 ⟨1,[(1,3),(4,3),(1,1)],6,4,4,6,3,[(1,3),(4,1),(1,1)]⟩ (.node 181385 ⟨1,[(1,1),(12,3),(1,1)],14,4,4,14,3,[(2,1),(11,1),(1,1)]⟩ (.node 180825 ⟨1,[(1,1),(10,1),(1,1)],12,4,4,13,3,[(2,1),(9,3),(2,1)]⟩ (.node 180491 ⟨1,[(1,1),(8,3),(1,3)],10,4,4,11,3,[(2,1),(7,1),(2,3)]⟩ (.node 180377 ⟨1,[(1,1),(8,1),(1,1)],10,4,4,11,3,[(2,1),(7,3),(2,1)]⟩ (.node 180267 ⟨1,[(1,1),(7,3),(1,3)],9,4,4,10,3,[(2,1),(6,1),(2,3)]⟩ (.node 180265 ⟨1,[(1,1),(7,3),(1,1)],9,4,4,9,3,[(2,1),(6,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 180489 ⟨1,[(1,1),(8,3),(1,1)],10,4,4,10,3,[(2,1),(7,1),(1,1)]⟩ (.node 180379 ⟨1,[(1,1),(8,1),(1,3)],10,4,4,10,3,[(2,1),(7,3),(1,3)]⟩ .leaf .leaf) .leaf)) (.node 180713 ⟨1,[(1,1),(9,3),(1,1)],11,4,4,11,3,[(2,1),(8,1),(1,1)]⟩ (.node 180603 ⟨1,[(1,1),(9,1),(1,3)],11,4,4,11,3,[(2,1),(8,3),(1,3)]⟩ (.node 180601 ⟨1,[(1,1),(9,1),(1,1)],11,4,4,12,3,[(2,1),(8,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 180715 ⟨1,[(1,1),(9,3),(1,3)],11,4,4,12,3,[(2,1),(8,1),(2,3)]⟩ .leaf .leaf))) (.node 181051 ⟨1,[(1,1),(11,1),(1,3)],13,4,4,13,3,[(2,1),(10,3),(1,3)]⟩ (.node 180939 ⟨1,[(1,1),(10,3),(1,3)],12,4,4,13,3,[(2,1),(9,1),(2,3)]⟩ (.node 180937 ⟨1,[(1,1),(10,3),(1,1)],12,4,4,12,3,[(2,1),(9,1),(1,1)]⟩ (.node 180827 ⟨1,[(1,1),(10,1),(1,3)],12,4,4,12,3,[(2,1),(9,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 181049 ⟨1,[(1,1),(11,1),(1,1)],13,4,4,14,3,[(2,1),(10,3),(2,1)]⟩ .leaf .leaf)) (.node 181273 ⟨1,[(1,1),(12,1),(1,1)],14,4,4,15,3,[(2,1),(11,3),(2,1)]⟩ (.node 181163 ⟨1,[(1,1),(11,3),(1,3)],13,4,4,14,3,[(2,1),(10,1),(2,3)]⟩ (.node 181161 ⟨1,[(1,1),(11,3),(1,1)],13,4,4,13,3,[(2,1),(10,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 181275 ⟨1,[(1,1),(12,1),(1,3)],14,4,4,14,3,[(2,1),(11,3),(1,3)]⟩ .leaf .leaf)))) (.node 185305 ⟨1,[(1,3),(2,1),(1,1)],4,4,4,5,3,[(1,3),(2,3),(2,1)]⟩ (.node 181611 ⟨1,[(1,1),(13,3),(1,3)],15,4,4,16,3,[(2,1),(12,1),(2,3)]⟩ (.node 181499 ⟨1,[(1,1),(13,1),(1,3)],15,4,4,15,3,[(2,1),(12,3),(1,3)]⟩ (.node 181497 ⟨1,[(1,1),(13,1),(1,1)],15,4,4,16,3,[(2,1),(12,3),(2,1)]⟩ (.node 181387 ⟨1,[(1,1),(12,3),(1,3)],14,4,4,15,3,[(2,1),(11,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 181609 ⟨1,[(1,1),(13,3),(1,1)],15,4,4,15,3,[(2,1),(12,1),(1,1)]⟩ .leaf .leaf)) (.node 185193 ⟨1,[(1,3),(1,3),(1,1)],3,4,4,3,3,[(1,3),(1,1),(1,1)]⟩ (.node 185083 ⟨1,[(1,3),(1,1),(1,3)],3,4,4,3,3,[(1,3),(1,3),(1,3)]⟩ (.node 185081 ⟨1,[(1,3),(1,1),(1,1)],3,4,4,4,3,[(1,3),(1,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 185195 ⟨1,[(1,3),(1,3),(1,3)],3,4,4,4,3,[(1,3),(1,1),(2,3)]⟩ .leaf .leaf))) (.node 185531 ⟨1,[(1,3),(3,1),(1,3)],5,4,4,5,3,[(1,3),(3,3),(1,3)]⟩ (.node 185419 ⟨1,[(1,3),(2,3),(1,3)],4,4,4,5,3,[(1,3),(2,1),(2,3)]⟩ (.node 185417 ⟨1,[(1,3),(2,3),(1,1)],4,4,4,4,3,[(1,3),(2,1),(1,1)]⟩ (.node 185307 ⟨1,[(1,3),(2,1),(1,3)],4,4,4,4,3,[(1,3),(2,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 185529 ⟨1,[(1,3),(3,1),(1,1)],5,4,4,6,3,[(1,3),(3,3),(2,1)]⟩ .leaf .leaf)) (.node 185753 ⟨1,[(1,3),(4,1),(1,1)],6,4,4,7,3,[(1,3),(4,3),(2,1)]⟩ (.node 185643 ⟨1,[(1,3),(3,3),(1,3)],5,4,4,6,3,[(1,3),(3,1),(2,3)]⟩ (.node 185641 ⟨1,[(1,3),(3,3),(1,1)],5,4,4,5,3,[(1,3),(3,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 185755 ⟨1,[(1,3),(4,1),(1,3)],6,4,4,6,3,[(1,3),(4,3),(1,3)]⟩ .leaf .leaf))))) (.node 186987 ⟨1,[(1,3),(9,3),(1,3)],11,4,4,12,3,[(1,3),(9,1),(2,3)]⟩ (.node 186427 ⟨1,[(1,3),(7,1),(1,3)],9,4,4,9,3,[(1,3),(7,3),(1,3)]⟩ (.node 186201 ⟨1,[(1,3),(6,1),(1,1)],8,4,4,9,3,[(1,3),(6,3),(2,1)]⟩ (.node 185979 ⟨1,[(1,3),(5,1),(1,3)],7,4,4,7,3,[(1,3),(5,3),(1,3)]⟩ (.node 185977 ⟨1,[(1,3),(5,1),(1,1)],7,4,4,8,3,[(1,3),(5,3),(2,1)]⟩ (.node 185867 ⟨1,[(1,3),(4,3),(1,3)],6,4,4,7,3,[(1,3),(4,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 186091 ⟨1,[(1,3),(5,3),(1,3)],7,4,4,8,3,[(1,3),(5,1),(2,3)]⟩ (.node 186089 ⟨1,[(1,3),(5,3),(1,1)],7,4,4,7,3,[(1,3),(5,1),(1,1)]⟩ .leaf .leaf) .leaf)) (.node 186315 ⟨1,[(1,3),(6,3),(1,3)],8,4,4,9,3,[(1,3),(6,1),(2,3)]⟩ (.node 186313 ⟨1,[(1,3),(6,3),(1,1)],8,4,4,8,3,[(1,3),(6,1),(1,1)]⟩ (.node 186203 ⟨1,[(1,3),(6,1),(1,3)],8,4,4,8,3,[(1,3),(6,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 186425 ⟨1,[(1,3),(7,1),(1,1)],9,4,4,10,3,[(1,3),(7,3),(2,1)]⟩ .leaf .leaf))) (.node 186761 ⟨1,[(1,3),(8,3),(1,1)],10,4,4,10,3,[(1,3),(8,1),(1,1)]⟩ (.node 186649 ⟨1,[(1,3),(8,1),(1,1)],10,4,4,11,3,[(1,3),(8,3),(2,1)]⟩ (.node 186539 ⟨1,[(1,3),(7,3),(1,3)],9,4,4,10,3,[(1,3),(7,1),(2,3)]⟩ (.node 186537 ⟨1,[(1,3),(7,3),(1,1)],9,4,4,9,3,[(1,3),(7,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 186651 ⟨1,[(1,3),(8,1),(1,3)],10,4,4,10,3,[(1,3),(8,3),(1,3)]⟩ .leaf .leaf)) (.node 186875 ⟨1,[(1,3),(9,1),(1,3)],11,4,4,11,3,[(1,3),(9,3),(1,3)]⟩ (.node 186873 ⟨1,[(1,3),(9,1),(1,1)],11,4,4,12,3,[(1,3),(9,3),(2,1)]⟩ (.node 186763 ⟨1,[(1,3),(8,3),(1,3)],10,4,4,11,3,[(1,3),(8,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 186985 ⟨1,[(1,3),(9,3),(1,1)],11,4,4,11,3,[(1,3),(9,1),(1,1)]⟩ .leaf .leaf)))) (.node 187547 ⟨1,[(1,3),(12,1),(1,3)],14,4,4,14,3,[(1,3),(12,3),(1,3)]⟩ (.node 187321 ⟨1,[(1,3),(11,1),(1,1)],13,4,4,14,3,[(1,3),(11,3),(2,1)]⟩ (.node 187209 ⟨1,[(1,3),(10,3),(1,1)],12,4,4,12,3,[(1,3),(10,1),(1,1)]⟩ (.node 187099 ⟨1,[(1,3),(10,1),(1,3)],12,4,4,12,3,[(1,3),(10,3),(1,3)]⟩ (.node 187097 ⟨1,[(1,3),(10,1),(1,1)],12,4,4,13,3,[(1,3),(10,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 187211 ⟨1,[(1,3),(10,3),(1,3)],12,4,4,13,3,[(1,3),(10,1),(2,3)]⟩ .leaf .leaf)) (.node 187435 ⟨1,[(1,3),(11,3),(1,3)],13,4,4,14,3,[(1,3),(11,1),(2,3)]⟩ (.node 187433 ⟨1,[(1,3),(11,3),(1,1)],13,4,4,13,3,[(1,3),(11,1),(1,1)]⟩ (.node 187323 ⟨1,[(1,3),(11,1),(1,3)],13,4,4,13,3,[(1,3),(11,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 187545 ⟨1,[(1,3),(12,1),(1,1)],14,4,4,15,3,[(1,3),(12,3),(2,1)]⟩ .leaf .leaf))) (.node 187881 ⟨1,[(1,3),(13,3),(1,1)],15,4,4,15,3,[(1,3),(13,1),(1,1)]⟩ (.node 187769 ⟨1,[(1,3),(13,1),(1,1)],15,4,4,16,3,[(1,3),(13,3),(2,1)]⟩ (.node 187659 ⟨1,[(1,3),(12,3),(1,3)],14,4,4,15,3,[(1,3),(12,1),(2,3)]⟩ (.node 187657 ⟨1,[(1,3),(12,3),(1,1)],14,4,4,14,3,[(1,3),(12,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 187771 ⟨1,[(1,3),(13,1),(1,3)],15,4,4,15,3,[(1,3),(13,3),(1,3)]⟩ .leaf .leaf)) (.node 191355 ⟨1,[(2,1),(1,1),(1,3)],4,4,4,4,3,[(1,1),(1,3),(2,3)]⟩ (.node 191353 ⟨1,[(2,1),(1,1),(1,1)],4,4,4,5,3,[(1,1),(1,3),(3,1)]⟩ (.node 187883 ⟨1,[(1,3),(13,3),(1,3)],15,4,4,16,3,[(1,3),(13,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 197737 ⟨1,[(2,3),(1,3),(1,1)],4,4,4,4,3,[(1,1),(1,1),(2,1)]⟩ .leaf .leaf)))))) (.node 329337 ⟨1,[(13,1),(1,1),(1,1)],15,4,4,16,3,[(1,1),(12,3),(3,1)]⟩ (.node 266617 ⟨1,[(8,1),(1,1),(1,1)],10,4,4,11,3,[(1,1),(7,3),(3,1)]⟩ (.node 235369 ⟨1,[(5,3),(1,3),(1,1)],7,4,4,7,3,[(1,1),(4,1),(2,1)]⟩ (.node 216443 ⟨1,[(4,1),(1,1),(1,3)],6,4,4,6,3,[(1,1),(3,3),(2,3)]⟩ (.node 210281 ⟨1,[(3,3),(1,3),(1,1)],5,4,4,5,3,[(1,1),(2,1),(2,1)]⟩ (.node 203899 ⟨1,[(3,1),(1,1),(1,3)],5,4,4,5,3,[(1,1),(2,3),(2,3)]⟩ (.node 203897 ⟨1,[(3,1),(1,1),(1,1)],5,4,4,6,3,[(1,1),(2,3),(3,1)]⟩ .leaf .leaf) .leaf) (.node 216441 ⟨1,[(4,1),(1,1),(1,1)],6,4,4,7,3,[(1,1),(3,3),(3,1)]⟩ (.node 210283 ⟨1,[(3,3),(1,3),(1,3)],5,4,4,6,3,[(1,1),(2,1),(3,3)]⟩ .leaf .leaf) .leaf)) (.node 228985 ⟨1,[(5,1),(1,1),(1,1)],7,4,4,8,3,[(1,1),(4,3),(3,1)]⟩ (.node 222827 ⟨1,[(4,3),(1,3),(1,3)],6,4,4,7,3,[(1,1),(3,1),(3,3)]⟩ (.node 222825 ⟨1,[(4,3),(1,3),(1,1)],6,4,4,6,3,[(1,1),(3,1),(2,1)]⟩ .leaf .leaf) .leaf) (.node 228987 ⟨1,[(5,1),(1,1),(1,3)],7,4,4,7,3,[(1,1),(4,3),(2,3)]⟩ .leaf .leaf))) (.node 247915 ⟨1,[(6,3),(1,3),(1,3)],8,4,4,9,3,[(1,1),(5,1),(3,3)]⟩ (.node 241531 ⟨1,[(6,1),(1,1),(1,3)],8,4,4,8,3,[(1,1),(5,3),(2,3)]⟩ (.node 241529 ⟨1,[(6,1),(1,1),(1,1)],8,4,4,9,3,[(1,1),(5,3),(3,1)]⟩ (.node 235371 ⟨1,[(5,3),(1,3),(1,3)],7,4,4,8,3,[(1,1),(4,1),(3,3)]⟩ .leaf .leaf) .leaf) (.node 247913 ⟨1,[(6,3),(1,3),(1,1)],8,4,4,8,3,[(1,1),(5,1),(2,1)]⟩ .leaf .leaf)) (.node 260457 ⟨1,[(7,3),(1,3),(1,1)],9,4,4,9,3,[(1,1),(6,1),(2,1)]⟩ (.node 254075 ⟨1,[(7,1),(1,1),(1,3)],9,4,4,9,3,[(1,1),(6,3),(2,3)]⟩ (.node 254073 ⟨1,[(7,1),(1,1),(1,1)],9,4,4,10,3,[(1,1),(6,3),(3,1)]⟩ .leaf .leaf) .leaf) (.node 260459 ⟨1,[(7,3),(1,3),(1,3)],9,4,4,10,3,[(1,1),(6,1),(3,3)]⟩ .leaf .leaf)))) (.node 298089 ⟨1,[(10,3),(1,3),(1,1)],12,4,4,12,3,[(1,1),(9,1),(2,1)]⟩ (.node 279163 ⟨1,[(9,1),(1,1),(1,3)],11,4,4,11,3,[(1,1),(8,3),(2,3)]⟩ (.node 273003 ⟨1,[(8,3),(1,3),(1,3)],10,4,4,11,3,[(1,1),(7,1),(3,3)]⟩ (.node 273001 ⟨1,[(8,3),(1,3),(1,1)],10,4,4,10,3,[(1,1),(7,1),(2,1)]⟩ (.node 266619 ⟨1,[(8,1),(1,1),(1,3)],10,4,4,10,3,[(1,1),(7,3),(2,3)]⟩ .leaf .leaf) .leaf) (.node 279161 ⟨1,[(9,1),(1,1),(1,1)],11,4,4,12,3,[(1,1),(8,3),(3,1)]⟩ .leaf .leaf)) (.node 291705 ⟨1,[(10,1),(1,1),(1,1)],12,4,4,13,3,[(1,1),(9,3),(3,1)]⟩ (.node 285547 ⟨1,[(9,3),(1,3),(1,3)],11,4,4,12,3,[(1,1),(8,1),(3,3)]⟩ (.node 285545 ⟨1,[(9,3),(1,3),(1,1)],11,4,4,11,3,[(1,1),(8,1),(2,1)]⟩ .leaf .leaf) .leaf) (.node 291707 ⟨1,[(10,1),(1,1),(1,3)],12,4,4,12,3,[(1,1),(9,3),(2,3)]⟩ .leaf .leaf))) (.node 310635 ⟨1,[(11,3),(1,3),(1,3)],13,4,4,14,3,[(1,1),(10,1),(3,3)]⟩ (.node 304251 ⟨1,[(11,1),(1,1),(1,3)],13,4,4,13,3,[(1,1),(10,3),(2,3)]⟩ (.node 304249 ⟨1,[(11,1),(1,1),(1,1)],13,4,4,14,3,[(1,1),(10,3),(3,1)]⟩ (.node 298091 ⟨1,[(10,3),(1,3),(1,3)],12,4,4,13,3,[(1,1),(9,1),(3,3)]⟩ .leaf .leaf) .leaf) (.node 310633 ⟨1,[(11,3),(1,3),(1,1)],13,4,4,13,3,[(1,1),(10,1),(2,1)]⟩ .leaf .leaf)) (.node 323177 ⟨1,[(12,3),(1,3),(1,1)],14,4,4,14,3,[(1,1),(11,1),(2,1)]⟩ (.node 316795 ⟨1,[(12,1),(1,1),(1,3)],14,4,4,14,3,[(1,1),(11,3),(2,3)]⟩ (.node 316793 ⟨1,[(12,1),(1,1),(1,1)],14,4,4,15,3,[(1,1),(11,3),(3,1)]⟩ .leaf .leaf) .leaf) (.node 323179 ⟨1,[(12,3),(1,3),(1,3)],14,4,4,15,3,[(1,1),(11,1),(3,3)]⟩ .leaf .leaf))))) (.node 530939 ⟨3,[(1,1),(5,1),(1,3)],7,4,4,7,1,[(1,1),(5,3),(1,3)]⟩ (.node 530379 ⟨3,[(1,1),(2,3),(1,3)],4,4,4,5,1,[(1,1),(2,1),(2,3)]⟩ (.node 530153 ⟨3,[(1,1),(1,3),(1,1)],3,4,4,3,1,[(1,1),(1,1),(1,1)]⟩ (.node 335723 ⟨1,[(13,3),(1,3),(1,3)],15,4,4,16,3,[(1,1),(12,1),(3,3)]⟩ (.node 335721 ⟨1,[(13,3),(1,3),(1,1)],15,4,4,15,3,[(1,1),(12,1),(2,1)]⟩ (.node 329339 ⟨1,[(13,1),(1,1),(1,3)],15,4,4,15,3,[(1,1),(12,3),(2,3)]⟩ .leaf .leaf) .leaf) (.node 530043 ⟨3,[(1,1),(1,1),(1,3)],3,4,4,3,1,[(1,1),(1,3),(1,3)]⟩ (.node 530041 ⟨3,[(1,1),(1,1),(1,1)],3,4,4,4,1,[(1,1),(1,3),(2,1)]⟩ .leaf .leaf) .leaf)) (.node 530267 ⟨3,[(1,1),(2,1),(1,3)],4,4,4,4,1,[(1,1),(2,3),(1,3)]⟩ (.node 530265 ⟨3,[(1,1),(2,1),(1,1)],4,4,4,5,1,[(1,1),(2,3),(2,1)]⟩ (.node 530155 ⟨3,[(1,1),(1,3),(1,3)],3,4,4,4,1,[(1,1),(1,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 530377 ⟨3,[(1,1),(2,3),(1,1)],4,4,4,4,1,[(1,1),(2,1),(1,1)]⟩ .leaf .leaf))) (.node 530713 ⟨3,[(1,1),(4,1),(1,1)],6,4,4,7,1,[(1,1),(4,3),(2,1)]⟩ (.node 530601 ⟨3,[(1,1),(3,3),(1,1)],5,4,4,5,1,[(1,1),(3,1),(1,1)]⟩ (.node 530491 ⟨3,[(1,1),(3,1),(1,3)],5,4,4,5,1,[(1,1),(3,3),(1,3)]⟩ (.node 530489 ⟨3,[(1,1),(3,1),(1,1)],5,4,4,6,1,[(1,1),(3,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 530603 ⟨3,[(1,1),(3,3),(1,3)],5,4,4,6,1,[(1,1),(3,1),(2,3)]⟩ .leaf .leaf)) (.node 530827 ⟨3,[(1,1),(4,3),(1,3)],6,4,4,7,1,[(1,1),(4,1),(2,3)]⟩ (.node 530825 ⟨3,[(1,1),(4,3),(1,1)],6,4,4,6,1,[(1,1),(4,1),(1,1)]⟩ (.node 530715 ⟨3,[(1,1),(4,1),(1,3)],6,4,4,6,1,[(1,1),(4,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 530937 ⟨3,[(1,1),(5,1),(1,1)],7,4,4,8,1,[(1,1),(5,3),(2,1)]⟩ .leaf .leaf)))) (.node 531499 ⟨3,[(1,1),(7,3),(1,3)],9,4,4,10,1,[(1,1),(7,1),(2,3)]⟩ (.node 531273 ⟨3,[(1,1),(6,3),(1,1)],8,4,4,8,1,[(1,1),(6,1),(1,1)]⟩ (.node 531161 ⟨3,[(1,1),(6,1),(1,1)],8,4,4,9,1,[(1,1),(6,3),(2,1)]⟩ (.node 531051 ⟨3,[(1,1),(5,3),(1,3)],7,4,4,8,1,[(1,1),(5,1),(2,3)]⟩ (.node 531049 ⟨3,[(1,1),(5,3),(1,1)],7,4,4,7,1,[(1,1),(5,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 531163 ⟨3,[(1,1),(6,1),(1,3)],8,4,4,8,1,[(1,1),(6,3),(1,3)]⟩ .leaf .leaf)) (.node 531387 ⟨3,[(1,1),(7,1),(1,3)],9,4,4,9,1,[(1,1),(7,3),(1,3)]⟩ (.node 531385 ⟨3,[(1,1),(7,1),(1,1)],9,4,4,10,1,[(1,1),(7,3),(2,1)]⟩ (.node 531275 ⟨3,[(1,1),(6,3),(1,3)],8,4,4,9,1,[(1,1),(6,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 531497 ⟨3,[(1,1),(7,3),(1,1)],9,4,4,9,1,[(1,1),(7,1),(1,1)]⟩ .leaf .leaf))) (.node 531833 ⟨3,[(1,1),(9,1),(1,1)],11,4,4,12,1,[(1,1),(9,3),(2,1)]⟩ (.node 531721 ⟨3,[(1,1),(8,3),(1,1)],10,4,4,10,1,[(1,1),(8,1),(1,1)]⟩ (.node 531611 ⟨3,[(1,1),(8,1),(1,3)],10,4,4,10,1,[(1,1),(8,3),(1,3)]⟩ (.node 531609 ⟨3,[(1,1),(8,1),(1,1)],10,4,4,11,1,[(1,1),(8,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 531723 ⟨3,[(1,1),(8,3),(1,3)],10,4,4,11,1,[(1,1),(8,1),(2,3)]⟩ .leaf .leaf)) (.node 531947 ⟨3,[(1,1),(9,3),(1,3)],11,4,4,12,1,[(1,1),(9,1),(2,3)]⟩ (.node 531945 ⟨3,[(1,1),(9,3),(1,1)],11,4,4,11,1,[(1,1),(9,1),(1,1)]⟩ (.node 531835 ⟨3,[(1,1),(9,1),(1,3)],11,4,4,11,1,[(1,1),(9,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 532057 ⟨3,[(1,1),(10,1),(1,1)],12,4,4,13,1,[(1,1),(10,3),(2,1)]⟩ .leaf .leaf)))))))
private def btW5UpReg1_R_R : TUpBst := (.node 537323 ⟨3,[(1,3),(5,3),(1,3)],7,4,4,8,1,[(2,3),(4,1),(2,3)]⟩ (.node 536425 ⟨3,[(1,3),(1,3),(1,1)],3,4,2,3,1,[(3,1)]⟩ (.node 536325 ⟨3,[(1,3),(1,1),(4,1)],6,4,4,7,1,[(2,1),(4,3),(1,1)]⟩ (.node 532729 ⟨3,[(1,1),(13,1),(1,1)],15,4,4,16,1,[(1,1),(13,3),(2,1)]⟩ (.node 532395 ⟨3,[(1,1),(11,3),(1,3)],13,4,4,14,1,[(1,1),(11,1),(2,3)]⟩ (.node 532281 ⟨3,[(1,1),(11,1),(1,1)],13,4,4,14,1,[(1,1),(11,3),(2,1)]⟩ (.node 532171 ⟨3,[(1,1),(10,3),(1,3)],12,4,4,13,1,[(1,1),(10,1),(2,3)]⟩ (.node 532169 ⟨3,[(1,1),(10,3),(1,1)],12,4,4,12,1,[(1,1),(10,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 532393 ⟨3,[(1,1),(11,3),(1,1)],13,4,4,13,1,[(1,1),(11,1),(1,1)]⟩ (.node 532283 ⟨3,[(1,1),(11,1),(1,3)],13,4,4,13,1,[(1,1),(11,3),(1,3)]⟩ .leaf .leaf) .leaf)) (.node 532617 ⟨3,[(1,1),(12,3),(1,1)],14,4,4,14,1,[(1,1),(12,1),(1,1)]⟩ (.node 532507 ⟨3,[(1,1),(12,1),(1,3)],14,4,4,14,1,[(1,1),(12,3),(1,3)]⟩ (.node 532505 ⟨3,[(1,1),(12,1),(1,1)],14,4,4,15,1,[(1,1),(12,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 532619 ⟨3,[(1,1),(12,3),(1,3)],14,4,4,15,1,[(1,1),(12,1),(2,3)]⟩ .leaf .leaf))) (.node 536315 ⟨3,[(1,3),(1,1),(1,3)],3,4,4,4,1,[(2,1),(1,1),(1,3)]⟩ (.node 532843 ⟨3,[(1,1),(13,3),(1,3)],15,4,4,16,1,[(1,1),(13,1),(2,3)]⟩ (.node 532841 ⟨3,[(1,1),(13,3),(1,1)],15,4,4,15,1,[(1,1),(13,1),(1,1)]⟩ (.node 532731 ⟨3,[(1,1),(13,1),(1,3)],15,4,4,15,1,[(1,1),(13,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 536313 ⟨3,[(1,3),(1,1),(1,1)],3,4,4,4,1,[(2,1),(1,3),(1,1)]⟩ .leaf .leaf)) (.node 536321 ⟨3,[(1,3),(1,1),(3,1)],5,4,4,6,1,[(2,1),(3,3),(1,1)]⟩ (.node 536319 ⟨3,[(1,3),(1,1),(2,3)],4,4,4,5,1,[(2,1),(2,1),(1,3)]⟩ (.node 536317 ⟨3,[(1,3),(1,1),(2,1)],4,4,4,5,1,[(2,1),(2,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 536323 ⟨3,[(1,3),(1,1),(3,3)],5,4,4,6,1,[(2,1),(3,1),(1,3)]⟩ .leaf .leaf)))) (.node 536345 ⟨3,[(1,3),(1,1),(9,1)],11,4,4,12,1,[(2,1),(9,3),(1,1)]⟩ (.node 536335 ⟨3,[(1,3),(1,1),(6,3)],8,4,4,9,1,[(2,1),(6,1),(1,3)]⟩ (.node 536331 ⟨3,[(1,3),(1,1),(5,3)],7,4,4,8,1,[(2,1),(5,1),(1,3)]⟩ (.node 536329 ⟨3,[(1,3),(1,1),(5,1)],7,4,4,8,1,[(2,1),(5,3),(1,1)]⟩ (.node 536327 ⟨3,[(1,3),(1,1),(4,3)],6,4,4,7,1,[(2,1),(4,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 536333 ⟨3,[(1,3),(1,1),(6,1)],8,4,4,9,1,[(2,1),(6,3),(1,1)]⟩ .leaf .leaf)) (.node 536341 ⟨3,[(1,3),(1,1),(8,1)],10,4,4,11,1,[(2,1),(8,3),(1,1)]⟩ (.node 536339 ⟨3,[(1,3),(1,1),(7,3)],9,4,4,10,1,[(2,1),(7,1),(1,3)]⟩ (.node 536337 ⟨3,[(1,3),(1,1),(7,1)],9,4,4,10,1,[(2,1),(7,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 536343 ⟨3,[(1,3),(1,1),(8,3)],10,4,4,11,1,[(2,1),(8,1),(1,3)]⟩ .leaf .leaf))) (.node 536355 ⟨3,[(1,3),(1,1),(11,3)],13,4,4,14,1,[(2,1),(11,1),(1,3)]⟩ (.node 536351 ⟨3,[(1,3),(1,1),(10,3)],12,4,4,13,1,[(2,1),(10,1),(1,3)]⟩ (.node 536349 ⟨3,[(1,3),(1,1),(10,1)],12,4,4,13,1,[(2,1),(10,3),(1,1)]⟩ (.node 536347 ⟨3,[(1,3),(1,1),(9,3)],11,4,4,12,1,[(2,1),(9,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 536353 ⟨3,[(1,3),(1,1),(11,1)],13,4,4,14,1,[(2,1),(11,3),(1,1)]⟩ .leaf .leaf)) (.node 536361 ⟨3,[(1,3),(1,1),(13,1)],15,4,4,16,1,[(2,1),(13,3),(1,1)]⟩ (.node 536359 ⟨3,[(1,3),(1,1),(12,3)],14,4,4,15,1,[(2,1),(12,1),(1,3)]⟩ (.node 536357 ⟨3,[(1,3),(1,1),(12,1)],14,4,4,15,1,[(2,1),(12,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 536363 ⟨3,[(1,3),(1,1),(13,3)],15,4,4,16,1,[(2,1),(13,1),(1,3)]⟩ .leaf .leaf))))) (.node 536467 ⟨3,[(1,3),(1,3),(11,3)],13,4,4,14,1,[(3,3),(10,1),(1,3)]⟩ (.node 536447 ⟨3,[(1,3),(1,3),(6,3)],8,4,4,9,1,[(3,3),(5,1),(1,3)]⟩ (.node 536437 ⟨3,[(1,3),(1,3),(4,1)],6,4,4,7,1,[(3,3),(3,3),(1,1)]⟩ (.node 536431 ⟨3,[(1,3),(1,3),(2,3)],4,4,4,5,1,[(3,3),(1,1),(1,3)]⟩ (.node 536429 ⟨3,[(1,3),(1,3),(2,1)],4,4,4,5,1,[(3,3),(1,3),(1,1)]⟩ (.node 536427 ⟨3,[(1,3),(1,3),(1,3)],3,4,2,4,1,[(4,3)]⟩ .leaf .leaf) .leaf) (.node 536435 ⟨3,[(1,3),(1,3),(3,3)],5,4,4,6,1,[(3,3),(2,1),(1,3)]⟩ (.node 536433 ⟨3,[(1,3),(1,3),(3,1)],5,4,4,6,1,[(3,3),(2,3),(1,1)]⟩ .leaf .leaf) .leaf)) (.node 536443 ⟨3,[(1,3),(1,3),(5,3)],7,4,4,8,1,[(3,3),(4,1),(1,3)]⟩ (.node 536441 ⟨3,[(1,3),(1,3),(5,1)],7,4,4,8,1,[(3,3),(4,3),(1,1)]⟩ (.node 536439 ⟨3,[(1,3),(1,3),(4,3)],6,4,4,7,1,[(3,3),(3,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 536445 ⟨3,[(1,3),(1,3),(6,1)],8,4,4,9,1,[(3,3),(5,3),(1,1)]⟩ .leaf .leaf))) (.node 536457 ⟨3,[(1,3),(1,3),(9,1)],11,4,4,12,1,[(3,3),(8,3),(1,1)]⟩ (.node 536453 ⟨3,[(1,3),(1,3),(8,1)],10,4,4,11,1,[(3,3),(7,3),(1,1)]⟩ (.node 536451 ⟨3,[(1,3),(1,3),(7,3)],9,4,4,10,1,[(3,3),(6,1),(1,3)]⟩ (.node 536449 ⟨3,[(1,3),(1,3),(7,1)],9,4,4,10,1,[(3,3),(6,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 536455 ⟨3,[(1,3),(1,3),(8,3)],10,4,4,11,1,[(3,3),(7,1),(1,3)]⟩ .leaf .leaf)) (.node 536463 ⟨3,[(1,3),(1,3),(10,3)],12,4,4,13,1,[(3,3),(9,1),(1,3)]⟩ (.node 536461 ⟨3,[(1,3),(1,3),(10,1)],12,4,4,13,1,[(3,3),(9,3),(1,1)]⟩ (.node 536459 ⟨3,[(1,3),(1,3),(9,3)],11,4,4,12,1,[(3,3),(8,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 536465 ⟨3,[(1,3),(1,3),(11,1)],13,4,4,14,1,[(3,3),(10,3),(1,1)]⟩ .leaf .leaf)))) (.node 536763 ⟨3,[(1,3),(3,1),(1,3)],5,4,4,5,1,[(2,3),(2,3),(1,3)]⟩ (.node 536537 ⟨3,[(1,3),(2,1),(1,1)],4,4,4,5,1,[(2,3),(1,3),(2,1)]⟩ (.node 536473 ⟨3,[(1,3),(1,3),(13,1)],15,4,4,16,1,[(3,3),(12,3),(1,1)]⟩ (.node 536471 ⟨3,[(1,3),(1,3),(12,3)],14,4,4,15,1,[(3,3),(11,1),(1,3)]⟩ (.node 536469 ⟨3,[(1,3),(1,3),(12,1)],14,4,4,15,1,[(3,3),(11,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 536475 ⟨3,[(1,3),(1,3),(13,3)],15,4,4,16,1,[(3,3),(12,1),(1,3)]⟩ .leaf .leaf)) (.node 536651 ⟨3,[(1,3),(2,3),(1,3)],4,4,4,5,1,[(2,3),(1,1),(2,3)]⟩ (.node 536649 ⟨3,[(1,3),(2,3),(1,1)],4,4,4,4,1,[(2,3),(1,1),(1,1)]⟩ (.node 536539 ⟨3,[(1,3),(2,1),(1,3)],4,4,4,4,1,[(2,3),(1,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 536761 ⟨3,[(1,3),(3,1),(1,1)],5,4,4,6,1,[(2,3),(2,3),(2,1)]⟩ .leaf .leaf))) (.node 537097 ⟨3,[(1,3),(4,3),(1,1)],6,4,4,6,1,[(2,3),(3,1),(1,1)]⟩ (.node 536985 ⟨3,[(1,3),(4,1),(1,1)],6,4,4,7,1,[(2,3),(3,3),(2,1)]⟩ (.node 536875 ⟨3,[(1,3),(3,3),(1,3)],5,4,4,6,1,[(2,3),(2,1),(2,3)]⟩ (.node 536873 ⟨3,[(1,3),(3,3),(1,1)],5,4,4,5,1,[(2,3),(2,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 536987 ⟨3,[(1,3),(4,1),(1,3)],6,4,4,6,1,[(2,3),(3,3),(1,3)]⟩ .leaf .leaf)) (.node 537211 ⟨3,[(1,3),(5,1),(1,3)],7,4,4,7,1,[(2,3),(4,3),(1,3)]⟩ (.node 537209 ⟨3,[(1,3),(5,1),(1,1)],7,4,4,8,1,[(2,3),(4,3),(2,1)]⟩ (.node 537099 ⟨3,[(1,3),(4,3),(1,3)],6,4,4,7,1,[(2,3),(3,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 537321 ⟨3,[(1,3),(5,3),(1,1)],7,4,4,7,1,[(2,3),(4,1),(1,1)]⟩ .leaf .leaf)))))) (.node 567673 ⟨3,[(4,1),(1,1),(1,1)],6,4,4,7,1,[(1,3),(3,3),(3,1)]⟩ (.node 538553 ⟨3,[(1,3),(11,1),(1,1)],13,4,4,14,1,[(2,3),(10,3),(2,1)]⟩ (.node 537993 ⟨3,[(1,3),(8,3),(1,1)],10,4,4,10,1,[(2,3),(7,1),(1,1)]⟩ (.node 537659 ⟨3,[(1,3),(7,1),(1,3)],9,4,4,9,1,[(2,3),(6,3),(1,3)]⟩ (.node 537545 ⟨3,[(1,3),(6,3),(1,1)],8,4,4,8,1,[(2,3),(5,1),(1,1)]⟩ (.node 537435 ⟨3,[(1,3),(6,1),(1,3)],8,4,4,8,1,[(2,3),(5,3),(1,3)]⟩ (.node 537433 ⟨3,[(1,3),(6,1),(1,1)],8,4,4,9,1,[(2,3),(5,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 537657 ⟨3,[(1,3),(7,1),(1,1)],9,4,4,10,1,[(2,3),(6,3),(2,1)]⟩ (.node 537547 ⟨3,[(1,3),(6,3),(1,3)],8,4,4,9,1,[(2,3),(5,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 537881 ⟨3,[(1,3),(8,1),(1,1)],10,4,4,11,1,[(2,3),(7,3),(2,1)]⟩ (.node 537771 ⟨3,[(1,3),(7,3),(1,3)],9,4,4,10,1,[(2,3),(6,1),(2,3)]⟩ (.node 537769 ⟨3,[(1,3),(7,3),(1,1)],9,4,4,9,1,[(2,3),(6,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 537883 ⟨3,[(1,3),(8,1),(1,3)],10,4,4,10,1,[(2,3),(7,3),(1,3)]⟩ .leaf .leaf))) (.node 538219 ⟨3,[(1,3),(9,3),(1,3)],11,4,4,12,1,[(2,3),(8,1),(2,3)]⟩ (.node 538107 ⟨3,[(1,3),(9,1),(1,3)],11,4,4,11,1,[(2,3),(8,3),(1,3)]⟩ (.node 538105 ⟨3,[(1,3),(9,1),(1,1)],11,4,4,12,1,[(2,3),(8,3),(2,1)]⟩ (.node 537995 ⟨3,[(1,3),(8,3),(1,3)],10,4,4,11,1,[(2,3),(7,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 538217 ⟨3,[(1,3),(9,3),(1,1)],11,4,4,11,1,[(2,3),(8,1),(1,1)]⟩ .leaf .leaf)) (.node 538441 ⟨3,[(1,3),(10,3),(1,1)],12,4,4,12,1,[(2,3),(9,1),(1,1)]⟩ (.node 538331 ⟨3,[(1,3),(10,1),(1,3)],12,4,4,12,1,[(2,3),(9,3),(1,3)]⟩ (.node 538329 ⟨3,[(1,3),(10,1),(1,1)],12,4,4,13,1,[(2,3),(9,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 538443 ⟨3,[(1,3),(10,3),(1,3)],12,4,4,13,1,[(2,3),(9,1),(2,3)]⟩ .leaf .leaf)))) (.node 539113 ⟨3,[(1,3),(13,3),(1,1)],15,4,4,15,1,[(2,3),(12,1),(1,1)]⟩ (.node 538779 ⟨3,[(1,3),(12,1),(1,3)],14,4,4,14,1,[(2,3),(11,3),(1,3)]⟩ (.node 538667 ⟨3,[(1,3),(11,3),(1,3)],13,4,4,14,1,[(2,3),(10,1),(2,3)]⟩ (.node 538665 ⟨3,[(1,3),(11,3),(1,1)],13,4,4,13,1,[(2,3),(10,1),(1,1)]⟩ (.node 538555 ⟨3,[(1,3),(11,1),(1,3)],13,4,4,13,1,[(2,3),(10,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 538777 ⟨3,[(1,3),(12,1),(1,1)],14,4,4,15,1,[(2,3),(11,3),(2,1)]⟩ .leaf .leaf)) (.node 539001 ⟨3,[(1,3),(13,1),(1,1)],15,4,4,16,1,[(2,3),(12,3),(2,1)]⟩ (.node 538891 ⟨3,[(1,3),(12,3),(1,3)],14,4,4,15,1,[(2,3),(11,1),(2,3)]⟩ (.node 538889 ⟨3,[(1,3),(12,3),(1,1)],14,4,4,14,1,[(2,3),(11,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 539003 ⟨3,[(1,3),(13,1),(1,3)],15,4,4,15,1,[(2,3),(12,3),(1,3)]⟩ .leaf .leaf))) (.node 548971 ⟨3,[(2,3),(1,3),(1,3)],4,4,4,5,1,[(1,3),(1,1),(3,3)]⟩ (.node 542587 ⟨3,[(2,1),(1,1),(1,3)],4,4,4,4,1,[(1,3),(1,3),(2,3)]⟩ (.node 542585 ⟨3,[(2,1),(1,1),(1,1)],4,4,4,5,1,[(1,3),(1,3),(3,1)]⟩ (.node 539115 ⟨3,[(1,3),(13,3),(1,3)],15,4,4,16,1,[(2,3),(12,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 548969 ⟨3,[(2,3),(1,3),(1,1)],4,4,4,4,1,[(1,3),(1,1),(2,1)]⟩ .leaf .leaf)) (.node 561513 ⟨3,[(3,3),(1,3),(1,1)],5,4,4,5,1,[(1,3),(2,1),(2,1)]⟩ (.node 555131 ⟨3,[(3,1),(1,1),(1,3)],5,4,4,5,1,[(1,3),(2,3),(2,3)]⟩ (.node 555129 ⟨3,[(3,1),(1,1),(1,1)],5,4,4,6,1,[(1,3),(2,3),(3,1)]⟩ .leaf .leaf) .leaf) (.node 561515 ⟨3,[(3,3),(1,3),(1,3)],5,4,4,6,1,[(1,3),(2,1),(3,3)]⟩ .leaf .leaf))))) (.node 630393 ⟨3,[(9,1),(1,1),(1,1)],11,4,4,12,1,[(1,3),(8,3),(3,1)]⟩ (.node 599145 ⟨3,[(6,3),(1,3),(1,1)],8,4,4,8,1,[(1,3),(5,1),(2,1)]⟩ (.node 580219 ⟨3,[(5,1),(1,1),(1,3)],7,4,4,7,1,[(1,3),(4,3),(2,3)]⟩ (.node 574059 ⟨3,[(4,3),(1,3),(1,3)],6,4,4,7,1,[(1,3),(3,1),(3,3)]⟩ (.node 574057 ⟨3,[(4,3),(1,3),(1,1)],6,4,4,6,1,[(1,3),(3,1),(2,1)]⟩ (.node 567675 ⟨3,[(4,1),(1,1),(1,3)],6,4,4,6,1,[(1,3),(3,3),(2,3)]⟩ .leaf .leaf) .leaf) (.node 580217 ⟨3,[(5,1),(1,1),(1,1)],7,4,4,8,1,[(1,3),(4,3),(3,1)]⟩ .leaf .leaf)) (.node 592761 ⟨3,[(6,1),(1,1),(1,1)],8,4,4,9,1,[(1,3),(5,3),(3,1)]⟩ (.node 586603 ⟨3,[(5,3),(1,3),(1,3)],7,4,4,8,1,[(1,3),(4,1),(3,3)]⟩ (.node 586601 ⟨3,[(5,3),(1,3),(1,1)],7,4,4,7,1,[(1,3),(4,1),(2,1)]⟩ .leaf .leaf) .leaf) (.node 592763 ⟨3,[(6,1),(1,1),(1,3)],8,4,4,8,1,[(1,3),(5,3),(2,3)]⟩ .leaf .leaf))) (.node 611691 ⟨3,[(7,3),(1,3),(1,3)],9,4,4,10,1,[(1,3),(6,1),(3,3)]⟩ (.node 605307 ⟨3,[(7,1),(1,1),(1,3)],9,4,4,9,1,[(1,3),(6,3),(2,3)]⟩ (.node 605305 ⟨3,[(7,1),(1,1),(1,1)],9,4,4,10,1,[(1,3),(6,3),(3,1)]⟩ (.node 599147 ⟨3,[(6,3),(1,3),(1,3)],8,4,4,9,1,[(1,3),(5,1),(3,3)]⟩ .leaf .leaf) .leaf) (.node 611689 ⟨3,[(7,3),(1,3),(1,1)],9,4,4,9,1,[(1,3),(6,1),(2,1)]⟩ .leaf .leaf)) (.node 624233 ⟨3,[(8,3),(1,3),(1,1)],10,4,4,10,1,[(1,3),(7,1),(2,1)]⟩ (.node 617851 ⟨3,[(8,1),(1,1),(1,3)],10,4,4,10,1,[(1,3),(7,3),(2,3)]⟩ (.node 617849 ⟨3,[(8,1),(1,1),(1,1)],10,4,4,11,1,[(1,3),(7,3),(3,1)]⟩ .leaf .leaf) .leaf) (.node 624235 ⟨3,[(8,3),(1,3),(1,3)],10,4,4,11,1,[(1,3),(7,1),(3,3)]⟩ .leaf .leaf)))) (.node 661865 ⟨3,[(11,3),(1,3),(1,1)],13,4,4,13,1,[(1,3),(10,1),(2,1)]⟩ (.node 642939 ⟨3,[(10,1),(1,1),(1,3)],12,4,4,12,1,[(1,3),(9,3),(2,3)]⟩ (.node 636779 ⟨3,[(9,3),(1,3),(1,3)],11,4,4,12,1,[(1,3),(8,1),(3,3)]⟩ (.node 636777 ⟨3,[(9,3),(1,3),(1,1)],11,4,4,11,1,[(1,3),(8,1),(2,1)]⟩ (.node 630395 ⟨3,[(9,1),(1,1),(1,3)],11,4,4,11,1,[(1,3),(8,3),(2,3)]⟩ .leaf .leaf) .leaf) (.node 642937 ⟨3,[(10,1),(1,1),(1,1)],12,4,4,13,1,[(1,3),(9,3),(3,1)]⟩ .leaf .leaf)) (.node 655481 ⟨3,[(11,1),(1,1),(1,1)],13,4,4,14,1,[(1,3),(10,3),(3,1)]⟩ (.node 649323 ⟨3,[(10,3),(1,3),(1,3)],12,4,4,13,1,[(1,3),(9,1),(3,3)]⟩ (.node 649321 ⟨3,[(10,3),(1,3),(1,1)],12,4,4,12,1,[(1,3),(9,1),(2,1)]⟩ .leaf .leaf) .leaf) (.node 655483 ⟨3,[(11,1),(1,1),(1,3)],13,4,4,13,1,[(1,3),(10,3),(2,3)]⟩ .leaf .leaf))) (.node 674411 ⟨3,[(12,3),(1,3),(1,3)],14,4,4,15,1,[(1,3),(11,1),(3,3)]⟩ (.node 668027 ⟨3,[(12,1),(1,1),(1,3)],14,4,4,14,1,[(1,3),(11,3),(2,3)]⟩ (.node 668025 ⟨3,[(12,1),(1,1),(1,1)],14,4,4,15,1,[(1,3),(11,3),(3,1)]⟩ (.node 661867 ⟨3,[(11,3),(1,3),(1,3)],13,4,4,14,1,[(1,3),(10,1),(3,3)]⟩ .leaf .leaf) .leaf) (.node 674409 ⟨3,[(12,3),(1,3),(1,1)],14,4,4,14,1,[(1,3),(11,1),(2,1)]⟩ .leaf .leaf)) (.node 686953 ⟨3,[(13,3),(1,3),(1,1)],15,4,4,15,1,[(1,3),(12,1),(2,1)]⟩ (.node 680571 ⟨3,[(13,1),(1,1),(1,3)],15,4,4,15,1,[(1,3),(12,3),(2,3)]⟩ (.node 680569 ⟨3,[(13,1),(1,1),(1,1)],15,4,4,16,1,[(1,3),(12,3),(3,1)]⟩ .leaf .leaf) .leaf) (.node 686955 ⟨3,[(13,3),(1,3),(1,3)],15,4,4,16,1,[(1,3),(12,1),(3,3)]⟩ .leaf .leaf)))))))
private def btW5UpReg1_L : TUpBst := (.node 9483 ⟨3,[(1,1),(5,3)],6,3,4,7,1,[(1,1),(5,1),(1,3)]⟩ btW5UpReg1_L_L btW5UpReg1_L_R)
private def btW5UpReg1_R : TUpBst := (.node 532059 ⟨3,[(1,1),(10,1),(1,3)],12,4,4,12,1,[(1,1),(10,3),(1,3)]⟩ btW5UpReg1_R_L btW5UpReg1_R_R)
private def btW5UpReg1 : TUpBst := (.node 180155 ⟨1,[(1,1),(7,1),(1,3)],9,4,4,9,3,[(2,1),(6,3),(1,3)]⟩ btW5UpReg1_L btW5UpReg1_R)
private def btW5UpTop1_L : TUpBst := (.node 9483 ⟨3,[(1,1),(5,3)],6,3,4,7,1,[(1,1),(5,1),(1,3)]⟩ (.node 3307 ⟨1,[(1,3),(1,3)],2,3,4,3,3,[(1,3),(1,1),(1,3)]⟩ (.node 195 ⟨3,[(7,3)],7,2,4,8,1,[(1,3),(6,1),(1,3)]⟩ (.node 95 ⟨1,[(10,3)],10,2,4,11,3,[(1,1),(9,1),(1,3)]⟩ (.node 75 ⟨1,[(5,3)],5,2,4,6,3,[(1,1),(4,1),(1,3)]⟩ (.node 63 ⟨1,[(2,3)],2,2,4,3,3,[(1,1),(1,1),(1,3)]⟩ (.node 59 ⟨1,[(1,3)],1,2,2,1,3,[(1,3)]⟩ (.node 3 ⟨3,[],0,1,2,1,1,[(1,3)]⟩ .leaf .leaf) .leaf) (.node 71 ⟨1,[(4,3)],4,2,4,5,3,[(1,1),(3,1),(1,3)]⟩ (.node 67 ⟨1,[(3,3)],3,2,4,4,3,[(1,1),(2,1),(1,3)]⟩ .leaf .leaf) .leaf)) (.node 87 ⟨1,[(8,3)],8,2,4,9,3,[(1,1),(7,1),(1,3)]⟩ (.node 83 ⟨1,[(7,3)],7,2,4,8,3,[(1,1),(6,1),(1,3)]⟩ (.node 79 ⟨1,[(6,3)],6,2,4,7,3,[(1,1),(5,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 91 ⟨1,[(9,3)],9,2,4,10,3,[(1,1),(8,1),(1,3)]⟩ .leaf .leaf))) (.node 175 ⟨3,[(2,3)],2,2,4,3,1,[(1,3),(1,1),(1,3)]⟩ (.node 107 ⟨1,[(13,3)],13,2,4,14,3,[(1,1),(12,1),(1,3)]⟩ (.node 103 ⟨1,[(12,3)],12,2,4,13,3,[(1,1),(11,1),(1,3)]⟩ (.node 99 ⟨1,[(11,3)],11,2,4,12,3,[(1,1),(10,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 171 ⟨3,[(1,3)],1,2,2,2,1,[(2,3)]⟩ .leaf .leaf)) (.node 187 ⟨3,[(5,3)],5,2,4,6,1,[(1,3),(4,1),(1,3)]⟩ (.node 183 ⟨3,[(4,3)],4,2,4,5,1,[(1,3),(3,1),(1,3)]⟩ (.node 179 ⟨3,[(3,3)],3,2,4,4,1,[(1,3),(2,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 191 ⟨3,[(6,3)],6,2,4,7,1,[(1,3),(5,1),(1,3)]⟩ .leaf .leaf)))) (.node 3207 ⟨1,[(1,1),(4,3)],5,3,4,6,3,[(2,1),(3,1),(1,3)]⟩ (.node 215 ⟨3,[(12,3)],12,2,4,13,1,[(1,3),(11,1),(1,3)]⟩ (.node 207 ⟨3,[(10,3)],10,2,4,11,1,[(1,3),(9,1),(1,3)]⟩ (.node 203 ⟨3,[(9,3)],9,2,4,10,1,[(1,3),(8,1),(1,3)]⟩ (.node 199 ⟨3,[(8,3)],8,2,4,9,1,[(1,3),(7,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 211 ⟨3,[(11,3)],11,2,4,12,1,[(1,3),(10,1),(1,3)]⟩ .leaf .leaf)) (.node 3199 ⟨1,[(1,1),(2,3)],3,3,4,4,3,[(2,1),(1,1),(1,3)]⟩ (.node 3195 ⟨1,[(1,1),(1,3)],2,3,2,2,3,[(2,3)]⟩ (.node 219 ⟨3,[(13,3)],13,2,4,14,1,[(1,3),(12,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3203 ⟨1,[(1,1),(3,3)],4,3,4,5,3,[(2,1),(2,1),(1,3)]⟩ .leaf .leaf))) (.node 3227 ⟨1,[(1,1),(9,3)],10,3,4,11,3,[(2,1),(8,1),(1,3)]⟩ (.node 3219 ⟨1,[(1,1),(7,3)],8,3,4,9,3,[(2,1),(6,1),(1,3)]⟩ (.node 3215 ⟨1,[(1,1),(6,3)],7,3,4,8,3,[(2,1),(5,1),(1,3)]⟩ (.node 3211 ⟨1,[(1,1),(5,3)],6,3,4,7,3,[(2,1),(4,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3223 ⟨1,[(1,1),(8,3)],9,3,4,10,3,[(2,1),(7,1),(1,3)]⟩ .leaf .leaf)) (.node 3239 ⟨1,[(1,1),(12,3)],13,3,4,14,3,[(2,1),(11,1),(1,3)]⟩ (.node 3235 ⟨1,[(1,1),(11,3)],12,3,4,13,3,[(2,1),(10,1),(1,3)]⟩ (.node 3231 ⟨1,[(1,1),(10,3)],11,3,4,12,3,[(2,1),(9,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3243 ⟨1,[(1,1),(13,3)],14,3,4,15,3,[(2,1),(12,1),(1,3)]⟩ .leaf .leaf))))) (.node 4315 ⟨1,[(6,1),(1,3)],7,3,4,7,3,[(1,1),(5,3),(1,3)]⟩ (.node 3351 ⟨1,[(1,3),(12,3)],13,3,4,14,3,[(1,3),(12,1),(1,3)]⟩ (.node 3331 ⟨1,[(1,3),(7,3)],8,3,4,9,3,[(1,3),(7,1),(1,3)]⟩ (.node 3319 ⟨1,[(1,3),(4,3)],5,3,4,6,3,[(1,3),(4,1),(1,3)]⟩ (.node 3315 ⟨1,[(1,3),(3,3)],4,3,4,5,3,[(1,3),(3,1),(1,3)]⟩ (.node 3311 ⟨1,[(1,3),(2,3)],3,3,4,4,3,[(1,3),(2,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3327 ⟨1,[(1,3),(6,3)],7,3,4,8,3,[(1,3),(6,1),(1,3)]⟩ (.node 3323 ⟨1,[(1,3),(5,3)],6,3,4,7,3,[(1,3),(5,1),(1,3)]⟩ .leaf .leaf) .leaf)) (.node 3343 ⟨1,[(1,3),(10,3)],11,3,4,12,3,[(1,3),(10,1),(1,3)]⟩ (.node 3339 ⟨1,[(1,3),(9,3)],10,3,4,11,3,[(1,3),(9,1),(1,3)]⟩ (.node 3335 ⟨1,[(1,3),(8,3)],9,3,4,10,3,[(1,3),(8,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3347 ⟨1,[(1,3),(11,3)],12,3,4,13,3,[(1,3),(11,1),(1,3)]⟩ .leaf .leaf))) (.node 3755 ⟨1,[(3,3),(1,3)],4,3,4,5,3,[(1,1),(2,1),(2,3)]⟩ (.node 3531 ⟨1,[(2,3),(1,3)],3,3,4,4,3,[(1,1),(1,1),(2,3)]⟩ (.node 3419 ⟨1,[(2,1),(1,3)],3,3,4,3,3,[(1,1),(1,3),(1,3)]⟩ (.node 3355 ⟨1,[(1,3),(13,3)],14,3,4,15,3,[(1,3),(13,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3643 ⟨1,[(3,1),(1,3)],4,3,4,4,3,[(1,1),(2,3),(1,3)]⟩ .leaf .leaf)) (.node 4091 ⟨1,[(5,1),(1,3)],6,3,4,6,3,[(1,1),(4,3),(1,3)]⟩ (.node 3979 ⟨1,[(4,3),(1,3)],5,3,4,6,3,[(1,1),(3,1),(2,3)]⟩ (.node 3867 ⟨1,[(4,1),(1,3)],5,3,4,5,3,[(1,1),(3,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 4203 ⟨1,[(5,3),(1,3)],6,3,4,7,3,[(1,1),(4,1),(2,3)]⟩ .leaf .leaf)))) (.node 5435 ⟨1,[(11,1),(1,3)],12,3,4,12,3,[(1,1),(10,3),(1,3)]⟩ (.node 4875 ⟨1,[(8,3),(1,3)],9,3,4,10,3,[(1,1),(7,1),(2,3)]⟩ (.node 4651 ⟨1,[(7,3),(1,3)],8,3,4,9,3,[(1,1),(6,1),(2,3)]⟩ (.node 4539 ⟨1,[(7,1),(1,3)],8,3,4,8,3,[(1,1),(6,3),(1,3)]⟩ (.node 4427 ⟨1,[(6,3),(1,3)],7,3,4,8,3,[(1,1),(5,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 4763 ⟨1,[(8,1),(1,3)],9,3,4,9,3,[(1,1),(7,3),(1,3)]⟩ .leaf .leaf)) (.node 5211 ⟨1,[(10,1),(1,3)],11,3,4,11,3,[(1,1),(9,3),(1,3)]⟩ (.node 5099 ⟨1,[(9,3),(1,3)],10,3,4,11,3,[(1,1),(8,1),(2,3)]⟩ (.node 4987 ⟨1,[(9,1),(1,3)],10,3,4,10,3,[(1,1),(8,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 5323 ⟨1,[(10,3),(1,3)],11,3,4,12,3,[(1,1),(9,1),(2,3)]⟩ .leaf .leaf))) (.node 5995 ⟨1,[(13,3),(1,3)],14,3,4,15,3,[(1,1),(12,1),(2,3)]⟩ (.node 5771 ⟨1,[(12,3),(1,3)],13,3,4,14,3,[(1,1),(11,1),(2,3)]⟩ (.node 5659 ⟨1,[(12,1),(1,3)],13,3,4,13,3,[(1,1),(11,3),(1,3)]⟩ (.node 5547 ⟨1,[(11,3),(1,3)],12,3,4,13,3,[(1,1),(10,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 5883 ⟨1,[(13,1),(1,3)],14,3,4,14,3,[(1,1),(12,3),(1,3)]⟩ .leaf .leaf)) (.node 9475 ⟨3,[(1,1),(3,3)],4,3,4,5,1,[(1,1),(3,1),(1,3)]⟩ (.node 9471 ⟨3,[(1,1),(2,3)],3,3,4,4,1,[(1,1),(2,1),(1,3)]⟩ (.node 9467 ⟨3,[(1,1),(1,3)],2,3,4,3,1,[(1,1),(1,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 9479 ⟨3,[(1,1),(4,3)],5,3,4,6,1,[(1,1),(4,1),(1,3)]⟩ .leaf .leaf)))))) (.node 11819 ⟨3,[(11,3),(1,3)],12,3,4,13,1,[(1,3),(10,1),(2,3)]⟩ (.node 9627 ⟨3,[(1,3),(13,3)],14,3,4,15,1,[(2,3),(12,1),(1,3)]⟩ (.node 9587 ⟨3,[(1,3),(3,3)],4,3,4,5,1,[(2,3),(2,1),(1,3)]⟩ (.node 9507 ⟨3,[(1,1),(11,3)],12,3,4,13,1,[(1,1),(11,1),(1,3)]⟩ (.node 9495 ⟨3,[(1,1),(8,3)],9,3,4,10,1,[(1,1),(8,1),(1,3)]⟩ (.node 9491 ⟨3,[(1,1),(7,3)],8,3,4,9,1,[(1,1),(7,1),(1,3)]⟩ (.node 9487 ⟨3,[(1,1),(6,3)],7,3,4,8,1,[(1,1),(6,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 9503 ⟨3,[(1,1),(10,3)],11,3,4,12,1,[(1,1),(10,1),(1,3)]⟩ (.node 9499 ⟨3,[(1,1),(9,3)],10,3,4,11,1,[(1,1),(9,1),(1,3)]⟩ .leaf .leaf) .leaf)) (.node 9579 ⟨3,[(1,3),(1,3)],2,3,2,3,1,[(3,3)]⟩ (.node 9515 ⟨3,[(1,1),(13,3)],14,3,4,15,1,[(1,1),(13,1),(1,3)]⟩ (.node 9511 ⟨3,[(1,1),(12,3)],13,3,4,14,1,[(1,1),(12,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 9583 ⟨3,[(1,3),(2,3)],3,3,4,4,1,[(2,3),(1,1),(1,3)]⟩ .leaf .leaf))) (.node 9607 ⟨3,[(1,3),(8,3)],9,3,4,10,1,[(2,3),(7,1),(1,3)]⟩ (.node 9599 ⟨3,[(1,3),(6,3)],7,3,4,8,1,[(2,3),(5,1),(1,3)]⟩ (.node 9595 ⟨3,[(1,3),(5,3)],6,3,4,7,1,[(2,3),(4,1),(1,3)]⟩ (.node 9591 ⟨3,[(1,3),(4,3)],5,3,4,6,1,[(2,3),(3,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 9603 ⟨3,[(1,3),(7,3)],8,3,4,9,1,[(2,3),(6,1),(1,3)]⟩ .leaf .leaf)) (.node 9619 ⟨3,[(1,3),(11,3)],12,3,4,13,1,[(2,3),(10,1),(1,3)]⟩ (.node 9615 ⟨3,[(1,3),(10,3)],11,3,4,12,1,[(2,3),(9,1),(1,3)]⟩ (.node 9611 ⟨3,[(1,3),(9,3)],10,3,4,11,1,[(2,3),(8,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 9623 ⟨3,[(1,3),(12,3)],13,3,4,14,1,[(2,3),(11,1),(1,3)]⟩ .leaf .leaf)))) (.node 10699 ⟨3,[(6,3),(1,3)],7,3,4,8,1,[(1,3),(5,1),(2,3)]⟩ (.node 10139 ⟨3,[(4,1),(1,3)],5,3,4,5,1,[(1,3),(3,3),(1,3)]⟩ (.node 9915 ⟨3,[(3,1),(1,3)],4,3,4,4,1,[(1,3),(2,3),(1,3)]⟩ (.node 9803 ⟨3,[(2,3),(1,3)],3,3,4,4,1,[(1,3),(1,1),(2,3)]⟩ (.node 9691 ⟨3,[(2,1),(1,3)],3,3,4,3,1,[(1,3),(1,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 10027 ⟨3,[(3,3),(1,3)],4,3,4,5,1,[(1,3),(2,1),(2,3)]⟩ .leaf .leaf)) (.node 10475 ⟨3,[(5,3),(1,3)],6,3,4,7,1,[(1,3),(4,1),(2,3)]⟩ (.node 10363 ⟨3,[(5,1),(1,3)],6,3,4,6,1,[(1,3),(4,3),(1,3)]⟩ (.node 10251 ⟨3,[(4,3),(1,3)],5,3,4,6,1,[(1,3),(3,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 10587 ⟨3,[(6,1),(1,3)],7,3,4,7,1,[(1,3),(5,3),(1,3)]⟩ .leaf .leaf))) (.node 11259 ⟨3,[(9,1),(1,3)],10,3,4,10,1,[(1,3),(8,3),(1,3)]⟩ (.node 11035 ⟨3,[(8,1),(1,3)],9,3,4,9,1,[(1,3),(7,3),(1,3)]⟩ (.node 10923 ⟨3,[(7,3),(1,3)],8,3,4,9,1,[(1,3),(6,1),(2,3)]⟩ (.node 10811 ⟨3,[(7,1),(1,3)],8,3,4,8,1,[(1,3),(6,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 11147 ⟨3,[(8,3),(1,3)],9,3,4,10,1,[(1,3),(7,1),(2,3)]⟩ .leaf .leaf)) (.node 11595 ⟨3,[(10,3),(1,3)],11,3,4,12,1,[(1,3),(9,1),(2,3)]⟩ (.node 11483 ⟨3,[(10,1),(1,3)],11,3,4,11,1,[(1,3),(9,3),(1,3)]⟩ (.node 11371 ⟨3,[(9,3),(1,3)],10,3,4,11,1,[(1,3),(8,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 11707 ⟨3,[(11,1),(1,3)],12,3,4,12,1,[(1,3),(10,3),(1,3)]⟩ .leaf .leaf))))) (.node 178935 ⟨1,[(1,1),(1,3),(4,3)],6,4,4,7,3,[(2,3),(4,1),(1,3)]⟩ (.node 178835 ⟨1,[(1,1),(1,1),(7,3)],9,4,4,10,3,[(3,1),(6,1),(1,3)]⟩ (.node 178815 ⟨1,[(1,1),(1,1),(2,3)],4,4,4,5,3,[(3,1),(1,1),(1,3)]⟩ (.node 12155 ⟨3,[(13,1),(1,3)],14,3,4,14,1,[(1,3),(12,3),(1,3)]⟩ (.node 12043 ⟨3,[(12,3),(1,3)],13,3,4,14,1,[(1,3),(11,1),(2,3)]⟩ (.node 11931 ⟨3,[(12,1),(1,3)],13,3,4,13,1,[(1,3),(11,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 178811 ⟨1,[(1,1),(1,1),(1,3)],3,4,2,3,3,[(3,3)]⟩ (.node 12267 ⟨3,[(13,3),(1,3)],14,3,4,15,1,[(1,3),(12,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 178827 ⟨1,[(1,1),(1,1),(5,3)],7,4,4,8,3,[(3,1),(4,1),(1,3)]⟩ (.node 178823 ⟨1,[(1,1),(1,1),(4,3)],6,4,4,7,3,[(3,1),(3,1),(1,3)]⟩ (.node 178819 ⟨1,[(1,1),(1,1),(3,3)],5,4,4,6,3,[(3,1),(2,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 178831 ⟨1,[(1,1),(1,1),(6,3)],8,4,4,9,3,[(3,1),(5,1),(1,3)]⟩ .leaf .leaf))) (.node 178855 ⟨1,[(1,1),(1,1),(12,3)],14,4,4,15,3,[(3,1),(11,1),(1,3)]⟩ (.node 178847 ⟨1,[(1,1),(1,1),(10,3)],12,4,4,13,3,[(3,1),(9,1),(1,3)]⟩ (.node 178843 ⟨1,[(1,1),(1,1),(9,3)],11,4,4,12,3,[(3,1),(8,1),(1,3)]⟩ (.node 178839 ⟨1,[(1,1),(1,1),(8,3)],10,4,4,11,3,[(3,1),(7,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 178851 ⟨1,[(1,1),(1,1),(11,3)],13,4,4,14,3,[(3,1),(10,1),(1,3)]⟩ .leaf .leaf)) (.node 178927 ⟨1,[(1,1),(1,3),(2,3)],4,4,4,5,3,[(2,3),(2,1),(1,3)]⟩ (.node 178923 ⟨1,[(1,1),(1,3),(1,3)],3,4,4,4,3,[(2,3),(1,1),(1,3)]⟩ (.node 178859 ⟨1,[(1,1),(1,1),(13,3)],15,4,4,16,3,[(3,1),(12,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 178931 ⟨1,[(1,1),(1,3),(3,3)],5,4,4,6,3,[(2,3),(3,1),(1,3)]⟩ .leaf .leaf)))) (.node 179035 ⟨1,[(1,1),(2,1),(1,3)],4,4,4,4,3,[(2,1),(1,3),(1,3)]⟩ (.node 178955 ⟨1,[(1,1),(1,3),(9,3)],11,4,4,12,3,[(2,3),(9,1),(1,3)]⟩ (.node 178947 ⟨1,[(1,1),(1,3),(7,3)],9,4,4,10,3,[(2,3),(7,1),(1,3)]⟩ (.node 178943 ⟨1,[(1,1),(1,3),(6,3)],8,4,4,9,3,[(2,3),(6,1),(1,3)]⟩ (.node 178939 ⟨1,[(1,1),(1,3),(5,3)],7,4,4,8,3,[(2,3),(5,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 178951 ⟨1,[(1,1),(1,3),(8,3)],10,4,4,11,3,[(2,3),(8,1),(1,3)]⟩ .leaf .leaf)) (.node 178967 ⟨1,[(1,1),(1,3),(12,3)],14,4,4,15,3,[(2,3),(12,1),(1,3)]⟩ (.node 178963 ⟨1,[(1,1),(1,3),(11,3)],13,4,4,14,3,[(2,3),(11,1),(1,3)]⟩ (.node 178959 ⟨1,[(1,1),(1,3),(10,3)],12,4,4,13,3,[(2,3),(10,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 178971 ⟨1,[(1,1),(1,3),(13,3)],15,4,4,16,3,[(2,3),(13,1),(1,3)]⟩ .leaf .leaf))) (.node 179595 ⟨1,[(1,1),(4,3),(1,3)],6,4,4,7,3,[(2,1),(3,1),(2,3)]⟩ (.node 179371 ⟨1,[(1,1),(3,3),(1,3)],5,4,4,6,3,[(2,1),(2,1),(2,3)]⟩ (.node 179259 ⟨1,[(1,1),(3,1),(1,3)],5,4,4,5,3,[(2,1),(2,3),(1,3)]⟩ (.node 179147 ⟨1,[(1,1),(2,3),(1,3)],4,4,4,5,3,[(2,1),(1,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 179483 ⟨1,[(1,1),(4,1),(1,3)],6,4,4,6,3,[(2,1),(3,3),(1,3)]⟩ .leaf .leaf)) (.node 179931 ⟨1,[(1,1),(6,1),(1,3)],8,4,4,8,3,[(2,1),(5,3),(1,3)]⟩ (.node 179819 ⟨1,[(1,1),(5,3),(1,3)],7,4,4,8,3,[(2,1),(4,1),(2,3)]⟩ (.node 179707 ⟨1,[(1,1),(5,1),(1,3)],7,4,4,7,3,[(2,1),(4,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 180043 ⟨1,[(1,1),(6,3),(1,3)],8,4,4,9,3,[(2,1),(5,1),(2,3)]⟩ .leaf .leaf)))))))
private def btW5UpTop1_R : TUpBst := (.node 532059 ⟨3,[(1,1),(10,1),(1,3)],12,4,4,12,1,[(1,1),(10,3),(1,3)]⟩ (.node 197739 ⟨1,[(2,3),(1,3),(1,3)],4,4,4,5,3,[(1,1),(1,1),(3,3)]⟩ (.node 185867 ⟨1,[(1,3),(4,3),(1,3)],6,4,4,7,3,[(1,3),(4,1),(2,3)]⟩ (.node 181387 ⟨1,[(1,1),(12,3),(1,3)],14,4,4,15,3,[(2,1),(11,1),(2,3)]⟩ (.node 180827 ⟨1,[(1,1),(10,1),(1,3)],12,4,4,12,3,[(2,1),(9,3),(1,3)]⟩ (.node 180491 ⟨1,[(1,1),(8,3),(1,3)],10,4,4,11,3,[(2,1),(7,1),(2,3)]⟩ (.node 180379 ⟨1,[(1,1),(8,1),(1,3)],10,4,4,10,3,[(2,1),(7,3),(1,3)]⟩ (.node 180267 ⟨1,[(1,1),(7,3),(1,3)],9,4,4,10,3,[(2,1),(6,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 180715 ⟨1,[(1,1),(9,3),(1,3)],11,4,4,12,3,[(2,1),(8,1),(2,3)]⟩ (.node 180603 ⟨1,[(1,1),(9,1),(1,3)],11,4,4,11,3,[(2,1),(8,3),(1,3)]⟩ .leaf .leaf) .leaf)) (.node 181163 ⟨1,[(1,1),(11,3),(1,3)],13,4,4,14,3,[(2,1),(10,1),(2,3)]⟩ (.node 181051 ⟨1,[(1,1),(11,1),(1,3)],13,4,4,13,3,[(2,1),(10,3),(1,3)]⟩ (.node 180939 ⟨1,[(1,1),(10,3),(1,3)],12,4,4,13,3,[(2,1),(9,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 181275 ⟨1,[(1,1),(12,1),(1,3)],14,4,4,14,3,[(2,1),(11,3),(1,3)]⟩ .leaf .leaf))) (.node 185307 ⟨1,[(1,3),(2,1),(1,3)],4,4,4,4,3,[(1,3),(2,3),(1,3)]⟩ (.node 185083 ⟨1,[(1,3),(1,1),(1,3)],3,4,4,3,3,[(1,3),(1,3),(1,3)]⟩ (.node 181611 ⟨1,[(1,1),(13,3),(1,3)],15,4,4,16,3,[(2,1),(12,1),(2,3)]⟩ (.node 181499 ⟨1,[(1,1),(13,1),(1,3)],15,4,4,15,3,[(2,1),(12,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 185195 ⟨1,[(1,3),(1,3),(1,3)],3,4,4,4,3,[(1,3),(1,1),(2,3)]⟩ .leaf .leaf)) (.node 185643 ⟨1,[(1,3),(3,3),(1,3)],5,4,4,6,3,[(1,3),(3,1),(2,3)]⟩ (.node 185531 ⟨1,[(1,3),(3,1),(1,3)],5,4,4,5,3,[(1,3),(3,3),(1,3)]⟩ (.node 185419 ⟨1,[(1,3),(2,3),(1,3)],4,4,4,5,3,[(1,3),(2,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 185755 ⟨1,[(1,3),(4,1),(1,3)],6,4,4,6,3,[(1,3),(4,3),(1,3)]⟩ .leaf .leaf)))) (.node 186987 ⟨1,[(1,3),(9,3),(1,3)],11,4,4,12,3,[(1,3),(9,1),(2,3)]⟩ (.node 186427 ⟨1,[(1,3),(7,1),(1,3)],9,4,4,9,3,[(1,3),(7,3),(1,3)]⟩ (.node 186203 ⟨1,[(1,3),(6,1),(1,3)],8,4,4,8,3,[(1,3),(6,3),(1,3)]⟩ (.node 186091 ⟨1,[(1,3),(5,3),(1,3)],7,4,4,8,3,[(1,3),(5,1),(2,3)]⟩ (.node 185979 ⟨1,[(1,3),(5,1),(1,3)],7,4,4,7,3,[(1,3),(5,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 186315 ⟨1,[(1,3),(6,3),(1,3)],8,4,4,9,3,[(1,3),(6,1),(2,3)]⟩ .leaf .leaf)) (.node 186763 ⟨1,[(1,3),(8,3),(1,3)],10,4,4,11,3,[(1,3),(8,1),(2,3)]⟩ (.node 186651 ⟨1,[(1,3),(8,1),(1,3)],10,4,4,10,3,[(1,3),(8,3),(1,3)]⟩ (.node 186539 ⟨1,[(1,3),(7,3),(1,3)],9,4,4,10,3,[(1,3),(7,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 186875 ⟨1,[(1,3),(9,1),(1,3)],11,4,4,11,3,[(1,3),(9,3),(1,3)]⟩ .leaf .leaf))) (.node 187547 ⟨1,[(1,3),(12,1),(1,3)],14,4,4,14,3,[(1,3),(12,3),(1,3)]⟩ (.node 187323 ⟨1,[(1,3),(11,1),(1,3)],13,4,4,13,3,[(1,3),(11,3),(1,3)]⟩ (.node 187211 ⟨1,[(1,3),(10,3),(1,3)],12,4,4,13,3,[(1,3),(10,1),(2,3)]⟩ (.node 187099 ⟨1,[(1,3),(10,1),(1,3)],12,4,4,12,3,[(1,3),(10,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 187435 ⟨1,[(1,3),(11,3),(1,3)],13,4,4,14,3,[(1,3),(11,1),(2,3)]⟩ .leaf .leaf)) (.node 187883 ⟨1,[(1,3),(13,3),(1,3)],15,4,4,16,3,[(1,3),(13,1),(2,3)]⟩ (.node 187771 ⟨1,[(1,3),(13,1),(1,3)],15,4,4,15,3,[(1,3),(13,3),(1,3)]⟩ (.node 187659 ⟨1,[(1,3),(12,3),(1,3)],14,4,4,15,3,[(1,3),(12,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 191355 ⟨1,[(2,1),(1,1),(1,3)],4,4,4,4,3,[(1,1),(1,3),(2,3)]⟩ .leaf .leaf))))) (.node 329339 ⟨1,[(13,1),(1,1),(1,3)],15,4,4,15,3,[(1,1),(12,3),(2,3)]⟩ (.node 266619 ⟨1,[(8,1),(1,1),(1,3)],10,4,4,10,3,[(1,1),(7,3),(2,3)]⟩ (.node 235371 ⟨1,[(5,3),(1,3),(1,3)],7,4,4,8,3,[(1,1),(4,1),(3,3)]⟩ (.node 216443 ⟨1,[(4,1),(1,1),(1,3)],6,4,4,6,3,[(1,1),(3,3),(2,3)]⟩ (.node 210283 ⟨1,[(3,3),(1,3),(1,3)],5,4,4,6,3,[(1,1),(2,1),(3,3)]⟩ (.node 203899 ⟨1,[(3,1),(1,1),(1,3)],5,4,4,5,3,[(1,1),(2,3),(2,3)]⟩ .leaf .leaf) .leaf) (.node 228987 ⟨1,[(5,1),(1,1),(1,3)],7,4,4,7,3,[(1,1),(4,3),(2,3)]⟩ (.node 222827 ⟨1,[(4,3),(1,3),(1,3)],6,4,4,7,3,[(1,1),(3,1),(3,3)]⟩ .leaf .leaf) .leaf)) (.node 254075 ⟨1,[(7,1),(1,1),(1,3)],9,4,4,9,3,[(1,1),(6,3),(2,3)]⟩ (.node 247915 ⟨1,[(6,3),(1,3),(1,3)],8,4,4,9,3,[(1,1),(5,1),(3,3)]⟩ (.node 241531 ⟨1,[(6,1),(1,1),(1,3)],8,4,4,8,3,[(1,1),(5,3),(2,3)]⟩ .leaf .leaf) .leaf) (.node 260459 ⟨1,[(7,3),(1,3),(1,3)],9,4,4,10,3,[(1,1),(6,1),(3,3)]⟩ .leaf .leaf))) (.node 298091 ⟨1,[(10,3),(1,3),(1,3)],12,4,4,13,3,[(1,1),(9,1),(3,3)]⟩ (.node 285547 ⟨1,[(9,3),(1,3),(1,3)],11,4,4,12,3,[(1,1),(8,1),(3,3)]⟩ (.node 279163 ⟨1,[(9,1),(1,1),(1,3)],11,4,4,11,3,[(1,1),(8,3),(2,3)]⟩ (.node 273003 ⟨1,[(8,3),(1,3),(1,3)],10,4,4,11,3,[(1,1),(7,1),(3,3)]⟩ .leaf .leaf) .leaf) (.node 291707 ⟨1,[(10,1),(1,1),(1,3)],12,4,4,12,3,[(1,1),(9,3),(2,3)]⟩ .leaf .leaf)) (.node 316795 ⟨1,[(12,1),(1,1),(1,3)],14,4,4,14,3,[(1,1),(11,3),(2,3)]⟩ (.node 310635 ⟨1,[(11,3),(1,3),(1,3)],13,4,4,14,3,[(1,1),(10,1),(3,3)]⟩ (.node 304251 ⟨1,[(11,1),(1,1),(1,3)],13,4,4,13,3,[(1,1),(10,3),(2,3)]⟩ .leaf .leaf) .leaf) (.node 323179 ⟨1,[(12,3),(1,3),(1,3)],14,4,4,15,3,[(1,1),(11,1),(3,3)]⟩ .leaf .leaf)))) (.node 530939 ⟨3,[(1,1),(5,1),(1,3)],7,4,4,7,1,[(1,1),(5,3),(1,3)]⟩ (.node 530379 ⟨3,[(1,1),(2,3),(1,3)],4,4,4,5,1,[(1,1),(2,1),(2,3)]⟩ (.node 530155 ⟨3,[(1,1),(1,3),(1,3)],3,4,4,4,1,[(1,1),(1,1),(2,3)]⟩ (.node 530043 ⟨3,[(1,1),(1,1),(1,3)],3,4,4,3,1,[(1,1),(1,3),(1,3)]⟩ (.node 335723 ⟨1,[(13,3),(1,3),(1,3)],15,4,4,16,3,[(1,1),(12,1),(3,3)]⟩ .leaf .leaf) .leaf) (.node 530267 ⟨3,[(1,1),(2,1),(1,3)],4,4,4,4,1,[(1,1),(2,3),(1,3)]⟩ .leaf .leaf)) (.node 530715 ⟨3,[(1,1),(4,1),(1,3)],6,4,4,6,1,[(1,1),(4,3),(1,3)]⟩ (.node 530603 ⟨3,[(1,1),(3,3),(1,3)],5,4,4,6,1,[(1,1),(3,1),(2,3)]⟩ (.node 530491 ⟨3,[(1,1),(3,1),(1,3)],5,4,4,5,1,[(1,1),(3,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 530827 ⟨3,[(1,1),(4,3),(1,3)],6,4,4,7,1,[(1,1),(4,1),(2,3)]⟩ .leaf .leaf))) (.node 531499 ⟨3,[(1,1),(7,3),(1,3)],9,4,4,10,1,[(1,1),(7,1),(2,3)]⟩ (.node 531275 ⟨3,[(1,1),(6,3),(1,3)],8,4,4,9,1,[(1,1),(6,1),(2,3)]⟩ (.node 531163 ⟨3,[(1,1),(6,1),(1,3)],8,4,4,8,1,[(1,1),(6,3),(1,3)]⟩ (.node 531051 ⟨3,[(1,1),(5,3),(1,3)],7,4,4,8,1,[(1,1),(5,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 531387 ⟨3,[(1,1),(7,1),(1,3)],9,4,4,9,1,[(1,1),(7,3),(1,3)]⟩ .leaf .leaf)) (.node 531835 ⟨3,[(1,1),(9,1),(1,3)],11,4,4,11,1,[(1,1),(9,3),(1,3)]⟩ (.node 531723 ⟨3,[(1,1),(8,3),(1,3)],10,4,4,11,1,[(1,1),(8,1),(2,3)]⟩ (.node 531611 ⟨3,[(1,1),(8,1),(1,3)],10,4,4,10,1,[(1,1),(8,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 531947 ⟨3,[(1,1),(9,3),(1,3)],11,4,4,12,1,[(1,1),(9,1),(2,3)]⟩ .leaf .leaf)))))) (.node 537323 ⟨3,[(1,3),(5,3),(1,3)],7,4,4,8,1,[(2,3),(4,1),(2,3)]⟩ (.node 536427 ⟨3,[(1,3),(1,3),(1,3)],3,4,2,4,1,[(4,3)]⟩ (.node 536327 ⟨3,[(1,3),(1,1),(4,3)],6,4,4,7,1,[(2,1),(4,1),(1,3)]⟩ (.node 532731 ⟨3,[(1,1),(13,1),(1,3)],15,4,4,15,1,[(1,1),(13,3),(1,3)]⟩ (.node 532395 ⟨3,[(1,1),(11,3),(1,3)],13,4,4,14,1,[(1,1),(11,1),(2,3)]⟩ (.node 532283 ⟨3,[(1,1),(11,1),(1,3)],13,4,4,13,1,[(1,1),(11,3),(1,3)]⟩ (.node 532171 ⟨3,[(1,1),(10,3),(1,3)],12,4,4,13,1,[(1,1),(10,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 532619 ⟨3,[(1,1),(12,3),(1,3)],14,4,4,15,1,[(1,1),(12,1),(2,3)]⟩ (.node 532507 ⟨3,[(1,1),(12,1),(1,3)],14,4,4,14,1,[(1,1),(12,3),(1,3)]⟩ .leaf .leaf) .leaf)) (.node 536319 ⟨3,[(1,3),(1,1),(2,3)],4,4,4,5,1,[(2,1),(2,1),(1,3)]⟩ (.node 536315 ⟨3,[(1,3),(1,1),(1,3)],3,4,4,4,1,[(2,1),(1,1),(1,3)]⟩ (.node 532843 ⟨3,[(1,1),(13,3),(1,3)],15,4,4,16,1,[(1,1),(13,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 536323 ⟨3,[(1,3),(1,1),(3,3)],5,4,4,6,1,[(2,1),(3,1),(1,3)]⟩ .leaf .leaf))) (.node 536347 ⟨3,[(1,3),(1,1),(9,3)],11,4,4,12,1,[(2,1),(9,1),(1,3)]⟩ (.node 536339 ⟨3,[(1,3),(1,1),(7,3)],9,4,4,10,1,[(2,1),(7,1),(1,3)]⟩ (.node 536335 ⟨3,[(1,3),(1,1),(6,3)],8,4,4,9,1,[(2,1),(6,1),(1,3)]⟩ (.node 536331 ⟨3,[(1,3),(1,1),(5,3)],7,4,4,8,1,[(2,1),(5,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 536343 ⟨3,[(1,3),(1,1),(8,3)],10,4,4,11,1,[(2,1),(8,1),(1,3)]⟩ .leaf .leaf)) (.node 536359 ⟨3,[(1,3),(1,1),(12,3)],14,4,4,15,1,[(2,1),(12,1),(1,3)]⟩ (.node 536355 ⟨3,[(1,3),(1,1),(11,3)],13,4,4,14,1,[(2,1),(11,1),(1,3)]⟩ (.node 536351 ⟨3,[(1,3),(1,1),(10,3)],12,4,4,13,1,[(2,1),(10,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 536363 ⟨3,[(1,3),(1,1),(13,3)],15,4,4,16,1,[(2,1),(13,1),(1,3)]⟩ .leaf .leaf)))) (.node 536467 ⟨3,[(1,3),(1,3),(11,3)],13,4,4,14,1,[(3,3),(10,1),(1,3)]⟩ (.node 536447 ⟨3,[(1,3),(1,3),(6,3)],8,4,4,9,1,[(3,3),(5,1),(1,3)]⟩ (.node 536439 ⟨3,[(1,3),(1,3),(4,3)],6,4,4,7,1,[(3,3),(3,1),(1,3)]⟩ (.node 536435 ⟨3,[(1,3),(1,3),(3,3)],5,4,4,6,1,[(3,3),(2,1),(1,3)]⟩ (.node 536431 ⟨3,[(1,3),(1,3),(2,3)],4,4,4,5,1,[(3,3),(1,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 536443 ⟨3,[(1,3),(1,3),(5,3)],7,4,4,8,1,[(3,3),(4,1),(1,3)]⟩ .leaf .leaf)) (.node 536459 ⟨3,[(1,3),(1,3),(9,3)],11,4,4,12,1,[(3,3),(8,1),(1,3)]⟩ (.node 536455 ⟨3,[(1,3),(1,3),(8,3)],10,4,4,11,1,[(3,3),(7,1),(1,3)]⟩ (.node 536451 ⟨3,[(1,3),(1,3),(7,3)],9,4,4,10,1,[(3,3),(6,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 536463 ⟨3,[(1,3),(1,3),(10,3)],12,4,4,13,1,[(3,3),(9,1),(1,3)]⟩ .leaf .leaf))) (.node 536763 ⟨3,[(1,3),(3,1),(1,3)],5,4,4,5,1,[(2,3),(2,3),(1,3)]⟩ (.node 536539 ⟨3,[(1,3),(2,1),(1,3)],4,4,4,4,1,[(2,3),(1,3),(1,3)]⟩ (.node 536475 ⟨3,[(1,3),(1,3),(13,3)],15,4,4,16,1,[(3,3),(12,1),(1,3)]⟩ (.node 536471 ⟨3,[(1,3),(1,3),(12,3)],14,4,4,15,1,[(3,3),(11,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 536651 ⟨3,[(1,3),(2,3),(1,3)],4,4,4,5,1,[(2,3),(1,1),(2,3)]⟩ .leaf .leaf)) (.node 537099 ⟨3,[(1,3),(4,3),(1,3)],6,4,4,7,1,[(2,3),(3,1),(2,3)]⟩ (.node 536987 ⟨3,[(1,3),(4,1),(1,3)],6,4,4,6,1,[(2,3),(3,3),(1,3)]⟩ (.node 536875 ⟨3,[(1,3),(3,3),(1,3)],5,4,4,6,1,[(2,3),(2,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 537211 ⟨3,[(1,3),(5,1),(1,3)],7,4,4,7,1,[(2,3),(4,3),(1,3)]⟩ .leaf .leaf))))) (.node 567675 ⟨3,[(4,1),(1,1),(1,3)],6,4,4,6,1,[(1,3),(3,3),(2,3)]⟩ (.node 538555 ⟨3,[(1,3),(11,1),(1,3)],13,4,4,13,1,[(2,3),(10,3),(1,3)]⟩ (.node 537995 ⟨3,[(1,3),(8,3),(1,3)],10,4,4,11,1,[(2,3),(7,1),(2,3)]⟩ (.node 537659 ⟨3,[(1,3),(7,1),(1,3)],9,4,4,9,1,[(2,3),(6,3),(1,3)]⟩ (.node 537547 ⟨3,[(1,3),(6,3),(1,3)],8,4,4,9,1,[(2,3),(5,1),(2,3)]⟩ (.node 537435 ⟨3,[(1,3),(6,1),(1,3)],8,4,4,8,1,[(2,3),(5,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 537883 ⟨3,[(1,3),(8,1),(1,3)],10,4,4,10,1,[(2,3),(7,3),(1,3)]⟩ (.node 537771 ⟨3,[(1,3),(7,3),(1,3)],9,4,4,10,1,[(2,3),(6,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 538331 ⟨3,[(1,3),(10,1),(1,3)],12,4,4,12,1,[(2,3),(9,3),(1,3)]⟩ (.node 538219 ⟨3,[(1,3),(9,3),(1,3)],11,4,4,12,1,[(2,3),(8,1),(2,3)]⟩ (.node 538107 ⟨3,[(1,3),(9,1),(1,3)],11,4,4,11,1,[(2,3),(8,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 538443 ⟨3,[(1,3),(10,3),(1,3)],12,4,4,13,1,[(2,3),(9,1),(2,3)]⟩ .leaf .leaf))) (.node 539115 ⟨3,[(1,3),(13,3),(1,3)],15,4,4,16,1,[(2,3),(12,1),(2,3)]⟩ (.node 538891 ⟨3,[(1,3),(12,3),(1,3)],14,4,4,15,1,[(2,3),(11,1),(2,3)]⟩ (.node 538779 ⟨3,[(1,3),(12,1),(1,3)],14,4,4,14,1,[(2,3),(11,3),(1,3)]⟩ (.node 538667 ⟨3,[(1,3),(11,3),(1,3)],13,4,4,14,1,[(2,3),(10,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 539003 ⟨3,[(1,3),(13,1),(1,3)],15,4,4,15,1,[(2,3),(12,3),(1,3)]⟩ .leaf .leaf)) (.node 555131 ⟨3,[(3,1),(1,1),(1,3)],5,4,4,5,1,[(1,3),(2,3),(2,3)]⟩ (.node 548971 ⟨3,[(2,3),(1,3),(1,3)],4,4,4,5,1,[(1,3),(1,1),(3,3)]⟩ (.node 542587 ⟨3,[(2,1),(1,1),(1,3)],4,4,4,4,1,[(1,3),(1,3),(2,3)]⟩ .leaf .leaf) .leaf) (.node 561515 ⟨3,[(3,3),(1,3),(1,3)],5,4,4,6,1,[(1,3),(2,1),(3,3)]⟩ .leaf .leaf)))) (.node 630395 ⟨3,[(9,1),(1,1),(1,3)],11,4,4,11,1,[(1,3),(8,3),(2,3)]⟩ (.node 599147 ⟨3,[(6,3),(1,3),(1,3)],8,4,4,9,1,[(1,3),(5,1),(3,3)]⟩ (.node 586603 ⟨3,[(5,3),(1,3),(1,3)],7,4,4,8,1,[(1,3),(4,1),(3,3)]⟩ (.node 580219 ⟨3,[(5,1),(1,1),(1,3)],7,4,4,7,1,[(1,3),(4,3),(2,3)]⟩ (.node 574059 ⟨3,[(4,3),(1,3),(1,3)],6,4,4,7,1,[(1,3),(3,1),(3,3)]⟩ .leaf .leaf) .leaf) (.node 592763 ⟨3,[(6,1),(1,1),(1,3)],8,4,4,8,1,[(1,3),(5,3),(2,3)]⟩ .leaf .leaf)) (.node 617851 ⟨3,[(8,1),(1,1),(1,3)],10,4,4,10,1,[(1,3),(7,3),(2,3)]⟩ (.node 611691 ⟨3,[(7,3),(1,3),(1,3)],9,4,4,10,1,[(1,3),(6,1),(3,3)]⟩ (.node 605307 ⟨3,[(7,1),(1,1),(1,3)],9,4,4,9,1,[(1,3),(6,3),(2,3)]⟩ .leaf .leaf) .leaf) (.node 624235 ⟨3,[(8,3),(1,3),(1,3)],10,4,4,11,1,[(1,3),(7,1),(3,3)]⟩ .leaf .leaf))) (.node 661867 ⟨3,[(11,3),(1,3),(1,3)],13,4,4,14,1,[(1,3),(10,1),(3,3)]⟩ (.node 649323 ⟨3,[(10,3),(1,3),(1,3)],12,4,4,13,1,[(1,3),(9,1),(3,3)]⟩ (.node 642939 ⟨3,[(10,1),(1,1),(1,3)],12,4,4,12,1,[(1,3),(9,3),(2,3)]⟩ (.node 636779 ⟨3,[(9,3),(1,3),(1,3)],11,4,4,12,1,[(1,3),(8,1),(3,3)]⟩ .leaf .leaf) .leaf) (.node 655483 ⟨3,[(11,1),(1,1),(1,3)],13,4,4,13,1,[(1,3),(10,3),(2,3)]⟩ .leaf .leaf)) (.node 680571 ⟨3,[(13,1),(1,1),(1,3)],15,4,4,15,1,[(1,3),(12,3),(2,3)]⟩ (.node 674411 ⟨3,[(12,3),(1,3),(1,3)],14,4,4,15,1,[(1,3),(11,1),(3,3)]⟩ (.node 668027 ⟨3,[(12,1),(1,1),(1,3)],14,4,4,14,1,[(1,3),(11,3),(2,3)]⟩ .leaf .leaf) .leaf) (.node 686955 ⟨3,[(13,3),(1,3),(1,3)],15,4,4,16,1,[(1,3),(12,1),(3,3)]⟩ .leaf .leaf)))))))
private def btW5UpTop1 : TUpBst := (.node 180155 ⟨1,[(1,1),(7,1),(1,3)],9,4,4,9,3,[(2,1),(6,3),(1,3)]⟩ btW5UpTop1_L btW5UpTop1_R)
private def btW5UpReg2_L : TUpBst := (.node 3353 ⟨1,[(1,3),(13,1)],14,3,4,15,1,[(2,3),(12,1),(1,1)]⟩ (.node 193 ⟨3,[(7,1)],7,2,4,8,3,[(1,3),(6,1),(1,1)]⟩ (.node 93 ⟨1,[(10,1)],10,2,4,11,1,[(1,1),(9,1),(1,1)]⟩ (.node 73 ⟨1,[(5,1)],5,2,4,6,1,[(1,1),(4,1),(1,1)]⟩ (.node 63 ⟨1,[(2,3)],2,2,4,3,1,[(1,1),(1,3),(1,3)]⟩ (.node 57 ⟨1,[(1,1)],1,2,4,3,1,[(1,3),(1,3),(1,1)]⟩ (.node 3 ⟨3,[],0,1,2,1,3,[(1,3)]⟩ (.node 1 ⟨1,[],0,1,2,1,1,[(1,1)]⟩ .leaf .leaf) .leaf) (.node 61 ⟨1,[(2,1)],2,2,4,3,1,[(1,1),(1,1),(1,1)]⟩ (.node 59 ⟨1,[(1,3)],1,2,2,2,1,[(2,3)]⟩ .leaf .leaf) .leaf)) (.node 69 ⟨1,[(4,1)],4,2,4,5,1,[(1,1),(3,1),(1,1)]⟩ (.node 67 ⟨1,[(3,3)],3,2,4,4,1,[(1,1),(2,3),(1,3)]⟩ (.node 65 ⟨1,[(3,1)],3,2,4,4,1,[(1,1),(2,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 71 ⟨1,[(4,3)],4,2,4,5,1,[(1,1),(3,3),(1,3)]⟩ .leaf .leaf))) (.node 83 ⟨1,[(7,3)],7,2,4,8,1,[(1,1),(6,3),(1,3)]⟩ (.node 79 ⟨1,[(6,3)],6,2,4,7,1,[(1,1),(5,3),(1,3)]⟩ (.node 77 ⟨1,[(6,1)],6,2,4,7,1,[(1,1),(5,1),(1,1)]⟩ (.node 75 ⟨1,[(5,3)],5,2,4,6,1,[(1,1),(4,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 81 ⟨1,[(7,1)],7,2,4,8,1,[(1,1),(6,1),(1,1)]⟩ .leaf .leaf)) (.node 89 ⟨1,[(9,1)],9,2,4,10,1,[(1,1),(8,1),(1,1)]⟩ (.node 87 ⟨1,[(8,3)],8,2,4,9,1,[(1,1),(7,3),(1,3)]⟩ (.node 85 ⟨1,[(8,1)],8,2,4,9,1,[(1,1),(7,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 91 ⟨1,[(9,3)],9,2,4,10,1,[(1,1),(8,3),(1,3)]⟩ .leaf .leaf)))) (.node 173 ⟨3,[(2,1)],2,2,4,3,3,[(1,3),(1,1),(1,1)]⟩ (.node 103 ⟨1,[(12,3)],12,2,4,13,1,[(1,1),(11,3),(1,3)]⟩ (.node 99 ⟨1,[(11,3)],11,2,4,12,1,[(1,1),(10,3),(1,3)]⟩ (.node 97 ⟨1,[(11,1)],11,2,4,12,1,[(1,1),(10,1),(1,1)]⟩ (.node 95 ⟨1,[(10,3)],10,2,4,11,1,[(1,1),(9,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 101 ⟨1,[(12,1)],12,2,4,13,1,[(1,1),(11,1),(1,1)]⟩ .leaf .leaf)) (.node 169 ⟨3,[(1,1)],1,2,2,2,3,[(2,1)]⟩ (.node 107 ⟨1,[(13,3)],13,2,4,14,1,[(1,1),(12,3),(1,3)]⟩ (.node 105 ⟨1,[(13,1)],13,2,4,14,1,[(1,1),(12,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 171 ⟨3,[(1,3)],1,2,4,3,3,[(1,1),(1,1),(1,3)]⟩ .leaf .leaf))) (.node 183 ⟨3,[(4,3)],4,2,4,5,3,[(1,3),(3,3),(1,3)]⟩ (.node 179 ⟨3,[(3,3)],3,2,4,4,3,[(1,3),(2,3),(1,3)]⟩ (.node 177 ⟨3,[(3,1)],3,2,4,4,3,[(1,3),(2,1),(1,1)]⟩ (.node 175 ⟨3,[(2,3)],2,2,4,3,3,[(1,3),(1,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 181 ⟨3,[(4,1)],4,2,4,5,3,[(1,3),(3,1),(1,1)]⟩ .leaf .leaf)) (.node 189 ⟨3,[(6,1)],6,2,4,7,3,[(1,3),(5,1),(1,1)]⟩ (.node 187 ⟨3,[(5,3)],5,2,4,6,3,[(1,3),(4,3),(1,3)]⟩ (.node 185 ⟨3,[(5,1)],5,2,4,6,3,[(1,3),(4,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 191 ⟨3,[(6,3)],6,2,4,7,3,[(1,3),(5,3),(1,3)]⟩ .leaf .leaf))))) (.node 3313 ⟨1,[(1,3),(3,1)],4,3,4,5,1,[(2,3),(2,1),(1,1)]⟩ (.node 215 ⟨3,[(12,3)],12,2,4,13,3,[(1,3),(11,3),(1,3)]⟩ (.node 205 ⟨3,[(10,1)],10,2,4,11,3,[(1,3),(9,1),(1,1)]⟩ (.node 199 ⟨3,[(8,3)],8,2,4,9,3,[(1,3),(7,3),(1,3)]⟩ (.node 197 ⟨3,[(8,1)],8,2,4,9,3,[(1,3),(7,1),(1,1)]⟩ (.node 195 ⟨3,[(7,3)],7,2,4,8,3,[(1,3),(6,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 203 ⟨3,[(9,3)],9,2,4,10,3,[(1,3),(8,3),(1,3)]⟩ (.node 201 ⟨3,[(9,1)],9,2,4,10,3,[(1,3),(8,1),(1,1)]⟩ .leaf .leaf) .leaf)) (.node 211 ⟨3,[(11,3)],11,2,4,12,3,[(1,3),(10,3),(1,3)]⟩ (.node 209 ⟨3,[(11,1)],11,2,4,12,3,[(1,3),(10,1),(1,1)]⟩ (.node 207 ⟨3,[(10,3)],10,2,4,11,3,[(1,3),(9,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 213 ⟨3,[(12,1)],12,2,4,13,3,[(1,3),(11,1),(1,1)]⟩ .leaf .leaf))) (.node 3199 ⟨1,[(1,1),(2,3)],3,3,4,4,1,[(1,3),(1,3),(2,3)]⟩ (.node 3193 ⟨1,[(1,1),(1,1)],2,3,4,4,1,[(1,3),(2,3),(1,1)]⟩ (.node 219 ⟨3,[(13,3)],13,2,4,14,3,[(1,3),(12,3),(1,3)]⟩ (.node 217 ⟨3,[(13,1)],13,2,4,14,3,[(1,3),(12,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 3195 ⟨1,[(1,1),(1,3)],2,3,4,3,1,[(1,3),(1,1),(1,3)]⟩ .leaf .leaf)) (.node 3309 ⟨1,[(1,3),(2,1)],3,3,4,4,1,[(2,3),(1,1),(1,1)]⟩ (.node 3307 ⟨1,[(1,3),(1,3)],2,3,4,4,1,[(2,1),(1,1),(1,3)]⟩ (.node 3305 ⟨1,[(1,3),(1,1)],2,3,2,3,1,[(3,1)]⟩ .leaf .leaf) .leaf) (.node 3311 ⟨1,[(1,3),(2,3)],3,3,4,4,1,[(2,3),(1,3),(1,3)]⟩ .leaf .leaf)))) (.node 3333 ⟨1,[(1,3),(8,1)],9,3,4,10,1,[(2,3),(7,1),(1,1)]⟩ (.node 3323 ⟨1,[(1,3),(5,3)],6,3,4,7,1,[(2,3),(4,3),(1,3)]⟩ (.node 3319 ⟨1,[(1,3),(4,3)],5,3,4,6,1,[(2,3),(3,3),(1,3)]⟩ (.node 3317 ⟨1,[(1,3),(4,1)],5,3,4,6,1,[(2,3),(3,1),(1,1)]⟩ (.node 3315 ⟨1,[(1,3),(3,3)],4,3,4,5,1,[(2,3),(2,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3321 ⟨1,[(1,3),(5,1)],6,3,4,7,1,[(2,3),(4,1),(1,1)]⟩ .leaf .leaf)) (.node 3329 ⟨1,[(1,3),(7,1)],8,3,4,9,1,[(2,3),(6,1),(1,1)]⟩ (.node 3327 ⟨1,[(1,3),(6,3)],7,3,4,8,1,[(2,3),(5,3),(1,3)]⟩ (.node 3325 ⟨1,[(1,3),(6,1)],7,3,4,8,1,[(2,3),(5,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 3331 ⟨1,[(1,3),(7,3)],8,3,4,9,1,[(2,3),(6,3),(1,3)]⟩ .leaf .leaf))) (.node 3343 ⟨1,[(1,3),(10,3)],11,3,4,12,1,[(2,3),(9,3),(1,3)]⟩ (.node 3339 ⟨1,[(1,3),(9,3)],10,3,4,11,1,[(2,3),(8,3),(1,3)]⟩ (.node 3337 ⟨1,[(1,3),(9,1)],10,3,4,11,1,[(2,3),(8,1),(1,1)]⟩ (.node 3335 ⟨1,[(1,3),(8,3)],9,3,4,10,1,[(2,3),(7,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3341 ⟨1,[(1,3),(10,1)],11,3,4,12,1,[(2,3),(9,1),(1,1)]⟩ .leaf .leaf)) (.node 3349 ⟨1,[(1,3),(12,1)],13,3,4,14,1,[(2,3),(11,1),(1,1)]⟩ (.node 3347 ⟨1,[(1,3),(11,3)],12,3,4,13,1,[(2,3),(10,3),(1,3)]⟩ (.node 3345 ⟨1,[(1,3),(11,1)],12,3,4,13,1,[(2,3),(10,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 3351 ⟨1,[(1,3),(12,3)],13,3,4,14,1,[(2,3),(11,3),(1,3)]⟩ .leaf .leaf)))))) (.node 9495 ⟨3,[(1,1),(8,3)],9,3,4,10,3,[(2,1),(7,3),(1,3)]⟩ (.node 5545 ⟨1,[(11,3),(1,1)],12,3,4,13,1,[(1,1),(10,3),(2,1)]⟩ (.node 4425 ⟨1,[(6,3),(1,1)],7,3,4,8,1,[(1,1),(5,3),(2,1)]⟩ (.node 3867 ⟨1,[(4,1),(1,3)],5,3,4,6,1,[(1,1),(3,1),(2,3)]⟩ (.node 3529 ⟨1,[(2,3),(1,1)],3,3,4,4,1,[(1,1),(1,3),(2,1)]⟩ (.node 3419 ⟨1,[(2,1),(1,3)],3,3,4,4,1,[(1,1),(1,1),(2,3)]⟩ (.node 3355 ⟨1,[(1,3),(13,3)],14,3,4,15,1,[(2,3),(12,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3753 ⟨1,[(3,3),(1,1)],4,3,4,5,1,[(1,1),(2,3),(2,1)]⟩ (.node 3643 ⟨1,[(3,1),(1,3)],4,3,4,5,1,[(1,1),(2,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 4201 ⟨1,[(5,3),(1,1)],6,3,4,7,1,[(1,1),(4,3),(2,1)]⟩ (.node 4091 ⟨1,[(5,1),(1,3)],6,3,4,7,1,[(1,1),(4,1),(2,3)]⟩ (.node 3977 ⟨1,[(4,3),(1,1)],5,3,4,6,1,[(1,1),(3,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 4315 ⟨1,[(6,1),(1,3)],7,3,4,8,1,[(1,1),(5,1),(2,3)]⟩ .leaf .leaf))) (.node 4987 ⟨1,[(9,1),(1,3)],10,3,4,11,1,[(1,1),(8,1),(2,3)]⟩ (.node 4763 ⟨1,[(8,1),(1,3)],9,3,4,10,1,[(1,1),(7,1),(2,3)]⟩ (.node 4649 ⟨1,[(7,3),(1,1)],8,3,4,9,1,[(1,1),(6,3),(2,1)]⟩ (.node 4539 ⟨1,[(7,1),(1,3)],8,3,4,9,1,[(1,1),(6,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 4873 ⟨1,[(8,3),(1,1)],9,3,4,10,1,[(1,1),(7,3),(2,1)]⟩ .leaf .leaf)) (.node 5321 ⟨1,[(10,3),(1,1)],11,3,4,12,1,[(1,1),(9,3),(2,1)]⟩ (.node 5211 ⟨1,[(10,1),(1,3)],11,3,4,12,1,[(1,1),(9,1),(2,3)]⟩ (.node 5097 ⟨1,[(9,3),(1,1)],10,3,4,11,1,[(1,1),(8,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 5435 ⟨1,[(11,1),(1,3)],12,3,4,13,1,[(1,1),(10,1),(2,3)]⟩ .leaf .leaf)))) (.node 9475 ⟨3,[(1,1),(3,3)],4,3,4,5,3,[(2,1),(2,3),(1,3)]⟩ (.node 9465 ⟨3,[(1,1),(1,1)],2,3,4,4,3,[(2,3),(1,3),(1,1)]⟩ (.node 5883 ⟨1,[(13,1),(1,3)],14,3,4,15,1,[(1,1),(12,1),(2,3)]⟩ (.node 5769 ⟨1,[(12,3),(1,1)],13,3,4,14,1,[(1,1),(11,3),(2,1)]⟩ (.node 5659 ⟨1,[(12,1),(1,3)],13,3,4,14,1,[(1,1),(11,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 5993 ⟨1,[(13,3),(1,1)],14,3,4,15,1,[(1,1),(12,3),(2,1)]⟩ .leaf .leaf)) (.node 9471 ⟨3,[(1,1),(2,3)],3,3,4,4,3,[(2,1),(1,3),(1,3)]⟩ (.node 9469 ⟨3,[(1,1),(2,1)],3,3,4,4,3,[(2,1),(1,1),(1,1)]⟩ (.node 9467 ⟨3,[(1,1),(1,3)],2,3,2,3,3,[(3,3)]⟩ .leaf .leaf) .leaf) (.node 9473 ⟨3,[(1,1),(3,1)],4,3,4,5,3,[(2,1),(2,1),(1,1)]⟩ .leaf .leaf))) (.node 9485 ⟨3,[(1,1),(6,1)],7,3,4,8,3,[(2,1),(5,1),(1,1)]⟩ (.node 9481 ⟨3,[(1,1),(5,1)],6,3,4,7,3,[(2,1),(4,1),(1,1)]⟩ (.node 9479 ⟨3,[(1,1),(4,3)],5,3,4,6,3,[(2,1),(3,3),(1,3)]⟩ (.node 9477 ⟨3,[(1,1),(4,1)],5,3,4,6,3,[(2,1),(3,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 9483 ⟨3,[(1,1),(5,3)],6,3,4,7,3,[(2,1),(4,3),(1,3)]⟩ .leaf .leaf)) (.node 9491 ⟨3,[(1,1),(7,3)],8,3,4,9,3,[(2,1),(6,3),(1,3)]⟩ (.node 9489 ⟨3,[(1,1),(7,1)],8,3,4,9,3,[(2,1),(6,1),(1,1)]⟩ (.node 9487 ⟨3,[(1,1),(6,3)],7,3,4,8,3,[(2,1),(5,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 9493 ⟨3,[(1,1),(8,1)],9,3,4,10,3,[(2,1),(7,1),(1,1)]⟩ .leaf .leaf))))) (.node 10363 ⟨3,[(5,1),(1,3)],6,3,4,7,3,[(1,3),(4,1),(2,3)]⟩ (.node 9515 ⟨3,[(1,1),(13,3)],14,3,4,15,3,[(2,1),(12,3),(1,3)]⟩ (.node 9505 ⟨3,[(1,1),(11,1)],12,3,4,13,3,[(2,1),(10,1),(1,1)]⟩ (.node 9501 ⟨3,[(1,1),(10,1)],11,3,4,12,3,[(2,1),(9,1),(1,1)]⟩ (.node 9499 ⟨3,[(1,1),(9,3)],10,3,4,11,3,[(2,1),(8,3),(1,3)]⟩ (.node 9497 ⟨3,[(1,1),(9,1)],10,3,4,11,3,[(2,1),(8,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 9503 ⟨3,[(1,1),(10,3)],11,3,4,12,3,[(2,1),(9,3),(1,3)]⟩ .leaf .leaf)) (.node 9511 ⟨3,[(1,1),(12,3)],13,3,4,14,3,[(2,1),(11,3),(1,3)]⟩ (.node 9509 ⟨3,[(1,1),(12,1)],13,3,4,14,3,[(2,1),(11,1),(1,1)]⟩ (.node 9507 ⟨3,[(1,1),(11,3)],12,3,4,13,3,[(2,1),(10,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 9513 ⟨3,[(1,1),(13,1)],14,3,4,15,3,[(2,1),(12,1),(1,1)]⟩ .leaf .leaf))) (.node 9801 ⟨3,[(2,3),(1,1)],3,3,4,4,3,[(1,3),(1,3),(2,1)]⟩ (.node 9581 ⟨3,[(1,3),(2,1)],3,3,4,4,3,[(1,1),(1,1),(2,1)]⟩ (.node 9579 ⟨3,[(1,3),(1,3)],2,3,4,4,3,[(1,1),(2,1),(1,3)]⟩ (.node 9577 ⟨3,[(1,3),(1,1)],2,3,4,3,3,[(1,1),(1,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 9691 ⟨3,[(2,1),(1,3)],3,3,4,4,3,[(1,3),(1,1),(2,3)]⟩ .leaf .leaf)) (.node 10139 ⟨3,[(4,1),(1,3)],5,3,4,6,3,[(1,3),(3,1),(2,3)]⟩ (.node 10025 ⟨3,[(3,3),(1,1)],4,3,4,5,3,[(1,3),(2,3),(2,1)]⟩ (.node 9915 ⟨3,[(3,1),(1,3)],4,3,4,5,3,[(1,3),(2,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 10249 ⟨3,[(4,3),(1,1)],5,3,4,6,3,[(1,3),(3,3),(2,1)]⟩ .leaf .leaf)))) (.node 11483 ⟨3,[(10,1),(1,3)],11,3,4,12,3,[(1,3),(9,1),(2,3)]⟩ (.node 10921 ⟨3,[(7,3),(1,1)],8,3,4,9,3,[(1,3),(6,3),(2,1)]⟩ (.node 10697 ⟨3,[(6,3),(1,1)],7,3,4,8,3,[(1,3),(5,3),(2,1)]⟩ (.node 10587 ⟨3,[(6,1),(1,3)],7,3,4,8,3,[(1,3),(5,1),(2,3)]⟩ (.node 10473 ⟨3,[(5,3),(1,1)],6,3,4,7,3,[(1,3),(4,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 10811 ⟨3,[(7,1),(1,3)],8,3,4,9,3,[(1,3),(6,1),(2,3)]⟩ .leaf .leaf)) (.node 11259 ⟨3,[(9,1),(1,3)],10,3,4,11,3,[(1,3),(8,1),(2,3)]⟩ (.node 11145 ⟨3,[(8,3),(1,1)],9,3,4,10,3,[(1,3),(7,3),(2,1)]⟩ (.node 11035 ⟨3,[(8,1),(1,3)],9,3,4,10,3,[(1,3),(7,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 11369 ⟨3,[(9,3),(1,1)],10,3,4,11,3,[(1,3),(8,3),(2,1)]⟩ .leaf .leaf))) (.node 12041 ⟨3,[(12,3),(1,1)],13,3,4,14,3,[(1,3),(11,3),(2,1)]⟩ (.node 11817 ⟨3,[(11,3),(1,1)],12,3,4,13,3,[(1,3),(10,3),(2,1)]⟩ (.node 11707 ⟨3,[(11,1),(1,3)],12,3,4,13,3,[(1,3),(10,1),(2,3)]⟩ (.node 11593 ⟨3,[(10,3),(1,1)],11,3,4,12,3,[(1,3),(9,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 11931 ⟨3,[(12,1),(1,3)],13,3,4,14,3,[(1,3),(11,1),(2,3)]⟩ .leaf .leaf)) (.node 178809 ⟨1,[(1,1),(1,1),(1,1)],3,4,4,5,1,[(1,3),(3,3),(1,1)]⟩ (.node 12265 ⟨3,[(13,3),(1,1)],14,3,4,15,3,[(1,3),(12,3),(2,1)]⟩ (.node 12155 ⟨3,[(13,1),(1,3)],14,3,4,15,3,[(1,3),(12,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 178811 ⟨1,[(1,1),(1,1),(1,3)],3,4,4,4,1,[(1,3),(2,1),(1,3)]⟩ .leaf .leaf)))))))
private def btW5UpReg2_R : TUpBst := (.node 530043 ⟨3,[(1,1),(1,1),(1,3)],3,4,4,4,3,[(2,3),(1,1),(1,3)]⟩ (.node 186313 ⟨1,[(1,3),(6,3),(1,1)],8,4,4,9,1,[(2,3),(5,3),(2,1)]⟩ (.node 185117 ⟨1,[(1,3),(1,1),(10,1)],12,4,4,13,1,[(3,1),(9,1),(1,1)]⟩ (.node 185097 ⟨1,[(1,3),(1,1),(5,1)],7,4,4,8,1,[(3,1),(4,1),(1,1)]⟩ (.node 185087 ⟨1,[(1,3),(1,1),(2,3)],4,4,4,5,1,[(3,1),(1,3),(1,3)]⟩ (.node 185081 ⟨1,[(1,3),(1,1),(1,1)],3,4,4,5,1,[(3,3),(1,3),(1,1)]⟩ (.node 179145 ⟨1,[(1,1),(2,3),(1,1)],4,4,4,5,1,[(1,3),(1,3),(3,1)]⟩ (.node 178921 ⟨1,[(1,1),(1,3),(1,1)],3,4,4,4,1,[(1,3),(1,1),(2,1)]⟩ .leaf .leaf) .leaf) (.node 185085 ⟨1,[(1,3),(1,1),(2,1)],4,4,4,5,1,[(3,1),(1,1),(1,1)]⟩ (.node 185083 ⟨1,[(1,3),(1,1),(1,3)],3,4,2,4,1,[(4,3)]⟩ .leaf .leaf) .leaf)) (.node 185093 ⟨1,[(1,3),(1,1),(4,1)],6,4,4,7,1,[(3,1),(3,1),(1,1)]⟩ (.node 185091 ⟨1,[(1,3),(1,1),(3,3)],5,4,4,6,1,[(3,1),(2,3),(1,3)]⟩ (.node 185089 ⟨1,[(1,3),(1,1),(3,1)],5,4,4,6,1,[(3,1),(2,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 185095 ⟨1,[(1,3),(1,1),(4,3)],6,4,4,7,1,[(3,1),(3,3),(1,3)]⟩ .leaf .leaf))) (.node 185107 ⟨1,[(1,3),(1,1),(7,3)],9,4,4,10,1,[(3,1),(6,3),(1,3)]⟩ (.node 185103 ⟨1,[(1,3),(1,1),(6,3)],8,4,4,9,1,[(3,1),(5,3),(1,3)]⟩ (.node 185101 ⟨1,[(1,3),(1,1),(6,1)],8,4,4,9,1,[(3,1),(5,1),(1,1)]⟩ (.node 185099 ⟨1,[(1,3),(1,1),(5,3)],7,4,4,8,1,[(3,1),(4,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 185105 ⟨1,[(1,3),(1,1),(7,1)],9,4,4,10,1,[(3,1),(6,1),(1,1)]⟩ .leaf .leaf)) (.node 185113 ⟨1,[(1,3),(1,1),(9,1)],11,4,4,12,1,[(3,1),(8,1),(1,1)]⟩ (.node 185111 ⟨1,[(1,3),(1,1),(8,3)],10,4,4,11,1,[(3,1),(7,3),(1,3)]⟩ (.node 185109 ⟨1,[(1,3),(1,1),(8,1)],10,4,4,11,1,[(3,1),(7,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 185115 ⟨1,[(1,3),(1,1),(9,3)],11,4,4,12,1,[(3,1),(8,3),(1,3)]⟩ .leaf .leaf)))) (.node 185197 ⟨1,[(1,3),(1,3),(2,1)],4,4,4,5,1,[(2,1),(1,1),(2,1)]⟩ (.node 185127 ⟨1,[(1,3),(1,1),(12,3)],14,4,4,15,1,[(3,1),(11,3),(1,3)]⟩ (.node 185123 ⟨1,[(1,3),(1,1),(11,3)],13,4,4,14,1,[(3,1),(10,3),(1,3)]⟩ (.node 185121 ⟨1,[(1,3),(1,1),(11,1)],13,4,4,14,1,[(3,1),(10,1),(1,1)]⟩ (.node 185119 ⟨1,[(1,3),(1,1),(10,3)],12,4,4,13,1,[(3,1),(9,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 185125 ⟨1,[(1,3),(1,1),(12,1)],14,4,4,15,1,[(3,1),(11,1),(1,1)]⟩ .leaf .leaf)) (.node 185193 ⟨1,[(1,3),(1,3),(1,1)],3,4,4,4,1,[(2,1),(1,3),(1,1)]⟩ (.node 185131 ⟨1,[(1,3),(1,1),(13,3)],15,4,4,16,1,[(3,1),(12,3),(1,3)]⟩ (.node 185129 ⟨1,[(1,3),(1,1),(13,1)],15,4,4,16,1,[(3,1),(12,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 185195 ⟨1,[(1,3),(1,3),(1,3)],3,4,4,5,1,[(2,1),(2,1),(1,3)]⟩ .leaf .leaf))) (.node 185755 ⟨1,[(1,3),(4,1),(1,3)],6,4,4,7,1,[(2,3),(3,1),(2,3)]⟩ (.node 185531 ⟨1,[(1,3),(3,1),(1,3)],5,4,4,6,1,[(2,3),(2,1),(2,3)]⟩ (.node 185417 ⟨1,[(1,3),(2,3),(1,1)],4,4,4,5,1,[(2,3),(1,3),(2,1)]⟩ (.node 185307 ⟨1,[(1,3),(2,1),(1,3)],4,4,4,5,1,[(2,3),(1,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 185641 ⟨1,[(1,3),(3,3),(1,1)],5,4,4,6,1,[(2,3),(2,3),(2,1)]⟩ .leaf .leaf)) (.node 186089 ⟨1,[(1,3),(5,3),(1,1)],7,4,4,8,1,[(2,3),(4,3),(2,1)]⟩ (.node 185979 ⟨1,[(1,3),(5,1),(1,3)],7,4,4,8,1,[(2,3),(4,1),(2,3)]⟩ (.node 185865 ⟨1,[(1,3),(4,3),(1,1)],6,4,4,7,1,[(2,3),(3,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 186203 ⟨1,[(1,3),(6,1),(1,3)],8,4,4,9,1,[(2,3),(5,1),(2,3)]⟩ .leaf .leaf))))) (.node 222715 ⟨1,[(4,3),(1,1),(1,3)],6,4,4,7,1,[(1,1),(3,3),(3,3)]⟩ (.node 187433 ⟨1,[(1,3),(11,3),(1,1)],13,4,4,14,1,[(2,3),(10,3),(2,1)]⟩ (.node 186875 ⟨1,[(1,3),(9,1),(1,3)],11,4,4,12,1,[(2,3),(8,1),(2,3)]⟩ (.node 186651 ⟨1,[(1,3),(8,1),(1,3)],10,4,4,11,1,[(2,3),(7,1),(2,3)]⟩ (.node 186537 ⟨1,[(1,3),(7,3),(1,1)],9,4,4,10,1,[(2,3),(6,3),(2,1)]⟩ (.node 186427 ⟨1,[(1,3),(7,1),(1,3)],9,4,4,10,1,[(2,3),(6,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 186761 ⟨1,[(1,3),(8,3),(1,1)],10,4,4,11,1,[(2,3),(7,3),(2,1)]⟩ .leaf .leaf)) (.node 187209 ⟨1,[(1,3),(10,3),(1,1)],12,4,4,13,1,[(2,3),(9,3),(2,1)]⟩ (.node 187099 ⟨1,[(1,3),(10,1),(1,3)],12,4,4,13,1,[(2,3),(9,1),(2,3)]⟩ (.node 186985 ⟨1,[(1,3),(9,3),(1,1)],11,4,4,12,1,[(2,3),(8,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 187323 ⟨1,[(1,3),(11,1),(1,3)],13,4,4,14,1,[(2,3),(10,1),(2,3)]⟩ .leaf .leaf))) (.node 191465 ⟨1,[(2,1),(1,3),(1,1)],4,4,4,5,1,[(1,1),(1,1),(3,1)]⟩ (.node 187771 ⟨1,[(1,3),(13,1),(1,3)],15,4,4,16,1,[(2,3),(12,1),(2,3)]⟩ (.node 187657 ⟨1,[(1,3),(12,3),(1,1)],14,4,4,15,1,[(2,3),(11,3),(2,1)]⟩ (.node 187547 ⟨1,[(1,3),(12,1),(1,3)],14,4,4,15,1,[(2,3),(11,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 187881 ⟨1,[(1,3),(13,3),(1,1)],15,4,4,16,1,[(2,3),(12,3),(2,1)]⟩ .leaf .leaf)) (.node 210171 ⟨1,[(3,3),(1,1),(1,3)],5,4,4,6,1,[(1,1),(2,3),(3,3)]⟩ (.node 204009 ⟨1,[(3,1),(1,3),(1,1)],5,4,4,6,1,[(1,1),(2,1),(3,1)]⟩ (.node 197627 ⟨1,[(2,3),(1,1),(1,3)],4,4,4,5,1,[(1,1),(1,3),(3,3)]⟩ .leaf .leaf) .leaf) (.node 216553 ⟨1,[(4,1),(1,3),(1,1)],6,4,4,7,1,[(1,1),(3,1),(3,1)]⟩ .leaf .leaf)))) (.node 285435 ⟨1,[(9,3),(1,1),(1,3)],11,4,4,12,1,[(1,1),(8,3),(3,3)]⟩ (.node 254185 ⟨1,[(7,1),(1,3),(1,1)],9,4,4,10,1,[(1,1),(6,1),(3,1)]⟩ (.node 241641 ⟨1,[(6,1),(1,3),(1,1)],8,4,4,9,1,[(1,1),(5,1),(3,1)]⟩ (.node 235259 ⟨1,[(5,3),(1,1),(1,3)],7,4,4,8,1,[(1,1),(4,3),(3,3)]⟩ (.node 229097 ⟨1,[(5,1),(1,3),(1,1)],7,4,4,8,1,[(1,1),(4,1),(3,1)]⟩ .leaf .leaf) .leaf) (.node 247803 ⟨1,[(6,3),(1,1),(1,3)],8,4,4,9,1,[(1,1),(5,3),(3,3)]⟩ .leaf .leaf)) (.node 272891 ⟨1,[(8,3),(1,1),(1,3)],10,4,4,11,1,[(1,1),(7,3),(3,3)]⟩ (.node 266729 ⟨1,[(8,1),(1,3),(1,1)],10,4,4,11,1,[(1,1),(7,1),(3,1)]⟩ (.node 260347 ⟨1,[(7,3),(1,1),(1,3)],9,4,4,10,1,[(1,1),(6,3),(3,3)]⟩ .leaf .leaf) .leaf) (.node 279273 ⟨1,[(9,1),(1,3),(1,1)],11,4,4,12,1,[(1,1),(8,1),(3,1)]⟩ .leaf .leaf))) (.node 316905 ⟨1,[(12,1),(1,3),(1,1)],14,4,4,15,1,[(1,1),(11,1),(3,1)]⟩ (.node 304361 ⟨1,[(11,1),(1,3),(1,1)],13,4,4,14,1,[(1,1),(10,1),(3,1)]⟩ (.node 297979 ⟨1,[(10,3),(1,1),(1,3)],12,4,4,13,1,[(1,1),(9,3),(3,3)]⟩ (.node 291817 ⟨1,[(10,1),(1,3),(1,1)],12,4,4,13,1,[(1,1),(9,1),(3,1)]⟩ .leaf .leaf) .leaf) (.node 310523 ⟨1,[(11,3),(1,1),(1,3)],13,4,4,14,1,[(1,1),(10,3),(3,3)]⟩ .leaf .leaf)) (.node 335611 ⟨1,[(13,3),(1,1),(1,3)],15,4,4,16,1,[(1,1),(12,3),(3,3)]⟩ (.node 329449 ⟨1,[(13,1),(1,3),(1,1)],15,4,4,16,1,[(1,1),(12,1),(3,1)]⟩ (.node 323067 ⟨1,[(12,3),(1,1),(1,3)],14,4,4,15,1,[(1,1),(11,3),(3,3)]⟩ .leaf .leaf) .leaf) (.node 530041 ⟨3,[(1,1),(1,1),(1,1)],3,4,4,5,3,[(2,3),(2,3),(1,1)]⟩ .leaf .leaf)))))) (.node 531721 ⟨3,[(1,1),(8,3),(1,1)],10,4,4,11,3,[(2,1),(7,3),(2,1)]⟩ (.node 530191 ⟨3,[(1,1),(1,3),(10,3)],12,4,4,13,3,[(3,3),(9,3),(1,3)]⟩ (.node 530171 ⟨3,[(1,1),(1,3),(5,3)],7,4,4,8,3,[(3,3),(4,3),(1,3)]⟩ (.node 530161 ⟨3,[(1,1),(1,3),(3,1)],5,4,4,6,3,[(3,3),(2,1),(1,1)]⟩ (.node 530155 ⟨3,[(1,1),(1,3),(1,3)],3,4,4,5,3,[(3,1),(1,1),(1,3)]⟩ (.node 530153 ⟨3,[(1,1),(1,3),(1,1)],3,4,2,4,3,[(4,1)]⟩ (.node 530047 ⟨3,[(1,1),(1,1),(2,3)],4,4,4,5,3,[(2,3),(1,3),(2,3)]⟩ .leaf .leaf) .leaf) (.node 530159 ⟨3,[(1,1),(1,3),(2,3)],4,4,4,5,3,[(3,3),(1,3),(1,3)]⟩ (.node 530157 ⟨3,[(1,1),(1,3),(2,1)],4,4,4,5,3,[(3,3),(1,1),(1,1)]⟩ .leaf .leaf) .leaf)) (.node 530167 ⟨3,[(1,1),(1,3),(4,3)],6,4,4,7,3,[(3,3),(3,3),(1,3)]⟩ (.node 530165 ⟨3,[(1,1),(1,3),(4,1)],6,4,4,7,3,[(3,3),(3,1),(1,1)]⟩ (.node 530163 ⟨3,[(1,1),(1,3),(3,3)],5,4,4,6,3,[(3,3),(2,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 530169 ⟨3,[(1,1),(1,3),(5,1)],7,4,4,8,3,[(3,3),(4,1),(1,1)]⟩ .leaf .leaf))) (.node 530181 ⟨3,[(1,1),(1,3),(8,1)],10,4,4,11,3,[(3,3),(7,1),(1,1)]⟩ (.node 530177 ⟨3,[(1,1),(1,3),(7,1)],9,4,4,10,3,[(3,3),(6,1),(1,1)]⟩ (.node 530175 ⟨3,[(1,1),(1,3),(6,3)],8,4,4,9,3,[(3,3),(5,3),(1,3)]⟩ (.node 530173 ⟨3,[(1,1),(1,3),(6,1)],8,4,4,9,3,[(3,3),(5,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 530179 ⟨3,[(1,1),(1,3),(7,3)],9,4,4,10,3,[(3,3),(6,3),(1,3)]⟩ .leaf .leaf)) (.node 530187 ⟨3,[(1,1),(1,3),(9,3)],11,4,4,12,3,[(3,3),(8,3),(1,3)]⟩ (.node 530185 ⟨3,[(1,1),(1,3),(9,1)],11,4,4,12,3,[(3,3),(8,1),(1,1)]⟩ (.node 530183 ⟨3,[(1,1),(1,3),(8,3)],10,4,4,11,3,[(3,3),(7,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 530189 ⟨3,[(1,1),(1,3),(10,1)],12,4,4,13,3,[(3,3),(9,1),(1,1)]⟩ .leaf .leaf)))) (.node 530601 ⟨3,[(1,1),(3,3),(1,1)],5,4,4,6,3,[(2,1),(2,3),(2,1)]⟩ (.node 530201 ⟨3,[(1,1),(1,3),(13,1)],15,4,4,16,3,[(3,3),(12,1),(1,1)]⟩ (.node 530197 ⟨3,[(1,1),(1,3),(12,1)],14,4,4,15,3,[(3,3),(11,1),(1,1)]⟩ (.node 530195 ⟨3,[(1,1),(1,3),(11,3)],13,4,4,14,3,[(3,3),(10,3),(1,3)]⟩ (.node 530193 ⟨3,[(1,1),(1,3),(11,1)],13,4,4,14,3,[(3,3),(10,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 530199 ⟨3,[(1,1),(1,3),(12,3)],14,4,4,15,3,[(3,3),(11,3),(1,3)]⟩ .leaf .leaf)) (.node 530377 ⟨3,[(1,1),(2,3),(1,1)],4,4,4,5,3,[(2,1),(1,3),(2,1)]⟩ (.node 530267 ⟨3,[(1,1),(2,1),(1,3)],4,4,4,5,3,[(2,1),(1,1),(2,3)]⟩ (.node 530203 ⟨3,[(1,1),(1,3),(13,3)],15,4,4,16,3,[(3,3),(12,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 530491 ⟨3,[(1,1),(3,1),(1,3)],5,4,4,6,3,[(2,1),(2,1),(2,3)]⟩ .leaf .leaf))) (.node 531163 ⟨3,[(1,1),(6,1),(1,3)],8,4,4,9,3,[(2,1),(5,1),(2,3)]⟩ (.node 530939 ⟨3,[(1,1),(5,1),(1,3)],7,4,4,8,3,[(2,1),(4,1),(2,3)]⟩ (.node 530825 ⟨3,[(1,1),(4,3),(1,1)],6,4,4,7,3,[(2,1),(3,3),(2,1)]⟩ (.node 530715 ⟨3,[(1,1),(4,1),(1,3)],6,4,4,7,3,[(2,1),(3,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 531049 ⟨3,[(1,1),(5,3),(1,1)],7,4,4,8,3,[(2,1),(4,3),(2,1)]⟩ .leaf .leaf)) (.node 531497 ⟨3,[(1,1),(7,3),(1,1)],9,4,4,10,3,[(2,1),(6,3),(2,1)]⟩ (.node 531387 ⟨3,[(1,1),(7,1),(1,3)],9,4,4,10,3,[(2,1),(6,1),(2,3)]⟩ (.node 531273 ⟨3,[(1,1),(6,3),(1,1)],8,4,4,9,3,[(2,1),(5,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 531611 ⟨3,[(1,1),(8,1),(1,3)],10,4,4,11,3,[(2,1),(7,1),(2,3)]⟩ .leaf .leaf))))) (.node 567785 ⟨3,[(4,1),(1,3),(1,1)],6,4,4,7,3,[(1,3),(3,1),(3,1)]⟩ (.node 532841 ⟨3,[(1,1),(13,3),(1,1)],15,4,4,16,3,[(2,1),(12,3),(2,1)]⟩ (.node 532283 ⟨3,[(1,1),(11,1),(1,3)],13,4,4,14,3,[(2,1),(10,1),(2,3)]⟩ (.node 532059 ⟨3,[(1,1),(10,1),(1,3)],12,4,4,13,3,[(2,1),(9,1),(2,3)]⟩ (.node 531945 ⟨3,[(1,1),(9,3),(1,1)],11,4,4,12,3,[(2,1),(8,3),(2,1)]⟩ (.node 531835 ⟨3,[(1,1),(9,1),(1,3)],11,4,4,12,3,[(2,1),(8,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 532169 ⟨3,[(1,1),(10,3),(1,1)],12,4,4,13,3,[(2,1),(9,3),(2,1)]⟩ .leaf .leaf)) (.node 532617 ⟨3,[(1,1),(12,3),(1,1)],14,4,4,15,3,[(2,1),(11,3),(2,1)]⟩ (.node 532507 ⟨3,[(1,1),(12,1),(1,3)],14,4,4,15,3,[(2,1),(11,1),(2,3)]⟩ (.node 532393 ⟨3,[(1,1),(11,3),(1,1)],13,4,4,14,3,[(2,1),(10,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 532731 ⟨3,[(1,1),(13,1),(1,3)],15,4,4,16,3,[(2,1),(12,1),(2,3)]⟩ .leaf .leaf))) (.node 536539 ⟨3,[(1,3),(2,1),(1,3)],4,4,4,5,3,[(1,1),(1,1),(3,3)]⟩ (.node 536427 ⟨3,[(1,3),(1,3),(1,3)],3,4,4,5,3,[(1,1),(3,1),(1,3)]⟩ (.node 536425 ⟨3,[(1,3),(1,3),(1,1)],3,4,4,4,3,[(1,1),(2,3),(1,1)]⟩ (.node 536315 ⟨3,[(1,3),(1,1),(1,3)],3,4,4,4,3,[(1,1),(1,3),(2,3)]⟩ .leaf .leaf) .leaf) (.node 536429 ⟨3,[(1,3),(1,3),(2,1)],4,4,4,5,3,[(1,1),(2,1),(2,1)]⟩ .leaf .leaf)) (.node 555241 ⟨3,[(3,1),(1,3),(1,1)],5,4,4,6,3,[(1,3),(2,1),(3,1)]⟩ (.node 548859 ⟨3,[(2,3),(1,1),(1,3)],4,4,4,5,3,[(1,3),(1,3),(3,3)]⟩ (.node 542697 ⟨3,[(2,1),(1,3),(1,1)],4,4,4,5,3,[(1,3),(1,1),(3,1)]⟩ .leaf .leaf) .leaf) (.node 561403 ⟨3,[(3,3),(1,1),(1,3)],5,4,4,6,3,[(1,3),(2,3),(3,3)]⟩ .leaf .leaf)))) (.node 630505 ⟨3,[(9,1),(1,3),(1,1)],11,4,4,12,3,[(1,3),(8,1),(3,1)]⟩ (.node 599035 ⟨3,[(6,3),(1,1),(1,3)],8,4,4,9,3,[(1,3),(5,3),(3,3)]⟩ (.node 586491 ⟨3,[(5,3),(1,1),(1,3)],7,4,4,8,3,[(1,3),(4,3),(3,3)]⟩ (.node 580329 ⟨3,[(5,1),(1,3),(1,1)],7,4,4,8,3,[(1,3),(4,1),(3,1)]⟩ (.node 573947 ⟨3,[(4,3),(1,1),(1,3)],6,4,4,7,3,[(1,3),(3,3),(3,3)]⟩ .leaf .leaf) .leaf) (.node 592873 ⟨3,[(6,1),(1,3),(1,1)],8,4,4,9,3,[(1,3),(5,1),(3,1)]⟩ .leaf .leaf)) (.node 617961 ⟨3,[(8,1),(1,3),(1,1)],10,4,4,11,3,[(1,3),(7,1),(3,1)]⟩ (.node 611579 ⟨3,[(7,3),(1,1),(1,3)],9,4,4,10,3,[(1,3),(6,3),(3,3)]⟩ (.node 605417 ⟨3,[(7,1),(1,3),(1,1)],9,4,4,10,3,[(1,3),(6,1),(3,1)]⟩ .leaf .leaf) .leaf) (.node 624123 ⟨3,[(8,3),(1,1),(1,3)],10,4,4,11,3,[(1,3),(7,3),(3,3)]⟩ .leaf .leaf))) (.node 661755 ⟨3,[(11,3),(1,1),(1,3)],13,4,4,14,3,[(1,3),(10,3),(3,3)]⟩ (.node 649211 ⟨3,[(10,3),(1,1),(1,3)],12,4,4,13,3,[(1,3),(9,3),(3,3)]⟩ (.node 643049 ⟨3,[(10,1),(1,3),(1,1)],12,4,4,13,3,[(1,3),(9,1),(3,1)]⟩ (.node 636667 ⟨3,[(9,3),(1,1),(1,3)],11,4,4,12,3,[(1,3),(8,3),(3,3)]⟩ .leaf .leaf) .leaf) (.node 655593 ⟨3,[(11,1),(1,3),(1,1)],13,4,4,14,3,[(1,3),(10,1),(3,1)]⟩ .leaf .leaf)) (.node 680681 ⟨3,[(13,1),(1,3),(1,1)],15,4,4,16,3,[(1,3),(12,1),(3,1)]⟩ (.node 674299 ⟨3,[(12,3),(1,1),(1,3)],14,4,4,15,3,[(1,3),(11,3),(3,3)]⟩ (.node 668137 ⟨3,[(12,1),(1,3),(1,1)],14,4,4,15,3,[(1,3),(11,1),(3,1)]⟩ .leaf .leaf) .leaf) (.node 686843 ⟨3,[(13,3),(1,1),(1,3)],15,4,4,16,3,[(1,3),(12,3),(3,3)]⟩ .leaf .leaf)))))))
private def btW5UpReg2 : TUpBst := (.node 178815 ⟨1,[(1,1),(1,1),(2,3)],4,4,4,5,1,[(1,3),(2,3),(2,3)]⟩ btW5UpReg2_L btW5UpReg2_R)
private def btW5UpTop2 : TUpBst := (.node 178815 ⟨1,[(1,1),(1,1),(2,3)],4,4,4,5,1,[(1,3),(2,3),(2,3)]⟩ (.node 3351 ⟨1,[(1,3),(12,3)],13,3,4,14,1,[(2,3),(11,3),(1,3)]⟩ (.node 195 ⟨3,[(7,3)],7,2,4,8,3,[(1,3),(6,3),(1,3)]⟩ (.node 95 ⟨1,[(10,3)],10,2,4,11,1,[(1,1),(9,3),(1,3)]⟩ (.node 75 ⟨1,[(5,3)],5,2,4,6,1,[(1,1),(4,3),(1,3)]⟩ (.node 63 ⟨1,[(2,3)],2,2,4,3,1,[(1,1),(1,3),(1,3)]⟩ (.node 59 ⟨1,[(1,3)],1,2,2,2,1,[(2,3)]⟩ (.node 3 ⟨3,[],0,1,2,1,3,[(1,3)]⟩ .leaf .leaf) .leaf) (.node 71 ⟨1,[(4,3)],4,2,4,5,1,[(1,1),(3,3),(1,3)]⟩ (.node 67 ⟨1,[(3,3)],3,2,4,4,1,[(1,1),(2,3),(1,3)]⟩ .leaf .leaf) .leaf)) (.node 87 ⟨1,[(8,3)],8,2,4,9,1,[(1,1),(7,3),(1,3)]⟩ (.node 83 ⟨1,[(7,3)],7,2,4,8,1,[(1,1),(6,3),(1,3)]⟩ (.node 79 ⟨1,[(6,3)],6,2,4,7,1,[(1,1),(5,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 91 ⟨1,[(9,3)],9,2,4,10,1,[(1,1),(8,3),(1,3)]⟩ .leaf .leaf))) (.node 175 ⟨3,[(2,3)],2,2,4,3,3,[(1,3),(1,3),(1,3)]⟩ (.node 107 ⟨1,[(13,3)],13,2,4,14,1,[(1,1),(12,3),(1,3)]⟩ (.node 103 ⟨1,[(12,3)],12,2,4,13,1,[(1,1),(11,3),(1,3)]⟩ (.node 99 ⟨1,[(11,3)],11,2,4,12,1,[(1,1),(10,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 171 ⟨3,[(1,3)],1,2,4,3,3,[(1,1),(1,1),(1,3)]⟩ .leaf .leaf)) (.node 187 ⟨3,[(5,3)],5,2,4,6,3,[(1,3),(4,3),(1,3)]⟩ (.node 183 ⟨3,[(4,3)],4,2,4,5,3,[(1,3),(3,3),(1,3)]⟩ (.node 179 ⟨3,[(3,3)],3,2,4,4,3,[(1,3),(2,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 191 ⟨3,[(6,3)],6,2,4,7,3,[(1,3),(5,3),(1,3)]⟩ .leaf .leaf)))) (.node 3311 ⟨1,[(1,3),(2,3)],3,3,4,4,1,[(2,3),(1,3),(1,3)]⟩ (.node 215 ⟨3,[(12,3)],12,2,4,13,3,[(1,3),(11,3),(1,3)]⟩ (.node 207 ⟨3,[(10,3)],10,2,4,11,3,[(1,3),(9,3),(1,3)]⟩ (.node 203 ⟨3,[(9,3)],9,2,4,10,3,[(1,3),(8,3),(1,3)]⟩ (.node 199 ⟨3,[(8,3)],8,2,4,9,3,[(1,3),(7,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 211 ⟨3,[(11,3)],11,2,4,12,3,[(1,3),(10,3),(1,3)]⟩ .leaf .leaf)) (.node 3199 ⟨1,[(1,1),(2,3)],3,3,4,4,1,[(1,3),(1,3),(2,3)]⟩ (.node 3195 ⟨1,[(1,1),(1,3)],2,3,4,3,1,[(1,3),(1,1),(1,3)]⟩ (.node 219 ⟨3,[(13,3)],13,2,4,14,3,[(1,3),(12,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3307 ⟨1,[(1,3),(1,3)],2,3,4,4,1,[(2,1),(1,1),(1,3)]⟩ .leaf .leaf))) (.node 3331 ⟨1,[(1,3),(7,3)],8,3,4,9,1,[(2,3),(6,3),(1,3)]⟩ (.node 3323 ⟨1,[(1,3),(5,3)],6,3,4,7,1,[(2,3),(4,3),(1,3)]⟩ (.node 3319 ⟨1,[(1,3),(4,3)],5,3,4,6,1,[(2,3),(3,3),(1,3)]⟩ (.node 3315 ⟨1,[(1,3),(3,3)],4,3,4,5,1,[(2,3),(2,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3327 ⟨1,[(1,3),(6,3)],7,3,4,8,1,[(2,3),(5,3),(1,3)]⟩ .leaf .leaf)) (.node 3343 ⟨1,[(1,3),(10,3)],11,3,4,12,1,[(2,3),(9,3),(1,3)]⟩ (.node 3339 ⟨1,[(1,3),(9,3)],10,3,4,11,1,[(2,3),(8,3),(1,3)]⟩ (.node 3335 ⟨1,[(1,3),(8,3)],9,3,4,10,1,[(2,3),(7,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3347 ⟨1,[(1,3),(11,3)],12,3,4,13,1,[(2,3),(10,3),(1,3)]⟩ .leaf .leaf))))) (.node 9495 ⟨3,[(1,1),(8,3)],9,3,4,10,3,[(2,1),(7,3),(1,3)]⟩ (.node 5435 ⟨1,[(11,1),(1,3)],12,3,4,13,1,[(1,1),(10,1),(2,3)]⟩ (.node 4315 ⟨1,[(6,1),(1,3)],7,3,4,8,1,[(1,1),(5,1),(2,3)]⟩ (.node 3643 ⟨1,[(3,1),(1,3)],4,3,4,5,1,[(1,1),(2,1),(2,3)]⟩ (.node 3419 ⟨1,[(2,1),(1,3)],3,3,4,4,1,[(1,1),(1,1),(2,3)]⟩ (.node 3355 ⟨1,[(1,3),(13,3)],14,3,4,15,1,[(2,3),(12,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 4091 ⟨1,[(5,1),(1,3)],6,3,4,7,1,[(1,1),(4,1),(2,3)]⟩ (.node 3867 ⟨1,[(4,1),(1,3)],5,3,4,6,1,[(1,1),(3,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 4987 ⟨1,[(9,1),(1,3)],10,3,4,11,1,[(1,1),(8,1),(2,3)]⟩ (.node 4763 ⟨1,[(8,1),(1,3)],9,3,4,10,1,[(1,1),(7,1),(2,3)]⟩ (.node 4539 ⟨1,[(7,1),(1,3)],8,3,4,9,1,[(1,1),(6,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 5211 ⟨1,[(10,1),(1,3)],11,3,4,12,1,[(1,1),(9,1),(2,3)]⟩ .leaf .leaf))) (.node 9475 ⟨3,[(1,1),(3,3)],4,3,4,5,3,[(2,1),(2,3),(1,3)]⟩ (.node 9467 ⟨3,[(1,1),(1,3)],2,3,2,3,3,[(3,3)]⟩ (.node 5883 ⟨1,[(13,1),(1,3)],14,3,4,15,1,[(1,1),(12,1),(2,3)]⟩ (.node 5659 ⟨1,[(12,1),(1,3)],13,3,4,14,1,[(1,1),(11,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 9471 ⟨3,[(1,1),(2,3)],3,3,4,4,3,[(2,1),(1,3),(1,3)]⟩ .leaf .leaf)) (.node 9487 ⟨3,[(1,1),(6,3)],7,3,4,8,3,[(2,1),(5,3),(1,3)]⟩ (.node 9483 ⟨3,[(1,1),(5,3)],6,3,4,7,3,[(2,1),(4,3),(1,3)]⟩ (.node 9479 ⟨3,[(1,1),(4,3)],5,3,4,6,3,[(2,1),(3,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 9491 ⟨3,[(1,1),(7,3)],8,3,4,9,3,[(2,1),(6,3),(1,3)]⟩ .leaf .leaf)))) (.node 10363 ⟨3,[(5,1),(1,3)],6,3,4,7,3,[(1,3),(4,1),(2,3)]⟩ (.node 9515 ⟨3,[(1,1),(13,3)],14,3,4,15,3,[(2,1),(12,3),(1,3)]⟩ (.node 9507 ⟨3,[(1,1),(11,3)],12,3,4,13,3,[(2,1),(10,3),(1,3)]⟩ (.node 9503 ⟨3,[(1,1),(10,3)],11,3,4,12,3,[(2,1),(9,3),(1,3)]⟩ (.node 9499 ⟨3,[(1,1),(9,3)],10,3,4,11,3,[(2,1),(8,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 9511 ⟨3,[(1,1),(12,3)],13,3,4,14,3,[(2,1),(11,3),(1,3)]⟩ .leaf .leaf)) (.node 9915 ⟨3,[(3,1),(1,3)],4,3,4,5,3,[(1,3),(2,1),(2,3)]⟩ (.node 9691 ⟨3,[(2,1),(1,3)],3,3,4,4,3,[(1,3),(1,1),(2,3)]⟩ (.node 9579 ⟨3,[(1,3),(1,3)],2,3,4,4,3,[(1,1),(2,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 10139 ⟨3,[(4,1),(1,3)],5,3,4,6,3,[(1,3),(3,1),(2,3)]⟩ .leaf .leaf))) (.node 11483 ⟨3,[(10,1),(1,3)],11,3,4,12,3,[(1,3),(9,1),(2,3)]⟩ (.node 11035 ⟨3,[(8,1),(1,3)],9,3,4,10,3,[(1,3),(7,1),(2,3)]⟩ (.node 10811 ⟨3,[(7,1),(1,3)],8,3,4,9,3,[(1,3),(6,1),(2,3)]⟩ (.node 10587 ⟨3,[(6,1),(1,3)],7,3,4,8,3,[(1,3),(5,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 11259 ⟨3,[(9,1),(1,3)],10,3,4,11,3,[(1,3),(8,1),(2,3)]⟩ .leaf .leaf)) (.node 12155 ⟨3,[(13,1),(1,3)],14,3,4,15,3,[(1,3),(12,1),(2,3)]⟩ (.node 11931 ⟨3,[(12,1),(1,3)],13,3,4,14,3,[(1,3),(11,1),(2,3)]⟩ (.node 11707 ⟨3,[(11,1),(1,3)],12,3,4,13,3,[(1,3),(10,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 178811 ⟨1,[(1,1),(1,1),(1,3)],3,4,4,4,1,[(1,3),(2,1),(1,3)]⟩ .leaf .leaf)))))) (.node 530155 ⟨3,[(1,1),(1,3),(1,3)],3,4,4,5,3,[(3,1),(1,1),(1,3)]⟩ (.node 186651 ⟨1,[(1,3),(8,1),(1,3)],10,4,4,11,1,[(2,3),(7,1),(2,3)]⟩ (.node 185123 ⟨1,[(1,3),(1,1),(11,3)],13,4,4,14,1,[(3,1),(10,3),(1,3)]⟩ (.node 185103 ⟨1,[(1,3),(1,1),(6,3)],8,4,4,9,1,[(3,1),(5,3),(1,3)]⟩ (.node 185091 ⟨1,[(1,3),(1,1),(3,3)],5,4,4,6,1,[(3,1),(2,3),(1,3)]⟩ (.node 185087 ⟨1,[(1,3),(1,1),(2,3)],4,4,4,5,1,[(3,1),(1,3),(1,3)]⟩ (.node 185083 ⟨1,[(1,3),(1,1),(1,3)],3,4,2,4,1,[(4,3)]⟩ .leaf .leaf) .leaf) (.node 185099 ⟨1,[(1,3),(1,1),(5,3)],7,4,4,8,1,[(3,1),(4,3),(1,3)]⟩ (.node 185095 ⟨1,[(1,3),(1,1),(4,3)],6,4,4,7,1,[(3,1),(3,3),(1,3)]⟩ .leaf .leaf) .leaf)) (.node 185115 ⟨1,[(1,3),(1,1),(9,3)],11,4,4,12,1,[(3,1),(8,3),(1,3)]⟩ (.node 185111 ⟨1,[(1,3),(1,1),(8,3)],10,4,4,11,1,[(3,1),(7,3),(1,3)]⟩ (.node 185107 ⟨1,[(1,3),(1,1),(7,3)],9,4,4,10,1,[(3,1),(6,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 185119 ⟨1,[(1,3),(1,1),(10,3)],12,4,4,13,1,[(3,1),(9,3),(1,3)]⟩ .leaf .leaf))) (.node 185531 ⟨1,[(1,3),(3,1),(1,3)],5,4,4,6,1,[(2,3),(2,1),(2,3)]⟩ (.node 185195 ⟨1,[(1,3),(1,3),(1,3)],3,4,4,5,1,[(2,1),(2,1),(1,3)]⟩ (.node 185131 ⟨1,[(1,3),(1,1),(13,3)],15,4,4,16,1,[(3,1),(12,3),(1,3)]⟩ (.node 185127 ⟨1,[(1,3),(1,1),(12,3)],14,4,4,15,1,[(3,1),(11,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 185307 ⟨1,[(1,3),(2,1),(1,3)],4,4,4,5,1,[(2,3),(1,1),(2,3)]⟩ .leaf .leaf)) (.node 186203 ⟨1,[(1,3),(6,1),(1,3)],8,4,4,9,1,[(2,3),(5,1),(2,3)]⟩ (.node 185979 ⟨1,[(1,3),(5,1),(1,3)],7,4,4,8,1,[(2,3),(4,1),(2,3)]⟩ (.node 185755 ⟨1,[(1,3),(4,1),(1,3)],6,4,4,7,1,[(2,3),(3,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 186427 ⟨1,[(1,3),(7,1),(1,3)],9,4,4,10,1,[(2,3),(6,1),(2,3)]⟩ .leaf .leaf)))) (.node 247803 ⟨1,[(6,3),(1,1),(1,3)],8,4,4,9,1,[(1,1),(5,3),(3,3)]⟩ (.node 187771 ⟨1,[(1,3),(13,1),(1,3)],15,4,4,16,1,[(2,3),(12,1),(2,3)]⟩ (.node 187323 ⟨1,[(1,3),(11,1),(1,3)],13,4,4,14,1,[(2,3),(10,1),(2,3)]⟩ (.node 187099 ⟨1,[(1,3),(10,1),(1,3)],12,4,4,13,1,[(2,3),(9,1),(2,3)]⟩ (.node 186875 ⟨1,[(1,3),(9,1),(1,3)],11,4,4,12,1,[(2,3),(8,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 187547 ⟨1,[(1,3),(12,1),(1,3)],14,4,4,15,1,[(2,3),(11,1),(2,3)]⟩ .leaf .leaf)) (.node 222715 ⟨1,[(4,3),(1,1),(1,3)],6,4,4,7,1,[(1,1),(3,3),(3,3)]⟩ (.node 210171 ⟨1,[(3,3),(1,1),(1,3)],5,4,4,6,1,[(1,1),(2,3),(3,3)]⟩ (.node 197627 ⟨1,[(2,3),(1,1),(1,3)],4,4,4,5,1,[(1,1),(1,3),(3,3)]⟩ .leaf .leaf) .leaf) (.node 235259 ⟨1,[(5,3),(1,1),(1,3)],7,4,4,8,1,[(1,1),(4,3),(3,3)]⟩ .leaf .leaf))) (.node 310523 ⟨1,[(11,3),(1,1),(1,3)],13,4,4,14,1,[(1,1),(10,3),(3,3)]⟩ (.node 285435 ⟨1,[(9,3),(1,1),(1,3)],11,4,4,12,1,[(1,1),(8,3),(3,3)]⟩ (.node 272891 ⟨1,[(8,3),(1,1),(1,3)],10,4,4,11,1,[(1,1),(7,3),(3,3)]⟩ (.node 260347 ⟨1,[(7,3),(1,1),(1,3)],9,4,4,10,1,[(1,1),(6,3),(3,3)]⟩ .leaf .leaf) .leaf) (.node 297979 ⟨1,[(10,3),(1,1),(1,3)],12,4,4,13,1,[(1,1),(9,3),(3,3)]⟩ .leaf .leaf)) (.node 530043 ⟨3,[(1,1),(1,1),(1,3)],3,4,4,4,3,[(2,3),(1,1),(1,3)]⟩ (.node 335611 ⟨1,[(13,3),(1,1),(1,3)],15,4,4,16,1,[(1,1),(12,3),(3,3)]⟩ (.node 323067 ⟨1,[(12,3),(1,1),(1,3)],14,4,4,15,1,[(1,1),(11,3),(3,3)]⟩ .leaf .leaf) .leaf) (.node 530047 ⟨3,[(1,1),(1,1),(2,3)],4,4,4,5,3,[(2,3),(1,3),(2,3)]⟩ .leaf .leaf))))) (.node 531835 ⟨3,[(1,1),(9,1),(1,3)],11,4,4,12,3,[(2,1),(8,1),(2,3)]⟩ (.node 530195 ⟨3,[(1,1),(1,3),(11,3)],13,4,4,14,3,[(3,3),(10,3),(1,3)]⟩ (.node 530175 ⟨3,[(1,1),(1,3),(6,3)],8,4,4,9,3,[(3,3),(5,3),(1,3)]⟩ (.node 530167 ⟨3,[(1,1),(1,3),(4,3)],6,4,4,7,3,[(3,3),(3,3),(1,3)]⟩ (.node 530163 ⟨3,[(1,1),(1,3),(3,3)],5,4,4,6,3,[(3,3),(2,3),(1,3)]⟩ (.node 530159 ⟨3,[(1,1),(1,3),(2,3)],4,4,4,5,3,[(3,3),(1,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 530171 ⟨3,[(1,1),(1,3),(5,3)],7,4,4,8,3,[(3,3),(4,3),(1,3)]⟩ .leaf .leaf)) (.node 530187 ⟨3,[(1,1),(1,3),(9,3)],11,4,4,12,3,[(3,3),(8,3),(1,3)]⟩ (.node 530183 ⟨3,[(1,1),(1,3),(8,3)],10,4,4,11,3,[(3,3),(7,3),(1,3)]⟩ (.node 530179 ⟨3,[(1,1),(1,3),(7,3)],9,4,4,10,3,[(3,3),(6,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 530191 ⟨3,[(1,1),(1,3),(10,3)],12,4,4,13,3,[(3,3),(9,3),(1,3)]⟩ .leaf .leaf))) (.node 530715 ⟨3,[(1,1),(4,1),(1,3)],6,4,4,7,3,[(2,1),(3,1),(2,3)]⟩ (.node 530267 ⟨3,[(1,1),(2,1),(1,3)],4,4,4,5,3,[(2,1),(1,1),(2,3)]⟩ (.node 530203 ⟨3,[(1,1),(1,3),(13,3)],15,4,4,16,3,[(3,3),(12,3),(1,3)]⟩ (.node 530199 ⟨3,[(1,1),(1,3),(12,3)],14,4,4,15,3,[(3,3),(11,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 530491 ⟨3,[(1,1),(3,1),(1,3)],5,4,4,6,3,[(2,1),(2,1),(2,3)]⟩ .leaf .leaf)) (.node 531387 ⟨3,[(1,1),(7,1),(1,3)],9,4,4,10,3,[(2,1),(6,1),(2,3)]⟩ (.node 531163 ⟨3,[(1,1),(6,1),(1,3)],8,4,4,9,3,[(2,1),(5,1),(2,3)]⟩ (.node 530939 ⟨3,[(1,1),(5,1),(1,3)],7,4,4,8,3,[(2,1),(4,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 531611 ⟨3,[(1,1),(8,1),(1,3)],10,4,4,11,3,[(2,1),(7,1),(2,3)]⟩ .leaf .leaf)))) (.node 573947 ⟨3,[(4,3),(1,1),(1,3)],6,4,4,7,3,[(1,3),(3,3),(3,3)]⟩ (.node 536315 ⟨3,[(1,3),(1,1),(1,3)],3,4,4,4,3,[(1,1),(1,3),(2,3)]⟩ (.node 532507 ⟨3,[(1,1),(12,1),(1,3)],14,4,4,15,3,[(2,1),(11,1),(2,3)]⟩ (.node 532283 ⟨3,[(1,1),(11,1),(1,3)],13,4,4,14,3,[(2,1),(10,1),(2,3)]⟩ (.node 532059 ⟨3,[(1,1),(10,1),(1,3)],12,4,4,13,3,[(2,1),(9,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 532731 ⟨3,[(1,1),(13,1),(1,3)],15,4,4,16,3,[(2,1),(12,1),(2,3)]⟩ .leaf .leaf)) (.node 548859 ⟨3,[(2,3),(1,1),(1,3)],4,4,4,5,3,[(1,3),(1,3),(3,3)]⟩ (.node 536539 ⟨3,[(1,3),(2,1),(1,3)],4,4,4,5,3,[(1,1),(1,1),(3,3)]⟩ (.node 536427 ⟨3,[(1,3),(1,3),(1,3)],3,4,4,5,3,[(1,1),(3,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 561403 ⟨3,[(3,3),(1,1),(1,3)],5,4,4,6,3,[(1,3),(2,3),(3,3)]⟩ .leaf .leaf))) (.node 636667 ⟨3,[(9,3),(1,1),(1,3)],11,4,4,12,3,[(1,3),(8,3),(3,3)]⟩ (.node 611579 ⟨3,[(7,3),(1,1),(1,3)],9,4,4,10,3,[(1,3),(6,3),(3,3)]⟩ (.node 599035 ⟨3,[(6,3),(1,1),(1,3)],8,4,4,9,3,[(1,3),(5,3),(3,3)]⟩ (.node 586491 ⟨3,[(5,3),(1,1),(1,3)],7,4,4,8,3,[(1,3),(4,3),(3,3)]⟩ .leaf .leaf) .leaf) (.node 624123 ⟨3,[(8,3),(1,1),(1,3)],10,4,4,11,3,[(1,3),(7,3),(3,3)]⟩ .leaf .leaf)) (.node 674299 ⟨3,[(12,3),(1,1),(1,3)],14,4,4,15,3,[(1,3),(11,3),(3,3)]⟩ (.node 661755 ⟨3,[(11,3),(1,1),(1,3)],13,4,4,14,3,[(1,3),(10,3),(3,3)]⟩ (.node 649211 ⟨3,[(10,3),(1,1),(1,3)],12,4,4,13,3,[(1,3),(9,3),(3,3)]⟩ .leaf .leaf) .leaf) (.node 686843 ⟨3,[(13,3),(1,1),(1,3)],15,4,4,16,3,[(1,3),(12,3),(3,3)]⟩ .leaf .leaf)))))))
private def btW5UpReg3_L : TUpBst := (.node 3645 ⟨1,[(3,1),(2,1)],5,3,4,7,3,[(2,1),(1,3),(4,1)]⟩ (.node 201 ⟨3,[(9,1)],9,2,4,11,1,[(2,3),(7,3),(2,1)]⟩ (.node 97 ⟨1,[(11,1)],11,2,4,13,3,[(2,1),(9,3),(2,1)]⟩ (.node 75 ⟨1,[(5,3)],5,2,4,7,3,[(2,1),(3,1),(2,3)]⟩ (.node 63 ⟨1,[(2,3)],2,2,4,4,3,[(2,3),(1,1),(1,3)]⟩ (.node 57 ⟨1,[(1,1)],1,2,4,3,3,[(1,3),(1,1),(1,1)]⟩ (.node 3 ⟨3,[],0,1,2,2,1,[(2,3)]⟩ (.node 1 ⟨1,[],0,1,2,2,3,[(2,1)]⟩ .leaf .leaf) .leaf) (.node 61 ⟨1,[(2,1)],2,2,2,4,3,[(4,1)]⟩ (.node 59 ⟨1,[(1,3)],1,2,4,3,3,[(1,1),(1,1),(1,3)]⟩ .leaf .leaf) .leaf)) (.node 69 ⟨1,[(4,1)],4,2,4,6,3,[(2,1),(2,3),(2,1)]⟩ (.node 67 ⟨1,[(3,3)],3,2,4,5,3,[(2,1),(1,1),(2,3)]⟩ (.node 65 ⟨1,[(3,1)],3,2,4,5,3,[(2,1),(1,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 73 ⟨1,[(5,1)],5,2,4,7,3,[(2,1),(3,3),(2,1)]⟩ (.node 71 ⟨1,[(4,3)],4,2,4,6,3,[(2,1),(2,1),(2,3)]⟩ .leaf .leaf) .leaf))) (.node 87 ⟨1,[(8,3)],8,2,4,10,3,[(2,1),(6,1),(2,3)]⟩ (.node 81 ⟨1,[(7,1)],7,2,4,9,3,[(2,1),(5,3),(2,1)]⟩ (.node 79 ⟨1,[(6,3)],6,2,4,8,3,[(2,1),(4,1),(2,3)]⟩ (.node 77 ⟨1,[(6,1)],6,2,4,8,3,[(2,1),(4,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 85 ⟨1,[(8,1)],8,2,4,10,3,[(2,1),(6,3),(2,1)]⟩ (.node 83 ⟨1,[(7,3)],7,2,4,9,3,[(2,1),(5,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 93 ⟨1,[(10,1)],10,2,4,12,3,[(2,1),(8,3),(2,1)]⟩ (.node 91 ⟨1,[(9,3)],9,2,4,11,3,[(2,1),(7,1),(2,3)]⟩ (.node 89 ⟨1,[(9,1)],9,2,4,11,3,[(2,1),(7,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 95 ⟨1,[(10,3)],10,2,4,12,3,[(2,1),(8,1),(2,3)]⟩ .leaf .leaf)))) (.node 179 ⟨3,[(3,3)],3,2,4,5,1,[(2,3),(1,1),(2,3)]⟩ (.node 169 ⟨3,[(1,1)],1,2,4,3,1,[(1,3),(1,3),(1,1)]⟩ (.node 103 ⟨1,[(12,3)],12,2,4,14,3,[(2,1),(10,1),(2,3)]⟩ (.node 101 ⟨1,[(12,1)],12,2,4,14,3,[(2,1),(10,3),(2,1)]⟩ (.node 99 ⟨1,[(11,3)],11,2,4,13,3,[(2,1),(9,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 107 ⟨1,[(13,3)],13,2,4,15,3,[(2,1),(11,1),(2,3)]⟩ (.node 105 ⟨1,[(13,1)],13,2,4,15,3,[(2,1),(11,3),(2,1)]⟩ .leaf .leaf) .leaf)) (.node 175 ⟨3,[(2,3)],2,2,2,4,1,[(4,3)]⟩ (.node 173 ⟨3,[(2,1)],2,2,4,4,1,[(2,1),(1,3),(1,1)]⟩ (.node 171 ⟨3,[(1,3)],1,2,4,3,1,[(1,1),(1,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 177 ⟨3,[(3,1)],3,2,4,5,1,[(2,3),(1,3),(2,1)]⟩ .leaf .leaf))) (.node 191 ⟨3,[(6,3)],6,2,4,8,1,[(2,3),(4,1),(2,3)]⟩ (.node 185 ⟨3,[(5,1)],5,2,4,7,1,[(2,3),(3,3),(2,1)]⟩ (.node 183 ⟨3,[(4,3)],4,2,4,6,1,[(2,3),(2,1),(2,3)]⟩ (.node 181 ⟨3,[(4,1)],4,2,4,6,1,[(2,3),(2,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 189 ⟨3,[(6,1)],6,2,4,8,1,[(2,3),(4,3),(2,1)]⟩ (.node 187 ⟨3,[(5,3)],5,2,4,7,1,[(2,3),(3,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 197 ⟨3,[(8,1)],8,2,4,10,1,[(2,3),(6,3),(2,1)]⟩ (.node 195 ⟨3,[(7,3)],7,2,4,9,1,[(2,3),(5,1),(2,3)]⟩ (.node 193 ⟨3,[(7,1)],7,2,4,9,1,[(2,3),(5,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 199 ⟨3,[(8,3)],8,2,4,10,1,[(2,3),(6,1),(2,3)]⟩ .leaf .leaf))))) (.node 3431 ⟨1,[(2,1),(4,3)],6,3,4,8,3,[(4,1),(2,1),(2,3)]⟩ (.node 3197 ⟨1,[(1,1),(2,1)],3,3,4,5,3,[(1,3),(1,1),(3,1)]⟩ (.node 213 ⟨3,[(12,1)],12,2,4,14,1,[(2,3),(10,3),(2,1)]⟩ (.node 207 ⟨3,[(10,3)],10,2,4,12,1,[(2,3),(8,1),(2,3)]⟩ (.node 205 ⟨3,[(10,1)],10,2,4,12,1,[(2,3),(8,3),(2,1)]⟩ (.node 203 ⟨3,[(9,3)],9,2,4,11,1,[(2,3),(7,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 211 ⟨3,[(11,3)],11,2,4,13,1,[(2,3),(9,1),(2,3)]⟩ (.node 209 ⟨3,[(11,1)],11,2,4,13,1,[(2,3),(9,3),(2,1)]⟩ .leaf .leaf) .leaf)) (.node 219 ⟨3,[(13,3)],13,2,4,15,1,[(2,3),(11,1),(2,3)]⟩ (.node 217 ⟨3,[(13,1)],13,2,4,15,1,[(2,3),(11,3),(2,1)]⟩ (.node 215 ⟨3,[(12,3)],12,2,4,14,1,[(2,3),(10,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 3195 ⟨1,[(1,1),(1,3)],2,3,4,3,3,[(1,3),(1,3),(1,3)]⟩ (.node 3193 ⟨1,[(1,1),(1,1)],2,3,4,4,3,[(1,3),(2,1),(1,1)]⟩ .leaf .leaf) .leaf))) (.node 3421 ⟨1,[(2,1),(2,1)],4,3,2,6,3,[(6,1)]⟩ (.node 3311 ⟨1,[(1,3),(2,3)],3,3,4,5,3,[(1,1),(1,1),(3,3)]⟩ (.node 3307 ⟨1,[(1,3),(1,3)],2,3,4,4,3,[(1,1),(1,3),(2,3)]⟩ (.node 3305 ⟨1,[(1,3),(1,1)],2,3,4,4,3,[(1,1),(2,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 3419 ⟨1,[(2,1),(1,3)],3,3,4,5,3,[(3,1),(1,1),(1,3)]⟩ (.node 3417 ⟨1,[(2,1),(1,1)],3,3,4,5,3,[(3,3),(1,1),(1,1)]⟩ .leaf .leaf) .leaf)) (.node 3427 ⟨1,[(2,1),(3,3)],5,3,4,7,3,[(4,1),(1,1),(2,3)]⟩ (.node 3425 ⟨1,[(2,1),(3,1)],5,3,4,7,3,[(4,1),(1,3),(2,1)]⟩ (.node 3423 ⟨1,[(2,1),(2,3)],4,3,4,6,3,[(4,3),(1,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3429 ⟨1,[(2,1),(4,1)],6,3,4,8,3,[(4,1),(2,3),(2,1)]⟩ .leaf .leaf)))) (.node 3453 ⟨1,[(2,1),(10,1)],12,3,4,14,3,[(4,1),(8,3),(2,1)]⟩ (.node 3443 ⟨1,[(2,1),(7,3)],9,3,4,11,3,[(4,1),(5,1),(2,3)]⟩ (.node 3437 ⟨1,[(2,1),(6,1)],8,3,4,10,3,[(4,1),(4,3),(2,1)]⟩ (.node 3435 ⟨1,[(2,1),(5,3)],7,3,4,9,3,[(4,1),(3,1),(2,3)]⟩ (.node 3433 ⟨1,[(2,1),(5,1)],7,3,4,9,3,[(4,1),(3,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 3441 ⟨1,[(2,1),(7,1)],9,3,4,11,3,[(4,1),(5,3),(2,1)]⟩ (.node 3439 ⟨1,[(2,1),(6,3)],8,3,4,10,3,[(4,1),(4,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 3449 ⟨1,[(2,1),(9,1)],11,3,4,13,3,[(4,1),(7,3),(2,1)]⟩ (.node 3447 ⟨1,[(2,1),(8,3)],10,3,4,12,3,[(4,1),(6,1),(2,3)]⟩ (.node 3445 ⟨1,[(2,1),(8,1)],10,3,4,12,3,[(4,1),(6,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 3451 ⟨1,[(2,1),(9,3)],11,3,4,13,3,[(4,1),(7,1),(2,3)]⟩ .leaf .leaf))) (.node 3465 ⟨1,[(2,1),(13,1)],15,3,4,17,3,[(4,1),(11,3),(2,1)]⟩ (.node 3459 ⟨1,[(2,1),(11,3)],13,3,4,15,3,[(4,1),(9,1),(2,3)]⟩ (.node 3457 ⟨1,[(2,1),(11,1)],13,3,4,15,3,[(4,1),(9,3),(2,1)]⟩ (.node 3455 ⟨1,[(2,1),(10,3)],12,3,4,14,3,[(4,1),(8,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 3463 ⟨1,[(2,1),(12,3)],14,3,4,16,3,[(4,1),(10,1),(2,3)]⟩ (.node 3461 ⟨1,[(2,1),(12,1)],14,3,4,16,3,[(4,1),(10,3),(2,1)]⟩ .leaf .leaf) .leaf)) (.node 3531 ⟨1,[(2,3),(1,3)],3,3,4,5,3,[(2,3),(1,3),(2,3)]⟩ (.node 3529 ⟨1,[(2,3),(1,1)],3,3,4,5,3,[(2,3),(2,3),(1,1)]⟩ (.node 3467 ⟨1,[(2,1),(13,3)],15,3,4,17,3,[(4,1),(11,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 3535 ⟨1,[(2,3),(2,3)],4,3,4,6,3,[(2,3),(1,1),(3,3)]⟩ .leaf .leaf)))))) (.node 9829 ⟨3,[(2,3),(8,1)],10,3,4,12,1,[(4,3),(6,3),(2,1)]⟩ (.node 9467 ⟨3,[(1,1),(1,3)],2,3,4,4,1,[(1,3),(2,1),(1,3)]⟩ (.node 4989 ⟨1,[(9,1),(2,1)],11,3,4,13,3,[(2,1),(7,3),(4,1)]⟩ (.node 4317 ⟨1,[(6,1),(2,1)],8,3,4,10,3,[(2,1),(4,3),(4,1)]⟩ (.node 3983 ⟨1,[(4,3),(2,3)],6,3,4,8,3,[(2,1),(2,1),(4,3)]⟩ (.node 3869 ⟨1,[(4,1),(2,1)],6,3,4,8,3,[(2,1),(2,3),(4,1)]⟩ (.node 3759 ⟨1,[(3,3),(2,3)],5,3,4,7,3,[(2,1),(1,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 4207 ⟨1,[(5,3),(2,3)],7,3,4,9,3,[(2,1),(3,1),(4,3)]⟩ (.node 4093 ⟨1,[(5,1),(2,1)],7,3,4,9,3,[(2,1),(3,3),(4,1)]⟩ .leaf .leaf) .leaf)) (.node 4655 ⟨1,[(7,3),(2,3)],9,3,4,11,3,[(2,1),(5,1),(4,3)]⟩ (.node 4541 ⟨1,[(7,1),(2,1)],9,3,4,11,3,[(2,1),(5,3),(4,1)]⟩ (.node 4431 ⟨1,[(6,3),(2,3)],8,3,4,10,3,[(2,1),(4,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 4879 ⟨1,[(8,3),(2,3)],10,3,4,12,3,[(2,1),(6,1),(4,3)]⟩ (.node 4765 ⟨1,[(8,1),(2,1)],10,3,4,12,3,[(2,1),(6,3),(4,1)]⟩ .leaf .leaf) .leaf))) (.node 5661 ⟨1,[(12,1),(2,1)],14,3,4,16,3,[(2,1),(10,3),(4,1)]⟩ (.node 5327 ⟨1,[(10,3),(2,3)],12,3,4,14,3,[(2,1),(8,1),(4,3)]⟩ (.node 5213 ⟨1,[(10,1),(2,1)],12,3,4,14,3,[(2,1),(8,3),(4,1)]⟩ (.node 5103 ⟨1,[(9,3),(2,3)],11,3,4,13,3,[(2,1),(7,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 5551 ⟨1,[(11,3),(2,3)],13,3,4,15,3,[(2,1),(9,1),(4,3)]⟩ (.node 5437 ⟨1,[(11,1),(2,1)],13,3,4,15,3,[(2,1),(9,3),(4,1)]⟩ .leaf .leaf) .leaf)) (.node 5999 ⟨1,[(13,3),(2,3)],15,3,4,17,3,[(2,1),(11,1),(4,3)]⟩ (.node 5885 ⟨1,[(13,1),(2,1)],15,3,4,17,3,[(2,1),(11,3),(4,1)]⟩ (.node 5775 ⟨1,[(12,3),(2,3)],14,3,4,16,3,[(2,1),(10,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 9465 ⟨3,[(1,1),(1,1)],2,3,4,4,1,[(1,3),(1,1),(2,1)]⟩ .leaf .leaf)))) (.node 9807 ⟨3,[(2,3),(2,3)],4,3,2,6,1,[(6,3)]⟩ (.node 9691 ⟨3,[(2,1),(1,3)],3,3,4,5,1,[(2,1),(2,1),(1,3)]⟩ (.node 9579 ⟨3,[(1,3),(1,3)],2,3,4,4,1,[(1,1),(2,3),(1,3)]⟩ (.node 9577 ⟨3,[(1,3),(1,1)],2,3,4,3,1,[(1,1),(1,1),(1,1)]⟩ (.node 9469 ⟨3,[(1,1),(2,1)],3,3,4,5,1,[(1,3),(1,3),(3,1)]⟩ .leaf .leaf) .leaf) (.node 9689 ⟨3,[(2,1),(1,1)],3,3,4,5,1,[(2,1),(1,1),(2,1)]⟩ (.node 9583 ⟨3,[(1,3),(2,3)],3,3,4,5,1,[(1,1),(1,3),(3,3)]⟩ .leaf .leaf) .leaf)) (.node 9803 ⟨3,[(2,3),(1,3)],3,3,4,5,1,[(3,1),(1,3),(1,3)]⟩ (.node 9801 ⟨3,[(2,3),(1,1)],3,3,4,5,1,[(3,3),(1,3),(1,1)]⟩ (.node 9693 ⟨3,[(2,1),(2,1)],4,3,4,6,1,[(2,1),(1,3),(3,1)]⟩ .leaf .leaf) .leaf) (.node 9805 ⟨3,[(2,3),(2,1)],4,3,4,6,1,[(4,1),(1,3),(1,1)]⟩ .leaf .leaf))) (.node 9819 ⟨3,[(2,3),(5,3)],7,3,4,9,1,[(4,3),(3,1),(2,3)]⟩ (.node 9813 ⟨3,[(2,3),(4,1)],6,3,4,8,1,[(4,3),(2,3),(2,1)]⟩ (.node 9811 ⟨3,[(2,3),(3,3)],5,3,4,7,1,[(4,3),(1,1),(2,3)]⟩ (.node 9809 ⟨3,[(2,3),(3,1)],5,3,4,7,1,[(4,3),(1,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 9817 ⟨3,[(2,3),(5,1)],7,3,4,9,1,[(4,3),(3,3),(2,1)]⟩ (.node 9815 ⟨3,[(2,3),(4,3)],6,3,4,8,1,[(4,3),(2,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 9825 ⟨3,[(2,3),(7,1)],9,3,4,11,1,[(4,3),(5,3),(2,1)]⟩ (.node 9823 ⟨3,[(2,3),(6,3)],8,3,4,10,1,[(4,3),(4,1),(2,3)]⟩ (.node 9821 ⟨3,[(2,3),(6,1)],8,3,4,10,1,[(4,3),(4,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 9827 ⟨3,[(2,3),(7,3)],9,3,4,11,1,[(4,3),(5,1),(2,3)]⟩ .leaf .leaf))))) (.node 11037 ⟨3,[(8,1),(2,1)],10,3,4,12,1,[(2,3),(6,3),(4,1)]⟩ (.node 9851 ⟨3,[(2,3),(13,3)],15,3,4,17,1,[(4,3),(11,1),(2,3)]⟩ (.node 9841 ⟨3,[(2,3),(11,1)],13,3,4,15,1,[(4,3),(9,3),(2,1)]⟩ (.node 9835 ⟨3,[(2,3),(9,3)],11,3,4,13,1,[(4,3),(7,1),(2,3)]⟩ (.node 9833 ⟨3,[(2,3),(9,1)],11,3,4,13,1,[(4,3),(7,3),(2,1)]⟩ (.node 9831 ⟨3,[(2,3),(8,3)],10,3,4,12,1,[(4,3),(6,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 9839 ⟨3,[(2,3),(10,3)],12,3,4,14,1,[(4,3),(8,1),(2,3)]⟩ (.node 9837 ⟨3,[(2,3),(10,1)],12,3,4,14,1,[(4,3),(8,3),(2,1)]⟩ .leaf .leaf) .leaf)) (.node 9847 ⟨3,[(2,3),(12,3)],14,3,4,16,1,[(4,3),(10,1),(2,3)]⟩ (.node 9845 ⟨3,[(2,3),(12,1)],14,3,4,16,1,[(4,3),(10,3),(2,1)]⟩ (.node 9843 ⟨3,[(2,3),(11,3)],13,3,4,15,1,[(4,3),(9,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 9849 ⟨3,[(2,3),(13,1)],15,3,4,17,1,[(4,3),(11,3),(2,1)]⟩ .leaf .leaf))) (.node 10479 ⟨3,[(5,3),(2,3)],7,3,4,9,1,[(2,3),(3,1),(4,3)]⟩ (.node 10141 ⟨3,[(4,1),(2,1)],6,3,4,8,1,[(2,3),(2,3),(4,1)]⟩ (.node 10031 ⟨3,[(3,3),(2,3)],5,3,4,7,1,[(2,3),(1,1),(4,3)]⟩ (.node 9917 ⟨3,[(3,1),(2,1)],5,3,4,7,1,[(2,3),(1,3),(4,1)]⟩ .leaf .leaf) .leaf) (.node 10365 ⟨3,[(5,1),(2,1)],7,3,4,9,1,[(2,3),(3,3),(4,1)]⟩ (.node 10255 ⟨3,[(4,3),(2,3)],6,3,4,8,1,[(2,3),(2,1),(4,3)]⟩ .leaf .leaf) .leaf)) (.node 10813 ⟨3,[(7,1),(2,1)],9,3,4,11,1,[(2,3),(5,3),(4,1)]⟩ (.node 10703 ⟨3,[(6,3),(2,3)],8,3,4,10,1,[(2,3),(4,1),(4,3)]⟩ (.node 10589 ⟨3,[(6,1),(2,1)],8,3,4,10,1,[(2,3),(4,3),(4,1)]⟩ .leaf .leaf) .leaf) (.node 10927 ⟨3,[(7,3),(2,3)],9,3,4,11,1,[(2,3),(5,1),(4,3)]⟩ .leaf .leaf)))) (.node 12271 ⟨3,[(13,3),(2,3)],15,3,4,17,1,[(2,3),(11,1),(4,3)]⟩ (.node 11709 ⟨3,[(11,1),(2,1)],13,3,4,15,1,[(2,3),(9,3),(4,1)]⟩ (.node 11375 ⟨3,[(9,3),(2,3)],11,3,4,13,1,[(2,3),(7,1),(4,3)]⟩ (.node 11261 ⟨3,[(9,1),(2,1)],11,3,4,13,1,[(2,3),(7,3),(4,1)]⟩ (.node 11151 ⟨3,[(8,3),(2,3)],10,3,4,12,1,[(2,3),(6,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 11599 ⟨3,[(10,3),(2,3)],12,3,4,14,1,[(2,3),(8,1),(4,3)]⟩ (.node 11485 ⟨3,[(10,1),(2,1)],12,3,4,14,1,[(2,3),(8,3),(4,1)]⟩ .leaf .leaf) .leaf)) (.node 12047 ⟨3,[(12,3),(2,3)],14,3,4,16,1,[(2,3),(10,1),(4,3)]⟩ (.node 11933 ⟨3,[(12,1),(2,1)],14,3,4,16,1,[(2,3),(10,3),(4,1)]⟩ (.node 11823 ⟨3,[(11,3),(2,3)],13,3,4,15,1,[(2,3),(9,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 12157 ⟨3,[(13,1),(2,1)],15,3,4,17,1,[(2,3),(11,3),(4,1)]⟩ .leaf .leaf))) (.node 185081 ⟨1,[(1,3),(1,1),(1,1)],3,4,4,5,3,[(1,1),(2,1),(2,1)]⟩ (.node 178813 ⟨1,[(1,1),(1,1),(2,1)],4,4,4,6,3,[(1,3),(2,1),(3,1)]⟩ (.node 178811 ⟨1,[(1,1),(1,1),(1,3)],3,4,4,4,3,[(1,3),(2,3),(1,3)]⟩ (.node 178809 ⟨1,[(1,1),(1,1),(1,1)],3,4,4,5,3,[(1,3),(3,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 179037 ⟨1,[(1,1),(2,1),(2,1)],5,4,4,7,3,[(1,3),(1,1),(5,1)]⟩ (.node 178923 ⟨1,[(1,1),(1,3),(1,3)],3,4,4,5,3,[(1,3),(1,3),(3,3)]⟩ .leaf .leaf) .leaf)) (.node 185199 ⟨1,[(1,3),(1,3),(2,3)],4,4,4,6,3,[(1,1),(1,3),(4,3)]⟩ (.node 185085 ⟨1,[(1,3),(1,1),(2,1)],4,4,4,6,3,[(1,1),(2,3),(3,1)]⟩ (.node 185083 ⟨1,[(1,3),(1,1),(1,3)],3,4,4,5,3,[(1,1),(3,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 185423 ⟨1,[(1,3),(2,3),(2,3)],5,4,4,7,3,[(1,1),(1,1),(5,3)]⟩ .leaf .leaf)))))))
private def btW5UpReg3_R : TUpBst := (.node 536313 ⟨3,[(1,3),(1,1),(1,1)],3,4,4,5,1,[(1,1),(1,1),(3,1)]⟩ (.node 192925 ⟨1,[(2,1),(8,1),(2,1)],12,4,4,14,3,[(4,1),(6,3),(4,1)]⟩ (.node 191611 ⟨1,[(2,1),(2,1),(9,3)],13,4,4,15,3,[(6,1),(7,1),(2,3)]⟩ (.node 191589 ⟨1,[(2,1),(2,1),(4,1)],8,4,4,10,3,[(6,1),(2,3),(2,1)]⟩ (.node 191577 ⟨1,[(2,1),(2,1),(1,1)],5,4,4,7,3,[(5,3),(1,1),(1,1)]⟩ (.node 191465 ⟨1,[(2,1),(1,3),(1,1)],4,4,4,6,3,[(3,1),(2,3),(1,1)]⟩ (.node 191357 ⟨1,[(2,1),(1,1),(2,1)],5,4,4,7,3,[(3,3),(1,1),(3,1)]⟩ (.node 191355 ⟨1,[(2,1),(1,1),(1,3)],4,4,4,5,3,[(3,3),(1,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 191471 ⟨1,[(2,1),(1,3),(2,3)],5,4,4,7,3,[(3,1),(1,1),(3,3)]⟩ (.node 191467 ⟨1,[(2,1),(1,3),(1,3)],4,4,4,6,3,[(3,1),(1,3),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 191583 ⟨1,[(2,1),(2,1),(2,3)],6,4,4,8,3,[(6,3),(1,1),(1,3)]⟩ (.node 191581 ⟨1,[(2,1),(2,1),(2,1)],6,4,2,8,3,[(8,1)]⟩ (.node 191579 ⟨1,[(2,1),(2,1),(1,3)],5,4,4,7,3,[(5,1),(1,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 191587 ⟨1,[(2,1),(2,1),(3,3)],7,4,4,9,3,[(6,1),(1,1),(2,3)]⟩ (.node 191585 ⟨1,[(2,1),(2,1),(3,1)],7,4,4,9,3,[(6,1),(1,3),(2,1)]⟩ .leaf .leaf) .leaf))) (.node 191601 ⟨1,[(2,1),(2,1),(7,1)],11,4,4,13,3,[(6,1),(5,3),(2,1)]⟩ (.node 191595 ⟨1,[(2,1),(2,1),(5,3)],9,4,4,11,3,[(6,1),(3,1),(2,3)]⟩ (.node 191593 ⟨1,[(2,1),(2,1),(5,1)],9,4,4,11,3,[(6,1),(3,3),(2,1)]⟩ (.node 191591 ⟨1,[(2,1),(2,1),(4,3)],8,4,4,10,3,[(6,1),(2,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 191599 ⟨1,[(2,1),(2,1),(6,3)],10,4,4,12,3,[(6,1),(4,1),(2,3)]⟩ (.node 191597 ⟨1,[(2,1),(2,1),(6,1)],10,4,4,12,3,[(6,1),(4,3),(2,1)]⟩ .leaf .leaf) .leaf)) (.node 191607 ⟨1,[(2,1),(2,1),(8,3)],12,4,4,14,3,[(6,1),(6,1),(2,3)]⟩ (.node 191605 ⟨1,[(2,1),(2,1),(8,1)],12,4,4,14,3,[(6,1),(6,3),(2,1)]⟩ (.node 191603 ⟨1,[(2,1),(2,1),(7,3)],11,4,4,13,3,[(6,1),(5,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 191609 ⟨1,[(2,1),(2,1),(9,1)],13,4,4,15,3,[(6,1),(7,3),(2,1)]⟩ .leaf .leaf)))) (.node 191695 ⟨1,[(2,1),(2,3),(2,3)],6,4,4,8,3,[(4,3),(1,1),(3,3)]⟩ (.node 191623 ⟨1,[(2,1),(2,1),(12,3)],16,4,4,18,3,[(6,1),(10,1),(2,3)]⟩ (.node 191617 ⟨1,[(2,1),(2,1),(11,1)],15,4,4,17,3,[(6,1),(9,3),(2,1)]⟩ (.node 191615 ⟨1,[(2,1),(2,1),(10,3)],14,4,4,16,3,[(6,1),(8,1),(2,3)]⟩ (.node 191613 ⟨1,[(2,1),(2,1),(10,1)],14,4,4,16,3,[(6,1),(8,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 191621 ⟨1,[(2,1),(2,1),(12,1)],16,4,4,18,3,[(6,1),(10,3),(2,1)]⟩ (.node 191619 ⟨1,[(2,1),(2,1),(11,3)],15,4,4,17,3,[(6,1),(9,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 191689 ⟨1,[(2,1),(2,3),(1,1)],5,4,4,7,3,[(4,3),(2,3),(1,1)]⟩ (.node 191627 ⟨1,[(2,1),(2,1),(13,3)],17,4,4,19,3,[(6,1),(11,1),(2,3)]⟩ (.node 191625 ⟨1,[(2,1),(2,1),(13,1)],17,4,4,19,3,[(6,1),(11,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 191691 ⟨1,[(2,1),(2,3),(1,3)],5,4,4,7,3,[(4,3),(1,3),(2,3)]⟩ .leaf .leaf))) (.node 192367 ⟨1,[(2,1),(5,3),(2,3)],9,4,4,11,3,[(4,1),(3,1),(4,3)]⟩ (.node 192029 ⟨1,[(2,1),(4,1),(2,1)],8,4,4,10,3,[(4,1),(2,3),(4,1)]⟩ (.node 191919 ⟨1,[(2,1),(3,3),(2,3)],7,4,4,9,3,[(4,1),(1,1),(4,3)]⟩ (.node 191805 ⟨1,[(2,1),(3,1),(2,1)],7,4,4,9,3,[(4,1),(1,3),(4,1)]⟩ .leaf .leaf) .leaf) (.node 192253 ⟨1,[(2,1),(5,1),(2,1)],9,4,4,11,3,[(4,1),(3,3),(4,1)]⟩ (.node 192143 ⟨1,[(2,1),(4,3),(2,3)],8,4,4,10,3,[(4,1),(2,1),(4,3)]⟩ .leaf .leaf) .leaf)) (.node 192701 ⟨1,[(2,1),(7,1),(2,1)],11,4,4,13,3,[(4,1),(5,3),(4,1)]⟩ (.node 192591 ⟨1,[(2,1),(6,3),(2,3)],10,4,4,12,3,[(4,1),(4,1),(4,3)]⟩ (.node 192477 ⟨1,[(2,1),(6,1),(2,1)],10,4,4,12,3,[(4,1),(4,3),(4,1)]⟩ .leaf .leaf) .leaf) (.node 192815 ⟨1,[(2,1),(7,3),(2,3)],11,4,4,13,3,[(4,1),(5,1),(4,3)]⟩ .leaf .leaf))))) (.node 235599 ⟨1,[(5,3),(2,3),(2,3)],9,4,4,11,3,[(2,1),(3,1),(6,3)]⟩ (.node 194159 ⟨1,[(2,1),(13,3),(2,3)],17,4,4,19,3,[(4,1),(11,1),(4,3)]⟩ (.node 193597 ⟨1,[(2,1),(11,1),(2,1)],15,4,4,17,3,[(4,1),(9,3),(4,1)]⟩ (.node 193263 ⟨1,[(2,1),(9,3),(2,3)],13,4,4,15,3,[(4,1),(7,1),(4,3)]⟩ (.node 193149 ⟨1,[(2,1),(9,1),(2,1)],13,4,4,15,3,[(4,1),(7,3),(4,1)]⟩ (.node 193039 ⟨1,[(2,1),(8,3),(2,3)],12,4,4,14,3,[(4,1),(6,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 193487 ⟨1,[(2,1),(10,3),(2,3)],14,4,4,16,3,[(4,1),(8,1),(4,3)]⟩ (.node 193373 ⟨1,[(2,1),(10,1),(2,1)],14,4,4,16,3,[(4,1),(8,3),(4,1)]⟩ .leaf .leaf) .leaf)) (.node 193935 ⟨1,[(2,1),(12,3),(2,3)],16,4,4,18,3,[(4,1),(10,1),(4,3)]⟩ (.node 193821 ⟨1,[(2,1),(12,1),(2,1)],16,4,4,18,3,[(4,1),(10,3),(4,1)]⟩ (.node 193711 ⟨1,[(2,1),(11,3),(2,3)],15,4,4,17,3,[(4,1),(9,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 194045 ⟨1,[(2,1),(13,1),(2,1)],17,4,4,19,3,[(4,1),(11,3),(4,1)]⟩ .leaf .leaf))) (.node 204125 ⟨1,[(3,1),(2,1),(2,1)],7,4,4,9,3,[(2,1),(1,3),(6,1)]⟩ (.node 197629 ⟨1,[(2,3),(1,1),(2,1)],5,4,4,7,3,[(2,3),(2,3),(3,1)]⟩ (.node 197627 ⟨1,[(2,3),(1,1),(1,3)],4,4,4,6,3,[(2,3),(3,1),(1,3)]⟩ (.node 197625 ⟨1,[(2,3),(1,1),(1,1)],4,4,4,6,3,[(2,3),(2,1),(2,1)]⟩ .leaf .leaf) .leaf) (.node 197967 ⟨1,[(2,3),(2,3),(2,3)],6,4,4,8,3,[(2,3),(1,1),(5,3)]⟩ (.node 197743 ⟨1,[(2,3),(1,3),(2,3)],5,4,4,7,3,[(2,3),(1,3),(4,3)]⟩ .leaf .leaf) .leaf)) (.node 223055 ⟨1,[(4,3),(2,3),(2,3)],8,4,4,10,3,[(2,1),(2,1),(6,3)]⟩ (.node 216669 ⟨1,[(4,1),(2,1),(2,1)],8,4,4,10,3,[(2,1),(2,3),(6,1)]⟩ (.node 210511 ⟨1,[(3,3),(2,3),(2,3)],7,4,4,9,3,[(2,1),(1,1),(6,3)]⟩ .leaf .leaf) .leaf) (.node 229213 ⟨1,[(5,1),(2,1),(2,1)],9,4,4,11,3,[(2,1),(3,3),(6,1)]⟩ .leaf .leaf)))) (.node 304477 ⟨1,[(11,1),(2,1),(2,1)],15,4,4,17,3,[(2,1),(9,3),(6,1)]⟩ (.node 273231 ⟨1,[(8,3),(2,3),(2,3)],12,4,4,14,3,[(2,1),(6,1),(6,3)]⟩ (.node 254301 ⟨1,[(7,1),(2,1),(2,1)],11,4,4,13,3,[(2,1),(5,3),(6,1)]⟩ (.node 248143 ⟨1,[(6,3),(2,3),(2,3)],10,4,4,12,3,[(2,1),(4,1),(6,3)]⟩ (.node 241757 ⟨1,[(6,1),(2,1),(2,1)],10,4,4,12,3,[(2,1),(4,3),(6,1)]⟩ .leaf .leaf) .leaf) (.node 266845 ⟨1,[(8,1),(2,1),(2,1)],12,4,4,14,3,[(2,1),(6,3),(6,1)]⟩ (.node 260687 ⟨1,[(7,3),(2,3),(2,3)],11,4,4,13,3,[(2,1),(5,1),(6,3)]⟩ .leaf .leaf) .leaf)) (.node 291933 ⟨1,[(10,1),(2,1),(2,1)],14,4,4,16,3,[(2,1),(8,3),(6,1)]⟩ (.node 285775 ⟨1,[(9,3),(2,3),(2,3)],13,4,4,15,3,[(2,1),(7,1),(6,3)]⟩ (.node 279389 ⟨1,[(9,1),(2,1),(2,1)],13,4,4,15,3,[(2,1),(7,3),(6,1)]⟩ .leaf .leaf) .leaf) (.node 298319 ⟨1,[(10,3),(2,3),(2,3)],14,4,4,16,3,[(2,1),(8,1),(6,3)]⟩ .leaf .leaf))) (.node 530045 ⟨3,[(1,1),(1,1),(2,1)],4,4,4,6,1,[(1,3),(1,1),(4,1)]⟩ (.node 323407 ⟨1,[(12,3),(2,3),(2,3)],16,4,4,18,3,[(2,1),(10,1),(6,3)]⟩ (.node 317021 ⟨1,[(12,1),(2,1),(2,1)],16,4,4,18,3,[(2,1),(10,3),(6,1)]⟩ (.node 310863 ⟨1,[(11,3),(2,3),(2,3)],15,4,4,17,3,[(2,1),(9,1),(6,3)]⟩ .leaf .leaf) .leaf) (.node 335951 ⟨1,[(13,3),(2,3),(2,3)],17,4,4,19,3,[(2,1),(11,1),(6,3)]⟩ (.node 329565 ⟨1,[(13,1),(2,1),(2,1)],17,4,4,19,3,[(2,1),(11,3),(6,1)]⟩ .leaf .leaf) .leaf)) (.node 530159 ⟨3,[(1,1),(1,3),(2,3)],4,4,4,6,1,[(1,3),(2,1),(3,3)]⟩ (.node 530155 ⟨3,[(1,1),(1,3),(1,3)],3,4,4,5,1,[(1,3),(2,3),(2,3)]⟩ (.node 530153 ⟨3,[(1,1),(1,3),(1,1)],3,4,4,5,1,[(1,3),(3,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 530269 ⟨3,[(1,1),(2,1),(2,1)],5,4,4,7,1,[(1,3),(1,3),(5,1)]⟩ .leaf .leaf)))))) (.node 549309 ⟨3,[(2,3),(3,1),(2,1)],7,4,4,9,1,[(4,3),(1,3),(4,1)]⟩ (.node 549201 ⟨3,[(2,3),(2,3),(3,1)],7,4,4,9,1,[(6,3),(1,3),(2,1)]⟩ (.node 548861 ⟨3,[(2,3),(1,1),(2,1)],5,4,4,7,1,[(3,3),(1,3),(3,1)]⟩ (.node 542697 ⟨3,[(2,1),(1,3),(1,1)],4,4,4,6,1,[(2,1),(3,3),(1,1)]⟩ (.node 536431 ⟨3,[(1,3),(1,3),(2,3)],4,4,4,6,1,[(1,1),(2,3),(3,3)]⟩ (.node 536427 ⟨3,[(1,3),(1,3),(1,3)],3,4,4,5,1,[(1,1),(3,3),(1,3)]⟩ (.node 536425 ⟨3,[(1,3),(1,3),(1,1)],3,4,4,4,1,[(1,1),(2,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 542589 ⟨3,[(2,1),(1,1),(2,1)],5,4,4,7,1,[(2,1),(1,1),(4,1)]⟩ (.node 536655 ⟨3,[(1,3),(2,3),(2,3)],5,4,4,7,1,[(1,1),(1,3),(5,3)]⟩ .leaf .leaf) .leaf)) (.node 542813 ⟨3,[(2,1),(2,1),(2,1)],6,4,4,8,1,[(2,1),(1,3),(5,1)]⟩ (.node 542703 ⟨3,[(2,1),(1,3),(2,3)],5,4,4,7,1,[(2,1),(2,1),(3,3)]⟩ (.node 542699 ⟨3,[(2,1),(1,3),(1,3)],4,4,4,6,1,[(2,1),(2,3),(2,3)]⟩ .leaf .leaf) .leaf) (.node 548859 ⟨3,[(2,3),(1,1),(1,3)],4,4,4,6,1,[(3,3),(2,1),(1,3)]⟩ (.node 548857 ⟨3,[(2,3),(1,1),(1,1)],4,4,4,6,1,[(3,3),(1,1),(2,1)]⟩ .leaf .leaf) .leaf))) (.node 549085 ⟨3,[(2,3),(2,1),(2,1)],6,4,4,8,1,[(4,1),(1,3),(3,1)]⟩ (.node 548975 ⟨3,[(2,3),(1,3),(2,3)],5,4,4,7,1,[(3,1),(1,3),(3,3)]⟩ (.node 548971 ⟨3,[(2,3),(1,3),(1,3)],4,4,4,6,1,[(3,1),(2,3),(1,3)]⟩ (.node 548969 ⟨3,[(2,3),(1,3),(1,1)],4,4,4,5,1,[(3,1),(1,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 549083 ⟨3,[(2,3),(2,1),(1,3)],5,4,4,7,1,[(4,1),(2,1),(1,3)]⟩ (.node 549081 ⟨3,[(2,3),(2,1),(1,1)],5,4,4,7,1,[(4,1),(1,1),(2,1)]⟩ .leaf .leaf) .leaf)) (.node 549197 ⟨3,[(2,3),(2,3),(2,1)],6,4,4,8,1,[(6,1),(1,3),(1,1)]⟩ (.node 549195 ⟨3,[(2,3),(2,3),(1,3)],5,4,4,7,1,[(5,1),(1,3),(1,3)]⟩ (.node 549193 ⟨3,[(2,3),(2,3),(1,1)],5,4,4,7,1,[(5,3),(1,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 549199 ⟨3,[(2,3),(2,3),(2,3)],6,4,2,8,1,[(8,3)]⟩ .leaf .leaf)))) (.node 549223 ⟨3,[(2,3),(2,3),(8,3)],12,4,4,14,1,[(6,3),(6,1),(2,3)]⟩ (.node 549213 ⟨3,[(2,3),(2,3),(6,1)],10,4,4,12,1,[(6,3),(4,3),(2,1)]⟩ (.node 549207 ⟨3,[(2,3),(2,3),(4,3)],8,4,4,10,1,[(6,3),(2,1),(2,3)]⟩ (.node 549205 ⟨3,[(2,3),(2,3),(4,1)],8,4,4,10,1,[(6,3),(2,3),(2,1)]⟩ (.node 549203 ⟨3,[(2,3),(2,3),(3,3)],7,4,4,9,1,[(6,3),(1,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 549211 ⟨3,[(2,3),(2,3),(5,3)],9,4,4,11,1,[(6,3),(3,1),(2,3)]⟩ (.node 549209 ⟨3,[(2,3),(2,3),(5,1)],9,4,4,11,1,[(6,3),(3,3),(2,1)]⟩ .leaf .leaf) .leaf)) (.node 549219 ⟨3,[(2,3),(2,3),(7,3)],11,4,4,13,1,[(6,3),(5,1),(2,3)]⟩ (.node 549217 ⟨3,[(2,3),(2,3),(7,1)],11,4,4,13,1,[(6,3),(5,3),(2,1)]⟩ (.node 549215 ⟨3,[(2,3),(2,3),(6,3)],10,4,4,12,1,[(6,3),(4,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 549221 ⟨3,[(2,3),(2,3),(8,1)],12,4,4,14,1,[(6,3),(6,3),(2,1)]⟩ .leaf .leaf))) (.node 549235 ⟨3,[(2,3),(2,3),(11,3)],15,4,4,17,1,[(6,3),(9,1),(2,3)]⟩ (.node 549229 ⟨3,[(2,3),(2,3),(10,1)],14,4,4,16,1,[(6,3),(8,3),(2,1)]⟩ (.node 549227 ⟨3,[(2,3),(2,3),(9,3)],13,4,4,15,1,[(6,3),(7,1),(2,3)]⟩ (.node 549225 ⟨3,[(2,3),(2,3),(9,1)],13,4,4,15,1,[(6,3),(7,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 549233 ⟨3,[(2,3),(2,3),(11,1)],15,4,4,17,1,[(6,3),(9,3),(2,1)]⟩ (.node 549231 ⟨3,[(2,3),(2,3),(10,3)],14,4,4,16,1,[(6,3),(8,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 549241 ⟨3,[(2,3),(2,3),(13,1)],17,4,4,19,1,[(6,3),(11,3),(2,1)]⟩ (.node 549239 ⟨3,[(2,3),(2,3),(12,3)],16,4,4,18,1,[(6,3),(10,1),(2,3)]⟩ (.node 549237 ⟨3,[(2,3),(2,3),(12,1)],16,4,4,18,1,[(6,3),(10,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 549243 ⟨3,[(2,3),(2,3),(13,3)],17,4,4,19,1,[(6,3),(11,1),(2,3)]⟩ .leaf .leaf))))) (.node 555357 ⟨3,[(3,1),(2,1),(2,1)],7,4,4,9,1,[(2,3),(1,3),(6,1)]⟩ (.node 550543 ⟨3,[(2,3),(8,3),(2,3)],12,4,4,14,1,[(4,3),(6,1),(4,3)]⟩ (.node 549981 ⟨3,[(2,3),(6,1),(2,1)],10,4,4,12,1,[(4,3),(4,3),(4,1)]⟩ (.node 549647 ⟨3,[(2,3),(4,3),(2,3)],8,4,4,10,1,[(4,3),(2,1),(4,3)]⟩ (.node 549533 ⟨3,[(2,3),(4,1),(2,1)],8,4,4,10,1,[(4,3),(2,3),(4,1)]⟩ (.node 549423 ⟨3,[(2,3),(3,3),(2,3)],7,4,4,9,1,[(4,3),(1,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 549871 ⟨3,[(2,3),(5,3),(2,3)],9,4,4,11,1,[(4,3),(3,1),(4,3)]⟩ (.node 549757 ⟨3,[(2,3),(5,1),(2,1)],9,4,4,11,1,[(4,3),(3,3),(4,1)]⟩ .leaf .leaf) .leaf)) (.node 550319 ⟨3,[(2,3),(7,3),(2,3)],11,4,4,13,1,[(4,3),(5,1),(4,3)]⟩ (.node 550205 ⟨3,[(2,3),(7,1),(2,1)],11,4,4,13,1,[(4,3),(5,3),(4,1)]⟩ (.node 550095 ⟨3,[(2,3),(6,3),(2,3)],10,4,4,12,1,[(4,3),(4,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 550429 ⟨3,[(2,3),(8,1),(2,1)],12,4,4,14,1,[(4,3),(6,3),(4,1)]⟩ .leaf .leaf))) (.node 551215 ⟨3,[(2,3),(11,3),(2,3)],15,4,4,17,1,[(4,3),(9,1),(4,3)]⟩ (.node 550877 ⟨3,[(2,3),(10,1),(2,1)],14,4,4,16,1,[(4,3),(8,3),(4,1)]⟩ (.node 550767 ⟨3,[(2,3),(9,3),(2,3)],13,4,4,15,1,[(4,3),(7,1),(4,3)]⟩ (.node 550653 ⟨3,[(2,3),(9,1),(2,1)],13,4,4,15,1,[(4,3),(7,3),(4,1)]⟩ .leaf .leaf) .leaf) (.node 551101 ⟨3,[(2,3),(11,1),(2,1)],15,4,4,17,1,[(4,3),(9,3),(4,1)]⟩ (.node 550991 ⟨3,[(2,3),(10,3),(2,3)],14,4,4,16,1,[(4,3),(8,1),(4,3)]⟩ .leaf .leaf) .leaf)) (.node 551549 ⟨3,[(2,3),(13,1),(2,1)],17,4,4,19,1,[(4,3),(11,3),(4,1)]⟩ (.node 551439 ⟨3,[(2,3),(12,3),(2,3)],16,4,4,18,1,[(4,3),(10,1),(4,3)]⟩ (.node 551325 ⟨3,[(2,3),(12,1),(2,1)],16,4,4,18,1,[(4,3),(10,3),(4,1)]⟩ .leaf .leaf) .leaf) (.node 551663 ⟨3,[(2,3),(13,3),(2,3)],17,4,4,19,1,[(4,3),(11,1),(4,3)]⟩ .leaf .leaf)))) (.node 624463 ⟨3,[(8,3),(2,3),(2,3)],12,4,4,14,1,[(2,3),(6,1),(6,3)]⟩ (.node 592989 ⟨3,[(6,1),(2,1),(2,1)],10,4,4,12,1,[(2,3),(4,3),(6,1)]⟩ (.node 574287 ⟨3,[(4,3),(2,3),(2,3)],8,4,4,10,1,[(2,3),(2,1),(6,3)]⟩ (.node 567901 ⟨3,[(4,1),(2,1),(2,1)],8,4,4,10,1,[(2,3),(2,3),(6,1)]⟩ (.node 561743 ⟨3,[(3,3),(2,3),(2,3)],7,4,4,9,1,[(2,3),(1,1),(6,3)]⟩ .leaf .leaf) .leaf) (.node 586831 ⟨3,[(5,3),(2,3),(2,3)],9,4,4,11,1,[(2,3),(3,1),(6,3)]⟩ (.node 580445 ⟨3,[(5,1),(2,1),(2,1)],9,4,4,11,1,[(2,3),(3,3),(6,1)]⟩ .leaf .leaf) .leaf)) (.node 611919 ⟨3,[(7,3),(2,3),(2,3)],11,4,4,13,1,[(2,3),(5,1),(6,3)]⟩ (.node 605533 ⟨3,[(7,1),(2,1),(2,1)],11,4,4,13,1,[(2,3),(5,3),(6,1)]⟩ (.node 599375 ⟨3,[(6,3),(2,3),(2,3)],10,4,4,12,1,[(2,3),(4,1),(6,3)]⟩ .leaf .leaf) .leaf) (.node 618077 ⟨3,[(8,1),(2,1),(2,1)],12,4,4,14,1,[(2,3),(6,3),(6,1)]⟩ .leaf .leaf))) (.node 662095 ⟨3,[(11,3),(2,3),(2,3)],15,4,4,17,1,[(2,3),(9,1),(6,3)]⟩ (.node 643165 ⟨3,[(10,1),(2,1),(2,1)],14,4,4,16,1,[(2,3),(8,3),(6,1)]⟩ (.node 637007 ⟨3,[(9,3),(2,3),(2,3)],13,4,4,15,1,[(2,3),(7,1),(6,3)]⟩ (.node 630621 ⟨3,[(9,1),(2,1),(2,1)],13,4,4,15,1,[(2,3),(7,3),(6,1)]⟩ .leaf .leaf) .leaf) (.node 655709 ⟨3,[(11,1),(2,1),(2,1)],15,4,4,17,1,[(2,3),(9,3),(6,1)]⟩ (.node 649551 ⟨3,[(10,3),(2,3),(2,3)],14,4,4,16,1,[(2,3),(8,1),(6,3)]⟩ .leaf .leaf) .leaf)) (.node 680797 ⟨3,[(13,1),(2,1),(2,1)],17,4,4,19,1,[(2,3),(11,3),(6,1)]⟩ (.node 674639 ⟨3,[(12,3),(2,3),(2,3)],16,4,4,18,1,[(2,3),(10,1),(6,3)]⟩ (.node 668253 ⟨3,[(12,1),(2,1),(2,1)],16,4,4,18,1,[(2,3),(10,3),(6,1)]⟩ .leaf .leaf) .leaf) (.node 687183 ⟨3,[(13,3),(2,3),(2,3)],17,4,4,19,1,[(2,3),(11,1),(6,3)]⟩ .leaf .leaf)))))))
private def btW5UpReg3 : TUpBst := (.node 191353 ⟨1,[(2,1),(1,1),(1,1)],4,4,4,6,3,[(3,3),(2,1),(1,1)]⟩ btW5UpReg3_L btW5UpReg3_R)
private def btW5UpTop3 : TUpBst := (.node 191355 ⟨1,[(2,1),(1,1),(1,3)],4,4,4,5,3,[(3,3),(1,3),(1,3)]⟩ (.node 3535 ⟨1,[(2,3),(2,3)],4,3,4,6,3,[(2,3),(1,1),(3,3)]⟩ (.node 203 ⟨3,[(9,3)],9,2,4,11,1,[(2,3),(7,1),(2,3)]⟩ (.node 99 ⟨1,[(11,3)],11,2,4,13,3,[(2,1),(9,1),(2,3)]⟩ (.node 75 ⟨1,[(5,3)],5,2,4,7,3,[(2,1),(3,1),(2,3)]⟩ (.node 63 ⟨1,[(2,3)],2,2,4,4,3,[(2,3),(1,1),(1,3)]⟩ (.node 59 ⟨1,[(1,3)],1,2,4,3,3,[(1,1),(1,1),(1,3)]⟩ (.node 3 ⟨3,[],0,1,2,2,1,[(2,3)]⟩ .leaf .leaf) .leaf) (.node 71 ⟨1,[(4,3)],4,2,4,6,3,[(2,1),(2,1),(2,3)]⟩ (.node 67 ⟨1,[(3,3)],3,2,4,5,3,[(2,1),(1,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 87 ⟨1,[(8,3)],8,2,4,10,3,[(2,1),(6,1),(2,3)]⟩ (.node 83 ⟨1,[(7,3)],7,2,4,9,3,[(2,1),(5,1),(2,3)]⟩ (.node 79 ⟨1,[(6,3)],6,2,4,8,3,[(2,1),(4,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 95 ⟨1,[(10,3)],10,2,4,12,3,[(2,1),(8,1),(2,3)]⟩ (.node 91 ⟨1,[(9,3)],9,2,4,11,3,[(2,1),(7,1),(2,3)]⟩ .leaf .leaf) .leaf))) (.node 183 ⟨3,[(4,3)],4,2,4,6,1,[(2,3),(2,1),(2,3)]⟩ (.node 171 ⟨3,[(1,3)],1,2,4,3,1,[(1,1),(1,3),(1,3)]⟩ (.node 107 ⟨1,[(13,3)],13,2,4,15,3,[(2,1),(11,1),(2,3)]⟩ (.node 103 ⟨1,[(12,3)],12,2,4,14,3,[(2,1),(10,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 179 ⟨3,[(3,3)],3,2,4,5,1,[(2,3),(1,1),(2,3)]⟩ (.node 175 ⟨3,[(2,3)],2,2,2,4,1,[(4,3)]⟩ .leaf .leaf) .leaf)) (.node 195 ⟨3,[(7,3)],7,2,4,9,1,[(2,3),(5,1),(2,3)]⟩ (.node 191 ⟨3,[(6,3)],6,2,4,8,1,[(2,3),(4,1),(2,3)]⟩ (.node 187 ⟨3,[(5,3)],5,2,4,7,1,[(2,3),(3,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 199 ⟨3,[(8,3)],8,2,4,10,1,[(2,3),(6,1),(2,3)]⟩ .leaf .leaf)))) (.node 3431 ⟨1,[(2,1),(4,3)],6,3,4,8,3,[(4,1),(2,1),(2,3)]⟩ (.node 3307 ⟨1,[(1,3),(1,3)],2,3,4,4,3,[(1,1),(1,3),(2,3)]⟩ (.node 215 ⟨3,[(12,3)],12,2,4,14,1,[(2,3),(10,1),(2,3)]⟩ (.node 211 ⟨3,[(11,3)],11,2,4,13,1,[(2,3),(9,1),(2,3)]⟩ (.node 207 ⟨3,[(10,3)],10,2,4,12,1,[(2,3),(8,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 3195 ⟨1,[(1,1),(1,3)],2,3,4,3,3,[(1,3),(1,3),(1,3)]⟩ (.node 219 ⟨3,[(13,3)],13,2,4,15,1,[(2,3),(11,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 3423 ⟨1,[(2,1),(2,3)],4,3,4,6,3,[(4,3),(1,1),(1,3)]⟩ (.node 3419 ⟨1,[(2,1),(1,3)],3,3,4,5,3,[(3,1),(1,1),(1,3)]⟩ (.node 3311 ⟨1,[(1,3),(2,3)],3,3,4,5,3,[(1,1),(1,1),(3,3)]⟩ .leaf .leaf) .leaf) (.node 3427 ⟨1,[(2,1),(3,3)],5,3,4,7,3,[(4,1),(1,1),(2,3)]⟩ .leaf .leaf))) (.node 3455 ⟨1,[(2,1),(10,3)],12,3,4,14,3,[(4,1),(8,1),(2,3)]⟩ (.node 3443 ⟨1,[(2,1),(7,3)],9,3,4,11,3,[(4,1),(5,1),(2,3)]⟩ (.node 3439 ⟨1,[(2,1),(6,3)],8,3,4,10,3,[(4,1),(4,1),(2,3)]⟩ (.node 3435 ⟨1,[(2,1),(5,3)],7,3,4,9,3,[(4,1),(3,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 3451 ⟨1,[(2,1),(9,3)],11,3,4,13,3,[(4,1),(7,1),(2,3)]⟩ (.node 3447 ⟨1,[(2,1),(8,3)],10,3,4,12,3,[(4,1),(6,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 3467 ⟨1,[(2,1),(13,3)],15,3,4,17,3,[(4,1),(11,1),(2,3)]⟩ (.node 3463 ⟨1,[(2,1),(12,3)],14,3,4,16,3,[(4,1),(10,1),(2,3)]⟩ (.node 3459 ⟨1,[(2,1),(11,3)],13,3,4,15,3,[(4,1),(9,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 3531 ⟨1,[(2,3),(1,3)],3,3,4,5,3,[(2,3),(1,3),(2,3)]⟩ .leaf .leaf))))) (.node 9831 ⟨3,[(2,3),(8,3)],10,3,4,12,1,[(4,3),(6,1),(2,3)]⟩ (.node 9467 ⟨3,[(1,1),(1,3)],2,3,4,4,1,[(1,3),(2,1),(1,3)]⟩ (.node 4879 ⟨1,[(8,3),(2,3)],10,3,4,12,3,[(2,1),(6,1),(4,3)]⟩ (.node 4207 ⟨1,[(5,3),(2,3)],7,3,4,9,3,[(2,1),(3,1),(4,3)]⟩ (.node 3983 ⟨1,[(4,3),(2,3)],6,3,4,8,3,[(2,1),(2,1),(4,3)]⟩ (.node 3759 ⟨1,[(3,3),(2,3)],5,3,4,7,3,[(2,1),(1,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 4655 ⟨1,[(7,3),(2,3)],9,3,4,11,3,[(2,1),(5,1),(4,3)]⟩ (.node 4431 ⟨1,[(6,3),(2,3)],8,3,4,10,3,[(2,1),(4,1),(4,3)]⟩ .leaf .leaf) .leaf)) (.node 5551 ⟨1,[(11,3),(2,3)],13,3,4,15,3,[(2,1),(9,1),(4,3)]⟩ (.node 5327 ⟨1,[(10,3),(2,3)],12,3,4,14,3,[(2,1),(8,1),(4,3)]⟩ (.node 5103 ⟨1,[(9,3),(2,3)],11,3,4,13,3,[(2,1),(7,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 5999 ⟨1,[(13,3),(2,3)],15,3,4,17,3,[(2,1),(11,1),(4,3)]⟩ (.node 5775 ⟨1,[(12,3),(2,3)],14,3,4,16,3,[(2,1),(10,1),(4,3)]⟩ .leaf .leaf) .leaf))) (.node 9811 ⟨3,[(2,3),(3,3)],5,3,4,7,1,[(4,3),(1,1),(2,3)]⟩ (.node 9691 ⟨3,[(2,1),(1,3)],3,3,4,5,1,[(2,1),(2,1),(1,3)]⟩ (.node 9583 ⟨3,[(1,3),(2,3)],3,3,4,5,1,[(1,1),(1,3),(3,3)]⟩ (.node 9579 ⟨3,[(1,3),(1,3)],2,3,4,4,1,[(1,1),(2,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 9807 ⟨3,[(2,3),(2,3)],4,3,2,6,1,[(6,3)]⟩ (.node 9803 ⟨3,[(2,3),(1,3)],3,3,4,5,1,[(3,1),(1,3),(1,3)]⟩ .leaf .leaf) .leaf)) (.node 9823 ⟨3,[(2,3),(6,3)],8,3,4,10,1,[(4,3),(4,1),(2,3)]⟩ (.node 9819 ⟨3,[(2,3),(5,3)],7,3,4,9,1,[(4,3),(3,1),(2,3)]⟩ (.node 9815 ⟨3,[(2,3),(4,3)],6,3,4,8,1,[(4,3),(2,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 9827 ⟨3,[(2,3),(7,3)],9,3,4,11,1,[(4,3),(5,1),(2,3)]⟩ .leaf .leaf)))) (.node 11151 ⟨3,[(8,3),(2,3)],10,3,4,12,1,[(2,3),(6,1),(4,3)]⟩ (.node 10031 ⟨3,[(3,3),(2,3)],5,3,4,7,1,[(2,3),(1,1),(4,3)]⟩ (.node 9843 ⟨3,[(2,3),(11,3)],13,3,4,15,1,[(4,3),(9,1),(2,3)]⟩ (.node 9839 ⟨3,[(2,3),(10,3)],12,3,4,14,1,[(4,3),(8,1),(2,3)]⟩ (.node 9835 ⟨3,[(2,3),(9,3)],11,3,4,13,1,[(4,3),(7,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 9851 ⟨3,[(2,3),(13,3)],15,3,4,17,1,[(4,3),(11,1),(2,3)]⟩ (.node 9847 ⟨3,[(2,3),(12,3)],14,3,4,16,1,[(4,3),(10,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 10703 ⟨3,[(6,3),(2,3)],8,3,4,10,1,[(2,3),(4,1),(4,3)]⟩ (.node 10479 ⟨3,[(5,3),(2,3)],7,3,4,9,1,[(2,3),(3,1),(4,3)]⟩ (.node 10255 ⟨3,[(4,3),(2,3)],6,3,4,8,1,[(2,3),(2,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 10927 ⟨3,[(7,3),(2,3)],9,3,4,11,1,[(2,3),(5,1),(4,3)]⟩ .leaf .leaf))) (.node 178811 ⟨1,[(1,1),(1,1),(1,3)],3,4,4,4,3,[(1,3),(2,3),(1,3)]⟩ (.node 11823 ⟨3,[(11,3),(2,3)],13,3,4,15,1,[(2,3),(9,1),(4,3)]⟩ (.node 11599 ⟨3,[(10,3),(2,3)],12,3,4,14,1,[(2,3),(8,1),(4,3)]⟩ (.node 11375 ⟨3,[(9,3),(2,3)],11,3,4,13,1,[(2,3),(7,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 12271 ⟨3,[(13,3),(2,3)],15,3,4,17,1,[(2,3),(11,1),(4,3)]⟩ (.node 12047 ⟨3,[(12,3),(2,3)],14,3,4,16,1,[(2,3),(10,1),(4,3)]⟩ .leaf .leaf) .leaf)) (.node 185199 ⟨1,[(1,3),(1,3),(2,3)],4,4,4,6,3,[(1,1),(1,3),(4,3)]⟩ (.node 185083 ⟨1,[(1,3),(1,1),(1,3)],3,4,4,5,3,[(1,1),(3,1),(1,3)]⟩ (.node 178923 ⟨1,[(1,1),(1,3),(1,3)],3,4,4,5,3,[(1,3),(1,3),(3,3)]⟩ .leaf .leaf) .leaf) (.node 185423 ⟨1,[(1,3),(2,3),(2,3)],5,4,4,7,3,[(1,1),(1,1),(5,3)]⟩ .leaf .leaf)))))) (.node 536427 ⟨3,[(1,3),(1,3),(1,3)],3,4,4,5,1,[(1,1),(3,3),(1,3)]⟩ (.node 193039 ⟨1,[(2,1),(8,3),(2,3)],12,4,4,14,3,[(4,1),(6,1),(4,3)]⟩ (.node 191615 ⟨1,[(2,1),(2,1),(10,3)],14,4,4,16,3,[(6,1),(8,1),(2,3)]⟩ (.node 191591 ⟨1,[(2,1),(2,1),(4,3)],8,4,4,10,3,[(6,1),(2,1),(2,3)]⟩ (.node 191579 ⟨1,[(2,1),(2,1),(1,3)],5,4,4,7,3,[(5,1),(1,1),(1,3)]⟩ (.node 191471 ⟨1,[(2,1),(1,3),(2,3)],5,4,4,7,3,[(3,1),(1,1),(3,3)]⟩ (.node 191467 ⟨1,[(2,1),(1,3),(1,3)],4,4,4,6,3,[(3,1),(1,3),(2,3)]⟩ .leaf .leaf) .leaf) (.node 191587 ⟨1,[(2,1),(2,1),(3,3)],7,4,4,9,3,[(6,1),(1,1),(2,3)]⟩ (.node 191583 ⟨1,[(2,1),(2,1),(2,3)],6,4,4,8,3,[(6,3),(1,1),(1,3)]⟩ .leaf .leaf) .leaf)) (.node 191603 ⟨1,[(2,1),(2,1),(7,3)],11,4,4,13,3,[(6,1),(5,1),(2,3)]⟩ (.node 191599 ⟨1,[(2,1),(2,1),(6,3)],10,4,4,12,3,[(6,1),(4,1),(2,3)]⟩ (.node 191595 ⟨1,[(2,1),(2,1),(5,3)],9,4,4,11,3,[(6,1),(3,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 191611 ⟨1,[(2,1),(2,1),(9,3)],13,4,4,15,3,[(6,1),(7,1),(2,3)]⟩ (.node 191607 ⟨1,[(2,1),(2,1),(8,3)],12,4,4,14,3,[(6,1),(6,1),(2,3)]⟩ .leaf .leaf) .leaf))) (.node 191919 ⟨1,[(2,1),(3,3),(2,3)],7,4,4,9,3,[(4,1),(1,1),(4,3)]⟩ (.node 191627 ⟨1,[(2,1),(2,1),(13,3)],17,4,4,19,3,[(6,1),(11,1),(2,3)]⟩ (.node 191623 ⟨1,[(2,1),(2,1),(12,3)],16,4,4,18,3,[(6,1),(10,1),(2,3)]⟩ (.node 191619 ⟨1,[(2,1),(2,1),(11,3)],15,4,4,17,3,[(6,1),(9,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 191695 ⟨1,[(2,1),(2,3),(2,3)],6,4,4,8,3,[(4,3),(1,1),(3,3)]⟩ (.node 191691 ⟨1,[(2,1),(2,3),(1,3)],5,4,4,7,3,[(4,3),(1,3),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 192591 ⟨1,[(2,1),(6,3),(2,3)],10,4,4,12,3,[(4,1),(4,1),(4,3)]⟩ (.node 192367 ⟨1,[(2,1),(5,3),(2,3)],9,4,4,11,3,[(4,1),(3,1),(4,3)]⟩ (.node 192143 ⟨1,[(2,1),(4,3),(2,3)],8,4,4,10,3,[(4,1),(2,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 192815 ⟨1,[(2,1),(7,3),(2,3)],11,4,4,13,3,[(4,1),(5,1),(4,3)]⟩ .leaf .leaf)))) (.node 235599 ⟨1,[(5,3),(2,3),(2,3)],9,4,4,11,3,[(2,1),(3,1),(6,3)]⟩ (.node 197627 ⟨1,[(2,3),(1,1),(1,3)],4,4,4,6,3,[(2,3),(3,1),(1,3)]⟩ (.node 193711 ⟨1,[(2,1),(11,3),(2,3)],15,4,4,17,3,[(4,1),(9,1),(4,3)]⟩ (.node 193487 ⟨1,[(2,1),(10,3),(2,3)],14,4,4,16,3,[(4,1),(8,1),(4,3)]⟩ (.node 193263 ⟨1,[(2,1),(9,3),(2,3)],13,4,4,15,3,[(4,1),(7,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 194159 ⟨1,[(2,1),(13,3),(2,3)],17,4,4,19,3,[(4,1),(11,1),(4,3)]⟩ (.node 193935 ⟨1,[(2,1),(12,3),(2,3)],16,4,4,18,3,[(4,1),(10,1),(4,3)]⟩ .leaf .leaf) .leaf)) (.node 210511 ⟨1,[(3,3),(2,3),(2,3)],7,4,4,9,3,[(2,1),(1,1),(6,3)]⟩ (.node 197967 ⟨1,[(2,3),(2,3),(2,3)],6,4,4,8,3,[(2,3),(1,1),(5,3)]⟩ (.node 197743 ⟨1,[(2,3),(1,3),(2,3)],5,4,4,7,3,[(2,3),(1,3),(4,3)]⟩ .leaf .leaf) .leaf) (.node 223055 ⟨1,[(4,3),(2,3),(2,3)],8,4,4,10,3,[(2,1),(2,1),(6,3)]⟩ .leaf .leaf))) (.node 310863 ⟨1,[(11,3),(2,3),(2,3)],15,4,4,17,3,[(2,1),(9,1),(6,3)]⟩ (.node 273231 ⟨1,[(8,3),(2,3),(2,3)],12,4,4,14,3,[(2,1),(6,1),(6,3)]⟩ (.node 260687 ⟨1,[(7,3),(2,3),(2,3)],11,4,4,13,3,[(2,1),(5,1),(6,3)]⟩ (.node 248143 ⟨1,[(6,3),(2,3),(2,3)],10,4,4,12,3,[(2,1),(4,1),(6,3)]⟩ .leaf .leaf) .leaf) (.node 298319 ⟨1,[(10,3),(2,3),(2,3)],14,4,4,16,3,[(2,1),(8,1),(6,3)]⟩ (.node 285775 ⟨1,[(9,3),(2,3),(2,3)],13,4,4,15,3,[(2,1),(7,1),(6,3)]⟩ .leaf .leaf) .leaf)) (.node 530155 ⟨3,[(1,1),(1,3),(1,3)],3,4,4,5,1,[(1,3),(2,3),(2,3)]⟩ (.node 335951 ⟨1,[(13,3),(2,3),(2,3)],17,4,4,19,3,[(2,1),(11,1),(6,3)]⟩ (.node 323407 ⟨1,[(12,3),(2,3),(2,3)],16,4,4,18,3,[(2,1),(10,1),(6,3)]⟩ .leaf .leaf) .leaf) (.node 530159 ⟨3,[(1,1),(1,3),(2,3)],4,4,4,6,1,[(1,3),(2,1),(3,3)]⟩ .leaf .leaf))))) (.node 549423 ⟨3,[(2,3),(3,3),(2,3)],7,4,4,9,1,[(4,3),(1,1),(4,3)]⟩ (.node 549203 ⟨3,[(2,3),(2,3),(3,3)],7,4,4,9,1,[(6,3),(1,1),(2,3)]⟩ (.node 548971 ⟨3,[(2,3),(1,3),(1,3)],4,4,4,6,1,[(3,1),(2,3),(1,3)]⟩ (.node 542699 ⟨3,[(2,1),(1,3),(1,3)],4,4,4,6,1,[(2,1),(2,3),(2,3)]⟩ (.node 536655 ⟨3,[(1,3),(2,3),(2,3)],5,4,4,7,1,[(1,1),(1,3),(5,3)]⟩ (.node 536431 ⟨3,[(1,3),(1,3),(2,3)],4,4,4,6,1,[(1,1),(2,3),(3,3)]⟩ .leaf .leaf) .leaf) (.node 548859 ⟨3,[(2,3),(1,1),(1,3)],4,4,4,6,1,[(3,3),(2,1),(1,3)]⟩ (.node 542703 ⟨3,[(2,1),(1,3),(2,3)],5,4,4,7,1,[(2,1),(2,1),(3,3)]⟩ .leaf .leaf) .leaf)) (.node 549195 ⟨3,[(2,3),(2,3),(1,3)],5,4,4,7,1,[(5,1),(1,3),(1,3)]⟩ (.node 549083 ⟨3,[(2,3),(2,1),(1,3)],5,4,4,7,1,[(4,1),(2,1),(1,3)]⟩ (.node 548975 ⟨3,[(2,3),(1,3),(2,3)],5,4,4,7,1,[(3,1),(1,3),(3,3)]⟩ .leaf .leaf) .leaf) (.node 549199 ⟨3,[(2,3),(2,3),(2,3)],6,4,2,8,1,[(8,3)]⟩ .leaf .leaf))) (.node 549227 ⟨3,[(2,3),(2,3),(9,3)],13,4,4,15,1,[(6,3),(7,1),(2,3)]⟩ (.node 549215 ⟨3,[(2,3),(2,3),(6,3)],10,4,4,12,1,[(6,3),(4,1),(2,3)]⟩ (.node 549211 ⟨3,[(2,3),(2,3),(5,3)],9,4,4,11,1,[(6,3),(3,1),(2,3)]⟩ (.node 549207 ⟨3,[(2,3),(2,3),(4,3)],8,4,4,10,1,[(6,3),(2,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 549223 ⟨3,[(2,3),(2,3),(8,3)],12,4,4,14,1,[(6,3),(6,1),(2,3)]⟩ (.node 549219 ⟨3,[(2,3),(2,3),(7,3)],11,4,4,13,1,[(6,3),(5,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 549239 ⟨3,[(2,3),(2,3),(12,3)],16,4,4,18,1,[(6,3),(10,1),(2,3)]⟩ (.node 549235 ⟨3,[(2,3),(2,3),(11,3)],15,4,4,17,1,[(6,3),(9,1),(2,3)]⟩ (.node 549231 ⟨3,[(2,3),(2,3),(10,3)],14,4,4,16,1,[(6,3),(8,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 549243 ⟨3,[(2,3),(2,3),(13,3)],17,4,4,19,1,[(6,3),(11,1),(2,3)]⟩ .leaf .leaf)))) (.node 561743 ⟨3,[(3,3),(2,3),(2,3)],7,4,4,9,1,[(2,3),(1,1),(6,3)]⟩ (.node 550767 ⟨3,[(2,3),(9,3),(2,3)],13,4,4,15,1,[(4,3),(7,1),(4,3)]⟩ (.node 550095 ⟨3,[(2,3),(6,3),(2,3)],10,4,4,12,1,[(4,3),(4,1),(4,3)]⟩ (.node 549871 ⟨3,[(2,3),(5,3),(2,3)],9,4,4,11,1,[(4,3),(3,1),(4,3)]⟩ (.node 549647 ⟨3,[(2,3),(4,3),(2,3)],8,4,4,10,1,[(4,3),(2,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 550543 ⟨3,[(2,3),(8,3),(2,3)],12,4,4,14,1,[(4,3),(6,1),(4,3)]⟩ (.node 550319 ⟨3,[(2,3),(7,3),(2,3)],11,4,4,13,1,[(4,3),(5,1),(4,3)]⟩ .leaf .leaf) .leaf)) (.node 551439 ⟨3,[(2,3),(12,3),(2,3)],16,4,4,18,1,[(4,3),(10,1),(4,3)]⟩ (.node 551215 ⟨3,[(2,3),(11,3),(2,3)],15,4,4,17,1,[(4,3),(9,1),(4,3)]⟩ (.node 550991 ⟨3,[(2,3),(10,3),(2,3)],14,4,4,16,1,[(4,3),(8,1),(4,3)]⟩ .leaf .leaf) .leaf) (.node 551663 ⟨3,[(2,3),(13,3),(2,3)],17,4,4,19,1,[(4,3),(11,1),(4,3)]⟩ .leaf .leaf))) (.node 637007 ⟨3,[(9,3),(2,3),(2,3)],13,4,4,15,1,[(2,3),(7,1),(6,3)]⟩ (.node 599375 ⟨3,[(6,3),(2,3),(2,3)],10,4,4,12,1,[(2,3),(4,1),(6,3)]⟩ (.node 586831 ⟨3,[(5,3),(2,3),(2,3)],9,4,4,11,1,[(2,3),(3,1),(6,3)]⟩ (.node 574287 ⟨3,[(4,3),(2,3),(2,3)],8,4,4,10,1,[(2,3),(2,1),(6,3)]⟩ .leaf .leaf) .leaf) (.node 624463 ⟨3,[(8,3),(2,3),(2,3)],12,4,4,14,1,[(2,3),(6,1),(6,3)]⟩ (.node 611919 ⟨3,[(7,3),(2,3),(2,3)],11,4,4,13,1,[(2,3),(5,1),(6,3)]⟩ .leaf .leaf) .leaf)) (.node 674639 ⟨3,[(12,3),(2,3),(2,3)],16,4,4,18,1,[(2,3),(10,1),(6,3)]⟩ (.node 662095 ⟨3,[(11,3),(2,3),(2,3)],15,4,4,17,1,[(2,3),(9,1),(6,3)]⟩ (.node 649551 ⟨3,[(10,3),(2,3),(2,3)],14,4,4,16,1,[(2,3),(8,1),(6,3)]⟩ .leaf .leaf) .leaf) (.node 687183 ⟨3,[(13,3),(2,3),(2,3)],17,4,4,19,1,[(2,3),(11,1),(6,3)]⟩ .leaf .leaf)))))))
private def btW5UpReg4 : TUpBst := (.node 178927 ⟨1,[(1,1),(1,3),(2,3)],4,4,4,7,1,[(4,1),(2,1),(1,3)]⟩ (.node 3419 ⟨1,[(2,1),(1,3)],3,3,4,5,1,[(1,3),(2,3),(2,3)]⟩ (.node 171 ⟨3,[(1,3)],1,2,4,4,3,[(2,3),(1,1),(1,3)]⟩ (.node 59 ⟨1,[(1,3)],1,2,4,3,1,[(1,1),(1,3),(1,3)]⟩ (.node 3 ⟨3,[],0,1,4,3,3,[(1,1),(1,1),(1,3)]⟩ (.node 1 ⟨1,[],0,1,4,3,1,[(1,3),(1,3),(1,1)]⟩ .leaf .leaf) (.node 57 ⟨1,[(1,1)],1,2,4,4,1,[(2,1),(1,3),(1,1)]⟩ .leaf .leaf)) (.node 169 ⟨3,[(1,1)],1,2,4,3,3,[(1,3),(1,1),(1,1)]⟩ (.node 61 ⟨1,[(2,1)],2,2,4,5,1,[(1,3),(3,3),(1,1)]⟩ .leaf .leaf) .leaf)) (.node 3195 ⟨1,[(1,1),(1,3)],2,3,2,4,1,[(4,3)]⟩ (.node 3193 ⟨1,[(1,1),(1,1)],2,3,4,5,1,[(2,3),(1,3),(2,1)]⟩ (.node 175 ⟨3,[(2,3)],2,2,4,5,3,[(1,1),(3,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3305 ⟨1,[(1,3),(1,1)],2,3,4,4,1,[(1,1),(2,1),(1,1)]⟩ (.node 3197 ⟨1,[(1,1),(2,1)],3,3,4,6,1,[(2,1),(3,3),(1,1)]⟩ .leaf .leaf) .leaf))) (.node 9807 ⟨3,[(2,3),(2,3)],4,3,4,7,3,[(1,1),(5,1),(1,3)]⟩ (.node 9579 ⟨3,[(1,3),(1,3)],2,3,4,5,3,[(2,1),(1,1),(2,3)]⟩ (.node 9467 ⟨3,[(1,1),(1,3)],2,3,4,4,3,[(1,3),(2,3),(1,3)]⟩ (.node 3421 ⟨1,[(2,1),(2,1)],4,3,4,7,1,[(1,3),(5,3),(1,1)]⟩ .leaf .leaf) (.node 9577 ⟨3,[(1,3),(1,1)],2,3,2,4,3,[(4,1)]⟩ .leaf .leaf)) (.node 9801 ⟨3,[(2,3),(1,1)],3,3,4,5,3,[(1,1),(2,1),(2,1)]⟩ (.node 9583 ⟨3,[(1,3),(2,3)],3,3,4,6,3,[(2,3),(3,1),(1,3)]⟩ .leaf .leaf) .leaf)) (.node 178921 ⟨1,[(1,1),(1,3),(1,1)],3,4,4,5,1,[(3,1),(1,1),(1,1)]⟩ (.node 178811 ⟨1,[(1,1),(1,1),(1,3)],3,4,4,5,1,[(2,3),(1,1),(2,3)]⟩ (.node 178809 ⟨1,[(1,1),(1,1),(1,1)],3,4,4,6,1,[(2,3),(2,3),(2,1)]⟩ .leaf .leaf) .leaf) (.node 178925 ⟨1,[(1,1),(1,3),(2,1)],4,4,4,7,1,[(5,3),(1,3),(1,1)]⟩ (.node 178923 ⟨1,[(1,1),(1,3),(1,3)],3,4,4,6,1,[(3,3),(2,1),(1,3)]⟩ .leaf .leaf) .leaf)))) (.node 536315 ⟨3,[(1,3),(1,1),(1,3)],3,4,4,5,3,[(3,3),(1,3),(1,3)]⟩ (.node 191581 ⟨1,[(2,1),(2,1),(2,1)],6,4,4,9,1,[(1,3),(7,3),(1,1)]⟩ (.node 185193 ⟨1,[(1,3),(1,3),(1,1)],3,4,4,5,1,[(1,1),(1,1),(3,1)]⟩ (.node 179037 ⟨1,[(1,1),(2,1),(2,1)],5,4,4,8,1,[(2,1),(5,3),(1,1)]⟩ (.node 179035 ⟨1,[(1,1),(2,1),(1,3)],4,4,4,6,1,[(2,1),(2,3),(2,3)]⟩ .leaf .leaf) (.node 185083 ⟨1,[(1,3),(1,1),(1,3)],3,4,4,5,1,[(1,1),(3,3),(1,3)]⟩ .leaf .leaf)) (.node 191579 ⟨1,[(2,1),(2,1),(1,3)],5,4,4,7,1,[(1,3),(4,3),(2,3)]⟩ (.node 191355 ⟨1,[(2,1),(1,1),(1,3)],4,4,4,6,1,[(1,3),(2,1),(3,3)]⟩ .leaf .leaf) .leaf)) (.node 530043 ⟨3,[(1,1),(1,1),(1,3)],3,4,4,5,3,[(1,3),(1,3),(3,3)]⟩ (.node 210281 ⟨1,[(3,3),(1,3),(1,1)],5,4,4,7,1,[(1,3),(1,3),(5,1)]⟩ (.node 197737 ⟨1,[(2,3),(1,3),(1,1)],4,4,4,6,1,[(1,3),(1,1),(4,1)]⟩ .leaf .leaf) .leaf) (.node 536313 ⟨3,[(1,3),(1,1),(1,1)],3,4,4,6,3,[(3,1),(2,3),(1,1)]⟩ (.node 530153 ⟨3,[(1,1),(1,3),(1,1)],3,4,4,5,3,[(1,3),(3,1),(1,1)]⟩ .leaf .leaf) .leaf))) (.node 536655 ⟨3,[(1,3),(2,3),(2,3)],5,4,4,8,3,[(2,3),(5,1),(1,3)]⟩ (.node 536425 ⟨3,[(1,3),(1,3),(1,1)],3,4,4,5,3,[(2,1),(1,3),(2,1)]⟩ (.node 536319 ⟨3,[(1,3),(1,1),(2,3)],4,4,4,7,3,[(5,1),(1,1),(1,3)]⟩ (.node 536317 ⟨3,[(1,3),(1,1),(2,1)],4,4,4,7,3,[(4,3),(2,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 536649 ⟨3,[(1,3),(2,3),(1,1)],4,4,4,6,3,[(2,3),(2,1),(2,1)]⟩ (.node 536427 ⟨3,[(1,3),(1,3),(1,3)],3,4,4,6,3,[(2,1),(2,1),(2,3)]⟩ .leaf .leaf) .leaf)) (.node 549193 ⟨3,[(2,3),(2,3),(1,1)],5,4,4,7,3,[(1,1),(4,1),(2,1)]⟩ (.node 548969 ⟨3,[(2,3),(1,3),(1,1)],4,4,4,6,3,[(1,1),(2,3),(3,1)]⟩ (.node 542587 ⟨3,[(2,1),(1,1),(1,3)],4,4,4,6,3,[(1,1),(1,3),(4,3)]⟩ .leaf .leaf) .leaf) (.node 555131 ⟨3,[(3,1),(1,1),(1,3)],5,4,4,7,3,[(1,1),(1,1),(5,3)]⟩ (.node 549199 ⟨3,[(2,3),(2,3),(2,3)],6,4,4,9,3,[(1,1),(7,1),(1,3)]⟩ .leaf .leaf) .leaf)))))
private def btW5UpTop4 : TUpBst := (.node 178927 ⟨1,[(1,1),(1,3),(2,3)],4,4,4,7,1,[(4,1),(2,1),(1,3)]⟩ (.node 9467 ⟨3,[(1,1),(1,3)],2,3,4,4,3,[(1,3),(2,3),(1,3)]⟩ (.node 175 ⟨3,[(2,3)],2,2,4,5,3,[(1,1),(3,1),(1,3)]⟩ (.node 59 ⟨1,[(1,3)],1,2,4,3,1,[(1,1),(1,3),(1,3)]⟩ (.node 3 ⟨3,[],0,1,4,3,3,[(1,1),(1,1),(1,3)]⟩ .leaf .leaf) (.node 171 ⟨3,[(1,3)],1,2,4,4,3,[(2,3),(1,1),(1,3)]⟩ .leaf .leaf)) (.node 3419 ⟨1,[(2,1),(1,3)],3,3,4,5,1,[(1,3),(2,3),(2,3)]⟩ (.node 3195 ⟨1,[(1,1),(1,3)],2,3,2,4,1,[(4,3)]⟩ .leaf .leaf) .leaf)) (.node 9807 ⟨3,[(2,3),(2,3)],4,3,4,7,3,[(1,1),(5,1),(1,3)]⟩ (.node 9583 ⟨3,[(1,3),(2,3)],3,3,4,6,3,[(2,3),(3,1),(1,3)]⟩ (.node 9579 ⟨3,[(1,3),(1,3)],2,3,4,5,3,[(2,1),(1,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 178923 ⟨1,[(1,1),(1,3),(1,3)],3,4,4,6,1,[(3,3),(2,1),(1,3)]⟩ (.node 178811 ⟨1,[(1,1),(1,1),(1,3)],3,4,4,5,1,[(2,3),(1,1),(2,3)]⟩ .leaf .leaf) .leaf))) (.node 536319 ⟨3,[(1,3),(1,1),(2,3)],4,4,4,7,3,[(5,1),(1,1),(1,3)]⟩ (.node 191579 ⟨1,[(2,1),(2,1),(1,3)],5,4,4,7,1,[(1,3),(4,3),(2,3)]⟩ (.node 185083 ⟨1,[(1,3),(1,1),(1,3)],3,4,4,5,1,[(1,1),(3,3),(1,3)]⟩ (.node 179035 ⟨1,[(1,1),(2,1),(1,3)],4,4,4,6,1,[(2,1),(2,3),(2,3)]⟩ .leaf .leaf) (.node 191355 ⟨1,[(2,1),(1,1),(1,3)],4,4,4,6,1,[(1,3),(2,1),(3,3)]⟩ .leaf .leaf)) (.node 536315 ⟨3,[(1,3),(1,1),(1,3)],3,4,4,5,3,[(3,3),(1,3),(1,3)]⟩ (.node 530043 ⟨3,[(1,1),(1,1),(1,3)],3,4,4,5,3,[(1,3),(1,3),(3,3)]⟩ .leaf .leaf) .leaf)) (.node 542587 ⟨3,[(2,1),(1,1),(1,3)],4,4,4,6,3,[(1,1),(1,3),(4,3)]⟩ (.node 536655 ⟨3,[(1,3),(2,3),(2,3)],5,4,4,8,3,[(2,3),(5,1),(1,3)]⟩ (.node 536427 ⟨3,[(1,3),(1,3),(1,3)],3,4,4,6,3,[(2,1),(2,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 555131 ⟨3,[(3,1),(1,1),(1,3)],5,4,4,7,3,[(1,1),(1,1),(5,3)]⟩ (.node 549199 ⟨3,[(2,3),(2,3),(2,3)],6,4,4,9,3,[(1,1),(7,1),(1,3)]⟩ .leaf .leaf) .leaf))))
private def btW5UpReg5 : TUpBst := (.node 178815 ⟨1,[(1,1),(1,1),(2,3)],4,4,4,7,3,[(1,1),(1,1),(5,3)]⟩ (.node 3307 ⟨1,[(1,3),(1,3)],2,3,4,5,3,[(3,3),(1,3),(1,3)]⟩ (.node 169 ⟨3,[(1,1)],1,2,4,4,1,[(2,1),(1,3),(1,1)]⟩ (.node 59 ⟨1,[(1,3)],1,2,4,4,3,[(2,3),(1,1),(1,3)]⟩ (.node 3 ⟨3,[],0,1,4,3,1,[(1,1),(1,3),(1,3)]⟩ (.node 1 ⟨1,[],0,1,4,3,3,[(1,3),(1,1),(1,1)]⟩ .leaf .leaf) .leaf) (.node 63 ⟨1,[(2,3)],2,2,4,5,3,[(1,3),(1,3),(3,3)]⟩ (.node 61 ⟨1,[(2,1)],2,2,4,5,3,[(1,3),(3,1),(1,1)]⟩ .leaf .leaf) .leaf)) (.node 3195 ⟨1,[(1,1),(1,3)],2,3,4,5,3,[(1,1),(3,1),(1,3)]⟩ (.node 175 ⟨3,[(2,3)],2,2,4,5,1,[(1,1),(3,3),(1,3)]⟩ (.node 173 ⟨3,[(2,1)],2,2,4,5,1,[(1,1),(1,1),(3,1)]⟩ .leaf .leaf) .leaf) (.node 3305 ⟨1,[(1,3),(1,1)],2,3,4,5,3,[(2,1),(1,3),(2,1)]⟩ (.node 3199 ⟨1,[(1,1),(2,3)],3,3,4,6,3,[(1,1),(1,3),(4,3)]⟩ .leaf .leaf) .leaf))) (.node 9471 ⟨3,[(1,1),(2,3)],3,3,4,6,1,[(2,1),(2,3),(2,3)]⟩ (.node 3423 ⟨1,[(2,1),(2,3)],4,3,4,7,3,[(1,3),(3,3),(3,3)]⟩ (.node 3421 ⟨1,[(2,1),(2,1)],4,3,4,7,3,[(1,3),(5,1),(1,1)]⟩ (.node 3309 ⟨1,[(1,3),(2,1)],3,3,4,6,3,[(2,3),(2,1),(2,1)]⟩ .leaf .leaf) .leaf) (.node 9467 ⟨3,[(1,1),(1,3)],2,3,4,5,1,[(2,3),(1,1),(2,3)]⟩ (.node 9465 ⟨3,[(1,1),(1,1)],2,3,4,5,1,[(3,1),(1,1),(1,1)]⟩ .leaf .leaf) .leaf)) (.node 9805 ⟨3,[(2,3),(2,1)],4,3,4,7,1,[(1,1),(3,1),(3,1)]⟩ (.node 9581 ⟨3,[(1,3),(2,1)],3,3,4,6,1,[(1,3),(1,1),(4,1)]⟩ (.node 9577 ⟨3,[(1,3),(1,1)],2,3,4,5,1,[(1,3),(3,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 9807 ⟨3,[(2,3),(2,3)],4,3,4,7,1,[(1,1),(5,3),(1,3)]⟩ .leaf .leaf)))) (.node 530041 ⟨3,[(1,1),(1,1),(1,1)],3,4,4,7,1,[(5,3),(1,3),(1,1)]⟩ (.node 185197 ⟨1,[(1,3),(1,3),(2,1)],4,4,4,7,3,[(3,3),(1,1),(3,1)]⟩ (.node 185083 ⟨1,[(1,3),(1,1),(1,3)],3,4,4,6,3,[(2,1),(2,1),(2,3)]⟩ (.node 178925 ⟨1,[(1,1),(1,3),(2,1)],4,4,4,7,3,[(1,1),(4,1),(2,1)]⟩ (.node 178921 ⟨1,[(1,1),(1,3),(1,1)],3,4,4,6,3,[(1,1),(2,3),(3,1)]⟩ .leaf .leaf) .leaf) (.node 185195 ⟨1,[(1,3),(1,3),(1,3)],3,4,4,7,3,[(5,1),(1,1),(1,3)]⟩ (.node 185193 ⟨1,[(1,3),(1,3),(1,1)],3,4,4,6,3,[(3,1),(2,3),(1,1)]⟩ .leaf .leaf) .leaf)) (.node 191581 ⟨1,[(2,1),(2,1),(2,1)],6,4,4,9,3,[(1,3),(7,1),(1,1)]⟩ (.node 191359 ⟨1,[(2,1),(1,1),(2,3)],5,4,4,8,3,[(1,3),(2,3),(5,3)]⟩ (.node 185199 ⟨1,[(1,3),(1,3),(2,3)],4,4,4,7,3,[(3,3),(3,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 191583 ⟨1,[(2,1),(2,1),(2,3)],6,4,4,9,3,[(1,3),(5,3),(3,3)]⟩ .leaf .leaf))) (.node 536319 ⟨3,[(1,3),(1,1),(2,3)],4,4,4,7,1,[(1,3),(4,3),(2,3)]⟩ (.node 530047 ⟨3,[(1,1),(1,1),(2,3)],4,4,4,7,1,[(3,1),(1,3),(3,3)]⟩ (.node 530045 ⟨3,[(1,1),(1,1),(2,1)],4,4,4,7,1,[(3,1),(3,1),(1,1)]⟩ (.node 530043 ⟨3,[(1,1),(1,1),(1,3)],3,4,4,6,1,[(3,3),(2,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 536315 ⟨3,[(1,3),(1,1),(1,3)],3,4,4,6,1,[(1,3),(2,1),(3,3)]⟩ (.node 530153 ⟨3,[(1,1),(1,3),(1,1)],3,4,4,6,1,[(2,3),(2,3),(2,1)]⟩ .leaf .leaf) .leaf)) (.node 549197 ⟨3,[(2,3),(2,3),(2,1)],6,4,4,9,1,[(1,1),(5,1),(3,1)]⟩ (.node 548973 ⟨3,[(2,3),(1,3),(2,1)],5,4,4,8,1,[(1,1),(2,1),(5,1)]⟩ (.node 536429 ⟨3,[(1,3),(1,3),(2,1)],4,4,4,7,1,[(1,3),(1,3),(5,1)]⟩ .leaf .leaf) .leaf) (.node 549199 ⟨3,[(2,3),(2,3),(2,3)],6,4,4,9,1,[(1,1),(7,3),(1,3)]⟩ .leaf .leaf)))))
private def btW5UpTop5 : TUpBst := (.node 178815 ⟨1,[(1,1),(1,1),(2,3)],4,4,4,7,3,[(1,1),(1,1),(5,3)]⟩ (.node 3199 ⟨1,[(1,1),(2,3)],3,3,4,6,3,[(1,1),(1,3),(4,3)]⟩ (.node 63 ⟨1,[(2,3)],2,2,4,5,3,[(1,3),(1,3),(3,3)]⟩ (.node 59 ⟨1,[(1,3)],1,2,4,4,3,[(2,3),(1,1),(1,3)]⟩ (.node 3 ⟨3,[],0,1,4,3,1,[(1,1),(1,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 3195 ⟨1,[(1,1),(1,3)],2,3,4,5,3,[(1,1),(3,1),(1,3)]⟩ (.node 175 ⟨3,[(2,3)],2,2,4,5,1,[(1,1),(3,3),(1,3)]⟩ .leaf .leaf) .leaf)) (.node 9467 ⟨3,[(1,1),(1,3)],2,3,4,5,1,[(2,3),(1,1),(2,3)]⟩ (.node 3423 ⟨1,[(2,1),(2,3)],4,3,4,7,3,[(1,3),(3,3),(3,3)]⟩ (.node 3307 ⟨1,[(1,3),(1,3)],2,3,4,5,3,[(3,3),(1,3),(1,3)]⟩ .leaf .leaf) .leaf) (.node 9807 ⟨3,[(2,3),(2,3)],4,3,4,7,1,[(1,1),(5,3),(1,3)]⟩ (.node 9471 ⟨3,[(1,1),(2,3)],3,3,4,6,1,[(2,1),(2,3),(2,3)]⟩ .leaf .leaf) .leaf))) (.node 530043 ⟨3,[(1,1),(1,1),(1,3)],3,4,4,6,1,[(3,3),(2,1),(1,3)]⟩ (.node 185199 ⟨1,[(1,3),(1,3),(2,3)],4,4,4,7,3,[(3,3),(3,3),(1,3)]⟩ (.node 185195 ⟨1,[(1,3),(1,3),(1,3)],3,4,4,7,3,[(5,1),(1,1),(1,3)]⟩ (.node 185083 ⟨1,[(1,3),(1,1),(1,3)],3,4,4,6,3,[(2,1),(2,1),(2,3)]⟩ .leaf .leaf) .leaf) (.node 191583 ⟨1,[(2,1),(2,1),(2,3)],6,4,4,9,3,[(1,3),(5,3),(3,3)]⟩ (.node 191359 ⟨1,[(2,1),(1,1),(2,3)],5,4,4,8,3,[(1,3),(2,3),(5,3)]⟩ .leaf .leaf) .leaf)) (.node 536319 ⟨3,[(1,3),(1,1),(2,3)],4,4,4,7,1,[(1,3),(4,3),(2,3)]⟩ (.node 536315 ⟨3,[(1,3),(1,1),(1,3)],3,4,4,6,1,[(1,3),(2,1),(3,3)]⟩ (.node 530047 ⟨3,[(1,1),(1,1),(2,3)],4,4,4,7,1,[(3,1),(1,3),(3,3)]⟩ .leaf .leaf) .leaf) (.node 549199 ⟨3,[(2,3),(2,3),(2,3)],6,4,4,9,1,[(1,1),(7,3),(1,3)]⟩ .leaf .leaf))))
private def btW5UpReg6 : TUpBst := (.node 9691 ⟨3,[(2,1),(1,3)],3,3,4,7,3,[(5,1),(1,1),(1,3)]⟩ (.node 3195 ⟨1,[(1,1),(1,3)],2,3,4,5,1,[(1,1),(3,3),(1,3)]⟩ (.node 63 ⟨1,[(2,3)],2,2,4,6,1,[(3,3),(2,1),(1,3)]⟩ (.node 57 ⟨1,[(1,1)],1,2,4,5,1,[(1,1),(1,1),(3,1)]⟩ (.node 3 ⟨3,[],0,1,4,4,3,[(2,3),(1,1),(1,3)]⟩ (.node 1 ⟨1,[],0,1,4,4,1,[(2,1),(1,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 61 ⟨1,[(2,1)],2,2,4,6,1,[(2,3),(2,3),(2,1)]⟩ .leaf .leaf)) (.node 173 ⟨3,[(2,1)],2,2,4,6,3,[(3,1),(2,3),(1,1)]⟩ (.node 171 ⟨3,[(1,3)],1,2,4,5,3,[(1,3),(1,3),(3,3)]⟩ .leaf .leaf) (.node 175 ⟨3,[(2,3)],2,2,4,6,3,[(2,1),(2,1),(2,3)]⟩ .leaf .leaf))) (.node 3531 ⟨1,[(2,3),(1,3)],3,3,4,7,1,[(3,1),(1,3),(3,3)]⟩ (.node 3421 ⟨1,[(2,1),(2,1)],4,3,4,8,1,[(2,3),(4,3),(2,1)]⟩ (.node 3307 ⟨1,[(1,3),(1,3)],2,3,4,6,1,[(1,3),(2,1),(3,3)]⟩ .leaf .leaf) (.node 3529 ⟨1,[(2,3),(1,1)],3,3,4,7,1,[(5,3),(1,3),(1,1)]⟩ .leaf .leaf)) (.node 9577 ⟨3,[(1,3),(1,1)],2,3,4,5,3,[(1,3),(3,1),(1,1)]⟩ (.node 9465 ⟨3,[(1,1),(1,1)],2,3,4,6,3,[(1,1),(2,3),(3,1)]⟩ .leaf .leaf) (.node 9689 ⟨3,[(2,1),(1,1)],3,3,4,7,3,[(3,3),(1,1),(3,1)]⟩ .leaf .leaf)))) (.node 204011 ⟨1,[(3,1),(1,3),(1,3)],5,4,4,9,1,[(2,1),(4,1),(3,3)]⟩ (.node 191581 ⟨1,[(2,1),(2,1),(2,1)],6,4,4,10,1,[(2,3),(6,3),(2,1)]⟩ (.node 185081 ⟨1,[(1,3),(1,1),(1,1)],3,4,4,7,1,[(1,3),(1,3),(5,1)]⟩ (.node 9807 ⟨3,[(2,3),(2,3)],4,3,4,8,3,[(2,1),(4,1),(2,3)]⟩ .leaf .leaf) (.node 185195 ⟨1,[(1,3),(1,3),(1,3)],3,4,4,7,1,[(1,3),(4,3),(2,3)]⟩ .leaf .leaf)) (.node 197629 ⟨1,[(2,3),(1,1),(2,1)],5,4,4,9,1,[(6,3),(1,3),(2,1)]⟩ (.node 197625 ⟨1,[(2,3),(1,1),(1,1)],4,4,4,8,1,[(4,1),(1,3),(3,1)]⟩ .leaf .leaf) (.node 197737 ⟨1,[(2,3),(1,3),(1,1)],4,4,4,7,1,[(3,1),(3,1),(1,1)]⟩ .leaf .leaf))) (.node 542699 ⟨3,[(2,1),(1,3),(1,3)],4,4,4,8,3,[(4,3),(1,1),(3,3)]⟩ (.node 530155 ⟨3,[(1,1),(1,3),(1,3)],3,4,4,7,3,[(1,1),(1,1),(5,3)]⟩ (.node 530041 ⟨3,[(1,1),(1,1),(1,1)],3,4,4,7,3,[(1,1),(4,1),(2,1)]⟩ .leaf .leaf) (.node 542587 ⟨3,[(2,1),(1,1),(1,3)],4,4,4,7,3,[(3,3),(3,3),(1,3)]⟩ .leaf .leaf)) (.node 549199 ⟨3,[(2,3),(2,3),(2,3)],6,4,4,10,3,[(2,1),(6,1),(2,3)]⟩ (.node 542703 ⟨3,[(2,1),(1,3),(2,3)],5,4,4,9,3,[(6,1),(1,1),(2,3)]⟩ .leaf .leaf) (.node 561401 ⟨3,[(3,3),(1,1),(1,1)],5,4,4,9,3,[(2,3),(4,3),(3,1)]⟩ .leaf .leaf)))))
private def btW5UpTop6 : TUpBst := (.node 9807 ⟨3,[(2,3),(2,3)],4,3,4,8,3,[(2,1),(4,1),(2,3)]⟩ (.node 3195 ⟨1,[(1,1),(1,3)],2,3,4,5,1,[(1,1),(3,3),(1,3)]⟩ (.node 171 ⟨3,[(1,3)],1,2,4,5,3,[(1,3),(1,3),(3,3)]⟩ (.node 63 ⟨1,[(2,3)],2,2,4,6,1,[(3,3),(2,1),(1,3)]⟩ (.node 3 ⟨3,[],0,1,4,4,3,[(2,3),(1,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 175 ⟨3,[(2,3)],2,2,4,6,3,[(2,1),(2,1),(2,3)]⟩ .leaf .leaf)) (.node 3531 ⟨1,[(2,3),(1,3)],3,3,4,7,1,[(3,1),(1,3),(3,3)]⟩ (.node 3307 ⟨1,[(1,3),(1,3)],2,3,4,6,1,[(1,3),(2,1),(3,3)]⟩ .leaf .leaf) (.node 9691 ⟨3,[(2,1),(1,3)],3,3,4,7,3,[(5,1),(1,1),(1,3)]⟩ .leaf .leaf))) (.node 542587 ⟨3,[(2,1),(1,1),(1,3)],4,4,4,7,3,[(3,3),(3,3),(1,3)]⟩ (.node 204011 ⟨1,[(3,1),(1,3),(1,3)],5,4,4,9,1,[(2,1),(4,1),(3,3)]⟩ (.node 185195 ⟨1,[(1,3),(1,3),(1,3)],3,4,4,7,1,[(1,3),(4,3),(2,3)]⟩ .leaf .leaf) (.node 530155 ⟨3,[(1,1),(1,3),(1,3)],3,4,4,7,3,[(1,1),(1,1),(5,3)]⟩ .leaf .leaf)) (.node 542703 ⟨3,[(2,1),(1,3),(2,3)],5,4,4,9,3,[(6,1),(1,1),(2,3)]⟩ (.node 542699 ⟨3,[(2,1),(1,3),(1,3)],4,4,4,8,3,[(4,3),(1,1),(3,3)]⟩ .leaf .leaf) (.node 549199 ⟨3,[(2,3),(2,3),(2,3)],6,4,4,10,3,[(2,1),(6,1),(2,3)]⟩ .leaf .leaf))))
private def btW5UpReg7 : TUpBst := (.node 9577 ⟨3,[(1,3),(1,1)],2,3,4,6,1,[(2,3),(2,3),(2,1)]⟩ (.node 3195 ⟨1,[(1,1),(1,3)],2,3,4,6,3,[(2,1),(2,1),(2,3)]⟩ (.node 169 ⟨3,[(1,1)],1,2,4,5,1,[(1,1),(1,1),(3,1)]⟩ (.node 59 ⟨1,[(1,3)],1,2,4,5,3,[(1,3),(1,3),(3,3)]⟩ (.node 57 ⟨1,[(1,1)],1,2,4,6,3,[(3,1),(2,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 171 ⟨3,[(1,3)],1,2,4,6,1,[(3,3),(2,1),(1,3)]⟩ .leaf .leaf)) (.node 3419 ⟨1,[(2,1),(1,3)],3,3,4,7,3,[(1,1),(1,1),(5,3)]⟩ (.node 3199 ⟨1,[(1,1),(2,3)],3,3,4,7,3,[(3,3),(3,3),(1,3)]⟩ .leaf .leaf) (.node 3529 ⟨1,[(2,3),(1,1)],3,3,4,7,3,[(1,1),(4,1),(2,1)]⟩ .leaf .leaf))) (.node 179035 ⟨1,[(1,1),(2,1),(1,3)],4,4,4,8,3,[(4,3),(1,1),(3,3)]⟩ (.node 9691 ⟨3,[(2,1),(1,3)],3,3,4,7,1,[(1,3),(4,3),(2,3)]⟩ (.node 9581 ⟨3,[(1,3),(2,1)],3,3,4,7,1,[(3,1),(3,1),(1,1)]⟩ .leaf .leaf) (.node 9801 ⟨3,[(2,3),(1,1)],3,3,4,7,1,[(1,3),(1,3),(5,1)]⟩ .leaf .leaf)) (.node 536649 ⟨3,[(1,3),(2,3),(1,1)],4,4,4,8,1,[(4,1),(1,3),(3,1)]⟩ (.node 197961 ⟨1,[(2,3),(2,3),(1,1)],5,4,4,9,3,[(1,1),(2,1),(6,1)]⟩ .leaf .leaf) (.node 542811 ⟨3,[(2,1),(2,1),(1,3)],5,4,4,9,1,[(1,3),(2,3),(6,3)]⟩ .leaf .leaf))))
private def btW5UpTop7 : TUpBst := (.node 3419 ⟨1,[(2,1),(1,3)],3,3,4,7,3,[(1,1),(1,1),(5,3)]⟩ (.node 3195 ⟨1,[(1,1),(1,3)],2,3,4,6,3,[(2,1),(2,1),(2,3)]⟩ (.node 171 ⟨3,[(1,3)],1,2,4,6,1,[(3,3),(2,1),(1,3)]⟩ (.node 59 ⟨1,[(1,3)],1,2,4,5,3,[(1,3),(1,3),(3,3)]⟩ .leaf .leaf) .leaf) (.node 3199 ⟨1,[(1,1),(2,3)],3,3,4,7,3,[(3,3),(3,3),(1,3)]⟩ .leaf .leaf)) (.node 179035 ⟨1,[(1,1),(2,1),(1,3)],4,4,4,8,3,[(4,3),(1,1),(3,3)]⟩ (.node 9691 ⟨3,[(2,1),(1,3)],3,3,4,7,1,[(1,3),(4,3),(2,3)]⟩ .leaf .leaf) (.node 542811 ⟨3,[(2,1),(2,1),(1,3)],5,4,4,9,1,[(1,3),(2,3),(6,3)]⟩ .leaf .leaf)))
private def btW5UpReg8 : TUpBst := (.node 9471 ⟨3,[(1,1),(2,3)],3,3,4,8,3,[(4,3),(1,1),(3,3)]⟩ (.node 169 ⟨3,[(1,1)],1,2,4,6,3,[(3,1),(2,3),(1,1)]⟩ (.node 3 ⟨3,[],0,1,4,5,3,[(1,3),(1,3),(3,3)]⟩ (.node 1 ⟨1,[],0,1,4,5,1,[(1,1),(1,1),(3,1)]⟩ .leaf .leaf) (.node 59 ⟨1,[(1,3)],1,2,4,6,1,[(3,3),(2,1),(1,3)]⟩ .leaf .leaf)) (.node 3309 ⟨1,[(1,3),(2,1)],3,3,4,8,1,[(4,1),(1,3),(3,1)]⟩ (.node 3203 ⟨1,[(1,1),(3,3)],4,3,4,9,1,[(1,3),(2,3),(6,3)]⟩ .leaf .leaf) .leaf)) (.node 191363 ⟨1,[(2,1),(1,1),(3,3)],6,4,4,11,1,[(1,1),(1,3),(9,3)]⟩ (.node 185087 ⟨1,[(1,3),(1,1),(2,3)],4,4,4,9,1,[(2,1),(4,1),(3,3)]⟩ (.node 9585 ⟨3,[(1,3),(3,1)],4,3,4,9,3,[(1,1),(2,1),(6,1)]⟩ .leaf .leaf) .leaf) (.node 548977 ⟨3,[(2,3),(1,3),(3,1)],6,4,4,11,3,[(1,3),(1,1),(9,1)]⟩ (.node 530157 ⟨3,[(1,1),(1,3),(2,1)],4,4,4,9,3,[(2,3),(4,3),(3,1)]⟩ .leaf .leaf) .leaf)))
private def btW5UpTop8 : TUpBst := (.node 9471 ⟨3,[(1,1),(2,3)],3,3,4,8,3,[(4,3),(1,1),(3,3)]⟩ (.node 59 ⟨1,[(1,3)],1,2,4,6,1,[(3,3),(2,1),(1,3)]⟩ (.node 3 ⟨3,[],0,1,4,5,3,[(1,3),(1,3),(3,3)]⟩ .leaf .leaf) (.node 3203 ⟨1,[(1,1),(3,3)],4,3,4,9,1,[(1,3),(2,3),(6,3)]⟩ .leaf .leaf)) (.node 191363 ⟨1,[(2,1),(1,1),(3,3)],6,4,4,11,1,[(1,1),(1,3),(9,3)]⟩ (.node 185087 ⟨1,[(1,3),(1,1),(2,3)],4,4,4,9,1,[(2,1),(4,1),(3,3)]⟩ .leaf .leaf) .leaf))
private def btW5UpReg9 : TUpBst := (.node 191363 ⟨1,[(2,1),(1,1),(3,3)],6,4,4,12,3,[(2,3),(9,1),(1,3)]⟩ (.node 3417 ⟨1,[(2,1),(1,1)],3,3,4,9,3,[(2,3),(4,3),(3,1)]⟩ (.node 3 ⟨3,[],0,1,4,6,1,[(3,3),(2,1),(1,3)]⟩ (.node 1 ⟨1,[],0,1,4,6,3,[(3,1),(2,3),(1,1)]⟩ .leaf .leaf) .leaf) (.node 9803 ⟨3,[(2,3),(1,3)],3,3,4,9,1,[(2,1),(4,1),(3,3)]⟩ .leaf .leaf)) (.node 548977 ⟨3,[(2,3),(1,3),(3,1)],6,4,4,12,1,[(2,1),(9,3),(1,1)]⟩ (.node 204121 ⟨1,[(3,1),(2,1),(1,1)],6,4,4,12,3,[(5,1),(4,3),(3,1)]⟩ .leaf .leaf) (.node 561739 ⟨3,[(3,3),(2,3),(1,3)],6,4,4,12,1,[(5,3),(4,1),(3,3)]⟩ .leaf .leaf)))
private def btW5UpTop9 : TUpBst := (.node 191363 ⟨1,[(2,1),(1,1),(3,3)],6,4,4,12,3,[(2,3),(9,1),(1,3)]⟩ (.node 9803 ⟨3,[(2,3),(1,3)],3,3,4,9,1,[(2,1),(4,1),(3,3)]⟩ (.node 3 ⟨3,[],0,1,4,6,1,[(3,3),(2,1),(1,3)]⟩ .leaf .leaf) .leaf) (.node 561739 ⟨3,[(3,3),(2,3),(1,3)],6,4,4,12,1,[(5,3),(4,1),(3,3)]⟩ .leaf .leaf))
private def btW5UpReg11 : TUpBst := (.node 530163 ⟨3,[(1,1),(1,3),(3,3)],5,4,4,12,1,[(5,3),(4,1),(3,3)]⟩ (.node 185089 ⟨1,[(1,3),(1,1),(3,1)],5,4,4,12,3,[(5,1),(4,3),(3,1)]⟩ .leaf .leaf) .leaf)
private def btW5UpTop11 : TUpBst := (.node 530163 ⟨3,[(1,1),(1,3),(3,3)],5,4,4,12,1,[(5,3),(4,1),(3,3)]⟩ .leaf .leaf)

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

private def btW5Ups : ℕ → TUpBst × TUpBst
  | 1 => (btW5UpReg1, btW5UpTop1)
  | 2 => (btW5UpReg2, btW5UpTop2)
  | 3 => (btW5UpReg3, btW5UpTop3)
  | 4 => (btW5UpReg4, btW5UpTop4)
  | 5 => (btW5UpReg5, btW5UpTop5)
  | 6 => (btW5UpReg6, btW5UpTop6)
  | 7 => (btW5UpReg7, btW5UpTop7)
  | 8 => (btW5UpReg8, btW5UpTop8)
  | 9 => (btW5UpReg9, btW5UpTop9)
  | 11 => (btW5UpReg11, btW5UpTop11)
  | _ => (.leaf, .leaf)

private theorem bt5_up_1 : tAllUpOkNat 1 5 14 1 btW5UpReg1 btW5UpTop1 = true := by exact rfl
private theorem bt5_up_2 : tAllUpOkNat 1 5 14 2 btW5UpReg2 btW5UpTop2 = true := by exact rfl
private theorem bt5_up_3 : tAllUpOkNat 1 5 14 3 btW5UpReg3 btW5UpTop3 = true := by exact rfl
private theorem bt5_up_4 : tAllUpOkNat 1 5 14 4 btW5UpReg4 btW5UpTop4 = true := by exact rfl
private theorem bt5_up_5 : tAllUpOkNat 1 5 14 5 btW5UpReg5 btW5UpTop5 = true := by exact rfl
private theorem bt5_up_6 : tAllUpOkNat 1 5 14 6 btW5UpReg6 btW5UpTop6 = true := by exact rfl
private theorem bt5_up_7 : tAllUpOkNat 1 5 14 7 btW5UpReg7 btW5UpTop7 = true := by exact rfl
private theorem bt5_up_8 : tAllUpOkNat 1 5 14 8 btW5UpReg8 btW5UpTop8 = true := by exact rfl
private theorem bt5_up_9 : tAllUpOkNat 1 5 14 9 btW5UpReg9 btW5UpTop9 = true := by exact rfl
private theorem bt5_up_10 : tAllUpOkNat 1 5 14 10 .leaf .leaf = true := by exact rfl
private theorem bt5_up_11 : tAllUpOkNat 1 5 14 11 btW5UpReg11 btW5UpTop11 = true := by exact rfl
private theorem bt5_up_12 : tAllUpOkNat 1 5 14 12 .leaf .leaf = true := by exact rfl
private theorem bt5_up_13 : tAllUpOkNat 1 5 14 13 .leaf .leaf = true := by exact rfl
private theorem bt5_up_14 : tAllUpOkNat 1 5 14 14 .leaf .leaf = true := by exact rfl
private theorem bt5_up_15 : tAllUpOkNat 1 5 14 15 .leaf .leaf = true := by exact rfl
private theorem bt5_up_16 : tAllUpOkNat 1 5 14 16 .leaf .leaf = true := by exact rfl
private theorem bt5_up_17 : tAllUpOkNat 1 5 14 17 .leaf .leaf = true := by exact rfl
private theorem bt5_up_18 : tAllUpOkNat 1 5 14 18 .leaf .leaf = true := by exact rfl
private theorem bt5_up_19 : tAllUpOkNat 1 5 14 19 .leaf .leaf = true := by exact rfl
private theorem bt5_up_20 : tAllUpOkNat 1 5 14 20 .leaf .leaf = true := by exact rfl

private theorem bt5_ups_ok :
    ∀ v, 1 ≤ v → v ≤ 20 → tAllUpOkNat 1 5 14 v (btW5Ups v).1 (btW5Ups v).2 = true := by
  intro v hv1 hvle
  match v with
  | 0 => omega
  | 1 => exact bt5_up_1
  | 2 => exact bt5_up_2
  | 3 => exact bt5_up_3
  | 4 => exact bt5_up_4
  | 5 => exact bt5_up_5
  | 6 => exact bt5_up_6
  | 7 => exact bt5_up_7
  | 8 => exact bt5_up_8
  | 9 => exact bt5_up_9
  | 10 => exact bt5_up_10
  | 11 => exact bt5_up_11
  | 12 => exact bt5_up_12
  | 13 => exact bt5_up_13
  | 14 => exact bt5_up_14
  | 15 => exact bt5_up_15
  | 16 => exact bt5_up_16
  | 17 => exact bt5_up_17
  | 18 => exact bt5_up_18
  | 19 => exact bt5_up_19
  | 20 => exact bt5_up_20
  | _ + 21 => omega

private theorem bt5_max_ok : btW5Tree.maxLe 25 = true := by exact rfl

-- Parallel `v`-outside recursive prefix-pruned slices (sharded for `v = 1, 2` + single `by exact rfl` per `v = 3..20`!)
private theorem bt5_v1_ge2 : checkTnafNodeGe2 1 5 14 1 btW5Tree btW5UpReg1 btW5UpTop1 1 true 1 0 1 = true := by exact rfl
private theorem bt5_v1_g1_neg :
    checkTnafRec 1 5 14 1 btW5Tree btW5UpReg1 btW5UpTop1 4 (keyTStep 1 14 1 1 1) false true 4 1 2 = true := by exact rfl
private theorem bt5_v1_g1_pos_ge2 :
    checkTnafNodeGe2 1 5 14 1 btW5Tree btW5UpReg1 btW5UpTop1 (keyTStep 1 14 1 1 3) false 2 1 2 = true := by exact rfl
private theorem bt5_v1_g1_pos_b0 :
    checkTnafRecBand 1 5 14 1 btW5Tree btW5UpReg1 btW5UpTop1 3 (keyTStep 1 14 1 1 3) false 2 1 2 1 3 = true := by exact rfl
private theorem bt5_v1_g1_pos_b1 :
    checkTnafRecBand 1 5 14 1 btW5Tree btW5UpReg1 btW5UpTop1 3 (keyTStep 1 14 1 1 3) false 2 1 2 4 6 = true := by exact rfl
private theorem bt5_v1_g1_pos_b2 :
    checkTnafRecBand 1 5 14 1 btW5Tree btW5UpReg1 btW5UpTop1 3 (keyTStep 1 14 1 1 3) false 2 1 2 7 9 = true := by exact rfl
private theorem bt5_v1_g1_pos_b3 :
    checkTnafRecBand 1 5 14 1 btW5Tree btW5UpReg1 btW5UpTop1 3 (keyTStep 1 14 1 1 3) false 2 1 2 10 13 = true := by exact rfl
private theorem bt5_v1_g2 : checkTnafRecBand 1 5 14 1 btW5Tree btW5UpReg1 btW5UpTop1 4 1 true 1 0 1 2 2 = true := by exact rfl
private theorem bt5_v1_b1 : checkTnafRecBand 1 5 14 1 btW5Tree btW5UpReg1 btW5UpTop1 4 1 true 1 0 1 3 5 = true := by exact rfl
private theorem bt5_v1_b2 : checkTnafRecBand 1 5 14 1 btW5Tree btW5UpReg1 btW5UpTop1 4 1 true 1 0 1 6 8 = true := by exact rfl
private theorem bt5_v1_g9 : checkTnafRecBand 1 5 14 1 btW5Tree btW5UpReg1 btW5UpTop1 4 1 true 1 0 1 9 9 = true := by exact rfl
private theorem bt5_v1_g10 : checkTnafRecBand 1 5 14 1 btW5Tree btW5UpReg1 btW5UpTop1 4 1 true 1 0 1 10 10 = true := by exact rfl
private theorem bt5_v1_g11 : checkTnafRecBand 1 5 14 1 btW5Tree btW5UpReg1 btW5UpTop1 4 1 true 1 0 1 11 11 = true := by exact rfl
private theorem bt5_v1_b4 : checkTnafRecBand 1 5 14 1 btW5Tree btW5UpReg1 btW5UpTop1 4 1 true 1 0 1 12 13 = true := by exact rfl
private theorem bt5_v2_ge2 : checkTnafNodeGe2 1 5 14 2 btW5Tree btW5UpReg2 btW5UpTop2 3 false 1 0 1 = true := by exact rfl
private theorem bt5_v2_b0 : checkTnafRecBand 1 5 14 2 btW5Tree btW5UpReg2 btW5UpTop2 4 3 false 1 0 1 1 2 = true := by exact rfl
private theorem bt5_v2_b1 : checkTnafRecBand 1 5 14 2 btW5Tree btW5UpReg2 btW5UpTop2 4 3 false 1 0 1 3 5 = true := by exact rfl
private theorem bt5_v2_b2 : checkTnafRecBand 1 5 14 2 btW5Tree btW5UpReg2 btW5UpTop2 4 3 false 1 0 1 6 8 = true := by exact rfl
private theorem bt5_v2_b3 : checkTnafRecBand 1 5 14 2 btW5Tree btW5UpReg2 btW5UpTop2 4 3 false 1 0 1 9 11 = true := by exact rfl
private theorem bt5_v2_b4 : checkTnafRecBand 1 5 14 2 btW5Tree btW5UpReg2 btW5UpTop2 4 3 false 1 0 1 12 13 = true := by exact rfl
private theorem bt5_root_3 : checkTnafRec 1 5 14 3 btW5Tree btW5UpReg3 btW5UpTop3 5 1 false true 1 0 1 = true := by exact rfl
private theorem bt5_root_4 : checkTnafRec 1 5 14 4 btW5Tree btW5UpReg4 btW5UpTop4 5 3 true false 1 0 1 = true := by exact rfl
private theorem bt5_root_5 : checkTnafRec 1 5 14 5 btW5Tree btW5UpReg5 btW5UpTop5 5 1 false true 1 0 1 = true := by exact rfl
private theorem bt5_root_6 : checkTnafRec 1 5 14 6 btW5Tree btW5UpReg6 btW5UpTop6 5 3 true false 1 0 1 = true := by exact rfl
private theorem bt5_root_7 : checkTnafRec 1 5 14 7 btW5Tree btW5UpReg7 btW5UpTop7 5 1 false true 1 0 1 = true := by exact rfl
private theorem bt5_root_8 : checkTnafRec 1 5 14 8 btW5Tree btW5UpReg8 btW5UpTop8 5 3 true false 1 0 1 = true := by exact rfl
private theorem bt5_root_9 : checkTnafRec 1 5 14 9 btW5Tree btW5UpReg9 btW5UpTop9 5 1 false true 1 0 1 = true := by exact rfl
private theorem bt5_root_10 : checkTnafRec 1 5 14 10 btW5Tree .leaf .leaf 5 3 true false 1 0 1 = true := by exact rfl
private theorem bt5_root_11 : checkTnafRec 1 5 14 11 btW5Tree btW5UpReg11 btW5UpTop11 5 1 false true 1 0 1 = true := by exact rfl
private theorem bt5_root_12 : checkTnafRec 1 5 14 12 btW5Tree .leaf .leaf 5 3 true false 1 0 1 = true := by exact rfl
private theorem bt5_root_13 : checkTnafRec 1 5 14 13 btW5Tree .leaf .leaf 5 1 false true 1 0 1 = true := by exact rfl
private theorem bt5_root_14 : checkTnafRec 1 5 14 14 btW5Tree .leaf .leaf 5 3 true false 1 0 1 = true := by exact rfl
private theorem bt5_root_15 : checkTnafRec 1 5 14 15 btW5Tree .leaf .leaf 5 1 false true 1 0 1 = true := by exact rfl
private theorem bt5_root_16 : checkTnafRec 1 5 14 16 btW5Tree .leaf .leaf 5 3 true false 1 0 1 = true := by exact rfl
private theorem bt5_root_17 : checkTnafRec 1 5 14 17 btW5Tree .leaf .leaf 5 1 false true 1 0 1 = true := by exact rfl
private theorem bt5_root_18 : checkTnafRec 1 5 14 18 btW5Tree .leaf .leaf 5 3 true false 1 0 1 = true := by exact rfl
private theorem bt5_root_19 : checkTnafRec 1 5 14 19 btW5Tree .leaf .leaf 5 1 false true 1 0 1 = true := by exact rfl
private theorem bt5_root_20 : checkTnafRec 1 5 14 20 btW5Tree .leaf .leaf 5 3 true false 1 0 1 = true := by exact rfl

private theorem tCheckCop3Dig_one_of {p : ℕ → Bool → ℕ → Bool}
    (hm : p 1 true 1 = true) (hp : p 3 false 1 = true) : tCheckCop3Dig 1 p = true := by
  unfold tCheckCop3Dig
  exact checkRange_of_forall fun k hk1 hk2 => by
    have hk : k = 1 := by omega
    subst hk
    simp only [show (1 % 3 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
    exact ⟨hm, hp⟩

private theorem checkTnafRec_bt5_node_of_bands {v rem curKey mag top wt : ℕ} {lastPos neg : Bool}
    {tree : RankBst} {upReg upTop : TUpBst}
    (hupR : ∃ k e l r, upReg = .node k e l r)
    (hwt : wt + 1 < 5)
    (hokR1 : (!lastPos || neg || decide (mag ≤ 1) || (mag % 2 == 0)) = true)
    (hb1 : bwdNumNat neg mag v / 3 = 1)
    (hge2 : checkTnafNodeGe2 1 5 14 v tree upReg upTop curKey neg mag top wt = true)
    (hb : ∀ g, 1 ≤ g → g ≤ 13 →
      tCheckCop3Dig 1 (fun e dneg dmag =>
        let nxt := snAdd neg mag dneg (dmag * 3 ^ (top + g))
        checkTnafRec 1 5 14 v tree upReg upTop rem (keyTStep 1 14 curKey g e) (!dneg) nxt.1 nxt.2 (top + g) (wt + 1)) = true) :
    checkTnafRec 1 5 14 v tree upReg upTop (rem + 1) curKey lastPos neg mag top wt = true := by
  rcases hupR with ⟨k, e, l, r, rfl⟩
  simp only [checkTnafRec, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [hokR1, ↓reduceIte]
  · simp only [show ¬ 5 ≤ wt by omega, ↓reduceIte]
    have hm3 : (bwdNumNat neg mag v / 3 % 3 == 0) = false := by rw [hb1]; rfl
    have hle : tWeightLeAux (3 ^ 1 / 2) (3 ^ 1) (bwdNumNat neg mag v / 3) (5 - 1) (bwdNumNat neg mag v / 3) = true := by
      rw [hb1]; rfl
    simp only [hm3, hle, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact hge2
  · simp only [show ¬ 5 ≤ wt by omega, show (wt + 1 == 5) = false from beq_false_of_ne (by omega),
      Bool.false_eq_true, ↓reduceIte]
    have hm3 : (bwdNumNat neg mag v / 3 % 3 == 0) = false := by rw [hb1]; rfl
    have hcut : tnafPrefixCutAux 1 (3 ^ 1 / 2) (3 ^ 1) (bwdNumNat neg mag v / 3) 0 5 (bwdNumNat neg mag v / 3) = none := by
      rw [hb1]; rfl
    simp only [hm3, hcut, Bool.false_eq_true, false_and, ↓reduceIte,
      show ¬ (top + 14 ≤ top + 1) by omega,
      show min (14 - 1) (top + 14 - 1 - top) = 13 by omega]
    exact checkRange_of_forall fun g hg1 hg2 => hb g hg1 hg2

private theorem checkTnafRecBand_sound {w W C v : ℕ} {tree : RankBst} {upReg upTop : TUpBst}
    {rem curKey : ℕ} {neg : Bool} {mag top wt gLo gHi g : ℕ}
    (h : checkTnafRecBand w W C v tree upReg upTop rem curKey neg mag top wt gLo gHi = true)
    (hlo : gLo ≤ g) (hhi : g ≤ gHi) :
    tCheckCop3Dig w (fun e dneg dmag =>
      let nxt := snAdd neg mag dneg (dmag * 3 ^ (top + g))
      checkTnafRec w W C v tree upReg upTop rem (keyTStep w C curKey g e) (!dneg) nxt.1 nxt.2 (top + g) (wt + 1)) = true :=
  checkRange_sound h hlo hhi

private theorem btW5UpReg1_isNode : ∃ k e l r, btW5UpReg1 = .node k e l r := ⟨_, _, _, _, rfl⟩
private theorem btW5UpReg2_isNode : ∃ k e l r, btW5UpReg2 = .node k e l r := ⟨_, _, _, _, rfl⟩

private theorem bt5_v1_g1_pos :
    checkTnafRec 1 5 14 1 btW5Tree btW5UpReg1 btW5UpTop1 4 (keyTStep 1 14 1 1 3) true false 2 1 2 = true :=
  checkTnafRec_bt5_node_of_bands btW5UpReg1_isNode (by decide) rfl rfl bt5_v1_g1_pos_ge2 fun g hg1 hg2 => by
    if h0 : g ≤ 3 then exact checkTnafRecBand_sound bt5_v1_g1_pos_b0 (by omega) h0
    else if h1 : g ≤ 6 then exact checkTnafRecBand_sound bt5_v1_g1_pos_b1 (by omega) h1
    else if h2 : g ≤ 9 then exact checkTnafRecBand_sound bt5_v1_g1_pos_b2 (by omega) h2
    else exact checkTnafRecBand_sound bt5_v1_g1_pos_b3 (by omega) (by omega)

private theorem bt5_root_1 : checkTnafRec 1 5 14 1 btW5Tree btW5UpReg1 btW5UpTop1 5 1 false true 1 0 1 = true :=
  checkTnafRec_bt5_node_of_bands btW5UpReg1_isNode (by decide) rfl rfl bt5_v1_ge2 fun g hg1 hg2 => by
    if h1 : g = 1 then
      subst h1
      exact tCheckCop3Dig_one_of bt5_v1_g1_neg bt5_v1_g1_pos
    else if h2 : g = 2 then exact checkTnafRecBand_sound bt5_v1_g2 (by omega) (by omega)
    else if h3 : g ≤ 5 then exact checkTnafRecBand_sound bt5_v1_b1 (by omega) h3
    else if h4 : g ≤ 8 then exact checkTnafRecBand_sound bt5_v1_b2 (by omega) h4
    else if h5 : g = 9 then exact checkTnafRecBand_sound bt5_v1_g9 (by omega) (by omega)
    else if h6 : g = 10 then exact checkTnafRecBand_sound bt5_v1_g10 (by omega) (by omega)
    else if h7 : g = 11 then exact checkTnafRecBand_sound bt5_v1_g11 (by omega) (by omega)
    else exact checkTnafRecBand_sound bt5_v1_b4 (by omega) (by omega)

private theorem bt5_root_2 : checkTnafRec 1 5 14 2 btW5Tree btW5UpReg2 btW5UpTop2 5 3 true false 1 0 1 = true :=
  checkTnafRec_bt5_node_of_bands btW5UpReg2_isNode (by decide) rfl rfl bt5_v2_ge2 fun g hg1 hg2 => by
    if h0 : g ≤ 2 then exact checkTnafRecBand_sound bt5_v2_b0 (by omega) h0
    else if h1 : g ≤ 5 then exact checkTnafRecBand_sound bt5_v2_b1 (by omega) h1
    else if h2 : g ≤ 8 then exact checkTnafRecBand_sound bt5_v2_b2 (by omega) h2
    else if h3 : g ≤ 11 then exact checkTnafRecBand_sound bt5_v2_b3 (by omega) h3
    else exact checkTnafRecBand_sound bt5_v2_b4 (by omega) (by omega)


private theorem bt5_roots_ok :
    ∀ v, 1 ≤ v → v ≤ 20 → ∀ (d₀ : ℤ), tdig 1 d₀ = d₀ → d₀ % 3 ≠ 0 →
      ((2 : ℤ) ^ v * d₀ - 1) % 3 = 0 →
      checkTnafRec 1 5 14 v btW5Tree (btW5Ups v).1 (btW5Ups v).2 5
        (encTDig 1 d₀) (!decide (d₀ < 0)) (decide (d₀ < 0)) d₀.natAbs 0 1 = true := by
  intro v hv1 hvle d₀ hd₀ hd₀cop hdiv
  have hbd := tdig_bounds 1 d₀; rw [hd₀] at hbd
  have hd_pm : d₀ = -1 ∨ d₀ = 1 := by omega
  match v with
  | 0 => omega
  | 1 => have hd : d₀ = -1 := (by omega); subst hd; exact bt5_root_1
  | 2 => have hd : d₀ = 1 := (by omega); subst hd; exact bt5_root_2
  | 3 => have hd : d₀ = -1 := (by omega); subst hd; exact bt5_root_3
  | 4 => have hd : d₀ = 1 := (by omega); subst hd; exact bt5_root_4
  | 5 => have hd : d₀ = -1 := (by omega); subst hd; exact bt5_root_5
  | 6 => have hd : d₀ = 1 := (by omega); subst hd; exact bt5_root_6
  | 7 => have hd : d₀ = -1 := (by omega); subst hd; exact bt5_root_7
  | 8 => have hd : d₀ = 1 := (by omega); subst hd; exact bt5_root_8
  | 9 => have hd : d₀ = -1 := (by omega); subst hd; exact bt5_root_9
  | 10 => have hd : d₀ = 1 := (by omega); subst hd; exact bt5_root_10
  | 11 => have hd : d₀ = -1 := (by omega); subst hd; exact bt5_root_11
  | 12 => have hd : d₀ = 1 := (by omega); subst hd; exact bt5_root_12
  | 13 => have hd : d₀ = -1 := (by omega); subst hd; exact bt5_root_13
  | 14 => have hd : d₀ = 1 := (by omega); subst hd; exact bt5_root_14
  | 15 => have hd : d₀ = -1 := (by omega); subst hd; exact bt5_root_15
  | 16 => have hd : d₀ = 1 := (by omega); subst hd; exact bt5_root_16
  | 17 => have hd : d₀ = -1 := (by omega); subst hd; exact bt5_root_17
  | 18 => have hd : d₀ = 1 := (by omega); subst hd; exact bt5_root_18
  | 19 => have hd : d₀ = -1 := (by omega); subst hd; exact bt5_root_19
  | 20 => have hd : d₀ = 1 := (by omega); subst hd; exact bt5_root_20
  | _ + 21 => omega

/-- **One-Million-Drop (`v ≤ 20`, `2^20 = 1,048,576`) `3`-Coprime Weight-`5` Balanced Ternary Global Escape (`≤ 26` steps, Weight-`7` Upgrade!)**. -/
theorem bt_w5_one_million_cop3_global_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) (h3 : x % 3 ≠ 0) :
    ∃ i ≤ 26,
      syracuseIter i x = 1 ∨
      7 ≤ tnafWeight 1 (syracuseIter i x : ℤ) ∨
      21 ≤ syracuseVal (syracuseIter i x) := by
  obtain ⟨i, hi, hres⟩ := tnaf_bwd_escape_of_step_cop3 (w := 1) (C := 14) (W := 5) (Vmax := 20) (M := 25)
    (by decide) (by decide) bt5_max_ok
    (checkTnafRec_allV_sound (by decide) (by decide) (by decide) (by decide) bt5_ups_ok bt5_roots_ok)
    hodd hgt h3
  refine ⟨i, hi, ?_⟩
  rcases hres with h1 | h6 | hv
  · exact Or.inl h1
  · have hpar := tnafWeight_one_mod_two (syracuseIter i x : ℤ)
    have hio := syracuseIter_odd hodd i
    exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr hv)

/-- **One-Million-Drop (`v ≤ 20`, `2^20 = 1,048,576`) All-Odd Weight-`5` Balanced Ternary Global Escape (`≤ 27` steps, Weight-`7` Upgrade!)**. -/
theorem bt_w5_one_million_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 27,
      syracuseIter i x = 1 ∨
      7 ≤ tnafWeight 1 (syracuseIter i x : ℤ) ∨
      21 ≤ syracuseVal (syracuseIter i x) := by
  obtain ⟨i, hi, hres⟩ := tnaf_bwd_escape_of_step (w := 1) (C := 14) (W := 5) (Vmax := 20) (M := 25)
    (by decide) (by decide) bt5_max_ok
    (checkTnafRec_allV_sound (by decide) (by decide) (by decide) (by decide) bt5_ups_ok bt5_roots_ok)
    hodd hgt
  refine ⟨i, hi, ?_⟩
  rcases hres with h1 | h6 | hv
  · exact Or.inl h1
  · have hpar := tnafWeight_one_mod_two (syracuseIter i x : ℤ)
    have hio := syracuseIter_odd hodd i
    exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr hv)

/-- **One-Million-Drop Weight-`7` Balanced Ternary ALL-`K` Nontrivial Cycle Rigidity (`∀ K ≥ 1`, ZERO Baker/Sieves/PNT!)**:
EVERY nontrivial `3x + 1` cycle MUST either attain **balanced-ternary weight `≥ 7`** (`tnafWeight 1 ≥ 7`)
OR take a `21`-bit drop `syracuseVal ≥ 21` (`2^{v_j} ≥ 2^{21} = 2,097,152`!)! -/
theorem bt_w5_one_million_all_K_weight7_cycle_rigidity {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    (∃ j < K, 7 ≤ tnafWeight 1 (syracuseIter j n₀ : ℤ)) ∨
    (∃ j < K, 21 ≤ syracuseVal (syracuseIter j n₀)) := by
  have hesc : ∀ n, n % 2 = 1 → 1 < n → ∃ i ≤ 27,
      syracuseIter i n = 1 ∨ 6 ≤ tnafWeight 1 (syracuseIter i n : ℤ) ∨ 21 ≤ syracuseVal (syracuseIter i n) := by
    intro n hn1 hn2
    obtain ⟨i, hi, hres⟩ := bt_w5_one_million_global_all_orbit_escape hn1 hn2
    exact ⟨i, hi, by rcases hres with h | h | h; exact Or.inl h; exact Or.inr (Or.inl (by omega)); exact Or.inr (Or.inr h)⟩
  rcases all_K_cycle_of_tnaf_bwd_escape (w := 1) (W := 5) (Vmax := 20) (M := 25) hesc hodd hgt hK hcyc with
    ⟨j, hj, h6⟩ | ⟨j, hj, hv⟩
  · have hpar := tnafWeight_one_mod_two (syracuseIter j n₀ : ℤ)
    have hjo := syracuseIter_odd hodd j
    exact Or.inl ⟨j, hj, by omega⟩
  · exact Or.inr ⟨j, hj, hv⟩

-- === Triple Exact Attained Minimax Witnesses (`2,903` & `185,813` → `26` on `3 ∤ x`, `1,935` → `27` on All Odd `x > 1`!) ===

private def checkBt5Stay (vCap : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (7 ≤ tnafWeightNatAux 1 3 x x)
  | k + 1, x =>
    decide (1 < x) && decide (tnafWeightNatAux 1 3 x x ≤ 5) &&
    decide (syracuseVal x ≤ vCap) && checkBt5Stay vCap k (syracuseStep x)

private theorem checkBt5Stay_sound (vCap : ℕ) :
    ∀ (k x : ℕ), checkBt5Stay vCap k x = true →
      7 ≤ tnafWeight 1 (syracuseIter k x : ℤ) ∧
      ∀ i < k, 1 < syracuseIter i x ∧ tnafWeight 1 (syracuseIter i x : ℤ) ≤ 5 ∧
        syracuseVal (syracuseIter i x) ≤ vCap := by
  intro k; induction k with
  | zero =>
    intro x h
    simp only [checkBt5Stay, decide_eq_true_eq] at h
    have hweq := tnafWeightNatAux_eq 1 x x
    exact ⟨by change 7 ≤ tnafWeightAux 1 x (x : ℤ); rw [← hweq]; exact h, fun i hi => by omega⟩
  | succ k ih =>
    intro x h
    simp only [checkBt5Stay, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := ih (syracuseStep x) h.2
    have hstep_eq : ∀ j, syracuseIter (j + 1) x = syracuseIter j (syracuseStep x) := fun j => by
      rw [syracuseIter_add j 1 x]; rfl
    refine ⟨by rw [hstep_eq k]; exact h1, ?_⟩
    intro i hi
    cases i with
    | zero =>
      have hweq := tnafWeightNatAux_eq 1 x x
      exact ⟨h.1.1.1, by change tnafWeightAux 1 x (x : ℤ) ≤ 5; rw [← hweq]; exact h.1.1.2, h.1.2⟩
    | succ j =>
      rw [hstep_eq j]; exact h2 j (by omega)

private theorem bt5_stay_2903_ok : checkBt5Stay 6 26 2903 = true := by exact rfl
private theorem bt5_stay_185813_ok : checkBt5Stay 7 26 185813 = true := by exact rfl
private theorem bt5_stay_1935_ok : checkBt5Stay 6 27 1935 = true := by exact rfl

/-- **Exact Sharp Minimax Witness 1 (`x = 2,903`, `3 ∤ 2,903`, `26` Steps, `v_j ≤ 6`)**:
`2,903` stays strictly in `{x > 1 : BT ≤ 5 ∧ v_j ≤ 6}` for ALL `26` indices `i = 0..25`, escaping to `445` (`BT = 7`) at `i = 26`! -/
theorem bt5_minimax_witness_2903 :
    2903 % 2 = 1 ∧ 1 < 2903 ∧ 2903 % 3 = 2 ∧
    syracuseIter 26 2903 = 445 ∧ 7 ≤ tnafWeight 1 (syracuseIter 26 2903 : ℤ) ∧
    ∀ i < 26, 1 < syracuseIter i 2903 ∧ tnafWeight 1 (syracuseIter i 2903 : ℤ) ≤ 5 ∧
      syracuseVal (syracuseIter i 2903) ≤ 6 :=
  ⟨by decide, by decide, by decide, by decide, checkBt5Stay_sound 6 26 2903 bt5_stay_2903_ok⟩

/-- **Exact Sharp Minimax Witness 2 (`x = 185,813`, `3 ∤ 185,813`, `26` Steps, `v_j ≤ 7`)**:
`185,813` ALSO stays strictly in `{x > 1 : BT ≤ 5 ∧ v_j ≤ 7}` for ALL `26` indices `i = 0..25`, escaping to `445` (`BT = 7`) at `i = 26`! -/
theorem bt5_minimax_witness_185813 :
    185813 % 2 = 1 ∧ 1 < 185813 ∧ 185813 % 3 = 2 ∧
    syracuseIter 26 185813 = 445 ∧ 7 ≤ tnafWeight 1 (syracuseIter 26 185813 : ℤ) ∧
    ∀ i < 26, 1 < syracuseIter i 185813 ∧ tnafWeight 1 (syracuseIter i 185813 : ℤ) ≤ 5 ∧
      syracuseVal (syracuseIter i 185813) ≤ 7 :=
  ⟨by decide, by decide, by decide, by decide, checkBt5Stay_sound 7 26 185813 bt5_stay_185813_ok⟩

/-- **Exact Sharp Minimax Witness 3 (`x = 1,935 = 3^7 - 3^5 - 3^2`, ONLY BT Weight `3`!, `syracuseStep 1,935 = 2,903`, `27` Steps, `v_j ≤ 6`)**:
`1,935` stays strictly in `{x > 1 : BT ≤ 5 ∧ v_j ≤ 6}` for ALL `27` indices `i = 0..26`, escaping to `445` (`BT = 7`) at `i = 27`! -/
theorem bt5_minimax_witness_1935 :
    1935 % 2 = 1 ∧ 1 < 1935 ∧ 1935 % 3 = 0 ∧ tnafWeight 1 (1935 : ℤ) = 3 ∧ syracuseStep 1935 = 2903 ∧
    syracuseIter 27 1935 = 445 ∧ 7 ≤ tnafWeight 1 (syracuseIter 27 1935 : ℤ) ∧
    ∀ i < 27, 1 < syracuseIter i 1935 ∧ tnafWeight 1 (syracuseIter i 1935 : ℤ) ≤ 5 ∧
      syracuseVal (syracuseIter i 1935) ≤ 6 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, checkBt5Stay_sound 6 27 1935 bt5_stay_1935_ok⟩

/-- **UNIFORM (`∀ V ∈ [6..20]`!) DOUBLE EXACT SHARP MINIMAX ESCAPE TIME THEOREM (`BT W ≤ 5`)**:
1. Over ALL `3`-coprime odd `x > 1`, **`26`** is the EXACT tight minimax escape time for EVERY `6 ≤ V ≤ 20` (attained at BOTH `2,903` and `185,813`)!
2. Over ALL odd `x > 1`, **`27`** is the EXACT tight minimax escape time for EVERY `6 ≤ V ≤ 20` (attained at `1,935 = 3^7 - 3^5 - 3^2`, BT weight `3`!)! -/
theorem bt_w5_one_million_uniform_double_exact_minimax_escape_times {V : ℕ}
    (hVlo : 6 ≤ V) (hVhi : V ≤ 20) :
    ((∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 → ∃ i ≤ 26,
        syracuseIter i x = 1 ∨ 7 ≤ tnafWeight 1 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)) ∧
     (∀ B < 26, ¬ (∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 → ∃ i ≤ B,
        syracuseIter i x = 1 ∨ 7 ≤ tnafWeight 1 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)))) ∧
    ((∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 27,
        syracuseIter i x = 1 ∨ 7 ≤ tnafWeight 1 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)) ∧
     (∀ B < 27, ¬ (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ B,
        syracuseIter i x = 1 ∨ 7 ≤ tnafWeight 1 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)))) := by
  refine ⟨⟨fun x h1 h2 h3 => ?_, ?_⟩, ⟨fun x h1 h2 => ?_, ?_⟩⟩
  · obtain ⟨i, hi, hres⟩ := bt_w5_one_million_cop3_global_escape h1 h2 h3
    exact ⟨i, hi, by rcases hres with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega))⟩
  · intro B hB hall
    obtain ⟨hodd, hgt, h3, _, _, hstay⟩ := bt5_minimax_witness_2903
    obtain ⟨i, hiB, hres⟩ := hall 2903 hodd hgt (by omega)
    obtain ⟨hgt_i, hwt_i, hv_i⟩ := hstay i (by omega)
    rcases hres with h1 | h7w | hv <;> omega
  · obtain ⟨i, hi, hres⟩ := bt_w5_one_million_global_all_orbit_escape h1 h2
    exact ⟨i, hi, by rcases hres with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega))⟩
  · intro B hB hall
    obtain ⟨hodd, hgt, _, _, _, _, _, hstay⟩ := bt5_minimax_witness_1935
    obtain ⟨i, hiB, hres⟩ := hall 1935 hodd hgt
    obtain ⟨hgt_i, hwt_i, hv_i⟩ := hstay i (by omega)
    rcases hres with h1 | h7w | hv <;> omega

end OneMillionWeightFiveBT

/-! ## §5. Mandatory Double Brutal Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone -/

section DoubleFalsificationAndCapstone

/-- `3x - 1` Syracuse odd step `stripTwos (3 * n - 1)`. -/
def syracuseMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)

/-- `3x - 1` `2`-adic valuation `twoVal (3 * n - 1)`. -/
def syracuseMinusVal (n : ℕ) : ℕ := twoVal (3 * n - 1)

/-- **Mandatory Falsification 1 (`3x - 1` Sign-Specificity for Weight-`5` One-Million `BT W ≤ 5`)**:
BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` satisfy `v_j ≤ 2 ≤ 20` AND
`tnafWeight 1 ≤ 5` (with `{17..91}` tightly attaining `tnafWeight 1 41 = tnafWeight 1 61 = 5`!),
confirming our Weight-`5` Balanced Ternary `3x + 1` strict-DAG strictly relies on the `+1` sign! -/
theorem falsification_three_x_minus_one_one_million_bt5_breaks :
    (syracuseMinusStep 5 = 7 ∧ syracuseMinusStep 7 = 5 ∧
      ([5, 7].all fun n => syracuseMinusVal n ≤ 20 && tnafWeight 1 (n : ℤ) ≤ 5) = true) ∧
    (syracuseMinusStep 17 = 25 ∧ syracuseMinusStep 25 = 37 ∧ syracuseMinusStep 37 = 55 ∧
      syracuseMinusStep 55 = 41 ∧ syracuseMinusStep 41 = 61 ∧ syracuseMinusStep 61 = 91 ∧
      syracuseMinusStep 91 = 17 ∧ tnafWeight 1 (41 : ℤ) = 5 ∧ tnafWeight 1 (61 : ℤ) = 5 ∧
      ([17, 25, 37, 55, 41, 61, 91].all fun n => syracuseMinusVal n ≤ 20 && tnafWeight 1 (n : ℤ) ≤ 5) = true) := by
  decide

/-- **Mandatory Falsification 2 (`ℤ_{(2)}` Rational `3x + 1` Integrality Separation)**:
Explicit primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` (`K = 2, D = 7, v ≤ 3 ≤ 20`)
and `283/13 → ... → 283/13` (`K = 5, D = 13, v ≤ 2 ≤ 20`) confirm `ℕ`-integrality is load-bearing! -/
theorem falsification_z2_integrality_separation_wave22 :
    (2 ^ 4 - 3 ^ 2 = 7 ∧ Nat.gcd 5 7 = 1 ∧ ¬ (7 ∣ 5) ∧
      3 * 5 + 7 = 2 ^ 1 * 11 ∧ 3 * 11 + 7 = 2 ^ 3 * 5) ∧
    (2 ^ 8 - 3 ^ 5 = 13 ∧ Nat.gcd 283 13 = 1 ∧ ¬ (13 ∣ 283) ∧
      3 * 283 + 13 = 2 ^ 1 * 431 ∧ 3 * 431 + 13 = 2 ^ 1 * 653 ∧
      3 * 653 + 13 = 2 ^ 2 * 493 ∧ 3 * 493 + 13 = 2 ^ 2 * 373 ∧
      3 * 373 + 13 = 2 ^ 2 * 283) := by
  decide

/-- **Phase 25 Pillar 2 Wave 22 Master Capstone**:
Unconditional One-Million-Drop (`v ≤ 20`, `2^20 = 1,048,576`, ZERO Baker/Sieves/PNT)
Weight-`5` Balanced Ternary (`BT W ≤ 5`) Uniform (`∀ V ∈ [6..20]`!) Double Exact Attained Minimax
Escape Times (`= 26` on `3 ∤ x` at `2,903` & `185,813`, `= 27` on ALL odd `x > 1` at `1,935 = 3^7 - 3^5 - 3^2`)
AND Weight-`7` ALL-`K` Nontrivial Cycle Rigidity (`btWeight ≥ 7 ∨ v_j ≥ 21`)! -/
theorem one_million_weight5_bt_double_exact_minimax_and_weight7_all_K_master :
    (∀ V, 6 ≤ V → V ≤ 20 →
      ((∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 → ∃ i ≤ 26,
          syracuseIter i x = 1 ∨ 7 ≤ tnafWeight 1 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)) ∧
       (∀ B < 26, ¬ (∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 → ∃ i ≤ B,
          syracuseIter i x = 1 ∨ 7 ≤ tnafWeight 1 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)))) ∧
      ((∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 27,
          syracuseIter i x = 1 ∨ 7 ≤ tnafWeight 1 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x)) ∧
       (∀ B < 27, ¬ (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ B,
          syracuseIter i x = 1 ∨ 7 ≤ tnafWeight 1 (syracuseIter i x : ℤ) ∨ V + 1 ≤ syracuseVal (syracuseIter i x))))) ∧
    (∀ K n₀, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∃ j < K, 7 ≤ tnafWeight 1 (syracuseIter j n₀ : ℤ)) ∨ (∃ j < K, 21 ≤ syracuseVal (syracuseIter j n₀))) :=
  ⟨fun _ h1 h2 => bt_w5_one_million_uniform_double_exact_minimax_escape_times h1 h2,
   fun _ _ h1 h2 hK hcyc => bt_w5_one_million_all_K_weight7_cycle_rigidity h1 h2 hK hcyc⟩

end DoubleFalsificationAndCapstone

end OneMillionWeightFiveBTStrictDAG

end
