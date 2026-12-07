module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.ModEq

/-!
# Phase 25 Pillar 2 Wave 19: 256-Bit Cosmic-Drop (`v ≤ 256`, `2^{256} ≈ 1.158 × 10^{77}`) Backward `tNAF_3` (`W ≤ 2`) Exact Attained Minimax Escape Times (`= 19` on `3 ∤ x`, `= 20` on All Odd `x > 1`) & Universal `∀ w ≥ 2` Analytical Fermat-Ternary `Ω(w)` Lower Bound (`∀ K ≥ 1`, ZERO Baker, ZERO Sieves, ZERO PNT)

This standalone pure-theory module exploits our **Universal `t`-NAF Prefix-Weight Cutoff Theorem**
(`tnafPrefixCutAux_sound` — reducing per-`Vmax` verification work from `O(Vmax^2)` to strictly linear
`O(Vmax)`!) together with single-pass `tnafPrefixCutAux` dispatch (skipping `tnafTopNatAux` on `99%+`
of 256-bit `v` values!) and parity pre-filtering (`d₁ % 2 == mag % 2`) to break ALL the way to a
**256-bit cosmic `2`-adic drop ceiling (`v ≤ 256`, `2^{256} ≈ 1.158 × 10^{77}`, `2^{257} > 2.315 × 10^{77}`
— exceeding `10^{77}`!)** on `tNAF_3 W ≤ 2` (`w = 3, C = 167, 3,045` BST nodes, `3,282` ed, `max = 18`):

1. **256-Bit Cosmic-Drop `tNAF_3 W ≤ 2` Global All-Orbit Escape & ALL-`K` Cycle Rigidity (`§4`)**:
   - **Tight `3`-coprime escape (`tnaf3_cosmic256_cop3_global_escape`)**: For EVERY odd `x > 1` with
     `3 ∤ x`, within **`≤ 19`** odd Syracuse steps the orbit hits `1`, attains `tnafWeight 3 ≥ 3`,
     OR takes a 257-bit cosmic drop `syracuseVal ≥ 257` (`2^{v_j} ≥ 2^{257} > 2.315 × 10^{77}`!).
   - **Tight all-odd escape (`tnaf3_cosmic256_global_all_orbit_escape`)**: For EVERY odd `x > 1`
     (including `3 ∣ x`), within **`≤ 20`** odd Syracuse steps the orbit hits `1`, attains
     `tnafWeight 3 ≥ 3`, OR takes `syracuseVal ≥ 257`!
   - **ALL-`K` Nontrivial Cycle Rigidity (`tnaf3_cosmic256_all_K_cycle_rigidity`)**: EVERY nontrivial
     `3x + 1` cycle (`∀ K ≥ 1`, ZERO Baker/Sieves/PNT!) MUST attain either `tnafWeight 3 ≥ 3` OR a
     257-bit drop `syracuseVal ≥ 257` (`2^{v_j} ≥ 2^{257} > 2.315 × 10^{77}`!).
2. **DOUBLE EXACT ATTAINED MINIMAX ESCAPE TIME EQUALITIES (`= 19` at `x = 257` & `= 20` at `x = 171`) (`§4`)**:
   - Concrete `3`-coprime witness `x = 257` stays in `{x > 1 : tNAF_3 ≤ 2 ∧ v ≤ 256}` for ALL `19`
     indices `i = 0..18` (escaping at `i = 19`, `593`), proving **`19`** is the **EXACT** minimax
     escape time over ALL `3`-coprime odd integers `x > 1`!
   - Concrete `3`-divisible witness `x = 171` (`syracuseStep 171 = 257`, `tNAF_3(171) = 2`) stays for
     ALL `20` indices `i = 0..19` (escaping at `i = 20`, `593`), proving **`20`** is the **EXACT**
     minimax escape time over ALL infinitely many odd integers `x > 1`!
3. **Universal `∀ w ≥ 2` Analytical Backward Fermat-Ternary `Ω(w)` Lower Bound (`§5`)**:
   - Proves unconditionally `∀ k a, a % 2 = 1 → ∀ j < k, syracuseIter j (a * 4^k + 1) = (a * 3^j) * 4^(k - j) + 1`
     with `syracuseVal = 2` at every step `j + 1 < k`!
   - Proves unconditionally `∀ w ≥ 2, ∀ J` with `4^(J + 1) ≤ 3^w / 2`, `x = 3^w * 4^(J + 1) + 1` stays
     strictly at `tnafWeight w = 2` (and `v_j = 2`!) for ALL `j ≤ J`, proving the backward `tNAF_w W = 2`
     escape time grows without bound (`Ω(w) → ∞` as `w → ∞`), dual to Wave 18's Mersenne bound!
4. **Mandatory Double Falsification (`3x - 1` `{5, 7}` + `{17..91}` + `ℤ_{(2)}` rational cycles) & Master Capstone (`§6`)**.
-/

@[expose] public section

namespace CosmicBackwardTNAFThreeStrictDAG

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
    let p2 := 2 ^ v
    let bmag := (if neg then p2 * mag + 1 else p2 * mag - 1) / 3
    if bmag % 3 == 0 then true
    else
      let cutOpt := tnafPrefixCutAux w H M bmag 0 2 bmag
      let gHi := match cutOpt with
        | some cut => min C (cut + 1) - 1
        | none => min C (tnafTopNatAux w H M bmag bmag + w + 1) - 1
      checkRangeFast w gHi fun g =>
        let pw := 3 ^ g
        checkRange 1 H fun d₁ =>
          if d₁ % 3 == 0 || d₁ % 2 == mag % 2 then true
          else
            let y := if neg then d₁ * pw - mag else d₁ * pw + mag
            if y ≤ 1 then true
            else
              let x := (p2 * y - 1) / 3
              if x ≤ 1 || x % 3 == 0 then true
              else match tKeyPosCop3 w H M C 2 x with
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
          checkRange 1 (H / p2) fun d₁ =>
            if d₁ % 3 == 0 || d₁ % 2 == mag % 2 then true
            else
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
          have hMidD := checkRange_sound hMidG (g := d₁.toNat) (by omega) hd1_le_div
          simp only [show (d₁.toNat % 3 == 0) = false by simp [hd1_m3],
            show (d₁.toNat % 2 == d₀.natAbs % 2) = false by simp [hd1_par],
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hMidD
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
          have hExd : (if (d₁.toNat % 3 == 0 || d₁.toNat % 2 == d₀.natAbs % 2) = true then true
              else
                let y' := if decide (d₀ < 0) then d₁.toNat * 3 ^ g - d₀.natAbs else d₁.toNat * 3 ^ g + d₀.natAbs
                if y' ≤ 1 then true
                else
                  let x' := (2 ^ v * y' - 1) / 3
                  if (decide (x' ≤ 1) || x' % 3 == 0) = true then true
                  else match tKeyPosCop3 w (3 ^ w / 2) (3 ^ w) C 2 x' with
                    | none => true
                    | some kx => decide (tree.get kx < tree.get (keyTStep w C (encTDig w d₀) g (3 ^ w / 2 + 1 + d₁.toNat)))) = true := by
            cases hcut : tnafPrefixCutAux w (3 ^ w / 2) (3 ^ w)
                (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) 0 2
                (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) with
            | some cut =>
              rw [hcut] at hExv; dsimp only at hExv
              have hg_lt_cut : g < min C (cut + 1) := by
                rw [lt_min_iff]; refine ⟨hgC, ?_⟩
                by_contra hle_cut
                have h3 := tnafPrefixCutAux_sound hw _ 0 2 _ cut bOut (x : ℤ) (g - 1)
                  hcut (by decide) hbmag_abs (by omega) ⟨(2 : ℤ) ^ v * d₁, hx_sub_B⟩ hsz_x
                omega
              have hExg := checkRangeFast_sound hExv hp.1 (by omega)
              exact checkRange_sound hExg (g := d₁.toNat) (by omega) (by omega)
            | none =>
              rw [hcut] at hExv; dsimp only at hExv
              rw [htop_b_eq] at hExv
              have hExg := checkRangeFast_sound hExv hp.1 (by omega)
              exact checkRange_sound hExg (g := d₁.toNat) (by omega) (by omega)
          simp only [show (d₁.toNat % 3 == 0) = false by simp [hd1_m3],
            show (d₁.toNat % 2 == d₀.natAbs % 2) = false by simp [hd1_par],
            Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hExd
          rw [hy_nat, hx_div, hk_x, he_d1] at hExd
          have hk_src : keyTStep w C (encTDig w d₀) g (encTDig w d₁) = keyT w C d₀ [(g, d₁)] := rfl
          rw [hk_src] at hExd
          simp only [show ¬ y ≤ 1 by omega, show ¬ x ≤ 1 by omega, show (x % 3 == 0) = false by simp [hx3],
            decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hExd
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

/-! ## §4. 256-Bit Cosmic-Drop (`v ≤ 256`, `2^{256} ≈ 1.158 × 10^{77}`) Backward `tNAF_3` (`W ≤ 2`, `max = 18`) & Double Exact Attained Minimax Equalities (`= 19` & `= 20`) -/

section CosmicTNAFThreeAndExactMinimax

-- tNAF_3: w=3 C=167 W=2 Vmax=256 (2^256 ~ 1.158e77!) | nz=3045 ed=3282 max=18
private def tnaf3CosmicTree_L_L_L : RankBst := (.node 20959 2 (.node 19619 1 (.node 18947 1 (.node 18611 1 (.node 18495 12 (.node 4638 2 (.node 25 11 (.node 21 7 (.node 19 14 .leaf .leaf) .leaf) (.node 4636 4 (.node 27 13 .leaf .leaf) .leaf)) (.node 13876 3 (.node 4670 1 (.node 4664 1 .leaf .leaf) .leaf) (.node 13904 1 (.node 13882 3 .leaf .leaf) .leaf))) (.node 18527 18 (.node 18505 4 (.node 18501 5 (.node 18499 4 .leaf .leaf) .leaf) (.node 18523 7 (.node 18507 3 .leaf .leaf) .leaf)) (.node 18579 2 (.node 18555 1 (.node 18551 15 .leaf .leaf) .leaf) (.node 18607 2 (.node 18583 1 .leaf .leaf) .leaf)))) (.node 18779 1 (.node 18695 1 (.node 18663 2 (.node 18639 1 (.node 18635 2 .leaf .leaf) .leaf) (.node 18691 2 (.node 18667 1 .leaf .leaf) .leaf)) (.node 18747 2 (.node 18723 1 (.node 18719 2 .leaf .leaf) .leaf) (.node 18775 2 (.node 18751 1 .leaf .leaf) .leaf))) (.node 18863 1 (.node 18831 2 (.node 18807 1 (.node 18803 2 .leaf .leaf) .leaf) (.node 18859 2 (.node 18835 1 .leaf .leaf) .leaf)) (.node 18915 2 (.node 18891 1 (.node 18887 2 .leaf .leaf) .leaf) (.node 18943 2 (.node 18919 1 .leaf .leaf) .leaf))))) (.node 19283 1 (.node 19115 1 (.node 19031 1 (.node 18999 2 (.node 18975 1 (.node 18971 2 .leaf .leaf) .leaf) (.node 19027 2 (.node 19003 1 .leaf .leaf) .leaf)) (.node 19083 2 (.node 19059 1 (.node 19055 2 .leaf .leaf) .leaf) (.node 19111 2 (.node 19087 1 .leaf .leaf) .leaf))) (.node 19199 1 (.node 19167 2 (.node 19143 1 (.node 19139 2 .leaf .leaf) .leaf) (.node 19195 2 (.node 19171 1 .leaf .leaf) .leaf)) (.node 19251 2 (.node 19227 1 (.node 19223 2 .leaf .leaf) .leaf) (.node 19279 2 (.node 19255 1 .leaf .leaf) .leaf)))) (.node 19451 1 (.node 19367 1 (.node 19335 2 (.node 19311 1 (.node 19307 2 .leaf .leaf) .leaf) (.node 19363 2 (.node 19339 1 .leaf .leaf) .leaf)) (.node 19419 2 (.node 19395 1 (.node 19391 2 .leaf .leaf) .leaf) (.node 19447 2 (.node 19423 1 .leaf .leaf) .leaf))) (.node 19535 1 (.node 19503 2 (.node 19479 1 (.node 19475 2 .leaf .leaf) .leaf) (.node 19531 2 (.node 19507 1 .leaf .leaf) .leaf)) (.node 19587 2 (.node 19563 1 (.node 19559 2 .leaf .leaf) .leaf) (.node 19615 2 (.node 19591 1 .leaf .leaf) .leaf)))))) (.node 20291 1 (.node 19955 1 (.node 19787 1 (.node 19703 1 (.node 19671 2 (.node 19647 1 (.node 19643 2 .leaf .leaf) .leaf) (.node 19699 2 (.node 19675 1 .leaf .leaf) .leaf)) (.node 19755 2 (.node 19731 1 (.node 19727 2 .leaf .leaf) .leaf) (.node 19783 2 (.node 19759 1 .leaf .leaf) .leaf))) (.node 19871 1 (.node 19839 2 (.node 19815 1 (.node 19811 2 .leaf .leaf) .leaf) (.node 19867 2 (.node 19843 1 .leaf .leaf) .leaf)) (.node 19923 2 (.node 19899 1 (.node 19895 2 .leaf .leaf) .leaf) (.node 19951 2 (.node 19927 1 .leaf .leaf) .leaf)))) (.node 20123 1 (.node 20039 1 (.node 20007 2 (.node 19983 1 (.node 19979 2 .leaf .leaf) .leaf) (.node 20035 2 (.node 20011 1 .leaf .leaf) .leaf)) (.node 20091 2 (.node 20067 1 (.node 20063 2 .leaf .leaf) .leaf) (.node 20119 2 (.node 20095 1 .leaf .leaf) .leaf))) (.node 20207 1 (.node 20175 2 (.node 20151 1 (.node 20147 2 .leaf .leaf) .leaf) (.node 20203 2 (.node 20179 1 .leaf .leaf) .leaf)) (.node 20259 2 (.node 20235 1 (.node 20231 2 .leaf .leaf) .leaf) (.node 20287 2 (.node 20263 1 .leaf .leaf) .leaf))))) (.node 20627 1 (.node 20459 1 (.node 20375 1 (.node 20343 2 (.node 20319 1 (.node 20315 2 .leaf .leaf) .leaf) (.node 20371 2 (.node 20347 1 .leaf .leaf) .leaf)) (.node 20427 2 (.node 20403 1 (.node 20399 2 .leaf .leaf) .leaf) (.node 20455 2 (.node 20431 1 .leaf .leaf) .leaf))) (.node 20543 1 (.node 20511 2 (.node 20487 1 (.node 20483 2 .leaf .leaf) .leaf) (.node 20539 2 (.node 20515 1 .leaf .leaf) .leaf)) (.node 20595 2 (.node 20571 1 (.node 20567 2 .leaf .leaf) .leaf) (.node 20623 2 (.node 20599 1 .leaf .leaf) .leaf)))) (.node 20795 1 (.node 20711 1 (.node 20679 2 (.node 20655 1 (.node 20651 2 .leaf .leaf) .leaf) (.node 20707 2 (.node 20683 1 .leaf .leaf) .leaf)) (.node 20763 2 (.node 20739 1 (.node 20735 2 .leaf .leaf) .leaf) (.node 20791 2 (.node 20767 1 .leaf .leaf) .leaf))) (.node 20879 1 (.node 20847 2 (.node 20823 1 (.node 20819 2 .leaf .leaf) .leaf) (.node 20875 2 (.node 20851 1 .leaf .leaf) .leaf)) (.node 20931 2 (.node 20907 1 (.node 20903 2 .leaf .leaf) .leaf) (.node 20935 1 .leaf .leaf))))))) (.node 22279 1 (.node 21631 2 (.node 21295 2 (.node 21127 2 (.node 21043 2 (.node 20991 1 (.node 20987 2 (.node 20963 1 .leaf .leaf) .leaf) (.node 21019 1 (.node 21015 2 .leaf .leaf) .leaf)) (.node 21075 1 (.node 21071 2 (.node 21047 1 .leaf .leaf) .leaf) (.node 21103 1 (.node 21099 2 .leaf .leaf) .leaf))) (.node 21211 2 (.node 21159 1 (.node 21155 2 (.node 21131 1 .leaf .leaf) .leaf) (.node 21187 1 (.node 21183 2 .leaf .leaf) .leaf)) (.node 21243 1 (.node 21239 2 (.node 21215 1 .leaf .leaf) .leaf) (.node 21271 1 (.node 21267 2 .leaf .leaf) .leaf)))) (.node 21463 2 (.node 21379 2 (.node 21327 1 (.node 21323 2 (.node 21299 1 .leaf .leaf) .leaf) (.node 21355 1 (.node 21351 2 .leaf .leaf) .leaf)) (.node 21411 1 (.node 21407 2 (.node 21383 1 .leaf .leaf) .leaf) (.node 21439 1 (.node 21435 2 .leaf .leaf) .leaf))) (.node 21547 2 (.node 21495 1 (.node 21491 2 (.node 21467 1 .leaf .leaf) .leaf) (.node 21523 1 (.node 21519 2 .leaf .leaf) .leaf)) (.node 21579 1 (.node 21575 2 (.node 21551 1 .leaf .leaf) .leaf) (.node 21607 1 (.node 21603 2 .leaf .leaf) .leaf))))) (.node 21967 2 (.node 21799 2 (.node 21715 2 (.node 21663 1 (.node 21659 2 (.node 21635 1 .leaf .leaf) .leaf) (.node 21691 1 (.node 21687 2 .leaf .leaf) .leaf)) (.node 21747 1 (.node 21743 2 (.node 21719 1 .leaf .leaf) .leaf) (.node 21775 1 (.node 21771 2 .leaf .leaf) .leaf))) (.node 21883 2 (.node 21831 1 (.node 21827 2 (.node 21803 1 .leaf .leaf) .leaf) (.node 21859 1 (.node 21855 2 .leaf .leaf) .leaf)) (.node 21915 1 (.node 21911 2 (.node 21887 1 .leaf .leaf) .leaf) (.node 21943 1 (.node 21939 2 .leaf .leaf) .leaf)))) (.node 22135 2 (.node 22051 2 (.node 21999 1 (.node 21995 2 (.node 21971 1 .leaf .leaf) .leaf) (.node 22027 1 (.node 22023 2 .leaf .leaf) .leaf)) (.node 22083 1 (.node 22079 2 (.node 22055 1 .leaf .leaf) .leaf) (.node 22111 1 (.node 22107 2 .leaf .leaf) .leaf))) (.node 22219 2 (.node 22167 1 (.node 22163 2 (.node 22139 1 .leaf .leaf) .leaf) (.node 22195 1 (.node 22191 2 .leaf .leaf) .leaf)) (.node 22251 1 (.node 22247 2 (.node 22223 1 .leaf .leaf) .leaf) (.node 22275 2 .leaf .leaf)))))) (.node 22951 1 (.node 22615 1 (.node 22447 1 (.node 22363 1 (.node 22331 2 (.node 22307 1 (.node 22303 2 .leaf .leaf) .leaf) (.node 22359 2 (.node 22335 1 .leaf .leaf) .leaf)) (.node 22415 2 (.node 22391 1 (.node 22387 2 .leaf .leaf) .leaf) (.node 22443 2 (.node 22419 1 .leaf .leaf) .leaf))) (.node 22531 1 (.node 22499 2 (.node 22475 1 (.node 22471 2 .leaf .leaf) .leaf) (.node 22527 2 (.node 22503 1 .leaf .leaf) .leaf)) (.node 22583 2 (.node 22559 1 (.node 22555 2 .leaf .leaf) .leaf) (.node 22611 2 (.node 22587 1 .leaf .leaf) .leaf)))) (.node 22783 1 (.node 22699 1 (.node 22667 2 (.node 22643 1 (.node 22639 2 .leaf .leaf) .leaf) (.node 22695 2 (.node 22671 1 .leaf .leaf) .leaf)) (.node 22751 2 (.node 22727 1 (.node 22723 2 .leaf .leaf) .leaf) (.node 22779 2 (.node 22755 1 .leaf .leaf) .leaf))) (.node 22867 1 (.node 22835 2 (.node 22811 1 (.node 22807 2 .leaf .leaf) .leaf) (.node 22863 2 (.node 22839 1 .leaf .leaf) .leaf)) (.node 22919 2 (.node 22895 1 (.node 22891 2 .leaf .leaf) .leaf) (.node 22947 2 (.node 22923 1 .leaf .leaf) .leaf))))) (.node 27987 1 (.node 23091 1 (.node 23035 1 (.node 23003 2 (.node 22979 1 (.node 22975 2 .leaf .leaf) .leaf) (.node 23031 2 (.node 23007 1 .leaf .leaf) .leaf)) (.node 23087 2 (.node 23063 1 (.node 23059 2 .leaf .leaf) .leaf) (.node 23090 1 (.node 23088 2 .leaf .leaf) .leaf))) (.node 27819 1 (.node 27741 2 (.node 27739 2 (.node 27735 9 .leaf .leaf) .leaf) (.node 27791 1 (.node 27763 1 .leaf .leaf) .leaf)) (.node 27903 1 (.node 27875 1 (.node 27847 1 .leaf .leaf) .leaf) (.node 27959 1 (.node 27931 1 .leaf .leaf) .leaf)))) (.node 28323 1 (.node 28155 1 (.node 28071 1 (.node 28043 1 (.node 28015 1 .leaf .leaf) .leaf) (.node 28127 1 (.node 28099 1 .leaf .leaf) .leaf)) (.node 28239 1 (.node 28211 1 (.node 28183 1 .leaf .leaf) .leaf) (.node 28295 1 (.node 28267 1 .leaf .leaf) .leaf))) (.node 28491 1 (.node 28407 1 (.node 28379 1 (.node 28351 1 .leaf .leaf) .leaf) (.node 28463 1 (.node 28435 1 .leaf .leaf) .leaf)) (.node 28575 1 (.node 28547 1 (.node 28519 1 .leaf .leaf) .leaf) (.node 28603 1 .leaf .leaf))))))))
private def tnaf3CosmicTree_L_L_R : RankBst := (.node 33112 1 (.node 31319 1 (.node 29975 1 (.node 29303 1 (.node 28967 1 (.node 28799 1 (.node 28715 1 (.node 28687 1 (.node 28659 1 .leaf .leaf) .leaf) (.node 28771 1 (.node 28743 1 .leaf .leaf) .leaf)) (.node 28883 1 (.node 28855 1 (.node 28827 1 .leaf .leaf) .leaf) (.node 28939 1 (.node 28911 1 .leaf .leaf) .leaf))) (.node 29135 1 (.node 29051 1 (.node 29023 1 (.node 28995 1 .leaf .leaf) .leaf) (.node 29107 1 (.node 29079 1 .leaf .leaf) .leaf)) (.node 29219 1 (.node 29191 1 (.node 29163 1 .leaf .leaf) .leaf) (.node 29275 1 (.node 29247 1 .leaf .leaf) .leaf)))) (.node 29639 1 (.node 29471 1 (.node 29387 1 (.node 29359 1 (.node 29331 1 .leaf .leaf) .leaf) (.node 29443 1 (.node 29415 1 .leaf .leaf) .leaf)) (.node 29555 1 (.node 29527 1 (.node 29499 1 .leaf .leaf) .leaf) (.node 29611 1 (.node 29583 1 .leaf .leaf) .leaf))) (.node 29807 1 (.node 29723 1 (.node 29695 1 (.node 29667 1 .leaf .leaf) .leaf) (.node 29779 1 (.node 29751 1 .leaf .leaf) .leaf)) (.node 29891 1 (.node 29863 1 (.node 29835 1 .leaf .leaf) .leaf) (.node 29947 1 (.node 29919 1 .leaf .leaf) .leaf))))) (.node 30647 1 (.node 30311 1 (.node 30143 1 (.node 30059 1 (.node 30031 1 (.node 30003 1 .leaf .leaf) .leaf) (.node 30115 1 (.node 30087 1 .leaf .leaf) .leaf)) (.node 30227 1 (.node 30199 1 (.node 30171 1 .leaf .leaf) .leaf) (.node 30283 1 (.node 30255 1 .leaf .leaf) .leaf))) (.node 30479 1 (.node 30395 1 (.node 30367 1 (.node 30339 1 .leaf .leaf) .leaf) (.node 30451 1 (.node 30423 1 .leaf .leaf) .leaf)) (.node 30563 1 (.node 30535 1 (.node 30507 1 .leaf .leaf) .leaf) (.node 30619 1 (.node 30591 1 .leaf .leaf) .leaf)))) (.node 30983 1 (.node 30815 1 (.node 30731 1 (.node 30703 1 (.node 30675 1 .leaf .leaf) .leaf) (.node 30787 1 (.node 30759 1 .leaf .leaf) .leaf)) (.node 30899 1 (.node 30871 1 (.node 30843 1 .leaf .leaf) .leaf) (.node 30955 1 (.node 30927 1 .leaf .leaf) .leaf))) (.node 31151 1 (.node 31067 1 (.node 31039 1 (.node 31011 1 .leaf .leaf) .leaf) (.node 31123 1 (.node 31095 1 .leaf .leaf) .leaf)) (.node 31235 1 (.node 31207 1 (.node 31179 1 .leaf .leaf) .leaf) (.node 31291 1 (.node 31263 1 .leaf .leaf) .leaf)))))) (.node 32442 1 (.node 31991 1 (.node 31655 1 (.node 31487 1 (.node 31403 1 (.node 31375 1 (.node 31347 1 .leaf .leaf) .leaf) (.node 31459 1 (.node 31431 1 .leaf .leaf) .leaf)) (.node 31571 1 (.node 31543 1 (.node 31515 1 .leaf .leaf) .leaf) (.node 31627 1 (.node 31599 1 .leaf .leaf) .leaf))) (.node 31823 1 (.node 31739 1 (.node 31711 1 (.node 31683 1 .leaf .leaf) .leaf) (.node 31795 1 (.node 31767 1 .leaf .leaf) .leaf)) (.node 31907 1 (.node 31879 1 (.node 31851 1 .leaf .leaf) .leaf) (.node 31963 1 (.node 31935 1 .leaf .leaf) .leaf)))) (.node 32327 1 (.node 32159 1 (.node 32075 1 (.node 32047 1 (.node 32019 1 .leaf .leaf) .leaf) (.node 32131 1 (.node 32103 1 .leaf .leaf) .leaf)) (.node 32243 1 (.node 32215 1 (.node 32187 1 .leaf .leaf) .leaf) (.node 32299 1 (.node 32271 1 .leaf .leaf) .leaf))) (.node 32384 14 (.node 32358 8 (.node 32356 6 (.node 32328 1 .leaf .leaf) .leaf) (.node 32364 17 (.node 32362 3 .leaf .leaf) .leaf)) (.node 32412 1 (.node 32390 1 (.node 32386 3 .leaf .leaf) .leaf) (.node 32440 1 (.node 32414 1 .leaf .leaf) .leaf))))) (.node 32778 1 (.node 32610 1 (.node 32526 1 (.node 32496 1 (.node 32470 1 (.node 32468 1 .leaf .leaf) .leaf) (.node 32524 1 (.node 32498 1 .leaf .leaf) .leaf)) (.node 32580 1 (.node 32554 1 (.node 32552 1 .leaf .leaf) .leaf) (.node 32608 1 (.node 32582 1 .leaf .leaf) .leaf))) (.node 32694 1 (.node 32664 1 (.node 32638 1 (.node 32636 1 .leaf .leaf) .leaf) (.node 32692 1 (.node 32666 1 .leaf .leaf) .leaf)) (.node 32748 1 (.node 32722 1 (.node 32720 1 .leaf .leaf) .leaf) (.node 32776 1 (.node 32750 1 .leaf .leaf) .leaf)))) (.node 32946 1 (.node 32862 1 (.node 32832 1 (.node 32806 1 (.node 32804 1 .leaf .leaf) .leaf) (.node 32860 1 (.node 32834 1 .leaf .leaf) .leaf)) (.node 32916 1 (.node 32890 1 (.node 32888 1 .leaf .leaf) .leaf) (.node 32944 1 (.node 32918 1 .leaf .leaf) .leaf))) (.node 33030 1 (.node 33000 1 (.node 32974 1 (.node 32972 1 .leaf .leaf) .leaf) (.node 33028 1 (.node 33002 1 .leaf .leaf) .leaf)) (.node 33084 1 (.node 33058 1 (.node 33056 1 .leaf .leaf) .leaf) (.node 33086 1 .leaf .leaf))))))) (.node 34430 1 (.node 33784 1 (.node 33448 1 (.node 33280 1 (.node 33196 1 (.node 33142 1 (.node 33140 1 (.node 33114 1 .leaf .leaf) .leaf) (.node 33170 1 (.node 33168 1 .leaf .leaf) .leaf)) (.node 33226 1 (.node 33224 1 (.node 33198 1 .leaf .leaf) .leaf) (.node 33254 1 (.node 33252 1 .leaf .leaf) .leaf))) (.node 33364 1 (.node 33310 1 (.node 33308 1 (.node 33282 1 .leaf .leaf) .leaf) (.node 33338 1 (.node 33336 1 .leaf .leaf) .leaf)) (.node 33394 1 (.node 33392 1 (.node 33366 1 .leaf .leaf) .leaf) (.node 33422 1 (.node 33420 1 .leaf .leaf) .leaf)))) (.node 33616 1 (.node 33532 1 (.node 33478 1 (.node 33476 1 (.node 33450 1 .leaf .leaf) .leaf) (.node 33506 1 (.node 33504 1 .leaf .leaf) .leaf)) (.node 33562 1 (.node 33560 1 (.node 33534 1 .leaf .leaf) .leaf) (.node 33590 1 (.node 33588 1 .leaf .leaf) .leaf))) (.node 33700 1 (.node 33646 1 (.node 33644 1 (.node 33618 1 .leaf .leaf) .leaf) (.node 33674 1 (.node 33672 1 .leaf .leaf) .leaf)) (.node 33730 1 (.node 33728 1 (.node 33702 1 .leaf .leaf) .leaf) (.node 33758 1 (.node 33756 1 .leaf .leaf) .leaf))))) (.node 34120 1 (.node 33952 1 (.node 33868 1 (.node 33814 1 (.node 33812 1 (.node 33786 1 .leaf .leaf) .leaf) (.node 33842 1 (.node 33840 1 .leaf .leaf) .leaf)) (.node 33898 1 (.node 33896 1 (.node 33870 1 .leaf .leaf) .leaf) (.node 33926 1 (.node 33924 1 .leaf .leaf) .leaf))) (.node 34036 1 (.node 33982 1 (.node 33980 1 (.node 33954 1 .leaf .leaf) .leaf) (.node 34010 1 (.node 34008 1 .leaf .leaf) .leaf)) (.node 34066 1 (.node 34064 1 (.node 34038 1 .leaf .leaf) .leaf) (.node 34094 1 (.node 34092 1 .leaf .leaf) .leaf)))) (.node 34288 1 (.node 34204 1 (.node 34150 1 (.node 34148 1 (.node 34122 1 .leaf .leaf) .leaf) (.node 34178 1 (.node 34176 1 .leaf .leaf) .leaf)) (.node 34234 1 (.node 34232 1 (.node 34206 1 .leaf .leaf) .leaf) (.node 34262 1 (.node 34260 1 .leaf .leaf) .leaf))) (.node 34372 1 (.node 34318 1 (.node 34316 1 (.node 34290 1 .leaf .leaf) .leaf) (.node 34346 1 (.node 34344 1 .leaf .leaf) .leaf)) (.node 34402 1 (.node 34400 1 (.node 34374 1 .leaf .leaf) .leaf) (.node 34428 1 .leaf .leaf)))))) (.node 35102 1 (.node 34766 1 (.node 34598 1 (.node 34514 1 (.node 34484 1 (.node 34458 1 (.node 34456 1 .leaf .leaf) .leaf) (.node 34512 1 (.node 34486 1 .leaf .leaf) .leaf)) (.node 34568 1 (.node 34542 1 (.node 34540 1 .leaf .leaf) .leaf) (.node 34596 1 (.node 34570 1 .leaf .leaf) .leaf))) (.node 34682 1 (.node 34652 1 (.node 34626 1 (.node 34624 1 .leaf .leaf) .leaf) (.node 34680 1 (.node 34654 1 .leaf .leaf) .leaf)) (.node 34736 1 (.node 34710 1 (.node 34708 1 .leaf .leaf) .leaf) (.node 34764 1 (.node 34738 1 .leaf .leaf) .leaf)))) (.node 34934 1 (.node 34850 1 (.node 34820 1 (.node 34794 1 (.node 34792 1 .leaf .leaf) .leaf) (.node 34848 1 (.node 34822 1 .leaf .leaf) .leaf)) (.node 34904 1 (.node 34878 1 (.node 34876 1 .leaf .leaf) .leaf) (.node 34932 1 (.node 34906 1 .leaf .leaf) .leaf))) (.node 35018 1 (.node 34988 1 (.node 34962 1 (.node 34960 1 .leaf .leaf) .leaf) (.node 35016 1 (.node 34990 1 .leaf .leaf) .leaf)) (.node 35072 1 (.node 35046 1 (.node 35044 1 .leaf .leaf) .leaf) (.node 35100 1 (.node 35074 1 .leaf .leaf) .leaf))))) (.node 35438 1 (.node 35270 1 (.node 35186 1 (.node 35156 1 (.node 35130 1 (.node 35128 1 .leaf .leaf) .leaf) (.node 35184 1 (.node 35158 1 .leaf .leaf) .leaf)) (.node 35240 1 (.node 35214 1 (.node 35212 1 .leaf .leaf) .leaf) (.node 35268 1 (.node 35242 1 .leaf .leaf) .leaf))) (.node 35354 1 (.node 35324 1 (.node 35298 1 (.node 35296 1 .leaf .leaf) .leaf) (.node 35352 1 (.node 35326 1 .leaf .leaf) .leaf)) (.node 35408 1 (.node 35382 1 (.node 35380 1 .leaf .leaf) .leaf) (.node 35436 1 (.node 35410 1 .leaf .leaf) .leaf)))) (.node 35606 1 (.node 35522 1 (.node 35492 1 (.node 35466 1 (.node 35464 1 .leaf .leaf) .leaf) (.node 35520 1 (.node 35494 1 .leaf .leaf) .leaf)) (.node 35576 1 (.node 35550 1 (.node 35548 1 .leaf .leaf) .leaf) (.node 35604 1 (.node 35578 1 .leaf .leaf) .leaf))) (.node 35690 1 (.node 35660 1 (.node 35634 1 (.node 35632 1 .leaf .leaf) .leaf) (.node 35688 1 (.node 35662 1 .leaf .leaf) .leaf)) (.node 35744 1 (.node 35718 1 (.node 35716 1 .leaf .leaf) .leaf) (.node 35746 1 .leaf .leaf))))))))
private def tnaf3CosmicTree_L_L : RankBst := (.node 28631 1 tnaf3CosmicTree_L_L_L tnaf3CosmicTree_L_L_R)
private def tnaf3CosmicTree_L_R_L : RankBst := (.node 44396 1 (.node 41736 1 (.node 36444 1 (.node 36108 1 (.node 35940 1 (.node 35856 1 (.node 35802 1 (.node 35800 1 (.node 35774 1 .leaf .leaf) .leaf) (.node 35830 1 (.node 35828 1 .leaf .leaf) .leaf)) (.node 35886 1 (.node 35884 1 (.node 35858 1 .leaf .leaf) .leaf) (.node 35914 1 (.node 35912 1 .leaf .leaf) .leaf))) (.node 36024 1 (.node 35970 1 (.node 35968 1 (.node 35942 1 .leaf .leaf) .leaf) (.node 35998 1 (.node 35996 1 .leaf .leaf) .leaf)) (.node 36054 1 (.node 36052 1 (.node 36026 1 .leaf .leaf) .leaf) (.node 36082 1 (.node 36080 1 .leaf .leaf) .leaf)))) (.node 36276 1 (.node 36192 1 (.node 36138 1 (.node 36136 1 (.node 36110 1 .leaf .leaf) .leaf) (.node 36166 1 (.node 36164 1 .leaf .leaf) .leaf)) (.node 36222 1 (.node 36220 1 (.node 36194 1 .leaf .leaf) .leaf) (.node 36250 1 (.node 36248 1 .leaf .leaf) .leaf))) (.node 36360 1 (.node 36306 1 (.node 36304 1 (.node 36278 1 .leaf .leaf) .leaf) (.node 36334 1 (.node 36332 1 .leaf .leaf) .leaf)) (.node 36390 1 (.node 36388 1 (.node 36362 1 .leaf .leaf) .leaf) (.node 36418 1 (.node 36416 1 .leaf .leaf) .leaf))))) (.node 36780 1 (.node 36612 1 (.node 36528 1 (.node 36474 1 (.node 36472 1 (.node 36446 1 .leaf .leaf) .leaf) (.node 36502 1 (.node 36500 1 .leaf .leaf) .leaf)) (.node 36558 1 (.node 36556 1 (.node 36530 1 .leaf .leaf) .leaf) (.node 36586 1 (.node 36584 1 .leaf .leaf) .leaf))) (.node 36696 1 (.node 36642 1 (.node 36640 1 (.node 36614 1 .leaf .leaf) .leaf) (.node 36670 1 (.node 36668 1 .leaf .leaf) .leaf)) (.node 36726 1 (.node 36724 1 (.node 36698 1 .leaf .leaf) .leaf) (.node 36754 1 (.node 36752 1 .leaf .leaf) .leaf)))) (.node 36947 2 (.node 36864 1 (.node 36810 1 (.node 36808 1 (.node 36782 1 .leaf .leaf) .leaf) (.node 36838 1 (.node 36836 1 .leaf .leaf) .leaf)) (.node 36894 1 (.node 36892 1 (.node 36866 1 .leaf .leaf) .leaf) (.node 36922 1 (.node 36920 1 .leaf .leaf) .leaf))) (.node 41602 2 (.node 36951 1 (.node 36950 1 (.node 36948 1 .leaf .leaf) .leaf) (.node 41598 13 (.node 41596 5 .leaf .leaf) .leaf)) (.node 41652 2 (.node 41624 4 (.node 41604 3 .leaf .leaf) .leaf) (.node 41708 1 (.node 41680 1 .leaf .leaf) .leaf)))))) (.node 43080 1 (.node 42408 1 (.node 42072 1 (.node 41904 1 (.node 41820 1 (.node 41792 1 (.node 41764 1 .leaf .leaf) .leaf) (.node 41876 1 (.node 41848 1 .leaf .leaf) .leaf)) (.node 41988 1 (.node 41960 1 (.node 41932 1 .leaf .leaf) .leaf) (.node 42044 1 (.node 42016 1 .leaf .leaf) .leaf))) (.node 42240 1 (.node 42156 1 (.node 42128 1 (.node 42100 1 .leaf .leaf) .leaf) (.node 42212 1 (.node 42184 1 .leaf .leaf) .leaf)) (.node 42324 1 (.node 42296 1 (.node 42268 1 .leaf .leaf) .leaf) (.node 42380 1 (.node 42352 1 .leaf .leaf) .leaf)))) (.node 42744 1 (.node 42576 1 (.node 42492 1 (.node 42464 1 (.node 42436 1 .leaf .leaf) .leaf) (.node 42548 1 (.node 42520 1 .leaf .leaf) .leaf)) (.node 42660 1 (.node 42632 1 (.node 42604 1 .leaf .leaf) .leaf) (.node 42716 1 (.node 42688 1 .leaf .leaf) .leaf))) (.node 42912 1 (.node 42828 1 (.node 42800 1 (.node 42772 1 .leaf .leaf) .leaf) (.node 42884 1 (.node 42856 1 .leaf .leaf) .leaf)) (.node 42996 1 (.node 42968 1 (.node 42940 1 .leaf .leaf) .leaf) (.node 43052 1 (.node 43024 1 .leaf .leaf) .leaf))))) (.node 43752 1 (.node 43416 1 (.node 43248 1 (.node 43164 1 (.node 43136 1 (.node 43108 1 .leaf .leaf) .leaf) (.node 43220 1 (.node 43192 1 .leaf .leaf) .leaf)) (.node 43332 1 (.node 43304 1 (.node 43276 1 .leaf .leaf) .leaf) (.node 43388 1 (.node 43360 1 .leaf .leaf) .leaf))) (.node 43584 1 (.node 43500 1 (.node 43472 1 (.node 43444 1 .leaf .leaf) .leaf) (.node 43556 1 (.node 43528 1 .leaf .leaf) .leaf)) (.node 43668 1 (.node 43640 1 (.node 43612 1 .leaf .leaf) .leaf) (.node 43724 1 (.node 43696 1 .leaf .leaf) .leaf)))) (.node 44088 1 (.node 43920 1 (.node 43836 1 (.node 43808 1 (.node 43780 1 .leaf .leaf) .leaf) (.node 43892 1 (.node 43864 1 .leaf .leaf) .leaf)) (.node 44004 1 (.node 43976 1 (.node 43948 1 .leaf .leaf) .leaf) (.node 44060 1 (.node 44032 1 .leaf .leaf) .leaf))) (.node 44256 1 (.node 44172 1 (.node 44144 1 (.node 44116 1 .leaf .leaf) .leaf) (.node 44228 1 (.node 44200 1 .leaf .leaf) .leaf)) (.node 44340 1 (.node 44312 1 (.node 44284 1 .leaf .leaf) .leaf) (.node 44368 1 .leaf .leaf))))))) (.node 46971 1 (.node 45740 1 (.node 45068 1 (.node 44732 1 (.node 44564 1 (.node 44480 1 (.node 44452 1 (.node 44424 1 .leaf .leaf) .leaf) (.node 44536 1 (.node 44508 1 .leaf .leaf) .leaf)) (.node 44648 1 (.node 44620 1 (.node 44592 1 .leaf .leaf) .leaf) (.node 44704 1 (.node 44676 1 .leaf .leaf) .leaf))) (.node 44900 1 (.node 44816 1 (.node 44788 1 (.node 44760 1 .leaf .leaf) .leaf) (.node 44872 1 (.node 44844 1 .leaf .leaf) .leaf)) (.node 44984 1 (.node 44956 1 (.node 44928 1 .leaf .leaf) .leaf) (.node 45040 1 (.node 45012 1 .leaf .leaf) .leaf)))) (.node 45404 1 (.node 45236 1 (.node 45152 1 (.node 45124 1 (.node 45096 1 .leaf .leaf) .leaf) (.node 45208 1 (.node 45180 1 .leaf .leaf) .leaf)) (.node 45320 1 (.node 45292 1 (.node 45264 1 .leaf .leaf) .leaf) (.node 45376 1 (.node 45348 1 .leaf .leaf) .leaf))) (.node 45572 1 (.node 45488 1 (.node 45460 1 (.node 45432 1 .leaf .leaf) .leaf) (.node 45544 1 (.node 45516 1 .leaf .leaf) .leaf)) (.node 45656 1 (.node 45628 1 (.node 45600 1 .leaf .leaf) .leaf) (.node 45712 1 (.node 45684 1 .leaf .leaf) .leaf))))) (.node 46327 1 (.node 46076 1 (.node 45908 1 (.node 45824 1 (.node 45796 1 (.node 45768 1 .leaf .leaf) .leaf) (.node 45880 1 (.node 45852 1 .leaf .leaf) .leaf)) (.node 45992 1 (.node 45964 1 (.node 45936 1 .leaf .leaf) .leaf) (.node 46048 1 (.node 46020 1 .leaf .leaf) .leaf))) (.node 46215 4 (.node 46160 1 (.node 46132 1 (.node 46104 1 .leaf .leaf) .leaf) (.node 46188 1 (.node 46187 2 .leaf .leaf) .leaf)) (.node 46243 4 (.node 46221 1 (.node 46219 1 .leaf .leaf) .leaf) (.node 46299 1 (.node 46271 1 .leaf .leaf) .leaf)))) (.node 46663 1 (.node 46495 1 (.node 46411 1 (.node 46383 1 (.node 46355 1 .leaf .leaf) .leaf) (.node 46467 1 (.node 46439 1 .leaf .leaf) .leaf)) (.node 46579 1 (.node 46551 1 (.node 46523 1 .leaf .leaf) .leaf) (.node 46635 1 (.node 46607 1 .leaf .leaf) .leaf))) (.node 46831 1 (.node 46747 1 (.node 46719 1 (.node 46691 1 .leaf .leaf) .leaf) (.node 46803 1 (.node 46775 1 .leaf .leaf) .leaf)) (.node 46915 1 (.node 46887 1 (.node 46859 1 .leaf .leaf) .leaf) (.node 46943 1 .leaf .leaf)))))) (.node 48315 1 (.node 47643 1 (.node 47307 1 (.node 47139 1 (.node 47055 1 (.node 47027 1 (.node 46999 1 .leaf .leaf) .leaf) (.node 47111 1 (.node 47083 1 .leaf .leaf) .leaf)) (.node 47223 1 (.node 47195 1 (.node 47167 1 .leaf .leaf) .leaf) (.node 47279 1 (.node 47251 1 .leaf .leaf) .leaf))) (.node 47475 1 (.node 47391 1 (.node 47363 1 (.node 47335 1 .leaf .leaf) .leaf) (.node 47447 1 (.node 47419 1 .leaf .leaf) .leaf)) (.node 47559 1 (.node 47531 1 (.node 47503 1 .leaf .leaf) .leaf) (.node 47615 1 (.node 47587 1 .leaf .leaf) .leaf)))) (.node 47979 1 (.node 47811 1 (.node 47727 1 (.node 47699 1 (.node 47671 1 .leaf .leaf) .leaf) (.node 47783 1 (.node 47755 1 .leaf .leaf) .leaf)) (.node 47895 1 (.node 47867 1 (.node 47839 1 .leaf .leaf) .leaf) (.node 47951 1 (.node 47923 1 .leaf .leaf) .leaf))) (.node 48147 1 (.node 48063 1 (.node 48035 1 (.node 48007 1 .leaf .leaf) .leaf) (.node 48119 1 (.node 48091 1 .leaf .leaf) .leaf)) (.node 48231 1 (.node 48203 1 (.node 48175 1 .leaf .leaf) .leaf) (.node 48287 1 (.node 48259 1 .leaf .leaf) .leaf))))) (.node 48987 1 (.node 48651 1 (.node 48483 1 (.node 48399 1 (.node 48371 1 (.node 48343 1 .leaf .leaf) .leaf) (.node 48455 1 (.node 48427 1 .leaf .leaf) .leaf)) (.node 48567 1 (.node 48539 1 (.node 48511 1 .leaf .leaf) .leaf) (.node 48623 1 (.node 48595 1 .leaf .leaf) .leaf))) (.node 48819 1 (.node 48735 1 (.node 48707 1 (.node 48679 1 .leaf .leaf) .leaf) (.node 48791 1 (.node 48763 1 .leaf .leaf) .leaf)) (.node 48903 1 (.node 48875 1 (.node 48847 1 .leaf .leaf) .leaf) (.node 48959 1 (.node 48931 1 .leaf .leaf) .leaf)))) (.node 49323 1 (.node 49155 1 (.node 49071 1 (.node 49043 1 (.node 49015 1 .leaf .leaf) .leaf) (.node 49127 1 (.node 49099 1 .leaf .leaf) .leaf)) (.node 49239 1 (.node 49211 1 (.node 49183 1 .leaf .leaf) .leaf) (.node 49295 1 (.node 49267 1 .leaf .leaf) .leaf))) (.node 49491 1 (.node 49407 1 (.node 49379 1 (.node 49351 1 .leaf .leaf) .leaf) (.node 49463 1 (.node 49435 1 .leaf .leaf) .leaf)) (.node 49575 1 (.node 49547 1 (.node 49519 1 .leaf .leaf) .leaf) (.node 49603 1 .leaf .leaf))))))))
private def tnaf3CosmicTree_L_R_R : RankBst := (.node 62092 2 (.node 60750 1 (.node 60104 9 (.node 50303 1 (.node 49967 1 (.node 49799 1 (.node 49715 1 (.node 49687 1 (.node 49659 1 .leaf .leaf) .leaf) (.node 49771 1 (.node 49743 1 .leaf .leaf) .leaf)) (.node 49883 1 (.node 49855 1 (.node 49827 1 .leaf .leaf) .leaf) (.node 49939 1 (.node 49911 1 .leaf .leaf) .leaf))) (.node 50135 1 (.node 50051 1 (.node 50023 1 (.node 49995 1 .leaf .leaf) .leaf) (.node 50107 1 (.node 50079 1 .leaf .leaf) .leaf)) (.node 50219 1 (.node 50191 1 (.node 50163 1 .leaf .leaf) .leaf) (.node 50275 1 (.node 50247 1 .leaf .leaf) .leaf)))) (.node 50639 1 (.node 50471 1 (.node 50387 1 (.node 50359 1 (.node 50331 1 .leaf .leaf) .leaf) (.node 50443 1 (.node 50415 1 .leaf .leaf) .leaf)) (.node 50555 1 (.node 50527 1 (.node 50499 1 .leaf .leaf) .leaf) (.node 50611 1 (.node 50583 1 .leaf .leaf) .leaf))) (.node 50807 1 (.node 50723 1 (.node 50695 1 (.node 50667 1 .leaf .leaf) .leaf) (.node 50779 1 (.node 50751 1 .leaf .leaf) .leaf)) (.node 60078 8 (.node 60076 6 (.node 55455 1 .leaf .leaf) .leaf) (.node 60084 6 (.node 60082 4 .leaf .leaf) .leaf))))) (.node 60440 2 (.node 60272 2 (.node 60188 2 (.node 60134 1 (.node 60132 6 (.node 60106 5 .leaf .leaf) .leaf) (.node 60162 1 (.node 60160 2 .leaf .leaf) .leaf)) (.node 60218 1 (.node 60216 2 (.node 60190 1 .leaf .leaf) .leaf) (.node 60246 1 (.node 60244 2 .leaf .leaf) .leaf))) (.node 60356 2 (.node 60302 1 (.node 60300 2 (.node 60274 1 .leaf .leaf) .leaf) (.node 60330 1 (.node 60328 2 .leaf .leaf) .leaf)) (.node 60386 1 (.node 60384 2 (.node 60358 1 .leaf .leaf) .leaf) (.node 60414 1 (.node 60412 2 .leaf .leaf) .leaf)))) (.node 60608 2 (.node 60524 2 (.node 60470 1 (.node 60468 2 (.node 60442 1 .leaf .leaf) .leaf) (.node 60498 1 (.node 60496 2 .leaf .leaf) .leaf)) (.node 60554 1 (.node 60552 2 (.node 60526 1 .leaf .leaf) .leaf) (.node 60582 1 (.node 60580 2 .leaf .leaf) .leaf))) (.node 60692 2 (.node 60638 1 (.node 60636 2 (.node 60610 1 .leaf .leaf) .leaf) (.node 60666 1 (.node 60664 2 .leaf .leaf) .leaf)) (.node 60722 1 (.node 60720 2 (.node 60694 1 .leaf .leaf) .leaf) (.node 60748 2 .leaf .leaf)))))) (.node 61422 1 (.node 61086 1 (.node 60918 1 (.node 60834 1 (.node 60804 2 (.node 60778 1 (.node 60776 2 .leaf .leaf) .leaf) (.node 60832 2 (.node 60806 1 .leaf .leaf) .leaf)) (.node 60888 2 (.node 60862 1 (.node 60860 2 .leaf .leaf) .leaf) (.node 60916 2 (.node 60890 1 .leaf .leaf) .leaf))) (.node 61002 1 (.node 60972 2 (.node 60946 1 (.node 60944 2 .leaf .leaf) .leaf) (.node 61000 2 (.node 60974 1 .leaf .leaf) .leaf)) (.node 61056 2 (.node 61030 1 (.node 61028 2 .leaf .leaf) .leaf) (.node 61084 2 (.node 61058 1 .leaf .leaf) .leaf)))) (.node 61254 1 (.node 61170 1 (.node 61140 2 (.node 61114 1 (.node 61112 2 .leaf .leaf) .leaf) (.node 61168 2 (.node 61142 1 .leaf .leaf) .leaf)) (.node 61224 2 (.node 61198 1 (.node 61196 2 .leaf .leaf) .leaf) (.node 61252 2 (.node 61226 1 .leaf .leaf) .leaf))) (.node 61338 1 (.node 61308 2 (.node 61282 1 (.node 61280 2 .leaf .leaf) .leaf) (.node 61336 2 (.node 61310 1 .leaf .leaf) .leaf)) (.node 61392 2 (.node 61366 1 (.node 61364 2 .leaf .leaf) .leaf) (.node 61420 2 (.node 61394 1 .leaf .leaf) .leaf))))) (.node 61758 1 (.node 61590 1 (.node 61506 1 (.node 61476 2 (.node 61450 1 (.node 61448 2 .leaf .leaf) .leaf) (.node 61504 2 (.node 61478 1 .leaf .leaf) .leaf)) (.node 61560 2 (.node 61534 1 (.node 61532 2 .leaf .leaf) .leaf) (.node 61588 2 (.node 61562 1 .leaf .leaf) .leaf))) (.node 61674 1 (.node 61644 2 (.node 61618 1 (.node 61616 2 .leaf .leaf) .leaf) (.node 61672 2 (.node 61646 1 .leaf .leaf) .leaf)) (.node 61728 2 (.node 61702 1 (.node 61700 2 .leaf .leaf) .leaf) (.node 61756 2 (.node 61730 1 .leaf .leaf) .leaf)))) (.node 61926 1 (.node 61842 1 (.node 61812 2 (.node 61786 1 (.node 61784 2 .leaf .leaf) .leaf) (.node 61840 2 (.node 61814 1 .leaf .leaf) .leaf)) (.node 61896 2 (.node 61870 1 (.node 61868 2 .leaf .leaf) .leaf) (.node 61924 2 (.node 61898 1 .leaf .leaf) .leaf))) (.node 62010 1 (.node 61980 2 (.node 61954 1 (.node 61952 2 .leaf .leaf) .leaf) (.node 62008 2 (.node 61982 1 .leaf .leaf) .leaf)) (.node 62064 2 (.node 62038 1 (.node 62036 2 .leaf .leaf) .leaf) (.node 62066 1 .leaf .leaf))))))) (.node 63410 1 (.node 62764 2 (.node 62428 2 (.node 62260 2 (.node 62176 2 (.node 62122 1 (.node 62120 2 (.node 62094 1 .leaf .leaf) .leaf) (.node 62150 1 (.node 62148 2 .leaf .leaf) .leaf)) (.node 62206 1 (.node 62204 2 (.node 62178 1 .leaf .leaf) .leaf) (.node 62234 1 (.node 62232 2 .leaf .leaf) .leaf))) (.node 62344 2 (.node 62290 1 (.node 62288 2 (.node 62262 1 .leaf .leaf) .leaf) (.node 62318 1 (.node 62316 2 .leaf .leaf) .leaf)) (.node 62374 1 (.node 62372 2 (.node 62346 1 .leaf .leaf) .leaf) (.node 62402 1 (.node 62400 2 .leaf .leaf) .leaf)))) (.node 62596 2 (.node 62512 2 (.node 62458 1 (.node 62456 2 (.node 62430 1 .leaf .leaf) .leaf) (.node 62486 1 (.node 62484 2 .leaf .leaf) .leaf)) (.node 62542 1 (.node 62540 2 (.node 62514 1 .leaf .leaf) .leaf) (.node 62570 1 (.node 62568 2 .leaf .leaf) .leaf))) (.node 62680 2 (.node 62626 1 (.node 62624 2 (.node 62598 1 .leaf .leaf) .leaf) (.node 62654 1 (.node 62652 2 .leaf .leaf) .leaf)) (.node 62710 1 (.node 62708 2 (.node 62682 1 .leaf .leaf) .leaf) (.node 62738 1 (.node 62736 2 .leaf .leaf) .leaf))))) (.node 63100 2 (.node 62932 2 (.node 62848 2 (.node 62794 1 (.node 62792 2 (.node 62766 1 .leaf .leaf) .leaf) (.node 62822 1 (.node 62820 2 .leaf .leaf) .leaf)) (.node 62878 1 (.node 62876 2 (.node 62850 1 .leaf .leaf) .leaf) (.node 62906 1 (.node 62904 2 .leaf .leaf) .leaf))) (.node 63016 2 (.node 62962 1 (.node 62960 2 (.node 62934 1 .leaf .leaf) .leaf) (.node 62990 1 (.node 62988 2 .leaf .leaf) .leaf)) (.node 63046 1 (.node 63044 2 (.node 63018 1 .leaf .leaf) .leaf) (.node 63074 1 (.node 63072 2 .leaf .leaf) .leaf)))) (.node 63268 2 (.node 63184 2 (.node 63130 1 (.node 63128 2 (.node 63102 1 .leaf .leaf) .leaf) (.node 63158 1 (.node 63156 2 .leaf .leaf) .leaf)) (.node 63214 1 (.node 63212 2 (.node 63186 1 .leaf .leaf) .leaf) (.node 63242 1 (.node 63240 2 .leaf .leaf) .leaf))) (.node 63352 2 (.node 63298 1 (.node 63296 2 (.node 63270 1 .leaf .leaf) .leaf) (.node 63326 1 (.node 63324 2 .leaf .leaf) .leaf)) (.node 63382 1 (.node 63380 2 (.node 63354 1 .leaf .leaf) .leaf) (.node 63408 2 .leaf .leaf)))))) (.node 64082 1 (.node 63746 1 (.node 63578 1 (.node 63494 1 (.node 63464 2 (.node 63438 1 (.node 63436 2 .leaf .leaf) .leaf) (.node 63492 2 (.node 63466 1 .leaf .leaf) .leaf)) (.node 63548 2 (.node 63522 1 (.node 63520 2 .leaf .leaf) .leaf) (.node 63576 2 (.node 63550 1 .leaf .leaf) .leaf))) (.node 63662 1 (.node 63632 2 (.node 63606 1 (.node 63604 2 .leaf .leaf) .leaf) (.node 63660 2 (.node 63634 1 .leaf .leaf) .leaf)) (.node 63716 2 (.node 63690 1 (.node 63688 2 .leaf .leaf) .leaf) (.node 63744 2 (.node 63718 1 .leaf .leaf) .leaf)))) (.node 63914 1 (.node 63830 1 (.node 63800 2 (.node 63774 1 (.node 63772 2 .leaf .leaf) .leaf) (.node 63828 2 (.node 63802 1 .leaf .leaf) .leaf)) (.node 63884 2 (.node 63858 1 (.node 63856 2 .leaf .leaf) .leaf) (.node 63912 2 (.node 63886 1 .leaf .leaf) .leaf))) (.node 63998 1 (.node 63968 2 (.node 63942 1 (.node 63940 2 .leaf .leaf) .leaf) (.node 63996 2 (.node 63970 1 .leaf .leaf) .leaf)) (.node 64052 2 (.node 64026 1 (.node 64024 2 .leaf .leaf) .leaf) (.node 64080 2 (.node 64054 1 .leaf .leaf) .leaf))))) (.node 64418 1 (.node 64250 1 (.node 64166 1 (.node 64136 2 (.node 64110 1 (.node 64108 2 .leaf .leaf) .leaf) (.node 64164 2 (.node 64138 1 .leaf .leaf) .leaf)) (.node 64220 2 (.node 64194 1 (.node 64192 2 .leaf .leaf) .leaf) (.node 64248 2 (.node 64222 1 .leaf .leaf) .leaf))) (.node 64334 1 (.node 64304 2 (.node 64278 1 (.node 64276 2 .leaf .leaf) .leaf) (.node 64332 2 (.node 64306 1 .leaf .leaf) .leaf)) (.node 64388 2 (.node 64362 1 (.node 64360 2 .leaf .leaf) .leaf) (.node 64416 2 (.node 64390 1 .leaf .leaf) .leaf)))) (.node 64586 1 (.node 64502 1 (.node 64472 2 (.node 64446 1 (.node 64444 2 .leaf .leaf) .leaf) (.node 64500 2 (.node 64474 1 .leaf .leaf) .leaf)) (.node 64556 2 (.node 64530 1 (.node 64528 2 .leaf .leaf) .leaf) (.node 64584 2 (.node 64558 1 .leaf .leaf) .leaf))) (.node 64668 2 (.node 64640 2 (.node 64614 1 (.node 64612 2 .leaf .leaf) .leaf) (.node 64667 3 (.node 64642 1 .leaf .leaf) .leaf)) (.node 69316 2 (.node 64671 1 (.node 64670 1 .leaf .leaf) .leaf) (.node 69318 3 .leaf .leaf))))))))
private def tnaf3CosmicTree_L_R : RankBst := (.node 49631 1 tnaf3CosmicTree_L_R_L tnaf3CosmicTree_L_R_R)
private def tnaf3CosmicTree_L : RankBst := (.node 35772 1 tnaf3CosmicTree_L_L tnaf3CosmicTree_L_R)
private def tnaf3CosmicTree_R_L_L : RankBst := (.node 74219 1 (.node 71976 1 (.node 70632 1 (.node 69960 1 (.node 69624 1 (.node 69456 1 (.node 69372 1 (.node 69344 2 (.node 69324 4 .leaf .leaf) .leaf) (.node 69428 1 (.node 69400 1 .leaf .leaf) .leaf)) (.node 69540 1 (.node 69512 1 (.node 69484 1 .leaf .leaf) .leaf) (.node 69596 1 (.node 69568 1 .leaf .leaf) .leaf))) (.node 69792 1 (.node 69708 1 (.node 69680 1 (.node 69652 1 .leaf .leaf) .leaf) (.node 69764 1 (.node 69736 1 .leaf .leaf) .leaf)) (.node 69876 1 (.node 69848 1 (.node 69820 1 .leaf .leaf) .leaf) (.node 69932 1 (.node 69904 1 .leaf .leaf) .leaf)))) (.node 70296 1 (.node 70128 1 (.node 70044 1 (.node 70016 1 (.node 69988 1 .leaf .leaf) .leaf) (.node 70100 1 (.node 70072 1 .leaf .leaf) .leaf)) (.node 70212 1 (.node 70184 1 (.node 70156 1 .leaf .leaf) .leaf) (.node 70268 1 (.node 70240 1 .leaf .leaf) .leaf))) (.node 70464 1 (.node 70380 1 (.node 70352 1 (.node 70324 1 .leaf .leaf) .leaf) (.node 70436 1 (.node 70408 1 .leaf .leaf) .leaf)) (.node 70548 1 (.node 70520 1 (.node 70492 1 .leaf .leaf) .leaf) (.node 70604 1 (.node 70576 1 .leaf .leaf) .leaf))))) (.node 71304 1 (.node 70968 1 (.node 70800 1 (.node 70716 1 (.node 70688 1 (.node 70660 1 .leaf .leaf) .leaf) (.node 70772 1 (.node 70744 1 .leaf .leaf) .leaf)) (.node 70884 1 (.node 70856 1 (.node 70828 1 .leaf .leaf) .leaf) (.node 70940 1 (.node 70912 1 .leaf .leaf) .leaf))) (.node 71136 1 (.node 71052 1 (.node 71024 1 (.node 70996 1 .leaf .leaf) .leaf) (.node 71108 1 (.node 71080 1 .leaf .leaf) .leaf)) (.node 71220 1 (.node 71192 1 (.node 71164 1 .leaf .leaf) .leaf) (.node 71276 1 (.node 71248 1 .leaf .leaf) .leaf)))) (.node 71640 1 (.node 71472 1 (.node 71388 1 (.node 71360 1 (.node 71332 1 .leaf .leaf) .leaf) (.node 71444 1 (.node 71416 1 .leaf .leaf) .leaf)) (.node 71556 1 (.node 71528 1 (.node 71500 1 .leaf .leaf) .leaf) (.node 71612 1 (.node 71584 1 .leaf .leaf) .leaf))) (.node 71808 1 (.node 71724 1 (.node 71696 1 (.node 71668 1 .leaf .leaf) .leaf) (.node 71780 1 (.node 71752 1 .leaf .leaf) .leaf)) (.node 71892 1 (.node 71864 1 (.node 71836 1 .leaf .leaf) .leaf) (.node 71948 1 (.node 71920 1 .leaf .leaf) .leaf)))))) (.node 73320 1 (.node 72648 1 (.node 72312 1 (.node 72144 1 (.node 72060 1 (.node 72032 1 (.node 72004 1 .leaf .leaf) .leaf) (.node 72116 1 (.node 72088 1 .leaf .leaf) .leaf)) (.node 72228 1 (.node 72200 1 (.node 72172 1 .leaf .leaf) .leaf) (.node 72284 1 (.node 72256 1 .leaf .leaf) .leaf))) (.node 72480 1 (.node 72396 1 (.node 72368 1 (.node 72340 1 .leaf .leaf) .leaf) (.node 72452 1 (.node 72424 1 .leaf .leaf) .leaf)) (.node 72564 1 (.node 72536 1 (.node 72508 1 .leaf .leaf) .leaf) (.node 72620 1 (.node 72592 1 .leaf .leaf) .leaf)))) (.node 72984 1 (.node 72816 1 (.node 72732 1 (.node 72704 1 (.node 72676 1 .leaf .leaf) .leaf) (.node 72788 1 (.node 72760 1 .leaf .leaf) .leaf)) (.node 72900 1 (.node 72872 1 (.node 72844 1 .leaf .leaf) .leaf) (.node 72956 1 (.node 72928 1 .leaf .leaf) .leaf))) (.node 73152 1 (.node 73068 1 (.node 73040 1 (.node 73012 1 .leaf .leaf) .leaf) (.node 73124 1 (.node 73096 1 .leaf .leaf) .leaf)) (.node 73236 1 (.node 73208 1 (.node 73180 1 .leaf .leaf) .leaf) (.node 73292 1 (.node 73264 1 .leaf .leaf) .leaf))))) (.node 73939 12 (.node 73656 1 (.node 73488 1 (.node 73404 1 (.node 73376 1 (.node 73348 1 .leaf .leaf) .leaf) (.node 73460 1 (.node 73432 1 .leaf .leaf) .leaf)) (.node 73572 1 (.node 73544 1 (.node 73516 1 .leaf .leaf) .leaf) (.node 73628 1 (.node 73600 1 .leaf .leaf) .leaf))) (.node 73824 1 (.node 73740 1 (.node 73712 1 (.node 73684 1 .leaf .leaf) .leaf) (.node 73796 1 (.node 73768 1 .leaf .leaf) .leaf)) (.node 73907 1 (.node 73880 1 (.node 73852 1 .leaf .leaf) .leaf) (.node 73935 10 (.node 73908 1 .leaf .leaf) .leaf)))) (.node 74075 2 (.node 73991 3 (.node 73947 2 (.node 73945 5 (.node 73941 3 .leaf .leaf) .leaf) (.node 73967 5 (.node 73963 3 .leaf .leaf) .leaf)) (.node 74023 1 (.node 74019 2 (.node 73995 1 .leaf .leaf) .leaf) (.node 74051 1 (.node 74047 2 .leaf .leaf) .leaf))) (.node 74159 2 (.node 74107 1 (.node 74103 2 (.node 74079 1 .leaf .leaf) .leaf) (.node 74135 1 (.node 74131 2 .leaf .leaf) .leaf)) (.node 74191 1 (.node 74187 2 (.node 74163 1 .leaf .leaf) .leaf) (.node 74215 2 .leaf .leaf))))))) (.node 75559 2 (.node 74891 1 (.node 74555 1 (.node 74387 1 (.node 74303 1 (.node 74271 2 (.node 74247 1 (.node 74243 2 .leaf .leaf) .leaf) (.node 74299 2 (.node 74275 1 .leaf .leaf) .leaf)) (.node 74355 2 (.node 74331 1 (.node 74327 2 .leaf .leaf) .leaf) (.node 74383 2 (.node 74359 1 .leaf .leaf) .leaf))) (.node 74471 1 (.node 74439 2 (.node 74415 1 (.node 74411 2 .leaf .leaf) .leaf) (.node 74467 2 (.node 74443 1 .leaf .leaf) .leaf)) (.node 74523 2 (.node 74499 1 (.node 74495 2 .leaf .leaf) .leaf) (.node 74551 2 (.node 74527 1 .leaf .leaf) .leaf)))) (.node 74723 1 (.node 74639 1 (.node 74607 2 (.node 74583 1 (.node 74579 2 .leaf .leaf) .leaf) (.node 74635 2 (.node 74611 1 .leaf .leaf) .leaf)) (.node 74691 2 (.node 74667 1 (.node 74663 2 .leaf .leaf) .leaf) (.node 74719 2 (.node 74695 1 .leaf .leaf) .leaf))) (.node 74807 1 (.node 74775 2 (.node 74751 1 (.node 74747 2 .leaf .leaf) .leaf) (.node 74803 2 (.node 74779 1 .leaf .leaf) .leaf)) (.node 74859 2 (.node 74835 1 (.node 74831 2 .leaf .leaf) .leaf) (.node 74887 2 (.node 74863 1 .leaf .leaf) .leaf))))) (.node 75227 1 (.node 75059 1 (.node 74975 1 (.node 74943 2 (.node 74919 1 (.node 74915 2 .leaf .leaf) .leaf) (.node 74971 2 (.node 74947 1 .leaf .leaf) .leaf)) (.node 75027 2 (.node 75003 1 (.node 74999 2 .leaf .leaf) .leaf) (.node 75055 2 (.node 75031 1 .leaf .leaf) .leaf))) (.node 75143 1 (.node 75111 2 (.node 75087 1 (.node 75083 2 .leaf .leaf) .leaf) (.node 75139 2 (.node 75115 1 .leaf .leaf) .leaf)) (.node 75195 2 (.node 75171 1 (.node 75167 2 .leaf .leaf) .leaf) (.node 75223 2 (.node 75199 1 .leaf .leaf) .leaf)))) (.node 75395 1 (.node 75311 1 (.node 75279 2 (.node 75255 1 (.node 75251 2 .leaf .leaf) .leaf) (.node 75307 2 (.node 75283 1 .leaf .leaf) .leaf)) (.node 75363 2 (.node 75339 1 (.node 75335 2 .leaf .leaf) .leaf) (.node 75391 2 (.node 75367 1 .leaf .leaf) .leaf))) (.node 75479 1 (.node 75447 2 (.node 75423 1 (.node 75419 2 .leaf .leaf) .leaf) (.node 75475 2 (.node 75451 1 .leaf .leaf) .leaf)) (.node 75531 2 (.node 75507 1 (.node 75503 2 .leaf .leaf) .leaf) (.node 75535 1 .leaf .leaf)))))) (.node 76231 2 (.node 75895 2 (.node 75727 2 (.node 75643 2 (.node 75591 1 (.node 75587 2 (.node 75563 1 .leaf .leaf) .leaf) (.node 75619 1 (.node 75615 2 .leaf .leaf) .leaf)) (.node 75675 1 (.node 75671 2 (.node 75647 1 .leaf .leaf) .leaf) (.node 75703 1 (.node 75699 2 .leaf .leaf) .leaf))) (.node 75811 2 (.node 75759 1 (.node 75755 2 (.node 75731 1 .leaf .leaf) .leaf) (.node 75787 1 (.node 75783 2 .leaf .leaf) .leaf)) (.node 75843 1 (.node 75839 2 (.node 75815 1 .leaf .leaf) .leaf) (.node 75871 1 (.node 75867 2 .leaf .leaf) .leaf)))) (.node 76063 2 (.node 75979 2 (.node 75927 1 (.node 75923 2 (.node 75899 1 .leaf .leaf) .leaf) (.node 75955 1 (.node 75951 2 .leaf .leaf) .leaf)) (.node 76011 1 (.node 76007 2 (.node 75983 1 .leaf .leaf) .leaf) (.node 76039 1 (.node 76035 2 .leaf .leaf) .leaf))) (.node 76147 2 (.node 76095 1 (.node 76091 2 (.node 76067 1 .leaf .leaf) .leaf) (.node 76123 1 (.node 76119 2 .leaf .leaf) .leaf)) (.node 76179 1 (.node 76175 2 (.node 76151 1 .leaf .leaf) .leaf) (.node 76207 1 (.node 76203 2 .leaf .leaf) .leaf))))) (.node 76567 2 (.node 76399 2 (.node 76315 2 (.node 76263 1 (.node 76259 2 (.node 76235 1 .leaf .leaf) .leaf) (.node 76291 1 (.node 76287 2 .leaf .leaf) .leaf)) (.node 76347 1 (.node 76343 2 (.node 76319 1 .leaf .leaf) .leaf) (.node 76375 1 (.node 76371 2 .leaf .leaf) .leaf))) (.node 76483 2 (.node 76431 1 (.node 76427 2 (.node 76403 1 .leaf .leaf) .leaf) (.node 76459 1 (.node 76455 2 .leaf .leaf) .leaf)) (.node 76515 1 (.node 76511 2 (.node 76487 1 .leaf .leaf) .leaf) (.node 76543 1 (.node 76539 2 .leaf .leaf) .leaf)))) (.node 76735 2 (.node 76651 2 (.node 76599 1 (.node 76595 2 (.node 76571 1 .leaf .leaf) .leaf) (.node 76627 1 (.node 76623 2 .leaf .leaf) .leaf)) (.node 76683 1 (.node 76679 2 (.node 76655 1 .leaf .leaf) .leaf) (.node 76711 1 (.node 76707 2 .leaf .leaf) .leaf))) (.node 76819 2 (.node 76767 1 (.node 76763 2 (.node 76739 1 .leaf .leaf) .leaf) (.node 76795 1 (.node 76791 2 .leaf .leaf) .leaf)) (.node 76851 1 (.node 76847 2 (.node 76823 1 .leaf .leaf) .leaf) (.node 76875 2 .leaf .leaf))))))))
private def tnaf3CosmicTree_R_L_R : RankBst := (.node 85023 1 (.node 78223 1 (.node 77551 1 (.node 77215 1 (.node 77047 1 (.node 76963 1 (.node 76931 2 (.node 76907 1 (.node 76903 2 .leaf .leaf) .leaf) (.node 76959 2 (.node 76935 1 .leaf .leaf) .leaf)) (.node 77015 2 (.node 76991 1 (.node 76987 2 .leaf .leaf) .leaf) (.node 77043 2 (.node 77019 1 .leaf .leaf) .leaf))) (.node 77131 1 (.node 77099 2 (.node 77075 1 (.node 77071 2 .leaf .leaf) .leaf) (.node 77127 2 (.node 77103 1 .leaf .leaf) .leaf)) (.node 77183 2 (.node 77159 1 (.node 77155 2 .leaf .leaf) .leaf) (.node 77211 2 (.node 77187 1 .leaf .leaf) .leaf)))) (.node 77383 1 (.node 77299 1 (.node 77267 2 (.node 77243 1 (.node 77239 2 .leaf .leaf) .leaf) (.node 77295 2 (.node 77271 1 .leaf .leaf) .leaf)) (.node 77351 2 (.node 77327 1 (.node 77323 2 .leaf .leaf) .leaf) (.node 77379 2 (.node 77355 1 .leaf .leaf) .leaf))) (.node 77467 1 (.node 77435 2 (.node 77411 1 (.node 77407 2 .leaf .leaf) .leaf) (.node 77463 2 (.node 77439 1 .leaf .leaf) .leaf)) (.node 77519 2 (.node 77495 1 (.node 77491 2 .leaf .leaf) .leaf) (.node 77547 2 (.node 77523 1 .leaf .leaf) .leaf))))) (.node 77887 1 (.node 77719 1 (.node 77635 1 (.node 77603 2 (.node 77579 1 (.node 77575 2 .leaf .leaf) .leaf) (.node 77631 2 (.node 77607 1 .leaf .leaf) .leaf)) (.node 77687 2 (.node 77663 1 (.node 77659 2 .leaf .leaf) .leaf) (.node 77715 2 (.node 77691 1 .leaf .leaf) .leaf))) (.node 77803 1 (.node 77771 2 (.node 77747 1 (.node 77743 2 .leaf .leaf) .leaf) (.node 77799 2 (.node 77775 1 .leaf .leaf) .leaf)) (.node 77855 2 (.node 77831 1 (.node 77827 2 .leaf .leaf) .leaf) (.node 77883 2 (.node 77859 1 .leaf .leaf) .leaf)))) (.node 78055 1 (.node 77971 1 (.node 77939 2 (.node 77915 1 (.node 77911 2 .leaf .leaf) .leaf) (.node 77967 2 (.node 77943 1 .leaf .leaf) .leaf)) (.node 78023 2 (.node 77999 1 (.node 77995 2 .leaf .leaf) .leaf) (.node 78051 2 (.node 78027 1 .leaf .leaf) .leaf))) (.node 78139 1 (.node 78107 2 (.node 78083 1 (.node 78079 2 .leaf .leaf) .leaf) (.node 78135 2 (.node 78111 1 .leaf .leaf) .leaf)) (.node 78191 2 (.node 78167 1 (.node 78163 2 .leaf .leaf) .leaf) (.node 78219 2 (.node 78195 1 .leaf .leaf) .leaf)))))) (.node 83707 1 (.node 78531 1 (.node 78391 1 (.node 78307 1 (.node 78275 2 (.node 78251 1 (.node 78247 2 .leaf .leaf) .leaf) (.node 78303 2 (.node 78279 1 .leaf .leaf) .leaf)) (.node 78359 2 (.node 78335 1 (.node 78331 2 .leaf .leaf) .leaf) (.node 78387 2 (.node 78363 1 .leaf .leaf) .leaf))) (.node 78475 1 (.node 78443 2 (.node 78419 1 (.node 78415 2 .leaf .leaf) .leaf) (.node 78471 2 (.node 78447 1 .leaf .leaf) .leaf)) (.node 78527 2 (.node 78503 1 (.node 78499 2 .leaf .leaf) .leaf) (.node 78530 1 (.node 78528 1 .leaf .leaf) .leaf)))) (.node 83371 1 (.node 83203 3 (.node 83181 1 (.node 83179 2 (.node 83175 5 .leaf .leaf) .leaf) (.node 83187 1 (.node 83185 1 .leaf .leaf) .leaf)) (.node 83287 1 (.node 83259 1 (.node 83231 1 .leaf .leaf) .leaf) (.node 83343 1 (.node 83315 1 .leaf .leaf) .leaf))) (.node 83539 1 (.node 83455 1 (.node 83427 1 (.node 83399 1 .leaf .leaf) .leaf) (.node 83511 1 (.node 83483 1 .leaf .leaf) .leaf)) (.node 83623 1 (.node 83595 1 (.node 83567 1 .leaf .leaf) .leaf) (.node 83679 1 (.node 83651 1 .leaf .leaf) .leaf))))) (.node 84379 1 (.node 84043 1 (.node 83875 1 (.node 83791 1 (.node 83763 1 (.node 83735 1 .leaf .leaf) .leaf) (.node 83847 1 (.node 83819 1 .leaf .leaf) .leaf)) (.node 83959 1 (.node 83931 1 (.node 83903 1 .leaf .leaf) .leaf) (.node 84015 1 (.node 83987 1 .leaf .leaf) .leaf))) (.node 84211 1 (.node 84127 1 (.node 84099 1 (.node 84071 1 .leaf .leaf) .leaf) (.node 84183 1 (.node 84155 1 .leaf .leaf) .leaf)) (.node 84295 1 (.node 84267 1 (.node 84239 1 .leaf .leaf) .leaf) (.node 84351 1 (.node 84323 1 .leaf .leaf) .leaf)))) (.node 84715 1 (.node 84547 1 (.node 84463 1 (.node 84435 1 (.node 84407 1 .leaf .leaf) .leaf) (.node 84519 1 (.node 84491 1 .leaf .leaf) .leaf)) (.node 84631 1 (.node 84603 1 (.node 84575 1 .leaf .leaf) .leaf) (.node 84687 1 (.node 84659 1 .leaf .leaf) .leaf))) (.node 84883 1 (.node 84799 1 (.node 84771 1 (.node 84743 1 .leaf .leaf) .leaf) (.node 84855 1 (.node 84827 1 .leaf .leaf) .leaf)) (.node 84967 1 (.node 84939 1 (.node 84911 1 .leaf .leaf) .leaf) (.node 84995 1 .leaf .leaf))))))) (.node 87683 1 (.node 86367 1 (.node 85695 1 (.node 85359 1 (.node 85191 1 (.node 85107 1 (.node 85079 1 (.node 85051 1 .leaf .leaf) .leaf) (.node 85163 1 (.node 85135 1 .leaf .leaf) .leaf)) (.node 85275 1 (.node 85247 1 (.node 85219 1 .leaf .leaf) .leaf) (.node 85331 1 (.node 85303 1 .leaf .leaf) .leaf))) (.node 85527 1 (.node 85443 1 (.node 85415 1 (.node 85387 1 .leaf .leaf) .leaf) (.node 85499 1 (.node 85471 1 .leaf .leaf) .leaf)) (.node 85611 1 (.node 85583 1 (.node 85555 1 .leaf .leaf) .leaf) (.node 85667 1 (.node 85639 1 .leaf .leaf) .leaf)))) (.node 86031 1 (.node 85863 1 (.node 85779 1 (.node 85751 1 (.node 85723 1 .leaf .leaf) .leaf) (.node 85835 1 (.node 85807 1 .leaf .leaf) .leaf)) (.node 85947 1 (.node 85919 1 (.node 85891 1 .leaf .leaf) .leaf) (.node 86003 1 (.node 85975 1 .leaf .leaf) .leaf))) (.node 86199 1 (.node 86115 1 (.node 86087 1 (.node 86059 1 .leaf .leaf) .leaf) (.node 86171 1 (.node 86143 1 .leaf .leaf) .leaf)) (.node 86283 1 (.node 86255 1 (.node 86227 1 .leaf .leaf) .leaf) (.node 86339 1 (.node 86311 1 .leaf .leaf) .leaf))))) (.node 87039 1 (.node 86703 1 (.node 86535 1 (.node 86451 1 (.node 86423 1 (.node 86395 1 .leaf .leaf) .leaf) (.node 86507 1 (.node 86479 1 .leaf .leaf) .leaf)) (.node 86619 1 (.node 86591 1 (.node 86563 1 .leaf .leaf) .leaf) (.node 86675 1 (.node 86647 1 .leaf .leaf) .leaf))) (.node 86871 1 (.node 86787 1 (.node 86759 1 (.node 86731 1 .leaf .leaf) .leaf) (.node 86843 1 (.node 86815 1 .leaf .leaf) .leaf)) (.node 86955 1 (.node 86927 1 (.node 86899 1 .leaf .leaf) .leaf) (.node 87011 1 (.node 86983 1 .leaf .leaf) .leaf)))) (.node 87375 1 (.node 87207 1 (.node 87123 1 (.node 87095 1 (.node 87067 1 .leaf .leaf) .leaf) (.node 87179 1 (.node 87151 1 .leaf .leaf) .leaf)) (.node 87291 1 (.node 87263 1 (.node 87235 1 .leaf .leaf) .leaf) (.node 87347 1 (.node 87319 1 .leaf .leaf) .leaf))) (.node 87543 1 (.node 87459 1 (.node 87431 1 (.node 87403 1 .leaf .leaf) .leaf) (.node 87515 1 (.node 87487 1 .leaf .leaf) .leaf)) (.node 87627 1 (.node 87599 1 (.node 87571 1 .leaf .leaf) .leaf) (.node 87655 1 .leaf .leaf)))))) (.node 102131 1 (.node 101795 1 (.node 101659 3 (.node 87798 2 (.node 87767 1 (.node 87739 1 (.node 87711 1 .leaf .leaf) .leaf) (.node 87796 5 (.node 87768 1 .leaf .leaf) .leaf)) (.node 97036 1 (.node 92387 1 (.node 87804 2 .leaf .leaf) .leaf) (.node 101655 5 (.node 97064 1 .leaf .leaf) .leaf))) (.node 101711 1 (.node 101667 2 (.node 101665 1 (.node 101661 2 .leaf .leaf) .leaf) (.node 101687 3 (.node 101683 6 .leaf .leaf) .leaf)) (.node 101743 1 (.node 101739 1 (.node 101715 1 .leaf .leaf) .leaf) (.node 101771 1 (.node 101767 1 .leaf .leaf) .leaf)))) (.node 101963 1 (.node 101879 1 (.node 101827 1 (.node 101823 1 (.node 101799 1 .leaf .leaf) .leaf) (.node 101855 1 (.node 101851 1 .leaf .leaf) .leaf)) (.node 101911 1 (.node 101907 1 (.node 101883 1 .leaf .leaf) .leaf) (.node 101939 1 (.node 101935 1 .leaf .leaf) .leaf))) (.node 102047 1 (.node 101995 1 (.node 101991 1 (.node 101967 1 .leaf .leaf) .leaf) (.node 102023 1 (.node 102019 1 .leaf .leaf) .leaf)) (.node 102079 1 (.node 102075 1 (.node 102051 1 .leaf .leaf) .leaf) (.node 102107 1 (.node 102103 1 .leaf .leaf) .leaf))))) (.node 102467 1 (.node 102299 1 (.node 102215 1 (.node 102163 1 (.node 102159 1 (.node 102135 1 .leaf .leaf) .leaf) (.node 102191 1 (.node 102187 1 .leaf .leaf) .leaf)) (.node 102247 1 (.node 102243 1 (.node 102219 1 .leaf .leaf) .leaf) (.node 102275 1 (.node 102271 1 .leaf .leaf) .leaf))) (.node 102383 1 (.node 102331 1 (.node 102327 1 (.node 102303 1 .leaf .leaf) .leaf) (.node 102359 1 (.node 102355 1 .leaf .leaf) .leaf)) (.node 102415 1 (.node 102411 1 (.node 102387 1 .leaf .leaf) .leaf) (.node 102443 1 (.node 102439 1 .leaf .leaf) .leaf)))) (.node 102635 1 (.node 102551 1 (.node 102499 1 (.node 102495 1 (.node 102471 1 .leaf .leaf) .leaf) (.node 102527 1 (.node 102523 1 .leaf .leaf) .leaf)) (.node 102583 1 (.node 102579 1 (.node 102555 1 .leaf .leaf) .leaf) (.node 102611 1 (.node 102607 1 .leaf .leaf) .leaf))) (.node 102719 1 (.node 102667 1 (.node 102663 1 (.node 102639 1 .leaf .leaf) .leaf) (.node 102695 1 (.node 102691 1 .leaf .leaf) .leaf)) (.node 102751 1 (.node 102747 1 (.node 102723 1 .leaf .leaf) .leaf) (.node 102775 1 .leaf .leaf))))))))
private def tnaf3CosmicTree_R_L : RankBst := (.node 76879 1 tnaf3CosmicTree_R_L_L tnaf3CosmicTree_R_L_R)
private def tnaf3CosmicTree_R_R_L : RankBst := (.node 105463 1 (.node 104123 1 (.node 103451 1 (.node 103115 1 (.node 102947 1 (.node 102863 1 (.node 102831 1 (.node 102807 1 (.node 102803 1 .leaf .leaf) .leaf) (.node 102859 1 (.node 102835 1 .leaf .leaf) .leaf)) (.node 102915 1 (.node 102891 1 (.node 102887 1 .leaf .leaf) .leaf) (.node 102943 1 (.node 102919 1 .leaf .leaf) .leaf))) (.node 103031 1 (.node 102999 1 (.node 102975 1 (.node 102971 1 .leaf .leaf) .leaf) (.node 103027 1 (.node 103003 1 .leaf .leaf) .leaf)) (.node 103083 1 (.node 103059 1 (.node 103055 1 .leaf .leaf) .leaf) (.node 103111 1 (.node 103087 1 .leaf .leaf) .leaf)))) (.node 103283 1 (.node 103199 1 (.node 103167 1 (.node 103143 1 (.node 103139 1 .leaf .leaf) .leaf) (.node 103195 1 (.node 103171 1 .leaf .leaf) .leaf)) (.node 103251 1 (.node 103227 1 (.node 103223 1 .leaf .leaf) .leaf) (.node 103279 1 (.node 103255 1 .leaf .leaf) .leaf))) (.node 103367 1 (.node 103335 1 (.node 103311 1 (.node 103307 1 .leaf .leaf) .leaf) (.node 103363 1 (.node 103339 1 .leaf .leaf) .leaf)) (.node 103419 1 (.node 103395 1 (.node 103391 1 .leaf .leaf) .leaf) (.node 103447 1 (.node 103423 1 .leaf .leaf) .leaf))))) (.node 103787 1 (.node 103619 1 (.node 103535 1 (.node 103503 1 (.node 103479 1 (.node 103475 1 .leaf .leaf) .leaf) (.node 103531 1 (.node 103507 1 .leaf .leaf) .leaf)) (.node 103587 1 (.node 103563 1 (.node 103559 1 .leaf .leaf) .leaf) (.node 103615 1 (.node 103591 1 .leaf .leaf) .leaf))) (.node 103703 1 (.node 103671 1 (.node 103647 1 (.node 103643 1 .leaf .leaf) .leaf) (.node 103699 1 (.node 103675 1 .leaf .leaf) .leaf)) (.node 103755 1 (.node 103731 1 (.node 103727 1 .leaf .leaf) .leaf) (.node 103783 1 (.node 103759 1 .leaf .leaf) .leaf)))) (.node 103955 1 (.node 103871 1 (.node 103839 1 (.node 103815 1 (.node 103811 1 .leaf .leaf) .leaf) (.node 103867 1 (.node 103843 1 .leaf .leaf) .leaf)) (.node 103923 1 (.node 103899 1 (.node 103895 1 .leaf .leaf) .leaf) (.node 103951 1 (.node 103927 1 .leaf .leaf) .leaf))) (.node 104039 1 (.node 104007 1 (.node 103983 1 (.node 103979 1 .leaf .leaf) .leaf) (.node 104035 1 (.node 104011 1 .leaf .leaf) .leaf)) (.node 104091 1 (.node 104067 1 (.node 104063 1 .leaf .leaf) .leaf) (.node 104119 1 (.node 104095 1 .leaf .leaf) .leaf)))))) (.node 104795 1 (.node 104459 1 (.node 104291 1 (.node 104207 1 (.node 104175 1 (.node 104151 1 (.node 104147 1 .leaf .leaf) .leaf) (.node 104203 1 (.node 104179 1 .leaf .leaf) .leaf)) (.node 104259 1 (.node 104235 1 (.node 104231 1 .leaf .leaf) .leaf) (.node 104287 1 (.node 104263 1 .leaf .leaf) .leaf))) (.node 104375 1 (.node 104343 1 (.node 104319 1 (.node 104315 1 .leaf .leaf) .leaf) (.node 104371 1 (.node 104347 1 .leaf .leaf) .leaf)) (.node 104427 1 (.node 104403 1 (.node 104399 1 .leaf .leaf) .leaf) (.node 104455 1 (.node 104431 1 .leaf .leaf) .leaf)))) (.node 104627 1 (.node 104543 1 (.node 104511 1 (.node 104487 1 (.node 104483 1 .leaf .leaf) .leaf) (.node 104539 1 (.node 104515 1 .leaf .leaf) .leaf)) (.node 104595 1 (.node 104571 1 (.node 104567 1 .leaf .leaf) .leaf) (.node 104623 1 (.node 104599 1 .leaf .leaf) .leaf))) (.node 104711 1 (.node 104679 1 (.node 104655 1 (.node 104651 1 .leaf .leaf) .leaf) (.node 104707 1 (.node 104683 1 .leaf .leaf) .leaf)) (.node 104763 1 (.node 104739 1 (.node 104735 1 .leaf .leaf) .leaf) (.node 104791 1 (.node 104767 1 .leaf .leaf) .leaf))))) (.node 105131 1 (.node 104963 1 (.node 104879 1 (.node 104847 1 (.node 104823 1 (.node 104819 1 .leaf .leaf) .leaf) (.node 104875 1 (.node 104851 1 .leaf .leaf) .leaf)) (.node 104931 1 (.node 104907 1 (.node 104903 1 .leaf .leaf) .leaf) (.node 104959 1 (.node 104935 1 .leaf .leaf) .leaf))) (.node 105047 1 (.node 105015 1 (.node 104991 1 (.node 104987 1 .leaf .leaf) .leaf) (.node 105043 1 (.node 105019 1 .leaf .leaf) .leaf)) (.node 105099 1 (.node 105075 1 (.node 105071 1 .leaf .leaf) .leaf) (.node 105127 1 (.node 105103 1 .leaf .leaf) .leaf)))) (.node 105299 1 (.node 105215 1 (.node 105183 1 (.node 105159 1 (.node 105155 1 .leaf .leaf) .leaf) (.node 105211 1 (.node 105187 1 .leaf .leaf) .leaf)) (.node 105267 1 (.node 105243 1 (.node 105239 1 .leaf .leaf) .leaf) (.node 105295 1 (.node 105271 1 .leaf .leaf) .leaf))) (.node 105383 1 (.node 105351 1 (.node 105327 1 (.node 105323 1 .leaf .leaf) .leaf) (.node 105379 1 (.node 105355 1 .leaf .leaf) .leaf)) (.node 105435 1 (.node 105411 1 (.node 105407 1 .leaf .leaf) .leaf) (.node 105439 1 .leaf .leaf))))))) (.node 111763 1 (.node 106135 1 (.node 105799 1 (.node 105631 1 (.node 105547 1 (.node 105495 1 (.node 105491 1 (.node 105467 1 .leaf .leaf) .leaf) (.node 105523 1 (.node 105519 1 .leaf .leaf) .leaf)) (.node 105579 1 (.node 105575 1 (.node 105551 1 .leaf .leaf) .leaf) (.node 105607 1 (.node 105603 1 .leaf .leaf) .leaf))) (.node 105715 1 (.node 105663 1 (.node 105659 1 (.node 105635 1 .leaf .leaf) .leaf) (.node 105691 1 (.node 105687 1 .leaf .leaf) .leaf)) (.node 105747 1 (.node 105743 1 (.node 105719 1 .leaf .leaf) .leaf) (.node 105775 1 (.node 105771 1 .leaf .leaf) .leaf)))) (.node 105967 1 (.node 105883 1 (.node 105831 1 (.node 105827 1 (.node 105803 1 .leaf .leaf) .leaf) (.node 105859 1 (.node 105855 1 .leaf .leaf) .leaf)) (.node 105915 1 (.node 105911 1 (.node 105887 1 .leaf .leaf) .leaf) (.node 105943 1 (.node 105939 1 .leaf .leaf) .leaf))) (.node 106051 1 (.node 105999 1 (.node 105995 1 (.node 105971 1 .leaf .leaf) .leaf) (.node 106027 1 (.node 106023 1 .leaf .leaf) .leaf)) (.node 106083 1 (.node 106079 1 (.node 106055 1 .leaf .leaf) .leaf) (.node 106111 1 (.node 106107 1 .leaf .leaf) .leaf))))) (.node 111119 1 (.node 110895 6 (.node 106219 1 (.node 106167 1 (.node 106163 1 (.node 106139 1 .leaf .leaf) .leaf) (.node 106195 1 (.node 106191 1 .leaf .leaf) .leaf)) (.node 106248 1 (.node 106247 1 (.node 106223 1 .leaf .leaf) .leaf) (.node 106251 1 (.node 106250 1 .leaf .leaf) .leaf))) (.node 110951 1 (.node 110905 1 (.node 110901 4 (.node 110899 2 .leaf .leaf) .leaf) (.node 110923 11 (.node 110907 3 .leaf .leaf) .leaf)) (.node 111035 1 (.node 111007 1 (.node 110979 1 .leaf .leaf) .leaf) (.node 111091 1 (.node 111063 1 .leaf .leaf) .leaf)))) (.node 111455 1 (.node 111287 1 (.node 111203 1 (.node 111175 1 (.node 111147 1 .leaf .leaf) .leaf) (.node 111259 1 (.node 111231 1 .leaf .leaf) .leaf)) (.node 111371 1 (.node 111343 1 (.node 111315 1 .leaf .leaf) .leaf) (.node 111427 1 (.node 111399 1 .leaf .leaf) .leaf))) (.node 111623 1 (.node 111539 1 (.node 111511 1 (.node 111483 1 .leaf .leaf) .leaf) (.node 111595 1 (.node 111567 1 .leaf .leaf) .leaf)) (.node 111707 1 (.node 111679 1 (.node 111651 1 .leaf .leaf) .leaf) (.node 111735 1 .leaf .leaf)))))) (.node 113107 1 (.node 112435 1 (.node 112099 1 (.node 111931 1 (.node 111847 1 (.node 111819 1 (.node 111791 1 .leaf .leaf) .leaf) (.node 111903 1 (.node 111875 1 .leaf .leaf) .leaf)) (.node 112015 1 (.node 111987 1 (.node 111959 1 .leaf .leaf) .leaf) (.node 112071 1 (.node 112043 1 .leaf .leaf) .leaf))) (.node 112267 1 (.node 112183 1 (.node 112155 1 (.node 112127 1 .leaf .leaf) .leaf) (.node 112239 1 (.node 112211 1 .leaf .leaf) .leaf)) (.node 112351 1 (.node 112323 1 (.node 112295 1 .leaf .leaf) .leaf) (.node 112407 1 (.node 112379 1 .leaf .leaf) .leaf)))) (.node 112771 1 (.node 112603 1 (.node 112519 1 (.node 112491 1 (.node 112463 1 .leaf .leaf) .leaf) (.node 112575 1 (.node 112547 1 .leaf .leaf) .leaf)) (.node 112687 1 (.node 112659 1 (.node 112631 1 .leaf .leaf) .leaf) (.node 112743 1 (.node 112715 1 .leaf .leaf) .leaf))) (.node 112939 1 (.node 112855 1 (.node 112827 1 (.node 112799 1 .leaf .leaf) .leaf) (.node 112911 1 (.node 112883 1 .leaf .leaf) .leaf)) (.node 113023 1 (.node 112995 1 (.node 112967 1 .leaf .leaf) .leaf) (.node 113079 1 (.node 113051 1 .leaf .leaf) .leaf))))) (.node 113779 1 (.node 113443 1 (.node 113275 1 (.node 113191 1 (.node 113163 1 (.node 113135 1 .leaf .leaf) .leaf) (.node 113247 1 (.node 113219 1 .leaf .leaf) .leaf)) (.node 113359 1 (.node 113331 1 (.node 113303 1 .leaf .leaf) .leaf) (.node 113415 1 (.node 113387 1 .leaf .leaf) .leaf))) (.node 113611 1 (.node 113527 1 (.node 113499 1 (.node 113471 1 .leaf .leaf) .leaf) (.node 113583 1 (.node 113555 1 .leaf .leaf) .leaf)) (.node 113695 1 (.node 113667 1 (.node 113639 1 .leaf .leaf) .leaf) (.node 113751 1 (.node 113723 1 .leaf .leaf) .leaf)))) (.node 114115 1 (.node 113947 1 (.node 113863 1 (.node 113835 1 (.node 113807 1 .leaf .leaf) .leaf) (.node 113919 1 (.node 113891 1 .leaf .leaf) .leaf)) (.node 114031 1 (.node 114003 1 (.node 113975 1 .leaf .leaf) .leaf) (.node 114087 1 (.node 114059 1 .leaf .leaf) .leaf))) (.node 114283 1 (.node 114199 1 (.node 114171 1 (.node 114143 1 .leaf .leaf) .leaf) (.node 114255 1 (.node 114227 1 .leaf .leaf) .leaf)) (.node 114367 1 (.node 114339 1 (.node 114311 1 .leaf .leaf) .leaf) (.node 114395 1 .leaf .leaf))))))))
private def tnaf3CosmicTree_R_R_R : RankBst := (.node 117562 1 (.node 116244 1 (.node 115574 1 (.node 115095 1 (.node 114759 1 (.node 114591 1 (.node 114507 1 (.node 114479 1 (.node 114451 1 .leaf .leaf) .leaf) (.node 114563 1 (.node 114535 1 .leaf .leaf) .leaf)) (.node 114675 1 (.node 114647 1 (.node 114619 1 .leaf .leaf) .leaf) (.node 114731 1 (.node 114703 1 .leaf .leaf) .leaf))) (.node 114927 1 (.node 114843 1 (.node 114815 1 (.node 114787 1 .leaf .leaf) .leaf) (.node 114899 1 (.node 114871 1 .leaf .leaf) .leaf)) (.node 115011 1 (.node 114983 1 (.node 114955 1 .leaf .leaf) .leaf) (.node 115067 1 (.node 115039 1 .leaf .leaf) .leaf)))) (.node 115431 1 (.node 115263 1 (.node 115179 1 (.node 115151 1 (.node 115123 1 .leaf .leaf) .leaf) (.node 115235 1 (.node 115207 1 .leaf .leaf) .leaf)) (.node 115347 1 (.node 115319 1 (.node 115291 1 .leaf .leaf) .leaf) (.node 115403 1 (.node 115375 1 .leaf .leaf) .leaf))) (.node 115522 2 (.node 115488 1 (.node 115487 1 (.node 115459 1 .leaf .leaf) .leaf) (.node 115518 4 (.node 115516 4 .leaf .leaf) .leaf)) (.node 115546 1 (.node 115544 1 (.node 115524 1 .leaf .leaf) .leaf) (.node 115572 1 (.node 115552 3 .leaf .leaf) .leaf))))) (.node 115910 1 (.node 115742 1 (.node 115658 1 (.node 115628 1 (.node 115602 1 (.node 115600 1 .leaf .leaf) .leaf) (.node 115656 1 (.node 115630 1 .leaf .leaf) .leaf)) (.node 115712 1 (.node 115686 1 (.node 115684 1 .leaf .leaf) .leaf) (.node 115740 1 (.node 115714 1 .leaf .leaf) .leaf))) (.node 115826 1 (.node 115796 1 (.node 115770 1 (.node 115768 1 .leaf .leaf) .leaf) (.node 115824 1 (.node 115798 1 .leaf .leaf) .leaf)) (.node 115880 1 (.node 115854 1 (.node 115852 1 .leaf .leaf) .leaf) (.node 115908 1 (.node 115882 1 .leaf .leaf) .leaf)))) (.node 116078 1 (.node 115994 1 (.node 115964 1 (.node 115938 1 (.node 115936 1 .leaf .leaf) .leaf) (.node 115992 1 (.node 115966 1 .leaf .leaf) .leaf)) (.node 116048 1 (.node 116022 1 (.node 116020 1 .leaf .leaf) .leaf) (.node 116076 1 (.node 116050 1 .leaf .leaf) .leaf))) (.node 116162 1 (.node 116132 1 (.node 116106 1 (.node 116104 1 .leaf .leaf) .leaf) (.node 116160 1 (.node 116134 1 .leaf .leaf) .leaf)) (.node 116216 1 (.node 116190 1 (.node 116188 1 .leaf .leaf) .leaf) (.node 116218 1 .leaf .leaf)))))) (.node 116916 1 (.node 116580 1 (.node 116412 1 (.node 116328 1 (.node 116274 1 (.node 116272 1 (.node 116246 1 .leaf .leaf) .leaf) (.node 116302 1 (.node 116300 1 .leaf .leaf) .leaf)) (.node 116358 1 (.node 116356 1 (.node 116330 1 .leaf .leaf) .leaf) (.node 116386 1 (.node 116384 1 .leaf .leaf) .leaf))) (.node 116496 1 (.node 116442 1 (.node 116440 1 (.node 116414 1 .leaf .leaf) .leaf) (.node 116470 1 (.node 116468 1 .leaf .leaf) .leaf)) (.node 116526 1 (.node 116524 1 (.node 116498 1 .leaf .leaf) .leaf) (.node 116554 1 (.node 116552 1 .leaf .leaf) .leaf)))) (.node 116748 1 (.node 116664 1 (.node 116610 1 (.node 116608 1 (.node 116582 1 .leaf .leaf) .leaf) (.node 116638 1 (.node 116636 1 .leaf .leaf) .leaf)) (.node 116694 1 (.node 116692 1 (.node 116666 1 .leaf .leaf) .leaf) (.node 116722 1 (.node 116720 1 .leaf .leaf) .leaf))) (.node 116832 1 (.node 116778 1 (.node 116776 1 (.node 116750 1 .leaf .leaf) .leaf) (.node 116806 1 (.node 116804 1 .leaf .leaf) .leaf)) (.node 116862 1 (.node 116860 1 (.node 116834 1 .leaf .leaf) .leaf) (.node 116890 1 (.node 116888 1 .leaf .leaf) .leaf))))) (.node 117252 1 (.node 117084 1 (.node 117000 1 (.node 116946 1 (.node 116944 1 (.node 116918 1 .leaf .leaf) .leaf) (.node 116974 1 (.node 116972 1 .leaf .leaf) .leaf)) (.node 117030 1 (.node 117028 1 (.node 117002 1 .leaf .leaf) .leaf) (.node 117058 1 (.node 117056 1 .leaf .leaf) .leaf))) (.node 117168 1 (.node 117114 1 (.node 117112 1 (.node 117086 1 .leaf .leaf) .leaf) (.node 117142 1 (.node 117140 1 .leaf .leaf) .leaf)) (.node 117198 1 (.node 117196 1 (.node 117170 1 .leaf .leaf) .leaf) (.node 117226 1 (.node 117224 1 .leaf .leaf) .leaf)))) (.node 117420 1 (.node 117336 1 (.node 117282 1 (.node 117280 1 (.node 117254 1 .leaf .leaf) .leaf) (.node 117310 1 (.node 117308 1 .leaf .leaf) .leaf)) (.node 117366 1 (.node 117364 1 (.node 117338 1 .leaf .leaf) .leaf) (.node 117394 1 (.node 117392 1 .leaf .leaf) .leaf))) (.node 117504 1 (.node 117450 1 (.node 117448 1 (.node 117422 1 .leaf .leaf) .leaf) (.node 117478 1 (.node 117476 1 .leaf .leaf) .leaf)) (.node 117534 1 (.node 117532 1 (.node 117506 1 .leaf .leaf) .leaf) (.node 117560 1 .leaf .leaf))))))) (.node 118904 1 (.node 118234 1 (.node 117898 1 (.node 117730 1 (.node 117646 1 (.node 117616 1 (.node 117590 1 (.node 117588 1 .leaf .leaf) .leaf) (.node 117644 1 (.node 117618 1 .leaf .leaf) .leaf)) (.node 117700 1 (.node 117674 1 (.node 117672 1 .leaf .leaf) .leaf) (.node 117728 1 (.node 117702 1 .leaf .leaf) .leaf))) (.node 117814 1 (.node 117784 1 (.node 117758 1 (.node 117756 1 .leaf .leaf) .leaf) (.node 117812 1 (.node 117786 1 .leaf .leaf) .leaf)) (.node 117868 1 (.node 117842 1 (.node 117840 1 .leaf .leaf) .leaf) (.node 117896 1 (.node 117870 1 .leaf .leaf) .leaf)))) (.node 118066 1 (.node 117982 1 (.node 117952 1 (.node 117926 1 (.node 117924 1 .leaf .leaf) .leaf) (.node 117980 1 (.node 117954 1 .leaf .leaf) .leaf)) (.node 118036 1 (.node 118010 1 (.node 118008 1 .leaf .leaf) .leaf) (.node 118064 1 (.node 118038 1 .leaf .leaf) .leaf))) (.node 118150 1 (.node 118120 1 (.node 118094 1 (.node 118092 1 .leaf .leaf) .leaf) (.node 118148 1 (.node 118122 1 .leaf .leaf) .leaf)) (.node 118204 1 (.node 118178 1 (.node 118176 1 .leaf .leaf) .leaf) (.node 118232 1 (.node 118206 1 .leaf .leaf) .leaf))))) (.node 118570 1 (.node 118402 1 (.node 118318 1 (.node 118288 1 (.node 118262 1 (.node 118260 1 .leaf .leaf) .leaf) (.node 118316 1 (.node 118290 1 .leaf .leaf) .leaf)) (.node 118372 1 (.node 118346 1 (.node 118344 1 .leaf .leaf) .leaf) (.node 118400 1 (.node 118374 1 .leaf .leaf) .leaf))) (.node 118486 1 (.node 118456 1 (.node 118430 1 (.node 118428 1 .leaf .leaf) .leaf) (.node 118484 1 (.node 118458 1 .leaf .leaf) .leaf)) (.node 118540 1 (.node 118514 1 (.node 118512 1 .leaf .leaf) .leaf) (.node 118568 1 (.node 118542 1 .leaf .leaf) .leaf)))) (.node 118738 1 (.node 118654 1 (.node 118624 1 (.node 118598 1 (.node 118596 1 .leaf .leaf) .leaf) (.node 118652 1 (.node 118626 1 .leaf .leaf) .leaf)) (.node 118708 1 (.node 118682 1 (.node 118680 1 .leaf .leaf) .leaf) (.node 118736 1 (.node 118710 1 .leaf .leaf) .leaf))) (.node 118822 1 (.node 118792 1 (.node 118766 1 (.node 118764 1 .leaf .leaf) .leaf) (.node 118820 1 (.node 118794 1 .leaf .leaf) .leaf)) (.node 118876 1 (.node 118850 1 (.node 118848 1 .leaf .leaf) .leaf) (.node 118878 1 .leaf .leaf)))))) (.node 119576 1 (.node 119240 1 (.node 119072 1 (.node 118988 1 (.node 118934 1 (.node 118932 1 (.node 118906 1 .leaf .leaf) .leaf) (.node 118962 1 (.node 118960 1 .leaf .leaf) .leaf)) (.node 119018 1 (.node 119016 1 (.node 118990 1 .leaf .leaf) .leaf) (.node 119046 1 (.node 119044 1 .leaf .leaf) .leaf))) (.node 119156 1 (.node 119102 1 (.node 119100 1 (.node 119074 1 .leaf .leaf) .leaf) (.node 119130 1 (.node 119128 1 .leaf .leaf) .leaf)) (.node 119186 1 (.node 119184 1 (.node 119158 1 .leaf .leaf) .leaf) (.node 119214 1 (.node 119212 1 .leaf .leaf) .leaf)))) (.node 119408 1 (.node 119324 1 (.node 119270 1 (.node 119268 1 (.node 119242 1 .leaf .leaf) .leaf) (.node 119298 1 (.node 119296 1 .leaf .leaf) .leaf)) (.node 119354 1 (.node 119352 1 (.node 119326 1 .leaf .leaf) .leaf) (.node 119382 1 (.node 119380 1 .leaf .leaf) .leaf))) (.node 119492 1 (.node 119438 1 (.node 119436 1 (.node 119410 1 .leaf .leaf) .leaf) (.node 119466 1 (.node 119464 1 .leaf .leaf) .leaf)) (.node 119522 1 (.node 119520 1 (.node 119494 1 .leaf .leaf) .leaf) (.node 119550 1 (.node 119548 1 .leaf .leaf) .leaf))))) (.node 119912 1 (.node 119744 1 (.node 119660 1 (.node 119606 1 (.node 119604 1 (.node 119578 1 .leaf .leaf) .leaf) (.node 119634 1 (.node 119632 1 .leaf .leaf) .leaf)) (.node 119690 1 (.node 119688 1 (.node 119662 1 .leaf .leaf) .leaf) (.node 119718 1 (.node 119716 1 .leaf .leaf) .leaf))) (.node 119828 1 (.node 119774 1 (.node 119772 1 (.node 119746 1 .leaf .leaf) .leaf) (.node 119802 1 (.node 119800 1 .leaf .leaf) .leaf)) (.node 119858 1 (.node 119856 1 (.node 119830 1 .leaf .leaf) .leaf) (.node 119886 1 (.node 119884 1 .leaf .leaf) .leaf)))) (.node 120080 1 (.node 119996 1 (.node 119942 1 (.node 119940 1 (.node 119914 1 .leaf .leaf) .leaf) (.node 119970 1 (.node 119968 1 .leaf .leaf) .leaf)) (.node 120026 1 (.node 120024 1 (.node 119998 1 .leaf .leaf) .leaf) (.node 120054 1 (.node 120052 1 .leaf .leaf) .leaf))) (.node 124756 7 (.node 120108 1 (.node 120107 1 (.node 120082 1 .leaf .leaf) .leaf) (.node 120111 1 (.node 120110 1 .leaf .leaf) .leaf)) (.node 124784 16 (.node 124762 2 (.node 124758 10 .leaf .leaf) .leaf) (.node 124790 1 .leaf .leaf))))))))
private def tnaf3CosmicTree_R_R : RankBst := (.node 114423 1 tnaf3CosmicTree_R_R_L tnaf3CosmicTree_R_R_R)
private def tnaf3CosmicTree_R : RankBst := (.node 102779 1 tnaf3CosmicTree_R_L tnaf3CosmicTree_R_R)
private def tnaf3CosmicTree : RankBst := (.node 69322 1 tnaf3CosmicTree_L tnaf3CosmicTree_R)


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

private theorem tnaf3_cosmic_max_ok : tnaf3CosmicTree.maxLe 18 = true := by exact rfl

-- 18 individual parallel `d₀` slices (one per 3-coprime digit in `[-13..13]`!)
private theorem tnaf3_row_m1 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 13 true 1 = true := by exact rfl
private theorem tnaf3_row_p1 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 15 false 1 = true := by exact rfl
private theorem tnaf3_row_m2 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 12 true 2 = true := by exact rfl
private theorem tnaf3_row_p2 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 16 false 2 = true := by exact rfl
private theorem tnaf3_row_m4 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 10 true 4 = true := by exact rfl
private theorem tnaf3_row_p4 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 18 false 4 = true := by exact rfl
private theorem tnaf3_row_m5 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 9 true 5 = true := by exact rfl
private theorem tnaf3_row_p5 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 19 false 5 = true := by exact rfl
private theorem tnaf3_row_m7 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 7 true 7 = true := by exact rfl
private theorem tnaf3_row_p7 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 21 false 7 = true := by exact rfl
private theorem tnaf3_row_m8 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 6 true 8 = true := by exact rfl
private theorem tnaf3_row_p8 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 22 false 8 = true := by exact rfl
private theorem tnaf3_row_m10 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 4 true 10 = true := by exact rfl
private theorem tnaf3_row_p10 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 24 false 10 = true := by exact rfl
private theorem tnaf3_row_m11 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 3 true 11 = true := by exact rfl
private theorem tnaf3_row_p11 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 25 false 11 = true := by exact rfl
private theorem tnaf3_row_m13 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 1 true 13 = true := by exact rfl
private theorem tnaf3_row_p13 : checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree 27 false 13 = true := by exact rfl

private theorem tnaf3_cosmic_rows_ok :
    tCheckCop3Dig 3 (checkTnafTwoRowNat 3 167 256 tnaf3CosmicTree) = true := by
  unfold tCheckCop3Dig; dsimp only
  refine checkRange_of_forall fun k hlo hhi => ?_
  match k with
  | 0 => omega
  | 1 => simp [tnaf3_row_m1, tnaf3_row_p1]
  | 2 => simp [tnaf3_row_m2, tnaf3_row_p2]
  | 3 => rfl
  | 4 => simp [tnaf3_row_m4, tnaf3_row_p4]
  | 5 => simp [tnaf3_row_m5, tnaf3_row_p5]
  | 6 => rfl
  | 7 => simp [tnaf3_row_m7, tnaf3_row_p7]
  | 8 => simp [tnaf3_row_m8, tnaf3_row_p8]
  | 9 => rfl
  | 10 => simp [tnaf3_row_m10, tnaf3_row_p10]
  | 11 => simp [tnaf3_row_m11, tnaf3_row_p11]
  | 12 => rfl
  | 13 => simp [tnaf3_row_m13, tnaf3_row_p13]
  | _ + 14 => omega

/-- **256-Bit Cosmic-Drop (`v ≤ 256`, `2^{256} ≈ 1.158 × 10^{77}`) `3`-Coprime `tNAF_3 W ≤ 2` Global Escape (`≤ 19` steps!)**. -/
theorem tnaf3_cosmic256_cop3_global_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) (h3 : x % 3 ≠ 0) :
    ∃ i ≤ 19,
      syracuseIter i x = 1 ∨
      3 ≤ tnafWeight 3 (syracuseIter i x : ℤ) ∨
      257 ≤ syracuseVal (syracuseIter i x) :=
  tnaf_bwd_escape_of_step_cop3 (w := 3) (C := 167) (W := 2) (Vmax := 256) (M := 18)
    (by decide) (by decide) tnaf3_cosmic_max_ok
    (checkTnafTwoNat_sound (by decide) (by decide) (by decide) tnaf3_cosmic_rows_ok) hodd hgt h3

/-- **256-Bit Cosmic-Drop (`v ≤ 256`, `2^{256} ≈ 1.158 × 10^{77}`) All-Odd `tNAF_3 W ≤ 2` Global Escape (`≤ 20` steps!)**. -/
theorem tnaf3_cosmic256_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 20,
      syracuseIter i x = 1 ∨
      3 ≤ tnafWeight 3 (syracuseIter i x : ℤ) ∨
      257 ≤ syracuseVal (syracuseIter i x) :=
  tnaf_bwd_escape_of_step (w := 3) (C := 167) (W := 2) (Vmax := 256) (M := 18)
    (by decide) (by decide) tnaf3_cosmic_max_ok
    (checkTnafTwoNat_sound (by decide) (by decide) (by decide) tnaf3_cosmic_rows_ok) hodd hgt

/-- **256-Bit Cosmic-Drop ALL-`K` Nontrivial Cycle Rigidity (`∀ K ≥ 1`, ZERO Baker/Sieves/PNT!)**:
EVERY nontrivial `3x + 1` cycle MUST either attain `tnafWeight 3 ≥ 3` OR take a 257-bit cosmic drop
`syracuseVal ≥ 257` (`2^{v_j} ≥ 2^{257} > 2.315 × 10^{77}`!)! -/
theorem tnaf3_cosmic256_all_K_cycle_rigidity {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    (∃ j < K, 3 ≤ tnafWeight 3 (syracuseIter j n₀ : ℤ)) ∨
    (∃ j < K, 257 ≤ syracuseVal (syracuseIter j n₀)) :=
  all_K_cycle_of_tnaf_bwd_escape (w := 3) (W := 2) (Vmax := 256) (M := 18)
    (fun _ h1 h2 => tnaf3_cosmic256_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

-- === Double Exact Attained Minimax Witnesses (`x = 257` → `19` on `3 ∤ x`, `x = 171` → `20` on All Odd `x > 1`!) ===

private def checkT3Stay : ℕ → ℕ → Bool
  | 0, x => decide (3 ≤ tnafWeightNatAux 13 27 x x)
  | k + 1, x =>
    decide (1 < x) && decide (tnafWeightNatAux 13 27 x x ≤ 2) &&
    decide (syracuseVal x ≤ 256) && checkT3Stay k (syracuseStep x)

private theorem checkT3Stay_sound :
    ∀ (k x : ℕ), checkT3Stay k x = true →
      3 ≤ tnafWeight 3 (syracuseIter k x : ℤ) ∧
      ∀ i < k, 1 < syracuseIter i x ∧ tnafWeight 3 (syracuseIter i x : ℤ) ≤ 2 ∧
        syracuseVal (syracuseIter i x) ≤ 256 := by
  intro k; induction k with
  | zero =>
    intro x h
    simp only [checkT3Stay, decide_eq_true_eq] at h
    have hweq := tnafWeightNatAux_eq 3 x x
    exact ⟨by change 3 ≤ tnafWeightAux 3 x (x : ℤ); rw [← hweq]; exact h, fun i hi => by omega⟩
  | succ k ih =>
    intro x h
    simp only [checkT3Stay, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := ih (syracuseStep x) h.2
    have hstep_eq : ∀ j, syracuseIter (j + 1) x = syracuseIter j (syracuseStep x) := fun j => by
      rw [syracuseIter_add j 1 x]; rfl
    refine ⟨by rw [hstep_eq k]; exact h1, ?_⟩
    intro i hi
    cases i with
    | zero =>
      have hweq := tnafWeightNatAux_eq 3 x x
      exact ⟨h.1.1.1, by change tnafWeightAux 3 x (x : ℤ) ≤ 2; rw [← hweq]; exact h.1.1.2, h.1.2⟩
    | succ j =>
      rw [hstep_eq j]; exact h2 j (by omega)

private theorem tnaf3_stay_257_ok : checkT3Stay 19 257 = true := rfl
private theorem tnaf3_stay_171_ok : checkT3Stay 20 171 = true := rfl

/-- **Exact Sharp Minimax Witness 1 (`x = 257`, `3 ∤ 257`, `19` Steps)**:
`257` stays in `{x > 1 : tNAF_3 ≤ 2 ∧ v ≤ 256}` for ALL `19` indices `i = 0..18` and escapes at `i = 19` (`593`)! -/
theorem tnaf3_minimax_witness_257 :
    257 % 2 = 1 ∧ 1 < 257 ∧ 257 % 3 ≠ 0 ∧
    3 ≤ tnafWeight 3 (syracuseIter 19 257 : ℤ) ∧
    ∀ i < 19, 1 < syracuseIter i 257 ∧ tnafWeight 3 (syracuseIter i 257 : ℤ) ≤ 2 ∧
      syracuseVal (syracuseIter i 257) ≤ 256 :=
  ⟨by decide, by decide, by decide, checkT3Stay_sound 19 257 tnaf3_stay_257_ok⟩

/-- **Exact Sharp Minimax Witness 2 (`x = 171 = 3 * 57`, `syracuseStep 171 = 257`, `20` Steps)**:
`171` stays in `{x > 1 : tNAF_3 ≤ 2 ∧ v ≤ 256}` for ALL `20` indices `i = 0..19` and escapes at `i = 20` (`593`)! -/
theorem tnaf3_minimax_witness_171 :
    171 % 2 = 1 ∧ 1 < 171 ∧
    3 ≤ tnafWeight 3 (syracuseIter 20 171 : ℤ) ∧
    ∀ i < 20, 1 < syracuseIter i 171 ∧ tnafWeight 3 (syracuseIter i 171 : ℤ) ≤ 2 ∧
      syracuseVal (syracuseIter i 171) ≤ 256 :=
  ⟨by decide, by decide, checkT3Stay_sound 20 171 tnaf3_stay_171_ok⟩

/-- **DOUBLE EXACT SHARP MINIMAX ESCAPE TIME THEOREM (`tNAF_3 W ≤ 2`, `v ≤ 256`)**:
1. Over ALL `3`-coprime odd integers `x > 1`, **`19`** is the EXACT tight minimax escape time (attained at `x = 257`)!
2. Over ALL odd integers `x > 1`, **`20`** is the EXACT tight minimax escape time (attained at `x = 171`)! -/
theorem tnaf3_cosmic256_double_exact_minimax_escape_times :
    ((∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 → ∃ i ≤ 19,
        syracuseIter i x = 1 ∨ 3 ≤ tnafWeight 3 (syracuseIter i x : ℤ) ∨ 257 ≤ syracuseVal (syracuseIter i x)) ∧
     (∀ B < 19, ¬ (∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 → ∃ i ≤ B,
        syracuseIter i x = 1 ∨ 3 ≤ tnafWeight 3 (syracuseIter i x : ℤ) ∨ 257 ≤ syracuseVal (syracuseIter i x)))) ∧
    ((∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 20,
        syracuseIter i x = 1 ∨ 3 ≤ tnafWeight 3 (syracuseIter i x : ℤ) ∨ 257 ≤ syracuseVal (syracuseIter i x)) ∧
     (∀ B < 20, ¬ (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ B,
        syracuseIter i x = 1 ∨ 3 ≤ tnafWeight 3 (syracuseIter i x : ℤ) ∨ 257 ≤ syracuseVal (syracuseIter i x)))) := by
  refine ⟨⟨fun _ h1 h2 h3 => tnaf3_cosmic256_cop3_global_escape h1 h2 h3, ?_⟩,
          ⟨fun _ h1 h2 => tnaf3_cosmic256_global_all_orbit_escape h1 h2, ?_⟩⟩
  · intro B hB hall
    obtain ⟨hodd, hgt, h3, _, hstay⟩ := tnaf3_minimax_witness_257
    obtain ⟨i, hiB, hres⟩ := hall 257 hodd hgt h3
    obtain ⟨hgt_i, hwt_i, hv_i⟩ := hstay i (by omega)
    rcases hres with h1 | h3w | hv257 <;> omega
  · intro B hB hall
    obtain ⟨hodd, hgt, _, hstay⟩ := tnaf3_minimax_witness_171
    obtain ⟨i, hiB, hres⟩ := hall 171 hodd hgt
    obtain ⟨hgt_i, hwt_i, hv_i⟩ := hstay i (by omega)
    rcases hres with h1 | h3w | hv257 <;> omega

end CosmicTNAFThreeAndExactMinimax

/-! ## §5. Universal `∀ w ≥ 2` Analytical Backward Fermat-Ternary Escape-Time Lower Bound (`Ω(w) → ∞`) -/

section AnalyticalFermatTernaryLowerBounds

private theorem twoVal_stripTwos_four_mul_odd {m : ℕ} (hodd : m % 2 = 1) :
    twoVal (4 * m) = 2 ∧ stripTwos (4 * m) = m := by
  obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos (by omega : 0 < 4 * m)
  have hv2 : twoVal (4 * m) = 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcase : twoVal (4 * m) = 0 ∨ twoVal (4 * m) = 1 := by omega
      rcases hcase with h0 | h1
      · rw [h0, pow_zero, one_mul] at hpm; omega
      · rw [h1, pow_one] at hpm; omega
    · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 3 ≤ twoVal (4 * m) by omega)
      rw [he, show 3 + e = e + 3 by omega, pow_add, mul_assoc] at hpm
      have : 4 * (2 * (2 ^ e * stripTwos (4 * m))) = 4 * m := by linarith
      omega
  rw [hv2] at hpm; exact ⟨hv2, by omega⟩

/-- Exact `1`-step Syracuse transition on Fermat-ternary integers `a · 4^m + 1` (`m ≥ 2`):
`syracuseStep (a * 4^m + 1) = (3 * a) * 4^(m - 1) + 1` AND `syracuseVal (a * 4^m + 1) = 2`! -/
theorem syracuseStep_fermat_ternary {a m : ℕ} (hm : 2 ≤ m) :
    syracuseStep (a * 4 ^ m + 1) = (3 * a) * 4 ^ (m - 1) + 1 ∧
    syracuseVal (a * 4 ^ m + 1) = 2 := by
  have h4m : 4 * 4 ^ (m - 1) = 4 ^ m := by
    have : m = (m - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  have h4ev : 2 ∣ 4 ^ (m - 1) := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m - 1 by omega)
    rw [he, show 1 + e = e + 1 by omega, pow_succ']; exact ⟨2 * 4 ^ e, by ring⟩
  have hnum : 3 * (a * 4 ^ m + 1) + 1 = 4 * ((3 * a) * 4 ^ (m - 1) + 1) := by
    calc 3 * (a * 4 ^ m + 1) + 1 = 3 * (a * (4 * 4 ^ (m - 1))) + 4 := by rw [← h4m]; ring
      _ = 4 * ((3 * a) * 4 ^ (m - 1) + 1) := by ring
  have hres_odd : ((3 * a) * 4 ^ (m - 1) + 1) % 2 = 1 := by
    obtain ⟨t, ht⟩ := h4ev
    have : (3 * a) * 4 ^ (m - 1) = 2 * ((3 * a) * t) := by rw [ht]; ring
    omega
  obtain ⟨hv, hs⟩ := twoVal_stripTwos_four_mul_odd hres_odd
  exact ⟨by unfold syracuseStep; rw [hnum]; exact hs, by unfold syracuseVal; rw [hnum]; exact hv⟩

/-- **Exact Fermat-Ternary Syracuse Orbit Theorem (`∀ a k, ∀ j < k`)**:
`syracuseIter j (a * 4^k + 1) = (a * 3^j) * 4^(k - j) + 1`, with `syracuseVal = 2` whenever `j + 1 < k`! -/
theorem fermat_ternary_syracuse_orbit_exact (a k : ℕ) :
    ∀ j < k, syracuseIter j (a * 4 ^ k + 1) = (a * 3 ^ j) * 4 ^ (k - j) + 1 ∧
      (j + 1 < k → syracuseVal (syracuseIter j (a * 4 ^ k + 1)) = 2) := by
  intro j; induction j with
  | zero =>
    intro h0
    refine ⟨by simp [syracuseIter], fun h1 => ?_⟩
    simp only [syracuseIter]
    exact (syracuseStep_fermat_ternary (by omega)).2
  | succ j ih =>
    intro hjk
    obtain ⟨hprev, _⟩ := ih (by omega)
    have hstep := syracuseStep_fermat_ternary (a := a * 3 ^ j) (m := k - j) (by omega)
    have hit : syracuseIter (j + 1) (a * 4 ^ k + 1) = (a * 3 ^ (j + 1)) * 4 ^ (k - (j + 1)) + 1 := by
      rw [syracuseIter_succ', hprev, hstep.1, show k - j - 1 = k - (j + 1) by omega, pow_succ']
      ring
    refine ⟨hit, fun h2 => ?_⟩
    rw [hit]
    exact (syracuseStep_fermat_ternary (by omega)).2

/-- Every integer `3^m · c + 1` with `3 ∤ c`, `1 ≤ c ≤ 3^w / 2`, and `m ≥ w` has exact `t`-NAF weight `2`! -/
theorem tnafWeight_two_of_three_pow_mul_add_one {w c m : ℕ} (hw : 2 ≤ w)
    (hcop : c % 3 ≠ 0) (hc1 : 1 ≤ c) (hc : c ≤ 3 ^ w / 2) (hm : w ≤ m) :
    tnafWeight w ((3 ^ m * c + 1 : ℕ) : ℤ) = 2 := by
  have hcast : ((3 ^ m * c + 1 : ℕ) : ℤ) = (1 : ℤ) + (3 : ℤ) ^ m * (c : ℤ) := by push_cast; ring
  have h1_le : (1 : ℤ) ≤ ((3 ^ w / 2 : ℕ) : ℤ) := by
    have : 9 ≤ 3 ^ w := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) hw)
    omega
  have h1_dig : tdig w (1 : ℤ) = 1 := tdig_eq_self_of_bounds w (by omega) h1_le
  have h1_q : tquot w (1 : ℤ) = 0 := tquot_of_tdig_eq w h1_dig
  have h1_top : tnafTop w (1 : ℤ) = 0 := tnafTop_cop3_zero (by decide) h1_q
  have h1_wt : tnafWeight w (1 : ℤ) = 1 := by rw [tnafWeight_cop3 hw (by decide), h1_q, tnafWeight_zero]
  have hc_dig : tdig w (c : ℤ) = (c : ℤ) := tdig_eq_self_of_bounds w (by omega) (by exact_mod_cast hc)
  have hc_q : tquot w (c : ℤ) = 0 := tquot_of_tdig_eq w hc_dig
  have hc_wt : tnafWeight w (c : ℤ) = 1 := by rw [tnafWeight_cop3 hw (by omega), hc_q, tnafWeight_zero]
  rw [hcast]
  have hiso := (tnaf_isolation hw (by decide : (1 : ℤ) ≠ 0) (by omega : (c : ℤ) ≠ 0)
    (g := m) (by omega)).2.1
  rw [hiso, h1_wt, hc_wt]

/-- **Universal `∀ w ≥ 2` Analytical Backward Escape-Time Lower Bound (`Ω(w)` Growth, Even at `v_j = 2`!)**:
For EVERY `w ≥ 2` and EVERY `J : ℕ` with `4 ^ (J + 1) ≤ 3 ^ w / 2`, the Fermat-ternary integer
`x = 3 ^ w * 4 ^ (J + 1) + 1` (`3 ∤ x`) stays STRICTLY at `tnafWeight w = 2` (with `syracuseVal = 2`!)
for ALL `0 ≤ j ≤ J`! -/
theorem tnaf_weight_two_analytical_escape_lower_bound {w J : ℕ} (hw : 2 ≤ w)
    (hJ : 4 ^ (J + 1) ≤ 3 ^ w / 2) :
    let x := 3 ^ w * 4 ^ (J + 1) + 1
    x % 2 = 1 ∧ 1 < x ∧ x % 3 ≠ 0 ∧
    ∀ j ≤ J, 1 < syracuseIter j x ∧ tnafWeight w (syracuseIter j x : ℤ) = 2 ∧
      (j < J → syracuseVal (syracuseIter j x) = 2) := by
  have h4ev : 2 ∣ 4 ^ (J + 1) := by rw [pow_succ']; exact ⟨2 * 4 ^ J, by ring⟩
  have h3dvd : 3 ∣ 3 ^ w := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ w by omega)
    rw [he, show 1 + e = e + 1 by omega, pow_succ']; exact dvd_mul_right 3 _
  have h3ge9 : 9 ≤ 3 ^ w := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) hw)
  have h4ge4 : 4 ≤ 4 ^ (J + 1) := le_trans (by decide : 4 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hxodd : (3 ^ w * 4 ^ (J + 1) + 1) % 2 = 1 := by
    obtain ⟨t, ht⟩ := h4ev; rw [ht, ← mul_assoc, mul_comm (3 ^ w) 2, mul_assoc]; omega
  have hx3 : (3 ^ w * 4 ^ (J + 1) + 1) % 3 ≠ 0 := by
    obtain ⟨t, ht⟩ := h3dvd; rw [ht, mul_assoc]; omega
  have hxgt : 1 < 3 ^ w * 4 ^ (J + 1) + 1 := by nlinarith
  refine ⟨hxodd, hxgt, hx3, ?_⟩
  intro j hj
  obtain ⟨hit, hval⟩ := fermat_ternary_syracuse_orbit_exact (3 ^ w) (J + 1) j (by omega)
  have hrew : (3 ^ w * 3 ^ j) * 4 ^ (J + 1 - j) + 1 = 3 ^ (w + j) * 4 ^ (J + 1 - j) + 1 := by rw [pow_add]
  rw [hit, hrew]
  have h4cop : 4 ^ (J + 1 - j) % 3 ≠ 0 := by
    have h1 : 4 ^ (J + 1 - j) % 3 = 1 := by
      have : 4 ^ (J + 1 - j) % 3 = (4 % 3) ^ (J + 1 - j) % 3 := Nat.pow_mod 4 _ 3
      simpa using this
    omega
  have h4le : 4 ^ (J + 1 - j) ≤ 3 ^ w / 2 :=
    le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hJ
  have h4pos : 1 ≤ 4 ^ (J + 1 - j) := Nat.one_le_pow _ 4 (by decide)
  have h3pos : 1 ≤ 3 ^ (w + j) := Nat.one_le_pow _ 3 (by decide)
  have hgt_j : 1 < 3 ^ (w + j) * 4 ^ (J + 1 - j) + 1 := by
    have : 1 ≤ 3 ^ (w + j) * 4 ^ (J + 1 - j) := Nat.mul_pos h3pos h4pos
    omega
  refine ⟨hgt_j, tnafWeight_two_of_three_pow_mul_add_one hw h4cop h4pos h4le (by omega), fun hjlt => ?_⟩
  rw [← hrew, ← hit]; exact hval (by omega)

/-- **Unboundedness of Backward `tNAF_w W = 2` Escape Time as `w → ∞` (Even Restricted to `v_j = 2`!)**:
For EVERY target horizon `B : ℕ`, there exists `w ≥ 2` and a `3`-coprime odd `x > 1` staying strictly at
`tnafWeight w = 2` (and `v_j = 2`!) for ALL `j < B` consecutive odd Syracuse steps! -/
theorem tnaf_weight_two_escape_time_unbounded (B : ℕ) :
    ∃ w ≥ 2, ∃ x, x % 2 = 1 ∧ 1 < x ∧ x % 3 ≠ 0 ∧
      ∀ j < B, 1 < syracuseIter j x ∧ tnafWeight w (syracuseIter j x : ℤ) = 2 ∧
        (j + 1 < B → syracuseVal (syracuseIter j x) = 2) := by
  refine ⟨2 * B + 4, by omega, 3 ^ (2 * B + 4) * 4 ^ (B + 1) + 1, ?_⟩
  have h4le : 4 ^ (B + 1) ≤ 3 ^ (2 * B + 4) / 2 := by
    have h1 : 4 ^ (B + 1) ≤ 9 ^ (B + 1) := Nat.pow_le_pow_left (by decide) (B + 1)
    have h2 : 9 ^ (B + 1) = 3 ^ (2 * B + 2) := by rw [show 9 = 3 ^ 2 by rfl, ← pow_mul]; ring
    have h3 : 3 ^ (2 * B + 4) = 9 * 3 ^ (2 * B + 2) := by
      rw [show 2 * B + 4 = (2 * B + 2) + 2 by omega, pow_add]; ring
    omega
  obtain ⟨hodd, hgt, h3, hstay⟩ :=
    tnaf_weight_two_analytical_escape_lower_bound (w := 2 * B + 4) (J := B) (by omega) h4le
  exact ⟨hodd, hgt, h3, fun j hj => ⟨(hstay j (by omega)).1, (hstay j (by omega)).2.1, fun _ => (hstay j (by omega)).2.2 (by omega)⟩⟩

end AnalyticalFermatTernaryLowerBounds

/-! ## §6. Mandatory Double Brutal Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone -/

section DoubleFalsificationAndCapstone

/-- `3x - 1` Syracuse odd step `stripTwos (3 * n - 1)`. -/
def syracuseMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)

/-- `3x - 1` `2`-adic valuation `twoVal (3 * n - 1)`. -/
def syracuseMinusVal (n : ℕ) : ℕ := twoVal (3 * n - 1)

/-- **Mandatory Falsification 1 (`3x - 1` Sign-Specificity for Cosmic `2^{256}` `tNAF_3 W ≤ 2`)**:
BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` satisfy `v_j ≤ 2 ≤ 256` AND
`tnafWeight 3 ≤ 2` (with `{17..91}` tightly attaining `tnafWeight 3 17 = 2`!), confirming our 256-bit
cosmic-drop `3x + 1` strict-DAG strictly relies on the `+1` sign! -/
theorem falsification_three_x_minus_one_cosmic_tnaf3_breaks :
    (syracuseMinusStep 5 = 7 ∧ syracuseMinusStep 7 = 5 ∧
      ([5, 7].all fun n => syracuseMinusVal n ≤ 256 && tnafWeight 3 (n : ℤ) ≤ 2) = true) ∧
    (syracuseMinusStep 17 = 25 ∧ syracuseMinusStep 25 = 37 ∧ syracuseMinusStep 37 = 55 ∧
      syracuseMinusStep 55 = 41 ∧ syracuseMinusStep 41 = 61 ∧ syracuseMinusStep 61 = 91 ∧
      syracuseMinusStep 91 = 17 ∧ tnafWeight 3 (17 : ℤ) = 2 ∧
      ([17, 25, 37, 55, 41, 61, 91].all fun n => syracuseMinusVal n ≤ 256 && tnafWeight 3 (n : ℤ) ≤ 2) = true) := by
  decide

/-- **Mandatory Falsification 2 (`ℤ_{(2)}` Rational `3x + 1` Integrality Separation)**:
Explicit primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` (`K = 2, D = 7, v ≤ 3 ≤ 256`)
and `283/13 → ... → 283/13` (`K = 5, D = 13, v ≤ 2 ≤ 256`) confirm `ℕ`-integrality is load-bearing! -/
theorem falsification_z2_integrality_separation_wave19 :
    (2 ^ 4 - 3 ^ 2 = 7 ∧ Nat.gcd 5 7 = 1 ∧ ¬ (7 ∣ 5) ∧
      3 * 5 + 7 = 2 ^ 1 * 11 ∧ 3 * 11 + 7 = 2 ^ 3 * 5) ∧
    (2 ^ 8 - 3 ^ 5 = 13 ∧ Nat.gcd 283 13 = 1 ∧ ¬ (13 ∣ 283) ∧
      3 * 283 + 13 = 2 ^ 1 * 431 ∧ 3 * 431 + 13 = 2 ^ 1 * 653 ∧
      3 * 653 + 13 = 2 ^ 2 * 493 ∧ 3 * 493 + 13 = 2 ^ 2 * 373 ∧
      3 * 373 + 13 = 2 ^ 2 * 283) := by
  decide

/-- **Phase 25 Pillar 2 Wave 19 Master Capstone**:
Unconditional 256-Bit Cosmic-Drop (`v ≤ 256`, `2^{256} ≈ 1.158 × 10^{77}`, ZERO Baker/Sieves/PNT)
`tNAF_3 W ≤ 2` Double Exact Minimax Escape Times (`= 19` on `3 ∤ x` at `257`, `= 20` on all odd `x > 1` at `171`),
ALL-`K` Nontrivial Cycle Rigidity (`tNAF_3 ≥ 3 ∨ v_j ≥ 257`), AND Universal `∀ w ≥ 2` Analytical
Fermat-Ternary `Ω(w)` Unbounded Escape-Time Lower Bound! -/
theorem cosmic_two_pow_256_tnaf3_exact_minimax_and_analytical_lower_bound_master :
    ((∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 → ∃ i ≤ 19,
        syracuseIter i x = 1 ∨ 3 ≤ tnafWeight 3 (syracuseIter i x : ℤ) ∨ 257 ≤ syracuseVal (syracuseIter i x)) ∧
     (∀ B < 19, ¬ (∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 → ∃ i ≤ B,
        syracuseIter i x = 1 ∨ 3 ≤ tnafWeight 3 (syracuseIter i x : ℤ) ∨ 257 ≤ syracuseVal (syracuseIter i x)))) ∧
    ((∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 20,
        syracuseIter i x = 1 ∨ 3 ≤ tnafWeight 3 (syracuseIter i x : ℤ) ∨ 257 ≤ syracuseVal (syracuseIter i x)) ∧
     (∀ B < 20, ¬ (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ B,
        syracuseIter i x = 1 ∨ 3 ≤ tnafWeight 3 (syracuseIter i x : ℤ) ∨ 257 ≤ syracuseVal (syracuseIter i x)))) ∧
    (∀ K n₀, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∃ j < K, 3 ≤ tnafWeight 3 (syracuseIter j n₀ : ℤ)) ∨ (∃ j < K, 257 ≤ syracuseVal (syracuseIter j n₀))) ∧
    (∀ B, ∃ w ≥ 2, ∃ x, x % 2 = 1 ∧ 1 < x ∧ x % 3 ≠ 0 ∧
      ∀ j < B, 1 < syracuseIter j x ∧ tnafWeight w (syracuseIter j x : ℤ) = 2 ∧
        (j + 1 < B → syracuseVal (syracuseIter j x) = 2)) :=
  ⟨tnaf3_cosmic256_double_exact_minimax_escape_times.1,
   tnaf3_cosmic256_double_exact_minimax_escape_times.2,
   fun _ _ h1 h2 hK hcyc => tnaf3_cosmic256_all_K_cycle_rigidity h1 h2 hK hcyc,
   tnaf_weight_two_escape_time_unbounded⟩

end DoubleFalsificationAndCapstone

end CosmicBackwardTNAFThreeStrictDAG

end
