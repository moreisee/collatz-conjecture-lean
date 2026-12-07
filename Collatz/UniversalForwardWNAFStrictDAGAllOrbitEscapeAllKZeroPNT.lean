module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.ModEq

/-!
# Phase 25 Pillar 2 Wave 16: Universal Forward `w`-NAF Strict-DAG Global All-Orbit Escape (`∀ w ≥ 2`, `∀ K ≥ 1`, `∀ v_j ≥ 1`, ZERO `v` Cap, ZERO Sieves, ZERO PNT)

This standalone pure-theory module breaks beyond aligned radix `2^b` representations into **arbitrary
non-aligned `2^g` bit-shifts** via the universal canonical width-`w` Non-Adjacent Form (`w`-NAF,
`∀ w ≥ 2`), proving:

1. **Global Minimum Signed-Binary Weight Optimality of Canonical NAF (`w = 2`) (`§0B`)**:
   - `wnafWeight_two_add_unit`: adding `±1` changes `wnafWeight 2 x` by at most `1`.
   - `wnafWeight_two_min_signed_binary`: for EVERY integer `x : ℤ` and EVERY signed-binary
     `{-1, 0, +1}` digit list `L` evaluating to `x`, `wnafWeight 2 x ≤ signedBinWeight L`!
     Thus canonical NAF achieves the **exact global minimum weight** across ALL signed-binary
     representations (canonical or non-canonical, and in particular `≤` standard binary popcount).
2. **Universal `∀ w ≥ 2` `w`-NAF Carry-Isolation Engine (`§0C`–`§3`)**:
   - Exact addition isolation `wnaf_isolation` (`wnafTop w A + w ≤ g`), sharp magnitude bounds
     `wnaf_natAbs_lt` (`|x| < 2^(wnafTop w x + w - 1)`) and converse `wnafTop_le_of_natAbs_le`
     (`|x| ≤ 2^m → wnafTop w x ≤ m`), and exact odd-negation symmetry (`wnafWeight w (-x) = wnafWeight w x`,
     `wnafTop w (-x) = wnafTop w x`).
   - Universal forward multi-chunk carry-isolation (`∀ w ≥ 2`, `C ≥ 2 * w + 2`, ZERO `v` cap!):
     `wnaf_mul3_carry_isolation` & `wnaf_syr_carry_isolation` (proving `v₂(3x + 1)` is 100%
     determined by the bottom chunk alone and `bOut = (3A + 1) / 2^v` isolates cleanly for ALL `v ≥ 1`!).
   - Pure-`ℕ` key-accumulating weight-pruned recursive multi-chunk checker `checkWnafBotNat` and
     direct `W = 2` single-pass checker `checkWnafTwoRowNat` (exploiting `wnafWeight w (3*d₁) = 1 ↔ 3*d₁ < 2^(w-1)`!).
3. **Five Unconditional Global All-Orbit Escape & ALL-`K` Nontrivial Cycle Weight Floors (`∀ v_j ≥ 1`, ZERO `v` Cap!) (`§4`)**:
   - **Canonical NAF (`w = 2, C = 6, W ≤ 5`, `1,992` BST nodes, `max = 53`)**:
     Every odd `3x + 1` orbit escapes `{x > 1 : minSignedBinWeight(x) ≤ 5}` in `≤ 54` odd steps, and
     EVERY nontrivial `3x + 1` cycle (`∀ K ≥ 1`) contains an element whose **minimum possible `{-1, 0, +1}`
     signed-binary weight across ALL representations is `≥ 6`**!
   - **`wNAF_3` (`w = 3, C = 8, W ≤ 3`, `465` BST nodes, `max = 19` — sharp in `w`)**:
     Escape `≤ 20` odd steps & `max_j wnafWeight 3 x_j ≥ 4`.
   - **`wNAF_4` (`w = 4, C = 10, W ≤ 2`, `95` BST nodes, `max = 11`)**:
     Escape `≤ 12` odd steps & `max_j wnafWeight 4 x_j ≥ 3`.
   - **`wNAF_5` (`w = 5, C = 12, W ≤ 2`, `480` BST nodes, `max = 22`)**:
     Escape `≤ 23` odd steps & `max_j wnafWeight 5 x_j ≥ 3`.
   - **`wNAF_6` (`w = 6, C = 14, W ≤ 2`, `1,955` BST nodes, `max = 56`)**:
     Escape `≤ 57` odd steps & `max_j wnafWeight 6 x_j ≥ 3`.
4. **Mandatory Double Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone (`§5`)**:
   - Both `3x - 1` integral cycles `{5, 7}` and `{17, 25, 37, 55, 41, 61, 91}` simultaneously satisfy
     `wnafWeight 2 ≤ 4 ≤ 5`, `wnafWeight 3 ≤ 3`, `wnafWeight 4 ≤ 2`, `wnafWeight 5 ≤ 2`, `wnafWeight 6 ≤ 2`
     (with `{17..91}` tightly attaining `wNAF_3 = 3` and `wNAF_4 = wNAF_5 = wNAF_6 = 2`!).
   - Explicit primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` and `283/13` verify
     integrality separation.
-/

@[expose] public section

namespace UniversalForwardWNAFStrictDAG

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
      · have hpos : 0 < (m + 1) / 2 := by omega
        have hlt : (m + 1) / 2 ≤ f := by omega
        obtain ⟨h1, h2⟩ := ih ((m + 1) / 2) hpos hlt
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

/-! ## §0B. Universal `w`-NAF Primitives (`∀ w ≥ 2`) & Global Optimality of Canonical NAF (`w = 2`) -/

section WNAFPrimitives

/-- Centered odd residue mod `2^w` in `[-(2^(w-1) - 1), 2^(w-1) - 1]` (for odd `x`). -/
def wdig (w : ℕ) (x : ℤ) : ℤ :=
  let m : ℤ := (2 ^ w : ℕ)
  let h : ℤ := (2 ^ (w - 1) : ℕ)
  let r := x % m
  if h ≤ r then r - m else r

/-- Exact `2^w`-step quotient satisfying `wdig w x + 2^w * wquot w x = x`. -/
def wquot (w : ℕ) (x : ℤ) : ℤ :=
  let m : ℤ := (2 ^ w : ℕ)
  let h : ℤ := (2 ^ (w - 1) : ℕ)
  if h ≤ x % m then x / m + 1 else x / m

theorem wdig_add_mul_wquot (w : ℕ) (x : ℤ) :
    wdig w x + ((2 ^ w : ℕ) : ℤ) * wquot w x = x := by
  unfold wdig wquot; dsimp only
  have hdiv := Int.emod_add_mul_ediv x ((2 ^ w : ℕ) : ℤ)
  split_ifs <;> linarith

private theorem two_pow_w_eq {w : ℕ} (hw : 2 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  have h1 : w = (w - 1) + 1 := by omega
  conv_lhs => rw [h1]
  rw [pow_succ']

private theorem two_pow_w_ge_four {w : ℕ} (hw : 2 ≤ w) : 4 ≤ 2 ^ w :=
  le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw)

private theorem two_pow_half_even {w : ℕ} (hw : 2 ≤ w) : (2 ^ (w - 1)) % 2 = 0 := by
  have h1 : w - 1 = (w - 2) + 1 := by omega
  rw [h1, pow_succ']; omega

theorem wdig_bounds {w : ℕ} (hw : 2 ≤ w) (x : ℤ) :
    -((2 ^ (w - 1) : ℕ) : ℤ) ≤ wdig w x ∧ wdig w x < ((2 ^ (w - 1) : ℕ) : ℤ) := by
  unfold wdig; dsimp only
  have h2 := two_pow_w_eq hw
  have hpos : (0 : ℤ) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 2) (n := w)
  have h0 : 0 ≤ x % ((2 ^ w : ℕ) : ℤ) := Int.emod_nonneg x (ne_of_gt hpos)
  have h1 : x % ((2 ^ w : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := Int.emod_lt_of_pos x hpos
  have h2z : ((2 ^ w : ℕ) : ℤ) = 2 * ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast h2
  split_ifs <;> omega

theorem wdig_mod_two {w : ℕ} (hw : 2 ≤ w) (x : ℤ) : wdig w x % 2 = x % 2 := by
  have hEq := wdig_add_mul_wquot w x
  have h2z : ((2 ^ w : ℕ) : ℤ) = 2 * ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast two_pow_w_eq hw
  have hx' : x % 2 = wdig w x % 2 := by
    conv_lhs => rw [← hEq, h2z, mul_assoc]
    exact Int.add_mul_emod_self_left _ _ _
  exact hx'.symm

theorem wdig_odd_props {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0) :
    wdig w x % 2 ≠ 0 ∧ wdig w x ≠ 0 ∧
    -((2 ^ (w - 1) : ℕ) : ℤ) < wdig w x ∧ wdig w x < ((2 ^ (w - 1) : ℕ) : ℤ) ∧
    (wdig w x).natAbs < 2 ^ (w - 1) := by
  obtain ⟨hlo, hhi⟩ := wdig_bounds hw x
  have hm := wdig_mod_two hw x
  have hne2 : wdig w x % 2 ≠ 0 := by omega
  have hne0 : wdig w x ≠ 0 := by intro h0; rw [h0] at hne2; simp at hne2
  have hev := two_pow_half_even hw
  have hne_lo : wdig w x ≠ -((2 ^ (w - 1) : ℕ) : ℤ) := by intro heq; rw [heq] at hne2; omega
  refine ⟨hne2, hne0, by omega, hhi, by omega⟩

theorem wdig_add_mul (w : ℕ) (u z : ℤ) :
    wdig w (u + ((2 ^ w : ℕ) : ℤ) * z) = wdig w u := by
  unfold wdig; dsimp only; rw [Int.add_mul_emod_self_left]

theorem wquot_add_mul (w : ℕ) (u z : ℤ) :
    wquot w (u + ((2 ^ w : ℕ) : ℤ) * z) = wquot w u + z := by
  unfold wquot; dsimp only
  have hpos : (0 : ℤ) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 2) (n := w)
  rw [Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (ne_of_gt hpos)]
  split_ifs <;> omega

theorem wdig_idempotent (w : ℕ) (x : ℤ) : wdig w (wdig w x) = wdig w x := by
  unfold wdig; dsimp only
  set m : ℤ := ((2 ^ w : ℕ) : ℤ)
  have h1 : (x % m - m) % m = x % m := by
    rw [sub_eq_add_neg, show -m = m * (-1) by ring, Int.add_mul_emod_self_left, Int.emod_emod]
  by_cases h : ((2 ^ (w - 1) : ℕ) : ℤ) ≤ x % m
  · simp only [h, ↓reduceIte, h1]
  · simp only [h, ↓reduceIte, Int.emod_emod]

theorem wquot_of_wdig_eq (w : ℕ) {x : ℤ} (h : wdig w x = x) : wquot w x = 0 := by
  have hEq := wdig_add_mul_wquot w x
  rw [h] at hEq
  have hpos : (0 : ℤ) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 2) (n := w)
  have hmul : ((2 ^ w : ℕ) : ℤ) * wquot w x = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h0 | h0
  · omega
  · exact h0

theorem wdig_eq_self_of_bounds {w : ℕ} (hw : 2 ≤ w) {x : ℤ}
    (hlo : -((2 ^ (w - 1) : ℕ) : ℤ) ≤ x) (hhi : x < ((2 ^ (w - 1) : ℕ) : ℤ)) :
    wdig w x = x := by
  unfold wdig; dsimp only
  have h2z : ((2 ^ w : ℕ) : ℤ) = 2 * ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast two_pow_w_eq hw
  by_cases h0 : 0 ≤ x
  · have hmod : x % ((2 ^ w : ℕ) : ℤ) = x := Int.emod_eq_of_lt h0 (by omega)
    rw [hmod]; split_ifs <;> omega
  · have hmod : x % ((2 ^ w : ℕ) : ℤ) = x + ((2 ^ w : ℕ) : ℤ) := by
      have h1 : (x + ((2 ^ w : ℕ) : ℤ) * 1) % ((2 ^ w : ℕ) : ℤ) = x % ((2 ^ w : ℕ) : ℤ) :=
        Int.add_mul_emod_self_left x ((2 ^ w : ℕ) : ℤ) 1
      rw [mul_one] at h1; rw [← h1]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]; split_ifs <;> omega

/-- Exact odd negation symmetry (`∀ w ≥ 2`, `x % 2 ≠ 0`): `wdig w (-x) = -wdig w x` & `wquot w (-x) = -wquot w x`! -/
theorem wdig_neg_of_odd {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0) :
    wdig w (-x) = -wdig w x ∧ wquot w (-x) = -wquot w x := by
  have hEq := wdig_add_mul_wquot w x
  obtain ⟨_, _, hlo, hhi, _⟩ := wdig_odd_props hw hodd
  have hneg : -x = (-wdig w x) + ((2 ^ w : ℕ) : ℤ) * (-wquot w x) := by linarith
  have hwd : wdig w (-wdig w x) = -wdig w x := wdig_eq_self_of_bounds hw (by omega) (by omega)
  have h1 : wdig w (-x) = -wdig w x := by rw [hneg, wdig_add_mul, hwd]
  have h2 : wquot w (-x) = -wquot w x := by
    rw [hneg, wquot_add_mul, wquot_of_wdig_eq w hwd, zero_add]
  exact ⟨h1, h2⟩

/-- Strict `natAbs` decrease under `wquot w` for ALL `w ≥ 2` and ALL odd `x`! -/
theorem wquot_natAbs_lt {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0) :
    (wquot w x).natAbs < x.natAbs := by
  have hxne : x ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
  have hEq := wdig_add_mul_wquot w x
  obtain ⟨_, _, _, _, hdabs⟩ := wdig_odd_props hw hodd
  have h2w := two_pow_w_eq hw
  have h4 := two_pow_w_ge_four hw
  by_cases hsmall : x.natAbs < 2 ^ (w - 1)
  · have hd : wdig w x = x := wdig_eq_self_of_bounds hw (by omega) (by omega)
    rw [wquot_of_wdig_eq w hd]; omega
  · have hmul : 2 ^ w * (wquot w x).natAbs ≤ x.natAbs + (wdig w x).natAbs := by
      have h1 : (((2 ^ w : ℕ) : ℤ) * wquot w x).natAbs = 2 ^ w * (wquot w x).natAbs := by
        rw [Int.natAbs_mul]; rfl
      rw [← h1, show ((2 ^ w : ℕ) : ℤ) * wquot w x = x - wdig w x by linarith]; omega
    have hlt : 2 ^ w * (wquot w x).natAbs < 2 ^ w * x.natAbs := by
      have hge : 2 * 2 ^ (w - 1) ≤ 2 * x.natAbs := by omega
      have h3 : 3 * x.natAbs + x.natAbs ≤ 2 ^ w * x.natAbs := by
        have := Nat.mul_le_mul_right x.natAbs h4; omega
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt

-- === Canonical `w`-NAF Weight, Top, & Capped Encoding ===

def wnafWeightAux (w : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | f + 1, x =>
    if x = 0 then 0
    else if x % 2 = 0 then wnafWeightAux w f (x / 2)
    else 1 + wnafWeightAux w f (wquot w x)

def wnafWeight (w : ℕ) (x : ℤ) : ℕ := wnafWeightAux w x.natAbs x

def wnafTopAux (w : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | f + 1, x =>
    if x = 0 then 0
    else if x % 2 = 0 then 1 + wnafTopAux w f (x / 2)
    else if wquot w x = 0 then 0
    else w + wnafTopAux w f (wquot w x)

def wnafTop (w : ℕ) (x : ℤ) : ℕ := wnafTopAux w x.natAbs x

def wnafEncodeAux (w C : ℕ) : ℕ → ℕ → ℤ → List (ℕ × ℤ)
  | 0, _, _ => []
  | f + 1, gap, x =>
    if x = 0 then []
    else if x % 2 = 0 then wnafEncodeAux w C f (gap + 1) (x / 2)
    else (min gap C, wdig w x) :: wnafEncodeAux w C f w (wquot w x)

/-- Canonical `C`-capped `w`-NAF encoding for any odd integer `x`. -/
def wnafEncode (w C : ℕ) (x : ℤ) : ℤ × List (ℕ × ℤ) :=
  (wdig w x, wnafEncodeAux w C x.natAbs w (wquot w x))

private theorem wnafWeightAux_zero (w f : ℕ) : wnafWeightAux w f 0 = 0 := by
  cases f <;> simp [wnafWeightAux]

private theorem wnafWeightAux_eq {w f₁ f₂ : ℕ} (hw : 2 ≤ w) {x : ℤ}
    (h₁ : x.natAbs ≤ f₁) (h₂ : x.natAbs ≤ f₂) :
    wnafWeightAux w f₁ x = wnafWeightAux w f₂ x := by
  induction f₁ generalizing f₂ x with
  | zero => have hx : x = 0 := by omega
            subst hx; exact (wnafWeightAux_zero w f₂).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero => have hx : x = 0 := by omega
              subst hx; exact wnafWeightAux_zero w (f₁ + 1)
    | succ f₂ =>
      simp only [wnafWeightAux]
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte]
      · simp only [hx, ↓reduceIte]
        by_cases hev : x % 2 = 0
        · simp only [hev, ↓reduceIte]
          exact ih (f₂ := f₂) (x := x / 2) (by omega) (by omega)
        · simp only [hev, ↓reduceIte]
          have hlt := wquot_natAbs_lt hw hev
          rw [ih (f₂ := f₂) (x := wquot w x) (by omega) (by omega)]

theorem wnafWeight_zero (w : ℕ) : wnafWeight w 0 = 0 := rfl

theorem wnafWeight_even {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hev : x % 2 = 0) :
    wnafWeight w x = wnafWeight w (x / 2) := by
  by_cases hx : x = 0
  · subst hx; simp [wnafWeight_zero]
  · unfold wnafWeight
    obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
    rw [hf, wnafWeightAux]
    simp only [hx, hev, ↓reduceIte]
    exact wnafWeightAux_eq hw (by omega) le_rfl

theorem wnafWeight_odd {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0) :
    wnafWeight w x = 1 + wnafWeight w (wquot w x) := by
  have hx : x ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
  unfold wnafWeight
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, wnafWeightAux]
  simp only [hx, hodd, ↓reduceIte]
  have hlt := wquot_natAbs_lt hw hodd
  rw [wnafWeightAux_eq hw (by omega) le_rfl]

theorem wnafWeight_pos {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hx : x ≠ 0) : 1 ≤ wnafWeight w x := by
  have hall : ∀ n (x : ℤ), x.natAbs ≤ n → x ≠ 0 → 1 ≤ wnafWeight w x := by
    intro n; induction n with
    | zero => intro x hx1 hx0; omega
    | succ n ih =>
      intro x hx1 hx0
      by_cases hev : x % 2 = 0
      · rw [wnafWeight_even hw hev]; exact ih (x / 2) (by omega) (by omega)
      · rw [wnafWeight_odd hw hev]; omega
  exact hall x.natAbs x le_rfl hx

theorem wnafWeight_two_pow_mul {w : ℕ} (hw : 2 ≤ w) (k : ℕ) (x : ℤ) :
    wnafWeight w ((2 : ℤ) ^ k * x) = wnafWeight w x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, wnafWeight_even hw (by omega), Int.mul_ediv_cancel_left _ (by decide), ih]

theorem wnafWeight_neg {w : ℕ} (hw : 2 ≤ w) (x : ℤ) : wnafWeight w (-x) = wnafWeight w x := by
  have hall : ∀ n (x : ℤ), x.natAbs ≤ n → wnafWeight w (-x) = wnafWeight w x := by
    intro n; induction n with
    | zero =>
      intro x hx
      have hx0 : x = 0 := by omega
      subst hx0; rfl
    | succ n ih =>
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; rfl
      · by_cases hev : x % 2 = 0
        · have hev' : (-x) % 2 = 0 := by omega
          rw [wnafWeight_even hw hev', wnafWeight_even hw hev]
          have hdiv : (-x) / 2 = -(x / 2) := by omega
          rw [hdiv]; exact ih (x / 2) (by omega)
        · have hodd' : (-x) % 2 ≠ 0 := by omega
          rw [wnafWeight_odd hw hodd', wnafWeight_odd hw hev, (wdig_neg_of_odd hw hev).2]
          have hlt := wquot_natAbs_lt hw hev
          rw [ih (wquot w x) (by omega)]
  exact hall x.natAbs x le_rfl

private theorem wnafTopAux_zero (w f : ℕ) : wnafTopAux w f 0 = 0 := by
  cases f <;> simp [wnafTopAux]

private theorem wnafTopAux_eq {w f₁ f₂ : ℕ} (hw : 2 ≤ w) {x : ℤ}
    (h₁ : x.natAbs ≤ f₁) (h₂ : x.natAbs ≤ f₂) :
    wnafTopAux w f₁ x = wnafTopAux w f₂ x := by
  induction f₁ generalizing f₂ x with
  | zero => have hx : x = 0 := by omega
            subst hx; exact (wnafTopAux_zero w f₂).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero => have hx : x = 0 := by omega
              subst hx; exact wnafTopAux_zero w (f₁ + 1)
    | succ f₂ =>
      simp only [wnafTopAux]
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte]
      · simp only [hx, ↓reduceIte]
        by_cases hev : x % 2 = 0
        · simp only [hev, ↓reduceIte]
          rw [ih (f₂ := f₂) (x := x / 2) (by omega) (by omega)]
        · simp only [hev, ↓reduceIte]
          by_cases hq : wquot w x = 0
          · simp only [hq, ↓reduceIte]
          · simp only [hq, ↓reduceIte]
            have hlt := wquot_natAbs_lt hw hev
            rw [ih (f₂ := f₂) (x := wquot w x) (by omega) (by omega)]

theorem wnafTop_zero (w : ℕ) : wnafTop w 0 = 0 := rfl

theorem wnafTop_even {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hx : x ≠ 0) (hev : x % 2 = 0) :
    wnafTop w x = 1 + wnafTop w (x / 2) := by
  unfold wnafTop
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, wnafTopAux]
  simp only [hx, hev, ↓reduceIte]
  rw [wnafTopAux_eq hw (by omega) le_rfl]

theorem wnafTop_odd_zero {w : ℕ} {x : ℤ} (hodd : x % 2 ≠ 0) (hq : wquot w x = 0) :
    wnafTop w x = 0 := by
  have hx : x ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
  unfold wnafTop
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, wnafTopAux]; simp only [hx, hodd, hq, ↓reduceIte]

theorem wnafTop_odd_ne {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0) (hq : wquot w x ≠ 0) :
    wnafTop w x = w + wnafTop w (wquot w x) := by
  have hx : x ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
  unfold wnafTop
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, wnafTopAux]; simp only [hx, hodd, hq, ↓reduceIte]
  have hlt := wquot_natAbs_lt hw hodd
  rw [wnafTopAux_eq hw (by omega) le_rfl]

theorem wnafTop_two_pow_mul {w : ℕ} (hw : 2 ≤ w) (k : ℕ) {x : ℤ} (hx : x ≠ 0) :
    wnafTop w ((2 : ℤ) ^ k * x) = k + wnafTop w x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : (2 : ℤ) ^ (k + 1) * x ≠ 0 := mul_ne_zero (by positivity) hx
    rw [wnafTop_even hw hne (by rw [pow_succ', mul_assoc]; omega),
      pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ (by decide), ih]; omega

theorem wnafTop_neg {w : ℕ} (hw : 2 ≤ w) (x : ℤ) : wnafTop w (-x) = wnafTop w x := by
  have hall : ∀ n (x : ℤ), x.natAbs ≤ n → wnafTop w (-x) = wnafTop w x := by
    intro n; induction n with
    | zero =>
      intro x hx
      have hx0 : x = 0 := by omega
      subst hx0; rfl
    | succ n ih =>
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; rfl
      · by_cases hev : x % 2 = 0
        · have hev' : (-x) % 2 = 0 := by omega
          rw [wnafTop_even hw (by omega) hev', wnafTop_even hw hx0 hev]
          have hdiv : (-x) / 2 = -(x / 2) := by omega
          rw [hdiv, ih (x / 2) (by omega)]
        · have hodd' : (-x) % 2 ≠ 0 := by omega
          have hqneg := (wdig_neg_of_odd hw hev).2
          by_cases hq : wquot w x = 0
          · have hq' : wquot w (-x) = 0 := by rw [hqneg, hq]; simp
            rw [wnafTop_odd_zero hodd' hq', wnafTop_odd_zero hev hq]
          · have hq' : wquot w (-x) ≠ 0 := by rw [hqneg]; omega
            rw [wnafTop_odd_ne hw hodd' hq', wnafTop_odd_ne hw hev hq, hqneg]
            have hlt := wquot_natAbs_lt hw hev
            rw [ih (wquot w x) (by omega)]
  exact hall x.natAbs x le_rfl

-- === Global Minimum Signed-Binary Weight Optimality of Canonical NAF (`w = 2`) ===

/-- Evaluate any arbitrary signed-binary digit list `L` (`LSB`-first) as `∑ d_i · 2^i`. -/
def evalSignedBin : List ℤ → ℤ
  | [] => 0
  | d :: tl => d + 2 * evalSignedBin tl

/-- Hamming weight (number of nonzero digits) of any signed-binary digit list `L`. -/
def signedBinWeight : List ℤ → ℕ
  | [] => 0
  | d :: tl => (if d = 0 then 0 else 1) + signedBinWeight tl

/-- Unit perturbation bound for canonical NAF (`w = 2`): adding `±1` adds at most `1` to `wnafWeight 2`! -/
theorem wnafWeight_two_add_unit :
    ∀ (x c : ℤ), (c = 1 ∨ c = -1) → wnafWeight 2 (x + c) ≤ wnafWeight 2 x + 1 := by
  have hall : ∀ (n : ℕ) (x c : ℤ), x.natAbs ≤ n → (c = 1 ∨ c = -1) →
      wnafWeight 2 (x + c) ≤ wnafWeight 2 x + 1 := by
    intro n; induction n with
    | zero =>
      intro x c hx hc
      have hx0 : x = 0 := by omega
      subst hx0
      rcases hc with rfl | rfl <;> decide
    | succ n ih =>
      intro x c hx hc
      by_cases hx0 : x = 0
      · subst hx0; rcases hc with rfl | rfl <;> decide
      · by_cases hev : x % 2 = 0
        · set q := x / 2
          have hxq : x = 2 * q := by omega
          rw [wnafWeight_even (by decide) hev]
          have hxc_odd : (x + c) % 2 ≠ 0 := by rcases hc with rfl | rfl <;> omega
          by_cases hqev : q % 2 = 0
          · set r := q / 2
            have hqr : q = 2 * r := by omega
            have hxc : x + c = c + ((2 ^ 2 : ℕ) : ℤ) * r := by push_cast; linarith
            have hq_wt : wnafWeight 2 q = wnafWeight 2 r := wnafWeight_even (by decide) hqev
            have hwc : wdig 2 c = c := by rcases hc with rfl | rfl <;> decide
            rw [wnafWeight_odd (by decide) hxc_odd, hxc, wquot_add_mul, wquot_of_wdig_eq 2 hwc,
              zero_add, hq_wt]; omega
          · have hqEq := wdig_add_mul_wquot 2 q
            set d := wdig 2 q
            set r := wquot 2 q
            have hd_opts : d = 1 ∨ d = -1 := by
              obtain ⟨_, hne, hlo, hhi, _⟩ := wdig_odd_props (by decide : 2 ≤ 2) hqev
              have : ((2 ^ (2 - 1) : ℕ) : ℤ) = 2 := by decide
              omega
            have hq_wt : wnafWeight 2 (x / 2) = 1 + wnafWeight 2 r := wnafWeight_odd (by decide) hqev
            have hr_lt : (2 * r).natAbs < x.natAbs := by
              have hq_lt := wquot_natAbs_lt (by decide : 2 ≤ 2) hqev
              have hq_abs : x.natAbs = 2 * q.natAbs := by omega
              have h2r : (2 * r).natAbs = 2 * r.natAbs := by rw [Int.natAbs_mul]; rfl
              omega
            by_cases hdc : d = c
            · have hxc : x + c = (-c) + ((2 ^ 2 : ℕ) : ℤ) * (2 * r + c) := by
                have h22 : ((2 ^ 2 : ℕ) : ℤ) = 4 := by decide
                rw [h22] at hqEq ⊢; linarith
              have hwnc : wdig 2 (-c) = -c := by rcases hc with rfl | rfl <;> decide
              rw [wnafWeight_odd (by decide) hxc_odd, hxc, wquot_add_mul, wquot_of_wdig_eq 2 hwnc, zero_add]
              have hih := ih (2 * r) c (by omega) hc
              have h2r_wt : wnafWeight 2 (2 * r) = wnafWeight 2 r := by
                have := wnafWeight_two_pow_mul (by decide : 2 ≤ 2) 1 r; simpa using this
              omega
            · have hdc' : d = -c := by rcases hc with rfl | rfl <;> rcases hd_opts with h | h <;> omega
              have hxc : x + c = (-c) + ((2 ^ 2 : ℕ) : ℤ) * (2 * r) := by
                have h22 : ((2 ^ 2 : ℕ) : ℤ) = 4 := by decide
                rw [h22] at hqEq ⊢; linarith
              have hwnc : wdig 2 (-c) = -c := by rcases hc with rfl | rfl <;> decide
              rw [wnafWeight_odd (by decide) hxc_odd, hxc, wquot_add_mul, wquot_of_wdig_eq 2 hwnc, zero_add]
              have h2r_wt : wnafWeight 2 (2 * r) = wnafWeight 2 r := by
                have := wnafWeight_two_pow_mul (by decide : 2 ≤ 2) 1 r; simpa using this
              omega
        · have hxEq := wdig_add_mul_wquot 2 x
          set d := wdig 2 x
          set r := wquot 2 x
          have hd_opts : d = 1 ∨ d = -1 := by
            obtain ⟨_, hne, hlo, hhi, _⟩ := wdig_odd_props (by decide : 2 ≤ 2) hev
            have : ((2 ^ (2 - 1) : ℕ) : ℤ) = 2 := by decide
            omega
          have hx_wt : wnafWeight 2 x = 1 + wnafWeight 2 r := wnafWeight_odd (by decide) hev
          by_cases hdc : d = c
          · have hxc : x + c = 2 * (2 * r + c) := by
              have h22 : ((2 ^ 2 : ℕ) : ℤ) = 4 := by decide
              rw [h22] at hxEq; linarith
            rw [hxc, wnafWeight_even (by decide) (by omega), Int.mul_ediv_cancel_left _ (by decide)]
            have hr_lt : (2 * r).natAbs < x.natAbs := by
              have h22 : ((2 ^ 2 : ℕ) : ℤ) = 4 := by decide
              rw [h22] at hxEq
              by_cases hr0 : r = 0
              · rw [hr0]; simp; omega
              · have : 4 * r.natAbs ≤ x.natAbs + 1 := by
                  have h1 : ((4 : ℤ) * r).natAbs = 4 * r.natAbs := by rw [Int.natAbs_mul]; rfl
                  rw [← h1, show (4 : ℤ) * r = x - d by linarith]
                  rcases hd_opts with h | h <;> omega
                have h2r : (2 * r).natAbs = 2 * r.natAbs := by rw [Int.natAbs_mul]; rfl
                omega
            have hih := ih (2 * r) c (by omega) hc
            have h2r_wt : wnafWeight 2 (2 * r) = wnafWeight 2 r := by
              have := wnafWeight_two_pow_mul (by decide : 2 ≤ 2) 1 r; simpa using this
            omega
          · have hdc' : d = -c := by rcases hc with rfl | rfl <;> rcases hd_opts with h | h <;> omega
            have hxc : x + c = (2 : ℤ) ^ 2 * r := by
              have h22 : ((2 ^ 2 : ℕ) : ℤ) = 4 := by decide
              rw [h22] at hxEq; norm_num; linarith
            rw [hxc, wnafWeight_two_pow_mul (by decide : 2 ≤ 2) 2 r]; omega
  intro x c hc; exact hall x.natAbs x c le_rfl hc

/-- **Global Optimality Theorem of Canonical NAF (`w = 2`)**:
for EVERY arbitrary `{-1, 0, +1}` signed-binary expansion `L` of `x`, `wnafWeight 2 x ≤ signedBinWeight L`!
Hence canonical NAF achieves the exact global minimum Hamming weight across ALL signed-binary expansions! -/
theorem wnafWeight_two_min_signed_binary (L : List ℤ)
    (hL : ∀ d ∈ L, d = -1 ∨ d = 0 ∨ d = 1) :
    wnafWeight 2 (evalSignedBin L) ≤ signedBinWeight L := by
  induction L with
  | nil => simp [evalSignedBin, signedBinWeight, wnafWeight_zero]
  | cons d tl ih =>
    have hd := hL d (List.mem_cons_self ..)
    have htl := ih (fun e he => hL e (List.mem_cons_of_mem _ he))
    simp only [evalSignedBin, signedBinWeight]
    rcases hd with rfl | rfl | rfl
    · simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte]
      have h1 := wnafWeight_two_add_unit (2 * evalSignedBin tl) (-1) (Or.inr rfl)
      have h2 : wnafWeight 2 (2 * evalSignedBin tl) = wnafWeight 2 (evalSignedBin tl) := by
        have := wnafWeight_two_pow_mul (by decide : 2 ≤ 2) 1 (evalSignedBin tl); simpa using this
      rw [show (-1 : ℤ) + 2 * evalSignedBin tl = 2 * evalSignedBin tl + (-1) by ring]; omega
    · simp only [↓reduceIte, zero_add]
      have h2 : wnafWeight 2 (2 * evalSignedBin tl) = wnafWeight 2 (evalSignedBin tl) := by
        have := wnafWeight_two_pow_mul (by decide : 2 ≤ 2) 1 (evalSignedBin tl); simpa using this
      omega
    · simp only [show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
      have h1 := wnafWeight_two_add_unit (2 * evalSignedBin tl) 1 (Or.inl rfl)
      have h2 : wnafWeight 2 (2 * evalSignedBin tl) = wnafWeight 2 (evalSignedBin tl) := by
        have := wnafWeight_two_pow_mul (by decide : 2 ≤ 2) 1 (evalSignedBin tl); simpa using this
      rw [show (1 : ℤ) + 2 * evalSignedBin tl = 2 * evalSignedBin tl + 1 by ring]; omega

-- === Universal `∀ w ≥ 2` Addition Isolation & Sharp Magnitude Bounds ===

/-- **Universal `w`-NAF Addition Isolation (`∀ w ≥ 2`)**:
if `A ≠ 0`, `Z ≠ 0`, and `wnafTop w A + w ≤ g`, then `A + 2^g * Z` splits with ZERO carry/borrow! -/
theorem wnaf_isolation {w : ℕ} (hw : 2 ≤ w) :
    ∀ {A Z : ℤ} {g : ℕ}, A ≠ 0 → Z ≠ 0 → wnafTop w A + w ≤ g →
      A + (2 : ℤ) ^ g * Z ≠ 0 ∧
      wnafWeight w (A + (2 : ℤ) ^ g * Z) = wnafWeight w A + wnafWeight w Z ∧
      wnafTop w (A + (2 : ℤ) ^ g * Z) = g + wnafTop w Z := by
  have hall : ∀ (n : ℕ) (A Z : ℤ) (g : ℕ), A.natAbs ≤ n → A ≠ 0 → Z ≠ 0 → wnafTop w A + w ≤ g →
      A + (2 : ℤ) ^ g * Z ≠ 0 ∧
      wnafWeight w (A + (2 : ℤ) ^ g * Z) = wnafWeight w A + wnafWeight w Z ∧
      wnafTop w (A + (2 : ℤ) ^ g * Z) = g + wnafTop w Z := by
    intro n; induction n with
    | zero => intro A _ _ hA hAne; omega
    | succ n ih =>
      intro A Z g hA hAne hZne hgap
      by_cases hev : A % 2 = 0
      · rw [wnafTop_even hw hAne hev] at hgap
        have hg1 : 1 ≤ g := by omega
        obtain ⟨g', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
        have hsum_ev : (A + (2 : ℤ) ^ (g' + 1) * Z) % 2 = 0 := by
          rw [pow_succ', mul_assoc]; omega
        have hdiv : (A + (2 : ℤ) ^ (g' + 1) * Z) / 2 = A / 2 + (2 : ℤ) ^ g' * Z := by
          rw [pow_succ', mul_assoc, Int.add_mul_ediv_left _ _ (by decide)]
        obtain ⟨hne', hwt', htop'⟩ := ih (A / 2) Z g' (by omega) (by omega) hZne (by omega)
        have hne : A + (2 : ℤ) ^ (g' + 1) * Z ≠ 0 := by intro h0; rw [h0] at hdiv; simp at hdiv; exact hne' hdiv.symm
        refine ⟨hne, ?_, ?_⟩
        · rw [wnafWeight_even hw hsum_ev, wnafWeight_even hw hev, hdiv, hwt']
        · rw [wnafTop_even hw hne hsum_ev, hdiv, htop']; omega
      · have hg_ge : w ≤ g := by omega
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hg_ge
        have hEq := wdig_add_mul_wquot w A
        have hsum : A + (2 : ℤ) ^ g * Z = wdig w A + ((2 ^ w : ℕ) : ℤ) * (wquot w A + (2 : ℤ) ^ e * Z) := by
          calc A + (2 : ℤ) ^ g * Z = (wdig w A + ((2 ^ w : ℕ) : ℤ) * wquot w A) + (2 : ℤ) ^ (w + e) * Z := by
                rw [he]; exact congrArg (· + (2 : ℤ) ^ (w + e) * Z) hEq.symm
            _ = wdig w A + ((2 ^ w : ℕ) : ℤ) * (wquot w A + (2 : ℤ) ^ e * Z) := by rw [pow_add]; push_cast; ring
        have hsum_odd : (A + (2 : ℤ) ^ g * Z) % 2 ≠ 0 := by
          rw [hsum]; have h2w : ((2 ^ w : ℕ) : ℤ) = 2 * ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast two_pow_w_eq hw
          rw [h2w, mul_assoc]; have := wdig_mod_two hw A; omega
        have hsum_ne : A + (2 : ℤ) ^ g * Z ≠ 0 := by intro h0; rw [h0] at hsum_odd; simp at hsum_odd
        have hq_sum : wquot w (A + (2 : ℤ) ^ g * Z) = wquot w A + (2 : ℤ) ^ e * Z := by
          rw [hsum, wquot_add_mul, wquot_of_wdig_eq w (wdig_idempotent w A), zero_add]
        by_cases hq : wquot w A = 0
        · rw [hq, zero_add] at hq_sum
          have hqne : (2 : ℤ) ^ e * Z ≠ 0 := mul_ne_zero (by positivity) hZne
          refine ⟨hsum_ne, ?_, ?_⟩
          · rw [wnafWeight_odd hw hsum_odd, wnafWeight_odd hw hev, hq, wnafWeight_zero, hq_sum,
              wnafWeight_two_pow_mul hw e Z]
          · rw [wnafTop_odd_ne hw hsum_odd (by rw [hq_sum]; exact hqne), hq_sum,
              wnafTop_two_pow_mul hw e hZne, he]; omega
        · rw [wnafTop_odd_ne hw hev hq] at hgap
          have hlt := wquot_natAbs_lt hw hev
          obtain ⟨hqne, hqwt, hqtop⟩ := ih (wquot w A) Z e (by omega) hq hZne (by omega)
          refine ⟨hsum_ne, ?_, ?_⟩
          · rw [wnafWeight_odd hw hsum_odd, wnafWeight_odd hw hev, hq_sum, hqwt]; omega
          · rw [wnafTop_odd_ne hw hsum_odd (by rw [hq_sum]; exact hqne), hq_sum, hqtop, he]; omega
  intro A Z g; exact hall A.natAbs A Z g le_rfl

/-- **Sharp `w`-NAF Upper Magnitude Bound (`∀ w ≥ 2`)**: `|x| < 2 ^ (wnafTop w x + w - 1)`! -/
theorem wnaf_natAbs_lt {w : ℕ} (hw : 2 ≤ w) (x : ℤ) :
    x.natAbs < 2 ^ (wnafTop w x + w - 1) := by
  have hall : ∀ (n : ℕ) (x : ℤ), x.natAbs ≤ n → x.natAbs < 2 ^ (wnafTop w x + w - 1) := by
    intro n; induction n with
    | zero =>
      intro x hx; have hx0 : x = 0 := by omega
      subst hx0; exact Nat.pow_pos (by decide)
    | succ n ih =>
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; exact Nat.pow_pos (by decide)
      · by_cases hev : x % 2 = 0
        · rw [wnafTop_even hw hx0 hev]
          have h1 := ih (x / 2) (by omega)
          have h2 : 1 + wnafTop w (x / 2) + w - 1 = (wnafTop w (x / 2) + w - 1) + 1 := by omega
          rw [h2, pow_succ']; omega
        · obtain ⟨_, _, _, _, hd_lt⟩ := wdig_odd_props hw hev
          by_cases hq : wquot w x = 0
          · rw [wnafTop_odd_zero hev hq, zero_add]
            have hEq := wdig_add_mul_wquot w x
            rw [hq, mul_zero, add_zero] at hEq
            rwa [← hEq]
          · rw [wnafTop_odd_ne hw hev hq]
            have hlt := wquot_natAbs_lt hw hev
            have h1 := ih (wquot w x) (by omega)
            have hEq := wdig_add_mul_wquot w x
            have hmul : (((2 ^ w : ℕ) : ℤ) * wquot w x).natAbs = 2 ^ w * (wquot w x).natAbs := by
              rw [Int.natAbs_mul]; rfl
            have htri : x.natAbs ≤ (wdig w x).natAbs + 2 ^ w * (wquot w x).natAbs := by
              calc x.natAbs = (wdig w x + ((2 ^ w : ℕ) : ℤ) * wquot w x).natAbs := congrArg Int.natAbs hEq.symm
                _ ≤ (wdig w x).natAbs + (((2 ^ w : ℕ) : ℤ) * wquot w x).natAbs := Int.natAbs_add_le _ _
                _ = (wdig w x).natAbs + 2 ^ w * (wquot w x).natAbs := by rw [hmul]
            have hpow : 2 ^ (w + wnafTop w (wquot w x) + w - 1) =
                2 ^ w * 2 ^ (wnafTop w (wquot w x) + w - 1) := by
              rw [← pow_add]; congr 1; omega
            have h2w : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
            have hq_mul : 2 ^ w * (wquot w x).natAbs + 2 ^ w ≤ 2 ^ w * 2 ^ (wnafTop w (wquot w x) + w - 1) := by
              rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ h1
            omega
  exact hall x.natAbs x le_rfl

/-- **Sharp `w`-NAF Converse Magnitude Bound (`∀ w ≥ 2`)**: `|x| ≤ 2 ^ m → wnafTop w x ≤ m`! -/
theorem wnafTop_le_of_natAbs_le {w : ℕ} (hw : 2 ≤ w) :
    ∀ {m : ℕ} {x : ℤ}, x.natAbs ≤ 2 ^ m → wnafTop w x ≤ m := by
  have hall : ∀ (m : ℕ), ∀ {k : ℕ} {x : ℤ}, k ≤ m → x.natAbs ≤ 2 ^ k → wnafTop w x ≤ k := by
    intro m; induction m with
    | zero =>
      intro k x hk hx
      have hk0 : k = 0 := by omega
      subst hk0; rw [pow_zero] at hx
      by_cases hx0 : x = 0
      · subst hx0; exact Nat.zero_le _
      · have hodd : x % 2 ≠ 0 := by omega
        have hd : wdig w x = x := wdig_eq_self_of_bounds hw
          (by have : 2 ≤ 2 ^ (w - 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)); omega)
          (by have : 2 ≤ 2 ^ (w - 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)); omega)
        rw [wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd)]
    | succ m ih =>
      intro k x hk hx
      by_cases hx0 : x = 0
      · subst hx0; exact Nat.zero_le _
      · cases k with
        | zero =>
          rw [pow_zero] at hx
          have hodd : x % 2 ≠ 0 := by omega
          have hd : wdig w x = x := wdig_eq_self_of_bounds hw
            (by have : 2 ≤ 2 ^ (w - 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)); omega)
            (by have : 2 ≤ 2 ^ (w - 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)); omega)
          rw [wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd)]
        | succ k' =>
          by_cases hev : x % 2 = 0
          · rw [wnafTop_even hw hx0 hev]
            rw [pow_succ'] at hx
            have h1 := ih (k := k') (x := x / 2) (by omega) (by omega)
            omega
          · by_cases hkw : k' + 1 < w
            · have hle : 2 ^ (k' + 1) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              have hne_pow : x.natAbs ≠ 2 ^ (k' + 1) := by
                intro heq; have hevp : (2 ^ (k' + 1)) % 2 = 0 := by rw [pow_succ']; omega
                omega
              have hlt : x.natAbs < 2 ^ (w - 1) := by omega
              have hd : wdig w x = x := wdig_eq_self_of_bounds hw (by omega) (by omega)
              rw [wnafTop_odd_zero hev (wquot_of_wdig_eq w hd)]; exact Nat.zero_le _
            · by_cases hq : wquot w x = 0
              · rw [wnafTop_odd_zero hev hq]; exact Nat.zero_le _
              · rw [wnafTop_odd_ne hw hev hq]
                have hEq := wdig_add_mul_wquot w x
                obtain ⟨_, _, _, _, hd_lt⟩ := wdig_odd_props hw hev
                have hmul : 2 ^ w * (wquot w x).natAbs ≤ x.natAbs + (wdig w x).natAbs := by
                  have h1 : (((2 ^ w : ℕ) : ℤ) * wquot w x).natAbs = 2 ^ w * (wquot w x).natAbs := by
                    rw [Int.natAbs_mul]; rfl
                  rw [← h1, show ((2 ^ w : ℕ) : ℤ) * wquot w x = x - wdig w x by linarith]; omega
                have hpow : 2 ^ (k' + 1) = 2 ^ w * 2 ^ (k' + 1 - w) := by
                  rw [← pow_add]; congr 1; omega
                have h2w : 2 ^ (w - 1) < 2 ^ w := by have := two_pow_w_eq hw; have := Nat.pow_pos (by decide : 0 < 2) (n := w - 1); omega
                have hne_pow : x.natAbs ≠ 2 ^ (k' + 1) := by
                  intro heq; have hevp : (2 ^ (k' + 1)) % 2 = 0 := by rw [pow_succ']; omega
                  omega
                have hq_le : (wquot w x).natAbs ≤ 2 ^ (k' + 1 - w) := by
                  have hlt : 2 ^ w * (wquot w x).natAbs < 2 ^ w * (2 ^ (k' + 1 - w) + 1) := by
                    rw [Nat.mul_add_one]; omega
                  have := Nat.lt_of_mul_lt_mul_left hlt; omega
                have h1 := ih (k := k' + 1 - w) (x := wquot w x) (by omega) hq_le
                omega
  intro m x hx; exact hall m le_rfl hx

end WNAFPrimitives

/-! ## §1. Canonical Realization `WRealizes`, `wnafEncode` Soundness, & Chunk Decomposition -/

section WNAFRealization

inductive WRealizes (w C : ℕ) : ℤ → List (ℕ × ℤ) → ℤ → Prop
  | single (d₀ : ℤ) : wdig w d₀ = d₀ → d₀ % 2 ≠ 0 → WRealizes w C d₀ [] d₀
  | step (d₀ d₁ : ℤ) (g g_real : ℕ) (rest : List (ℕ × ℤ)) (y : ℤ) :
      wdig w d₀ = d₀ → d₀ % 2 ≠ 0 → w ≤ g_real → min g_real C = g →
      WRealizes w C d₁ rest y →
      WRealizes w C d₀ ((g, d₁) :: rest) (d₀ + (2 : ℤ) ^ g_real * y)

theorem wRealizes_props {w C : ℕ} (hw : 2 ≤ w) (hCw : w ≤ C) {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}
    (h : WRealizes w C d₀ rest x) :
    x ≠ 0 ∧ x % 2 ≠ 0 ∧ wdig w x = d₀ ∧ wnafWeight w x = rest.length + 1 ∧
    wdig w d₀ = d₀ ∧ d₀ % 2 ≠ 0 ∧
    (∀ p ∈ rest, w ≤ p.1 ∧ p.1 ≤ C ∧ wdig w p.2 = p.2 ∧ p.2 % 2 ≠ 0) := by
  induction h with
  | single d₀ hd hodd =>
    have hq := wquot_of_wdig_eq w hd
    have hne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
    refine ⟨hne, hodd, hd, ?_, hd, hodd, by simp⟩
    rw [wnafWeight_odd hw hodd, hq, wnafWeight_zero]; rfl
  | step d₀ d₁ g gr rest y hd hodd hgr hcap hrest ih =>
    obtain ⟨hyne, _, _, hywt, hd₁, hd₁odd, hrest_p⟩ := ih
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
    have htop0 : wnafTop w d₀ + w ≤ gr := by
      rw [wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd), zero_add]; exact hgr
    obtain ⟨hxne, hxwt, _⟩ := wnaf_isolation hw hdne hyne htop0
    have hxodd : (d₀ + (2 : ℤ) ^ gr * y) % 2 ≠ 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ gr by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
    have hdig : wdig w (d₀ + (2 : ℤ) ^ gr * y) = d₀ := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hgr
      rw [he, pow_add, mul_assoc]
      have h2w : (2 : ℤ) ^ w = ((2 ^ w : ℕ) : ℤ) := by push_cast; rfl
      rw [h2w, wdig_add_mul, hd]
    have hwd0 : wnafWeight w d₀ = 1 := by
      rw [wnafWeight_odd hw hodd, wquot_of_wdig_eq w hd, wnafWeight_zero]
    refine ⟨hxne, hxodd, hdig, ?_, hd, hodd, ?_⟩
    · rw [hxwt, hwd0, hywt]; simp; omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · refine ⟨?_, ?_, hd₁, hd₁odd⟩
        · subst hcap; exact Nat.le_min.mpr ⟨hgr, hCw⟩
        · subst hcap; exact Nat.min_le_right _ _
      · exact hrest_p p hp'

/-- Leading digit of any positive `WRealizes` integer is strictly positive (`∀ w ≥ 2`)! -/
theorem wRealizes_last_pos {w C : ℕ} (hw : 2 ≤ w) (hCw : w ≤ C) {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}
    (h : WRealizes w C d₀ rest x) (hx : 0 < x) :
    0 < (match rest.getLast? with | none => d₀ | some p => p.2) := by
  induction h with
  | single d₀ _ _ => exact hx
  | step d₀ d₁ g gr rest y hd hodd hgr _ hrest ih =>
    have hlast : (((g, d₁) :: rest).getLast?) =
        match rest.getLast? with | none => some (g, d₁) | some p => some p := by
      cases rest <;> rfl
    have hypos : 0 < y := by
      have hpow : ((2 ^ w : ℕ) : ℤ) ≤ (2 : ℤ) ^ gr := by
        have : 2 ^ w ≤ 2 ^ gr := Nat.pow_le_pow_right (by decide) hgr
        exact_mod_cast this
      by_contra hyle
      have hyne := (wRealizes_props hw hCw hrest).1
      have hyle1 : y ≤ -1 := by omega
      have hle2 : (2 : ℤ) ^ gr * y ≤ -((2 ^ w : ℕ) : ℤ) := by
        have h1 : (2 : ℤ) ^ gr * y ≤ (2 : ℤ) ^ gr * (-1) :=
          Int.mul_le_mul_of_nonneg_left hyle1 (by positivity)
        linarith
      obtain ⟨_, _, _, hd_hi, _⟩ := wdig_odd_props hw hodd
      rw [hd] at hd_hi
      have h2w : ((2 ^ (w - 1) : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
        have := two_pow_w_eq hw; have := Nat.pow_pos (by decide : 0 < 2) (n := w - 1); omega
      omega
    have ih' := ih hypos
    rw [hlast]
    cases hgl : rest.getLast? with
    | none => rw [hgl] at ih'; exact ih'
    | some p => rw [hgl] at ih'; exact ih'

theorem wRealizes_concat {w C : ℕ} (hw : 2 ≤ w) (hCw : w ≤ C) {du dz : ℤ} {ru rz : List (ℕ × ℤ)} {A Z : ℤ}
    (h1 : WRealizes w C du ru A) (h2 : WRealizes w C dz rz Z) {g_real : ℕ} (hg : w ≤ g_real) :
    WRealizes w C du (ru ++ (min g_real C, dz) :: rz) (A + (2 : ℤ) ^ (wnafTop w A + g_real) * Z) := by
  induction h1 with
  | single d₀ hd hodd =>
    rw [wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd), zero_add, List.nil_append]
    exact WRealizes.step d₀ dz (min g_real C) g_real rz Z hd hodd hg rfl h2
  | step d₀ d₁ g gr rest y hd hodd hgr hcap hrest ih =>
    have hyne := (wRealizes_props hw hCw hrest).1
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
    have htop0 : wnafTop w d₀ + w ≤ gr := by
      rw [wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd), zero_add]; exact hgr
    have htopA := (wnaf_isolation hw hdne hyne htop0).2.2
    rw [List.cons_append, htopA]
    have heq : (d₀ + (2 : ℤ) ^ gr * y) + (2 : ℤ) ^ (gr + wnafTop w y + g_real) * Z =
        d₀ + (2 : ℤ) ^ gr * (y + (2 : ℤ) ^ (wnafTop w y + g_real) * Z) := by
      rw [show gr + wnafTop w y + g_real = gr + (wnafTop w y + g_real) by omega, pow_add]; ring
    rw [heq]
    exact WRealizes.step d₀ d₁ g gr _ _ hd hodd hgr hcap ih

private theorem wnafEncodeAux_zero (w C f gap : ℕ) : wnafEncodeAux w C f gap 0 = [] := by
  cases f <;> simp [wnafEncodeAux]

private theorem wnafEncodeAux_eq {w C f₁ f₂ gap : ℕ} (hw : 2 ≤ w) {x : ℤ}
    (h₁ : x.natAbs ≤ f₁) (h₂ : x.natAbs ≤ f₂) :
    wnafEncodeAux w C f₁ gap x = wnafEncodeAux w C f₂ gap x := by
  induction f₁ generalizing f₂ gap x with
  | zero => have hx : x = 0 := by omega
            subst hx; exact (wnafEncodeAux_zero w C f₂ gap).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero => have hx : x = 0 := by omega
              subst hx; exact wnafEncodeAux_zero w C (f₁ + 1) gap
    | succ f₂ =>
      simp only [wnafEncodeAux]
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte]
      · simp only [hx, ↓reduceIte]
        by_cases hev : x % 2 = 0
        · simp only [hev, ↓reduceIte]
          exact ih (f₂ := f₂) (x := x / 2) (by omega) (by omega)
        · simp only [hev, ↓reduceIte]
          have hlt := wquot_natAbs_lt hw hev
          rw [ih (f₂ := f₂) (x := wquot w x) (by omega) (by omega)]

theorem wnafEncode_sound {w C : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0) :
    WRealizes w C (wnafEncode w C x).1 (wnafEncode w C x).2 x := by
  have haux : ∀ (n : ℕ) (d₀ : ℤ) (gap : ℕ) (q : ℤ), q.natAbs ≤ n →
      wdig w d₀ = d₀ → d₀ % 2 ≠ 0 → w ≤ gap →
      WRealizes w C d₀ (wnafEncodeAux w C q.natAbs gap q) (d₀ + (2 : ℤ) ^ gap * q) := by
    intro n; induction n with
    | zero =>
      intro d₀ gap q hq hd hodd0 _
      have hq0 : q = 0 := by omega
      subst hq0; simp [wnafEncodeAux_zero]; exact WRealizes.single d₀ hd hodd0
    | succ n ih =>
      intro d₀ gap q hq hd hodd0 hgap
      by_cases hq0 : q = 0
      · subst hq0; simp [wnafEncodeAux_zero]; exact WRealizes.single d₀ hd hodd0
      · obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hq0)
        rw [hf, wnafEncodeAux]; simp only [hq0, ↓reduceIte]
        by_cases hev : q % 2 = 0
        · simp only [hev, ↓reduceIte]
          rw [wnafEncodeAux_eq hw (by omega) le_rfl]
          have hq' : q = 2 * (q / 2) := by omega
          have hrew : d₀ + (2 : ℤ) ^ gap * q = d₀ + (2 : ℤ) ^ (gap + 1) * (q / 2) := by
            calc d₀ + (2 : ℤ) ^ gap * q = d₀ + (2 : ℤ) ^ gap * (2 * (q / 2)) :=
                  congrArg (fun t => d₀ + (2 : ℤ) ^ gap * t) hq'
              _ = d₀ + (2 : ℤ) ^ (gap + 1) * (q / 2) := by rw [pow_succ]; ring
          rw [hrew]
          exact ih d₀ (gap + 1) (q / 2) (by omega) hd hodd0 (by omega)
        · simp only [hev, ↓reduceIte]
          have hlt := wquot_natAbs_lt hw hev
          rw [wnafEncodeAux_eq hw (by omega) le_rfl]
          have hqeq := wdig_add_mul_wquot w q
          have hrew : d₀ + (2 : ℤ) ^ gap * q = d₀ + (2 : ℤ) ^ gap * (wdig w q + (2 : ℤ) ^ w * wquot w q) := by
            have h2w : (2 : ℤ) ^ w = ((2 ^ w : ℕ) : ℤ) := by push_cast; rfl
            rw [h2w, hqeq]
          rw [hrew]
          exact WRealizes.step d₀ (wdig w q) (min gap C) gap _ _ hd hodd0 hgap rfl
            (ih (wdig w q) w (wquot w q) (by omega) (wdig_idempotent w q) (wdig_odd_props hw hev).1 le_rfl)
  unfold wnafEncode; dsimp only
  have h1 := haux (wquot w x).natAbs (wdig w x) w (wquot w x)
    le_rfl (wdig_idempotent w x) (wdig_odd_props hw hodd).1 le_rfl
  have h2w : (2 : ℤ) ^ w = ((2 ^ w : ℕ) : ℤ) := by push_cast; rfl
  rw [h2w, wdig_add_mul_wquot] at h1
  rw [wnafEncodeAux_eq hw le_rfl (le_of_lt (wquot_natAbs_lt hw hodd))] at h1
  exact h1

-- === Chunk Value, Top, & First-Cap Splitter ===

def wChunkVal : ℤ → List (ℕ × ℤ) → ℤ
  | d₀, [] => d₀
  | d₀, (g, d₁) :: rest => d₀ + (2 : ℤ) ^ g * wChunkVal d₁ rest

def wChunkTop : List (ℕ × ℤ) → ℕ
  | [] => 0
  | (g, _) :: rest => g + wChunkTop rest

theorem wChunkVal_props {w : ℕ} (hw : 2 ≤ w) :
    ∀ {d₀ : ℤ} {c : List (ℕ × ℤ)}, wdig w d₀ = d₀ → d₀ % 2 ≠ 0 →
      (∀ p ∈ c, w ≤ p.1 ∧ wdig w p.2 = p.2 ∧ p.2 % 2 ≠ 0) →
      wChunkVal d₀ c ≠ 0 ∧ wChunkVal d₀ c % 2 ≠ 0 ∧ wnafTop w (wChunkVal d₀ c) = wChunkTop c := by
  intro d₀ c; induction c generalizing d₀ with
  | nil =>
    intro hd hodd _
    have hne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
    exact ⟨hne, hodd, wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd)⟩
  | cons p tl ih =>
    intro hd hodd hrest
    rcases p with ⟨g, d₁⟩
    have hp := hrest (g, d₁) (List.mem_cons_self ..)
    obtain ⟨hyne, _, hytop⟩ := ih hp.2.1 hp.2.2 (fun q hq => hrest q (List.mem_cons_of_mem _ hq))
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
    have htop0 : wnafTop w d₀ + w ≤ g := by
      rw [wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd), zero_add]; exact hp.1
    obtain ⟨hne', _, htop'⟩ := wnaf_isolation hw hdne hyne htop0
    have hodd' : (d₀ + (2 : ℤ) ^ g * wChunkVal d₁ tl) % 2 ≠ 0 := by
      have hg1 : 1 ≤ g := by have : w ≤ g := hp.1; omega
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hg1
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
    exact ⟨hne', hodd', by simp [wChunkVal, wChunkTop, htop', hytop]⟩

theorem wRealizes_no_cap {w C : ℕ} {d₀ : ℤ} {c : List (ℕ × ℤ)} {x : ℤ}
    (hc : ∀ p ∈ c, w ≤ p.1 ∧ p.1 < C) (h : WRealizes w C d₀ c x) :
    x = wChunkVal d₀ c := by
  induction c generalizing d₀ x with
  | nil => cases h; rfl
  | cons p tl ih =>
    rcases p with ⟨g, d₁⟩
    cases h with
    | step _ _ _ gr _ y _ _ _ hcap hrest =>
      have hp := hc (g, d₁) (List.mem_cons_self ..)
      have hgr : gr = g := by omega
      subst gr
      rw [wChunkVal, ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) hrest]

theorem wRealizes_split {w C : ℕ} {d₀ d₁ : ℤ} {c rest : List (ℕ × ℤ)} {x : ℤ}
    (hc : ∀ p ∈ c, w ≤ p.1 ∧ p.1 < C)
    (h : WRealizes w C d₀ (c ++ (C, d₁) :: rest) x) :
    ∃ gr ≥ C, ∃ y, WRealizes w C d₁ rest y ∧
      x = wChunkVal d₀ c + (2 : ℤ) ^ (wChunkTop c + gr) * y := by
  induction c generalizing d₀ x with
  | nil =>
    cases h with
    | step _ _ _ gr _ y _ _ _ hcap hrest =>
      exact ⟨gr, by omega, y, hrest, by simp [wChunkVal, wChunkTop]⟩
  | cons p tl ih =>
    rcases p with ⟨g, d'⟩
    cases h with
    | step _ _ _ gr0 _ y0 _ _ _ hcap hrest =>
      have hp := hc (g, d') (List.mem_cons_self ..)
      have hgr0 : gr0 = g := by omega
      subst gr0
      obtain ⟨gr, hgrC, y, hy, hy0⟩ := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) hrest
      refine ⟨gr, hgrC, y, hy, ?_⟩
      simp only [wChunkVal, wChunkTop, hy0]
      rw [show g + wChunkTop tl + gr = g + (wChunkTop tl + gr) by omega, pow_add]; ring

def wSplitFirst (C : ℕ) : List (ℕ × ℤ) → List (ℕ × ℤ) × Option (ℤ × List (ℕ × ℤ))
  | [] => ([], none)
  | (g, d) :: tl =>
    if g = C then ([], some (d, tl))
    else
      let r := wSplitFirst C tl
      ((g, d) :: r.1, r.2)

theorem wSplitFirst_spec {w C : ℕ} {rest : List (ℕ × ℤ)}
    (h : ∀ p ∈ rest, w ≤ p.1 ∧ p.1 ≤ C ∧ wdig w p.2 = p.2 ∧ p.2 % 2 ≠ 0) :
    (∀ p ∈ (wSplitFirst C rest).1, w ≤ p.1 ∧ p.1 < C ∧ wdig w p.2 = p.2 ∧ p.2 % 2 ≠ 0) ∧
    (match (wSplitFirst C rest).2 with
     | none => rest = (wSplitFirst C rest).1
     | some (d₁, rest1) =>
         rest = (wSplitFirst C rest).1 ++ (C, d₁) :: rest1 ∧
         wdig w d₁ = d₁ ∧ d₁ % 2 ≠ 0 ∧
         ∀ p ∈ rest1, w ≤ p.1 ∧ p.1 ≤ C ∧ wdig w p.2 = p.2 ∧ p.2 % 2 ≠ 0) := by
  induction rest with
  | nil => simp [wSplitFirst]
  | cons p tl ih =>
    rcases p with ⟨g, d⟩
    have hp := h (g, d) (List.mem_cons_self ..)
    have htl := fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [wSplitFirst]
    split_ifs with hg
    · subst hg; exact ⟨by simp, ⟨rfl, hp.2.2.1, hp.2.2.2, htl⟩⟩
    · obtain ⟨h1, h2⟩ := ih htl
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hp.1, by omega, hp.2.2.1, hp.2.2.2⟩
        · exact h1 q hq'
      · cases hsp : (wSplitFirst C tl).2 with
        | none => rw [hsp] at h2; exact congrArg ((g, d) :: ·) h2
        | some dr => rcases dr with ⟨d₁, rest1⟩; rw [hsp] at h2; exact ⟨congrArg ((g, d) :: ·) h2.1, h2.2⟩

end WNAFRealization

/-! ## §2. Universal Forward `w`-NAF Carry-Isolation Theorems (`∀ w ≥ 2`, `C ≥ 2w + 2`, ZERO `v` Cap!) -/

section ForwardWNAFIsolation

/-- **Universal `w`-NAF Upper-Chunk `3 * x` Carry Isolation (`∀ w ≥ 2`, `C ≥ 2w + 2`)**:
for any uncapped chunk `A = wChunkVal d₀ c` followed by a `C`-capped gap, `3 * A` isolates with ZERO carry! -/
theorem wnaf_mul3_carry_isolation {w C : ℕ} (hw : 2 ≤ w) (hC : 2 * w + 2 ≤ C)
    {d₀ d₁ : ℤ} {c rest : List (ℕ × ℤ)} {x : ℤ}
    (hc : ∀ p ∈ c, w ≤ p.1 ∧ p.1 < C)
    (hx : WRealizes w C d₀ (c ++ (C, d₁) :: rest) x) :
    let A := wChunkVal d₀ c
    let t := wChunkTop c
    3 * A ≠ 0 ∧ (3 * A) % 2 ≠ 0 ∧ wnafTop w (3 * A) ≤ t + w + 1 ∧
    ∃ gr ≥ C, ∃ z, WRealizes w C d₁ rest z ∧ z ≠ 0 ∧ (3 * z) % 2 ≠ 0 ∧
      3 * x = 3 * A + (2 : ℤ) ^ (t + gr) * (3 * z) ∧
      wnafWeight w (3 * x) = wnafWeight w (3 * A) + wnafWeight w (3 * z) := by
  have hCw : w ≤ C := by omega
  obtain ⟨_, _, _, _, hd₀, hd₀odd, hrest_p⟩ := wRealizes_props hw hCw hx
  have hc_full : ∀ p ∈ c, w ≤ p.1 ∧ wdig w p.2 = p.2 ∧ p.2 % 2 ≠ 0 := by
    intro p hp; have h1 := hrest_p p (List.mem_append_left _ hp); exact ⟨h1.1, h1.2.2⟩
  obtain ⟨hAne, hAodd, hAtop⟩ := wChunkVal_props hw hd₀ hd₀odd hc_full
  obtain ⟨gr, hgrC, z, hz, hx_sp⟩ := wRealizes_split hc hx
  obtain ⟨hzne, hzodd, _, _, _, _, _⟩ := wRealizes_props hw hCw hz
  set A := wChunkVal d₀ c
  set t := wChunkTop c
  have h3Ane : 3 * A ≠ 0 := by omega
  have h3Aodd : (3 * A) % 2 ≠ 0 := by omega
  have h3zne : 3 * z ≠ 0 := by omega
  have h3zodd : (3 * z) % 2 ≠ 0 := by omega
  have h3A_top : wnafTop w (3 * A) ≤ t + w + 1 := by
    have hA_lt := wnaf_natAbs_lt hw A
    rw [hAtop] at hA_lt
    have h3A_abs : (3 * A).natAbs = 3 * A.natAbs := by rw [Int.natAbs_mul]; rfl
    have hpow : 2 ^ (t + w + 1) = 4 * 2 ^ (t + w - 1) := by
      have : t + w + 1 = (t + w - 1) + 2 := by omega
      rw [this, pow_add]; ring
    exact wnafTop_le_of_natAbs_le hw (by omega)
  have hgap : wnafTop w (3 * A) + w ≤ t + gr := by omega
  have h3x : 3 * x = 3 * A + (2 : ℤ) ^ (t + gr) * (3 * z) := by rw [hx_sp]; ring
  obtain ⟨_, h3x_wt, _⟩ := wnaf_isolation hw h3Ane h3zne hgap
  exact ⟨h3Ane, h3Aodd, h3A_top, gr, hgrC, z, hz, hzne, h3zodd, h3x, by rw [h3x, h3x_wt]⟩

/-- **Universal `w`-NAF Forward Syracuse Bottom-Chunk Carry Isolation (`∀ w ≥ 2`, `C ≥ 2w + 2`, ZERO `v` Cap!)**:
the `2`-adic valuation `v₂(3x + 1)` is 100% determined by the bottom chunk `A`, and
`syracuseStep x = bOut + 2^(t + gr - vA) * (3 * z)` isolates in `w`-NAF with ZERO carry for ALL `v ≥ 1`! -/
theorem wnaf_syr_carry_isolation {w C : ℕ} (hw : 2 ≤ w) (hC : 2 * w + 2 ≤ C)
    {x y v : ℕ} {d₀ d₁ : ℤ} {c rest : List (ℕ × ℤ)}
    (hstep : 2 ^ v * y = 3 * x + 1) (hy_odd : y % 2 = 1)
    (hc : ∀ p ∈ c, w ≤ p.1 ∧ p.1 < C)
    (hx : WRealizes w C d₀ (c ++ (C, d₁) :: rest) (x : ℤ)) :
    let A := wChunkVal d₀ c
    let t := wChunkTop c
    let vA := twoVal (3 * A + 1).natAbs
    let bOut : ℤ := (3 * A + 1) / ((2 ^ vA : ℕ) : ℤ)
    v = vA ∧ 1 ≤ vA ∧ vA ≤ t + w ∧
    bOut ≠ 0 ∧ bOut % 2 ≠ 0 ∧ wnafTop w bOut + vA ≤ t + w + 1 ∧
    ∃ gr ≥ C, ∃ z, WRealizes w C d₁ rest z ∧ z ≠ 0 ∧ (3 * z) % 2 ≠ 0 ∧
      (y : ℤ) = bOut + (2 : ℤ) ^ (t + gr - vA) * (3 * z) ∧
      wnafWeight w (y : ℤ) = wnafWeight w bOut + wnafWeight w (3 * z) := by
  have hCw : w ≤ C := by omega
  obtain ⟨_, _, _, _, hd₀, hd₀odd, hrest_p⟩ := wRealizes_props hw hCw hx
  have hc_full : ∀ p ∈ c, w ≤ p.1 ∧ wdig w p.2 = p.2 ∧ p.2 % 2 ≠ 0 := by
    intro p hp; have h1 := hrest_p p (List.mem_append_left _ hp); exact ⟨h1.1, h1.2.2⟩
  obtain ⟨hAne, hAodd, hAtop⟩ := wChunkVal_props hw hd₀ hd₀odd hc_full
  obtain ⟨gr, hgrC, z, hz, hx_sp⟩ := wRealizes_split hc hx
  obtain ⟨hzne, hzodd, _, _, _, _, _⟩ := wRealizes_props hw hCw hz
  set A := wChunkVal d₀ c
  set t := wChunkTop c
  set vA := twoVal (3 * A + 1).natAbs
  set bOut : ℤ := (3 * A + 1) / ((2 ^ vA : ℕ) : ℤ)
  have h3A1_ne : 3 * A + 1 ≠ 0 := by omega
  have h3A1_pos : 0 < (3 * A + 1).natAbs := Int.natAbs_pos.mpr h3A1_ne
  obtain ⟨hpow_mul, hstr_odd⟩ := twoVal_mul_stripTwos h3A1_pos
  change 2 ^ vA * stripTwos (3 * A + 1).natAbs = (3 * A + 1).natAbs at hpow_mul
  have hvA_ge1 : 1 ≤ vA := by
    by_contra h0; have hv0 : vA = 0 := by omega
    rw [hv0, pow_zero, one_mul] at hpow_mul
    have h3A1_ev : (3 * A + 1) % 2 = 0 := by omega
    have hnat_ev : (3 * A + 1).natAbs % 2 = 0 := by omega
    omega
  have h3A1_lt : (3 * A + 1).natAbs < 2 ^ (t + w + 1) := by
    have hA_lt := wnaf_natAbs_lt hw A
    rw [hAtop] at hA_lt
    have hpow : 2 ^ (t + w + 1) = 4 * 2 ^ (t + w - 1) := by
      have : t + w + 1 = (t + w - 1) + 2 := by omega
      rw [this, pow_add]; ring
    have h2ge2 : 2 ≤ 2 ^ (t + w - 1) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hvA_le : vA ≤ t + w := by
    have hle : 2 ^ vA ≤ (3 * A + 1).natAbs := by
      have hs1 : 1 ≤ stripTwos (3 * A + 1).natAbs := by omega
      calc 2 ^ vA = 2 ^ vA * 1 := (mul_one _).symm
        _ ≤ 2 ^ vA * stripTwos (3 * A + 1).natAbs := Nat.mul_le_mul_left _ hs1
        _ = (3 * A + 1).natAbs := hpow_mul
    by_contra hgt
    have hge : 2 ^ (t + w + 1) ≤ 2 ^ vA := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hdiv_exact : ((2 ^ vA : ℕ) : ℤ) * bOut = 3 * A + 1 := by
    have hdvd_nat : 2 ^ vA ∣ (3 * A + 1).natAbs := ⟨stripTwos (3 * A + 1).natAbs, hpow_mul.symm⟩
    have hdvd_int : ((2 ^ vA : ℕ) : ℤ) ∣ (3 * A + 1) := Int.natCast_dvd.mpr hdvd_nat
    exact Int.mul_ediv_cancel' hdvd_int
  have hbOut_abs : bOut.natAbs = stripTwos (3 * A + 1).natAbs := by
    have h1 : 2 ^ vA * bOut.natAbs = 2 ^ vA * stripTwos (3 * A + 1).natAbs := by
      have h2 : (((2 ^ vA : ℕ) : ℤ) * bOut).natAbs = 2 ^ vA * bOut.natAbs := by
        rw [Int.natAbs_mul]; rfl
      rw [← h2, hdiv_exact, hpow_mul]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h1
  have hbOut_ne : bOut ≠ 0 := by intro h0; rw [h0] at hbOut_abs; simp at hbOut_abs; omega
  have hbOut_odd : bOut % 2 ≠ 0 := by omega
  have hbOut_top : wnafTop w bOut + vA ≤ t + w + 1 := by
    have hmul_lt : 2 ^ vA * bOut.natAbs < 2 ^ vA * 2 ^ (t + w + 1 - vA) := by
      rw [hbOut_abs, hpow_mul, ← pow_add, show vA + (t + w + 1 - vA) = t + w + 1 by omega]
      exact h3A1_lt
    have hlt := Nat.lt_of_mul_lt_mul_left hmul_lt
    have htop := wnafTop_le_of_natAbs_le hw (le_of_lt hlt)
    omega
  have h3x1_eq : (3 * x + 1 : ℤ) = ((2 ^ vA : ℕ) : ℤ) * (bOut + (2 : ℤ) ^ (t + gr - vA) * (3 * z)) := by
    have hexp : ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (t + gr - vA) = (2 : ℤ) ^ (t + gr) := by
      have : ((2 ^ vA : ℕ) : ℤ) = (2 : ℤ) ^ vA := by push_cast; rfl
      rw [this, ← pow_add, show vA + (t + gr - vA) = t + gr by omega]
    calc (3 * x + 1 : ℤ) = (3 * A + 1) + (2 : ℤ) ^ (t + gr) * (3 * z) := by rw [hx_sp]; ring
      _ = ((2 ^ vA : ℕ) : ℤ) * bOut + ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (t + gr - vA) * (3 * z) := by
            rw [hdiv_exact, hexp]
      _ = ((2 ^ vA : ℕ) : ℤ) * (bOut + (2 : ℤ) ^ (t + gr - vA) * (3 * z)) := by ring
  set rhs : ℤ := bOut + (2 : ℤ) ^ (t + gr - vA) * (3 * z)
  have hrhs_pos : 0 < rhs := by
    have hpos_lhs : (0 : ℤ) < (3 * x + 1 : ℤ) := by omega
    have hpow_pos : (0 : ℤ) < ((2 ^ vA : ℕ) : ℤ) := by positivity
    rw [h3x1_eq] at hpos_lhs
    nlinarith
  have hrhs_odd : rhs % 2 ≠ 0 := by
    have hg1 : 1 ≤ t + gr - vA := by omega
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hg1
    dsimp only [rhs]; rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
  have hstep_z : ((2 ^ v : ℕ) : ℤ) * (y : ℤ) = ((2 ^ vA : ℕ) : ℤ) * rhs := by
    have : ((2 ^ v * y : ℕ) : ℤ) = (3 * x + 1 : ℤ) := by exact_mod_cast hstep
    rw [Nat.cast_mul] at this; rw [this, h3x1_eq]
  have hv_eq : v = vA := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show v + 1 ≤ vA by omega)
      have h2eq : (y : ℤ) = (2 : ℤ) ^ (1 + k) * rhs := by
        apply mul_left_cancel₀ (show ((2 ^ v : ℕ) : ℤ) ≠ 0 by positivity)
        have hpow : ((2 ^ vA : ℕ) : ℤ) = ((2 ^ v : ℕ) : ℤ) * (2 : ℤ) ^ (1 + k) := by
          rw [hk, show v + 1 + k = v + (1 + k) by omega, pow_add]; push_cast; rfl
        rw [hstep_z, hpow]; ring
      rw [show 1 + k = k + 1 by omega, pow_succ', mul_assoc] at h2eq
      omega
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show vA + 1 ≤ v by omega)
      have h2eq : rhs = (2 : ℤ) ^ (1 + k) * (y : ℤ) := by
        apply mul_left_cancel₀ (show ((2 ^ vA : ℕ) : ℤ) ≠ 0 by positivity)
        have hpow : ((2 ^ v : ℕ) : ℤ) = ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (1 + k) := by
          rw [hk, show vA + 1 + k = vA + (1 + k) by omega, pow_add]; push_cast; rfl
        rw [← hstep_z, hpow]; ring
      rw [show 1 + k = k + 1 by omega, pow_succ', mul_assoc] at h2eq
      omega
  have hy_eq : (y : ℤ) = rhs := by
    apply mul_left_cancel₀ (show ((2 ^ vA : ℕ) : ℤ) ≠ 0 by positivity)
    rw [hv_eq] at hstep_z; exact hstep_z
  have h3zne : 3 * z ≠ 0 := by omega
  have h3zodd : (3 * z) % 2 ≠ 0 := by omega
  have hgap : wnafTop w bOut + w ≤ t + gr - vA := by omega
  obtain ⟨_, hy_wt, _⟩ := wnaf_isolation hw hbOut_ne h3zne hgap
  exact ⟨hv_eq, hvA_ge1, hvA_le, hbOut_ne, hbOut_odd, hbOut_top, gr, hgrC, z, hz, hzne, h3zodd,
    hy_eq, by rw [hy_eq]; exact hy_wt⟩

end ForwardWNAFIsolation

/-! ## §3. Pure-`ℕ` Encoded Keys, Sign-Magnitude `w`-NAF GMP Evaluators, & Sound Checkers -/

section PureNatWNAFEngine

/-- Injective `ℕ` digit code for odd `d ∈ [-(H-1), H-1]` (`H = 2^(w-1)`): `encWDig w d ∈ [1 .. H]`,
satisfying `d > 0 ↔ H / 2 < encWDig w d` and exact negation mirror `encWDig w (-d) = H + 1 - encWDig w d`! -/
def encWDig (w : ℕ) (d : ℤ) : ℕ :=
  ((d + ((2 ^ (w - 1) : ℕ) : ℤ) - 1) / 2).toNat + 1

theorem encWDig_bounds {w : ℕ} (hw : 2 ≤ w) {d : ℤ} (hd : wdig w d = d) (hodd : d % 2 ≠ 0) :
    1 ≤ encWDig w d ∧ encWDig w d ≤ 2 ^ (w - 1) := by
  obtain ⟨_, _, hlo, hhi, _⟩ := wdig_odd_props hw hodd
  rw [hd] at hlo hhi
  unfold encWDig; omega

theorem encWDig_neg {w : ℕ} (hw : 2 ≤ w) {d : ℤ} (hd : wdig w d = d) (hodd : d % 2 ≠ 0) :
    encWDig w (-d) = 2 ^ (w - 1) + 1 - encWDig w d := by
  obtain ⟨_, _, hlo, hhi, _⟩ := wdig_odd_props hw hodd
  rw [hd] at hlo hhi
  have hev := two_pow_half_even hw
  unfold encWDig; omega

theorem encWDig_pos_iff {w : ℕ} (hw : 2 ≤ w) {d : ℤ} (hd : wdig w d = d) (hodd : d % 2 ≠ 0) :
    2 ^ (w - 2) < encWDig w d ↔ 0 < d := by
  obtain ⟨_, _, hlo, hhi, _⟩ := wdig_odd_props hw hodd
  rw [hd] at hlo hhi
  have hpow : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
    have : w - 1 = (w - 2) + 1 := by omega
    conv_lhs => rw [this]; rw [pow_succ']
  unfold encWDig; omega

def keyWStep (w C acc g e : ℕ) : ℕ :=
  let H := 2 ^ (w - 1)
  acc * ((C - w + 1) * (H + 1)) + (g - w) * (H + 1) + e

def keyWNat (w C : ℕ) (e₀ : ℕ) (rest : List (ℕ × ℕ)) : ℕ :=
  rest.foldl (fun acc p => keyWStep w C acc p.1 p.2) e₀

def keyW (w C : ℕ) (d₀ : ℤ) (rest : List (ℕ × ℤ)) : ℕ :=
  keyWNat w C (encWDig w d₀) (rest.map fun p => (p.1, encWDig w p.2))

def keyWAppend (w C : ℕ) (acc : ℕ) (rest : List (ℕ × ℕ)) : ℕ :=
  rest.foldl (fun a p => keyWStep w C a p.1 p.2) acc

theorem keyWNat_eq_keyW (w C : ℕ) (d₀ : ℤ) (rest : List (ℕ × ℤ)) :
    keyWNat w C (encWDig w d₀) (rest.map fun p => (p.1, encWDig w p.2)) = keyW w C d₀ rest := rfl

theorem keyWAppend_eq_keyWNat (w C e₀ : ℕ) (rest : List (ℕ × ℕ)) :
    keyWAppend w C e₀ rest = keyWNat w C e₀ rest := rfl

theorem keyWAppend_step_keyW (w C : ℕ) (d₀ d₁ : ℤ) (r₁ r₂ : List (ℕ × ℤ)) (g : ℕ) :
    keyWAppend w C (keyWStep w C (keyW w C d₀ r₁) g (encWDig w d₁))
      (r₂.map fun p => (p.1, encWDig w p.2)) =
    keyW w C d₀ (r₁ ++ (g, d₁) :: r₂) := by
  simp [keyW, keyWNat, keyWAppend, List.foldl_append]

theorem keyW_lt_stride_pow {w C : ℕ} (hw : 2 ≤ w) (hCw : w ≤ C) {d₀ : ℤ} {rest : List (ℕ × ℤ)}
    (hd₀ : wdig w d₀ = d₀) (hd₀odd : d₀ % 2 ≠ 0)
    (hrest : ∀ p ∈ rest, w ≤ p.1 ∧ p.1 ≤ C ∧ wdig w p.2 = p.2 ∧ p.2 % 2 ≠ 0) :
    keyW w C d₀ rest < ((C - w + 1) * (2 ^ (w - 1) + 1)) ^ (rest.length + 1) := by
  set H := 2 ^ (w - 1)
  set S := (C - w + 1) * (H + 1)
  have haux : ∀ (l : List (ℕ × ℤ)) (acc k : ℕ), acc < S ^ k →
      (∀ p ∈ l, w ≤ p.1 ∧ p.1 ≤ C ∧ wdig w p.2 = p.2 ∧ p.2 % 2 ≠ 0) →
      (l.map fun p => (p.1, encWDig w p.2)).foldl (fun a p => keyWStep w C a p.1 p.2) acc < S ^ (k + l.length) := by
    intro l; induction l with
    | nil => intro acc k hacc _; simpa using hacc
    | cons p tl ih =>
      intro acc k hacc hl
      rcases p with ⟨g, d⟩
      have hp := hl (g, d) (List.mem_cons_self ..)
      have he := encWDig_bounds hw hp.2.2.1 hp.2.2.2
      dsimp only at he
      have hstep_lt : keyWStep w C acc g (encWDig w d) < S ^ (k + 1) := by
        unfold keyWStep; dsimp only
        change acc * S + (g - w) * (H + 1) + encWDig w d < S ^ (k + 1)
        have hstep1 : (g - w) * (H + 1) + encWDig w d < S := by
          have h1 : (g - w) * (H + 1) ≤ (C - w) * (H + 1) := Nat.mul_le_mul_right _ (by omega)
          have h2 : (C - w) * (H + 1) + (H + 1) = S := by dsimp only [S]; rw [Nat.add_one_mul]
          omega
        have h2 : acc * S + S ≤ S ^ k * S := by
          rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right S hacc
        rw [pow_succ]; omega
      have hres := ih (keyWStep w C acc g (encWDig w d)) (k + 1) hstep_lt
        (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      simpa [Nat.add_assoc, Nat.add_comm 1] using hres
  have he0 := encWDig_bounds hw hd₀ hd₀odd
  have hlt0 : encWDig w d₀ < S ^ 1 := by
    rw [pow_one]
    have h1 : 1 * (H + 1) ≤ S := Nat.mul_le_mul_right _ (by omega)
    omega
  have := haux rest (encWDig w d₀) 1 hlt0 hrest
  simpa [keyW, keyWNat, Nat.add_comm 1] using this

-- === Pure-`ℕ` BSTs & Range Checker ===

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

structure WUpEntry where
  e0      : ℕ
  rest    : List (ℕ × ℕ)
  top     : ℕ
  w       : ℕ
  outW    : ℕ
  outTop  : ℕ
  outE0   : ℕ
  outRest : List (ℕ × ℕ)
  deriving DecidableEq

inductive WUpBst
  | leaf
  | node (k : ℕ) (e : WUpEntry) (l r : WUpBst)

def WUpBst.has (x : ℕ) (e : WUpEntry) : WUpBst → Bool
  | .leaf => false
  | .node k v l r => if x == k then decide (v = e) else if x < k then l.has x e else r.has x e

def WUpBst.allLt (bound : ℕ) (p : WUpEntry → Bool) : WUpBst → Bool
  | .leaf => true
  | .node k v l r =>
    if k < bound then p v && l.allLt bound p && r.allLt bound p
    else l.allLt bound p

theorem WUpBst.allLt_of_has {bound : ℕ} {p : WUpEntry → Bool} {x : ℕ} {e : WUpEntry} :
    ∀ {t : WUpBst}, t.allLt bound p = true → t.has x e = true → x < bound → p e = true := by
  intro t; induction t with
  | leaf => intro _ hh; simp [WUpBst.has] at hh
  | node k v l r ihl ihr =>
    intro ha hh hxb
    unfold WUpBst.has at hh
    unfold WUpBst.allLt at ha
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

-- === Sign-Magnitude `ℕ` Representation & Exact `w`-NAF GMP Evaluators ===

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

/-- Pure-`ℕ` odd `w`-NAF step on positive odd `n`: returns `(enc_pos, next_mag)` where
`enc_pos = encWDig w (wdig w n)` and `next_mag = (wquot w n).natAbs = (wquot w n).toNat`. -/
def wStepPos (H M n : ℕ) : ℕ × ℕ :=
  let r := n % M
  if H ≤ r then ((r - H + 1) / 2, n / M + 1)
  else ((r + H + 1) / 2, n / M)

private theorem wStepPos_spec {w : ℕ} (hw : 2 ≤ w) {n : ℕ} (hodd : n % 2 = 1) :
    (wStepPos (2 ^ (w - 1)) (2 ^ w) n).1 = encWDig w (wdig w (n : ℤ)) ∧
    ((wStepPos (2 ^ (w - 1)) (2 ^ w) n).2 : ℤ) = wquot w (n : ℤ) := by
  unfold wStepPos encWDig wdig wquot; dsimp only
  have h2w := two_pow_w_eq hw
  have hev_h := two_pow_half_even hw
  have h2wz : ((2 ^ w : ℕ) : ℤ) = 2 * ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast h2w
  have hmod : ((n : ℤ) % ((2 ^ w : ℕ) : ℤ)) = ((n % 2 ^ w : ℕ) : ℤ) := by exact_mod_cast (Int.natCast_emod n (2 ^ w)).symm
  have hdiv : ((n : ℤ) / ((2 ^ w : ℕ) : ℤ)) = ((n / 2 ^ w : ℕ) : ℤ) := by exact_mod_cast (Int.natCast_ediv n (2 ^ w)).symm
  have hrodd : (n % 2 ^ w) % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ w := ⟨2 ^ (w - 1), h2w⟩
    rw [Nat.mod_mod_of_dvd n h2]; exact hodd
  have hrlt : n % 2 ^ w < 2 ^ w := Nat.mod_lt n (Nat.pow_pos (by decide))
  rw [hmod, hdiv]
  by_cases hge : 2 ^ (w - 1) ≤ n % 2 ^ w
  · have hgez : ((2 ^ (w - 1) : ℕ) : ℤ) ≤ ((n % 2 ^ w : ℕ) : ℤ) := by exact_mod_cast hge
    simp only [hge, hgez, ↓reduceIte]
    exact ⟨by omega, by push_cast; rfl⟩
  · have hltz : ¬ ((2 ^ (w - 1) : ℕ) : ℤ) ≤ ((n % 2 ^ w : ℕ) : ℤ) := by omega
    simp only [hge, hltz, ↓reduceIte]
    exact ⟨by omega, trivial⟩

/-- Pure-`ℕ` `w`-NAF weight (sign-invariant: `wnafWeight w (snVal neg mag) = wnafWeightNatAux w H M mag mag`!). -/
def wnafWeightNatAux (H M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | f + 1, n =>
    if n % 2 == 0 then wnafWeightNatAux H M f (n / 2)
    else 1 + wnafWeightNatAux H M f (wStepPos H M n).2

/-- Pure-`ℕ` `w`-NAF top bit position (sign-invariant!). -/
def wnafTopNatAux (w H M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | f + 1, n =>
    if n % 2 == 0 then 1 + wnafTopNatAux w H M f (n / 2)
    else
      let q := (wStepPos H M n).2
      if q == 0 then 0 else w + wnafTopNatAux w H M f q

/-- Pure-`ℕ` `w`-NAF encoded rest list (flips digits via `H + 1 - e` when `neg = true`!). -/
def wnafEncodeNatAux (w H M C : ℕ) (neg : Bool) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | _ + 1, _, 0 => []
  | f + 1, gap, n =>
    if n % 2 == 0 then wnafEncodeNatAux w H M C neg f (gap + 1) (n / 2)
    else
      let s := wStepPos H M n
      let e := if neg then H + 1 - s.1 else s.1
      (min gap C, e) :: wnafEncodeNatAux w H M C neg f w s.2

def wnafEncodeNat (w H M C : ℕ) (neg : Bool) (n : ℕ) : ℕ × List (ℕ × ℕ) :=
  let s := wStepPos H M n
  let e := if neg then H + 1 - s.1 else s.1
  (e, wnafEncodeNatAux w H M C neg n w s.2)

theorem wnafWeightNatAux_eq {w : ℕ} (hw : 2 ≤ w) :
    ∀ (f n : ℕ), wnafWeightNatAux (2 ^ (w - 1)) (2 ^ w) f n = wnafWeightAux w f (n : ℤ) := by
  intro f; induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro n
    cases n with
    | zero => rfl
    | succ m =>
      simp only [wnafWeightNatAux, wnafWeightAux, show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte]
      by_cases hev : (m + 1) % 2 = 0
      · have hevz : ((m + 1 : ℕ) : ℤ) % 2 = 0 := by exact_mod_cast hev
        simp only [show ((m + 1) % 2 == 0) = true by simp [hev], hevz, ↓reduceIte]
        exact ih ((m + 1) / 2)
      · have hodd : (m + 1) % 2 = 1 := by omega
        have hnez : ((m + 1 : ℕ) : ℤ) % 2 ≠ 0 := by omega
        simp only [show ((m + 1) % 2 == 0) = false by simp [hodd], Bool.false_eq_true, hnez, ↓reduceIte]
        rw [ih, (wStepPos_spec hw hodd).2]

theorem wnafTopNatAux_eq {w : ℕ} (hw : 2 ≤ w) :
    ∀ (f n : ℕ), wnafTopNatAux w (2 ^ (w - 1)) (2 ^ w) f n = wnafTopAux w f (n : ℤ) := by
  intro f; induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro n
    cases n with
    | zero => rfl
    | succ m =>
      simp only [wnafTopNatAux, wnafTopAux, show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte]
      by_cases hev : (m + 1) % 2 = 0
      · have hevz : ((m + 1 : ℕ) : ℤ) % 2 = 0 := by exact_mod_cast hev
        simp only [show ((m + 1) % 2 == 0) = true by simp [hev], hevz, ↓reduceIte]
        rw [ih ((m + 1) / 2)]; rfl
      · have hodd : (m + 1) % 2 = 1 := by omega
        have hnez : ((m + 1 : ℕ) : ℤ) % 2 ≠ 0 := by omega
        simp only [show ((m + 1) % 2 == 0) = false by simp [hodd], Bool.false_eq_true, hnez, ↓reduceIte]
        have hq := (wStepPos_spec hw hodd).2
        by_cases hq0 : (wStepPos (2 ^ (w - 1)) (2 ^ w) (m + 1)).2 = 0
        · have hq0z : wquot w ((m + 1 : ℕ) : ℤ) = 0 := by rw [← hq, hq0]; rfl
          simp only [hq0, beq_self_eq_true, hq0z, ↓reduceIte]
        · have hqnz : wquot w ((m + 1 : ℕ) : ℤ) ≠ 0 := by rw [← hq]; omega
          simp only [show ((wStepPos (2 ^ (w - 1)) (2 ^ w) (m + 1)).2 == 0) = false by simp [hq0],
            Bool.false_eq_true, hqnz, ↓reduceIte]
          rw [ih, hq]

theorem wnafEncodeNatAux_eq {w C : ℕ} (hw : 2 ≤ w) (neg : Bool) :
    ∀ (f gap n : ℕ),
      wnafEncodeNatAux w (2 ^ (w - 1)) (2 ^ w) C neg f gap n =
        (wnafEncodeAux w C f gap (snVal neg n)).map (fun p => (p.1, encWDig w p.2)) := by
  intro f; induction f with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro gap n
    cases n with
    | zero => cases neg <;> simp [wnafEncodeNatAux, snVal, wnafEncodeAux]
    | succ m =>
      have hne : snVal neg (m + 1) ≠ 0 := by cases neg <;> simp [snVal] <;> omega
      simp only [wnafEncodeNatAux, wnafEncodeAux, hne, ↓reduceIte]
      by_cases hev : (m + 1) % 2 = 0
      · have hevz : snVal neg (m + 1) % 2 = 0 := by cases neg <;> simp [snVal] <;> omega
        have hdiv : snVal neg (m + 1) / 2 = snVal neg ((m + 1) / 2) := by
          cases neg
          · simp [snVal]
          · simp [snVal]; omega
        simp only [show ((m + 1) % 2 == 0) = true by simp [hev], hevz, ↓reduceIte]
        rw [ih (gap + 1) ((m + 1) / 2), hdiv]
      · have hodd : (m + 1) % 2 = 1 := by omega
        have hnez : snVal neg (m + 1) % 2 ≠ 0 := by cases neg <;> simp [snVal] <;> omega
        simp only [show ((m + 1) % 2 == 0) = false by simp [hodd], Bool.false_eq_true, hnez, ↓reduceIte]
        obtain ⟨he1, hq1⟩ := wStepPos_spec hw hodd
        cases neg
        · simp only [Bool.false_eq_true, ↓reduceIte, snVal, List.map_cons]
          rw [he1, ih w, snVal]; simp only [Bool.false_eq_true, ↓reduceIte, hq1]
        · simp only [↓reduceIte, snVal, List.map_cons]
          have hodd_z : ((m + 1 : ℕ) : ℤ) % 2 ≠ 0 := by omega
          obtain ⟨hd_neg, hq_neg⟩ := wdig_neg_of_odd hw hodd_z
          have hdig_idem := wdig_idempotent w ((m + 1 : ℕ) : ℤ)
          have hdig_odd := (wdig_odd_props hw hodd_z).1
          have he_neg : 2 ^ (w - 1) + 1 - (wStepPos (2 ^ (w - 1)) (2 ^ w) (m + 1)).1 =
              encWDig w (wdig w (-((m + 1 : ℕ) : ℤ))) := by
            rw [hd_neg, encWDig_neg hw hdig_idem hdig_odd, he1]
          rw [he_neg, ih w, snVal]; simp only [↓reduceIte, hq1, hq_neg]

theorem wnafEncodeNat_eq {w C : ℕ} (hw : 2 ≤ w) (neg : Bool) {n : ℕ} (hodd : n % 2 = 1) :
    wnafEncodeNat w (2 ^ (w - 1)) (2 ^ w) C neg n =
      (encWDig w (wnafEncode w C (snVal neg n)).1,
       (wnafEncode w C (snVal neg n)).2.map (fun p => (p.1, encWDig w p.2))) := by
  unfold wnafEncodeNat wnafEncode; dsimp only
  obtain ⟨he1, hq1⟩ := wStepPos_spec hw hodd
  have habs : (snVal neg n).natAbs = n := snVal_natAbs neg n
  rw [habs]
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, snVal]
    rw [he1, wnafEncodeNatAux_eq hw false, snVal]; simp only [Bool.false_eq_true, ↓reduceIte, hq1]
  · simp only [↓reduceIte, snVal]
    have hodd_z : (n : ℤ) % 2 ≠ 0 := by omega
    obtain ⟨hd_neg, hq_neg⟩ := wdig_neg_of_odd hw hodd_z
    have he_neg : 2 ^ (w - 1) + 1 - (wStepPos (2 ^ (w - 1)) (2 ^ w) n).1 =
        encWDig w (wdig w (-(n : ℤ))) := by
      rw [hd_neg, encWDig_neg hw (wdig_idempotent w (n : ℤ)) (wdig_odd_props hw hodd_z).1, he1]
    rw [he_neg, wnafEncodeNatAux_eq hw true, snVal]; simp only [↓reduceIte, hq1, hq_neg]

/-- Single-pass early-exit positive odd `w`-NAF key evaluator (`none` iff `wnafWeight w n > W`)! -/
def wKeyPosRest (w H M C : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, acc, _, _ => some acc
  | _ + 1, _, acc, _, 0 => some acc
  | f + 1, maxExtra, acc, gap, n =>
    if n % 2 == 0 then wKeyPosRest w H M C f maxExtra acc (gap + 1) (n / 2)
    else if maxExtra == 0 then none
    else
      let s := wStepPos H M n
      wKeyPosRest w H M C f (maxExtra - 1) (keyWStep w C acc (min gap C) s.1) w s.2

def wKeyPosOdd (w H M C W n : ℕ) : Option ℕ :=
  let s := wStepPos H M n
  wKeyPosRest w H M C n (W - 1) s.1 w s.2

private theorem wKeyPosRest_eq {w C : ℕ} (hw : 2 ≤ w) :
    ∀ (f maxExtra acc gap n : ℕ),
      wnafWeightAux w f (n : ℤ) ≤ maxExtra →
      wKeyPosRest w (2 ^ (w - 1)) (2 ^ w) C f maxExtra acc gap n =
        some ((wnafEncodeAux w C f gap (n : ℤ)).foldl (fun a p => keyWStep w C a p.1 (encWDig w p.2)) acc) := by
  intro f; induction f with
  | zero => intro _ _ _ _ _; rfl
  | succ f ih =>
    intro maxExtra acc gap n hwt
    cases n with
    | zero => simp [wKeyPosRest, wnafEncodeAux]
    | succ m =>
      simp only [wKeyPosRest, wnafEncodeAux, show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte]
      simp only [wnafWeightAux, show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte] at hwt
      by_cases hev : (m + 1) % 2 = 0
      · have hevz : ((m + 1 : ℕ) : ℤ) % 2 = 0 := by exact_mod_cast hev
        have hdiv : ((m + 1 : ℕ) : ℤ) / 2 = (((m + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast (Int.natCast_ediv (m + 1) 2).symm
        simp only [show ((m + 1) % 2 == 0) = true by simp [hev], hevz, hdiv, ↓reduceIte] at hwt ⊢
        exact ih maxExtra acc (gap + 1) ((m + 1) / 2) hwt
      · have hodd : (m + 1) % 2 = 1 := by omega
        have hnez : ((m + 1 : ℕ) : ℤ) % 2 ≠ 0 := by omega
        simp only [show ((m + 1) % 2 == 0) = false by simp [hodd], Bool.false_eq_true, hnez, ↓reduceIte] at hwt ⊢
        have hm0 : (maxExtra == 0) = false := by simp [show maxExtra ≠ 0 by omega]
        simp only [hm0, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
        obtain ⟨he1, hq1⟩ := wStepPos_spec hw hodd
        rw [← hq1] at hwt ⊢; rw [he1]
        exact ih (maxExtra - 1) _ w (wStepPos (2 ^ (w - 1)) (2 ^ w) (m + 1)).2 (by omega)

theorem wKeyPosOdd_eq {w C W n : ℕ} (hw : 2 ≤ w) (hW : 1 ≤ W) (hodd : n % 2 = 1)
    (hwt : wnafWeight w (n : ℤ) ≤ W) :
    wKeyPosOdd w (2 ^ (w - 1)) (2 ^ w) C W n = some (keyW w C (wnafEncode w C (n : ℤ)).1 (wnafEncode w C (n : ℤ)).2) := by
  unfold wKeyPosOdd keyW keyWNat wnafEncode; dsimp only
  obtain ⟨he1, hq1⟩ := wStepPos_spec hw hodd
  have hwt1 : wnafWeight w (wquot w (n : ℤ)) ≤ W - 1 := by
    have := wnafWeight_odd hw (by omega : (n : ℤ) % 2 ≠ 0); omega
  have hlt := wquot_natAbs_lt hw (by omega : (n : ℤ) % 2 ≠ 0)
  have hwt_aux : wnafWeightAux w n (((wStepPos (2 ^ (w - 1)) (2 ^ w) n).2 : ℕ) : ℤ) ≤ W - 1 := by
    rw [hq1, wnafWeightAux_eq hw (by omega) le_rfl]; exact hwt1
  have hres := wKeyPosRest_eq (C := C) hw n (W - 1) (wStepPos (2 ^ (w - 1)) (2 ^ w) n).1 w
    (wStepPos (2 ^ (w - 1)) (2 ^ w) n).2 hwt_aux
  rw [hres, he1, hq1, List.foldl_map]; rfl

-- === Pure-`ℕ` Digit Enumerators & Upper-Chunk Table Completeness ===

/-- Enumerate all `H = 2^(w-1)` odd digits `d ∈ [-(H-1), H-1]` as `(encWDig w d, neg, mag)`. -/
def wCheckAllDig (w : ℕ) (p : ℕ → Bool → ℕ → Bool) : Bool :=
  let Q := 2 ^ (w - 2)
  checkRange 0 (Q - 1) fun i =>
    let mag := 2 * i + 1
    p (Q - i) true mag && p (Q + 1 + i) false mag

theorem wCheckAllDig_sound {w : ℕ} (hw : 2 ≤ w) {p : ℕ → Bool → ℕ → Bool}
    (h : wCheckAllDig w p = true) {d : ℤ} (hd : wdig w d = d) (hodd : d % 2 ≠ 0) :
    p (encWDig w d) (decide (d < 0)) d.natAbs = true := by
  unfold wCheckAllDig at h; dsimp only at h
  obtain ⟨_, _, hlo, hhi, hdabs⟩ := wdig_odd_props hw hodd
  rw [hd] at hlo hhi hdabs
  have hH : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
    have : w - 1 = (w - 2) + 1 := by omega
    conv_lhs => rw [this]; rw [pow_succ']
  have hQpos : 1 ≤ 2 ^ (w - 2) := Nat.pow_pos (by decide)
  have hd_odd_nat : d.natAbs % 2 = 1 := by omega
  set i := (d.natAbs - 1) / 2
  have h1 := checkRange_sound h (g := i) (Nat.zero_le _) (by omega)
  simp only [Bool.and_eq_true] at h1
  have hmag : 2 * i + 1 = d.natAbs := by omega
  by_cases hneg : d < 0
  · have he : 2 ^ (w - 2) - i = encWDig w d := by unfold encWDig; omega
    simpa [hneg, hmag, he] using h1.1
  · have he : 2 ^ (w - 2) + 1 + i = encWDig w d := by unfold encWDig; omega
    simpa [hneg, hmag, he] using h1.2

def wAllFromNat (w C : ℕ) (f : ℕ → List (ℕ × ℕ) → Bool → ℕ → ℕ → ℕ → Bool)
    (e₀ : ℕ) : ℕ → List (ℕ × ℕ) → Bool → ℕ → ℕ → ℕ → Bool
  | 0, revC, neg, mag, top, wt => f e₀ revC.reverse neg mag top wt
  | rem + 1, revC, neg, mag, top, wt =>
    f e₀ revC.reverse neg mag top wt &&
    checkRange w (C - 1) fun g =>
      let nt := top + g
      let pw := 2 ^ nt
      wCheckAllDig w fun e dneg dmag =>
        let nxt := snAdd neg mag dneg (dmag * pw)
        wAllFromNat w C f e₀ rem ((g, e) :: revC) nxt.1 nxt.2 nt (wt + 1)

private theorem wChunkVal_eq_add_zero (d₀ : ℤ) (c : List (ℕ × ℤ)) :
    wChunkVal d₀ c = d₀ + wChunkVal 0 c := by
  cases c with
  | nil => simp [wChunkVal]
  | cons p tl => rcases p with ⟨g, d₁⟩; simp [wChunkVal]

theorem wAllFromNat_sound {w C : ℕ} (hw : 2 ≤ w)
    {f : ℕ → List (ℕ × ℕ) → Bool → ℕ → ℕ → ℕ → Bool} {e₀ : ℕ} :
    ∀ {rem : ℕ} (pref : List (ℕ × ℕ)) (suf : List (ℕ × ℤ)) (neg : Bool) (mag top wt : ℕ),
      wAllFromNat w C f e₀ rem pref neg mag top wt = true →
      suf.length ≤ rem →
      (∀ p ∈ suf, w ≤ p.1 ∧ p.1 < C ∧ wdig w p.2 = p.2 ∧ p.2 % 2 ≠ 0) →
      ∃ neg' mag',
        snVal neg' mag' = snVal neg mag + (2 : ℤ) ^ top * wChunkVal 0 suf ∧
        f e₀ (pref.reverse ++ suf.map fun p => (p.1, encWDig w p.2))
          neg' mag' (top + wChunkTop suf) (wt + suf.length) = true := by
  intro rem; induction rem with
  | zero =>
    intro pref suf neg mag top wt h hlen _
    cases suf with
    | nil => exact ⟨neg, mag, by simp [wChunkVal], by simpa [wAllFromNat, wChunkTop] using h⟩
    | cons _ _ => simp at hlen
  | succ rem ih =>
    intro pref suf neg mag top wt h hlen hsuf
    simp only [wAllFromNat, Bool.and_eq_true] at h
    cases suf with
    | nil => exact ⟨neg, mag, by simp [wChunkVal], by simpa [wChunkTop] using h.1⟩
    | cons p tl =>
      rcases p with ⟨g, d⟩
      have hp := hsuf (g, d) (List.mem_cons_self ..)
      have htl := fun q hq => hsuf q (List.mem_cons_of_mem _ hq)
      have h1 := checkRange_sound h.2 hp.1 (by omega)
      have h2 := wCheckAllDig_sound hw h1 hp.2.2.1 hp.2.2.2
      set nxt := snAdd neg mag (decide (d < 0)) (d.natAbs * 2 ^ (top + g))
      obtain ⟨neg', mag', hval', hf'⟩ :=
        ih ((g, encWDig w d) :: pref) tl nxt.1 nxt.2 (top + g) (wt + 1) h2 (by simp at hlen; omega) htl
      have hd_sn : snVal (decide (d < 0)) (d.natAbs * 2 ^ (top + g)) = d * (2 : ℤ) ^ (top + g) := by
        by_cases hneg : d < 0
        · simp only [hneg, decide_true, snVal, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
          rw [← neg_mul, show -(d.natAbs : ℤ) = d by omega]; norm_num
        · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
          rw [show (d.natAbs : ℤ) = d by omega]; norm_num
      have hlist : ((g, encWDig w d) :: pref).reverse ++ tl.map (fun q => (q.1, encWDig w q.2)) =
          pref.reverse ++ ((g, d) :: tl).map (fun q => (q.1, encWDig w q.2)) := by
        simp [List.reverse_cons, List.append_assoc]
      have htop_eq : top + g + wChunkTop tl = top + wChunkTop ((g, d) :: tl) := by simp [wChunkTop]; omega
      have hlen_eq : wt + 1 + tl.length = wt + ((g, d) :: tl).length := by simp; omega
      have hval_eq : snVal neg' mag' = snVal neg mag + (2 : ℤ) ^ top * wChunkVal 0 ((g, d) :: tl) := by
        rw [hval', snAdd_val, hd_sn, wChunkVal, wChunkVal_eq_add_zero d tl, zero_add, pow_add]; ring
      exact ⟨neg', mag', hval_eq, by rwa [hlist, htop_eq, hlen_eq] at hf'⟩

def wCheckUpInNat (w W C : ℕ) (upReg upTop : WUpBst)
    (e₀ : ℕ) (c : List (ℕ × ℕ)) (neg : Bool) (mag top wt : ℕ) : Bool :=
  let H := 2 ^ (w - 1)
  let M := 2 ^ w
  let Q := 2 ^ (w - 2)
  let umag := 3 * mag
  let outW := wnafWeightNatAux H M umag umag
  if W - 1 < outW then true
  else
    let enc := wnafEncodeNat w H M C neg umag
    let e : WUpEntry := ⟨e₀, c, top, wt, outW, wnafTopNatAux w H M umag umag, enc.1, enc.2⟩
    let k := keyWNat w C e₀ c
    let lastPos := match c.getLast? with | none => decide (Q < e₀) | some p => decide (Q < p.2)
    upReg.has k e && (if lastPos then upTop.has k e else true)

def wAllUpOkNat (w W C : ℕ) (upReg upTop : WUpBst) : Bool :=
  wCheckAllDig w fun e₀ neg mag =>
    wAllFromNat w C (wCheckUpInNat w W C upReg upTop) e₀ (W - 2) [] neg mag 0 1

theorem w_has_upEntry {w W C : ℕ} (hw : 2 ≤ w) (hW : 2 ≤ W)
    {upReg upTop : WUpBst} (hok : wAllUpOkNat w W C upReg upTop = true)
    {d₀ : ℤ} {c : List (ℕ × ℤ)}
    (hd₀ : wdig w d₀ = d₀) (hd₀odd : d₀ % 2 ≠ 0)
    (hc : ∀ p ∈ c, w ≤ p.1 ∧ p.1 < C ∧ wdig w p.2 = p.2 ∧ p.2 % 2 ≠ 0)
    (hwt : c.length + 1 ≤ W - 1)
    (hout : wnafWeight w (3 * wChunkVal d₀ c) ≤ W - 1) :
    let U := 3 * wChunkVal d₀ c
    let enc := wnafEncode w C U
    let e : WUpEntry := ⟨encWDig w d₀, c.map (fun p => (p.1, encWDig w p.2)),
      wChunkTop c, c.length + 1, wnafWeight w U, wnafTop w U,
      encWDig w enc.1, enc.2.map (fun p => (p.1, encWDig w p.2))⟩
    upReg.has (keyW w C d₀ c) e = true ∧
    (0 < (match c.getLast? with | none => d₀ | some p => p.2) → upTop.has (keyW w C d₀ c) e = true) := by
  have h1 := wCheckAllDig_sound hw hok hd₀ hd₀odd
  obtain ⟨neg', mag', hval', h2⟩ := wAllFromNat_sound hw [] c (decide (d₀ < 0)) d₀.natAbs 0 1 h1 (by omega) hc
  have hd0_sn : snVal (decide (d₀ < 0)) d₀.natAbs = d₀ := by
    by_cases hneg : d₀ < 0
    · simp only [hneg, decide_true, snVal, ↓reduceIte]; omega
    · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte]; omega
  have hval_eq : snVal neg' mag' = wChunkVal d₀ c := by
    rw [hval', hd0_sn, pow_zero, one_mul, ← wChunkVal_eq_add_zero]
  have hU_eq : snVal neg' (3 * mag') = 3 * wChunkVal d₀ c := by
    rw [← hval_eq]; cases neg' <;> simp [snVal]
  have hUnat : (3 * wChunkVal d₀ c).natAbs = 3 * mag' := by rw [← hU_eq, snVal_natAbs]
  have hAodd := (wChunkVal_props hw hd₀ hd₀odd (fun p hp => ⟨(hc p hp).1, (hc p hp).2.2⟩)).2.1
  have h3m_odd : (3 * mag') % 2 = 1 := by
    have : (3 * wChunkVal d₀ c) % 2 ≠ 0 := by omega
    rw [← hU_eq] at this; cases neg' <;> simp [snVal] at this <;> omega
  simp only [List.reverse_nil, List.nil_append, zero_add] at h2
  rw [show 1 + c.length = c.length + 1 by omega] at h2
  unfold wCheckUpInNat at h2; dsimp only at h2
  have hw_eq : wnafWeightNatAux (2 ^ (w - 1)) (2 ^ w) (3 * mag') (3 * mag') = wnafWeight w (3 * wChunkVal d₀ c) := by
    rw [wnafWeightNatAux_eq hw, ← hUnat]
    have : wnafWeight w (3 * wChunkVal d₀ c) = wnafWeight w ((((3 * wChunkVal d₀ c).natAbs : ℕ) : ℤ)) := by
      rw [← hU_eq, snVal_natAbs]; cases neg' <;> simp [snVal, wnafWeight_neg hw]
    rw [this]; rfl
  have ht_eq : wnafTopNatAux w (2 ^ (w - 1)) (2 ^ w) (3 * mag') (3 * mag') = wnafTop w (3 * wChunkVal d₀ c) := by
    rw [wnafTopNatAux_eq hw, ← hUnat]
    have : wnafTop w (3 * wChunkVal d₀ c) = wnafTop w ((((3 * wChunkVal d₀ c).natAbs : ℕ) : ℤ)) := by
      rw [← hU_eq, snVal_natAbs]; cases neg' <;> simp [snVal, wnafTop_neg hw]
    rw [this]; rfl
  have he_eq : wnafEncodeNat w (2 ^ (w - 1)) (2 ^ w) C neg' (3 * mag') =
      (encWDig w (wnafEncode w C (3 * wChunkVal d₀ c)).1,
       (wnafEncode w C (3 * wChunkVal d₀ c)).2.map (fun p => (p.1, encWDig w p.2))) := by
    rw [wnafEncodeNat_eq hw neg' h3m_odd, hU_eq]
  rw [hw_eq, ht_eq, he_eq, keyWNat_eq_keyW] at h2
  simp only [show ¬ W - 1 < wnafWeight w (3 * wChunkVal d₀ c) by omega, ↓reduceIte, Bool.and_eq_true] at h2
  refine ⟨h2.1, fun hpos => ?_⟩
  have hlp : (match (c.map fun p => (p.1, encWDig w p.2)).getLast? with
      | none => decide (2 ^ (w - 2) < encWDig w d₀)
      | some p => decide (2 ^ (w - 2) < p.2)) = true := by
    rw [List.getLast?_map]
    cases hgl : c.getLast? with
    | none =>
      rw [hgl] at hpos; dsimp only at hpos
      simp only [Option.map_none, decide_eq_true_eq]
      exact (encWDig_pos_iff hw hd₀ hd₀odd).mpr hpos
    | some p =>
      rw [hgl] at hpos; dsimp only at hpos
      have hp := hc p (List.mem_of_getLast? hgl)
      simp only [Option.map_some, decide_eq_true_eq]
      exact (encWDig_pos_iff hw hp.2.2.1 hp.2.2.2).mpr hpos
  have h2r := h2.2
  rw [hlp] at h2r
  simpa using h2r

private theorem wnaf_exp_add_helper {basePos prevOutTop prevTop gr prevShift w C : ℕ}
    (hC : 2 * w + 2 ≤ C) (hgr : C ≤ gr) (h2 : prevShift + prevOutTop ≤ prevTop + w + 1) :
    basePos + prevOutTop + (prevTop + gr - prevShift - prevOutTop) =
      basePos + (prevTop + gr - prevShift) := by omega

private theorem wnaf_top_gap_helper {basePos prevOutTop prevTop gr prevShift w C : ℕ}
    (hC : 2 * w + 2 ≤ C) (hgr : C ≤ gr) (h2 : prevShift + prevOutTop ≤ prevTop + w + 1) :
    (basePos + prevOutTop) + w ≤ basePos + (prevTop + gr - prevShift) := by omega

/-- **100% Pure-`ℕ` Key-Accumulating Weight-Pruned Recursive Forward `w`-NAF Multi-Chunk Checker**! -/
def checkWnafChunksNat (w W C : ℕ) (tree : RankBst) (upReg upTop : WUpBst)
    (srcKey srcW outKey outW prevTop prevShift prevOutTop : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    let stride := (C - w + 1) * (2 ^ (w - 1) + 1)
    let okFinish := upTop.allLt (stride ^ (W - srcW)) fun u =>
      if W < srcW + u.w || W < outW + u.outW then true
      else
        let glo := min C (C + prevTop - (prevShift + prevOutTop))
        let rSrc := tree.get (keyWAppend w C (keyWStep w C srcKey C u.e0) u.rest)
        checkRange glo C fun ng =>
          decide (tree.get (keyWAppend w C (keyWStep w C outKey ng u.outE0) u.outRest) < rSrc)
    let okCont :=
      if fuel == 0 || W < srcW + 2 || W < outW + 2 then true
      else upReg.allLt (stride ^ (W - srcW - 1)) fun u =>
        if W < srcW + u.w + 1 || W < outW + u.outW + 1 then true
        else
          let glo := min C (C + prevTop - (prevShift + prevOutTop))
          let nSrcKey := keyWAppend w C (keyWStep w C srcKey C u.e0) u.rest
          checkRange glo C fun ng =>
            let nOutKey := keyWAppend w C (keyWStep w C outKey ng u.outE0) u.outRest
            checkWnafChunksNat w W C tree upReg upTop
              nSrcKey (srcW + u.w) nOutKey (outW + u.outW) u.top 0 u.outTop fuel
    okFinish && okCont

theorem checkWnafChunksNat_sound {w W C : ℕ} (hw : 2 ≤ w) (hW : 2 ≤ W) (hC : 2 * w + 2 ≤ C)
    {tree : RankBst} {upReg upTop : WUpBst}
    (hup : wAllUpOkNat w W C upReg upTop = true) :
    ∀ {fuel : ℕ} {srcD0 outD0 d₁ : ℤ} {srcRest outRest rest : List (ℕ × ℤ)}
      {basePos prevTop prevShift prevOutTop gr : ℕ} {srcW outW : ℕ} {U_prev y : ℤ},
      checkWnafChunksNat w W C tree upReg upTop
        (keyW w C srcD0 srcRest) srcW (keyW w C outD0 outRest) outW
        prevTop prevShift prevOutTop fuel = true →
      WRealizes w C d₁ rest y →
      0 < y →
      srcW = srcRest.length + 1 →
      outW = outRest.length + 1 →
      1 ≤ srcW → 1 ≤ outW →
      srcW + (rest.length + 1) ≤ W →
      outW + wnafWeight w (3 * y) ≤ W →
      rest.length + 1 ≤ fuel →
      gr ≥ C →
      prevShift ≤ prevTop + w →
      prevShift + prevOutTop ≤ prevTop + w + 1 →
      U_prev ≠ 0 →
      wnafTop w U_prev = basePos + prevOutTop →
      WRealizes w C outD0 outRest U_prev →
      ∃ outD0' outRest',
        WRealizes w C outD0' outRest'
          (U_prev + (2 : ℤ) ^ (basePos + (prevTop + gr - prevShift)) * (3 * y)) ∧
        tree.get (keyW w C outD0' outRest') < tree.get (keyW w C srcD0 (srcRest ++ (C, d₁) :: rest)) := by
  have hCw : w ≤ C := by omega
  intro fuel; induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrf; omega
  | succ fuel ih =>
    intro srcD0 outD0 d₁ srcRest outRest rest basePos prevTop prevShift prevOutTop gr srcW outW U_prev y
      hck hy hy_pos hsrcW houtW hsrcW1 houtW1 htotW houtTotW hrf hgrC hsh_le hslack hUp_ne hUp_top hUp_r
    obtain ⟨hyne, hyodd, _, hywt, hd₁, hd₁odd, hrest_p⟩ := wRealizes_props hw hCw hy
    have hsp := wSplitFirst_spec hrest_p
    simp only [checkWnafChunksNat, Bool.and_eq_true] at hck
    cases hsplit : (wSplitFirst C rest).2 with
    | none =>
      rw [hsplit] at hsp
      set c := (wSplitFirst C rest).1
      have hr_eq : rest = c := hsp.2
      rw [hr_eq] at hy htotW
      have hy_eq : y = wChunkVal d₁ c := wRealizes_no_cap (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.1⟩) hy
      have hlast_pos : 0 < (match c.getLast? with | none => d₁ | some p => p.2) := wRealizes_last_pos hw hCw hy hy_pos
      have hu_has := (w_has_upEntry hw hW hup hd₁ hd₁odd hsp.1 (by omega) (by rw [← hy_eq]; omega)).2 hlast_pos
      have hk_lt : keyW w C d₁ c < ((C - w + 1) * (2 ^ (w - 1) + 1)) ^ (W - srcW) :=
        lt_of_lt_of_le (keyW_lt_stride_pow hw hCw hd₁ hd₁odd (fun p hp => ⟨(hsp.1 p hp).1, le_of_lt (hsp.1 p hp).2.1, (hsp.1 p hp).2.2⟩))
          (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.succ_pos _)) (by omega))
      have hfin := WUpBst.allLt_of_has hck.1 hu_has hk_lt
      simp only [show ¬ W < srcW + (c.length + 1) by omega,
        show ¬ W < outW + wnafWeight w (3 * wChunkVal d₁ c) by rw [← hy_eq]; omega,
        decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hfin
      set U := 3 * y
      have hUodd : U % 2 ≠ 0 := by omega
      have hgap_ge : w ≤ prevTop + gr - prevShift - prevOutTop := by omega
      have hgap_lo : min C (C + prevTop - (prevShift + prevOutTop)) ≤
          min (prevTop + gr - prevShift - prevOutTop) C :=
        Nat.le_min.mpr ⟨by omega, Nat.min_le_left _ _⟩
      have hrank := checkRange_sound hfin hgap_lo (Nat.min_le_right _ _)
      rw [decide_eq_true_eq, ← hy_eq, keyWAppend_step_keyW, keyWAppend_step_keyW] at hrank
      have henc_r := wnafEncode_sound (C := C) hw hUodd
      have hcat := wRealizes_concat hw hCw hUp_r henc_r hgap_ge
      have hexp : wnafTop w U_prev + (prevTop + gr - prevShift - prevOutTop) =
          basePos + (prevTop + gr - prevShift) :=
        hUp_top ▸ wnaf_exp_add_helper hC hgrC hslack
      rw [hexp] at hcat
      refine ⟨outD0, _, hcat, ?_⟩
      rw [hr_eq]; exact hrank
    | some dr =>
      rcases dr with ⟨d₂, rest2⟩
      rw [hsplit] at hsp
      set c := (wSplitFirst C rest).1
      obtain ⟨hr_eq, hd₂, hd₂odd, hrest2_p⟩ := hsp.2
      rw [hr_eq] at hy htotW hrf
      obtain ⟨hUne, hUodd, hUtop, gr2, hgr2C, z, hz, hzne, h3zodd, h3y_eq, h3y_wt⟩ :=
        wnaf_mul3_carry_isolation hw hC (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.1⟩) hy
      set A := wChunkVal d₁ c
      set t := wChunkTop c
      set U := 3 * A
      have hz_pos : 0 < z := by
        have hA_lt : A.natAbs < 2 ^ (t + gr2) := by
          have h2 := wnaf_natAbs_lt hw A
          have hAt := (wChunkVal_props hw hd₁ hd₁odd (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.2⟩)).2.2
          change wnafTop w A = t at hAt
          rw [hAt] at h2
          have hpow : 2 ^ (t + w - 1) ≤ 2 ^ (t + gr2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hA_lt_z : (A.natAbs : ℤ) < (2 : ℤ) ^ (t + gr2) := by exact_mod_cast hA_lt
        have hy_sp : y = A + (2 : ℤ) ^ (t + gr2) * z := by linarith [h3y_eq]
        by_contra hzle
        have hzle1 : z ≤ -1 := by omega
        have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ (t + gr2) := by positivity
        have : (2 : ℤ) ^ (t + gr2) * z ≤ -((2 : ℤ) ^ (t + gr2)) := by
          have h1 := Int.mul_le_mul_of_nonneg_left hzle1 (le_of_lt hpow_pos); linarith
        omega
      have h3zne : 3 * z ≠ 0 := by omega
      have hwt_3z : 1 ≤ wnafWeight w (3 * z) := wnafWeight_pos hw h3zne
      have hwt_U : 1 ≤ wnafWeight w U := wnafWeight_pos hw hUne
      have hlen_c : c.length + 1 + (rest2.length + 1) = (c ++ (C, d₂) :: rest2).length + 1 := by simp; omega
      have hnot_skip : ((fuel == 0) || decide (W < srcW + 2) || decide (W < outW + 2)) = false := by
        simp [show fuel ≠ 0 by simp at hrf; omega,
              show ¬ W < srcW + 2 by omega,
              show ¬ W < outW + 2 by rw [h3y_wt] at houtTotW; omega]
      have hcont := hck.2
      simp only [hnot_skip, Bool.false_eq_true, ↓reduceIte] at hcont
      have hU_wt_le : wnafWeight w U ≤ W - 1 := by rw [h3y_wt] at houtTotW; omega
      have hu_has := (w_has_upEntry hw hW hup hd₁ hd₁odd hsp.1 (by omega) hU_wt_le).1
      have hk_lt : keyW w C d₁ c < ((C - w + 1) * (2 ^ (w - 1) + 1)) ^ (W - srcW - 1) :=
        lt_of_lt_of_le (keyW_lt_stride_pow hw hCw hd₁ hd₁odd (fun p hp => ⟨(hsp.1 p hp).1, le_of_lt (hsp.1 p hp).2.1, (hsp.1 p hp).2.2⟩))
          (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.succ_pos _)) (by omega))
      have hcu := WUpBst.allLt_of_has hcont hu_has hk_lt
      have hnot_w1 : ¬ W < srcW + (c.length + 1) + 1 := by omega
      have hnot_w2 : ¬ W < outW + wnafWeight w (3 * wChunkVal d₁ c) + 1 := by
        change ¬ W < outW + wnafWeight w U + 1; rw [h3y_wt] at houtTotW; omega
      simp only [hnot_w1, hnot_w2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcu
      have hgap_ge : w ≤ prevTop + gr - prevShift - prevOutTop := by omega
      have hgap_lo : min C (C + prevTop - (prevShift + prevOutTop)) ≤
          min (prevTop + gr - prevShift - prevOutTop) C :=
        Nat.le_min.mpr ⟨by omega, Nat.min_le_left _ _⟩
      have hnext := checkRange_sound hcu hgap_lo (Nat.min_le_right _ _)
      rw [keyWAppend_step_keyW, keyWAppend_step_keyW] at hnext
      set K := basePos + (prevTop + gr - prevShift)
      set U_new : ℤ := U_prev + (2 : ℤ) ^ K * U
      have htop_gap : wnafTop w U_prev + w ≤ K := hUp_top ▸ wnaf_top_gap_helper hC hgrC hslack
      obtain ⟨hUnew_ne, _, hUnew_top⟩ := wnaf_isolation hw hUp_ne hUne htop_gap
      have henc_U := wnafEncode_sound (C := C) hw hUodd
      have hUnew_r := wRealizes_concat hw hCw hUp_r henc_U hgap_ge
      have henc_U_len : (wnafEncode w C U).2.length + 1 = wnafWeight w U :=
        (wRealizes_props hw hCw henc_U).2.2.2.1.symm
      have hexp : wnafTop w U_prev + (prevTop + gr - prevShift - prevOutTop) = K :=
        hUp_top ▸ wnaf_exp_add_helper hC hgrC hslack
      rw [hexp] at hUnew_r
      have htot_eq : U_prev + (2 : ℤ) ^ K * (3 * y) =
          U_new + (2 : ℤ) ^ (K + (t + gr2 - 0)) * (3 * z) := by
        rw [h3y_eq, Nat.sub_zero, pow_add]; dsimp only [U_new]; ring
      have hsrcW_new : srcW + (c.length + 1) = (srcRest ++ (C, d₁) :: c).length + 1 := by simp [hsrcW]; omega
      have houtW_new : outW + wnafWeight w U =
          (outRest ++ (min (prevTop + gr - prevShift - prevOutTop) C, (wnafEncode w C U).1) :: (wnafEncode w C U).2).length + 1 := by
        simp [houtW, ← henc_U_len]; omega
      have hrem_tot : srcW + (c.length + 1) + (rest2.length + 1) ≤ W := by omega
      have hrem_out : outW + wnafWeight w U + wnafWeight w (3 * z) ≤ W := by rw [h3y_wt] at houtTotW; omega
      have hrem_fuel : rest2.length + 1 ≤ fuel := by simp at hrf; omega
      obtain ⟨outD0', outRest', hreal', hrank'⟩ :=
        ih (basePos := K) (prevTop := t) (prevShift := 0) (prevOutTop := wnafTop w U) (gr := gr2)
          hnext hz hz_pos
          hsrcW_new houtW_new (by omega) (by omega)
          hrem_tot hrem_out hrem_fuel
          hgr2C (Nat.zero_le _) (by simpa using hUtop) hUnew_ne hUnew_top hUnew_r
      refine ⟨outD0', outRest', ?_, ?_⟩
      · rwa [htot_eq]
      · rw [hr_eq]; simpa [List.append_assoc] using hrank'

/-- Pure-`ℕ` key-accumulating bottom-chunk enumerator (skips negative last digits on `wt = W` leaves!). -/
def wAllBotFromNat (w C : ℕ) (f : ℕ → Bool → Bool → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → Bool → Bool → ℕ → ℕ → ℕ → Bool
  | 0, curKey, lastPos, neg, mag, top, wt => f curKey lastPos neg mag top wt
  | 1, curKey, lastPos, neg, mag, top, wt =>
    let Q := 2 ^ (w - 2)
    f curKey lastPos neg mag top wt &&
    checkRange w (C - 1) fun g =>
      let nt := top + g
      let pw := 2 ^ nt
      checkRange 0 (Q - 1) fun i =>
        let dmag := 2 * i + 1
        let nxt := snAdd neg mag false (dmag * pw)
        f (keyWStep w C curKey g (Q + 1 + i)) true nxt.1 nxt.2 nt (wt + 1)
  | rem + 2, curKey, lastPos, neg, mag, top, wt =>
    f curKey lastPos neg mag top wt &&
    checkRange w (C - 1) fun g =>
      let nt := top + g
      let pw := 2 ^ nt
      wCheckAllDig w fun e dneg dmag =>
        let nxt := snAdd neg mag dneg (dmag * pw)
        wAllBotFromNat w C f (rem + 1) (keyWStep w C curKey g e) (!dneg) nxt.1 nxt.2 nt (wt + 1)

theorem wAllBotFromNat_sound {w C : ℕ} (hw : 2 ≤ w)
    {f : ℕ → Bool → Bool → ℕ → ℕ → ℕ → Bool} :
    ∀ {rem : ℕ} (curKey : ℕ) (lastPos : Bool) (suf : List (ℕ × ℤ)) (neg : Bool) (mag top wt : ℕ),
      wAllBotFromNat w C f rem curKey lastPos neg mag top wt = true →
      suf.length ≤ rem →
      (∀ p ∈ suf, w ≤ p.1 ∧ p.1 < C ∧ wdig w p.2 = p.2 ∧ p.2 % 2 ≠ 0) →
      (suf.length = rem → ∀ p, suf.getLast? = some p → 0 < p.2) →
      ∃ neg' mag',
        snVal neg' mag' = snVal neg mag + (2 : ℤ) ^ top * wChunkVal 0 suf ∧
        f (keyWAppend w C curKey (suf.map fun p => (p.1, encWDig w p.2)))
          (match suf.getLast? with | none => lastPos | some p => decide (0 < p.2))
          neg' mag' (top + wChunkTop suf) (wt + suf.length) = true := by
  intro rem; induction rem with
  | zero =>
    intro curKey lastPos suf neg mag top wt h hlen _ _
    cases suf with
    | nil => exact ⟨neg, mag, by simp [wChunkVal], by simpa [wAllBotFromNat, wChunkTop, keyWAppend] using h⟩
    | cons _ _ => simp at hlen
  | succ rem ih =>
    cases rem with
    | zero =>
      intro curKey lastPos suf neg mag top wt h hlen hsuf hpos
      simp only [wAllBotFromNat, Bool.and_eq_true] at h
      cases suf with
      | nil => exact ⟨neg, mag, by simp [wChunkVal], by simpa [wChunkTop, keyWAppend] using h.1⟩
      | cons p tl =>
        cases tl with
        | cons _ _ => simp at hlen
        | nil =>
          rcases p with ⟨g, d⟩
          have hp := hsuf (g, d) (List.mem_cons_self ..)
          have hd_pos : 0 < d := hpos rfl (g, d) rfl
          obtain ⟨_, _, _, hd_hi, _⟩ := wdig_odd_props hw hp.2.2.2
          rw [hp.2.2.1] at hd_hi
          have hH : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
            have : w - 1 = (w - 2) + 1 := by omega
            conv_lhs => rw [this]; rw [pow_succ']
          have hQpos : 1 ≤ 2 ^ (w - 2) := Nat.pow_pos (by decide)
          set i := (d.toNat - 1) / 2
          have h1 := checkRange_sound h.2 hp.1 (by omega)
          have h2 := checkRange_sound h1 (g := i) (Nat.zero_le _) (by omega)
          have hmag_eq : ((2 * i + 1 : ℕ) : ℤ) = d := by omega
          have he_eq : 2 ^ (w - 2) + 1 + i = encWDig w d := by unfold encWDig; omega
          set nxt := snAdd neg mag false ((2 * i + 1) * 2 ^ (top + g))
          refine ⟨nxt.1, nxt.2, ?_, ?_⟩
          · have h2_sn : snVal false ((2 * i + 1) * 2 ^ (top + g)) = d * (2 : ℤ) ^ (top + g) := by
              simp only [snVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, hmag_eq]; norm_num
            rw [snAdd_val, h2_sn]; simp only [wChunkVal]; rw [pow_add]; ring
          · simp only [List.map_cons, List.map_nil, keyWAppend, List.foldl_cons, List.foldl_nil,
              List.getLast?_singleton, hd_pos, decide_true, wChunkTop, add_zero, List.length_singleton]
            rw [← he_eq]; exact h2
    | succ rem' =>
      intro curKey lastPos suf neg mag top wt h hlen hsuf hpos
      simp only [wAllBotFromNat, Bool.and_eq_true] at h
      cases suf with
      | nil => exact ⟨neg, mag, by simp [wChunkVal], by simpa [wChunkTop, keyWAppend] using h.1⟩
      | cons p tl =>
        rcases p with ⟨g, d⟩
        have hp := hsuf (g, d) (List.mem_cons_self ..)
        have htl := fun q hq => hsuf q (List.mem_cons_of_mem _ hq)
        have h1 := checkRange_sound h.2 hp.1 (by omega)
        have h2 := wCheckAllDig_sound hw h1 hp.2.2.1 hp.2.2.2
        set nxt := snAdd neg mag (decide (d < 0)) (d.natAbs * 2 ^ (top + g))
        have hpos_tl : tl.length = rem' + 1 → ∀ q, tl.getLast? = some q → 0 < q.2 := by
          intro htlen q hq
          have hgl : ((g, d) :: tl).getLast? = some q := by
            cases tl with
            | nil => simp at hq
            | cons _ _ => simpa using hq
          exact hpos (by simp [htlen]) q hgl
        obtain ⟨neg', mag', hval', hf'⟩ :=
          ih (keyWStep w C curKey g (encWDig w d)) (!decide (d < 0)) tl nxt.1 nxt.2 (top + g) (wt + 1)
            h2 (by simp at hlen; omega) htl hpos_tl
        have hd_sn : snVal (decide (d < 0)) (d.natAbs * 2 ^ (top + g)) = d * (2 : ℤ) ^ (top + g) := by
          by_cases hneg : d < 0
          · simp only [hneg, decide_true, snVal, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
            rw [← neg_mul, show -(d.natAbs : ℤ) = d by omega]; norm_num
          · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
            rw [show (d.natAbs : ℤ) = d by omega]; norm_num
        have hval_eq : snVal neg' mag' = snVal neg mag + (2 : ℤ) ^ top * wChunkVal 0 ((g, d) :: tl) := by
          rw [hval', snAdd_val, hd_sn, wChunkVal, wChunkVal_eq_add_zero d tl, zero_add, pow_add]; ring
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
        have htop_eq : top + g + wChunkTop tl = top + wChunkTop ((g, d) :: tl) := by simp [wChunkTop]; omega
        have hlen_eq : wt + 1 + tl.length = wt + ((g, d) :: tl).length := by simp; omega
        exact ⟨neg', mag', hval_eq, by simpa [keyWAppend, hlast_eq, htop_eq, hlen_eq] using hf'⟩

/-- Signed-magnitude `3 * A + 1` in pure `ℕ` (nonzero for all odd `A` since `3 * A + 1 ≠ 0`!):
- `neg = false` (`A = +mag`): `3 * mag + 1 > 0` (`neg' = false`)
- `neg = true` (`A = -mag`, `mag ≥ 1`): `3 * (-mag) + 1 = -(3 * mag - 1) < 0` (`neg' = true`, `mag' = 3 * mag - 1 ≥ 2`)! -/
def fwdNumNat (neg : Bool) (mag : ℕ) : ℕ :=
  if neg then 3 * mag - 1 else 3 * mag + 1

private theorem fwdNumNat_spec (neg : Bool) {mag : ℕ} (hm : 1 ≤ mag) :
    snVal neg (fwdNumNat neg mag) = 3 * snVal neg mag + 1 := by
  cases neg
  · simp only [fwdNumNat, snVal, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
  · simp only [fwdNumNat, snVal, ↓reduceIte]
    have : ((3 * mag - 1 : ℕ) : ℤ) = 3 * (mag : ℤ) - 1 := by omega
    rw [this]; ring

/-- **100% Pure-`ℕ` Multi-Chunk Forward `w`-NAF Bottom Checker** (covers `NAF (w=2, W=5)` & `wNAF_3 (W=3)`!). -/
def checkWnafBotNat (w W C : ℕ) (tree : RankBst) (upReg upTop : WUpBst)
    (srcKey : ℕ) (lastPos neg : Bool) (mag top wt : ℕ) : Bool :=
  let H := 2 ^ (w - 1)
  let M := 2 ^ w
  let okR1 :=
    if !lastPos || neg || mag ≤ 1 then true
    else
      let y := stripTwos (3 * mag + 1)
      if y ≤ 1 then true
      else match wKeyPosOdd w H M C W y with
        | none => true
        | some ky => decide (tree.get ky < tree.get srcKey)
  let okGe2 :=
    if W ≤ wt then true
    else
      let num := fwdNumNat neg mag
      let vA := twoVal num
      let bmag := stripTwos num
      let wb := wnafWeightNatAux H M bmag bmag
      if W ≤ wb then true
      else
        let encB := wnafEncodeNat w H M C neg bmag
        let topB := wnafTopNatAux w H M bmag bmag
        checkWnafChunksNat w W C tree upReg upTop srcKey wt (keyWNat w C encB.1 encB.2) wb
          top vA topB (W - wt)
  okR1 && okGe2

def checkWnafBotRowNat (w W C : ℕ) (tree : RankBst) (upReg upTop : WUpBst)
    (e₀ : ℕ) (neg : Bool) (mag : ℕ) : Bool :=
  wAllBotFromNat w C (checkWnafBotNat w W C tree upReg upTop) (W - 1) e₀ (!neg) neg mag 0 1

/-- **Unified Soundness of `checkWnafBotNat` (`∀ w ≥ 2`, `C ≥ 2w + 2`, `∀ v ≥ 1`, ZERO `v` Cap!)**! -/
theorem checkWnafBotNat_sound {w W C : ℕ} (hw : 2 ≤ w) (hW : 2 ≤ W) (hC : 2 * w + 2 ≤ C)
    {tree : RankBst} {upReg upTop : WUpBst}
    (hup : wAllUpOkNat w W C upReg upTop = true)
    (hbots : wCheckAllDig w (checkWnafBotRowNat w W C tree upReg upTop) = true) :
    ∀ {x y v : ℕ} {d₀ : ℤ} {rest : List (ℕ × ℤ)},
      2 ^ v * y = 3 * x + 1 →
      x % 2 = 1 → 1 < x → y % 2 = 1 → 1 < y →
      WRealizes w C d₀ rest (x : ℤ) → rest.length + 1 ≤ W →
      wnafWeight w (y : ℤ) ≤ W →
      ∃ d₀' rest', WRealizes w C d₀' rest' (y : ℤ) ∧
        rest'.length + 1 ≤ W ∧
        tree.get (keyW w C d₀' rest') < tree.get (keyW w C d₀ rest) := by
  have hCw : w ≤ C := by omega
  intro x y v d₀ rest hstep hx_odd hx_gt hy_odd hy_gt hx hlen hwy
  obtain ⟨_, _, _, _, hd₀, hd₀odd, hrest_p⟩ := wRealizes_props hw hCw hx
  have hrow := wCheckAllDig_sound hw hbots hd₀ hd₀odd
  have hd0_sn : snVal (decide (d₀ < 0)) d₀.natAbs = d₀ := by
    by_cases hneg : d₀ < 0
    · simp only [hneg, decide_true, snVal, ↓reduceIte]; omega
    · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte]; omega
  have hsp := wSplitFirst_spec hrest_p
  cases hsplit : (wSplitFirst C rest).2 with
  | none =>
    rw [hsplit] at hsp
    set c := (wSplitFirst C rest).1
    have hr_eq : rest = c := hsp.2
    rw [hr_eq] at hx hlen
    have hx_eq : (x : ℤ) = wChunkVal d₀ c := wRealizes_no_cap (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.1⟩) hx
    have hlast_pos : 0 < (match c.getLast? with | none => d₀ | some p => p.2) := wRealizes_last_pos hw hCw hx (by omega)
    have hpos_full : c.length = W - 1 → ∀ p, c.getLast? = some p → 0 < p.2 := by
      intro _ p hp; rw [hp] at hlast_pos; exact hlast_pos
    obtain ⟨neg', mag', hval', hbot⟩ := wAllBotFromNat_sound hw (encWDig w d₀) (!decide (d₀ < 0)) c
      (decide (d₀ < 0)) d₀.natAbs 0 1 hrow (by omega) hsp.1 hpos_full
    have hval_x : snVal neg' mag' = (x : ℤ) := by
      rw [hval', hd0_sn, pow_zero, one_mul, ← wChunkVal_eq_add_zero, ← hx_eq]
    have hneg_f : neg' = false := by
      cases neg'
      · rfl
      · simp [snVal] at hval_x; omega
    have hmag_x : mag' = x := by rw [hneg_f] at hval_x; simp [snVal] at hval_x; exact hval_x
    have hlp : (match c.getLast? with | none => !decide (d₀ < 0) | some p => decide (0 < p.2)) = true := by
      cases hgl : c.getLast? with
      | none => rw [hgl] at hlast_pos; dsimp only at hlast_pos; simp [show ¬ d₀ < 0 by omega]
      | some p => rw [hgl] at hlast_pos; dsimp only at hlast_pos; simp [hlast_pos]
    rw [keyWAppend_eq_keyWNat, keyWNat_eq_keyW, hlp, zero_add,
      show 1 + c.length = c.length + 1 by omega, hneg_f, hmag_x] at hbot
    unfold checkWnafBotNat at hbot; dsimp only at hbot
    simp only [Bool.and_eq_true] at hbot
    have hR1 := hbot.1
    have hystr : stripTwos (3 * x + 1) = y := by
      obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos (by omega : 0 < 3 * x + 1)
      have heq_mul : 2 ^ v * y = 2 ^ twoVal (3 * x + 1) * stripTwos (3 * x + 1) := by rw [hstep, hpm]
      have hv_eq : v = twoVal (3 * x + 1) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show v + 1 ≤ twoVal (3 * x + 1) by omega)
          have hy2 : y = 2 ^ (1 + k) * stripTwos (3 * x + 1) := by
            apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := v))
            rw [heq_mul, hk, show v + 1 + k = v + (1 + k) by omega, pow_add, mul_assoc]
          rw [show 1 + k = k + 1 by omega, pow_succ', mul_assoc] at hy2; omega
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show twoVal (3 * x + 1) + 1 ≤ v by omega)
          have hs2 : stripTwos (3 * x + 1) = 2 ^ (1 + k) * y := by
            apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := twoVal (3 * x + 1)))
            rw [← heq_mul, hk, show twoVal (3 * x + 1) + 1 + k = twoVal (3 * x + 1) + (1 + k) by omega, pow_add, mul_assoc]
          rw [show 1 + k = k + 1 by omega, pow_succ', mul_assoc] at hs2; omega
      rw [hv_eq] at heq_mul
      exact (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) heq_mul).symm
    have hky := wKeyPosOdd_eq (C := C) hw (by omega) hy_odd hwy
    rw [hystr, hky] at hR1
    simp only [Bool.not_true, Bool.false_or, show ¬ x ≤ 1 by omega, show ¬ y ≤ 1 by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hR1
    have henc := wnafEncode_sound (C := C) hw (by omega : (y : ℤ) % 2 ≠ 0)
    have henc_len : (wnafEncode w C (y : ℤ)).2.length + 1 ≤ W := by
      have := (wRealizes_props hw hCw henc).2.2.2.1; omega
    refine ⟨_, _, henc, henc_len, ?_⟩
    rw [hr_eq]; exact hR1
  | some dr =>
    rcases dr with ⟨d₁, rest1⟩
    rw [hsplit] at hsp
    set c := (wSplitFirst C rest).1
    obtain ⟨hr_eq, hd₁, hd₁odd, hrest1_p⟩ := hsp.2
    rw [hr_eq] at hx hlen
    have hc_len : c.length + 1 + (rest1.length + 1) = (c ++ (C, d₁) :: rest1).length + 1 := by simp; omega
    obtain ⟨hv_eq, hvA1, hvA_le, hbOut_ne, hbOut_odd, hbOut_top, gr, hgrC, z, hz, hzne, h3zodd, hy_eq, hy_wt⟩ :=
      wnaf_syr_carry_isolation hw hC hstep hy_odd (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.1⟩) hx
    set A := wChunkVal d₀ c
    set t := wChunkTop c
    set vA := twoVal (3 * A + 1).natAbs
    set bOut : ℤ := (3 * A + 1) / ((2 ^ vA : ℕ) : ℤ)
    have h3zne : 3 * z ≠ 0 := by omega
    have hwt_3z : 1 ≤ wnafWeight w (3 * z) := wnafWeight_pos hw h3zne
    have hwt_bOut : 1 ≤ wnafWeight w bOut := wnafWeight_pos hw hbOut_ne
    have hz_pos : 0 < z := by
      have hbOut_lt : bOut.natAbs < 2 ^ (t + gr - vA) := by
        have h2 := wnaf_natAbs_lt hw bOut
        have hpow : 2 ^ (wnafTop w bOut + w - 1) ≤ 2 ^ (t + gr - vA) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      by_contra hzle
      have hzle1 : z ≤ -1 := by omega
      have h3z_le : 3 * z ≤ -1 := by omega
      have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ (t + gr - vA) := by positivity
      have : (2 : ℤ) ^ (t + gr - vA) * (3 * z) ≤ -((2 : ℤ) ^ (t + gr - vA)) := by
        have h1 := Int.mul_le_mul_of_nonneg_left h3z_le (le_of_lt hpow_pos); linarith
      have hbOut_lt_z : (bOut.natAbs : ℤ) < (2 : ℤ) ^ (t + gr - vA) := by exact_mod_cast hbOut_lt
      have hy_pos : (0 : ℤ) < bOut + (2 : ℤ) ^ (t + gr - vA) * (3 * z) := by rw [← hy_eq]; omega
      omega
    obtain ⟨neg', mag', hval', hbot⟩ := wAllBotFromNat_sound hw (encWDig w d₀) (!decide (d₀ < 0)) c
      (decide (d₀ < 0)) d₀.natAbs 0 1 hrow (by omega) hsp.1 (by omega)
    have hval_A : snVal neg' mag' = A := by
      rw [hval', hd0_sn, pow_zero, one_mul, ← wChunkVal_eq_add_zero]
    have hAne := (wChunkVal_props hw hd₀ hd₀odd (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.2⟩)).1
    have hmag_pos : 1 ≤ mag' := by
      by_contra h0; have hm0 : mag' = 0 := by omega
      rw [hm0] at hval_A; cases neg' <;> simp [snVal] at hval_A <;> exact hAne hval_A.symm
    rw [keyWAppend_eq_keyWNat, keyWNat_eq_keyW, zero_add, show 1 + c.length = c.length + 1 by omega] at hbot
    unfold checkWnafBotNat at hbot; dsimp only at hbot
    simp only [Bool.and_eq_true] at hbot
    have hGe2 := hbot.2
    simp only [show ¬ W ≤ c.length + 1 by omega, ↓reduceIte] at hGe2
    have hnum_val : snVal neg' (fwdNumNat neg' mag') = 3 * A + 1 := by
      rw [fwdNumNat_spec neg' hmag_pos, hval_A]
    have hnum_nat : fwdNumNat neg' mag' = (3 * A + 1).natAbs := by rw [← hnum_val, snVal_natAbs]
    have hvA_nat : twoVal (fwdNumNat neg' mag') = vA := by rw [hnum_nat]
    have hnum_pos : 0 < fwdNumNat neg' mag' := by rw [hnum_nat]; exact Int.natAbs_pos.mpr (by omega)
    obtain ⟨hpm_num, hso_num⟩ := twoVal_mul_stripTwos hnum_pos
    have hbOut_sn : snVal neg' (stripTwos (fwdNumNat neg' mag')) = bOut := by
      dsimp only [bOut]
      rw [← hnum_val, ← hvA_nat]
      have hmul_z : ((2 ^ twoVal (fwdNumNat neg' mag') : ℕ) : ℤ) * snVal neg' (stripTwos (fwdNumNat neg' mag')) =
          snVal neg' (fwdNumNat neg' mag') := by
        cases neg' <;> simp only [snVal, Bool.false_eq_true, ↓reduceIte]
        · exact_mod_cast hpm_num
        · rw [mul_neg]; exact congrArg Neg.neg (by exact_mod_cast hpm_num)
      rw [← hmul_z, Int.mul_ediv_cancel_left _ (by positivity)]
    have hbmag_nat : stripTwos (fwdNumNat neg' mag') = bOut.natAbs := by rw [← hbOut_sn, snVal_natAbs]
    have hwb_eq : wnafWeightNatAux (2 ^ (w - 1)) (2 ^ w) (stripTwos (fwdNumNat neg' mag'))
        (stripTwos (fwdNumNat neg' mag')) = wnafWeight w bOut := by
      rw [wnafWeightNatAux_eq hw]
      have : wnafWeight w bOut = wnafWeight w ((stripTwos (fwdNumNat neg' mag') : ℕ) : ℤ) := by
        rw [← hbOut_sn]; cases neg' <;> simp [snVal, wnafWeight_neg hw]
      rw [this]; rfl
    have htopb_eq : wnafTopNatAux w (2 ^ (w - 1)) (2 ^ w) (stripTwos (fwdNumNat neg' mag'))
        (stripTwos (fwdNumNat neg' mag')) = wnafTop w bOut := by
      rw [wnafTopNatAux_eq hw]
      have : wnafTop w bOut = wnafTop w ((stripTwos (fwdNumNat neg' mag') : ℕ) : ℤ) := by
        rw [← hbOut_sn]; cases neg' <;> simp [snVal, wnafTop_neg hw]
      rw [this]; rfl
    have hencb_eq : wnafEncodeNat w (2 ^ (w - 1)) (2 ^ w) C neg' (stripTwos (fwdNumNat neg' mag')) =
        (encWDig w (wnafEncode w C bOut).1, (wnafEncode w C bOut).2.map (fun p => (p.1, encWDig w p.2))) := by
      rw [wnafEncodeNat_eq hw neg' hso_num, hbOut_sn]
    rw [hwb_eq, htopb_eq, hencb_eq, hvA_nat, keyWNat_eq_keyW] at hGe2
    simp only [show ¬ W ≤ wnafWeight w bOut by omega, ↓reduceIte] at hGe2
    have hencB := wnafEncode_sound (C := C) hw hbOut_odd
    have hencB_len : (wnafEncode w C bOut).2.length + 1 = wnafWeight w bOut :=
      (wRealizes_props hw hCw hencB).2.2.2.1.symm
    obtain ⟨outD0', outRest', hreal', hrank'⟩ :=
      checkWnafChunksNat_sound hw hW hC hup
        (basePos := 0) (prevTop := t) (prevShift := vA) (prevOutTop := wnafTop w bOut) (gr := gr)
        hGe2 hz hz_pos rfl hencB_len.symm (by omega) (by omega)
        (by omega) (by omega) (by omega) hgrC hvA_le (by omega) hbOut_ne (by simp) hencB
    rw [zero_add, ← hy_eq] at hreal'
    have hlen' : outRest'.length + 1 ≤ W := by
      have := (wRealizes_props hw hCw hreal').2.2.2.1; omega
    refine ⟨outD0', outRest', hreal', hlen', ?_⟩
    rw [hr_eq]; exact hrank'

-- === Fast Direct `W = 2` Forward `w`-NAF Row Checker (NO `WUpBst` Needed for `wNAF_4, wNAF_5, wNAF_6`!) ===

/-- 100% pure-`ℕ` direct `W = 2` forward `w`-NAF row checker (uses `wnafWeight w (3*d₁) = 1 ↔ 3*d₁ < H`!). -/
def checkWnafTwoRowNat (w C : ℕ) (tree : RankBst) (e₀ : ℕ) (neg : Bool) (mag : ℕ) : Bool :=
  let H := 2 ^ (w - 1)
  let M := 2 ^ w
  let Q := 2 ^ (w - 2)
  let ok1 :=
    if neg || mag ≤ 1 then true
    else
      let y := stripTwos (3 * mag + 1)
      if y ≤ 1 then true
      else match wKeyPosOdd w H M C 2 y with
        | none => true
        | some ky => decide (tree.get ky < tree.get e₀)
  let okExact := checkRange w (C - 1) fun g =>
    let pw := 2 ^ g
    checkRange 0 (Q - 1) fun i =>
      let d₁ := 2 * i + 1
      let x := if neg then d₁ * pw - mag else d₁ * pw + mag
      if x ≤ 1 then true
      else
        let y := stripTwos (3 * x + 1)
        if y ≤ 1 then true
        else match wKeyPosOdd w H M C 2 y with
          | none => true
          | some ky => decide (tree.get ky < tree.get (keyWStep w C e₀ g (Q + 1 + i)))
  let okIso :=
    let num := fwdNumNat neg mag
    let vA := twoVal num
    let bmag := stripTwos num
    if 2 ≤ wnafWeightNatAux H M bmag bmag then true
    else
      let encB := wnafEncodeNat w H M C neg bmag
      let topB := wnafTopNatAux w H M bmag bmag
      let glo := min C (C - (vA + topB))
      checkRange 0 (Q - 1) fun i =>
        let d₁ := 2 * i + 1
        let U := 3 * d₁
        if H ≤ U then true
        else
          let eU := (U + H + 1) / 2
          let rSrc := tree.get (keyWStep w C e₀ C (Q + 1 + i))
          checkRange glo C fun ng =>
            decide (tree.get (keyWStep w C encB.1 ng eU) < rSrc)
  ok1 && okExact && okIso

theorem checkWnafTwoNat_sound {w C : ℕ} (hw : 2 ≤ w) (hC : 2 * w + 2 ≤ C)
    {tree : RankBst}
    (hrows : wCheckAllDig w (checkWnafTwoRowNat w C tree) = true) :
    ∀ {x y v : ℕ} {d₀ : ℤ} {rest : List (ℕ × ℤ)},
      2 ^ v * y = 3 * x + 1 →
      x % 2 = 1 → 1 < x → y % 2 = 1 → 1 < y →
      WRealizes w C d₀ rest (x : ℤ) → rest.length + 1 ≤ 2 →
      wnafWeight w (y : ℤ) ≤ 2 →
      ∃ d₀' rest', WRealizes w C d₀' rest' (y : ℤ) ∧
        rest'.length + 1 ≤ 2 ∧
        tree.get (keyW w C d₀' rest') < tree.get (keyW w C d₀ rest) := by
  have hCw : w ≤ C := by omega
  have hH : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
    have : w - 1 = (w - 2) + 1 := by omega
    conv_lhs => rw [this]; rw [pow_succ']
  have hQpos : 1 ≤ 2 ^ (w - 2) := Nat.pow_pos (by decide)
  intro x y v d₀ rest hstep hx_odd hx_gt hy_odd hy_gt hx hlen hwy
  obtain ⟨_, _, _, _, hd₀, hd₀odd, hrest_p⟩ := wRealizes_props hw hCw hx
  have hrow := wCheckAllDig_sound hw hrows hd₀ hd₀odd
  unfold checkWnafTwoRowNat at hrow; dsimp only at hrow
  simp only [Bool.and_eq_true] at hrow
  have hystr : stripTwos (3 * x + 1) = y := by
    obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos (by omega : 0 < 3 * x + 1)
    have heq_mul : 2 ^ v * y = 2 ^ twoVal (3 * x + 1) * stripTwos (3 * x + 1) := by rw [hstep, hpm]
    have hv_eq : v = twoVal (3 * x + 1) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show v + 1 ≤ twoVal (3 * x + 1) by omega)
        have hy2 : y = 2 ^ (1 + k) * stripTwos (3 * x + 1) := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := v))
          rw [heq_mul, hk, show v + 1 + k = v + (1 + k) by omega, pow_add, mul_assoc]
        rw [show 1 + k = k + 1 by omega, pow_succ', mul_assoc] at hy2; omega
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show twoVal (3 * x + 1) + 1 ≤ v by omega)
        have hs2 : stripTwos (3 * x + 1) = 2 ^ (1 + k) * y := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := twoVal (3 * x + 1)))
          rw [← heq_mul, hk, show twoVal (3 * x + 1) + 1 + k = twoVal (3 * x + 1) + (1 + k) by omega, pow_add, mul_assoc]
        rw [show 1 + k = k + 1 by omega, pow_succ', mul_assoc] at hs2; omega
    rw [hv_eq] at heq_mul
    exact (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) heq_mul).symm
  have hky := wKeyPosOdd_eq (C := C) hw (by decide) hy_odd hwy
  have hy_odd_z : (y : ℤ) % 2 ≠ 0 := by omega
  cases rest with
  | nil =>
    have hx_eq : (x : ℤ) = d₀ := wRealizes_no_cap (by simp) hx
    have h1 := hrow.1.1
    have hnot_neg : decide (d₀ < 0) = false := by simp [show ¬ d₀ < 0 by omega]
    have hmag_x : d₀.natAbs = x := by omega
    rw [hnot_neg, hmag_x, hystr, hky] at h1
    have hk_src : encWDig w d₀ = keyW w C d₀ [] := rfl
    rw [hk_src] at h1
    simp only [Bool.false_or, show ¬ x ≤ 1 by omega, show ¬ y ≤ 1 by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
    have henc := wnafEncode_sound (C := C) hw hy_odd_z
    exact ⟨_, _, henc, by have := (wRealizes_props hw hCw henc).2.2.2.1; omega, h1⟩
  | cons p tl =>
    cases tl with
    | cons _ _ => simp at hlen
    | nil =>
      rcases p with ⟨g, d₁⟩
      have hd1_pos : 0 < d₁ := by simpa using wRealizes_last_pos hw hCw hx (by omega)
      have hp := hrest_p (g, d₁) (List.mem_cons_self ..)
      obtain ⟨_, _, _, hd1_hi, _⟩ := wdig_odd_props hw hp.2.2.2
      rw [hp.2.2.1] at hd1_hi
      set i := (d₁.toNat - 1) / 2
      have hd1_nat : ((2 * i + 1 : ℕ) : ℤ) = d₁ := by omega
      have he_d1 : 2 ^ (w - 2) + 1 + i = encWDig w d₁ := by unfold encWDig; omega
      by_cases hgC : g < C
      · have hx_eq : (x : ℤ) = d₀ + (2 : ℤ) ^ g * d₁ := by
          have := wRealizes_no_cap (by simp [hp.1, hgC]) hx
          simpa [wChunkVal] using this
        have hEx := checkRange_sound hrow.1.2 hp.1 (by omega)
        have hExi := checkRange_sound hEx (g := i) (Nat.zero_le _) (by omega)
        have hx_nat : (if decide (d₀ < 0) then (2 * i + 1) * 2 ^ g - d₀.natAbs else (2 * i + 1) * 2 ^ g + d₀.natAbs) = x := by
          by_cases hneg : d₀ < 0
          · simp only [hneg, decide_true, ↓reduceIte]
            have h1 : (((2 * i + 1) * 2 ^ g : ℕ) : ℤ) = (2 : ℤ) ^ g * d₁ := by
              rw [Nat.cast_mul, Nat.cast_pow, hd1_nat, mul_comm]; norm_num
            have h2 : -(d₀.natAbs : ℤ) = d₀ := by omega
            omega
          · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
            have h1 : (((2 * i + 1) * 2 ^ g : ℕ) : ℤ) = (2 : ℤ) ^ g * d₁ := by
              rw [Nat.cast_mul, Nat.cast_pow, hd1_nat, mul_comm]; norm_num
            have h2 : (d₀.natAbs : ℤ) = d₀ := by omega
            have h3 : (((2 * i + 1) * 2 ^ g + d₀.natAbs : ℕ) : ℤ) = (x : ℤ) := by
              rw [Nat.cast_add, h1, h2]; linarith [hx_eq]
            exact_mod_cast h3
        rw [hx_nat, hystr, hky, he_d1] at hExi
        have hk_src : keyWStep w C (encWDig w d₀) g (encWDig w d₁) = keyW w C d₀ [(g, d₁)] := rfl
        rw [hk_src] at hExi
        simp only [show ¬ x ≤ 1 by omega, show ¬ y ≤ 1 by omega, ↓reduceIte, decide_eq_true_eq] at hExi
        have henc := wnafEncode_sound (C := C) hw hy_odd_z
        exact ⟨_, _, henc, by have := (wRealizes_props hw hCw henc).2.2.2.1; omega, hExi⟩
      · have hg_eq : g = C := by omega
        subst g
        have hx' : WRealizes w C d₀ ([] ++ (C, d₁) :: []) (x : ℤ) := hx
        obtain ⟨hv_eq, hvA1, hvA_le, hbOut_ne, hbOut_odd, hbOut_top, gr, hgrC, z, hz, hzne, h3zodd, hy_eq, hy_wt⟩ :=
          wnaf_syr_carry_isolation hw hC hstep hy_odd (by simp) hx'
        have hz_eq : z = d₁ := by simpa [wChunkVal] using wRealizes_no_cap (by simp) hz
        rw [hz_eq] at hy_eq hy_wt
        simp only [wChunkVal, wChunkTop, zero_add] at hy_eq hy_wt hv_eq hvA1 hvA_le hbOut_ne hbOut_odd hbOut_top
        set vA := twoVal (3 * d₀ + 1).natAbs
        set bOut : ℤ := (3 * d₀ + 1) / ((2 ^ vA : ℕ) : ℤ)
        set U : ℤ := 3 * d₁
        have hUne : U ≠ 0 := by omega
        have hUodd : U % 2 ≠ 0 := by omega
        have hw_bOut : 1 ≤ wnafWeight w bOut := wnafWeight_pos hw hbOut_ne
        have hw_U : 1 ≤ wnafWeight w U := wnafWeight_pos hw hUne
        have hw_bOut1 : wnafWeight w bOut = 1 := by omega
        have hw_U1 : wnafWeight w U = 1 := by omega
        have hU_lt_H : 3 * (2 * i + 1) < 2 ^ (w - 1) := by
          have hqU : wquot w U = 0 := by
            by_contra hqne
            have h1 := wnafWeight_odd hw hUodd
            have h2 := wnafWeight_pos hw hqne
            omega
          have hEq := wdig_add_mul_wquot w U
          rw [hqU, mul_zero, add_zero] at hEq
          obtain ⟨_, _, _, hU_hi, _⟩ := wdig_odd_props hw hUodd
          rw [hEq] at hU_hi
          have hU_nat : ((3 * (2 * i + 1) : ℕ) : ℤ) = U := by dsimp only [U]; rw [Nat.cast_mul, hd1_nat]; norm_num
          omega
        have hd0_sn : snVal (decide (d₀ < 0)) d₀.natAbs = d₀ := by
          by_cases hneg : d₀ < 0
          · simp only [hneg, decide_true, snVal, ↓reduceIte]; omega
          · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte]; omega
        have hd0_ne : d₀ ≠ 0 := by intro h0; rw [h0] at hd₀odd; simp at hd₀odd
        have hnum_val : snVal (decide (d₀ < 0)) (fwdNumNat (decide (d₀ < 0)) d₀.natAbs) = 3 * d₀ + 1 := by
          rw [fwdNumNat_spec _ (by omega), hd0_sn]
        have hnum_nat : fwdNumNat (decide (d₀ < 0)) d₀.natAbs = (3 * d₀ + 1).natAbs := by
          rw [← hnum_val, snVal_natAbs]
        have hvA_nat : twoVal (fwdNumNat (decide (d₀ < 0)) d₀.natAbs) = vA := by rw [hnum_nat]
        have hnum_pos : 0 < fwdNumNat (decide (d₀ < 0)) d₀.natAbs := by rw [hnum_nat]; exact Int.natAbs_pos.mpr (by omega)
        obtain ⟨hpm_num, hso_num⟩ := twoVal_mul_stripTwos hnum_pos
        have hbOut_sn : snVal (decide (d₀ < 0)) (stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs)) = bOut := by
          dsimp only [bOut]
          rw [← hnum_val, ← hvA_nat]
          have hmul_z : ((2 ^ twoVal (fwdNumNat (decide (d₀ < 0)) d₀.natAbs) : ℕ) : ℤ) *
              snVal (decide (d₀ < 0)) (stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs)) =
              snVal (decide (d₀ < 0)) (fwdNumNat (decide (d₀ < 0)) d₀.natAbs) := by
            cases hdec : decide (d₀ < 0)
            · rw [hdec] at hpm_num; simp only [snVal, Bool.false_eq_true, ↓reduceIte]; exact_mod_cast hpm_num
            · rw [hdec] at hpm_num; simp only [snVal, ↓reduceIte, mul_neg]; exact congrArg Neg.neg (by exact_mod_cast hpm_num)
          rw [← hmul_z, Int.mul_ediv_cancel_left _ (by positivity)]
        have hwb_eq : wnafWeightNatAux (2 ^ (w - 1)) (2 ^ w)
            (stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs))
            (stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs)) = wnafWeight w bOut := by
          rw [wnafWeightNatAux_eq hw]
          have : wnafWeight w bOut = wnafWeight w ((stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs) : ℕ) : ℤ) := by
            rw [← hbOut_sn]; cases decide (d₀ < 0) <;> simp [snVal, wnafWeight_neg hw]
          rw [this]; rfl
        have htopb_eq : wnafTopNatAux w (2 ^ (w - 1)) (2 ^ w)
            (stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs))
            (stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs)) = wnafTop w bOut := by
          rw [wnafTopNatAux_eq hw]
          have : wnafTop w bOut = wnafTop w ((stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs) : ℕ) : ℤ) := by
            rw [← hbOut_sn]; cases decide (d₀ < 0) <;> simp [snVal, wnafTop_neg hw]
          rw [this]; rfl
        have hencb_eq : wnafEncodeNat w (2 ^ (w - 1)) (2 ^ w) C (decide (d₀ < 0))
            (stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs)) =
            (encWDig w (wnafEncode w C bOut).1, (wnafEncode w C bOut).2.map (fun p => (p.1, encWDig w p.2))) := by
          rw [wnafEncodeNat_eq hw _ hso_num, hbOut_sn]
        have hIso := hrow.2
        rw [hwb_eq, htopb_eq, hencb_eq, hvA_nat] at hIso
        simp only [show ¬ 2 ≤ wnafWeight w bOut by omega, ↓reduceIte] at hIso
        have hIi := checkRange_sound hIso (g := i) (Nat.zero_le _) (by omega)
        simp only [show ¬ 2 ^ (w - 1) ≤ 3 * (2 * i + 1) by omega, ↓reduceIte] at hIi
        have hgap_ge : w ≤ gr - vA - wnafTop w bOut := by omega
        have hgap_lo : min C (C - (vA + wnafTop w bOut)) ≤ min (gr - vA - wnafTop w bOut) C :=
          Nat.le_min.mpr ⟨by omega, Nat.min_le_left _ _⟩
        have hrank := checkRange_sound hIi hgap_lo (Nat.min_le_right _ _)
        rw [decide_eq_true_eq, he_d1] at hrank
        have hwdU : wdig w U = U := wdig_eq_self_of_bounds hw (by omega) (by dsimp only [U]; omega)
        have heU_eq : (3 * (2 * i + 1) + 2 ^ (w - 1) + 1) / 2 = encWDig w U := by
          unfold encWDig; dsimp only [U]; omega
        rw [heU_eq] at hrank
        have hk_src : keyWStep w C (encWDig w d₀) C (encWDig w d₁) = keyW w C d₀ [(C, d₁)] := rfl
        have hk_dst : keyWStep w C (encWDig w (wnafEncode w C bOut).1) (min (gr - vA - wnafTop w bOut) C) (encWDig w U) =
            keyW w C (wnafEncode w C bOut).1 [(min (gr - vA - wnafTop w bOut) C, U)] := rfl
        rw [hk_src, hk_dst] at hrank
        have hencB := wnafEncode_sound (C := C) hw hbOut_odd
        have hencB_nil : (wnafEncode w C bOut).2 = [] := by
          have hlenB := (wRealizes_props hw hCw hencB).2.2.2.1
          rw [hw_bOut1] at hlenB
          exact List.eq_nil_of_length_eq_zero (Nat.succ_injective hlenB.symm)
        rw [hencB_nil] at hencB
        have hU_r : WRealizes w C U [] U := WRealizes.single U hwdU hUodd
        have hcat := wRealizes_concat hw hCw hencB hU_r hgap_ge
        rw [List.nil_append, show wnafTop w bOut + (gr - vA - wnafTop w bOut) = gr - vA by omega, ← hy_eq] at hcat
        exact ⟨_, _, hcat, by simp, hrank⟩

-- === Universal Forward `w`-NAF Strict-DAG Global All-Orbit Escape & ALL-K Cycle Theorem ===

private theorem syracuseIter_odd {x : ℕ} (hodd : x % 2 = 1) (i : ℕ) : syracuseIter i x % 2 = 1 := by
  induction i with
  | zero => exact hodd
  | succ i ih => rw [syracuseIter_succ']; exact syracuseStep_mod_two _

/-- **Universal Forward `w`-NAF Strict-DAG Global All-Orbit Escape (`∀ w ≥ 2`, `∀ v_j ≥ 1`, ZERO `v` Cap!)**:
for ANY odd `x > 1`, within `M + 1` odd Syracuse steps the orbit MUST reach `1` OR exceed `wnafWeight w > W`! -/
theorem wnaf_fwd_escape_of_step {w C W M : ℕ} (hw : 2 ≤ w) (hCw : w ≤ C)
    {tree : RankBst} (hmax : tree.maxLe M = true)
    (hstep : ∀ {x y v : ℕ} {d₀ : ℤ} {rest : List (ℕ × ℤ)},
      2 ^ v * y = 3 * x + 1 →
      x % 2 = 1 → 1 < x → y % 2 = 1 → 1 < y →
      WRealizes w C d₀ rest (x : ℤ) → rest.length + 1 ≤ W →
      wnafWeight w (y : ℤ) ≤ W →
      ∃ d₀' rest', WRealizes w C d₀' rest' (y : ℤ) ∧
        rest'.length + 1 ≤ W ∧
        tree.get (keyW w C d₀' rest') < tree.get (keyW w C d₀ rest)) :
    ∀ {x : ℕ}, x % 2 = 1 → 1 < x →
      ∃ i ≤ M + 1, syracuseIter i x = 1 ∨ W + 1 ≤ wnafWeight w (syracuseIter i x : ℤ) := by
  intro x hodd _
  by_contra hno
  push Not at hno
  have hgt_all : ∀ i ≤ M + 1, 1 < syracuseIter i x := by
    intro i hi; have hne1 := (hno i hi).1; have ho := syracuseIter_odd hodd i; omega
  have hwt_all : ∀ i ≤ M + 1, wnafWeight w (syracuseIter i x : ℤ) ≤ W := by
    intro i hi; have := (hno i hi).2; omega
  have hdesc : ∀ k ≤ M + 1, ∃ d₀ rest,
      WRealizes w C d₀ rest (syracuseIter k x : ℤ) ∧
      rest.length + 1 ≤ W ∧
      tree.get (keyW w C d₀ rest) + k ≤ M := by
    intro k; induction k with
    | zero =>
      intro _
      have henc := wnafEncode_sound (C := C) hw (by omega : (x : ℤ) % 2 ≠ 0)
      have hlen : (wnafEncode w C (x : ℤ)).2.length + 1 ≤ W := by
        have h1 := (wRealizes_props hw hCw henc).2.2.2.1
        have h2 := hwt_all 0 (Nat.zero_le _)
        change wnafWeight w (x : ℤ) ≤ W at h2; omega
      exact ⟨_, _, henc, hlen, by simpa using RankBst.get_le_of_maxLe hmax _⟩
    | succ k ih =>
      intro hk
      obtain ⟨d₀, rest, hr, hlen, hbd⟩ := ih (by omega)
      set x' := syracuseIter k x
      set y' := syracuseIter (k + 1) x
      have hy'_eq : y' = syracuseStep x' := syracuseIter_succ' k x
      have hx'_odd : x' % 2 = 1 := syracuseIter_odd hodd k
      have hy'_odd : y' % 2 = 1 := syracuseIter_odd hodd (k + 1)
      have hmul : 2 ^ syracuseVal x' * y' = 3 * x' + 1 := by rw [hy'_eq]; exact syracuseVal_mul_syracuseStep x'
      obtain ⟨d₀', rest', hr', hlen', hlt'⟩ :=
        hstep hmul hx'_odd (hgt_all k (by omega)) hy'_odd (hgt_all (k + 1) hk)
          hr hlen (hwt_all (k + 1) hk)
      exact ⟨d₀', rest', hr', hlen', by omega⟩
  obtain ⟨_, _, _, _, hbad⟩ := hdesc (M + 1) le_rfl
  omega

/-- Immediate ALL-`K` nontrivial cycle corollary (`∀ v_j ≥ 1`, ZERO `v` cap!)! -/
theorem all_K_cycle_of_wnaf_escape {w W M : ℕ}
    (hesc : ∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ M + 1,
      syracuseIter i x = 1 ∨ W + 1 ≤ wnafWeight w (syracuseIter i x : ℤ))
    {K n₀ : ℕ} (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, W + 1 ≤ wnafWeight w (syracuseIter j n₀ : ℤ) := by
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
  rcases hi with h1 | hw
  · exact absurd h1 (hne1 i)
  · exact ⟨i % K, Nat.mod_lt i hK, by rwa [hper i] at hw⟩

end PureNatWNAFEngine

/-! ## §4. Five World-Record Forward `w`-NAF Strict-DAG Certificates (`w = 2..6`, ALL `v_j ≥ 1`, ZERO `v` Cap!) -/

section ForwardWNAFWorldRecords

-- naf2: w=2 C=6 W=5 | nz=1992 ed=3456 max=53
private def naf2Tree : RankBst := (.node 88397 1 (.node 8579 2 (.node 5663 1 (.node 3680 5 (.node 476 26 (.node 338 5 (.node 260 2 (.node 41 7 (.node 26 26 (.node 20 4 (.node 17 1 .leaf .leaf) (.node 23 4 .leaf .leaf)) (.node 35 5 (.node 29 26 .leaf .leaf) (.node 38 2 .leaf .leaf))) (.node 248 9 (.node 242 3 (.node 44 31 .leaf .leaf) (.node 245 28 .leaf .leaf)) (.node 254 9 (.node 251 14 .leaf .leaf) (.node 257 5 .leaf .leaf)))) (.node 299 9 (.node 287 3 (.node 266 7 (.node 263 7 .leaf .leaf) (.node 269 31 .leaf .leaf)) (.node 293 9 (.node 290 28 .leaf .leaf) (.node 296 14 .leaf .leaf))) (.node 311 14 (.node 305 24 (.node 302 10 .leaf .leaf) (.node 308 36 .leaf .leaf)) (.node 332 25 (.node 314 19 .leaf .leaf) (.node 335 11 .leaf .leaf))))) (.node 401 7 (.node 377 25 (.node 350 24 (.node 344 2 (.node 341 7 .leaf .leaf) (.node 347 10 .leaf .leaf)) (.node 356 14 (.node 353 36 .leaf .leaf) (.node 359 2 .leaf .leaf))) (.node 389 2 (.node 383 2 (.node 380 11 .leaf .leaf) (.node 386 2 .leaf .leaf)) (.node 395 12 (.node 392 6 .leaf .leaf) (.node 398 2 .leaf .leaf)))) (.node 440 3 (.node 428 2 (.node 422 13 (.node 404 2 .leaf .leaf) (.node 425 4 .leaf .leaf)) (.node 434 2 (.node 431 2 .leaf .leaf) (.node 437 3 .leaf .leaf))) (.node 467 1 (.node 446 3 (.node 443 2 .leaf .leaf) (.node 449 2 .leaf .leaf)) (.node 473 4 (.node 470 4 .leaf .leaf) .leaf))))) (.node 617 22 (.node 557 6 (.node 518 21 (.node 491 7 (.node 485 5 (.node 479 26 .leaf .leaf) (.node 488 2 .leaf .leaf)) (.node 512 6 (.node 494 31 .leaf .leaf) (.node 515 33 .leaf .leaf))) (.node 530 29 (.node 524 43 (.node 521 14 .leaf .leaf) (.node 527 27 .leaf .leaf)) (.node 536 48 (.node 533 19 .leaf .leaf) (.node 539 31 .leaf .leaf)))) (.node 581 7 (.node 569 26 (.node 563 4 (.node 560 1 .leaf .leaf) (.node 566 4 .leaf .leaf)) (.node 575 29 (.node 572 5 .leaf .leaf) (.node 578 7 .leaf .leaf))) (.node 608 38 (.node 602 30 (.node 584 31 .leaf .leaf) (.node 605 28 .leaf .leaf)) (.node 614 2 (.node 611 8 .leaf .leaf) .leaf)))) (.node 3620 23 (.node 656 14 (.node 629 19 (.node 623 36 (.node 620 7 .leaf .leaf) (.node 626 14 .leaf .leaf)) (.node 650 45 (.node 647 30 .leaf .leaf) (.node 653 38 .leaf .leaf))) (.node 668 36 (.node 662 39 (.node 659 2 .leaf .leaf) (.node 665 24 .leaf .leaf)) (.node 674 19 (.node 671 14 .leaf .leaf) (.node 3617 32 .leaf .leaf)))) (.node 3644 31 (.node 3632 2 (.node 3626 7 (.node 3623 50 .leaf .leaf) (.node 3629 5 .leaf .leaf)) (.node 3638 4 (.node 3635 12 .leaf .leaf) (.node 3641 31 .leaf .leaf))) (.node 3671 9 (.node 3665 16 (.node 3662 20 .leaf .leaf) (.node 3668 3 .leaf .leaf)) (.node 3677 17 (.node 3674 2 .leaf .leaf) .leaf)))))) (.node 4523 3 (.node 3947 22 (.node 3842 6 (.node 3752 42 (.node 3707 13 (.node 3686 3 (.node 3683 3 .leaf .leaf) (.node 3689 4 .leaf .leaf)) (.node 3722 10 (.node 3710 16 .leaf .leaf) (.node 3725 7 .leaf .leaf))) (.node 3797 4 (.node 3767 1 (.node 3755 7 .leaf .leaf) (.node 3770 3 .leaf .leaf)) (.node 3812 1 (.node 3800 4 .leaf .leaf) (.node 3815 5 .leaf .leaf)))) (.node 3866 48 (.node 3854 43 (.node 3848 21 (.node 3845 33 .leaf .leaf) (.node 3851 14 .leaf .leaf)) (.node 3860 29 (.node 3857 27 .leaf .leaf) (.node 3863 19 .leaf .leaf))) (.node 3902 5 (.node 3887 6 (.node 3869 31 .leaf .leaf) (.node 3890 1 .leaf .leaf)) (.node 3932 30 (.node 3905 29 .leaf .leaf) (.node 3935 28 .leaf .leaf))))) (.node 4310 12 (.node 4037 39 (.node 3992 5 (.node 3977 30 (.node 3950 7 .leaf .leaf) (.node 3980 28 .leaf .leaf)) (.node 4022 25 (.node 3995 7 .leaf .leaf) (.node 4025 45 .leaf .leaf))) (.node 4298 50 (.node 4292 8 (.node 4040 24 .leaf .leaf) (.node 4295 23 .leaf .leaf)) (.node 4304 1 (.node 4301 7 .leaf .leaf) (.node 4307 2 .leaf .leaf)))) (.node 4397 1 (.node 4337 20 (.node 4316 1 (.node 4313 1 .leaf .leaf) (.node 4319 1 .leaf .leaf)) (.node 4352 17 (.node 4340 16 .leaf .leaf) (.node 4382 1 .leaf .leaf))) (.node 4487 1 (.node 4442 1 (.node 4427 1 .leaf .leaf) (.node 4472 1 .leaf .leaf)) (.node 4520 33 (.node 4517 18 .leaf .leaf) .leaf))))) (.node 5072 1 (.node 4712 1 (.node 4562 47 (.node 4535 17 (.node 4529 2 (.node 4526 2 .leaf .leaf) (.node 4532 10 .leaf .leaf)) (.node 4541 1 (.node 4538 3 .leaf .leaf) (.node 4544 1 .leaf .leaf))) (.node 4622 10 (.node 4580 7 (.node 4577 8 .leaf .leaf) (.node 4607 30 .leaf .leaf)) (.node 4667 1 (.node 4652 11 .leaf .leaf) (.node 4697 2 .leaf .leaf)))) (.node 4988 1 (.node 4976 1 (.node 4970 11 (.node 4967 15 .leaf .leaf) (.node 4973 3 .leaf .leaf)) (.node 4982 1 (.node 4979 1 .leaf .leaf) (.node 4985 6 .leaf .leaf))) (.node 5015 2 (.node 4994 1 (.node 4991 1 .leaf .leaf) (.node 5012 4 .leaf .leaf)) (.node 5057 1 (.node 5027 3 .leaf .leaf) .leaf)))) (.node 5252 8 (.node 5201 1 (.node 5162 1 (.node 5117 1 (.node 5102 1 .leaf .leaf) (.node 5147 1 .leaf .leaf)) (.node 5195 33 (.node 5192 18 .leaf .leaf) (.node 5198 2 .leaf .leaf))) (.node 5213 1 (.node 5207 10 (.node 5204 1 .leaf .leaf) (.node 5210 1 .leaf .leaf)) (.node 5219 1 (.node 5216 1 .leaf .leaf) (.node 5237 30 .leaf .leaf)))) (.node 5642 15 (.node 5327 1 (.node 5282 2 (.node 5255 7 .leaf .leaf) (.node 5297 1 .leaf .leaf)) (.node 5372 1 (.node 5342 1 .leaf .leaf) (.node 5387 1 .leaf .leaf))) (.node 5654 1 (.node 5648 2 (.node 5645 2 .leaf .leaf) (.node 5651 1 .leaf .leaf)) (.node 5660 3 (.node 5657 1 .leaf .leaf) .leaf))))))) (.node 7238 2 (.node 6632 2 (.node 6320 2 (.node 5879 1 (.node 5777 1 (.node 5690 2 (.node 5669 1 (.node 5666 1 .leaf .leaf) (.node 5687 2 .leaf .leaf)) (.node 5732 1 (.node 5702 3 .leaf .leaf) (.node 5747 1 .leaf .leaf))) (.node 5867 4 (.node 5822 1 (.node 5792 1 .leaf .leaf) (.node 5837 1 .leaf .leaf)) (.node 5873 2 (.node 5870 3 .leaf .leaf) (.node 5876 1 .leaf .leaf)))) (.node 5930 2 (.node 5891 1 (.node 5885 1 (.node 5882 3 .leaf .leaf) (.node 5888 1 .leaf .leaf)) (.node 5912 2 (.node 5894 1 .leaf .leaf) (.node 5927 2 .leaf .leaf))) (.node 6017 1 (.node 5972 1 (.node 5957 2 .leaf .leaf) (.node 6002 1 .leaf .leaf)) (.node 6062 1 (.node 6047 1 .leaf .leaf) (.node 6317 8 .leaf .leaf))))) (.node 6497 1 (.node 6344 1 (.node 6332 1 (.node 6326 1 (.node 6323 2 .leaf .leaf) (.node 6329 1 .leaf .leaf)) (.node 6338 1 (.node 6335 3 .leaf .leaf) (.node 6341 1 .leaf .leaf))) (.node 6407 1 (.node 6365 2 (.node 6362 2 .leaf .leaf) (.node 6377 3 .leaf .leaf)) (.node 6452 1 (.node 6422 1 .leaf .leaf) (.node 6467 1 .leaf .leaf)))) (.node 6560 1 (.node 6548 2 (.node 6542 4 (.node 6512 1 .leaf .leaf) (.node 6545 3 .leaf .leaf)) (.node 6554 1 (.node 6551 1 .leaf .leaf) (.node 6557 3 .leaf .leaf))) (.node 6587 2 (.node 6566 1 (.node 6563 1 .leaf .leaf) (.node 6569 1 .leaf .leaf)) (.node 6605 2 (.node 6602 2 .leaf .leaf) .leaf))))) (.node 7097 10 (.node 7037 3 (.node 6998 9 (.node 6722 1 (.node 6677 1 (.node 6647 1 .leaf .leaf) (.node 6692 1 .leaf .leaf)) (.node 6992 3 (.node 6737 1 .leaf .leaf) (.node 6995 28 .leaf .leaf))) (.node 7010 2 (.node 7004 9 (.node 7001 14 .leaf .leaf) (.node 7007 5 .leaf .leaf)) (.node 7016 7 (.node 7013 7 .leaf .leaf) (.node 7019 31 .leaf .leaf)))) (.node 7061 14 (.node 7049 9 (.node 7043 9 (.node 7040 28 .leaf .leaf) (.node 7046 14 .leaf .leaf)) (.node 7055 24 (.node 7052 10 .leaf .leaf) (.node 7058 36 .leaf .leaf))) (.node 7088 5 (.node 7082 25 (.node 7064 19 .leaf .leaf) (.node 7085 11 .leaf .leaf)) (.node 7094 2 (.node 7091 7 .leaf .leaf) .leaf)))) (.node 7175 4 (.node 7136 2 (.node 7109 2 (.node 7103 36 (.node 7100 24 .leaf .leaf) (.node 7106 14 .leaf .leaf)) (.node 7130 11 (.node 7127 25 .leaf .leaf) (.node 7133 2 .leaf .leaf))) (.node 7148 2 (.node 7142 6 (.node 7139 2 .leaf .leaf) (.node 7145 12 .leaf .leaf)) (.node 7154 2 (.node 7151 7 .leaf .leaf) (.node 7172 13 .leaf .leaf)))) (.node 7199 2 (.node 7187 3 (.node 7181 2 (.node 7178 2 .leaf .leaf) (.node 7184 2 .leaf .leaf)) (.node 7193 2 (.node 7190 3 .leaf .leaf) (.node 7196 3 .leaf .leaf))) (.node 7226 26 (.node 7220 4 (.node 7217 1 .leaf .leaf) (.node 7223 4 .leaf .leaf)) (.node 7235 5 (.node 7229 26 .leaf .leaf) .leaf)))))) (.node 7805 3 (.node 7376 14 (.node 7316 4 (.node 7277 27 (.node 7265 33 (.node 7244 31 (.node 7241 7 .leaf .leaf) (.node 7262 6 .leaf .leaf)) (.node 7271 14 (.node 7268 21 .leaf .leaf) (.node 7274 43 .leaf .leaf))) (.node 7289 31 (.node 7283 19 (.node 7280 29 .leaf .leaf) (.node 7286 48 .leaf .leaf)) (.node 7310 1 (.node 7307 6 .leaf .leaf) (.node 7313 4 .leaf .leaf)))) (.node 7355 28 (.node 7328 7 (.node 7322 5 (.node 7319 26 .leaf .leaf) (.node 7325 29 .leaf .leaf)) (.node 7334 31 (.node 7331 7 .leaf .leaf) (.node 7352 30 .leaf .leaf))) (.node 7367 22 (.node 7361 8 (.node 7358 38 .leaf .leaf) (.node 7364 2 .leaf .leaf)) (.node 7373 36 (.node 7370 7 .leaf .leaf) .leaf)))) (.node 7679 1 (.node 7415 24 (.node 7403 38 (.node 7397 30 (.node 7379 19 .leaf .leaf) (.node 7400 45 .leaf .leaf)) (.node 7409 2 (.node 7406 14 .leaf .leaf) (.node 7412 39 .leaf .leaf))) (.node 7667 8 (.node 7421 14 (.node 7418 36 .leaf .leaf) (.node 7424 19 .leaf .leaf)) (.node 7673 9 (.node 7670 6 .leaf .leaf) (.node 7676 4 .leaf .leaf)))) (.node 7727 51 (.node 7691 19 (.node 7685 12 (.node 7682 34 .leaf .leaf) (.node 7688 4 .leaf .leaf)) (.node 7712 13 (.node 7694 9 .leaf .leaf) (.node 7715 6 .leaf .leaf))) (.node 7772 4 (.node 7757 6 (.node 7730 41 .leaf .leaf) (.node 7760 4 .leaf .leaf)) (.node 7802 8 (.node 7775 3 .leaf .leaf) .leaf))))) (.node 8027 8 (.node 7919 3 (.node 7895 16 (.node 7850 2 (.node 7820 3 (.node 7817 1 .leaf .leaf) (.node 7847 6 .leaf .leaf)) (.node 7865 2 (.node 7862 1 .leaf .leaf) (.node 7892 11 .leaf .leaf))) (.node 7907 27 (.node 7901 2 (.node 7898 5 .leaf .leaf) (.node 7904 2 .leaf .leaf)) (.node 7913 5 (.node 7910 12 .leaf .leaf) (.node 7916 3 .leaf .leaf)))) (.node 7958 1 (.node 7946 2 (.node 7940 33 (.node 7937 3 .leaf .leaf) (.node 7943 2 .leaf .leaf)) (.node 7952 15 (.node 7949 2 .leaf .leaf) (.node 7955 17 .leaf .leaf))) (.node 7985 11 (.node 7964 1 (.node 7961 1 .leaf .leaf) (.node 7982 18 .leaf .leaf)) (.node 8000 6 (.node 7997 4 .leaf .leaf) .leaf)))) (.node 8366 19 (.node 8342 8 (.node 8072 1 (.node 8042 1 (.node 8030 7 .leaf .leaf) (.node 8045 1 .leaf .leaf)) (.node 8087 1 (.node 8075 4 .leaf .leaf) (.node 8090 1 .leaf .leaf))) (.node 8354 26 (.node 8348 9 (.node 8345 6 .leaf .leaf) (.node 8351 4 .leaf .leaf)) (.node 8360 12 (.node 8357 34 .leaf .leaf) (.node 8363 4 .leaf .leaf)))) (.node 8492 10 (.node 8402 5 (.node 8387 3 (.node 8369 9 .leaf .leaf) (.node 8390 28 .leaf .leaf)) (.node 8447 10 (.node 8432 3 .leaf .leaf) (.node 8477 25 .leaf .leaf))) (.node 8570 9 (.node 8537 6 (.node 8522 25 .leaf .leaf) (.node 8567 11 .leaf .leaf)) (.node 8576 2 (.node 8573 21 .leaf .leaf) .leaf)))))))) (.node 59642 8 (.node 54473 9 (.node 9737 20 (.node 9197 4 (.node 9020 5 (.node 8630 17 (.node 8591 31 (.node 8585 12 (.node 8582 27 .leaf .leaf) (.node 8588 19 .leaf .leaf)) (.node 8612 3 (.node 8594 3 .leaf .leaf) (.node 8627 15 .leaf .leaf))) (.node 8717 1 (.node 8672 22 (.node 8657 30 .leaf .leaf) (.node 8702 30 .leaf .leaf)) (.node 8762 1 (.node 8747 25 .leaf .leaf) (.node 9017 49 .leaf .leaf)))) (.node 9044 2 (.node 9032 34 (.node 9026 4 (.node 9023 3 .leaf .leaf) (.node 9029 1 .leaf .leaf)) (.node 9038 3 (.node 9035 3 .leaf .leaf) (.node 9041 2 .leaf .leaf))) (.node 9107 4 (.node 9065 4 (.node 9062 6 .leaf .leaf) (.node 9077 10 .leaf .leaf)) (.node 9152 4 (.node 9122 4 .leaf .leaf) (.node 9167 1 .leaf .leaf))))) (.node 9347 1 (.node 9260 5 (.node 9248 3 (.node 9242 52 (.node 9212 1 .leaf .leaf) (.node 9245 33 .leaf .leaf)) (.node 9254 1 (.node 9251 1 .leaf .leaf) (.node 9257 44 .leaf .leaf))) (.node 9287 30 (.node 9266 1 (.node 9263 5 .leaf .leaf) (.node 9269 1 .leaf .leaf)) (.node 9305 17 (.node 9302 5 .leaf .leaf) (.node 9332 2 .leaf .leaf)))) (.node 9701 1 (.node 9437 1 (.node 9392 1 (.node 9377 1 .leaf .leaf) (.node 9422 1 .leaf .leaf)) (.node 9695 23 (.node 9692 15 .leaf .leaf) (.node 9698 50 .leaf .leaf))) (.node 9713 1 (.node 9707 1 (.node 9704 1 .leaf .leaf) (.node 9710 12 .leaf .leaf)) (.node 9719 1 (.node 9716 1 .leaf .leaf) .leaf))))) (.node 54251 21 (.node 9938 1 (.node 9887 1 (.node 9797 1 (.node 9752 17 (.node 9740 9 .leaf .leaf) (.node 9782 1 .leaf .leaf)) (.node 9842 1 (.node 9827 1 .leaf .leaf) (.node 9872 1 .leaf .leaf))) (.node 9926 1 (.node 9920 33 (.node 9917 18 .leaf .leaf) (.node 9923 21 .leaf .leaf)) (.node 9932 27 (.node 9929 1 .leaf .leaf) (.node 9935 1 .leaf .leaf)))) (.node 10052 1 (.node 9977 5 (.node 9944 1 (.node 9941 1 .leaf .leaf) (.node 9962 30 .leaf .leaf)) (.node 10007 8 (.node 9980 17 .leaf .leaf) (.node 10022 1 .leaf .leaf))) (.node 54242 32 (.node 10097 1 (.node 10067 1 .leaf .leaf) (.node 10112 1 .leaf .leaf)) (.node 54248 16 (.node 54245 40 .leaf .leaf) .leaf)))) (.node 54314 2 (.node 54290 6 (.node 54263 31 (.node 54257 46 (.node 54254 2 .leaf .leaf) (.node 54260 19 .leaf .leaf)) (.node 54269 2 (.node 54266 9 .leaf .leaf) (.node 54287 37 .leaf .leaf))) (.node 54302 34 (.node 54296 1 (.node 54293 3 .leaf .leaf) (.node 54299 1 .leaf .leaf)) (.node 54308 3 (.node 54305 3 .leaf .leaf) (.node 54311 3 .leaf .leaf)))) (.node 54395 3 (.node 54350 3 (.node 54335 4 (.node 54332 4 .leaf .leaf) (.node 54347 4 .leaf .leaf)) (.node 54380 4 (.node 54377 1 .leaf .leaf) (.node 54392 1 .leaf .leaf))) (.node 54440 1 (.node 54425 3 (.node 54422 1 .leaf .leaf) (.node 54437 1 .leaf .leaf)) (.node 54470 33 (.node 54467 35 .leaf .leaf) .leaf)))))) (.node 56267 1 (.node 54938 1 (.node 54602 1 (.node 54512 13 (.node 54485 29 (.node 54479 2 (.node 54476 14 .leaf .leaf) (.node 54482 5 .leaf .leaf)) (.node 54491 1 (.node 54488 1 .leaf .leaf) (.node 54494 1 .leaf .leaf))) (.node 54557 18 (.node 54527 22 (.node 54515 28 .leaf .leaf) (.node 54530 10 .leaf .leaf)) (.node 54572 1 (.node 54560 11 .leaf .leaf) (.node 54575 1 .leaf .leaf)))) (.node 54917 32 (.node 54647 1 (.node 54617 1 (.node 54605 45 .leaf .leaf) (.node 54620 1 .leaf .leaf)) (.node 54662 1 (.node 54650 2 .leaf .leaf) (.node 54665 1 .leaf .leaf))) (.node 54929 1 (.node 54923 2 (.node 54920 2 .leaf .leaf) (.node 54926 2 .leaf .leaf)) (.node 54935 5 (.node 54932 12 .leaf .leaf) .leaf)))) (.node 55202 4 (.node 55052 1 (.node 54965 2 (.node 54944 1 (.node 54941 1 .leaf .leaf) (.node 54962 2 .leaf .leaf)) (.node 55007 1 (.node 54977 3 .leaf .leaf) (.node 55022 1 .leaf .leaf))) (.node 55142 35 (.node 55097 1 (.node 55067 1 .leaf .leaf) (.node 55112 1 .leaf .leaf)) (.node 55160 3 (.node 55157 3 .leaf .leaf) (.node 55187 6 .leaf .leaf)))) (.node 55595 2 (.node 55292 1 (.node 55247 3 (.node 55232 4 .leaf .leaf) (.node 55277 3 .leaf .leaf)) (.node 55337 1 (.node 55322 2 .leaf .leaf) (.node 55592 20 .leaf .leaf))) (.node 55832 2 (.node 55637 1 (.node 55607 1 .leaf .leaf) (.node 55817 2 .leaf .leaf)) (.node 55877 22 (.node 55835 1 .leaf .leaf) .leaf))))) (.node 57854 2 (.node 57617 8 (.node 56942 1 (.node 56492 1 (.node 56282 1 (.node 56270 1 .leaf .leaf) (.node 56312 1 .leaf .leaf)) (.node 56510 1 (.node 56507 1 .leaf .leaf) (.node 56552 1 .leaf .leaf))) (.node 57167 1 (.node 56957 1 (.node 56945 1 .leaf .leaf) (.node 56987 1 .leaf .leaf)) (.node 57185 1 (.node 57182 1 .leaf .leaf) (.node 57227 1 .leaf .leaf)))) (.node 57767 1 (.node 57677 51 (.node 57632 34 (.node 57620 6 .leaf .leaf) (.node 57662 13 .leaf .leaf)) (.node 57722 4 (.node 57707 6 .leaf .leaf) (.node 57752 8 .leaf .leaf))) (.node 57845 16 (.node 57812 1 (.node 57797 6 .leaf .leaf) (.node 57842 11 .leaf .leaf)) (.node 57851 2 (.node 57848 5 .leaf .leaf) .leaf)))) (.node 58295 6 (.node 57905 17 (.node 57866 3 (.node 57860 12 (.node 57857 27 .leaf .leaf) (.node 57863 5 .leaf .leaf)) (.node 57887 3 (.node 57869 3 .leaf .leaf) (.node 57902 15 .leaf .leaf))) (.node 57992 1 (.node 57947 4 (.node 57932 18 .leaf .leaf) (.node 57977 8 .leaf .leaf)) (.node 58037 1 (.node 58022 1 .leaf .leaf) (.node 58292 8 .leaf .leaf)))) (.node 58970 5 (.node 58532 27 (.node 58337 3 (.node 58307 34 .leaf .leaf) (.node 58517 11 .leaf .leaf)) (.node 58577 15 (.node 58535 12 .leaf .leaf) (.node 58967 49 .leaf .leaf))) (.node 59207 44 (.node 59012 6 (.node 58982 34 .leaf .leaf) (.node 59192 52 .leaf .leaf)) (.node 59252 5 (.node 59210 5 .leaf .leaf) .leaf))))))) (.node 74867 1 (.node 67847 1 (.node 64517 1 (.node 64367 32 (.node 60317 15 (.node 59867 6 (.node 59657 1 (.node 59645 23 .leaf .leaf) (.node 59687 20 .leaf .leaf)) (.node 59885 1 (.node 59882 27 .leaf .leaf) (.node 59927 5 .leaf .leaf))) (.node 60542 18 (.node 60332 1 (.node 60320 2 .leaf .leaf) (.node 60362 6 .leaf .leaf)) (.node 60560 1 (.node 60557 3 .leaf .leaf) (.node 60602 5 .leaf .leaf)))) (.node 64391 1 (.node 64379 1 (.node 64373 16 (.node 64370 40 .leaf .leaf) (.node 64376 7 .leaf .leaf)) (.node 64385 7 (.node 64382 29 .leaf .leaf) (.node 64388 1 .leaf .leaf))) (.node 64427 1 (.node 64412 1 (.node 64394 1 .leaf .leaf) (.node 64415 6 .leaf .leaf)) (.node 64472 1 (.node 64457 1 .leaf .leaf) (.node 64502 1 .leaf .leaf))))) (.node 65057 1 (.node 64682 1 (.node 64607 1 (.node 64562 1 (.node 64547 1 .leaf .leaf) (.node 64592 35 .leaf .leaf)) (.node 64637 13 (.node 64610 1 .leaf .leaf) (.node 64652 1 .leaf .leaf))) (.node 64772 1 (.node 64727 1 (.node 64697 1 .leaf .leaf) (.node 64742 1 .leaf .leaf)) (.node 65042 32 (.node 64787 1 .leaf .leaf) (.node 65045 2 .leaf .leaf)))) (.node 67307 1 (.node 65957 1 (.node 65282 3 (.node 65087 1 .leaf .leaf) (.node 65717 1 .leaf .leaf)) (.node 66632 1 (.node 66392 1 .leaf .leaf) (.node 67067 1 .leaf .leaf))) (.node 67787 6 (.node 67745 5 (.node 67742 4 .leaf .leaf) (.node 67757 1 .leaf .leaf)) (.node 67832 1 (.node 67802 3 .leaf .leaf) .leaf))))) (.node 69767 1 (.node 68027 1 (.node 67976 1 (.node 67937 1 (.node 67892 1 (.node 67877 1 .leaf .leaf) (.node 67922 1 .leaf .leaf)) (.node 67970 2 (.node 67967 2 .leaf .leaf) (.node 67973 2 .leaf .leaf))) (.node 67988 2 (.node 67982 10 (.node 67979 1 .leaf .leaf) (.node 67985 5 .leaf .leaf)) (.node 67994 1 (.node 67991 1 .leaf .leaf) (.node 68012 2 .leaf .leaf)))) (.node 68417 32 (.node 68102 1 (.node 68057 2 (.node 68030 1 .leaf .leaf) (.node 68072 1 .leaf .leaf)) (.node 68147 1 (.node 68117 1 .leaf .leaf) (.node 68162 1 .leaf .leaf))) (.node 68702 2 (.node 68657 6 (.node 68642 5 .leaf .leaf) (.node 68660 5 .leaf .leaf)) (.node 69332 3 (.node 69092 2 .leaf .leaf) .leaf)))) (.node 74552 1 (.node 74504 1 (.node 74492 20 (.node 70442 1 (.node 70007 1 .leaf .leaf) (.node 70682 1 .leaf .leaf)) (.node 74498 2 (.node 74495 2 .leaf .leaf) (.node 74501 1 .leaf .leaf))) (.node 74516 1 (.node 74510 1 (.node 74507 1 .leaf .leaf) (.node 74513 1 .leaf .leaf)) (.node 74537 1 (.node 74519 1 .leaf .leaf) (.node 74540 1 .leaf .leaf)))) (.node 74732 1 (.node 74642 1 (.node 74597 1 (.node 74582 1 .leaf .leaf) (.node 74627 1 .leaf .leaf)) (.node 74687 1 (.node 74672 1 .leaf .leaf) (.node 74717 1 .leaf .leaf))) (.node 74807 1 (.node 74762 6 (.node 74735 1 .leaf .leaf) (.node 74777 1 .leaf .leaf)) (.node 74852 1 (.node 74822 1 .leaf .leaf) .leaf)))))) (.node 84638 1 (.node 78110 1 (.node 77882 1 (.node 75842 1 (.node 75170 2 (.node 74912 1 (.node 74897 1 .leaf .leaf) (.node 75167 2 .leaf .leaf)) (.node 75212 1 (.node 75182 1 .leaf .leaf) (.node 75407 2 .leaf .leaf))) (.node 77192 1 (.node 76517 1 (.node 76082 1 .leaf .leaf) (.node 76757 1 .leaf .leaf)) (.node 77867 1 (.node 77432 1 .leaf .leaf) (.node 77870 1 .leaf .leaf)))) (.node 78062 1 (.node 77972 1 (.node 77927 1 (.node 77912 1 .leaf .leaf) (.node 77957 1 .leaf .leaf)) (.node 78017 1 (.node 78002 1 .leaf .leaf) (.node 78047 1 .leaf .leaf))) (.node 78101 1 (.node 78095 2 (.node 78092 2 .leaf .leaf) (.node 78098 1 .leaf .leaf)) (.node 78107 10 (.node 78104 1 .leaf .leaf) .leaf)))) (.node 78785 1 (.node 78197 1 (.node 78137 1 (.node 78116 1 (.node 78113 1 .leaf .leaf) (.node 78119 1 .leaf .leaf)) (.node 78155 1 (.node 78152 1 .leaf .leaf) (.node 78182 1 .leaf .leaf))) (.node 78287 1 (.node 78242 1 (.node 78227 1 .leaf .leaf) (.node 78272 1 .leaf .leaf)) (.node 78767 2 (.node 78542 2 .leaf .leaf) (.node 78782 2 .leaf .leaf)))) (.node 84617 3 (.node 79892 1 (.node 79217 1 (.node 78827 1 .leaf .leaf) (.node 79457 1 .leaf .leaf)) (.node 80567 1 (.node 80132 1 .leaf .leaf) (.node 80807 1 .leaf .leaf))) (.node 84629 1 (.node 84623 2 (.node 84620 2 .leaf .leaf) (.node 84626 1 .leaf .leaf)) (.node 84635 1 (.node 84632 1 .leaf .leaf) .leaf))))) (.node 86882 1 (.node 84902 1 (.node 84752 1 (.node 84665 1 (.node 84644 1 (.node 84641 1 .leaf .leaf) (.node 84662 1 .leaf .leaf)) (.node 84707 1 (.node 84677 1 .leaf .leaf) (.node 84722 1 .leaf .leaf))) (.node 84842 1 (.node 84797 1 (.node 84767 1 .leaf .leaf) (.node 84812 1 .leaf .leaf)) (.node 84860 1 (.node 84857 1 .leaf .leaf) (.node 84887 2 .leaf .leaf)))) (.node 85295 2 (.node 84992 1 (.node 84947 1 (.node 84932 1 .leaf .leaf) (.node 84977 1 .leaf .leaf)) (.node 85037 1 (.node 85022 1 .leaf .leaf) (.node 85292 2 .leaf .leaf))) (.node 85967 1 (.node 85337 1 (.node 85307 1 .leaf .leaf) (.node 85532 2 .leaf .leaf)) (.node 86642 1 (.node 86207 1 .leaf .leaf) .leaf)))) (.node 88223 1 (.node 88082 1 (.node 87995 1 (.node 87557 1 (.node 87317 1 .leaf .leaf) (.node 87992 1 .leaf .leaf)) (.node 88037 1 (.node 88007 1 .leaf .leaf) (.node 88052 1 .leaf .leaf))) (.node 88172 1 (.node 88127 1 (.node 88097 1 .leaf .leaf) (.node 88142 1 .leaf .leaf)) (.node 88217 2 (.node 88187 1 .leaf .leaf) (.node 88220 2 .leaf .leaf)))) (.node 88262 1 (.node 88235 1 (.node 88229 1 (.node 88226 1 .leaf .leaf) (.node 88232 3 .leaf .leaf)) (.node 88241 1 (.node 88238 1 .leaf .leaf) (.node 88244 1 .leaf .leaf))) (.node 88322 1 (.node 88280 1 (.node 88277 1 .leaf .leaf) (.node 88307 1 .leaf .leaf)) (.node 88367 1 (.node 88352 1 .leaf .leaf) .leaf))))))))) (.node 109997 25 (.node 107120 3 (.node 105062 1 (.node 98297 1 (.node 94967 1 (.node 94751 1 (.node 89582 1 (.node 88907 2 (.node 88667 2 (.node 88412 1 .leaf .leaf) (.node 88892 2 .leaf .leaf)) (.node 88952 1 (.node 88910 1 .leaf .leaf) (.node 89342 1 .leaf .leaf))) (.node 90932 1 (.node 90257 1 (.node 90017 1 .leaf .leaf) (.node 90692 1 .leaf .leaf)) (.node 94745 2 (.node 94742 3 .leaf .leaf) (.node 94748 2 .leaf .leaf)))) (.node 94790 1 (.node 94763 1 (.node 94757 1 (.node 94754 1 .leaf .leaf) (.node 94760 1 .leaf .leaf)) (.node 94769 1 (.node 94766 1 .leaf .leaf) (.node 94787 1 .leaf .leaf))) (.node 94877 1 (.node 94832 1 (.node 94802 1 .leaf .leaf) (.node 94847 1 .leaf .leaf)) (.node 94922 1 (.node 94892 1 .leaf .leaf) (.node 94937 1 .leaf .leaf))))) (.node 96092 1 (.node 95117 1 (.node 95027 1 (.node 94985 1 (.node 94982 1 .leaf .leaf) (.node 95012 2 .leaf .leaf)) (.node 95072 1 (.node 95057 1 .leaf .leaf) (.node 95102 1 .leaf .leaf))) (.node 95420 2 (.node 95162 1 (.node 95147 1 .leaf .leaf) (.node 95417 2 .leaf .leaf)) (.node 95462 1 (.node 95432 1 .leaf .leaf) (.node 95657 2 .leaf .leaf)))) (.node 98132 1 (.node 97442 1 (.node 96767 1 (.node 96332 1 .leaf .leaf) (.node 97007 1 .leaf .leaf)) (.node 98117 1 (.node 97682 1 .leaf .leaf) (.node 98120 1 .leaf .leaf))) (.node 98222 1 (.node 98177 1 (.node 98162 1 .leaf .leaf) (.node 98207 1 .leaf .leaf)) (.node 98267 1 (.node 98252 1 .leaf .leaf) .leaf))))) (.node 101057 1 (.node 98447 1 (.node 98360 1 (.node 98348 1 (.node 98342 2 (.node 98312 1 .leaf .leaf) (.node 98345 2 .leaf .leaf)) (.node 98354 1 (.node 98351 1 .leaf .leaf) (.node 98357 3 .leaf .leaf))) (.node 98387 1 (.node 98366 1 (.node 98363 1 .leaf .leaf) (.node 98369 1 .leaf .leaf)) (.node 98405 1 (.node 98402 1 .leaf .leaf) (.node 98432 1 .leaf .leaf)))) (.node 99035 1 (.node 98537 1 (.node 98492 1 (.node 98477 1 .leaf .leaf) (.node 98522 1 .leaf .leaf)) (.node 99017 2 (.node 98792 2 .leaf .leaf) (.node 99032 2 .leaf .leaf))) (.node 100142 1 (.node 99467 1 (.node 99077 1 .leaf .leaf) (.node 99707 1 .leaf .leaf)) (.node 100817 1 (.node 100382 1 .leaf .leaf) .leaf)))) (.node 104927 17 (.node 104888 4 (.node 104876 7 (.node 104870 23 (.node 104867 32 .leaf .leaf) (.node 104873 50 .leaf .leaf)) (.node 104882 2 (.node 104879 5 .leaf .leaf) (.node 104885 12 .leaf .leaf))) (.node 104915 16 (.node 104894 31 (.node 104891 31 .leaf .leaf) (.node 104912 20 .leaf .leaf)) (.node 104921 9 (.node 104918 3 .leaf .leaf) (.node 104924 2 .leaf .leaf)))) (.node 104975 7 (.node 104939 4 (.node 104933 3 (.node 104930 5 .leaf .leaf) (.node 104936 3 .leaf .leaf)) (.node 104960 16 (.node 104957 13 .leaf .leaf) (.node 104972 10 .leaf .leaf))) (.node 105020 3 (.node 105005 7 (.node 105002 42 .leaf .leaf) (.node 105017 1 .leaf .leaf)) (.node 105050 4 (.node 105047 4 .leaf .leaf) .leaf)))))) (.node 105902 11 (.node 105551 7 (.node 105182 30 (.node 105110 29 (.node 105098 21 (.node 105092 6 (.node 105065 5 .leaf .leaf) (.node 105095 33 .leaf .leaf)) (.node 105104 43 (.node 105101 14 .leaf .leaf) (.node 105107 27 .leaf .leaf))) (.node 105137 6 (.node 105116 48 (.node 105113 19 .leaf .leaf) (.node 105119 31 .leaf .leaf)) (.node 105152 5 (.node 105140 1 .leaf .leaf) (.node 105155 29 .leaf .leaf)))) (.node 105272 25 (.node 105227 30 (.node 105197 22 (.node 105185 28 .leaf .leaf) (.node 105200 7 .leaf .leaf)) (.node 105242 5 (.node 105230 28 .leaf .leaf) (.node 105245 7 .leaf .leaf))) (.node 105542 8 (.node 105287 39 (.node 105275 45 .leaf .leaf) (.node 105290 24 .leaf .leaf)) (.node 105548 50 (.node 105545 23 .leaf .leaf) .leaf)))) (.node 105767 18 (.node 105590 16 (.node 105563 1 (.node 105557 2 (.node 105554 1 .leaf .leaf) (.node 105560 12 .leaf .leaf)) (.node 105569 1 (.node 105566 1 .leaf .leaf) (.node 105587 20 .leaf .leaf))) (.node 105677 1 (.node 105632 1 (.node 105602 17 .leaf .leaf) (.node 105647 1 .leaf .leaf)) (.node 105722 1 (.node 105692 1 .leaf .leaf) (.node 105737 1 .leaf .leaf)))) (.node 105791 1 (.node 105779 2 (.node 105773 3 (.node 105770 33 .leaf .leaf) (.node 105776 2 .leaf .leaf)) (.node 105785 17 (.node 105782 10 .leaf .leaf) (.node 105788 3 .leaf .leaf))) (.node 105830 7 (.node 105812 47 (.node 105794 1 .leaf .leaf) (.node 105827 8 .leaf .leaf)) (.node 105872 10 (.node 105857 30 .leaf .leaf) .leaf))))) (.node 106466 1 (.node 106277 3 (.node 106229 1 (.node 106217 15 (.node 105947 2 (.node 105917 1 .leaf .leaf) (.node 105962 1 .leaf .leaf)) (.node 106223 3 (.node 106220 11 .leaf .leaf) (.node 106226 1 .leaf .leaf))) (.node 106241 1 (.node 106235 6 (.node 106232 1 .leaf .leaf) (.node 106238 1 .leaf .leaf)) (.node 106262 4 (.node 106244 1 .leaf .leaf) (.node 106265 2 .leaf .leaf)))) (.node 106445 33 (.node 106367 1 (.node 106322 1 (.node 106307 1 .leaf .leaf) (.node 106352 1 .leaf .leaf)) (.node 106412 1 (.node 106397 1 .leaf .leaf) (.node 106442 18 .leaf .leaf))) (.node 106457 10 (.node 106451 1 (.node 106448 2 .leaf .leaf) (.node 106454 1 .leaf .leaf)) (.node 106463 1 (.node 106460 1 .leaf .leaf) .leaf)))) (.node 106907 1 (.node 106592 1 (.node 106505 7 (.node 106487 30 (.node 106469 1 .leaf .leaf) (.node 106502 8 .leaf .leaf)) (.node 106547 1 (.node 106532 2 .leaf .leaf) (.node 106577 1 .leaf .leaf))) (.node 106895 2 (.node 106637 1 (.node 106622 1 .leaf .leaf) (.node 106892 15 .leaf .leaf)) (.node 106901 1 (.node 106898 2 .leaf .leaf) (.node 106904 1 .leaf .leaf)))) (.node 106982 1 (.node 106919 1 (.node 106913 1 (.node 106910 3 .leaf .leaf) (.node 106916 1 .leaf .leaf)) (.node 106940 2 (.node 106937 2 .leaf .leaf) (.node 106952 3 .leaf .leaf))) (.node 107072 1 (.node 107027 1 (.node 106997 1 .leaf .leaf) (.node 107042 1 .leaf .leaf)) (.node 107117 4 (.node 107087 1 .leaf .leaf) .leaf))))))) (.node 108557 6 (.node 108263 7 (.node 107672 1 (.node 107297 1 (.node 107144 1 (.node 107132 3 (.node 107126 1 (.node 107123 2 .leaf .leaf) (.node 107129 1 .leaf .leaf)) (.node 107138 1 (.node 107135 1 .leaf .leaf) (.node 107141 1 .leaf .leaf))) (.node 107207 2 (.node 107177 2 (.node 107162 2 .leaf .leaf) (.node 107180 2 .leaf .leaf)) (.node 107252 1 (.node 107222 1 .leaf .leaf) (.node 107267 1 .leaf .leaf)))) (.node 107585 3 (.node 107573 2 (.node 107567 8 (.node 107312 1 .leaf .leaf) (.node 107570 2 .leaf .leaf)) (.node 107579 1 (.node 107576 1 .leaf .leaf) (.node 107582 1 .leaf .leaf))) (.node 107612 2 (.node 107591 1 (.node 107588 1 .leaf .leaf) (.node 107594 1 .leaf .leaf)) (.node 107627 3 (.node 107615 2 .leaf .leaf) (.node 107657 1 .leaf .leaf))))) (.node 107852 2 (.node 107801 1 (.node 107762 1 (.node 107717 1 (.node 107702 1 .leaf .leaf) (.node 107747 1 .leaf .leaf)) (.node 107795 3 (.node 107792 4 .leaf .leaf) (.node 107798 2 .leaf .leaf))) (.node 107813 1 (.node 107807 3 (.node 107804 1 .leaf .leaf) (.node 107810 1 .leaf .leaf)) (.node 107819 1 (.node 107816 1 .leaf .leaf) (.node 107837 2 .leaf .leaf)))) (.node 108242 3 (.node 107927 1 (.node 107882 2 (.node 107855 2 .leaf .leaf) (.node 107897 1 .leaf .leaf)) (.node 107972 1 (.node 107942 1 .leaf .leaf) (.node 107987 1 .leaf .leaf))) (.node 108254 9 (.node 108248 9 (.node 108245 28 .leaf .leaf) (.node 108251 14 .leaf .leaf)) (.node 108260 2 (.node 108257 5 .leaf .leaf) .leaf))))) (.node 108401 7 (.node 108341 7 (.node 108302 10 (.node 108290 28 (.node 108269 31 (.node 108266 7 .leaf .leaf) (.node 108287 3 .leaf .leaf)) (.node 108296 14 (.node 108293 9 .leaf .leaf) (.node 108299 9 .leaf .leaf))) (.node 108314 19 (.node 108308 36 (.node 108305 24 .leaf .leaf) (.node 108311 14 .leaf .leaf)) (.node 108335 11 (.node 108332 25 .leaf .leaf) (.node 108338 5 .leaf .leaf)))) (.node 108380 11 (.node 108353 36 (.node 108347 10 (.node 108344 2 .leaf .leaf) (.node 108350 24 .leaf .leaf)) (.node 108359 2 (.node 108356 14 .leaf .leaf) (.node 108377 25 .leaf .leaf))) (.node 108392 6 (.node 108386 2 (.node 108383 2 .leaf .leaf) (.node 108389 2 .leaf .leaf)) (.node 108398 2 (.node 108395 12 .leaf .leaf) .leaf)))) (.node 108479 26 (.node 108440 3 (.node 108428 2 (.node 108422 13 (.node 108404 2 .leaf .leaf) (.node 108425 4 .leaf .leaf)) (.node 108434 2 (.node 108431 2 .leaf .leaf) (.node 108437 3 .leaf .leaf))) (.node 108467 1 (.node 108446 3 (.node 108443 2 .leaf .leaf) (.node 108449 2 .leaf .leaf)) (.node 108473 4 (.node 108470 4 .leaf .leaf) (.node 108476 26 .leaf .leaf)))) (.node 108521 14 (.node 108494 31 (.node 108488 2 (.node 108485 5 .leaf .leaf) (.node 108491 7 .leaf .leaf)) (.node 108515 33 (.node 108512 6 .leaf .leaf) (.node 108518 21 .leaf .leaf))) (.node 108533 19 (.node 108527 27 (.node 108524 43 .leaf .leaf) (.node 108530 29 .leaf .leaf)) (.node 108539 31 (.node 108536 48 .leaf .leaf) .leaf)))))) (.node 109160 12 (.node 108920 6 (.node 108620 7 (.node 108581 7 (.node 108569 26 (.node 108563 4 (.node 108560 1 .leaf .leaf) (.node 108566 4 .leaf .leaf)) (.node 108575 29 (.node 108572 5 .leaf .leaf) (.node 108578 7 .leaf .leaf))) (.node 108608 38 (.node 108602 30 (.node 108584 31 .leaf .leaf) (.node 108605 28 .leaf .leaf)) (.node 108614 2 (.node 108611 8 .leaf .leaf) (.node 108617 22 .leaf .leaf)))) (.node 108659 2 (.node 108647 30 (.node 108626 14 (.node 108623 36 .leaf .leaf) (.node 108629 19 .leaf .leaf)) (.node 108653 38 (.node 108650 45 .leaf .leaf) (.node 108656 14 .leaf .leaf))) (.node 108671 14 (.node 108665 24 (.node 108662 39 .leaf .leaf) (.node 108668 36 .leaf .leaf)) (.node 108917 8 (.node 108674 19 .leaf .leaf) .leaf)))) (.node 109025 3 (.node 108944 9 (.node 108932 34 (.node 108926 4 (.node 108923 9 .leaf .leaf) (.node 108929 1 .leaf .leaf)) (.node 108938 4 (.node 108935 12 .leaf .leaf) (.node 108941 19 .leaf .leaf))) (.node 108980 41 (.node 108965 6 (.node 108962 13 .leaf .leaf) (.node 108977 51 .leaf .leaf)) (.node 109010 4 (.node 109007 6 .leaf .leaf) (.node 109022 4 .leaf .leaf)))) (.node 109115 2 (.node 109070 3 (.node 109055 3 (.node 109052 8 .leaf .leaf) (.node 109067 1 .leaf .leaf)) (.node 109100 2 (.node 109097 6 .leaf .leaf) (.node 109112 1 .leaf .leaf))) (.node 109151 2 (.node 109145 16 (.node 109142 11 .leaf .leaf) (.node 109148 5 .leaf .leaf)) (.node 109157 27 (.node 109154 2 .leaf .leaf) .leaf))))) (.node 109607 34 (.node 109247 4 (.node 109199 2 (.node 109187 3 (.node 109166 3 (.node 109163 5 .leaf .leaf) (.node 109169 3 .leaf .leaf)) (.node 109193 2 (.node 109190 33 .leaf .leaf) (.node 109196 2 .leaf .leaf))) (.node 109211 1 (.node 109205 17 (.node 109202 15 .leaf .leaf) (.node 109208 1 .leaf .leaf)) (.node 109232 18 (.node 109214 1 .leaf .leaf) (.node 109235 11 .leaf .leaf)))) (.node 109337 1 (.node 109292 1 (.node 109277 8 (.node 109250 6 .leaf .leaf) (.node 109280 7 .leaf .leaf)) (.node 109322 1 (.node 109295 1 .leaf .leaf) (.node 109325 4 .leaf .leaf))) (.node 109598 9 (.node 109592 8 (.node 109340 1 .leaf .leaf) (.node 109595 6 .leaf .leaf)) (.node 109604 26 (.node 109601 4 .leaf .leaf) .leaf)))) (.node 109823 21 (.node 109682 3 (.node 109619 9 (.node 109613 4 (.node 109610 12 .leaf .leaf) (.node 109616 19 .leaf .leaf)) (.node 109640 28 (.node 109637 3 .leaf .leaf) (.node 109652 5 .leaf .leaf))) (.node 109772 25 (.node 109727 25 (.node 109697 10 .leaf .leaf) (.node 109742 10 .leaf .leaf)) (.node 109817 11 (.node 109787 6 .leaf .leaf) (.node 109820 9 .leaf .leaf)))) (.node 109862 3 (.node 109835 12 (.node 109829 2 (.node 109826 2 .leaf .leaf) (.node 109832 27 .leaf .leaf)) (.node 109841 31 (.node 109838 19 .leaf .leaf) (.node 109844 3 .leaf .leaf))) (.node 109922 22 (.node 109880 17 (.node 109877 15 .leaf .leaf) (.node 109907 30 .leaf .leaf)) (.node 109967 1 (.node 109952 30 .leaf .leaf) .leaf)))))))) (.node 121307 1 (.node 117020 1 (.node 111179 1 (.node 110552 5 (.node 110372 4 (.node 110285 3 (.node 110273 3 (.node 110267 49 (.node 110012 1 .leaf .leaf) (.node 110270 5 .leaf .leaf)) (.node 110279 1 (.node 110276 4 .leaf .leaf) (.node 110282 34 .leaf .leaf))) (.node 110312 6 (.node 110291 2 (.node 110288 3 .leaf .leaf) (.node 110294 2 .leaf .leaf)) (.node 110327 10 (.node 110315 4 .leaf .leaf) (.node 110357 4 .leaf .leaf)))) (.node 110501 1 (.node 110462 1 (.node 110417 1 (.node 110402 4 .leaf .leaf) (.node 110447 4 .leaf .leaf)) (.node 110495 33 (.node 110492 52 .leaf .leaf) (.node 110498 3 .leaf .leaf))) (.node 110513 5 (.node 110507 44 (.node 110504 1 .leaf .leaf) (.node 110510 5 .leaf .leaf)) (.node 110519 1 (.node 110516 1 .leaf .leaf) (.node 110537 30 .leaf .leaf))))) (.node 110966 1 (.node 110942 15 (.node 110627 1 (.node 110582 2 (.node 110555 17 .leaf .leaf) (.node 110597 1 .leaf .leaf)) (.node 110672 1 (.node 110642 1 .leaf .leaf) (.node 110687 1 .leaf .leaf))) (.node 110954 1 (.node 110948 50 (.node 110945 23 .leaf .leaf) (.node 110951 1 .leaf .leaf)) (.node 110960 12 (.node 110957 1 .leaf .leaf) (.node 110963 1 .leaf .leaf)))) (.node 111092 1 (.node 111002 17 (.node 110987 20 (.node 110969 1 .leaf .leaf) (.node 110990 9 .leaf .leaf)) (.node 111047 1 (.node 111032 1 .leaf .leaf) (.node 111077 1 .leaf .leaf))) (.node 111170 33 (.node 111137 1 (.node 111122 1 .leaf .leaf) (.node 111167 18 .leaf .leaf)) (.node 111176 1 (.node 111173 21 .leaf .leaf) .leaf))))) (.node 115142 1 (.node 114995 6 (.node 111230 17 (.node 111191 1 (.node 111185 1 (.node 111182 27 .leaf .leaf) (.node 111188 1 .leaf .leaf)) (.node 111212 30 (.node 111194 1 .leaf .leaf) (.node 111227 5 .leaf .leaf))) (.node 111317 1 (.node 111272 1 (.node 111257 8 .leaf .leaf) (.node 111302 1 .leaf .leaf)) (.node 111362 1 (.node 111347 1 .leaf .leaf) (.node 114992 32 .leaf .leaf)))) (.node 115019 1 (.node 115007 29 (.node 115001 21 (.node 114998 9 .leaf .leaf) (.node 115004 1 .leaf .leaf)) (.node 115013 1 (.node 115010 53 .leaf .leaf) (.node 115016 1 .leaf .leaf))) (.node 115082 1 (.node 115040 16 (.node 115037 1 .leaf .leaf) (.node 115052 1 .leaf .leaf)) (.node 115127 1 (.node 115097 1 .leaf .leaf) .leaf)))) (.node 115682 29 (.node 115307 18 (.node 115232 15 (.node 115187 1 (.node 115172 1 .leaf .leaf) (.node 115217 35 .leaf .leaf)) (.node 115262 13 (.node 115235 1 .leaf .leaf) (.node 115277 6 .leaf .leaf))) (.node 115397 1 (.node 115352 1 (.node 115322 1 .leaf .leaf) (.node 115367 1 .leaf .leaf)) (.node 115667 32 (.node 115412 1 .leaf .leaf) (.node 115670 2 .leaf .leaf)))) (.node 116357 1 (.node 115910 5 (.node 115892 35 (.node 115712 2 .leaf .leaf) (.node 115907 6 .leaf .leaf)) (.node 116342 4 (.node 115952 22 .leaf .leaf) (.node 116345 4 .leaf .leaf))) (.node 116585 1 (.node 116567 4 (.node 116387 1 .leaf .leaf) (.node 116582 3 .leaf .leaf)) (.node 117017 1 (.node 116627 3 .leaf .leaf) .leaf)))))) (.node 118685 4 (.node 118472 1 (.node 118370 9 (.node 117695 1 (.node 117257 1 (.node 117062 1 (.node 117032 1 .leaf .leaf) (.node 117242 1 .leaf .leaf)) (.node 117302 1 (.node 117260 1 .leaf .leaf) (.node 117692 1 .leaf .leaf))) (.node 117932 1 (.node 117737 1 (.node 117707 1 .leaf .leaf) (.node 117917 1 .leaf .leaf)) (.node 117977 1 (.node 117935 1 .leaf .leaf) (.node 118367 37 .leaf .leaf)))) (.node 118394 2 (.node 118382 34 (.node 118376 1 (.node 118373 3 .leaf .leaf) (.node 118379 1 .leaf .leaf)) (.node 118388 2 (.node 118385 3 .leaf .leaf) (.node 118391 2 .leaf .leaf))) (.node 118430 3 (.node 118415 2 (.node 118412 7 .leaf .leaf) (.node 118427 4 .leaf .leaf)) (.node 118460 3 (.node 118457 1 .leaf .leaf) .leaf)))) (.node 118610 5 (.node 118562 1 (.node 118517 1 (.node 118502 1 (.node 118475 3 .leaf .leaf) (.node 118505 2 .leaf .leaf)) (.node 118547 1 (.node 118520 1 .leaf .leaf) (.node 118550 2 .leaf .leaf))) (.node 118598 3 (.node 118592 4 (.node 118565 1 .leaf .leaf) (.node 118595 9 .leaf .leaf)) (.node 118604 2 (.node 118601 2 .leaf .leaf) (.node 118607 27 .leaf .leaf)))) (.node 118649 2 (.node 118637 2 (.node 118616 3 (.node 118613 5 .leaf .leaf) (.node 118619 3 .leaf .leaf)) (.node 118643 2 (.node 118640 4 .leaf .leaf) (.node 118646 2 .leaf .leaf))) (.node 118661 1 (.node 118655 3 (.node 118652 3 .leaf .leaf) (.node 118658 1 .leaf .leaf)) (.node 118682 2 (.node 118664 1 .leaf .leaf) .leaf))))) (.node 119294 1 (.node 119132 1 (.node 118775 2 (.node 118730 3 (.node 118700 2 (.node 118697 3 .leaf .leaf) (.node 118727 3 .leaf .leaf)) (.node 118745 1 (.node 118742 1 .leaf .leaf) (.node 118772 1 .leaf .leaf))) (.node 119045 2 (.node 118790 1 (.node 118787 1 .leaf .leaf) (.node 119042 2 .leaf .leaf)) (.node 119087 8 (.node 119057 1 .leaf .leaf) (.node 119102 17 .leaf .leaf)))) (.node 119273 1 (.node 119222 1 (.node 119177 1 (.node 119147 1 .leaf .leaf) (.node 119192 1 .leaf .leaf)) (.node 119267 2 (.node 119237 1 .leaf .leaf) (.node 119270 2 .leaf .leaf))) (.node 119285 1 (.node 119279 1 (.node 119276 1 .leaf .leaf) (.node 119282 10 .leaf .leaf)) (.node 119291 1 (.node 119288 1 .leaf .leaf) .leaf)))) (.node 119960 1 (.node 119447 1 (.node 119357 1 (.node 119327 1 (.node 119312 2 .leaf .leaf) (.node 119330 1 .leaf .leaf)) (.node 119402 1 (.node 119372 1 .leaf .leaf) (.node 119417 1 .leaf .leaf))) (.node 119732 1 (.node 119717 2 (.node 119462 1 .leaf .leaf) (.node 119720 2 .leaf .leaf)) (.node 119942 4 (.node 119762 3 .leaf .leaf) (.node 119957 3 .leaf .leaf)))) (.node 120635 1 (.node 120407 1 (.node 120392 1 (.node 120002 1 .leaf .leaf) (.node 120395 1 .leaf .leaf)) (.node 120617 1 (.node 120437 1 .leaf .leaf) (.node 120632 1 .leaf .leaf))) (.node 121082 1 (.node 121067 1 (.node 120677 1 .leaf .leaf) (.node 121070 1 .leaf .leaf)) (.node 121292 1 (.node 121112 1 .leaf .leaf) .leaf))))))) (.node 138182 1 (.node 128741 3 (.node 125537 1 (.node 125207 13 (.node 125132 29 (.node 125120 40 (.node 121352 1 (.node 121310 1 .leaf .leaf) (.node 125117 32 .leaf .leaf)) (.node 125126 21 (.node 125123 16 .leaf .leaf) (.node 125129 2 .leaf .leaf))) (.node 125144 2 (.node 125138 31 (.node 125135 53 .leaf .leaf) (.node 125141 3 .leaf .leaf)) (.node 125165 16 (.node 125162 8 .leaf .leaf) (.node 125177 10 .leaf .leaf)))) (.node 125360 7 (.node 125297 1 (.node 125252 1 (.node 125222 10 .leaf .leaf) (.node 125267 1 .leaf .leaf)) (.node 125342 35 (.node 125312 1 .leaf .leaf) (.node 125357 15 .leaf .leaf))) (.node 125447 3 (.node 125402 6 (.node 125387 13 .leaf .leaf) (.node 125432 18 .leaf .leaf)) (.node 125492 1 (.node 125477 7 .leaf .leaf) (.node 125522 2 .leaf .leaf))))) (.node 128552 51 (.node 127142 15 (.node 125837 20 (.node 125795 23 (.node 125792 32 .leaf .leaf) (.node 125807 2 .leaf .leaf)) (.node 126467 8 (.node 126032 27 .leaf .leaf) (.node 126707 10 .leaf .leaf))) (.node 128492 37 (.node 127817 15 (.node 127382 10 .leaf .leaf) (.node 128057 3 .leaf .leaf)) (.node 128507 34 (.node 128495 9 .leaf .leaf) (.node 128537 13 .leaf .leaf)))) (.node 128720 16 (.node 128642 1 (.node 128597 1 (.node 128582 1 .leaf .leaf) (.node 128627 1 .leaf .leaf)) (.node 128687 1 (.node 128672 1 .leaf .leaf) (.node 128717 7 .leaf .leaf))) (.node 128732 27 (.node 128726 2 (.node 128723 3 .leaf .leaf) (.node 128729 2 .leaf .leaf)) (.node 128738 5 (.node 128735 5 .leaf .leaf) .leaf))))) (.node 135269 1 (.node 129842 49 (.node 128867 1 (.node 128780 3 (.node 128762 2 (.node 128744 3 .leaf .leaf) (.node 128777 8 .leaf .leaf)) (.node 128822 3 (.node 128807 2 .leaf .leaf) (.node 128852 8 .leaf .leaf))) (.node 129392 11 (.node 128912 1 (.node 128897 1 .leaf .leaf) (.node 129167 5 .leaf .leaf)) (.node 129410 8 (.node 129407 10 .leaf .leaf) (.node 129452 10 .leaf .leaf)))) (.node 135248 2 (.node 131192 1 (.node 130517 1 (.node 130082 44 .leaf .leaf) (.node 130757 1 .leaf .leaf)) (.node 135242 32 (.node 131432 1 .leaf .leaf) (.node 135245 2 .leaf .leaf))) (.node 135260 2 (.node 135254 1 (.node 135251 2 .leaf .leaf) (.node 135257 8 .leaf .leaf)) (.node 135266 1 (.node 135263 1 .leaf .leaf) .leaf)))) (.node 135572 1 (.node 135422 1 (.node 135332 1 (.node 135290 2 (.node 135287 1 .leaf .leaf) (.node 135302 1 .leaf .leaf)) (.node 135377 1 (.node 135347 1 .leaf .leaf) (.node 135392 1 .leaf .leaf))) (.node 135485 1 (.node 135467 2 (.node 135437 1 .leaf .leaf) (.node 135482 3 .leaf .leaf)) (.node 135527 2 (.node 135512 2 .leaf .leaf) (.node 135557 2 .leaf .leaf)))) (.node 135962 2 (.node 135662 1 (.node 135617 1 (.node 135602 1 .leaf .leaf) (.node 135647 1 .leaf .leaf)) (.node 135920 2 (.node 135917 4 .leaf .leaf) (.node 135932 5 .leaf .leaf))) (.node 137267 1 (.node 136592 3 (.node 136157 3 .leaf .leaf) (.node 136832 2 .leaf .leaf)) (.node 137942 1 (.node 137507 1 .leaf .leaf) .leaf)))))) (.node 145607 1 (.node 139292 2 (.node 138854 1 (.node 138752 1 (.node 138662 1 (.node 138620 23 (.node 138617 1 .leaf .leaf) (.node 138632 1 .leaf .leaf)) (.node 138707 1 (.node 138677 1 .leaf .leaf) (.node 138722 1 .leaf .leaf))) (.node 138842 2 (.node 138797 1 (.node 138767 1 .leaf .leaf) (.node 138812 1 .leaf .leaf)) (.node 138848 2 (.node 138845 2 .leaf .leaf) (.node 138851 1 .leaf .leaf)))) (.node 138905 1 (.node 138866 1 (.node 138860 3 (.node 138857 44 .leaf .leaf) (.node 138863 2 .leaf .leaf)) (.node 138887 2 (.node 138869 1 .leaf .leaf) (.node 138902 1 .leaf .leaf))) (.node 138992 1 (.node 138947 1 (.node 138932 2 .leaf .leaf) (.node 138977 1 .leaf .leaf)) (.node 139037 1 (.node 139022 1 .leaf .leaf) .leaf)))) (.node 145382 1 (.node 140882 1 (.node 139577 1 (.node 139532 2 (.node 139517 2 .leaf .leaf) (.node 139535 1 .leaf .leaf)) (.node 140207 1 (.node 139967 1 .leaf .leaf) (.node 140642 1 .leaf .leaf))) (.node 145370 2 (.node 141557 1 (.node 141317 1 .leaf .leaf) (.node 145367 32 .leaf .leaf)) (.node 145376 1 (.node 145373 2 .leaf .leaf) (.node 145379 1 .leaf .leaf)))) (.node 145457 1 (.node 145394 1 (.node 145388 1 (.node 145385 1 .leaf .leaf) (.node 145391 1 .leaf .leaf)) (.node 145415 1 (.node 145412 1 .leaf .leaf) (.node 145427 1 .leaf .leaf))) (.node 145547 1 (.node 145502 1 (.node 145472 1 .leaf .leaf) (.node 145517 1 .leaf .leaf)) (.node 145592 1 (.node 145562 1 .leaf .leaf) .leaf))))) (.node 148937 1 (.node 146957 1 (.node 145772 1 (.node 145682 1 (.node 145637 9 (.node 145610 1 .leaf .leaf) (.node 145652 1 .leaf .leaf)) (.node 145727 1 (.node 145697 1 .leaf .leaf) (.node 145742 1 .leaf .leaf))) (.node 146057 1 (.node 146042 4 (.node 145787 1 .leaf .leaf) (.node 146045 2 .leaf .leaf)) (.node 146282 3 (.node 146087 1 .leaf .leaf) (.node 146717 1 .leaf .leaf)))) (.node 148787 1 (.node 148307 1 (.node 147632 1 (.node 147392 1 .leaf .leaf) (.node 148067 1 .leaf .leaf)) (.node 148745 1 (.node 148742 1 .leaf .leaf) (.node 148757 1 .leaf .leaf))) (.node 148877 1 (.node 148832 1 (.node 148802 1 .leaf .leaf) (.node 148847 1 .leaf .leaf)) (.node 148922 1 (.node 148892 1 .leaf .leaf) .leaf)))) (.node 149102 1 (.node 148988 1 (.node 148976 1 (.node 148970 16 (.node 148967 11 .leaf .leaf) (.node 148973 1 .leaf .leaf)) (.node 148982 27 (.node 148979 1 .leaf .leaf) (.node 148985 1 .leaf .leaf))) (.node 149027 1 (.node 148994 1 (.node 148991 1 .leaf .leaf) (.node 149012 1 .leaf .leaf)) (.node 149057 1 (.node 149030 1 .leaf .leaf) (.node 149072 1 .leaf .leaf)))) (.node 149702 1 (.node 149417 32 (.node 149147 1 (.node 149117 1 .leaf .leaf) (.node 149162 1 .leaf .leaf)) (.node 149657 27 (.node 149642 11 .leaf .leaf) (.node 149660 1 .leaf .leaf))) (.node 151007 1 (.node 150332 1 (.node 150092 1 .leaf .leaf) (.node 150767 1 .leaf .leaf)) (.node 151682 1 (.node 151442 1 .leaf .leaf) .leaf))))))))))
private def naf2UpReg : WUpBst := (.node 3752 ⟨1,[(2,1),(5,1),(2,2)],9,4,4,10,2,[(4,1),(3,2),(3,2)]⟩ (.node 472 ⟨2,[(2,1),(4,1)],6,3,4,8,1,[(3,1),(3,2),(2,1)]⟩ (.node 256 ⟨1,[(2,2),(2,1)],4,3,3,5,2,[(3,1),(2,1)]⟩ (.node 35 ⟨2,[(3,2)],3,2,3,5,1,[(2,1),(3,2)]⟩ (.node 22 ⟨1,[(4,1)],4,2,4,6,2,[(2,1),(2,2),(2,1)]⟩ (.node 17 ⟨1,[(2,2)],2,2,2,3,2,[(3,2)]⟩ (.node 2 ⟨2,[],0,1,2,2,1,[(2,2)]⟩ (.node 1 ⟨1,[],0,1,2,2,2,[(2,1)]⟩ .leaf .leaf) (.node 16 ⟨1,[(2,1)],2,2,2,4,2,[(4,1)]⟩ .leaf .leaf)) (.node 20 ⟨1,[(3,2)],3,2,3,4,2,[(2,2),(2,2)]⟩ (.node 19 ⟨1,[(3,1)],3,2,3,5,2,[(2,2),(3,1)]⟩ .leaf .leaf) .leaf)) (.node 31 ⟨2,[(2,1)],2,2,2,3,1,[(3,1)]⟩ (.node 25 ⟨1,[(5,1)],5,2,4,7,2,[(2,1),(3,2),(2,1)]⟩ (.node 23 ⟨1,[(4,2)],4,2,4,6,2,[(2,1),(2,1),(2,2)]⟩ .leaf .leaf) (.node 26 ⟨1,[(5,2)],5,2,4,7,2,[(2,1),(3,1),(2,2)]⟩ .leaf .leaf)) (.node 34 ⟨2,[(3,1)],3,2,3,4,1,[(2,1),(2,1)]⟩ (.node 32 ⟨2,[(2,2)],2,2,2,4,1,[(4,2)]⟩ .leaf .leaf) .leaf))) (.node 244 ⟨1,[(2,1),(3,1)],5,3,3,7,2,[(4,2),(3,1)]⟩ (.node 41 ⟨2,[(5,2)],5,2,4,7,1,[(2,2),(3,1),(2,2)]⟩ (.node 38 ⟨2,[(4,2)],4,2,4,6,1,[(2,2),(2,1),(2,2)]⟩ (.node 37 ⟨2,[(4,1)],4,2,4,6,1,[(2,2),(2,2),(2,1)]⟩ .leaf .leaf) (.node 40 ⟨2,[(5,1)],5,2,4,7,1,[(2,2),(3,2),(2,1)]⟩ .leaf .leaf)) (.node 242 ⟨1,[(2,1),(2,2)],4,3,2,5,2,[(5,2)]⟩ (.node 241 ⟨1,[(2,1),(2,1)],4,3,2,6,2,[(6,1)]⟩ .leaf .leaf) .leaf)) (.node 248 ⟨1,[(2,1),(4,2)],6,3,4,8,2,[(4,1),(2,1),(2,2)]⟩ (.node 247 ⟨1,[(2,1),(4,1)],6,3,4,8,2,[(4,1),(2,2),(2,1)]⟩ (.node 245 ⟨1,[(2,1),(3,2)],5,3,3,6,2,[(4,2),(2,2)]⟩ .leaf .leaf) .leaf) (.node 251 ⟨1,[(2,1),(5,2)],7,3,4,9,2,[(4,1),(3,1),(2,2)]⟩ (.node 250 ⟨1,[(2,1),(5,1)],7,3,4,9,2,[(4,1),(3,2),(2,1)]⟩ .leaf .leaf) .leaf)))) (.node 302 ⟨1,[(3,2),(2,2)],5,3,4,7,2,[(2,2),(2,1),(3,2)]⟩ (.node 266 ⟨1,[(2,2),(5,2)],7,3,4,9,2,[(3,2),(4,1),(2,2)]⟩ (.node 262 ⟨1,[(2,2),(4,1)],6,3,4,8,2,[(3,2),(3,2),(2,1)]⟩ (.node 259 ⟨1,[(2,2),(3,1)],5,3,4,7,2,[(3,2),(2,2),(2,1)]⟩ (.node 257 ⟨1,[(2,2),(2,2)],4,3,3,6,2,[(3,1),(3,2)]⟩ .leaf .leaf) (.node 260 ⟨1,[(2,2),(3,2)],5,3,4,7,2,[(3,2),(2,1),(2,2)]⟩ .leaf .leaf)) (.node 265 ⟨1,[(2,2),(5,1)],7,3,4,9,2,[(3,2),(4,2),(2,1)]⟩ (.node 263 ⟨1,[(2,2),(4,2)],6,3,4,8,2,[(3,2),(3,1),(2,2)]⟩ .leaf .leaf) .leaf)) (.node 289 ⟨1,[(3,1),(3,1)],6,3,4,8,2,[(2,2),(3,2),(3,1)]⟩ (.node 287 ⟨1,[(3,1),(2,2)],5,3,3,6,2,[(2,2),(4,2)]⟩ (.node 286 ⟨1,[(3,1),(2,1)],5,3,3,7,2,[(2,2),(5,1)]⟩ .leaf .leaf) .leaf) (.node 301 ⟨1,[(3,2),(2,1)],5,3,4,6,2,[(2,2),(2,1),(2,1)]⟩ (.node 290 ⟨1,[(3,1),(3,2)],6,3,4,7,2,[(2,2),(3,2),(2,2)]⟩ .leaf .leaf) .leaf))) (.node 391 ⟨1,[(5,2),(2,1)],7,3,4,8,2,[(2,1),(3,1),(3,1)]⟩ (.node 347 ⟨1,[(4,2),(2,2)],6,3,4,8,2,[(2,1),(2,1),(4,2)]⟩ (.node 332 ⟨1,[(4,1),(2,2)],6,3,4,7,2,[(2,1),(2,2),(3,2)]⟩ (.node 331 ⟨1,[(4,1),(2,1)],6,3,4,8,2,[(2,1),(2,2),(4,1)]⟩ .leaf .leaf) (.node 346 ⟨1,[(4,2),(2,1)],6,3,4,7,2,[(2,1),(2,1),(3,1)]⟩ .leaf .leaf)) (.node 377 ⟨1,[(5,1),(2,2)],7,3,4,8,2,[(2,1),(3,2),(3,2)]⟩ (.node 376 ⟨1,[(5,1),(2,1)],7,3,4,9,2,[(2,1),(3,2),(4,1)]⟩ .leaf .leaf) .leaf)) (.node 467 ⟨2,[(2,1),(2,2)],4,3,3,5,1,[(3,2),(2,2)]⟩ (.node 466 ⟨2,[(2,1),(2,1)],4,3,3,6,1,[(3,2),(3,1)]⟩ (.node 392 ⟨1,[(5,2),(2,2)],7,3,4,9,2,[(2,1),(3,1),(4,2)]⟩ .leaf .leaf) .leaf) (.node 470 ⟨2,[(2,1),(3,2)],5,3,4,7,1,[(3,1),(2,1),(2,2)]⟩ (.node 469 ⟨2,[(2,1),(3,1)],5,3,4,7,1,[(3,1),(2,2),(2,1)]⟩ .leaf .leaf) .leaf))))) (.node 3617 ⟨1,[(2,1),(2,1),(2,2)],6,4,2,7,2,[(6,2)]⟩ (.node 526 ⟨2,[(3,2),(2,1)],5,3,3,6,1,[(2,1),(4,1)]⟩ (.node 485 ⟨2,[(2,2),(3,2)],5,3,3,7,1,[(4,1),(3,2)]⟩ (.node 481 ⟨2,[(2,2),(2,1)],4,3,2,5,1,[(5,1)]⟩ (.node 475 ⟨2,[(2,1),(5,1)],7,3,4,9,1,[(3,1),(4,2),(2,1)]⟩ (.node 473 ⟨2,[(2,1),(4,2)],6,3,4,8,1,[(3,1),(3,1),(2,2)]⟩ .leaf .leaf) (.node 476 ⟨2,[(2,1),(5,2)],7,3,4,9,1,[(3,1),(4,1),(2,2)]⟩ .leaf .leaf)) (.node 484 ⟨2,[(2,2),(3,1)],5,3,3,6,1,[(4,1),(2,1)]⟩ (.node 482 ⟨2,[(2,2),(2,2)],4,3,2,6,1,[(6,2)]⟩ .leaf .leaf) .leaf)) (.node 491 ⟨2,[(2,2),(5,2)],7,3,4,9,1,[(4,2),(3,1),(2,2)]⟩ (.node 488 ⟨2,[(2,2),(4,2)],6,3,4,8,1,[(4,2),(2,1),(2,2)]⟩ (.node 487 ⟨2,[(2,2),(4,1)],6,3,4,8,1,[(4,2),(2,2),(2,1)]⟩ .leaf .leaf) (.node 490 ⟨2,[(2,2),(5,1)],7,3,4,9,1,[(4,2),(3,2),(2,1)]⟩ .leaf .leaf)) (.node 512 ⟨2,[(3,1),(2,2)],5,3,4,6,1,[(2,1),(2,2),(2,2)]⟩ (.node 511 ⟨2,[(3,1),(2,1)],5,3,4,7,1,[(2,1),(2,2),(3,1)]⟩ .leaf .leaf) .leaf))) (.node 572 ⟨2,[(4,2),(2,2)],6,3,4,8,1,[(2,2),(2,1),(4,2)]⟩ (.node 556 ⟨2,[(4,1),(2,1)],6,3,4,8,1,[(2,2),(2,2),(4,1)]⟩ (.node 529 ⟨2,[(3,2),(3,1)],6,3,4,7,1,[(2,1),(3,1),(2,1)]⟩ (.node 527 ⟨2,[(3,2),(2,2)],5,3,3,7,1,[(2,1),(5,2)]⟩ .leaf .leaf) (.node 530 ⟨2,[(3,2),(3,2)],6,3,4,8,1,[(2,1),(3,1),(3,2)]⟩ .leaf .leaf)) (.node 571 ⟨2,[(4,2),(2,1)],6,3,4,7,1,[(2,2),(2,1),(3,1)]⟩ (.node 557 ⟨2,[(4,1),(2,2)],6,3,4,7,1,[(2,2),(2,2),(3,2)]⟩ .leaf .leaf) .leaf)) (.node 616 ⟨2,[(5,2),(2,1)],7,3,4,8,1,[(2,2),(3,1),(3,1)]⟩ (.node 602 ⟨2,[(5,1),(2,2)],7,3,4,8,1,[(2,2),(3,2),(3,2)]⟩ (.node 601 ⟨2,[(5,1),(2,1)],7,3,4,9,1,[(2,2),(3,2),(4,1)]⟩ .leaf .leaf) .leaf) (.node 3616 ⟨1,[(2,1),(2,1),(2,1)],6,4,2,8,2,[(6,1)]⟩ (.node 617 ⟨2,[(5,2),(2,2)],7,3,4,9,1,[(2,2),(3,1),(4,2)]⟩ .leaf .leaf) .leaf)))) (.node 3640 ⟨1,[(2,1),(2,2),(5,1)],9,4,4,11,2,[(5,2),(4,2),(2,1)]⟩ (.node 3631 ⟨1,[(2,1),(2,2),(2,1)],6,4,3,7,2,[(5,1),(2,1)]⟩ (.node 3623 ⟨1,[(2,1),(2,1),(4,2)],8,4,4,10,2,[(6,1),(2,1),(2,2)]⟩ (.node 3620 ⟨1,[(2,1),(2,1),(3,2)],7,4,3,8,2,[(6,2),(2,2)]⟩ (.node 3619 ⟨1,[(2,1),(2,1),(3,1)],7,4,3,9,2,[(6,2),(3,1)]⟩ .leaf .leaf) (.node 3622 ⟨1,[(2,1),(2,1),(4,1)],8,4,4,10,2,[(6,1),(2,2),(2,1)]⟩ .leaf .leaf)) (.node 3626 ⟨1,[(2,1),(2,1),(5,2)],9,4,4,11,2,[(6,1),(3,1),(2,2)]⟩ (.node 3625 ⟨1,[(2,1),(2,1),(5,1)],9,4,4,11,2,[(6,1),(3,2),(2,1)]⟩ .leaf .leaf) .leaf)) (.node 3635 ⟨1,[(2,1),(2,2),(3,2)],7,4,4,9,2,[(5,2),(2,1),(2,2)]⟩ (.node 3634 ⟨1,[(2,1),(2,2),(3,1)],7,4,4,9,2,[(5,2),(2,2),(2,1)]⟩ (.node 3632 ⟨1,[(2,1),(2,2),(2,2)],6,4,3,8,2,[(5,1),(3,2)]⟩ .leaf .leaf) .leaf) (.node 3638 ⟨1,[(2,1),(2,2),(4,2)],8,4,4,10,2,[(5,2),(3,1),(2,2)]⟩ (.node 3637 ⟨1,[(2,1),(2,2),(4,1)],8,4,4,10,2,[(5,2),(3,2),(2,1)]⟩ .leaf .leaf) .leaf))) (.node 3677 ⟨1,[(2,1),(3,2),(2,2)],7,4,4,9,2,[(4,2),(2,1),(3,2)]⟩ (.node 3664 ⟨1,[(2,1),(3,1),(3,1)],8,4,4,10,2,[(4,2),(3,2),(3,1)]⟩ (.node 3661 ⟨1,[(2,1),(3,1),(2,1)],7,4,3,9,2,[(4,2),(5,1)]⟩ (.node 3641 ⟨1,[(2,1),(2,2),(5,2)],9,4,4,11,2,[(5,2),(4,1),(2,2)]⟩ .leaf .leaf) (.node 3662 ⟨1,[(2,1),(3,1),(2,2)],7,4,3,8,2,[(4,2),(4,2)]⟩ .leaf .leaf)) (.node 3676 ⟨1,[(2,1),(3,2),(2,1)],7,4,4,8,2,[(4,2),(2,1),(2,1)]⟩ (.node 3665 ⟨1,[(2,1),(3,1),(3,2)],8,4,4,9,2,[(4,2),(3,2),(2,2)]⟩ .leaf .leaf) .leaf)) (.node 3721 ⟨1,[(2,1),(4,2),(2,1)],8,4,4,9,2,[(4,1),(2,1),(3,1)]⟩ (.node 3707 ⟨1,[(2,1),(4,1),(2,2)],8,4,4,9,2,[(4,1),(2,2),(3,2)]⟩ (.node 3706 ⟨1,[(2,1),(4,1),(2,1)],8,4,4,10,2,[(4,1),(2,2),(4,1)]⟩ .leaf .leaf) .leaf) (.node 3751 ⟨1,[(2,1),(5,1),(2,1)],9,4,4,11,2,[(4,1),(3,2),(4,1)]⟩ (.node 3722 ⟨1,[(2,1),(4,2),(2,2)],8,4,4,10,2,[(4,1),(2,1),(4,2)]⟩ .leaf .leaf) .leaf)))))) (.node 7126 ⟨2,[(2,1),(5,1),(2,1)],9,4,4,11,1,[(3,1),(4,2),(4,1)]⟩ (.node 4336 ⟨1,[(3,1),(3,1),(2,1)],8,4,4,10,2,[(2,2),(3,2),(5,1)]⟩ (.node 3932 ⟨1,[(2,2),(4,1),(2,2)],8,4,4,9,2,[(3,2),(3,2),(3,2)]⟩ (.node 3859 ⟨1,[(2,2),(2,2),(3,1)],7,4,4,8,2,[(3,1),(3,1),(2,1)]⟩ (.node 3842 ⟨1,[(2,2),(2,1),(2,2)],6,4,4,7,2,[(3,1),(2,2),(2,2)]⟩ (.node 3767 ⟨1,[(2,1),(5,2),(2,2)],9,4,4,11,2,[(4,1),(3,1),(4,2)]⟩ (.node 3766 ⟨1,[(2,1),(5,2),(2,1)],9,4,4,10,2,[(4,1),(3,1),(3,1)]⟩ .leaf .leaf) (.node 3841 ⟨1,[(2,2),(2,1),(2,1)],6,4,4,8,2,[(3,1),(2,2),(3,1)]⟩ .leaf .leaf)) (.node 3857 ⟨1,[(2,2),(2,2),(2,2)],6,4,3,8,2,[(3,1),(5,2)]⟩ (.node 3856 ⟨1,[(2,2),(2,2),(2,1)],6,4,3,7,2,[(3,1),(4,1)]⟩ .leaf .leaf) .leaf)) (.node 3901 ⟨1,[(2,2),(3,2),(2,1)],7,4,4,8,2,[(3,2),(2,1),(3,1)]⟩ (.node 3886 ⟨1,[(2,2),(3,1),(2,1)],7,4,4,9,2,[(3,2),(2,2),(4,1)]⟩ (.node 3860 ⟨1,[(2,2),(2,2),(3,2)],7,4,4,9,2,[(3,1),(3,1),(3,2)]⟩ .leaf .leaf) (.node 3887 ⟨1,[(2,2),(3,1),(2,2)],7,4,4,8,2,[(3,2),(2,2),(3,2)]⟩ .leaf .leaf)) (.node 3931 ⟨1,[(2,2),(4,1),(2,1)],8,4,4,10,2,[(3,2),(3,2),(4,1)]⟩ (.node 3902 ⟨1,[(2,2),(3,2),(2,2)],7,4,4,9,2,[(3,2),(2,1),(4,2)]⟩ .leaf .leaf) .leaf))) (.node 4291 ⟨1,[(3,1),(2,1),(2,1)],7,4,3,9,2,[(2,2),(6,1)]⟩ (.node 3977 ⟨1,[(2,2),(5,1),(2,2)],9,4,4,10,2,[(3,2),(4,2),(3,2)]⟩ (.node 3947 ⟨1,[(2,2),(4,2),(2,2)],8,4,4,10,2,[(3,2),(3,1),(4,2)]⟩ (.node 3946 ⟨1,[(2,2),(4,2),(2,1)],8,4,4,9,2,[(3,2),(3,1),(3,1)]⟩ .leaf .leaf) (.node 3976 ⟨1,[(2,2),(5,1),(2,1)],9,4,4,11,2,[(3,2),(4,2),(4,1)]⟩ .leaf .leaf)) (.node 3992 ⟨1,[(2,2),(5,2),(2,2)],9,4,4,11,2,[(3,2),(4,1),(4,2)]⟩ (.node 3991 ⟨1,[(2,2),(5,2),(2,1)],9,4,4,10,2,[(3,2),(4,1),(3,1)]⟩ .leaf .leaf) .leaf)) (.node 4295 ⟨1,[(3,1),(2,1),(3,2)],8,4,4,9,2,[(2,2),(5,2),(2,2)]⟩ (.node 4294 ⟨1,[(3,1),(2,1),(3,1)],8,4,4,10,2,[(2,2),(5,2),(3,1)]⟩ (.node 4292 ⟨1,[(3,1),(2,1),(2,2)],7,4,3,8,2,[(2,2),(6,2)]⟩ .leaf .leaf) .leaf) (.node 4307 ⟨1,[(3,1),(2,2),(2,2)],7,4,4,9,2,[(2,2),(4,1),(3,2)]⟩ (.node 4306 ⟨1,[(3,1),(2,2),(2,1)],7,4,4,8,2,[(2,2),(4,1),(2,1)]⟩ .leaf .leaf) .leaf)))) (.node 6992 ⟨2,[(2,1),(2,1),(2,2)],6,4,3,7,1,[(3,2),(4,2)]⟩ (.node 5207 ⟨1,[(4,2),(2,2),(2,2)],8,4,4,10,2,[(2,1),(2,1),(6,2)]⟩ (.node 4966 ⟨1,[(4,1),(2,1),(2,1)],8,4,4,10,2,[(2,1),(2,2),(6,1)]⟩ (.node 4531 ⟨1,[(3,2),(2,2),(2,1)],7,4,4,8,2,[(2,2),(2,1),(4,1)]⟩ (.node 4337 ⟨1,[(3,1),(3,1),(2,2)],8,4,4,9,2,[(2,2),(3,2),(4,2)]⟩ .leaf .leaf) (.node 4532 ⟨1,[(3,2),(2,2),(2,2)],7,4,4,9,2,[(2,2),(2,1),(5,2)]⟩ .leaf .leaf)) (.node 5206 ⟨1,[(4,2),(2,2),(2,1)],8,4,4,9,2,[(2,1),(2,1),(5,1)]⟩ (.node 4967 ⟨1,[(4,1),(2,1),(2,2)],8,4,4,9,2,[(2,1),(2,2),(5,2)]⟩ .leaf .leaf) .leaf)) (.node 5881 ⟨1,[(5,2),(2,2),(2,1)],9,4,4,10,2,[(2,1),(3,1),(5,1)]⟩ (.node 5642 ⟨1,[(5,1),(2,1),(2,2)],9,4,4,10,2,[(2,1),(3,2),(5,2)]⟩ (.node 5641 ⟨1,[(5,1),(2,1),(2,1)],9,4,4,11,2,[(2,1),(3,2),(6,1)]⟩ .leaf .leaf) .leaf) (.node 6991 ⟨2,[(2,1),(2,1),(2,1)],6,4,3,8,1,[(3,2),(5,1)]⟩ (.node 5882 ⟨1,[(5,2),(2,2),(2,2)],9,4,4,11,2,[(2,1),(3,1),(6,2)]⟩ .leaf .leaf) .leaf))) (.node 7051 ⟨2,[(2,1),(3,2),(2,1)],7,4,4,8,1,[(3,1),(2,1),(3,1)]⟩ (.node 7007 ⟨2,[(2,1),(2,2),(2,2)],6,4,4,8,1,[(3,2),(2,1),(3,2)]⟩ (.node 6995 ⟨2,[(2,1),(2,1),(3,2)],7,4,4,8,1,[(3,2),(3,2),(2,2)]⟩ (.node 6994 ⟨2,[(2,1),(2,1),(3,1)],7,4,4,9,1,[(3,2),(3,2),(3,1)]⟩ .leaf .leaf) (.node 7006 ⟨2,[(2,1),(2,2),(2,1)],6,4,4,7,1,[(3,2),(2,1),(2,1)]⟩ .leaf .leaf)) (.node 7037 ⟨2,[(2,1),(3,1),(2,2)],7,4,4,8,1,[(3,1),(2,2),(3,2)]⟩ (.node 7036 ⟨2,[(2,1),(3,1),(2,1)],7,4,4,9,1,[(3,1),(2,2),(4,1)]⟩ .leaf .leaf) .leaf)) (.node 7082 ⟨2,[(2,1),(4,1),(2,2)],8,4,4,9,1,[(3,1),(3,2),(3,2)]⟩ (.node 7081 ⟨2,[(2,1),(4,1),(2,1)],8,4,4,10,1,[(3,1),(3,2),(4,1)]⟩ (.node 7052 ⟨2,[(2,1),(3,2),(2,2)],7,4,4,9,1,[(3,1),(2,1),(4,2)]⟩ .leaf .leaf) .leaf) (.node 7097 ⟨2,[(2,1),(4,2),(2,2)],8,4,4,10,1,[(3,1),(3,1),(4,2)]⟩ (.node 7096 ⟨2,[(2,1),(4,2),(2,1)],8,4,4,9,1,[(3,1),(3,1),(3,1)]⟩ .leaf .leaf) .leaf))))) (.node 7306 ⟨2,[(2,2),(4,1),(2,1)],8,4,4,10,1,[(4,2),(2,2),(4,1)]⟩ (.node 7232 ⟨2,[(2,2),(2,2),(2,2)],6,4,2,8,1,[(6,2)]⟩ (.node 7220 ⟨2,[(2,2),(2,1),(3,2)],7,4,4,9,1,[(5,1),(2,1),(2,2)]⟩ (.node 7216 ⟨2,[(2,2),(2,1),(2,1)],6,4,3,8,1,[(5,2),(3,1)]⟩ (.node 7141 ⟨2,[(2,1),(5,2),(2,1)],9,4,4,10,1,[(3,1),(4,1),(3,1)]⟩ (.node 7127 ⟨2,[(2,1),(5,1),(2,2)],9,4,4,10,1,[(3,1),(4,2),(3,2)]⟩ .leaf .leaf) (.node 7142 ⟨2,[(2,1),(5,2),(2,2)],9,4,4,11,1,[(3,1),(4,1),(4,2)]⟩ .leaf .leaf)) (.node 7219 ⟨2,[(2,2),(2,1),(3,1)],7,4,4,9,1,[(5,1),(2,2),(2,1)]⟩ (.node 7217 ⟨2,[(2,2),(2,1),(2,2)],6,4,3,7,1,[(5,2),(2,2)]⟩ .leaf .leaf) .leaf)) (.node 7225 ⟨2,[(2,2),(2,1),(5,1)],9,4,4,11,1,[(5,1),(4,2),(2,1)]⟩ (.node 7223 ⟨2,[(2,2),(2,1),(4,2)],8,4,4,10,1,[(5,1),(3,1),(2,2)]⟩ (.node 7222 ⟨2,[(2,2),(2,1),(4,1)],8,4,4,10,1,[(5,1),(3,2),(2,1)]⟩ .leaf .leaf) .leaf) (.node 7231 ⟨2,[(2,2),(2,2),(2,1)],6,4,2,7,1,[(6,1)]⟩ (.node 7226 ⟨2,[(2,2),(2,1),(5,2)],9,4,4,11,1,[(5,1),(4,1),(2,2)]⟩ .leaf .leaf) .leaf))) (.node 7261 ⟨2,[(2,2),(3,1),(2,1)],7,4,4,9,1,[(4,1),(2,2),(3,1)]⟩ (.node 7238 ⟨2,[(2,2),(2,2),(4,2)],8,4,4,10,1,[(6,2),(2,1),(2,2)]⟩ (.node 7235 ⟨2,[(2,2),(2,2),(3,2)],7,4,3,9,1,[(6,1),(3,2)]⟩ (.node 7234 ⟨2,[(2,2),(2,2),(3,1)],7,4,3,8,1,[(6,1),(2,1)]⟩ .leaf .leaf) (.node 7237 ⟨2,[(2,2),(2,2),(4,1)],8,4,4,10,1,[(6,2),(2,2),(2,1)]⟩ .leaf .leaf)) (.node 7241 ⟨2,[(2,2),(2,2),(5,2)],9,4,4,11,1,[(6,2),(3,1),(2,2)]⟩ (.node 7240 ⟨2,[(2,2),(2,2),(5,1)],9,4,4,11,1,[(6,2),(3,2),(2,1)]⟩ .leaf .leaf) .leaf)) (.node 7277 ⟨2,[(2,2),(3,2),(2,2)],7,4,3,9,1,[(4,1),(5,2)]⟩ (.node 7276 ⟨2,[(2,2),(3,2),(2,1)],7,4,3,8,1,[(4,1),(4,1)]⟩ (.node 7262 ⟨2,[(2,2),(3,1),(2,2)],7,4,4,8,1,[(4,1),(2,2),(2,2)]⟩ .leaf .leaf) .leaf) (.node 7280 ⟨2,[(2,2),(3,2),(3,2)],8,4,4,10,1,[(4,1),(3,1),(3,2)]⟩ (.node 7279 ⟨2,[(2,2),(3,2),(3,1)],8,4,4,9,1,[(4,1),(3,1),(2,1)]⟩ .leaf .leaf) .leaf)))) (.node 7907 ⟨2,[(3,2),(2,2),(2,2)],7,4,3,9,1,[(2,1),(6,2)]⟩ (.node 7367 ⟨2,[(2,2),(5,2),(2,2)],9,4,4,11,1,[(4,2),(3,1),(4,2)]⟩ (.node 7351 ⟨2,[(2,2),(5,1),(2,1)],9,4,4,11,1,[(4,2),(3,2),(4,1)]⟩ (.node 7321 ⟨2,[(2,2),(4,2),(2,1)],8,4,4,9,1,[(4,2),(2,1),(3,1)]⟩ (.node 7307 ⟨2,[(2,2),(4,1),(2,2)],8,4,4,9,1,[(4,2),(2,2),(3,2)]⟩ .leaf .leaf) (.node 7322 ⟨2,[(2,2),(4,2),(2,2)],8,4,4,10,1,[(4,2),(2,1),(4,2)]⟩ .leaf .leaf)) (.node 7366 ⟨2,[(2,2),(5,2),(2,1)],9,4,4,10,1,[(4,2),(3,1),(3,1)]⟩ (.node 7352 ⟨2,[(2,2),(5,1),(2,2)],9,4,4,10,1,[(4,2),(3,2),(3,2)]⟩ .leaf .leaf) .leaf)) (.node 7891 ⟨2,[(3,2),(2,1),(2,1)],7,4,4,9,1,[(2,1),(4,2),(3,1)]⟩ (.node 7667 ⟨2,[(3,1),(2,1),(2,2)],7,4,4,8,1,[(2,1),(2,2),(4,2)]⟩ (.node 7666 ⟨2,[(3,1),(2,1),(2,1)],7,4,4,9,1,[(2,1),(2,2),(5,1)]⟩ .leaf .leaf) .leaf) (.node 7906 ⟨2,[(3,2),(2,2),(2,1)],7,4,3,8,1,[(2,1),(6,1)]⟩ (.node 7892 ⟨2,[(3,2),(2,1),(2,2)],7,4,4,8,1,[(2,1),(4,2),(2,2)]⟩ .leaf .leaf) .leaf))) (.node 8581 ⟨2,[(4,2),(2,2),(2,1)],8,4,4,9,1,[(2,2),(2,1),(5,1)]⟩ (.node 7952 ⟨2,[(3,2),(3,2),(2,2)],8,4,4,10,1,[(2,1),(3,1),(5,2)]⟩ (.node 7910 ⟨2,[(3,2),(2,2),(3,2)],8,4,4,10,1,[(2,1),(5,1),(3,2)]⟩ (.node 7909 ⟨2,[(3,2),(2,2),(3,1)],8,4,4,9,1,[(2,1),(5,1),(2,1)]⟩ .leaf .leaf) (.node 7951 ⟨2,[(3,2),(3,2),(2,1)],8,4,4,9,1,[(2,1),(3,1),(4,1)]⟩ .leaf .leaf)) (.node 8342 ⟨2,[(4,1),(2,1),(2,2)],8,4,4,9,1,[(2,2),(2,2),(5,2)]⟩ (.node 8341 ⟨2,[(4,1),(2,1),(2,1)],8,4,4,10,1,[(2,2),(2,2),(6,1)]⟩ .leaf .leaf) .leaf)) (.node 9017 ⟨2,[(5,1),(2,1),(2,2)],9,4,4,10,1,[(2,2),(3,2),(5,2)]⟩ (.node 9016 ⟨2,[(5,1),(2,1),(2,1)],9,4,4,11,1,[(2,2),(3,2),(6,1)]⟩ (.node 8582 ⟨2,[(4,2),(2,2),(2,2)],8,4,4,10,1,[(2,2),(2,1),(6,2)]⟩ .leaf .leaf) .leaf) (.node 9257 ⟨2,[(5,2),(2,2),(2,2)],9,4,4,11,1,[(2,2),(3,1),(6,2)]⟩ (.node 9256 ⟨2,[(5,2),(2,2),(2,1)],9,4,4,10,1,[(2,2),(3,1),(5,1)]⟩ .leaf .leaf) .leaf)))))))
private def naf2UpTop : WUpBst := (.node 3752 ⟨1,[(2,1),(5,1),(2,2)],9,4,4,10,2,[(4,1),(3,2),(3,2)]⟩ (.node 473 ⟨2,[(2,1),(4,2)],6,3,4,8,1,[(3,1),(3,1),(2,2)]⟩ (.node 257 ⟨1,[(2,2),(2,2)],4,3,3,6,2,[(3,1),(3,2)]⟩ (.node 35 ⟨2,[(3,2)],3,2,3,5,1,[(2,1),(3,2)]⟩ (.node 23 ⟨1,[(4,2)],4,2,4,6,2,[(2,1),(2,1),(2,2)]⟩ (.node 17 ⟨1,[(2,2)],2,2,2,3,2,[(3,2)]⟩ (.node 2 ⟨2,[],0,1,2,2,1,[(2,2)]⟩ .leaf .leaf) (.node 20 ⟨1,[(3,2)],3,2,3,4,2,[(2,2),(2,2)]⟩ .leaf .leaf)) (.node 32 ⟨2,[(2,2)],2,2,2,4,1,[(4,2)]⟩ (.node 26 ⟨1,[(5,2)],5,2,4,7,2,[(2,1),(3,1),(2,2)]⟩ .leaf .leaf) .leaf)) (.node 245 ⟨1,[(2,1),(3,2)],5,3,3,6,2,[(4,2),(2,2)]⟩ (.node 41 ⟨2,[(5,2)],5,2,4,7,1,[(2,2),(3,1),(2,2)]⟩ (.node 38 ⟨2,[(4,2)],4,2,4,6,1,[(2,2),(2,1),(2,2)]⟩ .leaf .leaf) (.node 242 ⟨1,[(2,1),(2,2)],4,3,2,5,2,[(5,2)]⟩ .leaf .leaf)) (.node 251 ⟨1,[(2,1),(5,2)],7,3,4,9,2,[(4,1),(3,1),(2,2)]⟩ (.node 248 ⟨1,[(2,1),(4,2)],6,3,4,8,2,[(4,1),(2,1),(2,2)]⟩ .leaf .leaf) .leaf))) (.node 332 ⟨1,[(4,1),(2,2)],6,3,4,7,2,[(2,1),(2,2),(3,2)]⟩ (.node 287 ⟨1,[(3,1),(2,2)],5,3,3,6,2,[(2,2),(4,2)]⟩ (.node 263 ⟨1,[(2,2),(4,2)],6,3,4,8,2,[(3,2),(3,1),(2,2)]⟩ (.node 260 ⟨1,[(2,2),(3,2)],5,3,4,7,2,[(3,2),(2,1),(2,2)]⟩ .leaf .leaf) (.node 266 ⟨1,[(2,2),(5,2)],7,3,4,9,2,[(3,2),(4,1),(2,2)]⟩ .leaf .leaf)) (.node 302 ⟨1,[(3,2),(2,2)],5,3,4,7,2,[(2,2),(2,1),(3,2)]⟩ (.node 290 ⟨1,[(3,1),(3,2)],6,3,4,7,2,[(2,2),(3,2),(2,2)]⟩ .leaf .leaf) .leaf)) (.node 392 ⟨1,[(5,2),(2,2)],7,3,4,9,2,[(2,1),(3,1),(4,2)]⟩ (.node 377 ⟨1,[(5,1),(2,2)],7,3,4,8,2,[(2,1),(3,2),(3,2)]⟩ (.node 347 ⟨1,[(4,2),(2,2)],6,3,4,8,2,[(2,1),(2,1),(4,2)]⟩ .leaf .leaf) .leaf) (.node 470 ⟨2,[(2,1),(3,2)],5,3,4,7,1,[(3,1),(2,1),(2,2)]⟩ (.node 467 ⟨2,[(2,1),(2,2)],4,3,3,5,1,[(3,2),(2,2)]⟩ .leaf .leaf) .leaf)))) (.node 3617 ⟨1,[(2,1),(2,1),(2,2)],6,4,2,7,2,[(6,2)]⟩ (.node 527 ⟨2,[(3,2),(2,2)],5,3,3,7,1,[(2,1),(5,2)]⟩ (.node 488 ⟨2,[(2,2),(4,2)],6,3,4,8,1,[(4,2),(2,1),(2,2)]⟩ (.node 482 ⟨2,[(2,2),(2,2)],4,3,2,6,1,[(6,2)]⟩ (.node 476 ⟨2,[(2,1),(5,2)],7,3,4,9,1,[(3,1),(4,1),(2,2)]⟩ .leaf .leaf) (.node 485 ⟨2,[(2,2),(3,2)],5,3,3,7,1,[(4,1),(3,2)]⟩ .leaf .leaf)) (.node 512 ⟨2,[(3,1),(2,2)],5,3,4,6,1,[(2,1),(2,2),(2,2)]⟩ (.node 491 ⟨2,[(2,2),(5,2)],7,3,4,9,1,[(4,2),(3,1),(2,2)]⟩ .leaf .leaf) .leaf)) (.node 572 ⟨2,[(4,2),(2,2)],6,3,4,8,1,[(2,2),(2,1),(4,2)]⟩ (.node 557 ⟨2,[(4,1),(2,2)],6,3,4,7,1,[(2,2),(2,2),(3,2)]⟩ (.node 530 ⟨2,[(3,2),(3,2)],6,3,4,8,1,[(2,1),(3,1),(3,2)]⟩ .leaf .leaf) .leaf) (.node 617 ⟨2,[(5,2),(2,2)],7,3,4,9,1,[(2,2),(3,1),(4,2)]⟩ (.node 602 ⟨2,[(5,1),(2,2)],7,3,4,8,1,[(2,2),(3,2),(3,2)]⟩ .leaf .leaf) .leaf))) (.node 3641 ⟨1,[(2,1),(2,2),(5,2)],9,4,4,11,2,[(5,2),(4,1),(2,2)]⟩ (.node 3632 ⟨1,[(2,1),(2,2),(2,2)],6,4,3,8,2,[(5,1),(3,2)]⟩ (.node 3623 ⟨1,[(2,1),(2,1),(4,2)],8,4,4,10,2,[(6,1),(2,1),(2,2)]⟩ (.node 3620 ⟨1,[(2,1),(2,1),(3,2)],7,4,3,8,2,[(6,2),(2,2)]⟩ .leaf .leaf) (.node 3626 ⟨1,[(2,1),(2,1),(5,2)],9,4,4,11,2,[(6,1),(3,1),(2,2)]⟩ .leaf .leaf)) (.node 3638 ⟨1,[(2,1),(2,2),(4,2)],8,4,4,10,2,[(5,2),(3,1),(2,2)]⟩ (.node 3635 ⟨1,[(2,1),(2,2),(3,2)],7,4,4,9,2,[(5,2),(2,1),(2,2)]⟩ .leaf .leaf) .leaf)) (.node 3677 ⟨1,[(2,1),(3,2),(2,2)],7,4,4,9,2,[(4,2),(2,1),(3,2)]⟩ (.node 3665 ⟨1,[(2,1),(3,1),(3,2)],8,4,4,9,2,[(4,2),(3,2),(2,2)]⟩ (.node 3662 ⟨1,[(2,1),(3,1),(2,2)],7,4,3,8,2,[(4,2),(4,2)]⟩ .leaf .leaf) .leaf) (.node 3722 ⟨1,[(2,1),(4,2),(2,2)],8,4,4,10,2,[(4,1),(2,1),(4,2)]⟩ (.node 3707 ⟨1,[(2,1),(4,1),(2,2)],8,4,4,9,2,[(4,1),(2,2),(3,2)]⟩ .leaf .leaf) .leaf))))) (.node 7127 ⟨2,[(2,1),(5,1),(2,2)],9,4,4,10,1,[(3,1),(4,2),(3,2)]⟩ (.node 4337 ⟨1,[(3,1),(3,1),(2,2)],8,4,4,9,2,[(2,2),(3,2),(4,2)]⟩ (.node 3932 ⟨1,[(2,2),(4,1),(2,2)],8,4,4,9,2,[(3,2),(3,2),(3,2)]⟩ (.node 3860 ⟨1,[(2,2),(2,2),(3,2)],7,4,4,9,2,[(3,1),(3,1),(3,2)]⟩ (.node 3842 ⟨1,[(2,2),(2,1),(2,2)],6,4,4,7,2,[(3,1),(2,2),(2,2)]⟩ (.node 3767 ⟨1,[(2,1),(5,2),(2,2)],9,4,4,11,2,[(4,1),(3,1),(4,2)]⟩ .leaf .leaf) (.node 3857 ⟨1,[(2,2),(2,2),(2,2)],6,4,3,8,2,[(3,1),(5,2)]⟩ .leaf .leaf)) (.node 3902 ⟨1,[(2,2),(3,2),(2,2)],7,4,4,9,2,[(3,2),(2,1),(4,2)]⟩ (.node 3887 ⟨1,[(2,2),(3,1),(2,2)],7,4,4,8,2,[(3,2),(2,2),(3,2)]⟩ .leaf .leaf) .leaf)) (.node 4292 ⟨1,[(3,1),(2,1),(2,2)],7,4,3,8,2,[(2,2),(6,2)]⟩ (.node 3977 ⟨1,[(2,2),(5,1),(2,2)],9,4,4,10,2,[(3,2),(4,2),(3,2)]⟩ (.node 3947 ⟨1,[(2,2),(4,2),(2,2)],8,4,4,10,2,[(3,2),(3,1),(4,2)]⟩ .leaf .leaf) (.node 3992 ⟨1,[(2,2),(5,2),(2,2)],9,4,4,11,2,[(3,2),(4,1),(4,2)]⟩ .leaf .leaf)) (.node 4307 ⟨1,[(3,1),(2,2),(2,2)],7,4,4,9,2,[(2,2),(4,1),(3,2)]⟩ (.node 4295 ⟨1,[(3,1),(2,1),(3,2)],8,4,4,9,2,[(2,2),(5,2),(2,2)]⟩ .leaf .leaf) .leaf))) (.node 6995 ⟨2,[(2,1),(2,1),(3,2)],7,4,4,8,1,[(3,2),(3,2),(2,2)]⟩ (.node 5642 ⟨1,[(5,1),(2,1),(2,2)],9,4,4,10,2,[(2,1),(3,2),(5,2)]⟩ (.node 4967 ⟨1,[(4,1),(2,1),(2,2)],8,4,4,9,2,[(2,1),(2,2),(5,2)]⟩ (.node 4532 ⟨1,[(3,2),(2,2),(2,2)],7,4,4,9,2,[(2,2),(2,1),(5,2)]⟩ .leaf .leaf) (.node 5207 ⟨1,[(4,2),(2,2),(2,2)],8,4,4,10,2,[(2,1),(2,1),(6,2)]⟩ .leaf .leaf)) (.node 6992 ⟨2,[(2,1),(2,1),(2,2)],6,4,3,7,1,[(3,2),(4,2)]⟩ (.node 5882 ⟨1,[(5,2),(2,2),(2,2)],9,4,4,11,2,[(2,1),(3,1),(6,2)]⟩ .leaf .leaf) .leaf)) (.node 7052 ⟨2,[(2,1),(3,2),(2,2)],7,4,4,9,1,[(3,1),(2,1),(4,2)]⟩ (.node 7037 ⟨2,[(2,1),(3,1),(2,2)],7,4,4,8,1,[(3,1),(2,2),(3,2)]⟩ (.node 7007 ⟨2,[(2,1),(2,2),(2,2)],6,4,4,8,1,[(3,2),(2,1),(3,2)]⟩ .leaf .leaf) .leaf) (.node 7097 ⟨2,[(2,1),(4,2),(2,2)],8,4,4,10,1,[(3,1),(3,1),(4,2)]⟩ (.node 7082 ⟨2,[(2,1),(4,1),(2,2)],8,4,4,9,1,[(3,1),(3,2),(3,2)]⟩ .leaf .leaf) .leaf)))) (.node 7307 ⟨2,[(2,2),(4,1),(2,2)],8,4,4,9,1,[(4,2),(2,2),(3,2)]⟩ (.node 7235 ⟨2,[(2,2),(2,2),(3,2)],7,4,3,9,1,[(6,1),(3,2)]⟩ (.node 7223 ⟨2,[(2,2),(2,1),(4,2)],8,4,4,10,1,[(5,1),(3,1),(2,2)]⟩ (.node 7217 ⟨2,[(2,2),(2,1),(2,2)],6,4,3,7,1,[(5,2),(2,2)]⟩ (.node 7142 ⟨2,[(2,1),(5,2),(2,2)],9,4,4,11,1,[(3,1),(4,1),(4,2)]⟩ .leaf .leaf) (.node 7220 ⟨2,[(2,2),(2,1),(3,2)],7,4,4,9,1,[(5,1),(2,1),(2,2)]⟩ .leaf .leaf)) (.node 7232 ⟨2,[(2,2),(2,2),(2,2)],6,4,2,8,1,[(6,2)]⟩ (.node 7226 ⟨2,[(2,2),(2,1),(5,2)],9,4,4,11,1,[(5,1),(4,1),(2,2)]⟩ .leaf .leaf) .leaf)) (.node 7262 ⟨2,[(2,2),(3,1),(2,2)],7,4,4,8,1,[(4,1),(2,2),(2,2)]⟩ (.node 7241 ⟨2,[(2,2),(2,2),(5,2)],9,4,4,11,1,[(6,2),(3,1),(2,2)]⟩ (.node 7238 ⟨2,[(2,2),(2,2),(4,2)],8,4,4,10,1,[(6,2),(2,1),(2,2)]⟩ .leaf .leaf) .leaf) (.node 7280 ⟨2,[(2,2),(3,2),(3,2)],8,4,4,10,1,[(4,1),(3,1),(3,2)]⟩ (.node 7277 ⟨2,[(2,2),(3,2),(2,2)],7,4,3,9,1,[(4,1),(5,2)]⟩ .leaf .leaf) .leaf))) (.node 7910 ⟨2,[(3,2),(2,2),(3,2)],8,4,4,10,1,[(2,1),(5,1),(3,2)]⟩ (.node 7667 ⟨2,[(3,1),(2,1),(2,2)],7,4,4,8,1,[(2,1),(2,2),(4,2)]⟩ (.node 7352 ⟨2,[(2,2),(5,1),(2,2)],9,4,4,10,1,[(4,2),(3,2),(3,2)]⟩ (.node 7322 ⟨2,[(2,2),(4,2),(2,2)],8,4,4,10,1,[(4,2),(2,1),(4,2)]⟩ .leaf .leaf) (.node 7367 ⟨2,[(2,2),(5,2),(2,2)],9,4,4,11,1,[(4,2),(3,1),(4,2)]⟩ .leaf .leaf)) (.node 7907 ⟨2,[(3,2),(2,2),(2,2)],7,4,3,9,1,[(2,1),(6,2)]⟩ (.node 7892 ⟨2,[(3,2),(2,1),(2,2)],7,4,4,8,1,[(2,1),(4,2),(2,2)]⟩ .leaf .leaf) .leaf)) (.node 8582 ⟨2,[(4,2),(2,2),(2,2)],8,4,4,10,1,[(2,2),(2,1),(6,2)]⟩ (.node 8342 ⟨2,[(4,1),(2,1),(2,2)],8,4,4,9,1,[(2,2),(2,2),(5,2)]⟩ (.node 7952 ⟨2,[(3,2),(3,2),(2,2)],8,4,4,10,1,[(2,1),(3,1),(5,2)]⟩ .leaf .leaf) .leaf) (.node 9257 ⟨2,[(5,2),(2,2),(2,2)],9,4,4,11,1,[(2,2),(3,1),(6,2)]⟩ (.node 9017 ⟨2,[(5,1),(2,1),(2,2)],9,4,4,10,1,[(2,2),(3,2),(5,2)]⟩ .leaf .leaf) .leaf))))))

-- wnaf3: w=3 C=8 W=3 | nz=465 ed=637 max=19
private def wnaf3Tree : RankBst := (.node 2073 2 (.node 1179 11 (.node 973 4 (.node 108 7 (.node 69 12 (.node 53 13 (.node 43 4 (.node 38 1 (.node 4 1 .leaf .leaf) (.node 39 3 .leaf .leaf)) (.node 48 4 (.node 44 3 .leaf .leaf) (.node 49 12 .leaf .leaf))) (.node 63 4 (.node 58 13 (.node 54 12 .leaf .leaf) (.node 59 2 .leaf .leaf)) (.node 68 4 (.node 64 3 .leaf .leaf) .leaf))) (.node 89 2 (.node 79 2 (.node 74 12 (.node 73 13 .leaf .leaf) (.node 78 13 .leaf .leaf)) (.node 84 2 (.node 83 3 .leaf .leaf) (.node 88 3 .leaf .leaf))) (.node 99 6 (.node 94 6 (.node 93 5 .leaf .leaf) (.node 98 2 .leaf .leaf)) (.node 104 17 (.node 103 7 .leaf .leaf) .leaf)))) (.node 933 5 (.node 128 5 (.node 118 18 (.node 113 18 (.node 109 17 .leaf .leaf) (.node 114 8 .leaf .leaf)) (.node 123 3 (.node 119 2 .leaf .leaf) (.node 124 15 .leaf .leaf))) (.node 138 7 (.node 133 2 (.node 129 6 .leaf .leaf) (.node 134 6 .leaf .leaf)) (.node 148 18 (.node 143 7 .leaf .leaf) .leaf))) (.node 949 1 (.node 943 9 (.node 938 6 (.node 934 14 .leaf .leaf) (.node 939 8 .leaf .leaf)) (.node 948 8 (.node 944 13 .leaf .leaf) .leaf)) (.node 964 3 (.node 958 1 (.node 953 14 .leaf .leaf) (.node 963 1 .leaf .leaf)) (.node 969 3 (.node 968 4 .leaf .leaf) .leaf))))) (.node 1048 18 (.node 1009 8 (.node 993 2 (.node 983 13 (.node 978 13 (.node 974 12 .leaf .leaf) (.node 979 12 .leaf .leaf)) (.node 988 3 (.node 984 2 .leaf .leaf) (.node 989 2 .leaf .leaf))) (.node 1003 7 (.node 998 7 (.node 994 6 .leaf .leaf) (.node 999 17 .leaf .leaf)) (.node 1008 18 (.node 1004 17 .leaf .leaf) .leaf))) (.node 1029 6 (.node 1019 2 (.node 1014 2 (.node 1013 18 .leaf .leaf) (.node 1018 9 .leaf .leaf)) (.node 1028 5 (.node 1024 1 .leaf .leaf) .leaf)) (.node 1039 17 (.node 1034 6 (.node 1033 2 .leaf .leaf) (.node 1038 7 .leaf .leaf)) (.node 1044 17 (.node 1043 7 .leaf .leaf) .leaf)))) (.node 1123 14 (.node 1098 8 (.node 1088 6 (.node 1083 5 (.node 1049 8 .leaf .leaf) (.node 1084 14 .leaf .leaf)) (.node 1093 9 (.node 1089 8 .leaf .leaf) (.node 1094 13 .leaf .leaf))) (.node 1114 7 (.node 1108 1 (.node 1103 14 .leaf .leaf) (.node 1113 15 .leaf .leaf)) (.node 1119 13 (.node 1118 9 .leaf .leaf) .leaf))) (.node 1153 7 (.node 1143 2 (.node 1133 1 (.node 1128 2 .leaf .leaf) (.node 1138 1 .leaf .leaf)) (.node 1148 7 (.node 1144 6 .leaf .leaf) .leaf)) (.node 1173 8 (.node 1163 18 (.node 1158 18 .leaf .leaf) (.node 1168 9 .leaf .leaf)) (.node 1178 2 (.node 1174 10 .leaf .leaf) .leaf)))))) (.node 1613 1 (.node 1343 1 (.node 1283 1 (.node 1239 1 (.node 1198 1 (.node 1188 4 (.node 1183 12 .leaf .leaf) (.node 1193 1 .leaf .leaf)) (.node 1234 3 (.node 1233 10 .leaf .leaf) (.node 1238 5 .leaf .leaf))) (.node 1269 1 (.node 1264 7 (.node 1263 15 .leaf .leaf) (.node 1268 9 .leaf .leaf)) (.node 1278 1 (.node 1273 14 .leaf .leaf) .leaf))) (.node 1318 1 (.node 1303 1 (.node 1293 11 (.node 1288 1 .leaf .leaf) (.node 1298 12 .leaf .leaf)) (.node 1313 1 (.node 1308 1 .leaf .leaf) .leaf)) (.node 1329 1 (.node 1324 10 (.node 1323 8 .leaf .leaf) (.node 1328 1 .leaf .leaf)) (.node 1338 1 (.node 1333 1 .leaf .leaf) .leaf)))) (.node 1468 1 (.node 1433 1 (.node 1413 4 (.node 1383 10 (.node 1348 1 .leaf .leaf) (.node 1384 2 .leaf .leaf)) (.node 1423 1 (.node 1418 2 .leaf .leaf) (.node 1428 1 .leaf .leaf))) (.node 1453 1 (.node 1443 11 (.node 1438 1 .leaf .leaf) (.node 1448 2 .leaf .leaf)) (.node 1463 1 (.node 1458 1 .leaf .leaf) .leaf))) (.node 1578 1 (.node 1563 3 (.node 1533 3 (.node 1473 2 .leaf .leaf) (.node 1534 2 .leaf .leaf)) (.node 1573 1 (.node 1568 1 .leaf .leaf) .leaf)) (.node 1598 1 (.node 1588 1 (.node 1583 1 .leaf .leaf) (.node 1593 1 .leaf .leaf)) (.node 1608 1 (.node 1603 1 .leaf .leaf) .leaf))))) (.node 1888 1 (.node 1763 1 (.node 1728 1 (.node 1684 2 (.node 1623 2 (.node 1618 1 .leaf .leaf) (.node 1683 2 .leaf .leaf)) (.node 1718 1 (.node 1713 3 .leaf .leaf) (.node 1723 1 .leaf .leaf))) (.node 1748 1 (.node 1738 1 (.node 1733 1 .leaf .leaf) (.node 1743 1 .leaf .leaf)) (.node 1758 1 (.node 1753 1 .leaf .leaf) .leaf))) (.node 1863 15 (.node 1834 3 (.node 1773 2 (.node 1768 1 .leaf .leaf) (.node 1833 10 .leaf .leaf)) (.node 1839 1 (.node 1838 5 .leaf .leaf) .leaf)) (.node 1873 14 (.node 1868 9 (.node 1864 7 .leaf .leaf) (.node 1869 1 .leaf .leaf)) (.node 1883 1 (.node 1878 1 .leaf .leaf) .leaf)))) (.node 1983 10 (.node 1924 10 (.node 1908 1 (.node 1898 12 (.node 1893 11 .leaf .leaf) (.node 1903 1 .leaf .leaf)) (.node 1918 1 (.node 1913 1 .leaf .leaf) (.node 1923 8 .leaf .leaf))) (.node 1938 1 (.node 1929 1 (.node 1928 1 .leaf .leaf) (.node 1933 1 .leaf .leaf)) (.node 1948 1 (.node 1943 1 .leaf .leaf) .leaf))) (.node 2038 1 (.node 2023 1 (.node 2013 4 (.node 1984 2 .leaf .leaf) (.node 2018 2 .leaf .leaf)) (.node 2033 1 (.node 2028 1 .leaf .leaf) .leaf)) (.node 2058 1 (.node 2048 2 (.node 2043 11 .leaf .leaf) (.node 2053 1 .leaf .leaf)) (.node 2068 1 (.node 2063 1 .leaf .leaf) .leaf))))))) (.node 2978 10 (.node 2668 1 (.node 2373 2 (.node 2223 2 (.node 2188 1 (.node 2168 1 (.node 2134 2 (.node 2133 3 .leaf .leaf) (.node 2163 3 .leaf .leaf)) (.node 2178 1 (.node 2173 1 .leaf .leaf) (.node 2183 1 .leaf .leaf))) (.node 2208 1 (.node 2198 1 (.node 2193 1 .leaf .leaf) (.node 2203 1 .leaf .leaf)) (.node 2218 1 (.node 2213 1 .leaf .leaf) .leaf))) (.node 2338 1 (.node 2318 1 (.node 2284 2 (.node 2283 2 .leaf .leaf) (.node 2313 3 .leaf .leaf)) (.node 2328 1 (.node 2323 1 .leaf .leaf) (.node 2333 1 .leaf .leaf))) (.node 2358 1 (.node 2348 1 (.node 2343 1 .leaf .leaf) (.node 2353 1 .leaf .leaf)) (.node 2368 1 (.node 2363 1 .leaf .leaf) .leaf)))) (.node 2523 2 (.node 2488 1 (.node 2468 1 (.node 2434 2 (.node 2433 2 .leaf .leaf) (.node 2463 3 .leaf .leaf)) (.node 2478 1 (.node 2473 1 .leaf .leaf) (.node 2483 1 .leaf .leaf))) (.node 2508 1 (.node 2498 1 (.node 2493 1 .leaf .leaf) (.node 2503 1 .leaf .leaf)) (.node 2518 1 (.node 2513 1 .leaf .leaf) .leaf))) (.node 2633 1 (.node 2618 1 (.node 2584 2 (.node 2583 2 .leaf .leaf) (.node 2613 3 .leaf .leaf)) (.node 2628 1 (.node 2623 1 .leaf .leaf) .leaf)) (.node 2653 1 (.node 2643 1 (.node 2638 1 .leaf .leaf) (.node 2648 1 .leaf .leaf)) (.node 2663 1 (.node 2658 1 .leaf .leaf) .leaf))))) (.node 2829 11 (.node 2773 14 (.node 2748 1 (.node 2738 11 (.node 2733 14 (.node 2673 2 .leaf .leaf) (.node 2734 4 .leaf .leaf)) (.node 2743 3 (.node 2739 3 .leaf .leaf) (.node 2744 1 .leaf .leaf))) (.node 2764 13 (.node 2758 1 (.node 2753 1 .leaf .leaf) (.node 2763 9 .leaf .leaf)) (.node 2769 1 (.node 2768 8 .leaf .leaf) .leaf))) (.node 2803 1 (.node 2793 16 (.node 2783 1 (.node 2778 1 .leaf .leaf) (.node 2788 1 .leaf .leaf)) (.node 2798 6 (.node 2794 2 .leaf .leaf) .leaf)) (.node 2823 8 (.node 2813 1 (.node 2808 1 .leaf .leaf) (.node 2818 1 .leaf .leaf)) (.node 2828 10 (.node 2824 6 .leaf .leaf) .leaf)))) (.node 2914 3 (.node 2889 13 (.node 2848 1 (.node 2838 3 (.node 2833 12 .leaf .leaf) (.node 2843 1 .leaf .leaf)) (.node 2884 14 (.node 2883 5 .leaf .leaf) (.node 2888 11 .leaf .leaf))) (.node 2903 2 (.node 2894 2 (.node 2893 9 .leaf .leaf) (.node 2898 8 .leaf .leaf)) (.node 2913 1 (.node 2908 1 .leaf .leaf) .leaf))) (.node 2944 3 (.node 2933 13 (.node 2923 4 (.node 2918 4 .leaf .leaf) (.node 2928 13 .leaf .leaf)) (.node 2943 16 (.node 2938 3 .leaf .leaf) .leaf)) (.node 2963 1 (.node 2953 7 (.node 2948 7 .leaf .leaf) (.node 2958 1 .leaf .leaf)) (.node 2973 8 (.node 2968 1 .leaf .leaf) .leaf)))))) (.node 3563 1 (.node 3268 1 (.node 3123 2 (.node 3088 1 (.node 3068 4 (.node 3034 2 (.node 3033 9 .leaf .leaf) (.node 3063 5 .leaf .leaf)) (.node 3078 1 (.node 3073 2 .leaf .leaf) (.node 3083 1 .leaf .leaf))) (.node 3108 1 (.node 3098 12 (.node 3093 7 .leaf .leaf) (.node 3103 1 .leaf .leaf)) (.node 3118 1 (.node 3113 1 .leaf .leaf) .leaf))) (.node 3233 1 (.node 3218 14 (.node 3184 14 (.node 3183 5 .leaf .leaf) (.node 3213 15 .leaf .leaf)) (.node 3228 1 (.node 3223 3 .leaf .leaf) .leaf)) (.node 3253 1 (.node 3243 1 (.node 3238 1 .leaf .leaf) (.node 3248 1 .leaf .leaf)) (.node 3263 1 (.node 3258 1 .leaf .leaf) .leaf)))) (.node 3418 1 (.node 3383 1 (.node 3363 3 (.node 3333 5 (.node 3273 8 .leaf .leaf) (.node 3334 2 .leaf .leaf)) (.node 3373 1 (.node 3368 1 .leaf .leaf) (.node 3378 1 .leaf .leaf))) (.node 3403 1 (.node 3393 1 (.node 3388 1 .leaf .leaf) (.node 3398 1 .leaf .leaf)) (.node 3413 1 (.node 3408 1 .leaf .leaf) .leaf))) (.node 3528 1 (.node 3513 15 (.node 3483 15 (.node 3423 2 .leaf .leaf) (.node 3484 2 .leaf .leaf)) (.node 3523 1 (.node 3518 1 .leaf .leaf) .leaf)) (.node 3548 1 (.node 3538 1 (.node 3533 1 .leaf .leaf) (.node 3543 1 .leaf .leaf)) (.node 3558 1 (.node 3553 1 .leaf .leaf) .leaf))))) (.node 3784 14 (.node 3673 2 (.node 3644 1 (.node 3634 19 (.node 3573 2 (.node 3568 1 .leaf .leaf) (.node 3633 8 .leaf .leaf)) (.node 3639 13 (.node 3638 10 .leaf .leaf) (.node 3643 3 .leaf .leaf))) (.node 3663 9 (.node 3653 1 (.node 3648 1 .leaf .leaf) (.node 3658 1 .leaf .leaf)) (.node 3668 14 (.node 3664 13 .leaf .leaf) .leaf))) (.node 3703 4 (.node 3693 2 (.node 3683 1 (.node 3678 1 .leaf .leaf) (.node 3688 1 .leaf .leaf)) (.node 3698 12 (.node 3694 11 .leaf .leaf) .leaf)) (.node 3723 7 (.node 3713 1 (.node 3708 1 .leaf .leaf) (.node 3718 1 .leaf .leaf)) (.node 3783 14 (.node 3728 4 .leaf .leaf) .leaf)))) (.node 3843 16 (.node 3813 9 (.node 3794 1 (.node 3789 3 (.node 3788 11 .leaf .leaf) (.node 3793 3 .leaf .leaf)) (.node 3803 1 (.node 3798 1 .leaf .leaf) (.node 3808 1 .leaf .leaf))) (.node 3828 1 (.node 3818 8 (.node 3814 13 .leaf .leaf) (.node 3823 14 .leaf .leaf)) (.node 3838 1 (.node 3833 1 .leaf .leaf) .leaf))) (.node 3873 8 (.node 3858 1 (.node 3848 6 (.node 3844 2 .leaf .leaf) (.node 3853 1 .leaf .leaf)) (.node 3868 1 (.node 3863 1 .leaf .leaf) .leaf)) (.node 4023 8 (.node 3933 5 (.node 3878 10 .leaf .leaf) (.node 3934 14 .leaf .leaf)) (.node 4084 2 (.node 4083 9 .leaf .leaf) .leaf))))))))
private def wnaf3UpReg : WUpBst := (.node 82 ⟨2,[(7,2)],7,2,2,7,1,[(7,1)]⟩ (.node 62 ⟨2,[(3,2)],3,2,2,3,1,[(3,1)]⟩ (.node 4 ⟨4,[],0,1,2,3,3,[(3,3)]⟩ (.node 2 ⟨2,[],0,1,1,0,1,[]⟩ (.node 1 ⟨1,[],0,1,2,3,2,[(3,2)]⟩ .leaf .leaf) (.node 3 ⟨3,[],0,1,1,0,4,[]⟩ .leaf .leaf)) (.node 33 ⟨1,[(3,3)],3,2,2,4,2,[(4,3)]⟩ (.node 32 ⟨1,[(3,2)],3,2,2,5,2,[(5,2)]⟩ .leaf .leaf) (.node 34 ⟨1,[(3,4)],3,2,2,6,2,[(6,3)]⟩ .leaf .leaf))) (.node 72 ⟨2,[(5,2)],5,2,2,5,1,[(5,1)]⟩ (.node 67 ⟨2,[(4,2)],4,2,2,4,1,[(4,1)]⟩ (.node 63 ⟨2,[(3,3)],3,2,2,3,1,[(3,4)]⟩ .leaf .leaf) (.node 68 ⟨2,[(4,3)],4,2,2,4,1,[(4,4)]⟩ .leaf .leaf)) (.node 77 ⟨2,[(6,2)],6,2,2,6,1,[(6,1)]⟩ (.node 73 ⟨2,[(5,3)],5,2,2,5,1,[(5,4)]⟩ .leaf .leaf) (.node 78 ⟨2,[(6,3)],6,2,2,6,1,[(6,4)]⟩ .leaf .leaf)))) (.node 107 ⟨3,[(6,2)],6,2,2,6,4,[(6,1)]⟩ (.node 97 ⟨3,[(4,2)],4,2,2,4,4,[(4,1)]⟩ (.node 92 ⟨3,[(3,2)],3,2,2,3,4,[(3,1)]⟩ (.node 83 ⟨2,[(7,3)],7,2,2,7,1,[(7,4)]⟩ .leaf .leaf) (.node 93 ⟨3,[(3,3)],3,2,2,3,4,[(3,4)]⟩ .leaf .leaf)) (.node 102 ⟨3,[(5,2)],5,2,2,5,4,[(5,1)]⟩ (.node 98 ⟨3,[(4,3)],4,2,2,4,4,[(4,4)]⟩ .leaf .leaf) (.node 103 ⟨3,[(5,3)],5,2,2,5,4,[(5,4)]⟩ .leaf .leaf))) (.node 121 ⟨4,[(3,1)],3,2,2,6,3,[(6,2)]⟩ (.node 112 ⟨3,[(7,2)],7,2,2,7,4,[(7,1)]⟩ (.node 108 ⟨3,[(6,3)],6,2,2,6,4,[(6,4)]⟩ .leaf .leaf) (.node 113 ⟨3,[(7,3)],7,2,2,7,4,[(7,4)]⟩ .leaf .leaf)) (.node 123 ⟨4,[(3,3)],3,2,2,5,3,[(5,3)]⟩ (.node 122 ⟨4,[(3,2)],3,2,2,4,3,[(4,2)]⟩ .leaf .leaf) .leaf))))
private def wnaf3UpTop : WUpBst := (.node 78 ⟨2,[(6,3)],6,2,2,6,1,[(6,4)]⟩ (.node 34 ⟨1,[(3,4)],3,2,2,6,2,[(6,3)]⟩ (.node 4 ⟨4,[],0,1,2,3,3,[(3,3)]⟩ (.node 3 ⟨3,[],0,1,1,0,4,[]⟩ .leaf .leaf) (.node 33 ⟨1,[(3,3)],3,2,2,4,2,[(4,3)]⟩ .leaf .leaf)) (.node 68 ⟨2,[(4,3)],4,2,2,4,1,[(4,4)]⟩ (.node 63 ⟨2,[(3,3)],3,2,2,3,1,[(3,4)]⟩ .leaf .leaf) (.node 73 ⟨2,[(5,3)],5,2,2,5,1,[(5,4)]⟩ .leaf .leaf))) (.node 103 ⟨3,[(5,3)],5,2,2,5,4,[(5,4)]⟩ (.node 93 ⟨3,[(3,3)],3,2,2,3,4,[(3,4)]⟩ (.node 83 ⟨2,[(7,3)],7,2,2,7,1,[(7,4)]⟩ .leaf .leaf) (.node 98 ⟨3,[(4,3)],4,2,2,4,4,[(4,4)]⟩ .leaf .leaf)) (.node 113 ⟨3,[(7,3)],7,2,2,7,4,[(7,4)]⟩ (.node 108 ⟨3,[(6,3)],6,2,2,6,4,[(6,4)]⟩ .leaf .leaf) (.node 123 ⟨4,[(3,3)],3,2,2,5,3,[(5,3)]⟩ .leaf .leaf))))

-- wnaf4: w=4 C=10 W=2 | nz=95 ed=109 max=11
private def wnaf4Tree : RankBst := (.node 284 1 (.node 176 1 (.node 95 1 (.node 71 2 (.node 68 5 (.node 8 4 (.node 6 1 .leaf .leaf) .leaf) (.node 70 9 (.node 69 7 .leaf .leaf) .leaf)) (.node 79 1 (.node 78 8 (.node 77 6 .leaf .leaf) .leaf) (.node 86 9 (.node 80 1 .leaf .leaf) .leaf))) (.node 133 2 (.node 122 1 (.node 113 1 (.node 104 1 .leaf .leaf) .leaf) (.node 132 8 (.node 131 3 .leaf .leaf) .leaf)) (.node 149 9 (.node 140 8 (.node 134 3 .leaf .leaf) .leaf) (.node 167 1 (.node 158 1 .leaf .leaf) .leaf)))) (.node 214 1 (.node 203 4 (.node 195 3 (.node 194 1 (.node 185 1 .leaf .leaf) .leaf) (.node 197 8 (.node 196 5 .leaf .leaf) .leaf)) (.node 206 8 (.node 205 10 (.node 204 3 .leaf .leaf) .leaf) (.node 213 5 (.node 212 4 .leaf .leaf) .leaf))) (.node 257 4 (.node 230 1 (.node 221 6 (.node 215 3 .leaf .leaf) .leaf) (.node 248 1 (.node 239 1 .leaf .leaf) .leaf)) (.node 260 3 (.node 259 1 (.node 258 5 .leaf .leaf) .leaf) (.node 275 1 (.node 266 6 .leaf .leaf) .leaf))))) (.node 437 1 (.node 347 11 (.node 322 5 (.node 311 1 (.node 302 1 (.node 293 1 .leaf .leaf) .leaf) (.node 321 6 (.node 320 2 .leaf .leaf) .leaf)) (.node 330 10 (.node 329 7 (.node 323 1 .leaf .leaf) .leaf) (.node 338 7 (.node 331 2 .leaf .leaf) .leaf))) (.node 385 7 (.node 374 1 (.node 365 1 (.node 356 1 .leaf .leaf) .leaf) (.node 384 6 (.node 383 5 .leaf .leaf) .leaf)) (.node 410 7 (.node 401 7 (.node 392 2 .leaf .leaf) .leaf) (.node 428 1 (.node 419 11 .leaf .leaf) .leaf)))) (.node 474 10 (.node 458 9 (.node 455 5 (.node 449 4 (.node 447 1 .leaf .leaf) .leaf) (.node 457 7 (.node 456 6 .leaf .leaf) .leaf)) (.node 466 5 (.node 465 6 (.node 464 2 .leaf .leaf) .leaf) (.node 473 7 (.node 467 1 .leaf .leaf) .leaf))) (.node 510 8 (.node 491 11 (.node 482 7 (.node 475 2 .leaf .leaf) .leaf) (.node 509 3 (.node 500 1 .leaf .leaf) .leaf)) (.node 519 1 (.node 518 10 (.node 511 8 .leaf .leaf) .leaf) (.node 527 4 (.node 520 2 .leaf .leaf) .leaf))))))

-- wnaf5: w=5 C=12 W=2 | nz=480 ed=564 max=22
private def wnaf5Tree : RankBst := (.node 1148 2 (.node 639 1 (.node 434 1 (.node 230 13 (.node 163 8 (.node 146 5 (.node 14 3 (.node 12 4 (.node 10 1 .leaf .leaf) (.node 13 5 .leaf .leaf)) (.node 16 4 (.node 15 1 .leaf .leaf) (.node 145 2 .leaf .leaf))) (.node 150 14 (.node 148 11 (.node 147 16 .leaf .leaf) (.node 149 7 .leaf .leaf)) (.node 152 9 (.node 151 3 .leaf .leaf) (.node 162 6 .leaf .leaf)))) (.node 181 5 (.node 167 19 (.node 165 6 (.node 164 10 .leaf .leaf) (.node 166 12 .leaf .leaf)) (.node 179 1 (.node 169 9 .leaf .leaf) (.node 180 3 .leaf .leaf))) (.node 213 4 (.node 197 3 (.node 196 4 .leaf .leaf) (.node 198 10 .leaf .leaf)) (.node 215 10 (.node 214 12 .leaf .leaf) .leaf)))) (.node 288 3 (.node 266 1 (.node 248 4 (.node 232 2 (.node 231 12 .leaf .leaf) (.node 247 13 .leaf .leaf)) (.node 264 5 (.node 249 2 .leaf .leaf) (.node 265 1 .leaf .leaf))) (.node 284 11 (.node 282 14 (.node 281 5 .leaf .leaf) (.node 283 16 .leaf .leaf)) (.node 286 6 (.node 285 6 .leaf .leaf) .leaf))) (.node 315 9 (.node 301 6 (.node 299 8 (.node 298 6 .leaf .leaf) (.node 300 10 .leaf .leaf)) (.node 303 19 (.node 302 12 .leaf .leaf) (.node 305 1 .leaf .leaf))) (.node 421 2 (.node 419 5 (.node 332 8 .leaf .leaf) (.node 420 1 .leaf .leaf)) (.node 424 4 (.node 423 6 .leaf .leaf) .leaf))))) (.node 492 1 (.node 458 9 (.node 451 4 (.node 438 2 (.node 436 5 (.node 435 3 .leaf .leaf) (.node 437 15 .leaf .leaf)) (.node 440 6 (.node 439 8 .leaf .leaf) (.node 441 9 .leaf .leaf))) (.node 455 11 (.node 453 10 (.node 452 3 .leaf .leaf) (.node 454 15 .leaf .leaf)) (.node 457 5 (.node 456 8 .leaf .leaf) .leaf))) (.node 475 1 (.node 471 8 (.node 469 12 (.node 468 4 .leaf .leaf) (.node 470 10 .leaf .leaf)) (.node 473 2 (.node 472 11 .leaf .leaf) (.node 474 5 .leaf .leaf))) (.node 488 3 (.node 486 12 (.node 485 13 .leaf .leaf) (.node 487 2 .leaf .leaf)) (.node 490 1 (.node 489 3 .leaf .leaf) .leaf)))) (.node 558 19 (.node 537 1 (.node 519 5 (.node 503 4 (.node 502 13 .leaf .leaf) (.node 504 2 .leaf .leaf)) (.node 521 1 (.node 520 1 .leaf .leaf) (.node 536 2 .leaf .leaf))) (.node 555 2 (.node 553 3 (.node 538 1 .leaf .leaf) (.node 554 8 .leaf .leaf)) (.node 557 12 (.node 556 10 .leaf .leaf) .leaf))) (.node 604 1 (.node 572 4 (.node 570 15 (.node 560 1 .leaf .leaf) (.node 571 7 .leaf .leaf)) (.node 588 13 (.node 587 9 .leaf .leaf) (.node 589 2 .leaf .leaf))) (.node 622 1 (.node 606 1 (.node 605 1 .leaf .leaf) (.node 621 1 .leaf .leaf)) (.node 638 1 (.node 623 1 .leaf .leaf) .leaf)))))) (.node 910 2 (.node 758 1 (.node 696 1 (.node 689 6 (.node 657 1 (.node 655 1 (.node 640 1 .leaf .leaf) (.node 656 1 .leaf .leaf)) (.node 673 1 (.node 672 1 .leaf .leaf) (.node 674 1 .leaf .leaf))) (.node 693 12 (.node 691 10 (.node 690 8 .leaf .leaf) (.node 692 6 .leaf .leaf)) (.node 695 11 (.node 694 19 .leaf .leaf) .leaf))) (.node 723 8 (.node 709 6 (.node 707 13 (.node 706 9 .leaf .leaf) (.node 708 21 .leaf .leaf)) (.node 711 1 (.node 710 6 .leaf .leaf) (.node 713 1 .leaf .leaf))) (.node 741 1 (.node 725 2 (.node 724 5 .leaf .leaf) (.node 740 14 .leaf .leaf)) (.node 757 8 (.node 742 1 .leaf .leaf) .leaf)))) (.node 829 4 (.node 808 2 (.node 776 1 (.node 774 2 (.node 759 1 .leaf .leaf) (.node 775 1 .leaf .leaf)) (.node 792 1 (.node 791 2 .leaf .leaf) (.node 793 1 .leaf .leaf))) (.node 826 7 (.node 810 1 (.node 809 1 .leaf .leaf) (.node 825 15 .leaf .leaf)) (.node 828 3 (.node 827 4 .leaf .leaf) .leaf))) (.node 861 2 (.node 843 13 (.node 832 1 (.node 830 4 .leaf .leaf) (.node 842 9 .leaf .leaf)) (.node 859 14 (.node 844 2 .leaf .leaf) (.node 860 7 .leaf .leaf))) (.node 893 2 (.node 877 1 (.node 876 6 .leaf .leaf) (.node 878 1 .leaf .leaf)) (.node 895 1 (.node 894 1 .leaf .leaf) .leaf))))) (.node 1000 1 (.node 967 5 (.node 946 1 (.node 928 1 (.node 912 1 (.node 911 1 .leaf .leaf) (.node 927 2 .leaf .leaf)) (.node 944 2 (.node 929 1 .leaf .leaf) (.node 945 1 .leaf .leaf))) (.node 964 15 (.node 962 3 (.node 961 4 .leaf .leaf) (.node 963 10 .leaf .leaf)) (.node 966 8 (.node 965 11 .leaf .leaf) .leaf))) (.node 984 5 (.node 980 10 (.node 978 4 (.node 968 9 .leaf .leaf) (.node 979 12 .leaf .leaf)) (.node 982 11 (.node 981 8 .leaf .leaf) (.node 983 2 .leaf .leaf))) (.node 997 2 (.node 995 13 (.node 985 1 .leaf .leaf) (.node 996 12 .leaf .leaf)) (.node 999 3 (.node 998 3 .leaf .leaf) .leaf)))) (.node 1081 1 (.node 1046 2 (.node 1014 2 (.node 1012 13 (.node 1002 1 .leaf .leaf) (.node 1013 4 .leaf .leaf)) (.node 1030 1 (.node 1029 5 .leaf .leaf) (.node 1031 1 .leaf .leaf))) (.node 1064 1 (.node 1048 1 (.node 1047 1 .leaf .leaf) (.node 1063 2 .leaf .leaf)) (.node 1080 2 (.node 1065 1 .leaf .leaf) .leaf))) (.node 1104 1 (.node 1099 2 (.node 1097 13 (.node 1082 1 .leaf .leaf) (.node 1098 12 .leaf .leaf)) (.node 1101 3 (.node 1100 3 .leaf .leaf) (.node 1102 1 .leaf .leaf))) (.node 1131 5 (.node 1115 4 (.node 1114 13 .leaf .leaf) (.node 1116 2 .leaf .leaf)) (.node 1133 1 (.node 1132 1 .leaf .leaf) .leaf))))))) (.node 1645 1 (.node 1421 8 (.node 1268 8 (.node 1233 7 (.node 1184 1 (.node 1166 1 (.node 1150 1 (.node 1149 1 .leaf .leaf) (.node 1165 2 .leaf .leaf)) (.node 1182 2 (.node 1167 1 .leaf .leaf) (.node 1183 1 .leaf .leaf))) (.node 1216 2 (.node 1200 1 (.node 1199 2 .leaf .leaf) (.node 1201 1 .leaf .leaf)) (.node 1218 1 (.node 1217 1 .leaf .leaf) .leaf))) (.node 1250 7 (.node 1237 7 (.node 1235 9 (.node 1234 17 .leaf .leaf) (.node 1236 7 .leaf .leaf)) (.node 1239 22 (.node 1238 19 .leaf .leaf) (.node 1240 3 .leaf .leaf))) (.node 1254 7 (.node 1252 5 (.node 1251 17 .leaf .leaf) (.node 1253 15 .leaf .leaf)) (.node 1267 18 (.node 1256 6 .leaf .leaf) .leaf)))) (.node 1353 1 (.node 1318 9 (.node 1286 1 (.node 1284 18 (.node 1269 4 .leaf .leaf) (.node 1285 8 .leaf .leaf)) (.node 1302 1 (.node 1301 9 .leaf .leaf) (.node 1303 1 .leaf .leaf))) (.node 1336 1 (.node 1320 1 (.node 1319 1 .leaf .leaf) (.node 1335 2 .leaf .leaf)) (.node 1352 2 (.node 1337 1 .leaf .leaf) .leaf))) (.node 1386 7 (.node 1371 5 (.node 1369 2 (.node 1354 1 .leaf .leaf) (.node 1370 6 .leaf .leaf)) (.node 1373 16 (.node 1372 1 .leaf .leaf) (.node 1375 11 .leaf .leaf))) (.node 1404 17 (.node 1388 9 (.node 1387 17 .leaf .leaf) (.node 1403 7 .leaf .leaf)) (.node 1420 18 (.node 1405 5 .leaf .leaf) .leaf))))) (.node 1539 7 (.node 1506 6 (.node 1471 9 (.node 1439 1 (.node 1437 18 (.node 1422 4 .leaf .leaf) (.node 1438 8 .leaf .leaf)) (.node 1455 1 (.node 1454 9 .leaf .leaf) (.node 1456 1 .leaf .leaf))) (.node 1489 1 (.node 1473 1 (.node 1472 1 .leaf .leaf) (.node 1488 2 .leaf .leaf)) (.node 1505 5 (.node 1490 1 .leaf .leaf) .leaf))) (.node 1523 6 (.node 1510 8 (.node 1508 9 (.node 1507 14 .leaf .leaf) (.node 1509 16 .leaf .leaf)) (.node 1512 8 (.node 1511 11 .leaf .leaf) (.node 1522 2 .leaf .leaf))) (.node 1527 8 (.node 1525 1 (.node 1524 5 .leaf .leaf) (.node 1526 16 .leaf .leaf)) (.node 1529 4 (.node 1528 11 .leaf .leaf) .leaf)))) (.node 1574 8 (.node 1556 7 (.node 1543 7 (.node 1541 9 (.node 1540 17 .leaf .leaf) (.node 1542 7 .leaf .leaf)) (.node 1545 22 (.node 1544 19 .leaf .leaf) (.node 1546 3 .leaf .leaf))) (.node 1560 7 (.node 1558 5 (.node 1557 17 .leaf .leaf) (.node 1559 15 .leaf .leaf)) (.node 1573 18 (.node 1562 6 .leaf .leaf) .leaf))) (.node 1624 9 (.node 1592 1 (.node 1590 18 (.node 1575 4 .leaf .leaf) (.node 1591 8 .leaf .leaf)) (.node 1608 1 (.node 1607 9 .leaf .leaf) (.node 1609 1 .leaf .leaf))) (.node 1642 5 (.node 1626 1 (.node 1625 1 .leaf .leaf) (.node 1641 10 .leaf .leaf)) (.node 1644 5 (.node 1643 7 .leaf .leaf) .leaf)))))) (.node 1919 5 (.node 1784 1 (.node 1727 1 (.node 1692 1 (.node 1660 1 (.node 1658 11 (.node 1647 3 .leaf .leaf) (.node 1659 17 .leaf .leaf)) (.node 1676 2 (.node 1675 12 .leaf .leaf) (.node 1677 1 .leaf .leaf))) (.node 1710 1 (.node 1694 1 (.node 1693 1 .leaf .leaf) (.node 1709 1 .leaf .leaf)) (.node 1726 1 (.node 1711 1 .leaf .leaf) .leaf))) (.node 1777 14 (.node 1745 1 (.node 1743 1 (.node 1728 1 .leaf .leaf) (.node 1744 1 .leaf .leaf)) (.node 1761 1 (.node 1760 1 .leaf .leaf) (.node 1762 1 .leaf .leaf))) (.node 1781 4 (.node 1779 6 (.node 1778 11 .leaf .leaf) (.node 1780 3 .leaf .leaf)) (.node 1783 3 (.node 1782 2 .leaf .leaf) .leaf)))) (.node 1847 1 (.node 1812 2 (.node 1797 20 (.node 1795 3 (.node 1794 16 .leaf .leaf) (.node 1796 2 .leaf .leaf)) (.node 1800 3 (.node 1798 1 .leaf .leaf) (.node 1811 6 .leaf .leaf))) (.node 1830 1 (.node 1828 18 (.node 1813 1 .leaf .leaf) (.node 1829 1 .leaf .leaf)) (.node 1846 1 (.node 1845 3 .leaf .leaf) .leaf))) (.node 1897 1 (.node 1879 2 (.node 1863 1 (.node 1862 2 .leaf .leaf) (.node 1864 1 .leaf .leaf)) (.node 1881 1 (.node 1880 1 .leaf .leaf) (.node 1896 2 .leaf .leaf))) (.node 1915 19 (.node 1913 8 (.node 1898 1 .leaf .leaf) (.node 1914 10 .leaf .leaf)) (.node 1917 16 (.node 1916 20 .leaf .leaf) .leaf))))) (.node 2089 11 (.node 2055 10 (.node 1964 4 (.node 1933 20 (.node 1931 11 (.node 1930 2 .leaf .leaf) (.node 1932 5 .leaf .leaf)) (.node 1936 11 (.node 1934 1 .leaf .leaf) (.node 1947 12 .leaf .leaf))) (.node 2052 9 (.node 2050 15 (.node 2049 3 .leaf .leaf) (.node 2051 8 .leaf .leaf)) (.node 2054 7 (.node 2053 2 .leaf .leaf) .leaf))) (.node 2072 11 (.node 2068 14 (.node 2066 5 (.node 2056 14 .leaf .leaf) (.node 2067 6 .leaf .leaf)) (.node 2070 16 (.node 2069 9 .leaf .leaf) (.node 2071 8 .leaf .leaf))) (.node 2085 5 (.node 2083 2 (.node 2073 8 .leaf .leaf) (.node 2084 6 .leaf .leaf)) (.node 2087 16 (.node 2086 1 .leaf .leaf) .leaf)))) (.node 2170 1 (.node 2135 8 (.node 2117 7 (.node 2101 17 (.node 2100 7 .leaf .leaf) (.node 2102 9 .leaf .leaf)) (.node 2119 5 (.node 2118 17 .leaf .leaf) (.node 2134 18 .leaf .leaf))) (.node 2153 1 (.node 2151 18 (.node 2136 4 .leaf .leaf) (.node 2152 8 .leaf .leaf)) (.node 2169 1 (.node 2168 9 .leaf .leaf) .leaf))) (.node 2203 5 (.node 2188 1 (.node 2186 8 (.node 2185 12 .leaf .leaf) (.node 2187 2 .leaf .leaf)) (.node 2191 2 (.node 2189 1 .leaf .leaf) (.node 2202 10 .leaf .leaf))) (.node 2208 2 (.node 2205 1 (.node 2204 2 .leaf .leaf) (.node 2206 1 .leaf .leaf)) (.node 2236 1 (.node 2219 11 .leaf .leaf) .leaf))))))))

-- wnaf6: w=6 C=14 W=2 | nz=1955 ed=2245 max=56
private def wnaf6Tree : RankBst := (.node 4903 1 (.node 2698 4 (.node 1515 2 (.node 919 13 (.node 482 1 (.node 348 44 (.node 316 7 (.node 26 5 (.node 22 3 (.node 20 4 (.node 18 1 .leaf .leaf) (.node 21 5 .leaf .leaf)) (.node 24 4 (.node 23 1 .leaf .leaf) (.node 25 2 .leaf .leaf))) (.node 31 4 (.node 29 6 (.node 28 3 .leaf .leaf) (.node 30 40 .leaf .leaf)) (.node 314 7 (.node 32 38 .leaf .leaf) (.node 315 34 .leaf .leaf)))) (.node 324 5 (.node 320 18 (.node 318 12 (.node 317 47 .leaf .leaf) (.node 319 20 .leaf .leaf)) (.node 322 26 (.node 321 45 .leaf .leaf) (.node 323 8 .leaf .leaf))) (.node 328 11 (.node 326 8 (.node 325 49 .leaf .leaf) (.node 327 8 .leaf .leaf)) (.node 347 42 (.node 329 9 .leaf .leaf) .leaf)))) (.node 383 3 (.node 356 8 (.node 352 12 (.node 350 52 (.node 349 46 .leaf .leaf) (.node 351 12 .leaf .leaf)) (.node 354 3 (.node 353 47 .leaf .leaf) (.node 355 24 .leaf .leaf))) (.node 362 1 (.node 358 4 (.node 357 2 .leaf .leaf) (.node 360 2 .leaf .leaf)) (.node 381 5 (.node 380 16 .leaf .leaf) (.node 382 4 .leaf .leaf)))) (.node 447 4 (.node 415 2 (.node 413 14 (.node 384 3 .leaf .leaf) (.node 414 4 .leaf .leaf)) (.node 417 3 (.node 416 2 .leaf .leaf) (.node 446 8 .leaf .leaf))) (.node 479 5 (.node 449 1 (.node 448 1 .leaf .leaf) (.node 450 1 .leaf .leaf)) (.node 481 1 (.node 480 2 .leaf .leaf) .leaf))))) (.node 644 6 (.node 582 1 (.node 546 2 (.node 514 1 (.node 512 4 (.node 483 1 .leaf .leaf) (.node 513 2 .leaf .leaf)) (.node 516 1 (.node 515 1 .leaf .leaf) (.node 545 3 .leaf .leaf))) (.node 578 3 (.node 548 1 (.node 547 1 .leaf .leaf) (.node 549 1 .leaf .leaf)) (.node 580 1 (.node 579 2 .leaf .leaf) (.node 581 1 .leaf .leaf)))) (.node 618 9 (.node 614 11 (.node 612 5 (.node 611 2 .leaf .leaf) (.node 613 41 .leaf .leaf)) (.node 616 39 (.node 615 7 .leaf .leaf) (.node 617 3 .leaf .leaf))) (.node 622 13 (.node 620 24 (.node 619 7 .leaf .leaf) (.node 621 15 .leaf .leaf)) (.node 626 33 (.node 624 18 .leaf .leaf) .leaf)))) (.node 678 3 (.node 652 4 (.node 648 12 (.node 646 10 (.node 645 8 .leaf .leaf) (.node 647 6 .leaf .leaf)) (.node 650 11 (.node 649 44 .leaf .leaf) (.node 651 9 .leaf .leaf))) (.node 657 6 (.node 654 15 (.node 653 17 .leaf .leaf) (.node 655 8 .leaf .leaf)) (.node 677 1 (.node 659 4 .leaf .leaf) .leaf))) (.node 912 31 (.node 908 5 (.node 710 4 (.node 679 5 .leaf .leaf) (.node 743 4 .leaf .leaf)) (.node 910 41 (.node 909 39 .leaf .leaf) (.node 911 11 .leaf .leaf))) (.node 916 43 (.node 914 3 (.node 913 15 .leaf .leaf) (.node 915 28 .leaf .leaf)) (.node 918 15 (.node 917 24 .leaf .leaf) .leaf)))))) (.node 1106 55 (.node 984 6 (.node 952 8 (.node 944 6 (.node 923 14 (.node 921 18 (.node 920 18 .leaf .leaf) (.node 922 45 .leaf .leaf)) (.node 942 8 (.node 941 6 .leaf .leaf) (.node 943 10 .leaf .leaf))) (.node 948 9 (.node 946 44 (.node 945 12 .leaf .leaf) (.node 947 11 .leaf .leaf)) (.node 950 17 (.node 949 4 .leaf .leaf) (.node 951 15 .leaf .leaf)))) (.node 977 6 (.node 956 4 (.node 954 6 (.node 953 25 .leaf .leaf) (.node 955 45 .leaf .leaf)) (.node 975 13 (.node 974 9 .leaf .leaf) (.node 976 46 .leaf .leaf))) (.node 981 6 (.node 979 44 (.node 978 17 .leaf .leaf) (.node 980 47 .leaf .leaf)) (.node 983 17 (.node 982 48 .leaf .leaf) .leaf)))) (.node 1016 1 (.node 1009 7 (.node 988 1 (.node 986 42 (.node 985 8 .leaf .leaf) (.node 987 16 .leaf .leaf)) (.node 1007 33 (.node 989 1 .leaf .leaf) (.node 1008 20 .leaf .leaf))) (.node 1013 3 (.node 1011 53 (.node 1010 7 .leaf .leaf) (.node 1012 6 .leaf .leaf)) (.node 1015 3 (.node 1014 4 .leaf .leaf) .leaf))) (.node 1043 3 (.node 1022 1 (.node 1018 2 (.node 1017 1 .leaf .leaf) (.node 1020 1 .leaf .leaf)) (.node 1041 8 (.node 1040 14 .leaf .leaf) (.node 1042 7 .leaf .leaf))) (.node 1075 1 (.node 1073 19 (.node 1044 3 .leaf .leaf) (.node 1074 18 .leaf .leaf)) (.node 1077 1 (.node 1076 1 .leaf .leaf) .leaf))))) (.node 1240 4 (.node 1206 22 (.node 1142 1 (.node 1110 1 (.node 1108 1 (.node 1107 3 .leaf .leaf) (.node 1109 1 .leaf .leaf)) (.node 1140 2 (.node 1139 5 .leaf .leaf) (.node 1141 1 .leaf .leaf))) (.node 1174 1 (.node 1172 3 (.node 1143 1 .leaf .leaf) (.node 1173 2 .leaf .leaf)) (.node 1176 1 (.node 1175 1 .leaf .leaf) (.node 1205 10 .leaf .leaf)))) (.node 1214 3 (.node 1210 20 (.node 1208 8 (.node 1207 17 .leaf .leaf) (.node 1209 12 .leaf .leaf)) (.node 1212 1 (.node 1211 8 .leaf .leaf) (.node 1213 1 .leaf .leaf))) (.node 1220 1 (.node 1216 1 (.node 1215 2 .leaf .leaf) (.node 1218 2 .leaf .leaf)) (.node 1239 15 (.node 1238 30 .leaf .leaf) .leaf)))) (.node 1304 50 (.node 1248 1 (.node 1244 2 (.node 1242 3 (.node 1241 5 .leaf .leaf) (.node 1243 1 .leaf .leaf)) (.node 1246 2 (.node 1245 1 .leaf .leaf) (.node 1247 1 .leaf .leaf))) (.node 1271 45 (.node 1251 1 (.node 1249 1 .leaf .leaf) (.node 1253 1 .leaf .leaf)) (.node 1273 2 (.node 1272 5 .leaf .leaf) .leaf))) (.node 1508 13 (.node 1504 24 (.node 1502 39 (.node 1337 1 .leaf .leaf) (.node 1503 15 .leaf .leaf)) (.node 1506 4 (.node 1505 18 .leaf .leaf) (.node 1507 5 .leaf .leaf))) (.node 1512 2 (.node 1510 4 (.node 1509 3 .leaf .leaf) (.node 1511 3 .leaf .leaf)) (.node 1514 4 (.node 1513 3 .leaf .leaf) .leaf))))))) (.node 2129 40 (.node 1808 41 (.node 1638 1 (.node 1550 1 (.node 1540 2 (.node 1536 13 (.node 1517 3 (.node 1516 3 .leaf .leaf) (.node 1535 11 .leaf .leaf)) (.node 1538 3 (.node 1537 46 .leaf .leaf) (.node 1539 3 .leaf .leaf))) (.node 1544 3 (.node 1542 1 (.node 1541 2 .leaf .leaf) (.node 1543 2 .leaf .leaf)) (.node 1546 1 (.node 1545 1 .leaf .leaf) (.node 1548 2 .leaf .leaf)))) (.node 1603 1 (.node 1571 2 (.node 1569 7 (.node 1568 28 .leaf .leaf) (.node 1570 2 .leaf .leaf)) (.node 1601 14 (.node 1572 3 .leaf .leaf) (.node 1602 4 .leaf .leaf))) (.node 1635 3 (.node 1605 1 (.node 1604 1 .leaf .leaf) (.node 1634 5 .leaf .leaf)) (.node 1637 1 (.node 1636 1 .leaf .leaf) .leaf)))) (.node 1737 1 (.node 1702 1 (.node 1670 1 (.node 1668 2 (.node 1667 2 .leaf .leaf) (.node 1669 1 .leaf .leaf)) (.node 1700 2 (.node 1671 1 .leaf .leaf) (.node 1701 2 .leaf .leaf))) (.node 1734 2 (.node 1704 1 (.node 1703 1 .leaf .leaf) (.node 1733 2 .leaf .leaf)) (.node 1736 1 (.node 1735 1 .leaf .leaf) .leaf))) (.node 1801 41 (.node 1769 1 (.node 1767 2 (.node 1766 2 .leaf .leaf) (.node 1768 1 .leaf .leaf)) (.node 1799 8 (.node 1770 1 .leaf .leaf) (.node 1800 44 .leaf .leaf))) (.node 1805 47 (.node 1803 7 (.node 1802 16 .leaf .leaf) (.node 1804 10 .leaf .leaf)) (.node 1807 19 (.node 1806 28 .leaf .leaf) .leaf))))) (.node 1998 2 (.node 1899 4 (.node 1835 6 (.node 1814 1 (.node 1810 49 (.node 1809 15 .leaf .leaf) (.node 1812 52 .leaf .leaf)) (.node 1833 13 (.node 1832 35 .leaf .leaf) (.node 1834 46 .leaf .leaf))) (.node 1867 4 (.node 1865 45 (.node 1836 9 .leaf .leaf) (.node 1866 13 .leaf .leaf)) (.node 1869 3 (.node 1868 3 .leaf .leaf) (.node 1898 6 .leaf .leaf)))) (.node 1935 1 (.node 1931 5 (.node 1901 1 (.node 1900 1 .leaf .leaf) (.node 1902 1 .leaf .leaf)) (.node 1933 1 (.node 1932 4 .leaf .leaf) (.node 1934 1 .leaf .leaf))) (.node 1967 1 (.node 1965 2 (.node 1964 5 .leaf .leaf) (.node 1966 1 .leaf .leaf)) (.node 1997 3 (.node 1968 1 .leaf .leaf) .leaf)))) (.node 2097 8 (.node 2034 1 (.node 2030 3 (.node 2000 1 (.node 1999 1 .leaf .leaf) (.node 2001 1 .leaf .leaf)) (.node 2032 1 (.node 2031 2 .leaf .leaf) (.node 2033 1 .leaf .leaf))) (.node 2066 1 (.node 2064 2 (.node 2063 3 .leaf .leaf) (.node 2065 1 .leaf .leaf)) (.node 2096 3 (.node 2067 1 .leaf .leaf) .leaf))) (.node 2105 41 (.node 2101 44 (.node 2099 35 (.node 2098 2 .leaf .leaf) (.node 2100 12 .leaf .leaf)) (.node 2103 45 (.node 2102 11 .leaf .leaf) (.node 2104 4 .leaf .leaf))) (.node 2109 16 (.node 2107 13 (.node 2106 5 .leaf .leaf) (.node 2108 25 .leaf .leaf)) (.node 2111 6 (.node 2110 45 .leaf .leaf) .leaf)))))) (.node 2394 27 (.node 2196 18 (.node 2162 9 (.node 2137 14 (.node 2133 19 (.node 2131 29 (.node 2130 32 .leaf .leaf) (.node 2132 16 .leaf .leaf)) (.node 2135 47 (.node 2134 44 .leaf .leaf) (.node 2136 6 .leaf .leaf))) (.node 2141 4 (.node 2139 6 (.node 2138 22 .leaf .leaf) (.node 2140 49 .leaf .leaf)) (.node 2143 3 (.node 2142 52 .leaf .leaf) (.node 2144 3 .leaf .leaf)))) (.node 2170 48 (.node 2166 7 (.node 2164 10 (.node 2163 13 .leaf .leaf) (.node 2165 16 .leaf .leaf)) (.node 2168 11 (.node 2167 20 .leaf .leaf) (.node 2169 6 .leaf .leaf))) (.node 2175 2 (.node 2172 2 (.node 2171 7 .leaf .leaf) (.node 2173 2 .leaf .leaf)) (.node 2195 14 (.node 2177 1 .leaf .leaf) .leaf)))) (.node 2295 2 (.node 2232 2 (.node 2228 21 (.node 2198 7 (.node 2197 7 .leaf .leaf) (.node 2199 17 .leaf .leaf)) (.node 2230 5 (.node 2229 54 .leaf .leaf) (.node 2231 2 .leaf .leaf))) (.node 2264 1 (.node 2262 4 (.node 2261 9 .leaf .leaf) (.node 2263 1 .leaf .leaf)) (.node 2294 19 (.node 2265 1 .leaf .leaf) .leaf))) (.node 2331 1 (.node 2327 4 (.node 2297 1 (.node 2296 1 .leaf .leaf) (.node 2298 1 .leaf .leaf)) (.node 2329 1 (.node 2328 2 .leaf .leaf) (.node 2330 1 .leaf .leaf))) (.node 2363 1 (.node 2361 2 (.node 2360 3 .leaf .leaf) (.node 2362 1 .leaf .leaf)) (.node 2393 37 (.node 2364 1 .leaf .leaf) .leaf))))) (.node 2528 1 (.node 2429 3 (.node 2402 2 (.node 2398 10 (.node 2396 11 (.node 2395 12 .leaf .leaf) (.node 2397 6 .leaf .leaf)) (.node 2400 1 (.node 2399 2 .leaf .leaf) (.node 2401 2 .leaf .leaf))) (.node 2408 1 (.node 2404 1 (.node 2403 1 .leaf .leaf) (.node 2406 2 .leaf .leaf)) (.node 2427 13 (.node 2426 23 .leaf .leaf) (.node 2428 2 .leaf .leaf)))) (.node 2493 1 (.node 2461 2 (.node 2459 16 (.node 2430 3 .leaf .leaf) (.node 2460 4 .leaf .leaf)) (.node 2463 2 (.node 2462 2 .leaf .leaf) (.node 2492 6 .leaf .leaf))) (.node 2525 1 (.node 2495 1 (.node 2494 1 .leaf .leaf) (.node 2496 1 .leaf .leaf)) (.node 2527 1 (.node 2526 1 .leaf .leaf) .leaf)))) (.node 2627 1 (.node 2592 1 (.node 2560 1 (.node 2558 1 (.node 2529 1 .leaf .leaf) (.node 2559 1 .leaf .leaf)) (.node 2562 1 (.node 2561 1 .leaf .leaf) (.node 2591 1 .leaf .leaf))) (.node 2624 1 (.node 2594 1 (.node 2593 1 .leaf .leaf) (.node 2595 1 .leaf .leaf)) (.node 2626 1 (.node 2625 1 .leaf .leaf) .leaf))) (.node 2691 8 (.node 2659 1 (.node 2657 1 (.node 2628 1 .leaf .leaf) (.node 2658 1 .leaf .leaf)) (.node 2661 1 (.node 2660 1 .leaf .leaf) (.node 2690 6 .leaf .leaf))) (.node 2695 44 (.node 2693 6 (.node 2692 10 .leaf .leaf) (.node 2694 12 .leaf .leaf)) (.node 2697 9 (.node 2696 11 .leaf .leaf) .leaf)))))))) (.node 3748 1 (.node 3296 6 (.node 2992 44 (.node 2793 36 (.node 2731 7 (.node 2723 1 (.node 2702 25 (.node 2700 15 (.node 2699 17 .leaf .leaf) (.node 2701 8 .leaf .leaf)) (.node 2704 45 (.node 2703 6 .leaf .leaf) (.node 2705 4 .leaf .leaf))) (.node 2727 2 (.node 2725 5 (.node 2724 3 .leaf .leaf) (.node 2726 40 .leaf .leaf)) (.node 2729 6 (.node 2728 8 .leaf .leaf) (.node 2730 9 .leaf .leaf)))) (.node 2758 10 (.node 2736 35 (.node 2733 39 (.node 2732 2 .leaf .leaf) (.node 2734 32 .leaf .leaf)) (.node 2756 4 (.node 2738 14 .leaf .leaf) (.node 2757 3 .leaf .leaf))) (.node 2790 37 (.node 2760 36 (.node 2759 40 .leaf .leaf) (.node 2789 4 .leaf .leaf)) (.node 2792 23 (.node 2791 10 .leaf .leaf) .leaf)))) (.node 2921 14 (.node 2857 17 (.node 2825 23 (.node 2823 37 (.node 2822 38 .leaf .leaf) (.node 2824 17 .leaf .leaf)) (.node 2855 38 (.node 2826 12 .leaf .leaf) (.node 2856 13 .leaf .leaf))) (.node 2889 13 (.node 2859 12 (.node 2858 3 .leaf .leaf) (.node 2888 14 .leaf .leaf)) (.node 2891 2 (.node 2890 3 .leaf .leaf) (.node 2892 2 .leaf .leaf)))) (.node 2957 1 (.node 2925 1 (.node 2923 1 (.node 2922 3 .leaf .leaf) (.node 2924 1 .leaf .leaf)) (.node 2955 2 (.node 2954 4 .leaf .leaf) (.node 2956 1 .leaf .leaf))) (.node 2989 10 (.node 2987 6 (.node 2958 1 .leaf .leaf) (.node 2988 8 .leaf .leaf)) (.node 2991 12 (.node 2990 6 .leaf .leaf) .leaf))))) (.node 3154 1 (.node 3055 7 (.node 3002 4 (.node 2996 17 (.node 2994 9 (.node 2993 11 .leaf .leaf) (.node 2995 4 .leaf .leaf)) (.node 2998 8 (.node 2997 15 .leaf .leaf) (.node 3000 6 .leaf .leaf))) (.node 3023 6 (.node 3021 13 (.node 3020 9 .leaf .leaf) (.node 3022 46 .leaf .leaf)) (.node 3053 33 (.node 3024 17 .leaf .leaf) (.node 3054 20 .leaf .leaf)))) (.node 3119 19 (.node 3087 8 (.node 3057 53 (.node 3056 7 .leaf .leaf) (.node 3086 14 .leaf .leaf)) (.node 3089 3 (.node 3088 7 .leaf .leaf) (.node 3090 3 .leaf .leaf))) (.node 3123 1 (.node 3121 1 (.node 3120 18 .leaf .leaf) (.node 3122 1 .leaf .leaf)) (.node 3153 3 (.node 3152 55 .leaf .leaf) .leaf)))) (.node 3253 1 (.node 3218 3 (.node 3186 2 (.node 3156 1 (.node 3155 1 .leaf .leaf) (.node 3185 5 .leaf .leaf)) (.node 3188 1 (.node 3187 1 .leaf .leaf) (.node 3189 1 .leaf .leaf))) (.node 3222 1 (.node 3220 1 (.node 3219 2 .leaf .leaf) (.node 3221 1 .leaf .leaf)) (.node 3252 2 (.node 3251 3 .leaf .leaf) .leaf))) (.node 3289 8 (.node 3285 3 (.node 3255 1 (.node 3254 1 .leaf .leaf) (.node 3284 1 .leaf .leaf)) (.node 3287 40 (.node 3286 5 .leaf .leaf) (.node 3288 2 .leaf .leaf))) (.node 3293 2 (.node 3291 9 (.node 3290 6 .leaf .leaf) (.node 3292 7 .leaf .leaf)) (.node 3295 32 (.node 3294 39 .leaf .leaf) .leaf)))))) (.node 3425 1 (.node 3361 13 (.node 3329 42 (.node 3321 36 (.node 3317 4 (.node 3298 9 (.node 3297 35 .leaf .leaf) (.node 3299 14 .leaf .leaf)) (.node 3319 10 (.node 3318 3 .leaf .leaf) (.node 3320 40 .leaf .leaf))) (.node 3325 12 (.node 3323 30 (.node 3322 8 .leaf .leaf) (.node 3324 9 .leaf .leaf)) (.node 3327 22 (.node 3326 2 .leaf .leaf) (.node 3328 32 .leaf .leaf)))) (.node 3354 36 (.node 3350 4 (.node 3331 45 (.node 3330 35 .leaf .leaf) (.node 3332 14 .leaf .leaf)) (.node 3352 10 (.node 3351 37 .leaf .leaf) (.node 3353 23 .leaf .leaf))) (.node 3358 12 (.node 3356 30 (.node 3355 27 .leaf .leaf) (.node 3357 16 .leaf .leaf)) (.node 3360 22 (.node 3359 12 .leaf .leaf) .leaf)))) (.node 3393 2 (.node 3386 23 (.node 3365 6 (.node 3363 11 (.node 3362 42 .leaf .leaf) (.node 3364 45 .leaf .leaf)) (.node 3384 37 (.node 3383 38 .leaf .leaf) (.node 3385 17 .leaf .leaf))) (.node 3390 16 (.node 3388 27 (.node 3387 12 .leaf .leaf) (.node 3389 3 .leaf .leaf)) (.node 3392 12 (.node 3391 3 .leaf .leaf) .leaf))) (.node 3418 17 (.node 3397 1 (.node 3395 3 (.node 3394 2 .leaf .leaf) (.node 3396 11 .leaf .leaf)) (.node 3416 38 (.node 3398 1 .leaf .leaf) (.node 3417 13 .leaf .leaf))) (.node 3422 3 (.node 3420 12 (.node 3419 3 .leaf .leaf) (.node 3421 2 .leaf .leaf)) (.node 3424 2 (.node 3423 2 .leaf .leaf) .leaf))))) (.node 3587 47 (.node 3516 2 (.node 3452 2 (.node 3431 1 (.node 3427 2 (.node 3426 1 .leaf .leaf) (.node 3429 1 .leaf .leaf)) (.node 3450 13 (.node 3449 14 .leaf .leaf) (.node 3451 3 .leaf .leaf))) (.node 3484 1 (.node 3482 14 (.node 3453 2 .leaf .leaf) (.node 3483 3 .leaf .leaf)) (.node 3486 1 (.node 3485 1 .leaf .leaf) (.node 3515 4 .leaf .leaf)))) (.node 3552 1 (.node 3548 3 (.node 3518 1 (.node 3517 1 .leaf .leaf) (.node 3519 1 .leaf .leaf)) (.node 3550 1 (.node 3549 2 .leaf .leaf) (.node 3551 1 .leaf .leaf))) (.node 3584 16 (.node 3582 32 (.node 3581 40 .leaf .leaf) (.node 3583 29 .leaf .leaf)) (.node 3586 44 (.node 3585 19 .leaf .leaf) .leaf)))) (.node 3649 1 (.node 3614 9 (.node 3591 1 (.node 3589 14 (.node 3588 1 .leaf .leaf) (.node 3590 22 .leaf .leaf)) (.node 3594 52 (.node 3592 1 .leaf .leaf) (.node 3596 1 .leaf .leaf))) (.node 3618 7 (.node 3616 10 (.node 3615 13 .leaf .leaf) (.node 3617 16 .leaf .leaf)) (.node 3648 18 (.node 3647 14 .leaf .leaf) .leaf))) (.node 3713 9 (.node 3681 54 (.node 3651 1 (.node 3650 1 .leaf .leaf) (.node 3680 21 .leaf .leaf)) (.node 3683 1 (.node 3682 1 .leaf .leaf) (.node 3684 1 .leaf .leaf))) (.node 3717 1 (.node 3715 1 (.node 3714 4 .leaf .leaf) (.node 3716 1 .leaf .leaf)) (.node 3747 2 (.node 3746 19 .leaf .leaf) .leaf))))))) (.node 4373 3 (.node 4013 1 (.node 3891 16 (.node 3848 1 (.node 3812 3 (.node 3780 2 (.node 3750 1 (.node 3749 1 .leaf .leaf) (.node 3779 4 .leaf .leaf)) (.node 3782 1 (.node 3781 1 .leaf .leaf) (.node 3783 1 .leaf .leaf))) (.node 3816 1 (.node 3814 1 (.node 3813 2 .leaf .leaf) (.node 3815 1 .leaf .leaf)) (.node 3846 2 (.node 3845 3 .leaf .leaf) (.node 3847 1 .leaf .leaf)))) (.node 3884 47 (.node 3880 46 (.node 3878 9 (.node 3849 1 .leaf .leaf) (.node 3879 13 .leaf .leaf)) (.node 3882 17 (.node 3881 6 .leaf .leaf) (.node 3883 44 .leaf .leaf))) (.node 3888 6 (.node 3886 48 (.node 3885 6 .leaf .leaf) (.node 3887 17 .leaf .leaf)) (.node 3890 42 (.node 3889 8 .leaf .leaf) .leaf)))) (.node 3924 1 (.node 3916 6 (.node 3912 20 (.node 3893 1 (.node 3892 1 .leaf .leaf) (.node 3911 33 .leaf .leaf)) (.node 3914 7 (.node 3913 7 .leaf .leaf) (.node 3915 53 .leaf .leaf))) (.node 3920 1 (.node 3918 4 (.node 3917 3 .leaf .leaf) (.node 3919 3 .leaf .leaf)) (.node 3922 2 (.node 3921 1 .leaf .leaf) .leaf))) (.node 3978 18 (.node 3946 7 (.node 3944 14 (.node 3926 1 .leaf .leaf) (.node 3945 8 .leaf .leaf)) (.node 3948 3 (.node 3947 3 .leaf .leaf) (.node 3977 19 .leaf .leaf))) (.node 4010 55 (.node 3980 1 (.node 3979 1 .leaf .leaf) (.node 3981 1 .leaf .leaf)) (.node 4012 1 (.node 4011 3 .leaf .leaf) .leaf))))) (.node 4184 7 (.node 4113 1 (.node 4077 2 (.node 4045 1 (.node 4043 5 (.node 4014 1 .leaf .leaf) (.node 4044 2 .leaf .leaf)) (.node 4047 1 (.node 4046 1 .leaf .leaf) (.node 4076 3 .leaf .leaf))) (.node 4109 3 (.node 4079 1 (.node 4078 1 .leaf .leaf) (.node 4080 1 .leaf .leaf)) (.node 4111 1 (.node 4110 2 .leaf .leaf) (.node 4112 1 .leaf .leaf)))) (.node 4177 10 (.node 4145 1 (.node 4143 2 (.node 4142 3 .leaf .leaf) (.node 4144 1 .leaf .leaf)) (.node 4175 9 (.node 4146 1 .leaf .leaf) (.node 4176 13 .leaf .leaf))) (.node 4181 11 (.node 4179 7 (.node 4178 16 .leaf .leaf) (.node 4180 20 .leaf .leaf)) (.node 4183 48 (.node 4182 6 .leaf .leaf) .leaf)))) (.node 4274 9 (.node 4211 7 (.node 4190 1 (.node 4186 2 (.node 4185 2 .leaf .leaf) (.node 4188 2 .leaf .leaf)) (.node 4209 18 (.node 4208 14 .leaf .leaf) (.node 4210 7 .leaf .leaf))) (.node 4243 5 (.node 4241 21 (.node 4212 17 .leaf .leaf) (.node 4242 54 .leaf .leaf)) (.node 4245 2 (.node 4244 2 .leaf .leaf) .leaf))) (.node 4310 1 (.node 4278 1 (.node 4276 1 (.node 4275 4 .leaf .leaf) (.node 4277 1 .leaf .leaf)) (.node 4308 2 (.node 4307 19 .leaf .leaf) (.node 4309 1 .leaf .leaf))) (.node 4342 1 (.node 4340 4 (.node 4311 1 .leaf .leaf) (.node 4341 2 .leaf .leaf)) (.node 4344 1 (.node 4343 1 .leaf .leaf) .leaf)))))) (.node 4571 14 (.node 4505 38 (.node 4473 37 (.node 4409 1 (.node 4377 1 (.node 4375 1 (.node 4374 2 .leaf .leaf) (.node 4376 1 .leaf .leaf)) (.node 4407 2 (.node 4406 3 .leaf .leaf) (.node 4408 1 .leaf .leaf))) (.node 4441 1 (.node 4439 3 (.node 4410 1 .leaf .leaf) (.node 4440 2 .leaf .leaf)) (.node 4443 1 (.node 4442 1 .leaf .leaf) (.node 4472 4 .leaf .leaf)))) (.node 4481 12 (.node 4477 27 (.node 4475 23 (.node 4474 10 .leaf .leaf) (.node 4476 36 .leaf .leaf)) (.node 4479 16 (.node 4478 30 .leaf .leaf) (.node 4480 12 .leaf .leaf))) (.node 4485 11 (.node 4483 13 (.node 4482 22 .leaf .leaf) (.node 4484 42 .leaf .leaf)) (.node 4487 6 (.node 4486 45 .leaf .leaf) .leaf)))) (.node 4520 1 (.node 4513 3 (.node 4509 12 (.node 4507 17 (.node 4506 37 .leaf .leaf) (.node 4508 23 .leaf .leaf)) (.node 4511 3 (.node 4510 27 .leaf .leaf) (.node 4512 16 .leaf .leaf))) (.node 4517 3 (.node 4515 2 (.node 4514 12 .leaf .leaf) (.node 4516 2 .leaf .leaf)) (.node 4519 1 (.node 4518 11 .leaf .leaf) .leaf))) (.node 4545 2 (.node 4541 3 (.node 4539 13 (.node 4538 38 .leaf .leaf) (.node 4540 17 .leaf .leaf)) (.node 4543 2 (.node 4542 12 .leaf .leaf) (.node 4544 3 .leaf .leaf))) (.node 4549 2 (.node 4547 1 (.node 4546 2 .leaf .leaf) (.node 4548 1 .leaf .leaf)) (.node 4553 1 (.node 4551 1 .leaf .leaf) .leaf))))) (.node 4770 13 (.node 4671 2 (.node 4607 1 (.node 4575 2 (.node 4573 3 (.node 4572 13 .leaf .leaf) (.node 4574 2 .leaf .leaf)) (.node 4605 3 (.node 4604 14 .leaf .leaf) (.node 4606 1 .leaf .leaf))) (.node 4639 1 (.node 4637 4 (.node 4608 1 .leaf .leaf) (.node 4638 2 .leaf .leaf)) (.node 4641 1 (.node 4640 1 .leaf .leaf) (.node 4670 3 .leaf .leaf)))) (.node 4707 1 (.node 4703 3 (.node 4673 1 (.node 4672 1 .leaf .leaf) (.node 4674 1 .leaf .leaf)) (.node 4705 1 (.node 4704 2 .leaf .leaf) (.node 4706 1 .leaf .leaf))) (.node 4739 1 (.node 4737 2 (.node 4736 3 .leaf .leaf) (.node 4738 1 .leaf .leaf)) (.node 4769 38 (.node 4740 1 .leaf .leaf) .leaf)))) (.node 4804 3 (.node 4778 1 (.node 4774 2 (.node 4772 3 (.node 4771 17 .leaf .leaf) (.node 4773 12 .leaf .leaf)) (.node 4776 2 (.node 4775 3 .leaf .leaf) (.node 4777 2 .leaf .leaf))) (.node 4784 1 (.node 4780 2 (.node 4779 1 .leaf .leaf) (.node 4782 1 .leaf .leaf)) (.node 4803 13 (.node 4802 14 .leaf .leaf) .leaf))) (.node 4868 4 (.node 4836 3 (.node 4806 2 (.node 4805 2 .leaf .leaf) (.node 4835 14 .leaf .leaf)) (.node 4838 1 (.node 4837 1 .leaf .leaf) (.node 4839 1 .leaf .leaf))) (.node 4872 1 (.node 4870 1 (.node 4869 2 .leaf .leaf) (.node 4871 1 .leaf .leaf)) (.node 4902 2 (.node 4901 3 .leaf .leaf) .leaf))))))))) (.node 7211 12 (.node 6024 10 (.node 5531 1 (.node 5198 9 (.node 5074 12 (.node 5003 1 (.node 4967 3 (.node 4935 2 (.node 4905 1 (.node 4904 1 .leaf .leaf) (.node 4934 3 .leaf .leaf)) (.node 4937 1 (.node 4936 1 .leaf .leaf) (.node 4938 1 .leaf .leaf))) (.node 4971 1 (.node 4969 1 (.node 4968 2 .leaf .leaf) (.node 4970 1 .leaf .leaf)) (.node 5001 2 (.node 5000 3 .leaf .leaf) (.node 5002 1 .leaf .leaf)))) (.node 5067 42 (.node 5035 1 (.node 5033 3 (.node 5004 1 .leaf .leaf) (.node 5034 2 .leaf .leaf)) (.node 5037 1 (.node 5036 1 .leaf .leaf) (.node 5066 7 .leaf .leaf))) (.node 5071 8 (.node 5069 40 (.node 5068 5 .leaf .leaf) (.node 5070 7 .leaf .leaf)) (.node 5073 14 (.node 5072 6 .leaf .leaf) .leaf)))) (.node 5107 48 (.node 5099 43 (.node 5078 18 (.node 5076 39 (.node 5075 46 .leaf .leaf) (.node 5077 32 .leaf .leaf)) (.node 5080 9 (.node 5079 35 .leaf .leaf) (.node 5081 14 .leaf .leaf))) (.node 5103 53 (.node 5101 15 (.node 5100 8 .leaf .leaf) (.node 5102 21 .leaf .leaf)) (.node 5105 5 (.node 5104 27 .leaf .leaf) (.node 5106 50 .leaf .leaf)))) (.node 5135 40 (.node 5113 1 (.node 5109 6 (.node 5108 12 .leaf .leaf) (.node 5111 9 .leaf .leaf)) (.node 5133 8 (.node 5132 43 .leaf .leaf) (.node 5134 15 .leaf .leaf))) (.node 5167 51 (.node 5165 9 (.node 5136 36 .leaf .leaf) (.node 5166 54 .leaf .leaf)) (.node 5169 1 (.node 5168 7 .leaf .leaf) .leaf))))) (.node 5369 47 (.node 5298 2 (.node 5234 1 (.node 5202 1 (.node 5200 1 (.node 5199 37 .leaf .leaf) (.node 5201 1 .leaf .leaf)) (.node 5232 2 (.node 5231 55 .leaf .leaf) (.node 5233 1 .leaf .leaf))) (.node 5266 1 (.node 5264 38 (.node 5235 1 .leaf .leaf) (.node 5265 2 .leaf .leaf)) (.node 5268 1 (.node 5267 1 .leaf .leaf) (.node 5297 3 .leaf .leaf)))) (.node 5334 1 (.node 5330 3 (.node 5300 1 (.node 5299 1 .leaf .leaf) (.node 5301 1 .leaf .leaf)) (.node 5332 1 (.node 5331 2 .leaf .leaf) (.node 5333 1 .leaf .leaf))) (.node 5366 16 (.node 5364 42 (.node 5363 7 .leaf .leaf) (.node 5365 34 .leaf .leaf)) (.node 5368 44 (.node 5367 7 .leaf .leaf) .leaf)))) (.node 5432 21 (.node 5397 42 (.node 5373 20 (.node 5371 12 (.node 5370 14 .leaf .leaf) (.node 5372 46 .leaf .leaf)) (.node 5377 45 (.node 5375 18 .leaf .leaf) (.node 5396 7 .leaf .leaf))) (.node 5429 43 (.node 5399 40 (.node 5398 5 .leaf .leaf) (.node 5400 7 .leaf .leaf)) (.node 5431 15 (.node 5430 8 .leaf .leaf) .leaf))) (.node 5496 54 (.node 5464 15 (.node 5462 43 (.node 5433 53 .leaf .leaf) (.node 5463 8 .leaf .leaf)) (.node 5466 36 (.node 5465 40 .leaf .leaf) (.node 5495 9 .leaf .leaf))) (.node 5528 9 (.node 5498 7 (.node 5497 51 .leaf .leaf) (.node 5499 1 .leaf .leaf)) (.node 5530 1 (.node 5529 37 .leaf .leaf) .leaf)))))) (.node 5738 18 (.node 5674 9 (.node 5631 1 (.node 5595 2 (.node 5563 1 (.node 5561 55 (.node 5532 1 .leaf .leaf) (.node 5562 2 .leaf .leaf)) (.node 5565 1 (.node 5564 1 .leaf .leaf) (.node 5594 38 .leaf .leaf))) (.node 5627 3 (.node 5597 1 (.node 5596 1 .leaf .leaf) (.node 5598 1 .leaf .leaf)) (.node 5629 1 (.node 5628 2 .leaf .leaf) (.node 5630 1 .leaf .leaf)))) (.node 5667 4 (.node 5663 1 (.node 5661 6 (.node 5660 2 .leaf .leaf) (.node 5662 5 .leaf .leaf)) (.node 5665 8 (.node 5664 41 .leaf .leaf) (.node 5666 11 .leaf .leaf))) (.node 5671 3 (.node 5669 10 (.node 5668 7 .leaf .leaf) (.node 5670 39 .leaf .leaf)) (.node 5673 6 (.node 5672 3 .leaf .leaf) .leaf)))) (.node 5706 52 (.node 5699 47 (.node 5695 34 (.node 5693 7 (.node 5675 4 .leaf .leaf) (.node 5694 42 .leaf .leaf)) (.node 5697 7 (.node 5696 16 .leaf .leaf) (.node 5698 44 .leaf .leaf))) (.node 5703 20 (.node 5701 12 (.node 5700 14 .leaf .leaf) (.node 5702 46 .leaf .leaf)) (.node 5705 18 (.node 5704 5 .leaf .leaf) .leaf))) (.node 5731 8 (.node 5727 42 (.node 5708 8 (.node 5707 45 .leaf .leaf) (.node 5726 7 .leaf .leaf)) (.node 5729 40 (.node 5728 5 .leaf .leaf) (.node 5730 7 .leaf .leaf))) (.node 5735 46 (.node 5733 14 (.node 5732 6 .leaf .leaf) (.node 5734 12 .leaf .leaf)) (.node 5737 32 (.node 5736 39 .leaf .leaf) .leaf))))) (.node 5862 1 (.node 5773 1 (.node 5763 53 (.node 5759 43 (.node 5740 9 (.node 5739 35 .leaf .leaf) (.node 5741 14 .leaf .leaf)) (.node 5761 15 (.node 5760 8 .leaf .leaf) (.node 5762 21 .leaf .leaf))) (.node 5767 48 (.node 5765 5 (.node 5764 27 .leaf .leaf) (.node 5766 50 .leaf .leaf)) (.node 5769 6 (.node 5768 12 .leaf .leaf) (.node 5771 9 .leaf .leaf)))) (.node 5827 51 (.node 5795 40 (.node 5793 8 (.node 5792 43 .leaf .leaf) (.node 5794 15 .leaf .leaf)) (.node 5825 9 (.node 5796 36 .leaf .leaf) (.node 5826 54 .leaf .leaf))) (.node 5859 37 (.node 5829 1 (.node 5828 7 .leaf .leaf) (.node 5858 9 .leaf .leaf)) (.node 5861 1 (.node 5860 1 .leaf .leaf) .leaf)))) (.node 5961 7 (.node 5926 1 (.node 5894 1 (.node 5892 2 (.node 5891 55 .leaf .leaf) (.node 5893 1 .leaf .leaf)) (.node 5924 38 (.node 5895 1 .leaf .leaf) (.node 5925 2 .leaf .leaf))) (.node 5958 42 (.node 5928 1 (.node 5927 1 .leaf .leaf) (.node 5957 36 .leaf .leaf)) (.node 5960 11 (.node 5959 7 .leaf .leaf) .leaf))) (.node 5971 1 (.node 5965 1 (.node 5963 5 (.node 5962 20 .leaf .leaf) (.node 5964 50 .leaf .leaf)) (.node 5967 6 (.node 5966 1 .leaf .leaf) (.node 5969 1 .leaf .leaf))) (.node 5993 40 (.node 5991 42 (.node 5990 12 .leaf .leaf) (.node 5992 10 .leaf .leaf)) (.node 6023 26 (.node 5994 1 .leaf .leaf) .leaf))))))) (.node 6651 8 (.node 6299 2 (.node 6223 1 (.node 6124 1 (.node 6060 1 (.node 6056 19 (.node 6026 1 (.node 6025 1 .leaf .leaf) (.node 6027 1 .leaf .leaf)) (.node 6058 1 (.node 6057 2 .leaf .leaf) (.node 6059 1 .leaf .leaf))) (.node 6092 1 (.node 6090 2 (.node 6089 9 .leaf .leaf) (.node 6091 1 .leaf .leaf)) (.node 6122 9 (.node 6093 1 .leaf .leaf) (.node 6123 2 .leaf .leaf)))) (.node 6188 3 (.node 6156 2 (.node 6126 1 (.node 6125 1 .leaf .leaf) (.node 6155 3 .leaf .leaf)) (.node 6158 1 (.node 6157 1 .leaf .leaf) (.node 6159 1 .leaf .leaf))) (.node 6192 1 (.node 6190 1 (.node 6189 2 .leaf .leaf) (.node 6191 1 .leaf .leaf)) (.node 6222 2 (.node 6221 3 .leaf .leaf) .leaf)))) (.node 6266 23 (.node 6259 5 (.node 6255 3 (.node 6225 1 (.node 6224 1 .leaf .leaf) (.node 6254 41 .leaf .leaf)) (.node 6257 45 (.node 6256 15 .leaf .leaf) (.node 6258 17 .leaf .leaf))) (.node 6263 46 (.node 6261 14 (.node 6260 11 .leaf .leaf) (.node 6262 48 .leaf .leaf)) (.node 6265 2 (.node 6264 10 .leaf .leaf) .leaf))) (.node 6291 6 (.node 6287 31 (.node 6268 1 (.node 6267 35 .leaf .leaf) (.node 6269 1 .leaf .leaf)) (.node 6289 51 (.node 6288 18 .leaf .leaf) (.node 6290 21 .leaf .leaf))) (.node 6295 3 (.node 6293 3 (.node 6292 2 .leaf .leaf) (.node 6294 2 .leaf .leaf)) (.node 6297 1 (.node 6296 1 .leaf .leaf) .leaf))))) (.node 6489 1 (.node 6390 1 (.node 6354 2 (.node 6322 51 (.node 6320 43 (.node 6301 1 .leaf .leaf) (.node 6321 8 .leaf .leaf)) (.node 6324 1 (.node 6323 7 .leaf .leaf) (.node 6353 43 .leaf .leaf))) (.node 6386 11 (.node 6356 1 (.node 6355 1 .leaf .leaf) (.node 6357 1 .leaf .leaf)) (.node 6388 1 (.node 6387 2 .leaf .leaf) (.node 6389 1 .leaf .leaf)))) (.node 6454 1 (.node 6422 1 (.node 6420 2 (.node 6419 3 .leaf .leaf) (.node 6421 1 .leaf .leaf)) (.node 6452 3 (.node 6423 1 .leaf .leaf) (.node 6453 2 .leaf .leaf))) (.node 6486 2 (.node 6456 1 (.node 6455 1 .leaf .leaf) (.node 6485 3 .leaf .leaf)) (.node 6488 1 (.node 6487 1 .leaf .leaf) .leaf)))) (.node 6560 46 (.node 6553 5 (.node 6521 1 (.node 6519 2 (.node 6518 3 .leaf .leaf) (.node 6520 1 .leaf .leaf)) (.node 6551 2 (.node 6522 1 .leaf .leaf) (.node 6552 11 .leaf .leaf))) (.node 6557 11 (.node 6555 41 (.node 6554 45 .leaf .leaf) (.node 6556 5 .leaf .leaf)) (.node 6559 7 (.node 6558 9 .leaf .leaf) .leaf))) (.node 6588 9 (.node 6584 12 (.node 6563 3 (.node 6561 39 .leaf .leaf) (.node 6565 1 .leaf .leaf)) (.node 6586 34 (.node 6585 25 .leaf .leaf) (.node 6587 16 .leaf .leaf))) (.node 6620 11 (.node 6618 18 (.node 6617 4 .leaf .leaf) (.node 6619 15 .leaf .leaf)) (.node 6650 43 (.node 6621 1 .leaf .leaf) .leaf)))))) (.node 6914 7 (.node 6850 39 (.node 6751 1 (.node 6687 1 (.node 6683 43 (.node 6653 1 (.node 6652 1 .leaf .leaf) (.node 6654 1 .leaf .leaf)) (.node 6685 1 (.node 6684 8 .leaf .leaf) (.node 6686 1 .leaf .leaf))) (.node 6719 1 (.node 6717 2 (.node 6716 9 .leaf .leaf) (.node 6718 1 .leaf .leaf)) (.node 6749 9 (.node 6720 1 .leaf .leaf) (.node 6750 2 .leaf .leaf)))) (.node 6815 38 (.node 6783 2 (.node 6753 1 (.node 6752 1 .leaf .leaf) (.node 6782 55 .leaf .leaf)) (.node 6785 1 (.node 6784 1 .leaf .leaf) (.node 6786 1 .leaf .leaf))) (.node 6819 1 (.node 6817 1 (.node 6816 2 .leaf .leaf) (.node 6818 1 .leaf .leaf)) (.node 6849 6 (.node 6848 5 .leaf .leaf) .leaf)))) (.node 6882 6 (.node 6858 15 (.node 6854 11 (.node 6852 41 (.node 6851 9 .leaf .leaf) (.node 6853 8 .leaf .leaf)) (.node 6856 31 (.node 6855 33 .leaf .leaf) (.node 6857 10 .leaf .leaf))) (.node 6862 28 (.node 6860 3 (.node 6859 13 .leaf .leaf) (.node 6861 6 .leaf .leaf)) (.node 6881 2 (.node 6863 14 .leaf .leaf) .leaf))) (.node 6890 10 (.node 6886 8 (.node 6884 1 (.node 6883 5 .leaf .leaf) (.node 6885 41 .leaf .leaf)) (.node 6888 4 (.node 6887 11 .leaf .leaf) (.node 6889 7 .leaf .leaf))) (.node 6894 6 (.node 6892 3 (.node 6891 39 .leaf .leaf) (.node 6893 3 .leaf .leaf)) (.node 6896 4 (.node 6895 9 .leaf .leaf) .leaf))))) (.node 7049 7 (.node 6950 40 (.node 6922 12 (.node 6918 7 (.node 6916 34 (.node 6915 42 .leaf .leaf) (.node 6917 16 .leaf .leaf)) (.node 6920 47 (.node 6919 44 .leaf .leaf) (.node 6921 14 .leaf .leaf))) (.node 6928 45 (.node 6924 20 (.node 6923 46 .leaf .leaf) (.node 6926 18 .leaf .leaf)) (.node 6948 42 (.node 6947 7 .leaf .leaf) (.node 6949 5 .leaf .leaf)))) (.node 7014 8 (.node 6982 15 (.node 6980 43 (.node 6951 7 .leaf .leaf) (.node 6981 8 .leaf .leaf)) (.node 6984 53 (.node 6983 21 .leaf .leaf) (.node 7013 43 .leaf .leaf))) (.node 7046 9 (.node 7016 40 (.node 7015 15 .leaf .leaf) (.node 7017 36 .leaf .leaf)) (.node 7048 51 (.node 7047 54 .leaf .leaf) .leaf)))) (.node 7148 45 (.node 7113 2 (.node 7081 1 (.node 7079 9 (.node 7050 1 .leaf .leaf) (.node 7080 37 .leaf .leaf)) (.node 7083 1 (.node 7082 1 .leaf .leaf) (.node 7112 55 .leaf .leaf))) (.node 7145 10 (.node 7115 1 (.node 7114 1 .leaf .leaf) (.node 7116 1 .leaf .leaf)) (.node 7147 22 (.node 7146 30 .leaf .leaf) .leaf))) (.node 7157 1 (.node 7152 2 (.node 7150 15 (.node 7149 17 .leaf .leaf) (.node 7151 2 .leaf .leaf)) (.node 7154 1 (.node 7153 1 .leaf .leaf) (.node 7155 20 .leaf .leaf))) (.node 7180 2 (.node 7178 36 (.node 7159 1 .leaf .leaf) (.node 7179 42 .leaf .leaf)) (.node 7182 1 (.node 7181 11 .leaf .leaf) .leaf)))))))) (.node 8237 40 (.node 7839 8 (.node 7487 23 (.node 7410 1 (.node 7311 1 (.node 7247 1 (.node 7215 1 (.node 7213 10 (.node 7212 2 .leaf .leaf) (.node 7214 2 .leaf .leaf)) (.node 7245 1 (.node 7244 26 .leaf .leaf) (.node 7246 1 .leaf .leaf))) (.node 7279 1 (.node 7277 1 (.node 7248 1 .leaf .leaf) (.node 7278 1 .leaf .leaf)) (.node 7281 1 (.node 7280 1 .leaf .leaf) (.node 7310 1 .leaf .leaf)))) (.node 7347 1 (.node 7343 1 (.node 7313 1 (.node 7312 1 .leaf .leaf) (.node 7314 1 .leaf .leaf)) (.node 7345 1 (.node 7344 1 .leaf .leaf) (.node 7346 1 .leaf .leaf))) (.node 7379 1 (.node 7377 1 (.node 7376 1 .leaf .leaf) (.node 7378 1 .leaf .leaf)) (.node 7409 1 (.node 7380 1 .leaf .leaf) .leaf)))) (.node 7454 13 (.node 7446 24 (.node 7442 5 (.node 7412 1 (.node 7411 1 .leaf .leaf) (.node 7413 1 .leaf .leaf)) (.node 7444 39 (.node 7443 11 .leaf .leaf) (.node 7445 9 .leaf .leaf))) (.node 7450 31 (.node 7448 18 (.node 7447 13 .leaf .leaf) (.node 7449 33 .leaf .leaf)) (.node 7452 15 (.node 7451 46 .leaf .leaf) (.node 7453 13 .leaf .leaf)))) (.node 7479 17 (.node 7475 41 (.node 7456 28 (.node 7455 8 .leaf .leaf) (.node 7457 14 .leaf .leaf)) (.node 7477 15 (.node 7476 3 .leaf .leaf) (.node 7478 45 .leaf .leaf))) (.node 7483 48 (.node 7481 11 (.node 7480 5 .leaf .leaf) (.node 7482 14 .leaf .leaf)) (.node 7485 10 (.node 7484 46 .leaf .leaf) .leaf))))) (.node 7677 1 (.node 7578 1 (.node 7542 42 (.node 7510 34 (.node 7508 7 (.node 7489 21 .leaf .leaf) (.node 7509 42 .leaf .leaf)) (.node 7512 7 (.node 7511 16 .leaf .leaf) (.node 7541 7 .leaf .leaf))) (.node 7574 43 (.node 7544 40 (.node 7543 5 .leaf .leaf) (.node 7545 7 .leaf .leaf)) (.node 7576 15 (.node 7575 8 .leaf .leaf) (.node 7577 21 .leaf .leaf)))) (.node 7642 1 (.node 7610 1 (.node 7608 8 (.node 7607 43 .leaf .leaf) (.node 7609 1 .leaf .leaf)) (.node 7640 9 (.node 7611 1 .leaf .leaf) (.node 7641 54 .leaf .leaf))) (.node 7674 37 (.node 7644 1 (.node 7643 1 .leaf .leaf) (.node 7673 9 .leaf .leaf)) (.node 7676 1 (.node 7675 1 .leaf .leaf) .leaf)))) (.node 7748 46 (.node 7741 15 (.node 7709 1 (.node 7707 2 (.node 7706 55 .leaf .leaf) (.node 7708 1 .leaf .leaf)) (.node 7739 39 (.node 7710 1 .leaf .leaf) (.node 7740 11 .leaf .leaf))) (.node 7745 18 (.node 7743 24 (.node 7742 28 .leaf .leaf) (.node 7744 13 .leaf .leaf)) (.node 7747 4 (.node 7746 14 .leaf .leaf) .leaf))) (.node 7776 17 (.node 7772 41 (.node 7751 13 (.node 7749 5 .leaf .leaf) (.node 7753 3 .leaf .leaf)) (.node 7774 15 (.node 7773 3 .leaf .leaf) (.node 7775 45 .leaf .leaf))) (.node 7808 21 (.node 7806 18 (.node 7805 31 .leaf .leaf) (.node 7807 51 .leaf .leaf)) (.node 7838 43 (.node 7809 6 .leaf .leaf) .leaf)))))) (.node 8105 1 (.node 8040 5 (.node 7939 1 (.node 7875 1 (.node 7871 43 (.node 7841 7 (.node 7840 51 .leaf .leaf) (.node 7842 1 .leaf .leaf)) (.node 7873 1 (.node 7872 2 .leaf .leaf) (.node 7874 1 .leaf .leaf))) (.node 7907 1 (.node 7905 2 (.node 7904 11 .leaf .leaf) (.node 7906 1 .leaf .leaf)) (.node 7937 3 (.node 7908 1 .leaf .leaf) (.node 7938 2 .leaf .leaf)))) (.node 8003 3 (.node 7971 2 (.node 7941 1 (.node 7940 1 .leaf .leaf) (.node 7970 3 .leaf .leaf)) (.node 7973 1 (.node 7972 1 .leaf .leaf) (.node 7974 1 .leaf .leaf))) (.node 8007 1 (.node 8005 1 (.node 8004 2 .leaf .leaf) (.node 8006 1 .leaf .leaf)) (.node 8039 4 (.node 8037 1 .leaf .leaf) .leaf)))) (.node 8073 41 (.node 8049 40 (.node 8044 2 (.node 8042 1 (.node 8041 3 .leaf .leaf) (.node 8043 4 .leaf .leaf)) (.node 8047 3 (.node 8045 5 .leaf .leaf) (.node 8048 6 .leaf .leaf))) (.node 8070 6 (.node 8051 38 (.node 8050 4 .leaf .leaf) (.node 8069 5 .leaf .leaf)) (.node 8072 9 (.node 8071 39 .leaf .leaf) .leaf))) (.node 8081 3 (.node 8077 31 (.node 8075 11 (.node 8074 8 .leaf .leaf) (.node 8076 33 .leaf .leaf)) (.node 8079 15 (.node 8078 10 .leaf .leaf) (.node 8080 13 .leaf .leaf))) (.node 8102 2 (.node 8083 28 (.node 8082 6 .leaf .leaf) (.node 8084 14 .leaf .leaf)) (.node 8104 5 (.node 8103 6 .leaf .leaf) .leaf))))) (.node 8170 5 (.node 8138 16 (.node 8113 3 (.node 8109 4 (.node 8107 8 (.node 8106 41 .leaf .leaf) (.node 8108 11 .leaf .leaf)) (.node 8111 10 (.node 8110 7 .leaf .leaf) (.node 8112 39 .leaf .leaf))) (.node 8117 4 (.node 8115 6 (.node 8114 3 .leaf .leaf) (.node 8116 9 .leaf .leaf)) (.node 8136 42 (.node 8135 7 .leaf .leaf) (.node 8137 34 .leaf .leaf)))) (.node 8146 5 (.node 8142 14 (.node 8140 44 (.node 8139 7 .leaf .leaf) (.node 8141 47 .leaf .leaf)) (.node 8144 46 (.node 8143 12 .leaf .leaf) (.node 8145 20 .leaf .leaf))) (.node 8150 8 (.node 8148 52 (.node 8147 18 .leaf .leaf) (.node 8149 45 .leaf .leaf)) (.node 8169 42 (.node 8168 7 .leaf .leaf) .leaf)))) (.node 8202 8 (.node 8178 39 (.node 8174 6 (.node 8172 7 (.node 8171 40 .leaf .leaf) (.node 8173 8 .leaf .leaf)) (.node 8176 12 (.node 8175 14 .leaf .leaf) (.node 8177 46 .leaf .leaf))) (.node 8182 9 (.node 8180 18 (.node 8179 32 .leaf .leaf) (.node 8181 35 .leaf .leaf)) (.node 8201 43 (.node 8183 14 .leaf .leaf) .leaf))) (.node 8210 12 (.node 8206 27 (.node 8204 21 (.node 8203 15 .leaf .leaf) (.node 8205 53 .leaf .leaf)) (.node 8208 50 (.node 8207 5 .leaf .leaf) (.node 8209 48 .leaf .leaf))) (.node 8234 43 (.node 8213 9 (.node 8211 6 .leaf .leaf) (.node 8215 1 .leaf .leaf)) (.node 8236 15 (.node 8235 8 .leaf .leaf) .leaf))))))) (.node 8962 6 (.node 8665 15 (.node 8372 1 (.node 8337 41 (.node 8301 37 (.node 8269 51 (.node 8267 9 (.node 8238 36 .leaf .leaf) (.node 8268 54 .leaf .leaf)) (.node 8271 1 (.node 8270 7 .leaf .leaf) (.node 8300 55 .leaf .leaf))) (.node 8333 8 (.node 8303 1 (.node 8302 1 .leaf .leaf) (.node 8304 1 .leaf .leaf)) (.node 8335 44 (.node 8334 35 .leaf .leaf) (.node 8336 45 .leaf .leaf)))) (.node 8347 1 (.node 8341 1 (.node 8339 16 (.node 8338 13 .leaf .leaf) (.node 8340 1 .leaf .leaf)) (.node 8343 10 (.node 8342 46 .leaf .leaf) (.node 8345 1 .leaf .leaf))) (.node 8369 45 (.node 8367 11 (.node 8366 2 .leaf .leaf) (.node 8368 5 .leaf .leaf)) (.node 8371 5 (.node 8370 1 .leaf .leaf) .leaf)))) (.node 8633 9 (.node 8400 25 (.node 8376 1 (.node 8374 1 (.node 8373 9 .leaf .leaf) (.node 8375 1 .leaf .leaf)) (.node 8380 1 (.node 8378 1 .leaf .leaf) (.node 8399 12 .leaf .leaf))) (.node 8630 8 (.node 8432 4 (.node 8401 34 .leaf .leaf) (.node 8465 1 .leaf .leaf)) (.node 8632 44 (.node 8631 6 .leaf .leaf) .leaf))) (.node 8641 13 (.node 8637 4 (.node 8635 8 (.node 8634 17 .leaf .leaf) (.node 8636 6 .leaf .leaf)) (.node 8639 10 (.node 8638 48 .leaf .leaf) (.node 8640 10 .leaf .leaf))) (.node 8645 1 (.node 8643 16 (.node 8642 47 .leaf .leaf) (.node 8644 1 .leaf .leaf)) (.node 8664 11 (.node 8663 10 .leaf .leaf) .leaf))))) (.node 8828 3 (.node 8729 4 (.node 8673 56 (.node 8669 8 (.node 8667 7 (.node 8666 45 .leaf .leaf) (.node 8668 5 .leaf .leaf)) (.node 8671 1 (.node 8670 9 .leaf .leaf) (.node 8672 1 .leaf .leaf))) (.node 8697 25 (.node 8677 1 (.node 8675 1 .leaf .leaf) (.node 8696 12 .leaf .leaf)) (.node 8699 6 (.node 8698 15 .leaf .leaf) (.node 8700 1 .leaf .leaf)))) (.node 8765 1 (.node 8733 1 (.node 8731 1 (.node 8730 18 .leaf .leaf) (.node 8732 1 .leaf .leaf)) (.node 8763 7 (.node 8762 19 .leaf .leaf) (.node 8764 1 .leaf .leaf))) (.node 8797 1 (.node 8795 9 (.node 8766 1 .leaf .leaf) (.node 8796 2 .leaf .leaf)) (.node 8799 1 (.node 8798 1 .leaf .leaf) .leaf)))) (.node 8927 32 (.node 8864 1 (.node 8832 1 (.node 8830 1 (.node 8829 2 .leaf .leaf) (.node 8831 1 .leaf .leaf)) (.node 8862 2 (.node 8861 3 .leaf .leaf) (.node 8863 1 .leaf .leaf))) (.node 8896 1 (.node 8894 3 (.node 8865 1 .leaf .leaf) (.node 8895 2 .leaf .leaf)) (.node 8898 1 (.node 8897 1 .leaf .leaf) .leaf))) (.node 8935 4 (.node 8931 22 (.node 8929 44 (.node 8928 16 .leaf .leaf) (.node 8930 6 .leaf .leaf)) (.node 8933 52 (.node 8932 49 .leaf .leaf) (.node 8934 3 .leaf .leaf))) (.node 8941 1 (.node 8937 4 (.node 8936 2 .leaf .leaf) (.node 8939 2 .leaf .leaf)) (.node 8961 47 (.node 8960 29 .leaf .leaf) .leaf)))))) (.node 9323 12 (.node 9239 21 (.node 9224 3 (.node 8970 3 (.node 8966 2 (.node 8964 3 (.node 8963 3 .leaf .leaf) (.node 8965 3 .leaf .leaf)) (.node 8968 1 (.node 8967 2 .leaf .leaf) (.node 8969 1 .leaf .leaf))) (.node 8994 4 (.node 8974 1 (.node 8972 1 .leaf .leaf) (.node 8993 19 .leaf .leaf)) (.node 9026 14 (.node 8995 4 .leaf .leaf) (.node 9059 5 .leaf .leaf)))) (.node 9232 12 (.node 9228 2 (.node 9226 8 (.node 9225 40 .leaf .leaf) (.node 9227 9 .leaf .leaf)) (.node 9230 35 (.node 9229 32 .leaf .leaf) (.node 9231 14 .leaf .leaf))) (.node 9236 11 (.node 9234 44 (.node 9233 29 .leaf .leaf) (.node 9235 13 .leaf .leaf)) (.node 9238 45 (.node 9237 16 .leaf .leaf) .leaf)))) (.node 9271 1 (.node 9264 50 (.node 9260 45 (.node 9258 30 (.node 9257 10 .leaf .leaf) (.node 9259 22 .leaf .leaf)) (.node 9262 15 (.node 9261 17 .leaf .leaf) (.node 9263 8 .leaf .leaf))) (.node 9268 5 (.node 9266 4 (.node 9265 12 .leaf .leaf) (.node 9267 20 .leaf .leaf)) (.node 9270 5 (.node 9269 8 .leaf .leaf) .leaf))) (.node 9296 5 (.node 9292 7 (.node 9290 36 (.node 9272 1 .leaf .leaf) (.node 9291 42 .leaf .leaf)) (.node 9294 7 (.node 9293 11 .leaf .leaf) (.node 9295 20 .leaf .leaf))) (.node 9300 6 (.node 9298 1 (.node 9297 50 .leaf .leaf) (.node 9299 1 .leaf .leaf)) (.node 9304 1 (.node 9302 1 .leaf .leaf) .leaf))))) (.node 9522 23 (.node 9423 2 (.node 9359 1 (.node 9327 1 (.node 9325 10 (.node 9324 42 .leaf .leaf) (.node 9326 40 .leaf .leaf)) (.node 9357 10 (.node 9356 26 .leaf .leaf) (.node 9358 1 .leaf .leaf))) (.node 9391 1 (.node 9389 19 (.node 9360 1 .leaf .leaf) (.node 9390 2 .leaf .leaf)) (.node 9393 1 (.node 9392 1 .leaf .leaf) (.node 9422 9 .leaf .leaf)))) (.node 9459 1 (.node 9455 9 (.node 9425 1 (.node 9424 1 .leaf .leaf) (.node 9426 1 .leaf .leaf)) (.node 9457 1 (.node 9456 2 .leaf .leaf) (.node 9458 1 .leaf .leaf))) (.node 9491 1 (.node 9489 2 (.node 9488 3 .leaf .leaf) (.node 9490 1 .leaf .leaf)) (.node 9521 37 (.node 9492 1 .leaf .leaf) .leaf)))) (.node 9557 1 (.node 9530 2 (.node 9526 2 (.node 9524 16 (.node 9523 27 .leaf .leaf) (.node 9525 12 .leaf .leaf)) (.node 9528 1 (.node 9527 11 .leaf .leaf) (.node 9529 1 .leaf .leaf))) (.node 9554 17 (.node 9533 1 (.node 9531 2 .leaf .leaf) (.node 9535 1 .leaf .leaf)) (.node 9556 2 (.node 9555 3 .leaf .leaf) .leaf))) (.node 9566 1 (.node 9561 1 (.node 9559 1 (.node 9558 3 .leaf .leaf) (.node 9560 2 .leaf .leaf)) (.node 9563 1 (.node 9562 1 .leaf .leaf) (.node 9564 2 .leaf .leaf))) (.node 9589 2 (.node 9587 12 (.node 9568 1 .leaf .leaf) (.node 9588 3 .leaf .leaf)) (.node 9653 1 (.node 9620 3 .leaf .leaf) .leaf))))))))))


-- === 1. Canonical NAF (`w = 2, C = 6, W ≤ 5`, `1,992` BST nodes, `max = 53`) ===

private theorem naf2_up_ok :
    naf2Tree.maxLe 53 = true ∧ wAllUpOkNat 2 5 6 naf2UpReg naf2UpTop = true := ⟨rfl, rfl⟩

private theorem naf2_bot_m1 : checkWnafBotRowNat 2 5 6 naf2Tree naf2UpReg naf2UpTop 1 true 1 = true := rfl
private theorem naf2_bot_p1 : checkWnafBotRowNat 2 5 6 naf2Tree naf2UpReg naf2UpTop 2 false 1 = true := rfl

private theorem wCheckAllDig_2_eq (p : ℕ → Bool → ℕ → Bool) :
    wCheckAllDig 2 p = (p 1 true 1 && p 2 false 1 && true) := rfl

private theorem naf2_bots_ok :
    wCheckAllDig 2 (checkWnafBotRowNat 2 5 6 naf2Tree naf2UpReg naf2UpTop) = true := by
  rw [wCheckAllDig_2_eq, naf2_bot_m1, naf2_bot_p1]; rfl

/-- **Canonical NAF (`w = 2, s_{NAF}(x) ≤ 5`, `∀ v_j ≥ 1`, ZERO `v` Cap, ZERO Sieves/PNT) Global All-Orbit Escape**:
NO odd `3x + 1` orbit stays in `{x > 1 : wnafWeight 2 x ≤ 5}` for `54` consecutive odd steps! -/
theorem canonical_naf_weight_le_five_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 54, syracuseIter i x = 1 ∨ 6 ≤ wnafWeight 2 (syracuseIter i x : ℤ) :=
  wnaf_fwd_escape_of_step (w := 2) (C := 6) (W := 5) (M := 53)
    (by decide) (by decide) naf2_up_ok.1
    (checkWnafBotNat_sound (by decide) (by decide) (by decide) naf2_up_ok.2 naf2_bots_ok) hodd hgt

/-- **Global Minimum Signed-Binary Weight Escape (`≤ 54` Odd Steps, ZERO `v` Cap!)**:
every odd `3x + 1` orbit within `≤ 54` odd steps either reaches `1` OR hits an integer `y`
such that **EVERY** `{-1, 0, +1}` signed-binary expansion `L` of `y` has Hamming weight `≥ 6`! -/
theorem global_min_signed_binary_weight_le_five_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 54, syracuseIter i x = 1 ∨
      ∀ (L : List ℤ), (∀ d ∈ L, d = -1 ∨ d = 0 ∨ d = 1) →
        evalSignedBin L = (syracuseIter i x : ℤ) → 6 ≤ signedBinWeight L := by
  obtain ⟨i, hi, h1 | hw⟩ := canonical_naf_weight_le_five_global_all_orbit_escape hodd hgt
  · exact ⟨i, hi, Or.inl h1⟩
  · refine ⟨i, hi, Or.inr fun L hL hev => ?_⟩
    have hopt := wnafWeight_two_min_signed_binary L hL
    rw [hev] at hopt; omega

theorem canonical_naf_all_K_cycle_max_weight_ge_six {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 6 ≤ wnafWeight 2 (syracuseIter j n₀ : ℤ) :=
  all_K_cycle_of_wnaf_escape (w := 2) (W := 5) (M := 53)
    (fun _ h1 h2 => canonical_naf_weight_le_five_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

/-- **ALL-`K` Cycle Global Minimum Signed-Binary Weight Floor (`≥ 6` Across ALL `{-1, 0, +1}` Expansions!)**! -/
theorem all_K_cycle_global_min_signed_binary_weight_ge_six {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, ∀ (L : List ℤ), (∀ d ∈ L, d = -1 ∨ d = 0 ∨ d = 1) →
      evalSignedBin L = (syracuseIter j n₀ : ℤ) → 6 ≤ signedBinWeight L := by
  obtain ⟨j, hj, hw⟩ := canonical_naf_all_K_cycle_max_weight_ge_six hodd hgt hK hcyc
  refine ⟨j, hj, fun L hL hev => ?_⟩
  have hopt := wnafWeight_two_min_signed_binary L hL
  rw [hev] at hopt; omega

-- === 2. `wNAF_3` (`w = 3, C = 8, W ≤ 3`, `465` BST nodes, `max = 19`, SHARP in `w`!) ===

private theorem wnaf3_cert_ok :
    wnaf3Tree.maxLe 19 = true ∧
    wAllUpOkNat 3 3 8 wnaf3UpReg wnaf3UpTop = true ∧
    wCheckAllDig 3 (checkWnafBotRowNat 3 3 8 wnaf3Tree wnaf3UpReg wnaf3UpTop) = true :=
  ⟨rfl, rfl, rfl⟩

/-- **`wNAF_3` (`w = 3, W ≤ 3`, `∀ v_j ≥ 1`, ZERO `v` Cap) Global All-Orbit Escape (`≤ 20` Odd Steps)**! -/
theorem wnaf3_weight_le_three_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 20, syracuseIter i x = 1 ∨ 4 ≤ wnafWeight 3 (syracuseIter i x : ℤ) :=
  wnaf_fwd_escape_of_step (w := 3) (C := 8) (W := 3) (M := 19)
    (by decide) (by decide) wnaf3_cert_ok.1
    (checkWnafBotNat_sound (by decide) (by decide) (by decide) wnaf3_cert_ok.2.1 wnaf3_cert_ok.2.2) hodd hgt

theorem wnaf3_all_K_cycle_max_weight_ge_four {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 4 ≤ wnafWeight 3 (syracuseIter j n₀ : ℤ) :=
  all_K_cycle_of_wnaf_escape (w := 3) (W := 3) (M := 19)
    (fun _ h1 h2 => wnaf3_weight_le_three_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

-- === 3–5. `wNAF_4`, `wNAF_5`, `wNAF_6` (`W ≤ 2`, Fast Direct Single-Pass Row Certs!) ===

private theorem wnaf4_cert_ok :
    wnaf4Tree.maxLe 11 = true ∧
    wCheckAllDig 4 (checkWnafTwoRowNat 4 10 wnaf4Tree) = true := ⟨rfl, rfl⟩

theorem wnaf4_weight_le_two_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 12, syracuseIter i x = 1 ∨ 3 ≤ wnafWeight 4 (syracuseIter i x : ℤ) :=
  wnaf_fwd_escape_of_step (w := 4) (C := 10) (W := 2) (M := 11)
    (by decide) (by decide) wnaf4_cert_ok.1
    (checkWnafTwoNat_sound (by decide) (by decide) wnaf4_cert_ok.2) hodd hgt

theorem wnaf4_all_K_cycle_max_weight_ge_three {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 3 ≤ wnafWeight 4 (syracuseIter j n₀ : ℤ) :=
  all_K_cycle_of_wnaf_escape (w := 4) (W := 2) (M := 11)
    (fun _ h1 h2 => wnaf4_weight_le_two_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

private theorem wnaf5_cert_ok :
    wnaf5Tree.maxLe 22 = true ∧
    wCheckAllDig 5 (checkWnafTwoRowNat 5 12 wnaf5Tree) = true := ⟨rfl, rfl⟩

theorem wnaf5_weight_le_two_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 23, syracuseIter i x = 1 ∨ 3 ≤ wnafWeight 5 (syracuseIter i x : ℤ) :=
  wnaf_fwd_escape_of_step (w := 5) (C := 12) (W := 2) (M := 22)
    (by decide) (by decide) wnaf5_cert_ok.1
    (checkWnafTwoNat_sound (by decide) (by decide) wnaf5_cert_ok.2) hodd hgt

theorem wnaf5_all_K_cycle_max_weight_ge_three {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 3 ≤ wnafWeight 5 (syracuseIter j n₀ : ℤ) :=
  all_K_cycle_of_wnaf_escape (w := 5) (W := 2) (M := 22)
    (fun _ h1 h2 => wnaf5_weight_le_two_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

private theorem wnaf6_max_ok : wnaf6Tree.maxLe 56 = true := rfl

private theorem wnaf6_rows_0 :
    checkRange 0 3 (fun i =>
      checkWnafTwoRowNat 6 14 wnaf6Tree (16 - i) true (2 * i + 1) &&
      checkWnafTwoRowNat 6 14 wnaf6Tree (17 + i) false (2 * i + 1)) = true := rfl
private theorem wnaf6_rows_1 :
    checkRange 4 7 (fun i =>
      checkWnafTwoRowNat 6 14 wnaf6Tree (16 - i) true (2 * i + 1) &&
      checkWnafTwoRowNat 6 14 wnaf6Tree (17 + i) false (2 * i + 1)) = true := rfl
private theorem wnaf6_rows_2 :
    checkRange 8 11 (fun i =>
      checkWnafTwoRowNat 6 14 wnaf6Tree (16 - i) true (2 * i + 1) &&
      checkWnafTwoRowNat 6 14 wnaf6Tree (17 + i) false (2 * i + 1)) = true := rfl
private theorem wnaf6_rows_3 :
    checkRange 12 15 (fun i =>
      checkWnafTwoRowNat 6 14 wnaf6Tree (16 - i) true (2 * i + 1) &&
      checkWnafTwoRowNat 6 14 wnaf6Tree (17 + i) false (2 * i + 1)) = true := rfl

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

private theorem wnaf6_rows_ok :
    wCheckAllDig 6 (checkWnafTwoRowNat 6 14 wnaf6Tree) = true := by
  unfold wCheckAllDig; dsimp only
  refine checkRange_of_forall fun i _ hhi => ?_
  by_cases h1 : i ≤ 3
  · exact checkRange_sound wnaf6_rows_0 (Nat.zero_le _) h1
  · by_cases h2 : i ≤ 7
    · exact checkRange_sound wnaf6_rows_1 (by omega) h2
    · by_cases h3 : i ≤ 11
      · exact checkRange_sound wnaf6_rows_2 (by omega) h3
      · exact checkRange_sound wnaf6_rows_3 (by omega) (by omega)

theorem wnaf6_weight_le_two_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 57, syracuseIter i x = 1 ∨ 3 ≤ wnafWeight 6 (syracuseIter i x : ℤ) :=
  wnaf_fwd_escape_of_step (w := 6) (C := 14) (W := 2) (M := 56)
    (by decide) (by decide) wnaf6_max_ok
    (checkWnafTwoNat_sound (by decide) (by decide) wnaf6_rows_ok) hodd hgt

theorem wnaf6_all_K_cycle_max_weight_ge_three {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 3 ≤ wnafWeight 6 (syracuseIter j n₀ : ℤ) :=
  all_K_cycle_of_wnaf_escape (w := 6) (W := 2) (M := 56)
    (fun _ h1 h2 => wnaf6_weight_le_two_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

end ForwardWNAFWorldRecords

/-! ## §5. Mandatory Double Brutal Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone -/

section DoubleFalsificationAndCapstone

/-- `3x - 1` Syracuse odd step `stripTwos (3 * n - 1)`. -/
def syracuseMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)

/-- **Mandatory Falsification 1 (`3x - 1` Sign-Specificity Across ALL FIVE `w`-NAF Theorems `w = 2..6`)**:
BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` simultaneously satisfy
`wnafWeight 2 ≤ 4 ≤ 5`, `wnafWeight 3 ≤ 3`, `wnafWeight 4 ≤ 2`, `wnafWeight 5 ≤ 2`, `wnafWeight 6 ≤ 2`
(with `{17..91}` tightly attaining `wNAF_3 = 3` and `wNAF_4 = wNAF_5 = wNAF_6 = 2`!), proving every
one of our five `3x + 1` `w`-NAF strict-DAGs strictly relies on the `+1` sign! -/
theorem falsification_three_x_minus_one_all_five_wnaf_dags_break :
    (syracuseMinusStep 5 = 7 ∧ syracuseMinusStep 7 = 5 ∧
      ([5, 7].all fun n =>
        wnafWeight 2 (n : ℤ) ≤ 5 && wnafWeight 3 (n : ℤ) ≤ 3 &&
        wnafWeight 4 (n : ℤ) ≤ 2 && wnafWeight 5 (n : ℤ) ≤ 2 && wnafWeight 6 (n : ℤ) ≤ 2) = true) ∧
    (syracuseMinusStep 17 = 25 ∧ syracuseMinusStep 25 = 37 ∧ syracuseMinusStep 37 = 55 ∧
      syracuseMinusStep 55 = 41 ∧ syracuseMinusStep 41 = 61 ∧ syracuseMinusStep 61 = 91 ∧
      syracuseMinusStep 91 = 17 ∧
      ([17, 25, 37, 55, 41, 61, 91].all fun n =>
        wnafWeight 2 (n : ℤ) ≤ 5 && wnafWeight 3 (n : ℤ) ≤ 3 &&
        wnafWeight 4 (n : ℤ) ≤ 2 && wnafWeight 5 (n : ℤ) ≤ 2 && wnafWeight 6 (n : ℤ) ≤ 2) = true) := by
  decide

/-- **Mandatory Falsification 2 (`ℤ_{(2)}` Rational `3x + 1` Integrality Separation)**:
Explicit primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` (`K = 2, D = 7`) and
`283/13 → ... → 283/13` (`K = 5, D = 13`) confirm that `ℕ`-integrality (finite `w`-NAF expansions)
is strictly load-bearing! -/
theorem falsification_z2_integrality_separation_wave16 :
    (2 ^ 4 - 3 ^ 2 = 7 ∧ Nat.gcd 5 7 = 1 ∧ ¬ (7 ∣ 5) ∧
      3 * 5 + 7 = 2 ^ 1 * 11 ∧ 3 * 11 + 7 = 2 ^ 3 * 5) ∧
    (2 ^ 8 - 3 ^ 5 = 13 ∧ Nat.gcd 283 13 = 1 ∧ ¬ (13 ∣ 283) ∧
      3 * 283 + 13 = 2 ^ 1 * 431 ∧ 3 * 431 + 13 = 2 ^ 1 * 653 ∧
      3 * 653 + 13 = 2 ^ 2 * 493 ∧ 3 * 493 + 13 = 2 ^ 2 * 373 ∧
      3 * 373 + 13 = 2 ^ 2 * 283) := by
  decide

/-- **Phase 25 Pillar 2 Wave 16 Master Capstone**:
Unconditional ALL-`K` (`∀ K ≥ 1`, `∀ v_j ≥ 1`, ZERO `v` cap, ZERO `2^{71}`, ZERO Baker, ZERO Sieves,
ZERO PNT) FIVE-fold forward `w`-NAF global all-orbit escape & nontrivial cycle rigidity across
Global Minimum Signed-Binary Weight (`s_{NAF} ≥ 6`), `wNAF_3 ≥ 4`, `wNAF_4 ≥ 3`, `wNAF_5 ≥ 3`, and
`wNAF_6 ≥ 3`! -/
theorem universal_forward_wnaf_strict_dag_escape_master :
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 54, syracuseIter i x = 1 ∨
      ∀ (L : List ℤ), (∀ d ∈ L, d = -1 ∨ d = 0 ∨ d = 1) →
        evalSignedBin L = (syracuseIter i x : ℤ) → 6 ≤ signedBinWeight L) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 20, syracuseIter i x = 1 ∨ 4 ≤ wnafWeight 3 (syracuseIter i x : ℤ)) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 12, syracuseIter i x = 1 ∨ 3 ≤ wnafWeight 4 (syracuseIter i x : ℤ)) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 23, syracuseIter i x = 1 ∨ 3 ≤ wnafWeight 5 (syracuseIter i x : ℤ)) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 57, syracuseIter i x = 1 ∨ 3 ≤ wnafWeight 6 (syracuseIter i x : ℤ)) ∧
    (∀ K n₀, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∃ j < K, ∀ (L : List ℤ), (∀ d ∈ L, d = -1 ∨ d = 0 ∨ d = 1) →
        evalSignedBin L = (syracuseIter j n₀ : ℤ) → 6 ≤ signedBinWeight L) ∧
      (∃ j < K, 4 ≤ wnafWeight 3 (syracuseIter j n₀ : ℤ)) ∧
      (∃ j < K, 3 ≤ wnafWeight 4 (syracuseIter j n₀ : ℤ)) ∧
      (∃ j < K, 3 ≤ wnafWeight 5 (syracuseIter j n₀ : ℤ)) ∧
      (∃ j < K, 3 ≤ wnafWeight 6 (syracuseIter j n₀ : ℤ))) :=
  ⟨fun _ h1 h2 => global_min_signed_binary_weight_le_five_all_orbit_escape h1 h2,
   fun _ h1 h2 => wnaf3_weight_le_three_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => wnaf4_weight_le_two_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => wnaf5_weight_le_two_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => wnaf6_weight_le_two_global_all_orbit_escape h1 h2,
   fun _ _ h1 h2 hK hcyc =>
     ⟨all_K_cycle_global_min_signed_binary_weight_ge_six h1 h2 hK hcyc,
      wnaf3_all_K_cycle_max_weight_ge_four h1 h2 hK hcyc,
      wnaf4_all_K_cycle_max_weight_ge_three h1 h2 hK hcyc,
      wnaf5_all_K_cycle_max_weight_ge_three h1 h2 hK hcyc,
      wnaf6_all_K_cycle_max_weight_ge_three h1 h2 hK hcyc⟩⟩

end DoubleFalsificationAndCapstone

end UniversalForwardWNAFStrictDAG

end
