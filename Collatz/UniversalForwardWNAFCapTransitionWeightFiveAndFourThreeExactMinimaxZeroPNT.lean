module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.ModEq

/-!
# Phase 25 Pillar 2 Wave 24: Universal Forward `w`-NAF Cap-Transition Phase Boundary (`2,051 = 3 + 2^{11}` Obstruction at `C = 10, 11` vs ZERO-`v`-Cap Strict DAG `wNAF_4 W ≤ 3` at `C = 12` [`= 61 @ 8,705 & 34,821 → 1`]), Exact Sharp `2w + 1` No-Splitting Law (`∀ w ≥ 2`), & ZERO-`v`-Cap Weight-`5` Canonical NAF Exact Minimax (`= 35 @ 1,113 & 2,225`)

This standalone pure-theory module establishes a unified carry-dynamics theory for ZERO-`v`-cap
(`∀ v_j ≥ 1`, ALL-`K`, ZERO Baker/Sieves/PNT) Forward `w`-NAF strict-DAG automata:

1. **Exact Universal `∀ w ≥ 2` Analytical Carry-Structure Theorems (§3C)**:
   - **Exact Sharp `2w + 1` Weight-`≤ 2` `3x`-No-Splitting Law (`wnaf_mul3_weight_le_two_no_split` & `wnaf_mul3_weight_le_two_sharp_2w`)**:
     For EVERY `w ≥ 2` and EVERY `C ≥ 2 * w + 1`, multiplying ANY uncapped weight-`≤ 2` `w`-NAF chunk `A`
     by `3` NEVER creates a gap `≥ C`! Moreover `2 * w` is EXACTLY attained for EVERY `w ≥ 2` by
     `A = (2^(2w) - 1) / 3` (`wnafWeight w A = 2`, `3 * A = -1 + 2^(2w)`, gap `= 2 * w`)!
   - **Universal `100%`-Capped `W = 2` Strict Tripling Law (`wnaf_w2_capped_top_digit_strict_tripling`)**:
     For EVERY `w ≥ 2` and EVERY `C ≥ 2 * w + 2`, every `100%`-capped `W = 2` transition strictly triples
     the top digit (`d₁' = 3 * d₁ > d₁`), ruling out `100%`-capped `W = 2` cycles unconditionally!
2. **Universal `∀ w ≥ 2, ∀ W ≥ 2` Recursive Prefix-Pruned Forward `w`-NAF Engine (`checkWnafRec_all_sound`)**:
   - Unifies arbitrary width `w ≥ 2` and weight `W ≥ 2` with `wnafPrefixCutAux` pruning at EVERY
     intermediate depth `wt = 1 .. W - 1` (`23×` faster on `wNAF_4 W ≤ 3`, `5×` faster on `wNAF_2 W ≤ 5`!).
3. **Sharp Cap-Transition Phase Boundary on `wNAF_4 W ≤ 3` (`wnaf4_w3_exact_cap_phase_transition`)**:
   - **Universal `29`-Integer `1,729 → 2,051` Obstruction Cycle**: One concrete `29`-element cycle of odd
     integers (`1,729 → ... → 1,367 → 4,099 → 12,293 → 2,305 → 1,729`) formally proves **`¬ HasStrictRank`**
     for `wNAF_4 W ≤ 3` at BOTH `C = 10` AND `C = 11`, for `wNAF_3 W ≤ 4` at `C = 8`, AND for `wNAF_2 W ≤ 6`
     at ALL FOUR caps `C ∈ {6, 7, 8, 9}`!
   - **Complete Resolution at `C = 12` (`> 11`, ZERO `v` Cap!)**: Raising `C` past `max_gap(2,051) = 11` to
     `C = 12` shatters all `637` loop states into a `4,704`-node strict ZERO-`v`-cap DAG (`max = 60`), proving
     unconditional ZERO-`v`-cap ALL-`K` `wNAF_4 ≥ 4` cycle rigidity AND the **Dual-Direction Exact Minimax
     Miracle `= 61`** at BOTH `8,705` (`3 ∤ x`) AND `34,821` (`3 ∣ x`) hitting `1` (the exact same `34,821`
     as `64`-bit backward `tNAF_4 W ≤ 2`!)!
4. **Sharp Cap-Tightening on ZERO-`v`-Cap Weight-`5` Canonical NAF (`wNAF_2 W ≤ 5`, `C = 6 → 7`)**:
   - Tightens `max` from `53` down to **`34`** (`2,870` BST nodes), proving the **EXACT ATTAINED MINIMAX `= 35`**
     (attained at BOTH `1,113` [`3 ∣ x`] AND `2,225` [`3 ∤ x`] → `1,619` [`wNAF_2 = 6`]) across BOTH canonical
     NAF AND arbitrary `{-1, 0, +1}` signed-binary expansions!
5. **Mandatory Double Falsification (`3x - 1` `{5, 7}` & `{17..91}` + `ℤ_{(2)}`) & Master Capstone**.
-/

@[expose] public section

namespace UniversalForwardWNAFCapTransitionStrictDAG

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


private theorem checkRangeAux_of_forall {p : ℕ → Bool} :
    ∀ (cnt cur : ℕ), (∀ g, cur ≤ g → g < cur + cnt → p g = true) → checkRangeAux p cnt cur = true := by
  intro cnt; induction cnt with
  | zero => intro _ _; rfl
  | succ cnt ih =>
    intro cur h
    simp only [checkRangeAux, Bool.and_eq_true]
    exact ⟨h cur le_rfl (by omega), ih (cur + 1) fun g h1 h2 => h g (by omega) (by omega)⟩

theorem checkRange_of_forall {lo hi : ℕ} {p : ℕ → Bool}
    (h : ∀ g, lo ≤ g → g ≤ hi → p g = true) : checkRange lo hi p = true := by
  unfold checkRange
  split_ifs with hlt
  · rfl
  · exact checkRangeAux_of_forall (hi - lo + 1) lo fun g h1 h2 => h g h1 (by omega)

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

def fwdNumNat (neg : Bool) (mag : ℕ) : ℕ :=
  if neg then 3 * mag - 1 else 3 * mag + 1

private theorem fwdNumNat_spec (neg : Bool) {mag : ℕ} (hm : 1 ≤ mag) :
    snVal neg (fwdNumNat neg mag) = 3 * snVal neg mag + 1 := by
  cases neg
  · simp only [fwdNumNat, snVal, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
  · simp only [fwdNumNat, snVal, ↓reduceIte]
    have : ((3 * mag - 1 : ℕ) : ℤ) = 3 * (mag : ℤ) - 1 := by omega
    rw [this]; ring


def wnafPrefixCutAux (w H M : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | _ + 1, _, _, 0 => none
  | f + 1, pos, rem, n =>
    if n % 2 == 0 then wnafPrefixCutAux w H M f (pos + 1) rem (n / 2)
    else if rem ≤ 1 then some (pos + w)
    else wnafPrefixCutAux w H M f (pos + w) (rem - 1) (wStepPos H M n).2

private theorem wnafPrefixCutAux_ge (w H M : ℕ) :
    ∀ (f pos rem n cut : ℕ), wnafPrefixCutAux w H M f pos rem n = some cut → pos + w ≤ cut := by
  intro f; induction f with
  | zero => intro _ _ _ _ h; simp [wnafPrefixCutAux] at h
  | succ f ih =>
    intro pos rem n cut h
    cases n with
    | zero => simp [wnafPrefixCutAux] at h
    | succ m =>
      simp only [wnafPrefixCutAux] at h
      by_cases hev : (m + 1) % 2 = 0
      · simp only [show ((m + 1) % 2 == 0) = true by simp [hev], ↓reduceIte] at h
        have := ih (pos + 1) rem ((m + 1) / 2) cut h; omega
      · simp only [show ((m + 1) % 2 == 0) = false by simp [hev], Bool.false_eq_true, ↓reduceIte] at h
        by_cases hr1 : rem ≤ 1
        · simp only [hr1, ↓reduceIte, Option.some.injEq] at h; omega
        · simp only [hr1, ↓reduceIte] at h
          have := ih (pos + w) (rem - 1) (wStepPos H M (m + 1)).2 cut h; omega

private theorem wdig_wquot_of_dvd {w s' : ℕ} {x b : ℤ} (hdvd : (2 : ℤ) ^ (w + s') ∣ (x - b)) :
    wdig w x = wdig w b ∧ (2 : ℤ) ^ s' ∣ (wquot w x - wquot w b) := by
  obtain ⟨k, hk⟩ := hdvd
  have hxw : x = b + (2 : ℤ) ^ w * ((2 : ℤ) ^ s' * k) := by rw [pow_add] at hk; linarith
  have hmod : x % ((2 ^ w : ℕ) : ℤ) = b % ((2 ^ w : ℕ) : ℤ) := by
    rw [hxw]; push_cast; exact Int.add_mul_emod_self_left b ((2 : ℤ) ^ w) _
  have hdig : wdig w x = wdig w b := by dsimp only [wdig]; rw [hmod]
  refine ⟨hdig, ⟨k, ?_⟩⟩
  have hx1 := wdig_add_mul_wquot w x
  have hb1 := wdig_add_mul_wquot w b
  push_cast at hx1 hb1
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ w := by positivity
  have hmul : (2 : ℤ) ^ w * (wquot w x - wquot w b) = (2 : ℤ) ^ w * ((2 : ℤ) ^ s' * k) := by
    rw [hdig] at hx1; linarith
  exact mul_left_cancel₀ (ne_of_gt h2pos) hmul

private theorem wquot_size_of_two_mul_ge {w s' : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0)
    (hsz : 2 ^ (w + s') ≤ 2 * x.natAbs) :
    wquot w x ≠ 0 ∧ 2 ^ s' ≤ 2 * (wquot w x).natAbs := by
  obtain ⟨_, _, _, _, hd_lt⟩ := wdig_odd_props hw hodd
  have h2w : 2 * 2 ^ (w - 1) = 2 ^ w := by
    have : w = (w - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  have hd_abs : 2 * (wdig w x).natAbs + 2 ≤ 2 ^ w := by omega
  have hdecomp := wdig_add_mul_wquot w x
  push_cast at hdecomp
  have htri : x.natAbs ≤ (wdig w x).natAbs + 2 ^ w * (wquot w x).natAbs := by
    have h1 : x.natAbs ≤ (wdig w x).natAbs + ((2 : ℤ) ^ w * wquot w x).natAbs := by
      simpa [hdecomp] using Int.natAbs_add_le (wdig w x) ((2 : ℤ) ^ w * wquot w x)
    have h2 : ((2 : ℤ) ^ w * wquot w x).natAbs = 2 ^ w * (wquot w x).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    omega
  have h2x : 2 * x.natAbs ≤ 2 * (wdig w x).natAbs + 2 ^ w * (2 * (wquot w x).natAbs) := by
    have := Nat.mul_le_mul_left 2 htri
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ w), Nat.mul_assoc] at this
    exact this
  rw [pow_add] at hsz
  cases s' with
  | zero =>
    rw [pow_zero, mul_one] at hsz
    have hqne : wquot w x ≠ 0 := by
      intro h0; rw [h0] at h2x; simp at h2x; omega
    exact ⟨hqne, by rw [pow_zero]; omega⟩
  | succ s'' =>
    have hge : 2 ^ (s'' + 1) ≤ 2 * (wquot w x).natAbs := by
      by_contra hlt
      have hev : 2 ^ (s'' + 1) % 2 = 0 := by rw [pow_succ']; omega
      have hle2 : 2 * (wquot w x).natAbs + 2 ≤ 2 ^ (s'' + 1) := by omega
      have hmul : 2 ^ w * (2 * (wquot w x).natAbs + 2) ≤ 2 ^ w * 2 ^ (s'' + 1) := Nat.mul_le_mul_left _ hle2
      rw [Nat.mul_add] at hmul
      have h2wpos : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
      omega
    have hpos : 2 ≤ 2 ^ (s'' + 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨by omega, hge⟩

private theorem wquot_natAbs_eq_wStepPos {w : ℕ} (hw : 2 ≤ w) {b : ℤ} (hodd : b % 2 ≠ 0) :
    (wquot w b).natAbs = (wStepPos (2 ^ (w - 1)) (2 ^ w) b.natAbs).2 := by
  have hodd_n : b.natAbs % 2 = 1 := by omega
  by_cases hb : 0 ≤ b
  · have hbn : ((b.natAbs : ℕ) : ℤ) = b := Int.natAbs_of_nonneg hb
    have hq := (wStepPos_spec hw hodd_n).2
    rw [hbn] at hq; omega
  · have hbn : ((b.natAbs : ℕ) : ℤ) = -b := by omega
    have hq := (wStepPos_spec hw hodd_n).2
    rw [hbn, (wdig_neg_of_odd hw hodd).2] at hq
    have : (wquot w b).natAbs = (-wquot w b).natAbs := (Int.natAbs_neg _).symm
    omega

/-- **Universal Forward `w`-NAF Prefix-Weight Cutoff Theorem (`∀ w ≥ 2, ∀ rem ≥ 1`)**:
Whenever `2^s ∣ (x - b)` and `2^s ≤ 2 * |x|` and `b` already has `rem` nonzero `w`-NAF digits strictly
below bit `s` (`wnafPrefixCutAux w H M f pos rem |b| = some cut` with `cut ≤ pos + s`),
`x` MUST satisfy **`rem + 1 ≤ wnafWeight w x`**! -/
theorem wnafPrefixCutAux_sound {w : ℕ} (hw : 2 ≤ w) :
    ∀ (f pos rem n cut : ℕ) (b x : ℤ) (s : ℕ),
      wnafPrefixCutAux w (2 ^ (w - 1)) (2 ^ w) f pos rem n = some cut →
      1 ≤ rem →
      b.natAbs = n →
      cut ≤ pos + s →
      (2 : ℤ) ^ s ∣ (x - b) →
      2 ^ s ≤ 2 * x.natAbs →
      rem + 1 ≤ wnafWeight w x := by
  intro f; induction f with
  | zero => intro _ _ _ _ _ _ _ h; simp [wnafPrefixCutAux] at h
  | succ f ih =>
    intro pos rem n cut b x s hcut hrem hbn hle hdvd hsz
    cases n with
    | zero => simp [wnafPrefixCutAux] at hcut
    | succ m =>
      have hge := wnafPrefixCutAux_ge w (2 ^ (w - 1)) (2 ^ w) (f + 1) pos rem (m + 1) cut hcut
      have hxne : x ≠ 0 := by
        have : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
        omega
      simp only [wnafPrefixCutAux] at hcut
      by_cases hev : (m + 1) % 2 = 0
      · simp only [show ((m + 1) % 2 == 0) = true by simp [hev], ↓reduceIte] at hcut
        have hge1 := wnafPrefixCutAux_ge w (2 ^ (w - 1)) (2 ^ w) f (pos + 1) rem ((m + 1) / 2) cut hcut
        have hs1 : 1 ≤ s := by omega
        obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hs1
        rw [show 1 + s' = s' + 1 by omega] at hle hdvd hsz
        have hb2 : b % 2 = 0 := by omega
        obtain ⟨k, hk⟩ := hdvd
        rw [pow_succ', mul_assoc] at hk
        have hx2 : x % 2 = 0 := by omega
        have hdvd' : (2 : ℤ) ^ s' ∣ (x / 2 - b / 2) := by
          refine ⟨k, ?_⟩
          have : 2 * (x / 2 - b / 2) = 2 * ((2 : ℤ) ^ s' * k) := by omega
          omega
        have hbn' : (b / 2).natAbs = (m + 1) / 2 := by omega
        have hsz' : 2 ^ s' ≤ 2 * (x / 2).natAbs := by
          have : 2 * (x / 2).natAbs = x.natAbs := by omega
          rw [pow_succ'] at hsz; omega
        rw [wnafWeight_even hw hx2]
        exact ih (pos + 1) rem ((m + 1) / 2) cut (b / 2) (x / 2) s' hcut hrem hbn' (by omega) hdvd' hsz'
      · simp only [show ((m + 1) % 2 == 0) = false by simp [hev], Bool.false_eq_true, ↓reduceIte] at hcut
        have hws : w ≤ s := by omega
        obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hws
        obtain ⟨_, hdvd_q⟩ := wdig_wquot_of_dvd hdvd
        have hbodd : b % 2 ≠ 0 := by omega
        have hxodd : x % 2 ≠ 0 := by
          obtain ⟨k, hk⟩ := hdvd
          have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (w + s') := by
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ w + s' by omega)
            rw [he, show 1 + e = e + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
          obtain ⟨t, ht⟩ := h2dvd
          have : x - b = 2 * (t * k) := by rw [ht] at hk; linarith
          omega
        obtain ⟨hqne, hsz_q⟩ := wquot_size_of_two_mul_ge hw hxodd hsz
        rw [wnafWeight_odd hw hxodd]
        by_cases hr1 : rem ≤ 1
        · have := wnafWeight_pos hw hqne
          omega
        · simp only [hr1, ↓reduceIte] at hcut
          have hqn : (wquot w b).natAbs = (wStepPos (2 ^ (w - 1)) (2 ^ w) (m + 1)).2 := by
            rw [wquot_natAbs_eq_wStepPos hw hbodd, hbn]
          have hih := ih (pos + w) (rem - 1) (wStepPos (2 ^ (w - 1)) (2 ^ w) (m + 1)).2 cut
            (wquot w b) (wquot w x) s' hcut (by omega) hqn (by omega) hdvd_q hsz_q
          omega



-- === §3B. Universal `∀ w ≥ 2, ∀ W ≥ 2` Recursive Prefix-Pruned Forward `w`-NAF Engine (`checkWnafRec_sound`) ===

private theorem keyW_append_singleton (w C : ℕ) (d₀ : ℤ) (pref : List (ℕ × ℤ)) (g : ℕ) (d₁ : ℤ) :
    keyW w C d₀ (pref ++ [(g, d₁)]) = keyWStep w C (keyW w C d₀ pref) g (encWDig w d₁) := by
  simp [keyW, keyWNat, List.map_append, List.foldl_append]

private theorem wRealizes_append_uncapped {w C : ℕ} :
    ∀ {d₀ d₁ : ℤ} {pref rest : List (ℕ × ℤ)} {g : ℕ} {x : ℤ},
      (∀ p ∈ pref, w ≤ p.1 ∧ p.1 < C) →
      w ≤ g → g < C →
      WRealizes w C d₀ (pref ++ (g, d₁) :: rest) x →
      ∃ z, WRealizes w C d₁ rest z ∧ x = wChunkVal d₀ pref + (2 : ℤ) ^ (wChunkTop pref + g) * z := by
  intro d₀ d₁ pref
  induction pref generalizing d₀ with
  | nil =>
    intro rest g x _ hgw hgC hx
    generalize hl : [] ++ (g, d₁) :: rest = l at hx
    cases hx with
    | single => simp at hl
    | step d₀ d₁' g' gr rest' z _ _ _ hmin hz =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨⟨rfl, rfl⟩, rfl⟩
      have hgr : gr = g := by omega
      subst hgr
      exact ⟨z, hz, by simp [wChunkVal, wChunkTop]⟩
  | cons p tl ih =>
    rcases p with ⟨g₀, d'⟩
    intro rest g x hpref hgw hgC hx
    have hp0 := hpref (g₀, d') (List.mem_cons_self ..)
    have htl := fun q hq => hpref q (List.mem_cons_of_mem _ hq)
    generalize hl : ((g₀, d') :: tl) ++ (g, d₁) :: rest = l at hx
    cases hx with
    | single => simp at hl
    | step d₀ d₁' g' gr₀ rest' z₀ _ _ _ hmin hz₀ =>
      simp only [List.cons_append, List.cons.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨⟨rfl, rfl⟩, rfl⟩
      have hgr0 : gr₀ = g₀ := by omega
      subst hgr0
      obtain ⟨z, hz, hz0_eq⟩ := ih htl hgw hgC hz₀
      refine ⟨z, hz, ?_⟩
      rw [hz0_eq, wChunkVal, wChunkTop, pow_add]; ring

/-- **100% Pure-`ℕ` Recursive Prefix-Pruned Forward `w`-NAF Checker (`∀ w ≥ 2, ∀ W ≥ 2`, ZERO `v` Cap!)**:
Applies `wnafPrefixCutAux` at EVERY intermediate depth `wt = 1 .. W - 1` (`23×` speedup on `wNAF_4 W ≤ 3`!)
and verifies multi-chunk carry-isolated compositions via `checkWnafChunksNat`. -/
def checkWnafRec (w W C : ℕ) (tree : RankBst) (upReg upTop : WUpBst) :
    ℕ → ℕ → Bool → Bool → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | rem + 1, curKey, lastPos, neg, mag, top, wt =>
    let H := 2 ^ (w - 1)
    let M := 2 ^ w
    let Q := 2 ^ (w - 2)
    let num := fwdNumNat neg mag
    let vA := twoVal num
    let bmag := stripTwos num
    let okR1 :=
      if !lastPos || neg || mag ≤ 1 then true
      else if bmag ≤ 1 then true
      else match wKeyPosOdd w H M C W bmag with
        | none => true
        | some ky => decide (tree.get ky < tree.get curKey)
    let okGe2 :=
      if W ≤ wt then true
      else match upReg, upTop with
        | .leaf, .leaf => true
        | _, _ =>
          let wb := wnafWeightNatAux H M bmag bmag
          if W ≤ wb then true
          else
            let encB := wnafEncodeNat w H M C neg bmag
            let topB := wnafTopNatAux w H M bmag bmag
            checkWnafChunksNat w W C tree upReg upTop curKey wt (keyWNat w C encB.1 encB.2) wb
              top vA topB (W - wt)
    let okNext :=
      if W ≤ wt then true
      else
        let gCut := match wnafPrefixCutAux w H M bmag 0 W bmag with
          | some cut => vA + cut
          | none => top + C
        let gHi := if gCut ≤ top + w then 0 else min (C - 1) (gCut - 1 - top)
        if gHi < w then true
        else if wt + 1 == W then
          checkRange w gHi fun g =>
            let pw := 2 ^ (top + g)
            checkRange 0 (Q - 1) fun i =>
              let d₁ := 2 * i + 1
              let x := if neg then d₁ * pw - mag else d₁ * pw + mag
              if x ≤ 1 then true
              else
                let y := stripTwos (3 * x + 1)
                if y ≤ 1 then true
                else match wKeyPosOdd w H M C W y with
                  | none => true
                  | some ky => decide (tree.get ky < tree.get (keyWStep w C curKey g (Q + 1 + i)))
        else
          checkRange w gHi fun g =>
            let nt := top + g
            let pw := 2 ^ nt
            wCheckAllDig w fun e dneg dmag =>
              let nxt := snAdd neg mag dneg (dmag * pw)
              checkWnafRec w W C tree upReg upTop rem (keyWStep w C curKey g e) (!dneg) nxt.1 nxt.2 nt (wt + 1)
    okR1 && okGe2 && okNext

/-- Factored `g = C` carry-isolated branch of `checkWnafRec_sound`. -/
private theorem checkWnafRec_sound_cap {w W C : ℕ} (hw : 2 ≤ w) (hW : 2 ≤ W) (hC : 2 * w + 2 ≤ C)
    {tree : RankBst} {upReg upTop : WUpBst}
    {x y v : ℕ} (hstep : 2 ^ v * y = 3 * x + 1) (hy_odd : y % 2 = 1) (hwy : wnafWeight w (y : ℤ) ≤ W)
    {d₀ d₁ : ℤ} {pref tl : List (ℕ × ℤ)} {neg : Bool} {mag : ℕ}
    (hGe2 : (if W ≤ pref.length + 1 then true
      else match upReg, upTop with
        | .leaf, .leaf => true
        | _, _ =>
          if W ≤ wnafWeightNatAux (2 ^ (w - 1)) (2 ^ w) (stripTwos (fwdNumNat neg mag)) (stripTwos (fwdNumNat neg mag)) then true
          else checkWnafChunksNat w W C tree upReg upTop (keyW w C d₀ pref) (pref.length + 1)
            (keyWNat w C (wnafEncodeNat w (2 ^ (w - 1)) (2 ^ w) C neg (stripTwos (fwdNumNat neg mag))).1
              (wnafEncodeNat w (2 ^ (w - 1)) (2 ^ w) C neg (stripTwos (fwdNumNat neg mag))).2)
            (wnafWeightNatAux (2 ^ (w - 1)) (2 ^ w) (stripTwos (fwdNumNat neg mag)) (stripTwos (fwdNumNat neg mag)))
            (wChunkTop pref) (twoVal (fwdNumNat neg mag))
            (wnafTopNatAux w (2 ^ (w - 1)) (2 ^ w) (stripTwos (fwdNumNat neg mag)) (stripTwos (fwdNumNat neg mag)))
            (W - (pref.length + 1))) = true)
    (hup : wAllUpOkNat w W C upReg upTop = true)
    (hx : WRealizes w C d₀ (pref ++ (C, d₁) :: tl) (x : ℤ))
    (hlen : (pref ++ (C, d₁) :: tl).length + 1 ≤ W)
    (hpref : ∀ p ∈ pref, w ≤ p.1 ∧ p.1 < C ∧ wdig w p.2 = p.2 ∧ p.2 % 2 ≠ 0)
    (hval_A : snVal neg mag = wChunkVal d₀ pref) :
    ∃ d₀' rest', WRealizes w C d₀' rest' (y : ℤ) ∧
      rest'.length + 1 ≤ W ∧
      tree.get (keyW w C d₀' rest') < tree.get (keyW w C d₀ (pref ++ (C, d₁) :: tl)) := by
  have hCw : w ≤ C := by omega
  obtain ⟨_, _, _, _, hd₀, hd₀odd, _⟩ := wRealizes_props hw hCw hx
  set A : ℤ := wChunkVal d₀ pref
  set top : ℕ := wChunkTop pref
  set wt : ℕ := pref.length + 1
  obtain ⟨hAne, hAodd, hAtop⟩ := wChunkVal_props hw hd₀ hd₀odd (fun p hp => ⟨(hpref p hp).1, (hpref p hp).2.2⟩)
  have hmag_pos : 1 ≤ mag := by
    by_contra h0; have hm0 : mag = 0 := by omega
    rw [hm0] at hval_A; cases neg <;> simp [snVal] at hval_A <;> exact hAne hval_A.symm
  obtain ⟨hv_eq, hvA1, hvA_le, hbOut_ne, hbOut_odd, hbOut_top, gr, hgrC, z, hz, hzne, h3zodd, hy_eq, hy_wt⟩ :=
    wnaf_syr_carry_isolation hw hC hstep hy_odd (fun q hq => ⟨(hpref q hq).1, (hpref q hq).2.1⟩) hx
  set vA := twoVal (3 * A + 1).natAbs
  set bOut : ℤ := (3 * A + 1) / ((2 ^ vA : ℕ) : ℤ)
  have hnum_val : snVal neg (fwdNumNat neg mag) = 3 * A + 1 := by rw [fwdNumNat_spec neg hmag_pos, hval_A]
  have hnum_nat : fwdNumNat neg mag = (3 * A + 1).natAbs := by rw [← hnum_val, snVal_natAbs]
  have hvA_nat : twoVal (fwdNumNat neg mag) = vA := by rw [hnum_nat]
  have hnum_pos : 0 < fwdNumNat neg mag := by rw [hnum_nat]; exact Int.natAbs_pos.mpr (by omega)
  obtain ⟨hpm_num, hso_num⟩ := twoVal_mul_stripTwos hnum_pos
  have hbOut_sn : snVal neg (stripTwos (fwdNumNat neg mag)) = bOut := by
    dsimp only [bOut]
    rw [← hnum_val, ← hvA_nat]
    have hmul_z : ((2 ^ twoVal (fwdNumNat neg mag) : ℕ) : ℤ) * snVal neg (stripTwos (fwdNumNat neg mag)) =
        snVal neg (fwdNumNat neg mag) := by
      cases neg
      · simp only [snVal, Bool.false_eq_true, ↓reduceIte]; exact_mod_cast hpm_num
      · simp only [snVal, ↓reduceIte, mul_neg]; exact congrArg Neg.neg (by exact_mod_cast hpm_num)
    rw [← hmul_z, Int.mul_ediv_cancel_left _ (by positivity)]
  have hwb_eq : wnafWeightNatAux (2 ^ (w - 1)) (2 ^ w) (stripTwos (fwdNumNat neg mag)) (stripTwos (fwdNumNat neg mag)) =
      wnafWeight w bOut := by
    rw [wnafWeightNatAux_eq hw]
    have : wnafWeight w bOut = wnafWeight w ((stripTwos (fwdNumNat neg mag) : ℕ) : ℤ) := by
      rw [← hbOut_sn]; cases neg <;> simp [snVal, wnafWeight_neg hw]
    rw [this]; rfl
  have htopb_eq : wnafTopNatAux w (2 ^ (w - 1)) (2 ^ w) (stripTwos (fwdNumNat neg mag)) (stripTwos (fwdNumNat neg mag)) =
      wnafTop w bOut := by
    rw [wnafTopNatAux_eq hw]
    have : wnafTop w bOut = wnafTop w ((stripTwos (fwdNumNat neg mag) : ℕ) : ℤ) := by
      rw [← hbOut_sn]; cases neg <;> simp [snVal, wnafTop_neg hw]
    rw [this]; rfl
  have hencb_eq : wnafEncodeNat w (2 ^ (w - 1)) (2 ^ w) C neg (stripTwos (fwdNumNat neg mag)) =
      (encWDig w (wnafEncode w C bOut).1, (wnafEncode w C bOut).2.map (fun p => (p.1, encWDig w p.2))) := by
    rw [wnafEncodeNat_eq hw neg hso_num, hbOut_sn]
  have h3zne : 3 * z ≠ 0 := by omega
  have hwt_3z : 1 ≤ wnafWeight w (3 * z) := wnafWeight_pos hw h3zne
  have hwt_bOut : 1 ≤ wnafWeight w bOut := wnafWeight_pos hw hbOut_ne
  have hnot_geW : ¬ W ≤ wt := by intro hle; simp only [wt, List.length_append, List.length_cons] at hlen hle; omega
  have hnot_geWb : ¬ W ≤ wnafWeight w bOut := by linarith only [hy_wt, hwt_3z, hwy]
  simp only [hnot_geW, ↓reduceIte] at hGe2
  have hck_chunks : checkWnafChunksNat w W C tree upReg upTop
      (keyW w C d₀ pref) wt (keyW w C (wnafEncode w C bOut).1 (wnafEncode w C bOut).2) (wnafWeight w bOut)
      top vA (wnafTop w bOut) (W - wt) = true := by
    have hck_leaf : ∀ (sk sw ok ow pt ps pot : ℕ), checkWnafChunksNat w W C tree .leaf .leaf sk sw ok ow pt ps pot (W - wt) = true := by
      intro sk sw ok ow pt ps pot
      cases hm : W - wt with
      | zero => rfl
      | succ f =>
        simp only [checkWnafChunksNat, WUpBst.allLt, Bool.true_and]
        split_ifs <;> rfl
    cases upReg with
    | leaf =>
      cases upTop with
      | leaf => exact hck_leaf ..
      | node _ _ _ _ =>
        rw [hwb_eq, htopb_eq, hencb_eq, hvA_nat, keyWNat_eq_keyW] at hGe2
        simp only [hnot_geWb, ↓reduceIte] at hGe2; exact hGe2
    | node _ _ _ _ =>
      rw [hwb_eq, htopb_eq, hencb_eq, hvA_nat, keyWNat_eq_keyW] at hGe2
      simp only [hnot_geWb, ↓reduceIte] at hGe2; exact hGe2
  clear hGe2 hwb_eq htopb_eq hencb_eq hbOut_sn hnum_val hnum_nat hvA_nat hpm_num hso_num
  have hz_pos : 0 < z := by
    have hA_lt := wnaf_natAbs_lt hw A
    rw [hAtop] at hA_lt
    change A.natAbs < 2 ^ (top + w - 1) at hA_lt
    have hpow : 2 ^ (top + w - 1) ≤ 2 ^ (top + gr - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2g : 2 * 2 ^ (top + gr - 1) = 2 ^ (top + gr) := by
      have : top + gr = (top + gr - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    have hA_lt_z : (A.natAbs : ℤ) < (2 : ℤ) ^ (top + gr) := by
      have : A.natAbs < 2 ^ (top + gr) := by omega
      exact_mod_cast this
    have hx_sp : (x : ℤ) = A + (2 : ℤ) ^ (top + gr) * z := by
      have h3x : 3 * (x : ℤ) + 1 = ((2 ^ vA : ℕ) : ℤ) * (y : ℤ) := by
        rw [← hv_eq]; exact_mod_cast hstep.symm
      have h2v_b : ((2 ^ vA : ℕ) : ℤ) * bOut = 3 * A + 1 := by
        have hpm := (twoVal_mul_stripTwos (Int.natAbs_pos.mpr (by omega : 3 * A + 1 ≠ 0))).1
        have hdvd : ((2 ^ vA : ℕ) : ℤ) ∣ (3 * A + 1) := Int.natCast_dvd.mpr ⟨stripTwos (3 * A + 1).natAbs, hpm.symm⟩
        exact Int.mul_ediv_cancel' hdvd
      have h2pow : ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (top + gr - vA) = (2 : ℤ) ^ (top + gr) := by
        have : ((2 ^ vA : ℕ) : ℤ) = (2 : ℤ) ^ vA := by push_cast; rfl
        rw [this, ← pow_add, show vA + (top + gr - vA) = top + gr by omega]
      have hmul : 3 * (x : ℤ) + 1 = 3 * (A + (2 : ℤ) ^ (top + gr) * z) + 1 := by
        calc 3 * (x : ℤ) + 1 = ((2 ^ vA : ℕ) : ℤ) * (bOut + (2 : ℤ) ^ (top + gr - vA) * (3 * z)) := by rw [h3x, hy_eq]
          _ = ((2 ^ vA : ℕ) : ℤ) * bOut + (((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (top + gr - vA)) * (3 * z) := by ring
          _ = (3 * A + 1) + (2 : ℤ) ^ (top + gr) * (3 * z) := by rw [h2v_b, h2pow]
          _ = 3 * (A + (2 : ℤ) ^ (top + gr) * z) + 1 := by ring
      linarith only [hmul]
    by_contra hzle
    have hzle1 : z ≤ -1 := by omega
    have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ (top + gr) := by positivity
    have : (2 : ℤ) ^ (top + gr) * z ≤ -((2 : ℤ) ^ (top + gr)) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hzle1 (le_of_lt hpow_pos); linarith only [h1]
    omega
  have hencB := wnafEncode_sound (C := C) hw hbOut_odd
  have hencB_len : (wnafEncode w C bOut).2.length + 1 = wnafWeight w bOut :=
    (wRealizes_props hw hCw hencB).2.2.2.1.symm
  obtain ⟨outD0', outRest', hreal', hrank'⟩ :=
    checkWnafChunksNat_sound hw hW hC hup
      (basePos := 0) (prevTop := top) (prevShift := vA) (prevOutTop := wnafTop w bOut) (gr := gr)
      hck_chunks hz hz_pos rfl hencB_len.symm (by omega) (by omega)
      (by simp only [wt, List.length_append, List.length_cons] at hlen ⊢; omega) (by omega)
      (by simp only [wt, List.length_append, List.length_cons] at hlen ⊢; omega)
      hgrC (by omega) (by omega) hbOut_ne (by simp) hencB
  rw [zero_add, ← hy_eq] at hreal'
  have hlen' : outRest'.length + 1 ≤ W := by
    have := (wRealizes_props hw hCw hreal').2.2.2.1; omega
  exact ⟨outD0', outRest', hreal', hlen', hrank'⟩

/-- **Unified Soundness of `checkWnafRec` (`∀ w ≥ 2, ∀ W ≥ 2`, `C ≥ 2w + 2`, ZERO `v` Cap!)**! -/
theorem checkWnafRec_sound {w W C : ℕ} (hw : 2 ≤ w) (hW : 2 ≤ W) (hC : 2 * w + 2 ≤ C)
    {tree : RankBst} {upReg upTop : WUpBst}
    (hup : wAllUpOkNat w W C upReg upTop = true)
    {x y v : ℕ} (hstep : 2 ^ v * y = 3 * x + 1)
    (hx_odd : x % 2 = 1) (hx_gt : 1 < x) (hy_odd : y % 2 = 1) (hy_gt : 1 < y)
    (hwy : wnafWeight w (y : ℤ) ≤ W) :
    ∀ {rem : ℕ} {d₀ : ℤ} {pref rest : List (ℕ × ℤ)} {lastPos neg : Bool} {mag : ℕ},
      checkWnafRec w W C tree upReg upTop rem
        (keyW w C d₀ pref) lastPos neg mag (wChunkTop pref) (pref.length + 1) = true →
      rest.length + 1 ≤ rem →
      WRealizes w C d₀ (pref ++ rest) (x : ℤ) →
      (pref ++ rest).length + 1 ≤ W →
      (∀ p ∈ pref, w ≤ p.1 ∧ p.1 < C ∧ wdig w p.2 = p.2 ∧ p.2 % 2 ≠ 0) →
      snVal neg mag = wChunkVal d₀ pref →
      lastPos = decide (0 < (match pref.getLast? with | none => d₀ | some p => p.2)) →
      ∃ d₀' rest', WRealizes w C d₀' rest' (y : ℤ) ∧
        rest'.length + 1 ≤ W ∧
        tree.get (keyW w C d₀' rest') < tree.get (keyW w C d₀ (pref ++ rest)) := by
  have hCw : w ≤ C := by omega
  have hH : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
    have : w - 1 = (w - 2) + 1 := by omega
    conv_lhs => rw [this]; rw [pow_succ']
  have hQpos : 1 ≤ 2 ^ (w - 2) := Nat.pow_pos (by decide)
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
  have hy_odd_z : (y : ℤ) % 2 ≠ 0 := by omega
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ hrem; omega
  | succ rem ih =>
    intro d₀ pref rest lastPos neg mag hrec hrem hx hlen hpref hval_A hlastP
    obtain ⟨_, _, _, _, hd₀, hd₀odd, hrest_all⟩ := wRealizes_props hw hCw hx
    set A : ℤ := wChunkVal d₀ pref
    set top : ℕ := wChunkTop pref
    set wt : ℕ := pref.length + 1
    obtain ⟨hAne, hAodd, hAtop⟩ := wChunkVal_props hw hd₀ hd₀odd (fun p hp => ⟨(hpref p hp).1, (hpref p hp).2.2⟩)
    have hmag_pos : 1 ≤ mag := by
      by_contra h0; have hm0 : mag = 0 := by omega
      rw [hm0] at hval_A; cases neg <;> simp [snVal] at hval_A <;> exact hAne hval_A.symm
    simp only [checkWnafRec, Bool.and_eq_true] at hrec
    have hR1 := hrec.1.1
    have hGe2 := hrec.1.2
    have hNext := hrec.2
    clear hrec
    cases rest with
    | nil =>
      clear hGe2 hNext
      rw [List.append_nil] at hx hlen ⊢
      have hx_eq : (x : ℤ) = A := wRealizes_no_cap (fun p hp => ⟨(hpref p hp).1, (hpref p hp).2.1⟩) hx
      have hlast_pos : 0 < (match pref.getLast? with | none => d₀ | some p => p.2) :=
        wRealizes_last_pos hw hCw hx (by omega)
      have hlp_t : lastPos = true := by rw [hlastP]; simp [hlast_pos]
      have hval_x : snVal neg mag = (x : ℤ) := by rw [hval_A, ← hx_eq]
      have hneg_f : neg = false := by
        cases neg with
        | false => rfl
        | true => simp [snVal] at hval_x; omega
      have hmag_x : mag = x := by rw [hneg_f] at hval_x; simp [snVal] at hval_x; exact hval_x
      have hfn_eq : fwdNumNat neg mag = 3 * x + 1 := by rw [hneg_f, hmag_x]; rfl
      rw [hlp_t, hfn_eq, hystr, hneg_f, hmag_x, hky] at hR1
      simp only [Bool.not_true, Bool.false_or, show ¬ x ≤ 1 by omega, show ¬ y ≤ 1 by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hR1
      have henc := wnafEncode_sound (C := C) hw hy_odd_z
      have henc_len : (wnafEncode w C (y : ℤ)).2.length + 1 ≤ W := by
        have := (wRealizes_props hw hCw henc).2.2.2.1; omega
      exact ⟨_, _, henc, henc_len, hR1⟩
    | cons p tl =>
      rcases p with ⟨g, d₁⟩
      have hp1 := hrest_all (g, d₁) (by simp)
      by_cases hgC : g < C
      · clear hR1 hGe2
        obtain ⟨z, hz, hx_decomp⟩ := wRealizes_append_uncapped
          (fun q hq => ⟨(hpref q hq).1, (hpref q hq).2.1⟩) hp1.1 hgC hx
        change (x : ℤ) = A + (2 : ℤ) ^ (top + g) * z at hx_decomp
        obtain ⟨hzne, hzodd, _, _, _, _, _⟩ := wRealizes_props hw hCw hz
        have hnum_val : snVal neg (fwdNumNat neg mag) = 3 * A + 1 := by rw [fwdNumNat_spec neg hmag_pos, hval_A]
        have hnum_nat : fwdNumNat neg mag = (3 * A + 1).natAbs := by rw [← hnum_val, snVal_natAbs]
        set vA := twoVal (3 * A + 1).natAbs
        set bOut : ℤ := (3 * A + 1) / ((2 ^ vA : ℕ) : ℤ)
        have hvA_nat : twoVal (fwdNumNat neg mag) = vA := by rw [hnum_nat]
        have hnum_pos : 0 < fwdNumNat neg mag := by rw [hnum_nat]; exact Int.natAbs_pos.mpr (by omega)
        obtain ⟨hpm_num, hso_num⟩ := twoVal_mul_stripTwos hnum_pos
        have hbOut_sn : snVal neg (stripTwos (fwdNumNat neg mag)) = bOut := by
          dsimp only [bOut]; rw [← hnum_val, ← hvA_nat]
          have hmul_z : ((2 ^ twoVal (fwdNumNat neg mag) : ℕ) : ℤ) * snVal neg (stripTwos (fwdNumNat neg mag)) =
              snVal neg (fwdNumNat neg mag) := by
            cases neg
            · simp only [snVal, Bool.false_eq_true, ↓reduceIte]; exact_mod_cast hpm_num
            · simp only [snVal, ↓reduceIte, mul_neg]; exact congrArg Neg.neg (by exact_mod_cast hpm_num)
          rw [← hmul_z, Int.mul_ediv_cancel_left _ (by positivity)]
        have hbOut_abs : bOut.natAbs = stripTwos (fwdNumNat neg mag) := by rw [← hbOut_sn, snVal_natAbs]
        have hdiv_exact : ((2 ^ vA : ℕ) : ℤ) * bOut = 3 * A + 1 := by
          have hmul_z : ((2 ^ vA : ℕ) : ℤ) * bOut = snVal neg (fwdNumNat neg mag) := by
            rw [← hbOut_sn, ← hvA_nat]
            cases neg
            · simp only [snVal, Bool.false_eq_true, ↓reduceIte]; exact_mod_cast hpm_num
            · simp only [snVal, ↓reduceIte, mul_neg]; exact congrArg Neg.neg (by exact_mod_cast hpm_num)
          rw [hmul_z, hnum_val]
        have hA_lt := wnaf_natAbs_lt hw A
        rw [hAtop] at hA_lt
        change A.natAbs < 2 ^ (top + w - 1) at hA_lt
        have hpow_le : 2 ^ (top + w - 1) ≤ 2 ^ (top + g - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2pow : 2 * 2 ^ (top + g - 1) = 2 ^ (top + g) := by
          have : top + g = (top + g - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ']
        have h2A : 2 * A.natAbs < 2 ^ (top + g) := by omega
        have hz_pos : 1 ≤ z := by
          by_contra hzle
          have hzle1 : z ≤ -1 := by omega
          have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ (top + g) := by positivity
          have hmul : (2 : ℤ) ^ (top + g) * z ≤ -((2 : ℤ) ^ (top + g)) := by
            have := Int.mul_le_mul_of_nonneg_left hzle1 (le_of_lt hpow_pos); linarith only [this]
          have h2Az : 2 * A < (2 : ℤ) ^ (top + g) := by
            have : (2 * A.natAbs : ℤ) < (2 : ℤ) ^ (top + g) := by exact_mod_cast h2A
            omega
          have hx_pos : (0 : ℤ) < x := by omega
          linarith only [hx_decomp, hmul, h2Az, hx_pos, hpow_pos]
        have hrel_of_lt : vA < top + g →
            (y : ℤ) = bOut + (2 : ℤ) ^ (top + g - vA) * (3 * z) ∧ 2 ^ (top + g - vA) ≤ 2 * (y : ℤ).natAbs := by
          intro hvlt
          have h3x1 : (3 * x + 1 : ℤ) = ((2 ^ vA : ℕ) : ℤ) * (bOut + (2 : ℤ) ^ (top + g - vA) * (3 * z)) := by
            have hexp : ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (top + g - vA) = (2 : ℤ) ^ (top + g) := by
              have : ((2 ^ vA : ℕ) : ℤ) = (2 : ℤ) ^ vA := by push_cast; rfl
              rw [this, ← pow_add, show vA + (top + g - vA) = top + g by omega]
            calc (3 * x + 1 : ℤ) = (3 * A + 1) + (2 : ℤ) ^ (top + g) * (3 * z) := by rw [hx_decomp]; ring
              _ = ((2 ^ vA : ℕ) : ℤ) * bOut + ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (top + g - vA) * (3 * z) := by rw [hdiv_exact, hexp]
              _ = ((2 ^ vA : ℕ) : ℤ) * (bOut + (2 : ℤ) ^ (top + g - vA) * (3 * z)) := by ring
          set rhs : ℤ := bOut + (2 : ℤ) ^ (top + g - vA) * (3 * z)
          have hrhs_odd : rhs % 2 ≠ 0 := by
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ top + g - vA by omega)
            have hb_odd : bOut % 2 ≠ 0 := by omega
            dsimp only [rhs]; rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
          have hstep_z : ((2 ^ v : ℕ) : ℤ) * (y : ℤ) = ((2 ^ vA : ℕ) : ℤ) * rhs := by
            have : ((2 ^ v * y : ℕ) : ℤ) = (3 * x + 1 : ℤ) := by exact_mod_cast hstep
            rw [Nat.cast_mul] at this; rw [this, h3x1]
          have hv_eq : v = vA := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show v + 1 ≤ vA by omega)
              have h2eq : (y : ℤ) = (2 : ℤ) ^ (1 + k) * rhs := by
                apply mul_left_cancel₀ (show ((2 ^ v : ℕ) : ℤ) ≠ 0 by positivity)
                have hpow : ((2 ^ vA : ℕ) : ℤ) = ((2 ^ v : ℕ) : ℤ) * (2 : ℤ) ^ (1 + k) := by
                  rw [hk, show v + 1 + k = v + (1 + k) by omega, pow_add]; push_cast; rfl
                rw [hstep_z, hpow]; ring
              rw [show 1 + k = k + 1 by omega, pow_succ', mul_assoc] at h2eq; omega
            · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show vA + 1 ≤ v by omega)
              have h2eq : rhs = (2 : ℤ) ^ (1 + k) * (y : ℤ) := by
                apply mul_left_cancel₀ (show ((2 ^ vA : ℕ) : ℤ) ≠ 0 by positivity)
                have hpow : ((2 ^ v : ℕ) : ℤ) = ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (1 + k) := by
                  rw [hk, show vA + 1 + k = vA + (1 + k) by omega, pow_add]; push_cast; rfl
                rw [← hstep_z, hpow]; ring
              rw [show 1 + k = k + 1 by omega, pow_succ', mul_assoc] at h2eq; omega
          have hy_rhs : (y : ℤ) = rhs := by
            apply mul_left_cancel₀ (show ((2 ^ vA : ℕ) : ℤ) ≠ 0 by positivity)
            rw [hv_eq] at hstep_z; exact hstep_z
          refine ⟨hy_rhs, ?_⟩
          have h2Az : -((2 ^ (top + g) : ℕ) : ℤ) < 2 * A := by
            have : (2 * A.natAbs : ℤ) < ((2 ^ (top + g) : ℕ) : ℤ) := by exact_mod_cast h2A
            omega
          have hx_ge : ((2 ^ (top + g) : ℕ) : ℤ) < 2 * (x : ℤ) := by
            have hzg : (2 : ℤ) ^ (top + g) ≤ (2 : ℤ) ^ (top + g) * z := le_mul_of_one_le_right (by positivity) hz_pos
            have hg_cast : ((2 ^ (top + g) : ℕ) : ℤ) = (2 : ℤ) ^ (top + g) := by push_cast; rfl
            rw [hx_decomp]; linarith only [h2Az, hzg, hg_cast]
          have h3x_nat : 2 ^ (top + g) < 2 ^ vA * y := by
            have : 2 ^ (top + g) < 3 * x + 1 := by exact_mod_cast (by linarith only [hx_ge] : ((2 ^ (top + g) : ℕ) : ℤ) < (3 * x + 1 : ℤ))
            rwa [← hstep, hv_eq] at this
          have hy_gt_p : 2 ^ (top + g - vA) < y := by
            have hmul_lt : 2 ^ vA * 2 ^ (top + g - vA) < 2 ^ vA * y := by
              rw [← pow_add, show vA + (top + g - vA) = top + g by omega]; exact h3x_nat
            exact Nat.lt_of_mul_lt_mul_left hmul_lt
          simp only [Int.natAbs_natCast]; omega
        set gCut := match wnafPrefixCutAux w (2 ^ (w - 1)) (2 ^ w) (stripTwos (fwdNumNat neg mag)) 0 W
            (stripTwos (fwdNumNat neg mag)) with
          | some cut => vA + cut
          | none => top + C
        have hg_lt_gCut : top + g < gCut := by
          dsimp only [gCut]
          cases hcut : wnafPrefixCutAux w (2 ^ (w - 1)) (2 ^ w) (stripTwos (fwdNumNat neg mag)) 0 W
              (stripTwos (fwdNumNat neg mag)) with
          | none => exact Nat.add_lt_add_left hgC top
          | some cut =>
            dsimp only; by_contra hle_cut
            have hle_sum : vA + cut ≤ top + g := Nat.not_lt.mp hle_cut
            have hcut_ge := wnafPrefixCutAux_ge w (2 ^ (w - 1)) (2 ^ w) _ 0 W _ cut hcut
            have hvA_lt : vA < top + g := by omega
            have hcut_le : cut ≤ top + g - vA := by omega
            obtain ⟨hy_rhs, hsz_y⟩ := hrel_of_lt hvA_lt
            have hdvd_y : (2 : ℤ) ^ (top + g - vA) ∣ ((y : ℤ) - bOut) := ⟨3 * z, by linarith only [hy_rhs]⟩
            have hW1 := wnafPrefixCutAux_sound hw _ 0 W _ cut bOut (y : ℤ) (top + g - vA)
              hcut (by omega) hbOut_abs (by omega) hdvd_y hsz_y
            omega
        have hg_le_gHi : g ≤ (if gCut ≤ top + w then 0 else min (C - 1) (gCut - 1 - top)) := by
          split_ifs with hle_tw <;> omega
        have hnot_geW : ¬ W ≤ wt := by simp only [wt, List.length_append, List.length_cons] at hlen ⊢; omega
        rw [hvA_nat] at hNext
        simp only [hnot_geW, ↓reduceIte] at hNext
        change (if (if gCut ≤ top + w then 0 else min (C - 1) (gCut - 1 - top)) < w then true else _) = true at hNext
        simp only [show ¬ (if gCut ≤ top + w then 0 else min (C - 1) (gCut - 1 - top)) < w by omega, ↓reduceIte] at hNext
        by_cases hfin : wt + 1 = W
        · have htl_nil : tl = [] := by
            cases tl with
            | nil => rfl
            | cons _ _ => simp only [wt, List.length_append, List.length_cons] at hlen hfin; omega
          subst htl_nil
          simp only [show (wt + 1 == W) = true by simp [hfin], ↓reduceIte] at hNext
          have hFg := checkRange_sound hNext hp1.1 hg_le_gHi
          have hz_eq : z = d₁ := by simpa [wChunkVal] using wRealizes_no_cap (by simp) hz
          have hd1_pos : 0 < d₁ := by omega
          obtain ⟨_, _, _, hd1_hi, _⟩ := wdig_odd_props hw hp1.2.2.2
          rw [hp1.2.2.1] at hd1_hi
          set i := (d₁.toNat - 1) / 2
          have hd1_nat : ((2 * i + 1 : ℕ) : ℤ) = d₁ := by omega
          have he_d1 : 2 ^ (w - 2) + 1 + i = encWDig w d₁ := by unfold encWDig; omega
          have hFi := checkRange_sound hFg (g := i) (Nat.zero_le _) (by omega)
          have hx_nat : (if neg then (2 * i + 1) * 2 ^ (top + g) - mag else (2 * i + 1) * 2 ^ (top + g) + mag) = x := by
            have hterm : (((2 * i + 1) * 2 ^ (top + g) : ℕ) : ℤ) = (2 : ℤ) ^ (top + g) * d₁ := by
              rw [Nat.cast_mul, Nat.cast_pow, hd1_nat, mul_comm]; norm_num
            rw [hz_eq] at hx_decomp
            cases neg
            · simp only [Bool.false_eq_true, ↓reduceIte]
              simp only [snVal, Bool.false_eq_true, ↓reduceIte] at hval_A
              have : (((2 * i + 1) * 2 ^ (top + g) + mag : ℕ) : ℤ) = (x : ℤ) := by
                rw [Nat.cast_add, hterm, hval_A]; linarith only [hx_decomp]
              exact_mod_cast this
            · simp only [↓reduceIte]
              simp only [snVal, ↓reduceIte] at hval_A
              have : (((2 * i + 1) * 2 ^ (top + g) : ℕ) : ℤ) - (mag : ℤ) = (x : ℤ) := by
                rw [hterm]; linarith only [hx_decomp, hval_A]
              omega
          rw [hx_nat, hystr, hky, he_d1] at hFi
          simp only [show ¬ x ≤ 1 by omega, show ¬ y ≤ 1 by omega, ↓reduceIte, decide_eq_true_eq] at hFi
          have henc := wnafEncode_sound (C := C) hw hy_odd_z
          have henc_len : (wnafEncode w C (y : ℤ)).2.length + 1 ≤ W := by
            have := (wRealizes_props hw hCw henc).2.2.2.1; omega
          refine ⟨_, _, henc, henc_len, ?_⟩
          rw [keyW_append_singleton]; exact hFi
        · simp only [show (wt + 1 == W) = false from beq_false_of_ne hfin, Bool.false_eq_true, ↓reduceIte] at hNext
          have hNg := checkRange_sound hNext hp1.1 hg_le_gHi
          have hNd := wCheckAllDig_sound hw hNg hp1.2.2.1 hp1.2.2.2
          set nxt := snAdd neg mag (decide (d₁ < 0)) (d₁.natAbs * 2 ^ (top + g))
          have hpref' : ∀ q ∈ pref ++ [(g, d₁)], w ≤ q.1 ∧ q.1 < C ∧ wdig w q.2 = q.2 ∧ q.2 % 2 ≠ 0 := by
            intro q hq
            rcases List.mem_append.mp hq with h1 | h2
            · exact hpref q h1
            · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hp1.1, hgC, hp1.2.2⟩
          have hd1_sn : snVal (decide (d₁ < 0)) (d₁.natAbs * 2 ^ (top + g)) = d₁ * (2 : ℤ) ^ (top + g) := by
            by_cases hneg : d₁ < 0
            · simp only [hneg, decide_true, snVal, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
              rw [← neg_mul, show -(d₁.natAbs : ℤ) = d₁ by omega]; norm_num
            · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
              rw [show (d₁.natAbs : ℤ) = d₁ by omega]; norm_num
          have hval_nxt : snVal nxt.1 nxt.2 = wChunkVal d₀ (pref ++ [(g, d₁)]) := by
            have h1 : ∀ (d : ℤ) (l : List (ℕ × ℤ)), wChunkVal d (l ++ [(g, d₁)]) = wChunkVal d l + (2 : ℤ) ^ (wChunkTop l + g) * d₁ := by
              intro d l; induction l generalizing d with
              | nil => simp [wChunkVal, wChunkTop]
              | cons q l' ihl =>
                rcases q with ⟨gq, dq⟩
                simp only [List.cons_append, wChunkVal, wChunkTop, ihl, pow_add]; ring
            rw [snAdd_val, hval_A, hd1_sn, h1]; ring
          have htop_nxt : top + g = wChunkTop (pref ++ [(g, d₁)]) := by
            have h1 : ∀ l : List (ℕ × ℤ), wChunkTop (l ++ [(g, d₁)]) = wChunkTop l + g := by
              intro l; induction l with
              | nil => simp [wChunkTop]
              | cons q l' ihl => simp [wChunkTop, ihl]; omega
            exact (h1 pref).symm
          have hlen_nxt : wt + 1 = (pref ++ [(g, d₁)]).length + 1 := by simp [wt]
          have hkey_nxt : keyWStep w C (keyW w C d₀ pref) g (encWDig w d₁) = keyW w C d₀ (pref ++ [(g, d₁)]) :=
            (keyW_append_singleton w C d₀ pref g d₁).symm
          have hlast_nxt : (!decide (d₁ < 0)) =
              decide (0 < (match (pref ++ [(g, d₁)]).getLast? with | none => d₀ | some q => q.2)) := by
            rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
            have hd1ne : d₁ ≠ 0 := by intro h0; rw [h0] at hp1; exact hp1.2.2.2 (by simp)
            by_cases hneg : d₁ < 0 <;> simp [hneg, show d₁ < 0 → ¬ 0 < d₁ by omega, show ¬ d₁ < 0 → 0 < d₁ by omega]
          rw [hkey_nxt, htop_nxt, hlen_nxt] at hNd
          have hx' : WRealizes w C d₀ ((pref ++ [(g, d₁)]) ++ tl) (x : ℤ) := by simpa [List.append_assoc] using hx
          have hlen' : ((pref ++ [(g, d₁)]) ++ tl).length + 1 ≤ W := by simpa [List.append_assoc] using hlen
          obtain ⟨d₀', rest', hr', hl', hlt'⟩ :=
            ih hNd (by simp at hrem; omega) hx' hlen' hpref' hval_nxt hlast_nxt
          exact ⟨d₀', rest', hr', hl', by simpa [List.append_assoc] using hlt'⟩
      · clear hR1 hNext
        have hg_eq : g = C := by omega
        subst g
        exact checkWnafRec_sound_cap hw hW hC hstep hy_odd hwy hGe2 hup hx hlen hpref hval_A

/-- **Top-Level Soundness of `checkWnafRec` (`∀ w ≥ 2, ∀ W ≥ 2, C ≥ 2w + 2`, ZERO `v` Cap!)**. -/
theorem checkWnafRec_all_sound {w W C : ℕ} (hw : 2 ≤ w) (hW : 2 ≤ W) (hC : 2 * w + 2 ≤ C)
    {tree : RankBst} {upReg upTop : WUpBst}
    (hup : wAllUpOkNat w W C upReg upTop = true)
    (hroots : wCheckAllDig w (fun e₀ neg mag => checkWnafRec w W C tree upReg upTop W e₀ (!neg) neg mag 0 1) = true) :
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
  obtain ⟨_, _, _, _, hd₀, hd₀odd, _⟩ := wRealizes_props hw hCw hx
  have hroot := wCheckAllDig_sound hw hroots hd₀ hd₀odd
  have hd0_sn : snVal (decide (d₀ < 0)) d₀.natAbs = d₀ := by
    by_cases hneg : d₀ < 0
    · simp only [hneg, decide_true, snVal, ↓reduceIte]; omega
    · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte]; omega
  have hlast_0 : (!decide (d₀ < 0)) = decide (0 < d₀) := by
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hd₀odd; simp at hd₀odd
    by_cases hneg : d₀ < 0 <;> simp [hneg, show d₀ < 0 → ¬ 0 < d₀ by omega, show ¬ d₀ < 0 → 0 < d₀ by omega]
  exact checkWnafRec_sound hw hW hC hup hstep hx_odd hx_gt hy_odd hy_gt hwy
    (pref := []) (rest := rest) hroot hlen hx hlen (by simp) (by simpa [wChunkVal] using hd0_sn) hlast_0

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

/-! ## §3C. Pure Analytical Forward Carry-Dynamics Theory (`∀ w ≥ 2`): Exact Sharp `2w + 1` No-Splitting Law, `100%`-Capped Strict Growth, & Formal Abstract Cycle Obstruction Engine -/

section ForwardCarryDynamicsTheory

private theorem wnafEncodeAux_two_pow_mul {w C : ℕ} (hw : 2 ≤ w) :
    ∀ (e gap f : ℕ) (y : ℤ), ((2 : ℤ) ^ e * y).natAbs ≤ f → y % 2 ≠ 0 →
      wnafEncodeAux w C f gap ((2 : ℤ) ^ e * y) =
        (min (gap + e) C, wdig w y) :: wnafEncodeAux w C (wquot w y).natAbs w (wquot w y) := by
  intro e; induction e with
  | zero =>
    intro gap f y hf hyodd
    have hyne : y ≠ 0 := by intro h0; rw [h0] at hyodd; simp at hyodd
    simp only [pow_zero, one_mul] at hf ⊢
    cases f with
    | zero => omega
    | succ f' =>
      simp only [wnafEncodeAux, hyne, hyodd, ↓reduceIte, add_zero]
      congr 1
      have hqlt := wquot_natAbs_lt hw hyodd
      exact wnafEncodeAux_eq hw (by omega) le_rfl
  | succ e ih =>
    intro gap f y hf hyodd
    have hyne : y ≠ 0 := by intro h0; rw [h0] at hyodd; simp at hyodd
    have hmul_ne : (2 : ℤ) ^ (e + 1) * y ≠ 0 := mul_ne_zero (by positivity) hyne
    have hmul_abs : ((2 : ℤ) ^ (e + 1) * y).natAbs = 2 * ((2 : ℤ) ^ e * y).natAbs := by
      rw [pow_succ', mul_assoc, Int.natAbs_mul]; rfl
    have h1 : 1 ≤ ((2 : ℤ) ^ e * y).natAbs := Int.natAbs_pos.mpr (mul_ne_zero (by positivity) hyne)
    cases f with
    | zero => omega
    | succ f' =>
      have hev : ((2 : ℤ) ^ (e + 1) * y) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
      have hdiv : ((2 : ℤ) ^ (e + 1) * y) / 2 = (2 : ℤ) ^ e * y := by
        rw [pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
      simp only [wnafEncodeAux, hmul_ne, hev, ↓reduceIte, hdiv]
      rw [ih (gap + 1) f' y (by omega) hyodd, show gap + 1 + e = gap + (e + 1) by omega]

/-- **Uniqueness of Canonical `w`-NAF Encoding**: `WRealizes w C d₀ rest x → wnafEncode w C x = (d₀, rest)`. -/
theorem wnafEncode_unique {w C : ℕ} (hw : 2 ≤ w) (hCw : w ≤ C) {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}
    (h : WRealizes w C d₀ rest x) : wnafEncode w C x = (d₀, rest) := by
  induction h with
  | single d₀ hd hodd =>
    have hq : wquot w d₀ = 0 := wquot_of_wdig_eq w hd
    unfold wnafEncode
    rw [hd, hq, wnafEncodeAux_zero]
  | step d₀ d₁ g gr rest y hd hodd hgr hcap hy ih =>
    obtain ⟨hyne, hyodd, hydig, _, _, _, _⟩ := wRealizes_props hw hCw hy
    have hpow : (2 : ℤ) ^ gr = ((2 ^ w : ℕ) : ℤ) * (2 : ℤ) ^ (gr - w) := by
      have : ((2 ^ w : ℕ) : ℤ) = (2 : ℤ) ^ w := by push_cast; rfl
      rw [this, ← pow_add, show w + (gr - w) = gr by omega]
    have hx_odd : (d₀ + (2 : ℤ) ^ gr * y) % 2 ≠ 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ gr by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
    have hx_dig : wdig w (d₀ + (2 : ℤ) ^ gr * y) = d₀ := by
      rw [hpow, mul_assoc, wdig_add_mul, hd]
    have hx_q : wquot w (d₀ + (2 : ℤ) ^ gr * y) = (2 : ℤ) ^ (gr - w) * y := by
      rw [hpow, mul_assoc, wquot_add_mul, wquot_of_wdig_eq w hd, zero_add]
    have hq_le : ((2 : ℤ) ^ (gr - w) * y).natAbs ≤ (d₀ + (2 : ℤ) ^ gr * y).natAbs := by
      have hlt := wquot_natAbs_lt hw hx_odd
      rw [hx_q] at hlt; omega
    unfold wnafEncode
    rw [hx_dig, hx_q, wnafEncodeAux_two_pow_mul hw (gr - w) w (d₀ + (2 : ℤ) ^ gr * y).natAbs y hq_le hyodd]
    rw [show w + (gr - w) = gr by omega, hcap, hydig]
    have hih : wnafEncodeAux w C (wquot w y).natAbs w (wquot w y) = rest := by
      unfold wnafEncode at ih
      exact (wnafEncodeAux_eq hw le_rfl (by have := wquot_natAbs_lt hw hyodd; omega)).trans (Prod.mk.inj ih).2
    rw [hih]

/-- Every gap `p.1` in a `WRealizes` expansion is bounded above by `wnafTop w x`. -/
theorem wRealizes_gap_le_wnafTop {w C : ℕ} (hw : 2 ≤ w) (hCw : w ≤ C) {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}
    (h : WRealizes w C d₀ rest x) : ∀ p ∈ rest, p.1 ≤ wnafTop w x := by
  induction h with
  | single _ _ _ => intro p hp; simp at hp
  | step d₀ d₁ g gr rest y hd hodd hgr hcap hy ih =>
    obtain ⟨hyne, _, _, _, _, _, _⟩ := wRealizes_props hw hCw hy
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
    have htop0 : wnafTop w d₀ = 0 := wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd)
    have htop := (wnaf_isolation hw hdne hyne (g := gr) (by omega)).2.2
    rw [htop]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · subst hcap; exact le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _)
    · exact le_trans (ih p hp') (Nat.le_add_left _ _)

/-- **Single-Digit `3 * d` Top & Weight Bound (`∀ w ≥ 2`)**:
For EVERY `w ≥ 2` and EVERY odd `w`-NAF digit `d`, `wnafTop w (3 * d) ≤ w` AND `wnafWeight w (3 * d) ≤ 2`! -/
theorem wnaf_mul3_digit_top_le_w {w : ℕ} (hw : 2 ≤ w) {d : ℤ} (hd : wdig w d = d) (hodd : d % 2 ≠ 0) :
    wnafTop w (3 * d) ≤ w ∧ wnafWeight w (3 * d) ≤ 2 := by
  obtain ⟨_, _, _, _, hdabs⟩ := wdig_odd_props hw hodd
  rw [hd] at hdabs
  have h3odd : (3 * d) % 2 ≠ 0 := by omega
  obtain ⟨_, _, _, _, h3dabs⟩ := wdig_odd_props hw h3odd
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have : w = (w - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hdecomp := wdig_add_mul_wquot w (3 * d)
  have hq_le1 : (wquot w (3 * d)).natAbs ≤ 1 := by
    have hmul : 2 ^ w * (wquot w (3 * d)).natAbs ≤ (3 * d).natAbs + (wdig w (3 * d)).natAbs := by
      have h1 : (((2 ^ w : ℕ) : ℤ) * wquot w (3 * d)).natAbs = 2 ^ w * (wquot w (3 * d)).natAbs := by
        rw [Int.natAbs_mul]; rfl
      rw [← h1, show ((2 ^ w : ℕ) : ℤ) * wquot w (3 * d) = 3 * d - wdig w (3 * d) by linarith]
      omega
    have h3abs : (3 * d).natAbs = 3 * d.natAbs := by rw [Int.natAbs_mul]; rfl
    have hlt : 2 ^ w * (wquot w (3 * d)).natAbs < 2 ^ w * 2 := by omega
    have := Nat.lt_of_mul_lt_mul_left hlt; omega
  by_cases hq0 : wquot w (3 * d) = 0
  · rw [wnafTop_odd_zero h3odd hq0, wnafWeight_odd hw h3odd, hq0, wnafWeight_zero]
    exact ⟨Nat.zero_le _, by decide⟩
  · have hqpm : wquot w (3 * d) = 1 ∨ wquot w (3 * d) = -1 := by omega
    have h2w1 : 2 ≤ 2 ^ (w - 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have hq_dig : wdig w (wquot w (3 * d)) = wquot w (3 * d) :=
      wdig_eq_self_of_bounds hw (by rcases hqpm with h | h <;> rw [h] <;> omega)
        (by rcases hqpm with h | h <;> rw [h] <;> omega)
    have hq_odd : wquot w (3 * d) % 2 ≠ 0 := by rcases hqpm with h | h <;> rw [h] <;> decide
    have hq_qq : wquot w (wquot w (3 * d)) = 0 := wquot_of_wdig_eq w hq_dig
    rw [wnafTop_odd_ne hw h3odd hq0, wnafTop_odd_zero hq_odd hq_qq, add_zero,
      wnafWeight_odd hw h3odd, wnafWeight_odd hw hq_odd, hq_qq, wnafWeight_zero]
    exact ⟨le_rfl, le_rfl⟩

/-- **EXACT SHARP UNIVERSAL `∀ w ≥ 2, ∀ C ≥ 2w + 1` WEIGHT-`≤ 2` `3x`-NO-SPLITTING THEOREM**:
For EVERY width `w ≥ 2`, EVERY cap `C ≥ 2 * w + 1`, and EVERY uncapped odd `w`-NAF chunk `A` of weight `≤ 2`,
multiplying by `3` NEVER creates a gap `≥ C`: EVERY gap in `(wnafEncode w C (3 * A)).2` is strictly `< C`! -/
theorem wnaf_mul3_weight_le_two_no_split {w C : ℕ} (hw : 2 ≤ w) (hC : 2 * w + 1 ≤ C)
    {d₀ : ℤ} {rest : List (ℕ × ℤ)} {A : ℤ}
    (hA : WRealizes w C d₀ rest A) (hlen : rest.length + 1 ≤ 2) (huncap : ∀ p ∈ rest, p.1 < C) :
    ∀ p ∈ (wnafEncode w C (3 * A)).2, p.1 < C := by
  have hCw : w ≤ C := by omega
  obtain ⟨_, hAodd, _, _, hd₀, hd₀odd, hrest_p⟩ := wRealizes_props hw hCw hA
  have h3odd : (3 * A) % 2 ≠ 0 := by omega
  have henc3 := wnafEncode_sound (C := C) hw h3odd
  cases rest with
  | nil =>
    have hA_eq : A = d₀ := wRealizes_no_cap (by simp) hA
    rw [hA_eq] at henc3 ⊢
    have htop := (wnaf_mul3_digit_top_le_w hw hd₀ hd₀odd).1
    intro p hp
    have := wRealizes_gap_le_wnafTop hw hCw henc3 p hp
    omega
  | cons q tl =>
    cases tl with
    | cons _ _ => simp at hlen
    | nil =>
      rcases q with ⟨g, d₁⟩
      have hp := hrest_p (g, d₁) (List.mem_cons_self ..)
      dsimp only at hp
      have hgC : g < C := huncap (g, d₁) (List.mem_cons_self ..)
      have hA_eq : A = d₀ + (2 : ℤ) ^ g * d₁ := by
        have := wRealizes_no_cap (by simp [hp.1, hgC]) hA
        simpa [wChunkVal] using this
      have h3d0_odd : (3 * d₀) % 2 ≠ 0 := by omega
      have h3d1_odd : (3 * d₁) % 2 ≠ 0 := by omega
      have h3d0_top := (wnaf_mul3_digit_top_le_w hw hd₀ hd₀odd).1
      have h3d1_top := (wnaf_mul3_digit_top_le_w hw hp.2.2.1 hp.2.2.2).1
      by_cases hge2w : 2 * w ≤ g
      · have hcat := wRealizes_concat hw hCw (wnafEncode_sound (C := C) hw h3d0_odd)
          (wnafEncode_sound (C := C) hw h3d1_odd) (g_real := g - wnafTop w (3 * d₀)) (by omega)
        have hsum : 3 * d₀ + (2 : ℤ) ^ (wnafTop w (3 * d₀) + (g - wnafTop w (3 * d₀))) * (3 * d₁) = 3 * A := by
          rw [show wnafTop w (3 * d₀) + (g - wnafTop w (3 * d₀)) = g by omega, hA_eq]; ring
        rw [hsum] at hcat
        have huniq := wnafEncode_unique hw hCw hcat
        rw [huniq]; intro p hpmem
        rcases List.mem_append.mp hpmem with h1 | h2
        · have := wRealizes_gap_le_wnafTop hw hCw (wnafEncode_sound (C := C) hw h3d0_odd) p h1; omega
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
          · have := wRealizes_gap_le_wnafTop hw hCw (wnafEncode_sound (C := C) hw h3d1_odd) p h3; omega
      · -- `w ≤ g ≤ 2 * w - 1`: prove NO gap of `3 * A` can reach `2 * w + 1` (hence `< C`)!
        intro p hpmem
        by_contra hgeC
        have hsplit := wSplitFirst_spec (w := w) (C := C) (wRealizes_props hw hCw henc3).2.2.2.2.2.2
        cases hsp : wSplitFirst C (wnafEncode w C (3 * A)).2 with
        | mk pref opt =>
          rw [hsp] at hsplit; dsimp only at hsplit
          cases opt with
          | none =>
            rw [hsplit.2] at hpmem
            have hlt := (hsplit.1 p hpmem).2.1
            omega
          | some r =>
            rcases r with ⟨d_hi, tl_hi⟩
            have hrest_eq := hsplit.2.1
            have hpref_lt : ∀ q ∈ pref, q.1 < C := fun q hq => (hsplit.1 q hq).2.1
            rw [hrest_eq] at henc3
            have hpref_props : ∀ q ∈ pref, w ≤ q.1 ∧ q.1 < C := fun q hq =>
              ⟨((wRealizes_props hw hCw henc3).2.2.2.2.2.2 q (List.mem_append_left _ hq)).1, hpref_lt q hq⟩
            obtain ⟨gr, hgrC, V, hV, h3A_decomp⟩ := wRealizes_split hpref_props henc3
            obtain ⟨hVne, hVodd, _, _, _, _, _⟩ := wRealizes_props hw hCw hV
            set U : ℤ := wChunkVal (wnafEncode w C (3 * A)).1 pref
            have hU_props := wChunkVal_props hw (wRealizes_props hw hCw henc3).2.2.2.2.1
              (wRealizes_props hw hCw henc3).2.2.2.2.2.1
              (fun q hq => ⟨(hpref_props q hq).1, ((wRealizes_props hw hCw henc3).2.2.2.2.2.2 q (List.mem_append_left _ hq)).2.2⟩)
            -- Show `wChunkTop pref = 0` (`pref = []`), because `|3 * A| < 2^(3*w)` forces `wnafTop w (3 * A) ≤ 3 * w - 1`!
            obtain ⟨_, _, _, _, hd0abs⟩ := wdig_odd_props hw hd₀odd; rw [hd₀] at hd0abs
            obtain ⟨_, _, _, _, hd1abs⟩ := wdig_odd_props hw hp.2.2.2; rw [hp.2.2.1] at hd1abs
            have h3A_abs : (3 * A).natAbs ≤ 2 ^ (3 * w) := by
              have h1 : (3 * A).natAbs ≤ 3 * d₀.natAbs + 2 ^ g * (3 * d₁.natAbs) := by
                have hc : 3 * A = 3 * d₀ + (2 : ℤ) ^ g * (3 * d₁) := by rw [hA_eq]; ring
                rw [hc]
                have htri := Int.natAbs_add_le (3 * d₀) ((2 : ℤ) ^ g * (3 * d₁))
                have hm1 : (3 * d₀).natAbs = 3 * d₀.natAbs := by rw [Int.natAbs_mul]; rfl
                have hm2 : ((2 : ℤ) ^ g * (3 * d₁)).natAbs = 2 ^ g * (3 * d₁.natAbs) := by
                  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul]; rfl
                omega
              have h2g_le : 2 ^ g ≤ 2 ^ (2 * w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              have hmul_p : 2 ^ (2 * w - 1) * 2 ^ (w - 1) = 2 ^ (3 * w - 2) := by
                rw [← pow_add]; congr 1; omega
              have h4mul : 4 * 2 ^ (3 * w - 2) = 2 ^ (3 * w) := by
                rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
              have h2w1_le : 4 * 2 ^ (w - 1) ≤ 2 ^ (3 * w - 2) := by
                rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have : 2 ^ g * (3 * d₁.natAbs) ≤ 3 * (2 ^ (2 * w - 1) * 2 ^ (w - 1)) := by
                have := Nat.mul_le_mul h2g_le (show 3 * d₁.natAbs ≤ 3 * 2 ^ (w - 1) by omega)
                linarith only [this]
              omega
            have htop_3A : wnafTop w (3 * A) ≤ 3 * w := wnafTop_le_of_natAbs_le hw h3A_abs
            have htop_decomp : wnafTop w (3 * A) = wChunkTop pref + gr + wnafTop w V := by
              have hU_top := hU_props.2.2
              have hiso := (wnaf_isolation hw hU_props.1 hVne (g := wChunkTop pref + gr) (by omega)).2.2
              rw [← h3A_decomp] at hiso; exact hiso
            have hpref_top_lt : wChunkTop pref < w := by omega
            have hpref_nil : pref = [] := by
              cases pref with
              | nil => rfl
              | cons q0 _ =>
                have hq0 := (hpref_props q0 (List.mem_cons_self ..)).1
                simp [wChunkTop] at hpref_top_lt; omega
            subst hpref_nil
            simp only [wChunkTop, zero_add] at h3A_decomp htop_decomp
            have hU_abs : U.natAbs < 2 ^ (w - 1) := by
              have := (wdig_odd_props hw (wRealizes_props hw hCw henc3).2.2.2.2.2.1).2.2.2.2
              rw [(wRealizes_props hw hCw henc3).2.2.2.2.1] at this
              simpa [U, wChunkVal] using this
            have hdiff : (3 * d₀ - U) + (2 : ℤ) ^ g * (3 * d₁) = (2 : ℤ) ^ gr * V := by
              have hc : 3 * A = 3 * d₀ + (2 : ℤ) ^ g * (3 * d₁) := by rw [hA_eq]; ring
              linarith only [hc, h3A_decomp]
            have h2w_eq : 2 ^ (w + 1) = 4 * 2 ^ (w - 1) := by
              rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
            have hdiff_lt : (3 * d₀ - U).natAbs < 2 ^ (w + 1) := by
              have htri := Int.natAbs_add_le (3 * d₀) (-U)
              rw [Int.natAbs_neg, Int.natAbs_mul] at htri
              have : (3 * d₀ - U).natAbs ≤ 3 * d₀.natAbs + U.natAbs := by simpa [sub_eq_add_neg] using htri
              omega
            have hdvd_g : (2 : ℤ) ^ g ∣ (3 * d₀ - U) := by
              refine ⟨(2 : ℤ) ^ (gr - g) * V - 3 * d₁, ?_⟩
              have hexp : (2 : ℤ) ^ g * (2 : ℤ) ^ (gr - g) = (2 : ℤ) ^ gr := by
                rw [← pow_add, show g + (gr - g) = gr by omega]
              rw [mul_sub, ← mul_assoc, hexp]; linarith only [hdiff]
            by_cases hgw1 : w + 1 ≤ g
            · have h2g_ge : 2 ^ (w + 1) ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) hgw1
              have hzero : 3 * d₀ - U = 0 := by
                obtain ⟨k, hk⟩ := hdvd_g
                by_contra hne
                have hk1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr (by intro h0; rw [h0, mul_zero] at hk; exact hne hk)
                have habs : (3 * d₀ - U).natAbs = 2 ^ g * k.natAbs := by
                  rw [hk, Int.natAbs_mul, Int.natAbs_pow]; rfl
                have : 2 ^ g ≤ 2 ^ g * k.natAbs := Nat.le_mul_of_pos_right _ hk1
                omega
              rw [hzero, zero_add] at hdiff
              have hdiv_3d1 : 3 * d₁ = (2 : ℤ) ^ (gr - g) * V := by
                apply mul_left_cancel₀ (show (2 : ℤ) ^ g ≠ 0 by positivity)
                rw [hdiff, ← mul_assoc, ← pow_add, show g + (gr - g) = gr by omega]
              obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ gr - g by omega)
              rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at hdiv_3d1
              omega
            · have hgw : g = w := by omega
              subst g
              obtain ⟨k, hk⟩ := hdvd_g
              have h2w_2 : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ']
              have hk_le : k.natAbs ≤ 1 := by
                have habs : (3 * d₀ - U).natAbs = 2 ^ w * k.natAbs := by
                  rw [hk, Int.natAbs_mul, Int.natAbs_pow]; rfl
                have hlt : 2 ^ w * k.natAbs < 2 ^ w * 2 := by omega
                have := Nat.lt_of_mul_lt_mul_left hlt; omega
              have hred : k + 3 * d₁ = (2 : ℤ) ^ (gr - w) * V := by
                apply mul_left_cancel₀ (show (2 : ℤ) ^ w ≠ 0 by positivity)
                calc (2 : ℤ) ^ w * (k + 3 * d₁) = (3 * d₀ - U) + (2 : ℤ) ^ w * (3 * d₁) := by rw [hk]; ring
                  _ = (2 : ℤ) ^ gr * V := hdiff
                  _ = (2 : ℤ) ^ w * ((2 : ℤ) ^ (gr - w) * V) := by rw [← mul_assoc, ← pow_add, show w + (gr - w) = gr by omega]
              have hge_w1 : w + 1 ≤ gr - w := by omega
              have hpow_ge : 2 ^ (w + 1) ≤ 2 ^ (gr - w) := Nat.pow_le_pow_right (by decide) hge_w1
              have hV1 : 1 ≤ V.natAbs := Int.natAbs_pos.mpr hVne
              have hrhs_ge : 2 ^ (w + 1) ≤ (k + 3 * d₁).natAbs := by
                have habs : (k + 3 * d₁).natAbs = 2 ^ (gr - w) * V.natAbs := by
                  rw [hred, Int.natAbs_mul, Int.natAbs_pow]; rfl
                have : 2 ^ (gr - w) ≤ 2 ^ (gr - w) * V.natAbs := Nat.le_mul_of_pos_right _ hV1
                omega
              have hlhs_lt : (k + 3 * d₁).natAbs < 2 ^ (w + 1) := by
                have htri := Int.natAbs_add_le k (3 * d₁)
                rw [Int.natAbs_mul] at htri
                have : (k + 3 * d₁).natAbs ≤ k.natAbs + 3 * d₁.natAbs := by simpa using htri
                omega
              omega

/-- **EXACT SHARPNESS OF `2 * w + 1` FOR EVERY `w ≥ 2`**:
For EVERY `w ≥ 2`, `A := (2^(2*w) - 1) / 3` satisfies `wnafWeight w (A : ℤ) = 2`, `3 * A = 2^(2*w) - 1`,
and `wnafEncode w (2 * w) (3 * A : ℤ) = (-1, [(2 * w, 1)])` (attaining gap `2 * w` exactly!)! -/
theorem wnaf_mul3_weight_le_two_sharp_2w {w : ℕ} (hw : 2 ≤ w) :
    let A : ℕ := (2 ^ (2 * w) - 1) / 3
    3 * A = 2 ^ (2 * w) - 1 ∧
    wnafWeight w (A : ℤ) = 2 ∧
    wnafEncode w (2 * w) ((3 * A : ℕ) : ℤ) = (-1, [(2 * w, 1)]) := by
  have h2w1 : 2 ≤ 2 ^ (w - 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have h2w_eq : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have : w = (w - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h4w : 2 ^ (2 * w) = 4 ^ w := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  have hmod3 : 4 ^ w % 3 = 1 := by
    have : 4 ^ w % 3 = (4 % 3) ^ w % 3 := Nat.pow_mod 4 w 3
    simpa using this
  have h2_2w_ge : 4 ≤ 2 ^ (2 * w) := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have h3A : 3 * ((2 ^ (2 * w) - 1) / 3) = 2 ^ (2 * w) - 1 := by omega
  have h2w_sq : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← pow_add, show w + w = 2 * w by omega]
  have hprod : (2 ^ w - 1) * (2 ^ w + 1) = 2 ^ (2 * w) - 1 := by
    rw [h2w_sq]
    have h1 : 1 ≤ 2 ^ w := by omega
    have h2 : 1 ≤ 2 ^ w * 2 ^ w := by nlinarith
    zify [h1, h2]; ring
  have hwt_A : wnafWeight w ((((2 ^ (2 * w) - 1) / 3 : ℕ) : ℤ)) = 2 := by
    have hmod_w : 2 ^ w % 3 = 1 ∨ 2 ^ w % 3 = 2 := by
      have hsq1 : (2 ^ w * 2 ^ w) % 3 = 1 := by rw [← h2w_sq, h4w]; exact hmod3
      have hne0 : 2 ^ w % 3 ≠ 0 := by
        intro h0; rw [Nat.mul_mod, h0] at hsq1; simp at hsq1
      have hlt3 : 2 ^ w % 3 < 3 := Nat.mod_lt _ (by decide)
      omega
    rcases hmod_w with h1 | h2
    · set a := (2 ^ w - 1) / 3
      have ha3 : 3 * a = 2 ^ w - 1 := by omega
      have ha_odd : a % 2 = 1 := by omega
      have ha_lt : a < 2 ^ (w - 1) := by omega
      have hA_eq : (((2 ^ (2 * w) - 1) / 3 : ℕ) : ℤ) = (a : ℤ) + (2 : ℤ) ^ w * (a : ℤ) := by
        have hnat : (2 ^ (2 * w) - 1) / 3 = a + 2 ^ w * a := by
          have : 3 * (a + 2 ^ w * a) = 2 ^ (2 * w) - 1 := by
            calc 3 * (a + 2 ^ w * a) = (3 * a) * (2 ^ w + 1) := by ring
              _ = (2 ^ w - 1) * (2 ^ w + 1) := by rw [ha3]
              _ = 2 ^ (2 * w) - 1 := hprod
          omega
        rw [hnat]; push_cast; ring
      have ha_dig : wdig w (a : ℤ) = (a : ℤ) := wdig_eq_self_of_bounds hw (by omega) (by omega)
      have ha_q : wquot w (a : ℤ) = 0 := wquot_of_wdig_eq w ha_dig
      have ha_top : wnafTop w (a : ℤ) = 0 := wnafTop_odd_zero (by omega) ha_q
      have ha_wt : wnafWeight w (a : ℤ) = 1 := by rw [wnafWeight_odd hw (by omega), ha_q, wnafWeight_zero]
      rw [hA_eq, (wnaf_isolation hw (by omega : (a : ℤ) ≠ 0) (by omega : (a : ℤ) ≠ 0) (g := w) (by omega)).2.1, ha_wt]
    · set a := (2 ^ w + 1) / 3
      have ha3 : 3 * a = 2 ^ w + 1 := by omega
      have ha_odd : a % 2 = 1 := by omega
      have ha_lt : a < 2 ^ (w - 1) := by omega
      have hA_eq : (((2 ^ (2 * w) - 1) / 3 : ℕ) : ℤ) = -(a : ℤ) + (2 : ℤ) ^ w * (a : ℤ) := by
        have hnat : (2 ^ (2 * w) - 1) / 3 + a = 2 ^ w * a := by
          have : 3 * ((2 ^ (2 * w) - 1) / 3 + a) = 3 * (2 ^ w * a) := by
            calc 3 * ((2 ^ (2 * w) - 1) / 3 + a) = (2 ^ (2 * w) - 1) + 3 * a := by omega
              _ = (2 ^ w - 1) * (2 ^ w + 1) + (2 ^ w + 1) := by rw [← hprod, ha3]
              _ = 2 ^ w * (2 ^ w + 1) := by
                zify [show 1 ≤ 2 ^ w by omega]; ring
              _ = 3 * (2 ^ w * a) := by rw [← ha3]; ring
          omega
        have hz : (((2 ^ (2 * w) - 1) / 3 + a : ℕ) : ℤ) = ((2 ^ w * a : ℕ) : ℤ) := by exact_mod_cast hnat
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hz; linarith only [hz]
      have ha_dig : wdig w (a : ℤ) = (a : ℤ) := wdig_eq_self_of_bounds hw (by omega) (by omega)
      have ha_q : wquot w (a : ℤ) = 0 := wquot_of_wdig_eq w ha_dig
      have ha_wt : wnafWeight w (a : ℤ) = 1 := by rw [wnafWeight_odd hw (by omega), ha_q, wnafWeight_zero]
      have hna_dig : wdig w (-(a : ℤ)) = -(a : ℤ) := wdig_eq_self_of_bounds hw (by omega) (by omega)
      have hna_q : wquot w (-(a : ℤ)) = 0 := wquot_of_wdig_eq w hna_dig
      have hna_top : wnafTop w (-(a : ℤ)) = 0 := wnafTop_odd_zero (by omega) hna_q
      have hna_wt : wnafWeight w (-(a : ℤ)) = 1 := by rw [wnafWeight_odd hw (by omega), hna_q, wnafWeight_zero]
      rw [hA_eq, (wnaf_isolation hw (by omega : -(a : ℤ) ≠ 0) (by omega : (a : ℤ) ≠ 0) (g := w) (by omega)).2.1, hna_wt, ha_wt]
  refine ⟨h3A, hwt_A, ?_⟩
  have hcast : ((3 * ((2 ^ (2 * w) - 1) / 3) : ℕ) : ℤ) = (-1 : ℤ) + (2 : ℤ) ^ (2 * w) * 1 := by
    rw [h3A]; zify [show 1 ≤ 2 ^ (2 * w) by omega]; ring
  rw [hcast]
  have hm1_dig : wdig w (-1 : ℤ) = -1 := wdig_eq_self_of_bounds hw (by omega) (by omega)
  have h1_dig : wdig w (1 : ℤ) = 1 := wdig_eq_self_of_bounds hw (by omega) (by omega)
  have hreal : WRealizes w (2 * w) (-1) [(2 * w, 1)] ((-1 : ℤ) + (2 : ℤ) ^ (2 * w) * 1) :=
    WRealizes.step (-1) 1 (2 * w) (2 * w) [] 1 hm1_dig (by decide) (by omega) (by simp)
      (WRealizes.single 1 h1_dig (by decide))
  exact wnafEncode_unique hw (by omega) hreal

/-- **Universal `∀ w ≥ 2, ∀ C ≥ 2w + 2` `100%`-Capped `W = 2` Strict Tripling Theorem**:
Every `100%`-capped `W = 2` Syracuse transition strictly triples the top digit (`d₁' = 3 * d₁ > d₁`),
so NO `100%`-capped `W = 2` cycle can EVER exist for ANY `w ≥ 2, C ≥ 2 * w + 2`! -/
theorem wnaf_w2_capped_top_digit_strict_tripling {w C : ℕ} (hw : 2 ≤ w) (hC : 2 * w + 2 ≤ C)
    {x y v : ℕ} {d₀ d₁ d₀' d₁' : ℤ}
    (hstep : 2 ^ v * y = 3 * x + 1) (hx_gt : 1 < x) (hy_odd : y % 2 = 1)
    (hx : WRealizes w C d₀ [(C, d₁)] (x : ℤ)) (hy : WRealizes w C d₀' [(C, d₁')] (y : ℤ)) :
    0 < d₁ ∧ d₁' = 3 * d₁ ∧ d₁ < d₁' := by
  have hCw : w ≤ C := by omega
  have hd1_pos : 0 < d₁ := by simpa using wRealizes_last_pos hw hCw hx (by omega)
  have hwy : wnafWeight w (y : ℤ) = 2 := (wRealizes_props hw hCw hy).2.2.2.1
  have hx' : WRealizes w C d₀ ([] ++ (C, d₁) :: []) (x : ℤ) := hx
  obtain ⟨_, _, _, hbOut_ne, hbOut_odd, hbOut_top, gr, hgrC, z, hz, _, _, hy_eq, hy_wt⟩ :=
    wnaf_syr_carry_isolation hw hC hstep hy_odd (by simp) hx'
  have hz_eq : z = d₁ := by simpa [wChunkVal] using wRealizes_no_cap (by simp) hz
  rw [hz_eq] at hy_eq hy_wt
  simp only [wChunkVal, wChunkTop, zero_add] at hy_eq hy_wt hbOut_top hbOut_ne hbOut_odd
  set vA := twoVal (3 * d₀ + 1).natAbs
  set bOut : ℤ := (3 * d₀ + 1) / ((2 ^ vA : ℕ) : ℤ)
  change bOut ≠ 0 at hbOut_ne
  change bOut % 2 ≠ 0 at hbOut_odd
  have hwb1 : wnafWeight w bOut = 1 := by
    have := wnafWeight_pos hw hbOut_ne; have := wnafWeight_pos hw (by omega : 3 * d₁ ≠ 0); omega
  have hwU1 : wnafWeight w (3 * d₁) = 1 := by
    have := wnafWeight_pos hw hbOut_ne; have := wnafWeight_pos hw (by omega : 3 * d₁ ≠ 0); omega
  have hqU : wquot w (3 * d₁) = 0 := by
    by_contra hqne; have := wnafWeight_odd hw (by omega : (3 * d₁) % 2 ≠ 0); have := wnafWeight_pos hw hqne; omega
  have hwdU : wdig w (3 * d₁) = 3 * d₁ := by have := wdig_add_mul_wquot w (3 * d₁); rw [hqU, mul_zero, add_zero] at this; exact this
  have hencB := wnafEncode_sound (C := C) hw hbOut_odd
  have hencB_nil : (wnafEncode w C bOut).2 = [] := by
    have := (wRealizes_props hw hCw hencB).2.2.2.1; rw [hwb1] at this
    exact List.eq_nil_of_length_eq_zero (Nat.succ_injective this.symm)
  rw [hencB_nil] at hencB
  have hcat := wRealizes_concat hw hCw hencB (WRealizes.single (3 * d₁) hwdU (by omega)) (g_real := gr - vA - wnafTop w bOut) (by omega)
  rw [List.nil_append, show wnafTop w bOut + (gr - vA - wnafTop w bOut) = gr - vA by omega, ← hy_eq] at hcat
  have hu1 := wnafEncode_unique hw hCw hy
  have hu2 := wnafEncode_unique hw hCw hcat
  rw [hu1] at hu2
  have hd1'_eq : d₁' = 3 * d₁ := by injection hu2 with _ h2; injection h2 with h3 _; exact (Prod.mk.inj h3).2
  exact ⟨hd1_pos, hd1'_eq, by omega⟩

-- === Exact Formal Abstract Quotient `WAbstractStep` & Obstruction Cycle Engine ===

/-- Exact sound capped `WRealizes` abstract transition relation on `(d₀, rest)` states of weight `≤ W`. -/
def WAbstractStep (w W C : ℕ) (u v : ℤ × List (ℕ × ℤ)) : Prop :=
  ∃ x : ℕ, x % 2 = 1 ∧ 1 < x ∧ 1 < syracuseStep x ∧
    WRealizes w C u.1 u.2 (x : ℤ) ∧ u.2.length + 1 ≤ W ∧
    WRealizes w C v.1 v.2 (syracuseStep x : ℤ) ∧ v.2.length + 1 ≤ W

/-- Existence of a strict Lyapunov rank function `r` on the capped `(w, W, C)` quotient. -/
def HasStrictRank (w W C : ℕ) : Prop :=
  ∃ r : ℤ × List (ℕ × ℤ) → ℕ, ∀ u v, WAbstractStep w W C u v → r v < r u

/-- Existence of a bounded (`≤ M`) strict Lyapunov rank function on the capped `(w, W, C)` quotient. -/
def HasBoundedStrictRank (w W C M : ℕ) : Prop :=
  ∃ r : ℤ × List (ℕ × ℤ) → ℕ, (∀ u, r u ≤ M) ∧ ∀ u v, WAbstractStep w W C u v → r v < r u

/-- Pure-`ℕ` verifier for a concrete cyclic obstruction witness `xs` in `WAbstractStep w W C`. -/
def checkWAbstractCycleAux (w W C : ℕ) (first : ℕ) : List ℕ → Bool
  | [] => false
  | [x] =>
    let y := syracuseStep x
    decide (x % 2 = 1) && decide (1 < x) && decide (1 < y) &&
    decide (wnafWeight w (x : ℤ) ≤ W) && decide (wnafWeight w (y : ℤ) ≤ W) &&
    decide (wnafEncode w C (y : ℤ) = wnafEncode w C (first : ℤ))
  | x :: nx :: tl =>
    let y := syracuseStep x
    decide (x % 2 = 1) && decide (1 < x) && decide (1 < y) &&
    decide (wnafWeight w (x : ℤ) ≤ W) && decide (wnafWeight w (y : ℤ) ≤ W) &&
    decide (wnafEncode w C (y : ℤ) = wnafEncode w C (nx : ℤ)) &&
    checkWAbstractCycleAux w W C first (nx :: tl)

def checkWAbstractCycle (w W C : ℕ) : List ℕ → Bool
  | [] => false
  | x :: tl => checkWAbstractCycleAux w W C x (x :: tl)

private theorem checkWAbstractCycleAux_sound {w W C : ℕ} (hw : 2 ≤ w) (hCw : w ≤ C)
    {r : ℤ × List (ℕ × ℤ) → ℕ} (hr : ∀ u v, WAbstractStep w W C u v → r v < r u) (first : ℕ) :
    ∀ (l : List ℕ), checkWAbstractCycleAux w W C first l = true →
      match l with
      | [] => False
      | x :: _ => r (wnafEncode w C (first : ℤ)) < r (wnafEncode w C (x : ℤ)) := by
  intro l; induction l with
  | nil => intro h; simp [checkWAbstractCycleAux] at h
  | cons x tl ih =>
    cases tl with
    | nil =>
      intro h
      simp only [checkWAbstractCycleAux, Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 := h.1.1.1.1.1; have h2 := h.1.1.1.1.2; have h3 := h.1.1.1.2
      have h4 := h.1.1.2; have h5 := h.1.2; have h6 := h.2
      have hx_r := wnafEncode_sound (C := C) hw (by omega : (x : ℤ) % 2 ≠ 0)
      have hy_odd := syracuseStep_mod_two x
      have hy_r := wnafEncode_sound (C := C) hw (by omega : (syracuseStep x : ℤ) % 2 ≠ 0)
      have hstep : WAbstractStep w W C (wnafEncode w C (x : ℤ)) (wnafEncode w C (syracuseStep x : ℤ)) :=
        ⟨x, h1, h2, h3, hx_r, by have := (wRealizes_props hw hCw hx_r).2.2.2.1; omega,
          hy_r, by have := (wRealizes_props hw hCw hy_r).2.2.2.1; omega⟩
      have hlt := hr _ _ hstep
      rwa [h6] at hlt
    | cons nx tl' =>
      intro h
      simp only [checkWAbstractCycleAux, Bool.and_eq_true, decide_eq_true_eq] at h
      have hih := ih h.2
      have h1 := h.1.1.1.1.1.1; have h2 := h.1.1.1.1.1.2; have h3 := h.1.1.1.1.2
      have h4 := h.1.1.1.2; have h5 := h.1.1.2; have h6 := h.1.2
      have hx_r := wnafEncode_sound (C := C) hw (by omega : (x : ℤ) % 2 ≠ 0)
      have hy_odd := syracuseStep_mod_two x
      have hy_r := wnafEncode_sound (C := C) hw (by omega : (syracuseStep x : ℤ) % 2 ≠ 0)
      have hstep : WAbstractStep w W C (wnafEncode w C (x : ℤ)) (wnafEncode w C (syracuseStep x : ℤ)) :=
        ⟨x, h1, h2, h3, hx_r, by have := (wRealizes_props hw hCw hx_r).2.2.2.1; omega,
          hy_r, by have := (wRealizes_props hw hCw hy_r).2.2.2.1; omega⟩
      have hlt := hr _ _ hstep
      rw [h6] at hlt
      exact lt_trans hih hlt

/-- **Soundness of Abstract Cycle Obstruction Checker**:
If `checkWAbstractCycle w W C xs = true`, then **NO strict rank function exists** (`¬ HasStrictRank w W C`)! -/
theorem no_strict_rank_of_checkWAbstractCycle {w W C : ℕ} (hw : 2 ≤ w) (hCw : w ≤ C)
    {xs : List ℕ} (h : checkWAbstractCycle w W C xs = true) : ¬ HasStrictRank w W C := by
  rintro ⟨r, hr⟩
  cases xs with
  | nil => simp [checkWAbstractCycle] at h
  | cons x tl =>
    have hlt := checkWAbstractCycleAux_sound hw hCw hr x (x :: tl) h
    exact Nat.lt_irrefl _ hlt

/-- **The Universal `29`-Integer `1,729 → 2,051` Cap-Collapse Obstruction Cycle**:
Starts at `1,729 = 1 + 27 · 2^6`, tracks `26` exact Syracuse steps through `1,367 → 2,051 = 3 + 2^{11}`
(gap `11` in `wNAF_4` / `wNAF_3`, gap `9` in `wNAF_2`), then closes via `4,099 = 3 + 2^{12} → 6,149 ≡ 12,293 = 5 + 3 · 2^{12} → 2,305 = 1 + 9 · 2^8 → 1,729`! -/
def obsCycle29 : List ℕ :=
  [1729, 1297, 973, 365, 137, 103, 155, 233, 175, 263, 395, 593, 445, 167,
   251, 377, 283, 425, 319, 479, 719, 1079, 1619, 2429, 911, 1367,
   4099, 12293, 2305]

private theorem obs_w4_W3_C10_ok : checkWAbstractCycle 4 3 10 obsCycle29 = true := by exact rfl
private theorem obs_w4_W3_C11_ok : checkWAbstractCycle 4 3 11 obsCycle29 = true := by exact rfl
private theorem obs_w3_W4_C8_ok : checkWAbstractCycle 3 4 8 obsCycle29 = true := by exact rfl
private theorem obs_w2_W6_C6_ok : checkWAbstractCycle 2 6 6 obsCycle29 = true := by exact rfl
private theorem obs_w2_W6_C7_ok : checkWAbstractCycle 2 6 7 obsCycle29 = true := by exact rfl
private theorem obs_w2_W6_C8_ok : checkWAbstractCycle 2 6 8 obsCycle29 = true := by exact rfl
private theorem obs_w2_W6_C9_ok : checkWAbstractCycle 2 6 9 obsCycle29 = true := by exact rfl

/-- **Universal `29`-Cycle Cap-Obstruction Theorem (All 3 Forward Families Simultaneously!)**:
The single `29`-integer list `obsCycle29` (`1,729 → 2,051 = 3 + 2^{11}`) proves `¬ HasStrictRank` for:
- `wNAF_4 W ≤ 3` at BOTH `C = 10` AND `C = 11`!
- `wNAF_3 W ≤ 4` at `C = 8`!
- `wNAF_2 W ≤ 6` at ALL FOUR caps `C ∈ {6, 7, 8, 9}`! -/
theorem wnaf_universal_29_cycle_cap_obstructions :
    ¬ HasStrictRank 4 3 10 ∧ ¬ HasStrictRank 4 3 11 ∧
    ¬ HasStrictRank 3 4 8 ∧
    ¬ HasStrictRank 2 6 6 ∧ ¬ HasStrictRank 2 6 7 ∧ ¬ HasStrictRank 2 6 8 ∧ ¬ HasStrictRank 2 6 9 :=
  ⟨no_strict_rank_of_checkWAbstractCycle (by decide) (by decide) obs_w4_W3_C10_ok,
   no_strict_rank_of_checkWAbstractCycle (by decide) (by decide) obs_w4_W3_C11_ok,
   no_strict_rank_of_checkWAbstractCycle (by decide) (by decide) obs_w3_W4_C8_ok,
   no_strict_rank_of_checkWAbstractCycle (by decide) (by decide) obs_w2_W6_C6_ok,
   no_strict_rank_of_checkWAbstractCycle (by decide) (by decide) obs_w2_W6_C7_ok,
   no_strict_rank_of_checkWAbstractCycle (by decide) (by decide) obs_w2_W6_C8_ok,
   no_strict_rank_of_checkWAbstractCycle (by decide) (by decide) obs_w2_W6_C9_ok⟩

/-- Convert a sound `RankBst` DAG checker into an explicit `HasBoundedStrictRank w W C M` witness. -/
theorem hasBoundedStrictRank_of_step {w W C M : ℕ} (hw : 2 ≤ w) (hCw : w ≤ C)
    {tree : RankBst} (hmax : tree.maxLe M = true)
    (hstep : ∀ {x y v : ℕ} {d₀ : ℤ} {rest : List (ℕ × ℤ)},
      2 ^ v * y = 3 * x + 1 → x % 2 = 1 → 1 < x → y % 2 = 1 → 1 < y →
      WRealizes w C d₀ rest (x : ℤ) → rest.length + 1 ≤ W → wnafWeight w (y : ℤ) ≤ W →
      ∃ d₀' rest', WRealizes w C d₀' rest' (y : ℤ) ∧ rest'.length + 1 ≤ W ∧
        tree.get (keyW w C d₀' rest') < tree.get (keyW w C d₀ rest)) :
    HasBoundedStrictRank w W C M := by
  refine ⟨fun u => tree.get (keyW w C u.1 u.2), fun u => RankBst.get_le_of_maxLe hmax _, ?_⟩
  rintro ⟨d₀, rest⟩ ⟨d₀', rest'⟩ ⟨x, hodd, hxgt, hygt, hrx, hlenx, hry, hleny⟩
  have hyodd := syracuseStep_mod_two x
  have hwy : wnafWeight w (syracuseStep x : ℤ) ≤ W := by
    have := (wRealizes_props hw hCw hry).2.2.2.1; omega
  obtain ⟨d₀'', rest'', hry'', _, hlt⟩ :=
    hstep (syracuseVal_mul_syracuseStep x) hodd hxgt hyodd hygt hrx hlenx hwy
  have hu1 := wnafEncode_unique hw hCw hry
  have hu2 := wnafEncode_unique hw hCw hry''
  rw [hu1] at hu2
  rcases Prod.mk.inj hu2 with ⟨rfl, rfl⟩
  exact hlt

end ForwardCarryDynamicsTheory


/-! ## §4. Sharp Cap-Transition Phase Boundary on `wNAF_4 W ≤ 3` (`C = 10, 11` Obstruction vs `C = 12` ZERO-`v`-Cap Strict DAG + Dual-Direction Exact Minimax `= 61 @ 8,705 & 34,821 → 1`!) -/

section CapTransitionAndTwoZeroVCapFrontiers

-- wnaf4W3: w=4 W=3 C=12 (ZERO v-cap!) | nz=4704 ed=5706 max=60 upReg=94 upTop=47 visits=11520
private def wnaf4W3Tree_L_L_L : RankBst := (.node 6729 5 (.node 411 6 (.node 242 3 (.node 160 3 (.node 122 14 (.node 98 6 (.node 88 41 (.node 86 5 (.node 8 4 (.node 6 1 .leaf .leaf) .leaf) (.node 87 39 .leaf .leaf)) (.node 96 8 (.node 95 6 (.node 89 11 .leaf .leaf) .leaf) (.node 97 10 .leaf .leaf))) (.node 113 33 (.node 106 46 (.node 105 13 (.node 104 9 .leaf .leaf) .leaf) (.node 107 6 .leaf .leaf)) (.node 115 7 (.node 114 20 .leaf .leaf) (.node 116 9 .leaf .leaf)))) (.node 141 3 (.node 132 18 (.node 125 3 (.node 124 7 (.node 123 8 .leaf .leaf) .leaf) (.node 131 19 .leaf .leaf)) (.node 134 3 (.node 133 6 .leaf .leaf) (.node 140 55 .leaf .leaf))) (.node 151 3 (.node 149 19 (.node 143 3 (.node 142 3 .leaf .leaf) .leaf) (.node 150 3 .leaf .leaf)) (.node 158 4 (.node 152 3 .leaf .leaf) (.node 159 3 .leaf .leaf))))) (.node 204 54 (.node 185 9 (.node 170 35 (.node 168 8 (.node 167 3 (.node 161 3 .leaf .leaf) .leaf) (.node 169 2 .leaf .leaf)) (.node 178 29 (.node 177 32 (.node 176 40 .leaf .leaf) .leaf) (.node 179 16 .leaf .leaf))) (.node 195 18 (.node 188 16 (.node 187 10 (.node 186 13 .leaf .leaf) .leaf) (.node 194 14 .leaf .leaf)) (.node 197 7 (.node 196 7 .leaf .leaf) (.node 203 21 .leaf .leaf)))) (.node 223 3 (.node 214 4 (.node 212 9 (.node 206 3 (.node 205 4 .leaf .leaf) .leaf) (.node 213 18 .leaf .leaf)) (.node 221 19 (.node 215 3 .leaf .leaf) (.node 222 3 .leaf .leaf))) (.node 233 3 (.node 231 3 (.node 230 4 (.node 224 3 .leaf .leaf) .leaf) (.node 232 3 .leaf .leaf)) (.node 240 3 (.node 239 4 .leaf .leaf) (.node 241 3 .leaf .leaf)))))) (.node 329 4 (.node 286 17 (.node 267 37 (.node 257 4 (.node 250 5 (.node 249 3 (.node 248 1 .leaf .leaf) .leaf) (.node 251 40 .leaf .leaf)) (.node 260 40 (.node 259 10 (.node 258 3 .leaf .leaf) .leaf) (.node 266 4 .leaf .leaf))) (.node 277 17 (.node 275 38 (.node 269 23 (.node 268 10 .leaf .leaf) .leaf) (.node 276 37 .leaf .leaf)) (.node 284 38 (.node 278 23 .leaf .leaf) (.node 285 13 .leaf .leaf)))) (.node 305 3 (.node 296 3 (.node 294 5 (.node 293 14 (.node 287 4 .leaf .leaf) .leaf) (.node 295 6 .leaf .leaf)) (.node 303 3 (.node 302 6 .leaf .leaf) (.node 304 3 .leaf .leaf))) (.node 320 4 (.node 313 3 (.node 312 3 (.node 311 4 .leaf .leaf) .leaf) (.node 314 3 .leaf .leaf)) (.node 322 3 (.node 321 3 .leaf .leaf) (.node 323 3 .leaf .leaf))))) (.node 368 3 (.node 349 17 (.node 339 37 (.node 332 23 (.node 331 10 (.node 330 37 .leaf .leaf) .leaf) (.node 338 38 .leaf .leaf)) (.node 347 38 (.node 341 23 (.node 340 17 .leaf .leaf) .leaf) (.node 348 13 .leaf .leaf))) (.node 359 3 (.node 357 5 (.node 356 14 (.node 350 4 .leaf .leaf) .leaf) (.node 358 6 .leaf .leaf)) (.node 366 3 (.node 365 6 .leaf .leaf) (.node 367 3 .leaf .leaf)))) (.node 392 4 (.node 383 4 (.node 376 3 (.node 375 3 (.node 374 4 .leaf .leaf) .leaf) (.node 377 3 .leaf .leaf)) (.node 385 3 (.node 384 3 .leaf .leaf) (.node 386 3 .leaf .leaf))) (.node 402 3 (.node 395 3 (.node 394 3 (.node 393 3 .leaf .leaf) .leaf) (.node 401 4 .leaf .leaf)) (.node 404 3 (.node 403 3 .leaf .leaf) (.node 410 2 .leaf .leaf))))))) (.node 582 6 (.node 493 39 (.node 455 9 (.node 431 40 (.node 421 34 (.node 419 7 (.node 413 1 (.node 412 5 .leaf .leaf) .leaf) (.node 420 42 .leaf .leaf)) (.node 429 42 (.node 428 7 (.node 422 16 .leaf .leaf) .leaf) (.node 430 5 .leaf .leaf))) (.node 446 43 (.node 439 15 (.node 438 8 (.node 437 43 .leaf .leaf) .leaf) (.node 440 21 .leaf .leaf)) (.node 448 15 (.node 447 8 .leaf .leaf) (.node 449 40 .leaf .leaf)))) (.node 474 5 (.node 465 37 (.node 458 10 (.node 457 51 (.node 456 54 .leaf .leaf) .leaf) (.node 464 9 .leaf .leaf)) (.node 467 23 (.node 466 10 .leaf .leaf) (.node 473 55 .leaf .leaf))) (.node 484 3 (.node 482 38 (.node 476 4 (.node 475 3 .leaf .leaf) .leaf) (.node 483 3 .leaf .leaf)) (.node 491 5 (.node 485 3 .leaf .leaf) (.node 492 6 .leaf .leaf))))) (.node 537 8 (.node 518 7 (.node 503 1 (.node 501 6 (.node 500 2 (.node 494 9 .leaf .leaf) .leaf) (.node 502 5 .leaf .leaf)) (.node 511 34 (.node 510 42 (.node 509 7 .leaf .leaf) .leaf) (.node 512 16 .leaf .leaf))) (.node 528 8 (.node 521 40 (.node 520 5 (.node 519 42 .leaf .leaf) .leaf) (.node 527 43 .leaf .leaf)) (.node 530 21 (.node 529 15 .leaf .leaf) (.node 536 43 .leaf .leaf)))) (.node 556 10 (.node 547 51 (.node 545 9 (.node 539 40 (.node 538 15 .leaf .leaf) .leaf) (.node 546 54 .leaf .leaf)) (.node 554 9 (.node 548 10 .leaf .leaf) (.node 555 37 .leaf .leaf))) (.node 566 4 (.node 564 5 (.node 563 55 (.node 557 23 .leaf .leaf) .leaf) (.node 565 3 .leaf .leaf)) (.node 575 4 (.node 573 1 .leaf .leaf) (.node 581 5 .leaf .leaf)))))) (.node 664 22 (.node 626 43 (.node 602 16 (.node 592 5 (.node 590 2 (.node 584 9 (.node 583 39 .leaf .leaf) .leaf) (.node 591 6 .leaf .leaf)) (.node 600 42 (.node 599 7 (.node 593 1 .leaf .leaf) .leaf) (.node 601 34 .leaf .leaf))) (.node 617 43 (.node 610 5 (.node 609 42 (.node 608 7 .leaf .leaf) .leaf) (.node 611 40 .leaf .leaf)) (.node 619 15 (.node 618 8 .leaf .leaf) (.node 620 21 .leaf .leaf)))) (.node 645 37 (.node 636 54 (.node 629 40 (.node 628 15 (.node 627 8 .leaf .leaf) .leaf) (.node 635 9 .leaf .leaf)) (.node 638 10 (.node 637 51 .leaf .leaf) (.node 644 55 .leaf .leaf))) (.node 655 8 (.node 653 3 (.node 647 23 (.node 646 10 .leaf .leaf) .leaf) (.node 654 40 .leaf .leaf)) (.node 662 10 (.node 656 9 .leaf .leaf) (.node 663 30 .leaf .leaf))))) (.node 6648 51 (.node 683 40 (.node 674 11 (.node 672 42 (.node 671 36 (.node 665 45 .leaf .leaf) .leaf) (.node 673 51 .leaf .leaf)) (.node 681 42 (.node 680 12 .leaf .leaf) (.node 682 10 .leaf .leaf))) (.node 707 1 (.node 691 1 (.node 690 54 (.node 689 26 .leaf .leaf) .leaf) (.node 698 19 .leaf .leaf)) (.node 725 1 (.node 716 1 .leaf .leaf) (.node 6647 31 .leaf .leaf)))) (.node 6667 4 (.node 6658 4 (.node 6656 18 (.node 6650 2 (.node 6649 5 .leaf .leaf) .leaf) (.node 6657 25 .leaf .leaf)) (.node 6665 21 (.node 6659 2 .leaf .leaf) (.node 6666 4 .leaf .leaf))) (.node 6701 1 (.node 6683 5 (.node 6674 8 (.node 6668 3 .leaf .leaf) .leaf) (.node 6692 2 .leaf .leaf)) (.node 6719 1 (.node 6710 1 .leaf .leaf) (.node 6728 15 .leaf .leaf)))))))) (.node 7469 6 (.node 7025 1 (.node 6892 4 (.node 6800 1 (.node 6749 2 (.node 6739 4 (.node 6737 18 (.node 6731 4 (.node 6730 4 .leaf .leaf) .leaf) (.node 6738 49 .leaf .leaf)) (.node 6747 4 (.node 6746 8 (.node 6740 2 .leaf .leaf) .leaf) (.node 6748 1 .leaf .leaf))) (.node 6764 1 (.node 6757 1 (.node 6756 1 (.node 6755 2 .leaf .leaf) .leaf) (.node 6758 1 .leaf .leaf)) (.node 6782 1 (.node 6773 1 .leaf .leaf) (.node 6791 1 .leaf .leaf)))) (.node 6827 14 (.node 6818 45 (.node 6811 46 (.node 6810 5 (.node 6809 3 .leaf .leaf) .leaf) (.node 6812 2 .leaf .leaf)) (.node 6820 29 (.node 6819 8 .leaf .leaf) (.node 6821 16 .leaf .leaf))) (.node 6872 1 (.node 6854 1 (.node 6845 2 (.node 6836 14 .leaf .leaf) .leaf) (.node 6863 1 .leaf .leaf)) (.node 6890 28 (.node 6881 1 .leaf .leaf) (.node 6891 30 .leaf .leaf))))) (.node 6982 1 (.node 6944 1 (.node 6902 3 (.node 6900 7 (.node 6899 14 (.node 6893 7 .leaf .leaf) .leaf) (.node 6901 3 .leaf .leaf)) (.node 6926 1 (.node 6917 5 (.node 6908 7 .leaf .leaf) .leaf) (.node 6935 1 .leaf .leaf))) (.node 6973 51 (.node 6971 43 (.node 6962 1 (.node 6953 1 .leaf .leaf) .leaf) (.node 6972 8 .leaf .leaf)) (.node 6980 43 (.node 6974 3 .leaf .leaf) (.node 6981 18 .leaf .leaf)))) (.node 7001 1 (.node 6992 2 (.node 6990 5 (.node 6989 55 (.node 6983 6 .leaf .leaf) .leaf) (.node 6991 1 .leaf .leaf)) (.node 6999 1 (.node 6998 1 .leaf .leaf) (.node 7000 1 .leaf .leaf))) (.node 7016 1 (.node 7009 1 (.node 7008 1 (.node 7007 1 .leaf .leaf) .leaf) (.node 7010 1 .leaf .leaf)) (.node 7018 1 (.node 7017 1 .leaf .leaf) (.node 7019 1 .leaf .leaf)))))) (.node 7160 1 (.node 7064 3 (.node 7045 1 (.node 7035 1 (.node 7028 1 (.node 7027 1 (.node 7026 1 .leaf .leaf) .leaf) (.node 7034 1 .leaf .leaf)) (.node 7043 1 (.node 7037 1 (.node 7036 1 .leaf .leaf) .leaf) (.node 7044 1 .leaf .leaf))) (.node 7055 3 (.node 7053 13 (.node 7052 24 (.node 7046 1 .leaf .leaf) .leaf) (.node 7054 2 .leaf .leaf)) (.node 7062 4 (.node 7061 48 .leaf .leaf) (.node 7063 1 .leaf .leaf)))) (.node 7124 1 (.node 7088 1 (.node 7072 1 (.node 7071 3 (.node 7070 3 .leaf .leaf) .leaf) (.node 7079 1 .leaf .leaf)) (.node 7106 1 (.node 7097 1 .leaf .leaf) (.node 7115 1 .leaf .leaf))) (.node 7142 17 (.node 7135 2 (.node 7134 11 (.node 7133 15 .leaf .leaf) .leaf) (.node 7136 21 .leaf .leaf)) (.node 7144 2 (.node 7143 23 .leaf .leaf) (.node 7151 48 .leaf .leaf))))) (.node 7277 1 (.node 7217 21 (.node 7205 1 (.node 7187 1 (.node 7178 1 (.node 7169 1 .leaf .leaf) .leaf) (.node 7196 1 .leaf .leaf)) (.node 7215 52 (.node 7214 13 .leaf .leaf) (.node 7216 20 .leaf .leaf))) (.node 7241 1 (.node 7225 2 (.node 7224 2 (.node 7223 46 .leaf .leaf) .leaf) (.node 7232 3 .leaf .leaf)) (.node 7259 1 (.node 7250 1 .leaf .leaf) (.node 7268 1 .leaf .leaf)))) (.node 7388 2 (.node 7379 5 (.node 7377 15 (.node 7376 12 (.node 7286 1 .leaf .leaf) .leaf) (.node 7378 53 .leaf .leaf)) (.node 7386 4 (.node 7385 25 .leaf .leaf) (.node 7387 4 .leaf .leaf))) (.node 7460 16 (.node 7458 10 (.node 7457 44 (.node 7394 6 .leaf .leaf) .leaf) (.node 7459 22 .leaf .leaf)) (.node 7467 13 (.node 7466 6 .leaf .leaf) (.node 7468 10 .leaf .leaf))))))) (.node 7889 1 (.node 7664 1 (.node 7556 1 (.node 7502 1 (.node 7484 33 (.node 7477 1 (.node 7476 13 (.node 7475 9 .leaf .leaf) .leaf) (.node 7478 16 .leaf .leaf)) (.node 7487 1 (.node 7486 1 (.node 7485 1 .leaf .leaf) .leaf) (.node 7493 1 .leaf .leaf))) (.node 7539 5 (.node 7529 1 (.node 7520 1 (.node 7511 1 .leaf .leaf) .leaf) (.node 7538 11 .leaf .leaf)) (.node 7541 1 (.node 7540 1 .leaf .leaf) (.node 7547 45 .leaf .leaf)))) (.node 7621 1 (.node 7601 1 (.node 7583 1 (.node 7574 1 (.node 7565 1 .leaf .leaf) .leaf) (.node 7592 1 .leaf .leaf)) (.node 7619 9 (.node 7610 1 .leaf .leaf) (.node 7620 13 .leaf .leaf))) (.node 7631 1 (.node 7629 1 (.node 7628 4 (.node 7622 16 .leaf .leaf) .leaf) (.node 7630 1 .leaf .leaf)) (.node 7646 1 (.node 7637 1 .leaf .leaf) (.node 7655 1 .leaf .leaf))))) (.node 7790 48 (.node 7736 1 (.node 7701 18 (.node 7691 1 (.node 7682 1 (.node 7673 1 .leaf .leaf) .leaf) (.node 7700 4 .leaf .leaf)) (.node 7718 9 (.node 7709 19 (.node 7702 15 .leaf .leaf) .leaf) (.node 7727 1 .leaf .leaf))) (.node 7781 17 (.node 7763 1 (.node 7754 1 (.node 7745 1 .leaf .leaf) .leaf) (.node 7772 1 .leaf .leaf)) (.node 7783 32 (.node 7782 47 .leaf .leaf) (.node 7784 57 .leaf .leaf)))) (.node 7826 1 (.node 7800 18 (.node 7793 21 (.node 7792 1 (.node 7791 11 .leaf .leaf) .leaf) (.node 7799 19 .leaf .leaf)) (.node 7808 1 (.node 7801 1 .leaf .leaf) (.node 7817 1 .leaf .leaf))) (.node 7863 8 (.node 7853 1 (.node 7844 1 (.node 7835 1 .leaf .leaf) .leaf) (.node 7862 15 .leaf .leaf)) (.node 7871 7 (.node 7864 56 .leaf .leaf) (.node 7880 48 .leaf .leaf)))))) (.node 8366 1 (.node 8015 1 (.node 7952 10 (.node 7934 1 (.node 7916 1 (.node 7907 1 (.node 7898 1 .leaf .leaf) .leaf) (.node 7925 1 .leaf .leaf)) (.node 7945 44 (.node 7944 16 (.node 7943 8 .leaf .leaf) .leaf) (.node 7946 1 .leaf .leaf))) (.node 7979 1 (.node 7961 19 (.node 7954 1 (.node 7953 47 .leaf .leaf) .leaf) (.node 7970 1 .leaf .leaf)) (.node 7997 1 (.node 7988 1 .leaf .leaf) (.node 8006 1 .leaf .leaf)))) (.node 8189 1 (.node 8114 42 (.node 8107 8 (.node 8106 27 (.node 8105 17 .leaf .leaf) .leaf) (.node 8108 2 .leaf .leaf)) (.node 8187 2 (.node 8186 44 .leaf .leaf) (.node 8188 1 .leaf .leaf))) (.node 8270 1 (.node 8268 4 (.node 8267 47 (.node 8195 16 .leaf .leaf) .leaf) (.node 8269 1 .leaf .leaf)) (.node 8348 6 (.node 8276 21 .leaf .leaf) (.node 8357 1 .leaf .leaf))))) (.node 8512 1 (.node 8447 19 (.node 8411 1 (.node 8393 1 (.node 8384 1 (.node 8375 1 .leaf .leaf) .leaf) (.node 8402 1 .leaf .leaf)) (.node 8429 48 (.node 8420 1 .leaf .leaf) (.node 8438 43 .leaf .leaf))) (.node 8492 1 (.node 8474 1 (.node 8465 1 (.node 8456 1 .leaf .leaf) .leaf) (.node 8483 1 .leaf .leaf)) (.node 8510 9 (.node 8501 1 .leaf .leaf) (.node 8511 5 .leaf .leaf)))) (.node 8681 1 (.node 8600 17 (.node 8592 2 (.node 8591 6 (.node 8519 48 .leaf .leaf) .leaf) (.node 8593 2 .leaf .leaf)) (.node 8673 1 (.node 8672 8 .leaf .leaf) (.node 8674 2 .leaf .leaf))) (.node 8843 8 (.node 8836 1 (.node 8835 1 (.node 8834 53 .leaf .leaf) .leaf) (.node 8837 1 .leaf .leaf)) (.node 8916 2 (.node 8915 6 .leaf .leaf) (.node 8917 1 .leaf .leaf)))))))))
private def wnaf4W3Tree_L_L_R : RankBst := (.node 13372 46 (.node 11309 1 (.node 10049 2 (.node 9563 17 (.node 9185 1 (.node 9104 1 (.node 8999 1 (.node 8997 1 (.node 8996 23 (.node 8924 1 .leaf .leaf) .leaf) (.node 8998 1 .leaf .leaf)) (.node 9086 1 (.node 9077 3 (.node 9005 3 .leaf .leaf) .leaf) (.node 9095 1 .leaf .leaf))) (.node 9149 1 (.node 9131 1 (.node 9122 1 (.node 9113 1 .leaf .leaf) .leaf) (.node 9140 1 .leaf .leaf)) (.node 9167 1 (.node 9158 6 .leaf .leaf) (.node 9176 1 .leaf .leaf)))) (.node 9248 3 (.node 9230 1 (.node 9212 1 (.node 9203 1 (.node 9194 1 .leaf .leaf) .leaf) (.node 9221 1 .leaf .leaf)) (.node 9240 1 (.node 9239 1 .leaf .leaf) (.node 9241 1 .leaf .leaf))) (.node 9401 1 (.node 9322 2 (.node 9321 1 (.node 9320 2 .leaf .leaf) .leaf) (.node 9329 1 .leaf .leaf)) (.node 9403 1 (.node 9402 1 .leaf .leaf) (.node 9410 1 .leaf .leaf))))) (.node 9842 1 (.node 9725 2 (.node 9644 13 (.node 9566 1 (.node 9565 1 (.node 9564 1 .leaf .leaf) .leaf) (.node 9572 2 .leaf .leaf)) (.node 9647 1 (.node 9646 1 (.node 9645 2 .leaf .leaf) .leaf) (.node 9653 1 .leaf .leaf))) (.node 9806 3 (.node 9728 1 (.node 9727 1 (.node 9726 1 .leaf .leaf) .leaf) (.node 9734 3 .leaf .leaf)) (.node 9824 1 (.node 9815 1 .leaf .leaf) (.node 9833 1 .leaf .leaf)))) (.node 9923 1 (.node 9887 6 (.node 9869 1 (.node 9860 1 (.node 9851 1 .leaf .leaf) .leaf) (.node 9878 1 .leaf .leaf)) (.node 9905 1 (.node 9896 1 .leaf .leaf) (.node 9914 1 .leaf .leaf))) (.node 9968 1 (.node 9950 1 (.node 9941 1 (.node 9932 1 .leaf .leaf) .leaf) (.node 9959 1 .leaf .leaf)) (.node 9970 1 (.node 9969 1 .leaf .leaf) (.node 9977 3 .leaf .leaf)))))) (.node 10661 1 (.node 10455 1 (.node 10294 1 (.node 10131 1 (.node 10058 1 (.node 10051 2 (.node 10050 1 .leaf .leaf) .leaf) (.node 10130 1 .leaf .leaf)) (.node 10292 2 (.node 10139 1 (.node 10132 1 .leaf .leaf) .leaf) (.node 10293 1 .leaf .leaf))) (.node 10375 1 (.node 10373 2 (.node 10301 2 (.node 10295 1 .leaf .leaf) .leaf) (.node 10374 2 .leaf .leaf)) (.node 10382 1 (.node 10376 1 .leaf .leaf) (.node 10454 2 .leaf .leaf)))) (.node 10580 1 (.node 10544 1 (.node 10463 2 (.node 10457 1 (.node 10456 1 .leaf .leaf) .leaf) (.node 10535 2 .leaf .leaf)) (.node 10562 1 (.node 10553 1 .leaf .leaf) (.node 10571 1 .leaf .leaf))) (.node 10625 1 (.node 10607 1 (.node 10598 1 (.node 10589 1 .leaf .leaf) .leaf) (.node 10616 2 .leaf .leaf)) (.node 10643 1 (.node 10634 1 .leaf .leaf) (.node 10652 1 .leaf .leaf))))) (.node 11023 1 (.node 10779 1 (.node 10698 1 (.node 10688 1 (.node 10679 1 (.node 10670 1 .leaf .leaf) .leaf) (.node 10697 1 .leaf .leaf)) (.node 10706 2 (.node 10699 1 .leaf .leaf) (.node 10778 2 .leaf .leaf))) (.node 10861 1 (.node 10859 1 (.node 10787 1 (.node 10780 2 .leaf .leaf) .leaf) (.node 10860 1 .leaf .leaf)) (.node 11021 2 (.node 10868 1 .leaf .leaf) (.node 11022 1 .leaf .leaf)))) (.node 11184 1 (.node 11104 1 (.node 11102 2 (.node 11030 2 (.node 11024 1 .leaf .leaf) .leaf) (.node 11103 2 .leaf .leaf)) (.node 11111 1 (.node 11105 1 .leaf .leaf) (.node 11183 2 .leaf .leaf))) (.node 11273 1 (.node 11192 2 (.node 11186 1 (.node 11185 1 .leaf .leaf) .leaf) (.node 11264 2 .leaf .leaf)) (.node 11291 1 (.node 11282 1 .leaf .leaf) (.node 11300 1 .leaf .leaf))))))) (.node 12488 2 (.node 11914 1 (.node 11509 2 (.node 11399 1 (.node 11354 1 (.node 11336 1 (.node 11327 1 (.node 11318 1 .leaf .leaf) .leaf) (.node 11345 2 .leaf .leaf)) (.node 11381 1 (.node 11372 1 (.node 11363 1 .leaf .leaf) .leaf) (.node 11390 1 .leaf .leaf))) (.node 11428 1 (.node 11426 1 (.node 11417 1 (.node 11408 1 .leaf .leaf) .leaf) (.node 11427 1 .leaf .leaf)) (.node 11507 2 (.node 11435 2 .leaf .leaf) (.node 11508 1 .leaf .leaf)))) (.node 11753 1 (.node 11597 1 (.node 11589 1 (.node 11588 1 (.node 11516 1 .leaf .leaf) .leaf) (.node 11590 1 .leaf .leaf)) (.node 11751 1 (.node 11750 2 .leaf .leaf) (.node 11752 1 .leaf .leaf))) (.node 11834 1 (.node 11832 2 (.node 11831 2 (.node 11759 2 .leaf .leaf) .leaf) (.node 11833 1 .leaf .leaf)) (.node 11912 2 (.node 11840 1 .leaf .leaf) (.node 11913 1 .leaf .leaf))))) (.node 12137 1 (.node 12056 1 (.node 12011 1 (.node 11993 2 (.node 11921 2 (.node 11915 1 .leaf .leaf) .leaf) (.node 12002 1 .leaf .leaf)) (.node 12038 1 (.node 12029 1 (.node 12020 1 .leaf .leaf) .leaf) (.node 12047 1 .leaf .leaf))) (.node 12101 1 (.node 12083 1 (.node 12074 2 (.node 12065 1 .leaf .leaf) .leaf) (.node 12092 1 .leaf .leaf)) (.node 12119 1 (.node 12110 1 .leaf .leaf) (.node 12128 1 .leaf .leaf)))) (.node 12245 1 (.node 12164 2 (.node 12156 1 (.node 12155 1 (.node 12146 1 .leaf .leaf) .leaf) (.node 12157 1 .leaf .leaf)) (.node 12237 1 (.node 12236 2 .leaf .leaf) (.node 12238 2 .leaf .leaf))) (.node 12479 2 (.node 12319 1 (.node 12318 1 (.node 12317 1 .leaf .leaf) .leaf) (.node 12326 1 .leaf .leaf)) (.node 12481 1 (.node 12480 1 .leaf .leaf) (.node 12482 1 .leaf .leaf)))))) (.node 13046 1 (.node 12794 1 (.node 12650 2 (.node 12569 1 (.node 12562 1 (.node 12561 2 (.node 12560 2 .leaf .leaf) .leaf) (.node 12563 1 .leaf .leaf)) (.node 12643 1 (.node 12642 1 (.node 12641 2 .leaf .leaf) .leaf) (.node 12644 1 .leaf .leaf))) (.node 12758 1 (.node 12740 1 (.node 12731 1 (.node 12722 2 .leaf .leaf) .leaf) (.node 12749 1 .leaf .leaf)) (.node 12776 1 (.node 12767 1 .leaf .leaf) (.node 12785 1 .leaf .leaf)))) (.node 12875 1 (.node 12839 1 (.node 12821 1 (.node 12812 1 (.node 12803 2 .leaf .leaf) .leaf) (.node 12830 1 .leaf .leaf)) (.node 12857 1 (.node 12848 1 .leaf .leaf) (.node 12866 1 .leaf .leaf))) (.node 12965 2 (.node 12886 1 (.node 12885 1 (.node 12884 1 .leaf .leaf) .leaf) (.node 12893 2 .leaf .leaf)) (.node 12967 2 (.node 12966 1 .leaf .leaf) (.node 12974 1 .leaf .leaf))))) (.node 13299 49 (.node 13218 44 (.node 13209 34 (.node 13055 1 (.node 13048 1 (.node 13047 1 .leaf .leaf) .leaf) (.node 13208 12 .leaf .leaf)) (.node 13211 47 (.node 13210 53 .leaf .leaf) (.node 13217 25 .leaf .leaf))) (.node 13290 10 (.node 13226 8 (.node 13220 3 (.node 13219 4 .leaf .leaf) .leaf) (.node 13289 44 .leaf .leaf)) (.node 13292 52 (.node 13291 41 .leaf .leaf) (.node 13298 16 .leaf .leaf)))) (.node 13318 1 (.node 13309 1 (.node 13307 28 (.node 13301 7 (.node 13300 4 .leaf .leaf) .leaf) (.node 13308 4 .leaf .leaf)) (.node 13316 26 (.node 13310 16 .leaf .leaf) (.node 13317 1 .leaf .leaf))) (.node 13352 1 (.node 13334 1 (.node 13325 1 (.node 13319 1 .leaf .leaf) .leaf) (.node 13343 1 .leaf .leaf)) (.node 13370 11 (.node 13361 1 .leaf .leaf) (.node 13371 5 .leaf .leaf)))))))) (.node 14990 48 (.node 13820 3 (.node 13614 47 (.node 13478 1 (.node 13451 45 (.node 13406 4 (.node 13388 9 (.node 13379 45 (.node 13373 16 .leaf .leaf) .leaf) (.node 13397 14 .leaf .leaf)) (.node 13433 1 (.node 13424 1 (.node 13415 1 .leaf .leaf) .leaf) (.node 13442 1 .leaf .leaf))) (.node 13461 6 (.node 13454 16 (.node 13453 27 (.node 13452 13 .leaf .leaf) .leaf) (.node 13460 50 .leaf .leaf)) (.node 13463 3 (.node 13462 1 .leaf .leaf) (.node 13469 5 .leaf .leaf)))) (.node 13541 43 (.node 13523 1 (.node 13505 1 (.node 13496 1 (.node 13487 1 .leaf .leaf) .leaf) (.node 13514 1 .leaf .leaf)) (.node 13533 18 (.node 13532 4 .leaf .leaf) (.node 13534 15 .leaf .leaf))) (.node 13586 1 (.node 13568 1 (.node 13559 1 (.node 13550 43 .leaf .leaf) .leaf) (.node 13577 1 .leaf .leaf)) (.node 13604 1 (.node 13595 1 .leaf .leaf) (.node 13613 41 .leaf .leaf))))) (.node 13703 41 (.node 13640 1 (.node 13624 1 (.node 13622 7 (.node 13616 45 (.node 13615 15 .leaf .leaf) .leaf) (.node 13623 42 .leaf .leaf)) (.node 13632 18 (.node 13631 19 (.node 13625 16 .leaf .leaf) .leaf) (.node 13633 1 .leaf .leaf))) (.node 13685 1 (.node 13667 1 (.node 13658 1 (.node 13649 1 .leaf .leaf) .leaf) (.node 13676 1 .leaf .leaf)) (.node 13695 11 (.node 13694 5 .leaf .leaf) (.node 13696 39 .leaf .leaf)))) (.node 13776 6 (.node 13748 1 (.node 13730 1 (.node 13721 1 (.node 13712 7 .leaf .leaf) .leaf) (.node 13739 1 .leaf .leaf)) (.node 13766 1 (.node 13757 1 .leaf .leaf) (.node 13775 13 .leaf .leaf))) (.node 13786 2 (.node 13784 46 (.node 13778 21 (.node 13777 20 .leaf .leaf) .leaf) (.node 13785 23 .leaf .leaf)) (.node 13802 3 (.node 13793 9 .leaf .leaf) (.node 13811 3 .leaf .leaf)))))) (.node 14342 22 (.node 14180 6 (.node 14019 2 (.node 13938 3 (.node 13847 1 (.node 13838 1 (.node 13829 1 .leaf .leaf) .leaf) (.node 13937 19 .leaf .leaf)) (.node 13946 5 (.node 13940 2 (.node 13939 3 .leaf .leaf) .leaf) (.node 14018 44 .leaf .leaf))) (.node 14100 2 (.node 14027 52 (.node 14021 2 (.node 14020 7 .leaf .leaf) .leaf) (.node 14099 47 .leaf .leaf)) (.node 14102 1 (.node 14101 1 .leaf .leaf) (.node 14108 21 .leaf .leaf)))) (.node 14261 14 (.node 14225 1 (.node 14207 1 (.node 14198 1 (.node 14189 9 .leaf .leaf) .leaf) (.node 14216 1 .leaf .leaf)) (.node 14243 1 (.node 14234 1 .leaf .leaf) (.node 14252 1 .leaf .leaf))) (.node 14306 1 (.node 14288 1 (.node 14279 4 (.node 14270 5 .leaf .leaf) .leaf) (.node 14297 1 .leaf .leaf)) (.node 14324 1 (.node 14315 1 .leaf .leaf) (.node 14333 1 .leaf .leaf))))) (.node 14748 2 (.node 14505 3 (.node 14424 4 (.node 14351 3 (.node 14344 6 (.node 14343 5 .leaf .leaf) .leaf) (.node 14423 8 .leaf .leaf)) (.node 14432 8 (.node 14425 2 .leaf .leaf) (.node 14504 49 .leaf .leaf))) (.node 14668 7 (.node 14666 7 (.node 14513 22 (.node 14506 2 .leaf .leaf) .leaf) (.node 14667 34 .leaf .leaf)) (.node 14675 23 (.node 14669 2 .leaf .leaf) (.node 14747 20 .leaf .leaf)))) (.node 14909 6 (.node 14829 2 (.node 14756 16 (.node 14750 1 (.node 14749 1 .leaf .leaf) .leaf) (.node 14828 11 .leaf .leaf)) (.node 14831 1 (.node 14830 1 .leaf .leaf) (.node 14837 45 .leaf .leaf))) (.node 14954 1 (.node 14936 1 (.node 14927 1 (.node 14918 1 .leaf .leaf) .leaf) (.node 14945 1 .leaf .leaf)) (.node 14972 1 (.node 14963 1 .leaf .leaf) (.node 14981 1 .leaf .leaf))))))) (.node 16208 1 (.node 15647 1 (.node 15235 2 (.node 15072 5 (.node 15035 1 (.node 15017 1 (.node 15008 19 (.node 14999 12 .leaf .leaf) .leaf) (.node 15026 1 .leaf .leaf)) (.node 15062 1 (.node 15053 1 (.node 15044 1 .leaf .leaf) .leaf) (.node 15071 7 .leaf .leaf))) (.node 15154 2 (.node 15152 2 (.node 15080 6 (.node 15073 1 .leaf .leaf) .leaf) (.node 15153 2 .leaf .leaf)) (.node 15233 49 (.node 15161 17 .leaf .leaf) (.node 15234 1 .leaf .leaf)))) (.node 15478 1 (.node 15398 1 (.node 15396 1 (.node 15395 17 (.node 15242 1 .leaf .leaf) .leaf) (.node 15397 1 .leaf .leaf)) (.node 15476 44 (.node 15404 2 .leaf .leaf) (.node 15477 2 .leaf .leaf))) (.node 15559 1 (.node 15557 2 (.node 15485 1 (.node 15479 1 .leaf .leaf) .leaf) (.node 15558 1 .leaf .leaf)) (.node 15566 3 (.node 15560 1 .leaf .leaf) (.node 15638 5 .leaf .leaf))))) (.node 15802 1 (.node 15737 1 (.node 15692 1 (.node 15674 1 (.node 15665 1 (.node 15656 1 .leaf .leaf) .leaf) (.node 15683 1 .leaf .leaf)) (.node 15719 6 (.node 15710 1 (.node 15701 1 .leaf .leaf) .leaf) (.node 15728 1 .leaf .leaf))) (.node 15782 1 (.node 15764 1 (.node 15755 1 (.node 15746 1 .leaf .leaf) .leaf) (.node 15773 1 .leaf .leaf)) (.node 15800 1 (.node 15791 1 .leaf .leaf) (.node 15801 1 .leaf .leaf)))) (.node 15971 1 (.node 15890 1 (.node 15882 1 (.node 15881 2 (.node 15809 3 .leaf .leaf) .leaf) (.node 15883 2 .leaf .leaf)) (.node 15963 1 (.node 15962 1 .leaf .leaf) (.node 15964 1 .leaf .leaf))) (.node 16133 2 (.node 16126 1 (.node 16125 1 (.node 16124 2 .leaf .leaf) .leaf) (.node 16127 1 .leaf .leaf)) (.node 16206 2 (.node 16205 2 .leaf .leaf) (.node 16207 1 .leaf .leaf)))))) (.node 16853 2 (.node 16475 1 (.node 16394 1 (.node 16289 1 (.node 16287 1 (.node 16286 2 (.node 16214 1 .leaf .leaf) .leaf) (.node 16288 1 .leaf .leaf)) (.node 16376 1 (.node 16367 2 (.node 16295 2 .leaf .leaf) .leaf) (.node 16385 1 .leaf .leaf))) (.node 16439 1 (.node 16421 1 (.node 16412 1 (.node 16403 1 .leaf .leaf) .leaf) (.node 16430 1 .leaf .leaf)) (.node 16457 1 (.node 16448 2 .leaf .leaf) (.node 16466 1 .leaf .leaf)))) (.node 16538 2 (.node 16520 1 (.node 16502 1 (.node 16493 1 (.node 16484 1 .leaf .leaf) .leaf) (.node 16511 1 .leaf .leaf)) (.node 16530 1 (.node 16529 1 .leaf .leaf) (.node 16531 1 .leaf .leaf))) (.node 16691 1 (.node 16612 2 (.node 16611 1 (.node 16610 2 .leaf .leaf) .leaf) (.node 16619 1 .leaf .leaf)) (.node 16693 1 (.node 16692 1 .leaf .leaf) (.node 16700 1 .leaf .leaf))))) (.node 17123 1 (.node 16943 1 (.node 16934 2 (.node 16856 1 (.node 16855 1 (.node 16854 1 .leaf .leaf) .leaf) (.node 16862 2 .leaf .leaf)) (.node 16936 1 (.node 16935 2 .leaf .leaf) (.node 16937 1 .leaf .leaf))) (.node 17024 2 (.node 17017 1 (.node 17016 1 (.node 17015 2 .leaf .leaf) .leaf) (.node 17018 1 .leaf .leaf)) (.node 17105 1 (.node 17096 2 .leaf .leaf) (.node 17114 1 .leaf .leaf)))) (.node 17204 1 (.node 17168 1 (.node 17150 1 (.node 17141 1 (.node 17132 1 .leaf .leaf) .leaf) (.node 17159 1 .leaf .leaf)) (.node 17186 1 (.node 17177 2 .leaf .leaf) (.node 17195 1 .leaf .leaf))) (.node 17249 1 (.node 17231 1 (.node 17222 1 (.node 17213 1 .leaf .leaf) .leaf) (.node 17240 1 .leaf .leaf)) (.node 17259 1 (.node 17258 1 .leaf .leaf) (.node 17260 1 .leaf .leaf)))))))))
private def wnaf4W3Tree_L_L : RankBst := (.node 8918 1 wnaf4W3Tree_L_L_L wnaf4W3Tree_L_L_R)
private def wnaf4W3Tree_L_R_L : RankBst := (.node 20264 41 (.node 19772 11 (.node 18599 1 (.node 17942 1 (.node 17744 2 (.node 17583 1 (.node 17420 1 (.node 17341 2 (.node 17340 1 (.node 17339 2 .leaf .leaf) .leaf) (.node 17348 1 .leaf .leaf)) (.node 17429 1 (.node 17422 1 (.node 17421 1 .leaf .leaf) .leaf) (.node 17582 2 .leaf .leaf))) (.node 17664 2 (.node 17591 2 (.node 17585 1 (.node 17584 1 .leaf .leaf) .leaf) (.node 17663 2 .leaf .leaf)) (.node 17666 1 (.node 17665 1 .leaf .leaf) (.node 17672 1 .leaf .leaf)))) (.node 17861 1 (.node 17825 2 (.node 17747 1 (.node 17746 1 (.node 17745 1 .leaf .leaf) .leaf) (.node 17753 2 .leaf .leaf)) (.node 17843 1 (.node 17834 1 .leaf .leaf) (.node 17852 1 .leaf .leaf))) (.node 17906 2 (.node 17888 1 (.node 17879 1 (.node 17870 1 .leaf .leaf) .leaf) (.node 17897 1 .leaf .leaf)) (.node 17924 1 (.node 17915 1 .leaf .leaf) (.node 17933 1 .leaf .leaf))))) (.node 18313 1 (.node 18069 1 (.node 17987 1 (.node 17969 1 (.node 17960 1 (.node 17951 1 .leaf .leaf) .leaf) (.node 17978 1 .leaf .leaf)) (.node 17996 2 (.node 17989 1 (.node 17988 1 .leaf .leaf) .leaf) (.node 18068 2 .leaf .leaf))) (.node 18151 1 (.node 18149 1 (.node 18077 1 (.node 18070 2 .leaf .leaf) .leaf) (.node 18150 1 .leaf .leaf)) (.node 18311 2 (.node 18158 1 .leaf .leaf) (.node 18312 1 .leaf .leaf)))) (.node 18474 1 (.node 18394 1 (.node 18392 2 (.node 18320 2 (.node 18314 1 .leaf .leaf) .leaf) (.node 18393 2 .leaf .leaf)) (.node 18401 1 (.node 18395 1 .leaf .leaf) (.node 18473 2 .leaf .leaf))) (.node 18563 1 (.node 18482 2 (.node 18476 1 (.node 18475 1 .leaf .leaf) .leaf) (.node 18554 2 .leaf .leaf)) (.node 18581 1 (.node 18572 1 .leaf .leaf) (.node 18590 1 .leaf .leaf)))))) (.node 19204 1 (.node 18799 2 (.node 18689 1 (.node 18644 1 (.node 18626 1 (.node 18617 1 (.node 18608 1 .leaf .leaf) .leaf) (.node 18635 2 .leaf .leaf)) (.node 18671 1 (.node 18662 1 (.node 18653 1 .leaf .leaf) .leaf) (.node 18680 1 .leaf .leaf))) (.node 18718 1 (.node 18716 1 (.node 18707 1 (.node 18698 1 .leaf .leaf) .leaf) (.node 18717 1 .leaf .leaf)) (.node 18797 2 (.node 18725 2 .leaf .leaf) (.node 18798 1 .leaf .leaf)))) (.node 19043 1 (.node 18887 1 (.node 18879 1 (.node 18878 1 (.node 18806 1 .leaf .leaf) .leaf) (.node 18880 1 .leaf .leaf)) (.node 19041 1 (.node 19040 2 .leaf .leaf) (.node 19042 1 .leaf .leaf))) (.node 19124 1 (.node 19122 2 (.node 19121 2 (.node 19049 2 .leaf .leaf) .leaf) (.node 19123 1 .leaf .leaf)) (.node 19202 2 (.node 19130 1 .leaf .leaf) (.node 19203 1 .leaf .leaf))))) (.node 19418 1 (.node 19337 1 (.node 19301 1 (.node 19283 2 (.node 19211 2 (.node 19205 1 .leaf .leaf) .leaf) (.node 19292 1 .leaf .leaf)) (.node 19319 1 (.node 19310 1 .leaf .leaf) (.node 19328 1 .leaf .leaf))) (.node 19382 1 (.node 19364 2 (.node 19355 1 (.node 19346 1 .leaf .leaf) .leaf) (.node 19373 1 .leaf .leaf)) (.node 19400 1 (.node 19391 1 .leaf .leaf) (.node 19409 1 .leaf .leaf)))) (.node 19528 2 (.node 19447 1 (.node 19445 1 (.node 19436 1 (.node 19427 1 .leaf .leaf) .leaf) (.node 19446 1 .leaf .leaf)) (.node 19526 2 (.node 19454 2 .leaf .leaf) (.node 19527 1 .leaf .leaf))) (.node 19616 1 (.node 19608 1 (.node 19607 1 (.node 19535 1 .leaf .leaf) .leaf) (.node 19609 1 .leaf .leaf)) (.node 19770 5 (.node 19769 2 .leaf .leaf) (.node 19771 41 .leaf .leaf))))))) (.node 20057 4 (.node 19932 8 (.node 19859 35 (.node 19805 4 (.node 19787 1 (.node 19780 10 (.node 19779 8 (.node 19778 6 .leaf .leaf) .leaf) (.node 19781 6 .leaf .leaf)) (.node 19790 40 (.node 19789 5 (.node 19788 3 .leaf .leaf) .leaf) (.node 19796 4 .leaf .leaf))) (.node 19850 8 (.node 19832 14 (.node 19823 38 (.node 19814 38 .leaf .leaf) .leaf) (.node 19841 6 .leaf .leaf)) (.node 19852 41 (.node 19851 44 .leaf .leaf) (.node 19853 16 .leaf .leaf)))) (.node 19878 6 (.node 19869 13 (.node 19862 6 (.node 19861 46 (.node 19860 13 .leaf .leaf) .leaf) (.node 19868 45 .leaf .leaf)) (.node 19871 16 (.node 19870 27 .leaf .leaf) (.node 19877 50 .leaf .leaf))) (.node 19904 1 (.node 19886 5 (.node 19880 3 (.node 19879 1 .leaf .leaf) .leaf) (.node 19895 1 .leaf .leaf)) (.node 19922 1 (.node 19913 1 .leaf .leaf) (.node 19931 6 .leaf .leaf))))) (.node 20014 10 (.node 19952 9 (.node 19942 46 (.node 19940 9 (.node 19934 6 (.node 19933 10 .leaf .leaf) .leaf) (.node 19941 13 .leaf .leaf)) (.node 19950 20 (.node 19949 33 (.node 19943 6 .leaf .leaf) .leaf) (.node 19951 7 .leaf .leaf))) (.node 19994 4 (.node 19976 55 (.node 19967 19 (.node 19958 14 .leaf .leaf) .leaf) (.node 19985 19 .leaf .leaf)) (.node 20012 9 (.node 20003 4 .leaf .leaf) (.node 20013 13 .leaf .leaf)))) (.node 20033 3 (.node 20024 7 (.node 20022 18 (.node 20021 14 (.node 20015 16 .leaf .leaf) .leaf) (.node 20023 7 .leaf .leaf)) (.node 20031 54 (.node 20030 21 .leaf .leaf) (.node 20032 4 .leaf .leaf))) (.node 20048 19 (.node 20041 4 (.node 20040 18 (.node 20039 9 .leaf .leaf) .leaf) (.node 20042 3 .leaf .leaf)) (.node 20050 3 (.node 20049 3 .leaf .leaf) (.node 20051 3 .leaf .leaf)))))) (.node 20139 37 (.node 20096 16 (.node 20077 3 (.node 20067 3 (.node 20060 3 (.node 20059 3 (.node 20058 3 .leaf .leaf) .leaf) (.node 20066 4 .leaf .leaf)) (.node 20075 4 (.node 20069 3 (.node 20068 3 .leaf .leaf) .leaf) (.node 20076 3 .leaf .leaf))) (.node 20087 3 (.node 20085 3 (.node 20084 4 (.node 20078 3 .leaf .leaf) .leaf) (.node 20086 3 .leaf .leaf)) (.node 20094 42 (.node 20093 7 .leaf .leaf) (.node 20095 34 .leaf .leaf)))) (.node 20120 43 (.node 20111 43 (.node 20104 5 (.node 20103 42 (.node 20102 7 .leaf .leaf) .leaf) (.node 20105 40 .leaf .leaf)) (.node 20113 15 (.node 20112 8 .leaf .leaf) (.node 20114 21 .leaf .leaf))) (.node 20130 54 (.node 20123 40 (.node 20122 15 (.node 20121 8 .leaf .leaf) .leaf) (.node 20129 9 .leaf .leaf)) (.node 20132 10 (.node 20131 51 .leaf .leaf) (.node 20138 9 .leaf .leaf))))) (.node 20177 45 (.node 20158 3 (.node 20149 3 (.node 20147 55 (.node 20141 23 (.node 20140 10 .leaf .leaf) .leaf) (.node 20148 5 .leaf .leaf)) (.node 20156 38 (.node 20150 4 .leaf .leaf) (.node 20157 3 .leaf .leaf))) (.node 20168 3 (.node 20166 3 (.node 20165 38 (.node 20159 3 .leaf .leaf) .leaf) (.node 20167 3 .leaf .leaf)) (.node 20175 11 (.node 20174 2 .leaf .leaf) (.node 20176 5 .leaf .leaf)))) (.node 20210 43 (.node 20192 4 (.node 20185 34 (.node 20184 25 (.node 20183 12 .leaf .leaf) .leaf) (.node 20186 8 .leaf .leaf)) (.node 20194 15 (.node 20193 18 .leaf .leaf) (.node 20201 43 .leaf .leaf))) (.node 20255 39 (.node 20237 1 (.node 20228 1 (.node 20219 1 .leaf .leaf) .leaf) (.node 20246 1 .leaf .leaf)) (.node 20257 15 (.node 20256 11 .leaf .leaf) (.node 20258 28 .leaf .leaf)))))))) (.node 21013 1 (.node 20670 4 (.node 20507 42 (.node 20339 6 (.node 20284 51 (.node 20274 18 (.node 20267 45 (.node 20266 15 (.node 20265 3 .leaf .leaf) .leaf) (.node 20273 31 .leaf .leaf)) (.node 20282 43 (.node 20276 21 (.node 20275 51 .leaf .leaf) .leaf) (.node 20283 8 .leaf .leaf))) (.node 20327 1 (.node 20309 1 (.node 20300 55 (.node 20291 43 .leaf .leaf) .leaf) (.node 20318 1 .leaf .leaf)) (.node 20337 16 (.node 20336 32 .leaf .leaf) (.node 20338 44 .leaf .leaf)))) (.node 20372 5 (.node 20354 19 (.node 20347 8 (.node 20346 47 (.node 20345 29 .leaf .leaf) .leaf) (.node 20348 21 .leaf .leaf)) (.node 20356 3 (.node 20355 5 .leaf .leaf) (.node 20363 14 .leaf .leaf))) (.node 20498 36 (.node 20399 1 (.node 20390 1 (.node 20381 4 .leaf .leaf) .leaf) (.node 20408 1 .leaf .leaf)) (.node 20500 7 (.node 20499 51 .leaf .leaf) (.node 20501 28 .leaf .leaf))))) (.node 20597 45 (.node 20570 1 (.node 20525 50 (.node 20510 2 (.node 20509 46 (.node 20508 20 .leaf .leaf) .leaf) (.node 20516 11 .leaf .leaf)) (.node 20552 1 (.node 20543 2 (.node 20534 5 .leaf .leaf) .leaf) (.node 20561 1 .leaf .leaf))) (.node 20588 35 (.node 20581 41 (.node 20580 44 (.node 20579 8 .leaf .leaf) .leaf) (.node 20582 16 .leaf .leaf)) (.node 20590 46 (.node 20589 13 .leaf .leaf) (.node 20591 6 .leaf .leaf)))) (.node 20624 1 (.node 20607 1 (.node 20600 16 (.node 20599 1 (.node 20598 13 .leaf .leaf) .leaf) (.node 20606 50 .leaf .leaf)) (.node 20609 1 (.node 20608 1 .leaf .leaf) (.node 20615 1 .leaf .leaf))) (.node 20661 15 (.node 20651 1 (.node 20642 1 (.node 20633 1 .leaf .leaf) .leaf) (.node 20660 30 .leaf .leaf)) (.node 20663 4 (.node 20662 22 .leaf .leaf) (.node 20669 45 .leaf .leaf)))))) (.node 20858 1 (.node 20752 1 (.node 20714 1 (.node 20680 1 (.node 20678 50 (.node 20672 7 (.node 20671 1 .leaf .leaf) .leaf) (.node 20679 1 .leaf .leaf)) (.node 20696 1 (.node 20687 1 (.node 20681 1 .leaf .leaf) .leaf) (.node 20705 1 .leaf .leaf))) (.node 20743 10 (.node 20741 9 (.node 20732 1 (.node 20723 1 .leaf .leaf) .leaf) (.node 20742 13 .leaf .leaf)) (.node 20750 14 (.node 20744 16 .leaf .leaf) (.node 20751 18 .leaf .leaf)))) (.node 20822 12 (.node 20786 1 (.node 20768 1 (.node 20759 21 (.node 20753 7 .leaf .leaf) .leaf) (.node 20777 1 .leaf .leaf)) (.node 20804 1 (.node 20795 1 .leaf .leaf) (.node 20813 1 .leaf .leaf))) (.node 20832 54 (.node 20825 40 (.node 20824 10 (.node 20823 42 .leaf .leaf) .leaf) (.node 20831 26 .leaf .leaf)) (.node 20840 19 (.node 20833 1 .leaf .leaf) (.node 20849 1 .leaf .leaf))))) (.node 20948 1 (.node 20912 12 (.node 20903 2 (.node 20885 1 (.node 20876 1 (.node 20867 1 .leaf .leaf) .leaf) (.node 20894 1 .leaf .leaf)) (.node 20905 5 (.node 20904 11 .leaf .leaf) (.node 20906 45 .leaf .leaf))) (.node 20922 18 (.node 20915 8 (.node 20914 1 (.node 20913 25 .leaf .leaf) .leaf) (.node 20921 4 .leaf .leaf)) (.node 20930 1 (.node 20923 1 .leaf .leaf) (.node 20939 1 .leaf .leaf)))) (.node 20994 8 (.node 20985 8 (.node 20975 1 (.node 20966 1 (.node 20957 1 .leaf .leaf) .leaf) (.node 20984 22 .leaf .leaf)) (.node 20987 45 (.node 20986 20 .leaf .leaf) (.node 20993 17 .leaf .leaf))) (.node 21004 1 (.node 21002 12 (.node 20996 3 (.node 20995 2 .leaf .leaf) .leaf) (.node 21003 18 .leaf .leaf)) (.node 21011 24 (.node 21005 3 .leaf .leaf) (.node 21012 8 .leaf .leaf))))))) (.node 21524 1 (.node 21326 3 (.node 21137 1 (.node 21074 29 (.node 21056 1 (.node 21038 1 (.node 21029 1 (.node 21020 1 .leaf .leaf) .leaf) (.node 21047 1 .leaf .leaf)) (.node 21067 44 (.node 21066 16 (.node 21065 32 .leaf .leaf) .leaf) (.node 21068 6 .leaf .leaf))) (.node 21101 5 (.node 21083 19 (.node 21076 8 (.node 21075 47 .leaf .leaf) .leaf) (.node 21092 14 .leaf .leaf)) (.node 21119 1 (.node 21110 4 .leaf .leaf) (.node 21128 1 .leaf .leaf)))) (.node 21245 11 (.node 21236 42 (.node 21229 7 (.node 21228 51 (.node 21227 36 .leaf .leaf) .leaf) (.node 21230 2 .leaf .leaf)) (.node 21238 46 (.node 21237 20 .leaf .leaf) (.node 21239 2 .leaf .leaf))) (.node 21317 11 (.node 21310 1 (.node 21309 2 (.node 21308 27 .leaf .leaf) .leaf) (.node 21311 1 .leaf .leaf)) (.node 21319 1 (.node 21318 1 .leaf .leaf) (.node 21320 1 .leaf .leaf))))) (.node 21416 1 (.node 21362 1 (.node 21336 1 (.node 21329 1 (.node 21328 1 (.node 21327 1 .leaf .leaf) .leaf) (.node 21335 1 .leaf .leaf)) (.node 21344 1 (.node 21338 1 (.node 21337 1 .leaf .leaf) .leaf) (.node 21353 1 .leaf .leaf))) (.node 21391 1 (.node 21389 30 (.node 21380 1 (.node 21371 1 .leaf .leaf) .leaf) (.node 21390 15 .leaf .leaf)) (.node 21398 45 (.node 21392 1 .leaf .leaf) (.node 21407 1 .leaf .leaf)))) (.node 21473 2 (.node 21461 1 (.node 21443 1 (.node 21434 1 (.node 21425 1 .leaf .leaf) .leaf) (.node 21452 1 .leaf .leaf)) (.node 21471 6 (.node 21470 16 .leaf .leaf) (.node 21472 2 .leaf .leaf))) (.node 21488 2 (.node 21481 1 (.node 21480 4 (.node 21479 5 .leaf .leaf) .leaf) (.node 21482 2 .leaf .leaf)) (.node 21506 1 (.node 21497 1 .leaf .leaf) (.node 21515 1 .leaf .leaf)))))) (.node 21749 1 (.node 21642 5 (.node 21596 1 (.node 21553 2 (.node 21551 12 (.node 21542 1 (.node 21533 1 .leaf .leaf) .leaf) (.node 21552 42 .leaf .leaf)) (.node 21578 1 (.node 21569 19 (.node 21560 26 .leaf .leaf) .leaf) (.node 21587 1 .leaf .leaf))) (.node 21633 47 (.node 21623 1 (.node 21614 1 (.node 21605 1 .leaf .leaf) .leaf) (.node 21632 12 .leaf .leaf)) (.node 21635 3 (.node 21634 6 .leaf .leaf) (.node 21641 29 .leaf .leaf)))) (.node 21686 1 (.node 21652 1 (.node 21650 1 (.node 21644 3 (.node 21643 1 .leaf .leaf) .leaf) (.node 21651 1 .leaf .leaf)) (.node 21668 1 (.node 21659 1 .leaf .leaf) (.node 21677 1 .leaf .leaf))) (.node 21715 2 (.node 21713 22 (.node 21704 1 (.node 21695 1 .leaf .leaf) .leaf) (.node 21714 2 .leaf .leaf)) (.node 21731 2 (.node 21722 17 .leaf .leaf) (.node 21740 1 .leaf .leaf))))) (.node 21866 1 (.node 21803 46 (.node 21794 13 (.node 21776 1 (.node 21767 1 (.node 21758 1 .leaf .leaf) .leaf) (.node 21785 1 .leaf .leaf)) (.node 21796 2 (.node 21795 3 .leaf .leaf) (.node 21797 2 .leaf .leaf))) (.node 21830 3 (.node 21812 6 (.node 21805 2 (.node 21804 5 .leaf .leaf) .leaf) (.node 21821 3 .leaf .leaf)) (.node 21848 1 (.node 21839 3 .leaf .leaf) (.node 21857 1 .leaf .leaf)))) (.node 22040 1 (.node 21965 2 (.node 21958 2 (.node 21957 2 (.node 21956 12 .leaf .leaf) .leaf) (.node 21959 2 .leaf .leaf)) (.node 22038 2 (.node 22037 27 .leaf .leaf) (.node 22039 1 .leaf .leaf))) (.node 22121 1 (.node 22119 4 (.node 22118 47 (.node 22046 3 .leaf .leaf) .leaf) (.node 22120 1 .leaf .leaf)) (.node 22199 16 (.node 22127 3 .leaf .leaf) (.node 22208 1 .leaf .leaf)))))))))
private def wnaf4W3Tree_L_R_R : RankBst := (.node 26564 1 (.node 24512 1 (.node 23415 1 (.node 22775 1 (.node 22370 3 (.node 22307 1 (.node 22262 1 (.node 22244 1 (.node 22235 1 (.node 22226 1 .leaf .leaf) .leaf) (.node 22253 1 .leaf .leaf)) (.node 22289 6 (.node 22280 48 (.node 22271 1 .leaf .leaf) .leaf) (.node 22298 2 .leaf .leaf))) (.node 22352 1 (.node 22334 1 (.node 22325 1 (.node 22316 1 .leaf .leaf) .leaf) (.node 22343 1 .leaf .leaf)) (.node 22362 47 (.node 22361 12 .leaf .leaf) (.node 22363 1 .leaf .leaf)))) (.node 22685 4 (.node 22523 3 (.node 22444 2 (.node 22443 2 (.node 22442 3 .leaf .leaf) .leaf) (.node 22451 3 .leaf .leaf)) (.node 22525 2 (.node 22524 1 .leaf .leaf) (.node 22532 1 .leaf .leaf))) (.node 22766 7 (.node 22688 1 (.node 22687 1 (.node 22686 1 .leaf .leaf) .leaf) (.node 22694 2 .leaf .leaf)) (.node 22768 1 (.node 22767 2 .leaf .leaf) (.node 22769 1 .leaf .leaf))))) (.node 23045 1 (.node 22964 1 (.node 22856 3 (.node 22849 1 (.node 22848 1 (.node 22847 2 .leaf .leaf) .leaf) (.node 22850 1 .leaf .leaf)) (.node 22946 1 (.node 22937 1 (.node 22928 5 .leaf .leaf) .leaf) (.node 22955 1 .leaf .leaf))) (.node 23009 48 (.node 22991 1 (.node 22982 1 (.node 22973 1 .leaf .leaf) .leaf) (.node 23000 1 .leaf .leaf)) (.node 23027 1 (.node 23018 1 .leaf .leaf) (.node 23036 1 .leaf .leaf)))) (.node 23171 2 (.node 23090 1 (.node 23072 1 (.node 23063 1 (.node 23054 1 .leaf .leaf) .leaf) (.node 23081 1 .leaf .leaf)) (.node 23092 1 (.node 23091 1 .leaf .leaf) (.node 23099 3 .leaf .leaf))) (.node 23253 1 (.node 23180 1 (.node 23173 2 (.node 23172 1 .leaf .leaf) .leaf) (.node 23252 1 .leaf .leaf)) (.node 23261 1 (.node 23254 1 .leaf .leaf) (.node 23414 2 .leaf .leaf)))))) (.node 23901 1 (.node 23702 1 (.node 23577 1 (.node 23496 2 (.node 23423 2 (.node 23417 1 (.node 23416 1 .leaf .leaf) .leaf) (.node 23495 2 .leaf .leaf)) (.node 23504 1 (.node 23498 1 (.node 23497 1 .leaf .leaf) .leaf) (.node 23576 2 .leaf .leaf))) (.node 23666 1 (.node 23585 2 (.node 23579 1 (.node 23578 1 .leaf .leaf) .leaf) (.node 23657 2 .leaf .leaf)) (.node 23684 1 (.node 23675 1 .leaf .leaf) (.node 23693 1 .leaf .leaf)))) (.node 23783 1 (.node 23747 1 (.node 23729 1 (.node 23720 1 (.node 23711 1 .leaf .leaf) .leaf) (.node 23738 2 .leaf .leaf)) (.node 23765 1 (.node 23756 1 .leaf .leaf) (.node 23774 1 .leaf .leaf))) (.node 23820 1 (.node 23810 1 (.node 23801 1 (.node 23792 1 .leaf .leaf) .leaf) (.node 23819 1 .leaf .leaf)) (.node 23828 2 (.node 23821 1 .leaf .leaf) (.node 23900 2 .leaf .leaf))))) (.node 24306 1 (.node 24145 1 (.node 23983 1 (.node 23981 1 (.node 23909 1 (.node 23902 2 .leaf .leaf) .leaf) (.node 23982 1 .leaf .leaf)) (.node 24143 2 (.node 23990 1 .leaf .leaf) (.node 24144 1 .leaf .leaf))) (.node 24226 1 (.node 24224 2 (.node 24152 2 (.node 24146 1 .leaf .leaf) .leaf) (.node 24225 2 .leaf .leaf)) (.node 24233 1 (.node 24227 1 .leaf .leaf) (.node 24305 2 .leaf .leaf)))) (.node 24431 1 (.node 24395 1 (.node 24314 2 (.node 24308 1 (.node 24307 1 .leaf .leaf) .leaf) (.node 24386 2 .leaf .leaf)) (.node 24413 1 (.node 24404 1 .leaf .leaf) (.node 24422 1 .leaf .leaf))) (.node 24476 1 (.node 24458 1 (.node 24449 1 (.node 24440 1 .leaf .leaf) .leaf) (.node 24467 2 .leaf .leaf)) (.node 24494 1 (.node 24485 1 .leaf .leaf) (.node 24503 1 .leaf .leaf))))))) (.node 25766 1 (.node 25169 1 (.node 24875 1 (.node 24631 2 (.node 24549 1 (.node 24539 1 (.node 24530 1 (.node 24521 1 .leaf .leaf) .leaf) (.node 24548 1 .leaf .leaf)) (.node 24629 2 (.node 24557 2 (.node 24550 1 .leaf .leaf) .leaf) (.node 24630 1 .leaf .leaf))) (.node 24719 1 (.node 24711 1 (.node 24710 1 (.node 24638 1 .leaf .leaf) .leaf) (.node 24712 1 .leaf .leaf)) (.node 24873 1 (.node 24872 2 .leaf .leaf) (.node 24874 1 .leaf .leaf)))) (.node 25036 1 (.node 24956 1 (.node 24954 2 (.node 24953 2 (.node 24881 2 .leaf .leaf) .leaf) (.node 24955 1 .leaf .leaf)) (.node 25034 2 (.node 24962 1 .leaf .leaf) (.node 25035 1 .leaf .leaf))) (.node 25133 1 (.node 25115 2 (.node 25043 2 (.node 25037 1 .leaf .leaf) .leaf) (.node 25124 1 .leaf .leaf)) (.node 25151 1 (.node 25142 1 .leaf .leaf) (.node 25160 1 .leaf .leaf))))) (.node 25367 1 (.node 25259 1 (.node 25214 1 (.node 25196 2 (.node 25187 1 (.node 25178 1 .leaf .leaf) .leaf) (.node 25205 1 .leaf .leaf)) (.node 25241 1 (.node 25232 1 (.node 25223 1 .leaf .leaf) .leaf) (.node 25250 1 .leaf .leaf))) (.node 25286 2 (.node 25278 1 (.node 25277 1 (.node 25268 1 .leaf .leaf) .leaf) (.node 25279 1 .leaf .leaf)) (.node 25359 1 (.node 25358 2 .leaf .leaf) (.node 25360 2 .leaf .leaf)))) (.node 25610 2 (.node 25601 2 (.node 25441 1 (.node 25440 1 (.node 25439 1 .leaf .leaf) .leaf) (.node 25448 1 .leaf .leaf)) (.node 25603 1 (.node 25602 1 .leaf .leaf) (.node 25604 1 .leaf .leaf))) (.node 25691 1 (.node 25684 1 (.node 25683 2 (.node 25682 2 .leaf .leaf) .leaf) (.node 25685 1 .leaf .leaf)) (.node 25764 1 (.node 25763 2 .leaf .leaf) (.node 25765 1 .leaf .leaf)))))) (.node 26340 20 (.node 25997 1 (.node 25916 1 (.node 25871 1 (.node 25853 1 (.node 25844 2 (.node 25772 2 .leaf .leaf) .leaf) (.node 25862 1 .leaf .leaf)) (.node 25898 1 (.node 25889 1 (.node 25880 1 .leaf .leaf) .leaf) (.node 25907 1 .leaf .leaf))) (.node 25961 1 (.node 25943 1 (.node 25934 1 (.node 25925 2 .leaf .leaf) .leaf) (.node 25952 1 .leaf .leaf)) (.node 25979 1 (.node 25970 1 .leaf .leaf) (.node 25988 1 .leaf .leaf)))) (.node 26168 1 (.node 26087 2 (.node 26008 1 (.node 26007 1 (.node 26006 1 .leaf .leaf) .leaf) (.node 26015 2 .leaf .leaf)) (.node 26089 2 (.node 26088 1 .leaf .leaf) (.node 26096 1 .leaf .leaf))) (.node 26331 51 (.node 26177 1 (.node 26170 1 (.node 26169 1 .leaf .leaf) .leaf) (.node 26330 36 .leaf .leaf)) (.node 26333 2 (.node 26332 7 .leaf .leaf) (.node 26339 42 .leaf .leaf))))) (.node 26440 1 (.node 26421 1 (.node 26412 2 (.node 26348 11 (.node 26342 2 (.node 26341 46 .leaf .leaf) .leaf) (.node 26411 27 .leaf .leaf)) (.node 26414 1 (.node 26413 1 .leaf .leaf) (.node 26420 11 .leaf .leaf))) (.node 26431 1 (.node 26429 3 (.node 26423 1 (.node 26422 1 .leaf .leaf) .leaf) (.node 26430 1 .leaf .leaf)) (.node 26438 1 (.node 26432 1 .leaf .leaf) (.node 26439 1 .leaf .leaf)))) (.node 26494 1 (.node 26474 1 (.node 26456 1 (.node 26447 1 (.node 26441 1 .leaf .leaf) .leaf) (.node 26465 1 .leaf .leaf)) (.node 26492 30 (.node 26483 1 .leaf .leaf) (.node 26493 15 .leaf .leaf))) (.node 26528 1 (.node 26510 1 (.node 26501 45 (.node 26495 1 .leaf .leaf) .leaf) (.node 26519 1 .leaf .leaf)) (.node 26546 1 (.node 26537 1 .leaf .leaf) (.node 26555 1 .leaf .leaf)))))))) (.node 28193 1 (.node 27140 27 (.node 26755 1 (.node 26663 26 (.node 26600 1 (.node 26582 5 (.node 26575 2 (.node 26574 6 (.node 26573 16 .leaf .leaf) .leaf) (.node 26576 2 .leaf .leaf)) (.node 26585 2 (.node 26584 1 (.node 26583 4 .leaf .leaf) .leaf) (.node 26591 2 .leaf .leaf))) (.node 26645 1 (.node 26627 1 (.node 26618 1 (.node 26609 1 .leaf .leaf) .leaf) (.node 26636 1 .leaf .leaf)) (.node 26655 42 (.node 26654 12 .leaf .leaf) (.node 26656 2 .leaf .leaf)))) (.node 26736 47 (.node 26708 1 (.node 26690 1 (.node 26681 1 (.node 26672 19 .leaf .leaf) .leaf) (.node 26699 1 .leaf .leaf)) (.node 26726 1 (.node 26717 1 .leaf .leaf) (.node 26735 12 .leaf .leaf))) (.node 26746 1 (.node 26744 29 (.node 26738 3 (.node 26737 6 .leaf .leaf) .leaf) (.node 26745 5 .leaf .leaf)) (.node 26753 1 (.node 26747 3 .leaf .leaf) (.node 26754 1 .leaf .leaf))))) (.node 26898 3 (.node 26825 17 (.node 26798 1 (.node 26780 1 (.node 26771 1 (.node 26762 1 .leaf .leaf) .leaf) (.node 26789 1 .leaf .leaf)) (.node 26817 2 (.node 26816 22 (.node 26807 1 .leaf .leaf) .leaf) (.node 26818 2 .leaf .leaf))) (.node 26870 1 (.node 26852 1 (.node 26843 1 (.node 26834 2 .leaf .leaf) .leaf) (.node 26861 1 .leaf .leaf)) (.node 26888 1 (.node 26879 1 .leaf .leaf) (.node 26897 13 .leaf .leaf)))) (.node 26942 3 (.node 26908 2 (.node 26906 46 (.node 26900 2 (.node 26899 2 .leaf .leaf) .leaf) (.node 26907 5 .leaf .leaf)) (.node 26924 3 (.node 26915 6 .leaf .leaf) (.node 26933 3 .leaf .leaf))) (.node 27060 2 (.node 26969 1 (.node 26960 1 (.node 26951 1 .leaf .leaf) .leaf) (.node 27059 12 .leaf .leaf)) (.node 27062 2 (.node 27061 2 .leaf .leaf) (.node 27068 2 .leaf .leaf)))))) (.node 27627 1 (.node 27383 48 (.node 27302 16 (.node 27221 47 (.node 27143 1 (.node 27142 1 (.node 27141 2 .leaf .leaf) .leaf) (.node 27149 3 .leaf .leaf)) (.node 27224 1 (.node 27223 1 (.node 27222 4 .leaf .leaf) .leaf) (.node 27230 3 .leaf .leaf))) (.node 27347 1 (.node 27329 1 (.node 27320 1 (.node 27311 1 .leaf .leaf) .leaf) (.node 27338 1 .leaf .leaf)) (.node 27365 1 (.node 27356 1 .leaf .leaf) (.node 27374 1 .leaf .leaf)))) (.node 27464 12 (.node 27428 1 (.node 27410 1 (.node 27401 2 (.node 27392 6 .leaf .leaf) .leaf) (.node 27419 1 .leaf .leaf)) (.node 27446 1 (.node 27437 1 .leaf .leaf) (.node 27455 1 .leaf .leaf))) (.node 27546 2 (.node 27473 3 (.node 27466 1 (.node 27465 47 .leaf .leaf) .leaf) (.node 27545 3 .leaf .leaf)) (.node 27554 3 (.node 27547 2 .leaf .leaf) (.node 27626 3 .leaf .leaf))))) (.node 28031 5 (.node 27870 2 (.node 27790 1 (.node 27788 4 (.node 27635 1 (.node 27628 2 .leaf .leaf) .leaf) (.node 27789 1 .leaf .leaf)) (.node 27797 2 (.node 27791 1 .leaf .leaf) (.node 27869 7 .leaf .leaf))) (.node 27951 1 (.node 27878 1 (.node 27872 1 (.node 27871 1 .leaf .leaf) .leaf) (.node 27950 2 .leaf .leaf)) (.node 27953 1 (.node 27952 1 .leaf .leaf) (.node 27959 3 .leaf .leaf)))) (.node 28112 48 (.node 28076 1 (.node 28058 1 (.node 28049 1 (.node 28040 1 .leaf .leaf) .leaf) (.node 28067 1 .leaf .leaf)) (.node 28094 1 (.node 28085 1 .leaf .leaf) (.node 28103 1 .leaf .leaf))) (.node 28157 1 (.node 28139 1 (.node 28130 1 (.node 28121 1 .leaf .leaf) .leaf) (.node 28148 1 .leaf .leaf)) (.node 28175 1 (.node 28166 1 .leaf .leaf) (.node 28184 1 .leaf .leaf))))))) (.node 29507 1 (.node 28850 1 (.node 28600 1 (.node 28357 1 (.node 28275 1 (.node 28202 3 (.node 28195 1 (.node 28194 1 .leaf .leaf) .leaf) (.node 28274 2 .leaf .leaf)) (.node 28355 1 (.node 28283 1 (.node 28276 2 .leaf .leaf) .leaf) (.node 28356 1 .leaf .leaf))) (.node 28520 1 (.node 28518 1 (.node 28517 2 (.node 28364 1 .leaf .leaf) .leaf) (.node 28519 1 .leaf .leaf)) (.node 28598 2 (.node 28526 2 .leaf .leaf) (.node 28599 2 .leaf .leaf)))) (.node 28769 1 (.node 28681 1 (.node 28679 2 (.node 28607 1 (.node 28601 1 .leaf .leaf) .leaf) (.node 28680 1 .leaf .leaf)) (.node 28688 2 (.node 28682 1 .leaf .leaf) (.node 28760 2 .leaf .leaf))) (.node 28814 1 (.node 28796 1 (.node 28787 1 (.node 28778 1 .leaf .leaf) .leaf) (.node 28805 1 .leaf .leaf)) (.node 28832 1 (.node 28823 1 .leaf .leaf) (.node 28841 2 .leaf .leaf))))) (.node 29093 1 (.node 28924 1 (.node 28895 1 (.node 28877 1 (.node 28868 1 (.node 28859 1 .leaf .leaf) .leaf) (.node 28886 1 .leaf .leaf)) (.node 28922 1 (.node 28913 1 (.node 28904 1 .leaf .leaf) .leaf) (.node 28923 1 .leaf .leaf))) (.node 29012 1 (.node 29004 1 (.node 29003 2 (.node 28931 2 .leaf .leaf) .leaf) (.node 29005 2 .leaf .leaf)) (.node 29085 1 (.node 29084 1 .leaf .leaf) (.node 29086 1 .leaf .leaf)))) (.node 29330 1 (.node 29255 2 (.node 29248 1 (.node 29247 1 (.node 29246 2 .leaf .leaf) .leaf) (.node 29249 1 .leaf .leaf)) (.node 29328 2 (.node 29327 2 .leaf .leaf) (.node 29329 1 .leaf .leaf))) (.node 29411 1 (.node 29409 1 (.node 29408 2 (.node 29336 1 .leaf .leaf) .leaf) (.node 29410 1 .leaf .leaf)) (.node 29489 2 (.node 29417 2 .leaf .leaf) (.node 29498 1 .leaf .leaf)))))) (.node 30065 1 (.node 29660 2 (.node 29597 1 (.node 29552 1 (.node 29534 1 (.node 29525 1 (.node 29516 1 .leaf .leaf) .leaf) (.node 29543 1 .leaf .leaf)) (.node 29579 1 (.node 29570 2 (.node 29561 1 .leaf .leaf) .leaf) (.node 29588 1 .leaf .leaf))) (.node 29642 1 (.node 29624 1 (.node 29615 1 (.node 29606 1 .leaf .leaf) .leaf) (.node 29633 1 .leaf .leaf)) (.node 29652 1 (.node 29651 1 .leaf .leaf) (.node 29653 1 .leaf .leaf)))) (.node 29975 2 (.node 29813 1 (.node 29734 2 (.node 29733 1 (.node 29732 2 .leaf .leaf) .leaf) (.node 29741 1 .leaf .leaf)) (.node 29815 1 (.node 29814 1 .leaf .leaf) (.node 29822 1 .leaf .leaf))) (.node 30056 2 (.node 29978 1 (.node 29977 1 (.node 29976 1 .leaf .leaf) .leaf) (.node 29984 2 .leaf .leaf)) (.node 30058 1 (.node 30057 2 .leaf .leaf) (.node 30059 1 .leaf .leaf))))) (.node 30326 1 (.node 30245 1 (.node 30146 2 (.node 30139 1 (.node 30138 1 (.node 30137 2 .leaf .leaf) .leaf) (.node 30140 1 .leaf .leaf)) (.node 30227 1 (.node 30218 2 .leaf .leaf) (.node 30236 1 .leaf .leaf))) (.node 30290 1 (.node 30272 1 (.node 30263 1 (.node 30254 1 .leaf .leaf) .leaf) (.node 30281 1 .leaf .leaf)) (.node 30308 1 (.node 30299 2 .leaf .leaf) (.node 30317 1 .leaf .leaf)))) (.node 30389 2 (.node 30371 1 (.node 30353 1 (.node 30344 1 (.node 30335 1 .leaf .leaf) .leaf) (.node 30362 1 .leaf .leaf)) (.node 30381 1 (.node 30380 1 .leaf .leaf) (.node 30382 1 .leaf .leaf))) (.node 30542 1 (.node 30463 2 (.node 30462 1 (.node 30461 2 .leaf .leaf) .leaf) (.node 30470 1 .leaf .leaf)) (.node 30544 1 (.node 30543 1 .leaf .leaf) (.node 30551 1 .leaf .leaf)))))))))
private def wnaf4W3Tree_L_R : RankBst := (.node 22217 1 wnaf4W3Tree_L_R_L wnaf4W3Tree_L_R_R)
private def wnaf4W3Tree_L : RankBst := (.node 17267 2 wnaf4W3Tree_L_L wnaf4W3Tree_L_R)
private def wnaf4W3Tree_R_L_L : RankBst := (.node 33764 1 (.node 32945 1 (.node 31802 1 (.node 31190 2 (.node 30983 1 (.node 30866 2 (.node 30785 2 (.node 30707 1 (.node 30706 1 (.node 30705 1 .leaf .leaf) .leaf) (.node 30713 2 .leaf .leaf)) (.node 30788 1 (.node 30787 1 (.node 30786 2 .leaf .leaf) .leaf) (.node 30794 1 .leaf .leaf))) (.node 30947 2 (.node 30869 1 (.node 30868 1 (.node 30867 1 .leaf .leaf) .leaf) (.node 30875 2 .leaf .leaf)) (.node 30965 1 (.node 30956 1 .leaf .leaf) (.node 30974 1 .leaf .leaf)))) (.node 31064 1 (.node 31028 2 (.node 31010 1 (.node 31001 1 (.node 30992 1 .leaf .leaf) .leaf) (.node 31019 1 .leaf .leaf)) (.node 31046 1 (.node 31037 1 .leaf .leaf) (.node 31055 1 .leaf .leaf))) (.node 31109 1 (.node 31091 1 (.node 31082 1 (.node 31073 1 .leaf .leaf) .leaf) (.node 31100 1 .leaf .leaf)) (.node 31111 1 (.node 31110 1 .leaf .leaf) (.node 31118 2 .leaf .leaf))))) (.node 31596 1 (.node 31435 1 (.node 31272 1 (.node 31199 1 (.node 31192 2 (.node 31191 1 .leaf .leaf) .leaf) (.node 31271 1 .leaf .leaf)) (.node 31433 2 (.node 31280 1 (.node 31273 1 .leaf .leaf) .leaf) (.node 31434 1 .leaf .leaf))) (.node 31516 1 (.node 31514 2 (.node 31442 2 (.node 31436 1 .leaf .leaf) .leaf) (.node 31515 2 .leaf .leaf)) (.node 31523 1 (.node 31517 1 .leaf .leaf) (.node 31595 2 .leaf .leaf)))) (.node 31721 1 (.node 31685 1 (.node 31604 2 (.node 31598 1 (.node 31597 1 .leaf .leaf) .leaf) (.node 31676 2 .leaf .leaf)) (.node 31703 1 (.node 31694 1 .leaf .leaf) (.node 31712 1 .leaf .leaf))) (.node 31766 1 (.node 31748 1 (.node 31739 1 (.node 31730 1 .leaf .leaf) .leaf) (.node 31757 2 .leaf .leaf)) (.node 31784 1 (.node 31775 1 .leaf .leaf) (.node 31793 1 .leaf .leaf)))))) (.node 32459 1 (.node 32165 1 (.node 31921 2 (.node 31839 1 (.node 31829 1 (.node 31820 1 (.node 31811 1 .leaf .leaf) .leaf) (.node 31838 1 .leaf .leaf)) (.node 31919 2 (.node 31847 2 (.node 31840 1 .leaf .leaf) .leaf) (.node 31920 1 .leaf .leaf))) (.node 32009 1 (.node 32001 1 (.node 32000 1 (.node 31928 1 .leaf .leaf) .leaf) (.node 32002 1 .leaf .leaf)) (.node 32163 1 (.node 32162 2 .leaf .leaf) (.node 32164 1 .leaf .leaf)))) (.node 32326 1 (.node 32246 1 (.node 32244 2 (.node 32243 2 (.node 32171 2 .leaf .leaf) .leaf) (.node 32245 1 .leaf .leaf)) (.node 32324 2 (.node 32252 1 .leaf .leaf) (.node 32325 1 .leaf .leaf))) (.node 32423 1 (.node 32405 2 (.node 32333 2 (.node 32327 1 .leaf .leaf) .leaf) (.node 32414 1 .leaf .leaf)) (.node 32441 1 (.node 32432 1 .leaf .leaf) (.node 32450 1 .leaf .leaf))))) (.node 32650 2 (.node 32540 1 (.node 32504 1 (.node 32486 2 (.node 32477 1 (.node 32468 1 .leaf .leaf) .leaf) (.node 32495 1 .leaf .leaf)) (.node 32522 1 (.node 32513 1 .leaf .leaf) (.node 32531 1 .leaf .leaf))) (.node 32569 1 (.node 32567 1 (.node 32558 1 (.node 32549 1 .leaf .leaf) .leaf) (.node 32568 1 .leaf .leaf)) (.node 32648 2 (.node 32576 2 .leaf .leaf) (.node 32649 1 .leaf .leaf)))) (.node 32894 11 (.node 32738 1 (.node 32730 1 (.node 32729 1 (.node 32657 1 .leaf .leaf) .leaf) (.node 32731 1 .leaf .leaf)) (.node 32892 15 (.node 32891 41 .leaf .leaf) (.node 32893 17 .leaf .leaf))) (.node 32909 45 (.node 32902 46 (.node 32901 5 (.node 32900 3 .leaf .leaf) .leaf) (.node 32903 35 .leaf .leaf)) (.node 32927 14 (.node 32918 14 .leaf .leaf) (.node 32936 7 .leaf .leaf))))))) (.node 33299 45 (.node 33089 19 (.node 33008 4 (.node 32984 16 (.node 32974 17 (.node 32972 8 (.node 32963 1 (.node 32954 1 .leaf .leaf) .leaf) (.node 32973 44 .leaf .leaf)) (.node 32982 8 (.node 32981 6 (.node 32975 6 .leaf .leaf) .leaf) (.node 32983 10 .leaf .leaf))) (.node 32999 4 (.node 32992 10 (.node 32991 13 (.node 32990 9 .leaf .leaf) .leaf) (.node 32993 16 .leaf .leaf)) (.node 33001 10 (.node 33000 3 .leaf .leaf) (.node 33002 40 .leaf .leaf)))) (.node 33062 9 (.node 33053 11 (.node 33035 1 (.node 33026 1 (.node 33017 38 .leaf .leaf) .leaf) (.node 33044 1 .leaf .leaf)) (.node 33055 46 (.node 33054 13 .leaf .leaf) (.node 33056 52 .leaf .leaf))) (.node 33072 20 (.node 33065 6 (.node 33064 46 (.node 33063 13 .leaf .leaf) .leaf) (.node 33071 33 .leaf .leaf)) (.node 33074 9 (.node 33073 7 .leaf .leaf) (.node 33080 14 .leaf .leaf))))) (.node 33206 4 (.node 33144 37 (.node 33134 4 (.node 33116 1 (.node 33107 1 (.node 33098 1 .leaf .leaf) .leaf) (.node 33125 1 .leaf .leaf)) (.node 33137 40 (.node 33136 10 (.node 33135 3 .leaf .leaf) .leaf) (.node 33143 4 .leaf .leaf))) (.node 33170 14 (.node 33152 38 (.node 33146 23 (.node 33145 10 .leaf .leaf) .leaf) (.node 33161 38 .leaf .leaf)) (.node 33188 4 (.node 33179 6 .leaf .leaf) (.node 33197 4 .leaf .leaf)))) (.node 33242 43 (.node 33224 7 (.node 33217 34 (.node 33216 42 (.node 33215 7 .leaf .leaf) .leaf) (.node 33218 16 .leaf .leaf)) (.node 33226 5 (.node 33225 42 .leaf .leaf) (.node 33233 43 .leaf .leaf))) (.node 33287 6 (.node 33269 55 (.node 33260 9 (.node 33251 9 .leaf .leaf) .leaf) (.node 33278 38 .leaf .leaf)) (.node 33297 11 (.node 33296 10 .leaf .leaf) (.node 33298 15 .leaf .leaf)))))) (.node 33461 9 (.node 33387 13 (.node 33341 19 (.node 33314 4 (.node 33307 15 (.node 33306 25 (.node 33305 12 .leaf .leaf) .leaf) (.node 33308 6 .leaf .leaf)) (.node 33323 19 (.node 33316 15 (.node 33315 18 .leaf .leaf) .leaf) (.node 33332 9 .leaf .leaf))) (.node 33378 18 (.node 33368 2 (.node 33359 2 (.node 33350 6 .leaf .leaf) .leaf) (.node 33377 39 .leaf .leaf)) (.node 33380 28 (.node 33379 7 .leaf .leaf) (.node 33386 24 .leaf .leaf)))) (.node 33406 1 (.node 33397 2 (.node 33395 31 (.node 33389 3 (.node 33388 6 .leaf .leaf) .leaf) (.node 33396 18 .leaf .leaf)) (.node 33404 43 (.node 33398 3 .leaf .leaf) (.node 33405 8 .leaf .leaf))) (.node 33449 1 (.node 33431 1 (.node 33422 1 (.node 33413 43 .leaf .leaf) .leaf) (.node 33440 1 .leaf .leaf)) (.node 33459 40 (.node 33458 3 .leaf .leaf) (.node 33460 8 .leaf .leaf))))) (.node 33632 2 (.node 33521 9 (.node 33485 7 (.node 33469 39 (.node 33468 6 (.node 33467 5 .leaf .leaf) .leaf) (.node 33476 2 .leaf .leaf)) (.node 33503 43 (.node 33494 7 .leaf .leaf) (.node 33512 43 .leaf .leaf))) (.node 33623 2 (.node 33621 5 (.node 33620 7 (.node 33530 55 .leaf .leaf) .leaf) (.node 33622 17 .leaf .leaf)) (.node 33630 20 (.node 33629 18 .leaf .leaf) (.node 33631 58 .leaf .leaf)))) (.node 33702 56 (.node 33674 1 (.node 33656 14 (.node 33647 14 (.node 33638 11 .leaf .leaf) .leaf) (.node 33665 2 .leaf .leaf)) (.node 33692 1 (.node 33683 1 .leaf .leaf) (.node 33701 44 .leaf .leaf))) (.node 33728 5 (.node 33710 52 (.node 33704 2 (.node 33703 4 .leaf .leaf) .leaf) (.node 33719 26 .leaf .leaf)) (.node 33746 1 (.node 33737 1 .leaf .leaf) (.node 33755 1 .leaf .leaf)))))))) (.node 35348 1 (.node 34160 1 (.node 33954 54 (.node 33854 1 (.node 33800 9 (.node 33785 28 (.node 33783 49 (.node 33782 47 (.node 33773 1 .leaf .leaf) .leaf) (.node 33784 22 .leaf .leaf)) (.node 33793 1 (.node 33792 49 (.node 33791 45 .leaf .leaf) .leaf) (.node 33794 2 .leaf .leaf))) (.node 33818 1 (.node 33803 1 (.node 33802 1 (.node 33801 1 .leaf .leaf) .leaf) (.node 33809 1 .leaf .leaf)) (.node 33836 1 (.node 33827 1 .leaf .leaf) (.node 33845 1 .leaf .leaf)))) (.node 33908 1 (.node 33872 31 (.node 33865 22 (.node 33864 4 (.node 33863 14 .leaf .leaf) .leaf) (.node 33866 3 .leaf .leaf)) (.node 33890 1 (.node 33881 8 .leaf .leaf) (.node 33899 1 .leaf .leaf))) (.node 33945 8 (.node 33935 1 (.node 33926 1 (.node 33917 1 .leaf .leaf) .leaf) (.node 33944 12 .leaf .leaf)) (.node 33947 57 (.node 33946 2 .leaf .leaf) (.node 33953 26 .leaf .leaf))))) (.node 34097 1 (.node 34026 47 (.node 33989 1 (.node 33971 1 (.node 33962 19 (.node 33955 1 .leaf .leaf) .leaf) (.node 33980 1 .leaf .leaf)) (.node 34016 1 (.node 34007 1 (.node 33998 1 .leaf .leaf) .leaf) (.node 34025 46 .leaf .leaf))) (.node 34061 1 (.node 34043 24 (.node 34034 12 (.node 34027 15 .leaf .leaf) .leaf) (.node 34052 1 .leaf .leaf)) (.node 34079 1 (.node 34070 1 .leaf .leaf) (.node 34088 1 .leaf .leaf)))) (.node 34124 24 (.node 34115 10 (.node 34108 20 (.node 34107 8 (.node 34106 20 .leaf .leaf) .leaf) (.node 34109 14 .leaf .leaf)) (.node 34117 2 (.node 34116 2 .leaf .leaf) (.node 34118 3 .leaf .leaf))) (.node 34134 2 (.node 34127 3 (.node 34126 1 (.node 34125 2 .leaf .leaf) .leaf) (.node 34133 9 .leaf .leaf)) (.node 34142 1 (.node 34135 1 .leaf .leaf) (.node 34151 1 .leaf .leaf)))))) (.node 34700 1 (.node 34439 35 (.node 34349 7 (.node 34189 2 (.node 34187 49 (.node 34178 1 (.node 34169 1 .leaf .leaf) .leaf) (.node 34188 3 .leaf .leaf)) (.node 34198 2 (.node 34197 5 (.node 34196 9 .leaf .leaf) .leaf) (.node 34205 5 .leaf .leaf))) (.node 34430 8 (.node 34352 11 (.node 34351 17 (.node 34350 5 .leaf .leaf) .leaf) (.node 34358 18 .leaf .leaf)) (.node 34432 1 (.node 34431 44 .leaf .leaf) (.node 34433 1 .leaf .leaf)))) (.node 34619 1 (.node 34520 9 (.node 34513 1 (.node 34512 8 (.node 34511 6 .leaf .leaf) .leaf) (.node 34514 1 .leaf .leaf)) (.node 34601 14 (.node 34592 14 .leaf .leaf) (.node 34610 21 .leaf .leaf))) (.node 34664 1 (.node 34646 1 (.node 34637 1 (.node 34628 1 .leaf .leaf) .leaf) (.node 34655 1 .leaf .leaf)) (.node 34682 26 (.node 34673 12 .leaf .leaf) (.node 34691 19 .leaf .leaf))))) (.node 35078 53 (.node 34763 12 (.node 34745 1 (.node 34727 1 (.node 34718 1 (.node 34709 1 .leaf .leaf) .leaf) (.node 34736 1 .leaf .leaf)) (.node 34755 47 (.node 34754 46 .leaf .leaf) (.node 34756 15 .leaf .leaf))) (.node 34916 32 (.node 34837 15 (.node 34836 11 (.node 34835 39 .leaf .leaf) .leaf) (.node 34844 41 .leaf .leaf)) (.node 34918 44 (.node 34917 7 .leaf .leaf) (.node 34925 29 .leaf .leaf)))) (.node 35168 3 (.node 35159 27 (.node 35081 1 (.node 35080 1 (.node 35079 6 .leaf .leaf) .leaf) (.node 35087 5 .leaf .leaf)) (.node 35161 1 (.node 35160 2 .leaf .leaf) (.node 35162 1 .leaf .leaf))) (.node 35249 3 (.node 35242 1 (.node 35241 1 (.node 35240 10 .leaf .leaf) .leaf) (.node 35243 1 .leaf .leaf)) (.node 35330 50 (.node 35321 50 .leaf .leaf) (.node 35339 2 .leaf .leaf))))))) (.node 36538 1 (.node 35969 30 (.node 35564 9 (.node 35438 1 (.node 35393 1 (.node 35375 1 (.node 35366 1 (.node 35357 1 .leaf .leaf) .leaf) (.node 35384 1 .leaf .leaf)) (.node 35420 1 (.node 35411 1 (.node 35402 48 .leaf .leaf) .leaf) (.node 35429 1 .leaf .leaf))) (.node 35483 12 (.node 35465 1 (.node 35456 1 (.node 35447 1 .leaf .leaf) .leaf) (.node 35474 1 .leaf .leaf)) (.node 35485 15 (.node 35484 59 .leaf .leaf) (.node 35492 3 .leaf .leaf)))) (.node 35808 1 (.node 35646 3 (.node 35573 4 (.node 35566 2 (.node 35565 1 .leaf .leaf) .leaf) (.node 35645 25 .leaf .leaf)) (.node 35654 15 (.node 35647 2 .leaf .leaf) (.node 35807 36 .leaf .leaf))) (.node 35889 2 (.node 35816 2 (.node 35810 1 (.node 35809 1 .leaf .leaf) .leaf) (.node 35888 27 .leaf .leaf)) (.node 35891 1 (.node 35890 1 .leaf .leaf) (.node 35897 1 .leaf .leaf))))) (.node 36176 1 (.node 36095 1 (.node 36050 9 (.node 35972 1 (.node 35971 1 (.node 35970 1 .leaf .leaf) .leaf) (.node 35978 45 .leaf .leaf)) (.node 36077 1 (.node 36068 1 (.node 36059 1 .leaf .leaf) .leaf) (.node 36086 1 .leaf .leaf))) (.node 36140 1 (.node 36122 1 (.node 36113 1 (.node 36104 1 .leaf .leaf) .leaf) (.node 36131 48 .leaf .leaf)) (.node 36158 1 (.node 36149 1 .leaf .leaf) (.node 36167 1 .leaf .leaf)))) (.node 36294 1 (.node 36213 1 (.node 36203 1 (.node 36194 1 (.node 36185 1 .leaf .leaf) .leaf) (.node 36212 1 .leaf .leaf)) (.node 36221 12 (.node 36214 1 .leaf .leaf) (.node 36293 22 .leaf .leaf))) (.node 36376 1 (.node 36374 1 (.node 36302 1 (.node 36295 2 .leaf .leaf) .leaf) (.node 36375 1 .leaf .leaf)) (.node 36536 4 (.node 36383 1 .leaf .leaf) (.node 36537 1 .leaf .leaf)))))) (.node 37024 2 (.node 36833 1 (.node 36700 1 (.node 36619 1 (.node 36617 2 (.node 36545 2 (.node 36539 1 .leaf .leaf) .leaf) (.node 36618 2 .leaf .leaf)) (.node 36698 16 (.node 36626 1 (.node 36620 1 .leaf .leaf) .leaf) (.node 36699 1 .leaf .leaf))) (.node 36797 1 (.node 36779 2 (.node 36707 3 (.node 36701 1 .leaf .leaf) .leaf) (.node 36788 1 .leaf .leaf)) (.node 36815 1 (.node 36806 1 .leaf .leaf) (.node 36824 1 .leaf .leaf)))) (.node 36914 1 (.node 36878 1 (.node 36860 60 (.node 36851 1 (.node 36842 1 .leaf .leaf) .leaf) (.node 36869 1 .leaf .leaf)) (.node 36896 1 (.node 36887 1 .leaf .leaf) (.node 36905 1 .leaf .leaf))) (.node 36943 1 (.node 36941 1 (.node 36932 1 (.node 36923 1 .leaf .leaf) .leaf) (.node 36942 1 .leaf .leaf)) (.node 37022 3 (.node 36950 2 .leaf .leaf) (.node 37023 1 .leaf .leaf))))) (.node 37429 1 (.node 37268 1 (.node 37112 1 (.node 37104 1 (.node 37103 1 (.node 37031 1 .leaf .leaf) .leaf) (.node 37105 1 .leaf .leaf)) (.node 37266 1 (.node 37265 2 .leaf .leaf) (.node 37267 1 .leaf .leaf))) (.node 37349 1 (.node 37347 2 (.node 37346 2 (.node 37274 2 .leaf .leaf) .leaf) (.node 37348 1 .leaf .leaf)) (.node 37427 2 (.node 37355 1 .leaf .leaf) (.node 37428 1 .leaf .leaf)))) (.node 37562 1 (.node 37526 1 (.node 37508 2 (.node 37436 2 (.node 37430 1 .leaf .leaf) .leaf) (.node 37517 1 .leaf .leaf)) (.node 37544 1 (.node 37535 1 .leaf .leaf) (.node 37553 1 .leaf .leaf))) (.node 37607 1 (.node 37589 2 (.node 37580 1 (.node 37571 1 .leaf .leaf) .leaf) (.node 37598 1 .leaf .leaf)) (.node 37625 1 (.node 37616 1 .leaf .leaf) (.node 37634 1 .leaf .leaf)))))))))
private def wnaf4W3Tree_R_L_R : RankBst := (.node 41317 15 (.node 39668 1 (.node 38894 2 (.node 38300 1 (.node 38003 2 (.node 37760 1 (.node 37672 1 (.node 37670 1 (.node 37661 1 (.node 37652 1 .leaf .leaf) .leaf) (.node 37671 1 .leaf .leaf)) (.node 37752 1 (.node 37751 2 (.node 37679 2 .leaf .leaf) .leaf) (.node 37753 2 .leaf .leaf))) (.node 37994 2 (.node 37834 1 (.node 37833 1 (.node 37832 1 .leaf .leaf) .leaf) (.node 37841 1 .leaf .leaf)) (.node 37996 1 (.node 37995 1 .leaf .leaf) (.node 37997 1 .leaf .leaf)))) (.node 38159 1 (.node 38084 1 (.node 38077 1 (.node 38076 2 (.node 38075 2 .leaf .leaf) .leaf) (.node 38078 1 .leaf .leaf)) (.node 38157 1 (.node 38156 2 .leaf .leaf) (.node 38158 1 .leaf .leaf))) (.node 38264 1 (.node 38246 1 (.node 38237 2 (.node 38165 2 .leaf .leaf) .leaf) (.node 38255 1 .leaf .leaf)) (.node 38282 1 (.node 38273 1 .leaf .leaf) (.node 38291 1 .leaf .leaf))))) (.node 38561 1 (.node 38390 1 (.node 38345 1 (.node 38327 1 (.node 38318 2 (.node 38309 1 .leaf .leaf) .leaf) (.node 38336 1 .leaf .leaf)) (.node 38372 1 (.node 38363 1 (.node 38354 1 .leaf .leaf) .leaf) (.node 38381 1 .leaf .leaf))) (.node 38480 2 (.node 38401 1 (.node 38400 1 (.node 38399 1 .leaf .leaf) .leaf) (.node 38408 2 .leaf .leaf)) (.node 38482 2 (.node 38481 1 .leaf .leaf) (.node 38489 1 .leaf .leaf)))) (.node 38804 2 (.node 38724 1 (.node 38570 1 (.node 38563 1 (.node 38562 1 .leaf .leaf) .leaf) (.node 38723 2 .leaf .leaf)) (.node 38726 1 (.node 38725 1 .leaf .leaf) (.node 38732 2 .leaf .leaf))) (.node 38885 2 (.node 38807 1 (.node 38806 1 (.node 38805 2 .leaf .leaf) .leaf) (.node 38813 1 .leaf .leaf)) (.node 38887 1 (.node 38886 1 .leaf .leaf) (.node 38888 1 .leaf .leaf)))))) (.node 39463 46 (.node 39128 1 (.node 39047 2 (.node 39002 1 (.node 38984 1 (.node 38975 1 (.node 38966 2 .leaf .leaf) .leaf) (.node 38993 1 .leaf .leaf)) (.node 39029 1 (.node 39020 1 (.node 39011 1 .leaf .leaf) .leaf) (.node 39038 1 .leaf .leaf))) (.node 39092 1 (.node 39074 1 (.node 39065 1 (.node 39056 1 .leaf .leaf) .leaf) (.node 39083 1 .leaf .leaf)) (.node 39110 1 (.node 39101 1 .leaf .leaf) (.node 39119 1 .leaf .leaf)))) (.node 39291 1 (.node 39210 1 (.node 39137 2 (.node 39130 1 (.node 39129 1 .leaf .leaf) .leaf) (.node 39209 2 .leaf .leaf)) (.node 39218 1 (.node 39211 2 .leaf .leaf) (.node 39290 1 .leaf .leaf))) (.node 39454 17 (.node 39452 41 (.node 39299 1 (.node 39292 1 .leaf .leaf) .leaf) (.node 39453 15 .leaf .leaf)) (.node 39461 3 (.node 39455 11 .leaf .leaf) (.node 39462 5 .leaf .leaf))))) (.node 39587 1 (.node 39533 8 (.node 39497 2 (.node 39479 14 (.node 39470 45 (.node 39464 2 .leaf .leaf) .leaf) (.node 39488 14 .leaf .leaf)) (.node 39515 1 (.node 39506 1 .leaf .leaf) (.node 39524 1 .leaf .leaf))) (.node 39551 9 (.node 39536 6 (.node 39535 17 (.node 39534 44 .leaf .leaf) .leaf) (.node 39542 6 .leaf .leaf)) (.node 39569 1 (.node 39560 4 .leaf .leaf) (.node 39578 1 .leaf .leaf)))) (.node 39625 4 (.node 39616 46 (.node 39614 11 (.node 39605 1 (.node 39596 1 .leaf .leaf) .leaf) (.node 39615 13 .leaf .leaf)) (.node 39623 28 (.node 39617 52 .leaf .leaf) (.node 39624 30 .leaf .leaf))) (.node 39635 3 (.node 39633 7 (.node 39632 14 (.node 39626 7 .leaf .leaf) .leaf) (.node 39634 3 .leaf .leaf)) (.node 39650 5 (.node 39641 7 .leaf .leaf) (.node 39659 1 .leaf .leaf))))))) (.node 40264 17 (.node 39911 1 (.node 39785 43 (.node 39731 19 (.node 39697 7 (.node 39695 33 (.node 39686 1 (.node 39677 1 .leaf .leaf) .leaf) (.node 39696 20 .leaf .leaf)) (.node 39713 19 (.node 39704 14 (.node 39698 9 .leaf .leaf) .leaf) (.node 39722 55 .leaf .leaf))) (.node 39776 31 (.node 39758 4 (.node 39749 4 (.node 39740 4 .leaf .leaf) .leaf) (.node 39767 4 .leaf .leaf)) (.node 39778 51 (.node 39777 18 .leaf .leaf) (.node 39779 21 .leaf .leaf)))) (.node 39848 1 (.node 39812 1 (.node 39794 43 (.node 39787 51 (.node 39786 8 .leaf .leaf) .leaf) (.node 39803 55 .leaf .leaf)) (.node 39830 1 (.node 39821 1 .leaf .leaf) (.node 39839 1 .leaf .leaf))) (.node 39875 4 (.node 39859 15 (.node 39858 11 (.node 39857 10 .leaf .leaf) .leaf) (.node 39866 12 .leaf .leaf)) (.node 39893 9 (.node 39884 19 .leaf .leaf) (.node 39902 1 .leaf .leaf))))) (.node 39983 1 (.node 39950 3 (.node 39940 5 (.node 39938 15 (.node 39929 1 (.node 39920 1 .leaf .leaf) .leaf) (.node 39939 18 .leaf .leaf)) (.node 39948 13 (.node 39947 24 (.node 39941 8 .leaf .leaf) .leaf) (.node 39949 2 .leaf .leaf))) (.node 39965 3 (.node 39958 1 (.node 39957 4 (.node 39956 48 .leaf .leaf) .leaf) (.node 39959 3 .leaf .leaf)) (.node 39967 1 (.node 39966 3 .leaf .leaf) (.node 39974 1 .leaf .leaf)))) (.node 40030 6 (.node 40020 6 (.node 40010 1 (.node 40001 1 (.node 39992 1 .leaf .leaf) .leaf) (.node 40019 13 .leaf .leaf)) (.node 40028 46 (.node 40021 44 .leaf .leaf) (.node 40029 47 .leaf .leaf))) (.node 40184 11 (.node 40182 15 (.node 40181 41 (.node 40037 17 .leaf .leaf) .leaf) (.node 40183 17 .leaf .leaf)) (.node 40262 8 (.node 40190 3 .leaf .leaf) (.node 40263 44 .leaf .leaf)))))) (.node 40757 5 (.node 40523 43 (.node 40442 38 (.node 40345 46 (.node 40343 11 (.node 40271 6 (.node 40265 6 .leaf .leaf) .leaf) (.node 40344 13 .leaf .leaf)) (.node 40424 4 (.node 40352 9 (.node 40346 52 .leaf .leaf) .leaf) (.node 40433 4 .leaf .leaf))) (.node 40487 4 (.node 40469 6 (.node 40460 14 (.node 40451 38 .leaf .leaf) .leaf) (.node 40478 4 .leaf .leaf)) (.node 40505 7 (.node 40496 4 .leaf .leaf) (.node 40514 7 .leaf .leaf)))) (.node 40588 15 (.node 40568 38 (.node 40550 9 (.node 40541 9 (.node 40532 43 .leaf .leaf) .leaf) (.node 40559 55 .leaf .leaf)) (.node 40586 10 (.node 40577 6 .leaf .leaf) (.node 40587 11 .leaf .leaf))) (.node 40676 24 (.node 40668 18 (.node 40667 39 (.node 40595 12 .leaf .leaf) .leaf) (.node 40669 7 .leaf .leaf)) (.node 40749 40 (.node 40748 3 .leaf .leaf) (.node 40750 8 .leaf .leaf))))) (.node 41171 8 (.node 40994 2 (.node 40919 18 (.node 40912 17 (.node 40911 5 (.node 40910 7 .leaf .leaf) .leaf) (.node 40913 2 .leaf .leaf)) (.node 40992 56 (.node 40991 44 .leaf .leaf) (.node 40993 4 .leaf .leaf))) (.node 41075 28 (.node 41073 49 (.node 41072 47 (.node 41000 52 .leaf .leaf) .leaf) (.node 41074 22 .leaf .leaf)) (.node 41153 14 (.node 41081 45 .leaf .leaf) (.node 41162 31 .leaf .leaf)))) (.node 41252 19 (.node 41216 1 (.node 41198 1 (.node 41189 1 (.node 41180 1 .leaf .leaf) .leaf) (.node 41207 1 .leaf .leaf)) (.node 41234 12 (.node 41225 1 .leaf .leaf) (.node 41243 26 .leaf .leaf))) (.node 41297 1 (.node 41279 1 (.node 41270 1 (.node 41261 1 .leaf .leaf) .leaf) (.node 41288 1 .leaf .leaf)) (.node 41315 46 (.node 41306 1 .leaf .leaf) (.node 41316 47 .leaf .leaf)))))))) (.node 43828 1 (.node 42647 1 (.node 41990 1 (.node 41729 35 (.node 41639 7 (.node 41405 10 (.node 41397 8 (.node 41396 20 (.node 41324 12 .leaf .leaf) .leaf) (.node 41398 20 .leaf .leaf)) (.node 41479 2 (.node 41478 3 (.node 41477 49 .leaf .leaf) .leaf) (.node 41486 9 .leaf .leaf))) (.node 41720 8 (.node 41642 11 (.node 41641 17 (.node 41640 5 .leaf .leaf) .leaf) (.node 41648 18 .leaf .leaf)) (.node 41722 1 (.node 41721 44 .leaf .leaf) (.node 41723 1 .leaf .leaf)))) (.node 41909 1 (.node 41810 9 (.node 41803 1 (.node 41802 8 (.node 41801 6 .leaf .leaf) .leaf) (.node 41804 1 .leaf .leaf)) (.node 41891 14 (.node 41882 14 .leaf .leaf) (.node 41900 21 .leaf .leaf))) (.node 41954 1 (.node 41936 1 (.node 41927 1 (.node 41918 1 .leaf .leaf) .leaf) (.node 41945 1 .leaf .leaf)) (.node 41972 26 (.node 41963 12 .leaf .leaf) (.node 41981 19 .leaf .leaf))))) (.node 42369 6 (.node 42125 39 (.node 42035 1 (.node 42017 1 (.node 42008 1 (.node 41999 1 .leaf .leaf) .leaf) (.node 42026 1 .leaf .leaf)) (.node 42046 15 (.node 42045 47 (.node 42044 46 .leaf .leaf) .leaf) (.node 42053 12 .leaf .leaf))) (.node 42207 7 (.node 42134 41 (.node 42127 15 (.node 42126 11 .leaf .leaf) .leaf) (.node 42206 32 .leaf .leaf)) (.node 42215 29 (.node 42208 44 .leaf .leaf) (.node 42368 53 .leaf .leaf)))) (.node 42530 10 (.node 42450 2 (.node 42377 5 (.node 42371 1 (.node 42370 1 .leaf .leaf) .leaf) (.node 42449 27 .leaf .leaf)) (.node 42452 1 (.node 42451 1 .leaf .leaf) (.node 42458 3 .leaf .leaf))) (.node 42611 50 (.node 42533 1 (.node 42532 1 (.node 42531 1 .leaf .leaf) .leaf) (.node 42539 3 .leaf .leaf)) (.node 42629 2 (.node 42620 50 .leaf .leaf) (.node 42638 1 .leaf .leaf)))))) (.node 43260 1 (.node 42855 1 (.node 42737 1 (.node 42692 48 (.node 42674 1 (.node 42665 1 (.node 42656 1 .leaf .leaf) .leaf) (.node 42683 1 .leaf .leaf)) (.node 42719 1 (.node 42710 1 (.node 42701 1 .leaf .leaf) .leaf) (.node 42728 1 .leaf .leaf))) (.node 42774 59 (.node 42764 1 (.node 42755 1 (.node 42746 1 .leaf .leaf) .leaf) (.node 42773 12 .leaf .leaf)) (.node 42782 3 (.node 42775 15 .leaf .leaf) (.node 42854 9 .leaf .leaf)))) (.node 43099 1 (.node 42937 2 (.node 42935 25 (.node 42863 4 (.node 42856 2 .leaf .leaf) .leaf) (.node 42936 3 .leaf .leaf)) (.node 43097 36 (.node 42944 15 .leaf .leaf) (.node 43098 1 .leaf .leaf))) (.node 43180 1 (.node 43178 27 (.node 43106 2 (.node 43100 1 .leaf .leaf) .leaf) (.node 43179 2 .leaf .leaf)) (.node 43187 1 (.node 43181 1 .leaf .leaf) (.node 43259 30 .leaf .leaf))))) (.node 43466 1 (.node 43385 1 (.node 43349 1 (.node 43268 45 (.node 43262 1 (.node 43261 1 .leaf .leaf) .leaf) (.node 43340 9 .leaf .leaf)) (.node 43367 1 (.node 43358 1 .leaf .leaf) (.node 43376 1 .leaf .leaf))) (.node 43430 1 (.node 43412 1 (.node 43403 1 (.node 43394 1 .leaf .leaf) .leaf) (.node 43421 48 .leaf .leaf)) (.node 43448 1 (.node 43439 1 .leaf .leaf) (.node 43457 1 .leaf .leaf)))) (.node 43584 1 (.node 43503 1 (.node 43493 1 (.node 43484 1 (.node 43475 1 .leaf .leaf) .leaf) (.node 43502 1 .leaf .leaf)) (.node 43511 12 (.node 43504 1 .leaf .leaf) (.node 43583 22 .leaf .leaf))) (.node 43666 1 (.node 43664 1 (.node 43592 1 (.node 43585 2 .leaf .leaf) .leaf) (.node 43665 1 .leaf .leaf)) (.node 43826 4 (.node 43673 1 .leaf .leaf) (.node 43827 1 .leaf .leaf))))))) (.node 44942 1 (.node 44314 2 (.node 44123 1 (.node 43990 1 (.node 43909 1 (.node 43907 2 (.node 43835 2 (.node 43829 1 .leaf .leaf) .leaf) (.node 43908 2 .leaf .leaf)) (.node 43988 16 (.node 43916 1 (.node 43910 1 .leaf .leaf) .leaf) (.node 43989 1 .leaf .leaf))) (.node 44087 1 (.node 44069 2 (.node 43997 3 (.node 43991 1 .leaf .leaf) .leaf) (.node 44078 1 .leaf .leaf)) (.node 44105 1 (.node 44096 1 .leaf .leaf) (.node 44114 1 .leaf .leaf)))) (.node 44204 1 (.node 44168 1 (.node 44150 60 (.node 44141 1 (.node 44132 1 .leaf .leaf) .leaf) (.node 44159 1 .leaf .leaf)) (.node 44186 1 (.node 44177 1 .leaf .leaf) (.node 44195 1 .leaf .leaf))) (.node 44233 1 (.node 44231 1 (.node 44222 1 (.node 44213 1 .leaf .leaf) .leaf) (.node 44232 1 .leaf .leaf)) (.node 44312 3 (.node 44240 2 .leaf .leaf) (.node 44313 1 .leaf .leaf))))) (.node 44720 1 (.node 44564 2 (.node 44402 1 (.node 44394 1 (.node 44393 1 (.node 44321 1 .leaf .leaf) .leaf) (.node 44395 1 .leaf .leaf)) (.node 44557 1 (.node 44556 1 (.node 44555 2 .leaf .leaf) .leaf) (.node 44558 1 .leaf .leaf))) (.node 44645 1 (.node 44638 1 (.node 44637 2 (.node 44636 2 .leaf .leaf) .leaf) (.node 44639 1 .leaf .leaf)) (.node 44718 1 (.node 44717 2 .leaf .leaf) (.node 44719 1 .leaf .leaf)))) (.node 44861 1 (.node 44825 1 (.node 44807 1 (.node 44798 2 (.node 44726 2 .leaf .leaf) .leaf) (.node 44816 1 .leaf .leaf)) (.node 44843 1 (.node 44834 1 .leaf .leaf) (.node 44852 1 .leaf .leaf))) (.node 44906 1 (.node 44888 1 (.node 44879 2 (.node 44870 1 .leaf .leaf) .leaf) (.node 44897 1 .leaf .leaf)) (.node 44924 1 (.node 44915 1 .leaf .leaf) (.node 44933 1 .leaf .leaf)))))) (.node 45599 1 (.node 45365 2 (.node 45122 1 (.node 44969 2 (.node 44961 1 (.node 44960 1 (.node 44951 1 .leaf .leaf) .leaf) (.node 44962 1 .leaf .leaf)) (.node 45043 2 (.node 45042 1 (.node 45041 2 .leaf .leaf) .leaf) (.node 45050 1 .leaf .leaf))) (.node 45285 1 (.node 45131 1 (.node 45124 1 (.node 45123 1 .leaf .leaf) .leaf) (.node 45284 2 .leaf .leaf)) (.node 45287 1 (.node 45286 1 .leaf .leaf) (.node 45293 2 .leaf .leaf)))) (.node 45455 2 (.node 45446 2 (.node 45368 1 (.node 45367 1 (.node 45366 2 .leaf .leaf) .leaf) (.node 45374 1 .leaf .leaf)) (.node 45448 1 (.node 45447 1 .leaf .leaf) (.node 45449 1 .leaf .leaf))) (.node 45563 1 (.node 45545 1 (.node 45536 1 (.node 45527 2 .leaf .leaf) .leaf) (.node 45554 1 .leaf .leaf)) (.node 45581 1 (.node 45572 1 .leaf .leaf) (.node 45590 1 .leaf .leaf))))) (.node 45851 1 (.node 45680 1 (.node 45644 1 (.node 45626 1 (.node 45617 1 (.node 45608 2 .leaf .leaf) .leaf) (.node 45635 1 .leaf .leaf)) (.node 45662 1 (.node 45653 1 .leaf .leaf) (.node 45671 1 .leaf .leaf))) (.node 45770 2 (.node 45691 1 (.node 45690 1 (.node 45689 1 .leaf .leaf) .leaf) (.node 45698 2 .leaf .leaf)) (.node 45772 2 (.node 45771 1 .leaf .leaf) (.node 45779 1 .leaf .leaf)))) (.node 46023 8 (.node 46014 39 (.node 45860 1 (.node 45853 1 (.node 45852 1 .leaf .leaf) .leaf) (.node 46013 5 .leaf .leaf)) (.node 46016 11 (.node 46015 41 .leaf .leaf) (.node 46022 6 .leaf .leaf))) (.node 46033 46 (.node 46031 9 (.node 46025 6 (.node 46024 10 .leaf .leaf) .leaf) (.node 46032 13 .leaf .leaf)) (.node 46040 33 (.node 46034 6 .leaf .leaf) (.node 46041 20 .leaf .leaf)))))))))
private def wnaf4W3Tree_R_L : RankBst := (.node 37643 1 wnaf4W3Tree_R_L_L wnaf4W3Tree_R_L_R)
private def wnaf4W3Tree_R_R_L : RankBst := (.node 46868 1 (.node 46374 8 (.node 46211 38 (.node 46124 7 (.node 46086 3 (.node 46067 55 (.node 46052 3 (.node 46050 8 (.node 46049 14 (.node 46043 9 .leaf .leaf) .leaf) (.node 46051 7 .leaf .leaf)) (.node 46060 6 (.node 46059 18 (.node 46058 19 .leaf .leaf) .leaf) (.node 46061 3 .leaf .leaf))) (.node 46077 3 (.node 46070 3 (.node 46069 3 (.node 46068 3 .leaf .leaf) .leaf) (.node 46076 19 .leaf .leaf)) (.node 46079 3 (.node 46078 3 .leaf .leaf) (.node 46085 4 .leaf .leaf)))) (.node 46105 29 (.node 46096 2 (.node 46094 3 (.node 46088 3 (.node 46087 3 .leaf .leaf) .leaf) (.node 46095 8 .leaf .leaf)) (.node 46103 40 (.node 46097 35 .leaf .leaf) (.node 46104 32 .leaf .leaf))) (.node 46115 16 (.node 46113 13 (.node 46112 9 (.node 46106 16 .leaf .leaf) .leaf) (.node 46114 10 .leaf .leaf)) (.node 46122 18 (.node 46121 14 .leaf .leaf) (.node 46123 7 .leaf .leaf))))) (.node 46168 3 (.node 46149 3 (.node 46139 9 (.node 46132 4 (.node 46131 54 (.node 46130 21 .leaf .leaf) .leaf) (.node 46133 3 .leaf .leaf)) (.node 46142 3 (.node 46141 4 (.node 46140 18 .leaf .leaf) .leaf) (.node 46148 19 .leaf .leaf))) (.node 46159 3 (.node 46157 4 (.node 46151 3 (.node 46150 3 .leaf .leaf) .leaf) (.node 46158 3 .leaf .leaf)) (.node 46166 4 (.node 46160 3 .leaf .leaf) (.node 46167 3 .leaf .leaf)))) (.node 46187 40 (.node 46178 40 (.node 46176 3 (.node 46175 1 (.node 46169 3 .leaf .leaf) .leaf) (.node 46177 5 .leaf .leaf)) (.node 46185 3 (.node 46184 4 .leaf .leaf) (.node 46186 10 .leaf .leaf))) (.node 46202 38 (.node 46195 10 (.node 46194 37 (.node 46193 4 .leaf .leaf) .leaf) (.node 46196 23 .leaf .leaf)) (.node 46204 17 (.node 46203 37 .leaf .leaf) (.node 46205 23 .leaf .leaf)))))) (.node 46293 3 (.node 46250 3 (.node 46231 3 (.node 46221 5 (.node 46214 4 (.node 46213 17 (.node 46212 13 .leaf .leaf) .leaf) (.node 46220 14 .leaf .leaf)) (.node 46229 6 (.node 46223 3 (.node 46222 6 .leaf .leaf) .leaf) (.node 46230 3 .leaf .leaf))) (.node 46241 3 (.node 46239 3 (.node 46238 4 (.node 46232 3 .leaf .leaf) .leaf) (.node 46240 3 .leaf .leaf)) (.node 46248 3 (.node 46247 4 .leaf .leaf) (.node 46249 3 .leaf .leaf)))) (.node 46274 38 (.node 46265 38 (.node 46258 10 (.node 46257 37 (.node 46256 4 .leaf .leaf) .leaf) (.node 46259 23 .leaf .leaf)) (.node 46267 17 (.node 46266 37 .leaf .leaf) (.node 46268 23 .leaf .leaf))) (.node 46284 5 (.node 46277 4 (.node 46276 17 (.node 46275 13 .leaf .leaf) .leaf) (.node 46283 14 .leaf .leaf)) (.node 46286 3 (.node 46285 6 .leaf .leaf) (.node 46292 6 .leaf .leaf))))) (.node 46331 3 (.node 46312 3 (.node 46303 3 (.node 46301 4 (.node 46295 3 (.node 46294 3 .leaf .leaf) .leaf) (.node 46302 3 .leaf .leaf)) (.node 46310 4 (.node 46304 3 .leaf .leaf) (.node 46311 3 .leaf .leaf))) (.node 46322 3 (.node 46320 3 (.node 46319 4 (.node 46313 3 .leaf .leaf) .leaf) (.node 46321 3 .leaf .leaf)) (.node 46329 3 (.node 46328 4 .leaf .leaf) (.node 46330 3 .leaf .leaf)))) (.node 46355 7 (.node 46346 7 (.node 46339 5 (.node 46338 6 (.node 46337 2 .leaf .leaf) .leaf) (.node 46340 1 .leaf .leaf)) (.node 46348 34 (.node 46347 42 .leaf .leaf) (.node 46349 16 .leaf .leaf))) (.node 46365 8 (.node 46358 40 (.node 46357 5 (.node 46356 42 .leaf .leaf) .leaf) (.node 46364 43 .leaf .leaf)) (.node 46367 21 (.node 46366 15 .leaf .leaf) (.node 46373 43 .leaf .leaf))))))) (.node 46545 8 (.node 46456 15 (.node 46418 5 (.node 46394 23 (.node 46384 51 (.node 46382 9 (.node 46376 40 (.node 46375 15 .leaf .leaf) .leaf) (.node 46383 54 .leaf .leaf)) (.node 46392 37 (.node 46391 9 (.node 46385 10 .leaf .leaf) .leaf) (.node 46393 10 .leaf .leaf))) (.node 46409 38 (.node 46402 3 (.node 46401 5 (.node 46400 55 .leaf .leaf) .leaf) (.node 46403 4 .leaf .leaf)) (.node 46411 3 (.node 46410 3 .leaf .leaf) (.node 46412 3 .leaf .leaf)))) (.node 46437 42 (.node 46428 6 (.node 46421 9 (.node 46420 39 (.node 46419 6 .leaf .leaf) .leaf) (.node 46427 2 .leaf .leaf)) (.node 46430 1 (.node 46429 5 .leaf .leaf) (.node 46436 7 .leaf .leaf))) (.node 46447 5 (.node 46445 7 (.node 46439 16 (.node 46438 34 .leaf .leaf) .leaf) (.node 46446 42 .leaf .leaf)) (.node 46454 43 (.node 46448 40 .leaf .leaf) (.node 46455 8 .leaf .leaf))))) (.node 46502 4 (.node 46481 9 (.node 46466 40 (.node 46464 8 (.node 46463 43 (.node 46457 21 .leaf .leaf) .leaf) (.node 46465 15 .leaf .leaf)) (.node 46474 51 (.node 46473 54 (.node 46472 9 .leaf .leaf) .leaf) (.node 46475 10 .leaf .leaf))) (.node 46491 5 (.node 46484 23 (.node 46483 10 (.node 46482 37 .leaf .leaf) .leaf) (.node 46490 55 .leaf .leaf)) (.node 46493 4 (.node 46492 3 .leaf .leaf) (.node 46500 1 .leaf .leaf)))) (.node 46526 7 (.node 46517 2 (.node 46510 39 (.node 46509 6 (.node 46508 5 .leaf .leaf) .leaf) (.node 46511 9 .leaf .leaf)) (.node 46519 5 (.node 46518 6 .leaf .leaf) (.node 46520 1 .leaf .leaf))) (.node 46536 42 (.node 46529 16 (.node 46528 34 (.node 46527 42 .leaf .leaf) .leaf) (.node 46535 7 .leaf .leaf)) (.node 46538 40 (.node 46537 5 .leaf .leaf) (.node 46544 43 .leaf .leaf)))))) (.node 46652 1 (.node 46589 10 (.node 46565 10 (.node 46555 15 (.node 46553 43 (.node 46547 21 (.node 46546 15 .leaf .leaf) .leaf) (.node 46554 8 .leaf .leaf)) (.node 46563 54 (.node 46562 9 (.node 46556 40 .leaf .leaf) .leaf) (.node 46564 51 .leaf .leaf))) (.node 46580 3 (.node 46573 10 (.node 46572 37 (.node 46571 55 .leaf .leaf) .leaf) (.node 46574 23 .leaf .leaf)) (.node 46582 8 (.node 46581 40 .leaf .leaf) (.node 46583 9 .leaf .leaf)))) (.node 46608 42 (.node 46599 42 (.node 46592 45 (.node 46591 22 (.node 46590 30 .leaf .leaf) .leaf) (.node 46598 36 .leaf .leaf)) (.node 46601 11 (.node 46600 51 .leaf .leaf) (.node 46607 12 .leaf .leaf))) (.node 46618 1 (.node 46616 26 (.node 46610 40 (.node 46609 10 .leaf .leaf) .leaf) (.node 46617 54 .leaf .leaf)) (.node 46634 1 (.node 46625 19 .leaf .leaf) (.node 46643 1 .leaf .leaf))))) (.node 46814 1 (.node 46760 45 (.node 46751 3 (.node 46744 17 (.node 46743 15 (.node 46742 41 .leaf .leaf) .leaf) (.node 46745 11 .leaf .leaf)) (.node 46753 46 (.node 46752 5 .leaf .leaf) (.node 46754 2 .leaf .leaf))) (.node 46778 14 (.node 46763 16 (.node 46762 29 (.node 46761 8 .leaf .leaf) .leaf) (.node 46769 14 .leaf .leaf)) (.node 46796 1 (.node 46787 2 .leaf .leaf) (.node 46805 1 .leaf .leaf)))) (.node 46841 9 (.node 46832 6 (.node 46825 17 (.node 46824 44 (.node 46823 8 .leaf .leaf) .leaf) (.node 46826 6 .leaf .leaf)) (.node 46834 10 (.node 46833 8 .leaf .leaf) (.node 46835 16 .leaf .leaf))) (.node 46851 1 (.node 46844 16 (.node 46843 1 (.node 46842 13 .leaf .leaf) .leaf) (.node 46850 4 .leaf .leaf)) (.node 46853 1 (.node 46852 1 .leaf .leaf) (.node 46859 1 .leaf .leaf)))))))) (.node 47381 1 (.node 47102 1 (.node 47015 3 (.node 46958 1 (.node 46915 4 (.node 46905 13 (.node 46895 1 (.node 46886 1 (.node 46877 1 .leaf .leaf) .leaf) (.node 46904 11 .leaf .leaf)) (.node 46913 28 (.node 46907 52 (.node 46906 46 .leaf .leaf) .leaf) (.node 46914 30 .leaf .leaf))) (.node 46925 3 (.node 46923 7 (.node 46922 14 (.node 46916 7 .leaf .leaf) .leaf) (.node 46924 3 .leaf .leaf)) (.node 46940 5 (.node 46931 7 .leaf .leaf) (.node 46949 1 .leaf .leaf)))) (.node 46996 7 (.node 46987 7 (.node 46985 33 (.node 46976 1 (.node 46967 1 .leaf .leaf) .leaf) (.node 46986 20 .leaf .leaf)) (.node 46994 14 (.node 46988 9 .leaf .leaf) (.node 46995 8 .leaf .leaf))) (.node 47006 3 (.node 47004 18 (.node 47003 19 (.node 46997 3 .leaf .leaf) .leaf) (.node 47005 6 .leaf .leaf)) (.node 47013 3 (.node 47012 55 .leaf .leaf) (.node 47014 3 .leaf .leaf))))) (.node 47059 3 (.node 47040 3 (.node 47030 4 (.node 47023 3 (.node 47022 3 (.node 47021 19 .leaf .leaf) .leaf) (.node 47024 3 .leaf .leaf)) (.node 47033 3 (.node 47032 3 (.node 47031 3 .leaf .leaf) .leaf) (.node 47039 4 .leaf .leaf))) (.node 47050 3 (.node 47048 4 (.node 47042 3 (.node 47041 3 .leaf .leaf) .leaf) (.node 47049 3 .leaf .leaf)) (.node 47057 4 (.node 47051 3 .leaf .leaf) (.node 47058 3 .leaf .leaf)))) (.node 47078 3 (.node 47069 21 (.node 47067 18 (.node 47066 31 (.node 47060 3 .leaf .leaf) .leaf) (.node 47068 51 .leaf .leaf)) (.node 47076 8 (.node 47075 43 .leaf .leaf) (.node 47077 51 .leaf .leaf))) (.node 47093 55 (.node 47086 1 (.node 47085 18 (.node 47084 43 .leaf .leaf) .leaf) (.node 47087 6 .leaf .leaf)) (.node 47095 1 (.node 47094 5 .leaf .leaf) (.node 47096 2 .leaf .leaf)))))) (.node 47228 15 (.node 47141 1 (.node 47122 1 (.node 47112 1 (.node 47105 1 (.node 47104 1 (.node 47103 1 .leaf .leaf) .leaf) (.node 47111 1 .leaf .leaf)) (.node 47120 1 (.node 47114 1 (.node 47113 1 .leaf .leaf) .leaf) (.node 47121 1 .leaf .leaf))) (.node 47132 1 (.node 47130 1 (.node 47129 1 (.node 47123 1 .leaf .leaf) .leaf) (.node 47131 1 .leaf .leaf)) (.node 47139 1 (.node 47138 1 .leaf .leaf) (.node 47140 1 .leaf .leaf)))) (.node 47165 4 (.node 47156 12 (.node 47149 15 (.node 47148 11 (.node 47147 10 .leaf .leaf) .leaf) (.node 47150 45 .leaf .leaf)) (.node 47158 15 (.node 47157 25 .leaf .leaf) (.node 47159 6 .leaf .leaf))) (.node 47192 1 (.node 47174 19 (.node 47167 15 (.node 47166 18 .leaf .leaf) .leaf) (.node 47183 9 .leaf .leaf)) (.node 47210 1 (.node 47201 1 .leaf .leaf) (.node 47219 1 .leaf .leaf))))) (.node 47291 1 (.node 47247 4 (.node 47238 13 (.node 47231 8 (.node 47230 5 (.node 47229 18 .leaf .leaf) .leaf) (.node 47237 24 .leaf .leaf)) (.node 47240 3 (.node 47239 2 .leaf .leaf) (.node 47246 48 .leaf .leaf))) (.node 47257 1 (.node 47255 3 (.node 47249 3 (.node 47248 1 .leaf .leaf) .leaf) (.node 47256 3 .leaf .leaf)) (.node 47273 1 (.node 47264 1 .leaf .leaf) (.node 47282 1 .leaf .leaf)))) (.node 47321 21 (.node 47312 6 (.node 47310 6 (.node 47309 13 (.node 47300 1 .leaf .leaf) .leaf) (.node 47311 44 .leaf .leaf)) (.node 47319 47 (.node 47318 46 .leaf .leaf) (.node 47320 6 .leaf .leaf))) (.node 47345 43 (.node 47329 27 (.node 47328 42 (.node 47327 17 .leaf .leaf) .leaf) (.node 47336 48 .leaf .leaf)) (.node 47363 1 (.node 47354 19 .leaf .leaf) (.node 47372 1 .leaf .leaf))))))) (.node 47804 7 (.node 47633 11 (.node 47555 6 (.node 47498 14 (.node 47480 3 (.node 47473 17 (.node 47472 15 (.node 47471 41 .leaf .leaf) .leaf) (.node 47474 11 .leaf .leaf)) (.node 47483 35 (.node 47482 46 (.node 47481 5 .leaf .leaf) .leaf) (.node 47489 45 .leaf .leaf))) (.node 47543 1 (.node 47525 1 (.node 47516 7 (.node 47507 14 .leaf .leaf) .leaf) (.node 47534 1 .leaf .leaf)) (.node 47553 44 (.node 47552 8 .leaf .leaf) (.node 47554 17 .leaf .leaf)))) (.node 47579 4 (.node 47570 9 (.node 47563 10 (.node 47562 8 (.node 47561 6 .leaf .leaf) .leaf) (.node 47564 16 .leaf .leaf)) (.node 47572 10 (.node 47571 13 .leaf .leaf) (.node 47573 16 .leaf .leaf))) (.node 47597 38 (.node 47582 40 (.node 47581 10 (.node 47580 3 .leaf .leaf) .leaf) (.node 47588 4 .leaf .leaf)) (.node 47615 1 (.node 47606 1 .leaf .leaf) (.node 47624 1 .leaf .leaf))))) (.node 47715 3 (.node 47653 7 (.node 47643 13 (.node 47636 52 (.node 47635 46 (.node 47634 13 .leaf .leaf) .leaf) (.node 47642 9 .leaf .leaf)) (.node 47651 33 (.node 47645 6 (.node 47644 46 .leaf .leaf) .leaf) (.node 47652 20 .leaf .leaf))) (.node 47687 1 (.node 47669 19 (.node 47660 14 (.node 47654 9 .leaf .leaf) .leaf) (.node 47678 1 .leaf .leaf)) (.node 47705 1 (.node 47696 1 .leaf .leaf) (.node 47714 4 .leaf .leaf)))) (.node 47750 14 (.node 47725 10 (.node 47723 4 (.node 47717 40 (.node 47716 10 .leaf .leaf) .leaf) (.node 47724 37 .leaf .leaf)) (.node 47732 38 (.node 47726 23 .leaf .leaf) (.node 47741 38 .leaf .leaf))) (.node 47795 7 (.node 47777 4 (.node 47768 4 (.node 47759 6 .leaf .leaf) .leaf) (.node 47786 4 .leaf .leaf)) (.node 47797 34 (.node 47796 42 .leaf .leaf) (.node 47798 16 .leaf .leaf)))))) (.node 47977 2 (.node 47895 18 (.node 47876 10 (.node 47831 9 (.node 47813 43 (.node 47806 5 (.node 47805 42 .leaf .leaf) .leaf) (.node 47822 43 .leaf .leaf)) (.node 47858 38 (.node 47849 55 (.node 47840 9 .leaf .leaf) .leaf) (.node 47867 6 .leaf .leaf))) (.node 47886 25 (.node 47879 45 (.node 47878 15 (.node 47877 11 .leaf .leaf) .leaf) (.node 47885 12 .leaf .leaf)) (.node 47888 6 (.node 47887 15 .leaf .leaf) (.node 47894 4 .leaf .leaf)))) (.node 47958 18 (.node 47930 6 (.node 47912 9 (.node 47903 19 (.node 47896 15 .leaf .leaf) .leaf) (.node 47921 19 .leaf .leaf)) (.node 47948 2 (.node 47939 2 .leaf .leaf) (.node 47957 39 .leaf .leaf))) (.node 47968 6 (.node 47966 24 (.node 47960 28 (.node 47959 7 .leaf .leaf) .leaf) (.node 47967 13 .leaf .leaf)) (.node 47975 31 (.node 47969 3 .leaf .leaf) (.node 47976 18 .leaf .leaf))))) (.node 48065 7 (.node 48029 1 (.node 47993 43 (.node 47985 8 (.node 47984 43 (.node 47978 3 .leaf .leaf) .leaf) (.node 47986 1 .leaf .leaf)) (.node 48011 1 (.node 48002 1 .leaf .leaf) (.node 48020 1 .leaf .leaf))) (.node 48047 5 (.node 48040 8 (.node 48039 40 (.node 48038 3 .leaf .leaf) .leaf) (.node 48041 9 .leaf .leaf)) (.node 48049 39 (.node 48048 6 .leaf .leaf) (.node 48056 2 .leaf .leaf)))) (.node 48203 2 (.node 48110 55 (.node 48092 43 (.node 48083 43 (.node 48074 7 .leaf .leaf) .leaf) (.node 48101 9 .leaf .leaf)) (.node 48201 5 (.node 48200 7 .leaf .leaf) (.node 48202 17 .leaf .leaf))) (.node 48218 11 (.node 48211 58 (.node 48210 20 (.node 48209 18 .leaf .leaf) .leaf) (.node 48212 2 .leaf .leaf)) (.node 48236 14 (.node 48227 14 .leaf .leaf) (.node 48245 2 .leaf .leaf)))))))))
private def wnaf4W3Tree_R_R_R : RankBst := (.node 52106 1 (.node 49739 27 (.node 48695 10 (.node 48452 31 (.node 48371 45 (.node 48317 1 (.node 48283 4 (.node 48281 44 (.node 48272 1 (.node 48263 1 .leaf .leaf) .leaf) (.node 48282 56 .leaf .leaf)) (.node 48299 26 (.node 48290 52 (.node 48284 2 .leaf .leaf) .leaf) (.node 48308 5 .leaf .leaf))) (.node 48362 47 (.node 48344 1 (.node 48335 1 (.node 48326 1 .leaf .leaf) .leaf) (.node 48353 1 .leaf .leaf)) (.node 48364 22 (.node 48363 49 .leaf .leaf) (.node 48365 28 .leaf .leaf)))) (.node 48398 1 (.node 48381 1 (.node 48374 2 (.node 48373 1 (.node 48372 49 .leaf .leaf) .leaf) (.node 48380 9 .leaf .leaf)) (.node 48383 1 (.node 48382 1 .leaf .leaf) (.node 48389 1 .leaf .leaf))) (.node 48443 14 (.node 48425 1 (.node 48416 1 (.node 48407 1 .leaf .leaf) .leaf) (.node 48434 1 .leaf .leaf)) (.node 48445 22 (.node 48444 4 .leaf .leaf) (.node 48446 3 .leaf .leaf))))) (.node 48578 1 (.node 48526 2 (.node 48497 1 (.node 48479 1 (.node 48470 1 (.node 48461 8 .leaf .leaf) .leaf) (.node 48488 1 .leaf .leaf)) (.node 48524 12 (.node 48515 1 (.node 48506 1 .leaf .leaf) .leaf) (.node 48525 8 .leaf .leaf))) (.node 48542 19 (.node 48534 54 (.node 48533 26 (.node 48527 57 .leaf .leaf) .leaf) (.node 48535 1 .leaf .leaf)) (.node 48560 1 (.node 48551 1 .leaf .leaf) (.node 48569 1 .leaf .leaf)))) (.node 48641 1 (.node 48607 15 (.node 48605 46 (.node 48596 1 (.node 48587 1 .leaf .leaf) .leaf) (.node 48606 47 .leaf .leaf)) (.node 48623 24 (.node 48614 12 .leaf .leaf) (.node 48632 1 .leaf .leaf))) (.node 48686 20 (.node 48668 1 (.node 48659 1 (.node 48650 1 .leaf .leaf) .leaf) (.node 48677 1 .leaf .leaf)) (.node 48688 20 (.node 48687 8 .leaf .leaf) (.node 48689 14 .leaf .leaf)))))) (.node 49100 9 (.node 48776 9 (.node 48715 1 (.node 48705 2 (.node 48698 3 (.node 48697 2 (.node 48696 2 .leaf .leaf) .leaf) (.node 48704 24 .leaf .leaf)) (.node 48713 9 (.node 48707 3 (.node 48706 1 .leaf .leaf) .leaf) (.node 48714 2 .leaf .leaf))) (.node 48758 1 (.node 48740 1 (.node 48731 1 (.node 48722 1 .leaf .leaf) .leaf) (.node 48749 1 .leaf .leaf)) (.node 48768 3 (.node 48767 49 .leaf .leaf) (.node 48769 2 .leaf .leaf)))) (.node 49010 8 (.node 48930 5 (.node 48785 5 (.node 48778 2 (.node 48777 5 .leaf .leaf) .leaf) (.node 48929 7 .leaf .leaf)) (.node 48932 11 (.node 48931 17 .leaf .leaf) (.node 48938 18 .leaf .leaf))) (.node 49091 6 (.node 49013 1 (.node 49012 1 (.node 49011 44 .leaf .leaf) .leaf) (.node 49019 35 .leaf .leaf)) (.node 49093 1 (.node 49092 8 .leaf .leaf) (.node 49094 1 .leaf .leaf))))) (.node 49325 1 (.node 49244 1 (.node 49208 1 (.node 49190 21 (.node 49181 14 (.node 49172 14 .leaf .leaf) .leaf) (.node 49199 1 .leaf .leaf)) (.node 49226 1 (.node 49217 1 .leaf .leaf) (.node 49235 1 .leaf .leaf))) (.node 49289 1 (.node 49271 19 (.node 49262 26 (.node 49253 12 .leaf .leaf) .leaf) (.node 49280 1 .leaf .leaf)) (.node 49307 1 (.node 49298 1 .leaf .leaf) (.node 49316 1 .leaf .leaf)))) (.node 49496 32 (.node 49415 39 (.node 49336 15 (.node 49335 47 (.node 49334 46 .leaf .leaf) .leaf) (.node 49343 12 .leaf .leaf)) (.node 49417 15 (.node 49416 11 .leaf .leaf) (.node 49424 41 .leaf .leaf))) (.node 49659 6 (.node 49505 29 (.node 49498 44 (.node 49497 7 .leaf .leaf) .leaf) (.node 49658 53 .leaf .leaf)) (.node 49661 1 (.node 49660 1 .leaf .leaf) (.node 49667 5 .leaf .leaf))))))) (.node 50793 1 (.node 50226 3 (.node 49982 48 (.node 49901 50 (.node 49820 10 (.node 49742 1 (.node 49741 1 (.node 49740 2 .leaf .leaf) .leaf) (.node 49748 3 .leaf .leaf)) (.node 49823 1 (.node 49822 1 (.node 49821 1 .leaf .leaf) .leaf) (.node 49829 3 .leaf .leaf))) (.node 49946 1 (.node 49928 1 (.node 49919 2 (.node 49910 50 .leaf .leaf) .leaf) (.node 49937 1 .leaf .leaf)) (.node 49964 1 (.node 49955 1 .leaf .leaf) (.node 49973 1 .leaf .leaf)))) (.node 50063 12 (.node 50027 1 (.node 50009 1 (.node 50000 1 (.node 49991 1 .leaf .leaf) .leaf) (.node 50018 1 .leaf .leaf)) (.node 50045 1 (.node 50036 1 .leaf .leaf) (.node 50054 1 .leaf .leaf))) (.node 50145 1 (.node 50072 3 (.node 50065 15 (.node 50064 59 .leaf .leaf) .leaf) (.node 50144 9 .leaf .leaf)) (.node 50153 4 (.node 50146 2 .leaf .leaf) (.node 50225 25 .leaf .leaf))))) (.node 50639 1 (.node 50470 1 (.node 50389 1 (.node 50387 36 (.node 50234 15 (.node 50227 2 .leaf .leaf) .leaf) (.node 50388 1 .leaf .leaf)) (.node 50468 27 (.node 50396 2 (.node 50390 1 .leaf .leaf) .leaf) (.node 50469 2 .leaf .leaf))) (.node 50551 1 (.node 50549 30 (.node 50477 1 (.node 50471 1 .leaf .leaf) .leaf) (.node 50550 1 .leaf .leaf)) (.node 50558 45 (.node 50552 1 .leaf .leaf) (.node 50630 9 .leaf .leaf)))) (.node 50720 1 (.node 50684 1 (.node 50666 1 (.node 50657 1 (.node 50648 1 .leaf .leaf) .leaf) (.node 50675 1 .leaf .leaf)) (.node 50702 1 (.node 50693 1 .leaf .leaf) (.node 50711 48 .leaf .leaf))) (.node 50765 1 (.node 50747 1 (.node 50738 1 (.node 50729 1 .leaf .leaf) .leaf) (.node 50756 1 .leaf .leaf)) (.node 50783 1 (.node 50774 1 .leaf .leaf) (.node 50792 1 .leaf .leaf)))))) (.node 51458 1 (.node 51200 1 (.node 50963 1 (.node 50875 2 (.node 50873 22 (.node 50801 12 (.node 50794 1 .leaf .leaf) .leaf) (.node 50874 1 .leaf .leaf)) (.node 50955 1 (.node 50954 1 (.node 50882 1 .leaf .leaf) .leaf) (.node 50956 1 .leaf .leaf))) (.node 51125 2 (.node 51118 1 (.node 51117 1 (.node 51116 4 .leaf .leaf) .leaf) (.node 51119 1 .leaf .leaf)) (.node 51198 2 (.node 51197 2 .leaf .leaf) (.node 51199 1 .leaf .leaf)))) (.node 51377 1 (.node 51281 1 (.node 51279 1 (.node 51278 16 (.node 51206 1 .leaf .leaf) .leaf) (.node 51280 1 .leaf .leaf)) (.node 51359 2 (.node 51287 3 .leaf .leaf) (.node 51368 1 .leaf .leaf))) (.node 51422 1 (.node 51404 1 (.node 51395 1 (.node 51386 1 .leaf .leaf) .leaf) (.node 51413 1 .leaf .leaf)) (.node 51440 60 (.node 51431 1 .leaf .leaf) (.node 51449 1 .leaf .leaf))))) (.node 51692 1 (.node 51523 1 (.node 51503 1 (.node 51485 1 (.node 51476 1 (.node 51467 1 .leaf .leaf) .leaf) (.node 51494 1 .leaf .leaf)) (.node 51521 1 (.node 51512 1 .leaf .leaf) (.node 51522 1 .leaf .leaf))) (.node 51611 1 (.node 51603 1 (.node 51602 3 (.node 51530 2 .leaf .leaf) .leaf) (.node 51604 2 .leaf .leaf)) (.node 51684 1 (.node 51683 1 .leaf .leaf) (.node 51685 1 .leaf .leaf)))) (.node 51929 1 (.node 51854 2 (.node 51847 1 (.node 51846 1 (.node 51845 2 .leaf .leaf) .leaf) (.node 51848 1 .leaf .leaf)) (.node 51927 2 (.node 51926 2 .leaf .leaf) (.node 51928 1 .leaf .leaf))) (.node 52010 1 (.node 52008 1 (.node 52007 2 (.node 51935 1 .leaf .leaf) .leaf) (.node 52009 1 .leaf .leaf)) (.node 52088 2 (.node 52016 2 .leaf .leaf) (.node 52097 1 .leaf .leaf)))))))) (.node 53339 1 (.node 52818 18 (.node 52601 1 (.node 52259 2 (.node 52196 1 (.node 52151 1 (.node 52133 1 (.node 52124 1 (.node 52115 1 .leaf .leaf) .leaf) (.node 52142 1 .leaf .leaf)) (.node 52178 1 (.node 52169 2 (.node 52160 1 .leaf .leaf) .leaf) (.node 52187 1 .leaf .leaf))) (.node 52241 1 (.node 52223 1 (.node 52214 1 (.node 52205 1 .leaf .leaf) .leaf) (.node 52232 1 .leaf .leaf)) (.node 52251 1 (.node 52250 1 .leaf .leaf) (.node 52252 1 .leaf .leaf)))) (.node 52574 2 (.node 52412 1 (.node 52333 2 (.node 52332 1 (.node 52331 2 .leaf .leaf) .leaf) (.node 52340 1 .leaf .leaf)) (.node 52414 1 (.node 52413 1 .leaf .leaf) (.node 52421 1 .leaf .leaf))) (.node 52584 1 (.node 52577 1 (.node 52576 41 (.node 52575 5 .leaf .leaf) .leaf) (.node 52583 11 .leaf .leaf)) (.node 52586 1 (.node 52585 1 .leaf .leaf) (.node 52592 45 .leaf .leaf))))) (.node 52737 13 (.node 52664 16 (.node 52646 1 (.node 52628 1 (.node 52619 1 (.node 52610 1 .leaf .leaf) .leaf) (.node 52637 1 .leaf .leaf)) (.node 52657 22 (.node 52656 44 (.node 52655 32 .leaf .leaf) .leaf) (.node 52658 52 .leaf .leaf))) (.node 52709 1 (.node 52691 1 (.node 52682 1 (.node 52673 6 .leaf .leaf) .leaf) (.node 52700 1 .leaf .leaf)) (.node 52727 1 (.node 52718 1 .leaf .leaf) (.node 52736 35 .leaf .leaf)))) (.node 52756 1 (.node 52747 1 (.node 52745 45 (.node 52739 6 (.node 52738 46 .leaf .leaf) .leaf) (.node 52746 13 .leaf .leaf)) (.node 52754 50 (.node 52748 16 .leaf .leaf) (.node 52755 1 .leaf .leaf))) (.node 52790 1 (.node 52772 1 (.node 52763 1 (.node 52757 1 .leaf .leaf) .leaf) (.node 52781 1 .leaf .leaf)) (.node 52808 1 (.node 52799 1 .leaf .leaf) (.node 52817 14 .leaf .leaf)))))) (.node 53061 16 (.node 52925 1 (.node 52889 1 (.node 52844 1 (.node 52826 21 (.node 52820 7 (.node 52819 1 .leaf .leaf) .leaf) (.node 52835 1 .leaf .leaf)) (.node 52871 1 (.node 52862 1 (.node 52853 1 .leaf .leaf) .leaf) (.node 52880 1 .leaf .leaf))) (.node 52907 4 (.node 52900 1 (.node 52899 25 (.node 52898 12 .leaf .leaf) .leaf) (.node 52901 8 .leaf .leaf)) (.node 52909 1 (.node 52908 18 .leaf .leaf) (.node 52916 1 .leaf .leaf)))) (.node 52988 19 (.node 52970 1 (.node 52952 1 (.node 52943 1 (.node 52934 1 .leaf .leaf) .leaf) (.node 52961 1 .leaf .leaf)) (.node 52980 47 (.node 52979 29 .leaf .leaf) (.node 52981 8 .leaf .leaf))) (.node 53033 1 (.node 53015 4 (.node 53006 5 (.node 52997 14 .leaf .leaf) .leaf) (.node 53024 1 .leaf .leaf)) (.node 53051 1 (.node 53042 1 .leaf .leaf) (.node 53060 44 .leaf .leaf))))) (.node 53132 1 (.node 53080 1 (.node 53071 15 (.node 53069 41 (.node 53063 28 (.node 53062 10 .leaf .leaf) .leaf) (.node 53070 47 .leaf .leaf)) (.node 53078 7 (.node 53072 45 .leaf .leaf) (.node 53079 42 .leaf .leaf))) (.node 53096 1 (.node 53088 18 (.node 53087 19 (.node 53081 16 .leaf .leaf) .leaf) (.node 53089 1 .leaf .leaf)) (.node 53114 1 (.node 53105 1 .leaf .leaf) (.node 53123 1 .leaf .leaf)))) (.node 53304 2 (.node 53151 1 (.node 53143 20 (.node 53142 16 (.node 53141 13 .leaf .leaf) .leaf) (.node 53150 10 .leaf .leaf)) (.node 53159 7 (.node 53152 2 .leaf .leaf) (.node 53303 17 .leaf .leaf))) (.node 53314 1 (.node 53312 8 (.node 53306 1 (.node 53305 2 .leaf .leaf) .leaf) (.node 53313 1 .leaf .leaf)) (.node 53321 3 (.node 53315 1 .leaf .leaf) (.node 53330 1 .leaf .leaf))))))) (.node 53791 5 (.node 53548 1 (.node 53467 4 (.node 53402 1 (.node 53384 15 (.node 53366 1 (.node 53357 1 (.node 53348 1 .leaf .leaf) .leaf) (.node 53375 1 .leaf .leaf)) (.node 53387 1 (.node 53386 1 (.node 53385 5 .leaf .leaf) .leaf) (.node 53393 4 .leaf .leaf))) (.node 53447 1 (.node 53429 1 (.node 53420 1 (.node 53411 1 .leaf .leaf) .leaf) (.node 53438 1 .leaf .leaf)) (.node 53465 8 (.node 53456 1 .leaf .leaf) (.node 53466 7 .leaf .leaf)))) (.node 53486 1 (.node 53477 2 (.node 53475 4 (.node 53474 45 (.node 53468 2 .leaf .leaf) .leaf) (.node 53476 1 .leaf .leaf)) (.node 53484 1 (.node 53483 2 .leaf .leaf) (.node 53485 1 .leaf .leaf))) (.node 53528 1 (.node 53510 1 (.node 53501 1 (.node 53492 1 .leaf .leaf) .leaf) (.node 53519 1 .leaf .leaf)) (.node 53546 50 (.node 53537 1 .leaf .leaf) (.node 53547 1 .leaf .leaf))))) (.node 53663 1 (.node 53627 12 (.node 53582 1 (.node 53564 1 (.node 53555 1 (.node 53549 1 .leaf .leaf) .leaf) (.node 53573 1 .leaf .leaf)) (.node 53609 1 (.node 53600 1 (.node 53591 1 .leaf .leaf) .leaf) (.node 53618 1 .leaf .leaf))) (.node 53637 8 (.node 53630 3 (.node 53629 1 (.node 53628 18 .leaf .leaf) .leaf) (.node 53636 24 .leaf .leaf)) (.node 53645 1 (.node 53638 1 .leaf .leaf) (.node 53654 1 .leaf .leaf)))) (.node 53726 1 (.node 53708 22 (.node 53690 1 (.node 53681 1 (.node 53672 1 .leaf .leaf) .leaf) (.node 53699 1 .leaf .leaf)) (.node 53710 1 (.node 53709 2 .leaf .leaf) (.node 53717 5 .leaf .leaf))) (.node 53771 1 (.node 53753 1 (.node 53744 1 (.node 53735 1 .leaf .leaf) .leaf) (.node 53762 1 .leaf .leaf)) (.node 53789 20 (.node 53780 1 .leaf .leaf) (.node 53790 5 .leaf .leaf)))))) (.node 54320 1 (.node 53871 7 (.node 53816 3 (.node 53801 3 (.node 53799 2 (.node 53798 4 (.node 53792 3 .leaf .leaf) .leaf) (.node 53800 2 .leaf .leaf)) (.node 53809 1 (.node 53808 2 (.node 53807 3 .leaf .leaf) .leaf) (.node 53810 3 .leaf .leaf))) (.node 53843 1 (.node 53825 1 (.node 53818 1 (.node 53817 2 .leaf .leaf) .leaf) (.node 53834 1 .leaf .leaf)) (.node 53861 1 (.node 53852 1 .leaf .leaf) (.node 53870 4 .leaf .leaf)))) (.node 54115 1 (.node 53888 3 (.node 53880 1 (.node 53879 1 (.node 53872 1 .leaf .leaf) .leaf) (.node 53881 1 .leaf .leaf)) (.node 54113 20 (.node 54032 7 .leaf .leaf) (.node 54114 2 .leaf .leaf))) (.node 54284 5 (.node 54194 28 (.node 54122 2 (.node 54116 1 .leaf .leaf) .leaf) (.node 54275 50 .leaf .leaf)) (.node 54302 1 (.node 54293 2 .leaf .leaf) (.node 54311 1 .leaf .leaf))))) (.node 54761 17 (.node 54401 1 (.node 54365 1 (.node 54347 1 (.node 54338 1 (.node 54329 1 .leaf .leaf) .leaf) (.node 54356 24 .leaf .leaf)) (.node 54383 1 (.node 54374 1 .leaf .leaf) (.node 54392 1 .leaf .leaf))) (.node 54518 2 (.node 54428 1 (.node 54419 1 (.node 54410 1 .leaf .leaf) .leaf) (.node 54437 46 .leaf .leaf)) (.node 54520 2 (.node 54519 1 .leaf .leaf) (.node 54527 4 .leaf .leaf)))) (.node 55248 1 (.node 54851 1 (.node 54844 1 (.node 54843 2 (.node 54842 2 .leaf .leaf) .leaf) (.node 54845 1 .leaf .leaf)) (.node 55166 1 (.node 54923 1 .leaf .leaf) (.node 55247 5 .leaf .leaf))) (.node 55976 1 (.node 55490 4 (.node 55256 1 (.node 55249 2 .leaf .leaf) .leaf) (.node 55652 1 .leaf .leaf)) (.node 55978 1 (.node 55977 1 .leaf .leaf) (.node 55985 1 .leaf .leaf)))))))))
private def wnaf4W3Tree_R_R : RankBst := (.node 48254 1 wnaf4W3Tree_R_R_L wnaf4W3Tree_R_R_R)
private def wnaf4W3Tree_R : RankBst := (.node 46042 7 wnaf4W3Tree_R_L wnaf4W3Tree_R_R)
private def wnaf4W3Tree : RankBst := (.node 30704 2 wnaf4W3Tree_L wnaf4W3Tree_R)
private def wnaf4W3UpReg : WUpBst := (.node 382 ⟨4, [(10, 4)], 10, 2, 2, 10, 3, [(10, 3)]⟩ (.node 170 ⟨2, [(4, 8)], 4, 2, 2, 6, 5, [(6, 7)]⟩ (.node 86 ⟨1, [(4, 5)], 4, 2, 2, 5, 2, [(5, 5)]⟩ (.node 6 ⟨6, [], 0, 1, 2, 4, 1, [(4, 5)]⟩ (.node 3 ⟨3, [], 0, 1, 2, 4, 8, [(4, 4)]⟩ (.node 2 ⟨2, [], 0, 1, 2, 4, 5, [(4, 4)]⟩ (.node 1 ⟨1, [], 0, 1, 2, 4, 2, [(4, 4)]⟩ .leaf .leaf) .leaf) (.node 5 ⟨5, [], 0, 1, 1, 0, 6, []⟩ (.node 4 ⟨4, [], 0, 1, 1, 0, 3, []⟩ .leaf .leaf) .leaf)) (.node 83 ⟨1, [(4, 2)], 4, 2, 2, 8, 2, [(8, 4)]⟩ (.node 8 ⟨8, [], 0, 1, 2, 4, 7, [(4, 5)]⟩ (.node 7 ⟨7, [], 0, 1, 2, 4, 4, [(4, 5)]⟩ .leaf .leaf) .leaf) (.node 85 ⟨1, [(4, 4)], 4, 2, 2, 6, 2, [(6, 4)]⟩ (.node 84 ⟨1, [(4, 3)], 4, 2, 2, 5, 2, [(5, 2)]⟩ .leaf .leaf) .leaf))) (.node 164 ⟨2, [(4, 2)], 4, 2, 2, 8, 5, [(8, 4)]⟩ (.node 89 ⟨1, [(4, 8)], 4, 2, 2, 6, 2, [(6, 7)]⟩ (.node 88 ⟨1, [(4, 7)], 4, 2, 2, 5, 2, [(5, 8)]⟩ (.node 87 ⟨1, [(4, 6)], 4, 2, 2, 7, 2, [(7, 5)]⟩ .leaf .leaf) .leaf) (.node 95 ⟨1, [(5, 5)], 5, 2, 2, 4, 2, [(4, 7)]⟩ (.node 94 ⟨1, [(5, 4)], 5, 2, 2, 4, 2, [(4, 1)]⟩ .leaf .leaf) .leaf)) (.node 167 ⟨2, [(4, 5)], 4, 2, 2, 5, 5, [(5, 5)]⟩ (.node 166 ⟨2, [(4, 4)], 4, 2, 2, 6, 5, [(6, 4)]⟩ (.node 165 ⟨2, [(4, 3)], 4, 2, 2, 5, 5, [(5, 2)]⟩ .leaf .leaf) .leaf) (.node 169 ⟨2, [(4, 7)], 4, 2, 2, 5, 5, [(5, 8)]⟩ (.node 168 ⟨2, [(4, 6)], 4, 2, 2, 7, 5, [(7, 5)]⟩ .leaf .leaf) .leaf)))) (.node 328 ⟨4, [(4, 4)], 4, 2, 2, 4, 3, [(4, 3)]⟩ (.node 248 ⟨3, [(4, 5)], 4, 2, 2, 5, 8, [(5, 5)]⟩ (.node 245 ⟨3, [(4, 2)], 4, 2, 2, 8, 8, [(8, 4)]⟩ (.node 176 ⟨2, [(5, 5)], 5, 2, 2, 4, 5, [(4, 7)]⟩ (.node 175 ⟨2, [(5, 4)], 5, 2, 2, 4, 5, [(4, 1)]⟩ .leaf .leaf) .leaf) (.node 247 ⟨3, [(4, 4)], 4, 2, 2, 6, 8, [(6, 4)]⟩ (.node 246 ⟨3, [(4, 3)], 4, 2, 2, 5, 8, [(5, 2)]⟩ .leaf .leaf) .leaf)) (.node 251 ⟨3, [(4, 8)], 4, 2, 2, 6, 8, [(6, 7)]⟩ (.node 250 ⟨3, [(4, 7)], 4, 2, 2, 5, 8, [(5, 8)]⟩ (.node 249 ⟨3, [(4, 6)], 4, 2, 2, 7, 8, [(7, 5)]⟩ .leaf .leaf) .leaf) (.node 257 ⟨3, [(5, 5)], 5, 2, 2, 4, 8, [(4, 7)]⟩ (.node 256 ⟨3, [(5, 4)], 5, 2, 2, 4, 8, [(4, 1)]⟩ .leaf .leaf) .leaf))) (.node 355 ⟨4, [(7, 4)], 7, 2, 2, 7, 3, [(7, 3)]⟩ (.node 338 ⟨4, [(5, 5)], 5, 2, 2, 5, 3, [(5, 6)]⟩ (.node 337 ⟨4, [(5, 4)], 5, 2, 2, 5, 3, [(5, 3)]⟩ (.node 329 ⟨4, [(4, 5)], 4, 2, 2, 4, 3, [(4, 6)]⟩ .leaf .leaf) .leaf) (.node 347 ⟨4, [(6, 5)], 6, 2, 2, 6, 3, [(6, 6)]⟩ (.node 346 ⟨4, [(6, 4)], 6, 2, 2, 6, 3, [(6, 3)]⟩ .leaf .leaf) .leaf)) (.node 365 ⟨4, [(8, 5)], 8, 2, 2, 8, 3, [(8, 6)]⟩ (.node 364 ⟨4, [(8, 4)], 8, 2, 2, 8, 3, [(8, 3)]⟩ (.node 356 ⟨4, [(7, 5)], 7, 2, 2, 7, 3, [(7, 6)]⟩ .leaf .leaf) .leaf) (.node 374 ⟨4, [(9, 5)], 9, 2, 2, 9, 3, [(9, 6)]⟩ (.node 373 ⟨4, [(9, 4)], 9, 2, 2, 9, 3, [(9, 3)]⟩ .leaf .leaf) .leaf))))) (.node 491 ⟨6, [(4, 5)], 4, 2, 2, 6, 1, [(6, 5)]⟩ (.node 445 ⟨5, [(8, 4)], 8, 2, 2, 8, 6, [(8, 3)]⟩ (.node 418 ⟨5, [(5, 4)], 5, 2, 2, 5, 6, [(5, 3)]⟩ (.node 392 ⟨4, [(11, 5)], 11, 2, 2, 11, 3, [(11, 6)]⟩ (.node 391 ⟨4, [(11, 4)], 11, 2, 2, 11, 3, [(11, 3)]⟩ (.node 383 ⟨4, [(10, 5)], 10, 2, 2, 10, 3, [(10, 6)]⟩ .leaf .leaf) .leaf) (.node 410 ⟨5, [(4, 5)], 4, 2, 2, 4, 6, [(4, 6)]⟩ (.node 409 ⟨5, [(4, 4)], 4, 2, 2, 4, 6, [(4, 3)]⟩ .leaf .leaf) .leaf)) (.node 428 ⟨5, [(6, 5)], 6, 2, 2, 6, 6, [(6, 6)]⟩ (.node 427 ⟨5, [(6, 4)], 6, 2, 2, 6, 6, [(6, 3)]⟩ (.node 419 ⟨5, [(5, 5)], 5, 2, 2, 5, 6, [(5, 6)]⟩ .leaf .leaf) .leaf) (.node 437 ⟨5, [(7, 5)], 7, 2, 2, 7, 6, [(7, 6)]⟩ (.node 436 ⟨5, [(7, 4)], 7, 2, 2, 7, 6, [(7, 3)]⟩ .leaf .leaf) .leaf))) (.node 472 ⟨5, [(11, 4)], 11, 2, 2, 11, 6, [(11, 3)]⟩ (.node 455 ⟨5, [(9, 5)], 9, 2, 2, 9, 6, [(9, 6)]⟩ (.node 454 ⟨5, [(9, 4)], 9, 2, 2, 9, 6, [(9, 3)]⟩ (.node 446 ⟨5, [(8, 5)], 8, 2, 2, 8, 6, [(8, 6)]⟩ .leaf .leaf) .leaf) (.node 464 ⟨5, [(10, 5)], 10, 2, 2, 10, 6, [(10, 6)]⟩ (.node 463 ⟨5, [(10, 4)], 10, 2, 2, 10, 6, [(10, 3)]⟩ .leaf .leaf) .leaf)) (.node 488 ⟨6, [(4, 2)], 4, 2, 2, 5, 1, [(5, 1)]⟩ (.node 487 ⟨6, [(4, 1)], 4, 2, 2, 6, 1, [(6, 2)]⟩ (.node 473 ⟨5, [(11, 5)], 11, 2, 2, 11, 6, [(11, 6)]⟩ .leaf .leaf) .leaf) (.node 490 ⟨6, [(4, 4)], 4, 2, 2, 5, 1, [(5, 4)]⟩ (.node 489 ⟨6, [(4, 3)], 4, 2, 2, 7, 1, [(7, 4)]⟩ .leaf .leaf) .leaf)))) (.node 580 ⟨7, [(5, 4)], 5, 2, 2, 4, 4, [(4, 2)]⟩ (.node 569 ⟨7, [(4, 2)], 4, 2, 2, 5, 4, [(5, 1)]⟩ (.node 499 ⟨6, [(5, 4)], 5, 2, 2, 4, 1, [(4, 2)]⟩ (.node 493 ⟨6, [(4, 7)], 4, 2, 2, 8, 1, [(8, 5)]⟩ (.node 492 ⟨6, [(4, 6)], 4, 2, 2, 5, 1, [(5, 7)]⟩ .leaf .leaf) .leaf) (.node 568 ⟨7, [(4, 1)], 4, 2, 2, 6, 4, [(6, 2)]⟩ (.node 500 ⟨6, [(5, 5)], 5, 2, 2, 4, 1, [(4, 8)]⟩ .leaf .leaf) .leaf)) (.node 572 ⟨7, [(4, 5)], 4, 2, 2, 6, 4, [(6, 5)]⟩ (.node 571 ⟨7, [(4, 4)], 4, 2, 2, 5, 4, [(5, 4)]⟩ (.node 570 ⟨7, [(4, 3)], 4, 2, 2, 7, 4, [(7, 4)]⟩ .leaf .leaf) .leaf) (.node 574 ⟨7, [(4, 7)], 4, 2, 2, 8, 4, [(8, 5)]⟩ (.node 573 ⟨7, [(4, 6)], 4, 2, 2, 5, 4, [(5, 7)]⟩ .leaf .leaf) .leaf))) (.node 653 ⟨8, [(4, 5)], 4, 2, 2, 6, 7, [(6, 5)]⟩ (.node 650 ⟨8, [(4, 2)], 4, 2, 2, 5, 7, [(5, 1)]⟩ (.node 649 ⟨8, [(4, 1)], 4, 2, 2, 6, 7, [(6, 2)]⟩ (.node 581 ⟨7, [(5, 5)], 5, 2, 2, 4, 4, [(4, 8)]⟩ .leaf .leaf) .leaf) (.node 652 ⟨8, [(4, 4)], 4, 2, 2, 5, 7, [(5, 4)]⟩ (.node 651 ⟨8, [(4, 3)], 4, 2, 2, 7, 7, [(7, 4)]⟩ .leaf .leaf) .leaf)) (.node 661 ⟨8, [(5, 4)], 5, 2, 2, 4, 7, [(4, 2)]⟩ (.node 655 ⟨8, [(4, 7)], 4, 2, 2, 8, 7, [(8, 5)]⟩ (.node 654 ⟨8, [(4, 6)], 4, 2, 2, 5, 7, [(5, 7)]⟩ .leaf .leaf) .leaf) (.node 662 ⟨8, [(5, 5)], 5, 2, 2, 4, 7, [(4, 8)]⟩ .leaf .leaf))))))
private def wnaf4W3UpTop : WUpBst := (.node 365 ⟨4, [(8, 5)], 8, 2, 2, 8, 3, [(8, 6)]⟩ (.node 169 ⟨2, [(4, 7)], 4, 2, 2, 5, 5, [(5, 8)]⟩ (.node 87 ⟨1, [(4, 6)], 4, 2, 2, 7, 2, [(7, 5)]⟩ (.node 7 ⟨7, [], 0, 1, 2, 4, 4, [(4, 5)]⟩ (.node 6 ⟨6, [], 0, 1, 2, 4, 1, [(4, 5)]⟩ (.node 5 ⟨5, [], 0, 1, 1, 0, 6, []⟩ .leaf .leaf) .leaf) (.node 86 ⟨1, [(4, 5)], 4, 2, 2, 5, 2, [(5, 5)]⟩ (.node 8 ⟨8, [], 0, 1, 2, 4, 7, [(4, 5)]⟩ .leaf .leaf) .leaf)) (.node 95 ⟨1, [(5, 5)], 5, 2, 2, 4, 2, [(4, 7)]⟩ (.node 89 ⟨1, [(4, 8)], 4, 2, 2, 6, 2, [(6, 7)]⟩ (.node 88 ⟨1, [(4, 7)], 4, 2, 2, 5, 2, [(5, 8)]⟩ .leaf .leaf) .leaf) (.node 168 ⟨2, [(4, 6)], 4, 2, 2, 7, 5, [(7, 5)]⟩ (.node 167 ⟨2, [(4, 5)], 4, 2, 2, 5, 5, [(5, 5)]⟩ .leaf .leaf) .leaf))) (.node 251 ⟨3, [(4, 8)], 4, 2, 2, 6, 8, [(6, 7)]⟩ (.node 248 ⟨3, [(4, 5)], 4, 2, 2, 5, 8, [(5, 5)]⟩ (.node 176 ⟨2, [(5, 5)], 5, 2, 2, 4, 5, [(4, 7)]⟩ (.node 170 ⟨2, [(4, 8)], 4, 2, 2, 6, 5, [(6, 7)]⟩ .leaf .leaf) .leaf) (.node 250 ⟨3, [(4, 7)], 4, 2, 2, 5, 8, [(5, 8)]⟩ (.node 249 ⟨3, [(4, 6)], 4, 2, 2, 7, 8, [(7, 5)]⟩ .leaf .leaf) .leaf)) (.node 338 ⟨4, [(5, 5)], 5, 2, 2, 5, 3, [(5, 6)]⟩ (.node 329 ⟨4, [(4, 5)], 4, 2, 2, 4, 3, [(4, 6)]⟩ (.node 257 ⟨3, [(5, 5)], 5, 2, 2, 4, 8, [(4, 7)]⟩ .leaf .leaf) .leaf) (.node 356 ⟨4, [(7, 5)], 7, 2, 2, 7, 3, [(7, 6)]⟩ (.node 347 ⟨4, [(6, 5)], 6, 2, 2, 6, 3, [(6, 6)]⟩ .leaf .leaf) .leaf)))) (.node 491 ⟨6, [(4, 5)], 4, 2, 2, 6, 1, [(6, 5)]⟩ (.node 428 ⟨5, [(6, 5)], 6, 2, 2, 6, 6, [(6, 6)]⟩ (.node 392 ⟨4, [(11, 5)], 11, 2, 2, 11, 3, [(11, 6)]⟩ (.node 383 ⟨4, [(10, 5)], 10, 2, 2, 10, 3, [(10, 6)]⟩ (.node 374 ⟨4, [(9, 5)], 9, 2, 2, 9, 3, [(9, 6)]⟩ .leaf .leaf) .leaf) (.node 419 ⟨5, [(5, 5)], 5, 2, 2, 5, 6, [(5, 6)]⟩ (.node 410 ⟨5, [(4, 5)], 4, 2, 2, 4, 6, [(4, 6)]⟩ .leaf .leaf) .leaf)) (.node 455 ⟨5, [(9, 5)], 9, 2, 2, 9, 6, [(9, 6)]⟩ (.node 446 ⟨5, [(8, 5)], 8, 2, 2, 8, 6, [(8, 6)]⟩ (.node 437 ⟨5, [(7, 5)], 7, 2, 2, 7, 6, [(7, 6)]⟩ .leaf .leaf) .leaf) (.node 473 ⟨5, [(11, 5)], 11, 2, 2, 11, 6, [(11, 6)]⟩ (.node 464 ⟨5, [(10, 5)], 10, 2, 2, 10, 6, [(10, 6)]⟩ .leaf .leaf) .leaf))) (.node 574 ⟨7, [(4, 7)], 4, 2, 2, 8, 4, [(8, 5)]⟩ (.node 500 ⟨6, [(5, 5)], 5, 2, 2, 4, 1, [(4, 8)]⟩ (.node 493 ⟨6, [(4, 7)], 4, 2, 2, 8, 1, [(8, 5)]⟩ (.node 492 ⟨6, [(4, 6)], 4, 2, 2, 5, 1, [(5, 7)]⟩ .leaf .leaf) .leaf) (.node 573 ⟨7, [(4, 6)], 4, 2, 2, 5, 4, [(5, 7)]⟩ (.node 572 ⟨7, [(4, 5)], 4, 2, 2, 6, 4, [(6, 5)]⟩ .leaf .leaf) .leaf)) (.node 654 ⟨8, [(4, 6)], 4, 2, 2, 5, 7, [(5, 7)]⟩ (.node 653 ⟨8, [(4, 5)], 4, 2, 2, 6, 7, [(6, 5)]⟩ (.node 581 ⟨7, [(5, 5)], 5, 2, 2, 4, 4, [(4, 8)]⟩ .leaf .leaf) .leaf) (.node 662 ⟨8, [(5, 5)], 5, 2, 2, 4, 7, [(4, 8)]⟩ (.node 655 ⟨8, [(4, 7)], 4, 2, 2, 8, 7, [(8, 5)]⟩ .leaf .leaf) .leaf)))))

-- wnaf2W5: w=2 W=5 C=7 (ZERO v-cap!) | nz=2870 ed=4580 max=34 upReg=262 upTop=131 visits=4550
private def wnaf2W5Tree_L_L_L : RankBst := (.node 6287 16 (.node 689 5 (.node 479 12 (.node 377 29 (.node 344 3 (.node 35 14 (.node 26 4 (.node 23 4 (.node 20 1 .leaf .leaf) .leaf) (.node 32 24 (.node 29 24 .leaf .leaf) .leaf)) (.node 47 7 (.node 44 2 (.node 41 5 .leaf .leaf) .leaf) (.node 53 29 (.node 50 7 .leaf .leaf) .leaf))) (.node 362 5 (.node 353 14 (.node 350 9 (.node 347 26 .leaf .leaf) .leaf) (.node 359 9 (.node 356 7 .leaf .leaf) .leaf)) (.node 371 7 (.node 368 7 (.node 365 2 .leaf .leaf) .leaf) (.node 374 29 .leaf .leaf)))) (.node 428 19 (.node 413 9 (.node 404 9 (.node 401 26 (.node 398 3 .leaf .leaf) .leaf) (.node 410 7 (.node 407 14 .leaf .leaf) .leaf)) (.node 422 12 (.node 419 22 (.node 416 10 .leaf .leaf) .leaf) (.node 425 12 .leaf .leaf))) (.node 464 2 (.node 455 9 (.node 452 23 (.node 431 2 .leaf .leaf) .leaf) (.node 461 7 (.node 458 5 .leaf .leaf) .leaf)) (.node 473 22 (.node 470 10 (.node 467 2 .leaf .leaf) .leaf) (.node 476 12 .leaf .leaf))))) (.node 584 2 (.node 533 7 (.node 515 2 (.node 506 23 (.node 485 2 (.node 482 2 .leaf .leaf) .leaf) (.node 512 2 (.node 509 9 .leaf .leaf) .leaf)) (.node 524 6 (.node 521 2 (.node 518 2 .leaf .leaf) .leaf) (.node 530 2 (.node 527 12 .leaf .leaf) .leaf))) (.node 569 2 (.node 560 13 (.node 539 2 (.node 536 2 .leaf .leaf) .leaf) (.node 566 2 (.node 563 4 .leaf .leaf) .leaf)) (.node 578 3 (.node 575 2 (.node 572 2 .leaf .leaf) .leaf) (.node 581 3 .leaf .leaf)))) (.node 635 3 (.node 620 2 (.node 593 2 (.node 590 2 (.node 587 3 .leaf .leaf) .leaf) (.node 617 4 (.node 614 4 .leaf .leaf) .leaf)) (.node 629 2 (.node 626 2 (.node 623 2 .leaf .leaf) .leaf) (.node 632 3 .leaf .leaf))) (.node 671 4 (.node 644 2 (.node 641 3 (.node 638 2 .leaf .leaf) .leaf) (.node 668 1 (.node 647 2 .leaf .leaf) .leaf)) (.node 680 24 (.node 677 24 (.node 674 4 .leaf .leaf) .leaf) (.node 683 14 .leaf .leaf)))))) (.node 896 2 (.node 794 5 (.node 743 27 (.node 725 9 (.node 698 7 (.node 695 7 (.node 692 2 .leaf .leaf) .leaf) (.node 722 6 (.node 701 29 .leaf .leaf) .leaf)) (.node 734 19 (.node 731 14 (.node 728 19 .leaf .leaf) .leaf) (.node 740 25 (.node 737 5 .leaf .leaf) .leaf))) (.node 779 1 (.node 752 29 (.node 749 29 (.node 746 17 .leaf .leaf) .leaf) (.node 776 6 (.node 755 12 .leaf .leaf) .leaf)) (.node 788 24 (.node 785 4 (.node 782 4 .leaf .leaf) .leaf) (.node 791 24 .leaf .leaf)))) (.node 845 2 (.node 830 28 (.node 803 7 (.node 800 7 (.node 797 27 .leaf .leaf) .leaf) (.node 809 29 (.node 806 29 .leaf .leaf) .leaf)) (.node 839 8 (.node 836 14 (.node 833 16 .leaf .leaf) .leaf) (.node 842 2 .leaf .leaf))) (.node 863 2 (.node 854 12 (.node 851 7 (.node 848 20 .leaf .leaf) .leaf) (.node 860 19 (.node 857 12 .leaf .leaf) .leaf)) (.node 890 14 (.node 887 26 (.node 884 28 .leaf .leaf) .leaf) (.node 893 14 .leaf .leaf))))) (.node 6185 7 (.node 950 2 (.node 914 19 (.node 905 7 (.node 902 5 (.node 899 2 .leaf .leaf) .leaf) (.node 911 12 (.node 908 12 .leaf .leaf) .leaf)) (.node 941 26 (.node 938 23 (.node 917 8 .leaf .leaf) .leaf) (.node 947 2 (.node 944 2 .leaf .leaf) .leaf))) (.node 968 3 (.node 959 22 (.node 956 15 (.node 953 2 .leaf .leaf) .leaf) (.node 965 10 (.node 962 3 .leaf .leaf) .leaf)) (.node 6179 21 (.node 6176 8 (.node 971 2 .leaf .leaf) .leaf) (.node 6182 31 .leaf .leaf)))) (.node 6236 3 (.node 6203 29 (.node 6194 2 (.node 6191 5 (.node 6188 5 .leaf .leaf) .leaf) (.node 6200 4 (.node 6197 12 .leaf .leaf) .leaf)) (.node 6230 18 (.node 6209 24 (.node 6206 29 .leaf .leaf) .leaf) (.node 6233 16 .leaf .leaf))) (.node 6254 3 (.node 6245 2 (.node 6242 2 (.node 6239 9 .leaf .leaf) .leaf) (.node 6251 5 (.node 6248 15 .leaf .leaf) .leaf)) (.node 6263 2 (.node 6260 4 (.node 6257 3 .leaf .leaf) .leaf) (.node 6284 13 .leaf .leaf))))))) (.node 7706 1 (.node 6788 15 (.node 6524 17 (.node 6449 2 (.node 6359 3 (.node 6338 18 (.node 6305 7 (.node 6302 10 .leaf .leaf) .leaf) (.node 6356 1 (.node 6341 7 .leaf .leaf) .leaf)) (.node 6410 1 (.node 6395 4 (.node 6392 4 .leaf .leaf) .leaf) (.node 6446 4 (.node 6413 5 .leaf .leaf) .leaf))) (.node 6509 14 (.node 6500 6 (.node 6467 2 (.node 6464 1 .leaf .leaf) .leaf) (.node 6506 19 (.node 6503 9 .leaf .leaf) .leaf)) (.node 6518 25 (.node 6515 5 (.node 6512 19 .leaf .leaf) .leaf) (.node 6521 27 .leaf .leaf)))) (.node 6629 7 (.node 6572 5 (.node 6533 12 (.node 6530 29 (.node 6527 29 .leaf .leaf) .leaf) (.node 6557 1 (.node 6554 6 .leaf .leaf) .leaf)) (.node 6611 16 (.node 6608 28 (.node 6575 27 .leaf .leaf) .leaf) (.node 6626 20 .leaf .leaf))) (.node 6719 21 (.node 6680 5 (.node 6665 26 (.node 6662 28 .leaf .leaf) .leaf) (.node 6716 8 (.node 6683 7 .leaf .leaf) .leaf)) (.node 6770 23 (.node 6737 6 (.node 6734 15 .leaf .leaf) .leaf) (.node 6773 26 .leaf .leaf))))) (.node 7418 1 (.node 7178 1 (.node 7160 1 (.node 7151 21 (.node 7148 8 (.node 6791 22 .leaf .leaf) .leaf) (.node 7157 7 (.node 7154 31 .leaf .leaf) .leaf)) (.node 7169 12 (.node 7166 2 (.node 7163 1 .leaf .leaf) .leaf) (.node 7175 1 (.node 7172 1 .leaf .leaf) .leaf))) (.node 7274 1 (.node 7205 16 (.node 7202 18 (.node 7181 1 .leaf .leaf) .leaf) (.node 7256 1 (.node 7220 15 .leaf .leaf) .leaf)) (.node 7364 1 (.node 7328 1 (.node 7310 1 .leaf .leaf) .leaf) (.node 7382 1 .leaf .leaf)))) (.node 7499 1 (.node 7484 2 (.node 7475 31 (.node 7472 16 (.node 7436 1 .leaf .leaf) .leaf) (.node 7481 2 (.node 7478 3 .leaf .leaf) .leaf)) (.node 7493 17 (.node 7490 8 (.node 7487 2 .leaf .leaf) .leaf) (.node 7496 3 .leaf .leaf))) (.node 7580 28 (.node 7526 28 (.node 7505 1 (.node 7502 1 .leaf .leaf) .leaf) (.node 7547 7 (.node 7544 8 .leaf .leaf) .leaf)) (.node 7652 1 (.node 7634 11 (.node 7598 10 .leaf .leaf) .leaf) (.node 7688 2 .leaf .leaf)))))) (.node 8660 1 (.node 8354 1 (.node 8147 1 (.node 8129 1 (.node 8120 13 (.node 7760 1 (.node 7742 2 .leaf .leaf) .leaf) (.node 8126 3 (.node 8123 11 .leaf .leaf) .leaf)) (.node 8138 1 (.node 8135 1 (.node 8132 1 .leaf .leaf) .leaf) (.node 8144 1 (.node 8141 6 .leaf .leaf) .leaf))) (.node 8228 1 (.node 8174 4 (.node 8153 1 (.node 8150 1 .leaf .leaf) .leaf) (.node 8192 3 (.node 8177 2 .leaf .leaf) .leaf)) (.node 8300 1 (.node 8282 1 (.node 8246 1 .leaf .leaf) .leaf) (.node 8336 1 .leaf .leaf)))) (.node 8468 1 (.node 8453 1 (.node 8444 16 (.node 8408 1 (.node 8390 1 .leaf .leaf) .leaf) (.node 8450 2 (.node 8447 31 .leaf .leaf) .leaf)) (.node 8462 8 (.node 8459 1 (.node 8456 1 .leaf .leaf) .leaf) (.node 8465 1 .leaf .leaf))) (.node 8519 7 (.node 8477 1 (.node 8474 1 (.node 8471 1 .leaf .leaf) .leaf) (.node 8516 8 (.node 8498 28 .leaf .leaf) .leaf)) (.node 8606 1 (.node 8570 1 (.node 8552 2 .leaf .leaf) .leaf) (.node 8624 1 .leaf .leaf))))) (.node 9272 1 (.node 9113 3 (.node 9098 2 (.node 8732 1 (.node 8714 1 (.node 8678 1 .leaf .leaf) .leaf) (.node 9095 2 (.node 9092 13 .leaf .leaf) .leaf)) (.node 9107 1 (.node 9104 1 (.node 9101 1 .leaf .leaf) .leaf) (.node 9110 1 .leaf .leaf))) (.node 9149 2 (.node 9122 1 (.node 9119 1 (.node 9116 1 .leaf .leaf) .leaf) (.node 9146 2 (.node 9125 1 .leaf .leaf) .leaf)) (.node 9218 1 (.node 9200 1 (.node 9164 3 .leaf .leaf) .leaf) (.node 9254 1 .leaf .leaf)))) (.node 9434 3 (.node 9419 3 (.node 9362 1 (.node 9326 1 (.node 9308 1 .leaf .leaf) .leaf) (.node 9416 4 (.node 9380 1 .leaf .leaf) .leaf)) (.node 9428 1 (.node 9425 1 (.node 9422 2 .leaf .leaf) .leaf) (.node 9431 1 .leaf .leaf))) (.node 9470 2 (.node 9443 1 (.node 9440 1 (.node 9437 1 .leaf .leaf) .leaf) (.node 9449 1 (.node 9446 1 .leaf .leaf) .leaf)) (.node 9524 2 (.node 9491 2 (.node 9488 2 .leaf .leaf) .leaf) (.node 9542 1 .leaf .leaf))))))))
private def wnaf2W5Tree_L_L_R : RankBst := (.node 12365 29 (.node 11468 2 (.node 10514 1 (.node 10226 1 (.node 10082 1 (.node 10064 8 (.node 9650 1 (.node 9632 1 (.node 9596 1 .leaf .leaf) .leaf) (.node 9704 1 (.node 9686 1 .leaf .leaf) .leaf)) (.node 10073 1 (.node 10070 2 (.node 10067 2 .leaf .leaf) .leaf) (.node 10079 1 (.node 10076 1 .leaf .leaf) .leaf))) (.node 10118 2 (.node 10091 1 (.node 10088 1 (.node 10085 3 .leaf .leaf) .leaf) (.node 10097 1 (.node 10094 1 .leaf .leaf) .leaf)) (.node 10172 1 (.node 10136 3 (.node 10121 2 .leaf .leaf) .leaf) (.node 10190 1 .leaf .leaf)))) (.node 10403 1 (.node 10388 4 (.node 10298 1 (.node 10280 1 (.node 10244 1 .leaf .leaf) .leaf) (.node 10352 1 (.node 10334 1 .leaf .leaf) .leaf)) (.node 10397 1 (.node 10394 2 (.node 10391 3 .leaf .leaf) .leaf) (.node 10400 1 .leaf .leaf))) (.node 10421 1 (.node 10412 1 (.node 10409 1 (.node 10406 3 .leaf .leaf) .leaf) (.node 10418 1 (.node 10415 1 .leaf .leaf) .leaf)) (.node 10463 2 (.node 10460 2 (.node 10442 2 .leaf .leaf) .leaf) (.node 10496 2 .leaf .leaf))))) (.node 11162 1 (.node 11051 1 (.node 10676 1 (.node 10604 1 (.node 10568 1 (.node 10550 1 .leaf .leaf) .leaf) (.node 10658 1 (.node 10622 1 .leaf .leaf) .leaf)) (.node 11042 2 (.node 11039 2 (.node 11036 4 .leaf .leaf) .leaf) (.node 11048 1 (.node 11045 1 .leaf .leaf) .leaf))) (.node 11069 1 (.node 11060 1 (.node 11057 3 (.node 11054 1 .leaf .leaf) .leaf) (.node 11066 1 (.node 11063 1 .leaf .leaf) .leaf)) (.node 11108 3 (.node 11093 2 (.node 11090 2 .leaf .leaf) .leaf) (.node 11144 1 .leaf .leaf)))) (.node 11372 1 (.node 11324 1 (.node 11252 1 (.node 11216 1 (.node 11198 1 .leaf .leaf) .leaf) (.node 11306 1 (.node 11270 1 .leaf .leaf) .leaf)) (.node 11366 2 (.node 11363 3 (.node 11360 4 .leaf .leaf) .leaf) (.node 11369 1 .leaf .leaf))) (.node 11390 1 (.node 11381 1 (.node 11378 3 (.node 11375 1 .leaf .leaf) .leaf) (.node 11387 1 (.node 11384 1 .leaf .leaf) .leaf)) (.node 11432 2 (.node 11414 2 (.node 11393 1 .leaf .leaf) .leaf) (.node 11435 2 .leaf .leaf)))))) (.node 12173 9 (.node 12071 14 (.node 12020 7 (.node 11630 1 (.node 11540 1 (.node 11522 1 (.node 11486 1 .leaf .leaf) .leaf) (.node 11594 1 (.node 11576 1 .leaf .leaf) .leaf)) (.node 12011 26 (.node 12008 3 (.node 11648 1 .leaf .leaf) .leaf) (.node 12017 14 (.node 12014 9 .leaf .leaf) .leaf))) (.node 12038 29 (.node 12029 2 (.node 12026 5 (.node 12023 9 .leaf .leaf) .leaf) (.node 12035 7 (.node 12032 7 .leaf .leaf) .leaf)) (.node 12065 26 (.node 12062 3 (.node 12041 29 .leaf .leaf) .leaf) (.node 12068 9 .leaf .leaf)))) (.node 12122 5 (.node 12089 12 (.node 12080 10 (.node 12077 9 (.node 12074 7 .leaf .leaf) .leaf) (.node 12086 12 (.node 12083 22 .leaf .leaf) .leaf)) (.node 12116 23 (.node 12095 2 (.node 12092 19 .leaf .leaf) .leaf) (.node 12119 9 .leaf .leaf))) (.node 12140 12 (.node 12131 2 (.node 12128 2 (.node 12125 7 .leaf .leaf) .leaf) (.node 12137 22 (.node 12134 10 .leaf .leaf) .leaf)) (.node 12149 2 (.node 12146 2 (.node 12143 12 .leaf .leaf) .leaf) (.node 12170 23 .leaf .leaf))))) (.node 12278 4 (.node 12227 4 (.node 12191 12 (.node 12182 2 (.node 12179 2 (.node 12176 2 .leaf .leaf) .leaf) (.node 12188 6 (.node 12185 2 .leaf .leaf) .leaf)) (.node 12200 2 (.node 12197 7 (.node 12194 2 .leaf .leaf) .leaf) (.node 12224 13 (.node 12203 2 .leaf .leaf) .leaf))) (.node 12245 3 (.node 12236 2 (.node 12233 2 (.node 12230 2 .leaf .leaf) .leaf) (.node 12242 3 (.node 12239 2 .leaf .leaf) .leaf)) (.node 12254 2 (.node 12251 3 (.node 12248 2 .leaf .leaf) .leaf) (.node 12257 2 .leaf .leaf)))) (.node 12311 2 (.node 12296 3 (.node 12287 2 (.node 12284 2 (.node 12281 4 .leaf .leaf) .leaf) (.node 12293 2 (.node 12290 2 .leaf .leaf) .leaf)) (.node 12305 3 (.node 12302 2 (.node 12299 3 .leaf .leaf) .leaf) (.node 12308 2 .leaf .leaf))) (.node 12347 14 (.node 12338 4 (.node 12335 4 (.node 12332 1 .leaf .leaf) .leaf) (.node 12344 24 (.node 12341 24 .leaf .leaf) .leaf)) (.node 12359 7 (.node 12356 2 (.node 12353 5 .leaf .leaf) .leaf) (.node 12362 7 .leaf .leaf))))))) (.node 13253 2 (.node 12572 12 (.node 12470 29 (.node 12419 12 (.node 12401 5 (.node 12392 19 (.node 12389 9 (.node 12386 6 .leaf .leaf) .leaf) (.node 12398 19 (.node 12395 14 .leaf .leaf) .leaf)) (.node 12410 17 (.node 12407 27 (.node 12404 25 .leaf .leaf) .leaf) (.node 12416 29 (.node 12413 29 .leaf .leaf) .leaf))) (.node 12455 24 (.node 12446 4 (.node 12443 1 (.node 12440 6 .leaf .leaf) .leaf) (.node 12452 24 (.node 12449 4 .leaf .leaf) .leaf)) (.node 12464 7 (.node 12461 27 (.node 12458 5 .leaf .leaf) .leaf) (.node 12467 7 .leaf .leaf)))) (.node 12521 12 (.node 12506 2 (.node 12497 16 (.node 12494 28 (.node 12473 29 .leaf .leaf) .leaf) (.node 12503 8 (.node 12500 14 .leaf .leaf) .leaf)) (.node 12515 7 (.node 12512 20 (.node 12509 2 .leaf .leaf) .leaf) (.node 12518 12 .leaf .leaf))) (.node 12557 14 (.node 12548 28 (.node 12527 2 (.node 12524 19 .leaf .leaf) .leaf) (.node 12554 14 (.node 12551 26 .leaf .leaf) .leaf)) (.node 12566 5 (.node 12563 2 (.node 12560 2 .leaf .leaf) .leaf) (.node 12569 7 .leaf .leaf))))) (.node 13001 12 (.node 12626 3 (.node 12608 2 (.node 12581 8 (.node 12578 19 (.node 12575 12 .leaf .leaf) .leaf) (.node 12605 26 (.node 12602 23 .leaf .leaf) .leaf)) (.node 12617 2 (.node 12614 2 (.node 12611 2 .leaf .leaf) .leaf) (.node 12623 22 (.node 12620 15 .leaf .leaf) .leaf))) (.node 12986 9 (.node 12635 2 (.node 12632 3 (.node 12629 10 .leaf .leaf) .leaf) (.node 12983 6 (.node 12980 8 .leaf .leaf) .leaf)) (.node 12995 1 (.node 12992 1 (.node 12989 4 .leaf .leaf) .leaf) (.node 12998 10 .leaf .leaf)))) (.node 13106 4 (.node 13037 6 (.node 13010 9 (.node 13007 19 (.node 13004 4 .leaf .leaf) .leaf) (.node 13034 13 (.node 13013 2 .leaf .leaf) .leaf)) (.node 13088 6 (.node 13055 17 (.node 13052 32 .leaf .leaf) .leaf) (.node 13091 4 .leaf .leaf))) (.node 13196 4 (.node 13145 3 (.node 13142 8 (.node 13109 3 .leaf .leaf) .leaf) (.node 13163 3 (.node 13160 1 .leaf .leaf) .leaf)) (.node 13217 2 (.node 13214 1 (.node 13199 2 .leaf .leaf) .leaf) (.node 13250 6 .leaf .leaf)))))) (.node 13958 9 (.node 13382 1 (.node 13331 3 (.node 13313 2 (.node 13304 11 (.node 13271 2 (.node 13268 1 .leaf .leaf) .leaf) (.node 13310 5 (.node 13307 14 .leaf .leaf) .leaf)) (.node 13322 15 (.node 13319 2 (.node 13316 2 .leaf .leaf) .leaf) (.node 13328 5 (.node 13325 10 .leaf .leaf) .leaf))) (.node 13367 2 (.node 13358 3 (.node 13337 2 (.node 13334 3 .leaf .leaf) .leaf) (.node 13364 2 (.node 13361 31 .leaf .leaf) .leaf)) (.node 13376 15 (.node 13373 2 (.node 13370 2 .leaf .leaf) .leaf) (.node 13379 17 .leaf .leaf)))) (.node 13487 1 (.node 13430 4 (.node 13391 1 (.node 13388 1 (.node 13385 1 .leaf .leaf) .leaf) (.node 13415 11 (.node 13412 18 .leaf .leaf) .leaf)) (.node 13469 7 (.node 13466 8 (.node 13433 6 .leaf .leaf) .leaf) (.node 13484 1 .leaf .leaf))) (.node 13577 2 (.node 13538 1 (.node 13523 4 (.node 13520 1 .leaf .leaf) .leaf) (.node 13574 1 (.node 13541 1 .leaf .leaf) .leaf)) (.node 13952 8 (.node 13595 1 (.node 13592 1 .leaf .leaf) .leaf) (.node 13955 6 .leaf .leaf))))) (.node 14279 9 (.node 14009 26 (.node 13976 4 (.node 13967 24 (.node 13964 4 (.node 13961 4 .leaf .leaf) .leaf) (.node 13973 12 (.node 13970 10 .leaf .leaf) .leaf)) (.node 13985 2 (.node 13982 9 (.node 13979 19 .leaf .leaf) .leaf) (.node 14006 3 .leaf .leaf))) (.node 14168 23 (.node 14078 10 (.node 14060 3 (.node 14024 5 .leaf .leaf) .leaf) (.node 14132 10 (.node 14114 23 .leaf .leaf) .leaf)) (.node 14240 3 (.node 14222 13 (.node 14186 6 .leaf .leaf) .leaf) (.node 14276 11 .leaf .leaf)))) (.node 14330 3 (.node 14297 10 (.node 14288 2 (.node 14285 2 (.node 14282 19 .leaf .leaf) .leaf) (.node 14294 25 (.node 14291 2 .leaf .leaf) .leaf)) (.node 14306 3 (.node 14303 29 (.node 14300 17 .leaf .leaf) .leaf) (.node 14309 2 .leaf .leaf))) (.node 14456 1 (.node 14384 28 (.node 14351 17 (.node 14348 15 .leaf .leaf) .leaf) (.node 14438 28 (.node 14402 20 .leaf .leaf) .leaf)) (.node 14546 23 (.node 14510 1 (.node 14492 8 .leaf .leaf) .leaf) (.node 14564 1 .leaf .leaf))))))))
private def wnaf2W5Tree_L_L : RankBst := (.node 9578 1 wnaf2W5Tree_L_L_L wnaf2W5Tree_L_L_R)
private def wnaf2W5Tree_L_R_L : RankBst := (.node 111482 9 (.node 16490 1 (.node 15536 1 (.node 15248 33 (.node 14978 6 (.node 14942 32 (.node 14933 4 (.node 14930 3 (.node 14927 5 .leaf .leaf) .leaf) (.node 14939 1 (.node 14936 1 .leaf .leaf) .leaf)) (.node 14951 2 (.node 14948 3 (.node 14945 3 .leaf .leaf) .leaf) (.node 14957 2 (.node 14954 2 .leaf .leaf) .leaf))) (.node 15104 1 (.node 15032 4 (.node 14996 10 (.node 14981 4 .leaf .leaf) .leaf) (.node 15086 4 (.node 15050 4 .leaf .leaf) .leaf)) (.node 15194 2 (.node 15158 1 (.node 15140 4 .leaf .leaf) .leaf) (.node 15212 1 .leaf .leaf)))) (.node 15281 1 (.node 15266 20 (.node 15257 1 (.node 15254 3 (.node 15251 31 .leaf .leaf) .leaf) (.node 15263 1 (.node 15260 1 .leaf .leaf) .leaf)) (.node 15275 1 (.node 15272 5 (.node 15269 5 .leaf .leaf) .leaf) (.node 15278 1 .leaf .leaf))) (.node 15410 1 (.node 15323 17 (.node 15320 5 (.node 15302 18 .leaf .leaf) .leaf) (.node 15374 1 (.node 15356 2 .leaf .leaf) .leaf)) (.node 15482 1 (.node 15464 1 (.node 15428 1 .leaf .leaf) .leaf) (.node 15518 1 .leaf .leaf))))) (.node 16184 1 (.node 15929 1 (.node 15911 1 (.node 15902 31 (.node 15899 21 (.node 15896 8 .leaf .leaf) .leaf) (.node 15908 1 (.node 15905 1 .leaf .leaf) .leaf)) (.node 15920 1 (.node 15917 12 (.node 15914 1 .leaf .leaf) .leaf) (.node 15926 1 (.node 15923 1 .leaf .leaf) .leaf))) (.node 16058 1 (.node 15968 15 (.node 15953 9 (.node 15950 18 .leaf .leaf) .leaf) (.node 16022 1 (.node 16004 1 .leaf .leaf) .leaf)) (.node 16130 1 (.node 16112 1 (.node 16076 1 .leaf .leaf) .leaf) (.node 16166 1 .leaf .leaf)))) (.node 16250 1 (.node 16235 1 (.node 16226 19 (.node 16223 9 (.node 16220 6 .leaf .leaf) .leaf) (.node 16232 1 (.node 16229 1 .leaf .leaf) .leaf)) (.node 16244 1 (.node 16241 1 (.node 16238 25 .leaf .leaf) .leaf) (.node 16247 1 .leaf .leaf))) (.node 16346 1 (.node 16292 5 (.node 16274 18 (.node 16253 1 .leaf .leaf) .leaf) (.node 16328 8 (.node 16295 17 .leaf .leaf) .leaf)) (.node 16436 1 (.node 16400 1 (.node 16382 1 .leaf .leaf) .leaf) (.node 16454 1 .leaf .leaf)))))) (.node 17426 1 (.node 17138 1 (.node 16898 1 (.node 16880 1 (.node 16871 2 (.node 16868 13 (.node 16508 1 .leaf .leaf) .leaf) (.node 16877 1 (.node 16874 2 .leaf .leaf) .leaf)) (.node 16889 12 (.node 16886 1 (.node 16883 1 .leaf .leaf) .leaf) (.node 16895 1 (.node 16892 1 .leaf .leaf) .leaf))) (.node 16994 1 (.node 16925 2 (.node 16922 6 (.node 16901 1 .leaf .leaf) .leaf) (.node 16976 1 (.node 16940 15 .leaf .leaf) .leaf)) (.node 17084 1 (.node 17048 1 (.node 17030 1 .leaf .leaf) .leaf) (.node 17102 1 .leaf .leaf)))) (.node 17219 1 (.node 17204 1 (.node 17195 5 (.node 17192 16 (.node 17156 1 .leaf .leaf) .leaf) (.node 17201 1 (.node 17198 3 .leaf .leaf) .leaf)) (.node 17213 1 (.node 17210 3 (.node 17207 1 .leaf .leaf) .leaf) (.node 17216 1 .leaf .leaf))) (.node 17300 2 (.node 17246 9 (.node 17225 1 (.node 17222 1 .leaf .leaf) .leaf) (.node 17267 3 (.node 17264 5 .leaf .leaf) .leaf)) (.node 17372 1 (.node 17354 1 (.node 17318 1 .leaf .leaf) .leaf) (.node 17408 1 .leaf .leaf))))) (.node 111230 3 (.node 111179 9 (.node 111161 7 (.node 111152 30 (.node 17480 1 (.node 17462 1 .leaf .leaf) .leaf) (.node 111158 14 (.node 111155 16 .leaf .leaf) .leaf)) (.node 111170 27 (.node 111167 2 (.node 111164 2 .leaf .leaf) .leaf) (.node 111176 19 (.node 111173 7 .leaf .leaf) .leaf))) (.node 111215 1 (.node 111206 13 (.node 111185 2 (.node 111182 2 .leaf .leaf) .leaf) (.node 111212 3 (.node 111209 6 .leaf .leaf) .leaf)) (.node 111224 32 (.node 111221 1 (.node 111218 1 .leaf .leaf) .leaf) (.node 111227 3 .leaf .leaf)))) (.node 111335 3 (.node 111278 4 (.node 111239 2 (.node 111236 2 (.node 111233 3 .leaf .leaf) .leaf) (.node 111263 4 (.node 111260 4 .leaf .leaf) .leaf)) (.node 111317 4 (.node 111314 1 (.node 111281 3 .leaf .leaf) .leaf) (.node 111332 1 .leaf .leaf))) (.node 111425 2 (.node 111386 1 (.node 111371 3 (.node 111368 1 .leaf .leaf) .leaf) (.node 111422 1 (.node 111389 1 .leaf .leaf) .leaf)) (.node 111476 11 (.node 111443 1 (.node 111440 1 .leaf .leaf) .leaf) (.node 111479 31 .leaf .leaf))))))) (.node 116012 1 (.node 112232 1 (.node 111695 2 (.node 111548 20 (.node 111500 1 (.node 111491 2 (.node 111488 2 (.node 111485 14 .leaf .leaf) .leaf) (.node 111497 27 (.node 111494 5 .leaf .leaf) .leaf)) (.node 111509 1 (.node 111506 1 (.node 111503 1 .leaf .leaf) .leaf) (.node 111533 16 (.node 111530 11 .leaf .leaf) .leaf))) (.node 111638 1 (.node 111587 11 (.node 111584 18 (.node 111551 10 .leaf .leaf) .leaf) (.node 111605 1 (.node 111602 1 .leaf .leaf) .leaf)) (.node 111659 1 (.node 111656 1 (.node 111641 21 .leaf .leaf) .leaf) (.node 111692 1 .leaf .leaf)))) (.node 112136 1 (.node 111767 1 (.node 111746 1 (.node 111713 1 (.node 111710 1 .leaf .leaf) .leaf) (.node 111764 1 (.node 111749 2 .leaf .leaf) .leaf)) (.node 112130 2 (.node 112127 2 (.node 112124 30 .leaf .leaf) .leaf) (.node 112133 2 .leaf .leaf))) (.node 112154 1 (.node 112145 5 (.node 112142 12 (.node 112139 1 .leaf .leaf) .leaf) (.node 112151 1 (.node 112148 1 .leaf .leaf) .leaf)) (.node 112181 2 (.node 112178 2 (.node 112157 1 .leaf .leaf) .leaf) (.node 112196 3 .leaf .leaf))))) (.node 113114 1 (.node 112520 4 (.node 112394 1 (.node 112304 1 (.node 112286 1 (.node 112250 1 .leaf .leaf) .leaf) (.node 112358 1 (.node 112340 1 .leaf .leaf) .leaf)) (.node 112466 3 (.node 112448 33 (.node 112412 1 .leaf .leaf) .leaf) (.node 112502 6 (.node 112469 3 .leaf .leaf) .leaf))) (.node 112682 1 (.node 112610 3 (.node 112574 3 (.node 112556 4 .leaf .leaf) .leaf) (.node 112664 2 (.node 112628 1 .leaf .leaf) .leaf)) (.node 113096 20 (.node 112736 1 (.node 112718 2 .leaf .leaf) .leaf) (.node 113099 2 .leaf .leaf)))) (.node 114410 1 (.node 114068 1 (.node 113438 2 (.node 113420 2 (.node 113150 1 .leaf .leaf) .leaf) (.node 113492 20 (.node 113441 1 .leaf .leaf) .leaf)) (.node 114122 1 (.node 114086 1 (.node 114071 1 .leaf .leaf) .leaf) (.node 114392 1 .leaf .leaf))) (.node 115094 1 (.node 115040 1 (.node 114464 1 (.node 114413 1 .leaf .leaf) .leaf) (.node 115058 1 (.node 115043 1 .leaf .leaf) .leaf)) (.node 115385 1 (.node 115382 1 (.node 115364 1 .leaf .leaf) .leaf) (.node 115436 1 .leaf .leaf)))))) (.node 117959 6 (.node 117314 5 (.node 117056 32 (.node 116357 1 (.node 116066 1 (.node 116030 1 (.node 116015 1 .leaf .leaf) .leaf) (.node 116354 1 (.node 116336 1 .leaf .leaf) .leaf)) (.node 116987 6 (.node 116984 8 (.node 116408 1 .leaf .leaf) .leaf) (.node 117038 13 (.node 117002 10 .leaf .leaf) .leaf))) (.node 117218 1 (.node 117146 8 (.node 117110 4 (.node 117092 6 .leaf .leaf) .leaf) (.node 117200 4 (.node 117164 1 .leaf .leaf) .leaf)) (.node 117308 11 (.node 117272 1 (.node 117254 6 .leaf .leaf) .leaf) (.node 117311 14 .leaf .leaf)))) (.node 117380 15 (.node 117332 5 (.node 117323 2 (.node 117320 2 (.node 117317 2 .leaf .leaf) .leaf) (.node 117329 10 (.node 117326 15 .leaf .leaf) .leaf)) (.node 117341 2 (.node 117338 3 (.node 117335 3 .leaf .leaf) .leaf) (.node 117362 3 .leaf .leaf))) (.node 117524 1 (.node 117434 4 (.node 117416 18 (.node 117383 17 .leaf .leaf) .leaf) (.node 117488 1 (.node 117470 8 .leaf .leaf) .leaf)) (.node 117596 1 (.node 117578 1 (.node 117542 1 .leaf .leaf) .leaf) (.node 117956 8 .leaf .leaf))))) (.node 120296 5 (.node 119252 33 (.node 118352 15 (.node 118280 11 (.node 118010 3 (.node 117974 10 .leaf .leaf) .leaf) (.node 118301 10 (.node 118298 25 .leaf .leaf) .leaf)) (.node 118946 32 (.node 118931 5 (.node 118928 30 .leaf .leaf) .leaf) (.node 118982 6 .leaf .leaf))) (.node 119918 1 (.node 119324 5 (.node 119273 5 (.node 119270 20 .leaf .leaf) .leaf) (.node 119903 21 (.node 119900 8 .leaf .leaf) .leaf)) (.node 120242 25 (.node 120224 6 (.node 119954 18 .leaf .leaf) .leaf) (.node 120245 1 .leaf .leaf)))) (.node 121862 1 (.node 121214 3 (.node 120890 1 (.node 120875 2 (.node 120872 13 .leaf .leaf) .leaf) (.node 121196 11 (.node 120926 6 .leaf .leaf) .leaf)) (.node 121844 13 (.node 121268 5 (.node 121217 1 .leaf .leaf) .leaf) (.node 121847 2 .leaf .leaf))) (.node 128648 30 (.node 122186 3 (.node 122168 16 (.node 121898 2 .leaf .leaf) .leaf) (.node 122240 2 (.node 122189 1 .leaf .leaf) .leaf)) (.node 128657 7 (.node 128654 14 (.node 128651 16 .leaf .leaf) .leaf) (.node 128660 1 .leaf .leaf))))))))
private def wnaf2W5Tree_L_R_R : RankBst := (.node 153290 2 (.node 138710 1 (.node 134483 5 (.node 129080 1 (.node 128810 1 (.node 128681 1 (.node 128672 1 (.node 128669 7 (.node 128666 27 .leaf .leaf) .leaf) (.node 128678 1 (.node 128675 1 .leaf .leaf) .leaf)) (.node 128720 1 (.node 128705 6 (.node 128702 1 .leaf .leaf) .leaf) (.node 128774 1 (.node 128756 1 .leaf .leaf) .leaf))) (.node 128972 11 (.node 128882 1 (.node 128864 1 (.node 128828 1 .leaf .leaf) .leaf) (.node 128936 1 (.node 128918 1 .leaf .leaf) .leaf)) (.node 129026 11 (.node 128993 1 (.node 128990 1 .leaf .leaf) .leaf) (.node 129044 1 .leaf .leaf)))) (.node 129674 1 (.node 129242 1 (.node 129152 1 (.node 129134 1 (.node 129098 1 .leaf .leaf) .leaf) (.node 129206 1 (.node 129188 1 .leaf .leaf) .leaf)) (.node 129623 2 (.node 129620 30 (.node 129260 1 .leaf .leaf) .leaf) (.node 129638 1 .leaf .leaf))) (.node 132536 1 (.node 130934 1 (.node 130592 1 (.node 129962 3 .leaf .leaf) .leaf) (.node 131906 1 (.node 131564 1 .leaf .leaf) .leaf)) (.node 133850 1 (.node 133508 1 (.node 132878 1 .leaf .leaf) .leaf) (.node 134480 4 .leaf .leaf))))) (.node 134837 1 (.node 134804 2 (.node 134642 1 (.node 134552 3 (.node 134534 6 (.node 134498 1 .leaf .leaf) .leaf) (.node 134606 1 (.node 134588 1 .leaf .leaf) .leaf)) (.node 134714 1 (.node 134696 1 (.node 134660 1 .leaf .leaf) .leaf) (.node 134768 1 (.node 134750 1 .leaf .leaf) .leaf))) (.node 134822 10 (.node 134813 1 (.node 134810 2 (.node 134807 2 .leaf .leaf) .leaf) (.node 134819 1 (.node 134816 1 .leaf .leaf) .leaf)) (.node 134831 1 (.node 134828 2 (.node 134825 5 .leaf .leaf) .leaf) (.node 134834 1 .leaf .leaf)))) (.node 135092 1 (.node 134966 1 (.node 134879 1 (.node 134876 1 (.node 134858 2 .leaf .leaf) .leaf) (.node 134930 1 (.node 134912 2 .leaf .leaf) .leaf)) (.node 135038 1 (.node 135020 1 (.node 134984 1 .leaf .leaf) .leaf) (.node 135074 1 .leaf .leaf))) (.node 136424 2 (.node 135794 6 (.node 135776 5 (.node 135452 20 .leaf .leaf) .leaf) (.node 135848 2 (.node 135797 5 .leaf .leaf) .leaf)) (.node 137738 1 (.node 137396 1 (.node 136766 3 .leaf .leaf) .leaf) (.node 138368 1 .leaf .leaf)))))) (.node 148430 1 (.node 146378 1 (.node 146171 1 (.node 146153 1 (.node 146144 3 (.node 139682 1 (.node 139340 1 .leaf .leaf) .leaf) (.node 146150 2 (.node 146147 2 .leaf .leaf) .leaf)) (.node 146162 1 (.node 146159 1 (.node 146156 1 .leaf .leaf) .leaf) (.node 146168 1 (.node 146165 1 .leaf .leaf) .leaf))) (.node 146252 1 (.node 146198 1 (.node 146177 1 (.node 146174 1 .leaf .leaf) .leaf) (.node 146216 1 (.node 146201 1 .leaf .leaf) .leaf)) (.node 146324 1 (.node 146306 1 (.node 146270 1 .leaf .leaf) .leaf) (.node 146360 1 .leaf .leaf)))) (.node 146648 1 (.node 146522 6 (.node 146468 1 (.node 146432 1 (.node 146414 1 .leaf .leaf) .leaf) (.node 146489 1 (.node 146486 1 .leaf .leaf) .leaf)) (.node 146594 1 (.node 146576 1 (.node 146540 1 .leaf .leaf) .leaf) (.node 146630 1 .leaf .leaf))) (.node 147119 2 (.node 146738 1 (.node 146702 1 (.node 146684 1 .leaf .leaf) .leaf) (.node 147116 2 (.node 146756 1 .leaf .leaf) .leaf)) (.node 147458 2 (.node 147170 1 (.node 147134 1 .leaf .leaf) .leaf) (.node 148088 1 .leaf .leaf))))) (.node 152309 1 (.node 152084 1 (.node 151346 1 (.node 150032 1 (.node 149402 1 (.node 149060 1 .leaf .leaf) .leaf) (.node 151004 1 (.node 150374 1 .leaf .leaf) .leaf)) (.node 151994 1 (.node 151979 1 (.node 151976 1 .leaf .leaf) .leaf) (.node 152048 1 (.node 152030 1 .leaf .leaf) .leaf))) (.node 152246 1 (.node 152156 1 (.node 152138 1 (.node 152102 1 .leaf .leaf) .leaf) (.node 152210 1 (.node 152192 1 .leaf .leaf) .leaf)) (.node 152303 2 (.node 152300 2 (.node 152264 1 .leaf .leaf) .leaf) (.node 152306 1 .leaf .leaf)))) (.node 152375 1 (.node 152327 1 (.node 152318 10 (.node 152315 1 (.node 152312 1 .leaf .leaf) .leaf) (.node 152324 1 (.node 152321 1 .leaf .leaf) .leaf)) (.node 152354 1 (.node 152333 1 (.node 152330 1 .leaf .leaf) .leaf) (.node 152372 1 .leaf .leaf))) (.node 152534 1 (.node 152462 1 (.node 152426 1 (.node 152408 1 .leaf .leaf) .leaf) (.node 152516 1 (.node 152480 1 .leaf .leaf) .leaf)) (.node 152948 2 (.node 152588 1 (.node 152570 1 .leaf .leaf) .leaf) (.node 153272 2 .leaf .leaf))))))) (.node 169958 1 (.node 164234 1 (.node 163694 1 (.node 163643 2 (.node 155234 1 (.node 153920 1 (.node 153344 1 (.node 153293 1 .leaf .leaf) .leaf) (.node 154892 1 (.node 154262 1 .leaf .leaf) .leaf)) (.node 156836 1 (.node 156206 1 (.node 155864 1 .leaf .leaf) .leaf) (.node 163640 3 (.node 157178 1 .leaf .leaf) .leaf))) (.node 163661 1 (.node 163652 1 (.node 163649 1 (.node 163646 2 .leaf .leaf) .leaf) (.node 163658 1 (.node 163655 1 .leaf .leaf) .leaf)) (.node 163670 1 (.node 163667 1 (.node 163664 1 .leaf .leaf) .leaf) (.node 163673 1 .leaf .leaf)))) (.node 163964 1 (.node 163820 1 (.node 163748 1 (.node 163712 1 (.node 163697 1 .leaf .leaf) .leaf) (.node 163802 1 (.node 163766 1 .leaf .leaf) .leaf)) (.node 163910 1 (.node 163874 1 (.node 163856 1 .leaf .leaf) .leaf) (.node 163928 1 .leaf .leaf))) (.node 164090 1 (.node 164018 2 (.node 163985 1 (.node 163982 1 .leaf .leaf) .leaf) (.node 164072 1 (.node 164036 1 .leaf .leaf) .leaf)) (.node 164180 1 (.node 164144 1 (.node 164126 1 .leaf .leaf) .leaf) (.node 164198 1 .leaf .leaf))))) (.node 169652 1 (.node 167870 1 (.node 164954 2 (.node 164615 2 (.node 164612 2 (.node 164252 1 .leaf .leaf) .leaf) (.node 164666 1 (.node 164630 1 .leaf .leaf) .leaf)) (.node 166556 1 (.node 165926 1 (.node 165584 1 .leaf .leaf) .leaf) (.node 167528 1 (.node 166898 1 .leaf .leaf) .leaf))) (.node 169526 1 (.node 169472 1 (.node 168842 1 (.node 168500 1 .leaf .leaf) .leaf) (.node 169490 1 (.node 169475 1 .leaf .leaf) .leaf)) (.node 169598 1 (.node 169580 1 (.node 169544 1 .leaf .leaf) .leaf) (.node 169634 1 .leaf .leaf)))) (.node 169814 3 (.node 169799 2 (.node 169742 1 (.node 169706 1 (.node 169688 1 .leaf .leaf) .leaf) (.node 169796 2 (.node 169760 1 .leaf .leaf) .leaf)) (.node 169808 1 (.node 169805 1 (.node 169802 1 .leaf .leaf) .leaf) (.node 169811 1 .leaf .leaf))) (.node 169850 1 (.node 169823 1 (.node 169820 1 (.node 169817 1 .leaf .leaf) .leaf) (.node 169829 1 (.node 169826 1 .leaf .leaf) .leaf)) (.node 169904 1 (.node 169871 1 (.node 169868 1 .leaf .leaf) .leaf) (.node 169922 1 .leaf .leaf)))))) (.node 181514 2 (.node 181148 1 (.node 171758 1 (.node 170444 2 (.node 170030 1 (.node 170012 1 (.node 169976 1 .leaf .leaf) .leaf) (.node 170084 1 (.node 170066 1 .leaf .leaf) .leaf)) (.node 170789 1 (.node 170786 2 (.node 170768 2 .leaf .leaf) .leaf) (.node 171416 1 (.node 170840 1 .leaf .leaf) .leaf))) (.node 174674 1 (.node 173360 1 (.node 172730 1 (.node 172388 1 .leaf .leaf) .leaf) (.node 174332 1 (.node 173702 1 .leaf .leaf) .leaf)) (.node 181142 2 (.node 181139 2 (.node 181136 3 .leaf .leaf) .leaf) (.node 181145 1 .leaf .leaf)))) (.node 181244 1 (.node 181166 1 (.node 181157 1 (.node 181154 1 (.node 181151 1 .leaf .leaf) .leaf) (.node 181163 1 (.node 181160 1 .leaf .leaf) .leaf)) (.node 181193 1 (.node 181190 1 (.node 181169 1 .leaf .leaf) .leaf) (.node 181208 1 .leaf .leaf))) (.node 181406 1 (.node 181316 1 (.node 181298 1 (.node 181262 1 .leaf .leaf) .leaf) (.node 181370 1 (.node 181352 1 .leaf .leaf) .leaf)) (.node 181478 1 (.node 181460 1 (.node 181424 1 .leaf .leaf) .leaf) (.node 181481 1 .leaf .leaf))))) (.node 186338 1 (.node 182111 2 (.node 181676 1 (.node 181586 1 (.node 181568 1 (.node 181532 1 .leaf .leaf) .leaf) (.node 181640 1 (.node 181622 1 .leaf .leaf) .leaf)) (.node 181748 1 (.node 181730 1 (.node 181694 1 .leaf .leaf) .leaf) (.node 182108 2 .leaf .leaf))) (.node 184052 1 (.node 182450 2 (.node 182162 1 (.node 182126 1 .leaf .leaf) .leaf) (.node 183422 1 (.node 183080 1 .leaf .leaf) .leaf)) (.node 185366 1 (.node 185024 1 (.node 184394 1 .leaf .leaf) .leaf) (.node 185996 1 .leaf .leaf)))) (.node 187202 1 (.node 187076 1 (.node 186986 1 (.node 186971 1 (.node 186968 1 .leaf .leaf) .leaf) (.node 187040 1 (.node 187022 1 .leaf .leaf) .leaf)) (.node 187148 1 (.node 187130 1 (.node 187094 1 .leaf .leaf) .leaf) (.node 187184 1 .leaf .leaf))) (.node 187301 1 (.node 187292 2 (.node 187256 1 (.node 187238 1 .leaf .leaf) .leaf) (.node 187298 1 (.node 187295 2 .leaf .leaf) .leaf)) (.node 187310 3 (.node 187307 1 (.node 187304 1 .leaf .leaf) .leaf) (.node 187313 1 .leaf .leaf))))))))
private def wnaf2W5Tree_L_R : RankBst := (.node 128663 1 wnaf2W5Tree_L_R_L wnaf2W5Tree_L_R_R)
private def wnaf2W5Tree_L : RankBst := (.node 14924 30 wnaf2W5Tree_L_L wnaf2W5Tree_L_R)
private def wnaf2W5Tree_R_L_L : RankBst := (.node 216524 5 (.node 204788 2 (.node 198794 1 (.node 190226 1 (.node 187526 1 (.node 187367 1 (.node 187325 1 (.node 187322 1 (.node 187319 1 .leaf .leaf) .leaf) (.node 187364 1 (.node 187346 1 .leaf .leaf) .leaf)) (.node 187454 1 (.node 187418 1 (.node 187400 1 .leaf .leaf) .leaf) (.node 187508 1 (.node 187472 1 .leaf .leaf) .leaf))) (.node 188285 1 (.node 187940 2 (.node 187580 1 (.node 187562 1 .leaf .leaf) .leaf) (.node 188282 2 (.node 188264 2 .leaf .leaf) .leaf)) (.node 189254 1 (.node 188912 1 (.node 188336 1 .leaf .leaf) .leaf) (.node 189884 1 .leaf .leaf)))) (.node 198650 1 (.node 198635 2 (.node 191828 1 (.node 191198 1 (.node 190856 1 .leaf .leaf) .leaf) (.node 198632 3 (.node 192170 1 .leaf .leaf) .leaf)) (.node 198644 1 (.node 198641 1 (.node 198638 2 .leaf .leaf) .leaf) (.node 198647 1 .leaf .leaf))) (.node 198686 1 (.node 198659 1 (.node 198656 1 (.node 198653 1 .leaf .leaf) .leaf) (.node 198665 1 (.node 198662 1 .leaf .leaf) .leaf)) (.node 198740 1 (.node 198704 1 (.node 198689 1 .leaf .leaf) .leaf) (.node 198758 1 .leaf .leaf))))) (.node 199946 2 (.node 199082 1 (.node 198956 1 (.node 198866 1 (.node 198848 1 (.node 198812 1 .leaf .leaf) .leaf) (.node 198920 1 (.node 198902 1 .leaf .leaf) .leaf)) (.node 199010 2 (.node 198977 1 (.node 198974 1 .leaf .leaf) .leaf) (.node 199064 1 (.node 199028 1 .leaf .leaf) .leaf))) (.node 199244 1 (.node 199172 1 (.node 199136 1 (.node 199118 1 .leaf .leaf) .leaf) (.node 199226 1 (.node 199190 1 .leaf .leaf) .leaf)) (.node 199622 1 (.node 199607 2 (.node 199604 2 .leaf .leaf) .leaf) (.node 199658 1 .leaf .leaf)))) (.node 204482 1 (.node 202862 1 (.node 201548 1 (.node 200918 1 (.node 200576 1 .leaf .leaf) .leaf) (.node 202520 1 (.node 201890 1 .leaf .leaf) .leaf)) (.node 204464 1 (.node 203834 1 (.node 203492 1 .leaf .leaf) .leaf) (.node 204467 1 .leaf .leaf))) (.node 204644 1 (.node 204572 1 (.node 204536 1 (.node 204518 1 .leaf .leaf) .leaf) (.node 204626 1 (.node 204590 1 .leaf .leaf) .leaf)) (.node 204734 1 (.node 204698 1 (.node 204680 1 .leaf .leaf) .leaf) (.node 204752 1 .leaf .leaf)))))) (.node 216155 29 (.node 205436 2 (.node 204842 1 (.node 204806 3 (.node 204797 1 (.node 204794 1 (.node 204791 2 .leaf .leaf) .leaf) (.node 204803 1 (.node 204800 1 .leaf .leaf) .leaf)) (.node 204815 1 (.node 204812 1 (.node 204809 1 .leaf .leaf) .leaf) (.node 204821 1 (.node 204818 1 .leaf .leaf) .leaf))) (.node 204968 1 (.node 204896 1 (.node 204863 1 (.node 204860 1 .leaf .leaf) .leaf) (.node 204950 1 (.node 204914 1 .leaf .leaf) .leaf)) (.node 205058 1 (.node 205022 1 (.node 205004 1 .leaf .leaf) .leaf) (.node 205076 1 .leaf .leaf)))) (.node 209324 1 (.node 206750 1 (.node 205781 1 (.node 205778 2 (.node 205760 2 .leaf .leaf) .leaf) (.node 206408 1 (.node 205832 1 .leaf .leaf) .leaf)) (.node 208352 1 (.node 207722 1 (.node 207380 1 .leaf .leaf) .leaf) (.node 208694 1 .leaf .leaf))) (.node 216140 5 (.node 216131 21 (.node 216128 8 (.node 209666 1 .leaf .leaf) .leaf) (.node 216137 7 (.node 216134 31 .leaf .leaf) .leaf)) (.node 216149 12 (.node 216146 2 (.node 216143 5 .leaf .leaf) .leaf) (.node 216152 4 .leaf .leaf))))) (.node 216344 4 (.node 216209 3 (.node 216191 9 (.node 216182 18 (.node 216161 24 (.node 216158 29 .leaf .leaf) .leaf) (.node 216188 3 (.node 216185 16 .leaf .leaf) .leaf)) (.node 216200 15 (.node 216197 2 (.node 216194 2 .leaf .leaf) .leaf) (.node 216206 3 (.node 216203 5 .leaf .leaf) .leaf))) (.node 216257 7 (.node 216236 13 (.node 216215 2 (.node 216212 4 .leaf .leaf) .leaf) (.node 216254 10 (.node 216239 16 .leaf .leaf) .leaf)) (.node 216308 1 (.node 216293 7 (.node 216290 18 .leaf .leaf) .leaf) (.node 216311 3 .leaf .leaf)))) (.node 216461 14 (.node 216416 1 (.node 216365 5 (.node 216362 1 (.node 216347 4 .leaf .leaf) .leaf) (.node 216401 2 (.node 216398 4 .leaf .leaf) .leaf)) (.node 216455 9 (.node 216452 6 (.node 216419 2 .leaf .leaf) .leaf) (.node 216458 19 .leaf .leaf))) (.node 216479 29 (.node 216470 25 (.node 216467 5 (.node 216464 19 .leaf .leaf) .leaf) (.node 216476 17 (.node 216473 27 .leaf .leaf) .leaf)) (.node 216506 6 (.node 216485 12 (.node 216482 29 .leaf .leaf) .leaf) (.node 216509 1 .leaf .leaf))))))) (.node 218405 1 (.node 217436 2 (.node 217115 1 (.node 216686 15 (.node 216614 28 (.node 216563 16 (.node 216560 28 (.node 216527 27 .leaf .leaf) .leaf) (.node 216581 7 (.node 216578 20 .leaf .leaf) .leaf)) (.node 216635 7 (.node 216632 5 (.node 216617 26 .leaf .leaf) .leaf) (.node 216671 21 (.node 216668 8 .leaf .leaf) .leaf))) (.node 217100 8 (.node 216725 26 (.node 216722 23 (.node 216689 6 .leaf .leaf) .leaf) (.node 216743 22 (.node 216740 15 .leaf .leaf) .leaf)) (.node 217109 7 (.node 217106 31 (.node 217103 21 .leaf .leaf) .leaf) (.node 217112 1 .leaf .leaf)))) (.node 217226 1 (.node 217133 1 (.node 217124 1 (.node 217121 12 (.node 217118 2 .leaf .leaf) .leaf) (.node 217130 1 (.node 217127 1 .leaf .leaf) .leaf)) (.node 217172 15 (.node 217157 16 (.node 217154 18 .leaf .leaf) .leaf) (.node 217208 1 .leaf .leaf))) (.node 217388 1 (.node 217316 1 (.node 217280 1 (.node 217262 1 .leaf .leaf) .leaf) (.node 217370 1 (.node 217334 1 .leaf .leaf) .leaf)) (.node 217430 3 (.node 217427 31 (.node 217424 16 .leaf .leaf) .leaf) (.node 217433 2 .leaf .leaf))))) (.node 218084 1 (.node 217550 10 (.node 217454 1 (.node 217445 17 (.node 217442 8 (.node 217439 2 .leaf .leaf) .leaf) (.node 217451 1 (.node 217448 3 .leaf .leaf) .leaf)) (.node 217496 8 (.node 217478 28 (.node 217457 1 .leaf .leaf) .leaf) (.node 217532 28 (.node 217499 7 .leaf .leaf) .leaf))) (.node 217712 1 (.node 217640 2 (.node 217604 1 (.node 217586 11 .leaf .leaf) .leaf) (.node 217694 2 (.node 217658 1 .leaf .leaf) .leaf)) (.node 218078 3 (.node 218075 11 (.node 218072 13 .leaf .leaf) .leaf) (.node 218081 1 .leaf .leaf)))) (.node 218180 1 (.node 218102 1 (.node 218093 6 (.node 218090 1 (.node 218087 1 .leaf .leaf) .leaf) (.node 218099 1 (.node 218096 1 .leaf .leaf) .leaf)) (.node 218129 2 (.node 218126 4 (.node 218105 1 .leaf .leaf) .leaf) (.node 218144 3 .leaf .leaf))) (.node 218342 1 (.node 218252 1 (.node 218234 1 (.node 218198 1 .leaf .leaf) .leaf) (.node 218306 1 (.node 218288 1 .leaf .leaf) .leaf)) (.node 218399 31 (.node 218396 16 (.node 218360 1 .leaf .leaf) .leaf) (.node 218402 2 .leaf .leaf)))))) (.node 219374 2 (.node 219053 1 (.node 218504 2 (.node 218423 1 (.node 218414 8 (.node 218411 1 (.node 218408 1 .leaf .leaf) .leaf) (.node 218420 1 (.node 218417 1 .leaf .leaf) .leaf)) (.node 218450 28 (.node 218429 1 (.node 218426 1 .leaf .leaf) .leaf) (.node 218471 7 (.node 218468 8 .leaf .leaf) .leaf))) (.node 218666 1 (.node 218576 1 (.node 218558 1 (.node 218522 1 .leaf .leaf) .leaf) (.node 218630 1 (.node 218612 1 .leaf .leaf) .leaf)) (.node 219047 2 (.node 219044 13 (.node 218684 1 .leaf .leaf) .leaf) (.node 219050 2 .leaf .leaf)))) (.node 219116 3 (.node 219071 1 (.node 219062 1 (.node 219059 1 (.node 219056 1 .leaf .leaf) .leaf) (.node 219068 1 (.node 219065 3 .leaf .leaf) .leaf)) (.node 219098 2 (.node 219077 1 (.node 219074 1 .leaf .leaf) .leaf) (.node 219101 2 .leaf .leaf))) (.node 219278 1 (.node 219206 1 (.node 219170 1 (.node 219152 1 .leaf .leaf) .leaf) (.node 219260 1 (.node 219224 1 .leaf .leaf) .leaf)) (.node 219368 4 (.node 219332 1 (.node 219314 1 .leaf .leaf) .leaf) (.node 219371 3 .leaf .leaf))))) (.node 220019 2 (.node 219440 2 (.node 219392 1 (.node 219383 1 (.node 219380 1 (.node 219377 1 .leaf .leaf) .leaf) (.node 219389 1 (.node 219386 3 .leaf .leaf) .leaf)) (.node 219401 1 (.node 219398 1 (.node 219395 1 .leaf .leaf) .leaf) (.node 219422 2 .leaf .leaf))) (.node 219584 1 (.node 219494 1 (.node 219476 2 (.node 219443 2 .leaf .leaf) .leaf) (.node 219548 1 (.node 219530 1 .leaf .leaf) .leaf)) (.node 219656 1 (.node 219638 1 (.node 219602 1 .leaf .leaf) .leaf) (.node 220016 8 .leaf .leaf)))) (.node 220070 2 (.node 220037 3 (.node 220028 1 (.node 220025 1 (.node 220022 2 .leaf .leaf) .leaf) (.node 220034 1 (.node 220031 1 .leaf .leaf) .leaf)) (.node 220046 1 (.node 220043 1 (.node 220040 1 .leaf .leaf) .leaf) (.node 220049 1 .leaf .leaf))) (.node 220196 1 (.node 220124 1 (.node 220088 3 (.node 220073 2 .leaf .leaf) .leaf) (.node 220178 1 (.node 220142 1 .leaf .leaf) .leaf)) (.node 220286 1 (.node 220250 1 (.node 220232 1 .leaf .leaf) .leaf) (.node 220304 1 .leaf .leaf))))))))
private def wnaf2W5Tree_R_L_R : RankBst := (.node 222458 2 (.node 222041 12 (.node 221276 1 (.node 220988 4 (.node 220394 2 (.node 220358 3 (.node 220349 1 (.node 220346 2 (.node 220343 3 .leaf .leaf) .leaf) (.node 220355 1 (.node 220352 1 .leaf .leaf) .leaf)) (.node 220367 1 (.node 220364 1 (.node 220361 1 .leaf .leaf) .leaf) (.node 220373 1 (.node 220370 1 .leaf .leaf) .leaf))) (.node 220520 1 (.node 220448 2 (.node 220415 2 (.node 220412 2 .leaf .leaf) .leaf) (.node 220502 1 (.node 220466 1 .leaf .leaf) .leaf)) (.node 220610 1 (.node 220574 1 (.node 220556 1 .leaf .leaf) .leaf) (.node 220628 1 .leaf .leaf)))) (.node 221021 1 (.node 221006 1 (.node 220997 1 (.node 220994 2 (.node 220991 2 .leaf .leaf) .leaf) (.node 221003 1 (.node 221000 1 .leaf .leaf) .leaf)) (.node 221015 1 (.node 221012 1 (.node 221009 3 .leaf .leaf) .leaf) (.node 221018 1 .leaf .leaf))) (.node 221150 1 (.node 221060 3 (.node 221045 2 (.node 221042 2 .leaf .leaf) .leaf) (.node 221114 1 (.node 221096 1 .leaf .leaf) .leaf)) (.node 221222 1 (.node 221204 1 (.node 221168 1 .leaf .leaf) .leaf) (.node 221258 1 .leaf .leaf))))) (.node 221600 1 (.node 221345 1 (.node 221327 1 (.node 221318 2 (.node 221315 3 (.node 221312 4 .leaf .leaf) .leaf) (.node 221324 1 (.node 221321 1 .leaf .leaf) .leaf)) (.node 221336 1 (.node 221333 1 (.node 221330 3 .leaf .leaf) .leaf) (.node 221342 1 (.node 221339 1 .leaf .leaf) .leaf))) (.node 221474 1 (.node 221387 2 (.node 221384 2 (.node 221366 2 .leaf .leaf) .leaf) (.node 221438 1 (.node 221420 2 .leaf .leaf) .leaf)) (.node 221546 1 (.node 221528 1 (.node 221492 1 .leaf .leaf) .leaf) (.node 221582 1 .leaf .leaf)))) (.node 221990 29 (.node 221975 9 (.node 221966 9 (.node 221963 26 (.node 221960 3 .leaf .leaf) .leaf) (.node 221972 7 (.node 221969 14 .leaf .leaf) .leaf)) (.node 221984 7 (.node 221981 2 (.node 221978 5 .leaf .leaf) .leaf) (.node 221987 7 .leaf .leaf))) (.node 222026 7 (.node 222017 26 (.node 222014 3 (.node 221993 29 .leaf .leaf) .leaf) (.node 222023 14 (.node 222020 9 .leaf .leaf) .leaf)) (.node 222035 22 (.node 222032 10 (.node 222029 9 .leaf .leaf) .leaf) (.node 222038 12 .leaf .leaf)))))) (.node 222248 3 (.node 222146 2 (.node 222095 12 (.node 222077 7 (.node 222068 23 (.node 222047 2 (.node 222044 19 .leaf .leaf) .leaf) (.node 222074 5 (.node 222071 9 .leaf .leaf) .leaf)) (.node 222086 10 (.node 222083 2 (.node 222080 2 .leaf .leaf) .leaf) (.node 222092 12 (.node 222089 22 .leaf .leaf) .leaf))) (.node 222131 2 (.node 222122 23 (.node 222101 2 (.node 222098 2 .leaf .leaf) .leaf) (.node 222128 2 (.node 222125 9 .leaf .leaf) .leaf)) (.node 222140 6 (.node 222137 2 (.node 222134 2 .leaf .leaf) .leaf) (.node 222143 12 .leaf .leaf)))) (.node 222197 3 (.node 222182 2 (.node 222155 2 (.node 222152 2 (.node 222149 7 .leaf .leaf) .leaf) (.node 222179 4 (.node 222176 13 .leaf .leaf) .leaf)) (.node 222191 2 (.node 222188 2 (.node 222185 2 .leaf .leaf) .leaf) (.node 222194 3 .leaf .leaf))) (.node 222233 4 (.node 222206 2 (.node 222203 3 (.node 222200 2 .leaf .leaf) .leaf) (.node 222230 4 (.node 222209 2 .leaf .leaf) .leaf)) (.node 222242 2 (.node 222239 2 (.node 222236 2 .leaf .leaf) .leaf) (.node 222245 2 .leaf .leaf))))) (.node 222356 25 (.node 222305 5 (.node 222284 1 (.node 222257 3 (.node 222254 2 (.node 222251 3 .leaf .leaf) .leaf) (.node 222263 2 (.node 222260 2 .leaf .leaf) .leaf)) (.node 222293 24 (.node 222290 4 (.node 222287 4 .leaf .leaf) .leaf) (.node 222299 14 (.node 222296 24 .leaf .leaf) .leaf))) (.node 222341 9 (.node 222314 7 (.node 222311 7 (.node 222308 2 .leaf .leaf) .leaf) (.node 222338 6 (.node 222317 29 .leaf .leaf) .leaf)) (.node 222350 19 (.node 222347 14 (.node 222344 19 .leaf .leaf) .leaf) (.node 222353 5 .leaf .leaf)))) (.node 222407 24 (.node 222392 6 (.node 222365 29 (.node 222362 17 (.node 222359 27 .leaf .leaf) .leaf) (.node 222371 12 (.node 222368 29 .leaf .leaf) .leaf)) (.node 222401 4 (.node 222398 4 (.node 222395 1 .leaf .leaf) .leaf) (.node 222404 24 .leaf .leaf))) (.node 222425 29 (.node 222416 7 (.node 222413 27 (.node 222410 5 .leaf .leaf) .leaf) (.node 222422 29 (.node 222419 7 .leaf .leaf) .leaf)) (.node 222452 14 (.node 222449 16 (.node 222446 28 .leaf .leaf) .leaf) (.node 222455 8 .leaf .leaf))))))) (.node 223382 4 (.node 222989 6 (.node 222563 2 (.node 222512 2 (.node 222476 19 (.node 222467 7 (.node 222464 20 (.node 222461 2 .leaf .leaf) .leaf) (.node 222473 12 (.node 222470 12 .leaf .leaf) .leaf)) (.node 222503 26 (.node 222500 28 (.node 222479 2 .leaf .leaf) .leaf) (.node 222509 14 (.node 222506 14 .leaf .leaf) .leaf))) (.node 222530 19 (.node 222521 7 (.node 222518 5 (.node 222515 2 .leaf .leaf) .leaf) (.node 222527 12 (.node 222524 12 .leaf .leaf) .leaf)) (.node 222557 26 (.node 222554 23 (.node 222533 8 .leaf .leaf) .leaf) (.node 222560 2 .leaf .leaf)))) (.node 222938 9 (.node 222581 10 (.node 222572 15 (.node 222569 2 (.node 222566 2 .leaf .leaf) .leaf) (.node 222578 3 (.node 222575 22 .leaf .leaf) .leaf)) (.node 222932 8 (.node 222587 2 (.node 222584 3 .leaf .leaf) .leaf) (.node 222935 6 .leaf .leaf))) (.node 222956 4 (.node 222947 1 (.node 222944 1 (.node 222941 4 .leaf .leaf) .leaf) (.node 222953 12 (.node 222950 10 .leaf .leaf) .leaf)) (.node 222965 2 (.node 222962 9 (.node 222959 19 .leaf .leaf) .leaf) (.node 222986 13 .leaf .leaf))))) (.node 223268 2 (.node 223151 2 (.node 223061 3 (.node 223040 6 (.node 223007 17 (.node 223004 32 .leaf .leaf) .leaf) (.node 223058 4 (.node 223043 4 .leaf .leaf) .leaf)) (.node 223112 1 (.node 223097 3 (.node 223094 8 .leaf .leaf) .leaf) (.node 223148 4 (.node 223115 3 .leaf .leaf) .leaf))) (.node 223223 2 (.node 223202 6 (.node 223169 2 (.node 223166 1 .leaf .leaf) .leaf) (.node 223220 1 (.node 223205 2 .leaf .leaf) .leaf)) (.node 223262 5 (.node 223259 14 (.node 223256 11 .leaf .leaf) .leaf) (.node 223265 2 .leaf .leaf)))) (.node 223319 2 (.node 223286 3 (.node 223277 10 (.node 223274 15 (.node 223271 2 .leaf .leaf) .leaf) (.node 223283 3 (.node 223280 5 .leaf .leaf) .leaf)) (.node 223313 31 (.node 223310 3 (.node 223289 2 .leaf .leaf) .leaf) (.node 223316 2 .leaf .leaf))) (.node 223337 1 (.node 223328 15 (.node 223325 2 (.node 223322 2 .leaf .leaf) .leaf) (.node 223334 1 (.node 223331 17 .leaf .leaf) .leaf)) (.node 223364 18 (.node 223343 1 (.node 223340 1 .leaf .leaf) .leaf) (.node 223367 11 .leaf .leaf)))))) (.node 224252 17 (.node 223931 19 (.node 223544 1 (.node 223472 1 (.node 223421 7 (.node 223418 8 (.node 223385 6 .leaf .leaf) .leaf) (.node 223439 1 (.node 223436 1 .leaf .leaf) .leaf)) (.node 223493 1 (.node 223490 1 (.node 223475 4 .leaf .leaf) .leaf) (.node 223529 2 (.node 223526 1 .leaf .leaf) .leaf))) (.node 223916 4 (.node 223907 6 (.node 223904 8 (.node 223547 1 .leaf .leaf) .leaf) (.node 223913 4 (.node 223910 9 .leaf .leaf) .leaf)) (.node 223925 12 (.node 223922 10 (.node 223919 24 .leaf .leaf) .leaf) (.node 223928 4 .leaf .leaf)))) (.node 224138 6 (.node 224012 3 (.node 223958 3 (.node 223937 2 (.node 223934 9 .leaf .leaf) .leaf) (.node 223976 5 (.node 223961 26 .leaf .leaf) .leaf)) (.node 224084 10 (.node 224066 23 (.node 224030 10 .leaf .leaf) .leaf) (.node 224120 23 .leaf .leaf))) (.node 224237 2 (.node 224228 11 (.node 224192 3 (.node 224174 13 .leaf .leaf) .leaf) (.node 224234 19 (.node 224231 9 .leaf .leaf) .leaf)) (.node 224246 25 (.node 224243 2 (.node 224240 2 .leaf .leaf) .leaf) (.node 224249 10 .leaf .leaf))))) (.node 224897 3 (.node 224444 8 (.node 224303 17 (.node 224261 2 (.node 224258 3 (.node 224255 29 .leaf .leaf) .leaf) (.node 224300 15 (.node 224282 3 .leaf .leaf) .leaf)) (.node 224390 28 (.node 224354 20 (.node 224336 28 .leaf .leaf) .leaf) (.node 224408 1 .leaf .leaf))) (.node 224882 3 (.node 224516 1 (.node 224498 23 (.node 224462 1 .leaf .leaf) .leaf) (.node 224879 5 (.node 224876 30 .leaf .leaf) .leaf)) (.node 224891 1 (.node 224888 1 (.node 224885 4 .leaf .leaf) .leaf) (.node 224894 32 .leaf .leaf)))) (.node 225056 1 (.node 224933 4 (.node 224906 2 (.node 224903 2 (.node 224900 3 .leaf .leaf) .leaf) (.node 224930 6 (.node 224909 2 .leaf .leaf) .leaf)) (.node 225002 4 (.node 224984 4 (.node 224948 10 .leaf .leaf) .leaf) (.node 225038 4 .leaf .leaf))) (.node 225203 31 (.node 225146 2 (.node 225110 1 (.node 225092 4 .leaf .leaf) .leaf) (.node 225200 33 (.node 225164 1 .leaf .leaf) .leaf)) (.node 225212 1 (.node 225209 1 (.node 225206 3 .leaf .leaf) .leaf) (.node 225215 1 .leaf .leaf))))))))
private def wnaf2W5Tree_R_L : RankBst := (.node 220340 4 wnaf2W5Tree_R_L_L wnaf2W5Tree_R_L_R)
private def wnaf2W5Tree_R_R_L : RankBst := (.node 238538 1 (.node 227156 1 (.node 226187 1 (.node 225866 1 (.node 225380 1 (.node 225254 18 (.node 225227 1 (.node 225224 5 (.node 225221 5 .leaf .leaf) .leaf) (.node 225233 1 (.node 225230 1 .leaf .leaf) .leaf)) (.node 225308 2 (.node 225275 17 (.node 225272 5 .leaf .leaf) .leaf) (.node 225362 1 (.node 225326 1 .leaf .leaf) .leaf))) (.node 225851 21 (.node 225470 1 (.node 225434 1 (.node 225416 1 .leaf .leaf) .leaf) (.node 225848 8 (.node 225488 1 .leaf .leaf) .leaf)) (.node 225860 1 (.node 225857 1 (.node 225854 31 .leaf .leaf) .leaf) (.node 225863 1 .leaf .leaf)))) (.node 226010 1 (.node 225902 18 (.node 225875 1 (.node 225872 1 (.node 225869 12 .leaf .leaf) .leaf) (.node 225881 1 (.node 225878 1 .leaf .leaf) .leaf)) (.node 225956 1 (.node 225920 15 (.node 225905 9 .leaf .leaf) .leaf) (.node 225974 1 .leaf .leaf))) (.node 226172 6 (.node 226082 1 (.node 226064 1 (.node 226028 1 .leaf .leaf) .leaf) (.node 226136 1 (.node 226118 1 .leaf .leaf) .leaf)) (.node 226181 1 (.node 226178 19 (.node 226175 9 .leaf .leaf) .leaf) (.node 226184 1 .leaf .leaf))))) (.node 226835 1 (.node 226334 1 (.node 226205 1 (.node 226196 1 (.node 226193 1 (.node 226190 25 .leaf .leaf) .leaf) (.node 226202 1 (.node 226199 1 .leaf .leaf) .leaf)) (.node 226247 17 (.node 226244 5 (.node 226226 18 .leaf .leaf) .leaf) (.node 226298 1 (.node 226280 8 .leaf .leaf) .leaf))) (.node 226820 13 (.node 226406 1 (.node 226388 1 (.node 226352 1 .leaf .leaf) .leaf) (.node 226460 1 (.node 226442 1 .leaf .leaf) .leaf)) (.node 226829 1 (.node 226826 2 (.node 226823 2 .leaf .leaf) .leaf) (.node 226832 1 .leaf .leaf)))) (.node 226946 1 (.node 226853 1 (.node 226844 1 (.node 226841 12 (.node 226838 1 .leaf .leaf) .leaf) (.node 226850 1 (.node 226847 1 .leaf .leaf) .leaf)) (.node 226892 15 (.node 226877 2 (.node 226874 6 .leaf .leaf) .leaf) (.node 226928 1 .leaf .leaf))) (.node 227108 1 (.node 227036 1 (.node 227000 1 (.node 226982 1 .leaf .leaf) .leaf) (.node 227090 1 (.node 227054 1 .leaf .leaf) .leaf)) (.node 227150 3 (.node 227147 5 (.node 227144 16 .leaf .leaf) .leaf) (.node 227153 1 .leaf .leaf)))))) (.node 234002 11 (.node 233636 1 (.node 227270 1 (.node 227174 1 (.node 227165 1 (.node 227162 3 (.node 227159 1 .leaf .leaf) .leaf) (.node 227171 1 (.node 227168 1 .leaf .leaf) .leaf)) (.node 227216 5 (.node 227198 9 (.node 227177 1 .leaf .leaf) .leaf) (.node 227252 2 (.node 227219 3 .leaf .leaf) .leaf))) (.node 227432 1 (.node 227360 1 (.node 227324 1 (.node 227306 1 .leaf .leaf) .leaf) (.node 227414 1 (.node 227378 1 .leaf .leaf) .leaf)) (.node 233630 9 (.node 233627 6 (.node 233624 30 .leaf .leaf) .leaf) (.node 233633 19 .leaf .leaf)))) (.node 233732 1 (.node 233654 1 (.node 233645 34 (.node 233642 17 (.node 233639 1 .leaf .leaf) .leaf) (.node 233651 1 (.node 233648 1 .leaf .leaf) .leaf)) (.node 233681 16 (.node 233678 1 (.node 233657 1 .leaf .leaf) .leaf) (.node 233696 1 .leaf .leaf))) (.node 233894 1 (.node 233804 1 (.node 233786 1 (.node 233750 1 .leaf .leaf) .leaf) (.node 233858 1 (.node 233840 1 .leaf .leaf) .leaf)) (.node 233966 15 (.node 233948 11 (.node 233912 1 .leaf .leaf) .leaf) (.node 233969 1 .leaf .leaf))))) (.node 235910 3 (.node 234614 17 (.node 234164 1 (.node 234074 1 (.node 234056 18 (.node 234020 6 .leaf .leaf) .leaf) (.node 234128 1 (.node 234110 1 .leaf .leaf) .leaf)) (.node 234236 1 (.node 234218 1 (.node 234182 1 .leaf .leaf) .leaf) (.node 234599 2 (.node 234596 30 .leaf .leaf) .leaf))) (.node 235568 4 (.node 234938 6 (.node 234920 33 (.node 234650 2 .leaf .leaf) .leaf) (.node 234992 8 (.node 234941 5 .leaf .leaf) .leaf)) (.node 235622 1 (.node 235586 1 (.node 235571 4 .leaf .leaf) .leaf) (.node 235892 4 .leaf .leaf)))) (.node 237512 1 (.node 236594 1 (.node 236540 1 (.node 235964 3 (.node 235913 1 .leaf .leaf) .leaf) (.node 236558 1 (.node 236543 1 .leaf .leaf) .leaf)) (.node 236885 1 (.node 236882 1 (.node 236864 1 .leaf .leaf) .leaf) (.node 236936 1 .leaf .leaf))) (.node 237857 1 (.node 237566 1 (.node 237530 1 (.node 237515 1 .leaf .leaf) .leaf) (.node 237854 1 (.node 237836 1 .leaf .leaf) .leaf)) (.node 238487 1 (.node 238484 1 (.node 237908 1 .leaf .leaf) .leaf) (.node 238502 1 .leaf .leaf))))))) (.node 240752 2 (.node 239804 5 (.node 239582 1 (.node 239477 3 (.node 239459 9 (.node 238829 1 (.node 238826 1 (.node 238808 1 .leaf .leaf) .leaf) (.node 239456 13 (.node 238880 1 .leaf .leaf) .leaf)) (.node 239468 1 (.node 239465 1 (.node 239462 3 .leaf .leaf) .leaf) (.node 239474 32 (.node 239471 1 .leaf .leaf) .leaf))) (.node 239513 2 (.node 239486 2 (.node 239483 2 (.node 239480 2 .leaf .leaf) .leaf) (.node 239510 7 (.node 239489 2 .leaf .leaf) .leaf)) (.node 239564 1 (.node 239531 3 (.node 239528 4 .leaf .leaf) .leaf) (.node 239567 3 .leaf .leaf)))) (.node 239729 2 (.node 239672 1 (.node 239621 2 (.node 239618 1 (.node 239585 3 .leaf .leaf) .leaf) (.node 239639 1 (.node 239636 1 .leaf .leaf) .leaf)) (.node 239693 1 (.node 239690 1 (.node 239675 2 .leaf .leaf) .leaf) (.node 239726 1 .leaf .leaf))) (.node 239789 2 (.node 239780 4 (.node 239747 1 (.node 239744 1 .leaf .leaf) .leaf) (.node 239786 3 (.node 239783 9 .leaf .leaf) .leaf)) (.node 239798 15 (.node 239795 2 (.node 239792 2 .leaf .leaf) .leaf) (.node 239801 5 .leaf .leaf))))) (.node 239963 1 (.node 239858 1 (.node 239840 2 (.node 239813 2 (.node 239810 3 (.node 239807 3 .leaf .leaf) .leaf) (.node 239837 4 (.node 239834 2 .leaf .leaf) .leaf)) (.node 239849 2 (.node 239846 2 (.node 239843 2 .leaf .leaf) .leaf) (.node 239855 3 (.node 239852 3 .leaf .leaf) .leaf))) (.node 239906 3 (.node 239867 1 (.node 239864 1 (.node 239861 1 .leaf .leaf) .leaf) (.node 239891 4 (.node 239888 2 .leaf .leaf) .leaf)) (.node 239945 3 (.node 239942 3 (.node 239909 2 .leaf .leaf) .leaf) (.node 239960 1 .leaf .leaf)))) (.node 240446 1 (.node 240053 2 (.node 240014 1 (.node 239999 2 (.node 239996 1 .leaf .leaf) .leaf) (.node 240050 1 (.node 240017 1 .leaf .leaf) .leaf)) (.node 240428 2 (.node 240071 1 (.node 240068 1 .leaf .leaf) .leaf) (.node 240431 2 .leaf .leaf))) (.node 240608 1 (.node 240536 1 (.node 240500 15 (.node 240482 8 .leaf .leaf) .leaf) (.node 240590 1 (.node 240554 1 .leaf .leaf) .leaf)) (.node 240698 1 (.node 240662 1 (.node 240644 1 .leaf .leaf) .leaf) (.node 240716 1 .leaf .leaf)))))) (.node 243689 1 (.node 241400 2 (.node 240806 2 (.node 240770 10 (.node 240761 1 (.node 240758 1 (.node 240755 2 .leaf .leaf) .leaf) (.node 240767 1 (.node 240764 1 .leaf .leaf) .leaf)) (.node 240779 1 (.node 240776 1 (.node 240773 1 .leaf .leaf) .leaf) (.node 240785 1 (.node 240782 1 .leaf .leaf) .leaf))) (.node 240932 1 (.node 240860 1 (.node 240827 1 (.node 240824 1 .leaf .leaf) .leaf) (.node 240914 1 (.node 240878 1 .leaf .leaf) .leaf)) (.node 241022 1 (.node 240986 1 (.node 240968 1 .leaf .leaf) .leaf) (.node 241040 1 .leaf .leaf)))) (.node 242426 1 (.node 241745 1 (.node 241454 3 (.node 241418 1 (.node 241403 2 .leaf .leaf) .leaf) (.node 241742 3 (.node 241724 4 .leaf .leaf) .leaf)) (.node 242375 1 (.node 242372 1 (.node 241796 1 .leaf .leaf) .leaf) (.node 242390 1 .leaf .leaf))) (.node 243347 1 (.node 242717 1 (.node 242714 1 (.node 242696 1 .leaf .leaf) .leaf) (.node 243344 1 (.node 242768 1 .leaf .leaf) .leaf)) (.node 243668 1 (.node 243398 1 (.node 243362 1 .leaf .leaf) .leaf) (.node 243686 1 .leaf .leaf))))) (.node 251174 8 (.node 251123 6 (.node 244640 1 (.node 244319 1 (.node 244316 1 (.node 243740 1 .leaf .leaf) .leaf) (.node 244370 1 (.node 244334 1 .leaf .leaf) .leaf)) (.node 244712 1 (.node 244661 1 (.node 244658 1 .leaf .leaf) .leaf) (.node 251120 30 .leaf .leaf))) (.node 251141 34 (.node 251132 2 (.node 251129 19 (.node 251126 9 .leaf .leaf) .leaf) (.node 251138 17 (.node 251135 2 .leaf .leaf) .leaf)) (.node 251150 2 (.node 251147 3 (.node 251144 19 .leaf .leaf) .leaf) (.node 251153 2 .leaf .leaf)))) (.node 251444 11 (.node 251300 1 (.node 251228 13 (.node 251192 10 (.node 251177 16 .leaf .leaf) .leaf) (.node 251282 1 (.node 251246 10 .leaf .leaf) .leaf)) (.node 251390 1 (.node 251354 1 (.node 251336 1 .leaf .leaf) .leaf) (.node 251408 1 .leaf .leaf))) (.node 251570 3 (.node 251498 11 (.node 251465 7 (.node 251462 15 .leaf .leaf) .leaf) (.node 251552 18 (.node 251516 6 .leaf .leaf) .leaf)) (.node 251660 2 (.node 251624 1 (.node 251606 7 .leaf .leaf) .leaf) (.node 251678 1 .leaf .leaf))))))))
private def wnaf2W5Tree_R_R_R : RankBst := (.node 286274 1 (.node 268994 2 (.node 257438 8 (.node 257132 1 (.node 255350 3 (.node 252434 25 (.node 252095 21 (.node 252092 8 (.node 251732 1 .leaf .leaf) .leaf) (.node 252146 18 (.node 252110 2 .leaf .leaf) .leaf)) (.node 254036 13 (.node 253406 8 (.node 253064 8 .leaf .leaf) .leaf) (.node 255008 13 (.node 254378 8 .leaf .leaf) .leaf))) (.node 257006 13 (.node 256952 13 (.node 256322 3 (.node 255980 8 .leaf .leaf) .leaf) (.node 256970 32 (.node 256955 9 .leaf .leaf) .leaf)) (.node 257078 1 (.node 257060 1 (.node 257024 32 .leaf .leaf) .leaf) (.node 257114 1 .leaf .leaf)))) (.node 257294 15 (.node 257279 14 (.node 257222 1 (.node 257186 1 (.node 257168 1 .leaf .leaf) .leaf) (.node 257276 7 (.node 257240 1 .leaf .leaf) .leaf)) (.node 257288 2 (.node 257285 2 (.node 257282 3 .leaf .leaf) .leaf) (.node 257291 2 .leaf .leaf))) (.node 257330 2 (.node 257303 3 (.node 257300 5 (.node 257297 5 .leaf .leaf) .leaf) (.node 257309 2 (.node 257306 3 .leaf .leaf) .leaf)) (.node 257384 2 (.node 257351 3 (.node 257348 8 .leaf .leaf) .leaf) (.node 257402 3 .leaf .leaf))))) (.node 268628 1 (.node 259238 20 (.node 257924 5 (.node 257510 1 (.node 257492 1 (.node 257456 1 .leaf .leaf) .leaf) (.node 257564 1 (.node 257546 1 .leaf .leaf) .leaf)) (.node 258269 8 (.node 258266 10 (.node 258248 11 .leaf .leaf) .leaf) (.node 258896 30 (.node 258320 10 .leaf .leaf) .leaf))) (.node 262154 1 (.node 260840 1 (.node 260210 1 (.node 259868 1 .leaf .leaf) .leaf) (.node 261812 1 (.node 261182 1 .leaf .leaf) .leaf)) (.node 268622 2 (.node 268619 2 (.node 268616 13 .leaf .leaf) .leaf) (.node 268625 2 .leaf .leaf)))) (.node 268724 1 (.node 268646 1 (.node 268637 2 (.node 268634 8 (.node 268631 1 .leaf .leaf) .leaf) (.node 268643 1 (.node 268640 1 .leaf .leaf) .leaf)) (.node 268673 2 (.node 268670 1 (.node 268649 1 .leaf .leaf) .leaf) (.node 268688 1 .leaf .leaf))) (.node 268886 1 (.node 268796 1 (.node 268778 1 (.node 268742 1 .leaf .leaf) .leaf) (.node 268850 1 (.node 268832 1 .leaf .leaf) .leaf)) (.node 268958 3 (.node 268940 2 (.node 268904 1 .leaf .leaf) .leaf) (.node 268961 1 .leaf .leaf)))))) (.node 274799 1 (.node 274448 1 (.node 269606 5 (.node 269156 1 (.node 269066 1 (.node 269048 2 (.node 269012 2 .leaf .leaf) .leaf) (.node 269120 1 (.node 269102 1 .leaf .leaf) .leaf)) (.node 269228 1 (.node 269210 1 (.node 269174 1 .leaf .leaf) .leaf) (.node 269591 2 (.node 269588 4 .leaf .leaf) .leaf))) (.node 271874 1 (.node 270560 3 (.node 269930 3 (.node 269642 2 .leaf .leaf) .leaf) (.node 271532 1 (.node 270902 2 .leaf .leaf) .leaf)) (.node 273476 1 (.node 272846 1 (.node 272504 1 .leaf .leaf) .leaf) (.node 273818 1 .leaf .leaf)))) (.node 274718 1 (.node 274574 1 (.node 274502 1 (.node 274466 1 (.node 274451 9 .leaf .leaf) .leaf) (.node 274556 1 (.node 274520 1 .leaf .leaf) .leaf)) (.node 274664 1 (.node 274628 1 (.node 274610 1 .leaf .leaf) .leaf) (.node 274682 1 .leaf .leaf))) (.node 274784 1 (.node 274775 2 (.node 274772 2 (.node 274736 1 .leaf .leaf) .leaf) (.node 274781 1 (.node 274778 2 .leaf .leaf) .leaf)) (.node 274793 3 (.node 274790 6 (.node 274787 1 .leaf .leaf) .leaf) (.node 274796 2 .leaf .leaf))))) (.node 277706 1 (.node 275006 1 (.node 274880 2 (.node 274826 2 (.node 274805 1 (.node 274802 1 .leaf .leaf) .leaf) (.node 274847 1 (.node 274844 1 .leaf .leaf) .leaf)) (.node 274952 1 (.node 274934 1 (.node 274898 1 .leaf .leaf) .leaf) (.node 274988 1 .leaf .leaf))) (.node 275765 1 (.node 275420 2 (.node 275060 1 (.node 275042 1 .leaf .leaf) .leaf) (.node 275762 2 (.node 275744 2 .leaf .leaf) .leaf)) (.node 276734 1 (.node 276392 1 (.node 275816 1 .leaf .leaf) .leaf) (.node 277364 1 .leaf .leaf)))) (.node 286130 1 (.node 286115 2 (.node 279308 1 (.node 278678 1 (.node 278336 1 .leaf .leaf) .leaf) (.node 286112 30 (.node 279650 1 .leaf .leaf) .leaf)) (.node 286124 1 (.node 286121 1 (.node 286118 2 .leaf .leaf) .leaf) (.node 286127 1 .leaf .leaf))) (.node 286166 1 (.node 286139 1 (.node 286136 1 (.node 286133 1 .leaf .leaf) .leaf) (.node 286145 1 (.node 286142 1 .leaf .leaf) .leaf)) (.node 286220 1 (.node 286184 1 (.node 286169 1 .leaf .leaf) .leaf) (.node 286238 1 .leaf .leaf))))))) (.node 303635 1 (.node 292268 11 (.node 287426 3 (.node 286562 1 (.node 286436 1 (.node 286346 1 (.node 286328 1 (.node 286292 1 .leaf .leaf) .leaf) (.node 286400 1 (.node 286382 1 .leaf .leaf) .leaf)) (.node 286490 9 (.node 286457 1 (.node 286454 1 .leaf .leaf) .leaf) (.node 286544 1 (.node 286508 1 .leaf .leaf) .leaf))) (.node 286724 1 (.node 286652 1 (.node 286616 1 (.node 286598 1 .leaf .leaf) .leaf) (.node 286706 1 (.node 286670 1 .leaf .leaf) .leaf)) (.node 287102 1 (.node 287087 2 (.node 287084 4 .leaf .leaf) .leaf) (.node 287138 1 .leaf .leaf)))) (.node 291962 1 (.node 290342 1 (.node 289028 1 (.node 288398 1 (.node 288056 1 .leaf .leaf) .leaf) (.node 290000 1 (.node 289370 1 .leaf .leaf) .leaf)) (.node 291944 1 (.node 291314 1 (.node 290972 1 .leaf .leaf) .leaf) (.node 291947 1 .leaf .leaf))) (.node 292124 1 (.node 292052 1 (.node 292016 1 (.node 291998 1 .leaf .leaf) .leaf) (.node 292106 1 (.node 292070 1 .leaf .leaf) .leaf)) (.node 292214 1 (.node 292178 1 (.node 292160 1 .leaf .leaf) .leaf) (.node 292232 1 .leaf .leaf))))) (.node 292916 20 (.node 292322 1 (.node 292286 25 (.node 292277 1 (.node 292274 1 (.node 292271 14 .leaf .leaf) .leaf) (.node 292283 1 (.node 292280 1 .leaf .leaf) .leaf)) (.node 292295 1 (.node 292292 1 (.node 292289 1 .leaf .leaf) .leaf) (.node 292301 1 (.node 292298 1 .leaf .leaf) .leaf))) (.node 292448 1 (.node 292376 1 (.node 292343 1 (.node 292340 1 .leaf .leaf) .leaf) (.node 292430 1 (.node 292394 1 .leaf .leaf) .leaf)) (.node 292538 1 (.node 292502 1 (.node 292484 1 .leaf .leaf) .leaf) (.node 292556 1 .leaf .leaf)))) (.node 296804 1 (.node 294230 1 (.node 293261 1 (.node 293258 25 (.node 293240 11 .leaf .leaf) .leaf) (.node 293888 1 (.node 293312 1 .leaf .leaf) .leaf)) (.node 295832 1 (.node 295202 1 (.node 294860 1 .leaf .leaf) .leaf) (.node 296174 1 .leaf .leaf))) (.node 303620 1 (.node 303611 2 (.node 303608 9 (.node 297146 1 .leaf .leaf) .leaf) (.node 303617 1 (.node 303614 2 .leaf .leaf) .leaf)) (.node 303629 1 (.node 303626 1 (.node 303623 1 .leaf .leaf) .leaf) (.node 303632 1 .leaf .leaf)))))) (.node 309548 1 (.node 304148 1 (.node 303878 1 (.node 303716 1 (.node 303662 1 (.node 303641 1 (.node 303638 1 .leaf .leaf) .leaf) (.node 303680 1 (.node 303665 1 .leaf .leaf) .leaf)) (.node 303788 1 (.node 303770 1 (.node 303734 1 .leaf .leaf) .leaf) (.node 303842 1 (.node 303824 1 .leaf .leaf) .leaf))) (.node 304004 1 (.node 303950 1 (.node 303932 1 (.node 303896 1 .leaf .leaf) .leaf) (.node 303986 2 (.node 303953 1 .leaf .leaf) .leaf)) (.node 304094 1 (.node 304058 1 (.node 304040 1 .leaf .leaf) .leaf) (.node 304112 1 .leaf .leaf)))) (.node 306524 1 (.node 304598 1 (.node 304220 1 (.node 304202 1 (.node 304166 1 .leaf .leaf) .leaf) (.node 304583 2 (.node 304580 2 .leaf .leaf) .leaf)) (.node 305552 1 (.node 304922 2 (.node 304634 1 .leaf .leaf) .leaf) (.node 305894 1 .leaf .leaf))) (.node 309440 1 (.node 307838 1 (.node 307496 1 (.node 306866 1 .leaf .leaf) .leaf) (.node 308810 1 (.node 308468 1 .leaf .leaf) .leaf)) (.node 309494 1 (.node 309458 1 (.node 309443 1 .leaf .leaf) .leaf) (.node 309512 1 .leaf .leaf))))) (.node 309839 1 (.node 309773 1 (.node 309710 1 (.node 309620 1 (.node 309602 1 (.node 309566 1 .leaf .leaf) .leaf) (.node 309674 1 (.node 309656 1 .leaf .leaf) .leaf)) (.node 309767 2 (.node 309764 2 (.node 309728 1 .leaf .leaf) .leaf) (.node 309770 1 .leaf .leaf))) (.node 309791 1 (.node 309782 3 (.node 309779 1 (.node 309776 1 .leaf .leaf) .leaf) (.node 309788 1 (.node 309785 1 .leaf .leaf) .leaf)) (.node 309818 1 (.node 309797 1 (.node 309794 1 .leaf .leaf) .leaf) (.node 309836 1 .leaf .leaf)))) (.node 310754 2 (.node 309998 1 (.node 309926 1 (.node 309890 1 (.node 309872 1 .leaf .leaf) .leaf) (.node 309980 1 (.node 309944 1 .leaf .leaf) .leaf)) (.node 310412 2 (.node 310052 1 (.node 310034 1 .leaf .leaf) .leaf) (.node 310736 2 .leaf .leaf))) (.node 312698 1 (.node 311384 1 (.node 310808 1 (.node 310757 1 .leaf .leaf) .leaf) (.node 312356 1 (.node 311726 1 .leaf .leaf) .leaf)) (.node 314300 1 (.node 313670 1 (.node 313328 1 .leaf .leaf) .leaf) (.node 314642 1 .leaf .leaf))))))))
private def wnaf2W5Tree_R_R : RankBst := (.node 251714 2 wnaf2W5Tree_R_R_L wnaf2W5Tree_R_R_R)
private def wnaf2W5Tree_R : RankBst := (.node 225218 20 wnaf2W5Tree_R_L wnaf2W5Tree_R_R)
private def wnaf2W5Tree : RankBst := (.node 187316 1 wnaf2W5Tree_L wnaf2W5Tree_R)
private def wnaf2W5UpReg : WUpBst := (.node 6356 ⟨1, [(2, 1), (5, 2), (2, 2)], 9, 4, 4, 11, 2, [(4, 1), (3, 1), (4, 2)]⟩ (.node 674 ⟨2, [(2, 1), (4, 2)], 6, 3, 4, 8, 1, [(3, 1), (3, 1), (2, 2)]⟩ (.node 361 ⟨1, [(2, 2), (2, 1)], 4, 3, 3, 5, 2, [(3, 1), (2, 1)]⟩ (.node 43 ⟨2, [(4, 1)], 4, 2, 4, 6, 1, [(2, 2), (2, 2), (2, 1)]⟩ (.node 28 ⟨1, [(5, 1)], 5, 2, 4, 7, 2, [(2, 1), (3, 2), (2, 1)]⟩ (.node 22 ⟨1, [(3, 1)], 3, 2, 3, 5, 2, [(2, 2), (3, 1)]⟩ (.node 19 ⟨1, [(2, 1)], 2, 2, 2, 4, 2, [(4, 1)]⟩ (.node 2 ⟨2, [], 0, 1, 2, 2, 1, [(2, 2)]⟩ (.node 1 ⟨1, [], 0, 1, 2, 2, 2, [(2, 1)]⟩ .leaf .leaf) .leaf) (.node 20 ⟨1, [(2, 2)], 2, 2, 2, 3, 2, [(3, 2)]⟩ .leaf .leaf)) (.node 25 ⟨1, [(4, 1)], 4, 2, 4, 6, 2, [(2, 1), (2, 2), (2, 1)]⟩ (.node 23 ⟨1, [(3, 2)], 3, 2, 3, 4, 2, [(2, 2), (2, 2)]⟩ .leaf .leaf) (.node 26 ⟨1, [(4, 2)], 4, 2, 4, 6, 2, [(2, 1), (2, 1), (2, 2)]⟩ .leaf .leaf))) (.node 37 ⟨2, [(2, 1)], 2, 2, 2, 3, 1, [(3, 1)]⟩ (.node 31 ⟨1, [(6, 1)], 6, 2, 4, 8, 2, [(2, 1), (4, 2), (2, 1)]⟩ (.node 29 ⟨1, [(5, 2)], 5, 2, 4, 7, 2, [(2, 1), (3, 1), (2, 2)]⟩ .leaf .leaf) (.node 32 ⟨1, [(6, 2)], 6, 2, 4, 8, 2, [(2, 1), (4, 1), (2, 2)]⟩ .leaf .leaf)) (.node 40 ⟨2, [(3, 1)], 3, 2, 3, 4, 1, [(2, 1), (2, 1)]⟩ (.node 38 ⟨2, [(2, 2)], 2, 2, 2, 4, 1, [(4, 2)]⟩ .leaf .leaf) (.node 41 ⟨2, [(3, 2)], 3, 2, 3, 5, 1, [(2, 1), (3, 2)]⟩ .leaf .leaf)))) (.node 346 ⟨1, [(2, 1), (3, 1)], 5, 3, 3, 7, 2, [(4, 2), (3, 1)]⟩ (.node 49 ⟨2, [(6, 1)], 6, 2, 4, 8, 1, [(2, 2), (4, 2), (2, 1)]⟩ (.node 46 ⟨2, [(5, 1)], 5, 2, 4, 7, 1, [(2, 2), (3, 2), (2, 1)]⟩ (.node 44 ⟨2, [(4, 2)], 4, 2, 4, 6, 1, [(2, 2), (2, 1), (2, 2)]⟩ .leaf .leaf) (.node 47 ⟨2, [(5, 2)], 5, 2, 4, 7, 1, [(2, 2), (3, 1), (2, 2)]⟩ .leaf .leaf)) (.node 343 ⟨1, [(2, 1), (2, 1)], 4, 3, 2, 6, 2, [(6, 1)]⟩ (.node 50 ⟨2, [(6, 2)], 6, 2, 4, 8, 1, [(2, 2), (4, 1), (2, 2)]⟩ .leaf .leaf) (.node 344 ⟨1, [(2, 1), (2, 2)], 4, 3, 2, 5, 2, [(5, 2)]⟩ .leaf .leaf))) (.node 352 ⟨1, [(2, 1), (5, 1)], 7, 3, 4, 9, 2, [(4, 1), (3, 2), (2, 1)]⟩ (.node 349 ⟨1, [(2, 1), (4, 1)], 6, 3, 4, 8, 2, [(4, 1), (2, 2), (2, 1)]⟩ (.node 347 ⟨1, [(2, 1), (3, 2)], 5, 3, 3, 6, 2, [(4, 2), (2, 2)]⟩ .leaf .leaf) (.node 350 ⟨1, [(2, 1), (4, 2)], 6, 3, 4, 8, 2, [(4, 1), (2, 1), (2, 2)]⟩ .leaf .leaf)) (.node 355 ⟨1, [(2, 1), (6, 1)], 8, 3, 4, 10, 2, [(4, 1), (4, 2), (2, 1)]⟩ (.node 353 ⟨1, [(2, 1), (5, 2)], 7, 3, 4, 9, 2, [(4, 1), (3, 1), (2, 2)]⟩ .leaf .leaf) (.node 356 ⟨1, [(2, 1), (6, 2)], 8, 3, 4, 10, 2, [(4, 1), (4, 1), (2, 2)]⟩ .leaf .leaf))))) (.node 452 ⟨1, [(4, 1), (2, 2)], 6, 3, 4, 7, 2, [(2, 1), (2, 2), (3, 2)]⟩ (.node 374 ⟨1, [(2, 2), (6, 2)], 8, 3, 4, 10, 2, [(3, 2), (5, 1), (2, 2)]⟩ (.node 368 ⟨1, [(2, 2), (4, 2)], 6, 3, 4, 8, 2, [(3, 2), (3, 1), (2, 2)]⟩ (.node 365 ⟨1, [(2, 2), (3, 2)], 5, 3, 4, 7, 2, [(3, 2), (2, 1), (2, 2)]⟩ (.node 364 ⟨1, [(2, 2), (3, 1)], 5, 3, 4, 7, 2, [(3, 2), (2, 2), (2, 1)]⟩ (.node 362 ⟨1, [(2, 2), (2, 2)], 4, 3, 3, 6, 2, [(3, 1), (3, 2)]⟩ .leaf .leaf) .leaf) (.node 367 ⟨1, [(2, 2), (4, 1)], 6, 3, 4, 8, 2, [(3, 2), (3, 2), (2, 1)]⟩ .leaf .leaf)) (.node 371 ⟨1, [(2, 2), (5, 2)], 7, 3, 4, 9, 2, [(3, 2), (4, 1), (2, 2)]⟩ (.node 370 ⟨1, [(2, 2), (5, 1)], 7, 3, 4, 9, 2, [(3, 2), (4, 2), (2, 1)]⟩ .leaf .leaf) (.node 373 ⟨1, [(2, 2), (6, 1)], 8, 3, 4, 10, 2, [(3, 2), (5, 2), (2, 1)]⟩ .leaf .leaf))) (.node 401 ⟨1, [(3, 1), (3, 2)], 6, 3, 4, 7, 2, [(2, 2), (3, 2), (2, 2)]⟩ (.node 398 ⟨1, [(3, 1), (2, 2)], 5, 3, 3, 6, 2, [(2, 2), (4, 2)]⟩ (.node 397 ⟨1, [(3, 1), (2, 1)], 5, 3, 3, 7, 2, [(2, 2), (5, 1)]⟩ .leaf .leaf) (.node 400 ⟨1, [(3, 1), (3, 1)], 6, 3, 4, 8, 2, [(2, 2), (3, 2), (3, 1)]⟩ .leaf .leaf)) (.node 416 ⟨1, [(3, 2), (2, 2)], 5, 3, 4, 7, 2, [(2, 2), (2, 1), (3, 2)]⟩ (.node 415 ⟨1, [(3, 2), (2, 1)], 5, 3, 4, 6, 2, [(2, 2), (2, 1), (2, 1)]⟩ .leaf .leaf) (.node 451 ⟨1, [(4, 1), (2, 1)], 6, 3, 4, 8, 2, [(2, 1), (2, 2), (4, 1)]⟩ .leaf .leaf)))) (.node 560 ⟨1, [(6, 1), (2, 2)], 8, 3, 4, 9, 2, [(2, 1), (4, 2), (3, 2)]⟩ (.node 506 ⟨1, [(5, 1), (2, 2)], 7, 3, 4, 8, 2, [(2, 1), (3, 2), (3, 2)]⟩ (.node 470 ⟨1, [(4, 2), (2, 2)], 6, 3, 4, 8, 2, [(2, 1), (2, 1), (4, 2)]⟩ (.node 469 ⟨1, [(4, 2), (2, 1)], 6, 3, 4, 7, 2, [(2, 1), (2, 1), (3, 1)]⟩ .leaf .leaf) (.node 505 ⟨1, [(5, 1), (2, 1)], 7, 3, 4, 9, 2, [(2, 1), (3, 2), (4, 1)]⟩ .leaf .leaf)) (.node 524 ⟨1, [(5, 2), (2, 2)], 7, 3, 4, 9, 2, [(2, 1), (3, 1), (4, 2)]⟩ (.node 523 ⟨1, [(5, 2), (2, 1)], 7, 3, 4, 8, 2, [(2, 1), (3, 1), (3, 1)]⟩ .leaf .leaf) (.node 559 ⟨1, [(6, 1), (2, 1)], 8, 3, 4, 10, 2, [(2, 1), (4, 2), (4, 1)]⟩ .leaf .leaf))) (.node 668 ⟨2, [(2, 1), (2, 2)], 4, 3, 3, 5, 1, [(3, 2), (2, 2)]⟩ (.node 578 ⟨1, [(6, 2), (2, 2)], 8, 3, 4, 10, 2, [(2, 1), (4, 1), (4, 2)]⟩ (.node 577 ⟨1, [(6, 2), (2, 1)], 8, 3, 4, 9, 2, [(2, 1), (4, 1), (3, 1)]⟩ .leaf .leaf) (.node 667 ⟨2, [(2, 1), (2, 1)], 4, 3, 3, 6, 1, [(3, 2), (3, 1)]⟩ .leaf .leaf)) (.node 671 ⟨2, [(2, 1), (3, 2)], 5, 3, 4, 7, 1, [(3, 1), (2, 1), (2, 2)]⟩ (.node 670 ⟨2, [(2, 1), (3, 1)], 5, 3, 4, 7, 1, [(3, 1), (2, 2), (2, 1)]⟩ .leaf .leaf) (.node 673 ⟨2, [(2, 1), (4, 1)], 6, 3, 4, 8, 1, [(3, 1), (3, 2), (2, 1)]⟩ .leaf .leaf)))))) (.node 6175 ⟨1, [(2, 1), (2, 1), (2, 1)], 6, 4, 2, 8, 2, [(7, 1)]⟩ (.node 739 ⟨2, [(3, 2), (2, 1)], 5, 3, 3, 6, 1, [(2, 1), (4, 1)]⟩ (.node 691 ⟨2, [(2, 2), (4, 1)], 6, 3, 4, 8, 1, [(4, 2), (2, 2), (2, 1)]⟩ (.node 685 ⟨2, [(2, 2), (2, 1)], 4, 3, 2, 5, 1, [(5, 1)]⟩ (.node 679 ⟨2, [(2, 1), (6, 1)], 8, 3, 4, 10, 1, [(3, 1), (5, 2), (2, 1)]⟩ (.node 677 ⟨2, [(2, 1), (5, 2)], 7, 3, 4, 9, 1, [(3, 1), (4, 1), (2, 2)]⟩ (.node 676 ⟨2, [(2, 1), (5, 1)], 7, 3, 4, 9, 1, [(3, 1), (4, 2), (2, 1)]⟩ .leaf .leaf) .leaf) (.node 680 ⟨2, [(2, 1), (6, 2)], 8, 3, 4, 10, 1, [(3, 1), (5, 1), (2, 2)]⟩ .leaf .leaf)) (.node 688 ⟨2, [(2, 2), (3, 1)], 5, 3, 3, 6, 1, [(4, 1), (2, 1)]⟩ (.node 686 ⟨2, [(2, 2), (2, 2)], 4, 3, 2, 6, 1, [(6, 2)]⟩ .leaf .leaf) (.node 689 ⟨2, [(2, 2), (3, 2)], 5, 3, 3, 7, 1, [(4, 1), (3, 2)]⟩ .leaf .leaf))) (.node 697 ⟨2, [(2, 2), (6, 1)], 8, 3, 4, 10, 1, [(4, 2), (4, 2), (2, 1)]⟩ (.node 694 ⟨2, [(2, 2), (5, 1)], 7, 3, 4, 9, 1, [(4, 2), (3, 2), (2, 1)]⟩ (.node 692 ⟨2, [(2, 2), (4, 2)], 6, 3, 4, 8, 1, [(4, 2), (2, 1), (2, 2)]⟩ .leaf .leaf) (.node 695 ⟨2, [(2, 2), (5, 2)], 7, 3, 4, 9, 1, [(4, 2), (3, 1), (2, 2)]⟩ .leaf .leaf)) (.node 721 ⟨2, [(3, 1), (2, 1)], 5, 3, 4, 7, 1, [(2, 1), (2, 2), (3, 1)]⟩ (.node 698 ⟨2, [(2, 2), (6, 2)], 8, 3, 4, 10, 1, [(4, 2), (4, 1), (2, 2)]⟩ .leaf .leaf) (.node 722 ⟨2, [(3, 1), (2, 2)], 5, 3, 4, 6, 1, [(2, 1), (2, 2), (2, 2)]⟩ .leaf .leaf)))) (.node 829 ⟨2, [(5, 1), (2, 1)], 7, 3, 4, 9, 1, [(2, 2), (3, 2), (4, 1)]⟩ (.node 775 ⟨2, [(4, 1), (2, 1)], 6, 3, 4, 8, 1, [(2, 2), (2, 2), (4, 1)]⟩ (.node 742 ⟨2, [(3, 2), (3, 1)], 6, 3, 4, 7, 1, [(2, 1), (3, 1), (2, 1)]⟩ (.node 740 ⟨2, [(3, 2), (2, 2)], 5, 3, 3, 7, 1, [(2, 1), (5, 2)]⟩ .leaf .leaf) (.node 743 ⟨2, [(3, 2), (3, 2)], 6, 3, 4, 8, 1, [(2, 1), (3, 1), (3, 2)]⟩ .leaf .leaf)) (.node 793 ⟨2, [(4, 2), (2, 1)], 6, 3, 4, 7, 1, [(2, 2), (2, 1), (3, 1)]⟩ (.node 776 ⟨2, [(4, 1), (2, 2)], 6, 3, 4, 7, 1, [(2, 2), (2, 2), (3, 2)]⟩ .leaf .leaf) (.node 794 ⟨2, [(4, 2), (2, 2)], 6, 3, 4, 8, 1, [(2, 2), (2, 1), (4, 2)]⟩ .leaf .leaf))) (.node 883 ⟨2, [(6, 1), (2, 1)], 8, 3, 4, 10, 1, [(2, 2), (4, 2), (4, 1)]⟩ (.node 847 ⟨2, [(5, 2), (2, 1)], 7, 3, 4, 8, 1, [(2, 2), (3, 1), (3, 1)]⟩ (.node 830 ⟨2, [(5, 1), (2, 2)], 7, 3, 4, 8, 1, [(2, 2), (3, 2), (3, 2)]⟩ .leaf .leaf) (.node 848 ⟨2, [(5, 2), (2, 2)], 7, 3, 4, 9, 1, [(2, 2), (3, 1), (4, 2)]⟩ .leaf .leaf)) (.node 901 ⟨2, [(6, 2), (2, 1)], 8, 3, 4, 9, 1, [(2, 2), (4, 1), (3, 1)]⟩ (.node 884 ⟨2, [(6, 1), (2, 2)], 8, 3, 4, 9, 1, [(2, 2), (4, 2), (3, 2)]⟩ .leaf .leaf) (.node 902 ⟨2, [(6, 2), (2, 2)], 8, 3, 4, 10, 1, [(2, 2), (4, 1), (4, 2)]⟩ .leaf .leaf))))) (.node 6203 ⟨1, [(2, 1), (2, 2), (5, 2)], 9, 4, 4, 11, 2, [(5, 2), (4, 1), (2, 2)]⟩ (.node 6188 ⟨1, [(2, 1), (2, 1), (6, 2)], 10, 4, 4, 12, 2, [(6, 1), (4, 1), (2, 2)]⟩ (.node 6182 ⟨1, [(2, 1), (2, 1), (4, 2)], 8, 4, 4, 10, 2, [(6, 1), (2, 1), (2, 2)]⟩ (.node 6179 ⟨1, [(2, 1), (2, 1), (3, 2)], 7, 4, 3, 8, 2, [(6, 2), (2, 2)]⟩ (.node 6178 ⟨1, [(2, 1), (2, 1), (3, 1)], 7, 4, 3, 9, 2, [(6, 2), (3, 1)]⟩ (.node 6176 ⟨1, [(2, 1), (2, 1), (2, 2)], 6, 4, 2, 7, 2, [(7, 2)]⟩ .leaf .leaf) .leaf) (.node 6181 ⟨1, [(2, 1), (2, 1), (4, 1)], 8, 4, 4, 10, 2, [(6, 1), (2, 2), (2, 1)]⟩ .leaf .leaf)) (.node 6185 ⟨1, [(2, 1), (2, 1), (5, 2)], 9, 4, 4, 11, 2, [(6, 1), (3, 1), (2, 2)]⟩ (.node 6184 ⟨1, [(2, 1), (2, 1), (5, 1)], 9, 4, 4, 11, 2, [(6, 1), (3, 2), (2, 1)]⟩ .leaf .leaf) (.node 6187 ⟨1, [(2, 1), (2, 1), (6, 1)], 10, 4, 4, 12, 2, [(6, 1), (4, 2), (2, 1)]⟩ .leaf .leaf))) (.node 6197 ⟨1, [(2, 1), (2, 2), (3, 2)], 7, 4, 4, 9, 2, [(5, 2), (2, 1), (2, 2)]⟩ (.node 6194 ⟨1, [(2, 1), (2, 2), (2, 2)], 6, 4, 3, 8, 2, [(5, 1), (3, 2)]⟩ (.node 6193 ⟨1, [(2, 1), (2, 2), (2, 1)], 6, 4, 3, 7, 2, [(5, 1), (2, 1)]⟩ .leaf .leaf) (.node 6196 ⟨1, [(2, 1), (2, 2), (3, 1)], 7, 4, 4, 9, 2, [(5, 2), (2, 2), (2, 1)]⟩ .leaf .leaf)) (.node 6200 ⟨1, [(2, 1), (2, 2), (4, 2)], 8, 4, 4, 10, 2, [(5, 2), (3, 1), (2, 2)]⟩ (.node 6199 ⟨1, [(2, 1), (2, 2), (4, 1)], 8, 4, 4, 10, 2, [(5, 2), (3, 2), (2, 1)]⟩ .leaf .leaf) (.node 6202 ⟨1, [(2, 1), (2, 2), (5, 1)], 9, 4, 4, 11, 2, [(5, 2), (4, 2), (2, 1)]⟩ .leaf .leaf)))) (.node 6248 ⟨1, [(2, 1), (3, 2), (2, 2)], 7, 4, 4, 9, 2, [(4, 2), (2, 1), (3, 2)]⟩ (.node 6230 ⟨1, [(2, 1), (3, 1), (2, 2)], 7, 4, 3, 8, 2, [(4, 2), (4, 2)]⟩ (.node 6206 ⟨1, [(2, 1), (2, 2), (6, 2)], 10, 4, 4, 12, 2, [(5, 2), (5, 1), (2, 2)]⟩ (.node 6205 ⟨1, [(2, 1), (2, 2), (6, 1)], 10, 4, 4, 12, 2, [(5, 2), (5, 2), (2, 1)]⟩ .leaf .leaf) (.node 6229 ⟨1, [(2, 1), (3, 1), (2, 1)], 7, 4, 3, 9, 2, [(4, 2), (5, 1)]⟩ .leaf .leaf)) (.node 6233 ⟨1, [(2, 1), (3, 1), (3, 2)], 8, 4, 4, 9, 2, [(4, 2), (3, 2), (2, 2)]⟩ (.node 6232 ⟨1, [(2, 1), (3, 1), (3, 1)], 8, 4, 4, 10, 2, [(4, 2), (3, 2), (3, 1)]⟩ .leaf .leaf) (.node 6247 ⟨1, [(2, 1), (3, 2), (2, 1)], 7, 4, 4, 8, 2, [(4, 2), (2, 1), (2, 1)]⟩ .leaf .leaf))) (.node 6302 ⟨1, [(2, 1), (4, 2), (2, 2)], 8, 4, 4, 10, 2, [(4, 1), (2, 1), (4, 2)]⟩ (.node 6284 ⟨1, [(2, 1), (4, 1), (2, 2)], 8, 4, 4, 9, 2, [(4, 1), (2, 2), (3, 2)]⟩ (.node 6283 ⟨1, [(2, 1), (4, 1), (2, 1)], 8, 4, 4, 10, 2, [(4, 1), (2, 2), (4, 1)]⟩ .leaf .leaf) (.node 6301 ⟨1, [(2, 1), (4, 2), (2, 1)], 8, 4, 4, 9, 2, [(4, 1), (2, 1), (3, 1)]⟩ .leaf .leaf)) (.node 6338 ⟨1, [(2, 1), (5, 1), (2, 2)], 9, 4, 4, 10, 2, [(4, 1), (3, 2), (3, 2)]⟩ (.node 6337 ⟨1, [(2, 1), (5, 1), (2, 1)], 9, 4, 4, 11, 2, [(4, 1), (3, 2), (4, 1)]⟩ .leaf .leaf) (.node 6355 ⟨1, [(2, 1), (5, 2), (2, 1)], 9, 4, 4, 10, 2, [(4, 1), (3, 1), (3, 1)]⟩ .leaf .leaf))))))) (.node 12188 ⟨2, [(2, 1), (5, 2), (2, 2)], 9, 4, 4, 11, 1, [(3, 1), (4, 1), (4, 2)]⟩ (.node 7201 ⟨1, [(3, 1), (3, 1), (2, 1)], 8, 4, 4, 10, 2, [(2, 2), (3, 2), (5, 1)]⟩ (.node 6625 ⟨1, [(2, 2), (4, 2), (2, 1)], 8, 4, 4, 9, 2, [(3, 2), (3, 1), (3, 1)]⟩ (.node 6520 ⟨1, [(2, 2), (2, 2), (3, 1)], 7, 4, 4, 8, 2, [(3, 1), (3, 1), (2, 1)]⟩ (.node 6499 ⟨1, [(2, 2), (2, 1), (2, 1)], 6, 4, 4, 8, 2, [(3, 1), (2, 2), (3, 1)]⟩ (.node 6409 ⟨1, [(2, 1), (6, 2), (2, 1)], 10, 4, 4, 11, 2, [(4, 1), (4, 1), (3, 1)]⟩ (.node 6392 ⟨1, [(2, 1), (6, 1), (2, 2)], 10, 4, 4, 11, 2, [(4, 1), (4, 2), (3, 2)]⟩ (.node 6391 ⟨1, [(2, 1), (6, 1), (2, 1)], 10, 4, 4, 12, 2, [(4, 1), (4, 2), (4, 1)]⟩ .leaf .leaf) .leaf) (.node 6410 ⟨1, [(2, 1), (6, 2), (2, 2)], 10, 4, 4, 12, 2, [(4, 1), (4, 1), (4, 2)]⟩ .leaf .leaf)) (.node 6517 ⟨1, [(2, 2), (2, 2), (2, 1)], 6, 4, 3, 7, 2, [(3, 1), (4, 1)]⟩ (.node 6500 ⟨1, [(2, 2), (2, 1), (2, 2)], 6, 4, 4, 7, 2, [(3, 1), (2, 2), (2, 2)]⟩ .leaf .leaf) (.node 6518 ⟨1, [(2, 2), (2, 2), (2, 2)], 6, 4, 3, 8, 2, [(3, 1), (5, 2)]⟩ .leaf .leaf))) (.node 6571 ⟨1, [(2, 2), (3, 2), (2, 1)], 7, 4, 4, 8, 2, [(3, 2), (2, 1), (3, 1)]⟩ (.node 6553 ⟨1, [(2, 2), (3, 1), (2, 1)], 7, 4, 4, 9, 2, [(3, 2), (2, 2), (4, 1)]⟩ (.node 6521 ⟨1, [(2, 2), (2, 2), (3, 2)], 7, 4, 4, 9, 2, [(3, 1), (3, 1), (3, 2)]⟩ .leaf .leaf) (.node 6554 ⟨1, [(2, 2), (3, 1), (2, 2)], 7, 4, 4, 8, 2, [(3, 2), (2, 2), (3, 2)]⟩ .leaf .leaf)) (.node 6607 ⟨1, [(2, 2), (4, 1), (2, 1)], 8, 4, 4, 10, 2, [(3, 2), (3, 2), (4, 1)]⟩ (.node 6572 ⟨1, [(2, 2), (3, 2), (2, 2)], 7, 4, 4, 9, 2, [(3, 2), (2, 1), (4, 2)]⟩ .leaf .leaf) (.node 6608 ⟨1, [(2, 2), (4, 1), (2, 2)], 8, 4, 4, 9, 2, [(3, 2), (3, 2), (3, 2)]⟩ .leaf .leaf)))) (.node 6733 ⟨1, [(2, 2), (6, 2), (2, 1)], 10, 4, 4, 11, 2, [(3, 2), (5, 1), (3, 1)]⟩ (.node 6679 ⟨1, [(2, 2), (5, 2), (2, 1)], 9, 4, 4, 10, 2, [(3, 2), (4, 1), (3, 1)]⟩ (.node 6661 ⟨1, [(2, 2), (5, 1), (2, 1)], 9, 4, 4, 11, 2, [(3, 2), (4, 2), (4, 1)]⟩ (.node 6626 ⟨1, [(2, 2), (4, 2), (2, 2)], 8, 4, 4, 10, 2, [(3, 2), (3, 1), (4, 2)]⟩ .leaf .leaf) (.node 6662 ⟨1, [(2, 2), (5, 1), (2, 2)], 9, 4, 4, 10, 2, [(3, 2), (4, 2), (3, 2)]⟩ .leaf .leaf)) (.node 6715 ⟨1, [(2, 2), (6, 1), (2, 1)], 10, 4, 4, 12, 2, [(3, 2), (5, 2), (4, 1)]⟩ (.node 6680 ⟨1, [(2, 2), (5, 2), (2, 2)], 9, 4, 4, 11, 2, [(3, 2), (4, 1), (4, 2)]⟩ .leaf .leaf) (.node 6716 ⟨1, [(2, 2), (6, 1), (2, 2)], 10, 4, 4, 11, 2, [(3, 2), (5, 2), (3, 2)]⟩ .leaf .leaf))) (.node 7150 ⟨1, [(3, 1), (2, 1), (3, 1)], 8, 4, 4, 10, 2, [(2, 2), (5, 2), (3, 1)]⟩ (.node 7147 ⟨1, [(3, 1), (2, 1), (2, 1)], 7, 4, 3, 9, 2, [(2, 2), (7, 1)]⟩ (.node 6734 ⟨1, [(2, 2), (6, 2), (2, 2)], 10, 4, 4, 12, 2, [(3, 2), (5, 1), (4, 2)]⟩ .leaf .leaf) (.node 7148 ⟨1, [(3, 1), (2, 1), (2, 2)], 7, 4, 3, 8, 2, [(2, 2), (6, 2)]⟩ .leaf .leaf)) (.node 7165 ⟨1, [(3, 1), (2, 2), (2, 1)], 7, 4, 4, 8, 2, [(2, 2), (4, 1), (2, 1)]⟩ (.node 7151 ⟨1, [(3, 1), (2, 1), (3, 2)], 8, 4, 4, 9, 2, [(2, 2), (5, 2), (2, 2)]⟩ .leaf .leaf) (.node 7166 ⟨1, [(3, 1), (2, 2), (2, 2)], 7, 4, 4, 9, 2, [(2, 2), (4, 1), (3, 2)]⟩ .leaf .leaf))))) (.node 12008 ⟨2, [(2, 1), (2, 1), (2, 2)], 6, 4, 3, 7, 1, [(3, 2), (4, 2)]⟩ (.node 9092 ⟨1, [(5, 1), (2, 1), (2, 2)], 9, 4, 4, 10, 2, [(2, 1), (3, 2), (5, 2)]⟩ (.node 8120 ⟨1, [(4, 1), (2, 1), (2, 2)], 8, 4, 4, 9, 2, [(2, 1), (2, 2), (5, 2)]⟩ (.node 7490 ⟨1, [(3, 2), (2, 2), (2, 2)], 7, 4, 4, 9, 2, [(2, 2), (2, 1), (5, 2)]⟩ (.node 7489 ⟨1, [(3, 2), (2, 2), (2, 1)], 7, 4, 4, 8, 2, [(2, 2), (2, 1), (4, 1)]⟩ (.node 7202 ⟨1, [(3, 1), (3, 1), (2, 2)], 8, 4, 4, 9, 2, [(2, 2), (3, 2), (4, 2)]⟩ .leaf .leaf) .leaf) (.node 8119 ⟨1, [(4, 1), (2, 1), (2, 1)], 8, 4, 4, 10, 2, [(2, 1), (2, 2), (6, 1)]⟩ .leaf .leaf)) (.node 8462 ⟨1, [(4, 2), (2, 2), (2, 2)], 8, 4, 4, 10, 2, [(2, 1), (2, 1), (6, 2)]⟩ (.node 8461 ⟨1, [(4, 2), (2, 2), (2, 1)], 8, 4, 4, 9, 2, [(2, 1), (2, 1), (5, 1)]⟩ .leaf .leaf) (.node 9091 ⟨1, [(5, 1), (2, 1), (2, 1)], 9, 4, 4, 11, 2, [(2, 1), (3, 2), (6, 1)]⟩ .leaf .leaf))) (.node 10064 ⟨1, [(6, 1), (2, 1), (2, 2)], 10, 4, 4, 11, 2, [(2, 1), (4, 2), (5, 2)]⟩ (.node 9434 ⟨1, [(5, 2), (2, 2), (2, 2)], 9, 4, 4, 11, 2, [(2, 1), (3, 1), (6, 2)]⟩ (.node 9433 ⟨1, [(5, 2), (2, 2), (2, 1)], 9, 4, 4, 10, 2, [(2, 1), (3, 1), (5, 1)]⟩ .leaf .leaf) (.node 10063 ⟨1, [(6, 1), (2, 1), (2, 1)], 10, 4, 4, 12, 2, [(2, 1), (4, 2), (6, 1)]⟩ .leaf .leaf)) (.node 10406 ⟨1, [(6, 2), (2, 2), (2, 2)], 10, 4, 4, 12, 2, [(2, 1), (4, 1), (6, 2)]⟩ (.node 10405 ⟨1, [(6, 2), (2, 2), (2, 1)], 10, 4, 4, 11, 2, [(2, 1), (4, 1), (5, 1)]⟩ .leaf .leaf) (.node 12007 ⟨2, [(2, 1), (2, 1), (2, 1)], 6, 4, 3, 8, 1, [(3, 2), (5, 1)]⟩ .leaf .leaf)))) (.node 12080 ⟨2, [(2, 1), (3, 2), (2, 2)], 7, 4, 4, 9, 1, [(3, 1), (2, 1), (4, 2)]⟩ (.node 12026 ⟨2, [(2, 1), (2, 2), (2, 2)], 6, 4, 4, 8, 1, [(3, 2), (2, 1), (3, 2)]⟩ (.node 12011 ⟨2, [(2, 1), (2, 1), (3, 2)], 7, 4, 4, 8, 1, [(3, 2), (3, 2), (2, 2)]⟩ (.node 12010 ⟨2, [(2, 1), (2, 1), (3, 1)], 7, 4, 4, 9, 1, [(3, 2), (3, 2), (3, 1)]⟩ .leaf .leaf) (.node 12025 ⟨2, [(2, 1), (2, 2), (2, 1)], 6, 4, 4, 7, 1, [(3, 2), (2, 1), (2, 1)]⟩ .leaf .leaf)) (.node 12062 ⟨2, [(2, 1), (3, 1), (2, 2)], 7, 4, 4, 8, 1, [(3, 1), (2, 2), (3, 2)]⟩ (.node 12061 ⟨2, [(2, 1), (3, 1), (2, 1)], 7, 4, 4, 9, 1, [(3, 1), (2, 2), (4, 1)]⟩ .leaf .leaf) (.node 12079 ⟨2, [(2, 1), (3, 2), (2, 1)], 7, 4, 4, 8, 1, [(3, 1), (2, 1), (3, 1)]⟩ .leaf .leaf))) (.node 12134 ⟨2, [(2, 1), (4, 2), (2, 2)], 8, 4, 4, 10, 1, [(3, 1), (3, 1), (4, 2)]⟩ (.node 12116 ⟨2, [(2, 1), (4, 1), (2, 2)], 8, 4, 4, 9, 1, [(3, 1), (3, 2), (3, 2)]⟩ (.node 12115 ⟨2, [(2, 1), (4, 1), (2, 1)], 8, 4, 4, 10, 1, [(3, 1), (3, 2), (4, 1)]⟩ .leaf .leaf) (.node 12133 ⟨2, [(2, 1), (4, 2), (2, 1)], 8, 4, 4, 9, 1, [(3, 1), (3, 1), (3, 1)]⟩ .leaf .leaf)) (.node 12170 ⟨2, [(2, 1), (5, 1), (2, 2)], 9, 4, 4, 10, 1, [(3, 1), (4, 2), (3, 2)]⟩ (.node 12169 ⟨2, [(2, 1), (5, 1), (2, 1)], 9, 4, 4, 11, 1, [(3, 1), (4, 2), (4, 1)]⟩ .leaf .leaf) (.node 12187 ⟨2, [(2, 1), (5, 2), (2, 1)], 9, 4, 4, 10, 1, [(3, 1), (4, 1), (3, 1)]⟩ .leaf .leaf)))))) (.node 12457 ⟨2, [(2, 2), (4, 2), (2, 1)], 8, 4, 4, 9, 1, [(4, 2), (2, 1), (3, 1)]⟩ (.node 12352 ⟨2, [(2, 2), (2, 2), (3, 1)], 7, 4, 3, 8, 1, [(6, 1), (2, 1)]⟩ (.node 12337 ⟨2, [(2, 2), (2, 1), (4, 1)], 8, 4, 4, 10, 1, [(5, 1), (3, 2), (2, 1)]⟩ (.node 12331 ⟨2, [(2, 2), (2, 1), (2, 1)], 6, 4, 3, 8, 1, [(5, 2), (3, 1)]⟩ (.node 12241 ⟨2, [(2, 1), (6, 2), (2, 1)], 10, 4, 4, 11, 1, [(3, 1), (5, 1), (3, 1)]⟩ (.node 12224 ⟨2, [(2, 1), (6, 1), (2, 2)], 10, 4, 4, 11, 1, [(3, 1), (5, 2), (3, 2)]⟩ (.node 12223 ⟨2, [(2, 1), (6, 1), (2, 1)], 10, 4, 4, 12, 1, [(3, 1), (5, 2), (4, 1)]⟩ .leaf .leaf) .leaf) (.node 12242 ⟨2, [(2, 1), (6, 2), (2, 2)], 10, 4, 4, 12, 1, [(3, 1), (5, 1), (4, 2)]⟩ .leaf .leaf)) (.node 12334 ⟨2, [(2, 2), (2, 1), (3, 1)], 7, 4, 4, 9, 1, [(5, 1), (2, 2), (2, 1)]⟩ (.node 12332 ⟨2, [(2, 2), (2, 1), (2, 2)], 6, 4, 3, 7, 1, [(5, 2), (2, 2)]⟩ .leaf .leaf) (.node 12335 ⟨2, [(2, 2), (2, 1), (3, 2)], 7, 4, 4, 9, 1, [(5, 1), (2, 1), (2, 2)]⟩ .leaf .leaf))) (.node 12343 ⟨2, [(2, 2), (2, 1), (6, 1)], 10, 4, 4, 12, 1, [(5, 1), (5, 2), (2, 1)]⟩ (.node 12340 ⟨2, [(2, 2), (2, 1), (5, 1)], 9, 4, 4, 11, 1, [(5, 1), (4, 2), (2, 1)]⟩ (.node 12338 ⟨2, [(2, 2), (2, 1), (4, 2)], 8, 4, 4, 10, 1, [(5, 1), (3, 1), (2, 2)]⟩ .leaf .leaf) (.node 12341 ⟨2, [(2, 2), (2, 1), (5, 2)], 9, 4, 4, 11, 1, [(5, 1), (4, 1), (2, 2)]⟩ .leaf .leaf)) (.node 12349 ⟨2, [(2, 2), (2, 2), (2, 1)], 6, 4, 2, 7, 1, [(7, 1)]⟩ (.node 12344 ⟨2, [(2, 2), (2, 1), (6, 2)], 10, 4, 4, 12, 1, [(5, 1), (5, 1), (2, 2)]⟩ .leaf .leaf) (.node 12350 ⟨2, [(2, 2), (2, 2), (2, 2)], 6, 4, 2, 8, 1, [(7, 2)]⟩ .leaf .leaf)))) (.node 12385 ⟨2, [(2, 2), (3, 1), (2, 1)], 7, 4, 4, 9, 1, [(4, 1), (2, 2), (3, 1)]⟩ (.node 12358 ⟨2, [(2, 2), (2, 2), (5, 1)], 9, 4, 4, 11, 1, [(6, 2), (3, 2), (2, 1)]⟩ (.node 12355 ⟨2, [(2, 2), (2, 2), (4, 1)], 8, 4, 4, 10, 1, [(6, 2), (2, 2), (2, 1)]⟩ (.node 12353 ⟨2, [(2, 2), (2, 2), (3, 2)], 7, 4, 3, 9, 1, [(6, 1), (3, 2)]⟩ .leaf .leaf) (.node 12356 ⟨2, [(2, 2), (2, 2), (4, 2)], 8, 4, 4, 10, 1, [(6, 2), (2, 1), (2, 2)]⟩ .leaf .leaf)) (.node 12361 ⟨2, [(2, 2), (2, 2), (6, 1)], 10, 4, 4, 12, 1, [(6, 2), (4, 2), (2, 1)]⟩ (.node 12359 ⟨2, [(2, 2), (2, 2), (5, 2)], 9, 4, 4, 11, 1, [(6, 2), (3, 1), (2, 2)]⟩ .leaf .leaf) (.node 12362 ⟨2, [(2, 2), (2, 2), (6, 2)], 10, 4, 4, 12, 1, [(6, 2), (4, 1), (2, 2)]⟩ .leaf .leaf))) (.node 12406 ⟨2, [(2, 2), (3, 2), (3, 1)], 8, 4, 4, 9, 1, [(4, 1), (3, 1), (2, 1)]⟩ (.node 12403 ⟨2, [(2, 2), (3, 2), (2, 1)], 7, 4, 3, 8, 1, [(4, 1), (4, 1)]⟩ (.node 12386 ⟨2, [(2, 2), (3, 1), (2, 2)], 7, 4, 4, 8, 1, [(4, 1), (2, 2), (2, 2)]⟩ .leaf .leaf) (.node 12404 ⟨2, [(2, 2), (3, 2), (2, 2)], 7, 4, 3, 9, 1, [(4, 1), (5, 2)]⟩ .leaf .leaf)) (.node 12439 ⟨2, [(2, 2), (4, 1), (2, 1)], 8, 4, 4, 10, 1, [(4, 2), (2, 2), (4, 1)]⟩ (.node 12407 ⟨2, [(2, 2), (3, 2), (3, 2)], 8, 4, 4, 10, 1, [(4, 1), (3, 1), (3, 2)]⟩ .leaf .leaf) (.node 12440 ⟨2, [(2, 2), (4, 1), (2, 2)], 8, 4, 4, 9, 1, [(4, 2), (2, 2), (3, 2)]⟩ .leaf .leaf))))) (.node 13324 ⟨2, [(3, 2), (2, 2), (3, 1)], 8, 4, 4, 9, 1, [(2, 1), (5, 1), (2, 1)]⟩ (.node 12565 ⟨2, [(2, 2), (6, 2), (2, 1)], 10, 4, 4, 11, 1, [(4, 2), (4, 1), (3, 1)]⟩ (.node 12511 ⟨2, [(2, 2), (5, 2), (2, 1)], 9, 4, 4, 10, 1, [(4, 2), (3, 1), (3, 1)]⟩ (.node 12493 ⟨2, [(2, 2), (5, 1), (2, 1)], 9, 4, 4, 11, 1, [(4, 2), (3, 2), (4, 1)]⟩ (.node 12458 ⟨2, [(2, 2), (4, 2), (2, 2)], 8, 4, 4, 10, 1, [(4, 2), (2, 1), (4, 2)]⟩ .leaf .leaf) (.node 12494 ⟨2, [(2, 2), (5, 1), (2, 2)], 9, 4, 4, 10, 1, [(4, 2), (3, 2), (3, 2)]⟩ .leaf .leaf)) (.node 12547 ⟨2, [(2, 2), (6, 1), (2, 1)], 10, 4, 4, 12, 1, [(4, 2), (4, 2), (4, 1)]⟩ (.node 12512 ⟨2, [(2, 2), (5, 2), (2, 2)], 9, 4, 4, 11, 1, [(4, 2), (3, 1), (4, 2)]⟩ .leaf .leaf) (.node 12548 ⟨2, [(2, 2), (6, 1), (2, 2)], 10, 4, 4, 11, 1, [(4, 2), (4, 2), (3, 2)]⟩ .leaf .leaf))) (.node 13303 ⟨2, [(3, 2), (2, 1), (2, 1)], 7, 4, 4, 9, 1, [(2, 1), (4, 2), (3, 1)]⟩ (.node 12979 ⟨2, [(3, 1), (2, 1), (2, 1)], 7, 4, 4, 9, 1, [(2, 1), (2, 2), (5, 1)]⟩ (.node 12566 ⟨2, [(2, 2), (6, 2), (2, 2)], 10, 4, 4, 12, 1, [(4, 2), (4, 1), (4, 2)]⟩ .leaf .leaf) (.node 12980 ⟨2, [(3, 1), (2, 1), (2, 2)], 7, 4, 4, 8, 1, [(2, 1), (2, 2), (4, 2)]⟩ .leaf .leaf)) (.node 13321 ⟨2, [(3, 2), (2, 2), (2, 1)], 7, 4, 3, 8, 1, [(2, 1), (6, 1)]⟩ (.node 13304 ⟨2, [(3, 2), (2, 1), (2, 2)], 7, 4, 4, 8, 1, [(2, 1), (4, 2), (2, 2)]⟩ .leaf .leaf) (.node 13322 ⟨2, [(3, 2), (2, 2), (2, 2)], 7, 4, 3, 9, 1, [(2, 1), (7, 2)]⟩ .leaf .leaf)))) (.node 14923 ⟨2, [(5, 1), (2, 1), (2, 1)], 9, 4, 4, 11, 1, [(2, 2), (3, 2), (6, 1)]⟩ (.node 13951 ⟨2, [(4, 1), (2, 1), (2, 1)], 8, 4, 4, 10, 1, [(2, 2), (2, 2), (6, 1)]⟩ (.node 13375 ⟨2, [(3, 2), (3, 2), (2, 1)], 8, 4, 4, 9, 1, [(2, 1), (3, 1), (4, 1)]⟩ (.node 13325 ⟨2, [(3, 2), (2, 2), (3, 2)], 8, 4, 4, 10, 1, [(2, 1), (5, 1), (3, 2)]⟩ .leaf .leaf) (.node 13376 ⟨2, [(3, 2), (3, 2), (2, 2)], 8, 4, 4, 10, 1, [(2, 1), (3, 1), (5, 2)]⟩ .leaf .leaf)) (.node 14293 ⟨2, [(4, 2), (2, 2), (2, 1)], 8, 4, 4, 9, 1, [(2, 2), (2, 1), (5, 1)]⟩ (.node 13952 ⟨2, [(4, 1), (2, 1), (2, 2)], 8, 4, 4, 9, 1, [(2, 2), (2, 2), (5, 2)]⟩ .leaf .leaf) (.node 14294 ⟨2, [(4, 2), (2, 2), (2, 2)], 8, 4, 4, 10, 1, [(2, 2), (2, 1), (6, 2)]⟩ .leaf .leaf))) (.node 15895 ⟨2, [(6, 1), (2, 1), (2, 1)], 10, 4, 4, 12, 1, [(2, 2), (4, 2), (6, 1)]⟩ (.node 15265 ⟨2, [(5, 2), (2, 2), (2, 1)], 9, 4, 4, 10, 1, [(2, 2), (3, 1), (5, 1)]⟩ (.node 14924 ⟨2, [(5, 1), (2, 1), (2, 2)], 9, 4, 4, 10, 1, [(2, 2), (3, 2), (5, 2)]⟩ .leaf .leaf) (.node 15266 ⟨2, [(5, 2), (2, 2), (2, 2)], 9, 4, 4, 11, 1, [(2, 2), (3, 1), (6, 2)]⟩ .leaf .leaf)) (.node 16237 ⟨2, [(6, 2), (2, 2), (2, 1)], 10, 4, 4, 11, 1, [(2, 2), (4, 1), (5, 1)]⟩ (.node 15896 ⟨2, [(6, 1), (2, 1), (2, 2)], 10, 4, 4, 11, 1, [(2, 2), (4, 2), (5, 2)]⟩ .leaf .leaf) (.node 16238 ⟨2, [(6, 2), (2, 2), (2, 2)], 10, 4, 4, 12, 1, [(2, 2), (4, 1), (6, 2)]⟩ .leaf .leaf))))))))
private def wnaf2W5UpTop : WUpBst := (.node 6356 ⟨1, [(2, 1), (5, 2), (2, 2)], 9, 4, 4, 11, 2, [(4, 1), (3, 1), (4, 2)]⟩ (.node 674 ⟨2, [(2, 1), (4, 2)], 6, 3, 4, 8, 1, [(3, 1), (3, 1), (2, 2)]⟩ (.node 362 ⟨1, [(2, 2), (2, 2)], 4, 3, 3, 6, 2, [(3, 1), (3, 2)]⟩ (.node 44 ⟨2, [(4, 2)], 4, 2, 4, 6, 1, [(2, 2), (2, 1), (2, 2)]⟩ (.node 29 ⟨1, [(5, 2)], 5, 2, 4, 7, 2, [(2, 1), (3, 1), (2, 2)]⟩ (.node 23 ⟨1, [(3, 2)], 3, 2, 3, 4, 2, [(2, 2), (2, 2)]⟩ (.node 20 ⟨1, [(2, 2)], 2, 2, 2, 3, 2, [(3, 2)]⟩ (.node 2 ⟨2, [], 0, 1, 2, 2, 1, [(2, 2)]⟩ .leaf .leaf) .leaf) (.node 26 ⟨1, [(4, 2)], 4, 2, 4, 6, 2, [(2, 1), (2, 1), (2, 2)]⟩ .leaf .leaf)) (.node 38 ⟨2, [(2, 2)], 2, 2, 2, 4, 1, [(4, 2)]⟩ (.node 32 ⟨1, [(6, 2)], 6, 2, 4, 8, 2, [(2, 1), (4, 1), (2, 2)]⟩ .leaf .leaf) (.node 41 ⟨2, [(3, 2)], 3, 2, 3, 5, 1, [(2, 1), (3, 2)]⟩ .leaf .leaf))) (.node 347 ⟨1, [(2, 1), (3, 2)], 5, 3, 3, 6, 2, [(4, 2), (2, 2)]⟩ (.node 50 ⟨2, [(6, 2)], 6, 2, 4, 8, 1, [(2, 2), (4, 1), (2, 2)]⟩ (.node 47 ⟨2, [(5, 2)], 5, 2, 4, 7, 1, [(2, 2), (3, 1), (2, 2)]⟩ .leaf .leaf) (.node 344 ⟨1, [(2, 1), (2, 2)], 4, 3, 2, 5, 2, [(5, 2)]⟩ .leaf .leaf)) (.node 353 ⟨1, [(2, 1), (5, 2)], 7, 3, 4, 9, 2, [(4, 1), (3, 1), (2, 2)]⟩ (.node 350 ⟨1, [(2, 1), (4, 2)], 6, 3, 4, 8, 2, [(4, 1), (2, 1), (2, 2)]⟩ .leaf .leaf) (.node 356 ⟨1, [(2, 1), (6, 2)], 8, 3, 4, 10, 2, [(4, 1), (4, 1), (2, 2)]⟩ .leaf .leaf)))) (.node 452 ⟨1, [(4, 1), (2, 2)], 6, 3, 4, 7, 2, [(2, 1), (2, 2), (3, 2)]⟩ (.node 374 ⟨1, [(2, 2), (6, 2)], 8, 3, 4, 10, 2, [(3, 2), (5, 1), (2, 2)]⟩ (.node 368 ⟨1, [(2, 2), (4, 2)], 6, 3, 4, 8, 2, [(3, 2), (3, 1), (2, 2)]⟩ (.node 365 ⟨1, [(2, 2), (3, 2)], 5, 3, 4, 7, 2, [(3, 2), (2, 1), (2, 2)]⟩ .leaf .leaf) (.node 371 ⟨1, [(2, 2), (5, 2)], 7, 3, 4, 9, 2, [(3, 2), (4, 1), (2, 2)]⟩ .leaf .leaf)) (.node 401 ⟨1, [(3, 1), (3, 2)], 6, 3, 4, 7, 2, [(2, 2), (3, 2), (2, 2)]⟩ (.node 398 ⟨1, [(3, 1), (2, 2)], 5, 3, 3, 6, 2, [(2, 2), (4, 2)]⟩ .leaf .leaf) (.node 416 ⟨1, [(3, 2), (2, 2)], 5, 3, 4, 7, 2, [(2, 2), (2, 1), (3, 2)]⟩ .leaf .leaf))) (.node 560 ⟨1, [(6, 1), (2, 2)], 8, 3, 4, 9, 2, [(2, 1), (4, 2), (3, 2)]⟩ (.node 506 ⟨1, [(5, 1), (2, 2)], 7, 3, 4, 8, 2, [(2, 1), (3, 2), (3, 2)]⟩ (.node 470 ⟨1, [(4, 2), (2, 2)], 6, 3, 4, 8, 2, [(2, 1), (2, 1), (4, 2)]⟩ .leaf .leaf) (.node 524 ⟨1, [(5, 2), (2, 2)], 7, 3, 4, 9, 2, [(2, 1), (3, 1), (4, 2)]⟩ .leaf .leaf)) (.node 668 ⟨2, [(2, 1), (2, 2)], 4, 3, 3, 5, 1, [(3, 2), (2, 2)]⟩ (.node 578 ⟨1, [(6, 2), (2, 2)], 8, 3, 4, 10, 2, [(2, 1), (4, 1), (4, 2)]⟩ .leaf .leaf) (.node 671 ⟨2, [(2, 1), (3, 2)], 5, 3, 4, 7, 1, [(3, 1), (2, 1), (2, 2)]⟩ .leaf .leaf))))) (.node 6176 ⟨1, [(2, 1), (2, 1), (2, 2)], 6, 4, 2, 7, 2, [(7, 2)]⟩ (.node 740 ⟨2, [(3, 2), (2, 2)], 5, 3, 3, 7, 1, [(2, 1), (5, 2)]⟩ (.node 692 ⟨2, [(2, 2), (4, 2)], 6, 3, 4, 8, 1, [(4, 2), (2, 1), (2, 2)]⟩ (.node 686 ⟨2, [(2, 2), (2, 2)], 4, 3, 2, 6, 1, [(6, 2)]⟩ (.node 680 ⟨2, [(2, 1), (6, 2)], 8, 3, 4, 10, 1, [(3, 1), (5, 1), (2, 2)]⟩ (.node 677 ⟨2, [(2, 1), (5, 2)], 7, 3, 4, 9, 1, [(3, 1), (4, 1), (2, 2)]⟩ .leaf .leaf) .leaf) (.node 689 ⟨2, [(2, 2), (3, 2)], 5, 3, 3, 7, 1, [(4, 1), (3, 2)]⟩ .leaf .leaf)) (.node 698 ⟨2, [(2, 2), (6, 2)], 8, 3, 4, 10, 1, [(4, 2), (4, 1), (2, 2)]⟩ (.node 695 ⟨2, [(2, 2), (5, 2)], 7, 3, 4, 9, 1, [(4, 2), (3, 1), (2, 2)]⟩ .leaf .leaf) (.node 722 ⟨2, [(3, 1), (2, 2)], 5, 3, 4, 6, 1, [(2, 1), (2, 2), (2, 2)]⟩ .leaf .leaf))) (.node 830 ⟨2, [(5, 1), (2, 2)], 7, 3, 4, 8, 1, [(2, 2), (3, 2), (3, 2)]⟩ (.node 776 ⟨2, [(4, 1), (2, 2)], 6, 3, 4, 7, 1, [(2, 2), (2, 2), (3, 2)]⟩ (.node 743 ⟨2, [(3, 2), (3, 2)], 6, 3, 4, 8, 1, [(2, 1), (3, 1), (3, 2)]⟩ .leaf .leaf) (.node 794 ⟨2, [(4, 2), (2, 2)], 6, 3, 4, 8, 1, [(2, 2), (2, 1), (4, 2)]⟩ .leaf .leaf)) (.node 884 ⟨2, [(6, 1), (2, 2)], 8, 3, 4, 9, 1, [(2, 2), (4, 2), (3, 2)]⟩ (.node 848 ⟨2, [(5, 2), (2, 2)], 7, 3, 4, 9, 1, [(2, 2), (3, 1), (4, 2)]⟩ .leaf .leaf) (.node 902 ⟨2, [(6, 2), (2, 2)], 8, 3, 4, 10, 1, [(2, 2), (4, 1), (4, 2)]⟩ .leaf .leaf)))) (.node 6203 ⟨1, [(2, 1), (2, 2), (5, 2)], 9, 4, 4, 11, 2, [(5, 2), (4, 1), (2, 2)]⟩ (.node 6188 ⟨1, [(2, 1), (2, 1), (6, 2)], 10, 4, 4, 12, 2, [(6, 1), (4, 1), (2, 2)]⟩ (.node 6182 ⟨1, [(2, 1), (2, 1), (4, 2)], 8, 4, 4, 10, 2, [(6, 1), (2, 1), (2, 2)]⟩ (.node 6179 ⟨1, [(2, 1), (2, 1), (3, 2)], 7, 4, 3, 8, 2, [(6, 2), (2, 2)]⟩ .leaf .leaf) (.node 6185 ⟨1, [(2, 1), (2, 1), (5, 2)], 9, 4, 4, 11, 2, [(6, 1), (3, 1), (2, 2)]⟩ .leaf .leaf)) (.node 6197 ⟨1, [(2, 1), (2, 2), (3, 2)], 7, 4, 4, 9, 2, [(5, 2), (2, 1), (2, 2)]⟩ (.node 6194 ⟨1, [(2, 1), (2, 2), (2, 2)], 6, 4, 3, 8, 2, [(5, 1), (3, 2)]⟩ .leaf .leaf) (.node 6200 ⟨1, [(2, 1), (2, 2), (4, 2)], 8, 4, 4, 10, 2, [(5, 2), (3, 1), (2, 2)]⟩ .leaf .leaf))) (.node 6248 ⟨1, [(2, 1), (3, 2), (2, 2)], 7, 4, 4, 9, 2, [(4, 2), (2, 1), (3, 2)]⟩ (.node 6230 ⟨1, [(2, 1), (3, 1), (2, 2)], 7, 4, 3, 8, 2, [(4, 2), (4, 2)]⟩ (.node 6206 ⟨1, [(2, 1), (2, 2), (6, 2)], 10, 4, 4, 12, 2, [(5, 2), (5, 1), (2, 2)]⟩ .leaf .leaf) (.node 6233 ⟨1, [(2, 1), (3, 1), (3, 2)], 8, 4, 4, 9, 2, [(4, 2), (3, 2), (2, 2)]⟩ .leaf .leaf)) (.node 6302 ⟨1, [(2, 1), (4, 2), (2, 2)], 8, 4, 4, 10, 2, [(4, 1), (2, 1), (4, 2)]⟩ (.node 6284 ⟨1, [(2, 1), (4, 1), (2, 2)], 8, 4, 4, 9, 2, [(4, 1), (2, 2), (3, 2)]⟩ .leaf .leaf) (.node 6338 ⟨1, [(2, 1), (5, 1), (2, 2)], 9, 4, 4, 10, 2, [(4, 1), (3, 2), (3, 2)]⟩ .leaf .leaf)))))) (.node 12188 ⟨2, [(2, 1), (5, 2), (2, 2)], 9, 4, 4, 11, 1, [(3, 1), (4, 1), (4, 2)]⟩ (.node 7202 ⟨1, [(3, 1), (3, 1), (2, 2)], 8, 4, 4, 9, 2, [(2, 2), (3, 2), (4, 2)]⟩ (.node 6626 ⟨1, [(2, 2), (4, 2), (2, 2)], 8, 4, 4, 10, 2, [(3, 2), (3, 1), (4, 2)]⟩ (.node 6521 ⟨1, [(2, 2), (2, 2), (3, 2)], 7, 4, 4, 9, 2, [(3, 1), (3, 1), (3, 2)]⟩ (.node 6500 ⟨1, [(2, 2), (2, 1), (2, 2)], 6, 4, 4, 7, 2, [(3, 1), (2, 2), (2, 2)]⟩ (.node 6410 ⟨1, [(2, 1), (6, 2), (2, 2)], 10, 4, 4, 12, 2, [(4, 1), (4, 1), (4, 2)]⟩ (.node 6392 ⟨1, [(2, 1), (6, 1), (2, 2)], 10, 4, 4, 11, 2, [(4, 1), (4, 2), (3, 2)]⟩ .leaf .leaf) .leaf) (.node 6518 ⟨1, [(2, 2), (2, 2), (2, 2)], 6, 4, 3, 8, 2, [(3, 1), (5, 2)]⟩ .leaf .leaf)) (.node 6572 ⟨1, [(2, 2), (3, 2), (2, 2)], 7, 4, 4, 9, 2, [(3, 2), (2, 1), (4, 2)]⟩ (.node 6554 ⟨1, [(2, 2), (3, 1), (2, 2)], 7, 4, 4, 8, 2, [(3, 2), (2, 2), (3, 2)]⟩ .leaf .leaf) (.node 6608 ⟨1, [(2, 2), (4, 1), (2, 2)], 8, 4, 4, 9, 2, [(3, 2), (3, 2), (3, 2)]⟩ .leaf .leaf))) (.node 6734 ⟨1, [(2, 2), (6, 2), (2, 2)], 10, 4, 4, 12, 2, [(3, 2), (5, 1), (4, 2)]⟩ (.node 6680 ⟨1, [(2, 2), (5, 2), (2, 2)], 9, 4, 4, 11, 2, [(3, 2), (4, 1), (4, 2)]⟩ (.node 6662 ⟨1, [(2, 2), (5, 1), (2, 2)], 9, 4, 4, 10, 2, [(3, 2), (4, 2), (3, 2)]⟩ .leaf .leaf) (.node 6716 ⟨1, [(2, 2), (6, 1), (2, 2)], 10, 4, 4, 11, 2, [(3, 2), (5, 2), (3, 2)]⟩ .leaf .leaf)) (.node 7151 ⟨1, [(3, 1), (2, 1), (3, 2)], 8, 4, 4, 9, 2, [(2, 2), (5, 2), (2, 2)]⟩ (.node 7148 ⟨1, [(3, 1), (2, 1), (2, 2)], 7, 4, 3, 8, 2, [(2, 2), (6, 2)]⟩ .leaf .leaf) (.node 7166 ⟨1, [(3, 1), (2, 2), (2, 2)], 7, 4, 4, 9, 2, [(2, 2), (4, 1), (3, 2)]⟩ .leaf .leaf)))) (.node 12008 ⟨2, [(2, 1), (2, 1), (2, 2)], 6, 4, 3, 7, 1, [(3, 2), (4, 2)]⟩ (.node 9092 ⟨1, [(5, 1), (2, 1), (2, 2)], 9, 4, 4, 10, 2, [(2, 1), (3, 2), (5, 2)]⟩ (.node 8120 ⟨1, [(4, 1), (2, 1), (2, 2)], 8, 4, 4, 9, 2, [(2, 1), (2, 2), (5, 2)]⟩ (.node 7490 ⟨1, [(3, 2), (2, 2), (2, 2)], 7, 4, 4, 9, 2, [(2, 2), (2, 1), (5, 2)]⟩ .leaf .leaf) (.node 8462 ⟨1, [(4, 2), (2, 2), (2, 2)], 8, 4, 4, 10, 2, [(2, 1), (2, 1), (6, 2)]⟩ .leaf .leaf)) (.node 10064 ⟨1, [(6, 1), (2, 1), (2, 2)], 10, 4, 4, 11, 2, [(2, 1), (4, 2), (5, 2)]⟩ (.node 9434 ⟨1, [(5, 2), (2, 2), (2, 2)], 9, 4, 4, 11, 2, [(2, 1), (3, 1), (6, 2)]⟩ .leaf .leaf) (.node 10406 ⟨1, [(6, 2), (2, 2), (2, 2)], 10, 4, 4, 12, 2, [(2, 1), (4, 1), (6, 2)]⟩ .leaf .leaf))) (.node 12080 ⟨2, [(2, 1), (3, 2), (2, 2)], 7, 4, 4, 9, 1, [(3, 1), (2, 1), (4, 2)]⟩ (.node 12026 ⟨2, [(2, 1), (2, 2), (2, 2)], 6, 4, 4, 8, 1, [(3, 2), (2, 1), (3, 2)]⟩ (.node 12011 ⟨2, [(2, 1), (2, 1), (3, 2)], 7, 4, 4, 8, 1, [(3, 2), (3, 2), (2, 2)]⟩ .leaf .leaf) (.node 12062 ⟨2, [(2, 1), (3, 1), (2, 2)], 7, 4, 4, 8, 1, [(3, 1), (2, 2), (3, 2)]⟩ .leaf .leaf)) (.node 12134 ⟨2, [(2, 1), (4, 2), (2, 2)], 8, 4, 4, 10, 1, [(3, 1), (3, 1), (4, 2)]⟩ (.node 12116 ⟨2, [(2, 1), (4, 1), (2, 2)], 8, 4, 4, 9, 1, [(3, 1), (3, 2), (3, 2)]⟩ .leaf .leaf) (.node 12170 ⟨2, [(2, 1), (5, 1), (2, 2)], 9, 4, 4, 10, 1, [(3, 1), (4, 2), (3, 2)]⟩ .leaf .leaf))))) (.node 12458 ⟨2, [(2, 2), (4, 2), (2, 2)], 8, 4, 4, 10, 1, [(4, 2), (2, 1), (4, 2)]⟩ (.node 12353 ⟨2, [(2, 2), (2, 2), (3, 2)], 7, 4, 3, 9, 1, [(6, 1), (3, 2)]⟩ (.node 12338 ⟨2, [(2, 2), (2, 1), (4, 2)], 8, 4, 4, 10, 1, [(5, 1), (3, 1), (2, 2)]⟩ (.node 12332 ⟨2, [(2, 2), (2, 1), (2, 2)], 6, 4, 3, 7, 1, [(5, 2), (2, 2)]⟩ (.node 12242 ⟨2, [(2, 1), (6, 2), (2, 2)], 10, 4, 4, 12, 1, [(3, 1), (5, 1), (4, 2)]⟩ (.node 12224 ⟨2, [(2, 1), (6, 1), (2, 2)], 10, 4, 4, 11, 1, [(3, 1), (5, 2), (3, 2)]⟩ .leaf .leaf) .leaf) (.node 12335 ⟨2, [(2, 2), (2, 1), (3, 2)], 7, 4, 4, 9, 1, [(5, 1), (2, 1), (2, 2)]⟩ .leaf .leaf)) (.node 12344 ⟨2, [(2, 2), (2, 1), (6, 2)], 10, 4, 4, 12, 1, [(5, 1), (5, 1), (2, 2)]⟩ (.node 12341 ⟨2, [(2, 2), (2, 1), (5, 2)], 9, 4, 4, 11, 1, [(5, 1), (4, 1), (2, 2)]⟩ .leaf .leaf) (.node 12350 ⟨2, [(2, 2), (2, 2), (2, 2)], 6, 4, 2, 8, 1, [(7, 2)]⟩ .leaf .leaf))) (.node 12386 ⟨2, [(2, 2), (3, 1), (2, 2)], 7, 4, 4, 8, 1, [(4, 1), (2, 2), (2, 2)]⟩ (.node 12359 ⟨2, [(2, 2), (2, 2), (5, 2)], 9, 4, 4, 11, 1, [(6, 2), (3, 1), (2, 2)]⟩ (.node 12356 ⟨2, [(2, 2), (2, 2), (4, 2)], 8, 4, 4, 10, 1, [(6, 2), (2, 1), (2, 2)]⟩ .leaf .leaf) (.node 12362 ⟨2, [(2, 2), (2, 2), (6, 2)], 10, 4, 4, 12, 1, [(6, 2), (4, 1), (2, 2)]⟩ .leaf .leaf)) (.node 12407 ⟨2, [(2, 2), (3, 2), (3, 2)], 8, 4, 4, 10, 1, [(4, 1), (3, 1), (3, 2)]⟩ (.node 12404 ⟨2, [(2, 2), (3, 2), (2, 2)], 7, 4, 3, 9, 1, [(4, 1), (5, 2)]⟩ .leaf .leaf) (.node 12440 ⟨2, [(2, 2), (4, 1), (2, 2)], 8, 4, 4, 9, 1, [(4, 2), (2, 2), (3, 2)]⟩ .leaf .leaf)))) (.node 13325 ⟨2, [(3, 2), (2, 2), (3, 2)], 8, 4, 4, 10, 1, [(2, 1), (5, 1), (3, 2)]⟩ (.node 12566 ⟨2, [(2, 2), (6, 2), (2, 2)], 10, 4, 4, 12, 1, [(4, 2), (4, 1), (4, 2)]⟩ (.node 12512 ⟨2, [(2, 2), (5, 2), (2, 2)], 9, 4, 4, 11, 1, [(4, 2), (3, 1), (4, 2)]⟩ (.node 12494 ⟨2, [(2, 2), (5, 1), (2, 2)], 9, 4, 4, 10, 1, [(4, 2), (3, 2), (3, 2)]⟩ .leaf .leaf) (.node 12548 ⟨2, [(2, 2), (6, 1), (2, 2)], 10, 4, 4, 11, 1, [(4, 2), (4, 2), (3, 2)]⟩ .leaf .leaf)) (.node 13304 ⟨2, [(3, 2), (2, 1), (2, 2)], 7, 4, 4, 8, 1, [(2, 1), (4, 2), (2, 2)]⟩ (.node 12980 ⟨2, [(3, 1), (2, 1), (2, 2)], 7, 4, 4, 8, 1, [(2, 1), (2, 2), (4, 2)]⟩ .leaf .leaf) (.node 13322 ⟨2, [(3, 2), (2, 2), (2, 2)], 7, 4, 3, 9, 1, [(2, 1), (7, 2)]⟩ .leaf .leaf))) (.node 14924 ⟨2, [(5, 1), (2, 1), (2, 2)], 9, 4, 4, 10, 1, [(2, 2), (3, 2), (5, 2)]⟩ (.node 13952 ⟨2, [(4, 1), (2, 1), (2, 2)], 8, 4, 4, 9, 1, [(2, 2), (2, 2), (5, 2)]⟩ (.node 13376 ⟨2, [(3, 2), (3, 2), (2, 2)], 8, 4, 4, 10, 1, [(2, 1), (3, 1), (5, 2)]⟩ .leaf .leaf) (.node 14294 ⟨2, [(4, 2), (2, 2), (2, 2)], 8, 4, 4, 10, 1, [(2, 2), (2, 1), (6, 2)]⟩ .leaf .leaf)) (.node 15896 ⟨2, [(6, 1), (2, 1), (2, 2)], 10, 4, 4, 11, 1, [(2, 2), (4, 2), (5, 2)]⟩ (.node 15266 ⟨2, [(5, 2), (2, 2), (2, 2)], 9, 4, 4, 11, 1, [(2, 2), (3, 1), (6, 2)]⟩ .leaf .leaf) (.node 16238 ⟨2, [(6, 2), (2, 2), (2, 2)], 10, 4, 4, 12, 1, [(2, 2), (4, 1), (6, 2)]⟩ .leaf .leaf)))))))

private theorem wnaf4W3_max_ok : wnaf4W3Tree.maxLe 60 = true := by exact rfl
private theorem wnaf4W3_up_ok : wAllUpOkNat 4 3 12 wnaf4W3UpReg wnaf4W3UpTop = true := by exact rfl
private theorem wnaf4W3_root_m1 : checkWnafRec 4 3 12 wnaf4W3Tree wnaf4W3UpReg wnaf4W3UpTop 3 4 false true 1 0 1 = true := by exact rfl
private theorem wnaf4W3_root_p1 : checkWnafRec 4 3 12 wnaf4W3Tree wnaf4W3UpReg wnaf4W3UpTop 3 5 true false 1 0 1 = true := by exact rfl
private theorem wnaf4W3_root_m3 : checkWnafRec 4 3 12 wnaf4W3Tree wnaf4W3UpReg wnaf4W3UpTop 3 3 false true 3 0 1 = true := by exact rfl
private theorem wnaf4W3_root_p3 : checkWnafRec 4 3 12 wnaf4W3Tree wnaf4W3UpReg wnaf4W3UpTop 3 6 true false 3 0 1 = true := by exact rfl
private theorem wnaf4W3_root_m5 : checkWnafRec 4 3 12 wnaf4W3Tree wnaf4W3UpReg wnaf4W3UpTop 3 2 false true 5 0 1 = true := by exact rfl
private theorem wnaf4W3_root_p5 : checkWnafRec 4 3 12 wnaf4W3Tree wnaf4W3UpReg wnaf4W3UpTop 3 7 true false 5 0 1 = true := by exact rfl
private theorem wnaf4W3_root_m7 : checkWnafRec 4 3 12 wnaf4W3Tree wnaf4W3UpReg wnaf4W3UpTop 3 1 false true 7 0 1 = true := by exact rfl
private theorem wnaf4W3_root_p7 : checkWnafRec 4 3 12 wnaf4W3Tree wnaf4W3UpReg wnaf4W3UpTop 3 8 true false 7 0 1 = true := by exact rfl

private theorem wnaf4W3_roots_ok :
    wCheckAllDig 4 (fun e₀ neg mag => checkWnafRec 4 3 12 wnaf4W3Tree wnaf4W3UpReg wnaf4W3UpTop 3 e₀ (!neg) neg mag 0 1) = true := by
  unfold wCheckAllDig
  refine checkRange_of_forall fun i _ hhi => ?_
  match i with
  | 0 => exact Bool.and_eq_true_iff.mpr ⟨wnaf4W3_root_m1, wnaf4W3_root_p1⟩
  | 1 => exact Bool.and_eq_true_iff.mpr ⟨wnaf4W3_root_m3, wnaf4W3_root_p3⟩
  | 2 => exact Bool.and_eq_true_iff.mpr ⟨wnaf4W3_root_m5, wnaf4W3_root_p5⟩
  | 3 => exact Bool.and_eq_true_iff.mpr ⟨wnaf4W3_root_m7, wnaf4W3_root_p7⟩
  | _ + 4 => omega

/-- **EXACT SHARP CAP-TRANSITION PHASE BOUNDARY THEOREM (`wNAF_4 W ≤ 3`)**:
NO strict Lyapunov rank function exists at `C = 10` OR `C = 11` (obstructed by the `29`-integer `1,729 → 2,051`
cycle!), whereas at `C = 12` (`> 11`) a bounded (`≤ 60`) strict ZERO-`v`-cap rank function EXISTS! -/
theorem wnaf4_w3_exact_cap_phase_transition :
    ¬ HasStrictRank 4 3 10 ∧ ¬ HasStrictRank 4 3 11 ∧ HasBoundedStrictRank 4 3 12 60 :=
  ⟨wnaf_universal_29_cycle_cap_obstructions.1,
   wnaf_universal_29_cycle_cap_obstructions.2.1,
   hasBoundedStrictRank_of_step (by decide) (by decide) wnaf4W3_max_ok
     (checkWnafRec_all_sound (by decide) (by decide) (by decide) wnaf4W3_up_ok wnaf4W3_roots_ok)⟩

/-- **ZERO-`v`-Cap Forward `wNAF_4 W ≤ 3` (`C = 12`, `4,704` BST Nodes, `max = 60`) Global All-Orbit Escape**:
For EVERY odd integer `x > 1` (`∀ v_j ≥ 1`, ZERO `v` cap!), within `≤ 61` odd Syracuse steps the orbit
MUST hit `1` OR attain `wnafWeight 4 ≥ 4`! -/
theorem wnaf4_w3_zero_vcap_global_escape {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 61, syracuseIter i x = 1 ∨ 4 ≤ wnafWeight 4 (syracuseIter i x : ℤ) :=
  wnaf_fwd_escape_of_step (w := 4) (C := 12) (W := 3) (M := 60)
    (by decide) (by decide) wnaf4W3_max_ok
    (checkWnafRec_all_sound (by decide) (by decide) (by decide) wnaf4W3_up_ok wnaf4W3_roots_ok) hodd hgt

/-- **Unconditional ZERO-`v`-Cap ALL-`K` Nontrivial Cycle `wNAF_4` Weight-`4` Rigidity (`∀ K ≥ 1`)**:
EVERY nontrivial `3x + 1` cycle (ZERO `v` cap, ZERO valley sieves, ZERO Baker/Rhin/PNT!) MUST attain `wnafWeight 4 ≥ 4`! -/
theorem wnaf4_w3_all_K_cycle_rigidity {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 4 ≤ wnafWeight 4 (syracuseIter j n₀ : ℤ) :=
  all_K_cycle_of_wnaf_escape (w := 4) (W := 3) (M := 60)
    (fun _ h1 h2 => wnaf4_w3_zero_vcap_global_escape h1 h2) hodd hgt hK hcyc

-- === Dual-Direction Exact Minimax Witnesses for `wNAF_4 W ≤ 3`: `8,705` (`3 ∤ x`) & `34,821` (`3 ∣ x`) → `1` in `61` Steps! ===

private def checkW4W3Stay : ℕ → ℕ → Bool
  | 0, x => x == 1
  | k + 1, x => decide (1 < x) && decide (wnafWeightNatAux 8 16 x x ≤ 3) && checkW4W3Stay k (syracuseStep x)

private theorem checkW4W3Stay_sound :
    ∀ (k x : ℕ), checkW4W3Stay k x = true →
      syracuseIter k x = 1 ∧ ∀ i < k, 1 < syracuseIter i x ∧ wnafWeight 4 (syracuseIter i x : ℤ) ≤ 3 := by
  intro k; induction k with
  | zero => intro x h; simp only [checkW4W3Stay, beq_iff_eq] at h; exact ⟨h, fun i hi => by omega⟩
  | succ k ih =>
    intro x h
    simp only [checkW4W3Stay, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := ih (syracuseStep x) h.2
    have hstep_eq : ∀ j, syracuseIter (j + 1) x = syracuseIter j (syracuseStep x) := fun j => by
      rw [syracuseIter_add j 1 x]; rfl
    refine ⟨by rw [hstep_eq k]; exact h1, ?_⟩
    intro i hi
    cases i with
    | zero =>
      have hweq := wnafWeightNatAux_eq (by decide : 2 ≤ 4) x x
      exact ⟨h.1.1, by change wnafWeightAux 4 x (x : ℤ) ≤ 3; rw [← hweq]; exact h.1.2⟩
    | succ j => rw [hstep_eq j]; exact h2 j (by omega)

private theorem wnaf4W3_stay_8705_ok : checkW4W3Stay 61 8705 = true := by exact rfl
private theorem wnaf4W3_stay_34821_ok : checkW4W3Stay 61 34821 = true := by exact rfl

/-- **Dual-Direction Exact Attained Minimax Witnesses (`8,705` & `34,821` → `1` in `61` Steps!)**:
BOTH `8,705` (`3 ∤ x`) AND `34,821 = 5 + 2^11 + 2^15` (`3 ∣ x`, simultaneously the exact `61`-step witness
of `64`-bit backward `tNAF_4 W ≤ 2`!) stay in `wNAF_4 W ≤ 3` for ALL `61` indices `0..60` and land on `1`! -/
theorem wnaf4_w3_exact_minimax_61_at_8705_and_34821 :
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 61, syracuseIter i x = 1 ∨ 4 ≤ wnafWeight 4 (syracuseIter i x : ℤ)) ∧
    (∀ B < 61, ¬ (∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 →
      ∃ i ≤ B, syracuseIter i x = 1 ∨ 4 ≤ wnafWeight 4 (syracuseIter i x : ℤ))) ∧
    (syracuseIter 61 8705 = 1 ∧ 8705 % 3 ≠ 0 ∧ ∀ i < 61, 1 < syracuseIter i 8705 ∧ wnafWeight 4 (syracuseIter i 8705 : ℤ) ≤ 3) ∧
    (syracuseIter 61 34821 = 1 ∧ ∀ i < 61, 1 < syracuseIter i 34821 ∧ wnafWeight 4 (syracuseIter i 34821 : ℤ) ≤ 3) := by
  have h8705 := checkW4W3Stay_sound 61 8705 wnaf4W3_stay_8705_ok
  have h34821 := checkW4W3Stay_sound 61 34821 wnaf4W3_stay_34821_ok
  refine ⟨fun _ h1 h2 => wnaf4_w3_zero_vcap_global_escape h1 h2, ?_, ⟨h8705.1, by decide, h8705.2⟩, h34821⟩
  intro B hB hall
  obtain ⟨i, hiB, hres⟩ := hall 8705 (by decide) (by decide) (by decide)
  obtain ⟨hgt_i, hwt_i⟩ := h8705.2 i (by omega)
  rcases hres with h1 | h4 <;> omega

-- === §5. Sharp Cap-Tightening on ZERO-`v`-Cap Weight-`5` Canonical NAF (`wNAF_2 W ≤ 5`, `C = 7`, `2,870` Nodes, `max = 34` → EXACT MINIMAX `= 35`!) ===

private def checkWnafRecChild2 (tree : RankBst) (upReg upTop : WUpBst)
    (curKey : ℕ) (neg : Bool) (g e : ℕ) (dneg : Bool) : Bool :=
  let nxt := snAdd neg 1 dneg (2 ^ g)
  checkWnafRec 2 5 7 tree upReg upTop 4 (keyWStep 2 7 curKey g e) (!dneg) nxt.1 nxt.2 g 2

private def checkWnafRecW2Ge2 (tree : RankBst) (upReg upTop : WUpBst)
    (curKey : ℕ) (neg : Bool) : Bool :=
  match upReg, upTop with
  | .leaf, .leaf => true
  | _, _ => checkWnafChunksNat 2 5 7 tree upReg upTop curKey 1
      (if neg then 1 else 2) 1 0 (if neg then 1 else 2) 0 4

private theorem checkWnafRec_w2W5_root_of_children (tree : RankBst) (upReg upTop : WUpBst)
    (curKey : ℕ) (lastPos neg : Bool)
    (hmag : (lastPos = false ∧ neg = true) ∨ (lastPos = true ∧ neg = false))
    (hge2 : checkWnafRecW2Ge2 tree upReg upTop curKey neg = true)
    (h2m : checkWnafRecChild2 tree upReg upTop curKey neg 2 1 true = true)
    (h2p : checkWnafRecChild2 tree upReg upTop curKey neg 2 2 false = true)
    (h3m : checkWnafRecChild2 tree upReg upTop curKey neg 3 1 true = true)
    (h3p : checkWnafRecChild2 tree upReg upTop curKey neg 3 2 false = true)
    (h4m : checkWnafRecChild2 tree upReg upTop curKey neg 4 1 true = true)
    (h4p : checkWnafRecChild2 tree upReg upTop curKey neg 4 2 false = true)
    (h5m : checkWnafRecChild2 tree upReg upTop curKey neg 5 1 true = true)
    (h5p : checkWnafRecChild2 tree upReg upTop curKey neg 5 2 false = true)
    (h6m : checkWnafRecChild2 tree upReg upTop curKey neg 6 1 true = true)
    (h6p : checkWnafRecChild2 tree upReg upTop curKey neg 6 2 false = true) :
    checkWnafRec 2 5 7 tree upReg upTop 5 curKey lastPos neg 1 0 1 = true := by
  have heq : ∀ (lp ng : Bool), (lp = false ∧ ng = true) ∨ (lp = true ∧ ng = false) →
      checkWnafRec 2 5 7 tree upReg upTop 5 curKey lp ng 1 0 1 =
      ((true && checkWnafRecW2Ge2 tree upReg upTop curKey ng) &&
      (((checkWnafRecChild2 tree upReg upTop curKey ng 2 1 true &&
         checkWnafRecChild2 tree upReg upTop curKey ng 2 2 false) && true) &&
       (((checkWnafRecChild2 tree upReg upTop curKey ng 3 1 true &&
          checkWnafRecChild2 tree upReg upTop curKey ng 3 2 false) && true) &&
        (((checkWnafRecChild2 tree upReg upTop curKey ng 4 1 true &&
           checkWnafRecChild2 tree upReg upTop curKey ng 4 2 false) && true) &&
         (((checkWnafRecChild2 tree upReg upTop curKey ng 5 1 true &&
            checkWnafRecChild2 tree upReg upTop curKey ng 5 2 false) && true) &&
          (((checkWnafRecChild2 tree upReg upTop curKey ng 6 1 true &&
             checkWnafRecChild2 tree upReg upTop curKey ng 6 2 false) && true) && true)))))) := by
    intro lp ng h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases upReg <;> cases upTop <;> rfl
  rw [heq lastPos neg hmag, hge2, h2m, h2p, h3m, h3p, h4m, h4p, h5m, h5p, h6m, h6p]; rfl

private theorem wnaf2W5_max_ok : wnaf2W5Tree.maxLe 34 = true := by exact rfl
private theorem wnaf2W5_up_ok : wAllUpOkNat 2 5 7 wnaf2W5UpReg wnaf2W5UpTop = true := by exact rfl
private theorem wnaf2W5_m1_ge2 : checkWnafRecW2Ge2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 1 true = true := by exact rfl
private theorem wnaf2W5_m1_2m : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 1 true 2 1 true = true := by exact rfl
private theorem wnaf2W5_m1_2p : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 1 true 2 2 false = true := by exact rfl
private theorem wnaf2W5_m1_3m : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 1 true 3 1 true = true := by exact rfl
private theorem wnaf2W5_m1_3p : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 1 true 3 2 false = true := by exact rfl
private theorem wnaf2W5_m1_4m : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 1 true 4 1 true = true := by exact rfl
private theorem wnaf2W5_m1_4p : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 1 true 4 2 false = true := by exact rfl
private theorem wnaf2W5_m1_5m : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 1 true 5 1 true = true := by exact rfl
private theorem wnaf2W5_m1_5p : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 1 true 5 2 false = true := by exact rfl
private theorem wnaf2W5_m1_6m : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 1 true 6 1 true = true := by exact rfl
private theorem wnaf2W5_m1_6p : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 1 true 6 2 false = true := by exact rfl
private theorem wnaf2W5_root_m1 : checkWnafRec 2 5 7 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 5 1 false true 1 0 1 = true :=
  checkWnafRec_w2W5_root_of_children _ _ _ 1 false true (Or.inl ⟨rfl, rfl⟩)
    wnaf2W5_m1_ge2 wnaf2W5_m1_2m wnaf2W5_m1_2p wnaf2W5_m1_3m wnaf2W5_m1_3p
    wnaf2W5_m1_4m wnaf2W5_m1_4p wnaf2W5_m1_5m wnaf2W5_m1_5p wnaf2W5_m1_6m wnaf2W5_m1_6p
private theorem wnaf2W5_p1_ge2 : checkWnafRecW2Ge2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 2 false = true := by exact rfl
private theorem wnaf2W5_p1_2m : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 2 false 2 1 true = true := by exact rfl
private theorem wnaf2W5_p1_2p : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 2 false 2 2 false = true := by exact rfl
private theorem wnaf2W5_p1_3m : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 2 false 3 1 true = true := by exact rfl
private theorem wnaf2W5_p1_3p : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 2 false 3 2 false = true := by exact rfl
private theorem wnaf2W5_p1_4m : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 2 false 4 1 true = true := by exact rfl
private theorem wnaf2W5_p1_4p : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 2 false 4 2 false = true := by exact rfl
private theorem wnaf2W5_p1_5m : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 2 false 5 1 true = true := by exact rfl
private theorem wnaf2W5_p1_5p : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 2 false 5 2 false = true := by exact rfl
private theorem wnaf2W5_p1_6m : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 2 false 6 1 true = true := by exact rfl
private theorem wnaf2W5_p1_6p : checkWnafRecChild2 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 2 false 6 2 false = true := by exact rfl
private theorem wnaf2W5_root_p1 : checkWnafRec 2 5 7 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 5 2 true false 1 0 1 = true :=
  checkWnafRec_w2W5_root_of_children _ _ _ 2 true false (Or.inr ⟨rfl, rfl⟩)
    wnaf2W5_p1_ge2 wnaf2W5_p1_2m wnaf2W5_p1_2p wnaf2W5_p1_3m wnaf2W5_p1_3p
    wnaf2W5_p1_4m wnaf2W5_p1_4p wnaf2W5_p1_5m wnaf2W5_p1_5p wnaf2W5_p1_6m wnaf2W5_p1_6p

private theorem wnaf2W5_roots_ok :
    wCheckAllDig 2 (fun e₀ neg mag => checkWnafRec 2 5 7 wnaf2W5Tree wnaf2W5UpReg wnaf2W5UpTop 5 e₀ (!neg) neg mag 0 1) = true := by
  unfold wCheckAllDig
  refine checkRange_of_forall fun i _ hhi => ?_
  have hi0 : i = 0 := by omega
  subst hi0
  exact Bool.and_eq_true_iff.mpr ⟨wnaf2W5_root_m1, wnaf2W5_root_p1⟩

/-- **ZERO-`v`-Cap Weight-`5` Canonical NAF (`wNAF_2 W ≤ 5`, `C = 7`, `2,870` BST Nodes, `max = 34`) Sharp Global Escape (`≤ 35` Steps!)**:
Tightens `C = 6`'s `54`-step bound all the way down to the EXACT sharp minimax `35`! -/
theorem wnaf2_w5_zero_vcap_global_escape {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 35, syracuseIter i x = 1 ∨ 6 ≤ wnafWeight 2 (syracuseIter i x : ℤ) :=
  wnaf_fwd_escape_of_step (w := 2) (C := 7) (W := 5) (M := 34)
    (by decide) (by decide) wnaf2W5_max_ok
    (checkWnafRec_all_sound (by decide) (by decide) (by decide) wnaf2W5_up_ok wnaf2W5_roots_ok) hodd hgt

/-- **Unconditional ZERO-`v`-Cap ALL-`K` Canonical NAF Weight-`6` Cycle Rigidity (`∀ K ≥ 1`)**! -/
theorem wnaf2_w5_all_K_cycle_rigidity {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 6 ≤ wnafWeight 2 (syracuseIter j n₀ : ℤ) :=
  all_K_cycle_of_wnaf_escape (w := 2) (W := 5) (M := 34)
    (fun _ h1 h2 => wnaf2_w5_zero_vcap_global_escape h1 h2) hodd hgt hK hcyc

private def checkW2W5Stay : ℕ → ℕ → Bool
  | 0, x => decide (6 ≤ wnafWeightNatAux 2 4 x x)
  | k + 1, x => decide (1 < x) && decide (wnafWeightNatAux 2 4 x x ≤ 5) && checkW2W5Stay k (syracuseStep x)

private theorem checkW2W5Stay_sound :
    ∀ (k x : ℕ), checkW2W5Stay k x = true →
      6 ≤ wnafWeight 2 (syracuseIter k x : ℤ) ∧ ∀ i < k, 1 < syracuseIter i x ∧ wnafWeight 2 (syracuseIter i x : ℤ) ≤ 5 := by
  intro k; induction k with
  | zero =>
    intro x h; simp only [checkW2W5Stay, decide_eq_true_eq] at h
    have hweq := wnafWeightNatAux_eq (by decide : 2 ≤ 2) x x
    exact ⟨by change 6 ≤ wnafWeightAux 2 x (x : ℤ); rw [← hweq]; exact h, fun i hi => by omega⟩
  | succ k ih =>
    intro x h
    simp only [checkW2W5Stay, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := ih (syracuseStep x) h.2
    have hstep_eq : ∀ j, syracuseIter (j + 1) x = syracuseIter j (syracuseStep x) := fun j => by
      rw [syracuseIter_add j 1 x]; rfl
    refine ⟨by rw [hstep_eq k]; exact h1, ?_⟩
    intro i hi
    cases i with
    | zero =>
      have hweq := wnafWeightNatAux_eq (by decide : 2 ≤ 2) x x
      exact ⟨h.1.1, by change wnafWeightAux 2 x (x : ℤ) ≤ 5; rw [← hweq]; exact h.1.2⟩
    | succ j => rw [hstep_eq j]; exact h2 j (by omega)

private theorem wnaf2W5_stay_1113_ok : checkW2W5Stay 35 1113 = true := by exact rfl
private theorem wnaf2W5_stay_2225_ok : checkW2W5Stay 35 2225 = true := by exact rfl

/-- **EXACT ATTAINED MINIMAX ESCAPE TIME `= 35` FOR WEIGHT-`5` CANONICAL NAF (`1,113` & `2,225` → `1,619` [`W = 6`])**:
`35` is the EXACT sharp minimax escape time of `{x > 1 odd : wnafWeight 2 x ≤ 5}` over BOTH all odd `x > 1`
AND `3`-coprime odd `x > 1`, attained at `1,113` (`3 ∣ x`) AND `2,225` (`3 ∤ x`)! -/
theorem wnaf2_w5_exact_minimax_35_at_1113_and_2225 :
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 35, syracuseIter i x = 1 ∨ 6 ≤ wnafWeight 2 (syracuseIter i x : ℤ)) ∧
    (∀ B < 35, ¬ (∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 →
      ∃ i ≤ B, syracuseIter i x = 1 ∨ 6 ≤ wnafWeight 2 (syracuseIter i x : ℤ))) ∧
    (syracuseIter 35 1113 = 1619 ∧ 6 ≤ wnafWeight 2 (syracuseIter 35 1113 : ℤ) ∧
      ∀ i < 35, 1 < syracuseIter i 1113 ∧ wnafWeight 2 (syracuseIter i 1113 : ℤ) ≤ 5) ∧
    (syracuseIter 35 2225 = 1619 ∧ 2225 % 3 ≠ 0 ∧ 6 ≤ wnafWeight 2 (syracuseIter 35 2225 : ℤ) ∧
      ∀ i < 35, 1 < syracuseIter i 2225 ∧ wnafWeight 2 (syracuseIter i 2225 : ℤ) ≤ 5) := by
  have h1113 := checkW2W5Stay_sound 35 1113 wnaf2W5_stay_1113_ok
  have h2225 := checkW2W5Stay_sound 35 2225 wnaf2W5_stay_2225_ok
  refine ⟨fun _ h1 h2 => wnaf2_w5_zero_vcap_global_escape h1 h2, ?_,
    ⟨by decide, h1113.1, h1113.2⟩, ⟨by decide, by decide, h2225.1, h2225.2⟩⟩
  intro B hB hall
  obtain ⟨i, hiB, hres⟩ := hall 2225 (by decide) (by decide) (by decide)
  obtain ⟨hgt_i, hwt_i⟩ := h2225.2 i (by omega)
  rcases hres with h1 | h6 <;> omega

/-- **Global Minimum Signed-Binary Weight-`5` Sharp Escape (`≤ 35` Steps across ALL `{-1, 0, +1}` Expansions!)**:
Via `wnafWeight_two_min_signed_binary`, within `≤ 35` odd Syracuse steps EVERY odd `x > 1` hits `1` OR reaches
an iterate requiring `≥ 6` nonzero digits in EVERY arbitrary `{-1, 0, +1}` signed-binary representation! -/
theorem global_min_signed_binary_w5_sharp_35 {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 35, syracuseIter i x = 1 ∨
      ∀ L : List ℤ, (∀ d ∈ L, d = -1 ∨ d = 0 ∨ d = 1) → evalSignedBin L = (syracuseIter i x : ℤ) →
        6 ≤ signedBinWeight L := by
  obtain ⟨i, hi, hres⟩ := wnaf2_w5_zero_vcap_global_escape hodd hgt
  refine ⟨i, hi, hres.imp_right fun h6 L hL hev => ?_⟩
  have := wnafWeight_two_min_signed_binary L hL
  rw [hev] at this; omega

end CapTransitionAndTwoZeroVCapFrontiers

/-! ## §6. Mandatory Double Brutal Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone -/

section DoubleFalsificationAndCapstone

/-- `3x - 1` Syracuse odd step `stripTwos (3 * n - 1)`. -/
def syracuseMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)

/-- **Mandatory Falsification 1 (`3x - 1` Sign-Specificity for BOTH `wNAF_4 W ≤ 3` & `wNAF_2 W ≤ 5`)**:
ALL NINE elements of BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` satisfy
BOTH `wnafWeight 4 ≤ 2 ≤ 3` AND `wnafWeight 2 ≤ 4 ≤ 5` (attaining `wnafWeight 4 91 = 2`, `wnafWeight 2 91 = 4`)! -/
theorem falsification_three_x_minus_one_wave24_breaks :
    (syracuseMinusStep 5 = 7 ∧ syracuseMinusStep 7 = 5 ∧
      ([5, 7].all fun n => wnafWeight 4 (n : ℤ) ≤ 3 && wnafWeight 2 (n : ℤ) ≤ 5) = true) ∧
    (syracuseMinusStep 17 = 25 ∧ syracuseMinusStep 25 = 37 ∧ syracuseMinusStep 37 = 55 ∧
      syracuseMinusStep 55 = 41 ∧ syracuseMinusStep 41 = 61 ∧ syracuseMinusStep 61 = 91 ∧
      syracuseMinusStep 91 = 17 ∧ wnafWeight 4 (91 : ℤ) = 2 ∧ wnafWeight 2 (91 : ℤ) = 4 ∧
      ([17, 25, 37, 55, 41, 61, 91].all fun n => wnafWeight 4 (n : ℤ) ≤ 3 && wnafWeight 2 (n : ℤ) ≤ 5) = true) := by
  decide

/-- **Mandatory Falsification 2 (`ℤ_{(2)}` Rational `3x + 1` Integrality Separation)**:
Explicit primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` (`K = 2, D = 7`) and
`283/13 → ... → 283/13` (`K = 5, D = 13`) confirm `ℕ`-integrality is strictly load-bearing! -/
theorem falsification_z2_integrality_separation_wave24 :
    (2 ^ 4 - 3 ^ 2 = 7 ∧ Nat.gcd 5 7 = 1 ∧ ¬ (7 ∣ 5) ∧
      3 * 5 + 7 = 2 ^ 1 * 11 ∧ 3 * 11 + 7 = 2 ^ 3 * 5) ∧
    (2 ^ 8 - 3 ^ 5 = 13 ∧ Nat.gcd 283 13 = 1 ∧ ¬ (13 ∣ 283) ∧
      3 * 283 + 13 = 2 ^ 1 * 431 ∧ 3 * 431 + 13 = 2 ^ 1 * 653 ∧
      3 * 653 + 13 = 2 ^ 2 * 493 ∧ 3 * 493 + 13 = 2 ^ 2 * 373 ∧
      3 * 373 + 13 = 2 ^ 2 * 283) := by
  decide

/-- **Phase 25 Pillar 2 Wave 24 Master Capstone**:
Unifies (1) the Exact Sharp `2w + 1` Weight-`≤ 2` `3x`-No-Splitting Law (`∀ w ≥ 2`),
(2) the Exact Cap-Transition Phase Boundary on `wNAF_4 W ≤ 3` (`¬ HasStrictRank` at `C = 10, 11` vs
`HasBoundedStrictRank 4 3 12 60` + Exact Minimax `= 61 @ 8,705 & 34,821 → 1` + ALL-`K` `wNAF_4 ≥ 4` Rigidity!),
AND (3) ZERO-`v`-Cap Weight-`5` Canonical NAF Exact Minimax `= 35 @ 1,113 & 2,225` + ALL-`K` `wNAF_2 ≥ 6` Rigidity! -/
theorem universal_forward_wnaf_cap_transition_and_exact_minimax_master :
    (∀ w ≥ 2, 3 * ((2 ^ (2 * w) - 1) / 3) = 2 ^ (2 * w) - 1 ∧
      wnafWeight w ((((2 ^ (2 * w) - 1) / 3 : ℕ) : ℤ)) = 2 ∧
      wnafEncode w (2 * w) ((3 * ((2 ^ (2 * w) - 1) / 3) : ℕ) : ℤ) = (-1, [(2 * w, 1)])) ∧
    (¬ HasStrictRank 4 3 10 ∧ ¬ HasStrictRank 4 3 11 ∧ HasBoundedStrictRank 4 3 12 60) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 61, syracuseIter i x = 1 ∨ 4 ≤ wnafWeight 4 (syracuseIter i x : ℤ)) ∧
    (∀ B < 61, ¬ (∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 →
      ∃ i ≤ B, syracuseIter i x = 1 ∨ 4 ≤ wnafWeight 4 (syracuseIter i x : ℤ))) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 35, syracuseIter i x = 1 ∨ 6 ≤ wnafWeight 2 (syracuseIter i x : ℤ)) ∧
    (∀ B < 35, ¬ (∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 →
      ∃ i ≤ B, syracuseIter i x = 1 ∨ 6 ≤ wnafWeight 2 (syracuseIter i x : ℤ))) ∧
    (∀ K n₀, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∃ j < K, 4 ≤ wnafWeight 4 (syracuseIter j n₀ : ℤ)) ∧
      (∃ j < K, 6 ≤ wnafWeight 2 (syracuseIter j n₀ : ℤ))) :=
  ⟨fun _ hw => wnaf_mul3_weight_le_two_sharp_2w hw,
   wnaf4_w3_exact_cap_phase_transition,
   wnaf4_w3_exact_minimax_61_at_8705_and_34821.1,
   wnaf4_w3_exact_minimax_61_at_8705_and_34821.2.1,
   wnaf2_w5_exact_minimax_35_at_1113_and_2225.1,
   wnaf2_w5_exact_minimax_35_at_1113_and_2225.2.1,
   fun _ _ h1 h2 hK hcyc =>
     ⟨wnaf4_w3_all_K_cycle_rigidity h1 h2 hK hcyc, wnaf2_w5_all_K_cycle_rigidity h1 h2 hK hcyc⟩⟩

end DoubleFalsificationAndCapstone

end UniversalForwardWNAFCapTransitionStrictDAG

end
