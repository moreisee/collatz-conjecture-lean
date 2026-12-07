module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.ModEq

/-!
# Phase 25 Pillar 2 Wave 23: ZERO-`v`-Cap Forward `wNAF_8` (`W ≤ 2`, `Pack16` 3,590-Bucket BST for 36,399 Nodes, `max = 71`) Heptad Exact Attained Minimax (`= 72` at `12,699` & `6` Twins Hitting `1`), Early Carry-Isolation `O(1)` Fast Path, & Infinite Mersenne/Fermat `Ω(w)` Families (`∀ K ≥ 1`, ZERO Sieves, ZERO Baker, ZERO PNT)

This standalone pure-theory module breaks through the width-`8` (`2^8 = 256`, `128` signed odd digits
`{±1, ±3, ..., ±127}`) ZERO-`v`-cap (`∀ v_j ≥ 1`, ALL-`K`) Forward `w`-NAF strict-DAG barrier with TWO
new algorithmic breakthroughs and FOUR flagship theorems:

1. **Algorithmic Breakthroughs (`Pack16` `RankPackBst` + Exact Early Carry-Isolation `O(1)` Fast Path)**:
   - **`RankPackBst` (`Pack16` radix-`128` bit-packed balanced BST)**: Packs `16` `7`-bit ranks into
     each pure-`ℕ` bucket (`pow128 (k % 16)`), compressing ALL **`36,399`** nonzero rank nodes
     (`41,313` edges, `max = 71`) into ONLY **`3,590`** BST buckets (`10.1×` compression, pure kernel arithmetic!).
   - **Exact Early Carry-Isolation `O(1)` Fast Path (`checkWnafTwoRowNat`)**: For `x = d₀ + d₁ · 2^g`,
     carry isolation ALREADY holds for EVERY `g ∈ [v₀ + wnafTop w bOut + w .. C - 1]` (not just `g = C`!),
     replacing `67%` of direct `syracuseStep + wKeyPosOdd` calls (`81,920 → 27,072`, `3.03×` fewer!)
     with exact `O(1)` `RankPackBst` lookups!
2. **ZERO-`v`-Cap World Record `wNAF_8 W ≤ 2` (`max = 71`) & HEPTAD EXACT ATTAINED MINIMAX `= 72`**:
   - **Global All-Orbit Escape (`wnaf8_weight_le_two_global_all_orbit_escape`)**: For EVERY odd integer
     `x > 1` (`∀ v_j ≥ 1`, ZERO `v` cap!), within `≤ 72` odd Syracuse steps the orbit hits `1` or reaches
     `wnafWeight 8 ≥ 3`!
   - **ALL-`K` Nontrivial Cycle Rigidity (`wnaf8_all_K_cycle_max_weight_ge_three`)**: EVERY nontrivial
     `3x + 1` cycle (`∀ K ≥ 1`, ZERO `v` cap, ZERO valley sieves, ZERO Baker/Rhin/PNT!) MUST attain
     `wnafWeight 8 ≥ 3`!
   - **Heptad Exact Minimax Witnesses (`wnaf8_heptad_minimax_witnesses_72`)**: SEVEN distinct odd integers
     — **`12,699`** (`3 ∣ x`, smallest!), **`25,401`**, **`25,569`**, AND four `3`-coprime witnesses
     **`50,797`**, **`51,139`**, **`102,277`**, **`102,289`** — ALL stay strictly in
     `{x > 1 : wnafWeight 8 x ≤ 2}` for ALL `72` indices `i = 0 .. 71` and land on **`1`** on step `72`!
   - **Exact Attained Minimax Equality (`wnaf8_exact_minimax_escape_time_eq_72`)**: `72` is the EXACT
     sharp minimax escape time over BOTH all odd `x > 1` AND all `3`-coprime odd `x > 1`!
3. **Universal `∀ w ≥ 2` Infinite Mersenne (`v = 1`) & Fermat (`v = 2`) `Ω(w)` Lower-Bound Families**:
   - Proves exact closed-form Syracuse orbits for BOTH scaled families:
     `syracuseIter j (a · 2^m - 1) = (a · 3^j) · 2^(m - j) - 1` (`v = 1`) AND
     `syracuseIter j (a · 2^m + 1) = (a · 3^j) · 2^(m - 2j) + 1` (`v = 2`).
   - Proves for EVERY `w ≥ 2`, EVERY `J` with `3^J < 2^(w - 1)`, AND EVERY `N₀ : ℕ`, there exist
     arbitrarily large Mersenne (`> N₀`) AND Fermat (`> N₀`) odd integers staying strictly at
     `wnafWeight w = 2` for ALL `0 ≤ j ≤ J` (infinitely many `Ω(w)` witnesses in both families!).
4. **Mandatory Double Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone**:
   - EVERY element of BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` has
     `wnafWeight 8 = 1 ≤ 2` (all `< 128 = 2^7`!), plus primitive `ℤ_{(2)}` rational `3x + 1` cycles
     `5/7 ↔ 11/7` and `283/13`.
-/

@[expose] public section

namespace ZeroVCapForwardWNAFEightStrictDAG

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

-- === Pure-`ℕ` `Pack16` Radix-`128` Compressed Rank BST (`36,399 → 3,590` Nodes, Zero Axioms!) & Range Checker ===

/-- Precomputed powers `128^s` (`s < 16`) for `O(1)` pure-`ℕ` GMP `Pack16` slot extraction. -/
def pow128 : ℕ → ℕ
  | 0 => 1
  | 1 => 128
  | 2 => 16384
  | 3 => 2097152
  | 4 => 268435456
  | 5 => 34359738368
  | 6 => 4398046511104
  | 7 => 562949953421312
  | 8 => 72057594037927936
  | 9 => 9223372036854775808
  | 10 => 1180591620717411303424
  | 11 => 151115727451828646838272
  | 12 => 19342813113834066795298816
  | 13 => 2475880078570760549798248448
  | 14 => 316912650057057350374175801344
  | _ => 40564819207303340847894502572032

private theorem pow128_eq (s : ℕ) (hs : s < 16) : pow128 s = 128 ^ s := by
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | _ + 16 => omega

/-- **16-Slot Radix-`128` Bit-Packed Balanced BST (`RankPackBst`)**:
Stores `16` `7`-bit ranks (`< 128`) per pure-`ℕ` bucket `bk = k / 16`, shrinking `36,399` nonzero
rank entries to ONLY `3,590` BST nodes (`10.1×` compression) via pure kernel arithmetic! -/
inductive RankPackBst
  | leaf
  | node (bk val : ℕ) (l r : RankPackBst)

def RankPackBst.getBucket : RankPackBst → ℕ → ℕ
  | .leaf, _ => 0
  | .node bk v l r, x => if x < bk then l.getBucket x else if bk < x then r.getBucket x else v

def RankPackBst.get (t : RankPackBst) (k : ℕ) : ℕ :=
  (t.getBucket (k / 16) / pow128 (k % 16)) % 128

def pack16Le (M : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, v => decide (v % 128 ≤ M) && pack16Le M c (v / 128)

private theorem pack16Le_sound {M : ℕ} :
    ∀ (c v s : ℕ), pack16Le M c v = true → s < c → (v / 128 ^ s) % 128 ≤ M := by
  intro c; induction c with
  | zero => intro _ _ _ hs; omega
  | succ c ih =>
    intro v s h hs
    simp only [pack16Le, Bool.and_eq_true, decide_eq_true_eq] at h
    cases s with
    | zero => simpa using h.1
    | succ s' =>
      have := ih (v / 128) s' h.2 (by omega)
      rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this

def RankPackBst.maxLe (M : ℕ) : RankPackBst → Bool
  | .leaf => true
  | .node _ v l r => pack16Le M 16 v && l.maxLe M && r.maxLe M

theorem RankPackBst.get_le_of_maxLe {M : ℕ} :
    ∀ {t : RankPackBst}, t.maxLe M = true → ∀ k, t.get k ≤ M := by
  intro t ht k
  unfold RankPackBst.get
  rw [pow128_eq (k % 16) (Nat.mod_lt k (by decide))]
  have hbk : pack16Le M 16 (t.getBucket (k / 16)) = true := by
    induction t with
    | leaf => simp [RankPackBst.getBucket, pack16Le]
    | node bk v l r ihl ihr =>
      simp only [RankPackBst.maxLe, Bool.and_eq_true] at ht
      simp only [RankPackBst.getBucket]
      split_ifs
      · exact ihl ht.1.2
      · exact ihr ht.2
      · exact ht.1.1
  exact pack16Le_sound 16 (t.getBucket (k / 16)) (k % 16) hbk (Nat.mod_lt k (by decide))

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


/-- Single-pass early-exit positive odd `w`-NAF key evaluator (`none` iff `wnafWeight w n > W`),
with O(1) `maxExtra == 0` early abort and O(1) `maxExtra == 1` (`n < H`) final-digit check! -/
def wKeyPosRest (w H M C : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, acc, _, _ => some acc
  | _ + 1, _, acc, _, 0 => some acc
  | f + 1, maxExtra, acc, gap, n =>
    if maxExtra == 0 then none
    else if n % 2 == 0 then wKeyPosRest w H M C f maxExtra acc (gap + 1) (n / 2)
    else if maxExtra == 1 then
      if n < H then some (keyWStep w C acc (min gap C) ((n + H + 1) / 2)) else none
    else
      let s := wStepPos H M n
      wKeyPosRest w H M C f (maxExtra - 1) (keyWStep w C acc (min gap C) s.1) w s.2

def wKeyPosOdd (w H M C W n : ℕ) : Option ℕ :=
  let s := wStepPos H M n
  wKeyPosRest w H M C n (W - 1) s.1 w s.2

private theorem wKeyPosRest_eq {w C : ℕ} (hw : 2 ≤ w) :
    ∀ (f maxExtra acc gap n : ℕ),
      n ≤ f →
      wnafWeightAux w f (n : ℤ) ≤ maxExtra →
      wKeyPosRest w (2 ^ (w - 1)) (2 ^ w) C f maxExtra acc gap n =
        some ((wnafEncodeAux w C f gap (n : ℤ)).foldl (fun a p => keyWStep w C a p.1 (encWDig w p.2)) acc) := by
  intro f; induction f with
  | zero =>
    intro _ _ _ n hnf _
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | succ f ih =>
    intro maxExtra acc gap n hnf hwt
    cases n with
    | zero => simp [wKeyPosRest, wnafEncodeAux]
    | succ m =>
      have hwt_pos : 1 ≤ wnafWeight w ((m + 1 : ℕ) : ℤ) := wnafWeight_pos hw (by omega)
      have hwt_eq : wnafWeightAux w (f + 1) ((m + 1 : ℕ) : ℤ) = wnafWeight w ((m + 1 : ℕ) : ℤ) :=
        wnafWeightAux_eq hw (by omega) (by omega)
      have hwt_full : wnafWeight w ((m + 1 : ℕ) : ℤ) ≤ maxExtra := by rwa [← hwt_eq]
      have hmax_ne : maxExtra ≠ 0 := by omega
      simp only [wKeyPosRest, show (maxExtra == 0) = false by simp [hmax_ne], Bool.false_eq_true, ↓reduceIte]
      simp only [wnafEncodeAux, show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte]
      simp only [wnafWeightAux, show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte] at hwt
      by_cases hev : (m + 1) % 2 = 0
      · have hevz : ((m + 1 : ℕ) : ℤ) % 2 = 0 := by exact_mod_cast hev
        have hdiv : ((m + 1 : ℕ) : ℤ) / 2 = (((m + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast (Int.natCast_ediv (m + 1) 2).symm
        simp only [show ((m + 1) % 2 == 0) = true by simp [hev], hevz, hdiv, ↓reduceIte] at hwt ⊢
        exact ih maxExtra acc (gap + 1) ((m + 1) / 2) (by omega) hwt
      · have hodd : (m + 1) % 2 = 1 := by omega
        have hnez : ((m + 1 : ℕ) : ℤ) % 2 ≠ 0 := by omega
        simp only [show ((m + 1) % 2 == 0) = false by simp [hodd], Bool.false_eq_true, hnez, ↓reduceIte] at hwt ⊢
        obtain ⟨he1, hq1⟩ := wStepPos_spec hw hodd
        have hqlt : (wStepPos (2 ^ (w - 1)) (2 ^ w) (m + 1)).2 < m + 1 := by
          have := wquot_natAbs_lt hw hnez
          rw [← hq1] at this; exact_mod_cast this
        by_cases hmax1 : maxExtra = 1
        · subst hmax1
          have hwt_q0 : wnafWeight w (wquot w ((m + 1 : ℕ) : ℤ)) = 0 := by
            have := wnafWeight_odd hw hnez; omega
          have hq0 : wquot w ((m + 1 : ℕ) : ℤ) = 0 := by
            by_contra hqne; have := wnafWeight_pos hw hqne; omega
          have hm_lt : m + 1 < 2 ^ (w - 1) := by
            have hEq := wdig_add_mul_wquot w ((m + 1 : ℕ) : ℤ)
            rw [hq0, mul_zero, add_zero] at hEq
            obtain ⟨_, _, _, hhi, _⟩ := wdig_odd_props hw hnez
            rw [hEq] at hhi; omega
          have he_val : encWDig w (wdig w ((m + 1 : ℕ) : ℤ)) = (m + 1 + 2 ^ (w - 1) + 1) / 2 := by
            have hEq := wdig_add_mul_wquot w ((m + 1 : ℕ) : ℤ)
            rw [hq0, mul_zero, add_zero] at hEq
            rw [hEq]; unfold encWDig; omega
          have henc0 : wnafEncodeAux w C f w (wquot w ((m + 1 : ℕ) : ℤ)) = [] := by
            rw [hq0]; cases f <;> simp [wnafEncodeAux]
          simp only [beq_self_eq_true, hm_lt, ↓reduceIte, List.foldl_cons, he_val, henc0, List.foldl_nil]
        · simp only [show (maxExtra == 1) = false by simp [hmax1], Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
          rw [← hq1] at hwt ⊢; rw [he1]
          exact ih (maxExtra - 1) _ w (wStepPos (2 ^ (w - 1)) (2 ^ w) (m + 1)).2 (by omega) (by omega)

theorem wKeyPosOdd_eq {w C W n : ℕ} (hw : 2 ≤ w) (hW : 1 ≤ W) (hodd : n % 2 = 1)
    (hwt : wnafWeight w (n : ℤ) ≤ W) :
    wKeyPosOdd w (2 ^ (w - 1)) (2 ^ w) C W n = some (keyW w C (wnafEncode w C (n : ℤ)).1 (wnafEncode w C (n : ℤ)).2) := by
  unfold wKeyPosOdd keyW keyWNat wnafEncode; dsimp only
  obtain ⟨he1, hq1⟩ := wStepPos_spec hw hodd
  have hwt1 : wnafWeight w (wquot w (n : ℤ)) ≤ W - 1 := by
    have := wnafWeight_odd hw (by omega : (n : ℤ) % 2 ≠ 0); omega
  have hlt := wquot_natAbs_lt hw (by omega : (n : ℤ) % 2 ≠ 0)
  have hqle : (wStepPos (2 ^ (w - 1)) (2 ^ w) n).2 ≤ n := by rw [← hq1] at hlt; omega
  have hwt_aux : wnafWeightAux w n (((wStepPos (2 ^ (w - 1)) (2 ^ w) n).2 : ℕ) : ℤ) ≤ W - 1 := by
    rw [hq1, wnafWeightAux_eq hw (by omega) le_rfl]; exact hwt1
  have hres := wKeyPosRest_eq (C := C) hw n (W - 1) (wStepPos (2 ^ (w - 1)) (2 ^ w) n).1 w
    (wStepPos (2 ^ (w - 1)) (2 ^ w) n).2 hqle hwt_aux
  rw [hres, he1, hq1, List.foldl_map]; rfl

-- === Universal Forward `w`-NAF Prefix-Weight Cutoff Theorem (`∀ w ≥ 2, ∀ rem ≥ 1`) ===

/-- Pure-`ℕ` `rem`-th nonzero `w`-NAF digit cutoff position: returns `some (pos + w)` where `pos` is the
bit position of the `rem`-th nonzero `w`-NAF digit of `n`, or `none` if `wnafWeight w n < rem`. -/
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


def fwdNumNat (neg : Bool) (mag : ℕ) : ℕ :=
  if neg then 3 * mag - 1 else 3 * mag + 1

private theorem fwdNumNat_spec (neg : Bool) {mag : ℕ} (hm : 1 ≤ mag) :
    snVal neg (fwdNumNat neg mag) = 3 * snVal neg mag + 1 := by
  cases neg
  · simp only [fwdNumNat, snVal, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
  · simp only [fwdNumNat, snVal, ↓reduceIte]
    have : ((3 * mag - 1 : ℕ) : ℤ) = 3 * (mag : ℤ) - 1 := by omega
    rw [this]; ring


/-- **100% Pure-`ℕ` Direct `W = 2` Forward `w`-NAF Row Checker with Exact Early Carry-Isolation `O(1)` Fast Path**:
Splits `[w .. C - 1]` at `gIso = min C (vA + topB + w)`:
- For `g < gIso` (`3.03×` fewer calls on `wNAF_8`!): direct `stripTwos (3 * x + 1)` + `wKeyPosOdd`.
- For `g ∈ [gIso .. C - 1]` AND `g = C`: exact `O(1)` `RankPackBst` lookups whenever `wnafWeight w bOut = 1`
  and `3 * d₁ < 2^(w - 1)` (skipping ALL `2 ≤ wnafWeight w bOut` and `2^(w - 1) ≤ 3 * d₁` in `O(1)`!)! -/
def checkWnafTwoRowNat (w C : ℕ) (tree : RankPackBst) (e₀ : ℕ) (neg : Bool) (mag : ℕ) : Bool :=
  let H := 2 ^ (w - 1)
  let M := 2 ^ w
  let Q := 2 ^ (w - 2)
  let num := fwdNumNat neg mag
  let vA := twoVal num
  let bmag := stripTwos num
  let ok1 :=
    if neg || mag ≤ 1 then true
    else
      if bmag ≤ 1 then true
      else match wKeyPosOdd w H M C 2 bmag with
        | none => true
        | some ky => decide (tree.get ky < tree.get e₀)
  let topB := wnafTopNatAux w H M bmag bmag
  let gIso := min C (vA + topB + w)
  let okDirect :=
    if gIso ≤ w then true
    else checkRange w (gIso - 1) fun g =>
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
    if 2 ≤ wnafWeightNatAux H M bmag bmag then true
    else
      let encB := wnafEncodeNat w H M C neg bmag
      let glo := min C (C - (vA + topB))
      checkRange 0 (Q - 1) fun i =>
        let d₁ := 2 * i + 1
        let U := 3 * d₁
        if H ≤ U then true
        else
          let eU := (U + H + 1) / 2
          let okMid :=
            if C ≤ gIso then true
            else checkRange gIso (C - 1) fun g =>
              decide (tree.get (keyWStep w C encB.1 (g - vA) eU) < tree.get (keyWStep w C e₀ g (Q + 1 + i)))
          let rSrc := tree.get (keyWStep w C e₀ C (Q + 1 + i))
          let okCap := checkRange glo C fun ng =>
            decide (tree.get (keyWStep w C encB.1 ng eU) < rSrc)
          okMid && okCap
  ok1 && okDirect && okIso

theorem checkWnafTwoNat_sound {w C : ℕ} (hw : 2 ≤ w) (hC : 2 * w + 2 ≤ C)
    {tree : RankPackBst}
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
  have hrow1 := hrow.1.1
  have hDirect := hrow.1.2
  have hIso := hrow.2
  clear hrow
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
  have hd0_sn : snVal (decide (d₀ < 0)) d₀.natAbs = d₀ := by
    by_cases hneg : d₀ < 0
    · simp only [hneg, decide_true, snVal, ↓reduceIte]; omega
    · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte]; omega
  have hd0_ne : d₀ ≠ 0 := by intro h0; rw [h0] at hd₀odd; simp at hd₀odd
  have hnum_val : snVal (decide (d₀ < 0)) (fwdNumNat (decide (d₀ < 0)) d₀.natAbs) = 3 * d₀ + 1 := by
    rw [fwdNumNat_spec _ (by omega), hd0_sn]
  have hnum_nat : fwdNumNat (decide (d₀ < 0)) d₀.natAbs = (3 * d₀ + 1).natAbs := by
    rw [← hnum_val, snVal_natAbs]
  set vA := twoVal (3 * d₀ + 1).natAbs
  set bOut : ℤ := (3 * d₀ + 1) / ((2 ^ vA : ℕ) : ℤ)
  have hvA_nat : twoVal (fwdNumNat (decide (d₀ < 0)) d₀.natAbs) = vA := by rw [hnum_nat]
  have hnum_pos : 0 < fwdNumNat (decide (d₀ < 0)) d₀.natAbs := by
    rw [hnum_nat]; exact Int.natAbs_pos.mpr (by omega)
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
  have hbOut_abs : bOut.natAbs = stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs) := by
    rw [← hbOut_sn, snVal_natAbs]
  have hbOut_ne : bOut ≠ 0 := by intro h0; rw [h0] at hbOut_abs; simp at hbOut_abs; omega
  have hbOut_odd : bOut % 2 ≠ 0 := by omega
  have hdiv_exact : ((2 ^ vA : ℕ) : ℤ) * bOut = 3 * d₀ + 1 := by
    have hmul_z : ((2 ^ vA : ℕ) : ℤ) * bOut = snVal (decide (d₀ < 0)) (fwdNumNat (decide (d₀ < 0)) d₀.natAbs) := by
      rw [← hbOut_sn, ← hvA_nat]
      cases hdec : decide (d₀ < 0)
      · rw [hdec] at hpm_num; simp only [snVal, Bool.false_eq_true, ↓reduceIte]; exact_mod_cast hpm_num
      · rw [hdec] at hpm_num; simp only [snVal, ↓reduceIte, mul_neg]; exact congrArg Neg.neg (by exact_mod_cast hpm_num)
    rw [hmul_z, hnum_val]
  have htopb_eq : wnafTopNatAux w (2 ^ (w - 1)) (2 ^ w)
      (stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs))
      (stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs)) = wnafTop w bOut := by
    rw [wnafTopNatAux_eq hw]
    have : wnafTop w bOut = wnafTop w ((stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs) : ℕ) : ℤ) := by
      rw [← hbOut_sn]; cases decide (d₀ < 0) <;> simp [snVal, wnafTop_neg hw]
    rw [this]; rfl
  have hwb_eq : wnafWeightNatAux (2 ^ (w - 1)) (2 ^ w)
      (stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs))
      (stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs)) = wnafWeight w bOut := by
    rw [wnafWeightNatAux_eq hw]
    have : wnafWeight w bOut = wnafWeight w ((stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs) : ℕ) : ℤ) := by
      rw [← hbOut_sn]; cases decide (d₀ < 0) <;> simp [snVal, wnafWeight_neg hw]
    rw [this]; rfl
  have hencb_eq : wnafEncodeNat w (2 ^ (w - 1)) (2 ^ w) C (decide (d₀ < 0))
      (stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs)) =
      (encWDig w (wnafEncode w C bOut).1, (wnafEncode w C bOut).2.map (fun p => (p.1, encWDig w p.2))) := by
    rw [wnafEncodeNat_eq hw _ hso_num, hbOut_sn]
  cases rest with
  | nil =>
    clear hDirect hIso
    have hx_eq : (x : ℤ) = d₀ := wRealizes_no_cap (by simp) hx
    have hnot_neg : decide (d₀ < 0) = false := by simp [show ¬ d₀ < 0 by omega]
    have hmag_x : d₀.natAbs = x := by omega
    have hfn_eq : fwdNumNat (decide (d₀ < 0)) d₀.natAbs = 3 * x + 1 := by
      rw [hnot_neg, hmag_x]; rfl
    rw [hfn_eq, hystr, hnot_neg, hmag_x, hky] at hrow1
    have hk_src : encWDig w d₀ = keyW w C d₀ [] := rfl
    rw [hk_src] at hrow1
    simp only [Bool.false_or, show ¬ x ≤ 1 by omega, show ¬ y ≤ 1 by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hrow1
    have henc := wnafEncode_sound (C := C) hw hy_odd_z
    exact ⟨_, _, henc, by have := (wRealizes_props hw hCw henc).2.2.2.1; omega, hrow1⟩
  | cons p tl =>
    clear hrow1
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
        by_cases hltIso : g < min C (vA + wnafTop w bOut + w)
        · clear hIso
          rw [hvA_nat, htopb_eq] at hDirect
          simp only [show ¬ min C (vA + wnafTop w bOut + w) ≤ w by omega, ↓reduceIte] at hDirect
          have hExg := checkRange_sound hDirect hp.1 (by omega)
          have hExi := checkRange_sound hExg (g := i) (Nat.zero_le _) (by omega)
          have hx_nat : (if d₀ < 0 then (2 * i + 1) * 2 ^ g - d₀.natAbs else (2 * i + 1) * 2 ^ g + d₀.natAbs) = x := by
            by_cases hneg : d₀ < 0
            · simp only [hneg, ↓reduceIte]
              have h1 : (((2 * i + 1) * 2 ^ g : ℕ) : ℤ) = (2 : ℤ) ^ g * d₁ := by
                rw [Nat.cast_mul, Nat.cast_pow, hd1_nat, mul_comm]; norm_num
              have h2 : -(d₀.natAbs : ℤ) = d₀ := by omega
              omega
            · simp only [hneg, ↓reduceIte]
              have h1 : (((2 * i + 1) * 2 ^ g : ℕ) : ℤ) = (2 : ℤ) ^ g * d₁ := by
                rw [Nat.cast_mul, Nat.cast_pow, hd1_nat, mul_comm]; norm_num
              have h2 : (d₀.natAbs : ℤ) = d₀ := by omega
              have h3 : (((2 * i + 1) * 2 ^ g + d₀.natAbs : ℕ) : ℤ) = (x : ℤ) := by
                rw [Nat.cast_add, h1, h2]; linarith only [hx_eq]
              exact_mod_cast h3
          simp only [decide_eq_true_eq] at hExi
          rw [hx_nat, hystr, hky, he_d1] at hExi
          have hk_src : keyWStep w C (encWDig w d₀) g (encWDig w d₁) = keyW w C d₀ [(g, d₁)] := rfl
          rw [hk_src] at hExi
          simp only [show ¬ x ≤ 1 by omega, show ¬ y ≤ 1 by omega, ↓reduceIte, decide_eq_true_eq] at hExi
          have henc := wnafEncode_sound (C := C) hw hy_odd_z
          exact ⟨_, _, henc, by have := (wRealizes_props hw hCw henc).2.2.2.1; omega, hExi⟩
        · clear hDirect
          have hgi : vA + wnafTop w bOut + w ≤ g := by omega
          have hvlt : vA < g := by omega
          have h3x1 : (3 * x + 1 : ℤ) = ((2 ^ vA : ℕ) : ℤ) * (bOut + (2 : ℤ) ^ (g - vA) * (3 * d₁)) := by
            have hexp : ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (g - vA) = (2 : ℤ) ^ g := by
              have : ((2 ^ vA : ℕ) : ℤ) = (2 : ℤ) ^ vA := by push_cast; rfl
              rw [this, ← pow_add, show vA + (g - vA) = g by omega]
            calc (3 * x + 1 : ℤ) = (3 * d₀ + 1) + (2 : ℤ) ^ g * (3 * d₁) := by rw [hx_eq]; ring
              _ = ((2 ^ vA : ℕ) : ℤ) * bOut + ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (g - vA) * (3 * d₁) := by
                    rw [hdiv_exact, hexp]
              _ = ((2 ^ vA : ℕ) : ℤ) * (bOut + (2 : ℤ) ^ (g - vA) * (3 * d₁)) := by ring
          set rhs : ℤ := bOut + (2 : ℤ) ^ (g - vA) * (3 * d₁)
          have hrhs_odd : rhs % 2 ≠ 0 := by
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g - vA by omega)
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
          have hy_rhs : (y : ℤ) = bOut + (2 : ℤ) ^ (g - vA) * (3 * d₁) := by
            apply mul_left_cancel₀ (show ((2 ^ vA : ℕ) : ℤ) ≠ 0 by positivity)
            rw [hv_eq] at hstep_z; exact hstep_z
          set U : ℤ := 3 * d₁
          have hUne : U ≠ 0 := by omega
          have hUodd : U % 2 ≠ 0 := by omega
          have hwt_iso := (wnaf_isolation hw hbOut_ne hUne (by omega : wnafTop w bOut + w ≤ g - vA)).2.1
          rw [← hy_rhs] at hwt_iso
          have hw_bOut1 : wnafWeight w bOut = 1 := by
            have := wnafWeight_pos hw hbOut_ne; have := wnafWeight_pos hw hUne; omega
          have hw_U1 : wnafWeight w U = 1 := by
            have := wnafWeight_pos hw hbOut_ne; have := wnafWeight_pos hw hUne; omega
          have hU_lt_H : 3 * (2 * i + 1) < 2 ^ (w - 1) := by
            have hqU : wquot w U = 0 := by
              by_contra hqne
              have h1 := wnafWeight_odd hw hUodd; have h2 := wnafWeight_pos hw hqne; omega
            have hEq := wdig_add_mul_wquot w U
            rw [hqU, mul_zero, add_zero] at hEq
            obtain ⟨_, _, _, hU_hi, _⟩ := wdig_odd_props hw hUodd
            rw [hEq] at hU_hi
            have hU_nat : ((3 * (2 * i + 1) : ℕ) : ℤ) = U := by dsimp only [U]; rw [Nat.cast_mul, hd1_nat]; norm_num
            omega
          have htopB0 : wnafTop w bOut = 0 := by
            have hqb : wquot w bOut = 0 := by
              by_contra hqne
              have h1 := wnafWeight_odd hw hbOut_odd; have h2 := wnafWeight_pos hw hqne; omega
            exact wnafTop_odd_zero hbOut_odd hqb
          rw [hwb_eq, htopb_eq, hencb_eq, hvA_nat] at hIso
          simp only [show ¬ 2 ≤ wnafWeight w bOut by omega, ↓reduceIte] at hIso
          have hIi := checkRange_sound hIso (g := i) (Nat.zero_le _) (by omega)
          simp only [show ¬ 2 ^ (w - 1) ≤ 3 * (2 * i + 1) by omega, ↓reduceIte, Bool.and_eq_true] at hIi
          have hMid := hIi.1
          simp only [show ¬ C ≤ min C (vA + wnafTop w bOut + w) by omega, ↓reduceIte] at hMid
          have hrank := checkRange_sound hMid (by omega : min C (vA + wnafTop w bOut + w) ≤ g) (by omega)
          rw [decide_eq_true_eq, he_d1] at hrank
          have hwdU : wdig w U = U := wdig_eq_self_of_bounds hw (by omega) (by dsimp only [U]; omega)
          have heU_eq : (3 * (2 * i + 1) + 2 ^ (w - 1) + 1) / 2 = encWDig w U := by
            unfold encWDig; dsimp only [U]; omega
          rw [heU_eq] at hrank
          have hk_src : keyWStep w C (encWDig w d₀) g (encWDig w d₁) = keyW w C d₀ [(g, d₁)] := rfl
          have hk_dst : keyWStep w C (encWDig w (wnafEncode w C bOut).1) (g - vA) (encWDig w U) =
              keyW w C (wnafEncode w C bOut).1 [(g - vA, U)] := rfl
          rw [hk_src, hk_dst] at hrank
          have hencB := wnafEncode_sound (C := C) hw hbOut_odd
          have hencB_nil : (wnafEncode w C bOut).2 = [] := by
            have hlenB := (wRealizes_props hw hCw hencB).2.2.2.1
            rw [hw_bOut1] at hlenB
            exact List.eq_nil_of_length_eq_zero (Nat.succ_injective hlenB.symm)
          rw [hencB_nil] at hencB
          have hU_r : WRealizes w C U [] U := WRealizes.single U hwdU hUodd
          have hcat := wRealizes_concat hw hCw hencB hU_r (g_real := g - vA) (by omega)
          rw [List.nil_append, htopB0, zero_add, Nat.min_eq_left (by omega : g - vA ≤ C), ← hy_rhs] at hcat
          exact ⟨_, _, hcat, by simp, hrank⟩
      · clear hDirect
        have hg_eq : g = C := by omega
        subst g
        have hx' : WRealizes w C d₀ ([] ++ (C, d₁) :: []) (x : ℤ) := hx
        obtain ⟨hv_eq, hvA1, hvA_le, _, _, hbOut_top, gr, hgrC, z, hz, hzne, h3zodd, hy_eq, hy_wt⟩ :=
          wnaf_syr_carry_isolation hw hC hstep hy_odd (by simp) hx'
        have hz_eq : z = d₁ := by simpa [wChunkVal] using wRealizes_no_cap (by simp) hz
        rw [hz_eq] at hy_eq hy_wt
        simp only [wChunkVal, wChunkTop, zero_add] at hy_eq hy_wt hv_eq hvA1 hvA_le hbOut_top
        change (y : ℤ) = bOut + (2 : ℤ) ^ (gr - vA) * (3 * d₁) at hy_eq
        change wnafWeight w (y : ℤ) = wnafWeight w bOut + wnafWeight w (3 * d₁) at hy_wt
        change wnafTop w bOut + vA ≤ w + 1 at hbOut_top
        set U : ℤ := 3 * d₁
        have hUne : U ≠ 0 := by omega
        have hUodd : U % 2 ≠ 0 := by omega
        have hw_bOut1 : wnafWeight w bOut = 1 := by
          have := wnafWeight_pos hw hbOut_ne; have := wnafWeight_pos hw hUne; omega
        have hw_U1 : wnafWeight w U = 1 := by
          have := wnafWeight_pos hw hbOut_ne; have := wnafWeight_pos hw hUne; omega
        have hU_lt_H : 3 * (2 * i + 1) < 2 ^ (w - 1) := by
          have hqU : wquot w U = 0 := by
            by_contra hqne
            have h1 := wnafWeight_odd hw hUodd; have h2 := wnafWeight_pos hw hqne; omega
          have hEq := wdig_add_mul_wquot w U
          rw [hqU, mul_zero, add_zero] at hEq
          obtain ⟨_, _, _, hU_hi, _⟩ := wdig_odd_props hw hUodd
          rw [hEq] at hU_hi
          have hU_nat : ((3 * (2 * i + 1) : ℕ) : ℤ) = U := by dsimp only [U]; rw [Nat.cast_mul, hd1_nat]; norm_num
          omega
        rw [hwb_eq, htopb_eq, hencb_eq, hvA_nat] at hIso
        simp only [show ¬ 2 ≤ wnafWeight w bOut by omega, ↓reduceIte] at hIso
        have hIi := checkRange_sound hIso (g := i) (Nat.zero_le _) (by omega)
        simp only [show ¬ 2 ^ (w - 1) ≤ 3 * (2 * i + 1) by omega, ↓reduceIte, Bool.and_eq_true] at hIi
        have hgap_ge : w ≤ gr - vA - wnafTop w bOut := by omega
        have hgap_lo : min C (C - (vA + wnafTop w bOut)) ≤ min (gr - vA - wnafTop w bOut) C :=
          Nat.le_min.mpr ⟨by omega, Nat.min_le_left _ _⟩
        have hrank := checkRange_sound hIi.2 hgap_lo (Nat.min_le_right _ _)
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
    {tree : RankPackBst} (hmax : tree.maxLe M = true)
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
      exact ⟨_, _, henc, hlen, by simpa using RankPackBst.get_le_of_maxLe hmax _⟩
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

/-! ## §4. ZERO-`v`-Cap World Record `wNAF_8 W ≤ 2` (`Pack16` 3,590 Buckets = 36,399 Nodes, `max = 71`) & Heptad Exact Attained Minimax `= 72` -/

section WNAFEightWorldRecordAndExactMinimax

-- wNAF_8 W <= 2 (ZERO v-cap!) Pack16 BST | nz=36399 buckets=3591 ed=41313 max=71
private def wnaf8PackTree_L_L_L_L : RankPackBst := (.node 463 288452778661095411417666679734272 (.node 278 620236319903910780145611967561728 (.node 150 567382630219905 (.node 104 19346356041622135641260055 (.node 94 253983813342207720636233858876955 (.node 7 1545981785721335752492760862659877 (.node 5 165134547471215855017276192359334 (.node 4 174950696146328117126398100914176 .leaf .leaf) (.node 6 131855624252959247981657853117350 .leaf .leaf)) (.node 92 1314908555028873402975574571352064 (.node 8 14 .leaf .leaf) (.node 93 692830752569336340698226494458672 .leaf .leaf))) (.node 101 2153444483760688308511206029936139 (.node 96 923279143422445147194270 (.node 95 245652818261119090261586783143716 .leaf .leaf) (.node 100 495354279079809204719235163488256 .leaf .leaf)) (.node 103 2536577869805334645081113137673 (.node 102 1954811912584337038563212719151500 .leaf .leaf) .leaf))) (.node 125 40884227232557697871910993103154 (.node 116 2028240960365167042394725128601600 (.node 109 249430882933087470535132475820090 (.node 108 1020775645833781725555220256129024 .leaf .leaf) (.node 110 115601 .leaf .leaf)) (.node 118 6308225 (.node 117 122018941486782035675415396685634 .leaf .leaf) .leaf)) (.node 141 40884227232557770487421630496768 (.node 133 40884227232557698440376243849856 (.node 126 270549121 .leaf .leaf) (.node 134 34630287489 .leaf .leaf)) (.node 149 40884227232566993859458679963648 (.node 142 4432676798593 .leaf .leaf) .leaf)))) (.node 191 1099155279210922124835313496217485 (.node 181 1057582835272063298396252111110144 (.node 166 9295997013522923649 (.node 158 72624976668147841 (.node 157 40884227233747585480224369803264 .leaf .leaf) (.node 165 40884227384863312936470658940928 .leaf .leaf)) (.node 174 1189887617730934227073 (.node 173 40884246727676427337748015218688 .leaf .leaf) .leaf)) (.node 185 83566641954861 (.node 183 2083527829330747153022592273712515 (.node 182 2194669910912012506740233183822505 .leaf .leaf) (.node 184 1901824083966198067995997836175 .leaf .leaf)) (.node 190 528952965200942712298225979872408 (.node 189 1840420935061981001858079535398912 .leaf .leaf) .leaf))) (.node 221 406199075390515402701275136 (.node 198 107322942 (.node 193 30963140835415680 (.node 192 649165856556988273718739715622835 .leaf .leaf) (.node 197 1717786086971985182574223105720320 .leaf .leaf)) (.node 213 17681446806228662651958853632 (.node 205 16836411603855233296427812651008 .leaf .leaf) .leaf)) (.node 272 622466719010653479746203430421902 (.node 270 327175277737044019200738126315520 (.node 229 22282920707136844948184236032 .leaf .leaf) (.node 271 2330328254858049550493897149695115 .leaf .leaf)) (.node 274 2446 (.node 273 576259023660759256430205110667810 .leaf .leaf) .leaf))))) (.node 351 40884227232557697862444853002498 (.node 298 268468226 (.node 288 163536947768162705677752981343750 (.node 282 909722 (.node 280 1016478376840050397961627447577867 (.node 279 2315104668306734239395344577500816 .leaf .leaf) (.node 281 408236592530632520278349757796401 .leaf .leaf)) (.node 287 1015717526966635812365472524145671 (.node 286 1995337684108696360861948153167872 .leaf .leaf) .leaf)) (.node 295 163302009807777694898175926410009 (.node 290 6357507 (.node 289 204416145564690209628233549300228 .leaf .leaf) (.node 294 1312771332422063217142453904605184 .leaf .leaf)) (.node 297 316951339225276062239549325314 (.node 296 82402279918715789173543449711619 .leaf .leaf) .leaf))) (.node 326 81768454468740035685420296568832 (.node 311 303439789828481149338167 (.node 303 3569662853192803795588 (.node 302 690934397385841456276579440132096 .leaf .leaf) (.node 310 163851346315513262422343135789056 .leaf .leaf)) (.node 319 19495118728903626376364161 (.node 318 41206150281633166387799532765184 .leaf .leaf) .leaf)) (.node 342 81768474107780189227151926493184 (.node 334 81768454622115489286278363480064 (.node 327 2495375197299664176174612609 .leaf .leaf) (.node 335 319408025254357014550350413954 .leaf .leaf)) (.node 350 81770968726208964014453932687360 (.node 343 40884227232557697862444852986114 .leaf .leaf) .leaf)))) (.node 383 302351630 (.node 366 337828884960823135498871404232704 (.node 360 981164065609604070095358073097622 (.node 358 692800763585670217044545880719360 (.node 352 1 .leaf .leaf) (.node 359 1467987315835737725796534664124427 .leaf .leaf)) (.node 362 19345174369137493971075073 (.node 361 5704447046201402574561452884097 .leaf .leaf) .leaf)) (.node 370 2476182319249599228368912512 (.node 368 81449050519994903845111964123393 (.node 367 284394462883603616575661705204142 .leaf .leaf) (.node 369 81132114596926003919959657300097 .leaf .leaf)) (.node 375 20066062273654345376 (.node 374 1622592768292133633915780102881280 .leaf .leaf) .leaf))) (.node 450 81770988376012939116640523550980 (.node 447 859289544480827269485781862842368 (.node 399 344064 (.node 391 2393856 .leaf .leaf) (.node 407 2097152 .leaf .leaf)) (.node 449 81798223511414584689151791191942 (.node 448 205181254622670214827371279812362 .leaf .leaf) .leaf)) (.node 457 41646798297947307114673406509342 (.node 455 1429982686760230051470527619399680 (.node 451 3399759211544710 .leaf .leaf) (.node 456 98886690408670998800743767842330 .leaf .leaf)) (.node 459 72066390399401985 (.node 458 950757295345541193014546825473 .leaf .leaf) .leaf)))))) (.node 666 19343612832142347 (.node 545 370892546463272151338225747970064 (.node 504 40884227232557697862444852985985 (.node 487 41275396789853149125686599876608 (.node 479 123096772887036764718209081278464 (.node 471 775958730486871405881881859719168 (.node 464 953252672904024666179707143082 .leaf .leaf) (.node 472 81451522471064704977329388044564 .leaf .leaf)) (.node 481 1 (.node 480 40884227232557697862444852985985 .leaf .leaf) .leaf)) (.node 496 40884227232557697862444852985985 (.node 489 129 (.node 488 40884227232557697862444852985985 .leaf .leaf) (.node 495 57995014960441495118474171645952 .leaf .leaf)) (.node 503 40564819207303340847894502572032 (.node 497 16513 .leaf .leaf) .leaf))) (.node 529 4432676798593 (.node 520 40884227232557697862444852985984 (.node 512 40884227232557697862444852985985 (.node 505 2113665 .leaf .leaf) (.node 513 270549121 .leaf .leaf)) (.node 528 40884227232557697862444852985856 (.node 521 34630287489 .leaf .leaf) .leaf)) (.node 539 316932031833081476195228647439 (.node 537 2321184811587783900627141432329608 (.node 536 2206114164610309753677178847887360 .leaf .leaf) (.node 538 6477196100984359009895959420729 .leaf .leaf)) (.node 544 1505796437205785511879710821318656 (.node 540 311310 .leaf .leaf) .leaf)))) (.node 632 243388915243820045087367015432192 (.node 576 1513209474796486656 (.node 552 975477815424338095211568080879616 (.node 547 40567295238525309741188893382784 (.node 546 40891712901445249492563645187508 .leaf .leaf) (.node 548 2097536 .leaf .leaf)) (.node 568 252939606521683116032 (.node 560 10740582053922599862272 .leaf .leaf) .leaf)) (.node 626 1757949407237590956915832436332305 (.node 624 203457921336630818940220864462848 (.node 584 101457092405402533888 .leaf .leaf) (.node 625 1271219216617828930427300201219497 .leaf .leaf)) (.node 628 47314653220115533861862755223 (.node 627 732751726732794803580353663583408 .leaf .leaf) .leaf))) (.node 643 730198938839331009833751412195883 (.node 636 12077988899279333625305586452790 (.node 634 366373483664380384677639634453424 (.node 633 772110749986883569853512898675976 .leaf .leaf) (.node 635 609544599470499772653520199931923 .leaf .leaf)) (.node 642 862430757182544486350491939915271 (.node 641 570846459494154255554475402019201 .leaf .leaf) .leaf)) (.node 657 459555956393348662188906750476288 (.node 649 1836613416340985493140962080244224 (.node 644 365207167776768031118919890635904 .leaf .leaf) (.node 650 1760167136526 .leaf .leaf)) (.node 665 937190173767870049920006397886464 (.node 658 225885544681645 .leaf .leaf) .leaf))))) (.node 802 1990880629521485946242201282412544 (.node 716 2218407895573770594511252127873 (.node 697 163853821581487904397779833716736 (.node 682 56928331839427583365 (.node 674 2462472296427292695 (.node 673 415933933230409714476789937471488 .leaf .leaf) (.node 681 302394963212966622614611747143680 .leaf .leaf)) (.node 690 4750254473910214017540 (.node 689 244669391207100008010437917409280 .leaf .leaf) .leaf)) (.node 713 2411131405473097513466510199226368 (.node 705 41206150130499568652649479798784 (.node 698 303439789828481149337988 .leaf .leaf) (.node 706 19495118728903626376364161 .leaf .leaf)) (.node 715 83033609842442678962705991239938 (.node 714 611329629647614107447472381398293 .leaf .leaf) .leaf))) (.node 729 2641831513229415561829828211507200 (.node 723 41201139883795346837940392198274 (.node 721 2279323327854409073984092097216512 (.node 717 72066390399401985 .leaf .leaf) (.node 722 41201449368807978992536803219119 .leaf .leaf)) (.node 725 9223935021170032768 (.node 724 40567295238506862995294386159745 .leaf .leaf) .leaf)) (.node 745 41233306828517446196340029652992 (.node 737 2124023824225411176727559933001728 (.node 730 69285744642 .leaf .leaf) (.node 738 1 .leaf .leaf)) (.node 761 40564819207303340847894502572032 (.node 753 15845632502852867518708790067200 .leaf .leaf) .leaf)))) (.node 834 2035669630765224534008007166525440 (.node 812 1586819301155101268177673555216419 (.node 806 40114458 (.node 804 817671916681955265504252149926157 (.node 803 1434768271450221536677168989998610 .leaf .leaf) (.node 805 2529332016243202718512175498396827 .leaf .leaf)) (.node 811 337874730462340316057630891314329 (.node 810 612286021011637656443649882324992 .leaf .leaf) .leaf)) (.node 819 32080140028753769551428 (.node 814 14764376080 (.node 813 15845942049255110531718889357368 .leaf .leaf) (.node 818 694103522965578354017913815433216 .leaf .leaf)) (.node 827 4106412199096287953668014 (.node 826 587613393328538620425998363000832 .leaf .leaf) .leaf))) (.node 859 40884227232557697862444852986114 (.node 850 163539431111894951138429027483648 (.node 842 286192067607509351308321770962944 (.node 835 96871096072758330178865304 .leaf .leaf) (.node 843 2495375197299664176174612609 .leaf .leaf)) (.node 858 81768522313697246360490267901952 (.node 851 319408025254357014550350413954 .leaf .leaf) .leaf)) (.node 874 82095231645249278310210322038784 (.node 867 40884227232557697862444853002498 (.node 866 81776036543244788539954300977152 .leaf .leaf) (.node 868 1 .leaf .leaf)) (.node 876 129 (.node 875 40884227232557697862444855099650 .leaf .leaf) .leaf)))))))
private def wnaf8PackTree_L_L_L_R : RankPackBst := (.node 1269 778971293840246967219724119703552 (.node 1061 72624976668147841 (.node 996 411155388689468076361578976106001 (.node 923 245379366912 (.node 894 6022307564937975283106653257746 (.node 891 2247010268484471978362872864622735 (.node 884 16513 (.node 883 40884227232557697862445123535106 .leaf .leaf) (.node 890 1663157587499436974763674605453312 .leaf .leaf)) (.node 893 5387689160085384295306259273752 (.node 892 1950721505282014287984504821483020 .leaf .leaf) .leaf)) (.node 902 40569773385321346097975920689408 (.node 900 2726152255216901040244116509200299 (.node 899 2031767100963092706111574680240771 .leaf .leaf) (.node 901 365088333090868562320552016152363 .leaf .leaf)) (.node 915 233549068468224 (.node 907 10296070537976159746004608 .leaf .leaf) .leaf))) (.node 983 508300531888991127587 (.node 980 827573155914866669382985417674243 (.node 939 1889785610240 (.node 931 13421772800 .leaf .leaf) (.node 979 618324613896937164867707659616256 .leaf .leaf)) (.node 982 1916111276926385030362899585746222 (.node 981 1383663845217021184987957588791045 .leaf .leaf) .leaf)) (.node 990 461153518457071448411235068057366 (.node 988 611659677102036831845503861933484 (.node 987 488704220837967417265983311577088 .leaf .leaf) (.node 989 2156075969460229298257788202599050 .leaf .leaf)) (.node 995 257999257672784127598327637213184 (.node 991 44994014871415993665552 .leaf .leaf) .leaf)))) (.node 1019 770731564938763476109995548868608 (.node 1006 731768740233260316078985665878664 (.node 1003 290373691494857368040888376229888 (.node 998 1925378204099257061248719154154261 (.node 997 778444302129773795324451212166427 .leaf .leaf) (.node 999 1390870527403700464650287 .leaf .leaf)) (.node 1005 1949037951088900958406099444698510 (.node 1004 699466112231628401789095085873844 .leaf .leaf) .leaf)) (.node 1013 2446643379414172572428472749901073 (.node 1011 328955330759225529688394481795072 (.node 1007 106845183807299745501794053 .leaf .leaf) (.node 1012 1952306498182331895207334965953287 .leaf .leaf)) (.node 1015 2499155471557107017257637783 (.node 1014 2200052610376008136907811420195241 .leaf .leaf) .leaf))) (.node 1036 40884227232557710489863582288256 (.node 1023 316931995231426492266193141761 (.node 1021 122647695785546034566193805101215 (.node 1020 664915703498641415610747985446674 .leaf .leaf) (.node 1022 5704447046210625946598309429377 .leaf .leaf)) (.node 1029 1344323715 (.node 1028 41523178988568552748460419029815 .leaf .leaf) .leaf)) (.node 1052 40884227232566993859459267166208 (.node 1044 40884227232557771059282542116864 (.node 1037 34630287489 .leaf .leaf) (.node 1045 4432676798593 .leaf .leaf)) (.node 1060 40884227233747585480215242997760 (.node 1053 567382630219905 .leaf .leaf) .leaf))))) (.node 1181 40884227232761984585424072343552 (.node 1100 160689587626083904126976 (.node 1077 46272109815868679577324342086799 (.node 1071 316932048358049494918446727169 (.node 1069 450437114924553377244121961633037 (.node 1068 616095697456243143862111927533568 .leaf .leaf) (.node 1070 416425724389337943515172650289204 .leaf .leaf)) (.node 1076 492864454354916860377064374534144 (.node 1072 268664833 .leaf .leaf) .leaf)) (.node 1084 576174628520748359726953220014080 (.node 1079 40567295238506862995294117691521 (.node 1078 56729859768467130857998183121032 .leaf .leaf) (.node 1080 34361835648 .leaf .leaf)) (.node 1092 21769114010367430460702720 (.node 1085 1558 .leaf .leaf) .leaf))) (.node 1165 451937731873400348864768731334016 (.node 1158 1273497259898925172153730659013158 (.node 1116 151115727451828646838272 (.node 1108 4722366482869645213696 .leaf .leaf) (.node 1157 652560636677466734533433373083530 .leaf .leaf)) (.node 1160 259341165484863425627541828045110 (.node 1159 375913396259906510216045318118921 .leaf .leaf) .leaf)) (.node 1169 1 (.node 1167 11725787564219302389017869519745 (.node 1166 44420442746778454904782878919066 .leaf .leaf) (.node 1168 15845651846846645110252140478465 .leaf .leaf)) (.node 1174 149572506927253 (.node 1173 657069097746809259440828716892160 .leaf .leaf) .leaf)))) (.node 1237 81768456903018500512317001695232 (.node 1206 1189887617730934227073 (.node 1197 40884227414693215966267009138688 (.node 1189 40884227273206254191750508707840 (.node 1182 567382630219905 .leaf .leaf) (.node 1190 72624976668147841 .leaf .leaf)) (.node 1205 40884246727676446627580012920832 (.node 1198 9295997013522923649 .leaf .leaf) .leaf)) (.node 1222 19495118728903626376364161 (.node 1214 152305615069559581065345 (.node 1213 40886722607755810417488414375936 .leaf .leaf) (.node 1221 41203635257914375525763800629248 .leaf .leaf)) (.node 1230 2495375197299664176174612609 (.node 1229 81768454484115396870857207840768 .leaf .leaf) .leaf))) (.node 1253 1146652774020614112868652384518144 (.node 1247 203784796147015920419647671828999 (.node 1245 582845444282089071907893187444736 (.node 1238 319408025254357014550350413954 .leaf .leaf) (.node 1246 1096527752967360290349910975530508 .leaf .leaf)) (.node 1249 4722510602456036048899 (.node 1248 633902674908489027619246866691 .leaf .leaf) .leaf)) (.node 1257 151134174758886671647104 (.node 1255 40886722455468045945697948696963 (.node 1254 82449363801621324960019215762717 .leaf .leaf) (.node 1256 40569771118594657132313713852803 .leaf .leaf)) (.node 1262 1139197937795600 (.node 1261 774903422871155207636405597503488 .leaf .leaf) .leaf)))))) (.node 1511 341365099368668051922254343176192 (.node 1383 40884227232557697862444853002498 (.node 1345 123605895529112797205248553845252 (.node 1335 1706379883824554034258893439535027 (.node 1286 67 (.node 1277 1054685299389886862045257066872832 (.node 1270 49553 .leaf .leaf) (.node 1278 516 .leaf .leaf)) (.node 1334 575625235028410123557235264061440 (.node 1294 384 .leaf .leaf) .leaf)) (.node 1342 547078516040357226749529193185280 (.node 1337 371820960221313678472113604154506 (.node 1336 989753528694245203098243223390236 .leaf .leaf) (.node 1338 2315614658325 .leaf .leaf)) (.node 1344 164173229606713646120978538940677 (.node 1343 204559805094704964294510587383190 .leaf .leaf) .leaf))) (.node 1358 1912907294237679341969080202559488 (.node 1352 81449085427719010638410329162117 (.node 1350 2522358332467339275037406941675520 (.node 1346 4536297144449 .leaf .leaf) (.node 1351 812574019025017420238611498097980 .leaf .leaf)) (.node 1354 562984317354112 (.node 1353 81132114899157388450474376577154 .leaf .leaf) .leaf)) (.node 1374 166505767645963276598259897860096 (.node 1366 167818055884104601998303975964672 (.node 1359 7447437604343972207665054234 .leaf .leaf) (.node 1367 319408025254357014550350413955 .leaf .leaf)) (.node 1382 81885845693292024537151212355584 (.node 1375 40884227232557697862444852986115 .leaf .leaf) .leaf)))) (.node 1424 82085386609119741118427711979907 (.node 1400 16513 (.node 1392 129 (.node 1390 82216549769099245577150436212736 (.node 1384 1 .leaf .leaf) (.node 1391 40884227232557697862444855099650 .leaf .leaf)) (.node 1399 40884227232557697862445123535106 (.node 1398 122962108222138251945180210921472 .leaf .leaf) .leaf)) (.node 1415 40884227232557697866877529784708 (.node 1407 40884227232557697862479483273475 (.node 1406 162259276829213363391578010288128 .leaf .leaf) (.node 1408 2113665 .leaf .leaf)) (.node 1423 122665102960702420949250112751744 (.node 1416 270549121 .leaf .leaf) .leaf))) (.node 1434 40567295238506862995294117691520 (.node 1431 81770950058741314874219644567552 (.node 1426 633844644107892226321004134401 (.node 1425 633844947529163248666836762753 .leaf .leaf) (.node 1427 1 .leaf .leaf)) (.node 1433 40567314583681232137186135015553 (.node 1432 41201178569421646563662652014724 .leaf .leaf) .leaf)) (.node 1455 572089643827200 (.node 1439 4990901519551292242642599936 (.node 1435 128 .leaf .leaf) (.node 1447 73759826479415296 .leaf .leaf)) (.node 1471 562949953421312 (.node 1463 65970697666560 .leaf .leaf) .leaf))))) (.node 1592 40884246727676427381728480329728 (.node 1536 122017331336449114568009510552468 (.node 1521 453956058028785553125903296430988 (.node 1515 2877160737463790297241477 (.node 1513 1178340810492006501202134512555571 (.node 1512 1674596697216215587700360435894808 .leaf .leaf) (.node 1514 569536736424284576779850748170549 .leaf .leaf)) (.node 1520 1470294603964653401853625830285468 (.node 1519 908071108777162134567854188527616 .leaf .leaf) .leaf)) (.node 1528 1669236288992409033524064370839719 (.node 1523 19345174441195088277192727 (.node 1522 635101928140956315449348146077 .leaf .leaf) (.node 1527 2001937210410431282313668537090048 .leaf .leaf)) (.node 1535 365083372865730067631050523148288 (.node 1529 557331 .leaf .leaf) .leaf))) (.node 1561 4432676798593 (.node 1552 40884227232557698429827483470208 (.node 1544 40884227232557697867406756907531 (.node 1537 6308097 .leaf .leaf) (.node 1545 270549121 .leaf .leaf)) (.node 1560 40884227232557770487421630300160 (.node 1553 34630287489 .leaf .leaf) .leaf)) (.node 1577 72624976668147841 (.node 1569 567382630219905 (.node 1568 40884227232566993859458679963648 .leaf .leaf) (.node 1576 40884227233747585480219806400512 .leaf .leaf)) (.node 1585 9295997013522923649 (.node 1584 40884227384863312936814256324608 .leaf .leaf) .leaf)))) (.node 1624 16925254678075588477135903260672 (.node 1608 859199893904017655100091804942336 (.node 1602 2072118683395719207460985423585339 (.node 1600 1753193261404921763837493056110592 (.node 1593 1189887617730934227073 .leaf .leaf) (.node 1601 334177356456992218613208130015522 .leaf .leaf)) (.node 1604 241894169739277 (.node 1603 5070737852552907571809256458767 .leaf .leaf) .leaf)) (.node 1612 30963140824929920 (.node 1610 1869916188557172639111695252789174 (.node 1609 1018582541727351533349159271912600 .leaf .leaf) (.node 1611 649165854592262465486644356974515 .leaf .leaf)) (.node 1617 25450502 (.node 1616 1920532872330736093403028492648448 .leaf .leaf) .leaf))) (.node 1692 204738358317004746918041586467490 (.node 1689 1916175863191011159627428300177408 (.node 1640 367513449162847269110677504 (.node 1632 17488018675090321984005865472 .leaf .leaf) (.node 1648 136173404321391830238903664640 .leaf .leaf)) (.node 1691 205396923247423099762778963430322 (.node 1690 331261622004116206382135881549195 .leaf .leaf) .leaf)) (.node 1699 864359743893515888335498674427794 (.node 1697 616433039269276241967271154548736 (.node 1693 782 .leaf .leaf) (.node 1698 1837212874325071727614999501754548 .leaf .leaf)) (.node 1701 49923 (.node 1700 126817112005222920794320363619261 .leaf .leaf) .leaf)))))))
private def wnaf8PackTree_L_L_L : RankPackBst := (.node 882 122962108222138251945180210921472 wnaf8PackTree_L_L_L_L wnaf8PackTree_L_L_L_R)
private def wnaf8PackTree_L_L_R_L : RankPackBst := (.node 2063 40574723180974031869519392149888 (.node 1900 1 (.node 1781 19345174369137493970829313 (.node 1738 19495118728903626376364161 (.node 1716 316951336864020758812105392130 (.node 1709 2113795 (.node 1707 81773406227080391357539922903440 (.node 1706 141984646843926399440239653642265 .leaf .leaf) (.node 1708 81765978587407232145159859765507 .leaf .leaf)) (.node 1714 82085425445852473420541046409733 (.node 1713 489689971863498896558516881850368 .leaf .leaf) (.node 1715 40886722455467901258764090628866 .leaf .leaf))) (.node 1729 40886742256378840902879250743296 (.node 1721 285233823545146561610896826695680 (.node 1717 268451842 .leaf .leaf) (.node 1722 2370623358035008979204 .leaf .leaf)) (.node 1737 41203635257849595748723703414784 (.node 1730 152305615069559581065345 .leaf .leaf) .leaf))) (.node 1769 81770968726208964014453932687360 (.node 1754 319408025254357014550350413954 (.node 1746 2495375197299664176174612609 (.node 1745 81768454466452639420280312168448 .leaf .leaf) (.node 1753 81768454620934897665560952176640 .leaf .leaf)) (.node 1762 40884227232557697862444852986114 (.node 1761 81768474107780189227151926493184 .leaf .leaf) .leaf)) (.node 1778 251010507242107811633997560875026 (.node 1771 1 (.node 1770 40884227232557697862444853002498 .leaf .leaf) (.node 1777 574300191265116475610102113501184 .leaf .leaf)) (.node 1780 1267669945402599669322991321217 (.node 1779 244342149178394186667534695121833 .leaf .leaf) .leaf)))) (.node 1868 81770988527119802917123491152516 (.node 1794 22627786677515994929 (.node 1788 40567295238506935061684517126273 (.node 1786 46588850947387778177601894828078 (.node 1785 611007589310006571521410944991232 .leaf .leaf) (.node 1787 41201139900323773643166589173922 .leaf .leaf)) (.node 1793 1825416864328650338155252615741440 (.node 1789 2476031203522147399615119488 .leaf .leaf) .leaf)) (.node 1826 2097152 (.node 1810 2983296 (.node 1802 275042074 .leaf .leaf) (.node 1818 1097728 .leaf .leaf)) (.node 1867 164173248796059072633887701173052 (.node 1866 343234202542622691441670117916672 .leaf .leaf) .leaf))) (.node 1878 72066390399401985 (.node 1875 81770930952036723590208046564741 (.node 1870 1706511573205123 (.node 1869 81770930346393005980529117397252 .leaf .leaf) (.node 1874 1789767350329528776827836531998720 .leaf .leaf)) (.node 1877 633844645288483842640371040513 (.node 1876 41206091645142303351926060794115 .leaf .leaf) .leaf)) (.node 1891 40884227232557697862444852986116 (.node 1883 953252670542841987523038724483 (.node 1882 204174019061006463688175656108032 .leaf .leaf) (.node 1890 122655197468734048777454319828992 .leaf .leaf)) (.node 1899 40884227232557697862444853002628 (.node 1898 122972456627154153170915695788032 .leaf .leaf) .leaf))))) (.node 1988 152305615069559581065345 (.node 1947 40884227232557770487421521133568 (.node 1922 81129638414606681695789005144064 (.node 1914 82080376364777853746911532548096 (.node 1907 40884227232557697862444855099650 (.node 1906 81778318995192220959836146237440 .leaf .leaf) (.node 1908 129 .leaf .leaf)) (.node 1916 16513 (.node 1915 40884227232557697862445123535106 .leaf .leaf) .leaf)) (.node 1932 270549121 (.node 1924 2113665 (.node 1923 40884227232557697862479483273474 .leaf .leaf) (.node 1931 40884227232557697866877529784578 .leaf .leaf)) (.node 1940 34630287489 (.node 1939 40884227232557698429827483205888 .leaf .leaf) .leaf))) (.node 1963 1395510934522408917958016972619776 (.node 1957 4779113948963385503163330205997 (.node 1955 749536026332983588426526140399616 (.node 1948 4432676798593 .leaf .leaf) (.node 1956 864565196737616355417846427584832 .leaf .leaf)) (.node 1959 16400 (.node 1958 8239748263190682754811252850749 .leaf .leaf) .leaf)) (.node 1979 40884365564950364619670955229184 (.node 1971 1303496896895718223096657890770944 (.node 1964 511748966321341967 .leaf .leaf) (.node 1972 36995386796585259441 .leaf .leaf)) (.node 1987 40886762259336944746904659427328 (.node 1980 1189887617730934227073 .leaf .leaf) .leaf)))) (.node 2037 129 (.node 2019 81768474107780189227151926493184 (.node 2004 2495375197299664176174612609 (.node 1996 19495118728903626376364161 (.node 1995 41203635258403574531687293386752 .leaf .leaf) (.node 2003 81768454526570578356499740884992 .leaf .leaf)) (.node 2012 319408025254357014550350413954 (.node 2011 81768454678783887080714106044416 .leaf .leaf) .leaf)) (.node 2029 1 (.node 2027 81770968726208964014453932687360 (.node 2020 40884227232557697862444852986114 .leaf .leaf) (.node 2028 40884227232557697862444853002498 .leaf .leaf)) (.node 2036 40884227232557697862444855099650 (.node 2035 82090279885092136789110725541888 .leaf .leaf) .leaf))) (.node 2052 781876510834549430517480728663821 (.node 2046 735992655568986531049730388119211 (.node 2044 1260426860493605769569820752332841 (.node 2043 1787387346321803456110351519580160 .leaf .leaf) (.node 2045 1761883579170988337591576789814052 .leaf .leaf)) (.node 2051 1419768672255616929676307590021120 (.node 2047 47316466830209825688009820439 .leaf .leaf) .leaf)) (.node 2060 1341303568192090407876672505693869 (.node 2054 2194700513563337386241774066009870 (.node 2053 2235554181968037572350588028817676 .leaf .leaf) (.node 2055 6056506819237771172623665580946 .leaf .leaf)) (.node 2062 2190510141323921424168560019703817 (.node 2061 448501035631057143955392310367415 .leaf .leaf) .leaf)))))) (.node 2237 907652900845554920477729717485568 (.node 2158 1 (.node 2117 152305615069559581065345 (.node 2092 40884227233756954674097505173504 (.node 2077 13229306724483 (.node 2069 173419856646 (.node 2068 205057437496467895447110785194240 .leaf .leaf) (.node 2076 123289007964277025359945885990912 .leaf .leaf)) (.node 2085 567382630219905 (.node 2084 40884227232585585858690492137472 .leaf .leaf) .leaf)) (.node 2108 40884246727676427346544108240896 (.node 2100 40884227384863312945404190916608 (.node 2093 72624976668147841 .leaf .leaf) (.node 2101 9295997013522923649 .leaf .leaf)) (.node 2116 40886722607755070701249618771968 (.node 2109 1189887617730934227073 .leaf .leaf) .leaf))) (.node 2136 72066390399401985 (.node 2133 85888321251557945895057111784988 (.node 2125 19495118728903626376364161 (.node 2124 41203635257821421229454873591808 .leaf .leaf) (.node 2132 545172471303614348305598498471936 .leaf .leaf)) (.node 2135 950757295345541193014546831745 (.node 2134 41520528413995538557549122979230 .leaf .leaf) .leaf)) (.node 2149 122016341829483723737452611928450 (.node 2141 953252689432307449200994813975 (.node 2140 814218162170194833382948747608064 .leaf .leaf) (.node 2148 694786672225295993914810236403712 .leaf .leaf)) (.node 2157 40884227232557697862444852985985 (.node 2156 141781911012187359408400942235648 .leaf .leaf) .leaf)))) (.node 2205 40884227232557697862444852985856 (.node 2180 40564819207303340847894502572032 (.node 2172 46586159558387430505003842797568 (.node 2165 40884227232557697862444852985985 (.node 2164 41225879188281733914690634907648 .leaf .leaf) (.node 2166 129 .leaf .leaf)) (.node 2174 16513 (.node 2173 40884227232557697862444852985985 .leaf .leaf) .leaf)) (.node 2190 270549121 (.node 2182 2113665 (.node 2181 40884227232557697862444852985985 .leaf .leaf) (.node 2189 40884227232557697862444852985985 .leaf .leaf)) (.node 2198 34630287489 (.node 2197 40884227232557697862444852985984 .leaf .leaf) .leaf))) (.node 2224 858561711037853938413169050753162 (.node 2221 537538692787572034993005839515648 (.node 2213 40884227232557697862444852969472 (.node 2206 4432676798593 .leaf .leaf) (.node 2214 567382630219905 .leaf .leaf)) (.node 2223 815225902978809456344243903237653 (.node 2222 250710442801326315637000255719478 .leaf .leaf) .leaf)) (.node 2231 2281898245228465175036161870154379 (.node 2229 613894588693060385529483885543424 (.node 2225 40358032 .leaf .leaf) (.node 2230 339547400981760765666222869156273 .leaf .leaf)) (.node 2233 5100814362 (.node 2232 18064330557154943192304116252728 .leaf .leaf) .leaf))))) (.node 2326 1830545360551207774522072549770368 (.node 2287 1 (.node 2262 84203649279556458304556439568 (.node 2253 658612035409767883233759267389440 (.node 2245 489704480970497945056608136462336 (.node 2238 40454941731765791086725 .leaf .leaf) (.node 2246 7741296933759648015059714 .leaf .leaf)) (.node 2261 1915133302353441780406309934333952 (.node 2254 993455131695935883896522252 .leaf .leaf) .leaf)) (.node 2278 40884227232557697862444852988829 (.node 2270 319408025254357014550350413999 (.node 2269 1180264743692264281531743584911360 .leaf .leaf) (.node 2277 700174188031844606130314459217920 .leaf .leaf)) (.node 2286 40884227232557697862444853347217 (.node 2285 339141372201849232267199610093568 .leaf .leaf) .leaf))) (.node 2309 324518553658426726783156020576256 (.node 2301 208845436387600793896581853085696 (.node 2294 40884227232557697862444859326981 (.node 2293 249140384666339921844548346576896 .leaf .leaf) (.node 2295 129 .leaf .leaf)) (.node 2303 16513 (.node 2302 40884227232557697862445125665286 .leaf .leaf) .leaf)) (.node 2313 6021978688710567323443602309138 (.node 2311 2234645723774791164452500194628129 (.node 2310 375682933142995032267376239413420 .leaf .leaf) (.node 2312 15529667674364584501840493876668 .leaf .leaf)) (.node 2319 4072790035 (.node 2318 371754078218396009911777635763206 .leaf .leaf) .leaf)))) (.node 2382 41842451461927885402255388573696 (.node 2351 72624976668147841 (.node 2342 40884227232827068949282928197632 (.node 2334 1433158657578899838170811456356352 (.node 2327 1177393765298 .leaf .leaf) (.node 2335 224339297730733 .leaf .leaf)) (.node 2350 40884227287105525178453014347776 (.node 2343 567382630219905 .leaf .leaf) .leaf)) (.node 2367 1189887617730934227073 (.node 2359 9295997013522923649 (.node 2358 40884234217041498023311592914944 .leaf .leaf) (.node 2366 40884657024874434104045516881920 .leaf .leaf)) (.node 2375 152305615069559581065345 (.node 2374 40938815077697002207895242145792 .leaf .leaf) .leaf))) (.node 2401 2124322502959462678326161801727406 (.node 2398 1788741692622875484276006160695296 (.node 2390 82090358169117159008637085024256 (.node 2383 19495118728903626376364161 .leaf .leaf) (.node 2391 2495375197299664176174612609 .leaf .leaf)) (.node 2400 1679976379194926330736443044169349 (.node 2399 416537906822965232738518511457931 .leaf .leaf) .leaf)) (.node 2408 1469559089561005545024123650133159 (.node 2406 775874592876603686535209833988096 (.node 2402 508309125668723148816 .leaf .leaf) (.node 2407 493792603072847916989702729734060 .leaf .leaf)) (.node 2410 22672925456538534153780 (.node 2409 1231869478641236084541958308729095 .leaf .leaf) .leaf)))))))
private def wnaf8PackTree_L_L_R_R : RankPackBst := (.node 2746 9295997013522923649 (.node 2569 2113665 (.node 2487 2071084134365517159009887209914368 (.node 2434 2476484559927874956772246144 (.node 2424 1682271660077049173618883773663114 (.node 2418 1376702585218187160459183 (.node 2416 652946892707180329588478097738274 (.node 2415 1384622150124009928193320557922823 .leaf .leaf) (.node 2417 2400651045446169851934078392442119 .leaf .leaf)) (.node 2423 704950184749911685565510748670093 (.node 2422 289692824473250408889693857906688 .leaf .leaf) .leaf)) (.node 2431 1259468228835142248818762777970331 (.node 2426 601759817473508572778008327 (.node 2425 937820091969798367554963090283165 .leaf .leaf) (.node 2430 2197155402845578610144160830717952 .leaf .leaf)) (.node 2433 81142018419481039551680263291396 (.node 2432 204421155809013649672178942184201 .leaf .leaf) .leaf))) (.node 2456 34630287489 (.node 2447 41523023790604182549454297254163 (.node 2439 2238453434252319134548575237032082 (.node 2438 365083372865730067631050523148288 .leaf .leaf) (.node 2440 56987268 .leaf .leaf)) (.node 2455 40884227232557698438693659515776 (.node 2448 539017346 .leaf .leaf) .leaf)) (.node 2472 567382630219905 (.node 2464 4432676798593 (.node 2463 40884227232557770487421559554048 .leaf .leaf) (.node 2471 40884227232566993859459267166208 .leaf .leaf)) (.node 2480 72624976668147841 (.node 2479 40884227233747585480211216465920 .leaf .leaf) .leaf)))) (.node 2528 319408025254357014550350413953 (.node 2503 1751059611600993743114783923634176 (.node 2491 268484609 (.node 2489 54526326489140537951289814080692 (.node 2488 2614868857948212365217263417886641 .leaf .leaf) (.node 2490 316931996412018183352349376513 .leaf .leaf)) (.node 2496 60223215727661692639372 (.node 2495 581600003345780392229646578483200 .leaf .leaf) .leaf)) (.node 2519 40884227295221214855859531677696 (.node 2511 40884237539611961336768508198912 (.node 2504 454555517845118749205009 .leaf .leaf) (.node 2512 19495118728903626376364161 .leaf .leaf)) (.node 2527 40884227253799051038344733523968 (.node 2520 2495375197299664176174612609 .leaf .leaf) .leaf))) (.node 2552 40884227232557697862444852985985 (.node 2544 40884227232557697862444852985985 (.node 2536 40884227232557697862444852985985 (.node 2535 40884227231367810244713918758912 .leaf .leaf) (.node 2543 40884227080252082792885271920640 .leaf .leaf)) (.node 2551 40884207737438968958818476621824 (.node 2545 1 .leaf .leaf) .leaf)) (.node 2561 16513 (.node 2559 40881731857360398198268678373376 (.node 2553 129 .leaf .leaf) (.node 2560 40884227232557697862444852985985 .leaf .leaf)) (.node 2568 40884227232557697862444852985985 (.node 2567 40564819207303340847894502572032 .leaf .leaf) .leaf))))) (.node 2664 491903291071048298067924720025600 (.node 2608 40884227234249328810073784320000 (.node 2586 633844832292352542018785035393 (.node 2579 50471127305720346826251062855946 (.node 2577 580019888379388756079177938260151 (.node 2576 586012155991319931163799418328589 .leaf .leaf) (.node 2578 818389977036259780784353951489555 .leaf .leaf)) (.node 2585 43469240575323733892853370980745 (.node 2584 853850285141240611933070414709504 .leaf .leaf) .leaf)) (.node 2593 224339297566905 (.node 2588 1 (.node 2587 633844644107892283495608778753 .leaf .leaf) (.node 2592 2126517387010676009705142445244416 .leaf .leaf)) (.node 2601 567382630219905 (.node 2600 40884227232761990202416210903040 .leaf .leaf) .leaf))) (.node 2633 152305615069559581065345 (.node 2624 40884246727676446627580012920832 (.node 2616 40884227384863313002613155299328 (.node 2609 72624976668147841 .leaf .leaf) (.node 2617 9295997013522923649 .leaf .leaf)) (.node 2632 40886722607755810417488414375936 (.node 2625 1189887617730934227073 .leaf .leaf) .leaf)) (.node 2649 2495375197299664176174612609 (.node 2641 19495118728903626376364161 (.node 2640 41203635257914375525763800629248 .leaf .leaf) (.node 2648 81768454466406522560096038289408 .leaf .leaf)) (.node 2657 319408025254357014550350413954 (.node 2656 81768454636282588734887299121152 .leaf .leaf) .leaf)))) (.node 2696 851861203353370157805784554012672 (.node 2674 44 (.node 2668 1180735806274499805196 (.node 2666 1179247293258172544638170897864224 (.node 2665 1464156664831509974514770201118356 .leaf .leaf) (.node 2667 633864009352318986449905025304 .leaf .leaf)) (.node 2673 83717305913971902500118748648336 (.node 2672 2120267256490573462615244949946368 .leaf .leaf) .leaf)) (.node 2688 746012378234313002780809836363776 (.node 2681 81486184852854411659307783621008 (.node 2680 1098434100378232200960192116948992 .leaf .leaf) (.node 2682 6529 .leaf .leaf)) (.node 2690 16513 (.node 2689 40884227232557697862445161531035 .leaf .leaf) .leaf))) (.node 2721 40884227232557770487421523820544 (.node 2706 270549121 (.node 2698 2113665 (.node 2697 40884227232557697862479483273480 .leaf .leaf) (.node 2705 40884227232557697866877529786633 .leaf .leaf)) (.node 2714 34630287489 (.node 2713 40884227232557698429827483783936 .leaf .leaf) .leaf)) (.node 2737 40884227233747585480213363949568 (.node 2729 40884227232566993859458669477888 (.node 2722 4432676798593 .leaf .leaf) (.node 2730 567382630219905 .leaf .leaf)) (.node 2745 40884227384863312936986055016448 (.node 2738 72624976668147841 .leaf .leaf) .leaf)))))) (.node 2907 2495375197299664176174612609 (.node 2817 122962108222138251945180210921472 (.node 2772 81132114596925933546817082900610 (.node 2762 286868142121177367785062676776489 (.node 2756 858556526382497235086429380545044 (.node 2754 531495192651503077558452727765135 (.node 2753 911463975142517195387218885083136 .leaf .leaf) (.node 2755 2088885963726116956452791292956207 .leaf .leaf)) (.node 2761 1758665418833030313173063475134464 (.node 2757 656647751701 .leaf .leaf) .leaf)) (.node 2769 2517603788046223769997759202983936 (.node 2764 122338244778275907428262707495172 (.node 2763 244052823005443260645094109825559 .leaf .leaf) (.node 2765 4467309183105 .leaf .leaf)) (.node 2771 81449085276603067013796882055554 (.node 2770 204096776078687465550739394364550 .leaf .leaf) .leaf))) (.node 2794 40884227232557697862444852986114 (.node 2785 163856743283601192226527572393984 (.node 2777 939351658073555865292101562400768 (.node 2773 562984317354112 .leaf .leaf) (.node 2778 4971557516549835150755906053 .leaf .leaf)) (.node 2793 81768766516712808515583558549504 (.node 2786 319408025254357014550350413954 .leaf .leaf) .leaf)) (.node 2809 82204170368706391774401444970496 (.node 2802 40884227232557697862444853002498 (.node 2801 81776210628562813046555458666496 .leaf .leaf) (.node 2803 1 .leaf .leaf)) (.node 2811 129 (.node 2810 40884227232557697862444855099650 .leaf .leaf) .leaf)))) (.node 2851 13229038289026 (.node 2835 270549121 (.node 2826 40884227232557697862479483273475 (.node 2819 16513 (.node 2818 40884227232557697862445123535106 .leaf .leaf) (.node 2825 162259276829213363391578010288128 .leaf .leaf)) (.node 2834 40884227232557697866877529784708 (.node 2827 2113665 .leaf .leaf) .leaf)) (.node 2845 633844644107892226321004134401 (.node 2843 41523023939063482506206678991365 (.node 2842 406611391699426117741707268671104 .leaf .leaf) (.node 2844 633844796422658606062526038273 .leaf .leaf)) (.node 2850 82407231677692411699594340614144 (.node 2846 1 .leaf .leaf) .leaf))) (.node 2882 40884227232557697871206315720704 (.node 2867 72624976668147841 (.node 2859 1130366945476867 (.node 2858 81768473809109173809156894752768 .leaf .leaf) (.node 2866 40884227232557698997281779351552 .leaf .leaf)) (.node 2875 9295997013522923649 (.node 2874 40884227232557697867014427639808 .leaf .leaf) .leaf)) (.node 2898 40884227232557697295062222766080 (.node 2890 40884227232557697858012176187392 (.node 2883 1189887617730934227073 .leaf .leaf) (.node 2891 152305615069559581065345 .leaf .leaf)) (.node 2906 40884227232557625237468184838144 (.node 2899 19495118728903626376364161 .leaf .leaf) .leaf))))) (.node 2988 567382630219905 (.node 2942 19373510369474566817644551 (.node 2932 372737054908721363474148250174771 (.node 2923 40884227232557697862444852985985 (.node 2915 319408025254357014550350413953 (.node 2914 40884227232548401865431330062336 .leaf .leaf) (.node 2922 40884227231367810244713918758912 .leaf .leaf)) (.node 2931 1871386904869984469856577280267788 (.node 2930 1434367273597020914908723465420800 .leaf .leaf) .leaf)) (.node 2939 699503650436158446903510681983011 (.node 2934 8390705188603400594971176 (.node 2933 938799844159600593951440614134948 .leaf .leaf) (.node 2938 1186619997016765550222906130169856 .leaf .leaf)) (.node 2941 4753941265275985011889146020893 (.node 2940 575528444517172919122058686350230 .leaf .leaf) .leaf))) (.node 2963 40884227232557697924581244197653 (.node 2954 567907468902246771870523036008448 (.node 2947 655079036343093353935577711200278 (.node 2946 410084969173832211384183486939136 .leaf .leaf) (.node 2948 445201 .leaf .leaf)) (.node 2956 31475841 (.node 2955 2231493696645668707949405739893650 .leaf .leaf) .leaf)) (.node 2979 40884227232557771222380385189888 (.node 2971 40884227232557703563693460325504 (.node 2964 270549121 .leaf .leaf) (.node 2972 34630287489 .leaf .leaf)) (.node 2987 40884227232566993859469224443904 (.node 2980 4432676798593 .leaf .leaf) .leaf)))) (.node 3035 939460629234773105519185417469952 (.node 3019 981912841313197834903757869023232 (.node 3004 9295997013522923649 (.node 2996 72624976668147841 (.node 2995 40884227233747585480221148577792 .leaf .leaf) (.node 3003 40884227384863312937810688737280 .leaf .leaf)) (.node 3012 1189887617730934227073 (.node 3011 40884246727676427346544108240896 .leaf .leaf) .leaf)) (.node 3023 241899537563705 (.node 3021 2077392601381193380944734444473258 (.node 3020 536863499527615817054253168019386 .leaf .leaf) (.node 3022 16479806011385854271678517992492 .leaf .leaf)) (.node 3028 119421851250760317235759932 (.node 3027 2528379573537906319738929563041792 .leaf .leaf) .leaf))) (.node 3060 40884227232557697862444853002628 (.node 3051 328706314556628306400873388441600 (.node 3043 669669146464385297388570998210560 (.node 3036 10331636068363833636635252751 .leaf .leaf) (.node 3044 958224075763071342787231288599 .leaf .leaf)) (.node 3059 204743115868353295840300903694336 (.node 3052 81453998351152499109994965320068 .leaf .leaf) .leaf)) (.node 3069 129 (.node 3067 82741436345756246813707664883712 (.node 3061 1 .leaf .leaf) (.node 3068 40884227232557697862444855099650 .leaf .leaf)) (.node 3076 40884227232557697862445123535106 (.node 3075 123912846172309423996302738325504 .leaf .leaf) .leaf)))))))
private def wnaf8PackTree_L_L_R : RankPackBst := (.node 2414 652238594343763471463802334085120 wnaf8PackTree_L_L_R_L wnaf8PackTree_L_L_R_R)
private def wnaf8PackTree_L_L : RankPackBst := (.node 1705 1383034314273947846762822941802496 wnaf8PackTree_L_L_L wnaf8PackTree_L_L_R)
private def wnaf8PackTree_L_R_L_L : RankPackBst := (.node 3406 40956535983086292180045609828352 (.node 3230 34630287489 (.node 3141 40566496338152987674272 (.node 3118 338499950326017241594850204537005 (.node 3108 251331831251845313410727845920768 (.node 3092 40884227232557697866877529784708 (.node 3084 40884227232557697862479483273475 (.node 3083 162259276829213363391578010288128 .leaf .leaf) (.node 3085 2113665 .leaf .leaf)) (.node 3100 40884227232557698429827483222528 (.node 3093 270549121 .leaf .leaf) (.node 3101 34630287489 .leaf .leaf))) (.node 3112 4878 (.node 3110 535375492720869066711547949236745 (.node 3109 371778314464500424059364265214509 .leaf .leaf) (.node 3111 1354500168563899005100146706071985 .leaf .leaf)) (.node 3117 45662875422309993494930966938787 (.node 3116 253626719122827702373141398421504 .leaf .leaf) .leaf))) (.node 3128 19110194 (.node 3125 651600457578947822658344519946666 (.node 3120 149298 (.node 3119 164230950235143416035953422403213 .leaf .leaf) (.node 3124 1305051478204412375670500209197056 .leaf .leaf)) (.node 3127 257762175245796811866101502183060 (.node 3126 1791202872488521100037965659018891 .leaf .leaf) .leaf)) (.node 3135 18064562713413607428185211551783 (.node 3133 339518385251266516369510796285197 (.node 3132 896258998972992359154419318652928 .leaf .leaf) (.node 3134 816076054645519515679710251206068 .leaf .leaf)) (.node 3140 502030164978357449542833369251840 (.node 3136 5100814381 .leaf .leaf) .leaf)))) (.node 3196 1872423923500394797953722160775168 (.node 3172 163539425629227464526770934382592 (.node 3157 119387364973719235309198616 (.node 3149 5164178701397089730072634 (.node 3148 1961489320360907076770617205194752 .leaf .leaf) (.node 3156 1832777989671311277555080237154304 .leaf .leaf)) (.node 3165 9962005670469753147312144901 (.node 3164 935251481994920093721620847263744 .leaf .leaf) .leaf)) (.node 3188 81775959171992333203687119781888 (.node 3180 163541882295177408111451769405440 (.node 3173 636359362118378899296460276356 .leaf .leaf) (.node 3181 40884227232557697862444852986115 .leaf .leaf)) (.node 3190 1 (.node 3189 40884227232557697862444853002498 .leaf .leaf) .leaf))) (.node 3206 278673 (.node 3200 19345174369137493970829313 (.node 3198 54216841467984041190888739573166 (.node 3197 699474233615899067837506651032611 .leaf .leaf) (.node 3199 633844645288484464517275864705 .leaf .leaf)) (.node 3205 46588952811461046819001323243539 (.node 3204 1301560253784334537986740016119808 .leaf .leaf) .leaf)) (.node 3221 40884227232557697867156499651342 (.node 3213 40884227232557697862896655865630 (.node 3212 2028240960365167042394725128601600 .leaf .leaf) (.node 3214 2113665 .leaf .leaf)) (.node 3229 40884227232557698429827484064000 (.node 3222 270549121 .leaf .leaf) .leaf))))) (.node 3318 40884227232557697862444853002498 (.node 3286 2683641744131345850026918278317572 (.node 3261 40884227384863312936470658940928 (.node 3246 567382630219905 (.node 3238 4432676798593 (.node 3237 40884227232557770487421536092160 .leaf .leaf) (.node 3245 40884227232566993859458780626944 .leaf .leaf)) (.node 3254 72624976668147841 (.node 3253 40884227233747585480224369803264 .leaf .leaf) .leaf)) (.node 3277 40886722607755070701249618771968 (.node 3269 40884246727676427337748015218688 (.node 3262 9295997013522923649 .leaf .leaf) (.node 3270 1189887617730934227073 .leaf .leaf)) (.node 3285 1840420935061950521495801491881984 (.node 3278 152305615069559581065345 .leaf .leaf) .leaf))) (.node 3296 316951336867767753701811306754 (.node 3293 936291503789937365469951862767616 (.node 3288 86962850894749279334093130073999 (.node 3287 85035127841948714321449878426898 .leaf .leaf) (.node 3289 571828221264011 .leaf .leaf)) (.node 3295 40983281778523586066996479639833 (.node 3294 1988376856531537120591565388269338 .leaf .leaf) .leaf)) (.node 3309 2160411216885766186163408396615680 (.node 3301 828125368109686337972668469346304 (.node 3297 72061992621326338 .leaf .leaf) (.node 3302 8559156290801709317682203172631 .leaf .leaf)) (.node 3317 81868417818676460042968648122368 (.node 3310 40884227232557697862444852986168 .leaf .leaf) .leaf)))) (.node 3359 34630287489 (.node 3335 16513 (.node 3327 129 (.node 3325 98379094922009170446233402081280 (.node 3319 1 .leaf .leaf) (.node 3326 40884227232557697862444855099650 .leaf .leaf)) (.node 3334 40884227232557697862445123535106 (.node 3333 224057243590339546714542291550208 .leaf .leaf) .leaf)) (.node 3350 40884227232557697866877529784710 (.node 3342 40884227232557697862479483273477 (.node 3341 405648192073033408478945025720320 .leaf .leaf) (.node 3343 2113665 .leaf .leaf)) (.node 3358 40884227232557698429827483222528 (.node 3351 270549121 .leaf .leaf) .leaf))) (.node 3378 16434 (.node 3375 862973768342337165693202119165330 (.node 3367 4432676798593 (.node 3366 40884227232557770487421523263488 .leaf .leaf) (.node 3374 332478743127117515883128708661248 .leaf .leaf)) (.node 3377 5070621762616794509383968112677 (.node 3376 17843965587278711172597072055564 .leaf .leaf) .leaf)) (.node 3391 313676283284529417137 (.node 3383 2462419276953634841 (.node 3382 1788709741025232734818807087890432 .leaf .leaf) (.node 3390 493869257445146992436182427631616 .leaf .leaf)) (.node 3399 1189887617730934227073 (.node 3398 40884893218504597206308199858176 .leaf .leaf) .leaf)))))) (.node 3576 40884227232557697862444853002769 (.node 3481 202933037834292561575429949621002 (.node 3455 40884227232557697862444855099650 (.node 3431 319408025254357014550350413954 (.node 3422 90350456724702496395255751901184 (.node 3414 55526798131939604757318798934016 (.node 3407 152305615069559581065345 .leaf .leaf) (.node 3415 19495118728903626376364161 .leaf .leaf)) (.node 3430 81768456141536905149586710986752 (.node 3423 2495375197299664176174612609 .leaf .leaf) .leaf)) (.node 3447 40884227232557697862444853002498 (.node 3439 40884227232557697862444852986114 (.node 3438 81768765761134171256440324358144 .leaf .leaf) (.node 3446 81808397069584232933702835896320 .leaf .leaf)) (.node 3454 82761243386384812898106050871296 (.node 3448 1 .leaf .leaf) .leaf))) (.node 3470 365083372865730067631050523148288 (.node 3464 773593857779891447865289608512775 (.node 3462 326420029558769070885401075384320 (.node 3456 129 .leaf .leaf) (.node 3463 1953143437184832888588416692978442 .leaf .leaf)) (.node 3466 94359288275619793947699894162 (.node 3465 2195262304377743685260158765451696 .leaf .leaf) .leaf)) (.node 3474 2916866908285725236842279460278 (.node 3472 777511265684898361627130827278512 (.node 3471 1760185167739973549730483046291213 .leaf .leaf) (.node 3473 330256122299874619279169592544299 .leaf .leaf)) (.node 3480 827194789165267776247323018153872 (.node 3479 586100392743077396758569876048417 .leaf .leaf) .leaf)))) (.node 3535 40886722607755080271398826934272 (.node 3504 2819251167576451 (.node 3495 1629986045138595646856489102262272 (.node 3487 1635415606068772700668038945572608 (.node 3482 202836476192571210153536587301504 .leaf .leaf) (.node 3488 518116870194 .leaf .leaf)) (.node 3503 407247746923375454310751864356864 (.node 3496 66731240593677 .leaf .leaf) .leaf)) (.node 3520 9295997013522923649 (.node 3512 72624976668147841 (.node 3511 40884227259039314305438569201664 .leaf .leaf) (.node 3519 40884227386062592415881054126080 .leaf .leaf)) (.node 3528 1189887617730934227073 (.node 3527 40884246727676428635171735994368 .leaf .leaf) .leaf))) (.node 3554 950757295345541193014546825473 (.node 3551 1430028974100316220649636913741824 (.node 3543 41203635257821565344642949447680 (.node 3536 152305615069559581065345 .leaf .leaf) (.node 3544 19495118728903626376364161 .leaf .leaf)) (.node 3553 42161781354290025316728023580933 (.node 3552 83048486737351919895221710980798 .leaf .leaf) .leaf)) (.node 3567 369270673918773011334195562151936 (.node 3559 828222066193586738655048148975616 (.node 3555 72066390399401985 .leaf .leaf) (.node 3560 1270165339489368163290513874711 .leaf .leaf)) (.node 3575 2805989440245983647579784047755264 (.node 3568 40884227232557697862444852986132 .leaf .leaf) .leaf))))) (.node 3652 2416148486 (.node 3617 34630287489 (.node 3593 16513 (.node 3585 129 (.node 3583 81899637119042188226776260411392 (.node 3577 1 .leaf .leaf) (.node 3584 40884227232557697862444855099650 .leaf .leaf)) (.node 3592 40884227232557697862445123535106 (.node 3591 98559834167744835966368674217984 .leaf .leaf) .leaf)) (.node 3608 40884227232557697866877529784578 (.node 3600 40884227232557697862479483273474 (.node 3599 81129638414606681695789005144064 .leaf .leaf) (.node 3601 2113665 .leaf .leaf)) (.node 3616 40884227232557698429827483205888 (.node 3609 270549121 .leaf .leaf) .leaf))) (.node 3642 1599813189138653507803407413135661 (.node 3633 567382630219905 (.node 3625 4432676798593 (.node 3624 40884227232557770487421521133568 .leaf .leaf) (.node 3632 40884227232566993859458375876608 .leaf .leaf)) (.node 3641 1509889279541937850847601409677839 (.node 3640 1018976148444944543853262843936768 .leaf .leaf) .leaf)) (.node 3649 2600360096534638223333922647053576 (.node 3644 115445015 (.node 3643 655803902770308668618077783580309 .leaf .leaf) (.node 3648 492284310993802621812771064381440 .leaf .leaf)) (.node 3651 18064330557154943192294453166124 (.node 3650 2281808744218659650825763626259472 .leaf .leaf) .leaf)))) (.node 3705 40884227232557697862444853002498 (.node 3680 83449970605698684445304438128640 (.node 3665 2278702093302230998534970 (.node 3657 32006343469298463410060 (.node 3656 372754099132598667507610603749376 .leaf .leaf) (.node 3664 573065812879560105155194423083008 .leaf .leaf)) (.node 3673 38856821380780882649144597 (.node 3672 652662128072061386063404939083776 .leaf .leaf) .leaf)) (.node 3696 81769230744227540533186645721088 (.node 3688 81768460529795959356204525813760 (.node 3681 2495375197299664176174612609 .leaf .leaf) (.node 3689 319408025254357014550350413954 .leaf .leaf)) (.node 3704 81776674856077545064158545838080 (.node 3697 40884227232557697862444852986114 .leaf .leaf) .leaf))) (.node 3722 16513 (.node 3714 129 (.node 3712 82132369846427839718457295765504 (.node 3706 1 .leaf .leaf) (.node 3713 40884227232557697862444855099650 .leaf .leaf)) (.node 3721 40884227232557697862445123535106 (.node 3720 123595933522252366645928562524160 .leaf .leaf) .leaf)) (.node 3731 20917414861926420821907937201166 (.node 3729 781272394555913143983186931160845 (.node 3728 446213011280336749326839528292352 .leaf .leaf) (.node 3730 375024386395979017184210273540748 .leaf .leaf)) (.node 3737 1345453144539769140269897073463068 (.node 3732 950795997500195727953157586962 .leaf .leaf) .leaf)))))))
private def wnaf8PackTree_L_R_L_R : RankPackBst := (.node 4060 19495118728903626376364161 (.node 3883 4432676798593 (.node 3829 10758082850118867093136 (.node 3794 152305615069559581065345 (.node 3769 40884227233747585480315637858304 (.node 3754 8831260196995 (.node 3746 103622427011 (.node 3745 123962462312183709814812783740672 .leaf .leaf) (.node 3753 122333313116012529747730602164224 .leaf .leaf)) (.node 3762 567382630219905 (.node 3761 40884227232567067056286157766656 .leaf .leaf) .leaf)) (.node 3785 40884246727676427346544108240896 (.node 3777 40884227384863312936986055016448 (.node 3770 72624976668147841 .leaf .leaf) (.node 3778 9295997013522923649 .leaf .leaf)) (.node 3793 40886722607755070701249618771968 (.node 3786 1189887617730934227073 .leaf .leaf) .leaf))) (.node 3819 1676198648155900142984771792438920 (.node 3810 2495375197299664176174612609 (.node 3802 19495118728903626376364161 (.node 3801 41203635257821421229454873591808 .leaf .leaf) (.node 3809 81768454466314288839727490531328 .leaf .leaf)) (.node 3818 1786509203771031169536486331761798 (.node 3817 325251511330277015052433630429184 .leaf .leaf) .leaf)) (.node 3826 2078038572445172909322049220136712 (.node 3821 84047319951850342406 (.node 3820 652639574687258250834751835899146 .leaf .leaf) (.node 3825 1473034814898890523454182080380928 .leaf .leaf)) (.node 3828 1150767269351106240231711428479785 (.node 3827 290004865630858443131716142057388 .leaf .leaf) .leaf)))) (.node 3852 212343932919096209979008792723972 (.node 3842 1185640192876312983844826548454935 (.node 3836 1913903395167080519171017223277319 (.node 3834 1871441507062393285470694773591460 (.node 3833 936251653202706986481925033558016 .leaf .leaf) (.node 3835 774683441801312537129375626413363 .leaf .leaf)) (.node 3841 701421778019253605278943381815296 (.node 3837 2888035103964335450577436 .leaf .leaf) .leaf)) (.node 3849 539385330397111610336847213887488 (.node 3844 414280156561758120349992013368979 (.node 3843 384133403197789970194229327204654 .leaf .leaf) (.node 3845 369063919703651729179219887 .leaf .leaf)) (.node 3851 1748740061848496241686958039403293 (.node 3850 1956020314630882329452681000849553 .leaf .leaf) .leaf))) (.node 3866 122652720535623383715720855259406 (.node 3859 122657633760070914593625729237636 (.node 3857 567907468902246771870523036008448 (.node 3853 7505770637768707629597639306 .leaf .leaf) (.node 3858 244986176301307641402754083608333 .leaf .leaf)) (.node 3861 319447014301855146546850480642 (.node 3860 244661595431184973052401279893893 .leaf .leaf) .leaf)) (.node 3874 122650186475971368668043210426752 (.node 3868 81132114598106667598271563710594 (.node 3867 81449085428917832280694660841859 .leaf .leaf) (.node 3869 40567295389622591010072722145408 .leaf .leaf)) (.node 3882 40884227232557771059237367365632 (.node 3875 68994220289 .leaf .leaf) .leaf))))) (.node 3978 122962108222138251945180210921472 (.node 3930 47904357935489434888385163427840 (.node 3908 51453759349514612938458670601867 (.node 3899 72624976668147841 (.node 3891 567382630219905 (.node 3890 40884227232566993859459189571584 .leaf .leaf) (.node 3898 40884227233747585480211216465920 .leaf .leaf)) (.node 3907 328730518506645839140918127299761 (.node 3906 505186408570246117832264786116608 .leaf .leaf) .leaf)) (.node 3915 31889016988770098367648 (.node 3910 268861441 (.node 3909 316932068428107047114439081985 .leaf .leaf) (.node 3914 2366402061183754411603464906866688 .leaf .leaf)) (.node 3923 152305615069559581065345 (.node 3922 40938838067516683814285583843328 .leaf .leaf) .leaf))) (.node 3955 40884227232557697862444852986114 (.node 3946 122974605104383874958245417189376 (.node 3938 163536931822372418634357506310144 (.node 3931 19495118728903626376364161 .leaf .leaf) (.node 3939 2495375197299664176174612609 .leaf .leaf)) (.node 3954 81768513397869326702600104443904 (.node 3947 319408025254357014550350413954 .leaf .leaf) .leaf)) (.node 3970 82090279885092136789110725541888 (.node 3963 40884227232557697862444853002498 (.node 3962 81771007411835191682587523284992 .leaf .leaf) (.node 3964 1 .leaf .leaf)) (.node 3972 129 (.node 3971 40884227232557697862444855099650 .leaf .leaf) .leaf)))) (.node 4007 1 (.node 3996 454475430973757899757231840286739 (.node 3987 40884227232557697862479483273475 (.node 3980 16513 (.node 3979 40884227232557697862445123535106 .leaf .leaf) (.node 3986 162259276829213363391578010288128 .leaf .leaf)) (.node 3995 371754078218396009911777635763206 (.node 3988 2113665 .leaf .leaf) .leaf)) (.node 4004 41023864526083537835213627530162 (.node 3998 48886758994720877822174338259727 (.node 3997 2194652780185364134031036305377673 .leaf .leaf) (.node 4003 1830545360551207774522072549770368 .leaf .leaf)) (.node 4006 317783077828924430015866617874 (.node 4005 317667172426473583594426091925 .leaf .leaf) .leaf))) (.node 4035 40884234217041498023311592914944 (.node 4020 567382630219905 (.node 4012 224339297730733 (.node 4011 1433158657578899838170811456356352 .leaf .leaf) (.node 4019 40884227232827068949282928197632 .leaf .leaf)) (.node 4028 72624976668147841 (.node 4027 40884227287105525178453014347776 .leaf .leaf) .leaf)) (.node 4051 40938815077697002207895242145792 (.node 4043 40884657024874434104045516881920 (.node 4036 9295997013522923649 .leaf .leaf) (.node 4044 1189887617730934227073 .leaf .leaf)) (.node 4059 41842451461927885402255388573696 (.node 4052 152305615069559581065345 .leaf .leaf) .leaf)))))) (.node 4221 40884227232557697862444853002756 (.node 4148 40884227232566993859458652700672 (.node 4100 122016341831844890157952962726085 (.node 4085 325504020273173384425759835196551 (.node 4076 319408025254357014550350413954 (.node 4068 2495375197299664176174612609 (.node 4067 82090358169117159008637085024256 .leaf .leaf) (.node 4075 81768454923166352569218245853184 .leaf .leaf)) (.node 4084 2083515392228687288815988123277240 (.node 4083 1179921215739847289273683388923904 .leaf .leaf) .leaf)) (.node 4092 82087862554244420256691227710993 (.node 4087 1180735744701848649731 (.node 4086 18697885044895713567851524686211 .leaf .leaf) (.node 4091 663647391717378194575072277037056 .leaf .leaf)) (.node 4099 1112385684620978436658305246953472 (.node 4093 3 .leaf .leaf) .leaf))) (.node 4117 2113665 (.node 4109 16513 (.node 4107 2193986276345008036640419072704512 (.node 4101 257 .leaf .leaf) (.node 4108 40884227232557697862445162037695 .leaf .leaf)) (.node 4116 40884227232557697862479483273526 (.node 4115 770731564938763476109995548868608 .leaf .leaf) .leaf)) (.node 4133 34630287489 (.node 4125 270549121 (.node 4124 40884227232557697866877529784747 .leaf .leaf) (.node 4132 40884227232557698429827483229056 .leaf .leaf)) (.node 4141 4432676798593 (.node 4140 40884227232557770487421523296256 .leaf .leaf) .leaf)))) (.node 4183 532453782461637162246943743267763 (.node 4173 950136800790291828982534906632371 (.node 4164 40884227384863312936470658940928 (.node 4156 40884227233747585480210679595008 (.node 4149 567382630219905 .leaf .leaf) (.node 4157 72624976668147841 .leaf .leaf)) (.node 4172 896878570725833006810584108236800 (.node 4165 9295997013522923649 .leaf .leaf) .leaf)) (.node 4180 1949040420464821993478484595310592 (.node 4175 1345334363066102719807332427979788 (.node 4174 2085082873965220324206800330163631 .leaf .leaf) (.node 4176 659868978445 .leaf .leaf)) (.node 4182 1590640182958073348461359432271245 (.node 4181 1504104967406467564631442491982486 .leaf .leaf) .leaf))) (.node 4196 613991280405325097357673798565888 (.node 4190 1095570536679969665494909364668946 (.node 4188 530937958369786738241845315239936 (.node 4184 4436269941889 .leaf .leaf) (.node 4189 410451691099331416632246556529806 .leaf .leaf)) (.node 4192 562984350908544 (.node 4191 649039584254751377016430532772007 .leaf .leaf) .leaf)) (.node 4212 1668270630903520465896954593804288 (.node 4204 702652621976834627170700976193536 (.node 4197 14875984562101372892899591213 .leaf .leaf) (.node 4205 319408025254357014550350413963 .leaf .leaf)) (.node 4220 287861737069829306956516895490048 (.node 4213 40884227232557697862444852988817 .leaf .leaf) .leaf))))) (.node 4309 40886722607755070138299665350656 (.node 4262 41218493259547237251555447063959 (.node 4238 16513 (.node 4230 129 (.node 4228 87574354259126371406913845854208 (.node 4222 1 .leaf .leaf) (.node 4229 40884227232557697862444855099650 .leaf .leaf)) (.node 4237 40884227232557697862445123535106 (.node 4236 216451339988970170305562072317952 .leaf .leaf) .leaf)) (.node 4253 40884227232557697866877529784708 (.node 4245 40884227232557697862479483273475 (.node 4244 243388915243820045087367015432192 .leaf .leaf) (.node 4246 2113665 .leaf .leaf)) (.node 4261 1720247612124914375490509734103936 (.node 4254 270549121 .leaf .leaf) .leaf))) (.node 4278 567382630219905 (.node 4269 123600925331646955352225057341440 (.node 4264 633844644107892221922957623297 (.node 4263 633844798783841843030582673665 .leaf .leaf) (.node 4265 1 .leaf .leaf)) (.node 4277 40884227232568294843308746735616 (.node 4270 13229038289026 .leaf .leaf) .leaf)) (.node 4294 9295997013522923649 (.node 4286 72624976668147841 (.node 4285 40884227233747585480458445520896 .leaf .leaf) (.node 4293 40884227384863313002956752683008 .leaf .leaf)) (.node 4302 1189887617730934227073 (.node 4301 40884246727676427333349968707584 .leaf .leaf) .leaf)))) (.node 4353 458106661336129011253635 (.node 4334 319408025254357014550350413954 (.node 4325 81768454466305065467690635755520 (.node 4317 41203635257821349171860835663872 (.node 4310 152305615069559581065345 .leaf .leaf) (.node 4318 19495118728903626376364161 .leaf .leaf)) (.node 4333 81768454617393122803408718266368 (.node 4326 2495375197299664176174612609 .leaf .leaf) .leaf)) (.node 4350 903277945653050332702899008342576 (.node 4342 40884227232557697862444852986114 (.node 4341 81768473956664461775323279654912 .leaf .leaf) (.node 4349 1429714592016245496149915878817792 .leaf .leaf)) (.node 4352 163856336298288966301383573717638 (.node 4351 163541880185718882747946243398022 .leaf .leaf) .leaf))) (.node 4366 122652681777971850484279340451483 (.node 4360 633922016541012371266582151556 (.node 4358 690916779694902523037338134977168 (.node 4357 895629811382344062805117990076416 .leaf .leaf) (.node 4359 122655157729208657129199380791830 .leaf .leaf)) (.node 4365 2200324529346149183647902588731392 (.node 4361 19345174441195088277192707 .leaf .leaf) .leaf)) (.node 4375 4211073 (.node 4373 851861203353370157805784554012672 (.node 4367 49539 .leaf .leaf) (.node 4374 81454037037972289904818799201718 .leaf .leaf)) (.node 4383 270549121 (.node 4382 40884227232557697866912432751499 .leaf .leaf) .leaf)))))))
private def wnaf8PackTree_L_R_L : RankPackBst := (.node 3738 7294177167 wnaf8PackTree_L_R_L_L wnaf8PackTree_L_R_L_R)
private def wnaf8PackTree_L_R_R_L : RankPackBst := (.node 4720 285873761679428752461720297930752 (.node 4552 934033387372585320917449482832810 (.node 4487 122652681697691612965181338011784 (.node 4441 5070911941412346643793144645509 (.node 4422 40884227384863312936470658940928 (.node 4406 40884227232566993859458648506368 (.node 4398 40884227232557770487421523312640 (.node 4391 34630287489 .leaf .leaf) (.node 4399 4432676798593 .leaf .leaf)) (.node 4414 40884227233747585480210679595008 (.node 4407 567382630219905 .leaf .leaf) (.node 4415 72624976668147841 .leaf .leaf))) (.node 4438 286820958674114690652732338995200 (.node 4430 40884246727676427337748015218688 (.node 4423 9295997013522923649 .leaf .leaf) (.node 4431 1189887617730934227073 .leaf .leaf)) (.node 4440 1382398537623469840516868347266443 (.node 4439 1707862930072082457156899406615426 .leaf .leaf) .leaf))) (.node 4463 10889485942854427444105609742383 (.node 4454 1225590795893046997433244958326784 (.node 4446 374611261805805424879885516537856 (.node 4442 39595840471085 .leaf .leaf) (.node 4447 990886007521234945927643404 .leaf .leaf)) (.node 4462 1099110350103649351074344121401344 (.node 4455 127162256857079793138754848272 .leaf .leaf) .leaf)) (.node 4479 894020606149785175013053599960721 (.node 4471 1386248664575015618764964522317725 (.node 4470 497278295099826808678785321271296 .leaf .leaf) (.node 4478 1353249472984039899661813183152128 .leaf .leaf)) (.node 4486 1871720773558080701957579458215936 (.node 4480 6 .leaf .leaf) .leaf)))) (.node 4529 2001730324535028494694485122665138 (.node 4504 2113665 (.node 4496 32899 (.node 4494 736188086082544224919210386522112 (.node 4488 515 .leaf .leaf) (.node 4495 41201178871662398594734505394822 .leaf .leaf)) (.node 4503 40884227232557697862479755936517 (.node 4502 770731564938763476109995548868608 .leaf .leaf) .leaf)) (.node 4520 34630287489 (.node 4512 270549121 (.node 4511 40884227232557697866877529784966 .leaf .leaf) (.node 4519 40884227232557698429827483222784 .leaf .leaf)) (.node 4528 1554180489909385114784438483081493 (.node 4527 662367480399330310634674279563264 .leaf .leaf) .leaf))) (.node 4539 90501 (.node 4536 1633754175201972958608078665915572 (.node 4531 1178 (.node 4530 587571091198305485335378859788557 .leaf .leaf) (.node 4535 329302131713230775119656391802880 .leaf .leaf)) (.node 4538 2029877699805941674004898469989164 (.node 4537 1791299358823695159775937501141269 .leaf .leaf) .leaf)) (.node 4546 128352161466021043598336079529881 (.node 4544 2118293846251619687011204393997371 (.node 4543 534458602299829473695978773020672 .leaf .leaf) (.node 4545 1594425013561736102704296986707233 .leaf .leaf)) (.node 4551 626905526508063841697430794928128 (.node 4547 2116867 .leaf .leaf) .leaf))))) (.node 4632 40884227232557697862514412440338 (.node 4599 81768474410011644130809220169728 (.node 4568 152305615069559581065345 (.node 4559 285882891023452234674631629340672 (.node 4554 316951336864092816410169851906 (.node 4553 40886722455468045373986526220419 .leaf .leaf) (.node 4555 268451842 .leaf .leaf)) (.node 4567 40939763207444355020393996615680 (.node 4560 5912398224585289532038 .leaf .leaf) .leaf)) (.node 4584 2495375197299664176174612609 (.node 4576 19495118728903626376364161 (.node 4575 41206150329180225698538205478912 .leaf .leaf) (.node 4583 81768454469035183590599649394688 .leaf .leaf)) (.node 4592 319408025254357014550350413954 (.node 4591 81768454638643771976322121728000 .leaf .leaf) .leaf))) (.node 4617 40894169438636704966307032924694 (.node 4609 1 (.node 4607 81770968726208964014453932687360 (.node 4600 40884227232557697862444852986114 .leaf .leaf) (.node 4608 40884227232557697862444853002498 .leaf .leaf)) (.node 4616 2151250559736622405788949335579316 (.node 4615 1186632376417158404025655121412096 .leaf .leaf) .leaf)) (.node 4624 41518091675316366177076475217563 (.node 4619 19343993849574370865856516 (.node 4618 317009365303362824030897848707 .leaf .leaf) (.node 4623 1232790208721953092955543867228160 .leaf .leaf)) (.node 4631 567907468902246771870523036008448 (.node 4625 49283 .leaf .leaf) .leaf)))) (.node 4688 40884246727676427337748015218688 (.node 4657 4432676798593 (.node 4648 40884227232557698429827483982720 (.node 4640 40884227232557697866912450267447 (.node 4633 2113665 .leaf .leaf) (.node 4641 270549121 .leaf .leaf)) (.node 4656 40884227232557770487421524099072 (.node 4649 34630287489 .leaf .leaf) .leaf)) (.node 4673 72624976668147841 (.node 4665 567382630219905 (.node 4664 40884227232566993859458648506368 .leaf .leaf) (.node 4672 40884227233747585480210679595008 .leaf .leaf)) (.node 4681 9295997013522923649 (.node 4680 40884227384863312936470658940928 .leaf .leaf) .leaf))) (.node 4707 82404755797604474005178080592386 (.node 4704 1058897799002567033156175206023168 (.node 4696 40886722607755070701249618771968 (.node 4689 1189887617730934227073 .leaf .leaf) (.node 4697 152305615069559581065345 .leaf .leaf)) (.node 4706 82253746607930961388327498940818 (.node 4705 1022066104955574250882861151487374 .leaf .leaf) .leaf)) (.node 4714 40889198335537320706657512112389 (.node 4712 936925273644460680265053262315520 (.node 4708 567417528942722 .leaf .leaf) (.node 4713 162900568912106263268964947872794 .leaf .leaf)) (.node 4716 72061992621326338 (.node 4715 316951336864092816405876982018 .leaf .leaf) .leaf)))))) (.node 4891 1627153599508608331917232196192432 (.node 4802 363687799204955014 (.node 4761 40884227232557697862479483273475 (.node 4744 82127418086270698197357699268608 (.node 4736 81778531766136473134570894524416 (.node 4728 163858897099466222897991207878656 (.node 4721 636359362118378899296735003267 .leaf .leaf) (.node 4729 40884227232557697862444852986115 .leaf .leaf)) (.node 4738 1 (.node 4737 40884227232557697862444853002498 .leaf .leaf) .leaf)) (.node 4753 40884227232557697862445123535106 (.node 4746 129 (.node 4745 40884227232557697862444855099650 .leaf .leaf) (.node 4752 123595933522252366645928562524160 .leaf .leaf)) (.node 4760 162259276829213363391578010288128 (.node 4754 16513 .leaf .leaf) .leaf))) (.node 4786 4432676798593 (.node 4777 40884227232557698429827483222528 (.node 4769 40884227232557697866877529784708 (.node 4762 2113665 .leaf .leaf) (.node 4770 270549121 .leaf .leaf)) (.node 4785 40884227232557770487421523263488 (.node 4778 34630287489 .leaf .leaf) .leaf)) (.node 4796 950757297706868558442663870468 (.node 4794 652545875796307296545426083693620 (.node 4793 1022123652984958240173298580193280 .leaf .leaf) (.node 4795 1277641066471872660127711675292 .leaf .leaf)) (.node 4801 204743021146022546510413004013568 (.node 4797 16388 .leaf .leaf) .leaf)))) (.node 4858 40884227232557697862444852986114 (.node 4833 41203635257840156203904734855168 (.node 4818 1189887617730934227073 (.node 4810 27743867055863022212 (.node 4809 175262699215697356639487769182208 .leaf .leaf) (.node 4817 40884285717924800397082672234496 .leaf .leaf)) (.node 4826 152305615069559581065345 (.node 4825 40886742256378768845285212815360 .leaf .leaf) .leaf)) (.node 4849 81768454618573714424126129569792 (.node 4841 81768454466332735583801200082944 (.node 4834 19495118728903626376364161 .leaf .leaf) (.node 4842 2495375197299664176174612609 .leaf .leaf)) (.node 4857 81768474107780189227151926493184 (.node 4850 319408025254357014550350413954 .leaf .leaf) .leaf))) (.node 4881 530194863545456947175996115648512 (.node 4873 82090279885092136789110725541888 (.node 4866 40884227232557697862444853002498 (.node 4865 81770968726208964014453932687360 .leaf .leaf) (.node 4867 1 .leaf .leaf)) (.node 4875 129 (.node 4874 40884227232557697862444855099650 .leaf .leaf) .leaf)) (.node 4885 22555895156214778436963261847 (.node 4883 1750361532697605204802715150487825 (.node 4882 504332693116754469625558644934666 .leaf .leaf) (.node 4884 618025188727567969430687929452556 .leaf .leaf)) (.node 4890 2235613561096410453504270025311122 (.node 4889 567907468902246771870523036008448 .leaf .leaf) .leaf))))) (.node 4978 814184487114115301187584415236096 (.node 4931 72624976668147841 (.node 4906 1628354958509160132961110252094592 (.node 4899 204743019915815826809656398991238 (.node 4893 9859232849485964456394888432527 (.node 4892 1237982428621501198776633037116604 .leaf .leaf) (.node 4898 939745417565608866416941945248533 .leaf .leaf)) (.node 4901 40574723029858303291756480823552 (.node 4900 202833999861479110922373485888133 .leaf .leaf) .leaf)) (.node 4922 40884227232567139122891037081600 (.node 4914 122333317196507552764187084374016 (.node 4907 933679405975 .leaf .leaf) (.node 4915 8831260196995 .leaf .leaf)) (.node 4930 40884227233747585480805264130048 (.node 4923 567382630219905 .leaf .leaf) .leaf))) (.node 4962 41203635257821421229454873591808 (.node 4947 1189887617730934227073 (.node 4939 9295997013522923649 (.node 4938 40884227384863312946606781759488 .leaf .leaf) (.node 4946 40884246727676427346544108240896 .leaf .leaf)) (.node 4955 152305615069559581065345 (.node 4954 40886722607755070701249618771968 .leaf .leaf) .leaf)) (.node 4972 40889198335537320705008244670725 (.node 4970 330879640757329590822405570297856 (.node 4963 19495118728903626376364161 .leaf .leaf) (.node 4971 162903045397857447842160832561982 .leaf .leaf)) (.node 4974 72061992621326338 (.node 4973 316951336864236931593952837890 .leaf .leaf) .leaf)))) (.node 5019 40884227232557697862479483273475 (.node 5002 82761243386384812898106050871296 (.node 4994 81808397069584232933702835896320 (.node 4986 204475706161642090873543949549568 (.node 4979 636359362118378899296755974807 .leaf .leaf) (.node 4987 40884227232557697862444852986116 .leaf .leaf)) (.node 4996 1 (.node 4995 40884227232557697862444853002498 .leaf .leaf) .leaf)) (.node 5011 40884227232557697862445123535106 (.node 5004 129 (.node 5003 40884227232557697862444855099650 .leaf .leaf) (.node 5010 137540090124762890062392297783296 .leaf .leaf)) (.node 5018 162259276829213363391578010288128 (.node 5012 16513 .leaf .leaf) .leaf))) (.node 5044 4432676798593 (.node 5035 40884227232557698429827483222528 (.node 5027 40884227232557697866877529784708 (.node 5020 2113665 .leaf .leaf) (.node 5028 270549121 .leaf .leaf)) (.node 5043 40884227232557770487421523263488 (.node 5036 34630287489 .leaf .leaf) .leaf)) (.node 5060 651600457578947822658344519946666 (.node 5052 567382630219905 (.node 5051 40884227232566993859458648506368 .leaf .leaf) (.node 5059 1305051478204412375670500209197056 .leaf .leaf)) (.node 5062 257762175245796811866101502183060 (.node 5061 1791202872488521100037965659018891 .leaf .leaf) .leaf)))))))
private def wnaf8PackTree_L_R_R_R : RankPackBst := (.node 5391 129 (.node 5240 176271673825948208653 (.node 5148 653616016635158745728488368309140 (.node 5107 163539425629227464526770934382592 (.node 5076 40566496338152987674272 (.node 5070 18064562713413607428185211551783 (.node 5068 339518385251266516369510796285197 (.node 5067 896258998972992359154419318652928 .leaf .leaf) (.node 5069 816076054645519515679710251206068 .leaf .leaf)) (.node 5075 502030164978357449542833369251840 (.node 5071 5100814381 .leaf .leaf) .leaf)) (.node 5092 119387364973719235309198616 (.node 5084 5164178701397089730072634 (.node 5083 1961489320360907076770617205194752 .leaf .leaf) (.node 5091 1832777989671311277555080237154304 .leaf .leaf)) (.node 5100 9962005670469753147312144901 (.node 5099 935251481994920093721620847263744 .leaf .leaf) .leaf))) (.node 5131 82095231645249278310210322038784 (.node 5123 81775959171992333203687119781888 (.node 5115 163541882295177408111451769405440 (.node 5108 636359362118378899296460276356 .leaf .leaf) (.node 5116 40884227232557697862444852986115 .leaf .leaf)) (.node 5125 1 (.node 5124 40884227232557697862444853002498 .leaf .leaf) .leaf)) (.node 5140 40884227232557697862445123535106 (.node 5133 129 (.node 5132 40884227232557697862444855099650 .leaf .leaf) (.node 5139 122962108222138251945180210921472 .leaf .leaf)) (.node 5147 1338639033841010247980518584877056 (.node 5141 16513 .leaf .leaf) .leaf)))) (.node 5196 40884227384863312946606781759488 (.node 5165 521337817138 (.node 5156 2041017644787579329118694182863886 (.node 5150 1585414358080410637308046481414 (.node 5149 412110651363387062980877236799647 .leaf .leaf) (.node 5151 1584659970254462579324504588293 .leaf .leaf)) (.node 5164 540076915672588709513694854547840 (.node 5157 4047788048 .leaf .leaf) .leaf)) (.node 5181 567382630219905 (.node 5173 22025399746691 (.node 5172 124876080644748893280486256656384 .leaf .leaf) (.node 5180 40884227232764585490905741393920 .leaf .leaf)) (.node 5189 72624976668147841 (.node 5188 40884227233756954851143573307392 .leaf .leaf) .leaf))) (.node 5221 19495118728903626376364161 (.node 5212 40886722607755071827149525614592 (.node 5204 40884246727676427412514805907456 (.node 5197 9295997013522923649 .leaf .leaf) (.node 5205 1189887617730934227073 .leaf .leaf)) (.node 5220 41203635257821421229454873591808 (.node 5213 152305615069559581065345 .leaf .leaf) .leaf)) (.node 5237 421924960950739622000705646299166 (.node 5229 2495375197299664176174612609 (.node 5228 81768454466314288839727490531328 .leaf .leaf) (.node 5236 1106716118265186815540464789225472 .leaf .leaf)) (.node 5239 2118360968374142758155334990339990 (.node 5238 894691694035987530998457062561935 .leaf .leaf) .leaf))))) (.node 5301 40884227232557770487421523296256 (.node 5263 162908035088032994753279267242372 (.node 5253 901735875417859831878583663185548 (.node 5247 1921466682950025736688278151615894 (.node 5245 1393854200685366712845518047025051 (.node 5244 494109632826770967192646650429440 .leaf .leaf) (.node 5246 1182424543005165995606535402444298 .leaf .leaf)) (.node 5252 1344059470359899968518565172084736 (.node 5248 22525874005349836986036 .leaf .leaf) .leaf)) (.node 5260 1870136210307795415205708579209216 (.node 5255 206006182982211734298999122484484 (.node 5254 163633662052357150425013614741026 .leaf .leaf) (.node 5256 458115883652875221533059 .leaf .leaf)) (.node 5262 123286507300037110498837689074454 (.node 5261 204106699406294573999941552130209 .leaf .leaf) .leaf))) (.node 5276 770731564938763476109995548868608 (.node 5270 41203615765073029146804517667203 (.node 5268 734603522832258938167339507515392 (.node 5264 19497498431509713534353667 .leaf .leaf) (.node 5269 122652681700043573951722277848110 .leaf .leaf)) (.node 5272 2476031212745519470829633920 (.node 5271 40569771118594729194305529889153 .leaf .leaf) .leaf)) (.node 5286 270549121 (.node 5278 4211073 (.node 5277 81454037037959391595520361317138 .leaf .leaf) (.node 5285 40884227232557697866912430654099 .leaf .leaf)) (.node 5294 34630287489 (.node 5293 40884227232557698429827483255552 .leaf .leaf) .leaf)))) (.node 5342 152305615069559581065345 (.node 5326 1142197952365666927910514118101913 (.node 5317 40884227233747585480210679595008 (.node 5309 40884227232566993859458648506368 (.node 5302 4432676798593 .leaf .leaf) (.node 5310 567382630219905 .leaf .leaf)) (.node 5325 905454356705060091884911563112448 (.node 5318 72624976668147841 .leaf .leaf) .leaf)) (.node 5333 1665804596077286427764695255482368 (.node 5328 317222136247974723734340648972 (.node 5327 40978813589165979408966893984931 .leaf .leaf) (.node 5329 268451858 .leaf .leaf)) (.node 5341 40909301589104143972795754217472 (.node 5334 7093422204065977522325 .leaf .leaf) .leaf))) (.node 5373 81768518686919787516602743783424 (.node 5358 2495375197299664176174612609 (.node 5350 19495118728903626376364161 (.node 5349 47896695613378116604990171643904 .leaf .leaf) (.node 5357 82407329798321853932054517907456 .leaf .leaf)) (.node 5366 319408025254357014550350413954 (.node 5365 81768457233584154313192166653952 .leaf .leaf) .leaf)) (.node 5383 1 (.node 5381 81771007411835191682587523284992 (.node 5374 40884227232557697862444852986114 .leaf .leaf) (.node 5382 40884227232557697862444853002498 .leaf .leaf)) (.node 5390 40884227232557697862444855099650 (.node 5389 82090279885092136789110725541888 .leaf .leaf) .leaf)))))) (.node 5560 4432676798593 (.node 5478 41203635257821421229454873591808 (.node 5425 316951336864020758812105392146 (.node 5414 2041017644787579329118694182863886 (.node 5405 162259276829213363391578010288128 (.node 5398 40884227232557697862445123535106 (.node 5397 122962108222138251945180210921472 .leaf .leaf) (.node 5399 16513 .leaf .leaf)) (.node 5407 2113665 (.node 5406 40884227232557697862479483273475 .leaf .leaf) .leaf)) (.node 5422 540076915672588709513694854547840 (.node 5416 737176451743917838876791032929832 (.node 5415 1273380432934134412665872800045072 .leaf .leaf) (.node 5417 40946163245991641370749137443614 .leaf .leaf)) (.node 5424 316951487998195517767764951427 (.node 5423 40963497407938091217223370131506 .leaf .leaf) .leaf))) (.node 5447 72624976668147841 (.node 5438 40884227232764585490905741393920 (.node 5430 124876080644748893280486256656384 (.node 5426 1 .leaf .leaf) (.node 5431 22025399746691 .leaf .leaf)) (.node 5446 40884227233756954851143573307392 (.node 5439 567382630219905 .leaf .leaf) .leaf)) (.node 5463 1189887617730934227073 (.node 5455 9295997013522923649 (.node 5454 40884227384863312946606781759488 .leaf .leaf) (.node 5462 40884246727676427412514805907456 .leaf .leaf)) (.node 5471 152305615069559581065345 (.node 5470 40886722607755071827149525614592 .leaf .leaf) .leaf)))) (.node 5518 695353395946676671171387874869248 (.node 5503 250383877027033528512911501903761 (.node 5494 81768454618573714424126129569792 (.node 5486 81768454466314288839727490531328 (.node 5479 19495118728903626376364161 .leaf .leaf) (.node 5487 2495375197299664176174612609 .leaf .leaf)) (.node 5502 2154123178885278644556126004183040 (.node 5495 319408025254357014550350413954 .leaf .leaf) .leaf)) (.node 5510 938423096745679112654432073940992 (.node 5505 1584601941814760762834105172617 (.node 5504 163536928425358888403580673082632 .leaf .leaf) (.node 5506 1180879859889924505602 .leaf .leaf)) (.node 5512 27 (.node 5511 901627460310416803758294207482025 .leaf .leaf) .leaf))) (.node 5535 40884227232557697862479483273492 (.node 5527 40884227232557697862445127762828 (.node 5520 257 (.node 5519 122016341831844885727606997275792 .leaf .leaf) (.node 5526 1721152602459878469882148777099264 .leaf .leaf)) (.node 5534 1744287225914043656459463610597376 (.node 5528 16513 .leaf .leaf) .leaf)) (.node 5551 40884227232557698429827483222784 (.node 5543 40884227232557697866877529785003 (.node 5536 2113665 .leaf .leaf) (.node 5544 270549121 .leaf .leaf)) (.node 5559 40884227232557770487421523263488 (.node 5552 34630287489 .leaf .leaf) .leaf))))) (.node 5639 81771007411835191682587523284992 (.node 5601 81770969184306544959106886713859 (.node 5591 2368083649338913355715151596093440 (.node 5576 72624976668147841 (.node 5568 567382630219905 (.node 5567 40884227232566993859458648506368 .leaf .leaf) (.node 5575 40884227233747585480210679595008 .leaf .leaf)) (.node 5584 9295997013522923649 (.node 5583 40884227384863312936470658940928 .leaf .leaf) .leaf)) (.node 5595 104163492245 (.node 5593 1302843600175469851492505948671168 (.node 5592 938750591768243312765951803770144 .leaf .leaf) (.node 5594 406608911371707116509160798224900 .leaf .leaf)) (.node 5600 209806156162052493183352280531898 (.node 5599 987874239019587299705367126081536 .leaf .leaf) .leaf))) (.node 5611 562984317354112 (.node 5608 82402318603161353163331768222468 (.node 5603 4433217880321 (.node 5602 81773406226471577871376868999428 .leaf .leaf) (.node 5607 210130748239602017471672675729408 .leaf .leaf)) (.node 5610 81132114748041659309795869474946 (.node 5609 81449085427718793902674772263298 .leaf .leaf) .leaf)) (.node 5624 319408025254357014550350413954 (.node 5616 4971557516549835150753595909 (.node 5615 163536928591941702958193408212992 .leaf .leaf) (.node 5623 122972128577341096044554224664576 .leaf .leaf)) (.node 5632 40884227232557697862444852986114 (.node 5631 81768513095637871798942810767360 .leaf .leaf) .leaf)))) (.node 5680 122657652955310230020780485543680 (.node 5656 40884227232557697862445123535106 (.node 5648 40884227232557697862444855099650 (.node 5641 1 (.node 5640 40884227232557697862444853002498 .leaf .leaf) (.node 5647 82090279885092136789110725541888 .leaf .leaf)) (.node 5655 122962108222138251945180210921472 (.node 5649 129 .leaf .leaf) .leaf)) (.node 5665 2113665 (.node 5663 162259276829213363391578010288128 (.node 5657 16513 .leaf .leaf) (.node 5664 40884227232557697862479483273475 .leaf .leaf)) (.node 5673 270549121 (.node 5672 40884227232557697866877529784708 .leaf .leaf) .leaf))) (.node 5696 40884227232567067051886693580800 (.node 5684 1 (.node 5682 316951487998195517767496515842 (.node 5681 40889217831827274867923929317763 .leaf .leaf) (.node 5683 316951336864020758812105392130 .leaf .leaf)) (.node 5689 8831260196995 (.node 5688 122333293319852303918041946963968 .leaf .leaf) .leaf)) (.node 5712 40884227384863312936539378417664 (.node 5704 40884227233747585480279935942656 (.node 5697 567382630219905 .leaf .leaf) (.node 5705 72624976668147841 .leaf .leaf)) (.node 5720 40884246727676427337748015218688 (.node 5713 9295997013522923649 .leaf .leaf) .leaf)))))))
private def wnaf8PackTree_L_R_R : RankPackBst := (.node 5063 19110194 wnaf8PackTree_L_R_R_L wnaf8PackTree_L_R_R_R)
private def wnaf8PackTree_L_R : RankPackBst := (.node 4390 40884227232557698429827483256192 wnaf8PackTree_L_R_L wnaf8PackTree_L_R_R)
private def wnaf8PackTree_L : RankPackBst := (.node 3077 16513 wnaf8PackTree_L_L wnaf8PackTree_L_R)
private def wnaf8PackTree_R_L_L_L : RankPackBst := (.node 6050 365083372865730067631050523148288 (.node 5905 2565125651882922184576276111556608 (.node 5809 40884227232557710252705956988672 (.node 5772 1419425222697016417720860 (.node 5753 319408025254357014550350413954 (.node 5737 19495118728903626376364161 (.node 5729 152305615069559581065345 (.node 5728 40886722607755070701249618771968 .leaf .leaf) (.node 5736 41203635257821421229454873591808 .leaf .leaf)) (.node 5745 2495375197299664176174612609 (.node 5744 81768454466314288839727490531328 .leaf .leaf) (.node 5752 81768454618573714424126129569792 .leaf .leaf))) (.node 5769 1181797294277570838897788180729252 (.node 5761 40884227232557697862444852986114 (.node 5760 81768474107780189227151926493184 .leaf .leaf) (.node 5768 1627367096824581955120663323738112 .leaf .leaf)) (.node 5771 1921546102701639336358031829261575 (.node 5770 778384784293885001590237811394739 .leaf .leaf) .leaf))) (.node 5785 1190089579734560759149119471291274 (.node 5779 405739800693981214408908638359176 (.node 5777 1185677329586737228944673568212503 (.node 5776 2085941345596258617007773308682240 .leaf .leaf) (.node 5778 570477549723033971497735639536530 .leaf .leaf)) (.node 5784 1503750524520737127525464177377280 (.node 5780 151466227413136672034560 .leaf .leaf) .leaf)) (.node 5794 2457759 (.node 5792 2231065056401683746634197641461760 (.node 5786 644881 .leaf .leaf) (.node 5793 43103141380043715484082357264269 .leaf .leaf)) (.node 5802 270549121 (.node 5801 40884227232557698066240024594086 .leaf .leaf) .leaf)))) (.node 5859 1109871313912359556626866311007803 (.node 5834 72624976668147841 (.node 5825 40884227232566993859465952886784 (.node 5817 40884227232557770487421580050432 (.node 5810 34630287489 .leaf .leaf) (.node 5818 4432676798593 .leaf .leaf)) (.node 5833 40884227233747585480217927352320 (.node 5826 567382630219905 .leaf .leaf) .leaf)) (.node 5850 1189887617730934227073 (.node 5842 9295997013522923649 (.node 5841 40884227384863312937398371876864 .leaf .leaf) (.node 5849 40884246727676427337748015218688 .leaf .leaf)) (.node 5858 751234341087672478789405206006540 (.node 5857 1963036712905946496305178972520448 .leaf .leaf) .leaf))) (.node 5881 693462022596686988756126600790016 (.node 5866 990886006800658180914644528 (.node 5861 1718091778176 (.node 5860 2312212030208514311621017400772111 .leaf .leaf) (.node 5865 374658303533250154540270492844032 .leaf .leaf)) (.node 5874 96911910692561690346027654718 (.node 5873 2398742011498248610202603403345920 .leaf .leaf) .leaf)) (.node 5897 952989260189491198156832233226240 (.node 5889 1183824988175994651255627822661632 (.node 5882 12473817097091592514794819624734 .leaf .leaf) (.node 5890 47539973176415416589055953963436 .leaf .leaf)) (.node 5899 1 (.node 5898 40884227232557697862444853745181 .leaf .leaf) .leaf))))) (.node 5970 910956717259120472267953115496448 (.node 5947 1828989779164948955978948426499849 (.node 5922 40884227232557697862479483273502 (.node 5914 40884227232557697862445123535106 (.node 5907 129 (.node 5906 40884227232557697862444899143304 .leaf .leaf) (.node 5913 1221381353319899028342073538379776 .leaf .leaf)) (.node 5921 1257509395426403566284729579732992 (.node 5915 16513 .leaf .leaf) .leaf)) (.node 5938 40884227232557698429827483225984 (.node 5930 40884227232557697866877529784735 (.node 5923 2113665 .leaf .leaf) (.node 5931 270549121 .leaf .leaf)) (.node 5946 1425553089454489792171809972535296 (.node 5939 34630287489 .leaf .leaf) .leaf))) (.node 5957 2030819462714028049351283688378417 (.node 5954 2401301858270691088639115283922944 (.node 5949 2032831790497253892876278518614285 (.node 5948 533790133840483884908032622381729 .leaf .leaf) (.node 5950 1166 .leaf .leaf)) (.node 5956 1794072516810734055364699365923117 (.node 5955 2317335765883943046166643492031115 .leaf .leaf) .leaf)) (.node 5964 1791227960111383582096929248286347 (.node 5962 1305076933346645425393275563409408 (.node 5958 350502 .leaf .leaf) (.node 5963 651718835649262670655134905353642 .leaf .leaf)) (.node 5966 19698482 (.node 5965 257792214628991679567706985076884 .leaf .leaf) .leaf)))) (.node 6011 319408025254357014550350413954 (.node 5986 2453585633957099603275077214273536 (.node 5974 2102016 (.node 5972 816117045240140129003950351782922 (.node 5971 1925378191276757352856487692017049 .leaf .leaf) (.node 5973 852002329727051217563628731370624 .leaf .leaf)) (.node 5979 46468589816583665142934 (.node 5978 505946676923675678504490595516416 .leaf .leaf) .leaf)) (.node 6002 933696631888712122226043479130112 (.node 5994 55569216975184096489917294575616 (.node 5987 177100200863239975977897 .leaf .leaf) (.node 5995 19495118728903626376364161 .leaf .leaf)) (.node 6010 81768458710504271830673707237376 (.node 6003 2495375197299664176174612609 .leaf .leaf) .leaf))) (.node 6035 542597517231498837206606031379093 (.node 6027 40884227232557697862444853002498 (.node 6019 40884227232557697862444852986114 (.node 6018 81769000443858903946328864194560 .leaf .leaf) (.node 6026 81771490982163037534257405755392 .leaf .leaf)) (.node 6034 2085983435557594319937119878905856 (.node 6028 1 .leaf .leaf) .leaf)) (.node 6042 1506919651021307701029205935390720 (.node 6037 40582150519374892560610605679920 (.node 6036 40981173412401839306994740431290 .leaf .leaf) (.node 6038 151576896616690060624128 .leaf .leaf)) (.node 6044 23809 (.node 6043 1176820487251873838968740069726771 .leaf .leaf) .leaf)))))) (.node 6220 1021123205093629262507472918151168 (.node 6135 563053034733824 (.node 6100 9295997013522923649 (.node 6075 40884227232557770487421544792064 (.node 6060 270549121 (.node 6052 2113665 (.node 6051 40884227232557697864442036214198 .leaf .leaf) (.node 6059 40884227232557697990025560625801 .leaf .leaf)) (.node 6068 34630287489 (.node 6067 40884227232557698429827483392896 .leaf .leaf) .leaf)) (.node 6091 40884227233747585480213363949568 (.node 6083 40884227232566993859465917235200 (.node 6076 4432676798593 .leaf .leaf) (.node 6084 567382630219905 .leaf .leaf)) (.node 6099 40884227384863312937398371876864 (.node 6092 72624976668147841 .leaf .leaf) .leaf))) (.node 6125 86571759454187127681527251928722 (.node 6116 152305615069559581065345 (.node 6108 1189887617730934227073 (.node 6107 40884246727676427456495271018496 .leaf .leaf) (.node 6115 40886722607755085900898361147392 .leaf .leaf)) (.node 6124 451106340186309041978929606087856 (.node 6123 1831822671107068516587644630597632 .leaf .leaf) .leaf)) (.node 6132 2475215191296070781602399158966288 (.node 6127 567520608305282 (.node 6126 86839057319377514989883881494914 .leaf .leaf) (.node 6131 1220202952747761195272698205306880 .leaf .leaf)) (.node 6134 40569771118594657127949490209026 (.node 6133 40889527163360183826721793949954 .leaf .leaf) .leaf)))) (.node 6179 567907468902246771870523036008448 (.node 6157 1 (.node 6148 40884227232557697862444852993410 (.node 6140 321884207573607181132367660347 (.node 6139 746070318184770757349066307272704 .leaf .leaf) (.node 6147 1182760686001064792717263099658240 .leaf .leaf)) (.node 6156 40884227232557697862444853002498 (.node 6155 81796714010463477157358475411456 .leaf .leaf) .leaf)) (.node 6171 126131234722708825448921968934912 (.node 6164 40884227232557697862444855099650 (.node 6163 85343586308334116151545624002560 .leaf .leaf) (.node 6165 129 .leaf .leaf)) (.node 6173 16513 (.node 6172 40884227232557697862445123535106 .leaf .leaf) .leaf))) (.node 6204 40884227232557770487421523263488 (.node 6189 270549121 (.node 6181 2113665 (.node 6180 40884227232557697862479483273475 .leaf .leaf) (.node 6188 40884227232557697866877529784735 .leaf .leaf)) (.node 6197 34630287489 (.node 6196 40884227232557698429827483222528 .leaf .leaf) .leaf)) (.node 6214 608640980937375239113072764556956 (.node 6212 531589584397893838893098867884032 (.node 6205 4432676798593 .leaf .leaf) (.node 6213 451304103024877279290056713143708 .leaf .leaf)) (.node 6216 128 (.node 6215 2028382091574532944000455152769152 .leaf .leaf) .leaf))))) (.node 6309 1059145039168076844959597846987434 (.node 6276 81768997874891537265241867943936 (.node 6245 152305615069559581065345 (.node 6236 40885351546762994231478828662784 (.node 6228 896347995256130337363389581361152 (.node 6221 1401820567526786491 .leaf .leaf) (.node 6229 11313658028586358048 .leaf .leaf)) (.node 6244 40956338928177697810239899828224 (.node 6237 1189887617730934227073 .leaf .leaf) .leaf)) (.node 6261 2495375197299664176174612609 (.node 6253 19495118728903626376364161 (.node 6252 46591675810287743715447490478080 .leaf .leaf) (.node 6260 81768454478433799696154665943040 .leaf .leaf)) (.node 6269 319408025254357014550350413954 (.node 6268 81768458710504271830673707237376 .leaf .leaf) .leaf))) (.node 6294 129 (.node 6286 1 (.node 6284 81838339744284448069101958463488 (.node 6277 40884227232557697862444852986114 .leaf .leaf) (.node 6285 40884227232557697862444853002498 .leaf .leaf)) (.node 6293 40884227232557697862444855099650 (.node 6292 82157128647213547323955278249984 .leaf .leaf) .leaf)) (.node 6303 625720222149796273791202828245016 (.node 6301 495095189977871286393169978181666 (.node 6300 1705940795257139717064188338634752 .leaf .leaf) (.node 6302 979629172835651123036391936708533 .leaf .leaf)) (.node 6308 283953734451123385935261518004224 (.node 6304 27450188995889296880949187850 .leaf .leaf) .leaf)))) (.node 6349 610793357703972019469829143527424 (.node 6320 15846599663582724087898551599141 (.node 6317 2034924505727183610798203964998699 (.node 6311 2196237105867399355342267641237400 (.node 6310 777469306762843195141418859844748 .leaf .leaf) (.node 6312 2887845501347592481975286006159 .leaf .leaf)) (.node 6319 10142055899910265467573698431374 (.node 6318 867819355451559916110821678401040 .leaf .leaf) .leaf)) (.node 6334 172150135378078 (.node 6326 1760167135246 (.node 6325 1829007512751754074416045640258944 .leaf .leaf) (.node 6333 1154575115537836500313506169634816 .leaf .leaf)) (.node 6342 22157950313846428 (.node 6341 2401301860098227727117337810173952 .leaf .leaf) .leaf))) (.node 6374 152305615069559581065345 (.node 6365 40884652958687542601607471431680 (.node 6357 40884234234906474978456771756032 (.node 6350 84447956496829975 .leaf .leaf) (.node 6358 9295997013522923649 .leaf .leaf)) (.node 6373 40886722607757021885788177039360 (.node 6366 1189887617730934227073 .leaf .leaf) .leaf)) (.node 6390 609111628694620161759383099512846 (.node 6382 19495118728903626376364161 (.node 6381 41203635258072397829488976592896 .leaf .leaf) (.node 6389 448791177715506267474711317315584 .leaf .leaf)) (.node 6392 40569771118852911544947064193282 (.node 6391 40887612225018711578434943570306 .leaf .leaf) .leaf)))))))
private def wnaf8PackTree_R_L_L_R : RankPackBst := (.node 6705 10565734059 (.node 6566 1257509395426403566284729579732992 (.node 6481 2533195331500999169191213907333780 (.node 6437 1541463129877526952219991097737216 (.node 6415 1 (.node 6406 40884227232557697862444852988418 (.node 6398 321891007781368409119236495648 (.node 6397 706451285133244290030389807808512 .leaf .leaf) (.node 6405 1192986203254055009041653142913024 .leaf .leaf)) (.node 6414 40884227232557697862444853002498 (.node 6413 81897335324281641972827619852288 .leaf .leaf) .leaf)) (.node 6429 544772845448081585293208202510336 (.node 6422 40884227232557697862444855099650 (.node 6421 92877689387424940504581694029824 .leaf .leaf) (.node 6423 129 .leaf .leaf)) (.node 6431 16513 (.node 6430 40884227232557697862445123535106 .leaf .leaf) .leaf))) (.node 6462 40884227232557770487421523705856 (.node 6447 270549121 (.node 6439 2113665 (.node 6438 40884227232557697862479483273485 .leaf .leaf) (.node 6446 40884227232557697866877529788174 .leaf .leaf)) (.node 6455 34630287489 (.node 6454 40884227232557698429827483223808 .leaf .leaf) .leaf)) (.node 6478 1994128518927890801978683491876864 (.node 6470 40884227232566993859458705129472 (.node 6463 4432676798593 .leaf .leaf) (.node 6471 567382630219905 .leaf .leaf)) (.node 6480 817671972127572890995518653746443 (.node 6479 1422420496131794275638113938922002 .leaf .leaf) .leaf)))) (.node 6519 2495375197299664176174612609 (.node 6494 502114054807217797177118241587200 (.node 6488 613251163762801989543498552657315 (.node 6486 1596635913263987920573069311082496 (.node 6482 23251214 .leaf .leaf) (.node 6487 461127907562698229810720554928416 .leaf .leaf)) (.node 6490 29361920 (.node 6489 1135956063875767900586467169143296 .leaf .leaf) .leaf)) (.node 6510 2533758962817637199836666998554624 (.node 6502 1950038339946913877531281986682880 (.node 6495 22967428178358869871766 .leaf .leaf) (.node 6503 7741296928130142038395660 .leaf .leaf)) (.node 6518 1222362248270636842536492316229632 (.node 6511 22064344368017087148694844 .leaf .leaf) .leaf))) (.node 6544 1 (.node 6535 40884227232557697862444852991916 (.node 6527 319408025254357014550350413971 (.node 6526 1794100677841471955520292705533952 .leaf .leaf) (.node 6534 1183824985607027284574540826411008 .leaf .leaf)) (.node 6543 40884227232557697862444853346589 (.node 6542 344558597813762056350158177697792 .leaf .leaf) .leaf)) (.node 6558 1226768868370869003298434527002624 (.node 6551 40884227232557697862444855099650 (.node 6550 90671680237418392854711454662656 .leaf .leaf) (.node 6552 129 .leaf .leaf)) (.node 6560 16513 (.node 6559 40884227232557697862445123535106 .leaf .leaf) .leaf))))) (.node 6658 246890064959309820753452439471406 (.node 6608 72624976668147841 (.node 6583 1834394892457339971415322329912704 (.node 6570 51994388390470357623498610560 (.node 6568 253325125999805019379963969980189 (.node 6567 421546827380068084723665105934738 .leaf .leaf) (.node 6569 243401295702543178480124061521980 .leaf .leaf)) (.node 6576 13737215760 (.node 6575 1751000153043684770732747409638443 .leaf .leaf) .leaf)) (.node 6599 40884227233092741344895665438720 (.node 6591 122333669045546868587720562556928 (.node 6584 1767951763499 .leaf .leaf) (.node 6592 4467040731393 .leaf .leaf)) (.node 6607 40884227233747585480567967186944 (.node 6600 567382630219905 .leaf .leaf) .leaf))) (.node 6639 41203635257823366784493897646080 (.node 6624 1189887617730934227073 (.node 6616 9295997013522923649 (.node 6615 40884227384863312981619355156480 .leaf .leaf) (.node 6623 40884246727676427381728480329728 .leaf .leaf)) (.node 6632 152305615069559581065345 (.node 6631 40886722607755076330749152985088 .leaf .leaf) .leaf)) (.node 6655 337514545813965766031787706810368 (.node 6647 81768454466314288839727490531328 (.node 6640 19495118728903626376364161 .leaf .leaf) (.node 6648 2495375197299664176174612609 .leaf .leaf)) (.node 6657 694994993618071660549745708532109 (.node 6656 1789618580321800859547789659587083 .leaf .leaf) .leaf)))) (.node 6681 979612077455979547843718218533306 (.node 6671 1624281453905410689449210075414528 (.node 6665 704873621972372113315220460574904 (.node 6663 289109330230668582593547401691136 (.node 6659 351499257406325789748 .leaf .leaf) (.node 6664 212779845912233161494648827647916 .leaf .leaf)) (.node 6667 13089270112938545647120 (.node 6666 459548399750171425784978492197690 .leaf .leaf) .leaf)) (.node 6675 1377032042192264786708491 (.node 6673 1956995405950469663761512838338053 (.node 6672 1189403391264789686924162518582279 .leaf .leaf) (.node 6674 1704711330105550351137434190910609 .leaf .leaf)) (.node 6680 693445462733717083636489968343701 (.node 6679 611114052153385114225052269674496 .leaf .leaf) .leaf))) (.node 6691 23255862848667916987938576303 (.node 6688 491883967348397711140741406331919 (.node 6683 413800185999579495611043370 (.node 6682 1919948794673156788456130654143792 .leaf .leaf) (.node 6687 338145797610880192849245580034048 .leaf .leaf)) (.node 6690 1715493366998975109594246560205208 (.node 6689 775221309475210383557317326851729 .leaf .leaf) .leaf)) (.node 6698 1500915645608852356523829475018504 (.node 6696 1754820170312600696944973981276598 (.node 6695 365083372865730067631050523148288 .leaf .leaf) (.node 6697 569829299498857664007325570338461 .leaf .leaf)) (.node 6704 1352970572765732767159701414777481 (.node 6699 2481622669936831234614232320 .leaf .leaf) .leaf)))))) (.node 6889 40886722607755076330749152985088 (.node 6802 1 (.node 6752 1678493774624383442801622874324992 (.node 6736 40884227233747585481145640288256 (.node 6721 4432676798593 (.node 6713 40267923592 (.node 6712 49495609899677011057840643857280 .leaf .leaf) (.node 6720 40884227232561036842536480112640 .leaf .leaf)) (.node 6729 567382630219905 (.node 6728 40884227232760699900372833009664 .leaf .leaf) .leaf)) (.node 6746 41001792851005350490809365972368 (.node 6744 815159731364168127556547388637184 (.node 6737 72624976668147841 .leaf .leaf) (.node 6745 343351381632801079030555681297713 .leaf .leaf)) (.node 6748 2105088 (.node 6747 40705944523331100700362254845824 .leaf .leaf) .leaf))) (.node 6777 2495375197299664176174612609 (.node 6768 50139749874823427757114472267776 (.node 6760 40961490309893666285802737369088 (.node 6753 1355934773488864413363 .leaf .leaf) (.node 6761 152305615069559581065345 .leaf .leaf)) (.node 6776 2398742011498248610202603403345920 (.node 6769 19495118728903626376364161 .leaf .leaf) .leaf)) (.node 6793 40884227232557697862444852988290 (.node 6785 319408025254357014550350413982 (.node 6784 693462022596686988756126600790016 .leaf .leaf) (.node 6792 1183824988175994651255627822661632 .leaf .leaf)) (.node 6801 40884227232557697862444853002498 (.node 6800 81796385182640541978222955331584 .leaf .leaf) .leaf)))) (.node 6841 455119011135278953149944203346432 (.node 6824 1257509395426403566284729579732992 (.node 6816 1221381353319899028342073538379776 (.node 6809 40884227232557697862444855099650 (.node 6808 90671680237418392854711454662656 .leaf .leaf) (.node 6810 129 .leaf .leaf)) (.node 6818 16513 (.node 6817 40884227232557697862445123535106 .leaf .leaf) .leaf)) (.node 6834 254503354821384504540889713189008 (.node 6826 2113665 (.node 6825 40884227232557697862479483273502 .leaf .leaf) (.node 6833 2040442913634633286514276118547596 .leaf .leaf)) (.node 6836 40895311579434468997625261752978 (.node 6835 213002730263281545768133313566135 .leaf .leaf) .leaf))) (.node 6858 567382630219905 (.node 6849 291364663748305729557075914440704 (.node 6843 40601957561031792570697055750546 (.node 6842 40909277273804787680647221873934 .leaf .leaf) (.node 6844 40572246998682451260536143223552 .leaf .leaf)) (.node 6857 40884227232761778142465434320896 (.node 6850 4604490171137 .leaf .leaf) .leaf)) (.node 6874 9295997013522923649 (.node 6866 72624976668147841 (.node 6865 40884227301181615885786946732032 .leaf .leaf) (.node 6873 40884227535999005621255971799040 .leaf .leaf)) (.node 6882 1189887617730934227073 (.node 6881 40884246727676442656144013393920 .leaf .leaf) .leaf))))) (.node 6971 34630287489 (.node 6930 163534413555033636674892600527389 (.node 6914 319408025254357014550350413954 (.node 6905 81768454466314288839727490531328 (.node 6897 41203635257822141805395252871168 (.node 6890 152305615069559581065345 .leaf .leaf) (.node 6898 19495118728903626376364161 .leaf .leaf)) (.node 6913 81768454618573714424126129569792 (.node 6906 2495375197299664176174612609 .leaf .leaf) .leaf)) (.node 6924 81134590779245182020181137850756 (.node 6922 244983460147209513057194222915389 (.node 6921 1462899183093977384230875203371008 .leaf .leaf) (.node 6923 122969613692904592128467156402696 .leaf .leaf)) (.node 6929 868157716829906497421491759480832 (.node 6925 9225061024158188032 .leaf .leaf) .leaf))) (.node 6947 16513 (.node 6939 130 (.node 6937 298925381286240774979891526369280 (.node 6931 2 .leaf .leaf) (.node 6938 41518071877855406203125876458001 .leaf .leaf)) (.node 6946 40884227232557697862445660422662 (.node 6945 212648388188285482101071962701824 .leaf .leaf) .leaf)) (.node 6962 40884227232557697866877529784709 (.node 6954 40884227232557697862479483273476 (.node 6953 1257509395426403566284729579732992 .leaf .leaf) (.node 6955 2113665 .leaf .leaf)) (.node 6970 40884227232557698429827483222528 (.node 6963 270549121 .leaf .leaf) .leaf)))) (.node 7018 1951575491091014651047257757974528 (.node 7002 40884227384863312936470658940928 (.node 6987 567382630219905 (.node 6979 4432676798593 (.node 6978 40884227232557770487421523263488 .leaf .leaf) (.node 6986 40884227232566993859458648506368 .leaf .leaf)) (.node 6995 72624976668147841 (.node 6994 40884227233747585480210679595008 .leaf .leaf) .leaf)) (.node 7012 615558437190250841136426920839185 (.node 7010 1873711925770702627007011389177856 (.node 7003 9295997013522923649 .leaf .leaf) (.node 7011 1917713581486547325469581810520120 .leaf .leaf)) (.node 7014 655893695125 (.node 7013 1626208099052497924284096794839561 .leaf .leaf) .leaf))) (.node 7028 81449227627621074958068526553014 (.node 7022 4445908737153 (.node 7020 1102277464812569375691592539096111 (.node 7019 1422975792155662538631678305764014 .leaf .leaf) (.node 7021 1627750337692877434916193268601743 .leaf .leaf)) (.node 7027 2680180175428058448526481530652220 (.node 7026 2038425283531563998474010179403776 .leaf .leaf) .leaf)) (.node 7035 3597948604884527241855439376 (.node 7030 4411468300290 (.node 7029 316951336864381046793300885634 .leaf .leaf) (.node 7034 819925839796927070923915750539264 .leaf .leaf)) (.node 7043 319408025254357014550350414011 (.node 7042 693462818220992022633952204292096 .leaf .leaf) .leaf)))))))
private def wnaf8PackTree_R_L_L : RankPackBst := (.node 6393 563018674995456 wnaf8PackTree_R_L_L_L wnaf8PackTree_R_L_L_R)
private def wnaf8PackTree_R_L_R_L : RankPackBst := (.node 7385 2114179 (.node 7221 270549121 (.node 7140 1189887617730934227073 (.node 7092 270549121 (.node 7074 1221381353319899028342073538379776 (.node 7060 1 (.node 7058 81796714010463477157358475411456 (.node 7051 40884227232557697862444852989698 .leaf .leaf) (.node 7059 40884227232557697862444853002498 .leaf .leaf)) (.node 7067 40884227232557697862444855099650 (.node 7066 85343586308334116151545624002560 .leaf .leaf) (.node 7068 129 .leaf .leaf))) (.node 7083 40884227232557697862479483273475 (.node 7076 16513 (.node 7075 40884227232557697862445123535106 .leaf .leaf) (.node 7082 567907468902246771870523036008448 .leaf .leaf)) (.node 7091 40884227232557697866877529784735 (.node 7084 2113665 .leaf .leaf) .leaf))) (.node 7115 40884227232603888152627675922432 (.node 7102 40567295389622592135972626890880 (.node 7100 122013904485105446824650658090271 (.node 7099 122750365495492800953726468998656 .leaf .leaf) (.node 7101 81132114598106668161221783470210 .leaf .leaf)) (.node 7108 4535758111105 (.node 7107 81773425569276272899497231384576 .leaf .leaf) .leaf)) (.node 7131 40884227384863312941109223620608 (.node 7123 40884227233747585481793911914496 (.node 7116 567382630219905 .leaf .leaf) (.node 7124 72624976668147841 .leaf .leaf)) (.node 7139 40884246727676427333349968707584 (.node 7132 9295997013522923649 .leaf .leaf) .leaf)))) (.node 7190 1907535097314354787152003238433932 (.node 7171 81768454617393122803408718266368 (.node 7156 19495118728903626376364161 (.node 7148 152305615069559581065345 (.node 7147 40886722607755070138299665350656 .leaf .leaf) (.node 7155 41203635257821349171860835663872 .leaf .leaf)) (.node 7164 2495375197299664176174612609 (.node 7163 81768454466305065467690635755520 .leaf .leaf) .leaf)) (.node 7187 447842275771728106607074342862848 (.node 7179 81768473956664461775323279654912 (.node 7172 319408025254357014550350413954 .leaf .leaf) (.node 7180 40884227232557697862444852986114 .leaf .leaf)) (.node 7189 496662615230934059839838279719946 (.node 7188 1189433295267809414037474359036433 .leaf .leaf) .leaf))) (.node 7203 2198739966095863896896031709724672 (.node 7197 979624243309782037475353887411642 (.node 7195 408213203834432716408536011112448 (.node 7191 8324481665639783646940719 .leaf .leaf) (.node 7196 698815316333137690028271685273785 .leaf .leaf)) (.node 7199 151466247677445266211072 (.node 7198 81203915119333632175910926258753 .leaf .leaf) .leaf)) (.node 7212 41201662291031980905245304494501 (.node 7205 99463 (.node 7204 1949094664068055798711877381414067 .leaf .leaf) (.node 7211 770731564938763476109995548868608 .leaf .leaf)) (.node 7220 40884227232557697888869438970640 (.node 7213 2130052 .leaf .leaf) .leaf))))) (.node 7318 1 (.node 7277 733458042985182128478959702246702 (.node 7252 40884227233747585480217927352320 (.node 7237 4432676798593 (.node 7229 34630287489 (.node 7228 40884227232557698429827483587328 .leaf .leaf) (.node 7236 40884227232557770487421580443648 .leaf .leaf)) (.node 7245 567382630219905 (.node 7244 40884227232566993859459286040576 .leaf .leaf) .leaf)) (.node 7268 40884246727676427337748015218688 (.node 7260 40884227384863312936470658940928 (.node 7253 72624976668147841 .leaf .leaf) (.node 7261 9295997013522923649 .leaf .leaf)) (.node 7276 1951575433068521590588209872502784 (.node 7269 1189887617730934227073 .leaf .leaf) .leaf))) (.node 7293 12946552125901664652622530062 (.node 7284 582911440036457018003124488503296 (.node 7279 527429312600520000332960779738127 (.node 7278 1102336321371888170794140584644143 .leaf .leaf) (.node 7280 378061981952 .leaf .leaf)) (.node 7292 245942322122579101510413313900544 (.node 7285 101461337047688084361385740 .leaf .leaf) .leaf)) (.node 7309 2078038570934013905421508601335579 (.node 7301 6165272056205012565672193693984 (.node 7300 1112098773933752195251008440369152 .leaf .leaf) (.node 7308 1473047296906862317048582274809856 .leaf .leaf)) (.node 7317 730555483234870976021144055761036 (.node 7316 949287258530447609946946788130816 .leaf .leaf) .leaf)))) (.node 7365 1427077670683810736471650633138176 (.node 7340 1541463129877526952219991097737216 (.node 7332 544772845448081585293208202510336 (.node 7325 40884227232557697862444914066967 (.node 7324 417396243045851667287737714606080 .leaf .leaf) (.node 7326 129 .leaf .leaf)) (.node 7334 16513 (.node 7333 40884227232557697862449775463359 .leaf .leaf) .leaf)) (.node 7350 270549121 (.node 7342 2113665 (.node 7341 40884227232557697864037002764173 .leaf .leaf) (.node 7349 40884227232557697959243767861006 .leaf .leaf)) (.node 7358 34630287489 (.node 7357 40884227232557698429827483668352 .leaf .leaf) .leaf))) (.node 7375 286311759750750706699293801567898 (.node 7369 7051 (.node 7367 1022069140731148158450892131916082 (.node 7366 1838133533134742580459001531139861 .leaf .leaf) (.node 7368 2044151315598441926807351932307725 .leaf .leaf)) (.node 7374 291934175698881710258945799260852 (.node 7373 938517437104569446171874772910080 .leaf .leaf) .leaf)) (.node 7382 333424644152183874164699584351146 (.node 7377 903841 (.node 7376 245620090168205662030820574855845 .leaf .leaf) (.node 7381 1030385471697815536461945348554752 .leaf .leaf)) (.node 7384 84618192454439808738043453546156 (.node 7383 102806007510624853592868056239673 .leaf .leaf) .leaf)))))) (.node 7553 40569771118603880499951985246466 (.node 7463 20097 (.node 7429 81768454630379630631300242604032 (.node 7398 1199112115702059794710 (.node 7392 40569771118594657127915130454400 (.node 7390 82085376031456361676947952440601 (.node 7389 910926112538374264852656418717696 .leaf .leaf) (.node 7391 40886722455469126237862466962819 .leaf .leaf)) (.node 7397 2367997224032420464115400338046976 (.node 7393 2097536 .leaf .leaf) .leaf)) (.node 7414 19495118728903626376364161 (.node 7406 152305615069559581065345 (.node 7405 41027851873749209700765249044480 .leaf .leaf) (.node 7413 41203635257917329887119355674624 .leaf .leaf)) (.node 7422 2495375197299664176174612609 (.node 7421 81768454478433799696154665943040 .leaf .leaf) .leaf))) (.node 7453 2076136860485118405230572244828160 (.node 7445 81771490982163037534257405755392 (.node 7437 81768475618937463745438394875904 (.node 7430 319408025254357014550350413954 .leaf .leaf) (.node 7438 40884227232557697862444852986114 .leaf .leaf)) (.node 7447 1 (.node 7446 40884227232557697862444853002498 .leaf .leaf) .leaf)) (.node 7457 151124952512749830668416 (.node 7455 122014252805658616681358707462675 (.node 7454 570505637462981127843898412702357 .leaf .leaf) (.node 7456 81132114596925952691518111236237 .leaf .leaf)) (.node 7462 1176704117125702753361175509226547 (.node 7461 733969697532144823466591155912704 .leaf .leaf) .leaf)))) (.node 7518 40884227384863312937398371876864 (.node 7487 34630287489 (.node 7478 40884227232557697888868065139494 (.node 7470 40884227232557697863104776722824 (.node 7469 973555660975280180349468061728768 .leaf .leaf) (.node 7471 2113665 .leaf .leaf)) (.node 7486 40884227232557698429827484061568 (.node 7479 270549121 .leaf .leaf) .leaf)) (.node 7503 567382630219905 (.node 7495 4432676798593 (.node 7494 40884227232557770487421523427328 .leaf .leaf) (.node 7502 40884227232566993859458755461120 .leaf .leaf)) (.node 7511 72624976668147841 (.node 7510 40884227233747585480223564496896 .leaf .leaf) .leaf))) (.node 7543 163576909868157115238545491303728 (.node 7534 40886722607755070701249618771968 (.node 7526 40884246727676427337748015218688 (.node 7519 9295997013522923649 .leaf .leaf) (.node 7527 1189887617730934227073 .leaf .leaf)) (.node 7542 2048675425525241312710993345773568 (.node 7535 152305615069559581065345 .leaf .leaf) .leaf)) (.node 7550 1219594183658397629685018023428096 (.node 7545 122967099123648722840584179483010 (.node 7544 163219976936179982478326534034692 .leaf .leaf) (.node 7546 567383169221122 .leaf .leaf)) (.node 7552 40886761141094128926897683350018 (.node 7551 162898131869950239230986956113670 .leaf .leaf) .leaf))))) (.node 7635 128 (.node 7592 16513 (.node 7575 40884227232557697862444853002498 (.node 7566 122972594898044771594127552806912 (.node 7558 1096570521610585880246876328951808 (.node 7554 563018674995456 .leaf .leaf) (.node 7559 324359936545673298969561711237 .leaf .leaf)) (.node 7574 81773966862241608294807204003840 (.node 7567 40884227232557697862444852986498 .leaf .leaf) .leaf)) (.node 7584 129 (.node 7582 82204170368706391774401444970496 (.node 7576 1 .leaf .leaf) (.node 7583 40884227232557697862444855099650 .leaf .leaf)) (.node 7591 40884227232557697862445123535106 (.node 7590 123279020872195309295554386722816 .leaf .leaf) .leaf))) (.node 7616 34630287489 (.node 7607 40884227232557697866877529784708 (.node 7599 40884227232557697862479483273475 (.node 7598 162259276829213363391578010288128 .leaf .leaf) (.node 7600 2113665 .leaf .leaf)) (.node 7615 40884227232557698429827483222528 (.node 7608 270549121 .leaf .leaf) .leaf)) (.node 7632 1627732949524160798870321898949300 (.node 7624 4432676798593 (.node 7623 40884227232557770487421523263488 .leaf .leaf) (.node 7631 935551798053340764857150226825216 .leaf .leaf)) (.node 7634 2028285528171344033569318455216256 (.node 7633 1014260448884752639750642470784282 .leaf .leaf) .leaf)))) (.node 7688 319408025254357014550350413954 (.node 7663 40906536909165023117152356401152 (.node 7648 11313816358261036320 (.node 7640 377972934572726802 (.node 7639 1994128518927890801978683491876864 .leaf .leaf) (.node 7647 2072728545334849444470514193006592 .leaf .leaf)) (.node 7656 1189887617730934227073 (.node 7655 40885350537198611545010399608832 .leaf .leaf) .leaf)) (.node 7679 81768454473868230537911551918080 (.node 7671 41203635258072902232647242088448 (.node 7664 152305615069559581065345 .leaf .leaf) (.node 7672 19495118728903626376364161 .leaf .leaf)) (.node 7687 81768454946778184983566471921664 (.node 7680 2495375197299664176174612609 .leaf .leaf) .leaf))) (.node 7712 40884227232557697862444855099650 (.node 7704 40884227232557697862444853002498 (.node 7696 40884227232557697862444852986114 (.node 7695 81768516873531058094658981724160 .leaf .leaf) (.node 7703 81771007411835191682587523284992 .leaf .leaf)) (.node 7711 82090279885092136789110725541888 (.node 7705 1 .leaf .leaf) .leaf)) (.node 7721 784369354706805213380282232849688 (.node 7719 446846836580450864027587879895040 (.node 7713 129 .leaf .leaf) (.node 7720 367336600244395679732148418008709 .leaf .leaf)) (.node 7723 94358188148310564389314020749 (.node 7722 337848947241911649003756247599263 .leaf .leaf) .leaf)))))))
private def wnaf8PackTree_R_L_R_R : RankPackBst := (.node 8076 695032460646896543972973009472013 (.node 7899 412024570885218243769175288057099 (.node 7811 81132114596925931857967335882882 (.node 7761 567382630219905 (.node 7738 15529010075431526308718865418259 (.node 7731 3513631424956960736491530732816 (.node 7729 2237743009567970584489944253192897 (.node 7728 658973826303334723280275677384985 .leaf .leaf) (.node 7730 747402064933009731105589930626091 .leaf .leaf)) (.node 7737 744497354824793669117164390684698 (.node 7736 571463086176741138692006975097092 .leaf .leaf) .leaf)) (.node 7752 459602998157278241381507138240512 (.node 7744 855493806338120755645291058828672 (.node 7739 317879858009353861520721428534 .leaf .leaf) (.node 7745 668440135730 .leaf .leaf)) (.node 7760 40884227233093812653025778466816 (.node 7753 5394772543233 .leaf .leaf) .leaf))) (.node 7792 40886722607757021885788177039360 (.node 7777 9295997013522923649 (.node 7769 72624976668147841 (.node 7768 40884227266943233875094364225536 .leaf .leaf) (.node 7776 40884229954081258257707501092864 .leaf .leaf)) (.node 7785 1189887617730934227073 (.node 7784 40884246727676433116781130809344 .leaf .leaf) .leaf)) (.node 7808 1914512513818701043497140209319936 (.node 7800 41203635258072397829488976592896 (.node 7793 152305615069559581065345 .leaf .leaf) (.node 7801 19495118728903626376364161 .leaf .leaf)) (.node 7810 81449104770531907736745057224962 (.node 7809 84620866605658580764365928681614 .leaf .leaf) .leaf)))) (.node 7850 16513 (.node 7833 40884227232557697862444853051651 (.node 7824 1953922728570222649924018254118912 (.node 7816 333734305681182969269486966800384 (.node 7812 562984319451264 .leaf .leaf) (.node 7817 329311696702814820186464617246 .leaf .leaf)) (.node 7832 2815160525598898249005706256580608 (.node 7825 40884227232557697862444852986498 .leaf .leaf) .leaf)) (.node 7842 129 (.node 7840 81810505436213640846983523467264 (.node 7834 1 .leaf .leaf) (.node 7841 40884227232557697862444855099650 .leaf .leaf)) (.node 7849 40884227232557697862445123535106 (.node 7848 83664939615063140498782411554816 .leaf .leaf) .leaf))) (.node 7874 34630287489 (.node 7865 40884227232557697866877529784578 (.node 7857 40884227232557697862479483273474 (.node 7856 81129638414606681695789005144064 .leaf .leaf) (.node 7858 2113665 .leaf .leaf)) (.node 7873 40884227232557698429827483205888 (.node 7866 270549121 .leaf .leaf) .leaf)) (.node 7890 567382630219905 (.node 7882 4432676798593 (.node 7881 40884227232557770487421521133568 .leaf .leaf) (.node 7889 40884227232566993859458375876608 .leaf .leaf)) (.node 7898 1343509441178120236867953426450450 (.node 7897 2005538069869235558882920259125248 .leaf .leaf) .leaf))))) (.node 7979 16513 (.node 7937 2398784096301671755937948536668160 (.node 7909 54533888 (.node 7906 2614981252075517627031144029492505 (.node 7901 80203058 (.node 7900 1072777660115427147295297546751148 .leaf .leaf) (.node 7905 2275493217364491318613208454922240 .leaf .leaf)) (.node 7908 324659683054579132901546883286912 (.node 7907 816169035548442854620266192061831 .leaf .leaf) .leaf)) (.node 7922 5145175665905721634738184 (.node 7914 60386452668035769779891 (.node 7913 1678493774624383442801622874324992 .leaf .leaf) (.node 7921 1480031814215558659845528647368704 .leaf .leaf)) (.node 7930 117873837075279542732578062 (.node 7929 656368660369683162903668265582592 .leaf .leaf) .leaf))) (.node 7962 40884227232557697862444853002498 (.node 7953 81769000443858903946328864194560 (.node 7945 82454454799420929947384426790912 (.node 7938 2514720371668806102556017214 .leaf .leaf) (.node 7946 319408025254357014550350413955 .leaf .leaf)) (.node 7961 81771162154340102355121885675520 (.node 7954 40884227232557697862444852986114 .leaf .leaf) .leaf)) (.node 7971 129 (.node 7969 82115038685877844394608708026368 (.node 7963 1 .leaf .leaf) (.node 7970 40884227232557697862444855099650 .leaf .leaf)) (.node 7978 40884227232557697862445123535106 (.node 7977 122962108222138251945180210921472 .leaf .leaf) .leaf)))) (.node 8026 40884227301181615885786946732032 (.node 7995 9145917584 (.node 7988 892505257372465347919610797904403 (.node 7986 1748806019320897049900828966209419 (.node 7985 405648192073033408478945025720320 .leaf .leaf) (.node 7987 1542770899173527546439205419910025 .leaf .leaf)) (.node 7994 2040442913634633286514276118547596 (.node 7989 76759838747830463686286253440 .leaf .leaf) .leaf)) (.node 8011 4604490171137 (.node 8003 1757477080334 (.node 8002 455119011135278953149944203346432 .leaf .leaf) (.node 8010 291364663748305729557075914440704 .leaf .leaf)) (.node 8019 567382630219905 (.node 8018 40884227232761778142465434320896 .leaf .leaf) .leaf))) (.node 8051 152305615069559581065345 (.node 8042 40884246727676442656144013393920 (.node 8034 40884227535999005621255971799040 (.node 8027 72624976668147841 .leaf .leaf) (.node 8035 9295997013522923649 .leaf .leaf)) (.node 8050 40886722607755076330749152985088 (.node 8043 1189887617730934227073 .leaf .leaf) .leaf)) (.node 8067 2495375197299664176174612609 (.node 8059 19495118728903626376364161 (.node 8058 41203635257822141805395252871168 .leaf .leaf) (.node 8066 81768454466314288839727490531328 .leaf .leaf)) (.node 8075 1789720091447617161891150618415243 (.node 8074 337535010513781977336609366867968 .leaf .leaf) .leaf)))))) (.node 8227 82090279885092136789110725541888 (.node 8131 1834436982364482454935402227254400 (.node 8099 1667025184383078698908408831148968 (.node 8086 44991904948009701087750 (.node 8083 610116505658094366775237941462408 (.node 8078 510890655315680123444 (.node 8077 246991576002124854022870332654510 .leaf .leaf) (.node 8082 1663486995908997023824855837966336 .leaf .leaf)) (.node 8085 448147163582691285258934277019409 (.node 8084 690312588021102865349013095368364 .leaf .leaf) .leaf)) (.node 8093 1706929724138838586641787379883281 (.node 8091 1274335984091706528662568292832775 (.node 8090 659916259781785172260593111924736 .leaf .leaf) (.node 8092 1954777017371560819329781356846085 .leaf .leaf)) (.node 8098 216151758499463108279036484255744 (.node 8094 1675426574456133842831371 .leaf .leaf) .leaf))) (.node 8109 11726387074077669221258296989720 (.node 8106 338145797610880192849245580034048 (.node 8101 126582195047684547310730609313968 (.node 8100 1265162751988390792009819504706205 .leaf .leaf) (.node 8102 176260101400609892698686890 .leaf .leaf)) (.node 8108 775221309529519039264020070980881 (.node 8107 491972634823717020452278351252111 .leaf .leaf) .leaf)) (.node 8116 107432076 (.node 8114 1744287225914043656459463610597376 (.node 8110 967199686497968999505526831 .leaf .leaf) (.node 8115 653585518176975483648944059844488 .leaf .leaf)) (.node 8124 10507210411 (.node 8123 1348216883015301182145327446940425 .leaf .leaf) .leaf)))) (.node 8172 1226782794865665196807 (.node 8156 72624976668147841 (.node 8147 40884227232985087314173125197824 (.node 8139 1143141208623829786873106084511744 (.node 8132 1352413959585 .leaf .leaf) (.node 8140 5154294219777 .leaf .leaf)) (.node 8155 40884227258541958717230859419648 (.node 8148 567382630219905 .leaf .leaf) .leaf)) (.node 8166 162261753313764071835113246163072 (.node 8164 288118536046742638905764686005773 (.node 8163 497588032955933310627025115938816 .leaf .leaf) (.node 8165 284273452414734964512016234987664 .leaf .leaf)) (.node 8171 257665429321887809801116385804288 (.node 8167 2097280 .leaf .leaf) .leaf))) (.node 8203 81768454801565415635324881600512 (.node 8188 19495118728903626376364161 (.node 8180 152305615069559581065345 (.node 8179 40894502521638339785706960846848 .leaf .leaf) (.node 8187 42159365926822606275487981371392 .leaf .leaf)) (.node 8196 2495375197299664176174612609 (.node 8195 162900608053698893057944373428224 .leaf .leaf) .leaf)) (.node 8219 81770968726208964014453932687360 (.node 8211 81768474258895916678980573331456 (.node 8204 319408025254357014550350413954 .leaf .leaf) (.node 8212 40884227232557697862444852986114 .leaf .leaf)) (.node 8221 1 (.node 8220 40884227232557697862444853002498 .leaf .leaf) .leaf))))) (.node 8309 152305615069559581065345 (.node 8261 2028561030194725032015832314742815 (.node 8244 40884227232557697862479483273475 (.node 8236 40884227232557697862445123535106 (.node 8229 129 (.node 8228 40884227232557697862444855099650 .leaf .leaf) (.node 8235 122962108222138251945180210921472 .leaf .leaf)) (.node 8243 162259276829213363391578010288128 (.node 8237 16513 .leaf .leaf) .leaf)) (.node 8254 1218569087978150576052190675602443 (.node 8252 1057578270578453486207767073200046 (.node 8245 2113665 .leaf .leaf) (.node 8253 569873961320119815876678758466714 .leaf .leaf)) (.node 8260 462839168022884577231500766513280 (.node 8255 40884307631363872561749023171510 .leaf .leaf) .leaf))) (.node 8284 40884227266806124778686794170368 (.node 8269 5051175160065 (.node 8263 40567295842969775054408520827008 (.node 8262 81132122758357762695885165183114 .leaf .leaf) (.node 8268 1143137107893032533757766176342016 .leaf .leaf)) (.node 8277 567382630219905 (.node 8276 40884227232845525254873848741888 .leaf .leaf) .leaf)) (.node 8300 40884246727676454636422709641216 (.node 8292 40884227384863313161286427082752 (.node 8285 72624976668147841 .leaf .leaf) (.node 8293 9295997013522923649 .leaf .leaf)) (.node 8308 40886722607755085900898361147392 (.node 8301 1189887617730934227073 .leaf .leaf) .leaf)))) (.node 8350 2 (.node 8340 703875589459218755676814662696960 (.node 8325 2495375197299664176174612609 (.node 8317 19495118728903626376364161 (.node 8316 41203635257821853575019101159424 .leaf .leaf) (.node 8324 81768454466332735583801200082944 .leaf .leaf)) (.node 8333 319408025254357014550350413954 (.node 8332 81768454620934897665560952176640 .leaf .leaf) .leaf)) (.node 8344 9224498898838493696 (.node 8342 2155400058641568335370402342078090 (.node 8341 2072034504923634597474624456131983 .leaf .leaf) (.node 8343 1135819890773594952747271108089622 .leaf .leaf)) (.node 8349 787647282689596381405149490044551 (.node 8348 2323026805559729302573821550657536 .leaf .leaf) .leaf))) (.node 8372 770731564938763476109995548868608 (.node 8364 1234374771972238379707414746234880 (.node 8357 41201236597871877770221338122893 (.node 8356 1593872559380712811538120420884480 .leaf .leaf) (.node 8358 134 .leaf .leaf)) (.node 8366 16513 (.node 8365 40884227232557697862447271856785 .leaf .leaf) .leaf)) (.node 8382 270549121 (.node 8374 2113665 (.node 8373 40884227232557697862479483273485 .leaf .leaf) (.node 8381 40884227232557697866877529791251 .leaf .leaf)) (.node 8390 34630287489 (.node 8389 40884227232557698429827484017024 .leaf .leaf) .leaf)))))))
private def wnaf8PackTree_R_L_R : RankPackBst := (.node 7727 486777830487640090174734030864384 wnaf8PackTree_R_L_R_L wnaf8PackTree_R_L_R_R)
private def wnaf8PackTree_R_L : RankPackBst := (.node 7050 494092297283864875765767304380416 wnaf8PackTree_R_L_L wnaf8PackTree_R_L_R)
private def wnaf8PackTree_R_R_L_L : RankPackBst := (.node 8743 89146538109018804356035733618688 (.node 8566 40884227232557697858012176187392 (.node 8477 81855245362945939043481049628672 (.node 8439 95730698183626420547310877673647 (.node 8429 896352925395014258829025502822400 (.node 8413 40884227233747585480210679595008 (.node 8405 40884227232566993859458661089280 (.node 8398 4432676798593 .leaf .leaf) (.node 8406 567382630219905 .leaf .leaf)) (.node 8421 40884227384863312936470658940928 (.node 8414 72624976668147841 .leaf .leaf) (.node 8422 9295997013522923649 .leaf .leaf))) (.node 8433 1892753907474 (.node 8431 1111480405669232133629234668460562 (.node 8430 1425547671397379757148672650235924 .leaf .leaf) (.node 8432 458922014450847838646902285077036 .leaf .leaf)) (.node 8438 1429386079141159119173144273230894 (.node 8437 989471006047865344494626670641152 .leaf .leaf) .leaf))) (.node 8449 4398583398402 (.node 8446 85888323013783401709534185609008 (.node 8441 4432804743848 (.node 8440 97678459885428860646617824396431 .leaf .leaf) (.node 8445 571413649978149164585169218174976 .leaf .leaf)) (.node 8448 316951336866038371444898939010 (.node 8447 81449072885114640379995528140707 .leaf .leaf) .leaf)) (.node 8462 319408025254357014550350413972 (.node 8454 2514773498291940696244035122 (.node 8453 1303593365298810378148486502678528 .leaf .leaf) (.node 8461 90449843127528986453926920323072 .leaf .leaf)) (.node 8470 40884227232557697862444852986114 (.node 8469 81769461346827632023701720924160 .leaf .leaf) .leaf)))) (.node 8518 853153690780906296929505768097920 (.node 8494 40884227232557697862445123535106 (.node 8486 40884227232557697862444855099650 (.node 8479 1 (.node 8478 40884227232557697862444853002498 .leaf .leaf) (.node 8485 85385676269669819080892194226176 .leaf .leaf)) (.node 8493 539385330397111610336847213887488 (.node 8487 129 .leaf .leaf) .leaf)) (.node 8503 2113665 (.node 8501 567907468902246771870523036008448 (.node 8495 16513 .leaf .leaf) (.node 8502 40884227232557697862479483273502 .leaf .leaf)) (.node 8511 270549121 (.node 8510 40884227232557697866877529784735 .leaf .leaf) .leaf))) (.node 8535 571780945182850 (.node 8526 82407231526576540133680377692160 (.node 8520 81132114900338122501928857387138 (.node 8519 81449124114544059944429936788356 .leaf .leaf) (.node 8521 40567295540738318461901366886528 .leaf .leaf)) (.node 8534 81770930496318918440054027190272 (.node 8527 4535758111105 .leaf .leaf) .leaf)) (.node 8551 9295997013522923649 (.node 8543 72624976668147841 (.node 8542 40884227232557699002542577418240 .leaf .leaf) (.node 8550 40884227232557697867289305546752 .leaf .leaf)) (.node 8559 1189887617730934227073 (.node 8558 40884227232557697871206315720704 .leaf .leaf) .leaf))))) (.node 8647 40884227232557701310762556688384 (.node 8610 8370432496692103142507275 (.node 8591 319408025254357014550350413953 (.node 8582 40884227232557625237468184838144 (.node 8574 40884227232557697295062222766080 (.node 8567 152305615069559581065345 .leaf .leaf) (.node 8575 19495118728903626376364161 .leaf .leaf)) (.node 8590 40884227232548401865431330062336 (.node 8583 2495375197299664176174612609 .leaf .leaf) .leaf)) (.node 8607 1873618131587962112898961009460265 (.node 8599 40884227232557697862444852985985 (.node 8598 40884227231367810244713918758912 .leaf .leaf) (.node 8606 377457918212492298029276145385472 .leaf .leaf)) (.node 8609 1910728420182885685450889749039249 (.node 8608 704824471875987085811337209796111 .leaf .leaf) .leaf))) (.node 8623 1179313895549554638600338118302858 (.node 8617 121786067149506073584456052655628 (.node 8615 1670852896769603769412324409280651 (.node 8614 208545854898093731870056265023488 .leaf .leaf) (.node 8616 1265252447141628117133343853511965 .leaf .leaf)) (.node 8622 328321505459111414987646130192384 (.node 8618 151244870424901887989632 .leaf .leaf) .leaf)) (.node 8632 2244784 (.node 8630 1054685299389886862045257066872832 (.node 8624 449809 .leaf .leaf) (.node 8631 51026363842349366093159917836726 .leaf .leaf)) (.node 8640 270549121 (.node 8639 40884227232557697946908713865875 .leaf .leaf) .leaf)))) (.node 8697 2071125916780199817471348710070167 (.node 8672 72624976668147841 (.node 8663 40884227232576218368294766247936 (.node 8655 40884227232558564255862171992064 (.node 8648 34630287489 .leaf .leaf) (.node 8656 4432676798593 .leaf .leaf)) (.node 8671 40884227233747585480292283973632 (.node 8664 567382630219905 .leaf .leaf) .leaf)) (.node 8688 1189887617730934227073 (.node 8680 9295997013522923649 (.node 8679 40884227384863312937398371876864 .leaf .leaf) (.node 8687 40884246727676427337748015218688 .leaf .leaf)) (.node 8696 736542526103047155133967300839958 (.node 8695 976428637726712891623664085106688 .leaf .leaf) .leaf))) (.node 8719 710343368616757525614672654368768 (.node 8704 197859115453869423640304944 (.node 8699 378051494912 (.node 8698 1825456482037229138519092470224411 .leaf .leaf) (.node 8703 571443356150611238288294278070272 .leaf .leaf)) (.node 8712 67973248571931263150074304538 (.node 8711 460200361905243152162925181927424 .leaf .leaf) .leaf)) (.node 8735 1358738537803857503468849490558976 (.node 8727 1192986203254055009041653142913024 (.node 8720 1923901481684720622272519276554 .leaf .leaf) (.node 8728 41201197912236634458745351703067 .leaf .leaf)) (.node 8737 1 (.node 8736 40884227232557697862444853084424 .leaf .leaf) .leaf)))))) (.node 8888 973555660975280180349468061728768 (.node 8808 1596635913263987920573069311082496 (.node 8785 855363010393785953662278235244316 (.node 8760 40884227232557697862479483273477 (.node 8752 40884227232557697862445123535106 (.node 8745 129 (.node 8744 40884227232557697862444855099650 .leaf .leaf) (.node 8751 1228987256921268404751053757612032 .leaf .leaf)) (.node 8759 2109370598779773724090514133745664 (.node 8753 16513 .leaf .leaf) .leaf)) (.node 8776 40884227232557698429827483222528 (.node 8768 40884227232557697866877529784735 (.node 8761 2113665 .leaf .leaf) (.node 8769 270549121 .leaf .leaf)) (.node 8784 2113522946801961075808016361668608 (.node 8777 34630287489 .leaf .leaf) .leaf))) (.node 8795 2036525469859185204816230874384025 (.node 8792 935551798808807269803909518983168 (.node 8787 1354500106920821551948152113857566 (.node 8786 1033561479742797035429987141470606 .leaf .leaf) (.node 8788 7090 .leaf .leaf)) (.node 8794 1017428550216273568451784654756141 (.node 8793 1627733607179807014879861170997923 .leaf .leaf) .leaf)) (.node 8802 817671972127572890995518653746443 (.node 8800 1994128518927890801978683491876864 (.node 8796 902578 .leaf .leaf) (.node 8801 1422420496131794275638113938922002 .leaf .leaf)) (.node 8804 23251214 (.node 8803 2533195331500999169191213907333780 .leaf .leaf) .leaf)))) (.node 8849 319408025254357014550350413971 (.node 8824 1950038339946913877531281986682880 (.node 8812 29361920 (.node 8810 613251163762801989543498552657315 (.node 8809 461127907562698229810720554928416 .leaf .leaf) (.node 8811 1135956063875767900586467169143296 .leaf .leaf)) (.node 8817 22967428178358869871766 (.node 8816 502114054807217797177118241587200 .leaf .leaf) .leaf)) (.node 8840 1222362248270636842536492316229632 (.node 8832 2533758962817637199836666998554624 (.node 8825 7741296928130142038395660 .leaf .leaf) (.node 8833 22064344368017087148694844 .leaf .leaf)) (.node 8848 1794100677841471955520292705533952 (.node 8841 2495375197299664176174612609 .leaf .leaf) .leaf))) (.node 8873 246575588882448526460389289561365 (.node 8865 40884227232557697862444853346589 (.node 8857 40884227232557697862444852991916 (.node 8856 1183824985607027284574540826411008 .leaf .leaf) (.node 8864 344558926641584991529293697777664 .leaf .leaf)) (.node 8872 2280629699694591802080608777142272 (.node 8866 1 .leaf .leaf) .leaf)) (.node 8880 2395542721781296511478394882359296 (.node 8875 81132114596925933551216207347844 (.node 8874 203144549178142409744377522062237 .leaf .leaf) (.node 8876 151124953075699683426432 .leaf .leaf)) (.node 8882 16897 (.node 8881 162700009998310530767113624425508 .leaf .leaf) .leaf))))) (.node 8973 562984317354112 (.node 8938 9295997013522923649 (.node 8913 40884227232557697862444853870592 (.node 8898 270549121 (.node 8890 2162818 (.node 8889 41518072030760500125859148122915 .leaf .leaf) (.node 8897 40884227232557697862444895062298 .leaf .leaf)) (.node 8906 34630287489 (.node 8905 40884227232557697862444853089024 .leaf .leaf) .leaf)) (.node 8929 40884227232557697862444850872320 (.node 8921 40884227232557697862444852969472 (.node 8914 4432676798593 .leaf .leaf) (.node 8922 567382630219905 .leaf .leaf)) (.node 8937 40884227232557697862444582436864 (.node 8930 72624976668147841 .leaf .leaf) .leaf))) (.node 8963 1872989127767525787463123502140306 (.node 8954 152305615069559581065345 (.node 8946 1189887617730934227073 (.node 8945 40884227232557697862410222698496 .leaf .leaf) (.node 8953 40884227232557697858012176187392 .leaf .leaf)) (.node 8962 692503954040398418927634504095500 (.node 8961 2037236106675336939800968967487488 .leaf .leaf) .leaf)) (.node 8970 1787392695593303237421866984970290 (.node 8965 567382901031170 (.node 8964 1340862917717434094969457547608322 .leaf .leaf) (.node 8969 1914499804806618535219078866403328 .leaf .leaf)) (.node 8972 162261753011532613553756227780738 (.node 8971 2353078980228403274522415778011906 .leaf .leaf) .leaf)))) (.node 9017 202824096036516704239472512860160 (.node 8995 1 (.node 8986 40884227232557697862444852986626 (.node 8978 329311696721261564229035724052 (.node 8977 1104473296922571851388304903634944 .leaf .leaf) (.node 8985 327071907143684581036300726960128 .leaf .leaf)) (.node 8994 40884227232557697862444853002498 (.node 8993 81838803971799180086705045635072 .leaf .leaf) .leaf)) (.node 9009 164160752729555707493823065096192 (.node 9002 40884227232557697862444855099650 (.node 9001 82833043908663364954050200076288 .leaf .leaf) (.node 9003 129 .leaf .leaf)) (.node 9011 16513 (.node 9010 40884227232557697862445123535106 .leaf .leaf) .leaf))) (.node 9042 40884227232557770487421523263488 (.node 9027 270549121 (.node 9019 2113665 (.node 9018 40884227232557697862479483273475 .leaf .leaf) (.node 9026 40884227232557697866877529784708 .leaf .leaf)) (.node 9035 34630287489 (.node 9034 40884227232557698429827483222528 .leaf .leaf) .leaf)) (.node 9052 2474503787104819298359482142476053 (.node 9050 531500546839981019840285174136832 (.node 9043 4432676798593 .leaf .leaf) (.node 9051 448231301173221869631191197650484 .leaf .leaf)) (.node 9054 128 (.node 9053 2028315239941277295751734837120768 .leaf .leaf) .leaf)))))))
private def wnaf8PackTree_R_R_L_R : RankPackBst := (.node 9404 608472288109550112718417538580480 (.node 9231 562984323645568 (.node 9147 1464822942529030083404366363707267 (.node 9114 1183824988175994651255627822661632 (.node 9083 152305615069559581065345 (.node 9074 40884325011876931766999052189696 (.node 9066 825904354563468855277166828453888 (.node 9059 736963483689898391 .leaf .leaf) (.node 9067 11457773221226285361 .leaf .leaf)) (.node 9082 40961490309893666285802737369088 (.node 9075 1189887617730934227073 .leaf .leaf) .leaf)) (.node 9099 2495375197299664176174612609 (.node 9091 19495118728903626376364161 (.node 9090 50139749874823427757114472267776 .leaf .leaf) (.node 9098 2398742011498248610202603403345920 .leaf .leaf)) (.node 9107 319408025254357014550350413982 (.node 9106 693462022596686988756126600790016 .leaf .leaf) .leaf))) (.node 9132 129 (.node 9124 1 (.node 9122 952989260189491198156832233226240 (.node 9115 40884227232557697862444852988332 .leaf .leaf) (.node 9123 40884227232557697862444853745181 .leaf .leaf)) (.node 9131 40884227232557697862444899143304 (.node 9130 2565167741844257887505622681780224 .leaf .leaf) .leaf)) (.node 9141 618005378060141171755331789609624 (.node 9139 372813658629065084074216883883535 (.node 9138 458572604632561985991432384544768 .leaf .leaf) (.node 9140 979713390688197672067844335502626 .leaf .leaf)) (.node 9146 1663157587499436974763674605453312 (.node 9142 27684611654886299674132612795 .leaf .leaf) .leaf)))) (.node 9187 40884227301043263616148846936064 (.node 9158 6655281713980205775807822151686 (.node 9155 2035025319300438559324170267445535 (.node 9149 1506635412172816616916503300490756 (.node 9148 2247035359398835490020753389602572 .leaf .leaf) (.node 9150 17458405161306699776981037602073 .leaf .leaf)) (.node 9157 1584698716561074272901899492870 (.node 9156 1271834976766076709452410182143626 .leaf .leaf) .leaf)) (.node 9172 226297825727917 (.node 9164 1758363617323 (.node 9163 859254672594062626980326277256576 .leaf .leaf) (.node 9171 1149187600472273057288923413921792 .leaf .leaf)) (.node 9180 571781213618307 (.node 9179 81819062225516293636743019626496 .leaf .leaf) .leaf))) (.node 9212 152305615069559581065345 (.node 9203 40884246727676433116781130809344 (.node 9195 40884227384863312982203470708736 (.node 9188 72624976668147841 .leaf .leaf) (.node 9196 9295997013522923649 .leaf .leaf)) (.node 9211 40886722607755076330749152985088 (.node 9204 1189887617730934227073 .leaf .leaf) .leaf)) (.node 9228 94128050116119196211451098007578 (.node 9220 19495118728903626376364161 (.node 9219 41203635257823366784493897646080 .leaf .leaf) (.node 9227 734955971261968304885539679502336 .leaf .leaf)) (.node 9230 81132114596925931857967233122451 (.node 9229 81449069258340640300621778421022 .leaf .leaf) .leaf))))) (.node 9319 1056289768367709180999485301542060 (.node 9275 40564819207303340847894502572032 (.node 9253 1 (.node 9244 49757800779329673505341457006873 (.node 9236 363974018236304204839726815516 (.node 9235 1801701399035221617330396623536128 .leaf .leaf) (.node 9243 702405052394470975652359363887104 .leaf .leaf)) (.node 9252 40884227232557697862444852985985 (.node 9251 868044019774423380776868993040384 .leaf .leaf) .leaf)) (.node 9267 50389111359072118709493952413696 (.node 9260 40884227232557697862444852985985 (.node 9259 41292727950403144449535187615744 .leaf .leaf) (.node 9261 129 .leaf .leaf)) (.node 9269 16513 (.node 9268 40884227232557697862444852985985 .leaf .leaf) .leaf))) (.node 9300 40884227232557697862444852985856 (.node 9285 270549121 (.node 9277 2113665 (.node 9276 40884227232557697862444852985985 .leaf .leaf) (.node 9284 40884227232557697862444852985985 .leaf .leaf)) (.node 9293 34630287489 (.node 9292 40884227232557697862444852985984 .leaf .leaf) .leaf)) (.node 9316 1223385270930054639178587394015232 (.node 9308 40884227232557697862444852969472 (.node 9301 4432676798593 .leaf .leaf) (.node 9309 567382630219905 .leaf .leaf)) (.node 9318 1503145159457325292869933544349453 (.node 9317 651365017927072160175419747176891 .leaf .leaf) .leaf)))) (.node 9357 2495375197299664176174612609 (.node 9332 903875076122996955463218433622016 (.node 9326 2073614268445896482221387526850612 (.node 9324 829797136977715527819903190958080 (.node 9320 23453445 .leaf .leaf) (.node 9325 1149212119419416451248944887305506 .leaf .leaf)) (.node 9328 12583296 (.node 9327 202831524432358734030505670347904 .leaf .leaf) .leaf)) (.node 9348 658569942885195337904379995881472 (.node 9340 1961422436568584333484777097134080 (.node 9333 9621002212008909981880 .leaf .leaf) (.node 9341 328693527152323732068777 .leaf .leaf)) (.node 9356 122452529581815626479486275420160 (.node 9349 19646252903662547676217776 .leaf .leaf) .leaf))) (.node 9382 1 (.node 9373 40884227232557697862444852986114 (.node 9365 319408025254357014550350413954 (.node 9364 81768458738838470727891578519552 .leaf .leaf) (.node 9372 81768481814682289270412915245056 .leaf .leaf)) (.node 9381 40884227232557697862444853002498 (.node 9380 81771626381854834372724972847104 .leaf .leaf) .leaf)) (.node 9396 131518749773678800405282957557760 (.node 9389 40884227232557697862444855099650 (.node 9388 82115038685877844394608708026368 .leaf .leaf) (.node 9390 129 .leaf .leaf)) (.node 9398 16513 (.node 9397 40884227232557697862445123535106 .leaf .leaf) .leaf)))))) (.node 9543 867818465658544817493061866374672 (.node 9496 1423329104822101078120424980694277 (.node 9446 72624976668147841 (.node 9421 122657654766430085925299689068544 (.node 9408 7428395851244717961713287808 (.node 9406 245302868053226710443774288806721 (.node 9405 2441198636402344760808474801572370 .leaf .leaf) (.node 9407 162269181256268491688333975552651 .leaf .leaf)) (.node 9414 6450911251 (.node 9413 574632776755880747104836939974296 .leaf .leaf) .leaf)) (.node 9437 40884227232594664547391257968640 (.node 9429 81770949689215572312324143710208 (.node 9422 69801673091 .leaf .leaf) (.node 9430 4501398372737 .leaf .leaf)) (.node 9445 40884227233747585480252287090688 (.node 9438 567382630219905 .leaf .leaf) .leaf))) (.node 9477 41203635257821421229454873591808 (.node 9462 1189887617730934227073 (.node 9454 9295997013522923649 (.node 9453 40884227384863312938051206905856 .leaf .leaf) (.node 9461 40884246727676427342146061729792 .leaf .leaf)) (.node 9470 152305615069559581065345 (.node 9469 40886722607755070701249618771968 .leaf .leaf) .leaf)) (.node 9493 123288924543625319789582226554880 (.node 9485 81768454466314288839727490531328 (.node 9478 19495118728903626376364161 .leaf .leaf) (.node 9486 2495375197299664176174612609 .leaf .leaf)) (.node 9495 94212228501825823092162250773123 (.node 9494 336903002836349635384526147453441 .leaf .leaf) .leaf)))) (.node 9519 981209013888058704748189873734303 (.node 9509 42164276423686279831197761667072 (.node 9503 695108367710687943522107615676076 (.node 9501 1666106477485472070842028325339136 (.node 9497 131873423834621168552 .leaf .leaf) (.node 9502 623109929762581066725440671466888 .leaf .leaf)) (.node 9505 65394003880407055800838 (.node 9504 461140577063015543744424604456721 .leaf .leaf) .leaf)) (.node 9513 5758963833345241739232011 (.node 9511 90964671609097079655238610408975 (.node 9510 210459846213664519273011568886825 .leaf .leaf) (.node 9512 247571494701380599308127837063313 .leaf .leaf)) (.node 9518 2153803349158779184363355276772240 (.node 9517 1392531515511259992867977058844672 .leaf .leaf) .leaf))) (.node 9529 22561292979278066265431921923 (.node 9526 495052401106140690525980889043973 (.node 9521 214454601530385131882415530 (.node 9520 410536631308578691867938797815984 .leaf .leaf) (.node 9525 1705940795257139717064188338634752 .leaf .leaf)) (.node 9528 625630390499139170182029004527647 (.node 9527 979629639934364892811510396571305 .leaf .leaf) .leaf)) (.node 9536 1506682921015048427497875076549651 (.node 9534 664934955017847075525673009629064 (.node 9533 1744287225914043656459463610597376 .leaf .leaf) (.node 9535 574687307616712083715138830370956 .leaf .leaf)) (.node 9542 582196590095619850576898392572971 (.node 9537 6779702247417110456091334580138 .leaf .leaf) .leaf))))) (.node 9630 151115727451828646838272 (.node 9583 2601898379843607625873177583093389 (.node 9558 1154575108586510947859150273658880 (.node 9551 333491343663890998189744487617953 (.node 9545 381024056912575151930385634153765 (.node 9544 740429662186242356559012333750670 .leaf .leaf) (.node 9550 1225964694309239573095534344111232 .leaf .leaf)) (.node 9553 40658905824245042947919582335616 (.node 9552 284015634493360565991503516796678 .leaf .leaf) .leaf)) (.node 9574 40884227287263547684247811653632 (.node 9566 937762664875039120903681599340544 (.node 9559 173108986826925 .leaf .leaf) (.node 9567 659749660131484 .leaf .leaf)) (.node 9582 1589077290497909206516664895537152 (.node 9575 72624976668147841 .leaf .leaf) .leaf))) (.node 9593 316931994050834867150735294465 (.node 9590 1879644038515019397786549874589696 (.node 9585 1825419346253367237679368959426688 (.node 9584 624637333238422900282635370315920 .leaf .leaf) (.node 9586 2097280 .leaf .leaf)) (.node 9592 40936220714687299181590691727361 (.node 9591 527684346383560835416943294268426 .leaf .leaf) .leaf)) (.node 9606 25405318476008923944976384 (.node 9598 491331826112924910627883440930816 (.node 9594 268451841 .leaf .leaf) (.node 9599 2606 .leaf .leaf)) (.node 9622 64932539139457621688320 (.node 9614 172449386973073743282176 .leaf .leaf) .leaf)))) (.node 9704 72624976668147841 (.node 9681 202826573126711581211137740390544 (.node 9674 40884228008613114671046933269643 (.node 9672 781242026473873332644092366423612 (.node 9671 455101674249688477446572628673324 .leaf .leaf) (.node 9673 2194741809665399879824780976652819 .leaf .leaf)) (.node 9680 1055005562593525319628167886275615 (.node 9679 868398033808128072087511841360000 .leaf .leaf) .leaf)) (.node 9695 40884227232827776089357945929728 (.node 9687 2113523041694218560487371995611136 (.node 9682 40567295842969775054408554381440 .leaf .leaf) (.node 9688 4707605043457 .leaf .leaf)) (.node 9703 40884227301118772136961611137024 (.node 9696 567382630219905 .leaf .leaf) .leaf))) (.node 9735 41203635257823006496523708006400 (.node 9720 1189887617730934227073 (.node 9712 9295997013522923649 (.node 9711 40884228600135253581098725146624 .leaf .leaf) (.node 9719 40884266102532631840941194346496 .leaf .leaf)) (.node 9728 152305615069559581065345 (.node 9727 40886722607755531757261470826496 .leaf .leaf) .leaf)) (.node 9751 81768454620934897665560952176640 (.node 9743 81768454466563319884722569478144 (.node 9736 19495118728903626376364161 .leaf .leaf) (.node 9744 2495375197299664176174612609 .leaf .leaf)) (.node 9759 292924860451159178659114388553728 (.node 9752 319408025254357014550350413954 .leaf .leaf) .leaf)))))))
private def wnaf8PackTree_R_R_L : RankPackBst := (.node 9058 327802501226295078699002857783296 wnaf8PackTree_R_R_L_L wnaf8PackTree_R_R_L_R)
private def wnaf8PackTree_R_R_R_L : RankPackBst := (.node 10204 261492867029559037102965184053769 (.node 9946 40886703263761220572794467664129 (.node 9866 2555903734827264036824255798844854 (.node 9800 7 (.node 9771 1180663687107810738177 (.node 9767 1354858949777615804691716407033856 (.node 9762 121699409986566968486660954702083 (.node 9761 163358626072999769283177725712541 .leaf .leaf) (.node 9763 9223935089891606784 .leaf .leaf)) (.node 9769 162895597658001689580098858041730 (.node 9768 163574070574426471235720127192730 .leaf .leaf) (.node 9770 633844645288483842674732875905 .leaf .leaf))) (.node 9784 49543 (.node 9776 3949549657883449 (.node 9775 1870812125569245232835803501035520 .leaf .leaf) (.node 9783 372689276467099444040030742380544 .leaf .leaf)) (.node 9792 390 (.node 9791 770731564938763476109995548868608 .leaf .leaf) .leaf))) (.node 9856 286833285945485108701887484395520 (.node 9850 497709275383791030247421540780084 (.node 9848 1868324177588618395165740134039552 (.node 9808 384 .leaf .leaf) (.node 9849 946423442032341207257684718110346 .leaf .leaf)) (.node 9852 1907844416274 (.node 9851 856994097497894144338785168935463 .leaf .leaf) .leaf)) (.node 9860 4432704474635 (.node 9858 1381536366785409353361417916926255 (.node 9857 1710093041855797862281238490665902 .leaf .leaf) (.node 9859 654236805327868113508864547260303 .leaf .leaf)) (.node 9865 2692946099222621735738201277269528 (.node 9864 2043245821268624087857742823292928 .leaf .leaf) .leaf)))) (.node 9906 129 (.node 9888 1473047296906862317048582274809856 (.node 9873 2843601322091718982213720114 (.node 9868 4414689525817 (.node 9867 317821763455296213325721911472 .leaf .leaf) (.node 9872 1228759691013007601393697592180736 .leaf .leaf)) (.node 9881 319408025254357014550350413984 (.node 9880 1112098773933752195251008440369152 .leaf .leaf) .leaf)) (.node 9898 1 (.node 9896 949287258530447609946946788130816 (.node 9889 40884227232557697862444852989723 .leaf .leaf) (.node 9897 40884227232557697862444853938316 .leaf .leaf)) (.node 9905 40884227232557697862444914066967 (.node 9904 417396243045851667287737714606080 .leaf .leaf) .leaf))) (.node 9929 40884227232557697866877529788191 (.node 9920 1541463129877526952219991097737216 (.node 9913 40884227232557697862449687382975 (.node 9912 544772845448081585293208202510336 .leaf .leaf) (.node 9914 16513 .leaf .leaf)) (.node 9922 2113665 (.node 9921 40884227232557697862479483273485 .leaf .leaf) .leaf)) (.node 9939 81132116563791644043962902151297 (.node 9937 122677641946627709743314577313152 (.node 9930 270549121 .leaf .leaf) (.node 9938 82082891386212996552661712028035 .leaf .leaf)) (.node 9945 122650192252701440858602321674240 (.node 9940 40567295540738318461901366886528 .leaf .leaf) .leaf))))) (.node 10067 34630287489 (.node 10033 623481073145846063171294520672256 (.node 9977 83562883710976 (.node 9953 4990751575278242362673856512 (.node 9948 316931994050834867150735294465 (.node 9947 316932145185009626071766679809 .leaf .leaf) (.node 9949 1 .leaf .leaf)) (.node 9969 572982997024768 (.node 9961 74023983611117568 .leaf .leaf) .leaf)) (.node 10027 2169069395089859380916578335605676 (.node 10025 1072562004640944761913739413815296 (.node 9985 562949953421312 .leaf .leaf) (.node 10026 1102916279759069285157610803434170 .leaf .leaf)) (.node 10029 456957990095029556544131 (.node 10028 140429599956681860407087749366537 .leaf .leaf) .leaf))) (.node 10043 35234 (.node 10037 151134175884820994851200 (.node 10035 129307982798148879647011351758109 (.node 10034 1382121738964267912970539899111597 .leaf .leaf) (.node 10036 81233625680156561492328451342773 .leaf .leaf)) (.node 10042 1184626972053132843627932386139315 (.node 10041 612275239910234800922907648196608 .leaf .leaf) .leaf)) (.node 10058 40884227232557697884470125186835 (.node 10050 41518072028980357212299443132813 (.node 10049 973555660975280180349468061728768 .leaf .leaf) (.node 10051 2146434 .leaf .leaf)) (.node 10066 40884227232557698429827483325184 (.node 10059 270549121 .leaf .leaf) .leaf)))) (.node 10117 851876062109623227731167223487503 (.node 10098 40884227384863312936470658940928 (.node 10083 567382630219905 (.node 10075 4432676798593 (.node 10074 40884227232557770487421523705856 .leaf .leaf) (.node 10082 40884227232566993859458652700672 .leaf .leaf)) (.node 10091 72624976668147841 (.node 10090 40884227233747585480210948030464 .leaf .leaf) .leaf)) (.node 10114 1948393985153763881822595141599232 (.node 10106 40884246727676427337748015218688 (.node 10099 9295997013522923649 .leaf .leaf) (.node 10107 1189887617730934227073 .leaf .leaf)) (.node 10116 408842411650948339696517140187183 (.node 10115 2191484017517063495082255306671370 .leaf .leaf) .leaf))) (.node 10130 454267457671364206670543174238208 (.node 10124 302364710154845146169949232027538 (.node 10122 367631195684289964386656546979840 (.node 10118 378036817408 .leaf .leaf) (.node 10123 819244947201255296575322234689328 .leaf .leaf)) (.node 10126 136352864550969 (.node 10125 8874095870021284194492591966131 .leaf .leaf) .leaf)) (.node 10154 174085318024506601157689344 (.node 10138 11436382949920511106305327366144 (.node 10131 117640242 .leaf .leaf) (.node 10146 42382974731232025092789633024 .leaf .leaf)) (.node 10203 663964383306550709986834971230208 (.node 10162 47041721492844450446166720512 .leaf .leaf) .leaf)))))) (.node 10389 82085454782558422455622496881711 (.node 10268 319408025254357014550350413954 (.node 10227 2081919012186723378889507309879296 (.node 10214 2036622035834818816982969640685593 (.node 10211 745835011902313538065873860820992 (.node 10206 377141453645728930092180211798669 (.node 10205 1995649560487030717234562554024737 .leaf .leaf) (.node 10207 4875 .leaf .leaf)) (.node 10213 1788070987081387764836804795107354 (.node 10212 456709178789540813677370414436496 .leaf .leaf) .leaf)) (.node 10221 290330055041345595736982347629707 (.node 10219 1031897770943243609624028255354880 (.node 10215 626586 .leaf .leaf) (.node 10220 304383275482963367396442330734634 .leaf .leaf)) (.node 10223 2114238 (.node 10222 286492615011806340557682382473103 .leaf .leaf) .leaf))) (.node 10243 40939009615585630302466773876736 (.node 10231 2097536 (.node 10229 40949799369337710407486554523024 (.node 10228 335697405994800860862415337096845 .leaf .leaf) (.node 10230 40572246998682451262288489875328 .leaf .leaf)) (.node 10236 1236008418736693696672 (.node 10235 336081302206985778813199213133824 .leaf .leaf) .leaf)) (.node 10259 122338633050030498558897448550400 (.node 10251 59305319959660151441159725514752 (.node 10244 152305615069559581065345 .leaf .leaf) (.node 10252 19495118728903626376364161 .leaf .leaf)) (.node 10267 81768458730574329382869699395584 (.node 10260 2495375197299664176174612609 .leaf .leaf) .leaf)))) (.node 10302 316931994050835430169410290177 (.node 10292 204740524695285301236364011604798 (.node 10284 40884227232557697862444853002498 (.node 10276 40884227232557697862444852986114 (.node 10275 81768475618937463745438394875904 .leaf .leaf) (.node 10283 81771162154340102355121885675520 .leaf .leaf)) (.node 10291 1302231217285627214095735341449216 (.node 10285 1 .leaf .leaf) .leaf)) (.node 10299 1426740750556872191384539457650688 (.node 10294 81132114899157388459270738067585 (.node 10293 203777329668839358768500910916102 .leaf .leaf) (.node 10295 151124952512749725810816 .leaf .leaf)) (.node 10301 40886703112654715930052678140417 (.node 10300 162586112951786299156108075615643 .leaf .leaf) .leaf))) (.node 10340 2097152 (.node 10316 274793101 (.node 10307 1947111321950560360698936123457536 (.node 10303 19343993777516776559493121 .leaf .leaf) (.node 10308 46262677520513106825 .leaf .leaf)) (.node 10332 81920 (.node 10324 2197888 .leaf .leaf) .leaf)) (.node 10383 122333293015278039531371864113410 (.node 10381 2696706595814823827223323798047500 (.node 10380 1355181184898801827407848041086976 .leaf .leaf) (.node 10382 122336407381701819835127986963730 .leaf .leaf)) (.node 10388 1140383577156603147647253567504384 (.node 10384 567382634447106 .leaf .leaf) .leaf))))) (.node 10471 811427844881372131369131182443797 (.node 10428 82080376364777853746911532548096 (.node 10405 40884227232557697862444852988418 (.node 10396 857360657541191126870576341188608 (.node 10391 81132114596925931857967224733826 (.node 10390 81449104770531907736741567562114 .leaf .leaf) (.node 10392 562984319451264 .leaf .leaf)) (.node 10404 122772513594773909266340216045568 (.node 10397 331787576781385581392319005059 .leaf .leaf) .leaf)) (.node 10420 81785746635427933241485540982784 (.node 10413 40884227232557697862444853461251 (.node 10412 126493080727629319336461623885824 .leaf .leaf) (.node 10414 1 .leaf .leaf)) (.node 10422 129 (.node 10421 40884227232557697862444855099650 .leaf .leaf) .leaf))) (.node 10446 270549121 (.node 10437 40884227232557697862479483273474 (.node 10430 16513 (.node 10429 40884227232557697862445123535106 .leaf .leaf) (.node 10436 81129638414606681695789005144064 .leaf .leaf)) (.node 10445 40884227232557697866877529784578 (.node 10438 2113665 .leaf .leaf) .leaf)) (.node 10462 4432676798593 (.node 10454 34630287489 (.node 10453 40884227232557698429827483205888 .leaf .leaf) (.node 10461 40884227232557770487421521133568 .leaf .leaf)) (.node 10470 456830496905461986082169343412491 (.node 10469 535362452666515243852117129035776 .leaf .leaf) .leaf)))) (.node 10558 1184013438582347062568662725919532 (.node 10481 16385 (.node 10478 812393590468975008383363465954327 (.node 10473 128 (.node 10472 40572252892232716496244368742528 .leaf .leaf) (.node 10477 1301387216161658275407303779811328 .leaf .leaf)) (.node 10480 950757297706724434449367334913 (.node 10479 12362089032015176171507238879361 .leaf .leaf) .leaf)) (.node 10509 3963167672086036480 (.node 10493 7151448855414984146944 (.node 10485 815770456033612660354656833110016 .leaf .leaf) (.node 10501 474293780006756679680 .leaf .leaf)) (.node 10557 659178312118679288778285666795520 (.node 10517 73786976294838206464 .leaf .leaf) .leaf))) (.node 10568 163536908969218214227370196402748 (.node 10565 1176379757011796884588940574588928 (.node 10560 1017106689176631945509219284191391 (.node 10559 1750356114867881334957942040745735 .leaf .leaf) (.node 10561 106699989012468192132985788347 .leaf .leaf)) (.node 10567 791979994845058498518102934078493 (.node 10566 1062957758160008519307183150946735 .leaf .leaf) .leaf)) (.node 10576 633902674954607013772415517187 (.node 10574 204743000726491705227593468023187 (.node 10569 966096600709696938505479963719 .leaf .leaf) (.node 10575 203787271874798388843554743058949 .leaf .leaf)) (.node 10582 122657660055747938449220661249792 (.node 10577 316970683218909468225005715460 .leaf .leaf) .leaf)))))))
private def wnaf8PackTree_R_R_R_R : RankPackBst := (.node 10986 567382630219905 (.node 10801 39 (.node 10671 1 (.node 10639 19495118728903626376364161 (.node 10614 40884227384863312936505018679296 (.node 10599 567382630219905 (.node 10591 4467040731393 (.node 10590 122333293168736648524219984363520 .leaf .leaf) (.node 10598 40884227232585441175416436948992 .leaf .leaf)) (.node 10607 72624976668147841 (.node 10606 40884227233747585480252287090688 .leaf .leaf) .leaf)) (.node 10630 40886722607755070701249618771968 (.node 10622 40884246727676427337748015218688 (.node 10615 9295997013522923649 .leaf .leaf) (.node 10623 1189887617730934227073 .leaf .leaf)) (.node 10638 41203635257821421229454873591808 (.node 10631 152305615069559581065345 .leaf .leaf) .leaf))) (.node 10655 122016341980599357990277660871316 (.node 10649 81132114596925931857967329607809 (.node 10647 81773408796804664663022145734167 (.node 10646 2128804657898089784913988100816896 .leaf .leaf) (.node 10648 81765960150089372032297154445582 .leaf .leaf)) (.node 10654 1024999736518327213850924932923392 (.node 10650 562984319451264 .leaf .leaf) .leaf)) (.node 10662 1179024347977545327454071709237248 (.node 10657 316931994050834867150737391873 (.node 10656 40886703112645491995065867845889 .leaf .leaf) (.node 10658 72061992352890881 .leaf .leaf)) (.node 10670 123614096423766256834649348112384 (.node 10663 69260591364 .leaf .leaf) .leaf)))) (.node 10751 407876698172031008259044093722624 (.node 10738 252314774384145879192351377938565 (.node 10735 541358841090726060678024989245440 (.node 10686 1901475900342344102245054808064 (.node 10678 41225879188281733914690634907648 .leaf .leaf) (.node 10694 40564819207303340847894502572032 .leaf .leaf)) (.node 10737 814592439298613548841838966506285 (.node 10736 654224562387624022440116438648843 .leaf .leaf) .leaf)) (.node 10745 816176486152173152520721437709958 (.node 10743 611718806877485700012727341154304 (.node 10739 40027273 .leaf .leaf) (.node 10744 733697739596356483467723053040013 .leaf .leaf)) (.node 10747 104859392 (.node 10746 1216996577558869503314500213801600 .leaf .leaf) .leaf))) (.node 10776 48166187939101660669314013234 (.node 10767 569828893293829421101073140023296 (.node 10759 491331826112924910627883440930816 (.node 10752 17756727339527987839399 .leaf .leaf) (.node 10760 792666695685063159073326 .leaf .leaf)) (.node 10775 1306762486305064346158022585745408 (.node 10768 101144938483606755098613516 .leaf .leaf) .leaf)) (.node 10792 1587804744786930734629317094907281 (.node 10784 16234676335421983636105535947934 (.node 10783 1106758300604275064745093618466816 .leaf .leaf) (.node 10791 494194137194909212127444552646656 .leaf .leaf)) (.node 10800 1871441835890374249708967892060300 (.node 10799 936251749916772555652259010052096 .leaf .leaf) .leaf))))) (.node 10922 2166771659785503186123915191093152 (.node 10834 1584892086511302728898893450251 (.node 10823 527342649694943431022628533436416 (.node 10815 1228987256921268404751053757612032 (.node 10808 50391742166041115518300353924759 (.node 10807 2559839647915173610802456851120128 .leaf .leaf) (.node 10809 150 .leaf .leaf)) (.node 10817 16513 (.node 10816 40884227232557697862457291656127 .leaf .leaf) .leaf)) (.node 10827 34668063755900057953551517312 (.node 10825 2233952057262812858265041908452115 (.node 10824 1751036786469640725682589838448134 .leaf .leaf) (.node 10826 1582149273858289863661924317974670 .leaf .leaf)) (.node 10833 569873961320119815876678758466714 (.node 10832 1057578270578453486207767073200046 .leaf .leaf) .leaf))) (.node 10912 1298730483645203942286153087975424 (.node 10856 517633736704 (.node 10840 3044925528122628550330496 (.node 10835 317009370025944938666294673462 .leaf .leaf) (.node 10848 233478527123456 .leaf .leaf)) (.node 10872 652835028992 (.node 10864 5100273664 .leaf .leaf) .leaf)) (.node 10916 176041808580376266374 (.node 10914 905436909939726883001985713719565 (.node 10913 1786462163103873789389621489239843 .leaf .leaf) (.node 10915 2112884787034282119944673857930158 .leaf .leaf)) (.node 10921 2078031840843976244199965862953999 (.node 10920 703918046934003621453430343598080 .leaf .leaf) .leaf)))) (.node 10945 1952623044679091991549119736662707 (.node 10932 2884650977500994355006989 (.node 10929 779031220016013321200937013283335 (.node 10924 65034529055819356653576 (.node 10923 1143208091035055612775297070847766 .leaf .leaf) (.node 10928 462480239737818744165418651353088 .leaf .leaf)) (.node 10931 1300647010415933102825437548139660 (.node 10930 2644379315811770253328951695580196 .leaf .leaf) .leaf)) (.node 10939 937819162454175658769655010054704 (.node 10937 693427433748648134534005763737768 (.node 10936 418988233936372666321257988358144 .leaf .leaf) (.node 10938 981209019351080408922274935803293 .leaf .leaf)) (.node 10944 2198739966095863896896031709724672 (.node 10940 19553313410123920990012842 .leaf .leaf) .leaf))) (.node 10961 40884227232557698118084306197257 (.node 10952 770731564938763476109995548868608 (.node 10947 2218407945158619227661197809665 (.node 10946 53293338252607802764830445985037 .leaf .leaf) (.node 10948 19401842766936327759888385 .leaf .leaf)) (.node 10954 3047581 (.node 10953 56413470729850160614335377643941 .leaf .leaf) .leaf)) (.node 10977 40884227232557770487421545070592 (.node 10969 40884227232557714192775430882432 (.node 10962 270549121 .leaf .leaf) (.node 10970 34630287489 .leaf .leaf)) (.node 10985 40884227232566993859461404164096 (.node 10978 4432676798593 .leaf .leaf) .leaf)))))) (.node 11195 1135362320587449 (.node 11107 4535762305665 (.node 11018 2579 (.node 11005 2097280 (.node 11002 1925281842919624102544017864853130 (.node 10994 72624976668147841 (.node 10993 40884227233747585481145640288256 .leaf .leaf) (.node 11001 822102094425509294205150397726720 .leaf .leaf)) (.node 11004 730169229469565761956361378201728 (.node 11003 1308217916540296777878265282642064 .leaf .leaf) .leaf)) (.node 11012 317918477519712462151601897487 (.node 11010 46271974456316277289298071771303 (.node 11009 896352983423452364656078128939008 .leaf .leaf) (.node 11011 40885097659149982123280369205394 .leaf .leaf)) (.node 11017 502741010391204797775616432668672 (.node 11013 268451868 .leaf .leaf) .leaf))) (.node 11092 163539404305446465233052655256712 (.node 11049 151115727451828646838272 (.node 11033 187040761535377998610432 (.node 11025 21353705367445695692275712 .leaf .leaf) (.node 11041 22431240793630814765056 .leaf .leaf)) (.node 11091 204421213989749310417451725652998 (.node 11090 818038345571088919295721592068628 .leaf .leaf) .leaf)) (.node 11100 81132115353685378040909011107974 (.node 11098 868385659215151282295034180125568 (.node 11093 40884227537178223431263627313668 .leaf .leaf) (.node 11099 122013982009844205880931049543107 .leaf .leaf)) (.node 11106 123113272933980371112070820478976 (.node 11101 40567295540738319024851320307840 .leaf .leaf) .leaf)))) (.node 11163 2495375197299664176174612609 (.node 11138 40884227232557697888798501765120 (.node 11123 72624976668147841 (.node 11115 576178991710338 (.node 11114 82087843148755895370534304612352 .leaf .leaf) (.node 11122 40884227232557701816498849316864 .leaf .leaf)) (.node 11131 9295997013522923649 (.node 11130 40884227232557697875947959615488 .leaf .leaf) .leaf)) (.node 11154 40884227232557697295062222766080 (.node 11146 40884227232557697858012176187392 (.node 11139 1189887617730934227073 .leaf .leaf) (.node 11147 152305615069559581065345 .leaf .leaf)) (.node 11162 40884227232557625237468184838144 (.node 11155 19495118728903626376364161 .leaf .leaf) .leaf))) (.node 11182 9223935090006950144 (.node 11179 1306685895572150680468461975734297 (.node 11171 319408025254357014550350413953 (.node 11170 40884227232548401865431330062336 .leaf .leaf) (.node 11178 1667386644850289407758513995776000 .leaf .leaf)) (.node 11181 1135819889867002045129282136932614 (.node 11180 1477212398945155646749282023802764 .leaf .leaf) .leaf)) (.node 11189 633844645288483899849337503873 (.node 11187 410108318089822476497563211466641 (.node 11186 1832416312710461675067999831195648 .leaf .leaf) (.node 11188 690555160001821603225284831642882 .leaf .leaf)) (.node 11194 615803369022198134706370152235008 (.node 11190 1180663691505857232897 .leaf .leaf) .leaf))))) (.node 11315 81773580005979331613471298027520 (.node 11277 82090357714446136290411318165901 (.node 11267 1875254069179966518377463001645056 (.node 11211 2206 (.node 11203 149159 (.node 11202 734603522832258938167339507515392 .leaf .leaf) (.node 11210 2231065056401683746634197641461760 .leaf .leaf)) (.node 11227 1408 (.node 11219 40 .leaf .leaf) .leaf)) (.node 11271 103932985731 (.node 11269 495490690813788258250220528094772 (.node 11268 1915237795528687880848575107422346 .leaf .leaf) (.node 11270 1706899026789520193623422652533304 .leaf .leaf)) (.node 11276 326115635369868137447995629324843 (.node 11275 384891269007951465842351057928192 .leaf .leaf) .leaf))) (.node 11287 4398314979329 (.node 11284 82419611230392336350901298334488 (.node 11279 4432678912388 (.node 11278 82087843147547344034259913441923 .leaf .leaf) (.node 11283 1556509622710531347375653086298112 .leaf .leaf)) (.node 11286 1267669945402598543388720529537 (.node 11285 82082872194502927959037109633283 .leaf .leaf) .leaf)) (.node 11300 319408025254357014550350413958 (.node 11292 2553404817376906715263435139 (.node 11291 535971500256267204862190265827328 .leaf .leaf) (.node 11299 82221641495476572871664521445376 .leaf .leaf)) (.node 11308 40884227232557697862444852986114 (.node 11307 81769365388340700112510978621440 .leaf .leaf) .leaf)))) (.node 11356 122653049384678599496334664287872 (.node 11332 40884227232557697862445123535106 (.node 11324 40884227232557697862444855099650 (.node 11317 1 (.node 11316 40884227232557697862444853002498 .leaf .leaf) (.node 11323 82087804005013566028560927293440 .leaf .leaf)) (.node 11331 122645195572081194594806035120128 (.node 11325 129 .leaf .leaf) .leaf)) (.node 11341 2113665 (.node 11339 121694457621910022543683507716096 (.node 11333 16513 .leaf .leaf) (.node 11340 40884227232557697862479483273475 .leaf .leaf)) (.node 11349 270549121 (.node 11348 40884227232557697866877529784707 .leaf .leaf) .leaf))) (.node 11367 316951336864020758811836956674 (.node 11364 163531918332160326564470273572864 (.node 11358 121696933806590528013686947233921 (.node 11357 122330797793520902674108528001667 .leaf .leaf) (.node 11359 40567295389622591010072720048256 .leaf .leaf)) (.node 11366 316951487988972145661653827714 (.node 11365 40884246577732066999938823798914 .leaf .leaf) .leaf)) (.node 11388 589544390918144 (.node 11372 4990751575263582960662609920 (.node 11368 1 .leaf .leaf) (.node 11380 73192468278935552 .leaf .leaf)) (.node 11404 562949953421312 (.node 11396 13194139533312 .leaf .leaf) .leaf)))))))
private def wnaf8PackTree_R_R_R : RankPackBst := (.node 10583 69801656707 wnaf8PackTree_R_R_R_L wnaf8PackTree_R_R_R_R)
private def wnaf8PackTree_R_R : RankPackBst := (.node 9760 1794095072908554351849886951316017 wnaf8PackTree_R_R_L wnaf8PackTree_R_R_R)
private def wnaf8PackTree_R : RankPackBst := (.node 8397 40884227232557770487421580328960 wnaf8PackTree_R_L wnaf8PackTree_R_R)
private def wnaf8PackTree : RankPackBst := (.node 5721 1189887617730934227073 wnaf8PackTree_L wnaf8PackTree_R)

private theorem wnaf8_max_LL : wnaf8PackTree_L_L.maxLe 71 = true := by exact rfl
private theorem wnaf8_max_LR : wnaf8PackTree_L_R.maxLe 71 = true := by exact rfl
private theorem wnaf8_max_RL : wnaf8PackTree_R_L.maxLe 71 = true := by exact rfl
private theorem wnaf8_max_RR : wnaf8PackTree_R_R.maxLe 71 = true := by exact rfl

private theorem wnaf8_max_ok : wnaf8PackTree.maxLe 71 = true := by
  simp only [wnaf8PackTree, wnaf8PackTree_L, wnaf8PackTree_R, RankPackBst.maxLe, Bool.and_eq_true]
  exact ⟨⟨by decide, ⟨⟨by decide, wnaf8_max_LL⟩, wnaf8_max_LR⟩⟩, ⟨⟨by decide, wnaf8_max_RL⟩, wnaf8_max_RR⟩⟩

private def wnaf8RowCheck (i : ℕ) : Bool :=
  let mag := 2 * i + 1
  checkWnafTwoRowNat 8 18 wnaf8PackTree (64 - i) true mag &&
  checkWnafTwoRowNat 8 18 wnaf8PackTree (65 + i) false mag

private theorem wnaf8_rows_0 : checkRange 0 1 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_1 : checkRange 2 3 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_2 : checkRange 4 5 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_3 : checkRange 6 7 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_4 : checkRange 8 9 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_5 : checkRange 10 11 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_6 : checkRange 12 13 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_7 : checkRange 14 15 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_8 : checkRange 16 17 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_9 : checkRange 18 19 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_10 : checkRange 20 21 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_11 : checkRange 22 23 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_12 : checkRange 24 25 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_13 : checkRange 26 27 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_14 : checkRange 28 29 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_15 : checkRange 30 31 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_16 : checkRange 32 33 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_17 : checkRange 34 35 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_18 : checkRange 36 37 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_19 : checkRange 38 39 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_20 : checkRange 40 41 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_21 : checkRange 42 43 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_22 : checkRange 44 45 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_23 : checkRange 46 47 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_24 : checkRange 48 49 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_25 : checkRange 50 51 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_26 : checkRange 52 53 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_27 : checkRange 54 55 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_28 : checkRange 56 57 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_29 : checkRange 58 59 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_30 : checkRange 60 61 wnaf8RowCheck = true := by exact rfl
private theorem wnaf8_rows_31 : checkRange 62 63 wnaf8RowCheck = true := by exact rfl

private theorem wnaf8_rows_ok : wCheckAllDig 8 (checkWnafTwoRowNat 8 18 wnaf8PackTree) = true := by
  change checkRange 0 63 wnaf8RowCheck = true
  refine checkRange_of_forall fun i _ hhi => ?_
  if h0 : i ≤ 1 then exact checkRange_sound wnaf8_rows_0 (by omega) h0
  else if h1 : i ≤ 3 then exact checkRange_sound wnaf8_rows_1 (by omega) h1
  else if h2 : i ≤ 5 then exact checkRange_sound wnaf8_rows_2 (by omega) h2
  else if h3 : i ≤ 7 then exact checkRange_sound wnaf8_rows_3 (by omega) h3
  else if h4 : i ≤ 9 then exact checkRange_sound wnaf8_rows_4 (by omega) h4
  else if h5 : i ≤ 11 then exact checkRange_sound wnaf8_rows_5 (by omega) h5
  else if h6 : i ≤ 13 then exact checkRange_sound wnaf8_rows_6 (by omega) h6
  else if h7 : i ≤ 15 then exact checkRange_sound wnaf8_rows_7 (by omega) h7
  else if h8 : i ≤ 17 then exact checkRange_sound wnaf8_rows_8 (by omega) h8
  else if h9 : i ≤ 19 then exact checkRange_sound wnaf8_rows_9 (by omega) h9
  else if h10 : i ≤ 21 then exact checkRange_sound wnaf8_rows_10 (by omega) h10
  else if h11 : i ≤ 23 then exact checkRange_sound wnaf8_rows_11 (by omega) h11
  else if h12 : i ≤ 25 then exact checkRange_sound wnaf8_rows_12 (by omega) h12
  else if h13 : i ≤ 27 then exact checkRange_sound wnaf8_rows_13 (by omega) h13
  else if h14 : i ≤ 29 then exact checkRange_sound wnaf8_rows_14 (by omega) h14
  else if h15 : i ≤ 31 then exact checkRange_sound wnaf8_rows_15 (by omega) h15
  else if h16 : i ≤ 33 then exact checkRange_sound wnaf8_rows_16 (by omega) h16
  else if h17 : i ≤ 35 then exact checkRange_sound wnaf8_rows_17 (by omega) h17
  else if h18 : i ≤ 37 then exact checkRange_sound wnaf8_rows_18 (by omega) h18
  else if h19 : i ≤ 39 then exact checkRange_sound wnaf8_rows_19 (by omega) h19
  else if h20 : i ≤ 41 then exact checkRange_sound wnaf8_rows_20 (by omega) h20
  else if h21 : i ≤ 43 then exact checkRange_sound wnaf8_rows_21 (by omega) h21
  else if h22 : i ≤ 45 then exact checkRange_sound wnaf8_rows_22 (by omega) h22
  else if h23 : i ≤ 47 then exact checkRange_sound wnaf8_rows_23 (by omega) h23
  else if h24 : i ≤ 49 then exact checkRange_sound wnaf8_rows_24 (by omega) h24
  else if h25 : i ≤ 51 then exact checkRange_sound wnaf8_rows_25 (by omega) h25
  else if h26 : i ≤ 53 then exact checkRange_sound wnaf8_rows_26 (by omega) h26
  else if h27 : i ≤ 55 then exact checkRange_sound wnaf8_rows_27 (by omega) h27
  else if h28 : i ≤ 57 then exact checkRange_sound wnaf8_rows_28 (by omega) h28
  else if h29 : i ≤ 59 then exact checkRange_sound wnaf8_rows_29 (by omega) h29
  else if h30 : i ≤ 61 then exact checkRange_sound wnaf8_rows_30 (by omega) h30
  else exact checkRange_sound wnaf8_rows_31 (by omega) hhi

/-- **ZERO-`v`-Cap World Record `wNAF_8 W ≤ 2` (`36,399` Nodes in `3,590` `Pack16` Buckets, `max = 71`) Global All-Orbit Escape**:
For EVERY odd integer `x > 1` (`∀ v_j ≥ 1`, ZERO `v` cap!), within `≤ 72` odd Syracuse steps the orbit
MUST reach `1` OR attain `wnafWeight 8 ≥ 3`! -/
theorem wnaf8_weight_le_two_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 72, syracuseIter i x = 1 ∨ 3 ≤ wnafWeight 8 (syracuseIter i x : ℤ) :=
  wnaf_fwd_escape_of_step (w := 8) (C := 18) (W := 2) (M := 71)
    (by decide) (by decide) wnaf8_max_ok
    (checkWnafTwoNat_sound (by decide) (by decide) wnaf8_rows_ok) hodd hgt

/-- **Unconditional ALL-`K` Nontrivial Cycle `wNAF_8` Rigidity (`∀ K ≥ 1`, ZERO `v` Cap!)**:
EVERY nontrivial `3x + 1` cycle MUST contain an element with `wnafWeight 8 ≥ 3`! -/
theorem wnaf8_all_K_cycle_max_weight_ge_three {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 3 ≤ wnafWeight 8 (syracuseIter j n₀ : ℤ) :=
  all_K_cycle_of_wnaf_escape (w := 8) (W := 2) (M := 71)
    (fun _ h1 h2 => wnaf8_weight_le_two_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

-- === Heptad Tight Minimax Witnesses (`72` Steps -> `1`, Both `3 ∣ x` & `3 ∤ x`!) ===

private def checkW8Stay : ℕ → ℕ → Bool
  | 0, x => x == 1
  | k + 1, x => decide (1 < x) && decide (wnafWeightNatAux 128 256 x x ≤ 2) && checkW8Stay k (syracuseStep x)

private theorem checkW8Stay_sound :
    ∀ (k x : ℕ), checkW8Stay k x = true →
      syracuseIter k x = 1 ∧ ∀ i < k, 1 < syracuseIter i x ∧ wnafWeight 8 (syracuseIter i x : ℤ) ≤ 2 := by
  intro k; induction k with
  | zero =>
    intro x h
    simp only [checkW8Stay, beq_iff_eq] at h
    exact ⟨h, fun i hi => by omega⟩
  | succ k ih =>
    intro x h
    simp only [checkW8Stay, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := ih (syracuseStep x) h.2
    have hstep_eq : ∀ j, syracuseIter (j + 1) x = syracuseIter j (syracuseStep x) := fun j => by
      rw [show j + 1 = j + 1 from rfl, syracuseIter_add j 1 x]; rfl
    refine ⟨by rw [hstep_eq k]; exact h1, ?_⟩
    intro i hi
    cases i with
    | zero =>
      refine ⟨h.1.1, ?_⟩
      have hweq := wnafWeightNatAux_eq (by decide : 2 ≤ 8) x x
      change wnafWeightAux 8 x (x : ℤ) ≤ 2
      rw [← hweq]; exact h.1.2
    | succ j =>
      rw [hstep_eq j]; exact h2 j (by omega)

private theorem wnaf8_stay_12699_ok : checkW8Stay 72 12699 = true := by exact rfl
private theorem wnaf8_stay_25401_ok : checkW8Stay 72 25401 = true := by exact rfl
private theorem wnaf8_stay_25569_ok : checkW8Stay 72 25569 = true := by exact rfl
private theorem wnaf8_stay_50797_ok : checkW8Stay 72 50797 = true := by exact rfl
private theorem wnaf8_stay_51139_ok : checkW8Stay 72 51139 = true := by exact rfl
private theorem wnaf8_stay_102277_ok : checkW8Stay 72 102277 = true := by exact rfl
private theorem wnaf8_stay_102289_ok : checkW8Stay 72 102289 = true := by exact rfl

/-- **Smallest Tight Minimax Witness `x = 12,699 = 3 · 4,233 = -101 + 25 · 2^9`**:
Stays strictly in `{x > 1 : wnafWeight 8 x ≤ 2}` for ALL `72` indices `i = 0, ..., 71` before landing
on `syracuseIter 72 12699 = 1`! -/
theorem wnaf8_minimax_witness_12699 :
    12699 % 2 = 1 ∧ 1 < 12699 ∧
    syracuseIter 72 12699 = 1 ∧
    ∀ i < 72, 1 < syracuseIter i 12699 ∧ wnafWeight 8 (syracuseIter i 12699 : ℤ) ≤ 2 :=
  ⟨by decide, by decide, checkW8Stay_sound 72 12699 wnaf8_stay_12699_ok⟩

/-- **Smallest `3`-Coprime Tight Minimax Witness `x = 50,797 = 109 + 99 · 2^9`**:
Even restricted to `3 ∤ x`, `50,797` stays strictly in `{x > 1 : wnafWeight 8 x ≤ 2}` for ALL `72`
steps before landing on `syracuseIter 72 50797 = 1`! -/
theorem wnaf8_minimax_witness_50797_cop3 :
    50797 % 2 = 1 ∧ 1 < 50797 ∧ 50797 % 3 ≠ 0 ∧
    syracuseIter 72 50797 = 1 ∧
    ∀ i < 72, 1 < syracuseIter i 50797 ∧ wnafWeight 8 (syracuseIter i 50797 : ℤ) ≤ 2 :=
  ⟨by decide, by decide, by decide, checkW8Stay_sound 72 50797 wnaf8_stay_50797_ok⟩

/-- **Heptad Exact Minimax Witnesses (`7` Distinct Odd Integers ALL Hitting `1` on Step `72`!)**:
`12,699`, `25,401`, `25,569` (`3 ∣ x`) AND `50,797`, `51,139`, `102,277`, `102,289` (`3 ∤ x`)! -/
theorem wnaf8_heptad_minimax_witnesses_72 :
    (syracuseIter 72 12699 = 1 ∧ ∀ i < 72, 1 < syracuseIter i 12699 ∧ wnafWeight 8 (syracuseIter i 12699 : ℤ) ≤ 2) ∧
    (syracuseIter 72 25401 = 1 ∧ ∀ i < 72, 1 < syracuseIter i 25401 ∧ wnafWeight 8 (syracuseIter i 25401 : ℤ) ≤ 2) ∧
    (syracuseIter 72 25569 = 1 ∧ ∀ i < 72, 1 < syracuseIter i 25569 ∧ wnafWeight 8 (syracuseIter i 25569 : ℤ) ≤ 2) ∧
    (syracuseIter 72 50797 = 1 ∧ ∀ i < 72, 1 < syracuseIter i 50797 ∧ wnafWeight 8 (syracuseIter i 50797 : ℤ) ≤ 2) ∧
    (syracuseIter 72 51139 = 1 ∧ ∀ i < 72, 1 < syracuseIter i 51139 ∧ wnafWeight 8 (syracuseIter i 51139 : ℤ) ≤ 2) ∧
    (syracuseIter 72 102277 = 1 ∧ ∀ i < 72, 1 < syracuseIter i 102277 ∧ wnafWeight 8 (syracuseIter i 102277 : ℤ) ≤ 2) ∧
    (syracuseIter 72 102289 = 1 ∧ ∀ i < 72, 1 < syracuseIter i 102289 ∧ wnafWeight 8 (syracuseIter i 102289 : ℤ) ≤ 2) :=
  ⟨checkW8Stay_sound 72 12699 wnaf8_stay_12699_ok,
   checkW8Stay_sound 72 25401 wnaf8_stay_25401_ok,
   checkW8Stay_sound 72 25569 wnaf8_stay_25569_ok,
   checkW8Stay_sound 72 50797 wnaf8_stay_50797_ok,
   checkW8Stay_sound 72 51139 wnaf8_stay_51139_ok,
   checkW8Stay_sound 72 102277 wnaf8_stay_102277_ok,
   checkW8Stay_sound 72 102289 wnaf8_stay_102289_ok⟩

/-- **EXACT SHARP MINIMAX ESCAPE TIME THEOREM (`max_{x > 1 odd} escapeTime_{wNAF_8 ≤ 2}(x) == 72`)**:
`72` is the EXACT global minimax escape time over ALL odd integers `x > 1` (AND even over `3`-coprime
odd integers `x > 1`, witnessed by `50,797` & `12,699`)! -/
theorem wnaf8_exact_minimax_escape_time_eq_72 :
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 72, syracuseIter i x = 1 ∨ 3 ≤ wnafWeight 8 (syracuseIter i x : ℤ)) ∧
    (∀ B < 72, ¬ (∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 →
      ∃ i ≤ B, syracuseIter i x = 1 ∨ 3 ≤ wnafWeight 8 (syracuseIter i x : ℤ))) := by
  refine ⟨fun _ h1 h2 => wnaf8_weight_le_two_global_all_orbit_escape h1 h2, ?_⟩
  intro B hB hall
  obtain ⟨hodd, hgt, h3, _, hstay⟩ := wnaf8_minimax_witness_50797_cop3
  obtain ⟨i, hiB, hres⟩ := hall 50797 hodd hgt h3
  obtain ⟨hgt_i, hwt_i⟩ := hstay i (by omega)
  rcases hres with h1 | h3' <;> omega

end WNAFEightWorldRecordAndExactMinimax

/-! ## §5. Universal `∀ w ≥ 2` Infinite Mersenne (`v = 1`) & Fermat (`v = 2`) Analytical `Ω(w)` Families -/

section InfiniteMersenneAndFermatLowerBounds

private theorem stripTwos_two_pow_mul_odd {k m : ℕ} (hodd : m % 2 = 1) : stripTwos (2 ^ k * m) = m := by
  have hm_pos : 0 < m := by omega
  have hpos : 0 < 2 ^ k * m := Nat.mul_pos (Nat.pow_pos (by decide)) hm_pos
  obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos hpos
  set v := twoVal (2 ^ k * m)
  set s := stripTwos (2 ^ k * m)
  have hvk : v = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show v + 1 ≤ k by omega)
      have h1 : s = 2 ^ (1 + e) * m := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := v))
        rw [hpm, he, show v + 1 + e = v + (1 + e) by omega, pow_add, mul_assoc]
      rw [show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at h1; omega
    · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ v by omega)
      have h1 : m = 2 ^ (1 + e) * s := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := k))
        rw [← hpm, he, show k + 1 + e = k + (1 + e) by omega, pow_add, mul_assoc]
      rw [show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at h1; omega
  rw [hvk] at hpm
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := k)) hpm

/-- Exact `1`-step `v = 1` Syracuse transition on odd Mersenne-scaled integers `a · 2^m - 1` (`m ≥ 2`). -/
theorem syracuseStep_odd_mul_two_pow_sub_one {a m : ℕ} (hodd : a % 2 = 1) (hm : 2 ≤ m) :
    syracuseStep (a * 2 ^ m - 1) = (3 * a) * 2 ^ (m - 1) - 1 := by
  have ha1 : 1 ≤ a := by omega
  have h2m : 2 * 2 ^ (m - 1) = 2 ^ m := by
    have : m = (m - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  have h2m1_ev : 2 ∣ 2 ^ (m - 1) := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m - 1 by omega)
    rw [he, show 1 + e = e + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
  have h2m1_ge2 : 2 ≤ 2 ^ (m - 1) :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hge4 : 4 ≤ a * 2 ^ m := by nlinarith
  have hnum : 3 * (a * 2 ^ m - 1) + 1 = 2 ^ 1 * ((3 * a) * 2 ^ (m - 1) - 1) := by
    have : 3 * (a * 2 ^ m) = 2 * ((3 * a) * 2 ^ (m - 1)) := by
      calc 3 * (a * 2 ^ m) = 3 * (a * (2 * 2 ^ (m - 1))) := by rw [h2m]
        _ = 2 * ((3 * a) * 2 ^ (m - 1)) := by ring
    have h3ge : 2 ≤ (3 * a) * 2 ^ (m - 1) := by nlinarith
    rw [pow_one]; omega
  have hres_odd : ((3 * a) * 2 ^ (m - 1) - 1) % 2 = 1 := by
    obtain ⟨t, ht⟩ := h2m1_ev
    have hmul : (3 * a) * 2 ^ (m - 1) = 2 * ((3 * a) * t) := by rw [ht]; ring
    have hge2 : 2 ≤ (3 * a) * 2 ^ (m - 1) := by nlinarith
    omega
  unfold syracuseStep; rw [hnum]; exact stripTwos_two_pow_mul_odd hres_odd

/-- Exact `1`-step `v = 2` Syracuse transition on odd Fermat-scaled integers `a · 2^m + 1` (`m ≥ 3`). -/
theorem syracuseStep_odd_mul_two_pow_add_one {a m : ℕ} (_hodd : a % 2 = 1) (hm : 3 ≤ m) :
    syracuseStep (a * 2 ^ m + 1) = (3 * a) * 2 ^ (m - 2) + 1 := by
  have h2m : 4 * 2 ^ (m - 2) = 2 ^ m := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, show 2 + (m - 2) = m by omega]
  have h2m2_ev : 2 ∣ 2 ^ (m - 2) := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m - 2 by omega)
    rw [he, show 1 + e = e + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
  have hnum : 3 * (a * 2 ^ m + 1) + 1 = 2 ^ 2 * ((3 * a) * 2 ^ (m - 2) + 1) := by
    calc 3 * (a * 2 ^ m + 1) + 1 = 3 * (a * 2 ^ m) + 4 := by ring
      _ = 3 * (a * (4 * 2 ^ (m - 2))) + 4 := by rw [h2m]
      _ = 2 ^ 2 * ((3 * a) * 2 ^ (m - 2) + 1) := by ring
  have hres_odd : ((3 * a) * 2 ^ (m - 2) + 1) % 2 = 1 := by
    obtain ⟨t, ht⟩ := h2m2_ev
    have : (3 * a) * 2 ^ (m - 2) = 2 * ((3 * a) * t) := by rw [ht]; ring
    omega
  unfold syracuseStep; rw [hnum]; exact stripTwos_two_pow_mul_odd hres_odd

/-- **Exact Scaled Mersenne Syracuse Orbit Theorem (`∀ a odd, ∀ j < m`)**:
`syracuseIter j (a · 2^m - 1) = (a · 3^j) · 2^(m - j) - 1`! -/
theorem mersenne_scaled_syracuse_orbit_exact {a m : ℕ} (ha : a % 2 = 1) :
    ∀ j < m, syracuseIter j (a * 2 ^ m - 1) = (a * 3 ^ j) * 2 ^ (m - j) - 1 := by
  intro j; induction j with
  | zero => intro _; simp [syracuseIter]
  | succ j ih =>
    intro hjm
    rw [syracuseIter_succ', ih (by omega)]
    have h3odd : (a * 3 ^ j) % 2 = 1 := by
      have h3 : 3 ^ j % 2 = 1 := by simpa using Nat.pow_mod 3 j 2
      rw [Nat.mul_mod, ha, h3]
    rw [syracuseStep_odd_mul_two_pow_sub_one h3odd (by omega)]
    rw [show m - j - 1 = m - (j + 1) by omega, show 3 * (a * 3 ^ j) = a * 3 ^ (j + 1) by rw [pow_succ']; ring]

/-- **Exact Scaled Fermat Syracuse Orbit Theorem (`∀ a odd, ∀ j, 2 * j < m`)**:
`syracuseIter j (a · 2^m + 1) = (a · 3^j) · 2^(m - 2 * j) + 1`! -/
theorem fermat_scaled_syracuse_orbit_exact {a m : ℕ} (ha : a % 2 = 1) :
    ∀ j, 2 * j < m → syracuseIter j (a * 2 ^ m + 1) = (a * 3 ^ j) * 2 ^ (m - 2 * j) + 1 := by
  intro j; induction j with
  | zero => intro _; simp [syracuseIter]
  | succ j ih =>
    intro hjm
    rw [syracuseIter_succ', ih (by omega)]
    have h3odd : (a * 3 ^ j) % 2 = 1 := by
      have h3 : 3 ^ j % 2 = 1 := by simpa using Nat.pow_mod 3 j 2
      rw [Nat.mul_mod, ha, h3]
    rw [syracuseStep_odd_mul_two_pow_add_one h3odd (by omega)]
    rw [show m - 2 * j - 2 = m - 2 * (j + 1) by omega, show 3 * (a * 3 ^ j) = a * 3 ^ (j + 1) by rw [pow_succ']; ring]

/-- Every `a · 2^m - 1` (`a` odd `< 2^(w - 1)`, `m ≥ w`) has exact `w`-NAF weight `2`. -/
theorem wnafWeight_two_of_odd_mul_two_pow_sub_one {w a m : ℕ} (hw : 2 ≤ w)
    (hodd : a % 2 = 1) (ha : a < 2 ^ (w - 1)) (hm : w ≤ m) :
    wnafWeight w ((a * 2 ^ m - 1 : ℕ) : ℤ) = 2 := by
  have ha1 : 1 ≤ a := by omega
  have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have h1le : 1 ≤ a * 2 ^ m := Nat.mul_pos ha1 h2m1
  have hcast : ((a * 2 ^ m - 1 : ℕ) : ℤ) = (-1 : ℤ) + (2 : ℤ) ^ m * (a : ℤ) := by
    have : ((a * 2 ^ m - 1 : ℕ) : ℤ) = ((a * 2 ^ m : ℕ) : ℤ) - 1 := by omega
    rw [this]; push_cast; ring
  have h2w1 : 2 ≤ 2 ^ (w - 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hm1_dig : wdig w (-1 : ℤ) = -1 := wdig_eq_self_of_bounds hw (by omega) (by omega)
  have hm1_q : wquot w (-1 : ℤ) = 0 := wquot_of_wdig_eq w hm1_dig
  have hm1_top : wnafTop w (-1 : ℤ) = 0 := wnafTop_odd_zero (by decide) hm1_q
  have hm1_wt : wnafWeight w (-1 : ℤ) = 1 := by rw [wnafWeight_odd hw (by decide), hm1_q, wnafWeight_zero]
  have ha_dig : wdig w (a : ℤ) = (a : ℤ) := wdig_eq_self_of_bounds hw (by omega) (by omega)
  have ha_q : wquot w (a : ℤ) = 0 := wquot_of_wdig_eq w ha_dig
  have ha_wt : wnafWeight w (a : ℤ) = 1 := by rw [wnafWeight_odd hw (by omega), ha_q, wnafWeight_zero]
  rw [hcast]
  have hiso := (wnaf_isolation hw (by decide : (-1 : ℤ) ≠ 0) (by omega : (a : ℤ) ≠ 0) (g := m) (by omega)).2.1
  rw [hiso, hm1_wt, ha_wt]

/-- Every `a · 2^m + 1` (`a` odd `< 2^(w - 1)`, `m ≥ w`) has exact `w`-NAF weight `2`. -/
theorem wnafWeight_two_of_odd_mul_two_pow_add_one {w a m : ℕ} (hw : 2 ≤ w)
    (hodd : a % 2 = 1) (ha : a < 2 ^ (w - 1)) (hm : w ≤ m) :
    wnafWeight w ((a * 2 ^ m + 1 : ℕ) : ℤ) = 2 := by
  have hcast : ((a * 2 ^ m + 1 : ℕ) : ℤ) = (1 : ℤ) + (2 : ℤ) ^ m * (a : ℤ) := by push_cast; ring
  have h2w1 : 2 ≤ 2 ^ (w - 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have h1_dig : wdig w (1 : ℤ) = 1 := wdig_eq_self_of_bounds hw (by omega) (by omega)
  have h1_q : wquot w (1 : ℤ) = 0 := wquot_of_wdig_eq w h1_dig
  have h1_top : wnafTop w (1 : ℤ) = 0 := wnafTop_odd_zero (by decide) h1_q
  have h1_wt : wnafWeight w (1 : ℤ) = 1 := by rw [wnafWeight_odd hw (by decide), h1_q, wnafWeight_zero]
  have ha_dig : wdig w (a : ℤ) = (a : ℤ) := wdig_eq_self_of_bounds hw (by omega) (by omega)
  have ha_q : wquot w (a : ℤ) = 0 := wquot_of_wdig_eq w ha_dig
  have ha_wt : wnafWeight w (a : ℤ) = 1 := by rw [wnafWeight_odd hw (by omega), ha_q, wnafWeight_zero]
  rw [hcast]
  have hiso := (wnaf_isolation hw (by decide : (1 : ℤ) ≠ 0) (by omega : (a : ℤ) ≠ 0) (g := m) (by omega)).2.1
  rw [hiso, h1_wt, ha_wt]

/-- **Universal `∀ w ≥ 2` Infinite Mersenne (`v = 1`) & Fermat (`v = 2`) `Ω(w)` Lower-Bound Families**:
For EVERY `w ≥ 2`, EVERY `J` with `3^J < 2^(w - 1)`, AND EVERY `N₀ : ℕ`, there exist BOTH an arbitrarily
large Mersenne witness `x > N₀` (`v = 1` steps) AND an arbitrarily large Fermat witness `x' > N₀`
(`v = 2` steps) staying strictly at `wnafWeight w = 2` for ALL `0 ≤ j ≤ J`! -/
theorem wnaf_weight_two_infinite_mersenne_and_fermat_lower_bounds {w J : ℕ} (hw : 2 ≤ w)
    (hJ : 3 ^ J < 2 ^ (w - 1)) (N₀ : ℕ) :
    (∃ x > N₀, x % 2 = 1 ∧ 1 < x ∧ ∀ j ≤ J, 1 < syracuseIter j x ∧ wnafWeight w (syracuseIter j x : ℤ) = 2) ∧
    (∃ x' > N₀, x' % 2 = 1 ∧ 1 < x' ∧ ∀ j ≤ J, 1 < syracuseIter j x' ∧ wnafWeight w (syracuseIter j x' : ℤ) = 2) := by
  have hpow_gt : ∀ n, n < 2 ^ n := fun n => Nat.lt_two_pow_self
  refine ⟨?_, ?_⟩
  · set m := J + w + N₀ + 1
    refine ⟨1 * 2 ^ m - 1, ?_, ?_, ?_, ?_⟩
    · have := hpow_gt m; omega
    · have h2ev : 2 ^ m % 2 = 0 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
        rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
      have h2ge : 4 ≤ 2 ^ m := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    · have h2ge : 4 ≤ 2 ^ m := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    · intro j hj
      rw [mersenne_scaled_syracuse_orbit_exact (by decide : 1 % 2 = 1) j (by omega), one_mul]
      have h3odd : 3 ^ j % 2 = 1 := by simpa using Nat.pow_mod 3 j 2
      have h3lt : 3 ^ j < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hj) hJ
      have h3ge1 : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
      have h2ge4 : 4 ≤ 2 ^ (m - j) := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      have hprod : 4 ≤ 3 ^ j * 2 ^ (m - j) := by nlinarith
      exact ⟨by omega, wnafWeight_two_of_odd_mul_two_pow_sub_one hw h3odd h3lt (by omega)⟩
  · set m := 2 * J + w + N₀ + 1
    refine ⟨1 * 2 ^ m + 1, ?_, ?_, ?_, ?_⟩
    · have := hpow_gt m; omega
    · have h2ev : 2 ^ m % 2 = 0 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
        rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
      omega
    · have h2ge : 4 ≤ 2 ^ m := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    · intro j hj
      rw [fermat_scaled_syracuse_orbit_exact (by decide : 1 % 2 = 1) j (by omega), one_mul]
      have h3odd : 3 ^ j % 2 = 1 := by simpa using Nat.pow_mod 3 j 2
      have h3lt : 3 ^ j < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hj) hJ
      have h3ge1 : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
      have h2ge4 : 4 ≤ 2 ^ (m - 2 * j) := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      have hprod : 4 ≤ 3 ^ j * 2 ^ (m - 2 * j) := by nlinarith
      exact ⟨by omega, wnafWeight_two_of_odd_mul_two_pow_add_one hw h3odd h3lt (by omega)⟩

end InfiniteMersenneAndFermatLowerBounds

/-! ## §6. Mandatory Double Brutal Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone -/

section DoubleFalsificationAndCapstone

/-- `3x - 1` Syracuse odd step `stripTwos (3 * n - 1)`. -/
def syracuseMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)

/-- **Mandatory Falsification 1 (`3x - 1` Sign-Specificity for `wNAF_8 W ≤ 2`)**:
EVERY SINGLE element of BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` has
`wnafWeight 8 = 1 ≤ 2` (all `< 128 = 2^7`!), proving our ZERO-`v`-cap `wNAF_8 W ≤ 2` strict-DAG
critically depends on the `+1` sign! -/
theorem falsification_three_x_minus_one_wnaf8_weight_one_breaks :
    (syracuseMinusStep 5 = 7 ∧ syracuseMinusStep 7 = 5 ∧
      ([5, 7].all fun n => wnafWeight 8 (n : ℤ) == 1) = true) ∧
    (syracuseMinusStep 17 = 25 ∧ syracuseMinusStep 25 = 37 ∧ syracuseMinusStep 37 = 55 ∧
      syracuseMinusStep 55 = 41 ∧ syracuseMinusStep 41 = 61 ∧ syracuseMinusStep 61 = 91 ∧
      syracuseMinusStep 91 = 17 ∧
      ([17, 25, 37, 55, 41, 61, 91].all fun n => wnafWeight 8 (n : ℤ) == 1) = true) := by
  decide

/-- **Mandatory Falsification 2 (`ℤ_{(2)}` Rational `3x + 1` Integrality Separation)**:
Explicit primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` (`K = 2, D = 7`) and
`283/13 → ... → 283/13` (`K = 5, D = 13`) confirm that `ℕ`-integrality (finite `w`-NAF expansions)
is strictly load-bearing! -/
theorem falsification_z2_integrality_separation_wave23 :
    (2 ^ 4 - 3 ^ 2 = 7 ∧ Nat.gcd 5 7 = 1 ∧ ¬ (7 ∣ 5) ∧
      3 * 5 + 7 = 2 ^ 1 * 11 ∧ 3 * 11 + 7 = 2 ^ 3 * 5) ∧
    (2 ^ 8 - 3 ^ 5 = 13 ∧ Nat.gcd 283 13 = 1 ∧ ¬ (13 ∣ 283) ∧
      3 * 283 + 13 = 2 ^ 1 * 431 ∧ 3 * 431 + 13 = 2 ^ 1 * 653 ∧
      3 * 653 + 13 = 2 ^ 2 * 493 ∧ 3 * 493 + 13 = 2 ^ 2 * 373 ∧
      3 * 373 + 13 = 2 ^ 2 * 283) := by
  decide

/-- **Phase 25 Pillar 2 Wave 23 Master Capstone**:
Unconditional ZERO-`v`-Cap (`∀ v_j ≥ 1`, `∀ K ≥ 1`, ZERO Baker/Sieves/PNT) `wNAF_8 W ≤ 2` Exact
Minimax Escape Time `= 72` (attained by `7` witnesses incl. `12,699` & `3`-coprime `50,797` hitting `1`!),
ALL-`K` nontrivial cycle rigidity `wnafWeight 8 ≥ 3`, AND Universal `∀ w ≥ 2` Infinite Mersenne (`v = 1`)
& Fermat (`v = 2`) `Ω(w)` Lower-Bound Families! -/
theorem zero_vcap_wnaf8_packed_bst_exact_minimax_and_infinite_families_master :
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 72, syracuseIter i x = 1 ∨ 3 ≤ wnafWeight 8 (syracuseIter i x : ℤ)) ∧
    (∀ B < 72, ¬ (∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 →
      ∃ i ≤ B, syracuseIter i x = 1 ∨ 3 ≤ wnafWeight 8 (syracuseIter i x : ℤ))) ∧
    (∀ K n₀, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      ∃ j < K, 3 ≤ wnafWeight 8 (syracuseIter j n₀ : ℤ)) ∧
    (∀ w J, 2 ≤ w → 3 ^ J < 2 ^ (w - 1) → ∀ N₀,
      (∃ x > N₀, x % 2 = 1 ∧ 1 < x ∧ ∀ j ≤ J, 1 < syracuseIter j x ∧ wnafWeight w (syracuseIter j x : ℤ) = 2) ∧
      (∃ x' > N₀, x' % 2 = 1 ∧ 1 < x' ∧ ∀ j ≤ J, 1 < syracuseIter j x' ∧ wnafWeight w (syracuseIter j x' : ℤ) = 2)) :=
  ⟨wnaf8_exact_minimax_escape_time_eq_72.1,
   wnaf8_exact_minimax_escape_time_eq_72.2,
   fun _ _ h1 h2 hK hcyc => wnaf8_all_K_cycle_max_weight_ge_three h1 h2 hK hcyc,
   fun _ _ hw hJ N₀ => wnaf_weight_two_infinite_mersenne_and_fermat_lower_bounds hw hJ N₀⟩

end DoubleFalsificationAndCapstone

end ZeroVCapForwardWNAFEightStrictDAG

end
