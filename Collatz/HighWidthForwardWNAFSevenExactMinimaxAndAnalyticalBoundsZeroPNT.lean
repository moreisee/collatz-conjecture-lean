module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.ModEq

/-!
# Phase 25 Pillar 2 Wave 18: High-Width Forward `wNAF_7` (`W ≤ 2`, ZERO `v` Cap!) Exact Minimax Escape Time (`= 66`, Attained at `x = 4,551`), Universal `w`-NAF Prefix-Weight Cutoff, & Analytical `Ω(w)` Mersenne Lower Bound (`∀ K ≥ 1`, ZERO Sieves, ZERO Baker, ZERO PNT)

This standalone pure-theory module pushes the ZERO-`v`-cap (`∀ v_j ≥ 1`, ALL-`K`) Forward `w`-NAF
carry-isolation strict-DAG frontier to width `w = 7` (64 signed odd digits `{±1, ±3, ..., ±63}` at
arbitrary non-aligned bit-shifts `2^g` with gap `≥ 7`) and proves THREE flagship theoretical results:

1. **Universal `∀ w ≥ 2, ∀ rem ≥ 1` Forward `w`-NAF Prefix-Weight Cutoff Theorem (`wnafPrefixCutAux_sound`)**:
   Whenever `2^s ∣ (y - b)`, `2^s ≤ 2 * |y|` (zero-loss binary size invariant!), and `b` already has
   `rem` nonzero `w`-NAF digits strictly below bit `s`, `y` MUST satisfy `rem + 1 ≤ wnafWeight w y`!
   Combined with O(1) `maxExtra == 1` final-digit pruning (`n < 2^(w-1)`), this speeds up `W = 2`
   certificate verification while remaining 100% elementary and kernel-verified.
2. **ZERO-`v`-Cap World Record `wNAF_7 W ≤ 2` (`8,692` BST nodes, `9,968` ed, `max = 65`) & EXACT ATTAINED MINIMAX ESCAPE TIME `= 66`**:
   - **Upper bound (`wnaf7_weight_le_two_global_all_orbit_escape`)**: For EVERY odd integer `x > 1`
     (`∀ v_j ≥ 1`, ZERO `v` cap!), within `≤ 66` odd Syracuse steps the orbit hits `1` or reaches
     `wnafWeight 7 ≥ 3`!
   - **Tight lower bound (`wnaf7_minimax_witness_4551`)**: Concrete odd integer `x = 4,551 = -57 + 9 · 2^9`
     stays in `{x > 1 : wnafWeight 7 x ≤ 2}` for ALL `66` indices `i = 0, 1, ..., 65` before reaching
     `syracuseIter 66 4551 = 1`!
   - **Exact Minimax Equality (`wnaf7_exact_minimax_escape_time_eq_66`)**: `66` is the EXACT tight
     minimax escape time over ALL infinitely many odd integers `x > 1` (NO `B < 66` works!).
   - **ALL-`K` Nontrivial Cycle Rigidity (`wnaf7_all_K_cycle_max_weight_ge_three`)**: EVERY nontrivial
     `3x + 1` cycle (`∀ K ≥ 1`, ZERO `v` cap!) attains `wnafWeight 7 ≥ 3`.
3. **Universal `∀ w ≥ 2` Analytical Escape-Time Lower Bound (`mersenne_syracuse_orbit_exact` & `wnaf_weight_two_analytical_escape_lower_bound`)**:
   - Proves unconditionally `∀ k ≥ 1, ∀ j < k, syracuseIter j (2^k - 1) = 3^j * 2^(k - j) - 1`.
   - Proves unconditionally `∀ w ≥ 2, ∀ J` with `3^J < 2^(w - 1)`, `x = 2^(J + w) - 1` stays strictly
     at `wnafWeight w = 2` for ALL `j ≤ J` (`≥ ⌊(w - 1)/log₂ 3⌋ + 1` steps, proving the `W = 2` escape
     time grows without bound as `w → ∞`!).
4. **Mandatory Double Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone**:
   - Both `3x - 1` cycles `{5, 7}` and `{17..91}` satisfy `wnafWeight 7 ≤ 2` (with `{17..91}` tightly
     attaining `wnafWeight 7 91 = 2`), plus primitive `ℤ_{(2)}` rational cycles `5/7 ↔ 11/7` and `283/13`.
-/

@[expose] public section

namespace HighWidthForwardWNAFSevenStrictDAG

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


/-- **100% Pure-`ℕ` Direct `W = 2` Forward `w`-NAF Row Checker** with **Prefix-Weight Cutoff + Isolation Skip**
(`18,432 → 10,499` calls on `wNAF_7`, ZERO `v` cap!)! -/
def checkWnafTwoRowNat (w C : ℕ) (tree : RankBst) (e₀ : ℕ) (neg : Bool) (mag : ℕ) : Bool :=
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
  let gCut := match wnafPrefixCutAux w H M bmag 0 2 bmag with
    | some cut => min C (vA + cut)
    | none => C
  let topB := wnafTopNatAux w H M bmag bmag
  let gIso := min C (vA + topB + w)
  let okExact := checkRange w (gCut - 1) fun g =>
    let pw := 2 ^ g
    checkRange 0 (Q - 1) fun i =>
      let d₁ := 2 * i + 1
      if gIso ≤ g && H ≤ 3 * d₁ then true
      else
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
  cases rest with
  | nil =>
    have hx_eq : (x : ℤ) = d₀ := wRealizes_no_cap (by simp) hx
    have h1 := hrow.1.1
    have hnot_neg : decide (d₀ < 0) = false := by simp [show ¬ d₀ < 0 by omega]
    have hmag_x : d₀.natAbs = x := by omega
    have hfn_eq : fwdNumNat (decide (d₀ < 0)) d₀.natAbs = 3 * x + 1 := by
      rw [hnot_neg, hmag_x]; rfl
    rw [hfn_eq, hystr, hnot_neg, hmag_x, hky] at h1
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
        have hrel_of_lt : vA < g → (y : ℤ) = bOut + (2 : ℤ) ^ (g - vA) * (3 * d₁) ∧ 2 ^ (g - vA) ≤ 2 * (y : ℤ).natAbs := by
          intro hvlt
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
          have hy_rhs : (y : ℤ) = rhs := by
            apply mul_left_cancel₀ (show ((2 ^ vA : ℕ) : ℤ) ≠ 0 by positivity)
            rw [hv_eq] at hstep_z; exact hstep_z
          refine ⟨hy_rhs, ?_⟩
          obtain ⟨_, _, hd0_lo, _, _⟩ := wdig_odd_props hw hd₀odd
          rw [hd₀] at hd0_lo
          have hpow_le : 2 ^ (w - 1) ≤ 2 ^ (g - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2g : 2 * 2 ^ (g - 1) = 2 ^ g := by
            have : g = (g - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ']
          have h2d0 : -((2 ^ g : ℕ) : ℤ) < 2 * d₀ := by
            have : ((2 ^ (w - 1) : ℕ) : ℤ) ≤ ((2 ^ (g - 1) : ℕ) : ℤ) := by exact_mod_cast hpow_le
            have : 2 * ((2 ^ (g - 1) : ℕ) : ℤ) = ((2 ^ g : ℕ) : ℤ) := by exact_mod_cast h2g
            omega
          have hx_ge : ((2 ^ g : ℕ) : ℤ) < 2 * (x : ℤ) := by
            have hd1g : (2 : ℤ) ^ g ≤ (2 : ℤ) ^ g * d₁ := le_mul_of_one_le_right (by positivity) (by omega)
            have hg_cast : ((2 ^ g : ℕ) : ℤ) = (2 : ℤ) ^ g := by push_cast; rfl
            rw [hx_eq]; linarith
          have h3x_gt : ((2 ^ g : ℕ) : ℤ) < (3 * x + 1 : ℤ) := by linarith
          have h3x_nat : 2 ^ g < 2 ^ vA * y := by
            have : 2 ^ g < 3 * x + 1 := by exact_mod_cast h3x_gt
            rwa [← hstep, hv_eq] at this
          have hy_gt_p : 2 ^ (g - vA) < y := by
            have hmul_lt : 2 ^ vA * 2 ^ (g - vA) < 2 ^ vA * y := by
              rw [← pow_add, show vA + (g - vA) = g by omega]; exact h3x_nat
            exact Nat.lt_of_mul_lt_mul_left hmul_lt
          simp only [Int.natAbs_natCast]; omega
        have hg_lt_cut : g < (match wnafPrefixCutAux w (2 ^ (w - 1)) (2 ^ w)
            (stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs)) 0 2
            (stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs)) with
            | some cut => min C (vA + cut) | none => C) := by
          cases hcut : wnafPrefixCutAux w (2 ^ (w - 1)) (2 ^ w)
              (stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs)) 0 2
              (stripTwos (fwdNumNat (decide (d₀ < 0)) d₀.natAbs)) with
          | none => exact hgC
          | some cut =>
            dsimp only; rw [lt_min_iff]; refine ⟨hgC, ?_⟩
            by_contra hle_cut
            have hcut_ge := wnafPrefixCutAux_ge w (2 ^ (w - 1)) (2 ^ w) _ 0 2 _ cut hcut
            obtain ⟨hy_rhs, hsz_y⟩ := hrel_of_lt (by omega)
            have hdvd_y : (2 : ℤ) ^ (g - vA) ∣ ((y : ℤ) - bOut) := ⟨3 * d₁, by linarith [hy_rhs]⟩
            have h3 := wnafPrefixCutAux_sound hw _ 0 2 _ cut bOut (y : ℤ) (g - vA)
              hcut (by decide) hbOut_abs (by omega) hdvd_y hsz_y
            omega
        have hEx := hrow.1.2
        rw [hvA_nat] at hEx
        have hExg := checkRange_sound hEx hp.1 (by omega)
        have hExi := checkRange_sound hExg (g := i) (Nat.zero_le _) (by omega)
        have hnot_skip : ¬ (min C (vA + wnafTop w bOut + w) ≤ g ∧ 2 ^ (w - 1) ≤ 3 * (2 * i + 1)) := by
          intro ⟨hgi, h3ge⟩
          have hgi' : vA + wnafTop w bOut + w ≤ g := by omega
          obtain ⟨hy_rhs, _⟩ := hrel_of_lt (by omega)
          set U : ℤ := 3 * d₁
          have hUne : U ≠ 0 := by omega
          have hUodd : U % 2 ≠ 0 := by omega
          have hwt_iso := (wnaf_isolation hw hbOut_ne hUne (by omega : wnafTop w bOut + w ≤ g - vA)).2.1
          rw [← hy_rhs] at hwt_iso
          have hwb1 : 1 ≤ wnafWeight w bOut := wnafWeight_pos hw hbOut_ne
          have hwU1 : 1 ≤ wnafWeight w U := wnafWeight_pos hw hUne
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
        rw [htopb_eq] at hExi
        simp only [decide_eq_true_eq, hnot_skip, ↓reduceIte] at hExi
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

/-! ## §4. ZERO-`v`-Cap World Record `wNAF_7 W ≤ 2` (`8,692` BST Nodes, `max = 65`) & Exact Attained Minimax Escape Time `= 66` -/

section WNAFSevenWorldRecordAndExactMinimax

-- wNAF_7: w=7 C=16 W=2 (ZERO v-cap!) | nz=8692 ed=9968 max=65
private def wnaf7Tree_L_L_L_L : RankBst := (.node 2014 14 (.node 1076 3 (.node 754 47 (.node 687 12 (.node 52 10 (.node 44 3 (.node 39 1 (.node 37 5 (.node 36 4 (.node 34 1 .leaf .leaf) .leaf) (.node 38 3 .leaf .leaf)) (.node 41 2 (.node 40 4 .leaf .leaf) (.node 42 5 .leaf .leaf))) (.node 48 38 (.node 46 40 (.node 45 6 .leaf .leaf) (.node 47 4 .leaf .leaf)) (.node 50 2 (.node 49 7 .leaf .leaf) (.node 51 5 .leaf .leaf)))) (.node 61 9 (.node 57 6 (.node 55 3 (.node 54 8 (.node 53 39 .leaf .leaf) .leaf) (.node 56 37 .leaf .leaf)) (.node 59 1 (.node 58 6 .leaf .leaf) (.node 60 40 .leaf .leaf))) (.node 683 7 (.node 63 4 (.node 62 9 .leaf .leaf) (.node 64 38 .leaf .leaf)) (.node 685 7 (.node 684 5 .leaf .leaf) (.node 686 6 .leaf .leaf))))) (.node 704 15 (.node 696 11 (.node 692 41 (.node 690 9 (.node 689 18 (.node 688 39 .leaf .leaf) .leaf) (.node 691 26 .leaf .leaf)) (.node 694 8 (.node 693 5 .leaf .leaf) (.node 695 8 .leaf .leaf))) (.node 700 31 (.node 698 33 (.node 697 11 .leaf .leaf) (.node 699 19 .leaf .leaf)) (.node 702 10 (.node 701 17 .leaf .leaf) (.node 703 10 .leaf .leaf)))) (.node 713 14 (.node 709 11 (.node 707 54 (.node 706 13 (.node 705 20 .leaf .leaf) .leaf) (.node 708 3 .leaf .leaf)) (.node 711 57 (.node 710 6 .leaf .leaf) (.node 712 28 .leaf .leaf))) (.node 750 46 (.node 748 42 (.node 714 14 .leaf .leaf) (.node 749 8 .leaf .leaf)) (.node 752 12 (.node 751 35 .leaf .leaf) (.node 753 44 .leaf .leaf)))))) (.node 880 22 (.node 773 47 (.node 763 50 (.node 759 13 (.node 757 41 (.node 756 24 (.node 755 45 .leaf .leaf) .leaf) (.node 758 15 .leaf .leaf)) (.node 761 16 (.node 760 15 .leaf .leaf) (.node 762 45 .leaf .leaf))) (.node 767 46 (.node 765 7 (.node 764 19 .leaf .leaf) (.node 766 17 .leaf .leaf)) (.node 769 10 (.node 768 51 .leaf .leaf) (.node 771 13 .leaf .leaf)))) (.node 818 44 (.node 814 32 (.node 779 1 (.node 777 28 (.node 775 6 .leaf .leaf) .leaf) (.node 813 40 .leaf .leaf)) (.node 816 35 (.node 815 29 .leaf .leaf) (.node 817 13 .leaf .leaf))) (.node 822 22 (.node 820 62 (.node 819 42 .leaf .leaf) (.node 821 60 .leaf .leaf)) (.node 878 14 (.node 823 51 .leaf .leaf) (.node 879 10 .leaf .leaf))))) (.node 951 1 (.node 943 14 (.node 885 1 (.node 883 20 (.node 882 53 (.node 881 16 .leaf .leaf) .leaf) (.node 884 23 .leaf .leaf)) (.node 887 1 (.node 886 48 .leaf .leaf) (.node 888 32 .leaf .leaf))) (.node 947 1 (.node 945 7 (.node 944 18 .leaf .leaf) (.node 946 13 .leaf .leaf)) (.node 949 1 (.node 948 1 .leaf .leaf) (.node 950 1 .leaf .leaf)))) (.node 1014 1 (.node 1010 15 (.node 1008 21 (.node 953 1 (.node 952 1 .leaf .leaf) .leaf) (.node 1009 54 .leaf .leaf)) (.node 1012 1 (.node 1011 3 .leaf .leaf) (.node 1013 1 .leaf .leaf))) (.node 1018 1 (.node 1016 1 (.node 1015 1 .leaf .leaf) (.node 1017 1 .leaf .leaf)) (.node 1074 18 (.node 1073 9 .leaf .leaf) (.node 1075 2 .leaf .leaf))))))) (.node 1398 42 (.node 1272 1 (.node 1147 1 (.node 1139 2 (.node 1081 1 (.node 1079 1 (.node 1078 1 (.node 1077 1 .leaf .leaf) .leaf) (.node 1080 1 .leaf .leaf)) (.node 1083 1 (.node 1082 1 .leaf .leaf) (.node 1138 19 .leaf .leaf))) (.node 1143 1 (.node 1141 2 (.node 1140 2 .leaf .leaf) (.node 1142 1 .leaf .leaf)) (.node 1145 1 (.node 1144 1 .leaf .leaf) (.node 1146 1 .leaf .leaf)))) (.node 1210 1 (.node 1206 2 (.node 1204 2 (.node 1203 3 (.node 1148 1 .leaf .leaf) .leaf) (.node 1205 2 .leaf .leaf)) (.node 1208 1 (.node 1207 1 .leaf .leaf) (.node 1209 1 .leaf .leaf))) (.node 1268 3 (.node 1212 1 (.node 1211 1 .leaf .leaf) (.node 1213 1 .leaf .leaf)) (.node 1270 2 (.node 1269 2 .leaf .leaf) (.node 1271 2 .leaf .leaf))))) (.node 1343 5 (.node 1335 7 (.node 1277 1 (.node 1275 1 (.node 1274 1 (.node 1273 1 .leaf .leaf) .leaf) (.node 1276 1 .leaf .leaf)) (.node 1333 7 (.node 1278 1 .leaf .leaf) (.node 1334 34 .leaf .leaf))) (.node 1339 18 (.node 1337 12 (.node 1336 47 .leaf .leaf) (.node 1338 20 .leaf .leaf)) (.node 1341 26 (.node 1340 45 .leaf .leaf) (.node 1342 53 .leaf .leaf)))) (.node 1352 22 (.node 1348 9 (.node 1346 8 (.node 1345 8 (.node 1344 49 .leaf .leaf) .leaf) (.node 1347 11 .leaf .leaf)) (.node 1350 24 (.node 1349 19 .leaf .leaf) (.node 1351 17 .leaf .leaf))) (.node 1358 7 (.node 1354 20 (.node 1353 10 .leaf .leaf) (.node 1356 49 .leaf .leaf)) (.node 1362 57 (.node 1360 28 .leaf .leaf) (.node 1364 11 .leaf .leaf)))))) (.node 1530 22 (.node 1415 21 (.node 1407 58 (.node 1403 56 (.node 1401 52 (.node 1400 46 (.node 1399 44 .leaf .leaf) .leaf) (.node 1402 12 .leaf .leaf)) (.node 1405 26 (.node 1404 47 .leaf .leaf) (.node 1406 24 .leaf .leaf))) (.node 1411 16 (.node 1409 7 (.node 1408 15 .leaf .leaf) (.node 1410 15 .leaf .leaf)) (.node 1413 9 (.node 1412 45 .leaf .leaf) (.node 1414 19 .leaf .leaf)))) (.node 1429 3 (.node 1421 5 (.node 1418 51 (.node 1417 6 (.node 1416 17 .leaf .leaf) .leaf) (.node 1419 56 .leaf .leaf)) (.node 1425 3 (.node 1423 42 .leaf .leaf) (.node 1427 11 .leaf .leaf))) (.node 1466 35 (.node 1464 49 (.node 1463 16 .leaf .leaf) (.node 1465 11 .leaf .leaf)) (.node 1528 14 (.node 1467 8 .leaf .leaf) (.node 1529 10 .leaf .leaf))))) (.node 1997 45 (.node 1989 3 (.node 1985 41 (.node 1983 2 (.node 1658 21 (.node 1593 31 .leaf .leaf) .leaf) (.node 1984 5 .leaf .leaf)) (.node 1987 7 (.node 1986 11 .leaf .leaf) (.node 1988 39 .leaf .leaf))) (.node 1993 15 (.node 1991 7 (.node 1990 9 .leaf .leaf) (.node 1992 24 .leaf .leaf)) (.node 1995 42 (.node 1994 13 .leaf .leaf) (.node 1996 18 .leaf .leaf)))) (.node 2006 13 (.node 2002 46 (.node 2000 31 (.node 1999 43 (.node 1998 33 .leaf .leaf) .leaf) (.node 2001 17 .leaf .leaf)) (.node 2004 15 (.node 2003 34 .leaf .leaf) (.node 2005 5 .leaf .leaf))) (.node 2010 52 (.node 2008 13 (.node 2007 42 .leaf .leaf) (.node 2009 11 .leaf .leaf)) (.node 2012 28 (.node 2011 16 .leaf .leaf) (.node 2013 14 .leaf .leaf)))))))) (.node 2503 14 (.node 2181 40 (.node 2114 3 (.node 2064 19 (.node 2056 4 (.node 2052 12 (.node 2050 10 (.node 2049 8 (.node 2048 6 .leaf .leaf) .leaf) (.node 2051 6 .leaf .leaf)) (.node 2054 11 (.node 2053 44 .leaf .leaf) (.node 2055 9 .leaf .leaf))) (.node 2060 25 (.node 2058 15 (.node 2057 17 .leaf .leaf) (.node 2059 8 .leaf .leaf)) (.node 2062 45 (.node 2061 6 .leaf .leaf) (.node 2063 4 .leaf .leaf)))) (.node 2073 47 (.node 2069 10 (.node 2067 10 (.node 2066 7 (.node 2065 48 .leaf .leaf) .leaf) (.node 2068 15 .leaf .leaf)) (.node 2071 13 (.node 2070 5 .leaf .leaf) (.node 2072 18 .leaf .leaf))) (.node 2077 9 (.node 2075 16 (.node 2074 8 .leaf .leaf) (.node 2076 9 .leaf .leaf)) (.node 2079 4 (.node 2078 9 .leaf .leaf) (.node 2113 1 .leaf .leaf))))) (.node 2131 41 (.node 2123 39 (.node 2119 6 (.node 2117 2 (.node 2116 40 (.node 2115 5 .leaf .leaf) .leaf) (.node 2118 8 .leaf .leaf)) (.node 2121 7 (.node 2120 9 .leaf .leaf) (.node 2122 2 .leaf .leaf))) (.node 2127 9 (.node 2125 6 (.node 2124 32 .leaf .leaf) (.node 2126 35 .leaf .leaf)) (.node 2129 7 (.node 2128 14 .leaf .leaf) (.node 2130 12 .leaf .leaf)))) (.node 2140 16 (.node 2136 13 (.node 2134 44 (.node 2133 5 (.node 2132 29 .leaf .leaf) .leaf) (.node 2135 8 .leaf .leaf)) (.node 2138 11 (.node 2137 42 .leaf .leaf) (.node 2139 11 .leaf .leaf))) (.node 2144 21 (.node 2142 45 (.node 2141 1 .leaf .leaf) (.node 2143 33 .leaf .leaf)) (.node 2179 3 (.node 2178 4 .leaf .leaf) (.node 2180 10 .leaf .leaf)))))) (.node 2253 22 (.node 2198 51 (.node 2190 42 (.node 2186 12 (.node 2184 30 (.node 2183 8 (.node 2182 36 .leaf .leaf) .leaf) (.node 2185 9 .leaf .leaf)) (.node 2188 22 (.node 2187 2 .leaf .leaf) (.node 2189 32 .leaf .leaf))) (.node 2194 26 (.node 2192 45 (.node 2191 35 .leaf .leaf) (.node 2193 14 .leaf .leaf)) (.node 2196 17 (.node 2195 12 .leaf .leaf) (.node 2197 29 .leaf .leaf)))) (.node 2245 10 (.node 2207 45 (.node 2203 11 (.node 2201 13 (.node 2199 44 .leaf .leaf) .leaf) (.node 2205 16 .leaf .leaf)) (.node 2243 4 (.node 2209 21 .leaf .leaf) (.node 2244 37 .leaf .leaf))) (.node 2249 30 (.node 2247 36 (.node 2246 23 .leaf .leaf) (.node 2248 27 .leaf .leaf)) (.node 2251 12 (.node 2250 16 .leaf .leaf) (.node 2252 12 .leaf .leaf))))) (.node 2378 9 (.node 2316 48 (.node 2312 12 (.node 2310 17 (.node 2309 37 (.node 2308 38 .leaf .leaf) .leaf) (.node 2311 23 .leaf .leaf)) (.node 2314 47 (.node 2313 27 .leaf .leaf) (.node 2315 16 .leaf .leaf))) (.node 2374 13 (.node 2318 20 (.node 2317 12 .leaf .leaf) (.node 2373 38 .leaf .leaf)) (.node 2376 21 (.node 2375 17 .leaf .leaf) (.node 2377 12 .leaf .leaf)))) (.node 2441 21 (.node 2383 20 (.node 2381 4 (.node 2380 10 (.node 2379 47 .leaf .leaf) .leaf) (.node 2382 58 .leaf .leaf)) (.node 2439 13 (.node 2438 14 .leaf .leaf) (.node 2440 11 .leaf .leaf))) (.node 2445 5 (.node 2443 5 (.node 2442 5 .leaf .leaf) (.node 2444 4 .leaf .leaf)) (.node 2447 58 (.node 2446 4 .leaf .leaf) (.node 2448 2 .leaf .leaf))))))) (.node 2717 1 (.node 2645 35 (.node 2574 1 (.node 2512 1 (.node 2508 3 (.node 2506 3 (.node 2505 6 (.node 2504 6 .leaf .leaf) .leaf) (.node 2507 3 .leaf .leaf)) (.node 2510 1 (.node 2509 4 .leaf .leaf) (.node 2511 2 .leaf .leaf))) (.node 2570 2 (.node 2568 7 (.node 2513 2 .leaf .leaf) (.node 2569 4 .leaf .leaf)) (.node 2572 1 (.node 2571 3 .leaf .leaf) (.node 2573 1 .leaf .leaf)))) (.node 2637 24 (.node 2633 36 (.node 2577 1 (.node 2576 1 (.node 2575 1 .leaf .leaf) .leaf) (.node 2578 1 .leaf .leaf)) (.node 2635 7 (.node 2634 51 .leaf .leaf) (.node 2636 28 .leaf .leaf))) (.node 2641 26 (.node 2639 59 (.node 2638 56 .leaf .leaf) (.node 2640 21 .leaf .leaf)) (.node 2643 16 (.node 2642 6 .leaf .leaf) (.node 2644 44 .leaf .leaf))))) (.node 2700 46 (.node 2654 4 (.node 2650 7 (.node 2648 1 (.node 2647 40 (.node 2646 6 .leaf .leaf) .leaf) (.node 2649 1 .leaf .leaf)) (.node 2652 1 (.node 2651 4 .leaf .leaf) (.node 2653 1 .leaf .leaf))) (.node 2662 2 (.node 2658 2 (.node 2656 1 .leaf .leaf) (.node 2660 1 .leaf .leaf)) (.node 2698 42 (.node 2664 1 .leaf .leaf) (.node 2699 20 .leaf .leaf)))) (.node 2709 1 (.node 2705 1 (.node 2703 56 (.node 2702 24 (.node 2701 35 .leaf .leaf) .leaf) (.node 2704 47 .leaf .leaf)) (.node 2707 1 (.node 2706 24 .leaf .leaf) (.node 2708 15 .leaf .leaf))) (.node 2713 1 (.node 2711 1 (.node 2710 15 .leaf .leaf) (.node 2712 1 .leaf .leaf)) (.node 2715 1 (.node 2714 2 .leaf .leaf) (.node 2716 1 .leaf .leaf)))))) (.node 3299 55 (.node 2958 1 (.node 2764 32 (.node 2725 1 (.node 2721 1 (.node 2719 1 (.node 2718 2 .leaf .leaf) .leaf) (.node 2723 1 .leaf .leaf)) (.node 2729 1 (.node 2727 1 .leaf .leaf) (.node 2763 11 .leaf .leaf))) (.node 2828 50 (.node 2766 16 (.node 2765 19 .leaf .leaf) (.node 2767 65 .leaf .leaf)) (.node 2830 1 (.node 2829 30 .leaf .leaf) (.node 2893 14 .leaf .leaf)))) (.node 3291 24 (.node 3287 48 (.node 3285 17 (.node 3284 15 (.node 3283 41 .leaf .leaf) .leaf) (.node 3286 11 .leaf .leaf)) (.node 3289 23 (.node 3288 10 .leaf .leaf) (.node 3290 21 .leaf .leaf))) (.node 3295 18 (.node 3293 10 (.node 3292 14 .leaf .leaf) (.node 3294 49 .leaf .leaf)) (.node 3297 40 (.node 3296 16 .leaf .leaf) (.node 3298 50 .leaf .leaf))))) (.node 3349 5 (.node 3308 2 (.node 3304 9 (.node 3302 2 (.node 3301 12 (.node 3300 12 .leaf .leaf) .leaf) (.node 3303 27 .leaf .leaf)) (.node 3306 2 (.node 3305 2 .leaf .leaf) (.node 3307 5 .leaf .leaf))) (.node 3312 2 (.node 3310 35 (.node 3309 2 .leaf .leaf) (.node 3311 2 .leaf .leaf)) (.node 3314 11 (.node 3313 50 .leaf .leaf) (.node 3348 3 .leaf .leaf)))) (.node 3358 15 (.node 3354 47 (.node 3352 12 (.node 3351 35 (.node 3350 46 .leaf .leaf) .leaf) (.node 3353 44 .leaf .leaf)) (.node 3356 4 (.node 3355 45 .leaf .leaf) (.node 3357 12 .leaf .leaf))) (.node 3362 1 (.node 3360 25 (.node 3359 2 .leaf .leaf) (.node 3361 16 .leaf .leaf)) (.node 3364 2 (.node 3363 1 .leaf .leaf) (.node 3365 2 .leaf .leaf)))))))))
private def wnaf7Tree_L_L_L_R : RankBst := (.node 4852 58 (.node 4010 8 (.node 3742 1 (.node 3546 5 (.node 3421 14 (.node 3413 45 (.node 3373 2 (.node 3369 10 (.node 3368 2 (.node 3367 1 .leaf .leaf) .leaf) (.node 3371 1 .leaf .leaf)) (.node 3377 2 (.node 3375 1 .leaf .leaf) (.node 3379 1 .leaf .leaf))) (.node 3417 53 (.node 3415 29 (.node 3414 8 .leaf .leaf) (.node 3416 16 .leaf .leaf)) (.node 3419 2 (.node 3418 10 .leaf .leaf) (.node 3420 1 .leaf .leaf)))) (.node 3484 1 (.node 3480 2 (.node 3478 14 (.node 3423 2 (.node 3422 1 .leaf .leaf) .leaf) (.node 3479 10 .leaf .leaf)) (.node 3482 1 (.node 3481 13 .leaf .leaf) (.node 3483 1 .leaf .leaf))) (.node 3488 1 (.node 3486 1 (.node 3485 1 .leaf .leaf) (.node 3487 1 .leaf .leaf)) (.node 3544 18 (.node 3543 14 .leaf .leaf) (.node 3545 2 .leaf .leaf))))) (.node 3617 1 (.node 3609 2 (.node 3551 1 (.node 3549 1 (.node 3548 1 (.node 3547 1 .leaf .leaf) .leaf) (.node 3550 1 .leaf .leaf)) (.node 3553 1 (.node 3552 1 .leaf .leaf) (.node 3608 10 .leaf .leaf))) (.node 3613 1 (.node 3611 2 (.node 3610 2 .leaf .leaf) (.node 3612 1 .leaf .leaf)) (.node 3615 1 (.node 3614 1 .leaf .leaf) (.node 3616 1 .leaf .leaf)))) (.node 3680 1 (.node 3676 2 (.node 3674 2 (.node 3673 2 (.node 3618 1 .leaf .leaf) .leaf) (.node 3675 2 .leaf .leaf)) (.node 3678 1 (.node 3677 1 .leaf .leaf) (.node 3679 1 .leaf .leaf))) (.node 3738 2 (.node 3682 1 (.node 3681 1 .leaf .leaf) (.node 3683 1 .leaf .leaf)) (.node 3740 2 (.node 3739 2 .leaf .leaf) (.node 3741 2 .leaf .leaf)))))) (.node 3938 39 (.node 3813 1 (.node 3805 2 (.node 3747 1 (.node 3745 1 (.node 3744 1 (.node 3743 1 .leaf .leaf) .leaf) (.node 3746 1 .leaf .leaf)) (.node 3803 2 (.node 3748 1 .leaf .leaf) (.node 3804 2 .leaf .leaf))) (.node 3809 1 (.node 3807 1 (.node 3806 2 .leaf .leaf) (.node 3808 1 .leaf .leaf)) (.node 3811 1 (.node 3810 1 .leaf .leaf) (.node 3812 1 .leaf .leaf)))) (.node 3876 1 (.node 3872 1 (.node 3870 2 (.node 3869 2 (.node 3868 2 .leaf .leaf) .leaf) (.node 3871 2 .leaf .leaf)) (.node 3874 1 (.node 3873 1 .leaf .leaf) (.node 3875 1 .leaf .leaf))) (.node 3934 5 (.node 3878 1 (.node 3877 1 .leaf .leaf) (.node 3933 2 .leaf .leaf)) (.node 3936 11 (.node 3935 41 .leaf .leaf) (.node 3937 7 .leaf .leaf))))) (.node 3956 13 (.node 3947 45 (.node 3943 15 (.node 3941 7 (.node 3940 9 (.node 3939 3 .leaf .leaf) .leaf) (.node 3942 24 .leaf .leaf)) (.node 3945 42 (.node 3944 13 .leaf .leaf) (.node 3946 18 .leaf .leaf))) (.node 3951 17 (.node 3949 43 (.node 3948 33 .leaf .leaf) (.node 3950 31 .leaf .leaf)) (.node 3953 34 (.node 3952 46 .leaf .leaf) (.node 3954 15 .leaf .leaf)))) (.node 4002 9 (.node 3998 11 (.node 3962 28 (.node 3960 52 (.node 3958 13 .leaf .leaf) .leaf) (.node 3964 14 .leaf .leaf)) (.node 4000 46 (.node 3999 5 .leaf .leaf) (.node 4001 16 .leaf .leaf))) (.node 4006 19 (.node 4004 47 (.node 4003 10 .leaf .leaf) (.node 4005 26 .leaf .leaf)) (.node 4008 15 (.node 4007 12 .leaf .leaf) (.node 4009 25 .leaf .leaf))))))) (.node 4659 8 (.node 4592 24 (.node 4065 10 (.node 4019 56 (.node 4015 31 (.node 4013 1 (.node 4012 1 (.node 4011 18 .leaf .leaf) .leaf) (.node 4014 19 .leaf .leaf)) (.node 4017 1 (.node 4016 1 .leaf .leaf) (.node 4018 7 .leaf .leaf))) (.node 4027 8 (.node 4023 42 (.node 4021 1 .leaf .leaf) (.node 4025 1 .leaf .leaf)) (.node 4063 45 (.node 4029 1 .leaf .leaf) (.node 4064 49 .leaf .leaf)))) (.node 4584 39 (.node 4130 7 (.node 4128 9 (.node 4067 17 (.node 4066 33 .leaf .leaf) .leaf) (.node 4129 20 .leaf .leaf)) (.node 4258 4 (.node 4193 14 .leaf .leaf) (.node 4583 5 .leaf .leaf))) (.node 4588 15 (.node 4586 11 (.node 4585 41 .leaf .leaf) (.node 4587 31 .leaf .leaf)) (.node 4590 28 (.node 4589 3 .leaf .leaf) (.node 4591 43 .leaf .leaf))))) (.node 4609 11 (.node 4601 17 (.node 4597 45 (.node 4595 18 (.node 4594 13 (.node 4593 15 .leaf .leaf) .leaf) (.node 4596 18 .leaf .leaf)) (.node 4599 43 (.node 4598 14 .leaf .leaf) (.node 4600 48 .leaf .leaf))) (.node 4605 5 (.node 4603 51 (.node 4602 46 .leaf .leaf) (.node 4604 8 .leaf .leaf)) (.node 4607 8 (.node 4606 30 .leaf .leaf) (.node 4608 13 .leaf .leaf)))) (.node 4651 6 (.node 4614 50 (.node 4612 10 (.node 4611 21 (.node 4610 52 .leaf .leaf) .leaf) (.node 4613 14 .leaf .leaf)) (.node 4649 8 (.node 4648 6 .leaf .leaf) (.node 4650 10 .leaf .leaf))) (.node 4655 9 (.node 4653 44 (.node 4652 12 .leaf .leaf) (.node 4654 11 .leaf .leaf)) (.node 4657 17 (.node 4656 4 .leaf .leaf) (.node 4658 15 .leaf .leaf)))))) (.node 4726 16 (.node 4676 9 (.node 4668 15 (.node 4664 19 (.node 4662 45 (.node 4661 6 (.node 4660 25 .leaf .leaf) .leaf) (.node 4663 4 .leaf .leaf)) (.node 4666 7 (.node 4665 48 .leaf .leaf) (.node 4667 10 .leaf .leaf))) (.node 4672 18 (.node 4670 5 (.node 4669 10 .leaf .leaf) (.node 4671 13 .leaf .leaf)) (.node 4674 8 (.node 4673 47 .leaf .leaf) (.node 4675 16 .leaf .leaf)))) (.node 4718 44 (.node 4714 13 (.node 4679 4 (.node 4678 9 (.node 4677 9 .leaf .leaf) .leaf) (.node 4713 9 .leaf .leaf)) (.node 4716 6 (.node 4715 46 .leaf .leaf) (.node 4717 17 .leaf .leaf))) (.node 4722 17 (.node 4720 6 (.node 4719 47 .leaf .leaf) (.node 4721 48 .leaf .leaf)) (.node 4724 8 (.node 4723 12 .leaf .leaf) (.node 4725 42 .leaf .leaf))))) (.node 4781 52 (.node 4736 10 (.node 4731 17 (.node 4729 43 (.node 4728 50 (.node 4727 21 .leaf .leaf) .leaf) (.node 4730 48 .leaf .leaf)) (.node 4733 27 (.node 4732 10 .leaf .leaf) (.node 4734 10 .leaf .leaf))) (.node 4744 21 (.node 4740 16 (.node 4738 13 .leaf .leaf) (.node 4742 26 .leaf .leaf)) (.node 4779 20 (.node 4778 33 .leaf .leaf) (.node 4780 7 .leaf .leaf)))) (.node 4844 8 (.node 4786 24 (.node 4784 23 (.node 4783 9 (.node 4782 53 .leaf .leaf) .leaf) (.node 4785 14 .leaf .leaf)) (.node 4788 12 (.node 4787 6 .leaf .leaf) (.node 4843 14 .leaf .leaf))) (.node 4848 56 (.node 4846 6 (.node 4845 7 .leaf .leaf) (.node 4847 17 .leaf .leaf)) (.node 4850 16 (.node 4849 12 .leaf .leaf) (.node 4851 14 .leaf .leaf)))))))) (.node 5898 14 (.node 5244 15 (.node 5048 1 (.node 4977 1 (.node 4915 1 (.node 4911 23 (.node 4909 18 (.node 4908 19 (.node 4853 22 .leaf .leaf) .leaf) (.node 4910 11 .leaf .leaf)) (.node 4913 56 (.node 4912 17 .leaf .leaf) (.node 4914 7 .leaf .leaf))) (.node 4973 55 (.node 4917 1 (.node 4916 4 .leaf .leaf) (.node 4918 2 .leaf .leaf)) (.node 4975 6 (.node 4974 7 .leaf .leaf) (.node 4976 3 .leaf .leaf)))) (.node 5040 2 (.node 4982 1 (.node 4980 1 (.node 4979 1 (.node 4978 1 .leaf .leaf) .leaf) (.node 4981 1 .leaf .leaf)) (.node 5038 19 (.node 4983 1 .leaf .leaf) (.node 5039 12 .leaf .leaf))) (.node 5044 1 (.node 5042 1 (.node 5041 3 .leaf .leaf) (.node 5043 1 .leaf .leaf)) (.node 5046 1 (.node 5045 1 .leaf .leaf) (.node 5047 1 .leaf .leaf))))) (.node 5173 1 (.node 5111 1 (.node 5107 1 (.node 5105 2 (.node 5104 2 (.node 5103 19 .leaf .leaf) .leaf) (.node 5106 2 .leaf .leaf)) (.node 5109 1 (.node 5108 1 .leaf .leaf) (.node 5110 1 .leaf .leaf))) (.node 5169 2 (.node 5113 1 (.node 5112 1 .leaf .leaf) (.node 5168 3 .leaf .leaf)) (.node 5171 2 (.node 5170 2 .leaf .leaf) (.node 5172 1 .leaf .leaf)))) (.node 5236 8 (.node 5178 1 (.node 5176 1 (.node 5175 1 (.node 5174 1 .leaf .leaf) .leaf) (.node 5177 1 .leaf .leaf)) (.node 5234 22 (.node 5233 10 .leaf .leaf) (.node 5235 17 .leaf .leaf))) (.node 5240 45 (.node 5238 20 (.node 5237 12 .leaf .leaf) (.node 5239 11 .leaf .leaf)) (.node 5242 14 (.node 5241 24 .leaf .leaf) (.node 5243 51 .leaf .leaf)))))) (.node 5316 1 (.node 5299 15 (.node 5253 1 (.node 5249 1 (.node 5247 2 (.node 5246 18 (.node 5245 2 .leaf .leaf) .leaf) (.node 5248 1 .leaf .leaf)) (.node 5251 53 (.node 5250 2 .leaf .leaf) (.node 5252 1 .leaf .leaf))) (.node 5260 1 (.node 5256 1 (.node 5254 14 .leaf .leaf) (.node 5258 2 .leaf .leaf)) (.node 5264 1 (.node 5262 2 .leaf .leaf) (.node 5298 30 .leaf .leaf)))) (.node 5308 4 (.node 5304 5 (.node 5302 48 (.node 5301 7 (.node 5300 22 .leaf .leaf) .leaf) (.node 5303 2 .leaf .leaf)) (.node 5306 2 (.node 5305 1 .leaf .leaf) (.node 5307 1 .leaf .leaf))) (.node 5312 1 (.node 5310 2 (.node 5309 1 .leaf .leaf) (.node 5311 1 .leaf .leaf)) (.node 5314 2 (.node 5313 1 .leaf .leaf) (.node 5315 1 .leaf .leaf))))) (.node 5493 14 (.node 5363 45 (.node 5323 1 (.node 5319 1 (.node 5318 2 (.node 5317 1 .leaf .leaf) .leaf) (.node 5321 1 .leaf .leaf)) (.node 5327 1 (.node 5325 1 .leaf .leaf) (.node 5329 1 .leaf .leaf))) (.node 5367 53 (.node 5365 29 (.node 5364 32 .leaf .leaf) (.node 5366 2 .leaf .leaf)) (.node 5429 18 (.node 5428 50 .leaf .leaf) (.node 5430 1 .leaf .leaf)))) (.node 5890 28 (.node 5886 18 (.node 5884 39 (.node 5883 5 (.node 5558 1 .leaf .leaf) .leaf) (.node 5885 24 .leaf .leaf)) (.node 5888 15 (.node 5887 31 .leaf .leaf) (.node 5889 13 .leaf .leaf))) (.node 5894 49 (.node 5892 22 (.node 5891 43 .leaf .leaf) (.node 5893 34 .leaf .leaf)) (.node 5896 12 (.node 5895 18 .leaf .leaf) (.node 5897 11 .leaf .leaf))))))) (.node 6145 7 (.node 5965 12 (.node 5948 11 (.node 5907 8 (.node 5903 51 (.node 5901 53 (.node 5900 48 (.node 5899 43 .leaf .leaf) .leaf) (.node 5902 41 .leaf .leaf)) (.node 5905 61 (.node 5904 6 .leaf .leaf) (.node 5906 30 .leaf .leaf))) (.node 5911 21 (.node 5909 8 (.node 5908 59 .leaf .leaf) (.node 5910 35 .leaf .leaf)) (.node 5913 50 (.node 5912 6 .leaf .leaf) (.node 5914 50 .leaf .leaf)))) (.node 5957 41 (.node 5953 20 (.node 5951 52 (.node 5950 46 (.node 5949 13 .leaf .leaf) .leaf) (.node 5952 9 .leaf .leaf)) (.node 5955 21 (.node 5954 23 .leaf .leaf) (.node 5956 12 .leaf .leaf))) (.node 5961 52 (.node 5959 25 (.node 5958 15 .leaf .leaf) (.node 5960 15 .leaf .leaf)) (.node 5963 33 (.node 5962 8 .leaf .leaf) (.node 5964 19 .leaf .leaf))))) (.node 6020 6 (.node 5979 31 (.node 5971 25 (.node 5968 11 (.node 5967 22 (.node 5966 53 .leaf .leaf) .leaf) (.node 5969 10 .leaf .leaf)) (.node 5975 17 (.node 5973 47 .leaf .leaf) (.node 5977 18 .leaf .leaf))) (.node 6016 6 (.node 6014 13 (.node 6013 9 .leaf .leaf) (.node 6015 46 .leaf .leaf)) (.node 6018 44 (.node 6017 17 .leaf .leaf) (.node 6019 47 .leaf .leaf)))) (.node 6083 9 (.node 6079 20 (.node 6023 12 (.node 6022 17 (.node 6021 48 .leaf .leaf) .leaf) (.node 6078 33 .leaf .leaf)) (.node 6081 52 (.node 6080 7 .leaf .leaf) (.node 6082 53 .leaf .leaf))) (.node 6087 6 (.node 6085 14 (.node 6084 23 .leaf .leaf) (.node 6086 24 .leaf .leaf)) (.node 6143 14 (.node 6088 2 .leaf .leaf) (.node 6144 8 .leaf .leaf)))))) (.node 6341 2 (.node 6216 1 (.node 6208 19 (.node 6150 1 (.node 6148 56 (.node 6147 17 (.node 6146 6 .leaf .leaf) .leaf) (.node 6149 12 .leaf .leaf)) (.node 6152 1 (.node 6151 2 .leaf .leaf) (.node 6153 2 .leaf .leaf))) (.node 6212 1 (.node 6210 2 (.node 6209 18 .leaf .leaf) (.node 6211 23 .leaf .leaf)) (.node 6214 1 (.node 6213 1 .leaf .leaf) (.node 6215 1 .leaf .leaf)))) (.node 6279 1 (.node 6275 2 (.node 6273 55 (.node 6218 1 (.node 6217 1 .leaf .leaf) .leaf) (.node 6274 2 .leaf .leaf)) (.node 6277 1 (.node 6276 2 .leaf .leaf) (.node 6278 1 .leaf .leaf))) (.node 6283 1 (.node 6281 1 (.node 6280 1 .leaf .leaf) (.node 6282 1 .leaf .leaf)) (.node 6339 2 (.node 6338 19 .leaf .leaf) (.node 6340 2 .leaf .leaf))))) (.node 6412 1 (.node 6404 2 (.node 6346 1 (.node 6344 1 (.node 6343 1 (.node 6342 1 .leaf .leaf) .leaf) (.node 6345 1 .leaf .leaf)) (.node 6348 1 (.node 6347 1 .leaf .leaf) (.node 6403 19 .leaf .leaf))) (.node 6408 1 (.node 6406 2 (.node 6405 2 .leaf .leaf) (.node 6407 1 .leaf .leaf)) (.node 6410 1 (.node 6409 1 .leaf .leaf) (.node 6411 1 .leaf .leaf)))) (.node 6474 1 (.node 6470 2 (.node 6468 3 (.node 6413 1 .leaf .leaf) (.node 6469 2 .leaf .leaf)) (.node 6472 1 (.node 6471 2 .leaf .leaf) (.node 6473 1 .leaf .leaf))) (.node 6478 1 (.node 6476 1 (.node 6475 1 .leaf .leaf) (.node 6477 1 .leaf .leaf)) (.node 6534 15 (.node 6533 39 .leaf .leaf) (.node 6535 24 .leaf .leaf)))))))))
private def wnaf7Tree_L_L_L : RankBst := (.node 3366 1 wnaf7Tree_L_L_L_L wnaf7Tree_L_L_L_R)
private def wnaf7Tree_L_L_R_L : RankBst := (.node 7598 1 (.node 7328 14 (.node 7193 39 (.node 6608 15 (.node 6553 4 (.node 6545 7 (.node 6541 24 (.node 6539 13 (.node 6538 8 (.node 6537 48 .leaf .leaf) .leaf) (.node 6540 10 .leaf .leaf)) (.node 6543 34 (.node 6542 22 .leaf .leaf) (.node 6544 5 .leaf .leaf))) (.node 6549 19 (.node 6547 11 (.node 6546 7 .leaf .leaf) (.node 6548 5 .leaf .leaf)) (.node 6551 53 (.node 6550 5 .leaf .leaf) (.node 6552 4 .leaf .leaf)))) (.node 6600 46 (.node 6562 4 (.node 6558 59 (.node 6556 4 (.node 6554 4 .leaf .leaf) .leaf) (.node 6560 3 .leaf .leaf)) (.node 6598 11 (.node 6564 3 .leaf .leaf) (.node 6599 13 .leaf .leaf))) (.node 6604 23 (.node 6602 9 (.node 6601 52 .leaf .leaf) (.node 6603 20 .leaf .leaf)) (.node 6606 12 (.node 6605 21 .leaf .leaf) (.node 6607 41 .leaf .leaf))))) (.node 6663 28 (.node 6617 22 (.node 6613 33 (.node 6611 52 (.node 6610 15 (.node 6609 25 .leaf .leaf) .leaf) (.node 6612 3 .leaf .leaf)) (.node 6615 12 (.node 6614 3 .leaf .leaf) (.node 6616 3 .leaf .leaf))) (.node 6623 3 (.node 6619 10 (.node 6618 2 .leaf .leaf) (.node 6621 2 .leaf .leaf)) (.node 6627 2 (.node 6625 2 .leaf .leaf) (.node 6629 1 .leaf .leaf)))) (.node 6858 55 (.node 6728 14 (.node 6666 16 (.node 6665 10 (.node 6664 30 .leaf .leaf) .leaf) (.node 6667 53 .leaf .leaf)) (.node 6730 46 (.node 6729 20 .leaf .leaf) (.node 6793 50 .leaf .leaf))) (.node 7189 6 (.node 7186 1 (.node 7185 5 .leaf .leaf) (.node 7187 2 .leaf .leaf)) (.node 7191 7 (.node 7190 4 .leaf .leaf) (.node 7192 5 .leaf .leaf)))))) (.node 7261 35 (.node 7211 1 (.node 7202 5 (.node 7198 4 (.node 7196 1 (.node 7195 6 (.node 7194 3 .leaf .leaf) .leaf) (.node 7197 9 .leaf .leaf)) (.node 7200 2 (.node 7199 7 .leaf .leaf) (.node 7201 41 .leaf .leaf))) (.node 7207 42 (.node 7205 8 (.node 7203 5 .leaf .leaf) (.node 7206 3 .leaf .leaf)) (.node 7209 11 (.node 7208 6 .leaf .leaf) (.node 7210 40 .leaf .leaf)))) (.node 7253 8 (.node 7249 3 (.node 7214 38 (.node 7213 33 (.node 7212 4 .leaf .leaf) .leaf) (.node 7248 1 .leaf .leaf)) (.node 7251 40 (.node 7250 5 .leaf .leaf) (.node 7252 2 .leaf .leaf))) (.node 7257 2 (.node 7255 9 (.node 7254 6 .leaf .leaf) (.node 7256 7 .leaf .leaf)) (.node 7259 32 (.node 7258 39 .leaf .leaf) (.node 7260 6 .leaf .leaf))))) (.node 7278 33 (.node 7270 8 (.node 7266 41 (.node 7264 7 (.node 7263 14 (.node 7262 9 .leaf .leaf) .leaf) (.node 7265 12 .leaf .leaf)) (.node 7268 5 (.node 7267 29 .leaf .leaf) (.node 7269 44 .leaf .leaf))) (.node 7274 11 (.node 7272 42 (.node 7271 13 .leaf .leaf) (.node 7273 11 .leaf .leaf)) (.node 7276 1 (.node 7275 16 .leaf .leaf) (.node 7277 45 .leaf .leaf)))) (.node 7320 9 (.node 7316 40 (.node 7314 3 (.node 7313 4 (.node 7279 21 .leaf .leaf) .leaf) (.node 7315 10 .leaf .leaf)) (.node 7318 8 (.node 7317 36 .leaf .leaf) (.node 7319 30 .leaf .leaf))) (.node 7324 32 (.node 7322 2 (.node 7321 12 .leaf .leaf) (.node 7323 22 .leaf .leaf)) (.node 7326 35 (.node 7325 42 .leaf .leaf) (.node 7327 45 .leaf .leaf))))))) (.node 7462 46 (.node 7395 29 (.node 7378 4 (.node 7337 42 (.node 7333 51 (.node 7331 17 (.node 7330 12 (.node 7329 26 .leaf .leaf) .leaf) (.node 7332 29 .leaf .leaf)) (.node 7335 15 (.node 7334 44 .leaf .leaf) (.node 7336 13 .leaf .leaf))) (.node 7341 11 (.node 7339 8 (.node 7338 11 .leaf .leaf) (.node 7340 16 .leaf .leaf)) (.node 7343 50 (.node 7342 45 .leaf .leaf) (.node 7344 21 .leaf .leaf)))) (.node 7387 12 (.node 7383 27 (.node 7381 23 (.node 7380 10 (.node 7379 37 .leaf .leaf) .leaf) (.node 7382 36 .leaf .leaf)) (.node 7385 16 (.node 7384 30 .leaf .leaf) (.node 7386 12 .leaf .leaf))) (.node 7391 11 (.node 7389 13 (.node 7388 22 .leaf .leaf) (.node 7390 42 .leaf .leaf)) (.node 7393 33 (.node 7392 45 .leaf .leaf) (.node 7394 26 .leaf .leaf))))) (.node 7445 17 (.node 7404 8 (.node 7400 15 (.node 7398 51 (.node 7397 46 (.node 7396 17 .leaf .leaf) .leaf) (.node 7399 10 .leaf .leaf)) (.node 7402 42 (.node 7401 49 .leaf .leaf) (.node 7403 47 .leaf .leaf))) (.node 7408 50 (.node 7406 11 (.node 7405 52 .leaf .leaf) (.node 7407 9 .leaf .leaf)) (.node 7443 38 (.node 7409 19 .leaf .leaf) (.node 7444 37 .leaf .leaf)))) (.node 7454 13 (.node 7450 16 (.node 7448 27 (.node 7447 12 (.node 7446 23 .leaf .leaf) .leaf) (.node 7449 47 .leaf .leaf)) (.node 7452 12 (.node 7451 48 .leaf .leaf) (.node 7453 20 .leaf .leaf))) (.node 7458 33 (.node 7456 11 (.node 7455 23 .leaf .leaf) (.node 7457 40 .leaf .leaf)) (.node 7460 29 (.node 7459 8 .leaf .leaf) (.node 7461 6 .leaf .leaf)))))) (.node 7529 2 (.node 7512 12 (.node 7471 57 (.node 7467 18 (.node 7465 9 (.node 7464 10 (.node 7463 34 .leaf .leaf) .leaf) (.node 7466 49 .leaf .leaf)) (.node 7469 3 (.node 7468 3 .leaf .leaf) (.node 7470 52 .leaf .leaf))) (.node 7508 38 (.node 7473 3 (.node 7472 3 .leaf .leaf) (.node 7474 19 .leaf .leaf)) (.node 7510 17 (.node 7509 13 .leaf .leaf) (.node 7511 21 .leaf .leaf)))) (.node 7521 4 (.node 7517 58 (.node 7515 10 (.node 7514 47 (.node 7513 9 .leaf .leaf) .leaf) (.node 7516 4 .leaf .leaf)) (.node 7519 4 (.node 7518 20 .leaf .leaf) (.node 7520 4 .leaf .leaf))) (.node 7525 3 (.node 7523 14 (.node 7522 3 .leaf .leaf) (.node 7524 4 .leaf .leaf)) (.node 7527 3 (.node 7526 6 .leaf .leaf) (.node 7528 2 .leaf .leaf))))) (.node 7579 4 (.node 7538 1 (.node 7534 2 (.node 7532 2 (.node 7531 2 (.node 7530 4 .leaf .leaf) .leaf) (.node 7533 3 .leaf .leaf)) (.node 7536 57 (.node 7535 2 .leaf .leaf) (.node 7537 3 .leaf .leaf))) (.node 7575 11 (.node 7573 14 (.node 7539 1 .leaf .leaf) (.node 7574 13 .leaf .leaf)) (.node 7577 5 (.node 7576 21 .leaf .leaf) (.node 7578 5 .leaf .leaf)))) (.node 7588 2 (.node 7584 4 (.node 7582 58 (.node 7581 4 (.node 7580 5 .leaf .leaf) .leaf) (.node 7583 2 .leaf .leaf)) (.node 7586 2 (.node 7585 3 .leaf .leaf) (.node 7587 1 .leaf .leaf))) (.node 7592 3 (.node 7590 1 (.node 7589 2 .leaf .leaf) (.node 7591 1 .leaf .leaf)) (.node 7594 1 (.node 7593 2 .leaf .leaf) (.node 7596 2 .leaf .leaf)))))))) (.node 8294 1 (.node 7902 9 (.node 7776 1 (.node 7705 2 (.node 7643 3 (.node 7639 6 (.node 7604 1 (.node 7602 1 (.node 7600 2 .leaf .leaf) .leaf) (.node 7638 14 .leaf .leaf)) (.node 7641 3 (.node 7640 6 .leaf .leaf) (.node 7642 3 .leaf .leaf))) (.node 7647 1 (.node 7645 1 (.node 7644 4 .leaf .leaf) (.node 7646 2 .leaf .leaf)) (.node 7703 7 (.node 7648 2 .leaf .leaf) (.node 7704 4 .leaf .leaf)))) (.node 7768 5 (.node 7710 1 (.node 7708 1 (.node 7707 1 (.node 7706 3 .leaf .leaf) .leaf) (.node 7709 1 .leaf .leaf)) (.node 7712 1 (.node 7711 1 .leaf .leaf) (.node 7713 1 .leaf .leaf))) (.node 7772 1 (.node 7770 2 (.node 7769 2 .leaf .leaf) (.node 7771 2 .leaf .leaf)) (.node 7774 1 (.node 7773 1 .leaf .leaf) (.node 7775 1 .leaf .leaf))))) (.node 7847 1 (.node 7839 47 (.node 7835 41 (.node 7833 8 (.node 7778 1 (.node 7777 1 .leaf .leaf) .leaf) (.node 7834 44 .leaf .leaf)) (.node 7837 7 (.node 7836 16 .leaf .leaf) (.node 7838 10 .leaf .leaf))) (.node 7843 15 (.node 7841 19 (.node 7840 28 .leaf .leaf) (.node 7842 41 .leaf .leaf)) (.node 7845 42 (.node 7844 49 .leaf .leaf) (.node 7846 52 .leaf .leaf)))) (.node 7858 13 (.node 7852 1 (.node 7850 31 (.node 7849 9 (.node 7848 1 .leaf .leaf) .leaf) (.node 7851 1 .leaf .leaf)) (.node 7854 39 (.node 7853 34 .leaf .leaf) (.node 7856 1 .leaf .leaf))) (.node 7898 35 (.node 7862 18 (.node 7860 1 .leaf .leaf) (.node 7864 1 .leaf .leaf)) (.node 7900 46 (.node 7899 13 .leaf .leaf) (.node 7901 6 .leaf .leaf)))))) (.node 8098 1 (.node 7973 4 (.node 7965 27 (.node 7907 1 (.node 7905 1 (.node 7904 23 (.node 7903 20 .leaf .leaf) .leaf) (.node 7906 8 .leaf .leaf)) (.node 7963 45 (.node 7908 12 .leaf .leaf) (.node 7964 13 .leaf .leaf))) (.node 7969 7 (.node 7967 17 (.node 7966 16 .leaf .leaf) (.node 7968 20 .leaf .leaf)) (.node 7971 43 (.node 7970 1 .leaf .leaf) (.node 7972 1 .leaf .leaf)))) (.node 8036 1 (.node 8032 1 (.node 8030 1 (.node 8029 9 (.node 8028 50 .leaf .leaf) .leaf) (.node 8031 1 .leaf .leaf)) (.node 8034 1 (.node 8033 1 .leaf .leaf) (.node 8035 1 .leaf .leaf))) (.node 8094 1 (.node 8038 1 (.node 8037 1 .leaf .leaf) (.node 8093 11 .leaf .leaf)) (.node 8096 1 (.node 8095 1 .leaf .leaf) (.node 8097 1 .leaf .leaf))))) (.node 8223 1 (.node 8161 1 (.node 8103 1 (.node 8101 1 (.node 8100 1 (.node 8099 1 .leaf .leaf) .leaf) (.node 8102 1 .leaf .leaf)) (.node 8159 1 (.node 8158 1 .leaf .leaf) (.node 8160 1 .leaf .leaf))) (.node 8165 1 (.node 8163 1 (.node 8162 1 .leaf .leaf) (.node 8164 1 .leaf .leaf)) (.node 8167 1 (.node 8166 1 .leaf .leaf) (.node 8168 1 .leaf .leaf)))) (.node 8232 1 (.node 8228 1 (.node 8226 1 (.node 8225 1 (.node 8224 1 .leaf .leaf) .leaf) (.node 8227 1 .leaf .leaf)) (.node 8230 1 (.node 8229 1 .leaf .leaf) (.node 8231 1 .leaf .leaf))) (.node 8290 1 (.node 8288 1 (.node 8233 1 .leaf .leaf) (.node 8289 1 .leaf .leaf)) (.node 8292 1 (.node 8291 1 .leaf .leaf) (.node 8293 1 .leaf .leaf))))))) (.node 8557 17 (.node 8490 9 (.node 8419 1 (.node 8357 1 (.node 8353 1 (.node 8297 1 (.node 8296 1 (.node 8295 1 .leaf .leaf) .leaf) (.node 8298 1 .leaf .leaf)) (.node 8355 1 (.node 8354 1 .leaf .leaf) (.node 8356 1 .leaf .leaf))) (.node 8361 1 (.node 8359 1 (.node 8358 1 .leaf .leaf) (.node 8360 1 .leaf .leaf)) (.node 8363 1 (.node 8362 1 .leaf .leaf) (.node 8418 1 .leaf .leaf)))) (.node 8428 1 (.node 8424 1 (.node 8422 1 (.node 8421 1 (.node 8420 1 .leaf .leaf) .leaf) (.node 8423 1 .leaf .leaf)) (.node 8426 1 (.node 8425 1 .leaf .leaf) (.node 8427 1 .leaf .leaf))) (.node 8486 6 (.node 8484 44 (.node 8483 8 .leaf .leaf) (.node 8485 17 .leaf .leaf)) (.node 8488 10 (.node 8487 48 .leaf .leaf) (.node 8489 47 .leaf .leaf))))) (.node 8507 18 (.node 8499 9 (.node 8495 54 (.node 8493 32 (.node 8492 22 (.node 8491 19 .leaf .leaf) .leaf) (.node 8494 13 .leaf .leaf)) (.node 8497 57 (.node 8496 16 .leaf .leaf) (.node 8498 33 .leaf .leaf))) (.node 8503 10 (.node 8501 36 (.node 8500 13 .leaf .leaf) (.node 8502 10 .leaf .leaf)) (.node 8505 25 (.node 8504 56 .leaf .leaf) (.node 8506 13 .leaf .leaf)))) (.node 8549 8 (.node 8512 28 (.node 8510 6 (.node 8509 23 (.node 8508 13 .leaf .leaf) .leaf) (.node 8511 21 .leaf .leaf)) (.node 8514 1 (.node 8513 8 .leaf .leaf) (.node 8548 6 .leaf .leaf))) (.node 8553 44 (.node 8551 16 (.node 8550 10 .leaf .leaf) (.node 8552 19 .leaf .leaf)) (.node 8555 6 (.node 8554 47 .leaf .leaf) (.node 8556 14 .leaf .leaf)))))) (.node 8683 1 (.node 8579 1 (.node 8566 1 (.node 8562 1 (.node 8560 23 (.node 8559 49 (.node 8558 15 .leaf .leaf) .leaf) (.node 8561 6 .leaf .leaf)) (.node 8564 19 (.node 8563 1 .leaf .leaf) (.node 8565 48 .leaf .leaf))) (.node 8571 1 (.node 8568 15 (.node 8567 1 .leaf .leaf) (.node 8569 10 .leaf .leaf)) (.node 8575 1 (.node 8573 47 .leaf .leaf) (.node 8577 9 .leaf .leaf)))) (.node 8621 48 (.node 8617 7 (.node 8615 10 (.node 8614 13 (.node 8613 9 .leaf .leaf) .leaf) (.node 8616 16 .leaf .leaf)) (.node 8619 11 (.node 8618 20 .leaf .leaf) (.node 8620 1 .leaf .leaf))) (.node 8679 3 (.node 8623 5 (.node 8622 1 .leaf .leaf) (.node 8678 4 .leaf .leaf)) (.node 8681 40 (.node 8680 10 .leaf .leaf) (.node 8682 1 .leaf .leaf))))) (.node 8808 38 (.node 8746 23 (.node 8688 1 (.node 8686 1 (.node 8685 1 (.node 8684 1 .leaf .leaf) .leaf) (.node 8687 1 .leaf .leaf)) (.node 8744 37 (.node 8743 4 .leaf .leaf) (.node 8745 10 .leaf .leaf))) (.node 8750 1 (.node 8748 1 (.node 8747 1 .leaf .leaf) (.node 8749 1 .leaf .leaf)) (.node 8752 1 (.node 8751 1 .leaf .leaf) (.node 8753 1 .leaf .leaf)))) (.node 8817 1 (.node 8813 1 (.node 8811 23 (.node 8810 17 (.node 8809 37 .leaf .leaf) .leaf) (.node 8812 1 .leaf .leaf)) (.node 8815 1 (.node 8814 1 .leaf .leaf) (.node 8816 1 .leaf .leaf))) (.node 8875 17 (.node 8873 38 (.node 8818 1 .leaf .leaf) (.node 8874 13 .leaf .leaf)) (.node 8877 1 (.node 8876 21 .leaf .leaf) (.node 8878 1 .leaf .leaf)))))))))
private def wnaf7Tree_L_L_R_R : RankBst := (.node 10049 1 (.node 9593 1 (.node 9201 11 (.node 9075 1 (.node 9004 6 (.node 8942 1 (.node 8938 14 (.node 8882 1 (.node 8881 1 (.node 8880 1 .leaf .leaf) .leaf) (.node 8883 1 .leaf .leaf)) (.node 8940 11 (.node 8939 13 .leaf .leaf) (.node 8941 21 .leaf .leaf))) (.node 8946 1 (.node 8944 1 (.node 8943 1 .leaf .leaf) (.node 8945 1 .leaf .leaf)) (.node 8948 1 (.node 8947 1 .leaf .leaf) (.node 9003 14 .leaf .leaf)))) (.node 9013 1 (.node 9009 1 (.node 9007 1 (.node 9006 3 (.node 9005 6 .leaf .leaf) .leaf) (.node 9008 1 .leaf .leaf)) (.node 9011 1 (.node 9010 1 .leaf .leaf) (.node 9012 1 .leaf .leaf))) (.node 9071 3 (.node 9069 4 (.node 9068 7 .leaf .leaf) (.node 9070 2 .leaf .leaf)) (.node 9073 1 (.node 9072 1 .leaf .leaf) (.node 9074 1 .leaf .leaf))))) (.node 9146 52 (.node 9138 39 (.node 9134 44 (.node 9078 1 (.node 9077 1 (.node 9076 1 .leaf .leaf) .leaf) (.node 9133 32 .leaf .leaf)) (.node 9136 52 (.node 9135 22 .leaf .leaf) (.node 9137 31 .leaf .leaf))) (.node 9142 7 (.node 9140 28 (.node 9139 23 .leaf .leaf) (.node 9141 6 .leaf .leaf)) (.node 9144 49 (.node 9143 51 .leaf .leaf) (.node 9145 15 .leaf .leaf)))) (.node 9156 2 (.node 9151 3 (.node 9149 3 (.node 9148 9 (.node 9147 3 .leaf .leaf) .leaf) (.node 9150 31 .leaf .leaf)) (.node 9153 2 (.node 9152 2 .leaf .leaf) (.node 9154 4 .leaf .leaf))) (.node 9164 1 (.node 9160 3 (.node 9158 59 .leaf .leaf) (.node 9162 2 .leaf .leaf)) (.node 9199 49 (.node 9198 16 .leaf .leaf) (.node 9200 22 .leaf .leaf)))))) (.node 9397 1 (.node 9272 1 (.node 9264 13 (.node 9206 3 (.node 9204 3 (.node 9203 56 (.node 9202 17 .leaf .leaf) .leaf) (.node 9205 3 .leaf .leaf)) (.node 9208 12 (.node 9207 3 .leaf .leaf) (.node 9263 6 .leaf .leaf))) (.node 9268 3 (.node 9266 16 (.node 9265 46 .leaf .leaf) (.node 9267 17 .leaf .leaf)) (.node 9270 1 (.node 9269 2 .leaf .leaf) (.node 9271 3 .leaf .leaf)))) (.node 9335 1 (.node 9331 3 (.node 9329 54 (.node 9328 9 (.node 9273 2 .leaf .leaf) .leaf) (.node 9330 2 .leaf .leaf)) (.node 9333 1 (.node 9332 1 .leaf .leaf) (.node 9334 1 .leaf .leaf))) (.node 9393 11 (.node 9337 1 (.node 9336 1 .leaf .leaf) (.node 9338 1 .leaf .leaf)) (.node 9395 2 (.node 9394 2 .leaf .leaf) (.node 9396 2 .leaf .leaf))))) (.node 9468 1 (.node 9460 2 (.node 9402 1 (.node 9400 1 (.node 9399 1 (.node 9398 1 .leaf .leaf) .leaf) (.node 9401 1 .leaf .leaf)) (.node 9458 19 (.node 9403 1 .leaf .leaf) (.node 9459 2 .leaf .leaf))) (.node 9464 1 (.node 9462 1 (.node 9461 2 .leaf .leaf) (.node 9463 1 .leaf .leaf)) (.node 9466 1 (.node 9465 1 .leaf .leaf) (.node 9467 1 .leaf .leaf)))) (.node 9531 1 (.node 9527 1 (.node 9525 2 (.node 9524 2 (.node 9523 3 .leaf .leaf) .leaf) (.node 9526 2 .leaf .leaf)) (.node 9529 1 (.node 9528 1 .leaf .leaf) (.node 9530 1 .leaf .leaf))) (.node 9589 2 (.node 9533 1 (.node 9532 1 .leaf .leaf) (.node 9588 3 .leaf .leaf)) (.node 9591 2 (.node 9590 2 .leaf .leaf) (.node 9592 1 .leaf .leaf))))))) (.node 9856 14 (.node 9789 11 (.node 9718 3 (.node 9656 2 (.node 9598 1 (.node 9596 1 (.node 9595 1 (.node 9594 1 .leaf .leaf) .leaf) (.node 9597 1 .leaf .leaf)) (.node 9654 2 (.node 9653 3 .leaf .leaf) (.node 9655 2 .leaf .leaf))) (.node 9660 1 (.node 9658 1 (.node 9657 1 .leaf .leaf) (.node 9659 1 .leaf .leaf)) (.node 9662 1 (.node 9661 1 .leaf .leaf) (.node 9663 1 .leaf .leaf)))) (.node 9727 1 (.node 9723 1 (.node 9721 2 (.node 9720 2 (.node 9719 2 .leaf .leaf) .leaf) (.node 9722 1 .leaf .leaf)) (.node 9725 1 (.node 9724 1 .leaf .leaf) (.node 9726 1 .leaf .leaf))) (.node 9785 2 (.node 9783 3 (.node 9728 1 .leaf .leaf) (.node 9784 8 .leaf .leaf)) (.node 9787 12 (.node 9786 35 .leaf .leaf) (.node 9788 44 .leaf .leaf))))) (.node 9806 13 (.node 9798 50 (.node 9794 13 (.node 9792 41 (.node 9791 4 (.node 9790 45 .leaf .leaf) .leaf) (.node 9793 5 .leaf .leaf)) (.node 9796 16 (.node 9795 25 .leaf .leaf) (.node 9797 45 .leaf .leaf))) (.node 9802 46 (.node 9800 7 (.node 9799 43 .leaf .leaf) (.node 9801 41 .leaf .leaf)) (.node 9804 10 (.node 9803 34 .leaf .leaf) (.node 9805 5 .leaf .leaf)))) (.node 9848 40 (.node 9811 16 (.node 9809 11 (.node 9808 47 (.node 9807 18 .leaf .leaf) .leaf) (.node 9810 6 .leaf .leaf)) (.node 9813 9 (.node 9812 28 .leaf .leaf) (.node 9814 11 .leaf .leaf))) (.node 9852 19 (.node 9850 29 (.node 9849 32 .leaf .leaf) (.node 9851 16 .leaf .leaf)) (.node 9854 47 (.node 9853 44 .leaf .leaf) (.node 9855 6 .leaf .leaf)))))) (.node 9923 5 (.node 9873 23 (.node 9865 31 (.node 9861 52 (.node 9859 49 (.node 9858 51 (.node 9857 22 .leaf .leaf) .leaf) (.node 9860 23 .leaf .leaf)) (.node 9863 9 (.node 9862 21 .leaf .leaf) (.node 9864 8 .leaf .leaf))) (.node 9869 39 (.node 9867 22 (.node 9866 17 .leaf .leaf) (.node 9868 6 .leaf .leaf)) (.node 9871 13 (.node 9870 13 .leaf .leaf) (.node 9872 54 .leaf .leaf)))) (.node 9915 10 (.node 9878 26 (.node 9876 5 (.node 9875 11 (.node 9874 47 .leaf .leaf) .leaf) (.node 9877 28 .leaf .leaf)) (.node 9913 9 (.node 9879 1 .leaf .leaf) (.node 9914 13 .leaf .leaf))) (.node 9919 11 (.node 9917 7 (.node 9916 16 .leaf .leaf) (.node 9918 20 .leaf .leaf)) (.node 9921 48 (.node 9920 6 .leaf .leaf) (.node 9922 10 .leaf .leaf))))) (.node 9978 14 (.node 9932 11 (.node 9928 50 (.node 9926 16 (.node 9925 23 (.node 9924 49 .leaf .leaf) .leaf) (.node 9927 1 .leaf .leaf)) (.node 9930 1 (.node 9929 55 .leaf .leaf) (.node 9931 1 .leaf .leaf))) (.node 9938 1 (.node 9934 1 (.node 9933 34 .leaf .leaf) (.node 9936 10 .leaf .leaf)) (.node 9942 1 (.node 9940 52 .leaf .leaf) (.node 9944 1 .leaf .leaf)))) (.node 9987 1 (.node 9983 44 (.node 9981 13 (.node 9980 7 (.node 9979 18 .leaf .leaf) .leaf) (.node 9982 17 .leaf .leaf)) (.node 9985 1 (.node 9984 11 .leaf .leaf) (.node 9986 14 .leaf .leaf))) (.node 10045 15 (.node 10043 21 (.node 9988 22 .leaf .leaf) (.node 10044 54 .leaf .leaf)) (.node 10047 1 (.node 10046 13 .leaf .leaf) (.node 10048 1 .leaf .leaf)))))))) (.node 10763 1 (.node 10441 3 (.node 10245 1 (.node 10174 18 (.node 10112 1 (.node 10108 9 (.node 10052 1 (.node 10051 1 (.node 10050 1 .leaf .leaf) .leaf) (.node 10053 1 .leaf .leaf)) (.node 10110 17 (.node 10109 18 .leaf .leaf) (.node 10111 23 .leaf .leaf))) (.node 10116 1 (.node 10114 1 (.node 10113 1 .leaf .leaf) (.node 10115 1 .leaf .leaf)) (.node 10118 1 (.node 10117 1 .leaf .leaf) (.node 10173 19 .leaf .leaf)))) (.node 10183 1 (.node 10179 1 (.node 10177 1 (.node 10176 3 (.node 10175 2 .leaf .leaf) .leaf) (.node 10178 1 .leaf .leaf)) (.node 10181 1 (.node 10180 1 .leaf .leaf) (.node 10182 1 .leaf .leaf))) (.node 10241 2 (.node 10239 2 (.node 10238 8 .leaf .leaf) (.node 10240 2 .leaf .leaf)) (.node 10243 1 (.node 10242 1 .leaf .leaf) (.node 10244 1 .leaf .leaf))))) (.node 10370 2 (.node 10308 1 (.node 10304 2 (.node 10248 1 (.node 10247 1 (.node 10246 1 .leaf .leaf) .leaf) (.node 10303 13 .leaf .leaf)) (.node 10306 2 (.node 10305 2 .leaf .leaf) (.node 10307 1 .leaf .leaf))) (.node 10312 1 (.node 10310 1 (.node 10309 1 .leaf .leaf) (.node 10311 1 .leaf .leaf)) (.node 10368 3 (.node 10313 1 .leaf .leaf) (.node 10369 2 .leaf .leaf)))) (.node 10433 37 (.node 10375 1 (.node 10373 1 (.node 10372 1 (.node 10371 2 .leaf .leaf) .leaf) (.node 10374 1 .leaf .leaf)) (.node 10377 1 (.node 10376 1 .leaf .leaf) (.node 10378 1 .leaf .leaf))) (.node 10437 29 (.node 10435 12 (.node 10434 27 .leaf .leaf) (.node 10436 11 .leaf .leaf)) (.node 10439 3 (.node 10438 10 .leaf .leaf) (.node 10440 3 .leaf .leaf)))))) (.node 10567 2 (.node 10462 2 (.node 10450 2 (.node 10446 3 (.node 10444 2 (.node 10443 3 (.node 10442 3 .leaf .leaf) .leaf) (.node 10445 3 .leaf .leaf)) (.node 10448 1 (.node 10447 1 .leaf .leaf) (.node 10449 2 .leaf .leaf))) (.node 10454 56 (.node 10452 1 (.node 10451 1 .leaf .leaf) (.node 10453 2 .leaf .leaf)) (.node 10458 2 (.node 10456 1 .leaf .leaf) (.node 10460 1 .leaf .leaf)))) (.node 10505 1 (.node 10501 52 (.node 10499 13 (.node 10498 23 (.node 10464 1 .leaf .leaf) .leaf) (.node 10500 46 .leaf .leaf)) (.node 10503 2 (.node 10502 19 .leaf .leaf) (.node 10504 2 .leaf .leaf))) (.node 10563 16 (.node 10507 1 (.node 10506 3 .leaf .leaf) (.node 10508 2 .leaf .leaf)) (.node 10565 2 (.node 10564 49 .leaf .leaf) (.node 10566 5 .leaf .leaf))))) (.node 10638 1 (.node 10630 1 (.node 10572 1 (.node 10570 1 (.node 10569 2 (.node 10568 3 .leaf .leaf) .leaf) (.node 10571 2 .leaf .leaf)) (.node 10628 33 (.node 10573 2 .leaf .leaf) (.node 10629 54 .leaf .leaf))) (.node 10634 1 (.node 10632 1 (.node 10631 1 .leaf .leaf) (.node 10633 1 .leaf .leaf)) (.node 10636 1 (.node 10635 1 .leaf .leaf) (.node 10637 1 .leaf .leaf)))) (.node 10701 1 (.node 10697 1 (.node 10695 1 (.node 10694 1 (.node 10693 19 .leaf .leaf) .leaf) (.node 10696 1 .leaf .leaf)) (.node 10699 1 (.node 10698 1 .leaf .leaf) (.node 10700 1 .leaf .leaf))) (.node 10759 1 (.node 10703 1 (.node 10702 1 .leaf .leaf) (.node 10758 1 .leaf .leaf)) (.node 10761 1 (.node 10760 1 .leaf .leaf) (.node 10762 1 .leaf .leaf))))))) (.node 11101 17 (.node 10959 1 (.node 10888 1 (.node 10826 1 (.node 10768 1 (.node 10766 1 (.node 10765 1 (.node 10764 1 .leaf .leaf) .leaf) (.node 10767 1 .leaf .leaf)) (.node 10824 1 (.node 10823 1 .leaf .leaf) (.node 10825 1 .leaf .leaf))) (.node 10830 1 (.node 10828 1 (.node 10827 1 .leaf .leaf) (.node 10829 1 .leaf .leaf)) (.node 10832 1 (.node 10831 1 .leaf .leaf) (.node 10833 1 .leaf .leaf)))) (.node 10897 1 (.node 10893 1 (.node 10891 1 (.node 10890 1 (.node 10889 1 .leaf .leaf) .leaf) (.node 10892 1 .leaf .leaf)) (.node 10895 1 (.node 10894 1 .leaf .leaf) (.node 10896 1 .leaf .leaf))) (.node 10955 1 (.node 10953 1 (.node 10898 1 .leaf .leaf) (.node 10954 1 .leaf .leaf)) (.node 10957 1 (.node 10956 1 .leaf .leaf) (.node 10958 1 .leaf .leaf))))) (.node 11084 44 (.node 11022 1 (.node 11018 1 (.node 10962 1 (.node 10961 1 (.node 10960 1 .leaf .leaf) .leaf) (.node 10963 1 .leaf .leaf)) (.node 11020 1 (.node 11019 1 .leaf .leaf) (.node 11021 1 .leaf .leaf))) (.node 11026 1 (.node 11024 1 (.node 11023 1 .leaf .leaf) (.node 11025 1 .leaf .leaf)) (.node 11028 1 (.node 11027 1 .leaf .leaf) (.node 11083 42 .leaf .leaf)))) (.node 11093 15 (.node 11089 47 (.node 11087 12 (.node 11086 52 (.node 11085 46 .leaf .leaf) .leaf) (.node 11088 56 .leaf .leaf)) (.node 11091 24 (.node 11090 26 .leaf .leaf) (.node 11092 58 .leaf .leaf))) (.node 11097 45 (.node 11095 15 (.node 11094 7 .leaf .leaf) (.node 11096 16 .leaf .leaf)) (.node 11099 19 (.node 11098 9 .leaf .leaf) (.node 11100 21 .leaf .leaf)))))) (.node 11168 2 (.node 11151 35 (.node 11110 3 (.node 11106 5 (.node 11104 56 (.node 11103 51 (.node 11102 6 .leaf .leaf) .leaf) (.node 11105 5 .leaf .leaf)) (.node 11108 42 (.node 11107 13 .leaf .leaf) (.node 11109 3 .leaf .leaf))) (.node 11114 3 (.node 11112 11 (.node 11111 10 .leaf .leaf) (.node 11113 3 .leaf .leaf)) (.node 11149 49 (.node 11148 16 .leaf .leaf) (.node 11150 11 .leaf .leaf)))) (.node 11160 5 (.node 11156 60 (.node 11154 5 (.node 11153 20 (.node 11152 8 .leaf .leaf) .leaf) (.node 11155 5 .leaf .leaf)) (.node 11158 4 (.node 11157 6 .leaf .leaf) (.node 11159 4 .leaf .leaf))) (.node 11164 3 (.node 11162 3 (.node 11161 5 .leaf .leaf) (.node 11163 4 .leaf .leaf)) (.node 11166 3 (.node 11165 5 .leaf .leaf) (.node 11167 5 .leaf .leaf))))) (.node 11223 2 (.node 11215 22 (.node 11177 2 (.node 11173 3 (.node 11171 2 (.node 11169 3 .leaf .leaf) .leaf) (.node 11175 2 .leaf .leaf)) (.node 11213 14 (.node 11179 1 .leaf .leaf) (.node 11214 10 .leaf .leaf))) (.node 11219 23 (.node 11217 53 (.node 11216 16 .leaf .leaf) (.node 11218 4 .leaf .leaf)) (.node 11221 4 (.node 11220 4 .leaf .leaf) (.node 11222 16 .leaf .leaf)))) (.node 11285 1 (.node 11281 3 (.node 11279 54 (.node 11278 31 .leaf .leaf) (.node 11280 27 .leaf .leaf)) (.node 11283 3 (.node 11282 3 .leaf .leaf) (.node 11284 3 .leaf .leaf))) (.node 11343 21 (.node 11287 1 (.node 11286 2 .leaf .leaf) (.node 11288 2 .leaf .leaf)) (.node 11345 2 (.node 11344 4 .leaf .leaf) (.node 11346 3 .leaf .leaf)))))))))
private def wnaf7Tree_L_L_R : RankBst := (.node 8879 1 wnaf7Tree_L_L_R_L wnaf7Tree_L_L_R_R)
private def wnaf7Tree_L_L : RankBst := (.node 6536 18 wnaf7Tree_L_L_L wnaf7Tree_L_L_R)
private def wnaf7Tree_L_R_L_L : RankBst := (.node 12533 10 (.node 12061 21 (.node 11739 11 (.node 11543 1 (.node 11418 1 (.node 11410 2 (.node 11352 1 (.node 11350 1 (.node 11349 1 (.node 11348 1 .leaf .leaf) .leaf) (.node 11351 1 .leaf .leaf)) (.node 11408 8 (.node 11353 1 .leaf .leaf) (.node 11409 2 .leaf .leaf))) (.node 11414 1 (.node 11412 1 (.node 11411 2 .leaf .leaf) (.node 11413 1 .leaf .leaf)) (.node 11416 1 (.node 11415 1 .leaf .leaf) (.node 11417 1 .leaf .leaf)))) (.node 11481 1 (.node 11477 1 (.node 11475 2 (.node 11474 2 (.node 11473 3 .leaf .leaf) .leaf) (.node 11476 2 .leaf .leaf)) (.node 11479 1 (.node 11478 1 .leaf .leaf) (.node 11480 1 .leaf .leaf))) (.node 11539 2 (.node 11483 1 (.node 11482 1 .leaf .leaf) (.node 11538 3 .leaf .leaf)) (.node 11541 2 (.node 11540 2 .leaf .leaf) (.node 11542 1 .leaf .leaf))))) (.node 11668 3 (.node 11606 2 (.node 11548 1 (.node 11546 1 (.node 11545 1 (.node 11544 1 .leaf .leaf) .leaf) (.node 11547 1 .leaf .leaf)) (.node 11604 2 (.node 11603 3 .leaf .leaf) (.node 11605 2 .leaf .leaf))) (.node 11610 1 (.node 11608 1 (.node 11607 1 .leaf .leaf) (.node 11609 1 .leaf .leaf)) (.node 11612 1 (.node 11611 1 .leaf .leaf) (.node 11613 1 .leaf .leaf)))) (.node 11677 1 (.node 11673 1 (.node 11671 2 (.node 11670 2 (.node 11669 2 .leaf .leaf) .leaf) (.node 11672 1 .leaf .leaf)) (.node 11675 1 (.node 11674 1 .leaf .leaf) (.node 11676 1 .leaf .leaf))) (.node 11735 10 (.node 11733 6 (.node 11678 1 .leaf .leaf) (.node 11734 8 .leaf .leaf)) (.node 11737 12 (.node 11736 6 .leaf .leaf) (.node 11738 44 .leaf .leaf)))))) (.node 11865 10 (.node 11758 47 (.node 11748 4 (.node 11744 8 (.node 11742 17 (.node 11741 4 (.node 11740 9 .leaf .leaf) .leaf) (.node 11743 15 .leaf .leaf)) (.node 11746 6 (.node 11745 25 .leaf .leaf) (.node 11747 45 .leaf .leaf))) (.node 11752 10 (.node 11750 48 (.node 11749 19 .leaf .leaf) (.node 11751 7 .leaf .leaf)) (.node 11754 10 (.node 11753 15 .leaf .leaf) (.node 11756 13 .leaf .leaf)))) (.node 11803 8 (.node 11799 3 (.node 11764 4 (.node 11762 9 (.node 11760 16 .leaf .leaf) .leaf) (.node 11798 1 .leaf .leaf)) (.node 11801 40 (.node 11800 5 .leaf .leaf) (.node 11802 2 .leaf .leaf))) (.node 11807 2 (.node 11805 9 (.node 11804 6 .leaf .leaf) (.node 11806 7 .leaf .leaf)) (.node 11863 4 (.node 11808 39 .leaf .leaf) (.node 11864 3 .leaf .leaf))))) (.node 11936 12 (.node 11928 4 (.node 11870 9 (.node 11868 8 (.node 11867 36 (.node 11866 40 .leaf .leaf) .leaf) (.node 11869 30 .leaf .leaf)) (.node 11872 2 (.node 11871 12 .leaf .leaf) (.node 11873 22 .leaf .leaf))) (.node 11932 36 (.node 11930 10 (.node 11929 37 .leaf .leaf) (.node 11931 23 .leaf .leaf)) (.node 11934 30 (.node 11933 27 .leaf .leaf) (.node 11935 16 .leaf .leaf)))) (.node 11999 47 (.node 11995 17 (.node 11993 38 (.node 11938 22 (.node 11937 12 .leaf .leaf) .leaf) (.node 11994 37 .leaf .leaf)) (.node 11997 12 (.node 11996 23 .leaf .leaf) (.node 11998 27 .leaf .leaf))) (.node 12003 20 (.node 12001 48 (.node 12000 16 .leaf .leaf) (.node 12002 12 .leaf .leaf)) (.node 12059 13 (.node 12058 38 .leaf .leaf) (.node 12060 17 .leaf .leaf))))))) (.node 12399 19 (.node 12257 1 (.node 12132 58 (.node 12124 13 (.node 12066 4 (.node 12064 47 (.node 12063 9 (.node 12062 12 .leaf .leaf) .leaf) (.node 12065 10 .leaf .leaf)) (.node 12068 20 (.node 12067 58 .leaf .leaf) (.node 12123 14 .leaf .leaf))) (.node 12128 5 (.node 12126 21 (.node 12125 11 .leaf .leaf) (.node 12127 5 .leaf .leaf)) (.node 12130 5 (.node 12129 4 .leaf .leaf) (.node 12131 4 .leaf .leaf)))) (.node 12195 1 (.node 12191 3 (.node 12189 6 (.node 12188 14 (.node 12133 2 .leaf .leaf) .leaf) (.node 12190 6 .leaf .leaf)) (.node 12193 3 (.node 12192 3 .leaf .leaf) (.node 12194 4 .leaf .leaf))) (.node 12253 7 (.node 12197 1 (.node 12196 2 .leaf .leaf) (.node 12198 2 .leaf .leaf)) (.node 12255 2 (.node 12254 4 .leaf .leaf) (.node 12256 3 .leaf .leaf))))) (.node 12328 1 (.node 12320 2 (.node 12262 1 (.node 12260 1 (.node 12259 1 (.node 12258 1 .leaf .leaf) .leaf) (.node 12261 1 .leaf .leaf)) (.node 12318 5 (.node 12263 1 .leaf .leaf) (.node 12319 2 .leaf .leaf))) (.node 12324 1 (.node 12322 1 (.node 12321 2 .leaf .leaf) (.node 12323 1 .leaf .leaf)) (.node 12326 1 (.node 12325 1 .leaf .leaf) (.node 12327 1 .leaf .leaf)))) (.node 12391 4 (.node 12387 12 (.node 12385 10 (.node 12384 8 (.node 12383 6 .leaf .leaf) .leaf) (.node 12386 6 .leaf .leaf)) (.node 12389 11 (.node 12388 44 .leaf .leaf) (.node 12390 9 .leaf .leaf))) (.node 12395 25 (.node 12393 15 (.node 12392 17 .leaf .leaf) (.node 12394 8 .leaf .leaf)) (.node 12397 45 (.node 12396 6 .leaf .leaf) (.node 12398 4 .leaf .leaf)))))) (.node 12466 17 (.node 12449 13 (.node 12408 47 (.node 12404 10 (.node 12402 10 (.node 12401 7 (.node 12400 48 .leaf .leaf) .leaf) (.node 12403 15 .leaf .leaf)) (.node 12406 13 (.node 12405 5 .leaf .leaf) (.node 12407 18 .leaf .leaf))) (.node 12412 9 (.node 12410 16 (.node 12409 8 .leaf .leaf) (.node 12411 9 .leaf .leaf)) (.node 12414 4 (.node 12413 9 .leaf .leaf) (.node 12448 9 .leaf .leaf)))) (.node 12458 12 (.node 12454 47 (.node 12452 17 (.node 12451 6 (.node 12450 46 .leaf .leaf) .leaf) (.node 12453 44 .leaf .leaf)) (.node 12456 48 (.node 12455 6 .leaf .leaf) (.node 12457 17 .leaf .leaf))) (.node 12462 21 (.node 12460 42 (.node 12459 8 .leaf .leaf) (.node 12461 16 .leaf .leaf)) (.node 12464 43 (.node 12463 50 .leaf .leaf) (.node 12465 48 .leaf .leaf))))) (.node 12516 52 (.node 12475 16 (.node 12471 10 (.node 12469 10 (.node 12468 27 (.node 12467 10 .leaf .leaf) .leaf) (.node 12470 9 .leaf .leaf)) (.node 12473 13 (.node 12472 37 .leaf .leaf) (.node 12474 7 .leaf .leaf))) (.node 12479 21 (.node 12477 26 (.node 12476 40 .leaf .leaf) (.node 12478 50 .leaf .leaf)) (.node 12514 20 (.node 12513 33 .leaf .leaf) (.node 12515 7 .leaf .leaf)))) (.node 12525 8 (.node 12521 24 (.node 12519 23 (.node 12518 9 (.node 12517 53 .leaf .leaf) .leaf) (.node 12520 14 .leaf .leaf)) (.node 12523 12 (.node 12522 6 .leaf .leaf) (.node 12524 5 .leaf .leaf))) (.node 12529 16 (.node 12527 57 (.node 12526 5 .leaf .leaf) (.node 12528 14 .leaf .leaf)) (.node 12531 17 (.node 12530 6 .leaf .leaf) (.node 12532 5 .leaf .leaf)))))))) (.node 13102 53 (.node 12780 1 (.node 12601 2 (.node 12583 56 (.node 12542 3 (.node 12538 4 (.node 12536 4 (.node 12535 4 (.node 12534 7 .leaf .leaf) .leaf) (.node 12537 4 .leaf .leaf)) (.node 12540 5 (.node 12539 3 .leaf .leaf) (.node 12541 5 .leaf .leaf))) (.node 12579 8 (.node 12544 1 (.node 12543 1 .leaf .leaf) (.node 12578 14 .leaf .leaf)) (.node 12581 6 (.node 12580 7 .leaf .leaf) (.node 12582 17 .leaf .leaf)))) (.node 12592 1 (.node 12588 22 (.node 12586 14 (.node 12585 16 (.node 12584 12 .leaf .leaf) .leaf) (.node 12587 58 .leaf .leaf)) (.node 12590 59 (.node 12589 13 .leaf .leaf) (.node 12591 10 .leaf .leaf))) (.node 12596 1 (.node 12594 3 (.node 12593 50 .leaf .leaf) (.node 12595 1 .leaf .leaf)) (.node 12598 2 (.node 12597 3 .leaf .leaf) (.node 12599 1 .leaf .leaf))))) (.node 12709 7 (.node 12647 17 (.node 12643 19 (.node 12607 1 (.node 12605 2 (.node 12603 1 .leaf .leaf) .leaf) (.node 12609 1 .leaf .leaf)) (.node 12645 11 (.node 12644 18 .leaf .leaf) (.node 12646 23 .leaf .leaf))) (.node 12651 4 (.node 12649 7 (.node 12648 56 .leaf .leaf) (.node 12650 1 .leaf .leaf)) (.node 12653 2 (.node 12652 1 .leaf .leaf) (.node 12708 55 .leaf .leaf)))) (.node 12718 1 (.node 12714 1 (.node 12712 1 (.node 12711 3 (.node 12710 6 .leaf .leaf) .leaf) (.node 12713 1 .leaf .leaf)) (.node 12716 1 (.node 12715 1 .leaf .leaf) (.node 12717 1 .leaf .leaf))) (.node 12776 3 (.node 12774 12 (.node 12773 19 .leaf .leaf) (.node 12775 2 .leaf .leaf)) (.node 12778 1 (.node 12777 1 .leaf .leaf) (.node 12779 1 .leaf .leaf)))))) (.node 12976 1 (.node 12905 2 (.node 12843 1 (.node 12839 2 (.node 12783 1 (.node 12782 1 (.node 12781 1 .leaf .leaf) .leaf) (.node 12838 19 .leaf .leaf)) (.node 12841 2 (.node 12840 2 .leaf .leaf) (.node 12842 1 .leaf .leaf))) (.node 12847 1 (.node 12845 1 (.node 12844 1 .leaf .leaf) (.node 12846 1 .leaf .leaf)) (.node 12903 3 (.node 12848 1 .leaf .leaf) (.node 12904 2 .leaf .leaf)))) (.node 12968 3 (.node 12910 1 (.node 12908 1 (.node 12907 1 (.node 12906 2 .leaf .leaf) .leaf) (.node 12909 1 .leaf .leaf)) (.node 12912 1 (.node 12911 1 .leaf .leaf) (.node 12913 1 .leaf .leaf))) (.node 12972 1 (.node 12970 2 (.node 12969 2 .leaf .leaf) (.node 12971 2 .leaf .leaf)) (.node 12974 1 (.node 12973 1 .leaf .leaf) (.node 12975 1 .leaf .leaf))))) (.node 13047 1 (.node 13039 5 (.node 13035 22 (.node 13033 30 (.node 12978 1 (.node 12977 1 .leaf .leaf) .leaf) (.node 13034 15 .leaf .leaf)) (.node 13037 48 (.node 13036 7 .leaf .leaf) (.node 13038 7 .leaf .leaf))) (.node 13043 4 (.node 13041 8 (.node 13040 6 .leaf .leaf) (.node 13042 4 .leaf .leaf)) (.node 13045 5 (.node 13044 4 .leaf .leaf) (.node 13046 5 .leaf .leaf)))) (.node 13058 3 (.node 13052 1 (.node 13050 5 (.node 13049 3 (.node 13048 1 .leaf .leaf) .leaf) (.node 13051 1 .leaf .leaf)) (.node 13054 4 (.node 13053 2 .leaf .leaf) (.node 13056 1 .leaf .leaf))) (.node 13098 45 (.node 13062 2 (.node 13060 1 .leaf .leaf) (.node 13064 1 .leaf .leaf)) (.node 13100 29 (.node 13099 32 .leaf .leaf) (.node 13101 52 .leaf .leaf))))))) (.node 13494 1 (.node 13298 1 (.node 13173 1 (.node 13165 4 (.node 13107 1 (.node 13105 1 (.node 13104 3 (.node 13103 4 .leaf .leaf) .leaf) (.node 13106 60 .leaf .leaf)) (.node 13163 50 (.node 13108 2 .leaf .leaf) (.node 13164 18 .leaf .leaf))) (.node 13169 1 (.node 13167 1 (.node 13166 13 .leaf .leaf) (.node 13168 1 .leaf .leaf)) (.node 13171 1 (.node 13170 1 .leaf .leaf) (.node 13172 1 .leaf .leaf)))) (.node 13236 1 (.node 13232 1 (.node 13230 2 (.node 13229 18 (.node 13228 14 .leaf .leaf) .leaf) (.node 13231 3 .leaf .leaf)) (.node 13234 1 (.node 13233 1 .leaf .leaf) (.node 13235 1 .leaf .leaf))) (.node 13294 2 (.node 13238 1 (.node 13237 1 .leaf .leaf) (.node 13293 55 .leaf .leaf)) (.node 13296 2 (.node 13295 2 .leaf .leaf) (.node 13297 1 .leaf .leaf))))) (.node 13423 3 (.node 13361 2 (.node 13303 1 (.node 13301 1 (.node 13300 1 (.node 13299 1 .leaf .leaf) .leaf) (.node 13302 1 .leaf .leaf)) (.node 13359 2 (.node 13358 3 .leaf .leaf) (.node 13360 2 .leaf .leaf))) (.node 13365 1 (.node 13363 1 (.node 13362 1 .leaf .leaf) (.node 13364 1 .leaf .leaf)) (.node 13367 1 (.node 13366 1 .leaf .leaf) (.node 13368 1 .leaf .leaf)))) (.node 13432 1 (.node 13428 1 (.node 13426 2 (.node 13425 2 (.node 13424 2 .leaf .leaf) .leaf) (.node 13427 1 .leaf .leaf)) (.node 13430 1 (.node 13429 1 .leaf .leaf) (.node 13431 1 .leaf .leaf))) (.node 13490 2 (.node 13488 3 (.node 13433 1 .leaf .leaf) (.node 13489 2 .leaf .leaf)) (.node 13492 1 (.node 13491 2 .leaf .leaf) (.node 13493 1 .leaf .leaf)))))) (.node 13690 21 (.node 13619 2 (.node 13557 1 (.node 13553 3 (.node 13497 1 (.node 13496 1 (.node 13495 1 .leaf .leaf) .leaf) (.node 13498 1 .leaf .leaf)) (.node 13555 2 (.node 13554 2 .leaf .leaf) (.node 13556 2 .leaf .leaf))) (.node 13561 1 (.node 13559 1 (.node 13558 1 .leaf .leaf) (.node 13560 1 .leaf .leaf)) (.node 13563 1 (.node 13562 1 .leaf .leaf) (.node 13618 3 .leaf .leaf)))) (.node 13628 1 (.node 13624 1 (.node 13622 1 (.node 13621 2 (.node 13620 2 .leaf .leaf) .leaf) (.node 13623 1 .leaf .leaf)) (.node 13626 1 (.node 13625 1 .leaf .leaf) (.node 13627 1 .leaf .leaf))) (.node 13686 52 (.node 13684 13 (.node 13683 11 .leaf .leaf) (.node 13685 46 .leaf .leaf)) (.node 13688 20 (.node 13687 9 .leaf .leaf) (.node 13689 23 .leaf .leaf))))) (.node 13707 54 (.node 13699 3 (.node 13695 15 (.node 13693 15 (.node 13692 41 (.node 13691 12 .leaf .leaf) .leaf) (.node 13694 25 .leaf .leaf)) (.node 13697 3 (.node 13696 52 .leaf .leaf) (.node 13698 33 .leaf .leaf))) (.node 13703 2 (.node 13701 3 (.node 13700 12 .leaf .leaf) (.node 13702 22 .leaf .leaf)) (.node 13705 3 (.node 13704 10 .leaf .leaf) (.node 13706 2 .leaf .leaf)))) (.node 13749 30 (.node 13712 2 (.node 13710 2 (.node 13709 2 (.node 13708 3 .leaf .leaf) .leaf) (.node 13711 15 .leaf .leaf)) (.node 13714 1 (.node 13713 2 .leaf .leaf) (.node 13748 28 .leaf .leaf))) (.node 13753 37 (.node 13751 16 (.node 13750 10 .leaf .leaf) (.node 13752 53 .leaf .leaf)) (.node 13755 26 (.node 13754 3 .leaf .leaf) (.node 13756 14 .leaf .leaf)))))))))
private def wnaf7Tree_L_R_L_R : RankBst := (.node 15056 48 (.node 14401 16 (.node 14079 1 (.node 13883 1 (.node 13779 1 (.node 13766 1 (.node 13762 1 (.node 13760 4 (.node 13759 2 (.node 13758 2 .leaf .leaf) .leaf) (.node 13761 2 .leaf .leaf)) (.node 13764 2 (.node 13763 3 .leaf .leaf) (.node 13765 1 .leaf .leaf))) (.node 13771 2 (.node 13768 2 (.node 13767 2 .leaf .leaf) (.node 13769 1 .leaf .leaf)) (.node 13775 2 (.node 13773 1 .leaf .leaf) (.node 13777 1 .leaf .leaf)))) (.node 13821 4 (.node 13817 3 (.node 13815 46 (.node 13814 20 (.node 13813 14 .leaf .leaf) .leaf) (.node 13816 5 .leaf .leaf)) (.node 13819 2 (.node 13818 3 .leaf .leaf) (.node 13820 1 .leaf .leaf))) (.node 13879 7 (.node 13823 2 (.node 13822 1 .leaf .leaf) (.node 13878 50 .leaf .leaf)) (.node 13881 3 (.node 13880 2 .leaf .leaf) (.node 13882 1 .leaf .leaf))))) (.node 14008 3 (.node 13946 2 (.node 13888 1 (.node 13886 1 (.node 13885 1 (.node 13884 1 .leaf .leaf) .leaf) (.node 13887 1 .leaf .leaf)) (.node 13944 2 (.node 13943 55 .leaf .leaf) (.node 13945 2 .leaf .leaf))) (.node 13950 1 (.node 13948 1 (.node 13947 1 .leaf .leaf) (.node 13949 1 .leaf .leaf)) (.node 13952 1 (.node 13951 1 .leaf .leaf) (.node 13953 1 .leaf .leaf)))) (.node 14017 1 (.node 14013 1 (.node 14011 2 (.node 14010 2 (.node 14009 2 .leaf .leaf) .leaf) (.node 14012 1 .leaf .leaf)) (.node 14015 1 (.node 14014 1 .leaf .leaf) (.node 14016 1 .leaf .leaf))) (.node 14075 2 (.node 14073 3 (.node 14018 1 .leaf .leaf) (.node 14074 2 .leaf .leaf)) (.node 14077 1 (.node 14076 2 .leaf .leaf) (.node 14078 1 .leaf .leaf)))))) (.node 14275 1 (.node 14204 2 (.node 14142 1 (.node 14138 3 (.node 14082 1 (.node 14081 1 (.node 14080 1 .leaf .leaf) .leaf) (.node 14083 1 .leaf .leaf)) (.node 14140 2 (.node 14139 2 .leaf .leaf) (.node 14141 2 .leaf .leaf))) (.node 14146 1 (.node 14144 1 (.node 14143 1 .leaf .leaf) (.node 14145 1 .leaf .leaf)) (.node 14148 1 (.node 14147 1 .leaf .leaf) (.node 14203 3 .leaf .leaf)))) (.node 14213 1 (.node 14209 1 (.node 14207 1 (.node 14206 2 (.node 14205 2 .leaf .leaf) .leaf) (.node 14208 1 .leaf .leaf)) (.node 14211 1 (.node 14210 1 .leaf .leaf) (.node 14212 1 .leaf .leaf))) (.node 14271 2 (.node 14269 2 (.node 14268 3 .leaf .leaf) (.node 14270 2 .leaf .leaf)) (.node 14273 1 (.node 14272 1 .leaf .leaf) (.node 14274 1 .leaf .leaf))))) (.node 14346 8 (.node 14338 20 (.node 14334 13 (.node 14278 1 (.node 14277 1 (.node 14276 1 .leaf .leaf) .leaf) (.node 14333 35 .leaf .leaf)) (.node 14336 6 (.node 14335 46 .leaf .leaf) (.node 14337 9 .leaf .leaf))) (.node 14342 58 (.node 14340 21 (.node 14339 23 .leaf .leaf) (.node 14341 8 .leaf .leaf)) (.node 14344 49 (.node 14343 12 .leaf .leaf) (.node 14345 25 .leaf .leaf)))) (.node 14356 25 (.node 14351 34 (.node 14349 19 (.node 14348 15 (.node 14347 21 .leaf .leaf) .leaf) (.node 14350 12 .leaf .leaf)) (.node 14353 15 (.node 14352 22 .leaf .leaf) (.node 14354 39 .leaf .leaf))) (.node 14364 1 (.node 14360 3 (.node 14358 13 .leaf .leaf) (.node 14362 18 .leaf .leaf)) (.node 14399 13 (.node 14398 45 .leaf .leaf) (.node 14400 27 .leaf .leaf))))))) (.node 14793 1 (.node 14597 1 (.node 14472 1 (.node 14464 9 (.node 14406 43 (.node 14404 7 (.node 14403 20 (.node 14402 17 .leaf .leaf) .leaf) (.node 14405 6 .leaf .leaf)) (.node 14408 4 (.node 14407 11 .leaf .leaf) (.node 14463 50 .leaf .leaf))) (.node 14468 4 (.node 14466 5 (.node 14465 6 .leaf .leaf) (.node 14467 6 .leaf .leaf)) (.node 14470 1 (.node 14469 6 .leaf .leaf) (.node 14471 4 .leaf .leaf)))) (.node 14535 1 (.node 14531 3 (.node 14529 54 (.node 14528 11 (.node 14473 2 .leaf .leaf) .leaf) (.node 14530 5 .leaf .leaf)) (.node 14533 1 (.node 14532 1 .leaf .leaf) (.node 14534 1 .leaf .leaf))) (.node 14593 55 (.node 14537 1 (.node 14536 1 .leaf .leaf) (.node 14538 1 .leaf .leaf)) (.node 14595 2 (.node 14594 4 .leaf .leaf) (.node 14596 3 .leaf .leaf))))) (.node 14668 1 (.node 14660 2 (.node 14602 1 (.node 14600 1 (.node 14599 1 (.node 14598 1 .leaf .leaf) .leaf) (.node 14601 1 .leaf .leaf)) (.node 14658 5 (.node 14603 1 .leaf .leaf) (.node 14659 2 .leaf .leaf))) (.node 14664 1 (.node 14662 1 (.node 14661 2 .leaf .leaf) (.node 14663 1 .leaf .leaf)) (.node 14666 1 (.node 14665 1 .leaf .leaf) (.node 14667 1 .leaf .leaf)))) (.node 14731 1 (.node 14727 1 (.node 14725 2 (.node 14724 2 (.node 14723 3 .leaf .leaf) .leaf) (.node 14726 2 .leaf .leaf)) (.node 14729 1 (.node 14728 1 .leaf .leaf) (.node 14730 1 .leaf .leaf))) (.node 14789 2 (.node 14733 1 (.node 14732 1 .leaf .leaf) (.node 14788 3 .leaf .leaf)) (.node 14791 2 (.node 14790 2 .leaf .leaf) (.node 14792 1 .leaf .leaf)))))) (.node 14989 47 (.node 14918 3 (.node 14856 2 (.node 14798 1 (.node 14796 1 (.node 14795 1 (.node 14794 1 .leaf .leaf) .leaf) (.node 14797 1 .leaf .leaf)) (.node 14854 2 (.node 14853 3 .leaf .leaf) (.node 14855 2 .leaf .leaf))) (.node 14860 1 (.node 14858 1 (.node 14857 1 .leaf .leaf) (.node 14859 1 .leaf .leaf)) (.node 14862 1 (.node 14861 1 .leaf .leaf) (.node 14863 1 .leaf .leaf)))) (.node 14927 1 (.node 14923 1 (.node 14921 2 (.node 14920 2 (.node 14919 2 .leaf .leaf) .leaf) (.node 14922 1 .leaf .leaf)) (.node 14925 1 (.node 14924 1 .leaf .leaf) (.node 14926 1 .leaf .leaf))) (.node 14985 29 (.node 14983 40 (.node 14928 1 .leaf .leaf) (.node 14984 32 .leaf .leaf)) (.node 14987 19 (.node 14986 16 .leaf .leaf) (.node 14988 44 .leaf .leaf))))) (.node 15006 13 (.node 14998 9 (.node 14994 49 (.node 14992 22 (.node 14991 14 (.node 14990 6 .leaf .leaf) .leaf) (.node 14993 51 .leaf .leaf)) (.node 14996 52 (.node 14995 23 .leaf .leaf) (.node 14997 21 .leaf .leaf))) (.node 15002 22 (.node 15000 31 (.node 14999 8 .leaf .leaf) (.node 15001 17 .leaf .leaf)) (.node 15004 39 (.node 15003 6 .leaf .leaf) (.node 15005 13 .leaf .leaf)))) (.node 15048 9 (.node 15011 5 (.node 15009 47 (.node 15008 23 (.node 15007 54 .leaf .leaf) .leaf) (.node 15010 11 .leaf .leaf)) (.node 15013 26 (.node 15012 28 .leaf .leaf) (.node 15014 11 .leaf .leaf))) (.node 15052 7 (.node 15050 10 (.node 15049 13 .leaf .leaf) (.node 15051 16 .leaf .leaf)) (.node 15054 11 (.node 15053 20 .leaf .leaf) (.node 15055 6 .leaf .leaf)))))))) (.node 15641 8 (.node 15249 4 (.node 15123 22 (.node 15073 13 (.node 15065 12 (.node 15061 16 (.node 15059 49 (.node 15058 5 (.node 15057 10 .leaf .leaf) .leaf) (.node 15060 23 .leaf .leaf)) (.node 15063 50 (.node 15062 45 .leaf .leaf) (.node 15064 55 .leaf .leaf))) (.node 15069 20 (.node 15067 11 (.node 15066 17 .leaf .leaf) (.node 15068 34 .leaf .leaf)) (.node 15071 10 (.node 15070 15 .leaf .leaf) (.node 15072 37 .leaf .leaf)))) (.node 15115 7 (.node 15078 50 (.node 15076 57 (.node 15075 52 (.node 15074 11 .leaf .leaf) .leaf) (.node 15077 26 .leaf .leaf)) (.node 15113 14 (.node 15079 21 .leaf .leaf) (.node 15114 18 .leaf .leaf))) (.node 15119 11 (.node 15117 17 (.node 15116 13 .leaf .leaf) (.node 15118 44 .leaf .leaf)) (.node 15121 14 (.node 15120 10 .leaf .leaf) (.node 15122 41 .leaf .leaf))))) (.node 15178 21 (.node 15132 6 (.node 15128 14 (.node 15126 16 (.node 15125 23 (.node 15124 9 .leaf .leaf) .leaf) (.node 15127 45 .leaf .leaf)) (.node 15130 48 (.node 15129 55 .leaf .leaf) (.node 15131 17 .leaf .leaf))) (.node 15138 3 (.node 15134 2 (.node 15133 2 .leaf .leaf) (.node 15136 2 .leaf .leaf)) (.node 15142 3 (.node 15140 2 .leaf .leaf) (.node 15144 1 .leaf .leaf)))) (.node 15187 6 (.node 15183 17 (.node 15181 13 (.node 15180 15 (.node 15179 54 .leaf .leaf) .leaf) (.node 15182 6 .leaf .leaf)) (.node 15185 5 (.node 15184 6 .leaf .leaf) (.node 15186 5 .leaf .leaf))) (.node 15245 17 (.node 15243 9 (.node 15188 2 .leaf .leaf) (.node 15244 18 .leaf .leaf)) (.node 15247 11 (.node 15246 23 .leaf .leaf) (.node 15248 4 .leaf .leaf)))))) (.node 15445 1 (.node 15374 2 (.node 15312 1 (.node 15308 19 (.node 15252 1 (.node 15251 2 (.node 15250 1 .leaf .leaf) .leaf) (.node 15253 2 .leaf .leaf)) (.node 15310 2 (.node 15309 18 .leaf .leaf) (.node 15311 3 .leaf .leaf))) (.node 15316 1 (.node 15314 1 (.node 15313 1 .leaf .leaf) (.node 15315 1 .leaf .leaf)) (.node 15318 1 (.node 15317 1 .leaf .leaf) (.node 15373 8 .leaf .leaf)))) (.node 15383 1 (.node 15379 1 (.node 15377 1 (.node 15376 2 (.node 15375 2 .leaf .leaf) .leaf) (.node 15378 1 .leaf .leaf)) (.node 15381 1 (.node 15380 1 .leaf .leaf) (.node 15382 1 .leaf .leaf))) (.node 15441 2 (.node 15439 2 (.node 15438 13 .leaf .leaf) (.node 15440 2 .leaf .leaf)) (.node 15443 1 (.node 15442 1 .leaf .leaf) (.node 15444 1 .leaf .leaf))))) (.node 15570 2 (.node 15508 1 (.node 15504 2 (.node 15448 1 (.node 15447 1 (.node 15446 1 .leaf .leaf) .leaf) (.node 15503 3 .leaf .leaf)) (.node 15506 2 (.node 15505 2 .leaf .leaf) (.node 15507 1 .leaf .leaf))) (.node 15512 1 (.node 15510 1 (.node 15509 1 .leaf .leaf) (.node 15511 1 .leaf .leaf)) (.node 15568 3 (.node 15513 1 .leaf .leaf) (.node 15569 2 .leaf .leaf)))) (.node 15633 23 (.node 15575 1 (.node 15573 1 (.node 15572 1 (.node 15571 2 .leaf .leaf) .leaf) (.node 15574 1 .leaf .leaf)) (.node 15577 1 (.node 15576 1 .leaf .leaf) (.node 15578 1 .leaf .leaf))) (.node 15637 19 (.node 15635 46 (.node 15634 13 .leaf .leaf) (.node 15636 52 .leaf .leaf)) (.node 15639 47 (.node 15638 39 .leaf .leaf) (.node 15640 45 .leaf .leaf))))))) (.node 15963 1 (.node 15767 1 (.node 15662 2 (.node 15650 12 (.node 15646 2 (.node 15644 2 (.node 15643 4 (.node 15642 41 .leaf .leaf) .leaf) (.node 15645 5 .leaf .leaf)) (.node 15648 1 (.node 15647 1 .leaf .leaf) (.node 15649 2 .leaf .leaf))) (.node 15654 2 (.node 15652 1 (.node 15651 1 .leaf .leaf) (.node 15653 2 .leaf .leaf)) (.node 15658 3 (.node 15656 1 .leaf .leaf) (.node 15660 1 .leaf .leaf)))) (.node 15705 1 (.node 15701 5 (.node 15699 49 (.node 15698 16 (.node 15664 1 .leaf .leaf) .leaf) (.node 15700 7 .leaf .leaf)) (.node 15703 4 (.node 15702 6 .leaf .leaf) (.node 15704 2 .leaf .leaf))) (.node 15763 33 (.node 15707 1 (.node 15706 4 .leaf .leaf) (.node 15708 2 .leaf .leaf)) (.node 15765 2 (.node 15764 54 .leaf .leaf) (.node 15766 3 .leaf .leaf))))) (.node 15838 1 (.node 15830 2 (.node 15772 1 (.node 15770 1 (.node 15769 1 (.node 15768 1 .leaf .leaf) .leaf) (.node 15771 1 .leaf .leaf)) (.node 15828 19 (.node 15773 1 .leaf .leaf) (.node 15829 2 .leaf .leaf))) (.node 15834 1 (.node 15832 1 (.node 15831 2 .leaf .leaf) (.node 15833 1 .leaf .leaf)) (.node 15836 1 (.node 15835 1 .leaf .leaf) (.node 15837 1 .leaf .leaf)))) (.node 15901 1 (.node 15897 1 (.node 15895 2 (.node 15894 2 (.node 15893 19 .leaf .leaf) .leaf) (.node 15896 2 .leaf .leaf)) (.node 15899 1 (.node 15898 1 .leaf .leaf) (.node 15900 1 .leaf .leaf))) (.node 15959 2 (.node 15903 1 (.node 15902 1 .leaf .leaf) (.node 15958 3 .leaf .leaf)) (.node 15961 2 (.node 15960 2 .leaf .leaf) (.node 15962 1 .leaf .leaf)))))) (.node 16159 1 (.node 16088 3 (.node 16026 2 (.node 15968 1 (.node 15966 1 (.node 15965 1 (.node 15964 1 .leaf .leaf) .leaf) (.node 15967 1 .leaf .leaf)) (.node 16024 2 (.node 16023 3 .leaf .leaf) (.node 16025 2 .leaf .leaf))) (.node 16030 1 (.node 16028 1 (.node 16027 1 .leaf .leaf) (.node 16029 1 .leaf .leaf)) (.node 16032 1 (.node 16031 1 .leaf .leaf) (.node 16033 1 .leaf .leaf)))) (.node 16097 1 (.node 16093 1 (.node 16091 2 (.node 16090 2 (.node 16089 2 .leaf .leaf) .leaf) (.node 16092 1 .leaf .leaf)) (.node 16095 1 (.node 16094 1 .leaf .leaf) (.node 16096 1 .leaf .leaf))) (.node 16155 2 (.node 16153 3 (.node 16098 1 .leaf .leaf) (.node 16154 2 .leaf .leaf)) (.node 16157 1 (.node 16156 2 .leaf .leaf) (.node 16158 1 .leaf .leaf))))) (.node 16284 3 (.node 16222 1 (.node 16218 3 (.node 16162 1 (.node 16161 1 (.node 16160 1 .leaf .leaf) .leaf) (.node 16163 1 .leaf .leaf)) (.node 16220 2 (.node 16219 2 .leaf .leaf) (.node 16221 2 .leaf .leaf))) (.node 16226 1 (.node 16224 1 (.node 16223 1 .leaf .leaf) (.node 16225 1 .leaf .leaf)) (.node 16228 1 (.node 16227 1 .leaf .leaf) (.node 16283 1 .leaf .leaf)))) (.node 16292 2 (.node 16288 8 (.node 16286 40 (.node 16285 5 .leaf .leaf) (.node 16287 2 .leaf .leaf)) (.node 16290 9 (.node 16289 6 .leaf .leaf) (.node 16291 7 .leaf .leaf))) (.node 16296 35 (.node 16294 32 (.node 16293 39 .leaf .leaf) (.node 16295 6 .leaf .leaf)) (.node 16298 14 (.node 16297 9 .leaf .leaf) (.node 16299 7 .leaf .leaf)))))))))
private def wnaf7Tree_L_R_L : RankBst := (.node 13757 6 wnaf7Tree_L_R_L_L wnaf7Tree_L_R_L_R)
private def wnaf7Tree_L_R_R_L : RankBst := (.node 17599 26 (.node 16939 47 (.node 16547 12 (.node 16367 29 (.node 16350 10 (.node 16309 11 (.node 16305 8 (.node 16303 5 (.node 16302 29 (.node 16301 41 .leaf .leaf) .leaf) (.node 16304 44 .leaf .leaf)) (.node 16307 42 (.node 16306 13 .leaf .leaf) (.node 16308 11 .leaf .leaf))) (.node 16313 33 (.node 16311 1 (.node 16310 16 .leaf .leaf) (.node 16312 45 .leaf .leaf)) (.node 16348 4 (.node 16314 21 .leaf .leaf) (.node 16349 3 .leaf .leaf)))) (.node 16359 32 (.node 16355 9 (.node 16353 8 (.node 16352 36 (.node 16351 40 .leaf .leaf) .leaf) (.node 16354 30 .leaf .leaf)) (.node 16357 2 (.node 16356 12 .leaf .leaf) (.node 16358 22 .leaf .leaf))) (.node 16363 14 (.node 16361 35 (.node 16360 42 .leaf .leaf) (.node 16362 45 .leaf .leaf)) (.node 16365 12 (.node 16364 26 .leaf .leaf) (.node 16366 17 .leaf .leaf))))) (.node 16422 12 (.node 16414 37 (.node 16375 16 (.node 16371 13 (.node 16369 44 (.node 16368 51 .leaf .leaf) .leaf) (.node 16373 11 .leaf .leaf)) (.node 16379 21 (.node 16377 45 .leaf .leaf) (.node 16413 4 .leaf .leaf))) (.node 16418 27 (.node 16416 23 (.node 16415 10 .leaf .leaf) (.node 16417 36 .leaf .leaf)) (.node 16420 16 (.node 16419 30 .leaf .leaf) (.node 16421 12 .leaf .leaf)))) (.node 16485 16 (.node 16481 23 (.node 16479 37 (.node 16478 38 (.node 16423 22 .leaf .leaf) .leaf) (.node 16480 17 .leaf .leaf)) (.node 16483 27 (.node 16482 12 .leaf .leaf) (.node 16484 47 .leaf .leaf))) (.node 16543 38 (.node 16487 12 (.node 16486 48 .leaf .leaf) (.node 16488 20 .leaf .leaf)) (.node 16545 17 (.node 16544 13 .leaf .leaf) (.node 16546 21 .leaf .leaf)))))) (.node 16743 1 (.node 16618 2 (.node 16610 11 (.node 16552 58 (.node 16550 10 (.node 16549 47 (.node 16548 9 .leaf .leaf) .leaf) (.node 16551 4 .leaf .leaf)) (.node 16608 14 (.node 16553 20 .leaf .leaf) (.node 16609 13 .leaf .leaf))) (.node 16614 4 (.node 16612 5 (.node 16611 21 .leaf .leaf) (.node 16613 5 .leaf .leaf)) (.node 16616 4 (.node 16615 5 .leaf .leaf) (.node 16617 58 .leaf .leaf)))) (.node 16681 2 (.node 16677 3 (.node 16675 6 (.node 16674 6 (.node 16673 14 .leaf .leaf) .leaf) (.node 16676 3 .leaf .leaf)) (.node 16679 4 (.node 16678 3 .leaf .leaf) (.node 16680 1 .leaf .leaf))) (.node 16739 4 (.node 16683 2 (.node 16682 1 .leaf .leaf) (.node 16738 7 .leaf .leaf)) (.node 16741 3 (.node 16740 2 .leaf .leaf) (.node 16742 1 .leaf .leaf))))) (.node 16868 3 (.node 16806 2 (.node 16748 1 (.node 16746 1 (.node 16745 1 (.node 16744 1 .leaf .leaf) .leaf) (.node 16747 1 .leaf .leaf)) (.node 16804 2 (.node 16803 5 .leaf .leaf) (.node 16805 2 .leaf .leaf))) (.node 16810 1 (.node 16808 1 (.node 16807 1 .leaf .leaf) (.node 16809 1 .leaf .leaf)) (.node 16812 1 (.node 16811 1 .leaf .leaf) (.node 16813 1 .leaf .leaf)))) (.node 16877 1 (.node 16873 1 (.node 16871 2 (.node 16870 2 (.node 16869 2 .leaf .leaf) .leaf) (.node 16872 1 .leaf .leaf)) (.node 16875 1 (.node 16874 1 .leaf .leaf) (.node 16876 1 .leaf .leaf))) (.node 16935 46 (.node 16933 9 (.node 16878 1 .leaf .leaf) (.node 16934 13 .leaf .leaf)) (.node 16937 17 (.node 16936 6 .leaf .leaf) (.node 16938 44 .leaf .leaf))))))) (.node 17261 3 (.node 17065 7 (.node 16958 13 (.node 16948 50 (.node 16944 8 (.node 16942 17 (.node 16941 48 (.node 16940 6 .leaf .leaf) .leaf) (.node 16943 12 .leaf .leaf)) (.node 16946 16 (.node 16945 42 .leaf .leaf) (.node 16947 21 .leaf .leaf))) (.node 16952 10 (.node 16950 48 (.node 16949 43 .leaf .leaf) (.node 16951 17 .leaf .leaf)) (.node 16954 10 (.node 16953 27 .leaf .leaf) (.node 16956 10 .leaf .leaf)))) (.node 17003 9 (.node 16999 20 (.node 16964 21 (.node 16962 26 (.node 16960 16 .leaf .leaf) .leaf) (.node 16998 33 .leaf .leaf)) (.node 17001 52 (.node 17000 7 .leaf .leaf) (.node 17002 53 .leaf .leaf))) (.node 17007 6 (.node 17005 14 (.node 17004 23 .leaf .leaf) (.node 17006 24 .leaf .leaf)) (.node 17063 14 (.node 17008 12 .leaf .leaf) (.node 17064 8 .leaf .leaf))))) (.node 17136 4 (.node 17128 19 (.node 17070 16 (.node 17068 56 (.node 17067 17 (.node 17066 6 .leaf .leaf) .leaf) (.node 17069 12 .leaf .leaf)) (.node 17072 58 (.node 17071 14 .leaf .leaf) (.node 17073 22 .leaf .leaf))) (.node 17132 17 (.node 17130 11 (.node 17129 18 .leaf .leaf) (.node 17131 23 .leaf .leaf)) (.node 17134 7 (.node 17133 56 .leaf .leaf) (.node 17135 1 .leaf .leaf)))) (.node 17199 1 (.node 17195 6 (.node 17193 55 (.node 17138 2 (.node 17137 1 .leaf .leaf) .leaf) (.node 17194 7 .leaf .leaf)) (.node 17197 1 (.node 17196 3 .leaf .leaf) (.node 17198 1 .leaf .leaf))) (.node 17203 1 (.node 17201 1 (.node 17200 1 .leaf .leaf) (.node 17202 1 .leaf .leaf)) (.node 17259 12 (.node 17258 19 .leaf .leaf) (.node 17260 2 .leaf .leaf)))))) (.node 17457 1 (.node 17332 1 (.node 17324 2 (.node 17266 1 (.node 17264 1 (.node 17263 1 (.node 17262 1 .leaf .leaf) .leaf) (.node 17265 1 .leaf .leaf)) (.node 17268 1 (.node 17267 1 .leaf .leaf) (.node 17323 19 .leaf .leaf))) (.node 17328 1 (.node 17326 2 (.node 17325 2 .leaf .leaf) (.node 17327 1 .leaf .leaf)) (.node 17330 1 (.node 17329 1 .leaf .leaf) (.node 17331 1 .leaf .leaf)))) (.node 17395 1 (.node 17391 2 (.node 17389 2 (.node 17388 3 (.node 17333 1 .leaf .leaf) .leaf) (.node 17390 2 .leaf .leaf)) (.node 17393 1 (.node 17392 1 .leaf .leaf) (.node 17394 1 .leaf .leaf))) (.node 17453 3 (.node 17397 1 (.node 17396 1 .leaf .leaf) (.node 17398 1 .leaf .leaf)) (.node 17455 2 (.node 17454 2 .leaf .leaf) (.node 17456 2 .leaf .leaf))))) (.node 17528 1 (.node 17520 2 (.node 17462 1 (.node 17460 1 (.node 17459 1 (.node 17458 1 .leaf .leaf) .leaf) (.node 17461 1 .leaf .leaf)) (.node 17518 3 (.node 17463 1 .leaf .leaf) (.node 17519 2 .leaf .leaf))) (.node 17524 1 (.node 17522 1 (.node 17521 2 .leaf .leaf) (.node 17523 1 .leaf .leaf)) (.node 17526 1 (.node 17525 1 .leaf .leaf) (.node 17527 1 .leaf .leaf)))) (.node 17591 12 (.node 17587 36 (.node 17585 10 (.node 17584 3 (.node 17583 4 .leaf .leaf) .leaf) (.node 17586 40 .leaf .leaf)) (.node 17589 30 (.node 17588 8 .leaf .leaf) (.node 17590 9 .leaf .leaf))) (.node 17595 42 (.node 17593 22 (.node 17592 2 .leaf .leaf) (.node 17594 32 .leaf .leaf)) (.node 17597 45 (.node 17596 35 .leaf .leaf) (.node 17598 14 .leaf .leaf)))))))) (.node 17870 2 (.node 17733 34 (.node 17666 17 (.node 17649 37 (.node 17608 11 (.node 17604 44 (.node 17602 29 (.node 17601 17 (.node 17600 12 .leaf .leaf) .leaf) (.node 17603 51 .leaf .leaf)) (.node 17606 13 (.node 17605 15 .leaf .leaf) (.node 17607 42 .leaf .leaf))) (.node 17612 45 (.node 17610 16 (.node 17609 8 .leaf .leaf) (.node 17611 11 .leaf .leaf)) (.node 17614 21 (.node 17613 50 .leaf .leaf) (.node 17648 4 .leaf .leaf)))) (.node 17658 22 (.node 17654 30 (.node 17652 36 (.node 17651 23 (.node 17650 10 .leaf .leaf) .leaf) (.node 17653 27 .leaf .leaf)) (.node 17656 12 (.node 17655 16 .leaf .leaf) (.node 17657 12 .leaf .leaf))) (.node 17662 45 (.node 17660 42 (.node 17659 13 .leaf .leaf) (.node 17661 11 .leaf .leaf)) (.node 17664 26 (.node 17663 33 .leaf .leaf) (.node 17665 29 .leaf .leaf))))) (.node 17716 23 (.node 17675 52 (.node 17671 49 (.node 17669 10 (.node 17668 51 (.node 17667 46 .leaf .leaf) .leaf) (.node 17670 15 .leaf .leaf)) (.node 17673 47 (.node 17672 42 .leaf .leaf) (.node 17674 8 .leaf .leaf))) (.node 17679 19 (.node 17677 9 (.node 17676 11 .leaf .leaf) (.node 17678 50 .leaf .leaf)) (.node 17714 37 (.node 17713 38 .leaf .leaf) (.node 17715 17 .leaf .leaf)))) (.node 17725 23 (.node 17721 48 (.node 17719 47 (.node 17718 27 (.node 17717 12 .leaf .leaf) .leaf) (.node 17720 16 .leaf .leaf)) (.node 17723 20 (.node 17722 12 .leaf .leaf) (.node 17724 13 .leaf .leaf))) (.node 17729 8 (.node 17727 40 (.node 17726 11 .leaf .leaf) (.node 17728 33 .leaf .leaf)) (.node 17731 6 (.node 17730 29 .leaf .leaf) (.node 17732 46 .leaf .leaf)))))) (.node 17800 4 (.node 17783 9 (.node 17742 3 (.node 17738 3 (.node 17736 49 (.node 17735 9 (.node 17734 10 .leaf .leaf) .leaf) (.node 17737 18 .leaf .leaf)) (.node 17740 52 (.node 17739 3 .leaf .leaf) (.node 17741 57 .leaf .leaf))) (.node 17779 13 (.node 17744 19 (.node 17743 3 .leaf .leaf) (.node 17778 38 .leaf .leaf)) (.node 17781 21 (.node 17780 17 .leaf .leaf) (.node 17782 12 .leaf .leaf)))) (.node 17792 3 (.node 17788 20 (.node 17786 4 (.node 17785 10 (.node 17784 47 .leaf .leaf) .leaf) (.node 17787 58 .leaf .leaf)) (.node 17790 4 (.node 17789 4 .leaf .leaf) (.node 17791 4 .leaf .leaf))) (.node 17796 6 (.node 17794 4 (.node 17793 14 .leaf .leaf) (.node 17795 3 .leaf .leaf)) (.node 17798 2 (.node 17797 3 .leaf .leaf) (.node 17799 2 .leaf .leaf))))) (.node 17850 5 (.node 17809 1 (.node 17805 2 (.node 17803 3 (.node 17802 2 (.node 17801 2 .leaf .leaf) .leaf) (.node 17804 2 .leaf .leaf)) (.node 17807 3 (.node 17806 57 .leaf .leaf) (.node 17808 1 .leaf .leaf))) (.node 17846 21 (.node 17844 13 (.node 17843 14 .leaf .leaf) (.node 17845 11 .leaf .leaf)) (.node 17848 5 (.node 17847 5 .leaf .leaf) (.node 17849 4 .leaf .leaf)))) (.node 17859 2 (.node 17855 3 (.node 17853 2 (.node 17852 58 (.node 17851 4 .leaf .leaf) .leaf) (.node 17854 4 .leaf .leaf)) (.node 17857 1 (.node 17856 2 .leaf .leaf) (.node 17858 2 .leaf .leaf))) (.node 17863 2 (.node 17861 1 (.node 17860 1 .leaf .leaf) (.node 17862 3 .leaf .leaf)) (.node 17866 2 (.node 17864 1 .leaf .leaf) (.node 17868 1 .leaf .leaf))))))) (.node 18243 5 (.node 18047 1 (.node 17976 3 (.node 17914 4 (.node 17910 6 (.node 17908 14 (.node 17874 1 (.node 17872 1 .leaf .leaf) .leaf) (.node 17909 6 .leaf .leaf)) (.node 17912 3 (.node 17911 3 .leaf .leaf) (.node 17913 3 .leaf .leaf))) (.node 17918 2 (.node 17916 2 (.node 17915 1 .leaf .leaf) (.node 17917 1 .leaf .leaf)) (.node 17974 4 (.node 17973 7 .leaf .leaf) (.node 17975 2 .leaf .leaf)))) (.node 18039 2 (.node 17981 1 (.node 17979 1 (.node 17978 1 (.node 17977 1 .leaf .leaf) .leaf) (.node 17980 1 .leaf .leaf)) (.node 17983 1 (.node 17982 1 .leaf .leaf) (.node 18038 5 .leaf .leaf))) (.node 18043 1 (.node 18041 2 (.node 18040 2 .leaf .leaf) (.node 18042 1 .leaf .leaf)) (.node 18045 1 (.node 18044 1 .leaf .leaf) (.node 18046 1 .leaf .leaf))))) (.node 18172 1 (.node 18110 1 (.node 18106 2 (.node 18104 2 (.node 18103 3 (.node 18048 1 .leaf .leaf) .leaf) (.node 18105 2 .leaf .leaf)) (.node 18108 1 (.node 18107 1 .leaf .leaf) (.node 18109 1 .leaf .leaf))) (.node 18168 3 (.node 18112 1 (.node 18111 1 .leaf .leaf) (.node 18113 1 .leaf .leaf)) (.node 18170 2 (.node 18169 2 .leaf .leaf) (.node 18171 2 .leaf .leaf)))) (.node 18235 10 (.node 18177 1 (.node 18175 1 (.node 18174 1 (.node 18173 1 .leaf .leaf) .leaf) (.node 18176 1 .leaf .leaf)) (.node 18233 9 (.node 18178 1 .leaf .leaf) (.node 18234 13 .leaf .leaf))) (.node 18239 11 (.node 18237 7 (.node 18236 16 .leaf .leaf) (.node 18238 20 .leaf .leaf)) (.node 18241 48 (.node 18240 6 .leaf .leaf) (.node 18242 10 .leaf .leaf)))))) (.node 18369 1 (.node 18298 14 (.node 18252 11 (.node 18248 50 (.node 18246 16 (.node 18245 23 (.node 18244 49 .leaf .leaf) .leaf) (.node 18247 1 .leaf .leaf)) (.node 18250 1 (.node 18249 55 .leaf .leaf) (.node 18251 1 .leaf .leaf))) (.node 18258 1 (.node 18254 1 (.node 18253 34 .leaf .leaf) (.node 18256 10 .leaf .leaf)) (.node 18262 1 (.node 18260 52 .leaf .leaf) (.node 18264 1 .leaf .leaf)))) (.node 18307 1 (.node 18303 44 (.node 18301 13 (.node 18300 7 (.node 18299 18 .leaf .leaf) .leaf) (.node 18302 17 .leaf .leaf)) (.node 18305 1 (.node 18304 11 .leaf .leaf) (.node 18306 14 .leaf .leaf))) (.node 18365 15 (.node 18363 21 (.node 18308 22 .leaf .leaf) (.node 18364 54 .leaf .leaf)) (.node 18367 1 (.node 18366 13 .leaf .leaf) (.node 18368 1 .leaf .leaf))))) (.node 18494 18 (.node 18432 1 (.node 18428 9 (.node 18372 1 (.node 18371 1 (.node 18370 1 .leaf .leaf) .leaf) (.node 18373 1 .leaf .leaf)) (.node 18430 17 (.node 18429 18 .leaf .leaf) (.node 18431 23 .leaf .leaf))) (.node 18436 1 (.node 18434 1 (.node 18433 1 .leaf .leaf) (.node 18435 1 .leaf .leaf)) (.node 18438 1 (.node 18437 1 .leaf .leaf) (.node 18493 19 .leaf .leaf)))) (.node 18502 1 (.node 18498 1 (.node 18496 3 (.node 18495 2 .leaf .leaf) (.node 18497 1 .leaf .leaf)) (.node 18500 1 (.node 18499 1 .leaf .leaf) (.node 18501 1 .leaf .leaf))) (.node 18560 2 (.node 18558 8 (.node 18503 1 .leaf .leaf) (.node 18559 2 .leaf .leaf)) (.node 18562 1 (.node 18561 2 .leaf .leaf) (.node 18563 1 .leaf .leaf)))))))))
private def wnaf7Tree_L_R_R_R : RankBst := (.node 19863 1 (.node 19149 1 (.node 18902 5 (.node 18760 1 (.node 18689 2 (.node 18627 1 (.node 18623 13 (.node 18567 1 (.node 18566 1 (.node 18565 1 .leaf .leaf) .leaf) (.node 18568 1 .leaf .leaf)) (.node 18625 2 (.node 18624 2 .leaf .leaf) (.node 18626 2 .leaf .leaf))) (.node 18631 1 (.node 18629 1 (.node 18628 1 .leaf .leaf) (.node 18630 1 .leaf .leaf)) (.node 18633 1 (.node 18632 1 .leaf .leaf) (.node 18688 3 .leaf .leaf)))) (.node 18698 1 (.node 18694 1 (.node 18692 1 (.node 18691 2 (.node 18690 2 .leaf .leaf) .leaf) (.node 18693 1 .leaf .leaf)) (.node 18696 1 (.node 18695 1 .leaf .leaf) (.node 18697 1 .leaf .leaf))) (.node 18756 2 (.node 18754 2 (.node 18753 3 .leaf .leaf) (.node 18755 2 .leaf .leaf)) (.node 18758 1 (.node 18757 1 .leaf .leaf) (.node 18759 1 .leaf .leaf))))) (.node 18885 7 (.node 18823 1 (.node 18819 2 (.node 18763 1 (.node 18762 1 (.node 18761 1 .leaf .leaf) .leaf) (.node 18818 3 .leaf .leaf)) (.node 18821 2 (.node 18820 2 .leaf .leaf) (.node 18822 1 .leaf .leaf))) (.node 18827 1 (.node 18825 1 (.node 18824 1 .leaf .leaf) (.node 18826 1 .leaf .leaf)) (.node 18883 33 (.node 18828 1 .leaf .leaf) (.node 18884 20 .leaf .leaf)))) (.node 18894 5 (.node 18890 14 (.node 18888 9 (.node 18887 53 (.node 18886 52 .leaf .leaf) .leaf) (.node 18889 23 .leaf .leaf)) (.node 18892 6 (.node 18891 24 .leaf .leaf) (.node 18893 12 .leaf .leaf))) (.node 18898 14 (.node 18896 5 (.node 18895 8 .leaf .leaf) (.node 18897 57 .leaf .leaf)) (.node 18900 6 (.node 18899 16 .leaf .leaf) (.node 18901 17 .leaf .leaf)))))) (.node 18969 1 (.node 18952 17 (.node 18911 5 (.node 18907 4 (.node 18905 4 (.node 18904 7 (.node 18903 10 .leaf .leaf) .leaf) (.node 18906 4 .leaf .leaf)) (.node 18909 3 (.node 18908 4 .leaf .leaf) (.node 18910 5 .leaf .leaf))) (.node 18948 14 (.node 18913 1 (.node 18912 3 .leaf .leaf) (.node 18914 1 .leaf .leaf)) (.node 18950 7 (.node 18949 8 .leaf .leaf) (.node 18951 6 .leaf .leaf)))) (.node 18961 10 (.node 18957 58 (.node 18955 16 (.node 18954 12 (.node 18953 56 .leaf .leaf) .leaf) (.node 18956 14 .leaf .leaf)) (.node 18959 13 (.node 18958 22 .leaf .leaf) (.node 18960 59 .leaf .leaf))) (.node 18965 1 (.node 18963 50 (.node 18962 1 .leaf .leaf) (.node 18964 3 .leaf .leaf)) (.node 18967 3 (.node 18966 1 .leaf .leaf) (.node 18968 2 .leaf .leaf))))) (.node 19078 55 (.node 19016 23 (.node 18979 1 (.node 18975 2 (.node 18973 1 (.node 18971 2 .leaf .leaf) .leaf) (.node 18977 1 .leaf .leaf)) (.node 19014 18 (.node 19013 19 .leaf .leaf) (.node 19015 11 .leaf .leaf))) (.node 19020 1 (.node 19018 56 (.node 19017 17 .leaf .leaf) (.node 19019 7 .leaf .leaf)) (.node 19022 1 (.node 19021 4 .leaf .leaf) (.node 19023 2 .leaf .leaf)))) (.node 19087 1 (.node 19083 1 (.node 19081 3 (.node 19080 6 (.node 19079 7 .leaf .leaf) .leaf) (.node 19082 1 .leaf .leaf)) (.node 19085 1 (.node 19084 1 .leaf .leaf) (.node 19086 1 .leaf .leaf))) (.node 19145 2 (.node 19143 19 (.node 19088 1 .leaf .leaf) (.node 19144 12 .leaf .leaf)) (.node 19147 1 (.node 19146 3 .leaf .leaf) (.node 19148 1 .leaf .leaf))))))) (.node 19541 14 (.node 19345 1 (.node 19274 2 (.node 19212 1 (.node 19208 19 (.node 19152 1 (.node 19151 1 (.node 19150 1 .leaf .leaf) .leaf) (.node 19153 1 .leaf .leaf)) (.node 19210 2 (.node 19209 2 .leaf .leaf) (.node 19211 2 .leaf .leaf))) (.node 19216 1 (.node 19214 1 (.node 19213 1 .leaf .leaf) (.node 19215 1 .leaf .leaf)) (.node 19218 1 (.node 19217 1 .leaf .leaf) (.node 19273 3 .leaf .leaf)))) (.node 19283 1 (.node 19279 1 (.node 19277 1 (.node 19276 2 (.node 19275 2 .leaf .leaf) .leaf) (.node 19278 1 .leaf .leaf)) (.node 19281 1 (.node 19280 1 .leaf .leaf) (.node 19282 1 .leaf .leaf))) (.node 19341 2 (.node 19339 2 (.node 19338 3 .leaf .leaf) (.node 19340 2 .leaf .leaf)) (.node 19343 1 (.node 19342 1 .leaf .leaf) (.node 19344 1 .leaf .leaf))))) (.node 19470 2 (.node 19408 1 (.node 19404 2 (.node 19348 1 (.node 19347 1 (.node 19346 1 .leaf .leaf) .leaf) (.node 19403 3 .leaf .leaf)) (.node 19406 2 (.node 19405 2 .leaf .leaf) (.node 19407 1 .leaf .leaf))) (.node 19412 1 (.node 19410 1 (.node 19409 1 .leaf .leaf) (.node 19411 1 .leaf .leaf)) (.node 19468 3 (.node 19413 1 .leaf .leaf) (.node 19469 2 .leaf .leaf)))) (.node 19533 14 (.node 19475 1 (.node 19473 1 (.node 19472 1 (.node 19471 2 .leaf .leaf) .leaf) (.node 19474 1 .leaf .leaf)) (.node 19477 1 (.node 19476 1 .leaf .leaf) (.node 19478 1 .leaf .leaf))) (.node 19537 17 (.node 19535 7 (.node 19534 18 .leaf .leaf) (.node 19536 13 .leaf .leaf)) (.node 19539 11 (.node 19538 44 .leaf .leaf) (.node 19540 10 .leaf .leaf)))))) (.node 19667 11 (.node 19562 3 (.node 19550 48 (.node 19546 16 (.node 19544 9 (.node 19543 22 (.node 19542 41 .leaf .leaf) .leaf) (.node 19545 23 .leaf .leaf)) (.node 19548 14 (.node 19547 45 .leaf .leaf) (.node 19549 55 .leaf .leaf))) (.node 19554 2 (.node 19552 6 (.node 19551 17 .leaf .leaf) (.node 19553 2 .leaf .leaf)) (.node 19558 3 (.node 19556 2 .leaf .leaf) (.node 19560 2 .leaf .leaf)))) (.node 19605 5 (.node 19601 13 (.node 19599 54 (.node 19598 21 (.node 19564 1 .leaf .leaf) .leaf) (.node 19600 15 .leaf .leaf)) (.node 19603 17 (.node 19602 6 .leaf .leaf) (.node 19604 6 .leaf .leaf))) (.node 19663 9 (.node 19607 6 (.node 19606 5 .leaf .leaf) (.node 19608 2 .leaf .leaf)) (.node 19665 17 (.node 19664 18 .leaf .leaf) (.node 19666 23 .leaf .leaf))))) (.node 19738 1 (.node 19730 2 (.node 19672 1 (.node 19670 1 (.node 19669 4 (.node 19668 4 .leaf .leaf) .leaf) (.node 19671 2 .leaf .leaf)) (.node 19728 19 (.node 19673 2 .leaf .leaf) (.node 19729 18 .leaf .leaf))) (.node 19734 1 (.node 19732 1 (.node 19731 3 .leaf .leaf) (.node 19733 1 .leaf .leaf)) (.node 19736 1 (.node 19735 1 .leaf .leaf) (.node 19737 1 .leaf .leaf)))) (.node 19801 1 (.node 19797 1 (.node 19795 2 (.node 19794 2 (.node 19793 8 .leaf .leaf) .leaf) (.node 19796 2 .leaf .leaf)) (.node 19799 1 (.node 19798 1 .leaf .leaf) (.node 19800 1 .leaf .leaf))) (.node 19859 2 (.node 19803 1 (.node 19802 1 .leaf .leaf) (.node 19858 13 .leaf .leaf)) (.node 19861 2 (.node 19860 2 .leaf .leaf) (.node 19862 1 .leaf .leaf)))))))) (.node 20336 2 (.node 20201 6 (.node 20059 1 (.node 19988 3 (.node 19926 2 (.node 19868 1 (.node 19866 1 (.node 19865 1 (.node 19864 1 .leaf .leaf) .leaf) (.node 19867 1 .leaf .leaf)) (.node 19924 2 (.node 19923 3 .leaf .leaf) (.node 19925 2 .leaf .leaf))) (.node 19930 1 (.node 19928 1 (.node 19927 1 .leaf .leaf) (.node 19929 1 .leaf .leaf)) (.node 19932 1 (.node 19931 1 .leaf .leaf) (.node 19933 1 .leaf .leaf)))) (.node 19997 1 (.node 19993 1 (.node 19991 2 (.node 19990 2 (.node 19989 2 .leaf .leaf) .leaf) (.node 19992 1 .leaf .leaf)) (.node 19995 1 (.node 19994 1 .leaf .leaf) (.node 19996 1 .leaf .leaf))) (.node 20055 2 (.node 20053 3 (.node 19998 1 .leaf .leaf) (.node 20054 2 .leaf .leaf)) (.node 20057 1 (.node 20056 2 .leaf .leaf) (.node 20058 1 .leaf .leaf))))) (.node 20184 37 (.node 20122 1 (.node 20118 3 (.node 20062 1 (.node 20061 1 (.node 20060 1 .leaf .leaf) .leaf) (.node 20063 1 .leaf .leaf)) (.node 20120 2 (.node 20119 2 .leaf .leaf) (.node 20121 2 .leaf .leaf))) (.node 20126 1 (.node 20124 1 (.node 20123 1 .leaf .leaf) (.node 20125 1 .leaf .leaf)) (.node 20128 1 (.node 20127 1 .leaf .leaf) (.node 20183 38 .leaf .leaf)))) (.node 20193 20 (.node 20189 47 (.node 20187 12 (.node 20186 23 (.node 20185 17 .leaf .leaf) .leaf) (.node 20188 27 .leaf .leaf)) (.node 20191 48 (.node 20190 16 .leaf .leaf) (.node 20192 12 .leaf .leaf))) (.node 20197 40 (.node 20195 23 (.node 20194 13 .leaf .leaf) (.node 20196 11 .leaf .leaf)) (.node 20199 8 (.node 20198 33 .leaf .leaf) (.node 20200 29 .leaf .leaf)))))) (.node 20268 2 (.node 20251 21 (.node 20210 52 (.node 20206 49 (.node 20204 10 (.node 20203 34 (.node 20202 46 .leaf .leaf) .leaf) (.node 20205 9 .leaf .leaf)) (.node 20208 3 (.node 20207 18 .leaf .leaf) (.node 20209 3 .leaf .leaf))) (.node 20214 19 (.node 20212 3 (.node 20211 57 .leaf .leaf) (.node 20213 3 .leaf .leaf)) (.node 20249 13 (.node 20248 38 .leaf .leaf) (.node 20250 17 .leaf .leaf)))) (.node 20260 4 (.node 20256 4 (.node 20254 47 (.node 20253 9 (.node 20252 12 .leaf .leaf) .leaf) (.node 20255 10 .leaf .leaf)) (.node 20258 20 (.node 20257 58 .leaf .leaf) (.node 20259 4 .leaf .leaf))) (.node 20264 4 (.node 20262 3 (.node 20261 4 .leaf .leaf) (.node 20263 14 .leaf .leaf)) (.node 20266 6 (.node 20265 3 .leaf .leaf) (.node 20267 3 .leaf .leaf))))) (.node 20318 5 (.node 20277 3 (.node 20273 3 (.node 20271 2 (.node 20270 4 (.node 20269 2 .leaf .leaf) .leaf) (.node 20272 2 .leaf .leaf)) (.node 20275 2 (.node 20274 2 .leaf .leaf) (.node 20276 57 .leaf .leaf))) (.node 20314 13 (.node 20279 1 (.node 20278 1 .leaf .leaf) (.node 20313 14 .leaf .leaf)) (.node 20316 21 (.node 20315 11 .leaf .leaf) (.node 20317 5 .leaf .leaf)))) (.node 20327 1 (.node 20323 2 (.node 20321 4 (.node 20320 5 (.node 20319 4 .leaf .leaf) .leaf) (.node 20322 58 .leaf .leaf)) (.node 20325 3 (.node 20324 4 .leaf .leaf) (.node 20326 2 .leaf .leaf))) (.node 20331 1 (.node 20329 2 (.node 20328 2 .leaf .leaf) (.node 20330 1 .leaf .leaf)) (.node 20333 2 (.node 20332 3 .leaf .leaf) (.node 20334 1 .leaf .leaf))))))) (.node 20711 1 (.node 20515 1 (.node 20444 4 (.node 20382 3 (.node 20378 14 (.node 20342 1 (.node 20340 2 (.node 20338 1 .leaf .leaf) .leaf) (.node 20344 1 .leaf .leaf)) (.node 20380 6 (.node 20379 6 .leaf .leaf) (.node 20381 3 .leaf .leaf))) (.node 20386 2 (.node 20384 4 (.node 20383 3 .leaf .leaf) (.node 20385 1 .leaf .leaf)) (.node 20388 2 (.node 20387 1 .leaf .leaf) (.node 20443 7 .leaf .leaf)))) (.node 20453 1 (.node 20449 1 (.node 20447 1 (.node 20446 3 (.node 20445 2 .leaf .leaf) .leaf) (.node 20448 1 .leaf .leaf)) (.node 20451 1 (.node 20450 1 .leaf .leaf) (.node 20452 1 .leaf .leaf))) (.node 20511 2 (.node 20509 2 (.node 20508 5 .leaf .leaf) (.node 20510 2 .leaf .leaf)) (.node 20513 1 (.node 20512 1 .leaf .leaf) (.node 20514 1 .leaf .leaf))))) (.node 20640 2 (.node 20578 1 (.node 20574 2 (.node 20518 1 (.node 20517 1 (.node 20516 1 .leaf .leaf) .leaf) (.node 20573 3 .leaf .leaf)) (.node 20576 2 (.node 20575 2 .leaf .leaf) (.node 20577 1 .leaf .leaf))) (.node 20582 1 (.node 20580 1 (.node 20579 1 .leaf .leaf) (.node 20581 1 .leaf .leaf)) (.node 20638 3 (.node 20583 1 .leaf .leaf) (.node 20639 2 .leaf .leaf)))) (.node 20703 3 (.node 20645 1 (.node 20643 1 (.node 20642 1 (.node 20641 2 .leaf .leaf) .leaf) (.node 20644 1 .leaf .leaf)) (.node 20647 1 (.node 20646 1 .leaf .leaf) (.node 20648 1 .leaf .leaf))) (.node 20707 1 (.node 20705 2 (.node 20704 2 .leaf .leaf) (.node 20706 2 .leaf .leaf)) (.node 20709 1 (.node 20708 1 .leaf .leaf) (.node 20710 1 .leaf .leaf)))))) (.node 20853 2 (.node 20836 21 (.node 20774 1 (.node 20770 2 (.node 20768 3 (.node 20713 1 (.node 20712 1 .leaf .leaf) .leaf) (.node 20769 2 .leaf .leaf)) (.node 20772 1 (.node 20771 2 .leaf .leaf) (.node 20773 1 .leaf .leaf))) (.node 20778 1 (.node 20776 1 (.node 20775 1 .leaf .leaf) (.node 20777 1 .leaf .leaf)) (.node 20834 13 (.node 20833 14 .leaf .leaf) (.node 20835 11 .leaf .leaf)))) (.node 20845 3 (.node 20841 4 (.node 20839 4 (.node 20838 5 (.node 20837 5 .leaf .leaf) .leaf) (.node 20840 5 .leaf .leaf)) (.node 20843 2 (.node 20842 58 .leaf .leaf) (.node 20844 4 .leaf .leaf))) (.node 20849 2 (.node 20847 1 (.node 20846 2 .leaf .leaf) (.node 20848 2 .leaf .leaf)) (.node 20851 1 (.node 20850 1 .leaf .leaf) (.node 20852 3 .leaf .leaf))))) (.node 20908 2 (.node 20900 6 (.node 20862 1 (.node 20858 1 (.node 20856 2 (.node 20854 1 .leaf .leaf) .leaf) (.node 20860 2 .leaf .leaf)) (.node 20898 14 (.node 20864 1 .leaf .leaf) (.node 20899 6 .leaf .leaf))) (.node 20904 4 (.node 20902 3 (.node 20901 3 .leaf .leaf) (.node 20903 3 .leaf .leaf)) (.node 20906 2 (.node 20905 1 .leaf .leaf) (.node 20907 1 .leaf .leaf)))) (.node 20970 1 (.node 20966 3 (.node 20964 4 (.node 20963 7 .leaf .leaf) (.node 20965 2 .leaf .leaf)) (.node 20968 1 (.node 20967 1 .leaf .leaf) (.node 20969 1 .leaf .leaf))) (.node 21028 5 (.node 20972 1 (.node 20971 1 .leaf .leaf) (.node 20973 1 .leaf .leaf)) (.node 21030 2 (.node 21029 2 .leaf .leaf) (.node 21031 2 .leaf .leaf)))))))))
private def wnaf7Tree_L_R_R : RankBst := (.node 18564 1 wnaf7Tree_L_R_R_L wnaf7Tree_L_R_R_R)
private def wnaf7Tree_L_R : RankBst := (.node 16300 12 wnaf7Tree_L_R_L wnaf7Tree_L_R_R)
private def wnaf7Tree_L : RankBst := (.node 11347 1 wnaf7Tree_L_L wnaf7Tree_L_R)
private def wnaf7Tree_R_L_L_L : RankBst := (.node 22333 17 (.node 21618 17 (.node 21424 1 (.node 21228 1 (.node 21103 1 (.node 21095 2 (.node 21037 1 (.node 21035 1 (.node 21034 1 (.node 21033 1 .leaf .leaf) .leaf) (.node 21036 1 .leaf .leaf)) (.node 21093 3 (.node 21038 1 .leaf .leaf) (.node 21094 2 .leaf .leaf))) (.node 21099 1 (.node 21097 1 (.node 21096 2 .leaf .leaf) (.node 21098 1 .leaf .leaf)) (.node 21101 1 (.node 21100 1 .leaf .leaf) (.node 21102 1 .leaf .leaf)))) (.node 21166 1 (.node 21162 1 (.node 21160 2 (.node 21159 2 (.node 21158 3 .leaf .leaf) .leaf) (.node 21161 2 .leaf .leaf)) (.node 21164 1 (.node 21163 1 .leaf .leaf) (.node 21165 1 .leaf .leaf))) (.node 21224 2 (.node 21168 1 (.node 21167 1 .leaf .leaf) (.node 21223 3 .leaf .leaf)) (.node 21226 2 (.node 21225 2 .leaf .leaf) (.node 21227 1 .leaf .leaf))))) (.node 21353 3 (.node 21291 2 (.node 21233 1 (.node 21231 1 (.node 21230 1 (.node 21229 1 .leaf .leaf) .leaf) (.node 21232 1 .leaf .leaf)) (.node 21289 2 (.node 21288 3 .leaf .leaf) (.node 21290 2 .leaf .leaf))) (.node 21295 1 (.node 21293 1 (.node 21292 1 .leaf .leaf) (.node 21294 1 .leaf .leaf)) (.node 21297 1 (.node 21296 1 .leaf .leaf) (.node 21298 1 .leaf .leaf)))) (.node 21362 1 (.node 21358 1 (.node 21356 2 (.node 21355 2 (.node 21354 2 .leaf .leaf) .leaf) (.node 21357 1 .leaf .leaf)) (.node 21360 1 (.node 21359 1 .leaf .leaf) (.node 21361 1 .leaf .leaf))) (.node 21420 2 (.node 21418 3 (.node 21363 1 .leaf .leaf) (.node 21419 2 .leaf .leaf)) (.node 21422 1 (.node 21421 2 .leaf .leaf) (.node 21423 1 .leaf .leaf)))))) (.node 21512 45 (.node 21495 59 (.node 21487 53 (.node 21483 43 (.node 21427 1 (.node 21426 1 (.node 21425 1 .leaf .leaf) .leaf) (.node 21428 1 .leaf .leaf)) (.node 21485 15 (.node 21484 8 .leaf .leaf) (.node 21486 21 .leaf .leaf))) (.node 21491 48 (.node 21489 12 (.node 21488 27 .leaf .leaf) (.node 21490 50 .leaf .leaf)) (.node 21493 22 (.node 21492 12 .leaf .leaf) (.node 21494 25 .leaf .leaf)))) (.node 21504 11 (.node 21500 12 (.node 21498 50 (.node 21497 21 (.node 21496 11 .leaf .leaf) .leaf) (.node 21499 16 .leaf .leaf)) (.node 21502 58 (.node 21501 17 .leaf .leaf) (.node 21503 10 .leaf .leaf))) (.node 21508 59 (.node 21506 9 (.node 21505 61 .leaf .leaf) (.node 21507 18 .leaf .leaf)) (.node 21510 16 (.node 21509 28 .leaf .leaf) (.node 21511 57 .leaf .leaf))))) (.node 21562 45 (.node 21554 30 (.node 21550 15 (.node 21548 43 (.node 21514 21 (.node 21513 5 .leaf .leaf) .leaf) (.node 21549 8 .leaf .leaf)) (.node 21552 36 (.node 21551 40 .leaf .leaf) (.node 21553 27 .leaf .leaf))) (.node 21558 22 (.node 21556 48 (.node 21555 9 .leaf .leaf) (.node 21557 12 .leaf .leaf)) (.node 21560 42 (.node 21559 32 .leaf .leaf) (.node 21561 11 .leaf .leaf)))) (.node 21574 8 (.node 21567 29 (.node 21565 12 (.node 21564 16 (.node 21563 14 .leaf .leaf) .leaf) (.node 21566 17 .leaf .leaf)) (.node 21570 61 (.node 21568 51 .leaf .leaf) (.node 21572 18 .leaf .leaf))) (.node 21614 54 (.node 21578 1 (.node 21576 11 .leaf .leaf) (.node 21613 9 .leaf .leaf)) (.node 21616 23 (.node 21615 51 .leaf .leaf) (.node 21617 12 .leaf .leaf))))))) (.node 22010 1 (.node 21814 1 (.node 21743 55 (.node 21681 23 (.node 21623 22 (.node 21621 60 (.node 21620 62 (.node 21619 59 .leaf .leaf) .leaf) (.node 21622 58 .leaf .leaf)) (.node 21679 37 (.node 21678 9 .leaf .leaf) (.node 21680 10 .leaf .leaf))) (.node 21685 62 (.node 21683 17 (.node 21682 12 .leaf .leaf) (.node 21684 30 .leaf .leaf)) (.node 21687 12 (.node 21686 1 .leaf .leaf) (.node 21688 1 .leaf .leaf)))) (.node 21752 1 (.node 21748 1 (.node 21746 23 (.node 21745 63 (.node 21744 13 .leaf .leaf) .leaf) (.node 21747 1 .leaf .leaf)) (.node 21750 1 (.node 21749 1 .leaf .leaf) (.node 21751 1 .leaf .leaf))) (.node 21810 63 (.node 21808 38 (.node 21753 1 .leaf .leaf) (.node 21809 13 .leaf .leaf)) (.node 21812 1 (.node 21811 2 .leaf .leaf) (.node 21813 1 .leaf .leaf))))) (.node 21939 2 (.node 21877 1 (.node 21873 14 (.node 21817 1 (.node 21816 1 (.node 21815 1 .leaf .leaf) .leaf) (.node 21818 1 .leaf .leaf)) (.node 21875 2 (.node 21874 2 .leaf .leaf) (.node 21876 2 .leaf .leaf))) (.node 21881 1 (.node 21879 1 (.node 21878 1 .leaf .leaf) (.node 21880 1 .leaf .leaf)) (.node 21883 1 (.node 21882 1 .leaf .leaf) (.node 21938 14 .leaf .leaf)))) (.node 21948 1 (.node 21944 1 (.node 21942 1 (.node 21941 2 (.node 21940 2 .leaf .leaf) .leaf) (.node 21943 1 .leaf .leaf)) (.node 21946 1 (.node 21945 1 .leaf .leaf) (.node 21947 1 .leaf .leaf))) (.node 22006 2 (.node 22004 2 (.node 22003 3 .leaf .leaf) (.node 22005 2 .leaf .leaf)) (.node 22008 1 (.node 22007 1 .leaf .leaf) (.node 22009 1 .leaf .leaf)))))) (.node 22152 29 (.node 22135 5 (.node 22073 1 (.node 22069 2 (.node 22013 1 (.node 22012 1 (.node 22011 1 .leaf .leaf) .leaf) (.node 22068 3 .leaf .leaf)) (.node 22071 2 (.node 22070 2 .leaf .leaf) (.node 22072 1 .leaf .leaf))) (.node 22077 1 (.node 22075 1 (.node 22074 1 .leaf .leaf) (.node 22076 1 .leaf .leaf)) (.node 22133 7 (.node 22078 1 .leaf .leaf) (.node 22134 42 .leaf .leaf)))) (.node 22144 32 (.node 22140 14 (.node 22138 8 (.node 22137 7 (.node 22136 40 .leaf .leaf) .leaf) (.node 22139 6 .leaf .leaf)) (.node 22142 46 (.node 22141 12 .leaf .leaf) (.node 22143 39 .leaf .leaf))) (.node 22148 14 (.node 22146 35 (.node 22145 18 .leaf .leaf) (.node 22147 9 .leaf .leaf)) (.node 22150 12 (.node 22149 26 .leaf .leaf) (.node 22151 41 .leaf .leaf))))) (.node 22208 22 (.node 22200 15 (.node 22161 11 (.node 22157 8 (.node 22155 8 (.node 22153 5 .leaf .leaf) .leaf) (.node 22159 11 .leaf .leaf)) (.node 22198 43 (.node 22163 33 .leaf .leaf) (.node 22199 8 .leaf .leaf))) (.node 22204 12 (.node 22202 53 (.node 22201 21 .leaf .leaf) (.node 22203 27 .leaf .leaf)) (.node 22206 48 (.node 22205 50 .leaf .leaf) (.node 22207 12 .leaf .leaf)))) (.node 22271 48 (.node 22267 36 (.node 22265 15 (.node 22264 8 (.node 22263 43 .leaf .leaf) .leaf) (.node 22266 40 .leaf .leaf)) (.node 22269 30 (.node 22268 27 .leaf .leaf) (.node 22270 9 .leaf .leaf))) (.node 22329 54 (.node 22273 22 (.node 22272 12 .leaf .leaf) (.node 22328 9 .leaf .leaf)) (.node 22331 23 (.node 22330 51 .leaf .leaf) (.node 22332 12 .leaf .leaf)))))))) (.node 22913 43 (.node 22725 1 (.node 22529 1 (.node 22458 55 (.node 22396 23 (.node 22338 22 (.node 22336 60 (.node 22335 62 (.node 22334 59 .leaf .leaf) .leaf) (.node 22337 58 .leaf .leaf)) (.node 22394 37 (.node 22393 9 .leaf .leaf) (.node 22395 10 .leaf .leaf))) (.node 22400 62 (.node 22398 17 (.node 22397 12 .leaf .leaf) (.node 22399 30 .leaf .leaf)) (.node 22402 12 (.node 22401 1 .leaf .leaf) (.node 22403 1 .leaf .leaf)))) (.node 22467 1 (.node 22463 1 (.node 22461 23 (.node 22460 63 (.node 22459 13 .leaf .leaf) .leaf) (.node 22462 1 .leaf .leaf)) (.node 22465 1 (.node 22464 1 .leaf .leaf) (.node 22466 1 .leaf .leaf))) (.node 22525 63 (.node 22523 38 (.node 22468 1 .leaf .leaf) (.node 22524 13 .leaf .leaf)) (.node 22527 1 (.node 22526 2 .leaf .leaf) (.node 22528 1 .leaf .leaf))))) (.node 22654 2 (.node 22592 1 (.node 22588 14 (.node 22532 1 (.node 22531 1 (.node 22530 1 .leaf .leaf) .leaf) (.node 22533 1 .leaf .leaf)) (.node 22590 2 (.node 22589 2 .leaf .leaf) (.node 22591 2 .leaf .leaf))) (.node 22596 1 (.node 22594 1 (.node 22593 1 .leaf .leaf) (.node 22595 1 .leaf .leaf)) (.node 22598 1 (.node 22597 1 .leaf .leaf) (.node 22653 14 .leaf .leaf)))) (.node 22663 1 (.node 22659 1 (.node 22657 1 (.node 22656 2 (.node 22655 2 .leaf .leaf) .leaf) (.node 22658 1 .leaf .leaf)) (.node 22661 1 (.node 22660 1 .leaf .leaf) (.node 22662 1 .leaf .leaf))) (.node 22721 2 (.node 22719 2 (.node 22718 3 .leaf .leaf) (.node 22720 2 .leaf .leaf)) (.node 22723 1 (.node 22722 1 .leaf .leaf) (.node 22724 1 .leaf .leaf)))))) (.node 22813 9 (.node 22796 52 (.node 22788 44 (.node 22784 42 (.node 22728 1 (.node 22727 1 (.node 22726 1 .leaf .leaf) .leaf) (.node 22783 7 .leaf .leaf)) (.node 22786 16 (.node 22785 34 .leaf .leaf) (.node 22787 7 .leaf .leaf))) (.node 22792 46 (.node 22790 14 (.node 22789 47 .leaf .leaf) (.node 22791 12 .leaf .leaf)) (.node 22794 49 (.node 22793 20 .leaf .leaf) (.node 22795 18 .leaf .leaf)))) (.node 22805 49 (.node 22801 53 (.node 22799 26 (.node 22798 31 (.node 22797 45 .leaf .leaf) .leaf) (.node 22800 12 .leaf .leaf)) (.node 22803 5 (.node 22802 11 .leaf .leaf) (.node 22804 56 .leaf .leaf))) (.node 22809 8 (.node 22807 8 (.node 22806 10 .leaf .leaf) (.node 22808 47 .leaf .leaf)) (.node 22811 11 (.node 22810 35 .leaf .leaf) (.node 22812 26 .leaf .leaf))))) (.node 22863 14 (.node 22855 14 (.node 22851 40 (.node 22849 42 (.node 22848 7 (.node 22814 21 .leaf .leaf) .leaf) (.node 22850 5 .leaf .leaf)) (.node 22853 8 (.node 22852 7 .leaf .leaf) (.node 22854 6 .leaf .leaf))) (.node 22859 32 (.node 22857 46 (.node 22856 12 .leaf .leaf) (.node 22858 39 .leaf .leaf)) (.node 22861 35 (.node 22860 18 .leaf .leaf) (.node 22862 9 .leaf .leaf)))) (.node 22872 8 (.node 22868 5 (.node 22866 41 (.node 22865 12 (.node 22864 26 .leaf .leaf) .leaf) (.node 22867 29 .leaf .leaf)) (.node 22870 8 (.node 22869 44 .leaf .leaf) (.node 22871 10 .leaf .leaf))) (.node 22876 11 (.node 22874 11 (.node 22873 47 .leaf .leaf) (.node 22875 35 .leaf .leaf)) (.node 22878 33 (.node 22877 45 .leaf .leaf) (.node 22879 21 .leaf .leaf))))))) (.node 23053 22 (.node 22980 15 (.node 22930 12 (.node 22922 12 (.node 22918 27 (.node 22916 21 (.node 22915 15 (.node 22914 8 .leaf .leaf) .leaf) (.node 22917 53 .leaf .leaf)) (.node 22920 50 (.node 22919 12 .leaf .leaf) (.node 22921 48 .leaf .leaf))) (.node 22926 11 (.node 22924 25 (.node 22923 22 .leaf .leaf) (.node 22925 59 .leaf .leaf)) (.node 22928 50 (.node 22927 21 .leaf .leaf) (.node 22929 16 .leaf .leaf)))) (.node 22939 28 (.node 22935 61 (.node 22933 10 (.node 22932 58 (.node 22931 17 .leaf .leaf) .leaf) (.node 22934 11 .leaf .leaf)) (.node 22937 18 (.node 22936 9 .leaf .leaf) (.node 22938 59 .leaf .leaf))) (.node 22943 5 (.node 22941 57 (.node 22940 16 .leaf .leaf) (.node 22942 45 .leaf .leaf)) (.node 22978 43 (.node 22944 21 .leaf .leaf) (.node 22979 8 .leaf .leaf))))) (.node 22997 29 (.node 22989 32 (.node 22985 9 (.node 22983 27 (.node 22982 36 (.node 22981 40 .leaf .leaf) .leaf) (.node 22984 30 .leaf .leaf)) (.node 22987 12 (.node 22986 48 .leaf .leaf) (.node 22988 22 .leaf .leaf))) (.node 22993 14 (.node 22991 11 (.node 22990 42 .leaf .leaf) (.node 22992 45 .leaf .leaf)) (.node 22995 12 (.node 22994 16 .leaf .leaf) (.node 22996 17 .leaf .leaf)))) (.node 23045 51 (.node 23006 11 (.node 23002 18 (.node 23000 61 (.node 22998 51 .leaf .leaf) .leaf) (.node 23004 8 .leaf .leaf)) (.node 23043 9 (.node 23008 1 .leaf .leaf) (.node 23044 54 .leaf .leaf))) (.node 23049 59 (.node 23047 12 (.node 23046 23 .leaf .leaf) (.node 23048 17 .leaf .leaf)) (.node 23051 60 (.node 23050 62 .leaf .leaf) (.node 23052 58 .leaf .leaf)))))) (.node 23303 14 (.node 23178 1 (.node 23116 1 (.node 23112 12 (.node 23110 10 (.node 23109 37 (.node 23108 9 .leaf .leaf) .leaf) (.node 23111 23 .leaf .leaf)) (.node 23114 30 (.node 23113 17 .leaf .leaf) (.node 23115 62 .leaf .leaf))) (.node 23174 13 (.node 23118 1 (.node 23117 12 .leaf .leaf) (.node 23173 55 .leaf .leaf)) (.node 23176 23 (.node 23175 63 .leaf .leaf) (.node 23177 1 .leaf .leaf)))) (.node 23241 2 (.node 23183 1 (.node 23181 1 (.node 23180 1 (.node 23179 1 .leaf .leaf) .leaf) (.node 23182 1 .leaf .leaf)) (.node 23239 13 (.node 23238 38 .leaf .leaf) (.node 23240 63 .leaf .leaf))) (.node 23245 1 (.node 23243 1 (.node 23242 1 .leaf .leaf) (.node 23244 1 .leaf .leaf)) (.node 23247 1 (.node 23246 1 .leaf .leaf) (.node 23248 1 .leaf .leaf))))) (.node 23374 1 (.node 23312 1 (.node 23308 1 (.node 23306 2 (.node 23305 2 (.node 23304 2 .leaf .leaf) .leaf) (.node 23307 1 .leaf .leaf)) (.node 23310 1 (.node 23309 1 .leaf .leaf) (.node 23311 1 .leaf .leaf))) (.node 23370 2 (.node 23368 14 (.node 23313 1 .leaf .leaf) (.node 23369 2 .leaf .leaf)) (.node 23372 1 (.node 23371 2 .leaf .leaf) (.node 23373 1 .leaf .leaf)))) (.node 23437 17 (.node 23433 12 (.node 23377 1 (.node 23376 1 (.node 23375 1 .leaf .leaf) .leaf) (.node 23378 1 .leaf .leaf)) (.node 23435 10 (.node 23434 42 .leaf .leaf) (.node 23436 40 .leaf .leaf))) (.node 23441 48 (.node 23439 11 (.node 23438 8 .leaf .leaf) (.node 23440 14 .leaf .leaf)) (.node 23443 5 (.node 23442 46 .leaf .leaf) (.node 23444 32 .leaf .leaf)))))))))
private def wnaf7Tree_R_L_L_R : RankBst := (.node 24746 52 (.node 24106 2 (.node 23768 1 (.node 23572 1 (.node 23501 21 (.node 23455 1 (.node 23450 1 (.node 23448 14 (.node 23447 1 (.node 23446 35 .leaf .leaf) .leaf) (.node 23449 9 .leaf .leaf)) (.node 23452 29 (.node 23451 1 .leaf .leaf) (.node 23453 2 .leaf .leaf))) (.node 23463 1 (.node 23459 1 (.node 23457 2 .leaf .leaf) (.node 23461 57 .leaf .leaf)) (.node 23499 54 (.node 23498 26 .leaf .leaf) (.node 23500 51 .leaf .leaf)))) (.node 23564 37 (.node 23506 1 (.node 23504 8 (.node 23503 17 (.node 23502 53 .leaf .leaf) .leaf) (.node 23505 50 .leaf .leaf)) (.node 23508 1 (.node 23507 12 .leaf .leaf) (.node 23563 19 .leaf .leaf))) (.node 23568 1 (.node 23566 12 (.node 23565 51 .leaf .leaf) (.node 23567 1 .leaf .leaf)) (.node 23570 1 (.node 23569 1 .leaf .leaf) (.node 23571 1 .leaf .leaf))))) (.node 23697 1 (.node 23635 1 (.node 23631 2 (.node 23629 54 (.node 23628 9 (.node 23573 1 .leaf .leaf) .leaf) (.node 23630 51 .leaf .leaf)) (.node 23633 1 (.node 23632 1 .leaf .leaf) (.node 23634 1 .leaf .leaf))) (.node 23693 9 (.node 23637 1 (.node 23636 1 .leaf .leaf) (.node 23638 1 .leaf .leaf)) (.node 23695 2 (.node 23694 2 .leaf .leaf) (.node 23696 2 .leaf .leaf)))) (.node 23760 2 (.node 23702 1 (.node 23700 1 (.node 23699 1 (.node 23698 1 .leaf .leaf) .leaf) (.node 23701 1 .leaf .leaf)) (.node 23758 55 (.node 23703 1 .leaf .leaf) (.node 23759 2 .leaf .leaf))) (.node 23764 1 (.node 23762 1 (.node 23761 2 .leaf .leaf) (.node 23763 1 .leaf .leaf)) (.node 23766 1 (.node 23765 1 .leaf .leaf) (.node 23767 1 .leaf .leaf)))))) (.node 24018 3 (.node 23893 1 (.node 23831 1 (.node 23827 1 (.node 23825 2 (.node 23824 2 (.node 23823 38 .leaf .leaf) .leaf) (.node 23826 2 .leaf .leaf)) (.node 23829 1 (.node 23828 1 .leaf .leaf) (.node 23830 1 .leaf .leaf))) (.node 23889 2 (.node 23833 1 (.node 23832 1 .leaf .leaf) (.node 23888 3 .leaf .leaf)) (.node 23891 2 (.node 23890 2 .leaf .leaf) (.node 23892 1 .leaf .leaf)))) (.node 23956 2 (.node 23898 1 (.node 23896 1 (.node 23895 1 (.node 23894 1 .leaf .leaf) .leaf) (.node 23897 1 .leaf .leaf)) (.node 23954 2 (.node 23953 3 .leaf .leaf) (.node 23955 2 .leaf .leaf))) (.node 23960 1 (.node 23958 1 (.node 23957 1 .leaf .leaf) (.node 23959 1 .leaf .leaf)) (.node 23962 1 (.node 23961 1 .leaf .leaf) (.node 23963 1 .leaf .leaf))))) (.node 24089 30 (.node 24027 1 (.node 24023 1 (.node 24021 2 (.node 24020 2 (.node 24019 2 .leaf .leaf) .leaf) (.node 24022 1 .leaf .leaf)) (.node 24025 1 (.node 24024 1 .leaf .leaf) (.node 24026 1 .leaf .leaf))) (.node 24085 51 (.node 24083 31 (.node 24028 1 .leaf .leaf) (.node 24084 18 .leaf .leaf)) (.node 24087 8 (.node 24086 21 .leaf .leaf) (.node 24088 25 .leaf .leaf)))) (.node 24098 50 (.node 24094 8 (.node 24092 22 (.node 24091 6 (.node 24090 16 .leaf .leaf) .leaf) (.node 24093 56 .leaf .leaf)) (.node 24096 52 (.node 24095 5 .leaf .leaf) (.node 24097 5 .leaf .leaf))) (.node 24102 6 (.node 24100 4 (.node 24099 6 .leaf .leaf) (.node 24101 14 .leaf .leaf)) (.node 24104 2 (.node 24103 2 .leaf .leaf) (.node 24105 61 .leaf .leaf))))))) (.node 24408 55 (.node 24178 1 (.node 24156 48 (.node 24148 43 (.node 24111 5 (.node 24109 3 (.node 24108 3 (.node 24107 2 .leaf .leaf) .leaf) (.node 24110 2 .leaf .leaf)) (.node 24113 1 (.node 24112 3 .leaf .leaf) (.node 24114 1 .leaf .leaf))) (.node 24152 36 (.node 24150 51 (.node 24149 8 .leaf .leaf) (.node 24151 57 .leaf .leaf)) (.node 24154 20 (.node 24153 27 .leaf .leaf) (.node 24155 45 .leaf .leaf)))) (.node 24165 1 (.node 24161 2 (.node 24159 8 (.node 24158 2 (.node 24157 41 .leaf .leaf) .leaf) (.node 24160 2 .leaf .leaf)) (.node 24163 2 (.node 24162 1 .leaf .leaf) (.node 24164 16 .leaf .leaf))) (.node 24170 1 (.node 24167 3 (.node 24166 1 .leaf .leaf) (.node 24168 2 .leaf .leaf)) (.node 24174 1 (.node 24172 2 .leaf .leaf) (.node 24176 2 .leaf .leaf))))) (.node 24283 1 (.node 24221 1 (.node 24217 36 (.node 24215 15 (.node 24214 18 (.node 24213 43 .leaf .leaf) .leaf) (.node 24216 6 .leaf .leaf)) (.node 24219 30 (.node 24218 10 .leaf .leaf) (.node 24220 2 .leaf .leaf))) (.node 24279 54 (.node 24223 1 (.node 24222 58 .leaf .leaf) (.node 24278 55 .leaf .leaf)) (.node 24281 2 (.node 24280 51 .leaf .leaf) (.node 24282 1 .leaf .leaf)))) (.node 24346 2 (.node 24288 1 (.node 24286 1 (.node 24285 1 (.node 24284 1 .leaf .leaf) .leaf) (.node 24287 1 .leaf .leaf)) (.node 24344 2 (.node 24343 38 .leaf .leaf) (.node 24345 2 .leaf .leaf))) (.node 24350 1 (.node 24348 1 (.node 24347 1 .leaf .leaf) (.node 24349 1 .leaf .leaf)) (.node 24352 1 (.node 24351 1 .leaf .leaf) (.node 24353 1 .leaf .leaf)))))) (.node 24604 2 (.node 24479 1 (.node 24417 1 (.node 24413 1 (.node 24411 2 (.node 24410 2 (.node 24409 2 .leaf .leaf) .leaf) (.node 24412 1 .leaf .leaf)) (.node 24415 1 (.node 24414 1 .leaf .leaf) (.node 24416 1 .leaf .leaf))) (.node 24475 2 (.node 24473 3 (.node 24418 1 .leaf .leaf) (.node 24474 2 .leaf .leaf)) (.node 24477 1 (.node 24476 2 .leaf .leaf) (.node 24478 1 .leaf .leaf)))) (.node 24542 1 (.node 24538 3 (.node 24482 1 (.node 24481 1 (.node 24480 1 .leaf .leaf) .leaf) (.node 24483 1 .leaf .leaf)) (.node 24540 2 (.node 24539 2 .leaf .leaf) (.node 24541 2 .leaf .leaf))) (.node 24546 1 (.node 24544 1 (.node 24543 1 .leaf .leaf) (.node 24545 1 .leaf .leaf)) (.node 24548 1 (.node 24547 1 .leaf .leaf) (.node 24603 3 .leaf .leaf))))) (.node 24675 1 (.node 24613 1 (.node 24609 1 (.node 24607 1 (.node 24606 2 (.node 24605 2 .leaf .leaf) .leaf) (.node 24608 1 .leaf .leaf)) (.node 24611 1 (.node 24610 1 .leaf .leaf) (.node 24612 1 .leaf .leaf))) (.node 24671 2 (.node 24669 2 (.node 24668 3 .leaf .leaf) (.node 24670 2 .leaf .leaf)) (.node 24673 1 (.node 24672 1 .leaf .leaf) (.node 24674 1 .leaf .leaf)))) (.node 24738 44 (.node 24734 25 (.node 24678 1 (.node 24677 1 (.node 24676 1 .leaf .leaf) .leaf) (.node 24733 12 .leaf .leaf)) (.node 24736 16 (.node 24735 34 .leaf .leaf) (.node 24737 53 .leaf .leaf))) (.node 24742 12 (.node 24740 50 (.node 24739 47 .leaf .leaf) (.node 24741 24 .leaf .leaf)) (.node 24744 49 (.node 24743 20 .leaf .leaf) (.node 24745 42 .leaf .leaf)))))))) (.node 25407 42 (.node 25123 55 (.node 24873 1 (.node 24802 36 (.node 24757 54 (.node 24751 53 (.node 24749 16 (.node 24748 31 (.node 24747 45 .leaf .leaf) .leaf) (.node 24750 9 .leaf .leaf)) (.node 24753 34 (.node 24752 7 .leaf .leaf) (.node 24755 49 .leaf .leaf))) (.node 24798 4 (.node 24761 11 (.node 24759 8 .leaf .leaf) (.node 24763 1 .leaf .leaf)) (.node 24800 15 (.node 24799 18 .leaf .leaf) (.node 24801 11 .leaf .leaf)))) (.node 24865 15 (.node 24807 41 (.node 24805 50 (.node 24804 30 (.node 24803 25 .leaf .leaf) .leaf) (.node 24806 48 .leaf .leaf)) (.node 24863 43 (.node 24808 11 .leaf .leaf) (.node 24864 8 .leaf .leaf))) (.node 24869 12 (.node 24867 53 (.node 24866 21 .leaf .leaf) (.node 24868 27 .leaf .leaf)) (.node 24871 1 (.node 24870 50 .leaf .leaf) (.node 24872 12 .leaf .leaf))))) (.node 24998 1 (.node 24936 1 (.node 24932 1 (.node 24930 15 (.node 24929 8 (.node 24928 43 .leaf .leaf) .leaf) (.node 24931 40 .leaf .leaf)) (.node 24934 1 (.node 24933 1 .leaf .leaf) (.node 24935 1 .leaf .leaf))) (.node 24994 54 (.node 24938 1 (.node 24937 1 .leaf .leaf) (.node 24993 9 .leaf .leaf)) (.node 24996 23 (.node 24995 51 .leaf .leaf) (.node 24997 1 .leaf .leaf)))) (.node 25061 2 (.node 25003 1 (.node 25001 1 (.node 25000 1 (.node 24999 1 .leaf .leaf) .leaf) (.node 25002 1 .leaf .leaf)) (.node 25059 37 (.node 25058 9 .leaf .leaf) (.node 25060 10 .leaf .leaf))) (.node 25065 1 (.node 25063 1 (.node 25062 1 .leaf .leaf) (.node 25064 1 .leaf .leaf)) (.node 25067 1 (.node 25066 1 .leaf .leaf) (.node 25068 1 .leaf .leaf)))))) (.node 25319 2 (.node 25194 1 (.node 25132 1 (.node 25128 1 (.node 25126 2 (.node 25125 2 (.node 25124 2 .leaf .leaf) .leaf) (.node 25127 1 .leaf .leaf)) (.node 25130 1 (.node 25129 1 .leaf .leaf) (.node 25131 1 .leaf .leaf))) (.node 25190 2 (.node 25188 38 (.node 25133 1 .leaf .leaf) (.node 25189 2 .leaf .leaf)) (.node 25192 1 (.node 25191 2 .leaf .leaf) (.node 25193 1 .leaf .leaf)))) (.node 25257 1 (.node 25253 14 (.node 25197 1 (.node 25196 1 (.node 25195 1 .leaf .leaf) .leaf) (.node 25198 1 .leaf .leaf)) (.node 25255 2 (.node 25254 2 .leaf .leaf) (.node 25256 2 .leaf .leaf))) (.node 25261 1 (.node 25259 1 (.node 25258 1 .leaf .leaf) (.node 25260 1 .leaf .leaf)) (.node 25263 1 (.node 25262 1 .leaf .leaf) (.node 25318 14 .leaf .leaf))))) (.node 25390 4 (.node 25328 1 (.node 25324 1 (.node 25322 1 (.node 25321 2 (.node 25320 2 .leaf .leaf) .leaf) (.node 25323 1 .leaf .leaf)) (.node 25326 1 (.node 25325 1 .leaf .leaf) (.node 25327 1 .leaf .leaf))) (.node 25386 1 (.node 25384 6 (.node 25383 2 .leaf .leaf) (.node 25385 5 .leaf .leaf)) (.node 25388 8 (.node 25387 41 .leaf .leaf) (.node 25389 11 .leaf .leaf)))) (.node 25399 7 (.node 25395 3 (.node 25393 39 (.node 25392 10 (.node 25391 7 .leaf .leaf) .leaf) (.node 25394 3 .leaf .leaf)) (.node 25397 9 (.node 25396 6 .leaf .leaf) (.node 25398 4 .leaf .leaf))) (.node 25403 15 (.node 25401 24 (.node 25400 12 .leaf .leaf) (.node 25402 5 .leaf .leaf)) (.node 25405 13 (.node 25404 44 .leaf .leaf) (.node 25406 3 .leaf .leaf))))))) (.node 25580 15 (.node 25474 8 (.node 25457 46 (.node 25449 42 (.node 25412 9 (.node 25410 40 (.node 25409 18 (.node 25408 11 .leaf .leaf) .leaf) (.node 25411 45 .leaf .leaf)) (.node 25414 38 (.node 25413 33 .leaf .leaf) (.node 25448 7 .leaf .leaf))) (.node 25453 44 (.node 25451 16 (.node 25450 34 .leaf .leaf) (.node 25452 7 .leaf .leaf)) (.node 25455 14 (.node 25454 47 .leaf .leaf) (.node 25456 12 .leaf .leaf)))) (.node 25466 53 (.node 25462 45 (.node 25460 18 (.node 25459 49 (.node 25458 20 .leaf .leaf) .leaf) (.node 25461 52 .leaf .leaf)) (.node 25464 26 (.node 25463 31 .leaf .leaf) (.node 25465 12 .leaf .leaf))) (.node 25470 49 (.node 25468 5 (.node 25467 11 .leaf .leaf) (.node 25469 56 .leaf .leaf)) (.node 25472 8 (.node 25471 10 .leaf .leaf) (.node 25473 47 .leaf .leaf))))) (.node 25524 32 (.node 25516 40 (.node 25479 21 (.node 25477 26 (.node 25476 11 (.node 25475 35 .leaf .leaf) .leaf) (.node 25478 9 .leaf .leaf)) (.node 25514 42 (.node 25513 7 .leaf .leaf) (.node 25515 5 .leaf .leaf))) (.node 25520 14 (.node 25518 8 (.node 25517 7 .leaf .leaf) (.node 25519 6 .leaf .leaf)) (.node 25522 46 (.node 25521 12 .leaf .leaf) (.node 25523 39 .leaf .leaf)))) (.node 25533 5 (.node 25529 26 (.node 25527 9 (.node 25526 35 (.node 25525 18 .leaf .leaf) .leaf) (.node 25528 14 .leaf .leaf)) (.node 25531 41 (.node 25530 12 .leaf .leaf) (.node 25532 29 .leaf .leaf))) (.node 25541 11 (.node 25537 8 (.node 25535 8 .leaf .leaf) (.node 25539 11 .leaf .leaf)) (.node 25578 43 (.node 25543 33 .leaf .leaf) (.node 25579 8 .leaf .leaf)))))) (.node 25776 23 (.node 25651 48 (.node 25643 43 (.node 25585 50 (.node 25583 27 (.node 25582 53 (.node 25581 21 .leaf .leaf) .leaf) (.node 25584 12 .leaf .leaf)) (.node 25587 12 (.node 25586 48 .leaf .leaf) (.node 25588 22 .leaf .leaf))) (.node 25647 36 (.node 25645 15 (.node 25644 8 .leaf .leaf) (.node 25646 40 .leaf .leaf)) (.node 25649 30 (.node 25648 27 .leaf .leaf) (.node 25650 9 .leaf .leaf)))) (.node 25714 59 (.node 25710 51 (.node 25708 9 (.node 25653 22 (.node 25652 12 .leaf .leaf) .leaf) (.node 25709 54 .leaf .leaf)) (.node 25712 12 (.node 25711 23 .leaf .leaf) (.node 25713 17 .leaf .leaf))) (.node 25718 22 (.node 25716 60 (.node 25715 62 .leaf .leaf) (.node 25717 58 .leaf .leaf)) (.node 25774 37 (.node 25773 9 .leaf .leaf) (.node 25775 10 .leaf .leaf))))) (.node 25847 1 (.node 25839 13 (.node 25781 1 (.node 25779 30 (.node 25778 17 (.node 25777 12 .leaf .leaf) .leaf) (.node 25780 62 .leaf .leaf)) (.node 25783 1 (.node 25782 12 .leaf .leaf) (.node 25838 55 .leaf .leaf))) (.node 25843 1 (.node 25841 23 (.node 25840 63 .leaf .leaf) (.node 25842 1 .leaf .leaf)) (.node 25845 1 (.node 25844 1 .leaf .leaf) (.node 25846 1 .leaf .leaf)))) (.node 25909 1 (.node 25905 63 (.node 25903 38 (.node 25848 1 .leaf .leaf) (.node 25904 13 .leaf .leaf)) (.node 25907 1 (.node 25906 2 .leaf .leaf) (.node 25908 1 .leaf .leaf))) (.node 25913 1 (.node 25911 1 (.node 25910 1 .leaf .leaf) (.node 25912 1 .leaf .leaf)) (.node 25969 2 (.node 25968 14 .leaf .leaf) (.node 25970 2 .leaf .leaf)))))))))
private def wnaf7Tree_R_L_L : RankBst := (.node 23445 13 wnaf7Tree_R_L_L_L wnaf7Tree_R_L_L_R)
private def wnaf7Tree_R_L_R_L : RankBst := (.node 27272 1 (.node 26686 45 (.node 26294 2 (.node 26098 12 (.node 26042 2 (.node 26034 42 (.node 25976 1 (.node 25974 1 (.node 25973 1 (.node 25972 1 .leaf .leaf) .leaf) (.node 25975 1 .leaf .leaf)) (.node 25978 1 (.node 25977 1 .leaf .leaf) (.node 26033 36 .leaf .leaf))) (.node 26038 20 (.node 26036 11 (.node 26035 51 .leaf .leaf) (.node 26037 7 .leaf .leaf)) (.node 26040 50 (.node 26039 28 .leaf .leaf) (.node 26041 24 .leaf .leaf)))) (.node 26051 2 (.node 26047 21 (.node 26045 2 (.node 26044 32 (.node 26043 2 .leaf .leaf) .leaf) (.node 26046 35 .leaf .leaf)) (.node 26049 1 (.node 26048 2 .leaf .leaf) (.node 26050 1 .leaf .leaf))) (.node 26057 1 (.node 26053 1 (.node 26052 19 .leaf .leaf) (.node 26055 44 .leaf .leaf)) (.node 26061 1 (.node 26059 2 .leaf .leaf) (.node 26063 1 .leaf .leaf))))) (.node 26169 1 (.node 26107 2 (.node 26103 2 (.node 26101 40 (.node 26100 10 (.node 26099 42 .leaf .leaf) .leaf) (.node 26102 17 .leaf .leaf)) (.node 26105 14 (.node 26104 11 .leaf .leaf) (.node 26106 1 .leaf .leaf))) (.node 26165 51 (.node 26163 26 (.node 26108 1 .leaf .leaf) (.node 26164 54 .leaf .leaf)) (.node 26167 1 (.node 26166 2 .leaf .leaf) (.node 26168 1 .leaf .leaf)))) (.node 26232 1 (.node 26228 19 (.node 26172 1 (.node 26171 1 (.node 26170 1 .leaf .leaf) .leaf) (.node 26173 1 .leaf .leaf)) (.node 26230 2 (.node 26229 2 .leaf .leaf) (.node 26231 2 .leaf .leaf))) (.node 26236 1 (.node 26234 1 (.node 26233 1 .leaf .leaf) (.node 26235 1 .leaf .leaf)) (.node 26238 1 (.node 26237 1 .leaf .leaf) (.node 26293 9 .leaf .leaf)))))) (.node 26490 2 (.node 26365 1 (.node 26303 1 (.node 26299 1 (.node 26297 1 (.node 26296 2 (.node 26295 2 .leaf .leaf) .leaf) (.node 26298 1 .leaf .leaf)) (.node 26301 1 (.node 26300 1 .leaf .leaf) (.node 26302 1 .leaf .leaf))) (.node 26361 2 (.node 26359 2 (.node 26358 9 .leaf .leaf) (.node 26360 2 .leaf .leaf)) (.node 26363 1 (.node 26362 1 .leaf .leaf) (.node 26364 1 .leaf .leaf)))) (.node 26428 1 (.node 26424 2 (.node 26368 1 (.node 26367 1 (.node 26366 1 .leaf .leaf) .leaf) (.node 26423 55 .leaf .leaf)) (.node 26426 2 (.node 26425 2 .leaf .leaf) (.node 26427 1 .leaf .leaf))) (.node 26432 1 (.node 26430 1 (.node 26429 1 .leaf .leaf) (.node 26431 1 .leaf .leaf)) (.node 26488 38 (.node 26433 1 .leaf .leaf) (.node 26489 2 .leaf .leaf))))) (.node 26561 1 (.node 26553 3 (.node 26495 1 (.node 26493 1 (.node 26492 1 (.node 26491 2 .leaf .leaf) .leaf) (.node 26494 1 .leaf .leaf)) (.node 26497 1 (.node 26496 1 .leaf .leaf) (.node 26498 1 .leaf .leaf))) (.node 26557 1 (.node 26555 2 (.node 26554 2 .leaf .leaf) (.node 26556 2 .leaf .leaf)) (.node 26559 1 (.node 26558 1 .leaf .leaf) (.node 26560 1 .leaf .leaf)))) (.node 26624 1 (.node 26620 2 (.node 26618 3 (.node 26563 1 (.node 26562 1 .leaf .leaf) .leaf) (.node 26619 2 .leaf .leaf)) (.node 26622 1 (.node 26621 2 .leaf .leaf) (.node 26623 1 .leaf .leaf))) (.node 26628 1 (.node 26626 1 (.node 26625 1 .leaf .leaf) (.node 26627 1 .leaf .leaf)) (.node 26684 3 (.node 26683 41 .leaf .leaf) (.node 26685 15 .leaf .leaf))))))) (.node 26880 15 (.node 26753 44 (.node 26703 10 (.node 26695 23 (.node 26691 48 (.node 26689 11 (.node 26688 5 (.node 26687 17 .leaf .leaf) .leaf) (.node 26690 14 .leaf .leaf)) (.node 26693 10 (.node 26692 46 .leaf .leaf) (.node 26694 8 .leaf .leaf))) (.node 26699 24 (.node 26697 21 (.node 26696 35 .leaf .leaf) (.node 26698 14 .leaf .leaf)) (.node 26701 14 (.node 26700 12 .leaf .leaf) (.node 26702 29 .leaf .leaf)))) (.node 26712 45 (.node 26708 47 (.node 26706 10 (.node 26705 49 (.node 26704 44 .leaf .leaf) .leaf) (.node 26707 18 .leaf .leaf)) (.node 26710 16 (.node 26709 16 .leaf .leaf) (.node 26711 40 .leaf .leaf))) (.node 26749 42 (.node 26714 10 (.node 26713 50 .leaf .leaf) (.node 26748 7 .leaf .leaf)) (.node 26751 16 (.node 26750 34 .leaf .leaf) (.node 26752 7 .leaf .leaf))))) (.node 26772 8 (.node 26762 45 (.node 26758 20 (.node 26756 12 (.node 26755 14 (.node 26754 47 .leaf .leaf) .leaf) (.node 26757 46 .leaf .leaf)) (.node 26760 18 (.node 26759 49 .leaf .leaf) (.node 26761 52 .leaf .leaf))) (.node 26766 53 (.node 26764 26 (.node 26763 31 .leaf .leaf) (.node 26765 12 .leaf .leaf)) (.node 26768 5 (.node 26767 11 .leaf .leaf) (.node 26770 49 .leaf .leaf)))) (.node 26818 8 (.node 26814 42 (.node 26778 9 (.node 26776 11 (.node 26774 8 .leaf .leaf) .leaf) (.node 26813 7 .leaf .leaf)) (.node 26816 40 (.node 26815 5 .leaf .leaf) (.node 26817 7 .leaf .leaf))) (.node 26822 46 (.node 26820 14 (.node 26819 6 .leaf .leaf) (.node 26821 12 .leaf .leaf)) (.node 26878 43 (.node 26823 39 .leaf .leaf) (.node 26879 8 .leaf .leaf)))))) (.node 27076 23 (.node 26951 1 (.node 26943 43 (.node 26885 50 (.node 26883 27 (.node 26882 53 (.node 26881 21 .leaf .leaf) .leaf) (.node 26884 12 .leaf .leaf)) (.node 26887 12 (.node 26886 48 .leaf .leaf) (.node 26888 22 .leaf .leaf))) (.node 26947 36 (.node 26945 15 (.node 26944 8 .leaf .leaf) (.node 26946 40 .leaf .leaf)) (.node 26949 30 (.node 26948 27 .leaf .leaf) (.node 26950 9 .leaf .leaf)))) (.node 27014 1 (.node 27010 51 (.node 27008 9 (.node 26953 1 (.node 26952 12 .leaf .leaf) .leaf) (.node 27009 54 .leaf .leaf)) (.node 27012 1 (.node 27011 23 .leaf .leaf) (.node 27013 1 .leaf .leaf))) (.node 27018 1 (.node 27016 1 (.node 27015 1 .leaf .leaf) (.node 27017 1 .leaf .leaf)) (.node 27074 37 (.node 27073 9 .leaf .leaf) (.node 27075 10 .leaf .leaf))))) (.node 27147 1 (.node 27139 13 (.node 27081 1 (.node 27079 1 (.node 27078 1 (.node 27077 1 .leaf .leaf) .leaf) (.node 27080 1 .leaf .leaf)) (.node 27083 1 (.node 27082 1 .leaf .leaf) (.node 27138 55 .leaf .leaf))) (.node 27143 1 (.node 27141 23 (.node 27140 63 .leaf .leaf) (.node 27142 1 .leaf .leaf)) (.node 27145 1 (.node 27144 1 .leaf .leaf) (.node 27146 1 .leaf .leaf)))) (.node 27210 1 (.node 27206 2 (.node 27204 13 (.node 27203 38 (.node 27148 1 .leaf .leaf) .leaf) (.node 27205 63 .leaf .leaf)) (.node 27208 1 (.node 27207 1 .leaf .leaf) (.node 27209 1 .leaf .leaf))) (.node 27268 14 (.node 27212 1 (.node 27211 1 .leaf .leaf) (.node 27213 1 .leaf .leaf)) (.node 27270 2 (.node 27269 2 .leaf .leaf) (.node 27271 2 .leaf .leaf)))))))) (.node 27987 41 (.node 27595 51 (.node 27399 18 (.node 27343 10 (.node 27335 15 (.node 27277 1 (.node 27275 1 (.node 27274 1 (.node 27273 1 .leaf .leaf) .leaf) (.node 27276 1 .leaf .leaf)) (.node 27333 41 (.node 27278 1 .leaf .leaf) (.node 27334 3 .leaf .leaf))) (.node 27339 11 (.node 27337 17 (.node 27336 45 .leaf .leaf) (.node 27338 5 .leaf .leaf)) (.node 27341 48 (.node 27340 14 .leaf .leaf) (.node 27342 46 .leaf .leaf)))) (.node 27352 29 (.node 27348 14 (.node 27346 35 (.node 27345 23 (.node 27344 8 .leaf .leaf) .leaf) (.node 27347 21 .leaf .leaf)) (.node 27350 12 (.node 27349 24 .leaf .leaf) (.node 27351 14 .leaf .leaf))) (.node 27359 16 (.node 27355 49 (.node 27353 10 .leaf .leaf) (.node 27357 18 .leaf .leaf)) (.node 27363 50 (.node 27361 40 .leaf .leaf) (.node 27398 31 .leaf .leaf))))) (.node 27470 45 (.node 27408 56 (.node 27404 30 (.node 27402 8 (.node 27401 21 (.node 27400 51 .leaf .leaf) .leaf) (.node 27403 25 .leaf .leaf)) (.node 27406 6 (.node 27405 16 .leaf .leaf) (.node 27407 22 .leaf .leaf))) (.node 27466 57 (.node 27464 8 (.node 27463 43 .leaf .leaf) (.node 27465 51 .leaf .leaf)) (.node 27468 27 (.node 27467 36 .leaf .leaf) (.node 27469 20 .leaf .leaf)))) (.node 27533 10 (.node 27529 18 (.node 27473 2 (.node 27472 41 (.node 27471 48 .leaf .leaf) .leaf) (.node 27528 43 .leaf .leaf)) (.node 27531 6 (.node 27530 15 .leaf .leaf) (.node 27532 36 .leaf .leaf))) (.node 27537 58 (.node 27535 2 (.node 27534 30 .leaf .leaf) (.node 27536 1 .leaf .leaf)) (.node 27593 55 (.node 27538 1 .leaf .leaf) (.node 27594 54 .leaf .leaf)))))) (.node 27791 2 (.node 27666 1 (.node 27658 38 (.node 27600 1 (.node 27598 1 (.node 27597 1 (.node 27596 2 .leaf .leaf) .leaf) (.node 27599 1 .leaf .leaf)) (.node 27602 1 (.node 27601 1 .leaf .leaf) (.node 27603 1 .leaf .leaf))) (.node 27662 1 (.node 27660 2 (.node 27659 2 .leaf .leaf) (.node 27661 2 .leaf .leaf)) (.node 27664 1 (.node 27663 1 .leaf .leaf) (.node 27665 1 .leaf .leaf)))) (.node 27729 1 (.node 27725 2 (.node 27723 55 (.node 27668 1 (.node 27667 1 .leaf .leaf) .leaf) (.node 27724 2 .leaf .leaf)) (.node 27727 1 (.node 27726 2 .leaf .leaf) (.node 27728 1 .leaf .leaf))) (.node 27733 1 (.node 27731 1 (.node 27730 1 .leaf .leaf) (.node 27732 1 .leaf .leaf)) (.node 27789 2 (.node 27788 3 .leaf .leaf) (.node 27790 2 .leaf .leaf))))) (.node 27862 1 (.node 27854 2 (.node 27796 1 (.node 27794 1 (.node 27793 1 (.node 27792 1 .leaf .leaf) .leaf) (.node 27795 1 .leaf .leaf)) (.node 27798 1 (.node 27797 1 .leaf .leaf) (.node 27853 3 .leaf .leaf))) (.node 27858 1 (.node 27856 2 (.node 27855 2 .leaf .leaf) (.node 27857 1 .leaf .leaf)) (.node 27860 1 (.node 27859 1 .leaf .leaf) (.node 27861 1 .leaf .leaf)))) (.node 27925 1 (.node 27921 2 (.node 27919 2 (.node 27918 3 (.node 27863 1 .leaf .leaf) .leaf) (.node 27920 2 .leaf .leaf)) (.node 27923 1 (.node 27922 1 .leaf .leaf) (.node 27924 1 .leaf .leaf))) (.node 27983 5 (.node 27927 1 (.node 27926 1 .leaf .leaf) (.node 27928 1 .leaf .leaf)) (.node 27985 39 (.node 27984 6 .leaf .leaf) (.node 27986 9 .leaf .leaf))))))) (.node 28121 12 (.node 28054 11 (.node 28004 44 (.node 27996 6 (.node 27992 10 (.node 27990 33 (.node 27989 11 (.node 27988 8 .leaf .leaf) .leaf) (.node 27991 31 .leaf .leaf)) (.node 27994 13 (.node 27993 15 .leaf .leaf) (.node 27995 3 .leaf .leaf))) (.node 28000 12 (.node 27998 14 (.node 27997 28 .leaf .leaf) (.node 27999 43 .leaf .leaf)) (.node 28002 46 (.node 28001 24 .leaf .leaf) (.node 28003 15 .leaf .leaf)))) (.node 28013 14 (.node 28009 18 (.node 28007 18 (.node 28006 20 (.node 28005 13 .leaf .leaf) .leaf) (.node 28008 11 .leaf .leaf)) (.node 28011 45 (.node 28010 6 .leaf .leaf) (.node 28012 9 .leaf .leaf))) (.node 28050 5 (.node 28048 2 (.node 28014 19 .leaf .leaf) (.node 28049 6 .leaf .leaf)) (.node 28052 41 (.node 28051 1 .leaf .leaf) (.node 28053 8 .leaf .leaf))))) (.node 28071 3 (.node 28063 4 (.node 28059 3 (.node 28057 10 (.node 28056 7 (.node 28055 4 .leaf .leaf) .leaf) (.node 28058 39 .leaf .leaf)) (.node 28061 6 (.node 28060 3 .leaf .leaf) (.node 28062 9 .leaf .leaf))) (.node 28067 5 (.node 28065 12 (.node 28064 7 .leaf .leaf) (.node 28066 24 .leaf .leaf)) (.node 28069 44 (.node 28068 15 .leaf .leaf) (.node 28070 13 .leaf .leaf)))) (.node 28113 7 (.node 28076 45 (.node 28074 18 (.node 28073 11 (.node 28072 42 .leaf .leaf) .leaf) (.node 28075 40 .leaf .leaf)) (.node 28078 33 (.node 28077 9 .leaf .leaf) (.node 28079 38 .leaf .leaf))) (.node 28117 7 (.node 28115 34 (.node 28114 42 .leaf .leaf) (.node 28116 16 .leaf .leaf)) (.node 28119 47 (.node 28118 44 .leaf .leaf) (.node 28120 14 .leaf .leaf)))))) (.node 28188 39 (.node 28138 47 (.node 28130 12 (.node 28126 52 (.node 28124 49 (.node 28123 20 (.node 28122 46 .leaf .leaf) .leaf) (.node 28125 18 .leaf .leaf)) (.node 28128 31 (.node 28127 45 .leaf .leaf) (.node 28129 26 .leaf .leaf))) (.node 28134 56 (.node 28132 11 (.node 28131 53 .leaf .leaf) (.node 28133 5 .leaf .leaf)) (.node 28136 10 (.node 28135 49 .leaf .leaf) (.node 28137 8 .leaf .leaf)))) (.node 28180 5 (.node 28143 9 (.node 28141 11 (.node 28140 35 (.node 28139 8 .leaf .leaf) .leaf) (.node 28142 26 .leaf .leaf)) (.node 28178 7 (.node 28144 21 .leaf .leaf) (.node 28179 42 .leaf .leaf))) (.node 28184 6 (.node 28182 7 (.node 28181 40 .leaf .leaf) (.node 28183 8 .leaf .leaf)) (.node 28186 12 (.node 28185 14 .leaf .leaf) (.node 28187 46 .leaf .leaf))))) (.node 28205 35 (.node 28197 29 (.node 28193 14 (.node 28191 35 (.node 28190 18 (.node 28189 32 .leaf .leaf) .leaf) (.node 28192 9 .leaf .leaf)) (.node 28195 12 (.node 28194 26 .leaf .leaf) (.node 28196 41 .leaf .leaf))) (.node 28201 10 (.node 28199 44 (.node 28198 5 .leaf .leaf) (.node 28200 8 .leaf .leaf)) (.node 28203 47 (.node 28202 8 .leaf .leaf) (.node 28204 11 .leaf .leaf)))) (.node 28246 21 (.node 28209 21 (.node 28207 45 (.node 28206 11 .leaf .leaf) (.node 28208 33 .leaf .leaf)) (.node 28244 8 (.node 28243 43 .leaf .leaf) (.node 28245 15 .leaf .leaf))) (.node 28250 50 (.node 28248 27 (.node 28247 53 .leaf .leaf) (.node 28249 12 .leaf .leaf)) (.node 28252 12 (.node 28251 48 .leaf .leaf) (.node 28253 22 .leaf .leaf)))))))))
private def wnaf7Tree_R_L_R_R : RankBst := (.node 29376 11 (.node 28771 1 (.node 28448 1 (.node 28321 11 (.node 28271 57 (.node 28263 10 (.node 28259 16 (.node 28257 21 (.node 28256 11 (.node 28255 59 .leaf .leaf) .leaf) (.node 28258 50 .leaf .leaf)) (.node 28261 17 (.node 28260 12 .leaf .leaf) (.node 28262 58 .leaf .leaf))) (.node 28267 18 (.node 28265 61 (.node 28264 11 .leaf .leaf) (.node 28266 9 .leaf .leaf)) (.node 28269 28 (.node 28268 59 .leaf .leaf) (.node 28270 16 .leaf .leaf)))) (.node 28313 27 (.node 28309 8 (.node 28274 21 (.node 28273 5 (.node 28272 45 .leaf .leaf) .leaf) (.node 28308 43 .leaf .leaf)) (.node 28311 40 (.node 28310 15 .leaf .leaf) (.node 28312 36 .leaf .leaf))) (.node 28317 12 (.node 28315 9 (.node 28314 30 .leaf .leaf) (.node 28316 48 .leaf .leaf)) (.node 28319 32 (.node 28318 22 .leaf .leaf) (.node 28320 42 .leaf .leaf))))) (.node 28377 12 (.node 28332 18 (.node 28326 17 (.node 28324 16 (.node 28323 14 (.node 28322 45 .leaf .leaf) .leaf) (.node 28325 12 .leaf .leaf)) (.node 28328 51 (.node 28327 29 .leaf .leaf) (.node 28330 61 .leaf .leaf))) (.node 28373 9 (.node 28336 11 (.node 28334 8 .leaf .leaf) (.node 28338 1 .leaf .leaf)) (.node 28375 51 (.node 28374 54 .leaf .leaf) (.node 28376 23 .leaf .leaf)))) (.node 28440 10 (.node 28382 58 (.node 28380 62 (.node 28379 59 (.node 28378 17 .leaf .leaf) .leaf) (.node 28381 60 .leaf .leaf)) (.node 28438 9 (.node 28383 22 .leaf .leaf) (.node 28439 37 .leaf .leaf))) (.node 28444 30 (.node 28442 12 (.node 28441 23 .leaf .leaf) (.node 28443 17 .leaf .leaf)) (.node 28446 1 (.node 28445 62 .leaf .leaf) (.node 28447 12 .leaf .leaf)))))) (.node 28644 49 (.node 28573 1 (.node 28511 1 (.node 28507 1 (.node 28505 63 (.node 28504 13 (.node 28503 55 .leaf .leaf) .leaf) (.node 28506 23 .leaf .leaf)) (.node 28509 1 (.node 28508 1 .leaf .leaf) (.node 28510 1 .leaf .leaf))) (.node 28569 13 (.node 28513 1 (.node 28512 1 .leaf .leaf) (.node 28568 38 .leaf .leaf)) (.node 28571 2 (.node 28570 63 .leaf .leaf) (.node 28572 1 .leaf .leaf)))) (.node 28636 45 (.node 28578 1 (.node 28576 1 (.node 28575 1 (.node 28574 1 .leaf .leaf) .leaf) (.node 28577 1 .leaf .leaf)) (.node 28634 11 (.node 28633 2 .leaf .leaf) (.node 28635 5 .leaf .leaf))) (.node 28640 9 (.node 28638 5 (.node 28637 41 .leaf .leaf) (.node 28639 11 .leaf .leaf)) (.node 28642 46 (.node 28641 7 .leaf .leaf) (.node 28643 39 .leaf .leaf))))) (.node 28700 34 (.node 28653 1 (.node 28649 1 (.node 28647 9 (.node 28646 16 (.node 28645 3 .leaf .leaf) .leaf) (.node 28648 14 .leaf .leaf)) (.node 28651 24 (.node 28650 1 .leaf .leaf) (.node 28652 10 .leaf .leaf))) (.node 28661 1 (.node 28657 1 (.node 28655 13 .leaf .leaf) (.node 28659 18 .leaf .leaf)) (.node 28698 12 (.node 28663 1 .leaf .leaf) (.node 28699 25 .leaf .leaf)))) (.node 28763 4 (.node 28705 50 (.node 28703 44 (.node 28702 53 (.node 28701 16 .leaf .leaf) .leaf) (.node 28704 47 .leaf .leaf)) (.node 28707 12 (.node 28706 1 .leaf .leaf) (.node 28708 1 .leaf .leaf))) (.node 28767 1 (.node 28765 15 (.node 28764 18 .leaf .leaf) (.node 28766 11 .leaf .leaf)) (.node 28769 1 (.node 28768 1 .leaf .leaf) (.node 28770 1 .leaf .leaf))))))) (.node 29163 1 (.node 28967 1 (.node 28896 40 (.node 28834 1 (.node 28830 15 (.node 28828 43 (.node 28773 1 (.node 28772 1 .leaf .leaf) .leaf) (.node 28829 8 .leaf .leaf)) (.node 28832 1 (.node 28831 21 .leaf .leaf) (.node 28833 1 .leaf .leaf))) (.node 28838 1 (.node 28836 1 (.node 28835 1 .leaf .leaf) (.node 28837 1 .leaf .leaf)) (.node 28894 8 (.node 28893 43 .leaf .leaf) (.node 28895 15 .leaf .leaf)))) (.node 28959 54 (.node 28901 1 (.node 28899 1 (.node 28898 1 (.node 28897 1 .leaf .leaf) .leaf) (.node 28900 1 .leaf .leaf)) (.node 28903 1 (.node 28902 1 .leaf .leaf) (.node 28958 9 .leaf .leaf))) (.node 28963 1 (.node 28961 23 (.node 28960 51 .leaf .leaf) (.node 28962 1 .leaf .leaf)) (.node 28965 1 (.node 28964 1 .leaf .leaf) (.node 28966 1 .leaf .leaf))))) (.node 29092 1 (.node 29030 1 (.node 29026 2 (.node 29024 37 (.node 29023 9 (.node 28968 1 .leaf .leaf) .leaf) (.node 29025 10 .leaf .leaf)) (.node 29028 1 (.node 29027 1 .leaf .leaf) (.node 29029 1 .leaf .leaf))) (.node 29088 55 (.node 29032 1 (.node 29031 1 .leaf .leaf) (.node 29033 1 .leaf .leaf)) (.node 29090 2 (.node 29089 2 .leaf .leaf) (.node 29091 2 .leaf .leaf)))) (.node 29155 2 (.node 29097 1 (.node 29095 1 (.node 29094 1 (.node 29093 1 .leaf .leaf) .leaf) (.node 29096 1 .leaf .leaf)) (.node 29153 38 (.node 29098 1 .leaf .leaf) (.node 29154 2 .leaf .leaf))) (.node 29159 1 (.node 29157 1 (.node 29156 2 .leaf .leaf) (.node 29158 1 .leaf .leaf)) (.node 29161 1 (.node 29160 1 .leaf .leaf) (.node 29162 1 .leaf .leaf)))))) (.node 29305 25 (.node 29288 5 (.node 29226 1 (.node 29222 1 (.node 29220 2 (.node 29219 2 (.node 29218 14 .leaf .leaf) .leaf) (.node 29221 2 .leaf .leaf)) (.node 29224 1 (.node 29223 1 .leaf .leaf) (.node 29225 1 .leaf .leaf))) (.node 29284 11 (.node 29228 1 (.node 29227 1 .leaf .leaf) (.node 29283 10 .leaf .leaf)) (.node 29286 45 (.node 29285 15 .leaf .leaf) (.node 29287 7 .leaf .leaf)))) (.node 29297 10 (.node 29293 56 (.node 29291 48 (.node 29290 9 (.node 29289 8 .leaf .leaf) .leaf) (.node 29292 46 .leaf .leaf)) (.node 29295 18 (.node 29294 49 .leaf .leaf) (.node 29296 16 .leaf .leaf))) (.node 29301 7 (.node 29299 43 (.node 29298 14 .leaf .leaf) (.node 29300 9 .leaf .leaf)) (.node 29303 51 (.node 29302 10 .leaf .leaf) (.node 29304 10 .leaf .leaf))))) (.node 29355 6 (.node 29314 1 (.node 29310 33 (.node 29308 47 (.node 29307 18 (.node 29306 20 .leaf .leaf) .leaf) (.node 29309 12 .leaf .leaf)) (.node 29312 1 (.node 29311 11 .leaf .leaf) (.node 29313 1 .leaf .leaf))) (.node 29351 9 (.node 29349 25 (.node 29348 12 .leaf .leaf) (.node 29350 15 .leaf .leaf)) (.node 29353 25 (.node 29352 53 .leaf .leaf) (.node 29354 11 .leaf .leaf)))) (.node 29364 16 (.node 29360 42 (.node 29358 56 (.node 29357 12 (.node 29356 24 .leaf .leaf) .leaf) (.node 29359 6 .leaf .leaf)) (.node 29362 1 (.node 29361 5 .leaf .leaf) (.node 29363 5 .leaf .leaf))) (.node 29368 34 (.node 29366 1 (.node 29365 1 .leaf .leaf) (.node 29367 5 .leaf .leaf)) (.node 29372 4 (.node 29370 1 .leaf .leaf) (.node 29374 1 .leaf .leaf)))))))) (.node 30072 2 (.node 29803 3 (.node 29553 1 (.node 29482 1 (.node 29420 50 (.node 29416 11 (.node 29414 18 (.node 29413 4 (.node 29378 1 .leaf .leaf) .leaf) (.node 29415 15 .leaf .leaf)) (.node 29418 25 (.node 29417 36 .leaf .leaf) (.node 29419 30 .leaf .leaf))) (.node 29478 19 (.node 29422 41 (.node 29421 1 .leaf .leaf) (.node 29423 1 .leaf .leaf)) (.node 29480 17 (.node 29479 9 .leaf .leaf) (.node 29481 57 .leaf .leaf)))) (.node 29545 46 (.node 29487 1 (.node 29485 1 (.node 29484 1 (.node 29483 1 .leaf .leaf) .leaf) (.node 29486 1 .leaf .leaf)) (.node 29543 9 (.node 29488 1 .leaf .leaf) (.node 29544 37 .leaf .leaf))) (.node 29549 1 (.node 29547 1 (.node 29546 3 .leaf .leaf) (.node 29548 1 .leaf .leaf)) (.node 29551 1 (.node 29550 1 .leaf .leaf) (.node 29552 1 .leaf .leaf))))) (.node 29678 1 (.node 29616 1 (.node 29612 1 (.node 29610 3 (.node 29609 37 (.node 29608 19 .leaf .leaf) .leaf) (.node 29611 2 .leaf .leaf)) (.node 29614 1 (.node 29613 1 .leaf .leaf) (.node 29615 1 .leaf .leaf))) (.node 29674 2 (.node 29618 1 (.node 29617 1 .leaf .leaf) (.node 29673 55 .leaf .leaf)) (.node 29676 2 (.node 29675 2 .leaf .leaf) (.node 29677 1 .leaf .leaf)))) (.node 29741 2 (.node 29683 1 (.node 29681 1 (.node 29680 1 (.node 29679 1 .leaf .leaf) .leaf) (.node 29682 1 .leaf .leaf)) (.node 29739 2 (.node 29738 3 .leaf .leaf) (.node 29740 2 .leaf .leaf))) (.node 29745 1 (.node 29743 1 (.node 29742 1 .leaf .leaf) (.node 29744 1 .leaf .leaf)) (.node 29747 1 (.node 29746 1 .leaf .leaf) (.node 29748 1 .leaf .leaf)))))) (.node 29945 7 (.node 29874 1 (.node 29812 1 (.node 29808 1 (.node 29806 2 (.node 29805 2 (.node 29804 2 .leaf .leaf) .leaf) (.node 29807 1 .leaf .leaf)) (.node 29810 1 (.node 29809 1 .leaf .leaf) (.node 29811 1 .leaf .leaf))) (.node 29870 2 (.node 29868 3 (.node 29813 1 .leaf .leaf) (.node 29869 2 .leaf .leaf)) (.node 29872 1 (.node 29871 2 .leaf .leaf) (.node 29873 1 .leaf .leaf)))) (.node 29937 17 (.node 29933 29 (.node 29877 1 (.node 29876 1 (.node 29875 1 .leaf .leaf) .leaf) (.node 29878 1 .leaf .leaf)) (.node 29935 51 (.node 29934 47 .leaf .leaf) (.node 29936 21 .leaf .leaf))) (.node 29941 4 (.node 29939 47 (.node 29938 13 .leaf .leaf) (.node 29940 26 .leaf .leaf)) (.node 29943 4 (.node 29942 4 .leaf .leaf) (.node 29944 13 .leaf .leaf))))) (.node 30001 5 (.node 29955 5 (.node 29950 3 (.node 29948 3 (.node 29947 4 (.node 29946 3 .leaf .leaf) .leaf) (.node 29949 5 .leaf .leaf)) (.node 29952 3 (.node 29951 4 .leaf .leaf) (.node 29953 4 .leaf .leaf))) (.node 29963 1 (.node 29959 3 (.node 29957 2 .leaf .leaf) (.node 29961 2 .leaf .leaf)) (.node 29999 23 (.node 29998 19 .leaf .leaf) (.node 30000 6 .leaf .leaf)))) (.node 30064 54 (.node 30006 3 (.node 30004 5 (.node 30003 5 (.node 30002 4 .leaf .leaf) .leaf) (.node 30005 4 .leaf .leaf)) (.node 30008 2 (.node 30007 3 .leaf .leaf) (.node 30063 14 .leaf .leaf))) (.node 30068 2 (.node 30066 3 (.node 30065 4 .leaf .leaf) (.node 30067 4 .leaf .leaf)) (.node 30070 4 (.node 30069 4 .leaf .leaf) (.node 30071 1 .leaf .leaf))))))) (.node 30518 3 (.node 30268 1 (.node 30197 1 (.node 30135 1 (.node 30131 2 (.node 30129 5 (.node 30128 8 (.node 30073 1 .leaf .leaf) .leaf) (.node 30130 4 .leaf .leaf)) (.node 30133 1 (.node 30132 1 .leaf .leaf) (.node 30134 1 .leaf .leaf))) (.node 30193 6 (.node 30137 1 (.node 30136 1 .leaf .leaf) (.node 30138 1 .leaf .leaf)) (.node 30195 2 (.node 30194 2 .leaf .leaf) (.node 30196 2 .leaf .leaf)))) (.node 30260 2 (.node 30202 1 (.node 30200 1 (.node 30199 1 (.node 30198 1 .leaf .leaf) .leaf) (.node 30201 1 .leaf .leaf)) (.node 30258 6 (.node 30203 1 .leaf .leaf) (.node 30259 2 .leaf .leaf))) (.node 30264 1 (.node 30262 1 (.node 30261 2 .leaf .leaf) (.node 30263 1 .leaf .leaf)) (.node 30266 1 (.node 30265 1 .leaf .leaf) (.node 30267 1 .leaf .leaf))))) (.node 30393 1 (.node 30331 1 (.node 30327 1 (.node 30325 2 (.node 30324 2 (.node 30323 3 .leaf .leaf) .leaf) (.node 30326 2 .leaf .leaf)) (.node 30329 1 (.node 30328 1 .leaf .leaf) (.node 30330 1 .leaf .leaf))) (.node 30389 2 (.node 30333 1 (.node 30332 1 .leaf .leaf) (.node 30388 3 .leaf .leaf)) (.node 30391 2 (.node 30390 2 .leaf .leaf) (.node 30392 1 .leaf .leaf)))) (.node 30456 2 (.node 30398 1 (.node 30396 1 (.node 30395 1 (.node 30394 1 .leaf .leaf) .leaf) (.node 30397 1 .leaf .leaf)) (.node 30454 2 (.node 30453 3 .leaf .leaf) (.node 30455 2 .leaf .leaf))) (.node 30460 1 (.node 30458 1 (.node 30457 1 .leaf .leaf) (.node 30459 1 .leaf .leaf)) (.node 30462 1 (.node 30461 1 .leaf .leaf) (.node 30463 1 .leaf .leaf)))))) (.node 30606 18 (.node 30589 8 (.node 30527 1 (.node 30523 1 (.node 30521 2 (.node 30520 2 (.node 30519 2 .leaf .leaf) .leaf) (.node 30522 1 .leaf .leaf)) (.node 30525 1 (.node 30524 1 .leaf .leaf) (.node 30526 1 .leaf .leaf))) (.node 30585 22 (.node 30583 10 (.node 30528 1 .leaf .leaf) (.node 30584 30 .leaf .leaf)) (.node 30587 17 (.node 30586 45 .leaf .leaf) (.node 30588 15 .leaf .leaf)))) (.node 30598 14 (.node 30594 32 (.node 30592 22 (.node 30591 12 (.node 30590 50 .leaf .leaf) .leaf) (.node 30593 20 .leaf .leaf)) (.node 30596 7 (.node 30595 11 .leaf .leaf) (.node 30597 45 .leaf .leaf))) (.node 30602 29 (.node 30600 48 (.node 30599 24 .leaf .leaf) (.node 30601 14 .leaf .leaf)) (.node 30604 7 (.node 30603 51 .leaf .leaf) (.node 30605 15 .leaf .leaf))))) (.node 30656 24 (.node 30648 36 (.node 30611 21 (.node 30609 18 (.node 30608 5 (.node 30607 18 .leaf .leaf) .leaf) (.node 30610 52 .leaf .leaf)) (.node 30613 10 (.node 30612 6 .leaf .leaf) (.node 30614 55 .leaf .leaf))) (.node 30652 7 (.node 30650 51 (.node 30649 42 .leaf .leaf) (.node 30651 11 .leaf .leaf)) (.node 30654 28 (.node 30653 20 .leaf .leaf) (.node 30655 50 .leaf .leaf)))) (.node 30664 26 (.node 30660 59 (.node 30658 56 (.node 30657 46 .leaf .leaf) (.node 30659 32 .leaf .leaf)) (.node 30662 21 (.node 30661 35 .leaf .leaf) (.node 30663 14 .leaf .leaf))) (.node 30668 16 (.node 30666 6 (.node 30665 24 .leaf .leaf) (.node 30667 19 .leaf .leaf)) (.node 30670 44 (.node 30669 56 .leaf .leaf) (.node 30671 30 .leaf .leaf)))))))))
private def wnaf7Tree_R_L_R : RankBst := (.node 28254 25 wnaf7Tree_R_L_R_L wnaf7Tree_R_L_R_R)
private def wnaf7Tree_R_L : RankBst := (.node 25971 2 wnaf7Tree_R_L_L wnaf7Tree_R_L_R)
private def wnaf7Tree_R_R_L_L : RankBst := (.node 31952 17 (.node 31263 1 (.node 30974 2 (.node 30778 26 (.node 30722 46 (.node 30714 42 (.node 30677 1 (.node 30675 16 (.node 30674 6 (.node 30673 47 .leaf .leaf) .leaf) (.node 30676 40 .leaf .leaf)) (.node 30679 1 (.node 30678 1 .leaf .leaf) (.node 30713 12 .leaf .leaf))) (.node 30718 8 (.node 30716 40 (.node 30715 10 .leaf .leaf) (.node 30717 17 .leaf .leaf)) (.node 30720 14 (.node 30719 11 .leaf .leaf) (.node 30721 48 .leaf .leaf)))) (.node 30731 1 (.node 30727 1 (.node 30725 13 (.node 30724 32 (.node 30723 5 .leaf .leaf) .leaf) (.node 30726 35 .leaf .leaf)) (.node 30729 9 (.node 30728 14 .leaf .leaf) (.node 30730 1 .leaf .leaf))) (.node 30737 2 (.node 30733 2 (.node 30732 29 .leaf .leaf) (.node 30735 1 .leaf .leaf)) (.node 30741 57 (.node 30739 1 .leaf .leaf) (.node 30743 1 .leaf .leaf))))) (.node 30849 1 (.node 30787 12 (.node 30783 17 (.node 30781 21 (.node 30780 51 (.node 30779 54 .leaf .leaf) .leaf) (.node 30782 53 .leaf .leaf)) (.node 30785 50 (.node 30784 8 .leaf .leaf) (.node 30786 1 .leaf .leaf))) (.node 30845 51 (.node 30843 19 (.node 30788 1 .leaf .leaf) (.node 30844 37 .leaf .leaf)) (.node 30847 1 (.node 30846 12 .leaf .leaf) (.node 30848 1 .leaf .leaf)))) (.node 30912 1 (.node 30908 9 (.node 30852 1 (.node 30851 1 (.node 30850 1 .leaf .leaf) .leaf) (.node 30853 1 .leaf .leaf)) (.node 30910 51 (.node 30909 54 .leaf .leaf) (.node 30911 2 .leaf .leaf))) (.node 30916 1 (.node 30914 1 (.node 30913 1 .leaf .leaf) (.node 30915 1 .leaf .leaf)) (.node 30918 1 (.node 30917 1 .leaf .leaf) (.node 30973 9 .leaf .leaf)))))) (.node 31170 2 (.node 31045 1 (.node 30983 1 (.node 30979 1 (.node 30977 1 (.node 30976 2 (.node 30975 2 .leaf .leaf) .leaf) (.node 30978 1 .leaf .leaf)) (.node 30981 1 (.node 30980 1 .leaf .leaf) (.node 30982 1 .leaf .leaf))) (.node 31041 2 (.node 31039 2 (.node 31038 55 .leaf .leaf) (.node 31040 2 .leaf .leaf)) (.node 31043 1 (.node 31042 1 .leaf .leaf) (.node 31044 1 .leaf .leaf)))) (.node 31108 1 (.node 31104 2 (.node 31048 1 (.node 31047 1 (.node 31046 1 .leaf .leaf) .leaf) (.node 31103 38 .leaf .leaf)) (.node 31106 2 (.node 31105 2 .leaf .leaf) (.node 31107 1 .leaf .leaf))) (.node 31112 1 (.node 31110 1 (.node 31109 1 .leaf .leaf) (.node 31111 1 .leaf .leaf)) (.node 31168 3 (.node 31113 1 .leaf .leaf) (.node 31169 2 .leaf .leaf))))) (.node 31241 3 (.node 31233 17 (.node 31175 1 (.node 31173 1 (.node 31172 1 (.node 31171 2 .leaf .leaf) .leaf) (.node 31174 1 .leaf .leaf)) (.node 31177 1 (.node 31176 1 .leaf .leaf) (.node 31178 1 .leaf .leaf))) (.node 31237 6 (.node 31235 20 (.node 31234 47 .leaf .leaf) (.node 31236 40 .leaf .leaf)) (.node 31239 3 (.node 31238 9 .leaf .leaf) (.node 31240 3 .leaf .leaf)))) (.node 31250 1 (.node 31246 3 (.node 31244 13 (.node 31243 4 (.node 31242 2 .leaf .leaf) .leaf) (.node 31245 2 .leaf .leaf)) (.node 31248 2 (.node 31247 2 .leaf .leaf) (.node 31249 1 .leaf .leaf))) (.node 31255 2 (.node 31252 3 (.node 31251 3 .leaf .leaf) (.node 31253 1 .leaf .leaf)) (.node 31259 3 (.node 31257 1 .leaf .leaf) (.node 31261 1 .leaf .leaf))))))) (.node 31689 1 (.node 31493 6 (.node 31368 2 (.node 31306 1 (.node 31302 4 (.node 31300 34 (.node 31299 23 (.node 31298 12 .leaf .leaf) .leaf) (.node 31301 57 .leaf .leaf)) (.node 31304 2 (.node 31303 2 .leaf .leaf) (.node 31305 3 .leaf .leaf))) (.node 31364 18 (.node 31308 1 (.node 31307 2 .leaf .leaf) (.node 31363 48 .leaf .leaf)) (.node 31366 2 (.node 31365 3 .leaf .leaf) (.node 31367 4 .leaf .leaf)))) (.node 31431 1 (.node 31373 1 (.node 31371 1 (.node 31370 2 (.node 31369 3 .leaf .leaf) .leaf) (.node 31372 2 .leaf .leaf)) (.node 31429 3 (.node 31428 8 .leaf .leaf) (.node 31430 1 .leaf .leaf))) (.node 31435 1 (.node 31433 1 (.node 31432 1 .leaf .leaf) (.node 31434 1 .leaf .leaf)) (.node 31437 1 (.node 31436 1 .leaf .leaf) (.node 31438 1 .leaf .leaf))))) (.node 31564 1 (.node 31502 1 (.node 31498 1 (.node 31496 1 (.node 31495 1 (.node 31494 1 .leaf .leaf) .leaf) (.node 31497 1 .leaf .leaf)) (.node 31500 1 (.node 31499 1 .leaf .leaf) (.node 31501 1 .leaf .leaf))) (.node 31560 1 (.node 31558 1 (.node 31503 1 .leaf .leaf) (.node 31559 1 .leaf .leaf)) (.node 31562 1 (.node 31561 1 .leaf .leaf) (.node 31563 1 .leaf .leaf)))) (.node 31627 1 (.node 31623 1 (.node 31567 1 (.node 31566 1 (.node 31565 1 .leaf .leaf) .leaf) (.node 31568 1 .leaf .leaf)) (.node 31625 1 (.node 31624 1 .leaf .leaf) (.node 31626 1 .leaf .leaf))) (.node 31631 1 (.node 31629 1 (.node 31628 1 .leaf .leaf) (.node 31630 1 .leaf .leaf)) (.node 31633 1 (.node 31632 1 .leaf .leaf) (.node 31688 1 .leaf .leaf)))))) (.node 31885 20 (.node 31760 1 (.node 31698 1 (.node 31694 1 (.node 31692 1 (.node 31691 1 (.node 31690 1 .leaf .leaf) .leaf) (.node 31693 1 .leaf .leaf)) (.node 31696 1 (.node 31695 1 .leaf .leaf) (.node 31697 1 .leaf .leaf))) (.node 31756 1 (.node 31754 1 (.node 31753 1 .leaf .leaf) (.node 31755 1 .leaf .leaf)) (.node 31758 1 (.node 31757 1 .leaf .leaf) (.node 31759 1 .leaf .leaf)))) (.node 31823 1 (.node 31819 1 (.node 31763 1 (.node 31762 1 (.node 31761 1 .leaf .leaf) .leaf) (.node 31818 1 .leaf .leaf)) (.node 31821 1 (.node 31820 1 .leaf .leaf) (.node 31822 1 .leaf .leaf))) (.node 31827 1 (.node 31825 1 (.node 31824 1 .leaf .leaf) (.node 31826 1 .leaf .leaf)) (.node 31883 34 (.node 31828 1 .leaf .leaf) (.node 31884 47 .leaf .leaf))))) (.node 31902 27 (.node 31894 49 (.node 31890 9 (.node 31888 49 (.node 31887 53 (.node 31886 45 .leaf .leaf) .leaf) (.node 31889 8 .leaf .leaf)) (.node 31892 22 (.node 31891 24 .leaf .leaf) (.node 31893 20 .leaf .leaf))) (.node 31898 11 (.node 31896 28 (.node 31895 7 .leaf .leaf) (.node 31897 57 .leaf .leaf)) (.node 31900 8 (.node 31899 9 .leaf .leaf) (.node 31901 24 .leaf .leaf)))) (.node 31911 8 (.node 31907 18 (.node 31905 15 (.node 31904 20 (.node 31903 15 .leaf .leaf) .leaf) (.node 31906 20 .leaf .leaf)) (.node 31909 7 (.node 31908 23 .leaf .leaf) (.node 31910 33 .leaf .leaf))) (.node 31948 7 (.node 31913 14 (.node 31912 45 .leaf .leaf) (.node 31914 19 .leaf .leaf)) (.node 31950 5 (.node 31949 18 .leaf .leaf) (.node 31951 11 .leaf .leaf)))))))) (.node 32598 41 (.node 32275 2 (.node 32079 54 (.node 31970 49 (.node 31961 11 (.node 31957 58 (.node 31955 14 (.node 31954 11 (.node 31953 20 .leaf .leaf) .leaf) (.node 31956 48 .leaf .leaf)) (.node 31959 14 (.node 31958 39 .leaf .leaf) (.node 31960 18 .leaf .leaf))) (.node 31965 24 (.node 31963 14 (.node 31962 21 .leaf .leaf) (.node 31964 24 .leaf .leaf)) (.node 31967 29 (.node 31966 41 .leaf .leaf) (.node 31968 2 .leaf .leaf)))) (.node 32017 17 (.node 32013 12 (.node 31976 11 (.node 31974 11 (.node 31972 2 .leaf .leaf) .leaf) (.node 31978 1 .leaf .leaf)) (.node 32015 10 (.node 32014 8 .leaf .leaf) (.node 32016 57 .leaf .leaf))) (.node 32021 48 (.node 32019 11 (.node 32018 44 .leaf .leaf) (.node 32020 26 .leaf .leaf)) (.node 32023 2 (.node 32022 12 .leaf .leaf) (.node 32078 26 .leaf .leaf))))) (.node 32150 1 (.node 32088 1 (.node 32084 6 (.node 32082 6 (.node 32081 57 (.node 32080 7 .leaf .leaf) .leaf) (.node 32083 17 .leaf .leaf)) (.node 32086 1 (.node 32085 2 .leaf .leaf) (.node 32087 12 .leaf .leaf))) (.node 32146 2 (.node 32144 37 (.node 32143 19 .leaf .leaf) (.node 32145 51 .leaf .leaf)) (.node 32148 1 (.node 32147 1 .leaf .leaf) (.node 32149 1 .leaf .leaf)))) (.node 32213 1 (.node 32209 2 (.node 32153 1 (.node 32152 1 (.node 32151 1 .leaf .leaf) .leaf) (.node 32208 10 .leaf .leaf)) (.node 32211 2 (.node 32210 2 .leaf .leaf) (.node 32212 1 .leaf .leaf))) (.node 32217 1 (.node 32215 1 (.node 32214 1 .leaf .leaf) (.node 32216 1 .leaf .leaf)) (.node 32273 38 (.node 32218 1 .leaf .leaf) (.node 32274 2 .leaf .leaf)))))) (.node 32471 2 (.node 32346 1 (.node 32338 38 (.node 32280 1 (.node 32278 1 (.node 32277 1 (.node 32276 2 .leaf .leaf) .leaf) (.node 32279 1 .leaf .leaf)) (.node 32282 1 (.node 32281 1 .leaf .leaf) (.node 32283 1 .leaf .leaf))) (.node 32342 1 (.node 32340 2 (.node 32339 2 .leaf .leaf) (.node 32341 2 .leaf .leaf)) (.node 32344 1 (.node 32343 1 .leaf .leaf) (.node 32345 1 .leaf .leaf)))) (.node 32409 1 (.node 32405 2 (.node 32403 3 (.node 32348 1 (.node 32347 1 .leaf .leaf) .leaf) (.node 32404 2 .leaf .leaf)) (.node 32407 1 (.node 32406 2 .leaf .leaf) (.node 32408 1 .leaf .leaf))) (.node 32413 1 (.node 32411 1 (.node 32410 1 .leaf .leaf) (.node 32412 1 .leaf .leaf)) (.node 32469 2 (.node 32468 3 .leaf .leaf) (.node 32470 2 .leaf .leaf))))) (.node 32542 46 (.node 32534 11 (.node 32476 1 (.node 32474 1 (.node 32473 1 (.node 32472 1 .leaf .leaf) .leaf) (.node 32475 1 .leaf .leaf)) (.node 32478 1 (.node 32477 1 .leaf .leaf) (.node 32533 5 .leaf .leaf))) (.node 32538 13 (.node 32536 9 (.node 32535 39 .leaf .leaf) (.node 32537 24 .leaf .leaf)) (.node 32540 33 (.node 32539 18 .leaf .leaf) (.node 32541 31 .leaf .leaf)))) (.node 32551 22 (.node 32547 28 (.node 32545 13 (.node 32544 13 (.node 32543 15 .leaf .leaf) .leaf) (.node 32546 52 .leaf .leaf)) (.node 32549 43 (.node 32548 14 .leaf .leaf) (.node 32550 9 .leaf .leaf))) (.node 32557 18 (.node 32553 34 (.node 32552 46 .leaf .leaf) (.node 32555 49 .leaf .leaf)) (.node 32561 11 (.node 32559 12 .leaf .leaf) (.node 32563 14 .leaf .leaf))))))) (.node 32990 10 (.node 32794 8 (.node 32669 47 (.node 32607 46 (.node 32603 5 (.node 32601 45 (.node 32600 15 (.node 32599 3 .leaf .leaf) .leaf) (.node 32602 17 .leaf .leaf)) (.node 32605 14 (.node 32604 11 .leaf .leaf) (.node 32606 48 .leaf .leaf))) (.node 32665 34 (.node 32663 7 (.node 32608 10 .leaf .leaf) (.node 32664 42 .leaf .leaf)) (.node 32667 7 (.node 32666 16 .leaf .leaf) (.node 32668 44 .leaf .leaf)))) (.node 32732 7 (.node 32728 7 (.node 32672 46 (.node 32671 12 (.node 32670 14 .leaf .leaf) .leaf) (.node 32673 20 .leaf .leaf)) (.node 32730 5 (.node 32729 42 .leaf .leaf) (.node 32731 40 .leaf .leaf))) (.node 32736 12 (.node 32734 6 (.node 32733 8 .leaf .leaf) (.node 32735 14 .leaf .leaf)) (.node 32738 39 (.node 32737 46 .leaf .leaf) (.node 32793 43 .leaf .leaf))))) (.node 32865 9 (.node 32803 22 (.node 32799 12 (.node 32797 53 (.node 32796 21 (.node 32795 15 .leaf .leaf) .leaf) (.node 32798 27 .leaf .leaf)) (.node 32801 48 (.node 32800 50 .leaf .leaf) (.node 32802 12 .leaf .leaf))) (.node 32861 40 (.node 32859 8 (.node 32858 43 .leaf .leaf) (.node 32860 15 .leaf .leaf)) (.node 32863 27 (.node 32862 36 .leaf .leaf) (.node 32864 30 .leaf .leaf)))) (.node 32928 1 (.node 32924 54 (.node 32868 1 (.node 32867 12 (.node 32866 1 .leaf .leaf) .leaf) (.node 32923 9 .leaf .leaf)) (.node 32926 23 (.node 32925 51 .leaf .leaf) (.node 32927 1 .leaf .leaf))) (.node 32932 1 (.node 32930 1 (.node 32929 1 .leaf .leaf) (.node 32931 1 .leaf .leaf)) (.node 32988 9 (.node 32933 1 .leaf .leaf) (.node 32989 37 .leaf .leaf)))))) (.node 33186 28 (.node 33061 1 (.node 33053 55 (.node 32995 1 (.node 32993 1 (.node 32992 1 (.node 32991 23 .leaf .leaf) .leaf) (.node 32994 1 .leaf .leaf)) (.node 32997 1 (.node 32996 1 .leaf .leaf) (.node 32998 1 .leaf .leaf))) (.node 33057 1 (.node 33055 63 (.node 33054 13 .leaf .leaf) (.node 33056 23 .leaf .leaf)) (.node 33059 1 (.node 33058 1 .leaf .leaf) (.node 33060 1 .leaf .leaf)))) (.node 33124 1 (.node 33120 63 (.node 33118 38 (.node 33063 1 (.node 33062 1 .leaf .leaf) .leaf) (.node 33119 13 .leaf .leaf)) (.node 33122 1 (.node 33121 2 .leaf .leaf) (.node 33123 1 .leaf .leaf))) (.node 33128 1 (.node 33126 1 (.node 33125 1 .leaf .leaf) (.node 33127 1 .leaf .leaf)) (.node 33184 11 (.node 33183 39 .leaf .leaf) (.node 33185 15 .leaf .leaf))))) (.node 33203 34 (.node 33195 13 (.node 33191 48 (.node 33189 18 (.node 33188 13 (.node 33187 24 .leaf .leaf) .leaf) (.node 33190 14 .leaf .leaf)) (.node 33193 8 (.node 33192 46 .leaf .leaf) (.node 33194 30 .leaf .leaf))) (.node 33199 24 (.node 33197 10 (.node 33196 52 .leaf .leaf) (.node 33198 50 .leaf .leaf)) (.node 33201 22 (.node 33200 9 .leaf .leaf) (.node 33202 10 .leaf .leaf)))) (.node 33212 21 (.node 33208 23 (.node 33206 20 (.node 33205 5 (.node 33204 20 .leaf .leaf) .leaf) (.node 33207 7 .leaf .leaf)) (.node 33210 16 (.node 33209 7 .leaf .leaf) (.node 33211 11 .leaf .leaf))) (.node 33249 3 (.node 33214 55 (.node 33213 5 .leaf .leaf) (.node 33248 41 .leaf .leaf)) (.node 33251 45 (.node 33250 15 .leaf .leaf) (.node 33252 17 .leaf .leaf)))))))))
private def wnaf7Tree_R_R_L_R : RankBst := (.node 34425 1 (.node 33710 1 (.node 33387 41 (.node 33320 16 (.node 33270 49 (.node 33262 21 (.node 33258 10 (.node 33256 48 (.node 33255 14 (.node 33254 11 .leaf .leaf) .leaf) (.node 33257 46 .leaf .leaf)) (.node 33260 23 (.node 33259 8 .leaf .leaf) (.node 33261 35 .leaf .leaf))) (.node 33266 14 (.node 33264 24 (.node 33263 14 .leaf .leaf) (.node 33265 12 .leaf .leaf)) (.node 33268 10 (.node 33267 29 .leaf .leaf) (.node 33269 44 .leaf .leaf)))) (.node 33279 10 (.node 33275 16 (.node 33273 47 (.node 33272 18 (.node 33271 10 .leaf .leaf) .leaf) (.node 33274 16 .leaf .leaf)) (.node 33277 45 (.node 33276 40 .leaf .leaf) (.node 33278 50 .leaf .leaf))) (.node 33316 21 (.node 33314 18 (.node 33313 31 .leaf .leaf) (.node 33315 51 .leaf .leaf)) (.node 33318 25 (.node 33317 8 .leaf .leaf) (.node 33319 30 .leaf .leaf))))) (.node 33337 2 (.node 33329 6 (.node 33325 5 (.node 33323 56 (.node 33322 22 (.node 33321 6 .leaf .leaf) .leaf) (.node 33324 8 .leaf .leaf)) (.node 33327 5 (.node 33326 52 .leaf .leaf) (.node 33328 50 .leaf .leaf))) (.node 33333 2 (.node 33331 14 (.node 33330 4 .leaf .leaf) (.node 33332 6 .leaf .leaf)) (.node 33335 61 (.node 33334 2 .leaf .leaf) (.node 33336 2 .leaf .leaf)))) (.node 33379 8 (.node 33342 3 (.node 33340 2 (.node 33339 3 (.node 33338 3 .leaf .leaf) .leaf) (.node 33341 5 .leaf .leaf)) (.node 33344 1 (.node 33343 1 .leaf .leaf) (.node 33378 43 .leaf .leaf))) (.node 33383 27 (.node 33381 57 (.node 33380 51 .leaf .leaf) (.node 33382 36 .leaf .leaf)) (.node 33385 45 (.node 33384 20 .leaf .leaf) (.node 33386 48 .leaf .leaf)))))) (.node 33514 1 (.node 33443 43 (.node 33396 1 (.node 33392 1 (.node 33390 2 (.node 33389 8 (.node 33388 2 .leaf .leaf) .leaf) (.node 33391 2 .leaf .leaf)) (.node 33394 16 (.node 33393 2 .leaf .leaf) (.node 33395 1 .leaf .leaf))) (.node 33402 2 (.node 33398 2 (.node 33397 3 .leaf .leaf) (.node 33400 1 .leaf .leaf)) (.node 33406 2 (.node 33404 1 .leaf .leaf) (.node 33408 1 .leaf .leaf)))) (.node 33452 58 (.node 33448 10 (.node 33446 6 (.node 33445 15 (.node 33444 18 .leaf .leaf) .leaf) (.node 33447 36 .leaf .leaf)) (.node 33450 2 (.node 33449 30 .leaf .leaf) (.node 33451 1 .leaf .leaf))) (.node 33510 51 (.node 33508 55 (.node 33453 1 .leaf .leaf) (.node 33509 54 .leaf .leaf)) (.node 33512 1 (.node 33511 2 .leaf .leaf) (.node 33513 1 .leaf .leaf))))) (.node 33639 2 (.node 33577 1 (.node 33573 38 (.node 33517 1 (.node 33516 1 (.node 33515 1 .leaf .leaf) .leaf) (.node 33518 1 .leaf .leaf)) (.node 33575 2 (.node 33574 2 .leaf .leaf) (.node 33576 2 .leaf .leaf))) (.node 33581 1 (.node 33579 1 (.node 33578 1 .leaf .leaf) (.node 33580 1 .leaf .leaf)) (.node 33583 1 (.node 33582 1 .leaf .leaf) (.node 33638 55 .leaf .leaf)))) (.node 33648 1 (.node 33644 1 (.node 33642 1 (.node 33641 2 (.node 33640 2 .leaf .leaf) .leaf) (.node 33643 1 .leaf .leaf)) (.node 33646 1 (.node 33645 1 .leaf .leaf) (.node 33647 1 .leaf .leaf))) (.node 33706 2 (.node 33704 2 (.node 33703 3 .leaf .leaf) (.node 33705 2 .leaf .leaf)) (.node 33708 1 (.node 33707 1 .leaf .leaf) (.node 33709 1 .leaf .leaf))))))) (.node 34033 1 (.node 33852 4 (.node 33835 20 (.node 33773 1 (.node 33769 2 (.node 33713 1 (.node 33712 1 (.node 33711 1 .leaf .leaf) .leaf) (.node 33768 3 .leaf .leaf)) (.node 33771 2 (.node 33770 2 .leaf .leaf) (.node 33772 1 .leaf .leaf))) (.node 33777 1 (.node 33775 1 (.node 33774 1 .leaf .leaf) (.node 33776 1 .leaf .leaf)) (.node 33833 22 (.node 33778 1 .leaf .leaf) (.node 33834 8 .leaf .leaf)))) (.node 33844 49 (.node 33840 10 (.node 33838 15 (.node 33837 14 (.node 33836 45 .leaf .leaf) .leaf) (.node 33839 18 .leaf .leaf)) (.node 33842 46 (.node 33841 7 .leaf .leaf) (.node 33843 14 .leaf .leaf))) (.node 33848 3 (.node 33846 3 (.node 33845 7 .leaf .leaf) (.node 33847 5 .leaf .leaf)) (.node 33850 1 (.node 33849 1 .leaf .leaf) (.node 33851 4 .leaf .leaf))))) (.node 33908 1 (.node 33900 51 (.node 33861 1 (.node 33857 1 (.node 33855 3 (.node 33853 1 .leaf .leaf) .leaf) (.node 33859 3 .leaf .leaf)) (.node 33898 17 (.node 33863 1 .leaf .leaf) (.node 33899 11 .leaf .leaf))) (.node 33904 3 (.node 33902 53 (.node 33901 21 .leaf .leaf) (.node 33903 44 .leaf .leaf)) (.node 33906 1 (.node 33905 3 .leaf .leaf) (.node 33907 2 .leaf .leaf)))) (.node 33971 1 (.node 33967 17 (.node 33965 51 (.node 33964 18 (.node 33963 12 .leaf .leaf) .leaf) (.node 33966 40 .leaf .leaf)) (.node 33969 11 (.node 33968 2 .leaf .leaf) (.node 33970 3 .leaf .leaf))) (.node 34029 8 (.node 33973 1 (.node 33972 2 .leaf .leaf) (.node 34028 24 .leaf .leaf)) (.node 34031 1 (.node 34030 1 .leaf .leaf) (.node 34032 1 .leaf .leaf)))))) (.node 34229 1 (.node 34158 1 (.node 34096 1 (.node 34038 1 (.node 34036 1 (.node 34035 1 (.node 34034 1 .leaf .leaf) .leaf) (.node 34037 1 .leaf .leaf)) (.node 34094 1 (.node 34093 38 .leaf .leaf) (.node 34095 1 .leaf .leaf))) (.node 34100 1 (.node 34098 1 (.node 34097 1 .leaf .leaf) (.node 34099 1 .leaf .leaf)) (.node 34102 1 (.node 34101 1 .leaf .leaf) (.node 34103 1 .leaf .leaf)))) (.node 34167 1 (.node 34163 1 (.node 34161 1 (.node 34160 1 (.node 34159 1 .leaf .leaf) .leaf) (.node 34162 1 .leaf .leaf)) (.node 34165 1 (.node 34164 1 .leaf .leaf) (.node 34166 1 .leaf .leaf))) (.node 34225 1 (.node 34223 1 (.node 34168 1 .leaf .leaf) (.node 34224 1 .leaf .leaf)) (.node 34227 1 (.node 34226 1 .leaf .leaf) (.node 34228 1 .leaf .leaf))))) (.node 34354 1 (.node 34292 1 (.node 34288 1 (.node 34232 1 (.node 34231 1 (.node 34230 1 .leaf .leaf) .leaf) (.node 34233 1 .leaf .leaf)) (.node 34290 1 (.node 34289 1 .leaf .leaf) (.node 34291 1 .leaf .leaf))) (.node 34296 1 (.node 34294 1 (.node 34293 1 .leaf .leaf) (.node 34295 1 .leaf .leaf)) (.node 34298 1 (.node 34297 1 .leaf .leaf) (.node 34353 1 .leaf .leaf)))) (.node 34363 1 (.node 34359 1 (.node 34357 1 (.node 34356 1 (.node 34355 1 .leaf .leaf) .leaf) (.node 34358 1 .leaf .leaf)) (.node 34361 1 (.node 34360 1 .leaf .leaf) (.node 34362 1 .leaf .leaf))) (.node 34421 1 (.node 34419 1 (.node 34418 1 .leaf .leaf) (.node 34420 1 .leaf .leaf)) (.node 34423 1 (.node 34422 1 .leaf .leaf) (.node 34424 1 .leaf .leaf)))))))) (.node 35011 1 (.node 34619 4 (.node 34513 1 (.node 34496 3 (.node 34488 5 (.node 34484 18 (.node 34428 1 (.node 34427 1 (.node 34426 1 .leaf .leaf) .leaf) (.node 34483 15 .leaf .leaf)) (.node 34486 10 (.node 34485 8 .leaf .leaf) (.node 34487 22 .leaf .leaf))) (.node 34492 4 (.node 34490 5 (.node 34489 7 .leaf .leaf) (.node 34491 5 .leaf .leaf)) (.node 34494 4 (.node 34493 4 .leaf .leaf) (.node 34495 59 .leaf .leaf)))) (.node 34505 3 (.node 34501 4 (.node 34499 4 (.node 34498 3 (.node 34497 4 .leaf .leaf) .leaf) (.node 34500 3 .leaf .leaf)) (.node 34503 3 (.node 34502 4 .leaf .leaf) (.node 34504 2 .leaf .leaf))) (.node 34509 3 (.node 34507 2 (.node 34506 5 .leaf .leaf) (.node 34508 2 .leaf .leaf)) (.node 34511 2 (.node 34510 2 .leaf .leaf) (.node 34512 1 .leaf .leaf))))) (.node 34563 2 (.node 34555 3 (.node 34551 11 (.node 34549 13 (.node 34548 24 (.node 34514 1 .leaf .leaf) .leaf) (.node 34550 34 .leaf .leaf)) (.node 34553 4 (.node 34552 53 .leaf .leaf) (.node 34554 3 .leaf .leaf))) (.node 34559 3 (.node 34557 2 (.node 34556 3 .leaf .leaf) (.node 34558 2 .leaf .leaf)) (.node 34561 3 (.node 34560 2 .leaf .leaf) (.node 34562 4 .leaf .leaf)))) (.node 34576 1 (.node 34568 1 (.node 34566 2 (.node 34565 1 (.node 34564 1 .leaf .leaf) .leaf) (.node 34567 3 .leaf .leaf)) (.node 34572 1 (.node 34570 3 .leaf .leaf) (.node 34574 2 .leaf .leaf))) (.node 34615 4 (.node 34613 48 (.node 34578 1 .leaf .leaf) (.node 34614 7 .leaf .leaf)) (.node 34617 4 (.node 34616 5 .leaf .leaf) (.node 34618 2 .leaf .leaf)))))) (.node 34815 1 (.node 34744 5 (.node 34682 1 (.node 34678 24 (.node 34622 2 (.node 34621 1 (.node 34620 3 .leaf .leaf) .leaf) (.node 34623 1 .leaf .leaf)) (.node 34680 4 (.node 34679 5 .leaf .leaf) (.node 34681 2 .leaf .leaf))) (.node 34686 1 (.node 34684 1 (.node 34683 1 .leaf .leaf) (.node 34685 1 .leaf .leaf)) (.node 34688 1 (.node 34687 1 .leaf .leaf) (.node 34743 19 .leaf .leaf)))) (.node 34753 1 (.node 34749 1 (.node 34747 1 (.node 34746 2 (.node 34745 3 .leaf .leaf) .leaf) (.node 34748 1 .leaf .leaf)) (.node 34751 1 (.node 34750 1 .leaf .leaf) (.node 34752 1 .leaf .leaf))) (.node 34811 2 (.node 34809 2 (.node 34808 4 .leaf .leaf) (.node 34810 2 .leaf .leaf)) (.node 34813 1 (.node 34812 1 .leaf .leaf) (.node 34814 1 .leaf .leaf))))) (.node 34940 2 (.node 34878 1 (.node 34874 2 (.node 34818 1 (.node 34817 1 (.node 34816 1 .leaf .leaf) .leaf) (.node 34873 2 .leaf .leaf)) (.node 34876 2 (.node 34875 2 .leaf .leaf) (.node 34877 1 .leaf .leaf))) (.node 34882 1 (.node 34880 1 (.node 34879 1 .leaf .leaf) (.node 34881 1 .leaf .leaf)) (.node 34938 2 (.node 34883 1 .leaf .leaf) (.node 34939 2 .leaf .leaf)))) (.node 35003 2 (.node 34945 1 (.node 34943 1 (.node 34942 1 (.node 34941 2 .leaf .leaf) .leaf) (.node 34944 1 .leaf .leaf)) (.node 34947 1 (.node 34946 1 .leaf .leaf) (.node 34948 1 .leaf .leaf))) (.node 35007 1 (.node 35005 2 (.node 35004 2 .leaf .leaf) (.node 35006 2 .leaf .leaf)) (.node 35009 1 (.node 35008 1 .leaf .leaf) (.node 35010 1 .leaf .leaf))))))) (.node 35265 34 (.node 35153 15 (.node 35136 28 (.node 35074 1 (.node 35070 2 (.node 35068 2 (.node 35013 1 (.node 35012 1 .leaf .leaf) .leaf) (.node 35069 2 .leaf .leaf)) (.node 35072 1 (.node 35071 2 .leaf .leaf) (.node 35073 1 .leaf .leaf))) (.node 35078 1 (.node 35076 1 (.node 35075 1 .leaf .leaf) (.node 35077 1 .leaf .leaf)) (.node 35134 16 (.node 35133 44 .leaf .leaf) (.node 35135 10 .leaf .leaf)))) (.node 35145 13 (.node 35141 31 (.node 35139 52 (.node 35138 49 (.node 35137 41 .leaf .leaf) .leaf) (.node 35140 26 .leaf .leaf)) (.node 35143 39 (.node 35142 22 .leaf .leaf) (.node 35144 13 .leaf .leaf))) (.node 35149 43 (.node 35147 18 (.node 35146 11 .leaf .leaf) (.node 35148 10 .leaf .leaf)) (.node 35151 24 (.node 35150 29 .leaf .leaf) (.node 35152 46 .leaf .leaf))))) (.node 35209 8 (.node 35201 45 (.node 35163 1 (.node 35159 64 (.node 35157 18 (.node 35155 61 .leaf .leaf) .leaf) (.node 35161 1 .leaf .leaf)) (.node 35199 47 (.node 35198 41 .leaf .leaf) (.node 35200 15 .leaf .leaf))) (.node 35205 14 (.node 35203 25 (.node 35202 36 .leaf .leaf) (.node 35204 23 .leaf .leaf)) (.node 35207 46 (.node 35206 43 .leaf .leaf) (.node 35208 10 .leaf .leaf)))) (.node 35218 1 (.node 35214 1 (.node 35212 21 (.node 35211 52 (.node 35210 23 .leaf .leaf) .leaf) (.node 35213 14 .leaf .leaf)) (.node 35216 14 (.node 35215 1 .leaf .leaf) (.node 35217 29 .leaf .leaf))) (.node 35226 1 (.node 35222 1 (.node 35220 49 .leaf .leaf) (.node 35224 16 .leaf .leaf)) (.node 35263 7 (.node 35228 1 .leaf .leaf) (.node 35264 42 .leaf .leaf)))))) (.node 35809 52 (.node 35792 46 (.node 35784 35 (.node 35330 15 (.node 35328 19 (.node 35267 7 (.node 35266 16 .leaf .leaf) .leaf) (.node 35329 18 .leaf .leaf)) (.node 35458 55 (.node 35393 9 .leaf .leaf) (.node 35783 8 .leaf .leaf))) (.node 35788 13 (.node 35786 45 (.node 35785 44 .leaf .leaf) (.node 35787 41 .leaf .leaf)) (.node 35790 50 (.node 35789 16 .leaf .leaf) (.node 35791 7 .leaf .leaf)))) (.node 35801 41 (.node 35797 28 (.node 35795 47 (.node 35794 13 (.node 35793 10 .leaf .leaf) .leaf) (.node 35796 6 .leaf .leaf)) (.node 35799 19 (.node 35798 11 .leaf .leaf) (.node 35800 9 .leaf .leaf))) (.node 35805 49 (.node 35803 15 (.node 35802 27 .leaf .leaf) (.node 35804 20 .leaf .leaf)) (.node 35807 42 (.node 35806 9 .leaf .leaf) (.node 35808 23 .leaf .leaf))))) (.node 35859 49 (.node 35851 45 (.node 35814 55 (.node 35812 21 (.node 35811 45 (.node 35810 16 .leaf .leaf) .leaf) (.node 35813 26 .leaf .leaf)) (.node 35849 11 (.node 35848 2 .leaf .leaf) (.node 35850 5 .leaf .leaf))) (.node 35855 9 (.node 35853 5 (.node 35852 41 .leaf .leaf) (.node 35854 11 .leaf .leaf)) (.node 35857 46 (.node 35856 7 .leaf .leaf) (.node 35858 39 .leaf .leaf)))) (.node 35867 10 (.node 35863 14 (.node 35861 16 (.node 35860 3 .leaf .leaf) (.node 35862 9 .leaf .leaf)) (.node 35865 9 (.node 35864 7 .leaf .leaf) (.node 35866 24 .leaf .leaf))) (.node 35871 20 (.node 35869 10 (.node 35868 15 .leaf .leaf) (.node 35870 13 .leaf .leaf)) (.node 35873 47 (.node 35872 42 .leaf .leaf) (.node 35874 18 .leaf .leaf)))))))))
private def wnaf7Tree_R_R_L : RankBst := (.node 33253 5 wnaf7Tree_R_R_L_L wnaf7Tree_R_R_L_R)
private def wnaf7Tree_R_R_R_L : RankBst := (.node 37473 19 (.node 36500 15 (.node 36177 1 (.node 35981 11 (.node 35925 42 (.node 35917 53 (.node 35913 12 (.node 35878 33 (.node 35877 26 (.node 35876 45 .leaf .leaf) .leaf) (.node 35879 4 .leaf .leaf)) (.node 35915 34 (.node 35914 25 .leaf .leaf) (.node 35916 16 .leaf .leaf))) (.node 35921 24 (.node 35919 47 (.node 35918 44 .leaf .leaf) (.node 35920 50 .leaf .leaf)) (.node 35923 20 (.node 35922 12 .leaf .leaf) (.node 35924 49 .leaf .leaf)))) (.node 35935 49 (.node 35930 9 (.node 35928 31 (.node 35927 45 (.node 35926 52 .leaf .leaf) .leaf) (.node 35929 16 .leaf .leaf)) (.node 35932 7 (.node 35931 53 .leaf .leaf) (.node 35933 34 .leaf .leaf))) (.node 35943 1 (.node 35939 8 (.node 35937 54 .leaf .leaf) (.node 35941 11 .leaf .leaf)) (.node 35979 18 (.node 35978 4 .leaf .leaf) (.node 35980 15 .leaf .leaf))))) (.node 36052 12 (.node 36044 8 (.node 35986 48 (.node 35984 30 (.node 35983 25 (.node 35982 36 .leaf .leaf) .leaf) (.node 35985 50 .leaf .leaf)) (.node 35988 11 (.node 35987 41 .leaf .leaf) (.node 36043 43 .leaf .leaf))) (.node 36048 27 (.node 36046 21 (.node 36045 15 .leaf .leaf) (.node 36047 53 .leaf .leaf)) (.node 36050 50 (.node 36049 12 .leaf .leaf) (.node 36051 1 .leaf .leaf)))) (.node 36115 1 (.node 36111 40 (.node 36109 8 (.node 36108 43 (.node 36053 1 .leaf .leaf) .leaf) (.node 36110 15 .leaf .leaf)) (.node 36113 1 (.node 36112 1 .leaf .leaf) (.node 36114 1 .leaf .leaf))) (.node 36173 9 (.node 36117 1 (.node 36116 1 .leaf .leaf) (.node 36118 1 .leaf .leaf)) (.node 36175 51 (.node 36174 54 .leaf .leaf) (.node 36176 23 .leaf .leaf)))))) (.node 36373 1 (.node 36248 1 (.node 36240 10 (.node 36182 1 (.node 36180 1 (.node 36179 1 (.node 36178 1 .leaf .leaf) .leaf) (.node 36181 1 .leaf .leaf)) (.node 36238 9 (.node 36183 1 .leaf .leaf) (.node 36239 37 .leaf .leaf))) (.node 36244 1 (.node 36242 1 (.node 36241 2 .leaf .leaf) (.node 36243 1 .leaf .leaf)) (.node 36246 1 (.node 36245 1 .leaf .leaf) (.node 36247 1 .leaf .leaf)))) (.node 36311 1 (.node 36307 1 (.node 36305 2 (.node 36304 2 (.node 36303 55 .leaf .leaf) .leaf) (.node 36306 2 .leaf .leaf)) (.node 36309 1 (.node 36308 1 .leaf .leaf) (.node 36310 1 .leaf .leaf))) (.node 36369 2 (.node 36313 1 (.node 36312 1 .leaf .leaf) (.node 36368 38 .leaf .leaf)) (.node 36371 2 (.node 36370 2 .leaf .leaf) (.node 36372 1 .leaf .leaf))))) (.node 36444 2 (.node 36436 9 (.node 36378 1 (.node 36376 1 (.node 36375 1 (.node 36374 1 .leaf .leaf) .leaf) (.node 36377 1 .leaf .leaf)) (.node 36434 11 (.node 36433 27 .leaf .leaf) (.node 36435 10 .leaf .leaf))) (.node 36440 33 (.node 36438 49 (.node 36437 22 .leaf .leaf) (.node 36439 52 .leaf .leaf)) (.node 36442 2 (.node 36441 9 .leaf .leaf) (.node 36443 56 .leaf .leaf)))) (.node 36453 1 (.node 36449 1 (.node 36447 2 (.node 36446 3 (.node 36445 13 .leaf .leaf) .leaf) (.node 36448 1 .leaf .leaf)) (.node 36451 3 (.node 36450 2 .leaf .leaf) (.node 36452 1 .leaf .leaf))) (.node 36461 1 (.node 36457 1 (.node 36455 2 .leaf .leaf) (.node 36459 3 .leaf .leaf)) (.node 36498 12 (.node 36463 1 .leaf .leaf) (.node 36499 47 .leaf .leaf))))))) (.node 37150 15 (.node 37083 8 (.node 36517 2 (.node 36509 2 (.node 36505 2 (.node 36503 25 (.node 36502 17 (.node 36501 57 .leaf .leaf) .leaf) (.node 36504 2 .leaf .leaf)) (.node 36507 2 (.node 36506 1 .leaf .leaf) (.node 36508 1 .leaf .leaf))) (.node 36513 2 (.node 36511 3 (.node 36510 1 .leaf .leaf) (.node 36512 1 .leaf .leaf)) (.node 36515 1 (.node 36514 1 .leaf .leaf) (.node 36516 1 .leaf .leaf)))) (.node 36565 2 (.node 36526 1 (.node 36522 1 (.node 36520 1 (.node 36518 1 .leaf .leaf) .leaf) (.node 36524 1 .leaf .leaf)) (.node 36563 29 (.node 36528 1 .leaf .leaf) (.node 36564 7 .leaf .leaf))) (.node 36629 5 (.node 36567 2 (.node 36566 5 .leaf .leaf) (.node 36628 60 .leaf .leaf)) (.node 36693 36 (.node 36630 1 .leaf .leaf) (.node 36758 1 .leaf .leaf))))) (.node 37100 19 (.node 37092 10 (.node 37088 8 (.node 37086 9 (.node 37085 44 (.node 37084 6 .leaf .leaf) .leaf) (.node 37087 17 .leaf .leaf)) (.node 37090 4 (.node 37089 6 .leaf .leaf) (.node 37091 48 .leaf .leaf))) (.node 37096 16 (.node 37094 13 (.node 37093 10 .leaf .leaf) (.node 37095 47 .leaf .leaf)) (.node 37098 4 (.node 37097 9 .leaf .leaf) (.node 37099 19 .leaf .leaf)))) (.node 37109 16 (.node 37105 13 (.node 37103 32 (.node 37102 10 (.node 37101 22 .leaf .leaf) .leaf) (.node 37104 44 .leaf .leaf)) (.node 37107 54 (.node 37106 3 .leaf .leaf) (.node 37108 47 .leaf .leaf))) (.node 37113 33 (.node 37111 57 (.node 37110 16 .leaf .leaf) (.node 37112 6 .leaf .leaf)) (.node 37148 10 (.node 37114 38 .leaf .leaf) (.node 37149 11 .leaf .leaf)))))) (.node 37223 56 (.node 37167 10 (.node 37159 49 (.node 37155 9 (.node 37153 5 (.node 37152 7 (.node 37151 45 .leaf .leaf) .leaf) (.node 37154 8 .leaf .leaf)) (.node 37157 46 (.node 37156 48 .leaf .leaf) (.node 37158 56 .leaf .leaf))) (.node 37163 14 (.node 37161 16 (.node 37160 18 .leaf .leaf) (.node 37162 10 .leaf .leaf)) (.node 37165 9 (.node 37164 43 .leaf .leaf) (.node 37166 7 .leaf .leaf)))) (.node 37215 15 (.node 37176 11 (.node 37172 18 (.node 37170 25 (.node 37168 51 .leaf .leaf) .leaf) (.node 37174 12 .leaf .leaf)) (.node 37213 12 (.node 37178 6 .leaf .leaf) (.node 37214 25 .leaf .leaf))) (.node 37219 11 (.node 37217 53 (.node 37216 9 .leaf .leaf) (.node 37218 25 .leaf .leaf)) (.node 37221 24 (.node 37220 6 .leaf .leaf) (.node 37222 12 .leaf .leaf))))) (.node 37348 7 (.node 37286 48 (.node 37282 36 (.node 37280 15 (.node 37279 18 (.node 37278 4 .leaf .leaf) .leaf) (.node 37281 11 .leaf .leaf)) (.node 37284 30 (.node 37283 25 .leaf .leaf) (.node 37285 50 .leaf .leaf))) (.node 37344 9 (.node 37288 11 (.node 37287 41 .leaf .leaf) (.node 37343 19 .leaf .leaf)) (.node 37346 57 (.node 37345 17 .leaf .leaf) (.node 37347 53 .leaf .leaf)))) (.node 37411 3 (.node 37353 2 (.node 37351 4 (.node 37350 62 (.node 37349 7 .leaf .leaf) .leaf) (.node 37352 6 .leaf .leaf)) (.node 37409 37 (.node 37408 9 .leaf .leaf) (.node 37410 46 .leaf .leaf))) (.node 37415 2 (.node 37413 17 (.node 37412 3 .leaf .leaf) (.node 37414 4 .leaf .leaf)) (.node 37417 3 (.node 37416 1 .leaf .leaf) (.node 37418 1 .leaf .leaf)))))))) (.node 38413 50 (.node 37761 57 (.node 37669 2 (.node 37544 1 (.node 37482 1 (.node 37478 1 (.node 37476 2 (.node 37475 3 (.node 37474 37 .leaf .leaf) .leaf) (.node 37477 1 .leaf .leaf)) (.node 37480 1 (.node 37479 1 .leaf .leaf) (.node 37481 1 .leaf .leaf))) (.node 37540 2 (.node 37538 55 (.node 37483 1 .leaf .leaf) (.node 37539 2 .leaf .leaf)) (.node 37542 1 (.node 37541 2 .leaf .leaf) (.node 37543 1 .leaf .leaf)))) (.node 37607 1 (.node 37603 3 (.node 37547 1 (.node 37546 1 (.node 37545 1 .leaf .leaf) .leaf) (.node 37548 1 .leaf .leaf)) (.node 37605 2 (.node 37604 2 .leaf .leaf) (.node 37606 2 .leaf .leaf))) (.node 37611 1 (.node 37609 1 (.node 37608 1 .leaf .leaf) (.node 37610 1 .leaf .leaf)) (.node 37613 1 (.node 37612 1 .leaf .leaf) (.node 37668 3 .leaf .leaf))))) (.node 37740 4 (.node 37678 1 (.node 37674 1 (.node 37672 1 (.node 37671 2 (.node 37670 2 .leaf .leaf) .leaf) (.node 37673 1 .leaf .leaf)) (.node 37676 1 (.node 37675 1 .leaf .leaf) (.node 37677 1 .leaf .leaf))) (.node 37736 9 (.node 37734 6 (.node 37733 8 .leaf .leaf) (.node 37735 44 .leaf .leaf)) (.node 37738 8 (.node 37737 17 .leaf .leaf) (.node 37739 6 .leaf .leaf)))) (.node 37749 19 (.node 37745 47 (.node 37743 10 (.node 37742 10 (.node 37741 48 .leaf .leaf) .leaf) (.node 37744 13 .leaf .leaf)) (.node 37747 9 (.node 37746 16 .leaf .leaf) (.node 37748 4 .leaf .leaf))) (.node 37753 32 (.node 37751 22 (.node 37750 19 .leaf .leaf) (.node 37752 10 .leaf .leaf)) (.node 37757 54 (.node 37755 13 .leaf .leaf) (.node 37759 16 .leaf .leaf)))))) (.node 37929 18 (.node 37813 14 (.node 37805 9 (.node 37801 45 (.node 37799 11 (.node 37798 10 (.node 37763 33 .leaf .leaf) .leaf) (.node 37800 15 .leaf .leaf)) (.node 37803 5 (.node 37802 7 .leaf .leaf) (.node 37804 8 .leaf .leaf))) (.node 37809 49 (.node 37807 46 (.node 37806 48 .leaf .leaf) (.node 37808 56 .leaf .leaf)) (.node 37811 16 (.node 37810 18 .leaf .leaf) (.node 37812 10 .leaf .leaf)))) (.node 37826 11 (.node 37818 51 (.node 37816 7 (.node 37815 9 (.node 37814 43 .leaf .leaf) .leaf) (.node 37817 10 .leaf .leaf)) (.node 37822 18 (.node 37820 25 .leaf .leaf) (.node 37824 12 .leaf .leaf))) (.node 37865 15 (.node 37863 12 (.node 37828 1 .leaf .leaf) (.node 37864 25 .leaf .leaf)) (.node 37867 53 (.node 37866 9 .leaf .leaf) (.node 37928 4 .leaf .leaf))))) (.node 38396 16 (.node 38388 32 (.node 38384 40 (.node 38058 9 (.node 37993 19 (.node 37930 15 .leaf .leaf) .leaf) (.node 38383 3 .leaf .leaf)) (.node 38386 9 (.node 38385 8 .leaf .leaf) (.node 38387 2 .leaf .leaf))) (.node 38392 29 (.node 38390 14 (.node 38389 35 .leaf .leaf) (.node 38391 12 .leaf .leaf)) (.node 38394 13 (.node 38393 44 .leaf .leaf) (.node 38395 11 .leaf .leaf)))) (.node 38405 13 (.node 38401 41 (.node 38399 4 (.node 38398 21 (.node 38397 45 .leaf .leaf) .leaf) (.node 38400 19 .leaf .leaf)) (.node 38403 5 (.node 38402 10 .leaf .leaf) (.node 38404 44 .leaf .leaf))) (.node 38409 16 (.node 38407 25 (.node 38406 18 .leaf .leaf) (.node 38408 47 .leaf .leaf)) (.node 38411 45 (.node 38410 16 .leaf .leaf) (.node 38412 6 .leaf .leaf))))))) (.node 38580 34 (.node 38513 2 (.node 38463 14 (.node 38455 33 (.node 38451 9 (.node 38449 6 (.node 38448 5 (.node 38414 9 .leaf .leaf) .leaf) (.node 38450 39 .leaf .leaf)) (.node 38453 8 (.node 38452 41 .leaf .leaf) (.node 38454 11 .leaf .leaf))) (.node 38459 13 (.node 38457 10 (.node 38456 31 .leaf .leaf) (.node 38458 15 .leaf .leaf)) (.node 38461 6 (.node 38460 3 .leaf .leaf) (.node 38462 28 .leaf .leaf)))) (.node 38472 18 (.node 38468 15 (.node 38466 24 (.node 38465 12 (.node 38464 43 .leaf .leaf) .leaf) (.node 38467 46 .leaf .leaf)) (.node 38470 13 (.node 38469 44 .leaf .leaf) (.node 38471 20 .leaf .leaf))) (.node 38476 45 (.node 38474 18 (.node 38473 11 .leaf .leaf) (.node 38475 6 .leaf .leaf)) (.node 38478 14 (.node 38477 9 .leaf .leaf) (.node 38479 19 .leaf .leaf))))) (.node 38530 12 (.node 38522 10 (.node 38518 8 (.node 38516 1 (.node 38515 5 (.node 38514 6 .leaf .leaf) .leaf) (.node 38517 41 .leaf .leaf)) (.node 38520 4 (.node 38519 11 .leaf .leaf) (.node 38521 7 .leaf .leaf))) (.node 38526 6 (.node 38524 3 (.node 38523 39 .leaf .leaf) (.node 38525 3 .leaf .leaf)) (.node 38528 4 (.node 38527 9 .leaf .leaf) (.node 38529 7 .leaf .leaf)))) (.node 38539 18 (.node 38535 13 (.node 38533 15 (.node 38532 5 (.node 38531 24 .leaf .leaf) .leaf) (.node 38534 44 .leaf .leaf)) (.node 38537 42 (.node 38536 3 .leaf .leaf) (.node 38538 11 .leaf .leaf))) (.node 38543 33 (.node 38541 45 (.node 38540 40 .leaf .leaf) (.node 38542 9 .leaf .leaf)) (.node 38578 7 (.node 38544 38 .leaf .leaf) (.node 38579 42 .leaf .leaf)))))) (.node 38647 7 (.node 38597 11 (.node 38589 49 (.node 38585 14 (.node 38583 44 (.node 38582 7 (.node 38581 16 .leaf .leaf) .leaf) (.node 38584 47 .leaf .leaf)) (.node 38587 46 (.node 38586 12 .leaf .leaf) (.node 38588 20 .leaf .leaf))) (.node 38593 31 (.node 38591 52 (.node 38590 18 .leaf .leaf) (.node 38592 45 .leaf .leaf)) (.node 38595 12 (.node 38594 26 .leaf .leaf) (.node 38596 53 .leaf .leaf)))) (.node 38606 11 (.node 38602 8 (.node 38600 49 (.node 38599 56 (.node 38598 5 .leaf .leaf) .leaf) (.node 38601 10 .leaf .leaf)) (.node 38604 8 (.node 38603 47 .leaf .leaf) (.node 38605 35 .leaf .leaf))) (.node 38643 7 (.node 38608 9 (.node 38607 26 .leaf .leaf) (.node 38609 21 .leaf .leaf)) (.node 38645 5 (.node 38644 42 .leaf .leaf) (.node 38646 40 .leaf .leaf))))) (.node 38665 8 (.node 38656 35 (.node 38652 46 (.node 38650 14 (.node 38649 6 (.node 38648 8 .leaf .leaf) .leaf) (.node 38651 12 .leaf .leaf)) (.node 38654 32 (.node 38653 39 .leaf .leaf) (.node 38655 18 .leaf .leaf))) (.node 38660 12 (.node 38658 14 (.node 38657 9 .leaf .leaf) (.node 38659 26 .leaf .leaf)) (.node 38662 29 (.node 38661 41 .leaf .leaf) (.node 38663 5 .leaf .leaf)))) (.node 38711 21 (.node 38673 33 (.node 38669 11 (.node 38667 8 .leaf .leaf) (.node 38671 11 .leaf .leaf)) (.node 38709 8 (.node 38708 43 .leaf .leaf) (.node 38710 15 .leaf .leaf))) (.node 38715 50 (.node 38713 27 (.node 38712 53 .leaf .leaf) (.node 38714 12 .leaf .leaf)) (.node 38717 12 (.node 38716 48 .leaf .leaf) (.node 38718 22 .leaf .leaf)))))))))
private def wnaf7Tree_R_R_R_R : RankBst := (.node 40353 6 (.node 39713 1 (.node 39061 1 (.node 38969 13 (.node 38844 59 (.node 38782 12 (.node 38778 27 (.node 38776 40 (.node 38775 15 (.node 38774 8 .leaf .leaf) .leaf) (.node 38777 36 .leaf .leaf)) (.node 38780 9 (.node 38779 30 .leaf .leaf) (.node 38781 48 .leaf .leaf))) (.node 38840 51 (.node 38838 9 (.node 38783 22 .leaf .leaf) (.node 38839 54 .leaf .leaf)) (.node 38842 12 (.node 38841 23 .leaf .leaf) (.node 38843 17 .leaf .leaf)))) (.node 38907 12 (.node 38903 9 (.node 38847 58 (.node 38846 60 (.node 38845 62 .leaf .leaf) .leaf) (.node 38848 22 .leaf .leaf)) (.node 38905 10 (.node 38904 37 .leaf .leaf) (.node 38906 23 .leaf .leaf))) (.node 38911 1 (.node 38909 30 (.node 38908 17 .leaf .leaf) (.node 38910 62 .leaf .leaf)) (.node 38913 1 (.node 38912 12 .leaf .leaf) (.node 38968 55 .leaf .leaf))))) (.node 39040 9 (.node 38978 1 (.node 38974 1 (.node 38972 1 (.node 38971 23 (.node 38970 63 .leaf .leaf) .leaf) (.node 38973 1 .leaf .leaf)) (.node 38976 1 (.node 38975 1 .leaf .leaf) (.node 38977 1 .leaf .leaf))) (.node 39036 6 (.node 39034 16 (.node 39033 32 .leaf .leaf) (.node 39035 44 .leaf .leaf)) (.node 39038 49 (.node 39037 22 .leaf .leaf) (.node 39039 52 .leaf .leaf)))) (.node 39049 1 (.node 39045 23 (.node 39043 39 (.node 39042 22 (.node 39041 31 .leaf .leaf) .leaf) (.node 39044 13 .leaf .leaf)) (.node 39047 28 (.node 39046 11 .leaf .leaf) (.node 39048 1 .leaf .leaf))) (.node 39053 1 (.node 39051 7 (.node 39050 17 .leaf .leaf) (.node 39052 1 .leaf .leaf)) (.node 39057 1 (.node 39055 49 .leaf .leaf) (.node 39059 52 .leaf .leaf)))))) (.node 39229 54 (.node 39113 3 (.node 39105 26 (.node 39101 21 (.node 39099 47 (.node 39098 29 (.node 39063 1 .leaf .leaf) .leaf) (.node 39100 51 .leaf .leaf)) (.node 39103 13 (.node 39102 17 .leaf .leaf) (.node 39104 47 .leaf .leaf))) (.node 39109 13 (.node 39107 4 (.node 39106 1 .leaf .leaf) (.node 39108 1 .leaf .leaf)) (.node 39111 3 (.node 39110 1 .leaf .leaf) (.node 39112 1 .leaf .leaf)))) (.node 39126 1 (.node 39118 1 (.node 39116 1 (.node 39115 1 (.node 39114 1 .leaf .leaf) .leaf) (.node 39117 3 .leaf .leaf)) (.node 39122 1 (.node 39120 1 .leaf .leaf) (.node 39124 1 .leaf .leaf))) (.node 39165 6 (.node 39163 19 (.node 39128 1 .leaf .leaf) (.node 39164 23 .leaf .leaf)) (.node 39167 4 (.node 39166 5 .leaf .leaf) (.node 39228 14 .leaf .leaf))))) (.node 39696 16 (.node 39688 8 (.node 39684 6 (.node 39358 1 (.node 39293 8 (.node 39230 1 .leaf .leaf) .leaf) (.node 39683 13 .leaf .leaf)) (.node 39686 6 (.node 39685 44 .leaf .leaf) (.node 39687 17 .leaf .leaf))) (.node 39692 10 (.node 39690 50 (.node 39689 16 .leaf .leaf) (.node 39691 48 .leaf .leaf)) (.node 39694 10 (.node 39693 10 .leaf .leaf) (.node 39695 13 .leaf .leaf)))) (.node 39705 49 (.node 39701 22 (.node 39699 43 (.node 39698 21 (.node 39697 26 .leaf .leaf) .leaf) (.node 39700 19 .leaf .leaf)) (.node 39703 32 (.node 39702 27 .leaf .leaf) (.node 39704 44 .leaf .leaf))) (.node 39709 16 (.node 39707 54 (.node 39706 18 .leaf .leaf) (.node 39708 47 .leaf .leaf)) (.node 39711 1 (.node 39710 16 .leaf .leaf) (.node 39712 1 .leaf .leaf))))))) (.node 40015 1 (.node 39819 47 (.node 39763 26 (.node 39755 50 (.node 39751 21 (.node 39749 47 (.node 39748 46 (.node 39714 1 .leaf .leaf) .leaf) (.node 39750 12 .leaf .leaf)) (.node 39753 9 (.node 39752 17 .leaf .leaf) (.node 39754 7 .leaf .leaf))) (.node 39759 13 (.node 39757 22 (.node 39756 8 .leaf .leaf) (.node 39758 6 .leaf .leaf)) (.node 39761 16 (.node 39760 12 .leaf .leaf) (.node 39762 5 .leaf .leaf)))) (.node 39776 1 (.node 39768 1 (.node 39766 4 (.node 39765 1 (.node 39764 1 .leaf .leaf) .leaf) (.node 39767 19 .leaf .leaf)) (.node 39772 1 (.node 39770 5 .leaf .leaf) (.node 39774 3 .leaf .leaf))) (.node 39815 27 (.node 39813 17 (.node 39778 1 .leaf .leaf) (.node 39814 42 .leaf .leaf)) (.node 39817 12 (.node 39816 40 .leaf .leaf) (.node 39818 44 .leaf .leaf))))) (.node 39944 8 (.node 39882 53 (.node 39878 48 (.node 39822 2 (.node 39821 1 (.node 39820 62 .leaf .leaf) .leaf) (.node 39823 1 .leaf .leaf)) (.node 39880 15 (.node 39879 37 .leaf .leaf) (.node 39881 11 .leaf .leaf))) (.node 39886 1 (.node 39884 30 (.node 39883 2 .leaf .leaf) (.node 39885 50 .leaf .leaf)) (.node 39888 1 (.node 39887 2 .leaf .leaf) (.node 39943 43 .leaf .leaf)))) (.node 39953 1 (.node 39949 1 (.node 39947 1 (.node 39946 1 (.node 39945 1 .leaf .leaf) .leaf) (.node 39948 1 .leaf .leaf)) (.node 39951 1 (.node 39950 1 .leaf .leaf) (.node 39952 1 .leaf .leaf))) (.node 40011 1 (.node 40009 1 (.node 40008 19 .leaf .leaf) (.node 40010 1 .leaf .leaf)) (.node 40013 1 (.node 40012 1 .leaf .leaf) (.node 40014 1 .leaf .leaf)))))) (.node 40211 1 (.node 40140 1 (.node 40078 1 (.node 40074 1 (.node 40018 1 (.node 40017 1 (.node 40016 1 .leaf .leaf) .leaf) (.node 40073 1 .leaf .leaf)) (.node 40076 1 (.node 40075 1 .leaf .leaf) (.node 40077 1 .leaf .leaf))) (.node 40082 1 (.node 40080 1 (.node 40079 1 .leaf .leaf) (.node 40081 1 .leaf .leaf)) (.node 40138 1 (.node 40083 1 .leaf .leaf) (.node 40139 1 .leaf .leaf)))) (.node 40203 1 (.node 40145 1 (.node 40143 1 (.node 40142 1 (.node 40141 1 .leaf .leaf) .leaf) (.node 40144 1 .leaf .leaf)) (.node 40147 1 (.node 40146 1 .leaf .leaf) (.node 40148 1 .leaf .leaf))) (.node 40207 1 (.node 40205 1 (.node 40204 1 .leaf .leaf) (.node 40206 1 .leaf .leaf)) (.node 40209 1 (.node 40208 1 .leaf .leaf) (.node 40210 1 .leaf .leaf))))) (.node 40336 6 (.node 40274 1 (.node 40270 1 (.node 40268 1 (.node 40213 1 (.node 40212 1 .leaf .leaf) .leaf) (.node 40269 1 .leaf .leaf)) (.node 40272 1 (.node 40271 1 .leaf .leaf) (.node 40273 1 .leaf .leaf))) (.node 40278 1 (.node 40276 1 (.node 40275 1 .leaf .leaf) (.node 40277 1 .leaf .leaf)) (.node 40334 16 (.node 40333 13 .leaf .leaf) (.node 40335 20 .leaf .leaf)))) (.node 40345 13 (.node 40341 12 (.node 40339 16 (.node 40338 49 (.node 40337 10 .leaf .leaf) .leaf) (.node 40340 50 .leaf .leaf)) (.node 40343 20 (.node 40342 11 .leaf .leaf) (.node 40344 10 .leaf .leaf))) (.node 40349 43 (.node 40347 26 (.node 40346 52 .leaf .leaf) (.node 40348 21 .leaf .leaf)) (.node 40351 58 (.node 40350 13 .leaf .leaf) (.node 40352 2 .leaf .leaf)))))))) (.node 41182 17 (.node 41009 52 (.node 40465 34 (.node 40409 49 (.node 40401 45 (.node 40363 1 (.node 40359 47 (.node 40357 2 (.node 40355 2 .leaf .leaf) .leaf) (.node 40361 1 .leaf .leaf)) (.node 40399 11 (.node 40398 10 .leaf .leaf) (.node 40400 5 .leaf .leaf))) (.node 40405 50 (.node 40403 15 (.node 40402 17 .leaf .leaf) (.node 40404 11 .leaf .leaf)) (.node 40407 2 (.node 40406 12 .leaf .leaf) (.node 40408 39 .leaf .leaf)))) (.node 40418 1 (.node 40414 1 (.node 40412 2 (.node 40411 16 (.node 40410 2 .leaf .leaf) .leaf) (.node 40413 2 .leaf .leaf)) (.node 40416 24 (.node 40415 1 .leaf .leaf) (.node 40417 10 .leaf .leaf))) (.node 40426 1 (.node 40422 1 (.node 40420 2 .leaf .leaf) (.node 40424 18 .leaf .leaf)) (.node 40463 7 (.node 40428 1 .leaf .leaf) (.node 40464 23 .leaf .leaf))))) (.node 40992 46 (.node 40984 23 (.node 40530 9 (.node 40528 48 (.node 40467 7 (.node 40466 57 .leaf .leaf) .leaf) (.node 40529 37 .leaf .leaf)) (.node 40658 19 (.node 40593 55 .leaf .leaf) (.node 40983 37 .leaf .leaf))) (.node 40988 13 (.node 40986 16 (.node 40985 27 .leaf .leaf) (.node 40987 12 .leaf .leaf)) (.node 40990 33 (.node 40989 11 .leaf .leaf) (.node 40991 29 .leaf .leaf)))) (.node 41001 22 (.node 40997 9 (.node 40995 47 (.node 40994 49 (.node 40993 10 .leaf .leaf) .leaf) (.node 40996 52 .leaf .leaf)) (.node 40999 60 (.node 40998 19 .leaf .leaf) (.node 41000 19 .leaf .leaf))) (.node 41005 49 (.node 41003 15 (.node 41002 7 .leaf .leaf) (.node 41004 39 .leaf .leaf)) (.node 41007 7 (.node 41006 54 .leaf .leaf) (.node 41008 47 .leaf .leaf)))))) (.node 41076 2 (.node 41059 32 (.node 41051 45 (.node 41014 19 (.node 41012 45 (.node 41011 57 (.node 41010 5 .leaf .leaf) .leaf) (.node 41013 33 .leaf .leaf)) (.node 41049 30 (.node 41048 10 .leaf .leaf) (.node 41050 22 .leaf .leaf))) (.node 41055 50 (.node 41053 15 (.node 41052 17 .leaf .leaf) (.node 41054 8 .leaf .leaf)) (.node 41057 22 (.node 41056 12 .leaf .leaf) (.node 41058 20 .leaf .leaf)))) (.node 41068 51 (.node 41064 24 (.node 41062 45 (.node 41061 7 (.node 41060 11 .leaf .leaf) .leaf) (.node 41063 14 .leaf .leaf)) (.node 41066 14 (.node 41065 48 .leaf .leaf) (.node 41067 29 .leaf .leaf))) (.node 41072 2 (.node 41070 15 (.node 41069 2 .leaf .leaf) (.node 41071 18 .leaf .leaf)) (.node 41074 18 (.node 41073 5 .leaf .leaf) (.node 41075 2 .leaf .leaf))))) (.node 41126 35 (.node 41118 20 (.node 41114 42 (.node 41079 1 (.node 41078 1 (.node 41077 1 .leaf .leaf) .leaf) (.node 41113 36 .leaf .leaf)) (.node 41116 11 (.node 41115 51 .leaf .leaf) (.node 41117 7 .leaf .leaf))) (.node 41122 2 (.node 41120 50 (.node 41119 28 .leaf .leaf) (.node 41121 24 .leaf .leaf)) (.node 41124 32 (.node 41123 2 .leaf .leaf) (.node 41125 2 .leaf .leaf)))) (.node 41137 1 (.node 41131 2 (.node 41129 1 (.node 41128 2 (.node 41127 21 .leaf .leaf) .leaf) (.node 41130 1 .leaf .leaf)) (.node 41133 1 (.node 41132 19 .leaf .leaf) (.node 41135 44 .leaf .leaf))) (.node 41178 12 (.node 41141 1 (.node 41139 2 .leaf .leaf) (.node 41143 1 .leaf .leaf)) (.node 41180 10 (.node 41179 42 .leaf .leaf) (.node 41181 40 .leaf .leaf))))))) (.node 41574 1 (.node 41378 1 (.node 41253 1 (.node 41245 51 (.node 41187 2 (.node 41185 14 (.node 41184 11 (.node 41183 2 .leaf .leaf) .leaf) (.node 41186 1 .leaf .leaf)) (.node 41243 26 (.node 41188 1 .leaf .leaf) (.node 41244 54 .leaf .leaf))) (.node 41249 1 (.node 41247 1 (.node 41246 2 .leaf .leaf) (.node 41248 1 .leaf .leaf)) (.node 41251 1 (.node 41250 1 .leaf .leaf) (.node 41252 1 .leaf .leaf)))) (.node 41316 1 (.node 41312 1 (.node 41310 2 (.node 41309 2 (.node 41308 19 .leaf .leaf) .leaf) (.node 41311 2 .leaf .leaf)) (.node 41314 1 (.node 41313 1 .leaf .leaf) (.node 41315 1 .leaf .leaf))) (.node 41374 2 (.node 41318 1 (.node 41317 1 .leaf .leaf) (.node 41373 9 .leaf .leaf)) (.node 41376 2 (.node 41375 2 .leaf .leaf) (.node 41377 1 .leaf .leaf))))) (.node 41503 55 (.node 41441 2 (.node 41383 1 (.node 41381 1 (.node 41380 1 (.node 41379 1 .leaf .leaf) .leaf) (.node 41382 1 .leaf .leaf)) (.node 41439 2 (.node 41438 9 .leaf .leaf) (.node 41440 2 .leaf .leaf))) (.node 41445 1 (.node 41443 1 (.node 41442 1 .leaf .leaf) (.node 41444 1 .leaf .leaf)) (.node 41447 1 (.node 41446 1 .leaf .leaf) (.node 41448 1 .leaf .leaf)))) (.node 41512 1 (.node 41508 1 (.node 41506 2 (.node 41505 2 (.node 41504 2 .leaf .leaf) .leaf) (.node 41507 1 .leaf .leaf)) (.node 41510 1 (.node 41509 1 .leaf .leaf) (.node 41511 1 .leaf .leaf))) (.node 41570 2 (.node 41568 38 (.node 41513 1 .leaf .leaf) (.node 41569 2 .leaf .leaf)) (.node 41572 1 (.node 41571 2 .leaf .leaf) (.node 41573 1 .leaf .leaf)))))) (.node 41701 3 (.node 41645 3 (.node 41637 58 (.node 41633 13 (.node 41577 1 (.node 41576 1 (.node 41575 1 .leaf .leaf) .leaf) (.node 41578 1 .leaf .leaf)) (.node 41635 9 (.node 41634 21 .leaf .leaf) (.node 41636 10 .leaf .leaf))) (.node 41641 3 (.node 41639 4 (.node 41638 4 .leaf .leaf) (.node 41640 14 .leaf .leaf)) (.node 41643 2 (.node 41642 3 .leaf .leaf) (.node 41644 2 .leaf .leaf)))) (.node 41655 2 (.node 41650 4 (.node 41648 1 (.node 41647 3 (.node 41646 2 .leaf .leaf) .leaf) (.node 41649 1 .leaf .leaf)) (.node 41652 1 (.node 41651 2 .leaf .leaf) (.node 41653 1 .leaf .leaf))) (.node 41663 1 (.node 41659 2 (.node 41657 1 .leaf .leaf) (.node 41661 1 .leaf .leaf)) (.node 41699 47 (.node 41698 17 .leaf .leaf) (.node 41700 20 .leaf .leaf))))) (.node 41718 1 (.node 41710 2 (.node 41706 3 (.node 41704 2 (.node 41703 4 (.node 41702 6 .leaf .leaf) .leaf) (.node 41705 1 .leaf .leaf)) (.node 41708 2 (.node 41707 1 .leaf .leaf) (.node 41709 1 .leaf .leaf))) (.node 41714 1 (.node 41712 2 (.node 41711 1 .leaf .leaf) (.node 41713 1 .leaf .leaf)) (.node 41716 2 (.node 41715 1 .leaf .leaf) (.node 41717 1 .leaf .leaf)))) (.node 41765 2 (.node 41726 1 (.node 41722 1 (.node 41720 2 .leaf .leaf) (.node 41724 2 .leaf .leaf)) (.node 41763 12 (.node 41728 1 .leaf .leaf) (.node 41764 4 .leaf .leaf))) (.node 41829 2 (.node 41767 2 (.node 41766 57 .leaf .leaf) (.node 41828 4 .leaf .leaf)) (.node 41893 4 (.node 41830 1 .leaf .leaf) (.node 41958 1 .leaf .leaf)))))))))
private def wnaf7Tree_R_R_R : RankBst := (.node 38773 43 wnaf7Tree_R_R_R_L wnaf7Tree_R_R_R_R)
private def wnaf7Tree_R_R : RankBst := (.node 35875 33 wnaf7Tree_R_R_L wnaf7Tree_R_R_R)
private def wnaf7Tree_R : RankBst := (.node 30672 35 wnaf7Tree_R_L wnaf7Tree_R_R)
private def wnaf7Tree : RankBst := (.node 21032 1 wnaf7Tree_L wnaf7Tree_R)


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

private def wnaf7RowCheck (i : ℕ) : Bool :=
  let mag := 2 * i + 1
  checkWnafTwoRowNat 7 16 wnaf7Tree (32 - i) true mag &&
  checkWnafTwoRowNat 7 16 wnaf7Tree (33 + i) false mag

private theorem wnaf7_max_ok : wnaf7Tree.maxLe 65 = true := rfl

private theorem wnaf7_rows_0 : checkRange 0 1 wnaf7RowCheck = true := rfl
private theorem wnaf7_rows_1 : checkRange 2 3 wnaf7RowCheck = true := rfl
private theorem wnaf7_rows_2 : checkRange 4 5 wnaf7RowCheck = true := rfl
private theorem wnaf7_rows_3 : checkRange 6 7 wnaf7RowCheck = true := rfl
private theorem wnaf7_rows_4 : checkRange 8 9 wnaf7RowCheck = true := rfl
private theorem wnaf7_rows_5 : checkRange 10 11 wnaf7RowCheck = true := rfl
private theorem wnaf7_rows_6 : checkRange 12 13 wnaf7RowCheck = true := rfl
private theorem wnaf7_rows_7 : checkRange 14 15 wnaf7RowCheck = true := rfl
private theorem wnaf7_rows_8 : checkRange 16 17 wnaf7RowCheck = true := rfl
private theorem wnaf7_rows_9 : checkRange 18 19 wnaf7RowCheck = true := rfl
private theorem wnaf7_rows_10 : checkRange 20 21 wnaf7RowCheck = true := rfl
private theorem wnaf7_rows_11 : checkRange 22 23 wnaf7RowCheck = true := rfl
private theorem wnaf7_rows_12 : checkRange 24 25 wnaf7RowCheck = true := rfl
private theorem wnaf7_rows_13 : checkRange 26 27 wnaf7RowCheck = true := rfl
private theorem wnaf7_rows_14 : checkRange 28 29 wnaf7RowCheck = true := rfl
private theorem wnaf7_rows_15 : checkRange 30 31 wnaf7RowCheck = true := rfl

private theorem wnaf7_rows_ok : wCheckAllDig 7 (checkWnafTwoRowNat 7 16 wnaf7Tree) = true := by
  change checkRange 0 31 wnaf7RowCheck = true
  refine checkRange_of_forall fun i _ hhi => ?_
  by_cases h0 : i ≤ 1
  · exact checkRange_sound wnaf7_rows_0 (by omega) h0
  · by_cases h1 : i ≤ 3
    · exact checkRange_sound wnaf7_rows_1 (by omega) h1
    · by_cases h2 : i ≤ 5
      · exact checkRange_sound wnaf7_rows_2 (by omega) h2
      · by_cases h3 : i ≤ 7
        · exact checkRange_sound wnaf7_rows_3 (by omega) h3
        · by_cases h4 : i ≤ 9
          · exact checkRange_sound wnaf7_rows_4 (by omega) h4
          · by_cases h5 : i ≤ 11
            · exact checkRange_sound wnaf7_rows_5 (by omega) h5
            · by_cases h6 : i ≤ 13
              · exact checkRange_sound wnaf7_rows_6 (by omega) h6
              · by_cases h7 : i ≤ 15
                · exact checkRange_sound wnaf7_rows_7 (by omega) h7
                · by_cases h8 : i ≤ 17
                  · exact checkRange_sound wnaf7_rows_8 (by omega) h8
                  · by_cases h9 : i ≤ 19
                    · exact checkRange_sound wnaf7_rows_9 (by omega) h9
                    · by_cases h10 : i ≤ 21
                      · exact checkRange_sound wnaf7_rows_10 (by omega) h10
                      · by_cases h11 : i ≤ 23
                        · exact checkRange_sound wnaf7_rows_11 (by omega) h11
                        · by_cases h12 : i ≤ 25
                          · exact checkRange_sound wnaf7_rows_12 (by omega) h12
                          · by_cases h13 : i ≤ 27
                            · exact checkRange_sound wnaf7_rows_13 (by omega) h13
                            · by_cases h14 : i ≤ 29
                              · exact checkRange_sound wnaf7_rows_14 (by omega) h14
                              · exact checkRange_sound wnaf7_rows_15 (by omega) hhi

/-- **ZERO-`v`-Cap World Record `wNAF_7 W ≤ 2` (`8,692` BST nodes, `9,968` ed, `max = 65`) Global All-Orbit Escape**:
For EVERY odd integer `x > 1` (`∀ v_j ≥ 1`, ZERO `v` cap!), within `≤ 66` odd Syracuse steps the orbit
MUST reach `1` OR attain `wnafWeight 7 ≥ 3`! -/
theorem wnaf7_weight_le_two_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 66, syracuseIter i x = 1 ∨ 3 ≤ wnafWeight 7 (syracuseIter i x : ℤ) :=
  wnaf_fwd_escape_of_step (w := 7) (C := 16) (W := 2) (M := 65)
    (by decide) (by decide) wnaf7_max_ok
    (checkWnafTwoNat_sound (by decide) (by decide) wnaf7_rows_ok) hodd hgt

/-- **Unconditional ALL-`K` Nontrivial Cycle `wNAF_7` Rigidity (`∀ K ≥ 1`, ZERO `v` Cap!)**:
EVERY nontrivial `3x + 1` cycle MUST contain an element with `wnafWeight 7 ≥ 3`! -/
theorem wnaf7_all_K_cycle_max_weight_ge_three {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 3 ≤ wnafWeight 7 (syracuseIter j n₀ : ℤ) :=
  all_K_cycle_of_wnaf_escape (w := 7) (W := 2) (M := 65)
    (fun _ h1 h2 => wnaf7_weight_le_two_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

-- === Tight Minimax Witness `x = 4,551 = -57 + 9 · 2^9` (`66` Steps — Exact Equality!) ===

private def checkW7Stay : ℕ → ℕ → Bool
  | 0, x => x == 1
  | k + 1, x => decide (1 < x) && decide (wnafWeightNatAux 64 128 x x ≤ 2) && checkW7Stay k (syracuseStep x)

private theorem checkW7Stay_sound :
    ∀ (k x : ℕ), checkW7Stay k x = true →
      syracuseIter k x = 1 ∧ ∀ i < k, 1 < syracuseIter i x ∧ wnafWeight 7 (syracuseIter i x : ℤ) ≤ 2 := by
  intro k; induction k with
  | zero =>
    intro x h
    simp only [checkW7Stay, beq_iff_eq] at h
    exact ⟨h, fun i hi => by omega⟩
  | succ k ih =>
    intro x h
    simp only [checkW7Stay, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := ih (syracuseStep x) h.2
    have hstep_eq : ∀ j, syracuseIter (j + 1) x = syracuseIter j (syracuseStep x) := fun j => by
      rw [show j + 1 = j + 1 from rfl, syracuseIter_add j 1 x]; rfl
    refine ⟨by rw [hstep_eq k]; exact h1, ?_⟩
    intro i hi
    cases i with
    | zero =>
      refine ⟨h.1.1, ?_⟩
      have hweq := wnafWeightNatAux_eq (by decide : 2 ≤ 7) x x
      change wnafWeightAux 7 x (x : ℤ) ≤ 2
      rw [← hweq]; exact h.1.2
    | succ j =>
      rw [hstep_eq j]; exact h2 j (by omega)

private theorem wnaf7_stay_4551_ok : checkW7Stay 66 4551 = true := rfl

/-- **Tight Concrete Minimax Witness `x = 4,551 = -57 + 9 · 2^9`**:
`4,551` stays strictly in `{x > 1 : wnafWeight 7 x ≤ 2}` for ALL `66` indices `i = 0, 1, ..., 65`
before hitting `syracuseIter 66 4551 = 1`! -/
theorem wnaf7_minimax_witness_4551 :
    4551 % 2 = 1 ∧ 1 < 4551 ∧
    syracuseIter 66 4551 = 1 ∧
    ∀ i < 66, 1 < syracuseIter i 4551 ∧ wnafWeight 7 (syracuseIter i 4551 : ℤ) ≤ 2 :=
  ⟨by decide, by decide, checkW7Stay_sound 66 4551 wnaf7_stay_4551_ok⟩

/-- **EXACT SHARP MINIMAX ESCAPE TIME THEOREM (`max_{x > 1 odd} escapeTime_{wNAF_7 ≤ 2}(x) == 66`)**:
`66` is the EXACT global minimax escape time over ALL infinitely many odd integers `x > 1` (`∀ v_j ≥ 1`):
every odd `x > 1` escapes in `≤ 66` steps, and NO `B < 66` suffices (witnessed by `x = 4,551`)! -/
theorem wnaf7_exact_minimax_escape_time_eq_66 :
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 66, syracuseIter i x = 1 ∨ 3 ≤ wnafWeight 7 (syracuseIter i x : ℤ)) ∧
    (∀ B < 66, ¬ (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ B, syracuseIter i x = 1 ∨ 3 ≤ wnafWeight 7 (syracuseIter i x : ℤ))) := by
  refine ⟨fun _ h1 h2 => wnaf7_weight_le_two_global_all_orbit_escape h1 h2, ?_⟩
  intro B hB hall
  obtain ⟨hodd, hgt, _, hstay⟩ := wnaf7_minimax_witness_4551
  obtain ⟨i, hiB, hres⟩ := hall 4551 hodd hgt
  obtain ⟨hgt_i, hwt_i⟩ := hstay i (by omega)
  rcases hres with h1 | h3
  · omega
  · omega

end WNAFSevenWorldRecordAndExactMinimax

/-! ## §5. Universal `∀ w ≥ 2` Analytical Escape-Time Lower Bound (`Mersenne Orbit Theorem` → `Ω(w)`) -/

section AnalyticalMersenneLowerBounds

private theorem stripTwos_two_mul_odd {m : ℕ} (hodd : m % 2 = 1) : stripTwos (2 * m) = m := by
  obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos (by omega : 0 < 2 * m)
  have hv1 : twoVal (2 * m) = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hv0 : twoVal (2 * m) = 0 := by omega
      rw [hv0, pow_zero, one_mul] at hpm; omega
    · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 2 ≤ twoVal (2 * m) by omega)
      rw [he, show 2 + e = e + 2 by omega, pow_add, mul_assoc] at hpm
      have : 2 * (2 * (2 ^ e * stripTwos (2 * m))) = 2 * m := by linarith
      omega
  rw [hv1, pow_one] at hpm; omega

/-- Exact `1`-step Syracuse transition on odd Mersenne-type integers `a · 2^m - 1` (`m ≥ 2`). -/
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
  have hnum : 3 * (a * 2 ^ m - 1) + 1 = 2 * ((3 * a) * 2 ^ (m - 1) - 1) := by
    have : 3 * (a * 2 ^ m) = 2 * ((3 * a) * 2 ^ (m - 1)) := by
      calc 3 * (a * 2 ^ m) = 3 * (a * (2 * 2 ^ (m - 1))) := by rw [h2m]
        _ = 2 * ((3 * a) * 2 ^ (m - 1)) := by ring
    have h3ge : 2 ≤ (3 * a) * 2 ^ (m - 1) := by nlinarith
    omega
  have hres_odd : ((3 * a) * 2 ^ (m - 1) - 1) % 2 = 1 := by
    obtain ⟨t, ht⟩ := h2m1_ev
    have hmul : (3 * a) * 2 ^ (m - 1) = 2 * ((3 * a) * t) := by rw [ht]; ring
    have hge2 : 2 ≤ (3 * a) * 2 ^ (m - 1) := by nlinarith
    omega
  unfold syracuseStep; rw [hnum]; exact stripTwos_two_mul_odd hres_odd

/-- **Exact Mersenne Syracuse Orbit Theorem (`∀ k ≥ 1, ∀ j < k`)**:
`syracuseIter j (2 ^ k - 1) = 3 ^ j * 2 ^ (k - j) - 1`! -/
theorem mersenne_syracuse_orbit_exact {k : ℕ} :
    ∀ j < k, syracuseIter j (2 ^ k - 1) = 3 ^ j * 2 ^ (k - j) - 1 := by
  intro j; induction j with
  | zero => intro _; simp [syracuseIter]
  | succ j ih =>
    intro hjk
    have hprev := ih (by omega)
    rw [syracuseIter_succ', hprev]
    have h3odd : 3 ^ j % 2 = 1 := by
      have : 3 ^ j % 2 = (3 % 2) ^ j % 2 := Nat.pow_mod 3 j 2
      simpa using this
    rw [syracuseStep_odd_mul_two_pow_sub_one h3odd (by omega)]
    rw [show k - j - 1 = k - (j + 1) by omega, pow_succ']

/-- Every integer `a · 2^m - 1` with odd `a < 2^(w - 1)` and `m ≥ w` has exact `w`-NAF weight `2`! -/
theorem wnafWeight_two_of_odd_mul_two_pow_sub_one {w a m : ℕ} (hw : 2 ≤ w)
    (hodd : a % 2 = 1) (ha : a < 2 ^ (w - 1)) (hm : w ≤ m) :
    wnafWeight w ((a * 2 ^ m - 1 : ℕ) : ℤ) = 2 := by
  have ha1 : 1 ≤ a := by omega
  have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have h1le : 1 ≤ a * 2 ^ m := Nat.mul_pos ha1 h2m1
  have hcast : ((a * 2 ^ m - 1 : ℕ) : ℤ) = (-1 : ℤ) + (2 : ℤ) ^ m * (a : ℤ) := by
    have : ((a * 2 ^ m - 1 : ℕ) : ℤ) = ((a * 2 ^ m : ℕ) : ℤ) - 1 := by omega
    rw [this]; push_cast; ring
  have hm1_dig : wdig w (-1 : ℤ) = -1 := wdig_eq_self_of_bounds hw
    (by have : 2 ≤ 2 ^ (w - 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)); omega)
    (by have : 2 ≤ 2 ^ (w - 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)); omega)
  have hm1_q : wquot w (-1 : ℤ) = 0 := wquot_of_wdig_eq w hm1_dig
  have hm1_top : wnafTop w (-1 : ℤ) = 0 := wnafTop_odd_zero (by decide) hm1_q
  have hm1_wt : wnafWeight w (-1 : ℤ) = 1 := by rw [wnafWeight_odd hw (by decide), hm1_q, wnafWeight_zero]
  have ha_dig : wdig w (a : ℤ) = (a : ℤ) := wdig_eq_self_of_bounds hw (by omega) (by omega)
  have ha_q : wquot w (a : ℤ) = 0 := wquot_of_wdig_eq w ha_dig
  have ha_wt : wnafWeight w (a : ℤ) = 1 := by rw [wnafWeight_odd hw (by omega), ha_q, wnafWeight_zero]
  rw [hcast]
  have hiso := (wnaf_isolation hw (by decide : (-1 : ℤ) ≠ 0) (by omega : (a : ℤ) ≠ 0)
    (g := m) (by omega)).2.1
  rw [hiso, hm1_wt, ha_wt]

/-- **Universal `∀ w ≥ 2` Analytical Escape-Time Lower Bound (`Ω(w)` Growth!)**:
For EVERY `w ≥ 2` and EVERY `J : ℕ` with `3 ^ J < 2 ^ (w - 1)`, the Mersenne number `x = 2 ^ (J + w) - 1`
stays STRICTLY at `wnafWeight w (syracuseIter j x) = 2` (and `> 1`) for ALL `0 ≤ j ≤ J`! -/
theorem wnaf_weight_two_analytical_escape_lower_bound {w J : ℕ} (hw : 2 ≤ w)
    (hJ : 3 ^ J < 2 ^ (w - 1)) :
    let x := 2 ^ (J + w) - 1
    x % 2 = 1 ∧ 1 < x ∧
    ∀ j ≤ J, 1 < syracuseIter j x ∧ wnafWeight w (syracuseIter j x : ℤ) = 2 := by
  have h2jw : 4 ≤ 2 ^ (J + w) :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have h2ev : 2 ^ (J + w) % 2 = 0 := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ J + w by omega)
    rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
  refine ⟨by omega, by omega, ?_⟩
  intro j hj
  rw [mersenne_syracuse_orbit_exact j (by omega)]
  have h3odd : 3 ^ j % 2 = 1 := by
    have : 3 ^ j % 2 = (3 % 2) ^ j % 2 := Nat.pow_mod 3 j 2
    simpa using this
  have h3lt : 3 ^ j < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hj) hJ
  have h3ge1 : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
  have h2ge4 : 4 ≤ 2 ^ (J + w - j) :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have hprod : 4 ≤ 3 ^ j * 2 ^ (J + w - j) := by nlinarith
  refine ⟨by omega, wnafWeight_two_of_odd_mul_two_pow_sub_one hw h3odd h3lt (by omega)⟩

/-- **Unboundedness of `W = 2` Escape Time as `w → ∞`**:
For EVERY target horizon `B : ℕ`, there exists a width `w ≥ 2` and an odd integer `x > 1` that stays
strictly at `wnafWeight w = 2` for ALL `j < B` consecutive odd Syracuse steps! -/
theorem wnaf_weight_two_escape_time_unbounded (B : ℕ) :
    ∃ w ≥ 2, ∃ x, x % 2 = 1 ∧ 1 < x ∧
      ∀ j < B, 1 < syracuseIter j x ∧ wnafWeight w (syracuseIter j x : ℤ) = 2 := by
  refine ⟨2 * B + 2, by omega, 2 ^ (B + (2 * B + 2)) - 1, ?_⟩
  have h3lt : 3 ^ B < 2 ^ (2 * B + 2 - 1) := by
    have h1 : 3 ^ B ≤ 4 ^ B := Nat.pow_le_pow_left (by decide) B
    have h2 : 4 ^ B = 2 ^ (2 * B) := by rw [show 4 = 2 ^ 2 by rfl, ← pow_mul]
    have h3 : 2 ^ (2 * B) < 2 ^ (2 * B + 1) := by
      rw [pow_succ']; have := Nat.pow_pos (by decide : 0 < 2) (n := 2 * B); omega
    rw [show 2 * B + 2 - 1 = 2 * B + 1 by omega]; omega
  obtain ⟨hodd, hgt, hstay⟩ := wnaf_weight_two_analytical_escape_lower_bound (w := 2 * B + 2) (J := B) (by omega) h3lt
  exact ⟨hodd, hgt, fun j hj => hstay j (by omega)⟩

end AnalyticalMersenneLowerBounds

/-! ## §6. Mandatory Double Brutal Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone -/

section DoubleFalsificationAndCapstone

/-- `3x - 1` Syracuse odd step `stripTwos (3 * n - 1)`. -/
def syracuseMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)

/-- **Mandatory Falsification 1 (`3x - 1` Sign-Specificity for `wNAF_7 W ≤ 2`)**:
BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` satisfy `wnafWeight 7 ≤ 2`
(with `{17..91}` tightly attaining `wnafWeight 7 91 = 2`!), confirming our ZERO-`v`-cap `wNAF_7 W ≤ 2`
strict-DAG strictly relies on the `+1` sign! -/
theorem falsification_three_x_minus_one_wnaf7_breaks :
    (syracuseMinusStep 5 = 7 ∧ syracuseMinusStep 7 = 5 ∧
      ([5, 7].all fun n => wnafWeight 7 (n : ℤ) ≤ 2) = true) ∧
    (syracuseMinusStep 17 = 25 ∧ syracuseMinusStep 25 = 37 ∧ syracuseMinusStep 37 = 55 ∧
      syracuseMinusStep 55 = 41 ∧ syracuseMinusStep 41 = 61 ∧ syracuseMinusStep 61 = 91 ∧
      syracuseMinusStep 91 = 17 ∧ wnafWeight 7 (91 : ℤ) = 2 ∧
      ([17, 25, 37, 55, 41, 61, 91].all fun n => wnafWeight 7 (n : ℤ) ≤ 2) = true) := by
  decide

/-- **Mandatory Falsification 2 (`ℤ_{(2)}` Rational `3x + 1` Integrality Separation)**:
Explicit primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` (`K = 2, D = 7`) and
`283/13 → ... → 283/13` (`K = 5, D = 13`) confirm that `ℕ`-integrality (finite `w`-NAF expansions)
is strictly load-bearing! -/
theorem falsification_z2_integrality_separation_wave18 :
    (2 ^ 4 - 3 ^ 2 = 7 ∧ Nat.gcd 5 7 = 1 ∧ ¬ (7 ∣ 5) ∧
      3 * 5 + 7 = 2 ^ 1 * 11 ∧ 3 * 11 + 7 = 2 ^ 3 * 5) ∧
    (2 ^ 8 - 3 ^ 5 = 13 ∧ Nat.gcd 283 13 = 1 ∧ ¬ (13 ∣ 283) ∧
      3 * 283 + 13 = 2 ^ 1 * 431 ∧ 3 * 431 + 13 = 2 ^ 1 * 653 ∧
      3 * 653 + 13 = 2 ^ 2 * 493 ∧ 3 * 493 + 13 = 2 ^ 2 * 373 ∧
      3 * 373 + 13 = 2 ^ 2 * 283) := by
  decide

/-- **Phase 25 Pillar 2 Wave 18 Master Capstone**:
Unconditional ZERO-`v`-Cap (`∀ v_j ≥ 1`, `∀ K ≥ 1`, ZERO Baker/Sieves/PNT) `wNAF_7 W ≤ 2` Exact
Minimax Escape Time `= 66` (attained at `x = 4,551`), ALL-`K` nontrivial cycle rigidity `wnafWeight 7 ≥ 3`,
AND Universal `∀ w ≥ 2` Analytical Mersenne Lower Bound (`Ω(w)` unbounded escape time as `w → ∞`)! -/
theorem high_width_wnaf7_exact_minimax_and_analytical_lower_bound_master :
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 66, syracuseIter i x = 1 ∨ 3 ≤ wnafWeight 7 (syracuseIter i x : ℤ)) ∧
    (∀ B < 66, ¬ (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ B, syracuseIter i x = 1 ∨ 3 ≤ wnafWeight 7 (syracuseIter i x : ℤ))) ∧
    (∀ K n₀, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      ∃ j < K, 3 ≤ wnafWeight 7 (syracuseIter j n₀ : ℤ)) ∧
    (∀ B, ∃ w ≥ 2, ∃ x, x % 2 = 1 ∧ 1 < x ∧
      ∀ j < B, 1 < syracuseIter j x ∧ wnafWeight w (syracuseIter j x : ℤ) = 2) :=
  ⟨wnaf7_exact_minimax_escape_time_eq_66.1,
   wnaf7_exact_minimax_escape_time_eq_66.2,
   fun _ _ h1 h2 hK hcyc => wnaf7_all_K_cycle_max_weight_ge_three h1 h2 hK hcyc,
   wnaf_weight_two_escape_time_unbounded⟩

end DoubleFalsificationAndCapstone

end HighWidthForwardWNAFSevenStrictDAG

end
