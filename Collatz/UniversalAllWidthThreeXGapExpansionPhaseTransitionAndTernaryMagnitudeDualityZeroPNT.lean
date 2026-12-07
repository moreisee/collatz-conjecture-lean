module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.ModEq

/-!
# Phase 25 Pillar 2 Wave 26: Universal All-`(w, m)` `3x` Gap-Expansion & `w = 3 → 4` Phase-Transition Dichotomy, Complete `wNAF_3` All-`W` `100%`-Capped Acyclicity, & Exact Universal Ternary `tNAF_w` Magnitude/No-Splitting Duality (`∀ w, ∀ m, ∀ W`)

This 100% pure-theory, BST-free standalone module proves the complete universal carry-expansion
dichotomy across ALL binary widths `w ≥ 2`, ALL ternary widths `w ≥ 1`, and ALL weights `m, W ≥ 1`
(ZERO valley sieves, ZERO `2^{71}`, ZERO Baker/Rhin/PNT, ZERO odd-integer census):

1. **Universal All-`(w, m)` `3x` Gap-Expansion Theorem (`§1`, `∀ w ≥ 2, ∀ m ≥ 1, ∀ G`)**:
   Via a single unified `2`-adic telescoping proof, for EVERY width `w ≥ 2`, EVERY weight `m ≥ 1`,
   and EVERY odd integer `A` of `w`-NAF weight `≤ m` whose internal gaps are all `≤ G`, EVERY gap
   `g` of `3 * A` satisfies:
   $$\mathrm{maxGap}_w(3 \cdot A) \;\le\; \begin{cases}
       \max(2 m,\; G - 1) & \text{if } w = 2, \\
       \max(3 m,\; G) & \text{if } w = 3, \\
       \max(m \cdot w,\; G + (w - 2)) & \text{if } w \ge 4.
     \end{cases}$$
2. **Complete Analytical Sharpness & Exact `w = 3 → 4` Phase-Transition Dichotomy (`§1`)**:
   - **Every Pair `(w, m)` Attains `m * w` (`wnaf_mul3_all_wm_sharpness`, `∀ w ≥ 2, ∀ m ≥ 1`)**:
     With `s := if w % 2 = 0 ∨ m % 2 = 0 then 1 else -1`, `A_{w, m} := (2^(m*w) - s) / 3` has
     `wnafWeight w A_{w, m} = m` and `3 * A_{w, m} = -s + 2^(m*w)` (gap `= m * w` EXACTLY!).
   - **`w = 3` All-`m` `3m + 1` No-Splitting & All-`W` `100%`-Capped Strict Tripling**:
     For EVERY `m ≥ 1` and `C ≥ 3m + 1`, `3 * A` NEVER creates a gap `≥ C`, proving `100%`-capped
     top-chunk strict tripling `B' = 3 B > B` for EVERY `wNAF_3` weight `W ≥ 2` at `C ≥ max 7 (3W - 2)`!
   - **Sharp `w ≥ 4` Breakdown (`∀ w ≥ 4, ∀ C ≥ 2w`)**:
     * At weight `m = 3`, `X = -(2^(w-1) - 1) + 2^(w+1) + 2^(w + C)` has all gaps `< C` yet `3 * X`
       creates a gap `= C` (so NO finite cap prevents weight-`3` splitting at any `w ≥ 4`!).
     * At weight `m = 4`, `X = A_lo + 2^(2w + G)` has max gap `= G` yet `3 * X` achieves the EXACT
       full stretch `G + (w - 2)` for EVERY `w ≥ 4` and EVERY `G ≥ 2w`!
3. **Complete Universal Ternary `tNAF_w` Carry-Dynamics Theory (`§2`, `∀ w ≥ 1, ∀ m ≥ 1`)**:
   - **Exact Sharp `tNAF_w` Magnitude Band (`tnaf_exact_magnitude_band`, `∀ w ≥ 1, 3 ∤ x`)**:
     $$3^{\mathrm{tnafTop}_w(x)} + 1 \;\le\; 2 \cdot |x| \;\le\; 3^{\mathrm{tnafTop}_w(x) + w} - 1$$
     (both endpoints exact equalities for every `w ≥ 1`!).
   - **Universal Backward Ternary `2^v`-Shift Gap-Shrinkage Law (`∀ w ≥ 1, ∀ v ≥ 1`)**:
     Exact universal bounds linking `tnafTop w aOut` and `tnafTop w A` whenever `3 * aOut + 1 = 2^v * A`
     (including sharp `t_A - 1 ≤ tnafTop 1 aOut ≤ t_A` for Balanced Ternary `v = 1`).
   - **Universal All-`m` Balanced Ternary `2x` Gap-Expansion & `m + 1` No-Splitting Law**:
     Via the exact `3`-adic dual telescoping proof, `maxGap_BT(2 * A) ≤ max m G` for EVERY `m ≥ 1`,
     attained sharply for EVERY `m ≥ 1` at `A_m = (3^m - 1) / 2` (`2 * A_m = -1 + 3^m`, gap `= m`)!
4. **Mandatory Double Falsification (`§3`)**:
   - Integral `3x - 1` cycles `{5, 7}` & `{17..91}` (ALL `9` nodes inside `wNAF_3 ≤ 3`, `wNAF_4 ≤ 2`, & `BT ≤ 5`)
     AND primitive positive `ℤ_{(2)}` rational `3x + 1` cycles (`5/7`, `1/5`, `19/23`).
-/

@[expose] public section

namespace UniversalGapExpansionAndTernaryDuality

/-! ## §0. Self-Contained Binary `w`-NAF (`∀ w ≥ 2`) & Exact `(2^w - 1)` Magnitude Band -/

section BinaryWNAFBase

def twoValAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 0 then 1 + twoValAux fuel (n / 2) else 0

def twoVal (n : ℕ) : ℕ := twoValAux n n

def stripTwosAux : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then stripTwosAux fuel (n / 2) else n

def stripTwos (n : ℕ) : ℕ := stripTwosAux n n

private theorem twoValAux_mul_stripTwosAux :
    ∀ (f n : ℕ), 0 < n → n ≤ f →
      2 ^ twoValAux f n * stripTwosAux f n = n ∧ stripTwosAux f n % 2 = 1 := by
  intro f; induction f with
  | zero => intro n hn hle; omega
  | succ f ih =>
    intro n hn hle
    simp only [twoValAux, stripTwosAux]
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte]
      obtain ⟨hpm, hso⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨?_, hso⟩
      rw [pow_add, pow_one, mul_assoc, hpm]; omega
    · simp only [hev, ↓reduceIte]
      exact ⟨by simp, by omega⟩

theorem twoVal_mul_stripTwos {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * stripTwos n = n ∧ stripTwos n % 2 = 1 :=
  twoValAux_mul_stripTwosAux n n hn le_rfl

def wdig (w : ℕ) (x : ℤ) : ℤ :=
  let r := x % ((2 ^ w : ℕ) : ℤ)
  if r < ((2 ^ (w - 1) : ℕ) : ℤ) then r else r - ((2 ^ w : ℕ) : ℤ)

def wquot (w : ℕ) (x : ℤ) : ℤ :=
  (x - wdig w x) / ((2 ^ w : ℕ) : ℤ)

def wnafWeightAux (w : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | fuel + 1, x =>
    if x = 0 then 0
    else if x % 2 = 0 then wnafWeightAux w fuel (x / 2)
    else 1 + wnafWeightAux w fuel (wquot w x)

def wnafWeight (w : ℕ) (x : ℤ) : ℕ := wnafWeightAux w x.natAbs x

def wnafTopAux (w : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | fuel + 1, x =>
    if x = 0 then 0
    else if x % 2 = 0 then 1 + wnafTopAux w fuel (x / 2)
    else
      let q := wquot w x
      if q = 0 then 0 else w + wnafTopAux w fuel q

def wnafTop (w : ℕ) (x : ℤ) : ℕ := wnafTopAux w x.natAbs x

def wnafEncodeAux (w C : ℕ) : ℕ → ℕ → ℤ → List (ℕ × ℤ)
  | 0, _, _ => []
  | fuel + 1, gap, x =>
    if x = 0 then []
    else if x % 2 = 0 then wnafEncodeAux w C fuel (gap + 1) (x / 2)
    else (min gap C, wdig w x) :: wnafEncodeAux w C fuel w (wquot w x)

def wnafEncode (w C : ℕ) (x : ℤ) : ℤ × List (ℕ × ℤ) :=
  (wdig w x, wnafEncodeAux w C x.natAbs w (wquot w x))

private theorem two_pow_w_eq {w : ℕ} (hw : 2 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  have : w = (w - 1) + 1 := by omega
  conv_lhs => rw [this, pow_succ']

theorem wdig_add_mul_wquot (w : ℕ) (x : ℤ) :
    wdig w x + ((2 ^ w : ℕ) : ℤ) * wquot w x = x := by
  have hdvd : ((2 ^ w : ℕ) : ℤ) ∣ (x - wdig w x) := by
    unfold wdig; dsimp only
    split_ifs
    · exact ⟨x / ((2 ^ w : ℕ) : ℤ), by have := Int.mul_ediv_add_emod x ((2 ^ w : ℕ) : ℤ); linarith⟩
    · exact ⟨x / ((2 ^ w : ℕ) : ℤ) + 1, by have := Int.mul_ediv_add_emod x ((2 ^ w : ℕ) : ℤ); linarith⟩
  have hmul : ((2 ^ w : ℕ) : ℤ) * wquot w x = x - wdig w x := Int.mul_ediv_cancel' hdvd
  linarith

theorem wdig_odd_props {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0) :
    wdig w x ≠ 0 ∧ wdig w x % 2 ≠ 0 ∧
    -((2 ^ (w - 1) : ℕ) : ℤ) < wdig w x ∧ wdig w x < ((2 ^ (w - 1) : ℕ) : ℤ) ∧
    (wdig w x).natAbs < 2 ^ (w - 1) := by
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_w_eq hw
  have hpos : (0 : ℤ) < ((2 ^ w : ℕ) : ℤ) := by positivity
  have hr0 : 0 ≤ x % ((2 ^ w : ℕ) : ℤ) := Int.emod_nonneg x (ne_of_gt hpos)
  have hr1 : x % ((2 ^ w : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := Int.emod_lt_of_pos x hpos
  have hrmod2 : (x % ((2 ^ w : ℕ) : ℤ)) % 2 ≠ 0 := by
    have hdvd2 : (2 : ℤ) ∣ ((2 ^ w : ℕ) : ℤ) := by
      exact_mod_cast (show 2 ∣ 2 ^ w by rw [h2w]; exact dvd_mul_right 2 _)
    obtain ⟨q, hq⟩ := hdvd2
    have hdiv : 2 * (q * (x / ((2 ^ w : ℕ) : ℤ))) + x % ((2 ^ w : ℕ) : ℤ) = x := by
      calc 2 * (q * (x / ((2 ^ w : ℕ) : ℤ))) + x % ((2 ^ w : ℕ) : ℤ)
          = ((2 ^ w : ℕ) : ℤ) * (x / ((2 ^ w : ℕ) : ℤ)) + x % ((2 ^ w : ℕ) : ℤ) := by rw [hq]; ring
        _ = x := Int.mul_ediv_add_emod x _
    omega
  have hcast : ((2 ^ w : ℕ) : ℤ) = 2 * ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast h2w
  have hH_ev : ((2 ^ (w - 1) : ℕ) : ℤ) % 2 = 0 := by
    have : 2 ∣ 2 ^ (w - 1) := by
      have h1 : w - 1 = (w - 2) + 1 := by omega
      rw [h1, pow_succ']; exact dvd_mul_right 2 _
    exact_mod_cast Nat.mod_eq_zero_of_dvd this
  unfold wdig; dsimp only
  split_ifs with hlt
  · refine ⟨by omega, hrmod2, by omega, hlt, by omega⟩
  · have hne : x % ((2 ^ w : ℕ) : ℤ) ≠ ((2 ^ (w - 1) : ℕ) : ℤ) := by intro heq; rw [heq] at hrmod2; exact hrmod2 hH_ev
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem wdig_eq_self_of_bounds {w : ℕ} (hw : 2 ≤ w) {d : ℤ}
    (hlo : -((2 ^ (w - 1) : ℕ) : ℤ) < d) (hhi : d < ((2 ^ (w - 1) : ℕ) : ℤ)) :
    wdig w d = d := by
  have h2w : ((2 ^ w : ℕ) : ℤ) = 2 * ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast two_pow_w_eq hw
  unfold wdig; dsimp only
  by_cases hd0 : 0 ≤ d
  · have hmod : d % ((2 ^ w : ℕ) : ℤ) = d := Int.emod_eq_of_lt hd0 (by omega)
    rw [hmod]; simp only [hhi, ↓reduceIte]
  · have hmod : d % ((2 ^ w : ℕ) : ℤ) = d + ((2 ^ w : ℕ) : ℤ) := by
      have h1 : (d + ((2 ^ w : ℕ) : ℤ)) % ((2 ^ w : ℕ) : ℤ) = d + ((2 ^ w : ℕ) : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rwa [Int.add_emod_right] at h1
    rw [hmod]
    have hge : ¬ d + ((2 ^ w : ℕ) : ℤ) < ((2 ^ (w - 1) : ℕ) : ℤ) := by omega
    simp only [hge, ↓reduceIte]; omega

theorem wquot_of_wdig_eq (w : ℕ) {d : ℤ} (h : wdig w d = d) : wquot w d = 0 := by
  unfold wquot; rw [h, sub_self, Int.zero_ediv]

theorem wdig_add_mul (w : ℕ) (a b : ℤ) :
    wdig w (a + ((2 ^ w : ℕ) : ℤ) * b) = wdig w a := by
  unfold wdig; simp [Int.add_mul_emod_self_left]

theorem wquot_add_mul (w : ℕ) (a b : ℤ) :
    wquot w (a + ((2 ^ w : ℕ) : ℤ) * b) = wquot w a + b := by
  have hpos : (0 : ℤ) < ((2 ^ w : ℕ) : ℤ) := by positivity
  unfold wquot; rw [wdig_add_mul]
  have h1 : a + ((2 ^ w : ℕ) : ℤ) * b - wdig w a = (a - wdig w a) + b * ((2 ^ w : ℕ) : ℤ) := by ring
  rw [h1, Int.add_mul_ediv_right _ _ (ne_of_gt hpos)]

theorem wquot_natAbs_lt {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0) :
    (wquot w x).natAbs < x.natAbs := by
  obtain ⟨_, _, _, _, hdabs⟩ := wdig_odd_props hw hodd
  have hdecomp := wdig_add_mul_wquot w x
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_w_eq hw
  have hxne : x ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hxne
  have hmul : 2 ^ w * (wquot w x).natAbs ≤ x.natAbs + (wdig w x).natAbs := by
    have h1 : (((2 ^ w : ℕ) : ℤ) * wquot w x).natAbs = 2 ^ w * (wquot w x).natAbs := by
      rw [Int.natAbs_mul]; rfl
    rw [← h1, show ((2 ^ w : ℕ) : ℤ) * wquot w x = x - wdig w x by linarith]
    omega
  by_cases hlt : x.natAbs < 2 ^ (w - 1)
  · have hd : wdig w x = x := wdig_eq_self_of_bounds hw (by omega) (by omega)
    rw [wquot_of_wdig_eq w hd]; simp; omega
  · have h4 : 4 ≤ 2 ^ w := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw)
    have : 2 ^ w * (wquot w x).natAbs < 2 ^ w * x.natAbs := by
      have : 2 * x.natAbs < 2 ^ w * x.natAbs := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    exact Nat.lt_of_mul_lt_mul_left this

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
        · simp only [hev, ↓reduceIte]; exact ih (by omega) (by omega)
        · simp only [hev, ↓reduceIte]
          have hq := wquot_natAbs_lt hw hev
          exact congrArg (1 + ·) (ih (by omega) (by omega))

theorem wnafWeight_zero (w : ℕ) : wnafWeight w 0 = 0 := rfl

theorem wnafWeight_even {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hev : x % 2 = 0) :
    wnafWeight w x = wnafWeight w (x / 2) := by
  by_cases hx : x = 0
  · subst hx; rfl
  · have hpos : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
    unfold wnafWeight
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hpos
    rw [show x.natAbs = f + 1 by omega]
    simp only [wnafWeightAux, hx, hev, ↓reduceIte]
    exact wnafWeightAux_eq hw (by omega) le_rfl

theorem wnafWeight_odd {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0) :
    wnafWeight w x = 1 + wnafWeight w (wquot w x) := by
  have hx : x ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
  have hpos : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
  have hq := wquot_natAbs_lt hw hodd
  unfold wnafWeight
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hpos
  rw [show x.natAbs = f + 1 by omega]
  simp only [wnafWeightAux, hx, hodd, ↓reduceIte]
  exact congrArg (1 + ·) (wnafWeightAux_eq hw (by omega) le_rfl)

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
          exact congrArg (1 + ·) (ih (by omega) (by omega))
        · simp only [hev, ↓reduceIte]
          by_cases hq : wquot w x = 0
          · simp only [hq, ↓reduceIte]
          · simp only [hq, ↓reduceIte]
            have hqlt := wquot_natAbs_lt hw hev
            exact congrArg (w + ·) (ih (by omega) (by omega))

theorem wnafTop_even {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hx : x ≠ 0) (hev : x % 2 = 0) :
    wnafTop w x = 1 + wnafTop w (x / 2) := by
  have hpos : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
  unfold wnafTop
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hpos
  rw [show x.natAbs = f + 1 by omega]
  simp only [wnafTopAux, hx, hev, ↓reduceIte]
  exact congrArg (1 + ·) (wnafTopAux_eq hw (by omega) le_rfl)

theorem wnafTop_odd_zero {w : ℕ} {x : ℤ} (hodd : x % 2 ≠ 0) (hq : wquot w x = 0) :
    wnafTop w x = 0 := by
  have hx : x ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
  have hpos : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
  unfold wnafTop
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hpos
  rw [show x.natAbs = f + 1 by omega]
  simp only [wnafTopAux, hx, hodd, hq, ↓reduceIte]

theorem wnafTop_odd_ne {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0) (hq : wquot w x ≠ 0) :
    wnafTop w x = w + wnafTop w (wquot w x) := by
  have hx : x ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
  have hpos : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
  have hqlt := wquot_natAbs_lt hw hodd
  unfold wnafTop
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hpos
  rw [show x.natAbs = f + 1 by omega]
  simp only [wnafTopAux, hx, hodd, hq, ↓reduceIte]
  exact congrArg (w + ·) (wnafTopAux_eq hw (by omega) le_rfl)

theorem wnafTop_two_pow_mul {w : ℕ} (hw : 2 ≤ w) :
    ∀ (k : ℕ) {x : ℤ}, x ≠ 0 → wnafTop w ((2 : ℤ) ^ k * x) = k + wnafTop w x := by
  intro k; induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have hne : (2 : ℤ) ^ (k + 1) * x ≠ 0 := mul_ne_zero (by positivity) hx
    have hev : ((2 : ℤ) ^ (k + 1) * x) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
    have hdiv : ((2 : ℤ) ^ (k + 1) * x) / 2 = (2 : ℤ) ^ k * x := by
      rw [pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
    rw [wnafTop_even hw hne hev, hdiv, ih hx]; omega

theorem wnafWeight_two_pow_mul {w : ℕ} (hw : 2 ≤ w) :
    ∀ (k : ℕ) (x : ℤ), wnafWeight w ((2 : ℤ) ^ k * x) = wnafWeight w x := by
  intro k; induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    have hev : ((2 : ℤ) ^ (k + 1) * x) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
    have hdiv : ((2 : ℤ) ^ (k + 1) * x) / 2 = (2 : ℤ) ^ k * x := by
      rw [pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
    rw [wnafWeight_even hw hev, hdiv, ih]

theorem wnaf_isolation {w : ℕ} (hw : 2 ≤ w) :
    ∀ {A B : ℤ} {g : ℕ}, A ≠ 0 → B ≠ 0 → wnafTop w A + w ≤ g →
      A + (2 : ℤ) ^ g * B ≠ 0 ∧
      wnafWeight w (A + (2 : ℤ) ^ g * B) = wnafWeight w A + wnafWeight w B ∧
      wnafTop w (A + (2 : ℤ) ^ g * B) = g + wnafTop w B := by
  have hall : ∀ (n : ℕ) {A B : ℤ} {g : ℕ}, A.natAbs ≤ n → A ≠ 0 → B ≠ 0 → wnafTop w A + w ≤ g →
      A + (2 : ℤ) ^ g * B ≠ 0 ∧
      wnafWeight w (A + (2 : ℤ) ^ g * B) = wnafWeight w A + wnafWeight w B ∧
      wnafTop w (A + (2 : ℤ) ^ g * B) = g + wnafTop w B := by
    intro n; induction n with
    | zero => intro A _ _ hle hAne; omega
    | succ n ih =>
      intro A B g hle hAne hBne hgap
      by_cases hev : A % 2 = 0
      · have htopA := wnafTop_even hw hAne hev
        obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
        rw [show 1 + g' = g' + 1 by omega] at hgap ⊢
        have hsum_ev : (A + (2 : ℤ) ^ (g' + 1) * B) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
        have hsum_div : (A + (2 : ℤ) ^ (g' + 1) * B) / 2 = A / 2 + (2 : ℤ) ^ g' * B := by
          have hA2 : A = 2 * (A / 2) := by omega
          conv_lhs => rw [hA2, pow_succ', mul_assoc, ← mul_add]
          exact Int.mul_ediv_cancel_left _ (by decide)
        obtain ⟨hsub_ne, hsub_wt, hsub_top⟩ :=
          ih (A := A / 2) (B := B) (g := g') (by omega) (by omega) hBne (by omega)
        have hne : A + (2 : ℤ) ^ (g' + 1) * B ≠ 0 := by intro h0; rw [h0] at hsum_div; exact hsub_ne hsum_div.symm
        refine ⟨hne, ?_, ?_⟩
        · rw [wnafWeight_even hw hsum_ev, hsum_div, hsub_wt, wnafWeight_even hw hev]
        · rw [wnafTop_even hw hne hsum_ev, hsum_div, hsub_top]; omega
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show w ≤ g by omega)
        have hpow : (2 : ℤ) ^ g = ((2 ^ w : ℕ) : ℤ) * (2 : ℤ) ^ k := by rw [hk, pow_add]; push_cast; rfl
        have hsum_odd : (A + (2 : ℤ) ^ g * B) % 2 ≠ 0 := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        have hsum_ne : A + (2 : ℤ) ^ g * B ≠ 0 := by intro h0; rw [h0] at hsum_odd; simp at hsum_odd
        have hq : wquot w (A + (2 : ℤ) ^ g * B) = wquot w A + (2 : ℤ) ^ k * B := by rw [hpow, mul_assoc, wquot_add_mul]
        by_cases hqA : wquot w A = 0
        · rw [hqA, zero_add] at hq
          have hqne : (2 : ℤ) ^ k * B ≠ 0 := mul_ne_zero (by positivity) hBne
          refine ⟨hsum_ne, ?_, ?_⟩
          · rw [wnafWeight_odd hw hsum_odd, hq, wnafWeight_two_pow_mul hw, wnafWeight_odd hw hev, hqA, wnafWeight_zero]
          · rw [wnafTop_odd_ne hw hsum_odd (by rwa [hq]), hq, wnafTop_two_pow_mul hw k hBne]; omega
        · have htopA := wnafTop_odd_ne hw hev hqA
          have hqlt := wquot_natAbs_lt hw hev
          obtain ⟨hsub_ne, hsub_wt, hsub_top⟩ :=
            ih (A := wquot w A) (B := B) (g := k) (by omega) hqA hBne (by omega)
          refine ⟨hsum_ne, ?_, ?_⟩
          · rw [wnafWeight_odd hw hsum_odd, hq, hsub_wt, wnafWeight_odd hw hev]; omega
          · rw [wnafTop_odd_ne hw hsum_odd (by rwa [hq]), hq, hsub_top]; omega
  intro A B g; exact hall A.natAbs le_rfl

/-- Uncapped exact `w`-NAF realization (exact gaps `g ≥ w`, no artificial cap). -/
inductive WExact (w : ℕ) : ℤ → List (ℕ × ℤ) → ℤ → Prop
  | single (d₀ : ℤ) : wdig w d₀ = d₀ → d₀ % 2 ≠ 0 → WExact w d₀ [] d₀
  | step (d₀ d₁ : ℤ) (g : ℕ) (rest : List (ℕ × ℤ)) (y : ℤ) :
      wdig w d₀ = d₀ → d₀ % 2 ≠ 0 → w ≤ g →
      WExact w d₁ rest y →
      WExact w d₀ ((g, d₁) :: rest) (d₀ + (2 : ℤ) ^ g * y)

theorem wExact_props {w : ℕ} (hw : 2 ≤ w) {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}
    (h : WExact w d₀ rest x) :
    x ≠ 0 ∧ x % 2 ≠ 0 ∧ wdig w x = d₀ ∧ wnafWeight w x = rest.length + 1 ∧
    wdig w d₀ = d₀ ∧ d₀ % 2 ≠ 0 ∧
    (∀ p ∈ rest, w ≤ p.1 ∧ wdig w p.2 = p.2 ∧ p.2 % 2 ≠ 0) := by
  induction h with
  | single d₀ hd hodd =>
    have hq := wquot_of_wdig_eq w hd
    have hne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
    refine ⟨hne, hodd, hd, ?_, hd, hodd, by simp⟩
    rw [wnafWeight_odd hw hodd, hq, wnafWeight_zero]; rfl
  | step d₀ d₁ g rest y hd hodd hgr hy ih =>
    obtain ⟨hyne, _, _, hywt, hd₁, hd₁odd, hrest_p⟩ := ih
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
    have htop0 : wnafTop w d₀ + w ≤ g := by
      rw [wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd), zero_add]; exact hgr
    obtain ⟨hxne, hxwt, _⟩ := wnaf_isolation hw hdne hyne htop0
    have hxodd : (d₀ + (2 : ℤ) ^ g * y) % 2 ≠ 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
    have hdig : wdig w (d₀ + (2 : ℤ) ^ g * y) = d₀ := by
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
      · exact ⟨hgr, hd₁, hd₁odd⟩
      · exact hrest_p p hp'

theorem wExact_wnafEncode_exists {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0) :
    ∃ d₀ rest, WExact w d₀ rest x := by
  have hall : ∀ (n : ℕ) (x : ℤ), x.natAbs ≤ n → x % 2 ≠ 0 → ∃ d₀ rest, WExact w d₀ rest x := by
    intro n; induction n with
    | zero => intro x hle hodd; omega
    | succ n ih =>
      intro x hle hodd
      obtain ⟨_, hdodd, hlo, hhi, _⟩ := wdig_odd_props hw hodd
      have hdidem : wdig w (wdig w x) = wdig w x := wdig_eq_self_of_bounds hw hlo hhi
      by_cases hq0 : wquot w x = 0
      · have hx : x = wdig w x := by have := wdig_add_mul_wquot w x; rw [hq0, mul_zero, add_zero] at this; exact this.symm
        refine ⟨wdig w x, [], ?_⟩
        conv_rhs => rw [hx]
        exact WExact.single _ hdidem hdodd
      · have hqlt := wquot_natAbs_lt hw hodd
        have hqpos : 0 < (wquot w x).natAbs := Int.natAbs_pos.mpr hq0
        obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos hqpos
        set e := twoVal (wquot w x).natAbs
        set y : ℤ := wquot w x / ((2 ^ e : ℕ) : ℤ)
        have hdvd : ((2 ^ e : ℕ) : ℤ) ∣ wquot w x := Int.natCast_dvd.mpr ⟨stripTwos (wquot w x).natAbs, hpm.symm⟩
        have hqy : wquot w x = (2 : ℤ) ^ e * y := by
          have h1 := Int.mul_ediv_cancel' hdvd
          change ((2 ^ e : ℕ) : ℤ) * y = wquot w x at h1
          have hcast : ((2 ^ e : ℕ) : ℤ) = (2 : ℤ) ^ e := by push_cast; rfl
          rw [hcast] at h1; exact h1.symm
        have hyabs : y.natAbs = stripTwos (wquot w x).natAbs := by
          have h1 : 2 ^ e * y.natAbs = (wquot w x).natAbs := by
            have := congrArg Int.natAbs hqy
            rw [Int.natAbs_mul, Int.natAbs_pow] at this; exact this.symm
          exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (h1.trans hpm.symm)
        have hyodd : y % 2 ≠ 0 := by omega
        have hyle : y.natAbs ≤ (wquot w x).natAbs := by rw [← hpm, ← hyabs]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
        obtain ⟨d₁, rest, hy⟩ := ih y (by omega) hyodd
        have hxeq : x = wdig w x + (2 : ℤ) ^ (w + e) * y := by
          have := wdig_add_mul_wquot w x
          rw [hqy] at this
          have h2w : ((2 ^ w : ℕ) : ℤ) = (2 : ℤ) ^ w := by push_cast; rfl
          rw [h2w, ← mul_assoc, ← pow_add] at this; exact this.symm
        refine ⟨wdig w x, (w + e, d₁) :: rest, ?_⟩
        conv_rhs => rw [hxeq]
        exact WExact.step _ d₁ (w + e) rest y hdidem hdodd (by omega) hy
  exact hall x.natAbs x le_rfl hodd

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
        · simp only [hev, ↓reduceIte]; exact ih (by omega) (by omega)
        · simp only [hev, ↓reduceIte]
          have hq := wquot_natAbs_lt hw hev
          exact congrArg _ (ih (by omega) (by omega))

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

theorem wExact_wnafEncode {w C : ℕ} (hw : 2 ≤ w) {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}
    (h : WExact w d₀ rest x) :
    wnafEncode w C x = (d₀, rest.map (fun p => (min p.1 C, p.2))) := by
  induction h with
  | single d₀ hd hodd =>
    unfold wnafEncode; rw [hd, wquot_of_wdig_eq w hd, wnafEncodeAux_zero]; rfl
  | step d₀ d₁ g rest y hd hodd hgr hy ih =>
    obtain ⟨hyne, hyodd, hydig, _, _, _, _⟩ := wExact_props hw hy
    have hpow : (2 : ℤ) ^ g = ((2 ^ w : ℕ) : ℤ) * (2 : ℤ) ^ (g - w) := by
      have : ((2 ^ w : ℕ) : ℤ) = (2 : ℤ) ^ w := by push_cast; rfl
      rw [this, ← pow_add, show w + (g - w) = g by omega]
    have hx_odd : (d₀ + (2 : ℤ) ^ g * y) % 2 ≠ 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
    have hx_dig : wdig w (d₀ + (2 : ℤ) ^ g * y) = d₀ := by rw [hpow, mul_assoc, wdig_add_mul, hd]
    have hx_q : wquot w (d₀ + (2 : ℤ) ^ g * y) = (2 : ℤ) ^ (g - w) * y := by
      rw [hpow, mul_assoc, wquot_add_mul, wquot_of_wdig_eq w hd, zero_add]
    have hq_le : ((2 : ℤ) ^ (g - w) * y).natAbs ≤ (d₀ + (2 : ℤ) ^ g * y).natAbs := by
      have hlt := wquot_natAbs_lt hw hx_odd; rw [hx_q] at hlt; omega
    unfold wnafEncode
    rw [hx_dig, hx_q, wnafEncodeAux_two_pow_mul hw (g - w) w (d₀ + (2 : ℤ) ^ g * y).natAbs y hq_le hyodd]
    rw [show w + (g - w) = g by omega, hydig]
    have hih : wnafEncodeAux w C (wquot w y).natAbs w (wquot w y) = rest.map (fun p => (min p.1 C, p.2)) := by
      unfold wnafEncode at ih
      exact (wnafEncodeAux_eq hw le_rfl (by have := wquot_natAbs_lt hw hyodd; omega)).trans (Prod.mk.inj ih).2
    rw [hih]; rfl

/-- Exact sharp `(2^w - 1)` `w`-NAF magnitude band (`∀ w ≥ 2, ∀ x` odd). -/
theorem wnaf_exact_magnitude_band {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0) :
    2 ^ (wnafTop w x + w - 1) + (2 ^ (w - 1) - 1) ≤ (2 ^ w - 1) * x.natAbs ∧
    (2 ^ w - 1) * x.natAbs ≤ (2 ^ (w - 1) - 1) * (2 ^ (wnafTop w x + w) - 1) := by
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_w_eq hw
  have hHge2 : 2 ≤ 2 ^ (w - 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hall : ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {z : ℤ}, WExact w d₀ rest z →
      2 ^ (wnafTop w z + w - 1) + (2 ^ (w - 1) - 1) ≤ (2 ^ w - 1) * z.natAbs ∧
      (2 ^ w - 1) * z.natAbs ≤ (2 ^ (w - 1) - 1) * (2 ^ (wnafTop w z + w) - 1) := by
    intro d₀ rest z hrec
    induction hrec with
    | single d₀ hd hodd₀ =>
      have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd₀; simp at hodd₀
      obtain ⟨_, _, _, _, hdabs⟩ := wdig_odd_props hw hodd₀; rw [hd] at hdabs
      rw [wnafTop_odd_zero hodd₀ (wquot_of_wdig_eq w hd), zero_add]
      have h1 : 1 ≤ d₀.natAbs := Int.natAbs_pos.mpr hdne
      have h2 : d₀.natAbs ≤ 2 ^ (w - 1) - 1 := by omega
      refine ⟨by have := Nat.le_mul_of_pos_right (2 ^ w - 1) h1; omega,
        (Nat.mul_le_mul_left (2 ^ w - 1) h2).trans_eq (Nat.mul_comm _ _)⟩
    | step d₀ d₁ g rest y hd hodd₀ hgr hy ih =>
      obtain ⟨hyne, _, _, _, _, _, _⟩ := wExact_props hw hy
      have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd₀; simp at hodd₀
      obtain ⟨_, _, _, _, hdabs⟩ := wdig_odd_props hw hodd₀; rw [hd] at hdabs
      have htop0 : wnafTop w d₀ = 0 := wnafTop_odd_zero hodd₀ (wquot_of_wdig_eq w hd)
      have htop := (wnaf_isolation hw hdne hyne (g := g) (by omega)).2.2
      rw [htop]
      obtain ⟨hlo_y, hhi_y⟩ := ih
      set ty := wnafTop w y
      have hpow_g : 2 ^ w ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) hgr
      have htri_hi : (d₀ + (2 : ℤ) ^ g * y).natAbs ≤ d₀.natAbs + 2 ^ g * y.natAbs := by
        have h1 := Int.natAbs_add_le d₀ ((2 : ℤ) ^ g * y); rw [Int.natAbs_mul, Int.natAbs_pow] at h1; exact h1
      have htri_lo : 2 ^ g * y.natAbs ≤ (d₀ + (2 : ℤ) ^ g * y).natAbs + d₀.natAbs := by
        have h1 := Int.natAbs_add_le (d₀ + (2 : ℤ) ^ g * y) (-d₀)
        have h2 : d₀ + (2 : ℤ) ^ g * y + -d₀ = (2 : ℤ) ^ g * y := by ring
        rw [h2, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow] at h1; exact h1
      have hd_le : d₀.natAbs ≤ 2 ^ (w - 1) - 1 := by omega
      have hpow1 : 2 ^ g * 2 ^ (ty + w - 1) = 2 ^ (g + ty + w - 1) := by rw [← pow_add]; congr 1; omega
      have hpow2 : 2 ^ g * 2 ^ (ty + w) = 2 ^ (g + ty + w) := by rw [← pow_add]; congr 1; omega
      refine ⟨?_, ?_⟩
      · have hm_lo := Nat.mul_le_mul_left (2 ^ g) hlo_y
        have hm_d := Nat.mul_le_mul_left (2 ^ w - 1) hd_le
        have hm_tri : (2 ^ w - 1) * (2 ^ g * y.natAbs) ≤
            (2 ^ w - 1) * (d₀ + (2 : ℤ) ^ g * y).natAbs + (2 ^ w - 1) * d₀.natAbs := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ htri_lo
        have hmul_comm : 2 ^ g * ((2 ^ w - 1) * y.natAbs) = (2 ^ w - 1) * (2 ^ g * y.natAbs) := by ring
        have hstep_g : (2 ^ w - 1) * (2 ^ (w - 1) - 1) + (2 ^ (w - 1) - 1) ≤ 2 ^ g * (2 ^ (w - 1) - 1) := by
          have h1 := Nat.mul_le_mul_right (2 ^ (w - 1) - 1) hpow_g
          have h2 : (2 ^ w - 1) * (2 ^ (w - 1) - 1) + (2 ^ (w - 1) - 1) = 2 ^ w * (2 ^ (w - 1) - 1) := by
            zify [show 1 ≤ 2 ^ w by omega, show 1 ≤ 2 ^ (w - 1) by omega]; ring
          omega
        rw [Nat.mul_add, hpow1, hmul_comm] at hm_lo; omega
      · have hm_hi := Nat.mul_le_mul_left (2 ^ g) hhi_y
        have hm_d := Nat.mul_le_mul_left (2 ^ w - 1) hd_le
        have hm_tri : (2 ^ w - 1) * (d₀ + (2 : ℤ) ^ g * y).natAbs ≤
            (2 ^ w - 1) * d₀.natAbs + (2 ^ w - 1) * (2 ^ g * y.natAbs) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ htri_hi
        have hmul_comm : 2 ^ g * ((2 ^ w - 1) * y.natAbs) = (2 ^ w - 1) * (2 ^ g * y.natAbs) := by ring
        have hstep_g : (2 ^ w - 1) * (2 ^ (w - 1) - 1) + 2 ^ g * ((2 ^ (w - 1) - 1) * (2 ^ (ty + w) - 1)) ≤
            (2 ^ (w - 1) - 1) * (2 ^ (g + ty + w) - 1) := by
          have h1 : 1 ≤ 2 ^ (ty + w) := Nat.one_le_pow _ 2 (by decide)
          have h2 : 1 ≤ 2 ^ (g + ty + w) := Nat.one_le_pow _ 2 (by decide)
          have h3 := Nat.mul_le_mul_right (2 ^ (w - 1) - 1) hpow_g
          zify [show 1 ≤ 2 ^ w by omega, show 1 ≤ 2 ^ (w - 1) by omega, h1, h2] at hpow2 h3 ⊢
          have hid : ((2 : ℤ) ^ (w - 1) - 1) * ((2 : ℤ) ^ (g + ty + w) - 1) -
              (((2 : ℤ) ^ w - 1) * ((2 : ℤ) ^ (w - 1) - 1) + (2 : ℤ) ^ g * (((2 : ℤ) ^ (w - 1) - 1) * ((2 : ℤ) ^ (ty + w) - 1))) =
              (2 : ℤ) ^ g * ((2 : ℤ) ^ (w - 1) - 1) - (2 : ℤ) ^ w * ((2 : ℤ) ^ (w - 1) - 1) := by
            rw [← hpow2]; ring
          linarith only [h3, hid]
        rw [hmul_comm] at hm_hi; omega
  obtain ⟨d₀, rest, hx⟩ := wExact_wnafEncode_exists hw hodd
  exact hall hx

theorem wnaf_natAbs_lt {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0) :
    x.natAbs < 2 ^ (wnafTop w x + w - 1) := by
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_w_eq hw
  have hHge2 : 2 ≤ 2 ^ (w - 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hhi := (wnaf_exact_magnitude_band hw hodd).2
  have hpow : 2 ^ (wnafTop w x + w) = 2 * 2 ^ (wnafTop w x + w - 1) := by
    have : wnafTop w x + w = (wnafTop w x + w - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h1 : 1 ≤ 2 ^ (wnafTop w x + w - 1) := Nat.one_le_pow _ 2 (by decide)
  have hlt : (2 ^ (w - 1) - 1) * (2 ^ (wnafTop w x + w) - 1) < (2 ^ w - 1) * 2 ^ (wnafTop w x + w - 1) := by
    zify [show 1 ≤ 2 ^ w by omega, show 1 ≤ 2 ^ (w - 1) by omega, show 1 ≤ 2 ^ (wnafTop w x + w) by omega] at h2w hpow ⊢
    nlinarith only [h2w, hpow, hHge2, h1]
  have hmul : (2 ^ w - 1) * x.natAbs < (2 ^ w - 1) * 2 ^ (wnafTop w x + w - 1) := lt_of_le_of_lt hhi hlt
  exact Nat.lt_of_mul_lt_mul_left hmul

end BinaryWNAFBase

/-! ## §1. Universal All-`(w, m)` `3x` Gap-Expansion & Exact `w = 3 → 4` Phase-Transition Dichotomy -/

section UniversalGapExpansion

/-- Splitting an exact `w`-NAF representation at any absolute bit threshold `K > 0` into
digits strictly below `K` (`A_lo`, nonempty) and digits at positions `≥ K` (either `none` or `A_hi`
starting at `p_r ≥ K` with gap `p_r - wnafTop w A_lo` belonging to `rest`)! -/
private theorem wExact_split_pos {w : ℕ} (hw : 2 ≤ w) :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {A : ℤ}, WExact w d₀ rest A → ∀ (K : ℕ), 1 ≤ K →
      ∃ (A_lo : ℤ) (r_lo : List (ℕ × ℤ)),
        WExact w d₀ r_lo A_lo ∧
        wnafTop w A_lo < K ∧
        r_lo.length ≤ rest.length ∧
        (A = A_lo ∨
          ∃ (p_r : ℕ) (A_hi : ℤ),
            K ≤ p_r ∧ A_hi % 2 ≠ 0 ∧ A_hi ≠ 0 ∧
            A = A_lo + (2 : ℤ) ^ p_r * A_hi ∧
            (∃ q ∈ rest, q.1 = p_r - wnafTop w A_lo) ∧
            r_lo.length + 1 ≤ rest.length) := by
  intro d₀ rest A hA
  induction hA with
  | single d₀ hd hodd =>
    intro K hK
    have htop0 : wnafTop w d₀ = 0 := wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd)
    exact ⟨d₀, [], WExact.single d₀ hd hodd, by omega, le_rfl, Or.inl rfl⟩
  | step d₀ d₁ g rest y hd hodd hgr hy ih =>
    intro K hK
    obtain ⟨hyne, hyodd, _, _, _, _, _⟩ := wExact_props hw hy
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
    have htop0 : wnafTop w d₀ = 0 := wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd)
    by_cases hgK : K ≤ g
    · refine ⟨d₀, [], WExact.single d₀ hd hodd, by omega, Nat.zero_le _, Or.inr ⟨g, y, hgK, hyodd, hyne, rfl, ?_, by simp⟩⟩
      exact ⟨(g, d₁), List.mem_cons_self .., by omega⟩
    · obtain ⟨y_lo, ry_lo, hy_lo, hy_top, hry_len, hcases⟩ := ih (K - g) (by omega)
      have hylo_ne : y_lo ≠ 0 := (wExact_props hw hy_lo).1
      have hAlo : WExact w d₀ ((g, d₁) :: ry_lo) (d₀ + (2 : ℤ) ^ g * y_lo) :=
        WExact.step d₀ d₁ g ry_lo y_lo hd hodd hgr hy_lo
      have hAlo_top : wnafTop w (d₀ + (2 : ℤ) ^ g * y_lo) = g + wnafTop w y_lo :=
        (wnaf_isolation hw hdne hylo_ne (g := g) (by omega)).2.2
      have hAlo_lt : wnafTop w (d₀ + (2 : ℤ) ^ g * y_lo) < K := by clear hcases; omega
      refine ⟨d₀ + (2 : ℤ) ^ g * y_lo, (g, d₁) :: ry_lo, hAlo, hAlo_lt, Nat.succ_le_succ hry_len, ?_⟩
      rcases hcases with rfl | ⟨p_r, A_hi, hpr_ge, hAhi_odd, hAhi_ne, hy_eq, ⟨q, hqmem, hqeq⟩, hlen1⟩
      · exact Or.inl rfl
      · right
        have hqeq' : q.1 = g + p_r - wnafTop w (d₀ + (2 : ℤ) ^ g * y_lo) := by rw [hAlo_top]; omega
        refine ⟨g + p_r, A_hi, by omega, hAhi_odd, hAhi_ne, ?_, ⟨q, List.mem_cons_of_mem _ hqmem, hqeq'⟩, Nat.succ_le_succ hlen1⟩
        rw [hy_eq, pow_add]; ring

/-- Core `2`-adic telescoping step: if EVERY digit of `2^pos * A` sits at position `≥ t_U` and `< K`,
and `2^K ∣ (3 * (B + 2^pos * A) - U)` with `3 * (B + 2^pos * A) ≠ U`, then
`K ≤ pos + (rest.length + 1) * w`! -/
private theorem wnaf_two_adic_telescope {w : ℕ} (hw : 2 ≤ w) {U : ℤ} (hUodd : U % 2 ≠ 0) :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {A : ℤ}, WExact w d₀ rest A →
      ∀ (B : ℤ) (pos K : ℕ),
        wnafTop w U ≤ pos →
        pos + wnafTop w A < K →
        ((B = 0 ∧ pos = 0) ∨ (B % 2 ≠ 0 ∧ wnafTop w B + w ≤ pos)) →
        ((2 : ℤ) ^ K ∣ (3 * (B + (2 : ℤ) ^ pos * A) - U)) →
        3 * (B + (2 : ℤ) ^ pos * A) ≠ U →
        K ≤ pos + (rest.length + 1) * w := by
  intro d₀ rest A hA
  induction hA with
  | single d₀ hd hodd =>
    intro B pos K htU hltK hB hdvd hne
    have htop0 : wnafTop w d₀ = 0 := wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd)
    have hU_lt : U.natAbs < 2 ^ (wnafTop w U + w - 1) := wnaf_natAbs_lt hw hUodd
    have hS_lt : (B + (2 : ℤ) ^ pos * d₀).natAbs < 2 ^ (pos + w - 1) := by
      rcases hB with ⟨rfl, rfl⟩ | ⟨hBodd, hBgap⟩
      · simp only [zero_add, pow_zero, one_mul]
        have hd_lt : d₀.natAbs < 2 ^ (w - 1) := by
          have := (wdig_odd_props hw hodd).2.2.2.2; rwa [hd] at this
        simpa using hd_lt
      · have hBne : B ≠ 0 := by intro h0; rw [h0] at hBodd; simp at hBodd
        have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
        have hSodd : (B + (2 : ℤ) ^ pos * d₀) % 2 ≠ 0 := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ pos by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        have hStop := (wnaf_isolation hw hBne hdne hBgap).2.2
        have hlt := wnaf_natAbs_lt hw hSodd
        rwa [hStop, htop0, add_zero] at hlt
    have hpow_U : 2 ^ (wnafTop w U + w - 1) ≤ 2 ^ (pos + w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hdiff_lt : (3 * (B + (2 : ℤ) ^ pos * d₀) - U).natAbs < 2 ^ (pos + w + 1) := by
      have htri := Int.natAbs_add_le (3 * (B + (2 : ℤ) ^ pos * d₀)) (-U)
      rw [Int.natAbs_neg, Int.natAbs_mul] at htri
      have h1 : (3 * (B + (2 : ℤ) ^ pos * d₀) - U).natAbs ≤ 3 * (B + (2 : ℤ) ^ pos * d₀).natAbs + U.natAbs := by
        simpa [sub_eq_add_neg] using htri
      have h4 : 4 * 2 ^ (pos + w - 1) = 2 ^ (pos + w + 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
      omega
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr (by intro h0; rw [h0, mul_zero] at hq; exact hne (sub_eq_zero.mp hq))
    have habs : (3 * (B + (2 : ℤ) ^ pos * d₀) - U).natAbs = 2 ^ K * q.natAbs := by
      rw [hq, Int.natAbs_mul, Int.natAbs_pow]; rfl
    have h2K_lt : 2 ^ K < 2 ^ (pos + w + 1) := by
      have := Nat.le_mul_of_pos_right (2 ^ K) hq1; omega
    by_contra hgt
    simp only [List.length_nil, zero_add, one_mul] at hgt
    have : 2 ^ (pos + w + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  | step d₀ d₁ g rest y hd hodd hgr hy ih =>
    intro B pos K htU hltK hB hdvd hne
    obtain ⟨hyne, hyodd, _, _, _, _, _⟩ := wExact_props hw hy
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
    have htop0 : wnafTop w d₀ = 0 := wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd)
    have htopA := (wnaf_isolation hw hdne hyne (g := g) (by omega)).2.2
    set B' : ℤ := B + (2 : ℤ) ^ pos * d₀
    have hsum_eq : B + (2 : ℤ) ^ pos * (d₀ + (2 : ℤ) ^ g * y) = B' + (2 : ℤ) ^ (pos + g) * y := by
      dsimp only [B']; rw [pow_add]; ring
    rw [hsum_eq] at hdvd hne
    have hposg_lt : pos + g < K := by omega
    have hB'_dvd : (2 : ℤ) ^ (pos + g) ∣ (3 * B' - U) := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(2 : ℤ) ^ (K - (pos + g)) * q - 3 * y, ?_⟩
      have hexp : (2 : ℤ) ^ (pos + g) * (2 : ℤ) ^ (K - (pos + g)) = (2 : ℤ) ^ K := by
        rw [← pow_add, show pos + g + (K - (pos + g)) = K by omega]
      calc 3 * B' - U = (3 * (B' + (2 : ℤ) ^ (pos + g) * y) - U) - (2 : ℤ) ^ (pos + g) * (3 * y) := by ring
        _ = (2 : ℤ) ^ K * q - (2 : ℤ) ^ (pos + g) * (3 * y) := by rw [hq]
        _ = (2 : ℤ) ^ (pos + g) * ((2 : ℤ) ^ (K - (pos + g)) * q - 3 * y) := by rw [← hexp]; ring
    have hB'_ne : 3 * B' ≠ U := by
      intro heq
      obtain ⟨q, hq⟩ := hdvd
      have h1 : (2 : ℤ) ^ (pos + g) * (3 * y) = (2 : ℤ) ^ (pos + g) * ((2 : ℤ) ^ (K - (pos + g)) * q) := by
        have hexp : (2 : ℤ) ^ (pos + g) * (2 : ℤ) ^ (K - (pos + g)) = (2 : ℤ) ^ K := by
          rw [← pow_add, show pos + g + (K - (pos + g)) = K by omega]
        calc (2 : ℤ) ^ (pos + g) * (3 * y) = 3 * (B' + (2 : ℤ) ^ (pos + g) * y) - U := by rw [← heq]; ring
          _ = (2 : ℤ) ^ K * q := hq
          _ = (2 : ℤ) ^ (pos + g) * ((2 : ℤ) ^ (K - (pos + g)) * q) := by rw [← hexp]; ring
      have h2 : 3 * y = (2 : ℤ) ^ (K - (pos + g)) * q := mul_left_cancel₀ (by positivity) h1
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ K - (pos + g) by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at h2
      omega
    -- Step 1: Bound `pos + g ≤ pos + w` using the exact same single-digit bound!
    have hU_lt : U.natAbs < 2 ^ (wnafTop w U + w - 1) := wnaf_natAbs_lt hw hUodd
    have hB'_lt : B'.natAbs < 2 ^ (pos + w - 1) := by
      rcases hB with ⟨rfl, rfl⟩ | ⟨hBodd, hBgap⟩
      · dsimp only [B']; simp only [zero_add, pow_zero, one_mul]
        have hd_lt : d₀.natAbs < 2 ^ (w - 1) := by have := (wdig_odd_props hw hodd).2.2.2.2; rwa [hd] at this
        simpa using hd_lt
      · have hBne : B ≠ 0 := by intro h0; rw [h0] at hBodd; simp at hBodd
        have hSodd : B' % 2 ≠ 0 := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ pos by omega)
          dsimp only [B']; rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        have hStop := (wnaf_isolation hw hBne hdne hBgap).2.2
        have hlt := wnaf_natAbs_lt hw hSodd
        dsimp only [B'] at hlt ⊢; rwa [hStop, htop0, add_zero] at hlt
    have hpow_U : 2 ^ (wnafTop w U + w - 1) ≤ 2 ^ (pos + w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hdiff_lt : (3 * B' - U).natAbs < 2 ^ (pos + w + 1) := by
      have htri := Int.natAbs_add_le (3 * B') (-U)
      rw [Int.natAbs_neg, Int.natAbs_mul] at htri
      have h1 : (3 * B' - U).natAbs ≤ 3 * B'.natAbs + U.natAbs := by simpa [sub_eq_add_neg] using htri
      have h4 : 4 * 2 ^ (pos + w - 1) = 2 ^ (pos + w + 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
      omega
    have hg_le_w : g ≤ w := by
      obtain ⟨q, hq⟩ := hB'_dvd
      have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr (by intro h0; rw [h0, mul_zero] at hq; exact hB'_ne (sub_eq_zero.mp hq))
      have habs : (3 * B' - U).natAbs = 2 ^ (pos + g) * q.natAbs := by
        rw [hq, Int.natAbs_mul, Int.natAbs_pow]; rfl
      have hlt : 2 ^ (pos + g) < 2 ^ (pos + w + 1) := by
        have := Nat.le_mul_of_pos_right (2 ^ (pos + g)) hq1; omega
      by_contra hgt
      have : 2 ^ (pos + w + 1) ≤ 2 ^ (pos + g) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    -- Step 2: Apply IH to `y` with accumulated prefix `B'`!
    have hB'_cond : (B' = 0 ∧ pos + g = 0) ∨ (B' % 2 ≠ 0 ∧ wnafTop w B' + w ≤ pos + g) := by
      rcases hB with ⟨rfl, rfl⟩ | ⟨hBodd, hBgap⟩
      · right
        have hB'eq : B' = d₀ := by simp [B']
        rw [hB'eq, htop0]; exact ⟨hodd, by omega⟩
      · right
        have hBne : B ≠ 0 := by intro h0; rw [h0] at hBodd; simp at hBodd
        have hSodd : B' % 2 ≠ 0 := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ pos by omega)
          dsimp only [B']; rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        have hStop := (wnaf_isolation hw hBne hdne hBgap).2.2
        exact ⟨hSodd, by dsimp only [B']; rw [hStop, htop0, add_zero]; omega⟩
    have hih := ih B' (pos + g) K (by omega) (by omega) hB'_cond hdvd hne
    simp only [List.length_cons, Nat.add_mul, one_mul] at hih ⊢; omega

/-- Helper: splitting `WExact` at `t_U` (`B` strictly `< t_U`, `A_above` starting at `≥ t_U`). -/
private theorem wExact_split_at_tU {w : ℕ} (hw : 2 ≤ w) :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {A : ℤ}, WExact w d₀ rest A →
      ∀ (tU : ℕ), 1 ≤ tU →
        wnafTop w A < tU ∨
        ∃ (B A_ab : ℤ) (d_ab : ℤ) (r_ab : List (ℕ × ℤ)) (q₀ : ℕ),
          B % 2 ≠ 0 ∧ wnafTop w B < tU ∧ wnafTop w B + w ≤ q₀ ∧ tU ≤ q₀ ∧
          WExact w d_ab r_ab A_ab ∧
          A = B + (2 : ℤ) ^ q₀ * A_ab ∧
          q₀ + wnafTop w A_ab = wnafTop w A ∧
          r_ab.length + 1 ≤ rest.length := by
  intro d₀ rest A hA
  induction hA with
  | single d₀ hd hodd =>
    intro tU htU
    have htop0 : wnafTop w d₀ = 0 := wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd)
    exact Or.inl (by omega)
  | step d₀ d₁ g rest y hd hodd hgr hy ih =>
    intro tU htU
    obtain ⟨hyne, _, _, _, _, _, _⟩ := wExact_props hw hy
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
    have htop0 : wnafTop w d₀ = 0 := wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd)
    have htopX := (wnaf_isolation hw hdne hyne (g := g) (by omega)).2.2
    by_cases hgt : tU ≤ g
    · right
      exact ⟨d₀, y, d₁, rest, g, hodd, by omega, by omega, hgt, hy, rfl, by omega, by simp⟩
    · rcases ih (tU - g) (by omega) with hlt | ⟨By, A_ab, d_ab, r_ab, q₀, hByodd, hBytop, hBygap, hq0ge, hAab, hy_eq, hq0top, hrlen⟩
      · left; omega
      · right
        have hByne : By ≠ 0 := by intro h0; rw [h0] at hByodd; simp at hByodd
        have hBodd : (d₀ + (2 : ℤ) ^ g * By) % 2 ≠ 0 := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        have hBtop := (wnaf_isolation hw hdne hByne (g := g) (by omega)).2.2
        refine ⟨d₀ + (2 : ℤ) ^ g * By, A_ab, d_ab, r_ab, g + q₀, hBodd, by omega, by omega, by omega, hAab, ?_, by omega, by simp; omega⟩
        rw [hy_eq, pow_add]; ring

/-- **UNIVERSAL ALL-`(w, m)` EXACT `3x` GAP-EXPANSION THEOREM (`∀ w ≥ 2, ∀ m ≥ 1, ∀ G`)**:
For EVERY width `w ≥ 2`, EVERY weight `m ≥ 1`, and EVERY odd integer `A` of `w`-NAF weight `≤ m`
whose internal gaps are all `≤ G`, EVERY gap `g` in an exact `w`-NAF expansion of `3 * A` satisfies:
- `w = 2`: `g ≤ max (2 * m) (G - 1)`
- `w = 3`: `g ≤ max (3 * m) G`
- `w ≥ 4`: `g ≤ max (m * w) (G + (w - 2))`! -/
theorem wnaf_mul3_universal_gap_expansion {w m G : ℕ} (hw : 2 ≤ w) (hm : 1 ≤ m)
    {d₀ : ℤ} {rest : List (ℕ × ℤ)} {A : ℤ}
    (hA : WExact w d₀ rest A) (hlen : rest.length + 1 ≤ m)
    (hG : ∀ p ∈ rest, p.1 ≤ G)
    {U V : ℤ} {g : ℕ}
    (hUodd : U % 2 ≠ 0) (hVodd : V % 2 ≠ 0)
    (h3A : 3 * A = U + (2 : ℤ) ^ (wnafTop w U + g) * V) :
    (w = 2 → g ≤ max (2 * m) (G - 1)) ∧
    (w = 3 → g ≤ max (3 * m) G) ∧
    (g ≤ max (m * w) (G + (w - 2))) := by
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_w_eq hw
  have hHge2 : 2 ≤ 2 ^ (w - 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  by_cases hg0 : g = 0
  · subst hg0; exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, Nat.zero_le _⟩
  set tU := wnafTop w U
  set K := tU + g
  have hK1 : 1 ≤ K := by omega
  obtain ⟨A_lo, r_lo, hAlo, hAlo_top, hrlo_len, hsplit⟩ := wExact_split_pos hw hA K hK1
  have hAlo_odd := (wExact_props hw hAlo).2.1
  have hdvd_K : (2 : ℤ) ^ K ∣ (3 * A_lo - U) := by
    rcases hsplit with rfl | ⟨p_r, A_hi, hpr_ge, _, _, hA_eq, _, _⟩
    · exact ⟨V, by linarith only [h3A]⟩
    · refine ⟨V - (2 : ℤ) ^ (p_r - K) * (3 * A_hi), ?_⟩
      have hexp : (2 : ℤ) ^ K * (2 : ℤ) ^ (p_r - K) = (2 : ℤ) ^ p_r := by
        rw [← pow_add, show K + (p_r - K) = p_r by omega]
      calc 3 * A_lo - U = (3 * A - U) - (2 : ℤ) ^ p_r * (3 * A_hi) := by rw [hA_eq]; ring
        _ = (2 : ℤ) ^ K * V - (2 : ℤ) ^ p_r * (3 * A_hi) := by linarith only [h3A]
        _ = (2 : ℤ) ^ K * (V - (2 : ℤ) ^ (p_r - K) * (3 * A_hi)) := by rw [← hexp]; ring
  by_cases heq_U : 3 * A_lo = U
  · -- Case 1: `3 * A_lo = U` -> existing gap in `A`!
    rcases hsplit with rfl | ⟨p_r, A_hi, hpr_ge, hAhi_odd, hAhi_ne, hA_eq, ⟨q, hqmem, hqeq⟩, _⟩
    · have hV0 : V = 0 := by
        have : (2 : ℤ) ^ K * V = 0 := by linarith only [h3A, heq_U]
        exact (mul_eq_zero.mp this).resolve_left (by positivity)
      rw [hV0] at hVodd; simp at hVodd
    · have hVeq : (2 : ℤ) ^ K * V = (2 : ℤ) ^ p_r * (3 * A_hi) := by
        have : 3 * A - U = (2 : ℤ) ^ p_r * (3 * A_hi) := by rw [hA_eq, ← heq_U]; ring
        linarith only [h3A, this]
      have hpr_eq : p_r = K := by
        by_contra hne
        have hlt : K < p_r := by omega
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show K + 1 ≤ p_r by omega)
        have h2 : V = (2 : ℤ) ^ (1 + e) * (3 * A_hi) := by
          apply mul_left_cancel₀ (show (2 : ℤ) ^ K ≠ 0 by positivity)
          rw [hVeq, he, show K + 1 + e = K + (1 + e) by omega, pow_add, mul_assoc]
        rw [show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at h2; omega
      have hqG : q.1 ≤ G := hG q hqmem
      -- Now use `wnaf_exact_magnitude_band` on `3 * A_lo = U`!
      obtain ⟨hloA, _⟩ := wnaf_exact_magnitude_band hw hAlo_odd
      obtain ⟨_, hhiU⟩ := wnaf_exact_magnitude_band hw hUodd
      have hUabs : U.natAbs = 3 * A_lo.natAbs := by rw [← heq_U, Int.natAbs_mul]; rfl
      rw [hUabs] at hhiU
      change (2 ^ w - 1) * (3 * A_lo.natAbs) ≤ (2 ^ (w - 1) - 1) * (2 ^ (tU + w) - 1) at hhiU
      have htop_gen : wnafTop w A_lo ≤ tU + (w - 2) := by
        by_contra hgt
        have hge : tU + 2 * w - 2 ≤ wnafTop w A_lo + w - 1 := by omega
        have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
        have h2w1 : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
          have : w - 1 = (w - 2) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        have hQpos : 1 ≤ 2 ^ (w - 2) := Nat.one_le_pow _ 2 (by decide)
        have hsplit_p : 2 ^ (tU + 2 * w - 2) = 2 ^ (w - 2) * 2 ^ (tU + w) := by rw [← pow_add]; congr 1; omega
        have h1 : 1 ≤ 2 ^ (tU + w) := Nat.one_le_pow _ 2 (by decide)
        have h3m : (2 ^ w - 1) * (3 * A_lo.natAbs) = 3 * ((2 ^ w - 1) * A_lo.natAbs) := by ring
        have hlt_c : (2 ^ (w - 1) - 1) * (2 ^ (tU + w) - 1) < 3 * (2 ^ (w - 2) * 2 ^ (tU + w) + (2 ^ (w - 1) - 1)) := by
          have h2w1_z : (2 : ℤ) ^ (w - 1) = 2 * (2 : ℤ) ^ (w - 2) := by exact_mod_cast h2w1
          have hQ_z : (1 : ℤ) ≤ (2 : ℤ) ^ (w - 2) := by exact_mod_cast hQpos
          have hP_z : (1 : ℤ) ≤ (2 : ℤ) ^ (tU + w) := by exact_mod_cast h1
          zify [show 1 ≤ 2 ^ (w - 1) by omega, h1]
          nlinarith only [h2w1_z, hQ_z, hP_z]
        omega
      refine ⟨?_, ?_, by omega⟩
      · intro hw2; subst hw2
        change 2 ^ (wnafTop 2 A_lo + 1) + 1 ≤ 3 * A_lo.natAbs at hloA
        change 3 * (3 * A_lo.natAbs) ≤ 1 * (2 ^ (tU + 2) - 1) at hhiU
        have htop2 : wnafTop 2 A_lo + 1 ≤ tU := by
          by_contra hlt
          have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show tU + 1 ≤ wnafTop 2 A_lo + 1 by omega)
          have h2 : 2 ^ (tU + 2) = 2 * 2 ^ (tU + 1) := by rw [pow_succ']
          omega
        omega
      · intro hw3; subst hw3
        change 2 ^ (wnafTop 3 A_lo + 2) + 3 ≤ 7 * A_lo.natAbs at hloA
        change 7 * (3 * A_lo.natAbs) ≤ 3 * (2 ^ (tU + 3) - 1) at hhiU
        have htop3 : wnafTop 3 A_lo ≤ tU := by
          by_contra hlt
          have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show tU + 3 ≤ wnafTop 3 A_lo + 2 by omega)
          omega
        omega
  · -- Case 2: `3 * A_lo ≠ U` -> `2`-adic telescoping proves `g ≤ m * w` directly!
    have hg_le_mw : g ≤ m * w := by
      by_cases htU0 : tU = 0
      · have hK_le := wnaf_two_adic_telescope hw hUodd hAlo 0 0 K (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
          (by simpa using hdvd_K) (by simpa using heq_U)
        have hm_le : (r_lo.length + 1) * w ≤ m * w := Nat.mul_le_mul_right w (by omega)
        omega
      · rcases wExact_split_at_tU hw hAlo tU (by omega) with hlt_tU | ⟨B, A_ab, d_ab, r_ab, q₀, hBodd, hBtop, hBgap, hq0ge, hAab, hAlo_eq, hq0top, hrab_len⟩
        · have hB_lt : A_lo.natAbs < 2 ^ (wnafTop w A_lo + w - 1) := wnaf_natAbs_lt hw hAlo_odd
          have hU_lt : U.natAbs < 2 ^ (tU + w - 1) := wnaf_natAbs_lt hw hUodd
          have hpowA : 2 ^ (wnafTop w A_lo + w - 1) ≤ 2 ^ (tU + w - 2) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2t : 2 ^ (tU + w - 1) = 2 * 2 ^ (tU + w - 2) := by
            have : tU + w - 1 = (tU + w - 2) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          have h8t : 8 * 2 ^ (tU + w - 2) = 2 ^ (tU + w + 1) := by
            rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add]; congr 1; omega
          have hdiff_lt : (3 * A_lo - U).natAbs < 2 ^ (tU + w + 1) := by
            have htri := Int.natAbs_add_le (3 * A_lo) (-U)
            rw [Int.natAbs_neg, Int.natAbs_mul] at htri
            have : (3 * A_lo - U).natAbs ≤ 3 * A_lo.natAbs + U.natAbs := by simpa [sub_eq_add_neg] using htri
            omega
          obtain ⟨q, hq⟩ := hdvd_K
          have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr (by intro h0; rw [h0, mul_zero] at hq; exact heq_U (sub_eq_zero.mp hq))
          have habs : (3 * A_lo - U).natAbs = 2 ^ K * q.natAbs := by rw [hq, Int.natAbs_mul, Int.natAbs_pow]; rfl
          have h2K_lt : 2 ^ K < 2 ^ (tU + w + 1) := by have := Nat.le_mul_of_pos_right (2 ^ K) hq1; omega
          have hK_le : K ≤ tU + w := by
            by_contra hgt; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show tU + w + 1 ≤ K by omega); omega
          have hw_le : w ≤ m * w := Nat.le_mul_of_pos_left w hm
          omega
        · -- `A_lo = B + 2^q₀ * A_ab`, bound `q₀ ≤ tU + w` then apply `wnaf_two_adic_telescope`!
          have hAab_odd := (wExact_props hw hAab).2.1
          have hq0_lt : q₀ < K := by omega
          have hB_dvd : (2 : ℤ) ^ q₀ ∣ (3 * B - U) := by
            obtain ⟨q, hq⟩ := hdvd_K
            refine ⟨(2 : ℤ) ^ (K - q₀) * q - 3 * A_ab, ?_⟩
            have hexp : (2 : ℤ) ^ q₀ * (2 : ℤ) ^ (K - q₀) = (2 : ℤ) ^ K := by rw [← pow_add, show q₀ + (K - q₀) = K by omega]
            calc 3 * B - U = (3 * A_lo - U) - (2 : ℤ) ^ q₀ * (3 * A_ab) := by rw [hAlo_eq]; ring
              _ = (2 : ℤ) ^ K * q - (2 : ℤ) ^ q₀ * (3 * A_ab) := by rw [hq]
              _ = (2 : ℤ) ^ q₀ * ((2 : ℤ) ^ (K - q₀) * q - 3 * A_ab) := by rw [← hexp]; ring
          have hB_ne : 3 * B ≠ U := by
            intro heq
            obtain ⟨q, hq⟩ := hdvd_K
            have hexp : (2 : ℤ) ^ q₀ * (2 : ℤ) ^ (K - q₀) = (2 : ℤ) ^ K := by rw [← pow_add, show q₀ + (K - q₀) = K by omega]
            have h1 : (2 : ℤ) ^ q₀ * (3 * A_ab) = (2 : ℤ) ^ q₀ * ((2 : ℤ) ^ (K - q₀) * q) := by
              calc (2 : ℤ) ^ q₀ * (3 * A_ab) = 3 * A_lo - U := by rw [hAlo_eq, ← heq]; ring
                _ = (2 : ℤ) ^ K * q := hq
                _ = (2 : ℤ) ^ q₀ * ((2 : ℤ) ^ (K - q₀) * q) := by rw [← hexp]; ring
            have h2 : 3 * A_ab = (2 : ℤ) ^ (K - q₀) * q := mul_left_cancel₀ (by positivity) h1
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ K - q₀ by omega)
            rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at h2; omega
          have hB_lt : B.natAbs < 2 ^ (wnafTop w B + w - 1) := wnaf_natAbs_lt hw hBodd
          have hU_lt : U.natAbs < 2 ^ (tU + w - 1) := wnaf_natAbs_lt hw hUodd
          have hpowB : 2 ^ (wnafTop w B + w - 1) ≤ 2 ^ (tU + w - 2) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2t : 2 ^ (tU + w - 1) = 2 * 2 ^ (tU + w - 2) := by
            have : tU + w - 1 = (tU + w - 2) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          have h8t : 8 * 2 ^ (tU + w - 2) = 2 ^ (tU + w + 1) := by
            rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add]; congr 1; omega
          have hdiff_lt : (3 * B - U).natAbs < 2 ^ (tU + w + 1) := by
            have htri := Int.natAbs_add_le (3 * B) (-U)
            rw [Int.natAbs_neg, Int.natAbs_mul] at htri
            have : (3 * B - U).natAbs ≤ 3 * B.natAbs + U.natAbs := by simpa [sub_eq_add_neg] using htri
            omega
          have hq0_le : q₀ ≤ tU + w := by
            obtain ⟨q, hq⟩ := hB_dvd
            have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr (by intro h0; rw [h0, mul_zero] at hq; exact hB_ne (sub_eq_zero.mp hq))
            have habs : (3 * B - U).natAbs = 2 ^ q₀ * q.natAbs := by rw [hq, Int.natAbs_mul, Int.natAbs_pow]; rfl
            have h2q_lt : 2 ^ q₀ < 2 ^ (tU + w + 1) := by have := Nat.le_mul_of_pos_right (2 ^ q₀) hq1; omega
            by_contra hgt; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show tU + w + 1 ≤ q₀ by omega); omega
          have hK_le := wnaf_two_adic_telescope hw hUodd hAab B q₀ K hq0ge (by omega) (Or.inr ⟨hBodd, hBgap⟩)
            (by rwa [← hAlo_eq]) (by rwa [← hAlo_eq])
          have hmul_le : (r_ab.length + 1) * w + w ≤ m * w := by
            have : (r_ab.length + 1 + 1) * w ≤ m * w := Nat.mul_le_mul_right w (by omega)
            rw [Nat.add_mul, one_mul] at this; exact this
          omega
    exact ⟨fun hw2 => by subst hw2; omega, fun hw3 => by subst hw3; omega, by omega⟩

/-- **EXACT UNIVERSAL ALL-`(w, m)` SHARPNESS OF `m * w` (`∀ w ≥ 2, ∀ m ≥ 1`)**:
For EVERY width `w ≥ 2` and EVERY weight `m ≥ 1`, taking `s = +1` (when `2 ∣ w` or `2 ∣ m`) or
`s = -1` (when `w, m` are both odd), `A = (2^(m*w) - s) / 3` satisfies:
`3 * A = 2^(m*w) - s`, `wnafWeight w A = m`, AND `wnafEncode w (m * w) (3 * A) = (-s, [(m * w, 1)])`! -/
theorem wnaf_mul3_all_wm_sharpness {w m : ℕ} (hw : 2 ≤ w) (hm : 1 ≤ m) :
    let s : ℤ := if w % 2 = 0 ∨ m % 2 = 0 then 1 else -1
    let A : ℤ := ((2 : ℤ) ^ (m * w) - s) / 3
    3 * A = (2 : ℤ) ^ (m * w) - s ∧
    wnafWeight w A = m ∧
    wnafEncode w (m * w) (3 * A) = (-s, [(m * w, 1)]) := by
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_w_eq hw
  have hHge2 : 2 ≤ 2 ^ (w - 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  -- Build exact `WExact` witness by induction on `m`!
  by_cases hwev : w % 2 = 0
  · -- Even `w`: `2^w ≡ 1 (mod 3)`, `a = (2^w - 1)/3`, `A_k = (2^(k*w) - 1)/3 = a + 2^w * A_{k-1}`!
    have hmod_w : 2 ^ w % 3 = 1 := by
      obtain ⟨r, rfl⟩ := Nat.dvd_of_mod_eq_zero hwev
      have : 2 ^ (2 * r) = 4 ^ r := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
      rw [this, Nat.pow_mod]; simp
    set a : ℕ := (2 ^ w - 1) / 3
    have ha3 : 3 * a = 2 ^ w - 1 := by
      have : 4 ≤ 2 ^ w := by omega
      omega
    have ha_odd : a % 2 = 1 := by omega
    have ha_lt : a < 2 ^ (w - 1) := by omega
    have ha_dig : wdig w (a : ℤ) = (a : ℤ) := wdig_eq_self_of_bounds hw (by omega) (by omega)
    have ha_q : wquot w (a : ℤ) = 0 := wquot_of_wdig_eq w ha_dig
    have hbuild : ∀ k, 1 ≤ k →
        3 * (((2 : ℤ) ^ (k * w) - 1) / 3) = (2 : ℤ) ^ (k * w) - 1 ∧
        wnafWeight w (((2 : ℤ) ^ (k * w) - 1) / 3) = k := by
      intro k; induction k with
      | zero => intro h; omega
      | succ k ih =>
        intro _
        have hdvd : (3 : ℤ) ∣ ((2 : ℤ) ^ ((k + 1) * w) - 1) := by
          have hm1 : 2 ^ ((k + 1) * w) % 3 = 1 := by
            rw [mul_comm, pow_mul, Nat.pow_mod, hmod_w]; simp
          have h1 : 1 ≤ 2 ^ ((k + 1) * w) := Nat.one_le_pow _ 2 (by decide)
          have hnat : 3 ∣ (2 ^ ((k + 1) * w) - 1) := by omega
          obtain ⟨q, hq⟩ := hnat
          exact ⟨(q : ℤ), by zify [h1] at hq; exact hq⟩
        have h3k : 3 * (((2 : ℤ) ^ ((k + 1) * w) - 1) / 3) = (2 : ℤ) ^ ((k + 1) * w) - 1 :=
          Int.mul_ediv_cancel' hdvd
        cases k with
        | zero =>
          rw [show (0 + 1) * w = w by omega] at h3k ⊢
          have heq : ((2 : ℤ) ^ w - 1) / 3 = (a : ℤ) := by
            apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
            rw [h3k]; zify [show 1 ≤ 2 ^ w by omega] at ha3; linarith
          refine ⟨h3k, ?_⟩
          rw [heq, wnafWeight_odd hw (by omega), ha_q, wnafWeight_zero]
        | succ k' =>
          obtain ⟨h3p, hwtp⟩ := ih (by omega)
          have hstep : (((2 : ℤ) ^ ((k' + 2) * w) - 1) / 3) = (a : ℤ) + ((2 ^ w : ℕ) : ℤ) * (((2 : ℤ) ^ ((k' + 1) * w) - 1) / 3) := by
            apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
            have hpow : (2 : ℤ) ^ ((k' + 2) * w) = (2 : ℤ) ^ w * (2 : ℤ) ^ ((k' + 1) * w) := by
              rw [← pow_add]; congr 1; ring
            have ha3z : 3 * (a : ℤ) = (2 : ℤ) ^ w - 1 := by zify [show 1 ≤ 2 ^ w by omega] at ha3; exact ha3
            have hcast : ((2 ^ w : ℕ) : ℤ) = (2 : ℤ) ^ w := by push_cast; rfl
            rw [h3k, mul_add, hcast, mul_left_comm, h3p, ha3z, hpow]; ring
          have hodd : (((2 : ℤ) ^ ((k' + 2) * w) - 1) / 3) % 2 ≠ 0 := by
            rw [hstep]; have : ((2 ^ w : ℕ) : ℤ) = 2 * ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast h2w
            rw [this, mul_assoc]; omega
          have hq : wquot w (((2 : ℤ) ^ ((k' + 2) * w) - 1) / 3) = ((2 : ℤ) ^ ((k' + 1) * w) - 1) / 3 := by
            rw [hstep, wquot_add_mul, ha_q, zero_add]
          refine ⟨h3k, ?_⟩
          rw [wnafWeight_odd hw hodd, hq, hwtp]; omega
    obtain ⟨h3m, hwtm⟩ := hbuild m hm
    have hs_eq : (if w % 2 = 0 ∨ m % 2 = 0 then (1 : ℤ) else -1) = 1 := by simp [hwev]
    dsimp only; rw [hs_eq]
    refine ⟨h3m, hwtm, ?_⟩
    rw [h3m, show (2 : ℤ) ^ (m * w) - 1 = (-1 : ℤ) + (2 : ℤ) ^ (m * w) * 1 by ring]
    have hex : WExact w (-1) [(m * w, 1)] ((-1 : ℤ) + (2 : ℤ) ^ (m * w) * 1) :=
      WExact.step (-1) 1 (m * w) [] 1 (wdig_eq_self_of_bounds hw (by omega) (by omega)) (by decide)
        (Nat.le_mul_of_pos_left w hm) (WExact.single 1 (wdig_eq_self_of_bounds hw (by omega) (by omega)) (by decide))
    simpa using wExact_wnafEncode (C := m * w) hw hex
  · -- Odd `w`: `2^w ≡ 2 (mod 3)`, `a = (2^w + 1)/3`, `A_k = (2^(k*w) - (-1)^k)/3 = (-1)^(k+1)*a + 2^w * A_{k-1}`!
    have hmod_w : 2 ^ w % 3 = 2 := by
      have hw1 : w = 2 * (w / 2) + 1 := by omega
      have h4 : 2 ^ (2 * (w / 2)) = 4 ^ (w / 2) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
      have h4m : 4 ^ (w / 2) % 3 = 1 := by rw [Nat.pow_mod]; simp
      rw [hw1, pow_succ, h4, Nat.mul_mod, h4m]
    set a : ℕ := (2 ^ w + 1) / 3
    have ha3 : 3 * a = 2 ^ w + 1 := by omega
    have ha_odd : a % 2 = 1 := by omega
    have ha_lt : a < 2 ^ (w - 1) := by omega
    have ha_dig : wdig w (a : ℤ) = (a : ℤ) := wdig_eq_self_of_bounds hw (by omega) (by omega)
    have hna_dig : wdig w (-(a : ℤ)) = -(a : ℤ) := wdig_eq_self_of_bounds hw (by omega) (by omega)
    have ha_q : wquot w (a : ℤ) = 0 := wquot_of_wdig_eq w ha_dig
    have hna_q : wquot w (-(a : ℤ)) = 0 := wquot_of_wdig_eq w hna_dig
    have hbuild : ∀ k, 1 ≤ k →
        let sk : ℤ := if k % 2 = 0 then 1 else -1
        3 * (((2 : ℤ) ^ (k * w) - sk) / 3) = (2 : ℤ) ^ (k * w) - sk ∧
        wnafWeight w (((2 : ℤ) ^ (k * w) - sk) / 3) = k := by
      intro k; induction k with
      | zero => intro h; omega
      | succ k ih =>
        intro _
        set sk : ℤ := if (k + 1) % 2 = 0 then 1 else -1
        have hmod_k : 2 ^ ((k + 1) * w) % 3 = if (k + 1) % 2 = 0 then 1 else 2 := by
          clear ih
          induction k with
          | zero => simp [hmod_w]
          | succ j ihj =>
            have h1 : 2 ^ ((j + 2) * w) = 2 ^ w * 2 ^ ((j + 1) * w) := by rw [← pow_add]; congr 1; ring
            rw [h1, Nat.mul_mod, hmod_w, ihj (by omega)]
            by_cases hj : (j + 1) % 2 = 0
            · simp [hj, show (j + 2) % 2 ≠ 0 by omega]
            · simp [hj, show (j + 2) % 2 = 0 by omega]
        have hdvd : (3 : ℤ) ∣ ((2 : ℤ) ^ ((k + 1) * w) - sk) := by
          have h1 : 1 ≤ 2 ^ ((k + 1) * w) := Nat.one_le_pow _ 2 (by decide)
          by_cases hk : (k + 1) % 2 = 0
          · simp only [hk, ↓reduceIte] at hmod_k
            have hsk : sk = 1 := by simp [sk, hk]
            have hnat : 3 ∣ (2 ^ ((k + 1) * w) - 1) := by omega
            obtain ⟨q, hq⟩ := hnat
            refine ⟨(q : ℤ), ?_⟩
            rw [hsk]; zify [h1] at hq; exact hq
          · simp only [hk, ↓reduceIte] at hmod_k
            have hsk : sk = -1 := by simp [sk, hk]
            have hnat : 3 ∣ (2 ^ ((k + 1) * w) + 1) := by omega
            obtain ⟨q, hq⟩ := hnat
            refine ⟨(q : ℤ), ?_⟩
            rw [hsk]; zify at hq; linarith
        have h3k : 3 * (((2 : ℤ) ^ ((k + 1) * w) - sk) / 3) = (2 : ℤ) ^ ((k + 1) * w) - sk :=
          Int.mul_ediv_cancel' hdvd
        cases k with
        | zero =>
          have hsk : sk = -1 := by decide
          rw [show (0 + 1) * w = w by omega] at h3k ⊢
          have heq : ((2 : ℤ) ^ w - sk) / 3 = (a : ℤ) := by
            apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
            rw [h3k, hsk]; zify at ha3; linarith
          refine ⟨h3k, ?_⟩
          rw [heq, wnafWeight_odd hw (by omega), ha_q, wnafWeight_zero]
        | succ k' =>
          obtain ⟨h3p, hwtp⟩ := ih (by omega)
          set sp : ℤ := if (k' + 1) % 2 = 0 then 1 else -1
          have hsk_neg : sk = -sp := by
            dsimp only [sk, sp]; by_cases h : (k' + 1) % 2 = 0
            · simp [h, show (k' + 2) % 2 ≠ 0 by omega]
            · simp [h, show (k' + 2) % 2 = 0 by omega]
          have hstep : (((2 : ℤ) ^ ((k' + 2) * w) - sk) / 3) =
              (-sk * (a : ℤ)) + ((2 ^ w : ℕ) : ℤ) * (((2 : ℤ) ^ ((k' + 1) * w) - sp) / 3) := by
            apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
            change 3 * (((2 : ℤ) ^ ((k' + 2) * w) - sk) / 3) = (2 : ℤ) ^ ((k' + 2) * w) - sk at h3k
            have hpow : (2 : ℤ) ^ ((k' + 2) * w) = (2 : ℤ) ^ w * (2 : ℤ) ^ ((k' + 1) * w) := by
              rw [← pow_add]; congr 1; ring
            have ha3z : 3 * (a : ℤ) = (2 : ℤ) ^ w + 1 := by zify at ha3; exact ha3
            have hcast : ((2 ^ w : ℕ) : ℤ) = (2 : ℤ) ^ w := by push_cast; rfl
            calc 3 * (((2 : ℤ) ^ ((k' + 2) * w) - sk) / 3)
                = (2 : ℤ) ^ ((k' + 2) * w) - sk := h3k
              _ = -sk * (3 * (a : ℤ)) + (2 : ℤ) ^ w * (3 * (((2 : ℤ) ^ ((k' + 1) * w) - sp) / 3)) := by
                  rw [ha3z, h3p, hpow, hsk_neg]; ring
              _ = 3 * (-sk * (a : ℤ) + ((2 ^ w : ℕ) : ℤ) * (((2 : ℤ) ^ ((k' + 1) * w) - sp) / 3)) := by
                  rw [hcast]; ring
          have hpm : -sk * (a : ℤ) = (a : ℤ) ∨ -sk * (a : ℤ) = -(a : ℤ) := by
            dsimp only [sk]; split_ifs <;> [right; left] <;> ring
          have hodd : (((2 : ℤ) ^ ((k' + 2) * w) - sk) / 3) % 2 ≠ 0 := by
            rw [hstep]; have : ((2 ^ w : ℕ) : ℤ) = 2 * ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast h2w
            rw [this, mul_assoc]; rcases hpm with h | h <;> rw [h] <;> omega
          have hq : wquot w (((2 : ℤ) ^ ((k' + 2) * w) - sk) / 3) = ((2 : ℤ) ^ ((k' + 1) * w) - sp) / 3 := by
            rw [hstep, wquot_add_mul]
            rcases hpm with h | h <;> rw [h] <;> [rw [ha_q]; rw [hna_q]] <;> exact zero_add _
          refine ⟨h3k, ?_⟩
          rw [wnafWeight_odd hw hodd, hq, hwtp]; omega
    obtain ⟨h3m, hwtm⟩ := hbuild m hm
    have hs_eq : (if w % 2 = 0 ∨ m % 2 = 0 then (1 : ℤ) else -1) = (if m % 2 = 0 then 1 else -1) := by simp [hwev]
    dsimp only; rw [hs_eq]
    set sm : ℤ := if m % 2 = 0 then 1 else -1
    refine ⟨h3m, hwtm, ?_⟩
    rw [h3m, show (2 : ℤ) ^ (m * w) - sm = (-sm) + (2 : ℤ) ^ (m * w) * 1 by ring]
    have hsm_pm : -sm = 1 ∨ -sm = -1 := by dsimp only [sm]; split_ifs <;> [right; left] <;> rfl
    have hex : WExact w (-sm) [(m * w, 1)] ((-sm) + (2 : ℤ) ^ (m * w) * 1) :=
      WExact.step (-sm) 1 (m * w) [] 1
        (wdig_eq_self_of_bounds hw (by rcases hsm_pm with h | h <;> rw [h] <;> omega) (by rcases hsm_pm with h | h <;> rw [h] <;> omega))
        (by rcases hsm_pm with h | h <;> rw [h] <;> decide)
        (Nat.le_mul_of_pos_left w hm)
        (WExact.single 1 (wdig_eq_self_of_bounds hw (by omega) (by omega)) (by decide))
    simpa using wExact_wnafEncode (C := m * w) hw hex

/-- **UNIVERSAL `w = 3` ALL-`m` `3m + 1` NO-SPLITTING COROLLARY (`∀ m ≥ 1, ∀ C ≥ 3m + 1`)**:
For EVERY `m ≥ 1` and EVERY cap `C ≥ 3 * m + 1`, multiplying ANY uncapped odd `wNAF_3` integer `A`
of weight `≤ m` by `3` NEVER creates a gap `≥ C`! -/
theorem wnaf3_all_m_no_split {m C : ℕ} (hm : 1 ≤ m) (hC : 3 * m + 1 ≤ C)
    {d₀ : ℤ} {rest : List (ℕ × ℤ)} {A : ℤ}
    (hA : WExact 3 d₀ rest A) (hlen : rest.length + 1 ≤ m) (huncap : ∀ p ∈ rest, p.1 < C)
    {U V : ℤ} {g : ℕ} (hUodd : U % 2 ≠ 0) (hVodd : V % 2 ≠ 0)
    (h3A : 3 * A = U + (2 : ℤ) ^ (wnafTop 3 U + g) * V) :
    g < C := by
  have hG : ∀ p ∈ rest, p.1 ≤ C - 1 := fun p hp => by have := huncap p hp; omega
  have h := (wnaf_mul3_universal_gap_expansion (w := 3) (G := C - 1) (by decide) hm hA hlen hG hUodd hVodd h3A).2.1 rfl
  omega

/-- Every gap `q ∈ rest` in an exact `w`-NAF representation `WExact w d₀ rest x` realizes a
direct isolated split `x = U + 2^(wnafTop w U + q.1) * V` with `U, V` odd. -/
theorem wExact_mem_split {w : ℕ} (hw : 2 ≤ w) :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}, WExact w d₀ rest x →
      ∀ q ∈ rest, ∃ U V : ℤ,
        U % 2 ≠ 0 ∧ V % 2 ≠ 0 ∧ x = U + (2 : ℤ) ^ (wnafTop w U + q.1) * V := by
  intro d₀ rest x hA
  induction hA with
  | single _ _ _ => intro q hq; simp at hq
  | step d₀ d₁ g rest y hd hodd hgr hy ih =>
    intro q hq
    obtain ⟨hyne, hyodd, _, _, _, _, _⟩ := wExact_props hw hy
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
    have htop0 : wnafTop w d₀ = 0 := wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd)
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact ⟨d₀, y, hodd, hyodd, by rw [htop0, zero_add]⟩
    · obtain ⟨U', V', hU'odd, hV'odd, hy_eq⟩ := ih q hmem
      have hU'ne : U' ≠ 0 := by intro h0; rw [h0] at hU'odd; simp at hU'odd
      have hUodd : (d₀ + (2 : ℤ) ^ g * U') % 2 ≠ 0 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
        rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
      have hUtop : wnafTop w (d₀ + (2 : ℤ) ^ g * U') = g + wnafTop w U' :=
        (wnaf_isolation hw hdne hU'ne (g := g) (by rw [htop0, zero_add]; exact hgr)).2.2
      refine ⟨d₀ + (2 : ℤ) ^ g * U', V', hUodd, hV'odd, ?_⟩
      rw [hy_eq, hUtop, show g + wnafTop w U' + q.1 = g + (wnafTop w U' + q.1) by omega, pow_add]
      ring

/-- **UNIVERSAL ALL-`W` `100%`-CAPPED `wNAF_3` TOP-CHUNK STRICT TRIPLING (`∀ W ≥ 2, ∀ C ≥ max 7 (3W - 2)`)**:
Whenever a concrete `3x + 1` transition `2^v * y = 3 * x + 1` occurs from an odd `x` having a
capped gap `g ≥ C` isolating its uncapped positive `wNAF_3` top chunk `B_x` (weight `≤ W - 1`),
`3 * B_x` CANNOT acquire any gap `≥ C`, and `y` satisfies the exact isolated `wNAF_3` decomposition
`y = bOut + 2^(t_A + g - v) * (3 * B_x)` whose uncapped top chunk is **LITERALLY `3 * B_x > B_x`**! -/
theorem wnaf3_all_W_capped_top_chunk_strict_tripling {W C v : ℕ} {x y : ℕ}
    {A_x B_x : ℤ} {dA dB : ℤ} {rA rB : List (ℕ × ℤ)} {g : ℕ}
    (hC7 : 7 ≤ C) (hCW : 3 * (W - 1) + 1 ≤ C)
    (hstep : 2 ^ v * y = 3 * x + 1) (hy_odd : y % 2 = 1)
    (hAx : WExact 3 dA rA A_x) (hBx : WExact 3 dB rB B_x)
    (hBpos : 0 < B_x) (hBwt : rB.length + 1 ≤ W - 1)
    (hBuncap : ∀ p ∈ rB, p.1 < C) (hgC : C ≤ g)
    (hx_eq : (x : ℤ) = A_x + (2 : ℤ) ^ (wnafTop 3 A_x + g) * B_x) :
    let vA := twoVal (3 * A_x + 1).natAbs
    let bOut : ℤ := (3 * A_x + 1) / ((2 ^ vA : ℕ) : ℤ)
    v = vA ∧
    (y : ℤ) = bOut + (2 : ℤ) ^ (wnafTop 3 A_x + g - vA) * (3 * B_x) ∧
    wnafTop 3 bOut + 3 ≤ wnafTop 3 A_x + g - vA ∧
    (∀ p ∈ (wnafEncode 3 C (3 * B_x)).2, p.1 < C) ∧
    B_x < 3 * B_x := by
  have hAodd := (wExact_props (by decide) hAx).2.1
  have hBodd := (wExact_props (by decide) hBx).2.1
  have h3A1_ne : 3 * A_x + 1 ≠ 0 := by omega
  have hpos : 0 < (3 * A_x + 1).natAbs := Int.natAbs_pos.mpr h3A1_ne
  obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos hpos
  set vA := twoVal (3 * A_x + 1).natAbs
  set bOut : ℤ := (3 * A_x + 1) / ((2 ^ vA : ℕ) : ℤ)
  have hdvd : ((2 ^ vA : ℕ) : ℤ) ∣ (3 * A_x + 1) :=
    Int.natCast_dvd.mpr ⟨stripTwos (3 * A_x + 1).natAbs, hpm.symm⟩
  have hmul_b : ((2 ^ vA : ℕ) : ℤ) * bOut = 3 * A_x + 1 := Int.mul_ediv_cancel' hdvd
  have habs : 2 ^ vA * bOut.natAbs = (3 * A_x + 1).natAbs := by
    have h1 : (((2 ^ vA : ℕ) : ℤ) * bOut).natAbs = 2 ^ vA * bOut.natAbs := by rw [Int.natAbs_mul]; rfl
    rw [← h1, hmul_b]
  have hbodd : bOut % 2 ≠ 0 := by
    have hbeq : bOut.natAbs = stripTwos (3 * A_x + 1).natAbs :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (habs.trans hpm.symm)
    omega
  -- Exact `w = 3` gap-shrinkage upper bound `wnafTop 3 bOut + vA ≤ wnafTop 3 A_x + 4`
  have hsh : wnafTop 3 bOut + vA ≤ wnafTop 3 A_x + 4 := by
    have hA_hi := (wnaf_exact_magnitude_band (w := 3) (by decide) hAodd).2
    have hb_lo := (wnaf_exact_magnitude_band (w := 3) (by decide) hbodd).1
    change 7 * A_x.natAbs ≤ 3 * (2 ^ (wnafTop 3 A_x + 3) - 1) at hA_hi
    change 2 ^ (wnafTop 3 bOut + 2) + 3 ≤ 7 * bOut.natAbs at hb_lo
    have htri : (3 * A_x + 1).natAbs ≤ 3 * A_x.natAbs + 1 := by
      have := Int.natAbs_add_le (3 * A_x) 1
      rw [Int.natAbs_mul] at this; simpa using this
    have hmul_lo := Nat.mul_le_mul_left (2 ^ vA) hb_lo
    have hpowL : 2 ^ vA * 2 ^ (wnafTop 3 bOut + 2) = 2 ^ (wnafTop 3 bOut + vA + 2) := by
      rw [← pow_add]; congr 1; omega
    have hpowR : 16 * 2 ^ (wnafTop 3 A_x + 3) = 2 ^ (wnafTop 3 A_x + 7) := by
      rw [show (16 : ℕ) = 2 ^ 4 by rfl, ← pow_add]; congr 1; omega
    have hlt_pow : 2 ^ (wnafTop 3 bOut + vA + 2) < 2 ^ (wnafTop 3 A_x + 7) := by
      have hcomm : 2 ^ vA * (7 * bOut.natAbs) = 7 * (2 ^ vA * bOut.natAbs) := by ring
      have h1 : 1 ≤ 2 ^ (wnafTop 3 A_x + 3) := Nat.one_le_pow _ 2 (by decide)
      rw [Nat.mul_add, hpowL, hcomm, habs] at hmul_lo
      have h7 : 7 * (3 * A_x + 1).natAbs ≤ 3 * (7 * A_x.natAbs) + 7 := by omega
      omega
    by_contra hgt
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show wnafTop 3 A_x + 7 ≤ wnafTop 3 bOut + vA + 2 by omega)
    omega
  have hvA_lt : vA < wnafTop 3 A_x + g := by omega
  have h3x1 : (3 * x + 1 : ℤ) = ((2 ^ vA : ℕ) : ℤ) * (bOut + (2 : ℤ) ^ (wnafTop 3 A_x + g - vA) * (3 * B_x)) := by
    have hexp : ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (wnafTop 3 A_x + g - vA) = (2 : ℤ) ^ (wnafTop 3 A_x + g) := by
      have : ((2 ^ vA : ℕ) : ℤ) = (2 : ℤ) ^ vA := by push_cast; rfl
      rw [this, ← pow_add, show vA + (wnafTop 3 A_x + g - vA) = wnafTop 3 A_x + g by omega]
    calc (3 * x + 1 : ℤ) = (3 * A_x + 1) + (2 : ℤ) ^ (wnafTop 3 A_x + g) * (3 * B_x) := by rw [hx_eq]; ring
      _ = ((2 ^ vA : ℕ) : ℤ) * bOut + ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (wnafTop 3 A_x + g - vA) * (3 * B_x) := by rw [hmul_b, hexp]
      _ = ((2 ^ vA : ℕ) : ℤ) * (bOut + (2 : ℤ) ^ (wnafTop 3 A_x + g - vA) * (3 * B_x)) := by ring
  set rhs : ℤ := bOut + (2 : ℤ) ^ (wnafTop 3 A_x + g - vA) * (3 * B_x)
  have hrhs_odd : rhs % 2 ≠ 0 := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ wnafTop 3 A_x + g - vA by omega)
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
  have hy_eq : (y : ℤ) = rhs := by
    apply mul_left_cancel₀ (show ((2 ^ vA : ℕ) : ℤ) ≠ 0 by positivity)
    rw [hv_eq] at hstep_z; exact hstep_z
  have h3B_uncap : ∀ p ∈ (wnafEncode 3 C (3 * B_x)).2, p.1 < C := by
    have h3Bodd : (3 * B_x) % 2 ≠ 0 := by omega
    obtain ⟨d3B, r3B, h3B⟩ := wExact_wnafEncode_exists (w := 3) (by decide) h3Bodd
    rw [wExact_wnafEncode (C := C) (by decide) h3B]
    intro p hp
    obtain ⟨q, hqmem, rfl⟩ := List.mem_map.mp hp
    obtain ⟨U, V, hUodd, hVodd, hsplit⟩ := wExact_mem_split (w := 3) (by decide) h3B q hqmem
    have hqlt : q.1 < C := wnaf3_all_m_no_split (m := W - 1) (by omega) hCW hBx hBwt hBuncap hUodd hVodd hsplit
    exact lt_of_le_of_lt (Nat.min_le_left _ _) hqlt
  have hiso : wnafTop 3 bOut + 3 ≤ wnafTop 3 A_x + g - vA := by omega
  exact ⟨hv_eq, hy_eq, hiso, h3B_uncap, by omega⟩

/-- **EXACT `w ≥ 4` PHASE-TRANSITION BREAKDOWN (`∀ w ≥ 4, ∀ C ≥ 2w`)**:
1. **Weight-`3` No-Splitting Failure**: `X₃ = -(2^(w-1) - 1) + 2^(w+1) + 2^(w+C)` has `wnafWeight = 3`
   and ALL gaps `< C` (`(w + 1, C - 1)`), yet `3 * X₃` acquires a gap `= C`!
2. **Weight-`4` Exact Full `G + (w - 2)` Stretch (`∀ G ≥ 2w`)**: `X₄ = A_lo + 2^(2w + G)` has
   `wnafWeight = 4` and max gap `= G`, yet `3 * X₄` achieves the EXACT full gap stretch `G + (w - 2)`! -/
theorem wnaf_ge4_phase_transition_breakdown {w C G : ℕ} (hw : 4 ≤ w) (hC : 2 * w ≤ C) (hG : 2 * w ≤ G) :
    let d3₀ : ℤ := -(((2 ^ (w - 1) : ℕ) : ℤ) - 1)
    let X₃ : ℤ := d3₀ + (2 : ℤ) ^ (w + 1) * (1 + (2 : ℤ) ^ (C - 1) * 1)
    let d4₀ : ℤ := ((2 ^ (w - 2) : ℕ) : ℤ) - 1
    let d4₁ : ℤ := -(((2 ^ (w - 1) : ℕ) : ℤ) - 1)
    let X₄ : ℤ := d4₀ + (2 : ℤ) ^ w * (d4₁ + (2 : ℤ) ^ w * (1 + (2 : ℤ) ^ G * 1))
    -- (1) Weight-3 uncapped (`< C`) splits to gap `= C`!
    (wnafWeight w X₃ = 3 ∧
     wnafEncode w C X₃ = (d3₀, [(w + 1, 1), (C - 1, 1)]) ∧
     wnafEncode w C (3 * X₃) = (-(((2 ^ (w - 1) : ℕ) : ℤ) - 3), [(w, 5), (C, 3)])) ∧
    -- (2) Weight-4 max gap `= G` stretches to EXACT `G + (w - 2)`!
    (wnafWeight w X₄ = 4 ∧
     wnafEncode w (G + w) X₄ = (d4₀, [(w, d4₁), (w, 1), (G, 1)]) ∧
     wnafEncode w (G + w) (3 * X₄) =
       (-(((2 ^ (w - 2) : ℕ) : ℤ) + 3), [(w + 2, 3 * ((2 ^ (w - 3) : ℕ) : ℤ) + 1), (G + (w - 2), 3)])) := by
  have hw2 : 2 ≤ w := by omega
  have hR : 2 ≤ 2 ^ (w - 3) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have h2w2 : 2 ^ (w - 2) = 2 * 2 ^ (w - 3) := by
    have : w - 2 = (w - 3) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h2w1 : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
    have : w - 1 = (w - 2) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_w_eq hw2
  set R : ℤ := ((2 ^ (w - 3) : ℕ) : ℤ)
  have hRge2 : 2 ≤ R := by dsimp only [R]; exact_mod_cast hR
  have hRev : R % 2 = 0 := by
    have h2 : 2 ∣ 2 ^ (w - 3) := by
      have : w - 3 = (w - 4) + 1 := by omega
      rw [this, pow_succ']; exact dvd_mul_right 2 _
    dsimp only [R]; exact_mod_cast Nat.mod_eq_zero_of_dvd h2
  have hc2 : ((2 ^ (w - 2) : ℕ) : ℤ) = 2 * R := by dsimp only [R]; exact_mod_cast h2w2
  have hc1 : ((2 ^ (w - 1) : ℕ) : ℤ) = 4 * R := by
    have : 2 ^ (w - 1) = 4 * 2 ^ (w - 3) := by omega
    dsimp only [R]; exact_mod_cast this
  have hcw : (2 : ℤ) ^ w = 8 * R := by
    have : 2 ^ w = 8 * 2 ^ (w - 3) := by omega
    have hcast : ((2 ^ w : ℕ) : ℤ) = 8 * R := by dsimp only [R]; exact_mod_cast this
    simpa using hcast
  have hcw1 : (2 : ℤ) ^ (w + 1) = 16 * R := by rw [pow_succ', hcw]; ring
  have hcw2 : (2 : ℤ) ^ (w + 2) = 32 * R := by rw [pow_succ', hcw1]; ring
  have hd1_ok : wdig w (1 : ℤ) = 1 := wdig_eq_self_of_bounds hw2 (by rw [hc1]; omega) (by rw [hc1]; omega)
  have hd3_ok : wdig w (3 : ℤ) = 3 := wdig_eq_self_of_bounds hw2 (by rw [hc1]; omega) (by rw [hc1]; omega)
  have hd5_ok : wdig w (5 : ℤ) = 5 := wdig_eq_self_of_bounds hw2 (by rw [hc1]; omega) (by rw [hc1]; omega)
  -- Part 1: Weight 3
  set d3₀ : ℤ := -(((2 ^ (w - 1) : ℕ) : ℤ) - 1)
  set X₃ : ℤ := d3₀ + (2 : ℤ) ^ (w + 1) * (1 + (2 : ℤ) ^ (C - 1) * 1)
  have hd3₀_dig : wdig w d3₀ = d3₀ := wdig_eq_self_of_bounds hw2 (by dsimp only [d3₀]; rw [hc1]; omega) (by dsimp only [d3₀]; rw [hc1]; omega)
  have hd3₀_odd : d3₀ % 2 ≠ 0 := by dsimp only [d3₀]; rw [hc1]; omega
  have hexX₃ : WExact w d3₀ [(w + 1, 1), (C - 1, 1)] X₃ :=
    WExact.step d3₀ 1 (w + 1) [(C - 1, 1)] _ hd3₀_dig hd3₀_odd (by omega)
      (WExact.step 1 1 (C - 1) [] 1 hd1_ok (by decide) (by omega) (WExact.single 1 hd1_ok (by decide)))
  set b3₀ : ℤ := -(((2 ^ (w - 1) : ℕ) : ℤ) - 3)
  have hb3₀_dig : wdig w b3₀ = b3₀ := wdig_eq_self_of_bounds hw2 (by dsimp only [b3₀]; rw [hc1]; omega) (by dsimp only [b3₀]; rw [hc1]; omega)
  have hb3₀_odd : b3₀ % 2 ≠ 0 := by dsimp only [b3₀]; rw [hc1]; omega
  have h3X₃_eq : 3 * X₃ = b3₀ + (2 : ℤ) ^ w * (5 + (2 : ℤ) ^ C * 3) := by
    have hpowC : (2 : ℤ) ^ (w + 1) * (2 : ℤ) ^ (C - 1) = (2 : ℤ) ^ w * (2 : ℤ) ^ C := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    dsimp only [X₃, d3₀, b3₀]
    calc 3 * (-(((2 ^ (w - 1) : ℕ) : ℤ) - 1) + (2 : ℤ) ^ (w + 1) * (1 + (2 : ℤ) ^ (C - 1) * 1))
        = (3 * (-(((2 ^ (w - 1) : ℕ) : ℤ) - 1)) + 3 * (2 : ℤ) ^ (w + 1)) + 3 * ((2 : ℤ) ^ (w + 1) * (2 : ℤ) ^ (C - 1)) := by ring
      _ = (-(((2 ^ (w - 1) : ℕ) : ℤ) - 3) + 5 * (2 : ℤ) ^ w) + 3 * ((2 : ℤ) ^ w * (2 : ℤ) ^ C) := by
          rw [hpowC, hc1, hcw, hcw1]; ring
      _ = -(((2 ^ (w - 1) : ℕ) : ℤ) - 3) + (2 : ℤ) ^ w * (5 + (2 : ℤ) ^ C * 3) := by ring
  have hex3X₃ : WExact w b3₀ [(w, 5), (C, 3)] (3 * X₃) := by
    rw [h3X₃_eq]
    exact WExact.step b3₀ 5 w [(C, 3)] _ hb3₀_dig hb3₀_odd le_rfl
      (WExact.step 5 3 C [] 3 hd5_ok (by decide) (by omega) (WExact.single 3 hd3_ok (by decide)))
  -- Part 2: Weight 4
  set d4₀ : ℤ := ((2 ^ (w - 2) : ℕ) : ℤ) - 1
  set d4₁ : ℤ := -(((2 ^ (w - 1) : ℕ) : ℤ) - 1)
  set X₄ : ℤ := d4₀ + (2 : ℤ) ^ w * (d4₁ + (2 : ℤ) ^ w * (1 + (2 : ℤ) ^ G * 1))
  have hd4₀_dig : wdig w d4₀ = d4₀ := wdig_eq_self_of_bounds hw2 (by dsimp only [d4₀]; rw [hc2, hc1]; omega) (by dsimp only [d4₀]; rw [hc2, hc1]; omega)
  have hd4₀_odd : d4₀ % 2 ≠ 0 := by dsimp only [d4₀]; rw [hc2]; omega
  have hexX₄ : WExact w d4₀ [(w, d4₁), (w, 1), (G, 1)] X₄ :=
    WExact.step d4₀ d4₁ w [(w, 1), (G, 1)] _ hd4₀_dig hd4₀_odd le_rfl
      (WExact.step d4₁ 1 w [(G, 1)] _ hd3₀_dig hd3₀_odd le_rfl
        (WExact.step 1 1 G [] 1 hd1_ok (by decide) (by omega) (WExact.single 1 hd1_ok (by decide))))
  set b4₀ : ℤ := -(((2 ^ (w - 2) : ℕ) : ℤ) + 3)
  set b4₁ : ℤ := 3 * ((2 ^ (w - 3) : ℕ) : ℤ) + 1
  have hb4₀_dig : wdig w b4₀ = b4₀ := wdig_eq_self_of_bounds hw2 (by dsimp only [b4₀]; rw [hc2, hc1]; omega) (by dsimp only [b4₀]; rw [hc2, hc1]; omega)
  have hb4₀_odd : b4₀ % 2 ≠ 0 := by dsimp only [b4₀]; rw [hc2]; omega
  have hb4₁_dig : wdig w b4₁ = b4₁ := wdig_eq_self_of_bounds hw2 (by dsimp only [b4₁]; rw [hc1]; dsimp only [R]; omega) (by dsimp only [b4₁]; rw [hc1]; dsimp only [R]; omega)
  have hb4₁_odd : b4₁ % 2 ≠ 0 := by dsimp only [b4₁]; change (3 * R + 1) % 2 ≠ 0; omega
  have h3X₄_eq : 3 * X₄ = b4₀ + (2 : ℤ) ^ (w + 2) * (b4₁ + (2 : ℤ) ^ (G + (w - 2)) * 3) := by
    have hpowG : (2 : ℤ) ^ w * ((2 : ℤ) ^ w * (2 : ℤ) ^ G) = (2 : ℤ) ^ (w + 2) * (2 : ℤ) ^ (G + (w - 2)) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    dsimp only [X₄, d4₀, d4₁, b4₀, b4₁]
    calc 3 * ((((2 ^ (w - 2) : ℕ) : ℤ) - 1) + (2 : ℤ) ^ w * (-(((2 ^ (w - 1) : ℕ) : ℤ) - 1) + (2 : ℤ) ^ w * (1 + (2 : ℤ) ^ G * 1)))
        = (3 * (((2 ^ (w - 2) : ℕ) : ℤ) - 1) + 3 * (2 : ℤ) ^ w * (-(((2 ^ (w - 1) : ℕ) : ℤ) - 1)) + 3 * ((2 : ℤ) ^ w * (2 : ℤ) ^ w))
          + 3 * ((2 : ℤ) ^ w * ((2 : ℤ) ^ w * (2 : ℤ) ^ G)) := by ring
      _ = (-(((2 ^ (w - 2) : ℕ) : ℤ) + 3) + (2 : ℤ) ^ (w + 2) * (3 * ((2 ^ (w - 3) : ℕ) : ℤ) + 1))
          + 3 * ((2 : ℤ) ^ (w + 2) * (2 : ℤ) ^ (G + (w - 2))) := by
          rw [hpowG, hc2, hc1, hcw, hcw2]; dsimp only [R]; ring
      _ = -(((2 ^ (w - 2) : ℕ) : ℤ) + 3) + (2 : ℤ) ^ (w + 2) * (3 * ((2 ^ (w - 3) : ℕ) : ℤ) + 1 + (2 : ℤ) ^ (G + (w - 2)) * 3) := by ring
  have hex3X₄ : WExact w b4₀ [(w + 2, b4₁), (G + (w - 2), 3)] (3 * X₄) := by
    rw [h3X₄_eq]
    exact WExact.step b4₀ b4₁ (w + 2) [(G + (w - 2), 3)] _ hb4₀_dig hb4₀_odd (by omega)
      (WExact.step b4₁ 3 (G + (w - 2)) [] 3 hb4₁_dig hb4₁_odd (by omega) (WExact.single 3 hd3_ok (by decide)))
  refine ⟨⟨(wExact_props hw2 hexX₃).2.2.2.1, ?_, ?_⟩, ⟨(wExact_props hw2 hexX₄).2.2.2.1, ?_, ?_⟩⟩
  · have h := wExact_wnafEncode (C := C) hw2 hexX₃
    change wnafEncode w C X₃ = (d3₀, [(w + 1, 1), (C - 1, 1)])
    simpa [Nat.min_eq_left (show w + 1 ≤ C by omega), Nat.min_eq_left (show C - 1 ≤ C by omega)] using h
  · have h := wExact_wnafEncode (C := C) hw2 hex3X₃
    change wnafEncode w C (3 * X₃) = (b3₀, [(w, 5), (C, 3)])
    simpa [Nat.min_eq_left (show w ≤ C by omega)] using h
  · have h := wExact_wnafEncode (C := G + w) hw2 hexX₄
    change wnafEncode w (G + w) X₄ = (d4₀, [(w, d4₁), (w, 1), (G, 1)])
    simpa [Nat.min_eq_left (show w ≤ G + w by omega), Nat.min_eq_left (show G ≤ G + w by omega)] using h
  · have h := wExact_wnafEncode (C := G + w) hw2 hex3X₄
    change wnafEncode w (G + w) (3 * X₄) = (b4₀, [(w + 2, b4₁), (G + (w - 2), 3)])
    simpa [Nat.min_eq_left (show w + 2 ≤ G + w by omega), Nat.min_eq_left (show G + (w - 2) ≤ G + w by omega)] using h

end UniversalGapExpansion

/-! ## §2. Complete Universal Ternary `tNAF_w` Carry-Dynamics Theory (`∀ w ≥ 1, ∀ m ≥ 1`) -/

section TernaryTNAFDuality

/-- Centered `tNAF_w` digit `d ∈ [-(3^w - 1)/2, (3^w - 1)/2]` (`∀ w ≥ 1`). -/
def tdig (w : ℕ) (x : ℤ) : ℤ :=
  let r := x % ((3 ^ w : ℕ) : ℤ)
  if 2 * r < ((3 ^ w : ℕ) : ℤ) then r else r - ((3 ^ w : ℕ) : ℤ)

/-- Exact `tNAF_w` quotient `(x - tdig w x) / 3^w`. -/
def tquot (w : ℕ) (x : ℤ) : ℤ :=
  (x - tdig w x) / ((3 ^ w : ℕ) : ℤ)

def tnafWeightAux (w : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | fuel + 1, x =>
    if x = 0 then 0
    else if x % 3 = 0 then tnafWeightAux w fuel (x / 3)
    else 1 + tnafWeightAux w fuel (tquot w x)

def tnafWeight (w : ℕ) (x : ℤ) : ℕ := tnafWeightAux w x.natAbs x

def tnafTopAux (w : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | fuel + 1, x =>
    if x = 0 then 0
    else if x % 3 = 0 then 1 + tnafTopAux w fuel (x / 3)
    else
      let q := tquot w x
      if q = 0 then 0 else w + tnafTopAux w fuel q

def tnafTop (w : ℕ) (x : ℤ) : ℕ := tnafTopAux w x.natAbs x

def tnafEncodeAux (w C : ℕ) : ℕ → ℕ → ℤ → List (ℕ × ℤ)
  | 0, _, _ => []
  | fuel + 1, gap, x =>
    if x = 0 then []
    else if x % 3 = 0 then tnafEncodeAux w C fuel (gap + 1) (x / 3)
    else (min gap C, tdig w x) :: tnafEncodeAux w C fuel w (tquot w x)

def tnafEncode (w C : ℕ) (x : ℤ) : ℤ × List (ℕ × ℤ) :=
  (tdig w x, tnafEncodeAux w C x.natAbs w (tquot w x))

theorem tdig_add_mul_tquot (w : ℕ) (x : ℤ) :
    tdig w x + ((3 ^ w : ℕ) : ℤ) * tquot w x = x := by
  have hdvd : ((3 ^ w : ℕ) : ℤ) ∣ (x - tdig w x) := by
    unfold tdig; dsimp only
    split_ifs
    · exact ⟨x / ((3 ^ w : ℕ) : ℤ), by have := Int.mul_ediv_add_emod x ((3 ^ w : ℕ) : ℤ); linarith⟩
    · exact ⟨x / ((3 ^ w : ℕ) : ℤ) + 1, by have := Int.mul_ediv_add_emod x ((3 ^ w : ℕ) : ℤ); linarith⟩
  have hmul : ((3 ^ w : ℕ) : ℤ) * tquot w x = x - tdig w x := Int.mul_ediv_cancel' hdvd
  linarith

theorem tdig_props {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hnd : x % 3 ≠ 0) :
    tdig w x ≠ 0 ∧ tdig w x % 3 ≠ 0 ∧
    2 * (tdig w x).natAbs ≤ 3 ^ w - 1 := by
  have h3w : 3 ≤ 3 ^ w := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
  have hpos : (0 : ℤ) < ((3 ^ w : ℕ) : ℤ) := by positivity
  have hr0 : 0 ≤ x % ((3 ^ w : ℕ) : ℤ) := Int.emod_nonneg x (ne_of_gt hpos)
  have hr1 : x % ((3 ^ w : ℕ) : ℤ) < ((3 ^ w : ℕ) : ℤ) := Int.emod_lt_of_pos x hpos
  have h3dvd : (3 : ℤ) ∣ ((3 ^ w : ℕ) : ℤ) := by
    have : 3 ∣ 3 ^ w := by
      have : w = (w - 1) + 1 := by omega
      rw [this, pow_succ']; exact dvd_mul_right 3 _
    exact_mod_cast this
  obtain ⟨q, hq⟩ := h3dvd
  have h3mod0 : ((3 ^ w : ℕ) : ℤ) % 3 = 0 := by rw [hq]; omega
  have hrmod3 : (x % ((3 ^ w : ℕ) : ℤ)) % 3 ≠ 0 := by
    have hdiv : 3 * (q * (x / ((3 ^ w : ℕ) : ℤ))) + x % ((3 ^ w : ℕ) : ℤ) = x := by
      calc 3 * (q * (x / ((3 ^ w : ℕ) : ℤ))) + x % ((3 ^ w : ℕ) : ℤ)
          = ((3 ^ w : ℕ) : ℤ) * (x / ((3 ^ w : ℕ) : ℤ)) + x % ((3 ^ w : ℕ) : ℤ) := by rw [hq]; ring
        _ = x := Int.mul_ediv_add_emod x _
    omega
  have h3odd : ((3 ^ w : ℕ) : ℤ) % 2 = 1 := by
    have : 3 ^ w % 2 = 1 := by rw [Nat.pow_mod]; simp
    exact_mod_cast this
  unfold tdig; dsimp only
  split_ifs with hlt
  · refine ⟨by omega, hrmod3, by omega⟩
  · refine ⟨by omega, by omega, by omega⟩

theorem tdig_eq_self_of_bounds {w : ℕ} {d : ℤ}
    (hlo : -((3 ^ w : ℕ) : ℤ) < 2 * d) (hhi : 2 * d < ((3 ^ w : ℕ) : ℤ)) :
    tdig w d = d := by
  unfold tdig; dsimp only
  by_cases hd0 : 0 ≤ d
  · have hmod : d % ((3 ^ w : ℕ) : ℤ) = d := Int.emod_eq_of_lt hd0 (by omega)
    rw [hmod]; simp only [hhi, ↓reduceIte]
  · have hmod : d % ((3 ^ w : ℕ) : ℤ) = d + ((3 ^ w : ℕ) : ℤ) := by
      have h1 : (d + ((3 ^ w : ℕ) : ℤ)) % ((3 ^ w : ℕ) : ℤ) = d + ((3 ^ w : ℕ) : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rwa [Int.add_emod_right] at h1
    rw [hmod]
    have hge : ¬ 2 * (d + ((3 ^ w : ℕ) : ℤ)) < ((3 ^ w : ℕ) : ℤ) := by omega
    simp only [hge, ↓reduceIte]; omega

theorem tquot_of_tdig_eq (w : ℕ) {d : ℤ} (h : tdig w d = d) : tquot w d = 0 := by
  unfold tquot; rw [h, sub_self, Int.zero_ediv]

theorem tdig_add_mul (w : ℕ) (a b : ℤ) :
    tdig w (a + ((3 ^ w : ℕ) : ℤ) * b) = tdig w a := by
  unfold tdig; simp [Int.add_mul_emod_self_left]

theorem tquot_add_mul (w : ℕ) (a b : ℤ) :
    tquot w (a + ((3 ^ w : ℕ) : ℤ) * b) = tquot w a + b := by
  have hpos : (0 : ℤ) < ((3 ^ w : ℕ) : ℤ) := by positivity
  unfold tquot; rw [tdig_add_mul]
  have h1 : a + ((3 ^ w : ℕ) : ℤ) * b - tdig w a = (a - tdig w a) + b * ((3 ^ w : ℕ) : ℤ) := by ring
  rw [h1, Int.add_mul_ediv_right _ _ (ne_of_gt hpos)]

theorem tquot_natAbs_lt {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hnd : x % 3 ≠ 0) :
    (tquot w x).natAbs < x.natAbs := by
  obtain ⟨_, _, hdabs⟩ := tdig_props hw hnd
  have hdecomp := tdig_add_mul_tquot w x
  have h3w : 3 ≤ 3 ^ w := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
  have hxne : x ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hxne
  have hmul : 3 ^ w * (tquot w x).natAbs ≤ x.natAbs + (tdig w x).natAbs := by
    have h1 : (((3 ^ w : ℕ) : ℤ) * tquot w x).natAbs = 3 ^ w * (tquot w x).natAbs := by rw [Int.natAbs_mul]; rfl
    rw [← h1, show ((3 ^ w : ℕ) : ℤ) * tquot w x = x - tdig w x by linarith]; omega
  by_cases hlt : 2 * x.natAbs ≤ 3 ^ w - 1
  · have hd : tdig w x = x := tdig_eq_self_of_bounds (by omega) (by omega)
    rw [tquot_of_tdig_eq w hd]; simp; omega
  · have : 3 ^ w * (tquot w x).natAbs < 3 ^ w * x.natAbs := by
      have : 2 * (3 ^ w * (tquot w x).natAbs) < 2 * (3 ^ w * x.natAbs) := by
        have h2 : 3 * x.natAbs ≤ 3 ^ w * x.natAbs := Nat.mul_le_mul_right _ h3w
        omega
      omega
    exact Nat.lt_of_mul_lt_mul_left this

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
        by_cases h3 : x % 3 = 0
        · simp only [h3, ↓reduceIte]; exact ih (by omega) (by omega)
        · simp only [h3, ↓reduceIte]
          have hq := tquot_natAbs_lt hw h3
          exact congrArg (1 + ·) (ih (by omega) (by omega))

theorem tnafWeight_zero (w : ℕ) : tnafWeight w 0 = 0 := rfl

theorem tnafWeight_div3 {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (h3 : x % 3 = 0) :
    tnafWeight w x = tnafWeight w (x / 3) := by
  by_cases hx : x = 0
  · subst hx; rfl
  · have hpos : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
    unfold tnafWeight
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hpos
    rw [show x.natAbs = f + 1 by omega]
    simp only [tnafWeightAux, hx, h3, ↓reduceIte]
    exact tnafWeightAux_eq hw (by omega) le_rfl

theorem tnafWeight_nd3 {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hnd : x % 3 ≠ 0) :
    tnafWeight w x = 1 + tnafWeight w (tquot w x) := by
  have hx : x ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
  have hpos : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
  have hq := tquot_natAbs_lt hw hnd
  unfold tnafWeight
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hpos
  rw [show x.natAbs = f + 1 by omega]
  simp only [tnafWeightAux, hx, hnd, ↓reduceIte]
  exact congrArg (1 + ·) (tnafWeightAux_eq hw (by omega) le_rfl)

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
        by_cases h3 : x % 3 = 0
        · simp only [h3, ↓reduceIte]; exact congrArg (1 + ·) (ih (by omega) (by omega))
        · simp only [h3, ↓reduceIte]
          by_cases hq : tquot w x = 0
          · simp only [hq, ↓reduceIte]
          · simp only [hq, ↓reduceIte]
            have hqlt := tquot_natAbs_lt hw h3
            exact congrArg (w + ·) (ih (by omega) (by omega))

theorem tnafTop_div3 {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hx : x ≠ 0) (h3 : x % 3 = 0) :
    tnafTop w x = 1 + tnafTop w (x / 3) := by
  have hpos : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
  unfold tnafTop
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hpos
  rw [show x.natAbs = f + 1 by omega]
  simp only [tnafTopAux, hx, h3, ↓reduceIte]
  exact congrArg (1 + ·) (tnafTopAux_eq hw (by omega) le_rfl)

theorem tnafTop_nd3_zero {w : ℕ} {x : ℤ} (hnd : x % 3 ≠ 0) (hq : tquot w x = 0) :
    tnafTop w x = 0 := by
  have hx : x ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
  have hpos : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
  unfold tnafTop
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hpos
  rw [show x.natAbs = f + 1 by omega]
  simp only [tnafTopAux, hx, hnd, hq, ↓reduceIte]

theorem tnafTop_nd3_ne {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hnd : x % 3 ≠ 0) (hq : tquot w x ≠ 0) :
    tnafTop w x = w + tnafTop w (tquot w x) := by
  have hx : x ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
  have hpos : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
  have hqlt := tquot_natAbs_lt hw hnd
  unfold tnafTop
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hpos
  rw [show x.natAbs = f + 1 by omega]
  simp only [tnafTopAux, hx, hnd, hq, ↓reduceIte]
  exact congrArg (w + ·) (tnafTopAux_eq hw (by omega) le_rfl)

theorem tnafTop_three_pow_mul {w : ℕ} (hw : 1 ≤ w) :
    ∀ (k : ℕ) {x : ℤ}, x ≠ 0 → tnafTop w ((3 : ℤ) ^ k * x) = k + tnafTop w x := by
  intro k; induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have hne : (3 : ℤ) ^ (k + 1) * x ≠ 0 := mul_ne_zero (by positivity) hx
    have h3 : ((3 : ℤ) ^ (k + 1) * x) % 3 = 0 := by rw [pow_succ', mul_assoc]; omega
    have hdiv : ((3 : ℤ) ^ (k + 1) * x) / 3 = (3 : ℤ) ^ k * x := by
      rw [pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
    rw [tnafTop_div3 hw hne h3, hdiv, ih hx]; omega

theorem tnafWeight_three_pow_mul {w : ℕ} (hw : 1 ≤ w) :
    ∀ (k : ℕ) (x : ℤ), tnafWeight w ((3 : ℤ) ^ k * x) = tnafWeight w x := by
  intro k; induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    have h3 : ((3 : ℤ) ^ (k + 1) * x) % 3 = 0 := by rw [pow_succ', mul_assoc]; omega
    have hdiv : ((3 : ℤ) ^ (k + 1) * x) / 3 = (3 : ℤ) ^ k * x := by
      rw [pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
    rw [tnafWeight_div3 hw h3, hdiv, ih]

theorem tnaf_isolation {w : ℕ} (hw : 1 ≤ w) :
    ∀ {A B : ℤ} {g : ℕ}, A ≠ 0 → B ≠ 0 → tnafTop w A + w ≤ g →
      A + (3 : ℤ) ^ g * B ≠ 0 ∧
      tnafWeight w (A + (3 : ℤ) ^ g * B) = tnafWeight w A + tnafWeight w B ∧
      tnafTop w (A + (3 : ℤ) ^ g * B) = g + tnafTop w B := by
  have hall : ∀ (n : ℕ) {A B : ℤ} {g : ℕ}, A.natAbs ≤ n → A ≠ 0 → B ≠ 0 → tnafTop w A + w ≤ g →
      A + (3 : ℤ) ^ g * B ≠ 0 ∧
      tnafWeight w (A + (3 : ℤ) ^ g * B) = tnafWeight w A + tnafWeight w B ∧
      tnafTop w (A + (3 : ℤ) ^ g * B) = g + tnafTop w B := by
    intro n; induction n with
    | zero => intro A _ _ hle hAne; omega
    | succ n ih =>
      intro A B g hle hAne hBne hgap
      by_cases h3 : A % 3 = 0
      · have htopA := tnafTop_div3 hw hAne h3
        obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
        rw [show 1 + g' = g' + 1 by omega] at hgap ⊢
        have hsum_3 : (A + (3 : ℤ) ^ (g' + 1) * B) % 3 = 0 := by rw [pow_succ', mul_assoc]; omega
        have hsum_div : (A + (3 : ℤ) ^ (g' + 1) * B) / 3 = A / 3 + (3 : ℤ) ^ g' * B := by
          have hA3 : A = 3 * (A / 3) := by omega
          conv_lhs => rw [hA3, pow_succ', mul_assoc, ← mul_add]
          exact Int.mul_ediv_cancel_left _ (by decide)
        obtain ⟨hsub_ne, hsub_wt, hsub_top⟩ :=
          ih (A := A / 3) (B := B) (g := g') (by omega) (by omega) hBne (by omega)
        have hne : A + (3 : ℤ) ^ (g' + 1) * B ≠ 0 := by intro h0; rw [h0] at hsum_div; exact hsub_ne hsum_div.symm
        refine ⟨hne, ?_, ?_⟩
        · rw [tnafWeight_div3 hw hsum_3, hsum_div, hsub_wt, tnafWeight_div3 hw h3]
        · rw [tnafTop_div3 hw hne hsum_3, hsum_div, hsub_top]; omega
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show w ≤ g by omega)
        have hpow : (3 : ℤ) ^ g = ((3 ^ w : ℕ) : ℤ) * (3 : ℤ) ^ k := by rw [hk, pow_add]; push_cast; rfl
        have hsum_nd : (A + (3 : ℤ) ^ g * B) % 3 ≠ 0 := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        have hsum_ne : A + (3 : ℤ) ^ g * B ≠ 0 := by intro h0; rw [h0] at hsum_nd; simp at hsum_nd
        have hq : tquot w (A + (3 : ℤ) ^ g * B) = tquot w A + (3 : ℤ) ^ k * B := by rw [hpow, mul_assoc, tquot_add_mul]
        by_cases hqA : tquot w A = 0
        · rw [hqA, zero_add] at hq
          have hqne : (3 : ℤ) ^ k * B ≠ 0 := mul_ne_zero (by positivity) hBne
          refine ⟨hsum_ne, ?_, ?_⟩
          · rw [tnafWeight_nd3 hw hsum_nd, hq, tnafWeight_three_pow_mul hw, tnafWeight_nd3 hw h3, hqA, tnafWeight_zero]
          · rw [tnafTop_nd3_ne hw hsum_nd (by rwa [hq]), hq, tnafTop_three_pow_mul hw k hBne]; omega
        · have htopA := tnafTop_nd3_ne hw h3 hqA
          have hqlt := tquot_natAbs_lt hw h3
          obtain ⟨hsub_ne, hsub_wt, hsub_top⟩ :=
            ih (A := tquot w A) (B := B) (g := k) (by omega) hqA hBne (by omega)
          refine ⟨hsum_ne, ?_, ?_⟩
          · rw [tnafWeight_nd3 hw hsum_nd, hq, hsub_wt, tnafWeight_nd3 hw h3]; omega
          · rw [tnafTop_nd3_ne hw hsum_nd (by rwa [hq]), hq, hsub_top]; omega
  intro A B g; exact hall A.natAbs le_rfl

/-- Exact uncapped `tNAF_w` realization (`∀ w ≥ 1`). -/
inductive TExact (w : ℕ) : ℤ → List (ℕ × ℤ) → ℤ → Prop
  | single (d₀ : ℤ) : tdig w d₀ = d₀ → d₀ % 3 ≠ 0 → TExact w d₀ [] d₀
  | step (d₀ d₁ : ℤ) (g : ℕ) (rest : List (ℕ × ℤ)) (y : ℤ) :
      tdig w d₀ = d₀ → d₀ % 3 ≠ 0 → w ≤ g →
      TExact w d₁ rest y →
      TExact w d₀ ((g, d₁) :: rest) (d₀ + (3 : ℤ) ^ g * y)

theorem tExact_props {w : ℕ} (hw : 1 ≤ w) {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}
    (h : TExact w d₀ rest x) :
    x ≠ 0 ∧ x % 3 ≠ 0 ∧ tdig w x = d₀ ∧ tnafWeight w x = rest.length + 1 ∧
    tdig w d₀ = d₀ ∧ d₀ % 3 ≠ 0 ∧
    (∀ p ∈ rest, w ≤ p.1 ∧ tdig w p.2 = p.2 ∧ p.2 % 3 ≠ 0) := by
  induction h with
  | single d₀ hd hnd =>
    have hq := tquot_of_tdig_eq w hd
    have hne : d₀ ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
    refine ⟨hne, hnd, hd, ?_, hd, hnd, by simp⟩
    rw [tnafWeight_nd3 hw hnd, hq, tnafWeight_zero]; rfl
  | step d₀ d₁ g rest y hd hnd hgr hy ih =>
    obtain ⟨hyne, _, _, hywt, hd₁, hd₁nd, hrest_p⟩ := ih
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
    have htop0 : tnafTop w d₀ + w ≤ g := by
      rw [tnafTop_nd3_zero hnd (tquot_of_tdig_eq w hd), zero_add]; exact hgr
    obtain ⟨hxne, hxwt, _⟩ := tnaf_isolation hw hdne hyne htop0
    have hxnd : (d₀ + (3 : ℤ) ^ g * y) % 3 ≠ 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
    have hdig : tdig w (d₀ + (3 : ℤ) ^ g * y) = d₀ := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hgr
      rw [he, pow_add, mul_assoc]
      have h3w : (3 : ℤ) ^ w = ((3 ^ w : ℕ) : ℤ) := by push_cast; rfl
      rw [h3w, tdig_add_mul, hd]
    have hwd0 : tnafWeight w d₀ = 1 := by
      rw [tnafWeight_nd3 hw hnd, tquot_of_tdig_eq w hd, tnafWeight_zero]
    refine ⟨hxne, hxnd, hdig, ?_, hd, hnd, ?_⟩
    · rw [hxwt, hwd0, hywt]; simp; omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hgr, hd₁, hd₁nd⟩
      · exact hrest_p p hp'

/-- **EXACT SHARP UNIVERSAL `tNAF_w` TERNARY MAGNITUDE BAND (`∀ w ≥ 1`, `3 ∤ x`)**:
$$3^{\mathrm{tnafTop}_w(x)} + 1 \;\le\; 2 \cdot |x| \;\le\; 3^{\mathrm{tnafTop}_w(x) + w} - 1.$$
Both bounds are exact equalities for EVERY `w ≥ 1` (e.g., `x = 1` & `x = (3^w - 1) / 2`)! -/
theorem tnaf_exact_magnitude_band {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hnd : x % 3 ≠ 0) :
    3 ^ (tnafTop w x) + 1 ≤ 2 * x.natAbs ∧
    2 * x.natAbs ≤ 3 ^ (tnafTop w x + w) - 1 := by
  have h3w : 3 ≤ 3 ^ w := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
  have hall : ∀ (n : ℕ) (z : ℤ), z.natAbs ≤ n → z % 3 ≠ 0 →
      3 ^ (tnafTop w z) + 1 ≤ 2 * z.natAbs ∧
      2 * z.natAbs ≤ 3 ^ (tnafTop w z + w) - 1 := by
    intro n; induction n with
    | zero => intro z hle hnd; omega
    | succ n ih =>
      intro z hle hnd
      obtain ⟨hdne, hdnd, hdabs⟩ := tdig_props hw hnd
      have hdecomp := tdig_add_mul_tquot w z
      by_cases hq0 : tquot w z = 0
      · rw [tnafTop_nd3_zero hnd hq0, pow_zero, zero_add]
        have hz : z = tdig w z := by rw [hq0, mul_zero, add_zero] at hdecomp; exact hdecomp.symm
        have hz1 : 1 ≤ z.natAbs := Int.natAbs_pos.mpr (by rw [hz]; exact hdne)
        rw [hz]; omega
      · -- Peel `3^e` from `tquot w z` so `tquot w z = 3^e * y` with `3 ∤ y`!
        have hqlt := tquot_natAbs_lt hw hnd
        have hpeel : ∀ (f : ℕ) (q : ℤ), q.natAbs ≤ f → q ≠ 0 →
            ∃ (e : ℕ) (y : ℤ), q = (3 : ℤ) ^ e * y ∧ y % 3 ≠ 0 ∧ y.natAbs ≤ q.natAbs := by
          intro f; induction f with
          | zero => intro q hq hne; omega
          | succ f ihf =>
            intro q hq hne
            by_cases h3 : q % 3 = 0
            · obtain ⟨e, y, hqy, hynd, hyle⟩ := ihf (q / 3) (by omega) (by omega)
              refine ⟨e + 1, y, ?_, hynd, by omega⟩
              have : q = 3 * (q / 3) := by omega
              rw [this, hqy, pow_succ', mul_assoc]
            · exact ⟨0, q, by simp, h3, le_rfl⟩
        obtain ⟨e, y, hqy, hynd, hyle⟩ := hpeel (tquot w z).natAbs (tquot w z) le_rfl hq0
        have hyne : y ≠ 0 := by intro h0; rw [h0] at hynd; simp at hynd
        have htop_z : tnafTop w z = w + e + tnafTop w y := by
          rw [tnafTop_nd3_ne hw hnd hq0, hqy, tnafTop_three_pow_mul hw e hyne]; omega
        obtain ⟨hlo_y, hhi_y⟩ := ih y (by omega) hynd
        have hz_eq : z = tdig w z + (3 : ℤ) ^ (w + e) * y := by
          have h3w_z : ((3 ^ w : ℕ) : ℤ) = (3 : ℤ) ^ w := by push_cast; rfl
          conv_lhs => rw [← hdecomp]
          rw [hqy, h3w_z, ← mul_assoc, ← pow_add]
        have htri_hi : z.natAbs ≤ (tdig w z).natAbs + 3 ^ (w + e) * y.natAbs := by
          have h1 := Int.natAbs_add_le (tdig w z) ((3 : ℤ) ^ (w + e) * y)
          rw [← hz_eq, Int.natAbs_mul, Int.natAbs_pow] at h1; exact h1
        have htri_lo : 3 ^ (w + e) * y.natAbs ≤ z.natAbs + (tdig w z).natAbs := by
          have h1 := Int.natAbs_add_le z (-(tdig w z))
          have h2 : z + -(tdig w z) = (3 : ℤ) ^ (w + e) * y := by linarith only [hz_eq]
          rw [h2, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow] at h1; exact h1
        have hpow_g : 3 ^ w ≤ 3 ^ (w + e) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow1 : 3 ^ (w + e) * 3 ^ tnafTop w y = 3 ^ (w + e + tnafTop w y) := by rw [← pow_add]
        have hpow2 : 3 ^ (w + e) * 3 ^ (tnafTop w y + w) = 3 ^ (w + e + tnafTop w y + w) := by rw [← pow_add]; congr 1; omega
        rw [htop_z]
        refine ⟨?_, ?_⟩
        · have hm := Nat.mul_le_mul_left (3 ^ (w + e)) hlo_y
          rw [Nat.mul_add, mul_one, hpow1] at hm
          have : 3 ^ (w + e) * (2 * y.natAbs) = 2 * (3 ^ (w + e) * y.natAbs) := by ring
          omega
        · have hm := Nat.mul_le_mul_left (3 ^ (w + e)) hhi_y
          have h1 : 1 ≤ 3 ^ (tnafTop w y + w) := Nat.one_le_pow _ 3 (by decide)
          have h2 : 3 ^ (w + e) * (3 ^ (tnafTop w y + w) - 1) = 3 ^ (w + e + tnafTop w y + w) - 3 ^ (w + e) := by
            rw [Nat.mul_sub_left_distrib, mul_one, hpow2]
          have h3 : 3 ^ (w + e) * (2 * y.natAbs) = 2 * (3 ^ (w + e) * y.natAbs) := by ring
          have h4 : 3 ^ (w + e) ≤ 3 ^ (w + e + tnafTop w y + w) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
  exact hall x.natAbs x le_rfl hnd

/-- **Universal Backward Ternary `tNAF_w` `2^v`-Shift Gap-Shrinkage Law (`∀ w ≥ 1, ∀ v ≥ 1`)**:
Whenever `3 * aOut + 1 = 2^v * A` with `3 ∤ A` and `3 ∤ aOut`, our exact `tNAF_w` magnitude band yields:
- `2^v * (3^(tnafTop w A) + 1) ≤ 3^(tnafTop w aOut + w + 1) - 1`, AND
- `3^(tnafTop w aOut + 1) + 1 ≤ 2^v * (3^(tnafTop w A + w) - 1)`!
- **Balanced Ternary `w = 1, v = 1` Exact Band**: `tnafTop 1 A - 1 ≤ tnafTop 1 aOut ≤ tnafTop 1 A`! -/
theorem tnaf_bwd_syr_gap_shrinkage_exact_band {w v : ℕ} (hw : 1 ≤ w) (hv : 1 ≤ v)
    {A aOut : ℤ} (hAnd : A % 3 ≠ 0) (haOut_nd : aOut % 3 ≠ 0)
    (hstep : 3 * aOut + 1 = ((2 ^ v : ℕ) : ℤ) * A) :
    2 ^ v * (3 ^ tnafTop w A + 1) ≤ 3 ^ (tnafTop w aOut + w + 1) - 1 ∧
    3 ^ (tnafTop w aOut + 1) + 1 ≤ 2 ^ v * (3 ^ (tnafTop w A + w) - 1) ∧
    (w = 1 → v = 1 → tnafTop 1 A ≤ tnafTop 1 aOut + 1 ∧ tnafTop 1 aOut ≤ tnafTop 1 A) := by
  obtain ⟨hloA, hhiA⟩ := tnaf_exact_magnitude_band hw hAnd
  obtain ⟨hloB, hhiB⟩ := tnaf_exact_magnitude_band hw haOut_nd
  have habs : 2 ^ v * A.natAbs = (3 * aOut + 1).natAbs := by
    have h1 : (((2 ^ v : ℕ) : ℤ) * A).natAbs = 2 ^ v * A.natAbs := by rw [Int.natAbs_mul]; rfl
    rw [← h1, hstep]
  have hlo3 : 3 * aOut.natAbs - 1 ≤ (3 * aOut + 1).natAbs := by omega
  have hhi3 : (3 * aOut + 1).natAbs ≤ 3 * aOut.natAbs + 1 := by omega
  have h1 : 2 ^ v * (3 ^ tnafTop w A + 1) ≤ 3 ^ (tnafTop w aOut + w + 1) - 1 := by
    have hmA := Nat.mul_le_mul_left (2 ^ v) hloA
    have hmB := Nat.mul_le_mul_left 3 hhiB
    have hpow : 3 * 3 ^ (tnafTop w aOut + w) = 3 ^ (tnafTop w aOut + w + 1) := by rw [pow_succ']
    have hsub : 3 * (3 ^ (tnafTop w aOut + w) - 1) = 3 ^ (tnafTop w aOut + w + 1) - 3 := by
      rw [Nat.mul_sub_left_distrib, mul_one, hpow]
    have hge3 : 3 ≤ 3 ^ (tnafTop w aOut + w + 1) := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have hc1 : 2 ^ v * (2 * A.natAbs) = 2 * (2 ^ v * A.natAbs) := by ring
    have hc2 : 3 * (2 * aOut.natAbs) = 2 * (3 * aOut.natAbs) := by ring
    omega
  have h2 : 3 ^ (tnafTop w aOut + 1) + 1 ≤ 2 ^ v * (3 ^ (tnafTop w A + w) - 1) := by
    have hmA := Nat.mul_le_mul_left (2 ^ v) hhiA
    have hmB := Nat.mul_le_mul_left 3 hloB
    have hpow : 3 * 3 ^ tnafTop w aOut = 3 ^ (tnafTop w aOut + 1) := by rw [pow_succ']
    have hc1 : 2 ^ v * (2 * A.natAbs) = 2 * (2 ^ v * A.natAbs) := by ring
    have hc2 : 3 * (2 * aOut.natAbs) = 2 * (3 * aOut.natAbs) := by ring
    omega
  refine ⟨h1, h2, ?_⟩
  intro hw1 hv1; subst hw1; subst hv1
  rw [show tnafTop 1 aOut + 1 + 1 = tnafTop 1 aOut + 2 by omega] at h1
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show tnafTop 1 aOut + 2 ≤ tnafTop 1 A by omega)
    omega
  · by_contra hgt
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show tnafTop 1 A + 1 ≤ tnafTop 1 aOut by omega)
    have h3 : 3 ^ (tnafTop 1 A + 2) = 3 * 3 ^ (tnafTop 1 A + 1) := by rw [pow_succ']
    omega

/-- Helper: splitting `TExact 1` at `K ≥ 1` (exact ternary dual of `wExact_split_pos`). -/
private theorem tExact1_split_pos :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {A : ℤ}, TExact 1 d₀ rest A → ∀ (K : ℕ), 1 ≤ K →
      ∃ (A_lo : ℤ) (r_lo : List (ℕ × ℤ)),
        TExact 1 d₀ r_lo A_lo ∧
        tnafTop 1 A_lo < K ∧
        r_lo.length ≤ rest.length ∧
        (A = A_lo ∨
          ∃ (p_r : ℕ) (A_hi : ℤ),
            K ≤ p_r ∧ A_hi % 3 ≠ 0 ∧ A_hi ≠ 0 ∧
            A = A_lo + (3 : ℤ) ^ p_r * A_hi ∧
            (∃ q ∈ rest, q.1 = p_r - tnafTop 1 A_lo) ∧
            r_lo.length + 1 ≤ rest.length) := by
  intro d₀ rest A hA
  induction hA with
  | single d₀ hd hnd =>
    intro K hK
    have htop0 : tnafTop 1 d₀ = 0 := tnafTop_nd3_zero hnd (tquot_of_tdig_eq 1 hd)
    exact ⟨d₀, [], TExact.single d₀ hd hnd, by omega, le_rfl, Or.inl rfl⟩
  | step d₀ d₁ g rest y hd hnd hgr hy ih =>
    intro K hK
    obtain ⟨hyne, hynd, _, _, _, _, _⟩ := tExact_props le_rfl hy
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
    have htop0 : tnafTop 1 d₀ = 0 := tnafTop_nd3_zero hnd (tquot_of_tdig_eq 1 hd)
    by_cases hgK : K ≤ g
    · refine ⟨d₀, [], TExact.single d₀ hd hnd, by omega, Nat.zero_le _, Or.inr ⟨g, y, hgK, hynd, hyne, rfl, ?_, by simp⟩⟩
      exact ⟨(g, d₁), List.mem_cons_self .., by omega⟩
    · obtain ⟨y_lo, ry_lo, hy_lo, hy_top, hry_len, hcases⟩ := ih (K - g) (by omega)
      have hylo_ne : y_lo ≠ 0 := (tExact_props le_rfl hy_lo).1
      have hAlo : TExact 1 d₀ ((g, d₁) :: ry_lo) (d₀ + (3 : ℤ) ^ g * y_lo) :=
        TExact.step d₀ d₁ g ry_lo y_lo hd hnd hgr hy_lo
      have hAlo_top : tnafTop 1 (d₀ + (3 : ℤ) ^ g * y_lo) = g + tnafTop 1 y_lo :=
        (tnaf_isolation (w := 1) le_rfl hdne hylo_ne (g := g) (by omega)).2.2
      have hAlo_lt : tnafTop 1 (d₀ + (3 : ℤ) ^ g * y_lo) < K := by clear hcases; omega
      refine ⟨d₀ + (3 : ℤ) ^ g * y_lo, (g, d₁) :: ry_lo, hAlo, hAlo_lt, Nat.succ_le_succ hry_len, ?_⟩
      rcases hcases with rfl | ⟨p_r, A_hi, hpr_ge, hAhi_nd, hAhi_ne, hy_eq, ⟨q, hqmem, hqeq⟩, hlen1⟩
      · exact Or.inl rfl
      · right
        have hqeq' : q.1 = g + p_r - tnafTop 1 (d₀ + (3 : ℤ) ^ g * y_lo) := by rw [hAlo_top]; omega
        refine ⟨g + p_r, A_hi, by omega, hAhi_nd, hAhi_ne, ?_, ⟨q, List.mem_cons_of_mem _ hqmem, hqeq'⟩, Nat.succ_le_succ hlen1⟩
        rw [hy_eq, pow_add]; ring

/-- Helper: splitting `TExact 1` at `tU ≥ 1`. -/
private theorem tExact1_split_at_tU :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {A : ℤ}, TExact 1 d₀ rest A →
      ∀ (tU : ℕ), 1 ≤ tU →
        tnafTop 1 A < tU ∨
        ∃ (B A_ab : ℤ) (d_ab : ℤ) (r_ab : List (ℕ × ℤ)) (q₀ : ℕ),
          B % 3 ≠ 0 ∧ tnafTop 1 B < tU ∧ tnafTop 1 B + 1 ≤ q₀ ∧ tU ≤ q₀ ∧
          TExact 1 d_ab r_ab A_ab ∧
          A = B + (3 : ℤ) ^ q₀ * A_ab ∧
          q₀ + tnafTop 1 A_ab = tnafTop 1 A ∧
          r_ab.length + 1 ≤ rest.length := by
  intro d₀ rest A hA
  induction hA with
  | single d₀ hd hnd =>
    intro tU htU
    have htop0 : tnafTop 1 d₀ = 0 := tnafTop_nd3_zero hnd (tquot_of_tdig_eq 1 hd)
    exact Or.inl (by omega)
  | step d₀ d₁ g rest y hd hnd hgr hy ih =>
    intro tU htU
    obtain ⟨hyne, _, _, _, _, _, _⟩ := tExact_props le_rfl hy
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
    have htop0 : tnafTop 1 d₀ = 0 := tnafTop_nd3_zero hnd (tquot_of_tdig_eq 1 hd)
    have htopX := (tnaf_isolation (w := 1) le_rfl hdne hyne (g := g) (by omega)).2.2
    by_cases hgt : tU ≤ g
    · right
      exact ⟨d₀, y, d₁, rest, g, hnd, by omega, by omega, hgt, hy, rfl, by omega, by simp⟩
    · rcases ih (tU - g) (by omega) with hlt | ⟨By, A_ab, d_ab, r_ab, q₀, hBynd, hBytop, hBygap, hq0ge, hAab, hy_eq, hq0top, hrlen⟩
      · left; omega
      · right
        have hByne : By ≠ 0 := by intro h0; rw [h0] at hBynd; simp at hBynd
        have hBnd : (d₀ + (3 : ℤ) ^ g * By) % 3 ≠ 0 := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        have hBtop := (tnaf_isolation (w := 1) le_rfl hdne hByne (g := g) (by omega)).2.2
        refine ⟨d₀ + (3 : ℤ) ^ g * By, A_ab, d_ab, r_ab, g + q₀, hBnd, by omega, by omega, by omega, hAab, ?_, by omega, by simp; omega⟩
        rw [hy_eq, pow_add]; ring

/-- Core `3`-adic telescoping step for Balanced Ternary `2 * A` (exact dual of `wnaf_two_adic_telescope`)! -/
private theorem bt_three_adic_telescope {U : ℤ} (hUnd : U % 3 ≠ 0) :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {A : ℤ}, TExact 1 d₀ rest A →
      ∀ (B : ℤ) (pos K : ℕ),
        tnafTop 1 U ≤ pos →
        pos + tnafTop 1 A < K →
        ((B = 0 ∧ pos = 0) ∨ (B % 3 ≠ 0 ∧ tnafTop 1 B + 1 ≤ pos)) →
        ((3 : ℤ) ^ K ∣ (2 * (B + (3 : ℤ) ^ pos * A) - U)) →
        2 * (B + (3 : ℤ) ^ pos * A) ≠ U →
        K ≤ pos + (rest.length + 1) := by
  intro d₀ rest A hA
  induction hA with
  | single d₀ hd hnd =>
    intro B pos K htU hltK hB hdvd hne
    have htop0 : tnafTop 1 d₀ = 0 := tnafTop_nd3_zero hnd (tquot_of_tdig_eq 1 hd)
    have hU_hi : 2 * U.natAbs ≤ 3 ^ (tnafTop 1 U + 1) - 1 := (tnaf_exact_magnitude_band le_rfl hUnd).2
    have hS_hi : 2 * (B + (3 : ℤ) ^ pos * d₀).natAbs ≤ 3 ^ (pos + 1) - 1 := by
      rcases hB with ⟨rfl, rfl⟩ | ⟨hBnd, hBgap⟩
      · simp only [zero_add, pow_zero, one_mul]
        have := (tdig_props (w := 1) le_rfl hnd).2.2; rwa [hd] at this
      · have hBne : B ≠ 0 := by intro h0; rw [h0] at hBnd; simp at hBnd
        have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
        have hSnd : (B + (3 : ℤ) ^ pos * d₀) % 3 ≠ 0 := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ pos by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        have hStop := (tnaf_isolation (w := 1) le_rfl hBne hdne hBgap).2.2
        have h := (tnaf_exact_magnitude_band (w := 1) le_rfl hSnd).2
        rwa [hStop, htop0, add_zero] at h
    have hpowU : 3 ^ (tnafTop 1 U + 1) ≤ 3 ^ (pos + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3p : 3 * 3 ^ (pos + 1) = 3 ^ (pos + 2) := by
      conv_rhs => rw [show pos + 2 = (pos + 1) + 1 by omega, pow_succ']
    have hdiff_lt : (2 * (B + (3 : ℤ) ^ pos * d₀) - U).natAbs < 3 ^ (pos + 2) := by
      have htri := Int.natAbs_add_le (2 * (B + (3 : ℤ) ^ pos * d₀)) (-U)
      rw [Int.natAbs_neg, Int.natAbs_mul] at htri
      have h1 : (2 * (B + (3 : ℤ) ^ pos * d₀) - U).natAbs ≤ 2 * (B + (3 : ℤ) ^ pos * d₀).natAbs + U.natAbs := by
        simpa [sub_eq_add_neg] using htri
      omega
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr (by intro h0; rw [h0, mul_zero] at hq; exact hne (sub_eq_zero.mp hq))
    have habs : (2 * (B + (3 : ℤ) ^ pos * d₀) - U).natAbs = 3 ^ K * q.natAbs := by
      rw [hq, Int.natAbs_mul, Int.natAbs_pow]; rfl
    have h3K_lt : 3 ^ K < 3 ^ (pos + 2) := by have := Nat.le_mul_of_pos_right (3 ^ K) hq1; omega
    by_contra hgt
    have : 3 ^ (pos + 2) ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  | step d₀ d₁ g rest y hd hnd hgr hy ih =>
    intro B pos K htU hltK hB hdvd hne
    obtain ⟨hyne, hynd, _, _, _, _, _⟩ := tExact_props le_rfl hy
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
    have htop0 : tnafTop 1 d₀ = 0 := tnafTop_nd3_zero hnd (tquot_of_tdig_eq 1 hd)
    have htopA := (tnaf_isolation (w := 1) le_rfl hdne hyne (g := g) (by omega)).2.2
    set B' : ℤ := B + (3 : ℤ) ^ pos * d₀
    have hsum_eq : B + (3 : ℤ) ^ pos * (d₀ + (3 : ℤ) ^ g * y) = B' + (3 : ℤ) ^ (pos + g) * y := by
      dsimp only [B']; rw [pow_add]; ring
    rw [hsum_eq] at hdvd hne
    have hposg_lt : pos + g < K := by omega
    have hB'_dvd : (3 : ℤ) ^ (pos + g) ∣ (2 * B' - U) := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(3 : ℤ) ^ (K - (pos + g)) * q - 2 * y, ?_⟩
      have hexp : (3 : ℤ) ^ (pos + g) * (3 : ℤ) ^ (K - (pos + g)) = (3 : ℤ) ^ K := by
        rw [← pow_add, show pos + g + (K - (pos + g)) = K by omega]
      calc 2 * B' - U = (2 * (B' + (3 : ℤ) ^ (pos + g) * y) - U) - (3 : ℤ) ^ (pos + g) * (2 * y) := by ring
        _ = (3 : ℤ) ^ K * q - (3 : ℤ) ^ (pos + g) * (2 * y) := by rw [hq]
        _ = (3 : ℤ) ^ (pos + g) * ((3 : ℤ) ^ (K - (pos + g)) * q - 2 * y) := by rw [← hexp]; ring
    have hB'_ne : 2 * B' ≠ U := by
      intro heq
      obtain ⟨q, hq⟩ := hdvd
      have hexp : (3 : ℤ) ^ (pos + g) * (3 : ℤ) ^ (K - (pos + g)) = (3 : ℤ) ^ K := by
        rw [← pow_add, show pos + g + (K - (pos + g)) = K by omega]
      have h1 : (3 : ℤ) ^ (pos + g) * (2 * y) = (3 : ℤ) ^ (pos + g) * ((3 : ℤ) ^ (K - (pos + g)) * q) := by
        calc (3 : ℤ) ^ (pos + g) * (2 * y) = 2 * (B' + (3 : ℤ) ^ (pos + g) * y) - U := by rw [← heq]; ring
          _ = (3 : ℤ) ^ K * q := hq
          _ = (3 : ℤ) ^ (pos + g) * ((3 : ℤ) ^ (K - (pos + g)) * q) := by rw [← hexp]; ring
      have h2 : 2 * y = (3 : ℤ) ^ (K - (pos + g)) * q := mul_left_cancel₀ (by positivity) h1
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ K - (pos + g) by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at h2; omega
    have hU_hi : 2 * U.natAbs ≤ 3 ^ (tnafTop 1 U + 1) - 1 := (tnaf_exact_magnitude_band le_rfl hUnd).2
    have hB'_props : B' % 3 ≠ 0 ∧ tnafTop 1 B' = pos := by
      rcases hB with ⟨rfl, rfl⟩ | ⟨hBnd, hBgap⟩
      · have hB'eq : B' = d₀ := by simp [B']
        rw [hB'eq, htop0]; exact ⟨hnd, rfl⟩
      · have hBne : B ≠ 0 := by intro h0; rw [h0] at hBnd; simp at hBnd
        have hSnd : B' % 3 ≠ 0 := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ pos by omega)
          dsimp only [B']; rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        have hStop := (tnaf_isolation (w := 1) le_rfl hBne hdne hBgap).2.2
        exact ⟨hSnd, by dsimp only [B']; rw [hStop, htop0, add_zero]⟩
    have hB'_hi : 2 * B'.natAbs ≤ 3 ^ (pos + 1) - 1 := by
      have := (tnaf_exact_magnitude_band (w := 1) le_rfl hB'_props.1).2; rwa [hB'_props.2] at this
    have hpowU : 3 ^ (tnafTop 1 U + 1) ≤ 3 ^ (pos + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3p : 3 * 3 ^ (pos + 1) = 3 ^ (pos + 2) := by
      conv_rhs => rw [show pos + 2 = (pos + 1) + 1 by omega, pow_succ']
    have hdiff_lt : (2 * B' - U).natAbs < 3 ^ (pos + 2) := by
      have htri := Int.natAbs_add_le (2 * B') (-U)
      rw [Int.natAbs_neg, Int.natAbs_mul] at htri
      have h1 : (2 * B' - U).natAbs ≤ 2 * B'.natAbs + U.natAbs := by simpa [sub_eq_add_neg] using htri
      omega
    have hg_le1 : g ≤ 1 := by
      obtain ⟨q, hq⟩ := hB'_dvd
      have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr (by intro h0; rw [h0, mul_zero] at hq; exact hB'_ne (sub_eq_zero.mp hq))
      have habs : (2 * B' - U).natAbs = 3 ^ (pos + g) * q.natAbs := by rw [hq, Int.natAbs_mul, Int.natAbs_pow]; rfl
      have h3g_lt : 3 ^ (pos + g) < 3 ^ (pos + 2) := by have := Nat.le_mul_of_pos_right (3 ^ (pos + g)) hq1; omega
      by_contra hgt; have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show pos + 2 ≤ pos + g by omega); omega
    have hih := ih B' (pos + g) K (by omega) (by omega) (Or.inr ⟨hB'_props.1, by rw [hB'_props.2]; omega⟩) hdvd hne
    simp; omega

/-- **UNIVERSAL ALL-`m` BALANCED TERNARY (`w = 1`) `2x` EXACT GAP-EXPANSION & `m + 1` NO-SPLITTING THEOREM (`∀ m ≥ 1, ∀ G`)**:
For EVERY `m ≥ 1` and EVERY Balanced Ternary integer `A` (`3 ∤ A`) of weight `≤ m` with all internal
gaps `≤ G`, EVERY gap `g` of `2 * A` satisfies **`g ≤ max m G`**!
In particular, `2 * A` NEVER splits an uncapped weight-`≤ m` Balanced Ternary chunk at ANY cap `C ≥ m + 1`! -/
theorem bt_mul2_universal_gap_expansion {m G : ℕ} (hm : 1 ≤ m)
    {d₀ : ℤ} {rest : List (ℕ × ℤ)} {A : ℤ}
    (hA : TExact 1 d₀ rest A) (hlen : rest.length + 1 ≤ m)
    (hG : ∀ p ∈ rest, p.1 ≤ G)
    {U V : ℤ} {g : ℕ} (hUnd : U % 3 ≠ 0) (hVnd : V % 3 ≠ 0)
    (h2A : 2 * A = U + (3 : ℤ) ^ (tnafTop 1 U + g) * V) :
    g ≤ max m G := by
  by_cases hg0 : g = 0
  · subst hg0; exact Nat.zero_le _
  set tU := tnafTop 1 U
  set K := tU + g
  obtain ⟨A_lo, r_lo, hAlo, hAlo_top, hrlo_len, hsplit⟩ := tExact1_split_pos hA K (by omega)
  have hAlo_nd := (tExact_props le_rfl hAlo).2.1
  have hdvd_K : (3 : ℤ) ^ K ∣ (2 * A_lo - U) := by
    rcases hsplit with rfl | ⟨p_r, A_hi, hpr_ge, _, _, hA_eq, _, _⟩
    · exact ⟨V, by linarith only [h2A]⟩
    · refine ⟨V - (3 : ℤ) ^ (p_r - K) * (2 * A_hi), ?_⟩
      have hexp : (3 : ℤ) ^ K * (3 : ℤ) ^ (p_r - K) = (3 : ℤ) ^ p_r := by rw [← pow_add, show K + (p_r - K) = p_r by omega]
      calc 2 * A_lo - U = (2 * A - U) - (3 : ℤ) ^ p_r * (2 * A_hi) := by rw [hA_eq]; ring
        _ = (3 : ℤ) ^ K * V - (3 : ℤ) ^ p_r * (2 * A_hi) := by linarith only [h2A]
        _ = (3 : ℤ) ^ K * (V - (3 : ℤ) ^ (p_r - K) * (2 * A_hi)) := by rw [← hexp]; ring
  by_cases heq_U : 2 * A_lo = U
  · rcases hsplit with rfl | ⟨p_r, A_hi, hpr_ge, hAhi_nd, _, hA_eq, ⟨q, hqmem, hqeq⟩, _⟩
    · have hV0 : V = 0 := (mul_eq_zero.mp (by linarith only [h2A, heq_U] : (3 : ℤ) ^ K * V = 0)).resolve_left (by positivity)
      rw [hV0] at hVnd; simp at hVnd
    · have hVeq : (3 : ℤ) ^ K * V = (3 : ℤ) ^ p_r * (2 * A_hi) := by
        have : 2 * A - U = (3 : ℤ) ^ p_r * (2 * A_hi) := by rw [hA_eq, ← heq_U]; ring
        linarith only [h2A, this]
      have hpr_eq : p_r = K := by
        by_contra hne
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show K + 1 ≤ p_r by omega)
        have h3 : V = (3 : ℤ) ^ (1 + e) * (2 * A_hi) := by
          apply mul_left_cancel₀ (show (3 : ℤ) ^ K ≠ 0 by positivity)
          rw [hVeq, he, show K + 1 + e = K + (1 + e) by omega, pow_add, mul_assoc]
        rw [show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at h3; omega
      have hqG : q.1 ≤ G := hG q hqmem
      have hloA := (tnaf_exact_magnitude_band (w := 1) le_rfl hAlo_nd).1
      have hhiU := (tnaf_exact_magnitude_band (w := 1) le_rfl hUnd).2
      have hUabs : U.natAbs = 2 * A_lo.natAbs := by rw [← heq_U, Int.natAbs_mul]; rfl
      rw [hUabs] at hhiU
      change 2 * (2 * A_lo.natAbs) ≤ 3 ^ (tU + 1) - 1 at hhiU
      have htop_le : tnafTop 1 A_lo ≤ tU := by
        by_contra hgt
        have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show tU + 1 ≤ tnafTop 1 A_lo by omega)
        omega
      omega
  · have hg_le_m : g ≤ m := by
      by_cases htU0 : tU = 0
      · have hK_le := bt_three_adic_telescope hUnd hAlo 0 0 K (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
          (by simpa using hdvd_K) (by simpa using heq_U)
        omega
      · rcases tExact1_split_at_tU hAlo tU (by omega) with hlt_tU | ⟨B, A_ab, d_ab, r_ab, q₀, hBnd, hBtop, hBgap, hq0ge, hAab, hAlo_eq, hq0top, hrab_len⟩
        · have hB_hi := (tnaf_exact_magnitude_band (w := 1) le_rfl hAlo_nd).2
          have hU_hi := (tnaf_exact_magnitude_band (w := 1) le_rfl hUnd).2
          change 2 * U.natAbs ≤ 3 ^ (tU + 1) - 1 at hU_hi
          have hpowB : 3 ^ (tnafTop 1 A_lo + 1) ≤ 3 ^ tU := Nat.pow_le_pow_right (by decide) (by omega)
          have h3t : 3 * 3 ^ tU = 3 ^ (tU + 1) := by rw [pow_succ']
          have hdiff_lt : (2 * A_lo - U).natAbs < 3 ^ (tU + 1) := by
            have htri := Int.natAbs_add_le (2 * A_lo) (-U)
            rw [Int.natAbs_neg, Int.natAbs_mul] at htri
            have : (2 * A_lo - U).natAbs ≤ 2 * A_lo.natAbs + U.natAbs := by simpa [sub_eq_add_neg] using htri
            omega
          obtain ⟨q, hq⟩ := hdvd_K
          have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr (by intro h0; rw [h0, mul_zero] at hq; exact heq_U (sub_eq_zero.mp hq))
          have habs : (2 * A_lo - U).natAbs = 3 ^ K * q.natAbs := by rw [hq, Int.natAbs_mul, Int.natAbs_pow]; rfl
          have h3K_lt : 3 ^ K < 3 ^ (tU + 1) := by have := Nat.le_mul_of_pos_right (3 ^ K) hq1; omega
          by_contra hgt; have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show tU + 1 ≤ K by omega); omega
        · have hAab_nd := (tExact_props le_rfl hAab).2.1
          have hq0_lt : q₀ < K := by omega
          have hB_dvd : (3 : ℤ) ^ q₀ ∣ (2 * B - U) := by
            obtain ⟨q, hq⟩ := hdvd_K
            refine ⟨(3 : ℤ) ^ (K - q₀) * q - 2 * A_ab, ?_⟩
            have hexp : (3 : ℤ) ^ q₀ * (3 : ℤ) ^ (K - q₀) = (3 : ℤ) ^ K := by rw [← pow_add, show q₀ + (K - q₀) = K by omega]
            calc 2 * B - U = (2 * A_lo - U) - (3 : ℤ) ^ q₀ * (2 * A_ab) := by rw [hAlo_eq]; ring
              _ = (3 : ℤ) ^ K * q - (3 : ℤ) ^ q₀ * (2 * A_ab) := by rw [hq]
              _ = (3 : ℤ) ^ q₀ * ((3 : ℤ) ^ (K - q₀) * q - 2 * A_ab) := by rw [← hexp]; ring
          have hB_ne : 2 * B ≠ U := by
            intro heq
            obtain ⟨q, hq⟩ := hdvd_K
            have hexp : (3 : ℤ) ^ q₀ * (3 : ℤ) ^ (K - q₀) = (3 : ℤ) ^ K := by rw [← pow_add, show q₀ + (K - q₀) = K by omega]
            have h1 : (3 : ℤ) ^ q₀ * (2 * A_ab) = (3 : ℤ) ^ q₀ * ((3 : ℤ) ^ (K - q₀) * q) := by
              calc (3 : ℤ) ^ q₀ * (2 * A_ab) = 2 * A_lo - U := by rw [hAlo_eq, ← heq]; ring
                _ = (3 : ℤ) ^ K * q := hq
                _ = (3 : ℤ) ^ q₀ * ((3 : ℤ) ^ (K - q₀) * q) := by rw [← hexp]; ring
            have h2 : 2 * A_ab = (3 : ℤ) ^ (K - q₀) * q := mul_left_cancel₀ (by positivity) h1
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ K - q₀ by omega)
            rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at h2; omega
          have hB_hi := (tnaf_exact_magnitude_band (w := 1) le_rfl hBnd).2
          have hU_hi := (tnaf_exact_magnitude_band (w := 1) le_rfl hUnd).2
          change 2 * U.natAbs ≤ 3 ^ (tU + 1) - 1 at hU_hi
          have hpowB : 3 ^ (tnafTop 1 B + 1) ≤ 3 ^ tU := Nat.pow_le_pow_right (by decide) (by omega)
          have h3t : 3 * 3 ^ tU = 3 ^ (tU + 1) := by rw [pow_succ']
          have hdiff_lt : (2 * B - U).natAbs < 3 ^ (tU + 1) := by
            have htri := Int.natAbs_add_le (2 * B) (-U)
            rw [Int.natAbs_neg, Int.natAbs_mul] at htri
            have : (2 * B - U).natAbs ≤ 2 * B.natAbs + U.natAbs := by simpa [sub_eq_add_neg] using htri
            omega
          have hq0_le : q₀ ≤ tU := by
            obtain ⟨q, hq⟩ := hB_dvd
            have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr (by intro h0; rw [h0, mul_zero] at hq; exact hB_ne (sub_eq_zero.mp hq))
            have habs : (2 * B - U).natAbs = 3 ^ q₀ * q.natAbs := by rw [hq, Int.natAbs_mul, Int.natAbs_pow]; rfl
            have h3q_lt : 3 ^ q₀ < 3 ^ (tU + 1) := by have := Nat.le_mul_of_pos_right (3 ^ q₀) hq1; omega
            by_contra hgt; have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show tU + 1 ≤ q₀ by omega); omega
          have hK_le := bt_three_adic_telescope hUnd hAab B q₀ K hq0ge (by omega) (Or.inr ⟨hBnd, hBgap⟩)
            (by rwa [← hAlo_eq]) (by rwa [← hAlo_eq])
          omega
    omega

/-- **EXACT SHARPNESS OF BALANCED TERNARY `m + 1` `2x`-NO-SPLITTING (`∀ m ≥ 1`)**:
`A_m = (3^m - 1) / 2` satisfies `tnafWeight 1 A_m = m` AND `2 * A_m = -1 + 3^m` (gap `= m`!)! -/
theorem bt_mul2_sharp_m {m : ℕ} (hm : 1 ≤ m) :
    let A : ℕ := (3 ^ m - 1) / 2
    2 * A = 3 ^ m - 1 ∧
    tnafWeight 1 (A : ℤ) = m ∧
    ((2 * A : ℕ) : ℤ) = (-1 : ℤ) + (3 : ℤ) ^ m * 1 ∧
    tnafTop 1 ((2 * A : ℕ) : ℤ) = m := by
  have hbuild : ∀ k, 1 ≤ k → 2 * ((3 ^ k - 1) / 2) = 3 ^ k - 1 ∧ tnafWeight 1 ((((3 ^ k - 1) / 2 : ℕ) : ℤ)) = k := by
    intro k; induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      have hodd3 : 3 ^ (k + 1) % 2 = 1 := by rw [Nat.pow_mod]; simp
      have hge3 : 3 ≤ 3 ^ (k + 1) := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2k : 2 * ((3 ^ (k + 1) - 1) / 2) = 3 ^ (k + 1) - 1 := by omega
      cases k with
      | zero => exact ⟨by decide, by decide⟩
      | succ k' =>
        obtain ⟨h2p, hwtp⟩ := ih (by omega)
        have hstep : (3 ^ (k' + 2) - 1) / 2 = 1 + 3 * ((3 ^ (k' + 1) - 1) / 2) := by
          have : 3 ^ (k' + 2) = 3 * 3 ^ (k' + 1) := by rw [pow_succ']
          have : 1 ≤ 3 ^ (k' + 1) := Nat.one_le_pow _ 3 (by decide)
          omega
        have hstep_z : ((((3 ^ (k' + 2) - 1) / 2 : ℕ) : ℤ)) = 1 + ((3 ^ 1 : ℕ) : ℤ) * ((((3 ^ (k' + 1) - 1) / 2 : ℕ) : ℤ)) := by
          rw [hstep]; push_cast; ring
        have hnd : ((((3 ^ (k' + 2) - 1) / 2 : ℕ) : ℤ)) % 3 ≠ 0 := by rw [hstep_z]; norm_num
        have hq : tquot 1 ((((3 ^ (k' + 2) - 1) / 2 : ℕ) : ℤ)) = ((((3 ^ (k' + 1) - 1) / 2 : ℕ) : ℤ)) := by
          rw [hstep_z, tquot_add_mul, tquot_of_tdig_eq 1 (by decide : tdig 1 1 = 1), zero_add]
        refine ⟨h2k, ?_⟩
        rw [tnafWeight_nd3 le_rfl hnd, hq, hwtp]; omega
  obtain ⟨h2m, hwtm⟩ := hbuild m hm
  have h1le : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  have hcast : ((2 * ((3 ^ m - 1) / 2) : ℕ) : ℤ) = (-1 : ℤ) + (3 : ℤ) ^ m * 1 := by
    rw [h2m]; zify [h1le]; ring
  have htop : tnafTop 1 ((-1 : ℤ) + (3 : ℤ) ^ m * 1) = m := by
    have hm1_top : tnafTop 1 (-1 : ℤ) = 0 := tnafTop_nd3_zero (by decide) (by decide)
    have h1_top : tnafTop 1 (1 : ℤ) = 0 := tnafTop_nd3_zero (by decide) (by decide)
    have hiso := (tnaf_isolation (w := 1) le_rfl (by decide : (-1 : ℤ) ≠ 0) (by decide : (1 : ℤ) ≠ 0) (g := m) (by omega)).2.2
    rw [h1_top, add_zero] at hiso; exact hiso
  dsimp only
  exact ⟨h2m, hwtm, hcast, by rw [hcast]; exact htop⟩

end TernaryTNAFDuality

/-! ## §3. Mandatory Double Falsification (`3x - 1` Integral Cycles & `ℤ_{(2)}` Rational `3x + 1` Cycles) -/

section DoubleFalsification

def syracuseMinusStep (x : ℕ) : ℕ := stripTwos (3 * x - 1)

def syracuseMinusIter : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => syracuseMinusIter k (syracuseMinusStep x)

/-- **Falsification 1 (`3x - 1` Integral Cycles `{5, 7}` & `{17..91}`)**:
ALL `9` nontrivial odd `3x - 1` cycle nodes stay permanently inside `wNAF_3 ≤ 3`, `wNAF_4 ≤ 2`, AND
Balanced Ternary `BT ≤ 5`! -/
theorem falsification_three_x_minus_one_low_wnaf3_and_bt :
    syracuseMinusIter 2 5 = 5 ∧ syracuseMinusIter 7 17 = 17 ∧
    (∀ x ∈ [5, 7, 17, 25, 37, 55, 41, 61, 91],
      wnafWeight 3 (x : ℤ) ≤ 3 ∧ wnafWeight 4 (x : ℤ) ≤ 2 ∧ tnafWeight 1 (x : ℤ) ≤ 5) := by
  refine ⟨by decide, by decide, ?_⟩
  decide

/-- **Falsification 2 (Primitive Positive `ℤ_{(2)}` Rational `3x + 1` Cycles)**:
The `3x + 1` map possesses primitive positive odd-denominator `ℤ_{(2)}` rational cycles
(`5/7 → 11/7 → 5/7`, `1/5 → 1/5`, `19/23 → 5/23 → 19/23`)! -/
theorem falsification_rational_z2_positive_cycles :
    (3 * (5 : ℤ) + 7 = 2 ^ 1 * 11 ∧ 3 * (11 : ℤ) + 7 = 2 ^ 3 * 5 ∧ Nat.gcd 5 7 = 1) ∧
    (3 * (1 : ℤ) + 5 = 2 ^ 3 * 1 ∧ Nat.gcd 1 5 = 1) ∧
    (3 * (19 : ℤ) + 23 = 2 ^ 4 * 5 ∧ 3 * (5 : ℤ) + 23 = 2 ^ 1 * 19 ∧ Nat.gcd 19 23 = 1) := by
  decide

end DoubleFalsification

end UniversalGapExpansionAndTernaryDuality
end
