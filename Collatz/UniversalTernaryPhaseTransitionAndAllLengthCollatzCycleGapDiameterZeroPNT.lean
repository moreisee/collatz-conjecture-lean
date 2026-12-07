module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.ModEq

/-!
# Phase 25 Pillar 2 Wave 27: Complete Universal Ternary `tNAF_w` `2x` Gap-Expansion & Exact `w = 2 → 3` Phase-Transition Dichotomy + Unconditional All-Length (`∀ k ≥ 1`) Collatz Cycle Gap-Diameter & Zero-Baker Sparse-Cycle Exclusion + Universal `2,051` `C^* = 12` Cap-Collapse Dissection

This 100% pure-theory, BST-free standalone module establishes TWO publication-grade universal
carry-dynamics theorems across ALL widths `w`, ALL weights `m, W`, and ALL cycle lengths `k ≥ 1`
(ZERO valley sieves, ZERO `2^{71}`, ZERO Baker/Rhin/PNT, ZERO odd-integer census):

1. **Complete Universal Ternary `tNAF_w` `2x` Gap-Expansion & Exact `w = 2 → 3` Phase-Transition
   Dichotomy (`§1`, `∀ w ≥ 1, ∀ m ≥ 1, ∀ G, ∀ W`, Exact Ternary Dual of Wave 26!)**:
   - **8-Line Infinite-Descent Theorem (`tnaf2_mul2_top_ge`)**: For EVERY integer `A` with `3 ∤ A`,
     `tnafTop 2 A ≤ tnafTop 2 (2 * A)`! Even though the raw magnitude band allows `-1`, any drop
     forces top digit `|d| = 4` (even), which halves to `A = V + 3^{t-1} * (±2)` with `|V| < |A|`,
     triggering strong-induction descent!
   - **Unified `3`-Adic Telescoping Bound (`tnaf_mul2_universal_gap_expansion`, `∀ w ≥ 1, ∀ m ≥ 1, ∀ G`)**:
     $$\mathrm{maxGap}_{t\mathrm{NAF}_w}(2 \cdot A) \;\le\; \begin{cases}
       \max(m,\; G) & \text{if } w = 1, \\
       \max(2 m,\; G) & \text{if } w = 2, \\
       \max(m \cdot w,\; G + (w - 1)) & \text{if } w \ge 3.
     \end{cases}$$
   - **All-`(w, m)` Exact Sharpness (`tnaf_mul2_all_wm_sharpness`, `∀ w ≥ 1, ∀ m ≥ 1`)**:
     `A_{w, m} = (3^{m w} - 1) / 2` satisfies `tnafWeight w A_{w, m} = m` and
     `2 * A_{w, m} = -1 + 3^{m w}` (gap `= m * w` EXACTLY for EVERY `(w, m)`!).
   - **`tNAF_2` All-`m` `2m + 1` No-Splitting & All-`W` `100%`-Capped Backward `v = 1` Strict Doubling**:
     For EVERY `W ≥ 2` and `C ≥ max 4 (2W - 1)`, backward `v = 1` Syracuse steps `3y + 1 = 2x`
     preserve strict `tNAF_2` isolation with non-splitting top chunk literally doubling `B' = 2 B > B`!
   - **Exact `w ≥ 3` Phase-Transition Breakdown (`tnaf_ge3_phase_transition_breakdown`, `∀ w ≥ 3, ∀ C ≥ w + 2, ∀ G ≥ 2w`)**:
     * Weight-`3` failure: `Y₃ = -H + 3^{w+1} + 3^{w+C}` (`H = (3^w - 1)/2`) has gaps `[w+1, C-1]`
       (all `< C`) yet `2 * Y₃ = 1 + 5·3^w + 2·3^{w+C}` acquires exact gap `= C`!
     * Weight-`4` full stretch: `Y₄ = A_lo + 3^{2w + G}` has max gap `= G` yet `2 * Y₄` achieves
       the EXACT full gap stretch `G + (w - 1)` for EVERY `w ≥ 3` and EVERY `G ≥ 2w`!

2. **Universal Multi-Step Finite-Gap Isolation & Unconditional All-Length (`∀ k ≥ 1`) Collatz Cycle
   Gap-Diameter & Zero-Baker Sparse-Cycle Exclusion Theorem (`§2`, `∀ w ≥ 2, ∀ k ≥ 1`)**:
   - **Multi-Step Finite-Gap Survival (`wnaf_k_step_finite_gap_isolation`)**: Whenever an odd integer
     `x_0 = A_0 + 2^{t_0 + g_0} * B_0` has `g_0 ≥ syrShrink w * k + w` (`syrShrink 2 = 2`,
     `syrShrink w = w + 1` for `w ≥ 3`), every step `j ≤ k` of its Syracuse orbit preserves exact
     strict `w`-NAF isolation `x_j = A_j + 2^{t_0 + g_0 - V_j} * (3^j * B_0)` with independent
     lower-chunk evolution `A_j` and exact geometric `3^j` top-chunk growth!
   - **Unconditional All-Length Cycle Gap-Diameter Bound (`collatz_cycle_universal_gap_diameter_bound`)**:
     In EVERY `k`-step odd-integer Syracuse cycle (`k ≥ 1`, positive OR negative, ARBITRARY magnitude,
     ARBITRARY weight!), EVERY `w`-NAF gap `g` of EVERY cycle node satisfies `g < syrShrink w * k + w`
     — in particular, **EVERY Canonical NAF (`w = 2`) gap satisfies `g ≤ 2 * k + 1`!!**
   - **Zero-Baker Effective Sparse-Cycle Exclusion (`collatz_cycle_all_nodes_gap_and_magnitude_bound`)**:
     EVERY node `x_j` on ANY `k`-step Syracuse cycle satisfies
     `wnafTop 2 x_j ≤ (wnafWeight 2 x_j - 1) * (2 * k + 1)` AND
     `x_j.natAbs < 2 ^ ((wnafWeight 2 x_j - 1) * (2 * k + 1) + 1)`!

3. **Exact Algebraic Dissection of the Universal `2,051 = 3 + 2^{11}` `C^* = 12` Cap-Collapse
   Obstruction (`§3`)**:
   - Exact `3 + 26 = 29`-step universal obstruction loop (`2051 --(+2 lift)--> 8195 → 12293 → 2305 → 1729 →^{26} 2051`)
     with all nodes simultaneously in `wNAF_2 ≤ 6`, `wNAF_3 ≤ 4`, `wNAF_4 ≤ 3`, `wNAF_5 ≤ 3` and
     identical capped encodings `wnafEncode w C 2051 = wnafEncode w C 8195` (`C ≤ 11` for `w ∈ {3,4,5}`,
     `C ≤ 9` for `w = 2`), contrasted with the `10`-step uncapped plunge `2051 → ... → 1` at `C ≥ 12`!

4. **Mandatory Double Falsification (`§4`)**:
   - Integral `3x - 1` cycles `{5, 7}` (`k = 2`) & `{17..91}` (`k = 7`) — all `9` nodes satisfy
     `tNAF_2 ≤ 3` and obey the `2k + 1` Canonical NAF gap bound (`maxGap = 3 ≤ 5`, `4 ≤ 15`) —
     AND primitive positive `ℤ_{(2)}` rational `3x + 1` cycles (`5/7`, `1/5`, `19/23`), showing why
     integrality is essential (`2^{V_k} - 3^k` divides the odd denominator `D`).
-/

@[expose] public section

namespace UniversalTernaryPhaseTransitionAndCycleGapDiameter

/-! ## §0. Self-Contained Ternary `tNAF_w` (`∀ w ≥ 1`) & Binary `w`-NAF (`∀ w ≥ 2`) Primitives -/

section TernaryBase

def threeValAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n % 3 = 0 then 1 + threeValAux fuel (n / 3) else 0

def threeVal (n : ℕ) : ℕ := threeValAux n n

def stripThreesAux : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 3 = 0 then stripThreesAux fuel (n / 3) else n

def stripThrees (n : ℕ) : ℕ := stripThreesAux n n

private theorem threeValAux_mul_stripThreesAux :
    ∀ (f n : ℕ), 0 < n → n ≤ f →
      3 ^ threeValAux f n * stripThreesAux f n = n ∧ stripThreesAux f n % 3 ≠ 0 := by
  intro f; induction f with
  | zero => intro n hn hle; omega
  | succ f ih =>
    intro n hn hle
    simp only [threeValAux, stripThreesAux]
    by_cases h3 : n % 3 = 0
    · simp only [h3, ↓reduceIte]
      obtain ⟨hpm, hnd⟩ := ih (n / 3) (by omega) (by omega)
      refine ⟨?_, hnd⟩
      rw [pow_add, pow_one, mul_assoc, hpm]; omega
    · simp only [h3, ↓reduceIte]
      exact ⟨by simp, h3⟩

theorem threeVal_mul_stripThrees {n : ℕ} (hn : 0 < n) :
    3 ^ threeVal n * stripThrees n = n ∧ stripThrees n % 3 ≠ 0 :=
  threeValAux_mul_stripThreesAux n n hn le_rfl

def tdig (w : ℕ) (x : ℤ) : ℤ :=
  let m : ℤ := ((3 ^ w : ℕ) : ℤ)
  let r := x % m
  if 2 * r < m then r else r - m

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

theorem tdig_nd3_props {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hnd : x % 3 ≠ 0) :
    tdig w x ≠ 0 ∧ tdig w x % 3 ≠ 0 ∧
    -((3 ^ w : ℕ) : ℤ) < 2 * tdig w x ∧ 2 * tdig w x < ((3 ^ w : ℕ) : ℤ) ∧
    2 * (tdig w x).natAbs ≤ 3 ^ w - 1 := by
  have hpos : (0 : ℤ) < ((3 ^ w : ℕ) : ℤ) := by positivity
  have hr0 : 0 ≤ x % ((3 ^ w : ℕ) : ℤ) := Int.emod_nonneg x (ne_of_gt hpos)
  have hr1 : x % ((3 ^ w : ℕ) : ℤ) < ((3 ^ w : ℕ) : ℤ) := Int.emod_lt_of_pos x hpos
  have hdvd3 : (3 : ℤ) ∣ ((3 ^ w : ℕ) : ℤ) := by
    have h1 : 3 ∣ 3 ^ w := by
      have : w = (w - 1) + 1 := by omega
      rw [this, pow_succ']; exact dvd_mul_right 3 _
    exact_mod_cast h1
  have hrmod3 : (x % ((3 ^ w : ℕ) : ℤ)) % 3 ≠ 0 := by
    obtain ⟨q, hq⟩ := hdvd3
    have hdiv : 3 * (q * (x / ((3 ^ w : ℕ) : ℤ))) + x % ((3 ^ w : ℕ) : ℤ) = x := by
      calc 3 * (q * (x / ((3 ^ w : ℕ) : ℤ))) + x % ((3 ^ w : ℕ) : ℤ)
          = ((3 ^ w : ℕ) : ℤ) * (x / ((3 ^ w : ℕ) : ℤ)) + x % ((3 ^ w : ℕ) : ℤ) := by rw [hq]; ring
        _ = x := Int.mul_ediv_add_emod x _
    omega
  have hodd3 : 3 ^ w % 2 = 1 := by rw [Nat.pow_mod]; simp
  have h1le : 1 ≤ 3 ^ w := Nat.one_le_pow w 3 (by decide)
  unfold tdig; dsimp only
  split_ifs with hlt
  · refine ⟨by omega, hrmod3, by omega, hlt, by omega⟩
  · have h3mod : ((3 ^ w : ℕ) : ℤ) % 3 = 0 := Int.emod_eq_zero_of_dvd hdvd3
    have hne : 2 * (x % ((3 ^ w : ℕ) : ℤ)) ≠ ((3 ^ w : ℕ) : ℤ) := by omega
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩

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
  obtain ⟨_, _, _, _, hdabs⟩ := tdig_nd3_props hw hnd
  have hdecomp := tdig_add_mul_tquot w x
  have hxne : x ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hxne
  have h3w : 3 ≤ 3 ^ w := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
  have hmul : 3 ^ w * (tquot w x).natAbs ≤ x.natAbs + (tdig w x).natAbs := by
    have h1 : (((3 ^ w : ℕ) : ℤ) * tquot w x).natAbs = 3 ^ w * (tquot w x).natAbs := by
      rw [Int.natAbs_mul]; rfl
    rw [← h1, show ((3 ^ w : ℕ) : ℤ) * tquot w x = x - tdig w x by linarith]
    omega
  by_cases hlt : 2 * x.natAbs < 3 ^ w
  · have hd : tdig w x = x := tdig_eq_self_of_bounds (by omega) (by omega)
    rw [tquot_of_tdig_eq w hd]; simp; omega
  · have : 3 ^ w * (tquot w x).natAbs < 3 ^ w * x.natAbs := by
      have : 2 * x.natAbs < 3 ^ w * x.natAbs := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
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
    tnafWeight w (x / 3) = tnafWeight w x := by
  by_cases hx : x = 0
  · subst hx; simp [tnafWeight]
  · unfold tnafWeight
    have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hx1
    rw [show x.natAbs = f + 1 by omega]
    simp only [tnafWeightAux, hx, h3, ↓reduceIte]
    exact tnafWeightAux_eq hw le_rfl (by omega)

theorem tnafWeight_nd3 {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hnd : x % 3 ≠ 0) :
    tnafWeight w x = 1 + tnafWeight w (tquot w x) := by
  have hxne : x ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hxne
  have hq := tquot_natAbs_lt hw hnd
  unfold tnafWeight
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hx1
  rw [show x.natAbs = f + 1 by omega]
  simp only [tnafWeightAux, hxne, hnd, ↓reduceIte]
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
          by_cases hq0 : tquot w x = 0
          · simp only [hq0, ↓reduceIte]
          · simp only [hq0, ↓reduceIte]
            have hq := tquot_natAbs_lt hw h3
            exact congrArg (w + ·) (ih (by omega) (by omega))

theorem tnafTop_zero (w : ℕ) : tnafTop w 0 = 0 := rfl

theorem tnafTop_div3 {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hne : x ≠ 0) (h3 : x % 3 = 0) :
    tnafTop w x = 1 + tnafTop w (x / 3) := by
  unfold tnafTop
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hne
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hx1
  rw [show x.natAbs = f + 1 by omega]
  simp only [tnafTopAux, hne, h3, ↓reduceIte]
  exact congrArg (1 + ·) (tnafTopAux_eq hw (by omega) le_rfl)

theorem tnafTop_nd3_zero {w : ℕ} {x : ℤ} (hnd : x % 3 ≠ 0) (hq0 : tquot w x = 0) :
    tnafTop w x = 0 := by
  have hxne : x ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
  unfold tnafTop
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hxne
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hx1
  rw [show x.natAbs = f + 1 by omega]
  simp [tnafTopAux, hxne, hnd, hq0]

theorem tnafTop_nd3_pos {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hnd : x % 3 ≠ 0) (hqne : tquot w x ≠ 0) :
    tnafTop w x = w + tnafTop w (tquot w x) := by
  have hxne : x ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
  have hq := tquot_natAbs_lt hw hnd
  unfold tnafTop
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hxne
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hx1
  rw [show x.natAbs = f + 1 by omega]
  simp only [tnafTopAux, hxne, hnd, hqne, ↓reduceIte]
  exact congrArg (w + ·) (tnafTopAux_eq hw (by omega) le_rfl)

theorem tnaf_mul_three_pow {w : ℕ} (hw : 1 ≤ w) :
    ∀ (k : ℕ) {B : ℤ}, B ≠ 0 →
      tnafWeight w ((3 : ℤ) ^ k * B) = tnafWeight w B ∧
      tnafTop w ((3 : ℤ) ^ k * B) = k + tnafTop w B := by
  intro k; induction k with
  | zero => intro B _; simp
  | succ k ih =>
    intro B hB
    have hmul_ne : (3 : ℤ) ^ (k + 1) * B ≠ 0 := mul_ne_zero (by positivity) hB
    have h3 : ((3 : ℤ) ^ (k + 1) * B) % 3 = 0 := by rw [pow_succ', mul_assoc]; omega
    have hdiv : ((3 : ℤ) ^ (k + 1) * B) / 3 = (3 : ℤ) ^ k * B := by
      rw [pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
    obtain ⟨hwt, htop⟩ := ih hB
    refine ⟨?_, ?_⟩
    · rw [← tnafWeight_div3 hw h3, hdiv, hwt]
    · rw [tnafTop_div3 hw hmul_ne h3, hdiv, htop]; omega

theorem tnaf_isolation {w : ℕ} (hw : 1 ≤ w) :
    ∀ {A B : ℤ} {g : ℕ}, A ≠ 0 → B ≠ 0 → tnafTop w A + w ≤ g →
      A + (3 : ℤ) ^ g * B ≠ 0 ∧
      tnafWeight w (A + (3 : ℤ) ^ g * B) = tnafWeight w A + tnafWeight w B ∧
      tnafTop w (A + (3 : ℤ) ^ g * B) = g + tnafTop w B := by
  have hall : ∀ (n : ℕ) (A B : ℤ) (g : ℕ), A.natAbs ≤ n →
      A ≠ 0 → B ≠ 0 → tnafTop w A + w ≤ g →
      A + (3 : ℤ) ^ g * B ≠ 0 ∧
      tnafWeight w (A + (3 : ℤ) ^ g * B) = tnafWeight w A + tnafWeight w B ∧
      tnafTop w (A + (3 : ℤ) ^ g * B) = g + tnafTop w B := by
    intro n; induction n with
    | zero => intro A _ _ hle hA; omega
    | succ n ih =>
      intro A B g hle hAne hBne hgap
      by_cases h3 : A % 3 = 0
      · have hAtop := tnafTop_div3 hw hAne h3
        have hg1 : 1 ≤ g := by omega
        obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le hg1
        have hsum3 : (A + (3 : ℤ) ^ (1 + g') * B) % 3 = 0 := by
          rw [show 1 + g' = g' + 1 by omega, pow_succ', mul_assoc]; omega
        have hdiv : (A + (3 : ℤ) ^ (1 + g') * B) / 3 = A / 3 + (3 : ℤ) ^ g' * B := by
          have hA3 : 3 * (A / 3) = A := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h3)
          have h1 : A + (3 : ℤ) ^ (1 + g') * B = 3 * (A / 3 + (3 : ℤ) ^ g' * B) := by
            rw [show 1 + g' = g' + 1 by omega, pow_succ']; linarith
          rw [h1, Int.mul_ediv_cancel_left _ (by decide)]
        have hAd_ne : A / 3 ≠ 0 := by omega
        obtain ⟨hne', hwt', htop'⟩ := ih (A / 3) B g' (by omega) hAd_ne hBne (by omega)
        have hne : A + (3 : ℤ) ^ (1 + g') * B ≠ 0 := by intro h0; rw [h0] at hdiv; simp at hdiv; exact hne' hdiv.symm
        refine ⟨hne, ?_, ?_⟩
        · rw [← tnafWeight_div3 hw hsum3, hdiv, hwt', tnafWeight_div3 hw h3]
        · rw [tnafTop_div3 hw hne hsum3, hdiv, htop']; omega
      · have hpow : (3 : ℤ) ^ g = ((3 ^ w : ℕ) : ℤ) * (3 : ℤ) ^ (g - w) := by
          have : ((3 ^ w : ℕ) : ℤ) = (3 : ℤ) ^ w := by push_cast; rfl
          rw [this, ← pow_add, show w + (g - w) = g by omega]
        have hsum_nd : (A + (3 : ℤ) ^ g * B) % 3 ≠ 0 := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        have hne : A + (3 : ℤ) ^ g * B ≠ 0 := by intro h0; rw [h0] at hsum_nd; simp at hsum_nd
        have hq : tquot w (A + (3 : ℤ) ^ g * B) = tquot w A + (3 : ℤ) ^ (g - w) * B := by
          rw [hpow, mul_assoc, tquot_add_mul]
        by_cases hqA : tquot w A = 0
        · have hqeq : tquot w (A + (3 : ℤ) ^ g * B) = (3 : ℤ) ^ (g - w) * B := by rw [hq, hqA, zero_add]
          have hqne : tquot w (A + (3 : ℤ) ^ g * B) ≠ 0 := by rw [hqeq]; exact mul_ne_zero (by positivity) hBne
          obtain ⟨hwtB, htopB⟩ := tnaf_mul_three_pow hw (g - w) hBne
          refine ⟨hne, ?_, ?_⟩
          · rw [tnafWeight_nd3 hw hsum_nd, hqeq, hwtB, tnafWeight_nd3 hw h3, hqA, tnafWeight_zero]
          · rw [tnafTop_nd3_pos hw hsum_nd hqne, hqeq, htopB]; omega
        · have hqlt := tquot_natAbs_lt hw h3
          have hAtop := tnafTop_nd3_pos hw h3 hqA
          obtain ⟨hqne', hwt', htop'⟩ := ih (tquot w A) B (g - w) (by omega) hqA hBne (by omega)
          have hqne : tquot w (A + (3 : ℤ) ^ g * B) ≠ 0 := by rwa [hq]
          refine ⟨hne, ?_, ?_⟩
          · rw [tnafWeight_nd3 hw hsum_nd, hq, hwt', tnafWeight_nd3 hw h3]; omega
          · rw [tnafTop_nd3_pos hw hsum_nd hqne, hq, htop']; omega
  intro A B g hA hB hgap
  exact hall A.natAbs A B g le_rfl hA hB hgap

/-- Exact uncapped `tNAF_w` representation (`∀ w ≥ 1`): every gap `g ≥ w` is unclipped. -/
inductive TExact (w : ℕ) : ℤ → List (ℕ × ℤ) → ℤ → Prop where
  | single (d₀ : ℤ) (hd : tdig w d₀ = d₀) (hnd : d₀ % 3 ≠ 0) :
      TExact w d₀ [] d₀
  | step (d₀ d₁ : ℤ) (g : ℕ) (rest : List (ℕ × ℤ)) (y : ℤ)
      (hd : tdig w d₀ = d₀) (hnd : d₀ % 3 ≠ 0) (hgr : w ≤ g)
      (hy : TExact w d₁ rest y) :
      TExact w d₀ ((g, d₁) :: rest) (d₀ + (3 : ℤ) ^ g * y)

theorem tExact_props {w : ℕ} (hw : 1 ≤ w) :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}, TExact w d₀ rest x →
      x ≠ 0 ∧ x % 3 ≠ 0 ∧ tdig w x = d₀ ∧ tnafWeight w x = rest.length + 1 ∧
      (∀ p ∈ rest, w ≤ p.1) ∧
      (∀ p ∈ rest, tdig w p.2 = p.2 ∧ p.2 % 3 ≠ 0) ∧
      tnafTop w x = (rest.map Prod.fst).sum := by
  intro d₀ rest x h
  induction h with
  | single d₀ hd hnd =>
    have hne : d₀ ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
    have hq0 : tquot w d₀ = 0 := tquot_of_tdig_eq w hd
    refine ⟨hne, hnd, hd, ?_, by simp, by simp, ?_⟩
    · rw [tnafWeight_nd3 hw hnd, hq0, tnafWeight_zero]; simp
    · exact tnafTop_nd3_zero hnd hq0
  | step d₀ d₁ g rest y hd hnd hgr hy ih =>
    obtain ⟨hyne, hynd, hydig, hywt, hyge, hyds, hytop⟩ := ih
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
    have hdtop : tnafTop w d₀ = 0 := tnafTop_nd3_zero hnd (tquot_of_tdig_eq w hd)
    have hiso := tnaf_isolation hw hdne hyne (g := g) (by omega)
    have hpow : (3 : ℤ) ^ g = ((3 ^ w : ℕ) : ℤ) * (3 : ℤ) ^ (g - w) := by
      have : ((3 ^ w : ℕ) : ℤ) = (3 : ℤ) ^ w := by push_cast; rfl
      rw [this, ← pow_add, show w + (g - w) = g by omega]
    have hxnd : (d₀ + (3 : ℤ) ^ g * y) % 3 ≠ 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
    have hxdig : tdig w (d₀ + (3 : ℤ) ^ g * y) = d₀ := by rw [hpow, mul_assoc, tdig_add_mul, hd]
    have hdwt : tnafWeight w d₀ = 1 := by rw [tnafWeight_nd3 hw hnd, tquot_of_tdig_eq w hd, tnafWeight_zero]
    refine ⟨hiso.1, hxnd, hxdig, ?_, ?_, ?_, ?_⟩
    · rw [hiso.2.1, hdwt, hywt]; simp; omega
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hmem; exact hgr; exact hyge p hmem
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hmem
      · obtain ⟨_, h2, h3, h4, _⟩ := tdig_nd3_props hw hynd
        rw [hydig] at h2 h3 h4
        exact ⟨tdig_eq_self_of_bounds h3 h4, h2⟩
      · exact hyds p hmem
    · rw [hiso.2.2, hytop]; simp

theorem tExact_tnafEncode_exists {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hnd : x % 3 ≠ 0) :
    ∃ d₀ rest, TExact w d₀ rest x := by
  have hall : ∀ (n : ℕ) (x : ℤ), x.natAbs ≤ n → x % 3 ≠ 0 → ∃ d₀ rest, TExact w d₀ rest x := by
    intro n; induction n with
    | zero => intro x hle hnd; have : x = 0 := by omega
              subst this; simp at hnd
    | succ n ih =>
      intro x hle hnd
      obtain ⟨_, hdnd, hlo, hhi, _⟩ := tdig_nd3_props hw hnd
      have hdidem : tdig w (tdig w x) = tdig w x := tdig_eq_self_of_bounds hlo hhi
      by_cases hq0 : tquot w x = 0
      · have hx : x = tdig w x := by have := tdig_add_mul_tquot w x; rw [hq0, mul_zero, add_zero] at this; exact this.symm
        refine ⟨tdig w x, [], ?_⟩
        conv_rhs => rw [hx]
        exact TExact.single _ hdidem hdnd
      · have hqlt := tquot_natAbs_lt hw hnd
        have hqpos : 0 < (tquot w x).natAbs := Int.natAbs_pos.mpr hq0
        obtain ⟨hpm, hsnd⟩ := threeVal_mul_stripThrees hqpos
        set e := threeVal (tquot w x).natAbs
        set y : ℤ := tquot w x / ((3 ^ e : ℕ) : ℤ)
        have hdvd : ((3 ^ e : ℕ) : ℤ) ∣ tquot w x := Int.natCast_dvd.mpr ⟨stripThrees (tquot w x).natAbs, hpm.symm⟩
        have hqy : tquot w x = (3 : ℤ) ^ e * y := by
          have h1 := Int.mul_ediv_cancel' hdvd
          change ((3 ^ e : ℕ) : ℤ) * y = tquot w x at h1
          have hcast : ((3 ^ e : ℕ) : ℤ) = (3 : ℤ) ^ e := by push_cast; rfl
          rw [hcast] at h1; exact h1.symm
        have hyabs : y.natAbs = stripThrees (tquot w x).natAbs := by
          have h1 : 3 ^ e * y.natAbs = (tquot w x).natAbs := by
            have := congrArg Int.natAbs hqy
            rw [Int.natAbs_mul, Int.natAbs_pow] at this; exact this.symm
          exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (h1.trans hpm.symm)
        have hynd : y % 3 ≠ 0 := by omega
        have hyle : y.natAbs ≤ (tquot w x).natAbs := by rw [← hpm, ← hyabs]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
        obtain ⟨d₁, rest, hy⟩ := ih y (by omega) hynd
        have hxeq : x = tdig w x + (3 : ℤ) ^ (w + e) * y := by
          have := tdig_add_mul_tquot w x
          rw [hqy] at this
          have h3w : ((3 ^ w : ℕ) : ℤ) = (3 : ℤ) ^ w := by push_cast; rfl
          rw [h3w, ← mul_assoc, ← pow_add] at this; exact this.symm
        refine ⟨tdig w x, (w + e, d₁) :: rest, ?_⟩
        conv_rhs => rw [hxeq]
        exact TExact.step _ d₁ (w + e) rest y hdidem hdnd (by omega) hy
  exact hall x.natAbs x le_rfl hnd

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
        by_cases h3 : x % 3 = 0
        · simp only [h3, ↓reduceIte]; exact ih (by omega) (by omega)
        · simp only [h3, ↓reduceIte]
          have hq := tquot_natAbs_lt hw h3
          exact congrArg _ (ih (by omega) (by omega))

private theorem tnafEncodeAux_three_pow_mul {w C : ℕ} (hw : 1 ≤ w) :
    ∀ (e gap f : ℕ) (y : ℤ), ((3 : ℤ) ^ e * y).natAbs ≤ f → y % 3 ≠ 0 →
      tnafEncodeAux w C f gap ((3 : ℤ) ^ e * y) =
        (min (gap + e) C, tdig w y) :: tnafEncodeAux w C (tquot w y).natAbs w (tquot w y) := by
  intro e; induction e with
  | zero =>
    intro gap f y hf hynd
    have hyne : y ≠ 0 := by intro h0; rw [h0] at hynd; simp at hynd
    simp only [pow_zero, one_mul] at hf ⊢
    cases f with
    | zero => omega
    | succ f' =>
      simp only [tnafEncodeAux, hyne, hynd, ↓reduceIte, add_zero]
      congr 1
      have hqlt := tquot_natAbs_lt hw hynd
      exact tnafEncodeAux_eq hw (by omega) le_rfl
  | succ e ih =>
    intro gap f y hf hynd
    have hyne : y ≠ 0 := by intro h0; rw [h0] at hynd; simp at hynd
    have hmul_ne : (3 : ℤ) ^ (e + 1) * y ≠ 0 := mul_ne_zero (by positivity) hyne
    have hmul_abs : ((3 : ℤ) ^ (e + 1) * y).natAbs = 3 * ((3 : ℤ) ^ e * y).natAbs := by
      rw [pow_succ', mul_assoc, Int.natAbs_mul]; rfl
    have h1 : 1 ≤ ((3 : ℤ) ^ e * y).natAbs := Int.natAbs_pos.mpr (mul_ne_zero (by positivity) hyne)
    cases f with
    | zero => omega
    | succ f' =>
      have h3 : ((3 : ℤ) ^ (e + 1) * y) % 3 = 0 := by rw [pow_succ', mul_assoc]; omega
      have hdiv : ((3 : ℤ) ^ (e + 1) * y) / 3 = (3 : ℤ) ^ e * y := by
        rw [pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
      simp only [tnafEncodeAux, hmul_ne, h3, ↓reduceIte, hdiv]
      rw [ih (gap + 1) f' y (by omega) hynd, show gap + 1 + e = gap + (e + 1) by omega]

theorem tExact_tnafEncode {w C : ℕ} (hw : 1 ≤ w) {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}
    (h : TExact w d₀ rest x) :
    tnafEncode w C x = (d₀, rest.map (fun p => (min p.1 C, p.2))) := by
  induction h with
  | single d₀ hd hnd =>
    unfold tnafEncode; rw [hd, tquot_of_tdig_eq w hd, tnafEncodeAux_zero]; rfl
  | step d₀ d₁ g rest y hd hnd hgr hy ih =>
    obtain ⟨_, hynd, hydig, _, _, _, _⟩ := tExact_props hw hy
    have hpow : (3 : ℤ) ^ g = ((3 ^ w : ℕ) : ℤ) * (3 : ℤ) ^ (g - w) := by
      have : ((3 ^ w : ℕ) : ℤ) = (3 : ℤ) ^ w := by push_cast; rfl
      rw [this, ← pow_add, show w + (g - w) = g by omega]
    have hx_nd : (d₀ + (3 : ℤ) ^ g * y) % 3 ≠ 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
    have hx_dig : tdig w (d₀ + (3 : ℤ) ^ g * y) = d₀ := by rw [hpow, mul_assoc, tdig_add_mul, hd]
    have hx_q : tquot w (d₀ + (3 : ℤ) ^ g * y) = (3 : ℤ) ^ (g - w) * y := by
      rw [hpow, mul_assoc, tquot_add_mul, tquot_of_tdig_eq w hd, zero_add]
    have hq_le : ((3 : ℤ) ^ (g - w) * y).natAbs ≤ (d₀ + (3 : ℤ) ^ g * y).natAbs := by
      have hlt := tquot_natAbs_lt hw hx_nd; rw [hx_q] at hlt; omega
    unfold tnafEncode
    rw [hx_dig, hx_q, tnafEncodeAux_three_pow_mul hw (g - w) w (d₀ + (3 : ℤ) ^ g * y).natAbs y hq_le hynd]
    rw [show w + (g - w) = g by omega, hydig]
    have hih : tnafEncodeAux w C (tquot w y).natAbs w (tquot w y) = rest.map (fun p => (min p.1 C, p.2)) := by
      unfold tnafEncode at ih
      exact (tnafEncodeAux_eq hw le_rfl (by have := tquot_natAbs_lt hw hynd; omega)).trans (Prod.mk.inj ih).2
    rw [hih]; rfl

/-- Exact sharp `tNAF_w` magnitude band (`∀ w ≥ 1, 3 ∤ x`):
`3^{tnafTop w x} + 1 ≤ 2 |x| ≤ 3^{tnafTop w x + w} - 1`. -/
theorem tnaf_exact_magnitude_band {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hnd : x % 3 ≠ 0) :
    3 ^ tnafTop w x + 1 ≤ 2 * x.natAbs ∧ 2 * x.natAbs ≤ 3 ^ (tnafTop w x + w) - 1 := by
  have hall : ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {z : ℤ}, TExact w d₀ rest z →
      3 ^ tnafTop w z + 1 ≤ 2 * z.natAbs ∧ 2 * z.natAbs ≤ 3 ^ (tnafTop w z + w) - 1 := by
    intro d₀ rest z hrec
    induction hrec with
    | single d₀ hd hnd₀ =>
      have hne : d₀ ≠ 0 := by intro h0; rw [h0] at hnd₀; simp at hnd₀
      have htop0 : tnafTop w d₀ = 0 := tnafTop_nd3_zero hnd₀ (tquot_of_tdig_eq w hd)
      obtain ⟨_, _, _, _, hdabs⟩ := tdig_nd3_props hw hnd₀
      rw [hd] at hdabs; rw [htop0]; simp; omega
    | step d₀ d₁ g rest y hd hnd₀ hgr hy ih =>
      obtain ⟨hyne, _, _, _, _, _, _⟩ := tExact_props hw hy
      have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hnd₀; simp at hnd₀
      have hdtop : tnafTop w d₀ = 0 := tnafTop_nd3_zero hnd₀ (tquot_of_tdig_eq w hd)
      have htop_eq : tnafTop w (d₀ + (3 : ℤ) ^ g * y) = g + tnafTop w y :=
        (tnaf_isolation hw hdne hyne (g := g) (by omega)).2.2
      rw [htop_eq]
      obtain ⟨hlo_y, hhi_y⟩ := ih
      obtain ⟨_, _, _, _, hdabs⟩ := tdig_nd3_props hw hnd₀
      rw [hd] at hdabs
      set ty := tnafTop w y
      have hpow_g : 3 ^ w ≤ 3 ^ g := Nat.pow_le_pow_right (by decide) hgr
      have htri_hi : (d₀ + (3 : ℤ) ^ g * y).natAbs ≤ d₀.natAbs + 3 ^ g * y.natAbs := by
        have := Int.natAbs_add_le d₀ ((3 : ℤ) ^ g * y)
        rw [Int.natAbs_mul, Int.natAbs_pow] at this; exact this
      have htri_lo : 3 ^ g * y.natAbs ≤ (d₀ + (3 : ℤ) ^ g * y).natAbs + d₀.natAbs := by
        have h1 := Int.natAbs_add_le (d₀ + (3 : ℤ) ^ g * y) (-d₀)
        have h2 : d₀ + (3 : ℤ) ^ g * y + -d₀ = (3 : ℤ) ^ g * y := by ring
        rw [h2, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow] at h1; exact h1
      have hpow1 : 3 ^ g * 3 ^ ty = 3 ^ (g + ty) := (pow_add 3 g ty).symm
      have hpow2 : 3 ^ g * 3 ^ (ty + w) = 3 ^ (g + ty + w) := by rw [← pow_add]; congr 1; omega
      have h1 : 1 ≤ 3 ^ (ty + w) := Nat.one_le_pow _ 3 (by decide)
      have h2 : 1 ≤ 3 ^ (g + ty + w) := Nat.one_le_pow _ 3 (by decide)
      have h3w1 : 1 ≤ 3 ^ w := Nat.one_le_pow w 3 (by decide)
      refine ⟨?_, ?_⟩
      · have hm_lo := Nat.mul_le_mul_left (3 ^ g) hlo_y
        rw [Nat.mul_add, hpow1] at hm_lo
        have : 3 ^ g * (2 * y.natAbs) = 2 * (3 ^ g * y.natAbs) := by ring
        omega
      · have hm_hi := Nat.mul_le_mul_left (3 ^ g) hhi_y
        have hcomm : 3 ^ g * (2 * y.natAbs) = 2 * (3 ^ g * y.natAbs) := by ring
        rw [hcomm] at hm_hi
        have hsub : 3 ^ w - 1 + 3 ^ g * (3 ^ (ty + w) - 1) ≤ 3 ^ (g + ty + w) - 1 := by
          zify [h3w1, h1, h2] at hpow_g hpow2 ⊢
          have hid : ((3 : ℤ) ^ (g + ty + w) - 1) - (((3 : ℤ) ^ w - 1) + (3 : ℤ) ^ g * ((3 : ℤ) ^ (ty + w) - 1)) =
              (3 : ℤ) ^ g - (3 : ℤ) ^ w := by rw [← hpow2]; ring
          linarith only [hpow_g, hid]
        omega
  obtain ⟨d₀, rest, hx⟩ := tExact_tnafEncode_exists hw hnd
  exact hall hx

theorem tnafTop_eq_zero_or_ge_w {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hnd : x % 3 ≠ 0) :
    tnafTop w x = 0 ∨ w ≤ tnafTop w x := by
  obtain ⟨d₀, rest, hx⟩ := tExact_tnafEncode_exists hw hnd
  cases hx with
  | single d₀ hd hnd₀ => exact Or.inl (tnafTop_nd3_zero hnd₀ (tquot_of_tdig_eq w hd))
  | step d₀ d₁ g rest y hd hnd₀ hgr hy =>
    have hyne := (tExact_props hw hy).1
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hnd₀; simp at hnd₀
    have hdtop : tnafTop w d₀ = 0 := tnafTop_nd3_zero hnd₀ (tquot_of_tdig_eq w hd)
    have htop := (tnaf_isolation hw hdne hyne (g := g) (by omega)).2.2
    exact Or.inr (by omega)

theorem tExact_mem_split {w : ℕ} (hw : 1 ≤ w) :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}, TExact w d₀ rest x →
      ∀ q ∈ rest, ∃ U V : ℤ,
        U % 3 ≠ 0 ∧ V % 3 ≠ 0 ∧ x = U + (3 : ℤ) ^ (tnafTop w U + q.1) * V := by
  intro d₀ rest x hA
  induction hA with
  | single _ _ _ => intro q hq; simp at hq
  | step d₀ d₁ g rest y hd hnd hgr hy ih =>
    intro q hq
    obtain ⟨_, hynd, _, _, _, _, _⟩ := tExact_props hw hy
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
    have htop0 : tnafTop w d₀ = 0 := tnafTop_nd3_zero hnd (tquot_of_tdig_eq w hd)
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact ⟨d₀, y, hnd, hynd, by rw [htop0, zero_add]⟩
    · obtain ⟨U', V', hU'nd, hV'nd, hy_eq⟩ := ih q hmem
      have hU'ne : U' ≠ 0 := by intro h0; rw [h0] at hU'nd; simp at hU'nd
      have hUnd : (d₀ + (3 : ℤ) ^ g * U') % 3 ≠ 0 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
        rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
      have hUtop : tnafTop w (d₀ + (3 : ℤ) ^ g * U') = g + tnafTop w U' :=
        (tnaf_isolation hw hdne hU'ne (g := g) (by rw [htop0, zero_add]; exact hgr)).2.2
      refine ⟨d₀ + (3 : ℤ) ^ g * U', V', hUnd, hV'nd, ?_⟩
      rw [hy_eq, hUtop, show g + tnafTop w U' + q.1 = g + (tnafTop w U' + q.1) by omega, pow_add]
      ring

private theorem tExact_peel_top {w : ℕ} (hw : 1 ≤ w) :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}, TExact w d₀ rest x → rest ≠ [] →
      ∃ U d_top : ℤ,
        U % 3 ≠ 0 ∧
        tnafTop w U + w ≤ tnafTop w x ∧
        tdig w d_top = d_top ∧
        d_top % 3 ≠ 0 ∧
        x = U + (3 : ℤ) ^ (tnafTop w x) * d_top := by
  intro d₀ rest x hA
  induction hA with
  | single _ _ _ => intro hne; exact absurd rfl hne
  | step d₀ d₁ g rest y hd hnd hgr hy ih =>
    intro _
    have hyne := (tExact_props hw hy).1
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
    have hdtop : tnafTop w d₀ = 0 := tnafTop_nd3_zero hnd (tquot_of_tdig_eq w hd)
    have hxtop : tnafTop w (d₀ + (3 : ℤ) ^ g * y) = g + tnafTop w y :=
      (tnaf_isolation hw hdne hyne (g := g) (by omega)).2.2
    cases rest with
    | nil =>
      cases hy with
      | single _ hd1 hnd1 =>
        have hytop0 : tnafTop w d₁ = 0 := tnafTop_nd3_zero hnd1 (tquot_of_tdig_eq w hd1)
        refine ⟨d₀, d₁, hnd, by omega, hd1, hnd1, ?_⟩
        rw [hxtop, hytop0, add_zero]
    | cons p tl =>
      obtain ⟨U', d_top, hU'nd, hU'gap, hd_top, hd_top_nd, hy_eq⟩ := ih (by simp)
      have hU'ne : U' ≠ 0 := by intro h0; rw [h0] at hU'nd; simp at hU'nd
      have hUnd : (d₀ + (3 : ℤ) ^ g * U') % 3 ≠ 0 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
        rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
      have hUtop : tnafTop w (d₀ + (3 : ℤ) ^ g * U') = g + tnafTop w U' :=
        (tnaf_isolation hw hdne hU'ne (g := g) (by omega)).2.2
      refine ⟨d₀ + (3 : ℤ) ^ g * U', d_top, hUnd, by omega, hd_top, hd_top_nd, ?_⟩
      rw [hxtop, pow_add]; conv_lhs => rw [hy_eq]
      ring

end TernaryBase

/-! ## §1. Complete Universal Ternary `tNAF_w` `2x` Gap-Expansion & Exact `w = 2 → 3` Phase-Transition Dichotomy -/

section UniversalTernaryPhaseTransition

/-- **8-LINE INFINITE-DESCENT THEOREM (`tnaf2_mul2_top_ge`)**:
For EVERY integer `A` with `3 ∤ A`, `tnafTop 2 A ≤ tnafTop 2 (2 * A)`!
Even though the magnitude band alone permits `-1`, any drop forces top digit `|d_top| = 4` (even),
which halves cleanly to `A = V + 3^{t-1} * (±2)` with `|V| < |A|`, triggering infinite descent! -/
theorem tnaf2_mul2_top_ge {A : ℤ} (hnd : A % 3 ≠ 0) :
    tnafTop 2 A ≤ tnafTop 2 (2 * A) := by
  have hall : ∀ (n : ℕ) (A : ℤ), A.natAbs ≤ n → A % 3 ≠ 0 → tnafTop 2 A ≤ tnafTop 2 (2 * A) := by
    intro n; induction n with
    | zero => intro A hle hnd; have : A = 0 := by omega
              subst this; simp at hnd
    | succ n ih =>
      intro A hle hnd
      by_contra hlt
      push Not at hlt
      have h2nd : (2 * A) % 3 ≠ 0 := by omega
      set t := tnafTop 2 A
      set t₂ := tnafTop 2 (2 * A)
      have hA_lo := (tnaf_exact_magnitude_band (w := 2) (by decide) hnd).1
      have h2A_hi := (tnaf_exact_magnitude_band (w := 2) (by decide) h2nd).2
      change 3 ^ t + 1 ≤ 2 * A.natAbs at hA_lo
      have h2A_abs : (2 * A).natAbs = 2 * A.natAbs := by rw [Int.natAbs_mul]; rfl
      rw [h2A_abs] at h2A_hi
      change 2 * (2 * A.natAbs) ≤ 3 ^ (t₂ + 2) - 1 at h2A_hi
      have ht_eq : t = t₂ + 1 := by
        by_contra hne
        have hle_exp : t₂ + 2 ≤ t := by omega
        have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hle_exp
        omega
      have ht_cases := tnafTop_eq_zero_or_ge_w (w := 2) (by decide) hnd
      have ht₂_cases := tnafTop_eq_zero_or_ge_w (w := 2) (by decide) h2nd
      have ht₂_ge2 : 2 ≤ t₂ := by omega
      obtain ⟨d₀, rest, h2A_ex⟩ := tExact_tnafEncode_exists (w := 2) (by decide) h2nd
      have hrest_ne : rest ≠ [] := by
        intro hnil; rw [hnil] at h2A_ex
        cases h2A_ex with
        | single _ hd₀ hnd₀ =>
          have : tnafTop 2 (2 * A) = 0 := tnafTop_nd3_zero hnd₀ (tquot_of_tdig_eq 2 hd₀)
          omega
      obtain ⟨U, d_top, hUnd, hUgap, hd_top, hd_top_nd, h2A_eq⟩ :=
        tExact_peel_top (w := 2) (by decide) h2A_ex hrest_ne
      change tnafTop 2 U + 2 ≤ t₂ at hUgap
      change 2 * A = U + (3 : ℤ) ^ t₂ * d_top at h2A_eq
      obtain ⟨_, _, _, _, hd_abs⟩ := tdig_nd3_props (w := 2) (by decide) hd_top_nd
      rw [hd_top] at hd_abs
      have hd_le4 : d_top.natAbs ≤ 4 := by omega
      have hU_hi := (tnaf_exact_magnitude_band (w := 2) (by decide) hUnd).2
      have hpowU : 3 ^ (tnafTop 2 U + 2) ≤ 3 ^ t₂ := Nat.pow_le_pow_right (by decide) hUgap
      have h3t : 3 ^ t = 3 * 3 ^ t₂ := by rw [ht_eq, pow_succ']
      have h2A_tri : (2 * A).natAbs ≤ U.natAbs + 3 ^ t₂ * d_top.natAbs := by
        rw [h2A_eq]
        have h1 := Int.natAbs_add_le U ((3 : ℤ) ^ t₂ * d_top)
        rw [Int.natAbs_mul, Int.natAbs_pow] at h1; exact h1
      rw [h2A_abs] at h2A_tri
      have hd_not_le2 : ¬ d_top.natAbs ≤ 2 := by
        intro hle2
        have hmul2 : 3 ^ t₂ * d_top.natAbs ≤ 2 * 3 ^ t₂ := by
          have := Nat.mul_le_mul_left (3 ^ t₂) hle2; omega
        omega
      have hd_eq4 : d_top.natAbs = 4 := by omega
      have hd_pm4 : d_top = 4 ∨ d_top = -4 := by omega
      set d' : ℤ := d_top / 2
      have hd_eq2 : d_top = 2 * d' := by rcases hd_pm4 with h | h <;> simp [d', h]
      have hd'_pm2 : d' = 2 ∨ d' = -2 := by rcases hd_pm4 with h | h <;> [left; right] <;> simp [d', h]
      have hd'_dig : tdig 2 d' = d' := tdig_eq_self_of_bounds (by rcases hd'_pm2 with h | h <;> rw [h] <;> omega) (by rcases hd'_pm2 with h | h <;> rw [h] <;> omega)
      have hd'_nd : d' % 3 ≠ 0 := by rcases hd'_pm2 with h | h <;> rw [h] <;> decide
      have hd'_ne : d' ≠ 0 := by rcases hd'_pm2 with h | h <;> rw [h] <;> decide
      have hd'_top0 : tnafTop 2 d' = 0 := tnafTop_nd3_zero hd'_nd (tquot_of_tdig_eq 2 hd'_dig)
      set V : ℤ := A - (3 : ℤ) ^ t₂ * d'
      have hU_eq2V : U = 2 * V := by dsimp only [V]; rw [hd_eq2] at h2A_eq; linarith
      have hA_eqV : A = V + (3 : ℤ) ^ t₂ * d' := by dsimp only [V]; ring
      have hVnd : V % 3 ≠ 0 := by omega
      have hVne : V ≠ 0 := by intro h0; rw [h0] at hVnd; simp at hVnd
      have hVlt : V.natAbs < A.natAbs := by
        have hUabs : U.natAbs = 2 * V.natAbs := by rw [hU_eq2V, Int.natAbs_mul]; rfl
        omega
      have hVtop_le : tnafTop 2 V ≤ tnafTop 2 (2 * V) := ih V (by omega) hVnd
      rw [← hU_eq2V] at hVtop_le
      have hAtop_eq : tnafTop 2 A = t₂ + tnafTop 2 d' := by
        conv_lhs => rw [hA_eqV]
        exact (tnaf_isolation (w := 2) (by decide) hVne hd'_ne (g := t₂) (by omega)).2.2
      rw [hd'_top0, add_zero] at hAtop_eq
      omega
  exact hall A.natAbs A le_rfl hnd

/-- **EXACT SHARP `tNAF_w` `2x` TOP-POSITION SHIFT BAND (`∀ w ≥ 1, 3 ∤ A`)**:
- `w = 1`: `tnafTop 1 A ≤ tnafTop 1 (2 * A) ≤ tnafTop 1 A + 1`
- `w = 2`: `tnafTop 2 A ≤ tnafTop 2 (2 * A) ≤ tnafTop 2 A + 2` (via `tnaf2_mul2_top_ge`!)
- `w ≥ 3`: `tnafTop w A ≤ tnafTop w (2 * A) + (w - 1)` and `tnafTop w (2 * A) ≤ tnafTop w A + w`. -/
theorem tnaf_mul2_top_band {w : ℕ} (hw : 1 ≤ w) {A : ℤ} (hnd : A % 3 ≠ 0) :
    (w = 1 → tnafTop 1 A ≤ tnafTop 1 (2 * A) ∧ tnafTop 1 (2 * A) ≤ tnafTop 1 A + 1) ∧
    (w = 2 → tnafTop 2 A ≤ tnafTop 2 (2 * A) ∧ tnafTop 2 (2 * A) ≤ tnafTop 2 A + 2) ∧
    (tnafTop w A ≤ tnafTop w (2 * A) + (w - 1) ∧ tnafTop w (2 * A) ≤ tnafTop w A + w) := by
  have h2nd : (2 * A) % 3 ≠ 0 := by omega
  obtain ⟨hA_lo, hA_hi⟩ := tnaf_exact_magnitude_band hw hnd
  obtain ⟨h2A_lo, h2A_hi⟩ := tnaf_exact_magnitude_band hw h2nd
  have h2A_abs : (2 * A).natAbs = 2 * A.natAbs := by rw [Int.natAbs_mul]; rfl
  rw [h2A_abs] at h2A_lo h2A_hi
  have hlo : tnafTop w A ≤ tnafTop w (2 * A) + (w - 1) := by
    by_contra hgt
    have hpow : 3 ^ (tnafTop w (2 * A) + w) ≤ 3 ^ tnafTop w A :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hhi : tnafTop w (2 * A) ≤ tnafTop w A + w := by
    by_contra hgt
    have hpow : 3 ^ (tnafTop w A + w + 1) ≤ 3 ^ tnafTop w (2 * A) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 3 ^ (tnafTop w A + w + 1) = 3 * 3 ^ (tnafTop w A + w) := by rw [pow_succ']
    omega
  refine ⟨?_, ?_, hlo, hhi⟩
  · intro hw1; subst hw1; exact ⟨by omega, hhi⟩
  · intro hw2; subst hw2; exact ⟨tnaf2_mul2_top_ge hnd, hhi⟩

private theorem tExact_split_pos {w : ℕ} (hw : 1 ≤ w) :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {A : ℤ}, TExact w d₀ rest A → ∀ (K : ℕ), 1 ≤ K →
      ∃ (A_lo : ℤ) (r_lo : List (ℕ × ℤ)),
        TExact w d₀ r_lo A_lo ∧
        tnafTop w A_lo < K ∧
        r_lo.length ≤ rest.length ∧
        (A = A_lo ∨
          ∃ (p_r : ℕ) (A_hi : ℤ),
            K ≤ p_r ∧ A_hi % 3 ≠ 0 ∧ A_hi ≠ 0 ∧
            A = A_lo + (3 : ℤ) ^ p_r * A_hi ∧
            (∃ q ∈ rest, q.1 = p_r - tnafTop w A_lo) ∧
            r_lo.length + 1 ≤ rest.length) := by
  intro d₀ rest A hA
  induction hA with
  | single d₀ hd hnd =>
    intro K hK
    have htop0 : tnafTop w d₀ = 0 := tnafTop_nd3_zero hnd (tquot_of_tdig_eq w hd)
    exact ⟨d₀, [], TExact.single d₀ hd hnd, by omega, le_rfl, Or.inl rfl⟩
  | step d₀ d₁ g rest y hd hnd hgr hy ih =>
    intro K hK
    obtain ⟨hyne, hynd, _, _, _, _, _⟩ := tExact_props hw hy
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
    have htop0 : tnafTop w d₀ = 0 := tnafTop_nd3_zero hnd (tquot_of_tdig_eq w hd)
    by_cases hgK : K ≤ g
    · refine ⟨d₀, [], TExact.single d₀ hd hnd, by omega, Nat.zero_le _, Or.inr ⟨g, y, hgK, hynd, hyne, rfl, ?_, by simp⟩⟩
      exact ⟨(g, d₁), List.mem_cons_self .., by omega⟩
    · obtain ⟨y_lo, ry_lo, hy_lo, hy_top, hry_len, hcases⟩ := ih (K - g) (by omega)
      have hylo_ne : y_lo ≠ 0 := (tExact_props hw hy_lo).1
      have hAlo : TExact w d₀ ((g, d₁) :: ry_lo) (d₀ + (3 : ℤ) ^ g * y_lo) :=
        TExact.step d₀ d₁ g ry_lo y_lo hd hnd hgr hy_lo
      have hAlo_top : tnafTop w (d₀ + (3 : ℤ) ^ g * y_lo) = g + tnafTop w y_lo :=
        (tnaf_isolation hw hdne hylo_ne (g := g) (by omega)).2.2
      have hAlo_lt : tnafTop w (d₀ + (3 : ℤ) ^ g * y_lo) < K := by clear hcases; omega
      refine ⟨d₀ + (3 : ℤ) ^ g * y_lo, (g, d₁) :: ry_lo, hAlo, hAlo_lt, Nat.succ_le_succ hry_len, ?_⟩
      rcases hcases with rfl | ⟨p_r, A_hi, hpr_ge, hAhi_nd, hAhi_ne, hy_eq, ⟨q, hqmem, hqeq⟩, hlen1⟩
      · exact Or.inl rfl
      · right
        have hqeq' : q.1 = g + p_r - tnafTop w (d₀ + (3 : ℤ) ^ g * y_lo) := by rw [hAlo_top]; omega
        refine ⟨g + p_r, A_hi, by omega, hAhi_nd, hAhi_ne, ?_, ⟨q, List.mem_cons_of_mem _ hqmem, hqeq'⟩, Nat.succ_le_succ hlen1⟩
        rw [hy_eq, pow_add]; ring

private theorem tExact_split_at_tU {w : ℕ} (hw : 1 ≤ w) :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {A : ℤ}, TExact w d₀ rest A →
      ∀ (tU : ℕ), 1 ≤ tU →
        tnafTop w A < tU ∨
        ∃ (B A_ab : ℤ) (d_ab : ℤ) (r_ab : List (ℕ × ℤ)) (q₀ : ℕ),
          B % 3 ≠ 0 ∧ tnafTop w B < tU ∧ tnafTop w B + w ≤ q₀ ∧ tU ≤ q₀ ∧
          TExact w d_ab r_ab A_ab ∧
          A = B + (3 : ℤ) ^ q₀ * A_ab ∧
          q₀ + tnafTop w A_ab = tnafTop w A ∧
          r_ab.length + 1 ≤ rest.length := by
  intro d₀ rest A hA
  induction hA with
  | single d₀ hd hnd =>
    intro tU htU
    have htop0 : tnafTop w d₀ = 0 := tnafTop_nd3_zero hnd (tquot_of_tdig_eq w hd)
    exact Or.inl (by omega)
  | step d₀ d₁ g rest y hd hnd hgr hy ih =>
    intro tU htU
    obtain ⟨hyne, _, _, _, _, _, _⟩ := tExact_props hw hy
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
    have htop0 : tnafTop w d₀ = 0 := tnafTop_nd3_zero hnd (tquot_of_tdig_eq w hd)
    have htop_sum : tnafTop w (d₀ + (3 : ℤ) ^ g * y) = g + tnafTop w y :=
      (tnaf_isolation hw hdne hyne (g := g) (by omega)).2.2
    by_cases hgt : tU ≤ g
    · right
      exact ⟨d₀, y, d₁, rest, g, hnd, by omega, by omega, hgt, hy, rfl, htop_sum.symm, by simp⟩
    · rcases ih (tU - g) (by omega) with hylt | ⟨B', A_ab, d_ab, r_ab, q₀', hB'nd, hB'top, hB'gap, hq0'ge, hAab, hy_eq, hq0'top, hlen_ab⟩
      · exact Or.inl (by omega)
      · right
        have hB'ne : B' ≠ 0 := by intro h0; rw [h0] at hB'nd; simp at hB'nd
        have hBnd : (d₀ + (3 : ℤ) ^ g * B') % 3 ≠ 0 := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        have hBtop : tnafTop w (d₀ + (3 : ℤ) ^ g * B') = g + tnafTop w B' :=
          (tnaf_isolation hw hdne hB'ne (g := g) (by omega)).2.2
        refine ⟨d₀ + (3 : ℤ) ^ g * B', A_ab, d_ab, r_ab, g + q₀', hBnd, by omega, by omega, by omega, hAab, ?_, by omega, by simp; omega⟩
        rw [hy_eq, pow_add]; ring

/-- Unified `3`-adic telescoping lemma (`∀ w ≥ 1`): if `3^K ∣ (2 * (B + 3^pos * A) - U)` with
`2 * (B + 3^pos * A) ≠ U`, `tnafTop w U ≤ pos`, `pos + tnafTop w A < K`, and `B` isolated below
`pos`, then `K ≤ pos + (rest.length + 1) * w`! -/
private theorem tnaf_three_adic_telescope {w : ℕ} (hw : 1 ≤ w) {U : ℤ} (hUnd : U % 3 ≠ 0) :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {A : ℤ}, TExact w d₀ rest A →
      ∀ (B : ℤ) (pos K : ℕ),
        tnafTop w U ≤ pos →
        pos + tnafTop w A < K →
        ((B = 0 ∧ pos = 0) ∨ (B % 3 ≠ 0 ∧ tnafTop w B + w ≤ pos)) →
        ((3 : ℤ) ^ K ∣ (2 * (B + (3 : ℤ) ^ pos * A) - U)) →
        2 * (B + (3 : ℤ) ^ pos * A) ≠ U →
        K ≤ pos + (rest.length + 1) * w := by
  intro d₀ rest A hA
  induction hA with
  | single d₀ hd hnd =>
    intro B pos K htU hltK hB hdvd hne
    have hU_hi := (tnaf_exact_magnitude_band hw hUnd).2
    have hpowU : 3 ^ (tnafTop w U + w) ≤ 3 ^ (pos + w) := Nat.pow_le_pow_right (by decide) (by omega)
    have hS_hi : 2 * (B + (3 : ℤ) ^ pos * d₀).natAbs ≤ 3 ^ (pos + w) - 1 := by
      obtain ⟨_, _, _, _, hdabs⟩ := tdig_nd3_props hw hnd
      rw [hd] at hdabs
      rcases hB with ⟨rfl, rfl⟩ | ⟨hBnd, hBgap⟩
      · simp only [zero_add, pow_zero, one_mul]; omega
      · have hB_hi := (tnaf_exact_magnitude_band hw hBnd).2
        have hpowB : 3 ^ (tnafTop w B + w) ≤ 3 ^ pos := Nat.pow_le_pow_right (by decide) hBgap
        have htri : (B + (3 : ℤ) ^ pos * d₀).natAbs ≤ B.natAbs + 3 ^ pos * d₀.natAbs := by
          have := Int.natAbs_add_le B ((3 : ℤ) ^ pos * d₀)
          rw [Int.natAbs_mul, Int.natAbs_pow] at this; exact this
        have hmul := Nat.mul_le_mul_left (3 ^ pos) hdabs
        have hcomm : 3 ^ pos * (2 * d₀.natAbs) = 2 * (3 ^ pos * d₀.natAbs) := by ring
        have h1 : 1 ≤ 3 ^ pos := Nat.one_le_pow pos 3 (by decide)
        have h2 : 1 ≤ 3 ^ w := Nat.one_le_pow w 3 (by decide)
        have h3 : 1 ≤ 3 ^ (pos + w) := Nat.one_le_pow _ 3 (by decide)
        have hpow_pw : 3 ^ pos * 3 ^ w = 3 ^ (pos + w) := (pow_add 3 pos w).symm
        have hident : 3 ^ pos - 1 + 3 ^ pos * (3 ^ w - 1) = 3 ^ (pos + w) - 1 := by
          zify [h1, h2, h3] at hpow_pw ⊢; rw [← hpow_pw]; ring
        rw [hcomm] at hmul; omega
    have hdiff_lt : (2 * (B + (3 : ℤ) ^ pos * d₀) - U).natAbs < 3 ^ (pos + w + 1) := by
      have htri := Int.natAbs_add_le (2 * (B + (3 : ℤ) ^ pos * d₀)) (-U)
      rw [Int.natAbs_neg, Int.natAbs_mul] at htri
      have htri' : (2 * (B + (3 : ℤ) ^ pos * d₀) - U).natAbs ≤ 2 * (B + (3 : ℤ) ^ pos * d₀).natAbs + U.natAbs := by
        simpa [sub_eq_add_neg] using htri
      have h3 : 3 ^ (pos + w + 1) = 3 * 3 ^ (pos + w) := by rw [pow_succ']
      omega
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr (by intro h0; rw [h0, mul_zero] at hq; exact hne (sub_eq_zero.mp hq))
    have habs : (2 * (B + (3 : ℤ) ^ pos * d₀) - U).natAbs = 3 ^ K * q.natAbs := by rw [hq, Int.natAbs_mul, Int.natAbs_pow]; rfl
    have h3K_lt : 3 ^ K < 3 ^ (pos + w + 1) := by have := Nat.le_mul_of_pos_right (3 ^ K) hq1; omega
    by_contra hgt
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show pos + w + 1 ≤ K by simp at hgt; omega)
    omega
  | step d₀ d₁ g rest y hd hnd hgr hy ih =>
    intro B pos K htU hltK hB hdvd hne
    obtain ⟨hyne, hynd, _, _, _, _, _⟩ := tExact_props hw hy
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
    have htop0 : tnafTop w d₀ = 0 := tnafTop_nd3_zero hnd (tquot_of_tdig_eq w hd)
    have hAtop : tnafTop w (d₀ + (3 : ℤ) ^ g * y) = g + tnafTop w y :=
      (tnaf_isolation hw hdne hyne (g := g) (by omega)).2.2
    set B' : ℤ := B + (3 : ℤ) ^ pos * d₀
    have hS_eq : B + (3 : ℤ) ^ pos * (d₀ + (3 : ℤ) ^ g * y) = B' + (3 : ℤ) ^ (pos + g) * y := by
      dsimp only [B']; rw [pow_add]; ring
    have hpg_lt : pos + g < K := by omega
    have hB'_dvd : (3 : ℤ) ^ (pos + g) ∣ (2 * B' - U) := by
      obtain ⟨q, hq⟩ := hdvd
      rw [hS_eq] at hq
      refine ⟨(3 : ℤ) ^ (K - (pos + g)) * q - 2 * y, ?_⟩
      have hexp : (3 : ℤ) ^ (pos + g) * (3 : ℤ) ^ (K - (pos + g)) = (3 : ℤ) ^ K := by
        rw [← pow_add, show pos + g + (K - (pos + g)) = K by omega]
      calc 2 * B' - U = (2 * (B' + (3 : ℤ) ^ (pos + g) * y) - U) - (3 : ℤ) ^ (pos + g) * (2 * y) := by ring
        _ = (3 : ℤ) ^ K * q - (3 : ℤ) ^ (pos + g) * (2 * y) := by rw [hq]
        _ = (3 : ℤ) ^ (pos + g) * ((3 : ℤ) ^ (K - (pos + g)) * q - 2 * y) := by rw [← hexp]; ring
    have hB'_ne : 2 * B' ≠ U := by
      intro heq
      obtain ⟨q, hq⟩ := hdvd
      rw [hS_eq] at hq
      have hexp : (3 : ℤ) ^ (pos + g) * (3 : ℤ) ^ (K - (pos + g)) = (3 : ℤ) ^ K := by
        rw [← pow_add, show pos + g + (K - (pos + g)) = K by omega]
      have h1 : (3 : ℤ) ^ (pos + g) * (2 * y) = (3 : ℤ) ^ (pos + g) * ((3 : ℤ) ^ (K - (pos + g)) * q) := by
        calc (3 : ℤ) ^ (pos + g) * (2 * y) = 2 * (B' + (3 : ℤ) ^ (pos + g) * y) - U := by rw [← heq]; ring
          _ = (3 : ℤ) ^ K * q := hq
          _ = (3 : ℤ) ^ (pos + g) * ((3 : ℤ) ^ (K - (pos + g)) * q) := by rw [← hexp]; ring
      have h2 : 2 * y = (3 : ℤ) ^ (K - (pos + g)) * q := mul_left_cancel₀ (by positivity) h1
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ K - (pos + g) by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at h2; omega
    have hU_hi := (tnaf_exact_magnitude_band hw hUnd).2
    have hpowU : 3 ^ (tnafTop w U + w) ≤ 3 ^ (pos + w) := Nat.pow_le_pow_right (by decide) (by omega)
    have hB'_hi : 2 * B'.natAbs ≤ 3 ^ (pos + w) - 1 := by
      obtain ⟨_, _, _, _, hdabs⟩ := tdig_nd3_props hw hnd
      rw [hd] at hdabs
      rcases hB with ⟨rfl, rfl⟩ | ⟨hBnd, hBgap⟩
      · dsimp only [B']; simp only [zero_add, pow_zero, one_mul]; omega
      · have hB_hi := (tnaf_exact_magnitude_band hw hBnd).2
        have hpowB : 3 ^ (tnafTop w B + w) ≤ 3 ^ pos := Nat.pow_le_pow_right (by decide) hBgap
        have htri : B'.natAbs ≤ B.natAbs + 3 ^ pos * d₀.natAbs := by
          dsimp only [B']
          have := Int.natAbs_add_le B ((3 : ℤ) ^ pos * d₀)
          rw [Int.natAbs_mul, Int.natAbs_pow] at this; exact this
        have hmul := Nat.mul_le_mul_left (3 ^ pos) hdabs
        have hcomm : 3 ^ pos * (2 * d₀.natAbs) = 2 * (3 ^ pos * d₀.natAbs) := by ring
        have h1 : 1 ≤ 3 ^ pos := Nat.one_le_pow pos 3 (by decide)
        have h2 : 1 ≤ 3 ^ w := Nat.one_le_pow w 3 (by decide)
        have h3 : 1 ≤ 3 ^ (pos + w) := Nat.one_le_pow _ 3 (by decide)
        have hpow_pw : 3 ^ pos * 3 ^ w = 3 ^ (pos + w) := (pow_add 3 pos w).symm
        have hident : 3 ^ pos - 1 + 3 ^ pos * (3 ^ w - 1) = 3 ^ (pos + w) - 1 := by
          zify [h1, h2, h3] at hpow_pw ⊢; rw [← hpow_pw]; ring
        rw [hcomm] at hmul; omega
    have hdiff_lt : (2 * B' - U).natAbs < 3 ^ (pos + w + 1) := by
      have htri := Int.natAbs_add_le (2 * B') (-U)
      rw [Int.natAbs_neg, Int.natAbs_mul] at htri
      have htri' : (2 * B' - U).natAbs ≤ 2 * B'.natAbs + U.natAbs := by simpa [sub_eq_add_neg] using htri
      have h3 : 3 ^ (pos + w + 1) = 3 * 3 ^ (pos + w) := by rw [pow_succ']
      omega
    have hpg_le : pos + g ≤ pos + w := by
      obtain ⟨q, hq⟩ := hB'_dvd
      have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr (by intro h0; rw [h0, mul_zero] at hq; exact hB'_ne (sub_eq_zero.mp hq))
      have habs : (2 * B' - U).natAbs = 3 ^ (pos + g) * q.natAbs := by rw [hq, Int.natAbs_mul, Int.natAbs_pow]; rfl
      have h3pg_lt : 3 ^ (pos + g) < 3 ^ (pos + w + 1) := by have := Nat.le_mul_of_pos_right (3 ^ (pos + g)) hq1; omega
      by_contra hgt; have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show pos + w + 1 ≤ pos + g by omega); omega
    have hB'_cond : B' % 3 ≠ 0 ∧ tnafTop w B' + w ≤ pos + g := by
      rcases hB with ⟨rfl, rfl⟩ | ⟨hBnd, hBgap⟩
      · dsimp only [B']; simp only [zero_add, pow_zero, one_mul]; exact ⟨hnd, by omega⟩
      · have hBne : B ≠ 0 := by intro h0; rw [h0] at hBnd; simp at hBnd
        have hB'nd : B' % 3 ≠ 0 := by
          dsimp only [B']
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ pos by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        have hB'top : tnafTop w B' = pos + 0 := by
          dsimp only [B']; rw [← htop0]; exact (tnaf_isolation hw hBne hdne (g := pos) hBgap).2.2
        exact ⟨hB'nd, by omega⟩
    have hih := ih B' (pos + g) K (by omega) (by omega) (Or.inr hB'_cond) (by rwa [← hS_eq]) (by rwa [← hS_eq])
    simp only [List.length_cons, Nat.add_mul, one_mul] at hih ⊢
    omega

/-- **UNIVERSAL ALL-`(w, m)` TERNARY `2x` GAP-EXPANSION THEOREM (`∀ w ≥ 1, ∀ m ≥ 1, ∀ G`)**:
Exact ternary dual of Wave 26's binary `3x` theorem! For EVERY width `w ≥ 1`, EVERY weight `m ≥ 1`,
and EVERY `TExact w d₀ rest A` (`rest.length + 1 ≤ m`, all gaps `≤ G`), EVERY gap `g` in `2 * A`
satisfies:
- `w = 1`: `g ≤ max m G`
- `w = 2`: `g ≤ max (2 * m) G` (ZERO gap expansion via `tnaf2_mul2_top_ge`!)
- `w ≥ 3`: `g ≤ max (m * w) (G + (w - 1))`! -/
theorem tnaf_mul2_universal_gap_expansion {w m G : ℕ} (hw : 1 ≤ w) (hm : 1 ≤ m)
    {d₀ : ℤ} {rest : List (ℕ × ℤ)} {A : ℤ}
    (hA : TExact w d₀ rest A) (hlen : rest.length + 1 ≤ m) (hG : ∀ p ∈ rest, p.1 ≤ G)
    {U V : ℤ} {g : ℕ} (hUnd : U % 3 ≠ 0) (hVnd : V % 3 ≠ 0)
    (h2A : 2 * A = U + (3 : ℤ) ^ (tnafTop w U + g) * V) :
    (w = 1 → g ≤ max m G) ∧
    (w = 2 → g ≤ max (2 * m) G) ∧
    g ≤ max (m * w) (G + (w - 1)) := by
  set tU := tnafTop w U
  set K := tU + g
  have hVne : V ≠ 0 := by intro h0; rw [h0] at hVnd; simp at hVnd
  by_cases hg0 : g = 0
  · exact ⟨fun _ => by omega, fun _ => by omega, by omega⟩
  have hK1 : 1 ≤ K := by omega
  obtain ⟨A_lo, r_lo, hAlo, hAlo_top, hrlo_len, hcases⟩ := tExact_split_pos hw hA K hK1
  have hAlo_nd : A_lo % 3 ≠ 0 := (tExact_props hw hAlo).2.1
  have hdvd_K : (3 : ℤ) ^ K ∣ (2 * A_lo - U) := by
    rcases hcases with rfl | ⟨p_r, A_hi, hpr_ge, _, _, hA_split, _, _⟩
    · exact ⟨V, by linarith⟩
    · refine ⟨V - (3 : ℤ) ^ (p_r - K) * (2 * A_hi), ?_⟩
      have hexp : (3 : ℤ) ^ K * (3 : ℤ) ^ (p_r - K) = (3 : ℤ) ^ p_r := by
        rw [← pow_add, show K + (p_r - K) = p_r by omega]
      calc 2 * A_lo - U = (2 * A - U) - 2 * ((3 : ℤ) ^ p_r * A_hi) := by rw [hA_split]; ring
        _ = (3 : ℤ) ^ K * V - (3 : ℤ) ^ p_r * (2 * A_hi) := by rw [h2A]; ring
        _ = (3 : ℤ) ^ K * (V - (3 : ℤ) ^ (p_r - K) * (2 * A_hi)) := by rw [← hexp]; ring
  by_cases heq : 2 * A_lo = U
  · rcases hcases with rfl | ⟨p_r, A_hi, hpr_ge, _, _, _, ⟨q, hqmem, hqeq⟩, _⟩
    · exfalso
      have h0 : (3 : ℤ) ^ K * V = 0 := by linarith
      exact mul_ne_zero (by positivity) hVne h0
    · have hqle : q.1 ≤ G := hG q hqmem
      have hband := tnaf_mul2_top_band hw hAlo_nd
      rw [heq] at hband
      refine ⟨?_, ?_, ?_⟩
      · intro hw1; subst hw1; have h1 := (hband.1 rfl).1; omega
      · intro hw2; subst hw2; have h2 := (hband.2.1 rfl).1; omega
      · have h3 := hband.2.2.1; omega
  · have hg_le_mw : g ≤ m * w := by
      by_cases htU0 : tU = 0
      · have hK_le := tnaf_three_adic_telescope hw hUnd hAlo 0 0 K (by omega) (by omega)
          (Or.inl ⟨rfl, rfl⟩) (by simpa using hdvd_K) (by simpa using heq)
        have hlen_le : (r_lo.length + 1) * w ≤ m * w := Nat.mul_le_mul_right w (by omega)
        omega
      · rcases tExact_split_at_tU hw hAlo tU (by omega) with hAlo_lt | ⟨B, A_ab, d_ab, r_ab, q₀, hBnd, hBtop, hBgap, hq0ge, hAab, hAlo_eq, hq0top, hlen_ab⟩
        · have hAlo_hi := (tnaf_exact_magnitude_band hw hAlo_nd).2
          have hU_hi := (tnaf_exact_magnitude_band hw hUnd).2
          change 2 * U.natAbs ≤ 3 ^ (tU + w) - 1 at hU_hi
          have hpowA : 3 ^ (tnafTop w A_lo + w) ≤ 3 ^ (tU + w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h3t : 3 ^ (tU + w) = 3 * 3 ^ (tU + w - 1) := by
            have : tU + w = (tU + w - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          have hdiff_lt : (2 * A_lo - U).natAbs < 3 ^ (tU + w) := by
            have htri := Int.natAbs_add_le (2 * A_lo) (-U)
            rw [Int.natAbs_neg, Int.natAbs_mul] at htri
            have : (2 * A_lo - U).natAbs ≤ 2 * A_lo.natAbs + U.natAbs := by simpa [sub_eq_add_neg] using htri
            omega
          obtain ⟨q, hq⟩ := hdvd_K
          have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr (by intro h0; rw [h0, mul_zero] at hq; exact heq (sub_eq_zero.mp hq))
          have habs : (2 * A_lo - U).natAbs = 3 ^ K * q.natAbs := by rw [hq, Int.natAbs_mul, Int.natAbs_pow]; rfl
          have h3K_lt : 3 ^ K < 3 ^ (tU + w) := by have := Nat.le_mul_of_pos_right (3 ^ K) hq1; omega
          have hK_lt : K < tU + w := by
            by_contra hge; have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show tU + w ≤ K by omega); omega
          have h1w : w ≤ m * w := Nat.le_mul_of_pos_left w hm
          omega
        · have hAab_nd : A_ab % 3 ≠ 0 := (tExact_props hw hAab).2.1
          have hq0_lt_K : q₀ < K := by omega
          have hB_dvd : (3 : ℤ) ^ q₀ ∣ (2 * B - U) := by
            obtain ⟨q, hq⟩ := hdvd_K
            refine ⟨(3 : ℤ) ^ (K - q₀) * q - 2 * A_ab, ?_⟩
            have hexp : (3 : ℤ) ^ q₀ * (3 : ℤ) ^ (K - q₀) = (3 : ℤ) ^ K := by
              rw [← pow_add, show q₀ + (K - q₀) = K by omega]
            calc 2 * B - U = (2 * A_lo - U) - (3 : ℤ) ^ q₀ * (2 * A_ab) := by rw [hAlo_eq]; ring
              _ = (3 : ℤ) ^ K * q - (3 : ℤ) ^ q₀ * (2 * A_ab) := by rw [hq]
              _ = (3 : ℤ) ^ q₀ * ((3 : ℤ) ^ (K - q₀) * q - 2 * A_ab) := by rw [← hexp]; ring
          have hB_ne : 2 * B ≠ U := by
            intro heqB
            obtain ⟨q, hq⟩ := hdvd_K
            have hexp : (3 : ℤ) ^ q₀ * (3 : ℤ) ^ (K - q₀) = (3 : ℤ) ^ K := by
              rw [← pow_add, show q₀ + (K - q₀) = K by omega]
            have h1 : (3 : ℤ) ^ q₀ * (2 * A_ab) = (3 : ℤ) ^ q₀ * ((3 : ℤ) ^ (K - q₀) * q) := by
              calc (3 : ℤ) ^ q₀ * (2 * A_ab) = 2 * A_lo - U := by rw [hAlo_eq, ← heqB]; ring
                _ = (3 : ℤ) ^ K * q := hq
                _ = (3 : ℤ) ^ q₀ * ((3 : ℤ) ^ (K - q₀) * q) := by rw [← hexp]; ring
            have h2 : 2 * A_ab = (3 : ℤ) ^ (K - q₀) * q := mul_left_cancel₀ (by positivity) h1
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ K - q₀ by omega)
            rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at h2; omega
          have hB_hi := (tnaf_exact_magnitude_band hw hBnd).2
          have hU_hi := (tnaf_exact_magnitude_band hw hUnd).2
          change 2 * U.natAbs ≤ 3 ^ (tU + w) - 1 at hU_hi
          have hpowB : 3 ^ (tnafTop w B + w) ≤ 3 ^ (tU + w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h3t : 3 ^ (tU + w) = 3 * 3 ^ (tU + w - 1) := by
            have : tU + w = (tU + w - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          have hdiff_lt : (2 * B - U).natAbs < 3 ^ (tU + w) := by
            have htri := Int.natAbs_add_le (2 * B) (-U)
            rw [Int.natAbs_neg, Int.natAbs_mul] at htri
            have : (2 * B - U).natAbs ≤ 2 * B.natAbs + U.natAbs := by simpa [sub_eq_add_neg] using htri
            omega
          have hq0_lt : q₀ < tU + w := by
            obtain ⟨q, hq⟩ := hB_dvd
            have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr (by intro h0; rw [h0, mul_zero] at hq; exact hB_ne (sub_eq_zero.mp hq))
            have habs : (2 * B - U).natAbs = 3 ^ q₀ * q.natAbs := by rw [hq, Int.natAbs_mul, Int.natAbs_pow]; rfl
            have h3q_lt : 3 ^ q₀ < 3 ^ (tU + w) := by have := Nat.le_mul_of_pos_right (3 ^ q₀) hq1; omega
            by_contra hge; have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show tU + w ≤ q₀ by omega); omega
          have hK_le := tnaf_three_adic_telescope hw hUnd hAab B q₀ K hq0ge (by omega)
            (Or.inr ⟨hBnd, hBgap⟩) (by rwa [← hAlo_eq]) (by rwa [← hAlo_eq])
          have hmul_le : (r_ab.length + 1) * w + w ≤ m * w := by
            have h1 : r_ab.length + 2 ≤ m := by omega
            have h2 := Nat.mul_le_mul_right w h1
            calc (r_ab.length + 1) * w + w = (r_ab.length + 2) * w := by ring
              _ ≤ m * w := h2
          omega
    refine ⟨?_, ?_, le_trans hg_le_mw (le_max_left _ _)⟩
    · intro hw1; subst hw1; simp at hg_le_mw; exact le_trans hg_le_mw (le_max_left _ _)
    · intro hw2; subst hw2; rw [mul_comm] at hg_le_mw; exact le_trans hg_le_mw (le_max_left _ _)

/-- **COMPLETE ALL-`(w, m)` TERNARY `2x` SHARPNESS (`∀ w ≥ 1, ∀ m ≥ 1`)**:
`A_{w, m} = (3^{m * w} - 1) / 2` satisfies `2 * A_{w, m} = 3^{m * w} - 1`,
`tnafWeight w A_{w, m} = m`, AND `tnafEncode w (m * w) (2 * A_{w, m}) = (-1, [(m * w, 1)])`
(attaining the exact gap `m * w` for EVERY `(w, m)` with ZERO parity split!). -/
theorem tnaf_mul2_all_wm_sharpness {w m : ℕ} (hw : 1 ≤ w) (hm : 1 ≤ m) :
    let A : ℕ := (3 ^ (m * w) - 1) / 2
    2 * A = 3 ^ (m * w) - 1 ∧
    tnafWeight w (A : ℤ) = m ∧
    tnafEncode w (m * w) ((2 * A : ℕ) : ℤ) = (-1, [(m * w, 1)]) := by
  set H : ℕ := (3 ^ w - 1) / 2
  have hodd_w : 3 ^ w % 2 = 1 := by rw [Nat.pow_mod]; simp
  have h3w_ge3 : 3 ≤ 3 ^ w := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
  have h2H : 2 * H = 3 ^ w - 1 := by omega
  have h3w_mod3 : 3 ^ w % 3 = 0 := by
    have : w = (w - 1) + 1 := by omega
    rw [this, pow_succ']; omega
  have hH_nd3 : (H : ℤ) % 3 ≠ 0 := by omega
  have hH_dig : tdig w (H : ℤ) = (H : ℤ) := tdig_eq_self_of_bounds (by omega) (by omega)
  have hH_q : tquot w (H : ℤ) = 0 := tquot_of_tdig_eq w hH_dig
  have hbuild : ∀ k, 1 ≤ k →
      2 * ((3 ^ (k * w) - 1) / 2) = 3 ^ (k * w) - 1 ∧
      tnafWeight w ((((3 ^ (k * w) - 1) / 2 : ℕ) : ℤ)) = k := by
    intro k; induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      have hodd_k : 3 ^ ((k + 1) * w) % 2 = 1 := by rw [Nat.pow_mod]; simp
      have hge3 : 3 ≤ 3 ^ ((k + 1) * w) := le_trans h3w_ge3 (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left w (by omega)))
      have h2k : 2 * ((3 ^ ((k + 1) * w) - 1) / 2) = 3 ^ ((k + 1) * w) - 1 := by omega
      cases k with
      | zero =>
        rw [show (0 + 1) * w = w by omega] at h2k ⊢
        refine ⟨h2k, ?_⟩
        change tnafWeight w (H : ℤ) = 1
        rw [tnafWeight_nd3 hw hH_nd3, hH_q, tnafWeight_zero]
      | succ k' =>
        obtain ⟨h2p, hwtp⟩ := ih (by omega)
        have hpow : 3 ^ ((k' + 2) * w) = 3 ^ w * 3 ^ ((k' + 1) * w) := by rw [← pow_add]; congr 1; ring
        have h1p : 1 ≤ 3 ^ ((k' + 1) * w) := Nat.one_le_pow _ 3 (by decide)
        have hstep : (3 ^ ((k' + 2) * w) - 1) / 2 = H + 3 ^ w * ((3 ^ ((k' + 1) * w) - 1) / 2) := by
          have h1k2 : 1 ≤ 3 ^ ((k' + 2) * w) := Nat.one_le_pow _ 3 (by decide)
          have h2Hz : 2 * (H : ℤ) = (3 : ℤ) ^ w - 1 := by
            have := congrArg (Nat.cast (R := ℤ)) h2H
            rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ 3 ^ w by omega), Nat.cast_pow] at this
            simpa using this
          have h2pz : 2 * ((((3 ^ ((k' + 1) * w) - 1) / 2 : ℕ) : ℤ)) = (3 : ℤ) ^ ((k' + 1) * w) - 1 := by
            have := congrArg (Nat.cast (R := ℤ)) h2p
            rw [Nat.cast_mul, Nat.cast_sub h1p, Nat.cast_pow] at this
            simpa using this
          have hpowz : (3 : ℤ) ^ ((k' + 2) * w) = (3 : ℤ) ^ w * (3 : ℤ) ^ ((k' + 1) * w) := by exact_mod_cast hpow
          have hmulz : ((2 * (H + 3 ^ w * ((3 ^ ((k' + 1) * w) - 1) / 2)) : ℕ) : ℤ) =
              ((3 ^ ((k' + 2) * w) - 1 : ℕ) : ℤ) := by
            rw [Nat.cast_sub h1k2, Nat.cast_pow]
            push_cast
            calc 2 * ((H : ℤ) + (3 : ℤ) ^ w * ((((3 ^ ((k' + 1) * w) - 1) / 2 : ℕ) : ℤ)))
                = (2 * (H : ℤ)) + (3 : ℤ) ^ w * (2 * ((((3 ^ ((k' + 1) * w) - 1) / 2 : ℕ) : ℤ))) := by ring
              _ = ((3 : ℤ) ^ w - 1) + (3 : ℤ) ^ w * ((3 : ℤ) ^ ((k' + 1) * w) - 1) := by rw [h2Hz, h2pz]
              _ = (3 : ℤ) ^ ((k' + 2) * w) - 1 := by rw [hpowz]; ring
          have hmul : 2 * (H + 3 ^ w * ((3 ^ ((k' + 1) * w) - 1) / 2)) = 3 ^ ((k' + 2) * w) - 1 := by
            exact_mod_cast hmulz
          omega
        have hstep_z : ((((3 ^ ((k' + 2) * w) - 1) / 2 : ℕ) : ℤ)) =
            (H : ℤ) + ((3 ^ w : ℕ) : ℤ) * ((((3 ^ ((k' + 1) * w) - 1) / 2 : ℕ) : ℤ)) := by
          rw [hstep]; push_cast; ring
        have hnd : ((((3 ^ ((k' + 2) * w) - 1) / 2 : ℕ) : ℤ)) % 3 ≠ 0 := by
          rw [hstep_z]
          have h3z : ((3 ^ w : ℕ) : ℤ) % 3 = 0 := by exact_mod_cast h3w_mod3
          have : (((3 ^ w : ℕ) : ℤ) * ((((3 ^ ((k' + 1) * w) - 1) / 2 : ℕ) : ℤ))) % 3 = 0 := by
            rw [Int.mul_emod, h3z]; simp
          omega
        have hq : tquot w ((((3 ^ ((k' + 2) * w) - 1) / 2 : ℕ) : ℤ)) = ((((3 ^ ((k' + 1) * w) - 1) / 2 : ℕ) : ℤ)) := by
          rw [hstep_z, tquot_add_mul, hH_q, zero_add]
        refine ⟨h2k, ?_⟩
        rw [tnafWeight_nd3 hw hnd, hq, hwtp]; omega
  obtain ⟨h2m, hwtm⟩ := hbuild m hm
  have h1le : 1 ≤ 3 ^ (m * w) := Nat.one_le_pow _ 3 (by decide)
  have hcast : ((2 * ((3 ^ (m * w) - 1) / 2) : ℕ) : ℤ) = (-1 : ℤ) + (3 : ℤ) ^ (m * w) * 1 := by
    rw [h2m]; zify [h1le]; ring
  have hex : TExact w (-1) [(m * w, 1)] ((-1 : ℤ) + (3 : ℤ) ^ (m * w) * 1) :=
    TExact.step (-1) 1 (m * w) [] 1
      (tdig_eq_self_of_bounds (by omega) (by omega)) (by decide)
      (Nat.le_mul_of_pos_left w hm)
      (TExact.single 1 (tdig_eq_self_of_bounds (by omega) (by omega)) (by decide))
  dsimp only
  exact ⟨h2m, hwtm, by rw [hcast]; simpa using tExact_tnafEncode (C := m * w) hw hex⟩

/-- **UNIVERSAL `tNAF_2` ALL-`m` `2m + 1` NO-SPLITTING COROLLARY (`∀ m ≥ 1, ∀ C ≥ 2m + 1`)**:
Multiplying ANY uncapped `tNAF_2` integer `A` (`3 ∤ A`, weight `≤ m`) by `2` NEVER creates a gap `≥ C`! -/
theorem tnaf2_all_m_no_split {m C : ℕ} (hm : 1 ≤ m) (hC : 2 * m + 1 ≤ C)
    {d₀ : ℤ} {rest : List (ℕ × ℤ)} {A : ℤ}
    (hA : TExact 2 d₀ rest A) (hlen : rest.length + 1 ≤ m) (huncap : ∀ p ∈ rest, p.1 < C)
    {U V : ℤ} {g : ℕ} (hUnd : U % 3 ≠ 0) (hVnd : V % 3 ≠ 0)
    (h2A : 2 * A = U + (3 : ℤ) ^ (tnafTop 2 U + g) * V) :
    g < C := by
  have hG : ∀ p ∈ rest, p.1 ≤ C - 1 := fun p hp => by have := huncap p hp; omega
  have h := (tnaf_mul2_universal_gap_expansion (w := 2) (G := C - 1) (by decide) hm hA hlen hG hUnd hVnd h2A).2.1 rfl
  omega

/-- **UNIVERSAL ALL-`W` `100%`-CAPPED `tNAF_2` BACKWARD `v = 1` TOP-CHUNK STRICT DOUBLING
(`∀ W ≥ 2, ∀ C ≥ max 4 (2W - 1)`)**:
Whenever a concrete backward `v = 1` Syracuse transition `3 * y + 1 = 2 * x` (`3 ∤ x, 3 ∤ y`)
occurs from `x = A_x + 3^{t_A + g} * B_x` with capped gap `g ≥ C` isolating the uncapped positive
`tNAF_2` top chunk `B_x` (weight `≤ W - 1`), `2 * B_x` NEVER splits at gap `≥ C`, and `y` satisfies
the exact strictly isolated `tNAF_2` decomposition `y = aOut + 3^{t_A + g - 1} * (2 * B_x)` whose
uncapped top chunk is **LITERALLY `2 * B_x > B_x`**! -/
theorem tnaf2_all_W_capped_backward_strict_doubling {W C : ℕ} {x y : ℕ}
    {A_x B_x : ℤ} {dA dB : ℤ} {rA rB : List (ℕ × ℤ)} {g : ℕ}
    (hC4 : 4 ≤ C) (hCW : 2 * (W - 1) + 1 ≤ C)
    (hstep : 3 * y + 1 = 2 * x) (hy_nd3 : y % 3 ≠ 0)
    (hAx : TExact 2 dA rA A_x) (hBx : TExact 2 dB rB B_x)
    (hBpos : 0 < B_x) (hBwt : rB.length + 1 ≤ W - 1)
    (hBuncap : ∀ p ∈ rB, p.1 < C) (hgC : C ≤ g)
    (hx_eq : (x : ℤ) = A_x + (3 : ℤ) ^ (tnafTop 2 A_x + g) * B_x) :
    let aOut : ℤ := (2 * A_x - 1) / 3
    3 * aOut + 1 = 2 * A_x ∧
    aOut % 3 ≠ 0 ∧
    (y : ℤ) = aOut + (3 : ℤ) ^ (tnafTop 2 A_x + g - 1) * (2 * B_x) ∧
    tnafTop 2 aOut + 2 ≤ tnafTop 2 A_x + g - 1 ∧
    (∀ p ∈ (tnafEncode 2 C (2 * B_x)).2, p.1 < C) ∧
    B_x < 2 * B_x := by
  have hAnd := (tExact_props (by decide) hAx).2.1
  have hBnd := (tExact_props (by decide) hBx).2.1
  have hstep_z : 3 * (y : ℤ) + 1 = 2 * (x : ℤ) := by exact_mod_cast hstep
  have hg1 : 1 ≤ tnafTop 2 A_x + g := by omega
  have hpow1 : (3 : ℤ) ^ (tnafTop 2 A_x + g) = 3 * (3 : ℤ) ^ (tnafTop 2 A_x + g - 1) := by
    have : tnafTop 2 A_x + g = (tnafTop 2 A_x + g - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h3dvd : (3 : ℤ) ∣ (2 * A_x - 1) := by
    refine ⟨(y : ℤ) - (3 : ℤ) ^ (tnafTop 2 A_x + g - 1) * (2 * B_x), ?_⟩
    rw [hx_eq, hpow1] at hstep_z; linarith
  set aOut : ℤ := (2 * A_x - 1) / 3
  have haOut_eq : 3 * aOut + 1 = 2 * A_x := by
    have := Int.mul_ediv_cancel' h3dvd; change 3 * aOut = 2 * A_x - 1 at this; linarith
  have hy_eq : (y : ℤ) = aOut + (3 : ℤ) ^ (tnafTop 2 A_x + g - 1) * (2 * B_x) := by
    apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
    rw [hx_eq, hpow1] at hstep_z; linarith
  have haOut_nd : aOut % 3 ≠ 0 := by
    have hg2 : 1 ≤ tnafTop 2 A_x + g - 1 := by omega
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hg2
    rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at hy_eq
    omega
  -- Exact `tNAF_2` backward `v = 1` upper bound: `tnafTop 2 aOut ≤ tnafTop 2 A_x + 1`
  have hsh : tnafTop 2 aOut ≤ tnafTop 2 A_x + 1 := by
    have hA_hi := (tnaf_exact_magnitude_band (w := 2) (by decide) hAnd).2
    have ha_lo := (tnaf_exact_magnitude_band (w := 2) (by decide) haOut_nd).1
    have htri : 3 * aOut.natAbs ≤ 2 * A_x.natAbs + 1 := by
      have h1 := Int.natAbs_add_le (2 * A_x) (-1)
      have h2 : 2 * A_x + -1 = 3 * aOut := by linarith
      rw [h2, Int.natAbs_mul, Int.natAbs_mul] at h1; simpa using h1
    have h3L : 3 * 3 ^ tnafTop 2 aOut = 3 ^ (tnafTop 2 aOut + 1) := by rw [pow_succ']
    have h3R : 3 * 3 ^ (tnafTop 2 A_x + 2) = 3 ^ (tnafTop 2 A_x + 3) := by
      conv_rhs => rw [show tnafTop 2 A_x + 3 = (tnafTop 2 A_x + 2) + 1 by omega, pow_succ']
    have hlt : 3 ^ (tnafTop 2 aOut + 1) < 3 ^ (tnafTop 2 A_x + 3) := by omega
    by_contra hgt
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show tnafTop 2 A_x + 3 ≤ tnafTop 2 aOut + 1 by omega)
    omega
  have h2B_uncap : ∀ p ∈ (tnafEncode 2 C (2 * B_x)).2, p.1 < C := by
    have h2Bnd : (2 * B_x) % 3 ≠ 0 := by omega
    obtain ⟨d2B, r2B, h2B⟩ := tExact_tnafEncode_exists (w := 2) (by decide) h2Bnd
    rw [tExact_tnafEncode (C := C) (by decide) h2B]
    intro p hp
    obtain ⟨q, hqmem, rfl⟩ := List.mem_map.mp hp
    obtain ⟨U, V, hUnd, hVnd, hsplit⟩ := tExact_mem_split (w := 2) (by decide) h2B q hqmem
    have hqlt : q.1 < C := tnaf2_all_m_no_split (m := W - 1) (by omega) hCW hBx hBwt hBuncap hUnd hVnd hsplit
    exact lt_of_le_of_lt (Nat.min_le_left _ _) hqlt
  have hiso : tnafTop 2 aOut + 2 ≤ tnafTop 2 A_x + g - 1 := by omega
  exact ⟨haOut_eq, haOut_nd, hy_eq, hiso, h2B_uncap, by omega⟩

/-- **EXACT `w ≥ 3` TERNARY PHASE-TRANSITION BREAKDOWN (`∀ w ≥ 3, ∀ C ≥ w + 2, ∀ G ≥ 2w`)**:
Exact ternary dual of Wave 26's binary `w ≥ 4` breakdown!
1. **Weight-`3` No-Splitting Failure (`∀ w ≥ 3, ∀ C ≥ w + 2`)**:
   `Y₃ = -H + 3^{w+1} * (1 + 3^{C-1} * 1)` (`H = (3^w - 1)/2`) has `tnafWeight w Y₃ = 3` and
   ALL gaps `< C` (`[w + 1, C - 1]`), yet `2 * Y₃ = 1 + 3^w * (5 + 3^C * 2)` acquires gap `= C`!
2. **Weight-`4` Exact Full `G + (w - 1)` Stretch (`∀ w ≥ 3, ∀ G ≥ 2w`)**:
   With `c := if w % 2 = 1 then 0 else 3`, `A_lo = H + 3^w * (-((H + 3 + 3c)/2) + 3^w * 1)`,
   `Y₄ = A_lo + 3^{2w + G}` has `tnafWeight w Y₄ = 4` and max gap `= G`, yet `2 * Y₄` achieves
   the EXACT full stretch `G + (w - 1)`! -/
theorem tnaf_ge3_phase_transition_breakdown {w C G : ℕ} (hw : 3 ≤ w) (hC : w + 2 ≤ C) (hG : 2 * w ≤ G) :
    let H : ℤ := (((3 ^ w - 1) / 2 : ℕ) : ℤ)
    let c : ℤ := if w % 2 = 1 then 0 else 3
    let d1 : ℤ := H - c
    let m1 : ℤ := -((H + 3 + 3 * c) / 2)
    let Y₃ : ℤ := (-H) + (3 : ℤ) ^ (w + 1) * (1 + (3 : ℤ) ^ (C - 1) * 1)
    let Y₄ : ℤ := H + (3 : ℤ) ^ w * (m1 + (3 : ℤ) ^ w * (1 + (3 : ℤ) ^ G * 1))
    -- (1) Weight-3 uncapped (`< C`) splits to gap `= C`!
    (tnafWeight w Y₃ = 3 ∧
     tnafEncode w C Y₃ = (-H, [(w + 1, 1), (C - 1, 1)]) ∧
     tnafEncode w C (2 * Y₃) = (1, [(w, 5), (C, 2)])) ∧
    -- (2) Weight-4 max gap `= G` stretches to EXACT `G + (w - 1)`!
    (tnafWeight w Y₄ = 4 ∧
     tnafEncode w (G + w) Y₄ = (H, [(w, m1), (w, 1), (G, 1)]) ∧
     tnafEncode w (G + w) (2 * Y₄) = (-1, [(w + 1, d1), (G + (w - 1), 2)])) := by
  have hw1 : 1 ≤ w := by omega
  have h3w_ge27 : 27 ≤ 3 ^ w := le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) hw)
  have hodd3 : 3 ^ w % 2 = 1 := by rw [Nat.pow_mod]; simp
  have h3w_mod3 : 3 ^ w % 3 = 0 := by
    have : w = (w - 1) + 1 := by omega
    rw [this, pow_succ']; omega
  set Hn : ℕ := (3 ^ w - 1) / 2
  have h2Hn : 2 * Hn = 3 ^ w - 1 := by omega
  set H : ℤ := (Hn : ℤ)
  have hH_ge13 : 13 ≤ H := by dsimp only [H]; omega
  have h2H : 2 * H = (3 : ℤ) ^ w - 1 := by
    dsimp only [H]
    have h1 : 1 ≤ 3 ^ w := by omega
    zify [h1] at h2Hn; exact h2Hn
  have h3w_cast : ((3 ^ w : ℕ) : ℤ) = 2 * H + 1 := by
    have : (3 : ℤ) ^ w = ((3 ^ w : ℕ) : ℤ) := by push_cast; rfl
    linarith [h2H, this]
  have hH_mod3 : H % 3 = 1 := by dsimp only [H]; omega
  have hH_nd : H % 3 ≠ 0 := by omega
  have hnH_nd : (-H) % 3 ≠ 0 := by omega
  have hH_dig : tdig w H = H := tdig_eq_self_of_bounds (by rw [h3w_cast]; omega) (by rw [h3w_cast]; omega)
  have hnH_dig : tdig w (-H) = -H := tdig_eq_self_of_bounds (by rw [h3w_cast]; omega) (by rw [h3w_cast]; omega)
  have hd1_dig : tdig w (1 : ℤ) = 1 := tdig_eq_self_of_bounds (by rw [h3w_cast]; omega) (by rw [h3w_cast]; omega)
  have hdm1_dig : tdig w (-1 : ℤ) = -1 := tdig_eq_self_of_bounds (by rw [h3w_cast]; omega) (by rw [h3w_cast]; omega)
  have hd2_dig : tdig w (2 : ℤ) = 2 := tdig_eq_self_of_bounds (by rw [h3w_cast]; omega) (by rw [h3w_cast]; omega)
  have hd5_dig : tdig w (5 : ℤ) = 5 := tdig_eq_self_of_bounds (by rw [h3w_cast]; omega) (by rw [h3w_cast]; omega)
  -- Part 1: Weight 3
  set Y₃ : ℤ := (-H) + (3 : ℤ) ^ (w + 1) * (1 + (3 : ℤ) ^ (C - 1) * 1)
  have hexY₃ : TExact w (-H) [(w + 1, 1), (C - 1, 1)] Y₃ :=
    TExact.step (-H) 1 (w + 1) [(C - 1, 1)] _ hnH_dig hnH_nd (by omega)
      (TExact.step 1 1 (C - 1) [] 1 hd1_dig (by decide) (by omega) (TExact.single 1 hd1_dig (by decide)))
  have h2Y₃_eq : 2 * Y₃ = 1 + (3 : ℤ) ^ w * (5 + (3 : ℤ) ^ C * 2) := by
    have hpowC : (3 : ℤ) ^ (w + 1) * (3 : ℤ) ^ (C - 1) = (3 : ℤ) ^ w * (3 : ℤ) ^ C := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h3w1 : (3 : ℤ) ^ (w + 1) = 3 * (3 : ℤ) ^ w := by rw [pow_succ']
    dsimp only [Y₃]
    calc 2 * ((-H) + (3 : ℤ) ^ (w + 1) * (1 + (3 : ℤ) ^ (C - 1) * 1))
        = -(2 * H) + 2 * (3 : ℤ) ^ (w + 1) + 2 * ((3 : ℤ) ^ (w + 1) * (3 : ℤ) ^ (C - 1)) := by ring
      _ = -((3 : ℤ) ^ w - 1) + 2 * (3 * (3 : ℤ) ^ w) + 2 * ((3 : ℤ) ^ w * (3 : ℤ) ^ C) := by
          rw [h2H, hpowC, h3w1]
      _ = 1 + (3 : ℤ) ^ w * (5 + (3 : ℤ) ^ C * 2) := by ring
  have hex2Y₃ : TExact w 1 [(w, 5), (C, 2)] (2 * Y₃) := by
    rw [h2Y₃_eq]
    exact TExact.step 1 5 w [(C, 2)] _ hd1_dig (by decide) le_rfl
      (TExact.step 5 2 C [] 2 hd5_dig (by decide) (by omega) (TExact.single 2 hd2_dig (by decide)))
  -- Part 2: Weight 4
  set c : ℤ := if w % 2 = 1 then 0 else 3
  set d1 : ℤ := H - c
  set m1 : ℤ := -((H + 3 + 3 * c) / 2)
  have hH_par : H % 2 = if w % 2 = 1 then 1 else 0 := by
    have hmod4 : 3 ^ w % 4 = if w % 2 = 1 then 3 else 1 := by
      have h9 : ∀ r, 3 ^ (2 * r) % 4 = 1 := by
        intro r; rw [pow_mul, Nat.pow_mod]; simp
      by_cases hw_odd : w % 2 = 1
      · simp only [hw_odd, ↓reduceIte]
        have : w = 2 * (w / 2) + 1 := by omega
        rw [this, pow_succ, Nat.mul_mod, h9 (w / 2)]
      · simp only [hw_odd, ↓reduceIte]
        have : w = 2 * (w / 2) := by omega
        rw [this]; exact h9 (w / 2)
    dsimp only [H]
    by_cases hw_odd : w % 2 = 1 <;> simp only [hw_odd, ↓reduceIte] at hmod4 ⊢ <;> omega
  have h2m1 : 2 * m1 = -(H + 3 + 3 * c) := by
    dsimp only [m1, c]
    by_cases hw_odd : w % 2 = 1 <;> simp only [hw_odd, ↓reduceIte] at hH_par ⊢ <;> omega
  have hc_bounds : c = 0 ∨ c = 3 := by dsimp only [c]; split_ifs <;> [left; right] <;> rfl
  have hd1_nd : d1 % 3 ≠ 0 := by dsimp only [d1]; rcases hc_bounds with h | h <;> rw [h] <;> omega
  have hd1_dig' : tdig w d1 = d1 := by
    apply tdig_eq_self_of_bounds <;> (dsimp only [d1]; rw [h3w_cast]; rcases hc_bounds with h | h <;> rw [h] <;> omega)
  have hm1_nd : m1 % 3 ≠ 0 := by rcases hc_bounds with h | h <;> rw [h] at h2m1 <;> omega
  have hm1_dig : tdig w m1 = m1 := by
    apply tdig_eq_self_of_bounds <;> (rw [h3w_cast]; rcases hc_bounds with h | h <;> rw [h] at h2m1 <;> omega)
  set Y₄ : ℤ := H + (3 : ℤ) ^ w * (m1 + (3 : ℤ) ^ w * (1 + (3 : ℤ) ^ G * 1))
  have hexY₄ : TExact w H [(w, m1), (w, 1), (G, 1)] Y₄ :=
    TExact.step H m1 w [(w, 1), (G, 1)] _ hH_dig hH_nd le_rfl
      (TExact.step m1 1 w [(G, 1)] _ hm1_dig hm1_nd le_rfl
        (TExact.step 1 1 G [] 1 hd1_dig (by decide) (by omega) (TExact.single 1 hd1_dig (by decide))))
  have h2Y₄_eq : 2 * Y₄ = (-1) + (3 : ℤ) ^ (w + 1) * (d1 + (3 : ℤ) ^ (G + (w - 1)) * 2) := by
    have hpowG : (3 : ℤ) ^ w * ((3 : ℤ) ^ w * (3 : ℤ) ^ G) = (3 : ℤ) ^ (w + 1) * (3 : ℤ) ^ (G + (w - 1)) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have h3w1 : (3 : ℤ) ^ (w + 1) = 3 * (3 : ℤ) ^ w := by rw [pow_succ']
    dsimp only [Y₄, d1]
    calc 2 * (H + (3 : ℤ) ^ w * (m1 + (3 : ℤ) ^ w * (1 + (3 : ℤ) ^ G * 1)))
        = 2 * H + (3 : ℤ) ^ w * (2 * m1) + 2 * ((3 : ℤ) ^ w * (3 : ℤ) ^ w) +
            2 * ((3 : ℤ) ^ w * ((3 : ℤ) ^ w * (3 : ℤ) ^ G)) := by ring
      _ = ((3 : ℤ) ^ w - 1) + (3 : ℤ) ^ w * (-(H + 3 + 3 * c)) + 2 * ((3 : ℤ) ^ w * (2 * H + 1)) +
            2 * ((3 : ℤ) ^ (w + 1) * (3 : ℤ) ^ (G + (w - 1))) := by
          have h3w_sq : (3 : ℤ) ^ w * (3 : ℤ) ^ w = (3 : ℤ) ^ w * (2 * H + 1) := by
            have h : (3 : ℤ) ^ w = 2 * H + 1 := by linarith [h2H]
            conv_lhs => arg 2; rw [h]
          conv_lhs => rw [h2H, h2m1, hpowG, h3w_sq]
      _ = (-1) + (3 * (3 : ℤ) ^ w) * (H - c) + (3 : ℤ) ^ (w + 1) * ((3 : ℤ) ^ (G + (w - 1)) * 2) := by ring
      _ = (-1) + (3 : ℤ) ^ (w + 1) * ((H - c) + (3 : ℤ) ^ (G + (w - 1)) * 2) := by rw [← h3w1]; ring
  have hex2Y₄ : TExact w (-1) [(w + 1, d1), (G + (w - 1), 2)] (2 * Y₄) := by
    rw [h2Y₄_eq]
    exact TExact.step (-1) d1 (w + 1) [(G + (w - 1), 2)] _ hdm1_dig (by decide) (by omega)
      (TExact.step d1 2 (G + (w - 1)) [] 2 hd1_dig' hd1_nd (by omega) (TExact.single 2 hd2_dig (by decide)))
  have hY₃_wt := (tExact_props hw1 hexY₃).2.2.2.1
  have hY₃_enc := tExact_tnafEncode (C := C) hw1 hexY₃
  have h2Y₃_enc := tExact_tnafEncode (C := C) hw1 hex2Y₃
  have hY₄_wt := (tExact_props hw1 hexY₄).2.2.2.1
  have hY₄_enc := tExact_tnafEncode (C := G + w) hw1 hexY₄
  have h2Y₄_enc := tExact_tnafEncode (C := G + w) hw1 hex2Y₄
  simp only [List.map, Nat.min_eq_left (show w + 1 ≤ C by omega), Nat.min_eq_left (show C - 1 ≤ C by omega),
    Nat.min_eq_left (show w ≤ C by omega), Nat.min_self,
    Nat.min_eq_left (show w ≤ G + w by omega), Nat.min_eq_left (show G ≤ G + w by omega),
    Nat.min_eq_left (show w + 1 ≤ G + w by omega), Nat.min_eq_left (show G + (w - 1) ≤ G + w by omega)] at hY₃_enc h2Y₃_enc hY₄_enc h2Y₄_enc
  dsimp only
  exact ⟨⟨hY₃_wt, hY₃_enc, h2Y₃_enc⟩, ⟨hY₄_wt, hY₄_enc, h2Y₄_enc⟩⟩

end UniversalTernaryPhaseTransition

/-! ## §2. Universal Multi-Step Finite-Gap Isolation & All-Length (`∀ k ≥ 1`) Collatz Cycle Gap-Diameter & Zero-Baker Sparse-Cycle Exclusion Theorem -/

section AllLengthCycleGapDiameter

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

theorem wnafWeight_div2 {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hev : x % 2 = 0) :
    wnafWeight w (x / 2) = wnafWeight w x := by
  by_cases hx : x = 0
  · subst hx; simp [wnafWeight]
  · unfold wnafWeight
    have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hx1
    rw [show x.natAbs = f + 1 by omega]
    simp only [wnafWeightAux, hx, hev, ↓reduceIte]
    exact wnafWeightAux_eq hw le_rfl (by omega)

theorem wnafWeight_odd {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0) :
    wnafWeight w x = 1 + wnafWeight w (wquot w x) := by
  have hxne : x ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hxne
  have hq := wquot_natAbs_lt hw hodd
  unfold wnafWeight
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hx1
  rw [show x.natAbs = f + 1 by omega]
  simp only [wnafWeightAux, hxne, hodd, ↓reduceIte]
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
        · simp only [hev, ↓reduceIte]; exact congrArg (1 + ·) (ih (by omega) (by omega))
        · simp only [hev, ↓reduceIte]
          by_cases hq0 : wquot w x = 0
          · simp only [hq0, ↓reduceIte]
          · simp only [hq0, ↓reduceIte]
            have hq := wquot_natAbs_lt hw hev
            exact congrArg (w + ·) (ih (by omega) (by omega))

theorem wnafTop_zero (w : ℕ) : wnafTop w 0 = 0 := rfl

theorem wnafTop_div2 {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hne : x ≠ 0) (hev : x % 2 = 0) :
    wnafTop w x = 1 + wnafTop w (x / 2) := by
  unfold wnafTop
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hne
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hx1
  rw [show x.natAbs = f + 1 by omega]
  simp only [wnafTopAux, hne, hev, ↓reduceIte]
  exact congrArg (1 + ·) (wnafTopAux_eq hw (by omega) le_rfl)

theorem wnafTop_odd_zero {w : ℕ} {x : ℤ} (hodd : x % 2 ≠ 0) (hq0 : wquot w x = 0) :
    wnafTop w x = 0 := by
  have hxne : x ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
  unfold wnafTop
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hxne
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hx1
  rw [show x.natAbs = f + 1 by omega]
  simp [wnafTopAux, hxne, hodd, hq0]

theorem wnafTop_odd_pos {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0) (hqne : wquot w x ≠ 0) :
    wnafTop w x = w + wnafTop w (wquot w x) := by
  have hxne : x ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
  have hq := wquot_natAbs_lt hw hodd
  unfold wnafTop
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hxne
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hx1
  rw [show x.natAbs = f + 1 by omega]
  simp only [wnafTopAux, hxne, hodd, hqne, ↓reduceIte]
  exact congrArg (w + ·) (wnafTopAux_eq hw (by omega) le_rfl)

theorem wnaf_mul_two_pow {w : ℕ} (hw : 2 ≤ w) :
    ∀ (k : ℕ) {B : ℤ}, B ≠ 0 →
      wnafWeight w ((2 : ℤ) ^ k * B) = wnafWeight w B ∧
      wnafTop w ((2 : ℤ) ^ k * B) = k + wnafTop w B := by
  intro k; induction k with
  | zero => intro B _; simp
  | succ k ih =>
    intro B hB
    have hmul_ne : (2 : ℤ) ^ (k + 1) * B ≠ 0 := mul_ne_zero (by positivity) hB
    have hev : ((2 : ℤ) ^ (k + 1) * B) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
    have hdiv : ((2 : ℤ) ^ (k + 1) * B) / 2 = (2 : ℤ) ^ k * B := by
      rw [pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
    obtain ⟨hwt, htop⟩ := ih hB
    refine ⟨?_, ?_⟩
    · rw [← wnafWeight_div2 hw hev, hdiv, hwt]
    · rw [wnafTop_div2 hw hmul_ne hev, hdiv, htop]; omega

theorem wnaf_isolation {w : ℕ} (hw : 2 ≤ w) :
    ∀ {A B : ℤ} {g : ℕ}, A ≠ 0 → B ≠ 0 → wnafTop w A + w ≤ g →
      A + (2 : ℤ) ^ g * B ≠ 0 ∧
      wnafWeight w (A + (2 : ℤ) ^ g * B) = wnafWeight w A + wnafWeight w B ∧
      wnafTop w (A + (2 : ℤ) ^ g * B) = g + wnafTop w B := by
  have hall : ∀ (n : ℕ) (A B : ℤ) (g : ℕ), A.natAbs ≤ n →
      A ≠ 0 → B ≠ 0 → wnafTop w A + w ≤ g →
      A + (2 : ℤ) ^ g * B ≠ 0 ∧
      wnafWeight w (A + (2 : ℤ) ^ g * B) = wnafWeight w A + wnafWeight w B ∧
      wnafTop w (A + (2 : ℤ) ^ g * B) = g + wnafTop w B := by
    intro n; induction n with
    | zero => intro A _ _ hle hA; omega
    | succ n ih =>
      intro A B g hle hAne hBne hgap
      by_cases hev : A % 2 = 0
      · have hAtop := wnafTop_div2 hw hAne hev
        have hg1 : 1 ≤ g := by omega
        obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le hg1
        have hsum_ev : (A + (2 : ℤ) ^ (1 + g') * B) % 2 = 0 := by
          rw [show 1 + g' = g' + 1 by omega, pow_succ', mul_assoc]; omega
        have hdiv : (A + (2 : ℤ) ^ (1 + g') * B) / 2 = A / 2 + (2 : ℤ) ^ g' * B := by
          have hA2 : 2 * (A / 2) = A := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hev)
          have h1 : A + (2 : ℤ) ^ (1 + g') * B = 2 * (A / 2 + (2 : ℤ) ^ g' * B) := by
            rw [show 1 + g' = g' + 1 by omega, pow_succ']; linarith
          rw [h1, Int.mul_ediv_cancel_left _ (by decide)]
        have hAd_ne : A / 2 ≠ 0 := by omega
        obtain ⟨hne', hwt', htop'⟩ := ih (A / 2) B g' (by omega) hAd_ne hBne (by omega)
        have hne : A + (2 : ℤ) ^ (1 + g') * B ≠ 0 := by intro h0; rw [h0] at hdiv; simp at hdiv; exact hne' hdiv.symm
        refine ⟨hne, ?_, ?_⟩
        · rw [← wnafWeight_div2 hw hsum_ev, hdiv, hwt', wnafWeight_div2 hw hev]
        · rw [wnafTop_div2 hw hne hsum_ev, hdiv, htop']; omega
      · have hpow : (2 : ℤ) ^ g = ((2 ^ w : ℕ) : ℤ) * (2 : ℤ) ^ (g - w) := by
          have : ((2 ^ w : ℕ) : ℤ) = (2 : ℤ) ^ w := by push_cast; rfl
          rw [this, ← pow_add, show w + (g - w) = g by omega]
        have hsum_odd : (A + (2 : ℤ) ^ g * B) % 2 ≠ 0 := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        have hne : A + (2 : ℤ) ^ g * B ≠ 0 := by intro h0; rw [h0] at hsum_odd; simp at hsum_odd
        have hq : wquot w (A + (2 : ℤ) ^ g * B) = wquot w A + (2 : ℤ) ^ (g - w) * B := by
          rw [hpow, mul_assoc, wquot_add_mul]
        by_cases hqA : wquot w A = 0
        · have hqeq : wquot w (A + (2 : ℤ) ^ g * B) = (2 : ℤ) ^ (g - w) * B := by rw [hq, hqA, zero_add]
          have hqne : wquot w (A + (2 : ℤ) ^ g * B) ≠ 0 := by rw [hqeq]; exact mul_ne_zero (by positivity) hBne
          obtain ⟨hwtB, htopB⟩ := wnaf_mul_two_pow hw (g - w) hBne
          refine ⟨hne, ?_, ?_⟩
          · rw [wnafWeight_odd hw hsum_odd, hqeq, hwtB, wnafWeight_odd hw hev, hqA, wnafWeight_zero]
          · rw [wnafTop_odd_pos hw hsum_odd hqne, hqeq, htopB]; omega
        · have hqlt := wquot_natAbs_lt hw hev
          have hAtop := wnafTop_odd_pos hw hev hqA
          obtain ⟨hqne', hwt', htop'⟩ := ih (wquot w A) B (g - w) (by omega) hqA hBne (by omega)
          have hqne : wquot w (A + (2 : ℤ) ^ g * B) ≠ 0 := by rwa [hq]
          refine ⟨hne, ?_, ?_⟩
          · rw [wnafWeight_odd hw hsum_odd, hq, hwt', wnafWeight_odd hw hev]; omega
          · rw [wnafTop_odd_pos hw hsum_odd hqne, hq, htop']; omega
  intro A B g hA hB hgap
  exact hall A.natAbs A B g le_rfl hA hB hgap

inductive WExact (w : ℕ) : ℤ → List (ℕ × ℤ) → ℤ → Prop where
  | single (d₀ : ℤ) (hd : wdig w d₀ = d₀) (hodd : d₀ % 2 ≠ 0) :
      WExact w d₀ [] d₀
  | step (d₀ d₁ : ℤ) (g : ℕ) (rest : List (ℕ × ℤ)) (y : ℤ)
      (hd : wdig w d₀ = d₀) (hodd : d₀ % 2 ≠ 0) (hgr : w ≤ g)
      (hy : WExact w d₁ rest y) :
      WExact w d₀ ((g, d₁) :: rest) (d₀ + (2 : ℤ) ^ g * y)

theorem wExact_props {w : ℕ} (hw : 2 ≤ w) :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}, WExact w d₀ rest x →
      x ≠ 0 ∧ x % 2 ≠ 0 ∧ wdig w x = d₀ ∧ wnafWeight w x = rest.length + 1 ∧
      (∀ p ∈ rest, w ≤ p.1) ∧ wnafTop w x = (rest.map Prod.fst).sum := by
  intro d₀ rest x h
  induction h with
  | single d₀ hd hodd =>
    have hne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
    have hq0 : wquot w d₀ = 0 := wquot_of_wdig_eq w hd
    refine ⟨hne, hodd, hd, ?_, by simp, ?_⟩
    · rw [wnafWeight_odd hw hodd, hq0, wnafWeight_zero]; simp
    · exact wnafTop_odd_zero hodd hq0
  | step d₀ d₁ g rest y hd hodd hgr hy ih =>
    obtain ⟨hyne, _, _, hywt, hyge, hytop⟩ := ih
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
    have hdtop : wnafTop w d₀ = 0 := wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd)
    have hiso := wnaf_isolation hw hdne hyne (g := g) (by omega)
    have hpow : (2 : ℤ) ^ g = ((2 ^ w : ℕ) : ℤ) * (2 : ℤ) ^ (g - w) := by
      have : ((2 ^ w : ℕ) : ℤ) = (2 : ℤ) ^ w := by push_cast; rfl
      rw [this, ← pow_add, show w + (g - w) = g by omega]
    have hxodd : (d₀ + (2 : ℤ) ^ g * y) % 2 ≠ 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
    have hxdig : wdig w (d₀ + (2 : ℤ) ^ g * y) = d₀ := by rw [hpow, mul_assoc, wdig_add_mul, hd]
    have hdwt : wnafWeight w d₀ = 1 := by rw [wnafWeight_odd hw hodd, wquot_of_wdig_eq w hd, wnafWeight_zero]
    refine ⟨hiso.1, hxodd, hxdig, ?_, ?_, ?_⟩
    · rw [hiso.2.1, hdwt, hywt]; simp; omega
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hmem; exact hgr; exact hyge p hmem
    · rw [hiso.2.2, hytop]; simp

theorem wExact_exists {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hodd : x % 2 ≠ 0) :
    ∃ d₀ rest, WExact w d₀ rest x := by
  have hall : ∀ (n : ℕ) (x : ℤ), x.natAbs ≤ n → x % 2 ≠ 0 → ∃ d₀ rest, WExact w d₀ rest x := by
    intro n; induction n with
    | zero => intro x hle hodd; have : x = 0 := by omega
              subst this; simp at hodd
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

theorem wExact_mem_split {w : ℕ} (hw : 2 ≤ w) :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}, WExact w d₀ rest x →
      ∀ q ∈ rest, ∃ U V : ℤ,
        U % 2 ≠ 0 ∧ V % 2 ≠ 0 ∧ x = U + (2 : ℤ) ^ (wnafTop w U + q.1) * V := by
  intro d₀ rest x hA
  induction hA with
  | single _ _ _ => intro q hq; simp at hq
  | step d₀ d₁ g rest y hd hodd hgr hy ih =>
    intro q hq
    obtain ⟨_, hyodd, _, _, _, _⟩ := wExact_props hw hy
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
      have htop0 : wnafTop w d₀ = 0 := wnafTop_odd_zero hodd₀ (wquot_of_wdig_eq w hd)
      obtain ⟨_, _, _, _, hdabs⟩ := wdig_odd_props hw hodd₀
      rw [hd] at hdabs; rw [htop0, zero_add]
      refine ⟨?_, ?_⟩
      · have h1 : 1 ≤ d₀.natAbs := Int.natAbs_pos.mpr hdne
        have : (2 ^ w - 1) * 1 ≤ (2 ^ w - 1) * d₀.natAbs := Nat.mul_le_mul_left _ h1
        omega
      · have hle : d₀.natAbs ≤ 2 ^ (w - 1) - 1 := by omega
        have := Nat.mul_le_mul_left (2 ^ w - 1) hle
        rw [Nat.mul_comm (2 ^ w - 1) (2 ^ (w - 1) - 1)] at this; exact this
    | step d₀ d₁ g rest y hd hodd₀ hgr hy ih =>
      obtain ⟨hyne, _, _, _, _, _⟩ := wExact_props hw hy
      have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd₀; simp at hodd₀
      have hdtop : wnafTop w d₀ = 0 := wnafTop_odd_zero hodd₀ (wquot_of_wdig_eq w hd)
      have htop_eq : wnafTop w (d₀ + (2 : ℤ) ^ g * y) = g + wnafTop w y :=
        (wnaf_isolation hw hdne hyne (g := g) (by omega)).2.2
      rw [htop_eq]
      obtain ⟨hlo_y, hhi_y⟩ := ih
      obtain ⟨_, _, _, _, hdabs⟩ := wdig_odd_props hw hodd₀
      rw [hd] at hdabs
      set ty := wnafTop w y
      have hpow_g : 2 ^ w ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) hgr
      have htri_hi : (d₀ + (2 : ℤ) ^ g * y).natAbs ≤ d₀.natAbs + 2 ^ g * y.natAbs := by
        have := Int.natAbs_add_le d₀ ((2 : ℤ) ^ g * y)
        rw [Int.natAbs_mul, Int.natAbs_pow] at this; exact this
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
  obtain ⟨d₀, rest, hx⟩ := wExact_exists hw hodd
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

/-- Sharp 1-step `w`-NAF Syracuse gap-shrinkage constant (`2` for `w = 2`; `w + 1` for `w ≥ 3`). -/
def syrShrink (w : ℕ) : ℕ := if w = 2 then 2 else w + 1

/-- **UNIVERSAL 1-STEP `w`-NAF SYRACUSE GAP-SHRINKAGE BOUND (`∀ w ≥ 2`, ALL ODD `A, bOut ∈ ℤ`)**:
Whenever `2^v * bOut = 3 * A + 1` with `A, bOut` odd and `v ≥ 1`:
`wnafTop w bOut + v ≤ wnafTop w A + syrShrink w` (`+2` for `w = 2`, `+4` for `w = 3`, `+(w + 1)` for `w ≥ 4`)! -/
theorem wnaf_syr_step_shrinkage_le {w v : ℕ} (hw : 2 ≤ w) (hv : 1 ≤ v)
    {A bOut : ℤ} (hAodd : A % 2 ≠ 0) (hbodd : bOut % 2 ≠ 0)
    (hstep : ((2 ^ v : ℕ) : ℤ) * bOut = 3 * A + 1) :
    wnafTop w bOut + v ≤ wnafTop w A + syrShrink w := by
  have habs : 2 ^ v * bOut.natAbs = (3 * A + 1).natAbs := by
    have h1 : (((2 ^ v : ℕ) : ℤ) * bOut).natAbs = 2 ^ v * bOut.natAbs := by rw [Int.natAbs_mul]; rfl
    rw [← h1, hstep]
  have htri : (3 * A + 1).natAbs ≤ 3 * A.natAbs + 1 := by
    have := Int.natAbs_add_le (3 * A) 1
    rw [Int.natAbs_mul] at this; simpa using this
  have hA_hi := (wnaf_exact_magnitude_band hw hAodd).2
  have hb_lo := (wnaf_exact_magnitude_band hw hbodd).1
  have hmul_lo := Nat.mul_le_mul_left (2 ^ v) hb_lo
  have hcomm : 2 ^ v * ((2 ^ w - 1) * bOut.natAbs) = (2 ^ w - 1) * (2 ^ v * bOut.natAbs) := by ring
  rw [Nat.mul_add, hcomm, habs] at hmul_lo
  have hpowL : 2 ^ v * 2 ^ (wnafTop w bOut + w - 1) = 2 ^ (wnafTop w bOut + v + w - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpowL] at hmul_lo
  by_cases hw2 : w = 2
  · subst hw2
    simp only [syrShrink, ↓reduceIte]
    change 3 * A.natAbs ≤ 1 * (2 ^ (wnafTop 2 A + 2) - 1) at hA_hi
    change 2 ^ (wnafTop 2 bOut + v + 1) + 2 ^ v * 1 ≤ 3 * (3 * A + 1).natAbs at hmul_lo
    have hpowR : 4 * 2 ^ (wnafTop 2 A + 2) = 2 ^ (wnafTop 2 A + 4) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
    have h1 : 1 ≤ 2 ^ (wnafTop 2 A + 2) := Nat.one_le_pow _ 2 (by decide)
    have hv2 : 2 ≤ 2 ^ v := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv)
    have hlt : 2 ^ (wnafTop 2 bOut + v + 1) < 2 ^ (wnafTop 2 A + 4) := by omega
    by_contra hgt
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show wnafTop 2 A + 4 ≤ wnafTop 2 bOut + v + 1 by omega)
    omega
  · have hw3 : 3 ≤ w := by omega
    simp only [syrShrink, hw2, ↓reduceIte]
    have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_w_eq hw
    have hHge4 : 4 ≤ 2 ^ (w - 1) := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    have hTge8 : 8 ≤ 2 ^ (wnafTop w A + w) := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    have hpowR : 4 * 2 ^ (w - 1) * 2 ^ (wnafTop w A + w) = 2 ^ (wnafTop w A + 2 * w + 1) := by
      have h1 : 4 * 2 ^ (w - 1) = 2 ^ (w + 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
      rw [h1, ← pow_add]; congr 1; omega
    have hlt : 2 ^ (wnafTop w bOut + v + w - 1) < 2 ^ (wnafTop w A + 2 * w + 1) := by
      have hmid : (2 ^ w - 1) * (3 * A + 1).natAbs ≤
          3 * ((2 ^ (w - 1) - 1) * (2 ^ (wnafTop w A + w) - 1)) + (2 ^ w - 1) := by
        have h1 := Nat.mul_le_mul_left (2 ^ w - 1) htri
        have h2 : (2 ^ w - 1) * (3 * A.natAbs + 1) = 3 * ((2 ^ w - 1) * A.natAbs) + (2 ^ w - 1) := by ring
        have h3 := Nat.mul_le_mul_left 3 hA_hi
        omega
      have hstrict : 3 * ((2 ^ (w - 1) - 1) * (2 ^ (wnafTop w A + w) - 1)) + (2 ^ w - 1) <
          4 * 2 ^ (w - 1) * 2 ^ (wnafTop w A + w) := by
        zify [show 1 ≤ 2 ^ w by omega, show 1 ≤ 2 ^ (w - 1) by omega, show 1 ≤ 2 ^ (wnafTop w A + w) by omega] at h2w hHge4 hTge8 ⊢
        nlinarith only [h2w, hHge4, hTge8]
      omega
    by_contra hgt
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show wnafTop w A + 2 * w + 1 ≤ wnafTop w bOut + v + w - 1 by omega)
    omega

/-- Odd-integer `k`-step Syracuse orbit chain over `ℤ` (covers BOTH positive and negative cycles!). -/
def SyrChain (x : ℕ → ℤ) (v : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ j ≤ k, x j % 2 ≠ 0) ∧
  (∀ j < k, 1 ≤ v j ∧ ((2 ^ v j : ℕ) : ℤ) * x (j + 1) = 3 * x j + 1)

/-- Recursive lower-chunk Syracuse orbit over `ℤ` (strictly independent of any isolated top chunk!). -/
def lowerOrbit (A₀ : ℤ) : ℕ → ℤ
  | 0 => A₀
  | j + 1 =>
    let a := lowerOrbit A₀ j
    (3 * a + 1) / ((2 ^ twoVal (3 * a + 1).natAbs : ℕ) : ℤ)

/-- Cumulative `2`-adic shift of the independent lower-chunk Syracuse orbit. -/
def lowerShift (A₀ : ℤ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => lowerShift A₀ j + twoVal (3 * lowerOrbit A₀ j + 1).natAbs

private theorem lowerOrbit_step (A₀ : ℤ) (j : ℕ) (hodd : lowerOrbit A₀ j % 2 ≠ 0) :
    let vA := twoVal (3 * lowerOrbit A₀ j + 1).natAbs
    1 ≤ vA ∧
    ((2 ^ vA : ℕ) : ℤ) * lowerOrbit A₀ (j + 1) = 3 * lowerOrbit A₀ j + 1 ∧
    lowerOrbit A₀ (j + 1) % 2 ≠ 0 := by
  set a := lowerOrbit A₀ j
  have h3a1_ne : 3 * a + 1 ≠ 0 := by omega
  have hpos : 0 < (3 * a + 1).natAbs := Int.natAbs_pos.mpr h3a1_ne
  obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos hpos
  set vA := twoVal (3 * a + 1).natAbs
  have hvA1 : 1 ≤ vA := by
    by_contra h0
    have hv0 : vA = 0 := by omega
    rw [hv0, pow_zero, one_mul] at hpm
    have hev : (3 * a + 1).natAbs % 2 = 0 := by omega
    omega
  have hdvd : ((2 ^ vA : ℕ) : ℤ) ∣ (3 * a + 1) :=
    Int.natCast_dvd.mpr ⟨stripTwos (3 * a + 1).natAbs, hpm.symm⟩
  have hmul : ((2 ^ vA : ℕ) : ℤ) * lowerOrbit A₀ (j + 1) = 3 * a + 1 := Int.mul_ediv_cancel' hdvd
  have hnext_odd : lowerOrbit A₀ (j + 1) % 2 ≠ 0 := by
    have habs : 2 ^ vA * (lowerOrbit A₀ (j + 1)).natAbs = (3 * a + 1).natAbs := by
      have h1 : (((2 ^ vA : ℕ) : ℤ) * lowerOrbit A₀ (j + 1)).natAbs = 2 ^ vA * (lowerOrbit A₀ (j + 1)).natAbs := by
        rw [Int.natAbs_mul]; rfl
      rw [← h1, hmul]
    have heq : (lowerOrbit A₀ (j + 1)).natAbs = stripTwos (3 * a + 1).natAbs :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (habs.trans hpm.symm)
    omega
  exact ⟨hvA1, hmul, hnext_odd⟩

/-- **UNIVERSAL `k`-STEP CONCRETE FINITE-GAP ISOLATION & `3^k` TOP-CHUNK GEOMETRIC GROWTH (`∀ w ≥ 2, ∀ k ≥ 1`)**:
Whenever an odd integer `x 0 = A₀ + 2^{wnafTop w A₀ + g₀} * B₀` (`A₀, B₀` odd) starts a `k`-step
Syracuse chain with initial gap `g₀ ≥ syrShrink w * k + w`, EVERY step `j ≤ k` satisfies:
1. Independent lower-chunk evolution `A j = lowerOrbit A₀ j` (`SyrChain (lowerOrbit A₀) v k`),
2. Cumulative shift bound `wnafTop w (A j) + lowerShift A₀ j ≤ wnafTop w A₀ + syrShrink w * j`,
3. Strict surviving isolation `wnafTop w (A j) + w ≤ wnafTop w A₀ + g₀ - lowerShift A₀ j`,
4. Exact isolated decomposition `x j = A j + 2^{t₀ + g₀ - V_j} * (3^j * B₀)` with additive weight
   `wnafWeight w (x j) = wnafWeight w (A j) + wnafWeight w (3^j * B₀)`! -/
theorem wnaf_k_step_finite_gap_isolation {w k g₀ : ℕ} {x : ℕ → ℤ} {v : ℕ → ℕ} {A₀ B₀ : ℤ}
    (hw : 2 ≤ w) (hchain : SyrChain x v k)
    (hA0odd : A₀ % 2 ≠ 0) (hB0odd : B₀ % 2 ≠ 0)
    (hg0 : syrShrink w * k + w ≤ g₀)
    (hx0 : x 0 = A₀ + (2 : ℤ) ^ (wnafTop w A₀ + g₀) * B₀) :
    ∀ j ≤ k,
      lowerOrbit A₀ j % 2 ≠ 0 ∧
      wnafTop w (lowerOrbit A₀ j) + lowerShift A₀ j ≤ wnafTop w A₀ + syrShrink w * j ∧
      lowerShift A₀ j < wnafTop w A₀ + g₀ ∧
      wnafTop w (lowerOrbit A₀ j) + w ≤ wnafTop w A₀ + g₀ - lowerShift A₀ j ∧
      x j = lowerOrbit A₀ j + (2 : ℤ) ^ (wnafTop w A₀ + g₀ - lowerShift A₀ j) * ((3 : ℤ) ^ j * B₀) ∧
      wnafWeight w (x j) = wnafWeight w (lowerOrbit A₀ j) + wnafWeight w ((3 : ℤ) ^ j * B₀) ∧
      (j < k → v j = twoVal (3 * lowerOrbit A₀ j + 1).natAbs) := by
  have hA0ne : A₀ ≠ 0 := by intro h0; rw [h0] at hA0odd; simp at hA0odd
  have hB0ne : B₀ ≠ 0 := by intro h0; rw [h0] at hB0odd; simp at hB0odd
  -- Prove by induction on `j` (handling `j < k → v j = ...` directly via the next-step match!)
  have hmain : ∀ j ≤ k,
      lowerOrbit A₀ j % 2 ≠ 0 ∧
      wnafTop w (lowerOrbit A₀ j) + lowerShift A₀ j ≤ wnafTop w A₀ + syrShrink w * j ∧
      lowerShift A₀ j < wnafTop w A₀ + g₀ ∧
      wnafTop w (lowerOrbit A₀ j) + w ≤ wnafTop w A₀ + g₀ - lowerShift A₀ j ∧
      x j = lowerOrbit A₀ j + (2 : ℤ) ^ (wnafTop w A₀ + g₀ - lowerShift A₀ j) * ((3 : ℤ) ^ j * B₀) := by
    intro j; induction j with
    | zero =>
      intro _
      simp only [lowerOrbit, lowerShift, Nat.mul_zero, add_zero, Nat.sub_zero, pow_zero, one_mul]
      exact ⟨hA0odd, le_rfl, by omega, by omega, hx0⟩
    | succ j ih =>
      intro hjk
      obtain ⟨hAj_odd, hAj_sh, hVj_lt, hAj_iso, hxj_eq⟩ := ih (by omega)
      obtain ⟨hvA1, hA_step, hAj1_odd⟩ := lowerOrbit_step A₀ j hAj_odd
      set vA := twoVal (3 * lowerOrbit A₀ j + 1).natAbs
      have hsh1 := wnaf_syr_step_shrinkage_le hw hvA1 hAj_odd hAj1_odd hA_step
      have hsh_next : wnafTop w (lowerOrbit A₀ (j + 1)) + lowerShift A₀ (j + 1) ≤
          wnafTop w A₀ + syrShrink w * (j + 1) := by
        change wnafTop w (lowerOrbit A₀ (j + 1)) + (lowerShift A₀ j + vA) ≤ _
        rw [Nat.mul_succ]; omega
      have hVj1_lt : lowerShift A₀ (j + 1) < wnafTop w A₀ + g₀ := by
        have : syrShrink w * (j + 1) ≤ syrShrink w * k := Nat.mul_le_mul_left _ hjk
        omega
      have hAj1_iso : wnafTop w (lowerOrbit A₀ (j + 1)) + w ≤ wnafTop w A₀ + g₀ - lowerShift A₀ (j + 1) := by
        have : syrShrink w * (j + 1) ≤ syrShrink w * k := Nat.mul_le_mul_left _ hjk
        omega
      have hvA_lt_rem : vA < wnafTop w A₀ + g₀ - lowerShift A₀ j := by
        change lowerShift A₀ j + vA < wnafTop w A₀ + g₀ at hVj1_lt; omega
      set rhs : ℤ := lowerOrbit A₀ (j + 1) +
        (2 : ℤ) ^ (wnafTop w A₀ + g₀ - lowerShift A₀ (j + 1)) * ((3 : ℤ) ^ (j + 1) * B₀)
      have h3xj1 : 3 * x j + 1 = ((2 ^ vA : ℕ) : ℤ) * rhs := by
        have hexp : ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (wnafTop w A₀ + g₀ - lowerShift A₀ (j + 1)) =
            (2 : ℤ) ^ (wnafTop w A₀ + g₀ - lowerShift A₀ j) := by
          have hcast : ((2 ^ vA : ℕ) : ℤ) = (2 : ℤ) ^ vA := by push_cast; rfl
          rw [hcast, ← pow_add]
          congr 1; change vA + (wnafTop w A₀ + g₀ - (lowerShift A₀ j + vA)) = _; omega
        dsimp only [rhs]
        calc 3 * x j + 1
            = (3 * lowerOrbit A₀ j + 1) + (2 : ℤ) ^ (wnafTop w A₀ + g₀ - lowerShift A₀ j) * (3 * ((3 : ℤ) ^ j * B₀)) := by
                rw [hxj_eq]; ring
          _ = ((2 ^ vA : ℕ) : ℤ) * lowerOrbit A₀ (j + 1) +
                ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (wnafTop w A₀ + g₀ - lowerShift A₀ (j + 1)) * ((3 : ℤ) ^ (j + 1) * B₀) := by
                rw [← hA_step, ← hexp, pow_succ']; ring
          _ = ((2 ^ vA : ℕ) : ℤ) * (lowerOrbit A₀ (j + 1) +
                (2 : ℤ) ^ (wnafTop w A₀ + g₀ - lowerShift A₀ (j + 1)) * ((3 : ℤ) ^ (j + 1) * B₀)) := by ring
      have hrhs_odd : rhs % 2 ≠ 0 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ wnafTop w A₀ + g₀ - lowerShift A₀ (j + 1) by omega)
        dsimp only [rhs]; rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
      obtain ⟨_, hx_step⟩ := hchain.2 j (by omega)
      have hx_next_odd : x (j + 1) % 2 ≠ 0 := hchain.1 (j + 1) hjk
      have hstep_eq : ((2 ^ v j : ℕ) : ℤ) * x (j + 1) = ((2 ^ vA : ℕ) : ℤ) * rhs := by rw [hx_step, h3xj1]
      have hv_eq : v j = vA := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show v j + 1 ≤ vA by omega)
          have h2eq : x (j + 1) = (2 : ℤ) ^ (1 + d) * rhs := by
            apply mul_left_cancel₀ (show ((2 ^ v j : ℕ) : ℤ) ≠ 0 by positivity)
            have hpow : ((2 ^ vA : ℕ) : ℤ) = ((2 ^ v j : ℕ) : ℤ) * (2 : ℤ) ^ (1 + d) := by
              rw [hd, show v j + 1 + d = v j + (1 + d) by omega, pow_add]; push_cast; rfl
            rw [hstep_eq, hpow]; ring
          rw [show 1 + d = d + 1 by omega, pow_succ', mul_assoc] at h2eq; omega
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show vA + 1 ≤ v j by omega)
          have h2eq : rhs = (2 : ℤ) ^ (1 + d) * x (j + 1) := by
            apply mul_left_cancel₀ (show ((2 ^ vA : ℕ) : ℤ) ≠ 0 by positivity)
            have hpow : ((2 ^ v j : ℕ) : ℤ) = ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (1 + d) := by
              rw [hd, show vA + 1 + d = vA + (1 + d) by omega, pow_add]; push_cast; rfl
            rw [← hstep_eq, hpow]; ring
          rw [show 1 + d = d + 1 by omega, pow_succ', mul_assoc] at h2eq; omega
      have hxj1_eq : x (j + 1) = rhs := by
        apply mul_left_cancel₀ (show ((2 ^ vA : ℕ) : ℤ) ≠ 0 by positivity)
        rw [hv_eq] at hstep_eq; exact hstep_eq
      exact ⟨hAj1_odd, hsh_next, hVj1_lt, hAj1_iso, hxj1_eq⟩
  intro j hjk
  obtain ⟨hAj_odd, hAj_sh, hVj_lt, hAj_iso, hxj_eq⟩ := hmain j hjk
  have hAj_ne : lowerOrbit A₀ j ≠ 0 := by intro h0; rw [h0] at hAj_odd; simp at hAj_odd
  have h3B_ne : (3 : ℤ) ^ j * B₀ ≠ 0 := mul_ne_zero (by positivity) hB0ne
  have hwt_eq : wnafWeight w (x j) = wnafWeight w (lowerOrbit A₀ j) + wnafWeight w ((3 : ℤ) ^ j * B₀) := by
    rw [hxj_eq]
    exact (wnaf_isolation hw hAj_ne h3B_ne hAj_iso).2.1
  refine ⟨hAj_odd, hAj_sh, hVj_lt, hAj_iso, hxj_eq, hwt_eq, ?_⟩
  intro hjk_lt
  obtain ⟨_, _, _, _, hxj1_eq⟩ := hmain (j + 1) (by omega)
  obtain ⟨hvA1, hA_step, _⟩ := lowerOrbit_step A₀ j hAj_odd
  set vA := twoVal (3 * lowerOrbit A₀ j + 1).natAbs
  obtain ⟨_, hx_step⟩ := hchain.2 j hjk_lt
  have hVj1_lt := (hmain (j + 1) (by omega)).2.2.1
  have hexp : ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (wnafTop w A₀ + g₀ - lowerShift A₀ (j + 1)) =
      (2 : ℤ) ^ (wnafTop w A₀ + g₀ - lowerShift A₀ j) := by
    have hcast : ((2 ^ vA : ℕ) : ℤ) = (2 : ℤ) ^ vA := by push_cast; rfl
    rw [hcast, ← pow_add]; congr 1
    change vA + (wnafTop w A₀ + g₀ - (lowerShift A₀ j + vA)) = _
    change lowerShift A₀ j + vA < wnafTop w A₀ + g₀ at hVj1_lt; omega
  have h3xj1 : 3 * x j + 1 = ((2 ^ vA : ℕ) : ℤ) * x (j + 1) := by
    rw [hxj1_eq]
    calc 3 * x j + 1
        = (3 * lowerOrbit A₀ j + 1) + (2 : ℤ) ^ (wnafTop w A₀ + g₀ - lowerShift A₀ j) * (3 * ((3 : ℤ) ^ j * B₀)) := by
            rw [hxj_eq]; ring
      _ = ((2 ^ vA : ℕ) : ℤ) * lowerOrbit A₀ (j + 1) +
            ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (wnafTop w A₀ + g₀ - lowerShift A₀ (j + 1)) * ((3 : ℤ) ^ (j + 1) * B₀) := by
            rw [← hA_step, ← hexp, pow_succ']; ring
      _ = ((2 ^ vA : ℕ) : ℤ) * (lowerOrbit A₀ (j + 1) +
            (2 : ℤ) ^ (wnafTop w A₀ + g₀ - lowerShift A₀ (j + 1)) * ((3 : ℤ) ^ (j + 1) * B₀)) := by ring
  have hxj1_ne : x (j + 1) ≠ 0 := by
    have := hchain.1 (j + 1) (by omega); intro h0; rw [h0] at this; simp at this
  have hpow_eq : ((2 ^ v j : ℕ) : ℤ) = ((2 ^ vA : ℕ) : ℤ) :=
    mul_right_cancel₀ hxj1_ne (by rw [hx_step, h3xj1])
  have hpow_nat : 2 ^ v j = 2 ^ vA := by exact_mod_cast hpow_eq
  exact Nat.pow_right_injective (by decide : 1 < 2) hpow_nat

/-- **UNCONDITIONAL ALL-LENGTH (`∀ k ≥ 1`) COLLATZ CYCLE GAP-DIAMETER THEOREM (`∀ w ≥ 2, ∀ k ≥ 1`)**:
In EVERY odd-integer `k`-step Syracuse cycle (`k ≥ 1`, `x k = x 0`, positive OR negative, ARBITRARY
magnitude, ARBITRARY weight!), EVERY `w`-NAF split `x 0 = A₀ + 2^{wnafTop w A₀ + g₀} * B₀`
(`A₀, B₀` odd) MUST satisfy:
$$g_0 \;<\; \mathrm{syrShrink}(w) \cdot k + w!!$$
In particular, for **Canonical NAF (`w = 2`)**, EVERY gap satisfies **`g₀ ≤ 2 * k + 1`**!
(100% elementary, ZERO Baker, ZERO Rhin, ZERO PNT, ZERO valley sieve!) -/
theorem collatz_cycle_universal_gap_diameter_bound {w k g₀ : ℕ} {x : ℕ → ℤ} {v : ℕ → ℕ}
    {A₀ B₀ : ℤ} (hw : 2 ≤ w) (hk : 1 ≤ k)
    (hchain : SyrChain x v k) (hcyc : x k = x 0)
    (hA0odd : A₀ % 2 ≠ 0) (hB0odd : B₀ % 2 ≠ 0)
    (hx0 : x 0 = A₀ + (2 : ℤ) ^ (wnafTop w A₀ + g₀) * B₀) :
    g₀ < syrShrink w * k + w := by
  by_contra hge
  push Not at hge
  obtain ⟨hAk_odd, hAk_sh, hVk_lt, hAk_iso, hxk_eq, _, _⟩ :=
    wnaf_k_step_finite_gap_isolation hw hchain hA0odd hB0odd hge hx0 k le_rfl
  set t₀ := wnafTop w A₀
  set Ak := lowerOrbit A₀ k
  set Vk := lowerShift A₀ k
  have hVk_ge1 : 1 ≤ Vk := by
    have hk1 : k = (k - 1) + 1 := by omega
    have hprev_odd := (wnaf_k_step_finite_gap_isolation hw hchain hA0odd hB0odd hge hx0 (k - 1) (by omega)).1
    have hv1 := (lowerOrbit_step A₀ (k - 1) hprev_odd).1
    dsimp only [Vk]; rw [hk1]; simp only [lowerShift]; omega
  -- Key cycle-difference equation: `2^{t₀ + g₀ - Vk} * ((3^k - 2^Vk) * B₀) = A₀ - Ak`
  have hdiff_eq : (2 : ℤ) ^ (t₀ + g₀ - Vk) * (((3 : ℤ) ^ k - (2 : ℤ) ^ Vk) * B₀) = A₀ - Ak := by
    have hpow : (2 : ℤ) ^ (t₀ + g₀ - Vk) * (2 : ℤ) ^ Vk = (2 : ℤ) ^ (t₀ + g₀) := by
      rw [← pow_add, show t₀ + g₀ - Vk + Vk = t₀ + g₀ by omega]
    have hxk0 : Ak + (2 : ℤ) ^ (t₀ + g₀ - Vk) * ((3 : ℤ) ^ k * B₀) = A₀ + (2 : ℤ) ^ (t₀ + g₀) * B₀ := by
      rw [← hxk_eq, hcyc, hx0]
    calc (2 : ℤ) ^ (t₀ + g₀ - Vk) * (((3 : ℤ) ^ k - (2 : ℤ) ^ Vk) * B₀)
        = (2 : ℤ) ^ (t₀ + g₀ - Vk) * ((3 : ℤ) ^ k * B₀) - ((2 : ℤ) ^ (t₀ + g₀ - Vk) * (2 : ℤ) ^ Vk) * B₀ := by ring
      _ = (2 : ℤ) ^ (t₀ + g₀ - Vk) * ((3 : ℤ) ^ k * B₀) - (2 : ℤ) ^ (t₀ + g₀) * B₀ := by rw [hpow]
      _ = A₀ - Ak := by linarith
  have hdiff_abs : 2 ^ (t₀ + g₀ - Vk) * (((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs * B₀.natAbs) = (A₀ - Ak).natAbs := by
    have := congrArg Int.natAbs hdiff_eq
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul] at this
    simpa using this
  have hB0_ge1 : 1 ≤ B₀.natAbs := Int.natAbs_pos.mpr (by intro h0; rw [h0] at hB0odd; simp at hB0odd)
  have hA0_lt : A₀.natAbs < 2 ^ (t₀ + w - 1) := wnaf_natAbs_lt hw hA0odd
  have hAk_lt : Ak.natAbs < 2 ^ (wnafTop w Ak + w - 1) := wnaf_natAbs_lt hw hAk_odd
  have htri : (A₀ - Ak).natAbs ≤ A₀.natAbs + Ak.natAbs := by
    have := Int.natAbs_add_le A₀ (-Ak)
    rw [Int.natAbs_neg] at this; simpa [sub_eq_add_neg] using this
  have hshr_ge2 : 2 ≤ syrShrink w := by unfold syrShrink; split_ifs <;> omega
  by_cases hVk_le : Vk ≤ g₀ - w
  · -- Case A: `Vk ≤ g₀ - w` ⇒ `|3^k - 2^Vk| ≥ 1` (parity!) already forces `2^{t₀+g₀-Vk} ≤ |A₀-Ak| < 2^{t₀+g₀-Vk}`!
    have hodd3 : ((3 : ℤ) ^ k) % 2 ≠ 0 := by
      have : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; simp
      have : ((3 ^ k : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast this
      simpa using (show ((3 ^ k : ℕ) : ℤ) % 2 ≠ 0 by omega)
    have hev2 : ((2 : ℤ) ^ Vk) % 2 = 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hVk_ge1
      rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
    have hne_diff : (3 : ℤ) ^ k - (2 : ℤ) ^ Vk ≠ 0 := by intro h0; omega
    have hge1 : 1 ≤ ((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := Int.natAbs_pos.mpr hne_diff
    have hlhs : 2 ^ (t₀ + g₀ - Vk) ≤ (A₀ - Ak).natAbs := by
      rw [← hdiff_abs]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hge1 hB0_ge1)
    have hpow1 : 2 ^ (t₀ + w - 1) ≤ 2 ^ (t₀ + g₀ - Vk - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ (wnafTop w Ak + w - 1) ≤ 2 ^ (t₀ + g₀ - Vk - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 * 2 ^ (t₀ + g₀ - Vk - 1) = 2 ^ (t₀ + g₀ - Vk) := by
      have : t₀ + g₀ - Vk = (t₀ + g₀ - Vk - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    omega
  · -- Case B: `Vk > g₀ - w` ⇒ `Vk ≥ 2k + 1` ⇒ `2^Vk - 3^k > 2^{Vk-1}` ⇒ `Vk` cancels completely!
    have hVk_ge : 2 * k + 1 ≤ Vk := by
      have : 2 * k ≤ syrShrink w * k := Nat.mul_le_mul_right k hshr_ge2
      omega
    have h3lt4 : 3 ^ k < 2 ^ (2 * k) := by
      have h4 : 2 ^ (2 * k) = 4 ^ k := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
      rw [h4]; exact Nat.pow_lt_pow_left (by decide) (by omega)
    have h4le : 2 ^ (2 * k) ≤ 2 ^ (Vk - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2Vk : 2 ^ Vk = 2 * 2 ^ (Vk - 1) := by
      have : Vk = (Vk - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hdiff_ge : 2 ^ (Vk - 1) ≤ ((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := by
      have hlt_z : (3 : ℤ) ^ k < (2 : ℤ) ^ (Vk - 1) := by exact_mod_cast lt_of_lt_of_le h3lt4 h4le
      have h2Vk_z : (2 : ℤ) ^ Vk = 2 * (2 : ℤ) ^ (Vk - 1) := by exact_mod_cast h2Vk
      have hsub : (2 : ℤ) ^ (Vk - 1) ≤ (2 : ℤ) ^ Vk - (3 : ℤ) ^ k := by linarith
      have habs_eq : ((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs = ((2 : ℤ) ^ Vk - (3 : ℤ) ^ k).natAbs := by
        rw [← Int.natAbs_neg]; congr 1; ring
      have hnat : ((2 ^ (Vk - 1) : ℕ) : ℤ) ≤ (2 : ℤ) ^ Vk - (3 : ℤ) ^ k := by simpa using hsub
      rw [habs_eq]; omega
    have hpow_cancel : 2 ^ (t₀ + g₀ - Vk) * 2 ^ (Vk - 1) = 2 ^ (t₀ + g₀ - 1) := by
      rw [← pow_add]; congr 1; omega
    have hlhs : 2 ^ (t₀ + g₀ - 1) ≤ (A₀ - Ak).natAbs := by
      rw [← hdiff_abs, ← hpow_cancel]
      have h1 : 2 ^ (Vk - 1) ≤ ((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs * B₀.natAbs :=
        le_trans hdiff_ge (Nat.le_mul_of_pos_right _ hB0_ge1)
      exact Nat.mul_le_mul_left _ h1
    have hg0_ge : w + 2 ≤ g₀ := by
      have : 2 ≤ syrShrink w * k := le_trans hshr_ge2 (Nat.le_mul_of_pos_right _ hk)
      omega
    have hpow1 : 2 ^ (t₀ + w - 1) ≤ 2 ^ (t₀ + g₀ - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ (wnafTop w Ak + w - 1) ≤ 2 ^ (t₀ + g₀ - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 * 2 ^ (t₀ + g₀ - 2) = 2 ^ (t₀ + g₀ - 1) := by
      have : t₀ + g₀ - 1 = (t₀ + g₀ - 2) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    omega

private theorem wExact_wnafTop_le_mul_maxGap {w : ℕ} (hw : 2 ≤ w) :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ} {M : ℕ},
      WExact w d₀ rest x → (∀ q ∈ rest, q.1 ≤ M) → wnafTop w x ≤ rest.length * M := by
  intro d₀ rest x M hx hM
  induction hx with
  | single d₀ hd hodd =>
    rw [wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd)]; simp
  | step d₀ d₁ g rest y hd hodd hgr hy ih =>
    have hyne := (wExact_props hw hy).1
    have hdne : d₀ ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
    have hdtop : wnafTop w d₀ = 0 := wnafTop_odd_zero hodd (wquot_of_wdig_eq w hd)
    have htop := (wnaf_isolation hw hdne hyne (g := g) (by omega)).2.2
    have hgM : g ≤ M := hM (g, d₁) (List.mem_cons_self ..)
    have hih := ih (fun q hq => hM q (List.mem_cons_of_mem _ hq))
    rw [htop, List.length_cons, Nat.succ_mul]; omega

/-- **ZERO-BAKER EFFECTIVE SPARSE-CYCLE EXCLUSION & ALL-NODE GAP/MAGNITUDE BOUND (`∀ k ≥ 1`)**:
For EVERY odd-integer `k`-step Syracuse cycle (`k ≥ 1`, `x k = x 0`, positive OR negative) and
EVERY node `x j` (`j ≤ k`) along the cycle:
1. EVERY Canonical NAF (`w = 2`) gap `g` of `x j` satisfies **`g ≤ 2 * k + 1`**,
2. **`wnafTop 2 (x j) ≤ (wnafWeight 2 (x j) - 1) * (2 * k + 1)`** (so any `k`-cycle node at
   bit-scale `N` MUST have Canonical NAF weight `≥ 1 + N / (2k + 1)` — ZERO sparse large cycles!),
3. **`(x j).natAbs < 2 ^ ((wnafWeight 2 (x j) - 1) * (2 * k + 1) + 1)`**! -/
theorem collatz_cycle_all_nodes_gap_and_magnitude_bound {k : ℕ} {x : ℕ → ℤ} {v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : SyrChain x v k) (hcyc : x k = x 0) :
    ∀ j ≤ k,
      (∀ U V : ℤ, ∀ g : ℕ, U % 2 ≠ 0 → V % 2 ≠ 0 →
        x j = U + (2 : ℤ) ^ (wnafTop 2 U + g) * V → g ≤ 2 * k + 1) ∧
      wnafTop 2 (x j) ≤ (wnafWeight 2 (x j) - 1) * (2 * k + 1) ∧
      (x j).natAbs < 2 ^ ((wnafWeight 2 (x j) - 1) * (2 * k + 1) + 1) := by
  -- Prove for the starting node `x 0` of any cycle, then cyclically rotate to any `j ≤ k`!
  have hzero : ∀ (y : ℕ → ℤ) (u : ℕ → ℕ), SyrChain y u k → y k = y 0 →
      (∀ U V : ℤ, ∀ g : ℕ, U % 2 ≠ 0 → V % 2 ≠ 0 →
        y 0 = U + (2 : ℤ) ^ (wnafTop 2 U + g) * V → g ≤ 2 * k + 1) ∧
      wnafTop 2 (y 0) ≤ (wnafWeight 2 (y 0) - 1) * (2 * k + 1) ∧
      (y 0).natAbs < 2 ^ ((wnafWeight 2 (y 0) - 1) * (2 * k + 1) + 1) := by
    intro y u hch hyc
    have hgap : ∀ U V : ℤ, ∀ g : ℕ, U % 2 ≠ 0 → V % 2 ≠ 0 →
        y 0 = U + (2 : ℤ) ^ (wnafTop 2 U + g) * V → g ≤ 2 * k + 1 := by
      intro U V g hU hV hsplit
      have hlt := collatz_cycle_universal_gap_diameter_bound (w := 2) (by decide) hk hch hyc hU hV hsplit
      simp only [syrShrink, ↓reduceIte] at hlt; omega
    have hy0odd : y 0 % 2 ≠ 0 := hch.1 0 (Nat.zero_le k)
    obtain ⟨d₀, rest, hex⟩ := wExact_exists (w := 2) (by decide) hy0odd
    have hwt : wnafWeight 2 (y 0) = rest.length + 1 := (wExact_props (by decide) hex).2.2.2.1
    have htop_le : wnafTop 2 (y 0) ≤ rest.length * (2 * k + 1) := by
      apply wExact_wnafTop_le_mul_maxGap (by decide) hex
      intro q hq
      obtain ⟨U, V, hU, hV, hsp⟩ := wExact_mem_split (w := 2) (by decide) hex q hq
      exact hgap U V q.1 hU hV hsp
    have htop_le' : wnafTop 2 (y 0) ≤ (wnafWeight 2 (y 0) - 1) * (2 * k + 1) := by rw [hwt]; simpa using htop_le
    have habs_lt : (y 0).natAbs < 2 ^ ((wnafWeight 2 (y 0) - 1) * (2 * k + 1) + 1) :=
      lt_of_lt_of_le (wnaf_natAbs_lt (w := 2) (by decide) hy0odd)
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨hgap, htop_le', habs_lt⟩
  intro j hjk
  by_cases hjeq : j = k
  · subst hjeq; rw [hcyc]; exact hzero x v hchain hcyc
  · by_cases hk1 : k = 1
    · have hj0 : j = 0 := by omega
      subst hj0; exact hzero x v hchain hcyc
    · -- Cyclically rotate the cycle to start at `j < k` (`2 ≤ k`)
      have hjlt : j < k := by omega
      have hk2 : 2 ≤ k := by omega
      let y : ℕ → ℤ := fun i => x ((j + i) % k)
      let u : ℕ → ℕ := fun i => v ((j + i) % k)
      have hy_chain : SyrChain y u k := by
        refine ⟨?_, ?_⟩
        · intro i _
          exact hchain.1 ((j + i) % k) (le_of_lt (Nat.mod_lt _ hk))
        · intro i hik
          have hlt_m : (j + i) % k < k := Nat.mod_lt _ hk
          obtain ⟨hv1, hstep⟩ := hchain.2 ((j + i) % k) hlt_m
          refine ⟨hv1, ?_⟩
          dsimp only [y, u]
          have hnext : x ((j + (i + 1)) % k) = x ((j + i) % k + 1) := by
            have h1 : j + (i + 1) = (j + i) + 1 := by omega
            by_cases hwrap : (j + i) % k + 1 = k
            · have hmod0 : (j + (i + 1)) % k = 0 := by
                rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), hwrap, Nat.mod_self]
              rw [hmod0, hwrap, hcyc]
            · have hlt2 : (j + i) % k + 1 < k := by omega
              have hmod : (j + (i + 1)) % k = (j + i) % k + 1 := by
                rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_eq_of_lt hlt2]
              rw [hmod]
          rw [hnext]; exact hstep
      have hy_cyc : y k = y 0 := by
        dsimp only [y]; rw [Nat.add_mod_right, add_zero]
      have hres := hzero y u hy_chain hy_cyc
      have hy0 : y 0 = x j := by dsimp only [y]; rw [add_zero, Nat.mod_eq_of_lt hjlt]
      rw [hy0] at hres; exact hres

end AllLengthCycleGapDiameter

/-! ## §3. Exact Algebraic Dissection of the Universal `2,051 = 3 + 2^{11}` `C^* = 12` Cap-Collapse Obstruction -/

section UniversalCapCollapse2051

def syracuseStep (x : ℕ) : ℕ := stripTwos (3 * x + 1)

def syracuseIter : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => syracuseIter k (syracuseStep x)

def syracuseOrbit : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => x :: syracuseOrbit k (syracuseStep x)

/-- **EXACT `2,051 = 3 + 2^{11}` UNIVERSAL `29`-STEP CAP-OBSTRUCTION DISSECTION (`[LA2B]`)**:
1. `2051 = 3 + 2^{11}` and its `+2`-lift `8195 = 3 + 2^{13}` have **IDENTICAL capped `w`-NAF encodings**
   for ALL `w ∈ {3, 4, 5}` at EVERY cap `C ∈ [w, 11]` (and for `w = 2` at `C ∈ [2, 9]`),
2. The `3`-step lifted bridge `8195 → 12293 → 2305 → 1729` joins the `26`-step exact Syracuse descent
   `1729 →^{26} 2051`, closing a `29`-step capped automaton cycle,
3. ALL `30` nodes (`2051`, `8195`, `12293`, `2305`, and the `26`-step descent) simultaneously satisfy
   `wnafWeight 2 ≤ 6`, `wnafWeight 3 ≤ 4`, `wnafWeight 4 ≤ 3`, AND `wnafWeight 5 ≤ 3`,
4. At `C = 12 > 11`, `2051` separates from `8195` (`wnafEncode 4 12 2051 ≠ wnafEncode 4 12 8195`) and
   plunges straight to `1` in `10` exact odd Syracuse steps! -/
theorem two_thousand_fifty_one_universal_cap_collapse_dissection :
    (2051 = 3 + 2 ^ 11 ∧ 8195 = 3 + 2 ^ 13) ∧
    (∀ w ∈ [3, 4, 5], ∀ C ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11],
      w ≤ C → wnafEncode w C 2051 = wnafEncode w C 8195) ∧
    (∀ C ∈ [2, 3, 4, 5, 6, 7, 8, 9], wnafEncode 2 C 2051 = wnafEncode 2 C 8195) ∧
    (syracuseOrbit 4 8195 = [8195, 12293, 2305, 1729] ∧ syracuseIter 26 1729 = 2051) ∧
    (∀ z : ℕ, z ∈ [2051, 8195, 12293, 2305] ++ syracuseOrbit 26 1729 →
      wnafWeight 2 (z : ℤ) ≤ 6 ∧ wnafWeight 3 (z : ℤ) ≤ 4 ∧
      wnafWeight 4 (z : ℤ) ≤ 3 ∧ wnafWeight 5 (z : ℤ) ≤ 3) ∧
    (wnafEncode 4 12 2051 ≠ wnafEncode 4 12 8195 ∧
     syracuseOrbit 11 2051 = [2051, 3077, 577, 433, 325, 61, 23, 35, 53, 5, 1] ∧
     syracuseIter 10 2051 = 1) := by
  decide

end UniversalCapCollapse2051

/-! ## §4. Mandatory Double Falsification (`3x - 1` Integral Cycles & `ℤ_{(2)}` Rational `3x + 1` Cycles) -/

section DoubleFalsification

def syracuseMinusStep (x : ℕ) : ℕ := stripTwos (3 * x - 1)

def syracuseMinusIter : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => syracuseMinusIter k (syracuseMinusStep x)

/-- **Falsification 1 (`3x - 1` Integral Cycles `{5, 7}` & `{17..91}`)**:
ALL `9` nontrivial odd `3x - 1` cycle nodes stay permanently inside `tNAF_2 ≤ 3` AND `wNAF_3 ≤ 3`,
AND obey the `2k + 1` Canonical NAF gap-diameter bound (`{5, 7}` has `k = 2`, max gap `3 ≤ 5`;
`{17..91}` has `k = 7`, max gap `4 ≤ 15`)! -/
theorem falsification_three_x_minus_one_tnaf2_and_gap_diameter :
    syracuseMinusIter 2 5 = 5 ∧ syracuseMinusIter 7 17 = 17 ∧
    (∀ x ∈ [5, 7, 17, 25, 37, 55, 41, 61, 91],
      tnafWeight 2 (x : ℤ) ≤ 3 ∧ wnafWeight 3 (x : ℤ) ≤ 3) ∧
    (∀ x ∈ [5, 7], ∀ p ∈ (wnafEncode 2 20 (x : ℤ)).2, p.1 ≤ 2 * 2 + 1) ∧
    (∀ x ∈ [17, 25, 37, 55, 41, 61, 91], ∀ p ∈ (wnafEncode 2 20 (x : ℤ)).2, p.1 ≤ 2 * 7 + 1) := by
  decide

/-- **Falsification 2 (Primitive Positive `ℤ_{(2)}` Rational `3x + 1` Cycles)**:
Primitive positive odd-denominator `ℤ_{(2)}` rational cycles (`5/7`, `1/5`, `19/23`) escape the
integral cycle gap-diameter obstruction because `2^{V_k} - 3^k` divides the odd denominator `D`
(`2^4 - 3^2 = 7 ∣ 7`, `2^3 - 3^1 = 5 ∣ 5`, `2^5 - 3^2 = 23 ∣ 23`)! -/
theorem falsification_rational_z2_positive_cycles_and_denominators :
    (3 * (5 : ℤ) + 7 = 2 ^ 1 * 11 ∧ 3 * (11 : ℤ) + 7 = 2 ^ 3 * 5 ∧ Nat.gcd 5 7 = 1 ∧ 2 ^ 4 - 3 ^ 2 = 7) ∧
    (3 * (1 : ℤ) + 5 = 2 ^ 3 * 1 ∧ Nat.gcd 1 5 = 1 ∧ 2 ^ 3 - 3 ^ 1 = 5) ∧
    (3 * (19 : ℤ) + 23 = 2 ^ 4 * 5 ∧ 3 * (5 : ℤ) + 23 = 2 ^ 1 * 19 ∧ Nat.gcd 19 23 = 1 ∧ 2 ^ 5 - 3 ^ 2 = 23) := by
  decide

end DoubleFalsification

end UniversalTernaryPhaseTransitionAndCycleGapDiameter
end
