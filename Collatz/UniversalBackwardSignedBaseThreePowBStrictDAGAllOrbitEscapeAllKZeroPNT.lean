module

public import Collatz.Basic
public import Collatz.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Phase 25 Pillar 2 Wave 15: Universal Backward Centered Signed Base-`3^b` (`s_{BT} ≤ 5`, `s_{S9} ≤ 3`, `s_{S27} ≤ 2`, `s_{S81} ≤ 2`) Carry-Isolation Strict-DAG Global All-Orbit Escape Theorems (ALL `K ≥ 1`, Up to `v_j ∈ {1..8}`, ZERO `2^{71}`, ZERO Baker, ZERO Sieves, ZERO PNT)

Pure-theory global ALL-`K` (`∀ K ≥ 1`) backward carry-isolation strict-DAG all-orbit escape & cycle
rigidity theorems for `3x + 1` depending ONLY on committed `Collatz.Basic` and `Collatz.Core` (ZERO
valley sieves, ZERO `2^{71}` cutoff, ZERO Baker/Rhin/PNT, ZERO option overrides), via ONE Unified Odd
Centered Signed Base-`3^b` Backward Carry-Isolation Engine over `ℤ` (`d ∈ [-(B-1)/2, +(B-1)/2]`,
`B = 3^b ≥ 3`) paired with a 100% pure-`ℕ` GMP sign-magnitude kernel evaluator:

1. **§0–§2. Universal Odd Centered Signed Base-`3^b` (`∀ b ≥ 1`) Backward Carry/Borrow-Free Isolation Over `ℤ`**:
   - Exact symmetric odd-base digits `sdig B x ∈ [-(B-1)/2, +(B-1)/2]`, exact sharp magnitude bound
     `2 * |x| < B ^ (sTop B x + 1)` and exact converse `2 * |x| < B ^ (m + 1) → sTop B x ≤ m` for ALL
     odd `B ≥ 3` (including `B = 3`, Balanced Ternary!).
   - **Universal Sign-Free Carry/Borrow-Free Isolation (`s_isolation`)** over `ℤ`.
   - **Universal Backward `B = 3^b` Isolation (`sb_bwd_syr_carry_isolation` & `sb_bwd_mul_carry_isolation`)**:
     Under the SINGLE 1-line inequality **`2 ^ v < 3 * B ^ (C - 2)`**, BOTH the backward bottom chunk
     `bOut = (2^v * A - 1) / 3` (automatically `bOut % 3 ≠ 0`, `sTop B bOut + 1 ≤ t + C - 1`) AND every
     upper chunk `U = 3^(b - 1) * 2^v * A` (`sTop B U ≤ t + C - 1`) isolate with ZERO carry and ZERO borrow!

2. **§3–§4. FOUR Simultaneous Backward Signed Base-`3^b` Global All-Orbit Escape & ALL-`K` Cycle World Records
   (`[JM2B]` + `[JR2B]` + `[JS2B]` + `[JT2B]`, Simultaneously Killing Infinite `s₃ → ∞` and Arbitrary
   Mixed-Sign `±(3^b)^a` Patterns Across `v_j ∈ {1..4}`, `{1..6}`, and `{1..8}`!)**:
   - **Balanced Ternary (`B = 3`, `s_{BT} ≤ 5`, `v_j ≤ 4`)**: `665` BST nodes, `max 25` ⇒ escape in `≤ 27`
     odd steps & `max_j s_{BT} ≥ 6` on `{v_j ≤ 4}`!
   - **Signed Base-`9` (`B = 9`, `s_{S9} ≤ 3`, `v_j ≤ 6`)**: `283` BST nodes, `max 17` ⇒ escape in `≤ 19`
     odd steps & `max_j s_{S9} ≥ 4` on `{v_j ≤ 6}`!
   - **Signed Base-`27` (`B = 27`, `s_{S27} ≤ 2`, `v_j ≤ 8`)**: `167` BST nodes, `max 17` ⇒ escape in `≤ 19`
     odd steps & `max_j s_{S27} ≥ 3` on `{v_j ≤ 8}`!
   - **Signed Base-`81` (`B = 81`, `s_{S81} ≤ 2`, `v_j ≤ 8`)**: `1,524` BST nodes, `max 56` ⇒ escape in `≤ 58`
     odd steps & `max_j s_{S81} ≥ 3` on `{v_j ≤ 8}`!

3. **§5. Mandatory Double Brutal Falsification (`3x - 1` `{5, 7}` & `{17..91}` + `ℤ_{(2)}`) & Master Capstone**:
   - BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` satisfy `v_j ∈ {1, 2} ≤ 4`
     AND simultaneously satisfy `s_{BT} ≤ 5`, `s_{S9} ≤ 3`, `s_{S27} ≤ 2`, `s_{S81} ≤ 2`, breaking ALL FOUR
     `3x + 1` backward strict-DAG bounds!
   - Primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` (`D = 7`, `v ∈ {1, 3} ≤ 4`) and
     `283/13 → ... → 283/13` (`D = 13`, `v ∈ {1, 2} ≤ 4`) confirm `ℕ`-integrality is strictly necessary!
-/

@[expose] public section

namespace UniversalBackwardSignedBaseThreePowBStrictDAG

/-! ## §0. Compact Rank BST, Range Checker, & Odd Centered Signed Base-`B` Primitives Over `ℤ` -/

section OddSignedBasePrimitives

/-- Compact balanced binary search tree storing nonzero DAG out-ranks (`0` for absent/dead states). -/
inductive RankBst
  | E : RankBst
  | L : ℕ → ℕ → RankBst
  | N : ℕ → ℕ → RankBst → RankBst → RankBst

/-- `O(log N)` kernel-reducible rank lookup (`0` if absent). -/
def RankBst.get : RankBst → ℕ → ℕ
  | .E, _ => 0
  | .L k v, x => if x == k then v else 0
  | .N k v l r, x =>
    if x == k then v
    else if x < k then l.get x
    else r.get x

/-- Decidable check that every stored rank in `t` is `≤ M`. -/
def RankBst.maxLe (M : ℕ) : RankBst → Bool
  | .E => true
  | .L _ v => decide (v ≤ M)
  | .N _ v l r => decide (v ≤ M) && l.maxLe M && r.maxLe M

theorem RankBst.get_le_of_maxLe {t : RankBst} {M : ℕ} (h : t.maxLe M = true) (x : ℕ) :
    t.get x ≤ M := by
  induction t with
  | E => exact Nat.zero_le M
  | L k v =>
    simp only [RankBst.maxLe, decide_eq_true_eq] at h
    simp only [RankBst.get]; split_ifs <;> omega
  | N k v l r ihl ihr =>
    simp only [RankBst.maxLe, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [RankBst.get]
    split_ifs
    · exact h.1.1
    · exact ihl h.1.2
    · exact ihr h.2

/-- Decidable check of predicate `p` over the integer interval `[lo .. hi]`. -/
def checkRangeAux (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, cur => p cur && checkRangeAux p count (cur + 1)

def checkRange (lo hi : ℕ) (p : ℕ → Bool) : Bool :=
  if hi < lo then true else checkRangeAux p (hi - lo + 1) lo

theorem checkRange_sound {lo hi : ℕ} {p : ℕ → Bool}
    (h : checkRange lo hi p = true) {g : ℕ} (hlo : lo ≤ g) (hhi : g ≤ hi) :
    p g = true := by
  have haux : ∀ count cur, checkRangeAux p count cur = true →
      ∀ g, cur ≤ g → g < cur + count → p g = true := by
    intro count; induction count with
    | zero => intro cur _ g _ hlt; omega
    | succ count ih =>
      intro cur hc g hge hlt
      simp only [checkRangeAux, Bool.and_eq_true] at hc
      by_cases heq : g = cur
      · subst heq; exact hc.1
      · exact ih (cur + 1) hc.2 g (by omega) (by omega)
  unfold checkRange at h
  have hnot : ¬ hi < lo := by omega
  simp only [hnot, ↓reduceIte] at h
  exact haux (hi - lo + 1) lo h g hlo (by omega)

-- === Centered Signed Base-B (B ≥ 3) Digit & Quotient Primitives Over ℤ ===

/-- Canonical centered signed base-`B` least-significant digit of `x : ℤ`:
for odd `B = 2H + 1`, `sdig B x ∈ [-H, +H]`. -/
def sdig (B : ℕ) (x : ℤ) : ℤ :=
  let r := x % (B : ℤ)
  if ((B / 2 : ℕ) : ℤ) < r then r - (B : ℤ) else r

/-- Canonical centered signed base-`B` quotient `squot B x` satisfying `sdig B x + B * squot B x = x`. -/
def squot (B : ℕ) (x : ℤ) : ℤ :=
  let r := x % (B : ℤ)
  if ((B / 2 : ℕ) : ℤ) < r then x / (B : ℤ) + 1 else x / (B : ℤ)

theorem sdig_add_mul_squot (B : ℕ) (x : ℤ) : sdig B x + (B : ℤ) * squot B x = x := by
  unfold sdig squot; dsimp only
  have h := Int.mul_ediv_add_emod x (B : ℤ)
  split_ifs <;> linarith

theorem sdig_bounds {B : ℕ} (hB : 3 ≤ B) (x : ℤ) :
    -((B / 2 : ℕ) : ℤ) ≤ sdig B x ∧ sdig B x ≤ ((B / 2 : ℕ) : ℤ) := by
  unfold sdig; dsimp only
  have h0 : 0 ≤ x % (B : ℤ) := Int.emod_nonneg x (by omega)
  have h1 : x % (B : ℤ) < (B : ℤ) := Int.emod_lt_of_pos x (by omega)
  split_ifs <;> omega

theorem sdig_natAbs_le {B : ℕ} (hB : 3 ≤ B) (x : ℤ) : (sdig B x).natAbs ≤ B / 2 := by
  obtain ⟨hlo, hhi⟩ := sdig_bounds hB x; omega

theorem sdig_zero (B : ℕ) : sdig B 0 = 0 := by
  unfold sdig; dsimp only; rw [Int.zero_emod]; split_ifs <;> omega
theorem squot_zero (B : ℕ) : squot B 0 = 0 := by
  unfold squot; dsimp only; rw [Int.zero_emod, Int.zero_ediv]; split_ifs <;> omega

theorem sdig_add_mul (B : ℕ) (u z : ℤ) : sdig B (u + (B : ℤ) * z) = sdig B u := by
  unfold sdig; dsimp only; rw [Int.add_mul_emod_self_left]

theorem squot_add_mul {B : ℕ} (hB : 1 ≤ B) (u z : ℤ) : squot B (u + (B : ℤ) * z) = squot B u + z := by
  unfold squot; dsimp only
  rw [Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (by omega)]
  split_ifs <;> omega

theorem sdig_mul (B : ℕ) (z : ℤ) : sdig B ((B : ℤ) * z) = 0 := by
  have := sdig_add_mul B 0 z; simpa [sdig_zero] using this

theorem squot_mul {B : ℕ} (hB : 1 ≤ B) (z : ℤ) : squot B ((B : ℤ) * z) = z := by
  have := squot_add_mul hB 0 z; simpa [squot_zero] using this

theorem sdig_idempotent (B : ℕ) (x : ℤ) : sdig B (sdig B x) = sdig B x := by
  unfold sdig; dsimp only
  have h1 : (x % (B : ℤ) - (B : ℤ)) % (B : ℤ) = x % (B : ℤ) := by
    rw [sub_eq_add_neg, show -(B : ℤ) = (B : ℤ) * (-1) by ring, Int.add_mul_emod_self_left, Int.emod_emod]
  by_cases h : ((B / 2 : ℕ) : ℤ) < x % (B : ℤ)
  · simp only [h, ↓reduceIte, h1]
  · simp only [h, ↓reduceIte, Int.emod_emod]

theorem squot_of_sdig_eq {B : ℕ} (hB : 1 ≤ B) {x : ℤ} (h : sdig B x = x) : squot B x = 0 := by
  have hEq := sdig_add_mul_squot B x
  rw [h] at hEq
  have hmul : (B : ℤ) * squot B x = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h0 | h0
  · omega
  · exact h0

theorem sdig_mod_three {B : ℕ} (h3 : B % 3 = 0) (x : ℤ) : sdig B x % 3 = x % 3 := by
  have hEq := sdig_add_mul_squot B x
  have h3B : (3 : ℤ) ∣ (B : ℤ) := Int.dvd_of_emod_eq_zero (by exact_mod_cast h3)
  rcases h3B with ⟨k, hk⟩
  have hx' : x % 3 = sdig B x % 3 := by
    conv_lhs => rw [← hEq, hk, mul_assoc]
    exact Int.add_mul_emod_self_left _ _ _
  exact hx'.symm

/-- Strict `natAbs` decrease under `squot B` for ALL `3 ≤ B` and ALL `x ≠ 0`! -/
theorem squot_natAbs_lt {B : ℕ} (hB : 3 ≤ B) {x : ℤ} (hx : x ≠ 0) :
    (squot B x).natAbs < x.natAbs := by
  have hEq := sdig_add_mul_squot B x
  obtain ⟨hdlo, hdhi⟩ := sdig_bounds hB x
  by_cases hbig : (B / 2 : ℕ) < x.natAbs
  · have hmul : B * (squot B x).natAbs ≤ x.natAbs + B / 2 := by
      have h1 : ((B : ℤ) * squot B x).natAbs = B * (squot B x).natAbs := by rw [Int.natAbs_mul]; rfl
      rw [← h1, show (B : ℤ) * squot B x = x - sdig B x by linarith]
      omega
    have hlt : B * (squot B x).natAbs < B * x.natAbs := by
      have : x.natAbs + B / 2 < 2 * x.natAbs := by omega
      have : 2 * x.natAbs < B * x.natAbs := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  · by_cases hneg : x = -((B / 2 : ℕ) : ℤ) ∧ B % 2 = 0
    · obtain ⟨hx_eq, hev⟩ := hneg
      have hmod : x % (B : ℤ) = ((B / 2 : ℕ) : ℤ) := by
        rw [hx_eq]
        have h1 : (-((B / 2 : ℕ) : ℤ) + (B : ℤ) * 1) % (B : ℤ) = (-((B / 2 : ℕ) : ℤ)) % (B : ℤ) :=
          Int.add_mul_emod_self_left _ _ 1
        rw [mul_one] at h1
        rw [← h1, show -((B / 2 : ℕ) : ℤ) + (B : ℤ) = ((B / 2 : ℕ) : ℤ) by omega]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have h1 : sdig B x = ((B / 2 : ℕ) : ℤ) := by unfold sdig; dsimp only; rw [hmod]; simp
      have hq : squot B x = -1 := by
        rw [h1] at hEq
        rw [hx_eq] at hEq ⊢
        have : (B : ℤ) * squot B (-((B / 2 : ℕ) : ℤ)) = (B : ℤ) * (-1) := by
          linarith [show ((B / 2 : ℕ) : ℤ) + ((B / 2 : ℕ) : ℤ) = (B : ℤ) by omega]
        exact mul_left_cancel₀ (by omega : (B : ℤ) ≠ 0) this
      rw [hq, hx_eq]; simp; omega
    · have hd : sdig B x = x := by
        unfold sdig; dsimp only
        by_cases h0 : 0 ≤ x
        · have hmod : x % (B : ℤ) = x := Int.emod_eq_of_lt h0 (by omega)
          rw [hmod]; split_ifs <;> omega
        · have hmod : x % (B : ℤ) = x + (B : ℤ) := by
            have h1 : (x + (B : ℤ) * 1) % (B : ℤ) = x % (B : ℤ) := Int.add_mul_emod_self_left x (B : ℤ) 1
            rw [mul_one] at h1; rw [← h1]; exact Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmod]; split_ifs <;> omega
      rw [squot_of_sdig_eq (by omega) hd]; omega

-- === Fuel-Based Structurally Recursive Signed Base-B Weight, Top, Val, Strip, & Encode ===

def sWeightAux (B : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | f + 1, x =>
    if x = 0 then 0
    else (if sdig B x = 0 then 0 else 1) + sWeightAux B f (squot B x)

/-- Canonical centered signed base-`B` nonzero digit weight `s_{SB}(x)` for `x : ℤ`. -/
def sWeight (B : ℕ) (x : ℤ) : ℕ := sWeightAux B x.natAbs x

def sTopAux (B : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | f + 1, x =>
    if squot B x = 0 then 0 else 1 + sTopAux B f (squot B x)

/-- Highest nonzero digit position `sTop B x` in centered signed base-`B`. -/
def sTop (B : ℕ) (x : ℤ) : ℕ := sTopAux B x.natAbs x

def sValAux (B : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | f + 1, x =>
    if x = 0 ∨ sdig B x ≠ 0 then 0 else 1 + sValAux B f (squot B x)

/-- Trailing base-`B` valuation `sVal B x` (lowest nonzero signed digit position). -/
def sVal (B : ℕ) (x : ℤ) : ℕ := sValAux B x.natAbs x

def sStripAux (B : ℕ) : ℕ → ℤ → ℤ
  | 0, x => x
  | f + 1, x =>
    if x = 0 ∨ sdig B x ≠ 0 then x else sStripAux B f (squot B x)

/-- Strip trailing base-`B` zero digits from `x : ℤ`. -/
def sStrip (B : ℕ) (x : ℤ) : ℤ := sStripAux B x.natAbs x

def sEncodeAux (B C : ℕ) : ℕ → ℕ → ℤ → List (ℕ × ℤ)
  | 0, _, _ => []
  | f + 1, gap, x =>
    if x = 0 then []
    else if sdig B x = 0 then sEncodeAux B C f (gap + 1) (squot B x)
    else (min gap C, sdig B x) :: sEncodeAux B C f 1 (squot B x)

/-- Canonical signed gap-capped encoding of `sStrip B x` in base `B` with gap cap `C`. -/
def sEncode (B C : ℕ) (x : ℤ) : ℤ × List (ℕ × ℤ) :=
  let m := sStrip B x
  (sdig B m, sEncodeAux B C m.natAbs 1 (squot B m))

private theorem sWeightAux_zero (B f : ℕ) : sWeightAux B f 0 = 0 := by
  cases f <;> simp [sWeightAux]

private theorem sWeightAux_eq {B f₁ f₂ : ℕ} (hB : 3 ≤ B) {x : ℤ}
    (h₁ : x.natAbs ≤ f₁) (h₂ : x.natAbs ≤ f₂) :
    sWeightAux B f₁ x = sWeightAux B f₂ x := by
  induction f₁ generalizing f₂ x with
  | zero =>
    have hx : x = 0 := by omega
    subst hx; exact (sWeightAux_zero B f₂).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hx : x = 0 := by omega
      subst hx; exact sWeightAux_zero B (f₁ + 1)
    | succ f₂ =>
      simp only [sWeightAux]
      by_cases hx : x = 0
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        have hlt := squot_natAbs_lt hB hx
        rw [ih (f₂ := f₂) (x := squot B x) (by omega) (by omega)]

theorem sWeight_zero (B : ℕ) : sWeight B 0 = 0 := rfl

theorem sWeight_rec {B : ℕ} (hB : 3 ≤ B) {x : ℤ} (hx : x ≠ 0) :
    sWeight B x = (if sdig B x = 0 then 0 else 1) + sWeight B (squot B x) := by
  unfold sWeight
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, sWeightAux]
  simp only [hx, ↓reduceIte]
  have hlt := squot_natAbs_lt hB hx
  rw [sWeightAux_eq hB (by omega) le_rfl]

theorem sWeight_pos {B : ℕ} (hB : 3 ≤ B) {x : ℤ} (hx : x ≠ 0) : 1 ≤ sWeight B x := by
  induction hn : x.natAbs using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rw [sWeight_rec hB hx]
    by_cases hd : sdig B x = 0
    · simp only [hd, ↓reduceIte, zero_add]
      have hq : squot B x ≠ 0 := by
        intro hq0; have := sdig_add_mul_squot B x; rw [hd, hq0] at this; omega
      exact ih (squot B x).natAbs (hn ▸ squot_natAbs_lt hB hx) hq rfl
    · simp only [hd, ↓reduceIte]; omega

theorem sWeight_mul {B : ℕ} (hB : 3 ≤ B) (z : ℤ) : sWeight B ((B : ℤ) * z) = sWeight B z := by
  by_cases hz : z = 0
  · subst hz; simp [sWeight_zero]
  · rw [sWeight_rec hB (mul_ne_zero (by omega) hz), sdig_mul, squot_mul (by omega)]; simp

theorem sWeight_mul_pow {B : ℕ} (hB : 3 ≤ B) (k : ℕ) (z : ℤ) :
    sWeight B ((B : ℤ) ^ k * z) = sWeight B z := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, sWeight_mul hB, ih]

private theorem sTopAux_zero (B f : ℕ) : sTopAux B f 0 = 0 := by
  cases f <;> simp [sTopAux, squot_zero]

private theorem sTopAux_eq {B f₁ f₂ : ℕ} (hB : 3 ≤ B) {x : ℤ}
    (h₁ : x.natAbs ≤ f₁) (h₂ : x.natAbs ≤ f₂) :
    sTopAux B f₁ x = sTopAux B f₂ x := by
  induction f₁ generalizing f₂ x with
  | zero =>
    have hx : x = 0 := by omega
    subst hx; exact (sTopAux_zero B f₂).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hx : x = 0 := by omega
      subst hx; exact sTopAux_zero B (f₁ + 1)
    | succ f₂ =>
      simp only [sTopAux]
      split_ifs with hq
      · rfl
      · have hx : x ≠ 0 := fun h => hq (by rw [h, squot_zero])
        have hlt := squot_natAbs_lt hB hx
        rw [ih (f₂ := f₂) (x := squot B x) (by omega) (by omega)]

theorem sTop_zero (B : ℕ) : sTop B 0 = 0 := rfl

theorem sTop_of_squot_zero {B : ℕ} {x : ℤ} (hq : squot B x = 0) : sTop B x = 0 := by
  unfold sTop; cases x.natAbs with | zero => rfl | succ f => simp [sTopAux, hq]

theorem sTop_of_squot_ne_zero {B : ℕ} (hB : 3 ≤ B) {x : ℤ} (hq : squot B x ≠ 0) :
    sTop B x = 1 + sTop B (squot B x) := by
  have hx : x ≠ 0 := fun h => hq (by rw [h, squot_zero])
  unfold sTop
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, sTopAux]; simp only [hq, ↓reduceIte]
  have hlt := squot_natAbs_lt hB hx
  rw [sTopAux_eq hB (by omega) le_rfl]

theorem sTop_mul_pow {B : ℕ} (hB : 3 ≤ B) (k : ℕ) {z : ℤ} (hz : z ≠ 0) :
    sTop B ((B : ℤ) ^ k * z) = k + sTop B z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    have hq : squot B ((B : ℤ) * ((B : ℤ) ^ k * z)) = (B : ℤ) ^ k * z := squot_mul (by omega) _
    have hne : (B : ℤ) ^ k * z ≠ 0 := mul_ne_zero (pow_ne_zero k (by omega)) hz
    rw [sTop_of_squot_ne_zero hB (by rw [hq]; exact hne), hq, ih]; omega

private theorem sValAux_zero (B f : ℕ) : sValAux B f 0 = 0 := by
  cases f <;> simp [sValAux]

private theorem sValAux_eq {B f₁ f₂ : ℕ} (hB : 3 ≤ B) {x : ℤ}
    (h₁ : x.natAbs ≤ f₁) (h₂ : x.natAbs ≤ f₂) :
    sValAux B f₁ x = sValAux B f₂ x := by
  induction f₁ generalizing f₂ x with
  | zero =>
    have hx : x = 0 := by omega
    subst hx; exact (sValAux_zero B f₂).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hx : x = 0 := by omega
      subst hx; exact sValAux_zero B (f₁ + 1)
    | succ f₂ =>
      simp only [sValAux]
      split_ifs with h0
      · rfl
      · push Not at h0
        have hlt := squot_natAbs_lt hB h0.1
        rw [ih (f₂ := f₂) (x := squot B x) (by omega) (by omega)]

theorem sVal_zero (B : ℕ) : sVal B 0 = 0 := rfl

theorem sVal_of_sdig_ne_zero {B : ℕ} {x : ℤ} (hd : sdig B x ≠ 0) : sVal B x = 0 := by
  unfold sVal; cases x.natAbs with | zero => rfl | succ f => simp [sValAux, hd]

theorem sVal_of_sdig_eq_zero {B : ℕ} (hB : 3 ≤ B) {x : ℤ} (hx : x ≠ 0) (hd : sdig B x = 0) :
    sVal B x = 1 + sVal B (squot B x) := by
  unfold sVal
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, sValAux]; simp only [hx, hd, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  have hlt := squot_natAbs_lt hB hx
  rw [sValAux_eq hB (by omega) le_rfl]

private theorem sStripAux_zero (B f : ℕ) : sStripAux B f 0 = 0 := by
  cases f <;> simp [sStripAux]

private theorem sStripAux_eq {B f₁ f₂ : ℕ} (hB : 3 ≤ B) {x : ℤ}
    (h₁ : x.natAbs ≤ f₁) (h₂ : x.natAbs ≤ f₂) :
    sStripAux B f₁ x = sStripAux B f₂ x := by
  induction f₁ generalizing f₂ x with
  | zero =>
    have hx : x = 0 := by omega
    subst hx; exact (sStripAux_zero B f₂).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hx : x = 0 := by omega
      subst hx; exact sStripAux_zero B (f₁ + 1)
    | succ f₂ =>
      simp only [sStripAux]
      split_ifs with h0
      · rfl
      · push Not at h0
        have hlt := squot_natAbs_lt hB h0.1
        exact ih (f₂ := f₂) (x := squot B x) (by omega) (by omega)

theorem sStrip_of_sdig_ne_zero {B : ℕ} {x : ℤ} (hd : sdig B x ≠ 0) : sStrip B x = x := by
  unfold sStrip; cases x.natAbs with | zero => rfl | succ f => simp [sStripAux, hd]

theorem sStrip_of_sdig_eq_zero {B : ℕ} (hB : 3 ≤ B) {x : ℤ} (hx : x ≠ 0) (hd : sdig B x = 0) :
    sStrip B x = sStrip B (squot B x) := by
  unfold sStrip
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, sStripAux]; simp only [hx, hd, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  have hlt := squot_natAbs_lt hB hx
  exact sStripAux_eq hB (by omega) le_rfl

theorem sStrip_spec {B : ℕ} (hB : 3 ≤ B) {x : ℤ} (hx : x ≠ 0) :
    x = (B : ℤ) ^ sVal B x * sStrip B x ∧
    sdig B (sStrip B x) ≠ 0 ∧ sStrip B x ≠ 0 ∧
    sWeight B (sStrip B x) = sWeight B x ∧
    sTop B x = sVal B x + sTop B (sStrip B x) := by
  induction hn : x.natAbs using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases hd : sdig B x = 0
    · have hq_ne : squot B x ≠ 0 := by
        intro hq0; have := sdig_add_mul_squot B x; rw [hd, hq0] at this; omega
      obtain ⟨heq, hds, hne, hwt, htop⟩ := ih (squot B x).natAbs (hn ▸ squot_natAbs_lt hB hx) hq_ne rfl
      rw [sVal_of_sdig_eq_zero hB hx hd, sStrip_of_sdig_eq_zero hB hx hd,
          sWeight_rec hB hx, hd, show (if (0 : ℤ) = 0 then 0 else 1) = 0 by rfl, zero_add,
          sTop_of_squot_ne_zero hB hq_ne]
      refine ⟨?_, hds, hne, hwt, by omega⟩
      have h1 := sdig_add_mul_squot B x
      rw [hd, zero_add] at h1
      calc x = (B : ℤ) * squot B x := h1.symm
        _ = (B : ℤ) * ((B : ℤ) ^ sVal B (squot B x) * sStrip B (squot B x)) := by rw [← heq]
        _ = (B : ℤ) ^ (1 + sVal B (squot B x)) * sStrip B (squot B x) := by
            rw [show 1 + sVal B (squot B x) = sVal B (squot B x) + 1 by omega, pow_succ', mul_assoc]
    · rw [sVal_of_sdig_ne_zero hd, sStrip_of_sdig_ne_zero hd]
      exact ⟨by simp, hd, hx, rfl, by simp⟩

-- === Universal Sign-Free Carry/Borrow Isolation Over ℤ (∀ B ≥ 3) ===

def sIterQuot (B : ℕ) : ℕ → ℤ → ℤ
  | 0, x => x
  | k + 1, x => sIterQuot B k (squot B x)

theorem sIterQuot_zero (B k : ℕ) : sIterQuot B k 0 = 0 := by
  induction k with | zero => rfl | succ k ih => rw [sIterQuot, squot_zero, ih]

theorem sIterQuot_add_mul_pow {B : ℕ} (hB : 1 ≤ B) (k : ℕ) (u z : ℤ) :
    sIterQuot B k (u + (B : ℤ) ^ k * z) = sIterQuot B k u + z := by
  induction k generalizing u with
  | zero => simp [sIterQuot]
  | succ k ih => rw [sIterQuot, pow_succ', mul_assoc, squot_add_mul hB, ih, sIterQuot]

theorem sIterQuot_eq_zero_of_sTop_lt {B : ℕ} (hB : 3 ≤ B) {k : ℕ} {u : ℤ}
    (h : sTop B u < k) : sIterQuot B k u = 0 := by
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
    rw [sIterQuot]
    by_cases hq : squot B u = 0
    · rw [hq, sIterQuot_zero]
    · rw [sTop_of_squot_ne_zero hB hq] at h; exact ih (by omega)

/-- **Universal Sign-Free Carry/Borrow-Free Isolation Theorem Over `ℤ` (`∀ B ≥ 3`)**. -/
theorem s_isolation {B : ℕ} (hB : 3 ≤ B) {k : ℕ} {u z : ℤ}
    (hu : u ≠ 0) (hz : z ≠ 0) (hTop : sTop B u < k) :
    u + (B : ℤ) ^ k * z ≠ 0 ∧
    sWeight B (u + (B : ℤ) ^ k * z) = sWeight B u + sWeight B z ∧
    sVal B (u + (B : ℤ) ^ k * z) = sVal B u ∧
    sTop B (u + (B : ℤ) ^ k * z) = k + sTop B z ∧
    sStrip B (u + (B : ℤ) ^ k * z) = sStrip B u + (B : ℤ) ^ (k - sVal B u) * z := by
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
    have hne : u + (B : ℤ) ^ (k + 1) * z ≠ 0 := by
      intro h0
      have h1 := sIterQuot_add_mul_pow (by omega : 1 ≤ B) (k + 1) u z
      rw [h0, sIterQuot_zero, sIterQuot_eq_zero_of_sTop_lt hB hTop, zero_add] at h1
      exact hz h1.symm
    have hdig : sdig B (u + (B : ℤ) ^ (k + 1) * z) = sdig B u := by
      rw [pow_succ', mul_assoc]; exact sdig_add_mul B u _
    have hquot : squot B (u + (B : ℤ) ^ (k + 1) * z) = squot B u + (B : ℤ) ^ k * z := by
      rw [pow_succ', mul_assoc]; exact squot_add_mul (by omega) u _
    by_cases hq : squot B u = 0
    · have hdu : sdig B u ≠ 0 := by
        intro hd0; have := sdig_add_mul_squot B u; rw [hd0, hq] at this; omega
      have hq' : squot B (u + (B : ℤ) ^ (k + 1) * z) = (B : ℤ) ^ k * z := by rw [hquot, hq, zero_add]
      have hq'ne : (B : ℤ) ^ k * z ≠ 0 := mul_ne_zero (pow_ne_zero k (by omega)) hz
      refine ⟨hne, ?_, ?_, ?_, ?_⟩
      · rw [sWeight_rec hB hne, sWeight_rec hB hu, hdig, hq', hq, sWeight_zero,
            sWeight_mul_pow hB k z]; omega
      · rw [sVal_of_sdig_ne_zero (by rw [hdig]; exact hdu), sVal_of_sdig_ne_zero hdu]
      · rw [sTop_of_squot_ne_zero hB (by rw [hq']; exact hq'ne), hq', sTop_mul_pow hB k hz]; omega
      · rw [sStrip_of_sdig_ne_zero (by rw [hdig]; exact hdu), sStrip_of_sdig_ne_zero hdu,
            sVal_of_sdig_ne_zero hdu]; simp
    · rw [sTop_of_squot_ne_zero hB hq] at hTop
      obtain ⟨hqne, hwt, hval, htop, hstr⟩ := ih hq (by omega)
      refine ⟨hne, ?_, ?_, ?_, ?_⟩
      · rw [sWeight_rec hB hne, sWeight_rec hB hu, hdig, hquot, hwt]; omega
      · by_cases hd : sdig B u = 0
        · rw [sVal_of_sdig_eq_zero hB hne (by rw [hdig]; exact hd),
              sVal_of_sdig_eq_zero hB hu hd, hquot, hval]
        · rw [sVal_of_sdig_ne_zero (by rw [hdig]; exact hd), sVal_of_sdig_ne_zero hd]
      · rw [sTop_of_squot_ne_zero hB (by rw [hquot]; exact hqne), hquot, htop]; omega
      · by_cases hd : sdig B u = 0
        · rw [sStrip_of_sdig_eq_zero hB hne (by rw [hdig]; exact hd),
              sStrip_of_sdig_eq_zero hB hu hd, sVal_of_sdig_eq_zero hB hu hd, hquot, hstr]
          rw [show k + 1 - (1 + sVal B (squot B u)) = k - sVal B (squot B u) by omega]
        · rw [sStrip_of_sdig_ne_zero (by rw [hdig]; exact hd), sStrip_of_sdig_ne_zero hd,
              sVal_of_sdig_ne_zero hd]; simp

-- === Sharp Odd Base-B (B ≥ 3, B odd) Magnitude & Top-Digit Control (Includes B = 3!) ===

theorem sb_natAbs_bound {B : ℕ} (hB : 3 ≤ B) (x : ℤ) :
    (B - 1) * x.natAbs ≤ (B / 2) * (B ^ (sTop B x + 1) - 1) := by
  induction hn : x.natAbs using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases hq : squot B x = 0
    · have hd : sdig B x = x := by have := sdig_add_mul_squot B x; rw [hq] at this; linarith
      rw [sTop_of_squot_zero hq, zero_add, pow_one, mul_comm (B - 1)]
      have hle := sdig_natAbs_le hB x
      rw [hd] at hle
      exact Nat.mul_le_mul_right (B - 1) (hn ▸ hle)
    · have hx : x ≠ 0 := fun h => hq (by rw [h, squot_zero])
      have hih := ih (squot B x).natAbs (hn ▸ squot_natAbs_lt hB hx) (squot B x) rfl
      rw [sTop_of_squot_ne_zero hB hq]
      have hEq := sdig_add_mul_squot B x
      have hd_le := sdig_natAbs_le hB x
      have htri : x.natAbs ≤ (sdig B x).natAbs + B * (squot B x).natAbs := by
        have h1 : ((B : ℤ) * squot B x).natAbs = B * (squot B x).natAbs := by rw [Int.natAbs_mul]; rfl
        calc x.natAbs = (sdig B x + (B : ℤ) * squot B x).natAbs := by rw [hEq]
          _ ≤ (sdig B x).natAbs + ((B : ℤ) * squot B x).natAbs := Int.natAbs_add_le _ _
          _ = (sdig B x).natAbs + B * (squot B x).natAbs := by rw [h1]
      have h1 : (B - 1) * x.natAbs ≤ (B - 1) * (B / 2) + B * ((B - 1) * (squot B x).natAbs) := by
        calc (B - 1) * x.natAbs
            ≤ (B - 1) * ((sdig B x).natAbs + B * (squot B x).natAbs) := Nat.mul_le_mul_left _ htri
          _ = (B - 1) * (sdig B x).natAbs + B * ((B - 1) * (squot B x).natAbs) := by ring
          _ ≤ (B - 1) * (B / 2) + B * ((B - 1) * (squot B x).natAbs) :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ hd_le) _
      have h2 := Nat.mul_le_mul_left B hih
      have hpow1 : 1 ≤ B ^ (sTop B (squot B x) + 1) := Nat.one_le_pow _ _ (by omega)
      have halg : (B - 1) * (B / 2) + B * ((B / 2) * (B ^ (sTop B (squot B x) + 1) - 1)) =
          (B / 2) * (B ^ (1 + sTop B (squot B x) + 1) - 1) := by
        have hp : B ^ (1 + sTop B (squot B x) + 1) = B * B ^ (sTop B (squot B x) + 1) := by
          rw [show 1 + sTop B (squot B x) + 1 = (sTop B (squot B x) + 1) + 1 by omega, pow_succ']
        rw [hp]
        have hB1 : 1 ≤ B := by omega
        have hBm : 1 ≤ B * B ^ (sTop B (squot B x) + 1) := Nat.mul_pos (by omega) hpow1
        zify [hB1, hpow1, hBm]; ring
      rw [← hn]; omega

/-- Sharp odd-base bound (`∀ odd B ≥ 3`, including Balanced Ternary `B = 3`):
`2 * |x| ≤ B ^ (sTop B x + 1) - 1` (hence `2 * |x| < B ^ (sTop B x + 1)`). -/
theorem sb_two_mul_natAbs_le_pred_pow {B : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) (x : ℤ) :
    2 * x.natAbs ≤ B ^ (sTop B x + 1) - 1 := by
  have h1 := sb_natAbs_bound hB x
  have hB1 : B - 1 = (B / 2) * 2 := by omega
  rw [hB1, mul_assoc] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by omega : 0 < B / 2)

theorem sb_two_mul_natAbs_lt {B : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) (x : ℤ) :
    2 * x.natAbs < B ^ (sTop B x + 1) := by
  have h1 := sb_two_mul_natAbs_le_pred_pow hB hodd x
  have hpow : 1 ≤ B ^ (sTop B x + 1) := Nat.one_le_pow _ _ (by omega)
  omega

private theorem pow_odd_mod_two {B : ℕ} (hodd : B % 2 = 1) (k : ℕ) : B ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hodd]

/-- Sharp odd-base converse (`∀ odd B ≥ 3`): `2 * |x| < B ^ (m + 1) → sTop B x ≤ m`! -/
theorem sTop_le_of_two_mul_natAbs_lt {B : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) :
    ∀ {m : ℕ} {x : ℤ}, 2 * x.natAbs < B ^ (m + 1) → sTop B x ≤ m := by
  intro m; induction m with
  | zero =>
    intro x hx
    rw [pow_one] at hx
    have hq : squot B x = 0 := by
      have hd : sdig B x = x := by
        unfold sdig; dsimp only
        by_cases h0 : 0 ≤ x
        · have hmod : x % (B : ℤ) = x := Int.emod_eq_of_lt h0 (by omega)
          rw [hmod]; split_ifs <;> omega
        · have hmod : x % (B : ℤ) = x + (B : ℤ) := by
            have h1 : (x + (B : ℤ) * 1) % (B : ℤ) = x % (B : ℤ) := Int.add_mul_emod_self_left x (B : ℤ) 1
            rw [mul_one] at h1; rw [← h1]; exact Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmod]; split_ifs <;> omega
      exact squot_of_sdig_eq (by omega) hd
    rw [sTop_of_squot_zero hq]
  | succ m ih =>
    intro x hx
    by_cases hq : squot B x = 0
    · rw [sTop_of_squot_zero hq]; exact Nat.zero_le _
    · rw [sTop_of_squot_ne_zero hB hq]
      have hEq := sdig_add_mul_squot B x
      have hd := sdig_natAbs_le hB x
      rw [pow_succ'] at hx
      have hmul : B * (2 * (squot B x).natAbs) < B * (B ^ (m + 1) + 1) := by
        have h1 : ((B : ℤ) * squot B x).natAbs = B * (squot B x).natAbs := by rw [Int.natAbs_mul]; rfl
        have h2 : B * (squot B x).natAbs ≤ x.natAbs + (sdig B x).natAbs := by
          rw [← h1, show (B : ℤ) * squot B x = x - sdig B x by linarith]; omega
        have h3 : B * (2 * (squot B x).natAbs) = 2 * (B * (squot B x).natAbs) := by ring
        have h4 : B * (B ^ (m + 1) + 1) = B * B ^ (m + 1) + B := by ring
        omega
      have hqle : 2 * (squot B x).natAbs ≤ B ^ (m + 1) := by
        have := Nat.lt_of_mul_lt_mul_left hmul; omega
      have hpow_odd := pow_odd_mod_two hodd (m + 1)
      have hqlt : 2 * (squot B x).natAbs < B ^ (m + 1) := by omega
      have := ih hqlt; omega

end OddSignedBasePrimitives

/-! ## §1. Canonical Realization `SRealizes`, `sEncode` Soundness, & Chunk Decomposition -/

section OddSignedBaseRealization

inductive SRealizes (B C : ℕ) : ℤ → List (ℕ × ℤ) → ℤ → Prop
  | single (d₀ : ℤ) : sdig B d₀ = d₀ → d₀ ≠ 0 → SRealizes B C d₀ [] d₀
  | step (d₀ d₁ : ℤ) (g g_real : ℕ) (rest : List (ℕ × ℤ)) (y : ℤ) :
      sdig B d₀ = d₀ → d₀ ≠ 0 → 1 ≤ g_real → min g_real C = g →
      SRealizes B C d₁ rest y →
      SRealizes B C d₀ ((g, d₁) :: rest) (d₀ + (B : ℤ) ^ g_real * y)

theorem sRealizes_props {B C : ℕ} (hB : 3 ≤ B) (hC : 1 ≤ C) {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}
    (h : SRealizes B C d₀ rest x) :
    x ≠ 0 ∧ sdig B x = d₀ ∧ sWeight B x = rest.length + 1 ∧
    sdig B d₀ = d₀ ∧ d₀ ≠ 0 ∧
    (∀ p ∈ rest, 1 ≤ p.1 ∧ p.1 ≤ C ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0) := by
  induction h with
  | single d₀ hd hne =>
    have hq := squot_of_sdig_eq (by omega : 1 ≤ B) hd
    refine ⟨hne, hd, ?_, hd, hne, by simp⟩
    rw [sWeight_rec hB hne, hd, hq, sWeight_zero]; simp [hne]
  | step d₀ d₁ g g_real rest y hd hne hg hcap hrest ih =>
    obtain ⟨hyne, _, hywt, hd₁, hd₁ne, hrest_p⟩ := ih
    have htop0 : sTop B d₀ < g_real := by
      rw [sTop_of_squot_zero (squot_of_sdig_eq (by omega) hd)]; exact hg
    obtain ⟨hxne, hxwt, _, _, _⟩ := s_isolation hB hne hyne htop0
    have hdig : sdig B (d₀ + (B : ℤ) ^ g_real * y) = d₀ := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hg
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc, sdig_add_mul, hd]
    have hwd0 : sWeight B d₀ = 1 := by
      rw [sWeight_rec hB hne, hd, squot_of_sdig_eq (by omega) hd, sWeight_zero]; simp [hne]
    refine ⟨hxne, hdig, ?_, hd, hne, ?_⟩
    · rw [hxwt, hwd0, hywt]; simp; omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · refine ⟨?_, ?_, hd₁, hd₁ne⟩
        · subst hcap; exact Nat.le_min.mpr ⟨hg, hC⟩
        · subst hcap; exact Nat.min_le_right _ _
      · exact hrest_p p hp'

/-- Leading digit of any positive `SRealizes` integer is strictly positive (ALL `3 ≤ B`, including `B = 3`!). -/
theorem sRealizes_last_pos {B C : ℕ} (hB : 3 ≤ B) (hC : 1 ≤ C) {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}
    (h : SRealizes B C d₀ rest x) (hx : 0 < x) :
    0 < (match rest.getLast? with | none => d₀ | some p => p.2) := by
  induction h with
  | single d₀ _ _ => exact hx
  | step d₀ d₁ g g_real rest y hd hne hg _ hrest ih =>
    have hlast : (((g, d₁) :: rest).getLast?) =
        match rest.getLast? with | none => some (g, d₁) | some p => some p := by
      cases rest <;> rfl
    have hypos : 0 < y := by
      have hpow : (B : ℤ) ≤ (B : ℤ) ^ g_real := by
        have : B ^ 1 ≤ B ^ g_real := Nat.pow_le_pow_right (by omega) hg
        rw [pow_one] at this; exact_mod_cast this
      by_contra hyle
      by_cases hy0' : y = 0
      · exact (sRealizes_props hB hC hrest).1 hy0'
      · have hyle1 : y ≤ -1 := by omega
        have hleB : (B : ℤ) ^ g_real * y ≤ -(B : ℤ) := by
          have h1 : (B : ℤ) ^ g_real * y ≤ (B : ℤ) ^ g_real * (-1) :=
            Int.mul_le_mul_of_nonneg_left hyle1 (by omega)
          linarith
        have hd_hi : d₀ ≤ ((B / 2 : ℕ) : ℤ) := by have := (sdig_bounds (B := B) hB d₀).2; rwa [hd] at this
        have hBhalf : ((B / 2 : ℕ) : ℤ) < (B : ℤ) := by omega
        omega
    have ih' := ih hypos
    rw [hlast]
    cases hgl : rest.getLast? with
    | none => rw [hgl] at ih'; exact ih'
    | some p => rw [hgl] at ih'; exact ih'

theorem sRealizes_concat {B C : ℕ} (hB : 3 ≤ B) (hC : 1 ≤ C) {du dz : ℤ} {ru rz : List (ℕ × ℤ)} {A Z : ℤ}
    (h1 : SRealizes B C du ru A) (h2 : SRealizes B C dz rz Z) {g_real : ℕ} (hg : 1 ≤ g_real) :
    SRealizes B C du (ru ++ (min g_real C, dz) :: rz) (A + (B : ℤ) ^ (sTop B A + g_real) * Z) := by
  induction h1 with
  | single d₀ hd hne =>
    rw [sTop_of_squot_zero (squot_of_sdig_eq (by omega) hd), zero_add, List.nil_append]
    exact SRealizes.step d₀ dz (min g_real C) g_real rz Z hd hne hg rfl h2
  | step d₀ d₁ g gr rest y hd hne hgr hcap hrest ih =>
    have hyne := (sRealizes_props hB hC hrest).1
    have htop0 : sTop B d₀ < gr := by
      rw [sTop_of_squot_zero (squot_of_sdig_eq (by omega) hd)]; exact hgr
    have htopA := (s_isolation hB hne hyne htop0).2.2.2.1
    rw [List.cons_append, htopA]
    have heq : (d₀ + (B : ℤ) ^ gr * y) + (B : ℤ) ^ (gr + sTop B y + g_real) * Z =
        d₀ + (B : ℤ) ^ gr * (y + (B : ℤ) ^ (sTop B y + g_real) * Z) := by
      rw [show gr + sTop B y + g_real = gr + (sTop B y + g_real) by omega, pow_add]; ring
    rw [heq]
    exact SRealizes.step d₀ d₁ g gr _ _ hd hne hgr hcap ih

private theorem sEncodeAux_zero (B C f gap : ℕ) : sEncodeAux B C f gap 0 = [] := by
  cases f <;> simp [sEncodeAux]

private theorem sEncodeAux_eq {B C f₁ f₂ gap : ℕ} (hB : 3 ≤ B) {x : ℤ}
    (h₁ : x.natAbs ≤ f₁) (h₂ : x.natAbs ≤ f₂) :
    sEncodeAux B C f₁ gap x = sEncodeAux B C f₂ gap x := by
  induction f₁ generalizing f₂ gap x with
  | zero =>
    have hx : x = 0 := by omega
    subst hx; exact (sEncodeAux_zero B C f₂ gap).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hx : x = 0 := by omega
      subst hx; exact sEncodeAux_zero B C (f₁ + 1) gap
    | succ f₂ =>
      simp only [sEncodeAux]
      split_ifs with hx hd
      · rfl
      · have hlt := squot_natAbs_lt hB hx
        exact ih (f₂ := f₂) (x := squot B x) (by omega) (by omega)
      · have hlt := squot_natAbs_lt hB hx
        rw [ih (f₂ := f₂) (x := squot B x) (by omega) (by omega)]

theorem sEncode_sound {B C : ℕ} (hB : 3 ≤ B) {x : ℤ} (hx : x ≠ 0) :
    SRealizes B C (sEncode B C x).1 (sEncode B C x).2 (sStrip B x) := by
  have haux : ∀ (n : ℕ) (d₀ : ℤ) (gap : ℕ) (q : ℤ), q.natAbs ≤ n →
      sdig B d₀ = d₀ → d₀ ≠ 0 → 1 ≤ gap →
      SRealizes B C d₀ (sEncodeAux B C q.natAbs gap q) (d₀ + (B : ℤ) ^ gap * q) := by
    intro n; induction n with
    | zero =>
      intro d₀ gap q hq hd hne _
      have hq0 : q = 0 := by omega
      subst hq0; simp [sEncodeAux_zero]; exact SRealizes.single d₀ hd hne
    | succ n ih =>
      intro d₀ gap q hq hd hne hgap
      by_cases hq0 : q = 0
      · subst hq0; simp [sEncodeAux_zero]; exact SRealizes.single d₀ hd hne
      · obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hq0)
        rw [hf, sEncodeAux]; simp only [hq0, ↓reduceIte]
        have hlt := squot_natAbs_lt hB hq0
        have hqeq := sdig_add_mul_squot B q
        by_cases hdq : sdig B q = 0
        · simp only [hdq, ↓reduceIte]
          rw [sEncodeAux_eq hB (by omega) le_rfl]
          have hrew : d₀ + (B : ℤ) ^ gap * q = d₀ + (B : ℤ) ^ (gap + 1) * squot B q := by
            have hq' : q = (B : ℤ) * squot B q := by linarith [hqeq, hdq]
            calc d₀ + (B : ℤ) ^ gap * q = d₀ + (B : ℤ) ^ gap * ((B : ℤ) * squot B q) :=
                  congrArg (fun t => d₀ + (B : ℤ) ^ gap * t) hq'
              _ = d₀ + (B : ℤ) ^ (gap + 1) * squot B q := by rw [pow_succ]; ring
          rw [hrew]
          exact ih d₀ (gap + 1) (squot B q) (by omega) hd hne (by omega)
        · simp only [hdq, ↓reduceIte]
          rw [sEncodeAux_eq hB (by omega) le_rfl]
          have hrew : d₀ + (B : ℤ) ^ gap * q = d₀ + (B : ℤ) ^ gap * (sdig B q + (B : ℤ) ^ 1 * squot B q) := by
            rw [pow_one, hqeq]
          rw [hrew]
          exact SRealizes.step d₀ (sdig B q) (min gap C) gap _ _ hd hne hgap rfl
            (ih (sdig B q) 1 (squot B q) (by omega) (sdig_idempotent B q) hdq le_rfl)
  obtain ⟨_, hds, hne, _, _⟩ := sStrip_spec hB hx
  unfold sEncode; dsimp only
  have h1 := haux (squot B (sStrip B x)).natAbs (sdig B (sStrip B x)) 1 (squot B (sStrip B x))
    le_rfl (sdig_idempotent B _) hds le_rfl
  rw [pow_one, sdig_add_mul_squot] at h1
  rw [sEncodeAux_eq hB le_rfl (le_of_lt (squot_natAbs_lt hB hne))] at h1
  exact h1

-- === Chunk Value, Top, & First-Cap Splitter ===

def sbChunkVal (B : ℕ) : ℤ → List (ℕ × ℤ) → ℤ
  | d₀, [] => d₀
  | d₀, (g, d₁) :: rest => d₀ + (B : ℤ) ^ g * sbChunkVal B d₁ rest

def sbChunkTop : List (ℕ × ℤ) → ℕ
  | [] => 0
  | (g, _) :: rest => g + sbChunkTop rest

theorem sbChunkVal_props {B : ℕ} (hB : 3 ≤ B) :
    ∀ {d₀ : ℤ} {c : List (ℕ × ℤ)}, sdig B d₀ = d₀ → d₀ ≠ 0 →
      (∀ p ∈ c, 1 ≤ p.1 ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0) →
      sbChunkVal B d₀ c ≠ 0 ∧ sTop B (sbChunkVal B d₀ c) = sbChunkTop c ∧ sdig B (sbChunkVal B d₀ c) = d₀ := by
  intro d₀ c; induction c generalizing d₀ with
  | nil =>
    intro hd hne _
    exact ⟨hne, sTop_of_squot_zero (squot_of_sdig_eq (by omega) hd), hd⟩
  | cons p tl ih =>
    intro hd hne hrest
    rcases p with ⟨g, d₁⟩
    have hp := hrest (g, d₁) (List.mem_cons_self ..)
    obtain ⟨hyne, hytop, _⟩ := ih hp.2.1 hp.2.2 (fun q hq => hrest q (List.mem_cons_of_mem _ hq))
    have htop0 : sTop B d₀ < g := by rw [sTop_of_squot_zero (squot_of_sdig_eq (by omega) hd)]; exact hp.1
    obtain ⟨hne', _, _, htop', _⟩ := s_isolation hB hne hyne htop0
    have hdig' : sdig B (d₀ + (B : ℤ) ^ g * sbChunkVal B d₁ tl) = d₀ := by
      have hg1 : 1 ≤ g := hp.1
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hg1
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc, sdig_add_mul, hd]
    exact ⟨hne', by simp [sbChunkVal, sbChunkTop, htop', hytop], hdig'⟩

theorem sRealizes_no_cap {B C : ℕ} {d₀ : ℤ} {c : List (ℕ × ℤ)} {x : ℤ}
    (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < C) (h : SRealizes B C d₀ c x) :
    x = sbChunkVal B d₀ c := by
  induction c generalizing d₀ x with
  | nil => cases h; rfl
  | cons p tl ih =>
    rcases p with ⟨g, d₁⟩
    cases h with
    | step _ _ _ gr _ y _ _ _ hcap hrest =>
      have hp := hc (g, d₁) (List.mem_cons_self ..)
      have hgr : gr = g := by omega
      subst hgr
      rw [sbChunkVal, ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) hrest]

theorem sRealizes_split {B C : ℕ} {d₀ d₁ : ℤ} {c rest : List (ℕ × ℤ)} {x : ℤ}
    (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < C)
    (h : SRealizes B C d₀ (c ++ (C, d₁) :: rest) x) :
    ∃ gr ≥ C, ∃ y, SRealizes B C d₁ rest y ∧
      x = sbChunkVal B d₀ c + (B : ℤ) ^ (sbChunkTop c + gr) * y := by
  induction c generalizing d₀ x with
  | nil =>
    cases h with
    | step _ _ _ gr _ y _ _ _ hcap hrest =>
      exact ⟨gr, by omega, y, hrest, by simp [sbChunkVal, sbChunkTop]⟩
  | cons p tl ih =>
    rcases p with ⟨g, d'⟩
    cases h with
    | step _ _ _ gr0 _ y0 _ _ _ hcap hrest =>
      have hp := hc (g, d') (List.mem_cons_self ..)
      have hgr0 : gr0 = g := by omega
      subst gr0
      obtain ⟨gr, hgrC, y, hy, hy0⟩ := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) hrest
      refine ⟨gr, hgrC, y, hy, ?_⟩
      simp only [sbChunkVal, sbChunkTop, hy0]
      rw [show g + sbChunkTop tl + gr = g + (sbChunkTop tl + gr) by omega, pow_add]; ring

def sbSplitFirst (C : ℕ) : List (ℕ × ℤ) → List (ℕ × ℤ) × Option (ℤ × List (ℕ × ℤ))
  | [] => ([], none)
  | (g, d) :: tl =>
    if g = C then ([], some (d, tl))
    else
      let r := sbSplitFirst C tl
      ((g, d) :: r.1, r.2)

theorem sbSplitFirst_spec {B C : ℕ} {rest : List (ℕ × ℤ)}
    (h : ∀ p ∈ rest, 1 ≤ p.1 ∧ p.1 ≤ C ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0) :
    (∀ p ∈ (sbSplitFirst C rest).1, 1 ≤ p.1 ∧ p.1 < C ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0) ∧
    (match (sbSplitFirst C rest).2 with
     | none => rest = (sbSplitFirst C rest).1
     | some (d₁, rest1) =>
         rest = (sbSplitFirst C rest).1 ++ (C, d₁) :: rest1 ∧
         sdig B d₁ = d₁ ∧ d₁ ≠ 0 ∧
         ∀ p ∈ rest1, 1 ≤ p.1 ∧ p.1 ≤ C ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0) := by
  induction rest with
  | nil => simp [sbSplitFirst]
  | cons p tl ih =>
    rcases p with ⟨g, d⟩
    have hp := h (g, d) (List.mem_cons_self ..)
    have htl := fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [sbSplitFirst]
    split_ifs with hg
    · subst hg; exact ⟨by simp, ⟨rfl, hp.2.2.1, hp.2.2.2, htl⟩⟩
    · obtain ⟨h1, h2⟩ := ih htl
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hp.1, by omega, hp.2.2.1, hp.2.2.2⟩
        · exact h1 q hq'
      · cases hsp : (sbSplitFirst C tl).2 with
        | none => rw [hsp] at h2; exact congrArg ((g, d) :: ·) h2
        | some dr => rcases dr with ⟨d₁, rest1⟩; rw [hsp] at h2; exact ⟨congrArg ((g, d) :: ·) h2.1, h2.2⟩

end OddSignedBaseRealization

/-! ## §2. Universal Backward `B = 3^b` (`∀ b ≥ 1`, `2^v < 3 * B^(C - 2)`) Carry-Isolation Theorems -/

section BackwardSignedBaseThreePowBIsolation

/-- **Universal Backward Upper-Chunk Carry Isolation (`∀ b ≥ 1`, `B = 3^b`, `2^v < 3 * B^(C-2)`)**:
multiplying an uncapped chunk + tail by `S = 3^(b-1) * 2^v` isolates cleanly with ZERO carry/borrow! -/
theorem sb_bwd_mul_carry_isolation {B b C v : ℕ} (hB : B = 3 ^ b) (hb : 1 ≤ b) (hC : 3 ≤ C)
    (hv : 2 ^ v < 3 * B ^ (C - 2))
    {d₀ d₁ : ℤ} {c rest : List (ℕ × ℤ)} {x : ℤ}
    (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < C)
    (h : SRealizes B C d₀ (c ++ (C, d₁) :: rest) x) :
    let A := sbChunkVal B d₀ c
    let t := sbChunkTop c
    let S := 3 ^ (b - 1) * 2 ^ v
    let U := (S : ℤ) * A
    U ≠ 0 ∧ sTop B U ≤ t + C - 1 ∧
    ∃ gr ≥ C, ∃ y, SRealizes B C d₁ rest y ∧ y ≠ 0 ∧
      (S : ℤ) * x = U + (B : ℤ) ^ (t + gr) * ((S : ℤ) * y) ∧
      sWeight B ((S : ℤ) * x) = sWeight B U + sWeight B ((S : ℤ) * y) ∧
      sVal B ((S : ℤ) * x) = sVal B U := by
  have hB3 : 3 ≤ B := by
    rw [hB]; exact le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
  have hBodd : B % 2 = 1 := by rw [hB]; exact pow_odd_mod_two (by decide) b
  have hC1 : 1 ≤ C := by omega
  obtain ⟨_, _, _, hd₀, hd₀ne, hrest_all⟩ := sRealizes_props hB3 hC1 h
  have hc_full : ∀ p ∈ c, 1 ≤ p.1 ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0 := by
    intro p hp; have ha := hrest_all p (List.mem_append_left _ hp); exact ⟨ha.1, ha.2.2.1, ha.2.2.2⟩
  set A := sbChunkVal B d₀ c
  obtain ⟨hAne, hAtop, _⟩ := sbChunkVal_props hB3 hd₀ hd₀ne hc_full
  set t := sbChunkTop c
  set S := 3 ^ (b - 1) * 2 ^ v
  set U : ℤ := (S : ℤ) * A
  have hS_pos : 0 < S := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hUne : U ≠ 0 := mul_ne_zero (by omega) hAne
  have hU_abs_lt : 2 * U.natAbs < B ^ (t + C) := by
    have hA_lt := sb_two_mul_natAbs_lt hB3 hBodd A
    rw [hAtop] at hA_lt
    have hUnat : U.natAbs = S * A.natAbs := by dsimp only [U]; rw [Int.natAbs_mul]; rfl
    have h3B : 3 ^ (b - 1) * 3 = B := by
      rw [hB, ← pow_succ, show b - 1 + 1 = b by omega]
    calc 2 * U.natAbs = 3 ^ (b - 1) * 2 ^ v * (2 * A.natAbs) := by rw [hUnat]; dsimp only [S]; ring
      _ < 3 ^ (b - 1) * 2 ^ v * B ^ (t + 1) := Nat.mul_lt_mul_of_pos_left hA_lt hS_pos
      _ < 3 ^ (b - 1) * (3 * B ^ (C - 2)) * B ^ (t + 1) := by
          have h1 := Nat.mul_lt_mul_of_pos_left hv (Nat.pow_pos (by decide : 0 < 3) (n := b - 1))
          exact Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega))
      _ = (3 ^ (b - 1) * 3) * (B ^ (C - 2) * B ^ (t + 1)) := by ring
      _ = B * B ^ (C - 2 + (t + 1)) := by rw [h3B, ← pow_add]
      _ = B ^ (t + C) := by rw [← pow_succ', show C - 2 + (t + 1) + 1 = t + C by omega]
  have hUtop : sTop B U ≤ t + C - 1 := by
    apply sTop_le_of_two_mul_natAbs_lt hB3 hBodd
    rw [show t + C - 1 + 1 = t + C by omega]; exact hU_abs_lt
  obtain ⟨gr, hgrC, y, hy, hx_eq⟩ := sRealizes_split hc h
  have hyne := (sRealizes_props hB3 hC1 hy).1
  have hSy_ne : (S : ℤ) * y ≠ 0 := mul_ne_zero (by omega) hyne
  have hSx_eq : (S : ℤ) * x = U + (B : ℤ) ^ (t + gr) * ((S : ℤ) * y) := by
    rw [hx_eq]; dsimp only [U]; ring
  obtain ⟨_, hwt, hval, _, _⟩ := s_isolation hB3 hUne hSy_ne (by omega : sTop B U < t + gr)
  exact ⟨hUne, hUtop, gr, hgrC, y, hy, hyne, hSx_eq, hSx_eq ▸ hwt, hSx_eq ▸ hval⟩

/-- **Universal Backward Syracuse Bottom-Chunk Carry Isolation (`∀ b ≥ 1`, `B = 3^b`, `2^v < 3 * B^(C-2)`)**:
for any backward step `2^v * y = 3 * x + 1` with `3 ∤ x` and `y` having a capped gap `C`,
`bOut = (2^v * A - 1) / 3` is an exact integer with `bOut % 3 ≠ 0`, `sTop B bOut + 1 ≤ t + C - 1`,
and `x = bOut + B ^ (t + gr - 1) * (3^(b-1) * 2^v * z)` isolates with ZERO carry and ZERO borrow! -/
theorem sb_bwd_syr_carry_isolation {B b C v : ℕ} (hB : B = 3 ^ b) (hb : 1 ≤ b) (hC : 3 ≤ C)
    (hv1 : 1 ≤ v) (hv : 2 ^ v < 3 * B ^ (C - 2))
    {d₀ d₁ : ℤ} {c rest : List (ℕ × ℤ)} {x y : ℕ}
    (hstep : 2 ^ v * y = 3 * x + 1) (hx3 : x % 3 ≠ 0)
    (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < C)
    (h : SRealizes B C d₀ (c ++ (C, d₁) :: rest) (y : ℤ)) :
    let A := sbChunkVal B d₀ c
    let t := sbChunkTop c
    let S := 3 ^ (b - 1) * 2 ^ v
    let bOut : ℤ := ((2 : ℤ) ^ v * A - 1) / 3
    ((2 : ℤ) ^ v * A - 1) % 3 = 0 ∧ bOut % 3 ≠ 0 ∧ bOut ≠ 0 ∧ sdig B bOut ≠ 0 ∧
    sTop B bOut + 1 ≤ t + C - 1 ∧
    ∃ gr ≥ C, ∃ z, SRealizes B C d₁ rest z ∧ z ≠ 0 ∧
      (x : ℤ) = bOut + (B : ℤ) ^ (t + gr - 1) * ((S : ℤ) * z) ∧
      sWeight B (x : ℤ) = sWeight B bOut + sWeight B ((S : ℤ) * z) := by
  have hB3 : 3 ≤ B := by
    rw [hB]; exact le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
  have hBodd : B % 2 = 1 := by rw [hB]; exact pow_odd_mod_two (by decide) b
  have hB3div : B % 3 = 0 := by
    rw [hB, show b = (b - 1) + 1 by omega, pow_succ]; omega
  have h3B : (3 : ℤ) * ((3 ^ (b - 1) : ℕ) : ℤ) = (B : ℤ) := by
    have : 3 * 3 ^ (b - 1) = B := by rw [hB, ← pow_succ', show b - 1 + 1 = b by omega]
    exact_mod_cast this
  have hC1 : 1 ≤ C := by omega
  obtain ⟨_, _, _, hd₀, hd₀ne, hrest_all⟩ := sRealizes_props hB3 hC1 h
  have hc_full : ∀ p ∈ c, 1 ≤ p.1 ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0 := by
    intro p hp; have ha := hrest_all p (List.mem_append_left _ hp); exact ⟨ha.1, ha.2.2.1, ha.2.2.2⟩
  set A := sbChunkVal B d₀ c
  obtain ⟨_, hAtop, _⟩ := sbChunkVal_props hB3 hd₀ hd₀ne hc_full
  set t := sbChunkTop c
  set S := 3 ^ (b - 1) * 2 ^ v
  set bOut : ℤ := ((2 : ℤ) ^ v * A - 1) / 3
  obtain ⟨gr, hgrC, z, hz, hy_eq⟩ := sRealizes_split hc h
  have hzne := (sRealizes_props hB3 hC1 hz).1
  have hS_pos : 0 < S := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hSz_ne : (S : ℤ) * z ≠ 0 := mul_ne_zero (by omega) hzne
  have hstep_z : (2 : ℤ) ^ v * (y : ℤ) - 1 = 3 * (x : ℤ) := by
    have : ((2 ^ v * y : ℕ) : ℤ) = ((3 * x + 1 : ℕ) : ℤ) := by exact_mod_cast hstep
    push_cast at this; linarith
  have hpow_fac : (2 : ℤ) ^ v * (B : ℤ) ^ (t + gr) = 3 * ((B : ℤ) ^ (t + gr - 1) * (S : ℤ)) := by
    have hexp : t + gr = (t + gr - 1) + 1 := by omega
    rw [hexp, pow_succ]
    calc (2 : ℤ) ^ v * ((B : ℤ) ^ (t + gr - 1) * (B : ℤ))
        = (2 : ℤ) ^ v * ((B : ℤ) ^ (t + gr - 1) * (3 * ((3 ^ (b - 1) : ℕ) : ℤ))) := by rw [← h3B]
      _ = 3 * ((B : ℤ) ^ (t + gr - 1) * (((3 ^ (b - 1) : ℕ) : ℤ) * (2 : ℤ) ^ v)) := by ring
      _ = 3 * ((B : ℤ) ^ (t + gr - 1) * (S : ℤ)) := by dsimp only [S]; push_cast; ring
  have h3_eq : (2 : ℤ) ^ v * A - 1 = 3 * ((x : ℤ) - (B : ℤ) ^ (t + gr - 1) * ((S : ℤ) * z)) := by
    have h1 : (2 : ℤ) ^ v * (y : ℤ) - 1 = ((2 : ℤ) ^ v * A - 1) + ((2 : ℤ) ^ v * (B : ℤ) ^ (t + gr)) * z := by
      rw [hy_eq]; ring
    rw [hstep_z, hpow_fac] at h1; linarith
  have hdiv3 : ((2 : ℤ) ^ v * A - 1) % 3 = 0 := by rw [h3_eq]; exact Int.mul_emod_right 3 _
  have hx_eq : (x : ℤ) = bOut + (B : ℤ) ^ (t + gr - 1) * ((S : ℤ) * z) := by
    have hb_eq : bOut = (x : ℤ) - (B : ℤ) ^ (t + gr - 1) * ((S : ℤ) * z) := by
      dsimp only [bOut]; rw [h3_eq]; exact Int.mul_ediv_cancel_left _ (by decide)
    linarith
  have hbOut_mod3 : bOut % 3 ≠ 0 := by
    have h3B_z : (3 : ℤ) ∣ (B : ℤ) := Int.dvd_of_emod_eq_zero (by exact_mod_cast hB3div)
    have hpow_m3 : ((B : ℤ) ^ (t + gr - 1) * ((S : ℤ) * z)) % 3 = 0 := by
      rw [show t + gr - 1 = (t + gr - 2) + 1 by omega, pow_succ', mul_assoc]
      rcases h3B_z with ⟨k, hk⟩
      rw [hk, mul_assoc]; exact Int.mul_emod_right 3 _
    have hx_m3 : (x : ℤ) % 3 = bOut % 3 := by
      rw [hx_eq, Int.add_emod, hpow_m3, add_zero, Int.emod_emod]
    omega
  have hbOut_ne : bOut ≠ 0 := by intro h0; rw [h0] at hbOut_mod3; simp at hbOut_mod3
  have hbOut_dig : sdig B bOut ≠ 0 := by
    intro h0; have := sdig_mod_three hB3div bOut; rw [h0] at this; omega
  have hbOut_top : sTop B bOut + 1 ≤ t + C - 1 := by
    have h3bOut : 3 * bOut = (2 : ℤ) ^ v * A - 1 := by
      have := Int.mul_ediv_add_emod ((2 : ℤ) ^ v * A - 1) 3
      rw [hdiv3, add_zero] at this; exact this
    have h6_le : 6 * bOut.natAbs < 3 * B ^ (t + C - 1) := by
      have hA_le := sb_two_mul_natAbs_le_pred_pow hB3 hBodd A
      rw [hAtop] at hA_le
      have h3abs : 3 * bOut.natAbs ≤ 2 ^ v * A.natAbs + 1 := by
        have h1 : (3 * bOut).natAbs = 3 * bOut.natAbs := by rw [Int.natAbs_mul]; rfl
        have h2 : ((2 : ℤ) ^ v * A).natAbs = 2 ^ v * A.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
        rw [← h1, h3bOut]; omega
      have h2v_ge2 : 2 ≤ 2 ^ v := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv1)
      have hpow_ge1 : 1 ≤ B ^ (t + 1) := Nat.one_le_pow _ _ (by omega)
      have h2A : 2 * (2 ^ v * A.natAbs) + 2 ≤ 2 ^ v * B ^ (t + 1) := by
        have h1 : 2 ^ v * (2 * A.natAbs) ≤ 2 ^ v * (B ^ (t + 1) - 1) := Nat.mul_le_mul_left _ hA_le
        have h2 : 2 ^ v * (B ^ (t + 1) - 1) + 2 ^ v = 2 ^ v * B ^ (t + 1) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hpow_ge1]
        have h3 : 2 * (2 ^ v * A.natAbs) = 2 ^ v * (2 * A.natAbs) := by ring
        omega
      calc 6 * bOut.natAbs = 2 * (3 * bOut.natAbs) := by ring
        _ ≤ 2 * (2 ^ v * A.natAbs + 1) := Nat.mul_le_mul_left 2 h3abs
        _ = 2 * (2 ^ v * A.natAbs) + 2 := by ring
        _ ≤ 2 ^ v * B ^ (t + 1) := h2A
        _ < (3 * B ^ (C - 2)) * B ^ (t + 1) := Nat.mul_lt_mul_of_pos_right hv (Nat.pow_pos (by omega))
        _ = 3 * (B ^ (C - 2) * B ^ (t + 1)) := by ring
        _ = 3 * B ^ (t + C - 1) := by rw [← pow_add, show C - 2 + (t + 1) = t + C - 1 by omega]
    have h2_lt : 2 * bOut.natAbs < B ^ (t + C - 1) := by
      have : 3 * (2 * bOut.natAbs) < 3 * B ^ (t + C - 1) := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    have htop := sTop_le_of_two_mul_natAbs_lt hB3 hBodd (m := t + C - 2)
      (by rw [show t + C - 2 + 1 = t + C - 1 by omega]; exact h2_lt)
    omega
  obtain ⟨_, hwt, _, _, _⟩ := s_isolation hB3 hbOut_ne hSz_ne (by omega : sTop B bOut < t + gr - 1)
  exact ⟨hdiv3, hbOut_mod3, hbOut_ne, hbOut_dig, hbOut_top, gr, hgrC, z, hz, hzne, hx_eq, hx_eq ▸ hwt⟩

end BackwardSignedBaseThreePowBIsolation

/-! ## §3. 100% Pure-`ℕ` Odd-Base GMP Evaluator, Multi-Chunk & Direct Checkers, & Global Escape -/

section OddPureNatGMPEvaluatorAndSoundness

/-- Compact odd-base digit encoding `encSDig B d = (d + B/2 + 1).toNat ∈ [1 .. B]` (zero = `B/2 + 1`). -/
def encSDig (B : ℕ) (d : ℤ) : ℕ := (d + ((B / 2 + 1 : ℕ) : ℤ)).toNat

/-- Canonical injective key for `(d₀, rest)` in odd centered signed base `B` with gap cap `C`. -/
def keySB (B C : ℕ) (d₀ : ℤ) (rest : List (ℕ × ℤ)) : ℕ :=
  let stride := C * (B + 1)
  rest.foldl (fun acc p => acc * stride + (p.1 - 1) * (B + 1) + encSDig B p.2) (encSDig B d₀)

def keySBNat (B C : ℕ) (e₀ : ℕ) (rest : List (ℕ × ℕ)) : ℕ :=
  let stride := C * (B + 1)
  rest.foldl (fun acc p => acc * stride + (p.1 - 1) * (B + 1) + p.2) e₀

theorem keySBNat_eq_keySB (B C : ℕ) (d₀ : ℤ) (rest : List (ℕ × ℤ)) :
    keySBNat B C (encSDig B d₀) (rest.map fun p => (p.1, encSDig B p.2)) = keySB B C d₀ rest := by
  unfold keySBNat keySB; simp only [List.foldl_map]

def keySBStep (B C acc g e : ℕ) : ℕ :=
  acc * (C * (B + 1)) + (g - 1) * (B + 1) + e

def keySBAppend (B C acc : ℕ) (rest : List (ℕ × ℕ)) : ℕ :=
  let stride := C * (B + 1)
  rest.foldl (fun a p => a * stride + (p.1 - 1) * (B + 1) + p.2) acc

theorem keySBAppend_eq_keySBNat (B C e₀ : ℕ) (rest : List (ℕ × ℕ)) :
    keySBAppend B C e₀ rest = keySBNat B C e₀ rest := rfl

theorem keySBAppend_append (B C acc : ℕ) (l₁ l₂ : List (ℕ × ℕ)) :
    keySBAppend B C acc (l₁ ++ l₂) = keySBAppend B C (keySBAppend B C acc l₁) l₂ := by
  unfold keySBAppend; exact List.foldl_append

theorem keySBAppend_cons (B C acc g e : ℕ) (l : List (ℕ × ℕ)) :
    keySBAppend B C acc ((g, e) :: l) = keySBAppend B C (keySBStep B C acc g e) l := rfl

private theorem keySBAppend_step_keySB (B C : ℕ) (d₀ d₁ : ℤ) (r₀ r₁ : List (ℕ × ℤ)) (g : ℕ) :
    keySBAppend B C (keySBStep B C (keySB B C d₀ r₀) g (encSDig B d₁))
      (r₁.map fun p => (p.1, encSDig B p.2)) =
    keySB B C d₀ (r₀ ++ (g, d₁) :: r₁) := by
  rw [← keySBNat_eq_keySB, ← keySBNat_eq_keySB, ← keySBAppend_eq_keySBNat,
    ← keySBAppend_eq_keySBNat, List.map_append, List.map_cons, keySBAppend_append, keySBAppend_cons]

-- === Pure-ℕ Sign-Magnitude Representation `(neg : Bool, mag : ℕ)` for Odd `B = 2H + 1` ===

def snVal (neg : Bool) (m : ℕ) : ℤ := if neg then -(m : ℤ) else (m : ℤ)

def snAdd (n1 : Bool) (m1 : ℕ) (n2 : Bool) (m2 : ℕ) : Bool × ℕ :=
  if n1 == n2 then (n1, m1 + m2)
  else if m2 ≤ m1 then (if m1 == m2 then false else n1, m1 - m2)
  else (n2, m2 - m1)

theorem snAdd_val (n1 : Bool) (m1 : ℕ) (n2 : Bool) (m2 : ℕ) :
    snVal (snAdd n1 m1 n2 m2).1 (snAdd n1 m1 n2 m2).2 = snVal n1 m1 + snVal n2 m2 := by
  unfold snAdd
  by_cases h : n1 = n2
  · subst h; cases n1 <;> simp [snVal]; omega
  · have hne : (n1 == n2) = false := by cases n1 <;> cases n2 <;> simp_all
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : m2 ≤ m1
    · simp only [hle, ↓reduceIte]
      by_cases heq : m1 = m2
      · subst heq; cases n1 <;> cases n2 <;> simp_all [snVal]
      · have hne2 : (m1 == m2) = false := beq_false_of_ne heq
        simp only [hne2, Bool.false_eq_true, ↓reduceIte]
        cases n1 <;> cases n2 <;> simp_all [snVal] <;> omega
    · simp only [hle, ↓reduceIte]
      cases n1 <;> cases n2 <;> simp_all [snVal] <;> omega

/-- Pure-`ℕ` odd centered signed base-`B` digit step for nonnegative `+n` (`H = B / 2`, zero = `H + 1`). -/
def sStepPos (B H n : ℕ) : ℕ × ℕ :=
  let r := n % B
  let q := n / B
  if H < r then (H + 1 + r - B, q + 1) else (H + 1 + r, q)

/-- Pure-`ℕ` odd centered signed base-`B` digit step for nonpositive `-n` (`H = B / 2`, zero = `H + 1`). -/
def sStepNeg (B H n : ℕ) : ℕ × ℕ :=
  let r := n % B
  let q := n / B
  if r == 0 then (H + 1, q)
  else if H < B - r then (H + 1 - r, q)
  else (H + 1 + B - r, q + 1)

theorem sStepPos_spec {B : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) (n : ℕ) :
    (sStepPos B (B / 2) n).1 = encSDig B (sdig B (n : ℤ)) ∧
    ((sStepPos B (B / 2) n).2 : ℤ) = squot B (n : ℤ) := by
  unfold sStepPos encSDig sdig squot; dsimp only
  have hmod : (n : ℤ) % (B : ℤ) = ((n % B : ℕ) : ℤ) := by exact_mod_cast Int.natCast_emod n B
  have hdiv : (n : ℤ) / (B : ℤ) = ((n / B : ℕ) : ℤ) := by exact_mod_cast Int.natCast_ediv n B
  have hr : n % B < B := Nat.mod_lt n (by omega)
  rw [hmod, hdiv]; split_ifs <;> constructor <;> omega

theorem sStepNeg_spec {B : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) (n : ℕ) :
    (sStepNeg B (B / 2) n).1 = encSDig B (sdig B (-(n : ℤ))) ∧
    -((sStepNeg B (B / 2) n).2 : ℤ) = squot B (-(n : ℤ)) := by
  unfold sStepNeg encSDig sdig squot; dsimp only
  have hdiv_mod : (n : ℤ) = (B : ℤ) * ((n / B : ℕ) : ℤ) + ((n % B : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod n B).symm
  have hr_lt : n % B < B := Nat.mod_lt n (by omega)
  by_cases hr0 : n % B = 0
  · have hr0z : ((n % B : ℕ) : ℤ) = 0 := by exact_mod_cast hr0
    have hneq : (-(n : ℤ)) = (B : ℤ) * (-((n / B : ℕ) : ℤ)) := by linarith
    have hm : (-(n : ℤ)) % (B : ℤ) = 0 := by rw [hneq]; exact Int.mul_emod_right _ _
    have hd : (-(n : ℤ)) / (B : ℤ) = -((n / B : ℕ) : ℤ) := by
      rw [hneq]; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hm, hd]; simp [hr0]; split_ifs <;> omega
  · have hsub : ((B - n % B : ℕ) : ℤ) = (B : ℤ) - ((n % B : ℕ) : ℤ) := by omega
    have hneq : (-(n : ℤ)) = ((B - n % B : ℕ) : ℤ) + (B : ℤ) * (-((n / B + 1 : ℕ) : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_one]; linarith
    have hm : (-(n : ℤ)) % (B : ℤ) = ((B - n % B : ℕ) : ℤ) := by
      rw [hneq, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hd : (-(n : ℤ)) / (B : ℤ) = -((n / B + 1 : ℕ) : ℤ) := by
      rw [hneq, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    rw [hm, hd]
    simp only [beq_iff_eq, hr0, ↓reduceIte]
    split_ifs <;> constructor <;> omega

def sWeightNatAux (B H : ℕ) (neg : Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n =>
    if n == 0 then 0
    else
      let st := if neg then sStepNeg B H n else sStepPos B H n
      (if st.1 == H + 1 then 0 else 1) + sWeightNatAux B H neg f st.2

def sTopNatAux (B H : ℕ) (neg : Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n =>
    let st := if neg then sStepNeg B H n else sStepPos B H n
    if st.2 == 0 then 0 else 1 + sTopNatAux B H neg f st.2

def sValNatAux (B H : ℕ) (neg : Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n =>
    if n == 0 then 0
    else
      let st := if neg then sStepNeg B H n else sStepPos B H n
      if st.1 == H + 1 then 1 + sValNatAux B H neg f st.2 else 0

def sStripNatAux (B H : ℕ) (neg : Bool) : ℕ → ℕ → ℕ
  | 0, n => n
  | f + 1, n =>
    if n == 0 then 0
    else
      let st := if neg then sStepNeg B H n else sStepPos B H n
      if st.1 == H + 1 then sStripNatAux B H neg f st.2 else n

def sEncodeNatRestAux (B H C : ℕ) (neg : Bool) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | f + 1, gap, n =>
    if n == 0 then []
    else
      let st := if neg then sStepNeg B H n else sStepPos B H n
      if st.1 == H + 1 then sEncodeNatRestAux B H C neg f (gap + 1) st.2
      else (min gap C, st.1) :: sEncodeNatRestAux B H C neg f 1 st.2

def sEncodeNat (B H C : ℕ) (neg : Bool) (n : ℕ) : ℕ × List (ℕ × ℕ) :=
  let m := sStripNatAux B H neg n n
  let st := if neg then sStepNeg B H m else sStepPos B H m
  (st.1, sEncodeNatRestAux B H C neg m 1 st.2)

private theorem sStep_spec_both {B : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) (neg : Bool) (n : ℕ) :
    let st := if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n
    st.1 = encSDig B (sdig B (snVal neg n)) ∧
    snVal neg st.2 = squot B (snVal neg n) ∧
    (st.1 = B / 2 + 1 ↔ sdig B (snVal neg n) = 0) := by
  dsimp only
  have h1 : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 = encSDig B (sdig B (snVal neg n)) ∧
      snVal neg (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).2 = squot B (snVal neg n) := by
    cases neg
    · simpa [snVal] using sStepPos_spec hB hodd n
    · simpa [snVal] using sStepNeg_spec hB hodd n
  refine ⟨h1.1, h1.2, ?_⟩
  rw [h1.1]; unfold encSDig
  obtain ⟨hlo, hhi⟩ := sdig_bounds hB (snVal neg n)
  omega

private theorem snVal_eq_zero_iff (neg : Bool) (n : ℕ) : snVal neg n = 0 ↔ n = 0 := by
  cases neg <;> simp [snVal]

private theorem snVal_natAbs (neg : Bool) (n : ℕ) : (snVal neg n).natAbs = n := by
  cases neg <;> simp [snVal]

theorem sWeightNatAux_eq {B : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) (neg : Bool) :
    ∀ f n, sWeightNatAux B (B / 2) neg f n = sWeightAux B f (snVal neg n) := by
  intro f; induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro n
    simp only [sWeightNatAux, sWeightAux, beq_iff_eq, snVal_eq_zero_iff]
    by_cases hn : n = 0
    · simp [hn]
    · obtain ⟨_, hq, h0⟩ := sStep_spec_both hB hodd neg n
      by_cases hsd : sdig B (snVal neg n) = 0
      · have he : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 = B / 2 + 1 := h0.mpr hsd
        simp only [hn, he, ↓reduceIte, hsd, zero_add]; rw [← hq, ih]
      · have he : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 ≠ B / 2 + 1 := fun h => hsd (h0.mp h)
        simp only [hn, he, ↓reduceIte, hsd]; rw [← hq, ih]

theorem sTopNatAux_eq {B : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) (neg : Bool) :
    ∀ f n, sTopNatAux B (B / 2) neg f n = sTopAux B f (snVal neg n) := by
  intro f; induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro n
    simp only [sTopNatAux, sTopAux, beq_iff_eq]
    obtain ⟨_, hq, _⟩ := sStep_spec_both hB hodd neg n
    by_cases h0 : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).2 = 0
    · have hq0 : squot B (snVal neg n) = 0 := by rw [← hq, h0]; cases neg <;> rfl
      simp [h0, hq0]
    · have hqne : squot B (snVal neg n) ≠ 0 := by rw [← hq]; exact (snVal_eq_zero_iff neg _).not.mpr h0
      simp only [h0, hqne, ↓reduceIte]; rw [← hq, ih]

theorem sValNatAux_eq {B : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) (neg : Bool) :
    ∀ f n, sValNatAux B (B / 2) neg f n = sValAux B f (snVal neg n) := by
  intro f; induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro n
    simp only [sValNatAux, sValAux, beq_iff_eq, snVal_eq_zero_iff]
    by_cases hn : n = 0
    · simp [hn]
    · obtain ⟨_, hq, h0⟩ := sStep_spec_both hB hodd neg n
      by_cases hsd : sdig B (snVal neg n) = 0
      · have he : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 = B / 2 + 1 := h0.mpr hsd
        simp only [hn, he, ↓reduceIte, hsd, ne_eq, not_true_eq_false, or_self]; rw [← hq, ih]
      · have he : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 ≠ B / 2 + 1 := fun h => hsd (h0.mp h)
        simp [hn, he, hsd]

theorem sStripNatAux_eq {B : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) (neg : Bool) :
    ∀ f n, snVal neg (sStripNatAux B (B / 2) neg f n) = sStripAux B f (snVal neg n) := by
  intro f; induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro n
    simp only [sStripNatAux, sStripAux, beq_iff_eq, snVal_eq_zero_iff]
    by_cases hn : n = 0
    · simp [hn, snVal]
    · obtain ⟨_, hq, h0⟩ := sStep_spec_both hB hodd neg n
      by_cases hsd : sdig B (snVal neg n) = 0
      · have he : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 = B / 2 + 1 := h0.mpr hsd
        simp only [hn, he, ↓reduceIte, hsd, ne_eq, not_true_eq_false, or_self]; rw [← hq, ih]
      · have he : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 ≠ B / 2 + 1 := fun h => hsd (h0.mp h)
        simp [hn, he, hsd]

theorem sEncodeNatRestAux_eq {B C : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) (neg : Bool) :
    ∀ f gap n, sEncodeNatRestAux B (B / 2) C neg f gap n =
      (sEncodeAux B C f gap (snVal neg n)).map (fun p => (p.1, encSDig B p.2)) := by
  intro f; induction f with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro gap n
    simp only [sEncodeNatRestAux, sEncodeAux, beq_iff_eq, snVal_eq_zero_iff]
    by_cases hn : n = 0
    · simp [hn]
    · obtain ⟨hdig, hq, h0⟩ := sStep_spec_both hB hodd neg n
      by_cases hsd : sdig B (snVal neg n) = 0
      · have he : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 = B / 2 + 1 := h0.mpr hsd
        simp only [hn, he, ↓reduceIte, hsd]; rw [← hq, ih]
      · have he : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 ≠ B / 2 + 1 := fun h => hsd (h0.mp h)
        simp only [hn, he, ↓reduceIte, hsd, List.map_cons]; rw [hdig, ← hq, ih]

theorem sEncodeNat_eq {B C : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) (neg : Bool) (n : ℕ) :
    sEncodeNat B (B / 2) C neg n =
      (encSDig B (sEncode B C (snVal neg n)).1,
       (sEncode B C (snVal neg n)).2.map (fun p => (p.1, encSDig B p.2))) := by
  unfold sEncodeNat sEncode; dsimp only
  have hm : snVal neg (sStripNatAux B (B / 2) neg n n) = sStrip B (snVal neg n) := by
    rw [sStripNatAux_eq hB hodd neg n n]; unfold sStrip; rw [snVal_natAbs]
  have hmn : (sStrip B (snVal neg n)).natAbs = sStripNatAux B (B / 2) neg n n := by
    rw [← hm, snVal_natAbs]
  obtain ⟨hdig, hq, _⟩ := sStep_spec_both hB hodd neg (sStripNatAux B (B / 2) neg n n)
  rw [hm] at hdig hq
  rw [hdig, hmn, sEncodeNatRestAux_eq hB hodd neg, hq]

-- === Single-Pass Positive-Integer Key & Weight-1 Detectors ===

def sKeyPosRest (B H C : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | _, 0, acc, _, _ => some acc
  | maxExtra, f + 1, acc, gap, n =>
    if n == 0 then some acc
    else
      let st := sStepPos B H n
      if st.1 == H + 1 then sKeyPosRest B H C maxExtra f acc (gap + 1) st.2
      else match maxExtra with
        | 0 => none
        | me + 1 => sKeyPosRest B H C me f (keySBStep B C acc (min gap C) st.1) 1 st.2

/-- Single-pass key computation for positive `x` with `3 ∤ x` (`sdig B x ≠ 0`) and `sWeight B x ≤ W`. -/
def sKeyPosCop3 (B H C W x : ℕ) : Option ℕ :=
  let st := sStepPos B H x
  sKeyPosRest B H C (W - 1) x st.1 1 st.2

/-- Single-pass weight-`1` detector returning `some (sVal B n, encSDig B (sEncode B C n).1)`. -/
def sSinglePos (B H : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _ => none
  | f + 1, v, n =>
    if n == 0 then none
    else
      let st := sStepPos B H n
      if st.1 == H + 1 then sSinglePos B H f (v + 1) st.2
      else if st.2 == 0 then some (v, st.1)
      else none

private theorem sKeyPosRest_eq {B C : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) :
    ∀ (f maxExtra acc gap n : ℕ), n ≤ f → sWeight B (n : ℤ) ≤ maxExtra →
      sKeyPosRest B (B / 2) C maxExtra f acc gap n =
        some (keySBAppend B C acc ((sEncodeAux B C f gap (n : ℤ)).map fun p => (p.1, encSDig B p.2))) := by
  intro f; induction f with
  | zero =>
    intro maxExtra acc gap n hn _
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | succ f ih =>
    intro maxExtra acc gap n hn hw
    simp only [sKeyPosRest, sEncodeAux, beq_iff_eq]
    by_cases hn0 : n = 0
    · subst hn0; rfl
    · have hnz : (n : ℤ) ≠ 0 := by omega
      obtain ⟨hdig, hq, h0⟩ := sStep_spec_both hB hodd false n
      simp only [Bool.false_eq_true, ↓reduceIte, snVal] at hdig hq h0
      have hlt := squot_natAbs_lt hB hnz
      have hqnat : (sStepPos B (B / 2) n).2 = (squot B (n : ℤ)).natAbs := by
        rw [← hq]; exact (Int.natAbs_natCast _).symm
      have hwrec := sWeight_rec hB hnz
      rw [← hq] at hwrec
      by_cases hsd : sdig B (n : ℤ) = 0
      · have he : (sStepPos B (B / 2) n).1 = B / 2 + 1 := h0.mpr hsd
        simp only [hn0, hnz, he, hsd, ↓reduceIte, ← hq]
        simp only [hsd, ↓reduceIte, zero_add] at hwrec
        exact ih maxExtra acc (gap + 1) (sStepPos B (B / 2) n).2 (by omega) (by omega)
      · have he : (sStepPos B (B / 2) n).1 ≠ B / 2 + 1 := fun h => hsd (h0.mp h)
        simp only [hn0, hnz, he, hsd, ↓reduceIte]
        simp only [hsd, ↓reduceIte] at hwrec
        cases maxExtra with
        | zero => omega
        | succ me =>
          simp only [List.map_cons, keySBAppend_cons, hdig, ← hq]
          exact ih me (keySBStep B C acc (min gap C) (encSDig B (sdig B (n : ℤ)))) 1
            (sStepPos B (B / 2) n).2 (by omega) (by omega)

private theorem sKeyPosCop3_eq {B C W x : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) (h3 : B % 3 = 0)
    (hW : 1 ≤ W) (hx_pos : 0 < x) (hx3 : x % 3 ≠ 0) (hw : sWeight B (x : ℤ) ≤ W) :
    sKeyPosCop3 B (B / 2) C W x = some (keySB B C (sEncode B C (x : ℤ)).1 (sEncode B C (x : ℤ)).2) := by
  have hx_ne : (x : ℤ) ≠ 0 := by omega
  have hx_dig : sdig B (x : ℤ) ≠ 0 := by
    intro h0; have := sdig_mod_three h3 (x : ℤ); rw [h0] at this; omega
  obtain ⟨hdig, hq, _⟩ := sStep_spec_both hB hodd false x
  simp only [Bool.false_eq_true, ↓reduceIte, snVal] at hdig hq
  have hlt := squot_natAbs_lt hB hx_ne
  have hqnat : (sStepPos B (B / 2) x).2 = (squot B (x : ℤ)).natAbs := by
    rw [← hq]; exact (Int.natAbs_natCast _).symm
  have hwrec := sWeight_rec hB hx_ne
  simp only [hx_dig, ↓reduceIte] at hwrec
  rw [← hq] at hwrec
  unfold sKeyPosCop3; dsimp only
  rw [sKeyPosRest_eq hB hodd x (W - 1) (sStepPos B (B / 2) x).1 1 (sStepPos B (B / 2) x).2 (by omega) (by omega)]
  congr 1
  unfold sEncode; dsimp only
  rw [sStrip_of_sdig_ne_zero hx_dig, hdig, hq,
    sEncodeAux_eq hB (f₁ := x) (f₂ := (x : ℤ).natAbs) (by omega) (by omega),
    keySBAppend_eq_keySBNat, keySBNat_eq_keySB]

private theorem sSinglePos_eq {B C : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) :
    ∀ (f v n : ℕ), 0 < n → n ≤ f → sWeight B (n : ℤ) = 1 →
      sSinglePos B (B / 2) f v n = some (v + sVal B (n : ℤ), encSDig B (sEncode B C (n : ℤ)).1) := by
  intro f; induction f with
  | zero => intro _ n hpos _ _; omega
  | succ f ih =>
    intro v n hpos hle hw
    have hnz : (n : ℤ) ≠ 0 := by omega
    obtain ⟨hdig, hq, h0⟩ := sStep_spec_both hB hodd false n
    simp only [Bool.false_eq_true, ↓reduceIte, snVal] at hdig hq h0
    have hlt := squot_natAbs_lt hB hnz
    have hqnat : (sStepPos B (B / 2) n).2 = (squot B (n : ℤ)).natAbs := by
      rw [← hq]; exact (Int.natAbs_natCast _).symm
    have hwrec := sWeight_rec hB hnz
    rw [← hq] at hwrec
    simp only [sSinglePos, beq_iff_eq, show n ≠ 0 by omega, ↓reduceIte]
    by_cases hsd : sdig B (n : ℤ) = 0
    · have he : (sStepPos B (B / 2) n).1 = B / 2 + 1 := h0.mpr hsd
      simp only [he, ↓reduceIte]
      simp only [hsd, ↓reduceIte, zero_add] at hwrec
      have hqpos : 0 < (sStepPos B (B / 2) n).2 := by
        by_contra h0'; have hq0 : squot B (n : ℤ) = 0 := by rw [← hq]; omega
        have := sdig_add_mul_squot B (n : ℤ); rw [hsd, hq0] at this; omega
      rw [ih (v + 1) (sStepPos B (B / 2) n).2 hqpos (by omega) (by omega)]
      congr 1; ext
      · rw [sVal_of_sdig_eq_zero hB hnz hsd, ← hq]; omega
      · unfold sEncode; dsimp only; rw [sStrip_of_sdig_eq_zero hB hnz hsd, ← hq]
    · have he : (sStepPos B (B / 2) n).1 ≠ B / 2 + 1 := fun h => hsd (h0.mp h)
      simp only [he, ↓reduceIte]
      simp only [hsd, ↓reduceIte] at hwrec
      have hq0 : (sStepPos B (B / 2) n).2 = 0 := by
        by_contra hqne
        have := sWeight_pos hB (by omega : ((sStepPos B (B / 2) n).2 : ℤ) ≠ 0)
        omega
      simp only [hq0, ↓reduceIte]
      congr 1; ext
      · rw [sVal_of_sdig_ne_zero hsd]; omega
      · unfold sEncode; dsimp only; rw [sStrip_of_sdig_ne_zero hsd, hdig]

-- === Pure-ℕ SBUpEntry, Weight-Pruned SBUpBst, Enumerators, & Multi-Chunk Backward Checker ===

structure SBUpEntry where
  e0 : ℕ
  rest : List (ℕ × ℕ)
  top : ℕ
  w : ℕ
  outW : ℕ
  outTop : ℕ
  bot : ℕ
  outE0 : ℕ
  outRest : List (ℕ × ℕ)
  deriving DecidableEq

inductive SBUpBst
  | E : SBUpBst
  | L : ℕ → SBUpEntry → SBUpBst
  | N : ℕ → SBUpEntry → SBUpBst → SBUpBst → SBUpBst

def SBUpBst.has (k : ℕ) (e : SBUpEntry) : SBUpBst → Bool
  | .E => false
  | .L k' e' => k == k' && decide (e == e')
  | .N k' e' l r =>
    if k == k' then decide (e == e')
    else if k < k' then l.has k e
    else r.has k e

def SBUpBst.allLt (bound : ℕ) (p : SBUpEntry → Bool) : SBUpBst → Bool
  | .E => true
  | .L k' e => if bound ≤ k' then true else p e
  | .N k' e l r =>
    if bound ≤ k' then l.allLt bound p
    else p e && l.allLt bound p && r.allLt bound p

theorem SBUpBst.allLt_of_has {t : SBUpBst} {bound k : ℕ} {p : SBUpEntry → Bool} {e : SBUpEntry}
    (hall : t.allLt bound p = true) (hhas : t.has k e = true) (hlt : k < bound) : p e = true := by
  induction t with
  | E => simp [SBUpBst.has] at hhas
  | L k' e' =>
    simp only [SBUpBst.has, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhas
    simp only [SBUpBst.allLt, show ¬ bound ≤ k' by omega, ↓reduceIte] at hall
    rw [hhas.2]; exact hall
  | N k' e' l r ihl ihr =>
    simp only [SBUpBst.allLt] at hall
    simp only [SBUpBst.has] at hhas
    by_cases hbk : bound ≤ k'
    · simp only [hbk, ↓reduceIte] at hall
      have hne : (k == k') = false := beq_false_of_ne (by omega)
      have hlt' : k < k' := by omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hlt'] at hhas
      exact ihl hall hhas
    · simp only [hbk, ↓reduceIte, Bool.and_eq_true] at hall
      split_ifs at hhas
      · simp only [beq_iff_eq, decide_eq_true_eq] at hhas; rw [hhas]; exact hall.1.1
      · exact ihl hall.1.2 hhas
      · exact ihr hall.2 hhas

private theorem keySB_lt_stride_pow {B C : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) (hC : 1 ≤ C)
    {d₀ : ℤ} {c : List (ℕ × ℤ)} (hd₀ : sdig B d₀ = d₀)
    (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 ≤ C ∧ sdig B p.2 = p.2) :
    keySB B C d₀ c < (C * (B + 1)) ^ (c.length + 1) := by
  have hstep : ∀ (l : List (ℕ × ℤ)) (acc k : ℕ),
      acc < (C * (B + 1)) ^ k →
      (∀ p ∈ l, 1 ≤ p.1 ∧ p.1 ≤ C ∧ sdig B p.2 = p.2) →
      l.foldl (fun a p => a * (C * (B + 1)) + (p.1 - 1) * (B + 1) + encSDig B p.2) acc <
        (C * (B + 1)) ^ (k + l.length) := by
    intro l; induction l with
    | nil => intro acc k h _; simpa using h
    | cons p tl ih =>
      intro acc k h hl
      have hp := hl p (List.mem_cons_self ..)
      have he : encSDig B p.2 ≤ B := by
        unfold encSDig; obtain ⟨hlo, hhi⟩ := sdig_bounds hB p.2; rw [hp.2.2] at hlo hhi; omega
      have hrem : (p.1 - 1) * (B + 1) + encSDig B p.2 < C * (B + 1) := by
        have h1 : (p.1 - 1) * (B + 1) ≤ (C - 1) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
        have h2 : (C - 1) * (B + 1) + (B + 1) = C * (B + 1) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hC]
        omega
      have hnext : acc * (C * (B + 1)) + (p.1 - 1) * (B + 1) + encSDig B p.2 < (C * (B + 1)) ^ (k + 1) := by
        have hmul : (acc + 1) * (C * (B + 1)) ≤ (C * (B + 1)) ^ k * (C * (B + 1)) :=
          Nat.mul_le_mul_right _ h
        calc acc * (C * (B + 1)) + (p.1 - 1) * (B + 1) + encSDig B p.2
            < acc * (C * (B + 1)) + C * (B + 1) := by omega
          _ = (acc + 1) * (C * (B + 1)) := by ring
          _ ≤ (C * (B + 1)) ^ k * (C * (B + 1)) := hmul
          _ = (C * (B + 1)) ^ (k + 1) := (pow_succ _ _).symm
      simpa [List.foldl_cons, Nat.add_assoc, Nat.add_comm 1 tl.length] using
        ih _ (k + 1) hnext (fun q hq => hl q (List.mem_cons_of_mem _ hq))
  unfold keySB; dsimp only
  have he0 : encSDig B d₀ < (C * (B + 1)) ^ 1 := by
    rw [pow_one]
    have h1 : encSDig B d₀ ≤ B := by
      unfold encSDig; obtain ⟨hlo, hhi⟩ := sdig_bounds hB d₀; rw [hd₀] at hlo hhi; omega
    have h2 : B + 1 ≤ C * (B + 1) := Nat.le_mul_of_pos_left _ hC
    omega
  simpa [Nat.add_comm 1 c.length] using hstep c (encSDig B d₀) 1 he0 hc

/-- Check predicate over all nonzero odd-base digits `d ∈ [-H..H] \ {0}` (`B = 2H + 1`). -/
def sbCheckAllEncOdd (B : ℕ) (p : ℕ → Bool → ℕ → Bool) : Bool :=
  let H := B / 2
  checkRange 1 H fun k => p (H + 1 - k) true k && p (H + 1 + k) false k

/-- Check predicate over all `3`-coprime odd-base digits `d ∈ [-H..H]` with `3 ∤ d`. -/
def sbCheckCop3Enc (B : ℕ) (p : ℕ → Bool → ℕ → Bool) : Bool :=
  let H := B / 2
  checkRange 1 H fun k =>
    if k % 3 == 0 then true else p (H + 1 - k) true k && p (H + 1 + k) false k

theorem sbCheckAllEncOdd_sound {B : ℕ} (hB : 3 ≤ B) (_hodd : B % 2 = 1)
    {p : ℕ → Bool → ℕ → Bool} (h : sbCheckAllEncOdd B p = true)
    {d : ℤ} (hd : sdig B d = d) (hne : d ≠ 0) :
    p (encSDig B d) (decide (d < 0)) d.natAbs = true := by
  unfold sbCheckAllEncOdd at h
  obtain ⟨hlo, hhi⟩ := sdig_bounds hB d
  rw [hd] at hlo hhi
  have h1 := checkRange_sound h (g := d.natAbs) (by omega) (by omega)
  simp only [Bool.and_eq_true] at h1
  by_cases hneg : d < 0
  · have he : B / 2 + 1 - d.natAbs = encSDig B d := by unfold encSDig; omega
    simpa [hneg, he] using h1.1
  · have he : B / 2 + 1 + d.natAbs = encSDig B d := by unfold encSDig; omega
    simpa [hneg, he] using h1.2

theorem sbCheckCop3Enc_sound {B : ℕ} (hB : 3 ≤ B) (_hodd : B % 2 = 1)
    {p : ℕ → Bool → ℕ → Bool} (h : sbCheckCop3Enc B p = true)
    {d : ℤ} (hd : sdig B d = d) (hd3 : d % 3 ≠ 0) :
    p (encSDig B d) (decide (d < 0)) d.natAbs = true := by
  unfold sbCheckCop3Enc at h
  obtain ⟨hlo, hhi⟩ := sdig_bounds hB d
  rw [hd] at hlo hhi
  have h1 := checkRange_sound h (g := d.natAbs) (by omega) (by omega)
  have hk3 : d.natAbs % 3 ≠ 0 := by omega
  simp only [beq_iff_eq, hk3, ↓reduceIte, Bool.and_eq_true] at h1
  by_cases hneg : d < 0
  · have he : B / 2 + 1 - d.natAbs = encSDig B d := by unfold encSDig; omega
    simpa [hneg, he] using h1.1
  · have he : B / 2 + 1 + d.natAbs = encSDig B d := by unfold encSDig; omega
    simpa [hneg, he] using h1.2

def sbAllFromNat (B C : ℕ) (f : ℕ → List (ℕ × ℕ) → Bool → ℕ → ℕ → ℕ → Bool)
    (e₀ : ℕ) : ℕ → List (ℕ × ℕ) → Bool → ℕ → ℕ → ℕ → Bool
  | 0, revC, neg, mag, top, w => f e₀ revC.reverse neg mag top w
  | rem + 1, revC, neg, mag, top, w =>
    f e₀ revC.reverse neg mag top w &&
    checkRange 1 (C - 1) fun g =>
      let nt := top + g
      let pw := B ^ nt
      sbCheckAllEncOdd B fun e dneg dmag =>
        let nxt := snAdd neg mag dneg (dmag * pw)
        sbAllFromNat B C f e₀ rem ((g, e) :: revC) nxt.1 nxt.2 nt (w + 1)

private theorem sbChunkVal_eq_add_zero (B : ℕ) (d₀ : ℤ) (c : List (ℕ × ℤ)) :
    sbChunkVal B d₀ c = d₀ + sbChunkVal B 0 c := by
  cases c with
  | nil => simp [sbChunkVal]
  | cons p tl => rcases p with ⟨g, d₁⟩; simp [sbChunkVal]

theorem sbAllFromNat_sound {B C : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1)
    {f : ℕ → List (ℕ × ℕ) → Bool → ℕ → ℕ → ℕ → Bool} {e₀ : ℕ} :
    ∀ {rem : ℕ} (pref : List (ℕ × ℕ)) (suf : List (ℕ × ℤ)) (neg : Bool) (mag top w : ℕ),
      sbAllFromNat B C f e₀ rem pref neg mag top w = true →
      suf.length ≤ rem →
      (∀ p ∈ suf, 1 ≤ p.1 ∧ p.1 < C ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0) →
      ∃ neg' mag',
        snVal neg' mag' = snVal neg mag + (B : ℤ) ^ top * sbChunkVal B 0 suf ∧
        f e₀ (pref.reverse ++ suf.map fun p => (p.1, encSDig B p.2))
          neg' mag' (top + sbChunkTop suf) (w + suf.length) = true := by
  intro rem; induction rem with
  | zero =>
    intro pref suf neg mag top w h hlen _
    cases suf with
    | nil => exact ⟨neg, mag, by simp [sbChunkVal], by simpa [sbAllFromNat, sbChunkTop] using h⟩
    | cons _ _ => simp at hlen
  | succ rem ih =>
    intro pref suf neg mag top w h hlen hsuf
    simp only [sbAllFromNat, Bool.and_eq_true] at h
    cases suf with
    | nil => exact ⟨neg, mag, by simp [sbChunkVal], by simpa [sbChunkTop] using h.1⟩
    | cons p tl =>
      rcases p with ⟨g, d⟩
      have hp := hsuf (g, d) (List.mem_cons_self ..)
      have htl := fun q hq => hsuf q (List.mem_cons_of_mem _ hq)
      have h1 := checkRange_sound h.2 hp.1 (by omega)
      have h2 := sbCheckAllEncOdd_sound hB hodd h1 hp.2.2.1 hp.2.2.2
      set nxt := snAdd neg mag (decide (d < 0)) (d.natAbs * B ^ (top + g))
      obtain ⟨neg', mag', hval', hf'⟩ :=
        ih ((g, encSDig B d) :: pref) tl nxt.1 nxt.2 (top + g) (w + 1) h2 (by simp at hlen; omega) htl
      have hd_sn : snVal (decide (d < 0)) (d.natAbs * B ^ (top + g)) = d * (B : ℤ) ^ (top + g) := by
        by_cases hneg : d < 0
        · simp only [hneg, decide_true, snVal, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
          rw [← neg_mul, show -(d.natAbs : ℤ) = d by omega]
        · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
          rw [show (d.natAbs : ℤ) = d by omega]
      have hlist : ((g, encSDig B d) :: pref).reverse ++ tl.map (fun q => (q.1, encSDig B q.2)) =
          pref.reverse ++ ((g, d) :: tl).map (fun q => (q.1, encSDig B q.2)) := by
        simp [List.reverse_cons, List.append_assoc]
      have htop_eq : top + g + sbChunkTop tl = top + sbChunkTop ((g, d) :: tl) := by
        simp [sbChunkTop]; omega
      have hlen_eq : w + 1 + tl.length = w + ((g, d) :: tl).length := by simp; omega
      have hval_eq : snVal neg' mag' = snVal neg mag + (B : ℤ) ^ top * sbChunkVal B 0 ((g, d) :: tl) := by
        rw [hval', snAdd_val, hd_sn, sbChunkVal, sbChunkVal_eq_add_zero B d tl, zero_add, pow_add]; ring
      exact ⟨neg', mag', hval_eq, by rwa [hlist, htop_eq, hlen_eq] at hf'⟩

/-- Pure-`ℕ` completeness predicate for backward upper-chunk table `(upReg, upTop)` at multiplier `S`. -/
def sbCheckBwdUpInNat (B W C S : ℕ) (upReg upTop : SBUpBst)
    (e₀ : ℕ) (c : List (ℕ × ℕ)) (neg : Bool) (mag top w : ℕ) : Bool :=
  let H := B / 2
  let umag := S * mag
  let outW := sWeightNatAux B H neg umag umag
  if W - 1 < outW then true
  else
    let enc := sEncodeNat B H C neg umag
    let e : SBUpEntry := ⟨e₀, c, top, w, outW, sTopNatAux B H neg umag umag,
      sValNatAux B H neg umag umag, enc.1, enc.2⟩
    let k := keySBNat B C e₀ c
    let lastPos := match c.getLast? with | none => decide (H + 1 < e₀) | some p => decide (H + 1 < p.2)
    upReg.has k e && (if lastPos then upTop.has k e else true)

def sbAllBwdUpOkNat (B W C S : ℕ) (upReg upTop : SBUpBst) : Bool :=
  sbCheckAllEncOdd B fun e₀ neg mag =>
    sbAllFromNat B C (sbCheckBwdUpInNat B W C S upReg upTop) e₀ (W - 2) [] neg mag 0 1

theorem sb_has_bwdUpEntry {B W C S : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1) (hW : 2 ≤ W)
    {upReg upTop : SBUpBst} (hok : sbAllBwdUpOkNat B W C S upReg upTop = true)
    {d₀ : ℤ} {c : List (ℕ × ℤ)}
    (hd₀ : sdig B d₀ = d₀) (hd₀ne : d₀ ≠ 0)
    (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < C ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0)
    (hw : c.length + 1 ≤ W - 1)
    (hout : sWeight B ((S : ℤ) * sbChunkVal B d₀ c) ≤ W - 1) :
    let U := (S : ℤ) * sbChunkVal B d₀ c
    let enc := sEncode B C U
    let e : SBUpEntry := ⟨encSDig B d₀, c.map (fun p => (p.1, encSDig B p.2)),
      sbChunkTop c, c.length + 1, sWeight B U, sTop B U, sVal B U,
      encSDig B enc.1, enc.2.map (fun p => (p.1, encSDig B p.2))⟩
    upReg.has (keySB B C d₀ c) e = true ∧
    (0 < (match c.getLast? with | none => d₀ | some p => p.2) → upTop.has (keySB B C d₀ c) e = true) := by
  have h1 := sbCheckAllEncOdd_sound hB hodd hok hd₀ hd₀ne
  obtain ⟨neg', mag', hval', h2⟩ := sbAllFromNat_sound hB hodd [] c (decide (d₀ < 0)) d₀.natAbs 0 1 h1 (by omega) hc
  have hd0_sn : snVal (decide (d₀ < 0)) d₀.natAbs = d₀ := by
    by_cases hneg : d₀ < 0
    · simp only [hneg, decide_true, snVal, ↓reduceIte]; omega
    · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte]; omega
  have hval_eq : snVal neg' mag' = sbChunkVal B d₀ c := by
    rw [hval', hd0_sn, pow_zero, one_mul, ← sbChunkVal_eq_add_zero]
  have hU_eq : snVal neg' (S * mag') = (S : ℤ) * sbChunkVal B d₀ c := by
    rw [← hval_eq]; cases neg' <;> simp [snVal]
  have hUnat : ((S : ℤ) * sbChunkVal B d₀ c).natAbs = S * mag' := by
    rw [← hU_eq, snVal_natAbs]
  simp only [List.reverse_nil, List.nil_append, zero_add] at h2
  rw [show 1 + c.length = c.length + 1 by omega] at h2
  unfold sbCheckBwdUpInNat at h2; dsimp only at h2
  have hw_eq : sWeightNatAux B (B / 2) neg' (S * mag') (S * mag') = sWeight B ((S : ℤ) * sbChunkVal B d₀ c) := by
    rw [sWeightNatAux_eq hB hodd, hU_eq]; unfold sWeight; rw [hUnat]
  have ht_eq : sTopNatAux B (B / 2) neg' (S * mag') (S * mag') = sTop B ((S : ℤ) * sbChunkVal B d₀ c) := by
    rw [sTopNatAux_eq hB hodd, hU_eq]; unfold sTop; rw [hUnat]
  have hv_eq : sValNatAux B (B / 2) neg' (S * mag') (S * mag') = sVal B ((S : ℤ) * sbChunkVal B d₀ c) := by
    rw [sValNatAux_eq hB hodd, hU_eq]; unfold sVal; rw [hUnat]
  have he_eq : sEncodeNat B (B / 2) C neg' (S * mag') =
      (encSDig B (sEncode B C ((S : ℤ) * sbChunkVal B d₀ c)).1,
       (sEncode B C ((S : ℤ) * sbChunkVal B d₀ c)).2.map (fun p => (p.1, encSDig B p.2))) := by
    rw [sEncodeNat_eq hB hodd, hU_eq]
  rw [hw_eq, ht_eq, hv_eq, he_eq, keySBNat_eq_keySB] at h2
  simp only [show ¬ W - 1 < sWeight B ((S : ℤ) * sbChunkVal B d₀ c) by omega,
    ↓reduceIte, Bool.and_eq_true] at h2
  refine ⟨h2.1, fun hpos => ?_⟩
  have hlp : (match (c.map fun p => (p.1, encSDig B p.2)).getLast? with
      | none => decide (B / 2 + 1 < encSDig B d₀)
      | some p => decide (B / 2 + 1 < p.2)) = true := by
    rw [List.getLast?_map]
    cases hgl : c.getLast? with
    | none => rw [hgl] at hpos; dsimp only at hpos; simp only [Option.map_none, decide_eq_true_eq]; unfold encSDig; omega
    | some p => rw [hgl] at hpos; dsimp only at hpos; simp only [Option.map_some, decide_eq_true_eq]; unfold encSDig; omega
  have h2r := h2.2
  rw [hlp] at h2r
  simpa using h2r

private theorem bwd_exp_add_helper {basePos prevOutTop prevTop gr prevShift C v : ℕ}
    (hC : 3 ≤ C) (hgr : C ≤ gr) (h2 : prevShift + prevOutTop ≤ prevTop + C - 1) :
    basePos + prevOutTop + (prevTop + gr - prevShift + v - prevOutTop) =
      basePos + (prevTop + gr - prevShift) + v := by omega

private theorem bwd_top_lt_helper {basePos prevOutTop prevTop gr prevShift C : ℕ}
    (hC : 3 ≤ C) (hgr : C ≤ gr) (h2 : prevShift + prevOutTop ≤ prevTop + C - 1) :
    basePos + prevOutTop < basePos + (prevTop + gr - prevShift) := by omega

/-- **100% Pure-`ℕ` Key-Accumulating Weight-Pruned Recursive Backward Multi-Chunk Checker**! -/
def checkBwdChunksNat (B W C : ℕ) (tree : RankBst) (upReg upTop : SBUpBst)
    (srcKey srcW outKey outW prevTop prevShift prevOutTop : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    let stride := C * (B + 1)
    let okFinish := upTop.allLt (stride ^ (W - srcW)) fun u =>
      if W < srcW + u.w || W < outW + u.outW then true
      else
        let glo := min C (C + prevTop + u.bot - (prevShift + prevOutTop))
        let rSrc := tree.get (keySBAppend B C (keySBStep B C srcKey C u.e0) u.rest)
        checkRange glo C fun ng =>
          decide (tree.get (keySBAppend B C (keySBStep B C outKey ng u.outE0) u.outRest) < rSrc)
    let okCont :=
      if fuel = 0 || W < srcW + 2 || W < outW + 2 then true
      else upReg.allLt (stride ^ (W - srcW - 1)) fun u =>
        if W < srcW + u.w + 1 || W < outW + u.outW + 1 then true
        else
          let glo := min C (C + prevTop + u.bot - (prevShift + prevOutTop))
          let nSrcKey := keySBAppend B C (keySBStep B C srcKey C u.e0) u.rest
          checkRange glo C fun ng =>
            let nOutKey := keySBAppend B C (keySBStep B C outKey ng u.outE0) u.outRest
            checkBwdChunksNat B W C tree upReg upTop
              nSrcKey (srcW + u.w) nOutKey (outW + u.outW) u.top 0 u.outTop fuel
    okFinish && okCont

theorem checkBwdChunksNat_sound {B b W C v : ℕ} (hB : B = 3 ^ b) (hb : 1 ≤ b) (hC : 3 ≤ C) (hW : 2 ≤ W)
    (hv : 2 ^ v < 3 * B ^ (C - 2))
    {tree : RankBst} {upReg upTop : SBUpBst}
    (hup : sbAllBwdUpOkNat B W C (3 ^ (b - 1) * 2 ^ v) upReg upTop = true) :
    ∀ {fuel : ℕ} {srcD0 outD0 d₁ : ℤ} {srcRest outRest rest : List (ℕ × ℤ)}
      {basePos prevTop prevShift prevOutTop gr : ℕ} {srcW outW : ℕ} {U_prev y : ℤ},
      checkBwdChunksNat B W C tree upReg upTop
        (keySB B C srcD0 srcRest) srcW (keySB B C outD0 outRest) outW
        prevTop prevShift prevOutTop fuel = true →
      SRealizes B C d₁ rest y →
      0 < y →
      srcW = srcRest.length + 1 →
      outW = outRest.length + 1 →
      1 ≤ srcW → 1 ≤ outW →
      srcW + (rest.length + 1) ≤ W →
      outW + sWeight B ((3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * y) ≤ W →
      rest.length + 1 ≤ fuel →
      gr ≥ C →
      prevShift ≤ prevTop + 1 →
      prevShift + prevOutTop ≤ prevTop + C - 1 →
      U_prev ≠ 0 →
      sTop B U_prev = basePos + prevOutTop →
      sdig B U_prev ≠ 0 →
      SRealizes B C outD0 outRest U_prev →
      ∃ outD0' outRest',
        SRealizes B C outD0' outRest'
          (U_prev + (B : ℤ) ^ (basePos + (prevTop + gr - prevShift)) * ((3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * y)) ∧
        tree.get (keySB B C outD0' outRest') < tree.get (keySB B C srcD0 (srcRest ++ (C, d₁) :: rest)) := by
  have hB3 : 3 ≤ B := by
    rw [hB]; exact le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
  have hBodd : B % 2 = 1 := by rw [hB]; exact pow_odd_mod_two (by decide) b
  have hC1 : 1 ≤ C := by omega
  have hS_cast : ((3 ^ (b - 1) * 2 ^ v : ℕ) : ℤ) = (3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v := by push_cast; rfl
  have hS_pos : (0 : ℤ) < (3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v := by positivity
  intro fuel; induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrf; omega
  | succ fuel ih =>
    intro srcD0 outD0 d₁ srcRest outRest rest basePos prevTop prevShift prevOutTop gr srcW outW U_prev y
      hck hy hy_pos hsrcW houtW hsrcW1 houtW1 htotW houtTotW hrf hgrC hsh_le hslack hUp_ne hUp_top hUp_dig hUp_r
    obtain ⟨hyne, _, hywt, hd₁, hd₁ne, hrest_p⟩ := sRealizes_props hB3 hC1 hy
    have hsp := sbSplitFirst_spec hrest_p
    simp only [checkBwdChunksNat, Bool.and_eq_true] at hck
    cases hsplit : (sbSplitFirst C rest).2 with
    | none =>
      rw [hsplit] at hsp
      set c := (sbSplitFirst C rest).1
      have hr_eq : rest = c := hsp.2
      rw [hr_eq] at hy htotW
      have hy_eq : y = sbChunkVal B d₁ c := sRealizes_no_cap (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.1⟩) hy
      have hlast_pos : 0 < (match c.getLast? with | none => d₁ | some p => p.2) := sRealizes_last_pos hB3 hC1 hy hy_pos
      have hu_has := (sb_has_bwdUpEntry hB3 hBodd hW hup hd₁ hd₁ne hsp.1 (by omega)
        (by rw [hS_cast, ← hy_eq]; omega)).2 hlast_pos
      rw [hS_cast] at hu_has
      have hk_lt : keySB B C d₁ c < (C * (B + 1)) ^ (W - srcW) :=
        lt_of_lt_of_le (keySB_lt_stride_pow hB3 hBodd hC1 hd₁ (fun p hp => ⟨(hsp.1 p hp).1, le_of_lt (hsp.1 p hp).2.1, (hsp.1 p hp).2.2.1⟩))
          (Nat.pow_le_pow_right (Nat.mul_pos hC1 (Nat.succ_pos B)) (by omega))
      have hfin := SBUpBst.allLt_of_has hck.1 hu_has hk_lt
      simp only [show ¬ W < srcW + (c.length + 1) by omega,
        show ¬ W < outW + sWeight B ((3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * sbChunkVal B d₁ c) by rw [← hy_eq]; omega,
        decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hfin
      set U := (3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * y
      have hUne : U ≠ 0 := mul_ne_zero (ne_of_gt hS_pos) hyne
      have hgap_ge : 1 ≤ prevTop + gr - prevShift + sVal B U - prevOutTop := by omega
      have hgap_lo : min C (C + prevTop + sVal B U - (prevShift + prevOutTop)) ≤
          min (prevTop + gr - prevShift + sVal B U - prevOutTop) C :=
        Nat.le_min.mpr ⟨by omega, Nat.min_le_left _ _⟩
      have hrank := checkRange_sound hfin (by rw [← hy_eq]; exact hgap_lo) (Nat.min_le_right _ _)
      rw [decide_eq_true_eq, ← hy_eq, keySBAppend_step_keySB, keySBAppend_step_keySB] at hrank
      have henc_r := sEncode_sound (C := C) hB3 hUne
      have hcat := sRealizes_concat hB3 hC1 hUp_r henc_r hgap_ge
      obtain ⟨hUstr_eq, _, _, _, _⟩ := sStrip_spec hB3 hUne
      have hexp : sTop B U_prev + (prevTop + gr - prevShift + sVal B U - prevOutTop) =
          (basePos + (prevTop + gr - prevShift)) + sVal B U :=
        hUp_top ▸ bwd_exp_add_helper hC hgrC hslack
      rw [hexp, pow_add, mul_assoc, ← hUstr_eq] at hcat
      refine ⟨outD0, _, hcat, ?_⟩
      rw [hr_eq]; exact hrank
    | some dr =>
      rcases dr with ⟨d₂, rest2⟩
      rw [hsplit] at hsp
      set c := (sbSplitFirst C rest).1
      obtain ⟨hr_eq, hd₂, hd₂ne, hrest2_p⟩ := hsp.2
      rw [hr_eq] at hy htotW hrf
      obtain ⟨hUne, hUtop, gr2, hgr2C, z, hz, hzne, hSy_eq, hSy_wt, hSy_val⟩ :=
        sb_bwd_mul_carry_isolation hB hb hC hv (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.1⟩) hy
      set A := sbChunkVal B d₁ c
      set t := sbChunkTop c
      set U := (3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * A
      have hz_pos : 0 < z := by
        have hA_lt : A.natAbs < B ^ (t + gr2) := by
          have h2 := sb_two_mul_natAbs_lt hB3 hBodd A
          have hAt := (sbChunkVal_props hB3 hd₁ hd₁ne (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.2⟩)).2.1
          change sTop B A = t at hAt
          rw [hAt] at h2
          have hpow : B ^ (t + 1) ≤ B ^ (t + gr2) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hA_lt_z : (A.natAbs : ℤ) < (B : ℤ) ^ (t + gr2) := by exact_mod_cast hA_lt
        have hy_sp : y = A + (B : ℤ) ^ (t + gr2) * z := by
          apply mul_left_cancel₀ (ne_of_gt hS_pos)
          calc (3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * y = U + (B : ℤ) ^ (t + gr2) * ((3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * z) := hSy_eq
            _ = (3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * (A + (B : ℤ) ^ (t + gr2) * z) := by dsimp only [U]; ring
        by_contra hzle
        have hzle1 : z ≤ -1 := by omega
        have hBpow_pos : (0 : ℤ) < (B : ℤ) ^ (t + gr2) := by positivity
        have : (B : ℤ) ^ (t + gr2) * z ≤ -((B : ℤ) ^ (t + gr2)) := by
          have h1 := Int.mul_le_mul_of_nonneg_left hzle1 (le_of_lt hBpow_pos); linarith
        omega
      have hSz_ne : (3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * z ≠ 0 := mul_ne_zero (ne_of_gt hS_pos) hzne
      have hwt_Sz : 1 ≤ sWeight B ((3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * z) := sWeight_pos hB3 hSz_ne
      have hwt_U : 1 ≤ sWeight B U := sWeight_pos hB3 hUne
      have hlen_c : c.length + 1 + (rest2.length + 1) = (c ++ (C, d₂) :: rest2).length + 1 := by simp; omega
      have hnot_skip : (decide (fuel = 0) || decide (W < srcW + 2) || decide (W < outW + 2)) = false := by
        simp [show fuel ≠ 0 by simp at hrf; omega,
              show ¬ W < srcW + 2 by omega,
              show ¬ W < outW + 2 by rw [hSy_wt] at houtTotW; omega]
      have hcont := hck.2
      simp only [hnot_skip, Bool.false_eq_true, ↓reduceIte] at hcont
      have hU_wt_le : sWeight B U ≤ W - 1 := by rw [hSy_wt] at houtTotW; omega
      have hu_has := (sb_has_bwdUpEntry hB3 hBodd hW hup hd₁ hd₁ne hsp.1 (by omega)
        (by rw [hS_cast]; exact hU_wt_le)).1
      rw [hS_cast] at hu_has
      have hk_lt : keySB B C d₁ c < (C * (B + 1)) ^ (W - srcW - 1) :=
        lt_of_lt_of_le (keySB_lt_stride_pow hB3 hBodd hC1 hd₁ (fun p hp => ⟨(hsp.1 p hp).1, le_of_lt (hsp.1 p hp).2.1, (hsp.1 p hp).2.2.1⟩))
          (Nat.pow_le_pow_right (Nat.mul_pos hC1 (Nat.succ_pos B)) (by omega))
      have hcu := SBUpBst.allLt_of_has hcont hu_has hk_lt
      have hnot_w1 : ¬ W < srcW + (c.length + 1) + 1 := by omega
      have hnot_w2 : ¬ W < outW + sWeight B ((3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * sbChunkVal B d₁ c) + 1 := by
        change ¬ W < outW + sWeight B U + 1; rw [hSy_wt] at houtTotW; omega
      simp only [hnot_w1, hnot_w2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcu
      have hgap_ge : 1 ≤ prevTop + gr - prevShift + sVal B U - prevOutTop := by omega
      have hgap_lo : min C (C + prevTop + sVal B U - (prevShift + prevOutTop)) ≤
          min (prevTop + gr - prevShift + sVal B U - prevOutTop) C :=
        Nat.le_min.mpr ⟨by omega, Nat.min_le_left _ _⟩
      have hnext := checkRange_sound hcu hgap_lo (Nat.min_le_right _ _)
      rw [keySBAppend_step_keySB, keySBAppend_step_keySB] at hnext
      set K := basePos + (prevTop + gr - prevShift)
      set U_new : ℤ := U_prev + (B : ℤ) ^ K * U
      have htop_Up_lt : sTop B U_prev < K := hUp_top ▸ bwd_top_lt_helper hC hgrC hslack
      have hK1 : 1 ≤ K := Nat.lt_of_le_of_lt (Nat.zero_le _) htop_Up_lt
      obtain ⟨hUnew_ne, _, _, hUnew_top, _⟩ := s_isolation hB3 hUp_ne hUne htop_Up_lt
      have hUnew_dig : sdig B U_new ≠ 0 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hK1
        dsimp only [U_new]
        rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc, sdig_add_mul]
        exact hUp_dig
      have henc_U := sEncode_sound (C := C) hB3 hUne
      have hUnew_r := sRealizes_concat hB3 hC1 hUp_r henc_U hgap_ge
      obtain ⟨hUstr_eq, _, _, hUstr_wt, _⟩ := sStrip_spec hB3 hUne
      have henc_U_len : (sEncode B C U).2.length + 1 = sWeight B U := by
        have := (sRealizes_props hB3 hC1 henc_U).2.2.1; rw [hUstr_wt] at this; exact this.symm
      have hexp : sTop B U_prev + (prevTop + gr - prevShift + sVal B U - prevOutTop) = K + sVal B U :=
        hUp_top ▸ bwd_exp_add_helper hC hgrC hslack
      rw [hexp, pow_add, mul_assoc, ← hUstr_eq] at hUnew_r
      have htot_eq : U_prev + (B : ℤ) ^ K * ((3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * y) =
          U_new + (B : ℤ) ^ (K + (t + gr2 - 0)) * ((3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * z) := by
        rw [hSy_eq, Nat.sub_zero, pow_add]; dsimp only [U_new]; ring
      have hsrcW_new : srcW + (c.length + 1) = (srcRest ++ (C, d₁) :: c).length + 1 := by
        simp [hsrcW]; omega
      have houtW_new : outW + sWeight B U =
          (outRest ++ (min (prevTop + gr - prevShift + sVal B U - prevOutTop) C, (sEncode B C U).1) :: (sEncode B C U).2).length + 1 := by
        simp [houtW, ← henc_U_len]; omega
      have hrem_tot : srcW + (c.length + 1) + (rest2.length + 1) ≤ W := by omega
      have hrem_out : outW + sWeight B U + sWeight B ((3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * z) ≤ W := by
        rw [hSy_wt] at houtTotW; omega
      have hrem_fuel : rest2.length + 1 ≤ fuel := by simp at hrf; omega
      obtain ⟨outD0', outRest', hreal', hrank'⟩ :=
        ih (basePos := K) (prevTop := t) (prevShift := 0) (prevOutTop := sTop B U) (gr := gr2)
          hnext hz hz_pos
          hsrcW_new houtW_new (by omega) (by omega)
          hrem_tot hrem_out hrem_fuel
          hgr2C (Nat.zero_le _) (by simpa using hUtop) hUnew_ne hUnew_top hUnew_dig hUnew_r
      refine ⟨outD0', outRest', ?_, ?_⟩
      · rwa [htot_eq]
      · rw [hr_eq]; simpa [List.append_assoc] using hrank'

/-- Pure-`ℕ` key-accumulating bottom-chunk enumerator (skips negative last digits on `w = W` leaves!). -/
def sbAllBotFromNat (B C : ℕ) (f : ℕ → Bool → Bool → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → Bool → Bool → ℕ → ℕ → ℕ → Bool
  | 0, curKey, lastPos, neg, mag, top, w => f curKey lastPos neg mag top w
  | 1, curKey, lastPos, neg, mag, top, w =>
    f curKey lastPos neg mag top w &&
    checkRange 1 (C - 1) fun g =>
      let nt := top + g
      let pw := B ^ nt
      let H := B / 2
      checkRange 1 H fun k =>
        let nxt := snAdd neg mag false (k * pw)
        f (keySBStep B C curKey g (H + 1 + k)) true nxt.1 nxt.2 nt (w + 1)
  | rem + 2, curKey, lastPos, neg, mag, top, w =>
    f curKey lastPos neg mag top w &&
    checkRange 1 (C - 1) fun g =>
      let nt := top + g
      let pw := B ^ nt
      sbCheckAllEncOdd B fun e dneg dmag =>
        let nxt := snAdd neg mag dneg (dmag * pw)
        sbAllBotFromNat B C f (rem + 1) (keySBStep B C curKey g e) (!dneg) nxt.1 nxt.2 nt (w + 1)

theorem sbAllBotFromNat_sound {B C : ℕ} (hB : 3 ≤ B) (hodd : B % 2 = 1)
    {f : ℕ → Bool → Bool → ℕ → ℕ → ℕ → Bool} :
    ∀ {rem : ℕ} (curKey : ℕ) (lastPos : Bool) (suf : List (ℕ × ℤ)) (neg : Bool) (mag top w : ℕ),
      sbAllBotFromNat B C f rem curKey lastPos neg mag top w = true →
      suf.length ≤ rem →
      (∀ p ∈ suf, 1 ≤ p.1 ∧ p.1 < C ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0) →
      (suf.length = rem → ∀ p, suf.getLast? = some p → 0 < p.2) →
      ∃ neg' mag',
        snVal neg' mag' = snVal neg mag + (B : ℤ) ^ top * sbChunkVal B 0 suf ∧
        f (keySBAppend B C curKey (suf.map fun p => (p.1, encSDig B p.2)))
          (match suf.getLast? with | none => lastPos | some p => decide (0 < p.2))
          neg' mag' (top + sbChunkTop suf) (w + suf.length) = true := by
  intro rem; induction rem with
  | zero =>
    intro curKey lastPos suf neg mag top w h hlen _ _
    cases suf with
    | nil => exact ⟨neg, mag, by simp [sbChunkVal], by simpa [sbAllBotFromNat, sbChunkTop, keySBAppend] using h⟩
    | cons _ _ => simp at hlen
  | succ rem ih =>
    cases rem with
    | zero =>
      intro curKey lastPos suf neg mag top w h hlen hsuf hpos
      simp only [sbAllBotFromNat, Bool.and_eq_true] at h
      cases suf with
      | nil => exact ⟨neg, mag, by simp [sbChunkVal], by simpa [sbChunkTop, keySBAppend] using h.1⟩
      | cons p tl =>
        cases tl with
        | cons _ _ => simp at hlen
        | nil =>
          rcases p with ⟨g, d⟩
          have hp := hsuf (g, d) (List.mem_cons_self ..)
          have hd_pos : 0 < d := hpos rfl (g, d) rfl
          have hd_hi : d ≤ ((B / 2 : ℕ) : ℤ) := by
            have := (sdig_bounds hB d).2; rwa [hp.2.2.1] at this
          have hk_val : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (le_of_lt hd_pos)
          have h1 := checkRange_sound h.2 hp.1 (by omega)
          have h2 := checkRange_sound h1 (g := d.toNat) (by omega) (by omega)
          have he_d : B / 2 + 1 + d.toNat = encSDig B d := by unfold encSDig; omega
          set nxt := snAdd neg mag false (d.toNat * B ^ (top + g))
          have hval_eq : snVal nxt.1 nxt.2 = snVal neg mag + (B : ℤ) ^ top * sbChunkVal B 0 [(g, d)] := by
            rw [snAdd_val]; simp only [snVal, Bool.false_eq_true, ↓reduceIte, sbChunkVal,
              Nat.cast_mul, Nat.cast_pow, hk_val, pow_add]; ring
          refine ⟨nxt.1, nxt.2, hval_eq, ?_⟩
          rw [List.map_cons, List.map_nil, keySBAppend_cons]
          simp only [keySBAppend, List.foldl_nil, List.getLast?_singleton, decide_eq_true hd_pos,
            sbChunkTop, Nat.add_zero, List.length_singleton]
          rwa [he_d] at h2
    | succ rem' =>
      intro curKey lastPos suf neg mag top w h hlen hsuf hpos
      simp only [sbAllBotFromNat, Bool.and_eq_true] at h
      cases suf with
      | nil => exact ⟨neg, mag, by simp [sbChunkVal], by simpa [sbChunkTop, keySBAppend] using h.1⟩
      | cons p tl =>
        rcases p with ⟨g, d⟩
        have hp := hsuf (g, d) (List.mem_cons_self ..)
        have htl := fun q hq => hsuf q (List.mem_cons_of_mem _ hq)
        have h1 := checkRange_sound h.2 hp.1 (by omega)
        have h2 := sbCheckAllEncOdd_sound hB hodd h1 hp.2.2.1 hp.2.2.2
        set nxt := snAdd neg mag (decide (d < 0)) (d.natAbs * B ^ (top + g))
        have hpos_tl : tl.length = rem' + 1 → ∀ q, tl.getLast? = some q → 0 < q.2 := by
          intro htlen q hq
          have hne : tl ≠ [] := by intro h0; subst h0; simp at htlen
          have hgl : ((g, d) :: tl).getLast? = some q := by
            cases tl with | nil => exact absurd rfl hne | cons _ _ => exact hq
          exact hpos (by simp [htlen]) q hgl
        obtain ⟨neg', mag', hval', hf'⟩ :=
          ih (keySBStep B C curKey g (encSDig B d)) (!decide (d < 0)) tl
            nxt.1 nxt.2 (top + g) (w + 1) h2 (by simp at hlen; omega) htl hpos_tl
        have hd_sn : snVal (decide (d < 0)) (d.natAbs * B ^ (top + g)) = d * (B : ℤ) ^ (top + g) := by
          by_cases hneg : d < 0
          · simp only [hneg, decide_true, snVal, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
            rw [← neg_mul, show -(d.natAbs : ℤ) = d by omega]
          · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
            rw [show (d.natAbs : ℤ) = d by omega]
        have htop_eq : top + g + sbChunkTop tl = top + sbChunkTop ((g, d) :: tl) := by
          simp [sbChunkTop]; omega
        have hlen_eq : w + 1 + tl.length = w + ((g, d) :: tl).length := by simp; omega
        have hlp_eq : (match tl.getLast? with | none => !decide (d < 0) | some q => decide (0 < q.2)) =
            (match ((g, d) :: tl).getLast? with | none => lastPos | some q => decide (0 < q.2)) := by
          cases tl with
          | nil =>
            simp only [List.getLast?_nil, List.getLast?_singleton]
            by_cases hneg : d < 0
            · simp [hneg, show ¬ (0 : ℤ) < d by omega]
            · simp [hneg, show (0 : ℤ) < d by omega]
          | cons q tl' => rfl
        have hval_eq : snVal neg' mag' = snVal neg mag + (B : ℤ) ^ top * sbChunkVal B 0 ((g, d) :: tl) := by
          rw [hval', snAdd_val, hd_sn, sbChunkVal, sbChunkVal_eq_add_zero B d tl, zero_add, pow_add]; ring
        exact ⟨neg', mag', hval_eq, by simpa only [List.map_cons, keySBAppend_cons, htop_eq, hlen_eq, hlp_eq] using hf'⟩

/-- Pure-`ℕ` backward numerator `|2^v * snVal neg mag - 1|` (same sign `neg` whenever `mag ≥ 1, v ≥ 1`!). -/
def bwdNumNat (neg : Bool) (mag v : ℕ) : ℕ :=
  if neg then 2 ^ v * mag + 1 else 2 ^ v * mag - 1

private theorem bwdNumNat_spec (neg : Bool) {mag v : ℕ} (hm : 1 ≤ mag) (_hv : 1 ≤ v) :
    snVal neg (bwdNumNat neg mag v) = (2 : ℤ) ^ v * snVal neg mag - 1 := by
  have h2m : 1 ≤ 2 ^ v * mag := Nat.mul_pos (Nat.pow_pos (by decide)) hm
  cases neg
  · simp only [bwdNumNat, snVal, Bool.false_eq_true, ↓reduceIte]
    have : ((2 ^ v * mag - 1 : ℕ) : ℤ) = ((2 ^ v * mag : ℕ) : ℤ) - 1 := by omega
    rw [this]; push_cast; ring
  · simp only [bwdNumNat, snVal, ↓reduceIte]
    push_cast; ring

private theorem bwdDiv3_spec (neg : Bool) {mag v : ℕ} (hm : 1 ≤ mag) (hv : 1 ≤ v)
    (hdiv : ((2 : ℤ) ^ v * snVal neg mag - 1) % 3 = 0) :
    bwdNumNat neg mag v % 3 = 0 ∧
    snVal neg (bwdNumNat neg mag v / 3) = ((2 : ℤ) ^ v * snVal neg mag - 1) / 3 := by
  have hval := bwdNumNat_spec neg hm hv
  rw [← hval] at hdiv ⊢
  cases neg
  · simp only [snVal, Bool.false_eq_true, ↓reduceIte] at hdiv ⊢
    constructor
    · omega
    · exact_mod_cast (Int.natCast_ediv (bwdNumNat false mag v) 3).symm
  · simp only [snVal, ↓reduceIte] at hdiv ⊢
    have hmod : bwdNumNat true mag v % 3 = 0 := by omega
    refine ⟨hmod, ?_⟩
    have hmul : (bwdNumNat true mag v : ℤ) = 3 * ((bwdNumNat true mag v / 3 : ℕ) : ℤ) := by
      have := (Nat.div_add_mod (bwdNumNat true mag v) 3).symm
      rw [hmod, add_zero] at this; exact_mod_cast this
    rw [show -(bwdNumNat true mag v : ℤ) = 3 * (-((bwdNumNat true mag v / 3 : ℕ) : ℤ)) by linarith,
      Int.mul_ediv_cancel_left _ (by decide)]

/-- **100% Pure-`ℕ` Multi-Chunk Backward Bottom Checker** (covers `B = 3 (W=5)`, `B = 9 (W=3)`!). -/
def checkBwdBotNat (B W C Vmax : ℕ) (tree : RankBst) (ups : ℕ → SBUpBst × SBUpBst)
    (srcKey : ℕ) (lastPos neg : Bool) (mag top w : ℕ) : Bool :=
  let H := B / 2
  let okR1 :=
    if !lastPos || neg || mag ≤ 1 || mag % 2 == 0 then true
    else checkRange 1 Vmax fun v =>
      let num := 2 ^ v * mag - 1
      if num % 3 != 0 then true
      else
        let x := num / 3
        if x ≤ 1 || x % 3 == 0 then true
        else match sKeyPosCop3 B H C W x with
          | none => true
          | some kx => decide (tree.get kx < tree.get srcKey)
  let okGe2 :=
    if W ≤ w then true
    else checkRange 1 Vmax fun v =>
      let num := bwdNumNat neg mag v
      if num % 3 != 0 then true
      else
        let bmag := num / 3
        if bmag % 3 == 0 then true
        else
          let wb := sWeightNatAux B H neg bmag bmag
          if W ≤ wb then true
          else
            let encB := sEncodeNat B H C neg bmag
            let topB := sTopNatAux B H neg bmag bmag
            let (upReg, upTop) := ups v
            checkBwdChunksNat B W C tree upReg upTop srcKey w (keySBNat B C encB.1 encB.2) wb
              top 1 topB (W - w)
  okR1 && okGe2

def checkBwdBotRowNat (B W C Vmax : ℕ) (tree : RankBst) (ups : ℕ → SBUpBst × SBUpBst)
    (e₀ : ℕ) (neg : Bool) (mag : ℕ) : Bool :=
  sbAllBotFromNat B C (checkBwdBotNat B W C Vmax tree ups) (W - 1) e₀ (!neg) neg mag 0 1

/-- **Unified Soundness of `checkBwdBotNat`** (`∀ b ≥ 1`, `B = 3^b`, `2^Vmax < 3 * B^(C - 2)`!). -/
theorem checkBwdBotNat_sound {B b W C Vmax : ℕ} (hB : B = 3 ^ b) (hb : 1 ≤ b) (hC : 3 ≤ C) (hW : 2 ≤ W)
    (hV : 2 ^ Vmax < 3 * B ^ (C - 2))
    {tree : RankBst} {ups : ℕ → SBUpBst × SBUpBst}
    (hups : ∀ v, 1 ≤ v → v ≤ Vmax → sbAllBwdUpOkNat B W C (3 ^ (b - 1) * 2 ^ v) (ups v).1 (ups v).2 = true)
    (hbots : sbCheckCop3Enc B (checkBwdBotRowNat B W C Vmax tree ups) = true) :
    ∀ {x y v : ℕ} {d₀ : ℤ} {rest : List (ℕ × ℤ)},
      1 ≤ v → v ≤ Vmax → 2 ^ v * y = 3 * x + 1 →
      x % 2 = 1 → 1 < x → x % 3 ≠ 0 →
      y % 2 = 1 → 1 < y → y % 3 ≠ 0 →
      SRealizes B C d₀ rest (y : ℤ) → rest.length + 1 ≤ W →
      sWeight B (x : ℤ) ≤ W →
      ∃ d₀' rest', SRealizes B C d₀' rest' (x : ℤ) ∧
        rest'.length + 1 ≤ W ∧
        tree.get (keySB B C d₀' rest') < tree.get (keySB B C d₀ rest) := by
  have hB3 : 3 ≤ B := by
    rw [hB]; exact le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
  have hBodd : B % 2 = 1 := by rw [hB]; exact pow_odd_mod_two (by decide) b
  have hB3div : B % 3 = 0 := by rw [hB, show b = (b - 1) + 1 by omega, pow_succ]; omega
  have hC1 : 1 ≤ C := by omega
  intro x y v d₀ rest hv1 hvle hstep hx_odd hx_gt hx3 hy_odd hy_gt hy3 hy hlen hwx
  have hv_lt : 2 ^ v < 3 * B ^ (C - 2) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hvle) hV
  obtain ⟨hyne, hydig, hywt, hd₀, hd₀ne, hrest_p⟩ := sRealizes_props hB3 hC1 hy
  have hd₀3 : d₀ % 3 ≠ 0 := by rw [← hydig, sdig_mod_three hB3div]; omega
  have hrow := sbCheckCop3Enc_sound hB3 hBodd hbots hd₀ hd₀3
  have hd0_sn : snVal (decide (d₀ < 0)) d₀.natAbs = d₀ := by
    by_cases hneg : d₀ < 0
    · simp only [hneg, decide_true, snVal, ↓reduceIte]; omega
    · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte]; omega
  have hsp := sbSplitFirst_spec hrest_p
  cases hsplit : (sbSplitFirst C rest).2 with
  | none =>
    rw [hsplit] at hsp
    set c := (sbSplitFirst C rest).1
    have hr_eq : rest = c := hsp.2
    rw [hr_eq] at hy hlen
    have hy_eq : (y : ℤ) = sbChunkVal B d₀ c := sRealizes_no_cap (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.1⟩) hy
    have hlast_pos : 0 < (match c.getLast? with | none => d₀ | some p => p.2) := sRealizes_last_pos hB3 hC1 hy (by omega)
    have hpos_full : c.length = W - 1 → ∀ p, c.getLast? = some p → 0 < p.2 := by
      intro _ p hp; rw [hp] at hlast_pos; exact hlast_pos
    obtain ⟨neg', mag', hval', hbot⟩ := sbAllBotFromNat_sound hB3 hBodd (encSDig B d₀) (!decide (d₀ < 0)) c
      (decide (d₀ < 0)) d₀.natAbs 0 1 hrow (by omega) hsp.1 hpos_full
    have hval_y : snVal neg' mag' = (y : ℤ) := by
      rw [hval', hd0_sn, pow_zero, one_mul, ← sbChunkVal_eq_add_zero, ← hy_eq]
    have hneg_f : neg' = false := by
      cases neg'
      · rfl
      · simp [snVal] at hval_y; omega
    have hmag_y : mag' = y := by rw [hneg_f] at hval_y; simp [snVal] at hval_y; exact hval_y
    have hlp : (match c.getLast? with | none => !decide (d₀ < 0) | some p => decide (0 < p.2)) = true := by
      cases hgl : c.getLast? with
      | none => rw [hgl] at hlast_pos; dsimp only at hlast_pos; simp [show ¬ d₀ < 0 by omega]
      | some p => rw [hgl] at hlast_pos; dsimp only at hlast_pos; simp [hlast_pos]
    rw [keySBAppend_eq_keySBNat, keySBNat_eq_keySB, hlp, zero_add,
      show 1 + c.length = c.length + 1 by omega, hneg_f, hmag_y] at hbot
    unfold checkBwdBotNat at hbot; dsimp only at hbot
    simp only [Bool.and_eq_true] at hbot
    have hR1 := hbot.1
    simp only [Bool.not_true, Bool.false_or, show ¬ y ≤ 1 by omega, decide_false,
      show (y % 2 == 0) = false by simp [hy_odd], Bool.false_eq_true, ↓reduceIte] at hR1
    have hRv := checkRange_sound hR1 hv1 hvle
    have hnum : 2 ^ v * y - 1 = 3 * x := by omega
    have hx_div : (2 ^ v * y - 1) / 3 = x := by rw [hnum]; exact Nat.mul_div_cancel_left x (by decide)
    have hnum_m3 : ((2 ^ v * y - 1) % 3 != 0) = false := by rw [hnum]; simp
    have hk_x := sKeyPosCop3_eq (C := C) hB3 hBodd hB3div (by omega) (by omega) hx3 hwx
    rw [hnum_m3, hx_div, hk_x] at hRv
    simp only [Bool.false_eq_true, ↓reduceIte, show ¬ x ≤ 1 by omega, decide_false,
      show (x % 3 == 0) = false by simp [hx3], Bool.or_self, decide_eq_true_eq] at hRv
    have hx_ne : (x : ℤ) ≠ 0 := by omega
    have hx_dig : sdig B (x : ℤ) ≠ 0 := by
      intro h0; have := sdig_mod_three hB3div (x : ℤ); rw [h0] at this; omega
    have henc := sEncode_sound (C := C) hB3 hx_ne
    rw [sStrip_of_sdig_ne_zero hx_dig] at henc
    have henc_len : (sEncode B C (x : ℤ)).2.length + 1 ≤ W := by
      have := (sRealizes_props hB3 hC1 henc).2.2.1; omega
    refine ⟨_, _, henc, henc_len, ?_⟩
    rw [hr_eq]; exact hRv
  | some dr =>
    rcases dr with ⟨d₁, rest1⟩
    rw [hsplit] at hsp
    set c := (sbSplitFirst C rest).1
    obtain ⟨hr_eq, hd₁, hd₁ne, hrest1_p⟩ := hsp.2
    rw [hr_eq] at hy hlen
    have hc_len : c.length + 1 + (rest1.length + 1) = (c ++ (C, d₁) :: rest1).length + 1 := by simp; omega
    obtain ⟨hdiv3, hbOut_m3, hbOut_ne, hbOut_dig, hbOut_top, gr, hgrC, z, hz, hzne, hx_eq, hx_wt⟩ :=
      sb_bwd_syr_carry_isolation hB hb hC hv1 hv_lt hstep hx3
        (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.1⟩) hy
    set A := sbChunkVal B d₀ c
    set t := sbChunkTop c
    set bOut : ℤ := ((2 : ℤ) ^ v * A - 1) / 3
    have hS_pos : (0 : ℤ) < (3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v := by positivity
    have hSz_ne : (3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * z ≠ 0 := mul_ne_zero (ne_of_gt hS_pos) hzne
    have hwt_Sz : 1 ≤ sWeight B ((3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * z) := sWeight_pos hB3 hSz_ne
    have hwt_bOut : 1 ≤ sWeight B bOut := sWeight_pos hB3 hbOut_ne
    have hz_pos : 0 < z := by
      have hbOut_lt : bOut.natAbs < B ^ (t + gr - 1) := by
        have h2 := sb_two_mul_natAbs_lt hB3 hBodd bOut
        have hpow : B ^ (sTop B bOut + 1) ≤ B ^ (t + gr - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      by_contra hzle
      have hzle1 : z ≤ -1 := by omega
      have hSz_le : (3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * z ≤ -1 := by
        have h1 : (3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * z ≤ (3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * (-1) :=
          Int.mul_le_mul_of_nonneg_left hzle1 (le_of_lt hS_pos)
        linarith
      have hBpow_pos : (0 : ℤ) < (B : ℤ) ^ (t + gr - 1) := by positivity
      have : (B : ℤ) ^ (t + gr - 1) * ((3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * z) ≤ -((B : ℤ) ^ (t + gr - 1)) := by
        have h1 := Int.mul_le_mul_of_nonneg_left hSz_le (le_of_lt hBpow_pos); linarith
      have hbOut_lt_z : (bOut.natAbs : ℤ) < (B : ℤ) ^ (t + gr - 1) := by exact_mod_cast hbOut_lt
      have hx_pos : (0 : ℤ) < bOut + (B : ℤ) ^ (t + gr - 1) * ((3 : ℤ) ^ (b - 1) * (2 : ℤ) ^ v * z) := by
        rw [← hx_eq]; omega
      omega
    obtain ⟨neg', mag', hval', hbot⟩ := sbAllBotFromNat_sound hB3 hBodd (encSDig B d₀) (!decide (d₀ < 0)) c
      (decide (d₀ < 0)) d₀.natAbs 0 1 hrow (by omega) hsp.1 (by omega)
    have hval_A : snVal neg' mag' = A := by
      rw [hval', hd0_sn, pow_zero, one_mul, ← sbChunkVal_eq_add_zero]
    have hAne : A ≠ 0 := (sbChunkVal_props hB3 hd₀ hd₀ne (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.2⟩)).1
    have hmag_pos : 1 ≤ mag' := by
      by_contra h0; have hm0 : mag' = 0 := by omega
      rw [hm0] at hval_A; cases neg' <;> simp [snVal] at hval_A <;> exact hAne hval_A.symm
    rw [keySBAppend_eq_keySBNat, keySBNat_eq_keySB, zero_add, show 1 + c.length = c.length + 1 by omega] at hbot
    unfold checkBwdBotNat at hbot; dsimp only at hbot
    simp only [Bool.and_eq_true] at hbot
    have hGe2 := hbot.2
    simp only [show ¬ W ≤ c.length + 1 by omega, ↓reduceIte] at hGe2
    have hGv := checkRange_sound hGe2 hv1 hvle
    have hdiv_sn : ((2 : ℤ) ^ v * snVal neg' mag' - 1) % 3 = 0 := by rw [hval_A]; exact hdiv3
    obtain ⟨hnum_m3, hbmag_val⟩ := bwdDiv3_spec neg' hmag_pos hv1 hdiv_sn
    rw [hval_A] at hbmag_val
    change snVal neg' (bwdNumNat neg' mag' v / 3) = bOut at hbmag_val
    have hbmag_nat : bwdNumNat neg' mag' v / 3 = bOut.natAbs := by rw [← hbmag_val, snVal_natAbs]
    have hbmag_m3 : bwdNumNat neg' mag' v / 3 % 3 ≠ 0 := by
      rw [hbmag_nat]; omega
    have hwb_eq : sWeightNatAux B (B / 2) neg' (bwdNumNat neg' mag' v / 3) (bwdNumNat neg' mag' v / 3) = sWeight B bOut := by
      rw [sWeightNatAux_eq hB3 hBodd, hbmag_val]; unfold sWeight; rw [hbmag_nat]
    have htopb_eq : sTopNatAux B (B / 2) neg' (bwdNumNat neg' mag' v / 3) (bwdNumNat neg' mag' v / 3) = sTop B bOut := by
      rw [sTopNatAux_eq hB3 hBodd, hbmag_val]; unfold sTop; rw [hbmag_nat]
    have hencb_eq : sEncodeNat B (B / 2) C neg' (bwdNumNat neg' mag' v / 3) =
        (encSDig B (sEncode B C bOut).1, (sEncode B C bOut).2.map (fun p => (p.1, encSDig B p.2))) := by
      rw [sEncodeNat_eq hB3 hBodd, hbmag_val]
    rw [show (bwdNumNat neg' mag' v % 3 != 0) = false by simp [hnum_m3],
        show (bwdNumNat neg' mag' v / 3 % 3 == 0) = false by simp [hbmag_m3],
        hwb_eq, htopb_eq, hencb_eq, keySBNat_eq_keySB] at hGv
    simp only [Bool.false_eq_true, ↓reduceIte, show ¬ W ≤ sWeight B bOut by omega] at hGv
    have hencB := sEncode_sound (C := C) hB3 hbOut_ne
    rw [sStrip_of_sdig_ne_zero hbOut_dig] at hencB
    have hencB_len : (sEncode B C bOut).2.length + 1 = sWeight B bOut :=
      (sRealizes_props hB3 hC1 hencB).2.2.1.symm
    have hup_v := hups v hv1 hvle
    obtain ⟨outD0', outRest', hreal', hrank'⟩ :=
      checkBwdChunksNat_sound hB hb hC hW hv_lt hup_v
        (basePos := 0) (prevTop := t) (prevShift := 1) (prevOutTop := sTop B bOut) (gr := gr)
        hGv hz hz_pos rfl hencB_len.symm (by omega) (by omega)
        (by omega) (by omega) (by omega) hgrC (by omega) (by omega) hbOut_ne (by simp) hbOut_dig hencB
    rw [zero_add, ← hx_eq] at hreal'
    have hlen' : outRest'.length + 1 ≤ W := by
      have := (sRealizes_props hB3 hC1 hreal').2.2.1; omega
    refine ⟨outD0', outRest', hreal', hlen', ?_⟩
    rw [hr_eq]; exact hrank'

-- === Fast Direct `W = 2` Backward Checker (NO `SBUpBst` Needed for `B = 27, 81`!) ===

/-- 100% pure-`ℕ` single-pass `W = 2` backward row checker for `3`-coprime digit `(e₀, neg, mag)`. -/
def checkBwdTwoRowNat (B b C Vmax : ℕ) (tree : RankBst) (e₀ : ℕ) (neg : Bool) (mag : ℕ) : Bool :=
  let H := B / 2
  let scale3 := 3 ^ (b - 1)
  let ok1 :=
    if neg || mag ≤ 1 || mag % 2 == 0 then true
    else checkRange 1 Vmax fun v =>
      let num := 2 ^ v * mag - 1
      if num % 3 != 0 then true
      else
        let x := num / 3
        if x ≤ 1 || x % 3 == 0 then true
        else match sKeyPosCop3 B H C 2 x with
          | none => true
          | some kx => decide (tree.get kx < tree.get e₀)
  let okExact := checkRange 1 (C - 1) fun g =>
    let pw := B ^ g
    checkRange 1 H fun d₁ =>
      let y := if neg then d₁ * pw - mag else d₁ * pw + mag
      if y ≤ 1 || y % 2 == 0 then true
      else checkRange 1 Vmax fun v =>
        let num := 2 ^ v * y - 1
        if num % 3 != 0 then true
        else
          let x := num / 3
          if x ≤ 1 || x % 3 == 0 then true
          else match sKeyPosCop3 B H C 2 x with
            | none => true
            | some kx => decide (tree.get kx < tree.get (keySBStep B C e₀ g (H + 1 + d₁)))
  let okIso := checkRange 1 Vmax fun v =>
    let num := bwdNumNat neg mag v
    if num % 3 != 0 then true
    else
      let bmag := num / 3
      if bmag % 3 == 0 || 2 ≤ sWeightNatAux B H neg bmag bmag then true
      else
        let encB := sEncodeNat B H C neg bmag
        let topB := sTopNatAux B H neg bmag bmag
        let S := scale3 * 2 ^ v
        checkRange 1 H fun d₁ =>
          let U := S * d₁
          match sSinglePos B H U 0 U with
          | none => true
          | some vu =>
            let glo := min C (C + vu.1 - (1 + topB))
            let rSrc := tree.get (keySBStep B C e₀ C (H + 1 + d₁))
            checkRange glo C fun ng =>
              decide (tree.get (keySBStep B C encB.1 ng vu.2) < rSrc)
  ok1 && okExact && okIso

theorem checkBwdTwoNat_sound {B b C Vmax : ℕ} (hB : B = 3 ^ b) (hb : 1 ≤ b) (hC : 3 ≤ C)
    (hV : 2 ^ Vmax < 3 * B ^ (C - 2))
    {tree : RankBst}
    (hrows : sbCheckCop3Enc B (checkBwdTwoRowNat B b C Vmax tree) = true) :
    ∀ {x y v : ℕ} {d₀ : ℤ} {rest : List (ℕ × ℤ)},
      1 ≤ v → v ≤ Vmax → 2 ^ v * y = 3 * x + 1 →
      x % 2 = 1 → 1 < x → x % 3 ≠ 0 →
      y % 2 = 1 → 1 < y → y % 3 ≠ 0 →
      SRealizes B C d₀ rest (y : ℤ) → rest.length + 1 ≤ 2 →
      sWeight B (x : ℤ) ≤ 2 →
      ∃ d₀' rest', SRealizes B C d₀' rest' (x : ℤ) ∧
        rest'.length + 1 ≤ 2 ∧
        tree.get (keySB B C d₀' rest') < tree.get (keySB B C d₀ rest) := by
  have hB3 : 3 ≤ B := by
    rw [hB]; exact le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
  have hBodd : B % 2 = 1 := by rw [hB]; exact pow_odd_mod_two (by decide) b
  have hB3div : B % 3 = 0 := by rw [hB, show b = (b - 1) + 1 by omega, pow_succ]; omega
  have hC1 : 1 ≤ C := by omega
  intro x y v d₀ rest hv1 hvle hstep hx_odd hx_gt hx3 hy_odd hy_gt hy3 hy hlen hwx
  have hv_lt : 2 ^ v < 3 * B ^ (C - 2) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hvle) hV
  obtain ⟨_, hydig, _, hd₀, hd₀ne, hrest_p⟩ := sRealizes_props hB3 hC1 hy
  have hd₀3 : d₀ % 3 ≠ 0 := by rw [← hydig, sdig_mod_three hB3div]; omega
  have hrow := sbCheckCop3Enc_sound hB3 hBodd hrows hd₀ hd₀3
  unfold checkBwdTwoRowNat at hrow; dsimp only at hrow
  simp only [Bool.and_eq_true] at hrow
  have hx_ne : (x : ℤ) ≠ 0 := by omega
  have hx_dig : sdig B (x : ℤ) ≠ 0 := by
    intro h0; have := sdig_mod_three hB3div (x : ℤ); rw [h0] at this; omega
  have hk_x := sKeyPosCop3_eq (C := C) hB3 hBodd hB3div (by decide) (by omega) hx3 hwx
  have hnum : 2 ^ v * y - 1 = 3 * x := by omega
  have hx_div : (2 ^ v * y - 1) / 3 = x := by rw [hnum]; exact Nat.mul_div_cancel_left x (by decide)
  have hnum_m3 : ((2 ^ v * y - 1) % 3 != 0) = false := by rw [hnum]; simp
  cases rest with
  | nil =>
    have hy_eq : (y : ℤ) = d₀ := sRealizes_no_cap (by simp) hy
    have h1 := hrow.1.1
    have hnot_neg : decide (d₀ < 0) = false := by simp [show ¬ d₀ < 0 by omega]
    have hmag_y : d₀.natAbs = y := by omega
    rw [hnot_neg, hmag_y] at h1
    simp only [Bool.false_or, show ¬ y ≤ 1 by omega, decide_false,
      show (y % 2 == 0) = false by simp [hy_odd], Bool.false_eq_true, ↓reduceIte] at h1
    have h1v := checkRange_sound h1 hv1 hvle
    rw [hnum_m3, hx_div, hk_x] at h1v
    have hk_src : encSDig B d₀ = keySB B C d₀ [] := rfl
    rw [hk_src] at h1v
    simp only [Bool.false_eq_true, ↓reduceIte, show ¬ x ≤ 1 by omega, decide_false,
      show (x % 3 == 0) = false by simp [hx3], Bool.or_self, decide_eq_true_eq] at h1v
    have henc := sEncode_sound (C := C) hB3 hx_ne
    rw [sStrip_of_sdig_ne_zero hx_dig] at henc
    exact ⟨_, _, henc, by have := (sRealizes_props hB3 hC1 henc).2.2.1; omega, h1v⟩
  | cons p tl =>
    cases tl with
    | cons _ _ => simp at hlen
    | nil =>
      rcases p with ⟨g, d₁⟩
      have hd1_pos : 0 < d₁ := by simpa using sRealizes_last_pos hB3 hC1 hy (by omega)
      have hp := hrest_p (g, d₁) (List.mem_cons_self ..)
      have hd1_hi : d₁ ≤ ((B / 2 : ℕ) : ℤ) := by
        have := (sdig_bounds hB3 d₁).2; rwa [hp.2.2.1] at this
      have hd1_nat : (d₁.toNat : ℤ) = d₁ := Int.toNat_of_nonneg (le_of_lt hd1_pos)
      have he_d1 : B / 2 + 1 + d₁.toNat = encSDig B d₁ := by unfold encSDig; omega
      by_cases hgC : g < C
      · have hy_eq : (y : ℤ) = d₀ + (B : ℤ) ^ g * d₁ := by
          have := sRealizes_no_cap (by simp [hp.1, hgC]) hy
          simpa [sbChunkVal] using this
        have hEx := checkRange_sound hrow.1.2 hp.1 (by omega)
        have hExd := checkRange_sound hEx (g := d₁.toNat) (by omega) (by omega)
        have hy_nat : (if decide (d₀ < 0) then d₁.toNat * B ^ g - d₀.natAbs else d₁.toNat * B ^ g + d₀.natAbs) = y := by
          by_cases hneg : d₀ < 0
          · simp only [hneg, decide_true, ↓reduceIte]
            have h1 : (d₁.toNat : ℤ) * (B : ℤ) ^ g = (B : ℤ) ^ g * d₁ := by rw [hd1_nat, mul_comm]
            have h2 : -(d₀.natAbs : ℤ) = d₀ := by omega
            have h3 : ((d₁.toNat * B ^ g : ℕ) : ℤ) = (B : ℤ) ^ g * d₁ := by push_cast; exact h1
            omega
          · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
            have h1 : (d₁.toNat : ℤ) * (B : ℤ) ^ g = (B : ℤ) ^ g * d₁ := by rw [hd1_nat, mul_comm]
            have h2 : (d₀.natAbs : ℤ) = d₀ := by omega
            have h3 : ((d₁.toNat * B ^ g + d₀.natAbs : ℕ) : ℤ) = (y : ℤ) := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, h1, h2]; linarith [hy_eq]
            exact_mod_cast h3
        rw [hy_nat] at hExd
        simp only [show ¬ y ≤ 1 by omega, decide_false,
          show (y % 2 == 0) = false by simp [hy_odd], Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hExd
        have hExv := checkRange_sound hExd hv1 hvle
        rw [hnum_m3, hx_div, hk_x, he_d1] at hExv
        have hk_src : keySBStep B C (encSDig B d₀) g (encSDig B d₁) = keySB B C d₀ [(g, d₁)] := rfl
        rw [hk_src] at hExv
        simp only [Bool.false_eq_true, ↓reduceIte, show ¬ x ≤ 1 by omega, decide_false,
          show (x % 3 == 0) = false by simp [hx3], Bool.or_self, decide_eq_true_eq] at hExv
        have henc := sEncode_sound (C := C) hB3 hx_ne
        rw [sStrip_of_sdig_ne_zero hx_dig] at henc
        exact ⟨_, _, henc, by have := (sRealizes_props hB3 hC1 henc).2.2.1; omega, hExv⟩
      · have hg_eq : g = C := by omega
        subst g
        have hy' : SRealizes B C d₀ ([] ++ (C, d₁) :: []) (y : ℤ) := hy
        obtain ⟨hdiv3, hbOut_m3, hbOut_ne, hbOut_dig, hbOut_top, gr, hgrC, z, hz, hzne, hx_eq, hx_wt⟩ :=
          sb_bwd_syr_carry_isolation hB hb hC hv1 hv_lt hstep hx3 (by simp) hy'
        have hz_eq : z = d₁ := by simpa [sbChunkVal] using sRealizes_no_cap (by simp) hz
        rw [hz_eq] at hx_eq hx_wt
        simp only [sbChunkVal, sbChunkTop, zero_add] at hx_eq hx_wt hdiv3 hbOut_m3 hbOut_ne hbOut_dig hbOut_top
        set S := 3 ^ (b - 1) * 2 ^ v
        set bOut : ℤ := ((2 : ℤ) ^ v * d₀ - 1) / 3
        set U : ℤ := (S : ℤ) * d₁
        change sTop B bOut + 1 ≤ C - 1 at hbOut_top
        change sWeight B (x : ℤ) = sWeight B bOut + sWeight B U at hx_wt
        change (x : ℤ) = bOut + (B : ℤ) ^ (gr - 1) * U at hx_eq
        have hS_pos : 0 < S := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
        have hUne : U ≠ 0 := mul_ne_zero (by omega) (by omega)
        have hw_bOut : 1 ≤ sWeight B bOut := sWeight_pos hB3 hbOut_ne
        have hw_U : 1 ≤ sWeight B U := sWeight_pos hB3 hUne
        have hw_bOut1 : sWeight B bOut = 1 := by omega
        have hw_U1 : sWeight B U = 1 := by omega
        have hd0_sn : snVal (decide (d₀ < 0)) d₀.natAbs = d₀ := by
          by_cases hneg : d₀ < 0
          · simp only [hneg, decide_true, snVal, ↓reduceIte]; omega
          · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte]; omega
        have hdiv_sn : ((2 : ℤ) ^ v * snVal (decide (d₀ < 0)) d₀.natAbs - 1) % 3 = 0 := by rw [hd0_sn]; exact hdiv3
        obtain ⟨hnum_m3', hbmag_val⟩ := bwdDiv3_spec (decide (d₀ < 0)) (by omega) hv1 hdiv_sn
        rw [hd0_sn] at hbmag_val
        change snVal (decide (d₀ < 0)) (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) = bOut at hbmag_val
        have hbmag_nat : bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 = bOut.natAbs := by
          rw [← hbmag_val, snVal_natAbs]
        have hbmag_m3 : bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 % 3 ≠ 0 := by rw [hbmag_nat]; omega
        have hwb_eq : sWeightNatAux B (B / 2) (decide (d₀ < 0))
            (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) = sWeight B bOut := by
          rw [sWeightNatAux_eq hB3 hBodd, hbmag_val]; unfold sWeight; rw [hbmag_nat]
        have htopb_eq : sTopNatAux B (B / 2) (decide (d₀ < 0))
            (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) = sTop B bOut := by
          rw [sTopNatAux_eq hB3 hBodd, hbmag_val]; unfold sTop; rw [hbmag_nat]
        have hencb_eq : sEncodeNat B (B / 2) C (decide (d₀ < 0)) (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3) =
            (encSDig B (sEncode B C bOut).1, (sEncode B C bOut).2.map (fun p => (p.1, encSDig B p.2))) := by
          rw [sEncodeNat_eq hB3 hBodd, hbmag_val]
        have hIsoV := checkRange_sound hrow.2 hv1 hvle
        rw [show (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v % 3 != 0) = false by simp [hnum_m3'],
            show (bwdNumNat (decide (d₀ < 0)) d₀.natAbs v / 3 % 3 == 0) = false by simp [hbmag_m3],
            hwb_eq, htopb_eq, hencb_eq] at hIsoV
        simp only [Bool.false_or, Bool.false_eq_true, show ¬ 2 ≤ sWeight B bOut by omega, decide_false, ↓reduceIte] at hIsoV
        have hId := checkRange_sound hIsoV (g := d₁.toNat) (by omega) (by omega)
        have hU_nat_eq : ((S * d₁.toNat : ℕ) : ℤ) = U := by
          dsimp only [U]; push_cast; rw [hd1_nat]
        have hU_pos : 0 < S * d₁.toNat := Nat.mul_pos hS_pos (by omega)
        have hspU := sSinglePos_eq (C := C) hB3 hBodd (S * d₁.toNat) 0 (S * d₁.toNat)
          hU_pos le_rfl (by rw [hU_nat_eq]; exact hw_U1)
        rw [hU_nat_eq, zero_add] at hspU
        rw [hspU, he_d1] at hId
        dsimp only at hId
        have hgap_ge : 1 ≤ gr - 1 + sVal B U - sTop B bOut := by omega
        have hgap_lo : min C (C + sVal B U - (1 + sTop B bOut)) ≤
            min (gr - 1 + sVal B U - sTop B bOut) C :=
          Nat.le_min.mpr ⟨by omega, Nat.min_le_left _ _⟩
        have hrank := checkRange_sound hId hgap_lo (Nat.min_le_right _ _)
        rw [decide_eq_true_eq] at hrank
        have hk_src : keySBStep B C (encSDig B d₀) C (encSDig B d₁) = keySB B C d₀ [(C, d₁)] := rfl
        have hk_dst : keySBStep B C (encSDig B (sEncode B C bOut).1)
            (min (gr - 1 + sVal B U - sTop B bOut) C) (encSDig B (sEncode B C U).1) =
            keySB B C (sEncode B C bOut).1 [(min (gr - 1 + sVal B U - sTop B bOut) C, (sEncode B C U).1)] := rfl
        rw [hk_src, hk_dst] at hrank
        have hencB := sEncode_sound (C := C) hB3 hbOut_ne
        rw [sStrip_of_sdig_ne_zero hbOut_dig] at hencB
        have hencB_nil : (sEncode B C bOut).2 = [] := by
          have hlenB := (sRealizes_props hB3 hC1 hencB).2.2.1
          rw [hw_bOut1] at hlenB
          exact List.eq_nil_of_length_eq_zero (Nat.succ_injective hlenB.symm)
        have hencU := sEncode_sound (C := C) hB3 hUne
        obtain ⟨hUstr_eq, _, _, hUstr_wt, _⟩ := sStrip_spec hB3 hUne
        have hencU_nil : (sEncode B C U).2 = [] := by
          have hlenU := (sRealizes_props hB3 hC1 hencU).2.2.1
          rw [hUstr_wt, hw_U1] at hlenU
          exact List.eq_nil_of_length_eq_zero (Nat.succ_injective hlenU.symm)
        rw [hencB_nil] at hencB; rw [hencU_nil] at hencU
        have hcat := sRealizes_concat hB3 hC1 hencB hencU hgap_ge
        rw [List.nil_append] at hcat
        have hexp : sTop B bOut + (gr - 1 + sVal B U - sTop B bOut) = (gr - 1) + sVal B U := by omega
        rw [hexp, pow_add, mul_assoc, ← hUstr_eq, ← hx_eq] at hcat
        exact ⟨_, _, hcat, by simp, hrank⟩

-- === Universal Backward Strict-DAG Global All-Orbit Escape & ALL-K Cycle Theorem ===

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

/-- **Universal Backward Signed Base-`3^b` Global All-Orbit Escape Induction**:
for ANY odd `x > 1`, within `M + 2` odd steps the orbit MUST reach `1`, exceed `sWeight B > W`,
OR take a `2`-adic jump `syracuseVal > Vmax`! -/
theorem sb_bwd_escape_of_step {B C W Vmax M : ℕ} (hB : 3 ≤ B) (hC : 1 ≤ C) (h3 : B % 3 = 0)
    {tree : RankBst} (hmax : tree.maxLe M = true)
    (hstep : ∀ {x y v : ℕ} {d₀ : ℤ} {rest : List (ℕ × ℤ)},
      1 ≤ v → v ≤ Vmax → 2 ^ v * y = 3 * x + 1 →
      x % 2 = 1 → 1 < x → x % 3 ≠ 0 →
      y % 2 = 1 → 1 < y → y % 3 ≠ 0 →
      SRealizes B C d₀ rest (y : ℤ) → rest.length + 1 ≤ W →
      sWeight B (x : ℤ) ≤ W →
      ∃ d₀' rest', SRealizes B C d₀' rest' (x : ℤ) ∧
        rest'.length + 1 ≤ W ∧
        tree.get (keySB B C d₀' rest') < tree.get (keySB B C d₀ rest)) :
    ∀ {x : ℕ}, x % 2 = 1 → 1 < x →
      ∃ i ≤ M + 2,
        syracuseIter i x = 1 ∨
        (1 ≤ i ∧ W + 1 ≤ sWeight B (syracuseIter i x : ℤ)) ∨
        (1 ≤ i ∧ Vmax + 1 ≤ syracuseVal (syracuseIter i x)) := by
  intro x hodd _
  by_contra hno
  push Not at hno
  have hgt_all : ∀ i ≤ M + 2, 1 < syracuseIter i x := by
    intro i hi
    have hne1 := (hno i hi).1
    have ho := syracuseIter_odd hodd i
    omega
  have hwt_all : ∀ i, 1 ≤ i → i ≤ M + 2 → sWeight B (syracuseIter i x : ℤ) ≤ W := by
    intro i hi1 hi2; have := (hno i hi2).2.1 hi1; omega
  have hv_all : ∀ i, 1 ≤ i → i ≤ M + 2 → syracuseVal (syracuseIter i x) ≤ Vmax := by
    intro i hi1 hi2; have := (hno i hi2).2.2 hi1; omega
  have h3_all : ∀ i, 1 ≤ i → syracuseIter i x % 3 ≠ 0 := by
    intro i hi1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [syracuseIter_succ']; exact syracuseStep_mod_three_ne_zero _
  have hclimb : ∀ m, m ≤ M + 1 → ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)},
      SRealizes B C d₀ rest (syracuseIter (m + 1) x : ℤ) → rest.length + 1 ≤ W →
      m ≤ tree.get (keySB B C d₀ rest) := by
    intro m; induction m with
    | zero => intro _ _ _ _ _; exact Nat.zero_le _
    | succ m ih =>
      intro hm d₀ rest hr hlen
      set x' := syracuseIter (m + 1) x
      set y' := syracuseIter (m + 2) x
      have hy'_eq : y' = syracuseStep x' := syracuseIter_succ' (m + 1) x
      have hx'_odd : x' % 2 = 1 := syracuseIter_odd hodd (m + 1)
      have hy'_odd : y' % 2 = 1 := syracuseIter_odd hodd (m + 2)
      have hmul : 2 ^ syracuseVal x' * y' = 3 * x' + 1 := by rw [hy'_eq]; exact syracuseVal_mul_syracuseStep x'
      obtain ⟨d₀', rest', hr', hlen', hlt'⟩ :=
        hstep (syracuseVal_pos_of_odd hx'_odd) (hv_all (m + 1) (by omega) (by omega)) hmul
          hx'_odd (hgt_all (m + 1) (by omega)) (h3_all (m + 1) (by omega))
          hy'_odd (hgt_all (m + 2) (by omega)) (h3_all (m + 2) (by omega))
          hr hlen (hwt_all (m + 1) (by omega) (by omega))
      have hm_le := ih (by omega) hr' hlen'
      omega
  set yM := syracuseIter (M + 2) x
  have hyM_ne : (yM : ℤ) ≠ 0 := by have := hgt_all (M + 2) le_rfl; omega
  have hyM_dig : sdig B (yM : ℤ) ≠ 0 := by
    intro h0; have hm := sdig_mod_three h3 (yM : ℤ); have h3y := h3_all (M + 2) (by omega)
    rw [h0] at hm; change yM % 3 ≠ 0 at h3y; omega
  have henc := sEncode_sound (C := C) hB hyM_ne
  rw [sStrip_of_sdig_ne_zero hyM_dig] at henc
  have henc_len : (sEncode B C (yM : ℤ)).2.length + 1 ≤ W := by
    have hlen1 := (sRealizes_props hB hC henc).2.2.1
    have hwt1 := hwt_all (M + 2) (by omega) le_rfl
    change sWeight B (yM : ℤ) ≤ W at hwt1
    omega
  have hge := hclimb (M + 1) le_rfl henc henc_len
  have hle := RankBst.get_le_of_maxLe hmax (keySB B C (sEncode B C (yM : ℤ)).1 (sEncode B C (yM : ℤ)).2)
  omega

/-- Immediate ALL-`K` cycle corollary of backward all-orbit escape! -/
theorem all_K_cycle_of_bwd_escape {B W Vmax M : ℕ}
    (hesc : ∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ M + 2,
      syracuseIter i x = 1 ∨
      (1 ≤ i ∧ W + 1 ≤ sWeight B (syracuseIter i x : ℤ)) ∨
      (1 ≤ i ∧ Vmax + 1 ≤ syracuseVal (syracuseIter i x)))
    {K n₀ : ℕ} (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    (∃ j < K, W + 1 ≤ sWeight B (syracuseIter j n₀ : ℤ)) ∨
    (∃ j < K, Vmax + 1 ≤ syracuseVal (syracuseIter j n₀)) := by
  have hper : ∀ m, syracuseIter m n₀ = syracuseIter (m % K) n₀ := by
    intro m
    have hmul : ∀ q r, syracuseIter (q * K + r) n₀ = syracuseIter r n₀ := by
      intro q; induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        rw [show (q + 1) * K + r = (q * K + r) + K by ring, syracuseIter_add, hcyc, ih]
    conv_lhs => rw [← Nat.div_add_mod m K, mul_comm K]
    exact hmul (m / K) (m % K)
  have h1_fix : ∀ k, syracuseIter k 1 = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [syracuseIter_succ', ih]; decide
  obtain ⟨i, _, h1 | ⟨_, hw⟩ | ⟨_, hv⟩⟩ := hesc n₀ hodd hgt
  · exfalso
    have hback : syracuseIter (K - i % K) (syracuseIter (i % K) n₀) = n₀ := by
      rw [← syracuseIter_add, Nat.sub_add_cancel (le_of_lt (Nat.mod_lt i hK)), hcyc]
    rw [← hper i, h1, h1_fix] at hback; omega
  · exact Or.inl ⟨i % K, Nat.mod_lt i hK, by rwa [← hper i]⟩
  · exact Or.inr ⟨i % K, Nat.mod_lt i hK, by rwa [← hper i]⟩

end OddPureNatGMPEvaluatorAndSoundness

/-! ## §4. FOUR Backward Signed Base-`3^b` Strict-DAG World Records (`BT, S9, S27, S81`) -/

section BackwardSignedBaseThreePowBWorldRecords

private def bt3Tree_p1 : RankBst :=
  (.N 5439 2 (.N 855 5 (.N 411 3 (.N 339 13 (.N 287 1 (.N 275 15 (.N 63 9 (.L 31 15) .E) (.N 283 1 (.L 279 10) .E)) (.N 315 7 (.N 311 11 (.L 307 12) .E) (.L 319 8))) (.N 375 6 (.N 351 2 (.N 347 20 (.L 343 12) .E) (.L 371 11)) (.N 403 12 (.N 383 1 (.L 379 1) .E) (.L 407 11)))) (.N 503 6 (.N 467 14 (.N 439 8 (.N 435 13 (.L 415 2) .E) (.N 447 3 (.L 443 6) .E)) (.N 479 3 (.N 475 8 (.L 471 7) .E) (.L 499 12))) (.N 819 14 (.N 787 10 (.N 511 3 (.L 507 3) .E) (.L 791 2)) (.N 831 1 (.N 827 3 (.L 823 10) .E) (.L 851 10))))) (.N 1019 1 (.N 947 8 (.N 895 1 (.N 883 9 (.N 863 1 (.L 859 1) .E) (.N 891 8 (.L 887 16) .E)) (.N 923 1 (.N 919 6 (.L 915 6) .E) (.L 927 1))) (.N 983 2 (.N 959 1 (.N 955 1 (.L 951 4) .E) (.L 979 7)) (.N 1011 8 (.N 991 1 (.L 987 1) .E) (.L 1015 3)))) (.N 5055 2 (.N 4895 3 (.N 4415 1 (.N 4383 1 (.L 1023 1) .E) (.N 4599 1 (.L 4447 1) .E)) (.N 4991 2 (.N 4959 2 (.L 4927 1) .E) (.L 5023 2))) (.N 5107 3 (.N 5083 2 (.N 5079 3 (.L 5075 9) .E) (.L 5087 2)) (.N 5119 2 (.N 5115 2 (.L 5111 3) .E) (.L 5407 3)))))) (.N 8179 1 (.N 7483 2 (.N 6943 3 (.N 6131 1 (.N 5919 1 (.N 5619 1 (.L 5587 2) .E) (.N 6099 1 (.L 5951 1) .E)) (.N 6611 2 (.N 6463 2 (.L 6431 1) .E) (.L 6643 1))) (.N 7447 2 (.N 7155 1 (.N 7123 2 (.L 6975 1) .E) (.L 7443 9)) (.N 7475 25 (.N 7455 1 (.L 7451 1) .E) (.L 7479 5)))) (.N 7967 2 (.N 7635 2 (.N 7539 1 (.N 7507 8 (.L 7487 2) .E) (.N 7603 1 (.L 7571 2) .E)) (.N 7959 2 (.N 7955 8 (.L 7667 1) .E) (.L 7963 2))) (.N 8019 5 (.N 7995 1 (.N 7991 1 (.L 7987 9) .E) (.L 7999 1)) (.N 8115 1 (.N 8083 2 (.L 8051 1) .E) (.L 8147 2))))) (.N 15827 1 (.N 15135 1 (.N 13779 1 (.N 13151 1 (.N 13119 2 (.L 13087 2) .E) (.N 13631 1 (.L 13267 1) .E)) (.N 14655 1 (.N 14291 1 (.L 14111 1) .E) (.L 14803 1))) (.N 15671 1 (.N 15639 1 (.N 15635 3 (.L 15315 1) .E) (.L 15667 2)) (.N 15699 2 (.N 15679 1 (.L 15675 1) .E) (.L 15763 1)))) (.N 69911 3 (.N 16179 2 (.N 16155 1 (.N 16151 1 (.L 16147 2) .E) (.L 16159 1)) (.N 16339 1 (.N 16275 1 (.L 16211 1) .E) (.L 69907 9))) (.N 69947 1 (.N 69939 9 (.N 69919 1 (.L 69915 2) .E) (.L 69943 5)) (.N 69975 2 (.N 69971 2 (.L 69951 1) .E) (.L 69979 1)))))))

private def bt3Tree_p2 : RankBst :=
  (.N 79639 2 (.N 78199 2 (.N 71031 1 (.N 70583 2 (.N 70451 2 (.N 70071 1 (.N 70007 2 (.L 70003 1) .E) (.N 70419 5 (.L 70135 1) .E)) (.N 70463 1 (.N 70459 1 (.L 70455 2) .E) (.L 70519 3))) (.N 70995 2 (.N 70963 1 (.N 70931 2 (.L 70647 1) .E) (.L 70967 1)) (.N 71007 1 (.N 71003 1 (.L 70999 1) .E) (.L 71027 1)))) (.N 78111 3 (.N 72567 1 (.N 71443 1 (.N 71159 1 (.L 71095 1) .E) (.N 71543 1 (.L 71479 1) .E)) (.N 78103 3 (.N 78099 11 (.L 73591 1) .E) (.L 78107 2))) (.N 78163 19 (.N 78139 2 (.N 78135 22 (.L 78131 9) .E) (.L 78143 2)) (.N 78175 1 (.N 78171 1 (.L 78167 1) .E) (.L 78195 5))))) (.N 78771 1 (.N 78643 6 (.N 78327 1 (.N 78263 1 (.N 78259 1 (.L 78227 1) .E) (.N 78323 1 (.L 78291 1) .E)) (.N 78619 1 (.N 78615 2 (.L 78611 7) .E) (.L 78623 1))) (.N 78707 4 (.N 78655 1 (.N 78651 1 (.L 78647 3) .E) (.L 78675 5)) (.N 78719 1 (.N 78715 2 (.L 78711 9) .E) (.L 78739 1)))) (.N 79159 2 (.N 79123 17 (.N 78835 1 (.N 78803 1 (.L 78775 2) .E) (.L 78839 1)) (.N 79135 1 (.N 79131 2 (.L 79127 5) .E) (.L 79155 5))) (.N 79251 2 (.N 79187 2 (.N 79167 1 (.L 79163 1) .E) (.L 79219 2)) (.N 79347 1 (.N 79315 1 (.L 79283 1) .E) (.L 79635 4)))))) (.N 80759 1 (.N 80159 1 (.N 79743 1 (.N 79679 1 (.N 79667 2 (.N 79647 1 (.L 79643 1) .E) (.N 79675 1 (.L 79671 2) .E)) (.N 79735 2 (.N 79731 2 (.L 79699 3) .E) (.L 79739 1))) (.N 79859 1 (.N 79799 1 (.N 79795 1 (.L 79763 1) .E) (.L 79827 1)) (.N 80151 2 (.N 80147 5 (.L 79863 1) .E) (.L 80155 1)))) (.N 80659 3 (.N 80243 4 (.N 80187 1 (.N 80183 2 (.L 80179 3) .E) (.N 80211 5 (.L 80191 1) .E)) (.N 80339 1 (.N 80307 1 (.L 80275 1) .E) (.L 80371 1))) (.N 80695 2 (.N 80671 1 (.N 80667 1 (.L 80663 2) .E) (.L 80691 2)) (.N 80723 4 (.N 80703 1 (.L 80699 1) .E) (.L 80755 2))))) (.N 81691 1 (.N 81211 1 (.N 81175 1 (.N 80851 1 (.N 80819 1 (.L 80787 1) .E) (.N 81171 4 (.L 80883 1) .E)) (.N 81203 3 (.N 81183 1 (.L 81179 1) .E) (.L 81207 2))) (.N 81331 1 (.N 81267 2 (.N 81235 4 (.L 81215 1) .E) (.L 81299 1)) (.N 81683 3 (.N 81395 1 (.L 81363 1) .E) (.L 81687 1)))) (.N 81843 1 (.N 81727 1 (.N 81719 2 (.N 81715 2 (.L 81695 1) .E) (.L 81723 1)) (.N 81783 1 (.N 81779 2 (.L 81747 3) .E) (.L 81811 1))) (.N 86299 6 (.N 86291 8 (.N 81907 1 (.L 81875 1) .E) (.L 86295 6)) (.N 86327 4 (.N 86323 5 (.L 86303 2) .E) (.L 86331 2)))))))

private def bt3Tree_p3 : RankBst :=
  (.N 111091 1 (.N 95219 1 (.N 94483 10 (.N 86931 2 (.N 86515 1 (.N 86419 3 (.N 86387 6 (.L 86355 6) .E) (.N 86483 2 (.L 86451 1) .E)) (.N 86867 5 (.N 86835 3 (.L 86803 7) .E) (.L 86899 1))) (.N 87859 3 (.N 87027 1 (.N 86995 2 (.L 86963 1) .E) (.L 87315 23)) (.N 89363 2 (.N 88883 2 (.L 88339 3) .E) (.L 89907 1)))) (.N 95007 1 (.N 94675 1 (.N 94579 3 (.N 94547 2 (.L 94515 4) .E) (.N 94643 1 (.L 94611 1) .E)) (.N 94999 3 (.N 94995 3 (.L 94707 1) .E) (.L 95003 1))) (.N 95059 1 (.N 95035 1 (.N 95031 1 (.L 95027 2) .E) (.L 95039 1)) (.N 95155 1 (.N 95123 1 (.L 95091 1) .E) (.L 95187 1))))) (.N 103187 3 (.N 102707 1 (.N 98099 1 (.N 96531 4 (.N 96051 1 (.L 95507 3) .E) (.N 97555 3 (.L 97075 1) .E)) (.N 102683 1 (.N 102679 5 (.L 102675 2) .E) (.L 102687 1))) (.N 102771 1 (.N 102719 1 (.N 102715 1 (.L 102711 1) .E) (.L 102739 1)) (.N 102867 1 (.N 102835 1 (.L 102803 1) .E) (.L 102899 1)))) (.N 105267 1 (.N 103379 2 (.N 103283 1 (.N 103251 2 (.L 103219 4) .E) (.N 103347 1 (.L 103315 2) .E)) (.N 104243 1 (.N 103699 1 (.L 103411 1) .E) (.L 104723 1))) (.N 110931 7 (.N 110867 6 (.N 106291 1 (.L 105747 1) .E) (.L 110899 7)) (.N 111027 1 (.N 110995 2 (.L 110963 1) .E) (.L 111059 2)))))) (.N 119795 1 (.N 119059 7 (.N 111507 1 (.N 111415 1 (.N 111387 1 (.N 111383 1 (.L 111379 24) .E) (.N 111411 3 (.L 111391 1) .E)) (.N 111443 4 (.N 111423 1 (.L 111419 1) .E) (.L 111475 1))) (.N 112435 1 (.N 111603 1 (.N 111571 1 (.L 111539 1) .E) (.L 111891 1)) (.N 113939 1 (.N 113459 1 (.L 112915 1) .E) (.L 114483 1)))) (.N 119219 1 (.N 119099 1 (.N 119071 1 (.N 119067 1 (.L 119063 2) .E) (.N 119095 1 (.L 119091 1) .E)) (.N 119155 1 (.N 119123 1 (.L 119103 1) .E) (.L 119187 1))) (.N 119635 2 (.N 119571 5 (.N 119283 1 (.L 119251 1) .E) (.L 119603 2)) (.N 119731 1 (.N 119699 2 (.L 119667 1) .E) (.L 119763 2))))) (.N 127803 1 (.N 127379 2 (.N 122675 1 (.N 121107 1 (.N 120627 1 (.L 120083 1) .E) (.N 122131 1 (.L 121651 1) .E)) (.N 127315 2 (.N 127283 6 (.L 127251 2) .E) (.L 127347 1))) (.N 127767 1 (.N 127475 1 (.N 127443 2 (.L 127411 1) .E) (.L 127763 2)) (.N 127795 4 (.N 127775 1 (.L 127771 1) .E) (.L 127799 1)))) (.N 129299 1 (.N 127923 1 (.N 127859 1 (.N 127827 2 (.L 127807 1) .E) (.L 127891 1)) (.N 128275 1 (.N 127987 1 (.L 127955 1) .E) (.L 128819 1))) (.N 201011 4 (.N 130867 1 (.N 130323 1 (.L 129843 1) .E) (.L 200979 6)) (.N 201491 9 (.N 201043 1 (.L 201015 1) .E) (.L 201495 2)))))))

private def bt3Tree_p4 : RankBst :=
  (.N 226167 2 (.N 210259 1 (.N 209683 7 (.N 204051 1 (.N 202515 1 (.N 201591 2 (.N 201555 1 (.L 201527 2) .E) (.N 202067 1 (.L 202003 1) .E)) (.N 202615 1 (.N 202551 1 (.L 202547 1) .E) (.L 203027 1))) (.N 209211 3 (.N 209203 18 (.N 209175 4 (.L 209171 8) .E) (.L 209207 3)) (.N 209299 2 (.N 209235 4 (.L 209215 2) .E) (.L 209363 1)))) (.N 209759 1 (.N 209723 5 (.N 209695 2 (.N 209691 4 (.L 209687 5) .E) (.N 209719 3 (.L 209715 15) .E)) (.N 209751 1 (.N 209747 21 (.L 209727 2) .E) (.L 209755 1))) (.N 210199 2 (.N 209875 1 (.N 209811 1 (.L 209779 7) .E) (.L 210195 2)) (.N 210235 1 (.N 210231 1 (.L 210227 1) .E) (.L 210239 1))))) (.N 218387 1 (.N 217399 5 (.N 211731 2 (.N 210707 6 (.N 210387 1 (.L 210323 2) .E) (.N 210771 3 (.L 210739 1) .E)) (.N 217367 3 (.N 217363 3 (.L 212755 1) .E) (.L 217395 5))) (.N 217887 1 (.N 217879 1 (.N 217875 2 (.L 217427 1) .E) (.L 217883 1)) (.N 218003 1 (.N 217939 1 (.L 217907 2) .E) (.L 218067 1)))) (.N 225599 1 (.N 225555 7 (.N 219923 1 (.N 218899 1 (.L 218451 2) .E) (.L 220947 1)) (.N 225591 1 (.N 225587 1 (.L 225559 1) .E) (.L 225595 1))) (.N 225747 1 (.N 225655 1 (.N 225651 1 (.L 225619 3) .E) (.L 225683 1)) (.N 226099 3 (.N 226071 4 (.L 226067 4) .E) (.L 226131 1)))))) (.N 241983 1 (.N 233779 1 (.N 227219 1 (.N 227127 2 (.N 227091 6 (.N 226643 1 (.L 226579 4) .E) (.N 227123 1 (.L 227095 2) .E)) (.N 227191 15 (.N 227187 3 (.L 227155 7) .E) (.L 227195 2))) (.N 228215 2 (.N 227667 1 (.N 227603 3 (.L 227255 2) .E) (.L 228115 1)) (.N 233747 2 (.N 229139 1 (.L 228627 1) .E) (.L 233751 1)))) (.N 234771 1 (.N 234271 1 (.N 234259 2 (.N 233811 1 (.L 233783 1) .E) (.N 234267 1 (.L 234263 1) .E)) (.N 234387 1 (.N 234323 1 (.L 234291 3) .E) (.L 234451 1))) (.N 241939 7 (.N 236307 1 (.N 235283 1 (.L 234835 1) .E) (.L 237331 1)) (.N 241975 1 (.N 241971 4 (.L 241943 3) .E) (.L 241979 1))))) (.N 250771 1 (.N 244499 1 (.N 242515 1 (.N 242131 1 (.N 242067 1 (.L 242003 1) .E) (.N 242483 2 (.L 242451 2) .E)) (.N 243575 1 (.N 243475 1 (.L 242963 1) .E) (.L 243987 2))) (.N 250647 1 (.N 250135 1 (.N 250131 2 (.L 245523 1) .E) (.L 250643 2)) (.N 250675 2 (.N 250655 1 (.L 250651 1) .E) (.L 250707 1)))) (.N 258367 1 (.N 258323 2 (.N 252691 1 (.N 251667 1 (.L 250835 1) .E) (.L 253715 1)) (.N 258359 1 (.N 258355 3 (.L 258327 1) .E) (.L 258363 1))) (.N 258867 2 (.N 258515 1 (.N 258451 1 (.L 258387 1) .E) (.L 258835 2)) (.N 260883 1 (.N 259859 1 (.L 258899 1) .E) (.L 261907 1)))))))

private def bt3Tree : RankBst :=
  (.N 86335 2 (.N 69983 1 bt3Tree_p1 bt3Tree_p2) (.N 201523 4 bt3Tree_p3 bt3Tree_p4))

private def bt3UpReg1 : SBUpBst :=
  (.N 4435 ⟨1, [(1, 1), (2, 1), (1, 3)], 4, 4, 4, 4, 0, 3, [(2, 1), (1, 3), (1, 3)]⟩ (.N 435 ⟨1, [(3, 3), (1, 3)], 4, 3, 4, 5, 0, 3, [(1, 1), (2, 1), (2, 3)]⟩ (.N 277 ⟨1, [(1, 1), (2, 1)], 3, 3, 4, 4, 0, 3, [(2, 1), (1, 3), (1, 1)]⟩ (.N 49 ⟨3, [(1, 1)], 1, 2, 2, 1, 0, 1, [(1, 1)]⟩ (.N 21 ⟨1, [(2, 1)], 2, 2, 4, 3, 0, 3, [(1, 1), (1, 3), (1, 1)]⟩ (.N 17 ⟨1, [(1, 1)], 1, 2, 2, 2, 0, 3, [(2, 1)]⟩ (.N 3 ⟨3, [], 0, 1, 2, 1, 0, 1, [(1, 3)]⟩ (.L 1 ⟨1, [], 0, 1, 2, 1, 0, 3, [(1, 1)]⟩) .E) (.L 19 ⟨1, [(1, 3)], 1, 2, 2, 1, 0, 3, [(1, 3)]⟩)) (.N 25 ⟨1, [(3, 1)], 3, 2, 4, 4, 0, 3, [(1, 1), (2, 3), (1, 1)]⟩ (.L 23 ⟨1, [(2, 3)], 2, 2, 4, 3, 0, 3, [(1, 1), (1, 1), (1, 3)]⟩) (.L 27 ⟨1, [(3, 3)], 3, 2, 4, 4, 0, 3, [(1, 1), (2, 1), (1, 3)]⟩))) (.N 57 ⟨3, [(3, 1)], 3, 2, 4, 4, 0, 1, [(1, 3), (2, 3), (1, 1)]⟩ (.N 53 ⟨3, [(2, 1)], 2, 2, 4, 3, 0, 1, [(1, 3), (1, 3), (1, 1)]⟩ (.L 51 ⟨3, [(1, 3)], 1, 2, 2, 2, 0, 1, [(2, 3)]⟩) (.L 55 ⟨3, [(2, 3)], 2, 2, 4, 3, 0, 1, [(1, 3), (1, 1), (1, 3)]⟩)) (.N 273 ⟨1, [(1, 1), (1, 1)], 2, 3, 2, 3, 0, 3, [(3, 1)]⟩ (.L 59 ⟨3, [(3, 3)], 3, 2, 4, 4, 0, 1, [(1, 3), (2, 1), (1, 3)]⟩) (.L 275 ⟨1, [(1, 1), (1, 3)], 2, 3, 2, 2, 0, 3, [(2, 3)]⟩)))) (.N 315 ⟨1, [(1, 3), (3, 3)], 4, 3, 4, 5, 0, 3, [(1, 3), (3, 1), (1, 3)]⟩ (.N 307 ⟨1, [(1, 3), (1, 3)], 2, 3, 4, 3, 0, 3, [(1, 3), (1, 1), (1, 3)]⟩ (.N 283 ⟨1, [(1, 1), (3, 3)], 4, 3, 4, 5, 0, 3, [(2, 1), (2, 1), (1, 3)]⟩ (.N 281 ⟨1, [(1, 1), (3, 1)], 4, 3, 4, 5, 0, 3, [(2, 1), (2, 3), (1, 1)]⟩ (.L 279 ⟨1, [(1, 1), (2, 3)], 3, 3, 4, 4, 0, 3, [(2, 1), (1, 1), (1, 3)]⟩) .E) (.L 305 ⟨1, [(1, 3), (1, 1)], 2, 3, 4, 3, 0, 3, [(1, 3), (1, 3), (1, 1)]⟩)) (.N 311 ⟨1, [(1, 3), (2, 3)], 3, 3, 4, 4, 0, 3, [(1, 3), (2, 1), (1, 3)]⟩ (.L 309 ⟨1, [(1, 3), (2, 1)], 3, 3, 4, 4, 0, 3, [(1, 3), (2, 3), (1, 1)]⟩) (.L 313 ⟨1, [(1, 3), (3, 1)], 4, 3, 4, 5, 0, 3, [(1, 3), (3, 3), (1, 1)]⟩))) (.N 371 ⟨1, [(2, 3), (1, 3)], 3, 3, 4, 4, 0, 3, [(1, 1), (1, 1), (2, 3)]⟩ (.N 339 ⟨1, [(2, 1), (1, 3)], 3, 3, 4, 3, 0, 3, [(1, 1), (1, 3), (1, 3)]⟩ (.L 337 ⟨1, [(2, 1), (1, 1)], 3, 3, 4, 4, 0, 3, [(1, 1), (1, 3), (2, 1)]⟩) (.L 369 ⟨1, [(2, 3), (1, 1)], 3, 3, 4, 3, 0, 3, [(1, 1), (1, 1), (1, 1)]⟩)) (.N 403 ⟨1, [(3, 1), (1, 3)], 4, 3, 4, 4, 0, 3, [(1, 1), (2, 3), (1, 3)]⟩ (.L 401 ⟨1, [(3, 1), (1, 1)], 4, 3, 4, 5, 0, 3, [(1, 1), (2, 3), (2, 1)]⟩) (.L 433 ⟨1, [(3, 3), (1, 1)], 4, 3, 4, 4, 0, 3, [(1, 1), (2, 1), (1, 1)]⟩))))) (.N 913 ⟨3, [(3, 1), (1, 1)], 4, 3, 4, 5, 0, 1, [(1, 3), (2, 3), (2, 1)]⟩ (.N 821 ⟨3, [(1, 3), (2, 1)], 3, 3, 4, 4, 0, 1, [(2, 3), (1, 3), (1, 1)]⟩ (.N 793 ⟨3, [(1, 1), (3, 1)], 4, 3, 4, 5, 0, 1, [(1, 1), (3, 3), (1, 1)]⟩ (.N 789 ⟨3, [(1, 1), (2, 1)], 3, 3, 4, 4, 0, 1, [(1, 1), (2, 3), (1, 1)]⟩ (.N 787 ⟨3, [(1, 1), (1, 3)], 2, 3, 4, 3, 0, 1, [(1, 1), (1, 1), (1, 3)]⟩ (.L 785 ⟨3, [(1, 1), (1, 1)], 2, 3, 4, 3, 0, 1, [(1, 1), (1, 3), (1, 1)]⟩) .E) (.L 791 ⟨3, [(1, 1), (2, 3)], 3, 3, 4, 4, 0, 1, [(1, 1), (2, 1), (1, 3)]⟩)) (.N 817 ⟨3, [(1, 3), (1, 1)], 2, 3, 2, 2, 0, 1, [(2, 1)]⟩ (.L 795 ⟨3, [(1, 1), (3, 3)], 4, 3, 4, 5, 0, 1, [(1, 1), (3, 1), (1, 3)]⟩) (.L 819 ⟨3, [(1, 3), (1, 3)], 2, 3, 2, 3, 0, 1, [(3, 3)]⟩))) (.N 849 ⟨3, [(2, 1), (1, 1)], 3, 3, 4, 4, 0, 1, [(1, 3), (1, 3), (2, 1)]⟩ (.N 825 ⟨3, [(1, 3), (3, 1)], 4, 3, 4, 5, 0, 1, [(2, 3), (2, 3), (1, 1)]⟩ (.L 823 ⟨3, [(1, 3), (2, 3)], 3, 3, 4, 4, 0, 1, [(2, 3), (1, 1), (1, 3)]⟩) (.L 827 ⟨3, [(1, 3), (3, 3)], 4, 3, 4, 5, 0, 1, [(2, 3), (2, 1), (1, 3)]⟩)) (.N 881 ⟨3, [(2, 3), (1, 1)], 3, 3, 4, 3, 0, 1, [(1, 3), (1, 1), (1, 1)]⟩ (.L 851 ⟨3, [(2, 1), (1, 3)], 3, 3, 4, 3, 0, 1, [(1, 3), (1, 3), (1, 3)]⟩) (.L 883 ⟨3, [(2, 3), (1, 3)], 3, 3, 4, 4, 0, 1, [(1, 3), (1, 1), (2, 3)]⟩)))) (.N 4379 ⟨1, [(1, 1), (1, 1), (3, 3)], 5, 4, 4, 6, 0, 3, [(3, 1), (2, 1), (1, 3)]⟩ (.N 4371 ⟨1, [(1, 1), (1, 1), (1, 3)], 3, 4, 2, 3, 0, 3, [(3, 3)]⟩ (.N 947 ⟨3, [(3, 3), (1, 3)], 4, 3, 4, 5, 0, 1, [(1, 3), (2, 1), (2, 3)]⟩ (.N 945 ⟨3, [(3, 3), (1, 1)], 4, 3, 4, 4, 0, 1, [(1, 3), (2, 1), (1, 1)]⟩ (.L 915 ⟨3, [(3, 1), (1, 3)], 4, 3, 4, 4, 0, 1, [(1, 3), (2, 3), (1, 3)]⟩) .E) (.L 4369 ⟨1, [(1, 1), (1, 1), (1, 1)], 3, 4, 2, 4, 0, 3, [(4, 1)]⟩)) (.N 4375 ⟨1, [(1, 1), (1, 1), (2, 3)], 4, 4, 4, 5, 0, 3, [(3, 1), (1, 1), (1, 3)]⟩ (.L 4373 ⟨1, [(1, 1), (1, 1), (2, 1)], 4, 4, 4, 5, 0, 3, [(3, 1), (1, 3), (1, 1)]⟩) (.L 4377 ⟨1, [(1, 1), (1, 1), (3, 1)], 5, 4, 4, 6, 0, 3, [(3, 1), (2, 3), (1, 1)]⟩))) (.N 4407 ⟨1, [(1, 1), (1, 3), (2, 3)], 4, 4, 4, 5, 0, 3, [(2, 3), (2, 1), (1, 3)]⟩ (.N 4403 ⟨1, [(1, 1), (1, 3), (1, 3)], 3, 4, 4, 4, 0, 3, [(2, 3), (1, 1), (1, 3)]⟩ (.L 4401 ⟨1, [(1, 1), (1, 3), (1, 1)], 3, 4, 4, 4, 0, 3, [(2, 3), (1, 3), (1, 1)]⟩) (.L 4405 ⟨1, [(1, 1), (1, 3), (2, 1)], 4, 4, 4, 5, 0, 3, [(2, 3), (2, 3), (1, 1)]⟩)) (.N 4411 ⟨1, [(1, 1), (1, 3), (3, 3)], 5, 4, 4, 6, 0, 3, [(2, 3), (3, 1), (1, 3)]⟩ (.L 4409 ⟨1, [(1, 1), (1, 3), (3, 1)], 5, 4, 4, 6, 0, 3, [(2, 3), (3, 3), (1, 1)]⟩) (.L 4433 ⟨1, [(1, 1), (2, 1), (1, 1)], 4, 4, 4, 5, 0, 3, [(2, 1), (1, 3), (2, 1)]⟩)))))) (.N 12659 ⟨3, [(1, 1), (2, 3), (1, 3)], 4, 4, 4, 5, 0, 1, [(1, 1), (2, 1), (2, 3)]⟩ (.N 5041 ⟨1, [(1, 3), (3, 3), (1, 1)], 5, 4, 4, 5, 0, 3, [(1, 3), (3, 1), (1, 1)]⟩ (.N 4913 ⟨1, [(1, 3), (1, 3), (1, 1)], 3, 4, 4, 3, 0, 3, [(1, 3), (1, 1), (1, 1)]⟩ (.N 4529 ⟨1, [(1, 1), (3, 3), (1, 1)], 5, 4, 4, 5, 0, 3, [(2, 1), (2, 1), (1, 1)]⟩ (.N 4497 ⟨1, [(1, 1), (3, 1), (1, 1)], 5, 4, 4, 6, 0, 3, [(2, 1), (2, 3), (2, 1)]⟩ (.N 4467 ⟨1, [(1, 1), (2, 3), (1, 3)], 4, 4, 4, 5, 0, 3, [(2, 1), (1, 1), (2, 3)]⟩ (.L 4465 ⟨1, [(1, 1), (2, 3), (1, 1)], 4, 4, 4, 4, 0, 3, [(2, 1), (1, 1), (1, 1)]⟩) .E) (.L 4499 ⟨1, [(1, 1), (3, 1), (1, 3)], 5, 4, 4, 5, 0, 3, [(2, 1), (2, 3), (1, 3)]⟩)) (.N 4881 ⟨1, [(1, 3), (1, 1), (1, 1)], 3, 4, 4, 4, 0, 3, [(1, 3), (1, 3), (2, 1)]⟩ (.L 4531 ⟨1, [(1, 1), (3, 3), (1, 3)], 5, 4, 4, 6, 0, 3, [(2, 1), (2, 1), (2, 3)]⟩) (.L 4883 ⟨1, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 3, 0, 3, [(1, 3), (1, 3), (1, 3)]⟩))) (.N 4977 ⟨1, [(1, 3), (2, 3), (1, 1)], 4, 4, 4, 4, 0, 3, [(1, 3), (2, 1), (1, 1)]⟩ (.N 4945 ⟨1, [(1, 3), (2, 1), (1, 1)], 4, 4, 4, 5, 0, 3, [(1, 3), (2, 3), (2, 1)]⟩ (.L 4915 ⟨1, [(1, 3), (1, 3), (1, 3)], 3, 4, 4, 4, 0, 3, [(1, 3), (1, 1), (2, 3)]⟩) (.L 4947 ⟨1, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 4, 0, 3, [(1, 3), (2, 3), (1, 3)]⟩)) (.N 5009 ⟨1, [(1, 3), (3, 1), (1, 1)], 5, 4, 4, 6, 0, 3, [(1, 3), (3, 3), (2, 1)]⟩ (.L 4979 ⟨1, [(1, 3), (2, 3), (1, 3)], 4, 4, 4, 5, 0, 3, [(1, 3), (2, 1), (2, 3)]⟩) (.L 5011 ⟨1, [(1, 3), (3, 1), (1, 3)], 5, 4, 4, 5, 0, 3, [(1, 3), (3, 3), (1, 3)]⟩)))) (.N 6963 ⟨1, [(3, 3), (1, 3), (1, 3)], 5, 4, 4, 6, 0, 3, [(1, 1), (2, 1), (3, 3)]⟩ (.N 5939 ⟨1, [(2, 3), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 3, [(1, 1), (1, 1), (3, 3)]⟩ (.N 5395 ⟨1, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 4, 0, 3, [(1, 1), (1, 3), (2, 3)]⟩ (.N 5393 ⟨1, [(2, 1), (1, 1), (1, 1)], 4, 4, 4, 5, 0, 3, [(1, 1), (1, 3), (3, 1)]⟩ (.L 5043 ⟨1, [(1, 3), (3, 3), (1, 3)], 5, 4, 4, 6, 0, 3, [(1, 3), (3, 1), (2, 3)]⟩) .E) (.L 5937 ⟨1, [(2, 3), (1, 3), (1, 1)], 4, 4, 4, 4, 0, 3, [(1, 1), (1, 1), (2, 1)]⟩)) (.N 6419 ⟨1, [(3, 1), (1, 1), (1, 3)], 5, 4, 4, 5, 0, 3, [(1, 1), (2, 3), (2, 3)]⟩ (.L 6417 ⟨1, [(3, 1), (1, 1), (1, 1)], 5, 4, 4, 6, 0, 3, [(1, 1), (2, 3), (3, 1)]⟩) (.L 6961 ⟨1, [(3, 3), (1, 3), (1, 1)], 5, 4, 4, 5, 0, 3, [(1, 1), (2, 1), (2, 1)]⟩))) (.N 12595 ⟨3, [(1, 1), (1, 3), (1, 3)], 3, 4, 4, 4, 0, 1, [(1, 1), (1, 1), (2, 3)]⟩ (.N 12563 ⟨3, [(1, 1), (1, 1), (1, 3)], 3, 4, 4, 3, 0, 1, [(1, 1), (1, 3), (1, 3)]⟩ (.L 12561 ⟨3, [(1, 1), (1, 1), (1, 1)], 3, 4, 4, 4, 0, 1, [(1, 1), (1, 3), (2, 1)]⟩) (.L 12593 ⟨3, [(1, 1), (1, 3), (1, 1)], 3, 4, 4, 3, 0, 1, [(1, 1), (1, 1), (1, 1)]⟩)) (.N 12627 ⟨3, [(1, 1), (2, 1), (1, 3)], 4, 4, 4, 4, 0, 1, [(1, 1), (2, 3), (1, 3)]⟩ (.L 12625 ⟨3, [(1, 1), (2, 1), (1, 1)], 4, 4, 4, 5, 0, 1, [(1, 1), (2, 3), (2, 1)]⟩) (.L 12657 ⟨3, [(1, 1), (2, 3), (1, 1)], 4, 4, 4, 4, 0, 1, [(1, 1), (2, 1), (1, 1)]⟩))))) (.N 13137 ⟨3, [(1, 3), (2, 1), (1, 1)], 4, 4, 4, 5, 0, 1, [(2, 3), (1, 3), (2, 1)]⟩ (.N 13081 ⟨3, [(1, 3), (1, 1), (3, 1)], 5, 4, 4, 6, 0, 1, [(2, 1), (3, 3), (1, 1)]⟩ (.N 13073 ⟨3, [(1, 3), (1, 1), (1, 1)], 3, 4, 4, 4, 0, 1, [(2, 1), (1, 3), (1, 1)]⟩ (.N 12721 ⟨3, [(1, 1), (3, 3), (1, 1)], 5, 4, 4, 5, 0, 1, [(1, 1), (3, 1), (1, 1)]⟩ (.N 12691 ⟨3, [(1, 1), (3, 1), (1, 3)], 5, 4, 4, 5, 0, 1, [(1, 1), (3, 3), (1, 3)]⟩ (.L 12689 ⟨3, [(1, 1), (3, 1), (1, 1)], 5, 4, 4, 6, 0, 1, [(1, 1), (3, 3), (2, 1)]⟩) .E) (.L 12723 ⟨3, [(1, 1), (3, 3), (1, 3)], 5, 4, 4, 6, 0, 1, [(1, 1), (3, 1), (2, 3)]⟩)) (.N 13077 ⟨3, [(1, 3), (1, 1), (2, 1)], 4, 4, 4, 5, 0, 1, [(2, 1), (2, 3), (1, 1)]⟩ (.L 13075 ⟨3, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 1, [(2, 1), (1, 1), (1, 3)]⟩) (.L 13079 ⟨3, [(1, 3), (1, 1), (2, 3)], 4, 4, 4, 5, 0, 1, [(2, 1), (2, 1), (1, 3)]⟩))) (.N 13109 ⟨3, [(1, 3), (1, 3), (2, 1)], 4, 4, 4, 5, 0, 1, [(3, 3), (1, 3), (1, 1)]⟩ (.N 13105 ⟨3, [(1, 3), (1, 3), (1, 1)], 3, 4, 2, 3, 0, 1, [(3, 1)]⟩ (.L 13083 ⟨3, [(1, 3), (1, 1), (3, 3)], 5, 4, 4, 6, 0, 1, [(2, 1), (3, 1), (1, 3)]⟩) (.L 13107 ⟨3, [(1, 3), (1, 3), (1, 3)], 3, 4, 2, 4, 0, 1, [(4, 3)]⟩)) (.N 13113 ⟨3, [(1, 3), (1, 3), (3, 1)], 5, 4, 4, 6, 0, 1, [(3, 3), (2, 3), (1, 1)]⟩ (.L 13111 ⟨3, [(1, 3), (1, 3), (2, 3)], 4, 4, 4, 5, 0, 1, [(3, 3), (1, 1), (1, 3)]⟩) (.L 13115 ⟨3, [(1, 3), (1, 3), (3, 3)], 5, 4, 4, 6, 0, 1, [(3, 3), (2, 1), (1, 3)]⟩)))) (.N 13585 ⟨3, [(2, 1), (1, 1), (1, 1)], 4, 4, 4, 5, 0, 1, [(1, 3), (1, 3), (3, 1)]⟩ (.N 13201 ⟨3, [(1, 3), (3, 1), (1, 1)], 5, 4, 4, 6, 0, 1, [(2, 3), (2, 3), (2, 1)]⟩ (.N 13169 ⟨3, [(1, 3), (2, 3), (1, 1)], 4, 4, 4, 4, 0, 1, [(2, 3), (1, 1), (1, 1)]⟩ (.L 13139 ⟨3, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 4, 0, 1, [(2, 3), (1, 3), (1, 3)]⟩) (.L 13171 ⟨3, [(1, 3), (2, 3), (1, 3)], 4, 4, 4, 5, 0, 1, [(2, 3), (1, 1), (2, 3)]⟩)) (.N 13233 ⟨3, [(1, 3), (3, 3), (1, 1)], 5, 4, 4, 5, 0, 1, [(2, 3), (2, 1), (1, 1)]⟩ (.L 13203 ⟨3, [(1, 3), (3, 1), (1, 3)], 5, 4, 4, 5, 0, 1, [(2, 3), (2, 3), (1, 3)]⟩) (.L 13235 ⟨3, [(1, 3), (3, 3), (1, 3)], 5, 4, 4, 6, 0, 1, [(2, 3), (2, 1), (2, 3)]⟩))) (.N 14609 ⟨3, [(3, 1), (1, 1), (1, 1)], 5, 4, 4, 6, 0, 1, [(1, 3), (2, 3), (3, 1)]⟩ (.N 14129 ⟨3, [(2, 3), (1, 3), (1, 1)], 4, 4, 4, 4, 0, 1, [(1, 3), (1, 1), (2, 1)]⟩ (.L 13587 ⟨3, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 4, 0, 1, [(1, 3), (1, 3), (2, 3)]⟩) (.L 14131 ⟨3, [(2, 3), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 1, [(1, 3), (1, 1), (3, 3)]⟩)) (.N 15153 ⟨3, [(3, 3), (1, 3), (1, 1)], 5, 4, 4, 5, 0, 1, [(1, 3), (2, 1), (2, 1)]⟩ (.L 14611 ⟨3, [(3, 1), (1, 1), (1, 3)], 5, 4, 4, 5, 0, 1, [(1, 3), (2, 3), (2, 3)]⟩) (.L 15155 ⟨3, [(3, 3), (1, 3), (1, 3)], 5, 4, 4, 6, 0, 1, [(1, 3), (2, 1), (3, 3)]⟩)))))))

private def bt3UpTop1 : SBUpBst :=
  (.N 4435 ⟨1, [(1, 1), (2, 1), (1, 3)], 4, 4, 4, 4, 0, 3, [(2, 1), (1, 3), (1, 3)]⟩ (.N 435 ⟨1, [(3, 3), (1, 3)], 4, 3, 4, 5, 0, 3, [(1, 1), (2, 1), (2, 3)]⟩ (.N 279 ⟨1, [(1, 1), (2, 3)], 3, 3, 4, 4, 0, 3, [(2, 1), (1, 1), (1, 3)]⟩ (.N 51 ⟨3, [(1, 3)], 1, 2, 2, 2, 0, 1, [(2, 3)]⟩ (.N 23 ⟨1, [(2, 3)], 2, 2, 4, 3, 0, 3, [(1, 1), (1, 1), (1, 3)]⟩ (.N 19 ⟨1, [(1, 3)], 1, 2, 2, 1, 0, 3, [(1, 3)]⟩ (.L 3 ⟨3, [], 0, 1, 2, 1, 0, 1, [(1, 3)]⟩) .E) (.L 27 ⟨1, [(3, 3)], 3, 2, 4, 4, 0, 3, [(1, 1), (2, 1), (1, 3)]⟩)) (.N 59 ⟨3, [(3, 3)], 3, 2, 4, 4, 0, 1, [(1, 3), (2, 1), (1, 3)]⟩ (.L 55 ⟨3, [(2, 3)], 2, 2, 4, 3, 0, 1, [(1, 3), (1, 1), (1, 3)]⟩) (.L 275 ⟨1, [(1, 1), (1, 3)], 2, 3, 2, 2, 0, 3, [(2, 3)]⟩))) (.N 315 ⟨1, [(1, 3), (3, 3)], 4, 3, 4, 5, 0, 3, [(1, 3), (3, 1), (1, 3)]⟩ (.N 307 ⟨1, [(1, 3), (1, 3)], 2, 3, 4, 3, 0, 3, [(1, 3), (1, 1), (1, 3)]⟩ (.L 283 ⟨1, [(1, 1), (3, 3)], 4, 3, 4, 5, 0, 3, [(2, 1), (2, 1), (1, 3)]⟩) (.L 311 ⟨1, [(1, 3), (2, 3)], 3, 3, 4, 4, 0, 3, [(1, 3), (2, 1), (1, 3)]⟩)) (.N 371 ⟨1, [(2, 3), (1, 3)], 3, 3, 4, 4, 0, 3, [(1, 1), (1, 1), (2, 3)]⟩ (.L 339 ⟨1, [(2, 1), (1, 3)], 3, 3, 4, 3, 0, 3, [(1, 1), (1, 3), (1, 3)]⟩) (.L 403 ⟨1, [(3, 1), (1, 3)], 4, 3, 4, 4, 0, 3, [(1, 1), (2, 3), (1, 3)]⟩)))) (.N 915 ⟨3, [(3, 1), (1, 3)], 4, 3, 4, 4, 0, 1, [(1, 3), (2, 3), (1, 3)]⟩ (.N 823 ⟨3, [(1, 3), (2, 3)], 3, 3, 4, 4, 0, 1, [(2, 3), (1, 1), (1, 3)]⟩ (.N 795 ⟨3, [(1, 1), (3, 3)], 4, 3, 4, 5, 0, 1, [(1, 1), (3, 1), (1, 3)]⟩ (.N 791 ⟨3, [(1, 1), (2, 3)], 3, 3, 4, 4, 0, 1, [(1, 1), (2, 1), (1, 3)]⟩ (.L 787 ⟨3, [(1, 1), (1, 3)], 2, 3, 4, 3, 0, 1, [(1, 1), (1, 1), (1, 3)]⟩) .E) (.L 819 ⟨3, [(1, 3), (1, 3)], 2, 3, 2, 3, 0, 1, [(3, 3)]⟩)) (.N 851 ⟨3, [(2, 1), (1, 3)], 3, 3, 4, 3, 0, 1, [(1, 3), (1, 3), (1, 3)]⟩ (.L 827 ⟨3, [(1, 3), (3, 3)], 4, 3, 4, 5, 0, 1, [(2, 3), (2, 1), (1, 3)]⟩) (.L 883 ⟨3, [(2, 3), (1, 3)], 3, 3, 4, 4, 0, 1, [(1, 3), (1, 1), (2, 3)]⟩))) (.N 4379 ⟨1, [(1, 1), (1, 1), (3, 3)], 5, 4, 4, 6, 0, 3, [(3, 1), (2, 1), (1, 3)]⟩ (.N 4371 ⟨1, [(1, 1), (1, 1), (1, 3)], 3, 4, 2, 3, 0, 3, [(3, 3)]⟩ (.L 947 ⟨3, [(3, 3), (1, 3)], 4, 3, 4, 5, 0, 1, [(1, 3), (2, 1), (2, 3)]⟩) (.L 4375 ⟨1, [(1, 1), (1, 1), (2, 3)], 4, 4, 4, 5, 0, 3, [(3, 1), (1, 1), (1, 3)]⟩)) (.N 4407 ⟨1, [(1, 1), (1, 3), (2, 3)], 4, 4, 4, 5, 0, 3, [(2, 3), (2, 1), (1, 3)]⟩ (.L 4403 ⟨1, [(1, 1), (1, 3), (1, 3)], 3, 4, 4, 4, 0, 3, [(2, 3), (1, 1), (1, 3)]⟩) (.L 4411 ⟨1, [(1, 1), (1, 3), (3, 3)], 5, 4, 4, 6, 0, 3, [(2, 3), (3, 1), (1, 3)]⟩))))) (.N 12659 ⟨3, [(1, 1), (2, 3), (1, 3)], 4, 4, 4, 5, 0, 1, [(1, 1), (2, 1), (2, 3)]⟩ (.N 5043 ⟨1, [(1, 3), (3, 3), (1, 3)], 5, 4, 4, 6, 0, 3, [(1, 3), (3, 1), (2, 3)]⟩ (.N 4915 ⟨1, [(1, 3), (1, 3), (1, 3)], 3, 4, 4, 4, 0, 3, [(1, 3), (1, 1), (2, 3)]⟩ (.N 4531 ⟨1, [(1, 1), (3, 3), (1, 3)], 5, 4, 4, 6, 0, 3, [(2, 1), (2, 1), (2, 3)]⟩ (.N 4499 ⟨1, [(1, 1), (3, 1), (1, 3)], 5, 4, 4, 5, 0, 3, [(2, 1), (2, 3), (1, 3)]⟩ (.L 4467 ⟨1, [(1, 1), (2, 3), (1, 3)], 4, 4, 4, 5, 0, 3, [(2, 1), (1, 1), (2, 3)]⟩) .E) (.L 4883 ⟨1, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 3, 0, 3, [(1, 3), (1, 3), (1, 3)]⟩)) (.N 4979 ⟨1, [(1, 3), (2, 3), (1, 3)], 4, 4, 4, 5, 0, 3, [(1, 3), (2, 1), (2, 3)]⟩ (.L 4947 ⟨1, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 4, 0, 3, [(1, 3), (2, 3), (1, 3)]⟩) (.L 5011 ⟨1, [(1, 3), (3, 1), (1, 3)], 5, 4, 4, 5, 0, 3, [(1, 3), (3, 3), (1, 3)]⟩))) (.N 6963 ⟨1, [(3, 3), (1, 3), (1, 3)], 5, 4, 4, 6, 0, 3, [(1, 1), (2, 1), (3, 3)]⟩ (.N 5939 ⟨1, [(2, 3), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 3, [(1, 1), (1, 1), (3, 3)]⟩ (.L 5395 ⟨1, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 4, 0, 3, [(1, 1), (1, 3), (2, 3)]⟩) (.L 6419 ⟨1, [(3, 1), (1, 1), (1, 3)], 5, 4, 4, 5, 0, 3, [(1, 1), (2, 3), (2, 3)]⟩)) (.N 12595 ⟨3, [(1, 1), (1, 3), (1, 3)], 3, 4, 4, 4, 0, 1, [(1, 1), (1, 1), (2, 3)]⟩ (.L 12563 ⟨3, [(1, 1), (1, 1), (1, 3)], 3, 4, 4, 3, 0, 1, [(1, 1), (1, 3), (1, 3)]⟩) (.L 12627 ⟨3, [(1, 1), (2, 1), (1, 3)], 4, 4, 4, 4, 0, 1, [(1, 1), (2, 3), (1, 3)]⟩)))) (.N 13139 ⟨3, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 4, 0, 1, [(2, 3), (1, 3), (1, 3)]⟩ (.N 13083 ⟨3, [(1, 3), (1, 1), (3, 3)], 5, 4, 4, 6, 0, 1, [(2, 1), (3, 1), (1, 3)]⟩ (.N 13075 ⟨3, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 1, [(2, 1), (1, 1), (1, 3)]⟩ (.N 12723 ⟨3, [(1, 1), (3, 3), (1, 3)], 5, 4, 4, 6, 0, 1, [(1, 1), (3, 1), (2, 3)]⟩ (.L 12691 ⟨3, [(1, 1), (3, 1), (1, 3)], 5, 4, 4, 5, 0, 1, [(1, 1), (3, 3), (1, 3)]⟩) .E) (.L 13079 ⟨3, [(1, 3), (1, 1), (2, 3)], 4, 4, 4, 5, 0, 1, [(2, 1), (2, 1), (1, 3)]⟩)) (.N 13111 ⟨3, [(1, 3), (1, 3), (2, 3)], 4, 4, 4, 5, 0, 1, [(3, 3), (1, 1), (1, 3)]⟩ (.L 13107 ⟨3, [(1, 3), (1, 3), (1, 3)], 3, 4, 2, 4, 0, 1, [(4, 3)]⟩) (.L 13115 ⟨3, [(1, 3), (1, 3), (3, 3)], 5, 4, 4, 6, 0, 1, [(3, 3), (2, 1), (1, 3)]⟩))) (.N 13587 ⟨3, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 4, 0, 1, [(1, 3), (1, 3), (2, 3)]⟩ (.N 13203 ⟨3, [(1, 3), (3, 1), (1, 3)], 5, 4, 4, 5, 0, 1, [(2, 3), (2, 3), (1, 3)]⟩ (.L 13171 ⟨3, [(1, 3), (2, 3), (1, 3)], 4, 4, 4, 5, 0, 1, [(2, 3), (1, 1), (2, 3)]⟩) (.L 13235 ⟨3, [(1, 3), (3, 3), (1, 3)], 5, 4, 4, 6, 0, 1, [(2, 3), (2, 1), (2, 3)]⟩)) (.N 14611 ⟨3, [(3, 1), (1, 1), (1, 3)], 5, 4, 4, 5, 0, 1, [(1, 3), (2, 3), (2, 3)]⟩ (.L 14131 ⟨3, [(2, 3), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 1, [(1, 3), (1, 1), (3, 3)]⟩) (.L 15155 ⟨3, [(3, 3), (1, 3), (1, 3)], 5, 4, 4, 6, 0, 1, [(1, 3), (2, 1), (3, 3)]⟩))))))

private def bt3UpReg2 : SBUpBst :=
  (.N 4375 ⟨1, [(1, 1), (1, 1), (2, 3)], 4, 4, 4, 5, 0, 1, [(1, 3), (2, 3), (2, 3)]⟩ (.N 313 ⟨1, [(1, 3), (3, 1)], 4, 3, 4, 5, 0, 1, [(2, 3), (2, 1), (1, 1)]⟩ (.N 53 ⟨3, [(2, 1)], 2, 2, 4, 3, 0, 3, [(1, 3), (1, 1), (1, 1)]⟩ (.N 23 ⟨1, [(2, 3)], 2, 2, 4, 3, 0, 1, [(1, 1), (1, 3), (1, 3)]⟩ (.N 17 ⟨1, [(1, 1)], 1, 2, 4, 3, 0, 1, [(1, 3), (1, 3), (1, 1)]⟩ (.N 3 ⟨3, [], 0, 1, 2, 1, 0, 3, [(1, 3)]⟩ (.L 1 ⟨1, [], 0, 1, 2, 1, 0, 1, [(1, 1)]⟩) .E) (.N 21 ⟨1, [(2, 1)], 2, 2, 4, 3, 0, 1, [(1, 1), (1, 1), (1, 1)]⟩ (.L 19 ⟨1, [(1, 3)], 1, 2, 2, 2, 0, 1, [(2, 3)]⟩) .E)) (.N 49 ⟨3, [(1, 1)], 1, 2, 2, 2, 0, 3, [(2, 1)]⟩ (.N 27 ⟨1, [(3, 3)], 3, 2, 4, 4, 0, 1, [(1, 1), (2, 3), (1, 3)]⟩ (.L 25 ⟨1, [(3, 1)], 3, 2, 4, 4, 0, 1, [(1, 1), (2, 1), (1, 1)]⟩) .E) (.L 51 ⟨3, [(1, 3)], 1, 2, 4, 3, 0, 3, [(1, 1), (1, 1), (1, 3)]⟩))) (.N 279 ⟨1, [(1, 1), (2, 3)], 3, 3, 4, 4, 0, 1, [(1, 3), (1, 3), (2, 3)]⟩ (.N 59 ⟨3, [(3, 3)], 3, 2, 4, 4, 0, 3, [(1, 3), (2, 3), (1, 3)]⟩ (.N 57 ⟨3, [(3, 1)], 3, 2, 4, 4, 0, 3, [(1, 3), (2, 1), (1, 1)]⟩ (.L 55 ⟨3, [(2, 3)], 2, 2, 4, 3, 0, 3, [(1, 3), (1, 3), (1, 3)]⟩) .E) (.N 275 ⟨1, [(1, 1), (1, 3)], 2, 3, 4, 3, 0, 1, [(1, 3), (1, 1), (1, 3)]⟩ (.L 273 ⟨1, [(1, 1), (1, 1)], 2, 3, 4, 4, 0, 1, [(1, 3), (2, 3), (1, 1)]⟩) .E)) (.N 309 ⟨1, [(1, 3), (2, 1)], 3, 3, 4, 4, 0, 1, [(2, 3), (1, 1), (1, 1)]⟩ (.N 307 ⟨1, [(1, 3), (1, 3)], 2, 3, 4, 4, 0, 1, [(2, 1), (1, 1), (1, 3)]⟩ (.L 305 ⟨1, [(1, 3), (1, 1)], 2, 3, 2, 3, 0, 1, [(3, 1)]⟩) .E) (.L 311 ⟨1, [(1, 3), (2, 3)], 3, 3, 4, 4, 0, 1, [(2, 3), (1, 3), (1, 3)]⟩)))) (.N 795 ⟨3, [(1, 1), (3, 3)], 4, 3, 4, 5, 0, 3, [(2, 1), (2, 3), (1, 3)]⟩ (.N 785 ⟨3, [(1, 1), (1, 1)], 2, 3, 4, 4, 0, 3, [(2, 3), (1, 3), (1, 1)]⟩ (.N 369 ⟨1, [(2, 3), (1, 1)], 3, 3, 4, 4, 0, 1, [(1, 1), (1, 3), (2, 1)]⟩ (.N 339 ⟨1, [(2, 1), (1, 3)], 3, 3, 4, 4, 0, 1, [(1, 1), (1, 1), (2, 3)]⟩ (.L 315 ⟨1, [(1, 3), (3, 3)], 4, 3, 4, 5, 0, 1, [(2, 3), (2, 3), (1, 3)]⟩) .E) (.N 433 ⟨1, [(3, 3), (1, 1)], 4, 3, 4, 5, 0, 1, [(1, 1), (2, 3), (2, 1)]⟩ (.L 403 ⟨1, [(3, 1), (1, 3)], 4, 3, 4, 5, 0, 1, [(1, 1), (2, 1), (2, 3)]⟩) .E)) (.N 791 ⟨3, [(1, 1), (2, 3)], 3, 3, 4, 4, 0, 3, [(2, 1), (1, 3), (1, 3)]⟩ (.N 789 ⟨3, [(1, 1), (2, 1)], 3, 3, 4, 4, 0, 3, [(2, 1), (1, 1), (1, 1)]⟩ (.L 787 ⟨3, [(1, 1), (1, 3)], 2, 3, 2, 3, 0, 3, [(3, 3)]⟩) .E) (.L 793 ⟨3, [(1, 1), (3, 1)], 4, 3, 4, 5, 0, 3, [(2, 1), (2, 1), (1, 1)]⟩))) (.N 881 ⟨3, [(2, 3), (1, 1)], 3, 3, 4, 4, 0, 3, [(1, 3), (1, 3), (2, 1)]⟩ (.N 821 ⟨3, [(1, 3), (2, 1)], 3, 3, 4, 4, 0, 3, [(1, 1), (1, 1), (2, 1)]⟩ (.N 819 ⟨3, [(1, 3), (1, 3)], 2, 3, 4, 4, 0, 3, [(1, 1), (2, 1), (1, 3)]⟩ (.L 817 ⟨3, [(1, 3), (1, 1)], 2, 3, 4, 3, 0, 3, [(1, 1), (1, 3), (1, 1)]⟩) .E) (.L 851 ⟨3, [(2, 1), (1, 3)], 3, 3, 4, 4, 0, 3, [(1, 3), (1, 1), (2, 3)]⟩)) (.N 4369 ⟨1, [(1, 1), (1, 1), (1, 1)], 3, 4, 4, 5, 0, 1, [(1, 3), (3, 3), (1, 1)]⟩ (.N 945 ⟨3, [(3, 3), (1, 1)], 4, 3, 4, 5, 0, 3, [(1, 3), (2, 3), (2, 1)]⟩ (.L 915 ⟨3, [(3, 1), (1, 3)], 4, 3, 4, 5, 0, 3, [(1, 3), (2, 1), (2, 3)]⟩) .E) (.L 4371 ⟨1, [(1, 1), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 1, [(1, 3), (2, 1), (1, 3)]⟩))))) (.N 12563 ⟨3, [(1, 1), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 3, [(2, 3), (1, 1), (1, 3)]⟩ (.N 4917 ⟨1, [(1, 3), (1, 3), (2, 1)], 4, 4, 4, 5, 0, 1, [(2, 1), (1, 1), (2, 1)]⟩ (.N 4887 ⟨1, [(1, 3), (1, 1), (2, 3)], 4, 4, 4, 5, 0, 1, [(3, 1), (1, 3), (1, 3)]⟩ (.N 4881 ⟨1, [(1, 3), (1, 1), (1, 1)], 3, 4, 4, 5, 0, 1, [(3, 3), (1, 3), (1, 1)]⟩ (.N 4465 ⟨1, [(1, 1), (2, 3), (1, 1)], 4, 4, 4, 5, 0, 1, [(1, 3), (1, 3), (3, 1)]⟩ (.L 4401 ⟨1, [(1, 1), (1, 3), (1, 1)], 3, 4, 4, 4, 0, 1, [(1, 3), (1, 1), (2, 1)]⟩) .E) (.N 4885 ⟨1, [(1, 3), (1, 1), (2, 1)], 4, 4, 4, 5, 0, 1, [(3, 1), (1, 1), (1, 1)]⟩ (.L 4883 ⟨1, [(1, 3), (1, 1), (1, 3)], 3, 4, 2, 4, 0, 1, [(4, 3)]⟩) .E)) (.N 4913 ⟨1, [(1, 3), (1, 3), (1, 1)], 3, 4, 4, 4, 0, 1, [(2, 1), (1, 3), (1, 1)]⟩ (.N 4891 ⟨1, [(1, 3), (1, 1), (3, 3)], 5, 4, 4, 6, 0, 1, [(3, 1), (2, 3), (1, 3)]⟩ (.L 4889 ⟨1, [(1, 3), (1, 1), (3, 1)], 5, 4, 4, 6, 0, 1, [(3, 1), (2, 1), (1, 1)]⟩) .E) (.L 4915 ⟨1, [(1, 3), (1, 3), (1, 3)], 3, 4, 4, 5, 0, 1, [(2, 1), (2, 1), (1, 3)]⟩))) (.N 5425 ⟨1, [(2, 1), (1, 3), (1, 1)], 4, 4, 4, 5, 0, 1, [(1, 1), (1, 1), (3, 1)]⟩ (.N 5011 ⟨1, [(1, 3), (3, 1), (1, 3)], 5, 4, 4, 6, 0, 1, [(2, 3), (2, 1), (2, 3)]⟩ (.N 4977 ⟨1, [(1, 3), (2, 3), (1, 1)], 4, 4, 4, 5, 0, 1, [(2, 3), (1, 3), (2, 1)]⟩ (.L 4947 ⟨1, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 5, 0, 1, [(2, 3), (1, 1), (2, 3)]⟩) .E) (.L 5041 ⟨1, [(1, 3), (3, 3), (1, 1)], 5, 4, 4, 6, 0, 1, [(2, 3), (2, 3), (2, 1)]⟩)) (.N 6931 ⟨1, [(3, 3), (1, 1), (1, 3)], 5, 4, 4, 6, 0, 1, [(1, 1), (2, 3), (3, 3)]⟩ (.N 6449 ⟨1, [(3, 1), (1, 3), (1, 1)], 5, 4, 4, 6, 0, 1, [(1, 1), (2, 1), (3, 1)]⟩ (.L 5907 ⟨1, [(2, 3), (1, 1), (1, 3)], 4, 4, 4, 5, 0, 1, [(1, 1), (1, 3), (3, 3)]⟩) .E) (.L 12561 ⟨3, [(1, 1), (1, 1), (1, 1)], 3, 4, 4, 5, 0, 3, [(2, 3), (2, 3), (1, 1)]⟩)))) (.N 12721 ⟨3, [(1, 1), (3, 3), (1, 1)], 5, 4, 4, 6, 0, 3, [(2, 1), (2, 3), (2, 1)]⟩ (.N 12601 ⟨3, [(1, 1), (1, 3), (3, 1)], 5, 4, 4, 6, 0, 3, [(3, 3), (2, 1), (1, 1)]⟩ (.N 12595 ⟨3, [(1, 1), (1, 3), (1, 3)], 3, 4, 4, 5, 0, 3, [(3, 1), (1, 1), (1, 3)]⟩ (.N 12593 ⟨3, [(1, 1), (1, 3), (1, 1)], 3, 4, 2, 4, 0, 3, [(4, 1)]⟩ (.L 12567 ⟨3, [(1, 1), (1, 1), (2, 3)], 4, 4, 4, 5, 0, 3, [(2, 3), (1, 3), (2, 3)]⟩) .E) (.N 12599 ⟨3, [(1, 1), (1, 3), (2, 3)], 4, 4, 4, 5, 0, 3, [(3, 3), (1, 3), (1, 3)]⟩ (.L 12597 ⟨3, [(1, 1), (1, 3), (2, 1)], 4, 4, 4, 5, 0, 3, [(3, 3), (1, 1), (1, 1)]⟩) .E)) (.N 12657 ⟨3, [(1, 1), (2, 3), (1, 1)], 4, 4, 4, 5, 0, 3, [(2, 1), (1, 3), (2, 1)]⟩ (.N 12627 ⟨3, [(1, 1), (2, 1), (1, 3)], 4, 4, 4, 5, 0, 3, [(2, 1), (1, 1), (2, 3)]⟩ (.L 12603 ⟨3, [(1, 1), (1, 3), (3, 3)], 5, 4, 4, 6, 0, 3, [(3, 3), (2, 3), (1, 3)]⟩) .E) (.L 12691 ⟨3, [(1, 1), (3, 1), (1, 3)], 5, 4, 4, 6, 0, 3, [(2, 1), (2, 1), (2, 3)]⟩))) (.N 13139 ⟨3, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 5, 0, 3, [(1, 1), (1, 1), (3, 3)]⟩ (.N 13107 ⟨3, [(1, 3), (1, 3), (1, 3)], 3, 4, 4, 5, 0, 3, [(1, 1), (3, 1), (1, 3)]⟩ (.N 13105 ⟨3, [(1, 3), (1, 3), (1, 1)], 3, 4, 4, 4, 0, 3, [(1, 1), (2, 3), (1, 1)]⟩ (.L 13075 ⟨3, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 3, [(1, 1), (1, 3), (2, 3)]⟩) .E) (.L 13109 ⟨3, [(1, 3), (1, 3), (2, 1)], 4, 4, 4, 5, 0, 3, [(1, 1), (2, 1), (2, 1)]⟩)) (.N 14641 ⟨3, [(3, 1), (1, 3), (1, 1)], 5, 4, 4, 6, 0, 3, [(1, 3), (2, 1), (3, 1)]⟩ (.N 14099 ⟨3, [(2, 3), (1, 1), (1, 3)], 4, 4, 4, 5, 0, 3, [(1, 3), (1, 3), (3, 3)]⟩ (.L 13617 ⟨3, [(2, 1), (1, 3), (1, 1)], 4, 4, 4, 5, 0, 3, [(1, 3), (1, 1), (3, 1)]⟩) .E) (.L 15123 ⟨3, [(3, 3), (1, 1), (1, 3)], 5, 4, 4, 6, 0, 3, [(1, 3), (2, 3), (3, 3)]⟩))))))

private def bt3UpTop2 : SBUpBst :=
  (.N 4375 ⟨1, [(1, 1), (1, 1), (2, 3)], 4, 4, 4, 5, 0, 1, [(1, 3), (2, 3), (2, 3)]⟩ (.N 311 ⟨1, [(1, 3), (2, 3)], 3, 3, 4, 4, 0, 1, [(2, 3), (1, 3), (1, 3)]⟩ (.N 55 ⟨3, [(2, 3)], 2, 2, 4, 3, 0, 3, [(1, 3), (1, 3), (1, 3)]⟩ (.N 23 ⟨1, [(2, 3)], 2, 2, 4, 3, 0, 1, [(1, 1), (1, 3), (1, 3)]⟩ (.N 19 ⟨1, [(1, 3)], 1, 2, 2, 2, 0, 1, [(2, 3)]⟩ (.L 3 ⟨3, [], 0, 1, 2, 1, 0, 3, [(1, 3)]⟩) .E) (.N 51 ⟨3, [(1, 3)], 1, 2, 4, 3, 0, 3, [(1, 1), (1, 1), (1, 3)]⟩ (.L 27 ⟨1, [(3, 3)], 3, 2, 4, 4, 0, 1, [(1, 1), (2, 3), (1, 3)]⟩) .E)) (.N 279 ⟨1, [(1, 1), (2, 3)], 3, 3, 4, 4, 0, 1, [(1, 3), (1, 3), (2, 3)]⟩ (.N 275 ⟨1, [(1, 1), (1, 3)], 2, 3, 4, 3, 0, 1, [(1, 3), (1, 1), (1, 3)]⟩ (.L 59 ⟨3, [(3, 3)], 3, 2, 4, 4, 0, 3, [(1, 3), (2, 3), (1, 3)]⟩) .E) (.L 307 ⟨1, [(1, 3), (1, 3)], 2, 3, 4, 4, 0, 1, [(2, 1), (1, 1), (1, 3)]⟩))) (.N 795 ⟨3, [(1, 1), (3, 3)], 4, 3, 4, 5, 0, 3, [(2, 1), (2, 3), (1, 3)]⟩ (.N 403 ⟨1, [(3, 1), (1, 3)], 4, 3, 4, 5, 0, 1, [(1, 1), (2, 1), (2, 3)]⟩ (.N 339 ⟨1, [(2, 1), (1, 3)], 3, 3, 4, 4, 0, 1, [(1, 1), (1, 1), (2, 3)]⟩ (.L 315 ⟨1, [(1, 3), (3, 3)], 4, 3, 4, 5, 0, 1, [(2, 3), (2, 3), (1, 3)]⟩) .E) (.N 791 ⟨3, [(1, 1), (2, 3)], 3, 3, 4, 4, 0, 3, [(2, 1), (1, 3), (1, 3)]⟩ (.L 787 ⟨3, [(1, 1), (1, 3)], 2, 3, 2, 3, 0, 3, [(3, 3)]⟩) .E)) (.N 915 ⟨3, [(3, 1), (1, 3)], 4, 3, 4, 5, 0, 3, [(1, 3), (2, 1), (2, 3)]⟩ (.N 851 ⟨3, [(2, 1), (1, 3)], 3, 3, 4, 4, 0, 3, [(1, 3), (1, 1), (2, 3)]⟩ (.L 819 ⟨3, [(1, 3), (1, 3)], 2, 3, 4, 4, 0, 3, [(1, 1), (2, 1), (1, 3)]⟩) .E) (.L 4371 ⟨1, [(1, 1), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 1, [(1, 3), (2, 1), (1, 3)]⟩)))) (.N 12595 ⟨3, [(1, 1), (1, 3), (1, 3)], 3, 4, 4, 5, 0, 3, [(3, 1), (1, 1), (1, 3)]⟩ (.N 5011 ⟨1, [(1, 3), (3, 1), (1, 3)], 5, 4, 4, 6, 0, 1, [(2, 3), (2, 1), (2, 3)]⟩ (.N 4891 ⟨1, [(1, 3), (1, 1), (3, 3)], 5, 4, 4, 6, 0, 1, [(3, 1), (2, 3), (1, 3)]⟩ (.N 4887 ⟨1, [(1, 3), (1, 1), (2, 3)], 4, 4, 4, 5, 0, 1, [(3, 1), (1, 3), (1, 3)]⟩ (.L 4883 ⟨1, [(1, 3), (1, 1), (1, 3)], 3, 4, 2, 4, 0, 1, [(4, 3)]⟩) .E) (.N 4947 ⟨1, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 5, 0, 1, [(2, 3), (1, 1), (2, 3)]⟩ (.L 4915 ⟨1, [(1, 3), (1, 3), (1, 3)], 3, 4, 4, 5, 0, 1, [(2, 1), (2, 1), (1, 3)]⟩) .E)) (.N 12563 ⟨3, [(1, 1), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 3, [(2, 3), (1, 1), (1, 3)]⟩ (.N 6931 ⟨1, [(3, 3), (1, 1), (1, 3)], 5, 4, 4, 6, 0, 1, [(1, 1), (2, 3), (3, 3)]⟩ (.L 5907 ⟨1, [(2, 3), (1, 1), (1, 3)], 4, 4, 4, 5, 0, 1, [(1, 1), (1, 3), (3, 3)]⟩) .E) (.L 12567 ⟨3, [(1, 1), (1, 1), (2, 3)], 4, 4, 4, 5, 0, 3, [(2, 3), (1, 3), (2, 3)]⟩))) (.N 13075 ⟨3, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 3, [(1, 1), (1, 3), (2, 3)]⟩ (.N 12627 ⟨3, [(1, 1), (2, 1), (1, 3)], 4, 4, 4, 5, 0, 3, [(2, 1), (1, 1), (2, 3)]⟩ (.N 12603 ⟨3, [(1, 1), (1, 3), (3, 3)], 5, 4, 4, 6, 0, 3, [(3, 3), (2, 3), (1, 3)]⟩ (.L 12599 ⟨3, [(1, 1), (1, 3), (2, 3)], 4, 4, 4, 5, 0, 3, [(3, 3), (1, 3), (1, 3)]⟩) .E) (.L 12691 ⟨3, [(1, 1), (3, 1), (1, 3)], 5, 4, 4, 6, 0, 3, [(2, 1), (2, 1), (2, 3)]⟩)) (.N 14099 ⟨3, [(2, 3), (1, 1), (1, 3)], 4, 4, 4, 5, 0, 3, [(1, 3), (1, 3), (3, 3)]⟩ (.N 13139 ⟨3, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 5, 0, 3, [(1, 1), (1, 1), (3, 3)]⟩ (.L 13107 ⟨3, [(1, 3), (1, 3), (1, 3)], 3, 4, 4, 5, 0, 3, [(1, 1), (3, 1), (1, 3)]⟩) .E) (.L 15123 ⟨3, [(3, 3), (1, 1), (1, 3)], 5, 4, 4, 6, 0, 3, [(1, 3), (2, 3), (3, 3)]⟩)))))

private def bt3UpReg3 : SBUpBst :=
  (.N 5393 ⟨1, [(2, 1), (1, 1), (1, 1)], 4, 4, 4, 6, 0, 3, [(3, 3), (2, 1), (1, 1)]⟩ (.N 405 ⟨1, [(3, 1), (2, 1)], 5, 3, 4, 7, 0, 3, [(2, 1), (1, 3), (4, 1)]⟩ (.N 273 ⟨1, [(1, 1), (1, 1)], 2, 3, 4, 4, 0, 3, [(1, 3), (2, 1), (1, 1)]⟩ (.N 27 ⟨1, [(3, 3)], 3, 2, 4, 5, 0, 3, [(2, 1), (1, 1), (2, 3)]⟩ (.N 19 ⟨1, [(1, 3)], 1, 2, 4, 3, 0, 3, [(1, 1), (1, 1), (1, 3)]⟩ (.N 3 ⟨3, [], 0, 1, 2, 2, 0, 1, [(2, 3)]⟩ (.L 1 ⟨1, [], 0, 1, 2, 2, 0, 3, [(2, 1)]⟩) (.L 17 ⟨1, [(1, 1)], 1, 2, 4, 3, 0, 3, [(1, 3), (1, 1), (1, 1)]⟩)) (.N 23 ⟨1, [(2, 3)], 2, 2, 4, 4, 0, 3, [(2, 3), (1, 1), (1, 3)]⟩ (.L 21 ⟨1, [(2, 1)], 2, 2, 2, 4, 0, 3, [(4, 1)]⟩) (.L 25 ⟨1, [(3, 1)], 3, 2, 4, 5, 0, 3, [(2, 1), (1, 3), (2, 1)]⟩))) (.N 55 ⟨3, [(2, 3)], 2, 2, 2, 4, 0, 1, [(4, 3)]⟩ (.N 51 ⟨3, [(1, 3)], 1, 2, 4, 3, 0, 1, [(1, 1), (1, 3), (1, 3)]⟩ (.L 49 ⟨3, [(1, 1)], 1, 2, 4, 3, 0, 1, [(1, 3), (1, 3), (1, 1)]⟩) (.L 53 ⟨3, [(2, 1)], 2, 2, 4, 4, 0, 1, [(2, 1), (1, 3), (1, 1)]⟩)) (.N 59 ⟨3, [(3, 3)], 3, 2, 4, 5, 0, 1, [(2, 3), (1, 1), (2, 3)]⟩ (.L 57 ⟨3, [(3, 1)], 3, 2, 4, 5, 0, 1, [(2, 3), (1, 3), (2, 1)]⟩) .E))) (.N 341 ⟨1, [(2, 1), (2, 1)], 4, 3, 2, 6, 0, 3, [(4, 1)]⟩ (.N 307 ⟨1, [(1, 3), (1, 3)], 2, 3, 4, 4, 0, 3, [(1, 1), (1, 3), (2, 3)]⟩ (.N 277 ⟨1, [(1, 1), (2, 1)], 3, 3, 4, 5, 0, 3, [(1, 3), (1, 1), (3, 1)]⟩ (.L 275 ⟨1, [(1, 1), (1, 3)], 2, 3, 4, 3, 0, 3, [(1, 3), (1, 3), (1, 3)]⟩) (.L 305 ⟨1, [(1, 3), (1, 1)], 2, 3, 4, 4, 0, 3, [(1, 1), (2, 3), (1, 1)]⟩)) (.N 337 ⟨1, [(2, 1), (1, 1)], 3, 3, 4, 5, 0, 3, [(3, 3), (1, 1), (1, 1)]⟩ (.L 311 ⟨1, [(1, 3), (2, 3)], 3, 3, 4, 5, 0, 3, [(1, 1), (1, 1), (3, 3)]⟩) (.L 339 ⟨1, [(2, 1), (1, 3)], 3, 3, 4, 5, 0, 3, [(3, 1), (1, 1), (1, 3)]⟩))) (.N 369 ⟨1, [(2, 3), (1, 1)], 3, 3, 4, 5, 0, 3, [(2, 3), (2, 3), (1, 1)]⟩ (.N 345 ⟨1, [(2, 1), (3, 1)], 5, 3, 4, 7, 0, 3, [(4, 1), (1, 3), (2, 1)]⟩ (.L 343 ⟨1, [(2, 1), (2, 3)], 4, 3, 4, 6, 0, 3, [(4, 3), (1, 1), (1, 3)]⟩) (.L 347 ⟨1, [(2, 1), (3, 3)], 5, 3, 4, 7, 0, 3, [(4, 1), (1, 1), (2, 3)]⟩)) (.N 375 ⟨1, [(2, 3), (2, 3)], 4, 3, 4, 6, 0, 3, [(2, 3), (1, 1), (3, 3)]⟩ (.L 371 ⟨1, [(2, 3), (1, 3)], 3, 3, 4, 5, 0, 3, [(2, 3), (1, 3), (2, 3)]⟩) .E)))) (.N 889 ⟨3, [(2, 3), (3, 1)], 5, 3, 4, 7, 0, 1, [(4, 3), (1, 3), (2, 1)]⟩ (.N 849 ⟨3, [(2, 1), (1, 1)], 3, 3, 4, 5, 0, 1, [(2, 1), (1, 1), (2, 1)]⟩ (.N 789 ⟨3, [(1, 1), (2, 1)], 3, 3, 4, 5, 0, 1, [(1, 3), (1, 3), (3, 1)]⟩ (.N 785 ⟨3, [(1, 1), (1, 1)], 2, 3, 4, 4, 0, 1, [(1, 3), (1, 1), (2, 1)]⟩ (.L 439 ⟨1, [(3, 3), (2, 3)], 5, 3, 4, 7, 0, 3, [(2, 1), (1, 1), (4, 3)]⟩) (.L 787 ⟨3, [(1, 1), (1, 3)], 2, 3, 4, 4, 0, 1, [(1, 3), (2, 1), (1, 3)]⟩)) (.N 819 ⟨3, [(1, 3), (1, 3)], 2, 3, 4, 4, 0, 1, [(1, 1), (2, 3), (1, 3)]⟩ (.L 817 ⟨3, [(1, 3), (1, 1)], 2, 3, 4, 3, 0, 1, [(1, 1), (1, 1), (1, 1)]⟩) (.L 823 ⟨3, [(1, 3), (2, 3)], 3, 3, 4, 5, 0, 1, [(1, 1), (1, 3), (3, 3)]⟩))) (.N 883 ⟨3, [(2, 3), (1, 3)], 3, 3, 4, 5, 0, 1, [(3, 1), (1, 3), (1, 3)]⟩ (.N 853 ⟨3, [(2, 1), (2, 1)], 4, 3, 4, 6, 0, 1, [(2, 1), (1, 3), (3, 1)]⟩ (.L 851 ⟨3, [(2, 1), (1, 3)], 3, 3, 4, 5, 0, 1, [(2, 1), (2, 1), (1, 3)]⟩) (.L 881 ⟨3, [(2, 3), (1, 1)], 3, 3, 4, 5, 0, 1, [(3, 3), (1, 3), (1, 1)]⟩)) (.N 887 ⟨3, [(2, 3), (2, 3)], 4, 3, 2, 6, 0, 1, [(4, 3)]⟩ (.L 885 ⟨3, [(2, 3), (2, 1)], 4, 3, 4, 6, 0, 1, [(4, 1), (1, 3), (1, 1)]⟩) .E))) (.N 4403 ⟨1, [(1, 1), (1, 3), (1, 3)], 3, 4, 4, 5, 0, 3, [(1, 3), (1, 3), (3, 3)]⟩ (.N 4369 ⟨1, [(1, 1), (1, 1), (1, 1)], 3, 4, 4, 5, 0, 3, [(1, 3), (3, 1), (1, 1)]⟩ (.N 917 ⟨3, [(3, 1), (2, 1)], 5, 3, 4, 7, 0, 1, [(2, 3), (1, 3), (4, 1)]⟩ (.L 891 ⟨3, [(2, 3), (3, 3)], 5, 3, 4, 7, 0, 1, [(4, 3), (1, 1), (2, 3)]⟩) (.L 951 ⟨3, [(3, 3), (2, 3)], 5, 3, 4, 7, 0, 1, [(2, 3), (1, 1), (4, 3)]⟩)) (.N 4373 ⟨1, [(1, 1), (1, 1), (2, 1)], 4, 4, 4, 6, 0, 3, [(1, 3), (2, 1), (3, 1)]⟩ (.L 4371 ⟨1, [(1, 1), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 3, [(1, 3), (2, 3), (1, 3)]⟩) .E)) (.N 4885 ⟨1, [(1, 3), (1, 1), (2, 1)], 4, 4, 4, 6, 0, 3, [(1, 1), (2, 3), (3, 1)]⟩ (.N 4881 ⟨1, [(1, 3), (1, 1), (1, 1)], 3, 4, 4, 5, 0, 3, [(1, 1), (2, 1), (2, 1)]⟩ (.L 4437 ⟨1, [(1, 1), (2, 1), (2, 1)], 5, 4, 4, 7, 0, 3, [(1, 3), (1, 1), (4, 1)]⟩) (.L 4883 ⟨1, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 5, 0, 3, [(1, 1), (3, 1), (1, 3)]⟩)) (.N 4983 ⟨1, [(1, 3), (2, 3), (2, 3)], 5, 4, 4, 7, 0, 3, [(1, 1), (1, 1), (4, 3)]⟩ (.L 4919 ⟨1, [(1, 3), (1, 3), (2, 3)], 4, 4, 4, 6, 0, 3, [(1, 1), (1, 3), (4, 3)]⟩) .E))))) (.N 13073 ⟨3, [(1, 3), (1, 1), (1, 1)], 3, 4, 4, 5, 0, 1, [(1, 1), (1, 1), (3, 1)]⟩ (.N 5525 ⟨1, [(2, 1), (3, 1), (2, 1)], 7, 4, 4, 9, 0, 3, [(4, 1), (1, 3), (4, 1)]⟩ (.N 5461 ⟨1, [(2, 1), (2, 1), (2, 1)], 6, 4, 2, 8, 0, 3, [(4, 1)]⟩ (.N 5427 ⟨1, [(2, 1), (1, 3), (1, 3)], 4, 4, 4, 6, 0, 3, [(3, 1), (1, 3), (2, 3)]⟩ (.N 5397 ⟨1, [(2, 1), (1, 1), (2, 1)], 5, 4, 4, 7, 0, 3, [(3, 3), (1, 1), (3, 1)]⟩ (.L 5395 ⟨1, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 5, 0, 3, [(3, 3), (1, 3), (1, 3)]⟩) (.L 5425 ⟨1, [(2, 1), (1, 3), (1, 1)], 4, 4, 4, 6, 0, 3, [(3, 1), (2, 3), (1, 1)]⟩)) (.N 5457 ⟨1, [(2, 1), (2, 1), (1, 1)], 5, 4, 4, 7, 0, 3, [(4, 3), (1, 1), (1, 1)]⟩ (.L 5431 ⟨1, [(2, 1), (1, 3), (2, 3)], 5, 4, 4, 7, 0, 3, [(3, 1), (1, 1), (3, 3)]⟩) (.L 5459 ⟨1, [(2, 1), (2, 1), (1, 3)], 5, 4, 4, 7, 0, 3, [(4, 1), (1, 1), (1, 3)]⟩))) (.N 5489 ⟨1, [(2, 1), (2, 3), (1, 1)], 5, 4, 4, 7, 0, 3, [(4, 3), (2, 3), (1, 1)]⟩ (.N 5465 ⟨1, [(2, 1), (2, 1), (3, 1)], 7, 4, 4, 9, 0, 3, [(4, 1), (1, 3), (2, 1)]⟩ (.L 5463 ⟨1, [(2, 1), (2, 1), (2, 3)], 6, 4, 4, 8, 0, 3, [(4, 3), (1, 1), (1, 3)]⟩) (.L 5467 ⟨1, [(2, 1), (2, 1), (3, 3)], 7, 4, 4, 9, 0, 3, [(4, 1), (1, 1), (2, 3)]⟩)) (.N 5495 ⟨1, [(2, 1), (2, 3), (2, 3)], 6, 4, 4, 8, 0, 3, [(4, 3), (1, 1), (3, 3)]⟩ (.L 5491 ⟨1, [(2, 1), (2, 3), (1, 3)], 5, 4, 4, 7, 0, 3, [(4, 3), (1, 3), (2, 3)]⟩) .E))) (.N 6485 ⟨1, [(3, 1), (2, 1), (2, 1)], 7, 4, 4, 9, 0, 3, [(2, 1), (1, 3), (4, 1)]⟩ (.N 5909 ⟨1, [(2, 3), (1, 1), (2, 1)], 5, 4, 4, 7, 0, 3, [(2, 3), (2, 3), (3, 1)]⟩ (.N 5905 ⟨1, [(2, 3), (1, 1), (1, 1)], 4, 4, 4, 6, 0, 3, [(2, 3), (2, 1), (2, 1)]⟩ (.L 5559 ⟨1, [(2, 1), (3, 3), (2, 3)], 7, 4, 4, 9, 0, 3, [(4, 1), (1, 1), (4, 3)]⟩) (.L 5907 ⟨1, [(2, 3), (1, 1), (1, 3)], 4, 4, 4, 6, 0, 3, [(2, 3), (3, 1), (1, 3)]⟩)) (.N 6007 ⟨1, [(2, 3), (2, 3), (2, 3)], 6, 4, 4, 8, 0, 3, [(2, 3), (1, 1), (4, 3)]⟩ (.L 5943 ⟨1, [(2, 3), (1, 3), (2, 3)], 5, 4, 4, 7, 0, 3, [(2, 3), (1, 3), (4, 3)]⟩) .E)) (.N 12595 ⟨3, [(1, 1), (1, 3), (1, 3)], 3, 4, 4, 5, 0, 1, [(1, 3), (2, 3), (2, 3)]⟩ (.N 12565 ⟨3, [(1, 1), (1, 1), (2, 1)], 4, 4, 4, 6, 0, 1, [(1, 3), (1, 1), (4, 1)]⟩ (.L 7031 ⟨1, [(3, 3), (2, 3), (2, 3)], 7, 4, 4, 9, 0, 3, [(2, 1), (1, 1), (4, 3)]⟩) (.L 12593 ⟨3, [(1, 1), (1, 3), (1, 1)], 3, 4, 4, 5, 0, 1, [(1, 3), (3, 3), (1, 1)]⟩)) (.N 12629 ⟨3, [(1, 1), (2, 1), (2, 1)], 5, 4, 4, 7, 0, 1, [(1, 3), (1, 3), (4, 1)]⟩ (.L 12599 ⟨3, [(1, 1), (1, 3), (2, 3)], 4, 4, 4, 6, 0, 1, [(1, 3), (2, 1), (3, 3)]⟩) .E)))) (.N 14135 ⟨3, [(2, 3), (1, 3), (2, 3)], 5, 4, 4, 7, 0, 1, [(3, 1), (1, 3), (3, 3)]⟩ (.N 13623 ⟨3, [(2, 1), (1, 3), (2, 3)], 5, 4, 4, 7, 0, 1, [(2, 1), (2, 1), (3, 3)]⟩ (.N 13175 ⟨3, [(1, 3), (2, 3), (2, 3)], 5, 4, 4, 7, 0, 1, [(1, 1), (1, 3), (4, 3)]⟩ (.N 13107 ⟨3, [(1, 3), (1, 3), (1, 3)], 3, 4, 4, 5, 0, 1, [(1, 1), (3, 3), (1, 3)]⟩ (.L 13105 ⟨3, [(1, 3), (1, 3), (1, 1)], 3, 4, 4, 4, 0, 1, [(1, 1), (2, 1), (1, 1)]⟩) (.L 13111 ⟨3, [(1, 3), (1, 3), (2, 3)], 4, 4, 4, 6, 0, 1, [(1, 1), (2, 3), (3, 3)]⟩)) (.N 13617 ⟨3, [(2, 1), (1, 3), (1, 1)], 4, 4, 4, 6, 0, 1, [(2, 1), (3, 3), (1, 1)]⟩ (.L 13589 ⟨3, [(2, 1), (1, 1), (2, 1)], 5, 4, 4, 7, 0, 1, [(2, 1), (1, 1), (4, 1)]⟩) (.L 13619 ⟨3, [(2, 1), (1, 3), (1, 3)], 4, 4, 4, 6, 0, 1, [(2, 1), (2, 3), (2, 3)]⟩))) (.N 14101 ⟨3, [(2, 3), (1, 1), (2, 1)], 5, 4, 4, 7, 0, 1, [(3, 3), (1, 3), (3, 1)]⟩ (.N 14097 ⟨3, [(2, 3), (1, 1), (1, 1)], 4, 4, 4, 6, 0, 1, [(3, 3), (1, 1), (2, 1)]⟩ (.L 13653 ⟨3, [(2, 1), (2, 1), (2, 1)], 6, 4, 4, 8, 0, 1, [(2, 1), (1, 3), (4, 1)]⟩) (.L 14099 ⟨3, [(2, 3), (1, 1), (1, 3)], 4, 4, 4, 6, 0, 1, [(3, 3), (2, 1), (1, 3)]⟩)) (.N 14131 ⟨3, [(2, 3), (1, 3), (1, 3)], 4, 4, 4, 6, 0, 1, [(3, 1), (2, 3), (1, 3)]⟩ (.L 14129 ⟨3, [(2, 3), (1, 3), (1, 1)], 4, 4, 4, 5, 0, 1, [(3, 1), (1, 1), (1, 1)]⟩) .E))) (.N 14199 ⟨3, [(2, 3), (2, 3), (2, 3)], 6, 4, 2, 8, 0, 1, [(4, 3)]⟩ (.N 14193 ⟨3, [(2, 3), (2, 3), (1, 1)], 5, 4, 4, 7, 0, 1, [(4, 3), (1, 3), (1, 1)]⟩ (.N 14163 ⟨3, [(2, 3), (2, 1), (1, 3)], 5, 4, 4, 7, 0, 1, [(4, 1), (2, 1), (1, 3)]⟩ (.L 14161 ⟨3, [(2, 3), (2, 1), (1, 1)], 5, 4, 4, 7, 0, 1, [(4, 1), (1, 1), (2, 1)]⟩) (.L 14165 ⟨3, [(2, 3), (2, 1), (2, 1)], 6, 4, 4, 8, 0, 1, [(4, 1), (1, 3), (3, 1)]⟩)) (.N 14197 ⟨3, [(2, 3), (2, 3), (2, 1)], 6, 4, 4, 8, 0, 1, [(4, 1), (1, 3), (1, 1)]⟩ (.L 14195 ⟨3, [(2, 3), (2, 3), (1, 3)], 5, 4, 4, 7, 0, 1, [(4, 1), (1, 3), (1, 3)]⟩) .E)) (.N 14263 ⟨3, [(2, 3), (3, 3), (2, 3)], 7, 4, 4, 9, 0, 1, [(4, 3), (1, 1), (4, 3)]⟩ (.N 14203 ⟨3, [(2, 3), (2, 3), (3, 3)], 7, 4, 4, 9, 0, 1, [(4, 3), (1, 1), (2, 3)]⟩ (.L 14201 ⟨3, [(2, 3), (2, 3), (3, 1)], 7, 4, 4, 9, 0, 1, [(4, 3), (1, 3), (2, 1)]⟩) (.L 14229 ⟨3, [(2, 3), (3, 1), (2, 1)], 7, 4, 4, 9, 0, 1, [(4, 3), (1, 3), (4, 1)]⟩)) (.N 15223 ⟨3, [(3, 3), (2, 3), (2, 3)], 7, 4, 4, 9, 0, 1, [(2, 3), (1, 1), (4, 3)]⟩ (.L 14677 ⟨3, [(3, 1), (2, 1), (2, 1)], 7, 4, 4, 9, 0, 1, [(2, 3), (1, 3), (4, 1)]⟩) .E))))))

private def bt3UpTop3 : SBUpBst :=
  (.N 5395 ⟨1, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 5, 0, 3, [(3, 3), (1, 3), (1, 3)]⟩ (.N 375 ⟨1, [(2, 3), (2, 3)], 4, 3, 4, 6, 0, 3, [(2, 3), (1, 1), (3, 3)]⟩ (.N 275 ⟨1, [(1, 1), (1, 3)], 2, 3, 4, 3, 0, 3, [(1, 3), (1, 3), (1, 3)]⟩ (.N 27 ⟨1, [(3, 3)], 3, 2, 4, 5, 0, 3, [(2, 1), (1, 1), (2, 3)]⟩ (.N 19 ⟨1, [(1, 3)], 1, 2, 4, 3, 0, 3, [(1, 1), (1, 1), (1, 3)]⟩ (.L 3 ⟨3, [], 0, 1, 2, 2, 0, 1, [(2, 3)]⟩) (.L 23 ⟨1, [(2, 3)], 2, 2, 4, 4, 0, 3, [(2, 3), (1, 1), (1, 3)]⟩)) (.N 55 ⟨3, [(2, 3)], 2, 2, 2, 4, 0, 1, [(4, 3)]⟩ (.L 51 ⟨3, [(1, 3)], 1, 2, 4, 3, 0, 1, [(1, 1), (1, 3), (1, 3)]⟩) (.L 59 ⟨3, [(3, 3)], 3, 2, 4, 5, 0, 1, [(2, 3), (1, 1), (2, 3)]⟩))) (.N 343 ⟨1, [(2, 1), (2, 3)], 4, 3, 4, 6, 0, 3, [(4, 3), (1, 1), (1, 3)]⟩ (.N 311 ⟨1, [(1, 3), (2, 3)], 3, 3, 4, 5, 0, 3, [(1, 1), (1, 1), (3, 3)]⟩ (.L 307 ⟨1, [(1, 3), (1, 3)], 2, 3, 4, 4, 0, 3, [(1, 1), (1, 3), (2, 3)]⟩) (.L 339 ⟨1, [(2, 1), (1, 3)], 3, 3, 4, 5, 0, 3, [(3, 1), (1, 1), (1, 3)]⟩)) (.N 371 ⟨1, [(2, 3), (1, 3)], 3, 3, 4, 5, 0, 3, [(2, 3), (1, 3), (2, 3)]⟩ (.L 347 ⟨1, [(2, 1), (3, 3)], 5, 3, 4, 7, 0, 3, [(4, 1), (1, 1), (2, 3)]⟩) .E))) (.N 891 ⟨3, [(2, 3), (3, 3)], 5, 3, 4, 7, 0, 1, [(4, 3), (1, 1), (2, 3)]⟩ (.N 823 ⟨3, [(1, 3), (2, 3)], 3, 3, 4, 5, 0, 1, [(1, 1), (1, 3), (3, 3)]⟩ (.N 787 ⟨3, [(1, 1), (1, 3)], 2, 3, 4, 4, 0, 1, [(1, 3), (2, 1), (1, 3)]⟩ (.L 439 ⟨1, [(3, 3), (2, 3)], 5, 3, 4, 7, 0, 3, [(2, 1), (1, 1), (4, 3)]⟩) (.L 819 ⟨3, [(1, 3), (1, 3)], 2, 3, 4, 4, 0, 1, [(1, 1), (2, 3), (1, 3)]⟩)) (.N 883 ⟨3, [(2, 3), (1, 3)], 3, 3, 4, 5, 0, 1, [(3, 1), (1, 3), (1, 3)]⟩ (.L 851 ⟨3, [(2, 1), (1, 3)], 3, 3, 4, 5, 0, 1, [(2, 1), (2, 1), (1, 3)]⟩) (.L 887 ⟨3, [(2, 3), (2, 3)], 4, 3, 2, 6, 0, 1, [(4, 3)]⟩))) (.N 4883 ⟨1, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 5, 0, 3, [(1, 1), (3, 1), (1, 3)]⟩ (.N 4371 ⟨1, [(1, 1), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 3, [(1, 3), (2, 3), (1, 3)]⟩ (.L 951 ⟨3, [(3, 3), (2, 3)], 5, 3, 4, 7, 0, 1, [(2, 3), (1, 1), (4, 3)]⟩) (.L 4403 ⟨1, [(1, 1), (1, 3), (1, 3)], 3, 4, 4, 5, 0, 3, [(1, 3), (1, 3), (3, 3)]⟩)) (.N 4983 ⟨1, [(1, 3), (2, 3), (2, 3)], 5, 4, 4, 7, 0, 3, [(1, 1), (1, 1), (4, 3)]⟩ (.L 4919 ⟨1, [(1, 3), (1, 3), (2, 3)], 4, 4, 4, 6, 0, 3, [(1, 1), (1, 3), (4, 3)]⟩) .E)))) (.N 13107 ⟨3, [(1, 3), (1, 3), (1, 3)], 3, 4, 4, 5, 0, 1, [(1, 1), (3, 3), (1, 3)]⟩ (.N 5559 ⟨1, [(2, 1), (3, 3), (2, 3)], 7, 4, 4, 9, 0, 3, [(4, 1), (1, 1), (4, 3)]⟩ (.N 5463 ⟨1, [(2, 1), (2, 1), (2, 3)], 6, 4, 4, 8, 0, 3, [(4, 3), (1, 1), (1, 3)]⟩ (.N 5431 ⟨1, [(2, 1), (1, 3), (2, 3)], 5, 4, 4, 7, 0, 3, [(3, 1), (1, 1), (3, 3)]⟩ (.L 5427 ⟨1, [(2, 1), (1, 3), (1, 3)], 4, 4, 4, 6, 0, 3, [(3, 1), (1, 3), (2, 3)]⟩) (.L 5459 ⟨1, [(2, 1), (2, 1), (1, 3)], 5, 4, 4, 7, 0, 3, [(4, 1), (1, 1), (1, 3)]⟩)) (.N 5491 ⟨1, [(2, 1), (2, 3), (1, 3)], 5, 4, 4, 7, 0, 3, [(4, 3), (1, 3), (2, 3)]⟩ (.L 5467 ⟨1, [(2, 1), (2, 1), (3, 3)], 7, 4, 4, 9, 0, 3, [(4, 1), (1, 1), (2, 3)]⟩) (.L 5495 ⟨1, [(2, 1), (2, 3), (2, 3)], 6, 4, 4, 8, 0, 3, [(4, 3), (1, 1), (3, 3)]⟩))) (.N 7031 ⟨1, [(3, 3), (2, 3), (2, 3)], 7, 4, 4, 9, 0, 3, [(2, 1), (1, 1), (4, 3)]⟩ (.N 5943 ⟨1, [(2, 3), (1, 3), (2, 3)], 5, 4, 4, 7, 0, 3, [(2, 3), (1, 3), (4, 3)]⟩ (.L 5907 ⟨1, [(2, 3), (1, 1), (1, 3)], 4, 4, 4, 6, 0, 3, [(2, 3), (3, 1), (1, 3)]⟩) (.L 6007 ⟨1, [(2, 3), (2, 3), (2, 3)], 6, 4, 4, 8, 0, 3, [(2, 3), (1, 1), (4, 3)]⟩)) (.N 12599 ⟨3, [(1, 1), (1, 3), (2, 3)], 4, 4, 4, 6, 0, 1, [(1, 3), (2, 1), (3, 3)]⟩ (.L 12595 ⟨3, [(1, 1), (1, 3), (1, 3)], 3, 4, 4, 5, 0, 1, [(1, 3), (2, 3), (2, 3)]⟩) .E))) (.N 14135 ⟨3, [(2, 3), (1, 3), (2, 3)], 5, 4, 4, 7, 0, 1, [(3, 1), (1, 3), (3, 3)]⟩ (.N 13623 ⟨3, [(2, 1), (1, 3), (2, 3)], 5, 4, 4, 7, 0, 1, [(2, 1), (2, 1), (3, 3)]⟩ (.N 13175 ⟨3, [(1, 3), (2, 3), (2, 3)], 5, 4, 4, 7, 0, 1, [(1, 1), (1, 3), (4, 3)]⟩ (.L 13111 ⟨3, [(1, 3), (1, 3), (2, 3)], 4, 4, 4, 6, 0, 1, [(1, 1), (2, 3), (3, 3)]⟩) (.L 13619 ⟨3, [(2, 1), (1, 3), (1, 3)], 4, 4, 4, 6, 0, 1, [(2, 1), (2, 3), (2, 3)]⟩)) (.N 14131 ⟨3, [(2, 3), (1, 3), (1, 3)], 4, 4, 4, 6, 0, 1, [(3, 1), (2, 3), (1, 3)]⟩ (.L 14099 ⟨3, [(2, 3), (1, 1), (1, 3)], 4, 4, 4, 6, 0, 1, [(3, 3), (2, 1), (1, 3)]⟩) .E)) (.N 14203 ⟨3, [(2, 3), (2, 3), (3, 3)], 7, 4, 4, 9, 0, 1, [(4, 3), (1, 1), (2, 3)]⟩ (.N 14195 ⟨3, [(2, 3), (2, 3), (1, 3)], 5, 4, 4, 7, 0, 1, [(4, 1), (1, 3), (1, 3)]⟩ (.L 14163 ⟨3, [(2, 3), (2, 1), (1, 3)], 5, 4, 4, 7, 0, 1, [(4, 1), (2, 1), (1, 3)]⟩) (.L 14199 ⟨3, [(2, 3), (2, 3), (2, 3)], 6, 4, 2, 8, 0, 1, [(4, 3)]⟩)) (.N 15223 ⟨3, [(3, 3), (2, 3), (2, 3)], 7, 4, 4, 9, 0, 1, [(2, 3), (1, 1), (4, 3)]⟩ (.L 14263 ⟨3, [(2, 3), (3, 3), (2, 3)], 7, 4, 4, 9, 0, 1, [(4, 3), (1, 1), (4, 3)]⟩) .E)))))

private def bt3UpReg4 : SBUpBst :=
  (.N 4407 ⟨1, [(1, 1), (1, 3), (2, 3)], 4, 4, 4, 7, 0, 1, [(4, 1), (2, 1), (1, 3)]⟩ (.N 339 ⟨1, [(2, 1), (1, 3)], 3, 3, 4, 5, 0, 1, [(1, 3), (2, 3), (2, 3)]⟩ (.N 51 ⟨3, [(1, 3)], 1, 2, 4, 4, 0, 3, [(2, 3), (1, 1), (1, 3)]⟩ (.N 19 ⟨1, [(1, 3)], 1, 2, 4, 3, 0, 1, [(1, 1), (1, 3), (1, 3)]⟩ (.N 3 ⟨3, [], 0, 1, 4, 3, 0, 3, [(1, 1), (1, 1), (1, 3)]⟩ (.L 1 ⟨1, [], 0, 1, 4, 3, 0, 1, [(1, 3), (1, 3), (1, 1)]⟩) (.L 17 ⟨1, [(1, 1)], 1, 2, 4, 4, 0, 1, [(2, 1), (1, 3), (1, 1)]⟩)) (.N 49 ⟨3, [(1, 1)], 1, 2, 4, 3, 0, 3, [(1, 3), (1, 1), (1, 1)]⟩ (.L 21 ⟨1, [(2, 1)], 2, 2, 4, 5, 0, 1, [(1, 3), (3, 3), (1, 1)]⟩) .E)) (.N 275 ⟨1, [(1, 1), (1, 3)], 2, 3, 2, 4, 0, 1, [(4, 3)]⟩ (.N 273 ⟨1, [(1, 1), (1, 1)], 2, 3, 4, 5, 0, 1, [(2, 3), (1, 3), (2, 1)]⟩ (.L 55 ⟨3, [(2, 3)], 2, 2, 4, 5, 0, 3, [(1, 1), (3, 1), (1, 3)]⟩) .E) (.N 305 ⟨1, [(1, 3), (1, 1)], 2, 3, 4, 4, 0, 1, [(1, 1), (2, 1), (1, 1)]⟩ (.L 277 ⟨1, [(1, 1), (2, 1)], 3, 3, 4, 6, 0, 1, [(2, 1), (3, 3), (1, 1)]⟩) .E))) (.N 887 ⟨3, [(2, 3), (2, 3)], 4, 3, 4, 7, 0, 3, [(1, 1), (4, 1), (1, 3)]⟩ (.N 819 ⟨3, [(1, 3), (1, 3)], 2, 3, 4, 5, 0, 3, [(2, 1), (1, 1), (2, 3)]⟩ (.N 787 ⟨3, [(1, 1), (1, 3)], 2, 3, 4, 4, 0, 3, [(1, 3), (2, 3), (1, 3)]⟩ (.L 341 ⟨1, [(2, 1), (2, 1)], 4, 3, 4, 7, 0, 1, [(1, 3), (4, 3), (1, 1)]⟩) (.L 817 ⟨3, [(1, 3), (1, 1)], 2, 3, 2, 4, 0, 3, [(4, 1)]⟩)) (.N 881 ⟨3, [(2, 3), (1, 1)], 3, 3, 4, 5, 0, 3, [(1, 1), (2, 1), (2, 1)]⟩ (.L 823 ⟨3, [(1, 3), (2, 3)], 3, 3, 4, 6, 0, 3, [(2, 3), (3, 1), (1, 3)]⟩) .E)) (.N 4401 ⟨1, [(1, 1), (1, 3), (1, 1)], 3, 4, 4, 5, 0, 1, [(3, 1), (1, 1), (1, 1)]⟩ (.N 4371 ⟨1, [(1, 1), (1, 1), (1, 3)], 3, 4, 4, 5, 0, 1, [(2, 3), (1, 1), (2, 3)]⟩ (.L 4369 ⟨1, [(1, 1), (1, 1), (1, 1)], 3, 4, 4, 6, 0, 1, [(2, 3), (2, 3), (2, 1)]⟩) .E) (.N 4405 ⟨1, [(1, 1), (1, 3), (2, 1)], 4, 4, 4, 7, 0, 1, [(4, 3), (1, 3), (1, 1)]⟩ (.L 4403 ⟨1, [(1, 1), (1, 3), (1, 3)], 3, 4, 4, 6, 0, 1, [(3, 3), (2, 1), (1, 3)]⟩) .E)))) (.N 13075 ⟨3, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 5, 0, 3, [(3, 3), (1, 3), (1, 3)]⟩ (.N 5461 ⟨1, [(2, 1), (2, 1), (2, 1)], 6, 4, 4, 9, 0, 1, [(1, 3), (4, 3), (1, 1)]⟩ (.N 4913 ⟨1, [(1, 3), (1, 3), (1, 1)], 3, 4, 4, 5, 0, 1, [(1, 1), (1, 1), (3, 1)]⟩ (.N 4437 ⟨1, [(1, 1), (2, 1), (2, 1)], 5, 4, 4, 8, 0, 1, [(2, 1), (4, 3), (1, 1)]⟩ (.L 4435 ⟨1, [(1, 1), (2, 1), (1, 3)], 4, 4, 4, 6, 0, 1, [(2, 1), (2, 3), (2, 3)]⟩) (.L 4883 ⟨1, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 5, 0, 1, [(1, 1), (3, 3), (1, 3)]⟩)) (.N 5459 ⟨1, [(2, 1), (2, 1), (1, 3)], 5, 4, 4, 7, 0, 1, [(1, 3), (4, 3), (2, 3)]⟩ (.L 5395 ⟨1, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 6, 0, 1, [(1, 3), (2, 1), (3, 3)]⟩) .E)) (.N 12563 ⟨3, [(1, 1), (1, 1), (1, 3)], 3, 4, 4, 5, 0, 3, [(1, 3), (1, 3), (3, 3)]⟩ (.N 6961 ⟨1, [(3, 3), (1, 3), (1, 1)], 5, 4, 4, 7, 0, 1, [(1, 3), (1, 3), (4, 1)]⟩ (.L 5937 ⟨1, [(2, 3), (1, 3), (1, 1)], 4, 4, 4, 6, 0, 1, [(1, 3), (1, 1), (4, 1)]⟩) .E) (.N 13073 ⟨3, [(1, 3), (1, 1), (1, 1)], 3, 4, 4, 6, 0, 3, [(3, 1), (2, 3), (1, 1)]⟩ (.L 12593 ⟨3, [(1, 1), (1, 3), (1, 1)], 3, 4, 4, 5, 0, 3, [(1, 3), (3, 1), (1, 1)]⟩) .E))) (.N 13175 ⟨3, [(1, 3), (2, 3), (2, 3)], 5, 4, 4, 8, 0, 3, [(2, 3), (4, 1), (1, 3)]⟩ (.N 13105 ⟨3, [(1, 3), (1, 3), (1, 1)], 3, 4, 4, 5, 0, 3, [(2, 1), (1, 3), (2, 1)]⟩ (.N 13079 ⟨3, [(1, 3), (1, 1), (2, 3)], 4, 4, 4, 7, 0, 3, [(4, 1), (1, 1), (1, 3)]⟩ (.L 13077 ⟨3, [(1, 3), (1, 1), (2, 1)], 4, 4, 4, 7, 0, 3, [(4, 3), (2, 3), (1, 1)]⟩) .E) (.N 13169 ⟨3, [(1, 3), (2, 3), (1, 1)], 4, 4, 4, 6, 0, 3, [(2, 3), (2, 1), (2, 1)]⟩ (.L 13107 ⟨3, [(1, 3), (1, 3), (1, 3)], 3, 4, 4, 6, 0, 3, [(2, 1), (2, 1), (2, 3)]⟩) .E)) (.N 14193 ⟨3, [(2, 3), (2, 3), (1, 1)], 5, 4, 4, 7, 0, 3, [(1, 1), (4, 1), (2, 1)]⟩ (.N 14129 ⟨3, [(2, 3), (1, 3), (1, 1)], 4, 4, 4, 6, 0, 3, [(1, 1), (2, 3), (3, 1)]⟩ (.L 13587 ⟨3, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 6, 0, 3, [(1, 1), (1, 3), (4, 3)]⟩) .E) (.N 14611 ⟨3, [(3, 1), (1, 1), (1, 3)], 5, 4, 4, 7, 0, 3, [(1, 1), (1, 1), (4, 3)]⟩ (.L 14199 ⟨3, [(2, 3), (2, 3), (2, 3)], 6, 4, 4, 9, 0, 3, [(1, 1), (4, 1), (1, 3)]⟩) .E)))))

private def bt3UpTop4 : SBUpBst :=
  (.N 4407 ⟨1, [(1, 1), (1, 3), (2, 3)], 4, 4, 4, 7, 0, 1, [(4, 1), (2, 1), (1, 3)]⟩ (.N 787 ⟨3, [(1, 1), (1, 3)], 2, 3, 4, 4, 0, 3, [(1, 3), (2, 3), (1, 3)]⟩ (.N 55 ⟨3, [(2, 3)], 2, 2, 4, 5, 0, 3, [(1, 1), (3, 1), (1, 3)]⟩ (.N 19 ⟨1, [(1, 3)], 1, 2, 4, 3, 0, 1, [(1, 1), (1, 3), (1, 3)]⟩ (.L 3 ⟨3, [], 0, 1, 4, 3, 0, 3, [(1, 1), (1, 1), (1, 3)]⟩) (.L 51 ⟨3, [(1, 3)], 1, 2, 4, 4, 0, 3, [(2, 3), (1, 1), (1, 3)]⟩)) (.N 339 ⟨1, [(2, 1), (1, 3)], 3, 3, 4, 5, 0, 1, [(1, 3), (2, 3), (2, 3)]⟩ (.L 275 ⟨1, [(1, 1), (1, 3)], 2, 3, 2, 4, 0, 1, [(4, 3)]⟩) .E)) (.N 887 ⟨3, [(2, 3), (2, 3)], 4, 3, 4, 7, 0, 3, [(1, 1), (4, 1), (1, 3)]⟩ (.N 823 ⟨3, [(1, 3), (2, 3)], 3, 3, 4, 6, 0, 3, [(2, 3), (3, 1), (1, 3)]⟩ (.L 819 ⟨3, [(1, 3), (1, 3)], 2, 3, 4, 5, 0, 3, [(2, 1), (1, 1), (2, 3)]⟩) .E) (.N 4403 ⟨1, [(1, 1), (1, 3), (1, 3)], 3, 4, 4, 6, 0, 1, [(3, 3), (2, 1), (1, 3)]⟩ (.L 4371 ⟨1, [(1, 1), (1, 1), (1, 3)], 3, 4, 4, 5, 0, 1, [(2, 3), (1, 1), (2, 3)]⟩) .E))) (.N 13079 ⟨3, [(1, 3), (1, 1), (2, 3)], 4, 4, 4, 7, 0, 3, [(4, 1), (1, 1), (1, 3)]⟩ (.N 5459 ⟨1, [(2, 1), (2, 1), (1, 3)], 5, 4, 4, 7, 0, 1, [(1, 3), (4, 3), (2, 3)]⟩ (.N 4883 ⟨1, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 5, 0, 1, [(1, 1), (3, 3), (1, 3)]⟩ (.L 4435 ⟨1, [(1, 1), (2, 1), (1, 3)], 4, 4, 4, 6, 0, 1, [(2, 1), (2, 3), (2, 3)]⟩) (.L 5395 ⟨1, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 6, 0, 1, [(1, 3), (2, 1), (3, 3)]⟩)) (.N 13075 ⟨3, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 5, 0, 3, [(3, 3), (1, 3), (1, 3)]⟩ (.L 12563 ⟨3, [(1, 1), (1, 1), (1, 3)], 3, 4, 4, 5, 0, 3, [(1, 3), (1, 3), (3, 3)]⟩) .E)) (.N 13587 ⟨3, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 6, 0, 3, [(1, 1), (1, 3), (4, 3)]⟩ (.N 13175 ⟨3, [(1, 3), (2, 3), (2, 3)], 5, 4, 4, 8, 0, 3, [(2, 3), (4, 1), (1, 3)]⟩ (.L 13107 ⟨3, [(1, 3), (1, 3), (1, 3)], 3, 4, 4, 6, 0, 3, [(2, 1), (2, 1), (2, 3)]⟩) .E) (.N 14611 ⟨3, [(3, 1), (1, 1), (1, 3)], 5, 4, 4, 7, 0, 3, [(1, 1), (1, 1), (4, 3)]⟩ (.L 14199 ⟨3, [(2, 3), (2, 3), (2, 3)], 6, 4, 4, 9, 0, 3, [(1, 1), (4, 1), (1, 3)]⟩) .E))))

private def s9Tree : RankBst :=
  (.N 9778 1 (.N 6598 1 (.N 378 1 (.N 257 3 (.N 179 5 (.N 128 2 (.N 56 5 (.N 48 5 (.L 46 13) .E) (.L 126 8)) (.N 169 6 (.L 167 11) (.L 177 9))) (.N 198 3 (.N 196 4 (.N 189 2 (.L 187 2) .E) (.L 197 2)) (.N 247 8 (.L 199 2) (.L 249 7)))) (.N 306 2 (.N 286 10 (.N 277 2 (.N 276 2 (.L 267 2) .E) (.L 278 1)) (.N 296 3 (.L 288 9) (.L 298 4))) (.N 319 2 (.N 317 2 (.N 316 2 (.L 308 3) .E) (.L 318 3)) (.N 368 5 (.L 366 12) (.L 376 3))))) (.N 5168 1 (.N 1966 2 (.N 1687 2 (.N 1646 4 (.N 398 1 (.L 388 1) .E) (.L 1648 1)) (.N 1847 1 (.L 1726 4) (.L 1886 2))) (.N 4887 1 (.N 4846 4 (.N 1976 1 (.L 1968 1) .E) (.L 4848 4)) (.N 5088 1 (.L 4926 1) (.L 5129 1)))) (.N 6518 1 (.N 6486 7 (.N 6449 3 (.N 6447 4 (.L 5246 1) .E) (.L 6478 1)) (.N 6498 1 (.L 6488 4) (.L 6508 1))) (.N 6566 7 (.N 6529 2 (.L 6527 3) (.L 6558 1)) (.N 6578 1 (.L 6568 15) (.L 6588 1)))))) (.N 7528 1 (.N 6886 6 (.N 6726 8 (.N 6678 1 (.N 6658 1 (.N 6648 2 (.L 6646 5) .E) (.L 6668 1)) (.N 6689 2 (.L 6687 5) (.L 6718 1))) (.N 6767 3 (.N 6748 1 (.N 6738 1 (.L 6728 6) .E) (.L 6758 1)) (.N 6798 1 (.L 6769 1) (.L 6847 1)))) (.N 7158 1 (.N 7126 1 (.N 6908 1 (.N 6898 1 (.L 6888 1) .E) (.L 6918 1)) (.N 7138 1 (.L 7128 1) (.L 7148 1))) (.N 7298 1 (.N 7286 3 (.N 7247 1 (.L 7169 2) .E) (.L 7288 1)) (.N 7318 1 (.L 7308 1) (.L 7526 1))))) (.N 7938 1 (.N 7688 1 (.N 7646 2 (.N 7558 1 (.N 7548 1 (.L 7538 1) .E) (.L 7569 2)) (.N 7686 3 (.L 7647 1) (.L 7687 1))) (.N 7926 1 (.N 7708 1 (.N 7698 1 (.L 7689 1) .E) (.L 7718 1)) (.N 7928 1 (.L 7927 2) (.L 7929 1)))) (.N 9698 1 (.N 9647 1 (.N 7966 1 (.N 7958 1 (.L 7948 1) .E) (.L 7969 2)) (.N 9686 2 (.L 9649 1) (.L 9688 2))) (.N 9729 1 (.N 9718 1 (.L 9708 1) (.L 9727 2)) (.N 9766 1 (.L 9758 1) (.L 9768 1))))))) (.N 11486 7 (.N 10748 1 (.N 10098 1 (.N 9918 1 (.N 9858 1 (.N 9846 11 (.N 9798 1 (.L 9788 1) .E) (.L 9848 1)) (.N 9878 1 (.L 9868 1) (.L 9887 1))) (.N 9958 1 (.N 9938 1 (.N 9928 1 (.L 9926 3) .E) (.L 9948 1)) (.N 10086 1 (.L 9967 4) (.L 10088 1)))) (.N 10486 1 (.N 10328 1 (.N 10287 2 (.N 10118 1 (.L 10108 1) .E) (.L 10326 1)) (.N 10348 1 (.L 10338 1) (.L 10358 1))) (.N 10687 2 (.N 10508 1 (.N 10498 1 (.L 10488 1) .E) (.L 10518 1)) (.N 10728 1 (.L 10726 1) (.L 10738 1))))) (.N 11258 1 (.N 11087 2 (.N 10898 1 (.N 10887 3 (.N 10886 1 (.L 10758 1) .E) (.L 10888 1)) (.N 10918 1 (.L 10908 1) (.L 10926 1))) (.N 11148 1 (.N 11128 1 (.N 11127 1 (.L 11126 1) .E) (.L 11138 1)) (.N 11246 6 (.L 11158 1) (.L 11248 2)))) (.N 11348 1 (.N 11318 1 (.N 11287 12 (.N 11278 1 (.L 11268 1) .E) (.L 11289 5)) (.N 11328 1 (.L 11326 5) (.L 11338 1))) (.N 11398 1 (.N 11367 14 (.L 11358 1) (.L 11369 3)) (.N 11449 1 (.L 11447 1) (.L 11478 1)))))) (.N 12508 1 (.N 11929 1 (.N 11568 1 (.N 11527 2 (.N 11508 1 (.N 11498 1 (.L 11488 17) .E) (.L 11518 1)) (.N 11558 1 (.L 11529 2) (.L 11566 4))) (.N 11687 1 (.N 11598 1 (.N 11588 1 (.L 11578 1) .E) (.L 11646 2)) (.N 11718 1 (.L 11689 1) (.L 11927 1)))) (.N 12358 1 (.N 12089 1 (.N 12046 2 (.N 11966 1 (.L 11958 1) .E) (.L 12087 1)) (.N 12327 1 (.L 12118 1) (.L 12329 1))) (.N 12487 1 (.N 12447 1 (.N 12446 2 (.L 12366 1) .E) (.L 12486 1)) (.N 12489 1 (.L 12488 1) (.L 12498 1))))) (.N 14538 1 (.N 12766 1 (.N 12729 1 (.N 12727 1 (.N 12726 1 (.L 12518 1) .E) (.L 12728 3)) (.N 12748 1 (.L 12738 1) (.L 12758 1))) (.N 14489 1 (.N 14448 2 (.N 14446 6 (.L 12769 2) .E) (.L 14487 1)) (.N 14526 6 (.L 14518 1) (.L 14528 3)))) (.N 14688 3 (.N 14598 1 (.N 14567 3 (.N 14558 1 (.L 14548 1) .E) (.L 14569 1)) (.N 14678 1 (.L 14647 16) (.L 14686 13))) (.N 14727 1 (.N 14708 1 (.L 14698 1) (.L 14718 1)) (.N 14887 1 (.L 14766 10) (.L 14926 2))))))))

private def s9UpReg1 : SBUpBst :=
  (.N 92 ⟨2, [(2, 2)], 2, 2, 2, 3, 1, 3, [(2, 3)]⟩ (.N 46 ⟨1, [(1, 6)], 1, 2, 2, 1, 0, 8, [(1, 8)]⟩ (.N 7 ⟨7, [], 0, 1, 2, 1, 0, 8, [(1, 6)]⟩ (.N 3 ⟨3, [], 0, 1, 2, 1, 0, 2, [(1, 4)]⟩ (.N 2 ⟨2, [], 0, 1, 1, 1, 1, 3, []⟩ (.L 1 ⟨1, [], 0, 1, 2, 1, 0, 8, [(1, 2)]⟩) .E) (.N 6 ⟨6, [], 0, 1, 2, 1, 0, 2, [(1, 6)]⟩ (.L 4 ⟨4, [], 0, 1, 2, 1, 0, 8, [(1, 4)]⟩) .E)) (.N 41 ⟨1, [(1, 1)], 1, 2, 2, 2, 0, 8, [(2, 2)]⟩ (.N 9 ⟨9, [], 0, 1, 2, 1, 0, 2, [(1, 8)]⟩ (.L 8 ⟨8, [], 0, 1, 1, 1, 1, 7, []⟩) .E) (.L 44 ⟨1, [(1, 4)], 1, 2, 2, 2, 0, 8, [(2, 4)]⟩))) (.N 84 ⟨2, [(1, 4)], 1, 2, 2, 2, 1, 6, [(1, 4)]⟩ (.N 82 ⟨2, [(1, 2)], 1, 2, 2, 2, 1, 3, [(1, 3)]⟩ (.N 81 ⟨2, [(1, 1)], 1, 2, 2, 2, 1, 6, [(1, 2)]⟩ (.L 47 ⟨1, [(1, 7)], 1, 2, 2, 2, 0, 8, [(2, 6)]⟩) .E) (.L 83 ⟨2, [(1, 3)], 1, 2, 2, 2, 1, 9, [(1, 3)]⟩)) (.N 88 ⟨2, [(1, 8)], 1, 2, 2, 2, 1, 3, [(1, 7)]⟩ (.N 87 ⟨2, [(1, 7)], 1, 2, 2, 2, 1, 6, [(1, 6)]⟩ (.L 86 ⟨2, [(1, 6)], 1, 2, 1, 1, 1, 9, []⟩) .E) (.L 89 ⟨2, [(1, 9)], 1, 2, 2, 2, 1, 9, [(1, 7)]⟩)))) (.N 328 ⟨8, [(1, 8)], 1, 2, 2, 2, 1, 7, [(1, 7)]⟩ (.N 322 ⟨8, [(1, 2)], 1, 2, 2, 2, 1, 7, [(1, 3)]⟩ (.N 108 ⟨2, [(3, 8)], 3, 2, 2, 4, 1, 3, [(3, 7)]⟩ (.N 102 ⟨2, [(3, 2)], 3, 2, 2, 4, 1, 3, [(3, 3)]⟩ (.L 98 ⟨2, [(2, 8)], 2, 2, 2, 3, 1, 3, [(2, 7)]⟩) .E) (.L 321 ⟨8, [(1, 1)], 1, 2, 2, 2, 1, 1, [(1, 3)]⟩)) (.N 326 ⟨8, [(1, 6)], 1, 2, 2, 2, 1, 4, [(1, 6)]⟩ (.N 324 ⟨8, [(1, 4)], 1, 2, 1, 1, 1, 1, []⟩ (.L 323 ⟨8, [(1, 3)], 1, 2, 2, 2, 1, 4, [(1, 4)]⟩) .E) (.L 327 ⟨8, [(1, 7)], 1, 2, 2, 2, 1, 1, [(1, 7)]⟩))) (.N 348 ⟨8, [(3, 8)], 3, 2, 2, 4, 1, 7, [(3, 7)]⟩ (.N 338 ⟨8, [(2, 8)], 2, 2, 2, 3, 1, 7, [(2, 7)]⟩ (.N 332 ⟨8, [(2, 2)], 2, 2, 2, 3, 1, 7, [(2, 3)]⟩ (.L 329 ⟨8, [(1, 9)], 1, 2, 2, 2, 1, 4, [(1, 8)]⟩) .E) (.L 342 ⟨8, [(3, 2)], 3, 2, 2, 4, 1, 7, [(3, 3)]⟩)) (.N 366 ⟨9, [(1, 6)], 1, 2, 2, 2, 0, 2, [(2, 6)]⟩ (.N 364 ⟨9, [(1, 4)], 1, 2, 2, 1, 0, 2, [(1, 2)]⟩ (.L 363 ⟨9, [(1, 3)], 1, 2, 2, 2, 0, 2, [(2, 4)]⟩) .E) (.L 369 ⟨9, [(1, 9)], 1, 2, 2, 2, 0, 2, [(2, 8)]⟩)))))

private def s9UpTop1 : SBUpBst :=
  (.N 98 ⟨2, [(2, 8)], 2, 2, 2, 3, 1, 3, [(2, 7)]⟩ (.N 47 ⟨1, [(1, 7)], 1, 2, 2, 2, 0, 8, [(2, 6)]⟩ (.N 8 ⟨8, [], 0, 1, 1, 1, 1, 7, []⟩ (.N 7 ⟨7, [], 0, 1, 2, 1, 0, 8, [(1, 6)]⟩ (.L 6 ⟨6, [], 0, 1, 2, 1, 0, 2, [(1, 6)]⟩) .E) (.N 46 ⟨1, [(1, 6)], 1, 2, 2, 1, 0, 8, [(1, 8)]⟩ (.L 9 ⟨9, [], 0, 1, 2, 1, 0, 2, [(1, 8)]⟩) .E)) (.N 88 ⟨2, [(1, 8)], 1, 2, 2, 2, 1, 3, [(1, 7)]⟩ (.N 87 ⟨2, [(1, 7)], 1, 2, 2, 2, 1, 6, [(1, 6)]⟩ (.L 86 ⟨2, [(1, 6)], 1, 2, 1, 1, 1, 9, []⟩) .E) (.L 89 ⟨2, [(1, 9)], 1, 2, 2, 2, 1, 9, [(1, 7)]⟩))) (.N 329 ⟨8, [(1, 9)], 1, 2, 2, 2, 1, 4, [(1, 8)]⟩ (.N 327 ⟨8, [(1, 7)], 1, 2, 2, 2, 1, 1, [(1, 7)]⟩ (.N 326 ⟨8, [(1, 6)], 1, 2, 2, 2, 1, 4, [(1, 6)]⟩ (.L 108 ⟨2, [(3, 8)], 3, 2, 2, 4, 1, 3, [(3, 7)]⟩) .E) (.L 328 ⟨8, [(1, 8)], 1, 2, 2, 2, 1, 7, [(1, 7)]⟩)) (.N 366 ⟨9, [(1, 6)], 1, 2, 2, 2, 0, 2, [(2, 6)]⟩ (.N 348 ⟨8, [(3, 8)], 3, 2, 2, 4, 1, 7, [(3, 7)]⟩ (.L 338 ⟨8, [(2, 8)], 2, 2, 2, 3, 1, 7, [(2, 7)]⟩) .E) (.L 369 ⟨9, [(1, 9)], 1, 2, 2, 2, 0, 2, [(2, 8)]⟩))))

private def s9UpReg2 : SBUpBst :=
  (.N 108 ⟨2, [(3, 8)], 3, 2, 2, 4, 1, 1, [(3, 9)]⟩ (.N 83 ⟨2, [(1, 3)], 1, 2, 2, 2, 1, 4, [(1, 2)]⟩ (.N 6 ⟨6, [], 0, 1, 2, 1, 0, 8, [(1, 6)]⟩ (.N 3 ⟨3, [], 0, 1, 2, 1, 0, 8, [(1, 2)]⟩ (.L 2 ⟨2, [], 0, 1, 1, 1, 1, 1, []⟩) (.L 4 ⟨4, [], 0, 1, 2, 1, 0, 2, [(1, 4)]⟩)) (.N 8 ⟨8, [], 0, 1, 1, 1, 1, 9, []⟩ (.L 7 ⟨7, [], 0, 1, 2, 1, 0, 2, [(1, 8)]⟩) (.L 82 ⟨2, [(1, 2)], 1, 2, 2, 2, 1, 1, [(1, 1)]⟩))) (.N 88 ⟨2, [(1, 8)], 1, 2, 2, 2, 1, 1, [(1, 9)]⟩ (.N 86 ⟨2, [(1, 6)], 1, 2, 2, 2, 1, 4, [(1, 6)]⟩ (.L 84 ⟨2, [(1, 4)], 1, 2, 2, 2, 1, 7, [(1, 3)]⟩) (.L 87 ⟨2, [(1, 7)], 1, 2, 2, 2, 1, 7, [(1, 7)]⟩)) (.N 98 ⟨2, [(2, 8)], 2, 2, 2, 3, 1, 1, [(2, 9)]⟩ (.L 92 ⟨2, [(2, 2)], 2, 2, 2, 3, 1, 1, [(2, 1)]⟩) (.L 102 ⟨2, [(3, 2)], 3, 2, 2, 4, 1, 1, [(3, 1)]⟩)))) (.N 326 ⟨8, [(1, 6)], 1, 2, 2, 2, 1, 3, [(1, 7)]⟩ (.N 287 ⟨7, [(1, 7)], 1, 2, 2, 2, 0, 2, [(2, 8)]⟩ (.N 126 ⟨3, [(1, 6)], 1, 2, 2, 2, 0, 8, [(2, 6)]⟩ (.L 123 ⟨3, [(1, 3)], 1, 2, 2, 2, 0, 8, [(2, 2)]⟩) (.L 284 ⟨7, [(1, 4)], 1, 2, 2, 2, 0, 2, [(2, 4)]⟩)) (.N 323 ⟨8, [(1, 3)], 1, 2, 2, 2, 1, 3, [(1, 3)]⟩ (.L 322 ⟨8, [(1, 2)], 1, 2, 2, 2, 1, 9, [(1, 1)]⟩) (.L 324 ⟨8, [(1, 4)], 1, 2, 2, 2, 1, 6, [(1, 4)]⟩))) (.N 338 ⟨8, [(2, 8)], 2, 2, 2, 3, 1, 9, [(2, 9)]⟩ (.N 328 ⟨8, [(1, 8)], 1, 2, 2, 2, 1, 9, [(1, 9)]⟩ (.L 327 ⟨8, [(1, 7)], 1, 2, 2, 2, 1, 6, [(1, 8)]⟩) (.L 332 ⟨8, [(2, 2)], 2, 2, 2, 3, 1, 9, [(2, 1)]⟩)) (.N 348 ⟨8, [(3, 8)], 3, 2, 2, 4, 1, 9, [(3, 9)]⟩ (.L 342 ⟨8, [(3, 2)], 3, 2, 2, 4, 1, 9, [(3, 1)]⟩) .E))))

private def s9UpTop2 : SBUpBst :=
  (.N 108 ⟨2, [(3, 8)], 3, 2, 2, 4, 1, 1, [(3, 9)]⟩ (.N 86 ⟨2, [(1, 6)], 1, 2, 2, 2, 1, 4, [(1, 6)]⟩ (.N 7 ⟨7, [], 0, 1, 2, 1, 0, 2, [(1, 8)]⟩ (.L 6 ⟨6, [], 0, 1, 2, 1, 0, 8, [(1, 6)]⟩) (.L 8 ⟨8, [], 0, 1, 1, 1, 1, 9, []⟩)) (.N 88 ⟨2, [(1, 8)], 1, 2, 2, 2, 1, 1, [(1, 9)]⟩ (.L 87 ⟨2, [(1, 7)], 1, 2, 2, 2, 1, 7, [(1, 7)]⟩) (.L 98 ⟨2, [(2, 8)], 2, 2, 2, 3, 1, 1, [(2, 9)]⟩))) (.N 327 ⟨8, [(1, 7)], 1, 2, 2, 2, 1, 6, [(1, 8)]⟩ (.N 287 ⟨7, [(1, 7)], 1, 2, 2, 2, 0, 2, [(2, 8)]⟩ (.L 126 ⟨3, [(1, 6)], 1, 2, 2, 2, 0, 8, [(2, 6)]⟩) (.L 326 ⟨8, [(1, 6)], 1, 2, 2, 2, 1, 3, [(1, 7)]⟩)) (.N 338 ⟨8, [(2, 8)], 2, 2, 2, 3, 1, 9, [(2, 9)]⟩ (.L 328 ⟨8, [(1, 8)], 1, 2, 2, 2, 1, 9, [(1, 9)]⟩) (.L 348 ⟨8, [(3, 8)], 3, 2, 2, 4, 1, 9, [(3, 9)]⟩))))

private def s9UpReg3 : SBUpBst :=
  (.N 87 ⟨2, [(1, 7)], 1, 2, 2, 2, 1, 9, [(1, 9)]⟩ (.N 8 ⟨8, [], 0, 1, 2, 2, 1, 4, [(1, 6)]⟩ (.N 4 ⟨4, [], 0, 1, 2, 1, 0, 8, [(1, 2)]⟩ (.L 2 ⟨2, [], 0, 1, 2, 2, 1, 6, [(1, 4)]⟩) (.L 6 ⟨6, [], 0, 1, 2, 1, 0, 2, [(1, 8)]⟩)) (.N 84 ⟨2, [(1, 4)], 1, 2, 2, 2, 1, 9, [(1, 1)]⟩ (.L 82 ⟨2, [(1, 2)], 1, 2, 2, 3, 1, 6, [(2, 4)]⟩) (.L 86 ⟨2, [(1, 6)], 1, 2, 2, 2, 1, 3, [(1, 7)]⟩))) (.N 324 ⟨8, [(1, 4)], 1, 2, 2, 2, 1, 7, [(1, 3)]⟩ (.N 246 ⟨6, [(1, 6)], 1, 2, 2, 2, 0, 2, [(2, 8)]⟩ (.L 164 ⟨4, [(1, 4)], 1, 2, 2, 2, 0, 8, [(2, 2)]⟩) (.L 323 ⟨8, [(1, 3)], 1, 2, 2, 2, 1, 1, [(1, 1)]⟩)) (.N 328 ⟨8, [(1, 8)], 1, 2, 2, 3, 1, 4, [(2, 6)]⟩ (.L 326 ⟨8, [(1, 6)], 1, 2, 2, 2, 1, 1, [(1, 9)]⟩) .E)))

private def s9UpTop3 : SBUpBst :=
  (.N 87 ⟨2, [(1, 7)], 1, 2, 2, 2, 1, 9, [(1, 9)]⟩ (.N 8 ⟨8, [], 0, 1, 2, 2, 1, 4, [(1, 6)]⟩ (.L 6 ⟨6, [], 0, 1, 2, 1, 0, 2, [(1, 8)]⟩) (.L 86 ⟨2, [(1, 6)], 1, 2, 2, 2, 1, 3, [(1, 7)]⟩)) (.N 326 ⟨8, [(1, 6)], 1, 2, 2, 2, 1, 1, [(1, 9)]⟩ (.L 246 ⟨6, [(1, 6)], 1, 2, 2, 2, 0, 2, [(2, 8)]⟩) (.L 328 ⟨8, [(1, 8)], 1, 2, 2, 3, 1, 4, [(2, 6)]⟩)))

private def s9UpReg4 : SBUpBst :=
  (.N 87 ⟨2, [(1, 7)], 1, 2, 2, 3, 1, 4, [(2, 6)]⟩ (.N 46 ⟨1, [(1, 6)], 1, 2, 2, 2, 0, 2, [(2, 8)]⟩ (.N 8 ⟨8, [], 0, 1, 2, 2, 1, 3, [(1, 7)]⟩ (.L 2 ⟨2, [], 0, 1, 2, 2, 1, 7, [(1, 3)]⟩) .E) (.N 86 ⟨2, [(1, 6)], 1, 2, 2, 2, 1, 1, [(1, 9)]⟩ (.L 82 ⟨2, [(1, 2)], 1, 2, 2, 3, 1, 7, [(2, 3)]⟩) .E)) (.N 328 ⟨8, [(1, 8)], 1, 2, 2, 3, 1, 3, [(2, 7)]⟩ (.N 324 ⟨8, [(1, 4)], 1, 2, 2, 2, 1, 9, [(1, 1)]⟩ (.L 323 ⟨8, [(1, 3)], 1, 2, 2, 3, 1, 6, [(2, 4)]⟩) .E) (.L 364 ⟨9, [(1, 4)], 1, 2, 2, 2, 0, 8, [(2, 2)]⟩)))

private def s9UpTop4 : SBUpBst :=
  (.N 86 ⟨2, [(1, 6)], 1, 2, 2, 2, 1, 1, [(1, 9)]⟩ (.N 46 ⟨1, [(1, 6)], 1, 2, 2, 2, 0, 2, [(2, 8)]⟩ (.L 8 ⟨8, [], 0, 1, 2, 2, 1, 3, [(1, 7)]⟩) .E) (.N 328 ⟨8, [(1, 8)], 1, 2, 2, 3, 1, 3, [(2, 7)]⟩ (.L 87 ⟨2, [(1, 7)], 1, 2, 2, 3, 1, 4, [(2, 6)]⟩) .E))

private def s9UpReg5 : SBUpBst :=
  (.N 87 ⟨2, [(1, 7)], 1, 2, 2, 3, 1, 3, [(2, 7)]⟩ (.N 8 ⟨8, [], 0, 1, 2, 2, 1, 1, [(1, 9)]⟩ (.L 2 ⟨2, [], 0, 1, 2, 2, 1, 9, [(1, 1)]⟩) (.L 82 ⟨2, [(1, 2)], 1, 2, 2, 3, 1, 9, [(2, 1)]⟩)) (.N 328 ⟨8, [(1, 8)], 1, 2, 2, 3, 1, 1, [(2, 9)]⟩ (.L 323 ⟨8, [(1, 3)], 1, 2, 2, 3, 1, 7, [(2, 3)]⟩) .E))

private def s9UpTop5 : SBUpBst :=
  (.N 87 ⟨2, [(1, 7)], 1, 2, 2, 3, 1, 3, [(2, 7)]⟩ (.L 8 ⟨8, [], 0, 1, 2, 2, 1, 1, [(1, 9)]⟩) (.L 328 ⟨8, [(1, 8)], 1, 2, 2, 3, 1, 1, [(2, 9)]⟩))

private def s9UpReg6 : SBUpBst :=
  (.N 323 ⟨8, [(1, 3)], 1, 2, 2, 3, 1, 9, [(2, 1)]⟩ (.L 87 ⟨2, [(1, 7)], 1, 2, 2, 3, 1, 1, [(2, 9)]⟩) .E)

private def s9UpTop6 : SBUpBst :=
  (.L 87 ⟨2, [(1, 7)], 1, 2, 2, 3, 1, 1, [(2, 9)]⟩)

private def s27Tree : RankBst :=
  (.N 1702 1 (.N 832 1 (.N 552 1 (.N 467 4 (.N 130 2 (.N 25 10 (.N 21 7 (.L 19 13) .E) (.N 128 4 (.L 27 12) .E)) (.N 463 11 (.N 358 2 (.L 352 3) .E) (.L 465 7))) (.N 493 1 (.N 473 3 (.N 471 15 (.L 469 5) .E) (.L 475 2)) (.N 527 2 (.N 521 1 (.L 499 2) .E) (.L 549 1)))) (.N 751 1 (.N 693 1 (.N 687 8 (.N 558 1 (.L 555 2) .E) (.N 691 1 (.L 689 1) .E)) (.N 723 1 (.N 717 1 (.L 695 1) .E) (.L 745 1))) (.N 802 7 (.N 779 1 (.N 776 1 (.L 773 1) .E) (.L 800 6)) (.N 808 17 (.N 806 2 (.L 804 14) .E) (.L 810 3))))) (.N 1165 1 (.N 1030 2 (.N 891 2 (.N 866 1 (.N 860 1 (.L 838 1) .E) (.N 888 1 (.L 885 1) .E)) (.N 1026 13 (.N 1024 5 (.L 894 1) .E) (.L 1028 3))) (.N 1112 1 (.N 1084 1 (.N 1056 1 (.L 1032 3) .E) (.L 1109 1)) (.N 1137 3 (.N 1135 4 (.L 1115 2) .E) (.L 1139 1)))) (.N 1510 1 (.N 1476 9 (.N 1359 1 (.N 1221 1 (.L 1193 1) .E) (.N 1474 8 (.L 1472 6) .E)) (.N 1482 5 (.N 1480 6 (.L 1478 4) .E) (.L 1504 1))) (.N 1563 2 (.N 1557 1 (.N 1538 1 (.L 1532 1) .E) (.L 1560 1)) (.N 1698 3 (.N 1696 2 (.L 1566 1) .E) (.L 1700 2)))))) (.N 2485 2 (.N 1902 1 (.N 1815 3 (.N 1787 1 (.N 1756 1 (.N 1728 1 (.L 1704 1) .E) (.N 1784 1 (.L 1781 1) .E)) (.N 1811 12 (.N 1809 3 (.L 1807 9) .E) (.L 1813 2))) (.N 1865 1 (.N 1837 1 (.N 1819 2 (.L 1817 5) .E) (.L 1843 2)) (.N 1896 1 (.N 1893 1 (.L 1871 2) .E) (.L 1899 2)))) (.N 2120 1 (.N 2061 1 (.N 2035 1 (.N 2033 2 (.L 2031 5) .E) (.N 2039 1 (.L 2037 1) .E)) (.N 2095 1 (.N 2089 1 (.L 2067 1) .E) (.L 2117 1))) (.N 2229 1 (.N 2146 1 (.N 2144 4 (.L 2123 1) .E) (.L 2152 1)) (.N 2481 5 (.N 2479 5 (.L 2368 1) .E) (.L 2483 3))))) (.N 2789 1 (.N 2574 1 (.N 2537 1 (.N 2491 1 (.N 2489 1 (.L 2487 1) .E) (.N 2515 1 (.L 2509 1) .E)) (.N 2568 1 (.N 2565 1 (.L 2543 1) .E) (.L 2571 1))) (.N 2711 1 (.N 2707 2 (.N 2705 11 (.L 2703 6) .E) (.L 2709 4)) (.N 2761 1 (.N 2739 1 (.L 2733 1) .E) (.L 2767 1)))) (.N 2876 1 (.N 2822 1 (.N 2816 4 (.N 2795 1 (.L 2792 1) .E) (.N 2820 1 (.L 2818 4) .E)) (.N 2848 1 (.N 2826 1 (.L 2824 1) .E) (.L 2854 1))) (.N 2910 1 (.N 2904 1 (.N 2901 1 (.L 2882 1) .E) (.L 2907 1)) (.N 3044 16 (.N 3042 10 (.L 3040 6) .E) (.L 3046 2)))))))

private def s81Tree_p1 : RankBst :=
  (.N 2358 2 (.N 1453 2 (.N 1030 4 (.N 78 26 (.N 60 22 (.N 52 28 (.N 48 27 (.L 46 56) .E) (.N 58 29 (.L 54 30) .E)) (.N 70 23 (.N 66 7 (.L 64 53) .E) (.N 76 54 (.L 72 17) .E))) (.N 380 2 (.N 374 5 (.N 372 3 (.L 370 12) .E) (.N 378 3 (.L 376 3) .E)) (.N 400 1 (.N 384 1 (.L 382 1) .E) (.N 1028 15 (.L 1026 23) .E)))) (.N 1375 3 (.N 1363 5 (.N 1357 9 (.N 1355 18 (.L 1032 1) .E) (.N 1361 21 (.L 1359 9) .E)) (.N 1369 4 (.N 1367 7 (.L 1365 10) .E) (.N 1373 4 (.L 1371 5) .E))) (.N 1387 3 (.N 1381 3 (.N 1379 13 (.L 1377 6) .E) (.N 1385 5 (.L 1383 9) .E)) (.N 1393 3 (.N 1391 4 (.L 1389 4) .E) (.N 1447 1 (.L 1441 1) .E))))) (.N 2013 4 (.N 1608 2 (.N 1535 2 (.N 1471 2 (.N 1465 1 (.L 1459 1) .E) (.N 1529 1 (.L 1523 1) .E)) (.N 1553 2 (.N 1547 1 (.L 1541 1) .E) (.N 1605 1 (.L 1602 1) .E))) (.N 1626 3 (.N 1617 2 (.N 1614 1 (.L 1611 1) .E) (.N 1623 1 (.L 1620 1) .E)) (.N 1635 2 (.N 1632 1 (.L 1629 1) .E) (.N 2011 7 (.L 1638 1) .E)))) (.N 2037 1 (.N 2025 1 (.N 2019 1 (.N 2017 3 (.L 2015 4) .E) (.N 2023 1 (.L 2021 1) .E)) (.N 2031 1 (.N 2029 1 (.L 2027 1) .E) (.N 2035 1 (.L 2033 1) .E))) (.N 2346 11 (.N 2340 12 (.N 2338 19 (.L 2039 1) .E) (.N 2344 6 (.L 2342 10) .E)) (.N 2352 10 (.N 2350 4 (.L 2348 4) .E) (.N 2356 2 (.L 2354 3) .E)))))) (.N 3016 2 (.N 2586 1 (.N 2434 1 (.N 2370 2 (.N 2364 2 (.N 2362 2 (.L 2360 2) .E) (.N 2368 2 (.L 2366 2) .E)) (.N 2376 2 (.N 2374 2 (.L 2372 2) .E) (.N 2428 2 (.L 2422 1) .E))) (.N 2510 2 (.N 2452 1 (.N 2446 2 (.L 2440 1) .E) (.N 2504 1 (.L 2458 1) .E)) (.N 2528 2 (.N 2522 1 (.L 2516 1) .E) (.N 2540 1 (.L 2534 1) .E)))) (.N 2622 1 (.N 2604 1 (.N 2595 1 (.N 2592 2 (.L 2589 1) .E) (.N 2601 2 (.L 2598 1) .E)) (.N 2613 1 (.N 2610 2 (.L 2607 1) .E) (.N 2619 2 (.L 2616 1) .E))) (.N 3004 4 (.N 2998 5 (.N 2996 16 (.L 2994 25) .E) (.N 3002 4 (.L 3000 3) .E)) (.N 3010 2 (.N 3008 2 (.L 3006 2) .E) (.N 3014 2 (.L 3012 2) .E))))) (.N 4326 4 (.N 3981 1 (.N 3327 1 (.N 3022 2 (.N 3020 2 (.L 3018 2) .E) (.N 3325 3 (.L 3323 10) .E)) (.N 3333 1 (.N 3331 1 (.L 3329 1) .E) (.N 3979 3 (.L 3335 1) .E))) (.N 4314 4 (.N 4308 14 (.N 4306 55 (.L 3983 1) .E) (.N 4312 4 (.L 4310 36) .E)) (.N 4320 5 (.N 4318 3 (.L 4316 5) .E) (.N 4324 3 (.L 4322 4) .E)))) (.N 4402 1 (.N 4338 3 (.N 4332 3 (.N 4330 3 (.L 4328 5) .E) (.N 4336 3 (.L 4334 3) .E)) (.N 4344 2 (.N 4342 2 (.L 4340 2) .E) (.N 4396 2 (.L 4390 1) .E))) (.N 4478 2 (.N 4420 1 (.N 4414 3 (.L 4408 1) .E) (.N 4472 1 (.L 4426 1) .E)) (.N 4496 3 (.N 4490 1 (.L 4484 1) .E) (.L 4502 1)))))))

private def s81Tree_p2 : RankBst :=
  (.N 5951 2 (.N 5237 1 (.N 4982 2 (.N 4587 2 (.N 4569 2 (.N 4560 2 (.N 4557 1 (.L 4554 1) .E) (.N 4566 1 (.L 4563 1) .E)) (.N 4578 3 (.N 4575 1 (.L 4572 1) .E) (.N 4584 1 (.L 4581 1) .E))) (.N 4970 2 (.N 4964 5 (.N 4962 16 (.L 4590 1) .E) (.N 4968 2 (.L 4966 13) .E)) (.N 4976 2 (.N 4974 2 (.L 4972 3) .E) (.N 4980 2 (.L 4978 2) .E)))) (.N 5140 1 (.N 5052 1 (.N 4988 1 (.N 4986 1 (.L 4984 2) .E) (.N 5046 1 (.L 4990 1) .E)) (.N 5070 1 (.N 5064 1 (.L 5058 1) .E) (.N 5134 1 (.L 5128 1) .E))) (.N 5219 1 (.N 5210 1 (.N 5152 1 (.L 5146 1) .E) (.N 5216 1 (.L 5213 1) .E)) (.N 5228 1 (.N 5225 1 (.L 5222 1) .E) (.N 5234 1 (.L 5231 1) .E))))) (.N 5395 1 (.N 5313 3 (.N 5301 4 (.N 5295 14 (.N 5293 8 (.L 5291 25) .E) (.N 5299 6 (.L 5297 9) .E)) (.N 5307 3 (.N 5305 5 (.L 5303 6) .E) (.N 5311 7 (.L 5309 8) .E))) (.N 5325 2 (.N 5319 3 (.N 5317 4 (.L 5315 4) .E) (.N 5323 6 (.L 5321 7) .E)) (.N 5377 1 (.N 5329 2 (.L 5327 2) .E) (.N 5389 2 (.L 5383 1) .E)))) (.N 5547 1 (.N 5477 1 (.N 5459 1 (.N 5407 2 (.L 5401 1) .E) (.N 5471 2 (.L 5465 1) .E)) (.N 5538 1 (.N 5489 2 (.L 5483 1) .E) (.N 5544 2 (.L 5541 1) .E))) (.N 5565 1 (.N 5556 1 (.N 5553 2 (.L 5550 1) .E) (.N 5562 3 (.L 5559 1) .E)) (.N 5574 1 (.N 5571 2 (.L 5568 1) .E) (.N 5949 2 (.L 5947 4) .E)))))) (.N 7265 4 (.N 6197 1 (.N 5975 1 (.N 5963 1 (.N 5957 1 (.N 5955 2 (.L 5953 2) .E) (.N 5961 1 (.L 5959 1) .E)) (.N 5969 1 (.N 5967 1 (.L 5965 1) .E) (.N 5973 1 (.L 5971 1) .E))) (.N 6115 1 (.N 6045 1 (.N 6039 1 (.L 6033 1) .E) (.N 6057 1 (.L 6051 1) .E)) (.N 6133 1 (.N 6127 1 (.L 6121 1) .E) (.N 6194 1 (.L 6139 1) .E)))) (.N 6280 11 (.N 6215 1 (.N 6206 1 (.N 6203 1 (.L 6200 1) .E) (.N 6212 1 (.L 6209 1) .E)) (.N 6274 14 (.N 6221 1 (.L 6218 1) .E) (.N 6278 3 (.L 6276 8) .E))) (.N 6932 3 (.N 6286 1 (.N 6284 3 (.L 6282 5) .E) (.N 6930 52 (.L 6288 1) .E)) (.N 7259 13 (.N 6936 1 (.L 6934 2) .E) (.N 7263 3 (.L 7261 4) .E))))) (.N 7433 1 (.N 7289 1 (.N 7277 3 (.N 7271 3 (.N 7269 3 (.L 7267 4) .E) (.N 7275 2 (.L 7273 3) .E)) (.N 7283 1 (.N 7281 1 (.L 7279 2) .E) (.N 7287 1 (.L 7285 1) .E))) (.N 7351 1 (.N 7295 1 (.N 7293 1 (.L 7291 1) .E) (.N 7345 1 (.L 7297 1) .E)) (.N 7369 1 (.N 7363 1 (.L 7357 2) .E) (.N 7427 1 (.L 7375 1) .E)))) (.N 7527 1 (.N 7509 1 (.N 7451 1 (.N 7445 1 (.L 7439 2) .E) (.N 7506 1 (.L 7457 1) .E)) (.N 7518 1 (.N 7515 1 (.L 7512 2) .E) (.N 7524 1 (.L 7521 2) .E))) (.N 7915 10 (.N 7536 1 (.N 7533 1 (.L 7530 1) .E) (.N 7542 1 (.L 7539 1) .E)) (.N 7921 3 (.N 7919 4 (.L 7917 13) .E) (.L 7923 2)))))))

private def s81Tree_p3 : RankBst :=
  (.N 9006 2 (.N 8278 1 (.N 8174 1 (.N 8013 2 (.N 7937 1 (.N 7931 2 (.N 7929 2 (.L 7927 2) .E) (.N 7935 2 (.L 7933 2) .E)) (.N 7943 1 (.N 7941 1 (.L 7939 1) .E) (.N 8007 1 (.L 8001 1) .E))) (.N 8101 1 (.N 8083 1 (.N 8025 1 (.L 8019 1) .E) (.N 8095 2 (.L 8089 1) .E)) (.N 8165 1 (.N 8162 1 (.L 8107 1) .E) (.N 8171 1 (.L 8168 2) .E)))) (.N 8254 2 (.N 8242 24 (.N 8183 1 (.N 8180 1 (.L 8177 2) .E) (.N 8189 1 (.L 8186 1) .E)) (.N 8248 5 (.N 8246 3 (.L 8244 11) .E) (.N 8252 2 (.L 8250 2) .E))) (.N 8266 1 (.N 8260 1 (.N 8258 1 (.L 8256 2) .E) (.N 8264 2 (.L 8262 1) .E)) (.N 8272 1 (.N 8270 1 (.L 8268 1) .E) (.N 8276 1 (.L 8274 1) .E))))) (.N 8514 1 (.N 8426 1 (.N 8350 1 (.N 8332 1 (.N 8326 1 (.L 8280 1) .E) (.N 8344 1 (.L 8338 1) .E)) (.N 8408 1 (.N 8362 1 (.L 8356 1) .E) (.N 8420 1 (.L 8414 1) .E))) (.N 8496 1 (.N 8444 1 (.N 8438 1 (.L 8432 1) .E) (.N 8493 1 (.L 8490 1) .E)) (.N 8505 1 (.N 8502 1 (.L 8499 1) .E) (.N 8511 1 (.L 8508 1) .E)))) (.N 8912 4 (.N 8900 5 (.N 8523 1 (.N 8520 1 (.L 8517 1) .E) (.N 8898 16 (.L 8526 1) .E)) (.N 8906 4 (.N 8904 7 (.L 8902 3) .E) (.N 8910 4 (.L 8908 3) .E))) (.N 8924 2 (.N 8918 2 (.N 8916 2 (.L 8914 3) .E) (.N 8922 2 (.L 8920 2) .E)) (.N 8988 2 (.N 8982 1 (.L 8926 2) .E) (.N 9000 1 (.L 8994 1) .E)))))) (.N 10236 8 (.N 9319 1 (.N 9164 1 (.N 9146 1 (.N 9076 1 (.N 9070 2 (.L 9064 1) .E) (.N 9088 2 (.L 9082 1) .E)) (.N 9155 1 (.N 9152 2 (.L 9149 1) .E) (.N 9161 2 (.L 9158 1) .E))) (.N 9231 2 (.N 9173 1 (.N 9170 2 (.L 9167 1) .E) (.N 9229 2 (.L 9227 3) .E)) (.N 9237 1 (.N 9235 2 (.L 9233 2) .E) (.N 9313 1 (.L 9239 1) .E)))) (.N 10212 28 (.N 9483 1 (.N 9474 1 (.N 9401 1 (.L 9395 1) .E) (.N 9480 1 (.L 9477 1) .E)) (.N 9885 3 (.N 9883 10 (.L 9486 1) .E) (.N 10210 20 (.L 9887 1) .E))) (.N 10224 5 (.N 10218 41 (.N 10216 11 (.L 10214 31) .E) (.N 10222 12 (.L 10220 15) .E)) (.N 10230 5 (.N 10228 5 (.L 10226 46) .E) (.N 10234 4 (.L 10232 10) .E))))) (.N 10467 1 (.N 10324 1 (.N 10248 9 (.N 10242 4 (.N 10240 3 (.L 10238 6) .E) (.N 10246 3 (.L 10244 7) .E)) (.N 10306 1 (.N 10300 2 (.L 10294 1) .E) (.N 10318 3 (.L 10312 1) .E))) (.N 10400 3 (.N 10382 2 (.N 10376 1 (.L 10330 1) .E) (.N 10394 1 (.L 10388 1) .E)) (.N 10458 1 (.N 10412 1 (.L 10406 1) .E) (.N 10464 2 (.L 10461 1) .E)))) (.N 10870 2 (.N 10485 1 (.N 10476 1 (.N 10473 2 (.L 10470 1) .E) (.N 10482 3 (.L 10479 1) .E)) (.N 10494 1 (.N 10491 2 (.L 10488 1) .E) (.N 10868 4 (.L 10866 15) .E))) (.N 10882 1 (.N 10876 1 (.N 10874 1 (.L 10872 2) .E) (.N 10880 1 (.L 10878 1) .E)) (.N 10888 1 (.N 10886 1 (.L 10884 1) .E) (.L 10890 1)))))))

private def s81Tree_p4 : RankBst :=
  (.N 12107 1 (.N 11363 1 (.N 11199 40 (.N 11114 1 (.N 10974 1 (.N 10956 1 (.N 10950 1 (.L 10894 1) .E) (.N 10968 1 (.L 10962 1) .E)) (.N 11044 1 (.N 11038 1 (.L 11032 1) .E) (.N 11056 1 (.L 11050 1) .E))) (.N 11132 1 (.N 11123 1 (.N 11120 1 (.L 11117 1) .E) (.N 11129 1 (.L 11126 1) .E)) (.N 11141 1 (.N 11138 1 (.L 11135 1) .E) (.N 11197 17 (.L 11195 27) .E)))) (.N 11223 4 (.N 11211 7 (.N 11205 6 (.N 11203 4 (.L 11201 16) .E) (.N 11209 5 (.L 11207 4) .E)) (.N 11217 9 (.N 11215 3 (.L 11213 5) .E) (.N 11221 3 (.L 11219 8) .E))) (.N 11281 1 (.N 11229 6 (.N 11227 3 (.L 11225 4) .E) (.N 11233 3 (.L 11231 8) .E)) (.N 11299 1 (.N 11293 2 (.L 11287 1) .E) (.N 11311 2 (.L 11305 1) .E))))) (.N 11861 6 (.N 11460 1 (.N 11442 1 (.N 11381 1 (.N 11375 2 (.L 11369 1) .E) (.N 11393 2 (.L 11387 1) .E)) (.N 11451 1 (.N 11448 2 (.L 11445 1) .E) (.N 11457 2 (.L 11454 1) .E))) (.N 11478 1 (.N 11469 1 (.N 11466 3 (.L 11463 1) .E) (.N 11475 2 (.L 11472 1) .E)) (.N 11855 17 (.N 11853 39 (.L 11851 13) .E) (.N 11859 9 (.L 11857 5) .E)))) (.N 11949 2 (.N 11873 5 (.N 11867 10 (.N 11865 8 (.L 11863 3) .E) (.N 11871 15 (.L 11869 3) .E)) (.N 11879 4 (.N 11877 4 (.L 11875 3) .E) (.N 11943 1 (.L 11937 1) .E))) (.N 12037 1 (.N 12019 1 (.N 11961 1 (.L 11955 1) .E) (.N 12031 2 (.L 12025 1) .E)) (.N 12101 1 (.N 12098 1 (.L 12043 1) .E) (.L 12104 2)))))) (.N 13189 4 (.N 12435 1 (.N 12188 1 (.N 12125 1 (.N 12116 1 (.N 12113 2 (.L 12110 1) .E) (.N 12122 3 (.L 12119 1) .E)) (.N 12182 1 (.N 12180 2 (.L 12178 16) .E) (.N 12186 1 (.L 12184 1) .E))) (.N 12344 1 (.N 12262 1 (.N 12192 1 (.L 12190 1) .E) (.N 12274 1 (.L 12268 1) .E)) (.N 12426 1 (.N 12356 1 (.L 12350 1) .E) (.N 12432 1 (.L 12429 1) .E)))) (.N 13165 15 (.N 12852 1 (.N 12836 1 (.N 12834 3 (.L 12438 1) .E) (.N 12840 1 (.L 12838 1) .E)) (.N 13082 1 (.N 13000 1 (.L 12918 1) .E) (.N 13163 22 (.L 13085 1) .E))) (.N 13177 6 (.N 13171 5 (.N 13169 11 (.L 13167 16) .E) (.N 13175 8 (.L 13173 12) .E)) (.N 13183 6 (.N 13181 43 (.L 13179 13) .E) (.N 13187 12 (.L 13185 7) .E))))) (.N 13425 2 (.N 13279 2 (.N 13201 4 (.N 13195 6 (.N 13193 8 (.L 13191 44) .E) (.N 13199 48 (.L 13197 8) .E)) (.N 13261 2 (.N 13255 1 (.L 13249 1) .E) (.N 13273 1 (.L 13267 1) .E))) (.N 13361 2 (.N 13343 2 (.N 13337 1 (.L 13331 1) .E) (.N 13355 1 (.L 13349 1) .E)) (.N 13416 2 (.N 13413 1 (.L 13410 1) .E) (.N 13422 1 (.L 13419 1) .E)))) (.N 13827 4 (.N 13443 2 (.N 13434 3 (.N 13431 1 (.L 13428 1) .E) (.N 13440 1 (.L 13437 1) .E)) (.N 13821 51 (.N 13819 6 (.L 13446 1) .E) (.N 13825 4 (.L 13823 5) .E))) (.N 13839 2 (.N 13833 3 (.N 13831 3 (.L 13829 4) .E) (.N 13837 2 (.L 13835 2) .E)) (.N 13845 1 (.N 13843 1 (.L 13841 1) .E) (.L 13847 1)))))))

private def s81Tree_p5 : RankBst :=
  (.N 15062 1 (.N 14318 2 (.N 14154 6 (.N 14072 2 (.N 13993 1 (.N 13923 1 (.N 13917 2 (.L 13911 1) .E) (.N 13987 1 (.L 13929 1) .E)) (.N 14011 1 (.N 14005 1 (.L 13999 2) .E) (.N 14069 1 (.L 14066 1) .E))) (.N 14090 1 (.N 14081 2 (.N 14078 1 (.L 14075 1) .E) (.N 14087 1 (.L 14084 1) .E)) (.N 14148 7 (.N 14146 17 (.L 14093 1) .E) (.N 14152 14 (.L 14150 20) .E)))) (.N 14178 3 (.N 14166 4 (.N 14160 5 (.N 14158 3 (.L 14156 4) .E) (.N 14164 3 (.L 14162 12) .E)) (.N 14172 3 (.N 14170 3 (.L 14168 6) .E) (.N 14176 3 (.L 14174 3) .E))) (.N 14242 1 (.N 14184 2 (.N 14182 2 (.L 14180 2) .E) (.N 14236 2 (.L 14230 1) .E)) (.N 14260 1 (.N 14254 3 (.L 14248 1) .E) (.N 14312 1 (.L 14266 1) .E))))) (.N 14812 2 (.N 14412 1 (.N 14394 1 (.N 14336 3 (.N 14330 1 (.L 14324 1) .E) (.N 14348 1 (.L 14342 1) .E)) (.N 14403 1 (.N 14400 2 (.L 14397 1) .E) (.N 14409 2 (.L 14406 1) .E))) (.N 14430 1 (.N 14421 1 (.N 14418 3 (.L 14415 1) .E) (.N 14427 2 (.L 14424 1) .E)) (.N 14806 12 (.N 14804 5 (.L 14802 7) .E) (.N 14810 2 (.L 14808 3) .E)))) (.N 14898 1 (.N 14824 1 (.N 14818 1 (.N 14816 1 (.L 14814 1) .E) (.N 14822 1 (.L 14820 1) .E)) (.N 14830 1 (.N 14828 1 (.L 14826 1) .E) (.N 14892 2 (.L 14886 1) .E))) (.N 14986 1 (.N 14968 1 (.N 14910 1 (.L 14904 1) .E) (.N 14980 1 (.L 14974 2) .E)) (.N 15053 1 (.N 15050 1 (.L 14992 1) .E) (.N 15059 1 (.L 15056 2) .E)))))) (.N 16152 1 (.N 15791 1 (.N 15143 1 (.N 15131 34 (.N 15071 1 (.N 15068 1 (.L 15065 1) .E) (.N 15077 1 (.L 15074 1) .E)) (.N 15137 5 (.N 15135 5 (.L 15133 4) .E) (.N 15141 1 (.L 15139 3) .E))) (.N 15381 1 (.N 15299 1 (.N 15223 1 (.L 15217 1) .E) (.N 15378 1 (.L 15305 1) .E)) (.N 15390 1 (.N 15387 1 (.L 15384 2) .E) (.N 15789 3 (.L 15787 6) .E)))) (.N 16128 4 (.N 16116 35 (.N 16034 1 (.N 15955 1 (.L 15873 1) .E) (.N 16114 15 (.L 16037 1) .E)) (.N 16122 6 (.N 16120 4 (.L 16118 4) .E) (.N 16126 6 (.L 16124 3) .E))) (.N 16140 1 (.N 16134 2 (.N 16132 2 (.L 16130 3) .E) (.N 16138 1 (.L 16136 1) .E)) (.N 16146 1 (.N 16144 1 (.L 16142 1) .E) (.N 16150 1 (.L 16148 1) .E))))) (.N 16389 1 (.N 16304 1 (.N 16228 1 (.N 16210 1 (.N 16204 2 (.L 16198 1) .E) (.N 16222 1 (.L 16216 1) .E)) (.N 16286 2 (.N 16280 1 (.L 16234 1) .E) (.N 16298 1 (.L 16292 1) .E))) (.N 16371 1 (.N 16362 1 (.N 16316 1 (.L 16310 1) .E) (.N 16368 2 (.L 16365 1) .E)) (.N 16380 1 (.N 16377 2 (.L 16374 1) .E) (.N 16386 1 (.L 16383 1) .E)))) (.N 16786 3 (.N 16774 8 (.N 16398 1 (.N 16395 1 (.L 16392 1) .E) (.N 16772 11 (.L 16770 24) .E)) (.N 16780 5 (.N 16778 5 (.L 16776 49) .E) (.N 16784 10 (.L 16782 7) .E))) (.N 16798 1 (.N 16792 1 (.N 16790 6 (.L 16788 8) .E) (.N 16796 1 (.L 16794 1) .E)) (.N 16860 2 (.N 16854 1 (.L 16804 1) .E) (.L 16866 1)))))))

private def s81Tree_p6 : RankBst :=
  (.N 18023 1 (.N 17297 1 (.N 17113 1 (.N 17033 2 (.N 16960 1 (.N 16942 2 (.N 16936 1 (.L 16878 1) .E) (.N 16954 1 (.L 16948 1) .E)) (.N 17024 2 (.N 17021 1 (.L 17018 1) .E) (.N 17030 1 (.L 17027 1) .E))) (.N 17101 5 (.N 17042 1 (.N 17039 1 (.L 17036 1) .E) (.N 17099 15 (.L 17045 1) .E)) (.N 17107 4 (.N 17105 8 (.L 17103 4) .E) (.N 17111 3 (.L 17109 3) .E)))) (.N 17137 1 (.N 17125 1 (.N 17119 1 (.N 17117 1 (.L 17115 1) .E) (.N 17123 1 (.L 17121 1) .E)) (.N 17131 1 (.N 17129 1 (.L 17127 1) .E) (.N 17135 1 (.L 17133 1) .E))) (.N 17215 1 (.N 17197 1 (.N 17191 1 (.L 17185 1) .E) (.N 17209 1 (.L 17203 1) .E)) (.N 17279 1 (.N 17273 1 (.L 17267 1) .E) (.N 17291 1 (.L 17285 1) .E))))) (.N 17775 10 (.N 17379 1 (.N 17361 1 (.N 17352 2 (.N 17349 1 (.L 17346 1) .E) (.N 17358 1 (.L 17355 1) .E)) (.N 17370 1 (.N 17367 1 (.L 17364 1) .E) (.N 17376 1 (.L 17373 1) .E))) (.N 17763 8 (.N 17757 10 (.N 17755 29 (.L 17382 1) .E) (.N 17761 16 (.L 17759 13) .E)) (.N 17769 4 (.N 17767 6 (.L 17765 4) .E) (.N 17773 9 (.L 17771 3) .E)))) (.N 17929 1 (.N 17841 1 (.N 17781 5 (.N 17779 8 (.L 17777 3) .E) (.N 17787 1 (.L 17783 3) .E)) (.N 17859 1 (.N 17853 2 (.L 17847 1) .E) (.N 17923 1 (.L 17865 1) .E))) (.N 18008 2 (.N 17947 1 (.N 17941 1 (.L 17935 2) .E) (.N 18005 1 (.L 18002 1) .E)) (.N 18017 2 (.N 18014 1 (.L 18011 1) .E) (.L 18020 1)))))) (.N 19159 1 (.N 18742 2 (.N 18172 1 (.N 18088 9 (.N 18082 12 (.N 18029 1 (.L 18026 3) .E) (.N 18086 3 (.L 18084 8) .E)) (.N 18094 2 (.N 18092 2 (.L 18090 2) .E) (.N 18166 1 (.L 18096 1) .E))) (.N 18333 1 (.N 18254 1 (.N 18248 1 (.L 18178 1) .E) (.N 18330 1 (.L 18260 1) .E)) (.N 18342 1 (.N 18339 1 (.L 18336 1) .E) (.N 18740 2 (.L 18738 14) .E)))) (.N 19085 8 (.N 19073 12 (.N 19067 19 (.N 18752 1 (.L 18744 1) .E) (.N 19071 6 (.L 19069 12) .E)) (.N 19079 6 (.N 19077 9 (.L 19075 6) .E) (.N 19083 4 (.L 19081 3) .E))) (.N 19097 2 (.N 19091 2 (.N 19089 2 (.L 19087 3) .E) (.N 19095 2 (.L 19093 2) .E)) (.N 19103 2 (.N 19101 2 (.L 19099 3) .E) (.N 19153 1 (.L 19105 2) .E))))) (.N 19723 7 (.N 19317 1 (.N 19241 1 (.N 19177 1 (.N 19171 1 (.L 19165 2) .E) (.N 19235 1 (.L 19183 2) .E)) (.N 19259 1 (.N 19253 1 (.L 19247 2) .E) (.N 19314 1 (.L 19265 2) .E))) (.N 19335 1 (.N 19326 1 (.N 19323 1 (.L 19320 2) .E) (.N 19332 1 (.L 19329 2) .E)) (.N 19344 1 (.N 19341 1 (.L 19338 2) .E) (.N 19350 1 (.L 19347 2) .E)))) (.N 19747 1 (.N 19735 2 (.N 19729 1 (.N 19727 12 (.L 19725 3) .E) (.N 19733 1 (.L 19731 1) .E)) (.N 19741 1 (.N 19739 1 (.L 19737 1) .E) (.N 19745 1 (.L 19743 1) .E))) (.N 19827 1 (.N 19809 1 (.N 19751 1 (.L 19749 1) .E) (.N 19821 1 (.L 19815 1) .E)) (.N 19897 1 (.N 19891 1 (.L 19833 1) .E) (.L 19903 1)))))))

private def s81Tree_p7 : RankBst :=
  (.N 21039 1 (.N 20304 2 (.N 20074 4 (.N 20050 21 (.N 19982 1 (.N 19973 1 (.N 19970 1 (.L 19915 1) .E) (.N 19979 1 (.L 19976 1) .E)) (.N 19991 1 (.N 19988 1 (.L 19985 1) .E) (.N 19997 1 (.L 19994 1) .E))) (.N 20062 8 (.N 20056 14 (.N 20054 38 (.L 20052 30) .E) (.N 20060 45 (.L 20058 14) .E)) (.N 20068 5 (.N 20066 9 (.L 20064 9) .E) (.N 20072 6 (.L 20070 7) .E)))) (.N 20158 3 (.N 20086 3 (.N 20080 3 (.N 20078 14 (.L 20076 4) .E) (.N 20084 8 (.L 20082 11) .E)) (.N 20140 2 (.N 20134 1 (.L 20088 9) .E) (.N 20152 1 (.L 20146 1) .E))) (.N 20234 1 (.N 20216 1 (.N 20170 1 (.L 20164 1) .E) (.N 20228 1 (.L 20222 2) .E)) (.N 20252 1 (.N 20246 1 (.L 20240 3) .E) (.N 20301 1 (.L 20298 1) .E))))) (.N 20732 3 (.N 20708 6 (.N 20322 3 (.N 20313 2 (.N 20310 1 (.L 20307 1) .E) (.N 20319 1 (.L 20316 1) .E)) (.N 20331 2 (.N 20328 1 (.L 20325 1) .E) (.N 20706 26 (.L 20334 1) .E))) (.N 20720 3 (.N 20714 3 (.N 20712 7 (.L 20710 15) .E) (.N 20718 4 (.L 20716 6) .E)) (.N 20726 3 (.N 20724 5 (.L 20722 7) .E) (.N 20730 7 (.L 20728 4) .E)))) (.N 20954 1 (.N 20814 3 (.N 20796 2 (.N 20790 1 (.L 20734 3) .E) (.N 20808 1 (.L 20802 1) .E)) (.N 20884 1 (.N 20878 2 (.L 20872 1) .E) (.N 20896 3 (.L 20890 1) .E))) (.N 20972 1 (.N 20963 1 (.N 20960 2 (.L 20957 1) .E) (.N 20969 2 (.L 20966 1) .E)) (.N 20981 1 (.N 20978 3 (.L 20975 1) .E) (.N 21037 1 (.L 21035 3) .E)))))) (.N 22278 1 (.N 22046 5 (.N 22022 10 (.N 21691 1 (.N 21045 1 (.N 21043 1 (.L 21041 1) .E) (.N 21063 1 (.L 21047 1) .E)) (.N 21719 1 (.N 21695 1 (.L 21693 1) .E) (.N 22020 20 (.L 22018 21) .E))) (.N 22034 11 (.N 22028 22 (.N 22026 7 (.L 22024 32) .E) (.N 22032 7 (.L 22030 42) .E)) (.N 22040 5 (.N 22038 7 (.L 22036 13) .E) (.N 22044 5 (.L 22042 47) .E)))) (.N 22138 1 (.N 22102 1 (.N 22052 7 (.N 22050 4 (.L 22048 6) .E) (.N 22056 3 (.L 22054 5) .E)) (.N 22120 1 (.N 22114 1 (.L 22108 2) .E) (.N 22132 1 (.L 22126 3) .E))) (.N 22214 1 (.N 22196 1 (.N 22190 2 (.L 22184 1) .E) (.N 22208 3 (.L 22202 1) .E)) (.N 22269 1 (.N 22266 1 (.L 22220 1) .E) (.N 22275 1 (.L 22272 2) .E))))) (.N 22758 1 (.N 22680 3 (.N 22296 1 (.N 22287 1 (.N 22284 1 (.L 22281 2) .E) (.N 22293 1 (.L 22290 3) .E)) (.N 22674 11 (.N 22302 1 (.L 22299 2) .E) (.N 22678 50 (.L 22676 19) .E))) (.N 22692 2 (.N 22686 3 (.N 22684 11 (.L 22682 4) .E) (.N 22690 2 (.L 22688 5) .E)) (.N 22698 1 (.N 22696 1 (.L 22694 2) .E) (.N 22702 1 (.L 22700 1) .E)))) (.N 22928 1 (.N 22846 1 (.N 22776 1 (.N 22770 1 (.L 22764 1) .E) (.N 22840 1 (.L 22782 1) .E)) (.N 22864 1 (.N 22858 1 (.L 22852 1) .E) (.N 22925 1 (.L 22922 1) .E))) (.N 22946 1 (.N 22937 1 (.N 22934 1 (.L 22931 1) .E) (.N 22943 1 (.L 22940 1) .E)) (.N 23005 5 (.N 23003 8 (.L 22949 1) .E) (.L 23007 4)))))))

private def s81Tree_p8 : RankBst :=
  (.N 25145 1 (.N 23671 1 (.N 23177 1 (.N 23033 2 (.N 23021 2 (.N 23015 2 (.N 23013 2 (.L 23011 3) .E) (.N 23019 2 (.L 23017 2) .E)) (.N 23027 2 (.N 23025 2 (.L 23023 2) .E) (.N 23031 2 (.L 23029 2) .E))) (.N 23095 1 (.N 23039 2 (.N 23037 2 (.L 23035 2) .E) (.N 23089 1 (.L 23041 2) .E)) (.N 23113 1 (.N 23107 1 (.L 23101 2) .E) (.N 23171 1 (.L 23119 2) .E)))) (.N 23271 1 (.N 23253 1 (.N 23195 1 (.N 23189 1 (.L 23183 2) .E) (.N 23250 1 (.L 23201 2) .E)) (.N 23262 1 (.N 23259 1 (.L 23256 2) .E) (.N 23268 1 (.L 23265 2) .E))) (.N 23659 9 (.N 23280 1 (.N 23277 1 (.L 23274 2) .E) (.N 23286 1 (.L 23283 2) .E)) (.N 23665 3 (.N 23663 4 (.L 23661 3) .E) (.N 23669 1 (.L 23667 2) .E))))) (.N 24979 2 (.N 23992 2 (.N 23683 1 (.N 23677 1 (.N 23675 1 (.L 23673 1) .E) (.N 23681 1 (.L 23679 1) .E)) (.N 23986 6 (.N 23687 1 (.L 23685 1) .E) (.N 23990 2 (.L 23988 3) .E))) (.N 24646 2 (.N 23998 1 (.N 23996 2 (.L 23994 2) .E) (.N 24644 2 (.L 24642 4) .E)) (.N 24973 3 (.N 24971 11 (.L 24648 1) .E) (.N 24977 2 (.L 24975 2) .E)))) (.N 25003 1 (.N 24991 2 (.N 24985 2 (.N 24983 2 (.L 24981 2) .E) (.N 24989 2 (.L 24987 2) .E)) (.N 24997 1 (.N 24995 1 (.L 24993 1) .E) (.N 25001 1 (.L 24999 1) .E))) (.N 25069 1 (.N 25009 1 (.N 25007 1 (.L 25005 1) .E) (.N 25063 1 (.L 25057 1) .E)) (.N 25087 1 (.N 25081 1 (.L 25075 1) .E) (.L 25139 1)))))) (.N 25984 1 (.N 25639 6 (.N 25239 1 (.N 25221 1 (.N 25163 1 (.N 25157 1 (.L 25151 1) .E) (.N 25218 1 (.L 25169 1) .E)) (.N 25230 1 (.N 25227 1 (.L 25224 1) .E) (.N 25236 1 (.L 25233 1) .E))) (.N 25627 7 (.N 25248 1 (.N 25245 1 (.L 25242 1) .E) (.N 25254 1 (.L 25251 1) .E)) (.N 25633 7 (.N 25631 5 (.L 25629 18) .E) (.N 25637 3 (.L 25635 4) .E)))) (.N 25960 6 (.N 25651 1 (.N 25645 4 (.N 25643 3 (.L 25641 16) .E) (.N 25649 1 (.L 25647 5) .E)) (.N 25954 18 (.N 25655 1 (.L 25653 1) .E) (.N 25958 11 (.L 25956 15) .E))) (.N 25972 1 (.N 25966 7 (.N 25964 3 (.L 25962 5) .E) (.N 25970 1 (.L 25968 1) .E)) (.N 25978 1 (.N 25976 1 (.L 25974 1) .E) (.N 25982 1 (.L 25980 1) .E))))) (.N 26217 1 (.N 26120 1 (.N 26044 1 (.N 25990 1 (.N 25988 1 (.L 25986 1) .E) (.N 26038 1 (.L 25992 1) .E)) (.N 26062 1 (.N 26056 1 (.L 26050 1) .E) (.N 26074 1 (.L 26068 1) .E))) (.N 26156 1 (.N 26138 1 (.N 26132 1 (.L 26126 1) .E) (.N 26150 1 (.L 26144 1) .E)) (.N 26208 1 (.N 26205 1 (.L 26202 1) .E) (.N 26214 1 (.L 26211 1) .E)))) (.N 26618 4 (.N 26235 1 (.N 26226 1 (.N 26223 1 (.L 26220 1) .E) (.N 26232 1 (.L 26229 1) .E)) (.N 26612 37 (.N 26610 23 (.L 26238 1) .E) (.N 26616 6 (.L 26614 33) .E))) (.N 26630 4 (.N 26624 5 (.N 26622 14 (.L 26620 8) .E) (.N 26628 13 (.L 26626 6) .E)) (.N 26636 3 (.N 26634 7 (.L 26632 7) .E) (.L 26638 4)))))))

private def s81Tree : RankBst :=
  (.N 13905 1 (.N 7925 2 (.N 4508 1 s81Tree_p1 s81Tree_p2) (.N 10892 1 s81Tree_p3 s81Tree_p4)) (.N 19909 1 (.N 16872 1 s81Tree_p5 s81Tree_p6) (.N 23009 5 s81Tree_p7 s81Tree_p8)))


-- === Balanced Ternary (`B = 3`, `s_{BT} ≤ 5`, `C = 4`, `v ≤ 4`, `665` BST nodes, `max = 25`) ===

private def bt3Ups (v : ℕ) : SBUpBst × SBUpBst :=
  match v with
  | 1 => (bt3UpReg1, bt3UpTop1)
  | 2 => (bt3UpReg2, bt3UpTop2)
  | 3 => (bt3UpReg3, bt3UpTop3)
  | _ => (bt3UpReg4, bt3UpTop4)

private theorem bt3_max_ok : bt3Tree.maxLe 25 = true := rfl
private theorem bt3_up1_ok : sbAllBwdUpOkNat 3 5 4 2 bt3UpReg1 bt3UpTop1 = true := rfl
private theorem bt3_up2_ok : sbAllBwdUpOkNat 3 5 4 4 bt3UpReg2 bt3UpTop2 = true := rfl
private theorem bt3_up3_ok : sbAllBwdUpOkNat 3 5 4 8 bt3UpReg3 bt3UpTop3 = true := rfl
private theorem bt3_up4_ok : sbAllBwdUpOkNat 3 5 4 16 bt3UpReg4 bt3UpTop4 = true := rfl

private theorem bt3_bots_m1 : checkBwdBotRowNat 3 5 4 4 bt3Tree bt3Ups 1 true 1 = true := rfl
private theorem bt3_bots_p1 : checkBwdBotRowNat 3 5 4 4 bt3Tree bt3Ups 3 false 1 = true := rfl

private theorem sbCheckCop3Enc_3_eq (p : ℕ → Bool → ℕ → Bool) :
    sbCheckCop3Enc 3 p = (p 1 true 1 && p 3 false 1 && true) := rfl

private theorem bt3_bots_ok :
    sbCheckCop3Enc 3 (checkBwdBotRowNat 3 5 4 4 bt3Tree bt3Ups) = true := by
  rw [sbCheckCop3Enc_3_eq, bt3_bots_m1, bt3_bots_p1]; rfl

/-- **Balanced Ternary (`B = 3`, `s_{BT}(x) ≤ 5`, `v_j ≤ 4`) Global All-Orbit Escape (`≤ 27` Odd Steps,
ZERO `2^{71}`, ZERO Baker, ZERO Sieves)**:
NO odd `3x + 1` orbit stays in `{x > 1 : s_{BT}(x) ≤ 5 ∧ v₂(3x+1) ≤ 4}` for `27` consecutive odd steps! -/
theorem balanced_ternary_weight_le_five_v_le_four_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 27,
      syracuseIter i x = 1 ∨
      (1 ≤ i ∧ 6 ≤ sWeight 3 (syracuseIter i x : ℤ)) ∨
      (1 ≤ i ∧ 5 ≤ syracuseVal (syracuseIter i x)) := by
  refine sb_bwd_escape_of_step (B := 3) (C := 4) (W := 5) (Vmax := 4) (M := 25)
    (by decide) (by decide) (by decide) bt3_max_ok ?_ hodd hgt
  refine checkBwdBotNat_sound (b := 1) rfl (by decide) (by decide) (by decide) (by decide) ?_ bt3_bots_ok
  intro v hv1 hv4
  match v, hv1, hv4 with
  | 1, _, _ => exact bt3_up1_ok
  | 2, _, _ => exact bt3_up2_ok
  | 3, _, _ => exact bt3_up3_ok
  | 4, _, _ => exact bt3_up4_ok

theorem balanced_ternary_all_K_cycle_max_weight_ge_six_or_v_ge_five {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    (∃ j < K, 6 ≤ sWeight 3 (syracuseIter j n₀ : ℤ)) ∨
    (∃ j < K, 5 ≤ syracuseVal (syracuseIter j n₀)) :=
  all_K_cycle_of_bwd_escape (B := 3) (W := 5) (Vmax := 4) (M := 25)
    (fun _ h1 h2 => balanced_ternary_weight_le_five_v_le_four_global_all_orbit_escape h1 h2)
    hodd hgt hK hcyc

-- === Signed Base-9 (`B = 9`, `s_{S9} ≤ 3`, `C = 4`, `v ≤ 6`, `283` BST nodes, `max = 17`) ===

private def s9Ups (v : ℕ) : SBUpBst × SBUpBst :=
  match v with
  | 1 => (s9UpReg1, s9UpTop1)
  | 2 => (s9UpReg2, s9UpTop2)
  | 3 => (s9UpReg3, s9UpTop3)
  | 4 => (s9UpReg4, s9UpTop4)
  | 5 => (s9UpReg5, s9UpTop5)
  | _ => (s9UpReg6, s9UpTop6)

private theorem s9_ups_ok :
    s9Tree.maxLe 17 = true ∧
    sbAllBwdUpOkNat 9 3 4 6 s9UpReg1 s9UpTop1 = true ∧
    sbAllBwdUpOkNat 9 3 4 12 s9UpReg2 s9UpTop2 = true ∧
    sbAllBwdUpOkNat 9 3 4 24 s9UpReg3 s9UpTop3 = true ∧
    sbAllBwdUpOkNat 9 3 4 48 s9UpReg4 s9UpTop4 = true ∧
    sbAllBwdUpOkNat 9 3 4 96 s9UpReg5 s9UpTop5 = true ∧
    sbAllBwdUpOkNat 9 3 4 192 s9UpReg6 s9UpTop6 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem s9_bots_ok :
    sbCheckCop3Enc 9 (checkBwdBotRowNat 9 3 4 6 s9Tree s9Ups) = true := rfl

/-- **Signed Base-`9` (`B = 9`, `s_{S9}(x) ≤ 3`, `v_j ≤ 6`) Global All-Orbit Escape (`≤ 19` Odd Steps)**! -/
theorem signed_base9_weight_le_three_v_le_six_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 19,
      syracuseIter i x = 1 ∨
      (1 ≤ i ∧ 4 ≤ sWeight 9 (syracuseIter i x : ℤ)) ∨
      (1 ≤ i ∧ 7 ≤ syracuseVal (syracuseIter i x)) := by
  refine sb_bwd_escape_of_step (B := 9) (C := 4) (W := 3) (Vmax := 6) (M := 17)
    (by decide) (by decide) (by decide) s9_ups_ok.1 ?_ hodd hgt
  refine checkBwdBotNat_sound (b := 2) rfl (by decide) (by decide) (by decide) (by decide) ?_ s9_bots_ok
  intro v hv1 hv6
  match v, hv1, hv6 with
  | 1, _, _ => exact s9_ups_ok.2.1
  | 2, _, _ => exact s9_ups_ok.2.2.1
  | 3, _, _ => exact s9_ups_ok.2.2.2.1
  | 4, _, _ => exact s9_ups_ok.2.2.2.2.1
  | 5, _, _ => exact s9_ups_ok.2.2.2.2.2.1
  | 6, _, _ => exact s9_ups_ok.2.2.2.2.2.2

theorem signed_base9_all_K_cycle_max_weight_ge_four_or_v_ge_seven {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    (∃ j < K, 4 ≤ sWeight 9 (syracuseIter j n₀ : ℤ)) ∨
    (∃ j < K, 7 ≤ syracuseVal (syracuseIter j n₀)) :=
  all_K_cycle_of_bwd_escape (B := 9) (W := 3) (Vmax := 6) (M := 17)
    (fun _ h1 h2 => signed_base9_weight_le_three_v_le_six_global_all_orbit_escape h1 h2)
    hodd hgt hK hcyc

-- === Signed Base-27 & Base-81 (`W = 2, C = 4, v ≤ 8`, Fast Direct Row Certs) ===

private theorem s27_cert_ok :
    s27Tree.maxLe 17 = true ∧
    sbCheckCop3Enc 27 (checkBwdTwoRowNat 27 3 4 8 s27Tree) = true :=
  ⟨rfl, rfl⟩

/-- **Signed Base-`27` (`B = 27`, `s_{S27}(x) ≤ 2`, `v_j ≤ 8`) Global All-Orbit Escape (`≤ 19` Odd Steps)**! -/
theorem signed_base27_weight_le_two_v_le_eight_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 19,
      syracuseIter i x = 1 ∨
      (1 ≤ i ∧ 3 ≤ sWeight 27 (syracuseIter i x : ℤ)) ∨
      (1 ≤ i ∧ 9 ≤ syracuseVal (syracuseIter i x)) :=
  sb_bwd_escape_of_step (B := 27) (C := 4) (W := 2) (Vmax := 8) (M := 17)
    (by decide) (by decide) (by decide) s27_cert_ok.1
    (checkBwdTwoNat_sound (b := 3) rfl (by decide) (by decide) (by decide) s27_cert_ok.2) hodd hgt

theorem signed_base27_all_K_cycle_max_weight_ge_three_or_v_ge_nine {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    (∃ j < K, 3 ≤ sWeight 27 (syracuseIter j n₀ : ℤ)) ∨
    (∃ j < K, 9 ≤ syracuseVal (syracuseIter j n₀)) :=
  all_K_cycle_of_bwd_escape (B := 27) (W := 2) (Vmax := 8) (M := 17)
    (fun _ h1 h2 => signed_base27_weight_le_two_v_le_eight_global_all_orbit_escape h1 h2)
    hodd hgt hK hcyc

private theorem s81_max_ok : s81Tree.maxLe 56 = true := rfl

private theorem s81_rows_0 :
    checkRange 1 10 (fun k => if k % 3 == 0 then true else
      checkBwdTwoRowNat 81 4 4 8 s81Tree (41 - k) true k &&
      checkBwdTwoRowNat 81 4 4 8 s81Tree (41 + k) false k) = true := rfl
private theorem s81_rows_1 :
    checkRange 11 20 (fun k => if k % 3 == 0 then true else
      checkBwdTwoRowNat 81 4 4 8 s81Tree (41 - k) true k &&
      checkBwdTwoRowNat 81 4 4 8 s81Tree (41 + k) false k) = true := rfl
private theorem s81_rows_2 :
    checkRange 21 30 (fun k => if k % 3 == 0 then true else
      checkBwdTwoRowNat 81 4 4 8 s81Tree (41 - k) true k &&
      checkBwdTwoRowNat 81 4 4 8 s81Tree (41 + k) false k) = true := rfl
private theorem s81_rows_3 :
    checkRange 31 40 (fun k => if k % 3 == 0 then true else
      checkBwdTwoRowNat 81 4 4 8 s81Tree (41 - k) true k &&
      checkBwdTwoRowNat 81 4 4 8 s81Tree (41 + k) false k) = true := rfl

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

private theorem s81_rows_ok :
    sbCheckCop3Enc 81 (checkBwdTwoRowNat 81 4 4 8 s81Tree) = true := by
  unfold sbCheckCop3Enc; dsimp only
  refine checkRange_of_forall fun k hlo hhi => ?_
  by_cases h1 : k ≤ 10
  · exact checkRange_sound s81_rows_0 (by omega) h1
  · by_cases h2 : k ≤ 20
    · exact checkRange_sound s81_rows_1 (by omega) h2
    · by_cases h3 : k ≤ 30
      · exact checkRange_sound s81_rows_2 (by omega) h3
      · exact checkRange_sound s81_rows_3 (by omega) (by omega)

/-- **Signed Base-`81` (`B = 81`, `s_{S81}(x) ≤ 2`, `v_j ≤ 8`) Global All-Orbit Escape (`≤ 58` Odd Steps)**! -/
theorem signed_base81_weight_le_two_v_le_eight_global_all_orbit_escape {x : ℕ}
    (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 58,
      syracuseIter i x = 1 ∨
      (1 ≤ i ∧ 3 ≤ sWeight 81 (syracuseIter i x : ℤ)) ∨
      (1 ≤ i ∧ 9 ≤ syracuseVal (syracuseIter i x)) :=
  sb_bwd_escape_of_step (B := 81) (C := 4) (W := 2) (Vmax := 8) (M := 56)
    (by decide) (by decide) (by decide) s81_max_ok
    (checkBwdTwoNat_sound (b := 4) rfl (by decide) (by decide) (by decide) s81_rows_ok) hodd hgt

theorem signed_base81_all_K_cycle_max_weight_ge_three_or_v_ge_nine {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    (∃ j < K, 3 ≤ sWeight 81 (syracuseIter j n₀ : ℤ)) ∨
    (∃ j < K, 9 ≤ syracuseVal (syracuseIter j n₀)) :=
  all_K_cycle_of_bwd_escape (B := 81) (W := 2) (Vmax := 8) (M := 56)
    (fun _ h1 h2 => signed_base81_weight_le_two_v_le_eight_global_all_orbit_escape h1 h2)
    hodd hgt hK hcyc

end BackwardSignedBaseThreePowBWorldRecords

/-! ## §5. Mandatory Double Brutal Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone -/

section DoubleFalsificationAndCapstone

/-- `3x - 1` Syracuse odd step `stripTwos (3 * n - 1)`. -/
def syracuseMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)

/-- `3x - 1` `2`-adic valuation `twoVal (3 * n - 1)`. -/
def syracuseMinusVal (n : ℕ) : ℕ := twoVal (3 * n - 1)

/-- **Mandatory Falsification 1 (`3x - 1` Sign-Specificity Across ALL FOUR Backward Signed Base-`3^b` Theorems)**:
BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` satisfy `v_j ∈ {1, 2} ≤ 4`
AND simultaneously satisfy `s_{BT} ≤ 5`, `s_{S9} ≤ 3`, `s_{S27} ≤ 2`, `s_{S81} ≤ 2` (with `{17..91}`
tightly attaining `s_{BT} = 5` at `41, 61`, `s_{S9} = 3` at `91`, `s_{S81} = 2` at `91`!), confirming
every one of our four `3x + 1` backward signed-digit strict-DAGs strictly relies on the `+1` sign! -/
theorem falsification_three_x_minus_one_all_four_signed_base3powb_dags_break :
    (syracuseMinusStep 5 = 7 ∧ syracuseMinusStep 7 = 5 ∧
      ([5, 7].all fun n =>
        syracuseMinusVal n ≤ 4 && sWeight 3 (n : ℤ) ≤ 5 && sWeight 9 (n : ℤ) ≤ 3 &&
        sWeight 27 (n : ℤ) ≤ 2 && sWeight 81 (n : ℤ) ≤ 2) = true) ∧
    (syracuseMinusStep 17 = 25 ∧ syracuseMinusStep 25 = 37 ∧ syracuseMinusStep 37 = 55 ∧
      syracuseMinusStep 55 = 41 ∧ syracuseMinusStep 41 = 61 ∧ syracuseMinusStep 61 = 91 ∧
      syracuseMinusStep 91 = 17 ∧
      ([17, 25, 37, 55, 41, 61, 91].all fun n =>
        syracuseMinusVal n ≤ 4 && sWeight 3 (n : ℤ) ≤ 5 && sWeight 9 (n : ℤ) ≤ 3 &&
        sWeight 27 (n : ℤ) ≤ 2 && sWeight 81 (n : ℤ) ≤ 2) = true) := by
  decide

/-- **Mandatory Falsification 2 (`ℤ_{(2)}` Rational `3x + 1` Integrality Separation)**:
Explicit primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` (`K = 2, D = 7, v ∈ {1, 3} ≤ 4`)
and `283/13 → ... → 283/13` (`K = 5, D = 13, v ∈ {1, 2} ≤ 4`) confirm that `ℕ`-integrality (finite signed
base-`3^b` expansions) is strictly load-bearing! -/
theorem falsification_z2_integrality_separation_wave15 :
    (2 ^ 4 - 3 ^ 2 = 7 ∧ Nat.gcd 5 7 = 1 ∧ ¬ (7 ∣ 5) ∧
      3 * 5 + 7 = 2 ^ 1 * 11 ∧ 3 * 11 + 7 = 2 ^ 3 * 5) ∧
    (2 ^ 8 - 3 ^ 5 = 13 ∧ Nat.gcd 283 13 = 1 ∧ ¬ (13 ∣ 283) ∧
      3 * 283 + 13 = 2 ^ 1 * 431 ∧ 3 * 431 + 13 = 2 ^ 1 * 653 ∧
      3 * 653 + 13 = 2 ^ 2 * 493 ∧ 3 * 493 + 13 = 2 ^ 2 * 373 ∧
      3 * 373 + 13 = 2 ^ 2 * 283) := by
  decide

/-- **Phase 25 Pillar 2 Wave 15 Master Capstone**:
Unconditional ALL-`K` (`∀ K ≥ 1`, ZERO `2^{71}`, ZERO Baker, ZERO Sieves, ZERO PNT) FOUR-fold backward
global all-orbit escape & nontrivial cycle rigidity across Balanced Ternary (`s_{BT} ≥ 6` on `v ≤ 4`),
Signed Base-`9` (`s_{S9} ≥ 4` on `v ≤ 6`), Signed Base-`27` (`s_{S27} ≥ 3` on `v ≤ 8`), and
Signed Base-`81` (`s_{S81} ≥ 3` on `v ≤ 8`)! -/
theorem universal_backward_signed_base3powb_strict_dag_escape_master :
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 27, syracuseIter i x = 1 ∨
      (1 ≤ i ∧ 6 ≤ sWeight 3 (syracuseIter i x : ℤ)) ∨ (1 ≤ i ∧ 5 ≤ syracuseVal (syracuseIter i x))) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 19, syracuseIter i x = 1 ∨
      (1 ≤ i ∧ 4 ≤ sWeight 9 (syracuseIter i x : ℤ)) ∨ (1 ≤ i ∧ 7 ≤ syracuseVal (syracuseIter i x))) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 19, syracuseIter i x = 1 ∨
      (1 ≤ i ∧ 3 ≤ sWeight 27 (syracuseIter i x : ℤ)) ∨ (1 ≤ i ∧ 9 ≤ syracuseVal (syracuseIter i x))) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 58, syracuseIter i x = 1 ∨
      (1 ≤ i ∧ 3 ≤ sWeight 81 (syracuseIter i x : ℤ)) ∨ (1 ≤ i ∧ 9 ≤ syracuseVal (syracuseIter i x))) ∧
    (∀ K n₀, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      ((∃ j < K, 6 ≤ sWeight 3 (syracuseIter j n₀ : ℤ)) ∨ (∃ j < K, 5 ≤ syracuseVal (syracuseIter j n₀))) ∧
      ((∃ j < K, 4 ≤ sWeight 9 (syracuseIter j n₀ : ℤ)) ∨ (∃ j < K, 7 ≤ syracuseVal (syracuseIter j n₀))) ∧
      ((∃ j < K, 3 ≤ sWeight 27 (syracuseIter j n₀ : ℤ)) ∨ (∃ j < K, 9 ≤ syracuseVal (syracuseIter j n₀))) ∧
      ((∃ j < K, 3 ≤ sWeight 81 (syracuseIter j n₀ : ℤ)) ∨ (∃ j < K, 9 ≤ syracuseVal (syracuseIter j n₀)))) :=
  ⟨fun _ h1 h2 => balanced_ternary_weight_le_five_v_le_four_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => signed_base9_weight_le_three_v_le_six_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => signed_base27_weight_le_two_v_le_eight_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => signed_base81_weight_le_two_v_le_eight_global_all_orbit_escape h1 h2,
   fun _ _ h1 h2 hK hcyc =>
     ⟨balanced_ternary_all_K_cycle_max_weight_ge_six_or_v_ge_five h1 h2 hK hcyc,
      signed_base9_all_K_cycle_max_weight_ge_four_or_v_ge_seven h1 h2 hK hcyc,
      signed_base27_all_K_cycle_max_weight_ge_three_or_v_ge_nine h1 h2 hK hcyc,
      signed_base81_all_K_cycle_max_weight_ge_three_or_v_ge_nine h1 h2 hK hcyc⟩⟩

end DoubleFalsificationAndCapstone

end UniversalBackwardSignedBaseThreePowBStrictDAG

end
