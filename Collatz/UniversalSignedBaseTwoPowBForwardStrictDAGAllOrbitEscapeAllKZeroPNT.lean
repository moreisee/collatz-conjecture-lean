module

public import Collatz.Basic
public import Collatz.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Phase 25 Pillar 2 Wave 14A: Universal Forward Signed Base-`2^b` Multi-Chunk (`s_{S4} ≤ 5`, `s_{S8} ≤ 4`, `s_{S16} ≤ 3`) Carry-Isolation Strict-DAG Global All-Orbit Escape Theorems (ALL `K ≥ 1`, ARBITRARY `v_j ≥ 1`, ZERO `2^{71}`, ZERO Baker, ZERO Sieves, ZERO PNT)

Pure-theory global ALL-`K` (`∀ K ≥ 1`, ARBITRARY `v_j ≥ 1`, ZERO `v` cap!) cycle & all-orbit escape
obstructions for `3x + 1` depending ONLY on committed `Collatz.Basic` and `Collatz.Core` (ZERO valley
sieves, ZERO `2^{71}` cutoff, ZERO Baker/Rhin/PNT, ZERO option overrides), via ONE Unified Centered
Signed-Digit Multi-Chunk Carry-Isolation Engine over `ℤ` (`d ∈ (-B/2, B/2]`, `B = 2^b ≥ 4`, uniform cap
`C = 3`!) paired with a 100% pure-`ℕ` GMP sign-magnitude single-pass & weight-pruned BST evaluator:

1. **§0–§2. Universal Centered Signed Base-`B` (`B ≥ 3`) Carry/Borrow-Free Isolation Over `ℤ`**:
   - Canonical centered signed base-`B` digits `sdig B x ∈ (-(B/2), B/2]` (`B` even) / `[-(B/2), B/2]` (`B` odd)
     and quotient `squot B x` with exact `x = sdig B x + B * squot B x` and strict `natAbs` termination.
   - **Universal Sign-Free Carry/Borrow Isolation Theorem (`s_isolation`)**: for EVERY `B ≥ 3`, EVERY `k`,
     and EVERY `u, z : ℤ` of ANY sign with `u ≠ 0`, `z ≠ 0`, `sTop B u < k`:
     `sWeight B (u + B^k * z) = sWeight B u + sWeight B z`, `sVal B (u + B^k * z) = sVal B u`,
     `sTop B (u + B^k * z) = k + sTop B z`, with exact canonical gap concatenation.
   - **Universal Forward `B = 2^b` (`∀ b ≥ 2`, `C ≥ 3`) Multi-Chunk Isolation (`sb_syr_carry_isolation` &
     `sb_shifted_mul3_carry_isolation`)**: proved ONCE for ALL `b ≥ 2` at uniform cap `C = 3`, handling
     positive AND negative intermediate chunks uniformly (`3 * A + 1 ≠ 0` always since `≡ 1 (mod 3)`!).

2. **§3–§4. THREE Multi-Chunk Signed Base-`2^b` Global All-Orbit Escape & ALL-`K` Cycle World Records
   (Surpassing `[JO2B]` `s_{S4} ≤ 4` & `[JP2B]` `s_{S8} ≤ 3` by a Full Weight Level, Simultaneously Killing
   Infinite `s₂ → ∞`, Infinite `z₂ → ∞`, and Arbitrary Mixed-Sign `±(2^b)^a` Patterns!)**:
   - **Signed Base-`4` (`s_{S4} ≤ 5`)**: `1,572` BST nodes, `max 38` ⇒ escape in `≤ 39` odd steps & `max_j s_{S4} ≥ 6`!
   - **Signed Base-`8` (`s_{S8} ≤ 4`)**: `3,688` BST nodes, `max 65` ⇒ escape in `≤ 66` odd steps & `max_j s_{S8} ≥ 5`!
   - **Signed Base-`16` (`s_{S16} ≤ 3`)**: `2,210` BST nodes, `max 42` ⇒ escape in `≤ 43` odd steps & `max_j s_{S16} ≥ 4`!

3. **§5. Mandatory Double Brutal Falsification (`3x - 1` `{5, 7}` & `{17..91}` + `ℤ_{(2)}`) & Master Capstone**:
   - BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` simultaneously satisfy
     `s_{S4} ≤ 4 (≤ 5)`, `s_{S8} ≤ 3 (≤ 4)`, `s_{S16} ≤ 2 (≤ 3)`, breaking ALL THREE `3x + 1` bounds!
   - Primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` (`D = 7`) and `283/13` (`D = 13`)
     confirm `ℕ`-integrality is strictly necessary!
-/

@[expose] public section

namespace UniversalSignedBaseTwoPowBForwardStrictDAG

/-! ## §0. Compact Rank BST, Range Checker, & Centered Signed Base-`B` Primitives Over `ℤ` -/

section SignedBasePrimitives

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
    simp only [RankBst.get]
    split_ifs <;> omega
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
lies in `(-(B/2), B/2]` for even `B` and `[-(B/2), B/2]` for odd `B`. -/
def sdig (B : ℕ) (x : ℤ) : ℤ :=
  let r := x % (B : ℤ)
  if ((B / 2 : ℕ) : ℤ) < r then r - (B : ℤ) else r

/-- Canonical centered signed base-`B` quotient of `x : ℤ`, satisfying `x = sdig B x + B * squot B x`. -/
def squot (B : ℕ) (x : ℤ) : ℤ :=
  let r := x % (B : ℤ)
  let q := x / (B : ℤ)
  if ((B / 2 : ℕ) : ℤ) < r then q + 1 else q

theorem sdig_zero (B : ℕ) : sdig B 0 = 0 := by
  unfold sdig; dsimp only; rw [Int.zero_emod]; split_ifs <;> omega

theorem squot_zero (B : ℕ) : squot B 0 = 0 := by
  unfold squot; dsimp only; rw [Int.zero_emod, Int.zero_ediv]; split_ifs <;> omega

theorem sdig_add_mul_squot (B : ℕ) (x : ℤ) : sdig B x + (B : ℤ) * squot B x = x := by
  unfold sdig squot; dsimp only
  have h := Int.mul_ediv_add_emod x (B : ℤ)
  split_ifs <;> linarith

theorem sdig_bounds {B : ℕ} (hB : 3 ≤ B) (x : ℤ) :
    -((B / 2 : ℕ) : ℤ) ≤ sdig B x ∧ sdig B x ≤ ((B / 2 : ℕ) : ℤ) := by
  unfold sdig; dsimp only
  have hBpos : (0 : ℤ) < (B : ℤ) := by omega
  have hr0 : 0 ≤ x % (B : ℤ) := Int.emod_nonneg x (by omega)
  have hrB : x % (B : ℤ) < (B : ℤ) := Int.emod_lt_of_pos x hBpos
  split_ifs <;> omega

theorem sdig_even_bounds {B : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) (x : ℤ) :
    -((B / 2 : ℕ) : ℤ) < sdig B x ∧ sdig B x ≤ ((B / 2 : ℕ) : ℤ) := by
  unfold sdig; dsimp only
  have hBpos : (0 : ℤ) < (B : ℤ) := by omega
  have hr0 : 0 ≤ x % (B : ℤ) := Int.emod_nonneg x (by omega)
  have hrB : x % (B : ℤ) < (B : ℤ) := Int.emod_lt_of_pos x hBpos
  split_ifs <;> omega

theorem sdig_natAbs_le {B : ℕ} (hB : 3 ≤ B) (x : ℤ) : (sdig B x).natAbs ≤ B / 2 := by
  obtain ⟨hlo, hhi⟩ := sdig_bounds hB x
  omega

theorem sdig_add_mul (B : ℕ) (u z : ℤ) : sdig B (u + (B : ℤ) * z) = sdig B u := by
  unfold sdig; dsimp only
  rw [Int.add_mul_emod_self_left]

theorem squot_add_mul {B : ℕ} (hB : 1 ≤ B) (u z : ℤ) :
    squot B (u + (B : ℤ) * z) = squot B u + z := by
  unfold squot; dsimp only
  rw [Int.add_mul_emod_self_left, Int.add_mul_ediv_left u z (by omega : (B : ℤ) ≠ 0)]
  split_ifs <;> ring

theorem sdig_mul (B : ℕ) (z : ℤ) : sdig B ((B : ℤ) * z) = 0 := by
  have := sdig_add_mul B 0 z
  rw [zero_add, sdig_zero] at this
  exact this

theorem squot_mul {B : ℕ} (hB : 1 ≤ B) (z : ℤ) : squot B ((B : ℤ) * z) = z := by
  have := squot_add_mul hB 0 z
  rw [zero_add, squot_zero, zero_add] at this
  exact this

theorem squot_of_sdig_eq {B : ℕ} (hB : 1 ≤ B) {d : ℤ} (hd : sdig B d = d) : squot B d = 0 := by
  have h := sdig_add_mul_squot B d
  rw [hd] at h
  have h0 : (B : ℤ) * squot B d = 0 := by linarith
  exact (mul_eq_zero.mp h0).resolve_left (by omega)

theorem sdig_idempotent (B : ℕ) (x : ℤ) : sdig B (sdig B x) = sdig B x := by
  have h := sdig_add_mul_squot B x
  have h1 := sdig_add_mul B (sdig B x) (squot B x)
  rw [h] at h1
  exact h1.symm

theorem sdig_mod_two {B : ℕ} (hev : B % 2 = 0) (x : ℤ) : sdig B x % 2 = x % 2 := by
  have h := sdig_add_mul_squot B x
  have hB2 : (B : ℤ) = 2 * ((B / 2 : ℕ) : ℤ) := by omega
  conv_rhs => rw [← h, hB2, mul_assoc]
  rw [Int.add_mul_emod_self_left]

theorem sdig_of_even_range {B : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) {d : ℤ}
    (hlo : -((B / 2 : ℕ) : ℤ) < d) (hhi : d ≤ ((B / 2 : ℕ) : ℤ)) : sdig B d = d := by
  unfold sdig; dsimp only
  by_cases h0 : 0 ≤ d
  · have hmod : d % (B : ℤ) = d := Int.emod_eq_of_lt h0 (by omega)
    rw [hmod]; split_ifs <;> omega
  · have hmod : d % (B : ℤ) = d + (B : ℤ) := by
      have h1 : (d + (B : ℤ)) % (B : ℤ) = d + (B : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : (d + (B : ℤ) * 1) % (B : ℤ) = d % (B : ℤ) := Int.add_mul_emod_self_left d (B : ℤ) 1
      rw [mul_one] at h2; linarith
    rw [hmod]; split_ifs <;> omega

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
            rw [mul_one] at h1
            rw [← h1]; exact Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmod]; split_ifs <;> omega
      rw [squot_of_sdig_eq (by omega) hd]; omega

-- === Fuel-Based Structurally Recursive Signed Base-B Weight, Top, Val, Strip, & Encode ===

/-- Structurally recursive centered signed base-`B` nonzero digit weight with fuel `f`. -/
def sWeightAux (B : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | f + 1, x =>
    if x = 0 then 0
    else (if sdig B x = 0 then 0 else 1) + sWeightAux B f (squot B x)

/-- Canonical centered signed base-`B` (`B ≥ 3`) nonzero digit weight `s_{SB}(x)`. -/
def sWeight (B : ℕ) (x : ℤ) : ℕ := sWeightAux B x.natAbs x

/-- Structurally recursive highest nonzero digit position with fuel `f`. -/
def sTopAux (B : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | f + 1, x => if squot B x = 0 then 0 else 1 + sTopAux B f (squot B x)

/-- Highest nonzero digit position in centered signed base `B` (`0` when `squot B x = 0`). -/
def sTop (B : ℕ) (x : ℤ) : ℕ := sTopAux B x.natAbs x

/-- Structurally recursive trailing zero-digit valuation with fuel `f`. -/
def sValAux (B : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | f + 1, x => if x = 0 ∨ sdig B x ≠ 0 then 0 else 1 + sValAux B f (squot B x)

/-- Number of trailing zero digits in centered signed base `B` (`v_B(x)`). -/
def sVal (B : ℕ) (x : ℤ) : ℕ := sValAux B x.natAbs x

/-- Structurally recursive trailing zero-digit stripper with fuel `f`. -/
def sStripAux (B : ℕ) : ℕ → ℤ → ℤ
  | 0, x => x
  | f + 1, x => if x = 0 ∨ sdig B x ≠ 0 then x else sStripAux B f (squot B x)

/-- Result of dividing out all trailing zero digits in centered signed base `B`. -/
def sStrip (B : ℕ) (x : ℤ) : ℤ := sStripAux B x.natAbs x

/-- Structurally recursive capped gap-digit encoder (after the lowest nonzero digit). -/
def sEncodeAux (B C : ℕ) : ℕ → ℕ → ℤ → List (ℕ × ℤ)
  | 0, _, _ => []
  | f + 1, gap, x =>
    if x = 0 then []
    else
      let d := sdig B x
      if d = 0 then sEncodeAux B C f (gap + 1) (squot B x)
      else (min gap C, d) :: sEncodeAux B C f 1 (squot B x)

/-- Canonical centered signed base-`B` capped representation `(d₀, rest)` of `sStrip B x`. -/
def sEncode (B C : ℕ) (x : ℤ) : ℤ × List (ℕ × ℤ) :=
  let y := sStrip B x
  (sdig B y, sEncodeAux B C y.natAbs 1 (squot B y))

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
  have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hx
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x.natAbs ≠ 0)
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

theorem sTop_of_squot_zero {B : ℕ} {x : ℤ} (hq : squot B x = 0) :
    sTop B x = 0 := by
  unfold sTop
  cases x.natAbs with
  | zero => rfl
  | succ f => simp [sTopAux, hq]

theorem sTop_of_squot_ne_zero {B : ℕ} (hB : 3 ≤ B) {x : ℤ} (hq : squot B x ≠ 0) :
    sTop B x = 1 + sTop B (squot B x) := by
  have hx : x ≠ 0 := fun h => hq (by rw [h, squot_zero])
  unfold sTop
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, sTopAux]
  simp only [hq, ↓reduceIte]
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
  unfold sVal
  cases x.natAbs with
  | zero => rfl
  | succ f => simp [sValAux, hd]

theorem sVal_of_sdig_eq_zero {B : ℕ} (hB : 3 ≤ B) {x : ℤ} (hx : x ≠ 0) (hd : sdig B x = 0) :
    sVal B x = 1 + sVal B (squot B x) := by
  unfold sVal
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, sValAux]
  simp only [hx, hd, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  have hlt := squot_natAbs_lt hB hx
  rw [sValAux_eq hB (by omega) le_rfl]

theorem sVal_mul_pow {B : ℕ} (hB : 3 ≤ B) (k : ℕ) {z : ℤ} (hz : z ≠ 0) :
    sVal B ((B : ℤ) ^ k * z) = k + sVal B z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    have hne : (B : ℤ) * ((B : ℤ) ^ k * z) ≠ 0 :=
      mul_ne_zero (by omega) (mul_ne_zero (pow_ne_zero k (by omega)) hz)
    rw [sVal_of_sdig_eq_zero hB hne (sdig_mul B _), squot_mul (by omega), ih]; omega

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
        exact ih (by omega) (by omega)

theorem sStrip_of_sdig_ne_zero {B : ℕ} {x : ℤ} (hd : sdig B x ≠ 0) : sStrip B x = x := by
  unfold sStrip
  cases x.natAbs with
  | zero => rfl
  | succ f => simp [sStripAux, hd]

theorem sStrip_of_sdig_eq_zero {B : ℕ} (hB : 3 ≤ B) {x : ℤ} (hx : x ≠ 0) (hd : sdig B x = 0) :
    sStrip B x = sStrip B (squot B x) := by
  unfold sStrip
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  rw [hf, sStripAux]
  simp only [hx, hd, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  have hlt := squot_natAbs_lt hB hx
  exact sStripAux_eq hB (by omega) le_rfl

theorem sStrip_mul_pow {B : ℕ} (hB : 3 ≤ B) (k : ℕ) {z : ℤ} (hz : z ≠ 0) :
    sStrip B ((B : ℤ) ^ k * z) = sStrip B z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    have hne : (B : ℤ) * ((B : ℤ) ^ k * z) ≠ 0 :=
      mul_ne_zero (by omega) (mul_ne_zero (pow_ne_zero k (by omega)) hz)
    rw [sStrip_of_sdig_eq_zero hB hne (sdig_mul B _), squot_mul (by omega), ih]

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

/-- Iterated centered base-`B` quotient. -/
def sIterQuot (B : ℕ) : ℕ → ℤ → ℤ
  | 0, x => x
  | k + 1, x => sIterQuot B k (squot B x)

theorem sIterQuot_zero (B k : ℕ) : sIterQuot B k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sIterQuot, squot_zero, ih]

theorem sIterQuot_add_mul_pow {B : ℕ} (hB : 1 ≤ B) (k : ℕ) (u z : ℤ) :
    sIterQuot B k (u + (B : ℤ) ^ k * z) = sIterQuot B k u + z := by
  induction k generalizing u with
  | zero => simp [sIterQuot]
  | succ k ih =>
    rw [sIterQuot, pow_succ', mul_assoc, squot_add_mul hB, ih, sIterQuot]

theorem sIterQuot_eq_zero_of_sTop_lt {B : ℕ} (hB : 3 ≤ B) {k : ℕ} {u : ℤ}
    (h : sTop B u < k) : sIterQuot B k u = 0 := by
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
    rw [sIterQuot]
    by_cases hq : squot B u = 0
    · rw [hq, sIterQuot_zero]
    · rw [sTop_of_squot_ne_zero hB hq] at h
      exact ih (by omega)

/-- **Universal Sign-Free Carry/Borrow-Free Isolation Theorem Over `ℤ` (`∀ B ≥ 3`)**:
whenever `u ≠ 0`, `z ≠ 0`, and `sTop B u < k` (for ANY signs of `u, z : ℤ`!),
adding `(B : ℤ) ^ k * z` to `u` causes **ZERO carry AND ZERO borrow** into positions `≥ k`! -/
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
          have hsub : k + 1 - (1 + sVal B (squot B u)) = k - sVal B (squot B u) := by omega
          rw [hsub]
        · rw [sStrip_of_sdig_ne_zero (by rw [hdig]; exact hd), sStrip_of_sdig_ne_zero hd,
              sVal_of_sdig_ne_zero hd]; simp

-- === Universal Magnitude Bounds & Top-Digit Control (B ≥ 4) ===

/-- Fundamental geometric magnitude bound for centered signed base `B ≥ 3`:
`(B - 1) * |x| ≤ (B / 2) * (B ^ (sTop B x + 1) - 1)`. -/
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
      have hpow2 : 1 ≤ B ^ (1 + sTop B (squot B x) + 1) := Nat.one_le_pow _ _ (by omega)
      have halg : (B - 1) * (B / 2) + B * ((B / 2) * (B ^ (sTop B (squot B x) + 1) - 1)) =
          (B / 2) * (B ^ (1 + sTop B (squot B x) + 1) - 1) := by
        have hp : B ^ (1 + sTop B (squot B x) + 1) = B * B ^ (sTop B (squot B x) + 1) := by
          rw [show 1 + sTop B (squot B x) + 1 = (sTop B (squot B x) + 1) + 1 by omega, pow_succ']
        rw [hp]
        have hB1 : 1 ≤ B := by omega
        have hBm : 1 ≤ B * B ^ (sTop B (squot B x) + 1) := Nat.mul_pos (by omega) hpow1
        zify [hB1, hpow1, hBm]
        ring
      rw [← hn]; omega

/-- Sharp `3 * |x| < 2 * B ^ (sTop B x + 1)` bound for ALL `B ≥ 4` and ALL `x : ℤ`! -/
theorem sb_three_mul_natAbs_lt {B : ℕ} (hB : 4 ≤ B) (x : ℤ) :
    3 * x.natAbs < 2 * B ^ (sTop B x + 1) := by
  have h1 := sb_natAbs_bound (by omega : 3 ≤ B) x
  have h32 : 3 * (B / 2) ≤ 2 * (B - 1) := by omega
  have hpow : 1 ≤ B ^ (sTop B x + 1) := Nat.one_le_pow _ _ (by omega)
  have h2 : (B - 1) * (3 * x.natAbs) ≤ (B - 1) * (2 * (B ^ (sTop B x + 1) - 1)) := by
    calc (B - 1) * (3 * x.natAbs) = 3 * ((B - 1) * x.natAbs) := by ring
      _ ≤ 3 * ((B / 2) * (B ^ (sTop B x + 1) - 1)) := Nat.mul_le_mul_left 3 h1
      _ = (3 * (B / 2)) * (B ^ (sTop B x + 1) - 1) := by ring
      _ ≤ (2 * (B - 1)) * (B ^ (sTop B x + 1) - 1) := Nat.mul_le_mul_right _ h32
      _ = (B - 1) * (2 * (B ^ (sTop B x + 1) - 1)) := by ring
  have h3 := Nat.le_of_mul_le_mul_left h2 (by omega : 0 < B - 1)
  omega

/-- Sharp top-position bound: for ALL `B ≥ 4`, `|x| ≤ B ^ m → sTop B x ≤ m`! -/
theorem sTop_le_of_natAbs_le_pow {B : ℕ} (hB : 4 ≤ B) {m : ℕ} {x : ℤ}
    (hx : x.natAbs ≤ B ^ m) : sTop B x ≤ m := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero] at hx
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
    by_cases hq : squot B x = 0
    · rw [sTop_of_squot_zero hq]; exact Nat.zero_le _
    · rw [sTop_of_squot_ne_zero (by omega) hq]
      have hEq := sdig_add_mul_squot B x
      have hd := sdig_natAbs_le (by omega : 3 ≤ B) x
      rw [pow_succ'] at hx
      have hmul : B * (squot B x).natAbs < B * (B ^ m + 1) := by
        have h1 : ((B : ℤ) * squot B x).natAbs = B * (squot B x).natAbs := by rw [Int.natAbs_mul]; rfl
        have h2 : B * (squot B x).natAbs ≤ x.natAbs + (sdig B x).natAbs := by
          rw [← h1, show (B : ℤ) * squot B x = x - sdig B x by linarith]; omega
        have : B * (B ^ m + 1) = B * B ^ m + B := by ring
        omega
      have hqle : (squot B x).natAbs ≤ B ^ m := by
        have := Nat.lt_of_mul_lt_mul_left hmul; omega
      have := ih hqle; omega

end SignedBasePrimitives

/-! ## §1. Canonical Realization `SRealizes`, `sEncode` Soundness, & Chunk Decomposition -/

section SignedBaseRealization

/-- Inductive characterization of a centered signed base-`B` integer (`sdig B x ≠ 0`) whose nonzero
digit gaps are capped at `C`. -/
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

theorem sRealizes_last_pos {B C : ℕ} (hB : 4 ≤ B) (hC : 1 ≤ C) {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℤ}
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
      · exact (sRealizes_props (by omega) hC hrest).1 hy0'
      · have hyle1 : y ≤ -1 := by omega
        have hleB : (B : ℤ) ^ g_real * y ≤ -(B : ℤ) := by
          have h1 : (B : ℤ) ^ g_real * y ≤ (B : ℤ) ^ g_real * (-1) :=
            Int.mul_le_mul_of_nonneg_left hyle1 (by omega)
          linarith
        have hd_hi : d₀ ≤ ((B / 2 : ℕ) : ℤ) := by have := (sdig_bounds (B := B) (by omega) d₀).2; rwa [hd] at this
        have hBhalf : ((B / 2 : ℕ) : ℤ) < (B : ℤ) := by omega
        omega
    have ih' := ih hypos
    rw [hlast]
    cases hgl : rest.getLast? with
    | none => rw [hgl] at ih'; exact ih'
    | some p => rw [hgl] at ih'; exact ih'

/-- Exact concatenation of two `SRealizes` representations across a real gap `g_real ≥ 1`. -/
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

/-- Canonical encoder `sEncode B C x` realizes `sStrip B x` for every `x ≠ 0`. -/
theorem sEncode_sound {B C : ℕ} (hB : 3 ≤ B) {x : ℤ} (hx : x ≠ 0) :
    SRealizes B C (sEncode B C x).1 (sEncode B C x).2 (sStrip B x) := by
  have haux : ∀ (n : ℕ) (d₀ : ℤ) (gap : ℕ) (q : ℤ), q.natAbs ≤ n →
      sdig B d₀ = d₀ → d₀ ≠ 0 → 1 ≤ gap →
      SRealizes B C d₀ (sEncodeAux B C q.natAbs gap q) (d₀ + (B : ℤ) ^ gap * q) := by
    intro n; induction n with
    | zero =>
      intro d₀ gap q hq hd hne _
      have hq0 : q = 0 := by omega
      subst hq0; simp [sEncodeAux_zero]
      exact SRealizes.single d₀ hd hne
    | succ n ih =>
      intro d₀ gap q hq hd hne hgap
      by_cases hq0 : q = 0
      · subst hq0; simp [sEncodeAux_zero]
        exact SRealizes.single d₀ hd hne
      · obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hq0)
        rw [hf, sEncodeAux]
        simp only [hq0, ↓reduceIte]
        have hlt := squot_natAbs_lt hB hq0
        have hqeq := sdig_add_mul_squot B q
        by_cases hdq : sdig B q = 0
        · simp only [hdq, ↓reduceIte]
          rw [sEncodeAux_eq hB (by omega) le_rfl]
          have hrew : d₀ + (B : ℤ) ^ gap * q = d₀ + (B : ℤ) ^ (gap + 1) * squot B q := by
            have hq' : q = (B : ℤ) * squot B q := by linarith [hqeq, hdq]
            conv_lhs => rw [hq']
            rw [pow_succ]; ring
          rw [hrew]
          exact ih d₀ (gap + 1) (squot B q) (by omega) hd hne (by omega)
        · simp only [hdq, ↓reduceIte]
          rw [sEncodeAux_eq hB (by omega) le_rfl]
          have hrew : d₀ + (B : ℤ) ^ gap * q =
              d₀ + (B : ℤ) ^ gap * (sdig B q + (B : ℤ) ^ 1 * squot B q) := by
            rw [pow_one, hqeq]
          rw [hrew]
          exact SRealizes.step d₀ (sdig B q) (min gap C) gap _ _ hd hne hgap rfl
            (ih (sdig B q) 1 (squot B q) (by omega) (sdig_idempotent B q) hdq le_rfl)
  obtain ⟨_, hds, hne, _, _⟩ := sStrip_spec hB hx
  unfold sEncode; dsimp only
  have h1 := haux (squot B (sStrip B x)).natAbs (sdig B (sStrip B x)) 1 (squot B (sStrip B x))
    le_rfl (sdig_idempotent B _) hds le_rfl
  rw [pow_one, sdig_add_mul_squot] at h1
  have hlt := squot_natAbs_lt hB hne
  rwa [sEncodeAux_eq hB (by omega : (squot B (sStrip B x)).natAbs ≤ (sStrip B x).natAbs) le_rfl]

-- === Chunk Splitting & Chunk Valuation ===

/-- Split a gap-digit list at the FIRST capped gap `g = C`. -/
def sbSplitFirst (C : ℕ) : List (ℕ × ℤ) → List (ℕ × ℤ) × Option (ℤ × List (ℕ × ℤ))
  | [] => ([], none)
  | (g, d) :: tl =>
    if g = C then ([], some (d, tl))
    else
      let res := sbSplitFirst C tl
      ((g, d) :: res.1, res.2)

theorem sbSplitFirst_spec {B C : ℕ} {r : List (ℕ × ℤ)}
    (hr : ∀ p ∈ r, 1 ≤ p.1 ∧ p.1 ≤ C ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0) :
    (∀ p ∈ (sbSplitFirst C r).1, 1 ≤ p.1 ∧ p.1 < C ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0) ∧
    match (sbSplitFirst C r).2 with
    | none => r = (sbSplitFirst C r).1
    | some (d₁, rest) =>
      r = (sbSplitFirst C r).1 ++ (C, d₁) :: rest ∧
      sdig B d₁ = d₁ ∧ d₁ ≠ 0 ∧
      (∀ p ∈ rest, 1 ≤ p.1 ∧ p.1 ≤ C ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0) := by
  induction r with
  | nil => simp [sbSplitFirst]
  | cons p tl ih =>
    rcases p with ⟨g, d⟩
    have hp := hr (g, d) (List.mem_cons_self ..)
    have htl : ∀ q ∈ tl, 1 ≤ q.1 ∧ q.1 ≤ C ∧ sdig B q.2 = q.2 ∧ q.2 ≠ 0 :=
      fun q hq => hr q (List.mem_cons_of_mem _ hq)
    simp only [sbSplitFirst]
    split_ifs with hgC
    · subst hgC
      refine ⟨by simp, ?_⟩
      exact ⟨rfl, hp.2.2.1, hp.2.2.2, htl⟩
    · obtain ⟨h1, h2⟩ := ih htl
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hp.1, by omega, hp.2.2.1, hp.2.2.2⟩
        · exact h1 q hq'
      · cases hsp : (sbSplitFirst C tl).2 with
        | none => rw [hsp] at h2; dsimp only at h2 ⊢; rw [← h2]
        | some dr =>
          rcases dr with ⟨d₁, rest⟩
          rw [hsp] at h2; dsimp only at h2 ⊢
          exact ⟨by rw [List.cons_append, ← h2.1], h2.2⟩

/-- Exact signed integer value of an uncapped chunk `(d₀, c)` in base `B`. -/
def sbChunkVal (B : ℕ) (d₀ : ℤ) : List (ℕ × ℤ) → ℤ
  | [] => d₀
  | (g, d₁) :: tl => d₀ + (B : ℤ) ^ g * sbChunkVal B d₁ tl

/-- Top digit position (`sum` of gaps) of an uncapped chunk `c`. -/
def sbChunkTop : List (ℕ × ℤ) → ℕ
  | [] => 0
  | (g, _) :: tl => g + sbChunkTop tl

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
      rw [hgr, sbChunkVal, ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) hrest]

theorem sbChunkVal_props {B : ℕ} (hB : 3 ≤ B) {d₀ : ℤ} {c : List (ℕ × ℤ)}
    (hd₀ : sdig B d₀ = d₀) (hd₀ne : d₀ ≠ 0)
    (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0) :
    sbChunkVal B d₀ c ≠ 0 ∧ sTop B (sbChunkVal B d₀ c) = sbChunkTop c ∧
    sdig B (sbChunkVal B d₀ c) = d₀ := by
  induction c generalizing d₀ with
  | nil =>
    refine ⟨hd₀ne, ?_, hd₀⟩
    rw [sbChunkVal, sbChunkTop, sTop_of_squot_zero (squot_of_sdig_eq (by omega) hd₀)]
  | cons p tl ih =>
    rcases p with ⟨g, d₁⟩
    have hp := hc (g, d₁) (List.mem_cons_self ..)
    obtain ⟨hne, htop, _⟩ := ih hp.2.1 hp.2.2 (fun q hq => hc q (List.mem_cons_of_mem _ hq))
    have htop0 : sTop B d₀ < g := by
      rw [sTop_of_squot_zero (squot_of_sdig_eq (by omega) hd₀)]; exact hp.1
    obtain ⟨hxne, _, _, hxtop, _⟩ := s_isolation hB hd₀ne hne htop0
    refine ⟨hxne, ?_, ?_⟩
    · rw [sbChunkVal, sbChunkTop, hxtop, htop]
    · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g from hp.1)
      rw [sbChunkVal, he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc, sdig_add_mul, hd₀]

/-- Splitting `SRealizes B C d₀ (c ++ (C, d₁) :: rest) x` isolates the exact bottom chunk `sbChunkVal B d₀ c`. -/
theorem sRealizes_split {B C : ℕ} {d₀ d₁ : ℤ} {c rest : List (ℕ × ℤ)} {x : ℤ}
    (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < C)
    (h : SRealizes B C d₀ (c ++ (C, d₁) :: rest) x) :
    ∃ gr ≥ C, ∃ y, SRealizes B C d₁ rest y ∧
      x = sbChunkVal B d₀ c + (B : ℤ) ^ (sbChunkTop c + gr) * y := by
  induction c generalizing d₀ x with
  | nil =>
    cases h with
    | step _ _ _ gr _ y _ _ _ hcap hrest =>
      have hgrC : gr ≥ C := by omega
      exact ⟨gr, hgrC, y, hrest, by simp [sbChunkVal, sbChunkTop]⟩
  | cons p tl ih =>
    rcases p with ⟨g, dm⟩
    cases h with
    | step _ _ _ gr _ z _ _ _ hcap hrest =>
      have hp := hc (g, dm) (List.mem_cons_self ..)
      have hge : gr = g := by omega
      obtain ⟨gr2, hgr2, w, hw, hz_eq⟩ := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) hrest
      refine ⟨gr2, hgr2, w, hw, ?_⟩
      rw [hge, hz_eq, sbChunkVal, sbChunkTop, mul_add, ← mul_assoc, ← pow_add]
      ring_nf

end SignedBaseRealization

/-! ## §2. Universal Forward Base-`2^b` (`∀ b ≥ 2`, `C ≥ 3`) Carry/Borrow-Free Isolation Theorems -/

section ForwardSignedBaseTwoPowBIsolation

/-- **Universal Upper-Chunk Shifted `S * (3 * y)` Carry/Borrow-Free Isolation Theorem (`∀ B ≥ 4, C ≥ 3`)**! -/
theorem sb_shifted_mul3_carry_isolation {B C S : ℕ} {d₀ d₁ : ℤ} {c rest : List (ℕ × ℤ)} {y : ℤ}
    (hB : 4 ≤ B) (hC : 3 ≤ C) (hS_pos : 1 ≤ S) (hS_le : S ≤ B / 2)
    (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < C)
    (h : SRealizes B C d₀ (c ++ (C, d₁) :: rest) y) :
    let A := sbChunkVal B d₀ c
    let t := sbChunkTop c
    let U := (S : ℤ) * (3 * A)
    U ≠ 0 ∧ sTop B U ≤ t + 2 ∧
    ∃ gr ≥ C, ∃ z, SRealizes B C d₁ rest z ∧ z ≠ 0 ∧
      (S : ℤ) * (3 * y) = U + (B : ℤ) ^ (t + gr) * ((S : ℤ) * (3 * z)) ∧
      sWeight B ((S : ℤ) * (3 * y)) = sWeight B U + sWeight B ((S : ℤ) * (3 * z)) ∧
      sVal B ((S : ℤ) * (3 * y)) = sVal B U ∧
      sStrip B ((S : ℤ) * (3 * y)) = sStrip B U + (B : ℤ) ^ (t + gr - sVal B U) * ((S : ℤ) * (3 * z)) := by
  have hB3 : 3 ≤ B := by omega
  have hC1 : 1 ≤ C := by omega
  obtain ⟨_, _, _, hd₀, hd₀ne, hrest_all⟩ := sRealizes_props hB3 hC1 h
  have hc_full : ∀ p ∈ c, 1 ≤ p.1 ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0 := by
    intro p hp
    have hmem := hrest_all p (List.mem_append_left _ hp)
    exact ⟨hmem.1, hmem.2.2.1, hmem.2.2.2⟩
  obtain ⟨hAne, hAtop, _⟩ := sbChunkVal_props hB3 hd₀ hd₀ne hc_full
  set A := sbChunkVal B d₀ c
  set t := sbChunkTop c
  set U := (S : ℤ) * (3 * A)
  have hUne : U ≠ 0 := mul_ne_zero (by omega) (mul_ne_zero (by decide) hAne)
  have hUtop : sTop B U ≤ t + 2 := by
    apply sTop_le_of_natAbs_le_pow hB
    have h3A := sb_three_mul_natAbs_lt hB A
    rw [hAtop] at h3A
    have hUnat : U.natAbs = S * (3 * A.natAbs) := by
      dsimp only [U]; rw [Int.natAbs_mul, Int.natAbs_mul]; rfl
    rw [hUnat]
    calc S * (3 * A.natAbs) ≤ (B / 2) * (2 * B ^ (t + 1)) := Nat.mul_le_mul hS_le (le_of_lt h3A)
      _ = (B / 2 * 2) * B ^ (t + 1) := by ring
      _ ≤ B * B ^ (t + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ (t + 2) := by rw [← pow_succ']
  obtain ⟨gr, hgrC, z, hz, hy_eq⟩ := sRealizes_split hc h
  have hzne := (sRealizes_props hB3 hC1 hz).1
  have hSz_ne : (S : ℤ) * (3 * z) ≠ 0 := mul_ne_zero (by omega) (mul_ne_zero (by decide) hzne)
  have hSy_eq : (S : ℤ) * (3 * y) = U + (B : ℤ) ^ (t + gr) * ((S : ℤ) * (3 * z)) := by
    rw [hy_eq]; dsimp only [U]; ring
  obtain ⟨_, hwt, hval, _, hstr⟩ := s_isolation hB3 hUne hSz_ne (by omega : sTop B U < t + gr)
  exact ⟨hUne, hUtop, gr, hgrC, z, hz, hzne, hSy_eq, hSy_eq ▸ hwt, hSy_eq ▸ hval, hSy_eq ▸ hstr⟩

/-- Helper: `2 ^ twoVal n * (z / 2 ^ twoVal n) = z` for any nonzero `z : ℤ`. -/
private theorem twoPow_mul_ediv_twoVal {z : ℤ} (hz : z ≠ 0) :
    (2 : ℤ) ^ twoVal z.natAbs * (z / (2 : ℤ) ^ twoVal z.natAbs) = z ∧
    (z / (2 : ℤ) ^ twoVal z.natAbs) % 2 ≠ 0 ∧
    (z / (2 : ℤ) ^ twoVal z.natAbs).natAbs = stripTwos z.natAbs := by
  have hmul := twoVal_mul_stripTwos z.natAbs
  have hodd := stripTwos_mod_two (Int.natAbs_pos.mpr hz)
  have hdiv : ((2 : ℤ) ^ twoVal z.natAbs) ∣ z := by
    rw [← Int.natAbs_dvd_natAbs]
    have h1 : ((2 : ℤ) ^ twoVal z.natAbs).natAbs = 2 ^ twoVal z.natAbs := by
      rw [Int.natAbs_pow]; rfl
    rw [h1]
    exact ⟨stripTwos z.natAbs, hmul.symm⟩
  have heq : (2 : ℤ) ^ twoVal z.natAbs * (z / (2 : ℤ) ^ twoVal z.natAbs) = z :=
    Int.mul_ediv_cancel' hdiv
  have hnat : (z / (2 : ℤ) ^ twoVal z.natAbs).natAbs = stripTwos z.natAbs := by
    have h1 := congrArg Int.natAbs heq
    rw [Int.natAbs_mul, Int.natAbs_pow] at h1
    change 2 ^ twoVal z.natAbs * (z / (2 : ℤ) ^ twoVal z.natAbs).natAbs = z.natAbs at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (h1.trans hmul.symm)
  refine ⟨heq, ?_, hnat⟩
  intro hev
  have h2dvd : (2 : ℤ) ∣ (z / (2 : ℤ) ^ twoVal z.natAbs) := Int.dvd_of_emod_eq_zero hev
  have h2nat : 2 ∣ (z / (2 : ℤ) ^ twoVal z.natAbs).natAbs := by
    rw [← Int.ofNat_dvd_left]; exact h2dvd
  rw [hnat] at h2nat; omega

/-- **Universal Forward Base-`2^b` (`∀ b ≥ 2, C ≥ 3`) Syracuse Carry/Borrow-Free Isolation Theorem**! -/
theorem sb_syr_carry_isolation {B b C : ℕ} {d₀ d₁ : ℤ} {c rest : List (ℕ × ℤ)} {x : ℤ}
    (hB : B = 2 ^ b) (hb : 2 ≤ b) (hC : 3 ≤ C) (hx_pos : 0 < x)
    (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < C)
    (h : SRealizes B C d₀ (c ++ (C, d₁) :: rest) x) :
    let A := sbChunkVal B d₀ c
    let t := sbChunkTop c
    let t0 := 3 * A + 1
    let v := twoVal t0.natAbs
    let sA := t0 / (2 : ℤ) ^ v
    let uShift := v / b
    let r := v % b
    let sh := uShift + if r = 0 then 0 else 1
    let S := if r = 0 then 1 else 2 ^ (b - r)
    t0 ≠ 0 ∧ sA ≠ 0 ∧ sdig B sA ≠ 0 ∧ sh ≤ t + 1 ∧ sh + sTop B sA ≤ t + 2 ∧
    1 ≤ S ∧ S ≤ B / 2 ∧
    ∃ gr ≥ C, ∃ y, SRealizes B C d₁ rest y ∧ y ≠ 0 ∧
      (syracuseStep x.toNat : ℤ) = sA + (B : ℤ) ^ (t + gr - sh) * ((S : ℤ) * (3 * y)) ∧
      sWeight B (syracuseStep x.toNat : ℤ) = sWeight B sA + sWeight B ((S : ℤ) * (3 * y)) := by
  have hB4 : 4 ≤ B := by
    rw [hB]; exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hb)
  have hB3 : 3 ≤ B := by omega
  have hC1 : 1 ≤ C := by omega
  have hBeven : B % 2 = 0 := by
    rw [hB]; obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b by omega)
    rw [he, pow_add, pow_one]; omega
  obtain ⟨_, _, _, hd₀, hd₀ne, hrest_all⟩ := sRealizes_props hB3 hC1 h
  have hc_full : ∀ p ∈ c, 1 ≤ p.1 ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0 := by
    intro p hp
    have hmem := hrest_all p (List.mem_append_left _ hp)
    exact ⟨hmem.1, hmem.2.2.1, hmem.2.2.2⟩
  obtain ⟨_, hAtop, _⟩ := sbChunkVal_props hB3 hd₀ hd₀ne hc_full
  set A := sbChunkVal B d₀ c
  set t := sbChunkTop c
  set t0 := 3 * A + 1
  have ht0_ne : t0 ≠ 0 := by dsimp only [t0]; omega
  set v := twoVal t0.natAbs
  set sA := t0 / (2 : ℤ) ^ v
  set uShift := v / b
  set r := v % b
  set sh := uShift + if r = 0 then 0 else 1
  set S := if r = 0 then 1 else 2 ^ (b - r)
  obtain ⟨hsA_mul, hsA_odd, hsA_nat⟩ := twoPow_mul_ediv_twoVal ht0_ne
  have hsA_odd' : sA % 2 ≠ 0 := hsA_odd
  have hsA_ne : sA ≠ 0 := fun h0 => hsA_odd' (by rw [h0]; rfl)
  have hsA_dig_ne : sdig B sA ≠ 0 := by
    intro h0; have := sdig_mod_two hBeven sA; rw [h0] at this; exact hsA_odd' this.symm
  have ht0_lt : t0.natAbs < 2 * B ^ (t + 1) := by
    have h3A := sb_three_mul_natAbs_lt hB4 A
    rw [hAtop] at h3A
    have h1 : t0.natAbs ≤ 3 * A.natAbs + 1 := by
      dsimp only [t0]
      have h3m : (3 * A).natAbs = 3 * A.natAbs := by rw [Int.natAbs_mul]; rfl
      exact le_trans (Int.natAbs_add_le (3 * A) 1) (by rw [h3m]; rfl)
    -- If 3 * A.natAbs = 2 * B^(t+1) - 1? Impossible mod 3? No, wait: 3*A.natAbs ≤ 2*B^(t+1) - 2!
    -- Wait: from sb_natAbs_bound, (B-1)*3*|A| ≤ (B-1)*(2*(B^(t+1)-1)), so 3*|A| ≤ 2*B^(t+1) - 2!
    have h3Ale : 3 * A.natAbs ≤ 2 * B ^ (t + 1) - 2 := by
      have hbnd := sb_natAbs_bound hB3 A
      rw [hAtop] at hbnd
      have h32 : 3 * (B / 2) ≤ 2 * (B - 1) := by omega
      have hpow : 1 ≤ B ^ (t + 1) := Nat.one_le_pow _ _ (by omega)
      have hm : (B - 1) * (3 * A.natAbs) ≤ (B - 1) * (2 * (B ^ (t + 1) - 1)) := by
        calc (B - 1) * (3 * A.natAbs) = 3 * ((B - 1) * A.natAbs) := by ring
          _ ≤ 3 * ((B / 2) * (B ^ (t + 1) - 1)) := Nat.mul_le_mul_left 3 hbnd
          _ = (3 * (B / 2)) * (B ^ (t + 1) - 1) := by ring
          _ ≤ (2 * (B - 1)) * (B ^ (t + 1) - 1) := Nat.mul_le_mul_right _ h32
          _ = (B - 1) * (2 * (B ^ (t + 1) - 1)) := by ring
      have := Nat.le_of_mul_le_mul_left hm (by omega : 0 < B - 1)
      omega
    omega
  have hmul_nat : 2 ^ v * sA.natAbs = t0.natAbs := by
    rw [hsA_nat]; exact twoVal_mul_stripTwos t0.natAbs
  have hsA_pos : 1 ≤ sA.natAbs := Int.natAbs_pos.mpr hsA_ne
  have hv_decomp : v = uShift * b + r := by
    dsimp only [uShift, r]; have := Nat.div_add_mod v b; rw [mul_comm] at this; exact this.symm
  have h2v_eq : 2 ^ v = B ^ uShift * 2 ^ r := by
    rw [hv_decomp, pow_add, mul_comm uShift b, pow_mul, ← hB]
  have hsh_and_top : sh ≤ t + 1 ∧ sA.natAbs ≤ B ^ (t + 2 - sh) := by
    by_cases hr0 : r = 0
    · have hsh_eq : sh = uShift := by dsimp only [sh]; simp [hr0]
      rw [hsh_eq]
      rw [h2v_eq, hr0, pow_zero, mul_one] at hmul_nat
      have hlt2 : B ^ uShift * sA.natAbs < B ^ (t + 2) := by
        calc B ^ uShift * sA.natAbs = t0.natAbs := hmul_nat
          _ < 2 * B ^ (t + 1) := ht0_lt
          _ ≤ B * B ^ (t + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = B ^ (t + 2) := by rw [← pow_succ']
      have hu_le : uShift ≤ t + 1 := by
        by_contra hgt
        have : B ^ (t + 2) ≤ B ^ uShift := Nat.pow_le_pow_right (by omega) (by omega)
        have : B ^ uShift ≤ B ^ uShift * sA.natAbs := Nat.le_mul_of_pos_right _ hsA_pos
        omega
      refine ⟨hu_le, ?_⟩
      have hpow_sp : B ^ (t + 2) = B ^ uShift * B ^ (t + 2 - uShift) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpow_sp] at hlt2
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left hlt2)
    · have hr_pos : 1 ≤ r := by omega
      have hsh_eq : sh = uShift + 1 := by dsimp only [sh]; simp [hr0]
      rw [hsh_eq]
      rw [h2v_eq] at hmul_nat
      have h2r_ge2 : 2 ≤ 2 ^ r := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr_pos
      have hlt1 : B ^ uShift * sA.natAbs < B ^ (t + 1) := by
        have h1 : 2 * (B ^ uShift * sA.natAbs) < 2 * B ^ (t + 1) := by
          calc 2 * (B ^ uShift * sA.natAbs) ≤ 2 ^ r * (B ^ uShift * sA.natAbs) := Nat.mul_le_mul_right _ h2r_ge2
            _ = B ^ uShift * 2 ^ r * sA.natAbs := by ring
            _ = t0.natAbs := hmul_nat
            _ < 2 * B ^ (t + 1) := ht0_lt
        exact Nat.lt_of_mul_lt_mul_left h1
      have hu_le : uShift ≤ t := by
        by_contra hgt
        have : B ^ (t + 1) ≤ B ^ uShift := Nat.pow_le_pow_right (by omega) (by omega)
        have : B ^ uShift ≤ B ^ uShift * sA.natAbs := Nat.le_mul_of_pos_right _ hsA_pos
        omega
      refine ⟨by omega, ?_⟩
      have hpow_sp : B ^ (t + 1) = B ^ uShift * B ^ (t + 2 - (uShift + 1)) := by
        rw [← pow_add, show uShift + (t + 2 - (uShift + 1)) = t + 1 by omega]
      rw [hpow_sp] at hlt1
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left hlt1)
  have hsh_top_le : sh + sTop B sA ≤ t + 2 := by
    have := sTop_le_of_natAbs_le_pow hB4 hsh_and_top.2; omega
  have hS_bounds : 1 ≤ S ∧ S ≤ B / 2 := by
    dsimp only [S]
    split_ifs with hr0
    · omega
    · have hr_lo : 1 ≤ r := by omega
      have hr_hi : r < b := Nat.mod_lt v (by omega)
      refine ⟨Nat.one_le_pow _ _ (by decide), ?_⟩
      have h2B : B / 2 = 2 ^ (b - 1) := by
        calc B / 2 = 2 ^ ((b - 1) + 1) / 2 := by rw [hB, show (b - 1) + 1 = b by omega]
          _ = (2 ^ (b - 1) * 2) / 2 := by rw [pow_succ]
          _ = 2 ^ (b - 1) := Nat.mul_div_cancel _ (by decide)
      rw [h2B]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨gr, hgrC, y, hy, hx_eq⟩ := sRealizes_split hc h
  have hyne := (sRealizes_props hB3 hC1 hy).1
  have hSy_ne : (S : ℤ) * (3 * y) ≠ 0 := mul_ne_zero (by omega) (mul_ne_zero (by decide) hyne)
  have hpow_fac : (2 : ℤ) ^ v * ((B : ℤ) ^ (t + gr - sh) * (S : ℤ)) = (B : ℤ) ^ (t + gr) := by
    have hnat : 2 ^ v * (B ^ (t + gr - sh) * S) = B ^ (t + gr) := by
      rw [h2v_eq]
      dsimp only [S, sh]
      by_cases hr0 : r = 0
      · simp only [hr0, ↓reduceIte, pow_zero, mul_one, Nat.add_zero]
        have hu_le' : uShift ≤ t + gr := by
          have : sh = uShift := by dsimp only [sh]; simp [hr0]
          omega
        rw [← pow_add, Nat.add_sub_of_le hu_le']
      · simp only [hr0, ↓reduceIte]
        have hr_hi : r < b := Nat.mod_lt v (by omega)
        have h2b : 2 ^ r * 2 ^ (b - r) = B := by rw [← pow_add, Nat.add_sub_of_le (by omega), hB]
        have hu1_le : uShift + 1 ≤ t + gr := by
          have : sh = uShift + 1 := by dsimp only [sh]; simp [hr0]
          omega
        calc B ^ uShift * 2 ^ r * (B ^ (t + gr - (uShift + 1)) * 2 ^ (b - r))
            = B ^ uShift * (2 ^ r * 2 ^ (b - r)) * B ^ (t + gr - (uShift + 1)) := by ring
          _ = B ^ uShift * B * B ^ (t + gr - (uShift + 1)) := by rw [h2b]
          _ = B ^ (uShift + 1) * B ^ (t + gr - (uShift + 1)) := by rw [pow_succ]
          _ = B ^ (t + gr) := by rw [← pow_add, Nat.add_sub_of_le hu1_le]
    exact_mod_cast hnat
  have h3x1_eq : (3 * x.toNat + 1 : ℤ) =
      (2 : ℤ) ^ v * (sA + (B : ℤ) ^ (t + gr - sh) * ((S : ℤ) * (3 * y))) := by
    have hxn : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (le_of_lt hx_pos)
    have h1 : (2 : ℤ) ^ v * ((B : ℤ) ^ (t + gr - sh) * ((S : ℤ) * (3 * y))) =
        (B : ℤ) ^ (t + gr) * (3 * y) := by
      calc (2 : ℤ) ^ v * ((B : ℤ) ^ (t + gr - sh) * ((S : ℤ) * (3 * y)))
          = ((2 : ℤ) ^ v * ((B : ℤ) ^ (t + gr - sh) * (S : ℤ))) * (3 * y) := by ring
        _ = (B : ℤ) ^ (t + gr) * (3 * y) := by rw [hpow_fac]
    rw [mul_add, h1]
    have h2 : (2 : ℤ) ^ v * sA = 3 * A + 1 := hsA_mul
    rw [h2, hxn, hx_eq]; dsimp only [A]; ring
  set rhs : ℤ := sA + (B : ℤ) ^ (t + gr - sh) * ((S : ℤ) * (3 * y))
  have hrhs_odd : rhs % 2 ≠ 0 := by
    have hpos_exp : 1 ≤ t + gr - sh := by omega
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hpos_exp
    have h2B : (2 : ℤ) ∣ (B : ℤ) := Int.dvd_of_emod_eq_zero (by exact_mod_cast hBeven)
    have hpow_even : ((B : ℤ) ^ (t + gr - sh) * ((S : ℤ) * (3 * y))) % 2 = 0 := by
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]
      rcases h2B with ⟨k, hk⟩
      rw [hk, mul_assoc]; exact Int.mul_emod_right 2 _
    dsimp only [rhs]
    rw [Int.add_emod, hpow_even, add_zero, Int.emod_emod]
    exact hsA_odd'
  have hsyr_eq : (syracuseStep x.toNat : ℤ) = rhs := by
    have hmul_syr : (2 : ℤ) ^ syracuseVal x.toNat * (syracuseStep x.toNat : ℤ) = (3 * x.toNat + 1 : ℤ) := by
      exact_mod_cast syracuseVal_mul_syracuseStep x.toNat
    have hs_odd : (syracuseStep x.toNat : ℤ) % 2 ≠ 0 := by
      have := syracuseStep_mod_two x.toNat; omega
    have hv_eq : syracuseVal x.toNat = v := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show syracuseVal x.toNat + 1 ≤ v by omega)
        have heq := hmul_syr.trans h3x1_eq
        rw [hd, pow_add, pow_succ, mul_assoc, mul_assoc] at heq
        have hc := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ syracuseVal x.toNat ≠ 0) heq
        have : (syracuseStep x.toNat : ℤ) % 2 = 0 := by
          rw [hc]
          exact Int.mul_emod_right 2 _
        exact hs_odd this
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show v + 1 ≤ syracuseVal x.toNat by omega)
        have heq := hmul_syr.trans h3x1_eq
        rw [hd, pow_add, pow_succ, mul_assoc, mul_assoc] at heq
        have hc := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ v ≠ 0) heq
        have : rhs % 2 = 0 := by
          rw [← hc]
          exact Int.mul_emod_right 2 _
        exact hrhs_odd this
    rw [hv_eq] at hmul_syr
    exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ v ≠ 0) (hmul_syr.trans h3x1_eq)
  obtain ⟨_, hwt, _, _, _⟩ := s_isolation hB3 hsA_ne hSy_ne (by omega : sTop B sA < t + gr - sh)
  exact ⟨ht0_ne, hsA_ne, hsA_dig_ne, hsh_and_top.1, hsh_top_le, hS_bounds.1, hS_bounds.2,
    gr, hgrC, y, hy, hyne, hsyr_eq, hsyr_eq ▸ hwt⟩

end ForwardSignedBaseTwoPowBIsolation

/-! ## §3. 100% Pure-`ℕ` GMP Kernel Evaluator, Recursive Multi-Chunk Checker, & Global Escape -/

section PureNatGMPEvaluatorAndSoundness

/-- Compact digit encoding `encSDig B d = (d + B/2).toNat ∈ [1 .. B]`. -/
def encSDig (B : ℕ) (d : ℤ) : ℕ := (d + ((B / 2 : ℕ) : ℤ)).toNat

/-- Canonical key for `(d₀, rest)` in centered signed base `B` with gap cap `C` (on `ℤ` digits). -/
def keySB (B C : ℕ) (d₀ : ℤ) (rest : List (ℕ × ℤ)) : ℕ :=
  let stride := C * (B + 1)
  rest.foldl (fun acc p => acc * stride + (p.1 - 1) * (B + 1) + encSDig B p.2) (encSDig B d₀)

/-- Identical canonical key on ALREADY-ENCODED `ℕ` digits `e ∈ [1 .. B]` (ZERO `ℤ` inside `decide`!). -/
def keySBNat (B C : ℕ) (e₀ : ℕ) (rest : List (ℕ × ℕ)) : ℕ :=
  let stride := C * (B + 1)
  rest.foldl (fun acc p => acc * stride + (p.1 - 1) * (B + 1) + p.2) e₀

theorem keySBNat_eq_keySB (B C : ℕ) (d₀ : ℤ) (rest : List (ℕ × ℤ)) :
    keySBNat B C (encSDig B d₀) (rest.map fun p => (p.1, encSDig B p.2)) = keySB B C d₀ rest := by
  unfold keySBNat keySB
  simp only [List.foldl_map]

/-- One incremental step of canonical key accumulation (ZERO list allocation inside `decide`!). -/
def keySBStep (B C acc g e : ℕ) : ℕ :=
  acc * (C * (B + 1)) + (g - 1) * (B + 1) + e

/-- Append encoded `(gap, digit)` pairs to an existing canonical key accumulator. -/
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

-- === Pure-ℕ Sign-Magnitude Representation `(neg : Bool, mag : ℕ)` ===

/-- Signed integer represented by `(neg, m)`: `-m` if `neg`, `+m` otherwise. -/
def snVal (neg : Bool) (m : ℕ) : ℤ := if neg then -(m : ℤ) else (m : ℤ)

/-- Pure-`ℕ` signed addition (ZERO `ℤ` ops!). -/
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

/-- Pure-`ℕ` centered signed base-`B` digit step for nonnegative `+n` (`H = B / 2`). -/
def sStepPos (B H n : ℕ) : ℕ × ℕ :=
  let r := n % B
  let q := n / B
  if H < r then (H + r - B, q + 1) else (H + r, q)

/-- Pure-`ℕ` centered signed base-`B` digit step for nonpositive `-n` (`H = B / 2`). -/
def sStepNeg (B H n : ℕ) : ℕ × ℕ :=
  let r := n % B
  let q := n / B
  if r == 0 then (H, q)
  else if H < B - r then (H - r, q)
  else (H + B - r, q + 1)

theorem sStepPos_spec {B : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) (n : ℕ) :
    (sStepPos B (B / 2) n).1 = encSDig B (sdig B (n : ℤ)) ∧
    ((sStepPos B (B / 2) n).2 : ℤ) = squot B (n : ℤ) := by
  unfold sStepPos encSDig sdig squot; dsimp only
  have hmod : (n : ℤ) % (B : ℤ) = ((n % B : ℕ) : ℤ) := by exact_mod_cast Int.natCast_emod n B
  have hdiv : (n : ℤ) / (B : ℤ) = ((n / B : ℕ) : ℤ) := by exact_mod_cast Int.natCast_ediv n B
  have hr : n % B < B := Nat.mod_lt n (by omega)
  rw [hmod, hdiv]
  split_ifs <;> constructor <;> omega

theorem sStepNeg_spec {B : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) (n : ℕ) :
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

/-- Pure-`ℕ` signed base-`B` weight, top, val, strip, & encoder (100% GMP `Nat`!). -/
def sWeightNatAux (B H : ℕ) (neg : Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n =>
    if n == 0 then 0
    else
      let st := if neg then sStepNeg B H n else sStepPos B H n
      (if st.1 == H then 0 else 1) + sWeightNatAux B H neg f st.2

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
      if st.1 == H then 1 + sValNatAux B H neg f st.2 else 0

def sStripNatAux (B H : ℕ) (neg : Bool) : ℕ → ℕ → ℕ
  | 0, n => n
  | f + 1, n =>
    if n == 0 then 0
    else
      let st := if neg then sStepNeg B H n else sStepPos B H n
      if st.1 == H then sStripNatAux B H neg f st.2 else n

def sEncodeNatRestAux (B H C : ℕ) (neg : Bool) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | f + 1, gap, n =>
    if n == 0 then []
    else
      let st := if neg then sStepNeg B H n else sStepPos B H n
      if st.1 == H then sEncodeNatRestAux B H C neg f (gap + 1) st.2
      else (min gap C, st.1) :: sEncodeNatRestAux B H C neg f 1 st.2

def sEncodeNat (B H C : ℕ) (neg : Bool) (n : ℕ) : ℕ × List (ℕ × ℕ) :=
  let m := sStripNatAux B H neg n n
  let st := if neg then sStepNeg B H m else sStepPos B H m
  (st.1, sEncodeNatRestAux B H C neg m 1 st.2)

private theorem sStep_spec_both {B : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) (neg : Bool) (n : ℕ) :
    let st := if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n
    st.1 = encSDig B (sdig B (snVal neg n)) ∧
    snVal neg st.2 = squot B (snVal neg n) ∧
    (st.1 = B / 2 ↔ sdig B (snVal neg n) = 0) := by
  dsimp only
  have h1 : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 = encSDig B (sdig B (snVal neg n)) ∧
      snVal neg (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).2 = squot B (snVal neg n) := by
    cases neg
    · simpa [snVal] using sStepPos_spec hB hev n
    · simpa [snVal] using sStepNeg_spec hB hev n
  refine ⟨h1.1, h1.2, ?_⟩
  rw [h1.1]; unfold encSDig
  obtain ⟨hlo, hhi⟩ := sdig_even_bounds hB hev (snVal neg n)
  omega

private theorem snVal_eq_zero_iff (neg : Bool) (n : ℕ) : snVal neg n = 0 ↔ n = 0 := by
  cases neg <;> simp [snVal]

private theorem snVal_natAbs (neg : Bool) (n : ℕ) : (snVal neg n).natAbs = n := by
  cases neg <;> simp [snVal]

theorem sWeightNatAux_eq {B : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) (neg : Bool) :
    ∀ f n, sWeightNatAux B (B / 2) neg f n = sWeightAux B f (snVal neg n) := by
  intro f; induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro n
    simp only [sWeightNatAux, sWeightAux, beq_iff_eq, snVal_eq_zero_iff]
    by_cases hn : n = 0
    · simp [hn]
    · obtain ⟨_, hq, h0⟩ := sStep_spec_both hB hev neg n
      by_cases hsd : sdig B (snVal neg n) = 0
      · have he : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 = B / 2 := h0.mpr hsd
        simp only [hn, he, ↓reduceIte, hsd, zero_add]
        rw [← hq, ih]
      · have he : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 ≠ B / 2 := fun h => hsd (h0.mp h)
        simp only [hn, he, ↓reduceIte, hsd]
        rw [← hq, ih]

theorem sTopNatAux_eq {B : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) (neg : Bool) :
    ∀ f n, sTopNatAux B (B / 2) neg f n = sTopAux B f (snVal neg n) := by
  intro f; induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro n
    simp only [sTopNatAux, sTopAux, beq_iff_eq]
    obtain ⟨_, hq, _⟩ := sStep_spec_both hB hev neg n
    by_cases h0 : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).2 = 0
    · have hq0 : squot B (snVal neg n) = 0 := by rw [← hq, h0]; cases neg <;> rfl
      simp [h0, hq0]
    · have hqne : squot B (snVal neg n) ≠ 0 := by rw [← hq]; exact (snVal_eq_zero_iff neg _).not.mpr h0
      simp only [h0, hqne, ↓reduceIte]
      rw [← hq, ih]

theorem sValNatAux_eq {B : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) (neg : Bool) :
    ∀ f n, sValNatAux B (B / 2) neg f n = sValAux B f (snVal neg n) := by
  intro f; induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro n
    simp only [sValNatAux, sValAux, beq_iff_eq, snVal_eq_zero_iff]
    by_cases hn : n = 0
    · simp [hn]
    · obtain ⟨_, hq, h0⟩ := sStep_spec_both hB hev neg n
      by_cases hsd : sdig B (snVal neg n) = 0
      · have he : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 = B / 2 := h0.mpr hsd
        simp only [hn, he, ↓reduceIte, hsd, ne_eq, not_true_eq_false, or_self]
        rw [← hq, ih]
      · have he : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 ≠ B / 2 := fun h => hsd (h0.mp h)
        simp [hn, he, hsd]

theorem sStripNatAux_eq {B : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) (neg : Bool) :
    ∀ f n, snVal neg (sStripNatAux B (B / 2) neg f n) = sStripAux B f (snVal neg n) := by
  intro f; induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro n
    simp only [sStripNatAux, sStripAux, beq_iff_eq, snVal_eq_zero_iff]
    by_cases hn : n = 0
    · simp [hn, snVal]
    · obtain ⟨_, hq, h0⟩ := sStep_spec_both hB hev neg n
      by_cases hsd : sdig B (snVal neg n) = 0
      · have he : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 = B / 2 := h0.mpr hsd
        simp only [hn, he, ↓reduceIte, hsd, ne_eq, not_true_eq_false, or_self]
        rw [← hq, ih]
      · have he : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 ≠ B / 2 := fun h => hsd (h0.mp h)
        simp [hn, he, hsd]

theorem sEncodeNatRestAux_eq {B C : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) (neg : Bool) :
    ∀ f gap n, sEncodeNatRestAux B (B / 2) C neg f gap n =
      (sEncodeAux B C f gap (snVal neg n)).map (fun p => (p.1, encSDig B p.2)) := by
  intro f; induction f with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro gap n
    simp only [sEncodeNatRestAux, sEncodeAux, beq_iff_eq, snVal_eq_zero_iff]
    by_cases hn : n = 0
    · simp [hn]
    · obtain ⟨hdig, hq, h0⟩ := sStep_spec_both hB hev neg n
      by_cases hsd : sdig B (snVal neg n) = 0
      · have he : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 = B / 2 := h0.mpr hsd
        simp only [hn, he, ↓reduceIte, hsd]
        rw [← hq, ih]
      · have he : (if neg then sStepNeg B (B / 2) n else sStepPos B (B / 2) n).1 ≠ B / 2 := fun h => hsd (h0.mp h)
        simp only [hn, he, ↓reduceIte, hsd, List.map_cons]
        rw [hdig, ← hq, ih]

theorem sEncodeNat_eq {B C : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) (neg : Bool) (n : ℕ) :
    sEncodeNat B (B / 2) C neg n =
      (encSDig B (sEncode B C (snVal neg n)).1,
       (sEncode B C (snVal neg n)).2.map (fun p => (p.1, encSDig B p.2))) := by
  unfold sEncodeNat sEncode; dsimp only
  have hm : snVal neg (sStripNatAux B (B / 2) neg n n) = sStrip B (snVal neg n) := by
    rw [sStripNatAux_eq hB hev neg n n]; unfold sStrip; rw [snVal_natAbs]
  have hmn : (sStrip B (snVal neg n)).natAbs = sStripNatAux B (B / 2) neg n n := by
    rw [← hm, snVal_natAbs]
  obtain ⟨hdig, hq, _⟩ := sStep_spec_both hB hev neg (sStripNatAux B (B / 2) neg n n)
  rw [hm] at hdig hq
  rw [hdig, hmn, sEncodeNatRestAux_eq hB hev neg, hq]

-- === Pure-ℕ SBUpEntry, SBUpBst, Enumerators, & Checkers ===

/-- Pure-`ℕ` precomputed upper-chunk record (all digits encoded as `e = d + B/2 ∈ [1 .. B]`). -/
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

/-- Compact balanced BST of precomputed pure-`ℕ` `SBUpEntry` records keyed by `keySBNat`. -/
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

def SBUpBst.all (p : SBUpEntry → Bool) : SBUpBst → Bool
  | .E => true
  | .L _ e => p e
  | .N _ e l r => p e && l.all p && r.all p

/-- Pruned BST traversal skipping keys `≥ bound` (gives `40–55×` speedup on `s4`/`s8`/`s16`!). -/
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

private theorem keySB_lt_stride_pow {B C : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) (hC : 1 ≤ C)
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
        unfold encSDig; obtain ⟨hlo, hhi⟩ := sdig_even_bounds hB hev p.2; rw [hp.2.2] at hlo hhi; omega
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
      unfold encSDig; obtain ⟨hlo, hhi⟩ := sdig_even_bounds hB hev d₀; rw [hd₀] at hlo hhi; omega
    have h2 : B + 1 ≤ C * (B + 1) := Nat.le_mul_of_pos_left _ hC
    omega
  simpa [Nat.add_comm 1 c.length] using hstep c (encSDig B d₀) 1 he0 hc

theorem SBUpBst.all_of_has {t : SBUpBst} {p : SBUpEntry → Bool} {k : ℕ} {e : SBUpEntry}
    (hall : t.all p = true) (hhas : t.has k e = true) : p e = true := by
  induction t with
  | E => simp [SBUpBst.has] at hhas
  | L k' e' =>
    simp only [SBUpBst.has, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhas
    simp only [SBUpBst.all] at hall
    rw [hhas.2]; exact hall
  | N k' e' l r ihl ihr =>
    simp only [SBUpBst.all, Bool.and_eq_true] at hall
    simp only [SBUpBst.has] at hhas
    split_ifs at hhas
    · simp only [beq_iff_eq, decide_eq_true_eq] at hhas; rw [hhas]; exact hall.1.1
    · exact ihl hall.1.2 hhas
    · exact ihr hall.2 hhas

/-- Pure-`ℕ` check over all nonzero encoded digits `e ∈ [1 .. B] \ {H}` (`H = B / 2`). -/
def sbCheckAllEnc (B : ℕ) (p : ℕ → Bool → ℕ → Bool) : Bool :=
  let H := B / 2
  checkRange 1 (H - 1) (fun k => p (H - k) true k) && checkRange 1 H (fun k => p (H + k) false k)

/-- Pure-`ℕ` check over all odd nonzero encoded digits (`B` divisible by `4`). -/
def sbCheckOddEnc (B : ℕ) (p : ℕ → Bool → ℕ → Bool) : Bool :=
  let H := B / 2
  checkRange 0 (H / 2 - 1) (fun j =>
    let m := 2 * j + 1
    p (H - m) true m && p (H + m) false m)

theorem sbCheckAllEnc_sound {B : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0)
    {p : ℕ → Bool → ℕ → Bool} (h : sbCheckAllEnc B p = true)
    {d : ℤ} (hd : sdig B d = d) (hne : d ≠ 0) :
    p (encSDig B d) (decide (d < 0)) d.natAbs = true := by
  unfold sbCheckAllEnc at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hlo, hhi⟩ := sdig_even_bounds hB hev d
  rw [hd] at hlo hhi
  by_cases hneg : d < 0
  · have h1 := checkRange_sound h.1 (g := d.natAbs) (by omega) (by omega)
    have he : B / 2 - d.natAbs = encSDig B d := by unfold encSDig; omega
    simpa [hneg, he] using h1
  · have h1 := checkRange_sound h.2 (g := d.natAbs) (by omega) (by omega)
    have he : B / 2 + d.natAbs = encSDig B d := by unfold encSDig; omega
    simpa [hneg, he] using h1

theorem sbCheckOddEnc_sound {B : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) (h4 : B % 4 = 0)
    {p : ℕ → Bool → ℕ → Bool} (h : sbCheckOddEnc B p = true)
    {d : ℤ} (hd : sdig B d = d) (hodd : d % 2 ≠ 0) :
    p (encSDig B d) (decide (d < 0)) d.natAbs = true := by
  unfold sbCheckOddEnc at h
  obtain ⟨hlo, hhi⟩ := sdig_even_bounds hB hev d
  rw [hd] at hlo hhi
  have h1 := checkRange_sound h (g := (d.natAbs - 1) / 2) (by omega) (by omega)
  simp only [Bool.and_eq_true] at h1
  have hm : 2 * ((d.natAbs - 1) / 2) + 1 = d.natAbs := by omega
  by_cases hneg : d < 0
  · have he : B / 2 - d.natAbs = encSDig B d := by unfold encSDig; omega
    simpa [hneg, hm, he] using h1.1
  · have he : B / 2 + d.natAbs = encSDig B d := by unfold encSDig; omega
    simpa [hneg, hm, he] using h1.2

/-- Pure-`ℕ` universal uncapped chunk enumerator (100% GMP `Nat`!). -/
def sbAllFromNat (B C : ℕ) (f : ℕ → List (ℕ × ℕ) → Bool → ℕ → ℕ → ℕ → Bool)
    (e₀ : ℕ) : ℕ → List (ℕ × ℕ) → Bool → ℕ → ℕ → ℕ → Bool
  | 0, revC, neg, mag, top, w => f e₀ revC.reverse neg mag top w
  | rem + 1, revC, neg, mag, top, w =>
    f e₀ revC.reverse neg mag top w &&
    checkRange 1 (C - 1) fun g =>
      let nt := top + g
      let pw := B ^ nt
      sbCheckAllEnc B fun e dneg dmag =>
        let nxt := snAdd neg mag dneg (dmag * pw)
        sbAllFromNat B C f e₀ rem ((g, e) :: revC) nxt.1 nxt.2 nt (w + 1)

private theorem sbChunkVal_eq_add_zero (B : ℕ) (d₀ : ℤ) (c : List (ℕ × ℤ)) :
    sbChunkVal B d₀ c = d₀ + sbChunkVal B 0 c := by
  cases c with
  | nil => simp [sbChunkVal]
  | cons p tl => rcases p with ⟨g, d₁⟩; simp [sbChunkVal]

theorem sbAllFromNat_sound {B C : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0)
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
      have h2 := sbCheckAllEnc_sound hB hev h1 hp.2.2.1 hp.2.2.2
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

/-- Pure-`ℕ` completeness predicate for an upper-chunk table `(upReg, upTop)` at multiplier `S`. -/
def sbCheckUpInNat (B W C S : ℕ) (upReg upTop : SBUpBst)
    (e₀ : ℕ) (c : List (ℕ × ℕ)) (neg : Bool) (mag top w : ℕ) : Bool :=
  let H := B / 2
  let umag := S * (3 * mag)
  let outW := sWeightNatAux B H neg umag umag
  if W - 1 < outW then true
  else
    let enc := sEncodeNat B H C neg umag
    let e : SBUpEntry := ⟨e₀, c, top, w, outW, sTopNatAux B H neg umag umag,
      sValNatAux B H neg umag umag, enc.1, enc.2⟩
    let k := keySBNat B C e₀ c
    let lastPos := match c.getLast? with | none => decide (H < e₀) | some p => decide (H < p.2)
    upReg.has k e && (if lastPos then upTop.has k e else true)

def sbAllUpOkNat (B W C S : ℕ) (upReg upTop : SBUpBst) : Bool :=
  sbCheckAllEnc B fun e₀ neg mag =>
    sbAllFromNat B C (sbCheckUpInNat B W C S upReg upTop) e₀ (W - 2) [] neg mag 0 1

theorem sb_has_upEntry {B W C S : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) (hW : 2 ≤ W)
    {upReg upTop : SBUpBst} (hok : sbAllUpOkNat B W C S upReg upTop = true)
    {d₀ : ℤ} {c : List (ℕ × ℤ)}
    (hd₀ : sdig B d₀ = d₀) (hd₀ne : d₀ ≠ 0)
    (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < C ∧ sdig B p.2 = p.2 ∧ p.2 ≠ 0)
    (hw : c.length + 1 ≤ W - 1)
    (hout : sWeight B ((S : ℤ) * (3 * sbChunkVal B d₀ c)) ≤ W - 1) :
    let U := (S : ℤ) * (3 * sbChunkVal B d₀ c)
    let enc := sEncode B C U
    let e : SBUpEntry := ⟨encSDig B d₀, c.map (fun p => (p.1, encSDig B p.2)),
      sbChunkTop c, c.length + 1, sWeight B U, sTop B U, sVal B U,
      encSDig B enc.1, enc.2.map (fun p => (p.1, encSDig B p.2))⟩
    upReg.has (keySB B C d₀ c) e = true ∧
    (0 < (match c.getLast? with | none => d₀ | some p => p.2) → upTop.has (keySB B C d₀ c) e = true) := by
  have h1 := sbCheckAllEnc_sound hB hev hok hd₀ hd₀ne
  obtain ⟨neg', mag', hval', h2⟩ := sbAllFromNat_sound hB hev [] c (decide (d₀ < 0)) d₀.natAbs 0 1 h1 (by omega) hc
  have hd0_sn : snVal (decide (d₀ < 0)) d₀.natAbs = d₀ := by
    by_cases hneg : d₀ < 0
    · simp only [hneg, decide_true, snVal, ↓reduceIte]; omega
    · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte]; omega
  have hval_eq : snVal neg' mag' = sbChunkVal B d₀ c := by
    rw [hval', hd0_sn, pow_zero, one_mul, ← sbChunkVal_eq_add_zero]
  have hU_eq : snVal neg' (S * (3 * mag')) = (S : ℤ) * (3 * sbChunkVal B d₀ c) := by
    rw [← hval_eq]; cases neg' <;> simp [snVal]
  have hUnat : ((S : ℤ) * (3 * sbChunkVal B d₀ c)).natAbs = S * (3 * mag') := by
    rw [← hU_eq, snVal_natAbs]
  simp only [List.reverse_nil, List.nil_append, zero_add] at h2
  rw [show 1 + c.length = c.length + 1 by omega] at h2
  unfold sbCheckUpInNat at h2; dsimp only at h2
  have hw_eq : sWeightNatAux B (B / 2) neg' (S * (3 * mag')) (S * (3 * mag')) =
      sWeight B ((S : ℤ) * (3 * sbChunkVal B d₀ c)) := by
    rw [sWeightNatAux_eq hB hev, hU_eq]; unfold sWeight; rw [hUnat]
  have ht_eq : sTopNatAux B (B / 2) neg' (S * (3 * mag')) (S * (3 * mag')) =
      sTop B ((S : ℤ) * (3 * sbChunkVal B d₀ c)) := by
    rw [sTopNatAux_eq hB hev, hU_eq]; unfold sTop; rw [hUnat]
  have hv_eq : sValNatAux B (B / 2) neg' (S * (3 * mag')) (S * (3 * mag')) =
      sVal B ((S : ℤ) * (3 * sbChunkVal B d₀ c)) := by
    rw [sValNatAux_eq hB hev, hU_eq]; unfold sVal; rw [hUnat]
  have he_eq : sEncodeNat B (B / 2) C neg' (S * (3 * mag')) =
      (encSDig B (sEncode B C ((S : ℤ) * (3 * sbChunkVal B d₀ c))).1,
       (sEncode B C ((S : ℤ) * (3 * sbChunkVal B d₀ c))).2.map (fun p => (p.1, encSDig B p.2))) := by
    rw [sEncodeNat_eq hB hev, hU_eq]
  rw [hw_eq, ht_eq, hv_eq, he_eq, keySBNat_eq_keySB] at h2
  simp only [show ¬ W - 1 < sWeight B ((S : ℤ) * (3 * sbChunkVal B d₀ c)) by omega,
    ↓reduceIte, Bool.and_eq_true] at h2
  refine ⟨h2.1, fun hpos => ?_⟩
  have hlp : (match (c.map fun p => (p.1, encSDig B p.2)).getLast? with
      | none => decide (B / 2 < encSDig B d₀)
      | some p => decide (B / 2 < p.2)) = true := by
    rw [List.getLast?_map]
    cases hgl : c.getLast? with
    | none =>
      rw [hgl] at hpos; dsimp only at hpos
      simp only [Option.map_none, decide_eq_true_eq]
      unfold encSDig; omega
    | some p =>
      rw [hgl] at hpos; dsimp only at hpos
      simp only [Option.map_some, decide_eq_true_eq]
      unfold encSDig; omega
  have h2r := h2.2
  rw [hlp] at h2r
  simpa using h2r

private theorem sb_exp_add_helper {basePos prevOutTop prevTop gr prevShift v : ℕ}
    (h2 : prevShift + prevOutTop ≤ prevTop + 2) (h3 : 3 ≤ gr) :
    basePos + prevOutTop + (prevTop + gr - prevShift + v - prevOutTop) =
      basePos + (prevTop + gr - prevShift) + v := by omega

/-- **100% Pure-`ℕ` Key-Accumulating Weight-Pruned Recursive Multi-Chunk Rank-Decrease Checker**
(ZERO `List.append`, ZERO `keySBNat` re-folding, `allLt` weight-pruned BST traversal!). -/
def checkSBChunksNat (B W C : ℕ) (tree : RankBst) (upReg upTop : SBUpBst)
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
            checkSBChunksNat B W C tree upReg upTop
              nSrcKey (srcW + u.w) nOutKey (outW + u.outW) u.top 0 u.outTop fuel
    okFinish && okCont

/-- **Inductive Soundness of `checkSBChunksNat`** (proves ALL chunk counts `r = 2..W` in ONE unified proof!). -/
theorem checkSBChunksNat_sound {B W C S : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) (hC : 3 ≤ C) (hW : 2 ≤ W)
    (hS_pos : 1 ≤ S) (hS_le : S ≤ B / 2)
    {tree : RankBst} {upReg upTop : SBUpBst}
    (hup : sbAllUpOkNat B W C S upReg upTop = true) :
    ∀ {fuel : ℕ} {srcD0 outD0 d₁ : ℤ} {srcRest outRest rest : List (ℕ × ℤ)}
      {basePos prevTop prevShift prevOutTop gr : ℕ} {srcW outW : ℕ} {U_prev y : ℤ},
      checkSBChunksNat B W C tree upReg upTop
        (keySB B C srcD0 srcRest) srcW (keySB B C outD0 outRest) outW
        prevTop prevShift prevOutTop fuel = true →
      SRealizes B C d₁ rest y →
      0 < y →
      srcW = srcRest.length + 1 →
      outW = outRest.length + 1 →
      1 ≤ srcW → 1 ≤ outW →
      srcW + (rest.length + 1) ≤ W →
      outW + sWeight B ((S : ℤ) * (3 * y)) ≤ W →
      rest.length + 1 ≤ fuel →
      gr ≥ C →
      prevShift ≤ prevTop + 1 →
      prevShift + prevOutTop ≤ prevTop + 2 →
      U_prev ≠ 0 →
      sTop B U_prev = basePos + prevOutTop →
      sdig B U_prev ≠ 0 →
      SRealizes B C outD0 outRest U_prev →
      ∃ outD0' outRest',
        SRealizes B C outD0' outRest'
          (U_prev + (B : ℤ) ^ (basePos + (prevTop + gr - prevShift)) * ((S : ℤ) * (3 * y))) ∧
        tree.get (keySB B C outD0' outRest') < tree.get (keySB B C srcD0 (srcRest ++ (C, d₁) :: rest)) := by
  intro fuel; induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrf
    omega
  | succ fuel ih =>
    intro srcD0 outD0 d₁ srcRest outRest rest basePos prevTop prevShift prevOutTop gr srcW outW U_prev y
      hck hy hy_pos hsrcW houtW hsrcW1 houtW1 htotW houtTotW hrf hgrC hsh_le hslack hUp_ne hUp_top hUp_dig hUp_r
    have hB3 : 3 ≤ B := by omega
    have hC1 : 1 ≤ C := by omega
    obtain ⟨hyne, _, hywt, hd₁, hd₁ne, hrest_p⟩ := sRealizes_props hB3 hC1 hy
    have hsp := sbSplitFirst_spec hrest_p
    simp only [checkSBChunksNat, Bool.and_eq_true] at hck
    cases hsplit : (sbSplitFirst C rest).2 with
    | none =>
      rw [hsplit] at hsp
      set c := (sbSplitFirst C rest).1
      have hr_eq : rest = c := hsp.2
      rw [hr_eq] at hy htotW
      have hy_eq : y = sbChunkVal B d₁ c := sRealizes_no_cap (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.1⟩) hy
      have hlast_pos : 0 < (match c.getLast? with | none => d₁ | some p => p.2) := sRealizes_last_pos hB hC1 hy hy_pos
      have hu_has := (sb_has_upEntry hB hev hW hup hd₁ hd₁ne hsp.1 (by omega) (by rw [← hy_eq]; omega)).2 hlast_pos
      have hk_lt : keySB B C d₁ c < (C * (B + 1)) ^ (W - srcW) :=
        lt_of_lt_of_le (keySB_lt_stride_pow hB hev hC1 hd₁ (fun p hp => ⟨(hsp.1 p hp).1, le_of_lt (hsp.1 p hp).2.1, (hsp.1 p hp).2.2.1⟩))
          (Nat.pow_le_pow_right (Nat.mul_pos hC1 (Nat.succ_pos B)) (by omega))
      have hfin := SBUpBst.allLt_of_has hck.1 hu_has hk_lt
      simp only [show ¬ W < srcW + (c.length + 1) by omega,
        show ¬ W < outW + sWeight B ((S : ℤ) * (3 * sbChunkVal B d₁ c)) by rw [← hy_eq]; omega,
        decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hfin
      set U := (S : ℤ) * (3 * y)
      have hUne : U ≠ 0 := mul_ne_zero (by omega) (mul_ne_zero (by decide) hyne)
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
          (basePos + (prevTop + gr - prevShift)) + sVal B U := by rw [hUp_top]; omega
      rw [hexp, pow_add, mul_assoc, ← hUstr_eq] at hcat
      refine ⟨outD0, _, hcat, ?_⟩
      rw [hr_eq]; exact hrank
    | some dr =>
      rcases dr with ⟨d₂, rest2⟩
      rw [hsplit] at hsp
      set c := (sbSplitFirst C rest).1
      obtain ⟨hr_eq, hd₂, hd₂ne, hrest2_p⟩ := hsp.2
      rw [hr_eq] at hy htotW hrf
      obtain ⟨hUne, hUtop, gr2, hgr2C, z, hz, hzne, hSy_eq, hSy_wt, hSy_val, _⟩ :=
        sb_shifted_mul3_carry_isolation hB hC hS_pos hS_le (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.1⟩) hy
      set A := sbChunkVal B d₁ c
      set t := sbChunkTop c
      set U := (S : ℤ) * (3 * A)
      have hz_pos : 0 < z := by
        have hA_lt : A.natAbs < B ^ (t + gr2) := by
          have h3 := sb_three_mul_natAbs_lt hB A
          have hAt := (sbChunkVal_props hB3 hd₁ hd₁ne (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.2⟩)).2.1
          change sTop B A = t at hAt
          rw [hAt] at h3
          have hpow : B ^ (t + 1) ≤ B ^ (t + gr2) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hA_lt_z : (A.natAbs : ℤ) < (B : ℤ) ^ (t + gr2) := by exact_mod_cast hA_lt
        have hy_sp : y = A + (B : ℤ) ^ (t + gr2) * z := by
          have h3S : (S : ℤ) * 3 ≠ 0 := by omega
          apply mul_left_cancel₀ h3S
          calc (S : ℤ) * 3 * y = (S : ℤ) * (3 * y) := by ring
            _ = U + (B : ℤ) ^ (t + gr2) * ((S : ℤ) * (3 * z)) := hSy_eq
            _ = (S : ℤ) * 3 * (A + (B : ℤ) ^ (t + gr2) * z) := by dsimp only [U]; ring
        by_contra hzle
        have hzle1 : z ≤ -1 := by omega
        have hBpow_pos : (0 : ℤ) < (B : ℤ) ^ (t + gr2) := by positivity
        have : (B : ℤ) ^ (t + gr2) * z ≤ -((B : ℤ) ^ (t + gr2)) := by
          have h1 : (B : ℤ) ^ (t + gr2) * z ≤ (B : ℤ) ^ (t + gr2) * (-1) :=
            Int.mul_le_mul_of_nonneg_left hzle1 (le_of_lt hBpow_pos)
          linarith
        omega
      have hSz_ne : (S : ℤ) * (3 * z) ≠ 0 := mul_ne_zero (by omega) (mul_ne_zero (by decide) hzne)
      have hwt_Sz : 1 ≤ sWeight B ((S : ℤ) * (3 * z)) := sWeight_pos hB3 hSz_ne
      have hwt_U : 1 ≤ sWeight B U := sWeight_pos hB3 hUne
      have hlen_c : c.length + 1 + (rest2.length + 1) = (c ++ (C, d₂) :: rest2).length + 1 := by simp; omega
      have hnot_skip : (decide (fuel = 0) || decide (W < srcW + 2) || decide (W < outW + 2)) = false := by
        simp [show fuel ≠ 0 by simp at hrf; omega,
              show ¬ W < srcW + 2 by omega,
              show ¬ W < outW + 2 by rw [hSy_wt] at houtTotW; omega]
      have hcont := hck.2
      simp only [hnot_skip, Bool.false_eq_true, ↓reduceIte] at hcont
      have hU_wt_le : sWeight B U ≤ W - 1 := by rw [hSy_wt] at houtTotW; omega
      have hu_has := (sb_has_upEntry hB hev hW hup hd₁ hd₁ne hsp.1 (by omega) hU_wt_le).1
      have hk_lt : keySB B C d₁ c < (C * (B + 1)) ^ (W - srcW - 1) :=
        lt_of_lt_of_le (keySB_lt_stride_pow hB hev hC1 hd₁ (fun p hp => ⟨(hsp.1 p hp).1, le_of_lt (hsp.1 p hp).2.1, (hsp.1 p hp).2.2.1⟩))
          (Nat.pow_le_pow_right (Nat.mul_pos hC1 (Nat.succ_pos B)) (by omega))
      have hcu := SBUpBst.allLt_of_has hcont hu_has hk_lt
      have hnot_w1 : ¬ W < srcW + (c.length + 1) + 1 := by omega
      have hnot_w2 : ¬ W < outW + sWeight B ((S : ℤ) * (3 * sbChunkVal B d₁ c)) + 1 := by
        change ¬ W < outW + sWeight B U + 1; omega
      simp only [hnot_w1, hnot_w2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcu
      have hgap_ge : 1 ≤ prevTop + gr - prevShift + sVal B U - prevOutTop := by omega
      have hgap_lo : min C (C + prevTop + sVal B U - (prevShift + prevOutTop)) ≤
          min (prevTop + gr - prevShift + sVal B U - prevOutTop) C :=
        Nat.le_min.mpr ⟨by omega, Nat.min_le_left _ _⟩
      have hnext := checkRange_sound hcu hgap_lo (Nat.min_le_right _ _)
      rw [keySBAppend_step_keySB, keySBAppend_step_keySB] at hnext
      set K := basePos + (prevTop + gr - prevShift)
      set U_new : ℤ := U_prev + (B : ℤ) ^ K * U
      have htop_Up_lt : sTop B U_prev < K := by rw [hUp_top]; omega
      obtain ⟨hUnew_ne, _, _, hUnew_top, _⟩ := s_isolation hB3 hUp_ne hUne htop_Up_lt
      have hUnew_dig : sdig B U_new ≠ 0 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ K by omega)
        dsimp only [U_new]
        rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc, sdig_add_mul]
        exact hUp_dig
      have henc_U := sEncode_sound (C := C) hB3 hUne
      have hUnew_r := sRealizes_concat hB3 hC1 hUp_r henc_U hgap_ge
      obtain ⟨hUstr_eq, _, _, hUstr_wt, _⟩ := sStrip_spec hB3 hUne
      have henc_U_len : (sEncode B C U).2.length + 1 = sWeight B U := by
        have := (sRealizes_props hB3 hC1 henc_U).2.2.1; rw [hUstr_wt] at this; exact this.symm
      have hexp : sTop B U_prev + (prevTop + gr - prevShift + sVal B U - prevOutTop) = K + sVal B U :=
        hUp_top ▸ sb_exp_add_helper hslack (by omega : 3 ≤ gr)
      rw [hexp, pow_add, mul_assoc, ← hUstr_eq] at hUnew_r
      have htot_eq : U_prev + (B : ℤ) ^ K * ((S : ℤ) * (3 * y)) =
          U_new + (B : ℤ) ^ (K + (t + gr2 - 0)) * ((S : ℤ) * (3 * z)) := by
        rw [hSy_eq, Nat.sub_zero, pow_add]; dsimp only [U_new]; ring
      have hsrcW_new : srcW + (c.length + 1) = (srcRest ++ (C, d₁) :: c).length + 1 := by
        simp [hsrcW]; omega
      have houtW_new : outW + sWeight B U =
          (outRest ++ (min (prevTop + gr - prevShift + sVal B U - prevOutTop) C, (sEncode B C U).1) :: (sEncode B C U).2).length + 1 := by
        simp [houtW, ← henc_U_len]; omega
      have hrem_tot : srcW + (c.length + 1) + (rest2.length + 1) ≤ W := by omega
      have hrem_out : outW + sWeight B U + sWeight B ((S : ℤ) * (3 * z)) ≤ W := by
        rw [hSy_wt] at houtTotW; omega
      have hrem_fuel : rest2.length + 1 ≤ fuel := by
        simp at hrf; omega
      obtain ⟨outD0', outRest', hreal', hrank'⟩ :=
        ih (basePos := K) (prevTop := t) (prevShift := 0) (prevOutTop := sTop B U) (gr := gr2)
          hnext hz hz_pos
          hsrcW_new houtW_new (by omega) (by omega)
          hrem_tot hrem_out hrem_fuel
          hgr2C (Nat.zero_le _) (by simpa using hUtop) hUnew_ne hUnew_top hUnew_dig hUnew_r
      refine ⟨outD0', outRest', ?_, ?_⟩
      · rwa [htot_eq]
      · rw [hr_eq]; simpa [List.append_assoc] using hrank'

/-- Pure-`ℕ` bottom-chunk enumerator tracking `curKey` & `lastPos` incrementally
(ZERO list allocations, and skips negative last digits on `w = W` leaves!). -/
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
        f (keySBStep B C curKey g (H + k)) true nxt.1 nxt.2 nt (w + 1)
  | rem + 2, curKey, lastPos, neg, mag, top, w =>
    f curKey lastPos neg mag top w &&
    checkRange 1 (C - 1) fun g =>
      let nt := top + g
      let pw := B ^ nt
      sbCheckAllEnc B fun e dneg dmag =>
        let nxt := snAdd neg mag dneg (dmag * pw)
        sbAllBotFromNat B C f (rem + 1) (keySBStep B C curKey g e) (!dneg) nxt.1 nxt.2 nt (w + 1)

theorem sbAllBotFromNat_sound {B C : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0)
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
            have := (sdig_even_bounds hB hev d).2; rwa [hp.2.2.1] at this
          have hk_val : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (le_of_lt hd_pos)
          have h1 := checkRange_sound h.2 hp.1 (by omega)
          have h2 := checkRange_sound h1 (g := d.toNat) (by omega) (by omega)
          have he_d : B / 2 + d.toNat = encSDig B d := by unfold encSDig; omega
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
        have h2 := sbCheckAllEnc_sound hB hev h1 hp.2.2.1 hp.2.2.2
        set nxt := snAdd neg mag (decide (d < 0)) (d.natAbs * B ^ (top + g))
        have hpos_tl : tl.length = rem' + 1 → ∀ q, tl.getLast? = some q → 0 < q.2 := by
          intro htlen q hq
          have hne : tl ≠ [] := by intro h0; subst h0; simp at htlen
          have hgl : ((g, d) :: tl).getLast? = some q := by
            cases tl with
            | nil => exact absurd rfl hne
            | cons _ _ => exact hq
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

/-- Single-pass positive-integer key & weight-cap checker (ZERO `List`, ZERO `sStrip`, early-exit `> W`)! -/
def sKeyPosRest (B H C : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | _, 0, acc, _, _ => some acc
  | maxExtra, f + 1, acc, gap, n =>
    if n == 0 then some acc
    else
      let st := sStepPos B H n
      if st.1 == H then sKeyPosRest B H C maxExtra f acc (gap + 1) st.2
      else match maxExtra with
        | 0 => none
        | me + 1 => sKeyPosRest B H C me f (keySBStep B C acc (min gap C) st.1) 1 st.2

/-- Single-pass key computation for odd positive `y` when `sWeight B y ≤ W` (`none` if `> W`). -/
def sKeyPosOdd (B H C W y : ℕ) : Option ℕ :=
  let st := sStepPos B H y
  sKeyPosRest B H C (W - 1) y st.1 1 st.2

private theorem sKeyPosRest_eq {B C : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) :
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
      obtain ⟨hdig, hq, h0⟩ := sStep_spec_both hB hev false n
      simp only [Bool.false_eq_true, ↓reduceIte, snVal] at hdig hq h0
      have hlt := squot_natAbs_lt (by omega : 3 ≤ B) hnz
      have hqnat : (sStepPos B (B / 2) n).2 = (squot B (n : ℤ)).natAbs := by
        rw [← hq]; exact (Int.natAbs_natCast _).symm
      have hwrec := sWeight_rec (by omega : 3 ≤ B) hnz
      rw [← hq] at hwrec
      by_cases hsd : sdig B (n : ℤ) = 0
      · have he : (sStepPos B (B / 2) n).1 = B / 2 := h0.mpr hsd
        simp only [hn0, hnz, he, hsd, ↓reduceIte, ← hq]
        simp only [hsd, ↓reduceIte, zero_add] at hwrec
        exact ih maxExtra acc (gap + 1) (sStepPos B (B / 2) n).2 (by omega) (by omega)
      · have he : (sStepPos B (B / 2) n).1 ≠ B / 2 := fun h => hsd (h0.mp h)
        simp only [hn0, hnz, he, hsd, ↓reduceIte]
        simp only [hsd, ↓reduceIte] at hwrec
        cases maxExtra with
        | zero => omega
        | succ me =>
          simp only [List.map_cons, keySBAppend_cons, hdig, ← hq]
          exact ih me (keySBStep B C acc (min gap C) (encSDig B (sdig B (n : ℤ)))) 1
            (sStepPos B (B / 2) n).2 (by omega) (by omega)

private theorem sKeyPosOdd_eq {B C W y : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) (hW : 1 ≤ W)
    (hy_pos : 0 < y) (hy_odd : y % 2 = 1) (hw : sWeight B (y : ℤ) ≤ W) :
    sKeyPosOdd B (B / 2) C W y = some (keySB B C (sEncode B C (y : ℤ)).1 (sEncode B C (y : ℤ)).2) := by
  have hy_ne : (y : ℤ) ≠ 0 := by omega
  have hy_dig : sdig B (y : ℤ) ≠ 0 := by
    intro h0; have := sdig_mod_two hev (y : ℤ); rw [h0] at this; omega
  obtain ⟨hdig, hq, _⟩ := sStep_spec_both hB hev false y
  simp only [Bool.false_eq_true, ↓reduceIte, snVal] at hdig hq
  have hlt := squot_natAbs_lt (by omega : 3 ≤ B) hy_ne
  have hqnat : (sStepPos B (B / 2) y).2 = (squot B (y : ℤ)).natAbs := by
    rw [← hq]; exact (Int.natAbs_natCast _).symm
  have hwrec := sWeight_rec (by omega : 3 ≤ B) hy_ne
  simp only [hy_dig, ↓reduceIte] at hwrec
  rw [← hq] at hwrec
  unfold sKeyPosOdd; dsimp only
  rw [sKeyPosRest_eq hB hev y (W - 1) (sStepPos B (B / 2) y).1 1 (sStepPos B (B / 2) y).2 (by omega) (by omega)]
  congr 1
  unfold sEncode; dsimp only
  rw [sStrip_of_sdig_ne_zero hy_dig, hdig, hq,
    sEncodeAux_eq (by omega : 3 ≤ B) (f₁ := y) (f₂ := (y : ℤ).natAbs) (by omega) (by omega),
    keySBAppend_eq_keySBNat, keySBNat_eq_keySB]

/-- **100% Pure-`ℕ` Key-Accumulating Single-Pass Bottom-Chunk Checker** (ZERO `ℤ` ops, ZERO leaf lists!). -/
def checkSBBotNat (B b W C : ℕ) (tree : RankBst) (ups : ℕ → SBUpBst × SBUpBst)
    (srcKey : ℕ) (lastPos neg : Bool) (mag top w : ℕ) : Bool :=
  let H := B / 2
  let okR1 :=
    if !lastPos || neg || mag ≤ 1 then true
    else
      let y := syracuseStep mag
      if y ≤ 1 then true
      else match sKeyPosOdd B H C W y with
        | none => true
        | some ky => decide (tree.get ky < tree.get srcKey)
  let okGe2 :=
    if W ≤ w then true
    else
      let t0 := snAdd neg (3 * mag) false 1
      let v := twoVal t0.2
      let sAmag := stripTwos t0.2
      let wA := sWeightNatAux B H t0.1 sAmag sAmag
      if W ≤ wA then true
      else
        let uShift := v / b
        let r := v % b
        let sh := uShift + if r = 0 then 0 else 1
        let encA := sEncodeNat B H C t0.1 sAmag
        let topA := sTopNatAux B H t0.1 sAmag sAmag
        let (upReg, upTop) := ups r
        checkSBChunksNat B W C tree upReg upTop srcKey w (keySBNat B C encA.1 encA.2) wA top sh topA (W - w)
  okR1 && okGe2

/-- Check ALL bottom chunks of weight `1 .. W` for a fixed odd encoded digit `(e₀, neg, mag)`. -/
def checkSBBotRowNat (B b W C : ℕ) (tree : RankBst) (ups : ℕ → SBUpBst × SBUpBst)
    (e₀ : ℕ) (neg : Bool) (mag : ℕ) : Bool :=
  sbAllBotFromNat B C (checkSBBotNat B b W C tree ups) (W - 1) e₀ (!neg) neg mag 0 1

/-- **Unified Soundness of `checkSBBotNat`** (covers ALL `B = 2^b ≥ 4`, `W ≥ 2`, `C ≥ 3`)! -/
theorem checkSBBotNat_sound {B b W C : ℕ} (hB : B = 2 ^ b) (hb : 2 ≤ b) (hC : 3 ≤ C) (hW : 2 ≤ W)
    {tree : RankBst} {ups : ℕ → SBUpBst × SBUpBst}
    (hups : ∀ r < b, sbAllUpOkNat B W C (if r = 0 then 1 else 2 ^ (b - r)) (ups r).1 (ups r).2 = true)
    (hbots : sbCheckOddEnc B (checkSBBotRowNat B b W C tree ups) = true) :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℕ},
      x % 2 = 1 → 1 < x →
      SRealizes B C d₀ rest (x : ℤ) → rest.length + 1 ≤ W →
      1 < syracuseStep x → sWeight B (syracuseStep x : ℤ) ≤ W →
      ∃ d₀' rest', SRealizes B C d₀' rest' (syracuseStep x : ℤ) ∧
        rest'.length + 1 ≤ W ∧
        tree.get (keySB B C d₀' rest') < tree.get (keySB B C d₀ rest) := by
  have hB4 : 4 ≤ B := by
    rw [hB]; exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hb)
  have hB3 : 3 ≤ B := by omega
  have hC1 : 1 ≤ C := by omega
  have hBeven : B % 2 = 0 := by
    rw [hB]; obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b by omega)
    rw [he, pow_add, pow_one]; omega
  have hB4div : B % 4 = 0 := by
    rw [hB]; obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hb
    rw [he, pow_add]; omega
  intro d₀ rest x hodd hgt hx hlen hsx_gt hsx_wt
  obtain ⟨hxne, hxdig, hxwt, hd₀, hd₀ne, hrest_p⟩ := sRealizes_props hB3 hC1 hx
  have hd₀_odd : d₀ % 2 ≠ 0 := by rw [← hxdig, sdig_mod_two hBeven]; omega
  have hrow := sbCheckOddEnc_sound hB4 hBeven hB4div hbots hd₀ hd₀_odd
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
    rw [hr_eq] at hx hlen
    have hx_eq : (x : ℤ) = sbChunkVal B d₀ c := sRealizes_no_cap (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.1⟩) hx
    have hlast_pos : 0 < (match c.getLast? with | none => d₀ | some p => p.2) := sRealizes_last_pos hB4 hC1 hx (by omega)
    have hpos_full : c.length = W - 1 → ∀ p, c.getLast? = some p → 0 < p.2 := by
      intro _ p hp; rw [hp] at hlast_pos; exact hlast_pos
    obtain ⟨neg', mag', hval', hbot⟩ := sbAllBotFromNat_sound hB4 hBeven (encSDig B d₀) (!decide (d₀ < 0)) c
      (decide (d₀ < 0)) d₀.natAbs 0 1 hrow (by omega) hsp.1 hpos_full
    have hval_x : snVal neg' mag' = (x : ℤ) := by
      rw [hval', hd0_sn, pow_zero, one_mul, ← sbChunkVal_eq_add_zero, ← hx_eq]
    have hneg_f : neg' = false := by
      cases neg'
      · rfl
      · simp [snVal] at hval_x; omega
    have hmag_x : mag' = x := by rw [hneg_f] at hval_x; simp [snVal] at hval_x; exact hval_x
    have hlp : (match c.getLast? with | none => !decide (d₀ < 0) | some p => decide (0 < p.2)) = true := by
      cases hgl : c.getLast? with
      | none => rw [hgl] at hlast_pos; dsimp only at hlast_pos; simp [show ¬ d₀ < 0 by omega]
      | some p => rw [hgl] at hlast_pos; dsimp only at hlast_pos; simp [hlast_pos]
    rw [keySBAppend_eq_keySBNat, keySBNat_eq_keySB, hlp, zero_add,
      show 1 + c.length = c.length + 1 by omega, hneg_f, hmag_x] at hbot
    unfold checkSBBotNat at hbot; dsimp only at hbot
    simp only [Bool.and_eq_true] at hbot
    have hR1 := hbot.1
    have hsx_odd : syracuseStep x % 2 = 1 := syracuseStep_mod_two x
    have hk_sx := sKeyPosOdd_eq (C := C) hB4 hBeven (by omega) (by omega) hsx_odd hsx_wt
    rw [hk_sx] at hR1
    simp only [Bool.not_true, Bool.false_or, show ¬ x ≤ 1 by omega,
      show ¬ syracuseStep x ≤ 1 by omega, ↓reduceIte, decide_eq_true_eq] at hR1
    have hsx_ne : (syracuseStep x : ℤ) ≠ 0 := by omega
    have hsx_dig : sdig B (syracuseStep x : ℤ) ≠ 0 := by
      intro h0; have := sdig_mod_two hBeven (syracuseStep x : ℤ); rw [h0] at this; omega
    have henc := sEncode_sound (C := C) hB3 hsx_ne
    rw [sStrip_of_sdig_ne_zero hsx_dig] at henc
    have henc_len : (sEncode B C (syracuseStep x : ℤ)).2.length + 1 ≤ W := by
      have := (sRealizes_props hB3 hC1 henc).2.2.1; omega
    refine ⟨_, _, henc, henc_len, ?_⟩
    rw [hr_eq]; exact hR1
  | some dr =>
    rcases dr with ⟨d₁, rest1⟩
    rw [hsplit] at hsp
    set c := (sbSplitFirst C rest).1
    obtain ⟨hr_eq, hd₁, hd₁ne, hrest1_p⟩ := hsp.2
    rw [hr_eq] at hx hlen
    have hc_len : c.length + 1 + (rest1.length + 1) = (c ++ (C, d₁) :: rest1).length + 1 := by simp; omega
    obtain ⟨ht0_ne, hsA_ne, hsA_dig, hsh_le, hsh_top, hS_pos, hS_le, gr, hgrC, y, hy, hyne, hsyr_eq, hsyr_wt⟩ :=
      sb_syr_carry_isolation hB hb hC (by omega : (0 : ℤ) < (x : ℤ))
        (fun p hp => ⟨(hsp.1 p hp).1, (hsp.1 p hp).2.1⟩) hx
    rw [Int.toNat_natCast] at hsyr_eq hsyr_wt
    set A := sbChunkVal B d₀ c
    set t := sbChunkTop c
    set t0 := 3 * A + 1
    set v := twoVal t0.natAbs
    set sA := t0 / (2 : ℤ) ^ v
    set uShift := v / b
    set r := v % b
    set sh := uShift + if r = 0 then 0 else 1
    set S := if r = 0 then 1 else 2 ^ (b - r)
    have hSy_ne : (S : ℤ) * (3 * y) ≠ 0 := mul_ne_zero (by omega) (mul_ne_zero (by decide) hyne)
    have hwt_Sy : 1 ≤ sWeight B ((S : ℤ) * (3 * y)) := sWeight_pos hB3 hSy_ne
    have hwt_sA : 1 ≤ sWeight B sA := sWeight_pos hB3 hsA_ne
    have hy_pos : 0 < y := by
      have hsA_lt : sA.natAbs < B ^ (t + gr - sh) := by
        have h3 := sb_three_mul_natAbs_lt hB4 sA
        have hpow : B ^ (sTop B sA + 1) ≤ B ^ (t + gr - sh) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      by_contra hyle
      have hyle1 : y ≤ -1 := by omega
      have hSy_le : (S : ℤ) * (3 * y) ≤ -1 := by
        have h1 : (S : ℤ) * (3 * y) ≤ (S : ℤ) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        linarith
      have hBpow_pos : (0 : ℤ) < (B : ℤ) ^ (t + gr - sh) := by positivity
      have : (B : ℤ) ^ (t + gr - sh) * ((S : ℤ) * (3 * y)) ≤ -((B : ℤ) ^ (t + gr - sh)) := by
        have h1 : (B : ℤ) ^ (t + gr - sh) * ((S : ℤ) * (3 * y)) ≤ (B : ℤ) ^ (t + gr - sh) * (-1) :=
          Int.mul_le_mul_of_nonneg_left hSy_le (le_of_lt hBpow_pos)
        linarith
      have hsA_lt_z : (sA.natAbs : ℤ) < (B : ℤ) ^ (t + gr - sh) := by exact_mod_cast hsA_lt
      have hsyr_pos : (0 : ℤ) < sA + (B : ℤ) ^ (t + gr - sh) * ((S : ℤ) * (3 * y)) := by
        rw [← hsyr_eq]; omega
      omega
    obtain ⟨neg', mag', hval', hbot⟩ := sbAllBotFromNat_sound hB4 hBeven (encSDig B d₀) (!decide (d₀ < 0)) c
      (decide (d₀ < 0)) d₀.natAbs 0 1 hrow (by omega) hsp.1 (by omega)
    have hval_A : snVal neg' mag' = A := by
      rw [hval', hd0_sn, pow_zero, one_mul, ← sbChunkVal_eq_add_zero]
    rw [keySBAppend_eq_keySBNat, keySBNat_eq_keySB, zero_add, show 1 + c.length = c.length + 1 by omega] at hbot
    unfold checkSBBotNat at hbot; dsimp only at hbot
    simp only [Bool.and_eq_true] at hbot
    have hGe2 := hbot.2
    -- Bridge `snAdd neg' (3 * mag') false 1` to `t0 = 3 * A + 1` and `(t0_sn.1, stripTwos t0_sn.2)` to `sA`!
    set t0_sn := snAdd neg' (3 * mag') false 1
    have ht0_sn_val : snVal t0_sn.1 t0_sn.2 = t0 := by
      rw [snAdd_val]; dsimp only [t0]; rw [← hval_A]
      cases neg' <;> simp [snVal]
    have ht0_sn_mag : t0_sn.2 = t0.natAbs := by rw [← ht0_sn_val, snVal_natAbs]
    have hsA_sn_val : snVal t0_sn.1 (stripTwos t0_sn.2) = sA := by
      obtain ⟨hmul, _, hnat⟩ := twoPow_mul_ediv_twoVal ht0_ne
      have h1 : (2 : ℤ) ^ v * snVal t0_sn.1 (stripTwos t0_sn.2) = t0 := by
        rw [← ht0_sn_val, ht0_sn_mag]
        have hm2 := twoVal_mul_stripTwos t0.natAbs
        cases htn : t0_sn.1 <;> simp only [snVal, Bool.false_eq_true, ↓reduceIte]
        · exact_mod_cast hm2
        · rw [mul_neg]; congr 1; exact_mod_cast hm2
      exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ v ≠ 0) (h1.trans hmul.symm)
    have hsA_sn_nat : stripTwos t0_sn.2 = sA.natAbs := by rw [← hsA_sn_val, snVal_natAbs]
    have hwA_eq : sWeightNatAux B (B / 2) t0_sn.1 (stripTwos t0_sn.2) (stripTwos t0_sn.2) = sWeight B sA := by
      rw [sWeightNatAux_eq hB4 hBeven, hsA_sn_val]; unfold sWeight; rw [hsA_sn_nat]
    have htopA_eq : sTopNatAux B (B / 2) t0_sn.1 (stripTwos t0_sn.2) (stripTwos t0_sn.2) = sTop B sA := by
      rw [sTopNatAux_eq hB4 hBeven, hsA_sn_val]; unfold sTop; rw [hsA_sn_nat]
    have hencA_eq : sEncodeNat B (B / 2) C t0_sn.1 (stripTwos t0_sn.2) =
        (encSDig B (sEncode B C sA).1, (sEncode B C sA).2.map (fun p => (p.1, encSDig B p.2))) := by
      rw [sEncodeNat_eq hB4 hBeven, hsA_sn_val]
    rw [hwA_eq, htopA_eq, hencA_eq, keySBNat_eq_keySB, ht0_sn_mag] at hGe2
    simp only [show ¬ W ≤ c.length + 1 by omega, show ¬ W ≤ sWeight B sA by omega, ↓reduceIte] at hGe2
    have hencA := sEncode_sound (C := C) hB3 hsA_ne
    rw [sStrip_of_sdig_ne_zero hsA_dig] at hencA
    have hencA_len : (sEncode B C sA).2.length + 1 = sWeight B sA :=
      (sRealizes_props hB3 hC1 hencA).2.2.1.symm
    have hup_r := hups r (Nat.mod_lt v (by omega))
    obtain ⟨outD0', outRest', hreal', hrank'⟩ :=
      checkSBChunksNat_sound hB4 hBeven hC hW hS_pos hS_le hup_r
        (basePos := 0) (prevTop := t) (prevShift := sh) (prevOutTop := sTop B sA) (gr := gr)
        hGe2 hy hy_pos rfl hencA_len.symm (by omega) (by omega)
        (by omega) (by omega) (by omega) hgrC hsh_le hsh_top hsA_ne (by simp) hsA_dig hencA
    rw [zero_add, ← hsyr_eq] at hreal'
    have hlen' : outRest'.length + 1 ≤ W := by
      have := (sRealizes_props hB3 hC1 hreal').2.2.1; omega
    refine ⟨outD0', outRest', hreal', hlen', ?_⟩
    rw [hr_eq]; exact hrank'

-- === Universal Strict-DAG All-Orbit Escape & ALL-K Cycle Contradiction ===

/-- **Universal Signed Base-`B` All-Orbit Escape Induction**! -/
theorem sb_escape_of_step {B C W M : ℕ} (hB : 3 ≤ B) (hC : 1 ≤ C) (hev : B % 2 = 0) {tree : RankBst}
    (hmax : tree.maxLe M = true)
    (hstep : ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℕ},
      x % 2 = 1 → 1 < x → SRealizes B C d₀ rest (x : ℤ) → rest.length + 1 ≤ W →
      1 < syracuseStep x → sWeight B (syracuseStep x : ℤ) ≤ W →
      ∃ d₀' rest', SRealizes B C d₀' rest' (syracuseStep x : ℤ) ∧
        rest'.length + 1 ≤ W ∧
        tree.get (keySB B C d₀' rest') < tree.get (keySB B C d₀ rest)) :
    ∀ {x : ℕ}, x % 2 = 1 → 1 < x →
      ∃ i ≤ M + 1, syracuseIter i x = 1 ∨ W + 1 ≤ sWeight B (syracuseIter i x : ℤ) := by
  have haux : ∀ (R : ℕ) (x : ℕ) (d₀ : ℤ) (rest : List (ℕ × ℤ)),
      x % 2 = 1 → 1 < x → SRealizes B C d₀ rest (x : ℤ) → rest.length + 1 ≤ W →
      tree.get (keySB B C d₀ rest) ≤ R →
      ∃ i ≤ R + 1, syracuseIter i x = 1 ∨ W + 1 ≤ sWeight B (syracuseIter i x : ℤ) := by
    intro R; induction R with
    | zero =>
      intro x d₀ rest hodd hgt hr hlen hrank
      by_cases h1 : syracuseStep x = 1
      · exact ⟨1, le_rfl, Or.inl (by rw [syracuseIter_succ, syracuseIter_zero]; exact h1)⟩
      · by_cases hw : sWeight B (syracuseStep x : ℤ) ≤ W
        · have hsx_gt : 1 < syracuseStep x := by have := syracuseStep_pos x; omega
          obtain ⟨_, _, _, _, hlt⟩ := hstep hodd hgt hr hlen hsx_gt hw
          omega
        · exact ⟨1, le_rfl, Or.inr (by rw [syracuseIter_succ, syracuseIter_zero]; omega)⟩
    | succ R ih =>
      intro x d₀ rest hodd hgt hr hlen hrank
      by_cases h1 : syracuseStep x = 1
      · exact ⟨1, by omega, Or.inl (by rw [syracuseIter_succ, syracuseIter_zero]; exact h1)⟩
      · by_cases hw : sWeight B (syracuseStep x : ℤ) ≤ W
        · have hsx_gt : 1 < syracuseStep x := by have := syracuseStep_pos x; omega
          obtain ⟨d₀', rest', hr', hlen', hlt⟩ := hstep hodd hgt hr hlen hsx_gt hw
          obtain ⟨i, hi, hres⟩ := ih (syracuseStep x) d₀' rest' (syracuseStep_mod_two x) hsx_gt hr' hlen' (by omega)
          exact ⟨i + 1, by omega, by simpa [syracuseIter_succ] using hres⟩
        · exact ⟨1, by omega, Or.inr (by rw [syracuseIter_succ, syracuseIter_zero]; omega)⟩
  intro x hodd hgt
  by_cases hw : sWeight B (x : ℤ) ≤ W
  · have hxne : (x : ℤ) ≠ 0 := by omega
    have hxdig : sdig B (x : ℤ) ≠ 0 := by
      intro h0; have := sdig_mod_two hev (x : ℤ); rw [h0] at this; omega
    have henc := sEncode_sound (C := C) hB hxne
    rw [sStrip_of_sdig_ne_zero hxdig] at henc
    have hlen : (sEncode B C (x : ℤ)).2.length + 1 ≤ W := by
      have := (sRealizes_props hB hC henc).2.2.1; omega
    exact haux M x _ _ hodd hgt henc hlen (RankBst.get_le_of_maxLe hmax _)
  · exact ⟨0, Nat.zero_le _, Or.inr (by simpa [syracuseIter_zero] using show W + 1 ≤ sWeight B (x : ℤ) by omega)⟩

/-- Convert any finite-step all-orbit escape bound into an unconditional ALL-`K` (`∀ K ≥ 1`)
nontrivial `3x + 1` cycle obstruction! -/
theorem all_K_cycle_of_escape {P : ℕ → Prop} {M : ℕ}
    (hesc : ∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ M, syracuseIter i x = 1 ∨ P (syracuseIter i x))
    {K n₀ : ℕ} (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, P (syracuseIter j n₀) := by
  have hper : ∀ m, syracuseIter m n₀ = syracuseIter (m % K) n₀ := by
    intro m
    have hmul : ∀ q, syracuseIter (q * K) n₀ = n₀ := by
      intro q; induction q with
      | zero => simp [syracuseIter_zero]
      | succ q ih => rw [Nat.succ_mul, syracuseIter_add, hcyc, ih]
    conv_lhs =>
      rw [← Nat.div_add_mod m K, add_comm, mul_comm K (m / K), syracuseIter_add, hmul]
  obtain ⟨i, _, hi⟩ := hesc n₀ hodd hgt
  rcases hi with h1 | hP
  · have hfix : ∀ t, syracuseIter t 1 = 1 := by
      intro t; induction t with
      | zero => rfl
      | succ t ih => rw [syracuseIter_succ, show syracuseStep 1 = 1 by decide, ih]
    have h1_cyc : syracuseIter (K - i % K) (syracuseIter (i % K) n₀) = n₀ := by
      rw [← syracuseIter_add, Nat.sub_add_cancel (le_of_lt (Nat.mod_lt i hK)), hcyc]
    rw [← hper i, h1, hfix] at h1_cyc
    omega
  · exact ⟨i % K, Nat.mod_lt i hK, by rwa [← hper i]⟩

end PureNatGMPEvaluatorAndSoundness

/-! ## §4. Verified Strict-DAG Rank Certificates & SIX Global Escape Theorems (`S4..S128`, Uniform `C = 3`) -/

section SignedBaseTwoPowBWorldRecords

private def s4Tree_p1 : RankBst :=
  (.N 853 1 (.N 428 2 (.N 289 10 (.N 244 26 (.N 49 5 (.N 24 24 (.N 19 4 (.L 18 1) (.L 23 4)) (.N 29 14 (.L 28 24) .E)) (.N 58 29 (.N 54 7 (.L 53 2) .E) (.N 243 3 (.L 59 29) .E))) (.N 274 2 (.N 253 7 (.N 249 14 (.L 248 9) .E) (.N 273 5 (.L 254 2) .E)) (.N 283 29 (.N 279 7 (.L 278 7) .E) (.N 288 3 (.L 284 29) .E)))) (.N 359 2 (.N 323 5 (.N 299 2 (.N 294 34 (.L 293 22) (.L 298 12)) (.N 319 9 (.L 318 23) .E)) (.N 353 2 (.N 349 22 (.L 348 10) .E) (.N 358 2 (.L 354 12) .E))) (.N 374 2 (.N 368 12 (.N 364 6 (.L 363 23) .E) (.N 373 2 (.L 369 2) .E)) (.N 398 2 (.N 394 2 (.L 393 13) .E) (.N 424 2 (.L 423 3) .E))))) (.N 748 29 (.N 699 24 (.N 444 2 (.N 438 3 (.N 433 2 (.L 429 2) (.L 434 2)) (.N 443 3 (.L 439 3) .E)) (.N 693 1 (.N 449 2 (.L 448 2) .E) (.N 698 4 (.L 694 4) .E))) (.N 733 29 (.N 724 5 (.N 704 14 (.L 703 24) .E) (.N 729 7 (.L 728 2) .E)) (.N 739 25 (.N 738 6 (.L 734 29) .E) (.N 744 17 (.L 743 27) .E)))) (.N 808 29 (.N 778 24 (.N 769 1 (.N 768 6 (.L 749 29) .E) (.N 774 4 (.L 773 4) .E)) (.N 799 27 (.N 798 5 (.L 779 24) .E) (.N 804 7 (.L 803 7) .E))) (.N 823 12 (.N 814 20 (.N 813 28 (.L 809 29) .E) (.N 819 34 (.L 818 7) .E)) (.N 844 26 (.N 843 28 (.L 824 2) .E) (.N 849 14 (.L 848 36) .E)))))) (.N 4104 29 (.N 3659 2 (.N 899 2 (.N 884 2 (.N 878 34 (.N 873 37 (.L 854 1) (.L 874 22)) (.N 883 19 (.L 879 12) .E)) (.N 893 3 (.N 889 5 (.L 888 8) .E) (.N 898 3 (.L 894 2) .E))) (.N 3629 1 (.N 3623 31 (.N 3619 21 (.L 3618 30) .E) (.N 3628 4 (.L 3624 4) .E)) (.N 3653 4 (.N 3649 12 (.L 3648 2) .E) (.N 3658 29 (.L 3654 29) .E)))) (.N 3768 1 (.N 3674 2 (.N 3668 5 (.N 3664 15 (.L 3663 18) .E) (.N 3673 3 (.L 3669 3) .E)) (.N 3723 10 (.N 3694 16 (.L 3693 13) .E) (.N 3739 1 (.L 3738 8) .E))) (.N 4074 14 (.N 4068 6 (.N 3814 1 (.L 3813 3) .E) (.N 4073 19 (.L 4069 31) .E)) (.N 4098 25 (.N 4079 2 (.L 4078 9) .E) (.N 4103 17 (.L 4099 27) .E))))) (.N 4324 2 (.N 4219 11 (.N 4144 16 (.N 4114 5 (.N 4109 9 (.L 4108 29) (.L 4113 6)) (.N 4143 28 (.L 4118 27) .E)) (.N 4189 5 (.N 4188 28 (.L 4173 20) .E) (.N 4218 8 (.L 4193 7) .E))) (.N 4294 9 (.N 4264 37 (.N 4263 23 (.L 4248 5) .E) (.N 4293 26 (.L 4268 22) .E)) (.N 4303 2 (.N 4299 7 (.L 4298 14) .E) (.N 4323 8 (.L 4304 2) .E)))) (.N 4398 5 (.N 4339 8 (.N 4333 1 (.N 4329 1 (.L 4328 12) .E) (.N 4338 16 (.L 4334 1) .E)) (.N 4348 1 (.N 4344 1 (.L 4343 17) .E) (.N 4368 28 (.L 4349 1) .E))) (.N 4743 13 (.N 4443 8 (.N 4414 10 (.L 4413 28) .E) (.N 4489 1 (.L 4488 1) .E)) (.N 4773 1 (.N 4748 3 (.L 4744 11) .E) (.N 4778 1 (.L 4774 6) .E)))))))

private def s4Tree_p2 : RankBst :=
  (.N 10414 10 (.N 5943 1 (.N 5458 1 (.N 5388 1 (.N 5238 28 (.N 4818 1 (.N 4784 1 (.L 4783 1) (.L 4788 2)) (.N 5223 8 (.L 5193 16) .E)) (.N 5313 1 (.N 5268 1 (.L 5239 5) .E) (.N 5343 1 (.L 5314 1) .E))) (.N 5428 1 (.N 5419 2 (.N 5418 9 (.L 5389 1) .E) (.N 5424 1 (.L 5423 1) .E)) (.N 5449 1 (.N 5448 13 (.L 5429 1) .E) (.N 5454 1 (.L 5453 1) .E)))) (.N 5613 1 (.N 5474 1 (.N 5468 1 (.N 5463 1 (.L 5459 1) (.L 5464 1)) (.N 5473 1 (.L 5469 1) .E)) (.N 5538 1 (.N 5523 1 (.L 5493 2) .E) (.N 5568 1 (.L 5539 1) .E))) (.N 5899 2 (.N 5869 2 (.N 5868 3 (.L 5614 1) .E) (.N 5898 1 (.L 5873 2) .E)) (.N 5908 1 (.N 5904 1 (.L 5903 1) .E) (.N 5913 2 (.L 5909 1) .E))))) (.N 6593 1 (.N 6548 1 (.N 6439 1 (.N 6364 2 (.N 6348 2 (.L 6318 2) (.L 6363 2)) (.N 6438 1 (.L 6393 1) .E)) (.N 6514 1 (.N 6513 1 (.L 6468 1) .E) (.N 6544 2 (.L 6543 3) .E))) (.N 6578 1 (.N 6554 1 (.N 6553 1 (.L 6549 1) .E) (.N 6574 1 (.L 6573 3) .E)) (.N 6584 1 (.N 6583 1 (.L 6579 1) .E) (.N 6589 1 (.L 6588 1) .E)))) (.N 10369 26 (.N 6663 1 (.N 6599 1 (.N 6598 1 (.L 6594 1) .E) (.N 6648 1 (.L 6618 2) .E)) (.N 6738 1 (.N 6693 1 (.L 6664 1) .E) (.N 10368 3 (.L 6739 1) .E))) (.N 10399 2 (.N 10378 7 (.N 10374 14 (.L 10373 9) .E) (.N 10398 5 (.L 10379 2) .E)) (.N 10408 29 (.N 10404 7 (.L 10403 7) .E) (.N 10413 3 (.L 10409 29) .E)))))) (.N 10869 17 (.N 10553 2 (.N 10484 2 (.N 10448 5 (.N 10424 2 (.N 10419 34 (.L 10418 22) (.L 10423 12)) (.N 10444 9 (.L 10443 23) .E)) (.N 10478 2 (.N 10474 22 (.L 10473 10) .E) (.N 10483 2 (.L 10479 12) .E))) (.N 10499 2 (.N 10493 12 (.N 10489 6 (.L 10488 23) .E) (.N 10498 2 (.L 10494 2) .E)) (.N 10523 2 (.N 10519 2 (.L 10518 13) .E) (.N 10549 2 (.L 10548 3) .E)))) (.N 10823 4 (.N 10568 3 (.N 10559 2 (.N 10558 2 (.L 10554 2) .E) (.N 10564 3 (.L 10563 3) .E)) (.N 10574 2 (.N 10573 2 (.L 10569 2) .E) (.N 10819 4 (.L 10818 1) .E))) (.N 10854 7 (.N 10829 14 (.N 10828 24 (.L 10824 24) .E) (.N 10853 2 (.L 10849 5) .E)) (.N 10863 6 (.N 10859 29 (.L 10858 29) .E) (.N 10868 27 (.L 10864 25) .E))))) (.N 10978 1 (.N 10933 29 (.N 10903 24 (.N 10894 1 (.N 10874 29 (.L 10873 29) (.L 10893 6)) (.N 10899 4 (.L 10898 4) .E)) (.N 10924 27 (.N 10923 5 (.L 10904 24) .E) (.N 10929 7 (.L 10928 7) .E))) (.N 10948 12 (.N 10939 20 (.N 10938 28 (.L 10934 29) .E) (.N 10944 34 (.L 10943 7) .E)) (.N 10969 26 (.N 10968 28 (.L 10949 2) .E) (.N 10974 14 (.L 10973 36) .E)))) (.N 11023 3 (.N 11008 19 (.N 10999 22 (.N 10998 37 (.L 10979 1) .E) (.N 11004 12 (.L 11003 34) .E)) (.N 11014 5 (.N 11013 8 (.L 11009 2) .E) (.N 11019 2 (.L 11018 3) .E))) (.N 11053 2 (.N 11044 19 (.N 11043 31 (.L 11024 2) .E) (.N 11049 9 (.L 11048 14) .E)) (.N 11074 32 (.N 11073 8 (.L 11054 4) .E) (.N 11079 4 (.L 11078 12) .E)))))))

private def s4Tree_p3 : RankBst :=
  (.N 13109 1 (.N 12018 28 (.N 11504 24 (.N 11164 1 (.N 11099 2 (.N 11093 10 (.N 11088 11 (.L 11084 2) (.L 11089 15)) (.N 11098 3 (.L 11094 2) .E)) (.N 11148 15 (.N 11119 31 (.L 11118 3) .E) (.N 11163 18 (.L 11149 17) .E))) (.N 11239 1 (.N 11223 1 (.N 11194 3 (.L 11193 1) .E) (.N 11238 1 (.L 11224 1) .E)) (.N 11498 9 (.N 11494 6 (.L 11493 8) .E) (.N 11503 24 (.L 11499 4) .E)))) (.N 11673 6 (.N 11538 3 (.N 11529 19 (.N 11524 12 (.L 11523 32) (.L 11528 4)) (.N 11534 2 (.L 11533 2) .E)) (.N 11598 10 (.N 11568 3 (.L 11539 5) .E) (.N 11643 23 (.L 11613 23) .E))) (.N 11978 17 (.N 11944 9 (.N 11943 11 (.L 11688 13) .E) (.N 11974 10 (.L 11973 25) .E)) (.N 11984 2 (.N 11983 2 (.L 11979 29) .E) (.N 11989 15 (.L 11988 3) .E))))) (.N 12624 1 (.N 12209 1 (.N 12169 4 (.N 12123 1 (.N 12063 28 (.L 12048 20) (.L 12093 1)) (.N 12168 16 (.L 12138 23) .E)) (.N 12203 3 (.N 12199 32 (.L 12198 30) .E) (.N 12208 1 (.L 12204 1) .E))) (.N 12318 1 (.N 12243 18 (.N 12214 10 (.L 12213 33) .E) (.N 12288 1 (.L 12273 1) .E)) (.N 12618 13 (.N 12363 1 (.L 12348 1) .E) (.N 12623 31 (.L 12619 21) .E)))) (.N 12723 1 (.N 12654 1 (.N 12648 1 (.N 12629 1 (.L 12628 1) .E) (.N 12653 1 (.L 12649 12) .E)) (.N 12663 18 (.N 12659 1 (.L 12658 1) .E) (.N 12693 1 (.L 12664 15) .E))) (.N 13069 31 (.N 12798 1 (.N 12768 1 (.L 12738 1) .E) (.N 13068 16 (.L 12813 1) .E)) (.N 13103 1 (.N 13099 1 (.L 13098 25) .E) (.N 13108 1 (.L 13104 1) .E)))))) (.N 54438 1 (.N 54243 30 (.N 13328 1 (.N 13248 1 (.N 13173 1 (.N 13114 5 (.L 13113 18) (.L 13143 1)) (.N 13218 1 (.L 13188 1) .E)) (.N 13294 2 (.N 13293 11 (.L 13263 1) .E) (.N 13324 1 (.L 13323 13) .E))) (.N 13368 5 (.N 13334 1 (.N 13333 1 (.L 13329 1) .E) (.N 13339 1 (.L 13338 1) .E)) (.N 13443 1 (.N 13413 1 (.L 13398 1) .E) (.N 13488 1 (.L 13473 1) .E)))) (.N 54288 35 (.N 54273 27 (.N 54249 2 (.N 54248 14 (.L 54244 6) .E) (.N 54254 1 (.L 54253 2) .E)) (.N 54279 2 (.N 54278 19 (.L 54274 17) .E) (.N 54284 2 (.L 54283 2) .E))) (.N 54318 4 (.N 54294 1 (.N 54293 3 (.L 54289 1) .E) (.N 54299 1 (.L 54298 1) .E)) (.N 54363 1 (.N 54348 4 (.L 54319 2) .E) (.N 54393 1 (.L 54364 1) .E))))) (.N 54873 1 (.N 54734 1 (.N 54704 2 (.N 54698 9 (.N 54693 33 (.L 54439 1) (.L 54694 31)) (.N 54703 2 (.L 54699 14) .E)) (.N 54728 1 (.N 54724 27 (.L 54723 5) .E) (.N 54733 1 (.L 54729 1) .E))) (.N 54798 1 (.N 54743 7 (.N 54739 1 (.L 54738 11) .E) (.N 54769 4 (.L 54768 1) .E)) (.N 54818 1 (.N 54814 1 (.L 54813 1) .E) (.N 54844 1 (.L 54843 1) .E)))) (.N 54953 1 (.N 54923 9 (.N 54893 1 (.N 54889 1 (.L 54888 1) .E) (.N 54919 3 (.L 54918 16) .E)) (.N 54929 1 (.N 54928 1 (.L 54924 1) .E) (.N 54949 10 (.L 54948 30) .E))) (.N 54993 5 (.N 54959 1 (.N 54958 1 (.L 54954 1) .E) (.N 54964 3 (.L 54963 2) .E)) (.N 55068 1 (.N 55039 1 (.L 55038 3) .E) (.N 55114 1 (.L 55113 2) .E)))))))

private def s4Tree_p4 : RankBst :=
  (.N 65013 1 (.N 62148 32 (.N 61453 1 (.N 61038 13 (.N 56493 1 (.N 55848 1 (.N 55398 1 (.L 55369 1) (.L 55413 1)) (.N 56089 1 (.L 56073 1) .E)) (.N 60993 8 (.N 57214 1 (.L 57198 1) .E) (.N 61023 32 (.L 60994 6) .E))) (.N 61188 1 (.N 61113 1 (.N 61068 6 (.L 61039 32) .E) (.N 61143 1 (.L 61114 1) .E)) (.N 61444 14 (.N 61443 11 (.L 61189 1) .E) (.N 61449 2 (.L 61448 3) .E)))) (.N 61564 1 (.N 61483 2 (.N 61474 10 (.N 61473 15 (.L 61454 1) .E) (.N 61479 3 (.L 61478 2) .E)) (.N 61489 15 (.N 61488 3 (.L 61484 2) .E) (.N 61563 1 (.L 61518 18) .E))) (.N 61713 11 (.N 61639 1 (.N 61638 1 (.L 61593 1) .E) (.N 61698 8 (.L 61668 1) .E)) (.N 61773 15 (.N 61718 10 (.L 61714 25) .E) (.N 62119 2 (.L 62118 30) .E))))) (.N 64443 1 (.N 63723 1 (.N 62843 1 (.N 62823 8 (.N 62598 10 (.L 62163 3) (.L 62793 26)) (.N 62839 25 (.L 62838 6) .E)) (.N 63244 1 (.N 63243 13 (.L 62898 5) .E) (.N 63288 1 (.L 63273 1) .E))) (.N 64023 2 (.N 63963 16 (.N 63948 13 (.L 63918 26) .E) (.N 63968 1 (.L 63964 2) .E)) (.N 64398 15 (.N 64369 16 (.L 64368 18) .E) (.N 64414 1 (.L 64413 1) .E)))) (.N 64848 30 (.N 64818 21 (.N 64518 1 (.N 64489 1 (.L 64488 1) .E) (.N 64564 1 (.L 64563 1) .E)) (.N 64824 1 (.N 64823 4 (.L 64819 31) .E) (.N 64829 1 (.L 64828 1) .E))) (.N 64863 1 (.N 64854 1 (.N 64853 7 (.L 64849 27) .E) (.N 64859 1 (.L 64858 1) .E)) (.N 64938 1 (.N 64893 11 (.L 64864 1) .E) (.N 64968 1 (.L 64939 1) .E)))))) (.N 77868 1 (.N 71118 13 (.N 65164 1 (.N 65094 1 (.N 65088 2 (.N 65043 31 (.L 65014 1) (.L 65073 4)) (.N 65093 1 (.L 65089 8) .E)) (.N 65118 2 (.N 65099 1 (.L 65098 1) .E) (.N 65163 1 (.L 65148 1) .E))) (.N 65973 2 (.N 65239 1 (.N 65238 1 (.L 65193 1) .E) (.N 65943 5 (.L 65493 20) .E)) (.N 66618 1 (.N 66214 3 (.L 66198 2) .E) (.N 67339 1 (.L 67323 1) .E)))) (.N 71598 1 (.N 71154 1 (.N 71148 1 (.N 71123 2 (.L 71119 2) .E) (.N 71153 1 (.L 71149 1) .E)) (.N 71163 1 (.N 71159 1 (.L 71158 1) .E) (.N 71568 1 (.L 71193 1) .E))) (.N 71718 1 (.N 71643 1 (.N 71614 1 (.L 71613 1) .E) (.N 71689 1 (.L 71688 1) .E)) (.N 71793 2 (.N 71764 1 (.L 71763 1) .E) (.N 72243 1 (.L 71823 2) .E))))) (.N 81699 1 (.N 81273 1 (.N 79714 1 (.N 78589 2 (.N 78348 3 (.L 78318 1) (.L 78573 2)) (.N 79698 1 (.L 78993 1) .E)) (.N 80839 1 (.N 80823 1 (.L 80118 1) .E) (.N 81244 1 (.L 81243 1) .E))) (.N 81393 1 (.N 81318 1 (.N 81289 1 (.L 81288 1) .E) (.N 81364 1 (.L 81363 1) .E)) (.N 81693 1 (.N 81439 1 (.L 81438 1) .E) (.N 81698 1 (.L 81694 2) .E)))) (.N 81813 1 (.N 81729 1 (.N 81723 3 (.N 81704 1 (.L 81703 1) .E) (.N 81728 1 (.L 81724 1) .E)) (.N 81738 1 (.N 81734 1 (.L 81733 1) .E) (.N 81768 1 (.L 81739 1) .E))) (.N 81948 1 (.N 81888 1 (.N 81843 1 (.L 81814 1) .E) (.N 81918 3 (.L 81889 1) .E)) (.N 81968 1 (.N 81964 1 (.L 81963 1) .E) (.N 81973 1 (.L 81969 1) .E)))))))

private def s4Tree_p5 : RankBst :=
  (.N 99723 1 (.N 97714 1 (.N 88038 1 (.N 83493 1 (.N 82114 1 (.N 82039 1 (.N 82023 1 (.L 81993 1) (.L 82038 1)) (.N 82113 1 (.L 82068 1) .E)) (.N 82848 1 (.N 82818 1 (.L 82368 2) .E) (.N 83089 1 (.L 83073 1) .E))) (.N 88023 1 (.N 87993 3 (.N 84214 1 (.L 84198 1) .E) (.N 87998 2 (.L 87994 2) .E)) (.N 88029 1 (.N 88028 1 (.L 88024 1) .E) (.N 88034 1 (.L 88033 1) .E)))) (.N 88698 2 (.N 88563 1 (.N 88488 1 (.N 88443 1 (.L 88068 1) (.L 88473 1)) (.N 88518 1 (.L 88489 1) .E)) (.N 88638 1 (.N 88593 1 (.L 88564 1) .E) (.N 88668 2 (.L 88639 1) .E))) (.N 95464 2 (.N 95193 1 (.N 94743 1 (.L 89118 1) .E) (.N 95448 2 (.L 95223 2) .E)) (.N 96589 1 (.N 96573 1 (.L 95868 1) .E) (.N 97698 1 (.L 96993 1) .E))))) (.N 98614 1 (.N 98569 2 (.N 98238 1 (.N 98163 1 (.N 98119 1 (.L 98118 1) (.L 98148 1)) (.N 98193 1 (.L 98164 1) .E)) (.N 98313 1 (.N 98268 1 (.L 98239 1) .E) (.N 98568 1 (.L 98314 1) .E))) (.N 98599 1 (.N 98578 1 (.N 98574 1 (.L 98573 1) .E) (.N 98598 3 (.L 98579 1) .E)) (.N 98608 1 (.N 98604 1 (.L 98603 1) .E) (.N 98613 1 (.L 98609 1) .E)))) (.N 98844 1 (.N 98764 1 (.N 98689 1 (.N 98688 1 (.L 98643 1) .E) (.N 98763 1 (.L 98718 1) .E)) (.N 98838 1 (.N 98823 1 (.L 98793 3) .E) (.N 98843 1 (.L 98839 1) .E))) (.N 98914 1 (.N 98868 1 (.N 98849 1 (.L 98848 1) .E) (.N 98913 1 (.L 98898 1) .E)) (.N 98989 1 (.N 98988 1 (.L 98943 1) .E) (.N 99693 1 (.L 99243 2) .E)))))) (.N 156048 20 (.N 155569 16 (.N 155524 12 (.N 155494 21 (.N 101073 1 (.N 99964 1 (.L 99948 1) (.L 100368 1)) (.N 155493 30 (.L 101089 1) .E)) (.N 155503 4 (.N 155499 4 (.L 155498 31) .E) (.N 155523 2 (.L 155504 1) .E))) (.N 155539 15 (.N 155533 29 (.N 155529 29 (.L 155528 4) .E) (.N 155538 18 (.L 155534 2) .E)) (.N 155548 3 (.N 155544 3 (.L 155543 5) .E) (.N 155568 13 (.L 155549 2) .E)))) (.N 155954 2 (.N 155689 1 (.N 155614 1 (.N 155613 8 (.L 155598 10) .E) (.N 155688 3 (.L 155643 1) .E)) (.N 155948 19 (.N 155944 31 (.L 155943 6) .E) (.N 155953 9 (.L 155949 14) .E))) (.N 155984 9 (.N 155978 17 (.N 155974 27 (.L 155973 25) .E) (.N 155983 29 (.L 155979 29) .E)) (.N 155993 27 (.N 155989 5 (.L 155988 6) .E) (.N 156019 16 (.L 156018 28) .E))))) (.N 156219 1 (.N 156174 7 (.N 156138 23 (.N 156093 8 (.N 156064 5 (.L 156063 28) (.L 156068 7)) (.N 156123 5 (.L 156094 11) .E)) (.N 156168 26 (.N 156143 22 (.L 156139 37) .E) (.N 156173 14 (.L 156169 9) .E))) (.N 156204 1 (.N 156198 8 (.N 156179 2 (.L 156178 2) .E) (.N 156203 12 (.L 156199 2) .E)) (.N 156213 16 (.N 156209 1 (.L 156208 1) .E) (.N 156218 17 (.L 156214 8) .E)))) (.N 156623 3 (.N 156289 10 (.N 156243 28 (.N 156224 1 (.L 156223 1) .E) (.N 156288 28 (.L 156273 5) .E)) (.N 156364 1 (.N 156363 1 (.L 156318 8) .E) (.N 156619 11 (.L 156618 13) .E))) (.N 156659 1 (.N 156653 1 (.N 156649 6 (.L 156648 1) .E) (.N 156658 1 (.L 156654 1) .E)) (.N 157068 16 (.N 156693 1 (.L 156663 2) .E) (.N 157113 28 (.L 157098 8) .E)))))))

private def s4Tree_p6 : RankBst :=
  (.N 162323 5 (.N 158314 1 (.N 157368 2 (.N 157323 13 (.N 157293 9 (.N 157218 1 (.N 157188 1 (.L 157143 1) (.L 157189 1)) (.N 157264 1 (.L 157263 1) .E)) (.N 157299 1 (.N 157298 1 (.L 157294 2) .E) (.N 157304 1 (.L 157303 1) .E))) (.N 157338 1 (.N 157329 1 (.N 157328 1 (.L 157324 1) .E) (.N 157334 1 (.L 157333 1) .E)) (.N 157344 1 (.N 157343 1 (.L 157339 1) .E) (.N 157349 1 (.L 157348 1) .E)))) (.N 157778 1 (.N 157489 1 (.N 157414 1 (.N 157413 1 (.L 157398 1) .E) (.N 157488 1 (.L 157443 1) .E)) (.N 157748 2 (.N 157744 2 (.L 157743 3) .E) (.N 157774 2 (.L 157773 1) .E))) (.N 158193 2 (.N 157784 1 (.N 157783 1 (.L 157779 1) .E) (.N 157818 1 (.L 157788 2) .E)) (.N 158239 2 (.N 158238 2 (.L 158223 2) .E) (.N 158313 1 (.L 158268 1) .E))))) (.N 158539 1 (.N 158454 1 (.N 158424 1 (.N 158418 3 (.N 158388 1 (.L 158343 1) (.L 158389 1)) (.N 158423 1 (.L 158419 2) .E)) (.N 158448 3 (.N 158429 1 (.L 158428 1) .E) (.N 158453 1 (.L 158449 1) .E))) (.N 158469 1 (.N 158463 1 (.N 158459 1 (.L 158458 1) .E) (.N 158468 1 (.L 158464 1) .E)) (.N 158493 2 (.N 158474 1 (.L 158473 1) .E) (.N 158538 1 (.L 158523 1) .E)))) (.N 162278 7 (.N 162248 9 (.N 158614 1 (.N 158613 1 (.L 158568 1) .E) (.N 162244 26 (.L 162243 3) .E)) (.N 162254 2 (.N 162253 7 (.L 162249 14) .E) (.N 162274 2 (.L 162273 5) .E))) (.N 162293 22 (.N 162284 29 (.N 162283 29 (.L 162279 7) .E) (.N 162289 10 (.L 162288 3) .E)) (.N 162299 2 (.N 162298 12 (.L 162294 34) .E) (.N 162319 9 (.L 162318 23) .E)))))) (.N 162778 24 (.N 162444 2 (.N 162393 13 (.N 162363 23 (.N 162354 12 (.N 162349 22 (.L 162348 10) (.L 162353 2)) (.N 162359 2 (.L 162358 2) .E)) (.N 162369 2 (.N 162368 12 (.L 162364 6) .E) (.N 162374 2 (.L 162373 2) .E))) (.N 162429 2 (.N 162423 3 (.N 162398 2 (.L 162394 2) .E) (.N 162428 2 (.L 162424 2) .E)) (.N 162438 3 (.N 162434 2 (.L 162433 2) .E) (.N 162443 3 (.L 162439 3) .E)))) (.N 162733 29 (.N 162699 24 (.N 162693 1 (.N 162449 2 (.L 162448 2) .E) (.N 162698 4 (.L 162694 4) .E)) (.N 162724 5 (.N 162704 14 (.L 162703 24) .E) (.N 162729 7 (.L 162728 2) .E))) (.N 162748 29 (.N 162739 25 (.N 162738 6 (.L 162734 29) .E) (.N 162744 17 (.L 162743 27) .E)) (.N 162769 1 (.N 162768 6 (.L 162749 29) .E) (.N 162774 4 (.L 162773 4) .E))))) (.N 162884 2 (.N 162824 2 (.N 162809 29 (.N 162803 7 (.N 162798 5 (.L 162779 24) (.L 162799 27)) (.N 162808 29 (.L 162804 7) .E)) (.N 162818 7 (.N 162814 20 (.L 162813 28) .E) (.N 162823 12 (.L 162819 34) .E))) (.N 162854 1 (.N 162848 36 (.N 162844 26 (.L 162843 28) .E) (.N 162853 1 (.L 162849 14) .E)) (.N 162878 34 (.N 162874 22 (.L 162873 37) .E) (.N 162883 19 (.L 162879 12) .E)))) (.N 162929 4 (.N 162899 2 (.N 162893 3 (.N 162889 5 (.L 162888 8) .E) (.N 162898 3 (.L 162894 2) .E)) (.N 162923 14 (.N 162919 19 (.L 162918 31) .E) (.N 162928 2 (.L 162924 9) .E))) (.N 162959 2 (.N 162953 12 (.N 162949 32 (.L 162948 8) .E) (.N 162958 19 (.L 162954 4) .E)) (.N 162968 10 (.N 162964 15 (.L 162963 11) .E) (.N 162973 3 (.L 162969 2) .E)))))))

private def s4Tree_p7 : RankBst :=
  (.N 165123 1 (.N 164044 4 (.N 163413 3 (.N 163368 8 (.N 163068 1 (.N 163024 17 (.N 162994 31 (.L 162993 3) (.L 163023 15)) (.N 163039 1 (.L 163038 18) .E)) (.N 163099 1 (.N 163098 1 (.L 163069 3) .E) (.N 163114 1 (.L 163113 1) .E))) (.N 163398 32 (.N 163374 4 (.N 163373 9 (.L 163369 6) .E) (.N 163379 24 (.L 163378 24) .E)) (.N 163404 19 (.N 163403 4 (.L 163399 12) .E) (.N 163409 2 (.L 163408 2) .E)))) (.N 163854 29 (.N 163563 13 (.N 163488 23 (.N 163443 3 (.L 163414 5) (.L 163473 10)) (.N 163548 6 (.L 163518 23) .E)) (.N 163848 25 (.N 163819 9 (.L 163818 11) .E) (.N 163853 17 (.L 163849 10) .E))) (.N 163923 20 (.N 163863 3 (.N 163859 2 (.L 163858 2) .E) (.N 163893 28 (.L 163864 15) .E)) (.N 163998 1 (.N 163968 1 (.L 163938 28) .E) (.N 164043 16 (.L 164013 23) .E))))) (.N 164533 1 (.N 164223 1 (.N 164088 33 (.N 164079 1 (.N 164074 32 (.L 164073 30) (.L 164078 3)) (.N 164084 1 (.L 164083 1) .E)) (.N 164148 1 (.N 164118 18 (.L 164089 10) .E) (.N 164193 1 (.L 164163 1) .E))) (.N 164503 1 (.N 164494 21 (.N 164493 13 (.L 164238 1) .E) (.N 164499 1 (.L 164498 31) .E)) (.N 164524 12 (.N 164523 1 (.L 164504 1) .E) (.N 164529 1 (.L 164528 1) .E)))) (.N 164973 25 (.N 164613 1 (.N 164539 15 (.N 164538 18 (.L 164534 1) .E) (.N 164598 1 (.L 164568 1) .E)) (.N 164688 1 (.N 164673 1 (.L 164643 1) .E) (.N 164944 31 (.L 164943 16) .E))) (.N 164988 18 (.N 164979 1 (.N 164978 1 (.L 164974 1) .E) (.N 164984 1 (.L 164983 1) .E)) (.N 165048 1 (.N 165018 1 (.L 164989 5) .E) (.N 165093 1 (.L 165063 1) .E)))))) (.N 166218 1 (.N 165694 2 (.N 165273 1 (.N 165204 1 (.N 165198 13 (.N 165168 11 (.L 165138 1) (.L 165169 2)) (.N 165203 1 (.L 165199 1) .E)) (.N 165213 1 (.N 165209 1 (.L 165208 1) .E) (.N 165243 5 (.L 165214 1) .E))) (.N 165619 6 (.N 165348 1 (.N 165318 1 (.L 165288 1) .E) (.N 165618 13 (.L 165363 1) .E)) (.N 165663 6 (.N 165649 7 (.L 165648 32) .E) (.N 165693 1 (.L 165664 4) .E)))) (.N 166069 9 (.N 165769 1 (.N 165738 1 (.N 165724 2 (.L 165723 1) .E) (.N 165768 1 (.L 165739 1) .E)) (.N 165813 1 (.N 165799 1 (.L 165798 1) .E) (.N 166068 6 (.L 165814 1) .E))) (.N 166109 1 (.N 166103 1 (.N 166099 17 (.L 166098 30) .E) (.N 166108 1 (.L 166104 1) .E)) (.N 166143 11 (.N 166114 15 (.L 166113 33) .E) (.N 166188 1 (.L 166173 4) .E))))) (.N 166413 2 (.N 166333 1 (.N 166303 1 (.N 166294 3 (.N 166263 1 (.L 166248 1) (.L 166293 14)) (.N 166299 1 (.L 166298 2) .E)) (.N 166324 1 (.N 166323 3 (.L 166304 1) .E) (.N 166329 1 (.L 166328 2) .E))) (.N 166348 3 (.N 166339 15 (.N 166338 4 (.L 166334 1) .E) (.N 166344 2 (.L 166343 4) .E)) (.N 166369 4 (.N 166368 2 (.L 166349 2) .E) (.N 166399 2 (.L 166398 2) .E)))) (.N 167223 3 (.N 166488 1 (.N 166444 2 (.N 166443 1 (.L 166414 1) .E) (.N 166474 1 (.L 166473 1) .E)) (.N 166744 1 (.N 166743 2 (.L 166489 1) .E) (.N 167193 2 (.L 166788 8) .E))) (.N 167464 1 (.N 167418 9 (.N 167239 1 (.L 167224 1) .E) (.N 167449 1 (.L 167448 2) .E)) (.N 167913 1 (.N 167869 1 (.L 167868 1) .E) (.N 168348 1 (.L 168318 1) .E)))))))

private def s4Tree_p8 : RankBst :=
  (.N 184743 1 (.N 179569 14 (.N 172563 1 (.N 172399 34 (.N 172369 38 (.N 168574 1 (.N 168543 4 (.L 168364 1) (.L 168573 1)) (.N 172368 30 (.L 168589 1) .E)) (.N 172378 2 (.N 172374 19 (.L 172373 14) .E) (.N 172398 17 (.L 172379 2) .E))) (.N 172414 10 (.N 172408 2 (.N 172404 2 (.L 172403 19) .E) (.N 172413 8 (.L 172409 2) .E)) (.N 172488 1 (.N 172473 10 (.L 172443 13) .E) (.N 172548 1 (.L 172518 1) .E)))) (.N 173074 2 (.N 172938 1 (.N 172863 11 (.N 172848 15 (.L 172818 33) .E) (.N 172923 1 (.L 172893 18) .E)) (.N 173013 1 (.N 172998 1 (.L 172968 2) .E) (.N 173073 30 (.L 173043 26) .E))) (.N 175098 1 (.N 173973 8 (.N 173493 8 (.L 173089 25) .E) (.N 174618 13 (.L 174198 13) .E)) (.N 179119 6 (.N 179118 35 (.L 175323 3) .E) (.N 179568 7 (.L 179163 13) .E))))) (.N 182494 3 (.N 179748 1 (.N 179613 2 (.N 179604 3 (.N 179599 3 (.L 179598 25) (.L 179603 3)) (.N 179609 2 (.L 179608 2) .E)) (.N 179673 1 (.N 179643 1 (.L 179614 1) .E) (.N 179718 1 (.L 179688 1) .E))) (.N 180723 10 (.N 179838 11 (.N 179823 5 (.L 179763 1) .E) (.N 180243 30 (.L 179839 3) .E)) (.N 181848 1 (.N 181368 1 (.L 180948 1) .E) (.N 182493 3 (.L 182073 1) .E)))) (.N 183018 2 (.N 182978 2 (.N 182944 3 (.N 182943 2 (.L 182538 3) .E) (.N 182974 4 (.L 182973 30) .E)) (.N 182984 1 (.N 182983 1 (.L 182979 1) .E) (.N 182989 1 (.L 182988 1) .E))) (.N 183198 1 (.N 183093 1 (.N 183063 1 (.L 183048 1) .E) (.N 183138 1 (.L 183123 1) .E)) (.N 183618 2 (.N 183214 5 (.L 183213 2) .E) (.N 184323 1 (.L 184098 1) .E)))))) (.N 196478 1 (.N 189738 1 (.N 189283 1 (.N 189253 1 (.N 189244 2 (.N 185448 1 (.L 185223 1) (.L 189243 30)) (.N 189249 1 (.L 189248 2) .E)) (.N 189274 1 (.N 189273 1 (.L 189254 1) .E) (.N 189279 1 (.L 189278 1) .E))) (.N 189363 1 (.N 189289 1 (.N 189288 1 (.L 189284 1) .E) (.N 189348 1 (.L 189318 1) .E)) (.N 189438 1 (.N 189423 1 (.L 189393 1) .E) (.N 189723 1 (.L 189693 1) .E)))) (.N 190848 1 (.N 189888 1 (.N 189813 1 (.N 189798 1 (.L 189768 1) .E) (.N 189873 1 (.L 189843 1) .E)) (.N 189949 1 (.N 189948 3 (.L 189918 2) .E) (.N 190368 1 (.L 189964 1) .E))) (.N 195994 1 (.N 191973 1 (.N 191493 1 (.L 191073 1) .E) (.N 195993 1 (.L 192198 1) .E)) (.N 196444 14 (.N 196443 1 (.L 196038 1) .E) (.N 196474 1 (.L 196473 25) .E))))) (.N 199819 2 (.N 196713 11 (.N 196548 1 (.N 196488 1 (.N 196483 1 (.L 196479 1) (.L 196484 1)) (.N 196518 1 (.L 196489 1) .E)) (.N 196623 1 (.N 196593 1 (.L 196563 1) .E) (.N 196698 20 (.L 196638 1) .E))) (.N 198723 1 (.N 197598 1 (.N 197118 1 (.L 196714 25) .E) (.N 198243 1 (.L 197823 1) .E)) (.N 199369 1 (.N 199368 1 (.L 198948 1) .E) (.N 199818 1 (.L 199413 1) .E)))) (.N 199968 1 (.N 199859 1 (.N 199853 1 (.N 199849 1 (.L 199848 13) .E) (.N 199858 1 (.L 199854 1) .E)) (.N 199893 1 (.N 199864 1 (.L 199863 1) .E) (.N 199938 1 (.L 199923 1) .E))) (.N 200493 2 (.N 200073 1 (.N 200013 1 (.L 199998 1) .E) (.N 200089 1 (.L 200088 1) .E)) (.N 201618 1 (.N 201198 1 (.L 200973 1) .E) (.N 202323 1 (.L 202098 1) .E)))))))

private def s4Tree : RankBst :=
  (.N 81974 1 (.N 11083 19 (.N 4779 1 s4Tree_p1 s4Tree_p2) (.N 55368 20 s4Tree_p3 s4Tree_p4)) (.N 162974 2 (.N 157114 5 s4Tree_p5 s4Tree_p6) (.N 168349 1 s4Tree_p7 s4Tree_p8)))

private def s4UpReg0 : SBUpBst :=
  (.N 3654 ⟨1, [(1, 1), (1, 3), (2, 4)], 4, 4, 4, 5, 0, 3, [(2, 4), (2, 4), (1, 3)]⟩ (.N 693 ⟨3, [(1, 1), (1, 3)], 2, 3, 3, 2, 0, 1, [(1, 4), (1, 4)]⟩ (.N 69 ⟨4, [(2, 4)], 2, 2, 4, 3, 0, 4, [(1, 3), (1, 4), (1, 3)]⟩ (.N 48 ⟨3, [(1, 3)], 1, 2, 2, 2, 0, 1, [(2, 3)]⟩ (.N 19 ⟨1, [(1, 4)], 1, 2, 3, 2, 0, 3, [(1, 3), (1, 3)]⟩ (.N 4 ⟨4, [], 0, 1, 2, 1, 0, 4, [(1, 3)]⟩ (.N 3 ⟨3, [], 0, 1, 2, 1, 0, 1, [(1, 3)]⟩ (.L 1 ⟨1, [], 0, 1, 2, 1, 0, 3, [(1, 1)]⟩) .E) (.N 18 ⟨1, [(1, 3)], 1, 2, 2, 1, 0, 3, [(1, 4)]⟩ (.L 16 ⟨1, [(1, 1)], 1, 2, 2, 2, 0, 3, [(2, 1)]⟩) .E)) (.N 24 ⟨1, [(2, 4)], 2, 2, 4, 3, 0, 3, [(1, 1), (1, 4), (1, 3)]⟩ (.N 23 ⟨1, [(2, 3)], 2, 2, 4, 3, 0, 3, [(1, 1), (1, 1), (1, 3)]⟩ (.L 21 ⟨1, [(2, 1)], 2, 2, 4, 3, 0, 3, [(1, 1), (1, 3), (1, 1)]⟩) .E) (.L 46 ⟨3, [(1, 1)], 1, 2, 3, 2, 0, 1, [(1, 4), (1, 1)]⟩))) (.N 61 ⟨4, [(1, 1)], 1, 2, 3, 2, 0, 4, [(1, 4), (1, 1)]⟩ (.N 53 ⟨3, [(2, 3)], 2, 2, 4, 3, 0, 1, [(1, 3), (1, 1), (1, 3)]⟩ (.N 51 ⟨3, [(2, 1)], 2, 2, 4, 3, 0, 1, [(1, 3), (1, 3), (1, 1)]⟩ (.L 49 ⟨3, [(1, 4)], 1, 2, 3, 2, 0, 1, [(1, 1), (1, 4)]⟩) .E) (.L 54 ⟨3, [(2, 4)], 2, 2, 4, 3, 0, 1, [(1, 3), (1, 4), (1, 3)]⟩)) (.N 66 ⟨4, [(2, 1)], 2, 2, 4, 3, 0, 4, [(1, 3), (1, 3), (1, 1)]⟩ (.N 64 ⟨4, [(1, 4)], 1, 2, 3, 2, 0, 4, [(1, 1), (1, 4)]⟩ (.L 63 ⟨4, [(1, 3)], 1, 2, 2, 2, 0, 4, [(2, 3)]⟩) .E) (.L 68 ⟨4, [(2, 3)], 2, 2, 4, 3, 0, 4, [(1, 3), (1, 1), (1, 3)]⟩)))) (.N 278 ⟨1, [(1, 3), (2, 3)], 3, 3, 4, 4, 0, 3, [(1, 4), (2, 1), (1, 3)]⟩ (.N 249 ⟨1, [(1, 1), (2, 4)], 3, 3, 4, 4, 0, 3, [(2, 1), (1, 4), (1, 3)]⟩ (.N 244 ⟨1, [(1, 1), (1, 4)], 2, 3, 3, 3, 0, 3, [(2, 3), (1, 3)]⟩ (.N 243 ⟨1, [(1, 1), (1, 3)], 2, 3, 2, 2, 0, 3, [(2, 4)]⟩ (.L 241 ⟨1, [(1, 1), (1, 1)], 2, 3, 2, 3, 0, 3, [(3, 1)]⟩) .E) (.N 248 ⟨1, [(1, 1), (2, 3)], 3, 3, 4, 4, 0, 3, [(2, 1), (1, 1), (1, 3)]⟩ (.L 246 ⟨1, [(1, 1), (2, 1)], 3, 3, 4, 4, 0, 3, [(2, 1), (1, 3), (1, 1)]⟩) .E)) (.N 274 ⟨1, [(1, 3), (1, 4)], 2, 3, 4, 3, 0, 3, [(1, 4), (1, 4), (1, 3)]⟩ (.N 273 ⟨1, [(1, 3), (1, 3)], 2, 3, 4, 3, 0, 3, [(1, 4), (1, 1), (1, 3)]⟩ (.L 271 ⟨1, [(1, 3), (1, 1)], 2, 3, 4, 3, 0, 3, [(1, 4), (1, 3), (1, 1)]⟩) .E) (.L 276 ⟨1, [(1, 3), (2, 1)], 3, 3, 4, 4, 0, 3, [(1, 4), (2, 3), (1, 1)]⟩))) (.N 316 ⟨1, [(2, 1), (1, 1)], 3, 3, 4, 4, 0, 3, [(1, 1), (1, 3), (2, 1)]⟩ (.N 288 ⟨1, [(1, 4), (1, 3)], 2, 3, 3, 3, 0, 3, [(1, 3), (2, 3)]⟩ (.N 286 ⟨1, [(1, 4), (1, 1)], 2, 3, 4, 3, 0, 3, [(1, 3), (1, 4), (1, 1)]⟩ (.L 279 ⟨1, [(1, 3), (2, 4)], 3, 3, 4, 4, 0, 3, [(1, 4), (2, 4), (1, 3)]⟩) .E) (.L 289 ⟨1, [(1, 4), (1, 4)], 2, 3, 4, 3, 0, 3, [(1, 3), (1, 1), (1, 4)]⟩)) (.N 363 ⟨1, [(2, 4), (1, 3)], 3, 3, 4, 4, 0, 3, [(1, 1), (1, 4), (2, 3)]⟩ (.N 348 ⟨1, [(2, 3), (1, 3)], 3, 3, 4, 4, 0, 3, [(1, 1), (1, 1), (2, 3)]⟩ (.L 318 ⟨1, [(2, 1), (1, 3)], 3, 3, 4, 3, 0, 3, [(1, 1), (1, 3), (1, 4)]⟩) .E) (.L 691 ⟨3, [(1, 1), (1, 1)], 2, 3, 3, 3, 0, 1, [(1, 4), (2, 1)]⟩))))) (.N 951 ⟨4, [(1, 3), (2, 1)], 3, 3, 4, 4, 0, 4, [(2, 3), (1, 3), (1, 1)]⟩ (.N 766 ⟨3, [(2, 1), (1, 1)], 3, 3, 4, 4, 0, 1, [(1, 3), (1, 3), (2, 1)]⟩ (.N 728 ⟨3, [(1, 3), (2, 3)], 3, 3, 4, 4, 0, 1, [(2, 3), (1, 1), (1, 3)]⟩ (.N 723 ⟨3, [(1, 3), (1, 3)], 2, 3, 2, 3, 0, 1, [(3, 3)]⟩ (.N 721 ⟨3, [(1, 3), (1, 1)], 2, 3, 3, 3, 0, 1, [(2, 4), (1, 1)]⟩ (.L 694 ⟨3, [(1, 1), (1, 4)], 2, 3, 4, 3, 0, 1, [(1, 4), (1, 3), (1, 3)]⟩) .E) (.N 726 ⟨3, [(1, 3), (2, 1)], 3, 3, 4, 4, 0, 1, [(2, 3), (1, 3), (1, 1)]⟩ (.L 724 ⟨3, [(1, 3), (1, 4)], 2, 3, 3, 3, 0, 1, [(2, 1), (1, 4)]⟩) .E)) (.N 738 ⟨3, [(1, 4), (1, 3)], 2, 3, 4, 3, 0, 1, [(1, 1), (1, 3), (1, 3)]⟩ (.N 736 ⟨3, [(1, 4), (1, 1)], 2, 3, 3, 2, 0, 1, [(1, 1), (1, 1)]⟩ (.L 729 ⟨3, [(1, 3), (2, 4)], 3, 3, 4, 4, 0, 1, [(2, 3), (1, 4), (1, 3)]⟩) .E) (.L 739 ⟨3, [(1, 4), (1, 4)], 2, 3, 3, 3, 0, 1, [(1, 1), (2, 4)]⟩))) (.N 918 ⟨4, [(1, 1), (1, 3)], 2, 3, 3, 2, 0, 4, [(1, 4), (1, 4)]⟩ (.N 813 ⟨3, [(2, 4), (1, 3)], 3, 3, 4, 4, 0, 1, [(1, 3), (1, 4), (2, 3)]⟩ (.N 798 ⟨3, [(2, 3), (1, 3)], 3, 3, 4, 4, 0, 1, [(1, 3), (1, 1), (2, 3)]⟩ (.L 768 ⟨3, [(2, 1), (1, 3)], 3, 3, 4, 3, 0, 1, [(1, 3), (1, 3), (1, 4)]⟩) .E) (.L 916 ⟨4, [(1, 1), (1, 1)], 2, 3, 3, 3, 0, 4, [(1, 4), (2, 1)]⟩)) (.N 948 ⟨4, [(1, 3), (1, 3)], 2, 3, 2, 3, 0, 4, [(3, 3)]⟩ (.N 946 ⟨4, [(1, 3), (1, 1)], 2, 3, 3, 3, 0, 4, [(2, 4), (1, 1)]⟩ (.L 919 ⟨4, [(1, 1), (1, 4)], 2, 3, 4, 3, 0, 4, [(1, 4), (1, 3), (1, 3)]⟩) .E) (.L 949 ⟨4, [(1, 3), (1, 4)], 2, 3, 3, 3, 0, 4, [(2, 1), (1, 4)]⟩)))) (.N 3618 ⟨1, [(1, 1), (1, 1), (1, 3)], 3, 4, 2, 3, 0, 3, [(3, 4)]⟩ (.N 991 ⟨4, [(2, 1), (1, 1)], 3, 3, 4, 4, 0, 4, [(1, 3), (1, 3), (2, 1)]⟩ (.N 961 ⟨4, [(1, 4), (1, 1)], 2, 3, 3, 2, 0, 4, [(1, 1), (1, 1)]⟩ (.N 954 ⟨4, [(1, 3), (2, 4)], 3, 3, 4, 4, 0, 4, [(2, 3), (1, 4), (1, 3)]⟩ (.L 953 ⟨4, [(1, 3), (2, 3)], 3, 3, 4, 4, 0, 4, [(2, 3), (1, 1), (1, 3)]⟩) .E) (.N 964 ⟨4, [(1, 4), (1, 4)], 2, 3, 3, 3, 0, 4, [(1, 1), (2, 4)]⟩ (.L 963 ⟨4, [(1, 4), (1, 3)], 2, 3, 4, 3, 0, 4, [(1, 1), (1, 3), (1, 3)]⟩) .E)) (.N 1038 ⟨4, [(2, 4), (1, 3)], 3, 3, 4, 4, 0, 4, [(1, 3), (1, 4), (2, 3)]⟩ (.N 1023 ⟨4, [(2, 3), (1, 3)], 3, 3, 4, 4, 0, 4, [(1, 3), (1, 1), (2, 3)]⟩ (.L 993 ⟨4, [(2, 1), (1, 3)], 3, 3, 4, 3, 0, 4, [(1, 3), (1, 3), (1, 4)]⟩) .E) (.L 3616 ⟨1, [(1, 1), (1, 1), (1, 1)], 3, 4, 2, 4, 0, 3, [(3, 1)]⟩))) (.N 3646 ⟨1, [(1, 1), (1, 3), (1, 1)], 3, 4, 4, 4, 0, 3, [(2, 4), (1, 3), (1, 1)]⟩ (.N 3623 ⟨1, [(1, 1), (1, 1), (2, 3)], 4, 4, 4, 5, 0, 3, [(3, 1), (1, 1), (1, 3)]⟩ (.N 3621 ⟨1, [(1, 1), (1, 1), (2, 1)], 4, 4, 4, 5, 0, 3, [(3, 1), (1, 3), (1, 1)]⟩ (.L 3619 ⟨1, [(1, 1), (1, 1), (1, 4)], 3, 4, 3, 4, 0, 3, [(3, 3), (1, 3)]⟩) .E) (.L 3624 ⟨1, [(1, 1), (1, 1), (2, 4)], 4, 4, 4, 5, 0, 3, [(3, 1), (1, 4), (1, 3)]⟩)) (.N 3651 ⟨1, [(1, 1), (1, 3), (2, 1)], 4, 4, 4, 5, 0, 3, [(2, 4), (2, 3), (1, 1)]⟩ (.N 3649 ⟨1, [(1, 1), (1, 3), (1, 4)], 3, 4, 4, 4, 0, 3, [(2, 4), (1, 4), (1, 3)]⟩ (.L 3648 ⟨1, [(1, 1), (1, 3), (1, 3)], 3, 4, 4, 4, 0, 3, [(2, 4), (1, 1), (1, 3)]⟩) .E) (.L 3653 ⟨1, [(1, 1), (1, 3), (2, 3)], 4, 4, 4, 5, 0, 3, [(2, 4), (2, 1), (1, 3)]⟩)))))) (.N 10864 ⟨3, [(1, 3), (1, 4), (1, 4)], 3, 4, 3, 4, 0, 1, [(2, 1), (2, 4)]⟩ (.N 4336 ⟨1, [(1, 4), (1, 4), (1, 1)], 3, 4, 4, 3, 0, 3, [(1, 3), (1, 1), (1, 1)]⟩ (.N 4113 ⟨1, [(1, 3), (1, 4), (1, 3)], 3, 4, 4, 4, 0, 3, [(1, 4), (1, 4), (2, 3)]⟩ (.N 3723 ⟨1, [(1, 1), (2, 3), (1, 3)], 4, 4, 4, 5, 0, 3, [(2, 1), (1, 1), (2, 3)]⟩ (.N 3664 ⟨1, [(1, 1), (1, 4), (1, 4)], 3, 4, 4, 4, 0, 3, [(2, 3), (1, 1), (1, 4)]⟩ (.N 3663 ⟨1, [(1, 1), (1, 4), (1, 3)], 3, 4, 3, 4, 0, 3, [(2, 3), (2, 3)]⟩ (.L 3661 ⟨1, [(1, 1), (1, 4), (1, 1)], 3, 4, 4, 4, 0, 3, [(2, 3), (1, 4), (1, 1)]⟩) .E) (.N 3693 ⟨1, [(1, 1), (2, 1), (1, 3)], 4, 4, 4, 4, 0, 3, [(2, 1), (1, 3), (1, 4)]⟩ (.L 3691 ⟨1, [(1, 1), (2, 1), (1, 1)], 4, 4, 4, 5, 0, 3, [(2, 1), (1, 3), (2, 1)]⟩) .E)) (.N 4068 ⟨1, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 3, 0, 3, [(1, 4), (1, 3), (1, 4)]⟩ (.N 4066 ⟨1, [(1, 3), (1, 1), (1, 1)], 3, 4, 4, 4, 0, 3, [(1, 4), (1, 3), (2, 1)]⟩ (.L 3738 ⟨1, [(1, 1), (2, 4), (1, 3)], 4, 4, 4, 5, 0, 3, [(2, 1), (1, 4), (2, 3)]⟩) .E) (.L 4098 ⟨1, [(1, 3), (1, 3), (1, 3)], 3, 4, 4, 4, 0, 3, [(1, 4), (1, 1), (2, 3)]⟩))) (.N 4291 ⟨1, [(1, 4), (1, 1), (1, 1)], 3, 4, 4, 4, 0, 3, [(1, 3), (1, 4), (2, 1)]⟩ (.N 4173 ⟨1, [(1, 3), (2, 3), (1, 3)], 4, 4, 4, 5, 0, 3, [(1, 4), (2, 1), (2, 3)]⟩ (.N 4143 ⟨1, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 4, 0, 3, [(1, 4), (2, 3), (1, 4)]⟩ (.L 4141 ⟨1, [(1, 3), (2, 1), (1, 1)], 4, 4, 4, 5, 0, 3, [(1, 4), (2, 3), (2, 1)]⟩) .E) (.L 4188 ⟨1, [(1, 3), (2, 4), (1, 3)], 4, 4, 4, 5, 0, 3, [(1, 4), (2, 4), (2, 3)]⟩)) (.N 4323 ⟨1, [(1, 4), (1, 3), (1, 3)], 3, 4, 3, 4, 0, 3, [(1, 3), (3, 3)]⟩ (.N 4321 ⟨1, [(1, 4), (1, 3), (1, 1)], 3, 4, 4, 4, 0, 3, [(1, 3), (2, 4), (1, 1)]⟩ (.L 4293 ⟨1, [(1, 4), (1, 1), (1, 3)], 3, 4, 4, 3, 0, 3, [(1, 3), (1, 4), (1, 4)]⟩) .E) (.L 4324 ⟨1, [(1, 4), (1, 3), (1, 4)], 3, 4, 4, 4, 0, 3, [(1, 3), (2, 1), (1, 4)]⟩)))) (.N 10818 ⟨3, [(1, 3), (1, 1), (1, 3)], 3, 4, 3, 3, 0, 1, [(2, 4), (1, 4)]⟩ (.N 10366 ⟨3, [(1, 1), (1, 1), (1, 1)], 3, 4, 3, 4, 0, 1, [(1, 4), (3, 1)]⟩ (.N 4743 ⟨1, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 4, 0, 3, [(1, 1), (1, 3), (2, 4)]⟩ (.N 4741 ⟨1, [(2, 1), (1, 1), (1, 1)], 4, 4, 4, 5, 0, 3, [(1, 1), (1, 3), (3, 1)]⟩ (.L 4339 ⟨1, [(1, 4), (1, 4), (1, 4)], 3, 4, 4, 4, 0, 3, [(1, 3), (1, 1), (2, 4)]⟩) .E) (.N 5448 ⟨1, [(2, 4), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 3, [(1, 1), (1, 4), (3, 3)]⟩ (.L 5223 ⟨1, [(2, 3), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 3, [(1, 1), (1, 1), (3, 3)]⟩) .E)) (.N 10413 ⟨3, [(1, 1), (1, 4), (1, 3)], 3, 4, 4, 4, 0, 1, [(1, 4), (1, 3), (2, 3)]⟩ (.N 10369 ⟨3, [(1, 1), (1, 1), (1, 4)], 3, 4, 4, 4, 0, 1, [(1, 4), (2, 3), (1, 3)]⟩ (.L 10368 ⟨3, [(1, 1), (1, 1), (1, 3)], 3, 4, 3, 3, 0, 1, [(1, 4), (2, 4)]⟩) .E) (.L 10816 ⟨3, [(1, 3), (1, 1), (1, 1)], 3, 4, 3, 4, 0, 1, [(2, 4), (2, 1)]⟩))) (.N 10851 ⟨3, [(1, 3), (1, 3), (2, 1)], 4, 4, 4, 5, 0, 1, [(3, 3), (1, 3), (1, 1)]⟩ (.N 10848 ⟨3, [(1, 3), (1, 3), (1, 3)], 3, 4, 2, 4, 0, 1, [(3, 3)]⟩ (.N 10846 ⟨3, [(1, 3), (1, 3), (1, 1)], 3, 4, 3, 4, 0, 1, [(3, 4), (1, 1)]⟩ (.L 10819 ⟨3, [(1, 3), (1, 1), (1, 4)], 3, 4, 4, 4, 0, 1, [(2, 4), (1, 3), (1, 3)]⟩) .E) (.L 10849 ⟨3, [(1, 3), (1, 3), (1, 4)], 3, 4, 3, 4, 0, 1, [(3, 1), (1, 4)]⟩)) (.N 10861 ⟨3, [(1, 3), (1, 4), (1, 1)], 3, 4, 3, 3, 0, 1, [(2, 1), (1, 1)]⟩ (.N 10854 ⟨3, [(1, 3), (1, 3), (2, 4)], 4, 4, 4, 5, 0, 1, [(3, 3), (1, 4), (1, 3)]⟩ (.L 10853 ⟨3, [(1, 3), (1, 3), (2, 3)], 4, 4, 4, 5, 0, 1, [(3, 3), (1, 1), (1, 3)]⟩) .E) (.L 10863 ⟨3, [(1, 3), (1, 4), (1, 3)], 3, 4, 4, 4, 0, 1, [(2, 1), (1, 3), (1, 3)]⟩))))) (.N 14223 ⟨4, [(1, 3), (1, 3), (1, 3)], 3, 4, 2, 4, 0, 4, [(3, 3)]⟩ (.N 11973 ⟨3, [(2, 3), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 1, [(1, 3), (1, 1), (3, 3)]⟩ (.N 11086 ⟨3, [(1, 4), (1, 4), (1, 1)], 3, 4, 3, 3, 0, 1, [(1, 1), (2, 1)]⟩ (.N 10923 ⟨3, [(1, 3), (2, 3), (1, 3)], 4, 4, 4, 5, 0, 1, [(2, 3), (1, 1), (2, 3)]⟩ (.N 10893 ⟨3, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 4, 0, 1, [(2, 3), (1, 3), (1, 4)]⟩ (.L 10891 ⟨3, [(1, 3), (2, 1), (1, 1)], 4, 4, 4, 5, 0, 1, [(2, 3), (1, 3), (2, 1)]⟩) .E) (.N 11073 ⟨3, [(1, 4), (1, 3), (1, 3)], 3, 4, 4, 4, 0, 1, [(1, 1), (1, 3), (2, 3)]⟩ (.L 10938 ⟨3, [(1, 3), (2, 4), (1, 3)], 4, 4, 4, 5, 0, 1, [(2, 3), (1, 4), (2, 3)]⟩) .E)) (.N 11491 ⟨3, [(2, 1), (1, 1), (1, 1)], 4, 4, 4, 5, 0, 1, [(1, 3), (1, 3), (3, 1)]⟩ (.N 11089 ⟨3, [(1, 4), (1, 4), (1, 4)], 3, 4, 3, 4, 0, 1, [(1, 1), (3, 4)]⟩ (.L 11088 ⟨3, [(1, 4), (1, 4), (1, 3)], 3, 4, 4, 4, 0, 1, [(1, 1), (2, 3), (1, 3)]⟩) .E) (.L 11493 ⟨3, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 4, 0, 1, [(1, 3), (1, 3), (2, 4)]⟩))) (.N 13788 ⟨4, [(1, 1), (1, 4), (1, 3)], 3, 4, 4, 4, 0, 4, [(1, 4), (1, 3), (2, 3)]⟩ (.N 13743 ⟨4, [(1, 1), (1, 1), (1, 3)], 3, 4, 3, 3, 0, 4, [(1, 4), (2, 4)]⟩ (.N 13741 ⟨4, [(1, 1), (1, 1), (1, 1)], 3, 4, 3, 4, 0, 4, [(1, 4), (3, 1)]⟩ (.L 12198 ⟨3, [(2, 4), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 1, [(1, 3), (1, 4), (3, 3)]⟩) .E) (.L 13744 ⟨4, [(1, 1), (1, 1), (1, 4)], 3, 4, 4, 4, 0, 4, [(1, 4), (2, 3), (1, 3)]⟩)) (.N 14194 ⟨4, [(1, 3), (1, 1), (1, 4)], 3, 4, 4, 4, 0, 4, [(2, 4), (1, 3), (1, 3)]⟩ (.N 14193 ⟨4, [(1, 3), (1, 1), (1, 3)], 3, 4, 3, 3, 0, 4, [(2, 4), (1, 4)]⟩ (.L 14191 ⟨4, [(1, 3), (1, 1), (1, 1)], 3, 4, 3, 4, 0, 4, [(2, 4), (2, 1)]⟩) .E) (.L 14221 ⟨4, [(1, 3), (1, 3), (1, 1)], 3, 4, 3, 4, 0, 4, [(3, 4), (1, 1)]⟩)))) (.N 14298 ⟨4, [(1, 3), (2, 3), (1, 3)], 4, 4, 4, 5, 0, 4, [(2, 3), (1, 1), (2, 3)]⟩ (.N 14236 ⟨4, [(1, 3), (1, 4), (1, 1)], 3, 4, 3, 3, 0, 4, [(2, 1), (1, 1)]⟩ (.N 14228 ⟨4, [(1, 3), (1, 3), (2, 3)], 4, 4, 4, 5, 0, 4, [(3, 3), (1, 1), (1, 3)]⟩ (.N 14226 ⟨4, [(1, 3), (1, 3), (2, 1)], 4, 4, 4, 5, 0, 4, [(3, 3), (1, 3), (1, 1)]⟩ (.L 14224 ⟨4, [(1, 3), (1, 3), (1, 4)], 3, 4, 3, 4, 0, 4, [(3, 1), (1, 4)]⟩) .E) (.L 14229 ⟨4, [(1, 3), (1, 3), (2, 4)], 4, 4, 4, 5, 0, 4, [(3, 3), (1, 4), (1, 3)]⟩)) (.N 14266 ⟨4, [(1, 3), (2, 1), (1, 1)], 4, 4, 4, 5, 0, 4, [(2, 3), (1, 3), (2, 1)]⟩ (.N 14239 ⟨4, [(1, 3), (1, 4), (1, 4)], 3, 4, 3, 4, 0, 4, [(2, 1), (2, 4)]⟩ (.L 14238 ⟨4, [(1, 3), (1, 4), (1, 3)], 3, 4, 4, 4, 0, 4, [(2, 1), (1, 3), (1, 3)]⟩) .E) (.L 14268 ⟨4, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 4, 0, 4, [(2, 3), (1, 3), (1, 4)]⟩))) (.N 14464 ⟨4, [(1, 4), (1, 4), (1, 4)], 3, 4, 3, 4, 0, 4, [(1, 1), (3, 4)]⟩ (.N 14461 ⟨4, [(1, 4), (1, 4), (1, 1)], 3, 4, 3, 3, 0, 4, [(1, 1), (2, 1)]⟩ (.N 14448 ⟨4, [(1, 4), (1, 3), (1, 3)], 3, 4, 4, 4, 0, 4, [(1, 1), (1, 3), (2, 3)]⟩ (.L 14313 ⟨4, [(1, 3), (2, 4), (1, 3)], 4, 4, 4, 5, 0, 4, [(2, 3), (1, 4), (2, 3)]⟩) .E) (.L 14463 ⟨4, [(1, 4), (1, 4), (1, 3)], 3, 4, 4, 4, 0, 4, [(1, 1), (2, 3), (1, 3)]⟩)) (.N 15348 ⟨4, [(2, 3), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 4, [(1, 3), (1, 1), (3, 3)]⟩ (.N 14868 ⟨4, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 4, 0, 4, [(1, 3), (1, 3), (2, 4)]⟩ (.L 14866 ⟨4, [(2, 1), (1, 1), (1, 1)], 4, 4, 4, 5, 0, 4, [(1, 3), (1, 3), (3, 1)]⟩) .E) (.L 15573 ⟨4, [(2, 4), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 4, [(1, 3), (1, 4), (3, 3)]⟩)))))))

private def s4UpTop0 : SBUpBst :=
  (.N 3663 ⟨1, [(1, 1), (1, 4), (1, 3)], 3, 4, 3, 4, 0, 3, [(2, 3), (2, 3)]⟩ (.N 694 ⟨3, [(1, 1), (1, 4)], 2, 3, 4, 3, 0, 1, [(1, 4), (1, 3), (1, 3)]⟩ (.N 243 ⟨1, [(1, 1), (1, 3)], 2, 3, 2, 2, 0, 3, [(2, 4)]⟩ (.N 49 ⟨3, [(1, 4)], 1, 2, 3, 2, 0, 1, [(1, 1), (1, 4)]⟩ (.N 19 ⟨1, [(1, 4)], 1, 2, 3, 2, 0, 3, [(1, 3), (1, 3)]⟩ (.N 4 ⟨4, [], 0, 1, 2, 1, 0, 4, [(1, 3)]⟩ (.L 3 ⟨3, [], 0, 1, 2, 1, 0, 1, [(1, 3)]⟩) (.L 18 ⟨1, [(1, 3)], 1, 2, 2, 1, 0, 3, [(1, 4)]⟩)) (.N 24 ⟨1, [(2, 4)], 2, 2, 4, 3, 0, 3, [(1, 1), (1, 4), (1, 3)]⟩ (.L 23 ⟨1, [(2, 3)], 2, 2, 4, 3, 0, 3, [(1, 1), (1, 1), (1, 3)]⟩) (.L 48 ⟨3, [(1, 3)], 1, 2, 2, 2, 0, 1, [(2, 3)]⟩))) (.N 64 ⟨4, [(1, 4)], 1, 2, 3, 2, 0, 4, [(1, 1), (1, 4)]⟩ (.N 54 ⟨3, [(2, 4)], 2, 2, 4, 3, 0, 1, [(1, 3), (1, 4), (1, 3)]⟩ (.L 53 ⟨3, [(2, 3)], 2, 2, 4, 3, 0, 1, [(1, 3), (1, 1), (1, 3)]⟩) (.L 63 ⟨4, [(1, 3)], 1, 2, 2, 2, 0, 4, [(2, 3)]⟩)) (.N 69 ⟨4, [(2, 4)], 2, 2, 4, 3, 0, 4, [(1, 3), (1, 4), (1, 3)]⟩ (.L 68 ⟨4, [(2, 3)], 2, 2, 4, 3, 0, 4, [(1, 3), (1, 1), (1, 3)]⟩) .E))) (.N 279 ⟨1, [(1, 3), (2, 4)], 3, 3, 4, 4, 0, 3, [(1, 4), (2, 4), (1, 3)]⟩ (.N 273 ⟨1, [(1, 3), (1, 3)], 2, 3, 4, 3, 0, 3, [(1, 4), (1, 1), (1, 3)]⟩ (.N 248 ⟨1, [(1, 1), (2, 3)], 3, 3, 4, 4, 0, 3, [(2, 1), (1, 1), (1, 3)]⟩ (.L 244 ⟨1, [(1, 1), (1, 4)], 2, 3, 3, 3, 0, 3, [(2, 3), (1, 3)]⟩) (.L 249 ⟨1, [(1, 1), (2, 4)], 3, 3, 4, 4, 0, 3, [(2, 1), (1, 4), (1, 3)]⟩)) (.N 278 ⟨1, [(1, 3), (2, 3)], 3, 3, 4, 4, 0, 3, [(1, 4), (2, 1), (1, 3)]⟩ (.L 274 ⟨1, [(1, 3), (1, 4)], 2, 3, 4, 3, 0, 3, [(1, 4), (1, 4), (1, 3)]⟩) .E)) (.N 348 ⟨1, [(2, 3), (1, 3)], 3, 3, 4, 4, 0, 3, [(1, 1), (1, 1), (2, 3)]⟩ (.N 289 ⟨1, [(1, 4), (1, 4)], 2, 3, 4, 3, 0, 3, [(1, 3), (1, 1), (1, 4)]⟩ (.L 288 ⟨1, [(1, 4), (1, 3)], 2, 3, 3, 3, 0, 3, [(1, 3), (2, 3)]⟩) (.L 318 ⟨1, [(2, 1), (1, 3)], 3, 3, 4, 3, 0, 3, [(1, 1), (1, 3), (1, 4)]⟩)) (.N 693 ⟨3, [(1, 1), (1, 3)], 2, 3, 3, 2, 0, 1, [(1, 4), (1, 4)]⟩ (.L 363 ⟨1, [(2, 4), (1, 3)], 3, 3, 4, 4, 0, 3, [(1, 1), (1, 4), (2, 3)]⟩) .E)))) (.N 954 ⟨4, [(1, 3), (2, 4)], 3, 3, 4, 4, 0, 4, [(2, 3), (1, 4), (1, 3)]⟩ (.N 798 ⟨3, [(2, 3), (1, 3)], 3, 3, 4, 4, 0, 1, [(1, 3), (1, 1), (2, 3)]⟩ (.N 729 ⟨3, [(1, 3), (2, 4)], 3, 3, 4, 4, 0, 1, [(2, 3), (1, 4), (1, 3)]⟩ (.N 724 ⟨3, [(1, 3), (1, 4)], 2, 3, 3, 3, 0, 1, [(2, 1), (1, 4)]⟩ (.L 723 ⟨3, [(1, 3), (1, 3)], 2, 3, 2, 3, 0, 1, [(3, 3)]⟩) (.L 728 ⟨3, [(1, 3), (2, 3)], 3, 3, 4, 4, 0, 1, [(2, 3), (1, 1), (1, 3)]⟩)) (.N 739 ⟨3, [(1, 4), (1, 4)], 2, 3, 3, 3, 0, 1, [(1, 1), (2, 4)]⟩ (.L 738 ⟨3, [(1, 4), (1, 3)], 2, 3, 4, 3, 0, 1, [(1, 1), (1, 3), (1, 3)]⟩) (.L 768 ⟨3, [(2, 1), (1, 3)], 3, 3, 4, 3, 0, 1, [(1, 3), (1, 3), (1, 4)]⟩))) (.N 948 ⟨4, [(1, 3), (1, 3)], 2, 3, 2, 3, 0, 4, [(3, 3)]⟩ (.N 918 ⟨4, [(1, 1), (1, 3)], 2, 3, 3, 2, 0, 4, [(1, 4), (1, 4)]⟩ (.L 813 ⟨3, [(2, 4), (1, 3)], 3, 3, 4, 4, 0, 1, [(1, 3), (1, 4), (2, 3)]⟩) (.L 919 ⟨4, [(1, 1), (1, 4)], 2, 3, 4, 3, 0, 4, [(1, 4), (1, 3), (1, 3)]⟩)) (.N 953 ⟨4, [(1, 3), (2, 3)], 3, 3, 4, 4, 0, 4, [(2, 3), (1, 1), (1, 3)]⟩ (.L 949 ⟨4, [(1, 3), (1, 4)], 2, 3, 3, 3, 0, 4, [(2, 1), (1, 4)]⟩) .E))) (.N 3619 ⟨1, [(1, 1), (1, 1), (1, 4)], 3, 4, 3, 4, 0, 3, [(3, 3), (1, 3)]⟩ (.N 1023 ⟨4, [(2, 3), (1, 3)], 3, 3, 4, 4, 0, 4, [(1, 3), (1, 1), (2, 3)]⟩ (.N 964 ⟨4, [(1, 4), (1, 4)], 2, 3, 3, 3, 0, 4, [(1, 1), (2, 4)]⟩ (.L 963 ⟨4, [(1, 4), (1, 3)], 2, 3, 4, 3, 0, 4, [(1, 1), (1, 3), (1, 3)]⟩) (.L 993 ⟨4, [(2, 1), (1, 3)], 3, 3, 4, 3, 0, 4, [(1, 3), (1, 3), (1, 4)]⟩)) (.N 3618 ⟨1, [(1, 1), (1, 1), (1, 3)], 3, 4, 2, 3, 0, 3, [(3, 4)]⟩ (.L 1038 ⟨4, [(2, 4), (1, 3)], 3, 3, 4, 4, 0, 4, [(1, 3), (1, 4), (2, 3)]⟩) .E)) (.N 3649 ⟨1, [(1, 1), (1, 3), (1, 4)], 3, 4, 4, 4, 0, 3, [(2, 4), (1, 4), (1, 3)]⟩ (.N 3624 ⟨1, [(1, 1), (1, 1), (2, 4)], 4, 4, 4, 5, 0, 3, [(3, 1), (1, 4), (1, 3)]⟩ (.L 3623 ⟨1, [(1, 1), (1, 1), (2, 3)], 4, 4, 4, 5, 0, 3, [(3, 1), (1, 1), (1, 3)]⟩) (.L 3648 ⟨1, [(1, 1), (1, 3), (1, 3)], 3, 4, 4, 4, 0, 3, [(2, 4), (1, 1), (1, 3)]⟩)) (.N 3654 ⟨1, [(1, 1), (1, 3), (2, 4)], 4, 4, 4, 5, 0, 3, [(2, 4), (2, 4), (1, 3)]⟩ (.L 3653 ⟨1, [(1, 1), (1, 3), (2, 3)], 4, 4, 4, 5, 0, 3, [(2, 4), (2, 1), (1, 3)]⟩) .E))))) (.N 10893 ⟨3, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 4, 0, 1, [(2, 3), (1, 3), (1, 4)]⟩ (.N 4743 ⟨1, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 4, 0, 3, [(1, 1), (1, 3), (2, 4)]⟩ (.N 4143 ⟨1, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 4, 0, 3, [(1, 4), (2, 3), (1, 4)]⟩ (.N 3738 ⟨1, [(1, 1), (2, 4), (1, 3)], 4, 4, 4, 5, 0, 3, [(2, 1), (1, 4), (2, 3)]⟩ (.N 3693 ⟨1, [(1, 1), (2, 1), (1, 3)], 4, 4, 4, 4, 0, 3, [(2, 1), (1, 3), (1, 4)]⟩ (.L 3664 ⟨1, [(1, 1), (1, 4), (1, 4)], 3, 4, 4, 4, 0, 3, [(2, 3), (1, 1), (1, 4)]⟩) (.L 3723 ⟨1, [(1, 1), (2, 3), (1, 3)], 4, 4, 4, 5, 0, 3, [(2, 1), (1, 1), (2, 3)]⟩)) (.N 4098 ⟨1, [(1, 3), (1, 3), (1, 3)], 3, 4, 4, 4, 0, 3, [(1, 4), (1, 1), (2, 3)]⟩ (.L 4068 ⟨1, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 3, 0, 3, [(1, 4), (1, 3), (1, 4)]⟩) (.L 4113 ⟨1, [(1, 3), (1, 4), (1, 3)], 3, 4, 4, 4, 0, 3, [(1, 4), (1, 4), (2, 3)]⟩))) (.N 4323 ⟨1, [(1, 4), (1, 3), (1, 3)], 3, 4, 3, 4, 0, 3, [(1, 3), (3, 3)]⟩ (.N 4188 ⟨1, [(1, 3), (2, 4), (1, 3)], 4, 4, 4, 5, 0, 3, [(1, 4), (2, 4), (2, 3)]⟩ (.L 4173 ⟨1, [(1, 3), (2, 3), (1, 3)], 4, 4, 4, 5, 0, 3, [(1, 4), (2, 1), (2, 3)]⟩) (.L 4293 ⟨1, [(1, 4), (1, 1), (1, 3)], 3, 4, 4, 3, 0, 3, [(1, 3), (1, 4), (1, 4)]⟩)) (.N 4339 ⟨1, [(1, 4), (1, 4), (1, 4)], 3, 4, 4, 4, 0, 3, [(1, 3), (1, 1), (2, 4)]⟩ (.L 4324 ⟨1, [(1, 4), (1, 3), (1, 4)], 3, 4, 4, 4, 0, 3, [(1, 3), (2, 1), (1, 4)]⟩) .E))) (.N 10819 ⟨3, [(1, 3), (1, 1), (1, 4)], 3, 4, 4, 4, 0, 1, [(2, 4), (1, 3), (1, 3)]⟩ (.N 10369 ⟨3, [(1, 1), (1, 1), (1, 4)], 3, 4, 4, 4, 0, 1, [(1, 4), (2, 3), (1, 3)]⟩ (.N 5448 ⟨1, [(2, 4), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 3, [(1, 1), (1, 4), (3, 3)]⟩ (.L 5223 ⟨1, [(2, 3), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 3, [(1, 1), (1, 1), (3, 3)]⟩) (.L 10368 ⟨3, [(1, 1), (1, 1), (1, 3)], 3, 4, 3, 3, 0, 1, [(1, 4), (2, 4)]⟩)) (.N 10818 ⟨3, [(1, 3), (1, 1), (1, 3)], 3, 4, 3, 3, 0, 1, [(2, 4), (1, 4)]⟩ (.L 10413 ⟨3, [(1, 1), (1, 4), (1, 3)], 3, 4, 4, 4, 0, 1, [(1, 4), (1, 3), (2, 3)]⟩) .E)) (.N 10854 ⟨3, [(1, 3), (1, 3), (2, 4)], 4, 4, 4, 5, 0, 1, [(3, 3), (1, 4), (1, 3)]⟩ (.N 10849 ⟨3, [(1, 3), (1, 3), (1, 4)], 3, 4, 3, 4, 0, 1, [(3, 1), (1, 4)]⟩ (.L 10848 ⟨3, [(1, 3), (1, 3), (1, 3)], 3, 4, 2, 4, 0, 1, [(3, 3)]⟩) (.L 10853 ⟨3, [(1, 3), (1, 3), (2, 3)], 4, 4, 4, 5, 0, 1, [(3, 3), (1, 1), (1, 3)]⟩)) (.N 10864 ⟨3, [(1, 3), (1, 4), (1, 4)], 3, 4, 3, 4, 0, 1, [(2, 1), (2, 4)]⟩ (.L 10863 ⟨3, [(1, 3), (1, 4), (1, 3)], 3, 4, 4, 4, 0, 1, [(2, 1), (1, 3), (1, 3)]⟩) .E)))) (.N 14224 ⟨4, [(1, 3), (1, 3), (1, 4)], 3, 4, 3, 4, 0, 4, [(3, 1), (1, 4)]⟩ (.N 12198 ⟨3, [(2, 4), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 1, [(1, 3), (1, 4), (3, 3)]⟩ (.N 11088 ⟨3, [(1, 4), (1, 4), (1, 3)], 3, 4, 4, 4, 0, 1, [(1, 1), (2, 3), (1, 3)]⟩ (.N 10938 ⟨3, [(1, 3), (2, 4), (1, 3)], 4, 4, 4, 5, 0, 1, [(2, 3), (1, 4), (2, 3)]⟩ (.L 10923 ⟨3, [(1, 3), (2, 3), (1, 3)], 4, 4, 4, 5, 0, 1, [(2, 3), (1, 1), (2, 3)]⟩) (.L 11073 ⟨3, [(1, 4), (1, 3), (1, 3)], 3, 4, 4, 4, 0, 1, [(1, 1), (1, 3), (2, 3)]⟩)) (.N 11493 ⟨3, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 4, 0, 1, [(1, 3), (1, 3), (2, 4)]⟩ (.L 11089 ⟨3, [(1, 4), (1, 4), (1, 4)], 3, 4, 3, 4, 0, 1, [(1, 1), (3, 4)]⟩) (.L 11973 ⟨3, [(2, 3), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 1, [(1, 3), (1, 1), (3, 3)]⟩))) (.N 14193 ⟨4, [(1, 3), (1, 1), (1, 3)], 3, 4, 3, 3, 0, 4, [(2, 4), (1, 4)]⟩ (.N 13744 ⟨4, [(1, 1), (1, 1), (1, 4)], 3, 4, 4, 4, 0, 4, [(1, 4), (2, 3), (1, 3)]⟩ (.L 13743 ⟨4, [(1, 1), (1, 1), (1, 3)], 3, 4, 3, 3, 0, 4, [(1, 4), (2, 4)]⟩) (.L 13788 ⟨4, [(1, 1), (1, 4), (1, 3)], 3, 4, 4, 4, 0, 4, [(1, 4), (1, 3), (2, 3)]⟩)) (.N 14223 ⟨4, [(1, 3), (1, 3), (1, 3)], 3, 4, 2, 4, 0, 4, [(3, 3)]⟩ (.L 14194 ⟨4, [(1, 3), (1, 1), (1, 4)], 3, 4, 4, 4, 0, 4, [(2, 4), (1, 3), (1, 3)]⟩) .E))) (.N 14313 ⟨4, [(1, 3), (2, 4), (1, 3)], 4, 4, 4, 5, 0, 4, [(2, 3), (1, 4), (2, 3)]⟩ (.N 14239 ⟨4, [(1, 3), (1, 4), (1, 4)], 3, 4, 3, 4, 0, 4, [(2, 1), (2, 4)]⟩ (.N 14229 ⟨4, [(1, 3), (1, 3), (2, 4)], 4, 4, 4, 5, 0, 4, [(3, 3), (1, 4), (1, 3)]⟩ (.L 14228 ⟨4, [(1, 3), (1, 3), (2, 3)], 4, 4, 4, 5, 0, 4, [(3, 3), (1, 1), (1, 3)]⟩) (.L 14238 ⟨4, [(1, 3), (1, 4), (1, 3)], 3, 4, 4, 4, 0, 4, [(2, 1), (1, 3), (1, 3)]⟩)) (.N 14298 ⟨4, [(1, 3), (2, 3), (1, 3)], 4, 4, 4, 5, 0, 4, [(2, 3), (1, 1), (2, 3)]⟩ (.L 14268 ⟨4, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 4, 0, 4, [(2, 3), (1, 3), (1, 4)]⟩) .E)) (.N 14868 ⟨4, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 4, 0, 4, [(1, 3), (1, 3), (2, 4)]⟩ (.N 14463 ⟨4, [(1, 4), (1, 4), (1, 3)], 3, 4, 4, 4, 0, 4, [(1, 1), (2, 3), (1, 3)]⟩ (.L 14448 ⟨4, [(1, 4), (1, 3), (1, 3)], 3, 4, 4, 4, 0, 4, [(1, 1), (1, 3), (2, 3)]⟩) (.L 14464 ⟨4, [(1, 4), (1, 4), (1, 4)], 3, 4, 3, 4, 0, 4, [(1, 1), (3, 4)]⟩)) (.N 15573 ⟨4, [(2, 4), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 4, [(1, 3), (1, 4), (3, 3)]⟩ (.L 15348 ⟨4, [(2, 3), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 4, [(1, 3), (1, 1), (3, 3)]⟩) .E))))))

private def s4UpReg1 : SBUpBst :=
  (.N 4096 ⟨1, [(1, 3), (1, 3), (1, 1)], 3, 4, 3, 4, 0, 4, [(2, 1), (2, 1)]⟩ (.N 811 ⟨3, [(2, 4), (1, 1)], 3, 3, 4, 4, 0, 4, [(1, 3), (2, 3), (1, 1)]⟩ (.N 241 ⟨1, [(1, 1), (1, 1)], 2, 3, 3, 4, 0, 4, [(3, 4), (1, 1)]⟩ (.N 49 ⟨3, [(1, 4)], 1, 2, 4, 3, 0, 4, [(1, 3), (1, 1), (1, 3)]⟩ (.N 18 ⟨1, [(1, 3)], 1, 2, 2, 2, 0, 4, [(2, 3)]⟩ (.N 4 ⟨4, [], 0, 1, 2, 2, 1, 1, [(1, 3)]⟩ (.N 3 ⟨3, [], 0, 1, 2, 1, 0, 4, [(1, 3)]⟩ (.L 1 ⟨1, [], 0, 1, 3, 2, 0, 4, [(1, 4), (1, 1)]⟩) .E) (.L 16 ⟨1, [(1, 1)], 1, 2, 3, 3, 0, 4, [(2, 4), (1, 1)]⟩)) (.N 46 ⟨3, [(1, 1)], 1, 2, 3, 2, 0, 4, [(1, 1), (1, 1)]⟩ (.N 23 ⟨1, [(2, 3)], 2, 2, 4, 3, 0, 4, [(1, 4), (1, 3), (1, 3)]⟩ (.L 19 ⟨1, [(1, 4)], 1, 2, 3, 2, 0, 4, [(1, 4), (1, 4)]⟩) .E) (.L 48 ⟨3, [(1, 3)], 1, 2, 3, 2, 0, 4, [(1, 1), (1, 4)]⟩))) (.N 64 ⟨4, [(1, 4)], 1, 2, 2, 3, 1, 1, [(2, 3)]⟩ (.N 61 ⟨4, [(1, 1)], 1, 2, 2, 2, 1, 3, [(1, 1)]⟩ (.N 54 ⟨3, [(2, 4)], 2, 2, 4, 4, 0, 4, [(1, 3), (2, 1), (1, 3)]⟩ (.L 53 ⟨3, [(2, 3)], 2, 2, 4, 3, 0, 4, [(1, 3), (1, 4), (1, 3)]⟩) .E) (.L 63 ⟨4, [(1, 3)], 1, 2, 2, 2, 1, 3, [(1, 4)]⟩)) (.N 68 ⟨4, [(2, 3)], 2, 2, 3, 3, 1, 1, [(1, 1), (1, 4)]⟩ (.L 66 ⟨4, [(2, 1)], 2, 2, 3, 3, 1, 1, [(1, 1), (1, 1)]⟩) (.L 69 ⟨4, [(2, 4)], 2, 2, 4, 4, 1, 1, [(1, 3), (1, 1), (1, 3)]⟩)))) (.N 288 ⟨1, [(1, 4), (1, 3)], 2, 3, 3, 3, 0, 4, [(1, 4), (2, 4)]⟩ (.N 273 ⟨1, [(1, 3), (1, 3)], 2, 3, 3, 3, 0, 4, [(2, 1), (1, 4)]⟩ (.N 248 ⟨1, [(1, 1), (2, 3)], 3, 3, 4, 4, 0, 4, [(2, 4), (1, 3), (1, 3)]⟩ (.N 244 ⟨1, [(1, 1), (1, 4)], 2, 3, 3, 3, 0, 4, [(2, 4), (1, 4)]⟩ (.L 243 ⟨1, [(1, 1), (1, 3)], 2, 3, 2, 3, 0, 4, [(3, 3)]⟩) .E) (.L 271 ⟨1, [(1, 3), (1, 1)], 2, 3, 3, 3, 0, 4, [(2, 1), (1, 1)]⟩)) (.N 279 ⟨1, [(1, 3), (2, 4)], 3, 3, 4, 5, 0, 4, [(2, 3), (2, 1), (1, 3)]⟩ (.N 278 ⟨1, [(1, 3), (2, 3)], 3, 3, 4, 4, 0, 4, [(2, 3), (1, 4), (1, 3)]⟩ (.L 274 ⟨1, [(1, 3), (1, 4)], 2, 3, 4, 4, 0, 4, [(2, 3), (1, 1), (1, 3)]⟩) .E) (.L 286 ⟨1, [(1, 4), (1, 1)], 2, 3, 3, 3, 0, 4, [(1, 4), (2, 1)]⟩))) (.N 736 ⟨3, [(1, 4), (1, 1)], 2, 3, 4, 3, 0, 4, [(1, 3), (1, 3), (1, 1)]⟩ (.N 721 ⟨3, [(1, 3), (1, 1)], 2, 3, 3, 3, 0, 4, [(1, 1), (2, 1)]⟩ (.N 693 ⟨3, [(1, 1), (1, 3)], 2, 3, 4, 3, 0, 4, [(1, 1), (1, 3), (1, 3)]⟩ (.L 318 ⟨1, [(2, 1), (1, 3)], 3, 3, 4, 4, 0, 4, [(1, 4), (1, 3), (2, 3)]⟩) .E) (.L 723 ⟨3, [(1, 3), (1, 3)], 2, 3, 3, 3, 0, 4, [(1, 1), (2, 4)]⟩)) (.N 739 ⟨3, [(1, 4), (1, 4)], 2, 3, 4, 4, 0, 4, [(1, 3), (1, 1), (2, 3)]⟩ (.L 738 ⟨3, [(1, 4), (1, 3)], 2, 3, 4, 3, 0, 4, [(1, 3), (1, 3), (1, 4)]⟩) (.L 768 ⟨3, [(2, 1), (1, 3)], 3, 3, 4, 4, 0, 4, [(1, 3), (1, 4), (2, 3)]⟩))))) (.N 993 ⟨4, [(2, 1), (1, 3)], 3, 3, 4, 4, 1, 1, [(1, 1), (1, 3), (1, 3)]⟩ (.N 949 ⟨4, [(1, 3), (1, 4)], 2, 3, 4, 4, 1, 3, [(1, 4), (1, 1), (1, 3)]⟩ (.N 919 ⟨4, [(1, 1), (1, 4)], 2, 3, 4, 4, 1, 3, [(1, 1), (1, 1), (1, 3)]⟩ (.N 916 ⟨4, [(1, 1), (1, 1)], 2, 3, 4, 4, 1, 3, [(1, 3), (1, 4), (1, 1)]⟩ (.N 814 ⟨3, [(2, 4), (1, 4)], 3, 3, 4, 5, 0, 4, [(1, 3), (2, 1), (2, 3)]⟩ (.L 813 ⟨3, [(2, 4), (1, 3)], 3, 3, 4, 4, 0, 4, [(1, 3), (2, 3), (1, 4)]⟩) .E) (.L 918 ⟨4, [(1, 1), (1, 3)], 2, 3, 3, 3, 1, 3, [(1, 3), (1, 3)]⟩)) (.N 946 ⟨4, [(1, 3), (1, 1)], 2, 3, 2, 3, 1, 3, [(2, 1)]⟩ (.N 924 ⟨4, [(1, 1), (2, 4)], 3, 3, 4, 5, 1, 3, [(1, 1), (2, 1), (1, 3)]⟩ (.L 923 ⟨4, [(1, 1), (2, 3)], 3, 3, 4, 4, 1, 3, [(1, 1), (1, 4), (1, 3)]⟩) .E) (.L 948 ⟨4, [(1, 3), (1, 3)], 2, 3, 2, 3, 1, 3, [(2, 4)]⟩))) (.N 964 ⟨4, [(1, 4), (1, 4)], 2, 3, 2, 4, 1, 1, [(3, 3)]⟩ (.N 961 ⟨4, [(1, 4), (1, 1)], 2, 3, 3, 3, 1, 1, [(1, 4), (1, 1)]⟩ (.N 954 ⟨4, [(1, 3), (2, 4)], 3, 3, 4, 5, 1, 3, [(1, 4), (2, 1), (1, 3)]⟩ (.L 953 ⟨4, [(1, 3), (2, 3)], 3, 3, 4, 4, 1, 3, [(1, 4), (1, 4), (1, 3)]⟩) .E) (.L 963 ⟨4, [(1, 4), (1, 3)], 2, 3, 3, 3, 1, 1, [(1, 4), (1, 4)]⟩)) (.N 968 ⟨4, [(1, 4), (2, 3)], 3, 3, 3, 4, 1, 1, [(2, 1), (1, 4)]⟩ (.L 966 ⟨4, [(1, 4), (2, 1)], 3, 3, 3, 4, 1, 1, [(2, 1), (1, 1)]⟩) (.L 969 ⟨4, [(1, 4), (2, 4)], 3, 3, 4, 5, 1, 1, [(2, 3), (1, 1), (1, 3)]⟩)))) (.N 3646 ⟨1, [(1, 1), (1, 3), (1, 1)], 3, 4, 3, 4, 0, 4, [(3, 1), (1, 1)]⟩ (.N 1039 ⟨4, [(2, 4), (1, 4)], 3, 3, 4, 5, 1, 1, [(1, 3), (1, 1), (2, 3)]⟩ (.N 1036 ⟨4, [(2, 4), (1, 1)], 3, 3, 4, 4, 1, 1, [(1, 3), (1, 3), (1, 1)]⟩ (.N 1023 ⟨4, [(2, 3), (1, 3)], 3, 3, 3, 4, 1, 1, [(1, 1), (2, 4)]⟩ (.L 1021 ⟨4, [(2, 3), (1, 1)], 3, 3, 3, 4, 1, 1, [(1, 1), (2, 1)]⟩) .E) (.L 1038 ⟨4, [(2, 4), (1, 3)], 3, 3, 4, 4, 1, 1, [(1, 3), (1, 3), (1, 4)]⟩)) (.N 3619 ⟨1, [(1, 1), (1, 1), (1, 4)], 3, 4, 3, 4, 0, 4, [(3, 4), (1, 4)]⟩ (.N 3618 ⟨1, [(1, 1), (1, 1), (1, 3)], 3, 4, 2, 4, 0, 4, [(3, 3)]⟩ (.L 3616 ⟨1, [(1, 1), (1, 1), (1, 1)], 3, 4, 3, 5, 0, 4, [(3, 4), (1, 1)]⟩) .E) (.L 3623 ⟨1, [(1, 1), (1, 1), (2, 3)], 4, 4, 4, 5, 0, 4, [(3, 4), (1, 3), (1, 3)]⟩))) (.N 3661 ⟨1, [(1, 1), (1, 4), (1, 1)], 3, 4, 3, 4, 0, 4, [(2, 4), (2, 1)]⟩ (.N 3653 ⟨1, [(1, 1), (1, 3), (2, 3)], 4, 4, 4, 5, 0, 4, [(3, 3), (1, 4), (1, 3)]⟩ (.N 3649 ⟨1, [(1, 1), (1, 3), (1, 4)], 3, 4, 4, 5, 0, 4, [(3, 3), (1, 1), (1, 3)]⟩ (.L 3648 ⟨1, [(1, 1), (1, 3), (1, 3)], 3, 4, 3, 4, 0, 4, [(3, 1), (1, 4)]⟩) .E) (.L 3654 ⟨1, [(1, 1), (1, 3), (2, 4)], 4, 4, 4, 6, 0, 4, [(3, 3), (2, 1), (1, 3)]⟩)) (.N 3693 ⟨1, [(1, 1), (2, 1), (1, 3)], 4, 4, 4, 5, 0, 4, [(2, 4), (1, 3), (2, 3)]⟩ (.L 3663 ⟨1, [(1, 1), (1, 4), (1, 3)], 3, 4, 3, 4, 0, 4, [(2, 4), (2, 4)]⟩) (.L 4068 ⟨1, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 4, [(2, 1), (1, 3), (1, 3)]⟩)))))) (.N 14194 ⟨4, [(1, 3), (1, 1), (1, 4)], 3, 4, 4, 5, 1, 3, [(2, 1), (1, 1), (1, 3)]⟩ (.N 11089 ⟨3, [(1, 4), (1, 4), (1, 4)], 3, 4, 4, 5, 0, 4, [(1, 3), (1, 1), (3, 3)]⟩ (.N 4321 ⟨1, [(1, 4), (1, 3), (1, 1)], 3, 4, 3, 4, 0, 4, [(1, 4), (3, 1)]⟩ (.N 4143 ⟨1, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 5, 0, 4, [(2, 3), (1, 4), (2, 3)]⟩ (.N 4113 ⟨1, [(1, 3), (1, 4), (1, 3)], 3, 4, 4, 4, 0, 4, [(2, 3), (1, 3), (1, 4)]⟩ (.N 4111 ⟨1, [(1, 3), (1, 4), (1, 1)], 3, 4, 4, 4, 0, 4, [(2, 3), (1, 3), (1, 1)]⟩ (.L 4098 ⟨1, [(1, 3), (1, 3), (1, 3)], 3, 4, 3, 4, 0, 4, [(2, 1), (2, 4)]⟩) .E) (.L 4114 ⟨1, [(1, 3), (1, 4), (1, 4)], 3, 4, 4, 5, 0, 4, [(2, 3), (1, 1), (2, 3)]⟩)) (.N 4189 ⟨1, [(1, 3), (2, 4), (1, 4)], 4, 4, 4, 6, 0, 4, [(2, 3), (2, 1), (2, 3)]⟩ (.N 4188 ⟨1, [(1, 3), (2, 4), (1, 3)], 4, 4, 4, 5, 0, 4, [(2, 3), (2, 3), (1, 4)]⟩ (.L 4186 ⟨1, [(1, 3), (2, 4), (1, 1)], 4, 4, 4, 5, 0, 4, [(2, 3), (2, 3), (1, 1)]⟩) .E) (.L 4293 ⟨1, [(1, 4), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 4, [(1, 4), (2, 3), (1, 3)]⟩))) (.N 10846 ⟨3, [(1, 3), (1, 3), (1, 1)], 3, 4, 3, 4, 0, 4, [(1, 1), (3, 1)]⟩ (.N 10368 ⟨3, [(1, 1), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 4, [(1, 1), (1, 3), (2, 3)]⟩ (.N 4743 ⟨1, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 5, 0, 4, [(1, 4), (1, 3), (3, 3)]⟩ (.L 4323 ⟨1, [(1, 4), (1, 3), (1, 3)], 3, 4, 3, 4, 0, 4, [(1, 4), (3, 4)]⟩) .E) (.L 10818 ⟨3, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 4, [(1, 1), (2, 3), (1, 3)]⟩)) (.N 11071 ⟨3, [(1, 4), (1, 3), (1, 1)], 3, 4, 4, 4, 0, 4, [(1, 3), (1, 3), (2, 1)]⟩ (.L 10848 ⟨3, [(1, 3), (1, 3), (1, 3)], 3, 4, 3, 4, 0, 4, [(1, 1), (3, 4)]⟩) (.L 11073 ⟨3, [(1, 4), (1, 3), (1, 3)], 3, 4, 4, 4, 0, 4, [(1, 3), (1, 3), (2, 4)]⟩)))) (.N 13786 ⟨4, [(1, 1), (1, 4), (1, 1)], 3, 4, 4, 4, 1, 3, [(1, 1), (1, 3), (1, 1)]⟩ (.N 13741 ⟨4, [(1, 1), (1, 1), (1, 1)], 3, 4, 4, 5, 1, 3, [(1, 3), (2, 4), (1, 1)]⟩ (.N 12198 ⟨3, [(2, 4), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 4, [(1, 3), (2, 3), (2, 4)]⟩ (.N 12196 ⟨3, [(2, 4), (1, 3), (1, 1)], 4, 4, 4, 5, 0, 4, [(1, 3), (2, 3), (2, 1)]⟩ (.L 11493 ⟨3, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 5, 0, 4, [(1, 3), (1, 4), (3, 3)]⟩) .E) (.L 12214 ⟨3, [(2, 4), (1, 4), (1, 4)], 4, 4, 4, 6, 0, 4, [(1, 3), (2, 1), (3, 3)]⟩)) (.N 13771 ⟨4, [(1, 1), (1, 3), (1, 1)], 3, 4, 4, 4, 1, 3, [(1, 3), (1, 1), (1, 1)]⟩ (.N 13744 ⟨4, [(1, 1), (1, 1), (1, 4)], 3, 4, 4, 4, 1, 3, [(1, 3), (1, 4), (1, 4)]⟩ (.L 13743 ⟨4, [(1, 1), (1, 1), (1, 3)], 3, 4, 3, 4, 1, 3, [(1, 3), (2, 3)]⟩) .E) (.L 13773 ⟨4, [(1, 1), (1, 3), (1, 3)], 3, 4, 4, 4, 1, 3, [(1, 3), (1, 1), (1, 4)]⟩))) (.N 13863 ⟨4, [(1, 1), (2, 4), (1, 3)], 4, 4, 4, 5, 1, 3, [(1, 1), (2, 3), (1, 4)]⟩ (.N 13818 ⟨4, [(1, 1), (2, 1), (1, 3)], 4, 4, 4, 5, 1, 3, [(1, 1), (1, 4), (2, 3)]⟩ (.N 13789 ⟨4, [(1, 1), (1, 4), (1, 4)], 3, 4, 4, 5, 1, 3, [(1, 1), (1, 1), (2, 3)]⟩ (.L 13788 ⟨4, [(1, 1), (1, 4), (1, 3)], 3, 4, 4, 4, 1, 3, [(1, 1), (1, 3), (1, 4)]⟩) .E) (.L 13861 ⟨4, [(1, 1), (2, 4), (1, 1)], 4, 4, 4, 5, 1, 3, [(1, 1), (2, 3), (1, 1)]⟩)) (.N 14191 ⟨4, [(1, 3), (1, 1), (1, 1)], 3, 4, 4, 5, 1, 3, [(2, 3), (1, 4), (1, 1)]⟩ (.L 13864 ⟨4, [(1, 1), (2, 4), (1, 4)], 4, 4, 4, 6, 1, 3, [(1, 1), (2, 1), (2, 3)]⟩) (.L 14193 ⟨4, [(1, 3), (1, 1), (1, 3)], 3, 4, 3, 4, 1, 3, [(2, 3), (1, 3)]⟩))))) (.N 14463 ⟨4, [(1, 4), (1, 4), (1, 3)], 3, 4, 3, 4, 1, 1, [(2, 4), (1, 4)]⟩ (.N 14239 ⟨4, [(1, 3), (1, 4), (1, 4)], 3, 4, 4, 5, 1, 3, [(1, 4), (1, 1), (2, 3)]⟩ (.N 14224 ⟨4, [(1, 3), (1, 3), (1, 4)], 3, 4, 4, 5, 1, 3, [(2, 4), (1, 1), (1, 3)]⟩ (.N 14221 ⟨4, [(1, 3), (1, 3), (1, 1)], 3, 4, 2, 4, 1, 3, [(3, 1)]⟩ (.N 14199 ⟨4, [(1, 3), (1, 1), (2, 4)], 4, 4, 4, 6, 1, 3, [(2, 1), (2, 1), (1, 3)]⟩ (.L 14198 ⟨4, [(1, 3), (1, 1), (2, 3)], 4, 4, 4, 5, 1, 3, [(2, 1), (1, 4), (1, 3)]⟩) .E) (.L 14223 ⟨4, [(1, 3), (1, 3), (1, 3)], 3, 4, 2, 4, 1, 3, [(3, 4)]⟩)) (.N 14236 ⟨4, [(1, 3), (1, 4), (1, 1)], 3, 4, 4, 4, 1, 3, [(1, 4), (1, 3), (1, 1)]⟩ (.N 14229 ⟨4, [(1, 3), (1, 3), (2, 4)], 4, 4, 4, 6, 1, 3, [(2, 4), (2, 1), (1, 3)]⟩ (.L 14228 ⟨4, [(1, 3), (1, 3), (2, 3)], 4, 4, 4, 5, 1, 3, [(2, 4), (1, 4), (1, 3)]⟩) .E) (.L 14238 ⟨4, [(1, 3), (1, 4), (1, 3)], 3, 4, 4, 4, 1, 3, [(1, 4), (1, 3), (1, 4)]⟩))) (.N 14418 ⟨4, [(1, 4), (1, 1), (1, 3)], 3, 4, 4, 4, 1, 1, [(1, 4), (1, 3), (1, 3)]⟩ (.N 14313 ⟨4, [(1, 3), (2, 4), (1, 3)], 4, 4, 4, 5, 1, 3, [(1, 4), (2, 3), (1, 4)]⟩ (.N 14311 ⟨4, [(1, 3), (2, 4), (1, 1)], 4, 4, 4, 5, 1, 3, [(1, 4), (2, 3), (1, 1)]⟩ (.L 14268 ⟨4, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 5, 1, 3, [(1, 4), (1, 4), (2, 3)]⟩) .E) (.L 14314 ⟨4, [(1, 3), (2, 4), (1, 4)], 4, 4, 4, 6, 1, 3, [(1, 4), (2, 1), (2, 3)]⟩)) (.N 14448 ⟨4, [(1, 4), (1, 3), (1, 3)], 3, 4, 3, 4, 1, 1, [(1, 4), (2, 4)]⟩ (.L 14446 ⟨4, [(1, 4), (1, 3), (1, 1)], 3, 4, 3, 4, 1, 1, [(1, 4), (2, 1)]⟩) (.L 14461 ⟨4, [(1, 4), (1, 4), (1, 1)], 3, 4, 3, 4, 1, 1, [(2, 4), (1, 1)]⟩)))) (.N 14538 ⟨4, [(1, 4), (2, 4), (1, 3)], 4, 4, 4, 5, 1, 1, [(2, 3), (1, 3), (1, 4)]⟩ (.N 14493 ⟨4, [(1, 4), (2, 1), (1, 3)], 4, 4, 4, 5, 1, 1, [(2, 1), (1, 3), (1, 3)]⟩ (.N 14468 ⟨4, [(1, 4), (1, 4), (2, 3)], 4, 4, 3, 5, 1, 1, [(3, 1), (1, 4)]⟩ (.N 14466 ⟨4, [(1, 4), (1, 4), (2, 1)], 4, 4, 3, 5, 1, 1, [(3, 1), (1, 1)]⟩ (.L 14464 ⟨4, [(1, 4), (1, 4), (1, 4)], 3, 4, 2, 5, 1, 1, [(3, 3)]⟩) .E) (.L 14469 ⟨4, [(1, 4), (1, 4), (2, 4)], 4, 4, 4, 6, 1, 1, [(3, 3), (1, 1), (1, 3)]⟩)) (.N 14523 ⟨4, [(1, 4), (2, 3), (1, 3)], 4, 4, 3, 5, 1, 1, [(2, 1), (2, 4)]⟩ (.L 14521 ⟨4, [(1, 4), (2, 3), (1, 1)], 4, 4, 3, 5, 1, 1, [(2, 1), (2, 1)]⟩) (.L 14536 ⟨4, [(1, 4), (2, 4), (1, 1)], 4, 4, 4, 5, 1, 1, [(2, 3), (1, 3), (1, 1)]⟩))) (.N 15348 ⟨4, [(2, 3), (1, 3), (1, 3)], 4, 4, 3, 5, 1, 1, [(1, 1), (3, 4)]⟩ (.N 15318 ⟨4, [(2, 3), (1, 1), (1, 3)], 4, 4, 4, 5, 1, 1, [(1, 1), (2, 3), (1, 3)]⟩ (.N 14868 ⟨4, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 5, 1, 1, [(1, 1), (1, 3), (2, 3)]⟩ (.L 14539 ⟨4, [(1, 4), (2, 4), (1, 4)], 4, 4, 4, 6, 1, 1, [(2, 3), (1, 1), (2, 3)]⟩) .E) (.L 15346 ⟨4, [(2, 3), (1, 3), (1, 1)], 4, 4, 3, 5, 1, 1, [(1, 1), (3, 1)]⟩)) (.N 15573 ⟨4, [(2, 4), (1, 3), (1, 3)], 4, 4, 4, 5, 1, 1, [(1, 3), (1, 3), (2, 4)]⟩ (.L 15571 ⟨4, [(2, 4), (1, 3), (1, 1)], 4, 4, 4, 5, 1, 1, [(1, 3), (1, 3), (2, 1)]⟩) (.L 15589 ⟨4, [(2, 4), (1, 4), (1, 4)], 4, 4, 4, 6, 1, 1, [(1, 3), (1, 1), (3, 3)]⟩)))))))

private def s4UpTop1 : SBUpBst :=
  (.N 4068 ⟨1, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 4, [(2, 1), (1, 3), (1, 3)]⟩ (.N 813 ⟨3, [(2, 4), (1, 3)], 3, 3, 4, 4, 0, 4, [(1, 3), (2, 3), (1, 4)]⟩ (.N 243 ⟨1, [(1, 1), (1, 3)], 2, 3, 2, 3, 0, 4, [(3, 3)]⟩ (.N 49 ⟨3, [(1, 4)], 1, 2, 4, 3, 0, 4, [(1, 3), (1, 1), (1, 3)]⟩ (.N 19 ⟨1, [(1, 4)], 1, 2, 3, 2, 0, 4, [(1, 4), (1, 4)]⟩ (.N 4 ⟨4, [], 0, 1, 2, 2, 1, 1, [(1, 3)]⟩ (.L 3 ⟨3, [], 0, 1, 2, 1, 0, 4, [(1, 3)]⟩) (.L 18 ⟨1, [(1, 3)], 1, 2, 2, 2, 0, 4, [(2, 3)]⟩)) (.N 48 ⟨3, [(1, 3)], 1, 2, 3, 2, 0, 4, [(1, 1), (1, 4)]⟩ (.L 23 ⟨1, [(2, 3)], 2, 2, 4, 3, 0, 4, [(1, 4), (1, 3), (1, 3)]⟩) .E)) (.N 64 ⟨4, [(1, 4)], 1, 2, 2, 3, 1, 1, [(2, 3)]⟩ (.N 54 ⟨3, [(2, 4)], 2, 2, 4, 4, 0, 4, [(1, 3), (2, 1), (1, 3)]⟩ (.L 53 ⟨3, [(2, 3)], 2, 2, 4, 3, 0, 4, [(1, 3), (1, 4), (1, 3)]⟩) (.L 63 ⟨4, [(1, 3)], 1, 2, 2, 2, 1, 3, [(1, 4)]⟩)) (.N 69 ⟨4, [(2, 4)], 2, 2, 4, 4, 1, 1, [(1, 3), (1, 1), (1, 3)]⟩ (.L 68 ⟨4, [(2, 3)], 2, 2, 3, 3, 1, 1, [(1, 1), (1, 4)]⟩) .E))) (.N 288 ⟨1, [(1, 4), (1, 3)], 2, 3, 3, 3, 0, 4, [(1, 4), (2, 4)]⟩ (.N 274 ⟨1, [(1, 3), (1, 4)], 2, 3, 4, 4, 0, 4, [(2, 3), (1, 1), (1, 3)]⟩ (.N 248 ⟨1, [(1, 1), (2, 3)], 3, 3, 4, 4, 0, 4, [(2, 4), (1, 3), (1, 3)]⟩ (.L 244 ⟨1, [(1, 1), (1, 4)], 2, 3, 3, 3, 0, 4, [(2, 4), (1, 4)]⟩) (.L 273 ⟨1, [(1, 3), (1, 3)], 2, 3, 3, 3, 0, 4, [(2, 1), (1, 4)]⟩)) (.N 279 ⟨1, [(1, 3), (2, 4)], 3, 3, 4, 5, 0, 4, [(2, 3), (2, 1), (1, 3)]⟩ (.L 278 ⟨1, [(1, 3), (2, 3)], 3, 3, 4, 4, 0, 4, [(2, 3), (1, 4), (1, 3)]⟩) .E)) (.N 738 ⟨3, [(1, 4), (1, 3)], 2, 3, 4, 3, 0, 4, [(1, 3), (1, 3), (1, 4)]⟩ (.N 693 ⟨3, [(1, 1), (1, 3)], 2, 3, 4, 3, 0, 4, [(1, 1), (1, 3), (1, 3)]⟩ (.L 318 ⟨1, [(2, 1), (1, 3)], 3, 3, 4, 4, 0, 4, [(1, 4), (1, 3), (2, 3)]⟩) (.L 723 ⟨3, [(1, 3), (1, 3)], 2, 3, 3, 3, 0, 4, [(1, 1), (2, 4)]⟩)) (.N 768 ⟨3, [(2, 1), (1, 3)], 3, 3, 4, 4, 0, 4, [(1, 3), (1, 4), (2, 3)]⟩ (.L 739 ⟨3, [(1, 4), (1, 4)], 2, 3, 4, 4, 0, 4, [(1, 3), (1, 1), (2, 3)]⟩) .E)))) (.N 993 ⟨4, [(2, 1), (1, 3)], 3, 3, 4, 4, 1, 1, [(1, 1), (1, 3), (1, 3)]⟩ (.N 949 ⟨4, [(1, 3), (1, 4)], 2, 3, 4, 4, 1, 3, [(1, 4), (1, 1), (1, 3)]⟩ (.N 923 ⟨4, [(1, 1), (2, 3)], 3, 3, 4, 4, 1, 3, [(1, 1), (1, 4), (1, 3)]⟩ (.N 918 ⟨4, [(1, 1), (1, 3)], 2, 3, 3, 3, 1, 3, [(1, 3), (1, 3)]⟩ (.L 814 ⟨3, [(2, 4), (1, 4)], 3, 3, 4, 5, 0, 4, [(1, 3), (2, 1), (2, 3)]⟩) (.L 919 ⟨4, [(1, 1), (1, 4)], 2, 3, 4, 4, 1, 3, [(1, 1), (1, 1), (1, 3)]⟩)) (.N 948 ⟨4, [(1, 3), (1, 3)], 2, 3, 2, 3, 1, 3, [(2, 4)]⟩ (.L 924 ⟨4, [(1, 1), (2, 4)], 3, 3, 4, 5, 1, 3, [(1, 1), (2, 1), (1, 3)]⟩) .E)) (.N 964 ⟨4, [(1, 4), (1, 4)], 2, 3, 2, 4, 1, 1, [(3, 3)]⟩ (.N 954 ⟨4, [(1, 3), (2, 4)], 3, 3, 4, 5, 1, 3, [(1, 4), (2, 1), (1, 3)]⟩ (.L 953 ⟨4, [(1, 3), (2, 3)], 3, 3, 4, 4, 1, 3, [(1, 4), (1, 4), (1, 3)]⟩) (.L 963 ⟨4, [(1, 4), (1, 3)], 2, 3, 3, 3, 1, 1, [(1, 4), (1, 4)]⟩)) (.N 969 ⟨4, [(1, 4), (2, 4)], 3, 3, 4, 5, 1, 1, [(2, 3), (1, 1), (1, 3)]⟩ (.L 968 ⟨4, [(1, 4), (2, 3)], 3, 3, 3, 4, 1, 1, [(2, 1), (1, 4)]⟩) .E))) (.N 3648 ⟨1, [(1, 1), (1, 3), (1, 3)], 3, 4, 3, 4, 0, 4, [(3, 1), (1, 4)]⟩ (.N 3618 ⟨1, [(1, 1), (1, 1), (1, 3)], 3, 4, 2, 4, 0, 4, [(3, 3)]⟩ (.N 1038 ⟨4, [(2, 4), (1, 3)], 3, 3, 4, 4, 1, 1, [(1, 3), (1, 3), (1, 4)]⟩ (.L 1023 ⟨4, [(2, 3), (1, 3)], 3, 3, 3, 4, 1, 1, [(1, 1), (2, 4)]⟩) (.L 1039 ⟨4, [(2, 4), (1, 4)], 3, 3, 4, 5, 1, 1, [(1, 3), (1, 1), (2, 3)]⟩)) (.N 3623 ⟨1, [(1, 1), (1, 1), (2, 3)], 4, 4, 4, 5, 0, 4, [(3, 4), (1, 3), (1, 3)]⟩ (.L 3619 ⟨1, [(1, 1), (1, 1), (1, 4)], 3, 4, 3, 4, 0, 4, [(3, 4), (1, 4)]⟩) .E)) (.N 3654 ⟨1, [(1, 1), (1, 3), (2, 4)], 4, 4, 4, 6, 0, 4, [(3, 3), (2, 1), (1, 3)]⟩ (.N 3653 ⟨1, [(1, 1), (1, 3), (2, 3)], 4, 4, 4, 5, 0, 4, [(3, 3), (1, 4), (1, 3)]⟩ (.L 3649 ⟨1, [(1, 1), (1, 3), (1, 4)], 3, 4, 4, 5, 0, 4, [(3, 3), (1, 1), (1, 3)]⟩) .E) (.N 3693 ⟨1, [(1, 1), (2, 1), (1, 3)], 4, 4, 4, 5, 0, 4, [(2, 4), (1, 3), (2, 3)]⟩ (.L 3663 ⟨1, [(1, 1), (1, 4), (1, 3)], 3, 4, 3, 4, 0, 4, [(2, 4), (2, 4)]⟩) .E))))) (.N 14194 ⟨4, [(1, 3), (1, 1), (1, 4)], 3, 4, 4, 5, 1, 3, [(2, 1), (1, 1), (1, 3)]⟩ (.N 11089 ⟨3, [(1, 4), (1, 4), (1, 4)], 3, 4, 4, 5, 0, 4, [(1, 3), (1, 1), (3, 3)]⟩ (.N 4293 ⟨1, [(1, 4), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 4, [(1, 4), (2, 3), (1, 3)]⟩ (.N 4143 ⟨1, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 5, 0, 4, [(2, 3), (1, 4), (2, 3)]⟩ (.N 4113 ⟨1, [(1, 3), (1, 4), (1, 3)], 3, 4, 4, 4, 0, 4, [(2, 3), (1, 3), (1, 4)]⟩ (.L 4098 ⟨1, [(1, 3), (1, 3), (1, 3)], 3, 4, 3, 4, 0, 4, [(2, 1), (2, 4)]⟩) (.L 4114 ⟨1, [(1, 3), (1, 4), (1, 4)], 3, 4, 4, 5, 0, 4, [(2, 3), (1, 1), (2, 3)]⟩)) (.N 4189 ⟨1, [(1, 3), (2, 4), (1, 4)], 4, 4, 4, 6, 0, 4, [(2, 3), (2, 1), (2, 3)]⟩ (.L 4188 ⟨1, [(1, 3), (2, 4), (1, 3)], 4, 4, 4, 5, 0, 4, [(2, 3), (2, 3), (1, 4)]⟩) .E)) (.N 10818 ⟨3, [(1, 3), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 4, [(1, 1), (2, 3), (1, 3)]⟩ (.N 4743 ⟨1, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 5, 0, 4, [(1, 4), (1, 3), (3, 3)]⟩ (.L 4323 ⟨1, [(1, 4), (1, 3), (1, 3)], 3, 4, 3, 4, 0, 4, [(1, 4), (3, 4)]⟩) (.L 10368 ⟨3, [(1, 1), (1, 1), (1, 3)], 3, 4, 4, 4, 0, 4, [(1, 1), (1, 3), (2, 3)]⟩)) (.N 11073 ⟨3, [(1, 4), (1, 3), (1, 3)], 3, 4, 4, 4, 0, 4, [(1, 3), (1, 3), (2, 4)]⟩ (.L 10848 ⟨3, [(1, 3), (1, 3), (1, 3)], 3, 4, 3, 4, 0, 4, [(1, 1), (3, 4)]⟩) .E))) (.N 13788 ⟨4, [(1, 1), (1, 4), (1, 3)], 3, 4, 4, 4, 1, 3, [(1, 1), (1, 3), (1, 4)]⟩ (.N 13743 ⟨4, [(1, 1), (1, 1), (1, 3)], 3, 4, 3, 4, 1, 3, [(1, 3), (2, 3)]⟩ (.N 12198 ⟨3, [(2, 4), (1, 3), (1, 3)], 4, 4, 4, 5, 0, 4, [(1, 3), (2, 3), (2, 4)]⟩ (.L 11493 ⟨3, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 5, 0, 4, [(1, 3), (1, 4), (3, 3)]⟩) (.L 12214 ⟨3, [(2, 4), (1, 4), (1, 4)], 4, 4, 4, 6, 0, 4, [(1, 3), (2, 1), (3, 3)]⟩)) (.N 13773 ⟨4, [(1, 1), (1, 3), (1, 3)], 3, 4, 4, 4, 1, 3, [(1, 3), (1, 1), (1, 4)]⟩ (.L 13744 ⟨4, [(1, 1), (1, 1), (1, 4)], 3, 4, 4, 4, 1, 3, [(1, 3), (1, 4), (1, 4)]⟩) .E)) (.N 13863 ⟨4, [(1, 1), (2, 4), (1, 3)], 4, 4, 4, 5, 1, 3, [(1, 1), (2, 3), (1, 4)]⟩ (.N 13818 ⟨4, [(1, 1), (2, 1), (1, 3)], 4, 4, 4, 5, 1, 3, [(1, 1), (1, 4), (2, 3)]⟩ (.L 13789 ⟨4, [(1, 1), (1, 4), (1, 4)], 3, 4, 4, 5, 1, 3, [(1, 1), (1, 1), (2, 3)]⟩) .E) (.N 14193 ⟨4, [(1, 3), (1, 1), (1, 3)], 3, 4, 3, 4, 1, 3, [(2, 3), (1, 3)]⟩ (.L 13864 ⟨4, [(1, 1), (2, 4), (1, 4)], 4, 4, 4, 6, 1, 3, [(1, 1), (2, 1), (2, 3)]⟩) .E)))) (.N 14463 ⟨4, [(1, 4), (1, 4), (1, 3)], 3, 4, 3, 4, 1, 1, [(2, 4), (1, 4)]⟩ (.N 14238 ⟨4, [(1, 3), (1, 4), (1, 3)], 3, 4, 4, 4, 1, 3, [(1, 4), (1, 3), (1, 4)]⟩ (.N 14224 ⟨4, [(1, 3), (1, 3), (1, 4)], 3, 4, 4, 5, 1, 3, [(2, 4), (1, 1), (1, 3)]⟩ (.N 14199 ⟨4, [(1, 3), (1, 1), (2, 4)], 4, 4, 4, 6, 1, 3, [(2, 1), (2, 1), (1, 3)]⟩ (.L 14198 ⟨4, [(1, 3), (1, 1), (2, 3)], 4, 4, 4, 5, 1, 3, [(2, 1), (1, 4), (1, 3)]⟩) (.L 14223 ⟨4, [(1, 3), (1, 3), (1, 3)], 3, 4, 2, 4, 1, 3, [(3, 4)]⟩)) (.N 14229 ⟨4, [(1, 3), (1, 3), (2, 4)], 4, 4, 4, 6, 1, 3, [(2, 4), (2, 1), (1, 3)]⟩ (.L 14228 ⟨4, [(1, 3), (1, 3), (2, 3)], 4, 4, 4, 5, 1, 3, [(2, 4), (1, 4), (1, 3)]⟩) .E)) (.N 14314 ⟨4, [(1, 3), (2, 4), (1, 4)], 4, 4, 4, 6, 1, 3, [(1, 4), (2, 1), (2, 3)]⟩ (.N 14268 ⟨4, [(1, 3), (2, 1), (1, 3)], 4, 4, 4, 5, 1, 3, [(1, 4), (1, 4), (2, 3)]⟩ (.L 14239 ⟨4, [(1, 3), (1, 4), (1, 4)], 3, 4, 4, 5, 1, 3, [(1, 4), (1, 1), (2, 3)]⟩) (.L 14313 ⟨4, [(1, 3), (2, 4), (1, 3)], 4, 4, 4, 5, 1, 3, [(1, 4), (2, 3), (1, 4)]⟩)) (.N 14448 ⟨4, [(1, 4), (1, 3), (1, 3)], 3, 4, 3, 4, 1, 1, [(1, 4), (2, 4)]⟩ (.L 14418 ⟨4, [(1, 4), (1, 1), (1, 3)], 3, 4, 4, 4, 1, 1, [(1, 4), (1, 3), (1, 3)]⟩) .E))) (.N 14539 ⟨4, [(1, 4), (2, 4), (1, 4)], 4, 4, 4, 6, 1, 1, [(2, 3), (1, 1), (2, 3)]⟩ (.N 14493 ⟨4, [(1, 4), (2, 1), (1, 3)], 4, 4, 4, 5, 1, 1, [(2, 1), (1, 3), (1, 3)]⟩ (.N 14468 ⟨4, [(1, 4), (1, 4), (2, 3)], 4, 4, 3, 5, 1, 1, [(3, 1), (1, 4)]⟩ (.L 14464 ⟨4, [(1, 4), (1, 4), (1, 4)], 3, 4, 2, 5, 1, 1, [(3, 3)]⟩) (.L 14469 ⟨4, [(1, 4), (1, 4), (2, 4)], 4, 4, 4, 6, 1, 1, [(3, 3), (1, 1), (1, 3)]⟩)) (.N 14538 ⟨4, [(1, 4), (2, 4), (1, 3)], 4, 4, 4, 5, 1, 1, [(2, 3), (1, 3), (1, 4)]⟩ (.L 14523 ⟨4, [(1, 4), (2, 3), (1, 3)], 4, 4, 3, 5, 1, 1, [(2, 1), (2, 4)]⟩) .E)) (.N 15348 ⟨4, [(2, 3), (1, 3), (1, 3)], 4, 4, 3, 5, 1, 1, [(1, 1), (3, 4)]⟩ (.N 15318 ⟨4, [(2, 3), (1, 1), (1, 3)], 4, 4, 4, 5, 1, 1, [(1, 1), (2, 3), (1, 3)]⟩ (.L 14868 ⟨4, [(2, 1), (1, 1), (1, 3)], 4, 4, 4, 5, 1, 1, [(1, 1), (1, 3), (2, 3)]⟩) .E) (.N 15589 ⟨4, [(2, 4), (1, 4), (1, 4)], 4, 4, 4, 6, 1, 1, [(1, 3), (1, 1), (3, 3)]⟩ (.L 15573 ⟨4, [(2, 4), (1, 3), (1, 3)], 4, 4, 4, 5, 1, 1, [(1, 3), (1, 3), (2, 4)]⟩) .E))))))

private def s8Tree_p1 : RankBst :=
  (.N 942 43 (.N 781 1 (.N 150 48 (.N 89 43 (.N 50 14 (.N 41 4 (.N 33 1 (.L 7 1) (.L 35 4)) (.N 43 42 (.L 42 43) (.L 44 43))) (.N 86 4 (.N 52 4 (.L 51 5) (.L 53 5)) (.N 88 3 (.L 87 4) .E))) (.N 106 3 (.N 98 5 (.N 96 14 (.L 95 43) (.L 97 13)) (.N 105 4 (.L 104 5) .E)) (.N 142 6 (.N 140 5 (.L 107 5) (.L 141 2)) (.N 149 7 (.L 143 7) .E)))) (.N 212 60 (.N 195 5 (.N 159 14 (.N 152 48 (.L 151 47) (.L 158 43)) (.N 161 60 (.L 160 59) (.L 194 3))) (.N 204 7 (.N 197 2 (.L 196 45) (.L 203 7)) (.N 206 48 (.L 205 47) .E))) (.N 764 9 (.N 761 5 (.N 214 13 (.L 213 43) (.L 215 14)) (.N 763 44 (.L 762 6) .E)) (.N 773 19 (.N 771 14 (.L 770 38) (.L 772 25)) (.N 780 5 (.L 779 60) .E))))) (.N 872 7 (.N 816 4 (.N 799 18 (.N 790 8 (.N 788 3 (.L 782 2) (.L 789 45)) (.N 797 14 (.L 791 9) (.L 798 26))) (.N 808 1 (.N 806 19 (.L 800 9) (.L 807 2)) (.N 815 1 (.L 809 2) .E))) (.N 833 5 (.N 825 43 (.N 818 4 (.L 817 3) (.L 824 43)) (.N 827 14 (.L 826 42) .E)) (.N 869 2 (.N 835 4 (.L 834 5) (.L 836 4)) (.N 871 6 (.L 870 7) .E)))) (.N 907 47 (.N 890 43 (.N 881 9 (.N 879 48 (.L 878 48) (.L 880 8)) (.N 888 60 (.L 887 14) (.L 889 42))) (.N 899 7 (.N 897 2 (.L 896 5) (.L 898 6)) (.N 906 48 (.L 905 7) .E))) (.N 925 1 (.N 916 59 (.N 914 43 (.L 908 48) (.L 915 14)) (.N 924 5 (.L 917 60) .E)) (.N 934 47 (.N 932 7 (.L 926 2) (.L 933 7)) (.N 941 60 (.L 935 48) .E)))))) (.N 1167 17 (.N 1060 13 (.N 1004 10 (.N 960 31 (.N 951 10 (.N 944 14 (.L 943 13) (.L 950 3)) (.N 953 41 (.L 952 45) (.L 959 12))) (.N 969 2 (.N 962 19 (.L 961 47) (.L 968 9)) (.N 971 2 (.L 970 1) .E))) (.N 1032 28 (.N 1013 2 (.N 1006 27 (.L 1005 35) (.L 1007 50)) (.N 1031 42 (.L 1022 1) .E)) (.N 1049 1 (.N 1034 21 (.L 1033 32) (.L 1040 2)) (.N 1059 21 (.L 1058 28) .E)))) (.N 1122 2 (.N 1078 1 (.N 1069 1 (.N 1067 2 (.L 1061 5) (.L 1068 1)) (.N 1076 1 (.L 1070 1) (.L 1077 1))) (.N 1114 47 (.N 1112 41 (.L 1079 1) (.L 1113 12)) (.N 1121 2 (.L 1115 31) .E))) (.N 1139 22 (.N 1131 2 (.N 1124 2 (.L 1123 1) (.L 1130 2)) (.N 1133 2 (.L 1132 1) .E)) (.N 1148 1 (.N 1141 52 (.L 1140 12) (.L 1142 53)) (.N 1166 32 (.L 1157 1) .E))))) (.N 1312 1 (.N 1256 1 (.N 1196 3 (.N 1184 1 (.N 1169 6 (.L 1168 11) (.L 1175 1)) (.N 1194 22 (.L 1193 13) (.L 1195 4))) (.N 1248 1 (.N 1211 1 (.L 1202 1) (.L 1247 3)) (.N 1250 3 (.L 1249 1) .E))) (.N 1292 1 (.N 1276 2 (.N 1274 4 (.L 1265 1) (.L 1275 2)) (.N 1283 2 (.L 1277 2) .E)) (.N 1304 1 (.N 1302 2 (.L 1301 2) (.L 1303 1)) (.N 1311 1 (.L 1310 1) .E)))) (.N 1373 1 (.N 1356 1 (.N 1321 1 (.N 1319 1 (.L 1313 1) (.L 1320 1)) (.N 1355 3 (.L 1322 1) .E)) (.N 1365 1 (.N 1358 1 (.L 1357 2) (.L 1364 1)) (.N 1367 1 (.L 1366 1) .E))) (.N 1385 2 (.N 1382 3 (.N 1375 1 (.L 1374 1) (.L 1376 1)) (.N 1384 2 (.L 1383 2) .E)) (.N 1410 1 (.N 1400 1 (.L 1391 1) (.L 1409 1)) (.N 1412 1 (.L 1411 1) .E)))))))

private def s8Tree_p2 : RankBst :=
  (.N 2616 1 (.N 2365 1 (.N 2274 9 (.N 2238 1 (.N 2219 10 (.N 1438 3 (.N 1436 3 (.L 1427 1) (.L 1437 3)) (.N 1445 1 (.L 1439 3) (.L 1454 1))) (.N 2228 55 (.N 2221 27 (.L 2220 35) (.L 2222 50)) (.N 2230 1 (.L 2229 3) .E))) (.N 2257 1 (.N 2249 21 (.N 2247 28 (.L 2246 42) (.L 2248 32)) (.N 2256 2 (.L 2255 5) .E)) (.N 2266 1 (.N 2264 1 (.L 2258 1) (.L 2265 1)) (.N 2273 45 (.L 2267 1) .E)))) (.N 2336 19 (.N 2292 2 (.N 2283 9 (.N 2276 14 (.L 2275 37) (.L 2282 26)) (.N 2285 19 (.L 2284 1) (.L 2291 2))) (.N 2328 12 (.N 2294 3 (.L 2293 1) (.L 2327 41)) (.N 2330 31 (.L 2329 47) .E))) (.N 2348 2 (.N 2345 2 (.N 2338 1 (.L 2337 9) (.L 2339 2)) (.N 2347 1 (.L 2346 3) .E)) (.N 2357 12 (.N 2355 41 (.L 2354 10) (.L 2356 35)) (.N 2364 2 (.L 2363 31) .E))))) (.N 2490 2 (.N 2400 1 (.N 2383 40 (.N 2374 1 (.N 2372 2 (.L 2366 2) (.L 2373 2)) (.N 2381 8 (.L 2375 2) (.L 2382 2))) (.N 2392 1 (.N 2390 4 (.L 2384 12) (.L 2391 1)) (.N 2399 1 (.L 2393 1) .E))) (.N 2417 53 (.N 2409 22 (.N 2402 1 (.L 2401 1) (.L 2408 42)) (.N 2411 12 (.L 2410 28) .E)) (.N 2463 2 (.N 2427 1 (.L 2418 1) (.L 2462 22)) (.N 2489 4 (.L 2464 1) .E)))) (.N 2535 1 (.N 2508 1 (.N 2499 1 (.N 2492 2 (.L 2491 1) (.L 2498 1)) (.N 2501 1 (.L 2500 1) (.L 2507 1))) (.N 2517 2 (.N 2510 1 (.L 2509 1) (.L 2516 4)) (.N 2526 1 (.L 2518 1) .E))) (.N 2599 1 (.N 2589 1 (.N 2571 1 (.L 2570 3) (.L 2580 1)) (.N 2598 3 (.L 2597 3) .E)) (.N 2608 1 (.N 2606 1 (.L 2600 1) (.L 2607 1)) (.N 2615 1 (.L 2609 1) .E)))))) (.N 2896 2 (.N 2753 1 (.N 2705 3 (.N 2651 4 (.N 2625 1 (.N 2618 1 (.L 2617 1) (.L 2624 2)) (.N 2634 1 (.L 2626 2) (.L 2643 1))) (.N 2660 2 (.N 2653 2 (.L 2652 3) (.L 2654 2)) (.N 2670 1 (.L 2661 1) .E))) (.N 2741 1 (.N 2733 2 (.N 2707 1 (.L 2706 2) (.L 2732 4)) (.N 2735 2 (.L 2734 1) .E)) (.N 2750 1 (.N 2743 1 (.L 2742 1) (.L 2744 1)) (.N 2752 1 (.L 2751 1) .E)))) (.N 2850 1 (.N 2823 1 (.N 2769 1 (.N 2760 2 (.L 2759 3) (.L 2761 1)) (.N 2813 3 (.L 2778 1) (.L 2814 1))) (.N 2842 1 (.N 2840 3 (.L 2832 1) (.L 2841 3)) (.N 2849 1 (.L 2843 1) .E))) (.N 2867 2 (.N 2859 1 (.N 2852 1 (.L 2851 1) (.L 2858 1)) (.N 2861 1 (.L 2860 1) .E)) (.N 2886 1 (.N 2869 2 (.L 2868 1) (.L 2877 1)) (.N 2895 3 (.L 2894 4) .E))))) (.N 3731 9 (.N 3697 2 (.N 3680 33 (.N 2913 1 (.N 2903 2 (.L 2897 2) (.L 2904 1)) (.N 3678 11 (.L 3677 44) (.L 3679 15))) (.N 3689 2 (.N 3687 5 (.L 3686 14) (.L 3688 3)) (.N 3696 2 (.L 3695 2) .E))) (.N 3714 43 (.N 3706 8 (.N 3704 6 (.L 3698 2) (.L 3705 1)) (.N 3713 4 (.L 3707 4) .E)) (.N 3723 5 (.N 3716 43 (.L 3715 42) (.L 3722 14)) (.N 3725 5 (.L 3724 4) .E)))) (.N 3787 3 (.N 3743 5 (.N 3740 19 (.N 3733 13 (.L 3732 38) (.L 3734 14)) (.N 3742 18 (.L 3741 60) .E)) (.N 3752 3 (.N 3750 2 (.L 3749 2) (.L 3751 2)) (.N 3786 36 (.L 3785 46) .E))) (.N 3804 3 (.N 3796 2 (.N 3794 48 (.L 3788 48) (.L 3795 60)) (.N 3803 2 (.L 3797 2) .E)) (.N 3813 46 (.N 3806 2 (.L 3805 2) (.L 3812 5)) (.N 3815 7 (.L 3814 11) .E)))))))

private def s8Tree_p3 : RankBst :=
  (.N 4352 13 (.N 4057 5 (.N 3885 2 (.N 3851 9 (.N 3839 8 (.N 3830 43 (.N 3823 47 (.L 3822 48) (.L 3824 48)) (.N 3832 1 (.L 3831 14) (.L 3833 60))) (.N 3848 4 (.N 3841 6 (.L 3840 10) (.L 3842 12)) (.N 3850 18 (.L 3849 19) .E))) (.N 3868 16 (.N 3860 2 (.N 3858 2 (.L 3857 3) (.L 3859 2)) (.N 3867 39 (.L 3866 47) .E)) (.N 3877 8 (.N 3875 12 (.L 3869 7) (.L 3876 31)) (.N 3884 2 (.L 3878 19) .E)))) (.N 3974 45 (.N 3941 1 (.N 3921 6 (.N 3887 3 (.L 3886 1) (.L 3920 5)) (.N 3923 9 (.L 3922 44) (.L 3932 1))) (.N 3950 55 (.N 3948 21 (.L 3947 8) (.L 3949 32)) (.N 3968 1 (.L 3959 1) .E))) (.N 4029 12 (.N 3986 1 (.N 3976 37 (.L 3975 14) (.L 3977 14)) (.N 4028 7 (.L 3995 1) .E)) (.N 4049 1 (.N 4031 31 (.L 4030 18) (.L 4040 1)) (.N 4056 58 (.L 4055 15) .E))))) (.N 4191 2 (.N 4119 1 (.N 4094 1 (.N 4082 8 (.N 4067 1 (.L 4058 53) (.L 4076 1)) (.N 4084 40 (.L 4083 51) (.L 4085 12))) (.N 4111 45 (.N 4109 8 (.L 4103 1) (.L 4110 15)) (.N 4118 1 (.L 4112 41) .E))) (.N 4163 56 (.N 4128 1 (.N 4121 1 (.L 4120 1) (.L 4127 1)) (.N 4130 1 (.L 4129 1) .E)) (.N 4175 1 (.N 4165 1 (.L 4164 1) (.L 4166 2)) (.N 4190 42 (.L 4184 1) .E)))) (.N 4283 1 (.N 4220 1 (.N 4211 1 (.N 4193 2 (.L 4192 2) (.L 4202 1)) (.N 4218 2 (.L 4217 6) (.L 4219 1))) (.N 4272 1 (.N 4238 1 (.L 4229 1) (.L 4271 12)) (.N 4274 1 (.L 4273 2) .E))) (.N 4319 1 (.N 4300 35 (.N 4298 10 (.L 4292 1) (.L 4299 3)) (.N 4310 1 (.L 4301 2) .E)) (.N 4328 1 (.N 4326 1 (.L 4325 1) (.L 4327 1)) (.N 4346 1 (.L 4337 1) .E)))))) (.N 5272 11 (.N 5181 2 (.N 5138 50 (.N 4370 1 (.N 4361 1 (.N 4354 2 (.L 4353 3) (.L 4355 2)) (.N 4363 1 (.L 4362 1) (.L 4364 1))) (.N 5135 8 (.N 4372 1 (.L 4371 1) (.L 4373 1)) (.N 5137 49 (.L 5136 40) .E))) (.N 5164 8 (.N 5154 2 (.N 5145 5 (.L 5144 55) (.L 5146 6)) (.N 5163 9 (.L 5162 6) .E)) (.N 5173 8 (.N 5171 14 (.L 5165 38) (.L 5172 19)) (.N 5180 5 (.L 5174 60) .E)))) (.N 5243 2 (.N 5199 19 (.N 5190 14 (.N 5183 2 (.L 5182 1) (.L 5189 9)) (.N 5192 26 (.L 5191 13) (.L 5198 9))) (.N 5208 3 (.N 5201 2 (.L 5200 4) (.L 5207 2)) (.N 5210 2 (.L 5209 2) .E))) (.N 5255 9 (.N 5252 48 (.N 5245 11 (.L 5244 12) (.L 5246 4)) (.N 5254 8 (.L 5253 48) .E)) (.N 5264 2 (.N 5262 2 (.L 5261 14) (.L 5263 2)) (.N 5271 46 (.L 5270 44) .E))))) (.N 5407 8 (.N 5307 3 (.N 5290 1 (.N 5281 8 (.N 5279 48 (.L 5273 36) (.L 5280 48)) (.N 5288 2 (.L 5282 60) (.L 5289 2))) (.N 5299 16 (.N 5297 37 (.L 5291 3) (.L 5298 34)) (.N 5306 19 (.L 5300 24) .E))) (.N 5334 7 (.N 5326 1 (.N 5324 6 (.L 5316 2) (.L 5325 5)) (.N 5333 7 (.L 5327 46) .E)) (.N 5380 20 (.N 5378 39 (.L 5343 43) (.L 5379 52)) (.N 5406 45 (.L 5405 47) .E)))) (.N 5523 1 (.N 5451 2 (.N 5433 14 (.N 5424 1 (.L 5415 26) (.L 5432 16)) (.N 5442 2 (.L 5434 54) .E)) (.N 5505 2 (.N 5487 12 (.L 5486 7) (.L 5496 2)) (.N 5514 7 (.L 5513 5) .E))) (.N 5649 6 (.N 5567 8 (.N 5540 49 (.L 5532 1) (.L 5541 63)) (.N 5648 59 (.L 5568 15) .E)) (.N 5756 56 (.N 5658 1 (.L 5650 1) (.L 5667 1)) (.N 5766 1 (.L 5757 12) .E)))))))

private def s8Tree_p4 : RankBst :=
  (.N 21173 2 (.N 20608 23 (.N 20517 2 (.N 20474 9 (.N 20453 14 (.N 20444 46 (.N 5810 42 (.L 5783 32) (.L 5811 10)) (.N 20446 15 (.L 20445 3) (.L 20447 62))) (.N 20471 8 (.N 20455 10 (.L 20454 2) (.L 20463 2)) (.N 20473 49 (.L 20472 6) .E))) (.N 20500 13 (.N 20490 1 (.N 20481 4 (.L 20480 4) (.L 20482 1)) (.N 20499 33 (.L 20498 11) .E)) (.N 20509 1 (.N 20507 5 (.L 20501 14) (.L 20508 2)) (.N 20516 2 (.L 20510 2) .E)))) (.N 20579 10 (.N 20562 2 (.N 20553 48 (.N 20519 2 (.L 20518 1) (.L 20552 36)) (.N 20555 48 (.L 20554 18) (.L 20561 60))) (.N 20571 2 (.N 20564 2 (.L 20563 1) (.L 20570 3)) (.N 20573 2 (.L 20572 1) .E))) (.N 20591 3 (.N 20588 19 (.N 20581 11 (.L 20580 12) (.L 20582 4)) (.N 20590 1 (.L 20589 9) .E)) (.N 20600 3 (.N 20598 2 (.L 20597 2) (.L 20599 1)) (.N 20607 29 (.L 20606 15) .E))))) (.N 20760 1 (.N 20643 48 (.N 20626 1 (.N 20617 1 (.N 20615 3 (.L 20609 53) (.L 20616 1)) (.N 20624 1 (.L 20618 1) (.L 20625 1))) (.N 20635 6 (.N 20633 13 (.L 20627 1) (.L 20634 51)) (.N 20642 53 (.L 20636 17) .E))) (.N 20716 1 (.N 20689 1 (.N 20687 7 (.L 20652 2) (.L 20688 4)) (.N 20715 6 (.L 20714 8) .E)) (.N 20742 3 (.N 20733 1 (.L 20724 1) (.L 20741 7)) (.N 20751 1 (.L 20743 1) .E)))) (.N 20876 18 (.N 20832 1 (.N 20814 1 (.N 20796 1 (.L 20795 58) (.L 20805 1)) (.N 20823 3 (.L 20822 7) .E)) (.N 20851 2 (.N 20849 4 (.L 20841 1) (.L 20850 1)) (.N 20868 1 (.L 20859 1) .E))) (.N 21065 1 (.N 20959 1 (.N 20957 1 (.L 20877 1) (.L 20958 1)) (.N 20976 1 (.L 20967 1) .E)) (.N 21092 1 (.N 21075 1 (.L 21066 1) (.L 21084 1)) (.N 21120 1 (.L 21119 2) .E)))))) (.N 21470 7 (.N 21302 14 (.N 21230 55 (.N 21202 49 (.N 21182 9 (.N 21175 5 (.L 21174 11) (.L 21176 50)) (.N 21200 37 (.L 21191 1) (.L 21201 16))) (.N 21227 40 (.N 21209 3 (.L 21203 6) (.L 21218 1)) (.N 21229 13 (.L 21228 50) .E))) (.N 21290 48 (.N 21282 4 (.N 21245 2 (.L 21236 5) (.L 21281 12)) (.N 21284 48 (.L 21283 30) .E)) (.N 21299 2 (.N 21292 1 (.L 21291 9) (.L 21293 9)) (.N 21301 1 (.L 21300 2) .E)))) (.N 21353 1 (.N 21336 46 (.N 21311 19 (.N 21309 24 (.L 21308 34) (.L 21310 52)) (.N 21326 2 (.L 21317 3) (.L 21335 49))) (.N 21345 1 (.N 21338 7 (.L 21337 16) (.L 21344 19)) (.N 21347 1 (.L 21346 1) .E))) (.N 21365 7 (.N 21362 13 (.N 21355 1 (.L 21354 1) (.L 21356 1)) (.N 21364 16 (.L 21363 10) .E)) (.N 21418 1 (.N 21380 2 (.L 21371 65) (.L 21416 7)) (.N 21445 1 (.L 21443 59) .E))))) (.N 21914 19 (.N 21731 1 (.N 21605 4 (.N 21533 1 (.N 21488 1 (.L 21479 1) (.L 21524 17)) (.N 21551 4 (.L 21542 1) (.L 21578 49))) (.N 21688 1 (.N 21661 1 (.L 21659 1) (.L 21686 1)) (.N 21722 1 (.L 21713 3) .E))) (.N 21902 5 (.N 21794 1 (.N 21776 1 (.L 21767 1) (.L 21785 1)) (.N 21848 2 (.L 21821 1) .E)) (.N 21911 38 (.N 21904 44 (.L 21903 6) (.L 21905 9)) (.N 21913 25 (.L 21912 14) .E)))) (.N 21948 2 (.N 21931 8 (.N 21923 2 (.N 21921 5 (.L 21920 60) (.L 21922 1)) (.N 21930 45 (.L 21929 3) .E)) (.N 21940 18 (.N 21938 14 (.L 21932 9) (.L 21939 26)) (.N 21947 19 (.L 21941 9) .E))) (.N 21965 26 (.N 21957 9 (.N 21950 2 (.L 21949 2) (.L 21956 45)) (.N 21959 14 (.L 21958 37) .E)) (.N 21974 2 (.N 21967 59 (.L 21966 9) (.L 21968 19)) (.N 21976 1 (.L 21975 2) .E)))))))

private def s8Tree_p5 : RankBst :=
  (.N 22497 2 (.N 22175 2 (.N 22073 4 (.N 22039 35 (.N 22022 9 (.N 22013 7 (.N 22011 7 (.L 22010 2) (.L 22012 6)) (.N 22020 48 (.L 22019 48) (.L 22021 8))) (.N 22031 43 (.N 22029 60 (.L 22028 14) (.L 22030 42)) (.N 22038 41 (.L 22037 10) .E))) (.N 22056 2 (.N 22048 59 (.N 22046 31 (.L 22040 12) (.L 22047 19)) (.N 22055 2 (.L 22049 9) .E)) (.N 22065 2 (.N 22058 3 (.L 22057 2) (.L 22064 8)) (.N 22067 12 (.L 22066 40) .E)))) (.N 22103 2 (.N 22091 42 (.N 22082 9 (.N 22075 18 (.L 22074 48) (.L 22076 48)) (.N 22084 1 (.L 22083 14) (.L 22085 2))) (.N 22100 12 (.N 22093 28 (.L 22092 10) (.L 22094 41)) (.N 22102 2 (.L 22101 31) .E))) (.N 22147 3 (.N 22112 2 (.N 22110 2 (.L 22109 2) (.L 22111 2)) (.N 22146 52 (.L 22145 22) .E)) (.N 22172 13 (.N 22157 1 (.L 22148 2) (.L 22166 1)) (.N 22174 2 (.L 22173 4) .E))))) (.N 22336 2 (.N 22280 22 (.N 22220 1 (.N 22200 21 (.N 22193 1 (.L 22184 1) (.L 22199 28)) (.N 22202 2 (.L 22201 2) (.L 22211 1))) (.N 22256 1 (.N 22254 53 (.L 22253 12) (.L 22255 2)) (.N 22274 1 (.L 22265 1) .E))) (.N 22308 17 (.N 22292 1 (.N 22282 2 (.L 22281 3) (.L 22283 1)) (.N 22307 32 (.L 22301 1) .E)) (.N 22328 1 (.N 22310 1 (.L 22309 2) (.L 22319 1)) (.N 22335 3 (.L 22334 4) .E)))) (.N 22409 1 (.N 22354 1 (.N 22345 1 (.N 22343 1 (.L 22337 3) (.L 22344 1)) (.N 22352 1 (.L 22346 1) (.L 22353 1))) (.N 22390 2 (.N 22388 3 (.L 22355 1) (.L 22389 2)) (.N 22400 1 (.L 22391 2) .E))) (.N 22442 2 (.N 22418 2 (.N 22416 3 (.L 22415 3) (.L 22417 2)) (.N 22436 1 (.L 22427 1) .E)) (.N 22454 1 (.N 22444 2 (.L 22443 2) (.L 22445 2)) (.N 22496 2 (.L 22463 1) .E)))))) (.N 23433 5 (.N 23360 5 (.N 22562 1 (.N 22526 1 (.N 22517 1 (.N 22499 1 (.L 22498 2) (.L 22508 1)) (.N 22524 3 (.L 22523 3) (.L 22525 2))) (.N 22551 3 (.N 22544 1 (.L 22535 1) (.L 22550 2)) (.N 22553 1 (.L 22552 2) .E))) (.N 22587 1 (.N 22579 2 (.N 22577 4 (.L 22571 1) (.L 22578 3)) (.N 22586 1 (.L 22580 3) .E)) (.N 22596 1 (.N 22589 1 (.L 22588 1) (.L 22595 1)) (.N 22598 1 (.L 22597 1) .E)))) (.N 23399 2 (.N 23387 47 (.N 23369 38 (.N 23362 44 (.L 23361 11) (.L 23363 9)) (.N 23371 25 (.L 23370 14) (.L 23379 2))) (.N 23396 8 (.N 23389 49 (.L 23388 16) (.L 23390 14)) (.N 23398 3 (.L 23397 4) .E))) (.N 23416 3 (.N 23408 2 (.N 23406 3 (.L 23405 2) (.L 23407 2)) (.N 23415 4 (.L 23414 1) .E)) (.N 23425 42 (.N 23423 43 (.L 23417 4) (.L 23424 43)) (.N 23432 5 (.L 23426 14) .E))))) (.N 23524 6 (.N 23495 39 (.N 23478 48 (.N 23469 7 (.N 23435 4 (.L 23434 4) (.L 23468 46)) (.N 23471 7 (.L 23470 3) (.L 23477 48))) (.N 23487 60 (.N 23480 9 (.L 23479 8) (.L 23486 14)) (.N 23489 43 (.L 23488 1) .E))) (.N 23507 2 (.N 23504 31 (.N 23497 52 (.L 23496 7) (.L 23498 12)) (.N 23506 59 (.L 23505 19) .E)) (.N 23516 2 (.N 23514 3 (.L 23513 2) (.L 23515 2)) (.N 23523 10 (.L 23522 8) .E)))) (.N 23605 5 (.N 23551 45 (.N 23541 2 (.N 23531 4 (.L 23525 12) (.L 23532 19)) (.N 23550 5 (.L 23549 47) .E)) (.N 23568 1 (.N 23558 12 (.L 23552 7) (.L 23559 31)) (.N 23604 5 (.L 23603 15) .E))) (.N 23641 1 (.N 23633 9 (.N 23631 45 (.L 23630 8) (.L 23632 32)) (.N 23640 1 (.L 23639 1) .E)) (.N 23650 1 (.N 23648 1 (.L 23642 1) (.L 23649 1)) (.N 23657 21 (.L 23651 1) .E)))))))

private def s8Tree_p6 : RankBst :=
  (.N 24207 60 (.N 23983 2 (.N 23801 1 (.N 23750 1 (.N 23738 15 (.N 23711 58 (.N 23667 1 (.L 23659 6) (.L 23676 1)) (.N 23721 1 (.L 23712 53) (.L 23730 1))) (.N 23747 1 (.N 23740 35 (.L 23739 41) (.L 23741 1)) (.N 23749 1 (.L 23748 1) .E))) (.N 23767 11 (.N 23759 1 (.N 23757 1 (.L 23756 1) (.L 23758 1)) (.N 23766 46 (.L 23765 32) .E)) (.N 23793 56 (.N 23784 1 (.L 23775 1) (.L 23792 59)) (.N 23795 12 (.L 23794 6) .E)))) (.N 23892 1 (.N 23875 2 (.N 23847 35 (.N 23811 1 (.L 23802 1) (.L 23846 10)) (.N 23873 13 (.L 23848 2) (.L 23874 2))) (.N 23884 1 (.N 23882 1 (.L 23876 2) (.L 23883 1)) (.N 23891 1 (.L 23885 1) .E))) (.N 23919 1 (.N 23901 2 (.N 23894 1 (.L 23893 1) (.L 23900 2)) (.N 23910 1 (.L 23902 2) .E)) (.N 23973 1 (.N 23955 2 (.L 23954 3) (.L 23964 1)) (.N 23982 2 (.L 23981 3) .E))))) (.N 24101 2 (.N 24035 4 (.N 24001 1 (.N 23992 1 (.N 23990 1 (.L 23984 1) (.L 23991 1)) (.N 23999 1 (.L 23993 1) (.L 24000 1))) (.N 24010 2 (.N 24008 2 (.L 24002 1) (.L 24009 17)) (.N 24027 1 (.L 24018 1) .E))) (.N 24089 44 (.N 24044 1 (.N 24037 3 (.L 24036 3) (.L 24038 3)) (.N 24054 1 (.L 24045 1) .E)) (.N 24098 14 (.N 24091 15 (.L 24090 11) (.L 24092 33)) (.N 24100 3 (.L 24099 5) .E)))) (.N 24146 14 (.N 24118 8 (.N 24110 2 (.N 24108 2 (.L 24107 2) (.L 24109 2)) (.N 24117 1 (.L 24116 6) .E)) (.N 24143 9 (.N 24125 4 (.L 24119 4) (.L 24134 14)) (.N 24145 13 (.L 24144 38) .E))) (.N 24163 2 (.N 24155 5 (.N 24153 60 (.L 24152 19) (.L 24154 18)) (.N 24162 2 (.L 24161 2) .E)) (.N 24199 3 (.N 24197 46 (.L 24164 3) (.L 24198 36)) (.N 24206 48 (.L 24200 48) .E)))))) (.N 24837 5 (.N 24386 45 (.N 24253 6 (.N 24225 46 (.N 24216 3 (.N 24209 2 (.L 24208 2) (.L 24215 2)) (.N 24218 2 (.L 24217 2) (.L 24224 5))) (.N 24242 43 (.N 24227 7 (.L 24226 11) (.L 24233 7)) (.N 24252 10 (.L 24251 8) .E))) (.N 24281 7 (.N 24278 47 (.N 24260 4 (.L 24254 12) (.L 24269 3)) (.N 24280 16 (.L 24279 39) .E)) (.N 24334 44 (.N 24296 2 (.L 24287 12) (.L 24332 5)) (.N 24361 32 (.L 24359 8) .E)))) (.N 24647 1 (.N 24521 8 (.N 24449 1 (.N 24404 1 (.L 24395 26) (.L 24440 7)) (.N 24467 15 (.L 24458 1) (.L 24494 8))) (.N 24604 2 (.N 24577 1 (.L 24575 56) (.L 24602 42)) (.N 24638 1 (.L 24629 6) .E))) (.N 24819 1 (.N 24710 10 (.N 24692 1 (.L 24683 12) (.L 24701 1)) (.N 24764 13 (.L 24737 1) .E)) (.N 24829 42 (.N 24827 4 (.L 24821 4) (.L 24828 43)) (.N 24836 14 (.L 24830 43) .E))))) (.N 24928 6 (.N 24872 4 (.N 24855 19 (.N 24846 9 (.N 24839 5 (.L 24838 4) (.L 24845 6)) (.N 24848 38 (.L 24847 8) (.L 24854 14))) (.N 24864 2 (.N 24857 60 (.L 24856 8) (.L 24863 5)) (.N 24866 2 (.L 24865 1) .E))) (.N 24884 5 (.N 24881 43 (.N 24874 3 (.L 24873 4) (.L 24875 43)) (.N 24883 13 (.L 24882 14) .E)) (.N 24893 5 (.N 24891 4 (.L 24890 5) (.L 24892 3)) (.N 24927 2 (.L 24926 5) .E)))) (.N 24962 48 (.N 24945 14 (.N 24937 47 (.N 24935 7 (.L 24929 7) (.L 24936 48)) (.N 24944 43 (.L 24938 48) .E)) (.N 24954 46 (.N 24947 60 (.L 24946 59) (.L 24953 44)) (.N 24956 36 (.L 24955 11) .E))) (.N 24974 3 (.N 24971 2 (.N 24964 8 (.L 24963 48) (.L 24965 60)) (.N 24973 1 (.L 24972 2) .E)) (.N 24983 2 (.N 24981 5 (.L 24980 3) (.L 24982 45)) (.N 24990 7 (.L 24989 7) .E)))))))

private def s8Tree_p7 : RankBst :=
  (.N 25468 2 (.N 25205 31 (.N 25106 1 (.N 25026 43 (.N 25009 1 (.N 25000 13 (.N 24998 60 (.L 24992 48) (.L 24999 43)) (.N 25007 6 (.L 25001 14) (.L 25008 5))) (.N 25018 47 (.N 25016 7 (.L 25010 46) (.L 25017 7)) (.N 25025 60 (.L 25019 48) .E))) (.N 25070 9 (.N 25062 52 (.N 25028 14 (.L 25027 13) (.L 25061 39)) (.N 25064 50 (.L 25063 20) .E)) (.N 25090 8 (.N 25088 47 (.L 25079 1) (.L 25089 45)) (.N 25097 14 (.L 25091 14) .E)))) (.N 25171 18 (.N 25127 2 (.N 25118 8 (.N 25116 14 (.L 25115 16) (.L 25117 54)) (.N 25125 2 (.L 25124 4) (.L 25126 1))) (.N 25136 2 (.N 25134 2 (.L 25133 3) (.L 25135 1)) (.N 25170 12 (.L 25169 7) .E))) (.N 25188 2 (.N 25180 1 (.N 25178 19 (.L 25172 31) (.L 25179 2)) (.N 25187 3 (.L 25181 2) .E)) (.N 25197 7 (.N 25190 2 (.L 25189 1) (.L 25196 5)) (.N 25199 12 (.L 25198 6) .E))))) (.N 25361 1 (.N 25305 35 (.N 25250 8 (.N 25225 57 (.N 25223 49 (.L 25214 1) (.L 25224 63)) (.N 25232 3 (.L 25226 12) (.L 25241 1))) (.N 25259 53 (.N 25252 21 (.L 25251 15) (.L 25253 58)) (.N 25304 15 (.L 25268 1) .E))) (.N 25333 1 (.N 25322 1 (.N 25307 5 (.L 25306 1) (.L 25313 1)) (.N 25332 6 (.L 25331 59) .E)) (.N 25358 45 (.N 25340 1 (.L 25334 2) (.L 25349 1)) (.N 25360 1 (.L 25359 9) .E)))) (.N 25423 1 (.N 25379 1 (.N 25370 1 (.N 25368 1 (.L 25367 1) (.L 25369 1)) (.N 25377 1 (.L 25376 1) (.L 25378 1))) (.N 25415 1 (.N 25413 1 (.L 25412 41) (.L 25414 2)) (.N 25422 1 (.L 25421 1) .E))) (.N 25440 12 (.N 25432 1 (.N 25430 1 (.L 25424 1) (.L 25431 1)) (.N 25439 56 (.L 25433 1) .E)) (.N 25457 1 (.N 25442 1 (.L 25441 1) (.L 25448 1)) (.N 25467 1 (.L 25466 32) .E)))))) (.N 25709 37 (.N 25602 14 (.N 25557 1 (.N 25502 2 (.N 25493 42 (.N 25475 1 (.L 25469 1) (.L 25484 1)) (.N 25495 2 (.L 25494 10) (.L 25496 3))) (.N 25549 61 (.N 25547 8 (.L 25511 1) (.L 25548 40)) (.N 25556 55 (.L 25550 50) .E))) (.N 25574 35 (.N 25566 1 (.N 25559 1 (.L 25558 1) (.L 25565 1)) (.N 25568 1 (.L 25567 1) .E)) (.N 25583 3 (.N 25576 20 (.L 25575 50) (.L 25577 55)) (.N 25601 9 (.L 25592 1) .E)))) (.N 25664 1 (.N 25620 3 (.N 25611 19 (.N 25604 26 (.L 25603 13) (.L 25610 9)) (.N 25613 2 (.L 25612 1) (.L 25619 2))) (.N 25656 12 (.N 25622 2 (.L 25621 1) (.L 25655 2)) (.N 25658 4 (.L 25657 11) .E))) (.N 25676 1 (.N 25673 1 (.N 25666 1 (.L 25665 1) (.L 25667 1)) (.N 25675 1 (.L 25674 1) .E)) (.N 25685 12 (.N 25683 17 (.L 25682 27) (.L 25684 8)) (.N 25700 1 (.L 25691 1) .E))))) (.N 26087 1 (.N 25819 1 (.N 25738 16 (.N 25718 19 (.N 25711 16 (.L 25710 34) (.L 25712 24)) (.N 25736 47 (.L 25727 2) (.L 25737 56))) (.N 25790 10 (.N 25745 1 (.L 25739 7) (.L 25754 1)) (.N 25817 59 (.L 25792 1) .E))) (.N 25925 1 (.N 25898 1 (.N 25853 1 (.L 25844 45) (.L 25862 1)) (.N 25916 1 (.L 25907 1) .E)) (.N 26035 1 (.N 25979 1 (.L 25952 1) (.L 26033 1)) (.N 26062 1 (.L 26060 2) .E)))) (.N 27061 1 (.N 26195 1 (.N 26150 1 (.N 26105 1 (.L 26096 1) (.L 26141 1)) (.N 26168 1 (.L 26159 1) .E)) (.N 27032 20 (.N 27005 17 (.L 26222 1) (.L 27007 1)) (.N 27059 2 (.L 27034 1) .E))) (.N 27169 2 (.N 27140 1 (.N 27122 1 (.L 27113 1) (.L 27131 1)) (.N 27168 1 (.L 27167 20) .E)) (.N 27194 1 (.N 27176 1 (.L 27170 1) (.L 27185 1)) (.N 27736 1 (.L 27734 17) .E)))))))

private def s8Tree_p8 : RankBst :=
  (.N 31397 1 (.N 29975 16 (.N 28708 1 (.N 28463 51 (.N 27896 3 (.N 27842 1 (.N 27788 2 (.L 27763 1) (.L 27790 1)) (.N 27860 1 (.L 27851 1) (.L 27869 1))) (.N 27905 1 (.N 27898 2 (.L 27897 1) (.L 27899 1)) (.N 27923 1 (.L 27914 1) .E))) (.N 28571 2 (.N 28517 2 (.N 28490 4 (.L 28465 1) (.L 28492 1)) (.N 28535 1 (.L 28526 1) .E)) (.N 28625 1 (.N 28589 1 (.L 28580 1) (.L 28598 1)) (.N 28706 1 (.L 28652 1) .E)))) (.N 28978 1 (.N 28832 1 (.N 28769 1 (.N 28735 1 (.L 28733 1) (.L 28760 1)) (.N 28814 1 (.L 28778 1) (.L 28823 1))) (.N 28949 1 (.N 28868 1 (.L 28841 1) (.L 28895 1)) (.N 28976 1 (.L 28951 1) .E))) (.N 29084 1 (.N 29057 1 (.N 29012 1 (.L 29003 1) (.L 29021 1)) (.N 29075 1 (.L 29066 1) .E)) (.N 29923 2 (.N 29138 1 (.L 29111 1) (.L 29921 56)) (.N 29950 1 (.L 29948 2) .E))))) (.N 30515 1 (.N 30236 1 (.N 30110 1 (.N 30038 1 (.N 29993 1 (.L 29984 2) (.L 30029 7)) (.N 30056 1 (.L 30047 1) (.L 30083 2))) (.N 30193 1 (.N 30166 1 (.L 30164 1) (.L 30191 2)) (.N 30227 1 (.L 30218 1) .E))) (.N 30407 1 (.N 30299 1 (.N 30281 1 (.L 30272 1) (.L 30290 1)) (.N 30353 1 (.L 30326 1) .E)) (.N 30461 1 (.N 30434 2 (.L 30409 1) (.L 30436 1)) (.N 30479 1 (.L 30470 1) .E)))) (.N 30704 2 (.N 30651 1 (.N 30569 1 (.N 30533 1 (.L 30524 1) (.L 30542 1)) (.N 30650 3 (.L 30596 1) .E)) (.N 30668 1 (.N 30653 2 (.L 30652 2) (.L 30659 1)) (.N 30679 1 (.L 30677 2) .E))) (.N 30812 1 (.N 30767 1 (.N 30722 1 (.L 30713 1) (.L 30758 1)) (.N 30785 1 (.L 30776 1) .E)) (.N 31381 3 (.N 31379 10 (.L 30840 1) (.L 31380 1)) (.N 31388 1 (.L 31382 2) .E)))))) (.N 34459 2 (.N 33566 1 (.N 32111 1 (.N 31505 1 (.N 31442 1 (.N 31408 1 (.L 31406 52) (.L 31433 2)) (.N 31487 1 (.L 31451 1) (.L 31496 1))) (.N 32108 2 (.N 31541 1 (.L 31514 1) (.L 31569 1)) (.N 32110 1 (.L 32109 2) .E))) (.N 32180 1 (.N 32137 1 (.N 32126 1 (.L 32117 1) (.L 32135 2)) (.N 32171 1 (.L 32162 2) .E)) (.N 32243 1 (.N 32225 1 (.L 32216 1) (.L 32234 1)) (.N 32298 1 (.L 32270 1) .E)))) (.N 33746 1 (.N 33692 1 (.N 33620 1 (.N 33593 1 (.L 33568 1) (.L 33595 1)) (.N 33674 1 (.L 33622 1) (.L 33683 1))) (.N 33730 1 (.N 33728 1 (.L 33701 1) (.L 33729 1)) (.N 33737 1 (.L 33731 1) .E))) (.N 34351 1 (.N 34322 2 (.N 34295 3 (.L 33755 1) (.L 34297 1)) (.N 34349 2 (.L 34324 1) .E)) (.N 34430 1 (.N 34412 1 (.L 34403 1) (.L 34421 1)) (.N 34458 1 (.L 34457 2) .E))))) (.N 35429 1 (.N 35159 1 (.N 35053 1 (.N 34484 1 (.N 34466 1 (.L 34460 1) (.L 34475 1)) (.N 35026 1 (.L 35024 1) (.L 35051 1))) (.N 35132 1 (.N 35087 1 (.L 35078 1) (.L 35096 1)) (.N 35150 1 (.L 35141 1) .E))) (.N 35321 1 (.N 35269 1 (.N 35213 1 (.L 35186 1) (.L 35267 1)) (.N 35296 1 (.L 35294 1) .E)) (.N 35384 1 (.N 35339 1 (.L 35330 1) (.L 35375 1)) (.N 35402 1 (.L 35393 1) .E)))) (.N 35699 1 (.N 35573 1 (.N 35537 1 (.N 35510 1 (.L 35456 1) (.L 35512 1)) (.N 35564 1 (.L 35539 1) .E)) (.N 35636 1 (.N 35618 1 (.L 35582 1) (.L 35627 1)) (.N 35672 1 (.L 35645 1) .E))) (.N 36554 1 (.N 36511 1 (.N 36484 1 (.L 36482 2) (.L 36509 1)) (.N 36545 1 (.L 36536 2) .E)) (.N 36617 1 (.N 36599 1 (.L 36590 1) (.L 36608 1)) (.N 36671 1 (.L 36644 1) .E)))))))

private def s8Tree_p9 : RankBst :=
  (.N 60612 1 (.N 38102 1 (.N 37214 2 (.N 36995 1 (.N 36842 1 (.N 36779 1 (.N 36752 1 (.L 36727 1) (.L 36754 1)) (.N 36797 1 (.L 36788 1) (.L 36833 1))) (.N 36914 1 (.N 36860 1 (.L 36851 1) (.L 36887 1)) (.N 36970 1 (.L 36968 1) .E))) (.N 37094 1 (.N 37040 1 (.N 37022 1 (.L 36997 1) (.L 37031 1)) (.N 37085 1 (.L 37076 1) .E)) (.N 37211 2 (.N 37130 1 (.L 37103 1) (.L 37157 1)) (.N 37213 2 (.L 37212 1) .E)))) (.N 37941 1 (.N 37319 1 (.N 37240 1 (.N 37229 1 (.L 37220 1) (.L 37238 2)) (.N 37274 1 (.L 37265 2) (.L 37283 1))) (.N 37373 1 (.N 37337 1 (.L 37328 1) (.L 37346 1)) (.N 37940 2 (.L 37401 1) .E))) (.N 37994 1 (.N 37958 1 (.N 37943 1 (.L 37942 1) (.L 37949 1)) (.N 37969 1 (.L 37967 1) .E)) (.N 38057 1 (.N 38012 1 (.L 38003 1) (.L 38048 1)) (.N 38075 1 (.L 38066 1) .E))))) (.N 59883 1 (.N 38795 1 (.N 38696 2 (.N 38671 1 (.N 38669 2 (.L 38130 1) (.L 38670 2)) (.N 38678 1 (.L 38672 1) (.L 38687 1))) (.N 38741 1 (.N 38723 2 (.L 38698 1) (.L 38732 1)) (.N 38786 1 (.L 38777 1) .E))) (.N 59837 20 (.N 59810 17 (.N 38831 1 (.L 38804 1) (.L 38859 1)) (.N 59812 1 (.L 59811 9) .E)) (.N 59865 50 (.N 59839 1 (.L 59838 4) (.L 59864 8)) (.N 59874 1 (.L 59866 1) .E)))) (.N 60000 1 (.N 59964 1 (.N 59937 1 (.N 59919 1 (.L 59918 12) (.L 59928 1)) (.N 59946 3 (.L 59945 5) (.L 59955 1))) (.N 59982 1 (.N 59973 1 (.L 59972 20) (.L 59974 1)) (.N 59999 4 (.L 59991 1) .E))) (.N 60568 1 (.N 60541 1 (.N 60539 17 (.L 60215 1) (.L 60540 52)) (.N 60567 2 (.L 60566 13) .E)) (.N 60594 2 (.N 60585 1 (.L 60576 1) (.L 60593 11)) (.N 60603 1 (.L 60595 1) .E)))))) (.N 61404 7 (.N 61053 1 (.N 60729 1 (.N 60693 1 (.N 60666 1 (.N 60648 1 (.L 60647 6) (.L 60657 1)) (.N 60675 2 (.L 60674 51) (.L 60684 1))) (.N 60711 1 (.N 60702 1 (.L 60701 10) (.L 60703 1)) (.N 60728 4 (.L 60720 1) .E))) (.N 60918 1 (.N 60819 1 (.N 60810 1 (.L 60809 1) (.L 60811 1)) (.N 60917 1 (.L 60828 1) .E)) (.N 60971 1 (.N 60936 1 (.L 60927 1) (.L 60944 1)) (.N 61052 1 (.L 60972 1) .E)))) (.N 61296 16 (.N 61187 1 (.N 61160 1 (.N 61062 1 (.L 61054 1) (.L 61071 1)) (.N 61170 1 (.L 61161 1) (.L 61179 1))) (.N 61269 52 (.N 61215 1 (.L 61214 1) (.L 61268 34)) (.N 61295 13 (.L 61270 6) .E))) (.N 61332 1 (.N 61322 16 (.N 61305 1 (.L 61297 1) (.L 61314 1)) (.N 61324 1 (.L 61323 6) .E)) (.N 61386 2 (.N 61376 24 (.L 61341 1) (.L 61377 19)) (.N 61403 10 (.L 61395 2) .E))))) (.N 61899 1 (.N 61646 1 (.N 61457 18 (.N 61431 1 (.N 61422 1 (.L 61413 1) (.L 61430 49)) (.N 61440 1 (.L 61432 1) (.L 61449 1))) (.N 61540 1 (.N 61538 1 (.L 61458 1) (.L 61539 1)) (.N 61557 1 (.L 61548 1) .E))) (.N 61781 1 (.N 61673 1 (.N 61656 1 (.L 61647 1) (.L 61665 1)) (.N 61701 1 (.L 61700 2) .E)) (.N 61800 1 (.N 61783 1 (.L 61782 1) (.L 61791 1)) (.N 61890 1 (.L 61889 1) .E)))) (.N 62781 55 (.N 62728 1 (.N 61944 1 (.N 61916 1 (.L 61908 1) (.L 61943 2)) (.N 62727 5 (.L 62726 56) .E)) (.N 62763 1 (.N 62754 45 (.L 62753 47) (.L 62755 1)) (.N 62780 16 (.L 62772 1) .E))) (.N 62853 1 (.N 62834 7 (.N 62790 2 (.L 62782 37) (.L 62799 2)) (.N 62844 1 (.L 62835 1) .E)) (.N 62880 1 (.N 62862 1 (.L 62861 10) (.L 62871 1)) (.N 62889 51 (.L 62888 20) .E)))))))

private def s8Tree_p10 : RankBst :=
  (.N 64338 1 (.N 63843 1 (.N 63482 47 (.N 63240 1 (.N 63105 1 (.N 62998 1 (.N 62996 1 (.L 62916 1) (.L 62997 1)) (.N 63015 1 (.L 63006 1) (.L 63104 1))) (.N 63158 2 (.N 63123 1 (.L 63114 1) (.L 63131 1)) (.N 63239 1 (.L 63159 1) .E))) (.N 63366 1 (.N 63347 1 (.N 63249 1 (.L 63241 1) (.L 63258 1)) (.N 63357 1 (.L 63348 1) .E)) (.N 63455 27 (.N 63401 2 (.L 63374 1) (.L 63402 1)) (.N 63457 20 (.L 63456 2) .E)))) (.N 63591 7 (.N 63519 1 (.N 63501 1 (.N 63484 2 (.L 63483 16) (.L 63492 2)) (.N 63510 2 (.L 63509 50) (.L 63511 1))) (.N 63573 1 (.N 63563 17 (.L 63528 1) (.L 63564 1)) (.N 63590 56 (.L 63582 1) .E))) (.N 63725 1 (.N 63618 1 (.N 63609 1 (.L 63600 1) (.L 63617 20)) (.N 63645 1 (.L 63644 2) .E)) (.N 63744 1 (.N 63727 1 (.L 63726 1) (.L 63735 1)) (.N 63834 1 (.L 63833 1) .E))))) (.N 64230 1 (.N 64130 2 (.N 63978 1 (.N 63888 1 (.N 63860 1 (.L 63852 1) (.L 63887 2)) (.N 63969 1 (.L 63968 1) (.L 63970 1))) (.N 64086 1 (.N 64076 1 (.L 63987 1) (.L 64077 1)) (.N 64103 1 (.L 64095 1) .E))) (.N 64194 1 (.N 64186 15 (.N 64184 61 (.L 64131 1) (.L 64185 16)) (.N 64193 1 (.L 64187 33) .E)) (.N 64212 50 (.N 64203 1 (.L 64195 1) (.L 64211 11)) (.N 64221 1 (.L 64213 1) .E)))) (.N 64293 1 (.N 64249 1 (.N 64241 1 (.N 64239 55 (.L 64238 50) (.L 64240 1)) (.N 64248 1 (.L 64247 1) .E)) (.N 64258 1 (.N 64256 1 (.L 64250 1) (.L 64257 1)) (.N 64292 46 (.L 64259 1) .E))) (.N 64310 1 (.N 64302 1 (.N 64295 1 (.L 64294 1) (.L 64301 1)) (.N 64304 1 (.L 64303 1) .E)) (.N 64319 5 (.N 64312 1 (.L 64311 1) (.L 64313 1)) (.N 64329 1 (.L 64320 1) .E)))))) (.N 65102 2 (.N 64815 1 (.N 64562 1 (.N 64373 30 (.N 64349 9 (.N 64347 1 (.L 64346 13) (.L 64348 6)) (.N 64356 1 (.L 64355 3) (.L 64365 1))) (.N 64456 1 (.N 64454 1 (.L 64374 1) (.L 64455 21)) (.N 64473 1 (.L 64464 1) .E))) (.N 64697 1 (.N 64589 1 (.N 64572 1 (.L 64563 1) (.L 64581 1)) (.N 64617 1 (.L 64616 1) .E)) (.N 64716 1 (.N 64699 1 (.L 64698 1) (.L 64707 1)) (.N 64806 1 (.L 64805 1) .E)))) (.N 64969 1 (.N 64940 52 (.N 64860 1 (.N 64832 1 (.L 64824 1) (.L 64859 1)) (.N 64914 2 (.L 64913 32) (.L 64915 3))) (.N 64959 1 (.N 64942 1 (.L 64941 2) (.L 64950 1)) (.N 64968 2 (.L 64967 21) .E))) (.N 65048 3 (.N 65022 1 (.N 64986 1 (.L 64977 1) (.L 65021 17)) (.N 65040 1 (.L 65031 1) .E)) (.N 65067 1 (.N 65050 1 (.L 65049 1) (.L 65058 1)) (.N 65076 1 (.L 65075 2) .E))))) (.N 67263 1 (.N 67154 1 (.N 67101 1 (.N 66398 1 (.N 65156 1 (.L 65103 1) (.L 65158 1)) (.N 66533 2 (.L 66400 1) (.L 67100 1))) (.N 67129 1 (.N 67127 1 (.L 67102 1) (.L 67128 1)) (.N 67146 1 (.L 67137 1) .E))) (.N 67218 1 (.N 67173 1 (.N 67156 1 (.L 67155 1) (.L 67164 1)) (.N 67209 1 (.L 67208 1) .E)) (.N 67245 1 (.N 67235 1 (.L 67227 1) (.L 67236 1)) (.N 67262 2 (.L 67254 1) .E)))) (.N 67497 1 (.N 67371 1 (.N 67289 1 (.N 67272 1 (.L 67264 1) (.L 67281 1)) (.N 67370 1 (.L 67290 1) .E)) (.N 67478 1 (.N 67380 1 (.L 67372 1) (.L 67389 1)) (.N 67488 1 (.L 67479 1) .E))) (.N 67623 1 (.N 67613 1 (.N 67532 1 (.L 67505 1) (.L 67533 1)) (.N 67615 1 (.L 67614 1) .E)) (.N 67731 1 (.N 67721 1 (.L 67632 1) (.L 67722 1)) (.N 67748 1 (.L 67740 1) .E)))))))

private def s8Tree_p11 : RankBst :=
  (.N 73796 1 (.N 70800 1 (.N 70206 1 (.N 70072 1 (.N 70043 2 (.N 69289 1 (.N 67991 2 (.L 67776 1) (.L 69287 1)) (.N 70017 1 (.L 70016 1) (.L 70018 1))) (.N 70062 1 (.N 70045 1 (.L 70044 2) (.L 70053 1)) (.N 70071 1 (.L 70070 3) .E))) (.N 70151 2 (.N 70125 1 (.N 70089 1 (.L 70080 1) (.L 70124 1)) (.N 70143 1 (.L 70134 1) .E)) (.N 70178 1 (.N 70161 1 (.L 70152 1) (.L 70170 1)) (.N 70205 1 (.L 70179 1) .E)))) (.N 70531 1 (.N 70404 1 (.N 70296 1 (.N 70287 1 (.L 70286 1) (.L 70288 1)) (.N 70394 1 (.L 70305 1) (.L 70395 1))) (.N 70449 1 (.N 70421 1 (.L 70413 1) (.L 70448 1)) (.N 70530 1 (.L 70529 1) .E))) (.N 70664 1 (.N 70638 1 (.N 70548 1 (.L 70539 1) (.L 70637 1)) (.N 70656 1 (.L 70647 1) .E)) (.N 70746 1 (.N 70692 1 (.L 70691 1) (.L 70745 1)) (.N 70799 1 (.L 70747 1) .E))))) (.N 71611 1 (.N 71503 1 (.N 70907 1 (.N 70853 1 (.N 70809 1 (.L 70801 1) (.L 70818 1)) (.N 70863 1 (.L 70854 1) (.L 70872 1))) (.N 71476 2 (.N 71474 2 (.L 70908 1) (.L 71475 2)) (.N 71502 2 (.L 71501 2) .E))) (.N 71547 1 (.N 71529 2 (.N 71520 1 (.L 71511 1) (.L 71528 2)) (.N 71538 1 (.L 71530 1) .E)) (.N 71601 1 (.N 71583 1 (.L 71582 3) (.L 71592 1)) (.N 71610 1 (.L 71609 2) .E)))) (.N 73688 1 (.N 71719 1 (.N 71637 1 (.N 71628 1 (.L 71619 1) (.L 71636 2)) (.N 71664 1 (.L 71663 2) (.L 71717 1))) (.N 73661 1 (.N 72961 1 (.L 72959 1) (.L 73094 2)) (.N 73663 1 (.L 73662 1) .E))) (.N 73717 1 (.N 73707 1 (.N 73690 1 (.L 73689 1) (.L 73698 1)) (.N 73716 1 (.L 73715 1) .E)) (.N 73770 1 (.N 73734 1 (.L 73725 1) (.L 73769 1)) (.N 73788 1 (.L 73779 1) .E)))))) (.N 76731 1 (.N 74283 1 (.N 73950 1 (.N 73842 1 (.N 73823 2 (.N 73806 1 (.L 73797 1) (.L 73815 1)) (.N 73825 1 (.L 73824 1) (.L 73833 1))) (.N 73932 1 (.N 73851 1 (.L 73850 1) (.L 73931 1)) (.N 73941 1 (.L 73933 1) .E))) (.N 74094 1 (.N 74058 1 (.N 74040 1 (.L 74039 1) (.L 74049 1)) (.N 74093 1 (.L 74066 1) .E)) (.N 74184 1 (.N 74175 1 (.L 74174 1) (.L 74176 1)) (.N 74282 1 (.L 74193 1) .E)))) (.N 76614 1 (.N 75850 1 (.N 74336 1 (.N 74301 1 (.L 74292 1) (.L 74309 1)) (.N 74552 2 (.L 74337 1) (.L 75848 1))) (.N 76604 2 (.N 76578 1 (.L 76577 1) (.L 76579 1)) (.N 76606 1 (.L 76605 2) .E))) (.N 76685 1 (.N 76633 1 (.N 76631 3 (.L 76623 1) (.L 76632 1)) (.N 76650 1 (.L 76641 1) .E)) (.N 76712 2 (.N 76695 1 (.L 76686 1) (.L 76704 1)) (.N 76722 1 (.L 76713 1) .E))))) (.N 77306 1 (.N 77009 1 (.N 76857 1 (.N 76767 1 (.N 76740 1 (.L 76739 1) (.L 76766 1)) (.N 76848 1 (.L 76847 1) (.L 76849 1))) (.N 76965 1 (.N 76955 1 (.L 76866 1) (.L 76956 1)) (.N 76982 1 (.L 76974 1) .E))) (.N 77198 1 (.N 77092 1 (.N 77090 1 (.L 77010 1) (.L 77091 1)) (.N 77109 1 (.L 77100 1) .E)) (.N 77225 1 (.N 77208 1 (.L 77199 1) (.L 77217 1)) (.N 77253 1 (.L 77252 1) .E)))) (.N 78035 2 (.N 77379 1 (.N 77361 1 (.N 77308 1 (.L 77307 1) (.L 77360 1)) (.N 77370 1 (.L 77362 1) .E)) (.N 77433 1 (.N 77415 1 (.L 77414 1) (.L 77424 1)) (.N 77469 1 (.L 77468 1) .E))) (.N 78081 1 (.N 78063 2 (.N 78037 2 (.L 78036 2) (.L 78062 2)) (.N 78072 1 (.L 78064 1) .E)) (.N 78099 1 (.N 78090 2 (.L 78089 2) (.L 78091 1)) (.N 78143 3 (.L 78108 1) .E)))))))

private def s8Tree_p12 : RankBst :=
  (.N 100014 4 (.N 99340 4 (.N 99233 2 (.N 99177 18 (.N 78197 2 (.N 78171 1 (.N 78162 1 (.L 78153 1) (.L 78170 2)) (.N 78180 1 (.L 78172 1) (.L 78189 1))) (.N 78278 1 (.N 78224 2 (.L 78198 1) (.L 78225 1)) (.N 99176 29 (.L 78280 1) .E))) (.N 99205 3 (.N 99197 1 (.N 99179 4 (.L 99178 3) (.L 99188 1)) (.N 99204 57 (.L 99203 13) .E)) (.N 99230 23 (.N 99215 1 (.L 99206 3) (.L 99224 1)) (.N 99232 2 (.L 99231 3) .E)))) (.N 99295 1 (.N 99251 1 (.N 99242 1 (.N 99240 1 (.L 99239 1) (.L 99241 1)) (.N 99249 1 (.L 99248 1) (.L 99250 1))) (.N 99287 1 (.N 99285 3 (.L 99284 53) (.L 99286 2)) (.N 99294 1 (.L 99293 1) .E))) (.N 99312 3 (.N 99304 1 (.N 99302 1 (.L 99296 1) (.L 99303 1)) (.N 99311 51 (.L 99305 1) .E)) (.N 99332 1 (.N 99314 1 (.L 99313 2) (.L 99323 1)) (.N 99339 3 (.L 99338 6) .E))))) (.N 99689 1 (.N 99386 1 (.N 99358 2 (.N 99349 2 (.N 99347 3 (.L 99341 2) (.L 99348 2)) (.N 99356 2 (.L 99350 2) (.L 99357 2))) (.N 99367 2 (.N 99365 7 (.L 99359 2) (.L 99366 3)) (.N 99377 1 (.L 99368 2) .E))) (.N 99609 1 (.N 99448 1 (.N 99421 2 (.L 99419 1) (.L 99446 1)) (.N 99608 1 (.L 99581 1) .E)) (.N 99629 1 (.N 99611 1 (.L 99610 1) (.L 99620 1)) (.N 99664 2 (.L 99662 1) .E)))) (.N 99926 1 (.N 99863 1 (.N 99852 1 (.N 99824 1 (.L 99691 1) (.L 99851 1)) (.N 99854 1 (.L 99853 1) .E)) (.N 99907 15 (.N 99905 10 (.L 99872 1) (.L 99906 11)) (.N 99917 2 (.L 99908 50) .E))) (.N 99959 6 (.N 99935 9 (.N 99933 45 (.L 99932 3) (.L 99934 8)) (.N 99953 2 (.L 99944 9) .E)) (.N 99971 43 (.N 99961 8 (.L 99960 9) (.L 99962 4)) (.N 100013 12 (.L 99980 5) .E)))))) (.N 100689 6 (.N 100338 22 (.N 100079 60 (.N 100043 7 (.N 100034 2 (.N 100016 19 (.L 100015 30) (.L 100025 2)) (.N 100041 2 (.L 100040 5) (.L 100042 6))) (.N 100068 17 (.N 100061 60 (.L 100052 48) (.L 100067 49)) (.N 100070 53 (.L 100069 6) .E))) (.N 100115 2 (.N 100096 45 (.N 100094 3 (.L 100088 3) (.L 100095 10)) (.N 100106 19 (.L 100097 41) .E)) (.N 100177 32 (.N 100150 27 (.L 100148 10) (.L 100175 42)) (.N 100337 13 (.L 100310 32) .E)))) (.N 100601 1 (.N 100420 2 (.N 100358 1 (.N 100340 3 (.L 100339 4) (.L 100349 1)) (.N 100393 1 (.L 100391 3) (.L 100418 4))) (.N 100582 3 (.N 100580 3 (.L 100553 1) (.L 100581 3)) (.N 100592 1 (.L 100583 3) .E))) (.N 100661 25 (.N 100637 21 (.N 100635 52 (.L 100634 51) (.L 100636 6)) (.N 100655 1 (.L 100646 1) .E)) (.N 100673 1 (.N 100663 4 (.L 100662 7) (.L 100664 3)) (.N 100688 6 (.L 100682 1) .E))))) (.N 100877 1 (.N 100781 1 (.N 100745 48 (.N 100709 1 (.N 100691 55 (.L 100690 8) (.L 100700 1)) (.N 100743 53 (.L 100742 17) (.L 100744 47))) (.N 100770 58 (.N 100763 2 (.L 100754 2) (.L 100769 7)) (.N 100772 1 (.L 100771 4) .E))) (.N 100817 1 (.N 100798 16 (.N 100796 49 (.L 100790 1) (.L 100797 8)) (.N 100808 1 (.L 100799 1) .E)) (.N 100826 3 (.N 100824 7 (.L 100823 8) (.L 100825 6)) (.N 100844 1 (.L 100835 1) .E)))) (.N 101149 1 (.N 101068 1 (.N 101039 1 (.N 100904 1 (.L 100879 2) (.L 100906 1)) (.N 101067 1 (.L 101066 1) .E)) (.N 101120 1 (.N 101078 1 (.L 101069 1) (.L 101087 1)) (.N 101147 1 (.L 101122 2) .E))) (.N 101330 1 (.N 101311 1 (.N 101309 1 (.L 101282 1) (.L 101310 1)) (.N 101321 1 (.L 101312 1) .E)) (.N 102095 2 (.N 102093 11 (.L 102092 15) (.L 102094 10)) (.N 102113 1 (.L 102104 1) .E)))))))

private def s8Tree_p13 : RankBst :=
  (.N 103226 8 (.N 102821 44 (.N 102275 1 (.N 102203 1 (.N 102148 2 (.N 102131 1 (.N 102121 2 (.L 102120 21) (.L 102122 2)) (.N 102146 62 (.L 102140 1) (.L 102147 14))) (.N 102200 17 (.N 102158 2 (.L 102149 2) (.L 102167 2)) (.N 102202 2 (.L 102201 53) .E))) (.N 102239 1 (.N 102228 5 (.N 102221 1 (.L 102212 1) (.L 102227 56)) (.N 102230 1 (.L 102229 2) .E)) (.N 102256 2 (.N 102254 5 (.L 102248 1) (.L 102255 51)) (.N 102266 1 (.L 102257 1) .E)))) (.N 102527 1 (.N 102337 2 (.N 102284 1 (.N 102282 56 (.L 102281 8) (.L 102283 2)) (.N 102302 1 (.L 102293 1) (.L 102335 1))) (.N 102524 1 (.N 102364 1 (.L 102362 1) (.L 102497 1)) (.N 102526 1 (.L 102525 1) .E))) (.N 102740 1 (.N 102580 2 (.N 102545 1 (.L 102536 1) (.L 102578 1)) (.N 102607 1 (.L 102605 1) .E)) (.N 102770 1 (.N 102768 1 (.L 102767 1) (.L 102769 1)) (.N 102788 1 (.L 102779 1) .E))))) (.N 102939 2 (.N 102851 14 (.N 102839 1 (.N 102830 3 (.N 102823 6 (.L 102822 23) (.L 102824 33)) (.N 102832 1 (.L 102831 2) (.L 102833 1))) (.N 102848 3 (.N 102841 1 (.L 102840 1) (.L 102842 1)) (.N 102850 5 (.L 102849 50) .E))) (.N 102887 2 (.N 102876 38 (.N 102869 1 (.L 102860 1) (.L 102875 9)) (.N 102878 14 (.L 102877 13) .E)) (.N 102931 18 (.N 102929 29 (.L 102896 2) (.L 102930 36)) (.N 102938 3 (.L 102932 48) .E)))) (.N 102985 57 (.N 102957 17 (.N 102948 2 (.N 102941 2 (.L 102940 1) (.L 102947 3)) (.N 102950 2 (.L 102949 1) (.L 102956 15))) (.N 102977 1 (.N 102959 53 (.L 102958 11) (.L 102968 1)) (.N 102984 51 (.L 102983 13) .E))) (.N 103013 7 (.N 103010 47 (.N 102995 1 (.L 102986 9) (.L 103004 1)) (.N 103012 16 (.L 103011 39) .E)) (.N 103066 1 (.N 103031 1 (.L 103022 1) (.L 103064 5)) (.N 103093 1 (.L 103091 8) .E)))))) (.N 103697 1 (.N 103571 1 (.N 103499 1 (.N 103309 1 (.N 103256 1 (.N 103254 1 (.L 103253 8) (.L 103255 45)) (.N 103274 1 (.L 103265 1) (.L 103307 1))) (.N 103496 13 (.N 103336 1 (.L 103334 1) (.L 103469 1)) (.N 103498 2 (.L 103497 1) .E))) (.N 103559 1 (.N 103551 6 (.N 103517 1 (.L 103508 1) (.L 103550 49)) (.N 103553 9 (.L 103552 44) .E)) (.N 103568 1 (.N 103561 1 (.L 103560 1) (.L 103562 1)) (.N 103570 1 (.L 103569 1) .E)))) (.N 103660 64 (.N 103605 4 (.N 103580 9 (.N 103578 50 (.L 103577 11) (.L 103579 5)) (.N 103598 1 (.L 103589 1) (.L 103604 9))) (.N 103625 1 (.N 103607 4 (.L 103606 13) (.L 103616 1)) (.N 103659 53 (.L 103658 17) .E))) (.N 103677 1 (.N 103669 1 (.N 103667 1 (.L 103661 1) (.L 103668 1)) (.N 103676 1 (.L 103670 1) .E)) (.N 103686 7 (.N 103679 1 (.L 103678 1) (.L 103685 15)) (.N 103688 1 (.L 103687 8) .E))))) (.N 104198 1 (.N 103795 3 (.N 103739 30 (.N 103714 16 (.N 103712 8 (.L 103706 1) (.L 103713 10)) (.N 103724 1 (.L 103715 24) (.L 103733 1))) (.N 103751 1 (.N 103741 7 (.L 103740 15) (.L 103742 58)) (.N 103793 1 (.L 103760 1) .E))) (.N 103985 1 (.N 103982 1 (.N 103822 1 (.L 103820 1) (.L 103955 1)) (.N 103984 1 (.L 103983 1) .E)) (.N 104038 2 (.N 104003 1 (.L 103994 1) (.L 104036 1)) (.N 104065 1 (.L 104063 1) .E)))) (.N 104307 50 (.N 104279 49 (.N 104228 1 (.N 104226 1 (.L 104225 1) (.L 104227 1)) (.N 104246 1 (.L 104237 1) .E)) (.N 104291 1 (.N 104281 61 (.L 104280 57) (.L 104282 3)) (.N 104306 52 (.L 104300 1) .E))) (.N 104335 4 (.N 104327 1 (.N 104309 9 (.L 104308 54) (.L 104318 1)) (.N 104334 8 (.L 104333 14) .E)) (.N 104344 1 (.N 104342 2 (.L 104336 4) (.L 104343 2)) (.N 104351 2 (.L 104345 3) .E)))))))

private def s8Tree_p14 : RankBst :=
  (.N 110843 1 (.N 105848 1 (.N 104549 59 (.N 104441 54 (.N 104408 1 (.N 104388 12 (.N 104354 3 (.L 104353 1) (.L 104387 63)) (.N 104390 3 (.L 104389 52) (.L 104399 1))) (.N 104417 5 (.N 104415 8 (.L 104414 20) (.L 104416 8)) (.N 104435 1 (.L 104426 1) .E))) (.N 104469 5 (.N 104453 3 (.N 104443 4 (.L 104442 4) (.L 104444 5)) (.N 104468 18 (.L 104462 3) .E)) (.N 104489 1 (.N 104471 17 (.L 104470 45) (.L 104480 1)) (.N 104524 1 (.L 104522 10) .E)))) (.N 104955 1 (.N 104732 1 (.N 104712 1 (.N 104684 1 (.L 104551 1) (.L 104711 1)) (.N 104714 1 (.L 104713 4) (.L 104723 1))) (.N 104794 1 (.N 104767 1 (.L 104765 1) (.L 104792 2)) (.N 104954 1 (.L 104927 1) .E))) (.N 105766 1 (.N 104975 1 (.N 104957 1 (.L 104956 3) (.L 104966 1)) (.N 105764 8 (.L 105737 46) .E)) (.N 105794 1 (.N 105792 33 (.L 105791 11) (.L 105793 1)) (.N 105812 1 (.L 105803 1) .E))))) (.N 107222 10 (.N 106523 1 (.N 105920 1 (.N 105900 1 (.N 105866 1 (.L 105857 1) (.L 105899 15)) (.N 105902 1 (.L 105901 23) (.L 105911 1))) (.N 106520 11 (.N 106493 6 (.L 106466 46) (.L 106495 1)) (.N 106522 1 (.L 106521 2) .E))) (.N 106629 1 (.N 106586 1 (.N 106541 1 (.L 106532 1) (.L 106577 1)) (.N 106628 3 (.L 106595 1) .E)) (.N 106649 1 (.N 106631 1 (.L 106630 2) (.L 106640 1)) (.N 107197 3 (.L 107195 34) .E)))) (.N 110114 2 (.N 109382 5 (.N 108655 1 (.N 107357 4 (.L 107224 1) (.L 108653 5)) (.N 108815 1 (.L 108788 1) .E)) (.N 110111 49 (.N 109517 1 (.L 109384 3) (.L 109544 1)) (.N 110113 15 (.L 110112 1) .E))) (.N 110231 1 (.N 110220 1 (.N 110132 1 (.L 110123 1) (.L 110219 1)) (.N 110222 1 (.L 110221 1) .E)) (.N 110840 32 (.N 110246 1 (.L 110240 1) (.L 110273 1)) (.N 110842 1 (.L 110841 2) .E)))))) (.N 111353 1 (.N 110977 1 (.N 110905 1 (.N 110888 1 (.N 110868 5 (.N 110861 1 (.L 110852 1) (.L 110867 35)) (.N 110870 1 (.L 110869 1) (.L 110879 1))) (.N 110897 1 (.N 110895 1 (.L 110894 9) (.L 110896 1)) (.N 110904 1 (.L 110903 1) .E))) (.N 110949 1 (.N 110914 1 (.N 110912 1 (.L 110906 1) (.L 110913 1)) (.N 110948 1 (.L 110915 1) .E)) (.N 110969 1 (.N 110951 1 (.L 110950 1) (.L 110960 1)) (.N 110976 1 (.L 110975 1) .E)))) (.N 111050 1 (.N 111014 1 (.N 111002 1 (.N 110987 1 (.L 110978 1) (.L 110996 1)) (.N 111004 1 (.L 111003 34) (.L 111005 24))) (.N 111031 16 (.N 111029 2 (.L 111023 1) (.L 111030 1)) (.N 111041 1 (.L 111032 1) .E))) (.N 111273 1 (.N 111112 1 (.N 111085 1 (.L 111083 1) (.L 111110 1)) (.N 111272 1 (.L 111245 1) .E)) (.N 111293 1 (.N 111275 1 (.L 111274 1) (.L 111284 1)) (.N 111328 1 (.L 111326 1) .E))))) (.N 113056 1 (.N 112355 1 (.N 111536 1 (.N 111516 1 (.N 111488 1 (.L 111355 1) (.L 111515 1)) (.N 111518 1 (.L 111517 1) (.L 111527 1))) (.N 112352 1 (.N 112325 1 (.L 112298 1) (.L 112327 1)) (.N 112354 1 (.L 112353 1) .E))) (.N 112461 1 (.N 112418 1 (.N 112373 1 (.L 112364 1) (.L 112409 1)) (.N 112460 1 (.L 112427 1) .E)) (.N 112481 1 (.N 112463 1 (.L 112462 1) (.L 112472 1)) (.N 113054 2 (.L 113027 17) .E)))) (.N 113201 1 (.N 113138 1 (.N 113084 1 (.N 113082 2 (.L 113081 2) (.L 113083 1)) (.N 113102 1 (.L 113093 1) .E)) (.N 113190 1 (.N 113156 1 (.L 113147 1) (.L 113189 2)) (.N 113192 1 (.L 113191 2) .E))) (.N 115214 2 (.N 113783 1 (.N 113756 1 (.L 113210 1) (.L 113758 1)) (.N 113918 1 (.L 113785 1) .E)) (.N 115943 2 (.N 115349 1 (.L 115216 1) (.L 115376 1)) (.N 116078 1 (.L 115945 2) .E)))))))

private def s8Tree_p15 : RankBst :=
  (.N 138668 1 (.N 117591 1 (.N 117457 1 (.N 117401 2 (.N 116781 1 (.N 116675 1 (.N 116673 1 (.L 116672 2) (.L 116674 1)) (.N 116693 1 (.L 116684 1) (.L 116780 1))) (.N 116801 1 (.N 116783 1 (.L 116782 1) (.L 116792 1)) (.N 116834 1 (.L 116807 1) .E))) (.N 117429 2 (.N 117413 1 (.N 117403 1 (.L 117402 2) (.L 117404 1)) (.N 117428 2 (.L 117422 1) .E)) (.N 117449 1 (.N 117431 1 (.L 117430 1) (.L 117440 1)) (.N 117456 1 (.L 117455 2) .E)))) (.N 117530 1 (.N 117475 1 (.N 117466 1 (.N 117464 1 (.L 117458 1) (.L 117465 1)) (.N 117473 1 (.L 117467 1) (.L 117474 1))) (.N 117511 1 (.N 117509 1 (.L 117476 1) (.L 117510 1)) (.N 117521 1 (.L 117512 1) .E))) (.N 117563 1 (.N 117539 1 (.N 117537 1 (.L 117536 1) (.L 117538 1)) (.N 117557 1 (.L 117548 1) .E)) (.N 117575 1 (.N 117565 1 (.L 117564 2) (.L 117566 2)) (.N 117590 2 (.L 117584 1) .E))))) (.N 138544 15 (.N 117854 1 (.N 117673 1 (.N 117611 1 (.N 117593 1 (.L 117592 2) (.L 117602 1)) (.N 117646 1 (.L 117644 1) (.L 117671 1))) (.N 117835 1 (.N 117833 1 (.L 117806 1) (.L 117834 1)) (.N 117845 1 (.L 117836 1) .E))) (.N 118077 1 (.N 117916 1 (.N 117889 1 (.L 117887 1) (.L 117914 1)) (.N 118076 1 (.L 118049 1) .E)) (.N 118097 1 (.N 118079 1 (.L 118078 1) (.L 118088 1)) (.N 138543 52 (.L 138542 46) .E)))) (.N 138607 1 (.N 138571 20 (.N 138553 1 (.N 138551 2 (.L 138545 50) (.L 138552 1)) (.N 138569 13 (.L 138561 1) (.L 138570 6))) (.N 138599 7 (.N 138597 33 (.L 138596 16) (.L 138598 54)) (.N 138606 1 (.L 138605 1) .E))) (.N 138651 19 (.N 138616 1 (.N 138614 1 (.L 138608 1) (.L 138615 1)) (.N 138650 7 (.L 138617 1) .E)) (.N 138660 1 (.N 138653 1 (.L 138652 47) (.L 138659 1)) (.N 138662 1 (.L 138661 1) .E)))))) (.N 139659 1 (.N 139308 1 (.N 138716 2 (.N 138704 15 (.N 138677 51 (.N 138670 1 (.L 138669 1) (.L 138671 1)) (.N 138687 1 (.L 138678 9) (.L 138696 1))) (.N 138713 3 (.N 138706 57 (.L 138705 46) (.L 138707 36)) (.N 138715 2 (.L 138714 2) .E))) (.N 138947 1 (.N 138725 2 (.N 138723 2 (.L 138722 2) (.L 138724 2)) (.N 138732 4 (.L 138731 13) .E)) (.N 139298 13 (.N 139272 11 (.L 139271 10) (.L 139273 15)) (.N 139300 49 (.L 139299 6) .E)))) (.N 139433 49 (.N 139380 4 (.N 139327 8 (.N 139325 6 (.L 139317 1) (.L 139326 9)) (.N 139344 1 (.L 139335 1) (.L 139379 12))) (.N 139407 17 (.N 139398 3 (.L 139389 3) (.L 139406 51)) (.N 139425 2 (.L 139416 2) .E))) (.N 139541 18 (.N 139452 1 (.N 139435 6 (.L 139434 17) (.L 139443 1)) (.N 139461 7 (.L 139460 25) .E)) (.N 139560 1 (.N 139543 1 (.L 139542 2) (.L 139551 1)) (.N 139650 1 (.L 139649 1) .E))))) (.N 140073 1 (.N 139946 1 (.N 139794 1 (.N 139704 1 (.N 139676 1 (.L 139668 1) (.L 139703 1)) (.N 139785 2 (.L 139784 2) (.L 139786 1))) (.N 139902 1 (.N 139892 1 (.L 139803 1) (.L 139893 1)) (.N 139919 1 (.L 139911 1) .E))) (.N 140029 49 (.N 140002 5 (.N 140000 10 (.L 139947 1) (.L 140001 11)) (.N 140028 7 (.L 140027 18) .E)) (.N 140055 6 (.N 140046 1 (.L 140037 1) (.L 140054 16)) (.N 140064 1 (.L 140056 2) .E)))) (.N 140189 59 (.N 140145 1 (.N 140127 2 (.N 140109 65 (.L 140108 7) (.L 140118 2)) (.N 140136 17 (.L 140135 7) .E)) (.N 140164 2 (.N 140162 20 (.L 140154 1) (.L 140163 8)) (.N 140181 1 (.L 140172 1) .E))) (.N 140378 1 (.N 140272 1 (.N 140270 1 (.L 140190 4) (.L 140271 3)) (.N 140289 1 (.L 140280 1) .E)) (.N 140405 1 (.N 140388 1 (.L 140379 1) (.L 140397 1)) (.N 140433 1 (.L 140432 1) .E)))))))

private def s8Tree_p16 : RankBst :=
  (.N 142476 1 (.N 142106 1 (.N 141593 39 (.N 141485 30 (.N 140640 1 (.N 140532 1 (.N 140515 1 (.L 140514 3) (.L 140523 1)) (.N 140622 1 (.L 140621 1) (.L 140631 1))) (.N 141458 5 (.N 140675 1 (.L 140648 1) (.L 140676 1)) (.N 141460 44 (.L 141459 11) .E))) (.N 141514 54 (.N 141504 2 (.N 141487 49 (.L 141486 7) (.L 141495 2)) (.N 141513 9 (.L 141512 50) .E)) (.N 141567 7 (.N 141531 1 (.L 141522 1) (.L 141566 46)) (.N 141585 1 (.L 141576 1) .E)))) (.N 141846 1 (.N 141728 1 (.N 141620 5 (.N 141603 1 (.L 141594 58) (.L 141612 1)) (.N 141647 18 (.L 141621 51) (.L 141648 15))) (.N 141747 1 (.N 141730 1 (.L 141729 2) (.L 141738 1)) (.N 141837 1 (.L 141836 1) .E))) (.N 141973 1 (.N 141891 1 (.N 141863 1 (.L 141855 1) (.L 141890 1)) (.N 141972 2 (.L 141971 1) .E)) (.N 142080 1 (.N 141990 1 (.L 141981 1) (.L 142079 1)) (.N 142098 1 (.L 142089 1) .E))))) (.N 142296 53 (.N 142233 2 (.N 142197 1 (.N 142188 23 (.N 142134 1 (.L 142133 1) (.L 142187 15)) (.N 142190 3 (.L 142189 6) (.L 142196 2))) (.N 142215 62 (.N 142206 1 (.L 142198 1) (.L 142214 3)) (.N 142224 2 (.L 142216 5) .E))) (.N 142252 1 (.N 142244 5 (.N 142242 14 (.L 142241 33) (.L 142243 7)) (.N 142251 2 (.L 142250 2) .E)) (.N 142261 1 (.N 142259 2 (.L 142253 2) (.L 142260 2)) (.N 142295 29 (.L 142262 2) .E)))) (.N 142341 1 (.N 142313 1 (.N 142305 1 (.N 142298 3 (.L 142297 18) (.L 142304 1)) (.N 142307 1 (.L 142306 1) .E)) (.N 142322 15 (.N 142315 1 (.L 142314 1) (.L 142316 1)) (.N 142332 1 (.L 142323 17) .E))) (.N 142368 1 (.N 142352 3 (.N 142350 51 (.L 142349 13) (.L 142351 57)) (.N 142359 1 (.L 142358 1) .E)) (.N 142458 2 (.N 142377 56 (.L 142376 18) (.L 142457 2)) (.N 142467 1 (.L 142459 1) .E)))))) (.N 143701 3 (.N 142971 3 (.N 142818 1 (.N 142700 2 (.N 142584 1 (.N 142566 1 (.L 142565 1) (.L 142575 1)) (.N 142619 1 (.L 142592 1) (.L 142620 1))) (.N 142719 1 (.N 142702 1 (.L 142701 2) (.L 142710 1)) (.N 142809 1 (.L 142808 1) .E))) (.N 142918 3 (.N 142863 1 (.N 142835 1 (.L 142827 1) (.L 142862 1)) (.N 142917 57 (.L 142916 49) .E)) (.N 142953 1 (.N 142944 4 (.L 142943 52) (.L 142945 2)) (.N 142970 6 (.L 142962 1) .E)))) (.N 143105 4 (.N 143051 6 (.N 143024 22 (.N 142980 1 (.L 142972 2) (.L 142989 1)) (.N 143034 1 (.L 143025 3) (.L 143043 1))) (.N 143070 1 (.N 143053 2 (.L 143052 3) (.L 143061 1)) (.N 143079 3 (.L 143078 54) .E))) (.N 143672 11 (.N 143645 8 (.N 143159 1 (.L 143106 3) (.L 143161 2)) (.N 143647 49 (.L 143646 6) .E)) (.N 143691 3 (.N 143674 13 (.L 143673 9) (.L 143682 19)) (.N 143700 4 (.L 143699 4) .E))))) (.N 145212 1 (.N 143835 15 (.N 143781 29 (.N 143754 12 (.N 143718 4 (.L 143709 14) (.L 143753 10)) (.N 143772 2 (.L 143763 9) (.L 143780 44))) (.N 143807 3 (.N 143790 3 (.L 143782 23) (.L 143799 3)) (.N 143834 3 (.L 143808 5) .E))) (.N 145132 1 (.N 145104 2 (.N 143890 20 (.L 143888 39) (.L 145103 8)) (.N 145130 54 (.L 145105 1) .E)) (.N 145167 1 (.N 145158 2 (.L 145157 8) (.L 145159 1)) (.N 145211 5 (.L 145176 1) .E)))) (.N 149477 61 (.N 145284 1 (.N 145266 1 (.N 145230 1 (.L 145221 1) (.L 145265 6)) (.N 145275 1 (.L 145267 1) .E)) (.N 148021 1 (.N 146723 2 (.L 145994 49) (.L 148019 5)) (.N 148750 15 (.L 148748 44) .E))) (.N 155309 1 (.N 150208 3 (.N 149612 3 (.L 149479 3) (.L 150206 32)) (.N 152555 2 (.L 150341 5) .E)) (.N 156767 2 (.N 156038 1 (.L 155311 1) (.L 156040 1)) (.N 156902 2 (.L 156769 2) .E)))))))

private def s8Tree : RankBst :=
  (.N 36725 1 (.N 21977 3 (.N 3821 7 (.N 1418 1 s8Tree_p1 s8Tree_p2) (.N 5775 1 s8Tree_p3 s8Tree_p4)) (.N 24991 47 (.N 23658 55 s8Tree_p5 s8Tree_p6) (.N 27761 2 s8Tree_p7 s8Tree_p8))) (.N 102119 18 (.N 67775 1 (.N 62915 59 s8Tree_p9 s8Tree_p10) (.N 78144 1 s8Tree_p11 s8Tree_p12)) (.N 116105 1 (.N 104352 2 s8Tree_p13 s8Tree_p14) (.N 140513 1 s8Tree_p15 s8Tree_p16))))

private def s8UpReg0 : SBUpBst :=
  (.N 2381 ⟨3, [(1, 7), (1, 5)], 2, 3, 3, 2, 0, 1, [(1, 5), (1, 8)]⟩ (.N 219 ⟨8, [(1, 3)], 1, 2, 2, 1, 0, 8, [(1, 2)]⟩ (.N 96 ⟨3, [(2, 6)], 2, 2, 3, 3, 0, 1, [(2, 2), (1, 5)]⟩ (.N 57 ⟨2, [(1, 3)], 1, 2, 3, 2, 0, 6, [(1, 8), (1, 3)]⟩ (.N 30 ⟨1, [(1, 3)], 1, 2, 3, 2, 0, 3, [(1, 8), (1, 3)]⟩ (.N 6 ⟨6, [], 0, 1, 2, 1, 0, 2, [(1, 5)]⟩ (.N 3 ⟨3, [], 0, 1, 1, 0, 0, 1, []⟩ (.N 2 ⟨2, [], 0, 1, 2, 1, 0, 6, [(1, 3)]⟩ (.L 1 ⟨1, [], 0, 1, 2, 1, 0, 3, [(1, 3)]⟩) .E) (.L 5 ⟨5, [], 0, 1, 1, 0, 0, 7, []⟩)) (.N 28 ⟨1, [(1, 1)], 1, 2, 3, 2, 0, 3, [(1, 2), (1, 3)]⟩ (.N 8 ⟨8, [], 0, 1, 2, 1, 0, 8, [(1, 5)]⟩ (.L 7 ⟨7, [], 0, 1, 2, 1, 0, 5, [(1, 5)]⟩) .E) (.L 29 ⟨1, [(1, 2)], 1, 2, 3, 2, 0, 3, [(1, 5), (1, 3)]⟩))) (.N 39 ⟨1, [(2, 3)], 2, 2, 3, 2, 0, 3, [(1, 3), (1, 1)]⟩ (.N 34 ⟨1, [(1, 7)], 1, 2, 2, 2, 0, 3, [(2, 5)]⟩ (.N 33 ⟨1, [(1, 6)], 1, 2, 3, 2, 0, 3, [(1, 1), (1, 5)]⟩ (.L 32 ⟨1, [(1, 5)], 1, 2, 2, 1, 0, 3, [(1, 6)]⟩) .E) (.L 35 ⟨1, [(1, 8)], 1, 2, 3, 2, 0, 3, [(1, 7), (1, 5)]⟩)) (.N 55 ⟨2, [(1, 1)], 1, 2, 3, 2, 0, 6, [(1, 2), (1, 3)]⟩ (.L 41 ⟨1, [(2, 5)], 2, 2, 3, 2, 0, 3, [(1, 3), (1, 7)]⟩) (.L 56 ⟨2, [(1, 2)], 1, 2, 3, 2, 0, 6, [(1, 5), (1, 3)]⟩)))) (.N 84 ⟨3, [(1, 3)], 1, 2, 2, 1, 0, 1, [(1, 1)]⟩ (.N 66 ⟨2, [(2, 3)], 2, 2, 3, 2, 0, 6, [(1, 3), (1, 1)]⟩ (.N 61 ⟨2, [(1, 7)], 1, 2, 2, 2, 0, 6, [(2, 5)]⟩ (.N 60 ⟨2, [(1, 6)], 1, 2, 3, 2, 0, 6, [(1, 1), (1, 5)]⟩ (.L 59 ⟨2, [(1, 5)], 1, 2, 2, 1, 0, 6, [(1, 6)]⟩) .E) (.L 62 ⟨2, [(1, 8)], 1, 2, 3, 2, 0, 6, [(1, 7), (1, 5)]⟩)) (.N 82 ⟨3, [(1, 1)], 1, 2, 3, 2, 0, 1, [(1, 3), (1, 3)]⟩ (.L 68 ⟨2, [(2, 5)], 2, 2, 3, 2, 0, 6, [(1, 3), (1, 7)]⟩) (.L 83 ⟨3, [(1, 2)], 1, 2, 3, 2, 0, 1, [(1, 6), (1, 3)]⟩))) (.N 91 ⟨3, [(2, 1)], 2, 2, 3, 3, 0, 1, [(2, 3), (1, 3)]⟩ (.N 88 ⟨3, [(1, 7)], 1, 2, 3, 2, 0, 1, [(1, 5), (1, 5)]⟩ (.N 87 ⟨3, [(1, 6)], 1, 2, 3, 2, 0, 1, [(1, 2), (1, 5)]⟩ (.L 86 ⟨3, [(1, 5)], 1, 2, 2, 1, 0, 1, [(1, 7)]⟩) .E) (.L 89 ⟨3, [(1, 8)], 1, 2, 3, 2, 0, 1, [(1, 8), (1, 5)]⟩)) (.N 93 ⟨3, [(2, 3)], 2, 2, 2, 2, 0, 1, [(2, 1)]⟩ (.L 92 ⟨3, [(2, 2)], 2, 2, 3, 3, 0, 1, [(2, 6), (1, 3)]⟩) (.L 95 ⟨3, [(2, 5)], 2, 2, 2, 2, 0, 1, [(2, 7)]⟩))))) (.N 165 ⟨6, [(1, 3)], 1, 2, 2, 1, 0, 2, [(1, 2)]⟩ (.N 145 ⟨5, [(2, 1)], 2, 2, 3, 3, 0, 7, [(2, 3), (1, 3)]⟩ (.N 138 ⟨5, [(1, 3)], 1, 2, 2, 1, 0, 7, [(1, 1)]⟩ (.N 136 ⟨5, [(1, 1)], 1, 2, 3, 2, 0, 7, [(1, 3), (1, 3)]⟩ (.N 98 ⟨3, [(2, 8)], 2, 2, 3, 3, 0, 1, [(2, 8), (1, 5)]⟩ (.L 97 ⟨3, [(2, 7)], 2, 2, 3, 3, 0, 1, [(2, 5), (1, 5)]⟩) .E) (.L 137 ⟨5, [(1, 2)], 1, 2, 3, 2, 0, 7, [(1, 6), (1, 3)]⟩)) (.N 142 ⟨5, [(1, 7)], 1, 2, 3, 2, 0, 7, [(1, 5), (1, 5)]⟩ (.N 141 ⟨5, [(1, 6)], 1, 2, 3, 2, 0, 7, [(1, 2), (1, 5)]⟩ (.L 140 ⟨5, [(1, 5)], 1, 2, 2, 1, 0, 7, [(1, 7)]⟩) .E) (.L 143 ⟨5, [(1, 8)], 1, 2, 3, 2, 0, 7, [(1, 8), (1, 5)]⟩))) (.N 151 ⟨5, [(2, 7)], 2, 2, 3, 3, 0, 7, [(2, 5), (1, 5)]⟩ (.N 149 ⟨5, [(2, 5)], 2, 2, 2, 2, 0, 7, [(2, 7)]⟩ (.N 147 ⟨5, [(2, 3)], 2, 2, 2, 2, 0, 7, [(2, 1)]⟩ (.L 146 ⟨5, [(2, 2)], 2, 2, 3, 3, 0, 7, [(2, 6), (1, 3)]⟩) .E) (.L 150 ⟨5, [(2, 6)], 2, 2, 3, 3, 0, 7, [(2, 2), (1, 5)]⟩)) (.N 163 ⟨6, [(1, 1)], 1, 2, 2, 2, 0, 2, [(2, 3)]⟩ (.L 152 ⟨5, [(2, 8)], 2, 2, 3, 3, 0, 7, [(2, 8), (1, 5)]⟩) (.L 164 ⟨6, [(1, 2)], 1, 2, 3, 2, 0, 2, [(1, 7), (1, 3)]⟩)))) (.N 192 ⟨7, [(1, 3)], 1, 2, 2, 1, 0, 5, [(1, 2)]⟩ (.N 174 ⟨6, [(2, 3)], 2, 2, 3, 2, 0, 2, [(1, 5), (1, 1)]⟩ (.N 169 ⟨6, [(1, 7)], 1, 2, 3, 2, 0, 2, [(1, 6), (1, 5)]⟩ (.N 168 ⟨6, [(1, 6)], 1, 2, 3, 2, 0, 2, [(1, 3), (1, 5)]⟩ (.L 167 ⟨6, [(1, 5)], 1, 2, 2, 1, 0, 2, [(1, 8)]⟩) .E) (.L 170 ⟨6, [(1, 8)], 1, 2, 3, 2, 0, 2, [(1, 1), (1, 6)]⟩)) (.N 190 ⟨7, [(1, 1)], 1, 2, 2, 2, 0, 5, [(2, 3)]⟩ (.L 176 ⟨6, [(2, 5)], 2, 2, 3, 2, 0, 2, [(1, 5), (1, 7)]⟩) (.L 191 ⟨7, [(1, 2)], 1, 2, 3, 2, 0, 5, [(1, 7), (1, 3)]⟩))) (.N 201 ⟨7, [(2, 3)], 2, 2, 3, 2, 0, 5, [(1, 5), (1, 1)]⟩ (.N 196 ⟨7, [(1, 7)], 1, 2, 3, 2, 0, 5, [(1, 6), (1, 5)]⟩ (.N 195 ⟨7, [(1, 6)], 1, 2, 3, 2, 0, 5, [(1, 3), (1, 5)]⟩ (.L 194 ⟨7, [(1, 5)], 1, 2, 2, 1, 0, 5, [(1, 8)]⟩) .E) (.L 197 ⟨7, [(1, 8)], 1, 2, 3, 2, 0, 5, [(1, 1), (1, 6)]⟩)) (.N 217 ⟨8, [(1, 1)], 1, 2, 2, 2, 0, 8, [(2, 3)]⟩ (.L 203 ⟨7, [(2, 5)], 2, 2, 3, 2, 0, 5, [(1, 5), (1, 7)]⟩) (.L 218 ⟨8, [(1, 2)], 1, 2, 3, 2, 0, 8, [(1, 7), (1, 3)]⟩)))))) (.N 1546 ⟨2, [(1, 3), (1, 7)], 2, 3, 3, 3, 0, 6, [(1, 8), (2, 5)]⟩ (.N 896 ⟨1, [(1, 6), (1, 5)], 2, 3, 3, 2, 0, 3, [(1, 1), (1, 8)]⟩ (.N 790 ⟨1, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 3, [(1, 5), (2, 5)]⟩ (.N 228 ⟨8, [(2, 3)], 2, 2, 3, 2, 0, 8, [(1, 5), (1, 1)]⟩ (.N 223 ⟨8, [(1, 7)], 1, 2, 3, 2, 0, 8, [(1, 6), (1, 5)]⟩ (.N 222 ⟨8, [(1, 6)], 1, 2, 3, 2, 0, 8, [(1, 3), (1, 5)]⟩ (.L 221 ⟨8, [(1, 5)], 1, 2, 2, 1, 0, 8, [(1, 8)]⟩) .E) (.L 224 ⟨8, [(1, 8)], 1, 2, 3, 2, 0, 8, [(1, 1), (1, 6)]⟩)) (.N 763 ⟨1, [(1, 1), (1, 7)], 2, 3, 3, 3, 0, 3, [(1, 2), (2, 5)]⟩ (.N 761 ⟨1, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 3, [(1, 2), (1, 6)]⟩ (.L 230 ⟨8, [(2, 5)], 2, 2, 3, 2, 0, 8, [(1, 5), (1, 7)]⟩) .E) (.L 788 ⟨1, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 3, [(1, 5), (1, 6)]⟩))) (.N 876 ⟨1, [(1, 5), (2, 3)], 3, 3, 3, 3, 0, 3, [(1, 6), (2, 1)]⟩ (.N 867 ⟨1, [(1, 5), (1, 3)], 2, 3, 3, 2, 0, 3, [(1, 6), (1, 1)]⟩ (.N 817 ⟨1, [(1, 3), (1, 7)], 2, 3, 3, 3, 0, 3, [(1, 8), (2, 5)]⟩ (.L 815 ⟨1, [(1, 3), (1, 5)], 2, 3, 3, 2, 0, 3, [(1, 8), (1, 6)]⟩) .E) (.L 869 ⟨1, [(1, 5), (1, 5)], 2, 3, 3, 2, 0, 3, [(1, 6), (1, 7)]⟩)) (.N 892 ⟨1, [(1, 6), (1, 1)], 2, 3, 3, 3, 0, 3, [(1, 1), (2, 3)]⟩ (.L 878 ⟨1, [(1, 5), (2, 5)], 3, 3, 3, 3, 0, 3, [(1, 6), (2, 7)]⟩) (.L 894 ⟨1, [(1, 6), (1, 3)], 2, 3, 3, 2, 0, 3, [(1, 1), (1, 2)]⟩)))) (.N 932 ⟨1, [(1, 7), (2, 5)], 3, 3, 3, 3, 0, 3, [(2, 5), (1, 7)]⟩ (.N 924 ⟨1, [(1, 7), (1, 6)], 2, 3, 3, 3, 0, 3, [(2, 3), (1, 5)]⟩ (.N 921 ⟨1, [(1, 7), (1, 3)], 2, 3, 2, 2, 0, 3, [(2, 2)]⟩ (.N 920 ⟨1, [(1, 7), (1, 2)], 2, 3, 3, 3, 0, 3, [(2, 7), (1, 3)]⟩ (.L 919 ⟨1, [(1, 7), (1, 1)], 2, 3, 2, 3, 0, 3, [(3, 3)]⟩) .E) (.L 923 ⟨1, [(1, 7), (1, 5)], 2, 3, 2, 2, 0, 3, [(2, 8)]⟩)) (.N 926 ⟨1, [(1, 7), (1, 8)], 2, 3, 3, 3, 0, 3, [(2, 1), (1, 6)]⟩ (.L 925 ⟨1, [(1, 7), (1, 7)], 2, 3, 3, 3, 0, 3, [(2, 6), (1, 5)]⟩) (.L 930 ⟨1, [(1, 7), (2, 3)], 3, 3, 3, 3, 0, 3, [(2, 5), (1, 1)]⟩))) (.N 1492 ⟨2, [(1, 1), (1, 7)], 2, 3, 3, 3, 0, 6, [(1, 2), (2, 5)]⟩ (.N 950 ⟨1, [(1, 8), (1, 5)], 2, 3, 3, 2, 0, 3, [(1, 7), (1, 8)]⟩ (.N 948 ⟨1, [(1, 8), (1, 3)], 2, 3, 3, 2, 0, 3, [(1, 7), (1, 2)]⟩ (.L 946 ⟨1, [(1, 8), (1, 1)], 2, 3, 3, 3, 0, 3, [(1, 7), (2, 3)]⟩) .E) (.L 1490 ⟨2, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 6, [(1, 2), (1, 6)]⟩)) (.N 1519 ⟨2, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 6, [(1, 5), (2, 5)]⟩ (.L 1517 ⟨2, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 6, [(1, 5), (1, 6)]⟩) (.L 1544 ⟨2, [(1, 3), (1, 5)], 2, 3, 3, 2, 0, 6, [(1, 8), (1, 6)]⟩))))) (.N 1679 ⟨2, [(1, 8), (1, 5)], 2, 3, 3, 2, 0, 6, [(1, 7), (1, 8)]⟩ (.N 1650 ⟨2, [(1, 7), (1, 3)], 2, 3, 2, 2, 0, 6, [(2, 2)]⟩ (.N 1621 ⟨2, [(1, 6), (1, 1)], 2, 3, 3, 3, 0, 6, [(1, 1), (2, 3)]⟩ (.N 1605 ⟨2, [(1, 5), (2, 3)], 3, 3, 3, 3, 0, 6, [(1, 6), (2, 1)]⟩ (.N 1598 ⟨2, [(1, 5), (1, 5)], 2, 3, 3, 2, 0, 6, [(1, 6), (1, 7)]⟩ (.L 1596 ⟨2, [(1, 5), (1, 3)], 2, 3, 3, 2, 0, 6, [(1, 6), (1, 1)]⟩) .E) (.L 1607 ⟨2, [(1, 5), (2, 5)], 3, 3, 3, 3, 0, 6, [(1, 6), (2, 7)]⟩)) (.N 1648 ⟨2, [(1, 7), (1, 1)], 2, 3, 2, 3, 0, 6, [(3, 3)]⟩ (.N 1625 ⟨2, [(1, 6), (1, 5)], 2, 3, 3, 2, 0, 6, [(1, 1), (1, 8)]⟩ (.L 1623 ⟨2, [(1, 6), (1, 3)], 2, 3, 3, 2, 0, 6, [(1, 1), (1, 2)]⟩) .E) (.L 1649 ⟨2, [(1, 7), (1, 2)], 2, 3, 3, 3, 0, 6, [(2, 7), (1, 3)]⟩))) (.N 1659 ⟨2, [(1, 7), (2, 3)], 3, 3, 3, 3, 0, 6, [(2, 5), (1, 1)]⟩ (.N 1654 ⟨2, [(1, 7), (1, 7)], 2, 3, 3, 3, 0, 6, [(2, 6), (1, 5)]⟩ (.N 1653 ⟨2, [(1, 7), (1, 6)], 2, 3, 3, 3, 0, 6, [(2, 3), (1, 5)]⟩ (.L 1652 ⟨2, [(1, 7), (1, 5)], 2, 3, 2, 2, 0, 6, [(2, 8)]⟩) .E) (.L 1655 ⟨2, [(1, 7), (1, 8)], 2, 3, 3, 3, 0, 6, [(2, 1), (1, 6)]⟩)) (.N 1675 ⟨2, [(1, 8), (1, 1)], 2, 3, 3, 3, 0, 6, [(1, 7), (2, 3)]⟩ (.L 1661 ⟨2, [(1, 7), (2, 5)], 3, 3, 3, 3, 0, 6, [(2, 5), (1, 7)]⟩) (.L 1677 ⟨2, [(1, 8), (1, 3)], 2, 3, 3, 2, 0, 6, [(1, 7), (1, 2)]⟩)))) (.N 2325 ⟨3, [(1, 5), (1, 3)], 2, 3, 3, 2, 0, 1, [(1, 7), (1, 1)]⟩ (.N 2271 ⟨3, [(1, 3), (1, 3)], 2, 3, 3, 2, 0, 1, [(1, 1), (1, 1)]⟩ (.N 2246 ⟨3, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 1, [(1, 6), (1, 6)]⟩ (.N 2221 ⟨3, [(1, 1), (1, 7)], 2, 3, 3, 3, 0, 1, [(1, 3), (2, 5)]⟩ (.L 2219 ⟨3, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 1, [(1, 3), (1, 6)]⟩) .E) (.L 2248 ⟨3, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 1, [(1, 6), (2, 5)]⟩)) (.N 2280 ⟨3, [(1, 3), (2, 3)], 3, 3, 3, 3, 0, 1, [(1, 1), (2, 1)]⟩ (.L 2273 ⟨3, [(1, 3), (1, 5)], 2, 3, 3, 2, 0, 1, [(1, 1), (1, 7)]⟩) (.L 2282 ⟨3, [(1, 3), (2, 5)], 3, 3, 3, 3, 0, 1, [(1, 1), (2, 7)]⟩))) (.N 2352 ⟨3, [(1, 6), (1, 3)], 2, 3, 3, 2, 0, 1, [(1, 2), (1, 2)]⟩ (.N 2336 ⟨3, [(1, 5), (2, 5)], 3, 3, 3, 3, 0, 1, [(1, 7), (2, 7)]⟩ (.N 2334 ⟨3, [(1, 5), (2, 3)], 3, 3, 3, 3, 0, 1, [(1, 7), (2, 1)]⟩ (.L 2327 ⟨3, [(1, 5), (1, 5)], 2, 3, 3, 2, 0, 1, [(1, 7), (1, 7)]⟩) .E) (.L 2350 ⟨3, [(1, 6), (1, 1)], 2, 3, 3, 3, 0, 1, [(1, 2), (2, 3)]⟩)) (.N 2377 ⟨3, [(1, 7), (1, 1)], 2, 3, 3, 3, 0, 1, [(1, 5), (2, 3)]⟩ (.L 2354 ⟨3, [(1, 6), (1, 5)], 2, 3, 3, 2, 0, 1, [(1, 2), (1, 8)]⟩) (.L 2379 ⟨3, [(1, 7), (1, 3)], 2, 3, 3, 2, 0, 1, [(1, 5), (1, 2)]⟩))))))) (.N 4413 ⟨6, [(1, 1), (2, 3)], 3, 3, 3, 3, 0, 2, [(2, 3), (1, 1)]⟩ (.N 3808 ⟨5, [(1, 6), (1, 1)], 2, 3, 3, 3, 0, 7, [(1, 2), (2, 3)]⟩ (.N 2620 ⟨3, [(2, 7), (1, 1)], 3, 3, 3, 4, 0, 1, [(2, 5), (2, 3)]⟩ (.N 2523 ⟨3, [(2, 3), (2, 3)], 4, 3, 3, 4, 0, 1, [(2, 1), (2, 1)]⟩ (.N 2464 ⟨3, [(2, 1), (1, 7)], 3, 3, 3, 4, 0, 1, [(2, 3), (2, 5)]⟩ (.N 2408 ⟨3, [(1, 8), (1, 5)], 2, 3, 3, 2, 0, 1, [(1, 8), (1, 8)]⟩ (.N 2406 ⟨3, [(1, 8), (1, 3)], 2, 3, 3, 2, 0, 1, [(1, 8), (1, 2)]⟩ (.L 2404 ⟨3, [(1, 8), (1, 1)], 2, 3, 3, 3, 0, 1, [(1, 8), (2, 3)]⟩) .E) (.L 2462 ⟨3, [(2, 1), (1, 5)], 3, 3, 3, 3, 0, 1, [(2, 3), (1, 6)]⟩)) (.N 2514 ⟨3, [(2, 3), (1, 3)], 3, 3, 3, 3, 0, 1, [(2, 1), (1, 1)]⟩ (.N 2491 ⟨3, [(2, 2), (1, 7)], 3, 3, 3, 4, 0, 1, [(2, 6), (2, 5)]⟩ (.L 2489 ⟨3, [(2, 2), (1, 5)], 3, 3, 3, 3, 0, 1, [(2, 6), (1, 6)]⟩) .E) (.L 2516 ⟨3, [(2, 3), (1, 5)], 3, 3, 3, 3, 0, 1, [(2, 1), (1, 7)]⟩))) (.N 2579 ⟨3, [(2, 5), (2, 5)], 4, 3, 3, 4, 0, 1, [(2, 7), (2, 7)]⟩ (.N 2570 ⟨3, [(2, 5), (1, 5)], 3, 3, 3, 3, 0, 1, [(2, 7), (1, 7)]⟩ (.N 2568 ⟨3, [(2, 5), (1, 3)], 3, 3, 3, 3, 0, 1, [(2, 7), (1, 1)]⟩ (.L 2525 ⟨3, [(2, 3), (2, 5)], 4, 3, 3, 4, 0, 1, [(2, 1), (2, 7)]⟩) .E) (.L 2577 ⟨3, [(2, 5), (2, 3)], 4, 3, 3, 4, 0, 1, [(2, 7), (2, 1)]⟩)) (.N 2595 ⟨3, [(2, 6), (1, 3)], 3, 3, 3, 3, 0, 1, [(2, 2), (1, 2)]⟩ (.L 2593 ⟨3, [(2, 6), (1, 1)], 3, 3, 3, 4, 0, 1, [(2, 2), (2, 3)]⟩) (.L 2597 ⟨3, [(2, 6), (1, 5)], 3, 3, 3, 3, 0, 1, [(2, 2), (1, 8)]⟩)))) (.N 3706 ⟨5, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 7, [(1, 6), (2, 5)]⟩ (.N 2651 ⟨3, [(2, 8), (1, 5)], 3, 3, 3, 3, 0, 1, [(2, 8), (1, 8)]⟩ (.N 2647 ⟨3, [(2, 8), (1, 1)], 3, 3, 3, 4, 0, 1, [(2, 8), (2, 3)]⟩ (.N 2624 ⟨3, [(2, 7), (1, 5)], 3, 3, 3, 3, 0, 1, [(2, 5), (1, 8)]⟩ (.L 2622 ⟨3, [(2, 7), (1, 3)], 3, 3, 3, 3, 0, 1, [(2, 5), (1, 2)]⟩) .E) (.L 2649 ⟨3, [(2, 8), (1, 3)], 3, 3, 3, 3, 0, 1, [(2, 8), (1, 2)]⟩)) (.N 3679 ⟨5, [(1, 1), (1, 7)], 2, 3, 3, 3, 0, 7, [(1, 3), (2, 5)]⟩ (.L 3677 ⟨5, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 7, [(1, 3), (1, 6)]⟩) (.L 3704 ⟨5, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 7, [(1, 6), (1, 6)]⟩))) (.N 3783 ⟨5, [(1, 5), (1, 3)], 2, 3, 3, 2, 0, 7, [(1, 7), (1, 1)]⟩ (.N 3738 ⟨5, [(1, 3), (2, 3)], 3, 3, 3, 3, 0, 7, [(1, 1), (2, 1)]⟩ (.N 3731 ⟨5, [(1, 3), (1, 5)], 2, 3, 3, 2, 0, 7, [(1, 1), (1, 7)]⟩ (.L 3729 ⟨5, [(1, 3), (1, 3)], 2, 3, 3, 2, 0, 7, [(1, 1), (1, 1)]⟩) .E) (.L 3740 ⟨5, [(1, 3), (2, 5)], 3, 3, 3, 3, 0, 7, [(1, 1), (2, 7)]⟩)) (.N 3792 ⟨5, [(1, 5), (2, 3)], 3, 3, 3, 3, 0, 7, [(1, 7), (2, 1)]⟩ (.L 3785 ⟨5, [(1, 5), (1, 5)], 2, 3, 3, 2, 0, 7, [(1, 7), (1, 7)]⟩) (.L 3794 ⟨5, [(1, 5), (2, 5)], 3, 3, 3, 3, 0, 7, [(1, 7), (2, 7)]⟩))))) (.N 4035 ⟨5, [(2, 5), (2, 3)], 4, 3, 3, 4, 0, 7, [(2, 7), (2, 1)]⟩ (.N 3922 ⟨5, [(2, 1), (1, 7)], 3, 3, 3, 4, 0, 7, [(2, 3), (2, 5)]⟩ (.N 3839 ⟨5, [(1, 7), (1, 5)], 2, 3, 3, 2, 0, 7, [(1, 5), (1, 8)]⟩ (.N 3835 ⟨5, [(1, 7), (1, 1)], 2, 3, 3, 3, 0, 7, [(1, 5), (2, 3)]⟩ (.N 3812 ⟨5, [(1, 6), (1, 5)], 2, 3, 3, 2, 0, 7, [(1, 2), (1, 8)]⟩ (.L 3810 ⟨5, [(1, 6), (1, 3)], 2, 3, 3, 2, 0, 7, [(1, 2), (1, 2)]⟩) .E) (.L 3837 ⟨5, [(1, 7), (1, 3)], 2, 3, 3, 2, 0, 7, [(1, 5), (1, 2)]⟩)) (.N 3866 ⟨5, [(1, 8), (1, 5)], 2, 3, 3, 2, 0, 7, [(1, 8), (1, 8)]⟩ (.N 3864 ⟨5, [(1, 8), (1, 3)], 2, 3, 3, 2, 0, 7, [(1, 8), (1, 2)]⟩ (.L 3862 ⟨5, [(1, 8), (1, 1)], 2, 3, 3, 3, 0, 7, [(1, 8), (2, 3)]⟩) .E) (.L 3920 ⟨5, [(2, 1), (1, 5)], 3, 3, 3, 3, 0, 7, [(2, 3), (1, 6)]⟩))) (.N 3981 ⟨5, [(2, 3), (2, 3)], 4, 3, 3, 4, 0, 7, [(2, 1), (2, 1)]⟩ (.N 3972 ⟨5, [(2, 3), (1, 3)], 3, 3, 3, 3, 0, 7, [(2, 1), (1, 1)]⟩ (.N 3949 ⟨5, [(2, 2), (1, 7)], 3, 3, 3, 4, 0, 7, [(2, 6), (2, 5)]⟩ (.L 3947 ⟨5, [(2, 2), (1, 5)], 3, 3, 3, 3, 0, 7, [(2, 6), (1, 6)]⟩) .E) (.L 3974 ⟨5, [(2, 3), (1, 5)], 3, 3, 3, 3, 0, 7, [(2, 1), (1, 7)]⟩)) (.N 4026 ⟨5, [(2, 5), (1, 3)], 3, 3, 3, 3, 0, 7, [(2, 7), (1, 1)]⟩ (.L 3983 ⟨5, [(2, 3), (2, 5)], 4, 3, 3, 4, 0, 7, [(2, 1), (2, 7)]⟩) (.L 4028 ⟨5, [(2, 5), (1, 5)], 3, 3, 3, 3, 0, 7, [(2, 7), (1, 7)]⟩)))) (.N 4107 ⟨5, [(2, 8), (1, 3)], 3, 3, 3, 3, 0, 7, [(2, 8), (1, 2)]⟩ (.N 4078 ⟨5, [(2, 7), (1, 1)], 3, 3, 3, 4, 0, 7, [(2, 5), (2, 3)]⟩ (.N 4053 ⟨5, [(2, 6), (1, 3)], 3, 3, 3, 3, 0, 7, [(2, 2), (1, 2)]⟩ (.N 4051 ⟨5, [(2, 6), (1, 1)], 3, 3, 3, 4, 0, 7, [(2, 2), (2, 3)]⟩ (.L 4037 ⟨5, [(2, 5), (2, 5)], 4, 3, 3, 4, 0, 7, [(2, 7), (2, 7)]⟩) .E) (.L 4055 ⟨5, [(2, 6), (1, 5)], 3, 3, 3, 3, 0, 7, [(2, 2), (1, 8)]⟩)) (.N 4082 ⟨5, [(2, 7), (1, 5)], 3, 3, 3, 3, 0, 7, [(2, 5), (1, 8)]⟩ (.L 4080 ⟨5, [(2, 7), (1, 3)], 3, 3, 3, 3, 0, 7, [(2, 5), (1, 2)]⟩) (.L 4105 ⟨5, [(2, 8), (1, 1)], 3, 3, 3, 4, 0, 7, [(2, 8), (2, 3)]⟩))) (.N 4406 ⟨6, [(1, 1), (1, 5)], 2, 3, 2, 2, 0, 2, [(2, 6)]⟩ (.N 4403 ⟨6, [(1, 1), (1, 2)], 2, 3, 3, 3, 0, 2, [(2, 5), (1, 3)]⟩ (.N 4402 ⟨6, [(1, 1), (1, 1)], 2, 3, 3, 3, 0, 2, [(2, 2), (1, 3)]⟩ (.L 4109 ⟨5, [(2, 8), (1, 5)], 3, 3, 3, 3, 0, 7, [(2, 8), (1, 8)]⟩) .E) (.L 4404 ⟨6, [(1, 1), (1, 3)], 2, 3, 3, 3, 0, 2, [(2, 8), (1, 3)]⟩)) (.N 4408 ⟨6, [(1, 1), (1, 7)], 2, 3, 2, 3, 0, 2, [(3, 5)]⟩ (.L 4407 ⟨6, [(1, 1), (1, 6)], 2, 3, 3, 3, 0, 2, [(2, 1), (1, 5)]⟩) (.L 4409 ⟨6, [(1, 1), (1, 8)], 2, 3, 3, 3, 0, 2, [(2, 7), (1, 5)]⟩)))))) (.N 5250 ⟨7, [(1, 5), (2, 3)], 3, 3, 3, 3, 0, 5, [(1, 8), (2, 1)]⟩ (.N 4596 ⟨6, [(1, 8), (1, 6)], 2, 3, 3, 3, 0, 2, [(1, 1), (2, 5)]⟩ (.N 4521 ⟨6, [(1, 5), (2, 3)], 3, 3, 3, 3, 0, 2, [(1, 8), (2, 1)]⟩ (.N 4460 ⟨6, [(1, 3), (1, 5)], 2, 3, 3, 2, 0, 2, [(1, 2), (1, 7)]⟩ (.N 4435 ⟨6, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 2, [(1, 7), (2, 5)]⟩ (.N 4433 ⟨6, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 2, [(1, 7), (1, 6)]⟩ (.L 4415 ⟨6, [(1, 1), (2, 5)], 3, 3, 3, 3, 0, 2, [(2, 3), (1, 7)]⟩) .E) (.L 4458 ⟨6, [(1, 3), (1, 3)], 2, 3, 3, 2, 0, 2, [(1, 2), (1, 1)]⟩)) (.N 4512 ⟨6, [(1, 5), (1, 3)], 2, 3, 3, 2, 0, 2, [(1, 8), (1, 1)]⟩ (.N 4469 ⟨6, [(1, 3), (2, 5)], 3, 3, 3, 3, 0, 2, [(1, 2), (2, 7)]⟩ (.L 4467 ⟨6, [(1, 3), (2, 3)], 3, 3, 3, 3, 0, 2, [(1, 2), (2, 1)]⟩) .E) (.L 4514 ⟨6, [(1, 5), (1, 5)], 2, 3, 3, 2, 0, 2, [(1, 8), (1, 7)]⟩))) (.N 4564 ⟨6, [(1, 7), (1, 1)], 2, 3, 3, 3, 0, 2, [(1, 6), (2, 3)]⟩ (.N 4539 ⟨6, [(1, 6), (1, 3)], 2, 3, 3, 2, 0, 2, [(1, 3), (1, 2)]⟩ (.N 4537 ⟨6, [(1, 6), (1, 1)], 2, 3, 3, 3, 0, 2, [(1, 3), (2, 3)]⟩ (.L 4523 ⟨6, [(1, 5), (2, 5)], 3, 3, 3, 3, 0, 2, [(1, 8), (2, 7)]⟩) .E) (.L 4541 ⟨6, [(1, 6), (1, 5)], 2, 3, 3, 2, 0, 2, [(1, 3), (1, 8)]⟩)) (.N 4568 ⟨6, [(1, 7), (1, 5)], 2, 3, 3, 2, 0, 2, [(1, 6), (1, 8)]⟩ (.L 4566 ⟨6, [(1, 7), (1, 3)], 2, 3, 3, 2, 0, 2, [(1, 6), (1, 2)]⟩) (.L 4593 ⟨6, [(1, 8), (1, 3)], 2, 3, 3, 2, 0, 2, [(1, 1), (1, 3)]⟩)))) (.N 5144 ⟨7, [(1, 1), (2, 5)], 3, 3, 3, 3, 0, 5, [(2, 3), (1, 7)]⟩ (.N 5136 ⟨7, [(1, 1), (1, 6)], 2, 3, 3, 3, 0, 5, [(2, 1), (1, 5)]⟩ (.N 5133 ⟨7, [(1, 1), (1, 3)], 2, 3, 3, 3, 0, 5, [(2, 8), (1, 3)]⟩ (.N 5132 ⟨7, [(1, 1), (1, 2)], 2, 3, 3, 3, 0, 5, [(2, 5), (1, 3)]⟩ (.L 5131 ⟨7, [(1, 1), (1, 1)], 2, 3, 3, 3, 0, 5, [(2, 2), (1, 3)]⟩) .E) (.L 5135 ⟨7, [(1, 1), (1, 5)], 2, 3, 2, 2, 0, 5, [(2, 6)]⟩)) (.N 5138 ⟨7, [(1, 1), (1, 8)], 2, 3, 3, 3, 0, 5, [(2, 7), (1, 5)]⟩ (.L 5137 ⟨7, [(1, 1), (1, 7)], 2, 3, 2, 3, 0, 5, [(3, 5)]⟩) (.L 5142 ⟨7, [(1, 1), (2, 3)], 3, 3, 3, 3, 0, 5, [(2, 3), (1, 1)]⟩))) (.N 5196 ⟨7, [(1, 3), (2, 3)], 3, 3, 3, 3, 0, 5, [(1, 2), (2, 1)]⟩ (.N 5187 ⟨7, [(1, 3), (1, 3)], 2, 3, 3, 2, 0, 5, [(1, 2), (1, 1)]⟩ (.N 5164 ⟨7, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 5, [(1, 7), (2, 5)]⟩ (.L 5162 ⟨7, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 5, [(1, 7), (1, 6)]⟩) .E) (.L 5189 ⟨7, [(1, 3), (1, 5)], 2, 3, 3, 2, 0, 5, [(1, 2), (1, 7)]⟩)) (.N 5241 ⟨7, [(1, 5), (1, 3)], 2, 3, 3, 2, 0, 5, [(1, 8), (1, 1)]⟩ (.L 5198 ⟨7, [(1, 3), (2, 5)], 3, 3, 3, 3, 0, 5, [(1, 2), (2, 7)]⟩) (.L 5243 ⟨7, [(1, 5), (1, 5)], 2, 3, 3, 2, 0, 5, [(1, 8), (1, 7)]⟩))))) (.N 5891 ⟨8, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 8, [(1, 7), (1, 6)]⟩ (.N 5860 ⟨8, [(1, 1), (1, 1)], 2, 3, 3, 3, 0, 8, [(2, 2), (1, 3)]⟩ (.N 5293 ⟨7, [(1, 7), (1, 1)], 2, 3, 3, 3, 0, 5, [(1, 6), (2, 3)]⟩ (.N 5268 ⟨7, [(1, 6), (1, 3)], 2, 3, 3, 2, 0, 5, [(1, 3), (1, 2)]⟩ (.N 5266 ⟨7, [(1, 6), (1, 1)], 2, 3, 3, 3, 0, 5, [(1, 3), (2, 3)]⟩ (.L 5252 ⟨7, [(1, 5), (2, 5)], 3, 3, 3, 3, 0, 5, [(1, 8), (2, 7)]⟩) .E) (.L 5270 ⟨7, [(1, 6), (1, 5)], 2, 3, 3, 2, 0, 5, [(1, 3), (1, 8)]⟩)) (.N 5322 ⟨7, [(1, 8), (1, 3)], 2, 3, 3, 2, 0, 5, [(1, 1), (1, 3)]⟩ (.N 5297 ⟨7, [(1, 7), (1, 5)], 2, 3, 3, 2, 0, 5, [(1, 6), (1, 8)]⟩ (.L 5295 ⟨7, [(1, 7), (1, 3)], 2, 3, 3, 2, 0, 5, [(1, 6), (1, 2)]⟩) .E) (.L 5325 ⟨7, [(1, 8), (1, 6)], 2, 3, 3, 3, 0, 5, [(1, 1), (2, 5)]⟩))) (.N 5866 ⟨8, [(1, 1), (1, 7)], 2, 3, 2, 3, 0, 8, [(3, 5)]⟩ (.N 5864 ⟨8, [(1, 1), (1, 5)], 2, 3, 2, 2, 0, 8, [(2, 6)]⟩ (.N 5862 ⟨8, [(1, 1), (1, 3)], 2, 3, 3, 3, 0, 8, [(2, 8), (1, 3)]⟩ (.L 5861 ⟨8, [(1, 1), (1, 2)], 2, 3, 3, 3, 0, 8, [(2, 5), (1, 3)]⟩) .E) (.L 5865 ⟨8, [(1, 1), (1, 6)], 2, 3, 3, 3, 0, 8, [(2, 1), (1, 5)]⟩)) (.N 5871 ⟨8, [(1, 1), (2, 3)], 3, 3, 3, 3, 0, 8, [(2, 3), (1, 1)]⟩ (.L 5867 ⟨8, [(1, 1), (1, 8)], 2, 3, 3, 3, 0, 8, [(2, 7), (1, 5)]⟩) (.L 5873 ⟨8, [(1, 1), (2, 5)], 3, 3, 3, 3, 0, 8, [(2, 3), (1, 7)]⟩)))) (.N 5981 ⟨8, [(1, 5), (2, 5)], 3, 3, 3, 3, 0, 8, [(1, 8), (2, 7)]⟩ (.N 5927 ⟨8, [(1, 3), (2, 5)], 3, 3, 3, 3, 0, 8, [(1, 2), (2, 7)]⟩ (.N 5918 ⟨8, [(1, 3), (1, 5)], 2, 3, 3, 2, 0, 8, [(1, 2), (1, 7)]⟩ (.N 5916 ⟨8, [(1, 3), (1, 3)], 2, 3, 3, 2, 0, 8, [(1, 2), (1, 1)]⟩ (.L 5893 ⟨8, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 8, [(1, 7), (2, 5)]⟩) .E) (.L 5925 ⟨8, [(1, 3), (2, 3)], 3, 3, 3, 3, 0, 8, [(1, 2), (2, 1)]⟩)) (.N 5972 ⟨8, [(1, 5), (1, 5)], 2, 3, 3, 2, 0, 8, [(1, 8), (1, 7)]⟩ (.L 5970 ⟨8, [(1, 5), (1, 3)], 2, 3, 3, 2, 0, 8, [(1, 8), (1, 1)]⟩) (.L 5979 ⟨8, [(1, 5), (2, 3)], 3, 3, 3, 3, 0, 8, [(1, 8), (2, 1)]⟩))) (.N 6024 ⟨8, [(1, 7), (1, 3)], 2, 3, 3, 2, 0, 8, [(1, 6), (1, 2)]⟩ (.N 5999 ⟨8, [(1, 6), (1, 5)], 2, 3, 3, 2, 0, 8, [(1, 3), (1, 8)]⟩ (.N 5997 ⟨8, [(1, 6), (1, 3)], 2, 3, 3, 2, 0, 8, [(1, 3), (1, 2)]⟩ (.L 5995 ⟨8, [(1, 6), (1, 1)], 2, 3, 3, 3, 0, 8, [(1, 3), (2, 3)]⟩) .E) (.L 6022 ⟨8, [(1, 7), (1, 1)], 2, 3, 3, 3, 0, 8, [(1, 6), (2, 3)]⟩)) (.N 6051 ⟨8, [(1, 8), (1, 3)], 2, 3, 3, 2, 0, 8, [(1, 1), (1, 3)]⟩ (.L 6026 ⟨8, [(1, 7), (1, 5)], 2, 3, 3, 2, 0, 8, [(1, 6), (1, 8)]⟩) (.L 6054 ⟨8, [(1, 8), (1, 6)], 2, 3, 3, 3, 0, 8, [(1, 1), (2, 5)]⟩))))))))

private def s8UpTop0 : SBUpBst :=
  (.N 2282 ⟨3, [(1, 3), (2, 5)], 3, 3, 3, 3, 0, 1, [(1, 1), (2, 7)]⟩ (.N 221 ⟨8, [(1, 5)], 1, 2, 2, 1, 0, 8, [(1, 8)]⟩ (.N 97 ⟨3, [(2, 7)], 2, 2, 3, 3, 0, 1, [(2, 5), (1, 5)]⟩ (.N 60 ⟨2, [(1, 6)], 1, 2, 3, 2, 0, 6, [(1, 1), (1, 5)]⟩ (.N 33 ⟨1, [(1, 6)], 1, 2, 3, 2, 0, 3, [(1, 1), (1, 5)]⟩ (.N 7 ⟨7, [], 0, 1, 2, 1, 0, 5, [(1, 5)]⟩ (.N 6 ⟨6, [], 0, 1, 2, 1, 0, 2, [(1, 5)]⟩ (.L 5 ⟨5, [], 0, 1, 1, 0, 0, 7, []⟩) .E) (.N 32 ⟨1, [(1, 5)], 1, 2, 2, 1, 0, 3, [(1, 6)]⟩ (.L 8 ⟨8, [], 0, 1, 2, 1, 0, 8, [(1, 5)]⟩) .E)) (.N 41 ⟨1, [(2, 5)], 2, 2, 3, 2, 0, 3, [(1, 3), (1, 7)]⟩ (.N 35 ⟨1, [(1, 8)], 1, 2, 3, 2, 0, 3, [(1, 7), (1, 5)]⟩ (.L 34 ⟨1, [(1, 7)], 1, 2, 2, 2, 0, 3, [(2, 5)]⟩) .E) (.L 59 ⟨2, [(1, 5)], 1, 2, 2, 1, 0, 6, [(1, 6)]⟩))) (.N 87 ⟨3, [(1, 6)], 1, 2, 3, 2, 0, 1, [(1, 2), (1, 5)]⟩ (.N 68 ⟨2, [(2, 5)], 2, 2, 3, 2, 0, 6, [(1, 3), (1, 7)]⟩ (.N 62 ⟨2, [(1, 8)], 1, 2, 3, 2, 0, 6, [(1, 7), (1, 5)]⟩ (.L 61 ⟨2, [(1, 7)], 1, 2, 2, 2, 0, 6, [(2, 5)]⟩) .E) (.L 86 ⟨3, [(1, 5)], 1, 2, 2, 1, 0, 1, [(1, 7)]⟩)) (.N 95 ⟨3, [(2, 5)], 2, 2, 2, 2, 0, 1, [(2, 7)]⟩ (.N 89 ⟨3, [(1, 8)], 1, 2, 3, 2, 0, 1, [(1, 8), (1, 5)]⟩ (.L 88 ⟨3, [(1, 7)], 1, 2, 3, 2, 0, 1, [(1, 5), (1, 5)]⟩) .E) (.L 96 ⟨3, [(2, 6)], 2, 2, 3, 3, 0, 1, [(2, 2), (1, 5)]⟩)))) (.N 167 ⟨6, [(1, 5)], 1, 2, 2, 1, 0, 2, [(1, 8)]⟩ (.N 143 ⟨5, [(1, 8)], 1, 2, 3, 2, 0, 7, [(1, 8), (1, 5)]⟩ (.N 141 ⟨5, [(1, 6)], 1, 2, 3, 2, 0, 7, [(1, 2), (1, 5)]⟩ (.N 140 ⟨5, [(1, 5)], 1, 2, 2, 1, 0, 7, [(1, 7)]⟩ (.L 98 ⟨3, [(2, 8)], 2, 2, 3, 3, 0, 1, [(2, 8), (1, 5)]⟩) .E) (.L 142 ⟨5, [(1, 7)], 1, 2, 3, 2, 0, 7, [(1, 5), (1, 5)]⟩)) (.N 151 ⟨5, [(2, 7)], 2, 2, 3, 3, 0, 7, [(2, 5), (1, 5)]⟩ (.N 150 ⟨5, [(2, 6)], 2, 2, 3, 3, 0, 7, [(2, 2), (1, 5)]⟩ (.L 149 ⟨5, [(2, 5)], 2, 2, 2, 2, 0, 7, [(2, 7)]⟩) .E) (.L 152 ⟨5, [(2, 8)], 2, 2, 3, 3, 0, 7, [(2, 8), (1, 5)]⟩))) (.N 194 ⟨7, [(1, 5)], 1, 2, 2, 1, 0, 5, [(1, 8)]⟩ (.N 170 ⟨6, [(1, 8)], 1, 2, 3, 2, 0, 2, [(1, 1), (1, 6)]⟩ (.N 169 ⟨6, [(1, 7)], 1, 2, 3, 2, 0, 2, [(1, 6), (1, 5)]⟩ (.L 168 ⟨6, [(1, 6)], 1, 2, 3, 2, 0, 2, [(1, 3), (1, 5)]⟩) .E) (.L 176 ⟨6, [(2, 5)], 2, 2, 3, 2, 0, 2, [(1, 5), (1, 7)]⟩)) (.N 197 ⟨7, [(1, 8)], 1, 2, 3, 2, 0, 5, [(1, 1), (1, 6)]⟩ (.N 196 ⟨7, [(1, 7)], 1, 2, 3, 2, 0, 5, [(1, 6), (1, 5)]⟩ (.L 195 ⟨7, [(1, 6)], 1, 2, 3, 2, 0, 5, [(1, 3), (1, 5)]⟩) .E) (.L 203 ⟨7, [(2, 5)], 2, 2, 3, 2, 0, 5, [(1, 5), (1, 7)]⟩))))) (.N 1490 ⟨2, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 6, [(1, 2), (1, 6)]⟩ (.N 817 ⟨1, [(1, 3), (1, 7)], 2, 3, 3, 3, 0, 3, [(1, 8), (2, 5)]⟩ (.N 761 ⟨1, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 3, [(1, 2), (1, 6)]⟩ (.N 224 ⟨8, [(1, 8)], 1, 2, 3, 2, 0, 8, [(1, 1), (1, 6)]⟩ (.N 223 ⟨8, [(1, 7)], 1, 2, 3, 2, 0, 8, [(1, 6), (1, 5)]⟩ (.L 222 ⟨8, [(1, 6)], 1, 2, 3, 2, 0, 8, [(1, 3), (1, 5)]⟩) .E) (.L 230 ⟨8, [(2, 5)], 2, 2, 3, 2, 0, 8, [(1, 5), (1, 7)]⟩)) (.N 790 ⟨1, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 3, [(1, 5), (2, 5)]⟩ (.N 788 ⟨1, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 3, [(1, 5), (1, 6)]⟩ (.L 763 ⟨1, [(1, 1), (1, 7)], 2, 3, 3, 3, 0, 3, [(1, 2), (2, 5)]⟩) .E) (.L 815 ⟨1, [(1, 3), (1, 5)], 2, 3, 3, 2, 0, 3, [(1, 8), (1, 6)]⟩))) (.N 924 ⟨1, [(1, 7), (1, 6)], 2, 3, 3, 3, 0, 3, [(2, 3), (1, 5)]⟩ (.N 896 ⟨1, [(1, 6), (1, 5)], 2, 3, 3, 2, 0, 3, [(1, 1), (1, 8)]⟩ (.N 878 ⟨1, [(1, 5), (2, 5)], 3, 3, 3, 3, 0, 3, [(1, 6), (2, 7)]⟩ (.L 869 ⟨1, [(1, 5), (1, 5)], 2, 3, 3, 2, 0, 3, [(1, 6), (1, 7)]⟩) .E) (.L 923 ⟨1, [(1, 7), (1, 5)], 2, 3, 2, 2, 0, 3, [(2, 8)]⟩)) (.N 932 ⟨1, [(1, 7), (2, 5)], 3, 3, 3, 3, 0, 3, [(2, 5), (1, 7)]⟩ (.N 926 ⟨1, [(1, 7), (1, 8)], 2, 3, 3, 3, 0, 3, [(2, 1), (1, 6)]⟩ (.L 925 ⟨1, [(1, 7), (1, 7)], 2, 3, 3, 3, 0, 3, [(2, 6), (1, 5)]⟩) .E) (.L 950 ⟨1, [(1, 8), (1, 5)], 2, 3, 3, 2, 0, 3, [(1, 7), (1, 8)]⟩)))) (.N 1653 ⟨2, [(1, 7), (1, 6)], 2, 3, 3, 3, 0, 6, [(2, 3), (1, 5)]⟩ (.N 1546 ⟨2, [(1, 3), (1, 7)], 2, 3, 3, 3, 0, 6, [(1, 8), (2, 5)]⟩ (.N 1519 ⟨2, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 6, [(1, 5), (2, 5)]⟩ (.N 1517 ⟨2, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 6, [(1, 5), (1, 6)]⟩ (.L 1492 ⟨2, [(1, 1), (1, 7)], 2, 3, 3, 3, 0, 6, [(1, 2), (2, 5)]⟩) .E) (.L 1544 ⟨2, [(1, 3), (1, 5)], 2, 3, 3, 2, 0, 6, [(1, 8), (1, 6)]⟩)) (.N 1625 ⟨2, [(1, 6), (1, 5)], 2, 3, 3, 2, 0, 6, [(1, 1), (1, 8)]⟩ (.N 1607 ⟨2, [(1, 5), (2, 5)], 3, 3, 3, 3, 0, 6, [(1, 6), (2, 7)]⟩ (.L 1598 ⟨2, [(1, 5), (1, 5)], 2, 3, 3, 2, 0, 6, [(1, 6), (1, 7)]⟩) .E) (.L 1652 ⟨2, [(1, 7), (1, 5)], 2, 3, 2, 2, 0, 6, [(2, 8)]⟩))) (.N 2219 ⟨3, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 1, [(1, 3), (1, 6)]⟩ (.N 1661 ⟨2, [(1, 7), (2, 5)], 3, 3, 3, 3, 0, 6, [(2, 5), (1, 7)]⟩ (.N 1655 ⟨2, [(1, 7), (1, 8)], 2, 3, 3, 3, 0, 6, [(2, 1), (1, 6)]⟩ (.L 1654 ⟨2, [(1, 7), (1, 7)], 2, 3, 3, 3, 0, 6, [(2, 6), (1, 5)]⟩) .E) (.L 1679 ⟨2, [(1, 8), (1, 5)], 2, 3, 3, 2, 0, 6, [(1, 7), (1, 8)]⟩)) (.N 2248 ⟨3, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 1, [(1, 6), (2, 5)]⟩ (.N 2246 ⟨3, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 1, [(1, 6), (1, 6)]⟩ (.L 2221 ⟨3, [(1, 1), (1, 7)], 2, 3, 3, 3, 0, 1, [(1, 3), (2, 5)]⟩) .E) (.L 2273 ⟨3, [(1, 3), (1, 5)], 2, 3, 3, 2, 0, 1, [(1, 1), (1, 7)]⟩)))))) (.N 4408 ⟨6, [(1, 1), (1, 7)], 2, 3, 2, 3, 0, 2, [(3, 5)]⟩ (.N 3731 ⟨5, [(1, 3), (1, 5)], 2, 3, 3, 2, 0, 7, [(1, 1), (1, 7)]⟩ (.N 2525 ⟨3, [(2, 3), (2, 5)], 4, 3, 3, 4, 0, 1, [(2, 1), (2, 7)]⟩ (.N 2462 ⟨3, [(2, 1), (1, 5)], 3, 3, 3, 3, 0, 1, [(2, 3), (1, 6)]⟩ (.N 2354 ⟨3, [(1, 6), (1, 5)], 2, 3, 3, 2, 0, 1, [(1, 2), (1, 8)]⟩ (.N 2336 ⟨3, [(1, 5), (2, 5)], 3, 3, 3, 3, 0, 1, [(1, 7), (2, 7)]⟩ (.L 2327 ⟨3, [(1, 5), (1, 5)], 2, 3, 3, 2, 0, 1, [(1, 7), (1, 7)]⟩) .E) (.N 2408 ⟨3, [(1, 8), (1, 5)], 2, 3, 3, 2, 0, 1, [(1, 8), (1, 8)]⟩ (.L 2381 ⟨3, [(1, 7), (1, 5)], 2, 3, 3, 2, 0, 1, [(1, 5), (1, 8)]⟩) .E)) (.N 2491 ⟨3, [(2, 2), (1, 7)], 3, 3, 3, 4, 0, 1, [(2, 6), (2, 5)]⟩ (.N 2489 ⟨3, [(2, 2), (1, 5)], 3, 3, 3, 3, 0, 1, [(2, 6), (1, 6)]⟩ (.L 2464 ⟨3, [(2, 1), (1, 7)], 3, 3, 3, 4, 0, 1, [(2, 3), (2, 5)]⟩) .E) (.L 2516 ⟨3, [(2, 3), (1, 5)], 3, 3, 3, 3, 0, 1, [(2, 1), (1, 7)]⟩))) (.N 2651 ⟨3, [(2, 8), (1, 5)], 3, 3, 3, 3, 0, 1, [(2, 8), (1, 8)]⟩ (.N 2597 ⟨3, [(2, 6), (1, 5)], 3, 3, 3, 3, 0, 1, [(2, 2), (1, 8)]⟩ (.N 2579 ⟨3, [(2, 5), (2, 5)], 4, 3, 3, 4, 0, 1, [(2, 7), (2, 7)]⟩ (.L 2570 ⟨3, [(2, 5), (1, 5)], 3, 3, 3, 3, 0, 1, [(2, 7), (1, 7)]⟩) .E) (.L 2624 ⟨3, [(2, 7), (1, 5)], 3, 3, 3, 3, 0, 1, [(2, 5), (1, 8)]⟩)) (.N 3704 ⟨5, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 7, [(1, 6), (1, 6)]⟩ (.N 3679 ⟨5, [(1, 1), (1, 7)], 2, 3, 3, 3, 0, 7, [(1, 3), (2, 5)]⟩ (.L 3677 ⟨5, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 7, [(1, 3), (1, 6)]⟩) .E) (.L 3706 ⟨5, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 7, [(1, 6), (2, 5)]⟩)))) (.N 3949 ⟨5, [(2, 2), (1, 7)], 3, 3, 3, 4, 0, 7, [(2, 6), (2, 5)]⟩ (.N 3839 ⟨5, [(1, 7), (1, 5)], 2, 3, 3, 2, 0, 7, [(1, 5), (1, 8)]⟩ (.N 3794 ⟨5, [(1, 5), (2, 5)], 3, 3, 3, 3, 0, 7, [(1, 7), (2, 7)]⟩ (.N 3785 ⟨5, [(1, 5), (1, 5)], 2, 3, 3, 2, 0, 7, [(1, 7), (1, 7)]⟩ (.L 3740 ⟨5, [(1, 3), (2, 5)], 3, 3, 3, 3, 0, 7, [(1, 1), (2, 7)]⟩) .E) (.L 3812 ⟨5, [(1, 6), (1, 5)], 2, 3, 3, 2, 0, 7, [(1, 2), (1, 8)]⟩)) (.N 3922 ⟨5, [(2, 1), (1, 7)], 3, 3, 3, 4, 0, 7, [(2, 3), (2, 5)]⟩ (.N 3920 ⟨5, [(2, 1), (1, 5)], 3, 3, 3, 3, 0, 7, [(2, 3), (1, 6)]⟩ (.L 3866 ⟨5, [(1, 8), (1, 5)], 2, 3, 3, 2, 0, 7, [(1, 8), (1, 8)]⟩) .E) (.L 3947 ⟨5, [(2, 2), (1, 5)], 3, 3, 3, 3, 0, 7, [(2, 6), (1, 6)]⟩))) (.N 4055 ⟨5, [(2, 6), (1, 5)], 3, 3, 3, 3, 0, 7, [(2, 2), (1, 8)]⟩ (.N 4028 ⟨5, [(2, 5), (1, 5)], 3, 3, 3, 3, 0, 7, [(2, 7), (1, 7)]⟩ (.N 3983 ⟨5, [(2, 3), (2, 5)], 4, 3, 3, 4, 0, 7, [(2, 1), (2, 7)]⟩ (.L 3974 ⟨5, [(2, 3), (1, 5)], 3, 3, 3, 3, 0, 7, [(2, 1), (1, 7)]⟩) .E) (.L 4037 ⟨5, [(2, 5), (2, 5)], 4, 3, 3, 4, 0, 7, [(2, 7), (2, 7)]⟩)) (.N 4406 ⟨6, [(1, 1), (1, 5)], 2, 3, 2, 2, 0, 2, [(2, 6)]⟩ (.N 4109 ⟨5, [(2, 8), (1, 5)], 3, 3, 3, 3, 0, 7, [(2, 8), (1, 8)]⟩ (.L 4082 ⟨5, [(2, 7), (1, 5)], 3, 3, 3, 3, 0, 7, [(2, 5), (1, 8)]⟩) .E) (.L 4407 ⟨6, [(1, 1), (1, 6)], 2, 3, 3, 3, 0, 2, [(2, 1), (1, 5)]⟩))))) (.N 5198 ⟨7, [(1, 3), (2, 5)], 3, 3, 3, 3, 0, 5, [(1, 2), (2, 7)]⟩ (.N 4568 ⟨6, [(1, 7), (1, 5)], 2, 3, 3, 2, 0, 2, [(1, 6), (1, 8)]⟩ (.N 4460 ⟨6, [(1, 3), (1, 5)], 2, 3, 3, 2, 0, 2, [(1, 2), (1, 7)]⟩ (.N 4433 ⟨6, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 2, [(1, 7), (1, 6)]⟩ (.N 4415 ⟨6, [(1, 1), (2, 5)], 3, 3, 3, 3, 0, 2, [(2, 3), (1, 7)]⟩ (.L 4409 ⟨6, [(1, 1), (1, 8)], 2, 3, 3, 3, 0, 2, [(2, 7), (1, 5)]⟩) .E) (.L 4435 ⟨6, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 2, [(1, 7), (2, 5)]⟩)) (.N 4523 ⟨6, [(1, 5), (2, 5)], 3, 3, 3, 3, 0, 2, [(1, 8), (2, 7)]⟩ (.N 4514 ⟨6, [(1, 5), (1, 5)], 2, 3, 3, 2, 0, 2, [(1, 8), (1, 7)]⟩ (.L 4469 ⟨6, [(1, 3), (2, 5)], 3, 3, 3, 3, 0, 2, [(1, 2), (2, 7)]⟩) .E) (.L 4541 ⟨6, [(1, 6), (1, 5)], 2, 3, 3, 2, 0, 2, [(1, 3), (1, 8)]⟩))) (.N 5138 ⟨7, [(1, 1), (1, 8)], 2, 3, 3, 3, 0, 5, [(2, 7), (1, 5)]⟩ (.N 5136 ⟨7, [(1, 1), (1, 6)], 2, 3, 3, 3, 0, 5, [(2, 1), (1, 5)]⟩ (.N 5135 ⟨7, [(1, 1), (1, 5)], 2, 3, 2, 2, 0, 5, [(2, 6)]⟩ (.L 4596 ⟨6, [(1, 8), (1, 6)], 2, 3, 3, 3, 0, 2, [(1, 1), (2, 5)]⟩) .E) (.L 5137 ⟨7, [(1, 1), (1, 7)], 2, 3, 2, 3, 0, 5, [(3, 5)]⟩)) (.N 5164 ⟨7, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 5, [(1, 7), (2, 5)]⟩ (.N 5162 ⟨7, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 5, [(1, 7), (1, 6)]⟩ (.L 5144 ⟨7, [(1, 1), (2, 5)], 3, 3, 3, 3, 0, 5, [(2, 3), (1, 7)]⟩) .E) (.L 5189 ⟨7, [(1, 3), (1, 5)], 2, 3, 3, 2, 0, 5, [(1, 2), (1, 7)]⟩)))) (.N 5873 ⟨8, [(1, 1), (2, 5)], 3, 3, 3, 3, 0, 8, [(2, 3), (1, 7)]⟩ (.N 5325 ⟨7, [(1, 8), (1, 6)], 2, 3, 3, 3, 0, 5, [(1, 1), (2, 5)]⟩ (.N 5270 ⟨7, [(1, 6), (1, 5)], 2, 3, 3, 2, 0, 5, [(1, 3), (1, 8)]⟩ (.N 5252 ⟨7, [(1, 5), (2, 5)], 3, 3, 3, 3, 0, 5, [(1, 8), (2, 7)]⟩ (.L 5243 ⟨7, [(1, 5), (1, 5)], 2, 3, 3, 2, 0, 5, [(1, 8), (1, 7)]⟩) .E) (.L 5297 ⟨7, [(1, 7), (1, 5)], 2, 3, 3, 2, 0, 5, [(1, 6), (1, 8)]⟩)) (.N 5866 ⟨8, [(1, 1), (1, 7)], 2, 3, 2, 3, 0, 8, [(3, 5)]⟩ (.N 5865 ⟨8, [(1, 1), (1, 6)], 2, 3, 3, 3, 0, 8, [(2, 1), (1, 5)]⟩ (.L 5864 ⟨8, [(1, 1), (1, 5)], 2, 3, 2, 2, 0, 8, [(2, 6)]⟩) .E) (.L 5867 ⟨8, [(1, 1), (1, 8)], 2, 3, 3, 3, 0, 8, [(2, 7), (1, 5)]⟩))) (.N 5972 ⟨8, [(1, 5), (1, 5)], 2, 3, 3, 2, 0, 8, [(1, 8), (1, 7)]⟩ (.N 5918 ⟨8, [(1, 3), (1, 5)], 2, 3, 3, 2, 0, 8, [(1, 2), (1, 7)]⟩ (.N 5893 ⟨8, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 8, [(1, 7), (2, 5)]⟩ (.L 5891 ⟨8, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 8, [(1, 7), (1, 6)]⟩) .E) (.L 5927 ⟨8, [(1, 3), (2, 5)], 3, 3, 3, 3, 0, 8, [(1, 2), (2, 7)]⟩)) (.N 6026 ⟨8, [(1, 7), (1, 5)], 2, 3, 3, 2, 0, 8, [(1, 6), (1, 8)]⟩ (.N 5999 ⟨8, [(1, 6), (1, 5)], 2, 3, 3, 2, 0, 8, [(1, 3), (1, 8)]⟩ (.L 5981 ⟨8, [(1, 5), (2, 5)], 3, 3, 3, 3, 0, 8, [(1, 8), (2, 7)]⟩) .E) (.L 6054 ⟨8, [(1, 8), (1, 6)], 2, 3, 3, 3, 0, 8, [(1, 1), (2, 5)]⟩)))))))

private def s8UpReg1 : SBUpBst :=
  (.N 1920 ⟨2, [(2, 8), (1, 3)], 3, 3, 3, 4, 1, 1, [(2, 6), (1, 3)]⟩ (.N 228 ⟨8, [(2, 3)], 2, 2, 3, 3, 1, 2, [(1, 1), (1, 3)]⟩ (.N 140 ⟨5, [(1, 5)], 1, 2, 3, 2, 0, 8, [(1, 1), (1, 6)]⟩ (.N 61 ⟨2, [(1, 7)], 1, 2, 2, 2, 1, 5, [(1, 8)]⟩ (.N 32 ⟨1, [(1, 5)], 1, 2, 3, 2, 0, 8, [(1, 3), (1, 5)]⟩ (.N 6 ⟨6, [], 0, 1, 1, 1, 1, 7, []⟩ (.N 3 ⟨3, [], 0, 1, 2, 1, 0, 8, [(1, 2)]⟩ (.N 2 ⟨2, [], 0, 1, 1, 1, 1, 1, []⟩ (.L 1 ⟨1, [], 0, 1, 3, 2, 0, 8, [(1, 7), (1, 3)]⟩) .E) (.L 5 ⟨5, [], 0, 1, 2, 1, 0, 8, [(1, 5)]⟩)) (.N 8 ⟨8, [], 0, 1, 2, 2, 1, 2, [(1, 5)]⟩ (.L 7 ⟨7, [], 0, 1, 2, 1, 0, 8, [(1, 8)]⟩) (.L 30 ⟨1, [(1, 3)], 1, 2, 3, 2, 0, 8, [(1, 3), (1, 2)]⟩))) (.N 56 ⟨2, [(1, 2)], 1, 2, 2, 2, 1, 1, [(1, 1)]⟩ (.N 34 ⟨1, [(1, 7)], 1, 2, 3, 2, 0, 8, [(1, 3), (1, 8)]⟩ (.L 33 ⟨1, [(1, 6)], 1, 2, 3, 2, 0, 8, [(1, 7), (1, 6)]⟩) (.L 55 ⟨2, [(1, 1)], 1, 2, 3, 3, 1, 5, [(1, 7), (1, 3)]⟩)) (.N 59 ⟨2, [(1, 5)], 1, 2, 2, 2, 1, 5, [(1, 5)]⟩ (.L 57 ⟨2, [(1, 3)], 1, 2, 2, 2, 1, 5, [(1, 2)]⟩) (.L 60 ⟨2, [(1, 6)], 1, 2, 2, 2, 1, 1, [(1, 7)]⟩)))) (.N 84 ⟨3, [(1, 3)], 1, 2, 3, 2, 0, 8, [(1, 6), (1, 2)]⟩ (.N 69 ⟨2, [(2, 6)], 2, 2, 2, 3, 1, 1, [(2, 7)]⟩ (.N 66 ⟨2, [(2, 3)], 2, 2, 3, 3, 1, 1, [(1, 8), (1, 2)]⟩ (.N 65 ⟨2, [(2, 2)], 2, 2, 2, 3, 1, 1, [(2, 1)]⟩ (.L 62 ⟨2, [(1, 8)], 1, 2, 3, 3, 1, 1, [(1, 2), (1, 5)]⟩) .E) (.L 68 ⟨2, [(2, 5)], 2, 2, 3, 3, 1, 1, [(1, 8), (1, 5)]⟩)) (.N 71 ⟨2, [(2, 8)], 2, 2, 3, 4, 1, 1, [(2, 2), (1, 5)]⟩ (.L 70 ⟨2, [(2, 7)], 2, 2, 3, 3, 1, 1, [(1, 8), (1, 8)]⟩) (.L 83 ⟨3, [(1, 2)], 1, 2, 3, 2, 0, 8, [(1, 2), (1, 1)]⟩))) (.N 92 ⟨3, [(2, 2)], 2, 2, 3, 3, 0, 8, [(1, 2), (2, 1)]⟩ (.N 87 ⟨3, [(1, 6)], 1, 2, 3, 2, 0, 8, [(1, 2), (1, 7)]⟩ (.L 86 ⟨3, [(1, 5)], 1, 2, 3, 2, 0, 8, [(1, 6), (1, 5)]⟩) (.L 88 ⟨3, [(1, 7)], 1, 2, 3, 2, 0, 8, [(1, 6), (1, 8)]⟩)) (.N 137 ⟨5, [(1, 2)], 1, 2, 3, 2, 0, 8, [(1, 5), (1, 1)]⟩ (.L 96 ⟨3, [(2, 6)], 2, 2, 3, 3, 0, 8, [(1, 2), (2, 7)]⟩) (.L 138 ⟨5, [(1, 3)], 1, 2, 3, 2, 0, 8, [(1, 1), (1, 3)]⟩))))) (.N 190 ⟨7, [(1, 1)], 1, 2, 3, 3, 0, 8, [(2, 8), (1, 3)]⟩ (.N 169 ⟨6, [(1, 7)], 1, 2, 3, 3, 1, 3, [(1, 1), (1, 5)]⟩ (.N 164 ⟨6, [(1, 2)], 1, 2, 2, 2, 1, 7, [(1, 1)]⟩ (.N 150 ⟨5, [(2, 6)], 2, 2, 3, 3, 0, 8, [(1, 5), (2, 7)]⟩ (.N 146 ⟨5, [(2, 2)], 2, 2, 3, 3, 0, 8, [(1, 5), (2, 1)]⟩ (.L 141 ⟨5, [(1, 6)], 1, 2, 3, 2, 0, 8, [(1, 5), (1, 7)]⟩) .E) (.L 163 ⟨6, [(1, 1)], 1, 2, 3, 3, 1, 3, [(1, 8), (1, 3)]⟩)) (.N 167 ⟨6, [(1, 5)], 1, 2, 2, 2, 1, 3, [(1, 6)]⟩ (.L 165 ⟨6, [(1, 3)], 1, 2, 2, 2, 1, 3, [(1, 3)]⟩) (.L 168 ⟨6, [(1, 6)], 1, 2, 2, 2, 1, 7, [(1, 7)]⟩))) (.N 176 ⟨6, [(2, 5)], 2, 2, 3, 3, 1, 7, [(1, 8), (1, 5)]⟩ (.N 173 ⟨6, [(2, 2)], 2, 2, 2, 3, 1, 7, [(2, 1)]⟩ (.L 170 ⟨6, [(1, 8)], 1, 2, 3, 3, 1, 7, [(1, 2), (1, 5)]⟩) (.L 174 ⟨6, [(2, 3)], 2, 2, 3, 3, 1, 7, [(1, 8), (1, 2)]⟩)) (.N 178 ⟨6, [(2, 7)], 2, 2, 3, 3, 1, 7, [(1, 8), (1, 8)]⟩ (.L 177 ⟨6, [(2, 6)], 2, 2, 2, 3, 1, 7, [(2, 7)]⟩) (.L 179 ⟨6, [(2, 8)], 2, 2, 3, 4, 1, 7, [(2, 2), (1, 5)]⟩)))) (.N 217 ⟨8, [(1, 1)], 1, 2, 3, 3, 1, 6, [(1, 8), (1, 3)]⟩ (.N 195 ⟨7, [(1, 6)], 1, 2, 3, 2, 0, 8, [(1, 8), (1, 7)]⟩ (.N 192 ⟨7, [(1, 3)], 1, 2, 2, 2, 0, 8, [(2, 3)]⟩ (.L 191 ⟨7, [(1, 2)], 1, 2, 3, 2, 0, 8, [(1, 8), (1, 1)]⟩) (.L 194 ⟨7, [(1, 5)], 1, 2, 2, 2, 0, 8, [(2, 6)]⟩)) (.N 200 ⟨7, [(2, 2)], 2, 2, 3, 3, 0, 8, [(1, 8), (2, 1)]⟩ (.L 196 ⟨7, [(1, 7)], 1, 2, 3, 3, 0, 8, [(2, 1), (1, 5)]⟩) (.L 204 ⟨7, [(2, 6)], 2, 2, 3, 3, 0, 8, [(1, 8), (2, 7)]⟩))) (.N 222 ⟨8, [(1, 6)], 1, 2, 2, 2, 1, 2, [(1, 8)]⟩ (.N 219 ⟨8, [(1, 3)], 1, 2, 2, 2, 1, 6, [(1, 3)]⟩ (.L 218 ⟨8, [(1, 2)], 1, 2, 2, 2, 1, 2, [(1, 2)]⟩) (.L 221 ⟨8, [(1, 5)], 1, 2, 2, 2, 1, 6, [(1, 6)]⟩)) (.N 224 ⟨8, [(1, 8)], 1, 2, 3, 3, 1, 2, [(1, 3), (1, 5)]⟩ (.L 223 ⟨8, [(1, 7)], 1, 2, 3, 3, 1, 6, [(1, 1), (1, 5)]⟩) (.L 227 ⟨8, [(2, 2)], 2, 2, 3, 3, 1, 2, [(1, 5), (1, 1)]⟩)))))) (.N 1623 ⟨2, [(1, 6), (1, 3)], 2, 3, 3, 3, 1, 1, [(1, 3), (1, 3)]⟩ (.N 1523 ⟨2, [(1, 2), (2, 2)], 3, 3, 3, 4, 1, 1, [(1, 1), (2, 1)]⟩ (.N 1490 ⟨2, [(1, 1), (1, 5)], 2, 3, 3, 3, 1, 5, [(1, 3), (1, 5)]⟩ (.N 790 ⟨1, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 8, [(1, 7), (2, 8)]⟩ (.N 786 ⟨1, [(1, 2), (1, 3)], 2, 3, 3, 3, 0, 8, [(1, 7), (2, 2)]⟩ (.N 231 ⟨8, [(2, 6)], 2, 2, 3, 3, 1, 2, [(1, 5), (1, 7)]⟩ (.L 230 ⟨8, [(2, 5)], 2, 2, 3, 3, 1, 2, [(1, 1), (1, 6)]⟩) .E) (.L 788 ⟨1, [(1, 2), (1, 5)], 2, 3, 3, 3, 0, 8, [(1, 7), (2, 5)]⟩)) (.N 923 ⟨1, [(1, 7), (1, 5)], 2, 3, 3, 3, 0, 8, [(1, 3), (2, 6)]⟩ (.L 921 ⟨1, [(1, 7), (1, 3)], 2, 3, 3, 3, 0, 8, [(1, 3), (2, 3)]⟩) (.L 1488 ⟨2, [(1, 1), (1, 3)], 2, 3, 3, 3, 1, 5, [(1, 3), (1, 2)]⟩))) (.N 1515 ⟨2, [(1, 2), (1, 3)], 2, 3, 3, 3, 1, 1, [(1, 5), (1, 2)]⟩ (.N 1492 ⟨2, [(1, 1), (1, 7)], 2, 3, 3, 3, 1, 5, [(1, 3), (1, 8)]⟩ (.L 1491 ⟨2, [(1, 1), (1, 6)], 2, 3, 3, 3, 1, 5, [(1, 7), (1, 6)]⟩) (.L 1514 ⟨2, [(1, 2), (1, 2)], 2, 3, 3, 3, 1, 1, [(1, 1), (1, 1)]⟩)) (.N 1518 ⟨2, [(1, 2), (1, 6)], 2, 3, 3, 3, 1, 1, [(1, 1), (1, 7)]⟩ (.L 1517 ⟨2, [(1, 2), (1, 5)], 2, 3, 3, 3, 1, 1, [(1, 5), (1, 5)]⟩) (.L 1519 ⟨2, [(1, 2), (1, 7)], 2, 3, 3, 3, 1, 1, [(1, 5), (1, 8)]⟩)))) (.N 1554 ⟨2, [(1, 3), (2, 6)], 3, 3, 3, 4, 1, 5, [(1, 2), (2, 7)]⟩ (.N 1544 ⟨2, [(1, 3), (1, 5)], 2, 3, 3, 3, 1, 5, [(1, 6), (1, 5)]⟩ (.N 1541 ⟨2, [(1, 3), (1, 2)], 2, 3, 3, 3, 1, 5, [(1, 2), (1, 1)]⟩ (.L 1527 ⟨2, [(1, 2), (2, 6)], 3, 3, 3, 4, 1, 1, [(1, 1), (2, 7)]⟩) (.L 1542 ⟨2, [(1, 3), (1, 3)], 2, 3, 3, 3, 1, 5, [(1, 6), (1, 2)]⟩)) (.N 1546 ⟨2, [(1, 3), (1, 7)], 2, 3, 3, 3, 1, 5, [(1, 6), (1, 8)]⟩ (.L 1545 ⟨2, [(1, 3), (1, 6)], 2, 3, 3, 3, 1, 5, [(1, 2), (1, 7)]⟩) (.L 1550 ⟨2, [(1, 3), (2, 2)], 3, 3, 3, 4, 1, 5, [(1, 2), (2, 1)]⟩))) (.N 1599 ⟨2, [(1, 5), (1, 6)], 2, 3, 3, 3, 1, 5, [(1, 5), (1, 7)]⟩ (.N 1596 ⟨2, [(1, 5), (1, 3)], 2, 3, 3, 3, 1, 5, [(1, 1), (1, 3)]⟩ (.L 1595 ⟨2, [(1, 5), (1, 2)], 2, 3, 3, 3, 1, 5, [(1, 5), (1, 1)]⟩) (.L 1598 ⟨2, [(1, 5), (1, 5)], 2, 3, 3, 3, 1, 5, [(1, 1), (1, 6)]⟩)) (.N 1608 ⟨2, [(1, 5), (2, 6)], 3, 3, 3, 4, 1, 5, [(1, 5), (2, 7)]⟩ (.L 1604 ⟨2, [(1, 5), (2, 2)], 3, 3, 3, 4, 1, 5, [(1, 5), (2, 1)]⟩) (.L 1622 ⟨2, [(1, 6), (1, 2)], 2, 3, 3, 3, 1, 1, [(1, 7), (1, 1)]⟩))))) (.N 1757 ⟨2, [(2, 2), (1, 2)], 3, 3, 3, 4, 1, 1, [(2, 1), (1, 1)]⟩ (.N 1653 ⟨2, [(1, 7), (1, 6)], 2, 3, 3, 3, 1, 5, [(1, 8), (1, 7)]⟩ (.N 1648 ⟨2, [(1, 7), (1, 1)], 2, 3, 3, 4, 1, 5, [(2, 8), (1, 3)]⟩ (.N 1631 ⟨2, [(1, 6), (2, 2)], 3, 3, 3, 4, 1, 1, [(1, 7), (2, 1)]⟩ (.N 1626 ⟨2, [(1, 6), (1, 6)], 2, 3, 3, 3, 1, 1, [(1, 7), (1, 7)]⟩ (.L 1625 ⟨2, [(1, 6), (1, 5)], 2, 3, 3, 3, 1, 1, [(1, 3), (1, 6)]⟩) .E) (.L 1635 ⟨2, [(1, 6), (2, 6)], 3, 3, 3, 4, 1, 1, [(1, 7), (2, 7)]⟩)) (.N 1650 ⟨2, [(1, 7), (1, 3)], 2, 3, 2, 3, 1, 5, [(2, 3)]⟩ (.L 1649 ⟨2, [(1, 7), (1, 2)], 2, 3, 3, 3, 1, 5, [(1, 8), (1, 1)]⟩) (.L 1652 ⟨2, [(1, 7), (1, 5)], 2, 3, 2, 3, 1, 5, [(2, 6)]⟩))) (.N 1676 ⟨2, [(1, 8), (1, 2)], 2, 3, 3, 3, 1, 1, [(1, 2), (1, 2)]⟩ (.N 1658 ⟨2, [(1, 7), (2, 2)], 3, 3, 3, 4, 1, 5, [(1, 8), (2, 1)]⟩ (.L 1654 ⟨2, [(1, 7), (1, 7)], 2, 3, 3, 4, 1, 5, [(2, 1), (1, 5)]⟩) (.L 1662 ⟨2, [(1, 7), (2, 6)], 3, 3, 3, 4, 1, 5, [(1, 8), (2, 7)]⟩)) (.N 1679 ⟨2, [(1, 8), (1, 5)], 2, 3, 3, 3, 1, 1, [(1, 6), (1, 6)]⟩ (.L 1677 ⟨2, [(1, 8), (1, 3)], 2, 3, 3, 3, 1, 1, [(1, 6), (1, 3)]⟩) (.L 1680 ⟨2, [(1, 8), (1, 6)], 2, 3, 3, 3, 1, 1, [(1, 2), (1, 8)]⟩)))) (.N 1866 ⟨2, [(2, 6), (1, 3)], 3, 3, 3, 4, 1, 1, [(2, 3), (1, 3)]⟩ (.N 1762 ⟨2, [(2, 2), (1, 7)], 3, 3, 3, 4, 1, 1, [(2, 5), (1, 8)]⟩ (.N 1760 ⟨2, [(2, 2), (1, 5)], 3, 3, 3, 4, 1, 1, [(2, 5), (1, 5)]⟩ (.L 1758 ⟨2, [(2, 2), (1, 3)], 3, 3, 3, 4, 1, 1, [(2, 5), (1, 2)]⟩) (.L 1761 ⟨2, [(2, 2), (1, 6)], 3, 3, 3, 4, 1, 1, [(2, 1), (1, 7)]⟩)) (.N 1770 ⟨2, [(2, 2), (2, 6)], 4, 3, 3, 5, 1, 1, [(2, 1), (2, 7)]⟩ (.L 1766 ⟨2, [(2, 2), (2, 2)], 4, 3, 3, 5, 1, 1, [(2, 1), (2, 1)]⟩) (.L 1865 ⟨2, [(2, 6), (1, 2)], 3, 3, 3, 4, 1, 1, [(2, 7), (1, 1)]⟩))) (.N 1878 ⟨2, [(2, 6), (2, 6)], 4, 3, 3, 5, 1, 1, [(2, 7), (2, 7)]⟩ (.N 1869 ⟨2, [(2, 6), (1, 6)], 3, 3, 3, 4, 1, 1, [(2, 7), (1, 7)]⟩ (.L 1868 ⟨2, [(2, 6), (1, 5)], 3, 3, 3, 4, 1, 1, [(2, 3), (1, 6)]⟩) (.L 1874 ⟨2, [(2, 6), (2, 2)], 4, 3, 3, 5, 1, 1, [(2, 7), (2, 1)]⟩)) (.N 1895 ⟨2, [(2, 7), (1, 5)], 3, 3, 3, 4, 1, 1, [(1, 8), (2, 6)]⟩ (.L 1893 ⟨2, [(2, 7), (1, 3)], 3, 3, 3, 4, 1, 1, [(1, 8), (2, 3)]⟩) (.L 1919 ⟨2, [(2, 8), (1, 2)], 3, 3, 3, 4, 1, 1, [(2, 2), (1, 2)]⟩))))))) (.N 5131 ⟨7, [(1, 1), (1, 1)], 2, 3, 3, 4, 0, 8, [(3, 7), (1, 3)]⟩ (.N 4538 ⟨6, [(1, 6), (1, 2)], 2, 3, 3, 3, 1, 7, [(1, 7), (1, 1)]⟩ (.N 4435 ⟨6, [(1, 2), (1, 7)], 2, 3, 3, 3, 1, 7, [(1, 5), (1, 8)]⟩ (.N 4404 ⟨6, [(1, 1), (1, 3)], 2, 3, 2, 3, 1, 3, [(2, 2)]⟩ (.N 3675 ⟨5, [(1, 1), (1, 3)], 2, 3, 3, 3, 0, 8, [(1, 1), (2, 2)]⟩ (.N 2379 ⟨3, [(1, 7), (1, 3)], 2, 3, 3, 3, 0, 8, [(1, 6), (2, 3)]⟩ (.N 1923 ⟨2, [(2, 8), (1, 6)], 3, 3, 3, 4, 1, 1, [(2, 2), (1, 8)]⟩ (.L 1922 ⟨2, [(2, 8), (1, 5)], 3, 3, 3, 4, 1, 1, [(2, 6), (1, 6)]⟩) .E) (.L 2381 ⟨3, [(1, 7), (1, 5)], 2, 3, 3, 3, 0, 8, [(1, 6), (2, 6)]⟩)) (.N 3679 ⟨5, [(1, 1), (1, 7)], 2, 3, 3, 3, 0, 8, [(1, 1), (2, 8)]⟩ (.L 3677 ⟨5, [(1, 1), (1, 5)], 2, 3, 3, 3, 0, 8, [(1, 1), (2, 5)]⟩) (.L 4402 ⟨6, [(1, 1), (1, 1)], 2, 3, 3, 4, 1, 3, [(2, 7), (1, 3)]⟩))) (.N 4430 ⟨6, [(1, 2), (1, 2)], 2, 3, 3, 3, 1, 7, [(1, 1), (1, 1)]⟩ (.N 4407 ⟨6, [(1, 1), (1, 6)], 2, 3, 3, 3, 1, 3, [(1, 8), (1, 6)]⟩ (.L 4406 ⟨6, [(1, 1), (1, 5)], 2, 3, 2, 3, 1, 3, [(2, 5)]⟩) (.L 4408 ⟨6, [(1, 1), (1, 7)], 2, 3, 2, 3, 1, 3, [(2, 8)]⟩)) (.N 4433 ⟨6, [(1, 2), (1, 5)], 2, 3, 3, 3, 1, 7, [(1, 5), (1, 5)]⟩ (.L 4431 ⟨6, [(1, 2), (1, 3)], 2, 3, 3, 3, 1, 7, [(1, 5), (1, 2)]⟩) (.L 4434 ⟨6, [(1, 2), (1, 6)], 2, 3, 3, 3, 1, 7, [(1, 1), (1, 7)]⟩)))) (.N 4466 ⟨6, [(1, 3), (2, 2)], 3, 3, 3, 4, 1, 3, [(1, 3), (2, 1)]⟩ (.N 4458 ⟨6, [(1, 3), (1, 3)], 2, 3, 3, 3, 1, 3, [(1, 7), (1, 2)]⟩ (.N 4443 ⟨6, [(1, 2), (2, 6)], 3, 3, 3, 4, 1, 7, [(1, 1), (2, 7)]⟩ (.L 4439 ⟨6, [(1, 2), (2, 2)], 3, 3, 3, 4, 1, 7, [(1, 1), (2, 1)]⟩) (.L 4457 ⟨6, [(1, 3), (1, 2)], 2, 3, 3, 3, 1, 3, [(1, 3), (1, 1)]⟩)) (.N 4461 ⟨6, [(1, 3), (1, 6)], 2, 3, 3, 3, 1, 3, [(1, 3), (1, 7)]⟩ (.L 4460 ⟨6, [(1, 3), (1, 5)], 2, 3, 3, 3, 1, 3, [(1, 7), (1, 5)]⟩) (.L 4462 ⟨6, [(1, 3), (1, 7)], 2, 3, 3, 3, 1, 3, [(1, 7), (1, 8)]⟩))) (.N 4514 ⟨6, [(1, 5), (1, 5)], 2, 3, 3, 3, 1, 3, [(1, 2), (1, 6)]⟩ (.N 4511 ⟨6, [(1, 5), (1, 2)], 2, 3, 3, 3, 1, 3, [(1, 6), (1, 1)]⟩ (.L 4470 ⟨6, [(1, 3), (2, 6)], 3, 3, 3, 4, 1, 3, [(1, 3), (2, 7)]⟩) (.L 4512 ⟨6, [(1, 5), (1, 3)], 2, 3, 3, 3, 1, 3, [(1, 2), (1, 3)]⟩)) (.N 4520 ⟨6, [(1, 5), (2, 2)], 3, 3, 3, 4, 1, 3, [(1, 6), (2, 1)]⟩ (.L 4515 ⟨6, [(1, 5), (1, 6)], 2, 3, 3, 3, 1, 3, [(1, 6), (1, 7)]⟩) (.L 4524 ⟨6, [(1, 5), (2, 6)], 3, 3, 3, 4, 1, 3, [(1, 6), (2, 7)]⟩))))) (.N 4677 ⟨6, [(2, 2), (1, 6)], 3, 3, 3, 4, 1, 7, [(2, 1), (1, 7)]⟩ (.N 4569 ⟨6, [(1, 7), (1, 6)], 2, 3, 3, 3, 1, 3, [(1, 1), (1, 8)]⟩ (.N 4551 ⟨6, [(1, 6), (2, 6)], 3, 3, 3, 4, 1, 7, [(1, 7), (2, 7)]⟩ (.N 4542 ⟨6, [(1, 6), (1, 6)], 2, 3, 3, 3, 1, 7, [(1, 7), (1, 7)]⟩ (.N 4541 ⟨6, [(1, 6), (1, 5)], 2, 3, 3, 3, 1, 7, [(1, 3), (1, 6)]⟩ (.L 4539 ⟨6, [(1, 6), (1, 3)], 2, 3, 3, 3, 1, 7, [(1, 3), (1, 3)]⟩) .E) (.L 4547 ⟨6, [(1, 6), (2, 2)], 3, 3, 3, 4, 1, 7, [(1, 7), (2, 1)]⟩)) (.N 4566 ⟨6, [(1, 7), (1, 3)], 2, 3, 3, 3, 1, 3, [(1, 5), (1, 3)]⟩ (.L 4565 ⟨6, [(1, 7), (1, 2)], 2, 3, 3, 3, 1, 3, [(1, 1), (1, 2)]⟩) (.L 4568 ⟨6, [(1, 7), (1, 5)], 2, 3, 3, 3, 1, 3, [(1, 5), (1, 6)]⟩))) (.N 4596 ⟨6, [(1, 8), (1, 6)], 2, 3, 3, 3, 1, 7, [(1, 2), (1, 8)]⟩ (.N 4593 ⟨6, [(1, 8), (1, 3)], 2, 3, 3, 3, 1, 7, [(1, 6), (1, 3)]⟩ (.L 4592 ⟨6, [(1, 8), (1, 2)], 2, 3, 3, 3, 1, 7, [(1, 2), (1, 2)]⟩) (.L 4595 ⟨6, [(1, 8), (1, 5)], 2, 3, 3, 3, 1, 7, [(1, 6), (1, 6)]⟩)) (.N 4674 ⟨6, [(2, 2), (1, 3)], 3, 3, 3, 4, 1, 7, [(2, 5), (1, 2)]⟩ (.L 4673 ⟨6, [(2, 2), (1, 2)], 3, 3, 3, 4, 1, 7, [(2, 1), (1, 1)]⟩) (.L 4676 ⟨6, [(2, 2), (1, 5)], 3, 3, 3, 4, 1, 7, [(2, 5), (1, 5)]⟩)))) (.N 4790 ⟨6, [(2, 6), (2, 2)], 4, 3, 3, 5, 1, 7, [(2, 7), (2, 1)]⟩ (.N 4781 ⟨6, [(2, 6), (1, 2)], 3, 3, 3, 4, 1, 7, [(2, 7), (1, 1)]⟩ (.N 4682 ⟨6, [(2, 2), (2, 2)], 4, 3, 3, 5, 1, 7, [(2, 1), (2, 1)]⟩ (.L 4678 ⟨6, [(2, 2), (1, 7)], 3, 3, 3, 4, 1, 7, [(2, 5), (1, 8)]⟩) (.L 4686 ⟨6, [(2, 2), (2, 6)], 4, 3, 3, 5, 1, 7, [(2, 1), (2, 7)]⟩)) (.N 4784 ⟨6, [(2, 6), (1, 5)], 3, 3, 3, 4, 1, 7, [(2, 3), (1, 6)]⟩ (.L 4782 ⟨6, [(2, 6), (1, 3)], 3, 3, 3, 4, 1, 7, [(2, 3), (1, 3)]⟩) (.L 4785 ⟨6, [(2, 6), (1, 6)], 3, 3, 3, 4, 1, 7, [(2, 7), (1, 7)]⟩))) (.N 4835 ⟨6, [(2, 8), (1, 2)], 3, 3, 3, 4, 1, 7, [(2, 2), (1, 2)]⟩ (.N 4809 ⟨6, [(2, 7), (1, 3)], 3, 3, 3, 4, 1, 7, [(1, 8), (2, 3)]⟩ (.L 4794 ⟨6, [(2, 6), (2, 6)], 4, 3, 3, 5, 1, 7, [(2, 7), (2, 7)]⟩) (.L 4811 ⟨6, [(2, 7), (1, 5)], 3, 3, 3, 4, 1, 7, [(1, 8), (2, 6)]⟩)) (.N 4838 ⟨6, [(2, 8), (1, 5)], 3, 3, 3, 4, 1, 7, [(2, 6), (1, 6)]⟩ (.L 4836 ⟨6, [(2, 8), (1, 3)], 3, 3, 3, 4, 1, 7, [(2, 6), (1, 3)]⟩) (.L 4839 ⟨6, [(2, 8), (1, 6)], 3, 3, 3, 4, 1, 7, [(2, 2), (1, 8)]⟩)))))) (.N 5901 ⟨8, [(1, 2), (2, 6)], 3, 3, 3, 4, 1, 2, [(1, 2), (2, 7)]⟩ (.N 5253 ⟨7, [(1, 5), (2, 6)], 3, 3, 3, 4, 0, 8, [(2, 6), (2, 7)]⟩ (.N 5191 ⟨7, [(1, 3), (1, 7)], 2, 3, 3, 3, 0, 8, [(2, 7), (1, 8)]⟩ (.N 5186 ⟨7, [(1, 3), (1, 2)], 2, 3, 3, 3, 0, 8, [(2, 3), (1, 1)]⟩ (.N 5136 ⟨7, [(1, 1), (1, 6)], 2, 3, 3, 3, 0, 8, [(2, 8), (1, 6)]⟩ (.N 5135 ⟨7, [(1, 1), (1, 5)], 2, 3, 2, 3, 0, 8, [(3, 5)]⟩ (.L 5133 ⟨7, [(1, 1), (1, 3)], 2, 3, 2, 3, 0, 8, [(3, 2)]⟩) .E) (.L 5137 ⟨7, [(1, 1), (1, 7)], 2, 3, 2, 3, 0, 8, [(3, 8)]⟩)) (.N 5189 ⟨7, [(1, 3), (1, 5)], 2, 3, 3, 3, 0, 8, [(2, 7), (1, 5)]⟩ (.L 5187 ⟨7, [(1, 3), (1, 3)], 2, 3, 3, 3, 0, 8, [(2, 7), (1, 2)]⟩) (.L 5190 ⟨7, [(1, 3), (1, 6)], 2, 3, 3, 3, 0, 8, [(2, 3), (1, 7)]⟩))) (.N 5241 ⟨7, [(1, 5), (1, 3)], 2, 3, 3, 3, 0, 8, [(2, 2), (1, 3)]⟩ (.N 5199 ⟨7, [(1, 3), (2, 6)], 3, 3, 3, 4, 0, 8, [(2, 3), (2, 7)]⟩ (.L 5195 ⟨7, [(1, 3), (2, 2)], 3, 3, 3, 4, 0, 8, [(2, 3), (2, 1)]⟩) (.L 5240 ⟨7, [(1, 5), (1, 2)], 2, 3, 3, 3, 0, 8, [(2, 6), (1, 1)]⟩)) (.N 5244 ⟨7, [(1, 5), (1, 6)], 2, 3, 3, 3, 0, 8, [(2, 6), (1, 7)]⟩ (.L 5243 ⟨7, [(1, 5), (1, 5)], 2, 3, 3, 3, 0, 8, [(2, 2), (1, 6)]⟩) (.L 5249 ⟨7, [(1, 5), (2, 2)], 3, 3, 3, 4, 0, 8, [(2, 6), (2, 1)]⟩)))) (.N 5865 ⟨8, [(1, 1), (1, 6)], 2, 3, 3, 3, 1, 6, [(1, 8), (1, 6)]⟩ (.N 5298 ⟨7, [(1, 7), (1, 6)], 2, 3, 3, 3, 0, 8, [(2, 1), (1, 8)]⟩ (.N 5295 ⟨7, [(1, 7), (1, 3)], 2, 3, 3, 3, 0, 8, [(2, 5), (1, 3)]⟩ (.L 5294 ⟨7, [(1, 7), (1, 2)], 2, 3, 3, 3, 0, 8, [(2, 1), (1, 2)]⟩) (.L 5297 ⟨7, [(1, 7), (1, 5)], 2, 3, 3, 3, 0, 8, [(2, 5), (1, 6)]⟩)) (.N 5862 ⟨8, [(1, 1), (1, 3)], 2, 3, 2, 3, 1, 6, [(2, 2)]⟩ (.L 5860 ⟨8, [(1, 1), (1, 1)], 2, 3, 3, 4, 1, 6, [(2, 7), (1, 3)]⟩) (.L 5864 ⟨8, [(1, 1), (1, 5)], 2, 3, 2, 3, 1, 6, [(2, 5)]⟩))) (.N 5891 ⟨8, [(1, 2), (1, 5)], 2, 3, 3, 3, 1, 2, [(1, 6), (1, 5)]⟩ (.N 5888 ⟨8, [(1, 2), (1, 2)], 2, 3, 3, 3, 1, 2, [(1, 2), (1, 1)]⟩ (.L 5866 ⟨8, [(1, 1), (1, 7)], 2, 3, 2, 3, 1, 6, [(2, 8)]⟩) (.L 5889 ⟨8, [(1, 2), (1, 3)], 2, 3, 3, 3, 1, 2, [(1, 6), (1, 2)]⟩)) (.N 5893 ⟨8, [(1, 2), (1, 7)], 2, 3, 3, 3, 1, 2, [(1, 6), (1, 8)]⟩ (.L 5892 ⟨8, [(1, 2), (1, 6)], 2, 3, 3, 3, 1, 2, [(1, 2), (1, 7)]⟩) (.L 5897 ⟨8, [(1, 2), (2, 2)], 3, 3, 3, 4, 1, 2, [(1, 2), (2, 1)]⟩))))) (.N 5999 ⟨8, [(1, 6), (1, 5)], 2, 3, 2, 3, 1, 2, [(2, 6)]⟩ (.N 5970 ⟨8, [(1, 5), (1, 3)], 2, 3, 3, 3, 1, 6, [(1, 2), (1, 3)]⟩ (.N 5920 ⟨8, [(1, 3), (1, 7)], 2, 3, 3, 3, 1, 6, [(1, 7), (1, 8)]⟩ (.N 5918 ⟨8, [(1, 3), (1, 5)], 2, 3, 3, 3, 1, 6, [(1, 7), (1, 5)]⟩ (.N 5916 ⟨8, [(1, 3), (1, 3)], 2, 3, 3, 3, 1, 6, [(1, 7), (1, 2)]⟩ (.L 5915 ⟨8, [(1, 3), (1, 2)], 2, 3, 3, 3, 1, 6, [(1, 3), (1, 1)]⟩) .E) (.L 5919 ⟨8, [(1, 3), (1, 6)], 2, 3, 3, 3, 1, 6, [(1, 3), (1, 7)]⟩)) (.N 5928 ⟨8, [(1, 3), (2, 6)], 3, 3, 3, 4, 1, 6, [(1, 3), (2, 7)]⟩ (.L 5924 ⟨8, [(1, 3), (2, 2)], 3, 3, 3, 4, 1, 6, [(1, 3), (2, 1)]⟩) (.L 5969 ⟨8, [(1, 5), (1, 2)], 2, 3, 3, 3, 1, 6, [(1, 6), (1, 1)]⟩))) (.N 5982 ⟨8, [(1, 5), (2, 6)], 3, 3, 3, 4, 1, 6, [(1, 6), (2, 7)]⟩ (.N 5973 ⟨8, [(1, 5), (1, 6)], 2, 3, 3, 3, 1, 6, [(1, 6), (1, 7)]⟩ (.L 5972 ⟨8, [(1, 5), (1, 5)], 2, 3, 3, 3, 1, 6, [(1, 2), (1, 6)]⟩) (.L 5978 ⟨8, [(1, 5), (2, 2)], 3, 3, 3, 4, 1, 6, [(1, 6), (2, 1)]⟩)) (.N 5996 ⟨8, [(1, 6), (1, 2)], 2, 3, 3, 3, 1, 2, [(1, 8), (1, 1)]⟩ (.L 5995 ⟨8, [(1, 6), (1, 1)], 2, 3, 3, 4, 1, 2, [(2, 8), (1, 3)]⟩) (.L 5997 ⟨8, [(1, 6), (1, 3)], 2, 3, 2, 3, 1, 2, [(2, 3)]⟩)))) (.N 6027 ⟨8, [(1, 7), (1, 6)], 2, 3, 3, 3, 1, 6, [(1, 1), (1, 8)]⟩ (.N 6009 ⟨8, [(1, 6), (2, 6)], 3, 3, 3, 4, 1, 2, [(1, 8), (2, 7)]⟩ (.N 6001 ⟨8, [(1, 6), (1, 7)], 2, 3, 3, 4, 1, 2, [(2, 1), (1, 5)]⟩ (.L 6000 ⟨8, [(1, 6), (1, 6)], 2, 3, 3, 3, 1, 2, [(1, 8), (1, 7)]⟩) (.L 6005 ⟨8, [(1, 6), (2, 2)], 3, 3, 3, 4, 1, 2, [(1, 8), (2, 1)]⟩)) (.N 6024 ⟨8, [(1, 7), (1, 3)], 2, 3, 3, 3, 1, 6, [(1, 5), (1, 3)]⟩ (.L 6023 ⟨8, [(1, 7), (1, 2)], 2, 3, 3, 3, 1, 6, [(1, 1), (1, 2)]⟩) (.L 6026 ⟨8, [(1, 7), (1, 5)], 2, 3, 3, 3, 1, 6, [(1, 5), (1, 6)]⟩))) (.N 6054 ⟨8, [(1, 8), (1, 6)], 2, 3, 3, 3, 1, 2, [(1, 3), (1, 8)]⟩ (.N 6051 ⟨8, [(1, 8), (1, 3)], 2, 3, 3, 3, 1, 2, [(1, 7), (1, 3)]⟩ (.L 6050 ⟨8, [(1, 8), (1, 2)], 2, 3, 3, 3, 1, 2, [(1, 3), (1, 2)]⟩) (.L 6053 ⟨8, [(1, 8), (1, 5)], 2, 3, 3, 3, 1, 2, [(1, 7), (1, 6)]⟩)) (.N 6107 ⟨8, [(2, 1), (1, 5)], 3, 3, 3, 4, 1, 2, [(1, 1), (2, 5)]⟩ (.L 6105 ⟨8, [(2, 1), (1, 3)], 3, 3, 3, 4, 1, 2, [(1, 1), (2, 2)]⟩) (.L 6109 ⟨8, [(2, 1), (1, 7)], 3, 3, 3, 4, 1, 2, [(1, 1), (2, 8)]⟩))))))))

private def s8UpTop1 : SBUpBst :=
  (.N 1895 ⟨2, [(2, 7), (1, 5)], 3, 3, 3, 4, 1, 1, [(1, 8), (2, 6)]⟩ (.N 223 ⟨8, [(1, 7)], 1, 2, 3, 3, 1, 6, [(1, 1), (1, 5)]⟩ (.N 96 ⟨3, [(2, 6)], 2, 2, 3, 3, 0, 8, [(1, 2), (2, 7)]⟩ (.N 61 ⟨2, [(1, 7)], 1, 2, 2, 2, 1, 5, [(1, 8)]⟩ (.N 32 ⟨1, [(1, 5)], 1, 2, 3, 2, 0, 8, [(1, 3), (1, 5)]⟩ (.N 7 ⟨7, [], 0, 1, 2, 1, 0, 8, [(1, 8)]⟩ (.N 6 ⟨6, [], 0, 1, 1, 1, 1, 7, []⟩ (.L 5 ⟨5, [], 0, 1, 2, 1, 0, 8, [(1, 5)]⟩) .E) (.L 8 ⟨8, [], 0, 1, 2, 2, 1, 2, [(1, 5)]⟩)) (.N 59 ⟨2, [(1, 5)], 1, 2, 2, 2, 1, 5, [(1, 5)]⟩ (.N 34 ⟨1, [(1, 7)], 1, 2, 3, 2, 0, 8, [(1, 3), (1, 8)]⟩ (.L 33 ⟨1, [(1, 6)], 1, 2, 3, 2, 0, 8, [(1, 7), (1, 6)]⟩) .E) (.L 60 ⟨2, [(1, 6)], 1, 2, 2, 2, 1, 1, [(1, 7)]⟩))) (.N 71 ⟨2, [(2, 8)], 2, 2, 3, 4, 1, 1, [(2, 2), (1, 5)]⟩ (.N 69 ⟨2, [(2, 6)], 2, 2, 2, 3, 1, 1, [(2, 7)]⟩ (.N 68 ⟨2, [(2, 5)], 2, 2, 3, 3, 1, 1, [(1, 8), (1, 5)]⟩ (.L 62 ⟨2, [(1, 8)], 1, 2, 3, 3, 1, 1, [(1, 2), (1, 5)]⟩) .E) (.L 70 ⟨2, [(2, 7)], 2, 2, 3, 3, 1, 1, [(1, 8), (1, 8)]⟩)) (.N 87 ⟨3, [(1, 6)], 1, 2, 3, 2, 0, 8, [(1, 2), (1, 7)]⟩ (.L 86 ⟨3, [(1, 5)], 1, 2, 3, 2, 0, 8, [(1, 6), (1, 5)]⟩) (.L 88 ⟨3, [(1, 7)], 1, 2, 3, 2, 0, 8, [(1, 6), (1, 8)]⟩)))) (.N 177 ⟨6, [(2, 6)], 2, 2, 2, 3, 1, 7, [(2, 7)]⟩ (.N 168 ⟨6, [(1, 6)], 1, 2, 2, 2, 1, 7, [(1, 7)]⟩ (.N 150 ⟨5, [(2, 6)], 2, 2, 3, 3, 0, 8, [(1, 5), (2, 7)]⟩ (.N 141 ⟨5, [(1, 6)], 1, 2, 3, 2, 0, 8, [(1, 5), (1, 7)]⟩ (.L 140 ⟨5, [(1, 5)], 1, 2, 3, 2, 0, 8, [(1, 1), (1, 6)]⟩) .E) (.L 167 ⟨6, [(1, 5)], 1, 2, 2, 2, 1, 3, [(1, 6)]⟩)) (.N 170 ⟨6, [(1, 8)], 1, 2, 3, 3, 1, 7, [(1, 2), (1, 5)]⟩ (.L 169 ⟨6, [(1, 7)], 1, 2, 3, 3, 1, 3, [(1, 1), (1, 5)]⟩) (.L 176 ⟨6, [(2, 5)], 2, 2, 3, 3, 1, 7, [(1, 8), (1, 5)]⟩))) (.N 196 ⟨7, [(1, 7)], 1, 2, 3, 3, 0, 8, [(2, 1), (1, 5)]⟩ (.N 194 ⟨7, [(1, 5)], 1, 2, 2, 2, 0, 8, [(2, 6)]⟩ (.N 179 ⟨6, [(2, 8)], 2, 2, 3, 4, 1, 7, [(2, 2), (1, 5)]⟩ (.L 178 ⟨6, [(2, 7)], 2, 2, 3, 3, 1, 7, [(1, 8), (1, 8)]⟩) .E) (.L 195 ⟨7, [(1, 6)], 1, 2, 3, 2, 0, 8, [(1, 8), (1, 7)]⟩)) (.N 221 ⟨8, [(1, 5)], 1, 2, 2, 2, 1, 6, [(1, 6)]⟩ (.L 204 ⟨7, [(2, 6)], 2, 2, 3, 3, 0, 8, [(1, 8), (2, 7)]⟩) (.L 222 ⟨8, [(1, 6)], 1, 2, 2, 2, 1, 2, [(1, 8)]⟩))))) (.N 1599 ⟨2, [(1, 5), (1, 6)], 2, 3, 3, 3, 1, 5, [(1, 5), (1, 7)]⟩ (.N 1517 ⟨2, [(1, 2), (1, 5)], 2, 3, 3, 3, 1, 1, [(1, 5), (1, 5)]⟩ (.N 790 ⟨1, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 8, [(1, 7), (2, 8)]⟩ (.N 231 ⟨8, [(2, 6)], 2, 2, 3, 3, 1, 2, [(1, 5), (1, 7)]⟩ (.N 230 ⟨8, [(2, 5)], 2, 2, 3, 3, 1, 2, [(1, 1), (1, 6)]⟩ (.L 224 ⟨8, [(1, 8)], 1, 2, 3, 3, 1, 2, [(1, 3), (1, 5)]⟩) .E) (.L 788 ⟨1, [(1, 2), (1, 5)], 2, 3, 3, 3, 0, 8, [(1, 7), (2, 5)]⟩)) (.N 1491 ⟨2, [(1, 1), (1, 6)], 2, 3, 3, 3, 1, 5, [(1, 7), (1, 6)]⟩ (.N 1490 ⟨2, [(1, 1), (1, 5)], 2, 3, 3, 3, 1, 5, [(1, 3), (1, 5)]⟩ (.L 923 ⟨1, [(1, 7), (1, 5)], 2, 3, 3, 3, 0, 8, [(1, 3), (2, 6)]⟩) .E) (.L 1492 ⟨2, [(1, 1), (1, 7)], 2, 3, 3, 3, 1, 5, [(1, 3), (1, 8)]⟩))) (.N 1545 ⟨2, [(1, 3), (1, 6)], 2, 3, 3, 3, 1, 5, [(1, 2), (1, 7)]⟩ (.N 1527 ⟨2, [(1, 2), (2, 6)], 3, 3, 3, 4, 1, 1, [(1, 1), (2, 7)]⟩ (.N 1519 ⟨2, [(1, 2), (1, 7)], 2, 3, 3, 3, 1, 1, [(1, 5), (1, 8)]⟩ (.L 1518 ⟨2, [(1, 2), (1, 6)], 2, 3, 3, 3, 1, 1, [(1, 1), (1, 7)]⟩) .E) (.L 1544 ⟨2, [(1, 3), (1, 5)], 2, 3, 3, 3, 1, 5, [(1, 6), (1, 5)]⟩)) (.N 1554 ⟨2, [(1, 3), (2, 6)], 3, 3, 3, 4, 1, 5, [(1, 2), (2, 7)]⟩ (.L 1546 ⟨2, [(1, 3), (1, 7)], 2, 3, 3, 3, 1, 5, [(1, 6), (1, 8)]⟩) (.L 1598 ⟨2, [(1, 5), (1, 5)], 2, 3, 3, 3, 1, 5, [(1, 1), (1, 6)]⟩)))) (.N 1679 ⟨2, [(1, 8), (1, 5)], 2, 3, 3, 3, 1, 1, [(1, 6), (1, 6)]⟩ (.N 1652 ⟨2, [(1, 7), (1, 5)], 2, 3, 2, 3, 1, 5, [(2, 6)]⟩ (.N 1626 ⟨2, [(1, 6), (1, 6)], 2, 3, 3, 3, 1, 1, [(1, 7), (1, 7)]⟩ (.N 1625 ⟨2, [(1, 6), (1, 5)], 2, 3, 3, 3, 1, 1, [(1, 3), (1, 6)]⟩ (.L 1608 ⟨2, [(1, 5), (2, 6)], 3, 3, 3, 4, 1, 5, [(1, 5), (2, 7)]⟩) .E) (.L 1635 ⟨2, [(1, 6), (2, 6)], 3, 3, 3, 4, 1, 1, [(1, 7), (2, 7)]⟩)) (.N 1654 ⟨2, [(1, 7), (1, 7)], 2, 3, 3, 4, 1, 5, [(2, 1), (1, 5)]⟩ (.L 1653 ⟨2, [(1, 7), (1, 6)], 2, 3, 3, 3, 1, 5, [(1, 8), (1, 7)]⟩) (.L 1662 ⟨2, [(1, 7), (2, 6)], 3, 3, 3, 4, 1, 5, [(1, 8), (2, 7)]⟩))) (.N 1770 ⟨2, [(2, 2), (2, 6)], 4, 3, 3, 5, 1, 1, [(2, 1), (2, 7)]⟩ (.N 1761 ⟨2, [(2, 2), (1, 6)], 3, 3, 3, 4, 1, 1, [(2, 1), (1, 7)]⟩ (.N 1760 ⟨2, [(2, 2), (1, 5)], 3, 3, 3, 4, 1, 1, [(2, 5), (1, 5)]⟩ (.L 1680 ⟨2, [(1, 8), (1, 6)], 2, 3, 3, 3, 1, 1, [(1, 2), (1, 8)]⟩) .E) (.L 1762 ⟨2, [(2, 2), (1, 7)], 3, 3, 3, 4, 1, 1, [(2, 5), (1, 8)]⟩)) (.N 1869 ⟨2, [(2, 6), (1, 6)], 3, 3, 3, 4, 1, 1, [(2, 7), (1, 7)]⟩ (.L 1868 ⟨2, [(2, 6), (1, 5)], 3, 3, 3, 4, 1, 1, [(2, 3), (1, 6)]⟩) (.L 1878 ⟨2, [(2, 6), (2, 6)], 4, 3, 3, 5, 1, 1, [(2, 7), (2, 7)]⟩)))))) (.N 5135 ⟨7, [(1, 1), (1, 5)], 2, 3, 2, 3, 0, 8, [(3, 5)]⟩ (.N 4524 ⟨6, [(1, 5), (2, 6)], 3, 3, 3, 4, 1, 3, [(1, 6), (2, 7)]⟩ (.N 4434 ⟨6, [(1, 2), (1, 6)], 2, 3, 3, 3, 1, 7, [(1, 1), (1, 7)]⟩ (.N 3679 ⟨5, [(1, 1), (1, 7)], 2, 3, 3, 3, 0, 8, [(1, 1), (2, 8)]⟩ (.N 2381 ⟨3, [(1, 7), (1, 5)], 2, 3, 3, 3, 0, 8, [(1, 6), (2, 6)]⟩ (.N 1923 ⟨2, [(2, 8), (1, 6)], 3, 3, 3, 4, 1, 1, [(2, 2), (1, 8)]⟩ (.L 1922 ⟨2, [(2, 8), (1, 5)], 3, 3, 3, 4, 1, 1, [(2, 6), (1, 6)]⟩) .E) (.L 3677 ⟨5, [(1, 1), (1, 5)], 2, 3, 3, 3, 0, 8, [(1, 1), (2, 5)]⟩)) (.N 4408 ⟨6, [(1, 1), (1, 7)], 2, 3, 2, 3, 1, 3, [(2, 8)]⟩ (.N 4407 ⟨6, [(1, 1), (1, 6)], 2, 3, 3, 3, 1, 3, [(1, 8), (1, 6)]⟩ (.L 4406 ⟨6, [(1, 1), (1, 5)], 2, 3, 2, 3, 1, 3, [(2, 5)]⟩) .E) (.L 4433 ⟨6, [(1, 2), (1, 5)], 2, 3, 3, 3, 1, 7, [(1, 5), (1, 5)]⟩))) (.N 4462 ⟨6, [(1, 3), (1, 7)], 2, 3, 3, 3, 1, 3, [(1, 7), (1, 8)]⟩ (.N 4460 ⟨6, [(1, 3), (1, 5)], 2, 3, 3, 3, 1, 3, [(1, 7), (1, 5)]⟩ (.N 4443 ⟨6, [(1, 2), (2, 6)], 3, 3, 3, 4, 1, 7, [(1, 1), (2, 7)]⟩ (.L 4435 ⟨6, [(1, 2), (1, 7)], 2, 3, 3, 3, 1, 7, [(1, 5), (1, 8)]⟩) .E) (.L 4461 ⟨6, [(1, 3), (1, 6)], 2, 3, 3, 3, 1, 3, [(1, 3), (1, 7)]⟩)) (.N 4514 ⟨6, [(1, 5), (1, 5)], 2, 3, 3, 3, 1, 3, [(1, 2), (1, 6)]⟩ (.L 4470 ⟨6, [(1, 3), (2, 6)], 3, 3, 3, 4, 1, 3, [(1, 3), (2, 7)]⟩) (.L 4515 ⟨6, [(1, 5), (1, 6)], 2, 3, 3, 3, 1, 3, [(1, 6), (1, 7)]⟩)))) (.N 4677 ⟨6, [(2, 2), (1, 6)], 3, 3, 3, 4, 1, 7, [(2, 1), (1, 7)]⟩ (.N 4569 ⟨6, [(1, 7), (1, 6)], 2, 3, 3, 3, 1, 3, [(1, 1), (1, 8)]⟩ (.N 4551 ⟨6, [(1, 6), (2, 6)], 3, 3, 3, 4, 1, 7, [(1, 7), (2, 7)]⟩ (.N 4542 ⟨6, [(1, 6), (1, 6)], 2, 3, 3, 3, 1, 7, [(1, 7), (1, 7)]⟩ (.L 4541 ⟨6, [(1, 6), (1, 5)], 2, 3, 3, 3, 1, 7, [(1, 3), (1, 6)]⟩) .E) (.L 4568 ⟨6, [(1, 7), (1, 5)], 2, 3, 3, 3, 1, 3, [(1, 5), (1, 6)]⟩)) (.N 4596 ⟨6, [(1, 8), (1, 6)], 2, 3, 3, 3, 1, 7, [(1, 2), (1, 8)]⟩ (.L 4595 ⟨6, [(1, 8), (1, 5)], 2, 3, 3, 3, 1, 7, [(1, 6), (1, 6)]⟩) (.L 4676 ⟨6, [(2, 2), (1, 5)], 3, 3, 3, 4, 1, 7, [(2, 5), (1, 5)]⟩))) (.N 4794 ⟨6, [(2, 6), (2, 6)], 4, 3, 3, 5, 1, 7, [(2, 7), (2, 7)]⟩ (.N 4784 ⟨6, [(2, 6), (1, 5)], 3, 3, 3, 4, 1, 7, [(2, 3), (1, 6)]⟩ (.N 4686 ⟨6, [(2, 2), (2, 6)], 4, 3, 3, 5, 1, 7, [(2, 1), (2, 7)]⟩ (.L 4678 ⟨6, [(2, 2), (1, 7)], 3, 3, 3, 4, 1, 7, [(2, 5), (1, 8)]⟩) .E) (.L 4785 ⟨6, [(2, 6), (1, 6)], 3, 3, 3, 4, 1, 7, [(2, 7), (1, 7)]⟩)) (.N 4838 ⟨6, [(2, 8), (1, 5)], 3, 3, 3, 4, 1, 7, [(2, 6), (1, 6)]⟩ (.L 4811 ⟨6, [(2, 7), (1, 5)], 3, 3, 3, 4, 1, 7, [(1, 8), (2, 6)]⟩) (.L 4839 ⟨6, [(2, 8), (1, 6)], 3, 3, 3, 4, 1, 7, [(2, 2), (1, 8)]⟩))))) (.N 5901 ⟨8, [(1, 2), (2, 6)], 3, 3, 3, 4, 1, 2, [(1, 2), (2, 7)]⟩ (.N 5253 ⟨7, [(1, 5), (2, 6)], 3, 3, 3, 4, 0, 8, [(2, 6), (2, 7)]⟩ (.N 5191 ⟨7, [(1, 3), (1, 7)], 2, 3, 3, 3, 0, 8, [(2, 7), (1, 8)]⟩ (.N 5189 ⟨7, [(1, 3), (1, 5)], 2, 3, 3, 3, 0, 8, [(2, 7), (1, 5)]⟩ (.N 5137 ⟨7, [(1, 1), (1, 7)], 2, 3, 2, 3, 0, 8, [(3, 8)]⟩ (.L 5136 ⟨7, [(1, 1), (1, 6)], 2, 3, 3, 3, 0, 8, [(2, 8), (1, 6)]⟩) .E) (.L 5190 ⟨7, [(1, 3), (1, 6)], 2, 3, 3, 3, 0, 8, [(2, 3), (1, 7)]⟩)) (.N 5243 ⟨7, [(1, 5), (1, 5)], 2, 3, 3, 3, 0, 8, [(2, 2), (1, 6)]⟩ (.L 5199 ⟨7, [(1, 3), (2, 6)], 3, 3, 3, 4, 0, 8, [(2, 3), (2, 7)]⟩) (.L 5244 ⟨7, [(1, 5), (1, 6)], 2, 3, 3, 3, 0, 8, [(2, 6), (1, 7)]⟩))) (.N 5866 ⟨8, [(1, 1), (1, 7)], 2, 3, 2, 3, 1, 6, [(2, 8)]⟩ (.N 5864 ⟨8, [(1, 1), (1, 5)], 2, 3, 2, 3, 1, 6, [(2, 5)]⟩ (.N 5298 ⟨7, [(1, 7), (1, 6)], 2, 3, 3, 3, 0, 8, [(2, 1), (1, 8)]⟩ (.L 5297 ⟨7, [(1, 7), (1, 5)], 2, 3, 3, 3, 0, 8, [(2, 5), (1, 6)]⟩) .E) (.L 5865 ⟨8, [(1, 1), (1, 6)], 2, 3, 3, 3, 1, 6, [(1, 8), (1, 6)]⟩)) (.N 5892 ⟨8, [(1, 2), (1, 6)], 2, 3, 3, 3, 1, 2, [(1, 2), (1, 7)]⟩ (.L 5891 ⟨8, [(1, 2), (1, 5)], 2, 3, 3, 3, 1, 2, [(1, 6), (1, 5)]⟩) (.L 5893 ⟨8, [(1, 2), (1, 7)], 2, 3, 3, 3, 1, 2, [(1, 6), (1, 8)]⟩)))) (.N 6000 ⟨8, [(1, 6), (1, 6)], 2, 3, 3, 3, 1, 2, [(1, 8), (1, 7)]⟩ (.N 5972 ⟨8, [(1, 5), (1, 5)], 2, 3, 3, 3, 1, 6, [(1, 2), (1, 6)]⟩ (.N 5920 ⟨8, [(1, 3), (1, 7)], 2, 3, 3, 3, 1, 6, [(1, 7), (1, 8)]⟩ (.N 5919 ⟨8, [(1, 3), (1, 6)], 2, 3, 3, 3, 1, 6, [(1, 3), (1, 7)]⟩ (.L 5918 ⟨8, [(1, 3), (1, 5)], 2, 3, 3, 3, 1, 6, [(1, 7), (1, 5)]⟩) .E) (.L 5928 ⟨8, [(1, 3), (2, 6)], 3, 3, 3, 4, 1, 6, [(1, 3), (2, 7)]⟩)) (.N 5982 ⟨8, [(1, 5), (2, 6)], 3, 3, 3, 4, 1, 6, [(1, 6), (2, 7)]⟩ (.L 5973 ⟨8, [(1, 5), (1, 6)], 2, 3, 3, 3, 1, 6, [(1, 6), (1, 7)]⟩) (.L 5999 ⟨8, [(1, 6), (1, 5)], 2, 3, 2, 3, 1, 2, [(2, 6)]⟩))) (.N 6053 ⟨8, [(1, 8), (1, 5)], 2, 3, 3, 3, 1, 2, [(1, 7), (1, 6)]⟩ (.N 6026 ⟨8, [(1, 7), (1, 5)], 2, 3, 3, 3, 1, 6, [(1, 5), (1, 6)]⟩ (.N 6009 ⟨8, [(1, 6), (2, 6)], 3, 3, 3, 4, 1, 2, [(1, 8), (2, 7)]⟩ (.L 6001 ⟨8, [(1, 6), (1, 7)], 2, 3, 3, 4, 1, 2, [(2, 1), (1, 5)]⟩) .E) (.L 6027 ⟨8, [(1, 7), (1, 6)], 2, 3, 3, 3, 1, 6, [(1, 1), (1, 8)]⟩)) (.N 6107 ⟨8, [(2, 1), (1, 5)], 3, 3, 3, 4, 1, 2, [(1, 1), (2, 5)]⟩ (.L 6054 ⟨8, [(1, 8), (1, 6)], 2, 3, 3, 3, 1, 2, [(1, 3), (1, 8)]⟩) (.L 6109 ⟨8, [(2, 1), (1, 7)], 3, 3, 3, 4, 1, 2, [(1, 1), (2, 8)]⟩)))))))

private def s8UpReg2 : SBUpBst :=
  (.N 2248 ⟨3, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 6, [(1, 7), (2, 6)]⟩ (.N 224 ⟨8, [(1, 8)], 1, 2, 2, 2, 1, 7, [(1, 7)]⟩ (.N 98 ⟨3, [(2, 8)], 2, 2, 3, 3, 0, 6, [(1, 3), (2, 7)]⟩ (.N 55 ⟨2, [(1, 1)], 1, 2, 3, 2, 0, 8, [(1, 8), (1, 1)]⟩ (.N 28 ⟨1, [(1, 1)], 1, 2, 3, 2, 0, 2, [(1, 8), (1, 1)]⟩ (.N 5 ⟨5, [], 0, 1, 2, 1, 0, 2, [(1, 5)]⟩ (.N 2 ⟨2, [], 0, 1, 2, 1, 0, 8, [(1, 2)]⟩ (.L 1 ⟨1, [], 0, 1, 2, 1, 0, 2, [(1, 2)]⟩) (.L 3 ⟨3, [], 0, 1, 2, 1, 0, 6, [(1, 3)]⟩)) (.N 7 ⟨7, [], 0, 1, 2, 1, 0, 6, [(1, 6)]⟩ (.L 6 ⟨6, [], 0, 1, 2, 1, 0, 8, [(1, 5)]⟩) (.L 8 ⟨8, [], 0, 1, 1, 1, 1, 7, []⟩))) (.N 33 ⟨1, [(1, 6)], 1, 2, 3, 2, 0, 2, [(1, 6), (1, 5)]⟩ (.N 30 ⟨1, [(1, 3)], 1, 2, 2, 2, 0, 2, [(2, 3)]⟩ (.L 29 ⟨1, [(1, 2)], 1, 2, 3, 2, 0, 2, [(1, 6), (1, 2)]⟩) (.L 32 ⟨1, [(1, 5)], 1, 2, 2, 1, 0, 2, [(1, 8)]⟩)) (.N 35 ⟨1, [(1, 8)], 1, 2, 3, 2, 0, 2, [(1, 2), (1, 7)]⟩ (.L 34 ⟨1, [(1, 7)], 1, 2, 2, 2, 0, 2, [(2, 6)]⟩) (.L 44 ⟨1, [(2, 8)], 2, 2, 3, 3, 0, 2, [(1, 2), (2, 7)]⟩)))) (.N 82 ⟨3, [(1, 1)], 1, 2, 3, 2, 0, 6, [(1, 1), (1, 2)]⟩ (.N 60 ⟨2, [(1, 6)], 1, 2, 3, 2, 0, 8, [(1, 6), (1, 5)]⟩ (.N 57 ⟨2, [(1, 3)], 1, 2, 2, 2, 0, 8, [(2, 3)]⟩ (.L 56 ⟨2, [(1, 2)], 1, 2, 3, 2, 0, 8, [(1, 6), (1, 2)]⟩) (.L 59 ⟨2, [(1, 5)], 1, 2, 2, 1, 0, 8, [(1, 8)]⟩)) (.N 62 ⟨2, [(1, 8)], 1, 2, 3, 2, 0, 8, [(1, 2), (1, 7)]⟩ (.L 61 ⟨2, [(1, 7)], 1, 2, 2, 2, 0, 8, [(2, 6)]⟩) (.L 71 ⟨2, [(2, 8)], 2, 2, 3, 3, 0, 8, [(1, 2), (2, 7)]⟩))) (.N 87 ⟨3, [(1, 6)], 1, 2, 3, 2, 0, 6, [(1, 7), (1, 5)]⟩ (.N 84 ⟨3, [(1, 3)], 1, 2, 3, 2, 0, 6, [(1, 5), (1, 3)]⟩ (.L 83 ⟨3, [(1, 2)], 1, 2, 3, 2, 0, 6, [(1, 7), (1, 2)]⟩) (.L 86 ⟨3, [(1, 5)], 1, 2, 3, 2, 0, 6, [(1, 1), (1, 5)]⟩)) (.N 89 ⟨3, [(1, 8)], 1, 2, 3, 2, 0, 6, [(1, 3), (1, 7)]⟩ (.L 88 ⟨3, [(1, 7)], 1, 2, 3, 2, 0, 6, [(1, 5), (1, 6)]⟩) .E)))) (.N 179 ⟨6, [(2, 8)], 2, 2, 3, 3, 0, 8, [(1, 5), (2, 7)]⟩ (.N 152 ⟨5, [(2, 8)], 2, 2, 3, 3, 0, 2, [(1, 5), (2, 7)]⟩ (.N 140 ⟨5, [(1, 5)], 1, 2, 3, 2, 0, 2, [(1, 3), (1, 5)]⟩ (.N 137 ⟨5, [(1, 2)], 1, 2, 3, 2, 0, 2, [(1, 1), (1, 3)]⟩ (.L 136 ⟨5, [(1, 1)], 1, 2, 3, 2, 0, 2, [(1, 3), (1, 2)]⟩) (.L 138 ⟨5, [(1, 3)], 1, 2, 3, 2, 0, 2, [(1, 7), (1, 3)]⟩)) (.N 142 ⟨5, [(1, 7)], 1, 2, 3, 2, 0, 2, [(1, 7), (1, 6)]⟩ (.L 141 ⟨5, [(1, 6)], 1, 2, 3, 2, 0, 2, [(1, 1), (1, 6)]⟩) (.L 143 ⟨5, [(1, 8)], 1, 2, 3, 2, 0, 2, [(1, 5), (1, 7)]⟩))) (.N 167 ⟨6, [(1, 5)], 1, 2, 3, 2, 0, 8, [(1, 3), (1, 5)]⟩ (.N 164 ⟨6, [(1, 2)], 1, 2, 3, 2, 0, 8, [(1, 1), (1, 3)]⟩ (.L 163 ⟨6, [(1, 1)], 1, 2, 3, 2, 0, 8, [(1, 3), (1, 2)]⟩) (.L 165 ⟨6, [(1, 3)], 1, 2, 3, 2, 0, 8, [(1, 7), (1, 3)]⟩)) (.N 169 ⟨6, [(1, 7)], 1, 2, 3, 2, 0, 8, [(1, 7), (1, 6)]⟩ (.L 168 ⟨6, [(1, 6)], 1, 2, 3, 2, 0, 8, [(1, 1), (1, 6)]⟩) (.L 170 ⟨6, [(1, 8)], 1, 2, 3, 2, 0, 8, [(1, 5), (1, 7)]⟩)))) (.N 206 ⟨7, [(2, 8)], 2, 2, 3, 3, 0, 6, [(1, 6), (2, 7)]⟩ (.N 194 ⟨7, [(1, 5)], 1, 2, 2, 2, 0, 6, [(2, 5)]⟩ (.N 191 ⟨7, [(1, 2)], 1, 2, 3, 2, 0, 6, [(1, 2), (1, 3)]⟩ (.L 190 ⟨7, [(1, 1)], 1, 2, 2, 2, 0, 6, [(2, 2)]⟩) (.L 192 ⟨7, [(1, 3)], 1, 2, 3, 2, 0, 6, [(1, 8), (1, 3)]⟩)) (.N 196 ⟨7, [(1, 7)], 1, 2, 3, 2, 0, 6, [(1, 8), (1, 6)]⟩ (.L 195 ⟨7, [(1, 6)], 1, 2, 3, 2, 0, 6, [(1, 2), (1, 6)]⟩) (.L 197 ⟨7, [(1, 8)], 1, 2, 3, 2, 0, 6, [(1, 6), (1, 7)]⟩))) (.N 221 ⟨8, [(1, 5)], 1, 2, 2, 2, 1, 5, [(1, 5)]⟩ (.N 218 ⟨8, [(1, 2)], 1, 2, 2, 2, 1, 3, [(1, 3)]⟩ (.L 217 ⟨8, [(1, 1)], 1, 2, 2, 2, 1, 5, [(1, 2)]⟩) (.L 219 ⟨8, [(1, 3)], 1, 2, 1, 1, 1, 1, []⟩)) (.N 223 ⟨8, [(1, 7)], 1, 2, 2, 2, 1, 1, [(1, 7)]⟩ (.L 222 ⟨8, [(1, 6)], 1, 2, 2, 2, 1, 3, [(1, 6)]⟩) .E))))) (.N 1191 ⟨1, [(2, 8), (1, 3)], 3, 3, 3, 3, 0, 2, [(1, 2), (2, 1)]⟩ (.N 816 ⟨1, [(1, 3), (1, 6)], 2, 3, 3, 3, 0, 2, [(2, 7), (1, 5)]⟩ (.N 761 ⟨1, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 2, [(1, 8), (1, 7)]⟩ (.N 230 ⟨8, [(2, 5)], 2, 2, 3, 3, 1, 7, [(1, 2), (1, 5)]⟩ (.N 227 ⟨8, [(2, 2)], 2, 2, 3, 3, 1, 7, [(1, 8), (1, 2)]⟩ (.L 226 ⟨8, [(2, 1)], 2, 2, 3, 3, 1, 7, [(1, 2), (1, 2)]⟩) (.L 228 ⟨8, [(2, 3)], 2, 2, 3, 3, 1, 7, [(1, 6), (1, 3)]⟩)) (.N 232 ⟨8, [(2, 7)], 2, 2, 3, 3, 1, 7, [(1, 6), (1, 6)]⟩ (.L 231 ⟨8, [(2, 6)], 2, 2, 3, 3, 1, 7, [(1, 8), (1, 5)]⟩) (.L 233 ⟨8, [(2, 8)], 2, 2, 2, 3, 1, 7, [(2, 7)]⟩))) (.N 811 ⟨1, [(1, 3), (1, 1)], 2, 3, 3, 3, 0, 2, [(2, 1), (1, 2)]⟩ (.N 788 ⟨1, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 2, [(1, 6), (1, 8)]⟩ (.L 786 ⟨1, [(1, 2), (1, 3)], 2, 3, 3, 3, 0, 2, [(1, 6), (2, 3)]⟩) (.L 790 ⟨1, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 2, [(1, 6), (2, 6)]⟩)) (.N 813 ⟨1, [(1, 3), (1, 3)], 2, 3, 3, 3, 0, 2, [(2, 5), (1, 3)]⟩ (.L 812 ⟨1, [(1, 3), (1, 2)], 2, 3, 3, 3, 0, 2, [(2, 7), (1, 2)]⟩) (.L 815 ⟨1, [(1, 3), (1, 5)], 2, 3, 3, 3, 0, 2, [(2, 1), (1, 5)]⟩)))) (.N 921 ⟨1, [(1, 7), (1, 3)], 2, 3, 3, 3, 0, 2, [(2, 8), (1, 3)]⟩ (.N 872 ⟨1, [(1, 5), (1, 8)], 2, 3, 3, 3, 0, 2, [(1, 8), (2, 7)]⟩ (.N 818 ⟨1, [(1, 3), (1, 8)], 2, 3, 3, 3, 0, 2, [(2, 3), (1, 7)]⟩ (.L 817 ⟨1, [(1, 3), (1, 7)], 2, 3, 3, 3, 0, 2, [(2, 5), (1, 6)]⟩) (.L 827 ⟨1, [(1, 3), (2, 8)], 3, 3, 3, 4, 0, 2, [(2, 3), (2, 7)]⟩)) (.N 919 ⟨1, [(1, 7), (1, 1)], 2, 3, 2, 3, 0, 2, [(3, 2)]⟩ (.L 881 ⟨1, [(1, 5), (2, 8)], 3, 3, 3, 4, 0, 2, [(1, 8), (3, 7)]⟩) (.L 920 ⟨1, [(1, 7), (1, 2)], 2, 3, 3, 3, 0, 2, [(2, 2), (1, 3)]⟩))) (.N 926 ⟨1, [(1, 7), (1, 8)], 2, 3, 3, 3, 0, 2, [(2, 6), (1, 7)]⟩ (.N 924 ⟨1, [(1, 7), (1, 6)], 2, 3, 3, 3, 0, 2, [(2, 2), (1, 6)]⟩ (.L 923 ⟨1, [(1, 7), (1, 5)], 2, 3, 2, 3, 0, 2, [(3, 5)]⟩) (.L 925 ⟨1, [(1, 7), (1, 7)], 2, 3, 3, 3, 0, 2, [(2, 8), (1, 6)]⟩)) (.N 948 ⟨1, [(1, 8), (1, 3)], 2, 3, 3, 2, 0, 2, [(1, 2), (1, 1)]⟩ (.L 935 ⟨1, [(1, 7), (2, 8)], 3, 3, 3, 4, 0, 2, [(2, 6), (2, 7)]⟩) .E)))) (.N 1648 ⟨2, [(1, 7), (1, 1)], 2, 3, 2, 3, 0, 8, [(3, 2)]⟩ (.N 1544 ⟨2, [(1, 3), (1, 5)], 2, 3, 3, 3, 0, 8, [(2, 1), (1, 5)]⟩ (.N 1519 ⟨2, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 8, [(1, 6), (2, 6)]⟩ (.N 1515 ⟨2, [(1, 2), (1, 3)], 2, 3, 3, 3, 0, 8, [(1, 6), (2, 3)]⟩ (.L 1490 ⟨2, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 8, [(1, 8), (1, 7)]⟩) (.L 1517 ⟨2, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 8, [(1, 6), (1, 8)]⟩)) (.N 1541 ⟨2, [(1, 3), (1, 2)], 2, 3, 3, 3, 0, 8, [(2, 7), (1, 2)]⟩ (.L 1540 ⟨2, [(1, 3), (1, 1)], 2, 3, 3, 3, 0, 8, [(2, 1), (1, 2)]⟩) (.L 1542 ⟨2, [(1, 3), (1, 3)], 2, 3, 3, 3, 0, 8, [(2, 5), (1, 3)]⟩))) (.N 1556 ⟨2, [(1, 3), (2, 8)], 3, 3, 3, 4, 0, 8, [(2, 3), (2, 7)]⟩ (.N 1546 ⟨2, [(1, 3), (1, 7)], 2, 3, 3, 3, 0, 8, [(2, 5), (1, 6)]⟩ (.L 1545 ⟨2, [(1, 3), (1, 6)], 2, 3, 3, 3, 0, 8, [(2, 7), (1, 5)]⟩) (.L 1547 ⟨2, [(1, 3), (1, 8)], 2, 3, 3, 3, 0, 8, [(2, 3), (1, 7)]⟩)) (.N 1610 ⟨2, [(1, 5), (2, 8)], 3, 3, 3, 4, 0, 8, [(1, 8), (3, 7)]⟩ (.L 1601 ⟨2, [(1, 5), (1, 8)], 2, 3, 3, 3, 0, 8, [(1, 8), (2, 7)]⟩) .E))) (.N 1677 ⟨2, [(1, 8), (1, 3)], 2, 3, 3, 2, 0, 8, [(1, 2), (1, 1)]⟩ (.N 1653 ⟨2, [(1, 7), (1, 6)], 2, 3, 3, 3, 0, 8, [(2, 2), (1, 6)]⟩ (.N 1650 ⟨2, [(1, 7), (1, 3)], 2, 3, 3, 3, 0, 8, [(2, 8), (1, 3)]⟩ (.L 1649 ⟨2, [(1, 7), (1, 2)], 2, 3, 3, 3, 0, 8, [(2, 2), (1, 3)]⟩) (.L 1652 ⟨2, [(1, 7), (1, 5)], 2, 3, 2, 3, 0, 8, [(3, 5)]⟩)) (.N 1655 ⟨2, [(1, 7), (1, 8)], 2, 3, 3, 3, 0, 8, [(2, 6), (1, 7)]⟩ (.L 1654 ⟨2, [(1, 7), (1, 7)], 2, 3, 3, 3, 0, 8, [(2, 8), (1, 6)]⟩) (.L 1664 ⟨2, [(1, 7), (2, 8)], 3, 3, 3, 4, 0, 8, [(2, 6), (2, 7)]⟩))) (.N 2221 ⟨3, [(1, 1), (1, 7)], 2, 3, 3, 3, 0, 6, [(1, 1), (2, 6)]⟩ (.N 2217 ⟨3, [(1, 1), (1, 3)], 2, 3, 3, 3, 0, 6, [(1, 1), (2, 3)]⟩ (.L 1920 ⟨2, [(2, 8), (1, 3)], 3, 3, 3, 3, 0, 8, [(1, 2), (2, 1)]⟩) (.L 2219 ⟨3, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 6, [(1, 1), (1, 8)]⟩)) (.N 2246 ⟨3, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 6, [(1, 7), (1, 8)]⟩ (.L 2244 ⟨3, [(1, 2), (1, 3)], 2, 3, 3, 3, 0, 6, [(1, 7), (2, 3)]⟩) .E)))))) (.N 5915 ⟨8, [(1, 3), (1, 2)], 2, 3, 3, 3, 1, 1, [(1, 8), (1, 2)]⟩ (.N 5239 ⟨7, [(1, 5), (1, 1)], 2, 3, 3, 3, 0, 6, [(2, 3), (1, 2)]⟩ (.N 4408 ⟨6, [(1, 1), (1, 7)], 2, 3, 3, 3, 0, 8, [(1, 3), (2, 6)]⟩ (.N 3808 ⟨5, [(1, 6), (1, 1)], 2, 3, 3, 3, 0, 2, [(1, 1), (2, 2)]⟩ (.N 2649 ⟨3, [(2, 8), (1, 3)], 3, 3, 3, 3, 0, 6, [(1, 3), (2, 1)]⟩ (.N 2381 ⟨3, [(1, 7), (1, 5)], 2, 3, 3, 3, 0, 6, [(1, 5), (2, 5)]⟩ (.L 2377 ⟨3, [(1, 7), (1, 1)], 2, 3, 3, 3, 0, 6, [(1, 5), (2, 2)]⟩) (.L 2406 ⟨3, [(1, 8), (1, 3)], 2, 3, 3, 2, 0, 6, [(1, 3), (1, 1)]⟩)) (.N 3677 ⟨5, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 2, [(1, 3), (1, 8)]⟩ (.L 3675 ⟨5, [(1, 1), (1, 3)], 2, 3, 3, 3, 0, 2, [(1, 3), (2, 3)]⟩) (.L 3679 ⟨5, [(1, 1), (1, 7)], 2, 3, 3, 3, 0, 2, [(1, 3), (2, 6)]⟩))) (.N 3864 ⟨5, [(1, 8), (1, 3)], 2, 3, 3, 2, 0, 2, [(1, 5), (1, 1)]⟩ (.N 3835 ⟨5, [(1, 7), (1, 1)], 2, 3, 3, 3, 0, 2, [(1, 7), (2, 2)]⟩ (.L 3812 ⟨5, [(1, 6), (1, 5)], 2, 3, 3, 3, 0, 2, [(1, 1), (2, 5)]⟩) (.L 3839 ⟨5, [(1, 7), (1, 5)], 2, 3, 3, 3, 0, 2, [(1, 7), (2, 5)]⟩)) (.N 4404 ⟨6, [(1, 1), (1, 3)], 2, 3, 3, 3, 0, 8, [(1, 3), (2, 3)]⟩ (.L 4107 ⟨5, [(2, 8), (1, 3)], 3, 3, 3, 3, 0, 2, [(1, 5), (2, 1)]⟩) (.L 4406 ⟨6, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 8, [(1, 3), (1, 8)]⟩)))) (.N 5132 ⟨7, [(1, 1), (1, 2)], 2, 3, 3, 3, 0, 6, [(2, 6), (1, 2)]⟩ (.N 4568 ⟨6, [(1, 7), (1, 5)], 2, 3, 3, 3, 0, 8, [(1, 7), (2, 5)]⟩ (.N 4541 ⟨6, [(1, 6), (1, 5)], 2, 3, 3, 3, 0, 8, [(1, 1), (2, 5)]⟩ (.L 4537 ⟨6, [(1, 6), (1, 1)], 2, 3, 3, 3, 0, 8, [(1, 1), (2, 2)]⟩) (.L 4564 ⟨6, [(1, 7), (1, 1)], 2, 3, 3, 3, 0, 8, [(1, 7), (2, 2)]⟩)) (.N 4836 ⟨6, [(2, 8), (1, 3)], 3, 3, 3, 3, 0, 8, [(1, 5), (2, 1)]⟩ (.L 4593 ⟨6, [(1, 8), (1, 3)], 2, 3, 3, 2, 0, 8, [(1, 5), (1, 1)]⟩) (.L 5131 ⟨7, [(1, 1), (1, 1)], 2, 3, 3, 3, 0, 6, [(2, 8), (1, 1)]⟩))) (.N 5137 ⟨7, [(1, 1), (1, 7)], 2, 3, 2, 3, 0, 6, [(3, 6)]⟩ (.N 5135 ⟨7, [(1, 1), (1, 5)], 2, 3, 2, 2, 0, 6, [(2, 8)]⟩ (.L 5133 ⟨7, [(1, 1), (1, 3)], 2, 3, 2, 3, 0, 6, [(3, 3)]⟩) (.L 5136 ⟨7, [(1, 1), (1, 6)], 2, 3, 3, 3, 0, 6, [(2, 6), (1, 5)]⟩)) (.N 5147 ⟨7, [(1, 1), (2, 8)], 3, 3, 3, 4, 0, 6, [(2, 2), (2, 7)]⟩ (.L 5138 ⟨7, [(1, 1), (1, 8)], 2, 3, 3, 3, 0, 6, [(2, 2), (1, 7)]⟩) .E)))) (.N 5862 ⟨8, [(1, 1), (1, 3)], 2, 3, 2, 3, 1, 5, [(2, 3)]⟩ (.N 5266 ⟨7, [(1, 6), (1, 1)], 2, 3, 3, 3, 0, 6, [(1, 2), (2, 2)]⟩ (.N 5244 ⟨7, [(1, 5), (1, 6)], 2, 3, 3, 3, 0, 6, [(2, 1), (1, 6)]⟩ (.N 5241 ⟨7, [(1, 5), (1, 3)], 2, 3, 3, 3, 0, 6, [(2, 7), (1, 3)]⟩ (.L 5240 ⟨7, [(1, 5), (1, 2)], 2, 3, 3, 3, 0, 6, [(2, 1), (1, 3)]⟩) (.L 5243 ⟨7, [(1, 5), (1, 5)], 2, 3, 3, 3, 0, 6, [(2, 3), (1, 5)]⟩)) (.N 5246 ⟨7, [(1, 5), (1, 8)], 2, 3, 3, 3, 0, 6, [(2, 5), (1, 7)]⟩ (.L 5245 ⟨7, [(1, 5), (1, 7)], 2, 3, 3, 3, 0, 6, [(2, 7), (1, 6)]⟩) (.L 5255 ⟨7, [(1, 5), (2, 8)], 3, 3, 3, 4, 0, 6, [(2, 5), (2, 7)]⟩))) (.N 5322 ⟨7, [(1, 8), (1, 3)], 2, 3, 3, 2, 0, 6, [(1, 6), (1, 1)]⟩ (.N 5293 ⟨7, [(1, 7), (1, 1)], 2, 3, 3, 3, 0, 6, [(1, 8), (2, 2)]⟩ (.L 5270 ⟨7, [(1, 6), (1, 5)], 2, 3, 3, 3, 0, 6, [(1, 2), (2, 5)]⟩) (.L 5297 ⟨7, [(1, 7), (1, 5)], 2, 3, 3, 3, 0, 6, [(1, 8), (2, 5)]⟩)) (.N 5860 ⟨8, [(1, 1), (1, 1)], 2, 3, 3, 3, 1, 5, [(1, 8), (1, 1)]⟩ (.L 5565 ⟨7, [(2, 8), (1, 3)], 3, 3, 3, 3, 0, 6, [(1, 6), (2, 1)]⟩) (.L 5861 ⟨8, [(1, 1), (1, 2)], 2, 3, 3, 3, 1, 5, [(1, 6), (1, 2)]⟩)))) (.N 5889 ⟨8, [(1, 2), (1, 3)], 2, 3, 3, 3, 1, 3, [(1, 5), (1, 3)]⟩ (.N 5867 ⟨8, [(1, 1), (1, 8)], 2, 3, 3, 3, 1, 5, [(1, 2), (1, 7)]⟩ (.N 5865 ⟨8, [(1, 1), (1, 6)], 2, 3, 3, 3, 1, 5, [(1, 6), (1, 5)]⟩ (.L 5864 ⟨8, [(1, 1), (1, 5)], 2, 3, 2, 2, 1, 5, [(1, 8)]⟩) (.L 5866 ⟨8, [(1, 1), (1, 7)], 2, 3, 2, 3, 1, 5, [(2, 6)]⟩)) (.N 5887 ⟨8, [(1, 2), (1, 1)], 2, 3, 3, 3, 1, 3, [(1, 1), (1, 2)]⟩ (.L 5876 ⟨8, [(1, 1), (2, 8)], 3, 3, 3, 4, 1, 5, [(1, 2), (2, 7)]⟩) (.L 5888 ⟨8, [(1, 2), (1, 2)], 2, 3, 3, 3, 1, 3, [(1, 7), (1, 2)]⟩))) (.N 5894 ⟨8, [(1, 2), (1, 8)], 2, 3, 3, 3, 1, 3, [(1, 3), (1, 7)]⟩ (.N 5892 ⟨8, [(1, 2), (1, 6)], 2, 3, 3, 3, 1, 3, [(1, 7), (1, 5)]⟩ (.L 5891 ⟨8, [(1, 2), (1, 5)], 2, 3, 3, 3, 1, 3, [(1, 1), (1, 5)]⟩) (.L 5893 ⟨8, [(1, 2), (1, 7)], 2, 3, 3, 3, 1, 3, [(1, 5), (1, 6)]⟩)) (.N 5914 ⟨8, [(1, 3), (1, 1)], 2, 3, 3, 3, 1, 1, [(1, 2), (1, 2)]⟩ (.L 5903 ⟨8, [(1, 2), (2, 8)], 3, 3, 3, 4, 1, 3, [(1, 3), (2, 7)]⟩) .E))))) (.N 6024 ⟨8, [(1, 7), (1, 3)], 2, 3, 2, 2, 1, 1, [(1, 1)]⟩ (.N 5972 ⟨8, [(1, 5), (1, 5)], 2, 3, 3, 3, 1, 5, [(1, 3), (1, 5)]⟩ (.N 5925 ⟨8, [(1, 3), (2, 3)], 3, 3, 3, 4, 1, 1, [(2, 6), (1, 3)]⟩ (.N 5920 ⟨8, [(1, 3), (1, 7)], 2, 3, 3, 3, 1, 1, [(1, 6), (1, 6)]⟩ (.N 5918 ⟨8, [(1, 3), (1, 5)], 2, 3, 3, 3, 1, 1, [(1, 2), (1, 5)]⟩ (.L 5916 ⟨8, [(1, 3), (1, 3)], 2, 3, 3, 3, 1, 1, [(1, 6), (1, 3)]⟩) (.L 5919 ⟨8, [(1, 3), (1, 6)], 2, 3, 3, 3, 1, 1, [(1, 8), (1, 5)]⟩)) (.N 5923 ⟨8, [(1, 3), (2, 1)], 3, 3, 3, 4, 1, 1, [(2, 2), (1, 2)]⟩ (.L 5921 ⟨8, [(1, 3), (1, 8)], 2, 3, 2, 3, 1, 1, [(2, 7)]⟩) (.L 5924 ⟨8, [(1, 3), (2, 2)], 3, 3, 3, 4, 1, 1, [(2, 8), (1, 2)]⟩))) (.N 5930 ⟨8, [(1, 3), (2, 8)], 3, 3, 2, 4, 1, 1, [(3, 7)]⟩ (.N 5928 ⟨8, [(1, 3), (2, 6)], 3, 3, 3, 4, 1, 1, [(2, 8), (1, 5)]⟩ (.L 5927 ⟨8, [(1, 3), (2, 5)], 3, 3, 3, 4, 1, 1, [(2, 2), (1, 5)]⟩) (.L 5929 ⟨8, [(1, 3), (2, 7)], 3, 3, 3, 4, 1, 1, [(2, 6), (1, 6)]⟩)) (.N 5969 ⟨8, [(1, 5), (1, 2)], 2, 3, 3, 3, 1, 5, [(1, 1), (1, 3)]⟩ (.L 5968 ⟨8, [(1, 5), (1, 1)], 2, 3, 3, 3, 1, 5, [(1, 3), (1, 2)]⟩) (.L 5970 ⟨8, [(1, 5), (1, 3)], 2, 3, 3, 3, 1, 5, [(1, 7), (1, 3)]⟩)))) (.N 5999 ⟨8, [(1, 6), (1, 5)], 2, 3, 2, 3, 1, 3, [(2, 5)]⟩ (.N 5984 ⟨8, [(1, 5), (2, 8)], 3, 3, 3, 4, 1, 5, [(1, 5), (2, 7)]⟩ (.N 5974 ⟨8, [(1, 5), (1, 7)], 2, 3, 3, 3, 1, 5, [(1, 7), (1, 6)]⟩ (.L 5973 ⟨8, [(1, 5), (1, 6)], 2, 3, 3, 3, 1, 5, [(1, 1), (1, 6)]⟩) (.L 5975 ⟨8, [(1, 5), (1, 8)], 2, 3, 3, 3, 1, 5, [(1, 5), (1, 7)]⟩)) (.N 5996 ⟨8, [(1, 6), (1, 2)], 2, 3, 3, 3, 1, 3, [(1, 2), (1, 3)]⟩ (.L 5995 ⟨8, [(1, 6), (1, 1)], 2, 3, 2, 3, 1, 3, [(2, 2)]⟩) (.L 5997 ⟨8, [(1, 6), (1, 3)], 2, 3, 3, 3, 1, 3, [(1, 8), (1, 3)]⟩))) (.N 6011 ⟨8, [(1, 6), (2, 8)], 3, 3, 3, 4, 1, 3, [(1, 6), (2, 7)]⟩ (.N 6001 ⟨8, [(1, 6), (1, 7)], 2, 3, 3, 3, 1, 3, [(1, 8), (1, 6)]⟩ (.L 6000 ⟨8, [(1, 6), (1, 6)], 2, 3, 3, 3, 1, 3, [(1, 2), (1, 6)]⟩) (.L 6002 ⟨8, [(1, 6), (1, 8)], 2, 3, 3, 3, 1, 3, [(1, 6), (1, 7)]⟩)) (.N 6023 ⟨8, [(1, 7), (1, 2)], 2, 3, 3, 3, 1, 1, [(1, 3), (1, 3)]⟩ (.L 6022 ⟨8, [(1, 7), (1, 1)], 2, 3, 3, 3, 1, 1, [(1, 5), (1, 2)]⟩) .E)))) (.N 6107 ⟨8, [(2, 1), (1, 5)], 3, 3, 3, 3, 1, 7, [(1, 2), (1, 8)]⟩ (.N 6051 ⟨8, [(1, 8), (1, 3)], 2, 3, 2, 2, 1, 7, [(1, 1)]⟩ (.N 6029 ⟨8, [(1, 7), (1, 8)], 2, 3, 3, 3, 1, 1, [(1, 7), (1, 7)]⟩ (.N 6027 ⟨8, [(1, 7), (1, 6)], 2, 3, 3, 3, 1, 1, [(1, 3), (1, 6)]⟩ (.L 6026 ⟨8, [(1, 7), (1, 5)], 2, 3, 3, 3, 1, 1, [(1, 5), (1, 5)]⟩) (.L 6028 ⟨8, [(1, 7), (1, 7)], 2, 3, 3, 3, 1, 1, [(1, 1), (1, 7)]⟩)) (.N 6049 ⟨8, [(1, 8), (1, 1)], 2, 3, 3, 3, 1, 7, [(1, 5), (1, 2)]⟩ (.L 6038 ⟨8, [(1, 7), (2, 8)], 3, 3, 3, 4, 1, 1, [(1, 7), (2, 7)]⟩) (.L 6050 ⟨8, [(1, 8), (1, 2)], 2, 3, 3, 3, 1, 7, [(1, 3), (1, 3)]⟩))) (.N 6056 ⟨8, [(1, 8), (1, 8)], 2, 3, 3, 3, 1, 7, [(1, 7), (1, 7)]⟩ (.N 6054 ⟨8, [(1, 8), (1, 6)], 2, 3, 3, 3, 1, 7, [(1, 3), (1, 6)]⟩ (.L 6053 ⟨8, [(1, 8), (1, 5)], 2, 3, 3, 3, 1, 7, [(1, 5), (1, 5)]⟩) (.L 6055 ⟨8, [(1, 8), (1, 7)], 2, 3, 3, 3, 1, 7, [(1, 1), (1, 7)]⟩)) (.N 6105 ⟨8, [(2, 1), (1, 3)], 3, 3, 3, 4, 1, 7, [(1, 2), (2, 3)]⟩ (.L 6065 ⟨8, [(1, 8), (2, 8)], 3, 3, 3, 4, 1, 7, [(1, 7), (2, 7)]⟩) .E))) (.N 6293 ⟨8, [(2, 8), (1, 2)], 3, 3, 3, 4, 1, 7, [(2, 3), (1, 3)]⟩ (.N 6136 ⟨8, [(2, 2), (1, 7)], 3, 3, 3, 4, 1, 7, [(1, 8), (2, 6)]⟩ (.N 6132 ⟨8, [(2, 2), (1, 3)], 3, 3, 3, 4, 1, 7, [(1, 8), (2, 3)]⟩ (.L 6109 ⟨8, [(2, 1), (1, 7)], 3, 3, 3, 4, 1, 7, [(1, 2), (2, 6)]⟩) (.L 6134 ⟨8, [(2, 2), (1, 5)], 3, 3, 3, 3, 1, 7, [(1, 8), (1, 8)]⟩)) (.N 6269 ⟨8, [(2, 7), (1, 5)], 3, 3, 3, 4, 1, 7, [(1, 6), (2, 5)]⟩ (.L 6265 ⟨8, [(2, 7), (1, 1)], 3, 3, 3, 4, 1, 7, [(1, 6), (2, 2)]⟩) (.L 6292 ⟨8, [(2, 8), (1, 1)], 3, 3, 3, 4, 1, 7, [(2, 5), (1, 2)]⟩))) (.N 6298 ⟨8, [(2, 8), (1, 7)], 3, 3, 3, 4, 1, 7, [(2, 1), (1, 7)]⟩ (.N 6296 ⟨8, [(2, 8), (1, 5)], 3, 3, 3, 4, 1, 7, [(2, 5), (1, 5)]⟩ (.L 6294 ⟨8, [(2, 8), (1, 3)], 3, 3, 2, 3, 1, 7, [(2, 1)]⟩) (.L 6297 ⟨8, [(2, 8), (1, 6)], 3, 3, 3, 4, 1, 7, [(2, 3), (1, 6)]⟩)) (.N 6308 ⟨8, [(2, 8), (2, 8)], 4, 3, 3, 5, 1, 7, [(2, 7), (2, 7)]⟩ (.L 6299 ⟨8, [(2, 8), (1, 8)], 3, 3, 3, 4, 1, 7, [(2, 7), (1, 7)]⟩) .E)))))))

private def s8UpTop2 : SBUpBst :=
  (.N 2219 ⟨3, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 6, [(1, 1), (1, 8)]⟩ (.N 223 ⟨8, [(1, 7)], 1, 2, 2, 2, 1, 1, [(1, 7)]⟩ (.N 98 ⟨3, [(2, 8)], 2, 2, 3, 3, 0, 6, [(1, 3), (2, 7)]⟩ (.N 59 ⟨2, [(1, 5)], 1, 2, 2, 1, 0, 8, [(1, 8)]⟩ (.N 32 ⟨1, [(1, 5)], 1, 2, 2, 1, 0, 2, [(1, 8)]⟩ (.N 7 ⟨7, [], 0, 1, 2, 1, 0, 6, [(1, 6)]⟩ (.N 6 ⟨6, [], 0, 1, 2, 1, 0, 8, [(1, 5)]⟩ (.L 5 ⟨5, [], 0, 1, 2, 1, 0, 2, [(1, 5)]⟩) .E) (.L 8 ⟨8, [], 0, 1, 1, 1, 1, 7, []⟩)) (.N 35 ⟨1, [(1, 8)], 1, 2, 3, 2, 0, 2, [(1, 2), (1, 7)]⟩ (.N 34 ⟨1, [(1, 7)], 1, 2, 2, 2, 0, 2, [(2, 6)]⟩ (.L 33 ⟨1, [(1, 6)], 1, 2, 3, 2, 0, 2, [(1, 6), (1, 5)]⟩) .E) (.L 44 ⟨1, [(2, 8)], 2, 2, 3, 3, 0, 2, [(1, 2), (2, 7)]⟩))) (.N 86 ⟨3, [(1, 5)], 1, 2, 3, 2, 0, 6, [(1, 1), (1, 5)]⟩ (.N 62 ⟨2, [(1, 8)], 1, 2, 3, 2, 0, 8, [(1, 2), (1, 7)]⟩ (.N 61 ⟨2, [(1, 7)], 1, 2, 2, 2, 0, 8, [(2, 6)]⟩ (.L 60 ⟨2, [(1, 6)], 1, 2, 3, 2, 0, 8, [(1, 6), (1, 5)]⟩) .E) (.L 71 ⟨2, [(2, 8)], 2, 2, 3, 3, 0, 8, [(1, 2), (2, 7)]⟩)) (.N 88 ⟨3, [(1, 7)], 1, 2, 3, 2, 0, 6, [(1, 5), (1, 6)]⟩ (.L 87 ⟨3, [(1, 6)], 1, 2, 3, 2, 0, 6, [(1, 7), (1, 5)]⟩) (.L 89 ⟨3, [(1, 8)], 1, 2, 3, 2, 0, 6, [(1, 3), (1, 7)]⟩)))) (.N 170 ⟨6, [(1, 8)], 1, 2, 3, 2, 0, 8, [(1, 5), (1, 7)]⟩ (.N 152 ⟨5, [(2, 8)], 2, 2, 3, 3, 0, 2, [(1, 5), (2, 7)]⟩ (.N 142 ⟨5, [(1, 7)], 1, 2, 3, 2, 0, 2, [(1, 7), (1, 6)]⟩ (.N 141 ⟨5, [(1, 6)], 1, 2, 3, 2, 0, 2, [(1, 1), (1, 6)]⟩ (.L 140 ⟨5, [(1, 5)], 1, 2, 3, 2, 0, 2, [(1, 3), (1, 5)]⟩) .E) (.L 143 ⟨5, [(1, 8)], 1, 2, 3, 2, 0, 2, [(1, 5), (1, 7)]⟩)) (.N 168 ⟨6, [(1, 6)], 1, 2, 3, 2, 0, 8, [(1, 1), (1, 6)]⟩ (.L 167 ⟨6, [(1, 5)], 1, 2, 3, 2, 0, 8, [(1, 3), (1, 5)]⟩) (.L 169 ⟨6, [(1, 7)], 1, 2, 3, 2, 0, 8, [(1, 7), (1, 6)]⟩))) (.N 197 ⟨7, [(1, 8)], 1, 2, 3, 2, 0, 6, [(1, 6), (1, 7)]⟩ (.N 195 ⟨7, [(1, 6)], 1, 2, 3, 2, 0, 6, [(1, 2), (1, 6)]⟩ (.N 194 ⟨7, [(1, 5)], 1, 2, 2, 2, 0, 6, [(2, 5)]⟩ (.L 179 ⟨6, [(2, 8)], 2, 2, 3, 3, 0, 8, [(1, 5), (2, 7)]⟩) .E) (.L 196 ⟨7, [(1, 7)], 1, 2, 3, 2, 0, 6, [(1, 8), (1, 6)]⟩)) (.N 221 ⟨8, [(1, 5)], 1, 2, 2, 2, 1, 5, [(1, 5)]⟩ (.L 206 ⟨7, [(2, 8)], 2, 2, 3, 3, 0, 6, [(1, 6), (2, 7)]⟩) (.L 222 ⟨8, [(1, 6)], 1, 2, 2, 2, 1, 3, [(1, 6)]⟩))))) (.N 925 ⟨1, [(1, 7), (1, 7)], 2, 3, 3, 3, 0, 2, [(2, 8), (1, 6)]⟩ (.N 815 ⟨1, [(1, 3), (1, 5)], 2, 3, 3, 3, 0, 2, [(2, 1), (1, 5)]⟩ (.N 233 ⟨8, [(2, 8)], 2, 2, 2, 3, 1, 7, [(2, 7)]⟩ (.N 231 ⟨8, [(2, 6)], 2, 2, 3, 3, 1, 7, [(1, 8), (1, 5)]⟩ (.N 230 ⟨8, [(2, 5)], 2, 2, 3, 3, 1, 7, [(1, 2), (1, 5)]⟩ (.L 224 ⟨8, [(1, 8)], 1, 2, 2, 2, 1, 7, [(1, 7)]⟩) .E) (.L 232 ⟨8, [(2, 7)], 2, 2, 3, 3, 1, 7, [(1, 6), (1, 6)]⟩)) (.N 788 ⟨1, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 2, [(1, 6), (1, 8)]⟩ (.L 761 ⟨1, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 2, [(1, 8), (1, 7)]⟩) (.L 790 ⟨1, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 2, [(1, 6), (2, 6)]⟩))) (.N 872 ⟨1, [(1, 5), (1, 8)], 2, 3, 3, 3, 0, 2, [(1, 8), (2, 7)]⟩ (.N 818 ⟨1, [(1, 3), (1, 8)], 2, 3, 3, 3, 0, 2, [(2, 3), (1, 7)]⟩ (.N 817 ⟨1, [(1, 3), (1, 7)], 2, 3, 3, 3, 0, 2, [(2, 5), (1, 6)]⟩ (.L 816 ⟨1, [(1, 3), (1, 6)], 2, 3, 3, 3, 0, 2, [(2, 7), (1, 5)]⟩) .E) (.L 827 ⟨1, [(1, 3), (2, 8)], 3, 3, 3, 4, 0, 2, [(2, 3), (2, 7)]⟩)) (.N 923 ⟨1, [(1, 7), (1, 5)], 2, 3, 2, 3, 0, 2, [(3, 5)]⟩ (.L 881 ⟨1, [(1, 5), (2, 8)], 3, 3, 3, 4, 0, 2, [(1, 8), (3, 7)]⟩) (.L 924 ⟨1, [(1, 7), (1, 6)], 2, 3, 3, 3, 0, 2, [(2, 2), (1, 6)]⟩)))) (.N 1547 ⟨2, [(1, 3), (1, 8)], 2, 3, 3, 3, 0, 8, [(2, 3), (1, 7)]⟩ (.N 1519 ⟨2, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 8, [(1, 6), (2, 6)]⟩ (.N 1490 ⟨2, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 8, [(1, 8), (1, 7)]⟩ (.N 935 ⟨1, [(1, 7), (2, 8)], 3, 3, 3, 4, 0, 2, [(2, 6), (2, 7)]⟩ (.L 926 ⟨1, [(1, 7), (1, 8)], 2, 3, 3, 3, 0, 2, [(2, 6), (1, 7)]⟩) .E) (.L 1517 ⟨2, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 8, [(1, 6), (1, 8)]⟩)) (.N 1545 ⟨2, [(1, 3), (1, 6)], 2, 3, 3, 3, 0, 8, [(2, 7), (1, 5)]⟩ (.L 1544 ⟨2, [(1, 3), (1, 5)], 2, 3, 3, 3, 0, 8, [(2, 1), (1, 5)]⟩) (.L 1546 ⟨2, [(1, 3), (1, 7)], 2, 3, 3, 3, 0, 8, [(2, 5), (1, 6)]⟩))) (.N 1653 ⟨2, [(1, 7), (1, 6)], 2, 3, 3, 3, 0, 8, [(2, 2), (1, 6)]⟩ (.N 1610 ⟨2, [(1, 5), (2, 8)], 3, 3, 3, 4, 0, 8, [(1, 8), (3, 7)]⟩ (.N 1601 ⟨2, [(1, 5), (1, 8)], 2, 3, 3, 3, 0, 8, [(1, 8), (2, 7)]⟩ (.L 1556 ⟨2, [(1, 3), (2, 8)], 3, 3, 3, 4, 0, 8, [(2, 3), (2, 7)]⟩) .E) (.L 1652 ⟨2, [(1, 7), (1, 5)], 2, 3, 2, 3, 0, 8, [(3, 5)]⟩)) (.N 1655 ⟨2, [(1, 7), (1, 8)], 2, 3, 3, 3, 0, 8, [(2, 6), (1, 7)]⟩ (.L 1654 ⟨2, [(1, 7), (1, 7)], 2, 3, 3, 3, 0, 8, [(2, 8), (1, 6)]⟩) (.L 1664 ⟨2, [(1, 7), (2, 8)], 3, 3, 3, 4, 0, 8, [(2, 6), (2, 7)]⟩)))))) (.N 5920 ⟨8, [(1, 3), (1, 7)], 2, 3, 3, 3, 1, 1, [(1, 6), (1, 6)]⟩ (.N 5244 ⟨7, [(1, 5), (1, 6)], 2, 3, 3, 3, 0, 6, [(2, 1), (1, 6)]⟩ (.N 4408 ⟨6, [(1, 1), (1, 7)], 2, 3, 3, 3, 0, 8, [(1, 3), (2, 6)]⟩ (.N 3677 ⟨5, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 2, [(1, 3), (1, 8)]⟩ (.N 2248 ⟨3, [(1, 2), (1, 7)], 2, 3, 3, 3, 0, 6, [(1, 7), (2, 6)]⟩ (.N 2246 ⟨3, [(1, 2), (1, 5)], 2, 3, 3, 2, 0, 6, [(1, 7), (1, 8)]⟩ (.L 2221 ⟨3, [(1, 1), (1, 7)], 2, 3, 3, 3, 0, 6, [(1, 1), (2, 6)]⟩) .E) (.L 2381 ⟨3, [(1, 7), (1, 5)], 2, 3, 3, 3, 0, 6, [(1, 5), (2, 5)]⟩)) (.N 3839 ⟨5, [(1, 7), (1, 5)], 2, 3, 3, 3, 0, 2, [(1, 7), (2, 5)]⟩ (.N 3812 ⟨5, [(1, 6), (1, 5)], 2, 3, 3, 3, 0, 2, [(1, 1), (2, 5)]⟩ (.L 3679 ⟨5, [(1, 1), (1, 7)], 2, 3, 3, 3, 0, 2, [(1, 3), (2, 6)]⟩) .E) (.L 4406 ⟨6, [(1, 1), (1, 5)], 2, 3, 3, 2, 0, 8, [(1, 3), (1, 8)]⟩))) (.N 5137 ⟨7, [(1, 1), (1, 7)], 2, 3, 2, 3, 0, 6, [(3, 6)]⟩ (.N 5135 ⟨7, [(1, 1), (1, 5)], 2, 3, 2, 2, 0, 6, [(2, 8)]⟩ (.N 4568 ⟨6, [(1, 7), (1, 5)], 2, 3, 3, 3, 0, 8, [(1, 7), (2, 5)]⟩ (.L 4541 ⟨6, [(1, 6), (1, 5)], 2, 3, 3, 3, 0, 8, [(1, 1), (2, 5)]⟩) .E) (.L 5136 ⟨7, [(1, 1), (1, 6)], 2, 3, 3, 3, 0, 6, [(2, 6), (1, 5)]⟩)) (.N 5147 ⟨7, [(1, 1), (2, 8)], 3, 3, 3, 4, 0, 6, [(2, 2), (2, 7)]⟩ (.L 5138 ⟨7, [(1, 1), (1, 8)], 2, 3, 3, 3, 0, 6, [(2, 2), (1, 7)]⟩) (.L 5243 ⟨7, [(1, 5), (1, 5)], 2, 3, 3, 3, 0, 6, [(2, 3), (1, 5)]⟩)))) (.N 5867 ⟨8, [(1, 1), (1, 8)], 2, 3, 3, 3, 1, 5, [(1, 2), (1, 7)]⟩ (.N 5297 ⟨7, [(1, 7), (1, 5)], 2, 3, 3, 3, 0, 6, [(1, 8), (2, 5)]⟩ (.N 5255 ⟨7, [(1, 5), (2, 8)], 3, 3, 3, 4, 0, 6, [(2, 5), (2, 7)]⟩ (.N 5246 ⟨7, [(1, 5), (1, 8)], 2, 3, 3, 3, 0, 6, [(2, 5), (1, 7)]⟩ (.L 5245 ⟨7, [(1, 5), (1, 7)], 2, 3, 3, 3, 0, 6, [(2, 7), (1, 6)]⟩) .E) (.L 5270 ⟨7, [(1, 6), (1, 5)], 2, 3, 3, 3, 0, 6, [(1, 2), (2, 5)]⟩)) (.N 5865 ⟨8, [(1, 1), (1, 6)], 2, 3, 3, 3, 1, 5, [(1, 6), (1, 5)]⟩ (.L 5864 ⟨8, [(1, 1), (1, 5)], 2, 3, 2, 2, 1, 5, [(1, 8)]⟩) (.L 5866 ⟨8, [(1, 1), (1, 7)], 2, 3, 2, 3, 1, 5, [(2, 6)]⟩))) (.N 5894 ⟨8, [(1, 2), (1, 8)], 2, 3, 3, 3, 1, 3, [(1, 3), (1, 7)]⟩ (.N 5892 ⟨8, [(1, 2), (1, 6)], 2, 3, 3, 3, 1, 3, [(1, 7), (1, 5)]⟩ (.N 5891 ⟨8, [(1, 2), (1, 5)], 2, 3, 3, 3, 1, 3, [(1, 1), (1, 5)]⟩ (.L 5876 ⟨8, [(1, 1), (2, 8)], 3, 3, 3, 4, 1, 5, [(1, 2), (2, 7)]⟩) .E) (.L 5893 ⟨8, [(1, 2), (1, 7)], 2, 3, 3, 3, 1, 3, [(1, 5), (1, 6)]⟩)) (.N 5918 ⟨8, [(1, 3), (1, 5)], 2, 3, 3, 3, 1, 1, [(1, 2), (1, 5)]⟩ (.L 5903 ⟨8, [(1, 2), (2, 8)], 3, 3, 3, 4, 1, 3, [(1, 3), (2, 7)]⟩) (.L 5919 ⟨8, [(1, 3), (1, 6)], 2, 3, 3, 3, 1, 1, [(1, 8), (1, 5)]⟩))))) (.N 6028 ⟨8, [(1, 7), (1, 7)], 2, 3, 3, 3, 1, 1, [(1, 1), (1, 7)]⟩ (.N 5975 ⟨8, [(1, 5), (1, 8)], 2, 3, 3, 3, 1, 5, [(1, 5), (1, 7)]⟩ (.N 5930 ⟨8, [(1, 3), (2, 8)], 3, 3, 2, 4, 1, 1, [(3, 7)]⟩ (.N 5928 ⟨8, [(1, 3), (2, 6)], 3, 3, 3, 4, 1, 1, [(2, 8), (1, 5)]⟩ (.N 5927 ⟨8, [(1, 3), (2, 5)], 3, 3, 3, 4, 1, 1, [(2, 2), (1, 5)]⟩ (.L 5921 ⟨8, [(1, 3), (1, 8)], 2, 3, 2, 3, 1, 1, [(2, 7)]⟩) .E) (.L 5929 ⟨8, [(1, 3), (2, 7)], 3, 3, 3, 4, 1, 1, [(2, 6), (1, 6)]⟩)) (.N 5973 ⟨8, [(1, 5), (1, 6)], 2, 3, 3, 3, 1, 5, [(1, 1), (1, 6)]⟩ (.L 5972 ⟨8, [(1, 5), (1, 5)], 2, 3, 3, 3, 1, 5, [(1, 3), (1, 5)]⟩) (.L 5974 ⟨8, [(1, 5), (1, 7)], 2, 3, 3, 3, 1, 5, [(1, 7), (1, 6)]⟩))) (.N 6002 ⟨8, [(1, 6), (1, 8)], 2, 3, 3, 3, 1, 3, [(1, 6), (1, 7)]⟩ (.N 6000 ⟨8, [(1, 6), (1, 6)], 2, 3, 3, 3, 1, 3, [(1, 2), (1, 6)]⟩ (.N 5999 ⟨8, [(1, 6), (1, 5)], 2, 3, 2, 3, 1, 3, [(2, 5)]⟩ (.L 5984 ⟨8, [(1, 5), (2, 8)], 3, 3, 3, 4, 1, 5, [(1, 5), (2, 7)]⟩) .E) (.L 6001 ⟨8, [(1, 6), (1, 7)], 2, 3, 3, 3, 1, 3, [(1, 8), (1, 6)]⟩)) (.N 6026 ⟨8, [(1, 7), (1, 5)], 2, 3, 3, 3, 1, 1, [(1, 5), (1, 5)]⟩ (.L 6011 ⟨8, [(1, 6), (2, 8)], 3, 3, 3, 4, 1, 3, [(1, 6), (2, 7)]⟩) (.L 6027 ⟨8, [(1, 7), (1, 6)], 2, 3, 3, 3, 1, 1, [(1, 3), (1, 6)]⟩)))) (.N 6109 ⟨8, [(2, 1), (1, 7)], 3, 3, 3, 4, 1, 7, [(1, 2), (2, 6)]⟩ (.N 6055 ⟨8, [(1, 8), (1, 7)], 2, 3, 3, 3, 1, 7, [(1, 1), (1, 7)]⟩ (.N 6053 ⟨8, [(1, 8), (1, 5)], 2, 3, 3, 3, 1, 7, [(1, 5), (1, 5)]⟩ (.N 6038 ⟨8, [(1, 7), (2, 8)], 3, 3, 3, 4, 1, 1, [(1, 7), (2, 7)]⟩ (.L 6029 ⟨8, [(1, 7), (1, 8)], 2, 3, 3, 3, 1, 1, [(1, 7), (1, 7)]⟩) .E) (.L 6054 ⟨8, [(1, 8), (1, 6)], 2, 3, 3, 3, 1, 7, [(1, 3), (1, 6)]⟩)) (.N 6065 ⟨8, [(1, 8), (2, 8)], 3, 3, 3, 4, 1, 7, [(1, 7), (2, 7)]⟩ (.L 6056 ⟨8, [(1, 8), (1, 8)], 2, 3, 3, 3, 1, 7, [(1, 7), (1, 7)]⟩) (.L 6107 ⟨8, [(2, 1), (1, 5)], 3, 3, 3, 3, 1, 7, [(1, 2), (1, 8)]⟩))) (.N 6297 ⟨8, [(2, 8), (1, 6)], 3, 3, 3, 4, 1, 7, [(2, 3), (1, 6)]⟩ (.N 6269 ⟨8, [(2, 7), (1, 5)], 3, 3, 3, 4, 1, 7, [(1, 6), (2, 5)]⟩ (.N 6136 ⟨8, [(2, 2), (1, 7)], 3, 3, 3, 4, 1, 7, [(1, 8), (2, 6)]⟩ (.L 6134 ⟨8, [(2, 2), (1, 5)], 3, 3, 3, 3, 1, 7, [(1, 8), (1, 8)]⟩) .E) (.L 6296 ⟨8, [(2, 8), (1, 5)], 3, 3, 3, 4, 1, 7, [(2, 5), (1, 5)]⟩)) (.N 6299 ⟨8, [(2, 8), (1, 8)], 3, 3, 3, 4, 1, 7, [(2, 7), (1, 7)]⟩ (.L 6298 ⟨8, [(2, 8), (1, 7)], 3, 3, 3, 4, 1, 7, [(2, 1), (1, 7)]⟩) (.L 6308 ⟨8, [(2, 8), (2, 8)], 4, 3, 3, 5, 1, 7, [(2, 7), (2, 7)]⟩)))))))

private def s16Tree_p1 : RankBst :=
  (.N 609 2 (.N 303 3 (.N 179 8 (.N 84 3 (.N 66 11 (.N 62 26 (.N 60 5 (.N 15 4 (.L 11 1) .E) (.L 61 6)) (.N 64 28 (.L 63 9) (.L 65 8))) (.N 80 42 (.N 78 19 (.N 77 14 (.L 67 20) .E) (.L 79 8)) (.N 82 18 (.L 81 7) (.L 83 3)))) (.N 162 3 (.N 98 2 (.N 96 2 (.N 95 3 (.L 94 2) .E) (.L 97 4)) (.N 100 2 (.L 99 3) (.L 101 3))) (.N 166 2 (.N 164 8 (.L 163 27) (.L 165 9)) (.N 168 22 (.L 167 19) (.L 169 14))))) (.N 268 5 (.N 198 3 (.N 184 2 (.N 182 19 (.N 181 41 (.L 180 9) .E) (.L 183 4)) (.N 196 3 (.L 186 2) (.L 197 3))) (.N 264 1 (.N 201 2 (.N 200 3 (.L 199 4) .E) (.L 203 2)) (.N 266 3 (.L 265 4) (.L 267 4)))) (.N 286 4 (.N 282 14 (.N 271 25 (.N 270 27 (.L 269 3) .E) (.L 281 25)) (.N 284 5 (.L 283 13) (.L 285 4))) (.N 299 3 (.N 288 3 (.L 287 3) (.L 298 2)) (.N 301 4 (.L 300 2) (.L 302 2)))))) (.N 487 8 (.N 400 4 (.N 372 10 (.N 368 24 (.N 366 4 (.N 305 3 (.L 304 2) .E) (.L 367 25)) (.N 370 10 (.L 369 25) (.L 371 24))) (.N 386 2 (.N 384 3 (.N 383 5 (.L 373 14) .E) (.L 385 2)) (.N 388 1 (.L 387 1) (.L 390 3)))) (.N 470 6 (.N 405 1 (.N 403 2 (.N 402 2 (.L 401 3) .E) (.L 404 1)) (.N 468 2 (.L 407 3) (.L 469 7))) (.N 474 1 (.N 472 5 (.L 471 7) (.L 473 29)) (.N 485 30 (.L 475 30) (.L 486 9))))) (.N 573 7 (.N 505 3 (.N 492 42 (.N 490 41 (.N 489 15 (.L 488 9) .E) (.L 491 27)) (.N 503 2 (.L 502 25) (.L 504 2))) (.N 509 3 (.N 507 2 (.L 506 2) (.L 508 2)) (.N 571 2 (.L 570 5) (.L 572 6)))) (.N 591 15 (.N 587 30 (.N 576 9 (.N 575 6 (.L 574 26) .E) (.L 577 7)) (.N 589 8 (.L 588 30) (.L 590 9))) (.N 605 25 (.N 594 9 (.L 592 8) (.L 604 42)) (.N 607 2 (.L 606 1) (.L 608 1))))))) (.N 2769 2 (.N 794 1 (.N 708 24 (.N 690 30 (.N 677 6 (.N 674 1 (.N 673 5 (.L 611 3) .E) (.L 675 2)) (.N 679 7 (.L 678 4) (.L 689 7))) (.N 695 27 (.N 693 5 (.N 692 30 (.L 691 29) .E) (.L 694 8)) (.N 706 9 (.L 696 9) (.L 707 42)))) (.N 777 23 (.N 713 2 (.N 711 1 (.N 710 1 (.L 709 25) .E) (.L 712 2)) (.N 775 10 (.L 774 3) (.L 776 27))) (.N 781 12 (.N 779 17 (.L 778 8) (.L 780 9)) (.N 792 19 (.L 791 13) (.L 793 12))))) (.N 2713 11 (.N 2666 2 (.N 2662 18 (.N 811 1 (.N 809 1 (.L 795 1) .E) (.L 2661 18)) (.N 2664 21 (.L 2663 38) (.L 2665 4))) (.N 2685 1 (.N 2668 2 (.L 2667 2) (.L 2681 1)) (.N 2702 1 (.L 2698 1) (.L 2712 10)))) (.N 2749 1 (.N 2718 8 (.N 2716 7 (.N 2715 32 (.L 2714 15) .E) (.L 2717 5)) (.N 2732 1 (.L 2719 1) (.L 2736 1))) (.N 2765 4 (.N 2763 15 (.L 2753 1) (.L 2764 5)) (.N 2767 3 (.L 2766 3) (.L 2768 2)))))) (.N 2921 13 (.N 2865 3 (.N 2817 6 (.N 2804 1 (.N 2787 1 (.N 2783 1 (.L 2770 1) .E) (.L 2800 1)) (.N 2815 6 (.L 2814 13) (.L 2816 31))) (.N 2834 1 (.N 2820 16 (.N 2819 8 (.L 2818 8) .E) (.L 2821 1)) (.N 2851 1 (.L 2838 1) (.L 2855 1)))) (.N 2889 1 (.N 2870 2 (.N 2868 14 (.N 2867 5 (.L 2866 32) .E) (.L 2869 33)) (.N 2872 1 (.L 2871 2) (.L 2885 1))) (.N 2917 9 (.N 2906 1 (.L 2902 1) (.L 2916 6)) (.N 2919 4 (.L 2918 8) (.L 2920 10))))) (.N 3004 1 (.N 2969 7 (.N 2953 1 (.N 2936 1 (.N 2923 1 (.L 2922 16) .E) (.L 2940 1)) (.N 2967 15 (.L 2957 1) (.L 2968 14))) (.N 2973 2 (.N 2971 3 (.L 2970 3) (.L 2972 4)) (.N 2987 1 (.L 2974 1) (.L 2991 1)))) (.N 3076 1 (.N 3072 13 (.N 3070 30 (.N 3069 30 (.L 3008 1) .E) (.L 3071 8)) (.N 3074 2 (.L 3073 38) (.L 3075 2))) (.N 3089 1 (.N 3087 1 (.L 3086 1) (.L 3088 1)) (.N 3091 1 (.L 3090 1) (.L 3092 1))))))))

private def s16Tree_p2 : RankBst :=
  (.N 4395 1 (.N 3375 13 (.N 3224 34 (.N 3144 1 (.N 3120 12 (.N 3107 1 (.N 3105 1 (.N 3104 1 (.L 3103 1) .E) (.L 3106 1)) (.N 3109 1 (.L 3108 1) (.L 3110 1))) (.N 3125 18 (.N 3123 19 (.N 3122 12 (.L 3121 4) .E) (.L 3124 15)) (.N 3127 1 (.L 3126 5) (.L 3140 1)))) (.N 3177 2 (.N 3173 13 (.N 3171 11 (.N 3161 1 (.L 3157 1) .E) (.L 3172 6)) (.N 3175 2 (.L 3174 3) (.L 3176 2))) (.N 3208 1 (.N 3191 1 (.L 3178 1) (.L 3195 1)) (.N 3222 33 (.L 3212 1) (.L 3223 17))))) (.N 3280 1 (.N 3263 1 (.N 3229 1 (.N 3227 29 (.N 3226 6 (.L 3225 35) .E) (.L 3228 21)) (.N 3246 1 (.L 3242 1) (.L 3259 1))) (.N 3276 35 (.N 3274 17 (.L 3273 15) (.L 3275 11)) (.N 3278 2 (.L 3277 2) (.L 3279 2)))) (.N 3328 10 (.N 3324 31 (.N 3310 1 (.N 3297 1 (.L 3293 1) .E) (.L 3314 1)) (.N 3326 6 (.L 3325 17) (.L 3327 35))) (.N 3344 1 (.N 3330 9 (.L 3329 34) (.L 3331 1)) (.N 3361 1 (.L 3348 1) (.L 3365 1)))))) (.N 3687 1 (.N 3432 3 (.N 3399 1 (.N 3380 2 (.N 3378 3 (.N 3377 3 (.L 3376 33) .E) (.L 3379 2)) (.N 3382 1 (.L 3381 2) (.L 3395 1))) (.N 3428 5 (.N 3426 7 (.N 3416 1 (.L 3412 1) .E) (.L 3427 7)) (.N 3430 4 (.L 3429 40) (.L 3431 4)))) (.N 3632 2 (.N 3467 1 (.N 3450 1 (.N 3446 1 (.L 3433 1) .E) (.L 3463 1)) (.N 3579 1 (.L 3528 1) (.L 3630 1))) (.N 3683 1 (.N 3681 1 (.L 3636 1) (.L 3682 1)) (.N 3685 1 (.L 3684 1) (.L 3686 1))))) (.N 4130 1 (.N 4092 1 (.N 3722 1 (.N 3705 1 (.N 3701 1 (.L 3688 1) .E) (.L 3718 1)) (.N 4090 1 (.L 4089 1) (.L 4091 1))) (.N 4096 1 (.N 4094 2 (.L 4093 1) (.L 4095 1)) (.N 4113 1 (.L 4109 1) (.L 4126 1)))) (.N 4297 2 (.N 4293 2 (.N 4191 1 (.N 4144 2 (.L 4140 1) .E) (.L 4195 1)) (.N 4295 2 (.L 4294 2) (.L 4296 2))) (.N 4313 1 (.N 4299 2 (.L 4298 2) (.L 4300 1)) (.N 4330 1 (.L 4317 1) (.L 4334 1))))))) (.N 8034 1 (.N 5162 2 (.N 4957 1 (.N 4552 1 (.N 4548 1 (.N 4499 2 (.N 4497 1 (.L 4446 1) .E) (.L 4503 1)) (.N 4550 1 (.L 4549 1) (.L 4551 1))) (.N 4572 1 (.N 4555 1 (.N 4554 1 (.L 4553 1) .E) (.L 4568 1)) (.N 4589 1 (.L 4585 1) (.L 4956 1)))) (.N 4993 1 (.N 4962 1 (.N 4960 1 (.N 4959 1 (.L 4958 1) .E) (.L 4961 2)) (.N 4976 1 (.L 4963 1) (.L 4980 1))) (.N 5058 1 (.N 5007 1 (.L 4997 1) (.L 5011 2)) (.N 5160 2 (.L 5062 1) (.L 5161 2))))) (.N 7915 34 (.N 5201 1 (.N 5167 1 (.N 5165 2 (.N 5164 2 (.L 5163 2) .E) (.L 5166 2)) (.N 5184 1 (.L 5180 1) (.L 5197 1))) (.N 7866 7 (.N 7864 12 (.L 7863 12) (.L 7865 21)) (.N 7868 31 (.L 7867 11) (.L 7914 16)))) (.N 7969 28 (.N 7965 31 (.N 7918 3 (.N 7917 3 (.L 7916 4) .E) (.L 7919 2)) (.N 7967 10 (.L 7966 16) (.L 7968 15))) (.N 8017 16 (.N 7971 39 (.L 7970 36) (.L 8016 13)) (.N 8019 6 (.L 8018 20) (.L 8020 6)))))) (.N 8275 15 (.N 8136 1 (.N 8085 1 (.N 8068 32 (.N 8053 1 (.N 8051 1 (.L 8036 1) .E) (.L 8067 11)) (.N 8070 9 (.L 8069 5) (.L 8071 33))) (.N 8119 6 (.N 8104 1 (.N 8102 1 (.L 8087 1) .E) (.L 8118 16)) (.N 8121 3 (.L 8120 36) (.L 8122 3)))) (.N 8187 1 (.N 8170 8 (.N 8155 1 (.N 8153 1 (.L 8138 1) .E) (.L 8169 32)) (.N 8172 5 (.L 8171 13) (.L 8173 4))) (.N 8271 4 (.N 8204 1 (.L 8189 1) (.L 8206 1)) (.N 8273 18 (.L 8272 30) (.L 8274 30))))) (.N 8376 19 (.N 8326 2 (.N 8322 6 (.N 8306 1 (.N 8291 1 (.L 8289 1) .E) (.L 8308 1)) (.N 8324 4 (.L 8323 14) (.L 8325 3))) (.N 8359 1 (.N 8342 1 (.L 8340 1) (.L 8357 1)) (.N 8374 7 (.L 8373 28) (.L 8375 34)))) (.N 8427 35 (.N 8410 1 (.N 8393 1 (.N 8391 1 (.L 8377 15) .E) (.L 8408 1)) (.N 8425 7 (.L 8424 10) (.L 8426 11))) (.N 8459 1 (.N 8442 1 (.L 8428 2) (.L 8444 1)) (.N 8475 5 (.L 8461 1) (.L 8476 28))))))))

private def s16Tree_p3 : RankBst :=
  (.N 13072 4 (.N 9396 1 (.N 8887 1 (.N 8629 7 (.N 8528 39 (.N 8510 1 (.N 8493 1 (.N 8479 26 (.L 8478 7) .E) (.L 8495 1)) (.N 8526 31 (.L 8512 1) (.L 8527 22))) (.N 8579 6 (.N 8577 13 (.N 8530 2 (.L 8529 3) .E) (.L 8578 33)) (.N 8581 20 (.L 8580 9) (.L 8628 18)))) (.N 8786 1 (.N 8782 1 (.N 8632 2 (.N 8631 17 (.L 8630 7) .E) (.L 8781 1)) (.N 8784 1 (.L 8783 1) (.L 8785 1))) (.N 8883 1 (.N 8834 2 (.L 8832 1) (.L 8836 1)) (.N 8885 1 (.L 8884 1) (.L 8886 1))))) (.N 9193 1 (.N 8989 1 (.N 8985 2 (.N 8918 1 (.N 8903 1 (.L 8901 1) .E) (.L 8920 1)) (.N 8987 1 (.L 8986 1) (.L 8988 1))) (.N 9189 1 (.N 9020 1 (.N 9005 1 (.L 9003 1) .E) (.L 9022 1)) (.N 9191 1 (.L 9190 1) (.L 9192 1)))) (.N 9295 1 (.N 9291 1 (.N 9224 1 (.N 9209 1 (.L 9207 1) .E) (.L 9226 1)) (.N 9293 1 (.L 9292 1) (.L 9294 1))) (.N 9328 1 (.N 9311 1 (.L 9309 1) (.L 9326 1)) (.N 9394 1 (.L 9393 1) (.L 9395 1)))))) (.N 10057 1 (.N 9752 1 (.N 9650 1 (.N 9498 2 (.N 9496 2 (.N 9495 2 (.L 9397 1) .E) (.L 9497 2)) (.N 9648 1 (.L 9499 2) (.L 9649 1))) (.N 9701 2 (.N 9653 1 (.N 9652 1 (.L 9651 1) .E) (.L 9699 1)) (.N 9750 1 (.L 9703 1) (.L 9751 1)))) (.N 9854 1 (.N 9785 1 (.N 9768 1 (.N 9754 1 (.L 9753 1) .E) (.L 9770 1)) (.N 9852 2 (.L 9787 1) (.L 9853 1))) (.N 9872 1 (.N 9856 1 (.L 9855 1) (.L 9870 1)) (.N 9889 1 (.L 9887 1) (.L 10056 1))))) (.N 10260 1 (.N 10159 1 (.N 10076 1 (.N 10060 1 (.N 10059 1 (.L 10058 1) .E) (.L 10074 1)) (.N 10093 1 (.L 10091 1) (.L 10158 1))) (.N 10176 1 (.N 10161 1 (.L 10160 1) (.L 10162 1)) (.N 10193 1 (.L 10178 1) (.L 10195 1)))) (.N 10366 2 (.N 10362 2 (.N 10263 1 (.N 10262 1 (.L 10261 1) .E) (.L 10264 1)) (.N 10364 2 (.L 10363 2) (.L 10365 2))) (.N 13068 1 (.N 13066 6 (.L 13065 2) (.L 13067 5)) (.N 13070 8 (.L 13069 28) (.L 13071 11))))))) (.N 13375 10 (.N 13224 11 (.N 13168 22 (.N 13120 17 (.N 13116 10 (.N 13099 5 (.N 13089 14 (.L 13082 4) .E) (.L 13106 3)) (.N 13118 9 (.L 13117 17) (.L 13119 32))) (.N 13140 1 (.N 13123 37 (.N 13122 8 (.L 13121 15) .E) (.L 13133 1)) (.N 13157 1 (.L 13150 1) (.L 13167 8)))) (.N 13201 1 (.N 13173 16 (.N 13171 28 (.N 13170 32 (.L 13169 31) .E) (.L 13172 13)) (.N 13184 5 (.L 13174 8) (.L 13191 1))) (.N 13220 14 (.N 13218 24 (.L 13208 1) (.L 13219 10)) (.N 13222 12 (.L 13221 16) (.L 13223 13))))) (.N 13310 2 (.N 13272 20 (.N 13259 1 (.N 13242 1 (.N 13235 1 (.L 13225 5) .E) (.L 13252 1)) (.N 13270 9 (.L 13269 6) (.L 13271 8))) (.N 13276 14 (.N 13274 13 (.L 13273 10) (.L 13275 6)) (.N 13293 2 (.L 13286 19) (.L 13303 3)))) (.N 13337 1 (.N 13324 16 (.N 13322 19 (.N 13321 9 (.L 13320 27) .E) (.L 13323 14)) (.N 13326 16 (.L 13325 13) (.L 13327 8))) (.N 13371 9 (.N 13354 1 (.L 13344 1) (.L 13361 1)) (.N 13373 13 (.L 13372 14) (.L 13374 8)))))) (.N 13497 25 (.N 13411 1 (.N 13393 2 (.N 13389 2 (.N 13378 9 (.N 13377 16 (.L 13376 18) .E) (.L 13388 19)) (.N 13391 3 (.L 13390 1) (.L 13392 1))) (.N 13407 1 (.N 13405 4 (.N 13395 3 (.L 13394 1) .E) (.L 13406 2)) (.N 13409 1 (.L 13408 3) (.L 13410 2)))) (.N 13480 30 (.N 13476 30 (.N 13474 7 (.N 13473 7 (.L 13412 3) .E) (.L 13475 29)) (.N 13478 29 (.L 13477 21) (.L 13479 16))) (.N 13493 42 (.N 13491 9 (.L 13490 9) (.L 13492 41)) (.N 13495 24 (.L 13494 38) (.L 13496 7))))) (.N 13541 1 (.N 13524 23 (.N 13511 2 (.N 13509 2 (.N 13508 3 (.L 13507 2) .E) (.L 13510 3)) (.N 13513 2 (.L 13512 3) (.L 13514 25))) (.N 13528 9 (.N 13526 29 (.L 13525 12) (.L 13527 13)) (.N 13530 11 (.L 13529 29) (.L 13531 19)))) (.N 13580 12 (.N 13576 12 (.N 13565 1 (.N 13558 1 (.L 13548 1) .E) (.L 13575 2)) (.N 13578 4 (.L 13577 11) (.L 13579 5))) (.N 13599 1 (.N 13582 30 (.L 13581 32) (.L 13592 30)) (.N 13616 1 (.L 13609 1) (.L 13626 10))))))))

private def s16Tree_p4 : RankBst :=
  (.N 15605 1 (.N 14245 1 (.N 13779 19 (.N 13684 30 (.N 13660 1 (.N 13632 32 (.N 13630 9 (.N 13629 12 (.L 13628 17) .E) (.L 13631 29)) (.N 13643 1 (.L 13633 13) (.L 13650 1))) (.N 13680 18 (.N 13678 28 (.N 13677 26 (.L 13667 1) .E) (.L 13679 11)) (.N 13682 3 (.L 13681 15) (.L 13683 15)))) (.N 13732 31 (.N 13728 8 (.N 13711 1 (.N 13701 1 (.L 13694 30) .E) (.L 13718 1)) (.N 13730 22 (.L 13729 2) (.L 13731 12))) (.N 13745 1 (.N 13734 32 (.L 13733 11) (.L 13735 4)) (.N 13762 1 (.L 13752 1) (.L 13769 1))))) (.N 13835 5 (.N 13803 1 (.N 13784 34 (.N 13782 6 (.N 13781 16 (.L 13780 16) .E) (.L 13783 31)) (.N 13786 14 (.L 13785 6) (.L 13796 3))) (.N 13831 17 (.N 13820 1 (.L 13813 1) (.L 13830 24)) (.N 13833 12 (.L 13832 10) (.L 13834 14)))) (.N 13985 1 (.N 13864 1 (.N 13847 1 (.N 13837 3 (.L 13836 3) .E) (.L 13854 1)) (.N 13932 3 (.L 13871 1) (.L 13983 3))) (.N 14087 1 (.N 14036 1 (.L 14034 2) (.L 14085 2)) (.N 14187 2 (.L 14136 2) (.L 14238 2)))))) (.N 14952 2 (.N 14697 1 (.N 14374 1 (.N 14340 1 (.N 14272 1 (.N 14262 1 (.L 14255 1) .E) (.L 14279 1)) (.N 14357 1 (.L 14347 1) (.L 14364 1))) (.N 14544 1 (.N 14442 1 (.N 14391 1 (.L 14381 1) .E) (.L 14493 1)) (.N 14595 1 (.L 14548 2) (.L 14599 2)))) (.N 14721 1 (.N 14702 1 (.N 14700 1 (.N 14699 1 (.L 14698 1) .E) (.L 14701 1)) (.N 14704 1 (.L 14703 1) (.L 14714 1))) (.N 14850 3 (.N 14738 1 (.L 14731 1) (.L 14799 2)) (.N 14901 2 (.L 14852 1) (.L 14903 1))))) (.N 15309 1 (.N 15146 1 (.N 15112 1 (.N 15054 2 (.N 15003 2 (.L 14954 1) .E) (.L 15105 2)) (.N 15129 1 (.L 15122 1) (.L 15139 1))) (.N 15231 1 (.N 15214 1 (.L 15207 1) (.L 15224 1)) (.N 15248 1 (.L 15241 1) (.L 15258 1)))) (.N 15567 1 (.N 15466 2 (.N 15415 2 (.N 15411 1 (.L 15360 1) .E) (.L 15462 1)) (.N 15565 1 (.L 15564 1) (.L 15566 1))) (.N 15571 1 (.N 15569 1 (.L 15568 1) (.L 15570 1)) (.N 15588 1 (.L 15581 1) (.L 15598 1))))))) (.N 18730 1 (.N 18491 1 (.N 18374 1 (.N 18320 2 (.N 18271 1 (.N 18269 2 (.N 18268 29 (.L 18267 23) .E) (.L 18270 11)) (.N 18318 17 (.L 18272 1) (.L 18319 5))) (.N 18370 11 (.N 18323 1 (.N 18322 1 (.L 18321 2) .E) (.L 18369 14)) (.N 18372 2 (.L 18371 2) (.L 18373 1)))) (.N 18455 1 (.N 18423 2 (.N 18421 3 (.N 18420 13 (.L 18375 1) .E) (.L 18422 2)) (.N 18438 1 (.L 18424 1) (.L 18440 1))) (.N 18473 2 (.N 18471 17 (.L 18457 1) (.L 18472 32)) (.N 18475 1 (.L 18474 1) (.L 18489 1))))) (.N 18591 1 (.N 18542 1 (.N 18524 2 (.N 18522 10 (.N 18508 1 (.L 18506 1) .E) (.L 18523 3)) (.N 18526 1 (.L 18525 1) (.L 18540 1))) (.N 18574 5 (.N 18559 1 (.L 18557 1) (.L 18573 16)) (.N 18576 1 (.L 18575 2) (.L 18577 1)))) (.N 18693 1 (.N 18676 13 (.N 18610 1 (.N 18608 1 (.L 18593 1) .E) (.L 18675 12)) (.N 18678 1 (.L 18677 2) (.L 18679 1))) (.N 18726 12 (.N 18710 1 (.L 18695 1) (.L 18712 1)) (.N 18728 2 (.L 18727 3) (.L 18729 1)))))) (.N 18933 1 (.N 18832 1 (.N 18781 1 (.N 18777 12 (.N 18761 1 (.N 18746 1 (.L 18744 1) .E) (.L 18763 1)) (.N 18779 2 (.L 18778 6) (.L 18780 1))) (.N 18828 4 (.N 18812 1 (.N 18797 1 (.L 18795 1) .E) (.L 18814 1)) (.N 18830 2 (.L 18829 3) (.L 18831 1)))) (.N 18883 1 (.N 18879 9 (.N 18863 1 (.N 18848 1 (.L 18846 1) .E) (.L 18865 1)) (.N 18881 2 (.L 18880 17) (.L 18882 1))) (.N 18916 1 (.N 18899 1 (.L 18897 1) (.L 18914 1)) (.N 18931 12 (.L 18930 14) (.L 18932 2))))) (.N 19190 1 (.N 19034 2 (.N 18984 3 (.N 18982 4 (.N 18981 13 (.L 18934 1) .E) (.L 18983 2)) (.N 19032 4 (.L 18985 1) (.L 19033 3))) (.N 19186 1 (.N 19036 1 (.L 19035 1) (.L 19185 1)) (.N 19188 1 (.L 19187 1) (.L 19189 1)))) (.N 19305 1 (.N 19288 2 (.N 19240 1 (.N 19238 1 (.L 19236 1) .E) (.L 19287 2)) (.N 19290 2 (.L 19289 2) (.L 19291 1))) (.N 19389 1 (.N 19322 1 (.L 19307 1) (.L 19324 1)) (.N 19391 1 (.L 19390 1) (.L 19392 1))))))))

private def s16Tree_p5 : RankBst :=
  (.N 23676 20 (.N 20563 2 (.N 20054 1 (.N 19699 1 (.N 19597 1 (.N 19593 1 (.N 19424 1 (.N 19409 1 (.L 19407 1) .E) (.L 19426 1)) (.N 19595 2 (.L 19594 1) (.L 19596 1))) (.N 19695 2 (.N 19628 1 (.N 19613 1 (.L 19611 1) .E) (.L 19630 1)) (.N 19697 2 (.L 19696 2) (.L 19698 1)))) (.N 19801 1 (.N 19797 1 (.N 19730 1 (.N 19715 1 (.L 19713 1) .E) (.L 19732 1)) (.N 19799 1 (.L 19798 1) (.L 19800 1))) (.N 19902 1 (.N 19900 3 (.L 19899 3) (.L 19901 2)) (.N 20052 1 (.L 19903 1) (.L 20053 1))))) (.N 20258 1 (.N 20156 2 (.N 20105 1 (.N 20057 1 (.N 20056 1 (.L 20055 1) .E) (.L 20103 1)) (.N 20154 2 (.L 20107 1) (.L 20155 2))) (.N 20189 1 (.N 20172 1 (.N 20158 1 (.L 20157 2) .E) (.L 20174 1)) (.N 20256 1 (.L 20191 1) (.L 20257 1)))) (.N 20462 2 (.N 20291 1 (.N 20274 1 (.N 20260 1 (.L 20259 1) .E) (.L 20276 1)) (.N 20460 1 (.L 20293 1) (.L 20461 1))) (.N 20480 1 (.N 20464 1 (.L 20463 1) (.L 20478 1)) (.N 20497 1 (.L 20495 1) (.L 20562 2)))))) (.N 23525 36 (.N 23469 28 (.N 20665 1 (.N 20582 1 (.N 20566 1 (.N 20565 1 (.L 20564 2) .E) (.L 20580 1)) (.N 20599 1 (.L 20597 1) (.L 20664 1))) (.N 20767 3 (.N 20668 1 (.N 20667 1 (.L 20666 1) .E) (.L 20766 3)) (.N 20769 1 (.L 20768 2) (.L 20770 1)))) (.N 23493 1 (.N 23474 5 (.N 23472 32 (.N 23471 15 (.L 23470 3) .E) (.L 23473 17)) (.N 23476 14 (.L 23475 11) (.L 23489 1))) (.N 23521 34 (.N 23510 1 (.L 23506 1) (.L 23520 21)) (.N 23523 32 (.L 23522 20) (.L 23524 6))))) (.N 23608 1 (.N 23573 31 (.N 23557 1 (.N 23540 1 (.N 23527 9 (.L 23526 8) .E) (.L 23544 1)) (.N 23571 8 (.L 23561 1) (.L 23572 6))) (.N 23577 6 (.N 23575 17 (.L 23574 9) (.L 23576 8)) (.N 23591 1 (.L 23578 4) (.L 23595 1)))) (.N 23629 14 (.N 23625 14 (.N 23623 27 (.N 23622 29 (.L 23612 1) .E) (.L 23624 8)) (.N 23627 19 (.L 23626 33) (.L 23628 22))) (.N 23663 1 (.N 23646 1 (.L 23642 1) (.L 23659 1)) (.N 23674 9 (.L 23673 11) (.L 23675 13))))))) (.N 24030 5 (.N 23879 29 (.N 23748 1 (.N 23724 16 (.N 23693 1 (.N 23679 10 (.N 23678 13 (.L 23677 33) .E) (.L 23680 14)) (.N 23710 1 (.L 23697 1) (.L 23714 1))) (.N 23729 4 (.N 23727 8 (.N 23726 7 (.L 23725 14) .E) (.L 23728 4)) (.N 23731 5 (.L 23730 3) (.L 23744 1)))) (.N 23781 27 (.N 23777 3 (.N 23775 4 (.N 23765 1 (.L 23761 1) .E) (.L 23776 4)) (.N 23779 10 (.L 23778 25) (.L 23780 24))) (.N 23812 3 (.N 23795 3 (.L 23782 25) (.L 23799 2)) (.N 23877 7 (.L 23816 2) (.L 23878 7))))) (.N 23935 19 (.N 23918 4 (.N 23884 30 (.N 23882 29 (.N 23881 21 (.L 23880 30) .E) (.L 23883 16)) (.N 23901 25 (.L 23897 42) (.L 23914 3))) (.N 23931 13 (.N 23929 12 (.L 23928 7) (.L 23930 18)) (.N 23933 8 (.L 23932 5) (.L 23934 11)))) (.N 23983 15 (.N 23979 10 (.N 23965 1 (.N 23952 1 (.L 23948 1) .E) (.L 23969 1)) (.N 23981 11 (.L 23980 12) (.L 23982 4))) (.N 23999 2 (.N 23985 32 (.L 23984 12) (.L 23986 19)) (.N 24016 2 (.L 24003 2) (.L 24020 2)))))) (.N 24173 1 (.N 24087 15 (.N 24054 1 (.N 24035 18 (.N 24033 12 (.N 24032 6 (.L 24031 7) .E) (.L 24034 26)) (.N 24037 13 (.L 24036 9) (.L 24050 1))) (.N 24083 18 (.N 24081 26 (.N 24071 1 (.L 24067 1) .E) (.L 24082 11)) (.N 24085 6 (.L 24084 18) (.L 24086 13)))) (.N 24135 12 (.N 24122 1 (.N 24105 1 (.N 24101 1 (.L 24088 30) .E) (.L 24118 1)) (.N 24133 33 (.L 24132 31) (.L 24134 39))) (.N 24139 3 (.N 24137 34 (.L 24136 14) (.L 24138 3)) (.N 24156 1 (.L 24152 1) (.L 24169 1))))) (.N 24238 14 (.N 24203 30 (.N 24187 8 (.N 24185 27 (.N 24184 5 (.L 24183 3) .E) (.L 24186 2)) (.N 24189 9 (.L 24188 6) (.L 24190 7))) (.N 24234 8 (.N 24220 25 (.L 24207 9) (.L 24224 2)) (.N 24236 21 (.L 24235 15) (.L 24237 40)))) (.N 24387 38 (.N 24258 1 (.N 24241 35 (.N 24240 37 (.L 24239 5) .E) (.L 24254 1)) (.N 24275 1 (.L 24271 1) (.L 24336 23))) (.N 24489 24 (.N 24440 1 (.L 24438 14) (.L 24444 1)) (.N 24491 1 (.L 24490 2) (.L 24492 1))))))))

private def s16Tree_p6 : RankBst :=
  (.N 29079 18 (.N 25968 1 (.N 25142 1 (.N 24934 1 (.N 24898 1 (.N 24513 1 (.N 24496 1 (.N 24495 1 (.L 24494 1) .E) (.L 24509 1)) (.N 24530 1 (.L 24526 1) (.L 24897 1))) (.N 24903 1 (.N 24901 1 (.N 24900 1 (.L 24899 1) .E) (.L 24902 1)) (.N 24917 1 (.L 24904 1) (.L 24921 1)))) (.N 25104 1 (.N 25003 2 (.N 24952 2 (.N 24948 1 (.L 24938 1) .E) (.L 24999 1)) (.N 25102 1 (.L 25101 1) (.L 25103 1))) (.N 25108 1 (.N 25106 1 (.L 25105 1) (.L 25107 1)) (.N 25125 1 (.L 25121 1) (.L 25138 1))))) (.N 25397 1 (.N 25359 1 (.N 25311 1 (.N 25305 2 (.N 25254 2 (.L 25203 2) .E) (.L 25307 1)) (.N 25357 2 (.L 25356 3) (.L 25358 1))) (.N 25363 1 (.N 25361 1 (.L 25360 1) (.L 25362 1)) (.N 25380 1 (.L 25376 1) (.L 25393 1)))) (.N 25784 1 (.N 25768 1 (.N 25766 1 (.N 25765 1 (.L 25764 1) .E) (.L 25767 1)) (.N 25770 1 (.L 25769 1) (.L 25771 1))) (.N 25815 1 (.N 25801 1 (.L 25788 1) (.L 25805 1)) (.N 25866 1 (.L 25819 2) (.L 25870 2)))))) (.N 28826 31 (.N 28722 5 (.N 25992 1 (.N 25973 1 (.N 25971 1 (.N 25970 1 (.L 25969 1) .E) (.L 25972 1)) (.N 25975 1 (.L 25974 1) (.L 25988 1))) (.N 28673 15 (.N 28671 28 (.N 26009 1 (.L 26005 1) .E) (.L 28672 3)) (.N 28675 17 (.L 28674 32) (.L 28676 5)))) (.N 28776 9 (.N 28727 13 (.N 28725 9 (.N 28724 26 (.L 28723 11) .E) (.L 28726 11)) (.N 28774 6 (.L 28773 8) (.L 28775 31))) (.N 28808 1 (.N 28791 1 (.L 28777 17) (.L 28793 1)) (.N 28824 29 (.L 28810 1) (.L 28825 16))))) (.N 28927 4 (.N 28877 13 (.N 28859 1 (.N 28842 1 (.N 28828 33 (.L 28827 14) .E) (.L 28844 1)) (.N 28875 11 (.L 28861 1) (.L 28876 15))) (.N 28895 1 (.N 28879 33 (.L 28878 14) (.L 28893 1)) (.N 28912 1 (.L 28910 1) (.L 28926 1)))) (.N 28978 14 (.N 28946 5 (.N 28930 5 (.N 28929 4 (.L 28928 3) .E) (.L 28944 14)) (.N 28963 4 (.L 28961 3) (.L 28977 20))) (.N 28995 2 (.N 28980 19 (.L 28979 7) (.L 28981 7)) (.N 29012 2 (.L 28997 3) (.L 29014 3))))))) (.N 29644 1 (.N 29269 1 (.N 29181 10 (.N 29130 28 (.N 29097 1 (.N 29082 30 (.N 29081 18 (.L 29080 30) .E) (.L 29083 38)) (.N 29114 1 (.L 29099 1) (.L 29116 1))) (.N 29148 9 (.N 29133 7 (.N 29132 3 (.L 29131 7) .E) (.L 29134 15)) (.N 29165 2 (.L 29150 9) (.L 29167 3)))) (.N 29232 21 (.N 29199 1 (.N 29184 4 (.N 29183 11 (.L 29182 12) .E) (.L 29185 15)) (.N 29216 1 (.L 29201 1) (.L 29218 1))) (.N 29236 20 (.N 29234 34 (.L 29233 7) (.L 29235 12)) (.N 29252 1 (.L 29250 1) (.L 29267 1))))) (.N 29386 33 (.N 29318 1 (.N 29287 4 (.N 29285 5 (.N 29284 11 (.L 29283 15) .E) (.L 29286 6)) (.N 29301 1 (.L 29289 3) (.L 29303 1))) (.N 29336 6 (.N 29334 8 (.L 29320 1) (.L 29335 10)) (.N 29338 31 (.L 29337 12) (.L 29385 13)))) (.N 29589 15 (.N 29437 5 (.N 29389 31 (.N 29388 17 (.L 29387 6) .E) (.L 29436 29)) (.N 29439 7 (.L 29438 27) (.L 29440 8))) (.N 29593 1 (.N 29591 1 (.L 29590 17) (.L 29592 2)) (.N 29640 14 (.L 29594 1) (.L 29642 1)))))) (.N 30134 1 (.N 29830 1 (.N 29728 1 (.N 29695 1 (.N 29693 1 (.N 29692 7 (.L 29691 41) .E) (.L 29694 1)) (.N 29711 1 (.L 29709 1) (.L 29726 1))) (.N 29797 1 (.N 29795 1 (.N 29794 9 (.L 29793 27) .E) (.L 29796 1)) (.N 29813 1 (.L 29811 1) (.L 29828 1)))) (.N 30034 1 (.N 30001 1 (.N 29999 1 (.N 29998 1 (.L 29997 23) .E) (.L 30000 1)) (.N 30017 1 (.L 30015 1) (.L 30032 1))) (.N 30102 1 (.N 30100 1 (.L 30099 38) (.L 30101 1)) (.N 30117 1 (.L 30103 1) (.L 30119 1))))) (.N 30461 1 (.N 30305 2 (.N 30204 1 (.N 30202 1 (.N 30201 14 (.L 30136 1) .E) (.L 30203 1)) (.N 30303 24 (.L 30205 1) (.L 30304 1))) (.N 30457 2 (.N 30307 1 (.L 30306 1) (.L 30456 2)) (.N 30459 2 (.L 30458 1) (.L 30460 1)))) (.N 30576 1 (.N 30559 2 (.N 30511 1 (.N 30509 1 (.L 30507 1) .E) (.L 30558 2)) (.N 30561 1 (.L 30560 1) (.L 30562 1))) (.N 30660 2 (.N 30593 1 (.L 30578 1) (.L 30595 1)) (.N 30662 1 (.L 30661 2) (.L 30663 1))))))))

private def s16Tree_p7 : RankBst :=
  (.N 34148 2 (.N 33975 3 (.N 33875 26 (.N 30970 1 (.N 30868 1 (.N 30864 2 (.N 30695 1 (.N 30680 1 (.L 30678 1) .E) (.L 30697 1)) (.N 30866 1 (.L 30865 1) (.L 30867 1))) (.N 30966 2 (.N 30899 1 (.N 30884 1 (.L 30882 1) .E) (.L 30901 1)) (.N 30968 1 (.L 30967 1) (.L 30969 1)))) (.N 31072 1 (.N 31068 2 (.N 31001 1 (.N 30986 1 (.L 30984 1) .E) (.L 31003 1)) (.N 31070 1 (.L 31069 1) (.L 31071 1))) (.N 31173 1 (.N 31171 1 (.L 31170 3) (.L 31172 2)) (.N 33873 5 (.L 31174 1) (.L 33874 6))))) (.N 33910 4 (.N 33893 42 (.N 33880 20 (.N 33878 8 (.N 33877 28 (.L 33876 9) .E) (.L 33879 11)) (.N 33891 19 (.L 33890 14) (.L 33892 8))) (.N 33897 3 (.N 33895 18 (.L 33894 7) (.L 33896 3)) (.N 33908 3 (.L 33907 2) (.L 33909 2)))) (.N 33928 11 (.N 33924 26 (.N 33913 2 (.N 33912 3 (.L 33911 2) .E) (.L 33914 3)) (.N 33926 15 (.L 33925 11) (.L 33927 15))) (.N 33941 3 (.N 33930 5 (.L 33929 13) (.L 33931 14)) (.N 33958 1 (.L 33942 1) (.L 33959 1)))))) (.N 34078 4 (.N 34012 4 (.N 33993 9 (.N 33980 19 (.N 33978 9 (.N 33977 8 (.L 33976 27) .E) (.L 33979 2)) (.N 33982 14 (.L 33981 22) (.L 33992 8))) (.N 33999 2 (.N 33996 4 (.N 33995 19 (.L 33994 41) .E) (.L 33997 2)) (.N 34010 3 (.L 34009 3) (.L 34011 3)))) (.N 34031 3 (.N 34027 1 (.N 34016 2 (.N 34014 2 (.L 34013 3) .E) (.L 34026 6)) (.N 34029 4 (.L 34028 8) (.L 34030 10))) (.N 34044 25 (.N 34033 4 (.L 34032 6) (.L 34043 25)) (.N 34061 2 (.L 34060 3) (.L 34077 1))))) (.N 34113 2 (.N 34096 13 (.N 34083 27 (.N 34081 5 (.N 34080 4 (.L 34079 3) .E) (.L 34082 3)) (.N 34094 25 (.L 34084 25) (.L 34095 14))) (.N 34100 3 (.N 34098 4 (.L 34097 5) (.L 34099 4)) (.N 34111 2 (.L 34101 3) (.L 34112 3)))) (.N 34131 14 (.N 34118 3 (.N 34116 3 (.N 34115 2 (.L 34114 4) .E) (.L 34117 2)) (.N 34129 20 (.L 34128 9) (.L 34130 13))) (.N 34135 19 (.N 34133 7 (.L 34132 33) (.L 34134 6)) (.N 34146 3 (.L 34145 42) (.L 34147 1))))))) (.N 34351 1 (.N 34281 2 (.N 34184 24 (.N 34166 1 (.N 34162 4 (.N 34151 1 (.N 34150 2 (.L 34149 1) .E) (.L 34152 3)) (.N 34164 1 (.L 34163 3) (.L 34165 2))) (.N 34180 25 (.N 34169 3 (.N 34168 1 (.L 34167 2) .E) (.L 34179 4)) (.N 34182 25 (.L 34181 24) (.L 34183 10)))) (.N 34203 3 (.N 34198 2 (.N 34196 5 (.N 34186 14 (.L 34185 10) .E) (.L 34197 3)) (.N 34200 1 (.L 34199 2) (.L 34201 1))) (.N 34216 2 (.N 34214 3 (.L 34213 4) (.L 34215 2)) (.N 34218 1 (.L 34217 1) (.L 34220 3))))) (.N 34316 2 (.N 34299 9 (.N 34286 29 (.N 34284 7 (.N 34283 6 (.L 34282 7) .E) (.L 34285 5)) (.N 34288 30 (.L 34287 1) (.L 34298 30))) (.N 34303 41 (.N 34301 9 (.L 34300 8) (.L 34302 15)) (.N 34305 42 (.L 34304 27) (.L 34315 25)))) (.N 34334 3 (.N 34321 2 (.N 34319 2 (.N 34318 3 (.L 34317 2) .E) (.L 34320 2)) (.N 34332 28 (.L 34322 3) (.L 34333 18))) (.N 34338 32 (.N 34336 15 (.L 34335 30) (.L 34337 18)) (.N 34349 13 (.L 34339 30) (.L 34350 1)))))) (.N 34424 3 (.N 34387 26 (.N 34369 1 (.N 34356 1 (.N 34354 1 (.N 34353 1 (.L 34352 1) .E) (.L 34355 2)) (.N 34367 1 (.L 34366 1) (.L 34368 1))) (.N 34383 5 (.N 34372 1 (.N 34371 1 (.L 34370 1) .E) (.L 34373 1)) (.N 34385 6 (.L 34384 2) (.L 34386 7)))) (.N 34405 8 (.N 34401 30 (.N 34390 7 (.N 34389 9 (.L 34388 6) .E) (.L 34400 30)) (.N 34403 9 (.L 34402 8) (.L 34404 15))) (.N 34419 1 (.N 34417 42 (.L 34407 9) (.L 34418 25)) (.N 34421 1 (.L 34420 2) (.L 34422 2))))) (.N 34491 4 (.N 34451 30 (.N 34438 26 (.N 34436 11 (.N 34435 28 (.L 34434 5) .E) (.L 34437 7)) (.N 34440 9 (.L 34439 3) (.L 34441 7))) (.N 34486 5 (.N 34468 42 (.L 34452 30) (.L 34469 25)) (.N 34488 2 (.L 34487 1) (.L 34490 6)))) (.N 34509 9 (.N 34505 30 (.N 34503 30 (.N 34502 7 (.L 34492 7) .E) (.L 34504 29)) (.N 34507 8 (.L 34506 5) (.L 34508 27))) (.N 34522 25 (.N 34520 42 (.L 34519 9) (.L 34521 24)) (.N 34524 1 (.L 34523 1) (.L 34525 2))))))))

private def s16Tree_p8 : RankBst :=
  (.N 36121 1 (.N 35165 1 (.N 34645 12 (.N 34592 17 (.N 34553 19 (.N 34540 31 (.N 34538 6 (.N 34537 10 (.L 34536 8) .E) (.L 34539 12)) (.N 34542 9 (.L 34541 11) (.L 34543 4))) (.N 34588 10 (.N 34571 1 (.N 34570 1 (.L 34554 1) .E) (.L 34587 3)) (.N 34590 23 (.L 34589 27) (.L 34591 8)))) (.N 34624 1 (.N 34606 12 (.N 34604 13 (.N 34594 12 (.L 34593 9) .E) (.L 34605 19)) (.N 34608 1 (.L 34607 1) (.L 34622 1))) (.N 34641 7 (.N 34639 21 (.L 34638 29) (.L 34640 16)) (.N 34643 34 (.L 34642 31) (.L 34644 14))))) (.N 34944 6 (.N 34792 5 (.N 34740 7 (.N 34672 1 (.N 34656 19 (.L 34655 13) .E) (.L 34673 1)) (.N 34742 5 (.L 34741 18) (.L 34791 15))) (.N 34844 31 (.N 34842 8 (.L 34793 6) (.L 34843 22)) (.N 34894 27 (.L 34893 8) (.L 34895 14)))) (.N 35046 14 (.N 35012 1 (.N 34995 21 (.N 34946 8 (.L 34945 9) .E) (.L 34996 37)) (.N 35029 1 (.L 35013 1) (.L 35030 1))) (.N 35080 1 (.N 35063 1 (.L 35047 14) (.L 35064 1)) (.N 35148 12 (.L 35081 1) (.L 35149 13)))))) (.N 35710 1 (.N 35356 1 (.N 35234 1 (.N 35200 35 (.N 35183 1 (.N 35182 1 (.L 35166 1) .E) (.L 35199 40)) (.N 35217 1 (.L 35216 1) (.L 35233 1))) (.N 35302 23 (.N 35254 1 (.N 35251 12 (.L 35250 33) .E) (.L 35301 15)) (.N 35352 26 (.L 35305 1) (.L 35353 28)))) (.N 35509 1 (.N 35455 16 (.N 35407 1 (.N 35404 12 (.L 35403 14) .E) (.L 35454 19)) (.N 35505 41 (.L 35458 1) (.L 35506 38))) (.N 35658 1 (.N 35608 1 (.L 35607 1) (.L 35609 1)) (.N 35660 1 (.L 35659 1) (.L 35709 1))))) (.N 35931 1 (.N 35863 1 (.N 35811 1 (.N 35761 2 (.N 35760 2 (.L 35711 1) .E) (.L 35762 2)) (.N 35813 1 (.L 35812 1) (.L 35862 1))) (.N 35897 1 (.N 35880 1 (.L 35879 1) (.L 35896 1)) (.N 35914 1 (.L 35913 1) (.L 35930 1)))) (.N 36066 1 (.N 36032 1 (.N 36015 1 (.N 35948 1 (.L 35947 1) .E) (.L 36016 1)) (.N 36049 1 (.L 36033 1) (.L 36050 1))) (.N 36100 1 (.N 36083 1 (.L 36067 1) (.L 36084 1)) (.N 36117 1 (.L 36101 1) (.L 36118 1))))))) (.N 39385 1 (.N 39197 1 (.N 39077 5 (.N 36274 1 (.N 36220 1 (.N 36172 1 (.N 36169 2 (.L 36168 2) .E) (.L 36219 1)) (.N 36270 1 (.L 36223 1) (.L 36271 1))) (.N 36373 2 (.N 36325 1 (.N 36322 1 (.L 36321 1) .E) (.L 36372 2)) (.N 39075 2 (.L 36376 1) (.L 39076 11)))) (.N 39131 1 (.N 39127 8 (.N 39080 1 (.N 39079 1 (.L 39078 32) .E) (.L 39126 9)) (.N 39129 3 (.L 39128 20) (.L 39130 1))) (.N 39179 31 (.N 39177 19 (.L 39132 2) (.L 39178 16)) (.N 39181 1 (.L 39180 6) (.L 39195 1))))) (.N 39297 1 (.N 39248 1 (.N 39230 20 (.N 39228 29 (.N 39214 1 (.L 39212 1) .E) (.L 39229 11)) (.N 39232 1 (.L 39231 37) (.L 39246 1))) (.N 39280 32 (.N 39265 1 (.L 39263 1) (.L 39279 22)) (.N 39282 1 (.L 39281 13) (.L 39283 1)))) (.N 39348 1 (.N 39331 37 (.N 39316 1 (.N 39314 1 (.L 39299 1) .E) (.L 39330 32)) (.N 39333 1 (.L 39332 4) (.L 39334 1))) (.N 39381 14 (.N 39365 1 (.L 39350 1) (.L 39367 1)) (.N 39383 18 (.L 39382 8) (.L 39384 1)))))) (.N 39639 1 (.N 39538 1 (.N 39487 1 (.N 39483 12 (.N 39416 1 (.N 39401 1 (.L 39399 1) .E) (.L 39418 1)) (.N 39485 12 (.L 39484 4) (.L 39486 1))) (.N 39534 17 (.N 39518 1 (.N 39503 1 (.L 39501 1) .E) (.L 39520 1)) (.N 39536 7 (.L 39535 12) (.L 39537 1)))) (.N 39589 1 (.N 39585 16 (.N 39569 1 (.N 39554 1 (.L 39552 1) .E) (.L 39571 1)) (.N 39587 34 (.L 39586 6) (.L 39588 1))) (.N 39622 1 (.N 39605 1 (.L 39603 1) (.L 39620 1)) (.N 39637 7 (.L 39636 9) (.L 39638 5))))) (.N 39739 4 (.N 39690 1 (.N 39673 1 (.N 39656 1 (.N 39654 1 (.L 39640 1) .E) (.L 39671 1)) (.N 39688 28 (.L 39687 31) (.L 39689 16))) (.N 39707 1 (.N 39693 15 (.L 39691 10) (.L 39705 1)) (.N 39724 1 (.L 39722 1) (.L 39738 15)))) (.N 39840 29 (.N 39790 10 (.N 39742 1 (.N 39741 1 (.L 39740 3) .E) (.L 39789 13)) (.N 39792 1 (.L 39791 16) (.L 39793 1))) (.N 39844 1 (.N 39842 27 (.L 39841 10) (.L 39843 1)) (.N 40556 1 (.L 40554 1) (.L 40558 1))))))))

private def s16Tree : RankBst :=
  (.N 19393 1 (.N 8477 11 (.N 3093 1 s16Tree_p1 s16Tree_p2) (.N 13627 23 s16Tree_p3 s16Tree_p4)) (.N 30664 1 (.N 24493 1 s16Tree_p5 s16Tree_p6) (.N 34526 2 s16Tree_p7 s16Tree_p8)))

private def s16UpReg0 : SBUpBst :=
  (.N 363 ⟨7, [(1, 6)], 1, 2, 2, 1, 0, 5, [(1, 2)]⟩ (.N 113 ⟨2, [(1, 11)], 1, 2, 2, 1, 0, 6, [(1, 16)]⟩ (.N 15 ⟨15, [], 0, 1, 2, 1, 0, 13, [(1, 9)]⟩ (.N 7 ⟨7, [], 0, 1, 1, 0, 0, 5, []⟩ (.N 4 ⟨4, [], 0, 1, 2, 1, 0, 12, [(1, 7)]⟩ (.N 2 ⟨2, [], 0, 1, 2, 1, 0, 6, [(1, 7)]⟩ (.L 1 ⟨1, [], 0, 1, 2, 1, 0, 3, [(1, 7)]⟩) (.L 3 ⟨3, [], 0, 1, 2, 1, 0, 9, [(1, 7)]⟩)) (.N 6 ⟨6, [], 0, 1, 1, 0, 0, 2, []⟩ (.L 5 ⟨5, [], 0, 1, 2, 1, 0, 15, [(1, 7)]⟩) .E)) (.N 12 ⟨12, [], 0, 1, 2, 1, 0, 4, [(1, 9)]⟩ (.N 10 ⟨10, [], 0, 1, 1, 0, 0, 14, []⟩ (.L 9 ⟨9, [], 0, 1, 1, 0, 0, 11, []⟩) (.L 11 ⟨11, [], 0, 1, 2, 1, 0, 1, [(1, 9)]⟩)) (.N 14 ⟨14, [], 0, 1, 2, 1, 0, 10, [(1, 9)]⟩ (.L 13 ⟨13, [], 0, 1, 2, 1, 0, 7, [(1, 9)]⟩) .E))) (.N 62 ⟨1, [(1, 11)], 1, 2, 2, 1, 0, 3, [(1, 16)]⟩ (.N 58 ⟨1, [(1, 7)], 1, 2, 2, 1, 0, 3, [(1, 4)]⟩ (.N 54 ⟨1, [(1, 3)], 1, 2, 2, 2, 0, 3, [(2, 7)]⟩ (.L 16 ⟨16, [], 0, 1, 2, 1, 0, 16, [(1, 9)]⟩) (.L 57 ⟨1, [(1, 6)], 1, 2, 2, 1, 0, 3, [(1, 1)]⟩)) (.N 61 ⟨1, [(1, 10)], 1, 2, 2, 1, 0, 3, [(1, 13)]⟩ (.L 60 ⟨1, [(1, 9)], 1, 2, 2, 1, 0, 3, [(1, 10)]⟩) .E)) (.N 109 ⟨2, [(1, 7)], 1, 2, 2, 1, 0, 6, [(1, 4)]⟩ (.N 108 ⟨2, [(1, 6)], 1, 2, 2, 1, 0, 6, [(1, 1)]⟩ (.L 105 ⟨2, [(1, 3)], 1, 2, 2, 2, 0, 6, [(2, 7)]⟩) .E) (.N 112 ⟨2, [(1, 10)], 1, 2, 2, 1, 0, 6, [(1, 13)]⟩ (.L 111 ⟨2, [(1, 9)], 1, 2, 2, 1, 0, 6, [(1, 10)]⟩) .E)))) (.N 261 ⟨5, [(1, 6)], 1, 2, 2, 1, 0, 15, [(1, 1)]⟩ (.N 207 ⟨4, [(1, 3)], 1, 2, 2, 2, 0, 12, [(2, 7)]⟩ (.N 162 ⟨3, [(1, 9)], 1, 2, 2, 1, 0, 9, [(1, 10)]⟩ (.N 159 ⟨3, [(1, 6)], 1, 2, 2, 1, 0, 9, [(1, 1)]⟩ (.L 156 ⟨3, [(1, 3)], 1, 2, 2, 2, 0, 9, [(2, 7)]⟩) (.L 160 ⟨3, [(1, 7)], 1, 2, 2, 1, 0, 9, [(1, 4)]⟩)) (.N 164 ⟨3, [(1, 11)], 1, 2, 2, 1, 0, 9, [(1, 16)]⟩ (.L 163 ⟨3, [(1, 10)], 1, 2, 2, 1, 0, 9, [(1, 13)]⟩) .E)) (.N 214 ⟨4, [(1, 10)], 1, 2, 2, 1, 0, 12, [(1, 13)]⟩ (.N 211 ⟨4, [(1, 7)], 1, 2, 2, 1, 0, 12, [(1, 4)]⟩ (.L 210 ⟨4, [(1, 6)], 1, 2, 2, 1, 0, 12, [(1, 1)]⟩) (.L 213 ⟨4, [(1, 9)], 1, 2, 2, 1, 0, 12, [(1, 10)]⟩)) (.N 258 ⟨5, [(1, 3)], 1, 2, 2, 2, 0, 15, [(2, 7)]⟩ (.L 215 ⟨4, [(1, 11)], 1, 2, 2, 1, 0, 12, [(1, 16)]⟩) .E))) (.N 315 ⟨6, [(1, 9)], 1, 2, 2, 1, 0, 2, [(1, 11)]⟩ (.N 266 ⟨5, [(1, 11)], 1, 2, 2, 1, 0, 15, [(1, 16)]⟩ (.N 264 ⟨5, [(1, 9)], 1, 2, 2, 1, 0, 15, [(1, 10)]⟩ (.L 262 ⟨5, [(1, 7)], 1, 2, 2, 1, 0, 15, [(1, 4)]⟩) (.L 265 ⟨5, [(1, 10)], 1, 2, 2, 1, 0, 15, [(1, 13)]⟩)) (.N 313 ⟨6, [(1, 7)], 1, 2, 2, 1, 0, 2, [(1, 5)]⟩ (.L 312 ⟨6, [(1, 6)], 1, 2, 2, 1, 0, 2, [(1, 2)]⟩) .E)) (.N 330 ⟨6, [(2, 7)], 2, 2, 2, 2, 0, 2, [(2, 5)]⟩ (.N 329 ⟨6, [(2, 6)], 2, 2, 2, 2, 0, 2, [(2, 2)]⟩ (.L 316 ⟨6, [(1, 10)], 1, 2, 2, 1, 0, 2, [(1, 14)]⟩) .E) (.N 333 ⟨6, [(2, 10)], 2, 2, 2, 2, 0, 2, [(2, 14)]⟩ (.L 332 ⟨6, [(2, 9)], 2, 2, 2, 2, 0, 2, [(2, 11)]⟩) .E))))) (.N 571 ⟨11, [(1, 10)], 1, 2, 2, 1, 0, 1, [(1, 15)]⟩ (.N 485 ⟨9, [(2, 9)], 2, 2, 2, 2, 0, 11, [(2, 11)]⟩ (.N 384 ⟨7, [(2, 10)], 2, 2, 2, 2, 0, 5, [(2, 14)]⟩ (.N 380 ⟨7, [(2, 6)], 2, 2, 2, 2, 0, 5, [(2, 2)]⟩ (.N 366 ⟨7, [(1, 9)], 1, 2, 2, 1, 0, 5, [(1, 11)]⟩ (.L 364 ⟨7, [(1, 7)], 1, 2, 2, 1, 0, 5, [(1, 5)]⟩) (.L 367 ⟨7, [(1, 10)], 1, 2, 2, 1, 0, 5, [(1, 14)]⟩)) (.N 383 ⟨7, [(2, 9)], 2, 2, 2, 2, 0, 5, [(2, 11)]⟩ (.L 381 ⟨7, [(2, 7)], 2, 2, 2, 2, 0, 5, [(2, 5)]⟩) .E)) (.N 469 ⟨9, [(1, 10)], 1, 2, 2, 1, 0, 11, [(1, 14)]⟩ (.N 466 ⟨9, [(1, 7)], 1, 2, 2, 1, 0, 11, [(1, 5)]⟩ (.L 465 ⟨9, [(1, 6)], 1, 2, 2, 1, 0, 11, [(1, 2)]⟩) (.L 468 ⟨9, [(1, 9)], 1, 2, 2, 1, 0, 11, [(1, 11)]⟩)) (.N 483 ⟨9, [(2, 7)], 2, 2, 2, 2, 0, 11, [(2, 5)]⟩ (.L 482 ⟨9, [(2, 6)], 2, 2, 2, 2, 0, 11, [(2, 2)]⟩) .E))) (.N 534 ⟨10, [(2, 7)], 2, 2, 2, 2, 0, 14, [(2, 5)]⟩ (.N 519 ⟨10, [(1, 9)], 1, 2, 2, 1, 0, 14, [(1, 11)]⟩ (.N 516 ⟨10, [(1, 6)], 1, 2, 2, 1, 0, 14, [(1, 2)]⟩ (.L 486 ⟨9, [(2, 10)], 2, 2, 2, 2, 0, 11, [(2, 14)]⟩) (.L 517 ⟨10, [(1, 7)], 1, 2, 2, 1, 0, 14, [(1, 5)]⟩)) (.N 533 ⟨10, [(2, 6)], 2, 2, 2, 2, 0, 14, [(2, 2)]⟩ (.L 520 ⟨10, [(1, 10)], 1, 2, 2, 1, 0, 14, [(1, 14)]⟩) .E)) (.N 567 ⟨11, [(1, 6)], 1, 2, 2, 1, 0, 1, [(1, 3)]⟩ (.N 537 ⟨10, [(2, 10)], 2, 2, 2, 2, 0, 14, [(2, 14)]⟩ (.L 536 ⟨10, [(2, 9)], 2, 2, 2, 2, 0, 14, [(2, 11)]⟩) .E) (.N 570 ⟨11, [(1, 9)], 1, 2, 2, 1, 0, 1, [(1, 12)]⟩ (.L 568 ⟨11, [(1, 7)], 1, 2, 2, 1, 0, 1, [(1, 6)]⟩) .E)))) (.N 723 ⟨14, [(1, 9)], 1, 2, 2, 1, 0, 10, [(1, 12)]⟩ (.N 669 ⟨13, [(1, 6)], 1, 2, 2, 1, 0, 7, [(1, 3)]⟩ (.N 621 ⟨12, [(1, 9)], 1, 2, 2, 1, 0, 4, [(1, 12)]⟩ (.N 618 ⟨12, [(1, 6)], 1, 2, 2, 1, 0, 4, [(1, 3)]⟩ (.L 574 ⟨11, [(1, 13)], 1, 2, 2, 2, 0, 1, [(2, 9)]⟩) (.L 619 ⟨12, [(1, 7)], 1, 2, 2, 1, 0, 4, [(1, 6)]⟩)) (.N 625 ⟨12, [(1, 13)], 1, 2, 2, 2, 0, 4, [(2, 9)]⟩ (.L 622 ⟨12, [(1, 10)], 1, 2, 2, 1, 0, 4, [(1, 15)]⟩) .E)) (.N 676 ⟨13, [(1, 13)], 1, 2, 2, 2, 0, 7, [(2, 9)]⟩ (.N 672 ⟨13, [(1, 9)], 1, 2, 2, 1, 0, 7, [(1, 12)]⟩ (.L 670 ⟨13, [(1, 7)], 1, 2, 2, 1, 0, 7, [(1, 6)]⟩) (.L 673 ⟨13, [(1, 10)], 1, 2, 2, 1, 0, 7, [(1, 15)]⟩)) (.N 721 ⟨14, [(1, 7)], 1, 2, 2, 1, 0, 10, [(1, 6)]⟩ (.L 720 ⟨14, [(1, 6)], 1, 2, 2, 1, 0, 10, [(1, 3)]⟩) .E))) (.N 778 ⟨15, [(1, 13)], 1, 2, 2, 2, 0, 13, [(2, 9)]⟩ (.N 772 ⟨15, [(1, 7)], 1, 2, 2, 1, 0, 13, [(1, 6)]⟩ (.N 727 ⟨14, [(1, 13)], 1, 2, 2, 2, 0, 10, [(2, 9)]⟩ (.L 724 ⟨14, [(1, 10)], 1, 2, 2, 1, 0, 10, [(1, 15)]⟩) (.L 771 ⟨15, [(1, 6)], 1, 2, 2, 1, 0, 13, [(1, 3)]⟩)) (.N 775 ⟨15, [(1, 10)], 1, 2, 2, 1, 0, 13, [(1, 15)]⟩ (.L 774 ⟨15, [(1, 9)], 1, 2, 2, 1, 0, 13, [(1, 12)]⟩) .E)) (.N 825 ⟨16, [(1, 9)], 1, 2, 2, 1, 0, 16, [(1, 12)]⟩ (.N 823 ⟨16, [(1, 7)], 1, 2, 2, 1, 0, 16, [(1, 6)]⟩ (.L 822 ⟨16, [(1, 6)], 1, 2, 2, 1, 0, 16, [(1, 3)]⟩) .E) (.N 829 ⟨16, [(1, 13)], 1, 2, 2, 2, 0, 16, [(2, 9)]⟩ (.L 826 ⟨16, [(1, 10)], 1, 2, 2, 1, 0, 16, [(1, 15)]⟩) .E))))))

private def s16UpTop0 : SBUpBst :=
  (.N 367 ⟨7, [(1, 10)], 1, 2, 2, 1, 0, 5, [(1, 14)]⟩ (.N 162 ⟨3, [(1, 9)], 1, 2, 2, 1, 0, 9, [(1, 10)]⟩ (.N 16 ⟨16, [], 0, 1, 2, 1, 0, 16, [(1, 9)]⟩ (.N 12 ⟨12, [], 0, 1, 2, 1, 0, 4, [(1, 9)]⟩ (.N 10 ⟨10, [], 0, 1, 1, 0, 0, 14, []⟩ (.L 9 ⟨9, [], 0, 1, 1, 0, 0, 11, []⟩) (.L 11 ⟨11, [], 0, 1, 2, 1, 0, 1, [(1, 9)]⟩)) (.N 14 ⟨14, [], 0, 1, 2, 1, 0, 10, [(1, 9)]⟩ (.L 13 ⟨13, [], 0, 1, 2, 1, 0, 7, [(1, 9)]⟩) (.L 15 ⟨15, [], 0, 1, 2, 1, 0, 13, [(1, 9)]⟩))) (.N 111 ⟨2, [(1, 9)], 1, 2, 2, 1, 0, 6, [(1, 10)]⟩ (.N 61 ⟨1, [(1, 10)], 1, 2, 2, 1, 0, 3, [(1, 13)]⟩ (.L 60 ⟨1, [(1, 9)], 1, 2, 2, 1, 0, 3, [(1, 10)]⟩) (.L 62 ⟨1, [(1, 11)], 1, 2, 2, 1, 0, 3, [(1, 16)]⟩)) (.N 113 ⟨2, [(1, 11)], 1, 2, 2, 1, 0, 6, [(1, 16)]⟩ (.L 112 ⟨2, [(1, 10)], 1, 2, 2, 1, 0, 6, [(1, 13)]⟩) .E))) (.N 265 ⟨5, [(1, 10)], 1, 2, 2, 1, 0, 15, [(1, 13)]⟩ (.N 214 ⟨4, [(1, 10)], 1, 2, 2, 1, 0, 12, [(1, 13)]⟩ (.N 164 ⟨3, [(1, 11)], 1, 2, 2, 1, 0, 9, [(1, 16)]⟩ (.L 163 ⟨3, [(1, 10)], 1, 2, 2, 1, 0, 9, [(1, 13)]⟩) (.L 213 ⟨4, [(1, 9)], 1, 2, 2, 1, 0, 12, [(1, 10)]⟩)) (.N 264 ⟨5, [(1, 9)], 1, 2, 2, 1, 0, 15, [(1, 10)]⟩ (.L 215 ⟨4, [(1, 11)], 1, 2, 2, 1, 0, 12, [(1, 16)]⟩) .E)) (.N 332 ⟨6, [(2, 9)], 2, 2, 2, 2, 0, 2, [(2, 11)]⟩ (.N 315 ⟨6, [(1, 9)], 1, 2, 2, 1, 0, 2, [(1, 11)]⟩ (.L 266 ⟨5, [(1, 11)], 1, 2, 2, 1, 0, 15, [(1, 16)]⟩) (.L 316 ⟨6, [(1, 10)], 1, 2, 2, 1, 0, 2, [(1, 14)]⟩)) (.N 366 ⟨7, [(1, 9)], 1, 2, 2, 1, 0, 5, [(1, 11)]⟩ (.L 333 ⟨6, [(2, 10)], 2, 2, 2, 2, 0, 2, [(2, 14)]⟩) .E)))) (.N 622 ⟨12, [(1, 10)], 1, 2, 2, 1, 0, 4, [(1, 15)]⟩ (.N 520 ⟨10, [(1, 10)], 1, 2, 2, 1, 0, 14, [(1, 14)]⟩ (.N 469 ⟨9, [(1, 10)], 1, 2, 2, 1, 0, 11, [(1, 14)]⟩ (.N 384 ⟨7, [(2, 10)], 2, 2, 2, 2, 0, 5, [(2, 14)]⟩ (.L 383 ⟨7, [(2, 9)], 2, 2, 2, 2, 0, 5, [(2, 11)]⟩) (.L 468 ⟨9, [(1, 9)], 1, 2, 2, 1, 0, 11, [(1, 11)]⟩)) (.N 486 ⟨9, [(2, 10)], 2, 2, 2, 2, 0, 11, [(2, 14)]⟩ (.L 485 ⟨9, [(2, 9)], 2, 2, 2, 2, 0, 11, [(2, 11)]⟩) (.L 519 ⟨10, [(1, 9)], 1, 2, 2, 1, 0, 14, [(1, 11)]⟩))) (.N 571 ⟨11, [(1, 10)], 1, 2, 2, 1, 0, 1, [(1, 15)]⟩ (.N 537 ⟨10, [(2, 10)], 2, 2, 2, 2, 0, 14, [(2, 14)]⟩ (.L 536 ⟨10, [(2, 9)], 2, 2, 2, 2, 0, 14, [(2, 11)]⟩) (.L 570 ⟨11, [(1, 9)], 1, 2, 2, 1, 0, 1, [(1, 12)]⟩)) (.N 621 ⟨12, [(1, 9)], 1, 2, 2, 1, 0, 4, [(1, 12)]⟩ (.L 574 ⟨11, [(1, 13)], 1, 2, 2, 2, 0, 1, [(2, 9)]⟩) .E))) (.N 727 ⟨14, [(1, 13)], 1, 2, 2, 2, 0, 10, [(2, 9)]⟩ (.N 676 ⟨13, [(1, 13)], 1, 2, 2, 2, 0, 7, [(2, 9)]⟩ (.N 672 ⟨13, [(1, 9)], 1, 2, 2, 1, 0, 7, [(1, 12)]⟩ (.L 625 ⟨12, [(1, 13)], 1, 2, 2, 2, 0, 4, [(2, 9)]⟩) (.L 673 ⟨13, [(1, 10)], 1, 2, 2, 1, 0, 7, [(1, 15)]⟩)) (.N 724 ⟨14, [(1, 10)], 1, 2, 2, 1, 0, 10, [(1, 15)]⟩ (.L 723 ⟨14, [(1, 9)], 1, 2, 2, 1, 0, 10, [(1, 12)]⟩) .E)) (.N 825 ⟨16, [(1, 9)], 1, 2, 2, 1, 0, 16, [(1, 12)]⟩ (.N 775 ⟨15, [(1, 10)], 1, 2, 2, 1, 0, 13, [(1, 15)]⟩ (.L 774 ⟨15, [(1, 9)], 1, 2, 2, 1, 0, 13, [(1, 12)]⟩) (.L 778 ⟨15, [(1, 13)], 1, 2, 2, 2, 0, 13, [(2, 9)]⟩)) (.N 829 ⟨16, [(1, 13)], 1, 2, 2, 2, 0, 16, [(2, 9)]⟩ (.L 826 ⟨16, [(1, 10)], 1, 2, 2, 1, 0, 16, [(1, 15)]⟩) .E)))))

private def s16UpReg1 : SBUpBst :=
  (.N 329 ⟨6, [(2, 6)], 2, 2, 2, 3, 1, 5, [(2, 5)]⟩ (.N 164 ⟨3, [(1, 11)], 1, 2, 2, 2, 0, 16, [(2, 12)]⟩ (.N 106 ⟨2, [(1, 4)], 1, 2, 2, 2, 1, 15, [(1, 1)]⟩ (.N 10 ⟨10, [], 0, 1, 1, 1, 1, 11, []⟩ (.N 6 ⟨6, [], 0, 1, 1, 1, 1, 5, []⟩ (.N 4 ⟨4, [], 0, 1, 1, 1, 1, 2, []⟩ (.L 2 ⟨2, [], 0, 1, 2, 2, 1, 15, [(1, 7)]⟩) (.L 5 ⟨5, [], 0, 1, 2, 1, 0, 16, [(1, 3)]⟩)) (.N 9 ⟨9, [], 0, 1, 2, 1, 0, 16, [(1, 9)]⟩ (.L 7 ⟨7, [], 0, 1, 2, 1, 0, 16, [(1, 6)]⟩) .E)) (.N 13 ⟨13, [], 0, 1, 2, 1, 0, 16, [(1, 15)]⟩ (.N 12 ⟨12, [], 0, 1, 1, 1, 1, 14, []⟩ (.L 11 ⟨11, [], 0, 1, 2, 1, 0, 16, [(1, 12)]⟩) .E) (.N 16 ⟨16, [], 0, 1, 2, 2, 1, 4, [(1, 9)]⟩ (.L 14 ⟨14, [], 0, 1, 2, 2, 1, 1, [(1, 9)]⟩) .E))) (.N 114 ⟨2, [(1, 12)], 1, 2, 2, 2, 1, 15, [(1, 13)]⟩ (.N 111 ⟨2, [(1, 9)], 1, 2, 2, 2, 1, 7, [(1, 9)]⟩ (.N 108 ⟨2, [(1, 6)], 1, 2, 2, 2, 1, 15, [(1, 4)]⟩ (.L 107 ⟨2, [(1, 5)], 1, 2, 2, 2, 1, 7, [(1, 3)]⟩) (.L 109 ⟨2, [(1, 7)], 1, 2, 2, 2, 1, 7, [(1, 6)]⟩)) (.N 113 ⟨2, [(1, 11)], 1, 2, 2, 2, 1, 7, [(1, 12)]⟩ (.L 112 ⟨2, [(1, 10)], 1, 2, 2, 2, 1, 15, [(1, 10)]⟩) .E)) (.N 158 ⟨3, [(1, 5)], 1, 2, 2, 2, 0, 16, [(2, 3)]⟩ (.N 116 ⟨2, [(1, 14)], 1, 2, 2, 2, 1, 15, [(1, 16)]⟩ (.L 115 ⟨2, [(1, 13)], 1, 2, 2, 2, 1, 7, [(1, 15)]⟩) .E) (.N 162 ⟨3, [(1, 9)], 1, 2, 2, 2, 0, 16, [(2, 9)]⟩ (.L 160 ⟨3, [(1, 7)], 1, 2, 2, 2, 0, 16, [(2, 6)]⟩) .E)))) (.N 231 ⟨4, [(2, 10)], 2, 2, 2, 3, 1, 2, [(2, 11)]⟩ (.N 214 ⟨4, [(1, 10)], 1, 2, 2, 2, 1, 2, [(1, 11)]⟩ (.N 210 ⟨4, [(1, 6)], 1, 2, 2, 2, 1, 2, [(1, 5)]⟩ (.N 208 ⟨4, [(1, 4)], 1, 2, 2, 2, 1, 2, [(1, 2)]⟩ (.L 166 ⟨3, [(1, 13)], 1, 2, 2, 2, 0, 16, [(2, 15)]⟩) (.L 209 ⟨4, [(1, 5)], 1, 2, 2, 2, 1, 10, [(1, 3)]⟩)) (.N 213 ⟨4, [(1, 9)], 1, 2, 2, 2, 1, 10, [(1, 9)]⟩ (.L 211 ⟨4, [(1, 7)], 1, 2, 2, 2, 1, 10, [(1, 6)]⟩) .E)) (.N 217 ⟨4, [(1, 13)], 1, 2, 2, 2, 1, 10, [(1, 15)]⟩ (.N 216 ⟨4, [(1, 12)], 1, 2, 2, 2, 1, 2, [(1, 14)]⟩ (.L 215 ⟨4, [(1, 11)], 1, 2, 2, 2, 1, 10, [(1, 12)]⟩) .E) (.N 227 ⟨4, [(2, 6)], 2, 2, 2, 3, 1, 2, [(2, 5)]⟩ (.L 225 ⟨4, [(2, 4)], 2, 2, 2, 3, 1, 2, [(2, 2)]⟩) .E))) (.N 315 ⟨6, [(1, 9)], 1, 2, 2, 2, 1, 13, [(1, 9)]⟩ (.N 311 ⟨6, [(1, 5)], 1, 2, 2, 2, 1, 13, [(1, 3)]⟩ (.N 310 ⟨6, [(1, 4)], 1, 2, 2, 2, 1, 5, [(1, 2)]⟩ (.L 233 ⟨4, [(2, 12)], 2, 2, 2, 3, 1, 2, [(2, 14)]⟩) .E) (.N 313 ⟨6, [(1, 7)], 1, 2, 2, 2, 1, 13, [(1, 6)]⟩ (.L 312 ⟨6, [(1, 6)], 1, 2, 2, 2, 1, 5, [(1, 5)]⟩) .E)) (.N 318 ⟨6, [(1, 12)], 1, 2, 2, 2, 1, 5, [(1, 14)]⟩ (.N 317 ⟨6, [(1, 11)], 1, 2, 2, 2, 1, 13, [(1, 12)]⟩ (.L 316 ⟨6, [(1, 10)], 1, 2, 2, 2, 1, 5, [(1, 11)]⟩) .E) (.N 327 ⟨6, [(2, 4)], 2, 2, 2, 3, 1, 5, [(2, 2)]⟩ (.L 319 ⟨6, [(1, 13)], 1, 2, 2, 2, 1, 13, [(1, 15)]⟩) .E))))) (.N 625 ⟨12, [(1, 13)], 1, 2, 2, 2, 1, 6, [(1, 16)]⟩ (.N 531 ⟨10, [(2, 4)], 2, 2, 2, 3, 1, 11, [(2, 2)]⟩ (.N 517 ⟨10, [(1, 7)], 1, 2, 2, 2, 1, 3, [(1, 7)]⟩ (.N 514 ⟨10, [(1, 4)], 1, 2, 2, 2, 1, 11, [(1, 2)]⟩ (.N 335 ⟨6, [(2, 12)], 2, 2, 2, 3, 1, 5, [(2, 14)]⟩ (.L 333 ⟨6, [(2, 10)], 2, 2, 2, 3, 1, 5, [(2, 11)]⟩) (.L 513 ⟨10, [(1, 3)], 1, 2, 2, 2, 1, 3, [(1, 1)]⟩)) (.N 516 ⟨10, [(1, 6)], 1, 2, 2, 2, 1, 11, [(1, 5)]⟩ (.L 515 ⟨10, [(1, 5)], 1, 2, 2, 2, 1, 3, [(1, 4)]⟩) .E)) (.N 521 ⟨10, [(1, 11)], 1, 2, 2, 2, 1, 3, [(1, 13)]⟩ (.N 520 ⟨10, [(1, 10)], 1, 2, 2, 2, 1, 11, [(1, 11)]⟩ (.L 519 ⟨10, [(1, 9)], 1, 2, 2, 2, 1, 3, [(1, 10)]⟩) .E) (.N 523 ⟨10, [(1, 13)], 1, 2, 2, 2, 1, 3, [(1, 16)]⟩ (.L 522 ⟨10, [(1, 12)], 1, 2, 2, 2, 1, 11, [(1, 14)]⟩) .E))) (.N 618 ⟨12, [(1, 6)], 1, 2, 2, 2, 1, 14, [(1, 5)]⟩ (.N 615 ⟨12, [(1, 3)], 1, 2, 2, 2, 1, 6, [(1, 1)]⟩ (.N 537 ⟨10, [(2, 10)], 2, 2, 2, 3, 1, 11, [(2, 11)]⟩ (.L 533 ⟨10, [(2, 6)], 2, 2, 2, 3, 1, 11, [(2, 5)]⟩) (.L 539 ⟨10, [(2, 12)], 2, 2, 2, 3, 1, 11, [(2, 14)]⟩)) (.N 617 ⟨12, [(1, 5)], 1, 2, 2, 2, 1, 6, [(1, 4)]⟩ (.L 616 ⟨12, [(1, 4)], 1, 2, 2, 2, 1, 14, [(1, 2)]⟩) .E)) (.N 622 ⟨12, [(1, 10)], 1, 2, 2, 2, 1, 14, [(1, 11)]⟩ (.N 621 ⟨12, [(1, 9)], 1, 2, 2, 2, 1, 6, [(1, 10)]⟩ (.L 619 ⟨12, [(1, 7)], 1, 2, 2, 2, 1, 6, [(1, 7)]⟩) .E) (.N 624 ⟨12, [(1, 12)], 1, 2, 2, 2, 1, 14, [(1, 14)]⟩ (.L 623 ⟨12, [(1, 11)], 1, 2, 2, 2, 1, 6, [(1, 13)]⟩) .E)))) (.N 726 ⟨14, [(1, 12)], 1, 2, 2, 2, 1, 1, [(1, 15)]⟩ (.N 719 ⟨14, [(1, 5)], 1, 2, 2, 2, 1, 9, [(1, 4)]⟩ (.N 641 ⟨12, [(2, 12)], 2, 2, 2, 3, 1, 14, [(2, 14)]⟩ (.N 635 ⟨12, [(2, 6)], 2, 2, 2, 3, 1, 14, [(2, 5)]⟩ (.L 633 ⟨12, [(2, 4)], 2, 2, 2, 3, 1, 14, [(2, 2)]⟩) (.L 639 ⟨12, [(2, 10)], 2, 2, 2, 3, 1, 14, [(2, 11)]⟩)) (.N 718 ⟨14, [(1, 4)], 1, 2, 2, 2, 1, 1, [(1, 3)]⟩ (.L 717 ⟨14, [(1, 3)], 1, 2, 2, 2, 1, 9, [(1, 1)]⟩) .E)) (.N 723 ⟨14, [(1, 9)], 1, 2, 2, 2, 1, 9, [(1, 10)]⟩ (.N 721 ⟨14, [(1, 7)], 1, 2, 2, 2, 1, 9, [(1, 7)]⟩ (.L 720 ⟨14, [(1, 6)], 1, 2, 2, 2, 1, 1, [(1, 6)]⟩) .E) (.N 725 ⟨14, [(1, 11)], 1, 2, 2, 2, 1, 9, [(1, 13)]⟩ (.L 724 ⟨14, [(1, 10)], 1, 2, 2, 2, 1, 1, [(1, 12)]⟩) .E))) (.N 823 ⟨16, [(1, 7)], 1, 2, 2, 2, 1, 12, [(1, 7)]⟩ (.N 820 ⟨16, [(1, 4)], 1, 2, 2, 2, 1, 4, [(1, 3)]⟩ (.N 819 ⟨16, [(1, 3)], 1, 2, 2, 2, 1, 12, [(1, 1)]⟩ (.L 727 ⟨14, [(1, 13)], 1, 2, 2, 2, 1, 9, [(1, 16)]⟩) .E) (.N 822 ⟨16, [(1, 6)], 1, 2, 2, 2, 1, 4, [(1, 6)]⟩ (.L 821 ⟨16, [(1, 5)], 1, 2, 2, 2, 1, 12, [(1, 4)]⟩) .E)) (.N 827 ⟨16, [(1, 11)], 1, 2, 2, 2, 1, 12, [(1, 13)]⟩ (.N 826 ⟨16, [(1, 10)], 1, 2, 2, 2, 1, 4, [(1, 12)]⟩ (.L 825 ⟨16, [(1, 9)], 1, 2, 2, 2, 1, 12, [(1, 10)]⟩) .E) (.N 829 ⟨16, [(1, 13)], 1, 2, 2, 2, 1, 12, [(1, 16)]⟩ (.L 828 ⟨16, [(1, 12)], 1, 2, 2, 2, 1, 4, [(1, 15)]⟩) .E))))))

private def s16UpTop1 : SBUpBst :=
  (.N 319 ⟨6, [(1, 13)], 1, 2, 2, 2, 1, 13, [(1, 15)]⟩ (.N 162 ⟨3, [(1, 9)], 1, 2, 2, 2, 0, 16, [(2, 9)]⟩ (.N 16 ⟨16, [], 0, 1, 2, 2, 1, 4, [(1, 9)]⟩ (.N 12 ⟨12, [], 0, 1, 1, 1, 1, 14, []⟩ (.N 10 ⟨10, [], 0, 1, 1, 1, 1, 11, []⟩ (.L 9 ⟨9, [], 0, 1, 2, 1, 0, 16, [(1, 9)]⟩) (.L 11 ⟨11, [], 0, 1, 2, 1, 0, 16, [(1, 12)]⟩)) (.N 14 ⟨14, [], 0, 1, 2, 2, 1, 1, [(1, 9)]⟩ (.L 13 ⟨13, [], 0, 1, 2, 1, 0, 16, [(1, 15)]⟩) .E)) (.N 114 ⟨2, [(1, 12)], 1, 2, 2, 2, 1, 15, [(1, 13)]⟩ (.N 112 ⟨2, [(1, 10)], 1, 2, 2, 2, 1, 15, [(1, 10)]⟩ (.L 111 ⟨2, [(1, 9)], 1, 2, 2, 2, 1, 7, [(1, 9)]⟩) (.L 113 ⟨2, [(1, 11)], 1, 2, 2, 2, 1, 7, [(1, 12)]⟩)) (.N 116 ⟨2, [(1, 14)], 1, 2, 2, 2, 1, 15, [(1, 16)]⟩ (.L 115 ⟨2, [(1, 13)], 1, 2, 2, 2, 1, 7, [(1, 15)]⟩) .E))) (.N 217 ⟨4, [(1, 13)], 1, 2, 2, 2, 1, 10, [(1, 15)]⟩ (.N 214 ⟨4, [(1, 10)], 1, 2, 2, 2, 1, 2, [(1, 11)]⟩ (.N 166 ⟨3, [(1, 13)], 1, 2, 2, 2, 0, 16, [(2, 15)]⟩ (.L 164 ⟨3, [(1, 11)], 1, 2, 2, 2, 0, 16, [(2, 12)]⟩) (.L 213 ⟨4, [(1, 9)], 1, 2, 2, 2, 1, 10, [(1, 9)]⟩)) (.N 216 ⟨4, [(1, 12)], 1, 2, 2, 2, 1, 2, [(1, 14)]⟩ (.L 215 ⟨4, [(1, 11)], 1, 2, 2, 2, 1, 10, [(1, 12)]⟩) .E)) (.N 316 ⟨6, [(1, 10)], 1, 2, 2, 2, 1, 5, [(1, 11)]⟩ (.N 233 ⟨4, [(2, 12)], 2, 2, 2, 3, 1, 2, [(2, 14)]⟩ (.L 231 ⟨4, [(2, 10)], 2, 2, 2, 3, 1, 2, [(2, 11)]⟩) (.L 315 ⟨6, [(1, 9)], 1, 2, 2, 2, 1, 13, [(1, 9)]⟩)) (.N 318 ⟨6, [(1, 12)], 1, 2, 2, 2, 1, 5, [(1, 14)]⟩ (.L 317 ⟨6, [(1, 11)], 1, 2, 2, 2, 1, 13, [(1, 12)]⟩) .E)))) (.N 625 ⟨12, [(1, 13)], 1, 2, 2, 2, 1, 6, [(1, 16)]⟩ (.N 523 ⟨10, [(1, 13)], 1, 2, 2, 2, 1, 3, [(1, 16)]⟩ (.N 520 ⟨10, [(1, 10)], 1, 2, 2, 2, 1, 11, [(1, 11)]⟩ (.N 335 ⟨6, [(2, 12)], 2, 2, 2, 3, 1, 5, [(2, 14)]⟩ (.L 333 ⟨6, [(2, 10)], 2, 2, 2, 3, 1, 5, [(2, 11)]⟩) (.L 519 ⟨10, [(1, 9)], 1, 2, 2, 2, 1, 3, [(1, 10)]⟩)) (.N 522 ⟨10, [(1, 12)], 1, 2, 2, 2, 1, 11, [(1, 14)]⟩ (.L 521 ⟨10, [(1, 11)], 1, 2, 2, 2, 1, 3, [(1, 13)]⟩) .E)) (.N 622 ⟨12, [(1, 10)], 1, 2, 2, 2, 1, 14, [(1, 11)]⟩ (.N 539 ⟨10, [(2, 12)], 2, 2, 2, 3, 1, 11, [(2, 14)]⟩ (.L 537 ⟨10, [(2, 10)], 2, 2, 2, 3, 1, 11, [(2, 11)]⟩) (.L 621 ⟨12, [(1, 9)], 1, 2, 2, 2, 1, 6, [(1, 10)]⟩)) (.N 624 ⟨12, [(1, 12)], 1, 2, 2, 2, 1, 14, [(1, 14)]⟩ (.L 623 ⟨12, [(1, 11)], 1, 2, 2, 2, 1, 6, [(1, 13)]⟩) .E))) (.N 727 ⟨14, [(1, 13)], 1, 2, 2, 2, 1, 9, [(1, 16)]⟩ (.N 724 ⟨14, [(1, 10)], 1, 2, 2, 2, 1, 1, [(1, 12)]⟩ (.N 641 ⟨12, [(2, 12)], 2, 2, 2, 3, 1, 14, [(2, 14)]⟩ (.L 639 ⟨12, [(2, 10)], 2, 2, 2, 3, 1, 14, [(2, 11)]⟩) (.L 723 ⟨14, [(1, 9)], 1, 2, 2, 2, 1, 9, [(1, 10)]⟩)) (.N 726 ⟨14, [(1, 12)], 1, 2, 2, 2, 1, 1, [(1, 15)]⟩ (.L 725 ⟨14, [(1, 11)], 1, 2, 2, 2, 1, 9, [(1, 13)]⟩) .E)) (.N 827 ⟨16, [(1, 11)], 1, 2, 2, 2, 1, 12, [(1, 13)]⟩ (.N 826 ⟨16, [(1, 10)], 1, 2, 2, 2, 1, 4, [(1, 12)]⟩ (.L 825 ⟨16, [(1, 9)], 1, 2, 2, 2, 1, 12, [(1, 10)]⟩) .E) (.N 829 ⟨16, [(1, 13)], 1, 2, 2, 2, 1, 12, [(1, 16)]⟩ (.L 828 ⟨16, [(1, 12)], 1, 2, 2, 2, 1, 4, [(1, 15)]⟩) .E)))))

private def s16UpReg2 : SBUpBst :=
  (.N 615 ⟨12, [(1, 3)], 1, 2, 2, 2, 1, 15, [(1, 4)]⟩ (.N 168 ⟨3, [(1, 15)], 1, 2, 2, 2, 0, 12, [(2, 13)]⟩ (.N 12 ⟨12, [], 0, 1, 1, 1, 1, 11, []⟩ (.N 6 ⟨6, [], 0, 1, 2, 1, 0, 16, [(1, 6)]⟩ (.N 3 ⟨3, [], 0, 1, 2, 1, 0, 12, [(1, 4)]⟩ (.N 2 ⟨2, [], 0, 1, 2, 1, 0, 16, [(1, 3)]⟩ (.L 1 ⟨1, [], 0, 1, 2, 1, 0, 4, [(1, 3)]⟩) .E) (.N 5 ⟨5, [], 0, 1, 2, 1, 0, 4, [(1, 6)]⟩ (.L 4 ⟨4, [], 0, 1, 1, 1, 1, 5, []⟩) .E)) (.N 10 ⟨10, [], 0, 1, 2, 1, 0, 16, [(1, 9)]⟩ (.N 9 ⟨9, [], 0, 1, 2, 1, 0, 4, [(1, 9)]⟩ (.L 7 ⟨7, [], 0, 1, 2, 1, 0, 12, [(1, 7)]⟩) .E) (.L 11 ⟨11, [], 0, 1, 2, 1, 0, 12, [(1, 10)]⟩))) (.N 111 ⟨2, [(1, 9)], 1, 2, 2, 1, 0, 16, [(1, 15)]⟩ (.N 15 ⟨15, [], 0, 1, 2, 1, 0, 12, [(1, 13)]⟩ (.N 14 ⟨14, [], 0, 1, 2, 1, 0, 16, [(1, 12)]⟩ (.L 13 ⟨13, [], 0, 1, 2, 1, 0, 4, [(1, 12)]⟩) .E) (.N 60 ⟨1, [(1, 9)], 1, 2, 2, 1, 0, 4, [(1, 15)]⟩ (.L 16 ⟨16, [], 0, 1, 1, 1, 1, 14, []⟩) .E)) (.N 162 ⟨3, [(1, 9)], 1, 2, 2, 1, 0, 12, [(1, 16)]⟩ (.N 160 ⟨3, [(1, 7)], 1, 2, 2, 2, 0, 12, [(2, 7)]⟩ (.L 156 ⟨3, [(1, 3)], 1, 2, 2, 2, 0, 12, [(2, 4)]⟩) .E) (.L 164 ⟨3, [(1, 11)], 1, 2, 2, 2, 0, 12, [(2, 10)]⟩)))) (.N 216 ⟨4, [(1, 12)], 1, 2, 2, 2, 1, 5, [(1, 11)]⟩ (.N 210 ⟨4, [(1, 6)], 1, 2, 2, 2, 1, 13, [(1, 6)]⟩ (.N 207 ⟨4, [(1, 3)], 1, 2, 2, 2, 1, 9, [(1, 4)]⟩ (.N 206 ⟨4, [(1, 2)], 1, 2, 2, 2, 1, 13, [(1, 3)]⟩ (.L 205 ⟨4, [(1, 1)], 1, 2, 2, 2, 1, 1, [(1, 3)]⟩) .E) (.N 209 ⟨4, [(1, 5)], 1, 2, 2, 2, 1, 1, [(1, 6)]⟩ (.L 208 ⟨4, [(1, 4)], 1, 2, 2, 2, 1, 5, [(1, 5)]⟩) .E)) (.N 214 ⟨4, [(1, 10)], 1, 2, 2, 2, 1, 13, [(1, 9)]⟩ (.N 213 ⟨4, [(1, 9)], 1, 2, 2, 2, 1, 1, [(1, 9)]⟩ (.L 211 ⟨4, [(1, 7)], 1, 2, 2, 2, 1, 9, [(1, 7)]⟩) .E) (.L 215 ⟨4, [(1, 11)], 1, 2, 2, 2, 1, 9, [(1, 10)]⟩))) (.N 225 ⟨4, [(2, 4)], 2, 2, 2, 3, 1, 5, [(2, 5)]⟩ (.N 219 ⟨4, [(1, 15)], 1, 2, 2, 2, 1, 9, [(1, 13)]⟩ (.N 218 ⟨4, [(1, 14)], 1, 2, 2, 2, 1, 13, [(1, 12)]⟩ (.L 217 ⟨4, [(1, 13)], 1, 2, 2, 2, 1, 1, [(1, 12)]⟩) .E) (.L 220 ⟨4, [(1, 16)], 1, 2, 2, 2, 1, 5, [(1, 14)]⟩)) (.N 613 ⟨12, [(1, 1)], 1, 2, 2, 2, 1, 7, [(1, 3)]⟩ (.N 237 ⟨4, [(2, 16)], 2, 2, 2, 3, 1, 5, [(2, 14)]⟩ (.L 233 ⟨4, [(2, 12)], 2, 2, 2, 3, 1, 5, [(2, 11)]⟩) .E) (.L 614 ⟨12, [(1, 2)], 1, 2, 2, 2, 1, 3, [(1, 4)]⟩))))) (.N 723 ⟨14, [(1, 9)], 1, 2, 2, 2, 0, 16, [(2, 9)]⟩ (.N 627 ⟨12, [(1, 15)], 1, 2, 2, 2, 1, 15, [(1, 13)]⟩ (.N 622 ⟨12, [(1, 10)], 1, 2, 2, 2, 1, 3, [(1, 10)]⟩ (.N 618 ⟨12, [(1, 6)], 1, 2, 2, 2, 1, 3, [(1, 7)]⟩ (.N 617 ⟨12, [(1, 5)], 1, 2, 2, 2, 1, 7, [(1, 6)]⟩ (.L 616 ⟨12, [(1, 4)], 1, 2, 2, 2, 1, 11, [(1, 5)]⟩) .E) (.N 621 ⟨12, [(1, 9)], 1, 2, 2, 2, 1, 7, [(1, 9)]⟩ (.L 619 ⟨12, [(1, 7)], 1, 2, 2, 2, 1, 15, [(1, 7)]⟩) .E)) (.N 625 ⟨12, [(1, 13)], 1, 2, 2, 2, 1, 7, [(1, 12)]⟩ (.N 624 ⟨12, [(1, 12)], 1, 2, 2, 2, 1, 11, [(1, 11)]⟩ (.L 623 ⟨12, [(1, 11)], 1, 2, 2, 2, 1, 15, [(1, 10)]⟩) .E) (.L 626 ⟨12, [(1, 14)], 1, 2, 2, 2, 1, 3, [(1, 13)]⟩))) (.N 668 ⟨13, [(1, 5)], 1, 2, 2, 2, 0, 4, [(2, 6)]⟩ (.N 641 ⟨12, [(2, 12)], 2, 2, 2, 3, 1, 11, [(2, 11)]⟩ (.N 633 ⟨12, [(2, 4)], 2, 2, 2, 3, 1, 11, [(2, 5)]⟩ (.L 628 ⟨12, [(1, 16)], 1, 2, 2, 2, 1, 11, [(1, 14)]⟩) .E) (.N 664 ⟨13, [(1, 1)], 1, 2, 2, 2, 0, 4, [(2, 3)]⟩ (.L 645 ⟨12, [(2, 16)], 2, 2, 2, 3, 1, 11, [(2, 14)]⟩) .E)) (.N 715 ⟨14, [(1, 1)], 1, 2, 2, 2, 0, 16, [(2, 3)]⟩ (.N 676 ⟨13, [(1, 13)], 1, 2, 2, 2, 0, 4, [(2, 12)]⟩ (.L 672 ⟨13, [(1, 9)], 1, 2, 2, 2, 0, 4, [(2, 9)]⟩) .E) (.L 719 ⟨14, [(1, 5)], 1, 2, 2, 2, 0, 16, [(2, 6)]⟩)))) (.N 826 ⟨16, [(1, 10)], 1, 2, 2, 2, 1, 6, [(1, 10)]⟩ (.N 820 ⟨16, [(1, 4)], 1, 2, 2, 2, 1, 14, [(1, 5)]⟩ (.N 817 ⟨16, [(1, 1)], 1, 2, 2, 2, 1, 10, [(1, 3)]⟩ (.N 772 ⟨15, [(1, 7)], 1, 2, 2, 1, 0, 12, [(1, 1)]⟩ (.L 727 ⟨14, [(1, 13)], 1, 2, 2, 2, 0, 16, [(2, 12)]⟩) .E) (.N 819 ⟨16, [(1, 3)], 1, 2, 2, 2, 1, 2, [(1, 5)]⟩ (.L 818 ⟨16, [(1, 2)], 1, 2, 2, 2, 1, 6, [(1, 4)]⟩) .E)) (.N 823 ⟨16, [(1, 7)], 1, 2, 1, 1, 1, 2, []⟩ (.N 822 ⟨16, [(1, 6)], 1, 2, 2, 2, 1, 6, [(1, 7)]⟩ (.L 821 ⟨16, [(1, 5)], 1, 2, 2, 2, 1, 10, [(1, 6)]⟩) .E) (.L 825 ⟨16, [(1, 9)], 1, 2, 2, 2, 1, 10, [(1, 9)]⟩))) (.N 831 ⟨16, [(1, 15)], 1, 2, 2, 2, 1, 2, [(1, 14)]⟩ (.N 829 ⟨16, [(1, 13)], 1, 2, 2, 2, 1, 10, [(1, 12)]⟩ (.N 828 ⟨16, [(1, 12)], 1, 2, 2, 2, 1, 14, [(1, 11)]⟩ (.L 827 ⟨16, [(1, 11)], 1, 2, 2, 2, 1, 2, [(1, 11)]⟩) .E) (.L 830 ⟨16, [(1, 14)], 1, 2, 2, 2, 1, 6, [(1, 13)]⟩)) (.N 845 ⟨16, [(2, 12)], 2, 2, 2, 3, 1, 14, [(2, 11)]⟩ (.N 837 ⟨16, [(2, 4)], 2, 2, 2, 3, 1, 14, [(2, 5)]⟩ (.L 832 ⟨16, [(1, 16)], 1, 2, 2, 2, 1, 14, [(1, 14)]⟩) .E) (.L 849 ⟨16, [(2, 16)], 2, 2, 2, 3, 1, 14, [(2, 14)]⟩))))))

private def s16UpTop2 : SBUpBst :=
  (.N 621 ⟨12, [(1, 9)], 1, 2, 2, 2, 1, 7, [(1, 9)]⟩ (.N 164 ⟨3, [(1, 11)], 1, 2, 2, 2, 0, 12, [(2, 10)]⟩ (.N 14 ⟨14, [], 0, 1, 2, 1, 0, 16, [(1, 12)]⟩ (.N 11 ⟨11, [], 0, 1, 2, 1, 0, 12, [(1, 10)]⟩ (.N 10 ⟨10, [], 0, 1, 2, 1, 0, 16, [(1, 9)]⟩ (.L 9 ⟨9, [], 0, 1, 2, 1, 0, 4, [(1, 9)]⟩) .E) (.N 13 ⟨13, [], 0, 1, 2, 1, 0, 4, [(1, 12)]⟩ (.L 12 ⟨12, [], 0, 1, 1, 1, 1, 11, []⟩) .E)) (.N 60 ⟨1, [(1, 9)], 1, 2, 2, 1, 0, 4, [(1, 15)]⟩ (.N 16 ⟨16, [], 0, 1, 1, 1, 1, 14, []⟩ (.L 15 ⟨15, [], 0, 1, 2, 1, 0, 12, [(1, 13)]⟩) .E) (.N 162 ⟨3, [(1, 9)], 1, 2, 2, 1, 0, 12, [(1, 16)]⟩ (.L 111 ⟨2, [(1, 9)], 1, 2, 2, 1, 0, 16, [(1, 15)]⟩) .E))) (.N 217 ⟨4, [(1, 13)], 1, 2, 2, 2, 1, 1, [(1, 12)]⟩ (.N 214 ⟨4, [(1, 10)], 1, 2, 2, 2, 1, 13, [(1, 9)]⟩ (.N 213 ⟨4, [(1, 9)], 1, 2, 2, 2, 1, 1, [(1, 9)]⟩ (.L 168 ⟨3, [(1, 15)], 1, 2, 2, 2, 0, 12, [(2, 13)]⟩) .E) (.N 216 ⟨4, [(1, 12)], 1, 2, 2, 2, 1, 5, [(1, 11)]⟩ (.L 215 ⟨4, [(1, 11)], 1, 2, 2, 2, 1, 9, [(1, 10)]⟩) .E)) (.N 220 ⟨4, [(1, 16)], 1, 2, 2, 2, 1, 5, [(1, 14)]⟩ (.N 219 ⟨4, [(1, 15)], 1, 2, 2, 2, 1, 9, [(1, 13)]⟩ (.L 218 ⟨4, [(1, 14)], 1, 2, 2, 2, 1, 13, [(1, 12)]⟩) .E) (.N 237 ⟨4, [(2, 16)], 2, 2, 2, 3, 1, 5, [(2, 14)]⟩ (.L 233 ⟨4, [(2, 12)], 2, 2, 2, 3, 1, 5, [(2, 11)]⟩) .E)))) (.N 723 ⟨14, [(1, 9)], 1, 2, 2, 2, 0, 16, [(2, 9)]⟩ (.N 627 ⟨12, [(1, 15)], 1, 2, 2, 2, 1, 15, [(1, 13)]⟩ (.N 624 ⟨12, [(1, 12)], 1, 2, 2, 2, 1, 11, [(1, 11)]⟩ (.N 623 ⟨12, [(1, 11)], 1, 2, 2, 2, 1, 15, [(1, 10)]⟩ (.L 622 ⟨12, [(1, 10)], 1, 2, 2, 2, 1, 3, [(1, 10)]⟩) .E) (.N 626 ⟨12, [(1, 14)], 1, 2, 2, 2, 1, 3, [(1, 13)]⟩ (.L 625 ⟨12, [(1, 13)], 1, 2, 2, 2, 1, 7, [(1, 12)]⟩) .E)) (.N 645 ⟨12, [(2, 16)], 2, 2, 2, 3, 1, 11, [(2, 14)]⟩ (.N 641 ⟨12, [(2, 12)], 2, 2, 2, 3, 1, 11, [(2, 11)]⟩ (.L 628 ⟨12, [(1, 16)], 1, 2, 2, 2, 1, 11, [(1, 14)]⟩) .E) (.N 676 ⟨13, [(1, 13)], 1, 2, 2, 2, 0, 4, [(2, 12)]⟩ (.L 672 ⟨13, [(1, 9)], 1, 2, 2, 2, 0, 4, [(2, 9)]⟩) .E))) (.N 829 ⟨16, [(1, 13)], 1, 2, 2, 2, 1, 10, [(1, 12)]⟩ (.N 826 ⟨16, [(1, 10)], 1, 2, 2, 2, 1, 6, [(1, 10)]⟩ (.N 825 ⟨16, [(1, 9)], 1, 2, 2, 2, 1, 10, [(1, 9)]⟩ (.L 727 ⟨14, [(1, 13)], 1, 2, 2, 2, 0, 16, [(2, 12)]⟩) .E) (.N 828 ⟨16, [(1, 12)], 1, 2, 2, 2, 1, 14, [(1, 11)]⟩ (.L 827 ⟨16, [(1, 11)], 1, 2, 2, 2, 1, 2, [(1, 11)]⟩) .E)) (.N 832 ⟨16, [(1, 16)], 1, 2, 2, 2, 1, 14, [(1, 14)]⟩ (.N 831 ⟨16, [(1, 15)], 1, 2, 2, 2, 1, 2, [(1, 14)]⟩ (.L 830 ⟨16, [(1, 14)], 1, 2, 2, 2, 1, 6, [(1, 13)]⟩) .E) (.N 849 ⟨16, [(2, 16)], 2, 2, 2, 3, 1, 14, [(2, 14)]⟩ (.L 845 ⟨16, [(2, 12)], 2, 2, 2, 3, 1, 14, [(2, 11)]⟩) .E)))))

private def s16UpReg3 : SBUpBst :=
  (.N 475 ⟨9, [(1, 16)], 1, 2, 2, 2, 0, 14, [(2, 11)]⟩ (.N 113 ⟨2, [(1, 11)], 1, 2, 2, 2, 0, 4, [(2, 9)]⟩ (.N 11 ⟨11, [], 0, 1, 2, 1, 0, 10, [(1, 9)]⟩ (.N 5 ⟨5, [], 0, 1, 2, 1, 0, 6, [(1, 7)]⟩ (.N 3 ⟨3, [], 0, 1, 2, 1, 0, 10, [(1, 6)]⟩ (.N 2 ⟨2, [], 0, 1, 2, 1, 0, 4, [(1, 6)]⟩ (.L 1 ⟨1, [], 0, 1, 2, 1, 0, 14, [(1, 5)]⟩) .E) (.L 4 ⟨4, [], 0, 1, 2, 1, 0, 16, [(1, 6)]⟩)) (.N 9 ⟨9, [], 0, 1, 1, 0, 0, 14, []⟩ (.N 7 ⟨7, [], 0, 1, 1, 0, 0, 2, []⟩ (.L 6 ⟨6, [], 0, 1, 2, 1, 0, 12, [(1, 7)]⟩) .E) (.L 10 ⟨10, [], 0, 1, 2, 1, 0, 4, [(1, 9)]⟩))) (.N 16 ⟨16, [], 0, 1, 1, 1, 1, 11, []⟩ (.N 14 ⟨14, [], 0, 1, 2, 1, 0, 12, [(1, 10)]⟩ (.N 13 ⟨13, [], 0, 1, 2, 1, 0, 6, [(1, 10)]⟩ (.L 12 ⟨12, [], 0, 1, 2, 1, 0, 16, [(1, 9)]⟩) .E) (.L 15 ⟨15, [], 0, 1, 2, 1, 0, 2, [(1, 11)]⟩)) (.N 105 ⟨2, [(1, 3)], 1, 2, 2, 2, 0, 4, [(2, 6)]⟩ (.L 60 ⟨1, [(1, 9)], 1, 2, 2, 1, 0, 14, [(1, 11)]⟩) (.L 111 ⟨2, [(1, 9)], 1, 2, 2, 1, 0, 4, [(1, 12)]⟩)))) (.N 315 ⟨6, [(1, 9)], 1, 2, 2, 1, 0, 12, [(1, 13)]⟩ (.N 213 ⟨4, [(1, 9)], 1, 2, 2, 1, 0, 16, [(1, 12)]⟩ (.N 164 ⟨3, [(1, 11)], 1, 2, 2, 2, 0, 10, [(2, 9)]⟩ (.N 162 ⟨3, [(1, 9)], 1, 2, 2, 1, 0, 10, [(1, 12)]⟩ (.L 156 ⟨3, [(1, 3)], 1, 2, 2, 2, 0, 10, [(2, 6)]⟩) .E) (.L 207 ⟨4, [(1, 3)], 1, 2, 2, 2, 0, 16, [(2, 6)]⟩)) (.N 264 ⟨5, [(1, 9)], 1, 2, 2, 1, 0, 6, [(1, 13)]⟩ (.N 262 ⟨5, [(1, 7)], 1, 2, 2, 1, 0, 6, [(1, 1)]⟩ (.L 215 ⟨4, [(1, 11)], 1, 2, 2, 2, 0, 16, [(2, 9)]⟩) .E) (.L 313 ⟨6, [(1, 7)], 1, 2, 2, 1, 0, 12, [(1, 1)]⟩))) (.N 383 ⟨7, [(2, 9)], 2, 2, 2, 2, 0, 2, [(2, 14)]⟩ (.N 373 ⟨7, [(1, 16)], 1, 2, 2, 2, 0, 2, [(2, 11)]⟩ (.N 366 ⟨7, [(1, 9)], 1, 2, 2, 1, 0, 2, [(1, 14)]⟩ (.L 364 ⟨7, [(1, 7)], 1, 2, 2, 1, 0, 2, [(1, 2)]⟩) .E) (.L 381 ⟨7, [(2, 7)], 2, 2, 2, 2, 0, 2, [(2, 2)]⟩)) (.N 466 ⟨9, [(1, 7)], 1, 2, 2, 1, 0, 14, [(1, 2)]⟩ (.L 390 ⟨7, [(2, 16)], 2, 2, 2, 3, 0, 2, [(3, 11)]⟩) (.L 468 ⟨9, [(1, 9)], 1, 2, 2, 1, 0, 14, [(1, 14)]⟩))))) (.N 817 ⟨16, [(1, 1)], 1, 2, 2, 2, 1, 1, [(1, 6)]⟩ (.N 668 ⟨13, [(1, 5)], 1, 2, 2, 2, 0, 6, [(2, 7)]⟩ (.N 519 ⟨10, [(1, 9)], 1, 2, 2, 1, 0, 4, [(1, 15)]⟩ (.N 492 ⟨9, [(2, 16)], 2, 2, 2, 3, 0, 14, [(3, 11)]⟩ (.N 485 ⟨9, [(2, 9)], 2, 2, 2, 2, 0, 14, [(2, 14)]⟩ (.L 483 ⟨9, [(2, 7)], 2, 2, 2, 2, 0, 14, [(2, 2)]⟩) .E) (.L 517 ⟨10, [(1, 7)], 1, 2, 2, 1, 0, 4, [(1, 3)]⟩)) (.N 619 ⟨12, [(1, 7)], 1, 2, 2, 1, 0, 16, [(1, 3)]⟩ (.N 570 ⟨11, [(1, 9)], 1, 2, 2, 1, 0, 10, [(1, 15)]⟩ (.L 568 ⟨11, [(1, 7)], 1, 2, 2, 1, 0, 10, [(1, 3)]⟩) .E) (.L 621 ⟨12, [(1, 9)], 1, 2, 2, 1, 0, 16, [(1, 15)]⟩))) (.N 721 ⟨14, [(1, 7)], 1, 2, 2, 1, 0, 12, [(1, 4)]⟩ (.N 676 ⟨13, [(1, 13)], 1, 2, 2, 2, 0, 6, [(2, 10)]⟩ (.N 672 ⟨13, [(1, 9)], 1, 2, 2, 1, 0, 6, [(1, 16)]⟩ (.L 670 ⟨13, [(1, 7)], 1, 2, 2, 1, 0, 6, [(1, 4)]⟩) .E) (.L 719 ⟨14, [(1, 5)], 1, 2, 2, 2, 0, 12, [(2, 7)]⟩)) (.N 727 ⟨14, [(1, 13)], 1, 2, 2, 2, 0, 12, [(2, 10)]⟩ (.L 723 ⟨14, [(1, 9)], 1, 2, 2, 1, 0, 12, [(1, 16)]⟩) (.L 772 ⟨15, [(1, 7)], 1, 2, 2, 1, 0, 2, [(1, 5)]⟩)))) (.N 827 ⟨16, [(1, 11)], 1, 2, 2, 2, 1, 13, [(1, 9)]⟩ (.N 822 ⟨16, [(1, 6)], 1, 2, 2, 2, 1, 15, [(1, 7)]⟩ (.N 820 ⟨16, [(1, 4)], 1, 2, 2, 2, 1, 3, [(1, 7)]⟩ (.N 819 ⟨16, [(1, 3)], 1, 2, 2, 2, 1, 13, [(1, 6)]⟩ (.L 818 ⟨16, [(1, 2)], 1, 2, 2, 2, 1, 7, [(1, 6)]⟩) .E) (.L 821 ⟨16, [(1, 5)], 1, 2, 2, 2, 1, 9, [(1, 7)]⟩)) (.N 825 ⟨16, [(1, 9)], 1, 2, 2, 2, 1, 1, [(1, 9)]⟩ (.L 823 ⟨16, [(1, 7)], 1, 2, 1, 1, 1, 5, []⟩) (.L 826 ⟨16, [(1, 10)], 1, 2, 2, 2, 1, 7, [(1, 9)]⟩))) (.N 832 ⟨16, [(1, 16)], 1, 2, 2, 2, 1, 11, [(1, 11)]⟩ (.N 830 ⟨16, [(1, 14)], 1, 2, 2, 2, 1, 15, [(1, 10)]⟩ (.N 829 ⟨16, [(1, 13)], 1, 2, 2, 2, 1, 9, [(1, 10)]⟩ (.L 828 ⟨16, [(1, 12)], 1, 2, 2, 2, 1, 3, [(1, 10)]⟩) .E) (.L 831 ⟨16, [(1, 15)], 1, 2, 2, 2, 1, 5, [(1, 11)]⟩)) (.N 842 ⟨16, [(2, 9)], 2, 2, 2, 2, 1, 11, [(1, 14)]⟩ (.L 840 ⟨16, [(2, 7)], 2, 2, 2, 2, 1, 11, [(1, 2)]⟩) (.L 849 ⟨16, [(2, 16)], 2, 2, 2, 3, 1, 11, [(2, 11)]⟩))))))

private def s16UpTop3 : SBUpBst :=
  (.N 468 ⟨9, [(1, 9)], 1, 2, 2, 1, 0, 14, [(1, 14)]⟩ (.N 113 ⟨2, [(1, 11)], 1, 2, 2, 2, 0, 4, [(2, 9)]⟩ (.N 14 ⟨14, [], 0, 1, 2, 1, 0, 12, [(1, 10)]⟩ (.N 11 ⟨11, [], 0, 1, 2, 1, 0, 10, [(1, 9)]⟩ (.N 10 ⟨10, [], 0, 1, 2, 1, 0, 4, [(1, 9)]⟩ (.L 9 ⟨9, [], 0, 1, 1, 0, 0, 14, []⟩) .E) (.N 13 ⟨13, [], 0, 1, 2, 1, 0, 6, [(1, 10)]⟩ (.L 12 ⟨12, [], 0, 1, 2, 1, 0, 16, [(1, 9)]⟩) .E)) (.N 60 ⟨1, [(1, 9)], 1, 2, 2, 1, 0, 14, [(1, 11)]⟩ (.N 16 ⟨16, [], 0, 1, 1, 1, 1, 11, []⟩ (.L 15 ⟨15, [], 0, 1, 2, 1, 0, 2, [(1, 11)]⟩) .E) (.L 111 ⟨2, [(1, 9)], 1, 2, 2, 1, 0, 4, [(1, 12)]⟩))) (.N 315 ⟨6, [(1, 9)], 1, 2, 2, 1, 0, 12, [(1, 13)]⟩ (.N 213 ⟨4, [(1, 9)], 1, 2, 2, 1, 0, 16, [(1, 12)]⟩ (.N 164 ⟨3, [(1, 11)], 1, 2, 2, 2, 0, 10, [(2, 9)]⟩ (.L 162 ⟨3, [(1, 9)], 1, 2, 2, 1, 0, 10, [(1, 12)]⟩) .E) (.N 264 ⟨5, [(1, 9)], 1, 2, 2, 1, 0, 6, [(1, 13)]⟩ (.L 215 ⟨4, [(1, 11)], 1, 2, 2, 2, 0, 16, [(2, 9)]⟩) .E)) (.N 383 ⟨7, [(2, 9)], 2, 2, 2, 2, 0, 2, [(2, 14)]⟩ (.N 373 ⟨7, [(1, 16)], 1, 2, 2, 2, 0, 2, [(2, 11)]⟩ (.L 366 ⟨7, [(1, 9)], 1, 2, 2, 1, 0, 2, [(1, 14)]⟩) .E) (.L 390 ⟨7, [(2, 16)], 2, 2, 2, 3, 0, 2, [(3, 11)]⟩)))) (.N 825 ⟨16, [(1, 9)], 1, 2, 2, 2, 1, 1, [(1, 9)]⟩ (.N 621 ⟨12, [(1, 9)], 1, 2, 2, 1, 0, 16, [(1, 15)]⟩ (.N 492 ⟨9, [(2, 16)], 2, 2, 2, 3, 0, 14, [(3, 11)]⟩ (.N 485 ⟨9, [(2, 9)], 2, 2, 2, 2, 0, 14, [(2, 14)]⟩ (.L 475 ⟨9, [(1, 16)], 1, 2, 2, 2, 0, 14, [(2, 11)]⟩) .E) (.N 570 ⟨11, [(1, 9)], 1, 2, 2, 1, 0, 10, [(1, 15)]⟩ (.L 519 ⟨10, [(1, 9)], 1, 2, 2, 1, 0, 4, [(1, 15)]⟩) .E)) (.N 723 ⟨14, [(1, 9)], 1, 2, 2, 1, 0, 12, [(1, 16)]⟩ (.N 676 ⟨13, [(1, 13)], 1, 2, 2, 2, 0, 6, [(2, 10)]⟩ (.L 672 ⟨13, [(1, 9)], 1, 2, 2, 1, 0, 6, [(1, 16)]⟩) .E) (.L 727 ⟨14, [(1, 13)], 1, 2, 2, 2, 0, 12, [(2, 10)]⟩))) (.N 830 ⟨16, [(1, 14)], 1, 2, 2, 2, 1, 15, [(1, 10)]⟩ (.N 828 ⟨16, [(1, 12)], 1, 2, 2, 2, 1, 3, [(1, 10)]⟩ (.N 827 ⟨16, [(1, 11)], 1, 2, 2, 2, 1, 13, [(1, 9)]⟩ (.L 826 ⟨16, [(1, 10)], 1, 2, 2, 2, 1, 7, [(1, 9)]⟩) .E) (.L 829 ⟨16, [(1, 13)], 1, 2, 2, 2, 1, 9, [(1, 10)]⟩)) (.N 842 ⟨16, [(2, 9)], 2, 2, 2, 2, 1, 11, [(1, 14)]⟩ (.N 832 ⟨16, [(1, 16)], 1, 2, 2, 2, 1, 11, [(1, 11)]⟩ (.L 831 ⟨16, [(1, 15)], 1, 2, 2, 2, 1, 5, [(1, 11)]⟩) .E) (.L 849 ⟨16, [(2, 16)], 2, 2, 2, 3, 1, 11, [(2, 11)]⟩)))))


-- === Signed Base-4 (`s_{S4} ≤ 5`, `C = 3`, `1,572` BST nodes, `max = 38`) ===

private def s4Ups (r : ℕ) : SBUpBst × SBUpBst :=
  match r with
  | 0 => (s4UpReg0, s4UpTop0)
  | _ => (s4UpReg1, s4UpTop1)

private theorem s4_ups_ok :
    s4Tree.maxLe 38 = true ∧
    sbAllUpOkNat 4 5 3 1 s4UpReg0 s4UpTop0 = true ∧
    sbAllUpOkNat 4 5 3 2 s4UpReg1 s4UpTop1 = true :=
  ⟨rfl, rfl, rfl⟩

private theorem s4_bots_m1 : checkSBBotRowNat 4 2 5 3 s4Tree s4Ups 1 true 1 = true := rfl
private theorem s4_bots_p1 : checkSBBotRowNat 4 2 5 3 s4Tree s4Ups 3 false 1 = true := rfl

private theorem sbCheckOddEnc_4_eq (p : ℕ → Bool → ℕ → Bool) :
    sbCheckOddEnc 4 p = (p 1 true 1 && p 3 false 1 && true) := rfl

private theorem s4_bots_ok :
    sbCheckOddEnc 4 (checkSBBotRowNat 4 2 5 3 s4Tree s4Ups) = true := by
  rw [sbCheckOddEnc_4_eq, s4_bots_m1, s4_bots_p1]; rfl

/-- **Signed Base-`4` (`s_{S4}(x) ≤ 5`) Global All-Orbit Escape (`≤ 39` Odd Steps, ARBITRARY `v_j ≥ 1`,
ZERO `2^{71}`, ZERO Baker, ZERO Sieves)**:
NO odd `3x + 1` orbit (periodic OR divergent — including near-Mersenne `4^a - 1` with `s₂ → ∞`,
sparse `4^a + 1` with `z₂ → ∞`, and arbitrary alternating `±4^a` patterns!) stays in `{x > 1 : s_{S4}(x) ≤ 5}`
for `39` consecutive odd steps! -/
theorem signed_base4_weight_le_five_global_all_orbit_escape {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 39, syracuseIter i x = 1 ∨ 6 ≤ sWeight 4 (syracuseIter i x : ℤ) := by
  refine sb_escape_of_step (B := 4) (C := 3) (W := 5) (M := 38) (by decide) (by decide) (by decide) s4_ups_ok.1 ?_ hodd hgt
  refine checkSBBotNat_sound (b := 2) rfl (by decide) (by decide) (by decide) ?_ s4_bots_ok
  intro r hr
  match r, hr with
  | 0, _ => exact s4_ups_ok.2.1
  | 1, _ => exact s4_ups_ok.2.2

theorem signed_base4_all_K_cycle_max_weight_ge_six {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 6 ≤ sWeight 4 (syracuseIter j n₀ : ℤ) :=
  all_K_cycle_of_escape (P := fun y => 6 ≤ sWeight 4 (y : ℤ))
    (fun _ h1 h2 => signed_base4_weight_le_five_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

-- === Signed Base-8 (`s_{S8} ≤ 4`, `C = 3`, `3,688` BST nodes, `max = 65`) ===

private def s8Ups (r : ℕ) : SBUpBst × SBUpBst :=
  match r with
  | 0 => (s8UpReg0, s8UpTop0)
  | 1 => (s8UpReg1, s8UpTop1)
  | _ => (s8UpReg2, s8UpTop2)

private theorem s8_max_ok : s8Tree.maxLe 65 = true := rfl
private theorem s8_up0_ok : sbAllUpOkNat 8 4 3 1 s8UpReg0 s8UpTop0 = true := rfl
private theorem s8_up1_ok : sbAllUpOkNat 8 4 3 4 s8UpReg1 s8UpTop1 = true := rfl
private theorem s8_up2_ok : sbAllUpOkNat 8 4 3 2 s8UpReg2 s8UpTop2 = true := rfl

private theorem s8_bots_m1 : checkSBBotRowNat 8 3 4 3 s8Tree s8Ups 3 true 1 = true := rfl
private theorem s8_bots_p1 : checkSBBotRowNat 8 3 4 3 s8Tree s8Ups 5 false 1 = true := rfl
private theorem s8_bots_m3 : checkSBBotRowNat 8 3 4 3 s8Tree s8Ups 1 true 3 = true := rfl
private theorem s8_bots_p3 : checkSBBotRowNat 8 3 4 3 s8Tree s8Ups 7 false 3 = true := rfl

private theorem sbCheckOddEnc_8_eq (p : ℕ → Bool → ℕ → Bool) :
    sbCheckOddEnc 8 p = (p 3 true 1 && p 5 false 1 && (p 1 true 3 && p 7 false 3 && true)) := rfl

private theorem s8_bots_ok :
    sbCheckOddEnc 8 (checkSBBotRowNat 8 3 4 3 s8Tree s8Ups) = true := by
  rw [sbCheckOddEnc_8_eq, s8_bots_m1, s8_bots_p1, s8_bots_m3, s8_bots_p3]; rfl

/-- **Signed Base-`8` (`s_{S8}(x) ≤ 4`) Global All-Orbit Escape (`≤ 66` Odd Steps, ARBITRARY `v_j ≥ 1`,
ZERO `2^{71}`, ZERO Baker, ZERO Sieves)**:
NO odd `3x + 1` orbit stays in `{x > 1 : s_{S8}(x) ≤ 4}` for `66` consecutive odd steps! -/
theorem signed_base8_weight_le_four_global_all_orbit_escape {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 66, syracuseIter i x = 1 ∨ 5 ≤ sWeight 8 (syracuseIter i x : ℤ) := by
  refine sb_escape_of_step (B := 8) (C := 3) (W := 4) (M := 65) (by decide) (by decide) (by decide) s8_max_ok ?_ hodd hgt
  refine checkSBBotNat_sound (b := 3) rfl (by decide) (by decide) (by decide) ?_ s8_bots_ok
  intro r hr
  match r, hr with
  | 0, _ => exact s8_up0_ok
  | 1, _ => exact s8_up1_ok
  | 2, _ => exact s8_up2_ok

theorem signed_base8_all_K_cycle_max_weight_ge_five {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 5 ≤ sWeight 8 (syracuseIter j n₀ : ℤ) :=
  all_K_cycle_of_escape (P := fun y => 5 ≤ sWeight 8 (y : ℤ))
    (fun _ h1 h2 => signed_base8_weight_le_four_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

-- === Signed Base-16 (`s_{S16} ≤ 3`, `C = 3`, `2,210` BST nodes, `max = 42`) ===

private def s16Ups (r : ℕ) : SBUpBst × SBUpBst :=
  match r with
  | 0 => (s16UpReg0, s16UpTop0)
  | 1 => (s16UpReg1, s16UpTop1)
  | 2 => (s16UpReg2, s16UpTop2)
  | _ => (s16UpReg3, s16UpTop3)

private theorem s16_max_ok : s16Tree.maxLe 42 = true := rfl
private theorem s16_up0_ok : sbAllUpOkNat 16 3 3 1 s16UpReg0 s16UpTop0 = true := rfl
private theorem s16_up1_ok : sbAllUpOkNat 16 3 3 8 s16UpReg1 s16UpTop1 = true := rfl
private theorem s16_up2_ok : sbAllUpOkNat 16 3 3 4 s16UpReg2 s16UpTop2 = true := rfl
private theorem s16_up3_ok : sbAllUpOkNat 16 3 3 2 s16UpReg3 s16UpTop3 = true := rfl

private theorem s16_bots_m1 : checkSBBotRowNat 16 4 3 3 s16Tree s16Ups 7 true 1 = true := rfl
private theorem s16_bots_p1 : checkSBBotRowNat 16 4 3 3 s16Tree s16Ups 9 false 1 = true := rfl
private theorem s16_bots_m3 : checkSBBotRowNat 16 4 3 3 s16Tree s16Ups 5 true 3 = true := rfl
private theorem s16_bots_p3 : checkSBBotRowNat 16 4 3 3 s16Tree s16Ups 11 false 3 = true := rfl
private theorem s16_bots_m5 : checkSBBotRowNat 16 4 3 3 s16Tree s16Ups 3 true 5 = true := rfl
private theorem s16_bots_p5 : checkSBBotRowNat 16 4 3 3 s16Tree s16Ups 13 false 5 = true := rfl
private theorem s16_bots_m7 : checkSBBotRowNat 16 4 3 3 s16Tree s16Ups 1 true 7 = true := rfl
private theorem s16_bots_p7 : checkSBBotRowNat 16 4 3 3 s16Tree s16Ups 15 false 7 = true := rfl

private theorem sbCheckOddEnc_16_eq (p : ℕ → Bool → ℕ → Bool) :
    sbCheckOddEnc 16 p =
      (p 7 true 1 && p 9 false 1 && (p 5 true 3 && p 11 false 3 &&
       (p 3 true 5 && p 13 false 5 && (p 1 true 7 && p 15 false 7 && true)))) := rfl

private theorem s16_bots_ok :
    sbCheckOddEnc 16 (checkSBBotRowNat 16 4 3 3 s16Tree s16Ups) = true := by
  rw [sbCheckOddEnc_16_eq, s16_bots_m1, s16_bots_p1, s16_bots_m3, s16_bots_p3,
      s16_bots_m5, s16_bots_p5, s16_bots_m7, s16_bots_p7]; rfl

/-- **Signed Base-`16` (`s_{S16}(x) ≤ 3`) Global All-Orbit Escape (`≤ 43` Odd Steps, ARBITRARY `v_j ≥ 1`,
ZERO `2^{71}`, ZERO Baker, ZERO Sieves)**:
NO odd `3x + 1` orbit stays in `{x > 1 : s_{S16}(x) ≤ 3}` for `43` consecutive odd steps! -/
theorem signed_base16_weight_le_three_global_all_orbit_escape {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 43, syracuseIter i x = 1 ∨ 4 ≤ sWeight 16 (syracuseIter i x : ℤ) := by
  refine sb_escape_of_step (B := 16) (C := 3) (W := 3) (M := 42) (by decide) (by decide) (by decide) s16_max_ok ?_ hodd hgt
  refine checkSBBotNat_sound (b := 4) rfl (by decide) (by decide) (by decide) ?_ s16_bots_ok
  intro r hr
  match r, hr with
  | 0, _ => exact s16_up0_ok
  | 1, _ => exact s16_up1_ok
  | 2, _ => exact s16_up2_ok
  | 3, _ => exact s16_up3_ok

theorem signed_base16_all_K_cycle_max_weight_ge_four {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 4 ≤ sWeight 16 (syracuseIter j n₀ : ℤ) :=
  all_K_cycle_of_escape (P := fun y => 4 ≤ sWeight 16 (y : ℤ))
    (fun _ h1 h2 => signed_base16_weight_le_three_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

end SignedBaseTwoPowBWorldRecords

/-! ## §5. Mandatory Double Brutal Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone -/

section DoubleFalsificationAndCapstone

/-- `3x - 1` Syracuse odd step `stripTwos (3 * n - 1)`. -/
def syracuseMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)

/-- **Mandatory Falsification 1 (`3x - 1` Sign-Specificity Across ALL THREE Multi-Chunk Signed Base-`2^b` Theorems)**:
BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` simultaneously satisfy
`s_{S4} ≤ 4 (≤ 5)`, `s_{S8} ≤ 3 (≤ 4)`, `s_{S16} ≤ 2 (≤ 3)`, confirming every one of our three `3x + 1`
multi-chunk signed-digit strict-DAGs strictly relies on the `+1` sign! -/
theorem falsification_three_x_minus_one_signed_base4_8_16_dags_break :
    (syracuseMinusStep 5 = 7 ∧ syracuseMinusStep 7 = 5 ∧
      ([5, 7].all fun n =>
        sWeight 4 (n : ℤ) ≤ 5 && sWeight 8 (n : ℤ) ≤ 4 && sWeight 16 (n : ℤ) ≤ 3) = true) ∧
    (syracuseMinusStep 17 = 25 ∧ syracuseMinusStep 25 = 37 ∧ syracuseMinusStep 37 = 55 ∧
      syracuseMinusStep 55 = 41 ∧ syracuseMinusStep 41 = 61 ∧ syracuseMinusStep 61 = 91 ∧
      syracuseMinusStep 91 = 17 ∧
      ([17, 25, 37, 55, 41, 61, 91].all fun n =>
        sWeight 4 (n : ℤ) ≤ 5 && sWeight 8 (n : ℤ) ≤ 4 && sWeight 16 (n : ℤ) ≤ 3) = true) := by
  decide

/-- **Mandatory Falsification 2 (`ℤ_{(2)}` Rational `3x + 1` Integrality Separation)**:
Explicit primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` (`K = 2, D = 7`) and
`283/13 → 431/13 → 653/13 → 493/13 → 373/13 → 283/13` (`K = 5, D = 13`) confirm that `ℕ`-integrality
(finite signed base-`2^b` expansions) is strictly load-bearing! -/
theorem falsification_z2_integrality_separation_wave14 :
    (2 ^ 4 - 3 ^ 2 = 7 ∧ Nat.gcd 5 7 = 1 ∧ ¬ (7 ∣ 5) ∧
      3 * 5 + 7 = 2 ^ 1 * 11 ∧ 3 * 11 + 7 = 2 ^ 3 * 5) ∧
    (2 ^ 8 - 3 ^ 5 = 13 ∧ Nat.gcd 283 13 = 1 ∧ ¬ (13 ∣ 283) ∧
      3 * 283 + 13 = 2 ^ 1 * 431 ∧ 3 * 431 + 13 = 2 ^ 1 * 653 ∧
      3 * 653 + 13 = 2 ^ 2 * 493 ∧ 3 * 493 + 13 = 2 ^ 2 * 373 ∧
      3 * 373 + 13 = 2 ^ 2 * 283) := by
  decide

/-- **Phase 25 Pillar 2 Wave 14A Master Capstone**:
Unconditional ALL-`K` (`∀ K ≥ 1`, ARBITRARY `v_j ≥ 1`, ZERO `2^{71}`, ZERO Baker, ZERO Sieves, ZERO PNT)
THREE-fold multi-chunk global all-orbit escape & nontrivial cycle rigidity across the Universal Forward
Signed Base-`2^b` Ladder (`s_{S4} ≥ 6`, `s_{S8} ≥ 5`, `s_{S16} ≥ 4`)! -/
theorem universal_signed_base2powb_forward_strict_dag_escape_master :
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 39, syracuseIter i x = 1 ∨ 6 ≤ sWeight 4 (syracuseIter i x : ℤ)) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 66, syracuseIter i x = 1 ∨ 5 ≤ sWeight 8 (syracuseIter i x : ℤ)) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 43, syracuseIter i x = 1 ∨ 4 ≤ sWeight 16 (syracuseIter i x : ℤ)) ∧
    (∀ K n₀, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∃ j < K, 6 ≤ sWeight 4 (syracuseIter j n₀ : ℤ)) ∧
      (∃ j < K, 5 ≤ sWeight 8 (syracuseIter j n₀ : ℤ)) ∧
      (∃ j < K, 4 ≤ sWeight 16 (syracuseIter j n₀ : ℤ))) :=
  ⟨fun _ h1 h2 => signed_base4_weight_le_five_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => signed_base8_weight_le_four_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => signed_base16_weight_le_three_global_all_orbit_escape h1 h2,
   fun _ _ h1 h2 hK hcyc =>
     ⟨signed_base4_all_K_cycle_max_weight_ge_six h1 h2 hK hcyc,
      signed_base8_all_K_cycle_max_weight_ge_five h1 h2 hK hcyc,
      signed_base16_all_K_cycle_max_weight_ge_four h1 h2 hK hcyc⟩⟩

end DoubleFalsificationAndCapstone

end UniversalSignedBaseTwoPowBForwardStrictDAG

end
