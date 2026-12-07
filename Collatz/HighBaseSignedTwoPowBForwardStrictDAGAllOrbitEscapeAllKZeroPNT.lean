module

public import Collatz.Basic
public import Collatz.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Phase 25 Pillar 2 Wave 14B: High-Base Forward Signed Base-`2^b` (`s_{S32} ≤ 2`, `s_{S64} ≤ 2`, `s_{S128} ≤ 2`) Carry-Isolation Strict-DAG Global All-Orbit Escape Theorems (ALL `K ≥ 1`, ARBITRARY `v_j ≥ 1`, ZERO `2^{71}`, ZERO Baker, ZERO Sieves, ZERO PNT)

Pure-theory global ALL-`K` (`∀ K ≥ 1`, ARBITRARY `v_j ≥ 1`, ZERO `v` cap!) cycle & all-orbit escape
obstructions for `3x + 1` depending ONLY on committed `Collatz.Basic` and `Collatz.Core` (ZERO valley
sieves, ZERO `2^{71}` cutoff, ZERO Baker/Rhin/PNT, ZERO option overrides), pairing the Centered Signed-Digit
Carry-Isolation Engine over `ℤ` (`B = 2^b ≥ 4`, uniform cap `C = 3`) with a 100% pure-`ℕ` single-pass
direct `W = 2` kernel verifier (ZERO `SBUpBst` tables needed!):

1. **§0–§2. Centered Signed Base-`B` (`B ≥ 3`) Carry/Borrow-Free Isolation Over `ℤ`**:
   - Exact signed digits `sdig B x ∈ (-(B/2), B/2]`, `s_isolation`, and forward `B = 2^b` (`∀ b ≥ 2`, `C ≥ 3`)
     Syracuse carry-isolation (`sb_syr_carry_isolation`).

2. **§3–§4. THREE High-Base Signed Base-`2^b` (`W = 2`) Global All-Orbit Escape & ALL-`K` Cycle World Records
   (`[JR2B]` / `[JS2B]`, Simultaneously Killing Infinite `s₂ → ∞` Mersenne, Infinite `z₂ → ∞` Sparse, &
   Arbitrary `±(2^b)^a ± (2^b)^c` Forms!)**:
   - **Signed Base-`32` (`s_{S32} ≤ 2`)**: `325` BST nodes, `max 22` ⇒ escape in `≤ 23` odd steps & `max_j s_{S32} ≥ 3`!
   - **Signed Base-`64` (`s_{S64} ≤ 2`)**: `1,296` BST nodes, `max 42` ⇒ escape in `≤ 43` odd steps & `max_j s_{S64} ≥ 3`!
   - **Signed Base-`128` (`s_{S128} ≤ 2`)**: `5,111` BST nodes, `max 62` ⇒ escape in `≤ 63` odd steps & `max_j s_{S128} ≥ 3`!

3. **§5. Mandatory Double Brutal Falsification (`3x - 1` `{5, 7}` & `{17..91}` + `ℤ_{(2)}`) & Master Capstone**:
   - BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` simultaneously satisfy
     `s_{S32} ≤ 2`, `s_{S64} ≤ 2`, `s_{S128} ≤ 2`, breaking ALL THREE `3x + 1` bounds!
   - Primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` (`D = 7`) and `283/13` (`D = 13`)
     confirm `ℕ`-integrality is strictly necessary!
-/

@[expose] public section

namespace HighBaseSignedTwoPowBForwardStrictDAG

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

/-- Pure-`ℕ` check over all odd nonzero encoded digits (`B` divisible by `4`). -/
def sbCheckOddEnc (B : ℕ) (p : ℕ → Bool → ℕ → Bool) : Bool :=
  let H := B / 2
  checkRange 0 (H / 2 - 1) (fun j =>
    let m := 2 * j + 1
    p (H - m) true m && p (H + m) false m)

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

/-- Single-pass weight-`1` detector returning `some (sVal B n, encSDig B (sEncode B C n).1)`! -/
def sSinglePos (B H : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _ => none
  | f + 1, v, n =>
    if n == 0 then none
    else
      let st := sStepPos B H n
      if st.1 == H then sSinglePos B H f (v + 1) st.2
      else if st.2 == 0 then some (v, st.1)
      else none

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

private theorem sSinglePos_eq {B C : ℕ} (hB : 4 ≤ B) (hev : B % 2 = 0) :
    ∀ (f v n : ℕ), 0 < n → n ≤ f → sWeight B (n : ℤ) = 1 →
      sSinglePos B (B / 2) f v n = some (v + sVal B (n : ℤ), encSDig B (sEncode B C (n : ℤ)).1) := by
  intro f; induction f with
  | zero => intro _ n hpos hle _; omega
  | succ f ih =>
    intro v n hpos hle hw
    have hnz : (n : ℤ) ≠ 0 := by omega
    obtain ⟨hdig, hq, h0⟩ := sStep_spec_both hB hev false n
    simp only [Bool.false_eq_true, ↓reduceIte, snVal] at hdig hq h0
    have hlt := squot_natAbs_lt (by omega : 3 ≤ B) hnz
    have hqnat : (sStepPos B (B / 2) n).2 = (squot B (n : ℤ)).natAbs := by
      rw [← hq]; exact (Int.natAbs_natCast _).symm
    have hwrec := sWeight_rec (by omega : 3 ≤ B) hnz
    rw [← hq] at hwrec
    simp only [sSinglePos, beq_iff_eq, show n ≠ 0 by omega, ↓reduceIte]
    by_cases hsd : sdig B (n : ℤ) = 0
    · have he : (sStepPos B (B / 2) n).1 = B / 2 := h0.mpr hsd
      simp only [he, ↓reduceIte]
      simp only [hsd, ↓reduceIte, zero_add] at hwrec
      have hqpos : 0 < (sStepPos B (B / 2) n).2 := by
        by_contra h0'; have hq0 : squot B (n : ℤ) = 0 := by rw [← hq]; omega
        have := sdig_add_mul_squot B (n : ℤ); rw [hsd, hq0] at this; omega
      rw [ih (v + 1) (sStepPos B (B / 2) n).2 hqpos (by omega) (by omega)]
      congr 1; ext
      · rw [sVal_of_sdig_eq_zero (by omega) hnz hsd, ← hq]; omega
      · unfold sEncode; dsimp only; rw [sStrip_of_sdig_eq_zero (by omega) hnz hsd, ← hq]
    · have he : (sStepPos B (B / 2) n).1 ≠ B / 2 := fun h => hsd (h0.mp h)
      simp only [he, ↓reduceIte]
      simp only [hsd, ↓reduceIte] at hwrec
      have hq0 : (sStepPos B (B / 2) n).2 = 0 := by
        by_contra hqne
        have := sWeight_pos (by omega : 3 ≤ B) (by omega : ((sStepPos B (B / 2) n).2 : ℤ) ≠ 0)
        omega
      simp only [hq0, ↓reduceIte]
      congr 1; ext
      · rw [sVal_of_sdig_ne_zero hsd]; omega
      · unfold sEncode; dsimp only; rw [sStrip_of_sdig_ne_zero hsd, hdig]

-- === Fast 100% Pure-`ℕ` Specialized `W = 2, C = 3` Checker (NO `SBUpBst` Needed for `B = 32, 64, 128`!) ===

/-- 100% pure-`ℕ` single-pass `W = 2, C = 3` row checker (ZERO lists, ZERO redundant passes!). -/
def checkSBTwoRowNat (B b C : ℕ) (tree : RankBst) (e₀ : ℕ) (neg : Bool) (mag : ℕ) : Bool :=
  let H := B / 2
  let ok1 :=
    if neg || mag ≤ 1 then true
    else
      let y := syracuseStep mag
      if y ≤ 1 then true
      else match sKeyPosOdd B H C 2 y with
        | none => true
        | some ky => decide (tree.get ky < tree.get e₀)
  let okExact := checkRange 1 (C - 1) fun g =>
    let pw := B ^ g
    checkRange 1 H fun d₁ =>
      let x := if neg then d₁ * pw - mag else d₁ * pw + mag
      let y := syracuseStep x
      if y ≤ 1 then true
      else match sKeyPosOdd B H C 2 y with
        | none => true
        | some ky => decide (tree.get ky < tree.get (keySBStep B C e₀ g (H + d₁)))
  let t0 := snAdd neg (3 * mag) false 1
  let v := twoVal t0.2
  let sAmag := stripTwos t0.2
  let okIso :=
    if 2 ≤ sWeightNatAux B H t0.1 sAmag sAmag then true
    else
      let uShift := v / b
      let r := v % b
      let sh := uShift + if r = 0 then 0 else 1
      let S := if r = 0 then 1 else 2 ^ (b - r)
      let encA := sEncodeNat B H C t0.1 sAmag
      let topA := sTopNatAux B H t0.1 sAmag sAmag
      checkRange 1 H fun d₁ =>
        let U := S * (3 * d₁)
        match sSinglePos B H U 0 U with
        | none => true
        | some vu =>
          let glo := min C (C + vu.1 - (sh + topA))
          let rSrc := tree.get (keySBStep B C e₀ C (H + d₁))
          checkRange glo C fun ng =>
            decide (tree.get (keySBStep B C encA.1 ng vu.2) < rSrc)
  ok1 && okExact && okIso

/-- **Soundness of Fast Pure-`ℕ` `W = 2` Checker `checkSBTwoRowNat`** (covers `B = 32, 64, 128`!). -/
theorem checkSBTwoNat_sound {B b C : ℕ} (hB : B = 2 ^ b) (hb : 2 ≤ b) (hC : 3 ≤ C)
    {tree : RankBst}
    (hrows : sbCheckOddEnc B (checkSBTwoRowNat B b C tree) = true) :
    ∀ {d₀ : ℤ} {rest : List (ℕ × ℤ)} {x : ℕ},
      x % 2 = 1 → 1 < x →
      SRealizes B C d₀ rest (x : ℤ) → rest.length + 1 ≤ 2 →
      1 < syracuseStep x → sWeight B (syracuseStep x : ℤ) ≤ 2 →
      ∃ d₀' rest', SRealizes B C d₀' rest' (syracuseStep x : ℤ) ∧
        rest'.length + 1 ≤ 2 ∧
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
  obtain ⟨_, hxdig, _, hd₀, hd₀ne, hrest_p⟩ := sRealizes_props hB3 hC1 hx
  have hd₀_odd : d₀ % 2 ≠ 0 := by rw [← hxdig, sdig_mod_two hBeven]; omega
  have hrow := sbCheckOddEnc_sound hB4 hBeven hB4div hrows hd₀ hd₀_odd
  unfold checkSBTwoRowNat at hrow; dsimp only at hrow
  simp only [Bool.and_eq_true] at hrow
  have hsx_ne : (syracuseStep x : ℤ) ≠ 0 := by omega
  have hsx_odd : syracuseStep x % 2 = 1 := syracuseStep_mod_two x
  have hsx_dig : sdig B (syracuseStep x : ℤ) ≠ 0 := by
    intro h0; have := sdig_mod_two hBeven (syracuseStep x : ℤ); rw [h0] at this; omega
  have hk_sx := sKeyPosOdd_eq (C := C) hB4 hBeven (by decide) (by omega) hsx_odd hsx_wt
  cases rest with
  | nil =>
    have hx_eq : (x : ℤ) = d₀ := sRealizes_no_cap (by simp) hx
    have h1 := hrow.1.1
    have hnot_neg : decide (d₀ < 0) = false := by simp [show ¬ d₀ < 0 by omega]
    have hmag_x : d₀.natAbs = x := by omega
    rw [hnot_neg, hmag_x, hk_sx] at h1
    have hk_src : encSDig B d₀ = keySB B C d₀ [] := rfl
    rw [hk_src] at h1
    simp only [Bool.false_or, show ¬ x ≤ 1 by omega, show ¬ syracuseStep x ≤ 1 by omega,
      ↓reduceIte, decide_eq_true_eq] at h1
    have henc := sEncode_sound (C := C) hB3 hsx_ne
    rw [sStrip_of_sdig_ne_zero hsx_dig] at henc
    exact ⟨_, _, henc, by have := (sRealizes_props hB3 hC1 henc).2.2.1; omega, h1⟩
  | cons p tl =>
    cases tl with
    | cons _ _ => simp at hlen
    | nil =>
      rcases p with ⟨g, d₁⟩
      have hd1_pos : 0 < d₁ := by simpa using sRealizes_last_pos hB4 hC1 hx (by omega)
      have hp := hrest_p (g, d₁) (List.mem_cons_self ..)
      have hd1_hi : d₁ ≤ ((B / 2 : ℕ) : ℤ) := by
        have := (sdig_bounds hB3 d₁).2; rwa [hp.2.2.1] at this
      have hd1_nat : (d₁.toNat : ℤ) = d₁ := Int.toNat_of_nonneg (le_of_lt hd1_pos)
      have he_d1 : B / 2 + d₁.toNat = encSDig B d₁ := by unfold encSDig; omega
      by_cases hgC : g < C
      · have hx_eq : (x : ℤ) = d₀ + (B : ℤ) ^ g * d₁ := by
          have := sRealizes_no_cap (by simp [hp.1, hgC]) hx
          simpa [sbChunkVal] using this
        have hEx := checkRange_sound hrow.1.2 hp.1 (by omega)
        have hExd := checkRange_sound hEx (g := d₁.toNat) (by omega) (by omega)
        have hx_nat : (if decide (d₀ < 0) then d₁.toNat * B ^ g - d₀.natAbs else d₁.toNat * B ^ g + d₀.natAbs) = x := by
          by_cases hneg : d₀ < 0
          · simp only [hneg, decide_true, ↓reduceIte]
            have h1 : (d₁.toNat : ℤ) * (B : ℤ) ^ g = (B : ℤ) ^ g * d₁ := by rw [hd1_nat, mul_comm]
            have h2 : -(d₀.natAbs : ℤ) = d₀ := by omega
            have h3 : ((d₁.toNat * B ^ g : ℕ) : ℤ) = (B : ℤ) ^ g * d₁ := by push_cast; exact h1
            omega
          · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
            have h1 : (d₁.toNat : ℤ) * (B : ℤ) ^ g = (B : ℤ) ^ g * d₁ := by rw [hd1_nat, mul_comm]
            have h2 : (d₀.natAbs : ℤ) = d₀ := by omega
            have h3 : ((d₁.toNat * B ^ g + d₀.natAbs : ℕ) : ℤ) = (x : ℤ) := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, h1, h2]; linarith [hx_eq]
            exact_mod_cast h3
        rw [hx_nat, hk_sx, he_d1] at hExd
        have hk_src : keySBStep B C (encSDig B d₀) g (encSDig B d₁) = keySB B C d₀ [(g, d₁)] := rfl
        rw [hk_src] at hExd
        simp only [show ¬ syracuseStep x ≤ 1 by omega, ↓reduceIte, decide_eq_true_eq] at hExd
        have henc := sEncode_sound (C := C) hB3 hsx_ne
        rw [sStrip_of_sdig_ne_zero hsx_dig] at henc
        exact ⟨_, _, henc, by have := (sRealizes_props hB3 hC1 henc).2.2.1; omega, hExd⟩
      · have hg_eq : g = C := by omega
        subst g
        have hx' : SRealizes B C d₀ ([] ++ (C, d₁) :: []) (x : ℤ) := hx
        obtain ⟨ht0_ne, hsA_ne, hsA_dig, hsh_le, hsh_top, hS_pos, hS_le, gr, hgrC, y, hy, hyne, hsyr_eq, hsyr_wt⟩ :=
          sb_syr_carry_isolation hB hb hC (by omega : (0 : ℤ) < (x : ℤ)) (by simp) hx'
        rw [Int.toNat_natCast] at hsyr_eq hsyr_wt
        have hy_eq : y = d₁ := by simpa [sbChunkVal] using sRealizes_no_cap (by simp) hy
        rw [hy_eq] at hsyr_eq hsyr_wt
        simp only [sbChunkVal, sbChunkTop, zero_add] at hsyr_eq hsyr_wt hsh_le hsh_top ht0_ne hsA_ne hsA_dig hS_pos hS_le
        set t0 : ℤ := 3 * d₀ + 1
        set v := twoVal t0.natAbs
        set sA : ℤ := t0 / (2 : ℤ) ^ v
        set uShift := v / b
        set r := v % b
        set sh := uShift + if r = 0 then 0 else 1
        set S := if r = 0 then 1 else 2 ^ (b - r)
        set U : ℤ := (S : ℤ) * (3 * d₁)
        change 1 ≤ S at hS_pos
        change sh + sTop B sA ≤ 2 at hsh_top
        change sWeight B (syracuseStep x : ℤ) = sWeight B sA + sWeight B U at hsyr_wt
        change (syracuseStep x : ℤ) = sA + (B : ℤ) ^ (gr - sh) * U at hsyr_eq
        have hUne : U ≠ 0 := mul_ne_zero (by omega) (mul_ne_zero (by decide) (by omega))
        have hw_sA : 1 ≤ sWeight B sA := sWeight_pos hB3 hsA_ne
        have hw_U : 1 ≤ sWeight B U := sWeight_pos hB3 hUne
        have hw_sA1 : sWeight B sA = 1 := by omega
        have hw_U1 : sWeight B U = 1 := by omega
        -- Bridge `t0_sn` and `sAmag`!
        set t0_sn := snAdd (decide (d₀ < 0)) (3 * d₀.natAbs) false 1
        have ht0_sn_val : snVal t0_sn.1 t0_sn.2 = t0 := by
          rw [snAdd_val]; dsimp only [t0]
          by_cases hneg : d₀ < 0
          · simp only [hneg, decide_true, snVal, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [hneg, decide_false, snVal, Bool.false_eq_true, ↓reduceIte]; omega
        have ht0_sn_mag : t0_sn.2 = t0.natAbs := by rw [← ht0_sn_val, snVal_natAbs]
        have hsA_sn_val : snVal t0_sn.1 (stripTwos t0_sn.2) = sA := by
          obtain ⟨hmul, _, _⟩ := twoPow_mul_ediv_twoVal ht0_ne
          have h1 : (2 : ℤ) ^ v * snVal t0_sn.1 (stripTwos t0_sn.2) = t0 := by
            rw [← ht0_sn_val, ht0_sn_mag]
            have hm2 := twoVal_mul_stripTwos t0.natAbs
            cases t0_sn.1 <;> simp only [snVal, Bool.false_eq_true, ↓reduceIte]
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
        have hIso := hrow.2
        rw [hwA_eq, htopA_eq, hencA_eq, ht0_sn_mag] at hIso
        simp only [show ¬ 2 ≤ sWeight B sA by omega, ↓reduceIte] at hIso
        have hId := checkRange_sound hIso (g := d₁.toNat) (by omega) (by omega)
        have hU_nat_eq : ((S * (3 * d₁.toNat) : ℕ) : ℤ) = U := by
          dsimp only [U]; push_cast; rw [hd1_nat]
        have hU_pos : 0 < S * (3 * d₁.toNat) := Nat.mul_pos hS_pos (by omega)
        have hspU := sSinglePos_eq (C := C) hB4 hBeven (S * (3 * d₁.toNat)) 0 (S * (3 * d₁.toNat))
          hU_pos le_rfl (by rw [hU_nat_eq]; exact hw_U1)
        rw [hU_nat_eq, zero_add] at hspU
        rw [hspU, he_d1] at hId
        dsimp only at hId
        have hgap_ge : 1 ≤ gr - sh + sVal B U - sTop B sA := by omega
        have hgap_lo : min C (C + sVal B U - (sh + sTop B sA)) ≤
            min (gr - sh + sVal B U - sTop B sA) C :=
          Nat.le_min.mpr ⟨by omega, Nat.min_le_left _ _⟩
        have hrank := checkRange_sound hId hgap_lo (Nat.min_le_right _ _)
        rw [decide_eq_true_eq] at hrank
        have hk_src : keySBStep B C (encSDig B d₀) C (encSDig B d₁) = keySB B C d₀ [(C, d₁)] := rfl
        have hk_dst : keySBStep B C (encSDig B (sEncode B C sA).1)
            (min (gr - sh + sVal B U - sTop B sA) C) (encSDig B (sEncode B C U).1) =
            keySB B C (sEncode B C sA).1 [(min (gr - sh + sVal B U - sTop B sA) C, (sEncode B C U).1)] := rfl
        rw [hk_src, hk_dst] at hrank
        have hencA := sEncode_sound (C := C) hB3 hsA_ne
        rw [sStrip_of_sdig_ne_zero hsA_dig] at hencA
        have hencA_nil : (sEncode B C sA).2 = [] := by
          have hlenA := (sRealizes_props hB3 hC1 hencA).2.2.1
          rw [hw_sA1] at hlenA
          exact List.eq_nil_of_length_eq_zero (Nat.succ_injective hlenA.symm)
        have hencU := sEncode_sound (C := C) hB3 hUne
        obtain ⟨hUstr_eq, _, _, hUstr_wt, _⟩ := sStrip_spec hB3 hUne
        have hencU_nil : (sEncode B C U).2 = [] := by
          have hlenU := (sRealizes_props hB3 hC1 hencU).2.2.1
          rw [hUstr_wt, hw_U1] at hlenU
          exact List.eq_nil_of_length_eq_zero (Nat.succ_injective hlenU.symm)
        rw [hencA_nil] at hencA; rw [hencU_nil] at hencU
        have hcat := sRealizes_concat hB3 hC1 hencA hencU hgap_ge
        rw [List.nil_append] at hcat
        have hexp : sTop B sA + (gr - sh + sVal B U - sTop B sA) = (gr - sh) + sVal B U := by omega
        rw [hexp, pow_add, mul_assoc, ← hUstr_eq, ← hsyr_eq] at hcat
        exact ⟨_, _, hcat, by simp, hrank⟩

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

private def s32Tree : RankBst :=
  (.N 1512 1 (.N 779 1 (.N 324 4 (.N 130 9 (.N 120 16 (.N 31 4 (.N 25 5 (.N 23 4 (.L 19 1) .E) (.N 29 1 (.L 27 3) .E)) (.N 118 5 (.N 117 6 (.L 116 2) .E) (.L 119 1))) (.N 125 10 (.N 123 4 (.N 122 11 (.L 121 8) .E) (.L 124 7)) (.N 128 3 (.N 127 3 (.L 126 14) .E) (.L 129 6)))) (.N 314 5 (.N 164 1 (.N 156 1 (.N 152 3 (.L 131 4) .E) (.L 160 1)) (.N 193 1 (.N 189 1 (.L 185 2) .E) (.L 197 1))) (.N 319 8 (.N 317 9 (.N 316 14 (.L 315 6) .E) (.L 318 16)) (.N 322 6 (.N 321 8 (.L 320 11) .E) (.L 323 10))))) (.N 580 1 (.N 525 15 (.N 519 4 (.N 516 5 (.N 515 4 (.L 513 1) .E) (.N 518 1 (.L 517 3) .E)) (.N 523 3 (.N 521 5 (.L 520 2) .E) (.L 524 6))) (.N 547 2 (.N 545 13 (.N 527 13 (.L 526 4) .E) (.L 546 3)) (.N 578 1 (.N 549 1 (.L 548 1) .E) (.L 579 2)))) (.N 717 1 (.N 712 8 (.N 710 3 (.N 582 1 (.L 581 1) .E) (.L 711 15)) (.N 715 7 (.N 714 2 (.L 713 9) .E) (.L 716 10))) (.N 746 1 (.N 720 1 (.N 719 1 (.L 718 1) .E) (.L 744 1)) (.N 752 1 (.N 750 1 (.L 748 1) .E) (.L 777 1)))))) (.N 1144 1 (.N 948 2 (.N 915 14 (.N 910 8 (.N 785 1 (.N 783 1 (.L 781 1) .E) (.N 909 9 (.L 908 6) .E)) (.N 913 13 (.N 912 10 (.L 911 8) .E) (.L 914 6))) (.N 920 11 (.N 918 19 (.N 917 21 (.L 916 12) .E) (.L 919 4)) (.N 923 1 (.N 922 1 (.L 921 6) .E) (.L 944 1)))) (.N 1109 14 (.N 985 1 (.N 977 1 (.N 956 1 (.L 952 1) .E) (.L 981 2)) (.N 1107 9 (.N 1106 15 (.L 989 1) .E) (.L 1108 7))) (.N 1114 3 (.N 1112 3 (.N 1111 13 (.L 1110 4) .E) (.L 1113 5)) (.N 1140 1 (.N 1116 2 (.L 1115 2) .E) (.L 1142 1))))) (.N 1316 5 (.N 1306 3 (.N 1177 1 (.N 1173 1 (.N 1148 1 (.L 1146 2) .E) (.L 1175 1)) (.N 1304 4 (.N 1181 1 (.L 1179 2) .E) (.L 1305 4))) (.N 1311 13 (.N 1309 12 (.N 1308 10 (.L 1307 13) .E) (.L 1310 15)) (.N 1314 8 (.N 1313 10 (.L 1312 11) .E) (.L 1315 12)))) (.N 1502 13 (.N 1344 1 (.N 1319 3 (.N 1318 9 (.L 1317 7) .E) (.L 1337 1)) (.N 1377 1 (.N 1370 1 (.L 1352 2) .E) (.L 1385 2))) (.N 1507 2 (.N 1505 3 (.N 1504 12 (.L 1503 13) .E) (.L 1506 2)) (.N 1510 1 (.N 1509 1 (.L 1508 2) .E) (.L 1511 1))))))) (.N 2299 17 (.N 1904 1 (.N 1710 19 (.N 1700 7 (.N 1569 1 (.N 1540 1 (.N 1538 2 (.L 1536 1) .E) (.N 1544 1 (.L 1542 1) .E)) (.N 1575 1 (.N 1573 1 (.L 1571 2) .E) (.L 1577 1))) (.N 1705 17 (.N 1703 18 (.N 1702 17 (.L 1701 7) .E) (.L 1704 9)) (.N 1708 7 (.N 1707 18 (.L 1706 5) .E) (.L 1709 5)))) (.N 1769 1 (.N 1715 9 (.N 1713 15 (.N 1712 22 (.L 1711 8) .E) (.L 1714 3)) (.N 1744 1 (.N 1740 1 (.L 1736 1) .E) (.L 1748 2))) (.N 1899 7 (.N 1781 2 (.N 1777 1 (.L 1773 1) .E) (.L 1898 2)) (.N 1902 5 (.N 1901 7 (.L 1900 6) .E) (.L 1903 17))))) (.N 2103 7 (.N 1969 1 (.N 1936 1 (.N 1907 9 (.N 1906 16 (.L 1905 18) .E) (.N 1934 1 (.L 1932 1) .E)) (.N 1965 1 (.N 1940 1 (.L 1938 1) .E) (.L 1967 1))) (.N 2098 6 (.N 2096 5 (.N 1973 1 (.L 1971 1) .E) (.L 2097 2)) (.N 2101 6 (.N 2100 14 (.L 2099 7) .E) (.L 2102 9)))) (.N 2130 9 (.N 2108 11 (.N 2106 8 (.N 2105 5 (.L 2104 16) .E) (.L 2107 17)) (.N 2111 18 (.N 2110 8 (.L 2109 1) .E) (.L 2129 18))) (.N 2294 10 (.N 2163 2 (.N 2162 1 (.L 2144 1) .E) (.L 2177 1)) (.N 2297 12 (.N 2296 5 (.L 2295 11) .E) (.L 2298 6)))))) (.N 2692 10 (.N 2498 3 (.N 2363 1 (.N 2330 1 (.N 2302 1 (.N 2301 1 (.L 2300 3) .E) (.N 2328 1 (.L 2303 1) .E)) (.N 2336 1 (.N 2334 1 (.L 2332 1) .E) (.L 2361 1))) (.N 2493 16 (.N 2369 1 (.N 2367 1 (.L 2365 1) .E) (.L 2492 14)) (.N 2496 4 (.N 2495 6 (.L 2494 11) .E) (.L 2497 3)))) (.N 2528 1 (.N 2503 2 (.N 2501 2 (.N 2500 3 (.L 2499 18) .E) (.L 2502 2)) (.N 2506 1 (.N 2505 2 (.L 2504 2) .E) (.L 2507 1))) (.N 2565 2 (.N 2540 1 (.N 2536 1 (.L 2532 2) .E) (.L 2561 1)) (.N 2690 8 (.N 2573 1 (.L 2569 1) .E) (.L 2691 2))))) (.N 2900 10 (.N 2890 15 (.N 2697 4 (.N 2695 11 (.N 2694 19 (.L 2693 12) .E) (.L 2696 20)) (.N 2888 3 (.N 2699 5 (.L 2698 16) .E) (.L 2889 5))) (.N 2895 7 (.N 2893 6 (.N 2892 8 (.L 2891 2) .E) (.L 2894 9)) (.N 2898 7 (.N 2897 14 (.L 2896 2) .E) (.L 2899 6)))) (.N 3086 12 (.N 2928 1 (.N 2903 7 (.N 2902 14 (.L 2901 9) .E) (.L 2921 18)) (.N 2961 1 (.N 2954 1 (.L 2936 1) .E) (.L 2969 1))) (.N 3091 2 (.N 3089 11 (.N 3088 7 (.L 3087 10) .E) (.L 3090 2)) (.N 3094 1 (.N 3093 1 (.L 3092 1) .E) (.L 3095 1))))))))

private def s64Tree_p1 : RankBst :=
  (.N 1805 3 (.N 638 15 (.N 255 3 (.N 235 14 (.N 59 27 (.N 47 4 (.N 41 5 (.N 39 4 (.L 35 1) .E) (.N 45 1 (.L 43 3) .E)) (.N 55 3 (.N 51 5 (.L 49 2) .E) (.L 57 6))) (.N 230 21 (.N 228 7 (.N 63 25 (.L 61 4) .E) (.L 229 29)) (.N 233 31 (.N 232 7 (.L 231 16) .E) (.L 234 34)))) (.N 245 12 (.N 240 18 (.N 238 20 (.N 237 33 (.L 236 12) .E) (.L 239 5)) (.N 243 8 (.N 242 32 (.L 241 39) .E) (.L 244 13))) (.N 250 36 (.N 248 5 (.N 247 4 (.L 246 6) .E) (.L 249 12)) (.N 253 34 (.N 252 8 (.L 251 4) .E) (.L 254 8))))) (.N 618 2 (.N 320 1 (.N 300 1 (.N 258 9 (.N 257 3 (.L 256 11) .E) (.N 296 1 (.L 259 3) .E)) (.N 312 1 (.N 308 2 (.L 304 1) .E) (.L 316 1))) (.N 373 2 (.N 365 1 (.N 361 1 (.L 324 3) .E) (.L 369 1)) (.N 385 1 (.N 381 1 (.L 377 1) .E) (.L 389 3)))) (.N 628 26 (.N 623 8 (.N 621 1 (.N 620 5 (.L 619 6) .E) (.L 622 28)) (.N 626 7 (.N 625 4 (.L 624 11) .E) (.L 627 10))) (.N 633 4 (.N 631 6 (.N 630 3 (.L 629 3) .E) (.L 632 9)) (.N 636 11 (.N 635 12 (.L 634 7) .E) (.L 637 5)))))) (.N 1169 2 (.N 1027 33 (.N 1017 10 (.N 1012 28 (.N 1009 6 (.N 1008 5 (.L 639 31) .E) (.N 1011 9 (.L 1010 26) .E)) (.N 1015 20 (.N 1014 11 (.L 1013 8) .E) (.L 1016 18))) (.N 1022 15 (.N 1020 3 (.N 1019 13 (.L 1018 15) .E) (.L 1021 6)) (.N 1025 12 (.N 1024 30 (.L 1023 14) .E) (.L 1026 11)))) (.N 1037 9 (.N 1032 18 (.N 1030 13 (.N 1029 31 (.L 1028 15) .E) (.L 1031 7)) (.N 1035 6 (.N 1034 5 (.L 1033 11) .E) (.L 1036 32))) (.N 1088 1 (.N 1073 6 (.N 1039 19 (.L 1038 14) .E) (.L 1074 1)) (.N 1139 1 (.N 1138 2 (.L 1104 2) .E) (.L 1153 1))))) (.N 1417 1 (.N 1407 4 (.N 1402 17 (.N 1400 9 (.N 1399 17 (.L 1398 10) .E) (.L 1401 32)) (.N 1405 37 (.N 1404 8 (.L 1403 6) .E) (.L 1406 12))) (.N 1412 1 (.N 1410 7 (.N 1409 4 (.L 1408 20) .E) (.L 1411 3)) (.N 1415 1 (.N 1414 1 (.L 1413 1) .E) (.L 1416 1)))) (.N 1795 14 (.N 1790 15 (.N 1788 26 (.N 1419 1 (.L 1418 1) .E) (.L 1789 11)) (.N 1793 13 (.N 1792 11 (.L 1791 15) .E) (.L 1794 5))) (.N 1800 4 (.N 1798 4 (.N 1797 33 (.L 1796 4) .E) (.L 1799 7)) (.N 1803 3 (.N 1802 3 (.L 1801 3) .E) (.L 1804 3))))))) (.N 2577 16 (.N 2188 10 (.N 1880 1 (.N 1816 2 (.N 1811 2 (.N 1808 2 (.N 1807 2 (.L 1806 3) .E) (.N 1810 2 (.L 1809 2) .E)) (.N 1814 2 (.N 1813 2 (.L 1812 2) .E) (.L 1815 2))) (.N 1860 2 (.N 1819 1 (.N 1818 1 (.L 1817 1) .E) (.L 1856 1)) (.N 1872 1 (.N 1868 2 (.L 1864 1) .E) (.L 1876 2)))) (.N 2178 8 (.N 1933 2 (.N 1925 2 (.N 1921 1 (.L 1884 1) .E) (.L 1929 1)) (.N 1945 1 (.N 1941 2 (.L 1937 1) .E) (.L 1949 1))) (.N 2183 13 (.N 2181 32 (.N 2180 31 (.L 2179 22) .E) (.L 2182 28)) (.N 2186 7 (.N 2185 6 (.L 2184 16) .E) (.L 2187 33))))) (.N 2262 1 (.N 2198 15 (.N 2193 5 (.N 2191 6 (.N 2190 34 (.L 2189 13) .E) (.L 2192 15)) (.N 2196 28 (.N 2195 9 (.L 2194 19) .E) (.L 2197 4))) (.N 2252 1 (.N 2248 1 (.N 2246 1 (.L 2244 1) .E) (.L 2250 2)) (.N 2258 2 (.N 2256 1 (.L 2254 1) .E) (.L 2260 1)))) (.N 2327 1 (.N 2317 1 (.N 2313 1 (.N 2311 1 (.L 2309 1) .E) (.L 2315 2)) (.N 2323 2 (.N 2321 1 (.L 2319 1) .E) (.L 2325 1))) (.N 2572 2 (.N 2570 8 (.N 2569 27 (.L 2568 3) .E) (.L 2571 9)) (.N 2575 14 (.N 2574 22 (.L 2573 19) .E) (.L 2576 12)))))) (.N 2966 6 (.N 2598 6 (.N 2588 5 (.N 2583 8 (.N 2580 11 (.N 2579 13 (.L 2578 31) .E) (.N 2582 32 (.L 2581 16) .E)) (.N 2586 28 (.N 2585 6 (.L 2584 4) .E) (.L 2587 10))) (.N 2593 34 (.N 2591 18 (.N 2590 13 (.L 2589 31) .E) (.L 2592 12)) (.N 2596 32 (.N 2595 16 (.L 2594 16) .E) (.L 2597 6)))) (.N 2721 1 (.N 2656 1 (.N 2640 1 (.N 2633 19 (.L 2599 9) .E) (.L 2648 1)) (.N 2705 1 (.N 2698 3 (.L 2664 2) .E) (.L 2713 1))) (.N 2961 7 (.N 2959 10 (.N 2958 24 (.L 2729 2) .E) (.L 2960 14)) (.N 2964 11 (.N 2963 13 (.L 2962 12) .E) (.L 2965 5))))) (.N 3038 1 (.N 2976 1 (.N 2971 2 (.N 2969 2 (.N 2968 2 (.L 2967 2) .E) (.L 2970 2)) (.N 2974 1 (.N 2973 1 (.L 2972 1) .E) (.L 2975 1))) (.N 3028 1 (.N 3024 1 (.N 2978 1 (.L 2977 1) .E) (.L 3026 1)) (.N 3034 1 (.N 3032 1 (.L 3030 1) .E) (.L 3036 1)))) (.N 3103 1 (.N 3093 1 (.N 3089 1 (.N 3042 1 (.L 3040 1) .E) (.L 3091 1)) (.N 3099 1 (.N 3097 1 (.L 3095 1) .E) (.L 3101 1))) (.N 3350 8 (.N 3348 6 (.N 3107 1 (.L 3105 1) .E) (.L 3349 1)) (.N 3353 3 (.N 3352 10 (.L 3351 4) .E) (.L 3354 6))))))))

private def s64Tree_p2 : RankBst :=
  (.N 4659 2 (.N 3887 1 (.N 3738 6 (.N 3376 32 (.N 3366 17 (.N 3361 27 (.N 3358 31 (.N 3357 5 (.L 3356 12) .E) (.N 3360 11 (.L 3359 3) .E)) (.N 3364 4 (.N 3363 25 (.L 3362 9) .E) (.L 3365 2))) (.N 3371 24 (.N 3369 8 (.N 3368 15 (.L 3367 10) .E) (.L 3370 8)) (.N 3374 6 (.N 3373 6 (.L 3372 12) .E) (.L 3375 27)))) (.N 3440 1 (.N 3420 1 (.N 3379 25 (.N 3378 4 (.L 3377 9) .E) (.L 3416 3)) (.N 3432 1 (.N 3428 1 (.L 3424 1) .E) (.L 3436 1))) (.N 3493 1 (.N 3485 1 (.N 3481 3 (.L 3444 1) .E) (.L 3489 1)) (.N 3505 1 (.N 3501 1 (.L 3497 1) .E) (.L 3509 1))))) (.N 3758 15 (.N 3748 31 (.N 3743 13 (.N 3741 20 (.N 3740 8 (.L 3739 9) .E) (.L 3742 10)) (.N 3746 12 (.N 3745 14 (.L 3744 6) .E) (.L 3747 33))) (.N 3753 19 (.N 3751 6 (.N 3750 11 (.L 3749 7) .E) (.L 3752 9)) (.N 3756 17 (.N 3755 17 (.L 3754 4) .E) (.L 3757 7)))) (.N 3822 1 (.N 3812 1 (.N 3808 1 (.N 3806 1 (.L 3804 1) .E) (.L 3810 1)) (.N 3818 2 (.N 3816 1 (.L 3814 1) .E) (.L 3820 1))) (.N 3877 1 (.N 3873 1 (.N 3871 1 (.L 3869 1) .E) (.L 3875 1)) (.N 3883 2 (.N 3881 1 (.L 3879 1) .E) (.L 3885 1)))))) (.N 4260 2 (.N 4148 26 (.N 4138 8 (.N 4133 3 (.N 4130 3 (.N 4129 4 (.L 4128 1) .E) (.N 4132 5 (.L 4131 4) .E)) (.N 4136 2 (.N 4135 25 (.L 4134 27) .E) (.L 4137 10))) (.N 4143 25 (.N 4141 27 (.N 4140 6 (.L 4139 24) .E) (.L 4142 9)) (.N 4146 2 (.N 4145 23 (.L 4144 7) .E) (.L 4147 10)))) (.N 4158 14 (.N 4153 17 (.N 4151 24 (.N 4150 19 (.L 4149 8) .E) (.L 4152 6)) (.N 4156 9 (.N 4155 10 (.L 4154 22) .E) (.L 4157 9))) (.N 4196 1 (.N 4194 3 (.N 4193 5 (.L 4159 14) .E) (.L 4195 2)) (.N 4258 2 (.N 4224 1 (.L 4197 1) .E) (.L 4259 3))))) (.N 4534 1 (.N 4524 16 (.N 4519 9 (.N 4289 1 (.N 4262 1 (.L 4261 1) .E) (.L 4518 27)) (.N 4522 16 (.N 4521 14 (.L 4520 19) .E) (.L 4523 13))) (.N 4529 18 (.N 4527 10 (.N 4526 6 (.L 4525 8) .E) (.L 4528 31)) (.N 4532 1 (.N 4531 16 (.L 4530 34) .E) (.L 4533 1)))) (.N 4594 2 (.N 4584 1 (.N 4537 1 (.N 4536 1 (.L 4535 1) .E) (.L 4538 1)) (.N 4590 2 (.N 4588 1 (.L 4586 2) .E) (.L 4592 1))) (.N 4649 1 (.N 4600 1 (.N 4598 1 (.L 4596 1) .E) (.L 4602 1)) (.N 4655 2 (.N 4653 1 (.L 4651 2) .E) (.L 4657 1))))))) (.N 5378 3 (.N 4992 1 (.N 4924 35 (.N 4914 6 (.N 4909 20 (.N 4665 1 (.N 4663 1 (.L 4661 1) .E) (.N 4908 9 (.L 4667 1) .E)) (.N 4912 33 (.N 4911 14 (.L 4910 13) .E) (.L 4913 7))) (.N 4919 8 (.N 4917 7 (.N 4916 17 (.L 4915 19) .E) (.L 4918 31)) (.N 4922 6 (.N 4921 5 (.L 4920 34) .E) (.L 4923 6)))) (.N 4934 16 (.N 4929 4 (.N 4927 7 (.N 4926 8 (.L 4925 4) .E) (.L 4928 6)) (.N 4932 29 (.N 4931 18 (.L 4930 8) .E) (.L 4933 3))) (.N 4939 1 (.N 4937 1 (.N 4936 1 (.L 4935 3) .E) (.L 4938 1)) (.N 4984 1 (.N 4980 2 (.L 4976 1) .E) (.L 4988 2))))) (.N 5306 7 (.N 5065 1 (.N 5045 2 (.N 5004 1 (.N 5000 1 (.L 4996 2) .E) (.L 5041 1)) (.N 5057 1 (.N 5053 2 (.L 5049 1) .E) (.L 5061 2))) (.N 5301 8 (.N 5299 14 (.N 5298 9 (.L 5069 1) .E) (.L 5300 13)) (.N 5304 16 (.N 5303 18 (.L 5302 10) .E) (.L 5305 9)))) (.N 5316 6 (.N 5311 7 (.N 5309 5 (.N 5308 20 (.L 5307 7) .E) (.L 5310 11)) (.N 5314 35 (.N 5313 19 (.L 5312 6) .E) (.L 5315 17))) (.N 5368 1 (.N 5364 1 (.N 5318 2 (.L 5317 2) .E) (.L 5366 1)) (.N 5374 1 (.N 5372 1 (.L 5370 2) .E) (.L 5376 1)))))) (.N 5716 32 (.N 5696 23 (.N 5445 1 (.N 5435 2 (.N 5429 1 (.N 5382 1 (.L 5380 1) .E) (.N 5433 1 (.L 5431 1) .E)) (.N 5441 1 (.N 5439 1 (.L 5437 1) .E) (.L 5443 3))) (.N 5691 25 (.N 5689 25 (.N 5688 4 (.L 5447 1) .E) (.L 5690 24)) (.N 5694 10 (.N 5693 24 (.L 5692 10) .E) (.L 5695 14)))) (.N 5706 12 (.N 5701 10 (.N 5699 13 (.N 5698 14 (.L 5697 8) .E) (.L 5700 17)) (.N 5704 12 (.N 5703 5 (.L 5702 7) .E) (.L 5705 12))) (.N 5711 4 (.N 5709 14 (.N 5708 9 (.L 5707 4) .E) (.L 5710 13)) (.N 5714 11 (.N 5713 3 (.L 5712 29) .E) (.L 5715 3))))) (.N 6084 3 (.N 5825 1 (.N 5760 1 (.N 5719 3 (.N 5718 5 (.L 5717 3) .E) (.L 5753 1)) (.N 5784 3 (.N 5776 1 (.L 5768 2) .E) (.L 5818 1))) (.N 6079 14 (.N 5849 3 (.N 5841 1 (.L 5833 2) .E) (.L 6078 25)) (.N 6082 4 (.N 6081 5 (.L 6080 13) .E) (.L 6083 4)))) (.N 6094 1 (.N 6089 2 (.N 6087 2 (.N 6086 3 (.L 6085 3) .E) (.L 6088 2)) (.N 6092 1 (.N 6091 2 (.L 6090 2) .E) (.L 6093 1))) (.N 6144 1 (.N 6097 1 (.N 6096 1 (.L 6095 1) .E) (.L 6098 1)) (.N 6150 3 (.N 6148 1 (.L 6146 2) .E) (.L 6152 1))))))))

private def s64Tree_p3 : RankBst :=
  (.N 7656 1 (.N 6876 33 (.N 6494 22 (.N 6474 27 (.N 6221 1 (.N 6211 2 (.N 6160 1 (.N 6158 1 (.L 6156 1) .E) (.N 6209 1 (.L 6162 1) .E)) (.N 6217 1 (.N 6215 3 (.L 6213 1) .E) (.L 6219 2))) (.N 6469 30 (.N 6227 1 (.N 6225 1 (.L 6223 1) .E) (.L 6468 7)) (.N 6472 5 (.N 6471 30 (.L 6470 29) .E) (.L 6473 8)))) (.N 6484 12 (.N 6479 8 (.N 6477 15 (.N 6476 7 (.L 6475 9) .E) (.L 6478 8)) (.N 6482 14 (.N 6481 21 (.L 6480 6) .E) (.L 6483 9))) (.N 6489 14 (.N 6487 15 (.N 6486 33 (.L 6485 40) .E) (.L 6488 26)) (.N 6492 18 (.N 6491 41 (.L 6490 19) .E) (.L 6493 5))))) (.N 6625 1 (.N 6552 1 (.N 6499 42 (.N 6497 37 (.N 6496 9 (.L 6495 27) .E) (.L 6498 14)) (.N 6544 1 (.N 6540 1 (.L 6536 1) .E) (.L 6548 2))) (.N 6605 1 (.N 6564 2 (.N 6560 1 (.L 6556 1) .E) (.L 6601 1)) (.N 6617 1 (.N 6613 2 (.L 6609 1) .E) (.L 6621 1)))) (.N 6866 7 (.N 6861 30 (.N 6859 7 (.N 6858 7 (.L 6629 2) .E) (.L 6860 29)) (.N 6864 16 (.N 6863 29 (.L 6862 21) .E) (.L 6865 30))) (.N 6871 27 (.N 6869 8 (.N 6868 31 (.L 6867 5) .E) (.L 6870 34)) (.N 6874 12 (.N 6873 9 (.L 6872 14) .E) (.L 6875 7)))))) (.N 7266 10 (.N 7005 1 (.N 6940 1 (.N 6930 1 (.N 6924 1 (.N 6878 20 (.L 6877 15) .E) (.N 6928 1 (.L 6926 1) .E)) (.N 6936 1 (.N 6934 1 (.L 6932 1) .E) (.L 6938 1))) (.N 6995 1 (.N 6991 1 (.N 6989 1 (.L 6942 1) .E) (.L 6993 1)) (.N 7001 1 (.N 6999 1 (.L 6997 1) .E) (.L 7003 1)))) (.N 7256 28 (.N 7251 7 (.N 7249 7 (.N 7248 2 (.L 7007 1) .E) (.L 7250 6)) (.N 7254 1 (.N 7253 29 (.L 7252 5) .E) (.L 7255 30))) (.N 7261 16 (.N 7259 29 (.N 7258 8 (.L 7257 21) .E) (.L 7260 11)) (.N 7264 7 (.N 7263 30 (.L 7262 4) .E) (.L 7265 7))))) (.N 7393 1 (.N 7276 9 (.N 7271 8 (.N 7269 31 (.N 7268 26 (.L 7267 5) .E) (.L 7270 3)) (.N 7274 6 (.N 7273 34 (.L 7272 3) .E) (.L 7275 27))) (.N 7314 42 (.N 7279 9 (.N 7278 4 (.L 7277 14) .E) (.L 7313 9)) (.N 7378 2 (.N 7344 1 (.L 7328 1) .E) (.L 7379 2)))) (.N 7646 7 (.N 7641 13 (.N 7639 12 (.N 7638 23 (.L 7409 1) .E) (.L 7640 29)) (.N 7644 11 (.N 7643 29 (.L 7642 7) .E) (.L 7645 19))) (.N 7651 27 (.N 7649 10 (.N 7648 20 (.L 7647 10) .E) (.L 7650 5)) (.N 7654 1 (.N 7653 1 (.L 7652 1) .E) (.L 7655 1))))))) (.N 8428 5 (.N 8046 33 (.N 7785 1 (.N 7720 1 (.N 7710 2 (.N 7704 1 (.N 7658 1 (.L 7657 1) .E) (.N 7708 1 (.L 7706 2) .E)) (.N 7716 1 (.N 7714 2 (.L 7712 1) .E) (.L 7718 1))) (.N 7775 2 (.N 7771 2 (.N 7769 1 (.L 7722 1) .E) (.L 7773 1)) (.N 7781 1 (.N 7779 2 (.L 7777 1) .E) (.L 7783 1)))) (.N 8036 17 (.N 8031 30 (.N 8029 18 (.N 8028 28 (.L 7787 1) .E) (.L 8030 3)) (.N 8034 32 (.N 8033 18 (.L 8032 15) .E) (.L 8035 30))) (.N 8041 21 (.N 8039 8 (.N 8038 5 (.L 8037 38) .E) (.L 8040 11)) (.N 8044 35 (.N 8043 11 (.L 8042 14) .E) (.L 8045 4))))) (.N 8120 1 (.N 8056 1 (.N 8051 2 (.N 8049 2 (.N 8048 2 (.L 8047 2) .E) (.L 8050 2)) (.N 8054 2 (.N 8053 2 (.L 8052 2) .E) (.L 8055 2))) (.N 8100 2 (.N 8059 1 (.N 8058 1 (.L 8057 1) .E) (.L 8096 1)) (.N 8112 1 (.N 8108 3 (.L 8104 1) .E) (.L 8116 2)))) (.N 8418 2 (.N 8173 3 (.N 8165 2 (.N 8161 1 (.L 8124 1) .E) (.L 8169 1)) (.N 8185 1 (.N 8181 2 (.L 8177 1) .E) (.L 8189 1))) (.N 8423 12 (.N 8421 4 (.N 8420 11 (.L 8419 12) .E) (.L 8422 5)) (.N 8426 28 (.N 8425 30 (.L 8424 32) .E) (.L 8427 21)))))) (.N 8818 8 (.N 8549 1 (.N 8484 1 (.N 8434 7 (.N 8431 7 (.N 8430 11 (.L 8429 18) .E) (.N 8433 30 (.L 8432 9) .E)) (.N 8437 15 (.N 8436 33 (.L 8435 9) .E) (.L 8438 26))) (.N 8494 1 (.N 8490 2 (.N 8488 1 (.L 8486 1) .E) (.L 8492 1)) (.N 8500 1 (.N 8498 2 (.L 8496 1) .E) (.L 8502 1)))) (.N 8808 5 (.N 8559 1 (.N 8555 2 (.N 8553 1 (.L 8551 1) .E) (.L 8557 1)) (.N 8565 1 (.N 8563 2 (.L 8561 1) .E) (.L 8567 1))) (.N 8813 6 (.N 8811 7 (.N 8810 6 (.L 8809 2) .E) (.L 8812 26)) (.N 8816 28 (.N 8815 7 (.L 8814 9) .E) (.L 8817 5))))) (.N 8838 14 (.N 8828 15 (.N 8823 30 (.N 8821 1 (.N 8820 11 (.L 8819 29) .E) (.L 8822 20)) (.N 8826 10 (.N 8825 28 (.L 8824 18) .E) (.L 8827 21))) (.N 8833 11 (.N 8831 29 (.N 8830 13 (.L 8829 8) .E) (.L 8832 3)) (.N 8836 15 (.N 8835 16 (.L 8834 6) .E) (.L 8837 4)))) (.N 8961 1 (.N 8896 1 (.N 8880 1 (.N 8873 9 (.L 8839 30) .E) (.L 8888 1)) (.N 8945 1 (.N 8938 1 (.L 8904 1) .E) (.L 8953 1))) (.N 9201 12 (.N 9199 23 (.N 9198 10 (.L 8969 1) .E) (.L 9200 17)) (.N 9204 32 (.N 9203 29 (.L 9202 9) .E) (.L 9205 13))))))))

private def s64Tree_p4 : RankBst :=
  (.N 10499 1 (.N 9978 26 (.N 9596 11 (.N 9280 1 (.N 9217 1 (.N 9212 1 (.N 9209 2 (.N 9208 2 (.L 9207 2) .E) (.N 9211 2 (.L 9210 2) .E)) (.N 9215 1 (.N 9214 1 (.L 9213 1) .E) (.L 9216 1))) (.N 9270 1 (.N 9266 1 (.N 9264 1 (.L 9218 1) .E) (.L 9268 1)) (.N 9276 1 (.N 9274 1 (.L 9272 1) .E) (.L 9278 1)))) (.N 9345 1 (.N 9335 1 (.N 9331 1 (.N 9329 1 (.L 9282 1) .E) (.L 9333 1)) (.N 9341 1 (.N 9339 1 (.L 9337 1) .E) (.L 9343 1))) (.N 9591 7 (.N 9589 28 (.N 9588 5 (.L 9347 1) .E) (.L 9590 11)) (.N 9594 9 (.N 9593 3 (.L 9592 26) .E) (.L 9595 7))))) (.N 9616 15 (.N 9606 33 (.N 9601 32 (.N 9599 29 (.N 9598 13 (.L 9597 15) .E) (.L 9600 9)) (.N 9604 18 (.N 9603 30 (.L 9602 20) .E) (.L 9605 17))) (.N 9611 29 (.N 9609 5 (.N 9608 6 (.L 9607 21) .E) (.L 9610 13)) (.N 9614 8 (.N 9613 11 (.L 9612 13) .E) (.L 9615 16)))) (.N 9680 1 (.N 9660 1 (.N 9619 30 (.N 9618 14 (.L 9617 14) .E) (.L 9656 1)) (.N 9672 1 (.N 9668 1 (.L 9664 1) .E) (.L 9676 1))) (.N 9733 1 (.N 9725 1 (.N 9721 1 (.L 9684 2) .E) (.L 9729 1)) (.N 9745 1 (.N 9741 1 (.L 9737 1) .E) (.L 9749 2)))))) (.N 10369 5 (.N 10044 1 (.N 9989 18 (.N 9984 15 (.N 9981 18 (.N 9980 11 (.L 9979 28) .E) (.N 9983 3 (.L 9982 15) .E)) (.N 9987 15 (.N 9986 11 (.L 9985 30) .E) (.L 9988 13))) (.N 9994 4 (.N 9992 14 (.N 9991 32 (.L 9990 5) .E) (.L 9993 30)) (.N 9997 38 (.N 9996 33 (.L 9995 17) .E) (.L 9998 4)))) (.N 10109 1 (.N 10054 1 (.N 10050 1 (.N 10048 1 (.L 10046 1) .E) (.L 10052 1)) (.N 10060 1 (.N 10058 2 (.L 10056 1) .E) (.L 10062 1))) (.N 10119 1 (.N 10115 1 (.N 10113 1 (.L 10111 1) .E) (.L 10117 1)) (.N 10125 1 (.N 10123 2 (.L 10121 1) .E) (.L 10127 1))))) (.N 10391 29 (.N 10380 1 (.N 10375 7 (.N 10373 6 (.N 10371 2 (.L 10370 1) .E) (.L 10374 4)) (.N 10378 3 (.N 10377 26 (.L 10376 5) .E) (.L 10379 6))) (.N 10385 28 (.N 10383 7 (.N 10382 4 (.L 10381 9) .E) (.L 10384 2)) (.N 10389 8 (.N 10387 5 (.L 10386 5) .E) (.L 10390 3)))) (.N 10434 9 (.N 10396 4 (.N 10394 27 (.N 10393 11 (.L 10392 6) .E) (.L 10395 1)) (.N 10399 30 (.N 10398 25 (.L 10397 20) .E) (.L 10433 30))) (.N 10439 27 (.N 10437 15 (.N 10436 9 (.L 10435 8) .E) (.L 10438 41)) (.N 10442 38 (.N 10441 23 (.L 10440 42) .E) (.L 10498 1))))))) (.N 11541 6 (.N 11159 12 (.N 10770 16 (.N 10760 22 (.N 10505 2 (.N 10502 1 (.N 10501 2 (.L 10500 1) .E) (.N 10504 1 (.L 10503 1) .E)) (.N 10758 8 (.N 10507 1 (.L 10506 1) .E) (.L 10759 2))) (.N 10765 4 (.N 10763 11 (.N 10762 31 (.L 10761 12) .E) (.L 10764 32)) (.N 10768 13 (.N 10767 5 (.L 10766 28) .E) (.L 10769 12)))) (.N 11149 10 (.N 10775 1 (.N 10773 1 (.N 10772 1 (.L 10771 32) .E) (.L 10774 1)) (.N 10778 1 (.N 10777 1 (.L 10776 1) .E) (.L 11148 8))) (.N 11154 9 (.N 11152 31 (.N 11151 12 (.L 11150 6) .E) (.L 11153 11)) (.N 11157 15 (.N 11156 17 (.L 11155 4) .E) (.L 11158 8))))) (.N 11179 1 (.N 11169 5 (.N 11164 35 (.N 11162 4 (.N 11161 32 (.L 11160 6) .E) (.L 11163 19)) (.N 11167 15 (.N 11166 10 (.L 11165 7) .E) (.L 11168 10))) (.N 11174 16 (.N 11172 34 (.N 11171 18 (.L 11170 13) .E) (.L 11173 8)) (.N 11177 1 (.N 11176 1 (.L 11175 5) .E) (.L 11178 1)))) (.N 11285 2 (.N 11232 1 (.N 11224 1 (.N 11220 2 (.L 11216 1) .E) (.L 11228 2)) (.N 11244 1 (.N 11240 1 (.L 11236 2) .E) (.L 11281 1))) (.N 11305 1 (.N 11297 1 (.N 11293 2 (.L 11289 1) .E) (.L 11301 2)) (.N 11539 16 (.N 11538 19 (.L 11309 1) .E) (.L 11540 16)))))) (.N 11951 29 (.N 11931 23 (.N 11552 3 (.N 11547 4 (.N 11544 6 (.N 11543 34 (.L 11542 31) .E) (.N 11546 22 (.L 11545 5) .E)) (.N 11550 3 (.N 11549 4 (.L 11548 36) .E) (.L 11551 3))) (.N 11557 2 (.N 11555 3 (.N 11554 3 (.L 11553 3) .E) (.L 11556 2)) (.N 11929 10 (.N 11928 3 (.L 11558 2) .E) (.L 11930 27)))) (.N 11941 32 (.N 11936 2 (.N 11934 9 (.N 11933 17 (.L 11932 8) .E) (.L 11935 12)) (.N 11939 29 (.N 11938 19 (.L 11937 9) .E) (.L 11940 22))) (.N 11946 16 (.N 11944 12 (.N 11943 13 (.L 11942 14) .E) (.L 11945 17)) (.N 11949 6 (.N 11948 31 (.L 11947 7) .E) (.L 11950 13))))) (.N 12319 8 (.N 12000 1 (.N 11956 32 (.N 11954 16 (.N 11953 8 (.L 11952 11) .E) (.L 11955 11)) (.N 11959 19 (.N 11958 8 (.L 11957 37) .E) (.L 11993 1))) (.N 12065 1 (.N 12024 2 (.N 12016 1 (.L 12008 2) .E) (.L 12058 1)) (.N 12089 2 (.N 12081 1 (.L 12073 2) .E) (.L 12318 24)))) (.N 12329 2 (.N 12324 3 (.N 12322 14 (.N 12321 12 (.L 12320 10) .E) (.L 12323 3)) (.N 12327 2 (.N 12326 3 (.L 12325 3) .E) (.L 12328 2))) (.N 12334 1 (.N 12332 1 (.N 12331 1 (.L 12330 2) .E) (.L 12333 1)) (.N 12337 1 (.N 12336 1 (.L 12335 1) .E) (.L 12338 1))))))))

private def s64Tree : RankBst :=
  (.N 6154 2 (.N 3355 4 s64Tree_p1 s64Tree_p2) (.N 9206 17 s64Tree_p3 s64Tree_p4))

private def s128Tree_p1 : RankBst :=
  (.N 1260 24 (.N 502 3 (.N 462 39 (.N 109 3 (.N 89 6 (.N 77 1 (.N 73 5 (.N 71 4 (.L 67 1) .E) (.L 75 3)) (.N 83 5 (.N 81 2 (.L 79 4) .E) (.L 87 3))) (.N 99 2 (.N 95 38 (.N 93 4 (.L 91 40) .E) (.L 97 7)) (.N 105 39 (.N 103 10 (.L 101 5) .E) (.L 107 8)))) (.N 452 7 (.N 119 40 (.N 115 6 (.N 113 6 (.L 111 37) .E) (.L 117 1)) (.N 125 4 (.N 123 9 (.L 121 9) .E) (.L 127 38))) (.N 457 8 (.N 455 40 (.N 454 5 (.L 453 42) .E) (.L 456 7)) (.N 460 12 (.N 459 14 (.L 458 6) .E) (.L 461 46))))) (.N 482 33 (.N 472 5 (.N 467 14 (.N 465 35 (.N 464 18 (.L 463 32) .E) (.L 466 9)) (.N 470 41 (.N 469 12 (.L 468 26) .E) (.L 471 29))) (.N 477 47 (.N 475 10 (.N 474 8 (.L 473 44) .E) (.L 476 8)) (.N 480 11 (.N 479 35 (.L 478 11) .E) (.L 481 45)))) (.N 492 10 (.N 487 11 (.N 485 24 (.N 484 19 (.L 483 21) .E) (.L 486 31)) (.N 490 10 (.N 489 41 (.L 488 17) .E) (.L 491 22))) (.N 497 13 (.N 495 44 (.N 494 15 (.L 493 15) .E) (.L 496 20)) (.N 500 54 (.N 499 18 (.L 498 13) .E) (.L 501 15)))))) (.N 753 1 (.N 608 1 (.N 512 14 (.N 507 16 (.N 505 16 (.N 504 11 (.L 503 42) .E) (.L 506 6)) (.N 510 28 (.N 509 45 (.L 508 57) .E) (.L 511 62))) (.N 588 1 (.N 515 9 (.N 514 14 (.L 513 50) .E) (.L 584 1)) (.N 600 1 (.N 596 2 (.L 592 1) .E) (.L 604 1)))) (.N 713 1 (.N 628 2 (.N 620 1 (.N 616 1 (.L 612 2) .E) (.L 624 1)) (.N 640 1 (.N 636 1 (.L 632 1) .E) (.L 644 2))) (.N 733 1 (.N 725 2 (.N 721 1 (.L 717 1) .E) (.L 729 1)) (.N 745 1 (.N 741 2 (.L 737 1) .E) (.L 749 1))))) (.N 1240 45 (.N 1230 7 (.N 773 2 (.N 765 1 (.N 761 1 (.L 757 2) .E) (.L 769 1)) (.N 1228 34 (.N 1227 42 (.L 1226 7) .E) (.L 1229 16))) (.N 1235 46 (.N 1233 14 (.N 1232 47 (.L 1231 44) .E) (.L 1234 12)) (.N 1238 18 (.N 1237 49 (.L 1236 20) .E) (.L 1239 52)))) (.N 1250 8 (.N 1245 11 (.N 1243 12 (.N 1242 26 (.L 1241 31) .E) (.L 1244 53)) (.N 1248 49 (.N 1247 56 (.L 1246 5) .E) (.L 1249 10))) (.N 1255 26 (.N 1253 35 (.N 1252 8 (.L 1251 47) .E) (.L 1254 11)) (.N 1258 19 (.N 1257 21 (.L 1256 9) .E) (.L 1259 24))))))) (.N 2259 1 (.N 2031 38 (.N 2011 3 (.N 2001 6 (.N 1265 22 (.N 1263 58 (.N 1262 17 (.L 1261 6) .E) (.L 1264 22)) (.N 1268 20 (.N 1267 15 (.L 1266 10) .E) (.L 2000 2))) (.N 2006 11 (.N 2004 41 (.N 2003 1 (.L 2002 5) .E) (.L 2005 8)) (.N 2009 10 (.N 2008 7 (.L 2007 4) .E) (.L 2010 39)))) (.N 2021 44 (.N 2016 7 (.N 2014 9 (.N 2013 6 (.L 2012 3) .E) (.L 2015 4)) (.N 2019 5 (.N 2018 24 (.L 2017 12) .E) (.L 2020 15))) (.N 2026 18 (.N 2024 42 (.N 2023 3 (.L 2022 13) .E) (.L 2025 11)) (.N 2029 9 (.N 2028 45 (.L 2027 40) .E) (.L 2030 33))))) (.N 2051 6 (.N 2041 15 (.N 2036 17 (.N 2034 31 (.N 2033 4 (.L 2032 43) .E) (.L 2035 2)) (.N 2039 10 (.N 2038 46 (.L 2037 17) .E) (.L 2040 34))) (.N 2046 13 (.N 2044 5 (.N 2043 8 (.L 2042 15) .E) (.L 2045 8)) (.N 2049 25 (.N 2048 42 (.L 2047 37) .E) (.L 2050 13)))) (.N 2061 4 (.N 2056 16 (.N 2054 52 (.N 2053 6 (.L 2052 11) .E) (.L 2055 40)) (.N 2059 9 (.N 2058 28 (.L 2057 45) .E) (.L 2060 14))) (.N 2144 3 (.N 2129 14 (.N 2063 38 (.L 2062 14) .E) (.L 2130 14)) (.N 2192 1 (.N 2176 1 (.L 2160 1) .E) (.L 2258 1)))))) (.N 2809 1 (.N 2789 14 (.N 2779 20 (.N 2774 36 (.N 2305 1 (.N 2289 1 (.L 2273 3) .E) (.L 2321 1)) (.N 2777 11 (.N 2776 51 (.L 2775 42) .E) (.L 2778 7))) (.N 2784 56 (.N 2782 24 (.N 2781 50 (.L 2780 28) .E) (.L 2783 46)) (.N 2787 35 (.N 2786 59 (.L 2785 32) .E) (.L 2788 21)))) (.N 2799 47 (.N 2794 16 (.N 2792 6 (.N 2791 24 (.L 2790 26) .E) (.L 2793 19)) (.N 2797 7 (.N 2796 44 (.L 2795 56) .E) (.L 2798 35))) (.N 2804 1 (.N 2802 40 (.N 2801 16 (.L 2800 5) .E) (.L 2803 1)) (.N 2807 1 (.N 2806 1 (.L 2805 1) .E) (.L 2808 1))))) (.N 3560 23 (.N 3550 15 (.N 2814 1 (.N 2812 1 (.N 2811 1 (.L 2810 1) .E) (.L 2813 1)) (.N 3548 41 (.N 2816 1 (.L 2815 1) .E) (.L 3549 3))) (.N 3555 14 (.N 3553 5 (.N 3552 17 (.L 3551 45) .E) (.L 3554 11)) (.N 3558 10 (.N 3557 46 (.L 3556 48) .E) (.L 3559 8)))) (.N 3570 49 (.N 3565 12 (.N 3563 14 (.N 3562 21 (.L 3561 35) .E) (.L 3564 8)) (.N 3568 10 (.N 3567 29 (.L 3566 14) .E) (.L 3569 44))) (.N 3575 16 (.N 3573 47 (.N 3572 18 (.L 3571 10) .E) (.L 3574 15)) (.N 3578 50 (.N 3577 45 (.L 3576 40) .E) (.L 3579 8))))))))

private def s128Tree_p2 : RankBst :=
  (.N 5149 6 (.N 4338 7 (.N 3712 1 (.N 3600 2 (.N 3590 2 (.N 3585 12 (.N 3583 53 (.N 3582 12 (.L 3581 4) .E) (.L 3584 12)) (.N 3588 2 (.N 3587 2 (.L 3586 2) .E) (.L 3589 2))) (.N 3595 2 (.N 3593 2 (.N 3592 2 (.L 3591 2) .E) (.L 3594 2)) (.N 3598 2 (.N 3597 2 (.L 3596 2) .E) (.L 3599 2)))) (.N 3610 1 (.N 3605 1 (.N 3603 2 (.N 3602 2 (.L 3601 2) .E) (.L 3604 2)) (.N 3608 1 (.N 3607 1 (.L 3606 1) .E) (.L 3609 1))) (.N 3692 2 (.N 3684 2 (.N 3680 1 (.L 3611 1) .E) (.L 3688 1)) (.N 3704 1 (.N 3700 2 (.L 3696 1) .E) (.L 3708 2))))) (.N 3857 1 (.N 3817 1 (.N 3732 2 (.N 3724 2 (.N 3720 1 (.L 3716 2) .E) (.L 3728 1)) (.N 3809 1 (.N 3740 1 (.L 3736 1) .E) (.L 3813 2))) (.N 3837 2 (.N 3829 2 (.N 3825 1 (.L 3821 2) .E) (.L 3833 1)) (.N 3849 1 (.N 3845 2 (.L 3841 1) .E) (.L 3853 2)))) (.N 4328 11 (.N 4323 11 (.N 3869 1 (.N 3865 1 (.L 3861 2) .E) (.L 4322 2)) (.N 4326 41 (.N 4325 45 (.L 4324 5) .E) (.L 4327 5))) (.N 4333 49 (.N 4331 46 (.N 4330 7 (.L 4329 9) .E) (.L 4332 39)) (.N 4336 9 (.N 4335 16 (.L 4334 3) .E) (.L 4337 14)))))) (.N 5109 6 (.N 4358 17 (.N 4348 18 (.N 4343 10 (.N 4341 10 (.N 4340 24 (.L 4339 9) .E) (.L 4342 15)) (.N 4346 42 (.N 4345 20 (.L 4344 13) .E) (.L 4347 47))) (.N 4353 4 (.N 4351 26 (.N 4350 45 (.L 4349 33) .E) (.L 4352 33)) (.N 4356 31 (.N 4355 19 (.L 4354 43) .E) (.L 4357 17)))) (.N 5099 9 (.N 4363 15 (.N 4361 7 (.N 4360 46 (.L 4359 12) .E) (.L 4362 34)) (.N 5097 6 (.N 5096 5 (.L 4364 15) .E) (.L 5098 39))) (.N 5104 31 (.N 5102 11 (.N 5101 8 (.L 5100 41) .E) (.L 5103 33)) (.N 5107 13 (.N 5106 15 (.L 5105 10) .E) (.L 5108 3))))) (.N 5129 4 (.N 5119 20 (.N 5114 24 (.N 5112 43 (.N 5111 14 (.L 5110 28) .E) (.L 5113 12)) (.N 5117 44 (.N 5116 15 (.L 5115 46) .E) (.L 5118 13))) (.N 5124 45 (.N 5122 18 (.N 5121 11 (.L 5120 18) .E) (.L 5123 6)) (.N 5127 19 (.N 5126 14 (.L 5125 9) .E) (.L 5128 43)))) (.N 5139 44 (.N 5134 46 (.N 5132 17 (.N 5131 17 (.L 5130 48) .E) (.L 5133 17)) (.N 5137 15 (.N 5136 51 (.L 5135 7) .E) (.L 5138 7))) (.N 5144 8 (.N 5142 30 (.N 5141 8 (.L 5140 5) .E) (.L 5143 8)) (.N 5147 47 (.N 5146 13 (.L 5145 25) .E) (.L 5148 11))))))) (.N 6652 31 (.N 5881 32 (.N 5354 2 (.N 5159 55 (.N 5154 10 (.N 5152 21 (.N 5151 52 (.L 5150 52) .E) (.L 5153 45)) (.N 5157 4 (.N 5156 14 (.L 5155 6) .E) (.L 5158 50))) (.N 5256 1 (.N 5240 1 (.N 5232 1 (.L 5225 19) .E) (.L 5248 1)) (.N 5280 1 (.N 5272 1 (.L 5264 1) .E) (.L 5288 2)))) (.N 5871 30 (.N 5393 1 (.N 5377 1 (.N 5369 1 (.L 5361 1) .E) (.L 5385 1)) (.N 5417 2 (.N 5409 1 (.L 5401 1) .E) (.L 5870 10))) (.N 5876 8 (.N 5874 17 (.N 5873 45 (.L 5872 22) .E) (.L 5875 15)) (.N 5879 22 (.N 5878 12 (.L 5877 50) .E) (.L 5880 20))))) (.N 5901 1 (.N 5891 2 (.N 5886 24 (.N 5884 45 (.N 5883 7 (.L 5882 10) .E) (.L 5885 14)) (.N 5889 2 (.N 5888 14 (.L 5887 48) .E) (.L 5890 2))) (.N 5896 2 (.N 5894 2 (.N 5893 2 (.L 5892 2) .E) (.L 5895 2)) (.N 5899 1 (.N 5898 2 (.L 5897 2) .E) (.L 5900 1)))) (.N 5911 1 (.N 5906 1 (.N 5904 1 (.N 5903 1 (.L 5902 1) .E) (.L 5905 1)) (.N 5909 1 (.N 5908 1 (.L 5907 1) .E) (.L 5910 1))) (.N 6647 9 (.N 6645 11 (.N 6644 5 (.L 5912 1) .E) (.L 6646 39)) (.N 6650 18 (.N 6649 13 (.L 6648 24) .E) (.L 6651 33)))))) (.N 6692 8 (.N 6672 11 (.N 6662 21 (.N 6657 52 (.N 6655 13 (.N 6654 15 (.L 6653 46) .E) (.L 6656 13)) (.N 6660 43 (.N 6659 14 (.L 6658 28) .E) (.L 6661 9))) (.N 6667 20 (.N 6665 20 (.N 6664 34 (.L 6663 46) .E) (.L 6666 49)) (.N 6670 10 (.N 6669 23 (.L 6668 18) .E) (.L 6671 6)))) (.N 6682 41 (.N 6677 11 (.N 6675 19 (.N 6674 14 (.L 6673 21) .E) (.L 6676 43)) (.N 6680 53 (.N 6679 17 (.L 6678 48) .E) (.L 6681 41))) (.N 6687 44 (.N 6685 15 (.N 6684 51 (.L 6683 7) .E) (.L 6686 6)) (.N 6690 30 (.N 6689 25 (.L 6688 61) .E) (.L 6691 8))))) (.N 6792 1 (.N 6702 5 (.N 6697 52 (.N 6695 47 (.N 6694 5 (.L 6693 15) .E) (.L 6696 7)) (.N 6700 21 (.N 6699 52 (.L 6698 35) .E) (.L 6701 7))) (.N 6707 55 (.N 6705 33 (.N 6704 50 (.L 6703 6) .E) (.L 6706 50)) (.N 6784 1 (.N 6780 1 (.L 6776 1) .E) (.L 6788 1)))) (.N 6832 1 (.N 6812 1 (.N 6804 2 (.N 6800 1 (.L 6796 1) .E) (.L 6808 1)) (.N 6824 1 (.N 6820 1 (.L 6816 1) .E) (.L 6828 1))) (.N 6917 1 (.N 6909 1 (.N 6905 1 (.L 6836 3) .E) (.L 6913 1)) (.N 6925 1 (.L 6921 1) (.L 6929 1))))))))

private def s128Tree_p3 : RankBst :=
  (.N 8972 16 (.N 8223 38 (.N 7449 6 (.N 7429 30 (.N 7419 11 (.N 6953 1 (.N 6945 1 (.N 6941 1 (.L 6937 1) .E) (.L 6949 1)) (.N 6965 3 (.N 6961 1 (.L 6957 1) .E) (.L 7418 39))) (.N 7424 18 (.N 7422 24 (.N 7421 28 (.L 7420 15) .E) (.L 7423 13)) (.N 7427 46 (.N 7426 48 (.L 7425 14) .E) (.L 7428 7)))) (.N 7439 20 (.N 7434 24 (.N 7432 10 (.N 7431 52 (.L 7430 13) .E) (.L 7433 50)) (.N 7437 10 (.N 7436 6 (.L 7435 9) .E) (.L 7438 34))) (.N 7444 5 (.N 7442 7 (.N 7441 20 (.L 7440 5) .E) (.L 7443 23)) (.N 7447 21 (.N 7446 11 (.L 7445 16) .E) (.L 7448 5))))) (.N 8203 3 (.N 7459 15 (.N 7454 4 (.N 7452 4 (.N 7451 11 (.L 7450 19) .E) (.L 7453 53)) (.N 7457 46 (.N 7456 4 (.L 7455 41) .E) (.L 7458 4))) (.N 8197 3 (.N 8195 4 (.N 8193 1 (.L 7460 4) .E) (.L 8196 5)) (.N 8200 2 (.N 8199 4 (.L 8198 1) .E) (.L 8201 5)))) (.N 8213 8 (.N 8208 7 (.N 8206 4 (.N 8205 40 (.L 8204 6) .E) (.L 8207 38)) (.N 8211 10 (.N 8210 5 (.L 8209 2) .E) (.L 8212 39))) (.N 8218 1 (.N 8216 6 (.N 8215 37 (.L 8214 3) .E) (.L 8217 6)) (.N 8221 9 (.N 8220 9 (.L 8219 40) .E) (.L 8222 4)))))) (.N 8329 3 (.N 8244 11 (.N 8233 39 (.N 8228 41 (.N 8226 2 (.N 8225 7 (.L 8224 7) .E) (.L 8227 36)) (.N 8231 10 (.N 8230 5 (.L 8229 2) .E) (.L 8232 5))) (.N 8239 37 (.N 8237 32 (.N 8236 8 (.L 8235 8) .E) (.L 8238 3)) (.N 8242 6 (.N 8241 6 (.L 8240 42) .E) (.L 8243 30)))) (.N 8254 38 (.N 8249 9 (.N 8247 23 (.N 8246 40 (.L 8245 35) .E) (.L 8248 1)) (.N 8252 33 (.N 8251 9 (.L 8250 4) .E) (.L 8253 14))) (.N 8324 5 (.N 8322 6 (.N 8321 14 (.L 8255 14) .E) (.L 8323 5)) (.N 8327 3 (.N 8326 4 (.L 8325 4) .E) (.L 8328 3))))) (.N 8457 3 (.N 8339 1 (.N 8334 2 (.N 8332 2 (.N 8331 2 (.L 8330 2) .E) (.L 8333 2)) (.N 8337 1 (.N 8336 1 (.L 8335 1) .E) (.L 8338 1))) (.N 8452 1 (.N 8450 1 (.N 8341 1 (.L 8340 1) .E) (.L 8451 2)) (.N 8455 2 (.N 8454 1 (.L 8453 3) .E) (.L 8456 1)))) (.N 8467 1 (.N 8462 1 (.N 8460 1 (.N 8459 2 (.L 8458 1) .E) (.L 8461 2)) (.N 8465 1 (.N 8464 1 (.L 8463 2) .E) (.L 8466 1))) (.N 8967 35 (.N 8470 1 (.N 8469 1 (.L 8468 1) .E) (.L 8966 8)) (.N 8970 41 (.N 8969 45 (.L 8968 44) .E) (.L 8971 13))))))) (.N 9741 6 (.N 9102 1 (.N 8992 52 (.N 8982 19 (.N 8977 13 (.N 8975 46 (.N 8974 7 (.L 8973 50) .E) (.L 8976 10)) (.N 8980 28 (.N 8979 6 (.L 8978 47) .E) (.L 8981 11))) (.N 8987 20 (.N 8985 27 (.N 8984 41 (.L 8983 9) .E) (.L 8986 15)) (.N 8990 42 (.N 8989 7 (.L 8988 49) .E) (.L 8991 23)))) (.N 9002 1 (.N 8997 1 (.N 8995 1 (.N 8994 1 (.L 8993 16) .E) (.L 8996 1)) (.N 9000 1 (.N 8999 1 (.L 8998 1) .E) (.L 9001 1))) (.N 9007 1 (.N 9005 1 (.N 9004 1 (.L 9003 1) .E) (.L 9006 1)) (.N 9098 1 (.N 9096 1 (.L 9008 1) .E) (.L 9100 1))))) (.N 9229 1 (.N 9122 1 (.N 9112 1 (.N 9108 1 (.N 9106 1 (.L 9104 1) .E) (.L 9110 1)) (.N 9118 1 (.N 9116 1 (.L 9114 1) .E) (.L 9120 1))) (.N 9132 1 (.N 9128 1 (.N 9126 1 (.L 9124 1) .E) (.L 9130 1)) (.N 9225 1 (.N 9136 1 (.L 9134 1) .E) (.L 9227 1)))) (.N 9249 1 (.N 9239 1 (.N 9235 1 (.N 9233 1 (.L 9231 1) .E) (.L 9237 1)) (.N 9245 1 (.N 9243 1 (.L 9241 1) .E) (.L 9247 1))) (.N 9259 1 (.N 9255 1 (.N 9253 1 (.L 9251 1) .E) (.L 9257 1)) (.N 9265 1 (.N 9263 1 (.L 9261 1) .E) (.L 9740 8)))))) (.N 9781 15 (.N 9761 44 (.N 9751 13 (.N 9746 6 (.N 9744 17 (.N 9743 9 (.L 9742 44) .E) (.L 9745 8)) (.N 9749 10 (.N 9748 48 (.L 9747 4) .E) (.L 9750 10))) (.N 9756 19 (.N 9754 9 (.N 9753 16 (.L 9752 47) .E) (.L 9755 4)) (.N 9759 10 (.N 9758 22 (.L 9757 19) .E) (.L 9760 32)))) (.N 9771 38 (.N 9766 16 (.N 9764 54 (.N 9763 3 (.L 9762 13) .E) (.L 9765 47)) (.N 9769 6 (.N 9768 57 (.L 9767 16) .E) (.L 9770 33))) (.N 9776 36 (.N 9774 13 (.N 9773 14 (.L 9772 9) .E) (.L 9775 7)) (.N 9779 10 (.N 9778 10 (.L 9777 17) .E) (.L 9780 10))))) (.N 9801 1 (.N 9791 11 (.N 9786 13 (.N 9784 25 (.N 9783 20 (.L 9782 56) .E) (.L 9785 49)) (.N 9789 22 (.N 9788 18 (.L 9787 37) .E) (.L 9790 13))) (.N 9796 21 (.N 9794 6 (.N 9793 6 (.L 9792 23) .E) (.L 9795 40)) (.N 9799 1 (.N 9798 1 (.L 9797 1) .E) (.L 9800 1)))) (.N 9900 2 (.N 9880 1 (.N 9872 1 (.N 9803 1 (.L 9802 1) .E) (.L 9876 5)) (.N 9892 2 (.N 9888 1 (.L 9884 3) .E) (.L 9896 1))) (.N 9920 1 (.N 9912 1 (.N 9908 2 (.L 9904 1) .E) (.L 9916 2)) (.N 9932 1 (.N 9928 1 (.L 9924 2) .E) (.L 10001 1))))))))

private def s128Tree_p4 : RankBst :=
  (.N 11348 9 (.N 10775 1 (.N 10539 3 (.N 10519 49 (.N 10045 2 (.N 10025 1 (.N 10017 1 (.N 10013 3 (.L 10009 1) .E) (.L 10021 2)) (.N 10037 2 (.N 10033 1 (.L 10029 2) .E) (.L 10041 1))) (.N 10514 32 (.N 10057 1 (.N 10053 2 (.L 10049 1) .E) (.L 10061 1)) (.N 10517 6 (.N 10516 44 (.L 10515 16) .E) (.L 10518 22)))) (.N 10529 11 (.N 10524 39 (.N 10522 31 (.N 10521 9 (.L 10520 52) .E) (.L 10523 22)) (.N 10527 11 (.N 10526 23 (.L 10525 13) .E) (.L 10528 28))) (.N 10534 51 (.N 10532 7 (.N 10531 16 (.L 10530 6) .E) (.L 10533 46)) (.N 10537 54 (.N 10536 49 (.L 10535 7) .E) (.L 10538 5))))) (.N 10648 1 (.N 10549 3 (.N 10544 3 (.N 10542 3 (.N 10541 3 (.L 10540 3) .E) (.L 10543 3)) (.N 10547 3 (.N 10546 3 (.L 10545 3) .E) (.L 10548 3))) (.N 10554 2 (.N 10552 2 (.N 10551 3 (.L 10550 3) .E) (.L 10553 2)) (.N 10644 1 (.N 10556 2 (.L 10555 2) .E) (.L 10646 1)))) (.N 10668 1 (.N 10658 3 (.N 10654 1 (.N 10652 1 (.L 10650 2) .E) (.L 10656 1)) (.N 10664 1 (.N 10662 1 (.L 10660 1) .E) (.L 10666 2))) (.N 10678 1 (.N 10674 3 (.N 10672 1 (.L 10670 1) .E) (.L 10676 1)) (.N 10684 1 (.N 10682 2 (.L 10680 1) .E) (.L 10773 1)))))) (.N 11308 5 (.N 11288 3 (.N 10795 2 (.N 10785 1 (.N 10781 1 (.N 10779 2 (.L 10777 1) .E) (.L 10783 1)) (.N 10791 1 (.N 10789 1 (.L 10787 3) .E) (.L 10793 1))) (.N 10805 1 (.N 10801 1 (.N 10799 1 (.L 10797 1) .E) (.L 10803 3)) (.N 10811 2 (.N 10809 1 (.L 10807 1) .E) (.L 10813 1)))) (.N 11298 44 (.N 11293 32 (.N 11291 9 (.N 11290 8 (.L 11289 40) .E) (.L 11292 2)) (.N 11296 12 (.N 11295 14 (.L 11294 35) .E) (.L 11297 29))) (.N 11303 21 (.N 11301 16 (.N 11300 11 (.L 11299 13) .E) (.L 11302 45)) (.N 11306 41 (.N 11305 19 (.L 11304 4) .E) (.L 11307 10))))) (.N 11328 34 (.N 11318 50 (.N 11313 47 (.N 11311 18 (.N 11310 13 (.L 11309 44) .E) (.L 11312 25)) (.N 11316 45 (.N 11315 16 (.L 11314 16) .E) (.L 11317 6))) (.N 11323 7 (.N 11321 14 (.N 11320 43 (.L 11319 9) .E) (.L 11322 7)) (.N 11326 46 (.N 11325 22 (.L 11324 41) .E) (.L 11327 7)))) (.N 11338 47 (.N 11333 49 (.N 11331 20 (.N 11330 10 (.L 11329 51) .E) (.L 11332 5)) (.N 11336 18 (.N 11335 54 (.L 11334 13) .E) (.L 11337 7))) (.N 11343 13 (.N 11341 52 (.N 11340 11 (.L 11339 11) .E) (.L 11342 6)) (.N 11346 28 (.N 11345 21 (.L 11344 16) .E) (.L 11347 6))))))) (.N 12222 1 (.N 12080 3 (.N 11601 1 (.N 11464 2 (.N 11424 1 (.N 11351 19 (.N 11350 11 (.L 11349 9) .E) (.L 11417 1)) (.N 11448 2 (.N 11440 1 (.L 11432 2) .E) (.L 11456 1))) (.N 11561 2 (.N 11546 1 (.N 11480 2 (.L 11472 1) .E) (.L 11553 1)) (.N 11585 1 (.N 11577 2 (.L 11569 1) .E) (.L 11593 2)))) (.N 12070 29 (.N 12065 16 (.N 12063 23 (.N 12062 37 (.L 11609 2) .E) (.L 12064 27)) (.N 12068 11 (.N 12067 13 (.L 12066 12) .E) (.L 12069 33))) (.N 12075 3 (.N 12073 49 (.N 12072 10 (.L 12071 46) .E) (.L 12074 3)) (.N 12078 3 (.N 12077 3 (.L 12076 3) .E) (.L 12079 3))))) (.N 12100 1 (.N 12090 1 (.N 12085 2 (.N 12083 2 (.N 12082 2 (.L 12081 2) .E) (.L 12084 2)) (.N 12088 2 (.N 12087 2 (.L 12086 2) .E) (.L 12089 2))) (.N 12095 1 (.N 12093 1 (.N 12092 1 (.L 12091 1) .E) (.L 12094 1)) (.N 12098 1 (.N 12097 1 (.L 12096 1) .E) (.L 12099 1)))) (.N 12202 1 (.N 12192 1 (.N 12103 1 (.N 12102 1 (.L 12101 1) .E) (.L 12104 1)) (.N 12198 1 (.N 12196 1 (.L 12194 1) .E) (.L 12200 1))) (.N 12212 1 (.N 12208 1 (.N 12206 1 (.L 12204 1) .E) (.L 12210 1)) (.N 12218 1 (.N 12216 1 (.L 12214 1) .E) (.L 12220 1)))))) (.N 12849 35 (.N 12349 1 (.N 12329 1 (.N 12232 1 (.N 12228 1 (.N 12226 1 (.L 12224 1) .E) (.L 12230 1)) (.N 12325 1 (.N 12323 1 (.L 12321 1) .E) (.L 12327 1))) (.N 12339 1 (.N 12335 1 (.N 12333 1 (.L 12331 1) .E) (.L 12337 1)) (.N 12345 1 (.N 12343 1 (.L 12341 1) .E) (.L 12347 1)))) (.N 12839 14 (.N 12359 1 (.N 12355 1 (.N 12353 1 (.L 12351 1) .E) (.L 12357 1)) (.N 12837 16 (.N 12836 42 (.L 12361 1) .E) (.L 12838 44))) (.N 12844 12 (.N 12842 52 (.N 12841 49 (.L 12840 46) .E) (.L 12843 31)) (.N 12847 10 (.N 12846 56 (.L 12845 11) .E) (.L 12848 47))))) (.N 12869 5 (.N 12859 54 (.N 12854 58 (.N 12852 24 (.N 12851 21 (.L 12850 26) .E) (.L 12853 6)) (.N 12857 20 (.N 12856 15 (.L 12855 22) .E) (.L 12858 7))) (.N 12864 45 (.N 12862 16 (.N 12861 5 (.L 12860 15) .E) (.L 12863 16)) (.N 12867 6 (.N 12866 8 (.L 12865 5) .E) (.L 12868 19)))) (.N 12879 4 (.N 12874 6 (.N 12872 17 (.N 12871 4 (.L 12870 21) .E) (.L 12873 4)) (.N 12877 4 (.N 12876 51 (.L 12875 4) .E) (.L 12878 56))) (.N 12884 13 (.N 12882 5 (.N 12881 4 (.L 12880 5) .E) (.L 12883 4)) (.N 12886 42 (.L 12885 4) (.L 12887 3))))))))

private def s128Tree_p5 : RankBst :=
  (.N 14415 55 (.N 13646 7 (.N 13145 1 (.N 13000 1 (.N 12898 3 (.N 12893 3 (.N 12891 3 (.N 12890 3 (.L 12889 3) .E) (.L 12892 3)) (.N 12896 3 (.N 12895 3 (.L 12894 3) .E) (.L 12897 3))) (.N 12980 2 (.N 12972 1 (.N 12968 1 (.L 12899 3) .E) (.L 12976 1)) (.N 12992 1 (.N 12988 1 (.L 12984 1) .E) (.L 12996 3)))) (.N 13105 1 (.N 13020 1 (.N 13012 2 (.N 13008 1 (.L 13004 1) .E) (.L 13016 1)) (.N 13097 1 (.N 13028 3 (.L 13024 1) .E) (.L 13101 1))) (.N 13125 3 (.N 13117 1 (.N 13113 1 (.L 13109 2) .E) (.L 13121 1)) (.N 13137 1 (.N 13133 1 (.L 13129 1) .E) (.L 13141 2))))) (.N 13626 4 (.N 13616 6 (.N 13611 1 (.N 13157 3 (.N 13153 1 (.L 13149 1) .E) (.L 13610 6)) (.N 13614 10 (.N 13613 4 (.L 13612 8) .E) (.L 13615 3))) (.N 13621 3 (.N 13619 5 (.N 13618 12 (.L 13617 4) .E) (.L 13620 44)) (.N 13624 9 (.N 13623 40 (.L 13622 11) .E) (.L 13625 38)))) (.N 13636 6 (.N 13631 8 (.N 13629 10 (.N 13628 17 (.L 13627 2) .E) (.L 13630 15)) (.N 13634 25 (.N 13633 37 (.L 13632 8) .E) (.L 13635 6))) (.N 13641 38 (.N 13639 9 (.N 13638 45 (.L 13637 40) .E) (.L 13640 4)) (.N 13644 48 (.N 13643 7 (.L 13642 19) .E) (.L 13645 36)))))) (.N 13893 1 (.N 13766 1 (.N 13746 3 (.N 13651 39 (.N 13649 10 (.N 13648 10 (.L 13647 2) .E) (.L 13650 15)) (.N 13742 5 (.N 13740 6 (.L 13652 10) .E) (.L 13744 4))) (.N 13756 1 (.N 13752 2 (.N 13750 2 (.L 13748 2) .E) (.L 13754 1)) (.N 13762 1 (.N 13760 1 (.L 13758 1) .E) (.L 13764 1)))) (.N 13873 2 (.N 13776 1 (.N 13772 1 (.N 13770 1 (.L 13768 1) .E) (.L 13774 1)) (.N 13869 2 (.N 13780 1 (.L 13778 1) .E) (.L 13871 3))) (.N 13883 1 (.N 13879 2 (.N 13877 2 (.L 13875 3) .E) (.L 13881 2)) (.N 13889 1 (.N 13887 1 (.L 13885 1) .E) (.L 13891 1))))) (.N 14395 20 (.N 14385 9 (.N 13903 1 (.N 13899 1 (.N 13897 1 (.L 13895 1) .E) (.L 13901 1)) (.N 13909 1 (.N 13907 1 (.L 13905 1) .E) (.L 14384 6))) (.N 14390 6 (.N 14388 10 (.N 14387 33 (.L 14386 8) .E) (.L 14389 13)) (.N 14393 46 (.N 14392 12 (.L 14391 14) .E) (.L 14394 44)))) (.N 14405 44 (.N 14400 4 (.N 14398 9 (.N 14397 6 (.L 14396 11) .E) (.L 14399 19)) (.N 14403 7 (.N 14402 17 (.L 14401 17) .E) (.L 14404 15))) (.N 14410 6 (.N 14408 25 (.N 14407 8 (.L 14406 8) .E) (.L 14409 47)) (.N 14413 6 (.N 14412 45 (.L 14411 52) .E) (.L 14414 4))))))) (.N 15193 1 (.N 14643 1 (.N 14435 23 (.N 14425 12 (.N 14420 7 (.N 14418 48 (.N 14417 48 (.L 14416 19) .E) (.L 14419 53)) (.N 14423 7 (.N 14422 10 (.L 14421 17) .E) (.L 14424 15))) (.N 14430 13 (.N 14428 5 (.N 14427 9 (.L 14426 10) .E) (.L 14429 8)) (.N 14433 42 (.N 14432 18 (.L 14431 18) .E) (.L 14434 47)))) (.N 14445 50 (.N 14440 8 (.N 14438 16 (.N 14437 16 (.L 14436 8) .E) (.L 14439 6)) (.N 14443 13 (.N 14442 9 (.L 14441 21) .E) (.L 14444 9))) (.N 14528 1 (.N 14513 19 (.N 14447 19 (.L 14446 4) .E) (.L 14514 1)) (.N 14576 2 (.N 14560 1 (.L 14544 2) .E) (.L 14642 3))))) (.N 15173 55 (.N 15163 32 (.N 15158 30 (.N 14689 1 (.N 14673 2 (.L 14657 1) .E) (.L 14705 2)) (.N 15161 50 (.N 15160 15 (.L 15159 45) .E) (.L 15162 22))) (.N 15168 6 (.N 15166 48 (.N 15165 14 (.L 15164 7) .E) (.L 15167 29)) (.N 15171 52 (.N 15170 5 (.L 15169 17) .E) (.L 15172 5)))) (.N 15183 3 (.N 15178 4 (.N 15176 4 (.N 15175 4 (.L 15174 5) .E) (.L 15177 4)) (.N 15181 4 (.N 15180 4 (.L 15179 4) .E) (.L 15182 4))) (.N 15188 1 (.N 15186 1 (.N 15185 3 (.L 15184 3) .E) (.L 15187 1)) (.N 15191 1 (.N 15190 1 (.L 15189 1) .E) (.L 15192 1)))))) (.N 15439 2 (.N 15312 1 (.N 15292 1 (.N 15198 1 (.N 15196 1 (.N 15195 1 (.L 15194 1) .E) (.L 15197 1)) (.N 15288 1 (.N 15200 1 (.L 15199 1) .E) (.L 15290 2))) (.N 15302 3 (.N 15298 2 (.N 15296 1 (.L 15294 2) .E) (.L 15300 1)) (.N 15308 1 (.N 15306 2 (.L 15304 1) .E) (.L 15310 2)))) (.N 15419 2 (.N 15322 1 (.N 15318 1 (.N 15316 1 (.L 15314 2) .E) (.L 15320 1)) (.N 15328 1 (.N 15326 1 (.L 15324 1) .E) (.L 15417 1))) (.N 15429 1 (.N 15425 1 (.N 15423 2 (.L 15421 1) .E) (.L 15427 2)) (.N 15435 2 (.N 15433 1 (.L 15431 3) .E) (.L 15437 1))))) (.N 15942 20 (.N 15932 11 (.N 15449 1 (.N 15445 1 (.N 15443 2 (.L 15441 1) .E) (.L 15447 1)) (.N 15455 1 (.N 15453 1 (.L 15451 1) .E) (.L 15457 1))) (.N 15937 30 (.N 15935 14 (.N 15934 13 (.L 15933 28) .E) (.L 15936 46)) (.N 15940 9 (.N 15939 50 (.L 15938 52) .E) (.L 15941 10)))) (.N 15952 15 (.N 15947 6 (.N 15945 16 (.N 15944 23 (.L 15943 20) .E) (.L 15946 21)) (.N 15950 41 (.N 15949 53 (.L 15948 11) .E) (.L 15951 46))) (.N 15957 3 (.N 15955 5 (.N 15954 25 (.L 15953 37) .E) (.L 15956 15)) (.N 15960 3 (.N 15959 3 (.L 15958 3) .E) (.L 15961 3))))))))

private def s128Tree_p6 : RankBst :=
  (.N 17489 10 (.N 16720 21 (.N 16088 1 (.N 15982 2 (.N 15972 2 (.N 15967 3 (.N 15965 3 (.N 15964 3 (.L 15963 3) .E) (.L 15966 3)) (.N 15970 2 (.N 15969 3 (.L 15968 3) .E) (.L 15971 2))) (.N 15977 2 (.N 15975 2 (.N 15974 2 (.L 15973 2) .E) (.L 15976 2)) (.N 15980 2 (.N 15979 2 (.L 15978 2) .E) (.L 15981 2)))) (.N 15992 1 (.N 15987 2 (.N 15985 2 (.N 15984 2 (.L 15983 2) .E) (.L 15986 2)) (.N 15990 1 (.N 15989 1 (.L 15988 2) .E) (.L 15991 1))) (.N 16068 2 (.N 15995 1 (.N 15994 1 (.L 15993 1) .E) (.L 16064 1)) (.N 16080 1 (.N 16076 3 (.L 16072 1) .E) (.L 16084 2))))) (.N 16233 1 (.N 16193 1 (.N 16108 2 (.N 16100 2 (.N 16096 1 (.L 16092 3) .E) (.L 16104 1)) (.N 16120 1 (.N 16116 2 (.L 16112 1) .E) (.L 16124 1))) (.N 16213 2 (.N 16205 3 (.N 16201 1 (.L 16197 2) .E) (.L 16209 1)) (.N 16225 1 (.N 16221 3 (.L 16217 1) .E) (.L 16229 2)))) (.N 16710 46 (.N 16253 1 (.N 16245 2 (.N 16241 1 (.L 16237 2) .E) (.L 16249 1)) (.N 16708 13 (.N 16707 45 (.L 16706 35) .E) (.L 16709 50))) (.N 16715 27 (.N 16713 11 (.N 16712 6 (.L 16711 13) .E) (.L 16714 9)) (.N 16718 23 (.N 16717 7 (.L 16716 20) .E) (.L 16719 16)))))) (.N 16858 2 (.N 16740 12 (.N 16730 25 (.N 16725 6 (.N 16723 17 (.N 16722 8 (.L 16721 55) .E) (.L 16724 58)) (.N 16728 49 (.N 16727 20 (.L 16726 12) .E) (.L 16729 5))) (.N 16735 6 (.N 16733 5 (.N 16732 8 (.L 16731 7) .E) (.L 16734 21)) (.N 16738 6 (.N 16737 5 (.L 16736 15) .E) (.L 16739 43)))) (.N 16838 1 (.N 16745 4 (.N 16743 4 (.N 16742 34 (.L 16741 4) .E) (.L 16744 22)) (.N 16748 39 (.N 16747 4 (.L 16746 15) .E) (.L 16836 1))) (.N 16848 1 (.N 16844 1 (.N 16842 2 (.L 16840 1) .E) (.L 16846 1)) (.N 16854 1 (.N 16852 1 (.L 16850 2) .E) (.L 16856 1))))) (.N 16985 1 (.N 16965 1 (.N 16868 1 (.N 16864 1 (.N 16862 1 (.L 16860 1) .E) (.L 16866 3)) (.N 16874 2 (.N 16872 1 (.L 16870 1) .E) (.L 16876 1))) (.N 16975 1 (.N 16971 2 (.N 16969 1 (.L 16967 1) .E) (.L 16973 1)) (.N 16981 1 (.N 16979 2 (.L 16977 1) .E) (.L 16983 1)))) (.N 17005 1 (.N 16995 3 (.N 16991 1 (.N 16989 1 (.L 16987 2) .E) (.L 16993 1)) (.N 17001 1 (.N 16999 1 (.L 16997 1) .E) (.L 17003 2))) (.N 17484 29 (.N 17482 32 (.N 17481 9 (.L 17480 40) .E) (.L 17483 14)) (.N 17487 21 (.N 17486 16 (.L 17485 13) .E) (.L 17488 19))))))) (.N 18261 18 (.N 17529 23 (.N 17509 6 (.N 17499 7 (.N 17494 6 (.N 17492 47 (.N 17491 18 (.L 17490 44) .E) (.L 17493 16)) (.N 17497 7 (.N 17496 14 (.L 17495 9) .E) (.L 17498 22))) (.N 17504 7 (.N 17502 49 (.N 17501 20 (.L 17500 51) .E) (.L 17503 54)) (.N 17507 13 (.N 17506 52 (.L 17505 11) .E) (.L 17508 21)))) (.N 17519 14 (.N 17514 31 (.N 17512 8 (.N 17511 19 (.L 17510 9) .E) (.L 17513 48)) (.N 17517 9 (.N 17516 17 (.L 17515 17) .E) (.L 17518 22))) (.N 17524 12 (.N 17522 39 (.N 17521 5 (.L 17520 6) .E) (.L 17523 44)) (.N 17527 18 (.N 17526 13 (.L 17525 49) .E) (.L 17528 5))))) (.N 17648 1 (.N 17539 10 (.N 17534 11 (.N 17532 47 (.N 17531 11 (.L 17530 23) .E) (.L 17533 16)) (.N 17537 45 (.N 17536 5 (.L 17535 13) .E) (.L 17538 28))) (.N 17609 6 (.N 17542 11 (.N 17541 50 (.L 17540 26) .E) (.L 17543 8)) (.N 17632 1 (.N 17624 1 (.L 17616 1) .E) (.L 17640 2)))) (.N 17785 1 (.N 17745 1 (.N 17672 3 (.N 17664 1 (.L 17656 1) .E) (.L 17738 3)) (.N 17769 2 (.N 17761 1 (.L 17753 1) .E) (.L 17777 1))) (.N 18256 13 (.N 18254 23 (.N 17801 3 (.L 17793 1) .E) (.L 18255 16)) (.N 18259 49 (.N 18258 46 (.L 18257 33) .E) (.L 18260 52)))))) (.N 18392 1 (.N 18281 2 (.N 18271 4 (.N 18266 47 (.N 18264 39 (.N 18263 6 (.L 18262 19) .E) (.L 18265 5)) (.N 18269 5 (.N 18268 45 (.L 18267 5) .E) (.L 18270 6))) (.N 18276 2 (.N 18274 2 (.N 18273 2 (.L 18272 4) .E) (.L 18275 2)) (.N 18279 2 (.N 18278 2 (.L 18277 2) .E) (.L 18280 2)))) (.N 18291 1 (.N 18286 1 (.N 18284 1 (.N 18283 1 (.L 18282 1) .E) (.L 18285 1)) (.N 18289 1 (.N 18288 1 (.L 18287 1) .E) (.L 18290 1))) (.N 18296 1 (.N 18294 1 (.N 18293 1 (.L 18292 1) .E) (.L 18295 1)) (.N 18388 1 (.N 18386 2 (.L 18384 1) .E) (.L 18390 3))))) (.N 18519 3 (.N 18412 1 (.N 18402 2 (.N 18398 3 (.N 18396 1 (.L 18394 2) .E) (.L 18400 1)) (.N 18408 1 (.N 18406 2 (.L 18404 1) .E) (.L 18410 2))) (.N 18422 1 (.N 18418 1 (.N 18416 1 (.L 18414 1) .E) (.L 18420 1)) (.N 18515 2 (.N 18513 1 (.L 18424 1) .E) (.L 18517 1)))) (.N 18539 2 (.N 18529 1 (.N 18525 1 (.N 18523 2 (.L 18521 1) .E) (.L 18527 3)) (.N 18535 2 (.N 18533 1 (.L 18531 2) .E) (.L 18537 1))) (.N 18549 1 (.N 18545 1 (.N 18543 1 (.L 18541 1) .E) (.L 18547 1)) (.N 18553 1 (.L 18551 1) (.L 19028 1))))))))

private def s128Tree_p7 : RankBst :=
  (.N 20063 1 (.N 19293 1 (.N 19069 22 (.N 19049 8 (.N 19039 37 (.N 19034 40 (.N 19032 5 (.N 19031 4 (.L 19030 3) .E) (.L 19033 3)) (.N 19037 10 (.N 19036 2 (.L 19035 38) .E) (.L 19038 8))) (.N 19044 7 (.N 19042 9 (.N 19041 40 (.L 19040 6) .E) (.L 19043 38)) (.N 19047 10 (.N 19046 2 (.L 19045 36) .E) (.L 19048 39)))) (.N 19059 14 (.N 19054 35 (.N 19052 6 (.N 19051 37 (.L 19050 32) .E) (.L 19053 30)) (.N 19057 9 (.N 19056 9 (.L 19055 23) .E) (.L 19058 14))) (.N 19064 41 (.N 19062 12 (.N 19061 12 (.L 19060 7) .E) (.L 19063 36)) (.N 19067 17 (.N 19066 29 (.L 19065 2) .E) (.L 19068 5))))) (.N 19089 14 (.N 19079 30 (.N 19074 13 (.N 19072 8 (.N 19071 27 (.L 19070 44) .E) (.L 19073 32)) (.N 19077 42 (.N 19076 42 (.L 19075 13) .E) (.L 19078 11))) (.N 19084 1 (.N 19082 16 (.N 19081 35 (.L 19080 11) .E) (.L 19083 23)) (.N 19087 16 (.N 19086 45 (.L 19085 45) .E) (.L 19088 33)))) (.N 19188 1 (.N 19168 1 (.N 19160 3 (.N 19091 14 (.L 19090 21) .E) (.L 19164 1)) (.N 19180 1 (.N 19176 1 (.L 19172 1) .E) (.L 19184 1))) (.N 19208 1 (.N 19200 1 (.N 19196 1 (.L 19192 1) .E) (.L 19204 1)) (.N 19220 1 (.N 19216 1 (.L 19212 1) .E) (.L 19289 3)))))) (.N 19827 23 (.N 19807 20 (.N 19333 1 (.N 19313 1 (.N 19305 1 (.N 19301 1 (.L 19297 1) .E) (.L 19309 1)) (.N 19325 1 (.N 19321 1 (.L 19317 1) .E) (.L 19329 1))) (.N 19802 9 (.N 19345 1 (.N 19341 1 (.L 19337 1) .E) (.L 19349 1)) (.N 19805 14 (.N 19804 13 (.L 19803 33) .E) (.L 19806 46)))) (.N 19817 55 (.N 19812 44 (.N 19810 17 (.N 19809 19 (.L 19808 6) .E) (.L 19811 7)) (.N 19815 52 (.N 19814 47 (.L 19813 8) .E) (.L 19816 6))) (.N 19822 12 (.N 19820 17 (.N 19819 53 (.L 19818 48) .E) (.L 19821 7)) (.N 19825 18 (.N 19824 8 (.L 19823 9) .E) (.L 19826 42))))) (.N 19936 1 (.N 19837 17 (.N 19832 50 (.N 19830 21 (.N 19829 6 (.L 19828 16) .E) (.L 19831 13)) (.N 19835 24 (.N 19834 43 (.L 19833 19) .E) (.L 19836 48))) (.N 19842 27 (.N 19840 10 (.N 19839 6 (.L 19838 17) .E) (.L 19841 11)) (.N 19932 1 (.N 19844 10 (.L 19843 12) .E) (.L 19934 1)))) (.N 19956 1 (.N 19946 2 (.N 19942 1 (.N 19940 1 (.L 19938 1) .E) (.L 19944 1)) (.N 19952 1 (.N 19950 1 (.L 19948 1) .E) (.L 19954 1))) (.N 19966 1 (.N 19962 2 (.N 19960 1 (.L 19958 1) .E) (.L 19964 1)) (.N 19972 1 (.N 19970 1 (.L 19968 1) .E) (.L 20061 1))))))) (.N 20636 50 (.N 20596 22 (.N 20576 4 (.N 20083 1 (.N 20073 1 (.N 20069 1 (.N 20067 1 (.L 20065 1) .E) (.L 20071 1)) (.N 20079 1 (.N 20077 1 (.L 20075 2) .E) (.L 20081 1))) (.N 20093 1 (.N 20089 1 (.N 20087 1 (.L 20085 1) .E) (.L 20091 2)) (.N 20099 1 (.N 20097 1 (.L 20095 1) .E) (.L 20101 1)))) (.N 20586 8 (.N 20581 37 (.N 20579 38 (.N 20578 3 (.L 20577 4) .E) (.L 20580 10)) (.N 20584 36 (.N 20583 38 (.L 20582 40) .E) (.L 20585 10))) (.N 20591 14 (.N 20589 23 (.N 20588 30 (.L 20587 37) .E) (.L 20590 9)) (.N 20594 2 (.N 20593 36 (.L 20592 12) .E) (.L 20595 17))))) (.N 20616 51 (.N 20606 14 (.N 20601 30 (.N 20599 13 (.N 20598 32 (.L 20597 27) .E) (.L 20600 42)) (.N 20604 45 (.N 20603 23 (.L 20602 35) .E) (.L 20605 16))) (.N 20611 12 (.N 20609 12 (.N 20608 26 (.L 20607 14) .E) (.L 20610 12)) (.N 20614 29 (.N 20613 12 (.L 20612 17) .E) (.L 20615 17)))) (.N 20626 11 (.N 20621 13 (.N 20619 27 (.N 20618 44 (.L 20617 22) .E) (.L 20620 15)) (.N 20624 42 (.N 20623 13 (.L 20622 13) .E) (.L 20625 42))) (.N 20631 20 (.N 20629 11 (.N 20628 8 (.L 20627 47) .E) (.L 20630 16)) (.N 20634 45 (.N 20633 45 (.L 20632 11) .E) (.L 20635 16)))))) (.N 21372 49 (.N 21352 13 (.N 20768 2 (.N 20706 3 (.N 20639 6 (.N 20638 21 (.L 20637 33) .E) (.L 20705 5)) (.N 20709 1 (.N 20708 1 (.L 20707 2) .E) (.L 20736 1))) (.N 20838 1 (.N 20836 2 (.N 20835 3 (.L 20834 3) .E) (.L 20837 1)) (.N 21350 9 (.N 20897 2 (.L 20865 1) .E) (.L 21351 14)))) (.N 21362 11 (.N 21357 9 (.N 21355 18 (.N 21354 10 (.L 21353 21) .E) (.L 21356 16)) (.N 21360 20 (.N 21359 7 (.L 21358 7) .E) (.L 21361 54))) (.N 21367 17 (.N 21365 19 (.N 21364 6 (.L 21363 13) .E) (.L 21366 48)) (.N 21370 5 (.N 21369 14 (.L 21368 9) .E) (.L 21371 44))))) (.N 21392 1 (.N 21382 1 (.N 21377 13 (.N 21375 11 (.N 21374 23 (.L 21373 18) .E) (.L 21376 16)) (.N 21380 1 (.N 21379 1 (.L 21378 1) .E) (.L 21381 1))) (.N 21387 1 (.N 21385 1 (.N 21384 1 (.L 21383 1) .E) (.L 21386 1)) (.N 21390 1 (.N 21389 1 (.L 21388 1) .E) (.L 21391 1)))) (.N 21498 2 (.N 21488 1 (.N 21484 1 (.N 21482 2 (.L 21480 1) .E) (.L 21486 2)) (.N 21494 2 (.N 21492 1 (.L 21490 2) .E) (.L 21496 1))) (.N 21508 1 (.N 21504 1 (.N 21502 2 (.L 21500 1) .E) (.L 21506 2)) (.N 21514 1 (.N 21512 1 (.L 21510 1) .E) (.L 21516 1))))))))

private def s128Tree_p8 : RankBst :=
  (.N 22939 2 (.N 22181 1 (.N 22141 17 (.N 21645 1 (.N 21625 1 (.N 21615 2 (.N 21611 2 (.N 21609 1 (.L 21520 1) .E) (.L 21613 1)) (.N 21621 1 (.N 21619 2 (.L 21617 1) .E) (.L 21623 2))) (.N 21635 2 (.N 21631 2 (.N 21629 1 (.L 21627 2) .E) (.L 21633 1)) (.N 21641 1 (.N 21639 1 (.L 21637 1) .E) (.L 21643 1)))) (.N 22131 55 (.N 22126 20 (.N 22124 33 (.N 21649 1 (.L 21647 1) .E) (.L 22125 14)) (.N 22129 8 (.N 22128 7 (.L 22127 19) .E) (.L 22130 52))) (.N 22136 23 (.N 22134 9 (.N 22133 7 (.L 22132 53) .E) (.L 22135 18)) (.N 22139 19 (.N 22138 13 (.L 22137 6) .E) (.L 22140 24))))) (.N 22161 58 (.N 22151 23 (.N 22146 5 (.N 22144 12 (.N 22143 11 (.L 22142 6) .E) (.L 22145 56)) (.N 22149 12 (.N 22148 8 (.L 22147 7) .E) (.L 22150 5))) (.N 22156 6 (.N 22154 5 (.N 22153 16 (.L 22152 8) .E) (.L 22155 19)) (.N 22159 17 (.N 22158 4 (.L 22157 14) .E) (.L 22160 4)))) (.N 22171 5 (.N 22166 4 (.N 22164 4 (.N 22163 6 (.L 22162 4) .E) (.L 22165 22)) (.N 22169 13 (.N 22168 4 (.L 22167 56) .E) (.L 22170 4))) (.N 22176 3 (.N 22174 4 (.N 22173 59 (.L 22172 4) .E) (.L 22175 3)) (.N 22179 3 (.N 22178 3 (.L 22177 3) .E) (.L 22180 3)))))) (.N 22899 21 (.N 22308 2 (.N 22268 2 (.N 22186 1 (.N 22184 1 (.N 22183 1 (.L 22182 1) .E) (.L 22185 1)) (.N 22260 2 (.N 22256 1 (.L 22187 1) .E) (.L 22264 1))) (.N 22288 1 (.N 22280 1 (.N 22276 2 (.L 22272 1) .E) (.L 22284 3)) (.N 22300 2 (.N 22296 1 (.L 22292 2) .E) (.L 22304 1)))) (.N 22413 3 (.N 22393 1 (.N 22385 1 (.N 22316 1 (.L 22312 1) .E) (.L 22389 2)) (.N 22405 2 (.N 22401 1 (.L 22397 2) .E) (.L 22409 1))) (.N 22433 1 (.N 22425 1 (.N 22421 2 (.L 22417 1) .E) (.L 22429 2)) (.N 22445 1 (.N 22441 1 (.L 22437 2) .E) (.L 22898 14))))) (.N 22919 7 (.N 22909 18 (.N 22904 13 (.N 22902 7 (.N 22901 9 (.L 22900 18) .E) (.L 22903 54)) (.N 22907 14 (.N 22906 17 (.L 22905 19) .E) (.L 22908 44))) (.N 22914 14 (.N 22912 10 (.N 22911 13 (.L 22910 11) .E) (.L 22913 8)) (.N 22917 17 (.N 22916 41 (.L 22915 6) .E) (.L 22918 22)))) (.N 22929 6 (.N 22924 16 (.N 22922 23 (.N 22921 18 (.L 22920 9) .E) (.L 22923 5)) (.N 22927 5 (.N 22926 45 (.L 22925 23) .E) (.L 22928 14))) (.N 22934 17 (.N 22932 48 (.N 22931 5 (.L 22930 55) .E) (.L 22933 4)) (.N 22937 2 (.N 22936 2 (.L 22935 4) .E) (.L 22938 2))))))) (.N 23708 6 (.N 23191 1 (.N 23064 1 (.N 23044 1 (.N 23034 2 (.N 23030 1 (.N 23028 1 (.L 22940 2) .E) (.L 23032 1)) (.N 23040 1 (.N 23038 1 (.L 23036 1) .E) (.L 23042 3))) (.N 23054 1 (.N 23050 2 (.N 23048 1 (.L 23046 1) .E) (.L 23052 1)) (.N 23060 1 (.N 23058 3 (.L 23056 1) .E) (.L 23062 1)))) (.N 23171 3 (.N 23161 1 (.N 23157 1 (.N 23068 1 (.L 23066 2) .E) (.L 23159 1)) (.N 23167 1 (.N 23165 1 (.L 23163 2) .E) (.L 23169 1))) (.N 23181 1 (.N 23177 1 (.N 23175 1 (.L 23173 1) .E) (.L 23179 2)) (.N 23187 3 (.N 23185 1 (.L 23183 1) .E) (.L 23189 1))))) (.N 23688 48 (.N 23678 23 (.N 23673 38 (.N 23197 1 (.N 23195 2 (.L 23193 1) .E) (.L 23672 38)) (.N 23676 17 (.N 23675 14 (.L 23674 37) .E) (.L 23677 13))) (.N 23683 13 (.N 23681 17 (.N 23680 12 (.L 23679 14) .E) (.L 23682 27)) (.N 23686 16 (.N 23685 20 (.L 23684 47) .E) (.L 23687 6)))) (.N 23698 11 (.N 23693 9 (.N 23691 9 (.N 23690 12 (.L 23689 12) .E) (.L 23692 19)) (.N 23696 23 (.N 23695 5 (.L 23694 13) .E) (.L 23697 47))) (.N 23703 5 (.N 23701 8 (.N 23700 40 (.L 23699 5) .E) (.L 23702 33)) (.N 23706 29 (.N 23705 4 (.L 23704 8) .E) (.L 23707 4)))))) (.N 23953 1 (.N 23728 3 (.N 23718 49 (.N 23713 4 (.N 23711 4 (.N 23710 46 (.L 23709 4) .E) (.L 23712 34)) (.N 23716 7 (.N 23715 4 (.L 23714 10) .E) (.L 23717 4))) (.N 23723 3 (.N 23721 4 (.N 23720 18 (.L 23719 4) .E) (.L 23722 3)) (.N 23726 3 (.N 23725 3 (.L 23724 3) .E) (.L 23727 3)))) (.N 23816 2 (.N 23733 3 (.N 23731 3 (.N 23730 3 (.L 23729 3) .E) (.L 23732 3)) (.N 23801 1 (.N 23735 3 (.L 23734 3) .E) (.L 23808 1))) (.N 23856 1 (.N 23840 1 (.N 23832 3 (.L 23824 1) .E) (.L 23848 2)) (.N 23937 1 (.N 23930 1 (.L 23864 3) .E) (.L 23945 2))))) (.N 24460 3 (.N 24450 9 (.N 23993 3 (.N 23977 2 (.N 23969 1 (.L 23961 3) .E) (.L 23985 1)) (.N 24448 13 (.N 24447 14 (.L 24446 14) .E) (.L 24449 6))) (.N 24455 4 (.N 24453 5 (.N 24452 5 (.L 24451 5) .E) (.L 24454 4)) (.N 24458 3 (.N 24457 4 (.L 24456 4) .E) (.L 24459 3)))) (.N 24470 2 (.N 24465 2 (.N 24463 3 (.N 24462 3 (.L 24461 3) .E) (.L 24464 3)) (.N 24468 2 (.N 24467 2 (.L 24466 2) .E) (.L 24469 2))) (.N 24475 1 (.N 24473 2 (.N 24472 2 (.L 24471 2) .E) (.L 24474 1)) (.N 24477 1 (.L 24476 1) (.L 24478 1))))))))

private def s128Tree_p9 : RankBst :=
  (.N 26006 6 (.N 25248 21 (.N 24723 2 (.N 24596 1 (.N 24576 1 (.N 24484 1 (.N 24482 1 (.N 24481 1 (.L 24480 1) .E) (.L 24483 1)) (.N 24487 1 (.N 24486 1 (.L 24485 1) .E) (.L 24488 1))) (.N 24586 2 (.N 24582 3 (.N 24580 1 (.L 24578 2) .E) (.L 24584 1)) (.N 24592 1 (.N 24590 3 (.L 24588 1) .E) (.L 24594 2)))) (.N 24616 1 (.N 24606 1 (.N 24602 2 (.N 24600 1 (.L 24598 2) .E) (.L 24604 1)) (.N 24612 1 (.N 24610 1 (.L 24608 1) .E) (.L 24614 1))) (.N 24713 1 (.N 24709 1 (.N 24707 2 (.L 24705 1) .E) (.L 24711 3)) (.N 24719 3 (.N 24717 1 (.L 24715 2) .E) (.L 24721 1))))) (.N 25228 53 (.N 24743 1 (.N 24733 1 (.N 24729 1 (.N 24727 2 (.L 24725 1) .E) (.L 24731 2)) (.N 24739 1 (.N 24737 1 (.L 24735 1) .E) (.L 24741 1))) (.N 25223 9 (.N 25221 43 (.N 25220 43 (.L 24745 1) .E) (.L 25222 8)) (.N 25226 21 (.N 25225 8 (.L 25224 15) .E) (.L 25227 9)))) (.N 25238 12 (.N 25233 40 (.N 25231 54 (.N 25230 27 (.L 25229 15) .E) (.L 25232 12)) (.N 25236 48 (.N 25235 55 (.L 25234 50) .E) (.L 25237 36))) (.N 25243 37 (.N 25241 27 (.N 25240 22 (.L 25239 51) .E) (.L 25242 25)) (.N 25246 11 (.N 25245 30 (.L 25244 59) .E) (.L 25247 23)))))) (.N 25368 1 (.N 25268 18 (.N 25258 58 (.N 25253 48 (.N 25251 38 (.N 25250 50 (.L 25249 9) .E) (.L 25252 16)) (.N 25256 17 (.N 25255 12 (.L 25254 12) .E) (.L 25257 12))) (.N 25263 17 (.N 25261 22 (.N 25260 9 (.L 25259 10) .E) (.L 25262 11)) (.N 25266 9 (.N 25265 32 (.L 25264 6) .E) (.L 25267 13)))) (.N 25278 45 (.N 25273 11 (.N 25271 59 (.N 25270 59 (.L 25269 42) .E) (.L 25272 5)) (.N 25276 57 (.N 25275 23 (.L 25274 7) .E) (.L 25277 45))) (.N 25283 14 (.N 25281 14 (.N 25280 5 (.L 25279 7) .E) (.L 25282 21)) (.N 25360 1 (.N 25356 1 (.L 25352 1) .E) (.L 25364 2))))) (.N 25513 1 (.N 25408 1 (.N 25388 1 (.N 25380 2 (.N 25376 1 (.L 25372 1) .E) (.L 25384 1)) (.N 25400 1 (.N 25396 2 (.L 25392 1) .E) (.L 25404 1))) (.N 25493 2 (.N 25485 1 (.N 25481 1 (.L 25412 3) .E) (.L 25489 1)) (.N 25505 1 (.N 25501 1 (.L 25497 1) .E) (.L 25509 2)))) (.N 25996 42 (.N 25533 1 (.N 25525 2 (.N 25521 1 (.L 25517 1) .E) (.L 25529 1)) (.N 25994 7 (.N 25541 3 (.L 25537 1) .E) (.L 25995 43))) (.N 26001 9 (.N 25999 8 (.N 25998 5 (.L 25997 43) .E) (.L 26000 40)) (.N 26004 8 (.N 26003 15 (.L 26002 7) .E) (.L 26005 8))))))) (.N 26776 7 (.N 26144 1 (.N 26026 26 (.N 26016 32 (.N 26011 53 (.N 26009 9 (.N 26008 14 (.L 26007 21) .E) (.L 26010 12)) (.N 26014 39 (.N 26013 15 (.L 26012 46) .E) (.L 26015 27))) (.N 26021 40 (.N 26019 12 (.N 26018 18 (.L 26017 54) .E) (.L 26020 35)) (.N 26024 14 (.N 26023 50 (.L 26022 9) .E) (.L 26025 55)))) (.N 26124 1 (.N 26031 12 (.N 26029 36 (.N 26028 12 (.L 26027 48) .E) (.L 26030 41)) (.N 26034 5 (.N 26033 51 (.L 26032 29) .E) (.L 26035 22))) (.N 26134 1 (.N 26130 1 (.N 26128 1 (.L 26126 1) .E) (.L 26132 1)) (.N 26140 1 (.N 26138 1 (.L 26136 1) .E) (.L 26142 1))))) (.N 26271 1 (.N 26164 1 (.N 26154 2 (.N 26150 1 (.N 26148 1 (.L 26146 1) .E) (.L 26152 1)) (.N 26160 1 (.N 26158 1 (.L 26156 1) .E) (.L 26162 1))) (.N 26261 1 (.N 26257 1 (.N 26255 1 (.L 26253 1) .E) (.L 26259 1)) (.N 26267 1 (.N 26265 1 (.L 26263 1) .E) (.L 26269 1)))) (.N 26291 1 (.N 26281 1 (.N 26277 1 (.N 26275 1 (.L 26273 1) .E) (.L 26279 1)) (.N 26287 1 (.N 26285 1 (.L 26283 2) .E) (.L 26289 1))) (.N 26771 43 (.N 26769 7 (.N 26768 7 (.L 26293 1) .E) (.L 26770 42)) (.N 26774 16 (.N 26773 42 (.L 26772 34) .E) (.L 26775 43)))))) (.N 26816 8 (.N 26796 45 (.N 26786 46 (.N 26781 40 (.N 26779 8 (.N 26778 44 (.L 26777 5) .E) (.L 26780 47)) (.N 26784 12 (.N 26783 9 (.L 26782 14) .E) (.L 26785 7))) (.N 26791 8 (.N 26789 8 (.N 26788 20 (.L 26787 15) .E) (.L 26790 49)) (.N 26794 52 (.N 26793 6 (.L 26792 18) .E) (.L 26795 21)))) (.N 26806 11 (.N 26801 12 (.N 26799 9 (.N 26798 31 (.L 26797 14) .E) (.L 26800 26)) (.N 26804 53 (.N 26803 53 (.L 26802 12) .E) (.L 26805 46))) (.N 26811 27 (.N 26809 39 (.N 26808 5 (.L 26807 15) .E) (.L 26810 56)) (.N 26814 10 (.N 26813 32 (.L 26812 49) .E) (.L 26815 54))))) (.N 26944 1 (.N 26826 26 (.N 26821 35 (.N 26819 12 (.N 26818 47 (.L 26817 18) .E) (.L 26820 8)) (.N 26824 11 (.N 26823 40 (.L 26822 35) .E) (.L 26825 9))) (.N 26831 55 (.N 26829 14 (.N 26828 9 (.L 26827 50) .E) (.L 26830 21)) (.N 26912 1 (.N 26898 14 (.L 26897 38) .E) (.L 26928 1)))) (.N 27544 42 (.N 27057 1 (.N 27027 3 (.N 27026 2 (.L 26960 2) .E) (.L 27041 1)) (.N 27542 12 (.N 27089 2 (.L 27073 1) .E) (.L 27543 26))) (.N 27549 9 (.N 27547 54 (.N 27546 10 (.L 27545 19) .E) (.L 27548 40)) (.N 27552 8 (.N 27551 51 (.L 27550 17) .E) (.L 27553 37))))))))

private def s128Tree_p10 : RankBst :=
  (.N 28609 1 (.N 28324 8 (.N 27692 1 (.N 27574 1 (.N 27564 32 (.N 27559 53 (.N 27557 9 (.N 27556 14 (.L 27555 21) .E) (.L 27558 48)) (.N 27562 5 (.N 27561 51 (.L 27560 46) .E) (.L 27563 17))) (.N 27569 10 (.N 27567 7 (.N 27566 13 (.L 27565 54) .E) (.L 27568 35)) (.N 27572 1 (.N 27571 1 (.L 27570 1) .E) (.L 27573 1)))) (.N 27672 1 (.N 27579 1 (.N 27577 1 (.N 27576 1 (.L 27575 1) .E) (.L 27578 1)) (.N 27582 1 (.N 27581 1 (.L 27580 1) .E) (.L 27583 1))) (.N 27682 2 (.N 27678 2 (.N 27676 1 (.L 27674 2) .E) (.L 27680 1)) (.N 27688 1 (.N 27686 3 (.L 27684 1) .E) (.L 27690 2))))) (.N 27819 2 (.N 27712 1 (.N 27702 1 (.N 27698 2 (.N 27696 1 (.L 27694 2) .E) (.L 27700 1)) (.N 27708 1 (.N 27706 1 (.L 27704 1) .E) (.L 27710 1))) (.N 27809 1 (.N 27805 1 (.N 27803 2 (.L 27801 1) .E) (.L 27807 2)) (.N 27815 3 (.N 27813 1 (.L 27811 2) .E) (.L 27817 1)))) (.N 27839 1 (.N 27829 1 (.N 27825 1 (.N 27823 2 (.L 27821 1) .E) (.L 27827 2)) (.N 27835 1 (.N 27833 1 (.L 27831 1) .E) (.L 27837 1))) (.N 28319 43 (.N 28317 43 (.N 28316 31 (.L 27841 1) .E) (.L 28318 18)) (.N 28322 21 (.N 28321 8 (.L 28320 51) .E) (.L 28323 55)))))) (.N 28364 2 (.N 28344 5 (.N 28334 22 (.N 28329 57 (.N 28327 18 (.N 28326 25 (.L 28325 51) .E) (.L 28328 30)) (.N 28332 6 (.N 28331 38 (.L 28330 16) .E) (.L 28333 36))) (.N 28339 54 (.N 28337 27 (.N 28336 56 (.L 28335 15) .E) (.L 28338 7)) (.N 28342 52 (.N 28341 20 (.L 28340 5) .E) (.L 28343 6)))) (.N 28354 2 (.N 28349 48 (.N 28347 55 (.N 28346 50 (.L 28345 45) .E) (.L 28348 5)) (.N 28352 4 (.N 28351 36 (.L 28350 4) .E) (.L 28353 41))) (.N 28359 2 (.N 28357 2 (.N 28356 2 (.L 28355 2) .E) (.L 28358 2)) (.N 28362 2 (.N 28361 2 (.L 28360 2) .E) (.L 28363 2))))) (.N 28464 1 (.N 28374 1 (.N 28369 2 (.N 28367 2 (.N 28366 2 (.L 28365 2) .E) (.L 28368 2)) (.N 28372 2 (.N 28371 2 (.L 28370 2) .E) (.L 28373 1))) (.N 28379 1 (.N 28377 1 (.N 28376 1 (.L 28375 1) .E) (.L 28378 1)) (.N 28456 1 (.N 28452 2 (.L 28448 1) .E) (.L 28460 3)))) (.N 28504 1 (.N 28484 2 (.N 28476 3 (.N 28472 1 (.L 28468 2) .E) (.L 28480 1)) (.N 28496 1 (.N 28492 2 (.L 28488 1) .E) (.L 28500 2))) (.N 28589 3 (.N 28581 2 (.N 28577 1 (.L 28508 1) .E) (.L 28585 1)) (.N 28601 1 (.N 28597 2 (.L 28593 1) .E) (.L 28605 3))))))) (.N 29367 1 (.N 29122 16 (.N 29102 47 (.N 29092 25 (.N 28629 2 (.N 28621 2 (.N 28617 1 (.L 28613 2) .E) (.L 28625 1)) (.N 29090 12 (.N 28637 1 (.L 28633 1) .E) (.L 29091 4))) (.N 29097 43 (.N 29095 18 (.N 29094 34 (.L 29093 43) .E) (.L 29096 16)) (.N 29100 44 (.N 29099 15 (.L 29098 53) .E) (.L 29101 8)))) (.N 29112 49 (.N 29107 36 (.N 29105 9 (.N 29104 50 (.L 29103 11) .E) (.L 29106 24)) (.N 29110 20 (.N 29109 15 (.L 29108 12) .E) (.L 29111 9))) (.N 29117 21 (.N 29115 30 (.N 29114 42 (.L 29113 8) .E) (.L 29116 52)) (.N 29120 31 (.N 29119 50 (.L 29118 45) .E) (.L 29121 9))))) (.N 29240 1 (.N 29220 1 (.N 29127 41 (.N 29125 53 (.N 29124 8 (.L 29123 48) .E) (.L 29126 53)) (.N 29130 34 (.N 29129 15 (.L 29128 6) .E) (.L 29131 9))) (.N 29230 1 (.N 29226 2 (.N 29224 1 (.L 29222 1) .E) (.L 29228 1)) (.N 29236 1 (.N 29234 2 (.L 29232 1) .E) (.L 29238 1)))) (.N 29260 1 (.N 29250 2 (.N 29246 1 (.N 29244 1 (.L 29242 2) .E) (.L 29248 1)) (.N 29256 1 (.N 29254 1 (.L 29252 1) .E) (.L 29258 2))) (.N 29357 1 (.N 29353 1 (.N 29351 1 (.L 29349 1) .E) (.L 29355 2)) (.N 29363 2 (.N 29361 1 (.L 29359 1) .E) (.L 29365 1)))))) (.N 29892 9 (.N 29872 41 (.N 29387 2 (.N 29377 1 (.N 29373 1 (.N 29371 2 (.L 29369 1) .E) (.L 29375 1)) (.N 29383 1 (.N 29381 1 (.L 29379 2) .E) (.L 29385 1))) (.N 29867 7 (.N 29865 7 (.N 29864 2 (.L 29389 1) .E) (.L 29866 6)) (.N 29870 1 (.N 29869 42 (.L 29868 5) .E) (.L 29871 43)))) (.N 29882 10 (.N 29877 16 (.N 29875 42 (.N 29874 8 (.L 29873 34) .E) (.L 29876 11)) (.N 29880 7 (.N 29879 43 (.L 29878 4) .E) (.L 29881 7))) (.N 29887 8 (.N 29885 44 (.N 29884 39 (.L 29883 5) .E) (.L 29886 3)) (.N 29890 6 (.N 29889 47 (.L 29888 3) .E) (.L 29891 40))))) (.N 29912 42 (.N 29902 5 (.N 29897 12 (.N 29895 9 (.N 29894 4 (.L 29893 14) .E) (.L 29896 7)) (.N 29900 24 (.N 29899 7 (.L 29898 12) .E) (.L 29901 46))) (.N 29907 8 (.N 29905 20 (.N 29904 15 (.L 29903 15) .E) (.L 29906 44)) (.N 29910 3 (.N 29909 49 (.L 29908 13) .E) (.L 29911 8)))) (.N 29922 9 (.N 29917 52 (.N 29915 6 (.N 29914 11 (.L 29913 18) .E) (.L 29916 18)) (.N 29920 45 (.N 29919 21 (.L 29918 40) .E) (.L 29921 45))) (.N 29927 9 (.N 29925 31 (.N 29924 33 (.L 29923 14) .E) (.L 29926 38)) (.N 30000 1 (.L 29993 55) (.L 30008 1))))))))

private def s128Tree_p11 : RankBst :=
  (.N 31473 31 (.N 30901 1 (.N 30663 2 (.N 30643 42 (.N 30153 1 (.N 30056 1 (.N 30040 1 (.N 30032 1 (.L 30024 1) .E) (.L 30048 1)) (.N 30137 1 (.N 30129 1 (.L 30122 2) .E) (.L 30145 1))) (.N 30638 36 (.N 30177 1 (.N 30169 1 (.L 30161 1) .E) (.L 30185 1)) (.N 30641 26 (.N 30640 42 (.L 30639 12) .E) (.L 30642 51)))) (.N 30653 9 (.N 30648 20 (.N 30646 7 (.N 30645 19 (.L 30644 11) .E) (.L 30647 10)) (.N 30651 40 (.N 30650 28 (.L 30649 54) .E) (.L 30652 50))) (.N 30658 2 (.N 30656 2 (.N 30655 17 (.L 30654 24) .E) (.L 30657 2)) (.N 30661 2 (.N 30660 2 (.L 30659 2) .E) (.L 30662 2))))) (.N 30774 3 (.N 30673 1 (.N 30668 1 (.N 30666 1 (.N 30665 2 (.L 30664 2) .E) (.L 30667 1)) (.N 30671 1 (.N 30670 1 (.L 30669 1) .E) (.L 30672 1))) (.N 30678 1 (.N 30676 1 (.N 30675 1 (.L 30674 1) .E) (.L 30677 1)) (.N 30770 2 (.N 30768 1 (.L 30679 1) .E) (.L 30772 1)))) (.N 30794 2 (.N 30784 1 (.N 30780 1 (.N 30778 2 (.L 30776 1) .E) (.L 30782 3)) (.N 30790 2 (.N 30788 1 (.L 30786 2) .E) (.L 30792 1))) (.N 30804 1 (.N 30800 1 (.N 30798 1 (.L 30796 1) .E) (.L 30802 1)) (.N 30897 1 (.N 30808 1 (.L 30806 1) .E) (.L 30899 2)))))) (.N 31433 44 (.N 31413 7 (.N 30921 1 (.N 30911 3 (.N 30907 2 (.N 30905 1 (.L 30903 3) .E) (.L 30909 1)) (.N 30917 1 (.N 30915 2 (.L 30913 1) .E) (.L 30919 2))) (.N 30931 1 (.N 30927 1 (.N 30925 1 (.L 30923 2) .E) (.L 30929 1)) (.N 30937 1 (.N 30935 1 (.L 30933 1) .E) (.L 31412 41)))) (.N 31423 42 (.N 31418 45 (.N 31416 15 (.N 31415 7 (.L 31414 3) .E) (.L 31417 42)) (.N 31421 34 (.N 31420 17 (.L 31419 43) .E) (.L 31422 5))) (.N 31428 48 (.N 31426 14 (.N 31425 16 (.L 31424 11) .E) (.L 31427 43)) (.N 31431 5 (.N 31430 46 (.L 31429 7) .E) (.L 31432 10))))) (.N 31453 20 (.N 31443 9 (.N 31438 35 (.N 31436 23 (.N 31435 8 (.L 31434 8) .E) (.L 31437 47)) (.N 31441 14 (.N 31440 21 (.L 31439 40) .E) (.L 31442 14))) (.N 31448 14 (.N 31446 12 (.N 31445 12 (.L 31444 8) .E) (.L 31447 7)) (.N 31451 15 (.N 31450 29 (.L 31449 46) .E) (.L 31452 10)))) (.N 31463 6 (.N 31458 10 (.N 31456 49 (.N 31455 8 (.L 31454 44) .E) (.L 31457 49)) (.N 31461 18 (.N 31460 18 (.L 31459 8) .E) (.L 31462 47))) (.N 31468 40 (.N 31466 16 (.N 31465 52 (.L 31464 15) .E) (.L 31467 21)) (.N 31471 14 (.N 31470 45 (.L 31469 45) .E) (.L 31472 50))))))) (.N 32322 1 (.N 32191 18 (.N 31677 1 (.N 31572 2 (.N 31552 1 (.N 31544 1 (.N 31475 9 (.L 31474 8) .E) (.L 31548 1)) (.N 31564 1 (.N 31560 1 (.L 31556 1) .E) (.L 31568 1))) (.N 31592 1 (.N 31584 1 (.N 31580 1 (.L 31576 1) .E) (.L 31588 1)) (.N 31604 2 (.N 31600 1 (.L 31596 1) .E) (.L 31673 1)))) (.N 31717 1 (.N 31697 1 (.N 31689 1 (.N 31685 1 (.L 31681 1) .E) (.L 31693 1)) (.N 31709 1 (.N 31705 1 (.L 31701 2) .E) (.L 31713 1))) (.N 32186 41 (.N 31729 1 (.N 31725 1 (.L 31721 1) .E) (.L 31733 2)) (.N 32189 43 (.N 32188 3 (.L 32187 31) .E) (.L 32190 15))))) (.N 32211 30 (.N 32201 55 (.N 32196 5 (.N 32194 17 (.N 32193 43 (.L 32192 45) .E) (.L 32195 51)) (.N 32199 21 (.N 32198 11 (.L 32197 8) .E) (.L 32200 14))) (.N 32206 10 (.N 32204 46 (.N 32203 8 (.L 32202 48) .E) (.L 32205 51)) (.N 32209 18 (.N 32208 8 (.L 32207 25) .E) (.L 32210 23)))) (.N 32221 36 (.N 32216 14 (.N 32214 21 (.N 32213 57 (.L 32212 35) .E) (.L 32215 16)) (.N 32219 6 (.N 32218 8 (.L 32217 38) .E) (.L 32220 12))) (.N 32226 10 (.N 32224 29 (.N 32223 22 (.L 32222 14) .E) (.L 32225 15)) (.N 32318 1 (.N 32316 1 (.L 32227 56) .E) (.L 32320 1)))))) (.N 32961 2 (.N 32449 1 (.N 32342 1 (.N 32332 1 (.N 32328 1 (.N 32326 1 (.L 32324 1) .E) (.L 32330 2)) (.N 32338 1 (.N 32336 1 (.L 32334 1) .E) (.L 32340 1))) (.N 32352 1 (.N 32348 1 (.N 32346 3 (.L 32344 1) .E) (.L 32350 1)) (.N 32445 1 (.N 32356 1 (.L 32354 1) .E) (.L 32447 1)))) (.N 32469 1 (.N 32459 2 (.N 32455 1 (.N 32453 1 (.L 32451 1) .E) (.L 32457 1)) (.N 32465 1 (.N 32463 1 (.L 32461 1) .E) (.L 32467 1))) (.N 32479 1 (.N 32475 3 (.N 32473 1 (.L 32471 1) .E) (.L 32477 1)) (.N 32485 1 (.N 32483 1 (.L 32481 1) .E) (.L 32960 5))))) (.N 32981 8 (.N 32971 42 (.N 32966 9 (.N 32964 39 (.N 32963 7 (.L 32962 6) .E) (.L 32965 6)) (.N 32969 5 (.N 32968 41 (.L 32967 7) .E) (.L 32970 8))) (.N 32976 31 (.N 32974 33 (.N 32973 1 (.L 32972 11) .E) (.L 32975 43)) (.N 32979 34 (.N 32978 10 (.L 32977 41) .E) (.L 32980 15)))) (.N 32991 43 (.N 32986 6 (.N 32984 3 (.N 32983 42 (.L 32982 13) .E) (.L 32985 11)) (.N 32989 4 (.N 32988 28 (.L 32987 16) .E) (.L 32990 14))) (.N 32996 24 (.N 32994 12 (.N 32993 7 (.L 32992 43) .E) (.L 32995 7)) (.N 32999 5 (.N 32998 46 (.L 32997 10) .E) (.L 33000 15))))))))

private def s128Tree_p12 : RankBst :=
  (.N 34539 19 (.N 33769 1 (.N 33224 1 (.N 33021 4 (.N 33011 47 (.N 33006 20 (.N 33004 13 (.N 33003 44 (.L 33002 44) .E) (.L 33005 3)) (.N 33009 3 (.N 33008 18 (.L 33007 8) .E) (.L 33010 11))) (.N 33016 45 (.N 33014 6 (.N 33013 6 (.L 33012 18) .E) (.L 33015 40)) (.N 33019 14 (.N 33018 9 (.L 33017 9) .E) (.L 33020 14)))) (.N 33096 14 (.N 33091 37 (.N 33089 9 (.N 33023 9 (.L 33022 19) .E) (.L 33090 55)) (.N 33094 13 (.N 33093 10 (.L 33092 38) .E) (.L 33095 23))) (.N 33219 2 (.N 33152 1 (.N 33098 8 (.L 33097 12) .E) (.L 33218 1)) (.N 33222 1 (.N 33221 2 (.L 33220 1) .E) (.L 33223 2))))) (.N 33749 43 (.N 33739 25 (.N 33734 2 (.N 33227 2 (.N 33226 1 (.L 33225 3) .E) (.L 33281 1)) (.N 33737 4 (.N 33736 11 (.L 33735 12) .E) (.L 33738 5))) (.N 33744 5 (.N 33742 41 (.N 33741 43 (.L 33740 45) .E) (.L 33743 34)) (.N 33747 16 (.N 33746 11 (.L 33745 18) .E) (.L 33748 9)))) (.N 33759 47 (.N 33754 39 (.N 33752 46 (.N 33751 53 (.L 33750 7) .E) (.L 33753 15)) (.N 33757 8 (.N 33756 49 (.L 33755 44) .E) (.L 33758 3))) (.N 33764 1 (.N 33762 1 (.N 33761 11 (.L 33760 16) .E) (.L 33763 1)) (.N 33767 1 (.N 33766 1 (.L 33765 1) .E) (.L 33768 1)))))) (.N 34017 1 (.N 33890 2 (.N 33870 2 (.N 33774 1 (.N 33772 1 (.N 33771 1 (.L 33770 1) .E) (.L 33773 1)) (.N 33866 2 (.N 33864 1 (.L 33775 1) .E) (.L 33868 1))) (.N 33880 1 (.N 33876 1 (.N 33874 2 (.L 33872 1) .E) (.L 33878 2)) (.N 33886 2 (.N 33884 1 (.L 33882 2) .E) (.L 33888 1)))) (.N 33997 1 (.N 33900 1 (.N 33896 1 (.N 33894 1 (.L 33892 1) .E) (.L 33898 1)) (.N 33993 1 (.N 33904 1 (.L 33902 1) .E) (.L 33995 2))) (.N 34007 2 (.N 34003 2 (.N 34001 1 (.L 33999 2) .E) (.L 34005 1)) (.N 34013 1 (.N 34011 2 (.L 34009 1) .E) (.L 34015 2))))) (.N 34519 18 (.N 34509 12 (.N 34027 1 (.N 34023 1 (.N 34021 1 (.L 34019 2) .E) (.L 34025 1)) (.N 34033 1 (.N 34031 1 (.L 34029 1) .E) (.L 34508 10))) (.N 34514 45 (.N 34512 15 (.N 34511 4 (.L 34510 11) .E) (.L 34513 25)) (.N 34517 15 (.N 34516 7 (.L 34515 19) .E) (.L 34518 5)))) (.N 34529 25 (.N 34524 48 (.N 34522 9 (.N 34521 8 (.L 34520 8) .E) (.L 34523 9)) (.N 34527 15 (.N 34526 46 (.L 34525 53) .E) (.L 34528 56))) (.N 34534 16 (.N 34532 18 (.N 34531 9 (.L 34530 49) .E) (.L 34533 11)) (.N 34537 6 (.N 34536 10 (.L 34535 11) .E) (.L 34538 14))))))) (.N 35297 5 (.N 34668 2 (.N 34559 30 (.N 34549 7 (.N 34544 7 (.N 34542 9 (.N 34541 24 (.L 34540 43) .E) (.L 34543 36)) (.N 34547 17 (.N 34546 10 (.L 34545 12) .E) (.L 34548 51))) (.N 34554 20 (.N 34552 25 (.N 34551 9 (.L 34550 10) .E) (.L 34553 5)) (.N 34557 42 (.N 34556 18 (.L 34555 37) .E) (.L 34558 47)))) (.N 34569 1 (.N 34564 11 (.N 34562 33 (.N 34561 5 (.L 34560 12) .E) (.L 34563 57)) (.N 34567 1 (.N 34566 1 (.L 34565 1) .E) (.L 34568 1))) (.N 34648 1 (.N 34640 1 (.N 34571 1 (.L 34570 1) .E) (.L 34644 2)) (.N 34660 2 (.N 34656 1 (.L 34652 2) .E) (.L 34664 1))))) (.N 34813 2 (.N 34773 2 (.N 34688 1 (.N 34680 1 (.N 34676 2 (.L 34672 1) .E) (.L 34684 2)) (.N 34700 1 (.N 34696 1 (.L 34692 2) .E) (.L 34769 1))) (.N 34793 1 (.N 34785 1 (.N 34781 2 (.L 34777 1) .E) (.L 34789 2)) (.N 34805 2 (.N 34801 1 (.L 34797 2) .E) (.L 34809 1)))) (.N 35287 7 (.N 35282 29 (.N 34825 1 (.N 34821 2 (.L 34817 1) .E) (.L 34829 1)) (.N 35285 14 (.N 35284 47 (.L 35283 19) .E) (.L 35286 51))) (.N 35292 12 (.N 35290 17 (.N 35289 8 (.L 35288 21) .E) (.L 35291 6)) (.N 35295 5 (.N 35294 47 (.L 35293 5) .E) (.L 35296 26)))))) (.N 35438 1 (.N 35317 3 (.N 35307 3 (.N 35302 4 (.N 35300 4 (.N 35299 4 (.L 35298 4) .E) (.L 35301 4)) (.N 35305 4 (.N 35304 4 (.L 35303 4) .E) (.L 35306 4))) (.N 35312 3 (.N 35310 3 (.N 35309 3 (.L 35308 3) .E) (.L 35311 3)) (.N 35315 3 (.N 35314 3 (.L 35313 3) .E) (.L 35316 3)))) (.N 35418 2 (.N 35322 2 (.N 35320 2 (.N 35319 3 (.L 35318 3) .E) (.L 35321 2)) (.N 35414 1 (.N 35412 1 (.L 35323 2) .E) (.L 35416 1))) (.N 35428 1 (.N 35424 1 (.N 35422 1 (.L 35420 1) .E) (.L 35426 3)) (.N 35434 2 (.N 35432 1 (.L 35430 1) .E) (.L 35436 1))))) (.N 35565 1 (.N 35545 1 (.N 35448 1 (.N 35444 1 (.N 35442 3 (.L 35440 1) .E) (.L 35446 1)) (.N 35541 1 (.N 35452 1 (.L 35450 2) .E) (.L 35543 1))) (.N 35555 3 (.N 35551 1 (.N 35549 1 (.L 35547 2) .E) (.L 35553 1)) (.N 35561 1 (.N 35559 1 (.L 35557 1) .E) (.L 35563 2)))) (.N 36057 36 (.N 35575 1 (.N 35571 3 (.N 35569 1 (.L 35567 1) .E) (.L 35573 1)) (.N 35581 1 (.N 35579 2 (.L 35577 1) .E) (.L 36056 10))) (.N 36062 45 (.N 36060 22 (.N 36059 12 (.L 36058 30) .E) (.L 36061 42)) (.N 36064 17 (.L 36063 26) (.L 36065 51))))))))

private def s128Tree_p13 : RankBst :=
  (.N 37608 20 (.N 36838 6 (.N 36106 5 (.N 36086 14 (.N 36076 20 (.N 36071 19 (.N 36069 11 (.N 36068 8 (.L 36067 42) .E) (.L 36070 50)) (.N 36074 22 (.N 36073 7 (.L 36072 12) .E) (.L 36075 10))) (.N 36081 28 (.N 36079 54 (.N 36078 32 (.L 36077 20) .E) (.L 36080 10)) (.N 36084 45 (.N 36083 40 (.L 36082 7) .E) (.L 36085 50)))) (.N 36096 51 (.N 36091 17 (.N 36089 24 (.N 36088 24 (.L 36087 9) .E) (.L 36090 48)) (.N 36094 29 (.N 36093 46 (.L 36092 14) .E) (.L 36095 51))) (.N 36101 32 (.N 36099 8 (.N 36098 6 (.L 36097 56) .E) (.L 36100 15)) (.N 36104 18 (.N 36103 37 (.L 36102 17) .E) (.L 36105 59))))) (.N 36232 2 (.N 36116 10 (.N 36111 21 (.N 36109 35 (.N 36108 18 (.L 36107 11) .E) (.L 36110 52)) (.N 36114 5 (.N 36113 21 (.L 36112 21) .E) (.L 36115 14))) (.N 36192 1 (.N 36119 9 (.N 36118 55 (.L 36117 14) .E) (.L 36185 1)) (.N 36216 2 (.N 36208 1 (.L 36200 2) .E) (.L 36224 1)))) (.N 36369 1 (.N 36329 2 (.N 36314 1 (.N 36248 3 (.L 36240 1) .E) (.L 36321 1)) (.N 36353 1 (.N 36345 2 (.L 36337 1) .E) (.L 36361 2))) (.N 36833 48 (.N 36831 12 (.N 36830 17 (.L 36377 3) .E) (.L 36832 47)) (.N 36836 40 (.N 36835 23 (.L 36834 19) .E) (.L 36837 8)))))) (.N 36972 1 (.N 36858 1 (.N 36848 2 (.N 36843 3 (.N 36841 18 (.N 36840 7 (.L 36839 34) .E) (.L 36842 3)) (.N 36846 3 (.N 36845 3 (.L 36844 3) .E) (.L 36847 3))) (.N 36853 2 (.N 36851 2 (.N 36850 2 (.L 36849 2) .E) (.L 36852 2)) (.N 36856 2 (.N 36855 2 (.L 36854 2) .E) (.L 36857 2)))) (.N 36868 1 (.N 36863 1 (.N 36861 1 (.N 36860 1 (.L 36859 1) .E) (.L 36862 1)) (.N 36866 1 (.N 36865 1 (.L 36864 1) .E) (.L 36867 1))) (.N 36962 1 (.N 36871 1 (.N 36870 1 (.L 36869 1) .E) (.L 36960 1)) (.N 36968 1 (.N 36966 1 (.L 36964 1) .E) (.L 36970 1))))) (.N 37099 1 (.N 36992 1 (.N 36982 1 (.N 36978 1 (.N 36976 1 (.L 36974 1) .E) (.L 36980 1)) (.N 36988 1 (.N 36986 1 (.L 36984 1) .E) (.L 36990 1))) (.N 37089 1 (.N 36998 1 (.N 36996 1 (.L 36994 1) .E) (.L 37000 1)) (.N 37095 1 (.N 37093 1 (.L 37091 1) .E) (.L 37097 1)))) (.N 37119 1 (.N 37109 1 (.N 37105 1 (.N 37103 1 (.L 37101 1) .E) (.L 37107 1)) (.N 37115 1 (.N 37113 1 (.L 37111 1) .E) (.L 37117 1))) (.N 37129 1 (.N 37125 1 (.N 37123 1 (.L 37121 1) .E) (.L 37127 1)) (.N 37606 47 (.N 37605 7 (.L 37604 34) .E) (.L 37607 12))))))) (.N 37881 1 (.N 37648 15 (.N 37628 7 (.N 37618 9 (.N 37613 5 (.N 37611 26 (.N 37610 45 (.L 37609 18) .E) (.L 37612 53)) (.N 37616 8 (.N 37615 8 (.L 37614 49) .E) (.L 37617 11))) (.N 37623 10 (.N 37621 17 (.N 37620 24 (.L 37619 19) .E) (.L 37622 22)) (.N 37626 49 (.N 37625 20 (.L 37624 20) .E) (.L 37627 54)))) (.N 37638 8 (.N 37633 14 (.N 37631 57 (.N 37630 28 (.L 37629 11) .E) (.L 37632 57)) (.N 37636 9 (.N 37635 10 (.L 37634 11) .E) (.L 37637 48))) (.N 37643 7 (.N 37641 58 (.N 37640 24 (.L 37639 17) .E) (.L 37642 11)) (.N 37646 20 (.N 37645 39 (.L 37644 6) .E) (.L 37647 44))))) (.N 37736 1 (.N 37658 33 (.N 37653 18 (.N 37651 37 (.N 37650 20 (.L 37649 14) .E) (.L 37652 5)) (.N 37656 7 (.N 37655 11 (.L 37654 23) .E) (.L 37657 11))) (.N 37663 26 (.N 37661 21 (.N 37660 5 (.L 37659 8) .E) (.L 37662 45)) (.N 37666 19 (.N 37665 14 (.L 37664 14) .E) (.L 37667 38)))) (.N 37776 1 (.N 37756 1 (.N 37748 2 (.N 37744 1 (.L 37740 1) .E) (.L 37752 1)) (.N 37768 1 (.N 37764 3 (.L 37760 1) .E) (.L 37772 1))) (.N 37796 3 (.N 37788 1 (.N 37784 1 (.L 37780 2) .E) (.L 37792 1)) (.N 37873 1 (.N 37869 1 (.L 37865 1) .E) (.L 37877 2)))))) (.N 38406 28 (.N 38386 24 (.N 37921 1 (.N 37901 1 (.N 37893 3 (.N 37889 1 (.L 37885 1) .E) (.L 37897 1)) (.N 37913 1 (.N 37909 2 (.L 37905 1) .E) (.L 37917 1))) (.N 38381 7 (.N 38379 41 (.N 38378 5 (.L 37925 3) .E) (.L 38380 11)) (.N 38384 9 (.N 38383 3 (.L 38382 39) .E) (.L 38385 7)))) (.N 38396 46 (.N 38391 45 (.N 38389 42 (.N 38388 13 (.L 38387 15) .E) (.L 38390 18)) (.N 38394 31 (.N 38393 43 (.L 38392 33) .E) (.L 38395 17))) (.N 38401 42 (.N 38399 5 (.N 38398 15 (.L 38397 34) .E) (.L 38400 13)) (.N 38404 52 (.N 38403 11 (.L 38402 13) .E) (.L 38405 16))))) (.N 38520 1 (.N 38416 46 (.N 38411 48 (.N 38409 43 (.N 38408 14 (.L 38407 14) .E) (.L 38410 43)) (.N 38414 21 (.N 38413 7 (.L 38412 9) .E) (.L 38415 46))) (.N 38510 1 (.N 38419 10 (.N 38418 34 (.L 38417 5) .E) (.L 38508 55)) (.N 38516 1 (.N 38514 1 (.L 38512 1) .E) (.L 38518 1)))) (.N 38540 1 (.N 38530 1 (.N 38526 1 (.N 38524 1 (.L 38522 1) .E) (.L 38528 1)) (.N 38536 1 (.N 38534 1 (.L 38532 1) .E) (.L 38538 1))) (.N 38637 2 (.N 38546 1 (.N 38544 1 (.L 38542 1) .E) (.L 38548 1)) (.N 38643 1 (.N 38641 1 (.L 38639 1) .E) (.L 38645 1))))))))

private def s128Tree_p14 : RankBst :=
  (.N 40195 1 (.N 39281 55 (.N 39176 13 (.N 39156 15 (.N 38667 1 (.N 38657 1 (.N 38653 1 (.N 38651 1 (.L 38649 1) .E) (.L 38655 1)) (.N 38663 1 (.N 38661 1 (.L 38659 1) .E) (.L 38665 1))) (.N 38677 1 (.N 38673 1 (.N 38671 1 (.L 38669 1) .E) (.L 38675 1)) (.N 39154 11 (.N 39153 41 (.L 39152 39) .E) (.L 39155 31)))) (.N 39166 14 (.N 39161 15 (.N 39159 43 (.N 39158 28 (.L 39157 3) .E) (.L 39160 24)) (.N 39164 18 (.N 39163 18 (.L 39162 13) .E) (.L 39165 45))) (.N 39171 51 (.N 39169 17 (.N 39168 48 (.L 39167 43) .E) (.L 39170 46)) (.N 39174 30 (.N 39173 5 (.L 39172 7) .E) (.L 39175 8))))) (.N 39196 5 (.N 39186 9 (.N 39181 14 (.N 39179 21 (.N 39178 52 (.L 39177 11) .E) (.L 39180 10)) (.N 39184 24 (.N 39183 55 (.L 39182 50) .E) (.L 39185 48))) (.N 39191 51 (.N 39189 46 (.N 39188 6 (.L 39187 8) .E) (.L 39190 10)) (.N 39194 20 (.N 39193 10 (.L 39192 34) .E) (.L 39195 25)))) (.N 39206 16 (.N 39201 23 (.N 39199 18 (.N 39198 20 (.L 39197 8) .E) (.L 39200 7)) (.N 39204 5 (.N 39203 30 (.L 39202 23) .E) (.L 39205 35))) (.N 39211 16 (.N 39209 21 (.N 39208 11 (.L 39207 57) .E) (.L 39210 21)) (.N 39214 6 (.N 39213 14 (.L 39212 5) .E) (.L 39215 38)))))) (.N 39954 1 (.N 39934 14 (.N 39457 1 (.N 39344 3 (.N 39312 2 (.N 39296 1 (.L 39282 1) .E) (.L 39328 1)) (.N 39425 1 (.N 39411 1 (.L 39410 3) .E) (.L 39441 2))) (.N 39929 12 (.N 39927 17 (.N 39926 22 (.L 39473 3) .E) (.L 39928 8)) (.N 39932 45 (.N 39931 10 (.L 39930 20) .E) (.L 39933 24)))) (.N 39944 46 (.N 39939 21 (.N 39937 18 (.N 39936 15 (.L 39935 51) .E) (.L 39938 18)) (.N 39942 6 (.N 39941 38 (.L 39940 10) .E) (.L 39943 53))) (.N 39949 8 (.N 39947 44 (.N 39946 7 (.L 39945 51) .E) (.L 39948 49)) (.N 39952 3 (.N 39951 3 (.L 39950 5) .E) (.L 39953 3))))) (.N 40068 1 (.N 39964 1 (.N 39959 1 (.N 39957 1 (.N 39956 1 (.L 39955 1) .E) (.L 39958 1)) (.N 39962 1 (.N 39961 1 (.L 39960 1) .E) (.L 39963 1))) (.N 40058 1 (.N 39967 1 (.N 39966 1 (.L 39965 1) .E) (.L 40056 1)) (.N 40064 1 (.N 40062 1 (.L 40060 1) .E) (.L 40066 1)))) (.N 40088 1 (.N 40078 1 (.N 40074 1 (.N 40072 1 (.L 40070 1) .E) (.L 40076 1)) (.N 40084 1 (.N 40082 1 (.L 40080 1) .E) (.L 40086 1))) (.N 40185 1 (.N 40094 1 (.N 40092 1 (.L 40090 1) .E) (.L 40096 1)) (.N 40191 1 (.N 40189 1 (.L 40187 1) .E) (.L 40193 1))))))) (.N 40832 1 (.N 40724 4 (.N 40704 7 (.N 40215 1 (.N 40205 1 (.N 40201 1 (.N 40199 1 (.L 40197 1) .E) (.L 40203 1)) (.N 40211 1 (.N 40209 1 (.L 40207 1) .E) (.L 40213 1))) (.N 40225 1 (.N 40221 1 (.N 40219 1 (.L 40217 1) .E) (.L 40223 1)) (.N 40702 18 (.N 40701 24 (.L 40700 15) .E) (.L 40703 48)))) (.N 40714 5 (.N 40709 34 (.N 40707 24 (.N 40706 10 (.L 40705 13) .E) (.L 40708 6)) (.N 40712 5 (.N 40711 7 (.L 40710 5) .E) (.L 40713 11))) (.N 40719 4 (.N 40717 4 (.N 40716 4 (.L 40715 19) .E) (.L 40718 4)) (.N 40722 4 (.N 40721 4 (.L 40720 4) .E) (.L 40723 4))))) (.N 40744 2 (.N 40734 3 (.N 40729 3 (.N 40727 3 (.N 40726 3 (.L 40725 3) .E) (.L 40728 3)) (.N 40732 3 (.N 40731 3 (.L 40730 3) .E) (.L 40733 3))) (.N 40739 2 (.N 40737 2 (.N 40736 3 (.L 40735 3) .E) (.L 40738 2)) (.N 40742 2 (.N 40741 2 (.L 40740 2) .E) (.L 40743 2)))) (.N 40754 2 (.N 40749 2 (.N 40747 2 (.N 40746 2 (.L 40745 2) .E) (.L 40748 2)) (.N 40752 2 (.N 40751 2 (.L 40750 2) .E) (.L 40753 2))) (.N 40759 1 (.N 40757 1 (.N 40756 2 (.L 40755 2) .E) (.L 40758 1)) (.N 40762 1 (.N 40761 1 (.L 40760 1) .E) (.L 40763 1)))))) (.N 41482 41 (.N 40977 1 (.N 40872 1 (.N 40852 2 (.N 40844 2 (.N 40840 1 (.L 40836 2) .E) (.L 40848 1)) (.N 40864 1 (.N 40860 2 (.L 40856 1) .E) (.L 40868 2))) (.N 40892 1 (.N 40884 2 (.N 40880 1 (.L 40876 2) .E) (.L 40888 1)) (.N 40969 1 (.N 40965 2 (.L 40961 1) .E) (.L 40973 2)))) (.N 41017 1 (.N 40997 2 (.N 40989 2 (.N 40985 1 (.L 40981 2) .E) (.L 40993 1)) (.N 41009 1 (.N 41005 2 (.L 41001 1) .E) (.L 41013 2))) (.N 41477 7 (.N 41475 41 (.N 41474 44 (.L 41021 1) .E) (.L 41476 16)) (.N 41480 28 (.N 41479 47 (.L 41478 10) .E) (.L 41481 19))))) (.N 41502 18 (.N 41492 22 (.N 41487 45 (.N 41485 42 (.N 41484 49 (.L 41483 15) .E) (.L 41486 52)) (.N 41490 31 (.N 41489 9 (.L 41488 26) .E) (.L 41491 36))) (.N 41497 18 (.N 41495 25 (.N 41494 39 (.L 41493 34) .E) (.L 41496 13)) (.N 41500 10 (.N 41499 23 (.L 41498 13) .E) (.L 41501 16)))) (.N 41512 46 (.N 41507 43 (.N 41505 55 (.N 41504 10 (.L 41503 14) .E) (.L 41506 43)) (.N 41510 24 (.N 41509 7 (.L 41508 6) .E) (.L 41511 46))) (.N 42249 2 (.N 41515 10 (.N 41514 15 (.L 41513 15) .E) (.L 42248 8)) (.N 42251 12 (.L 42250 35) (.L 42252 44))))))))

private def s128Tree_p15 : RankBst :=
  (.N 43837 56 (.N 43025 29 (.N 42293 49 (.N 42273 11 (.N 42263 43 (.N 42258 13 (.N 42256 41 (.N 42255 4 (.L 42254 45) .E) (.L 42257 5)) (.N 42261 45 (.N 42260 16 (.L 42259 25) .E) (.L 42262 50))) (.N 42268 10 (.N 42266 46 (.N 42265 41 (.L 42264 7) .E) (.L 42267 34)) (.N 42271 18 (.N 42270 13 (.L 42269 5) .E) (.L 42272 47)))) (.N 42283 53 (.N 42278 11 (.N 42276 28 (.N 42275 16 (.L 42274 6) .E) (.L 42277 9)) (.N 42281 7 (.N 42280 19 (.L 42279 43) .E) (.L 42282 9))) (.N 42288 15 (.N 42286 27 (.N 42285 46 (.L 42284 41) .E) (.L 42287 15)) (.N 42291 44 (.N 42290 20 (.L 42289 39) .E) (.L 42292 49))))) (.N 42384 1 (.N 42303 11 (.N 42298 23 (.N 42296 42 (.N 42295 8 (.L 42294 7) .E) (.L 42297 3)) (.N 42301 16 (.N 42300 52 (.L 42299 47) .E) (.L 42302 16))) (.N 42308 26 (.N 42306 21 (.N 42305 9 (.L 42304 45) .E) (.L 42307 50)) (.N 42311 9 (.N 42310 55 (.L 42309 14) .E) (.L 42377 9)))) (.N 42521 1 (.N 42424 1 (.N 42408 2 (.N 42400 1 (.L 42392 1) .E) (.L 42416 1)) (.N 42506 2 (.N 42440 2 (.L 42432 1) .E) (.L 42513 1))) (.N 42561 1 (.N 42545 1 (.N 42537 2 (.L 42529 1) .E) (.L 42553 1)) (.N 43023 12 (.N 43022 27 (.L 42569 2) .E) (.L 43024 11)))))) (.N 43797 10 (.N 43045 2 (.N 43035 57 (.N 43030 22 (.N 43028 9 (.N 43027 47 (.L 43026 10) .E) (.L 43029 60)) (.N 43033 7 (.N 43032 49 (.L 43031 15) .E) (.L 43034 52))) (.N 43040 2 (.N 43038 8 (.N 43037 36 (.L 43036 33) .E) (.L 43039 17)) (.N 43043 2 (.N 43042 2 (.L 43041 2) .E) (.L 43044 2)))) (.N 43055 1 (.N 43050 1 (.N 43048 2 (.N 43047 2 (.L 43046 2) .E) (.L 43049 2)) (.N 43053 1 (.N 43052 1 (.L 43051 1) .E) (.L 43054 1))) (.N 43060 1 (.N 43058 1 (.N 43057 1 (.L 43056 1) .E) (.L 43059 1)) (.N 43063 1 (.N 43062 1 (.L 43061 1) .E) (.L 43796 8))))) (.N 43817 5 (.N 43807 25 (.N 43802 9 (.N 43800 44 (.N 43799 12 (.L 43798 6) .E) (.L 43801 11)) (.N 43805 15 (.N 43804 17 (.L 43803 4) .E) (.L 43806 8))) (.N 43812 48 (.N 43810 4 (.N 43809 45 (.L 43808 6) .E) (.L 43811 19)) (.N 43815 15 (.N 43814 10 (.L 43813 7) .E) (.L 43816 10)))) (.N 43827 9 (.N 43822 16 (.N 43820 47 (.N 43819 18 (.L 43818 13) .E) (.L 43821 8)) (.N 43825 9 (.N 43824 9 (.L 43823 8) .E) (.L 43826 4))) (.N 43832 22 (.N 43830 19 (.N 43829 48 (.L 43828 19) .E) (.L 43831 53)) (.N 43835 15 (.N 43834 10 (.L 43833 46) .E) (.L 43836 32))))))) (.N 44595 8 (.N 44061 1 (.N 43857 14 (.N 43847 11 (.N 43842 3 (.N 43840 13 (.N 43839 25 (.L 43838 44) .E) (.L 43841 49)) (.N 43845 18 (.N 43844 54 (.L 43843 9) .E) (.L 43846 47))) (.N 43852 57 (.N 43850 16 (.N 43849 16 (.L 43848 16) .E) (.L 43851 11)) (.N 43855 6 (.N 43854 6 (.L 43853 10) .E) (.L 43856 33)))) (.N 43956 1 (.N 43936 1 (.N 43928 1 (.N 43859 19 (.L 43858 38) .E) (.L 43932 1)) (.N 43948 1 (.N 43944 1 (.L 43940 1) .E) (.L 43952 1))) (.N 43976 1 (.N 43968 1 (.N 43964 1 (.L 43960 1) .E) (.L 43972 1)) (.N 43988 2 (.N 43984 1 (.L 43980 1) .E) (.L 44057 1))))) (.N 44575 11 (.N 44101 1 (.N 44081 1 (.N 44073 1 (.N 44069 1 (.L 44065 1) .E) (.L 44077 1)) (.N 44093 1 (.N 44089 1 (.L 44085 1) .E) (.L 44097 1))) (.N 44570 8 (.N 44113 1 (.N 44109 1 (.L 44105 1) .E) (.L 44117 2)) (.N 44573 12 (.N 44572 6 (.L 44571 10) .E) (.L 44574 44)))) (.N 44585 19 (.N 44580 8 (.N 44578 17 (.N 44577 4 (.L 44576 9) .E) (.L 44579 15)) (.N 44583 45 (.N 44582 6 (.L 44581 25) .E) (.L 44584 4))) (.N 44590 10 (.N 44588 10 (.N 44587 7 (.L 44586 48) .E) (.L 44589 15)) (.N 44593 18 (.N 44592 13 (.L 44591 5) .E) (.L 44594 47)))))) (.N 45367 42 (.N 45347 2 (.N 44605 53 (.N 44600 4 (.N 44598 9 (.N 44597 8 (.L 44596 16) .E) (.L 44599 9)) (.N 44603 48 (.N 44602 19 (.L 44601 9) .E) (.L 44604 19))) (.N 44610 32 (.N 44608 10 (.N 44607 46 (.L 44606 22) .E) (.L 44609 15)) (.N 45345 5 (.N 45344 3 (.L 44611 56) .E) (.L 45346 40)))) (.N 45357 9 (.N 45352 2 (.N 45350 9 (.N 45349 6 (.L 45348 8) .E) (.L 45351 7)) (.N 45355 6 (.N 45354 32 (.L 45353 39) .E) (.L 45356 35))) (.N 45362 29 (.N 45360 12 (.N 45359 7 (.L 45358 14) .E) (.L 45361 41)) (.N 45365 8 (.N 45364 44 (.L 45363 5) .E) (.L 45366 13))))) (.N 45387 8 (.N 45377 31 (.N 45372 45 (.N 45370 16 (.N 45369 11 (.L 45368 11) .E) (.L 45371 1)) (.N 45375 43 (.N 45374 21 (.L 45373 33) .E) (.L 45376 4))) (.N 45382 10 (.N 45380 41 (.N 45379 41 (.L 45378 19) .E) (.L 45381 10)) (.N 45385 15 (.N 45384 5 (.L 45383 34) .E) (.L 45386 44)))) (.N 45397 6 (.N 45392 25 (.N 45390 18 (.N 45389 13 (.L 45388 13) .E) (.L 45391 42)) (.N 45395 11 (.N 45394 47 (.L 45393 3) .E) (.L 45396 16))) (.N 45402 6 (.N 45400 45 (.N 45399 16 (.L 45398 16) .E) (.L 45401 28)) (.N 45405 14 (.N 45404 50 (.L 45403 4) .E) (.L 45406 9))))))))

private def s128Tree_p16 : RankBst :=
  (.N 47673 48 (.N 46915 37 (.N 46143 47 (.N 46123 47 (.N 45604 1 (.N 45477 51 (.N 45475 54 (.N 45474 9 (.L 45473 9) .E) (.L 45476 55)) (.N 45602 1 (.N 45536 1 (.L 45504 1) .E) (.L 45603 1))) (.N 46118 32 (.N 45633 1 (.N 45606 1 (.L 45605 2) .E) (.L 45665 1)) (.N 46121 19 (.N 46120 16 (.L 46119 29) .E) (.L 46122 44)))) (.N 46133 8 (.N 46128 49 (.N 46126 22 (.N 46125 14 (.L 46124 6) .E) (.L 46127 51)) (.N 46131 21 (.N 46130 52 (.L 46129 7) .E) (.L 46132 9))) (.N 46138 39 (.N 46136 22 (.N 46135 17 (.L 46134 31) .E) (.L 46137 6)) (.N 46141 5 (.N 46140 13 (.L 46139 12) .E) (.L 46142 23))))) (.N 46895 17 (.N 46153 1 (.N 46148 1 (.N 46146 1 (.N 46145 5 (.L 46144 11) .E) (.L 46147 1)) (.N 46151 1 (.N 46150 1 (.L 46149 1) .E) (.L 46152 1))) (.N 46158 1 (.N 46156 1 (.N 46155 1 (.L 46154 1) .E) (.L 46157 1)) (.N 46893 46 (.N 46892 13 (.L 46159 1) .E) (.L 46894 6)))) (.N 46905 21 (.N 46900 17 (.N 46898 6 (.N 46897 47 (.L 46896 44) .E) (.L 46899 48)) (.N 46903 42 (.N 46902 8 (.L 46901 12) .E) (.L 46904 16))) (.N 46910 10 (.N 46908 48 (.N 46907 43 (.L 46906 50) .E) (.L 46909 17)) (.N 46913 9 (.N 46912 10 (.L 46911 27) .E) (.L 46914 10)))))) (.N 46955 1 (.N 46935 44 (.N 46925 8 (.N 46920 10 (.N 46918 16 (.N 46917 7 (.L 46916 13) .E) (.L 46919 40)) (.N 46923 19 (.N 46922 21 (.L 46921 50) .E) (.L 46924 43))) (.N 46930 27 (.N 46928 22 (.N 46927 11 (.L 46926 19) .E) (.L 46929 22)) (.N 46933 6 (.N 46932 32 (.L 46931 15) .E) (.L 46934 44)))) (.N 46945 16 (.N 46940 54 (.N 46938 18 (.N 46937 13 (.L 46936 49) .E) (.L 46939 8)) (.N 46943 47 (.N 46942 47 (.L 46941 5) .E) (.L 46944 16))) (.N 46950 1 (.N 46948 1 (.N 46947 11 (.L 46946 16) .E) (.L 46949 1)) (.N 46953 1 (.N 46952 1 (.L 46951 1) .E) (.L 46954 1))))) (.N 47165 1 (.N 47060 1 (.N 47040 1 (.N 47032 1 (.N 47028 1 (.L 47024 1) .E) (.L 47036 1)) (.N 47052 1 (.N 47048 1 (.L 47044 1) .E) (.L 47056 1))) (.N 47080 1 (.N 47072 1 (.N 47068 1 (.L 47064 1) .E) (.L 47076 1)) (.N 47157 1 (.N 47153 1 (.L 47084 1) .E) (.L 47161 1)))) (.N 47205 1 (.N 47185 1 (.N 47177 1 (.N 47173 1 (.L 47169 1) .E) (.L 47181 1)) (.N 47197 1 (.N 47193 1 (.L 47189 1) .E) (.L 47201 1))) (.N 47668 16 (.N 47666 13 (.N 47213 1 (.L 47209 1) .E) (.L 47667 10)) (.N 47671 11 (.N 47670 20 (.L 47669 7) .E) (.L 47672 6))))))) (.N 48485 32 (.N 48445 30 (.N 47693 57 (.N 47683 17 (.N 47678 16 (.N 47676 49 (.N 47675 5 (.L 47674 9) .E) (.L 47677 23)) (.N 47681 55 (.N 47680 50 (.L 47679 45) .E) (.L 47682 12))) (.N 47688 10 (.N 47686 20 (.N 47685 34 (.L 47684 11) .E) (.L 47687 15)) (.N 47691 11 (.N 47690 13 (.L 47689 37) .E) (.L 47692 52)))) (.N 47703 2 (.N 47698 43 (.N 47696 21 (.N 47695 50 (.L 47694 10) .E) (.L 47697 19)) (.N 47701 7 (.N 47700 13 (.L 47699 12) .E) (.L 47702 58))) (.N 48440 37 (.N 47706 2 (.N 47705 2 (.L 47704 2) .E) (.L 47707 2)) (.N 48443 36 (.N 48442 23 (.L 48441 10) .E) (.L 48444 27))))) (.N 48465 8 (.N 48455 26 (.N 48450 13 (.N 48448 12 (.N 48447 12 (.L 48446 16) .E) (.L 48449 22)) (.N 48453 45 (.N 48452 11 (.L 48451 42) .E) (.L 48454 33))) (.N 48460 10 (.N 48458 46 (.N 48457 17 (.L 48456 29) .E) (.L 48459 51)) (.N 48463 42 (.N 48462 49 (.L 48461 15) .E) (.L 48464 47)))) (.N 48475 7 (.N 48470 18 (.N 48468 9 (.N 48467 11 (.L 48466 52) .E) (.L 48469 50)) (.N 48473 12 (.N 48472 60 (.L 48471 19) .E) (.L 48474 19))) (.N 48480 15 (.N 48478 6 (.N 48477 22 (.L 48476 22) .E) (.L 48479 10)) (.N 48483 20 (.N 48482 39 (.L 48481 20) .E) (.L 48484 49)))))) (.N 49217 12 (.N 48576 1 (.N 48495 40 (.N 48490 47 (.N 48488 7 (.N 48487 54 (.L 48486 5) .E) (.L 48489 10)) (.N 48493 7 (.N 48492 52 (.L 48491 28) .E) (.L 48494 5))) (.N 48500 33 (.N 48498 45 (.N 48497 45 (.L 48496 57) .E) (.L 48499 50)) (.N 48503 9 (.N 48502 5 (.L 48501 14) .E) (.L 48569 1)))) (.N 48713 2 (.N 48616 2 (.N 48600 3 (.N 48592 1 (.L 48584 2) .E) (.L 48608 1)) (.N 48698 1 (.N 48632 3 (.L 48624 1) .E) (.L 48705 1))) (.N 48753 1 (.N 48737 1 (.N 48729 3 (.L 48721 1) .E) (.L 48745 2)) (.N 49215 17 (.N 49214 13 (.L 48761 3) .E) (.L 49216 20))))) (.N 49237 2 (.N 49227 3 (.N 49222 4 (.N 49220 8 (.N 49219 47 (.L 49218 9) .E) (.L 49221 4)) (.N 49225 4 (.N 49224 4 (.L 49223 4) .E) (.L 49226 3))) (.N 49232 2 (.N 49230 3 (.N 49229 3 (.L 49228 3) .E) (.L 49231 3)) (.N 49235 2 (.N 49234 2 (.L 49233 2) .E) (.L 49236 2)))) (.N 49247 1 (.N 49242 1 (.N 49240 2 (.N 49239 2 (.L 49238 2) .E) (.L 49241 2)) (.N 49245 1 (.N 49244 1 (.L 49243 1) .E) (.L 49246 1))) (.N 49252 1 (.N 49250 1 (.N 49249 1 (.L 49248 1) .E) (.L 49251 1)) (.N 49254 1 (.L 49253 1) (.L 49255 1))))))))

private def s128Tree : RankBst :=
  (.N 24479 1 (.N 12888 3 (.N 6933 2 (.N 3580 6 s128Tree_p1 s128Tree_p2) (.N 10005 3 s128Tree_p3 s128Tree_p4)) (.N 19029 4 (.N 15962 3 s128Tree_p5 s128Tree_p6) (.N 21518 1 s128Tree_p7 s128Tree_p8))) (.N 36066 15 (.N 30016 1 (.N 27554 11 s128Tree_p9 s128Tree_p10) (.N 33001 39 s128Tree_p11 s128Tree_p12)) (.N 42253 11 (.N 38647 1 s128Tree_p13 s128Tree_p14) (.N 45407 43 s128Tree_p15 s128Tree_p16))))


-- === Signed Base-32, 64, 128 (`W = 2, C = 3`, 100% Pure-`ℕ` Fast Direct Row Certs) ===

private theorem s32_cert_ok :
    s32Tree.maxLe 22 = true ∧
    sbCheckOddEnc 32 (checkSBTwoRowNat 32 5 3 s32Tree) = true :=
  ⟨rfl, rfl⟩

/-- **Signed Base-`32` (`s_{S32}(x) ≤ 2`) Global All-Orbit Escape (`≤ 23` Odd Steps, ARBITRARY `v_j ≥ 1`)**! -/
theorem signed_base32_weight_le_two_global_all_orbit_escape {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 23, syracuseIter i x = 1 ∨ 3 ≤ sWeight 32 (syracuseIter i x : ℤ) :=
  sb_escape_of_step (B := 32) (C := 3) (W := 2) (M := 22) (by decide) (by decide) (by decide) s32_cert_ok.1
    (checkSBTwoNat_sound (b := 5) rfl (by decide) (by decide) s32_cert_ok.2) hodd hgt

theorem signed_base32_all_K_cycle_max_weight_ge_three {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 3 ≤ sWeight 32 (syracuseIter j n₀ : ℤ) :=
  all_K_cycle_of_escape (P := fun y => 3 ≤ sWeight 32 (y : ℤ))
    (fun _ h1 h2 => signed_base32_weight_le_two_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

private theorem s64_cert_ok :
    s64Tree.maxLe 42 = true ∧
    sbCheckOddEnc 64 (checkSBTwoRowNat 64 6 3 s64Tree) = true :=
  ⟨rfl, rfl⟩

/-- **Signed Base-`64` (`s_{S64}(x) ≤ 2`) Global All-Orbit Escape (`≤ 43` Odd Steps, ARBITRARY `v_j ≥ 1`)**! -/
theorem signed_base64_weight_le_two_global_all_orbit_escape {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 43, syracuseIter i x = 1 ∨ 3 ≤ sWeight 64 (syracuseIter i x : ℤ) :=
  sb_escape_of_step (B := 64) (C := 3) (W := 2) (M := 42) (by decide) (by decide) (by decide) s64_cert_ok.1
    (checkSBTwoNat_sound (b := 6) rfl (by decide) (by decide) s64_cert_ok.2) hodd hgt

theorem signed_base64_all_K_cycle_max_weight_ge_three {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 3 ≤ sWeight 64 (syracuseIter j n₀ : ℤ) :=
  all_K_cycle_of_escape (P := fun y => 3 ≤ sWeight 64 (y : ℤ))
    (fun _ h1 h2 => signed_base64_weight_le_two_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

private theorem s128_max_ok : s128Tree.maxLe 62 = true := rfl

private theorem s128_rows_0 :
    checkRange 0 3 (fun j => let m := 2 * j + 1;
      checkSBTwoRowNat 128 7 3 s128Tree (64 - m) true m &&
      checkSBTwoRowNat 128 7 3 s128Tree (64 + m) false m) = true := rfl
private theorem s128_rows_1 :
    checkRange 4 7 (fun j => let m := 2 * j + 1;
      checkSBTwoRowNat 128 7 3 s128Tree (64 - m) true m &&
      checkSBTwoRowNat 128 7 3 s128Tree (64 + m) false m) = true := rfl
private theorem s128_rows_2 :
    checkRange 8 11 (fun j => let m := 2 * j + 1;
      checkSBTwoRowNat 128 7 3 s128Tree (64 - m) true m &&
      checkSBTwoRowNat 128 7 3 s128Tree (64 + m) false m) = true := rfl
private theorem s128_rows_3 :
    checkRange 12 15 (fun j => let m := 2 * j + 1;
      checkSBTwoRowNat 128 7 3 s128Tree (64 - m) true m &&
      checkSBTwoRowNat 128 7 3 s128Tree (64 + m) false m) = true := rfl
private theorem s128_rows_4 :
    checkRange 16 19 (fun j => let m := 2 * j + 1;
      checkSBTwoRowNat 128 7 3 s128Tree (64 - m) true m &&
      checkSBTwoRowNat 128 7 3 s128Tree (64 + m) false m) = true := rfl
private theorem s128_rows_5 :
    checkRange 20 23 (fun j => let m := 2 * j + 1;
      checkSBTwoRowNat 128 7 3 s128Tree (64 - m) true m &&
      checkSBTwoRowNat 128 7 3 s128Tree (64 + m) false m) = true := rfl
private theorem s128_rows_6 :
    checkRange 24 27 (fun j => let m := 2 * j + 1;
      checkSBTwoRowNat 128 7 3 s128Tree (64 - m) true m &&
      checkSBTwoRowNat 128 7 3 s128Tree (64 + m) false m) = true := rfl
private theorem s128_rows_7 :
    checkRange 28 31 (fun j => let m := 2 * j + 1;
      checkSBTwoRowNat 128 7 3 s128Tree (64 - m) true m &&
      checkSBTwoRowNat 128 7 3 s128Tree (64 + m) false m) = true := rfl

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

private theorem s128_rows_ok :
    sbCheckOddEnc 128 (checkSBTwoRowNat 128 7 3 s128Tree) = true := by
  unfold sbCheckOddEnc; dsimp only
  refine checkRange_of_forall fun j hlo hhi => ?_
  by_cases h0 : j ≤ 3
  · exact checkRange_sound s128_rows_0 (by omega) h0
  · by_cases h1 : j ≤ 7
    · exact checkRange_sound s128_rows_1 (by omega) h1
    · by_cases h2 : j ≤ 11
      · exact checkRange_sound s128_rows_2 (by omega) h2
      · by_cases h3 : j ≤ 15
        · exact checkRange_sound s128_rows_3 (by omega) h3
        · by_cases h4 : j ≤ 19
          · exact checkRange_sound s128_rows_4 (by omega) h4
          · by_cases h5 : j ≤ 23
            · exact checkRange_sound s128_rows_5 (by omega) h5
            · by_cases h6 : j ≤ 27
              · exact checkRange_sound s128_rows_6 (by omega) h6
              · exact checkRange_sound s128_rows_7 (by omega) (by omega)

/-- **Signed Base-`128` (`s_{S128}(x) ≤ 2`) Global All-Orbit Escape (`≤ 63` Odd Steps, ARBITRARY `v_j ≥ 1`,
ZERO `2^{71}`, ZERO Baker, ZERO Sieves)**! -/
theorem signed_base128_weight_le_two_global_all_orbit_escape {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 63, syracuseIter i x = 1 ∨ 3 ≤ sWeight 128 (syracuseIter i x : ℤ) :=
  sb_escape_of_step (B := 128) (C := 3) (W := 2) (M := 62) (by decide) (by decide) (by decide) s128_max_ok
    (checkSBTwoNat_sound (b := 7) rfl (by decide) (by decide) s128_rows_ok) hodd hgt

theorem signed_base128_all_K_cycle_max_weight_ge_three {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 3 ≤ sWeight 128 (syracuseIter j n₀ : ℤ) :=
  all_K_cycle_of_escape (P := fun y => 3 ≤ sWeight 128 (y : ℤ))
    (fun _ h1 h2 => signed_base128_weight_le_two_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

end SignedBaseTwoPowBWorldRecords

/-! ## §5. Mandatory Double Brutal Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone -/

section DoubleFalsificationAndCapstone

/-- `3x - 1` Syracuse odd step `stripTwos (3 * n - 1)`. -/
def syracuseMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)

/-- **Mandatory Falsification 1 (`3x - 1` Sign-Specificity Across ALL THREE High-Base Signed Base-`2^b` Theorems)**:
BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` simultaneously satisfy
`s_{S32} ≤ 2`, `s_{S64} ≤ 2`, `s_{S128} ≤ 2`, confirming every one of our three `3x + 1`
high-base signed-digit strict-DAGs strictly relies on the `+1` sign! -/
theorem falsification_three_x_minus_one_signed_base32_64_128_dags_break :
    (syracuseMinusStep 5 = 7 ∧ syracuseMinusStep 7 = 5 ∧
      ([5, 7].all fun n =>
        sWeight 32 (n : ℤ) ≤ 2 && sWeight 64 (n : ℤ) ≤ 2 && sWeight 128 (n : ℤ) ≤ 2) = true) ∧
    (syracuseMinusStep 17 = 25 ∧ syracuseMinusStep 25 = 37 ∧ syracuseMinusStep 37 = 55 ∧
      syracuseMinusStep 55 = 41 ∧ syracuseMinusStep 41 = 61 ∧ syracuseMinusStep 61 = 91 ∧
      syracuseMinusStep 91 = 17 ∧
      ([17, 25, 37, 55, 41, 61, 91].all fun n =>
        sWeight 32 (n : ℤ) ≤ 2 && sWeight 64 (n : ℤ) ≤ 2 && sWeight 128 (n : ℤ) ≤ 2) = true) := by
  decide

/-- **Mandatory Falsification 2 (`ℤ_{(2)}` Rational `3x + 1` Integrality Separation)**:
Explicit primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `5/7 ↔ 11/7` (`K = 2, D = 7`) and
`283/13 → 431/13 → 653/13 → 493/13 → 373/13 → 283/13` (`K = 5, D = 13`) confirm that `ℕ`-integrality
(finite signed base-`2^b` expansions) is strictly load-bearing! -/
theorem falsification_z2_integrality_separation_wave14b :
    (2 ^ 4 - 3 ^ 2 = 7 ∧ Nat.gcd 5 7 = 1 ∧ ¬ (7 ∣ 5) ∧
      3 * 5 + 7 = 2 ^ 1 * 11 ∧ 3 * 11 + 7 = 2 ^ 3 * 5) ∧
    (2 ^ 8 - 3 ^ 5 = 13 ∧ Nat.gcd 283 13 = 1 ∧ ¬ (13 ∣ 283) ∧
      3 * 283 + 13 = 2 ^ 1 * 431 ∧ 3 * 431 + 13 = 2 ^ 1 * 653 ∧
      3 * 653 + 13 = 2 ^ 2 * 493 ∧ 3 * 493 + 13 = 2 ^ 2 * 373 ∧
      3 * 373 + 13 = 2 ^ 2 * 283) := by
  decide

/-- **Phase 25 Pillar 2 Wave 14B Master Capstone**:
Unconditional ALL-`K` (`∀ K ≥ 1`, ARBITRARY `v_j ≥ 1`, ZERO `2^{71}`, ZERO Baker, ZERO Sieves, ZERO PNT)
THREE-fold high-base (`W = 2`) global all-orbit escape & nontrivial cycle rigidity across Signed
Base-`32`, Base-`64`, and Base-`128` (`s_{S32} ≥ 3`, `s_{S64} ≥ 3`, `s_{S128} ≥ 3`)! -/
theorem high_base_signed_two_pow_b_forward_strict_dag_escape_master :
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 23, syracuseIter i x = 1 ∨ 3 ≤ sWeight 32 (syracuseIter i x : ℤ)) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 43, syracuseIter i x = 1 ∨ 3 ≤ sWeight 64 (syracuseIter i x : ℤ)) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 63, syracuseIter i x = 1 ∨ 3 ≤ sWeight 128 (syracuseIter i x : ℤ)) ∧
    (∀ K n₀, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∃ j < K, 3 ≤ sWeight 32 (syracuseIter j n₀ : ℤ)) ∧
      (∃ j < K, 3 ≤ sWeight 64 (syracuseIter j n₀ : ℤ)) ∧
      (∃ j < K, 3 ≤ sWeight 128 (syracuseIter j n₀ : ℤ))) :=
  ⟨fun _ h1 h2 => signed_base32_weight_le_two_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => signed_base64_weight_le_two_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => signed_base128_weight_le_two_global_all_orbit_escape h1 h2,
   fun _ _ h1 h2 hK hcyc =>
     ⟨signed_base32_all_K_cycle_max_weight_ge_three h1 h2 hK hcyc,
      signed_base64_all_K_cycle_max_weight_ge_three h1 h2 hK hcyc,
      signed_base128_all_K_cycle_max_weight_ge_three h1 h2 hK hcyc⟩⟩

end DoubleFalsificationAndCapstone

end HighBaseSignedTwoPowBForwardStrictDAG

end
